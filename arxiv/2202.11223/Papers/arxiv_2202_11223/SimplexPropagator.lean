module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared C. Bronski, Lingyun Ding, Richard M.
   McLaughlin, "Correlation function of a random scalar field evolving with a rapidly
   fluctuating Gaussian process", arXiv:2202.11223v1, https://arxiv.org/abs/2202.11223. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.Biharmonic
public import PaperLib.Probability.Diffusion.StationaryOrnsteinUhlenbeck
public import PaperLib.Probability.Moments.Isserlis
public import PaperLib.Probability.StochasticIntegration.WienerIntegral.Basic
public import PaperLib.Probability.StochasticIntegration.WienerIntegral.IntegrationByParts
public import TauCeti.Analysis.ODE.DysonSeries

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# General Multiplicative-Noise Propagators, Simplex Delta Contractions, and Cluster Closure

This module formalizes in Lean with standard axioms Section 5 of `arXiv:2202.11223v1`
(`MomentClosure.tex`, lines 300–461) on general linear evolution equations for random fields
driven by rapidly fluctuating Gaussian processes via time-ordered Picard–Dyson expansions on
the $n$-simplex and Wick cluster contractions:

1. **Multiplicative-noise operators, advection–diffusion, and linearized Kuramoto–Sivashinsky**:
   general operator decomposition $A(t) = C(t) + \xi(t) V(t)$ and its white-noise effective
   generator $C(t) + \frac{g^2}{2} V(t)^2$, specialized to Euclidean advection–diffusion and to the
   1D linearized Kuramoto–Sivashinsky equation with variable-coefficient $(U \partial_x)^2$
   expansion and trigonometric Fourier-mode symbols.
2. **Gaussian exponential moment and Paley–Wiener–Zygmund propagator identity**:
   exact normal moment $\mathbb{E}[e^X] = e^{\mu + v / 2}$, the Itô–Wiener second-moment isometry,
   the averaged scalar propagator expectation formula, and the closed effective ODE.
3. **Ordered time $n$-simplex $\Omega_n(t)$ and Picard–Dyson propagator expansion**:
   `orderedTimeSimplex`, `simplexIteratedIntegral`, equivalence with Lebesgue set integration,
   simplex volume $t^n / n!$, and norm-convergent Dyson expansion `TauCeti.dysonSeriesLeft`.
4. **Regularized correlation kernels and the simplex delta contraction theorem**:
   rescaled symmetric kernels $\rho_\varepsilon(u) = \varepsilon^{-1}\rho(u/\varepsilon)$
   instantiated on `ouBaseKernel`, diagonal duplication `simplexDuplicate`, and the $\varepsilon \to
   0^+$ contraction limit on $\Omega_{n+2}(t)$ yielding $\frac{1}{2}$ for adjacent indices and $0$
   for non-adjacent indices.

## Source correspondence

- `MomentClosure.tex`, Section 5 (lines 300–461), Equations (19)–(27), including
  `integral_exp_of_hasLaw_gaussianReal`, `integral_exp_drift_add_wienerSymbolIntegral`,
  `hasSum_dysonSeriesLeft_orderedTimeSimplex`, and `tendsto_setIntegral_orderedTimeSimplex_ite`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Interval Nat NNReal Topology

namespace Papers.arxiv_2202_11223

/-! ### 1. Multiplicative-Noise Evolution Operators & Kuramoto–Sivashinsky Specialization -/

section MultiplicativeNoiseOperators

/-- Time-dependent linear evolution generator `A(t) = C(t) + ξ(t) • V(t)`. -/
@[expose] def multiplicativeNoiseOp {B : Type*} [Add B] [SMul ℝ B]
    (C V : ℝ → B) (ξ : ℝ → ℝ) (t : ℝ) : B :=
  C t + ξ t • V t

theorem multiplicativeNoiseOp_def {B : Type*} [Add B] [SMul ℝ B] (C V : ℝ → B) (ξ : ℝ → ℝ) :
    multiplicativeNoiseOp C V ξ = fun t ↦ C t + ξ t • V t := rfl

@[simp, grind =] theorem multiplicativeNoiseOp_apply {B : Type*} [Add B] [SMul ℝ B]
    (C V : ℝ → B) (ξ : ℝ → ℝ) (t : ℝ) : multiplicativeNoiseOp C V ξ t = C t + ξ t • V t := rfl

theorem multiplicativeNoiseOp_zero_noise {B : Type*} [AddCommGroup B] [Module ℝ B]
    (C V : ℝ → B) (t : ℝ) : multiplicativeNoiseOp C V (fun _ ↦ 0) t = C t := by
  simp [multiplicativeNoiseOp_apply]

theorem continuous_multiplicativeNoiseOp {B : Type*} [AddCommGroup B] [TopologicalSpace B]
    [IsTopologicalAddGroup B] [Module ℝ B] [ContinuousSMul ℝ B] {C V : ℝ → B} {ξ : ℝ → ℝ}
    (hC : Continuous C) (hV : Continuous V) (hξ : Continuous ξ) :
    Continuous (multiplicativeNoiseOp C V ξ) := hC.add (hξ.smul hV)

/-- White-noise ensemble-averaged effective evolution generator
`C(t) + (g^2 / 2) • (V(t) * V(t))` in an algebra `B` over `ℝ`. -/
@[expose] def averagedEvolutionOp {B : Type*} [Ring B] [Module ℝ B]
    (C V : ℝ → B) (g : ℝ) (t : ℝ) : B :=
  C t + (g ^ 2 / 2) • (V t * V t)

theorem averagedEvolutionOp_def {B : Type*} [Ring B] [Module ℝ B] (C V : ℝ → B) (g : ℝ) :
    averagedEvolutionOp C V g = fun t ↦ C t + (g ^ 2 / 2) • (V t * V t) := rfl

@[simp, grind =] theorem averagedEvolutionOp_apply {B : Type*} [Ring B] [Module ℝ B]
    (C V : ℝ → B) (g : ℝ) (t : ℝ) :
    averagedEvolutionOp C V g t = C t + (g ^ 2 / 2) • (V t * V t) := rfl

theorem averagedEvolutionOp_zero_coupling {B : Type*} [Ring B] [Module ℝ B]
    (C V : ℝ → B) (t : ℝ) : averagedEvolutionOp C V 0 t = C t := by simp [averagedEvolutionOp_apply]

theorem continuous_averagedEvolutionOp {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    {C V : ℝ → B} (hC : Continuous C) (hV : Continuous V) (g : ℝ) :
    Continuous (averagedEvolutionOp C V g) := hC.add (continuous_const.smul (hV.mul hV))

/-- Deterministic diffusion operator `κ * Δ f (x)` on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def advectionDiffusionDetOp {d : ℕ} (κ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := κ * Laplacian.laplacian f x

theorem advectionDiffusionDetOp_def {d : ℕ} (κ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    advectionDiffusionDetOp κ f = fun x ↦ κ * Laplacian.laplacian f x := rfl

@[simp, grind =] theorem advectionDiffusionDetOp_apply {d : ℕ} (κ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    advectionDiffusionDetOp κ f x = κ * Laplacian.laplacian f x := rfl

/-- Spatial directional advection operator `(v · ∇) f (x) = ⟪v x, spatialGrad f x⟫_ℝ`. -/
@[expose] def advectionDiffusionAdvOp {d : ℕ}
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪v x, PaperLib.Analysis.PDE.spatialGrad f x⟫_ℝ

theorem advectionDiffusionAdvOp_def {d : ℕ}
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    advectionDiffusionAdvOp v f = fun x ↦ ⟪v x, PaperLib.Analysis.PDE.spatialGrad f x⟫_ℝ := rfl

@[simp, grind =] theorem advectionDiffusionAdvOp_apply {d : ℕ}
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    advectionDiffusionAdvOp v f x = ⟪v x, PaperLib.Analysis.PDE.spatialGrad f x⟫_ℝ := rfl

/-- White-noise averaged advection–diffusion moment-closure operator
`κ Δ f + (g^2 / 2) (v · ∇)^2 f`. -/
@[expose] def advectionDiffusionAveragedOp {d : ℕ} (κ g : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  advectionDiffusionDetOp κ f x +
    (g ^ 2 / 2) * advectionDiffusionAdvOp v (advectionDiffusionAdvOp v f) x

theorem advectionDiffusionAveragedOp_def {d : ℕ} (κ g : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    advectionDiffusionAveragedOp κ g v f = fun x ↦
      advectionDiffusionDetOp κ f x +
        (g ^ 2 / 2) * advectionDiffusionAdvOp v (advectionDiffusionAdvOp v f) x := rfl

@[simp, grind =] theorem advectionDiffusionAveragedOp_apply {d : ℕ} (κ g : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    advectionDiffusionAveragedOp κ g v f x =
      advectionDiffusionDetOp κ f x +
        (g ^ 2 / 2) * advectionDiffusionAdvOp v (advectionDiffusionAdvOp v f) x := rfl

/-- Reversing the velocity sign leaves `(v · ∇)^2` and `advectionDiffusionAveragedOp` unchanged. -/
theorem advectionDiffusionAveragedOp_neg {d : ℕ} (κ g : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    advectionDiffusionAveragedOp κ g (-v) f x = advectionDiffusionAveragedOp κ g v f x := by
  have hneg_fn : advectionDiffusionAdvOp (-v) f = fun y ↦ -advectionDiffusionAdvOp v f y := by
    ext y; simp [advectionDiffusionAdvOp_apply]
  have hgrad : PaperLib.Analysis.PDE.spatialGrad (fun y ↦ -advectionDiffusionAdvOp v f y) x =
      -PaperLib.Analysis.PDE.spatialGrad (advectionDiffusionAdvOp v f) x := by
    ext i; rw [PaperLib.Analysis.PDE.spatialGrad_apply, PaperLib.Analysis.PDE.partialDeriv_neg]
    simp [PaperLib.Analysis.PDE.spatialGrad_apply]
  rw [advectionDiffusionAveragedOp_apply, advectionDiffusionAveragedOp_apply, hneg_fn,
    advectionDiffusionAdvOp_apply, hgrad]
  simp [advectionDiffusionAdvOp_apply]

/-- Deterministic spatial operator `-f''(x) - ε f''''(x)` of the 1D linearized
Kuramoto–Sivashinsky equation. -/
@[expose] def kuramotoSivashinskyDetOp (ε : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  -deriv (deriv f) x - ε * iteratedDeriv 4 f x

theorem kuramotoSivashinskyDetOp_def (ε : ℝ) (f : ℝ → ℝ) :
    kuramotoSivashinskyDetOp ε f = fun x ↦ -deriv (deriv f) x - ε * iteratedDeriv 4 f x := rfl

@[simp, grind =] theorem kuramotoSivashinskyDetOp_apply (ε : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    kuramotoSivashinskyDetOp ε f x = -deriv (deriv f) x - ε * iteratedDeriv 4 f x := rfl

theorem kuramotoSivashinskyDetOp_eq_iteratedDeriv (ε : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    kuramotoSivashinskyDetOp ε f x = -iteratedDeriv 2 f x - ε * iteratedDeriv 4 f x := by
  have h2 : iteratedDeriv 2 f x = deriv (deriv f) x := by
    simp [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ]
  rw [kuramotoSivashinskyDetOp_apply, h2]

/-- Spatial advection operator `(U ∂_x f)(x) = U(x) f'(x)` of the 1D linearized
Kuramoto–Sivashinsky equation. -/
@[expose] def kuramotoSivashinskyAdvOp (U : ℝ → ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := U x * deriv f x

theorem kuramotoSivashinskyAdvOp_def (U : ℝ → ℝ) (f : ℝ → ℝ) :
    kuramotoSivashinskyAdvOp U f = fun x ↦ U x * deriv f x := rfl

@[simp, grind =] theorem kuramotoSivashinskyAdvOp_apply (U : ℝ → ℝ) (f : ℝ → ℝ) (x : ℝ) :
    kuramotoSivashinskyAdvOp U f x = U x * deriv f x := rfl

/-- White-noise ensemble-averaged moment-closure spatial operator
`-f''(x) - ε f''''(x) + (g^2 / 2) (U ∂_x)^2 f(x)` for the 1D linearized Kuramoto–Sivashinsky
equation. -/
@[expose] def kuramotoSivashinskyAveragedOp (ε g : ℝ) (U : ℝ → ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  kuramotoSivashinskyDetOp ε f x +
    (g ^ 2 / 2) * kuramotoSivashinskyAdvOp U (kuramotoSivashinskyAdvOp U f) x

theorem kuramotoSivashinskyAveragedOp_def (ε g : ℝ) (U : ℝ → ℝ) (f : ℝ → ℝ) :
    kuramotoSivashinskyAveragedOp ε g U f = fun x ↦
      kuramotoSivashinskyDetOp ε f x +
        (g ^ 2 / 2) * kuramotoSivashinskyAdvOp U (kuramotoSivashinskyAdvOp U f) x := rfl

@[simp, grind =] theorem kuramotoSivashinskyAveragedOp_apply (ε g : ℝ) (U f : ℝ → ℝ) (x : ℝ) :
    kuramotoSivashinskyAveragedOp ε g U f x =
      kuramotoSivashinskyDetOp ε f x +
        (g ^ 2 / 2) * kuramotoSivashinskyAdvOp U (kuramotoSivashinskyAdvOp U f) x := rfl

/-- Variable-coefficient expansion `((U ∂_x)^2 f)(x) = U(x) U'(x) f'(x) + U(x)^2 f''(x)`. -/
theorem kuramotoSivashinskyAdvOp_sq {U f : ℝ → ℝ} {x : ℝ}
    (hU : DifferentiableAt ℝ U x) (hf : DifferentiableAt ℝ (deriv f) x) :
    kuramotoSivashinskyAdvOp U (kuramotoSivashinskyAdvOp U f) x =
      U x * deriv U x * deriv f x + U x ^ 2 * deriv (deriv f) x := by
  rw [kuramotoSivashinskyAdvOp_apply, kuramotoSivashinskyAdvOp_def, deriv_fun_mul hU hf]; ring

/-- Variable-coefficient form of `kuramotoSivashinskyAveragedOp`. -/
theorem kuramotoSivashinskyAveragedOp_eq_expanded {ε g : ℝ} {U f : ℝ → ℝ} {x : ℝ}
    (hU : DifferentiableAt ℝ U x) (hf : DifferentiableAt ℝ (deriv f) x) :
    kuramotoSivashinskyAveragedOp ε g U f x =
      -((1 - (g ^ 2 / 2) * U x ^ 2) * deriv (deriv f) x) - ε * iteratedDeriv 4 f x +
        (g ^ 2 / 2) * U x * deriv U x * deriv f x := by
  rw [kuramotoSivashinskyAveragedOp_apply, kuramotoSivashinskyDetOp_apply,
    kuramotoSivashinskyAdvOp_sq hU hf]; ring

private lemma deriv_cos_mul (k : ℝ) :
    deriv (fun x : ℝ ↦ Real.cos (k * x)) = fun x ↦ -k * Real.sin (k * x) := by
  ext x; exact (by simpa [mul_comm, neg_mul] using ((hasDerivAt_id x).const_mul k).cos :
    HasDerivAt _ _ x).deriv

private lemma deriv_sin_mul (k : ℝ) :
    deriv (fun x : ℝ ↦ Real.sin (k * x)) = fun x ↦ k * Real.cos (k * x) := by
  ext x; exact (by simpa [mul_comm] using ((hasDerivAt_id x).const_mul k).sin :
    HasDerivAt _ _ x).deriv

private lemma deriv2_cos_mul (k : ℝ) :
    deriv (deriv (fun x : ℝ ↦ Real.cos (k * x))) = fun x ↦ -(k ^ 2) * Real.cos (k * x) := by
  rw [deriv_cos_mul]; ext x
  rw [show (fun y : ℝ ↦ -k * Real.sin (k * y)) = fun y ↦ (-k) * Real.sin (k * y) by ext; ring,
    deriv_const_mul _ (by fun_prop), deriv_sin_mul]; ring

private lemma deriv2_sin_mul (k : ℝ) :
    deriv (deriv (fun x : ℝ ↦ Real.sin (k * x))) = fun x ↦ -(k ^ 2) * Real.sin (k * x) := by
  rw [deriv_sin_mul]; ext x; rw [deriv_const_mul _ (by fun_prop), deriv_cos_mul]; ring

private lemma iteratedDeriv4_cos_mul (k x : ℝ) :
    iteratedDeriv 4 (fun y : ℝ ↦ Real.cos (k * y)) x = k ^ 4 * Real.cos (k * x) := by
  have hstep : iteratedDeriv 4 (fun y : ℝ ↦ Real.cos (k * y)) x =
      deriv (deriv (deriv (deriv fun y : ℝ ↦ Real.cos (k * y)))) x := by
    simp [show (4 : ℕ) = 1 + 1 + 1 + 1 from rfl, iteratedDeriv_succ]
  rw [hstep, deriv2_cos_mul]
  have h1 : deriv (fun y : ℝ ↦ -(k ^ 2) * Real.cos (k * y)) =
      fun y ↦ -(k ^ 2) * deriv (fun z : ℝ ↦ Real.cos (k * z)) y := by
    ext y; exact deriv_const_mul _ (by fun_prop)
  rw [h1, deriv_const_mul _ (by rw [deriv_cos_mul]; fun_prop), deriv2_cos_mul]; ring

private lemma iteratedDeriv4_sin_mul (k x : ℝ) :
    iteratedDeriv 4 (fun y : ℝ ↦ Real.sin (k * y)) x = k ^ 4 * Real.sin (k * x) := by
  have hstep : iteratedDeriv 4 (fun y : ℝ ↦ Real.sin (k * y)) x =
      deriv (deriv (deriv (deriv fun y : ℝ ↦ Real.sin (k * y)))) x := by
    simp [show (4 : ℕ) = 1 + 1 + 1 + 1 from rfl, iteratedDeriv_succ]
  rw [hstep, deriv2_sin_mul]
  have h1 : deriv (fun y : ℝ ↦ -(k ^ 2) * Real.sin (k * y)) =
      fun y ↦ -(k ^ 2) * deriv (fun z : ℝ ↦ Real.sin (k * z)) y := by
    ext y; exact deriv_const_mul _ (by fun_prop)
  rw [h1, deriv_const_mul _ (by rw [deriv_sin_mul]; fun_prop), deriv2_sin_mul]; ring

/-- Exact Fourier-mode action of `kuramotoSivashinskyDetOp` on `x ↦ cos(k x)`. -/
theorem kuramotoSivashinskyDetOp_cos (ε k x : ℝ) :
    kuramotoSivashinskyDetOp ε (fun y ↦ Real.cos (k * y)) x =
      (k ^ 2 - ε * k ^ 4) * Real.cos (k * x) := by
  rw [kuramotoSivashinskyDetOp_apply, deriv2_cos_mul, iteratedDeriv4_cos_mul]; ring

/-- Exact Fourier-mode action of `kuramotoSivashinskyDetOp` on `x ↦ sin(k x)`. -/
theorem kuramotoSivashinskyDetOp_sin (ε k x : ℝ) :
    kuramotoSivashinskyDetOp ε (fun y ↦ Real.sin (k * y)) x =
      (k ^ 2 - ε * k ^ 4) * Real.sin (k * x) := by
  rw [kuramotoSivashinskyDetOp_apply, deriv2_sin_mul, iteratedDeriv4_sin_mul]; ring

/-- Exact Fourier-mode eigenvalue of the constant-velocity white-noise averaged linearized
Kuramoto–Sivashinsky operator on `x ↦ cos(k x)`. -/
theorem kuramotoSivashinskyAveragedOp_cos (ε g u₀ k x : ℝ) :
    kuramotoSivashinskyAveragedOp ε g (fun _ ↦ u₀) (fun y ↦ Real.cos (k * y)) x =
      ((1 - (g ^ 2 / 2) * u₀ ^ 2) * k ^ 2 - ε * k ^ 4) * Real.cos (k * x) := by
  have hd : DifferentiableAt ℝ (deriv fun y : ℝ ↦ Real.cos (k * y)) x := by
    rw [deriv_cos_mul]; fun_prop
  rw [kuramotoSivashinskyAveragedOp_eq_expanded (differentiableAt_const u₀) hd,
    deriv2_cos_mul, iteratedDeriv4_cos_mul, deriv_const]; ring

/-- Exact Fourier-mode eigenvalue of the constant-velocity white-noise averaged linearized
Kuramoto–Sivashinsky operator on `x ↦ sin(k x)`. -/
theorem kuramotoSivashinskyAveragedOp_sin (ε g u₀ k x : ℝ) :
    kuramotoSivashinskyAveragedOp ε g (fun _ ↦ u₀) (fun y ↦ Real.sin (k * y)) x =
      ((1 - (g ^ 2 / 2) * u₀ ^ 2) * k ^ 2 - ε * k ^ 4) * Real.sin (k * x) := by
  have hd : DifferentiableAt ℝ (deriv fun y : ℝ ↦ Real.sin (k * y)) x := by
    rw [deriv_sin_mul]; fun_prop
  rw [kuramotoSivashinskyAveragedOp_eq_expanded (differentiableAt_const u₀) hd,
    deriv2_sin_mul, iteratedDeriv4_sin_mul, deriv_const]; ring

end MultiplicativeNoiseOperators

/-! ### 2. Gaussian Exponential Moment & Itô–Wiener Isometry Propagator Identity -/

section GaussianExponentialPropagator

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Exponential moment identity `𝔼[exp(a * X)] = exp(μ * a + v * a^2 / 2)` for
`X ~ gaussianReal μ v`. -/
theorem integral_exp_mul_of_hasLaw_gaussianReal {X : Ω → ℝ} {μ : ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal μ v) P) (a : ℝ) :
    ∫ ω, Real.exp (a * X ω) ∂P = Real.exp (μ * a + (v : ℝ) * a ^ 2 / 2) := by
  have hf : Continuous fun x : ℝ ↦ Real.exp (a * x) := by fun_prop
  have hmap : ∫ ω, Real.exp (a * X ω) ∂P = ∫ x, Real.exp (a * x) ∂(P.map X) :=
    (integral_map hX.aemeasurable hf.aestronglyMeasurable).symm
  rw [hmap, hX.map_eq]
  simpa [mgf] using congrFun (mgf_fun_id_gaussianReal (μ := μ) (v := v)) a

/-- Exponential expectation identity `𝔼[exp(X)] = exp(μ + v / 2)` for `X ~ gaussianReal μ v`. -/
theorem integral_exp_of_hasLaw_gaussianReal {X : Ω → ℝ} {μ : ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal μ v) P) :
    ∫ ω, Real.exp (X ω) ∂P = Real.exp (μ + (v : ℝ) / 2) := by
  simpa using integral_exp_mul_of_hasLaw_gaussianReal hX 1

/-- Exponential integrability of `exp(a * X)` for `X ~ gaussianReal μ v`. -/
theorem integrable_exp_mul_of_hasLaw_gaussianReal {X : Ω → ℝ} {μ : ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal μ v) P) (a : ℝ) :
    Integrable (fun ω ↦ Real.exp (a * X ω)) P := by
  have hf : Continuous fun x : ℝ ↦ Real.exp (a * x) := by fun_prop
  have hint : Integrable (fun x : ℝ ↦ Real.exp (a * x)) (P.map X) := by
    rw [hX.map_eq]; exact integrable_exp_mul_gaussianReal a
  exact (integrable_map_measure hf.aestronglyMeasurable hX.aemeasurable).mp hint

/-- Canonical `L²(timeMeasure t.toNNReal)` representative of a continuous symbol `v : ℝ → ℝ`. -/
@[expose] def symbolTimeLp (v : ℝ → ℝ) (hv : Continuous v) (t : ℝ) :
    Lp ℝ 2 (TauCeti.Probability.timeMeasure t.toNNReal) :=
  (IsPreBrownianReal.memLp_continuous_timeMeasure t.toNNReal
    (g := fun s : ℝ≥0 ↦ v (s : ℝ)) (hv.comp NNReal.continuous_coe)).toLp
    (fun s : ℝ≥0 ↦ v (s : ℝ))

/-- Paley–Wiener–Zygmund stochastic integral `∫_0^t v(s) dB_s` in `Lp ℝ 2 P` of a continuous
deterministic symbol `v : ℝ → ℝ` against a pre-Brownian motion `B`. -/
@[expose] def wienerSymbolIntegral {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (v : ℝ → ℝ) (hv : Continuous v) (t : ℝ) : Lp ℝ 2 P :=
  hB.wienerIntegralL2 t.toNNReal (symbolTimeLp v hv t)

private lemma norm_sq_symbolTimeLp {v : ℝ → ℝ} (hv : Continuous v) {t : ℝ} (ht : 0 ≤ t) :
    ‖symbolTimeLp v hv t‖ ^ 2 = ∫ s in (0 : ℝ)..t, (v s) ^ 2 := by
  have hmap : (TauCeti.Probability.timeMeasure t.toNNReal).map ((↑) : ℝ≥0 → ℝ) =
      volume.restrict (Ioc (0 : ℝ) t) := by
    rw [TauCeti.Probability.timeMeasure_def, ← NNReal.comap_volume_restrict_Ioc,
      NNReal.isClosedEmbedding_coe.measurableEmbedding.map_comap, NNReal.range_coe,
      Measure.restrict_restrict measurableSet_Ici, Real.coe_toNNReal t ht,
      Set.inter_eq_right.mpr fun u (hu : u ∈ Ioc (0 : ℝ) t) ↦ Set.mem_Ici.mpr hu.1.le]
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have hmem := IsPreBrownianReal.memLp_continuous_timeMeasure t.toNNReal
    (g := fun s : ℝ≥0 ↦ v (s : ℝ)) (hv.comp NNReal.continuous_coe)
  have hae : (fun s : ℝ≥0 ↦ ⟪symbolTimeLp v hv t s, symbolTimeLp v hv t s⟫_ℝ) =ᵐ[
      TauCeti.Probability.timeMeasure t.toNNReal] fun s : ℝ≥0 ↦ (v (s : ℝ)) ^ 2 := by
    filter_upwards [hmem.coeFn_toLp] with s hs
    change ⟪(hmem.toLp _ : Lp ℝ 2 _) s, (hmem.toLp _ : Lp ℝ 2 _) s⟫_ℝ = (v (s : ℝ)) ^ 2
    rw [hs, RCLike.inner_apply, conj_trivial, sq]
  rw [integral_congr_ae hae, intervalIntegral.integral_of_le ht, ← hmap,
    integral_map NNReal.continuous_coe.measurable.aemeasurable
      (by rw [hmap]; exact ((hv.pow 2).integrableOn_Ioc).aestronglyMeasurable)]

/-- **Itô–Wiener second-moment isometry** for a continuous deterministic symbol `v : ℝ → ℝ`:
for `t ≥ 0`, `𝔼[(∫_0^t v(s) dB_s)^2] = ∫_0^t v(s)^2 ds`. -/
theorem integral_sq_wienerSymbolIntegral {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    {v : ℝ → ℝ} (hv : Continuous v) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, (wienerSymbolIntegral hB v hv t ω) ^ 2 ∂P = ∫ s in (0 : ℝ)..t, (v s) ^ 2 := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hvar := hB.variance_wienerIntegralL2 t.toNNReal (symbolTimeLp v hv t)
  rw [variance_eq_sub (Lp.memLp _), hB.integral_wienerIntegralL2_eq_zero] at hvar
  simp only [Pi.pow_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
    at hvar
  exact hvar.trans (norm_sq_symbolTimeLp hv ht)

/-- **Gaussian exponential propagator expectation identity**: for continuous symbols `c, v : ℝ → ℝ`,
coupling `g : ℝ`, and `t ≥ 0`,
`𝔼[exp(∫_0^t c(s) ds + g * ∫_0^t v(s) dB_s)] = exp(∫_0^t (c(s) + (g^2 / 2) * v(s)^2) ds)`. -/
theorem integral_exp_drift_add_wienerSymbolIntegral {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) {c v : ℝ → ℝ} (hc : Continuous c) (hv : Continuous v)
    (g : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, Real.exp ((∫ s in (0 : ℝ)..t, c s) + g * wienerSymbolIntegral hB v hv t ω) ∂P =
      Real.exp (∫ s in (0 : ℝ)..t, (c s + (g ^ 2 / 2) * (v s) ^ 2)) := by
  have hlaw : HasLaw (wienerSymbolIntegral hB v hv t)
      (gaussianReal 0 (‖symbolTimeLp v hv t‖₊ ^ 2)) P :=
    hB.hasLaw_wienerIntegralL2 t.toNNReal (symbolTimeLp v hv t)
  have hexp_split : (fun ω ↦ Real.exp ((∫ s in (0 : ℝ)..t, c s) +
      g * wienerSymbolIntegral hB v hv t ω)) =
      fun ω ↦ Real.exp (∫ s in (0 : ℝ)..t, c s) *
        Real.exp (g * wienerSymbolIntegral hB v hv t ω) := by ext ω; exact Real.exp_add _ _
  rw [hexp_split, MeasureTheory.integral_const_mul, integral_exp_mul_of_hasLaw_gaussianReal hlaw g]
  simp only [zero_mul, zero_add, NNReal.coe_pow, coe_nnNorm, norm_sq_symbolTimeLp hv ht,
    ← Real.exp_add]
  congr 1
  rw [intervalIntegral.integral_add (hc.intervalIntegrable 0 t)
      ((by fun_prop : Continuous fun s ↦ (g ^ 2 / 2) * (v s) ^ 2).intervalIntegrable 0 t),
    intervalIntegral.integral_const_mul]; ring

/-- The ensemble-averaged scalar propagator
`Ψ(t) = exp(∫_0^t (c(s) + (g^2 / 2) v(s)^2) ds) • T_I` in any real normed space `E` satisfies
`Ψ'(t) = (c(t) + (g^2 / 2) v(t)^2) • Ψ(t)` with `Ψ(0) = T_I`. -/
theorem hasDerivAt_scalarAveragedPropagator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c v : ℝ → ℝ} (hc : Continuous c) (hv : Continuous v) (g : ℝ) (T_I : E) (t : ℝ) :
    HasDerivAt
      (fun r ↦ Real.exp (∫ s in (0 : ℝ)..r, (c s + (g ^ 2 / 2) * (v s) ^ 2)) • T_I)
      ((c t + (g ^ 2 / 2) * (v t) ^ 2) •
        (Real.exp (∫ s in (0 : ℝ)..t, (c s + (g ^ 2 / 2) * (v s) ^ 2)) • T_I)) t := by
  have hcont : Continuous fun s : ℝ ↦ c s + (g ^ 2 / 2) * (v s) ^ 2 := by fun_prop
  refine ((hcont.integral_hasStrictDerivAt 0 t).hasDerivAt.exp.smul_const T_I).congr_deriv ?_
  rw [mul_comm, mul_smul]

private lemma scalarAveragedPropagator_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c v : ℝ → ℝ) (g : ℝ) (T_I : E) :
    Real.exp (∫ s in (0 : ℝ)..0, (c s + (g ^ 2 / 2) * (v s) ^ 2)) • T_I = T_I := by simp

end GaussianExponentialPropagator

/-! ### 3. Ordered $n$-Simplex $\Omega_n(t)$, Iterated Integrals, and Picard–Dyson Expansion -/

section OrderedTimeSimplex

/-- The time-ordered $n$-simplex `Ω_n(t) = {s : Fin n → ℝ | 0 ≤ s_0 ≤ ⋯ ≤ s_{n-1} ≤ t}`. -/
@[expose] def orderedTimeSimplex (n : ℕ) (t : ℝ) : Set (Fin n → ℝ) :=
  {s | (∀ i : Fin n, 0 ≤ s i ∧ s i ≤ t) ∧ Monotone s}

theorem orderedTimeSimplex_def (n : ℕ) (t : ℝ) :
    orderedTimeSimplex n t = {s | (∀ i : Fin n, 0 ≤ s i ∧ s i ≤ t) ∧ Monotone s} := rfl

@[simp, grind =] theorem mem_orderedTimeSimplex {n : ℕ} {t : ℝ} {s : Fin n → ℝ} :
    s ∈ orderedTimeSimplex n t ↔ (∀ i : Fin n, 0 ≤ s i ∧ s i ≤ t) ∧ Monotone s := Iff.rfl

@[simp] theorem orderedTimeSimplex_zero (t : ℝ) : orderedTimeSimplex 0 t = Set.univ := by
  ext s; simp [orderedTimeSimplex, Monotone]

theorem isClosed_orderedTimeSimplex (n : ℕ) (t : ℝ) : IsClosed (orderedTimeSimplex n t) := by
  have h1 : IsClosed {s : Fin n → ℝ | ∀ i : Fin n, 0 ≤ s i ∧ s i ≤ t} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦
      (isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_le (continuous_apply i) continuous_const)
  have h2 : IsClosed {s : Fin n → ℝ | Monotone s} := by
    simp only [Monotone, Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_le (continuous_apply i) (continuous_apply j)
  exact h1.inter h2

theorem measurableSet_orderedTimeSimplex (n : ℕ) (t : ℝ) :
    MeasurableSet (orderedTimeSimplex n t) := (isClosed_orderedTimeSimplex n t).measurableSet

theorem orderedTimeSimplex_subset_pi_Icc (n : ℕ) (t : ℝ) :
    orderedTimeSimplex n t ⊆ Set.pi Set.univ (fun _ : Fin n ↦ Icc 0 t) := fun _ hs i _ ↦ hs.1 i

theorem isCompact_orderedTimeSimplex (n : ℕ) (t : ℝ) : IsCompact (orderedTimeSimplex n t) :=
  (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
    (isClosed_orderedTimeSimplex n t) (orderedTimeSimplex_subset_pi_Icc n t)

theorem snoc_mem_orderedTimeSimplex_iff {n : ℕ} {t u : ℝ} {s : Fin n → ℝ} :
    Fin.snoc (α := fun _ ↦ ℝ) s u ∈ orderedTimeSimplex (n + 1) t ↔
      (0 ≤ u ∧ u ≤ t) ∧ s ∈ orderedTimeSimplex n u := by
  constructor
  · rintro ⟨hb, hmono⟩
    refine ⟨?_, ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩⟩
    · have hl := hb (Fin.last n); rwa [Fin.snoc_last] at hl
    · have hc := (hb i.castSucc).1; rw [Fin.snoc_castSucc] at hc
      have hle := hmono (Fin.le_last i.castSucc); rw [Fin.snoc_castSucc, Fin.snoc_last] at hle
      exact ⟨hc, hle⟩
    · have hle := hmono (Fin.castSucc_le_castSucc_iff.mpr hij)
      rwa [Fin.snoc_castSucc, Fin.snoc_castSucc] at hle
  · rintro ⟨⟨hu0, hut⟩, ⟨hsb, hsmono⟩⟩
    refine ⟨fun i ↦ i.lastCases
      (motive := fun i ↦ 0 ≤ Fin.snoc (α := fun _ ↦ ℝ) s u i ∧
        Fin.snoc (α := fun _ ↦ ℝ) s u i ≤ t) ?_ (fun j ↦ ?_), fun i j hij ↦ ?_⟩
    · rw [Fin.snoc_last]; exact ⟨hu0, hut⟩
    · rw [Fin.snoc_castSucc]; exact ⟨(hsb j).1, (hsb j).2.trans hut⟩
    · revert hij
      refine i.lastCases (motive := fun i ↦ i ≤ j →
        Fin.snoc (α := fun _ ↦ ℝ) s u i ≤ Fin.snoc (α := fun _ ↦ ℝ) s u j) ?_ fun i₀ ↦ ?_
      · intro hlast; rw [le_antisymm (Fin.le_last j) hlast]
      · refine j.lastCases (motive := fun j ↦ i₀.castSucc ≤ j →
          Fin.snoc (α := fun _ ↦ ℝ) s u i₀.castSucc ≤ Fin.snoc (α := fun _ ↦ ℝ) s u j) ?_ ?_
        · intro _; rw [Fin.snoc_castSucc, Fin.snoc_last]; exact (hsb i₀).2
        · intro j₀ hij₀; rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hsmono (Fin.castSucc_le_castSucc_iff.mp hij₀)

private lemma continuous_snoc_pair (n : ℕ) :
    Continuous fun p : ℝ × (Fin n → ℝ) ↦ Fin.snoc (α := fun _ ↦ ℝ) p.2 p.1 := by
  refine continuous_pi fun i ↦ i.lastCases (motive := fun i ↦
    Continuous fun p : ℝ × (Fin n → ℝ) ↦ Fin.snoc (α := fun _ ↦ ℝ) p.2 p.1 i) ?_ fun j ↦ ?_
  · change Continuous fun p : ℝ × (Fin n → ℝ) ↦ Fin.snoc (α := fun _ ↦ ℝ) p.2 p.1 (Fin.last n)
    simp only [Fin.snoc_last]; exact continuous_fst
  · change Continuous fun p : ℝ × (Fin n → ℝ) ↦ Fin.snoc (α := fun _ ↦ ℝ) p.2 p.1 j.castSucc
    simp only [Fin.snoc_castSucc]; fun_prop

private lemma continuous_snoc_const_right (n : ℕ) (u : ℝ) :
    Continuous fun s : Fin n → ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) s u :=
  (continuous_snoc_pair n).comp (continuous_const.prodMk continuous_id)

section IteratedIntegralAPI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Iterated simplex integral of `f : (Fin n → ℝ) → E` over `0 ≤ s_0 ≤ ⋯ ≤ s_{n-1} ≤ t`. -/
@[expose] def simplexIteratedIntegral : ∀ (n : ℕ), ℝ → ((Fin n → ℝ) → E) → E
  | 0, _, f => f Fin.elim0
  | n + 1, t, f =>
    ∫ u in (0 : ℝ)..t, simplexIteratedIntegral n u (fun s ↦ f (Fin.snoc (α := fun _ ↦ ℝ) s u))

@[simp, grind =] theorem simplexIteratedIntegral_zero (t : ℝ) (f : (Fin 0 → ℝ) → E) :
    simplexIteratedIntegral 0 t f = f Fin.elim0 := rfl

theorem simplexIteratedIntegral_succ (n : ℕ) (t : ℝ) (f : (Fin (n + 1) → ℝ) → E) :
    simplexIteratedIntegral (n + 1) t f =
      ∫ u in (0 : ℝ)..t, simplexIteratedIntegral n u
        (fun s ↦ f (Fin.snoc (α := fun _ ↦ ℝ) s u)) := rfl

@[simp] theorem simplexIteratedIntegral_succ_zero (n : ℕ) (f : (Fin (n + 1) → ℝ) → E) :
    simplexIteratedIntegral (n + 1) 0 f = 0 := by simp [simplexIteratedIntegral_succ]

/-- Joint continuity of `simplexIteratedIntegral` in a parameter `x : X` and upper limit `t : ℝ`. -/
theorem continuous_parametric_simplexIteratedIntegral {X : Type*} [TopologicalSpace X]
    (n : ℕ) {f : X → (Fin n → ℝ) → E} (hf : Continuous (Function.uncurry f)) :
    Continuous fun p : X × ℝ ↦ simplexIteratedIntegral n p.2 (f p.1) := by
  induction n generalizing X with
  | zero =>
    change Continuous fun p : X × ℝ ↦ Function.uncurry f (p.1, Fin.elim0)
    exact hf.comp (continuous_fst.prodMk continuous_const)
  | succ n ih =>
    simp_rw [simplexIteratedIntegral_succ]
    let g : (X × ℝ) → (Fin n → ℝ) → E := fun q s ↦ f q.1 (Fin.snoc (α := fun _ ↦ ℝ) s q.2)
    have hg : Continuous (Function.uncurry g) :=
      hf.comp ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snoc_pair n).comp ((continuous_snd.comp continuous_fst).prodMk
          continuous_snd)))
    exact intervalIntegral.continuous_parametric_primitive_of_continuous
      (f := fun x u ↦ simplexIteratedIntegral n u (g (x, u)))
      ((ih hg).comp (continuous_id.prodMk continuous_snd))

theorem continuous_simplexIteratedIntegral (n : ℕ) {f : (Fin n → ℝ) → E} (hf : Continuous f) :
    Continuous fun t : ℝ ↦ simplexIteratedIntegral n t f :=
  (continuous_parametric_simplexIteratedIntegral (X := Unit) n (f := fun _ ↦ f)
    (hf.comp continuous_snd)).comp
    ((continuous_const : Continuous fun _ : ℝ ↦ ()).prodMk continuous_id)

/-- Continuous linear maps commute with `simplexIteratedIntegral` on continuous integrands. -/
theorem simplexIteratedIntegral_clm_comp {F : Type*} [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : E →L[ℝ] F) (n : ℕ) (t : ℝ) {f : (Fin n → ℝ) → E} (hf : Continuous f) :
    L (simplexIteratedIntegral n t f) = simplexIteratedIntegral n t (fun s ↦ L (f s)) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [simplexIteratedIntegral_succ, simplexIteratedIntegral_succ]
    have hcont : Continuous fun u ↦
        simplexIteratedIntegral n u (fun s ↦ f (Fin.snoc (α := fun _ ↦ ℝ) s u)) :=
      (continuous_parametric_simplexIteratedIntegral (X := ℝ) n
        (f := fun u s ↦ f (Fin.snoc (α := fun _ ↦ ℝ) s u)) (hf.comp (continuous_snoc_pair n))).comp
        (continuous_id.prodMk continuous_id)
    rw [← L.intervalIntegral_comp_comm (hcont.intervalIntegrable 0 t)]
    exact intervalIntegral.integral_congr fun u _ ↦ ih u (hf.comp (continuous_snoc_const_right n u))

/-- Exact evaluation `simplexIteratedIntegral n t (fun _ ↦ c) = (t ^ n / n !) • c`. -/
theorem simplexIteratedIntegral_const [CompleteSpace E] (n : ℕ) (t : ℝ) (c : E) :
    simplexIteratedIntegral n t (fun _ ↦ c) = (t ^ n / (n ! : ℝ)) • c := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [simplexIteratedIntegral_succ]; simp_rw [ih]
    rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_div, integral_pow,
      zero_pow (Nat.succ_ne_zero n), sub_zero, Nat.factorial_succ]
    congr 1; push_cast; field_simp

/-- Norm bound on `simplexIteratedIntegral n t f` for `0 ≤ t`. -/
theorem norm_simplexIteratedIntegral_le (n : ℕ) {t M : ℝ} (ht : 0 ≤ t)
    {f : (Fin n → ℝ) → E} (hf : Continuous f) (hfM : ∀ s ∈ orderedTimeSimplex n t, ‖f s‖ ≤ M) :
    ‖simplexIteratedIntegral n t f‖ ≤ M * t ^ n / (n ! : ℝ) := by
  induction n generalizing t with
  | zero => simpa using hfM Fin.elim0 (by simp)
  | succ n ih =>
    rw [simplexIteratedIntegral_succ]
    have hbd : ∀ u ∈ Ioc (0 : ℝ) t,
        ‖simplexIteratedIntegral n u (fun s ↦ f (Fin.snoc (α := fun _ ↦ ℝ) s u))‖ ≤
          M * u ^ n / (n ! : ℝ) :=
      fun u hu ↦ ih hu.1.le (hf.comp (continuous_snoc_const_right n u)) fun s hs ↦
        hfM (Fin.snoc (α := fun _ ↦ ℝ) s u)
          (snoc_mem_orderedTimeSimplex_iff.mpr ⟨⟨hu.1.le, hu.2⟩, hs⟩)
    refine (intervalIntegral.norm_integral_le_of_norm_le ht (ae_of_all _ hbd)
      ((by fun_prop : Continuous fun u : ℝ ↦ M * u ^ n / (n ! : ℝ)).intervalIntegrable 0
        t)).trans_eq ?_
    have hint : (∫ u in (0 : ℝ)..t, M * u ^ n / (n ! : ℝ)) =
        (M / (n ! : ℝ)) * ∫ u in (0 : ℝ)..t, u ^ n := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun u _ ↦ by ring
    rw [hint, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero, Nat.factorial_succ]
    push_cast; field_simp

/-- General bridge from Lebesgue set integration on `orderedTimeSimplex n t` to
`simplexIteratedIntegral` for any `IntegrableOn` integrand on `orderedTimeSimplex n t`. -/
theorem setIntegral_orderedTimeSimplex_eq_simplexIteratedIntegral_of_integrableOn
    [CompleteSpace E] (n : ℕ) {t : ℝ} (ht : 0 ≤ t) {f : (Fin n → ℝ) → E}
    (hf : IntegrableOn f (orderedTimeSimplex n t) volume) :
    (∫ s in orderedTimeSimplex n t, f s) = simplexIteratedIntegral n t f := by
  induction n generalizing t with
  | zero =>
    rw [orderedTimeSimplex_zero, Measure.restrict_univ,
      Measure.volume_pi_eq_dirac Fin.elim0, integral_dirac, simplexIteratedIntegral_zero]
  | succ n ih =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)).symm
    have hmp : MeasurePreserving e (volume.prod volume) volume :=
      (MeasureTheory.volume_preserving_piFinSuccAbove
        (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)).symm
    have he_apply (p : ℝ × (Fin n → ℝ)) : e p = Fin.snoc (α := fun _ ↦ ℝ) p.2 p.1 := by
      ext i
      refine i.lastCases
        (motive := fun i ↦ e p i = Fin.snoc (α := fun _ ↦ ℝ) p.2 p.1 i) ?_ fun j ↦ ?_
      · simp [e, MeasurableEquiv.piFinSuccAbove]
      · simp [e, MeasurableEquiv.piFinSuccAbove]
    let S : Set (ℝ × (Fin n → ℝ)) := {p | (0 ≤ p.1 ∧ p.1 ≤ t) ∧ p.2 ∈ orderedTimeSimplex n p.1}
    have hpre : e ⁻¹' orderedTimeSimplex (n + 1) t = S := by
      ext ⟨u, s⟩
      change e (u, s) ∈ orderedTimeSimplex (n + 1) t ↔
        (0 ≤ u ∧ u ≤ t) ∧ s ∈ orderedTimeSimplex n u
      rw [he_apply, snoc_mem_orderedTimeSimplex_iff]
    have hS_meas : MeasurableSet S :=
      hpre ▸ e.measurable (measurableSet_orderedTimeSimplex (n + 1) t)
    have hint_S : Integrable (S.indicator (fun p ↦ f (e p))) (volume.prod volume) := by
      have h1 : Integrable ((orderedTimeSimplex (n + 1) t).indicator f) volume :=
        (integrable_indicator_iff (measurableSet_orderedTimeSimplex (n + 1) t)).mpr hf
      refine ((hmp.integrable_comp h1.aestronglyMeasurable).mpr h1).congr (ae_of_all _ fun p ↦ ?_)
      by_cases hp : p ∈ S
      · have hm : e p ∈ orderedTimeSimplex (n + 1) t := by rwa [← Set.mem_preimage, hpre]
        simp [hp, hm]
      · have hm : e p ∉ orderedTimeSimplex (n + 1) t := by rwa [← Set.mem_preimage, hpre]
        simp [hp, hm]
    have hae_eq : (fun u : ℝ ↦ ∫ s, S.indicator (fun p ↦ f (e p)) (u, s)) =ᵐ[volume]
        (Icc 0 t).indicator
          (fun v ↦ simplexIteratedIntegral n v (fun s ↦ f (Fin.snoc (α := fun _ ↦ ℝ) s v))) := by
      filter_upwards [hint_S.prod_right_ae] with u hu_int
      by_cases hu : u ∈ Icc 0 t
      · have hind_eq : (fun s : Fin n → ℝ ↦ S.indicator (fun p ↦ f (e p)) (u, s)) =
            (orderedTimeSimplex n u).indicator (fun s ↦ f (Fin.snoc (α := fun _ ↦ ℝ) s u)) := by
          ext s; by_cases hs : s ∈ orderedTimeSimplex n u
          · have hmem : (u, s) ∈ S := ⟨hu, hs⟩; simp [hmem, hs, he_apply]
          · have hmem : (u, s) ∉ S := fun h ↦ hs h.2; simp [hmem, hs]
        rw [hind_eq] at hu_int ⊢
        rw [MeasureTheory.integral_indicator (measurableSet_orderedTimeSimplex n u),
          Set.indicator_of_mem hu]
        exact ih hu.1 ((integrable_indicator_iff (measurableSet_orderedTimeSimplex n u)).mp hu_int)
      · have hind_zero : (fun s : Fin n → ℝ ↦ S.indicator (fun p ↦ f (e p)) (u, s)) =
            fun _ ↦ (0 : E) := by
          ext s; have hmem : (u, s) ∉ S := fun h ↦ hu h.1; simp [hmem]
        rw [hind_zero, MeasureTheory.integral_zero, Set.indicator_of_notMem hu]
    rw [← hmp.setIntegral_preimage_emb e.measurableEmbedding f (orderedTimeSimplex (n + 1) t),
      hpre, ← MeasureTheory.integral_indicator hS_meas, MeasureTheory.integral_prod _ hint_S,
      integral_congr_ae hae_eq, MeasureTheory.integral_indicator measurableSet_Icc,
      MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht,
      ← simplexIteratedIntegral_succ]

/-- **Equivalence of Lebesgue set integration on `orderedTimeSimplex n t` and
`simplexIteratedIntegral`** for continuous `f`. -/
theorem setIntegral_orderedTimeSimplex_eq_simplexIteratedIntegral [CompleteSpace E]
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) {f : (Fin n → ℝ) → E} (hf : Continuous f) :
    (∫ s in orderedTimeSimplex n t, f s) = simplexIteratedIntegral n t f :=
  setIntegral_orderedTimeSimplex_eq_simplexIteratedIntegral_of_integrableOn n ht
    (hf.continuousOn.integrableOn_compact (isCompact_orderedTimeSimplex n t))

end IteratedIntegralAPI

/-- Real Lebesgue volume `volume.real (orderedTimeSimplex n t) = t^n / n!` for `t ≥ 0`. -/
theorem measureReal_orderedTimeSimplex (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    volume.real (orderedTimeSimplex n t) = t ^ n / (n ! : ℝ) := by
  have h1 := setIntegral_orderedTimeSimplex_eq_simplexIteratedIntegral n ht
    (continuous_const : Continuous fun _ : Fin n → ℝ ↦ (1 : ℝ))
  simpa [setIntegral_const, simplexIteratedIntegral_const] using h1

/-- Extended-real Lebesgue measure `volume (orderedTimeSimplex n t) = ENNReal.ofReal (t^n / n!)`. -/
theorem volume_orderedTimeSimplex (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    volume (orderedTimeSimplex n t) = ENNReal.ofReal (t ^ n / (n ! : ℝ)) := by
  rw [← ENNReal.ofReal_toReal (isCompact_orderedTimeSimplex n t).measure_lt_top.ne,
    ← measureReal_def, measureReal_orderedTimeSimplex n ht]

/-- Time-ordered Banach-algebra product `A(s_{n-1}) * ⋯ * A(s_0)` along `s : Fin n → ℝ`. -/
@[expose] def timeOrderedProduct {B : Type*} [One B] [Mul B] (A : ℝ → B) :
    ∀ (n : ℕ), (Fin n → ℝ) → B
  | 0, _ => 1
  | n + 1, s => A (s (Fin.last n)) * timeOrderedProduct A n (Fin.init s)

@[simp, grind =] theorem timeOrderedProduct_zero {B : Type*} [One B] [Mul B]
    (A : ℝ → B) (s : Fin 0 → ℝ) : timeOrderedProduct A 0 s = 1 := rfl

theorem timeOrderedProduct_succ {B : Type*} [One B] [Mul B] (A : ℝ → B) (n : ℕ)
    (s : Fin (n + 1) → ℝ) :
    timeOrderedProduct A (n + 1) s = A (s (Fin.last n)) * timeOrderedProduct A n (Fin.init s) := rfl

@[simp, grind =] theorem timeOrderedProduct_snoc {B : Type*} [One B] [Mul B] (A : ℝ → B) (n : ℕ)
    (s : Fin n → ℝ) (u : ℝ) :
    timeOrderedProduct A (n + 1) (Fin.snoc (α := fun _ ↦ ℝ) s u) =
      A u * timeOrderedProduct A n s := by simp [timeOrderedProduct_succ]

theorem continuous_timeOrderedProduct {B : Type*} [NormedRing B] {A : ℝ → B}
    (hA : Continuous A) (n : ℕ) : Continuous (timeOrderedProduct A n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    rw [funext (timeOrderedProduct_succ A n)]
    exact (hA.comp (continuous_apply (Fin.last n))).mul
      (ih.comp (continuous_pi fun j ↦ continuous_apply j.castSucc))

section DysonPropagatorBridge

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]

/-- The `n`-th term of the left Dyson series `TauCeti.dysonSeriesLeft A`. -/
@[expose] def dysonTermLeft (A : ℝ → B) (n : ℕ) (t : ℝ) : B :=
  MulOpposite.unop (TauCeti.dysonTerm (fun s ↦ MulOpposite.op (A s)) n t)

@[simp, grind =] theorem dysonTermLeft_zero (A : ℝ → B) (t : ℝ) : dysonTermLeft A 0 t = 1 := by
  simp [dysonTermLeft]

theorem dysonTermLeft_succ [CompleteSpace B] {A : ℝ → B} (hA : Continuous A) (n : ℕ) (t : ℝ) :
    dysonTermLeft A (n + 1) t = ∫ u in (0 : ℝ)..t, A u * dysonTermLeft A n u := by
  rw [dysonTermLeft, TauCeti.dysonTerm_succ]
  have hop : Continuous fun s ↦ MulOpposite.op (A s) := MulOpposite.continuous_op.comp hA
  exact ((MulOpposite.opContinuousLinearEquiv ℝ (M := B)).symm.toContinuousLinearMap
    |>.intervalIntegral_comp_comm
      (((TauCeti.continuous_dysonTerm hop n).mul hop).intervalIntegrable 0 t)).symm

/-- **Iterated-simplex identification of the left Dyson terms**. -/
theorem dysonTermLeft_eq_simplexIteratedIntegral [CompleteSpace B] {A : ℝ → B} (hA : Continuous A)
    (n : ℕ) (t : ℝ) :
    dysonTermLeft A n t = simplexIteratedIntegral n t (timeOrderedProduct A n) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [dysonTermLeft_succ hA, simplexIteratedIntegral_succ]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [ih u]; simp_rw [timeOrderedProduct_snoc]
    exact simplexIteratedIntegral_clm_comp (ContinuousLinearMap.mul ℝ B (A u)) n u
      (continuous_timeOrderedProduct hA n)

/-- **Set-integral identification on `orderedTimeSimplex`** for `t ≥ 0`. -/
theorem dysonTermLeft_eq_setIntegral_orderedTimeSimplex [CompleteSpace B] {A : ℝ → B}
    (hA : Continuous A) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    dysonTermLeft A n t = ∫ s in orderedTimeSimplex n t, timeOrderedProduct A n s := by
  rw [dysonTermLeft_eq_simplexIteratedIntegral hA,
    setIntegral_orderedTimeSimplex_eq_simplexIteratedIntegral n ht
      (continuous_timeOrderedProduct hA n)]

/-- **Norm-convergent Picard–Dyson expansion over `orderedTimeSimplex`**. -/
theorem hasSum_dysonSeriesLeft_orderedTimeSimplex [CompleteSpace B] {A : ℝ → B}
    (hA : Continuous A) {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun n ↦ ∫ s in orderedTimeSimplex n t, timeOrderedProduct A n s)
      (TauCeti.dysonSeriesLeft A t) := by
  simp_rw [← dysonTermLeft_eq_setIntegral_orderedTimeSimplex hA _ ht]
  have hop := TauCeti.hasSum_dysonSeries (MulOpposite.continuous_op.comp hA) t
  have htarget : (MulOpposite.opContinuousLinearEquiv ℝ (M := B)).symm
      (TauCeti.dysonSeries (fun s ↦ MulOpposite.op (A s)) t) = TauCeti.dysonSeriesLeft A t := by
    rw [← TauCeti.op_dysonSeriesLeft]; rfl
  rw [← htarget]
  exact (MulOpposite.opContinuousLinearEquiv ℝ (M := B)).symm.toContinuousLinearMap.hasSum hop

end DysonPropagatorBridge

end OrderedTimeSimplex

/-! ### 4. Regularized Correlation Kernels, Diagonal Duplication, and Simplex Delta Contraction -/

section SimplexDeltaContraction

/-- Even nonnegative unit-mass probability density `ρ : ℝ → ℝ` generating approximate-identity
symmetric correlation kernels `ρ_ε(u) = ε⁻¹ * ρ(u / ε)`. -/
structure IsSymmetricCorrelationKernel (ρ : ℝ → ℝ) : Prop where
  nonneg : ∀ u, 0 ≤ ρ u
  even : Function.Even ρ
  integrable : Integrable ρ volume
  integral_eq_one : ∫ u : ℝ, ρ u = 1

/-- Rescaled correlation kernel `ρ_ε(u) = ε⁻¹ * ρ(u / ε)`. -/
@[expose] def rescaledKernel (ρ : ℝ → ℝ) (ε u : ℝ) : ℝ := ε⁻¹ * ρ (u / ε)

theorem rescaledKernel_def (ρ : ℝ → ℝ) (ε : ℝ) :
    rescaledKernel ρ ε = fun u ↦ ε⁻¹ * ρ (u / ε) := rfl

@[simp, grind =] theorem rescaledKernel_apply (ρ : ℝ → ℝ) (ε u : ℝ) :
    rescaledKernel ρ ε u = ε⁻¹ * ρ (u / ε) := rfl

/-- Unit-scale stationary Ornstein–Uhlenbeck correlation density `ρ_OU(u) = (1 / 2) * exp(-|u|)`. -/
@[expose] def ouBaseKernel (u : ℝ) : ℝ := (1 / 2 : ℝ) * Real.exp (-|u|)

theorem ouBaseKernel_def : ouBaseKernel = fun u ↦ (1 / 2 : ℝ) * Real.exp (-|u|) := rfl

@[simp, grind =] theorem ouBaseKernel_apply (u : ℝ) :
    ouBaseKernel u = (1 / 2 : ℝ) * Real.exp (-|u|) := rfl

/-- Stationary Ornstein–Uhlenbeck correlation function `R_γ(u) = (g^2 * γ / 2) * exp(-γ * |u|)`. -/
@[expose] def ouCorrelationFunction (g γ u : ℝ) : ℝ := (g ^ 2 * γ / 2) * Real.exp (-γ * |u|)

theorem ouCorrelationFunction_def (g γ : ℝ) :
    ouCorrelationFunction g γ = fun u ↦ (g ^ 2 * γ / 2) * Real.exp (-γ * |u|) := rfl

@[simp, grind =] theorem ouCorrelationFunction_apply (g γ u : ℝ) :
    ouCorrelationFunction g γ u = (g ^ 2 * γ / 2) * Real.exp (-γ * |u|) := rfl

/-- For `γ > 0`, `g^2 * rescaledKernel ouBaseKernel γ⁻¹ u = ouCorrelationFunction g γ u`. -/
theorem mul_rescaledKernel_ouBaseKernel (g : ℝ) {γ : ℝ} (hγ : 0 < γ) (u : ℝ) :
    g ^ 2 * rescaledKernel ouBaseKernel γ⁻¹ u = ouCorrelationFunction g γ u := by
  rw [rescaledKernel_apply, ouBaseKernel_apply, ouCorrelationFunction_apply, inv_inv,
    div_inv_eq_mul, abs_mul, abs_of_pos hγ, show -(|u| * γ) = -γ * |u| by ring]
  ring

/-- `ouBaseKernel` is a genuine symmetric unit-mass correlation kernel. -/
theorem isSymmetricCorrelationKernel_ouBaseKernel :
    IsSymmetricCorrelationKernel ouBaseKernel where
  nonneg u := by rw [ouBaseKernel_apply]; positivity
  even u := by simp [ouBaseKernel_apply]
  integrable := by
    have hi1 : Integrable ((Ioi (0 : ℝ)).indicator fun x : ℝ ↦ Real.exp (-x)) volume :=
      (integrable_indicator_iff measurableSet_Ioi).mpr (integrableOn_exp_neg_Ioi 0)
    have hi2 : Integrable ((Iic (0 : ℝ)).indicator fun x : ℝ ↦ Real.exp x) volume := by
      refine hi1.comp_neg.congr ?_
      filter_upwards [ae_iff.mpr (show volume {x : ℝ | ¬x ≠ 0} = 0 by simp)] with x hx0
      rcases lt_or_gt_of_ne hx0 with hlt | hgt
      · have hp : -x ∈ Ioi (0 : ℝ) := Set.mem_Ioi.mpr (neg_pos.mpr hlt)
        have hm : x ∈ Iic (0 : ℝ) := Set.mem_Iic.mpr hlt.le
        rw [Set.indicator_of_mem hp, Set.indicator_of_mem hm, neg_neg]
      · have hnp : -x ∉ Ioi (0 : ℝ) := fun h ↦ (not_lt.mpr (neg_nonpos.mpr hgt.le)) h
        have hnm : x ∉ Iic (0 : ℝ) := not_le.mpr hgt
        rw [Set.indicator_of_notMem hnp, Set.indicator_of_notMem hnm]
    have hsplit : ouBaseKernel = fun u : ℝ ↦ (1 / 2 : ℝ) *
        ((Iic (0 : ℝ)).indicator (fun x ↦ Real.exp x) u +
         (Ioi (0 : ℝ)).indicator (fun x ↦ Real.exp (-x)) u) := by
      ext u; rw [ouBaseKernel_apply]; rcases le_or_gt u 0 with hu | hu
      · simp [hu, not_lt.mpr hu, abs_of_nonpos hu]
      · simp [hu, not_le.mpr hu, abs_of_pos hu]
    rw [hsplit]; exact (hi2.add hi1).const_mul (1 / 2)
  integral_eq_one := by
    let g : ℝ → ℝ := fun y ↦ (1 / 2 : ℝ) * Real.exp (-y)
    change (∫ u : ℝ, g |u|) = 1
    rw [integral_comp_abs (f := g)]; dsimp [g]
    rw [MeasureTheory.integral_const_mul, integral_exp_neg_Ioi_zero]; ring

/-- Every symmetric unit-mass correlation kernel has half-line integral `∫_{u > 0} ρ(u) du = 1 / 2`.
-/
theorem IsSymmetricCorrelationKernel.integral_Ioi_zero {ρ : ℝ → ℝ}
    (hρ : IsSymmetricCorrelationKernel ρ) : (∫ u in Ioi (0 : ℝ), ρ u) = 1 / 2 := by
  have habs : (fun u : ℝ ↦ ρ |u|) = ρ := by
    ext u; rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu]
    · rw [abs_of_nonpos hu, hρ.even u]
  have htwo : ∫ u : ℝ, ρ u = 2 * ∫ u in Ioi (0 : ℝ), ρ u := by
    conv_lhs => rw [← habs]
    exact integral_comp_abs (f := ρ)
  linarith [hρ.integral_eq_one]

theorem IsSymmetricCorrelationKernel.rescaled_nonneg {ρ : ℝ → ℝ}
    (hρ : IsSymmetricCorrelationKernel ρ) {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    0 ≤ rescaledKernel ρ ε u := mul_nonneg (inv_nonneg.mpr hε.le) (hρ.nonneg _)

theorem IsSymmetricCorrelationKernel.rescaled_even {ρ : ℝ → ℝ}
    (hρ : IsSymmetricCorrelationKernel ρ) (ε : ℝ) : Function.Even (rescaledKernel ρ ε) := fun u ↦ by
  rw [rescaledKernel_apply, rescaledKernel_apply, neg_div, hρ.even (u / ε)]

theorem IsSymmetricCorrelationKernel.integrable_rescaled {ρ : ℝ → ℝ}
    (hρ : IsSymmetricCorrelationKernel ρ) {ε : ℝ} (hε : 0 < ε) :
    Integrable (rescaledKernel ρ ε) volume := by
  simpa [rescaledKernel_def, div_eq_mul_inv] using
    (hρ.integrable.comp_mul_right' (inv_ne_zero hε.ne')).const_mul ε⁻¹

theorem IsSymmetricCorrelationKernel.integral_rescaled {ρ : ℝ → ℝ}
    (hρ : IsSymmetricCorrelationKernel ρ) {ε : ℝ} (hε : 0 < ε) :
    (∫ u : ℝ, rescaledKernel ρ ε u) = 1 := by
  rw [rescaledKernel_def, MeasureTheory.integral_const_mul, Measure.integral_comp_div,
    abs_of_pos hε, smul_eq_mul, hρ.integral_eq_one, mul_one, inv_mul_cancel₀ hε.ne']

theorem IsSymmetricCorrelationKernel.rescaled {ρ : ℝ → ℝ}
    (hρ : IsSymmetricCorrelationKernel ρ) {ε : ℝ} (hε : 0 < ε) :
    IsSymmetricCorrelationKernel (rescaledKernel ρ ε) :=
  ⟨hρ.rescaled_nonneg hε, hρ.rescaled_even ε, hρ.integrable_rescaled hε, hρ.integral_rescaled hε⟩

theorem IsSymmetricCorrelationKernel.integral_rescaled_Ioi {ρ : ℝ → ℝ}
    (_hρ : IsSymmetricCorrelationKernel ρ) {ε : ℝ} (hε : 0 < ε) (δ : ℝ) :
    (∫ u in Ioi δ, rescaledKernel ρ ε u) = ∫ w in Ioi (δ / ε), ρ w := by
  simpa [rescaledKernel_apply, div_eq_mul_inv, MeasureTheory.integral_const_mul, smul_eq_mul]
    using integral_comp_mul_right_Ioi' ρ δ (inv_pos.mpr hε)

/-- As `ε → 0⁺`, the tail integral `∫_{u > δ} ρ_ε(u) du` vanishes for every `δ > 0`. -/
theorem IsSymmetricCorrelationKernel.tendsto_integral_rescaled_Ioi_zero {ρ : ℝ → ℝ}
    (hρ : IsSymmetricCorrelationKernel ρ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun ε : ℝ ↦ ∫ u in Ioi δ, rescaledKernel ρ ε u) (𝓝[>] 0) (𝓝 0) := by
  have heq : (fun ε : ℝ ↦ ∫ u in Ioi δ, rescaledKernel ρ ε u) =ᶠ[𝓝[>] 0]
      fun ε : ℝ ↦ ∫ w : ℝ, (Ioi (δ / ε)).indicator ρ w := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [hρ.integral_rescaled_Ioi hε δ, MeasureTheory.integral_indicator measurableSet_Ioi]
  rw [tendsto_congr' heq]
  have hlim_div : Tendsto (fun ε : ℝ ↦ δ / ε) (𝓝[>] 0) atTop := by
    simpa [div_eq_mul_inv] using Tendsto.const_mul_atTop hδ tendsto_inv_nhdsGT_zero
  have hlim_pt : ∀ w : ℝ, Tendsto (fun ε : ℝ ↦ (Ioi (δ / ε)).indicator ρ w) (𝓝[>] 0) (𝓝 0) :=
    fun w ↦ tendsto_const_nhds.congr' <| by
      filter_upwards [hlim_div.eventually_gt_atTop w] with ε hεw
      exact (Set.indicator_of_notMem (not_lt.mpr hεw.le) ρ).symm
  simpa using tendsto_integral_filter_of_dominated_convergence (fun w ↦ ‖ρ w‖)
    (Eventually.of_forall fun _ ↦ hρ.integrable.aestronglyMeasurable.indicator measurableSet_Ioi)
    (Eventually.of_forall fun _ ↦ ae_of_all _ fun w ↦ norm_indicator_le_norm_self ρ w)
    hρ.integrable.norm (ae_of_all _ hlim_pt)

/-- Simplicial diagonal-duplication map `simplexDuplicate j u = u ∘ j.predAbove`, inserting `u j`
twice at the adjacent coordinates `j.castSucc` and `j.succ` of `Fin (n + 2)`. -/
@[expose] def simplexDuplicate {n : ℕ} (j : Fin (n + 1)) (u : Fin (n + 1) → ℝ) : Fin (n + 2) → ℝ :=
  u ∘ j.predAbove

theorem simplexDuplicate_def {n : ℕ} (j : Fin (n + 1)) (u : Fin (n + 1) → ℝ) :
    simplexDuplicate j u = u ∘ j.predAbove := rfl

@[simp, grind =] theorem simplexDuplicate_apply {n : ℕ} (j : Fin (n + 1)) (u : Fin (n + 1) → ℝ)
    (k : Fin (n + 2)) : simplexDuplicate j u k = u (j.predAbove k) := rfl

theorem simplexDuplicate_castSucc_self {n : ℕ} (j : Fin (n + 1)) (u : Fin (n + 1) → ℝ) :
    simplexDuplicate j u j.castSucc = u j := by simp [simplexDuplicate_apply]

theorem simplexDuplicate_succ_self {n : ℕ} (j : Fin (n + 1)) (u : Fin (n + 1) → ℝ) :
    simplexDuplicate j u j.succ = u j := by simp [simplexDuplicate_apply]

theorem continuous_simplexDuplicate {n : ℕ} (j : Fin (n + 1)) : Continuous (simplexDuplicate j) :=
  continuous_pi fun k ↦ continuous_apply (j.predAbove k)

theorem insertNth_self_eq_simplexDuplicate {n : ℕ} (j : Fin (n + 1)) (u : Fin (n + 1) → ℝ) :
    j.castSucc.insertNth (u j) u = simplexDuplicate j u := by
  ext k; by_cases hk : k = j.castSucc
  · subst hk; simp [simplexDuplicate_apply]
  · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hk
    rw [Fin.insertNth_apply_succAbove, simplexDuplicate_apply, Fin.predAbove_succAbove]

private lemma measurePreserving_shear_sub {k : ℕ} (j' : Fin k) :
    MeasurePreserving (fun p : ℝ × (Fin k → ℝ) ↦ (p.1 - p.2 j', p.2))
      (volume.prod volume) (volume.prod volume) := by
  let sh : (ℝ × (Fin k → ℝ)) ≃ₜ (ℝ × (Fin k → ℝ)) :=
    { toFun p := (p.1 - p.2 j', p.2)
      invFun p := (p.1 + p.2 j', p.2)
      left_inv p := by ext <;> simp
      right_inv p := by ext <;> simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  change MeasurePreserving sh (volume.prod volume) (volume.prod volume)
  refine ⟨sh.measurable, (Measure.prod_eq fun A B hA hB ↦ ?_).symm⟩
  rw [Measure.map_apply sh.measurable (hA.prod hB),
    Measure.prod_apply_symm (sh.measurable (hA.prod hB))]
  have hslice (u : Fin k → ℝ) :
      volume ((fun x ↦ sh (x, u)) ⁻¹' (A ×ˢ B)) = B.indicator (fun _ ↦ volume A) u := by
    by_cases hu : u ∈ B
    · have hset : (fun x ↦ sh (x, u)) ⁻¹' (A ×ˢ B) = (fun x : ℝ ↦ x - u j') ⁻¹' A := by
        ext x; simp [sh, hu]
      rw [hset, Set.indicator_of_mem hu,
        (measurePreserving_sub_right volume (u j')).measure_preimage hA.nullMeasurableSet]
    · have hset : (fun x ↦ sh (x, u)) ⁻¹' (A ×ˢ B) = ∅ := by ext x; simp [sh, hu]
      simp [hset, hu]
  change (∫⁻ u, volume ((fun x ↦ sh (x, u)) ⁻¹' (A ×ˢ B)) ∂volume) = _
  simp_rw [hslice, lintegral_indicator hB, lintegral_const, Measure.restrict_apply_univ]

/-- Strict interior of the ordered $m$-simplex. -/
@[expose] def strictTimeSimplex (m : ℕ) (t : ℝ) : Set (Fin m → ℝ) :=
  {u | (∀ k : Fin m, 0 < u k ∧ u k < t) ∧ StrictMono u}

private lemma volume_coord_eq_const_zero {m : ℕ} (k : Fin m) (c : ℝ) :
    volume {u : Fin m → ℝ | u k = c} = 0 := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos k).ne'
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m' + 1) ↦ ℝ) k).symm
  have hmp : MeasurePreserving e (volume.prod volume) volume :=
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m' + 1) ↦ ℝ) k).symm
  have hpre : e ⁻¹' {u : Fin (m' + 1) → ℝ | u k = c} = {c} ×ˢ Set.univ := by
    ext ⟨x, u⟩
    change k.insertNth (α := fun _ ↦ ℝ) x u k = c ↔ x = c ∧ True
    simp
  rw [← hmp.measure_preimage (isClosed_eq (continuous_apply k) continuous_const).nullMeasurableSet,
    hpre, Measure.prod_prod, Real.volume_singleton, zero_mul]

private lemma volume_coord_eq_coord_zero {m : ℕ} {a b : Fin m} (hab : a ≠ b) :
    volume {u : Fin m → ℝ | u a = u b} = 0 := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos a).ne'
  obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq hab.symm
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m' + 1) ↦ ℝ) a).symm
  have hmp_e : MeasurePreserving e (volume.prod volume) volume :=
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m' + 1) ↦ ℝ) a).symm
  let sh : ℝ × (Fin m' → ℝ) → ℝ × (Fin m' → ℝ) := fun p ↦ (p.1 - p.2 b', p.2)
  have hpre_e : e ⁻¹' {u : Fin (m' + 1) → ℝ | u a = u (a.succAbove b')} =
      sh ⁻¹' ({0} ×ˢ Set.univ) := by
    ext ⟨x, u⟩
    change a.insertNth (α := fun _ ↦ ℝ) x u a =
        a.insertNth (α := fun _ ↦ ℝ) x u (a.succAbove b') ↔ x - u b' = 0 ∧ True
    simp [sub_eq_zero]
  rw [← hmp_e.measure_preimage
    (isClosed_eq (continuous_apply a) (continuous_apply (a.succAbove b'))).nullMeasurableSet,
    hpre_e, (measurePreserving_shear_sub b').measure_preimage
      ((measurableSet_singleton 0).prod MeasurableSet.univ).nullMeasurableSet,
    Measure.prod_prod, Real.volume_singleton, zero_mul]

theorem volume_orderedTimeSimplex_diff_strict_zero (m : ℕ) (t : ℝ) :
    volume (orderedTimeSimplex m t \ strictTimeSimplex m t) = 0 := by
  have hsub : orderedTimeSimplex m t \ strictTimeSimplex m t ⊆
      (⋃ k : Fin m, {u | u k = 0}) ∪ (⋃ k : Fin m, {u | u k = t}) ∪
        ⋃ a : Fin m, ⋃ b : Fin m, ⋃ (_ : a < b), {u | u a = u b} := by
    rintro u ⟨⟨hb, hmono⟩, hnot⟩
    rw [strictTimeSimplex, Set.mem_ofPred_eq, not_and_or] at hnot
    rcases hnot with hnb | hnsm
    · push Not at hnb; obtain ⟨k, hk⟩ := hnb
      by_cases hk0 : 0 < u k
      · left; right; exact Set.mem_iUnion.mpr ⟨k, le_antisymm (hb k).2 (hk hk0)⟩
      · left; left; exact Set.mem_iUnion.mpr ⟨k, le_antisymm (not_lt.mp hk0) (hb k).1⟩
    · rw [StrictMono] at hnsm; push Not at hnsm; obtain ⟨a, b, hab, hba⟩ := hnsm
      right; exact Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨b, Set.mem_iUnion.mpr
        ⟨hab, le_antisymm (hmono hab.le) hba⟩⟩⟩
  refine measure_mono_null hsub (measure_union_null (measure_union_null ?_ ?_) ?_)
  · exact measure_iUnion_null fun k ↦ volume_coord_eq_const_zero k 0
  · exact measure_iUnion_null fun k ↦ volume_coord_eq_const_zero k t
  · exact measure_iUnion_null fun a ↦ measure_iUnion_null fun b ↦
      measure_iUnion_null fun hab ↦ volume_coord_eq_coord_zero hab.ne

/-- Integrability of `s ↦ ρ_ε(s i - s j) • f s` on `orderedTimeSimplex (m + 1) t` for `i ≠ j` and
continuous `f`. -/
theorem integrableOn_rescaledKernel_diff_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ρ : ℝ → ℝ} (hρ : IsSymmetricCorrelationKernel ρ) {ε : ℝ} (hε : 0 < ε)
    {m : ℕ} {i j : Fin (m + 1)} (hij : i ≠ j) {t : ℝ} {f : (Fin (m + 1) → ℝ) → E}
    (hf : Continuous f) :
    IntegrableOn (fun s ↦ rescaledKernel ρ ε (s i - s j) • f s)
      (orderedTimeSimplex (m + 1) t) volume := by
  obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hij.symm
  let B_m : Set (Fin m → ℝ) := Set.pi Set.univ (fun _ ↦ Icc 0 t)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i
  have hmp_e : MeasurePreserving e volume (volume.prod volume) :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i
  have he_fst (s : Fin (m + 1) → ℝ) : (e s).1 = s i :=
    (Fin.insertNth_apply_same (α := fun _ ↦ ℝ) i (e s).1 (e s).2).symm.trans
      (congrArg (fun u : Fin (m + 1) → ℝ ↦ u i) (e.symm_apply_apply s))
  have he_snd (s : Fin (m + 1) → ℝ) (k : Fin m) : (e s).2 k = s (i.succAbove k) :=
    (Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) i (e s).1 (e s).2 k).symm.trans
      (congrArg (fun u : Fin (m + 1) → ℝ ↦ u (i.succAbove k)) (e.symm_apply_apply s))
  have hB_m_fin : volume B_m < ⊤ := (isCompact_univ_pi fun _ ↦ isCompact_Icc).measure_lt_top
  have hprod_int : Integrable
      (fun q : ℝ × (Fin m → ℝ) ↦ rescaledKernel ρ ε q.1 * B_m.indicator (fun _ ↦ (1 : ℝ)) q.2)
      (volume.prod volume) :=
    (hρ.integrable_rescaled hε).smul_prod
      ((integrable_indicator_iff (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)).mpr
        (integrableOn_const hB_m_fin.ne))
  have hmp_comp := (measurePreserving_shear_sub j').comp hmp_e
  have hpush : Integrable
      (fun s : Fin (m + 1) → ℝ ↦
        rescaledKernel ρ ε (s i - s (i.succAbove j')) *
          B_m.indicator (fun _ ↦ (1 : ℝ)) (fun k ↦ s (i.succAbove k))) volume := by
    refine ((hmp_comp.integrable_comp hprod_int.aestronglyMeasurable).mpr hprod_int).congr
      (ae_of_all _ fun s ↦ ?_)
    have hfun : (e s).2 = fun k ↦ s (i.succAbove k) := funext (he_snd s)
    simp [Function.comp_def, he_fst s, hfun]
  have hscalar : IntegrableOn (fun s : Fin (m + 1) → ℝ ↦
      rescaledKernel ρ ε (s i - s (i.succAbove j'))) (orderedTimeSimplex (m + 1) t) volume := by
    refine IntegrableOn.mono_set (t := Set.pi Set.univ fun _ ↦ Icc 0 t) ?_
      (orderedTimeSimplex_subset_pi_Icc (m + 1) t)
    refine hpush.restrict.congr ?_
    filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ : Fin (m + 1) ↦
      measurableSet_Icc)] with s hs
    have hmem : (fun k : Fin m ↦ s (i.succAbove k)) ∈ B_m :=
      fun k _ ↦ hs (i.succAbove k) (Set.mem_univ _)
    simp [hmem]
  exact hscalar.smul_continuousOn hf.continuousOn (isCompact_orderedTimeSimplex (m + 1) t)

private def simplexLeftBound {n : ℕ} (j₀ : Fin (n + 1)) (u : Fin (n + 1) → ℝ) : ℝ :=
  if h : j₀.1 = 0 then 0 else u ⟨j₀.1 - 1, by omega⟩

private lemma insertNth_mem_orderedTimeSimplex_iff {n : ℕ} (j₀ : Fin (n + 1)) {t x : ℝ}
    {u : Fin (n + 1) → ℝ} :
    j₀.castSucc.insertNth (α := fun _ ↦ ℝ) x u ∈ orderedTimeSimplex (n + 2) t ↔
      u ∈ orderedTimeSimplex (n + 1) t ∧ simplexLeftBound j₀ u ≤ x ∧ x ≤ u j₀ := by
  constructor
  · rintro ⟨hb, hmono⟩
    have hu : u ∈ orderedTimeSimplex (n + 1) t :=
      ⟨fun k ↦ by simpa using hb (j₀.castSucc.succAbove k),
       fun a b hab ↦ by simpa using hmono ((Fin.strictMono_succAbove j₀.castSucc).monotone hab)⟩
    have hxu : x ≤ u j₀ := by
      have hle := hmono (Fin.castSucc_le_succ j₀)
      have hsucc : j₀.castSucc.succAbove j₀ = j₀.succ :=
        Fin.succAbove_of_le_castSucc j₀.castSucc j₀ le_rfl
      rwa [Fin.insertNth_apply_same, ← hsucc, Fin.insertNth_apply_succAbove] at hle
    have hlx : simplexLeftBound j₀ u ≤ x := by
      dsimp [simplexLeftBound]; split_ifs with h0
      · have hjz : j₀.castSucc = 0 := by ext; simpa using h0
        have hb0 := (hb 0).1; rwa [← hjz, Fin.insertNth_apply_same] at hb0
      · let p : Fin (n + 1) := ⟨j₀.1 - 1, by omega⟩
        have hp_lt : p.castSucc < j₀.castSucc := by rw [Fin.lt_def]; dsimp [p]; omega
        have hsa : j₀.castSucc.succAbove p = p.castSucc := Fin.succAbove_of_castSucc_lt _ _ hp_lt
        have hle := hmono hp_lt.le
        rwa [← hsa, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same] at hle
    exact ⟨hu, hlx, hxu⟩
  · rintro ⟨⟨hub, humono⟩, hlx, hxu⟩
    have hl0 : 0 ≤ simplexLeftBound j₀ u := by
      dsimp [simplexLeftBound]
      split_ifs with h0
      · exact le_rfl
      · exact (hub _).1
    refine ⟨fun k ↦ ?_, fun a b hab ↦ ?_⟩
    · by_cases hk : k = j₀.castSucc
      · subst hk; rw [Fin.insertNth_apply_same]; exact ⟨hl0.trans hlx, hxu.trans (hub j₀).2⟩
      · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hk
        rw [Fin.insertNth_apply_succAbove]; exact hub r
    · by_cases ha : a = j₀.castSucc
      · subst ha
        by_cases hb : b = j₀.castSucc
        · subst hb; exact le_rfl
        · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hb
          rw [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
          have hjr : j₀ ≤ r := by
            by_contra hlt; push Not at hlt
            rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr hlt)] at hab
            exact absurd (Fin.castSucc_le_castSucc_iff.mp hab) hlt.not_ge
          exact hxu.trans (humono hjr)
      · obtain ⟨ra, rfl⟩ := Fin.exists_succAbove_eq ha
        by_cases hb : b = j₀.castSucc
        · subst hb; rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
          have hraj : ra < j₀ := by
            by_contra hge; push Not at hge
            rw [Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr hge)] at hab
            exact absurd (hab.trans_lt Fin.castSucc_lt_succ)
              (not_lt.mpr (Fin.succ_le_succ_iff.mpr hge))
          have hj0 : j₀.1 ≠ 0 := by omega
          have hl_eq : simplexLeftBound j₀ u = u ⟨j₀.1 - 1, by omega⟩ := by
            simp [simplexLeftBound, hj0]
          have hra_le : ra ≤ ⟨j₀.1 - 1, by omega⟩ := by
            rw [Fin.le_iff_val_le_val]; dsimp; omega
          exact (humono hra_le).trans (hl_eq ▸ hlx)
        · obtain ⟨rb, rfl⟩ := Fin.exists_succAbove_eq hb
          rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
          exact humono ((Fin.strictMono_succAbove j₀.castSucc).le_iff_le.mp hab)

private lemma continuous_insertNth_pair {n : ℕ} (k : Fin (n + 1)) :
    Continuous fun p : ℝ × (Fin n → ℝ) ↦ k.insertNth (α := fun _ ↦ ℝ) p.1 p.2 := by
  refine continuous_pi fun i ↦ ?_
  by_cases hi : i = k
  · cases hi; change Continuous fun p : ℝ × (Fin n → ℝ) ↦ k.insertNth (α := fun _ ↦ ℝ) p.1 p.2 k
    simp only [Fin.insertNth_apply_same]; exact continuous_fst
  · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hi
    change Continuous fun p : ℝ × (Fin n → ℝ) ↦
      k.insertNth (α := fun _ ↦ ℝ) p.1 p.2 (k.succAbove r)
    simp only [Fin.insertNth_apply_succAbove]; fun_prop

/-- **Simplex Delta Contraction Theorem (Set-Integral Form)**: on `orderedTimeSimplex (n + 2) t`,
integrating a continuous Banach-space-valued function `f` against `ρ_ε(s i - s j)` for `j < i`
converges as `ε → 0⁺` to `(1 / 2) • ∫ u in orderedTimeSimplex (n + 1) t, f (simplexDuplicate j u)`
when `i = j + 1`, and to `0` when `j + 1 < i`. -/
theorem tendsto_setIntegral_orderedTimeSimplex_ite {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {ρ : ℝ → ℝ} (hρ : IsSymmetricCorrelationKernel ρ)
    (n : ℕ) {i j : Fin (n + 2)} (hij : j < i) (t : ℝ)
    {f : (Fin (n + 2) → ℝ) → E} (hf : Continuous f) :
    Tendsto (fun ε ↦ ∫ s in orderedTimeSimplex (n + 2) t, rescaledKernel ρ ε (s i - s j) • f s)
      (𝓝[>] 0)
      (𝓝 (if h : i.1 = j.1 + 1 then
        (1 / 2 : ℝ) • ∫ u in orderedTimeSimplex (n + 1) t,
          f (simplexDuplicate ⟨j.1, by omega⟩ u)
        else 0)) := by
  obtain ⟨j₀, rfl⟩ := Fin.eq_castSucc_of_ne_last (hij.trans_le (Fin.le_last i)).ne
  obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hij.ne'
  have hj₀_le_i' : j₀ ≤ i' := by
    by_contra hlt; push Not at hlt
    rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr hlt)] at hij
    exact absurd (Fin.castSucc_lt_castSucc_iff.mp hij) hlt.asymm
  have hadj_iff : (j₀.castSucc.succAbove i').1 = (j₀.castSucc).1 + 1 ↔ i' = j₀ := by
    rw [Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr hj₀_le_i')]
    simp [Fin.ext_iff]
  obtain ⟨M₀, hM₀⟩ := ((isCompact_orderedTimeSimplex (n + 2) t).image
    (continuous_norm.comp hf)).isBounded.exists_norm_le
  let M : ℝ := max M₀ 0 + 1
  have hM_pos : 0 < M := by positivity
  have hfM : ∀ s ∈ orderedTimeSimplex (n + 2) t, ‖f s‖ ≤ M := fun s hs ↦ by
    have hb := hM₀ ‖f s‖ ⟨s, hs, rfl⟩
    rw [Real.norm_of_nonneg (norm_nonneg _)] at hb; linarith [le_max_left M₀ 0]
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) ↦ ℝ) j₀.castSucc).symm
  have hmp : MeasurePreserving e (volume.prod volume) volume :=
    (MeasureTheory.volume_preserving_piFinSuccAbove
      (fun _ : Fin (n + 2) ↦ ℝ) j₀.castSucc).symm
  have he_apply (p : ℝ × (Fin (n + 1) → ℝ)) : e p = j₀.castSucc.insertNth p.1 p.2 := rfl
  let S : Set (ℝ × (Fin (n + 1) → ℝ)) :=
    {p | p.2 ∈ orderedTimeSimplex (n + 1) t ∧ simplexLeftBound j₀ p.2 ≤ p.1 ∧ p.1 ≤ p.2 j₀}
  have hpre : e ⁻¹' orderedTimeSimplex (n + 2) t = S := by
    ext ⟨x, u⟩
    change j₀.castSucc.insertNth x u ∈ orderedTimeSimplex (n + 2) t ↔ _
    exact insertNth_mem_orderedTimeSimplex_iff j₀
  have hS_meas : MeasurableSet S :=
    hpre ▸ e.measurable (measurableSet_orderedTimeSimplex (n + 2) t)
  let I_slice (ε : ℝ) (u : Fin (n + 1) → ℝ) : E :=
    ∫ x in simplexLeftBound j₀ u..u j₀,
      rescaledKernel ρ ε (u i' - x) • f (j₀.castSucc.insertNth x u)
  have hfub : ∀ {ε : ℝ}, 0 < ε →
      (∫ s in orderedTimeSimplex (n + 2) t,
        rescaledKernel ρ ε (s (j₀.castSucc.succAbove i') - s j₀.castSucc) • f s) =
      ∫ u in orderedTimeSimplex (n + 1) t, I_slice ε u ∧
      AEStronglyMeasurable (I_slice ε) (volume.restrict (orderedTimeSimplex (n + 1) t)) := by
    intro ε hε
    let G : (Fin (n + 2) → ℝ) → E :=
      fun s ↦ rescaledKernel ρ ε (s (j₀.castSucc.succAbove i') - s j₀.castSucc) • f s
    have hG_int : Integrable ((orderedTimeSimplex (n + 2) t).indicator G) volume :=
      (integrable_indicator_iff (measurableSet_orderedTimeSimplex (n + 2) t)).mpr
        (integrableOn_rescaledKernel_diff_smul hρ hε hij.ne' hf)
    have hint_S : Integrable (S.indicator (fun p ↦ G (e p))) (volume.prod volume) := by
      refine ((hmp.integrable_comp hG_int.aestronglyMeasurable).mpr hG_int).congr
        (ae_of_all _ fun p ↦ ?_)
      by_cases hp : p ∈ S
      · have hm : e p ∈ orderedTimeSimplex (n + 2) t := by rwa [← Set.mem_preimage, hpre]
        simp [hp, hm]
      · have hm : e p ∉ orderedTimeSimplex (n + 2) t := by rwa [← Set.mem_preimage, hpre]
        simp [hp, hm]
    have hslice_eq (u : Fin (n + 1) → ℝ) :
        (∫ x : ℝ, S.indicator (fun p ↦ G (e p)) (x, u)) =
          (orderedTimeSimplex (n + 1) t).indicator (I_slice ε) u := by
      by_cases hu : u ∈ orderedTimeSimplex (n + 1) t
      · have hl_le : simplexLeftBound j₀ u ≤ u j₀ := by
          dsimp [simplexLeftBound]
          split_ifs with h0
          · exact (hu.1 j₀).1
          · exact hu.2 (by rw [Fin.le_iff_val_le_val]; dsimp; omega)
        have hind : (fun x : ℝ ↦ S.indicator (fun p ↦ G (e p)) (x, u)) =
            (Icc (simplexLeftBound j₀ u) (u j₀)).indicator
              (fun x ↦ rescaledKernel ρ ε (u i' - x) • f (j₀.castSucc.insertNth x u)) := by
          ext x; by_cases hx : x ∈ Icc (simplexLeftBound j₀ u) (u j₀)
          · have hm : (x, u) ∈ S := ⟨hu, hx.1, hx.2⟩; simp [hm, hx, G, he_apply]
          · have hm : (x, u) ∉ S := fun h ↦ hx ⟨h.2.1, h.2.2⟩; simp [hm, hx]
        rw [hind, Set.indicator_of_mem hu, MeasureTheory.integral_indicator measurableSet_Icc,
          MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hl_le]
      · have hind : (fun x : ℝ ↦ S.indicator (fun p ↦ G (e p)) (x, u)) = fun _ ↦ (0 : E) := by
          ext x; have hm : (x, u) ∉ S := fun h ↦ hu h.1; simp [hm]
        rw [hind, MeasureTheory.integral_zero, Set.indicator_of_notMem hu]
    refine ⟨?_, ?_⟩
    · rw [← hmp.setIntegral_preimage_emb e.measurableEmbedding G (orderedTimeSimplex (n + 2) t),
        hpre, ← MeasureTheory.integral_indicator hS_meas, MeasureTheory.integral_prod_symm _ hint_S]
      simp_rw [hslice_eq]
      exact MeasureTheory.integral_indicator (measurableSet_orderedTimeSimplex (n + 1) t)
    · have hint_u := hint_S.integral_prod_right
      simp_rw [hslice_eq] at hint_u
      exact ((integrable_indicator_iff (measurableSet_orderedTimeSimplex (n + 1) t)).mp
        hint_u).aestronglyMeasurable
  have hlhs_ev : (fun ε ↦ ∫ s in orderedTimeSimplex (n + 2) t,
      rescaledKernel ρ ε (s (j₀.castSucc.succAbove i') - s j₀.castSucc) • f s) =ᶠ[𝓝[>] 0]
      fun ε ↦ ∫ u in orderedTimeSimplex (n + 1) t, I_slice ε u := by
    filter_upwards [self_mem_nhdsWithin] with ε hε using (hfub hε).1
  rw [tendsto_congr' hlhs_ev]
  have hslice_bd : ∀ {ε : ℝ} {u : Fin (n + 1) → ℝ}, 0 < ε → u ∈ orderedTimeSimplex (n + 1) t →
      ‖I_slice ε u‖ ≤ M * ∫ y in Ioi (u i' - u j₀), rescaledKernel ρ ε y := by
    intro ε u hε hu
    have hl_le : simplexLeftBound j₀ u ≤ u j₀ := by
      dsimp [simplexLeftBound]
      split_ifs with h0
      · exact (hu.1 j₀).1
      · exact hu.2 (by rw [Fin.le_iff_val_le_val]; dsimp; omega)
    have hpt : ∀ x ∈ Ioc (simplexLeftBound j₀ u) (u j₀),
        ‖rescaledKernel ρ ε (u i' - x) • f (j₀.castSucc.insertNth x u)‖ ≤
          M * rescaledKernel ρ ε (u i' - x) := fun x hx ↦ by
      rw [norm_smul, Real.norm_of_nonneg (hρ.rescaled_nonneg hε _), mul_comm]
      exact mul_le_mul_of_nonneg_right (hfM _ (insertNth_mem_orderedTimeSimplex_iff j₀ |>.mpr
        ⟨hu, hx.1.le, hx.2⟩)) (hρ.rescaled_nonneg hε _)
    have hm_int : IntervalIntegrable (fun x ↦ M * rescaledKernel ρ ε (u i' - x))
        volume (simplexLeftBound j₀ u) (u j₀) :=
      (((hρ.integrable_rescaled hε).comp_sub_left (u i')).const_mul M).intervalIntegrable
    refine (intervalIntegral.norm_integral_le_of_norm_le hl_le (ae_of_all _ hpt) hm_int).trans ?_
    rw [intervalIntegral.integral_const_mul]
    have hchg : (∫ x in simplexLeftBound j₀ u..u j₀, rescaledKernel ρ ε (u i' - x)) =
        ∫ y in (u i' - u j₀)..(u i' - simplexLeftBound j₀ u), rescaledKernel ρ ε y := by
      simpa [sub_eq_neg_add] using intervalIntegral.integral_comp_sub_left
        (fun y ↦ rescaledKernel ρ ε y) (u i') (a := simplexLeftBound j₀ u) (b := u j₀)
    rw [hchg, intervalIntegral.integral_of_le (by linarith)]
    refine mul_le_mul_of_nonneg_left ?_ hM_pos.le
    exact setIntegral_mono_set (hρ.rescaled hε).integrable.integrableOn
      (ae_of_all _ fun y ↦ hρ.rescaled_nonneg hε y) (Eventually.of_forall fun y hy ↦ hy.1)
  have hdom_unif : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ u ∂volume.restrict (orderedTimeSimplex (n + 1) t),
      ‖I_slice ε u‖ ≤ M / 2 := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    filter_upwards [ae_restrict_mem (measurableSet_orderedTimeSimplex (n + 1) t)] with u hu
    have hle0 : 0 ≤ u i' - u j₀ := sub_nonneg.mpr (hu.2 hj₀_le_i')
    have hmono : (∫ y in Ioi (u i' - u j₀), rescaledKernel ρ ε y) ≤ 1 / 2 := by
      rw [← (hρ.rescaled hε).integral_Ioi_zero]
      exact setIntegral_mono_set (hρ.rescaled hε).integrable.integrableOn
        (ae_of_all _ fun y ↦ hρ.rescaled_nonneg hε y)
        (Eventually.of_forall fun y (hy : u i' - u j₀ < y) ↦ lt_of_le_of_lt hle0 hy)
    linarith [hslice_bd hε hu, mul_le_mul_of_nonneg_left hmono hM_pos.le]
  have hae_strict : ∀ᵐ u ∂volume.restrict (orderedTimeSimplex (n + 1) t),
      u ∈ strictTimeSimplex (n + 1) t := by
    rw [Filter.Eventually, mem_ae_iff,
      Measure.restrict_apply' (measurableSet_orderedTimeSimplex (n + 1) t)]
    refine measure_mono_null ?_ (volume_orderedTimeSimplex_diff_strict_zero (n + 1) t)
    intro u hu
    exact ⟨hu.2, hu.1⟩
  have haesm_u : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (I_slice ε) (volume.restrict (orderedTimeSimplex (n + 1) t)) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε using (hfub hε).2
  have hfin_vol : volume (orderedTimeSimplex (n + 1) t) < ⊤ :=
    (isCompact_orderedTimeSimplex (n + 1) t).measure_lt_top
  split_ifs with hadj
  · have hi'_eq_j₀ : i' = j₀ := hadj_iff.mp hadj
    cases hi'_eq_j₀
    have hj_idx : (⟨(j₀.castSucc).1, by omega⟩ : Fin (n + 1)) = j₀ := by ext; simp
    rw [hj_idx, ← MeasureTheory.integral_smul (1 / 2 : ℝ)]
    have hpt_adj : ∀ᵐ u ∂volume.restrict (orderedTimeSimplex (n + 1) t),
        Tendsto (fun ε ↦ I_slice ε u) (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) • f (simplexDuplicate j₀ u))) := by
      filter_upwards [ae_restrict_mem (measurableSet_orderedTimeSimplex (n + 1) t),
        hae_strict] with u hu hstr
      let L_u : ℝ := u j₀ - simplexLeftBound j₀ u
      have hL_pos : 0 < L_u := by
        dsimp [L_u, simplexLeftBound]; split_ifs with h0
        · exact sub_pos.mpr (hstr.1 j₀).1
        · exact sub_pos.mpr (hstr.2 (by rw [Fin.lt_def]; dsimp; omega))
      have heq_Ioi : (fun ε ↦ I_slice ε u) =ᶠ[𝓝[>] 0] fun ε ↦
          ∫ w in Ioi (0 : ℝ), (Ioc 0 (L_u / ε)).indicator
            (fun w ↦ ρ w • f (j₀.castSucc.insertNth (u j₀ - ε * w) u)) w := by
        filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        change (∫ x in simplexLeftBound j₀ u..u j₀,
            rescaledKernel ρ ε (u j₀ - x) • f (j₀.castSucc.insertNth x u)) = _
        have h1 : (∫ x in simplexLeftBound j₀ u..u j₀,
            rescaledKernel ρ ε (u j₀ - x) • f (j₀.castSucc.insertNth x u)) =
            ∫ y in (0 : ℝ)..L_u,
              rescaledKernel ρ ε y • f (j₀.castSucc.insertNth (u j₀ - y) u) := by
          simpa [L_u, sub_eq_neg_add] using intervalIntegral.integral_comp_sub_left
            (fun y ↦ rescaledKernel ρ ε y • f (j₀.castSucc.insertNth (u j₀ - y) u)) (u j₀)
            (a := simplexLeftBound j₀ u) (b := u j₀)
        have h2 : ∀ y : ℝ, rescaledKernel ρ ε y • f (j₀.castSucc.insertNth (u j₀ - y) u) =
            ε⁻¹ • (ρ (y / ε) • f (j₀.castSucc.insertNth (u j₀ - ε * (y / ε)) u)) := fun y ↦ by
          rw [rescaledKernel_apply, mul_smul, mul_div_cancel₀ y hε.ne']
        rw [h1, intervalIntegral.integral_congr fun y _ ↦ h2 y, intervalIntegral.integral_smul,
          intervalIntegral.integral_comp_div
            (fun w ↦ ρ w • f (j₀.castSucc.insertNth (u j₀ - ε * w) u)) hε.ne',
          zero_div, smul_smul, inv_mul_cancel₀ hε.ne', one_smul,
          intervalIntegral.integral_of_le (div_nonneg hL_pos.le hε.le),
          ← Set.inter_eq_right.mpr (Ioc_subset_Ioi_self : Ioc (0 : ℝ) (L_u / ε) ⊆ Ioi 0),
          ← setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr Ioc_subset_Ioi_self]
      have htarget : (1 / 2 : ℝ) • f (simplexDuplicate j₀ u) =
          ∫ w in Ioi (0 : ℝ), ρ w • f (simplexDuplicate j₀ u) := by
        rw [_root_.integral_smul_const, hρ.integral_Ioi_zero]
      rw [tendsto_congr' heq_Ioi, htarget]
      have haesm_w : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable
          (fun w ↦ (Ioc 0 (L_u / ε)).indicator
            (fun w ↦ ρ w • f (j₀.castSucc.insertNth (u j₀ - ε * w) u)) w)
          (volume.restrict (Ioi 0)) := by
        refine Eventually.of_forall fun ε ↦ ?_
        have hc : Continuous fun w : ℝ ↦ f (j₀.castSucc.insertNth (u j₀ - ε * w) u) :=
          hf.comp ((continuous_insertNth_pair j₀.castSucc).comp
            ((continuous_const.sub (continuous_const.mul continuous_id)).prodMk continuous_const))
        exact (hρ.integrable.integrableOn.aestronglyMeasurable.smul
          hc.aestronglyMeasurable).indicator measurableSet_Ioc
      have hdom_w : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ w ∂volume.restrict (Ioi 0),
          ‖(Ioc 0 (L_u / ε)).indicator
            (fun w ↦ ρ w • f (j₀.castSucc.insertNth (u j₀ - ε * w) u)) w‖ ≤ M * ρ w := by
        filter_upwards [self_mem_nhdsWithin] with ε hε
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with w _
        by_cases hw : w ∈ Ioc 0 (L_u / ε)
        · rw [Set.indicator_of_mem hw, norm_smul, Real.norm_of_nonneg (hρ.nonneg w), mul_comm]
          have h1 : ε * w ≤ L_u := (le_div_iff₀' hε).mp hw.2
          have h2 : 0 ≤ ε * w := mul_nonneg hε.le hw.1.le
          exact mul_le_mul_of_nonneg_right
            (hfM _ (insertNth_mem_orderedTimeSimplex_iff j₀ |>.mpr
              ⟨hu, by dsimp [L_u] at h1; linarith, by linarith⟩)) (hρ.nonneg w)
        · rw [Set.indicator_of_notMem hw, norm_zero]
          exact mul_nonneg hM_pos.le (hρ.nonneg w)
      have hpt_w : ∀ᵐ w ∂volume.restrict (Ioi 0), Tendsto
          (fun ε ↦ (Ioc 0 (L_u / ε)).indicator
            (fun w ↦ ρ w • f (j₀.castSucc.insertNth (u j₀ - ε * w) u)) w)
          (𝓝[>] 0) (𝓝 (ρ w • f (simplexDuplicate j₀ u))) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with w (hw : 0 < w)
        have hdiv : Tendsto (fun ε : ℝ ↦ L_u / ε) (𝓝[>] 0) atTop := by
          simpa [div_eq_mul_inv] using Tendsto.const_mul_atTop hL_pos tendsto_inv_nhdsGT_zero
        have hev : (fun ε ↦ (Ioc 0 (L_u / ε)).indicator
            (fun w ↦ ρ w • f (j₀.castSucc.insertNth (u j₀ - ε * w) u)) w) =ᶠ[𝓝[>] 0]
            fun ε ↦ ρ w • f (j₀.castSucc.insertNth (u j₀ - ε * w) u) := by
          filter_upwards [hdiv.eventually_ge_atTop w] with ε hεw
          exact Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hw, hεw⟩) _
        rw [tendsto_congr' hev, ← insertNth_self_eq_simplexDuplicate]
        have hc : Continuous fun ε : ℝ ↦ f (j₀.castSucc.insertNth (u j₀ - ε * w) u) :=
          hf.comp ((continuous_insertNth_pair j₀.castSucc).comp
            ((continuous_const.sub (continuous_id.mul continuous_const)).prodMk continuous_const))
        have hlimf : Tendsto (fun ε : ℝ ↦ f (j₀.castSucc.insertNth (u j₀ - ε * w) u))
            (𝓝[>] 0) (𝓝 (f (j₀.castSucc.insertNth (u j₀ - 0 * w) u))) :=
          (hc.tendsto 0).mono_left nhdsWithin_le_nhds
        simpa using tendsto_const_nhds.smul hlimf
      exact tendsto_integral_filter_of_dominated_convergence (fun w ↦ M * ρ w)
        haesm_w hdom_w (hρ.integrable.integrableOn.const_mul M) hpt_w
    exact tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M / 2)
      haesm_u hdom_unif (integrableOn_const hfin_vol.ne) hpt_adj
  · have hj₀_lt_i' : j₀ < i' := lt_of_le_of_ne hj₀_le_i' fun heq ↦ hadj (hadj_iff.mpr heq.symm)
    have hpt_nonadj : ∀ᵐ u ∂volume.restrict (orderedTimeSimplex (n + 1) t),
        Tendsto (fun ε ↦ I_slice ε u) (𝓝[>] 0) (𝓝 0) := by
      filter_upwards [ae_restrict_mem (measurableSet_orderedTimeSimplex (n + 1) t),
        hae_strict] with u hu hstr
      refine squeeze_zero_norm'
        (a := fun ε ↦ M * ∫ y in Ioi (u i' - u j₀), rescaledKernel ρ ε y) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with ε hε using hslice_bd hε hu
      · simpa using (hρ.tendsto_integral_rescaled_Ioi_zero
          (sub_pos.mpr (hstr.2 hj₀_lt_i'))).const_mul M
    simpa using tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M / 2)
      haesm_u hdom_unif (integrableOn_const hfin_vol.ne) hpt_nonadj

/-- Adjacent case (`i = j + 1`) of the Simplex Delta Contraction Theorem on
`orderedTimeSimplex (n + 2) t`. -/
theorem tendsto_setIntegral_orderedTimeSimplex_adjacent {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {ρ : ℝ → ℝ} (hρ : IsSymmetricCorrelationKernel ρ)
    (n : ℕ) (j : Fin (n + 1)) (t : ℝ)
    {f : (Fin (n + 2) → ℝ) → E} (hf : Continuous f) :
    Tendsto (fun ε ↦ ∫ s in orderedTimeSimplex (n + 2) t,
        rescaledKernel ρ ε (s j.succ - s j.castSucc) • f s)
      (𝓝[>] 0)
      (𝓝 ((1 / 2 : ℝ) • ∫ u in orderedTimeSimplex (n + 1) t, f (simplexDuplicate j u))) := by
  simpa using tendsto_setIntegral_orderedTimeSimplex_ite hρ n
    (i := j.succ) (j := j.castSucc) Fin.castSucc_lt_succ t hf

/-- Non-adjacent case (`j + 1 < i`) of the Simplex Delta Contraction Theorem on
`orderedTimeSimplex (n + 2) t`: non-adjacent contractions vanish in the white-noise limit. -/
theorem tendsto_setIntegral_orderedTimeSimplex_nonadjacent {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {ρ : ℝ → ℝ} (hρ : IsSymmetricCorrelationKernel ρ)
    (n : ℕ) {i j : Fin (n + 2)} (hgap : j.1 + 1 < i.1) (t : ℝ)
    {f : (Fin (n + 2) → ℝ) → E} (hf : Continuous f) :
    Tendsto (fun ε ↦ ∫ s in orderedTimeSimplex (n + 2) t, rescaledKernel ρ ε (s i - s j) • f s)
      (𝓝[>] 0) (𝓝 0) := by
  have hij : j < i := by omega
  have hne : i.1 ≠ j.1 + 1 := by omega
  simpa [hne] using tendsto_setIntegral_orderedTimeSimplex_ite hρ n hij t hf

end SimplexDeltaContraction

end Papers.arxiv_2202_11223

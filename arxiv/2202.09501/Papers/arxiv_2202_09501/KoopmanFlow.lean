module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bian Li, Yi-An Ma, J. Nathan Kutz, Xiu
   Yang, "The Adaptive Spectral Koopman Method for Dynamical Systems", arXiv:2202.09501,
   https://arxiv.org/abs/2202.09501. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Semigroup.Koopman
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Manifold.Flow.Complete

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuous-Time Koopman Operator, Infinitesimal Generator, and Modal Expansions

Formalization of the autonomous ODE and continuous-time Koopman operator framework:
1. **Autonomous ODEs and integral flows**: equivalence between `dx/dt = f(x)` and the flow
   integral equation, plus bridges from `Flow ℝ X` and complete smooth vector fields
   `TauCeti.flowOf` to `Dynamics.Semigroup.IsSemiflow`.
2. **Koopman composition family**: linearity, algebra-homomorphism structure, and semigroup
   composition law for `{𝒦_t}_{t ≥ 0}`.
3. **Infinitesimal generator and chain rule**: right-hand slope limit characterizing
   `HasKoopmanGenerator`, Fréchet chain rule `𝒦 g(x) = Dg(x)(f(x))`, Euclidean inner-product
   gradient and coordinate partial sum `∑ i, ∂_i g(x) f_i(x)`, and smooth manifold chain rule
   along `TauCeti.flowOf`.
4. **Eigenfunctions and modal expansions**: exponential evolution `𝒦_t φ = e^{λ t} φ`, countable
   (`HasSum` / `tsum`) and finite modal expansions for scalar and vector-valued observables.
5. **Scalar linear ODE example**: eigenfunction spectrum `λ_n = n μ` for `dx/dt = μ x` (generalized
   to `μ ∈ ℂ`, `n ∈ ℕ`), modal recovery of `x(t) = x₀ e^{μ t}`, and explicit counterexample
   ruling out the discrete-time multiplier formula `λ_n = μ^n`.

## Main declarations

* `Papers.arxiv_2202_09501.eq_add_intervalIntegral_of_ode`,
  `Papers.arxiv_2202_09501.hasDerivAt_of_eq_add_intervalIntegral`: autonomous ODE /
  integral flow equivalence.
* `Papers.arxiv_2202_09501.isSemiflow_manifoldFlowOf`: complete vector field flow on a
  smooth manifold induces a semiflow.
* `Papers.arxiv_2202_09501.koopmanOp_slope_tendsto`,
  `Papers.arxiv_2202_09501.hasKoopmanGenerator_of_fderiv`,
  `Papers.arxiv_2202_09501.hasKoopmanGenerator_euclidean_gradient`,
  `Papers.arxiv_2202_09501.hasKoopmanGenerator_manifold_flowOf`: generator limit and
  chain rules on Banach spaces, `EuclideanSpace ℝ (Fin d)`, and smooth manifolds.
* `Papers.arxiv_2202_09501.hasSum_koopmanOp_eigenfunction_expansion`,
  `Papers.arxiv_2202_09501.hasKoopmanGenerator_vec_modal_sum`: countable and
  vector-valued Koopman modal expansions.
* `Papers.arxiv_2202_09501.linearScalarFlow`,
  `Papers.arxiv_2202_09501.isKoopmanGenEigenfunction_linearScalar_pow`,
  `Papers.arxiv_2202_09501.not_isKoopmanGenEigenfunction_linearScalar_source_erratum`:
  linear scalar ODE eigenfunctions and discrete-multiplier counterexample.

## Source correspondence

* `background.tex`:
  - Section 2.1, Eq. (1)–(2): `eq_add_intervalIntegral_of_ode`,
    `hasDerivAt_of_eq_add_intervalIntegral`.
  - Section 2.1 Definition & Section 2.2 generator definition:
    `Dynamics.Semigroup.IsSemiflow.koopmanOp_add`, `koopmanOp_slope_tendsto`.
  - Section 2.2 & Section 3.1 chain rules:
    `hasKoopmanGenerator_of_fderiv`, `hasKoopmanGenerator_euclidean_gradient`,
    `hasKoopmanGenerator_pi_coord`, `hasKoopmanGenerator_manifold_flowOf`.
  - Section 2.2 eigenpairs & modal expansions: `koopmanOp_eq_complexExp_of_eigen`,
    `hasSum_koopmanOp_eigenfunction_expansion`, `hasDerivAt_vec_modal_sum`,
    `hasKoopmanGenerator_vec_modal_sum`.
  - Section 2.2 linear ODE example: `linearScalarFlow`,
    `isKoopmanGenEigenfunction_linearScalar_pow`,
    `not_isKoopmanGenEigenfunction_linearScalar_source_erratum`.
-/

@[expose] public section

namespace Papers.arxiv_2202_09501

open Dynamics.Semigroup Filter MeasureTheory Set
open scoped Manifold ContDiff InnerProductSpace Topology

/-! ### 1. Autonomous ODEs, Integral Flow Representation, and Manifold Semiflows -/

section FlowIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Integral flow identity**: in a real Banach space `E`, if `x : ℝ → E` has derivative `f (x s)`
at every `s ∈ uIcc t₀ (t₀ + t)` with `s ↦ f (x s)` continuous on `uIcc t₀ (t₀ + t)`, then
`x (t₀ + t) = x t₀ + ∫ s in t₀..(t₀ + t), f (x s)`. -/
theorem eq_add_intervalIntegral_of_ode {f : E → E} {x : ℝ → E} {t₀ t : ℝ}
    (hderiv : ∀ s ∈ uIcc t₀ (t₀ + t), HasDerivAt x (f (x s)) s)
    (hcont : ContinuousOn (fun s ↦ f (x s)) (uIcc t₀ (t₀ + t))) :
    x (t₀ + t) = x t₀ + ∫ s in t₀..(t₀ + t), f (x s) := by
  have hint : IntervalIntegrable (fun s ↦ f (x s)) volume t₀ (t₀ + t) :=
    hcont.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hftc, add_sub_cancel]

/-- **Differential recovery from the integral flow formula**: in a real Banach space `E`, if
`s ↦ f (x s)` is continuous on `ℝ` and `x t = x t₀ + ∫ s in t₀..t, f (x s)` for all `t`, then
`HasDerivAt x (f (x t)) t` at every `t : ℝ`. -/
theorem hasDerivAt_of_eq_add_intervalIntegral {f : E → E} {x : ℝ → E} {t₀ : ℝ}
    (hcont : Continuous fun s ↦ f (x s))
    (hint : ∀ t : ℝ, x t = x t₀ + ∫ s in t₀..t, f (x s)) (t : ℝ) :
    HasDerivAt x (f (x t)) t := by
  have hftc := intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable t₀ t) (hcont.stronglyMeasurableAtFilter volume (𝓝 t))
    hcont.continuousAt
  have hshift := hftc.const_add (x t₀)
  exact hshift.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ (hint s))

end FlowIntegral

section ManifoldBridge

/-- A `C¹` complete vector field `V` on a boundaryless Hausdorff `C¹` manifold `M` induces a
semiflow `TauCeti.flowOf (I := I) V` on `M`. -/
theorem isSemiflow_manifoldFlowOf {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 1 M]
    [BoundarylessManifold I M] {V : (x : M) → TangentSpace I x}
    (hV : CMDiff 1 (fun x : M ↦ (⟨x, V x⟩ : TangentBundle I M)))
    (hcomp : TauCeti.IsCompleteVectorField V) :
    IsSemiflow (TauCeti.flowOf (I := I) V) := by
  refine ⟨fun x ↦ TauCeti.flowOf_zero V x, fun s t _ _ x ↦ ?_⟩
  rw [add_comm]
  exact ((TauCeti.flowOf_add hV (hcomp.mem_flowDomain t x)
    (hcomp.mem_flowDomain s (TauCeti.flowOf (I := I) V t x))).2).symm

end ManifoldBridge

/-! ### 2. Koopman Infinitesimal Generator Limit and Chain Rules -/

section GeneratorAndChainRule

/-- **Infinitesimal generator limit characterization**: if `Φ 0 x = x` for all `x` and `g : X → F`
has Koopman generator `L` along `Φ`, then `t⁻¹ • (koopmanOp Φ t g x - g x)` tends to `L x` as
`t → 0⁺`. -/
theorem koopmanOp_slope_tendsto {X F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Φ : ℝ → X → X} {g L : X → F} (hΦ0 : ∀ x, Φ 0 x = x) (hgen : HasKoopmanGenerator Φ g L)
    (x : X) :
    Tendsto (fun t : ℝ ↦ t⁻¹ • (koopmanOp Φ t g x - g x)) (𝓝[>] (0 : ℝ)) (𝓝 (L x)) := by
  have h0 : g (Φ 0 x) = g x := congrArg g (hΦ0 x)
  have hslope := (hasDerivWithinAt_iff_tendsto_slope.mp (hgen x)).mono_left
    (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) fun _ (ht : (0 : ℝ) < _) ↦ ⟨le_of_lt ht, ne_of_gt ht⟩)
  refine hslope.congr' (mem_of_superset self_mem_nhdsWithin fun t _ ↦ ?_)
  simp [slope_def_module, h0, koopmanOp_apply]

/-- **Normed-space Koopman generator chain rule**: on normed `ℝ`-spaces `E` and `F`, along a map
`Φ : ℝ → E → E` with `Φ 0 x = x` and forward initial velocity
`HasDerivWithinAt (fun t ↦ Φ t x) (f x) (Ici 0) 0`, any observable `g : E → F` with Fréchet
derivative `Dg x` at every `x` has Koopman generator `x ↦ Dg x (f x)`. -/
theorem hasKoopmanGenerator_of_fderiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Φ : ℝ → E → E} {f : E → E} {g : E → F} {Dg : E → E →L[ℝ] F}
    (hΦ0 : ∀ x, Φ 0 x = x) (hΦd : ∀ x, HasDerivWithinAt (fun t ↦ Φ t x) (f x) (Ici (0 : ℝ)) 0)
    (hg : ∀ x, HasFDerivAt g (Dg x) x) :
    HasKoopmanGenerator Φ g (fun x ↦ Dg x (f x)) := by
  intro x
  have hg0 : HasFDerivAt g (Dg x) (Φ 0 x) := by rw [hΦ0 x]; exact hg x
  exact hg0.comp_hasDerivWithinAt (0 : ℝ) (hΦd x)

/-- **Euclidean gradient Koopman chain rule**: on `EuclideanSpace ℝ (Fin d)`, along `Φ` satisfying
`Φ 0 x = x` and `HasDerivWithinAt (fun t ↦ Φ t x) (f x) (Ici 0) 0`, an observable `g` with Riesz
gradient `gradg x` (`HasFDerivAt g (innerSL ℝ (gradg x)) x`) has Koopman generator
`x ↦ ⟪gradg x, f x⟫_ℝ`. -/
theorem hasKoopmanGenerator_euclidean_gradient {d : ℕ}
    {Φ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f gradg : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦd : ∀ x, HasDerivWithinAt (fun t ↦ Φ t x) (f x) (Ici (0 : ℝ)) 0)
    (hg : ∀ x, HasFDerivAt g (innerSL ℝ (gradg x)) x) :
    HasKoopmanGenerator Φ g (fun x ↦ ⟪gradg x, f x⟫_ℝ) := by
  have h := hasKoopmanGenerator_of_fderiv hΦ0 hΦd hg
  simpa only [innerSL_apply_apply] using h

/-- **Coordinate partial-derivative Koopman chain rule**: on `Fin d → ℝ`, along `Φ` satisfying
`Φ 0 x = x` and `HasDerivWithinAt (fun t ↦ Φ t x) (f x) (Ici 0) 0`, an observable `g` with Fréchet
derivative `Dg x` at every `x` has Koopman generator
`x ↦ ∑ i : Fin d, Dg x (Pi.single i 1) * f x i`. -/
theorem hasKoopmanGenerator_pi_coord {d : ℕ}
    {Φ : ℝ → (Fin d → ℝ) → (Fin d → ℝ)} {f : (Fin d → ℝ) → (Fin d → ℝ)}
    {g : (Fin d → ℝ) → ℝ} {Dg : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦd : ∀ x, HasDerivWithinAt (fun t ↦ Φ t x) (f x) (Ici (0 : ℝ)) 0)
    (hg : ∀ x, HasFDerivAt g (Dg x) x) :
    HasKoopmanGenerator Φ g (fun x ↦ ∑ i : Fin d, Dg x (Pi.single i (1 : ℝ)) * f x i) := by
  have h := hasKoopmanGenerator_of_fderiv hΦ0 hΦd hg
  refine fun x ↦ (h x).congr_deriv ?_
  have hx : f x = ∑ i : Fin d, f x i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
  dsimp only
  conv_lhs => rw [hx, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm]

/-- **Manifold Koopman generator chain rule**: along the global flow `TauCeti.flowOf V` of a `C¹`
complete vector field `V` on a boundaryless Hausdorff `C¹` manifold `M`, any observable `g : M → F`
with manifold Fréchet derivative `Dg x` at every `x : M` has Koopman generator `x ↦ Dg x (V x)`. -/
theorem hasKoopmanGenerator_manifold_flowOf {E H M F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 1 M]
    [BoundarylessManifold I M] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : (x : M) → TangentSpace I x}
    (hV : CMDiff 1 (fun x : M ↦ (⟨x, V x⟩ : TangentBundle I M)))
    (hcomp : TauCeti.IsCompleteVectorField V)
    {g : M → F} {Dg : (x : M) → TangentSpace I x →L[ℝ] F}
    (hg : ∀ x : M, HasMFDerivAt I 𝓘(ℝ, F) g x (Dg x)) :
    HasKoopmanGenerator (TauCeti.flowOf (I := I) V) g (fun x ↦ Dg x (V x)) := by
  intro x
  set γ : ℝ → M := fun t ↦ TauCeti.flowOf (I := I) V t x
  have huniv : {t : ℝ | (t, x) ∈ TauCeti.flowDomain V} = Set.univ := by
    simp [hcomp.flowDomain_eq_univ]
  have hmf := ((TauCeti.isMIntegralCurveOn_flowOf hV x).isMIntegralCurveAt (t₀ := (0 : ℝ))
    (by rw [huniv]; exact Filter.univ_mem)).hasMFDerivAt
  have hderiv := TauCeti.Manifold.hasDerivAt_comp_curve (hg (γ 0)).mdifferentiableAt hmf
  have h0 : γ 0 = x := TauCeti.flowOf_zero V x
  have heq : mvfderiv I g (γ 0) (V (γ 0)) = Dg x (V x) := by
    have hmv : mvfderiv I g (γ 0) (V (γ 0)) = Dg (γ 0) (V (γ 0)) := by
      simp [mvfderiv, (hg (γ 0)).mfderiv]
      rfl
    rw [hmv]
    exact congrArg (fun z : M ↦ Dg z (V z)) h0
  exact (hderiv.congr_deriv heq).hasDerivWithinAt

end GeneratorAndChainRule

/-! ### 3. Eigenfunctions, Summable Modal Expansions, and Vector Modes -/

section ModalExpansions

/-- Complex-valued Koopman generator eigenfunction evolution: along a semiflow `Φ`, a
continuous-orbit generator eigenfunction `φ : X → ℂ` with eigenvalue `lam` satisfies
`koopmanOp Φ t φ x₀ = Complex.exp (lam * t) * φ x₀` for all `t ≥ 0`. -/
theorem koopmanOp_eq_complexExp_of_eigen {X : Type*} {Φ : ℝ → X → X} (hΦ : IsSemiflow Φ)
    {φ : X → ℂ} {lam : ℂ} (hcont : HasContinuousKoopmanOrbit Φ φ)
    (hgen : IsKoopmanGenEigenfunction Φ φ lam) {t : ℝ} (ht : 0 ≤ t) (x₀ : X) :
    koopmanOp Φ t φ x₀ = Complex.exp (lam * (t : ℂ)) * φ x₀ := by
  simpa only [koopmanOp_apply] using
    hΦ.apply_eq_complexExp_of_isKoopmanGenEigenfunction hcont hgen ht x₀

/-- **Summable Koopman eigenfunction expansion**: along a semiflow `Φ`, if `g : X → ℂ` admits a
pointwise summable expansion `HasSum (fun j ↦ c j * φ j x) (g x)` over `ι` and each `φ j` is a
continuous-orbit generator eigenfunction with eigenvalue `lam j`, then for all `t ≥ 0` and
`x₀ : X`, `HasSum (fun j ↦ c j * φ j x₀ * Complex.exp (lam j * t)) (g (Φ t x₀))`. -/
theorem hasSum_koopmanOp_eigenfunction_expansion {X ι : Type*} {Φ : ℝ → X → X}
    (hΦ : IsSemiflow Φ) {g : X → ℂ} {c : ι → ℂ} {φ : ι → X → ℂ} {lam : ι → ℂ}
    (hexp : ∀ x : X, HasSum (fun j ↦ c j * φ j x) (g x))
    (hcont : ∀ j : ι, HasContinuousKoopmanOrbit Φ (φ j))
    (hgen : ∀ j : ι, IsKoopmanGenEigenfunction Φ (φ j) (lam j)) {t : ℝ} (ht : 0 ≤ t) (x₀ : X) :
    HasSum (fun j ↦ c j * φ j x₀ * Complex.exp (lam j * (t : ℂ))) (g (Φ t x₀)) := by
  refine (hexp (Φ t x₀)).congr_fun fun j ↦ ?_
  rw [hΦ.apply_eq_complexExp_of_isKoopmanGenEigenfunction (hcont j) (hgen j) ht x₀]
  ring

/-- **Pointwise `tsum` identity for a summable Koopman eigenfunction expansion**: under the
hypotheses of `hasSum_koopmanOp_eigenfunction_expansion`,
`g (Φ t x₀) = ∑' j : ι, c j * φ j x₀ * Complex.exp (lam j * t)` for all `t ≥ 0`. -/
theorem tsum_koopmanOp_eigenfunction_expansion {X ι : Type*} {Φ : ℝ → X → X}
    (hΦ : IsSemiflow Φ) {g : X → ℂ} {c : ι → ℂ} {φ : ι → X → ℂ} {lam : ι → ℂ}
    (hexp : ∀ x : X, HasSum (fun j ↦ c j * φ j x) (g x))
    (hcont : ∀ j : ι, HasContinuousKoopmanOrbit Φ (φ j))
    (hgen : ∀ j : ι, IsKoopmanGenEigenfunction Φ (φ j) (lam j)) {t : ℝ} (ht : 0 ≤ t) (x₀ : X) :
    g (Φ t x₀) = ∑' j : ι, c j * φ j x₀ * Complex.exp (lam j * (t : ℂ)) :=
  (hasSum_koopmanOp_eigenfunction_expansion hΦ hexp hcont hgen ht x₀).tsum_eq.symm

/-- **Finite vector-mode forward derivative along a semiflow**: for `g : X → (Fin d → ℂ)` given by
`g x = ∑ j : ι, φ j x • c j` over `[Fintype ι]`, where each `φ j` is a continuous-orbit Koopman
generator eigenfunction with eigenvalue `lam j`, `s ↦ g (Φ s x₀)` has derivative within `Ici 0` at
`t ≥ 0` equal to `∑ j, (lam j * Complex.exp (lam j * t) * φ j x₀) • c j`. -/
theorem hasDerivAt_vec_modal_sum {X ι : Type*} [Fintype ι] {d : ℕ} {Φ : ℝ → X → X}
    (hΦ : IsSemiflow Φ) {g : X → (Fin d → ℂ)} (c : ι → (Fin d → ℂ)) (φ : ι → X → ℂ)
    (lam : ι → ℂ) (hg : ∀ x : X, g x = ∑ j : ι, φ j x • c j)
    (hcont : ∀ j : ι, HasContinuousKoopmanOrbit Φ (φ j))
    (hgen : ∀ j : ι, IsKoopmanGenEigenfunction Φ (φ j) (lam j)) {t : ℝ} (ht : 0 ≤ t) (x₀ : X) :
    HasDerivWithinAt (fun s : ℝ ↦ g (Φ s x₀))
      (∑ j : ι, (lam j * Complex.exp (lam j * (t : ℂ)) * φ j x₀) • c j) (Ici (0 : ℝ)) t := by
  have heq : (fun s : ℝ ↦ g (Φ s x₀)) =ᶠ[𝓝[Ici (0 : ℝ)] t]
      fun s : ℝ ↦ ∑ j : ι, (Complex.exp (lam j * (s : ℂ)) * φ j x₀) • c j := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 ≤ s)
    rw [hg (Φ s x₀)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hΦ.apply_eq_complexExp_of_isKoopmanGenEigenfunction (hcont j) (hgen j) hs x₀]
  have hterm : ∀ j : ι, HasDerivAt
      (fun s : ℝ ↦ (Complex.exp (lam j * (s : ℂ)) * φ j x₀) • c j)
      ((lam j * Complex.exp (lam j * (t : ℂ)) * φ j x₀) • c j) t := by
    intro j
    have hmul : HasDerivAt (fun s : ℝ ↦ lam j * (s : ℂ)) (lam j) t := by
      have hof : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) t :=
        Complex.ofRealCLM.hasDerivAt
      simpa only [mul_one] using hof.const_mul (lam j)
    have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (lam j * (s : ℂ)))
        (Complex.exp (lam j * (t : ℂ)) * lam j) t := by
      exact hmul.cexp
    have hcoeff : HasDerivAt (fun s : ℝ ↦ Complex.exp (lam j * (s : ℂ)) * φ j x₀)
        (lam j * Complex.exp (lam j * (t : ℂ)) * φ j x₀) t := by
      exact (hexp.mul_const (φ j x₀)).congr_deriv (by ring)
    exact hcoeff.smul_const (c j)
  have hsum : HasDerivWithinAt (fun s : ℝ ↦ ∑ j : ι, (Complex.exp (lam j * (s : ℂ)) * φ j x₀) • c j)
      (∑ j : ι, (lam j * Complex.exp (lam j * (t : ℂ)) * φ j x₀) • c j) (Ici (0 : ℝ)) t :=
    (HasDerivAt.fun_sum fun j _ ↦ hterm j).hasDerivWithinAt
  exact hsum.congr_of_eventuallyEq heq (by
    rw [hg (Φ t x₀)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hΦ.apply_eq_complexExp_of_isKoopmanGenEigenfunction (hcont j) (hgen j) ht x₀])

/-- **Koopman generator of a finite vector-valued modal expansion**: along a semiflow `Φ`, if
`g x = ∑ j : ι, φ j x • c j` with continuous-orbit generator eigenfunctions `φ j` of eigenvalues
`lam j`, then `HasKoopmanGenerator Φ g (fun x ↦ ∑ j : ι, (lam j * φ j x) • c j)`. -/
theorem hasKoopmanGenerator_vec_modal_sum {X ι : Type*} [Fintype ι] {d : ℕ} {Φ : ℝ → X → X}
    (hΦ : IsSemiflow Φ) {g : X → (Fin d → ℂ)} (c : ι → (Fin d → ℂ)) (φ : ι → X → ℂ)
    (lam : ι → ℂ) (hg : ∀ x : X, g x = ∑ j : ι, φ j x • c j)
    (hcont : ∀ j : ι, HasContinuousKoopmanOrbit Φ (φ j))
    (hgen : ∀ j : ι, IsKoopmanGenEigenfunction Φ (φ j) (lam j)) :
    HasKoopmanGenerator Φ g (fun x ↦ ∑ j : ι, (lam j * φ j x) • c j) := by
  intro x
  simpa only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] using
    hasDerivAt_vec_modal_sum hΦ c φ lam hg hcont hgen le_rfl x

end ModalExpansions

/-! ### 4. Scalar Linear ODE `dx/dt = μ x` and Monomial Eigenfunctions -/

section LinearScalarExample

/-- Exact flow `Φ_t(x) = x * e^{μ t}` of the scalar complex linear ODE `dx/dt = μ x`. -/
noncomputable def linearScalarFlow (μ : ℂ) (t : ℝ) (x : ℂ) : ℂ :=
  x * Complex.exp (μ * (t : ℂ))

/-- Definitional expansion of `linearScalarFlow`. -/
theorem linearScalarFlow_def (μ : ℂ) (t : ℝ) (x : ℂ) :
    linearScalarFlow μ t x = x * Complex.exp (μ * (t : ℂ)) := rfl

/-- Evaluation formula for `linearScalarFlow`. -/
@[simp, grind =]
theorem linearScalarFlow_apply (μ : ℂ) (t : ℝ) (x : ℂ) :
    linearScalarFlow μ t x = x * Complex.exp (μ * (t : ℂ)) := rfl

/-- `linearScalarFlow μ` is a one-parameter semiflow on `ℂ`. -/
theorem isSemiflow_linearScalarFlow (μ : ℂ) : IsSemiflow (linearScalarFlow μ) := by
  refine ⟨fun x ↦ by simp, fun s t _ _ x ↦ ?_⟩
  simp only [linearScalarFlow_apply, Complex.ofReal_add, mul_add, Complex.exp_add]
  ring

/-- **Monomial eigenfunctions of the scalar linear flow**: for every `μ : ℂ` and `n : ℕ`, the
monomial observable `x ↦ x ^ n` is a Koopman generator eigenfunction of `linearScalarFlow μ` with
eigenvalue `(n : ℂ) * μ`. -/
theorem isKoopmanGenEigenfunction_linearScalar_pow (μ : ℂ) (n : ℕ) :
    IsKoopmanGenEigenfunction (linearScalarFlow μ) (fun x : ℂ ↦ x ^ n) ((n : ℂ) * μ) := by
  intro x
  have hmul : HasDerivAt (fun t : ℝ ↦ μ * (t : ℂ)) μ 0 := by
    have hof : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) 0 := Complex.ofRealCLM.hasDerivAt
    simpa only [mul_one] using hof.const_mul μ
  have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (μ * (t : ℂ))) μ 0 := by
    simpa only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] using hmul.cexp
  have hflow : HasDerivAt (fun t : ℝ ↦ linearScalarFlow μ t x) (μ * x) 0 := by
    simpa only [linearScalarFlow_apply, mul_comm] using hexp.const_mul x
  have hbase : linearScalarFlow μ 0 x = x := by simp
  have hderiv : ((n : ℂ) * linearScalarFlow μ 0 x ^ (n - 1)) * (μ * x) = ((n : ℂ) * μ) * x ^ n := by
    rw [hbase]
    cases n with
    | zero => simp
    | succ k => simp only [Nat.add_sub_cancel]; ring
  have hf : HasDerivAt (fun y : ℂ ↦ y ^ n) ((n : ℂ) * linearScalarFlow μ 0 x ^ (n - 1))
      (linearScalarFlow μ 0 x) := hasDerivAt_pow n _
  exact ((hf.comp (0 : ℝ) hflow).congr_deriv hderiv).hasDerivWithinAt

/-- **Counterexample to power-law generator eigenvalues on `linearScalarFlow`**: at `μ = 3`
(`‖(3 : ℂ)‖ ≠ 1`) and degree `n = 2`, the quadratic observable `x ↦ x ^ 2` does not have Koopman
generator eigenvalue `3 ^ 2` along `linearScalarFlow 3`, and its unit-time evolution at `x₀ = 1`
does not equal `exp (3 ^ 2 * 1) * 1 ^ 2`. -/
theorem not_isKoopmanGenEigenfunction_linearScalar_source_erratum :
    ‖(3 : ℂ)‖ ≠ 1 ∧
      ¬ IsKoopmanGenEigenfunction (linearScalarFlow 3) (fun x : ℂ ↦ x ^ 2) ((3 : ℂ) ^ 2) ∧
      (fun x : ℂ ↦ x ^ 2) (linearScalarFlow 3 1 1) ≠
        Complex.exp (((3 : ℂ) ^ 2) * (1 : ℝ)) * (fun x : ℂ ↦ x ^ 2) 1 := by
  refine ⟨by norm_num, fun h9 ↦ ?_, ?_⟩
  · have h6 := isKoopmanGenEigenfunction_linearScalar_pow (3 : ℂ) 2
    have heq := congrFun (h6.unique h9) (1 : ℂ)
    norm_num at heq
  · simp only [linearScalarFlow_apply, one_mul, Complex.ofReal_one, mul_one, ← Complex.exp_nat_mul]
    intro hEq
    have hre := congrArg Complex.re hEq
    have hl : (Complex.exp ((2 : ℕ) * (3 : ℂ))).re = Real.exp 6 := by
      rw [show ((2 : ℕ) : ℂ) * (3 : ℂ) = ((6 : ℝ) : ℂ) by norm_num, Complex.exp_ofReal_re]
    have hr : (Complex.exp ((3 : ℂ) ^ 2) * (1 : ℂ) ^ 2).re = Real.exp 9 := by
      rw [one_pow, mul_one, show ((3 : ℂ) ^ 2) = ((9 : ℝ) : ℂ) by norm_num,
        Complex.exp_ofReal_re]
    rw [hl, hr] at hre
    exact absurd hre (ne_of_lt (Real.exp_lt_exp.mpr (by norm_num)))

/-- First-degree monomial evolution along `linearScalarFlow μ` satisfies
`(fun x ↦ x ^ 1) (linearScalarFlow μ t x₀) = Complex.exp (1 * μ * t) * x₀`. -/
theorem linearScalar_mode_id (μ : ℂ) (t : ℝ) (x₀ : ℂ) :
    ((fun x : ℂ ↦ x ^ 1) (linearScalarFlow μ t x₀)) =
      Complex.exp (((1 : ℕ) : ℂ) * μ * (t : ℂ)) * x₀ := by
  simp [linearScalarFlow_apply, mul_comm]

end LinearScalarExample

end Papers.arxiv_2202_09501

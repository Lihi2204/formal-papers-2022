module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lukang Sun, Peter Richtárik, "A Note on the Convergence of Mirrored Stein Variational Gradient
Descent under (L_0,L_1)-Smoothness Condition", arXiv:2206.09709 (v1),
https://arxiv.org/abs/2206.09709v1. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2206_09709.SteinDynamics
public import Papers.arxiv_2206_09709.Witnesses

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.Morse.Linearization
import TauCeti.Analysis.InnerProductSpace.LinearIsometry
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Score-Based Mirrored Stein Fisher Information and Integration-by-Parts Identities

Score-based primal and dual Mirrored Stein operators and Fisher information, density pushforward
and score transformation under mirror diffeomorphisms, integration-by-parts bridges to the
score-free MSVGD operator, primal divergence representation, and boundary analysis on the
probability simplex, following Lukang Sun and Peter Richtárik (`arXiv:2206.09709v1`).

## Main declarations

* Score-based operators and Euclidean case: `primalScoreSteinIntegrand`, `primalScoreSteinDir`,
  `primalScoreSteinInfo`, `dualScoreSteinIntegrand`, `dualScoreSteinDir`, `dualScoreSteinInfo`,
  `fderiv_gradient_halfNormSq`, `primalScoreSteinInfo_halfNormSq`.
* Mirror density transformation and primal-dual equivalence:
  `IsMirrorMap.map_withDensity_gradient_psiStar`, `IsMirrorMap.log_density_ratio_eq_dual`,
  `IsMirrorMap.hessianStar_apply_gradient_eq`, `primalScoreSteinDir_eq_dualScoreSteinDir`,
  `integrable_dualScoreSteinIntegrand`, `dualScoreSteinDir_eq_integral`,
  `inner_dualScoreSteinDir_eq_integral`, `dualScoreSteinInfo_eq_norm_sq`,
  `primalScoreSteinInfo_eq_dualScoreSteinInfo`,
  `primalScoreSteinInfo_map_gradient_psiStar_eq_norm_sq`.
* Score-to-score-free bridge: `integral_fderiv_eq_zero`,
  `dualScoreSteinDir_eq_mirroredSteinDir`, `primalScoreSteinInfo_eq_mirroredSteinInfo`.
* Primal integration by parts and simplex boundary analysis:
  `primalKernelInvHessianDiv`, `primalScoreSteinDir_eq_neg_score_sub_div`,
  `jacobianMatrix_gradient_simplexLogSumExp_comp`, `jacobianMatrix_simplexInvHessian_dim_one`,
  `tendsto_zero_simplexInvHessian_dim_one`, `not_tendsto_zero_simplexInvHessian_dim_two`.

## Source correspondence

* `\label{sec:prelimi}`, `\label{eq:gmu}` (`arxiv.tex`):
  `primalScoreSteinIntegrand`, `primalScoreSteinDir`, `primalScoreSteinInfo`,
  `fderiv_gradient_halfNormSq`, `primalScoreSteinInfo_halfNormSq`.
* `\label{lem:oonnee}`, `\label{eq:noisy}` (`arxiv.tex`):
  `IsMirrorMap.map_withDensity_gradient_psiStar`, `IsMirrorMap.log_density_ratio_eq_dual`,
  `IsMirrorMap.hessianStar_apply_gradient_eq`, `primalScoreSteinDir_eq_dualScoreSteinDir`,
  `dualScoreSteinInfo_eq_norm_sq`, `primalScoreSteinInfo_eq_dualScoreSteinInfo`,
  `dualScoreSteinDir_eq_mirroredSteinDir`, `primalScoreSteinInfo_eq_mirroredSteinInfo`.
* `\label{lem:ttwwoo}` (`arxiv.tex`):
  `primalKernelInvHessianDiv`, `primalScoreSteinDir_eq_neg_score_sub_div`,
  `tendsto_zero_simplexInvHessian_dim_one`, `not_tendsto_zero_simplexInvHessian_dim_two`.

## Formalization Notes

* Following `\label{lem:ttwwoo}` (line 423 of `arxiv.tex`), the
  paper states that when the kernel `k` and density of `μ` are bounded, the boundary vanishing
  condition `k(θ, ·) ∇²Ψ(θ)⁻¹ μ(θ) → 0` as `θ → ∂Ω` holds for `probabilitySimplexSub d` with
  `simplexNegEntropy d`. On `interior (probabilitySimplexSub d)`, `(∇²Ψ(θ)⁻¹)_{ij}` equals
  `δ_{ij} θ_i - θ_i θ_j` (`jacobianMatrix_gradient_simplexLogSumExp_comp`), which vanishes on
  `∂Ω = {0, 1}` for `d = 1` (`tendsto_zero_simplexInvHessian_dim_one`), whereas for `d ≥ 2` the
  `(0, 0)` entry `θ_0 (1 - θ_0)` approaches `1 / 4 ≠ 0` at `(1 / 2, 0, …, 0) ∈ ∂Ω`
  (`not_tendsto_zero_simplexInvHessian_dim_two`). All main convergence results instead use dual
  integration by parts on `ℝ^d` (`dualScoreSteinDir_eq_mirroredSteinDir`).
* In the appendix proof of `\label{lem:ttwwoo}` (line 985), integration by parts omits the minus
  sign on `∫ ∇_θ · (k(θ, ·) ∇²Ψ(θ)⁻¹) dμ(θ)`, whereas line 419 of `\label{lem:ttwwoo}` (apart from
  writing `log(π)(x)` for `log(π)(θ)`) has the valid signs
  (`primalScoreSteinDir_eq_neg_score_sub_div`).
-/

public section

noncomputable section

namespace Papers.arxiv_2206_09709

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped Matrix Gradient ENNReal BigOperators

/-! ## Section 1: Score-Based Operators, Mirrored Stein Fisher Information, and Euclidean Case -/

section ScoreDefs

variable {d : ℕ} (H₀ : Type*) [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
  [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ]

/-- Pointwise primal score-based Stein integrand `θ ↦ ((∇²Ψ*(∇Ψ(θ))) (∇ell(θ))) ⊗ k(θ, ·)`. -/
def primalScoreSteinIntegrand (Ψ ΨStar ell : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : PiLp 2 (fun _ : Fin d ↦ H₀) :=
  WithLp.toLp 2 (fun i ↦
    ((fderiv ℝ (gradient ΨStar) (gradient Ψ θ)) (gradient ell θ)) i • kerFeature H₀ θ)

/-- Primal score-based Stein direction `∫ k(θ, ·) ∇²Ψ(θ)⁻¹ ∇_θ ell(θ) dμ(θ)` in `H₀^d`. -/
def primalScoreSteinDir (Ψ ΨStar ell : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) : PiLp 2 (fun _ : Fin d ↦ H₀) :=
  WithLp.toLp 2 (fun i ↦ ∫ θ, primalScoreSteinIntegrand H₀ Ψ ΨStar ell θ i ∂μ)

/-- Score-based Mirrored Stein Fisher information `I_Stein(μ | π)` with mirror map `(Ψ, ΨStar)` and
primal log-density ratio `ell`, defined as the kernelized double integral over `μ × μ`. -/
def primalScoreSteinInfo (Ψ ΨStar ell : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ∫ θ, ∫ θ', scalarKernel H₀ θ θ' *
    ⟪(fderiv ℝ (gradient ΨStar) (gradient Ψ θ)) (gradient ell θ),
      (fderiv ℝ (gradient ΨStar) (gradient Ψ θ')) (gradient ell θ')⟫_ℝ ∂μ ∂μ

/-- Pointwise dual score-based Stein integrand `x ↦ ∇ellBar(x) ⊗ k_Ψ(x, ·)` in `H₀^d`. -/
def dualScoreSteinIntegrand (ΨStar ellBar : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : PiLp 2 (fun _ : Fin d ↦ H₀) :=
  WithLp.toLp 2 (fun i ↦ gradient ellBar x i • mirroredKerFeature H₀ ΨStar x)

/-- Dual score-based Stein direction `∫ k(∇Ψ*(x), ·) ∇_x ellBar(x) dμ̄(x)` in `H₀^d`. -/
def dualScoreSteinDir (ΨStar ellBar : EuclideanSpace ℝ (Fin d) → ℝ)
    (μBar : Measure (EuclideanSpace ℝ (Fin d))) : PiLp 2 (fun _ : Fin d ↦ H₀) :=
  WithLp.toLp 2 (fun i ↦ ∫ x, dualScoreSteinIntegrand H₀ ΨStar ellBar x i ∂μBar)

/-- Dual score-based Stein Fisher information
`∫ x, ∫ y, k(∇Ψ*(x), ∇Ψ*(y)) ⟪∇ellBar(x), ∇ellBar(y)⟫ dμ̄(y) dμ̄(x)`. -/
def dualScoreSteinInfo (ΨStar ellBar : EuclideanSpace ℝ (Fin d) → ℝ)
    (μBar : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ∫ x, ∫ y, mirroredKernel H₀ ΨStar x y * ⟪gradient ellBar x, gradient ellBar y⟫_ℝ ∂μBar ∂μBar

end ScoreDefs

section ScoreBasicAPI

variable {d : ℕ} {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
  [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ]

theorem primalScoreSteinIntegrand_def (Ψ ΨStar ell : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    primalScoreSteinIntegrand H₀ Ψ ΨStar ell θ = WithLp.toLp 2 (fun i ↦
      ((fderiv ℝ (gradient ΨStar) (gradient Ψ θ)) (gradient ell θ)) i • kerFeature H₀ θ) := by rfl

@[simp, grind =]
theorem primalScoreSteinIntegrand_apply (Ψ ΨStar ell : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    primalScoreSteinIntegrand H₀ Ψ ΨStar ell θ i =
      ((fderiv ℝ (gradient ΨStar) (gradient Ψ θ)) (gradient ell θ)) i • kerFeature H₀ θ := by rfl

theorem primalScoreSteinDir_def (Ψ ΨStar ell : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    primalScoreSteinDir H₀ Ψ ΨStar ell μ =
      WithLp.toLp 2 (fun i ↦ ∫ θ, primalScoreSteinIntegrand H₀ Ψ ΨStar ell θ i ∂μ) := by rfl

@[simp, grind =]
theorem primalScoreSteinDir_apply (Ψ ΨStar ell : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (i : Fin d) :
    primalScoreSteinDir H₀ Ψ ΨStar ell μ i =
      ∫ θ, primalScoreSteinIntegrand H₀ Ψ ΨStar ell θ i ∂μ := by rfl

theorem primalScoreSteinInfo_def (Ψ ΨStar ell : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    primalScoreSteinInfo H₀ Ψ ΨStar ell μ =
      ∫ θ, ∫ θ', scalarKernel H₀ θ θ' *
        ⟪(fderiv ℝ (gradient ΨStar) (gradient Ψ θ)) (gradient ell θ),
          (fderiv ℝ (gradient ΨStar) (gradient Ψ θ')) (gradient ell θ')⟫_ℝ ∂μ ∂μ := by rfl

theorem dualScoreSteinIntegrand_def (ΨStar ellBar : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    dualScoreSteinIntegrand H₀ ΨStar ellBar x =
      WithLp.toLp 2 (fun i ↦ gradient ellBar x i • mirroredKerFeature H₀ ΨStar x) := by rfl

@[simp, grind =]
theorem dualScoreSteinIntegrand_apply (ΨStar ellBar : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    dualScoreSteinIntegrand H₀ ΨStar ellBar x i =
      gradient ellBar x i • mirroredKerFeature H₀ ΨStar x := by rfl

theorem dualScoreSteinDir_def (ΨStar ellBar : EuclideanSpace ℝ (Fin d) → ℝ)
    (μBar : Measure (EuclideanSpace ℝ (Fin d))) :
    dualScoreSteinDir H₀ ΨStar ellBar μBar =
      WithLp.toLp 2 (fun i ↦ ∫ x, dualScoreSteinIntegrand H₀ ΨStar ellBar x i ∂μBar) := by rfl

@[simp, grind =]
theorem dualScoreSteinDir_apply (ΨStar ellBar : EuclideanSpace ℝ (Fin d) → ℝ)
    (μBar : Measure (EuclideanSpace ℝ (Fin d))) (i : Fin d) :
    dualScoreSteinDir H₀ ΨStar ellBar μBar i =
      ∫ x, dualScoreSteinIntegrand H₀ ΨStar ellBar x i ∂μBar := by rfl

theorem dualScoreSteinInfo_def (ΨStar ellBar : EuclideanSpace ℝ (Fin d) → ℝ)
    (μBar : Measure (EuclideanSpace ℝ (Fin d))) :
    dualScoreSteinInfo H₀ ΨStar ellBar μBar =
      ∫ x, ∫ y, mirroredKernel H₀ ΨStar x y *
        ⟪gradient ellBar x, gradient ellBar y⟫_ℝ ∂μBar ∂μBar := by rfl

/-- For `x ↦ ‖x‖² / 2`, `fderiv ℝ (gradient _)` is the identity continuous linear map on `ℝ^d`. -/
theorem fderiv_gradient_halfNormSq (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (gradient (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2 / 2)) x =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
  have hgrad : gradient (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2 / 2) = id := by
    ext y; have h := TauCeti.hasGradientAt_mul_norm_sq_add 1 0 y
    have hfun : (fun z : EuclideanSpace ℝ (Fin d) ↦ 1 / 2 * ‖z‖ ^ 2 + 0) =
        fun z ↦ ‖z‖ ^ 2 / 2 := by ext z; ring
    rw [hfun, one_smul] at h; rw [h.gradient]; rfl
  rw [hgrad]; exact fderiv_id

/-- Euclidean reduction: for `Ψ(θ) = ‖θ‖² / 2` and `Ψ*(x) = ‖x‖² / 2`, `primalScoreSteinInfo`
reduces to standard Stein Fisher information `∫ θ, ∫ θ', k(θ, θ') ⟪∇ell(θ), ∇ell(θ')⟫ dμ dμ`. -/
theorem primalScoreSteinInfo_halfNormSq (ell : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    primalScoreSteinInfo H₀ (fun θ ↦ ‖θ‖ ^ 2 / 2) (fun x ↦ ‖x‖ ^ 2 / 2) ell μ =
      ∫ θ, ∫ θ', scalarKernel H₀ θ θ' * ⟪gradient ell θ, gradient ell θ'⟫_ℝ ∂μ ∂μ := by
  simp only [primalScoreSteinInfo_def, fderiv_gradient_halfNormSq, ContinuousLinearMap.id_apply]

end ScoreBasicAPI

/-! ## Section 2: Mirror Density Pushforward and Score Transformation -/

section LemmaOne

variable {d : ℕ}

/-- Pushing a nonnegative Lebesgue density `qBar` on `ℝ^d` forward along `∇Ψ*` yields the measure
on `interior Ω` with Lebesgue density `θ ↦ qBar(∇Ψ(θ)) det(∇²Ψ(θ))`. -/
theorem IsMirrorMap.map_withDensity_gradient_psiStar
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {Ψ ΨStar : EuclideanSpace ℝ (Fin d) → ℝ} {K : ℝ}
    (hΨ : IsMirrorMap Ω Ψ ΨStar K) {qBar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : ∀ x, 0 ≤ qBar x) :
    (volume.withDensity (fun x ↦ ENNReal.ofReal (qBar x))).map (gradient ΨStar) =
      (volume.restrict (interior Ω)).withDensity (fun θ ↦
        ENNReal.ofReal (qBar (gradient Ψ θ) * (fderiv ℝ (gradient Ψ) θ).det)) := by
  ext s hs
  rw [Measure.map_apply (TauCeti.measurable_gradient ΨStar) hs,
    withDensity_apply _ (hs.preimage (TauCeti.measurable_gradient ΨStar)),
    withDensity_apply _ hs, Measure.restrict_restrict hs]
  let u := s ∩ interior Ω
  have hu_meas : MeasurableSet u := hs.inter isOpen_interior.measurableSet
  have himg : gradient Ψ '' u = gradient ΨStar ⁻¹' s := by
    ext x; refine ⟨?_, fun hxs ↦ ⟨gradient ΨStar x, ⟨hxs, hΨ.gradient_psiStar_mem_interior x⟩,
      hΨ.gradient_psi_gradient_psiStar x⟩⟩
    rintro ⟨θ, ⟨hθs, hθint⟩, rfl⟩; simpa [hΨ.gradient_psiStar_gradient_psi hθint] using hθs
  have hfd : ∀ θ ∈ u, HasFDerivWithinAt (gradient Ψ) (fderiv ℝ (gradient Ψ) θ) u θ := fun θ hθ ↦ by
    have h' := (hΨ.contDiffAt_psi hθ.2).hasFDerivAt_gradient
    rw [← TauCeti.fderiv_gradient] at h'; exact h'.hasFDerivWithinAt
  have hinj : InjOn (gradient Ψ) u := fun θ₁ h₁ θ₂ h₂ heq ↦ by
    have h := congrArg (gradient ΨStar) heq
    rwa [hΨ.gradient_psiStar_gradient_psi h₁.2, hΨ.gradient_psiStar_gradient_psi h₂.2] at h
  rw [← himg, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hu_meas hfd hinj]
  refine setLIntegral_congr_fun hu_meas fun θ hθ ↦ ?_
  rw [abs_of_pos (hΨ.det_hessian_pos hθ.2), mul_comm, ENNReal.ofReal_mul (hq (gradient Ψ θ))]

/-- Positive Jacobian determinants cancel in primal-to-dual log-density ratios on `interior Ω`. -/
theorem IsMirrorMap.log_density_ratio_eq_dual
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {Ψ ΨStar : EuclideanSpace ℝ (Fin d) → ℝ} {K : ℝ}
    (hΨ : IsMirrorMap Ω Ψ ΨStar K) (qBar pBar : EuclideanSpace ℝ (Fin d) → ℝ)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ interior Ω) :
    Real.log ((qBar (gradient Ψ θ) * (fderiv ℝ (gradient Ψ) θ).det) /
        (pBar (gradient Ψ θ) * (fderiv ℝ (gradient Ψ) θ).det)) =
      Real.log (qBar (gradient Ψ θ) / pBar (gradient Ψ θ)) := by
  rw [mul_div_mul_right _ _ (hΨ.det_hessian_pos hθ).ne']

/-- Chain-rule identity on `interior Ω`: if `ell` agrees with `ellBar ∘ ∇Ψ` on `interior Ω` and
`ellBar` is differentiable at `∇Ψ(θ)`, then `∇²Ψ*(∇Ψ(θ)) (∇ell(θ)) = ∇ellBar(∇Ψ(θ))`. -/
theorem IsMirrorMap.hessianStar_apply_gradient_eq
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {Ψ ΨStar : EuclideanSpace ℝ (Fin d) → ℝ} {K : ℝ}
    (hΨ : IsMirrorMap Ω Ψ ΨStar K) {ell ellBar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hell : Set.EqOn ell (ellBar ∘ gradient Ψ) (interior Ω))
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ interior Ω)
    (hdiff : DifferentiableAt ℝ ellBar (gradient Ψ θ)) :
    (fderiv ℝ (gradient ΨStar) (gradient Ψ θ)) (gradient ell θ) =
      gradient ellBar (gradient Ψ θ) := by
  have hΨ_fd : HasFDerivAt (gradient Ψ) (fderiv ℝ (gradient Ψ) θ) θ := by
    have h' := (hΨ.contDiffAt_psi hθ).hasFDerivAt_gradient; rwa [← TauCeti.fderiv_gradient] at h'
  have hell_fd : HasFDerivAt ell
      ((fderiv ℝ ellBar (gradient Ψ θ)).comp (fderiv ℝ (gradient Ψ) θ)) θ :=
    (hdiff.hasFDerivAt.comp θ hΨ_fd).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_interior.mem_nhds hθ) hell)
  have hsymm := (hΨ.contDiffAt_psi hθ).isSelfAdjoint_hessianOperator.isSymmetric
  have hgrad_eq : gradient ell θ = fderiv ℝ (gradient Ψ) θ (gradient ellBar (gradient Ψ θ)) := by
    refine ext_inner_right ℝ fun v ↦ ?_
    have h1 : ⟪gradient ell θ, v⟫_ℝ = fderiv ℝ ell θ v := by
      rw [← toDual_apply_apply (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d)), toDual_gradient]
    have h2 : fderiv ℝ ellBar (gradient Ψ θ) (fderiv ℝ (gradient Ψ) θ v) =
        ⟪gradient ellBar (gradient Ψ θ), fderiv ℝ (gradient Ψ) θ v⟫_ℝ := by
      rw [← toDual_apply_apply (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d)), toDual_gradient]
    have h3 := hsymm (gradient ellBar (gradient Ψ θ)) v
    rw [← TauCeti.fderiv_gradient] at h3
    simp only [ContinuousLinearMap.coe_coe] at h3
    rw [h1, hell_fd.fderiv, ContinuousLinearMap.comp_apply, h2, ← h3]
  rw [hgrad_eq]
  simpa using congrArg
    (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) ↦
      L (gradient ellBar (gradient Ψ θ))) (hΨ.hessianStar_comp_hessian hθ)

section ScoreEquiv

variable {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
  [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ]

/-- Equivalence of primal and dual score-based Stein directions: if `μ (interior Ω)ᶜ = 0`,
`kerFeature H₀` is continuous on `interior Ω`, and `ell` agrees with `ellBar ∘ ∇Ψ` on `interior Ω`
with `ellBar` differentiable at `∇Ψ(θ)` for every `θ ∈ interior Ω`, then
`primalScoreSteinDir H₀ Ψ ΨStar ell μ = dualScoreSteinDir H₀ ΨStar ellBar (μ.map (∇Ψ))`. -/
theorem primalScoreSteinDir_eq_dualScoreSteinDir
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {Ψ ΨStar : EuclideanSpace ℝ (Fin d) → ℝ} {K : ℝ}
    (hΨ : IsMirrorMap Ω Ψ ΨStar K) (hker : ContinuousOn (kerFeature H₀) (interior Ω))
    {ell ellBar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hell : Set.EqOn ell (ellBar ∘ gradient Ψ) (interior Ω))
    (hdiff : ∀ θ ∈ interior Ω, DifferentiableAt ℝ ellBar (gradient Ψ θ))
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : μ (interior Ω)ᶜ = 0) :
    primalScoreSteinDir H₀ Ψ ΨStar ell μ =
      dualScoreSteinDir H₀ ΨStar ellBar (μ.map (gradient Ψ)) := by
  have hmk_cont : Continuous (mirroredKerFeature H₀ ΨStar) := by
    have hgc : Continuous (gradient ΨStar) := continuous_iff_continuousAt.mpr fun x ↦
      ((hΨ.contDiffAt_psiStar x).gradient_right (m := 1) (by norm_num)).continuousAt
    rw [funext (mirroredKerFeature_def H₀ ΨStar)]
    exact hker.comp_continuous hgc hΨ.gradient_psiStar_mem_interior
  apply PiLp.ext; intro i
  rw [primalScoreSteinDir_apply, dualScoreSteinDir_apply]
  have hp : Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) := by fun_prop
  have hsm : StronglyMeasurable (fun x ↦ dualScoreSteinIntegrand H₀ ΨStar ellBar x i) :=
    ((hp.comp (TauCeti.measurable_gradient ellBar)).stronglyMeasurable).smul
      hmk_cont.stronglyMeasurable
  rw [integral_map (TauCeti.measurable_gradient Ψ).aemeasurable hsm.aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [ae_iff.mpr hμ] with θ hθ
  have hθ' : θ ∈ interior Ω := by simpa using hθ
  simp only [primalScoreSteinIntegrand_apply, dualScoreSteinIntegrand_apply,
    mirroredKerFeature_def, hΨ.gradient_psiStar_gradient_psi hθ',
    hΨ.hessianStar_apply_gradient_eq hell hθ' (hdiff θ hθ')]

/-- Bochner integrability of `dualScoreSteinIntegrand H₀ ΨStar ellBar` under any measure `μBar`
for which `‖∇ellBar‖` is integrable. -/
theorem integrable_dualScoreSteinIntegrand
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {Ψ ΨStar : EuclideanSpace ℝ (Fin d) → ℝ} {K B₁ B₂ : ℝ}
    (hΨ : IsMirrorMap Ω Ψ ΨStar K) (hk : IsKernelBounded H₀ Ω B₁ B₂)
    {μBar : Measure (EuclideanSpace ℝ (Fin d))}
    {ellBar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hell_int : Integrable (fun x ↦ ‖gradient ellBar x‖) μBar) :
    Integrable (dualScoreSteinIntegrand H₀ ΨStar ellBar) μBar := by
  rw [integrable_piLp_iff]; intro i
  have hp : Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) := by fun_prop
  have hsm : StronglyMeasurable (fun x ↦ dualScoreSteinIntegrand H₀ ΨStar ellBar x i) :=
    ((hp.comp (TauCeti.measurable_gradient ellBar)).stronglyMeasurable).smul
      (hk.contDiff_mirroredKerFeature hΨ).continuous.stronglyMeasurable
  refine (hell_int.const_mul B₁).mono' hsm.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [dualScoreSteinIntegrand_apply, norm_smul, Real.norm_eq_abs, mirroredKerFeature_def,
    mul_comm B₁]
  have h1 : |gradient ellBar x i| ≤ ‖gradient ellBar x‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (gradient ellBar x) i
  exact mul_le_mul h1 (hk.norm_kerFeature_le (hΨ.gradient_psiStar_mem_interior x))
    (norm_nonneg _) (norm_nonneg _)

/-- When `dualScoreSteinIntegrand H₀ ΨStar ellBar` is Bochner integrable, `dualScoreSteinDir`
equals its `PiLp 2`-valued Bochner integral. -/
theorem dualScoreSteinDir_eq_integral {ΨStar ellBar : EuclideanSpace ℝ (Fin d) → ℝ}
    {μBar : Measure (EuclideanSpace ℝ (Fin d))}
    (hint : Integrable (dualScoreSteinIntegrand H₀ ΨStar ellBar) μBar) :
    dualScoreSteinDir H₀ ΨStar ellBar μBar =
      ∫ x, dualScoreSteinIntegrand H₀ ΨStar ellBar x ∂μBar := by
  apply PiLp.ext; intro i; exact (eval_integral_piLp (integrable_piLp_iff.mp hint) i).symm

/-- Reproducing inner-product identity for `dualScoreSteinDir` against any `h ∈ H₀^d`. -/
theorem inner_dualScoreSteinDir_eq_integral
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {Ψ ΨStar : EuclideanSpace ℝ (Fin d) → ℝ} {K B₁ B₂ : ℝ}
    (hΨ : IsMirrorMap Ω Ψ ΨStar K) (hk : IsKernelBounded H₀ Ω B₁ B₂)
    {μBar : Measure (EuclideanSpace ℝ (Fin d))}
    {ellBar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hell_int : Integrable (fun x ↦ ‖gradient ellBar x‖) μBar)
    (h : PiLp 2 (fun _ : Fin d ↦ H₀)) :
    ⟪dualScoreSteinDir H₀ ΨStar ellBar μBar, h⟫_ℝ =
      ∫ x, ⟪gradient ellBar x, evalMirrored ΨStar h x⟫_ℝ ∂μBar := by
  have hint := integrable_dualScoreSteinIntegrand (H₀ := H₀) hΨ hk hell_int
  have hclm := (innerSL ℝ h).integral_comp_comm hint
  simp only [innerSL_apply_apply] at hclm
  rw [dualScoreSteinDir_eq_integral hint, real_inner_comm, ← hclm]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
  rw [real_inner_comm, PiLp.inner_apply, PiLp.inner_apply (𝕜 := ℝ)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dualScoreSteinIntegrand_apply, real_inner_smul_left, evalMirrored_apply,
    real_inner_comm (h i) (mirroredKerFeature H₀ ΨStar x), mul_comm]; rfl

private theorem inner_dualScoreSteinIntegrand_eq (ΨStar ellBar : EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪dualScoreSteinIntegrand H₀ ΨStar ellBar x, dualScoreSteinIntegrand H₀ ΨStar ellBar y⟫_ℝ =
      mirroredKernel H₀ ΨStar x y * ⟪gradient ellBar x, gradient ellBar y⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply (𝕜 := ℝ), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dualScoreSteinIntegrand_apply, dualScoreSteinIntegrand_apply, real_inner_smul_left,
    real_inner_smul_right, ← mirroredKernel_eq_inner (H₀ := H₀), mirroredKernel_def,
    scalarKernel_symm, ← mirroredKernel_def]
  simp only [RCLike.inner_apply, conj_trivial]; ring

/-- Dual Stein Fisher information equals the squared RKHS norm `‖dualScoreSteinDir‖²`. -/
theorem dualScoreSteinInfo_eq_norm_sq
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {Ψ ΨStar : EuclideanSpace ℝ (Fin d) → ℝ} {K B₁ B₂ : ℝ}
    (hΨ : IsMirrorMap Ω Ψ ΨStar K) (hk : IsKernelBounded H₀ Ω B₁ B₂)
    {μBar : Measure (EuclideanSpace ℝ (Fin d))}
    {ellBar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hell_int : Integrable (fun x ↦ ‖gradient ellBar x‖) μBar) :
    dualScoreSteinInfo H₀ ΨStar ellBar μBar =
      ‖dualScoreSteinDir H₀ ΨStar ellBar μBar‖ ^ 2 := by
  have hint := integrable_dualScoreSteinIntegrand (H₀ := H₀) hΨ hk hell_int
  set g := dualScoreSteinDir H₀ ΨStar ellBar μBar
  have hg_eq : g = ∫ y, dualScoreSteinIntegrand H₀ ΨStar ellBar y ∂μBar :=
    dualScoreSteinDir_eq_integral hint
  have houter := (innerSL ℝ g).integral_comp_comm hint
  simp only [innerSL_apply_apply] at houter
  rw [← real_inner_self_eq_norm_sq, show ⟪g, g⟫_ℝ =
    ⟪g, ∫ x, dualScoreSteinIntegrand H₀ ΨStar ellBar x ∂μBar⟫_ℝ from congrArg (⟪g, ·⟫_ℝ) hg_eq,
    ← houter, dualScoreSteinInfo_def]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
  set ux := dualScoreSteinIntegrand H₀ ΨStar ellBar x
  have hinner := (innerSL ℝ ux).integral_comp_comm hint
  simp only [innerSL_apply_apply] at hinner
  rw [real_inner_comm ux g, show ⟪ux, g⟫_ℝ =
    ⟪ux, ∫ y, dualScoreSteinIntegrand H₀ ΨStar ellBar y ∂μBar⟫_ℝ from congrArg (⟪ux, ·⟫_ℝ) hg_eq,
    ← hinner]
  exact integral_congr_ae (ae_of_all _ fun y ↦
    (inner_dualScoreSteinIntegrand_eq (H₀ := H₀) ΨStar ellBar x y).symm)

/-- Equivalence of primal and dual Mirrored Stein Fisher information. -/
theorem primalScoreSteinInfo_eq_dualScoreSteinInfo
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {Ψ ΨStar : EuclideanSpace ℝ (Fin d) → ℝ} {K B₁ B₂ : ℝ}
    (hΨ : IsMirrorMap Ω Ψ ΨStar K) (hk : IsKernelBounded H₀ Ω B₁ B₂)
    {ell ellBar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hell : Set.EqOn ell (ellBar ∘ gradient Ψ) (interior Ω))
    (hdiff : ∀ θ ∈ interior Ω, DifferentiableAt ℝ ellBar (gradient Ψ θ))
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : μ (interior Ω)ᶜ = 0)
    (hell_int : Integrable (fun x ↦ ‖gradient ellBar x‖) (μ.map (gradient Ψ))) :
    primalScoreSteinInfo H₀ Ψ ΨStar ell μ =
      dualScoreSteinInfo H₀ ΨStar ellBar (μ.map (gradient Ψ)) := by
  let μBar := μ.map (gradient Ψ)
  have hint := integrable_dualScoreSteinIntegrand (H₀ := H₀) hΨ hk hell_int
  let g := dualScoreSteinDir H₀ ΨStar ellBar μBar
  have hg_eq : g = ∫ y, dualScoreSteinIntegrand H₀ ΨStar ellBar y ∂μBar :=
    dualScoreSteinDir_eq_integral hint
  let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun x y ↦
    mirroredKernel H₀ ΨStar x y * ⟪gradient ellBar x, gradient ellBar y⟫_ℝ
  let G : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∫ y, F x y ∂μBar
  have hG_eq : ∀ x, G x = ⟪dualScoreSteinIntegrand H₀ ΨStar ellBar x, g⟫_ℝ := fun x ↦ by
    set ux := dualScoreSteinIntegrand H₀ ΨStar ellBar x
    have hinner := (innerSL ℝ ux).integral_comp_comm hint
    simp only [innerSL_apply_apply] at hinner
    rw [show ⟪ux, g⟫_ℝ = ⟪ux, ∫ y, dualScoreSteinIntegrand H₀ ΨStar ellBar y ∂μBar⟫_ℝ from
      congrArg (⟪ux, ·⟫_ℝ) hg_eq, ← hinner]
    exact integral_congr_ae (ae_of_all _ fun y ↦
      (inner_dualScoreSteinIntegrand_eq (H₀ := H₀) ΨStar ellBar x y).symm)
  have hG_meas : Measurable G := by
    have hfun : G = fun x ↦ ∑ i : Fin d,
        innerSL ℝ (g i) (dualScoreSteinIntegrand H₀ ΨStar ellBar x i) := by
      ext x; rw [hG_eq x, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ ↦ real_inner_comm _ _
    rw [hfun]; refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    have hp : Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) := by fun_prop
    have hcoord : StronglyMeasurable (fun x ↦ dualScoreSteinIntegrand H₀ ΨStar ellBar x i) :=
      ((hp.comp (TauCeti.measurable_gradient ellBar)).stronglyMeasurable).smul
        (hk.contDiff_mirroredKerFeature hΨ).continuous.stronglyMeasurable
    exact ((innerSL ℝ (g i)).continuous.comp_stronglyMeasurable hcoord).measurable
  have hF_meas : ∀ x, Measurable (fun y ↦ F x y) := fun x ↦ by
    have hmk : Continuous (fun y ↦ mirroredKernel H₀ ΨStar x y) := by
      have hfun : (fun y ↦ mirroredKernel H₀ ΨStar x y) =
          fun y ↦ innerSL ℝ (mirroredKerFeature H₀ ΨStar x) (mirroredKerFeature H₀ ΨStar y) := by
        ext y; simp [mirroredKernel_eq_inner]
      rw [hfun]; exact (innerSL ℝ _).continuous.comp (hk.contDiff_mirroredKerFeature hΨ).continuous
    exact hmk.measurable.mul ((innerSL ℝ (gradient ellBar x)).continuous.measurable.comp
      (TauCeti.measurable_gradient ellBar))
  rw [dualScoreSteinInfo_def, show (∫ x, ∫ y, mirroredKernel H₀ ΨStar x y *
    ⟪gradient ellBar x, gradient ellBar y⟫_ℝ ∂μBar ∂μBar) = ∫ x, G x ∂μBar from rfl,
    integral_map (TauCeti.measurable_gradient Ψ).aemeasurable hG_meas.aestronglyMeasurable,
    primalScoreSteinInfo_def]
  refine integral_congr_ae ?_
  filter_upwards [ae_iff.mpr hμ] with θ hθ
  have hθ' : θ ∈ interior Ω := by simpa using hθ
  change _ = G (gradient Ψ θ)
  rw [show G (gradient Ψ θ) = ∫ y, F (gradient Ψ θ) y ∂(μ.map (gradient Ψ)) from rfl,
    integral_map (TauCeti.measurable_gradient Ψ).aemeasurable
      (hF_meas (gradient Ψ θ)).aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [ae_iff.mpr hμ] with θ₂ hθ₂
  have hθ₂' : θ₂ ∈ interior Ω := by simpa using hθ₂
  simp only [F, mirroredKernel_def, hΨ.gradient_psiStar_gradient_psi hθ',
    hΨ.gradient_psiStar_gradient_psi hθ₂',
    hΨ.hessianStar_apply_gradient_eq hell hθ' (hdiff θ hθ'),
    hΨ.hessianStar_apply_gradient_eq hell hθ₂' (hdiff θ₂ hθ₂')]

/-- For `μ = μBar.map (∇Ψ*)`, `primalScoreSteinInfo` equals both `dualScoreSteinInfo` and
`‖dualScoreSteinDir‖²`. -/
theorem primalScoreSteinInfo_map_gradient_psiStar_eq_norm_sq
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {Ψ ΨStar : EuclideanSpace ℝ (Fin d) → ℝ} {K B₁ B₂ : ℝ}
    (hΨ : IsMirrorMap Ω Ψ ΨStar K) (hk : IsKernelBounded H₀ Ω B₁ B₂)
    {ell ellBar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hell : Set.EqOn ell (ellBar ∘ gradient Ψ) (interior Ω)) (hdiff : Differentiable ℝ ellBar)
    {μBar : Measure (EuclideanSpace ℝ (Fin d))}
    (hell_int : Integrable (fun x ↦ ‖gradient ellBar x‖) μBar) :
    primalScoreSteinInfo H₀ Ψ ΨStar ell (μBar.map (gradient ΨStar)) =
      dualScoreSteinInfo H₀ ΨStar ellBar μBar ∧
    dualScoreSteinInfo H₀ ΨStar ellBar μBar =
      ‖dualScoreSteinDir H₀ ΨStar ellBar μBar‖ ^ 2 := by
  have hmap := hΨ.map_gradient_psi_map_gradient_psiStar μBar
  refine ⟨?_, dualScoreSteinInfo_eq_norm_sq hΨ hk hell_int⟩
  rw [primalScoreSteinInfo_eq_dualScoreSteinInfo hΨ hk hell (fun θ _ ↦ hdiff (gradient Ψ θ))
    (hΨ.map_gradient_psiStar_compl_interior_eq_zero μBar) (hmap.symm ▸ hell_int), hmap]

end ScoreEquiv

end LemmaOne

/-! ## Section 3: Open-Convex-Slice Integration by Parts and Score-to-Score-Free Bridge -/

section ScoreBridge

variable {d : ℕ}

private theorem continuousWithinAt_indicator_of_tendsto_zero {s t : Set ℝ} {f : ℝ → ℝ} {c r : ℝ}
    (hc_not : c ∉ s) (hr : 0 < r) (hlim : Tendsto f (𝓝[s] c) (𝓝 0))
    (hsub : ∀ x ∈ t, x ≠ c → dist x c < r → x ∈ s) :
    ContinuousWithinAt (s.indicator f) t c := by
  rw [ContinuousWithinAt, Set.indicator_of_notMem hc_not, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδ_lim⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim ε hε
  refine ⟨min δ r, lt_min hδ hr, fun x hxt hdist ↦ ?_⟩
  by_cases hxc : x = c
  · subst hxc; rw [Set.indicator_of_notMem hc_not, dist_self]; exact hε
  · have hxs := hsub x hxt hxc (lt_of_lt_of_le hdist (min_le_right _ _))
    rw [Set.indicator_of_mem hxs]
    exact hδ_lim hxs (lt_of_lt_of_le hdist (min_le_left _ _))

private theorem setIntegral_open_ordConnected_deriv_eq_zero
    {I : Set ℝ} (hI_open : IsOpen I) (hI_ord : I.OrdConnected) {f f' : ℝ → ℝ}
    (hderiv : ∀ t ∈ I, HasDerivAt f (f' t) t) (hf_int : IntegrableOn f I volume)
    (hf'_int : IntegrableOn f' I volume)
    (hbdry : ∀ c ∈ frontier I, Tendsto f (𝓝[I] c) (𝓝 0)) :
    ∫ t in I, f' t = 0 := by
  rcases I.eq_empty_or_nonempty with rfl | hne
  · simp
  have hlow_aux : BddBelow I → sInf I ∉ I ∧ sInf I ∈ frontier I := fun hb ↦ by
    have hnot : sInf I ∉ I := fun hmem ↦ by
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hI_open (sInf I) hmem
      have hm : sInf I - ε / 2 ∈ I := hball <| by
        rw [Metric.mem_ball, Real.dist_eq, show sInf I - ε / 2 - sInf I = -(ε / 2) by ring,
          abs_neg, abs_of_pos (by positivity)]; linarith
      linarith [csInf_le hb hm]
    exact ⟨hnot, csInf_mem_closure hne hb, by rwa [hI_open.interior_eq]⟩
  have hup_aux : BddAbove I → sSup I ∉ I ∧ sSup I ∈ frontier I := fun hb ↦ by
    have hnot : sSup I ∉ I := fun hmem ↦ by
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hI_open (sSup I) hmem
      have hm : sSup I + ε / 2 ∈ I := hball <| by
        rw [Metric.mem_ball, Real.dist_eq, show sSup I + ε / 2 - sSup I = ε / 2 by ring,
          abs_of_pos (by positivity)]; linarith
      linarith [le_csSup hb hm]
    exact ⟨hnot, csSup_mem_closure hne hb, by rwa [hI_open.interior_eq]⟩
  have hind_deriv : ∀ {J : Set ℝ}, IsOpen J → I = J →
      ∀ t ∈ J, HasDerivAt (J.indicator f) (f' t) t := fun hJ hIJ t ht ↦
    (hderiv t (hIJ ▸ ht)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hJ.mem_nhds ht) fun s hs ↦ Set.indicator_of_mem hs f)
  by_cases hb_low : BddBelow I
  · obtain ⟨ha_not, ha_fr⟩ := hlow_aux hb_low
    set a := sInf I
    by_cases hb_up : BddAbove I
    · obtain ⟨hb_not, hb_fr⟩ := hup_aux hb_up
      set b := sSup I
      have ⟨t₀, ht₀⟩ := hne
      have hab : a < b := lt_of_lt_of_le
        (lt_of_le_of_ne (csInf_le hb_low ht₀) fun h ↦ ha_not (h ▸ ht₀)) (le_csSup hb_up ht₀)
      have hI_eq : I = Set.Ioo a b := by
        ext t; refine ⟨fun ht ↦ ⟨lt_of_le_of_ne (csInf_le hb_low ht) fun h ↦ ha_not (h ▸ ht),
          lt_of_le_of_ne (le_csSup hb_up ht) fun h ↦ hb_not (h ▸ ht)⟩, fun ht ↦ ?_⟩
        obtain ⟨x₁, hx₁, hx₁t⟩ := exists_lt_of_csInf_lt hne ht.1
        obtain ⟨x₂, hx₂, htx₂⟩ := (lt_csSup_iff hb_up hne).mp ht.2
        exact hI_ord.out hx₁ hx₂ ⟨hx₁t.le, htx₂.le⟩
      have hg_deriv := hind_deriv isOpen_Ioo hI_eq
      have hg_cont : ContinuousOn ((Set.Ioo a b).indicator f) (Set.Icc a b) := fun t ht ↦ by
        rcases eq_or_lt_of_le ht.1 with rfl | hta
        · exact continuousWithinAt_indicator_of_tendsto_zero (by simp) (sub_pos.mpr hab)
            (hI_eq ▸ hbdry a ha_fr) fun s hs hne' hd ↦ by
              have hsa : a < s := lt_of_le_of_ne hs.1 (Ne.symm hne')
              rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hsa)] at hd; exact ⟨hsa, by linarith⟩
        · rcases eq_or_lt_of_le ht.2 with rfl | htb
          · exact continuousWithinAt_indicator_of_tendsto_zero (by simp) (sub_pos.mpr hab)
              (hI_eq ▸ hbdry b hb_fr) fun s hs hne' hd ↦ by
                have hsb : s < b := lt_of_le_of_ne hs.2 hne'
                rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hsb)] at hd; exact ⟨by linarith, hsb⟩
          · exact (hg_deriv t ⟨hta, htb⟩).continuousAt.continuousWithinAt
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hg_cont hg_deriv
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr (hI_eq ▸ hf'_int))
      rw [hI_eq, setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hab.le,
        hftc, Set.indicator_of_notMem (by simp), Set.indicator_of_notMem (by simp), sub_zero]
    · have hI_eq : I = Set.Ioi a := by
        ext t; refine ⟨fun ht ↦ lt_of_le_of_ne (csInf_le hb_low ht) fun h ↦ ha_not (h ▸ ht),
          fun ht ↦ ?_⟩
        obtain ⟨x₁, hx₁, hx₁t⟩ := exists_lt_of_csInf_lt hne ht
        obtain ⟨x₂, hx₂, htx₂⟩ := not_bddAbove_iff.mp hb_up t
        exact hI_ord.out hx₁ hx₂ ⟨hx₁t.le, htx₂.le⟩
      have hg_cont : ContinuousWithinAt ((Set.Ioi a).indicator f) (Set.Ici a) a :=
        continuousWithinAt_indicator_of_tendsto_zero (by simp) zero_lt_one (hI_eq ▸ hbdry a ha_fr)
          fun s hs hne' _ ↦ lt_of_le_of_ne hs (Ne.symm hne')
      have htop_g : Tendsto ((Set.Ioi a).indicator f) atTop (𝓝 0) :=
        (tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (fun t ht ↦ hderiv t (hI_eq ▸ ht))
          (hI_eq ▸ hf'_int) (hI_eq ▸ hf_int)).congr'
          (Filter.eventually_of_mem (Filter.eventually_gt_atTop a) fun t ht ↦
            (Set.indicator_of_mem ht f).symm)
      rw [hI_eq, integral_Ioi_of_hasDerivAt_of_tendsto hg_cont (hind_deriv isOpen_Ioi hI_eq)
        (hI_eq ▸ hf'_int) htop_g, Set.indicator_of_notMem (by simp), sub_zero]
  · by_cases hb_up : BddAbove I
    · obtain ⟨hb_not, hb_fr⟩ := hup_aux hb_up
      set b := sSup I
      have hI_eq : I = Set.Iio b := by
        ext t; refine ⟨fun ht ↦ lt_of_le_of_ne (le_csSup hb_up ht) fun h ↦ hb_not (h ▸ ht),
          fun ht ↦ ?_⟩
        obtain ⟨x₁, hx₁, hx₁t⟩ := not_bddBelow_iff.mp hb_low t
        obtain ⟨x₂, hx₂, htx₂⟩ := (lt_csSup_iff hb_up hne).mp ht
        exact hI_ord.out hx₁ hx₂ ⟨hx₁t.le, htx₂.le⟩
      have hg_cont : ContinuousWithinAt ((Set.Iio b).indicator f) (Set.Iic b) b :=
        continuousWithinAt_indicator_of_tendsto_zero (by simp) zero_lt_one (hI_eq ▸ hbdry b hb_fr)
          fun s hs hne' _ ↦ lt_of_le_of_ne hs hne'
      have hsub : Set.Iic (b - 1) ⊆ Set.Iio b :=
        fun t ht ↦ Set.mem_Iio.mpr (by linarith [Set.mem_Iic.mp ht])
      have hbot_g : Tendsto ((Set.Iio b).indicator f) atBot (𝓝 0) :=
        (tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (fun t ht ↦ hderiv t (hI_eq ▸ hsub ht))
          ((hI_eq ▸ hf'_int).mono_set hsub) ((hI_eq ▸ hf_int).mono_set hsub)).congr'
          (Filter.eventually_of_mem (Filter.eventually_lt_atBot b) fun t ht ↦
            (Set.indicator_of_mem ht f).symm)
      rw [hI_eq, setIntegral_congr_set Iio_ae_eq_Iic,
        integral_Iic_of_hasDerivAt_of_tendsto hg_cont (hind_deriv isOpen_Iio hI_eq)
          ((integrableOn_congr_set_ae Iio_ae_eq_Iic).mp (hI_eq ▸ hf'_int)) hbot_g,
        Set.indicator_of_notMem (by simp), sub_self]
    · have hI_eq : I = Set.univ := by
        ext t; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
        obtain ⟨x₁, hx₁, hx₁t⟩ := not_bddBelow_iff.mp hb_low t
        obtain ⟨x₂, hx₂, htx₂⟩ := not_bddAbove_iff.mp hb_up t
        exact hI_ord.out hx₁ hx₂ ⟨hx₁t.le, htx₂.le⟩
      rw [hI_eq, Measure.restrict_univ]
      exact integral_eq_zero_of_hasDerivAt_of_integrable
        (fun t ↦ hderiv t (hI_eq.symm ▸ trivial))
        (integrableOn_univ.mp (hI_eq ▸ hf'_int)) (integrableOn_univ.mp (hI_eq ▸ hf_int))

private theorem setIntegral_interior_fderiv_eq_zero_of_convex
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : Convex ℝ Ω)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_cd : ContDiffOn ℝ 1 φ (interior Ω))
    (hφ_int : IntegrableOn φ (interior Ω) volume) (j : Fin d)
    (hdφ_int : IntegrableOn (fun θ ↦ fderiv ℝ φ θ (EuclideanSpace.basisFun (Fin d) ℝ j))
      (interior Ω) volume)
    (hbdry : ∀ b ∈ frontier (interior Ω), Tendsto φ (𝓝[interior Ω] b) (𝓝 0)) :
    ∫ θ in interior Ω, fderiv ℝ φ θ (EuclideanSpace.basisFun (Fin d) ℝ j) = 0 := by
  let U := interior Ω
  have hU_open : IsOpen U := isOpen_interior
  let e := EuclideanSpace.basisFun (Fin d) ℝ j
  have he : ‖e‖ = 1 := (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 j
  let Φ := TauCeti.orthogonalLineEquiv e he
  have hmp := TauCeti.measurePreserving_orthogonalLineEquiv e he
  let g : EuclideanSpace ℝ (Fin d) → ℝ := U.indicator (fun θ ↦ fderiv ℝ φ θ e)
  let g₀ : EuclideanSpace ℝ (Fin d) → ℝ := U.indicator φ
  have hg_comp : Integrable (fun z ↦ g (Φ z)) (volume.prod volume) :=
    (hmp.integrable_comp_emb Φ.toHomeomorph.measurableEmbedding).mpr
      ((integrable_indicator_iff hU_open.measurableSet).mpr hdφ_int)
  have hg₀_comp : Integrable (fun z ↦ g₀ (Φ z)) (volume.prod volume) :=
    (hmp.integrable_comp_emb Φ.toHomeomorph.measurableEmbedding).mpr
      ((integrable_indicator_iff hU_open.measurableSet).mpr hφ_int)
  rw [← integral_indicator hU_open.measurableSet,
    ← hmp.integral_comp Φ.toHomeomorph.measurableEmbedding g]
  change ∫ z, (fun z ↦ g (Φ z)) z ∂(volume.prod volume) = 0
  rw [integral_prod _ hg_comp]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hg_comp.prod_right_ae, hg₀_comp.prod_right_ae] with y hy_dφ hy_φ
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ (y : EuclideanSpace ℝ (Fin d)) + t • e
  have hγ_cont : Continuous γ := by fun_prop
  let I : Set ℝ := γ ⁻¹' U
  have hI_open : IsOpen I := hU_open.preimage hγ_cont
  have hI_ord : I.OrdConnected := by
    rw [← convex_iff_ordConnected]; intro t₁ ht₁ t₂ ht₂ a b ha hb hab
    have haff : a • γ t₁ + b • γ t₂ = γ (a * t₁ + b * t₂) := by
      simp only [γ, smul_add, smul_smul]
      calc a • (y : EuclideanSpace ℝ (Fin d)) + (a * t₁) • e +
            (b • (y : EuclideanSpace ℝ (Fin d)) + (b * t₂) • e)
          = (a + b) • (y : EuclideanSpace ℝ (Fin d)) + (a * t₁ + b * t₂) • e := by module
        _ = (y : EuclideanSpace ℝ (Fin d)) + (a * t₁ + b * t₂) • e := by rw [hab, one_smul]
    change γ (a * t₁ + b * t₂) ∈ U
    rw [← haff]; exact hΩ.interior ht₁ ht₂ ha hb hab
  have hΦ_eq : ∀ t, Φ (y, t) = γ t := fun t ↦ TauCeti.orthogonalLineEquiv_apply e he y t
  have h_ind_dφ : (fun t ↦ g (Φ (y, t))) = I.indicator (fun t ↦ fderiv ℝ φ (γ t) e) := by
    ext t; simp only [hΦ_eq, g, I]; rfl
  have h_ind_φ : (fun t ↦ g₀ (Φ (y, t))) = I.indicator (φ ∘ γ) := by
    ext t; simp only [hΦ_eq, g₀, I]; rfl
  have hderiv_slice : ∀ t ∈ I, HasDerivAt (φ ∘ γ) (fderiv ℝ φ (γ t) e) t := fun t ht ↦ by
    have hγ_at : HasDerivAt γ e t := by
      simpa [γ, one_smul] using
        ((hasDerivAt_id t).smul_const e).const_add (y : EuclideanSpace ℝ (Fin d))
    exact (((hφ_cd.contDiffAt (hU_open.mem_nhds ht)).differentiableAt
      one_ne_zero).hasFDerivAt).comp_hasDerivAt t hγ_at
  have hbdry_slice : ∀ c ∈ frontier I, Tendsto (φ ∘ γ) (𝓝[I] c) (𝓝 0) := fun c hc ↦ by
    have hc_not : c ∉ I := by rw [frontier, hI_open.interior_eq] at hc; exact hc.2
    have hγc_fr : γ c ∈ frontier U :=
      ⟨closure_mono (image_preimage_subset γ U)
        (image_closure_subset_closure_image hγ_cont (mem_image_of_mem γ hc.1)),
        by rwa [hU_open.interior_eq]⟩
    have hγ_lim : Tendsto γ (𝓝[I] c) (𝓝[U] (γ c)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hγ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin⟩
    exact (hbdry (γ c) hγc_fr).comp hγ_lim
  change ∫ t : ℝ, g (Φ (y, t)) = 0
  rw [h_ind_dφ, integral_indicator hI_open.measurableSet]
  exact setIntegral_open_ordConnected_deriv_eq_zero hI_open hI_ord hderiv_slice
    ((integrable_indicator_iff hI_open.measurableSet).mp (h_ind_φ ▸ hy_φ))
    ((integrable_indicator_iff hI_open.measurableSet).mp (h_ind_dφ ▸ hy_dφ)) hbdry_slice

/-- Integration by parts of a partial derivative over `ℝ^d`: if `F : ℝ^d → ℝ` is `C¹` and both `F`
and `∂_{x_i} F` are Lebesgue integrable on `ℝ^d`, then `∫ x, ∂_{x_i} F(x) dx = 0`. -/
theorem integral_fderiv_eq_zero {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF_cd : ContDiff ℝ 1 F)
    (hF_int : Integrable F volume) (i : Fin d)
    (hdF_int : Integrable (fun x ↦ fderiv ℝ F x (EuclideanSpace.basisFun (Fin d) ℝ i)) volume) :
    ∫ x, fderiv ℝ F x (EuclideanSpace.basisFun (Fin d) ℝ i) = 0 := by
  have h := setIntegral_interior_fderiv_eq_zero_of_convex (Ω := Set.univ) convex_univ
    hF_cd.contDiffOn (by rwa [interior_univ, integrableOn_univ]) i
    (by rwa [interior_univ, integrableOn_univ]) (by simp [interior_univ, frontier_univ])
  simpa [interior_univ] using h

private theorem gradient_apply_eq_fderiv_basis {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    gradient f x i = fderiv ℝ f x (EuclideanSpace.basisFun (Fin d) ℝ i) := by
  have h1 := EuclideanSpace.inner_basisFun_real (ι := Fin d) (gradient f x) i
  have h2 : ⟪gradient f x, EuclideanSpace.basisFun (Fin d) ℝ i⟫_ℝ =
      fderiv ℝ f x (EuclideanSpace.basisFun (Fin d) ℝ i) := by
    rw [← toDual_apply_apply (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d)), toDual_gradient]
  exact h1.symm.trans h2

private theorem dual_log_ratio_aux
    {qBar V ellBar : EuclideanSpace ℝ (Fin d) → ℝ} {c : ℝ}
    (hq_pos : ∀ x, 0 < qBar x) (hq_cd : ContDiff ℝ 1 qBar) (hq_int : Integrable qBar volume)
    (hdq_int : Integrable (fun x ↦ ‖gradient qBar x‖) volume) (hV_diff : Differentiable ℝ V)
    (hV_int : Integrable (fun x ↦ ‖gradient V x‖)
      (volume.withDensity (fun x ↦ ENNReal.ofReal (qBar x))))
    (hellBar : ∀ x, ellBar x = Real.log (qBar x) + V x + c) :
    IsFiniteMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (qBar x))) ∧
    (∀ x, gradient ellBar x = (qBar x)⁻¹ • gradient qBar x + gradient V x) ∧
    Integrable (fun x ↦ ‖gradient ellBar x‖)
      (volume.withDensity (fun x ↦ ENNReal.ofReal (qBar x))) := by
  set μBar := volume.withDensity (fun x ↦ ENNReal.ofReal (qBar x)) with hμBar_def
  have hfin : IsFiniteMeasure μBar := ⟨by
    rw [hμBar_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hq_int (ae_of_all _ fun x ↦ (hq_pos x).le)]
    exact ENNReal.ofReal_lt_top⟩
  have hgrad : ∀ x, gradient ellBar x = (qBar x)⁻¹ • gradient qBar x + gradient V x := fun x ↦ by
    have hlog := (Real.hasDerivAt_log (hq_pos x).ne').comp_hasFDerivAt x
      (hq_cd.differentiable one_ne_zero x).hasFDerivAt
    have htot : HasFDerivAt ellBar (((qBar x)⁻¹ • fderiv ℝ qBar x + fderiv ℝ V x) + 0) x := by
      rw [funext hellBar]
      exact (hlog.fun_add (hV_diff x).hasFDerivAt).fun_add (hasFDerivAt_const c x)
    apply PiLp.ext; intro i
    rw [gradient_apply_eq_fderiv_basis, htot.fderiv]; simp [gradient_apply_eq_fderiv_basis]
  have hdq_μBar : Integrable (fun x ↦ (qBar x)⁻¹ * ‖gradient qBar x‖) μBar := by
    rw [hμBar_def, integrable_withDensity_iff_integrable_smul'
      hq_cd.continuous.measurable.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine hdq_int.congr (ae_of_all _ fun x ↦ ?_); dsimp only
    rw [ENNReal.toReal_ofReal (hq_pos x).le, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ (hq_pos x).ne', one_mul]
  refine ⟨hfin, hgrad, (hdq_μBar.add hV_int).mono'
    (TauCeti.measurable_gradient ellBar).norm.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)⟩
  rw [Real.norm_of_nonneg (norm_nonneg _), hgrad x]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hq_pos x).le)]; exact le_rfl

private theorem integrable_and_integral_sum_univ {α ι F : Type*} [MeasurableSpace α] [Fintype ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure α} {f : ι → α → F}
    (hf : ∀ i, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i : ι, f i x) μ ∧
      (∫ x, (∑ i : ι, f i x) ∂μ) = ∑ i : ι, ∫ x, f i x ∂μ := by
  classical
  refine Finset.induction_on Finset.univ ⟨integrable_zero _ _ _, by simp⟩
    fun i s hi ⟨hint, heq⟩ ↦ ?_
  simp_rw [Finset.sum_insert hi]
  exact ⟨(hf i).add hint, by rw [integral_add (hf i) hint, heq]⟩

section BridgeTheorems

variable {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
  [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ]

/-- Score-to-score-free identity in dual coordinates: for any positive `C¹` dual density `qBar` on
`ℝ^d` with `qBar` and `‖∇qBar‖` Lebesgue integrable, differentiable potential `V` with `‖∇V‖`
integrable under `μBar = volume.withDensity (ofReal ∘ qBar)`, and
`ellBar x = log(qBar x) + V x + c`,
`dualScoreSteinDir H₀ ΨStar ellBar μBar = mirroredSteinDir H₀ ΨStar V μBar`. -/
theorem dualScoreSteinDir_eq_mirroredSteinDir
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {Ψ ΨStar : EuclideanSpace ℝ (Fin d) → ℝ} {K B₁ B₂ : ℝ}
    (hΨ : IsMirrorMap Ω Ψ ΨStar K) (hk : IsKernelBounded H₀ Ω B₁ B₂)
    {qBar V ellBar : EuclideanSpace ℝ (Fin d) → ℝ} {c : ℝ}
    (hq_pos : ∀ x, 0 < qBar x) (hq_cd : ContDiff ℝ 1 qBar) (hq_int : Integrable qBar volume)
    (hdq_int : Integrable (fun x ↦ ‖gradient qBar x‖) volume) (hV_diff : Differentiable ℝ V)
    (hV_int : Integrable (fun x ↦ ‖gradient V x‖)
      (volume.withDensity (fun x ↦ ENNReal.ofReal (qBar x))))
    (hellBar : ∀ x, ellBar x = Real.log (qBar x) + V x + c) :
    dualScoreSteinDir H₀ ΨStar ellBar (volume.withDensity (fun x ↦ ENNReal.ofReal (qBar x))) =
      mirroredSteinDir H₀ ΨStar V (volume.withDensity (fun x ↦ ENNReal.ofReal (qBar x))) := by
  obtain ⟨hfin, hgrad_ellBar, hell_int⟩ :=
    dual_log_ratio_aux hq_pos hq_cd hq_int hdq_int hV_diff hV_int hellBar
  set μBar := volume.withDensity (fun x ↦ ENNReal.ofReal (qBar x)) with hμBar_def
  refine ext_inner_right ℝ fun h ↦ ?_
  rw [inner_dualScoreSteinDir_eq_integral hΨ hk hell_int h,
    inner_mirroredSteinDir_eq_integral hΨ hk hV_int h]
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  have hterm1_int : ∀ i : Fin d,
      Integrable (fun x ↦ gradient qBar x i * evalMirrored ΨStar h x i) volume := fun i ↦ by
    have hp : Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) := by fun_prop
    have hm : AEStronglyMeasurable (fun x ↦ gradient qBar x i * evalMirrored ΨStar h x i) volume :=
      ((hp.comp (TauCeti.measurable_gradient qBar)).mul
        (hp.comp (hk.contDiff_evalMirrored hΨ h).continuous.measurable)).aestronglyMeasurable
    refine (hdq_int.mul_const (B₁ * ‖h‖)).mono' hm (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hg_le : |gradient qBar x i| ≤ ‖gradient qBar x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (gradient qBar x) i
    have hev_le : |evalMirrored ΨStar h x i| ≤ B₁ * ‖h‖ := by
      have h1 : |evalMirrored ΨStar h x i| ≤ ‖evalMirrored ΨStar h x‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (evalMirrored ΨStar h x) i
      exact h1.trans (hk.norm_evalMirrored_le hΨ h x)
    exact mul_le_mul hg_le hev_le (abs_nonneg _) (norm_nonneg _)
  have hterm2_int : ∀ i : Fin d,
      Integrable (fun x ↦ qBar x * jacobianMatrix (evalMirrored ΨStar h) x i i) volume := fun i ↦ by
    have hjac_cont : Continuous (fun x ↦ jacobianMatrix (evalMirrored ΨStar h) x i i) := by
      have hfun : (fun x ↦ jacobianMatrix (evalMirrored ΨStar h) x i i) = fun x ↦
          innerSL ℝ (h i) (fderiv ℝ (mirroredKerFeature H₀ ΨStar) x (e i)) :=
        funext fun x ↦ hk.jacobianMatrix_evalMirrored_apply hΨ h x i i
      rw [hfun]; exact (innerSL ℝ (h i)).continuous.comp
        (((hk.contDiff_mirroredKerFeature hΨ).continuous_fderiv one_ne_zero).clm_apply
          continuous_const)
    refine (hq_int.mul_const ((B₂ * d / K) * ‖h‖)).mono'
      (hq_cd.continuous.mul hjac_cont).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hq_pos x)]
    have hij_le : |jacobianMatrix (evalMirrored ΨStar h) x i i| ≤
        hilbertSchmidtNorm (jacobianMatrix (evalMirrored ΨStar h) x) := by
      have hsq : (jacobianMatrix (evalMirrored ΨStar h) x i i) ^ 2 ≤
          hilbertSchmidtNorm (jacobianMatrix (evalMirrored ΨStar h) x) ^ 2 := by
        rw [hilbertSchmidtNorm_sq_eq_sum]
        exact (Finset.single_le_sum (fun k _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans
          (Finset.single_le_sum (fun r _ ↦ Finset.sum_nonneg fun k _ ↦ sq_nonneg _)
            (Finset.mem_univ i))
      nlinarith [abs_nonneg (jacobianMatrix (evalMirrored ΨStar h) x i i),
        sq_abs (jacobianMatrix (evalMirrored ΨStar h) x i i),
        hilbertSchmidtNorm_nonneg (jacobianMatrix (evalMirrored ΨStar h) x)]
    exact mul_le_mul_of_nonneg_left
      (hij_le.trans (hk.hilbertSchmidtNorm_jacobianMatrix_evalMirrored_le hΨ h x)) (hq_pos x).le
  have hibp_coord : ∀ i : Fin d,
      ∫ x, gradient qBar x i * evalMirrored ΨStar h x i =
        -∫ x, qBar x * jacobianMatrix (evalMirrored ΨStar h) x i i := fun i ↦ by
    let Fi : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ qBar x * evalMirrored ΨStar h x i
    have hproj_cd : ContDiff ℝ 1 (fun x ↦ evalMirrored ΨStar h x i) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i).contDiff.comp (hk.contDiff_evalMirrored hΨ h)
    have hFi_cd : ContDiff ℝ 1 Fi := hq_cd.mul hproj_cd
    have hFi_int : Integrable Fi volume := by
      refine (hq_int.mul_const (B₁ * ‖h‖)).mono' hFi_cd.continuous.aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hq_pos x)]
      have h1 : |evalMirrored ΨStar h x i| ≤ ‖evalMirrored ΨStar h x‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (evalMirrored ΨStar h x) i
      exact mul_le_mul_of_nonneg_left (h1.trans (hk.norm_evalMirrored_le hΨ h x)) (hq_pos x).le
    have hdFi_eq : ∀ x, fderiv ℝ Fi x (e i) =
        gradient qBar x i * evalMirrored ΨStar h x i +
          qBar x * jacobianMatrix (evalMirrored ΨStar h) x i i := fun x ↦ by
      have hq_at := (hq_cd.differentiable one_ne_zero x).hasFDerivAt
      have hev_at := ((hk.contDiff_evalMirrored hΨ h).differentiable one_ne_zero x).hasFDerivAt
      have hcoord_at : HasFDerivAt (fun y ↦ evalMirrored ΨStar h y i)
          ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i).comp
            (fderiv ℝ (evalMirrored ΨStar h) x)) x :=
        (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (evalMirrored ΨStar h x) i).comp x hev_at
      have hmul : HasFDerivAt Fi
          (qBar x • ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i).comp
            (fderiv ℝ (evalMirrored ΨStar h) x)) +
            evalMirrored ΨStar h x i • fderiv ℝ qBar x) x := hq_at.fun_mul hcoord_at
      rw [hmul.fderiv]
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        PiLp.proj_apply, smul_eq_mul, jacobianMatrix_apply, gradient_apply_eq_fderiv_basis]
      ring
    have hdFi_int : Integrable (fun x ↦ fderiv ℝ Fi x (e i)) volume := by
      rw [funext hdFi_eq]; exact (hterm1_int i).add (hterm2_int i)
    have hzero := integral_fderiv_eq_zero hFi_cd hFi_int i hdFi_int
    rw [funext hdFi_eq, integral_add (hterm1_int i) (hterm2_int i)] at hzero; linarith
  have hqm : Measurable (fun x ↦ ENNReal.ofReal (qBar x)) :=
    hq_cd.continuous.measurable.ennreal_ofReal
  rw [hμBar_def, integral_withDensity_eq_integral_toReal_smul hqm
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul hqm (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have h_lhs : (fun x ↦ (ENNReal.ofReal (qBar x)).toReal •
      ⟪gradient ellBar x, evalMirrored ΨStar h x⟫_ℝ) =
      fun x ↦ (∑ i : Fin d, gradient qBar x i * evalMirrored ΨStar h x i) +
        qBar x * ⟪gradient V x, evalMirrored ΨStar h x⟫_ℝ := by
    ext x; rw [ENNReal.toReal_ofReal (hq_pos x).le, smul_eq_mul, hgrad_ellBar x, inner_add_left,
      real_inner_smul_left, PiLp.inner_apply (𝕜 := ℝ)]
    have hq_ne : qBar x ≠ 0 := (hq_pos x).ne'
    have hsum_eq : ∑ i : Fin d, evalMirrored ΨStar h x i * gradient qBar x i =
        ∑ i : Fin d, gradient qBar x i * evalMirrored ΨStar h x i :=
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    simp only [RCLike.inner_apply, conj_trivial] at hsum_eq ⊢; rw [hsum_eq]; field_simp [hq_ne]
  have h_rhs : (fun x ↦ (ENNReal.ofReal (qBar x)).toReal •
      (⟪gradient V x, evalMirrored ΨStar h x⟫_ℝ -
        (jacobianMatrix (evalMirrored ΨStar h) x).trace)) =
      fun x ↦ qBar x * ⟪gradient V x, evalMirrored ΨStar h x⟫_ℝ -
        ∑ i : Fin d, qBar x * jacobianMatrix (evalMirrored ΨStar h) x i i := by
    ext x; rw [ENNReal.toReal_ofReal (hq_pos x).le, smul_eq_mul, mul_sub, Matrix.trace,
      Finset.mul_sum]
    simp only [Matrix.diag_apply]
  have hV_vol_int : Integrable (fun x ↦ qBar x * ⟪gradient V x, evalMirrored ΨStar h x⟫_ℝ)
      volume := by
    have hμ : Integrable (fun x ↦ ⟪gradient V x, evalMirrored ΨStar h x⟫_ℝ) μBar := by
      have hm : AEStronglyMeasurable (fun x ↦ ⟪gradient V x, evalMirrored ΨStar h x⟫_ℝ) μBar := by
        have hfun : (fun x ↦ ⟪gradient V x, evalMirrored ΨStar h x⟫_ℝ) =
            fun x ↦ ∑ i : Fin d, gradient V x i * evalMirrored ΨStar h x i := by
          ext x; rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
        rw [hfun]; refine (Finset.measurable_sum Finset.univ fun i _ ↦ ?_).aestronglyMeasurable
        have hp : Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) := by fun_prop
        exact (hp.comp (TauCeti.measurable_gradient V)).mul
          (hp.comp (hk.contDiff_evalMirrored hΨ h).continuous.measurable)
      refine (hV_int.mul_const (B₁ * ‖h‖)).mono' hm (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs]; exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hk.norm_evalMirrored_le hΨ h x) (norm_nonneg _))
    rw [hμBar_def, integrable_withDensity_iff_integrable_smul' hqm
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hμ
    exact hμ.congr (ae_of_all _ fun x ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal (hq_pos x).le, smul_eq_mul])
  obtain ⟨hsum1_int, hsum1_eq⟩ := integrable_and_integral_sum_univ hterm1_int
  obtain ⟨hsum2_int, hsum2_eq⟩ := integrable_and_integral_sum_univ hterm2_int
  rw [h_lhs, h_rhs, integral_add hsum1_int hV_vol_int, integral_sub hV_vol_int hsum2_int,
    hsum1_eq, hsum2_eq]
  simp_rw [hibp_coord, Finset.sum_neg_distrib]; ring

/-- Score-to-score-free bridge for Mirrored Stein Fisher information: for `μ = μBar.map (∇Ψ*)`
with `μBar = volume.withDensity (ofReal ∘ qBar)` and primal `ell` agreeing on `interior Ω` with
`x ↦ log(qBar x) + V x + c` composed with `∇Ψ`, `primalScoreSteinInfo` equals
`mirroredSteinInfo`. -/
theorem primalScoreSteinInfo_eq_mirroredSteinInfo
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {Ψ ΨStar : EuclideanSpace ℝ (Fin d) → ℝ} {K B₁ B₂ : ℝ}
    (hΨ : IsMirrorMap Ω Ψ ΨStar K) (hk : IsKernelBounded H₀ Ω B₁ B₂)
    {qBar V ell : EuclideanSpace ℝ (Fin d) → ℝ} {c : ℝ}
    (hq_pos : ∀ x, 0 < qBar x) (hq_cd : ContDiff ℝ 1 qBar) (hq_int : Integrable qBar volume)
    (hdq_int : Integrable (fun x ↦ ‖gradient qBar x‖) volume) (hV_diff : Differentiable ℝ V)
    (hV_int : Integrable (fun x ↦ ‖gradient V x‖)
      (volume.withDensity (fun x ↦ ENNReal.ofReal (qBar x))))
    (hell : ∀ θ ∈ interior Ω, ell θ = Real.log (qBar (gradient Ψ θ)) + V (gradient Ψ θ) + c) :
    primalScoreSteinInfo H₀ Ψ ΨStar ell
        ((volume.withDensity (fun x ↦ ENNReal.ofReal (qBar x))).map (gradient ΨStar)) =
      mirroredSteinInfo H₀ Ψ ΨStar V
        ((volume.withDensity (fun x ↦ ENNReal.ofReal (qBar x))).map (gradient ΨStar)) := by
  let ellBar : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Real.log (qBar x) + V x + c
  obtain ⟨hfin, _, hell_int⟩ :=
    dual_log_ratio_aux hq_pos hq_cd hq_int hdq_int hV_diff hV_int (ellBar := ellBar) (fun _ ↦ rfl)
  have hellBar_diff : Differentiable ℝ ellBar := fun x ↦
    (((hq_cd.differentiable one_ne_zero x).log (hq_pos x).ne').add (hV_diff x)).add
      (differentiableAt_const c)
  obtain ⟨h1, h2⟩ := primalScoreSteinInfo_map_gradient_psiStar_eq_norm_sq (H₀ := H₀) hΨ hk
    (ellBar := ellBar) hell hellBar_diff hell_int
  rw [h1, h2, dualScoreSteinDir_eq_mirroredSteinDir hΨ hk hq_pos hq_cd hq_int hdq_int hV_diff
    hV_int (fun _ ↦ rfl), mirroredSteinInfo_def, hΨ.map_gradient_psi_map_gradient_psiStar]

end BridgeTheorems

end ScoreBridge

/-! ## Section 4: Primal Integration by Parts and Simplex Boundary Analysis -/

section LemmaTwoAndSimplex

variable {d : ℕ}

section PrimalDivDef

variable (H₀ : Type*) [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
  [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ]

/-- Primal matrix divergence `∇_θ · (k(θ, ·) ∇²Ψ(θ)⁻¹)` in `H₀^d`, whose `i`-th coordinate is
`∑ j, ∂_{θ_j} ((∇²Ψ*(∇Ψ(θ)))_{ij} • k(θ, ·))`. -/
def primalKernelInvHessianDiv (Ψ ΨStar : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : PiLp 2 (fun _ : Fin d ↦ H₀) :=
  WithLp.toLp 2 (fun i ↦ ∑ j : Fin d,
    fderiv ℝ (fun y ↦ jacobianMatrix (gradient ΨStar) (gradient Ψ y) i j • kerFeature H₀ y) θ
      (EuclideanSpace.basisFun (Fin d) ℝ j))

end PrimalDivDef

section LemmaTwoProof

variable {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
  [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ]

theorem primalKernelInvHessianDiv_def (Ψ ΨStar : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    primalKernelInvHessianDiv H₀ Ψ ΨStar θ = WithLp.toLp 2 (fun i ↦ ∑ j : Fin d,
      fderiv ℝ (fun y ↦ jacobianMatrix (gradient ΨStar) (gradient Ψ y) i j • kerFeature H₀ y) θ
        (EuclideanSpace.basisFun (Fin d) ℝ j)) := by rfl

@[simp, grind =]
theorem primalKernelInvHessianDiv_apply (Ψ ΨStar : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    primalKernelInvHessianDiv H₀ Ψ ΨStar θ i = ∑ j : Fin d,
      fderiv ℝ (fun y ↦ jacobianMatrix (gradient ΨStar) (gradient Ψ y) i j • kerFeature H₀ y) θ
        (EuclideanSpace.basisFun (Fin d) ℝ j) := by rfl

private theorem contDiffAt_det_matrix {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : E → Matrix (Fin d) (Fin d) ℝ} {x : E}
    (hM : ∀ i j : Fin d, ContDiffAt ℝ 1 (fun y ↦ M y i j) x) :
    ContDiffAt ℝ 1 (fun y ↦ (M y).det) x := by
  have hfun : (fun y ↦ (M y).det) = fun y ↦
      ∑ σ : Equiv.Perm (Fin d), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin d, M y (σ i) i := by
    ext y; simp [Matrix.det_apply']
  rw [hfun]; refine ContDiffAt.sum fun σ _ ↦ contDiffAt_const.mul ?_
  refine Finset.induction_on Finset.univ contDiffAt_const fun i s hi ih ↦ ?_
  simp only [Finset.prod_insert hi]; exact (hM (σ i) i).mul ih

private theorem contDiffOn_jacobianMatrix_hessianStar
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {Ψ ΨStar : EuclideanSpace ℝ (Fin d) → ℝ} {K : ℝ}
    (hΨ : IsMirrorMap Ω Ψ ΨStar K) (hΨ3 : ContDiffOn ℝ 3 Ψ (interior Ω)) (i j : Fin d) :
    ContDiffOn ℝ 1 (fun y ↦ jacobianMatrix (gradient ΨStar) (gradient Ψ y) i j) (interior Ω) := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  let M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ := jacobianMatrix (gradient Ψ)
  have hinv_eq : ∀ y ∈ interior Ω,
      jacobianMatrix (gradient ΨStar) (gradient Ψ y) = (M y)⁻¹ := fun y hy ↦ by
    let S := jacobianMatrix (gradient ΨStar) (gradient Ψ y)
    have hclm : Matrix.toEuclideanCLM (𝕜 := ℝ) (S * M y) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) (1 : Matrix (Fin d) (Fin d) ℝ) := by
      rw [map_mul, toEuclideanCLM_jacobianMatrix, toEuclideanCLM_jacobianMatrix, map_one]
      exact hΨ.hessianStar_comp_hessian hy
    exact (Matrix.inv_eq_left_inv ((Matrix.toEuclideanCLM (𝕜 := ℝ)).injective hclm)).symm
  intro θ hθ
  have hfderiv1 : ContDiffAt ℝ 1 (fderiv ℝ (gradient Ψ)) θ :=
    ((hΨ3.contDiffAt (isOpen_interior.mem_nhds hθ)).gradient_right (m := 2)
      (by norm_num)).fderiv_right (m := 1) le_rfl
  have hM_cd : ∀ r s : Fin d, ContDiffAt ℝ 1 (fun y ↦ M y r s) θ := fun r s ↦ by
    have hfun : (fun y ↦ M y r s) = fun y ↦
        PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) r (fderiv ℝ (gradient Ψ) y (e s)) :=
      funext fun y ↦ jacobianMatrix_apply (gradient Ψ) y r s
    rw [hfun]; exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) r).contDiff.contDiffAt.comp θ
      (hfderiv1.clm_apply contDiffAt_const)
  have hdet_pos : 0 < (M θ).det := by
    have h := hΨ.det_hessian_pos hθ
    rwa [← toEuclideanCLM_jacobianMatrix (gradient Ψ) θ, Matrix.det_toEuclideanCLM] at h
  have hdet_cd : ContDiffAt ℝ 1 (fun y ↦ (M y).det) θ := contDiffAt_det_matrix hM_cd
  have hadj_cd : ContDiffAt ℝ 1 (fun y ↦ (M y).adjugate i j) θ := by
    have hfun : (fun y ↦ (M y).adjugate i j) =
        fun y ↦ ((M y).updateRow j (Pi.single i 1)).det :=
      funext fun y ↦ Matrix.adjugate_apply (M y) i j
    rw [hfun]; refine contDiffAt_det_matrix fun r s ↦ ?_
    by_cases hrj : r = j
    · subst hrj; simp only [Matrix.updateRow_self]; exact contDiffAt_const
    · simp only [Matrix.updateRow_ne hrj]; exact hM_cd r s
  have hinv_cd : ContDiffAt ℝ 1 (fun y ↦ (M y)⁻¹ i j) θ := by
    have hfun : (fun y ↦ (M y)⁻¹ i j) = fun y ↦ ((M y).det)⁻¹ * (M y).adjugate i j := by
      ext y; simp [Matrix.inv_def]
    rw [hfun]; exact (hdet_cd.inv hdet_pos.ne').mul hadj_cd
  exact (hinv_cd.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_interior.mem_nhds hθ)
    fun y hy ↦ by rw [hinv_eq y hy])).contDiffWithinAt

/-- Primal integration-by-parts representation of `primalScoreSteinDir` on `interior Ω`. -/
theorem primalScoreSteinDir_eq_neg_score_sub_div
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {Ψ ΨStar : EuclideanSpace ℝ (Fin d) → ℝ} {K B₁ B₂ : ℝ}
    (hΨ : IsMirrorMap Ω Ψ ΨStar K) (hΨ3 : ContDiffOn ℝ 3 Ψ (interior Ω))
    (hk : IsKernelBounded H₀ Ω B₁ B₂) {q p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq_pos : ∀ θ ∈ interior Ω, 0 < q θ) (hp_pos : ∀ θ ∈ interior Ω, 0 < p θ)
    (hq_cd : ContDiffOn ℝ 1 q (interior Ω)) (hp_cd : ContDiffOn ℝ 1 p (interior Ω))
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (hμ : μ = (volume.restrict (interior Ω)).withDensity (fun θ ↦ ENNReal.ofReal (q θ)))
    (hlogp_int : Integrable (primalScoreSteinIntegrand H₀ Ψ ΨStar (fun θ ↦ Real.log (p θ))) μ)
    (hdiv_int : Integrable (primalKernelInvHessianDiv H₀ Ψ ΨStar) μ)
    (hprod_int : ∀ i j : Fin d, IntegrableOn
      (fun θ ↦ fderiv ℝ (fun y ↦
        q y • (jacobianMatrix (gradient ΨStar) (gradient Ψ y) i j • kerFeature H₀ y)) θ
        (EuclideanSpace.basisFun (Fin d) ℝ j)) (interior Ω) volume)
    (hbdry : ∀ b ∈ frontier (interior Ω), ∀ i j : Fin d,
      Tendsto (fun θ ↦
        q θ • (jacobianMatrix (gradient ΨStar) (gradient Ψ θ) i j • kerFeature H₀ θ))
        (𝓝[interior Ω] b) (𝓝 0)) :
    primalScoreSteinDir H₀ Ψ ΨStar (fun θ ↦ Real.log (q θ / p θ)) μ =
      -primalScoreSteinDir H₀ Ψ ΨStar (fun θ ↦ Real.log (p θ)) μ -
        ∫ θ, primalKernelInvHessianDiv H₀ Ψ ΨStar θ ∂μ := by
  let U := interior Ω
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  let A : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → H₀ := fun i j y ↦
    jacobianMatrix (gradient ΨStar) (gradient Ψ y) i j • kerFeature H₀ y
  have hU_meas : MeasurableSet U := isOpen_interior.measurableSet
  have hq_am : AEMeasurable (fun θ ↦ ENNReal.ofReal (q θ)) (volume.restrict U) :=
    (hq_cd.continuousOn.aemeasurable hU_meas).ennreal_ofReal
  have hq_int : IntegrableOn q U volume := by
    refine ⟨hq_cd.continuousOn.aestronglyMeasurable hU_meas, ?_⟩
    have hlt : ∫⁻ θ in U, ENNReal.ofReal (q θ) < ⊤ := by
      have hlt' : μ Set.univ < ⊤ := measure_lt_top μ Set.univ
      rwa [hμ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hlt'
    refine (lintegral_congr_ae ?_).trans_lt hlt
    filter_upwards [ae_restrict_mem hU_meas] with θ hθ; rw [Real.eNorm_eq_ofReal (hq_pos θ hθ).le]
  have hA_cd : ∀ i j : Fin d, ContDiffOn ℝ 1 (A i j) U := fun i j ↦
    (contDiffOn_jacobianMatrix_hessianStar hΨ hΨ3 i j).smul hk.contDiffOn_kerFeature
  have hqA_int : ∀ i j : Fin d, IntegrableOn (fun θ ↦ q θ • A i j θ) U volume := fun i j ↦ by
    refine (hq_int.mul_const (K⁻¹ * B₁)).mono'
      ((hq_cd.smul (hA_cd i j)).continuousOn.aestronglyMeasurable hU_meas) ?_
    filter_upwards [ae_restrict_mem hU_meas] with θ hθ
    rw [norm_smul, Real.norm_of_nonneg (hq_pos θ hθ).le, norm_smul, Real.norm_eq_abs]
    have hij_le : |jacobianMatrix (gradient ΨStar) (gradient Ψ θ) i j| ≤ K⁻¹ := by
      have h1 : |fderiv ℝ (gradient ΨStar) (gradient Ψ θ) (e j) i| ≤
          ‖fderiv ℝ (gradient ΨStar) (gradient Ψ θ) (e j)‖ := by
        simpa [Real.norm_eq_abs] using
          PiLp.norm_apply_le (fderiv ℝ (gradient ΨStar) (gradient Ψ θ) (e j)) i
      have h2 := ContinuousLinearMap.le_opNorm (fderiv ℝ (gradient ΨStar) (gradient Ψ θ)) (e j)
      rw [e.orthonormal.1 j, mul_one] at h2; rw [jacobianMatrix_apply]
      exact (h1.trans h2).trans (hΨ.opNorm_hessianStar_le (gradient Ψ θ))
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hij_le (hk.norm_kerFeature_le hθ) (norm_nonneg _)
        (inv_nonneg.mpr hΨ.pos_K.le)) (hq_pos θ hθ).le
  have hibp_vec : ∀ i j : Fin d, ∫ θ in U, fderiv ℝ (fun y ↦ q y • A i j y) θ (e j) = 0 :=
    fun i j ↦ ext_inner_left ℝ fun w ↦ by
      rw [inner_zero_right]
      have hclm := (innerSL ℝ w).integral_comp_comm (hprod_int i j)
      simp only [innerSL_apply_apply] at hclm; rw [← hclm]
      let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ innerSL ℝ w (q y • A i j y)
      have hdφ_eq : ∀ θ ∈ U, fderiv ℝ φ θ (e j) =
          ⟪w, fderiv ℝ (fun y ↦ q y • A i j y) θ (e j)⟫_ℝ := fun θ hθ ↦ by
        have hd : DifferentiableAt ℝ (fun y ↦ q y • A i j y) θ :=
          ((hq_cd.smul (hA_cd i j)).contDiffAt (isOpen_interior.mem_nhds hθ)).differentiableAt
            one_ne_zero
        have hφ_at : HasFDerivAt φ
            ((innerSL ℝ w).comp (fderiv ℝ (fun y ↦ q y • A i j y) θ)) θ :=
          (innerSL ℝ w).hasFDerivAt.comp θ hd.hasFDerivAt
        rw [hφ_at.fderiv]; rfl
      have hdφ_int : IntegrableOn (fun θ ↦ fderiv ℝ φ θ (e j)) U volume := by
        refine ((innerSL ℝ w).integrable_comp (hprod_int i j)).congr ?_
        filter_upwards [ae_restrict_mem hU_meas] with θ hθ; exact (hdφ_eq θ hθ).symm
      have hφ_bdry : ∀ b ∈ frontier U, Tendsto φ (𝓝[U] b) (𝓝 0) := fun b hb ↦ by
        have h0 : innerSL ℝ w 0 = 0 := map_zero _
        rw [← h0]; exact ((innerSL ℝ w).continuous.tendsto 0).comp (hbdry b hb i j)
      have hzero := setIntegral_interior_fderiv_eq_zero_of_convex hΨ.convex
        ((innerSL ℝ w).contDiff.comp_contDiffOn (hq_cd.smul (hA_cd i j)))
        ((innerSL ℝ w).integrable_comp (hqA_int i j)) j hdφ_int hφ_bdry
      rw [← hzero]; exact setIntegral_congr_fun hU_meas fun θ hθ ↦ (hdφ_eq θ hθ).symm
  apply PiLp.ext; intro i
  rw [PiLp.sub_apply, PiLp.neg_apply, primalScoreSteinDir_apply, primalScoreSteinDir_apply,
    eval_integral_piLp (integrable_piLp_iff.mp hdiv_int) i]
  have hlogp_i := integrable_piLp_iff.mp hlogp_int i
  have hdiv_i := integrable_piLp_iff.mp hdiv_int i
  have hflt : ∀ᵐ θ ∂volume.restrict U, ENNReal.ofReal (q θ) < ⊤ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  rw [hμ] at hlogp_i hdiv_i ⊢
  rw [integrable_withDensity_iff_integrable_smul₀' hq_am hflt] at hlogp_i hdiv_i
  rw [integral_withDensity_eq_integral_toReal_smul₀ hq_am hflt,
    integral_withDensity_eq_integral_toReal_smul₀ hq_am hflt,
    integral_withDensity_eq_integral_toReal_smul₀ hq_am hflt]
  have hpointwise : ∀ θ ∈ U,
      (ENNReal.ofReal (q θ)).toReal •
        primalScoreSteinIntegrand H₀ Ψ ΨStar (fun y ↦ Real.log (q y / p y)) θ i =
      (∑ j : Fin d, fderiv ℝ (fun y ↦ q y • A i j y) θ (e j)) -
        (ENNReal.ofReal (q θ)).toReal • primalKernelInvHessianDiv H₀ Ψ ΨStar θ i -
        (ENNReal.ofReal (q θ)).toReal •
          primalScoreSteinIntegrand H₀ Ψ ΨStar (fun y ↦ Real.log (p y)) θ i := fun θ hθ ↦ by
    have hq_at := (hq_cd.contDiffAt (isOpen_interior.mem_nhds hθ)).differentiableAt one_ne_zero
    have hp_at := (hp_cd.contDiffAt (isOpen_interior.mem_nhds hθ)).differentiableAt one_ne_zero
    have hlogp_fd := (Real.hasDerivAt_log (hp_pos θ hθ).ne').comp_hasFDerivAt θ hp_at.hasFDerivAt
    have hlogq_fd := (Real.hasDerivAt_log (hq_pos θ hθ).ne').comp_hasFDerivAt θ hq_at.hasFDerivAt
    have hlog_div_fd := (hlogq_fd.fun_sub hlogp_fd).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_interior.mem_nhds hθ) fun y hy ↦
        Real.log_div (hq_pos y hy).ne' (hp_pos y hy).ne')
    have hgrad_logp : gradient (fun y ↦ Real.log (p y)) θ = (p θ)⁻¹ • gradient p θ := by
      have hfp : fderiv ℝ (fun y ↦ Real.log (p y)) θ = (p θ)⁻¹ • fderiv ℝ p θ := hlogp_fd.fderiv
      apply PiLp.ext; intro k
      rw [gradient_apply_eq_fderiv_basis, hfp]; simp [gradient_apply_eq_fderiv_basis]
    have hgrad_ratio : gradient (fun y ↦ Real.log (q y / p y)) θ =
        (q θ)⁻¹ • gradient q θ - gradient (fun y ↦ Real.log (p y)) θ := by
      apply PiLp.ext; intro k
      rw [gradient_apply_eq_fderiv_basis, hlog_div_fd.fderiv, hgrad_logp]
      simp [gradient_apply_eq_fderiv_basis]
    have hprod_sum : ∑ j : Fin d, fderiv ℝ (fun y ↦ q y • A i j y) θ (e j) =
        q θ • primalKernelInvHessianDiv H₀ Ψ ΨStar θ i +
          ((fderiv ℝ (gradient ΨStar) (gradient Ψ θ)) (gradient q θ)) i • kerFeature H₀ θ := by
      have hterm : ∀ j : Fin d, fderiv ℝ (fun y ↦ q y • A i j y) θ (e j) =
          q θ • fderiv ℝ (A i j) θ (e j) + fderiv ℝ q θ (e j) • A i j θ := fun j ↦ by
        have hA_at := ((hA_cd i j).contDiffAt (isOpen_interior.mem_nhds hθ)).differentiableAt
          one_ne_zero
        have hfqA : fderiv ℝ (fun y ↦ q y • A i j y) θ =
            q θ • fderiv ℝ (A i j) θ + (fderiv ℝ q θ).smulRight (A i j θ) :=
          (hq_at.hasFDerivAt.smul hA_at.hasFDerivAt).fderiv
        rw [hfqA]; simp
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.smul_sum]
      rw [primalKernelInvHessianDiv_apply]; congr 1
      rw [← toEuclideanCLM_jacobianMatrix (gradient ΨStar) (gradient Ψ θ),
        Matrix.toEuclideanCLM_apply_apply, Finset.sum_smul]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [A, e, gradient_apply_eq_fderiv_basis, smul_smul, mul_comm]
    rw [ENNReal.toReal_ofReal (hq_pos θ hθ).le, primalScoreSteinIntegrand_apply,
      primalScoreSteinIntegrand_apply, hgrad_ratio, map_sub, map_smul, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, sub_smul, smul_sub, smul_smul, ← mul_assoc,
      mul_inv_cancel₀ (hq_pos θ hθ).ne', one_mul, hprod_sum]
    abel
  obtain ⟨hsum_int, hsum_eq⟩ := integrable_and_integral_sum_univ (fun j ↦ hprod_int i j)
  have hf1 : Integrable (fun θ ↦ (∑ j : Fin d, fderiv ℝ (fun y ↦ q y • A i j y) θ (e j)) -
      (ENNReal.ofReal (q θ)).toReal • primalKernelInvHessianDiv H₀ Ψ ΨStar θ i)
      (volume.restrict U) := hsum_int.sub hdiv_i
  have hzero_j : ∀ j : Fin d, ∫ x in interior Ω,
      fderiv ℝ (fun y ↦
        q y • (jacobianMatrix (gradient ΨStar) (gradient Ψ y) i j • kerFeature H₀ y)) x
        (EuclideanSpace.basisFun (Fin d) ℝ j) = 0 := hibp_vec i
  rw [setIntegral_congr_fun hU_meas hpointwise, integral_sub hf1 hlogp_i,
    integral_sub hsum_int hdiv_i, hsum_eq]
  simp_rw [hzero_j, Finset.sum_const_zero, zero_sub]; abel

end LemmaTwoProof

/-! ### Probability simplex inverse-Hessian formula and boundary behavior -/

private theorem gradient_simplexLogSumExp_eq (x : EuclideanSpace ℝ (Fin d)) :
    gradient (simplexLogSumExp d) x =
      WithLp.toLp 2 (fun i ↦ Real.exp (x i) / (1 + ∑ k : Fin d, Real.exp (x k))) := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  let c : Fin d → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
    fun k ↦ PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) k
  set Z : ℝ := 1 + ∑ k : Fin d, Real.exp (x k)
  have hZ : 0 < Z := by
    have : 0 ≤ ∑ k : Fin d, Real.exp (x k) := Finset.sum_nonneg fun k _ ↦ (Real.exp_pos (x k)).le
    linarith
  have hexp : ∀ k : Fin d, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.exp (y k))
      (Real.exp (x k) • c k) x := fun k ↦ by
    change HasFDerivAt (Real.exp ∘ fun y : EuclideanSpace ℝ (Fin d) ↦ y k)
      (Real.exp (x k) • c k) x
    exact (Real.hasDerivAt_exp (x k)).comp_hasFDerivAt x (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x k)
  have hden : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ 1 + ∑ k : Fin d, Real.exp (y k))
      (0 + ∑ k : Fin d, Real.exp (x k) • c k) x :=
    (hasFDerivAt_const (1 : ℝ) x).fun_add (HasFDerivAt.fun_sum fun k _ ↦ hexp k)
  have htot : HasFDerivAt (simplexLogSumExp d)
      (Z⁻¹ • (0 + ∑ k : Fin d, Real.exp (x k) • c k)) x := by
    rw [funext (simplexLogSumExp_def d)]
    exact (Real.hasDerivAt_log hZ.ne').comp_hasFDerivAt x hden
  apply PiLp.ext; intro i
  rw [PiLp.toLp_apply, gradient_apply_eq_fderiv_basis, htot.fderiv]
  have hce : ∀ k : Fin d, c k (e i) = if k = i then 1 else 0 := fun k ↦ by
    simp [c, e, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  have hsum_term : (∑ k : Fin d, Real.exp (x k) • c k) (e i) = Real.exp (x i) := by simp [hce]
  simp only [smul_apply, zero_add, smul_eq_mul]; rw [hsum_term]; ring

/-- Closed-form inverse-Hessian matrix of `simplexNegEntropy d` on
`interior (probabilitySimplexSub d)`: for every `θ ∈ interior (probabilitySimplexSub d)` and
`i, j : Fin d`, `jacobianMatrix (∇(simplexLogSumExp d)) (∇(simplexNegEntropy d) θ) i j` equals
`(if i = j then θ i else 0) - θ i * θ j`. -/
theorem jacobianMatrix_gradient_simplexLogSumExp_comp
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ interior (probabilitySimplexSub d)) (i j : Fin d) :
    jacobianMatrix (gradient (simplexLogSumExp d)) (gradient (simplexNegEntropy d) θ) i j =
      (if i = j then θ i else 0) - θ i * θ j := by
  let x := gradient (simplexNegEntropy d) θ
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  set Z : ℝ := 1 + ∑ k : Fin d, Real.exp (x k)
  have hZ : 0 < Z := by
    have : 0 ≤ ∑ k : Fin d, Real.exp (x k) := Finset.sum_nonneg fun k _ ↦ (Real.exp_pos (x k)).le
    linarith
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ x + t • e j
  have hγ0 : γ 0 = x := by simp [γ]
  have hγ_at : HasDerivAt γ (e j) 0 := by
    simpa [γ, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const (e j)).const_add x
  have hgrad_diff : DifferentiableAt ℝ (gradient (simplexLogSumExp d)) x :=
    (((isMirrorMap_simplexNegEntropy d).contDiffAt_psiStar x).gradient_right
      (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd1 : HasDerivAt (fun t ↦ gradient (simplexLogSumExp d) (γ t) i)
      (jacobianMatrix (gradient (simplexLogSumExp d)) x i j) 0 := by
    have hproj := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (gradient (simplexLogSumExp d) x) i).comp x
      hgrad_diff.hasFDerivAt
    simpa [jacobianMatrix_apply, e, Function.comp_def] using
      hproj.comp_hasDerivAt_of_eq 0 hγ_at hγ0.symm
  have hexp_t : ∀ k : Fin d, HasDerivAt (fun t : ℝ ↦ Real.exp ((γ t) k))
      (Real.exp (x k) * (e j) k) 0 := fun k ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ (γ t) k) ((e j) k) 0 := by
      simpa [γ, one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const ((e j) k)).const_add (x k)
    have h := hlin.exp
    rwa [hγ0] at h
  have hden_t : HasDerivAt (fun t : ℝ ↦ 1 + ∑ k : Fin d, Real.exp ((γ t) k))
      (0 + ∑ k : Fin d, Real.exp (x k) * (e j) k) 0 :=
    (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add (HasDerivAt.fun_sum fun k _ ↦ hexp_t k)
  have hd2_raw := (hexp_t i).fun_div hden_t (by simpa [hγ0, Z] using hZ.ne')
  have hfun_eq : (fun t ↦ gradient (simplexLogSumExp d) (γ t) i) =
      fun t ↦ Real.exp ((γ t) i) / (1 + ∑ k : Fin d, Real.exp ((γ t) k)) := by
    ext t; rw [gradient_simplexLogSumExp_eq]
  have huniq := (hfun_eq ▸ hd1).unique hd2_raw
  have hej : ∀ k : Fin d, (e j) k = if k = j then 1 else 0 := fun k ↦ by
    simp [e, EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.single_apply, eq_comm]
  have hsum_ej : ∑ k : Fin d, Real.exp (x k) * (e j) k = Real.exp (x j) := by simp [hej]
  have hp_eq : ∀ k : Fin d, Real.exp (x k) / Z = θ k := fun k ↦ by
    have hk := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v k)
      ((isMirrorMap_simplexNegEntropy d).gradient_psiStar_gradient_psi hθ)
    rwa [show gradient (simplexLogSumExp d) x k = Real.exp (x k) / Z by
      rw [gradient_simplexLogSumExp_eq]] at hk
  rw [huniq]; simp only [hγ0, zero_add, hsum_ej, hej i]
  have hZ_eq : 1 + ∑ k : Fin d, Real.exp (x k) = Z := rfl
  rw [hZ_eq, ← hp_eq i, ← hp_eq j]
  split_ifs with hij <;> field_simp [hZ.ne']; ring

/-- In dimension `d = 1`, `(∇²Ψ(θ)⁻¹)_{00} = θ 0 * (1 - θ 0)` on
`interior (probabilitySimplexSub 1)`. -/
theorem jacobianMatrix_simplexInvHessian_dim_one
    {θ : EuclideanSpace ℝ (Fin 1)} (hθ : θ ∈ interior (probabilitySimplexSub 1)) :
    jacobianMatrix (gradient (simplexLogSumExp 1)) (gradient (simplexNegEntropy 1) θ) 0 0 =
      θ 0 * (1 - θ 0) := by
  rw [jacobianMatrix_gradient_simplexLogSumExp_comp hθ 0 0]; simp only [↓reduceIte]; ring

/-- In dimension `d = 1`, `(∇²Ψ(θ)⁻¹)_{00}` tends to `0` along
`𝓝[interior (probabilitySimplexSub 1)] b` for every `b ∈ frontier (probabilitySimplexSub 1)`. -/
theorem tendsto_zero_simplexInvHessian_dim_one
    {b : EuclideanSpace ℝ (Fin 1)} (hb : b ∈ frontier (probabilitySimplexSub 1)) :
    Tendsto (fun θ ↦
      jacobianMatrix (gradient (simplexLogSumExp 1)) (gradient (simplexNegEntropy 1) θ) 0 0)
      (𝓝[interior (probabilitySimplexSub 1)] b) (𝓝 0) := by
  have h0 : Continuous (fun θ : EuclideanSpace ℝ (Fin 1) ↦ θ 0) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0).continuous
  have hclosed : IsClosed (probabilitySimplexSub 1) := by
    have heq : probabilitySimplexSub 1 = {θ | 0 ≤ θ 0} ∩ {θ | θ 0 ≤ 1} := by
      ext θ; simp [mem_probabilitySimplexSub_iff]
    rw [heq]; exact (isClosed_le continuous_const h0).inter (isClosed_le h0 continuous_const)
  have hb_mem : b ∈ probabilitySimplexSub 1 := hclosed.closure_eq ▸ hb.1
  have hb_not := hb.2
  rw [mem_probabilitySimplexSub_iff] at hb_mem; rw [interior_probabilitySimplexSub] at hb_not
  have hb0_zero : b 0 * (1 - b 0) = 0 := by
    have hnot : ¬ (0 < b 0 ∧ b 0 < 1) := fun h ↦
      hb_not ⟨fun i ↦ by fin_cases i; exact h.1, by simpa using h.2⟩
    rcases eq_or_lt_of_le (hb_mem.1 0) with h0_eq | hpos
    · rw [← h0_eq, zero_mul]
    · have h1 : b 0 = 1 := le_antisymm (by simpa using hb_mem.2)
        (le_of_not_gt fun hlt ↦ hnot ⟨hpos, hlt⟩)
      rw [h1, sub_self, mul_zero]
  have hlim : Tendsto (fun θ : EuclideanSpace ℝ (Fin 1) ↦ θ 0 * (1 - θ 0))
      (𝓝[interior (probabilitySimplexSub 1)] b) (𝓝 0) := by
    rw [← hb0_zero]
    exact (h0.mul (continuous_const.sub h0)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact hlim.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun θ hθ ↦
    (jacobianMatrix_simplexInvHessian_dim_one hθ).symm)

private theorem isProbabilityMeasure_uniform_simplexTwo :
    IsProbabilityMeasure ((volume.restrict (interior (probabilitySimplexSub 2))).withDensity
      (fun _ ↦ ENNReal.ofReal 2)) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_const,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  let S : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1}
  have hS_meas : MeasurableSet S :=
    ((isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))).measurableSet
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ := MeasurableEquiv.finTwoArrow ∘ WithLp.ofLp
  have hmp : MeasurePreserving φ volume (volume.prod volume) :=
    (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  have hpre : φ ⁻¹' S = interior (probabilitySimplexSub 2) := by
    ext θ; rw [interior_probabilitySimplexSub]
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Fin.forall_fin_two, Fin.sum_univ_two, φ,
      Function.comp_apply, MeasurableEquiv.finTwoArrow_apply, S, and_assoc]
  rw [← hpre, hmp.measure_preimage hS_meas.nullMeasurableSet, Measure.prod_apply hS_meas]
  have hslice : (fun x : ℝ ↦ volume (Prod.mk x ⁻¹' S)) =
      (Set.Ioo (0 : ℝ) 1).indicator (fun x ↦ ENNReal.ofReal (1 - x)) := by
    ext x; by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx]
      have hp : Prod.mk x ⁻¹' S = Set.Ioo 0 (1 - x) := by
        ext y; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioo, S]
        exact ⟨fun h ↦ ⟨h.2.1, by linarith⟩, fun h ↦ ⟨hx.1, h.1, by linarith⟩⟩
      rw [hp, Real.volume_Ioo, sub_zero]
    · rw [Set.indicator_of_notMem hx]
      have hp : Prod.mk x ⁻¹' S = ∅ := by
        ext y
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, S]
        rintro ⟨hx0, _, hsum⟩; exact hx ⟨hx0, by linarith⟩
      rw [hp, measure_empty]
  rw [hslice, lintegral_indicator measurableSet_Ioo]
  have hint : IntegrableOn (fun x : ℝ ↦ 1 - x) (Set.Icc 0 1) volume :=
    (continuous_const.sub continuous_id).continuousOn.integrableOn_compact isCompact_Icc
  have hnn : ∀ᵐ x ∂volume.restrict (Set.Ioo (0 : ℝ) 1), 0 ≤ 1 - x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx; linarith [hx.2]
  rw [← ofReal_integral_eq_lintegral_ofReal (hint.mono_set Set.Ioo_subset_Icc_self) hnn,
    setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  let F : ℝ → ℝ := fun x ↦ x - x ^ 2 / 2
  have hftc : ∫ x in (0 : ℝ)..1, (1 - x) = F 1 - F 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun x _ ↦ ?_)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hint)
    simpa [F, pow_two] using (hasDerivAt_id x).fun_sub ((hasDerivAt_pow 2 x).div_const 2)
  rw [hftc, ← ENNReal.ofReal_mul (by norm_num)]; norm_num [F]

/-- Genuine-carrier counterexample in dimension `d = 2` to simplex boundary vanishing: for
`probabilitySimplexSub 2` with `simplexNegEntropy 2`, smooth strictly positive bounded rational RKHS
`H₀` (`isKernelBounded_rationalOuter 2`), and uniform probability density `q = fun _ ↦ 2`, there
exists `b = (1 / 2, 0)` belonging to both `frontier (probabilitySimplexSub 2)` and
`frontier (interior (probabilitySimplexSub 2))` along which
`q(θ) * k(θ, θ') * (∇²Ψ(θ)⁻¹)_{00}` converges to `(2 / 5) * (1 + ‖θ'‖ ^ 2)⁻¹ > 0`. -/
theorem not_tendsto_zero_simplexInvHessian_dim_two (θ' : EuclideanSpace ℝ (Fin 2)) :
    let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun θ ↦ (1 + ‖θ‖ ^ 2)⁻¹
    let H₀ := RKHS.OfKernel (RKHS.outerKernel ℝ φ)
    let q : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 2
    let μ := (volume.restrict (interior (probabilitySimplexSub 2))).withDensity
      (fun θ ↦ ENNReal.ofReal (q θ))
    IsMirrorMap (probabilitySimplexSub 2) (simplexNegEntropy 2) (simplexLogSumExp 2) 1 ∧
    IsKernelBounded H₀ (probabilitySimplexSub 2) 1 2 ∧
    IsProbabilityMeasure μ ∧
    ∃ b ∈ frontier (probabilitySimplexSub 2) ∩ frontier (interior (probabilitySimplexSub 2)),
      Tendsto (fun θ ↦ q θ * scalarKernel H₀ θ θ' *
        jacobianMatrix (gradient (simplexLogSumExp 2)) (gradient (simplexNegEntropy 2) θ) 0 0)
        (𝓝[interior (probabilitySimplexSub 2)] b) (𝓝 ((2 / 5 : ℝ) * (1 + ‖θ'‖ ^ 2)⁻¹)) ∧
      ¬ Tendsto (fun θ ↦ q θ * scalarKernel H₀ θ θ' *
        jacobianMatrix (gradient (simplexLogSumExp 2)) (gradient (simplexNegEntropy 2) θ) 0 0)
        (𝓝[interior (probabilitySimplexSub 2)] b) (𝓝 0) := by
  intro φ H₀ q μ
  let Kmat := RKHS.outerKernel ℝ φ
  have hscalar : ∀ u v : EuclideanSpace ℝ (Fin 2), scalarKernel H₀ u v = φ u * φ v := fun u v ↦ by
    have hk : RKHS.kernel (RKHS.OfKernel Kmat) = Kmat := RKHS.OfKernel.kernel_ofKernel
    have h1 : scalarKernel H₀ u v = RKHS.kernel H₀ u v 1 := by
      rw [scalarKernel_def, kerFeature_def, RKHS.kerFun_apply]
    rw [h1, hk]; simp [Kmat, RKHS.outerKernel_apply, mul_comm]
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![1 / 2, t]
  have hγ_cont : Continuous γ :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp <| continuous_pi fun i ↦ by
      fin_cases i
      · exact continuous_const
      · exact continuous_id
  have hγ_mem : ∀ᶠ t : ℝ in 𝓝[>] 0, γ t ∈ interior (probabilitySimplexSub 2) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
    rw [interior_probabilitySimplexSub]; refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> dsimp [γ]
      · norm_num
      · exact ht.1
    · simp only [Fin.sum_univ_two]; dsimp [γ]; linarith [ht.2]
  have hγ_tendsto : Tendsto γ (𝓝[>] 0) (𝓝[interior (probabilitySimplexSub 2)] b) :=
    tendsto_nhdsWithin_iff.mpr ⟨hγ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, hγ_mem⟩
  have hb_mem : b ∈ probabilitySimplexSub 2 := by
    rw [mem_probabilitySimplexSub_iff]; refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> dsimp [b] <;> norm_num
    · simp only [Fin.sum_univ_two]; dsimp [b]; norm_num
  have hb_not : b ∉ interior (probabilitySimplexSub 2) := by
    rw [interior_probabilitySimplexSub]; intro hb_in
    have h1 := hb_in.1 1; dsimp [b] at h1; linarith
  have hb_fr : b ∈ frontier (probabilitySimplexSub 2) ∩
      frontier (interior (probabilitySimplexSub 2)) :=
    ⟨⟨subset_closure hb_mem, hb_not⟩,
      mem_closure_iff_nhdsWithin_neBot.mpr hγ_tendsto.neBot, by rwa [interior_interior]⟩
  have hb_norm : ‖b‖ ^ 2 = 1 / 4 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; dsimp [b]; norm_num
  have hlim_pos : Tendsto (fun θ ↦ q θ * scalarKernel H₀ θ θ' *
      jacobianMatrix (gradient (simplexLogSumExp 2)) (gradient (simplexNegEntropy 2) θ) 0 0)
      (𝓝[interior (probabilitySimplexSub 2)] b) (𝓝 ((2 / 5 : ℝ) * (1 + ‖θ'‖ ^ 2)⁻¹)) := by
    have hc0 : Continuous (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ 0) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).continuous
    have hφ_cont : Continuous φ :=
      (continuous_const.add (continuous_norm.pow 2)).inv₀
        fun θ ↦ (by positivity : (0 : ℝ) < 1 + ‖θ‖ ^ 2).ne'
    have hc : Continuous (fun θ : EuclideanSpace ℝ (Fin 2) ↦
        (2 : ℝ) * (φ θ * φ θ') * (θ 0 * (1 - θ 0))) :=
      (continuous_const.mul (hφ_cont.mul continuous_const)).mul
        (hc0.mul (continuous_const.sub hc0))
    have hval : (2 : ℝ) * (φ b * φ θ') * (b 0 * (1 - b 0)) = (2 / 5 : ℝ) * (1 + ‖θ'‖ ^ 2)⁻¹ := by
      dsimp only [φ]; rw [hb_norm]; dsimp [b]; ring
    have hbase : Tendsto (fun θ : EuclideanSpace ℝ (Fin 2) ↦
        (2 : ℝ) * (φ θ * φ θ') * (θ 0 * (1 - θ 0)))
        (𝓝[interior (probabilitySimplexSub 2)] b) (𝓝 ((2 / 5 : ℝ) * (1 + ‖θ'‖ ^ 2)⁻¹)) :=
      hval ▸ hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine hbase.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun θ hθ ↦ ?_)
    dsimp only; rw [jacobianMatrix_gradient_simplexLogSumExp_comp hθ 0 0, hscalar θ θ']
    simp only [↓reduceIte, q]; ring
  have hnot_zero : ¬ Tendsto (fun θ ↦ q θ * scalarKernel H₀ θ θ' *
      jacobianMatrix (gradient (simplexLogSumExp 2)) (gradient (simplexNegEntropy 2) θ) 0 0)
      (𝓝[interior (probabilitySimplexSub 2)] b) (𝓝 0) := fun h0 ↦ by
    have _ : (𝓝[interior (probabilitySimplexSub 2)] b).NeBot := hγ_tendsto.neBot
    have heq : (2 / 5 : ℝ) * (1 + ‖θ'‖ ^ 2)⁻¹ = 0 := tendsto_nhds_unique hlim_pos h0
    have hpos : 0 < (2 / 5 : ℝ) * (1 + ‖θ'‖ ^ 2)⁻¹ := by positivity
    linarith
  exact ⟨isMirrorMap_simplexNegEntropy 2, isKernelBounded_rationalOuter 2 _,
    isProbabilityMeasure_uniform_simplexTwo, b, hb_fr, hlim_pos, hnot_zero⟩

end LemmaTwoAndSimplex

end Papers.arxiv_2206_09709

end

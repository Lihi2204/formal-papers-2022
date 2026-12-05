/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Vrabel, "A novel criterion for
   global incremental stability of dynamical systems", arXiv:2206.12945 (v1),
   https://arxiv.org/abs/2206.12945, DOI: https://doi.org/10.1016/j.cnsns.2022.106700. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_12945.Preliminaries

/-!
# Global Incremental Stability and Convergence to the Origin via Logarithmic Norms

This module establishes logarithmic-norm criteria for global incremental stability (GIS), uniform
exponential trajectory contraction, variable-rate asymptotic trajectory contraction, and
convergence of all solutions toward the origin for perturbed nonlinear dynamical systems
$\dot{x} = f(x, t) + \delta(t)$ on $[t_0, \infty)$ over real Banach spaces, together with
continuous-linear-equivalence norm transfers, coordinate $\ell^p$ matrix-measure specializations,
and scalar one-dimensional derivative criteria.

## Main declarations

- **Segment-averaged spatial Jacobians and right-derivative norm dissipation**:
  - `Papers.arxiv_2206_12945.continuous_spatialJacobian`,
    `Papers.arxiv_2206_12945.segmentJacobian`,
    `Papers.arxiv_2206_12945.segmentJacobian_def`,
    `Papers.arxiv_2206_12945.segmentJacobian_sub`,
    `Papers.arxiv_2206_12945.segmentJacobian_zero_apply`,
    `Papers.arxiv_2206_12945.logNorm_segmentJacobian_le_integral`,
    `Papers.arxiv_2206_12945.logNorm_segmentJacobian_le`.
  - `Papers.arxiv_2206_12945.hasDerivWithinAt_norm_sub_Ici`,
    `Papers.arxiv_2206_12945.normTangentPos_sub_le_mul_norm_sub`,
    `Papers.arxiv_2206_12945.normTangentPos_sub_le_neg_mul_norm_sub`,
    `Papers.arxiv_2206_12945.hasDerivWithinAt_norm_Ici_of_isPerturbedODESol`,
    `Papers.arxiv_2206_12945.normTangentPos_add_perturbation_le`.
- **Variation-of-constants / Duhamel integral norm bounds**:
  - `Papers.arxiv_2206_12945.integral_exp_neg_integral_eq_div`,
    `Papers.arxiv_2206_12945.norm_le_exp_neg_integral_add_integral`,
    `Papers.arxiv_2206_12945.norm_le_exp_neg_integral_add_div`.
- **Variable-rate incremental contraction and convergence to the origin**:
  - `Papers.arxiv_2206_12945.norm_sub_le_exp_neg_integral_of_logNorm_le`,
    `Papers.arxiv_2206_12945.tendsto_sub_zero_of_logNorm_le_of_tendsto_integral_atTop`,
    `Papers.arxiv_2206_12945.tendsto_zero_of_logNorm_le_of_tendsto_integral_atTop`.
- **Uniform logarithmic-norm criterion for GIS and attraction of the origin**:
  - `Papers.arxiv_2206_12945.norm_sub_le_exp_of_logNorm_le`,
    `Papers.arxiv_2206_12945.isGloballyIncrementallyStable_of_logNorm_le`,
    `Papers.arxiv_2206_12945.tendsto_zero_of_logNorm_le`.
- **Continuous-linear-equivalence norm transfer**:
  - `Papers.arxiv_2206_12945.isPerturbedODESol_comp_equiv`,
    `Papers.arxiv_2206_12945.spatialJacobian_conj_equiv`,
    `Papers.arxiv_2206_12945.norm_sub_le_exp_of_equiv_logNorm_le`,
    `Papers.arxiv_2206_12945.isGloballyIncrementallyStable_of_equiv_logNorm_le`,
    `Papers.arxiv_2206_12945.tendsto_zero_of_equiv_logNorm_le`.
- **Coordinate $\ell^p$ matrix-measure and scalar specializations**:
  - `Papers.arxiv_2206_12945.lp_norm_sub_le_exp_of_lpLogNorm_le`,
    `Papers.arxiv_2206_12945.isGloballyIncrementallyStable_of_lpLogNorm_le`,
    `Papers.arxiv_2206_12945.lp_tendsto_zero_of_lpLogNorm_le`.
  - `Papers.arxiv_2206_12945.logNorm_spatialJacobian_real`,
    `Papers.arxiv_2206_12945.real_abs_sub_le_exp_of_deriv_le`,
    `Papers.arxiv_2206_12945.real_isGloballyIncrementallyStable_of_deriv_le`,
    `Papers.arxiv_2206_12945.real_tendsto_zero_of_deriv_le`.
- **Unconditional non-degenerate witnesses**:
  - `Papers.arxiv_2206_12945.exists_theorem_main_nonautonomous_noneq_witness`,
    `Papers.arxiv_2206_12945.exists_variableRate_nonUniform_witness`.

## Source correspondence

Corresponds to Robert Vrabel, *A novel criterion for global incremental stability of dynamical
systems* (`arXiv:2206.12945v1`, `ms.tex`), Section 3 (excluding
Remark 1):

- Equation (5): `Papers.arxiv_2206_12945.segmentJacobian`,
  `Papers.arxiv_2206_12945.logNorm_segmentJacobian_le_integral`,
  `Papers.arxiv_2206_12945.logNorm_segmentJacobian_le`.
- Equation (6) and variation-of-constants estimate:
  `Papers.arxiv_2206_12945.norm_le_exp_neg_integral_add_integral`,
  `Papers.arxiv_2206_12945.integral_exp_neg_integral_eq_div`,
  `Papers.arxiv_2206_12945.norm_le_exp_neg_integral_add_div`.
- Remark 2:
  `Papers.arxiv_2206_12945.norm_sub_le_exp_neg_integral_of_logNorm_le`,
  `Papers.arxiv_2206_12945.tendsto_sub_zero_of_logNorm_le_of_tendsto_integral_atTop`,
  `Papers.arxiv_2206_12945.tendsto_zero_of_logNorm_le_of_tendsto_integral_atTop`,
  `Papers.arxiv_2206_12945.exists_variableRate_nonUniform_witness`.
- Theorem 1 and Equation (4):
  `Papers.arxiv_2206_12945.norm_sub_le_exp_of_logNorm_le`,
  `Papers.arxiv_2206_12945.isGloballyIncrementallyStable_of_logNorm_le`,
  `Papers.arxiv_2206_12945.tendsto_zero_of_logNorm_le`,
  `Papers.arxiv_2206_12945.norm_sub_le_exp_of_equiv_logNorm_le`,
  `Papers.arxiv_2206_12945.isGloballyIncrementallyStable_of_equiv_logNorm_le`,
  `Papers.arxiv_2206_12945.tendsto_zero_of_equiv_logNorm_le`,
  `Papers.arxiv_2206_12945.lp_norm_sub_le_exp_of_lpLogNorm_le`,
  `Papers.arxiv_2206_12945.isGloballyIncrementallyStable_of_lpLogNorm_le`,
  `Papers.arxiv_2206_12945.lp_tendsto_zero_of_lpLogNorm_le`,
  `Papers.arxiv_2206_12945.logNorm_spatialJacobian_real`,
  `Papers.arxiv_2206_12945.real_abs_sub_le_exp_of_deriv_le`,
  `Papers.arxiv_2206_12945.real_isGloballyIncrementallyStable_of_deriv_le`,
  `Papers.arxiv_2206_12945.real_tendsto_zero_of_deriv_le`,
  `Papers.arxiv_2206_12945.exists_theorem_main_nonautonomous_noneq_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_12945

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Segment-Averaged Spatial Jacobians and Right-Derivative Norm Dissipation -/

section SegmentJacobianDef

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `y ↦ f y t` is continuously differentiable (`C¹`), then `y ↦ spatialJacobian f y t` is
continuous. -/
theorem continuous_spatialJacobian {f : E → ℝ → E} {t : ℝ} (hf : ContDiff ℝ 1 (fun y ↦ f y t)) :
    Continuous (fun y ↦ spatialJacobian f y t) := by
  simp_rw [spatialJacobian_def]
  exact hf.continuous_fderiv one_ne_zero

/-- The segment-averaged spatial Fréchet Jacobian
`∫ ξ in (0 : ℝ)..1, spatialJacobian f (xStar + ξ • (x - xStar)) t` of `f : E → ℝ → E` between
`xStar` and `x` at time `t`. -/
noncomputable def segmentJacobian (f : E → ℝ → E) (x xStar : E) (t : ℝ) : E →L[ℝ] E :=
  ∫ ξ in (0 : ℝ)..1, spatialJacobian f (xStar + ξ • (x - xStar)) t

/-- Definitional unfolding of `Papers.arxiv_2206_12945.segmentJacobian`. -/
theorem segmentJacobian_def (f : E → ℝ → E) (x xStar : E) (t : ℝ) :
    segmentJacobian f x xStar t =
      ∫ ξ in (0 : ℝ)..1, spatialJacobian f (xStar + ξ • (x - xStar)) t := by rfl

/-- Along two solutions `x` and `xStar` of `x'(t) = f(x(t), t) + δ(t)` on `[t₀, ∞)`, the norm
difference `τ ↦ ‖x τ - xStar τ‖` has right-hand derivative
`NormedSpace.normTangentPos (x s - xStar s) (f (x s) s - f (xStar s) s)` within `Set.Ici s` at
every `s ∈ Set.Ici t₀`. -/
theorem hasDerivWithinAt_norm_sub_Ici {f : E → ℝ → E} {δ : ℝ → E} {t₀ : ℝ} {x xStar : ℝ → E}
    (hx : IsPerturbedODESol f δ t₀ x) (hxStar : IsPerturbedODESol f δ t₀ xStar)
    {s : ℝ} (hs : s ∈ Set.Ici t₀) :
    HasDerivWithinAt (fun τ ↦ ‖x τ - xStar τ‖)
      (NormedSpace.normTangentPos (x s - xStar s) (f (x s) s - f (xStar s) s)) (Set.Ici s) s :=
  ODE.hasDerivWithinAt_norm_Ici
    (((hx.hasDerivWithinAt_Ici hs).sub (hxStar.hasDerivWithinAt_Ici hs)).congr_deriv (by abel))

/-- Along a solution `x` of `x'(t) = f(x(t), t) + δ(t)` on `[t₀, ∞)`, the norm `τ ↦ ‖x τ‖` has
right-hand derivative `NormedSpace.normTangentPos (x s) (f (x s) s + δ s)` within `Set.Ici s` at
every `s ∈ Set.Ici t₀`. -/
theorem hasDerivWithinAt_norm_Ici_of_isPerturbedODESol {f : E → ℝ → E} {δ : ℝ → E} {t₀ : ℝ}
    {x : ℝ → E} (hx : IsPerturbedODESol f δ t₀ x) {s : ℝ} (hs : s ∈ Set.Ici t₀) :
    HasDerivWithinAt (fun τ ↦ ‖x τ‖)
      (NormedSpace.normTangentPos (x s) (f (x s) s + δ s)) (Set.Ici s) s :=
  ODE.hasDerivWithinAt_norm_Ici (hx.hasDerivWithinAt_Ici hs)

end SegmentJacobianDef

section SegmentJacobianBanach

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- On a real Banach space, applying `segmentJacobian f x xStar t` to `x - xStar` recovers
`f x t - f xStar t` whenever `y ↦ f y t` is `C¹`. -/
theorem segmentJacobian_sub {f : E → ℝ → E} {t : ℝ} (hf : ContDiff ℝ 1 (fun y ↦ f y t))
    (x xStar : E) : segmentJacobian f x xStar t (x - xStar) = f x t - f xStar t := by
  rw [segmentJacobian_def]
  exact integral_spatialJacobian_sub hf x xStar

/-- On a real Banach space, applying `segmentJacobian f x 0 t` to `x` recovers `f x t - f 0 t`
whenever `y ↦ f y t` is `C¹`. -/
theorem segmentJacobian_zero_apply {f : E → ℝ → E} {t : ℝ} (hf : ContDiff ℝ 1 (fun y ↦ f y t))
    (x : E) : segmentJacobian f x 0 t x = f x t - f 0 t := by
  simpa using segmentJacobian_sub hf x 0

/-- **Interval-integral Jensen inequality for `segmentJacobian`**: on a real Banach space, the
operator logarithmic norm of `segmentJacobian f x xStar t` is bounded above by the average of
`(spatialJacobian f (xStar + ξ • (x - xStar)) t).logNorm` over `ξ ∈ [0, 1]`. -/
theorem logNorm_segmentJacobian_le_integral {f : E → ℝ → E} {t : ℝ}
    (hf : ContDiff ℝ 1 (fun y ↦ f y t)) (x xStar : E) :
    (segmentJacobian f x xStar t).logNorm ≤
      ∫ ξ in (0 : ℝ)..1, (spatialJacobian f (xStar + ξ • (x - xStar)) t).logNorm := by
  rw [segmentJacobian_def]
  exact ContinuousLinearMap.logNorm_intervalIntegral_zero_one_le
    (((continuous_spatialJacobian hf).comp
      (continuous_const.add (continuous_id.smul continuous_const))).intervalIntegrable 0 1)

/-- **Uniform logarithmic-norm bound for `segmentJacobian`**: if `(spatialJacobian f y t).logNorm`
is bounded above by `c` for all `y : E`, then `(segmentJacobian f x xStar t).logNorm ≤ c` for all
`x xStar : E`. -/
theorem logNorm_segmentJacobian_le {f : E → ℝ → E} {t c : ℝ}
    (hf : ContDiff ℝ 1 (fun y ↦ f y t))
    (hμ : ∀ y : E, (spatialJacobian f y t).logNorm ≤ c) (x xStar : E) :
    (segmentJacobian f x xStar t).logNorm ≤ c := by
  have hcont : Continuous (fun ξ : ℝ ↦ spatialJacobian f (xStar + ξ • (x - xStar)) t) :=
    (continuous_spatialJacobian hf).comp
      (continuous_const.add (continuous_id.smul continuous_const))
  calc (segmentJacobian f x xStar t).logNorm
    _ ≤ ∫ ξ in (0 : ℝ)..1, (spatialJacobian f (xStar + ξ • (x - xStar)) t).logNorm :=
        logNorm_segmentJacobian_le_integral hf x xStar
    _ ≤ ∫ _ in (0 : ℝ)..1, c :=
        intervalIntegral.integral_mono_on zero_le_one
          (ContinuousLinearMap.intervalIntegrable_logNorm_comp (hcont.intervalIntegrable 0 1))
          intervalIntegrable_const fun _ _ ↦ hμ _
    _ = c := by simp

/-- Pointwise directional-tangent contraction bound for `f x s - f xStar s`: if `y ↦ f y s` is
`C¹` and `(spatialJacobian f y s).logNorm ≤ c` for all `y : E`, then
`NormedSpace.normTangentPos (x - xStar) (f x s - f xStar s) ≤ c * ‖x - xStar‖`. -/
theorem normTangentPos_sub_le_mul_norm_sub {f : E → ℝ → E} {s c : ℝ}
    (hf : ContDiff ℝ 1 (fun y ↦ f y s))
    (hμ : ∀ y : E, (spatialJacobian f y s).logNorm ≤ c) (x xStar : E) :
    NormedSpace.normTangentPos (x - xStar) (f x s - f xStar s) ≤ c * ‖x - xStar‖ := by
  rw [← segmentJacobian_sub hf x xStar]
  exact (ContinuousLinearMap.normTangentPos_apply_le_logNorm_mul_norm
    (segmentJacobian f x xStar s) (x - xStar)).trans
    (mul_le_mul_of_nonneg_right (logNorm_segmentJacobian_le hf hμ x xStar) (norm_nonneg _))

/-- Pointwise directional-tangent dissipation bound with rate `-α s` for two trajectories at time
`s`: under `(spatialJacobian f y s).logNorm ≤ -α s`,
`NormedSpace.normTangentPos (x s - xStar s) (f (x s) s - f (xStar s) s) ≤ -α s * ‖x s - xStar s‖`.
-/
theorem normTangentPos_sub_le_neg_mul_norm_sub {f : E → ℝ → E} {α : ℝ → ℝ} {s : ℝ}
    (hf : ContDiff ℝ 1 (fun y ↦ f y s))
    (hμ : ∀ y : E, (spatialJacobian f y s).logNorm ≤ -α s) (x xStar : ℝ → E) :
    NormedSpace.normTangentPos (x s - xStar s) (f (x s) s - f (xStar s) s) ≤
      -α s * ‖x s - xStar s‖ :=
  normTangentPos_sub_le_mul_norm_sub hf hμ (x s) (xStar s)

/-- Pointwise affine directional-tangent dissipation bound for a perturbed vector field: if
`y ↦ f y s` is `C¹` and `(spatialJacobian f y s).logNorm ≤ -α s` for all `y : E`, then for every
state `y : E` and perturbation `δ : ℝ → E`,
`NormedSpace.normTangentPos y (f y s + δ s) ≤ -α s * ‖y‖ + ‖f 0 s + δ s‖`. -/
theorem normTangentPos_add_perturbation_le {f : E → ℝ → E} {δ : ℝ → E} {α : ℝ → ℝ} {s : ℝ}
    (hf : ContDiff ℝ 1 (fun y ↦ f y s))
    (hμ : ∀ y : E, (spatialJacobian f y s).logNorm ≤ -α s) (y : E) :
    NormedSpace.normTangentPos y (f y s + δ s) ≤ -α s * ‖y‖ + ‖f 0 s + δ s‖ := by
  have hsplit : f y s + δ s = segmentJacobian f y 0 s y + (f 0 s + δ s) := by
    rw [segmentJacobian_zero_apply hf y]; abel
  rw [hsplit]
  have h1 := NormedSpace.normTangentPos_add_le y (segmentJacobian f y 0 s y) (f 0 s + δ s)
  have h2 := ContinuousLinearMap.normTangentPos_apply_le_logNorm_mul_norm
    (segmentJacobian f y 0 s) y
  have h3 := NormedSpace.normTangentPos_le_norm y (f 0 s + δ s)
  have h4 := mul_le_mul_of_nonneg_right (logNorm_segmentJacobian_le hf hμ y 0) (norm_nonneg y)
  linarith

end SegmentJacobianBanach

/-! ### 2. Variation-of-Constants / Duhamel Integral Norm Estimate -/

private lemma integral_exp_neg_tail_eq {α g : ℝ → ℝ} {t₀ t : ℝ}
    (hα_cont : ContinuousOn α (Set.Ici t₀)) (ht : t ∈ Set.Ici t₀) :
    ∫ τ in t₀..t, Real.exp (-(∫ s in τ..t, α s)) * g τ =
      Real.exp (-(∫ s in t₀..t, α s)) *
        ∫ τ in t₀..t, Real.exp (∫ s in t₀..τ, α s) * g τ := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [Set.uIcc_of_le ht] at hτ
  have hint₁ : IntervalIntegrable α volume t₀ τ :=
    (hα_cont.mono (by rw [Set.uIcc_of_le hτ.1]; exact Set.Icc_subset_Ici_self)).intervalIntegrable
  have hint₂ : IntervalIntegrable α volume τ t :=
    (hα_cont.mono (by
      rw [Set.uIcc_of_le hτ.2]; exact fun u hu ↦ hτ.1.trans hu.1)).intervalIntegrable
  have hadj := intervalIntegral.integral_add_adjacent_intervals hint₁ hint₂
  rw [show -(∫ s in τ..t, α s) = -(∫ s in t₀..t, α s) + ∫ s in t₀..τ, α s by linarith,
    Real.exp_add, mul_assoc]

/-- **Exponential factor-splitting identity for the Duhamel inhomogeneous integral**: for
continuous `α` and `t ↦ f 0 t + δ t` on `Set.Ici t₀` and `t ∈ Set.Ici t₀`, factoring
`Real.exp (-(∫ s in t₀..t, α s))` out of the Duhamel integral expresses it as a quotient with
denominator `Real.exp (∫ s in t₀..t, α s)`. -/
theorem integral_exp_neg_integral_eq_div {E : Type*} [NormedAddCommGroup E]
    {f : E → ℝ → E} {δ : ℝ → E} {α : ℝ → ℝ} {t₀ : ℝ}
    (hα_cont : ContinuousOn α (Set.Ici t₀))
    (hb_cont : ContinuousOn (fun t ↦ f 0 t + δ t) (Set.Ici t₀))
    {t : ℝ} (ht : t ∈ Set.Ici t₀) :
    ∫ τ in t₀..t, Real.exp (-(∫ s in τ..t, α s)) * ‖f 0 τ + δ τ‖ =
      (∫ τ in t₀..t, Real.exp (∫ s in t₀..τ, α s) * ‖f 0 τ + δ τ‖) /
        Real.exp (∫ s in t₀..t, α s) := by
  have hsub : Set.uIcc t₀ t ⊆ Set.Ici t₀ := by
    rw [Set.uIcc_of_le ht]; exact Set.Icc_subset_Ici_self
  have hprim : ContinuousOn (fun τ ↦ ∫ s in t₀..τ, α s) (Set.uIcc t₀ t) :=
    intervalIntegral.continuousOn_primitive_interval (hα_cont.mono hsub).integrableOn_Icc
  have hint : IntervalIntegrable
      (fun τ ↦ Real.exp (∫ s in t₀..τ, α s) * ‖f 0 τ + δ τ‖) volume t₀ t :=
    ((Real.continuous_exp.comp_continuousOn hprim).mul (hb_cont.mono hsub).norm).intervalIntegrable
  have hcongr : ∫ τ in t₀..t, Real.exp (-(∫ s in τ..t, α s)) * ‖f 0 τ + δ τ‖ =
      ∫ τ in t₀..t,
        Real.exp (-(∫ s in t₀..t, α s)) * (Real.exp (∫ s in t₀..τ, α s) * ‖f 0 τ + δ τ‖) := by
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [Set.uIcc_of_le ht] at hτ
    have hint₁ : IntervalIntegrable α volume t₀ τ :=
      (hα_cont.mono (by rw [Set.uIcc_of_le hτ.1]; exact Set.Icc_subset_Ici_self)).intervalIntegrable
    have hint₂ : IntervalIntegrable α volume τ t :=
      (hα_cont.mono (by
        rw [Set.uIcc_of_le hτ.2]; exact fun u hu ↦ hτ.1.trans hu.1)).intervalIntegrable
    have hadj := intervalIntegral.integral_add_adjacent_intervals hint₁ hint₂
    rw [show -(∫ s in τ..t, α s) = -(∫ s in t₀..t, α s) + ∫ s in t₀..τ, α s by linarith,
      Real.exp_add, mul_assoc]
  have hcomm :=
    (ContinuousLinearMap.mul ℝ ℝ (Real.exp (-(∫ s in t₀..t, α s)))).intervalIntegral_comp_comm hint
  change ∫ τ in t₀..t,
      Real.exp (-(∫ s in t₀..t, α s)) * (Real.exp (∫ s in t₀..τ, α s) * ‖f 0 τ + δ τ‖) =
    Real.exp (-(∫ s in t₀..t, α s)) *
      ∫ τ in t₀..t, Real.exp (∫ s in t₀..τ, α s) * ‖f 0 τ + δ τ‖ at hcomm
  rw [hcongr, hcomm, Real.exp_neg, inv_mul_eq_div]

section DuhamelBanach

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Variation-of-constants / Duhamel norm bound along a perturbed nonlinear solution**: on a real
Banach space `E`, if `x ↦ f x t` is `C¹` with `(spatialJacobian f x t).logNorm ≤ -α t` on
`Set.Ici t₀` and both `α` and `t ↦ f 0 t + δ t` are continuous on `Set.Ici t₀`, then every
solution `x` of `x'(t) = f(x(t), t) + δ(t)` satisfies the Duhamel integral norm bound for all
`t ∈ Set.Ici t₀`. -/
theorem norm_le_exp_neg_integral_add_integral {f : E → ℝ → E} {δ : ℝ → E} {α : ℝ → ℝ} {t₀ : ℝ}
    {x : ℝ → E} (hf : ∀ t ∈ Set.Ici t₀, ContDiff ℝ 1 (fun y ↦ f y t))
    (hα_cont : ContinuousOn α (Set.Ici t₀))
    (hμ : ∀ y : E, ∀ t ∈ Set.Ici t₀, (spatialJacobian f y t).logNorm ≤ -α t)
    (hb_cont : ContinuousOn (fun t ↦ f 0 t + δ t) (Set.Ici t₀))
    (hx : IsPerturbedODESol f δ t₀ x) {t : ℝ} (ht : t ∈ Set.Ici t₀) :
    ‖x t‖ ≤ ‖x t₀‖ * Real.exp (-(∫ s in t₀..t, α s)) +
      ∫ τ in t₀..t, Real.exp (-(∫ s in τ..t, α s)) * ‖f 0 τ + δ τ‖ := by
  have hdini : ∀ s ∈ Set.Ico t₀ t, ∀ r,
      -α s * ‖x s‖ + ‖f 0 s + δ s‖ < r → ∃ᶠ τ in 𝓝[>] s, slope (fun u ↦ ‖x u‖) s τ < r :=
    fun s hs _ hr ↦ (hasDerivWithinAt_norm_Ici_of_isPerturbedODESol hx hs.1).liminf_right_slope_le
      ((normTangentPos_add_perturbation_le (hf s hs.1) (fun y ↦ hμ y s hs.1) (x s)).trans_lt hr)
  have hcomp := ODE.le_exp_neg_integral_mul_add_integral_of_liminf_slope_right_le
    (hx.continuousOn_Icc t).norm (hα_cont.mono Set.Icc_subset_Ici_self)
    (hb_cont.mono Set.Icc_subset_Ici_self).norm hdini t ⟨ht, le_rfl⟩
  rw [integral_exp_neg_tail_eq hα_cont ht]
  linarith

/-- Quotient form of the Duhamel norm bound along a perturbed nonlinear solution, suitable for
asymptotic ratio analysis as `t → ∞`. -/
theorem norm_le_exp_neg_integral_add_div {f : E → ℝ → E} {δ : ℝ → E} {α : ℝ → ℝ} {t₀ : ℝ}
    {x : ℝ → E} (hf : ∀ t ∈ Set.Ici t₀, ContDiff ℝ 1 (fun y ↦ f y t))
    (hα_cont : ContinuousOn α (Set.Ici t₀))
    (hμ : ∀ y : E, ∀ t ∈ Set.Ici t₀, (spatialJacobian f y t).logNorm ≤ -α t)
    (hb_cont : ContinuousOn (fun t ↦ f 0 t + δ t) (Set.Ici t₀))
    (hx : IsPerturbedODESol f δ t₀ x) {t : ℝ} (ht : t ∈ Set.Ici t₀) :
    ‖x t‖ ≤ ‖x t₀‖ * Real.exp (-(∫ s in t₀..t, α s)) +
      (∫ τ in t₀..t, Real.exp (∫ s in t₀..τ, α s) * ‖f 0 τ + δ τ‖) /
        Real.exp (∫ s in t₀..t, α s) := by
  rw [← integral_exp_neg_integral_eq_div hα_cont hb_cont ht]
  exact norm_le_exp_neg_integral_add_integral hf hα_cont hμ hb_cont hx ht

end DuhamelBanach

/-! ### 3. Variable-Rate Incremental Contraction and Convergence to the Origin -/

section VariableRateContraction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Variable-rate logarithmic-norm contraction of solution differences**: on a real Banach space
`E`, if `x ↦ f x t` is `C¹` for `t ∈ Set.Ici t₀`, `α` is continuous on `Set.Ici t₀`, and
`(spatialJacobian f x t).logNorm ≤ -α t` for all `x : E` and `t ∈ Set.Ici t₀`, then any two
solutions `x`, `xStar` of `x'(t) = f(x(t), t) + δ(t)` satisfy
`‖x t - xStar t‖ ≤ Real.exp (-(∫ τ in t₀..t, α τ)) * ‖x t₀ - xStar t₀‖` for all `t ∈ Set.Ici t₀`.
-/
theorem norm_sub_le_exp_neg_integral_of_logNorm_le {f : E → ℝ → E} {δ : ℝ → E} {α : ℝ → ℝ}
    {t₀ : ℝ} {x xStar : ℝ → E} (hf : ∀ t ∈ Set.Ici t₀, ContDiff ℝ 1 (fun y ↦ f y t))
    (hα_cont : ContinuousOn α (Set.Ici t₀))
    (hμ : ∀ y : E, ∀ t ∈ Set.Ici t₀, (spatialJacobian f y t).logNorm ≤ -α t)
    (hx : IsPerturbedODESol f δ t₀ x) (hxStar : IsPerturbedODESol f δ t₀ xStar)
    {t : ℝ} (ht : t ∈ Set.Ici t₀) :
    ‖x t - xStar t‖ ≤ Real.exp (-(∫ τ in t₀..t, α τ)) * ‖x t₀ - xStar t₀‖ := by
  have hdini : ∀ s ∈ Set.Ico t₀ t, ∀ r,
      -α s * ‖x s - xStar s‖ + (0 : ℝ) < r →
        ∃ᶠ τ in 𝓝[>] s, slope (fun u ↦ ‖x u - xStar u‖) s τ < r := fun s hs _ hr ↦
    (hasDerivWithinAt_norm_sub_Ici hx hxStar hs.1).liminf_right_slope_le <| by
      linarith [normTangentPos_sub_le_neg_mul_norm_sub (hf s hs.1) (fun y ↦ hμ y s hs.1) x xStar]
  simpa using ODE.le_exp_neg_integral_mul_add_integral_of_liminf_slope_right_le
    ((hx.continuousOn_Icc t).sub (hxStar.continuousOn_Icc t)).norm
    (hα_cont.mono Set.Icc_subset_Ici_self) continuousOn_const hdini t ⟨ht, le_rfl⟩

/-- **Mutual asymptotic convergence under diverging integrated logarithmic-norm rate**: if
`(spatialJacobian f x t).logNorm ≤ -α t` on `Set.Ici t₀` for continuous `α` with
`∫ τ in t₀..t, α τ → ∞` as `t → ∞`, then `x t - xStar t → 0` as `t → ∞` for any two solutions `x`
and `xStar`. -/
theorem tendsto_sub_zero_of_logNorm_le_of_tendsto_integral_atTop {f : E → ℝ → E} {δ : ℝ → E}
    {α : ℝ → ℝ} {t₀ : ℝ} {x xStar : ℝ → E}
    (hf : ∀ t ∈ Set.Ici t₀, ContDiff ℝ 1 (fun y ↦ f y t))
    (hα_cont : ContinuousOn α (Set.Ici t₀))
    (hμ : ∀ y : E, ∀ t ∈ Set.Ici t₀, (spatialJacobian f y t).logNorm ≤ -α t)
    (hα_int : Tendsto (fun t ↦ ∫ τ in t₀..t, α τ) atTop atTop)
    (hx : IsPerturbedODESol f δ t₀ x) (hxStar : IsPerturbedODESol f δ t₀ xStar) :
    Tendsto (fun t ↦ x t - xStar t) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun t ↦ Real.exp (-(∫ τ in t₀..t, α τ)) * ‖x t₀ - xStar t₀‖)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_mul] using
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hα_int)).mul_const
        ‖x t₀ - xStar t₀‖
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop t₀] with t ht
  exact norm_sub_le_exp_neg_integral_of_logNorm_le hf hα_cont hμ hx hxStar ht

/-- **Variable-rate convergence of all solutions to the origin**: on a real Banach space `E`, if
`x ↦ f x t` is `C¹` on `Set.Ici t₀`, `α` is continuous on `Set.Ici t₀` with
`(spatialJacobian f x t).logNorm ≤ -α t`, `∫ τ in t₀..t, α τ → ∞`, `0 < α t` eventually as
`t → ∞`, and `‖f 0 t + δ t‖ / α t → 0` as `t → ∞`, then every solution `x` of
`x'(t) = f(x(t), t) + δ(t)` satisfies `x t → 0` as `t → ∞`. -/
theorem tendsto_zero_of_logNorm_le_of_tendsto_integral_atTop {f : E → ℝ → E} {δ : ℝ → E}
    {α : ℝ → ℝ} {t₀ : ℝ} {x : ℝ → E}
    (hf : ∀ t ∈ Set.Ici t₀, ContDiff ℝ 1 (fun y ↦ f y t))
    (hα_cont : ContinuousOn α (Set.Ici t₀))
    (hμ : ∀ y : E, ∀ t ∈ Set.Ici t₀, (spatialJacobian f y t).logNorm ≤ -α t)
    (hα_int : Tendsto (fun t ↦ ∫ τ in t₀..t, α τ) atTop atTop)
    (hα_pos : ∀ᶠ t in atTop, 0 < α t)
    (hratio : Tendsto (fun t ↦ ‖f 0 t + δ t‖ / α t) atTop (𝓝 0))
    (hx : IsPerturbedODESol f δ t₀ x) :
    Tendsto x atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T, hT⟩ := eventually_atTop.mp <|
    (eventually_ge_atTop t₀).and (hα_pos.and (hratio.eventually (Iio_mem_nhds (half_pos hε))))
  have hT₀ : t₀ ≤ T := (hT T le_rfl).1
  let E_T : ℝ → ℝ := fun t ↦ ∫ u in T..t, α u
  have hET_atTop : Tendsto E_T atTop atTop := by
    refine (Filter.Tendsto.atTop_add hα_int
      (tendsto_const_nhds (x := -(∫ u in t₀..T, α u)))).congr' ?_
    filter_upwards [eventually_ge_atTop T] with t hTt
    have hint₁ : IntervalIntegrable α volume t₀ T :=
      (hα_cont.mono (by rw [Set.uIcc_of_le hT₀]; exact Set.Icc_subset_Ici_self)).intervalIntegrable
    have hint₂ : IntervalIntegrable α volume T t :=
      (hα_cont.mono (by
        rw [Set.uIcc_of_le hTt]; exact fun u hu ↦ hT₀.trans hu.1)).intervalIntegrable
    have hadj := intervalIntegral.integral_add_adjacent_intervals hint₁ hint₂
    dsimp only [E_T]; linarith
  have hdecay : Tendsto (fun t ↦ Real.exp (-E_T t) * ‖x T‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_mul] using
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hET_atTop)).mul_const ‖x T‖
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (hdecay.eventually (Iio_mem_nhds (half_pos hε)))
  refine ⟨max T T₁, fun t ht ↦ ?_⟩
  have hTt : T ≤ t := (le_max_left T T₁).trans ht
  have ht₁ : T₁ ≤ t := (le_max_right T T₁).trans ht
  have hsub_Icc : Set.Icc T t ⊆ Set.Ici t₀ := fun s hs ↦ hT₀.trans hs.1
  have hdini : ∀ s ∈ Set.Ico T t, ∀ r,
      -α s * ‖x s‖ + (ε / 2) * α s < r → ∃ᶠ τ in 𝓝[>] s, slope (fun u ↦ ‖x u‖) s τ < r := by
    intro s hs r hr
    have hs₀ : s ∈ Set.Ici t₀ := hT₀.trans hs.1
    obtain ⟨_, hαs_pos, hrat_s⟩ := hT s hs.1
    have hbs : ‖f 0 s + δ s‖ ≤ (ε / 2) * α s := ((div_lt_iff₀ hαs_pos).mp hrat_s).le
    exact (hasDerivWithinAt_norm_Ici_of_isPerturbedODESol hx hs₀).liminf_right_slope_le <| by
      linarith [normTangentPos_add_perturbation_le (δ := δ) (hf s hs₀) (fun y ↦ hμ y s hs₀) (x s)]
  have hcomp := ODE.le_exp_neg_integral_mul_add_integral_of_liminf_slope_right_le
    (hx.continuousOn.mono hsub_Icc).norm (hα_cont.mono hsub_Icc)
    (continuousOn_const.mul (hα_cont.mono hsub_Icc)) hdini t ⟨hTt, le_rfl⟩
  have hET_cont : ContinuousOn E_T (Set.uIcc T t) :=
    intervalIntegral.continuousOn_primitive_interval
      (by rw [Set.uIcc_of_le hTt]; exact (hα_cont.mono hsub_Icc).integrableOn_Icc)
  have hint_eα : IntervalIntegrable (fun s ↦ Real.exp (E_T s) * α s) volume T t :=
    ((Real.continuous_exp.comp_continuousOn hET_cont).mul
      (hα_cont.mono (by rwa [Set.uIcc_of_le hTt]))).intervalIntegrable
  have hftc : ∫ s in T..t, Real.exp (E_T s) * α s = Real.exp (E_T t) - 1 := by
    have hsub_eq : ∫ s in T..t, Real.exp (E_T s) * α s = Real.exp (E_T t) - Real.exp (E_T T) := by
      refine intervalIntegral.integral_eq_sub_of_hasDeriv_right
        (Real.continuous_exp.comp_continuousOn hET_cont) (fun s hs ↦ ?_) hint_eα
      rw [min_eq_left hTt] at hs
      have hs_gt : t₀ < s := hT₀.trans_lt hs.1
      exact (intervalIntegral.integral_hasDerivAt_right
        ((hα_cont.mono (by
          rw [Set.uIcc_of_le hs.1.le]; exact fun u hu ↦ hT₀.trans hu.1)).intervalIntegrable)
        ((hα_cont.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi s hs_gt)
        (hα_cont.continuousAt (Ici_mem_nhds hs_gt))).exp.hasDerivWithinAt
    simpa [E_T] using hsub_eq
  have hint_eval : ∫ s in T..t, Real.exp (E_T s) * ((ε / 2) * α s) =
      (ε / 2) * (Real.exp (E_T t) - 1) := by
    rw [show (fun s ↦ Real.exp (E_T s) * ((ε / 2) * α s)) =
      fun s ↦ (ε / 2) * (Real.exp (E_T s) * α s) from funext fun s ↦ by ring,
      intervalIntegral.integral_const_mul, hftc]
  change ‖x t‖ ≤ Real.exp (-E_T t) * (‖x T‖ + ∫ s in T..t, Real.exp (E_T s) * ((ε / 2) * α s))
    at hcomp
  rw [hint_eval] at hcomp
  have hcancel : Real.exp (-E_T t) * Real.exp (E_T t) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hbound : ‖x t‖ ≤ Real.exp (-E_T t) * ‖x T‖ + ε / 2 := by nlinarith [Real.exp_pos (-E_T t)]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  linarith [hT₁ t ht₁]

end VariableRateContraction

/-! ### 4. Uniform Logarithmic-Norm Criterion for Global Incremental Stability -/

private lemma mul_sub_le_integral_of_ge {α : ℝ → ℝ} {t₀ α₀ t : ℝ}
    (hα_cont : ContinuousOn α (Set.Ici t₀)) (hα_ge : ∀ s ∈ Set.Ici t₀, α₀ ≤ α s)
    (ht : t ∈ Set.Ici t₀) : α₀ * (t - t₀) ≤ ∫ τ in t₀..t, α τ := by
  have hint_α : IntervalIntegrable α volume t₀ t :=
    (hα_cont.mono (by rw [Set.uIcc_of_le ht]; exact Set.Icc_subset_Ici_self)).intervalIntegrable
  calc α₀ * (t - t₀)
    _ = ∫ _ in t₀..t, α₀ := by simp [mul_comm]
    _ ≤ ∫ τ in t₀..t, α τ :=
        intervalIntegral.integral_mono_on ht intervalIntegrable_const hint_α fun τ hτ ↦ hα_ge τ hτ.1

section UniformMainTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Uniform exponential contraction of solution differences**: on a real Banach space `E`, if
`x ↦ f x t` is `C¹` for `t ∈ Set.Ici t₀`, `α` is continuous on `Set.Ici t₀` with `α₀ ≤ α t`, and
`(spatialJacobian f x t).logNorm ≤ -α t` for all `x : E` and `t ∈ Set.Ici t₀`, then any two
solutions `x`, `xStar` of `x'(t) = f(x(t), t) + δ(t)` satisfy
`‖x t - xStar t‖ ≤ Real.exp (-α₀ * (t - t₀)) * ‖x t₀ - xStar t₀‖` for all `t ∈ Set.Ici t₀`. -/
theorem norm_sub_le_exp_of_logNorm_le {f : E → ℝ → E} {δ : ℝ → E} {α : ℝ → ℝ} {t₀ α₀ : ℝ}
    {x xStar : ℝ → E} (hf : ∀ t ∈ Set.Ici t₀, ContDiff ℝ 1 (fun y ↦ f y t))
    (hα_cont : ContinuousOn α (Set.Ici t₀))
    (hμ : ∀ y : E, ∀ t ∈ Set.Ici t₀, (spatialJacobian f y t).logNorm ≤ -α t)
    (hα_ge : ∀ t ∈ Set.Ici t₀, α₀ ≤ α t)
    (hx : IsPerturbedODESol f δ t₀ x) (hxStar : IsPerturbedODESol f δ t₀ xStar)
    {t : ℝ} (ht : t ∈ Set.Ici t₀) :
    ‖x t - xStar t‖ ≤ Real.exp (-α₀ * (t - t₀)) * ‖x t₀ - xStar t₀‖ := by
  have hint_ge := mul_sub_le_integral_of_ge hα_cont hα_ge ht
  refine (norm_sub_le_exp_neg_integral_of_logNorm_le hf hα_cont hμ hx hxStar ht).trans ?_
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (norm_nonneg _)

/-- **Logarithmic-norm criterion for global incremental stability (GIS)**: on a real Banach space
`E`, if `(spatialJacobian f x t).logNorm ≤ -α t` and `0 < α₀ ≤ α t` on `Set.Ici t₀` with `x ↦ f x t`
`C¹` and `α` continuous on `Set.Ici t₀`, then `x'(t) = f(x(t), t) + δ(t)` is globally incrementally
stable for every perturbation `δ : ℝ → E`. -/
theorem isGloballyIncrementallyStable_of_logNorm_le {f : E → ℝ → E} {δ : ℝ → E} {α : ℝ → ℝ}
    {t₀ α₀ : ℝ} (hf : ∀ t ∈ Set.Ici t₀, ContDiff ℝ 1 (fun y ↦ f y t))
    (hα_cont : ContinuousOn α (Set.Ici t₀)) (hα₀ : 0 < α₀)
    (hμ : ∀ y : E, ∀ t ∈ Set.Ici t₀, (spatialJacobian f y t).logNorm ≤ -α t)
    (hα_ge : ∀ t ∈ Set.Ici t₀, α₀ ≤ α t) :
    IsGloballyIncrementallyStable f δ t₀ := by
  refine isGloballyIncrementallyStable_of_exp_decay zero_lt_one hα₀
    fun x xStar hx hxStar t ht ↦ ?_
  rw [one_mul]
  exact norm_sub_le_exp_of_logNorm_le hf hα_cont hμ hα_ge hx hxStar ht

/-- **Logarithmic-norm criterion for global attraction of the origin**: on a real Banach space `E`,
if `(spatialJacobian f x t).logNorm ≤ -α t` and `0 < α₀ ≤ α t` on `Set.Ici t₀` with `x ↦ f x t`
`C¹` and `α` continuous on `Set.Ici t₀`, and if `‖f 0 t + δ t‖ / α t → 0` as `t → ∞`, then every
solution `x` of `x'(t) = f(x(t), t) + δ(t)` satisfies `x t → 0` as `t → ∞`. -/
theorem tendsto_zero_of_logNorm_le {f : E → ℝ → E} {δ : ℝ → E} {α : ℝ → ℝ} {t₀ α₀ : ℝ}
    {x : ℝ → E} (hf : ∀ t ∈ Set.Ici t₀, ContDiff ℝ 1 (fun y ↦ f y t))
    (hα_cont : ContinuousOn α (Set.Ici t₀)) (hα₀ : 0 < α₀)
    (hμ : ∀ y : E, ∀ t ∈ Set.Ici t₀, (spatialJacobian f y t).logNorm ≤ -α t)
    (hα_ge : ∀ t ∈ Set.Ici t₀, α₀ ≤ α t)
    (hratio : Tendsto (fun t ↦ ‖f 0 t + δ t‖ / α t) atTop (𝓝 0))
    (hx : IsPerturbedODESol f δ t₀ x) :
    Tendsto x atTop (𝓝 0) := by
  have hα_pos : ∀ᶠ t in atTop, 0 < α t := by
    filter_upwards [eventually_ge_atTop t₀] with t ht using hα₀.trans_le (hα_ge t ht)
  have hα_int : Tendsto (fun t ↦ ∫ τ in t₀..t, α τ) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (Tendsto.const_mul_atTop hα₀ (tendsto_atTop_add_const_right atTop (-t₀) tendsto_id))
    filter_upwards [eventually_ge_atTop t₀] with t ht
    exact mul_sub_le_integral_of_ge hα_cont hα_ge ht
  exact tendsto_zero_of_logNorm_le_of_tendsto_integral_atTop hf hα_cont hμ hα_int hα_pos hratio hx

end UniformMainTheorem

/-! ### 5. Continuous-Linear-Equivalence Norm Transfer -/

section EquivTransferBasic

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Conjugating a perturbed nonlinear ODE by a continuous linear equivalence `e : E ≃L[ℝ] F`
preserves solutions on `[t₀, ∞)`. -/
theorem isPerturbedODESol_comp_equiv (e : E ≃L[ℝ] F) (f : E → ℝ → E) (δ : ℝ → E) (t₀ : ℝ)
    (x : ℝ → E) :
    IsPerturbedODESol f δ t₀ x ↔
      IsPerturbedODESol (fun y t ↦ e (f (e.symm y) t)) (fun t ↦ e (δ t)) t₀ (fun t ↦ e (x t)) := by
  rw [isPerturbedODESol_iff, isPerturbedODESol_iff]
  refine ⟨fun hx t ht ↦ ?_, fun hy t ht ↦ ?_⟩
  · exact ((e : E →L[ℝ] F).hasFDerivAt.comp_hasDerivWithinAt t (hx t ht)).congr_deriv
      (by simp [map_add])
  · simpa [Function.comp_def, map_add] using
      (e.symm : F →L[ℝ] E).hasFDerivAt.comp_hasDerivWithinAt t (hy t ht)

/-- Conjugation formula for `spatialJacobian` under a continuous linear equivalence
`e : E ≃L[ℝ] F`. -/
theorem spatialJacobian_conj_equiv (e : E ≃L[ℝ] F) {f : E → ℝ → E} {y : F} {t : ℝ}
    (hf : DifferentiableAt ℝ (fun x ↦ f x t) (e.symm y)) :
    spatialJacobian (fun z s ↦ e (f (e.symm z) s)) y t =
      (e : E →L[ℝ] F) ∘L spatialJacobian f (e.symm y) t ∘L (e.symm : F →L[ℝ] E) := by
  have h1 : HasFDerivAt (fun x ↦ f x t) (spatialJacobian f (e.symm y) t) (e.symm y) := by
    rw [spatialJacobian_def]; exact hf.hasFDerivAt
  have h2 : HasFDerivAt (fun z ↦ e (f (e.symm z) t))
      (((e : E →L[ℝ] F).comp (spatialJacobian f (e.symm y) t)).comp (e.symm : F →L[ℝ] E)) y :=
    ((e : E →L[ℝ] F).hasFDerivAt.comp (e.symm y) h1).comp y (e.symm : F →L[ℝ] E).hasFDerivAt
  rw [spatialJacobian_def, h2.fderiv]
  rfl

end EquivTransferBasic

section EquivTransferBanach

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma equiv_conj_hypotheses (e : E ≃L[ℝ] F) {f : E → ℝ → E} {α : ℝ → ℝ} {t₀ : ℝ}
    (hf : ∀ t ∈ Set.Ici t₀, ContDiff ℝ 1 (fun y ↦ f y t))
    (hμ : ∀ y : E, ∀ t ∈ Set.Ici t₀,
      ((e : E →L[ℝ] F) ∘L spatialJacobian f y t ∘L (e.symm : F →L[ℝ] E)).logNorm ≤ -α t) :
    CompleteSpace F ∧
      (∀ s ∈ Set.Ici t₀, ContDiff ℝ 1 (fun z : F ↦ e (f (e.symm z) s))) ∧
      ∀ z : F, ∀ s ∈ Set.Ici t₀,
        (spatialJacobian (fun w r ↦ e (f (e.symm w) r)) z s).logNorm ≤ -α s := by
  have he : IsUniformEmbedding e.toEquiv := e.isUniformEmbedding
  refine ⟨(completeSpace_congr he).mp inferInstance,
    fun s hs ↦ (e : E →L[ℝ] F).contDiff.comp ((hf s hs).comp (e.symm : F →L[ℝ] E).contDiff),
    fun z s hs ↦ ?_⟩
  rw [spatialJacobian_conj_equiv e ((hf s hs).differentiable one_ne_zero (e.symm z))]
  exact hμ (e.symm z) s hs

/-- **Norm-equivalence transfer of uniform exponential trajectory contraction**: if the spatial
Jacobian conjugated by `e : E ≃L[ℝ] F` has logarithmic norm bounded above by `-α t ≤ -α₀` on `F`,
then solution differences in `E` decay exponentially with prefactor
`‖(e.symm : F →L[ℝ] E)‖ * ‖(e : E →L[ℝ] F)‖`. -/
theorem norm_sub_le_exp_of_equiv_logNorm_le (e : E ≃L[ℝ] F) {f : E → ℝ → E} {δ : ℝ → E}
    {α : ℝ → ℝ} {t₀ α₀ : ℝ} {x xStar : ℝ → E}
    (hf : ∀ t ∈ Set.Ici t₀, ContDiff ℝ 1 (fun y ↦ f y t))
    (hα_cont : ContinuousOn α (Set.Ici t₀))
    (hμ : ∀ y : E, ∀ t ∈ Set.Ici t₀,
      ((e : E →L[ℝ] F) ∘L spatialJacobian f y t ∘L (e.symm : F →L[ℝ] E)).logNorm ≤ -α t)
    (hα_ge : ∀ t ∈ Set.Ici t₀, α₀ ≤ α t)
    (hx : IsPerturbedODESol f δ t₀ x) (hxStar : IsPerturbedODESol f δ t₀ xStar)
    {t : ℝ} (ht : t ∈ Set.Ici t₀) :
    ‖x t - xStar t‖ ≤
      (‖(e.symm : F →L[ℝ] E)‖ * ‖(e : E →L[ℝ] F)‖) * Real.exp (-α₀ * (t - t₀)) *
        ‖x t₀ - xStar t₀‖ := by
  obtain ⟨_, hfF, hμF⟩ := equiv_conj_hypotheses e hf hμ
  have hboundF := norm_sub_le_exp_of_logNorm_le hfF hα_cont hμF hα_ge
    ((isPerturbedODESol_comp_equiv e f δ t₀ x).mp hx)
    ((isPerturbedODESol_comp_equiv e f δ t₀ xStar).mp hxStar) ht
  have hxt : x t - xStar t = (e.symm : F →L[ℝ] E) (e (x t) - e (xStar t)) := by simp [map_sub]
  have hx₀ : e (x t₀) - e (xStar t₀) = (e : E →L[ℝ] F) (x t₀ - xStar t₀) := by simp [map_sub]
  calc ‖x t - xStar t‖
    _ = ‖(e.symm : F →L[ℝ] E) (e (x t) - e (xStar t))‖ := by rw [hxt]
    _ ≤ ‖(e.symm : F →L[ℝ] E)‖ * ‖e (x t) - e (xStar t)‖ := (e.symm : F →L[ℝ] E).le_opNorm _
    _ ≤ ‖(e.symm : F →L[ℝ] E)‖ *
        (Real.exp (-α₀ * (t - t₀)) * ‖(e : E →L[ℝ] F) (x t₀ - xStar t₀)‖) := by
        rw [← hx₀]; exact mul_le_mul_of_nonneg_left hboundF (norm_nonneg _)
    _ ≤ ‖(e.symm : F →L[ℝ] E)‖ *
        (Real.exp (-α₀ * (t - t₀)) * (‖(e : E →L[ℝ] F)‖ * ‖x t₀ - xStar t₀‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left ((e : E →L[ℝ] F).le_opNorm _) (Real.exp_pos _).le)
          (norm_nonneg _)
    _ = (‖(e.symm : F →L[ℝ] E)‖ * ‖(e : E →L[ℝ] F)‖) * Real.exp (-α₀ * (t - t₀)) *
        ‖x t₀ - xStar t₀‖ := by ring

/-- **Topological invariance of global incremental stability under continuous linear equivalences**:
if the spatial Jacobian conjugated by `e : E ≃L[ℝ] F` has logarithmic norm bounded above by
`-α t ≤ -α₀ < 0` on `F`, then `x'(t) = f(x(t), t) + δ(t)` is globally incrementally stable in the
ambient norm of `E`. -/
theorem isGloballyIncrementallyStable_of_equiv_logNorm_le (e : E ≃L[ℝ] F) {f : E → ℝ → E}
    {δ : ℝ → E} {α : ℝ → ℝ} {t₀ α₀ : ℝ}
    (hf : ∀ t ∈ Set.Ici t₀, ContDiff ℝ 1 (fun y ↦ f y t))
    (hα_cont : ContinuousOn α (Set.Ici t₀)) (hα₀ : 0 < α₀)
    (hμ : ∀ y : E, ∀ t ∈ Set.Ici t₀,
      ((e : E →L[ℝ] F) ∘L spatialJacobian f y t ∘L (e.symm : F →L[ℝ] E)).logNorm ≤ -α t)
    (hα_ge : ∀ t ∈ Set.Ici t₀, α₀ ≤ α t) :
    IsGloballyIncrementallyStable f δ t₀ := by
  let K : ℝ := max (‖(e.symm : F →L[ℝ] E)‖ * ‖(e : E →L[ℝ] F)‖) 1
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hKle : ‖(e.symm : F →L[ℝ] E)‖ * ‖(e : E →L[ℝ] F)‖ ≤ K := le_max_left _ _
  refine isGloballyIncrementallyStable_of_exp_decay hK hα₀ fun x xStar hx hxStar t ht ↦ ?_
  refine (norm_sub_le_exp_of_equiv_logNorm_le e hf hα_cont hμ hα_ge hx hxStar ht).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hKle (Real.exp_pos _).le) (norm_nonneg _)

/-- **Norm-equivalence transfer of convergence to the origin**: if the spatial Jacobian conjugated
by `e : E ≃L[ℝ] F` has logarithmic norm bounded above by `-α t ≤ -α₀ < 0` on `F` and
`‖f 0 t + δ t‖ / α t → 0` in `E`, then every solution `x` of `x'(t) = f(x(t), t) + δ(t)` converges
to `0` in `E` as `t → ∞`. -/
theorem tendsto_zero_of_equiv_logNorm_le (e : E ≃L[ℝ] F) {f : E → ℝ → E} {δ : ℝ → E}
    {α : ℝ → ℝ} {t₀ α₀ : ℝ} {x : ℝ → E}
    (hf : ∀ t ∈ Set.Ici t₀, ContDiff ℝ 1 (fun y ↦ f y t))
    (hα_cont : ContinuousOn α (Set.Ici t₀)) (hα₀ : 0 < α₀)
    (hμ : ∀ y : E, ∀ t ∈ Set.Ici t₀,
      ((e : E →L[ℝ] F) ∘L spatialJacobian f y t ∘L (e.symm : F →L[ℝ] E)).logNorm ≤ -α t)
    (hα_ge : ∀ t ∈ Set.Ici t₀, α₀ ≤ α t)
    (hratio : Tendsto (fun t ↦ ‖f 0 t + δ t‖ / α t) atTop (𝓝 0))
    (hx : IsPerturbedODESol f δ t₀ x) :
    Tendsto x atTop (𝓝 0) := by
  obtain ⟨_, hfF, hμF⟩ := equiv_conj_hypotheses e hf hμ
  have hratioF : Tendsto (fun t ↦ ‖e (f (e.symm 0) t) + e (δ t)‖ / α t) atTop (𝓝 0) := by
    have hmul : Tendsto (fun t ↦ ‖(e : E →L[ℝ] F)‖ * (‖f 0 t + δ t‖ / α t)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hratio.const_mul ‖(e : E →L[ℝ] F)‖
    refine squeeze_zero' ?_ ?_ hmul
    · filter_upwards [eventually_ge_atTop t₀] with t ht
      exact div_nonneg (norm_nonneg _) (hα₀.trans_le (hα_ge t ht)).le
    · filter_upwards [eventually_ge_atTop t₀] with t ht
      have hmap : e (f (e.symm 0) t) + e (δ t) = (e : E →L[ℝ] F) (f 0 t + δ t) := by
        simp [map_add]
      rw [hmap, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right ((e : E →L[ℝ] F).le_opNorm _)
        (hα₀.trans_le (hα_ge t ht)).le
  have hlimF := tendsto_zero_of_logNorm_le hfF hα_cont hα₀ hμF hα_ge hratioF
    ((isPerturbedODESol_comp_equiv e f δ t₀ x).mp hx)
  simpa [Function.comp_def] using (e.symm.continuous.tendsto (0 : F)).comp hlimF

end EquivTransferBanach

/-! ### 6. Coordinate $\ell^p$ Matrix-Measure and Scalar Specializations -/

section CoordinateLpSpecialization

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Coordinate $\ell^p$ matrix-measure exponential trajectory contraction**: if
`Matrix.lpLogNorm p (lpJacobianMatrix p f x t) ≤ -α t` and `α₀ ≤ α t` on `Set.Ici t₀` with
`x ↦ f x t` `C¹` and `α` continuous on `Set.Ici t₀`, then any two solutions `x`, `xStar` on
`WithLp p (n → ℝ)` satisfy `‖x t - xStar t‖ ≤ Real.exp (-α₀ * (t - t₀)) * ‖x t₀ - xStar t₀‖`. -/
theorem lp_norm_sub_le_exp_of_lpLogNorm_le (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {f : WithLp p (n → ℝ) → ℝ → WithLp p (n → ℝ)} {δ : ℝ → WithLp p (n → ℝ)} {α : ℝ → ℝ}
    {t₀ α₀ : ℝ} {x xStar : ℝ → WithLp p (n → ℝ)}
    (hf : ∀ t ∈ Set.Ici t₀, ContDiff ℝ 1 (fun y ↦ f y t))
    (hα_cont : ContinuousOn α (Set.Ici t₀))
    (hμ : ∀ y : WithLp p (n → ℝ), ∀ t ∈ Set.Ici t₀,
      Matrix.lpLogNorm p (lpJacobianMatrix p f y t) ≤ -α t)
    (hα_ge : ∀ t ∈ Set.Ici t₀, α₀ ≤ α t)
    (hx : IsPerturbedODESol f δ t₀ x) (hxStar : IsPerturbedODESol f δ t₀ xStar)
    {t : ℝ} (ht : t ∈ Set.Ici t₀) :
    ‖x t - xStar t‖ ≤ Real.exp (-α₀ * (t - t₀)) * ‖x t₀ - xStar t₀‖ :=
  norm_sub_le_exp_of_logNorm_le hf hα_cont
    (fun y s hs ↦ lpLogNorm_lpJacobianMatrix p f y s ▸ hμ y s hs) hα_ge hx hxStar ht

/-- **Coordinate $\ell^p$ matrix-measure criterion for global incremental stability**: if
`Matrix.lpLogNorm p (lpJacobianMatrix p f x t) ≤ -α t` and `0 < α₀ ≤ α t` on `Set.Ici t₀` with
`x ↦ f x t` `C¹` and `α` continuous on `Set.Ici t₀`, then `x'(t) = f(x(t), t) + δ(t)` is globally
incrementally stable on `WithLp p (n → ℝ)`. -/
theorem isGloballyIncrementallyStable_of_lpLogNorm_le (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {f : WithLp p (n → ℝ) → ℝ → WithLp p (n → ℝ)} {δ : ℝ → WithLp p (n → ℝ)} {α : ℝ → ℝ}
    {t₀ α₀ : ℝ} (hf : ∀ t ∈ Set.Ici t₀, ContDiff ℝ 1 (fun y ↦ f y t))
    (hα_cont : ContinuousOn α (Set.Ici t₀)) (hα₀ : 0 < α₀)
    (hμ : ∀ y : WithLp p (n → ℝ), ∀ t ∈ Set.Ici t₀,
      Matrix.lpLogNorm p (lpJacobianMatrix p f y t) ≤ -α t)
    (hα_ge : ∀ t ∈ Set.Ici t₀, α₀ ≤ α t) :
    IsGloballyIncrementallyStable f δ t₀ :=
  isGloballyIncrementallyStable_of_logNorm_le hf hα_cont hα₀
    (fun y s hs ↦ lpLogNorm_lpJacobianMatrix p f y s ▸ hμ y s hs) hα_ge

/-- **Coordinate $\ell^p$ matrix-measure criterion for convergence to the origin**: if
`Matrix.lpLogNorm p (lpJacobianMatrix p f x t) ≤ -α t` and `0 < α₀ ≤ α t` on `Set.Ici t₀` with
`x ↦ f x t` `C¹` and `α` continuous on `Set.Ici t₀`, and if `‖f 0 t + δ t‖ / α t → 0` as `t → ∞`,
then every solution `x` on `WithLp p (n → ℝ)` satisfies `x t → 0` as `t → ∞`. -/
theorem lp_tendsto_zero_of_lpLogNorm_le (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {f : WithLp p (n → ℝ) → ℝ → WithLp p (n → ℝ)} {δ : ℝ → WithLp p (n → ℝ)} {α : ℝ → ℝ}
    {t₀ α₀ : ℝ} {x : ℝ → WithLp p (n → ℝ)}
    (hf : ∀ t ∈ Set.Ici t₀, ContDiff ℝ 1 (fun y ↦ f y t))
    (hα_cont : ContinuousOn α (Set.Ici t₀)) (hα₀ : 0 < α₀)
    (hμ : ∀ y : WithLp p (n → ℝ), ∀ t ∈ Set.Ici t₀,
      Matrix.lpLogNorm p (lpJacobianMatrix p f y t) ≤ -α t)
    (hα_ge : ∀ t ∈ Set.Ici t₀, α₀ ≤ α t)
    (hratio : Tendsto (fun t ↦ ‖f 0 t + δ t‖ / α t) atTop (𝓝 0))
    (hx : IsPerturbedODESol f δ t₀ x) :
    Tendsto x atTop (𝓝 0) :=
  tendsto_zero_of_logNorm_le hf hα_cont hα₀
    (fun y s hs ↦ lpLogNorm_lpJacobianMatrix p f y s ▸ hμ y s hs) hα_ge hratio hx

end CoordinateLpSpecialization

section ScalarRealSpecialization

/-- On `ℝ`, the operator logarithmic norm of `spatialJacobian f x t` coincides with the spatial
scalar derivative `deriv (fun y ↦ f y t) x` whenever `y ↦ f y t` is differentiable at `x`. -/
theorem logNorm_spatialJacobian_real {f : ℝ → ℝ → ℝ} {x t : ℝ}
    (hf : DifferentiableAt ℝ (fun y ↦ f y t) x) :
    (spatialJacobian f x t).logNorm = deriv (fun y ↦ f y t) x := by
  rw [spatialJacobian_def, hf.hasDerivAt.hasFDerivAt.fderiv]
  have hsmul : ContinuousLinearMap.toSpanSingleton ℝ (deriv (fun y ↦ f y t) x) =
      deriv (fun y ↦ f y t) x • (1 : ℝ →L[ℝ] ℝ) := by
    ext; simp
  rw [hsmul, ContinuousLinearMap.logNorm_smul_one]

/-- **Scalar exponential contraction of solution differences on `ℝ`**: if `y ↦ f y t` is `C¹` with
`deriv (fun z ↦ f z t) y ≤ -α t` and `α₀ ≤ α t` on `Set.Ici t₀` for continuous `α`, then any two
scalar solutions `x`, `xStar` satisfy
`|x t - xStar t| ≤ Real.exp (-α₀ * (t - t₀)) * |x t₀ - xStar t₀|` for all `t ∈ Set.Ici t₀`. -/
theorem real_abs_sub_le_exp_of_deriv_le {f : ℝ → ℝ → ℝ} {δ α : ℝ → ℝ} {t₀ α₀ : ℝ}
    {x xStar : ℝ → ℝ} (hf : ∀ t ∈ Set.Ici t₀, ContDiff ℝ 1 (fun y ↦ f y t))
    (hα_cont : ContinuousOn α (Set.Ici t₀))
    (hd : ∀ y : ℝ, ∀ t ∈ Set.Ici t₀, deriv (fun z ↦ f z t) y ≤ -α t)
    (hα_ge : ∀ t ∈ Set.Ici t₀, α₀ ≤ α t)
    (hx : IsPerturbedODESol f δ t₀ x) (hxStar : IsPerturbedODESol f δ t₀ xStar)
    {t : ℝ} (ht : t ∈ Set.Ici t₀) :
    |x t - xStar t| ≤ Real.exp (-α₀ * (t - t₀)) * |x t₀ - xStar t₀| := by
  simpa only [Real.norm_eq_abs] using
    norm_sub_le_exp_of_logNorm_le hf hα_cont
      (fun y s hs ↦
        (logNorm_spatialJacobian_real ((hf s hs).differentiable one_ne_zero y)).trans_le
          (hd y s hs))
      hα_ge hx hxStar ht

/-- **Scalar derivative criterion for global incremental stability on `ℝ`**: if `y ↦ f y t` is
`C¹` with `deriv (fun z ↦ f z t) y ≤ -α t` and `0 < α₀ ≤ α t` on `Set.Ici t₀` for continuous `α`,
then `x'(t) = f(x(t), t) + δ(t)` is globally incrementally stable on `ℝ`. -/
theorem real_isGloballyIncrementallyStable_of_deriv_le {f : ℝ → ℝ → ℝ} {δ α : ℝ → ℝ}
    {t₀ α₀ : ℝ} (hf : ∀ t ∈ Set.Ici t₀, ContDiff ℝ 1 (fun y ↦ f y t))
    (hα_cont : ContinuousOn α (Set.Ici t₀)) (hα₀ : 0 < α₀)
    (hd : ∀ y : ℝ, ∀ t ∈ Set.Ici t₀, deriv (fun z ↦ f z t) y ≤ -α t)
    (hα_ge : ∀ t ∈ Set.Ici t₀, α₀ ≤ α t) :
    IsGloballyIncrementallyStable f δ t₀ :=
  isGloballyIncrementallyStable_of_logNorm_le hf hα_cont hα₀
    (fun y s hs ↦
      (logNorm_spatialJacobian_real ((hf s hs).differentiable one_ne_zero y)).trans_le (hd y s hs))
    hα_ge

/-- **Scalar derivative criterion for convergence of all solutions to `0` on `ℝ`**: if `y ↦ f y t`
is `C¹` with `deriv (fun z ↦ f z t) y ≤ -α t` and `0 < α₀ ≤ α t` on `Set.Ici t₀` for continuous
`α`, and if `|f 0 t + δ t| / α t → 0` as `t → ∞`, then every solution `x` of
`x'(t) = f(x(t), t) + δ(t)` satisfies `x t → 0` as `t → ∞`. -/
theorem real_tendsto_zero_of_deriv_le {f : ℝ → ℝ → ℝ} {δ α : ℝ → ℝ} {t₀ α₀ : ℝ} {x : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Ici t₀, ContDiff ℝ 1 (fun y ↦ f y t))
    (hα_cont : ContinuousOn α (Set.Ici t₀)) (hα₀ : 0 < α₀)
    (hd : ∀ y : ℝ, ∀ t ∈ Set.Ici t₀, deriv (fun z ↦ f z t) y ≤ -α t)
    (hα_ge : ∀ t ∈ Set.Ici t₀, α₀ ≤ α t)
    (hratio : Tendsto (fun t ↦ |f 0 t + δ t| / α t) atTop (𝓝 0))
    (hx : IsPerturbedODESol f δ t₀ x) :
    Tendsto x atTop (𝓝 0) :=
  tendsto_zero_of_logNorm_le hf hα_cont hα₀
    (fun y s hs ↦
      (logNorm_spatialJacobian_real ((hf s hs).differentiable one_ne_zero y)).trans_le (hd y s hs))
    hα_ge (by simpa only [Real.norm_eq_abs] using hratio) hx

end ScalarRealSpecialization

/-! ### 7. Unconditional Non-Degenerate Witnesses -/

section Witnesses

/-- Unconditional non-degenerate witness for Theorem 1 on
`EuclideanSpace ℝ (Fin 2)` for the non-autonomous non-equilibrium system
`f(x, t) = -(1 + t ^ 2) • x + v₀` with `v₀ = PiLp.single 2 0 1 ≠ 0`, `δ(t) = t • v₀`,
`t₀ = 0`, `α(t) = 1 + t ^ 2`, and `α₀ = 1`: `f 0 t + δ t ≠ 0` for all `t ≥ 0` (so `0` is not an
equilibrium or solution), `(spatialJacobian f y t).logNorm ≤ -α t` and `α₀ ≤ α t`,
`‖f 0 t + δ t‖ / α t → 0` as `t → ∞`, the system is globally incrementally stable, an explicit
solution `x` exists, and every solution converges to `0` as `t → ∞`. -/
theorem exists_theorem_main_nonautonomous_noneq_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
      (δ : ℝ → EuclideanSpace ℝ (Fin 2)) (α : ℝ → ℝ) (α₀ : ℝ)
      (x : ℝ → EuclideanSpace ℝ (Fin 2)),
      0 < α₀ ∧
      ContinuousOn α (Set.Ici 0) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), ContDiff ℝ 1 (fun y ↦ f y t)) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), f 0 t + δ t ≠ 0) ∧
      (∀ y : EuclideanSpace ℝ (Fin 2), ∀ t ∈ Set.Ici (0 : ℝ),
        (spatialJacobian f y t).logNorm ≤ -α t ∧ α₀ ≤ α t) ∧
      Tendsto (fun t ↦ ‖f 0 t + δ t‖ / α t) atTop (𝓝 0) ∧
      IsGloballyIncrementallyStable f δ 0 ∧
      IsPerturbedODESol f δ 0 x ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin 2), IsPerturbedODESol f δ 0 y → Tendsto y atTop (𝓝 0) := by
  let E := EuclideanSpace ℝ (Fin 2)
  let v₀ : E := PiLp.single 2 (0 : Fin 2) (1 : ℝ)
  let f : E → ℝ → E := fun y t ↦ -(1 + t ^ 2) • y + v₀
  let δ : ℝ → E := fun t ↦ t • v₀
  let α : ℝ → ℝ := fun t ↦ 1 + t ^ 2
  let α₀ : ℝ := 1
  let A : ℝ → ℝ := fun t ↦ t + t ^ 3 / 3
  let g : ℝ → ℝ := fun t ↦ ∫ τ in (0 : ℝ)..t, Real.exp (A τ) * (1 + τ)
  let x : ℝ → E := fun t ↦ (Real.exp (-A t) * g t) • v₀
  have hv₀ : v₀ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun z : E ↦ z.ofLp 0) h
    simp [v₀] at h0
  have : Nontrivial E := ⟨⟨v₀, 0, hv₀⟩⟩
  have hα_cont : ContinuousOn α (Set.Ici 0) :=
    (continuous_const.add (continuous_pow 2)).continuousOn
  have hf_smooth : ∀ t ∈ Set.Ici (0 : ℝ), ContDiff ℝ 1 (fun y : E ↦ f y t) := fun t _ ↦ by
    dsimp only [f]
    fun_prop
  have hval : ∀ t : ℝ, f 0 t + δ t = (1 + t) • v₀ := fun t ↦ by
    simp only [f, δ, smul_zero, zero_add, add_smul, one_smul]
  have hnoneq : ∀ t ∈ Set.Ici (0 : ℝ), f 0 t + δ t ≠ 0 := fun t ht ↦ by
    have h1t : (1 : ℝ) + t ≠ 0 := by linarith [show (0 : ℝ) ≤ t from ht]
    rw [hval t, smul_ne_zero_iff]
    exact ⟨h1t, hv₀⟩
  have hlog : ∀ y : E, ∀ t ∈ Set.Ici (0 : ℝ),
      (spatialJacobian f y t).logNorm ≤ -α t ∧ α₀ ≤ α t := by
    intro y t _
    have hd : HasFDerivAt (fun z : E ↦ f z t) (-(1 + t ^ 2) • (1 : E →L[ℝ] E)) y :=
      ((hasFDerivAt_id y).const_smul (-(1 + t ^ 2))).add_const v₀
    rw [spatialJacobian_def, hd.fderiv, ContinuousLinearMap.logNorm_smul_one]
    exact ⟨le_rfl, le_add_of_nonneg_right (sq_nonneg t)⟩
  have hratio : Tendsto (fun t ↦ ‖f 0 t + δ t‖ / α t) atTop (𝓝 0) := by
    have hupper : Tendsto (fun t : ℝ ↦ (2 * ‖v₀‖) * t⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_inv_atTop_zero.const_mul (2 * ‖v₀‖)
    refine squeeze_zero' (Eventually.of_forall fun t ↦ div_nonneg (norm_nonneg _) (by positivity))
      ?_ hupper
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht_pos : 0 < t := by linarith
    have h1t_nonneg : 0 ≤ (1 : ℝ) + t := by linarith
    dsimp only [α]
    rw [hval t, norm_smul, Real.norm_of_nonneg h1t_nonneg, ← div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) ht_pos]
    have ht_sq : t ≤ t ^ 2 := le_self_pow₀ ht (by norm_num)
    have hpoly : (1 + t) * t ≤ 2 * (1 + t ^ 2) := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right hpoly (norm_nonneg v₀)
    linarith
  have hgis : IsGloballyIncrementallyStable f δ 0 :=
    isGloballyIncrementallyStable_of_logNorm_le hf_smooth hα_cont one_pos
      (fun y t ht ↦ (hlog y t ht).1) (fun t ht ↦ (hlog 0 t ht).2)
  have hx : IsPerturbedODESol f δ 0 x := by
    rw [isPerturbedODESol_iff]
    intro t _
    have hA : HasDerivAt A (1 + t ^ 2) t :=
      ((hasDerivAt_id t).add ((hasDerivAt_pow 3 t).div_const 3)).congr_deriv (by ring)
    have hφ_cont : Continuous (fun τ : ℝ ↦ Real.exp (A τ) * (1 + τ)) := by fun_prop
    have hg : HasDerivAt g (Real.exp (A t) * (1 + t)) t :=
      intervalIntegral.integral_hasDerivAt_right (hφ_cont.intervalIntegrable 0 t)
        (hφ_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hφ_cont.continuousAt
    have hc : HasDerivAt (fun s : ℝ ↦ Real.exp (-A s) * g s)
        (-(1 + t ^ 2) * (Real.exp (-A t) * g t) + (1 + t)) t := by
      refine (hA.neg.exp.mul hg).congr_deriv ?_
      have hcancel : Real.exp (-A t) * Real.exp (A t) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      calc Real.exp (-A t) * -(1 + t ^ 2) * g t + Real.exp (-A t) * (Real.exp (A t) * (1 + t))
        _ = -(1 + t ^ 2) * (Real.exp (-A t) * g t) +
            (Real.exp (-A t) * Real.exp (A t)) * (1 + t) := by ring
        _ = -(1 + t ^ 2) * (Real.exp (-A t) * g t) + (1 + t) := by rw [hcancel, one_mul]
    have hx_deriv : HasDerivAt x (f (x t) t + δ t) t := by
      refine (hc.smul_const v₀).congr_deriv ?_
      simp only [x, f, δ, smul_smul, add_smul, one_smul]
      module
    exact hx_deriv.hasDerivWithinAt
  exact ⟨f, δ, α, α₀, x, one_pos, hα_cont, hf_smooth, hnoneq, hlog, hratio, hgis, hx,
    fun y hy ↦ tendsto_zero_of_logNorm_le hf_smooth hα_cont one_pos
      (fun z t ht ↦ (hlog z t ht).1) (fun t ht ↦ (hlog 0 t ht).2) hratio hy⟩

/-- Unconditional non-degenerate witness for Remark 2 on `ℝ`: for
`f(x, t) = -(1 + t)⁻¹ * x`, `δ = 0`, `t₀ = 0`, and `α(t) = (1 + t)⁻¹`, we have `α(t) → 0` (so no
uniform positive lower bound `α₀ > 0` exists), yet `∫ τ in 0..t, α τ = Real.log (1 + t) → ∞`,
`‖f 0 t + δ t‖ / α t = 0 → 0`, and explicit distinct solutions `x(t) = (1 + t)⁻¹` and
`xStar(t) = -(1 + t)⁻¹` both converge to `0` as `t → ∞`. -/
theorem exists_variableRate_nonUniform_witness :
    ∃ (f : ℝ → ℝ → ℝ) (δ α : ℝ → ℝ) (x xStar : ℝ → ℝ),
      (∀ t ∈ Set.Ici (0 : ℝ), ContDiff ℝ 1 (fun y ↦ f y t)) ∧
      ContinuousOn α (Set.Ici 0) ∧
      (∀ y : ℝ, ∀ t ∈ Set.Ici (0 : ℝ), (spatialJacobian f y t).logNorm ≤ -α t) ∧
      Tendsto α atTop (𝓝 0) ∧
      (¬ ∃ α₀ > 0, ∀ t ∈ Set.Ici (0 : ℝ), α₀ ≤ α t) ∧
      Tendsto (fun t ↦ ∫ τ in (0 : ℝ)..t, α τ) atTop atTop ∧
      (∀ᶠ t in atTop, 0 < α t) ∧
      Tendsto (fun t ↦ ‖f 0 t + δ t‖ / α t) atTop (𝓝 0) ∧
      IsPerturbedODESol f δ 0 x ∧
      IsPerturbedODESol f δ 0 xStar ∧
      x 0 ≠ xStar 0 ∧
      Tendsto x atTop (𝓝 0) ∧
      Tendsto xStar atTop (𝓝 0) := by
  let f : ℝ → ℝ → ℝ := fun y t ↦ -(1 + t)⁻¹ * y
  let δ : ℝ → ℝ := 0
  let α : ℝ → ℝ := fun t ↦ (1 + t)⁻¹
  let x : ℝ → ℝ := fun t ↦ (1 + t)⁻¹
  let xStar : ℝ → ℝ := fun t ↦ -(1 + t)⁻¹
  have hf_smooth : ∀ t ∈ Set.Ici (0 : ℝ), ContDiff ℝ 1 (fun y ↦ f y t) :=
    fun t _ ↦ contDiff_const.mul contDiff_id
  have hα_cont : ContinuousOn α (Set.Ici 0) :=
    (continuousOn_const.add continuousOn_id).inv₀ fun t ht ↦ by
      dsimp
      linarith [show (0 : ℝ) ≤ t from ht]
  have hμ : ∀ y : ℝ, ∀ t ∈ Set.Ici (0 : ℝ), (spatialJacobian f y t).logNorm ≤ -α t := by
    intro y t _
    have hd : HasDerivAt (fun z : ℝ ↦ -(1 + t)⁻¹ * z) (-(1 + t)⁻¹) y := by
      simpa using (hasDerivAt_id y).const_mul (-(1 + t)⁻¹)
    rw [logNorm_spatialJacobian_real hd.differentiableAt, hd.deriv]
  have hα_lim : Tendsto α atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_const_nhds.add_atTop tendsto_id)
  have hno_unif : ¬ ∃ α₀ > 0, ∀ t ∈ Set.Ici (0 : ℝ), α₀ ≤ α t := by
    rintro ⟨α₀, hα₀, hle⟩
    have ht : α₀⁻¹ ∈ Set.Ici (0 : ℝ) := inv_nonneg.mpr hα₀.le
    have h1 : α₀ ≤ (1 + α₀⁻¹)⁻¹ := hle α₀⁻¹ ht
    have h2 : (1 + α₀⁻¹)⁻¹ < α₀ := by
      rw [inv_lt_comm₀ (by positivity) hα₀]
      linarith
    linarith
  have hint_eq : ∀ t ∈ Set.Ici (0 : ℝ), ∫ τ in (0 : ℝ)..t, α τ = Real.log (1 + t) := by
    intro t ht
    have hsub : Set.uIcc (0 : ℝ) t ⊆ Set.Ici 0 := by
      rw [Set.uIcc_of_le ht]
      exact Set.Icc_subset_Ici_self
    have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun u : ℝ ↦ Real.log (1 + u)) (α τ) τ := fun τ hτ ↦ by
      have hτ0 : (0 : ℝ) ≤ τ := hsub hτ
      simpa [α] using ((hasDerivAt_id τ).const_add 1).log (by dsimp; linarith)
    have hint : IntervalIntegrable α volume 0 t := (hα_cont.mono hsub).intervalIntegrable
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hlog_atTop : Tendsto (fun t : ℝ ↦ Real.log (1 + t)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_const_nhds.add_atTop tendsto_id)
  have hα_int : Tendsto (fun t ↦ ∫ τ in (0 : ℝ)..t, α τ) atTop atTop :=
    hlog_atTop.congr' (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact (hint_eq t ht).symm)
  have hα_pos : ∀ᶠ t in atTop, 0 < α t := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact inv_pos.mpr (by linarith)
  have hratio : Tendsto (fun t ↦ ‖f 0 t + δ t‖ / α t) atTop (𝓝 0) := by
    simp [f, δ]
  have hx : IsPerturbedODESol f δ 0 x := by
    rw [isPerturbedODESol_iff]
    intro t ht
    have h1t : (1 : ℝ) + t ≠ 0 := by linarith [show (0 : ℝ) ≤ t from ht]
    have hd : HasDerivAt x (-(1 + t)⁻¹ * x t + 0) t := by
      refine (((hasDerivAt_id t).const_add 1).inv h1t).congr_deriv ?_
      simp only [x, id, add_zero, neg_mul, ← mul_inv]
      ring
    exact hd.hasDerivWithinAt
  have hxStar : IsPerturbedODESol f δ 0 xStar := by
    rw [isPerturbedODESol_iff]
    intro t ht
    have h1t : (1 : ℝ) + t ≠ 0 := by linarith [show (0 : ℝ) ≤ t from ht]
    have hd : HasDerivAt xStar (-(1 + t)⁻¹ * xStar t + 0) t := by
      refine ((((hasDerivAt_id t).const_add 1).inv h1t).neg).congr_deriv ?_
      simp only [xStar, id, add_zero, neg_mul_neg, ← mul_inv]
      ring
    exact hd.hasDerivWithinAt
  have hx_lim : Tendsto x atTop (𝓝 0) :=
    tendsto_zero_of_logNorm_le_of_tendsto_integral_atTop hf_smooth hα_cont hμ hα_int hα_pos
      hratio hx
  have hxStar_lim : Tendsto xStar atTop (𝓝 0) :=
    tendsto_zero_of_logNorm_le_of_tendsto_integral_atTop hf_smooth hα_cont hμ hα_int hα_pos
      hratio hxStar
  exact ⟨f, δ, α, x, xStar, hf_smooth, hα_cont, hμ, hα_lim, hno_unif, hα_int, hα_pos, hratio,
    hx, hxStar, by norm_num [x, xStar], hx_lim, hxStar_lim⟩

end Witnesses

end Papers.arxiv_2206_12945

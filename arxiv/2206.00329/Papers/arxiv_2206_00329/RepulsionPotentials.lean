/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Degond, Angelika Manhart, Sara
   Merino-Aceituno, Diane Peurichard, Lorenzo Sala, "How environment affects active particle
   swarms: a case study", arXiv:2206.00329, https://arxiv.org/abs/2206.00329, DOI:
   https://doi.org/10.1098/rsos.220791. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_00329.RadialFourier

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic

/-!
# Repulsion Potentials: Regularity, Polar Normalizations, and Scaling Invariance

This module proves the analytical properties, polar-coordinate integral normalizations, radial
Fourier scaling relations, and parameter independence of the normalized critical stability
constant for the explicit compactly supported agent-agent and agent-obstacle repulsion potentials
from `arXiv:2206.00329v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2206_00329.agentRepulsionPotential_nonneg`,
  `obstacleRepulsionPotential_nonneg`, `support_agentRepulsionPotential_subset`,
  `support_obstacleRepulsionPotential_subset`, `continuous_agentRepulsionPotential`,
  `continuous_obstacleRepulsionPotential`, `integrable_agentRepulsionPotential`,
  `integrable_obstacleRepulsionPotential`: nonnegativity, compact ball support, continuity, and
  `L¹(ℝ²)` integrability of both repulsion potentials.
* `Papers.arxiv_2206_00329.hasDerivAt_obstacleRepulsionProfile`,
  `deriv_obstacleRepulsionProfile`, `contDiff_obstacleRepulsionProfile`,
  `differentiableAt_obstacleRepulsionPotential`, `gradient_obstacleRepulsionPotential`,
  `norm_gradient_obstacleRepulsionPotential`, `ae_differentiableAt_obstacleRepulsionPotential`,
  `integrable_gradient_obstacleRepulsionPotential`,
  `absolutelyContinuousOnInterval_slice_obstacleRepulsionPotential`: `C¹` radial profile
  regularity, punctured-plane differentiability and explicit gradient formula, `L¹(ℝ²)` gradient
  integrability, and coordinate-slice absolute continuity of `obstacleRepulsionPotential`.
* `Papers.arxiv_2206_00329.integral_agentRepulsionPotential`,
  `integral_norm_gradient_obstacleRepulsionPotential`: exact polar-coordinate normalizations
  `∫ ψ(x) dx = μ` and `∫ ‖∇ ϕ(x)‖ dx = C_ϕ`.
* `Papers.arxiv_2206_00329.radialFourierTransform_obstacleRepulsionPotential_scale`,
  `abs_mul_radialFourierTransform_obstacleRepulsionPotential_scale`,
  `isGreatest_stabilityConst_obstacleRepulsionPotential`,
  `stabilityConst_obstacleRepulsionPotential_eq`, `normalizedStabilityConst_eq_unit`,
  `normalizedStabilityConst_indep`, `stabilityConst_obstacleRepulsionPotential_unit_pos`,
  `normalizedStabilityConst_pos`, `bifurcationParam_eq_div_stabilityConst`,
  `one_lt_bifurcationParam_iff`, `one_lt_bifurcationParam_iff_stabilityConst_lt`: radial Fourier
  self-similarity, attainment and scaling of `stabilityConst`, positivity and `(C_ϕ, τ)`-invariance
  of `normalizedStabilityConst`, and threshold equivalences for `bifurcationParam`.

## Source correspondence

* Source: `arXiv:2206.00329v1` (`main.tex`):
  * Section 2.2.1, `\eqref{eq:def_mu}`, and Section 3.1.1, `\eqref{potentials}`, lines 225–227
    and 334–349:
    support, regularity, and `L¹` normalizations of `agentRepulsionPotential` and
    `obstacleRepulsionPotential`.
  * Section 4.1, `\eqref{eq:c_0}`,
    `\eqref{eq:bifurcation_parameter}`, lines 519–534 and 545–550: radial Fourier self-similarity,
    `(C_ϕ, τ)`-independence and positivity of `normalizedStabilityConst`, and `bifurcationParam`.

## Formalization Notes

None in this module.
-/

public section

open Filter MeasureTheory Set
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2206_00329

section SupportAndRegularity

/-- The agent-agent repulsion potential `agentRepulsionPotential μ r_R` is nonnegative whenever
`0 ≤ μ`. -/
theorem agentRepulsionPotential_nonneg {μ r_R : ℝ} (hμ : 0 ≤ μ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ agentRepulsionPotential μ r_R x := by
  rw [agentRepulsionPotential_def]
  positivity

/-- The agent-obstacle repulsion potential `obstacleRepulsionPotential C_ϕ τ` is nonnegative
whenever `0 ≤ C_ϕ` and `0 < τ`. -/
theorem obstacleRepulsionPotential_nonneg {C_ϕ τ : ℝ} (hC : 0 ≤ C_ϕ) (hτ : 0 < τ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ obstacleRepulsionPotential C_ϕ τ x := by
  rw [obstacleRepulsionPotential_def]
  positivity

/-- For `0 < r_R`, the support of `agentRepulsionPotential μ r_R` is contained in the closed ball
of radius `r_R` centered at the origin. -/
theorem support_agentRepulsionPotential_subset {μ r_R : ℝ} (hr : 0 < r_R) :
    Function.support (agentRepulsionPotential μ r_R) ⊆ Metric.closedBall 0 r_R := by
  intro x hx
  rw [Function.mem_support, agentRepulsionPotential_def] at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt
  push Not at hlt
  have hdiv : 1 < ‖x‖ / r_R := (one_lt_div hr).mpr hlt
  have hmax : max (1 - ‖x‖ / r_R) 0 = 0 := max_eq_right (by linarith)
  rw [hmax] at hx
  simp at hx

/-- For `0 < τ`, the support of `obstacleRepulsionPotential C_ϕ τ` is contained in the closed ball
of radius `τ` centered at the origin. -/
theorem support_obstacleRepulsionPotential_subset {C_ϕ τ : ℝ} (hτ : 0 < τ) :
    Function.support (obstacleRepulsionPotential C_ϕ τ) ⊆ Metric.closedBall 0 τ := by
  intro x hx
  rw [Function.mem_support, obstacleRepulsionPotential_def] at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt
  push Not at hlt
  have hdiv : 1 < ‖x‖ / τ := (one_lt_div hτ).mpr hlt
  have hmax : max (1 - ‖x‖ / τ) 0 = 0 := max_eq_right (by linarith)
  rw [hmax] at hx
  simp at hx

/-- `agentRepulsionPotential μ r_R` is continuous on `ℝ²` for all `μ, r_R ∈ ℝ`. -/
theorem continuous_agentRepulsionPotential (μ r_R : ℝ) :
    Continuous (agentRepulsionPotential μ r_R) := by
  have heq : agentRepulsionPotential μ r_R =
      fun x : EuclideanSpace ℝ (Fin 2) ↦
        (6 * μ / (Real.pi * r_R ^ 2)) * (max (1 - ‖x‖ / r_R) 0) ^ 2 :=
    funext (agentRepulsionPotential_def μ r_R)
  rw [heq]
  fun_prop

/-- `obstacleRepulsionPotential C_ϕ τ` is continuous on `ℝ²` for all `C_ϕ, τ ∈ ℝ`. -/
theorem continuous_obstacleRepulsionPotential (C_ϕ τ : ℝ) :
    Continuous (obstacleRepulsionPotential C_ϕ τ) := by
  have heq : obstacleRepulsionPotential C_ϕ τ =
      fun x : EuclideanSpace ℝ (Fin 2) ↦
        (3 * C_ϕ / (2 * Real.pi * τ)) * (max (1 - ‖x‖ / τ) 0) ^ 2 :=
    funext (obstacleRepulsionPotential_def C_ϕ τ)
  rw [heq]
  fun_prop

/-- For `0 < r_R`, `agentRepulsionPotential μ r_R` is Lebesgue integrable on `ℝ²`. -/
theorem integrable_agentRepulsionPotential {μ r_R : ℝ} (hr : 0 < r_R) :
    Integrable (agentRepulsionPotential μ r_R) volume :=
  (continuous_agentRepulsionPotential μ r_R).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 r_R)
      (support_agentRepulsionPotential_subset hr))

/-- For `0 < τ`, `obstacleRepulsionPotential C_ϕ τ` is Lebesgue integrable on `ℝ²`. -/
theorem integrable_obstacleRepulsionPotential {C_ϕ τ : ℝ} (hτ : 0 < τ) :
    Integrable (obstacleRepulsionPotential C_ϕ τ) volume :=
  (continuous_obstacleRepulsionPotential C_ϕ τ).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 τ)
      (support_obstacleRepulsionPotential_subset hτ))

/-- `u ↦ (max u 0) ^ 2` has derivative `2 * max u 0` at every `u ∈ ℝ`. -/
private theorem hasDerivAt_max_zero_sq (u : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (max s 0) ^ 2) (2 * max u 0) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hmax_u : max u 0 = 0 := max_eq_right hu.le
    rw [hmax_u, mul_zero]
    refine (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hu] with s hs
    simp [max_eq_right hs.le]
  · rw [max_self, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.IsLittleO.of_bound (fun ε hε ↦ ?_)
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    simp only [zero_add, max_self, zero_pow (by decide : 2 ≠ 0), sub_zero, smul_eq_mul, mul_zero]
    have hle : |max h 0| ≤ |h| := by
      rcases le_total h 0 with hh0 | hh0
      · simp [max_eq_right hh0]
      · simp [max_eq_left hh0, abs_of_nonneg hh0]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
    calc
      |max h 0| ^ 2 ≤ |h| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hle 2
      _ = |h| * |h| := sq |h|
      _ ≤ ε * |h| := mul_le_mul_of_nonneg_right hh.le (abs_nonneg h)
  · have hmax_u : max u 0 = u := max_eq_left hu.le
    rw [hmax_u]
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * u ^ 1) u := hasDerivAt_pow 2 u
    rw [pow_one] at hsq
    refine hsq.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hu] with s hs
    simp [max_eq_left hs.le]

/-- Explicit derivative of the radial profile `obstacleRepulsionProfile C_ϕ τ` for `0 < τ`. -/
theorem hasDerivAt_obstacleRepulsionProfile {C_ϕ τ : ℝ} (hτ : 0 < τ) (r : ℝ) :
    HasDerivAt (obstacleRepulsionProfile C_ϕ τ)
      (-(3 * C_ϕ / (Real.pi * τ ^ 2)) * max (1 - r / τ) 0) r := by
  have haff : HasDerivAt (fun s : ℝ ↦ 1 - s / τ) (0 - 1 / τ) r := by
    have h1 := (hasDerivAt_const r (1 : ℝ)).sub ((hasDerivAt_id' r).div_const τ)
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hcomp := ((hasDerivAt_max_zero_sq (1 - r / τ)).comp r haff).const_mul
    (3 * C_ϕ / (2 * Real.pi * τ))
  have hfn : (fun s : ℝ ↦ (3 * C_ϕ / (2 * Real.pi * τ)) *
      ((fun u : ℝ ↦ (max u 0) ^ 2) ∘ fun s : ℝ ↦ 1 - s / τ) s) =
      obstacleRepulsionProfile C_ϕ τ := by
    ext s
    rw [obstacleRepulsionProfile_def]
    rfl
  rw [hfn] at hcomp
  have hderiv_eq : (3 * C_ϕ / (2 * Real.pi * τ)) * (2 * max (1 - r / τ) 0 * (0 - 1 / τ)) =
      -(3 * C_ϕ / (Real.pi * τ ^ 2)) * max (1 - r / τ) 0 := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hτ0 : τ ≠ 0 := hτ.ne'
    field_simp
    ring
  rwa [hderiv_eq] at hcomp

/-- Explicit `deriv` formula for `obstacleRepulsionProfile C_ϕ τ` when `0 < τ`. -/
theorem deriv_obstacleRepulsionProfile {C_ϕ τ : ℝ} (hτ : 0 < τ) (r : ℝ) :
    deriv (obstacleRepulsionProfile C_ϕ τ) r =
      -(3 * C_ϕ / (Real.pi * τ ^ 2)) * max (1 - r / τ) 0 :=
  (hasDerivAt_obstacleRepulsionProfile hτ r).deriv

/-- The one-dimensional radial profile `obstacleRepulsionProfile C_ϕ τ` is `C¹` on `ℝ` for
`0 < τ`. -/
theorem contDiff_obstacleRepulsionProfile {C_ϕ τ : ℝ} (hτ : 0 < τ) :
    ContDiff ℝ 1 (obstacleRepulsionProfile C_ϕ τ) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun r ↦ (hasDerivAt_obstacleRepulsionProfile hτ r).differentiableAt, ?_⟩
  have hderiv : deriv (obstacleRepulsionProfile C_ϕ τ) =
      fun r : ℝ ↦ -(3 * C_ϕ / (Real.pi * τ ^ 2)) * max (1 - r / τ) 0 :=
    funext (deriv_obstacleRepulsionProfile hτ)
  rw [hderiv]
  fun_prop

/-- The Euclidean norm on `ℝ²` has Fréchet derivative `‖x‖⁻¹ • innerSL ℝ x` at any `x ≠ 0`. -/
private theorem hasFDerivAt_norm_of_ne_zero {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hx_sq_ne : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 hx_pos.ne'
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (‖x‖ ^ 2))) (‖x‖ ^ 2) :=
    Real.hasDerivAt_sqrt hx_sq_ne
  rw [Real.sqrt_sq hx_pos.le] at hsqrt
  have hcomp := hsqrt.comp_hasFDerivAt x (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hnorm_eq : (Real.sqrt ∘ fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) = fun y ↦ ‖y‖ := by
    ext y
    exact Real.sqrt_sq (norm_nonneg y)
  have hfderiv_eq : (1 / (2 * ‖x‖)) • (2 • innerSL ℝ x) = ‖x‖⁻¹ • innerSL ℝ x := by
    ext v
    simp only [smul_apply, two_smul, add_apply, innerSL_apply_apply, smul_eq_mul]
    field_simp [hx_pos.ne']
    ring
  rwa [hnorm_eq, hfderiv_eq] at hcomp

/-- Explicit `HasGradientAt` formula for `obstacleRepulsionPotential C_ϕ τ` away from the
origin. -/
private theorem hasGradientAt_obstacleRepulsionPotential {C_ϕ τ : ℝ} (hτ : 0 < τ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    HasGradientAt (obstacleRepulsionPotential C_ϕ τ)
      ((-(3 * C_ϕ / (Real.pi * τ ^ 2)) * max (1 - ‖x‖ / τ) 0 * ‖x‖⁻¹) • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hcomp := (hasDerivAt_obstacleRepulsionProfile (C_ϕ := C_ϕ) hτ ‖x‖).comp_hasFDerivAt x
    (hasFDerivAt_norm_of_ne_zero hx)
  have hfn : (obstacleRepulsionProfile C_ϕ τ ∘ fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖) =
      obstacleRepulsionPotential C_ϕ τ :=
    (funext (obstacleRepulsionPotential_eq_profile C_ϕ τ)).symm
  have hfderiv_eq :
      (-(3 * C_ϕ / (Real.pi * τ ^ 2)) * max (1 - ‖x‖ / τ) 0) • (‖x‖⁻¹ • innerSL ℝ x) =
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
          ((-(3 * C_ϕ / (Real.pi * τ ^ 2)) * max (1 - ‖x‖ / τ) 0 * ‖x‖⁻¹) • x) := by
    ext v
    simp only [InnerProductSpace.toDual_apply_apply, smul_apply, innerSL_apply_apply,
      inner_smul_left, RCLike.conj_to_real, smul_eq_mul]
    ring
  rwa [hfn, hfderiv_eq] at hcomp

/-- For `0 < τ`, `obstacleRepulsionPotential C_ϕ τ` is Fréchet differentiable at every nonzero
point `x ∈ ℝ²`. -/
theorem differentiableAt_obstacleRepulsionPotential {C_ϕ τ : ℝ} (hτ : 0 < τ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    DifferentiableAt ℝ (obstacleRepulsionPotential C_ϕ τ) x :=
  (hasGradientAt_obstacleRepulsionPotential hτ hx).differentiableAt

/-- Explicit gradient formula for `obstacleRepulsionPotential C_ϕ τ` at any `x ≠ 0` when
`0 < τ`. -/
theorem gradient_obstacleRepulsionPotential {C_ϕ τ : ℝ} (hτ : 0 < τ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    gradient (obstacleRepulsionPotential C_ϕ τ) x =
      (-(3 * C_ϕ / (Real.pi * τ ^ 2)) * max (1 - ‖x‖ / τ) 0 * ‖x‖⁻¹) • x :=
  (hasGradientAt_obstacleRepulsionPotential hτ hx).gradient

/-- Explicit norm of `gradient (obstacleRepulsionPotential C_ϕ τ) x` at any `x ≠ 0` when
`0 < τ`. -/
theorem norm_gradient_obstacleRepulsionPotential {C_ϕ τ : ℝ} (hτ : 0 < τ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    ‖gradient (obstacleRepulsionPotential C_ϕ τ) x‖ =
      (3 * |C_ϕ| / (Real.pi * τ ^ 2)) * max (1 - ‖x‖ / τ) 0 := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hdenom : 0 < Real.pi * τ ^ 2 := by positivity
  have hmax : 0 ≤ max (1 - ‖x‖ / τ) 0 := le_max_right _ _
  rw [gradient_obstacleRepulsionPotential hτ hx, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_neg, abs_div, abs_mul, Nat.abs_ofNat, abs_of_pos hdenom, abs_of_nonneg hmax,
    abs_of_pos (inv_pos.mpr hx_pos)]
  field_simp [hx_pos.ne']

private theorem ae_ne_zero_eucl2 : ∀ᵐ x : EuclideanSpace ℝ (Fin 2) ∂volume, x ≠ 0 := by
  rw [ae_iff]
  simp

/-- For `0 < τ`, `obstacleRepulsionPotential C_ϕ τ` is differentiable almost everywhere with
respect to Lebesgue measure on `ℝ²`. -/
theorem ae_differentiableAt_obstacleRepulsionPotential {C_ϕ τ : ℝ} (hτ : 0 < τ) :
    ∀ᵐ x ∂volume, DifferentiableAt ℝ (obstacleRepulsionPotential C_ϕ τ) x := by
  filter_upwards [ae_ne_zero_eucl2] with x hx using
    differentiableAt_obstacleRepulsionPotential hτ hx

/-- For `0 < τ`, the gradient of `obstacleRepulsionPotential C_ϕ τ` is Lebesgue integrable on
`ℝ²`. -/
theorem integrable_gradient_obstacleRepulsionPotential {C_ϕ τ : ℝ} (hτ : 0 < τ) :
    Integrable (gradient (obstacleRepulsionPotential C_ϕ τ)) volume := by
  let c : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    -(3 * C_ϕ / (Real.pi * τ ^ 2)) * max (1 - ‖x‖ / τ) 0 * ‖x‖⁻¹
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ c x • x
  let B : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    (3 * |C_ϕ| / (Real.pi * τ ^ 2)) * max (1 - ‖x‖ / τ) 0
  have hB_cont : Continuous B := by fun_prop
  have hB_supp : Function.support B ⊆ Metric.closedBall 0 τ := by
    intro x hx
    rw [Function.mem_support] at hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hlt
    push Not at hlt
    have hdiv : 1 < ‖x‖ / τ := (one_lt_div hτ).mpr hlt
    have hmax : max (1 - ‖x‖ / τ) 0 = 0 := max_eq_right (by linarith)
    exact hx (by simp [B, hmax])
  have hB_int : Integrable B volume :=
    hB_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 τ) hB_supp)
  have hc_meas : Measurable c :=
    (measurable_const.mul
      ((measurable_const.sub (measurable_norm.div_const τ)).max measurable_const)).mul
      measurable_norm.inv
  have hg_meas : Measurable g := hc_meas.smul measurable_id
  have hg_int : Integrable g volume := by
    refine hB_int.mono' hg_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x = 0
    · subst hx
      simp only [g, B, smul_zero, norm_zero]
      positivity
    · dsimp only [g, c]
      rw [← gradient_obstacleRepulsionPotential hτ hx,
        norm_gradient_obstacleRepulsionPotential hτ hx]
  refine hg_int.congr ?_
  filter_upwards [ae_ne_zero_eucl2] with x hx using (gradient_obstacleRepulsionPotential hτ hx).symm

/-- For `0 < τ` and `a ≤ b`, every horizontal coordinate slice
`t ↦ obstacleRepulsionPotential C_ϕ τ (WithLp.toLp 2 ![t, y])` is absolutely continuous on
`[a, b]`. -/
theorem absolutelyContinuousOnInterval_slice_obstacleRepulsionPotential {C_ϕ τ : ℝ}
    (hτ : 0 < τ) (y a b : ℝ) (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval
      (fun t ↦ obstacleRepulsionPotential C_ϕ τ (WithLp.toLp 2 ![t, y])) a b := by
  let L : ℝ := 3 * |C_ϕ| / (Real.pi * τ ^ 2)
  have hL_nonneg : 0 ≤ L := by positivity
  have hprof_lip : LipschitzOnWith (Real.toNNReal L) (obstacleRepulsionProfile C_ϕ τ)
      (Ici (0 : ℝ)) := by
    refine Convex.lipschitzOnWith_of_nnNorm_deriv_le
      (fun r _ ↦ (hasDerivAt_obstacleRepulsionProfile hτ r).differentiableAt)
      (fun r hr ↦ ?_) (convex_Ici 0)
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal L hL_nonneg,
      (hasDerivAt_obstacleRepulsionProfile hτ r).deriv, Real.norm_eq_abs]
    have hr_div : 0 ≤ r / τ := div_nonneg (mem_Ici.mp hr) hτ.le
    have hmax_nonneg : 0 ≤ max (1 - r / τ) 0 := le_max_right _ _
    have hmax_le : max (1 - r / τ) 0 ≤ 1 := max_le (by linarith) zero_le_one
    have hdenom : 0 < Real.pi * τ ^ 2 := by positivity
    rw [abs_mul, abs_neg, abs_div, abs_mul, Nat.abs_ofNat, abs_of_pos hdenom,
      abs_of_nonneg hmax_nonneg]
    exact mul_le_of_le_one_right hL_nonneg hmax_le
  have hslice_lip : LipschitzOnWith (Real.toNNReal L)
      (fun t : ℝ ↦ obstacleRepulsionPotential C_ϕ τ (WithLp.toLp 2 ![t, y])) (Icc a b) := by
    rw [lipschitzOnWith_iff_norm_sub_le]
    intro t₁ _ t₂ _
    rw [obstacleRepulsionPotential_eq_profile, obstacleRepulsionPotential_eq_profile,
      Real.coe_toNNReal L hL_nonneg]
    have h1 := hprof_lip.norm_sub_le (norm_nonneg (WithLp.toLp 2 ![t₁, y]))
      (norm_nonneg (WithLp.toLp 2 ![t₂, y]))
    rw [Real.coe_toNNReal L hL_nonneg] at h1
    have hnorm_diff : ‖‖WithLp.toLp 2 ![t₁, y]‖ - ‖WithLp.toLp 2 ![t₂, y]‖‖ ≤ ‖t₁ - t₂‖ := by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      refine (abs_norm_sub_norm_le _ _).trans ?_
      have hsq : ‖WithLp.toLp 2 ![t₁, y] - WithLp.toLp 2 ![t₂, y]‖ ^ 2 = |t₁ - t₂| ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![t₁, y] - WithLp.toLp 2 ![t₂, y]),
        abs_nonneg (t₁ - t₂)]
    exact h1.trans (mul_le_mul_of_nonneg_left hnorm_diff hL_nonneg)
  have huIcc : uIcc a b = Icc a b := uIcc_of_le hab
  rw [← huIcc] at hslice_lip
  exact hslice_lip.absolutelyContinuousOnInterval

end SupportAndRegularity

section PolarNormalizations

/-- Measure-preserving equivalence `ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2)` sending `(x₀, x₁)` to
`WithLp.toLp 2 ![x₀, x₁]`. -/
private noncomputable def prodToEucl2 : ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
  MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

private theorem prodToEucl2_apply (q : ℝ × ℝ) :
    prodToEucl2 q = WithLp.toLp 2 ![q.1, q.2] :=
  rfl

private theorem measurePreserving_prodToEucl2 :
    MeasurePreserving prodToEucl2 volume volume :=
  (MeasureTheory.volume_preserving_finTwoArrow ℝ).symm.trans
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm

/-- Polar-coordinate evaluation of `∫ x : ℝ², g ‖x‖` for a continuous radial profile `g`
supported in `(-∞, 1]`. -/
private theorem integral_radial_unit_ball {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_supp : ∀ r : ℝ, 1 ≤ r → g r = 0) :
    (∫ x : EuclideanSpace ℝ (Fin 2), g ‖x‖) =
      (2 * Real.pi) * ∫ r in (0 : ℝ)..1, r * g r := by
  have hmp := measurePreserving_prodToEucl2
  rw [← hmp.integral_comp' (fun x ↦ g ‖x‖),
    ← integral_comp_polarCoord_symm (fun q : ℝ × ℝ ↦ g ‖prodToEucl2 q‖)]
  have hcongr :
      ∫ p in polarCoord.target, p.1 • g ‖prodToEucl2 (polarCoord.symm p)‖ =
        ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, (p.1 * g p.1) * (1 : ℝ) := by
    rw [polarCoord_target]
    refine setIntegral_congr_fun (isOpen_Ioi.prod isOpen_Ioo).measurableSet fun p hp ↦ ?_
    have hr_pos : 0 < p.1 := hp.1
    have hnorm : ‖prodToEucl2 (polarCoord.symm p)‖ = p.1 := by
      have hsq : ‖prodToEucl2 (polarCoord.symm p)‖ ^ 2 = p.1 ^ 2 := by
        rw [prodToEucl2_apply, polarCoord_symm_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
        linear_combination p.1 ^ 2 * Real.cos_sq_add_sin_sq p.2
      nlinarith [norm_nonneg (prodToEucl2 (polarCoord.symm p)), hr_pos.le]
    rw [hnorm, smul_eq_mul, mul_one]
  rw [hcongr, MeasureTheory.Measure.volume_eq_prod ℝ ℝ,
    MeasureTheory.setIntegral_prod_mul (fun r : ℝ ↦ r * g r) (fun _ : ℝ ↦ (1 : ℝ))]
  have hang : ∫ _ in Ioo (-Real.pi) Real.pi, (1 : ℝ) = 2 * Real.pi := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hrad : ∫ r in Ioi (0 : ℝ), r * g r = ∫ r in (0 : ℝ)..1, r * g r := by
    rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
    have hdisj : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) :=
      Set.disjoint_left.mpr fun r hr1 hr2 ↦ not_lt_of_ge hr1.2 hr2
    have hint1 : IntegrableOn (fun r : ℝ ↦ r * g r) (Ioc 0 1) volume :=
      (continuous_id.mul hg_cont).integrableOn_Ioc
    have hzero : ∀ r ∈ Ioi (1 : ℝ), r * g r = 0 := fun r hr ↦ by
      rw [hg_supp r hr.le, mul_zero]
    have hint2 : IntegrableOn (fun r : ℝ ↦ r * g r) (Ioi 1) volume :=
      (integrableOn_zero : IntegrableOn (fun _ : ℝ ↦ (0 : ℝ)) (Ioi 1) volume).congr_fun
        (fun r hr ↦ (hzero r hr).symm) measurableSet_Ioi
    rw [setIntegral_union hdisj measurableSet_Ioi hint1 hint2,
      setIntegral_eq_zero_of_forall_eq_zero hzero, add_zero,
      intervalIntegral.integral_of_le zero_le_one]
  rw [hrad, hang, mul_comm]

/-- Rescaling identity on `ℝ²`: for `0 < R`, `∫ x, f (R⁻¹ • x) = R² * ∫ x, f x`. -/
private theorem integral_comp_inv_smul_eucl2 (f : EuclideanSpace ℝ (Fin 2) → ℝ) {R : ℝ}
    (hR : 0 < R) :
    (∫ x : EuclideanSpace ℝ (Fin 2), f (R⁻¹ • x)) =
      R ^ 2 * ∫ x : EuclideanSpace ℝ (Fin 2), f x := by
  have hnonneg : 0 ≤ R⁻¹ := inv_nonneg.mpr hR.le
  rw [MeasureTheory.Measure.integral_comp_smul_of_nonneg
    (volume : Measure (EuclideanSpace ℝ (Fin 2))) f R⁻¹ (hR := hnonneg),
    finrank_euclideanSpace_fin, inv_pow, inv_inv, smul_eq_mul]

/-- Exact unit-ball integral `∫_{ℝ²} (max (1 - ‖x‖) 0)² dx = π / 6`. -/
private theorem integral_unit_max_sub_norm_sq :
    (∫ x : EuclideanSpace ℝ (Fin 2), (max (1 - ‖x‖) 0) ^ 2) = Real.pi / 6 := by
  have hrad := integral_radial_unit_ball
    (g := fun r : ℝ ↦ (max (1 - r) 0) ^ 2) (by fun_prop)
    (fun r hr ↦ by rw [max_eq_right (by linarith)]; norm_num)
  rw [hrad]
  have hcongr : (∫ r in (0 : ℝ)..1, r * (max (1 - r) 0) ^ 2) =
      ∫ r in (0 : ℝ)..1, (r - 2 * r ^ 2 + r ^ 3) := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le zero_le_one] at hr
    rw [max_eq_left (by linarith [hr.2])]
    ring
  have hftc : (∫ r in (0 : ℝ)..1, (r - 2 * r ^ 2 + r ^ 3)) = 1 / 12 := by
    let F : ℝ → ℝ := fun r ↦ r ^ 2 / 2 - 2 * r ^ 3 / 3 + r ^ 4 / 4
    have hd : ∀ r ∈ uIcc (0 : ℝ) 1, HasDerivAt F (r - 2 * r ^ 2 + r ^ 3) r := fun r _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) (2 * r ^ 1 / 2) r :=
        (hasDerivAt_pow 2 r).div_const 2
      have h2 : HasDerivAt (fun s : ℝ ↦ 2 * s ^ 3 / 3) (2 * (3 * r ^ 2) / 3) r :=
        ((hasDerivAt_pow 3 r).const_mul 2).div_const 3
      have h3 : HasDerivAt (fun s : ℝ ↦ s ^ 4 / 4) (4 * r ^ 3 / 4) r :=
        (hasDerivAt_pow 4 r).div_const 4
      convert (h1.sub h2).add h3 using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun r : ℝ ↦ r - 2 * r ^ 2 + r ^ 3).intervalIntegrable 0 1)]
    norm_num [F]
  rw [hcongr, hftc]
  ring

/-- Exact unit-ball integral `∫_{ℝ²} max (1 - ‖x‖) 0 dx = π / 3`. -/
private theorem integral_unit_max_sub_norm :
    (∫ x : EuclideanSpace ℝ (Fin 2), max (1 - ‖x‖) 0) = Real.pi / 3 := by
  have hrad := integral_radial_unit_ball
    (g := fun r : ℝ ↦ max (1 - r) 0) (by fun_prop)
    (fun r hr ↦ max_eq_right (by linarith))
  rw [hrad]
  have hcongr : (∫ r in (0 : ℝ)..1, r * max (1 - r) 0) =
      ∫ r in (0 : ℝ)..1, (r - r ^ 2) := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le zero_le_one] at hr
    rw [max_eq_left (by linarith [hr.2])]
    ring
  have hftc : (∫ r in (0 : ℝ)..1, (r - r ^ 2)) = 1 / 6 := by
    let F : ℝ → ℝ := fun r ↦ r ^ 2 / 2 - r ^ 3 / 3
    have hd : ∀ r ∈ uIcc (0 : ℝ) 1, HasDerivAt F (r - r ^ 2) r := fun r _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) (2 * r ^ 1 / 2) r :=
        (hasDerivAt_pow 2 r).div_const 2
      have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3) (3 * r ^ 2 / 3) r :=
        (hasDerivAt_pow 3 r).div_const 3
      convert h1.sub h2 using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun r : ℝ ↦ r - r ^ 2).intervalIntegrable 0 1)]
    norm_num [F]
  rw [hcongr, hftc]
  ring

/-- For `0 < r_R`, the integral of `agentRepulsionPotential μ r_R` over `ℝ²` equals `μ`. -/
theorem integral_agentRepulsionPotential {μ r_R : ℝ} (hr : 0 < r_R) :
    (∫ x : EuclideanSpace ℝ (Fin 2), agentRepulsionPotential μ r_R x) = μ := by
  have hrewrite : (fun x : EuclideanSpace ℝ (Fin 2) ↦ agentRepulsionPotential μ r_R x) =
      fun x ↦ (6 * μ / (Real.pi * r_R ^ 2)) * (max (1 - ‖r_R⁻¹ • x‖) 0) ^ 2 := by
    ext x
    rw [agentRepulsionPotential_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
      div_eq_inv_mul ‖x‖ r_R]
  rw [hrewrite, integral_const_mul,
    integral_comp_inv_smul_eucl2 (fun y ↦ (max (1 - ‖y‖) 0) ^ 2) hr,
    integral_unit_max_sub_norm_sq]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hr0 : r_R ≠ 0 := hr.ne'
  field_simp

/-- For `0 ≤ C_ϕ` and `0 < τ`, the `L¹(ℝ²)` norm of `gradient (obstacleRepulsionPotential C_ϕ τ)`
equals `C_ϕ`. -/
theorem integral_norm_gradient_obstacleRepulsionPotential {C_ϕ τ : ℝ} (hC : 0 ≤ C_ϕ)
    (hτ : 0 < τ) :
    (∫ x : EuclideanSpace ℝ (Fin 2), ‖gradient (obstacleRepulsionPotential C_ϕ τ) x‖) = C_ϕ := by
  have hcongr :
      (∫ x : EuclideanSpace ℝ (Fin 2), ‖gradient (obstacleRepulsionPotential C_ϕ τ) x‖) =
        ∫ x : EuclideanSpace ℝ (Fin 2),
          (3 * C_ϕ / (Real.pi * τ ^ 2)) * max (1 - ‖τ⁻¹ • x‖) 0 := by
    refine integral_congr_ae ?_
    filter_upwards [ae_ne_zero_eucl2] with x hx
    rw [norm_gradient_obstacleRepulsionPotential hτ hx, abs_of_nonneg hC, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hτ.le), div_eq_inv_mul ‖x‖ τ]
  rw [hcongr, integral_const_mul,
    integral_comp_inv_smul_eucl2 (fun y ↦ max (1 - ‖y‖) 0) hτ,
    integral_unit_max_sub_norm]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hτ0 : τ ≠ 0 := hτ.ne'
  field_simp

end PolarNormalizations

section ScalingAndStabilityConst

/-- Radial Fourier scaling relation for `obstacleRepulsionPotential`: for `0 < τ`,
`radialFourierTransform (obstacleRepulsionPotential C_ϕ τ) z` equals
`C_ϕ * τ * radialFourierTransform (obstacleRepulsionPotential 1 1) (τ * z)`. -/
theorem radialFourierTransform_obstacleRepulsionPotential_scale {C_ϕ τ : ℝ} (hτ : 0 < τ)
    (z : ℝ) :
    radialFourierTransform (obstacleRepulsionPotential C_ϕ τ) z =
      C_ϕ * τ * radialFourierTransform (obstacleRepulsionPotential 1 1) (τ * z) := by
  rw [radialFourierTransform_def, radialFourierTransform_def,
    fourierTransform2D_re_eq_integral_cos (integrable_obstacleRepulsionPotential hτ),
    fourierTransform2D_re_eq_integral_cos (integrable_obstacleRepulsionPotential zero_lt_one)]
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦
    Real.cos ⟪(τ * z) • EuclideanSpace.single 0 (1 : ℝ), y⟫ * obstacleRepulsionPotential 1 1 y
  have hpoint : (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Real.cos ⟪z • EuclideanSpace.single 0 (1 : ℝ), x⟫ * obstacleRepulsionPotential C_ϕ τ x) =
      fun x ↦ (C_ϕ / τ) * F (τ⁻¹ • x) := by
    ext x
    have hinner : ⟪(τ * z) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ), τ⁻¹ • x⟫ =
        ⟪z • EuclideanSpace.single 0 (1 : ℝ), x⟫ := by
      rw [inner_smul_left, inner_smul_right, inner_smul_left]
      simp only [RCLike.conj_to_real]
      field_simp [hτ.ne']
    have hpot : obstacleRepulsionPotential C_ϕ τ x =
        (C_ϕ / τ) * obstacleRepulsionPotential 1 1 (τ⁻¹ • x) := by
      rw [obstacleRepulsionPotential_def, obstacleRepulsionPotential_def, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hτ.le), div_one, div_eq_inv_mul ‖x‖ τ]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hτ.ne']
    dsimp only [F]
    rw [hinner, hpot]
    ring
  rw [hpoint, integral_const_mul, integral_comp_inv_smul_eucl2 F hτ]
  change (C_ϕ / τ) * (τ ^ 2 * ∫ y, F y) = C_ϕ * τ * ∫ y, F y
  field_simp [hτ.ne']

/-- Self-similarity identity for `|z| * radialFourierTransform (obstacleRepulsionPotential C_ϕ τ) z`
with respect to the unit-parameter kernel `obstacleRepulsionPotential 1 1`. -/
theorem abs_mul_radialFourierTransform_obstacleRepulsionPotential_scale {C_ϕ τ : ℝ}
    (hτ : 0 < τ) (z : ℝ) :
    |z| * radialFourierTransform (obstacleRepulsionPotential C_ϕ τ) z =
      C_ϕ * (τ * |z|) * radialFourierTransform (obstacleRepulsionPotential 1 1) (τ * |z|) := by
  rw [← radialFourierTransform_abs (isRotationallyInvariant_obstacleRepulsionPotential C_ϕ τ)
    (integrable_obstacleRepulsionPotential hτ) z,
    radialFourierTransform_obstacleRepulsionPotential_scale hτ |z|]
  ring

/-- For `0 < τ`, `stabilityConst (obstacleRepulsionPotential C_ϕ τ)` is the attained global
maximum of `z ↦ z ^ 2 * (radialFourierTransform (obstacleRepulsionPotential C_ϕ τ) z) ^ 2` on
`[0, ∞)`. -/
theorem isGreatest_stabilityConst_obstacleRepulsionPotential {C_ϕ τ : ℝ} (hτ : 0 < τ) :
    IsGreatest
      ((fun z : ℝ ↦ z ^ 2 * (radialFourierTransform (obstacleRepulsionPotential C_ϕ τ) z) ^ 2) ''
        Set.Ici (0 : ℝ))
      (stabilityConst (obstacleRepulsionPotential C_ϕ τ)) :=
  isGreatest_stabilityConst
    (isRotationallyInvariant_obstacleRepulsionPotential C_ϕ τ)
    (integrable_obstacleRepulsionPotential hτ)
    (integrable_gradient_obstacleRepulsionPotential hτ)
    (ae_differentiableAt_obstacleRepulsionPotential hτ)
    (absolutelyContinuousOnInterval_slice_obstacleRepulsionPotential hτ)

/-- For `0 < τ`, `stabilityConst (obstacleRepulsionPotential C_ϕ τ)` equals
`C_ϕ ^ 2 * stabilityConst (obstacleRepulsionPotential 1 1)` and is therefore independent of `τ`. -/
theorem stabilityConst_obstacleRepulsionPotential_eq {C_ϕ τ : ℝ} (hτ : 0 < τ) :
    stabilityConst (obstacleRepulsionPotential C_ϕ τ) =
      C_ϕ ^ 2 * stabilityConst (obstacleRepulsionPotential 1 1) := by
  have hgreat_τ := isGreatest_stabilityConst_obstacleRepulsionPotential (C_ϕ := C_ϕ) hτ
  obtain ⟨⟨y₀, hy₀_mem, hy₀_eq⟩, hy₀_ub⟩ :=
    isGreatest_stabilityConst_obstacleRepulsionPotential (C_ϕ := 1) zero_lt_one
  refine hgreat_τ.unique ⟨?_, ?_⟩
  · refine ⟨y₀ / τ, div_nonneg hy₀_mem hτ.le, ?_⟩
    dsimp only at hy₀_eq ⊢
    rw [radialFourierTransform_obstacleRepulsionPotential_scale hτ (y₀ / τ),
      mul_div_cancel₀ y₀ hτ.ne']
    have hscale : (y₀ / τ) ^ 2 *
        (C_ϕ * τ * radialFourierTransform (obstacleRepulsionPotential 1 1) y₀) ^ 2 =
        C_ϕ ^ 2 * (y₀ ^ 2 * (radialFourierTransform (obstacleRepulsionPotential 1 1) y₀) ^ 2) := by
      field_simp [hτ.ne']
    rw [hscale, hy₀_eq]
  · rintro _ ⟨z, hz, rfl⟩
    dsimp only
    rw [radialFourierTransform_obstacleRepulsionPotential_scale hτ z]
    have hscale : z ^ 2 *
        (C_ϕ * τ * radialFourierTransform (obstacleRepulsionPotential 1 1) (τ * z)) ^ 2 =
        C_ϕ ^ 2 * ((τ * z) ^ 2 *
          (radialFourierTransform (obstacleRepulsionPotential 1 1) (τ * z)) ^ 2) := by
      ring
    rw [hscale]
    exact mul_le_mul_of_nonneg_left (hy₀_ub ⟨τ * z, mul_nonneg hτ.le hz, rfl⟩) (sq_nonneg C_ϕ)

/-- For `C_ϕ ≠ 0` and `0 < τ`, `normalizedStabilityConst C_ϕ τ` coincides with
`stabilityConst (obstacleRepulsionPotential 1 1)`. -/
theorem normalizedStabilityConst_eq_unit {C_ϕ τ : ℝ} (hC : C_ϕ ≠ 0) (hτ : 0 < τ) :
    normalizedStabilityConst C_ϕ τ = stabilityConst (obstacleRepulsionPotential 1 1) := by
  rw [normalizedStabilityConst_def, stabilityConst_obstacleRepulsionPotential_eq hτ,
    mul_div_cancel_left₀ _ (pow_ne_zero 2 hC)]

/-- `normalizedStabilityConst C_ϕ τ` is independent of both the repulsion intensity `C_ϕ ≠ 0` and
the repulsion radius `0 < τ`. -/
theorem normalizedStabilityConst_indep {C₁ C₂ τ₁ τ₂ : ℝ}
    (hC₁ : C₁ ≠ 0) (hC₂ : C₂ ≠ 0) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) :
    normalizedStabilityConst C₁ τ₁ = normalizedStabilityConst C₂ τ₂ := by
  rw [normalizedStabilityConst_eq_unit hC₁ hτ₁, normalizedStabilityConst_eq_unit hC₂ hτ₂]

/-- The unit-parameter critical stability constant
`stabilityConst (obstacleRepulsionPotential 1 1)` is strictly positive. -/
theorem stabilityConst_obstacleRepulsionPotential_unit_pos :
    0 < stabilityConst (obstacleRepulsionPotential 1 1) := by
  have hint : Integrable (obstacleRepulsionPotential 1 1) volume :=
    integrable_obstacleRepulsionPotential zero_lt_one
  have hcos1_pos : 0 < Real.cos 1 := by
    apply Real.cos_pos_of_mem_Ioo
    have hpi : 3 < Real.pi := Real.pi_gt_three
    constructor <;> linarith
  have hint_unit : (∫ x : EuclideanSpace ℝ (Fin 2), obstacleRepulsionPotential 1 1 x) = 1 / 4 := by
    have hrel : obstacleRepulsionPotential 1 1 =
        fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 4 : ℝ) * agentRepulsionPotential 1 1 x := by
      ext x
      rw [obstacleRepulsionPotential_def, agentRepulsionPotential_def]
      ring
    rw [hrel, integral_const_mul, integral_agentRepulsionPotential zero_lt_one, mul_one]
  have hfourier_pos : 0 < radialFourierTransform (obstacleRepulsionPotential 1 1) 1 := by
    rw [radialFourierTransform_def, fourierTransform2D_re_eq_integral_cos hint]
    have hcos_int : Integrable
        (fun x : EuclideanSpace ℝ (Fin 2) ↦
          Real.cos ⟪(1 : ℝ) • EuclideanSpace.single 0 (1 : ℝ), x⟫ *
            obstacleRepulsionPotential 1 1 x) volume := by
      refine hint.norm.mono' ?_ (Filter.Eventually.of_forall fun x ↦ ?_)
      · have hc : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
            Real.cos ⟪(1 : ℝ) • EuclideanSpace.single 0 (1 : ℝ), x⟫) := by fun_prop
        exact hc.aestronglyMeasurable.mul hint.aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
    have hmono :
        (∫ x : EuclideanSpace ℝ (Fin 2), Real.cos 1 * obstacleRepulsionPotential 1 1 x) ≤
          ∫ x : EuclideanSpace ℝ (Fin 2),
            Real.cos ⟪(1 : ℝ) • EuclideanSpace.single 0 (1 : ℝ), x⟫ *
              obstacleRepulsionPotential 1 1 x := by
      refine integral_mono (hint.const_mul (Real.cos 1)) hcos_int fun x ↦ ?_
      have hinner : ⟪(1 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ), x⟫ = x 0 := by
        rw [one_smul, EuclideanSpace.inner_single_left]
        simp
      rw [hinner]
      rcases le_or_gt ‖x‖ 1 with hx1 | hx1
      · have hφ_nonneg : 0 ≤ obstacleRepulsionPotential 1 1 x :=
          obstacleRepulsionPotential_nonneg zero_le_one zero_lt_one x
        have hx0_le : |x 0| ≤ 1 := by
          have h0 : ‖x 0‖ ≤ ‖x‖ := PiLp.norm_apply_le x 0
          rw [Real.norm_eq_abs] at h0
          exact h0.trans hx1
        have hcos_abs : Real.cos |x 0| = Real.cos (x 0) := by
          rcases le_total 0 (x 0) with h0 | h0
          · rw [abs_of_nonneg h0]
          · rw [abs_of_nonpos h0, Real.cos_neg]
        have hpi : 3 < Real.pi := Real.pi_gt_three
        have hcos_le : Real.cos 1 ≤ Real.cos (x 0) := by
          rw [← hcos_abs]
          exact Real.strictAntiOn_cos.antitoneOn
            ⟨abs_nonneg (x 0), by linarith⟩ ⟨zero_le_one, by linarith⟩ hx0_le
        exact mul_le_mul_of_nonneg_right hcos_le hφ_nonneg
      · have hzero : obstacleRepulsionPotential 1 1 x = 0 := by
          by_contra hne
          have hmem := support_obstacleRepulsionPotential_subset (C_ϕ := 1) zero_lt_one hne
          rw [Metric.mem_closedBall, dist_zero_right] at hmem
          linarith
        rw [hzero, mul_zero, mul_zero]
    rw [integral_const_mul, hint_unit] at hmono
    linarith
  have hub := (isGreatest_stabilityConst_obstacleRepulsionPotential (C_ϕ := 1) zero_lt_one).2
    ⟨1, zero_le_one, rfl⟩
  have hsq_pos : 0 < 1 ^ 2 * (radialFourierTransform (obstacleRepulsionPotential 1 1) 1) ^ 2 := by
    positivity
  exact hsq_pos.trans_le hub

/-- For `C_ϕ ≠ 0` and `0 < τ`, `normalizedStabilityConst C_ϕ τ` is strictly positive. -/
theorem normalizedStabilityConst_pos {C_ϕ τ : ℝ} (hC : C_ϕ ≠ 0) (hτ : 0 < τ) :
    0 < normalizedStabilityConst C_ϕ τ := by
  rw [normalizedStabilityConst_eq_unit hC hτ]
  exact stabilityConst_obstacleRepulsionPotential_unit_pos

/-- For `C_ϕ ≠ 0` and `0 < τ`, the dimensionless bifurcation parameter `bifurcationParam μ κ C_ϕ τ`
equals `μ * κ / stabilityConst (obstacleRepulsionPotential C_ϕ τ)`. -/
theorem bifurcationParam_eq_div_stabilityConst {μ κ C_ϕ τ : ℝ} (hC : C_ϕ ≠ 0) (hτ : 0 < τ) :
    bifurcationParam μ κ C_ϕ τ = μ * κ / stabilityConst (obstacleRepulsionPotential C_ϕ τ) := by
  rw [bifurcationParam_def, normalizedStabilityConst_eq_unit hC hτ,
    ← stabilityConst_obstacleRepulsionPotential_eq hτ]

/-- For `C_ϕ ≠ 0` and `0 < τ`, `1 < bifurcationParam μ κ C_ϕ τ` holds if and only if
`normalizedStabilityConst C_ϕ τ < μ * κ / C_ϕ ^ 2`. -/
theorem one_lt_bifurcationParam_iff {μ κ C_ϕ τ : ℝ} (hC : C_ϕ ≠ 0) (hτ : 0 < τ) :
    1 < bifurcationParam μ κ C_ϕ τ ↔ normalizedStabilityConst C_ϕ τ < μ * κ / C_ϕ ^ 2 := by
  have hc0_pos : 0 < normalizedStabilityConst C_ϕ τ := normalizedStabilityConst_pos hC hτ
  have hC2_pos : 0 < C_ϕ ^ 2 := sq_pos_of_ne_zero hC
  rw [bifurcationParam_def, one_lt_div (mul_pos hC2_pos hc0_pos), lt_div_iff₀ hC2_pos, mul_comm]

/-- For `C_ϕ ≠ 0` and `0 < τ`, `1 < bifurcationParam μ κ C_ϕ τ` holds if and only if
`stabilityConst (obstacleRepulsionPotential C_ϕ τ) < μ * κ`. -/
theorem one_lt_bifurcationParam_iff_stabilityConst_lt {μ κ C_ϕ τ : ℝ}
    (hC : C_ϕ ≠ 0) (hτ : 0 < τ) :
    1 < bifurcationParam μ κ C_ϕ τ ↔
      stabilityConst (obstacleRepulsionPotential C_ϕ τ) < μ * κ := by
  have hstab_pos : 0 < stabilityConst (obstacleRepulsionPotential C_ϕ τ) := by
    rw [stabilityConst_obstacleRepulsionPotential_eq hτ]
    exact mul_pos (sq_pos_of_ne_zero hC) stabilityConst_obstacleRepulsionPotential_unit_pos
  rw [bifurcationParam_eq_div_stabilityConst hC hτ, one_lt_div hstab_pos]

end ScalingAndStabilityConst

end Papers.arxiv_2206_00329

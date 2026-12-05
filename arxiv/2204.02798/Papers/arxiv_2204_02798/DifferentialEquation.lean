module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Vanderbei, "Flat Map of a Sphere via
   Stress Minimization", arXiv:2204.02798 (v1), https://arxiv.org/abs/2204.02798. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Papers.arxiv_2204_02798.HomogeneousSeries
public import Papers.arxiv_2204_02798.StressFunctional

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Solving the Radial Euler–Lagrange Differential Equation

This module formalizes Section 4.2 of Vanderbei (`arXiv:2204.02798v1`), solving the second-order
linear boundary value problem for the optimal axisymmetric flattening profile `f(θ)` on
`[0, π / 2]`:
`sin^2(θ) f''(θ) + sin(θ) cos(θ) f'(θ) - f(θ) = sin(θ) cos(θ) - sin(θ)`,
with boundary conditions `f(0) = 0` and `f'(π / 2) = 1`, building on the homogeneous-ODE and
Laurent-series results in `Papers.arxiv_2204_02798.HomogeneousSeries`.

## Main declarations

* `Papers.arxiv_2204_02798.ggvProfile_not_ode_solution`: proof that the GGV profile `f(θ) = θ`
  fails the Euler–Lagrange equation.
* `Papers.arxiv_2204_02798.singularHomogeneousProfile_product_ode` and
  `Papers.arxiv_2204_02798.sin_mul_ode_iff`: product substitution
  `f(θ) = singularHomogeneousProfile θ * g(θ) = g(θ) / sin θ` reducing the boundary value problem
  to `sin(θ) g''(θ) - cos(θ) g'(θ) = sin(θ) cos(θ) - sin(θ)` with `g(0) = 0` and `g'(π / 2) = 1`.
* `Papers.arxiv_2204_02798.hasDerivAt_div_sin_sub_log_of_firstOrderOde` and
  `Papers.arxiv_2204_02798.eq_optimalFirstDeriv_of_firstOrderOde`: integrating factor
  `(h(θ) / sin θ)' = -sin θ / (cos θ + 1)` and uniqueness of `h(θ) = sin θ (1 + log(cos θ + 1))`.
* `Papers.arxiv_2204_02798.integral_log_cos_add_one_mul_sin_eq_neg_integral`,
  `Papers.arxiv_2204_02798.integral_log_cos_add_one_mul_sin`,
  `Papers.arxiv_2204_02798.integral_optimalFirstDeriv_eq_sin_add_log`, and
  `Papers.arxiv_2204_02798.integral_optimalFirstDeriv`: explicit `u = cos θ + 1` substitution
  and closed-form integration of `g(θ) = 2 log 2 - (cos θ + 1) log (cos θ + 1)`.
* `Papers.arxiv_2204_02798.optimalProfile`: the unique closed-form critical profile
  `f*(θ) = (2 log 2 - (cos θ + 1) log (cos θ + 1)) / sin θ` (`f*(0) = 0`), proved real-analytic
  (hence `C^∞` and admissible) on `[0, π / 2]`.
* `Papers.arxiv_2204_02798.optimalProfile_satisfies_ode` and
  `Papers.arxiv_2204_02798.eq_optimalProfile_of_satisfies_ode`: existence and uniqueness of the
  solution to the Euler–Lagrange boundary value problem.

## Source correspondence

* `MinStressFlatMap.tex` (, , Section 4.2, lines 501–797).
-/

public section

namespace Papers.arxiv_2204_02798

open Set Filter MeasureTheory intervalIntegral

/-! ### 1. GGV Non-Solution Check -/

private theorem cos_add_one_ne_zero {t : ℝ} (ht : t ∈ northernInterval) :
    Real.cos t + 1 ≠ 0 := by
  linarith [cos_nonneg_of_mem_northernInterval ht]

private theorem hasDerivAt_ggvProfile (t : ℝ) : HasDerivAt ggvProfile 1 t :=
  (hasDerivAt_id' t).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ggvProfile_def s)

/-- Evaluating the left-hand side of the Euler–Lagrange ODE on the linear GGV profile
`ggvProfile θ = θ` yields `sin θ cos θ - θ`, which differs from `sin θ cos θ - sin θ`. -/
theorem ggvProfile_ode_lhs (θ : ℝ) :
    Real.sin θ ^ 2 * deriv (deriv ggvProfile) θ +
      Real.sin θ * Real.cos θ * deriv ggvProfile θ - ggvProfile θ =
    Real.sin θ * Real.cos θ - θ := by
  have hd1 : deriv ggvProfile = fun _ ↦ (1 : ℝ) := funext fun t ↦ (hasDerivAt_ggvProfile t).deriv
  have hd2 : deriv (deriv ggvProfile) θ = 0 := by
    rw [hd1]
    exact (hasDerivAt_const θ (1 : ℝ)).deriv
  rw [hd2, hd1, ggvProfile_apply]
  ring

/-- The linear GGV profile `θ ↦ θ` does not solve the Euler–Lagrange ODE on `[0, π / 2]`. -/
theorem ggvProfile_not_ode_solution :
    ¬∀ θ ∈ northernInterval,
      Real.sin θ ^ 2 * derivWithin (derivWithin ggvProfile northernInterval) northernInterval θ +
        Real.sin θ * Real.cos θ * derivWithin ggvProfile northernInterval θ - ggvProfile θ =
      Real.sin θ * Real.cos θ - Real.sin θ := by
  intro hall
  have hpi2 := hall (Real.pi / 2) half_pi_mem_northernInterval
  have hd1 : EqOn (derivWithin ggvProfile northernInterval) (fun _ ↦ (1 : ℝ))
      northernInterval := fun t ht ↦
    (hasDerivAt_ggvProfile t).hasDerivWithinAt.derivWithin (uniqueDiffOn_northernInterval t ht)
  have hd1_pi2 : derivWithin ggvProfile northernInterval (Real.pi / 2) = 1 :=
    hd1 half_pi_mem_northernInterval
  have hd2_pi2 :
      derivWithin (derivWithin ggvProfile northernInterval) northernInterval (Real.pi / 2) = 0 := by
    rw [derivWithin_congr hd1 hd1_pi2]
    exact (hasDerivAt_const (Real.pi / 2) (1 : ℝ)).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_northernInterval _ half_pi_mem_northernInterval)
  rw [hd2_pi2, hd1_pi2, ggvProfile_apply] at hpi2
  simp only [Real.sin_pi_div_two, Real.cos_pi_div_two] at hpi2
  linarith [Real.pi_gt_three]

/-! ### 2. Product Substitution and Reduction to `g(θ) = sin θ * f(θ)` -/

/-- Substituting `f(θ) = singularHomogeneousProfile θ * g(θ) = g(θ) / sin θ` into the radial
Euler–Lagrange operator simplifies the left-hand side to
`sin(θ) g''(θ) - cos(θ) g'(θ)` on `(0, π / 2]`. -/
theorem singularHomogeneousProfile_product_ode {g : ℝ → ℝ} {θ : ℝ}
    (hθ : θ ∈ Ioc 0 (Real.pi / 2)) (hg : ContDiffAt ℝ 2 g θ) :
    Real.sin θ ^ 2 * deriv (deriv (fun t ↦ singularHomogeneousProfile t * g t)) θ +
      Real.sin θ * Real.cos θ * deriv (fun t ↦ singularHomogeneousProfile t * g t) θ -
      singularHomogeneousProfile θ * g θ =
    Real.sin θ * deriv (deriv g) θ - Real.cos θ * deriv g θ := by
  have hsin : Real.sin θ ≠ 0 :=
    sin_ne_zero_of_mem_northernInterval_of_ne_zero
      (mem_northernInterval.mpr ⟨le_of_lt hθ.1, hθ.2⟩) (ne_of_gt hθ.1)
  have hγ : ContDiffAt ℝ 2 singularHomogeneousProfile θ :=
    (contDiffAt_singularHomogeneousProfile hsin).of_le (by decide)
  have hdγ : deriv singularHomogeneousProfile θ = -Real.cos θ / Real.sin θ ^ 2 := by
    rw [funext singularHomogeneousProfile_apply]
    refine ((hasDerivAt_const θ (1 : ℝ)).div (Real.hasDerivAt_sin θ) hsin).deriv.trans ?_
    ring
  rw [product_ode_expansion hγ hg, singularHomogeneousProfile_homogeneous_ode hsin, zero_mul,
    add_zero, hdγ, singularHomogeneousProfile_apply]
  field_simp [hsin]
  ring

private theorem sin_mul_derivWithin_eq {f : ℝ → ℝ} (hf : IsAdmissibleProfile f) :
    EqOn (derivWithin (fun t ↦ Real.sin t * f t) northernInterval)
      (fun t ↦ Real.cos t * f t + Real.sin t * derivWithin f northernInterval t)
      northernInterval := fun t ht ↦
  ((Real.hasDerivAt_sin t).hasDerivWithinAt.mul
    (hf.differentiableOn t ht).hasDerivWithinAt).derivWithin (uniqueDiffOn_northernInterval t ht)

private theorem sin_mul_secondDerivWithin_eq {f : ℝ → ℝ} (hf : IsAdmissibleProfile f) {θ : ℝ}
    (hθ : θ ∈ northernInterval) :
    derivWithin (derivWithin (fun t ↦ Real.sin t * f t) northernInterval) northernInterval θ =
      -Real.sin θ * f θ + 2 * Real.cos θ * derivWithin f northernInterval θ +
        Real.sin θ * derivWithin (derivWithin f northernInterval) northernInterval θ := by
  rw [derivWithin_congr (sin_mul_derivWithin_eq hf) (sin_mul_derivWithin_eq hf hθ)]
  have h1 : HasDerivWithinAt (fun t ↦ Real.cos t * f t)
      (-Real.sin θ * f θ + Real.cos θ * derivWithin f northernInterval θ) northernInterval θ :=
    (Real.hasDerivAt_cos θ).hasDerivWithinAt.mul (hf.differentiableOn θ hθ).hasDerivWithinAt
  have h2 : HasDerivWithinAt (fun t ↦ Real.sin t * derivWithin f northernInterval t)
      (Real.cos θ * derivWithin f northernInterval θ +
        Real.sin θ * derivWithin (derivWithin f northernInterval) northernInterval θ)
      northernInterval θ :=
    (Real.hasDerivAt_sin θ).hasDerivWithinAt.mul
      (hf.differentiableOn_derivWithin θ hθ).hasDerivWithinAt
  change derivWithin ((fun t ↦ Real.cos t * f t) +
    fun t ↦ Real.sin t * derivWithin f northernInterval t) northernInterval θ = _
  rw [derivWithin_add h1.differentiableWithinAt h2.differentiableWithinAt,
    h1.derivWithin (uniqueDiffOn_northernInterval θ hθ),
    h2.derivWithin (uniqueDiffOn_northernInterval θ hθ)]
  ring

/-- For an admissible profile `f`, setting `g(θ) = sin(θ) f(θ)` reduces the second-order
Euler–Lagrange boundary value problem to
`sin(θ) g''(θ) - cos(θ) g'(θ) = sin(θ) cos(θ) - sin(θ)` with `g(0) = 0` and `g'(π / 2) = 1`. -/
theorem sin_mul_ode_iff {f : ℝ → ℝ} (hf : IsAdmissibleProfile f) :
    ((∀ θ ∈ northernInterval,
        Real.sin θ ^ 2 * derivWithin (derivWithin f northernInterval) northernInterval θ +
          Real.sin θ * Real.cos θ * derivWithin f northernInterval θ - f θ =
        Real.sin θ * Real.cos θ - Real.sin θ) ∧
      f 0 = 0 ∧
      derivWithin f northernInterval (Real.pi / 2) = 1) ↔
    ((∀ θ ∈ northernInterval,
        Real.sin θ *
            derivWithin (derivWithin (fun t ↦ Real.sin t * f t) northernInterval)
              northernInterval θ -
          Real.cos θ * derivWithin (fun t ↦ Real.sin t * f t) northernInterval θ =
        Real.sin θ * Real.cos θ - Real.sin θ) ∧
      (fun t ↦ Real.sin t * f t) 0 = 0 ∧
      derivWithin (fun t ↦ Real.sin t * f t) northernInterval (Real.pi / 2) = 1) := by
  have hid : ∀ θ ∈ northernInterval,
      Real.sin θ *
          derivWithin (derivWithin (fun t ↦ Real.sin t * f t) northernInterval)
            northernInterval θ -
        Real.cos θ * derivWithin (fun t ↦ Real.sin t * f t) northernInterval θ =
      Real.sin θ ^ 2 * derivWithin (derivWithin f northernInterval) northernInterval θ +
        Real.sin θ * Real.cos θ * derivWithin f northernInterval θ - f θ := by
    intro θ hθ
    rw [sin_mul_secondDerivWithin_eq hf hθ, sin_mul_derivWithin_eq hf hθ]
    have hcs : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    linear_combination -f θ * hcs
  have hbc_pi2 :
      derivWithin (fun t ↦ Real.sin t * f t) northernInterval (Real.pi / 2) =
        derivWithin f northernInterval (Real.pi / 2) := by
    rw [sin_mul_derivWithin_eq hf half_pi_mem_northernInterval]
    simp
  refine ⟨fun ⟨hode, hf0, hfp⟩ ↦ ⟨fun θ hθ ↦ ?_, by simp [hf0], ?_⟩,
    fun ⟨hode, _, hgp⟩ ↦ ⟨fun θ hθ ↦ ?_, hf.map_zero, ?_⟩⟩
  · rw [hid θ hθ]; exact hode θ hθ
  · rw [hbc_pi2]; exact hfp
  · rw [← hid θ hθ]; exact hode θ hθ
  · rw [← hbc_pi2]; exact hgp

/-! ### 3. Integrating Factor and Exact Integration -/

/-- First derivative `h(θ) = g'(θ) = sin(θ) (1 + log(cos θ + 1))` of `g(θ) = sin(θ) f*(θ)`. -/
noncomputable def optimalFirstDeriv (θ : ℝ) : ℝ :=
  Real.sin θ * (1 + Real.log (Real.cos θ + 1))

theorem optimalFirstDeriv_def (θ : ℝ) :
    optimalFirstDeriv θ = Real.sin θ * (1 + Real.log (Real.cos θ + 1)) := by
  unfold optimalFirstDeriv; rfl

@[simp, grind =]
theorem optimalFirstDeriv_apply (θ : ℝ) :
    optimalFirstDeriv θ = Real.sin θ * (1 + Real.log (Real.cos θ + 1)) :=
  optimalFirstDeriv_def θ

theorem optimalFirstDeriv_half_pi : optimalFirstDeriv (Real.pi / 2) = 1 := by
  simp

/-- Integrated auxiliary function `g(θ) = 2 log 2 - (cos θ + 1) log (cos θ + 1)`. -/
noncomputable def optimalAuxG (θ : ℝ) : ℝ :=
  2 * Real.log 2 - (Real.cos θ + 1) * Real.log (Real.cos θ + 1)

theorem optimalAuxG_def (θ : ℝ) :
    optimalAuxG θ = 2 * Real.log 2 - (Real.cos θ + 1) * Real.log (Real.cos θ + 1) := by
  unfold optimalAuxG; rfl

@[simp, grind =]
theorem optimalAuxG_apply (θ : ℝ) :
    optimalAuxG θ = 2 * Real.log 2 - (Real.cos θ + 1) * Real.log (Real.cos θ + 1) :=
  optimalAuxG_def θ

theorem optimalAuxG_zero : optimalAuxG 0 = 0 := by
  rw [optimalAuxG_def, Real.cos_zero]
  norm_num

/-- Derivative of `optimalAuxG` wherever `cos θ + 1 ≠ 0`. -/
theorem hasDerivAt_optimalAuxG (θ : ℝ) (hθ : Real.cos θ + 1 ≠ 0) :
    HasDerivAt optimalAuxG (optimalFirstDeriv θ) θ := by
  have hu : HasDerivAt (fun t ↦ Real.cos t + 1) (-Real.sin θ) θ :=
    (Real.hasDerivAt_cos θ).add_const 1
  have hprod := hu.mul (hu.log hθ)
  refine ((hasDerivAt_const θ (2 * Real.log 2)).sub hprod).congr_deriv ?_
  rw [optimalFirstDeriv_def]
  field_simp [hθ]
  ring

/-- Derivative of `optimalFirstDeriv` wherever `cos θ + 1 ≠ 0`. -/
theorem hasDerivAt_optimalFirstDeriv (θ : ℝ) (hθ : Real.cos θ + 1 ≠ 0) :
    HasDerivAt optimalFirstDeriv
      (Real.cos θ * (1 + Real.log (Real.cos θ + 1)) - Real.sin θ ^ 2 / (Real.cos θ + 1)) θ := by
  have hlog : HasDerivAt (fun t ↦ 1 + Real.log (Real.cos t + 1))
      (-Real.sin θ / (Real.cos θ + 1)) θ :=
    (((Real.hasDerivAt_cos θ).add_const 1).log hθ).const_add 1
  refine ((Real.hasDerivAt_sin θ).mul hlog).congr_deriv ?_
  ring

/-- Integrating-factor step for the first-order ODE
`sin(θ) h'(θ) - cos(θ) h(θ) = sin(θ) cos(θ) - sin(θ)`: on `(0, π / 2]`,
`(h(θ) / sin θ)' = -sin θ / (cos θ + 1) = (log (cos θ + 1))'`. -/
theorem hasDerivAt_div_sin_sub_log_of_firstOrderOde {h : ℝ → ℝ} {h' θ : ℝ}
    (hθ : θ ∈ Ioc 0 (Real.pi / 2)) (hh : HasDerivAt h h' θ)
    (hode : Real.sin θ * h' - Real.cos θ * h θ = Real.sin θ * Real.cos θ - Real.sin θ) :
    HasDerivAt (fun t ↦ h t / Real.sin t) (-Real.sin θ / (Real.cos θ + 1)) θ ∧
      HasDerivAt (fun t ↦ h t / Real.sin t - Real.log (Real.cos t + 1)) 0 θ := by
  have hmem : θ ∈ northernInterval := mem_northernInterval.mpr ⟨le_of_lt hθ.1, hθ.2⟩
  have hsin : Real.sin θ ≠ 0 :=
    sin_ne_zero_of_mem_northernInterval_of_ne_zero hmem (ne_of_gt hθ.1)
  have hcos : Real.cos θ + 1 ≠ 0 := cos_add_one_ne_zero hmem
  have hdiv : HasDerivAt (fun t ↦ h t / Real.sin t) (-Real.sin θ / (Real.cos θ + 1)) θ := by
    refine (hh.div (Real.hasDerivAt_sin θ) hsin).congr_deriv ?_
    have hcs : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    field_simp [hsin, hcos]
    linear_combination (Real.cos θ + 1) * hode + Real.sin θ * hcs
  have hlog : HasDerivAt (fun t ↦ Real.log (Real.cos t + 1)) (-Real.sin θ / (Real.cos θ + 1)) θ :=
    ((Real.hasDerivAt_cos θ).add_const (1 : ℝ)).log hcos
  exact ⟨hdiv, (hdiv.sub hlog).congr_deriv (sub_self _)⟩

/-- Uniqueness for the first-order ODE on `[0, π / 2]`: any continuous function on `[0, π / 2]`
that is differentiable on `[0, π / 2]`, satisfies
`sin(θ) h'(θ) - cos(θ) h(θ) = sin(θ) cos(θ) - sin(θ)` on `[0, π / 2]`, and satisfies
`h(π / 2) = 1` equals `optimalFirstDeriv` on `[0, π / 2]`. -/
theorem eq_optimalFirstDeriv_of_firstOrderOde {h : ℝ → ℝ}
    (hh_cont : ContinuousOn h northernInterval)
    (hh_diff : DifferentiableOn ℝ h northernInterval)
    (hh_ode : ∀ θ ∈ northernInterval,
      Real.sin θ * derivWithin h northernInterval θ - Real.cos θ * h θ =
        Real.sin θ * Real.cos θ - Real.sin θ)
    (hh_pi2 : h (Real.pi / 2) = 1) :
    EqOn h optimalFirstDeriv northernInterval := by
  let F : ℝ → ℝ := fun t ↦ h t / Real.sin t - Real.log (Real.cos t + 1)
  have hsin_ne : ∀ t ∈ Ioc (0 : ℝ) (Real.pi / 2), Real.sin t ≠ 0 := fun t ht ↦
    sin_ne_zero_of_mem_northernInterval_of_ne_zero
      (mem_northernInterval.mpr ⟨le_of_lt ht.1, ht.2⟩) (ne_of_gt ht.1)
  have hcos_ne : ∀ t ∈ Ioc (0 : ℝ) (Real.pi / 2), Real.cos t + 1 ≠ 0 := fun t ht ↦
    cos_add_one_ne_zero (mem_northernInterval.mpr ⟨le_of_lt ht.1, ht.2⟩)
  have hF_deriv : ∀ t ∈ Ioo (0 : ℝ) (Real.pi / 2), HasDerivAt F 0 t := by
    intro t ht
    have hnhds : northernInterval ∈ nhds t := by
      rw [northernInterval_def]; exact Icc_mem_nhds ht.1 ht.2
    have ht_mem : t ∈ northernInterval := mem_northernInterval.mpr ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    have hh_at : HasDerivAt h (deriv h t) t :=
      ((hh_diff t ht_mem).differentiableAt hnhds).hasDerivAt
    have hode_t : Real.sin t * deriv h t - Real.cos t * h t =
        Real.sin t * Real.cos t - Real.sin t := by
      rw [← derivWithin_of_mem_nhds hnhds]
      exact hh_ode t ht_mem
    exact (hasDerivAt_div_sin_sub_log_of_firstOrderOde ⟨ht.1, le_of_lt ht.2⟩ hh_at hode_t).2
  have hsub_ni : Ioc (0 : ℝ) (Real.pi / 2) ⊆ northernInterval := by
    rw [northernInterval_def]; exact Ioc_subset_Icc_self
  have hF_cont_ioc : ContinuousOn F (Ioc (0 : ℝ) (Real.pi / 2)) :=
    ((hh_cont.mono hsub_ni).div Real.continuous_sin.continuousOn hsin_ne).sub
      ((Real.continuous_cos.continuousOn.add continuousOn_const).log hcos_ne)
  have hmid : Real.pi / 4 ∈ Ioo (0 : ℝ) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hF_eq_mid : EqOn F (fun _ ↦ F (Real.pi / 4)) (Ioc (0 : ℝ) (Real.pi / 2)) := by
    have hioo_eq : EqOn F (fun _ ↦ F (Real.pi / 4)) (Ioo (0 : ℝ) (Real.pi / 2)) := fun t ht ↦
      (convex_Ioo (0 : ℝ) (Real.pi / 2)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
        (fun s hs ↦ (hF_deriv s hs).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by
          have hd0 : derivWithin F (Ioo 0 (Real.pi / 2)) s = 0 :=
            (hF_deriv s hs).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ioo 0 (Real.pi / 2) s hs)
          ext
          simp only [fderivWithin_derivWithin, hd0, zero_apply])
        ht hmid
    have hclos : Ioc (0 : ℝ) (Real.pi / 2) ⊆ closure (Ioo (0 : ℝ) (Real.pi / 2)) := by
      rw [closure_Ioo (ne_of_lt zero_lt_half_pi)]; exact Ioc_subset_Icc_self
    exact hioo_eq.of_subset_closure hF_cont_ioc continuousOn_const Ioo_subset_Ioc_self hclos
  have hsub_eq : EqOn h optimalFirstDeriv (Ioc (0 : ℝ) (Real.pi / 2)) := by
    intro t ht
    have hFt : F t = 1 := by
      rw [hF_eq_mid ht, ← hF_eq_mid ⟨zero_lt_half_pi, le_rfl⟩]
      simp [F, hh_pi2]
    have hdiv_eq : h t / Real.sin t = 1 + Real.log (Real.cos t + 1) := by
      dsimp only [F] at hFt; linarith
    rw [optimalFirstDeriv_def, ← hdiv_eq, mul_div_cancel₀ _ (hsin_ne t ht)]
  have hopt_cont : ContinuousOn optimalFirstDeriv northernInterval := fun t ht ↦
    (hasDerivAt_optimalFirstDeriv t (cos_add_one_ne_zero ht)).continuousAt.continuousWithinAt
  have hclos_ni : northernInterval ⊆ closure (Ioc (0 : ℝ) (Real.pi / 2)) := by
    rw [closure_Ioc (ne_of_lt zero_lt_half_pi), northernInterval_def]
  exact hsub_eq.of_subset_closure hh_cont hopt_cont hsub_ni hclos_ni

/-- Change of variables `u = cos(t) + 1` (`du = -sin(t) dt`):
`∫_0^θ log(cos t + 1) sin t dt = -∫_2^{cos θ + 1} log u du` on `[0, π / 2]`. -/
theorem integral_log_cos_add_one_mul_sin_eq_neg_integral (θ : ℝ) (hθ : θ ∈ northernInterval) :
    ∫ t in (0 : ℝ)..θ, Real.log (Real.cos t + 1) * Real.sin t =
      -∫ u in (2 : ℝ)..(Real.cos θ + 1), Real.log u := by
  rcases mem_northernInterval.mp hθ with ⟨hlo, hhi⟩
  have hcont_log : ContinuousOn Real.log ((fun s ↦ Real.cos s + 1) '' uIcc (0 : ℝ) θ) := by
    refine Real.continuousOn_log.mono ?_
    rintro u ⟨t, ht, rfl⟩
    rw [uIcc_of_le hlo] at ht
    exact cos_add_one_ne_zero (mem_northernInterval.mpr ⟨ht.1, le_trans ht.2 hhi⟩)
  have hcomp := intervalIntegral.integral_comp_mul_deriv'
    (fun t _ ↦ (Real.hasDerivAt_cos t).add_const (1 : ℝ))
    Real.continuous_sin.neg.continuousOn hcont_log
  have hcos0 : Real.cos 0 + 1 = 2 := by norm_num
  have hfun : (fun t ↦ (Real.log ∘ fun s ↦ Real.cos s + 1) t * -Real.sin t) =
      fun t ↦ -(Real.log (Real.cos t + 1) * Real.sin t) := by
    ext t; simp only [Function.comp_apply]; ring
  rw [hcos0, hfun, intervalIntegral.integral_neg] at hcomp
  exact neg_eq_iff_eq_neg.mp hcomp

/-- Exact antiderivative evaluation on `[0, π / 2]`:
`∫_0^θ log(cos t + 1) sin t dt = -(cos θ + 1) log(cos θ + 1) + cos θ - 1 + 2 log 2`. -/
theorem integral_log_cos_add_one_mul_sin (θ : ℝ) (hθ : θ ∈ northernInterval) :
    ∫ t in (0 : ℝ)..θ, Real.log (Real.cos t + 1) * Real.sin t =
      -(Real.cos θ + 1) * Real.log (Real.cos θ + 1) + Real.cos θ - 1 + 2 * Real.log 2 := by
  rw [integral_log_cos_add_one_mul_sin_eq_neg_integral θ hθ, integral_log]
  ring

/-- Splitting `optimalFirstDeriv t = sin t + log(cos t + 1) sin t` under the integral on
`[0, π / 2]`. -/
theorem integral_optimalFirstDeriv_eq_sin_add_log (θ : ℝ) (hθ : θ ∈ northernInterval) :
    ∫ t in (0 : ℝ)..θ, optimalFirstDeriv t =
      (-Real.cos θ + 1) + ∫ t in (0 : ℝ)..θ, Real.log (Real.cos t + 1) * Real.sin t := by
  rcases mem_northernInterval.mp hθ with ⟨hlo, hhi⟩
  have hsplit : optimalFirstDeriv =
      fun t ↦ Real.sin t + Real.log (Real.cos t + 1) * Real.sin t := by
    ext t; rw [optimalFirstDeriv_def]; ring
  have hcont_log : ContinuousOn (fun t ↦ Real.log (Real.cos t + 1) * Real.sin t) (uIcc 0 θ) := by
    refine ContinuousOn.mul ?_ Real.continuous_sin.continuousOn
    refine (Real.continuous_cos.continuousOn.add continuousOn_const).log fun t ht ↦ ?_
    rw [uIcc_of_le hlo] at ht
    exact cos_add_one_ne_zero (mem_northernInterval.mpr ⟨ht.1, le_trans ht.2 hhi⟩)
  rw [hsplit, intervalIntegral.integral_add (Real.continuous_sin.intervalIntegrable 0 θ)
    hcont_log.intervalIntegrable, integral_sin, Real.cos_zero]
  ring

/-- Exact integration `∫_0^θ optimalFirstDeriv t dt = optimalAuxG θ` on `[0, π / 2]`. -/
theorem integral_optimalFirstDeriv (θ : ℝ) (hθ : θ ∈ northernInterval) :
    ∫ t in (0 : ℝ)..θ, optimalFirstDeriv t = optimalAuxG θ := by
  rw [integral_optimalFirstDeriv_eq_sin_add_log θ hθ,
    integral_log_cos_add_one_mul_sin θ hθ, optimalAuxG_def]
  ring

/-! ### 4. Optimal Radial Profile, Analyticity, Smoothness & Uniqueness -/

/-- Optimal minimal-stress radial profile
`f*(θ) = (2 log 2 - (cos θ + 1) log (cos θ + 1)) / sin θ`, extended continuously by `f*(0) = 0`. -/
noncomputable def optimalProfile (θ : ℝ) : ℝ :=
  if θ = 0 then 0 else optimalAuxG θ / Real.sin θ

theorem optimalProfile_def (θ : ℝ) :
    optimalProfile θ =
      if θ = 0 then 0
      else (2 * Real.log 2 - (Real.cos θ + 1) * Real.log (Real.cos θ + 1)) / Real.sin θ := by
  unfold optimalProfile optimalAuxG; rfl

@[simp, grind =]
theorem optimalProfile_zero : optimalProfile 0 = 0 := by
  simp [optimalProfile_def]

theorem optimalProfile_of_ne_zero {θ : ℝ} (hθ : θ ≠ 0) :
    optimalProfile θ = optimalAuxG θ / Real.sin θ := by
  simp [optimalProfile_def, hθ]

theorem optimalProfile_mul_sin {θ : ℝ} (hθ : θ ∈ northernInterval) :
    optimalProfile θ * Real.sin θ = optimalAuxG θ := by
  by_cases h0 : θ = 0
  · subst h0; rw [optimalProfile_zero, zero_mul, optimalAuxG_zero]
  · rw [optimalProfile_of_ne_zero h0,
      div_mul_cancel₀ _ (sin_ne_zero_of_mem_northernInterval_of_ne_zero hθ h0)]

private theorem analyticAt_optimalAuxG {t : ℝ} (hcos : 0 < Real.cos t + 1) :
    AnalyticAt ℝ optimalAuxG t := by
  have hcos1 : AnalyticAt ℝ (fun s ↦ Real.cos s + 1) t :=
    (Real.analyticAt_cos (x := t)).add (analyticAt_const (v := (1 : ℝ)))
  have hcomp : AnalyticAt ℝ (fun s ↦ Real.log (Real.cos s + 1)) t :=
    (analyticAt_log hcos).comp (g := Real.log) (f := fun s ↦ Real.cos s + 1) hcos1
  exact ((analyticAt_const (v := 2 * Real.log 2)).sub (hcos1.mul hcomp)).congr
    (Eventually.of_forall fun _ ↦ rfl)

/-- On `(-π / 2, π / 2)`, `optimalProfile` equals the quotient of analytic divided differences
`dslope optimalAuxG 0 θ / dslope Real.sin 0 θ` and is therefore real-analytic. -/
theorem analyticAt_optimalProfile {θ : ℝ} (hθ : θ ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) :
    AnalyticAt ℝ optimalProfile θ := by
  have heq : EqOn optimalProfile (fun t ↦ dslope optimalAuxG 0 t / dslope Real.sin 0 t)
      (Ioo (-Real.pi / 2) (Real.pi / 2)) := by
    intro t _
    by_cases h0 : t = 0
    · subst h0
      have hd0 : deriv optimalAuxG 0 = 0 := by
        simpa [optimalFirstDeriv_def] using (hasDerivAt_optimalAuxG 0 (by norm_num)).deriv
      simp [optimalProfile_zero, dslope_same, hd0, (Real.hasDerivAt_sin 0).deriv]
    · dsimp only
      rw [optimalProfile_of_ne_zero h0, dslope_of_ne _ h0, dslope_of_ne _ h0,
        slope_def_field, slope_def_field, optimalAuxG_zero, Real.sin_zero, sub_zero, sub_zero,
        sub_zero, div_div_div_cancel_right₀ h0]
  have haux_an : AnalyticAt ℝ optimalAuxG θ := by
    have hθ' := hθ
    rw [neg_div] at hθ'
    exact analyticAt_optimalAuxG (by linarith [Real.cos_pos_of_mem_Ioo hθ'])
  have hden_ne : dslope Real.sin 0 θ ≠ 0 := by
    by_cases h0 : θ = 0
    · subst h0; simp [dslope_same, (Real.hasDerivAt_sin 0).deriv]
    · rw [dslope_of_ne _ h0, slope_def_field, Real.sin_zero, sub_zero, sub_zero]
      rcases hθ with ⟨hlo, hhi⟩
      have hsin_ne : Real.sin θ ≠ 0 := by
        rcases lt_or_gt_of_ne h0 with hlt | hgt
        · exact ne_of_lt (Real.sin_neg_of_neg_of_neg_pi_lt hlt (by linarith [Real.pi_pos]))
        · exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hgt (by linarith [Real.pi_pos]))
      exact div_ne_zero hsin_ne h0
  have hquot : AnalyticAt ℝ (fun t ↦ dslope optimalAuxG 0 t / dslope Real.sin 0 t) θ :=
    (haux_an.dslope 0).div (Real.analyticAt_sin.dslope 0) hden_ne
  exact hquot.congr (EventuallyEq.symm (eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hθ) heq))

/-- `optimalProfile` is `C^∞` on `[0, π / 2]`. -/
theorem contDiffOn_top_optimalProfile : ContDiffOn ℝ ⊤ optimalProfile northernInterval := by
  intro θ hθ
  rcases mem_northernInterval.mp hθ with ⟨hlo, hhi⟩
  rcases lt_or_eq_of_le hhi with hlt | rfl
  · exact (analyticAt_optimalProfile ⟨by linarith [Real.pi_pos], hlt⟩).contDiffAt.contDiffWithinAt
  · have haux : AnalyticAt ℝ optimalAuxG (Real.pi / 2) := analyticAt_optimalAuxG (by simp)
    have hdiv : ContDiffAt ℝ ⊤ (fun t ↦ optimalAuxG t / Real.sin t) (Real.pi / 2) :=
      haux.contDiffAt.div Real.analyticAt_sin.contDiffAt (by simp)
    have hev : optimalProfile =ᶠ[nhds (Real.pi / 2)] fun t ↦ optimalAuxG t / Real.sin t := by
      filter_upwards [isOpen_Ioi.mem_nhds zero_lt_half_pi] with t ht
      exact optimalProfile_of_ne_zero (ne_of_gt ht)
    exact (hdiv.congr_of_eventuallyEq hev).contDiffWithinAt

/-- `optimalProfile` is `C^2` on `[0, π / 2]`. -/
theorem contDiffOn_optimalProfile : ContDiffOn ℝ 2 optimalProfile northernInterval :=
  contDiffOn_top_optimalProfile.of_le (by decide)

/-- `optimalProfile` belongs to the admissible class `IsAdmissibleProfile`. -/
theorem isAdmissibleProfile_optimalProfile : IsAdmissibleProfile optimalProfile :=
  (isAdmissibleProfile_def _).mpr ⟨contDiffOn_optimalProfile, optimalProfile_zero⟩

/-- Derivative of `optimalProfile` at the north pole `θ = 0` is `(1 + log 2) / 2`. -/
theorem hasDerivAt_optimalProfile_zero :
    HasDerivAt optimalProfile ((1 + Real.log 2) / 2) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  let G : ℝ → ℝ := fun u ↦ 2 * Real.log 2 - u * Real.log u
  have hG2 : G 2 = 0 := by simp [G]
  have hdG2 : HasDerivAt G (-(1 + Real.log 2)) 2 := by
    have h1 : HasDerivAt (fun u : ℝ ↦ u * Real.log u) (1 * Real.log 2 + 2 * (2 : ℝ)⁻¹) 2 :=
      (hasDerivAt_id (2 : ℝ)).mul (Real.hasDerivAt_log (by norm_num))
    refine ((hasDerivAt_const (2 : ℝ) (2 * Real.log 2)).sub h1).congr_deriv ?_
    field_simp
    ring
  have hdslopeG : Tendsto (fun θ ↦ dslope G 2 (Real.cos θ + 1))
      (nhdsWithin 0 {0}ᶜ) (nhds (-(1 + Real.log 2))) := by
    have hcont : ContinuousAt (dslope G 2) 2 := continuousAt_dslope_same.mpr hdG2.differentiableAt
    have hval : dslope G 2 2 = -(1 + Real.log 2) := by rw [dslope_same, hdG2.deriv]
    have hcos_tend : Tendsto (fun θ ↦ Real.cos θ + 1) (nhdsWithin 0 {0}ᶜ) (nhds 2) := by
      have h0 : ContinuousAt (fun θ ↦ Real.cos θ + 1) 0 :=
        Real.continuous_cos.continuousAt.add continuousAt_const
      have h0' := h0.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      simp only [Real.cos_zero] at h0'
      norm_num at h0'
      exact h0'
    exact hval ▸ hcont.tendsto.comp hcos_tend
  have hsin_half : Tendsto (fun θ : ℝ ↦ (θ / 2)⁻¹ * Real.sin (θ / 2))
      (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
    have h0 := (Real.hasDerivAt_sin 0).tendsto_slope_zero
    simp only [zero_add, Real.sin_zero, sub_zero, smul_eq_mul, Real.cos_zero] at h0
    have hmap : Tendsto (fun θ : ℝ ↦ θ / 2) (nhdsWithin 0 {0}ᶜ) (nhdsWithin 0 {0}ᶜ) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : ContinuousAt (fun θ : ℝ ↦ θ / 2) 0 := continuousAt_id.div_const 2
        simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      · filter_upwards [self_mem_nhdsWithin] with θ (hθ : θ ≠ 0)
        exact div_ne_zero hθ two_ne_zero
    exact h0.comp hmap
  have hcos_quad : Tendsto (fun θ : ℝ ↦ (Real.cos θ - 1) / θ ^ 2)
      (nhdsWithin 0 {0}ᶜ) (nhds (-(1 / 2 : ℝ))) := by
    have hlim : Tendsto (fun θ : ℝ ↦ -(1 / 2 : ℝ) * ((θ / 2)⁻¹ * Real.sin (θ / 2)) ^ 2)
        (nhdsWithin 0 {0}ᶜ) (nhds (-(1 / 2 : ℝ))) := by
      simpa using (tendsto_const_nhds (x := -(1 / 2 : ℝ))).mul (hsin_half.pow 2)
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with θ (hθ : θ ≠ 0)
    have hcos2 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h := Real.cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h
      linarith [Real.sin_sq_add_cos_sq (θ / 2)]
    rw [hcos2]
    field_simp [hθ]
    ring
  have hsin_lin : Tendsto (fun θ : ℝ ↦ θ⁻¹ * Real.sin θ) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
    simpa [zero_add, Real.sin_zero, sub_zero, smul_eq_mul] using
      (Real.hasDerivAt_sin 0).tendsto_slope_zero
  have hcomb := (hdslopeG.mul hcos_quad).div hsin_lin one_ne_zero
  rw [show -(1 + Real.log 2) * -(1 / 2 : ℝ) / 1 = (1 + Real.log 2) / 2 by ring] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with θ (hθ : θ ≠ 0)
  simp only [zero_add, optimalProfile_zero, sub_zero, smul_eq_mul]
  rw [optimalProfile_of_ne_zero hθ]
  have hG_eq : optimalAuxG θ = (Real.cos θ - 1) * dslope G 2 (Real.cos θ + 1) := by
    have hsub := sub_smul_dslope_of_zero (f := G) hG2 (Real.cos θ + 1)
    simp only [smul_eq_mul] at hsub
    simpa [G, optimalAuxG_def] using (show (Real.cos θ - 1) * dslope G 2 (Real.cos θ + 1) =
      G (Real.cos θ + 1) by linarith).symm
  dsimp only [Pi.div_apply]
  rw [hG_eq]
  field_simp [hθ]

theorem derivWithin_optimalProfile_zero :
    derivWithin optimalProfile northernInterval 0 = (1 + Real.log 2) / 2 :=
  hasDerivAt_optimalProfile_zero.hasDerivWithinAt.derivWithin
    (uniqueDiffOn_northernInterval 0 zero_mem_northernInterval)

/-- Equator radius `f*(π / 2) = 2 log 2`. -/
theorem optimalProfile_half_pi : optimalProfile (Real.pi / 2) = 2 * Real.log 2 := by
  rw [optimalProfile_of_ne_zero (ne_of_gt zero_lt_half_pi)]
  simp

/-- `optimalProfile` satisfies the Euler–Lagrange ODE and both boundary conditions on
`northernInterval`. -/
theorem optimalProfile_satisfies_ode :
    (∀ θ ∈ northernInterval,
      Real.sin θ ^ 2 *
          derivWithin (derivWithin optimalProfile northernInterval) northernInterval θ +
        Real.sin θ * Real.cos θ * derivWithin optimalProfile northernInterval θ -
        optimalProfile θ =
      Real.sin θ * Real.cos θ - Real.sin θ) ∧
    optimalProfile 0 = 0 ∧
    derivWithin optimalProfile northernInterval (Real.pi / 2) = 1 := by
  rw [sin_mul_ode_iff isAdmissibleProfile_optimalProfile]
  have hg_eq : EqOn (fun t ↦ Real.sin t * optimalProfile t) optimalAuxG northernInterval :=
    fun t ht ↦ by dsimp only; rw [mul_comm]; exact optimalProfile_mul_sin ht
  have hg'_eq : EqOn (derivWithin (fun t ↦ Real.sin t * optimalProfile t) northernInterval)
      optimalFirstDeriv northernInterval := fun t ht ↦ by
    rw [derivWithin_congr hg_eq (hg_eq ht)]
    exact (hasDerivAt_optimalAuxG t (cos_add_one_ne_zero ht)).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_northernInterval t ht)
  refine ⟨fun θ hθ ↦ ?_, by simp, ?_⟩
  · rw [derivWithin_congr hg'_eq (hg'_eq hθ), hg'_eq hθ]
    have hd2 :=
      (hasDerivAt_optimalFirstDeriv θ (cos_add_one_ne_zero hθ)).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_northernInterval θ hθ)
    rw [hd2, optimalFirstDeriv_def]
    have hc : Real.cos θ + 1 ≠ 0 := cos_add_one_ne_zero hθ
    have hcs : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    field_simp [hc]
    linear_combination -Real.sin θ * hcs
  · rw [hg'_eq half_pi_mem_northernInterval, optimalFirstDeriv_half_pi]

theorem derivWithin_optimalProfile_half_pi :
    derivWithin optimalProfile northernInterval (Real.pi / 2) = 1 :=
  optimalProfile_satisfies_ode.2.2

/-- Uniqueness: any admissible `C^2` profile satisfying the Euler–Lagrange ODE and boundary
conditions on `[0, π / 2]` agrees identically with `optimalProfile` on `[0, π / 2]`. -/
theorem eq_optimalProfile_of_satisfies_ode {f : ℝ → ℝ} (hf : IsAdmissibleProfile f)
    (hode : ∀ θ ∈ northernInterval,
      Real.sin θ ^ 2 * derivWithin (derivWithin f northernInterval) northernInterval θ +
        Real.sin θ * Real.cos θ * derivWithin f northernInterval θ - f θ =
      Real.sin θ * Real.cos θ - Real.sin θ)
    (hbc : derivWithin f northernInterval (Real.pi / 2) = 1) :
    ∀ θ ∈ northernInterval, f θ = optimalProfile θ := by
  have hg_bvp := (sin_mul_ode_iff hf).mp ⟨hode, hf.map_zero, hbc⟩
  rcases hg_bvp with ⟨hg_ode, hg0, hg_pi2⟩
  let g : ℝ → ℝ := fun t ↦ Real.sin t * f t
  let h : ℝ → ℝ := derivWithin g northernInterval
  have hsin_c2 : ContDiff ℝ 2 Real.sin :=
    contDiff_iff_contDiffAt.mpr fun _ ↦ Real.analyticAt_sin.contDiffAt
  have hg_adm : IsAdmissibleProfile g :=
    (isAdmissibleProfile_def g).mpr ⟨hsin_c2.contDiffOn.mul hf.contDiffOn, hg0⟩
  have hh_eq : EqOn h optimalFirstDeriv northernInterval :=
    eq_optimalFirstDeriv_of_firstOrderOde hg_adm.continuousOn_derivWithin
      hg_adm.differentiableOn_derivWithin hg_ode hg_pi2
  have hg_eq : EqOn g optimalAuxG northernInterval := by
    have hconv : Convex ℝ northernInterval := by
      rw [northernInterval_def]; exact convex_Icc 0 (Real.pi / 2)
    have hdiff_on : DifferentiableOn ℝ (fun u ↦ g u - optimalAuxG u) northernInterval :=
      hg_adm.differentiableOn.sub fun t ht ↦
        (hasDerivAt_optimalAuxG t (cos_add_one_ne_zero ht)).differentiableAt.differentiableWithinAt
    intro t ht
    have hconst := hconv.is_const_of_fderivWithin_eq_zero hdiff_on (fun s hs ↦ by
      have hd : HasDerivWithinAt (fun u ↦ g u - optimalAuxG u)
          (h s - optimalFirstDeriv s) northernInterval s :=
        (hg_adm.differentiableOn s hs).hasDerivWithinAt.sub
          (hasDerivAt_optimalAuxG s (cos_add_one_ne_zero hs)).hasDerivWithinAt
      have hd0 : derivWithin (fun u ↦ g u - optimalAuxG u) northernInterval s = 0 := by
        rw [hd.derivWithin (uniqueDiffOn_northernInterval s hs), hh_eq hs, sub_self]
      ext
      simp only [fderivWithin_derivWithin, hd0, zero_apply]) ht zero_mem_northernInterval
    simp only [g, hf.map_zero, mul_zero, optimalAuxG_zero, sub_self, sub_eq_zero] at hconst
    exact hconst
  intro θ hθ
  by_cases h0 : θ = 0
  · subst h0; rw [hf.map_zero, optimalProfile_zero]
  · have hsin_ne : Real.sin θ ≠ 0 := sin_ne_zero_of_mem_northernInterval_of_ne_zero hθ h0
    have h1 : Real.sin θ * f θ = optimalAuxG θ := hg_eq hθ
    have h2 : Real.sin θ * optimalProfile θ = optimalAuxG θ := by
      rw [mul_comm]; exact optimalProfile_mul_sin hθ
    exact mul_left_cancel₀ hsin_ne (h1.trans h2.symm)

end Papers.arxiv_2204_02798

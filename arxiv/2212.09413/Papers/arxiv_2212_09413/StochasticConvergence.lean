/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quoc Tran-Dinh, Marten van Dijk, "Gradient
   Descent-Type Methods: Background and Simple Unified Convergence Analysis", arXiv:2212.09413,
   https://arxiv.org/abs/2212.09413. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_09413.Defs
public import Papers.arxiv_2212_09413.DeterministicConvergence
public import Papers.arxiv_2212_09413.MinibatchCondExp
public import PaperLib.Optimization.FirstOrder.AdaptiveStepsize
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Stochastic Convergence Analysis for SGD (Sections 3.3(a)–(c))

Formalization of the unified conditional-expectation recursive framework and the convergence rates
of nonsmooth convex SGD (constant and diminishing stepsizes) and smooth nonconvex SGD from
Sections 3.3(a)–(c) of Tran-Dinh and van Dijk, *Gradient Descent-Type Methods -- Background and
Simple Unified Convergence Analysis* (`arXiv:2212.09413`).

## Main declarations

- **Unified stochastic recursive framework (Section 3.3(a))**:
  `stochRecursiveEst_total_expectation_step`, `stochRecursiveEst_telescope`,
  `stochRecursiveEst_avg_rate`.
- **Trajectory measurability, `L²`, and regularity helpers**: `sgdIter_stronglyMeasurable`,
  `sgdIter_sub_memLp`, `sgdIter_memLp`, `continuous_of_hasLipschitzGrad`.
- **Nonsmooth convex SGD (Section 3.3(b))**: `sgd_nonsmooth_convex_isStochRecursiveEst`,
  `sgd_nonsmooth_convex_avg_rate`, `sgd_nonsmooth_convex_const_stepsize`, `sum_inv_sqrt_ge`,
  `sum_inv_succ_le_one_add_log`, `sgd_nonsmooth_convex_diminishing_stepsize`.
- **Smooth nonconvex SGD (Section 3.3(c))**: `sgd_smooth_nonconvex_isStochRecursiveEst`,
  `sgd_smooth_nonconvex_avg_rate`.

## Source correspondence

Corresponds to Sections 3.3(a)–(c) (`\eqref{eq:recursive_est2}`, `\eqref{eq:sgd_rates}`,
`\eqref{eq:sgd_rates2}`, `\eqref{eq:sgd_bound3}`, lines 811–908) of
`main.tex` (`arXiv:2212.09413`).
-/

public section

noncomputable section

open BigOperators Finset MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace ENNReal

namespace Papers.arxiv_2212_09413

/-! ### 1. Unified stochastic recursive framework (Section 3.3(a), lines 815–836) -/

section UnifiedStochasticFramework

/-- Total-expectation step for `IsStochRecursiveEst` (line 824): if
`ω t = ξ t / ξ (t + 1)` with `ξ t > 0` and `∫ E_err t ≤ (θ t)^2 * M^2`, then
`ξ (t + 1) * ∫ D (t + 1) + ξ (t + 1) * ∫ Δ t ≤ ξ t * ∫ D t + ξ (t + 1) * (θ t)^2 * M^2`. -/
theorem stochRecursiveEst_total_expectation_step {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {D Δ E_err : ℕ → Ω → ℝ} {ω ξ θ : ℕ → ℝ} {M : ℝ}
    (hrec : IsStochRecursiveEst μ ℱ D Δ ω E_err)
    (hD_int : ∀ t, Integrable (D t) μ) (hΔ_int : ∀ t, Integrable (Δ t) μ)
    (hE_int : ∀ t, Integrable (E_err t) μ)
    (hξ : ∀ t, 0 < ξ t) (hω : ∀ t, ω t = ξ t / ξ (t + 1))
    (hE_bd : ∀ t, ∫ a, E_err t a ∂μ ≤ (θ t) ^ 2 * M ^ 2) (t : ℕ) :
    ξ (t + 1) * ∫ a, D (t + 1) a ∂μ + ξ (t + 1) * ∫ a, Δ t a ∂μ ≤
      ξ t * ∫ a, D t a ∂μ + ξ (t + 1) * (θ t) ^ 2 * M ^ 2 := by
  have hstep := isStochRecursiveEst_iff.mp hrec t
  have hint := integral_mono_ae (integrable_condExp.add (hΔ_int t))
    (((hD_int t).const_mul (ω t)).add (hE_int t)) hstep
  change ∫ a, (μ[D (t + 1) | ℱ t] a + Δ t a) ∂μ ≤
    ∫ a, (ω t * D t a + E_err t a) ∂μ at hint
  rw [integral_add integrable_condExp (hΔ_int t), integral_condExp (ℱ.le t),
    integral_add ((hD_int t).const_mul (ω t)) (hE_int t), integral_const_mul] at hint
  have hξ_pos : 0 < ξ (t + 1) := hξ (t + 1)
  have hmul := mul_le_mul_of_nonneg_left hint hξ_pos.le
  have hcancel : ξ (t + 1) * (ω t * ∫ a, D t a ∂μ) = ξ t * ∫ a, D t a ∂μ := by
    rw [hω t]; field_simp [hξ_pos.ne']
  have herr : ξ (t + 1) * ∫ a, E_err t a ∂μ ≤ ξ (t + 1) * (θ t) ^ 2 * M ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left (hE_bd t) hξ_pos.le
    linarith [show ξ (t + 1) * ((θ t) ^ 2 * M ^ 2) = ξ (t + 1) * (θ t) ^ 2 * M ^ 2 by ring]
  linarith

/-- Telescoping stochastic bound (`\eqref{eq:sgd_rates}`, line 828):
`ξ (T + 1) * ∫ D (T + 1) + ∑_{t ≤ T} ξ (t + 1) * ∫ Δ t ≤
ξ 0 * ∫ D 0 + M^2 * ∑_{t ≤ T} ξ (t + 1) * (θ t)^2`. -/
theorem stochRecursiveEst_telescope {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {D Δ E_err : ℕ → Ω → ℝ} {ω ξ θ : ℕ → ℝ} {M : ℝ}
    (hrec : IsStochRecursiveEst μ ℱ D Δ ω E_err)
    (hD_int : ∀ t, Integrable (D t) μ) (hΔ_int : ∀ t, Integrable (Δ t) μ)
    (hE_int : ∀ t, Integrable (E_err t) μ)
    (hξ : ∀ t, 0 < ξ t) (hω : ∀ t, ω t = ξ t / ξ (t + 1))
    (hE_bd : ∀ t, ∫ a, E_err t a ∂μ ≤ (θ t) ^ 2 * M ^ 2) (T : ℕ) :
    ξ (T + 1) * ∫ a, D (T + 1) a ∂μ + ∑ t ∈ range (T + 1), ξ (t + 1) * ∫ a, Δ t a ∂μ ≤
      ξ 0 * ∫ a, D 0 a ∂μ + M ^ 2 * ∑ t ∈ range (T + 1), ξ (t + 1) * (θ t) ^ 2 := by
  induction T with
  | zero =>
    have h0 := stochRecursiveEst_total_expectation_step hrec hD_int hΔ_int hE_int hξ hω hE_bd 0
    simp only [zero_add, sum_range_one]
    linarith
  | succ T ih =>
    have hstep := stochRecursiveEst_total_expectation_step hrec hD_int hΔ_int hE_int hξ hω hE_bd
      (T + 1)
    rw [sum_range_succ (fun t ↦ ξ (t + 1) * ∫ a, Δ t a ∂μ) (T + 1),
      sum_range_succ (fun t ↦ ξ (t + 1) * (θ t) ^ 2) (T + 1)]
    linarith [show M ^ 2 * (ξ (T + 2) * (θ (T + 1)) ^ 2) =
      ξ (T + 2) * (θ (T + 1)) ^ 2 * M ^ 2 by ring]

/-- Weighted-average stochastic convergence bound (`\eqref{eq:sgd_rates2}`, line 833):
dividing `\eqref{eq:sgd_rates}` by `S_T = ∑_{t ≤ T} γ t > 0` when `0 ≤ ∫ D (T + 1) ∂μ`. -/
theorem stochRecursiveEst_avg_rate {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {D Δ E_err : ℕ → Ω → ℝ} {ω ξ θ γ : ℕ → ℝ} {M : ℝ} {T : ℕ}
    (hrec : IsStochRecursiveEst μ ℱ D Δ ω E_err)
    (hD_int : ∀ t, Integrable (D t) μ) (hΔ_int : ∀ t, Integrable (Δ t) μ)
    (hE_int : ∀ t, Integrable (E_err t) μ)
    (hξ : ∀ t, 0 < ξ t) (hω : ∀ t, ω t = ξ t / ξ (t + 1))
    (hE_bd : ∀ t, ∫ a, E_err t a ∂μ ≤ (θ t) ^ 2 * M ^ 2)
    (hD_end : 0 ≤ ∫ a, D (T + 1) a ∂μ)
    (hS : 0 < ∑ t ∈ range (T + 1), γ t) :
    (∑ t ∈ range (T + 1), γ t)⁻¹ * ∑ t ∈ range (T + 1), ξ (t + 1) * ∫ a, Δ t a ∂μ ≤
      ξ 0 * (∫ a, D 0 a ∂μ) / (∑ t ∈ range (T + 1), γ t) +
        M ^ 2 / (∑ t ∈ range (T + 1), γ t) * ∑ t ∈ range (T + 1), ξ (t + 1) * (θ t) ^ 2 := by
  have htel := stochRecursiveEst_telescope hrec hD_int hΔ_int hE_int hξ hω hE_bd T
  have hnonneg : 0 ≤ ξ (T + 1) * ∫ a, D (T + 1) a ∂μ :=
    mul_nonneg (hξ (T + 1)).le hD_end
  have hsum : ∑ t ∈ range (T + 1), ξ (t + 1) * ∫ a, Δ t a ∂μ ≤
      ξ 0 * ∫ a, D 0 a ∂μ + M ^ 2 * ∑ t ∈ range (T + 1), ξ (t + 1) * (θ t) ^ 2 := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hS.le)
  have hrhs : (∑ t ∈ range (T + 1), γ t)⁻¹ *
      (ξ 0 * ∫ a, D 0 a ∂μ + M ^ 2 * ∑ t ∈ range (T + 1), ξ (t + 1) * (θ t) ^ 2) =
      ξ 0 * (∫ a, D 0 a ∂μ) / (∑ t ∈ range (T + 1), γ t) +
        M ^ 2 / (∑ t ∈ range (T + 1), γ t) * ∑ t ∈ range (T + 1), ξ (t + 1) * (θ t) ^ 2 := by
    ring
  linarith

end UnifiedStochasticFramework

/-! ### Helper measurability and `L²` lemmas for `sgdIter` trajectories -/

section TrajectoryHelpers

/-- Filtration-adapted strong measurability of `sgdIter` iterates along `(ℱ t)`. -/
theorem sgdIter_stronglyMeasurable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ℱ : Filtration ℕ mΩ}
    {v : ℕ → Ω → E} {η : ℕ → ℝ} {w0 : Ω → E}
    (hw0 : StronglyMeasurable[ℱ 0] w0) (hv : ∀ t, StronglyMeasurable[ℱ (t + 1)] (v t))
    (t : ℕ) :
    StronglyMeasurable[ℱ t] (fun a ↦ sgdIter (fun k ↦ v k a) η (w0 a) t) := by
  induction t with
  | zero => simpa [sgdIter_zero] using hw0
  | succ t ih =>
    have hstep : (fun a ↦ sgdIter (fun k ↦ v k a) η (w0 a) (t + 1)) =
        (fun a ↦ sgdIter (fun k ↦ v k a) η (w0 a) t - η t • v t a) := by
      ext a; rw [sgdIter_succ]
    rw [hstep]
    exact (ih.mono (ℱ.mono (Nat.le_succ t))).sub ((hv t).const_smul (η t))

/-- Square-integrability of `sgdIter · - wRef` given square-integrable `w0 - wRef` and updates. -/
theorem sgdIter_sub_memLp {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {v : ℕ → Ω → E} {η : ℕ → ℝ} {w0 : Ω → E}
    (wRef : E) (hw0 : MemLp (fun a ↦ w0 a - wRef) 2 μ) (hv : ∀ t, MemLp (v t) 2 μ) (t : ℕ) :
    MemLp (fun a ↦ sgdIter (fun k ↦ v k a) η (w0 a) t - wRef) 2 μ := by
  induction t with
  | zero => simpa [sgdIter_zero] using hw0
  | succ t ih =>
    have hstep : (fun a ↦ sgdIter (fun k ↦ v k a) η (w0 a) (t + 1) - wRef) =
        fun a ↦ (sgdIter (fun k ↦ v k a) η (w0 a) t - wRef) - η t • v t a := by
      ext a; rw [sgdIter_succ]; abel
    rw [hstep]
    exact ih.sub ((hv t).const_smul (η t))

/-- Square-integrability of `sgdIter` iterates given square-integrable `w0` and updates. -/
theorem sgdIter_memLp {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {v : ℕ → Ω → E} {η : ℕ → ℝ} {w0 : Ω → E}
    (hw0 : MemLp w0 2 μ) (hv : ∀ t, MemLp (v t) 2 μ) (t : ℕ) :
    MemLp (fun a ↦ sgdIter (fun k ↦ v k a) η (w0 a) t) 2 μ := by
  simpa using sgdIter_sub_memLp 0 (by simpa using hw0) hv t

end TrajectoryHelpers

/-! ### 2. SGD for nonsmooth convex problems (Section 3.3(b), lines 839–877) -/

section NonsmoothConvexSGD

/-- Conditional recursive estimate (`ω_t = 1`, line 855) for nonsmooth convex SGD
`w^{t+1} = w^t - η_t • v^t` when `μ[v^t | ℱ_t] =ᵐ g(w^t)` and `μ[‖v^t‖^2 | ℱ_t] ≤ᵐ M^2`. -/
theorem sgd_nonsmooth_convex_isStochRecursiveEst {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {ℱ : Filtration ℕ mΩ} {F : E → ℝ} {g : E → E}
    {v : ℕ → Ω → E} {η : ℕ → ℝ} {w0 : Ω → E} {M : ℝ} (wStar : E)
    (hconv : IsMuConvex 0 F g) (hη : ∀ t, 0 ≤ η t)
    (hw0_sm : StronglyMeasurable[ℱ 0] w0) (hv_sm : ∀ t, StronglyMeasurable[ℱ (t + 1)] (v t))
    (hw0_L2 : MemLp (fun a ↦ w0 a - wStar) 2 μ) (hv_L2 : ∀ t, MemLp (v t) 2 μ)
    (hv_unbiased : ∀ t, μ[v t | ℱ t] =ᵐ[μ] fun a ↦ g (sgdIter (fun k ↦ v k a) η (w0 a) t))
    (hv_sq : ∀ t, μ[fun a ↦ ‖v t a‖ ^ 2 | ℱ t] ≤ᵐ[μ] fun _ ↦ M ^ 2) :
    IsStochRecursiveEst μ ℱ
      (fun t a ↦ 1 / 2 * ‖sgdIter (fun k ↦ v k a) η (w0 a) t - wStar‖ ^ 2)
      (fun t a ↦ η t * (F (sgdIter (fun k ↦ v k a) η (w0 a) t) - F wStar))
      (fun _ ↦ 1)
      (fun t _ ↦ (η t) ^ 2 / 2 * M ^ 2) := by
  rw [isStochRecursiveEst_iff]
  intro t
  let w : ℕ → Ω → E := fun k a ↦ sgdIter (fun j ↦ v j a) η (w0 a) k
  have hw_sm : StronglyMeasurable[ℱ t] (w t) := sgdIter_stronglyMeasurable hw0_sm hv_sm t
  have hdiff_sm : StronglyMeasurable[ℱ t] (fun a ↦ w t a - wStar) :=
    StronglyMeasurable.sub hw_sm stronglyMeasurable_const
  have hdiff_L2 : MemLp (fun a ↦ w t a - wStar) 2 μ := sgdIter_sub_memLp wStar hw0_L2 hv_L2 t
  have hD_int : Integrable (fun a ↦ 1 / 2 * ‖w t a - wStar‖ ^ 2) μ :=
    (integrable_norm_sq_of_memLp hdiff_L2).const_mul (1 / 2)
  have hD_sm : StronglyMeasurable[ℱ t] (fun a ↦ 1 / 2 * ‖w t a - wStar‖ ^ 2) :=
    (((continuous_pow 2).comp continuous_norm).comp_stronglyMeasurable hdiff_sm).const_mul _
  have hD_ce : μ[fun a ↦ 1 / 2 * ‖w t a - wStar‖ ^ 2 | ℱ t] =
      fun a ↦ 1 / 2 * ‖w t a - wStar‖ ^ 2 :=
    condExp_of_stronglyMeasurable (ℱ.le t) hD_sm hD_int
  have hin_int : Integrable (fun a ↦ ⟪w t a - wStar, v t a⟫_ℝ) μ :=
    integrable_inner_of_memLp hdiff_L2 (hv_L2 t)
  have hv_int : Integrable (v t) μ := (hv_L2 t).integrable one_le_two
  have hin_pull := condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hdiff_sm hin_int hv_int
  have hv_sq_int : Integrable (fun a ↦ ‖v t a‖ ^ 2) μ := integrable_norm_sq_of_memLp (hv_L2 t)
  have hsplit : (fun a ↦ 1 / 2 * ‖w (t + 1) a - wStar‖ ^ 2) =
      ((fun a ↦ 1 / 2 * ‖w t a - wStar‖ ^ 2) - η t • (fun a ↦ ⟪w t a - wStar, v t a⟫_ℝ)) +
        ((η t) ^ 2 / 2) • (fun a ↦ ‖v t a‖ ^ 2) := by
    ext a
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hsuc : w (t + 1) a = w t a - η t • v t a := sgdIter_succ _ _ _ t
    have hid := subgradient_step_identity (w t a) wStar (v t a) (η t)
    rw [← hsuc] at hid
    rw [real_inner_comm (v t a) (w t a - wStar)]
    linarith [hid]
  rw [hsplit]
  have h1 := condExp_add (hD_int.sub (hin_int.smul (η t)))
    (hv_sq_int.smul ((η t) ^ 2 / 2)) (ℱ t)
  have h2 := condExp_sub hD_int (hin_int.smul (η t)) (ℱ t)
  have h3 := condExp_smul (μ := μ) (η t) (fun a ↦ ⟪w t a - wStar, v t a⟫_ℝ) (ℱ t)
  have h4 := condExp_smul (μ := μ) ((η t) ^ 2 / 2) (fun a ↦ ‖v t a‖ ^ 2) (ℱ t)
  filter_upwards [h1, h2, h3, h4, hin_pull, hv_unbiased t, hv_sq t] with
      a h1a h2a h3a h4a hpa hua hva
  change μ[(fun a ↦ 1 / 2 * ‖w t a - wStar‖ ^ 2) - η t • (fun a ↦ ⟪w t a - wStar, v t a⟫_ℝ) +
      ((η t) ^ 2 / 2) • (fun a ↦ ‖v t a‖ ^ 2) | ℱ t] a + η t * (F (w t a) - F wStar) ≤
    1 * (1 / 2 * ‖w t a - wStar‖ ^ 2) + (η t) ^ 2 / 2 * M ^ 2
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1a h2a h3a h4a
  change μ[fun a' ↦ ⟪w t a' - wStar, v t a'⟫_ℝ | ℱ t] a = ⟪w t a - wStar, μ[v t | ℱ t] a⟫_ℝ at hpa
  rw [h1a, h2a, h3a, h4a, hD_ce, hpa, hua, real_inner_comm]
  have hsub := isMuConvex_iff.mp hconv (w t a) wStar
  simp only [zero_div, zero_mul, add_zero] at hsub
  have hgap : F (w t a) - F wStar ≤ ⟪g (w t a), w t a - wStar⟫_ℝ := by
    rw [show wStar - w t a = -(w t a - wStar) by abel, inner_neg_right] at hsub
    linarith
  have hm1 := mul_le_mul_of_nonneg_left hgap (hη t)
  have hm2 := mul_le_mul_of_nonneg_left hva (by positivity : 0 ≤ (η t) ^ 2 / 2)
  linarith

/-- Nonsmooth convex SGD weighted-average rate (`\eqref{eq:sgd_bound3}`, line 863). -/
theorem sgd_nonsmooth_convex_avg_rate {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {ℱ : Filtration ℕ mΩ} {F : E → ℝ} {g : E → E}
    {v : ℕ → Ω → E} {η : ℕ → ℝ} {w0 : Ω → E} {M : ℝ} {T : ℕ} (wStar : E)
    (hconv : IsMuConvex 0 F g) (hη : ∀ t, 0 ≤ η t)
    (hS : 0 < ∑ t ∈ range (T + 1), η t)
    (hw0_sm : StronglyMeasurable[ℱ 0] w0) (hv_sm : ∀ t, StronglyMeasurable[ℱ (t + 1)] (v t))
    (hw0_L2 : MemLp (fun a ↦ w0 a - wStar) 2 μ) (hv_L2 : ∀ t, MemLp (v t) 2 μ)
    (hF_int : ∀ t, Integrable (fun a ↦ F (sgdIter (fun k ↦ v k a) η (w0 a) t) - F wStar) μ)
    (hF_avg_int : Integrable (fun a ↦
      F (weightedAvg (fun t ↦ sgdIter (fun k ↦ v k a) η (w0 a) t) η T) - F wStar) μ)
    (hv_unbiased : ∀ t, μ[v t | ℱ t] =ᵐ[μ] fun a ↦ g (sgdIter (fun k ↦ v k a) η (w0 a) t))
    (hv_sq : ∀ t, μ[fun a ↦ ‖v t a‖ ^ 2 | ℱ t] ≤ᵐ[μ] fun _ ↦ M ^ 2) :
    let w := fun t a ↦ sgdIter (fun k ↦ v k a) η (w0 a) t
    (∫ a, (F (weightedAvg (fun t ↦ w t a) η T) - F wStar) ∂μ ≤
        (∑ t ∈ range (T + 1), η t)⁻¹ * ∑ t ∈ range (T + 1),
          η t * ∫ a, (F (w t a) - F wStar) ∂μ) ∧
      ((∑ t ∈ range (T + 1), η t)⁻¹ * ∑ t ∈ range (T + 1),
          η t * ∫ a, (F (w t a) - F wStar) ∂μ ≤
        1 / (2 * ∑ t ∈ range (T + 1), η t) * ∫ a, ‖w0 a - wStar‖ ^ 2 ∂μ +
          M ^ 2 / (2 * ∑ t ∈ range (T + 1), η t) * ∑ t ∈ range (T + 1), (η t) ^ 2) := by
  intro w
  set S_T : ℝ := ∑ t ∈ range (T + 1), η t
  have hjen_pt : ∀ a : Ω, F (weightedAvg (fun t ↦ w t a) η T) - F wStar ≤
      S_T⁻¹ * ∑ t ∈ range (T + 1), η t * (F (w t a) - F wStar) := fun a ↦
    weightedAvg_convex_sub_le (convexOn_of_isMuConvex_zero hconv) (fun t _ ↦ hη t) hS wStar
  have hrhs_int : Integrable
      (fun a ↦ S_T⁻¹ * ∑ t ∈ range (T + 1), η t * (F (w t a) - F wStar)) μ :=
    (integrable_finsetSum _ fun t _ ↦ (hF_int t).const_mul (η t)).const_mul S_T⁻¹
  have hjen_int := integral_mono hF_avg_int hrhs_int hjen_pt
  rw [integral_const_mul, integral_finsetSum _ fun t _ ↦ (hF_int t).const_mul (η t)] at hjen_int
  simp_rw [integral_const_mul] at hjen_int
  have hrec := sgd_nonsmooth_convex_isStochRecursiveEst wStar hconv hη hw0_sm hv_sm hw0_L2 hv_L2
    hv_unbiased hv_sq
  have hD_int : ∀ t, Integrable (fun a ↦ 1 / 2 * ‖w t a - wStar‖ ^ 2) μ := fun t ↦
    (integrable_norm_sq_of_memLp (sgdIter_sub_memLp wStar hw0_L2 hv_L2 t)).const_mul (1 / 2)
  have hΔ_int : ∀ t, Integrable (fun a ↦ η t * (F (w t a) - F wStar)) μ := fun t ↦
    (hF_int t).const_mul (η t)
  have hE_int : ∀ t, Integrable (fun _ : Ω ↦ (η t) ^ 2 / 2 * M ^ 2) μ := fun _ ↦
    integrable_const _
  have hE_bd : ∀ t, ∫ _ : Ω, ((η t) ^ 2 / 2 * M ^ 2) ∂μ ≤ (η t / Real.sqrt 2) ^ 2 * M ^ 2 :=
    fun t ↦ by
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul, div_pow,
        Real.sq_sqrt zero_le_two]
  have hD_end : 0 ≤ ∫ a, (1 / 2 * ‖w (T + 1) a - wStar‖ ^ 2) ∂μ :=
    integral_nonneg fun _ ↦ by positivity
  have havg := stochRecursiveEst_avg_rate hrec hD_int hΔ_int hE_int (ξ := fun _ ↦ 1)
    (fun _ ↦ zero_lt_one) (fun _ ↦ by norm_num) hE_bd hD_end hS
  simp only [one_mul, integral_const_mul] at havg
  have hD0 : ∫ a, ‖w 0 a - wStar‖ ^ 2 ∂μ = ∫ a, ‖w0 a - wStar‖ ^ 2 ∂μ := by
    simp only [w, sgdIter_zero]
  have hrhs_eq : (1 / 2 * ∫ a, ‖w0 a - wStar‖ ^ 2 ∂μ) / S_T +
      M ^ 2 / S_T * ∑ t ∈ range (T + 1), (η t / Real.sqrt 2) ^ 2 =
      1 / (2 * S_T) * ∫ a, ‖w0 a - wStar‖ ^ 2 ∂μ +
        M ^ 2 / (2 * S_T) * ∑ t ∈ range (T + 1), (η t) ^ 2 := by
    have hsum_eq : ∑ t ∈ range (T + 1), (η t / Real.sqrt 2) ^ 2 =
        1 / 2 * ∑ t ∈ range (T + 1), (η t) ^ 2 := by
      rw [mul_sum]
      refine sum_congr rfl fun t _ ↦ ?_
      rw [div_pow, Real.sq_sqrt zero_le_two]
      ring
    rw [hsum_eq]
    ring
  refine ⟨hjen_int, ?_⟩
  change S_T⁻¹ * ∑ t ∈ range (T + 1), η t * ∫ a, (F (w t a) - F wStar) ∂μ ≤
    (1 / 2 * ∫ a, ‖w 0 a - wStar‖ ^ 2 ∂μ) / S_T +
      M ^ 2 / S_T * ∑ t ∈ range (T + 1), (η t / Real.sqrt 2) ^ 2 at havg
  rw [hD0, hrhs_eq] at havg
  exact havg

/-- Constant-stepsize nonsmooth convex SGD convergence rate (`η_t = C / √(T + 1)`, line 871). -/
theorem sgd_nonsmooth_convex_const_stepsize {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {ℱ : Filtration ℕ mΩ} {F : E → ℝ} {g : E → E}
    {v : ℕ → Ω → E} {M C : ℝ} {T : ℕ} (wInit wStar : E)
    (hC : 0 < C) (hconv : IsMuConvex 0 F g)
    (hv_sm : ∀ t, StronglyMeasurable[ℱ (t + 1)] (v t)) (hv_L2 : ∀ t, MemLp (v t) 2 μ)
    (hF_int : ∀ t, Integrable (fun a ↦ F (sgdIter (fun k ↦ v k a)
      (fun _ ↦ C / Real.sqrt ((T : ℝ) + 1)) wInit t) - F wStar) μ)
    (hF_avg_int : Integrable (fun a ↦ F (weightedAvg (fun t ↦
      sgdIter (fun k ↦ v k a) (fun _ ↦ C / Real.sqrt ((T : ℝ) + 1)) wInit t)
      (fun _ ↦ C / Real.sqrt ((T : ℝ) + 1)) T) - F wStar) μ)
    (hv_unbiased : ∀ t, μ[v t | ℱ t] =ᵐ[μ] fun a ↦
      g (sgdIter (fun k ↦ v k a) (fun _ ↦ C / Real.sqrt ((T : ℝ) + 1)) wInit t))
    (hv_sq : ∀ t, μ[fun a ↦ ‖v t a‖ ^ 2 | ℱ t] ≤ᵐ[μ] fun _ ↦ M ^ 2) :
    let η : ℕ → ℝ := fun _ ↦ C / Real.sqrt ((T : ℝ) + 1)
    ∫ a, (F (weightedAvg (fun t ↦ sgdIter (fun k ↦ v k a) η wInit t) η T) - F wStar) ∂μ ≤
      ‖wInit - wStar‖ ^ 2 / (2 * C * Real.sqrt ((T : ℝ) + 1)) +
        M ^ 2 * C / (2 * Real.sqrt ((T : ℝ) + 1)) := by
  intro η
  have hT1_pos : (0 : ℝ) < (T : ℝ) + 1 := by positivity
  have hsq_pos : 0 < Real.sqrt ((T : ℝ) + 1) := Real.sqrt_pos.mpr hT1_pos
  have hη : ∀ t, 0 ≤ η t := fun _ ↦ div_nonneg hC.le hsq_pos.le
  have hS_eq : ∑ t ∈ range (T + 1), η t = C * Real.sqrt ((T : ℝ) + 1) := by
    rw [sum_const, card_range, nsmul_eq_mul]
    have hmul : ((T : ℝ) + 1) / Real.sqrt ((T : ℝ) + 1) = Real.sqrt ((T : ℝ) + 1) := by
      rw [div_eq_iff hsq_pos.ne', Real.mul_self_sqrt hT1_pos.le]
    push_cast
    calc ((T : ℝ) + 1) * (C / Real.sqrt ((T : ℝ) + 1))
        = C * (((T : ℝ) + 1) / Real.sqrt ((T : ℝ) + 1)) := by ring
      _ = C * Real.sqrt ((T : ℝ) + 1) := by rw [hmul]
  have hS_pos : 0 < ∑ t ∈ range (T + 1), η t := by rw [hS_eq]; exact mul_pos hC hsq_pos
  have hη_sq : ∑ t ∈ range (T + 1), (η t) ^ 2 = C ^ 2 := by
    dsimp only [η]
    rw [sum_const, card_range, nsmul_eq_mul]
    push_cast
    rw [div_pow, Real.sq_sqrt hT1_pos.le]
    field_simp [hT1_pos.ne']
  have hrate := sgd_nonsmooth_convex_avg_rate (w0 := fun _ ↦ wInit) wStar hconv hη hS_pos
    stronglyMeasurable_const hv_sm (memLp_const _) hv_L2 hF_int hF_avg_int hv_unbiased hv_sq
  have hw0_int : ∫ _ : Ω, ‖wInit - wStar‖ ^ 2 ∂μ = ‖wInit - wStar‖ ^ 2 := by
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hcomb := hrate.1.trans hrate.2
  rw [hw0_int, hS_eq, hη_sq] at hcomb
  have hrhs : 1 / (2 * (C * Real.sqrt ((T : ℝ) + 1))) * ‖wInit - wStar‖ ^ 2 +
      M ^ 2 / (2 * (C * Real.sqrt ((T : ℝ) + 1))) * C ^ 2 =
      ‖wInit - wStar‖ ^ 2 / (2 * C * Real.sqrt ((T : ℝ) + 1)) +
        M ^ 2 * C / (2 * Real.sqrt ((T : ℝ) + 1)) := by
    field_simp [hC.ne', hsq_pos.ne']
  linarith

/-- Lower bound `2 * (√(T + 1) - 1) ≤ ∑_{t ≤ T} 1 / √(t + 1)` (line 873). -/
theorem sum_inv_sqrt_ge (T : ℕ) :
    2 * (Real.sqrt ((T : ℝ) + 1) - 1) ≤ ∑ t ∈ range (T + 1), 1 / Real.sqrt ((t : ℝ) + 1) := by
  have hstrong : ∀ k : ℕ,
      2 * (Real.sqrt ((k : ℝ) + 2) - 1) ≤ ∑ t ∈ range (k + 1), 1 / Real.sqrt ((t : ℝ) + 1) := by
    intro k
    induction k with
    | zero =>
      simp only [zero_add, sum_range_one, Nat.cast_zero, Real.sqrt_one, div_one]
      have hsq2 : Real.sqrt 2 ≤ 3 / 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      linarith
    | succ k ih =>
      rw [sum_range_succ]
      have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hsq2_pos : 0 < Real.sqrt ((k : ℝ) + 2) := Real.sqrt_pos.mpr hk2_pos
      have hsq2_le : Real.sqrt ((k : ℝ) + 2) ≤ Real.sqrt ((k : ℝ) + 3) :=
        Real.sqrt_le_sqrt (by linarith)
      have hdiff_sq : (Real.sqrt ((k : ℝ) + 3) - Real.sqrt ((k : ℝ) + 2)) *
          (Real.sqrt ((k : ℝ) + 3) + Real.sqrt ((k : ℝ) + 2)) = 1 := by
        nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (k : ℝ) + 3),
          Real.sq_sqrt hk2_pos.le]
      have hstep : 2 * (Real.sqrt ((k : ℝ) + 3) - Real.sqrt ((k : ℝ) + 2)) ≤
          1 / Real.sqrt ((k : ℝ) + 2) := by
        rw [le_div_iff₀ hsq2_pos]
        have h0 : 0 ≤ Real.sqrt ((k : ℝ) + 3) - Real.sqrt ((k : ℝ) + 2) := sub_nonneg.mpr hsq2_le
        nlinarith
      push_cast at ih hstep ⊢
      rw [show (k : ℝ) + 1 + 2 = (k : ℝ) + 3 by ring,
        show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]
      linarith
  have hle : Real.sqrt ((T : ℝ) + 1) ≤ Real.sqrt ((T : ℝ) + 2) := Real.sqrt_le_sqrt (by linarith)
  linarith [hstrong T]

/-- Harmonic sum upper bound `∑_{t ≤ T} 1 / (t + 1) ≤ 1 + log (T + 1)` (line 873). -/
theorem sum_inv_succ_le_one_add_log (T : ℕ) :
    ∑ t ∈ range (T + 1), (1 : ℝ) / ((t : ℝ) + 1) ≤ 1 + Real.log ((T : ℝ) + 1) := by
  rw [sum_range_succ']
  have hshift : ∑ x ∈ range T, (1 : ℝ) / (((x + 1 : ℕ) : ℝ) + 1) =
      ∑ x ∈ range T, (1 : ℝ) / ((x : ℝ) + 2) := by
    refine sum_congr rfl fun x _ ↦ ?_
    push_cast; ring_nf
  rw [hshift, Nat.cast_zero, zero_add, div_one]
  linarith [Optimization.sum_range_inv_add_two_le_log T]

/-- Diminishing-stepsize nonsmooth convex SGD convergence rate (`η_t = C / √(t + 1)`,
line 876) for `T ≥ 1`. -/
theorem sgd_nonsmooth_convex_diminishing_stepsize {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {ℱ : Filtration ℕ mΩ} {F : E → ℝ} {g : E → E}
    {v : ℕ → Ω → E} {M C : ℝ} {T : ℕ} (wInit wStar : E)
    (hT : 1 ≤ T) (hC : 0 < C) (hconv : IsMuConvex 0 F g)
    (hv_sm : ∀ t, StronglyMeasurable[ℱ (t + 1)] (v t)) (hv_L2 : ∀ t, MemLp (v t) 2 μ)
    (hF_int : ∀ t, Integrable (fun a ↦ F (sgdIter (fun k ↦ v k a)
      (fun k ↦ C / Real.sqrt ((k : ℝ) + 1)) wInit t) - F wStar) μ)
    (hF_avg_int : Integrable (fun a ↦ F (weightedAvg (fun t ↦
      sgdIter (fun k ↦ v k a) (fun k ↦ C / Real.sqrt ((k : ℝ) + 1)) wInit t)
      (fun k ↦ C / Real.sqrt ((k : ℝ) + 1)) T) - F wStar) μ)
    (hv_unbiased : ∀ t, μ[v t | ℱ t] =ᵐ[μ] fun a ↦
      g (sgdIter (fun k ↦ v k a) (fun k ↦ C / Real.sqrt ((k : ℝ) + 1)) wInit t))
    (hv_sq : ∀ t, μ[fun a ↦ ‖v t a‖ ^ 2 | ℱ t] ≤ᵐ[μ] fun _ ↦ M ^ 2) :
    let η : ℕ → ℝ := fun t ↦ C / Real.sqrt ((t : ℝ) + 1)
    ∫ a, (F (weightedAvg (fun t ↦ sgdIter (fun k ↦ v k a) η wInit t) η T) - F wStar) ∂μ ≤
      ‖wInit - wStar‖ ^ 2 / (4 * C * (Real.sqrt ((T : ℝ) + 1) - 1)) +
        M ^ 2 * C * (1 + Real.log ((T : ℝ) + 1)) / (4 * (Real.sqrt ((T : ℝ) + 1) - 1)) := by
  intro η
  have hη : ∀ t, 0 ≤ η t := fun t ↦ div_nonneg hC.le (Real.sqrt_nonneg _)
  set S_T : ℝ := ∑ t ∈ range (T + 1), η t
  have hS_lower : 2 * C * (Real.sqrt ((T : ℝ) + 1) - 1) ≤ S_T := by
    have hsum := sum_inv_sqrt_ge T
    have heq : S_T = C * ∑ t ∈ range (T + 1), 1 / Real.sqrt ((t : ℝ) + 1) := by
      simp only [S_T, η, mul_sum]
      refine sum_congr rfl fun t _ ↦ by ring
    rw [heq]
    nlinarith [mul_le_mul_of_nonneg_left hsum hC.le]
  have hT_pos : (1 : ℝ) < (T : ℝ) + 1 := by
    have hT' : (1 : ℝ) ≤ T := Nat.one_le_cast.mpr hT
    linarith
  have hden_pos : 0 < Real.sqrt ((T : ℝ) + 1) - 1 := by
    rw [sub_pos, Real.lt_sqrt zero_le_one]; linarith
  have hL_pos : 0 < 2 * C * (Real.sqrt ((T : ℝ) + 1) - 1) := by positivity
  have hS_pos : 0 < S_T := lt_of_lt_of_le hL_pos hS_lower
  have hinv_le : S_T⁻¹ ≤ (2 * C * (Real.sqrt ((T : ℝ) + 1) - 1))⁻¹ :=
    (inv_le_inv₀ hS_pos hL_pos).mpr hS_lower
  have hsq_sum_le : ∑ t ∈ range (T + 1), (η t) ^ 2 ≤ C ^ 2 * (1 + Real.log ((T : ℝ) + 1)) := by
    have heq : ∑ t ∈ range (T + 1), (η t) ^ 2 =
        C ^ 2 * ∑ t ∈ range (T + 1), (1 : ℝ) / ((t : ℝ) + 1) := by
      rw [mul_sum]
      refine sum_congr rfl fun t _ ↦ ?_
      dsimp [η]
      rw [div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (t : ℝ) + 1)]
      ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left (sum_inv_succ_le_one_add_log T) (sq_nonneg C)
  have hrate := sgd_nonsmooth_convex_avg_rate (w0 := fun _ ↦ wInit) wStar hconv hη hS_pos
    stronglyMeasurable_const hv_sm (memLp_const _) hv_L2 hF_int hF_avg_int hv_unbiased hv_sq
  have hw0_int : ∫ _ : Ω, ‖wInit - wStar‖ ^ 2 ∂μ = ‖wInit - wStar‖ ^ 2 := by
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hcomb := hrate.1.trans hrate.2
  rw [hw0_int] at hcomb
  have hterm1 : 1 / (2 * S_T) * ‖wInit - wStar‖ ^ 2 ≤
      ‖wInit - wStar‖ ^ 2 / (4 * C * (Real.sqrt ((T : ℝ) + 1) - 1)) := by
    have ht := mul_le_mul_of_nonneg_right hinv_le (mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)
      (sq_nonneg ‖wInit - wStar‖))
    have hl : S_T⁻¹ * (1 / 2 * ‖wInit - wStar‖ ^ 2) = 1 / (2 * S_T) * ‖wInit - wStar‖ ^ 2 := by
      ring
    have hr : (2 * C * (Real.sqrt ((T : ℝ) + 1) - 1))⁻¹ * (1 / 2 * ‖wInit - wStar‖ ^ 2) =
        ‖wInit - wStar‖ ^ 2 / (4 * C * (Real.sqrt ((T : ℝ) + 1) - 1)) := by
      field_simp [hC.ne', hden_pos.ne']; ring
    linarith
  have hterm2 : M ^ 2 / (2 * S_T) * ∑ t ∈ range (T + 1), (η t) ^ 2 ≤
      M ^ 2 * C * (1 + Real.log ((T : ℝ) + 1)) / (4 * (Real.sqrt ((T : ℝ) + 1) - 1)) := by
    have hlog_nn : 0 ≤ 1 + Real.log ((T : ℝ) + 1) := by
      linarith [Real.log_nonneg hT_pos.le]
    have hmul1 : M ^ 2 / (2 * S_T) * ∑ t ∈ range (T + 1), (η t) ^ 2 ≤
        M ^ 2 / (2 * S_T) * (C ^ 2 * (1 + Real.log ((T : ℝ) + 1))) :=
      mul_le_mul_of_nonneg_left hsq_sum_le (by positivity)
    have hmul2 := mul_le_mul_of_nonneg_right hinv_le
      (by positivity : 0 ≤ M ^ 2 / 2 * (C ^ 2 * (1 + Real.log ((T : ℝ) + 1))))
    have hr : (2 * C * (Real.sqrt ((T : ℝ) + 1) - 1))⁻¹ *
        (M ^ 2 / 2 * (C ^ 2 * (1 + Real.log ((T : ℝ) + 1)))) =
        M ^ 2 * C * (1 + Real.log ((T : ℝ) + 1)) / (4 * (Real.sqrt ((T : ℝ) + 1) - 1)) := by
      field_simp [hC.ne', hden_pos.ne']
      ring
    have hl : S_T⁻¹ * (M ^ 2 / 2 * (C ^ 2 * (1 + Real.log ((T : ℝ) + 1)))) =
        M ^ 2 / (2 * S_T) * (C ^ 2 * (1 + Real.log ((T : ℝ) + 1))) := by ring
    linarith
  exact hcomb.trans (add_le_add hterm1 hterm2)

end NonsmoothConvexSGD

/-! ### 3. SGD for smooth and nonconvex problems (Section 3.3(c), lines 881–908) -/

section SmoothNonconvexSGD

/-- Continuity of both the objective `F` and gradient `g` for `TauCeti.HasLipschitzGrad L F g`. -/
theorem continuous_of_hasLipschitzGrad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L : ℝ} {F : E → ℝ} {g : E → E}
    (hL : TauCeti.HasLipschitzGrad L F g) :
    Continuous F ∧ Continuous g := by
  refine ⟨continuous_iff_continuousAt.2 fun x ↦ (hL.hasFDerivAt x).continuousAt,
    continuous_iff_continuousAt.2 fun x ↦ Metric.continuousAt_iff.2 fun ε hε ↦ ?_⟩
  refine ⟨ε / (L + 1), div_pos hε (by linarith [hL.nonneg]), fun {y} hy ↦ ?_⟩
  rw [dist_eq_norm] at hy ⊢
  calc ‖g y - g x‖ ≤ L * ‖y - x‖ := hL.lipschitz y x
    _ ≤ (L + 1) * ‖y - x‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hy (by linarith [hL.nonneg])
    _ = ε := mul_div_cancel₀ _ (by linarith [hL.nonneg])

/-- Conditional recursive estimate (`ω_t = 1`, line 903) for smooth nonconvex SGD with an
unbiased estimator of conditional variance bounded by `σ^2`. -/
theorem sgd_smooth_nonconvex_isStochRecursiveEst {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {ℱ : Filtration ℕ mΩ} {L σ FStar : ℝ}
    {F : E → ℝ} {g : E → E} {v : ℕ → Ω → E} {η : ℕ → ℝ} {w0 : Ω → E}
    (hL : TauCeti.HasLipschitzGrad L F g)
    (hw0_sm : StronglyMeasurable[ℱ 0] w0) (hv_sm : ∀ t, StronglyMeasurable[ℱ (t + 1)] (v t))
    (hv_L2 : ∀ t, MemLp (v t) 2 μ)
    (hF_int : ∀ t, Integrable (fun a ↦ F (sgdIter (fun k ↦ v k a) η (w0 a) t) - FStar) μ)
    (hv_unbiased : ∀ t, μ[v t | ℱ t] =ᵐ[μ] fun a ↦ g (sgdIter (fun k ↦ v k a) η (w0 a) t))
    (hv_var : ∀ t, μ[fun a ↦ ‖v t a - g (sgdIter (fun k ↦ v k a) η (w0 a) t)‖ ^ 2 | ℱ t]
      ≤ᵐ[μ] fun _ ↦ σ ^ 2) :
    IsStochRecursiveEst μ ℱ
      (fun t a ↦ F (sgdIter (fun k ↦ v k a) η (w0 a) t) - FStar)
      (fun t a ↦ η t * (1 - L * η t / 2) *
        ‖g (sgdIter (fun k ↦ v k a) η (w0 a) t)‖ ^ 2)
      (fun _ ↦ 1)
      (fun t _ ↦ L * (η t) ^ 2 * σ ^ 2 / 2) := by
  rw [isStochRecursiveEst_iff]
  intro t
  let w : ℕ → Ω → E := fun k a ↦ sgdIter (fun j ↦ v j a) η (w0 a) k
  have hcont := continuous_of_hasLipschitzGrad hL
  have hw_sm : StronglyMeasurable[ℱ t] (w t) := sgdIter_stronglyMeasurable hw0_sm hv_sm t
  have hF_sm : StronglyMeasurable[ℱ t] (fun a ↦ F (w t a) - FStar) :=
    StronglyMeasurable.sub (hcont.1.comp_stronglyMeasurable hw_sm) stronglyMeasurable_const
  have hF_ce : μ[fun a ↦ F (w t a) - FStar | ℱ t] = fun a ↦ F (w t a) - FStar :=
    condExp_of_stronglyMeasurable (ℱ.le t) hF_sm (hF_int t)
  have hg_sm : StronglyMeasurable[ℱ t] (fun a ↦ g (w t a)) :=
    hcont.2.comp_stronglyMeasurable hw_sm
  have hg_L2 : MemLp (fun a ↦ g (w t a)) 2 μ :=
    ((hv_L2 t).condExp one_le_two).ae_eq (hv_unbiased t)
  have hin_int : Integrable (fun a ↦ ⟪g (w t a), v t a⟫_ℝ) μ :=
    integrable_inner_of_memLp hg_L2 (hv_L2 t)
  have hv_int : Integrable (v t) μ := (hv_L2 t).integrable one_le_two
  have hin_pull := condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hg_sm hin_int hv_int
  have hv_sq_int : Integrable (fun a ↦ ‖v t a‖ ^ 2) μ := integrable_norm_sq_of_memLp (hv_L2 t)
  have h2nd := condExp_norm_sq_unbiased_le (ℱ.le t) (hv_L2 t) (hv_unbiased t) (hv_var t)
  have hpt : ∀ a : Ω, F (w (t + 1) a) - FStar ≤
      ((fun a ↦ F (w t a) - FStar) - η t • (fun a ↦ ⟪g (w t a), v t a⟫_ℝ) +
        (L * (η t) ^ 2 / 2) • (fun a ↦ ‖v t a‖ ^ 2)) a := fun a ↦ by
    have hq := hL.apply_le_add_inner_add_div_norm_sq (w t a) (w (t + 1) a)
    have hdiff : w (t + 1) a - w t a = -(η t • v t a) := by
      have hsuc : w (t + 1) a = w t a - η t • v t a := sgdIter_succ _ _ _ t
      rw [hsuc]; abel
    rw [hdiff, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs] at hq
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have hrhs_int : Integrable ((fun a ↦ F (w t a) - FStar) -
      η t • (fun a ↦ ⟪g (w t a), v t a⟫_ℝ) +
      (L * (η t) ^ 2 / 2) • (fun a ↦ ‖v t a‖ ^ 2)) μ :=
    ((hF_int t).sub (hin_int.smul (η t))).add (hv_sq_int.smul (L * (η t) ^ 2 / 2))
  have hmono := condExp_mono (hF_int (t + 1)) hrhs_int (ae_of_all μ hpt) (m := ℱ t)
  have h1 := condExp_add ((hF_int t).sub (hin_int.smul (η t)))
    (hv_sq_int.smul (L * (η t) ^ 2 / 2)) (ℱ t)
  have h2 := condExp_sub (hF_int t) (hin_int.smul (η t)) (ℱ t)
  have h3 := condExp_smul (μ := μ) (η t) (fun a ↦ ⟪g (w t a), v t a⟫_ℝ) (ℱ t)
  have h4 := condExp_smul (μ := μ) (L * (η t) ^ 2 / 2) (fun a ↦ ‖v t a‖ ^ 2) (ℱ t)
  filter_upwards [hmono, h1, h2, h3, h4, hin_pull, hv_unbiased t, h2nd] with
      a hma h1a h2a h3a h4a hpa hua h2a'
  change μ[fun a' ↦ F (w (t + 1) a') - FStar | ℱ t] a +
      η t * (1 - L * η t / 2) * ‖g (w t a)‖ ^ 2 ≤
    1 * (F (w t a) - FStar) + L * (η t) ^ 2 * σ ^ 2 / 2
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1a h2a h3a h4a
  change μ[fun a' ↦ ⟪g (w t a'), v t a'⟫_ℝ | ℱ t] a = ⟪g (w t a), μ[v t | ℱ t] a⟫_ℝ at hpa
  have hc_nn : 0 ≤ L * (η t) ^ 2 / 2 := mul_nonneg (mul_nonneg hL.nonneg (sq_nonneg _))
    (by norm_num)
  have hquad := mul_le_mul_of_nonneg_left h2a' hc_nn
  rw [h1a, h2a, h3a, h4a, hF_ce, hpa, hua, real_inner_self_eq_norm_sq] at hma
  linarith [hma, hquad, show L * (η t) ^ 2 / 2 * (‖g (w t a)‖ ^ 2 + σ ^ 2) =
    L * (η t) ^ 2 / 2 * ‖g (w t a)‖ ^ 2 + L * (η t) ^ 2 * σ ^ 2 / 2 by ring]

/-- Smooth nonconvex SGD weighted-average squared-gradient rate (line 907) for `0 < η_t < 2 / L`. -/
theorem sgd_smooth_nonconvex_avg_rate {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {ℱ : Filtration ℕ mΩ} {L σ FStar : ℝ}
    {F : E → ℝ} {g : E → E} {v : ℕ → Ω → E} {η : ℕ → ℝ} {w0 : Ω → E} {T : ℕ}
    (hL : TauCeti.HasLipschitzGrad L F g)
    (hη_pos : ∀ t ≤ T, 0 < η t) (hη_upp : ∀ t ≤ T, L * η t < 2) (hFStar : ∀ x : E, FStar ≤ F x)
    (hw0_sm : StronglyMeasurable[ℱ 0] w0) (hv_sm : ∀ t, StronglyMeasurable[ℱ (t + 1)] (v t))
    (hv_L2 : ∀ t, MemLp (v t) 2 μ)
    (hF_int : ∀ t, Integrable (fun a ↦ F (sgdIter (fun k ↦ v k a) η (w0 a) t) - FStar) μ)
    (hv_unbiased : ∀ t, μ[v t | ℱ t] =ᵐ[μ] fun a ↦ g (sgdIter (fun k ↦ v k a) η (w0 a) t))
    (hv_var : ∀ t, μ[fun a ↦ ‖v t a - g (sgdIter (fun k ↦ v k a) η (w0 a) t)‖ ^ 2 | ℱ t]
      ≤ᵐ[μ] fun _ ↦ σ ^ 2) :
    let w := fun t a ↦ sgdIter (fun k ↦ v k a) η (w0 a) t
    let γ : ℕ → ℝ := fun t ↦ η t * (1 - L * η t / 2)
    (∑ t ∈ range (T + 1), γ t)⁻¹ * ∑ t ∈ range (T + 1), γ t * ∫ a, ‖g (w t a)‖ ^ 2 ∂μ ≤
      (∫ a, (F (w0 a) - FStar) ∂μ) / (∑ t ∈ range (T + 1), γ t) +
        (L * σ ^ 2 / 2) / (∑ t ∈ range (T + 1), γ t) * ∑ t ∈ range (T + 1), (η t) ^ 2 := by
  intro w γ
  have hrec := sgd_smooth_nonconvex_isStochRecursiveEst hL hw0_sm hv_sm hv_L2 hF_int
    hv_unbiased hv_var
  have hγ_pos : ∀ t ∈ range (T + 1), 0 < γ t := fun t ht ↦ by
    have htT : t ≤ T := Nat.lt_succ_iff.mp (mem_range.mp ht)
    exact mul_pos (hη_pos t htT) (by linarith [hη_upp t htT])
  have hS : 0 < ∑ t ∈ range (T + 1), γ t :=
    sum_pos hγ_pos ⟨0, mem_range.mpr (Nat.succ_pos T)⟩
  have hΔ_int : ∀ t, Integrable (fun a ↦ γ t * ‖g (w t a)‖ ^ 2) μ := fun t ↦ by
    have hg_L2 : MemLp (fun a ↦ g (w t a)) 2 μ :=
      ((hv_L2 t).condExp one_le_two).ae_eq (hv_unbiased t)
    exact (integrable_norm_sq_of_memLp hg_L2).const_mul (γ t)
  have hE_int : ∀ t, Integrable (fun _ : Ω ↦ L * (η t) ^ 2 * σ ^ 2 / 2) μ := fun _ ↦
    integrable_const _
  have hE_bd : ∀ t, ∫ _ : Ω, (L * (η t) ^ 2 * σ ^ 2 / 2) ∂μ ≤
      (Real.sqrt (L * σ ^ 2 / 2) * η t) ^ 2 * 1 ^ 2 := fun t ↦ by
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul, one_pow, mul_one, mul_pow,
      Real.sq_sqrt (by positivity [hL.nonneg])]
    linarith
  have hD_end : 0 ≤ ∫ a, (F (w (T + 1) a) - FStar) ∂μ :=
    integral_nonneg fun a ↦ sub_nonneg.mpr (hFStar _)
  have havg := stochRecursiveEst_avg_rate hrec hF_int hΔ_int hE_int (ξ := fun _ ↦ 1)
    (fun _ ↦ zero_lt_one) (fun _ ↦ by norm_num) hE_bd hD_end hS
  simp only [one_mul, one_pow] at havg
  have hsum_lhs : ∑ t ∈ range (T + 1), ∫ a, (γ t * ‖g (w t a)‖ ^ 2) ∂μ =
      ∑ t ∈ range (T + 1), γ t * ∫ a, ‖g (w t a)‖ ^ 2 ∂μ :=
    sum_congr rfl fun t _ ↦ integral_const_mul _ _
  have hsum_rhs : ∑ t ∈ range (T + 1), (Real.sqrt (L * σ ^ 2 / 2) * η t) ^ 2 =
      (L * σ ^ 2 / 2) * ∑ t ∈ range (T + 1), (η t) ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt (by positivity [hL.nonneg])]
  have hD0 : ∫ a, (F (w 0 a) - FStar) ∂μ = ∫ a, (F (w0 a) - FStar) ∂μ := by
    simp only [w, sgdIter_zero]
  rw [hsum_lhs, hsum_rhs, hD0] at havg
  linarith [show (1 / ∑ t ∈ range (T + 1), γ t) *
      ((L * σ ^ 2 / 2) * ∑ t ∈ range (T + 1), (η t) ^ 2) =
      (L * σ ^ 2 / 2) / (∑ t ∈ range (T + 1), γ t) * ∑ t ∈ range (T + 1), (η t) ^ 2 by ring]

end SmoothNonconvexSGD

end Papers.arxiv_2212_09413

end

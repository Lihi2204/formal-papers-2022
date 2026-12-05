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
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Conditional

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.CondExp

/-!
# Conditional Second-Moment Identities and Mini-Batch Variance Reduction

Formalization of Hilbert-space unconditional and conditional second-moment identities and i.i.d.
mini-batch unbiasedness and `1 / b` variance reduction from Sections 3.2(a) and 3.3(c) of
Tran-Dinh and van Dijk, *Gradient Descent-Type Methods -- Background and Simple Unified Convergence
Analysis* (`arXiv:2212.09413`).

## Main declarations

- **L² and second-moment identities**: `memLp_two_of_integrable_norm_sq`,
  `integrable_norm_sq_of_memLp`, `integrable_inner_of_memLp`, `integral_norm_sub_mean_sq`,
  `integral_norm_sq_le_of_var_le`, `condExp_norm_sub_condExp_sq`,
  `condExp_norm_sq_eq_of_condExp_eq`, `condExp_norm_sq_unbiased_le`,
  `condExp_norm_sq_unbiased_const_le`, `ae_norm_sq_le_of_condExp_norm_sq_le`,
  `condExp_sub_self_ae_zero`, `condExp_norm_add_sq_of_condExp_zero`, `norm_sub_sq_le_two_mul`,
  `norm_smul_add_smul_sq_le`.
- **Mini-batch unbiasedness & `1/b` variance reduction**: `minibatch_integral_eq`,
  `minibatch_variance_le_of_orth`, `minibatch_variance_le`, `minibatch_pi_integral_eq`,
  `minibatch_pi_variance_le`, `minibatchGrad_pi_integral_eq`, `minibatchGrad_pi_variance_le`,
  `minibatch_condExp_eq`, `minibatch_condExp_var_le_of_condOrth`,
  `condExp_inner_eq_of_condIndepFun`, `minibatch_condExp_var_le`,
  `minibatch_condExp_eq_of_indep`, `minibatch_condExp_var_le_of_indep`.

## Source correspondence

Corresponds to Sections 3.2(a) (`\eqref{eq:unbiased_estimator}`, lines 760–763) and 3.3(c)
(line 884) of `main.tex` (`arXiv:2212.09413`), together with the
mini-batch averaging bounds (`b_t⁻¹ ∑_{ξ ∈ S_t} ∇F(w^t, ξ)`) used across Section 3.2(b).
-/

public section

noncomputable section

open BigOperators Finset MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace ENNReal

namespace Papers.arxiv_2212_09413

/-! ### 1. Second-moment and conditional variance identities (Sections 3.2(a), 3.3(c)) -/

section SecondMoment

variable {Ω E : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup E]

/-- A measurable function whose squared norm is integrable belongs to `MemLp · 2 μ`. -/
theorem memLp_two_of_integrable_norm_sq {v : Ω → E}
    (hv_meas : AEStronglyMeasurable v μ) (hv_sq : Integrable (fun ω ↦ ‖v ω‖ ^ 2) μ) :
    MemLp v 2 μ := by
  refine (integrable_norm_rpow_iff hv_meas two_ne_zero ENNReal.coe_ne_top).1 ?_
  simpa using hv_sq

/-- A function in `MemLp · 2 μ` has integrable squared norm. -/
theorem integrable_norm_sq_of_memLp {v : Ω → E} (hv : MemLp v 2 μ) :
    Integrable (fun ω ↦ ‖v ω‖ ^ 2) μ := by
  simpa using hv.integrable_norm_pow two_ne_zero

/-- The pointwise inner product of two `MemLp · 2` functions is integrable. -/
theorem integrable_inner_of_memLp [InnerProductSpace ℝ E] {u v : Ω → E}
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    Integrable (fun ω ↦ ⟪u ω, v ω⟫_ℝ) μ := by
  have hdom : Integrable (fun ω ↦ (2⁻¹ : ℝ) * (‖u ω‖ ^ 2 + ‖v ω‖ ^ 2)) μ :=
    ((integrable_norm_sq_of_memLp hu).add (integrable_norm_sq_of_memLp hv)).const_mul _
  have hmeas : AEStronglyMeasurable (fun ω ↦ ⟪u ω, v ω⟫_ℝ) μ :=
    continuous_inner.comp_aestronglyMeasurable
      (hu.aestronglyMeasurable.prodMk hv.aestronglyMeasurable)
  refine hdom.mono' hmeas (ae_of_all μ fun ω ↦ ?_)
  have hcs := abs_real_inner_le_norm (u ω) (v ω)
  have ham : ‖u ω‖ * ‖v ω‖ ≤ (2⁻¹ : ℝ) * (‖u ω‖ ^ 2 + ‖v ω‖ ^ 2) := by
    nlinarith [sq_nonneg (‖u ω‖ - ‖v ω‖)]
  simpa only [Real.norm_eq_abs] using hcs.trans ham

/-- Unconditional Hilbert-space variance identity: for a square-integrable random vector `v` on
a probability space with `∫ ω, v ω ∂μ = m_vec`,
`∫ ω, ‖v ω - m_vec‖ ^ 2 ∂μ = ∫ ω, ‖v ω‖ ^ 2 ∂μ - ‖m_vec‖ ^ 2`. -/
theorem integral_norm_sub_mean_sq [InnerProductSpace ℝ E] [CompleteSpace E]
    [IsProbabilityMeasure μ] {v : Ω → E} {m_vec : E} (hv : MemLp v 2 μ)
    (hm : ∫ ω, v ω ∂μ = m_vec) :
    ∫ ω, ‖v ω - m_vec‖ ^ 2 ∂μ = ∫ ω, ‖v ω‖ ^ 2 ∂μ - ‖m_vec‖ ^ 2 := by
  have hv_int : Integrable v μ := hv.integrable one_le_two
  have hv2 : Integrable (fun ω ↦ ‖v ω‖ ^ 2) μ := integrable_norm_sq_of_memLp hv
  have hin : Integrable (fun ω ↦ ⟪m_vec, v ω⟫_ℝ) μ := hv_int.const_inner m_vec
  have hv_sub : Integrable (fun ω ↦ ‖v ω‖ ^ 2 - 2 * ⟪m_vec, v ω⟫_ℝ) μ :=
    hv2.sub (hin.const_mul 2)
  have hexp : ∀ ω : Ω, ‖v ω - m_vec‖ ^ 2 = ‖v ω‖ ^ 2 - 2 * ⟪m_vec, v ω⟫_ℝ + ‖m_vec‖ ^ 2 :=
    fun ω ↦ by rw [norm_sub_sq_real, real_inner_comm]
  simp_rw [hexp]
  rw [integral_add hv_sub (integrable_const _),
    integral_sub (f := fun ω ↦ ‖v ω‖ ^ 2) (g := fun ω ↦ 2 * ⟪m_vec, v ω⟫_ℝ) hv2
      (hin.const_mul 2),
    integral_const_mul, integral_inner hv_int m_vec, hm, real_inner_self_eq_norm_sq,
    integral_const, probReal_univ, smul_eq_mul, one_mul]
  ring

/-- Unconditional second-moment bound from mean and variance bound on a probability space. -/
theorem integral_norm_sq_le_of_var_le [InnerProductSpace ℝ E] [CompleteSpace E]
    [IsProbabilityMeasure μ] {v : Ω → E} {m_vec : E} {V : ℝ} (hv : MemLp v 2 μ)
    (hm : ∫ ω, v ω ∂μ = m_vec) (hvar : ∫ ω, ‖v ω - m_vec‖ ^ 2 ∂μ ≤ V) :
    ∫ ω, ‖v ω‖ ^ 2 ∂μ ≤ ‖m_vec‖ ^ 2 + V := by
  linarith [integral_norm_sub_mean_sq hv hm]

/-- Conditional variance decomposition: for any square-integrable random vector `v : Ω → E`
and sub-σ-algebra `m ≤ mΩ`, `μ[‖v - μ[v | m]‖^2 | m] =ᵐ[μ] μ[‖v‖^2 | m] - ‖μ[v | m]‖^2`. -/
theorem condExp_norm_sub_condExp_sq [InnerProductSpace ℝ E] [CompleteSpace E]
    [IsFiniteMeasure μ] (hm : m ≤ mΩ) {v : Ω → E} (hv : MemLp v 2 μ) :
    μ[fun ω ↦ ‖v ω - μ[v | m] ω‖ ^ 2 | m] =ᵐ[μ]
      fun ω ↦ μ[fun ω ↦ ‖v ω‖ ^ 2 | m] ω - ‖μ[v | m] ω‖ ^ 2 := by
  set mv : Ω → E := μ[v | m]
  have hv_int : Integrable v μ := hv.integrable one_le_two
  have hv2 : Integrable (fun ω ↦ ‖v ω‖ ^ 2) μ := integrable_norm_sq_of_memLp hv
  have hmv_L2 : MemLp mv 2 μ := hv.condExp one_le_two
  have hmv_sm : StronglyMeasurable[m] mv := stronglyMeasurable_condExp
  have hmv2 : Integrable (fun ω ↦ ‖mv ω‖ ^ 2) μ := integrable_norm_sq_of_memLp hmv_L2
  have hmv2_sm : StronglyMeasurable[m] (fun ω ↦ ‖mv ω‖ ^ 2) :=
    ((continuous_pow 2).comp continuous_norm).comp_stronglyMeasurable hmv_sm
  have hin_int : Integrable (fun ω ↦ ⟪mv ω, v ω⟫_ℝ) μ := integrable_inner_of_memLp hmv_L2 hv
  have hin_pull : μ[fun ω ↦ ⟪mv ω, v ω⟫_ℝ | m] =ᵐ[μ] fun ω ↦ ‖mv ω‖ ^ 2 := by
    filter_upwards [condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hmv_sm hin_int hv_int]
      with ω hω
    change μ[fun ω ↦ ⟪mv ω, v ω⟫_ℝ | m] ω = ⟪mv ω, mv ω⟫_ℝ at hω
    rwa [real_inner_self_eq_norm_sq] at hω
  have hconst_ce : μ[fun ω ↦ ‖mv ω‖ ^ 2 | m] = fun ω ↦ ‖mv ω‖ ^ 2 :=
    condExp_of_stronglyMeasurable hm hmv2_sm hmv2
  have hin2_int : Integrable (fun ω ↦ (2 : ℝ) * ⟪mv ω, v ω⟫_ℝ) μ := hin_int.const_mul 2
  have hsub_int : Integrable (fun ω ↦ ‖v ω‖ ^ 2 - (2 : ℝ) * ⟪mv ω, v ω⟫_ℝ) μ :=
    hv2.sub hin2_int
  have hexp : (fun ω ↦ ‖v ω - mv ω‖ ^ 2) =
      fun ω ↦ (‖v ω‖ ^ 2 - (2 : ℝ) * ⟪mv ω, v ω⟫_ℝ) + ‖mv ω‖ ^ 2 := by
    ext ω; rw [norm_sub_sq_real, real_inner_comm]
  rw [hexp]
  have h1 := condExp_add hsub_int hmv2 m
  have h2 := condExp_sub hv2 hin2_int m
  have h3 := condExp_smul (μ := μ) (2 : ℝ) (fun ω ↦ ⟪mv ω, v ω⟫_ℝ) m
  filter_upwards [h1, h2, h3, hin_pull] with ω h1ω h2ω h3ω h4ω
  change μ[fun ω' ↦ (‖v ω'‖ ^ 2 - 2 * ⟪mv ω', v ω'⟫_ℝ) + ‖mv ω'‖ ^ 2 | m] ω =
      μ[fun ω' ↦ ‖v ω'‖ ^ 2 - 2 * ⟪mv ω', v ω'⟫_ℝ | m] ω +
        μ[fun ω' ↦ ‖mv ω'‖ ^ 2 | m] ω at h1ω
  change μ[fun ω' ↦ ‖v ω'‖ ^ 2 - 2 * ⟪mv ω', v ω'⟫_ℝ | m] ω =
      μ[fun ω' ↦ ‖v ω'‖ ^ 2 | m] ω - μ[fun ω' ↦ 2 * ⟪mv ω', v ω'⟫_ℝ | m] ω at h2ω
  change μ[fun ω' ↦ 2 * ⟪mv ω', v ω'⟫_ℝ | m] ω =
      2 * μ[fun ω' ↦ ⟪mv ω', v ω'⟫_ℝ | m] ω at h3ω
  rw [h1ω, h2ω, h3ω, h4ω, hconst_ce]; ring

/-- Exact conditional second-moment identity when `μ[v | m] =ᵐ[μ] g_w`:
`μ[‖v‖^2 | m] =ᵐ[μ] ‖g_w‖^2 + μ[‖v - g_w‖^2 | m]`. -/
theorem condExp_norm_sq_eq_of_condExp_eq [InnerProductSpace ℝ E] [CompleteSpace E]
    [IsFiniteMeasure μ] (hm : m ≤ mΩ) {v g_w : Ω → E} (hv : MemLp v 2 μ)
    (hunbiased : μ[v | m] =ᵐ[μ] g_w) :
    μ[fun ω ↦ ‖v ω‖ ^ 2 | m] =ᵐ[μ]
      fun ω ↦ ‖g_w ω‖ ^ 2 + μ[fun ω ↦ ‖v ω - g_w ω‖ ^ 2 | m] ω := by
  have hvar_eq : μ[fun ω ↦ ‖v ω - μ[v | m] ω‖ ^ 2 | m] =ᵐ[μ]
      μ[fun ω ↦ ‖v ω - g_w ω‖ ^ 2 | m] :=
    condExp_congr_ae (by filter_upwards [hunbiased] with ω hω; rw [hω])
  filter_upwards [condExp_norm_sub_condExp_sq hm hv, hvar_eq, hunbiased] with ω hsub hveq hu
  rw [← hveq, hsub, hu]; ring

/-- Conditional second-moment bound for an unbiased estimator (Section 3.3(c), line 884):
if `μ[v | m] =ᵐ[μ] g_w` and `μ[‖v - g_w‖^2 | m] ≤ᵐ[μ] σSq`, then
`μ[‖v‖^2 | m] ≤ᵐ[μ] ‖g_w‖^2 + σSq`. -/
theorem condExp_norm_sq_unbiased_le [InnerProductSpace ℝ E] [CompleteSpace E]
    [IsFiniteMeasure μ] (hm : m ≤ mΩ) {v g_w : Ω → E} {σSq : Ω → ℝ} (hv : MemLp v 2 μ)
    (hunbiased : μ[v | m] =ᵐ[μ] g_w)
    (hvar : μ[fun ω ↦ ‖v ω - g_w ω‖ ^ 2 | m] ≤ᵐ[μ] σSq) :
    μ[fun ω ↦ ‖v ω‖ ^ 2 | m] ≤ᵐ[μ] fun ω ↦ ‖g_w ω‖ ^ 2 + σSq ω := by
  filter_upwards [condExp_norm_sq_eq_of_condExp_eq hm hv hunbiased, hvar] with ω heq hvle
  rw [heq]; linarith

/-- Constant-variance specialization of `condExp_norm_sq_unbiased_le` matching line 884 of
`main.tex`, phrased directly with `Integrable (‖v ·‖^2) μ`. -/
theorem condExp_norm_sq_unbiased_const_le [InnerProductSpace ℝ E] [CompleteSpace E]
    [IsFiniteMeasure μ] (hm : m ≤ mΩ) {v g_w : Ω → E} {σ : ℝ}
    (hv_meas : AEStronglyMeasurable v μ)
    (hv_sq : Integrable (fun ω ↦ ‖v ω‖ ^ 2) μ) (hunbiased : μ[v | m] =ᵐ[μ] g_w)
    (hvar : μ[fun ω ↦ ‖v ω - g_w ω‖ ^ 2 | m] ≤ᵐ[μ] fun _ ↦ σ ^ 2) :
    μ[fun ω ↦ ‖v ω‖ ^ 2 | m] ≤ᵐ[μ] fun ω ↦ ‖g_w ω‖ ^ 2 + σ ^ 2 :=
  condExp_norm_sq_unbiased_le hm (memLp_two_of_integrable_norm_sq hv_meas hv_sq) hunbiased hvar

/-- Under `eq:unbiased_estimator` (line 761), `μ[v | m] =ᵐ[μ] g_w` and
`μ[‖v‖^2 | m] ≤ᵐ[μ] M^2` imply `‖g_w‖^2 ≤ᵐ[μ] M^2`. -/
theorem ae_norm_sq_le_of_condExp_norm_sq_le [InnerProductSpace ℝ E] [CompleteSpace E]
    [IsFiniteMeasure μ] (hm : m ≤ mΩ) {v g_w : Ω → E} {M : ℝ} (hv : MemLp v 2 μ)
    (hunbiased : μ[v | m] =ᵐ[μ] g_w)
    (hbdd : μ[fun ω ↦ ‖v ω‖ ^ 2 | m] ≤ᵐ[μ] fun _ ↦ M ^ 2) :
    ∀ᵐ ω ∂μ, ‖g_w ω‖ ^ 2 ≤ M ^ 2 := by
  have hnn : 0 ≤ᵐ[μ] μ[fun ω ↦ ‖v ω - g_w ω‖ ^ 2 | m] :=
    condExp_nonneg (ae_of_all μ fun _ ↦ sq_nonneg _)
  filter_upwards [condExp_norm_sq_eq_of_condExp_eq hm hv hunbiased, hbdd, hnn] with ω heq hb h0
  change 0 ≤ μ[fun ω ↦ ‖v ω - g_w ω‖ ^ 2 | m] ω at h0
  linarith

/-- Subtracting a conditionally `m`-measurable expectation `g =ᵐ μ[f | m]` yields zero conditional
expectation. -/
theorem condExp_sub_self_ae_zero [NormedSpace ℝ E] [CompleteSpace E] [IsFiniteMeasure μ]
    (hm : m ≤ mΩ) {f g : Ω → E}
    (hf_int : Integrable f μ) (hg_sm : StronglyMeasurable[m] g) (hg_int : Integrable g μ)
    (hfg : μ[f | m] =ᵐ[μ] g) :
    μ[fun ω ↦ f ω - g ω | m] =ᵐ[μ] 0 := by
  have hg_ce : μ[g | m] = g := condExp_of_stronglyMeasurable hm hg_sm hg_int
  filter_upwards [condExp_sub hf_int hg_int m, hfg] with ω hsub hω
  change μ[fun ω ↦ f ω - g ω | m] ω = μ[f | m] ω - μ[g | m] ω at hsub
  rw [hsub, hg_ce, hω, sub_self]; rfl

/-- Conditional Pythagoras identity: when `e` is `m`-measurable and `μ[R | m] =ᵐ[μ] 0`,
`μ[‖e + R‖^2 | m] =ᵐ[μ] ‖e‖^2 + μ[‖R‖^2 | m]`. -/
theorem condExp_norm_add_sq_of_condExp_zero [InnerProductSpace ℝ E] [CompleteSpace E]
    [IsFiniteMeasure μ] (hm : m ≤ mΩ) {e R : Ω → E} (he_sm : StronglyMeasurable[m] e)
    (he_L2 : MemLp e 2 μ)
    (hR_L2 : MemLp R 2 μ) (hR_ce : μ[R | m] =ᵐ[μ] 0) :
    μ[fun ω ↦ ‖e ω + R ω‖ ^ 2 | m] =ᵐ[μ]
      fun ω ↦ ‖e ω‖ ^ 2 + μ[fun ω ↦ ‖R ω‖ ^ 2 | m] ω := by
  have he_ce : μ[e | m] = e := condExp_of_stronglyMeasurable hm he_sm (he_L2.integrable one_le_two)
  have hce_sum : μ[fun ω ↦ e ω + R ω | m] =ᵐ[μ] e := by
    filter_upwards [condExp_add (he_L2.integrable one_le_two) (hR_L2.integrable one_le_two) m,
      hR_ce] with ω ha h0
    change μ[fun ω ↦ e ω + R ω | m] ω = μ[e | m] ω + μ[R | m] ω at ha
    rw [ha, he_ce, h0, Pi.zero_apply, add_zero]
  have hsum_L2 : MemLp (fun ω ↦ e ω + R ω) 2 μ := he_L2.add hR_L2
  have hid := condExp_norm_sq_eq_of_condExp_eq hm hsum_L2 hce_sum
  have hsub_eq : (fun ω' ↦ ‖e ω' + R ω' - e ω'‖ ^ 2) = fun ω' ↦ ‖R ω'‖ ^ 2 := by
    ext ω'; simp only [add_sub_cancel_left]
  simpa only [hsub_eq] using hid

/-- Elementary parallelogram bound `‖x - y‖^2 ≤ 2 ‖x‖^2 + 2 ‖y‖^2`. -/
theorem norm_sub_sq_le_two_mul [InnerProductSpace ℝ E] (x y : E) :
    ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  nlinarith [norm_add_sq_real x y, norm_sub_sq_real x y, sq_nonneg ‖x + y‖]

/-- Elementary scaled sum bound `‖a • x + b • y‖^2 ≤ 2 a^2 ‖x‖^2 + 2 b^2 ‖y‖^2`. -/
theorem norm_smul_add_smul_sq_le [InnerProductSpace ℝ E] (a b : ℝ) (x y : E) :
    ‖a • x + b • y‖ ^ 2 ≤ 2 * a ^ 2 * ‖x‖ ^ 2 + 2 * b ^ 2 * ‖y‖ ^ 2 := by
  have h := norm_sub_sq_le_two_mul (a • x) (-(b • y))
  simpa only [sub_neg_eq_add, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    mul_assoc] using h

end SecondMoment

/-! ### 2. Mini-batch i.i.d. sampling: unbiasedness and `1/b` variance reduction -/

section Minibatch

variable {Ω E : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup E]

private lemma norm_sum_sq_eq_sum_sum_inner [InnerProductSpace ℝ E] {ι : Type*} (s : Finset ι)
    (u : ι → E) :
    ‖∑ i ∈ s, u i‖ ^ 2 = ∑ i ∈ s, ∑ j ∈ s, ⟪u i, u j⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  exact Finset.sum_congr rfl fun i _ ↦ inner_sum s u (u i)

private lemma minibatch_sub_mean_eq [NormedSpace ℝ E] {b : ℕ} (hb : 0 < b)
    (u : Fin b → E) (m_vec : E) :
    (b : ℝ)⁻¹ • ∑ i : Fin b, u i - m_vec = (b : ℝ)⁻¹ • ∑ i : Fin b, (u i - m_vec) := by
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hb.ne'
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_sub, smul_smul, inv_mul_cancel₀ hb0, one_smul]

/-- Unconditional unbiasedness of the sample mean of `b ≥ 1` vectors with common mean `m_vec`. -/
theorem minibatch_integral_eq [NormedSpace ℝ E] {b : ℕ} (hb : 0 < b)
    {X : Fin b → Ω → E} {m_vec : E}
    (hX_int : ∀ i, Integrable (X i) μ) (hX_mean : ∀ i, ∫ ω, X i ω ∂μ = m_vec) :
    ∫ ω, (b : ℝ)⁻¹ • ∑ i : Fin b, X i ω ∂μ = m_vec := by
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hb.ne'
  rw [integral_smul, integral_finsetSum _ fun i _ ↦ hX_int i]
  simp_rw [hX_mean, Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ hb0, one_smul]

/-- General `1 / b` variance reduction for pairwise-uncorrelated centered vectors in `L^2`:
if cross inner products integrate to `0`, then the mean has variance at most `V / b`. -/
theorem minibatch_variance_le_of_orth [InnerProductSpace ℝ E] [IsFiniteMeasure μ]
    {b : ℕ} (hb : 0 < b) {X : Fin b → Ω → E} {m_vec : E} {V : ℝ} (hX_L2 : ∀ i, MemLp (X i) 2 μ)
    (hX_orth : ∀ i j : Fin b, i ≠ j → ∫ ω, ⟪X i ω - m_vec, X j ω - m_vec⟫_ℝ ∂μ = 0)
    (hX_var : ∀ i, ∫ ω, ‖X i ω - m_vec‖ ^ 2 ∂μ ≤ V) :
    ∫ ω, ‖(b : ℝ)⁻¹ • ∑ i : Fin b, X i ω - m_vec‖ ^ 2 ∂μ ≤ V / b := by
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.2 hb
  let Z : Fin b → Ω → E := fun i ω ↦ X i ω - m_vec
  have hZ_L2 : ∀ i, MemLp (Z i) 2 μ := fun i ↦ (hX_L2 i).sub (memLp_const m_vec)
  have hZ_in : ∀ i j, Integrable (fun ω ↦ ⟪Z i ω, Z j ω⟫_ℝ) μ :=
    fun i j ↦ integrable_inner_of_memLp (hZ_L2 i) (hZ_L2 j)
  have hrewrite : ∀ ω, ‖(b : ℝ)⁻¹ • ∑ i : Fin b, X i ω - m_vec‖ ^ 2 =
      ((b : ℝ)⁻¹) ^ 2 * ∑ i : Fin b, ∑ j : Fin b, ⟪Z i ω, Z j ω⟫_ℝ := fun ω ↦ by
    rw [minibatch_sub_mean_eq hb, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hb_pos.le),
      mul_pow, norm_sum_sq_eq_sum_sum_inner]
  simp_rw [hrewrite]
  rw [integral_const_mul,
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hZ_in i j]
  have hdiag : ∀ i : Fin b,
      ∫ ω, ∑ j : Fin b, ⟪Z i ω, Z j ω⟫_ℝ ∂μ = ∫ ω, ‖X i ω - m_vec‖ ^ 2 ∂μ := fun i ↦ by
    rw [integral_finsetSum _ fun j _ ↦ hZ_in i j, Finset.sum_eq_single i]
    · simp [Z]
    · intro j _ hji; exact hX_orth i j hji.symm
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp_rw [hdiag]
  have hsum_le : ∑ i : Fin b, ∫ ω, ‖X i ω - m_vec‖ ^ 2 ∂μ ≤ (b : ℝ) * V := by
    calc ∑ i : Fin b, ∫ ω, ‖X i ω - m_vec‖ ^ 2 ∂μ ≤ ∑ _i : Fin b, V :=
          Finset.sum_le_sum fun i _ ↦ hX_var i
      _ = (b : ℝ) * V := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  calc ((b : ℝ)⁻¹) ^ 2 * ∑ i : Fin b, ∫ ω, ‖X i ω - m_vec‖ ^ 2 ∂μ
      ≤ ((b : ℝ)⁻¹) ^ 2 * ((b : ℝ) * V) := mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
    _ = V / b := by have hb0 : (b : ℝ) ≠ 0 := hb_pos.ne'; field_simp

/-- Unconditional `1 / b` mini-batch variance reduction for pairwise-independent square-integrable
random vectors on a probability space. -/
theorem minibatch_variance_le [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [IsProbabilityMeasure μ]
    {b : ℕ} (hb : 0 < b) {X : Fin b → Ω → E} {m_vec : E} {V : ℝ}
    (hind : Pairwise (fun i j ↦ IndepFun (X i) (X j) μ)) (hX_L2 : ∀ i, MemLp (X i) 2 μ)
    (hX_mean : ∀ i, ∫ ω, X i ω ∂μ = m_vec) (hX_var : ∀ i, ∫ ω, ‖X i ω - m_vec‖ ^ 2 ∂μ ≤ V) :
    ∫ ω, ‖(b : ℝ)⁻¹ • ∑ i : Fin b, X i ω - m_vec‖ ^ 2 ∂μ ≤ V / b := by
  refine minibatch_variance_le_of_orth hb hX_L2 (fun i j hij ↦ ?_) hX_var
  let Z : Fin b → Ω → E := fun k ω ↦ X k ω - m_vec
  have hZ_int : ∀ k, Integrable (Z k) μ :=
    fun k ↦ ((hX_L2 k).integrable one_le_two).sub (integrable_const m_vec)
  have hZ_mean : ∀ k, ∫ ω, Z k ω ∂μ = 0 := fun k ↦ by
    simp only [Z]
    rw [integral_sub ((hX_L2 k).integrable one_le_two) (integrable_const m_vec), hX_mean k,
      integral_const, probReal_univ, one_smul, sub_self]
  have hZ_ind : IndepFun (Z i) (Z j) μ :=
    (hind hij).comp (continuous_id.sub continuous_const).measurable
      (continuous_id.sub continuous_const).measurable
  have hbilin := hZ_ind.integral_bilin (hZ_int i) (hZ_int j) (innerSL ℝ)
  rw [hZ_mean j, map_zero] at hbilin
  simp only [Z] at hbilin
  exact hbilin

/-- Product-measure (`Measure.pi`) mini-batch unbiasedness: for `b ≥ 1` i.i.d. samples from a
probability measure `ν`, the mini-batch average of `f : Ξ → E` has expectation `∫ ξ, f ξ ∂ν`. -/
theorem minibatch_pi_integral_eq [NormedSpace ℝ E] {Ξ : Type*} [MeasurableSpace Ξ]
    (ν : Measure Ξ) [IsProbabilityMeasure ν] {b : ℕ} (hb : 0 < b) (f : Ξ → E)
    (hf : Integrable f ν) :
    ∫ S : Fin b → Ξ, (b : ℝ)⁻¹ • ∑ i : Fin b, f (S i) ∂Measure.pi (fun _ : Fin b ↦ ν) =
      ∫ ξ, f ξ ∂ν :=
  minibatch_integral_eq hb (X := fun (i : Fin b) (S : Fin b → Ξ) ↦ f (S i))
    (fun _ ↦ integrable_comp_eval (μ := fun _ : Fin b ↦ ν) hf)
    (fun _ ↦ integral_comp_eval (μ := fun _ : Fin b ↦ ν) hf.aestronglyMeasurable)

/-- Product-measure (`Measure.pi`) `1 / b` mini-batch variance reduction without requiring a
measurable space structure on `E`. -/
theorem minibatch_pi_variance_le [InnerProductSpace ℝ E] [CompleteSpace E]
    {Ξ : Type*} [MeasurableSpace Ξ] (ν : Measure Ξ)
    [IsProbabilityMeasure ν] {b : ℕ} (hb : 0 < b) (f : Ξ → E) (hf : MemLp f 2 ν)
    {m_vec : E} (hm : ∫ ξ, f ξ ∂ν = m_vec) {V : ℝ}
    (hV : ∫ ξ, ‖f ξ - m_vec‖ ^ 2 ∂ν ≤ V) :
    ∫ S : Fin b → Ξ, ‖(b : ℝ)⁻¹ • ∑ i : Fin b, f (S i) - m_vec‖ ^ 2
        ∂Measure.pi (fun _ : Fin b ↦ ν) ≤ V / b := by
  let μb : Measure (Fin b → Ξ) := Measure.pi (fun _ : Fin b ↦ ν)
  have hmp : ∀ i : Fin b, MeasurePreserving (fun S : Fin b → Ξ ↦ S i) μb ν :=
    fun i ↦ measurePreserving_eval (fun _ : Fin b ↦ ν) i
  have hpi_ind : iIndepFun (fun (i : Fin b) (S : Fin b → Ξ) ↦ S i) μb :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hg_int : Integrable (fun ξ ↦ f ξ - m_vec) ν :=
    (hf.integrable one_le_two).sub (integrable_const m_vec)
  have hg_mean : ∫ ξ, (f ξ - m_vec) ∂ν = 0 := by
    rw [integral_sub (hf.integrable one_le_two) (integrable_const m_vec), hm,
      integral_const, probReal_univ, one_smul, sub_self]
  refine minibatch_variance_le_of_orth hb (X := fun (i : Fin b) (S : Fin b → Ξ) ↦ f (S i))
    (fun i ↦ hf.comp_measurePreserving (hmp i)) (fun i j hij ↦ ?_) (fun i ↦ ?_)
  · have hbilin := (hpi_ind.indepFun hij).integral_bilin_comp_comp
      (f := fun ξ ↦ f ξ - m_vec) (g := fun ξ ↦ f ξ - m_vec)
      (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable
      ((hmp i).map_eq ▸ hg_int) ((hmp j).map_eq ▸ hg_int) (innerSL ℝ)
    have hj_int : ∫ S : Fin b → Ξ, (f (S j) - m_vec) ∂μb = 0 := by
      rw [integral_comp_eval (μ := fun _ : Fin b ↦ ν) (f := fun ξ ↦ f ξ - m_vec)
        hg_int.aestronglyMeasurable, hg_mean]
    rw [hj_int, map_zero] at hbilin
    exact hbilin
  · have hsq_meas : AEStronglyMeasurable (fun ξ ↦ ‖f ξ - m_vec‖ ^ 2) ν :=
      ((continuous_pow 2).comp continuous_norm).comp_aestronglyMeasurable
        (hf.aestronglyMeasurable.sub aestronglyMeasurable_const)
    have heq := integral_comp_eval (μ := fun _ : Fin b ↦ ν) (i := i)
      (f := fun ξ ↦ ‖f ξ - m_vec‖ ^ 2) hsq_meas
    simpa only [μb] using heq.le.trans hV

/-- Product-measure (`Measure.pi`) unbiasedness specialized to `minibatchGrad`. -/
theorem minibatchGrad_pi_integral_eq [NormedSpace ℝ E] {Ξ : Type*} [MeasurableSpace Ξ]
    (ν : Measure Ξ) [IsProbabilityMeasure ν] {b : ℕ} (hb : 0 < b) (G : E → Ξ → E) (w : E)
    (hG : Integrable (fun ξ ↦ G w ξ) ν) :
    ∫ S : Fin b → Ξ, minibatchGrad G S w ∂Measure.pi (fun _ : Fin b ↦ ν) = ∫ ξ, G w ξ ∂ν := by
  simp_rw [minibatchGrad_def]; exact minibatch_pi_integral_eq ν hb (fun ξ ↦ G w ξ) hG

/-- Product-measure (`Measure.pi`) `1 / b` variance reduction specialized to `minibatchGrad`. -/
theorem minibatchGrad_pi_variance_le [InnerProductSpace ℝ E] [CompleteSpace E]
    {Ξ : Type*} [MeasurableSpace Ξ] (ν : Measure Ξ)
    [IsProbabilityMeasure ν] {b : ℕ} (hb : 0 < b) (G : E → Ξ → E) (w m_vec : E)
    (hG : MemLp (fun ξ ↦ G w ξ) 2 ν) (hm : ∫ ξ, G w ξ ∂ν = m_vec) {V : ℝ}
    (hV : ∫ ξ, ‖G w ξ - m_vec‖ ^ 2 ∂ν ≤ V) :
    ∫ S : Fin b → Ξ, ‖minibatchGrad G S w - m_vec‖ ^ 2 ∂Measure.pi (fun _ : Fin b ↦ ν) ≤
      V / b := by
  simp_rw [minibatchGrad_def]; exact minibatch_pi_variance_le ν hb (fun ξ ↦ G w ξ) hG hm hV

/-- Conditional unbiasedness of a mini-batch average: if `μ[X i | m] =ᵐ[μ] m_vec` for every
`i : Fin b` (`0 < b`), then `μ[b⁻¹ • ∑ i, X i | m] =ᵐ[μ] m_vec`. -/
theorem minibatch_condExp_eq [NormedSpace ℝ E] [CompleteSpace E]
    {b : ℕ} (hb : 0 < b) {X : Fin b → Ω → E} {m_vec : Ω → E}
    (hX_int : ∀ i, Integrable (X i) μ) (hX_cond : ∀ i, μ[X i | m] =ᵐ[μ] m_vec) :
    μ[fun ω ↦ (b : ℝ)⁻¹ • ∑ i : Fin b, X i ω | m] =ᵐ[μ] m_vec := by
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hb.ne'
  have hfun : (fun ω ↦ (b : ℝ)⁻¹ • ∑ i : Fin b, X i ω) = (b : ℝ)⁻¹ • ∑ i : Fin b, X i := by
    ext ω; simp [Finset.sum_apply]
  have hsmul : μ[fun ω ↦ (b : ℝ)⁻¹ • ∑ i : Fin b, X i ω | m] =ᵐ[μ]
      (b : ℝ)⁻¹ • μ[∑ i : Fin b, X i | m] := by
    rw [hfun]; exact condExp_smul (b : ℝ)⁻¹ (∑ i : Fin b, X i) m
  have hfin := condExp_finsetSum (fun i (_ : i ∈ Finset.univ) ↦ hX_int i) m
  have hconst : (∑ i : Fin b, μ[X i | m]) =ᵐ[μ] fun ω ↦ (b : ℝ) • m_vec ω := by
    filter_upwards [ae_all_iff.2 hX_cond] with ω hω
    simp only [Finset.sum_apply, hω, Finset.sum_const, Finset.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ]
  filter_upwards [hsmul, hfin, hconst] with ω hs hf hc
  rw [hs, Pi.smul_apply, hf, hc, smul_smul, inv_mul_cancel₀ hb0, one_smul]

/-- Conditional `1 / b` mini-batch variance reduction from conditional cross-term orthogonality
`i ≠ j → μ[⟪X i - m_vec, X j - m_vec⟫ | m] =ᵐ[μ] 0`. -/
theorem minibatch_condExp_var_le_of_condOrth [InnerProductSpace ℝ E] [CompleteSpace E]
    {b : ℕ} (hb : 0 < b) {X : Fin b → Ω → E}
    {m_vec : Ω → E} {V : Ω → ℝ}
    (hX_L2 : ∀ i, MemLp (X i) 2 μ) (hX_cond : ∀ i, μ[X i | m] =ᵐ[μ] m_vec)
    (hX_orth : ∀ i j : Fin b, i ≠ j →
      μ[fun ω ↦ ⟪X i ω - m_vec ω, X j ω - m_vec ω⟫_ℝ | m] =ᵐ[μ] 0)
    (hX_var : ∀ i, μ[fun ω ↦ ‖X i ω - m_vec ω‖ ^ 2 | m] ≤ᵐ[μ] V) :
    μ[fun ω ↦ ‖(b : ℝ)⁻¹ • ∑ i : Fin b, X i ω - m_vec ω‖ ^ 2 | m] ≤ᵐ[μ]
      fun ω ↦ V ω / b := by
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.2 hb
  have hm_L2 : MemLp m_vec 2 μ := ((hX_L2 ⟨0, hb⟩).condExp one_le_two).ae_eq (hX_cond ⟨0, hb⟩)
  let Z : Fin b → Ω → E := fun i ω ↦ X i ω - m_vec ω
  have hZ_in : ∀ i j, Integrable (fun ω ↦ ⟪Z i ω, Z j ω⟫_ℝ) μ :=
    fun i j ↦ integrable_inner_of_memLp ((hX_L2 i).sub hm_L2) ((hX_L2 j).sub hm_L2)
  let rowSum : Fin b → Ω → ℝ := fun i ↦ ∑ j : Fin b, (fun ω ↦ ⟪Z i ω, Z j ω⟫_ℝ)
  have hrewrite : (fun ω ↦ ‖(b : ℝ)⁻¹ • ∑ i : Fin b, X i ω - m_vec ω‖ ^ 2) =
      ((b : ℝ)⁻¹) ^ 2 • ∑ i : Fin b, rowSum i := by
    ext ω; simp only [rowSum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rw [minibatch_sub_mean_eq hb, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hb_pos.le),
      mul_pow, norm_sum_sq_eq_sum_sum_inner]
  rw [hrewrite]
  have hrow_int : ∀ i : Fin b, Integrable (rowSum i) μ := fun i ↦ by
    have hf : rowSum i = fun ω ↦ ∑ j : Fin b, ⟪Z i ω, Z j ω⟫_ℝ := by
      ext ω; simp [rowSum, Finset.sum_apply]
    rw [hf]; exact integrable_finsetSum _ fun j _ ↦ hZ_in i j
  have hdiag : ∀ i : Fin b, μ[fun ω ↦ ⟪Z i ω, Z i ω⟫_ℝ | m] =ᵐ[μ]
      μ[fun ω ↦ ‖X i ω - m_vec ω‖ ^ 2 | m] := fun i ↦
    condExp_congr_ae (ae_of_all μ fun ω ↦ by simp [Z])
  have hall_orth : ∀ᵐ ω ∂μ, ∀ i j : Fin b, i ≠ j →
      μ[fun ω ↦ ⟪Z i ω, Z j ω⟫_ℝ | m] ω = 0 :=
    ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ by
      by_cases hij : i = j
      · exact ae_of_all μ fun _ hne ↦ absurd hij hne
      · filter_upwards [hX_orth i j hij] with ω hω _; simpa [Pi.zero_apply] using hω
  filter_upwards [condExp_smul (((b : ℝ)⁻¹) ^ 2) (∑ i : Fin b, rowSum i) m,
    condExp_finsetSum (fun i _ ↦ hrow_int i) m,
    ae_all_iff.2 fun i ↦ condExp_finsetSum (fun j _ ↦ hZ_in i j) m,
    hall_orth, ae_all_iff.2 hdiag, ae_all_iff.2 hX_var] with ω hsm h1 h2 ho hd hv
  rw [hsm, Pi.smul_apply, h1]
  simp only [Finset.sum_apply, smul_eq_mul]
  have hrow : ∀ i : Fin b, μ[rowSum i | m] ω ≤ V ω := fun i ↦ by
    rw [h2 i, Finset.sum_apply, Finset.sum_eq_single i]
    · rw [hd i]; exact hv i
    · intro j _ hji; exact ho i j hji.symm
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have htot : (∑ i : Fin b, μ[rowSum i | m] ω) ≤ (b : ℝ) * V ω :=
    (Finset.sum_le_sum fun i _ ↦ hrow i).trans_eq
      (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul])
  calc ((b : ℝ)⁻¹) ^ 2 * ∑ i : Fin b, μ[rowSum i | m] ω
      ≤ ((b : ℝ)⁻¹) ^ 2 * ((b : ℝ) * V ω) := mul_le_mul_of_nonneg_left htot (sq_nonneg _)
    _ = V ω / b := by have hb0 : (b : ℝ) ≠ 0 := hb_pos.ne'; field_simp

/-- Conditional expectation factorization of inner products for conditionally independent
square-integrable random vectors `X, Y : Ω → E`. -/
theorem condExp_inner_eq_of_condIndepFun [InnerProductSpace ℝ E] [CompleteSpace E]
    [StandardBorelSpace Ω] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [IsFiniteMeasure μ] (hm : m ≤ mΩ) {X Y : Ω → E} (hX : Measurable X) (hY : Measurable Y)
    (hXY : CondIndepFun m hm X Y μ) (hX_L2 : MemLp X 2 μ) (hY_L2 : MemLp Y 2 μ) :
    μ[fun ω ↦ ⟪X ω, Y ω⟫_ℝ | m] =ᵐ[μ] fun ω ↦ ⟪μ[X | m] ω, μ[Y | m] ω⟫_ℝ := by
  have hX_int : Integrable X μ := hX_L2.integrable one_le_two
  have hY_int : Integrable Y μ := hY_L2.integrable one_le_two
  have hXY_int : Integrable (fun ω ↦ ⟪X ω, Y ω⟫_ℝ) μ := integrable_inner_of_memLp hX_L2 hY_L2
  have hmap_ae : ∀ᵐ ω ∂μ, ((condExpKernel μ m ω).map (fun ω' ↦ (X ω', Y ω'))) =
      ((condExpKernel μ m ω).map X).prod ((condExpKernel μ m ω).map Y) := by
    filter_upwards [ae_eq_of_ae_eq_trim ((condIndepFun_iff_map_prod_eq_prod_map_map hX hY).1 hXY)]
      with ω hω
    simpa [Kernel.map_apply _ (hX.prodMk hY), Kernel.map_apply _ hX, Kernel.map_apply _ hY,
      Kernel.prod_apply] using hω
  filter_upwards [hmap_ae, condExp_ae_eq_integral_condExpKernel hm hXY_int,
    condExp_ae_eq_integral_condExpKernel hm hX_int, condExp_ae_eq_integral_condExpKernel hm hY_int,
    hX_int.condExpKernel_ae (m := m), hY_int.condExpKernel_ae (m := m)] with
      ω hmap hxy hx hy hx_i hy_i
  have hinner_sm : AEStronglyMeasurable (fun p : E × E ↦ ⟪p.1, p.2⟫_ℝ)
      ((condExpKernel μ m ω).map (fun ω' ↦ (X ω', Y ω'))) :=
    (continuous_inner (𝕜 := ℝ)).aestronglyMeasurable
  have h1 : ∫ ω', ⟪X ω', Y ω'⟫_ℝ ∂condExpKernel μ m ω =
      ∫ p : E × E, ⟪p.1, p.2⟫_ℝ ∂((condExpKernel μ m ω).map (fun ω' ↦ (X ω', Y ω'))) :=
    (integral_map (hX.prodMk hY).aemeasurable hinner_sm).symm
  have hx_m : Integrable id ((condExpKernel μ m ω).map X) :=
    (integrable_map_measure aestronglyMeasurable_id hX.aemeasurable).2 hx_i
  have hy_m : Integrable id ((condExpKernel μ m ω).map Y) :=
    (integrable_map_measure aestronglyMeasurable_id hY.aemeasurable).2 hy_i
  have hprod := integral_prod_bilin (innerSL ℝ) hx_m hy_m
  change ∫ p : E × E, ⟪p.1, p.2⟫_ℝ ∂((condExpKernel μ m ω).map X).prod
      ((condExpKernel μ m ω).map Y) =
      ⟪∫ x : E, id x ∂(condExpKernel μ m ω).map X,
        ∫ x : E, id x ∂(condExpKernel μ m ω).map Y⟫_ℝ at hprod
  rw [hxy, h1, hmap, hprod, integral_map hX.aemeasurable aestronglyMeasurable_id,
    integral_map hY.aemeasurable aestronglyMeasurable_id]
  simp only [id_eq]
  rw [← hx, ← hy]

/-- Conditional `1 / b` mini-batch variance reduction from pairwise conditional independence
`CondIndepFun` given `m ≤ mΩ`. -/
theorem minibatch_condExp_var_le [InnerProductSpace ℝ E] [CompleteSpace E]
    [StandardBorelSpace Ω] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [IsProbabilityMeasure μ] (hm : m ≤ mΩ) {b : ℕ} (hb : 0 < b)
    {X : Fin b → Ω → E} {m_vec : Ω → E} {V : Ω → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hind : Pairwise (fun i j ↦ CondIndepFun m hm (X i) (X j) μ))
    (hX_L2 : ∀ i, MemLp (X i) 2 μ) (hX_cond : ∀ i, μ[X i | m] =ᵐ[μ] m_vec)
    (hX_var : ∀ i, μ[fun ω ↦ ‖X i ω - m_vec ω‖ ^ 2 | m] ≤ᵐ[μ] V) :
    μ[fun ω ↦ ‖(b : ℝ)⁻¹ • ∑ i : Fin b, X i ω - m_vec ω‖ ^ 2 | m] ≤ᵐ[μ]
      fun ω ↦ V ω / b := by
  have hm_meas : AEStronglyMeasurable[m] m_vec μ :=
    stronglyMeasurable_condExp.aestronglyMeasurable.congr (hX_cond ⟨0, hb⟩)
  have hm_L2 : MemLp m_vec 2 μ := ((hX_L2 ⟨0, hb⟩).condExp one_le_two).ae_eq (hX_cond ⟨0, hb⟩)
  refine minibatch_condExp_var_le_of_condOrth hb hX_L2 hX_cond (fun i j hij ↦ ?_) hX_var
  have h1 := condExp_inner_eq_of_condIndepFun hm (hX_meas i) (hX_meas j) (hind hij)
    (hX_L2 i) (hX_L2 j)
  have h2 := condExp_bilin_of_aestronglyMeasurable_left (innerSL ℝ) hm_meas
    (integrable_inner_of_memLp hm_L2 (hX_L2 j)) ((hX_L2 j).integrable one_le_two)
  have h3 := condExp_bilin_of_aestronglyMeasurable_right (innerSL ℝ) hm_meas
    (integrable_inner_of_memLp (hX_L2 i) hm_L2) ((hX_L2 i).integrable one_le_two)
  change μ[fun ω ↦ ⟪m_vec ω, X j ω⟫_ℝ | m] =ᵐ[μ]
      fun ω ↦ ⟪m_vec ω, μ[X j | m] ω⟫_ℝ at h2
  change μ[fun ω ↦ ⟪X i ω, m_vec ω⟫_ℝ | m] =ᵐ[μ]
      fun ω ↦ ⟪μ[X i | m] ω, m_vec ω⟫_ℝ at h3
  have h4 : μ[fun ω ↦ ⟪m_vec ω, m_vec ω⟫_ℝ | m] =ᵐ[μ] fun ω ↦ ‖m_vec ω‖ ^ 2 := by
    have hm2 : AEStronglyMeasurable[m] (fun ω ↦ ‖m_vec ω‖ ^ 2) μ :=
      ⟨fun ω ↦ ‖hm_meas.mk m_vec ω‖ ^ 2,
        ((continuous_pow 2).comp continuous_norm).comp_stronglyMeasurable
          hm_meas.stronglyMeasurable_mk,
        hm_meas.ae_eq_mk.mono fun ω hω ↦ by dsimp only; rw [hω]⟩
    simp_rw [real_inner_self_eq_norm_sq]
    exact condExp_of_aestronglyMeasurable' hm hm2 (integrable_norm_sq_of_memLp hm_L2)
  have hexp : (fun ω ↦ ⟪X i ω - m_vec ω, X j ω - m_vec ω⟫_ℝ) =
      ((fun ω ↦ ⟪X i ω, X j ω⟫_ℝ) - (fun ω ↦ ⟪m_vec ω, X j ω⟫_ℝ)) -
        ((fun ω ↦ ⟪X i ω, m_vec ω⟫_ℝ) - (fun ω ↦ ⟪m_vec ω, m_vec ω⟫_ℝ)) := by
    ext ω; simp only [Pi.sub_apply, inner_sub_left, inner_sub_right]
  rw [hexp]
  have h_ij := integrable_inner_of_memLp (hX_L2 i) (hX_L2 j)
  have h_mj := integrable_inner_of_memLp hm_L2 (hX_L2 j)
  have h_im := integrable_inner_of_memLp (hX_L2 i) hm_L2
  have h_mm := integrable_inner_of_memLp hm_L2 hm_L2
  filter_upwards [condExp_sub (h_ij.sub h_mj) (h_im.sub h_mm) m, condExp_sub h_ij h_mj m,
    condExp_sub h_im h_mm m, h1, h2, h3, h4, hX_cond i, hX_cond j] with
      ω haω hbω hcω h1ω h2ω h3ω h4ω hci hcj
  simp only [Pi.sub_apply, Pi.zero_apply] at haω hbω hcω ⊢
  rw [haω, hbω, hcω, h1ω, h2ω, h3ω, h4ω, hci, hcj, real_inner_self_eq_norm_sq]; ring

private lemma stronglyMeasurable_minibatch [NormedSpace ℝ E] {α Ξ : Type*}
    [MeasurableSpace α] [MeasurableSpace Ξ] {b : ℕ} {f : α → Ξ → E}
    (hf : StronglyMeasurable (fun p : α × Ξ ↦ f p.1 p.2)) :
    StronglyMeasurable (fun p : α × (Fin b → Ξ) ↦ (b : ℝ)⁻¹ • ∑ i : Fin b, f p.1 (p.2 i)) := by
  refine StronglyMeasurable.const_smul ?_ _
  have heq : (fun p : α × (Fin b → Ξ) ↦ ∑ i : Fin b, f p.1 (p.2 i)) =
      ∑ i ∈ (Finset.univ : Finset (Fin b)), fun p : α × (Fin b → Ξ) ↦ f p.1 (p.2 i) := by
    ext p; simp
  rw [heq]
  exact Finset.stronglyMeasurable_sum _ fun i _ ↦
    hf.comp_measurable (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))

/-- Conditional mini-batch unbiasedness when an `m`-measurable state `X_state` is evaluated with an
independent i.i.d. mini-batch `S : Ω → Fin b → Ξ`. -/
theorem minibatch_condExp_eq_of_indep [NormedSpace ℝ E] [CompleteSpace E] {α Ξ : Type*}
    [MeasurableSpace α] [MeasurableSpace Ξ] [IsProbabilityMeasure μ] (hm : m ≤ mΩ)
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {b : ℕ} (hb : 0 < b) {X_state : Ω → α}
    (hX : Measurable[m] X_state) {S : Ω → Fin b → Ξ} (hS : Measurable S)
    (hind : Indep (MeasurableSpace.comap S inferInstance) m μ)
    (hS_law : Measure.map S μ = Measure.pi (fun _ : Fin b ↦ ν))
    {f : α → Ξ → E} (hf : StronglyMeasurable (fun p : α × Ξ ↦ f p.1 p.2))
    (hint : Integrable (fun ω ↦ (b : ℝ)⁻¹ • ∑ i : Fin b, f (X_state ω) (S ω i)) μ)
    (hfi : ∀ a : α, Integrable (f a) ν) :
    μ[fun ω ↦ (b : ℝ)⁻¹ • ∑ i : Fin b, f (X_state ω) (S ω i) | m] =ᵐ[μ]
      fun ω ↦ ∫ ξ, f (X_state ω) ξ ∂ν := by
  have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep hm hX hS hind
    (stronglyMeasurable_minibatch hf) hint
  filter_upwards [hce] with ω hω
  rw [hω, hS_law]
  exact minibatch_pi_integral_eq ν hb (f (X_state ω)) (hfi (X_state ω))

/-- Conditional `1 / b` mini-batch variance reduction when an `m`-measurable state `X_state` is
evaluated with an independent i.i.d. mini-batch `S : Ω → Fin b → Ξ`. -/
theorem minibatch_condExp_var_le_of_indep [InnerProductSpace ℝ E] [CompleteSpace E]
    {α Ξ : Type*} [MeasurableSpace α] [MeasurableSpace Ξ] [IsProbabilityMeasure μ]
    (hm : m ≤ mΩ) {ν : Measure Ξ} [IsProbabilityMeasure ν] {b : ℕ} (hb : 0 < b)
    {X_state : Ω → α} (hX : Measurable[m] X_state) {S : Ω → Fin b → Ξ} (hS : Measurable S)
    (hind : Indep (MeasurableSpace.comap S inferInstance) m μ)
    (hS_law : Measure.map S μ = Measure.pi (fun _ : Fin b ↦ ν))
    {f : α → Ξ → E} (hf : StronglyMeasurable (fun p : α × Ξ ↦ f p.1 p.2))
    {m_vec : α → E} (hm_meas : StronglyMeasurable m_vec)
    (hm_eq : ∀ a : α, ∫ ξ, f a ξ ∂ν = m_vec a) (hf_L2 : ∀ a : α, MemLp (f a) 2 ν)
    (hint : Integrable
      (fun ω ↦ ‖(b : ℝ)⁻¹ • ∑ i : Fin b, f (X_state ω) (S ω i) - m_vec (X_state ω)‖ ^ 2) μ)
    {V : α → ℝ} (hV : ∀ a : α, ∫ ξ, ‖f a ξ - m_vec a‖ ^ 2 ∂ν ≤ V a) :
    μ[fun ω ↦ ‖(b : ℝ)⁻¹ • ∑ i : Fin b, f (X_state ω) (S ω i) - m_vec (X_state ω)‖ ^ 2 | m]
      ≤ᵐ[μ] fun ω ↦ V (X_state ω) / b := by
  have hφ_sm : StronglyMeasurable
      (fun p : α × (Fin b → Ξ) ↦ ‖(b : ℝ)⁻¹ • ∑ i : Fin b, f p.1 (p.2 i) - m_vec p.1‖ ^ 2) :=
    ((continuous_pow 2).comp continuous_norm).comp_stronglyMeasurable
      ((stronglyMeasurable_minibatch hf).sub (hm_meas.comp_measurable measurable_fst))
  have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep hm hX hS hind
    hφ_sm hint
  filter_upwards [hce] with ω hω
  rw [hω, hS_law]
  exact minibatch_pi_variance_le ν hb (f (X_state ω)) (hf_L2 (X_state ω))
    (hm_eq (X_state ω)) (hV (X_state ω))

end Minibatch

end Papers.arxiv_2212_09413

end

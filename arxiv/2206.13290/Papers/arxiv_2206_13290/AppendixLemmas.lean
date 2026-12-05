module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hideaki Iiduka, "Theoretical analysis of Adam using hyperparameters close to one without Lipschitz
smoothness", arXiv:2206.13290 (v1), https://arxiv.org/abs/2206.13290. Original paper copyright
(c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2206_13290.StochasticOracle

import Mathlib.Probability.Independence.Integration

/-!
# Pointwise Appendix A Lemmas for Stochastic Adam (`\label{lem:1}`–`\label{lem:3}`)

Formalization of the first five lemmas in Appendix A (`\label{lem:1}`, and `\label{lem:3}`) of
Hideaki Iiduka, *"Theoretical
analysis of Adam using hyperparameters close to one without Lipschitz smoothness"*
(`arXiv:2206.13290v1`). The Cesaro telescoping lemmas under Condition `\eqref{max_1}` are
formalized in `CesaroLemmas.lean`.

## Main declarations

- **Lemma A.1**: `StochasticAdam.lem_1_pathwise`, `StochasticAdam.lem_1`,
  `StochasticAdam.lem_1_of_bounded`.
- **Lemma A.2**: `StochasticAdam.lem_bdd_firstMoment`,
  `StochasticAdam.integral_norm_firstMoment_le`,
  `StochasticAdam.integral_norm_firstMomentPrev_le`,
  `StochasticAdam.lem_bdd_updateDir`, `StochasticAdam.lem_bdd`,
  `StochasticAdam.integral_diagNormSq_updateDir_le_of_const_beta1`.
- **Pointwise performance bounds**:
  `StochasticAdam.lem_2`, `StochasticAdam.firstMoment_inner_sub_prev_le`,
  `StochasticAdam.lem_2_1_1`, `StochasticAdam.grad_inner_sub_firstMoment_le`,
  `StochasticAdam.lem_3`.

## Source correspondence

- `arXiv:2206.13290v1`, Appendix A, lines 938--1407 (`\label{lem:1}` through `\label{lem:3}`).

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Optimization
open scoped BigOperators ENNReal InnerProductSpace

namespace Papers.arxiv_2206_13290

/-! ### Probability-space `L¹`–`L²` helper -/

private lemma integral_le_sqrt_of_integral_sq_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] {g : Ω → ℝ} {M : ℝ}
    (hg_int : Integrable g μ)
    (hg2_int : Integrable (fun ω ↦ g ω ^ 2) μ)
    (hM_le : ∫ ω, g ω ^ 2 ∂μ ≤ M) :
    ∫ ω, g ω ∂μ ≤ Real.sqrt M := by
  by_cases hM : 0 < M
  · set s := Real.sqrt M
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hM
    have hs_sq : s ^ 2 = M := Real.sq_sqrt hM.le
    have hpt : ∀ ω, 2 * s * g ω ≤ M + g ω ^ 2 := fun ω ↦ by
      nlinarith [sq_nonneg (g ω - s), hs_sq]
    have hint : ∫ ω, 2 * s * g ω ∂μ ≤ ∫ ω, (M + g ω ^ 2) ∂μ :=
      integral_mono (hg_int.const_mul (2 * s)) ((integrable_const M).add hg2_int) hpt
    rw [integral_const_mul, integral_add (integrable_const M) hg2_int, integral_const,
      probReal_univ, one_smul] at hint
    have h2 : 2 * s * ∫ ω, g ω ∂μ ≤ 2 * s * s := by nlinarith [hs_sq]
    exact le_of_mul_le_mul_left h2 (by positivity)
  · push Not at hM
    have hsq_nn : 0 ≤ ∫ ω, g ω ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg (g ω)
    have hsq_zero : ∫ ω, g ω ^ 2 ∂μ ≤ 0 := hM_le.trans hM
    have hle_zero : ∫ ω, g ω ∂μ ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      have hpt : ∀ ω, 2 * ε * g ω ≤ 2 * ε ^ 2 + g ω ^ 2 := fun ω ↦ by
        nlinarith [sq_nonneg (g ω - ε), sq_pos_of_pos hε]
      have hint : ∫ ω, 2 * ε * g ω ∂μ ≤ ∫ ω, (2 * ε ^ 2 + g ω ^ 2) ∂μ :=
        integral_mono (hg_int.const_mul (2 * ε)) ((integrable_const (2 * ε ^ 2)).add hg2_int) hpt
      rw [integral_const_mul, integral_add (integrable_const _) hg2_int, integral_const,
        probReal_univ, one_smul] at hint
      have h2 : 2 * ε * ∫ ω, g ω ∂μ ≤ 2 * ε * ε := by linarith
      exact le_of_mul_le_mul_left h2 (by positivity)
    exact hle_zero.trans (Real.sqrt_nonneg M)

/-! ### Lemma A.1 -/

section Lemma1

variable {d b : ℕ} {Ω Ξ : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]

omit [MeasurableSpace Ξ] in
/-- Pathwise expansion `\eqref{ineq:004}` in the proof of Lemma `\label{lem:1}`
(`arXiv:2206.13290v1`, lines 985--995). -/
theorem StochasticAdam.lem_1_pathwise (adam : StochasticAdam d b Ω Ξ)
    (hβ2_0 : ∀ j, 0 ≤ adam.beta2 j) (hβ2_1 : ∀ j, adam.beta2 j < 1)
    (hvStar : 0 < adam.secondMomentInf) (k : ℕ)
    (hden1 : 1 - adam.beta1 k ^ (k + 1) ≠ 0) (ω : Ω) (θ : EuclideanSpace ℝ (Fin d)) :
    diagNormSq (adam.precDiag k ω) (adam.params (k + 1) ω - θ) =
      diagNormSq (adam.precDiag k ω) (adam.params k ω - θ) +
      adam.lr k ^ 2 * diagNormSq (adam.precDiag k ω) (adam.updateDir k ω) +
      2 * adam.lr k *
        (adam.beta1 k / (1 - adam.beta1 k ^ (k + 1)) *
            ⟪θ - adam.params k ω, adam.firstMomentPrev k ω⟫_ℝ +
          (1 - adam.beta1 k) / (1 - adam.beta1 k ^ (k + 1)) *
            ⟪θ - adam.params k ω, adam.grad k ω⟫_ℝ) := by
  have hstep : adam.params (k + 1) ω - θ =
      (adam.params k ω - θ) + adam.lr k • adam.updateDir k ω := by
    rw [adam.params_succ_eq_add_smul_updateDir k ω, add_sub_right_comm]
  rw [hstep, diagNormSq_add, diagInner_smul_right,
    diagNormSq_def (adam.precDiag k ω) (adam.lr k • adam.updateDir k ω),
    diagInner_smul_left, diagInner_smul_right, ← diagNormSq_def,
    adam.diagInner_precDiag_updateDir hβ2_0 hβ2_1 hvStar k ω θ,
    adam.firstMomentHat_eq k ω, adam.firstMoment_eq k ω,
    inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right]
  field_simp [hden1]
  ring

/-- Lemma A.1 (`\label{lem:1}`, `arXiv:2206.13290v1` lines 939--954): one-step weighted-norm
expectation identity under `(S1)`, `(S2)\eqref{gradient}`, and `(S3)`. -/
theorem StochasticAdam.lem_1 [NeZero b] (adam : StochasticAdam d b Ω Ξ)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : ContDiff ℝ 1 f)
    (hG : Measurable (Function.uncurry adam.gradOracle))
    (hSample : ∀ k i, Measurable (adam.sample k i))
    (hIndep : iIndepFun (fun p : ℕ × Fin b ↦ adam.sample p.1 p.2) μ)
    (hUnbiased : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ adam.gradOracle θ' (adam.sample k i ω)) μ ∧
      ∫ ω, adam.gradOracle θ' (adam.sample k i ω) ∂μ = gradient f θ')
    (hβ2_0 : ∀ j, 0 ≤ adam.beta2 j) (hβ2_1 : ∀ j, adam.beta2 j < 1)
    (hvStar : 0 < adam.secondMomentInf) (k : ℕ)
    (hden1 : 1 - adam.beta1 k ^ (k + 1) ≠ 0) (θ : EuclideanSpace ℝ (Fin d))
    (hIntCurr : Integrable (fun ω ↦ diagNormSq (adam.precDiag k ω) (adam.params k ω - θ)) μ)
    (hIntDir : Integrable (fun ω ↦ diagNormSq (adam.precDiag k ω) (adam.updateDir k ω)) μ)
    (hIntPrev : Integrable (fun ω ↦ ⟪θ - adam.params k ω, adam.firstMomentPrev k ω⟫_ℝ) μ)
    (hIntSample : ∀ i : Fin b,
      Integrable (fun ω ↦ ⟪θ - adam.params k ω,
        adam.gradOracle (adam.params k ω) (adam.sample k i ω)⟫_ℝ) μ) :
    ∫ ω, diagNormSq (adam.precDiag k ω) (adam.params (k + 1) ω - θ) ∂μ =
      ∫ ω, diagNormSq (adam.precDiag k ω) (adam.params k ω - θ) ∂μ +
      adam.lr k ^ 2 * ∫ ω, diagNormSq (adam.precDiag k ω) (adam.updateDir k ω) ∂μ +
      2 * adam.lr k *
        (adam.beta1 k / (1 - adam.beta1 k ^ (k + 1)) *
            ∫ ω, ⟪θ - adam.params k ω, adam.firstMomentPrev k ω⟫_ℝ ∂μ +
          (1 - adam.beta1 k) / (1 - adam.beta1 k ^ (k + 1)) *
            ∫ ω, ⟪θ - adam.params k ω, gradient f (adam.params k ω)⟫_ℝ ∂μ) := by
  obtain ⟨hIntBatch, _, hBatchEq⟩ :=
    adam.integral_inner_param_sub_grad_eq_of_integrable μ f hf hG hSample hIndep hUnbiased
      k θ hIntSample
  have hpt : (fun ω ↦ diagNormSq (adam.precDiag k ω) (adam.params (k + 1) ω - θ)) =
      fun ω ↦ (diagNormSq (adam.precDiag k ω) (adam.params k ω - θ) +
        adam.lr k ^ 2 * diagNormSq (adam.precDiag k ω) (adam.updateDir k ω)) +
        2 * adam.lr k *
          (adam.beta1 k / (1 - adam.beta1 k ^ (k + 1)) *
              ⟪θ - adam.params k ω, adam.firstMomentPrev k ω⟫_ℝ +
            (1 - adam.beta1 k) / (1 - adam.beta1 k ^ (k + 1)) *
              ⟪θ - adam.params k ω, adam.grad k ω⟫_ℝ) := by
    ext ω
    exact adam.lem_1_pathwise hβ2_0 hβ2_1 hvStar k hden1 ω θ
  have hInt12 : Integrable (fun ω ↦ diagNormSq (adam.precDiag k ω) (adam.params k ω - θ) +
      adam.lr k ^ 2 * diagNormSq (adam.precDiag k ω) (adam.updateDir k ω)) μ :=
    hIntCurr.add (hIntDir.const_mul (adam.lr k ^ 2))
  have hInt3 := hIntPrev.const_mul (adam.beta1 k / (1 - adam.beta1 k ^ (k + 1)))
  have hInt4 := hIntBatch.const_mul ((1 - adam.beta1 k) / (1 - adam.beta1 k ^ (k + 1)))
  have hInt34_inner : Integrable (fun ω ↦
      adam.beta1 k / (1 - adam.beta1 k ^ (k + 1)) *
        ⟪θ - adam.params k ω, adam.firstMomentPrev k ω⟫_ℝ +
      (1 - adam.beta1 k) / (1 - adam.beta1 k ^ (k + 1)) *
        ⟪θ - adam.params k ω, adam.grad k ω⟫_ℝ) μ :=
    hInt3.add hInt4
  have hInt34 := hInt34_inner.const_mul (2 * adam.lr k)
  rw [hpt, integral_add hInt12 hInt34, integral_add hIntCurr (hIntDir.const_mul _),
    integral_const_mul, integral_const_mul, integral_add hInt3 hInt4,
    integral_const_mul, integral_const_mul, hBatchEq]

end Lemma1

/-! ### Lemma A.2 and bounded-trajectory Lemmas A.3–A.5 -/

section PointwiseLemmas

variable {d b : ℕ} [NeZero b] {Ω Ξ : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
  (adam : StochasticAdam d b Ω Ξ) (μ : Measure Ω) [IsProbabilityMeasure μ]
  (f : EuclideanSpace ℝ (Fin d) → ℝ)

/-- Lemma A.1 specialized to trajectories satisfying `(S1)`--`(S3)` and `(A1)`--`(A2)`
(discharging all Bochner integrability hypotheses automatically). -/
theorem StochasticAdam.lem_1_of_bounded
    {σ G B D : ℝ} (hf : ContDiff ℝ 1 f)
    (hG : Measurable (Function.uncurry adam.gradOracle))
    (hSample : ∀ k i, Measurable (adam.sample k i))
    (hIndep : iIndepFun (fun p : ℕ × Fin b ↦ adam.sample p.1 p.2) μ)
    (hUnbiased : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ adam.gradOracle θ' (adam.sample k i ω)) μ ∧
      ∫ ω, adam.gradOracle θ' (adam.sample k i ω) ∂μ = gradient f θ')
    (hVar : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2) μ ∧
      ∫ ω, ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hGradNorm : ∀ k ω, ‖gradient f (adam.params k ω)‖ ≤ G)
    (hBatchNorm : ∀ k ω, ‖adam.grad k ω‖ ≤ B)
    (hβ2_0 : ∀ j, 0 ≤ adam.beta2 j) (hβ2_1 : ∀ j, adam.beta2 j < 1)
    (hvStar : 0 < adam.secondMomentInf) (k : ℕ)
    (hden1 : 1 - adam.beta1 k ^ (k + 1) ≠ 0) (θ : EuclideanSpace ℝ (Fin d))
    (hD : ∀ j ω, ‖adam.params j ω - θ‖ ≤ D) :
    ∫ ω, diagNormSq (adam.precDiag k ω) (adam.params (k + 1) ω - θ) ∂μ =
      ∫ ω, diagNormSq (adam.precDiag k ω) (adam.params k ω - θ) ∂μ +
      adam.lr k ^ 2 * ∫ ω, diagNormSq (adam.precDiag k ω) (adam.updateDir k ω) ∂μ +
      2 * adam.lr k *
        (adam.beta1 k / (1 - adam.beta1 k ^ (k + 1)) *
            ∫ ω, ⟪θ - adam.params k ω, adam.firstMomentPrev k ω⟫_ℝ ∂μ +
          (1 - adam.beta1 k) / (1 - adam.beta1 k ^ (k + 1)) *
            ∫ ω, ⟪θ - adam.params k ω, gradient f (adam.params k ω)⟫_ℝ ∂μ) := by
  have hIntCurr : Integrable (fun ω ↦ diagNormSq (adam.precDiag k ω) (adam.params k ω - θ)) μ :=
    adam.integrable_diagNormSq μ hG hSample hβ2_0 hβ2_1 hBatchNorm k
      ((adam.measurable_params hG hSample k).sub measurable_const) (hD k)
  have hIntDir := adam.integrable_diagNormSq_updateDir μ f hf hG hSample hIndep hUnbiased hVar
    hGradNorm hβ2_0 hβ2_1 hvStar k hden1
  have hIntPrev := adam.integrable_inner_param_sub_of_memLp μ hG hSample k θ (hD k)
    (adam.measurable_firstMomentPrev hG hSample k)
    (adam.memLp_firstMomentPrev μ f hf hG hSample hIndep hUnbiased hVar hGradNorm k)
  obtain ⟨hIntBatch, _, hBatchEq⟩ := adam.integral_inner_param_sub_grad_eq μ f hf hG hSample
    hIndep hUnbiased hVar k θ (hD k)
  have hpt : (fun ω ↦ diagNormSq (adam.precDiag k ω) (adam.params (k + 1) ω - θ)) =
      fun ω ↦ (diagNormSq (adam.precDiag k ω) (adam.params k ω - θ) +
        adam.lr k ^ 2 * diagNormSq (adam.precDiag k ω) (adam.updateDir k ω)) +
        2 * adam.lr k *
          (adam.beta1 k / (1 - adam.beta1 k ^ (k + 1)) *
              ⟪θ - adam.params k ω, adam.firstMomentPrev k ω⟫_ℝ +
            (1 - adam.beta1 k) / (1 - adam.beta1 k ^ (k + 1)) *
              ⟪θ - adam.params k ω, adam.grad k ω⟫_ℝ) := by
    ext ω
    exact adam.lem_1_pathwise hβ2_0 hβ2_1 hvStar k hden1 ω θ
  have hInt12 : Integrable (fun ω ↦ diagNormSq (adam.precDiag k ω) (adam.params k ω - θ) +
      adam.lr k ^ 2 * diagNormSq (adam.precDiag k ω) (adam.updateDir k ω)) μ :=
    hIntCurr.add (hIntDir.const_mul (adam.lr k ^ 2))
  have hInt3 := hIntPrev.const_mul (adam.beta1 k / (1 - adam.beta1 k ^ (k + 1)))
  have hInt4 := hIntBatch.const_mul ((1 - adam.beta1 k) / (1 - adam.beta1 k ^ (k + 1)))
  have hInt34_inner : Integrable (fun ω ↦
      adam.beta1 k / (1 - adam.beta1 k ^ (k + 1)) *
        ⟪θ - adam.params k ω, adam.firstMomentPrev k ω⟫_ℝ +
      (1 - adam.beta1 k) / (1 - adam.beta1 k ^ (k + 1)) *
        ⟪θ - adam.params k ω, adam.grad k ω⟫_ℝ) μ :=
    hInt3.add hInt4
  have hInt34 := hInt34_inner.const_mul (2 * adam.lr k)
  rw [hpt, integral_add hInt12 hInt34, integral_add hIntCurr (hIntDir.const_mul _),
    integral_const_mul, integral_const_mul, integral_add hInt3 hInt4,
    integral_const_mul, integral_const_mul, hBatchEq]

/-- First inequality of Lemma A.2 (`\label{lem:bdd}`, `arXiv:2206.13290v1` lines 1013--1015):
`𝔼[‖m_k‖^2] ≤ σ^2 / b + G^2`. -/
theorem StochasticAdam.lem_bdd_firstMoment
    {σ G : ℝ} (hf : ContDiff ℝ 1 f)
    (hG : Measurable (Function.uncurry adam.gradOracle))
    (hSample : ∀ k i, Measurable (adam.sample k i))
    (hIndep : iIndepFun (fun p : ℕ × Fin b ↦ adam.sample p.1 p.2) μ)
    (hUnbiased : ∀ (θ : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ adam.gradOracle θ (adam.sample k i ω)) μ ∧
      ∫ ω, adam.gradOracle θ (adam.sample k i ω) ∂μ = gradient f θ)
    (hVar : ∀ (θ : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ ‖adam.gradOracle θ (adam.sample k i ω) - gradient f θ‖ ^ 2) μ ∧
      ∫ ω, ‖adam.gradOracle θ (adam.sample k i ω) - gradient f θ‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hGradNorm : ∀ k ω, ‖gradient f (adam.params k ω)‖ ≤ G)
    (hβ1_0 : ∀ j, 0 ≤ adam.beta1 j) (hβ1_1 : ∀ j, adam.beta1 j ≤ 1) (k : ℕ) :
    ∫ ω, ‖adam.firstMoment k ω‖ ^ 2 ∂μ ≤ σ ^ 2 / b + G ^ 2 := by
  induction k with
  | zero =>
    have h1β0 : 0 ≤ 1 - adam.beta1 0 := sub_nonneg.mpr (hβ1_1 0)
    have h1β1 : (1 - adam.beta1 0) ^ 2 ≤ 1 := by nlinarith [hβ1_0 0, hβ1_1 0]
    have h0 : ∀ ω, ‖adam.firstMoment 0 ω‖ ^ 2 = (1 - adam.beta1 0) ^ 2 * ‖adam.grad 0 ω‖ ^ 2 := by
      intro ω
      rw [adam.firstMoment_eq 0 ω, adam.firstMomentPrev_zero ω, smul_zero, zero_add,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    simp_rw [h0]
    rw [integral_const_mul]
    obtain ⟨_, hg0_le⟩ := adam.integral_norm_grad_sq_le μ f hf hG hSample hIndep hUnbiased
      hVar 0 (hGradNorm 0)
    have hS_nn : 0 ≤ σ ^ 2 / b + G ^ 2 := by positivity
    calc
      (1 - adam.beta1 0) ^ 2 * ∫ ω, ‖adam.grad 0 ω‖ ^ 2 ∂μ
          ≤ (1 - adam.beta1 0) ^ 2 * (σ ^ 2 / b + G ^ 2) :=
            mul_le_mul_of_nonneg_left hg0_le (sq_nonneg _)
      _ ≤ 1 * (σ ^ 2 / b + G ^ 2) := mul_le_mul_of_nonneg_right h1β1 hS_nn
      _ = σ ^ 2 / b + G ^ 2 := one_mul _
  | succ k ih =>
    set β := adam.beta1 (k + 1)
    have hβ0 : 0 ≤ β := hβ1_0 (k + 1)
    have h1β : 0 ≤ 1 - β := sub_nonneg.mpr (hβ1_1 (k + 1))
    have hconv : ∀ ω, ‖adam.firstMoment (k + 1) ω‖ ^ 2 ≤
        β * ‖adam.firstMoment k ω‖ ^ 2 + (1 - β) * ‖adam.grad (k + 1) ω‖ ^ 2 := by
      intro ω
      have hrec : adam.firstMoment (k + 1) ω =
          β • adam.firstMoment k ω + (1 - β) • adam.grad (k + 1) ω := by
        rw [adam.firstMoment_eq (k + 1) ω, adam.firstMomentPrev_succ k ω]
      set u := adam.firstMoment k ω
      set v := adam.grad (k + 1) ω
      have hexp : ‖β • u + (1 - β) • v‖ ^ 2 =
          β ^ 2 * ‖u‖ ^ 2 + 2 * β * (1 - β) * ⟪u, v⟫_ℝ + (1 - β) ^ 2 * ‖v‖ ^ 2 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
          Real.norm_eq_abs, Real.norm_eq_abs]
        simp only [RCLike.conj_to_real]
        ring_nf
        rw [sq_abs, sq_abs]
        ring
      have hsub : 0 ≤ β * (1 - β) * ‖u - v‖ ^ 2 :=
        mul_nonneg (mul_nonneg hβ0 h1β) (sq_nonneg _)
      rw [norm_sub_sq_real] at hsub
      rw [hrec, hexp]
      nlinarith
    have hm_int : Integrable (fun ω ↦ ‖adam.firstMoment k ω‖ ^ 2) μ :=
      ((memLp_norm_iff (adam.measurable_firstMoment hG hSample k).aestronglyMeasurable).mpr
        (adam.memLp_firstMoment μ f hf hG hSample hIndep hUnbiased hVar hGradNorm k)).integrable_sq
    have hm1_int : Integrable (fun ω ↦ ‖adam.firstMoment (k + 1) ω‖ ^ 2) μ :=
      ((memLp_norm_iff (adam.measurable_firstMoment hG hSample (k + 1)).aestronglyMeasurable).mpr
        (adam.memLp_firstMoment μ f hf hG hSample hIndep hUnbiased hVar hGradNorm
          (k + 1))).integrable_sq
    obtain ⟨hg_int, hg_le⟩ := adam.integral_norm_grad_sq_le μ f hf hG hSample hIndep hUnbiased
      hVar (k + 1) (hGradNorm (k + 1))
    have hint : ∫ ω, ‖adam.firstMoment (k + 1) ω‖ ^ 2 ∂μ ≤
        ∫ ω, (β * ‖adam.firstMoment k ω‖ ^ 2 + (1 - β) * ‖adam.grad (k + 1) ω‖ ^ 2) ∂μ :=
      integral_mono hm1_int ((hm_int.const_mul β).add (hg_int.const_mul (1 - β))) hconv
    rw [integral_add (hm_int.const_mul β) (hg_int.const_mul (1 - β)),
      integral_const_mul, integral_const_mul] at hint
    calc
      ∫ ω, ‖adam.firstMoment (k + 1) ω‖ ^ 2 ∂μ
          ≤ β * ∫ ω, ‖adam.firstMoment k ω‖ ^ 2 ∂μ +
              (1 - β) * ∫ ω, ‖adam.grad (k + 1) ω‖ ^ 2 ∂μ := hint
      _ ≤ β * (σ ^ 2 / b + G ^ 2) + (1 - β) * (σ ^ 2 / b + G ^ 2) :=
            add_le_add (mul_le_mul_of_nonneg_left ih hβ0) (mul_le_mul_of_nonneg_left hg_le h1β)
      _ = σ ^ 2 / b + G ^ 2 := by ring

/-- First-moment `L¹` bound `𝔼[‖m_k‖] ≤ √(σ^2 / b + G^2)`. -/
theorem StochasticAdam.integral_norm_firstMoment_le
    {σ G : ℝ} (hf : ContDiff ℝ 1 f)
    (hG : Measurable (Function.uncurry adam.gradOracle))
    (hSample : ∀ k i, Measurable (adam.sample k i))
    (hIndep : iIndepFun (fun p : ℕ × Fin b ↦ adam.sample p.1 p.2) μ)
    (hUnbiased : ∀ (θ : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ adam.gradOracle θ (adam.sample k i ω)) μ ∧
      ∫ ω, adam.gradOracle θ (adam.sample k i ω) ∂μ = gradient f θ)
    (hVar : ∀ (θ : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ ‖adam.gradOracle θ (adam.sample k i ω) - gradient f θ‖ ^ 2) μ ∧
      ∫ ω, ‖adam.gradOracle θ (adam.sample k i ω) - gradient f θ‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hGradNorm : ∀ k ω, ‖gradient f (adam.params k ω)‖ ≤ G)
    (hβ1_0 : ∀ j, 0 ≤ adam.beta1 j) (hβ1_1 : ∀ j, adam.beta1 j ≤ 1) (k : ℕ) :
    ∫ ω, ‖adam.firstMoment k ω‖ ∂μ ≤ Real.sqrt (σ ^ 2 / b + G ^ 2) := by
  have hm_L2 := adam.memLp_firstMoment μ f hf hG hSample hIndep hUnbiased hVar hGradNorm k
  have hm_norm_L2 : MemLp (fun ω ↦ ‖adam.firstMoment k ω‖) 2 μ :=
    (memLp_norm_iff (adam.measurable_firstMoment hG hSample k).aestronglyMeasurable).mpr hm_L2
  exact integral_le_sqrt_of_integral_sq_le μ
    (hm_L2.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).norm hm_norm_L2.integrable_sq
    (adam.lem_bdd_firstMoment μ f hf hG hSample hIndep hUnbiased hVar hGradNorm hβ1_0 hβ1_1 k)

/-- Pre-update first-moment `L¹` bound `𝔼[‖m_{k-1}‖] ≤ √(σ^2 / b + G^2)` for all `k : ℕ`. -/
theorem StochasticAdam.integral_norm_firstMomentPrev_le
    {σ G : ℝ} (hf : ContDiff ℝ 1 f)
    (hG : Measurable (Function.uncurry adam.gradOracle))
    (hSample : ∀ k i, Measurable (adam.sample k i))
    (hIndep : iIndepFun (fun p : ℕ × Fin b ↦ adam.sample p.1 p.2) μ)
    (hUnbiased : ∀ (θ : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ adam.gradOracle θ (adam.sample k i ω)) μ ∧
      ∫ ω, adam.gradOracle θ (adam.sample k i ω) ∂μ = gradient f θ)
    (hVar : ∀ (θ : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ ‖adam.gradOracle θ (adam.sample k i ω) - gradient f θ‖ ^ 2) μ ∧
      ∫ ω, ‖adam.gradOracle θ (adam.sample k i ω) - gradient f θ‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hGradNorm : ∀ k ω, ‖gradient f (adam.params k ω)‖ ≤ G)
    (hβ1_0 : ∀ j, 0 ≤ adam.beta1 j) (hβ1_1 : ∀ j, adam.beta1 j ≤ 1) :
    ∀ k : ℕ, ∫ ω, ‖adam.firstMomentPrev k ω‖ ∂μ ≤ Real.sqrt (σ ^ 2 / b + G ^ 2)
  | 0 => by
    simp only [StochasticAdam.firstMomentPrev_zero, norm_zero, integral_zero]
    exact Real.sqrt_nonneg _
  | k + 1 => by
    simp only [StochasticAdam.firstMomentPrev_succ]
    exact adam.integral_norm_firstMoment_le μ f hf hG hSample hIndep hUnbiased hVar hGradNorm
      hβ1_0 hβ1_1 k

/-- Second inequality of Lemma A.2 (`\label{lem:bdd}`, `arXiv:2206.13290v1` lines 1016--1018):
`𝔼[‖d_k‖_{H_k}^2] ≤ (√(1 - β_{2k}^{k+1}) / ((1 - β_{1k}^{k+1})^2 √v_*)) * (σ^2 / b + G^2)`. -/
theorem StochasticAdam.lem_bdd_updateDir
    {σ G : ℝ} (hf : ContDiff ℝ 1 f)
    (hG : Measurable (Function.uncurry adam.gradOracle))
    (hSample : ∀ k i, Measurable (adam.sample k i))
    (hIndep : iIndepFun (fun p : ℕ × Fin b ↦ adam.sample p.1 p.2) μ)
    (hUnbiased : ∀ (θ : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ adam.gradOracle θ (adam.sample k i ω)) μ ∧
      ∫ ω, adam.gradOracle θ (adam.sample k i ω) ∂μ = gradient f θ)
    (hVar : ∀ (θ : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ ‖adam.gradOracle θ (adam.sample k i ω) - gradient f θ‖ ^ 2) μ ∧
      ∫ ω, ‖adam.gradOracle θ (adam.sample k i ω) - gradient f θ‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hGradNorm : ∀ k ω, ‖gradient f (adam.params k ω)‖ ≤ G)
    (hβ1_0 : ∀ j, 0 ≤ adam.beta1 j) (hβ1_1 : ∀ j, adam.beta1 j ≤ 1)
    (hβ2_0 : ∀ j, 0 ≤ adam.beta2 j) (hβ2_1 : ∀ j, adam.beta2 j < 1)
    (hvStar : 0 < adam.secondMomentInf) (k : ℕ)
    (hden1 : 1 - adam.beta1 k ^ (k + 1) ≠ 0) :
    ∫ ω, diagNormSq (adam.precDiag k ω) (adam.updateDir k ω) ∂μ ≤
      Real.sqrt (1 - adam.beta2 k ^ (k + 1)) /
        ((1 - adam.beta1 k ^ (k + 1)) ^ 2 * Real.sqrt adam.secondMomentInf) *
        (σ ^ 2 / b + G ^ 2) := by
  have hIntDir := adam.integrable_diagNormSq_updateDir μ f hf hG hSample hIndep hUnbiased hVar
    hGradNorm hβ2_0 hβ2_1 hvStar k hden1
  have hm_L2 : MemLp (fun ω ↦ ‖adam.firstMoment k ω‖) 2 μ :=
    (memLp_norm_iff (adam.measurable_firstMoment hG hSample k).aestronglyMeasurable).mpr
      (adam.memLp_firstMoment μ f hf hG hSample hIndep hUnbiased hVar hGradNorm k)
  let c : ℝ := Real.sqrt (1 - adam.beta2 k ^ (k + 1)) /
    ((1 - adam.beta1 k ^ (k + 1)) ^ 2 * Real.sqrt adam.secondMomentInf)
  have hc_nn : 0 ≤ c := div_nonneg (Real.sqrt_nonneg _)
    (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))
  have hint : ∫ ω, diagNormSq (adam.precDiag k ω) (adam.updateDir k ω) ∂μ ≤
      ∫ ω, c * ‖adam.firstMoment k ω‖ ^ 2 ∂μ :=
    integral_mono hIntDir (hm_L2.integrable_sq.const_mul c) fun ω ↦
      adam.diagNormSq_updateDir_le hβ2_0 hβ2_1 hvStar k ω hden1
  rw [integral_const_mul] at hint
  exact hint.trans (mul_le_mul_of_nonneg_left
    (adam.lem_bdd_firstMoment μ f hf hG hSample hIndep hUnbiased hVar hGradNorm hβ1_0 hβ1_1 k)
    hc_nn)

/-- Lemma A.2 (`\label{lem:bdd}`, `arXiv:2206.13290v1` lines 1010--1021): combined moment and
weighted search-direction bounds. -/
theorem StochasticAdam.lem_bdd
    {σ G : ℝ} (hf : ContDiff ℝ 1 f)
    (hG : Measurable (Function.uncurry adam.gradOracle))
    (hSample : ∀ k i, Measurable (adam.sample k i))
    (hIndep : iIndepFun (fun p : ℕ × Fin b ↦ adam.sample p.1 p.2) μ)
    (hUnbiased : ∀ (θ : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ adam.gradOracle θ (adam.sample k i ω)) μ ∧
      ∫ ω, adam.gradOracle θ (adam.sample k i ω) ∂μ = gradient f θ)
    (hVar : ∀ (θ : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ ‖adam.gradOracle θ (adam.sample k i ω) - gradient f θ‖ ^ 2) μ ∧
      ∫ ω, ‖adam.gradOracle θ (adam.sample k i ω) - gradient f θ‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hGradNorm : ∀ k ω, ‖gradient f (adam.params k ω)‖ ≤ G)
    (hβ1_0 : ∀ j, 0 ≤ adam.beta1 j) (hβ1_1 : ∀ j, adam.beta1 j ≤ 1)
    (hβ2_0 : ∀ j, 0 ≤ adam.beta2 j) (hβ2_1 : ∀ j, adam.beta2 j < 1)
    (hvStar : 0 < adam.secondMomentInf) (k : ℕ)
    (hden1 : 1 - adam.beta1 k ^ (k + 1) ≠ 0) :
    ∫ ω, ‖adam.firstMoment k ω‖ ^ 2 ∂μ ≤ σ ^ 2 / b + G ^ 2 ∧
    ∫ ω, diagNormSq (adam.precDiag k ω) (adam.updateDir k ω) ∂μ ≤
      Real.sqrt (1 - adam.beta2 k ^ (k + 1)) /
        ((1 - adam.beta1 k ^ (k + 1)) ^ 2 * Real.sqrt adam.secondMomentInf) *
        (σ ^ 2 / b + G ^ 2) :=
  ⟨adam.lem_bdd_firstMoment μ f hf hG hSample hIndep hUnbiased hVar hGradNorm hβ1_0 hβ1_1 k,
    adam.lem_bdd_updateDir μ f hf hG hSample hIndep hUnbiased hVar hGradNorm hβ1_0 hβ1_1
      hβ2_0 hβ2_1 hvStar k hden1⟩

/-- Sharp constant-`β₁` search-direction bound cancelling `(1 - β₁^{k+1})^2`:
`𝔼[‖d_k‖_{H_k}^2] ≤ (√(1 - β_{2k}^{k+1}) / √v_*) * (σ^2 / b + G^2)`. -/
theorem StochasticAdam.integral_diagNormSq_updateDir_le_of_const_beta1
    {σ G β₁ : ℝ} (hf : ContDiff ℝ 1 f)
    (hG : Measurable (Function.uncurry adam.gradOracle))
    (hSample : ∀ k i, Measurable (adam.sample k i))
    (hIndep : iIndepFun (fun p : ℕ × Fin b ↦ adam.sample p.1 p.2) μ)
    (hUnbiased : ∀ (θ : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ adam.gradOracle θ (adam.sample k i ω)) μ ∧
      ∫ ω, adam.gradOracle θ (adam.sample k i ω) ∂μ = gradient f θ)
    (hVar : ∀ (θ : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ ‖adam.gradOracle θ (adam.sample k i ω) - gradient f θ‖ ^ 2) μ ∧
      ∫ ω, ‖adam.gradOracle θ (adam.sample k i ω) - gradient f θ‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hGradNorm : ∀ k ω, ‖gradient f (adam.params k ω)‖ ≤ G)
    (hβ1_eq : adam.beta1 = constLr β₁) (hβ1_0 : 0 ≤ β₁) (hβ1_1 : β₁ < 1)
    (hβ2_0 : ∀ j, 0 ≤ adam.beta2 j) (hβ2_1 : ∀ j, adam.beta2 j < 1)
    (hvStar : 0 < adam.secondMomentInf) (k : ℕ) :
    ∫ ω, diagNormSq (adam.precDiag k ω) (adam.updateDir k ω) ∂μ ≤
      Real.sqrt (1 - adam.beta2 k ^ (k + 1)) / Real.sqrt adam.secondMomentInf *
        (σ ^ 2 / b + G ^ 2) := by
  have hden1 : 1 - adam.beta1 k ^ (k + 1) ≠ 0 := by
    rw [hβ1_eq, constLr_apply]
    exact (sub_pos.mpr (pow_lt_one₀ hβ1_0 hβ1_1 (Nat.succ_ne_zero k))).ne'
  have hIntDir := adam.integrable_diagNormSq_updateDir μ f hf hG hSample hIndep hUnbiased hVar
    hGradNorm hβ2_0 hβ2_1 hvStar k hden1
  have hm_L2 : MemLp (fun ω ↦ ‖adam.firstMoment k ω‖) 2 μ :=
    (memLp_norm_iff (adam.measurable_firstMoment hG hSample k).aestronglyMeasurable).mpr
      (adam.memLp_firstMoment μ f hf hG hSample hIndep hUnbiased hVar hGradNorm k)
  let c : ℝ := Real.sqrt (1 - adam.beta2 k ^ (k + 1)) /
    ((1 - adam.beta1 k ^ (k + 1)) ^ 2 * Real.sqrt adam.secondMomentInf)
  have hc_nn : 0 ≤ c := div_nonneg (Real.sqrt_nonneg _)
    (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))
  have hint : ∫ ω, diagNormSq (adam.precDiag k ω) (adam.updateDir k ω) ∂μ ≤
      ∫ ω, c * ‖adam.firstMoment k ω‖ ^ 2 ∂μ :=
    integral_mono hIntDir (hm_L2.integrable_sq.const_mul c) fun ω ↦
      adam.diagNormSq_updateDir_le hβ2_0 hβ2_1 hvStar k ω hden1
  rw [integral_const_mul] at hint
  have hm_pow := adam.integral_norm_firstMoment_sq_le_pow μ f hf hG hSample hIndep hUnbiased
    hVar hGradNorm hβ1_eq hβ1_0 hβ1_1 k
  refine (hint.trans (mul_le_mul_of_nonneg_left hm_pow hc_nn)).trans_eq ?_
  have hw_ne : 1 - β₁ ^ (k + 1) ≠ 0 :=
    (sub_pos.mpr (pow_lt_one₀ hβ1_0 hβ1_1 (Nat.succ_ne_zero k))).ne'
  have hv_ne : Real.sqrt adam.secondMomentInf ≠ 0 := (Real.sqrt_pos.mpr hvStar).ne'
  dsimp only [c]
  rw [hβ1_eq, constLr_apply]
  field_simp [hw_ne, hv_ne]

/-- Lemma A.3 (`\label{lem:2}`, `arXiv:2206.13290v1` lines 1106--1119): upper bound on
`𝔼[⟪θ_k - θ, m_{k-1}⟫]` under `(S1)`--`(S3)` and `(A1)`--`(A2)`. -/
theorem StochasticAdam.lem_2 [NeZero d]
    {σ G B D : ℝ} (hf : ContDiff ℝ 1 f)
    (hG : Measurable (Function.uncurry adam.gradOracle))
    (hSample : ∀ k i, Measurable (adam.sample k i))
    (hIndep : iIndepFun (fun p : ℕ × Fin b ↦ adam.sample p.1 p.2) μ)
    (hUnbiased : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ adam.gradOracle θ' (adam.sample k i ω)) μ ∧
      ∫ ω, adam.gradOracle θ' (adam.sample k i ω) ∂μ = gradient f θ')
    (hVar : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2) μ ∧
      ∫ ω, ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hGradNorm : ∀ k ω, ‖gradient f (adam.params k ω)‖ ≤ G)
    (hBatchNorm : ∀ k ω, ‖adam.grad k ω‖ ≤ B)
    (hβ1_0 : ∀ j, 0 ≤ adam.beta1 j) (hβ1_1 : ∀ j, adam.beta1 j < 1)
    (hβ2_0 : ∀ j, 0 ≤ adam.beta2 j) (hβ2_1 : ∀ j, adam.beta2 j < 1)
    (hvStar : 0 < adam.secondMomentInf) (k : ℕ)
    (hlr_pos : 0 < adam.lr k) (hβ1k_pos : 0 < adam.beta1 k)
    (θ : EuclideanSpace ℝ (Fin d)) (hD : ∀ j ω, ‖adam.params j ω - θ‖ ≤ D) :
    ∫ ω, ⟪adam.params k ω - θ, adam.firstMomentPrev k ω⟫_ℝ ∂μ ≤
      D * adam.gradSqSup ^ ((1 : ℝ) / 4) /
          (adam.secondMomentInf ^ ((1 : ℝ) / 4) * adam.beta1 k) *
        Real.sqrt (σ ^ 2 / b + G ^ 2) +
      adam.lr k * Real.sqrt (1 - adam.beta2 k ^ (k + 1)) /
          (2 * Real.sqrt adam.secondMomentInf * adam.beta1 k *
            (1 - adam.beta1 k ^ (k + 1))) *
        (σ ^ 2 / b + G ^ 2) +
      D * G * ((1 - adam.beta1 k) / adam.beta1 k) := by
  have hne : Nonempty Ω := Measure.nonempty_of_neZero μ
  obtain ⟨ω₀⟩ := hne
  have hD0 : 0 ≤ D := le_trans (norm_nonneg _) (hD 0 ω₀)
  have hG0 : 0 ≤ G := le_trans (norm_nonneg _) (hGradNorm 0 ω₀)
  have hM0 : 0 ≤ adam.gradSqSup :=
    le_trans (sq_nonneg _) (adam.grad_sq_le_gradSqSup hBatchNorm 0 ω₀ ⟨0, NeZero.pos d⟩)
  let tb1 : ℝ := 1 - adam.beta1 k ^ (k + 1)
  let tb2 : ℝ := 1 - adam.beta2 k ^ (k + 1)
  have htb1 : 0 < tb1 := sub_pos.mpr (pow_lt_one₀ (hβ1_0 k) (hβ1_1 k) (Nat.succ_ne_zero k))
  have htb2 : 0 < tb2 := sub_pos.mpr (pow_lt_one₀ (hβ2_0 k) (hβ2_1 k) (Nat.succ_ne_zero k))
  have hlem1 := adam.lem_1_of_bounded μ f hf hG hSample hIndep hUnbiased hVar hGradNorm
    hBatchNorm hβ2_0 hβ2_1 hvStar k htb1.ne' θ hD
  have hneg_prev : ∫ ω, ⟪θ - adam.params k ω, adam.firstMomentPrev k ω⟫_ℝ ∂μ =
      -∫ ω, ⟪adam.params k ω - θ, adam.firstMomentPrev k ω⟫_ℝ ∂μ := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [← inner_neg_left, neg_sub]
  let ak : ℝ := tb1 / (2 * adam.lr k * adam.beta1 k) *
    (∫ ω, diagNormSq (adam.precDiag k ω) (adam.params k ω - θ) ∂μ -
      ∫ ω, diagNormSq (adam.precDiag k ω) (adam.params (k + 1) ω - θ) ∂μ)
  let bk : ℝ := adam.lr k * tb1 / (2 * adam.beta1 k) *
    ∫ ω, diagNormSq (adam.precDiag k ω) (adam.updateDir k ω) ∂μ
  let ck : ℝ := (1 - adam.beta1 k) / adam.beta1 k *
    ∫ ω, ⟪θ - adam.params k ω, gradient f (adam.params k ω)⟫_ℝ ∂μ
  have hkey : ∫ ω, ⟪adam.params k ω - θ, adam.firstMomentPrev k ω⟫_ℝ ∂μ = ak + bk + ck := by
    dsimp only [ak, bk, ck, tb1] at *
    rw [hneg_prev] at hlem1
    have hlr_ne : adam.lr k ≠ 0 := hlr_pos.ne'
    have hβ_ne : adam.beta1 k ≠ 0 := hβ1k_pos.ne'
    have htb1_ne : 1 - adam.beta1 k ^ (k + 1) ≠ 0 := htb1.ne'
    field_simp [hlr_ne, hβ_ne, htb1_ne] at hlem1 ⊢
    linarith
  have hIntCurr : Integrable (fun ω ↦ diagNormSq (adam.precDiag k ω) (adam.params k ω - θ)) μ :=
    adam.integrable_diagNormSq μ hG hSample hβ2_0 hβ2_1 hBatchNorm k
      ((adam.measurable_params hG hSample k).sub measurable_const) (hD k)
  have hIntNext :
      Integrable (fun ω ↦ diagNormSq (adam.precDiag k ω) (adam.params (k + 1) ω - θ)) μ :=
    adam.integrable_diagNormSq μ hG hSample hβ2_0 hβ2_1 hBatchNorm k
      ((adam.measurable_params hG hSample (k + 1)).sub measurable_const) (hD (k + 1))
  have hIntDir := adam.integrable_diagNormSq_updateDir μ f hf hG hSample hIndep hUnbiased hVar
    hGradNorm hβ2_0 hβ2_1 hvStar k htb1.ne'
  have hDirNorm_meas : Measurable (fun ω ↦ diagNorm (adam.precDiag k ω) (adam.updateDir k ω)) := by
    simp_rw [diagNorm_def]
    exact Real.continuous_sqrt.measurable.comp
      (adam.measurable_diagNormSq hG hSample k (adam.measurable_updateDir hG hSample k))
  have hDirNorm_int : Integrable (fun ω ↦ diagNorm (adam.precDiag k ω) (adam.updateDir k ω)) μ := by
    refine ((integrable_const 1).add hIntDir).mono' hDirNorm_meas.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    have hnn := diagNorm_nonneg (adam.precDiag k ω) (adam.updateDir k ω)
    have hsq := sq_diagNorm (adam.precDiag_nonneg k ω) (adam.updateDir k ω)
    rw [Real.norm_of_nonneg hnn]
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (diagNorm (adam.precDiag k ω) (adam.updateDir k ω) - 1 / 2)]
  have hDirNorm_sq_int :
      Integrable (fun ω ↦ diagNorm (adam.precDiag k ω) (adam.updateDir k ω) ^ 2) μ := by
    simpa only [sq_diagNorm (adam.precDiag_nonneg k _) (adam.updateDir k _)] using hIntDir
  have hw_ub : ∀ ω i, adam.precDiag k ω i ≤ (adam.gradSqSup / tb2) ^ ((1 : ℝ) / 4) *
      (adam.gradSqSup / tb2) ^ ((1 : ℝ) / 4) := by
    intro ω i
    have h1 : (adam.secondMomentHat k ω).ofLp i ≤ adam.gradSqSup / tb2 :=
      adam.secondMomentHat_le_gradSqSup_div hβ2_0 hβ2_1 hBatchNorm k ω i
    rw [StochasticAdam.precDiag_def]
    have h2 : Real.sqrt (adam.gradSqSup / tb2) =
        (adam.gradSqSup / tb2) ^ ((1 : ℝ) / 4) * (adam.gradSqSup / tb2) ^ ((1 : ℝ) / 4) := by
      have hdiv_nn : 0 ≤ adam.gradSqSup / tb2 := div_nonneg hM0 htb2.le
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add' hdiv_nn (by norm_num)]
      norm_num
    rw [← h2]
    exact Real.sqrt_le_sqrt h1
  let rM : ℝ := (adam.gradSqSup / tb2) ^ ((1 : ℝ) / 4)
  have hrM_nn : 0 ≤ rM := Real.rpow_nonneg (div_nonneg hM0 htb2.le) _
  have hnorm_curr : ∀ ω, diagNorm (adam.precDiag k ω) (adam.params k ω - θ) ≤ D * rM := by
    intro ω
    have h1 := diagNorm_le_sqrt_mul_norm (adam.precDiag_nonneg k ω) (mul_nonneg hrM_nn hrM_nn)
      (hw_ub ω) (adam.params k ω - θ)
    rw [Real.sqrt_mul_self hrM_nn] at h1
    exact h1.trans (by nlinarith [hD k ω, hrM_nn])
  have hnorm_next : ∀ ω, diagNorm (adam.precDiag k ω) (adam.params (k + 1) ω - θ) ≤ D * rM := by
    intro ω
    have h1 := diagNorm_le_sqrt_mul_norm (adam.precDiag_nonneg k ω)
      (mul_nonneg hrM_nn hrM_nn) (hw_ub ω) (adam.params (k + 1) ω - θ)
    rw [Real.sqrt_mul_self hrM_nn] at h1
    exact h1.trans (by nlinarith [hD (k + 1) ω, hrM_nn])
  have hdiff_pt : ∀ ω,
      diagNormSq (adam.precDiag k ω) (adam.params k ω - θ) -
        diagNormSq (adam.precDiag k ω) (adam.params (k + 1) ω - θ) ≤
      2 * D * rM * adam.lr k * diagNorm (adam.precDiag k ω) (adam.updateDir k ω) := by
    intro ω
    have hw := adam.precDiag_nonneg k ω
    rw [← sq_diagNorm hw (adam.params k ω - θ), ← sq_diagNorm hw (adam.params (k + 1) ω - θ)]
    set n1 := diagNorm (adam.precDiag k ω) (adam.params k ω - θ)
    set n2 := diagNorm (adam.precDiag k ω) (adam.params (k + 1) ω - θ)
    have hsum_le : n1 + n2 ≤ 2 * D * rM := by linarith [hnorm_curr ω, hnorm_next ω]
    have hsum_nn : 0 ≤ n1 + n2 := add_nonneg (diagNorm_nonneg _ _) (diagNorm_nonneg _ _)
    have hsub_eq : (adam.params k ω - θ) - (adam.params (k + 1) ω - θ) =
        -(adam.lr k) • adam.updateDir k ω := by
      rw [adam.params_succ_eq_add_smul_updateDir k ω]
      ext i
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, neg_mul]
      ring
    have hstep_norm : diagNorm (adam.precDiag k ω)
        ((adam.params k ω - θ) - (adam.params (k + 1) ω - θ)) =
        adam.lr k * diagNorm (adam.precDiag k ω) (adam.updateDir k ω) := by
      rw [hsub_eq, diagNorm_def, diagNormSq_def, diagInner_smul_left, diagInner_smul_right,
        ← diagNormSq_def]
      have hsq : -(adam.lr k) * (-(adam.lr k) *
          diagNormSq (adam.precDiag k ω) (adam.updateDir k ω)) =
          adam.lr k ^ 2 * diagNormSq (adam.precDiag k ω) (adam.updateDir k ω) := by ring
      rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hlr_pos.le, ← diagNorm_def]
    have hrev := (le_abs_self _).trans
      (abs_diagNorm_sub_le hw (adam.params k ω - θ) (adam.params (k + 1) ω - θ))
    rw [hstep_norm] at hrev
    have hfac : n1 ^ 2 - n2 ^ 2 = (n1 + n2) * (n1 - n2) := by ring
    rw [hfac]
    calc
      (n1 + n2) * (n1 - n2)
          ≤ (n1 + n2) * (adam.lr k * diagNorm (adam.precDiag k ω) (adam.updateDir k ω)) :=
            mul_le_mul_of_nonneg_left hrev hsum_nn
      _ ≤ (2 * D * rM) * (adam.lr k * diagNorm (adam.precDiag k ω) (adam.updateDir k ω)) :=
            mul_le_mul_of_nonneg_right hsum_le (mul_nonneg hlr_pos.le (diagNorm_nonneg _ _))
      _ = 2 * D * rM * adam.lr k * diagNorm (adam.precDiag k ω) (adam.updateDir k ω) := by ring
  have hint_diff : ∫ ω, diagNormSq (adam.precDiag k ω) (adam.params k ω - θ) ∂μ -
      ∫ ω, diagNormSq (adam.precDiag k ω) (adam.params (k + 1) ω - θ) ∂μ ≤
      2 * D * rM * adam.lr k * ∫ ω, diagNorm (adam.precDiag k ω) (adam.updateDir k ω) ∂μ := by
    rw [← integral_sub hIntCurr hIntNext, ← integral_const_mul]
    exact integral_mono (hIntCurr.sub hIntNext) (hDirNorm_int.const_mul _) hdiff_pt
  have hb_dir : ∫ ω, diagNormSq (adam.precDiag k ω) (adam.updateDir k ω) ∂μ ≤
      Real.sqrt tb2 / (tb1 ^ 2 * Real.sqrt adam.secondMomentInf) * (σ ^ 2 / b + G ^ 2) :=
    adam.lem_bdd_updateDir μ f hf hG hSample hIndep hUnbiased hVar hGradNorm
      hβ1_0 (fun j ↦ (hβ1_1 j).le) hβ2_0 hβ2_1 hvStar k htb1.ne'
  have hjensen : ∫ ω, diagNorm (adam.precDiag k ω) (adam.updateDir k ω) ∂μ ≤
      tb2 ^ ((1 : ℝ) / 4) / (tb1 * adam.secondMomentInf ^ ((1 : ℝ) / 4)) *
        Real.sqrt (σ ^ 2 / b + G ^ 2) := by
    have h1 := integral_le_sqrt_of_integral_sq_le μ
      hDirNorm_int hDirNorm_sq_int
      (by simpa only [sq_diagNorm (adam.precDiag_nonneg k _) (adam.updateDir k _)] using hb_dir)
    refine h1.trans_eq ?_
    rw [Real.sqrt_mul (div_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))),
      Real.sqrt_div (Real.sqrt_nonneg _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq htb1.le]
    have hq2 : Real.sqrt (Real.sqrt tb2) = tb2 ^ ((1 : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul htb2.le]
      norm_num
    have hqv : Real.sqrt (Real.sqrt adam.secondMomentInf) =
        adam.secondMomentInf ^ ((1 : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hvStar.le]
      norm_num
    rw [hq2, hqv]
  have hak_le : ak ≤ D * adam.gradSqSup ^ ((1 : ℝ) / 4) /
      (adam.secondMomentInf ^ ((1 : ℝ) / 4) * adam.beta1 k) *
      Real.sqrt (σ ^ 2 / b + G ^ 2) := by
    have hc1 : 0 ≤ tb1 / (2 * adam.lr k * adam.beta1 k) := by positivity
    have ha1 : ak ≤ tb1 / (2 * adam.lr k * adam.beta1 k) *
        (2 * D * rM * adam.lr k *
          (tb2 ^ ((1 : ℝ) / 4) / (tb1 * adam.secondMomentInf ^ ((1 : ℝ) / 4)) *
            Real.sqrt (σ ^ 2 / b + G ^ 2))) := by
      dsimp only [ak]
      exact mul_le_mul_of_nonneg_left
        (hint_diff.trans (mul_le_mul_of_nonneg_left hjensen (by positivity))) hc1
    refine ha1.trans_eq ?_
    have hrM_eq : rM = adam.gradSqSup ^ ((1 : ℝ) / 4) / tb2 ^ ((1 : ℝ) / 4) :=
      Real.div_rpow hM0 htb2.le _
    have htb2_ne : tb2 ^ ((1 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos htb2 _).ne'
    have hv4_ne : adam.secondMomentInf ^ ((1 : ℝ) / 4) ≠ 0 :=
      (Real.rpow_pos_of_pos hvStar _).ne'
    rw [hrM_eq]
    field_simp [hlr_pos.ne', hβ1k_pos.ne', htb1.ne', htb2_ne, hv4_ne]
  have hbk_le : bk ≤ adam.lr k * Real.sqrt tb2 /
      (2 * Real.sqrt adam.secondMomentInf * adam.beta1 k * tb1) *
      (σ ^ 2 / b + G ^ 2) := by
    dsimp only [bk]
    have h1 := mul_le_mul_of_nonneg_left hb_dir
      (by positivity : 0 ≤ adam.lr k * tb1 / (2 * adam.beta1 k))
    refine h1.trans_eq ?_
    have hv2_ne : Real.sqrt adam.secondMomentInf ≠ 0 := (Real.sqrt_pos.mpr hvStar).ne'
    field_simp [hβ1k_pos.ne', htb1.ne', hv2_ne]
  have hck_le : ck ≤ D * G * ((1 - adam.beta1 k) / adam.beta1 k) := by
    dsimp only [ck]
    obtain ⟨_, hfull_int, _⟩ := adam.integral_inner_param_sub_grad_eq μ f hf hG hSample
      hIndep hUnbiased hVar k θ (hD k)
    have hcs_int : ∫ ω, ⟪θ - adam.params k ω, gradient f (adam.params k ω)⟫_ℝ ∂μ ≤ D * G := by
      calc
        ∫ ω, ⟪θ - adam.params k ω, gradient f (adam.params k ω)⟫_ℝ ∂μ
            ≤ ∫ _ω : Ω, D * G ∂μ := by
              refine integral_mono hfull_int (integrable_const _) fun ω ↦ ?_
              refine (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans ?_)
              rw [norm_sub_rev]
              exact mul_le_mul (hD k ω) (hGradNorm k ω) (norm_nonneg _) hD0
        _ = D * G := by rw [integral_const, probReal_univ, one_smul]
    have hcoeff_nn : 0 ≤ (1 - adam.beta1 k) / adam.beta1 k :=
      div_nonneg (sub_nonneg.mpr (hβ1_1 k).le) hβ1k_pos.le
    nlinarith
  rw [hkey]
  dsimp only [tb1, tb2] at hbk_le
  linarith

/-- One-step moment-shift inequality `\eqref{ineq_1}` (`arXiv:2206.13290v1` lines 1303--1314):
`𝔼[⟪θ_k - θ, m_k⟫] ≤ 𝔼[⟪θ_k - θ, m_{k-1}⟫] + (1 - β_{1k}) D(θ) (B + √(σ^2 / b + G^2))`. -/
theorem StochasticAdam.firstMoment_inner_sub_prev_le
    {σ G B D : ℝ} (hf : ContDiff ℝ 1 f)
    (hG : Measurable (Function.uncurry adam.gradOracle))
    (hSample : ∀ k i, Measurable (adam.sample k i))
    (hIndep : iIndepFun (fun p : ℕ × Fin b ↦ adam.sample p.1 p.2) μ)
    (hUnbiased : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ adam.gradOracle θ' (adam.sample k i ω)) μ ∧
      ∫ ω, adam.gradOracle θ' (adam.sample k i ω) ∂μ = gradient f θ')
    (hVar : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2) μ ∧
      ∫ ω, ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hGradNorm : ∀ k ω, ‖gradient f (adam.params k ω)‖ ≤ G)
    (hBatchNorm : ∀ k ω, ‖adam.grad k ω‖ ≤ B)
    (hβ1_0 : ∀ j, 0 ≤ adam.beta1 j) (hβ1_1 : ∀ j, adam.beta1 j ≤ 1)
    (k : ℕ) (θ : EuclideanSpace ℝ (Fin d)) (hD : ∀ ω, ‖adam.params k ω - θ‖ ≤ D) :
    ∫ ω, ⟪adam.params k ω - θ, adam.firstMoment k ω⟫_ℝ ∂μ ≤
      ∫ ω, ⟪adam.params k ω - θ, adam.firstMomentPrev k ω⟫_ℝ ∂μ +
        (1 - adam.beta1 k) * D * (B + Real.sqrt (σ ^ 2 / b + G ^ 2)) := by
  obtain ⟨ω₀⟩ := Measure.nonempty_of_neZero μ
  have hD0 : 0 ≤ D := le_trans (norm_nonneg _) (hD ω₀)
  have h1β : 0 ≤ 1 - adam.beta1 k := sub_nonneg.mpr (hβ1_1 k)
  have hIntCurr : Integrable (fun ω ↦ ⟪adam.params k ω - θ, adam.firstMoment k ω⟫_ℝ) μ := by
    have h := (adam.integrable_inner_param_sub_of_memLp μ hG hSample k θ hD
      (adam.measurable_firstMoment hG hSample k)
      (adam.memLp_firstMoment μ f hf hG hSample hIndep hUnbiased hVar hGradNorm k)).neg
    refine h.congr (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Pi.neg_apply]
    rw [← inner_neg_left, neg_sub]
  have hIntPrev : Integrable (fun ω ↦ ⟪adam.params k ω - θ, adam.firstMomentPrev k ω⟫_ℝ) μ := by
    have h := (adam.integrable_inner_param_sub_of_memLp μ hG hSample k θ hD
      (adam.measurable_firstMomentPrev hG hSample k)
      (adam.memLp_firstMomentPrev μ f hf hG hSample hIndep hUnbiased hVar hGradNorm k)).neg
    refine h.congr (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Pi.neg_apply]
    rw [← inner_neg_left, neg_sub]
  have hmPrev_norm_int : Integrable (fun ω ↦ ‖adam.firstMomentPrev k ω‖) μ :=
    ((adam.memLp_firstMomentPrev μ f hf hG hSample hIndep hUnbiased hVar hGradNorm k).integrable
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)).norm
  have hpt : ∀ ω, ⟪adam.params k ω - θ, adam.firstMoment k ω⟫_ℝ ≤
      ⟪adam.params k ω - θ, adam.firstMomentPrev k ω⟫_ℝ +
        (1 - adam.beta1 k) * D * (B + ‖adam.firstMomentPrev k ω‖) := by
    intro ω
    have hsplit : ⟪adam.params k ω - θ, adam.firstMoment k ω⟫_ℝ =
        ⟪adam.params k ω - θ, adam.firstMomentPrev k ω⟫_ℝ +
          (1 - adam.beta1 k) *
            ⟪adam.params k ω - θ, adam.grad k ω - adam.firstMomentPrev k ω⟫_ℝ := by
      have h1 := adam.firstMoment_sub_firstMomentPrev k ω
      have h2 : adam.firstMoment k ω = adam.firstMomentPrev k ω +
          (1 - adam.beta1 k) • (adam.grad k ω - adam.firstMomentPrev k ω) :=
        eq_add_of_sub_eq' h1
      rw [h2, inner_add_right, inner_smul_right]
    rw [hsplit]
    have hcs := (le_abs_self _).trans
      (abs_real_inner_le_norm (adam.params k ω - θ) (adam.grad k ω - adam.firstMomentPrev k ω))
    have htri : ‖adam.grad k ω - adam.firstMomentPrev k ω‖ ≤
        B + ‖adam.firstMomentPrev k ω‖ := by
      have h := norm_sub_le (adam.grad k ω) (adam.firstMomentPrev k ω)
      linarith [hBatchNorm k ω]
    have hmul : ‖adam.params k ω - θ‖ * ‖adam.grad k ω - adam.firstMomentPrev k ω‖ ≤
        D * (B + ‖adam.firstMomentPrev k ω‖) :=
      mul_le_mul (hD ω) htri (norm_nonneg _) hD0
    nlinarith
  have hIntTail : Integrable (fun ω ↦
      (1 - adam.beta1 k) * D * (B + ‖adam.firstMomentPrev k ω‖)) μ :=
    ((integrable_const B).add hmPrev_norm_int).const_mul ((1 - adam.beta1 k) * D)
  have hint : ∫ ω, ⟪adam.params k ω - θ, adam.firstMoment k ω⟫_ℝ ∂μ ≤
      ∫ ω, (⟪adam.params k ω - θ, adam.firstMomentPrev k ω⟫_ℝ +
        (1 - adam.beta1 k) * D * (B + ‖adam.firstMomentPrev k ω‖)) ∂μ :=
    integral_mono hIntCurr (hIntPrev.add hIntTail) hpt
  rw [integral_add hIntPrev hIntTail, integral_const_mul,
    integral_add (integrable_const B) hmPrev_norm_int, integral_const, probReal_univ,
    one_smul] at hint
  have hm_le := adam.integral_norm_firstMomentPrev_le μ f hf hG hSample hIndep hUnbiased hVar
    hGradNorm hβ1_0 hβ1_1 k
  have hprod := mul_le_mul_of_nonneg_left (add_le_add_left hm_le B) (mul_nonneg h1β hD0)
  linarith

/-- Lemma A.4 (`\label{lem:2_1_1}`, `arXiv:2206.13290v1` lines 1261--1275): upper bound on
`𝔼[⟪θ_k - θ, m_k⟫]` under `(S1)`--`(S3)` and `(A1)`--`(A2)`. -/
theorem StochasticAdam.lem_2_1_1 [NeZero d]
    {σ G B D : ℝ} (hf : ContDiff ℝ 1 f)
    (hG : Measurable (Function.uncurry adam.gradOracle))
    (hSample : ∀ k i, Measurable (adam.sample k i))
    (hIndep : iIndepFun (fun p : ℕ × Fin b ↦ adam.sample p.1 p.2) μ)
    (hUnbiased : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ adam.gradOracle θ' (adam.sample k i ω)) μ ∧
      ∫ ω, adam.gradOracle θ' (adam.sample k i ω) ∂μ = gradient f θ')
    (hVar : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2) μ ∧
      ∫ ω, ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hGradNorm : ∀ k ω, ‖gradient f (adam.params k ω)‖ ≤ G)
    (hBatchNorm : ∀ k ω, ‖adam.grad k ω‖ ≤ B)
    (hβ1_0 : ∀ j, 0 ≤ adam.beta1 j) (hβ1_1 : ∀ j, adam.beta1 j < 1)
    (hβ2_0 : ∀ j, 0 ≤ adam.beta2 j) (hβ2_1 : ∀ j, adam.beta2 j < 1)
    (hvStar : 0 < adam.secondMomentInf) (k : ℕ)
    (hlr_pos : 0 < adam.lr k) (hβ1k_pos : 0 < adam.beta1 k)
    (θ : EuclideanSpace ℝ (Fin d)) (hD : ∀ j ω, ‖adam.params j ω - θ‖ ≤ D) :
    ∫ ω, ⟪adam.params k ω - θ, adam.firstMoment k ω⟫_ℝ ∂μ ≤
      D * adam.gradSqSup ^ ((1 : ℝ) / 4) /
          (adam.secondMomentInf ^ ((1 : ℝ) / 4) * adam.beta1 k) *
        Real.sqrt (σ ^ 2 / b + G ^ 2) +
      adam.lr k * Real.sqrt (1 - adam.beta2 k ^ (k + 1)) /
          (2 * Real.sqrt adam.secondMomentInf * adam.beta1 k *
            (1 - adam.beta1 k ^ (k + 1))) *
        (σ ^ 2 / b + G ^ 2) +
      D * G * ((1 - adam.beta1 k) / adam.beta1 k) +
      (1 - adam.beta1 k) * D * (B + Real.sqrt (σ ^ 2 / b + G ^ 2)) := by
  have h1 := adam.firstMoment_inner_sub_prev_le μ f hf hG hSample hIndep hUnbiased hVar
    hGradNorm hBatchNorm hβ1_0 (fun j ↦ (hβ1_1 j).le) k θ (hD k)
  have h2 := adam.lem_2 μ f hf hG hSample hIndep hUnbiased hVar hGradNorm hBatchNorm
    hβ1_0 hβ1_1 hβ2_0 hβ2_1 hvStar k hlr_pos hβ1k_pos θ hD
  linarith

/-- One-step gradient-to-moment inequality `\eqref{ineq_2}` (`arXiv:2206.13290v1`
lines 1378--1389):
`𝔼[⟪θ_k - θ, ∇f(θ_k)⟫] ≤ 𝔼[⟪θ_k - θ, m_k⟫] + (1/β_{1k} + 1 - β_{1k}) D(θ) (B + √(σ^2/b + G^2))`. -/
theorem StochasticAdam.grad_inner_sub_firstMoment_le
    {σ G B D : ℝ} (hf : ContDiff ℝ 1 f)
    (hG : Measurable (Function.uncurry adam.gradOracle))
    (hSample : ∀ k i, Measurable (adam.sample k i))
    (hIndep : iIndepFun (fun p : ℕ × Fin b ↦ adam.sample p.1 p.2) μ)
    (hUnbiased : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ adam.gradOracle θ' (adam.sample k i ω)) μ ∧
      ∫ ω, adam.gradOracle θ' (adam.sample k i ω) ∂μ = gradient f θ')
    (hVar : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2) μ ∧
      ∫ ω, ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hGradNorm : ∀ k ω, ‖gradient f (adam.params k ω)‖ ≤ G)
    (hBatchNorm : ∀ k ω, ‖adam.grad k ω‖ ≤ B)
    (hβ1_0 : ∀ j, 0 ≤ adam.beta1 j) (hβ1_1 : ∀ j, adam.beta1 j ≤ 1)
    (k : ℕ) (hβ1k_pos : 0 < adam.beta1 k)
    (θ : EuclideanSpace ℝ (Fin d)) (hD : ∀ ω, ‖adam.params k ω - θ‖ ≤ D) :
    ∫ ω, ⟪adam.params k ω - θ, gradient f (adam.params k ω)⟫_ℝ ∂μ ≤
      ∫ ω, ⟪adam.params k ω - θ, adam.firstMoment k ω⟫_ℝ ∂μ +
        (1 / adam.beta1 k + (1 - adam.beta1 k)) * D *
          (B + Real.sqrt (σ ^ 2 / b + G ^ 2)) := by
  obtain ⟨ω₀⟩ := Measure.nonempty_of_neZero μ
  have hD0 : 0 ≤ D := le_trans (norm_nonneg _) (hD ω₀)
  have h1β : 0 ≤ 1 - adam.beta1 k := sub_nonneg.mpr (hβ1_1 k)
  obtain ⟨hIntBatchNeg, _, hBatchEqNeg⟩ :=
    adam.integral_inner_param_sub_grad_eq μ f hf hG hSample hIndep hUnbiased hVar k θ hD
  have hIntBatch : Integrable (fun ω ↦ ⟪adam.params k ω - θ, adam.grad k ω⟫_ℝ) μ := by
    refine hIntBatchNeg.neg.congr (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Pi.neg_apply]
    rw [← inner_neg_left, neg_sub]
  have hBatchEq : ∫ ω, ⟪adam.params k ω - θ, gradient f (adam.params k ω)⟫_ℝ ∂μ =
      ∫ ω, ⟪adam.params k ω - θ, adam.grad k ω⟫_ℝ ∂μ := by
    have h := congrArg Neg.neg hBatchEqNeg.symm
    rw [← integral_neg, ← integral_neg] at h
    refine (integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)).trans
      (h.trans (integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)))
    · change ⟪adam.params k ω - θ, gradient f (adam.params k ω)⟫_ℝ =
        -⟪θ - adam.params k ω, gradient f (adam.params k ω)⟫_ℝ
      rw [← inner_neg_left, neg_sub]
    · change -⟪θ - adam.params k ω, adam.grad k ω⟫_ℝ =
        ⟪adam.params k ω - θ, adam.grad k ω⟫_ℝ
      rw [← inner_neg_left, neg_sub]
  have hIntCurr : Integrable (fun ω ↦ ⟪adam.params k ω - θ, adam.firstMoment k ω⟫_ℝ) μ := by
    have h := (adam.integrable_inner_param_sub_of_memLp μ hG hSample k θ hD
      (adam.measurable_firstMoment hG hSample k)
      (adam.memLp_firstMoment μ f hf hG hSample hIndep hUnbiased hVar hGradNorm k)).neg
    refine h.congr (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Pi.neg_apply]
    rw [← inner_neg_left, neg_sub]
  have hm_norm_int : Integrable (fun ω ↦ ‖adam.firstMoment k ω‖) μ :=
    ((adam.memLp_firstMoment μ f hf hG hSample hIndep hUnbiased hVar hGradNorm k).integrable
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)).norm
  have hmPrev_norm_int : Integrable (fun ω ↦ ‖adam.firstMomentPrev k ω‖) μ :=
    ((adam.memLp_firstMomentPrev μ f hf hG hSample hIndep hUnbiased hVar hGradNorm k).integrable
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)).norm
  have hpt : ∀ ω, ⟪adam.params k ω - θ, adam.grad k ω⟫_ℝ ≤
      ⟪adam.params k ω - θ, adam.firstMoment k ω⟫_ℝ +
        1 / adam.beta1 k * D * (B + ‖adam.firstMoment k ω‖) +
        (1 - adam.beta1 k) * D * (B + ‖adam.firstMomentPrev k ω‖) := by
    intro ω
    have hdecomp : adam.grad k ω = adam.firstMoment k ω +
        (1 / adam.beta1 k) • (adam.grad k ω - adam.firstMoment k ω) +
        (1 - adam.beta1 k) • (adam.firstMomentPrev k ω - adam.grad k ω) := by
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
        StochasticAdam.firstMoment_apply]
      have hβ_ne : adam.beta1 k ≠ 0 := hβ1k_pos.ne'
      field_simp [hβ_ne]
      ring
    have hlhs : ⟪adam.params k ω - θ, adam.grad k ω⟫_ℝ =
        ⟪adam.params k ω - θ, adam.firstMoment k ω⟫_ℝ +
        (1 / adam.beta1 k) * ⟪adam.params k ω - θ, adam.grad k ω - adam.firstMoment k ω⟫_ℝ +
        (1 - adam.beta1 k) *
          ⟪adam.params k ω - θ, adam.firstMomentPrev k ω - adam.grad k ω⟫_ℝ := by
      conv_lhs => rw [hdecomp]
      rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right]
    rw [hlhs]
    have hcs1 : ⟪adam.params k ω - θ, adam.grad k ω - adam.firstMoment k ω⟫_ℝ ≤
        D * (B + ‖adam.firstMoment k ω‖) := by
      refine ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans ?_
      have htri : ‖adam.grad k ω - adam.firstMoment k ω‖ ≤
          B + ‖adam.firstMoment k ω‖ := by
        have h := norm_sub_le (adam.grad k ω) (adam.firstMoment k ω)
        linarith [hBatchNorm k ω]
      exact mul_le_mul (hD ω) htri (norm_nonneg _) hD0
    have hcs2 : ⟪adam.params k ω - θ, adam.firstMomentPrev k ω - adam.grad k ω⟫_ℝ ≤
        D * (B + ‖adam.firstMomentPrev k ω‖) := by
      refine ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans ?_
      have htri : ‖adam.firstMomentPrev k ω - adam.grad k ω‖ ≤
          B + ‖adam.firstMomentPrev k ω‖ := by
        have h := norm_sub_le (adam.firstMomentPrev k ω) (adam.grad k ω)
        linarith [hBatchNorm k ω]
      exact mul_le_mul (hD ω) htri (norm_nonneg _) hD0
    have hinv_nn : 0 ≤ 1 / adam.beta1 k := by positivity
    nlinarith
  have hInt1 : Integrable (fun ω ↦ 1 / adam.beta1 k * D * (B + ‖adam.firstMoment k ω‖)) μ :=
    ((integrable_const B).add hm_norm_int).const_mul (1 / adam.beta1 k * D)
  have hInt2 : Integrable (fun ω ↦
      (1 - adam.beta1 k) * D * (B + ‖adam.firstMomentPrev k ω‖)) μ :=
    ((integrable_const B).add hmPrev_norm_int).const_mul ((1 - adam.beta1 k) * D)
  have hInt01 : Integrable (fun ω ↦ ⟪adam.params k ω - θ, adam.firstMoment k ω⟫_ℝ +
      1 / adam.beta1 k * D * (B + ‖adam.firstMoment k ω‖)) μ :=
    hIntCurr.add hInt1
  have hint : ∫ ω, ⟪adam.params k ω - θ, adam.grad k ω⟫_ℝ ∂μ ≤
      ∫ ω, ((⟪adam.params k ω - θ, adam.firstMoment k ω⟫_ℝ +
        1 / adam.beta1 k * D * (B + ‖adam.firstMoment k ω‖)) +
        (1 - adam.beta1 k) * D * (B + ‖adam.firstMomentPrev k ω‖)) ∂μ :=
    integral_mono hIntBatch (hInt01.add hInt2) hpt
  rw [hBatchEq]
  rw [integral_add hInt01 hInt2, integral_add hIntCurr hInt1,
    integral_const_mul, integral_const_mul,
    integral_add (integrable_const B) hm_norm_int,
    integral_add (integrable_const B) hmPrev_norm_int,
    integral_const, probReal_univ, one_smul] at hint
  have hm1 := adam.integral_norm_firstMoment_le μ f hf hG hSample hIndep hUnbiased hVar
    hGradNorm hβ1_0 hβ1_1 k
  have hm2 := adam.integral_norm_firstMomentPrev_le μ f hf hG hSample hIndep hUnbiased hVar
    hGradNorm hβ1_0 hβ1_1 k
  have hinv_nn : 0 ≤ 1 / adam.beta1 k := by positivity
  have hp1 := mul_le_mul_of_nonneg_left (add_le_add_left hm1 B) (mul_nonneg hinv_nn hD0)
  have hp2 := mul_le_mul_of_nonneg_left (add_le_add_left hm2 B) (mul_nonneg h1β hD0)
  linarith

/-- Lemma A.5 (`\label{lem:3}`, `arXiv:2206.13290v1` lines 1330--1348): upper bound on
`𝔼[⟪θ_k - θ, ∇f(θ_k)⟫]` under `(S1)`--`(S3)` and `(A1)`--`(A2)`. -/
theorem StochasticAdam.lem_3 [NeZero d]
    {σ G B D : ℝ} (hf : ContDiff ℝ 1 f)
    (hG : Measurable (Function.uncurry adam.gradOracle))
    (hSample : ∀ k i, Measurable (adam.sample k i))
    (hIndep : iIndepFun (fun p : ℕ × Fin b ↦ adam.sample p.1 p.2) μ)
    (hUnbiased : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ adam.gradOracle θ' (adam.sample k i ω)) μ ∧
      ∫ ω, adam.gradOracle θ' (adam.sample k i ω) ∂μ = gradient f θ')
    (hVar : ∀ (θ' : EuclideanSpace ℝ (Fin d)) (k : ℕ) (i : Fin b),
      Integrable (fun ω ↦ ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2) μ ∧
      ∫ ω, ‖adam.gradOracle θ' (adam.sample k i ω) - gradient f θ'‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hGradNorm : ∀ k ω, ‖gradient f (adam.params k ω)‖ ≤ G)
    (hBatchNorm : ∀ k ω, ‖adam.grad k ω‖ ≤ B)
    (hβ1_0 : ∀ j, 0 ≤ adam.beta1 j) (hβ1_1 : ∀ j, adam.beta1 j < 1)
    (hβ2_0 : ∀ j, 0 ≤ adam.beta2 j) (hβ2_1 : ∀ j, adam.beta2 j < 1)
    (hvStar : 0 < adam.secondMomentInf) (k : ℕ)
    (hlr_pos : 0 < adam.lr k) (hβ1k_pos : 0 < adam.beta1 k)
    (θ : EuclideanSpace ℝ (Fin d)) (hD : ∀ j ω, ‖adam.params j ω - θ‖ ≤ D) :
    ∫ ω, ⟪adam.params k ω - θ, gradient f (adam.params k ω)⟫_ℝ ∂μ ≤
      D * adam.gradSqSup ^ ((1 : ℝ) / 4) /
          (adam.secondMomentInf ^ ((1 : ℝ) / 4) * adam.beta1 k) *
        Real.sqrt (σ ^ 2 / b + G ^ 2) +
      adam.lr k * Real.sqrt (1 - adam.beta2 k ^ (k + 1)) /
          (2 * Real.sqrt adam.secondMomentInf * adam.beta1 k *
            (1 - adam.beta1 k ^ (k + 1))) *
        (σ ^ 2 / b + G ^ 2) +
      D * G * ((1 - adam.beta1 k) / adam.beta1 k) +
      D * (1 / adam.beta1 k + 2 * (1 - adam.beta1 k)) *
        (B + Real.sqrt (σ ^ 2 / b + G ^ 2)) := by
  have h1 := adam.grad_inner_sub_firstMoment_le μ f hf hG hSample hIndep hUnbiased hVar
    hGradNorm hBatchNorm hβ1_0 (fun j ↦ (hβ1_1 j).le) k hβ1k_pos θ (hD k)
  have h2 := adam.lem_2_1_1 μ f hf hG hSample hIndep hUnbiased hVar hGradNorm hBatchNorm
    hβ1_0 hβ1_1 hβ2_0 hβ2_1 hvStar k hlr_pos hβ1k_pos θ hD
  linarith

end PointwiseLemmas

end Papers.arxiv_2206_13290

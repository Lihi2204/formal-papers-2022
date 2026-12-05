module

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jirong Yi, Qiaosheng Zhang, Zhen Chen, Qiao
   Liu, Wei Shao, Yusen He, Yaohua Wang, "Mutual Information Learned Regressor: an
   Information-theoretic Viewpoint of Training Regression Systems", arXiv:2211.12685 (v1),
   https://arxiv.org/abs/2211.12685. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Stochastic Gradient Descent Convergence and Log-Density Gradients

Formalization of Section 4.1 of Yi et al. (`arXiv:2211.12685v1`) under standard Lean axioms:
mini-batch SGD convergence (`\label{Alg:SGD}`, `\label{Defn:s-smooth}`, `\label{Thm:cnvgcRt}`,
`\label{Eq:IterationComplexity}`, `\label{Eq:GradZeroGap}`), distributional and empirical MILR
loss/gradient (`\label{Defn:DistributionalLoss}`, `\label{Eq:gradOfmcL}`,
`\label{Eq:gradOfmcLEmprc}`), and Lipschitz-to-gradient norm bounds.

## Main declarations

- `sgdStep`, `sgd_step_descent_bound`, `sgd_step_expectation_descent`: single-step descent.
- `sgd_avg_grad_sq_le`, `sgd_convergence_rate`, `sgd_convergence_rate_of_bddBelow`,
  `sgd_avg_grad_norm_le`, `minibatch_grad_unbiased`,
  `integral_inner_grad_sub_eq_zero_of_indepFun`: iteration complexity and unbiasedness.
- `hasFDerivAt_log_inv_density`, `hasFDerivAt_milSampleLoss`, `norm_grad_le_of_lipschitz`:
  negative log-density chain rule, block MILR sample-loss gradient, and Lipschitz gradient bound.
- `milDistributionalLoss`, `milDistributionalGrad`, `hasFDerivAt_milDistributionalLoss`,
  `milBatchLoss`, `milBatchGrad`, `hasFDerivAt_milBatchLoss`, `sgd_milr_convergence_rate`:
  distributional/mini-batch MILR objectives, Fréchet gradients, and wired Algorithm 1 convergence.
- `not_sgd_unsquared_grad_norm_le_eps`, `witness_sgd_convergence_rate`: counterexample to the
  literal unsquared `ε` claim in Theorem 4.1 / Theorem A.3 (see
  `Papers/arxiv_2211_12685/README.md` `## Formalization Notes`) and a non-degenerate
  `EuclideanSpace ℝ (Fin 2)` witness.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set Topology
open scoped BigOperators ENNReal RealInnerProductSpace

namespace Papers.arxiv_2211_12685

/-! ### 1. Stochastic Gradient Descent Convergence Analysis -/

section SGDConvergence

/-- Single stochastic gradient descent update `θ_{t+1} = θ_t - η_t g_t` (`\label{Alg:SGD}`). -/
def sgdStep {E : Type*} [Sub E] [SMul ℝ E] (θ g : E) (η : ℝ) : E :=
  θ - η • g

/-- Defining equation for `sgdStep`. -/
theorem sgdStep_def {E : Type*} [Sub E] [SMul ℝ E] (θ g : E) (η : ℝ) :
    sgdStep θ g η = θ - η • g := by
  unfold sgdStep; rfl

private lemma sgd_step_sq_coeff_le {s η : ℝ} (hs : 0 < s) (hη0 : 0 < η) (hη : η < 2 / s) :
    s / 2 * η ^ 2 ≤ 2 / s := by
  have hmul : s / 2 * η ^ 2 ≤ s / 2 * (2 / s) ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have hcalc : s / 2 * (2 / s) ^ 2 = 2 / s := by field_simp
  linarith

section SmoothStep

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {s η α Δ₀ ε : ℝ} {ℒ : E → ℝ} {gradL : E → E}

/-- Deterministic single-step descent inequality for an `s`-smooth objective
(`TauCeti.HasLipschitzGrad s ℒ gradL`) under gradient estimate `g` and stepsize `η`. -/
theorem sgd_step_descent_bound (hL : TauCeti.HasLipschitzGrad s ℒ gradL) (θ g : E) :
    (η - s / 2 * η ^ 2) * ‖gradL θ‖ ^ 2 ≤
      ℒ θ - ℒ (sgdStep θ g η) + s / 2 * η ^ 2 * ‖g - gradL θ‖ ^ 2 +
        (s * η ^ 2 - η) * ⟪gradL θ, g - gradL θ⟫ := by
  have hquad := hL.apply_le_add_inner_add_div_norm_sq θ (sgdStep θ g η)
  have hdiff : sgdStep θ g η - θ = -(η • g) := by rw [sgdStep_def]; abel
  have hinner_step : ⟪gradL θ, sgdStep θ g η - θ⟫ = -(η * ⟪gradL θ, g⟫) := by
    rw [hdiff, inner_neg_right, inner_smul_right]
  have hnorm_step : ‖sgdStep θ g η - θ‖ ^ 2 = η ^ 2 * ‖g‖ ^ 2 := by
    rw [hdiff, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hg_split : g = gradL θ + (g - gradL θ) := (add_sub_cancel (gradL θ) g).symm
  have hinner_g : ⟪gradL θ, g⟫ = ‖gradL θ‖ ^ 2 + ⟪gradL θ, g - gradL θ⟫ := by
    conv_lhs => rw [hg_split]
    rw [inner_add_right, real_inner_self_eq_norm_sq]
  have hnorm_g : ‖g‖ ^ 2 = ‖gradL θ‖ ^ 2 + 2 * ⟪gradL θ, g - gradL θ⟫ + ‖g - gradL θ‖ ^ 2 := by
    conv_lhs => rw [hg_split]
    exact norm_add_sq_real (gradL θ) (g - gradL θ)
  rw [hinner_step, hnorm_step, hinner_g, hnorm_g] at hquad
  linarith

/-- Single-step descent inequality in expectation when `g ω - gradL (θ ω)` is orthogonal in
expectation to `gradL (θ ω)`. -/
theorem sgd_step_expectation_descent (hL : TauCeti.HasLipschitzGrad s ℒ gradL) (θ g : Ω → E)
    (h_unbiased : ∫ ω, ⟪gradL (θ ω), g ω - gradL (θ ω)⟫ ∂P = 0)
    (hint_grad : Integrable (fun ω ↦ ‖gradL (θ ω)‖ ^ 2) P)
    (hint_L : Integrable (fun ω ↦ ℒ (θ ω)) P)
    (hint_L_next : Integrable (fun ω ↦ ℒ (sgdStep (θ ω) (g ω) η)) P)
    (hint_err : Integrable (fun ω ↦ ‖g ω - gradL (θ ω)‖ ^ 2) P)
    (hint_inner : Integrable (fun ω ↦ ⟪gradL (θ ω), g ω - gradL (θ ω)⟫) P) :
    (η - s / 2 * η ^ 2) * ∫ ω, ‖gradL (θ ω)‖ ^ 2 ∂P ≤
      (∫ ω, ℒ (θ ω) ∂P - ∫ ω, ℒ (sgdStep (θ ω) (g ω) η) ∂P) +
        s / 2 * η ^ 2 * ∫ ω, ‖g ω - gradL (θ ω)‖ ^ 2 ∂P := by
  have hint1 : Integrable (fun ω ↦ ℒ (θ ω) - ℒ (sgdStep (θ ω) (g ω) η)) P := hint_L.sub hint_L_next
  have hint2 : Integrable (fun ω ↦ s / 2 * η ^ 2 * ‖g ω - gradL (θ ω)‖ ^ 2) P :=
    hint_err.const_mul (s / 2 * η ^ 2)
  have hint3 : Integrable (fun ω ↦ (s * η ^ 2 - η) * ⟪gradL (θ ω), g ω - gradL (θ ω)⟫) P :=
    hint_inner.const_mul (s * η ^ 2 - η)
  have hint12 : Integrable (fun ω ↦ (ℒ (θ ω) - ℒ (sgdStep (θ ω) (g ω) η)) +
      s / 2 * η ^ 2 * ‖g ω - gradL (θ ω)‖ ^ 2) P := hint1.add hint2
  have hint123 : Integrable (fun ω ↦ ((ℒ (θ ω) - ℒ (sgdStep (θ ω) (g ω) η)) +
      s / 2 * η ^ 2 * ‖g ω - gradL (θ ω)‖ ^ 2) +
      (s * η ^ 2 - η) * ⟪gradL (θ ω), g ω - gradL (θ ω)⟫) P := hint12.add hint3
  have h_int := MeasureTheory.integral_mono
    (show Integrable (fun ω ↦ (η - s / 2 * η ^ 2) * ‖gradL (θ ω)‖ ^ 2) P from
      hint_grad.const_mul (η - s / 2 * η ^ 2))
    hint123 (fun ω ↦ sgd_step_descent_bound hL (θ ω) (g ω))
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_add hint12 hint3,
    MeasureTheory.integral_add hint1 hint2, MeasureTheory.integral_sub hint_L hint_L_next,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    h_unbiased, mul_zero, add_zero] at h_int
  exact h_int

section MultiStep

variable (hL : TauCeti.HasLipschitzGrad s ℒ gradL) (hs : 0 < s) {T : ℕ} (hT : 0 < T)
  (η : ℕ → ℝ) (hη0 : ∀ t < T, 0 < η t) (hη : ∀ t < T, η t < 2 / s)
  (θ g : ℕ → Ω → E) (hstep : ∀ t < T, ∀ ω, θ (t + 1) ω = sgdStep (θ t ω) (g t ω) (η t))
  (h_unbiased : ∀ t < T, ∫ ω, ⟪gradL (θ t ω), g t ω - gradL (θ t ω)⟫ ∂P = 0)
  (hint_grad : ∀ t < T, Integrable (fun ω ↦ ‖gradL (θ t ω)‖ ^ 2) P)
  (hint_L : ∀ t ≤ T, Integrable (fun ω ↦ ℒ (θ t ω)) P)
  (hint_err : ∀ t < T, Integrable (fun ω ↦ ‖g t ω - gradL (θ t ω)‖ ^ 2) P)
  (hint_inner : ∀ t < T, Integrable (fun ω ↦ ⟪gradL (θ t ω), g t ω - gradL (θ t ω)⟫) P)

include hL hs hT hη0 hη hstep h_unbiased hint_grad hint_L hint_err hint_inner

/-- Multi-step telescoping average squared-gradient upper bound for SGD over `T` iterations. -/
theorem sgd_avg_grad_sq_le (hα_pos : 0 < α) (hα : ∀ t < T, α ≤ η t - s / 2 * (η t) ^ 2)
    (hΔ₀ : ∫ ω, ℒ (θ 0 ω) ∂P - ∫ ω, ℒ (θ T ω) ∂P ≤ Δ₀) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖gradL (θ t ω)‖ ^ 2 ∂P ≤
      Δ₀ / (α * (T : ℝ)) +
        2 / (s * α * (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖g t ω - gradL (θ t ω)‖ ^ 2 ∂P := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hterm : ∀ t ∈ Finset.range T, α * ∫ ω, ‖gradL (θ t ω)‖ ^ 2 ∂P ≤
      (∫ ω, ℒ (θ t ω) ∂P - ∫ ω, ℒ (θ (t + 1) ω) ∂P) +
        2 / s * ∫ ω, ‖g t ω - gradL (θ t ω)‖ ^ 2 ∂P := by
    intro t ht_mem
    have ht : t < T := Finset.mem_range.mp ht_mem
    have h1 := mul_le_mul_of_nonneg_right (hα t ht)
      (MeasureTheory.integral_nonneg (μ := P) fun ω ↦ sq_nonneg ‖gradL (θ t ω)‖)
    have h_next_eq : (fun ω ↦ ℒ (sgdStep (θ t ω) (g t ω) (η t))) = fun ω ↦ ℒ (θ (t + 1) ω) := by
      ext ω; rw [hstep t ht ω]
    have h2 := sgd_step_expectation_descent hL (θ t) (g t) (h_unbiased t ht) (hint_grad t ht)
      (hint_L t ht.le) (h_next_eq ▸ hint_L (t + 1) (Nat.succ_le_of_lt ht))
      (hint_err t ht) (hint_inner t ht)
    rw [h_next_eq] at h2
    have h3 := mul_le_mul_of_nonneg_right (sgd_step_sq_coeff_le hs (hη0 t ht) (hη t ht))
      (MeasureTheory.integral_nonneg (μ := P) fun ω ↦ sq_nonneg ‖g t ω - gradL (θ t ω)‖)
    linarith
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_range_sub' (fun t ↦ ∫ ω, ℒ (θ t ω) ∂P) T] at hsum
  have hdiv := div_le_div_of_nonneg_right
    (show α * ∑ t ∈ Finset.range T, ∫ ω, ‖gradL (θ t ω)‖ ^ 2 ∂P ≤
      Δ₀ + 2 / s * ∑ t ∈ Finset.range T, ∫ ω, ‖g t ω - gradL (θ t ω)‖ ^ 2 ∂P by linarith)
    (mul_pos hα_pos hT_pos).le
  have hlhs : (α * ∑ t ∈ Finset.range T, ∫ ω, ‖gradL (θ t ω)‖ ^ 2 ∂P) / (α * (T : ℝ)) =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖gradL (θ t ω)‖ ^ 2 ∂P := by field_simp
  have hrhs : (Δ₀ + 2 / s * ∑ t ∈ Finset.range T, ∫ ω, ‖g t ω - gradL (θ t ω)‖ ^ 2 ∂P) /
      (α * (T : ℝ)) = Δ₀ / (α * (T : ℝ)) +
        2 / (s * α * (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖g t ω - gradL (θ t ω)‖ ^ 2 ∂P := by
    field_simp
  rwa [hlhs, hrhs] at hdiv

/-- **SGD Iteration Complexity (`\label{Thm:cnvgcRt}`, `\label{Eq:IterationComplexity}`)**:
for an `s`-smooth objective, once `T ≥ Δ₀ / (α ε) + 2 / (s α ε) * ∑_{t < T} 𝔼[‖g_t - ∇ ℒ(θ_t)‖²]`,
the average expected squared gradient norm is at most `ε`. -/
theorem sgd_convergence_rate (hα_pos : 0 < α) (hα : ∀ t < T, α ≤ η t - s / 2 * (η t) ^ 2)
    (hΔ₀ : ∫ ω, ℒ (θ 0 ω) ∂P - ∫ ω, ℒ (θ T ω) ∂P ≤ Δ₀) (hε : 0 < ε)
    (hT_bound : Δ₀ / (α * ε) +
      2 / (s * α * ε) * ∑ t ∈ Finset.range T, ∫ ω, ‖g t ω - gradL (θ t ω)‖ ^ 2 ∂P ≤ (T : ℝ)) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖gradL (θ t ω)‖ ^ 2 ∂P ≤ ε := by
  have havg := sgd_avg_grad_sq_le hL hs hT η hη0 hη θ g hstep h_unbiased hint_grad hint_L
    hint_err hint_inner hα_pos hα hΔ₀
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hmul := mul_le_mul_of_nonneg_left hT_bound (div_nonneg hε.le hT_pos.le)
  have hlhs : ε / (T : ℝ) * (Δ₀ / (α * ε) +
      2 / (s * α * ε) * ∑ t ∈ Finset.range T, ∫ ω, ‖g t ω - gradL (θ t ω)‖ ^ 2 ∂P) =
      Δ₀ / (α * (T : ℝ)) +
        2 / (s * α * (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖g t ω - gradL (θ t ω)‖ ^ 2 ∂P := by
    field_simp
  rw [hlhs, div_mul_cancel₀ ε hT_pos.ne'] at hmul
  exact havg.trans hmul

/-- **SGD Iteration Complexity with Bounded-Below Objective (`\label{Thm:cnvgcRt}`)**:
deterministic initialization `θ 0 = fun _ ↦ θ₀`, `Δ₀ = ℒ θ₀ - sInf (Set.range ℒ)`, and
`α = min_{t < T} (η t - (s / 2) (η t)²)`. -/
theorem sgd_convergence_rate_of_bddBelow [IsProbabilityMeasure P] (hbdd : BddBelow (Set.range ℒ))
    (θ₀ : E) (hinit : θ 0 = fun _ ↦ θ₀) (hε : 0 < ε)
    (hT_bound :
      (ℒ θ₀ - sInf (Set.range ℒ)) /
          ((Finset.range T).inf' (Finset.nonempty_range_iff.mpr hT.ne')
            (fun t ↦ η t - s / 2 * (η t) ^ 2) * ε) +
        2 / (s * (Finset.range T).inf' (Finset.nonempty_range_iff.mpr hT.ne')
            (fun t ↦ η t - s / 2 * (η t) ^ 2) * ε) *
          ∑ t ∈ Finset.range T, ∫ ω, ‖g t ω - gradL (θ t ω)‖ ^ 2 ∂P ≤ (T : ℝ)) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖gradL (θ t ω)‖ ^ 2 ∂P ≤ ε := by
  set α : ℝ := (Finset.range T).inf' (Finset.nonempty_range_iff.mpr hT.ne')
    (fun t ↦ η t - s / 2 * (η t) ^ 2)
  have hα_pos : 0 < α := by
    rw [Finset.lt_inf'_iff]
    intro t ht_mem
    have ht := Finset.mem_range.mp ht_mem
    have h1 := hη0 t ht
    have h2 : s * η t < 2 := by linarith [(lt_div_iff₀ hs).mp (hη t ht)]
    nlinarith
  have hL0 : ∫ ω, ℒ (θ 0 ω) ∂P = ℒ θ₀ := by
    rw [hinit, MeasureTheory.integral_const, probReal_univ, one_smul]
  have hLT : sInf (Set.range ℒ) ≤ ∫ ω, ℒ (θ T ω) ∂P := by
    have hmono := MeasureTheory.integral_mono (integrable_const (sInf (Set.range ℒ)))
      (hint_L T le_rfl) (fun ω ↦ csInf_le hbdd ⟨θ T ω, rfl⟩)
    rwa [MeasureTheory.integral_const, probReal_univ, one_smul] at hmono
  exact sgd_convergence_rate hL hs hT η hη0 hη θ g hstep h_unbiased hint_grad hint_L hint_err
    hint_inner hα_pos
    (fun t ht ↦ Finset.inf'_le (fun t ↦ η t - s / 2 * (η t) ^ 2) (Finset.mem_range.mpr ht))
    (by linarith) hε hT_bound

omit hL hs hT hη0 hη hstep h_unbiased hint_grad hint_L hint_err hint_inner in
private lemma sq_integral_le_integral_sq [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Integrable f P)
    (hf2 : Integrable (fun ω ↦ f ω ^ 2) P) : (∫ ω, f ω ∂P) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂P := by
  set a : ℝ := ∫ ω, f ω ∂P
  have hsub : Integrable (fun ω ↦ f ω ^ 2 - 2 * a * f ω) P := hf2.sub (hf.const_mul (2 * a))
  have h_nn : 0 ≤ ∫ ω, ((f ω ^ 2 - 2 * a * f ω) + a ^ 2) ∂P :=
    MeasureTheory.integral_nonneg fun ω ↦ show 0 ≤ (f ω ^ 2 - 2 * a * f ω) + a ^ 2 by
      nlinarith [sq_nonneg (f ω - a)]
  rw [MeasureTheory.integral_add hsub (integrable_const (a ^ 2)),
    MeasureTheory.integral_sub hf2 (hf.const_mul (2 * a)),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const, probReal_univ, one_smul]
    at h_nn
  change 0 ≤ (∫ ω, f ω ^ 2 ∂P) - 2 * a * a + a ^ 2 at h_nn
  linarith

/-- Corollary of `sgd_convergence_rate` bounding the average expected unsquared gradient norm by
`Real.sqrt ε`. -/
theorem sgd_avg_grad_norm_le [IsProbabilityMeasure P] (hα_pos : 0 < α)
    (hα : ∀ t < T, α ≤ η t - s / 2 * (η t) ^ 2)
    (hΔ₀ : ∫ ω, ℒ (θ 0 ω) ∂P - ∫ ω, ℒ (θ T ω) ∂P ≤ Δ₀)
    (hint_norm : ∀ t < T, Integrable (fun ω ↦ ‖gradL (θ t ω)‖) P) (hε : 0 < ε)
    (hT_bound : Δ₀ / (α * ε) +
      2 / (s * α * ε) * ∑ t ∈ Finset.range T, ∫ ω, ‖g t ω - gradL (θ t ω)‖ ^ 2 ∂P ≤ (T : ℝ)) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖gradL (θ t ω)‖ ∂P ≤ Real.sqrt ε := by
  have hsq_bound := sgd_convergence_rate hL hs hT η hη0 hη θ g hstep h_unbiased hint_grad hint_L
    hint_err hint_inner hα_pos hα hΔ₀ hε hT_bound
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  set A : ℝ := (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖gradL (θ t ω)‖ ∂P
  have hfin_nn : 0 ≤ (∑ t ∈ Finset.range T, (∫ ω, ‖gradL (θ t ω)‖ ∂P) ^ 2) - (T : ℝ) * A ^ 2 := by
    have h0 : 0 ≤ ∑ t ∈ Finset.range T, (∫ ω, ‖gradL (θ t ω)‖ ∂P - A) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hterm : ∀ t ∈ Finset.range T, (∫ ω, ‖gradL (θ t ω)‖ ∂P - A) ^ 2 =
        (∫ ω, ‖gradL (θ t ω)‖ ∂P) ^ 2 - 2 * A * (∫ ω, ‖gradL (θ t ω)‖ ∂P) + A ^ 2 :=
      fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      show ∑ t ∈ Finset.range T, ∫ ω, ‖gradL (θ t ω)‖ ∂P = (T : ℝ) * A by
        dsimp [A]; rw [← mul_assoc, mul_inv_cancel₀ hT_pos.ne', one_mul]] at h0
    linarith
  have hA_sq1 : A ^ 2 ≤ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (∫ ω, ‖gradL (θ t ω)‖ ∂P) ^ 2 := by
    have h2 := mul_le_mul_of_nonneg_left
      (show (T : ℝ) * A ^ 2 ≤ ∑ t ∈ Finset.range T, (∫ ω, ‖gradL (θ t ω)‖ ∂P) ^ 2 by linarith)
      (inv_nonneg.mpr hT_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hT_pos.ne', one_mul] at h2
  have hA_sq2 : (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (∫ ω, ‖gradL (θ t ω)‖ ∂P) ^ 2 ≤
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖gradL (θ t ω)‖ ^ 2 ∂P :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t ht_mem ↦
      sq_integral_le_integral_sq (hint_norm t (Finset.mem_range.mp ht_mem))
        (hint_grad t (Finset.mem_range.mp ht_mem))) (inv_nonneg.mpr hT_pos.le)
  exact Real.le_sqrt_of_sq_le ((hA_sq1.trans hA_sq2).trans hsq_bound)

end MultiStep

end SmoothStep

private lemma integrable_finset_sum_aux {Ω ι E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] (s : Finset ι) (f : ι → Ω → E)
    (hf : ∀ i ∈ s, Integrable (f i) P) : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s' ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s')).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_aux {Ω ι E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) (f : ι → Ω → E)
    (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, ∑ i ∈ s, f i ω ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s' ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [MeasureTheory.integral_add (hf a (Finset.mem_insert_self a s'))
      (integrable_finset_sum_aux s' f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- **Mini-batch gradient unbiasedness (`\label{Eq:GradZeroGap}`)**: for `N > 0` identically
distributed samples with `𝔼[g(U_i)] = μ`, the centered empirical mini-batch gradient has
expectation `0`. -/
theorem minibatch_grad_unbiased {Ω α E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {N : ℕ} (hN : 0 < N) (U : Fin N → Ω → α) (g : α → E) (μ : E)
    (hint : ∀ i : Fin N, Integrable (fun ω ↦ g (U i ω)) P)
    (hmean : ∀ i : Fin N, ∫ ω, g (U i ω) ∂P = μ) :
    ∫ ω, ((N : ℝ)⁻¹ • ∑ i : Fin N, g (U i ω) - μ) ∂P = 0 := by
  have hint_sum : Integrable (fun ω ↦ (N : ℝ)⁻¹ • ∑ i : Fin N, g (U i ω)) P :=
    (integrable_finset_sum_aux Finset.univ (fun i ω ↦ g (U i ω)) fun i _ ↦ hint i).smul (N : ℝ)⁻¹
  rw [MeasureTheory.integral_sub hint_sum (integrable_const μ), MeasureTheory.integral_smul,
    integral_finset_sum_aux Finset.univ (fun i ω ↦ g (U i ω)) (fun i _ ↦ hint i),
    MeasureTheory.integral_const, probReal_univ, one_smul]
  simp_rw [hmean]
  rw [Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), one_smul, sub_self]

/-- **Conditional unbiasedness via fresh-batch independence (`\label{Eq:GradZeroGap}`)**:
if the current iterate `θ` and the fresh mini-batch `S` are independent (`IndepFun θ S P`) and the
stochastic gradient estimator `g θ' (S ω)` is unbiased for every fixed `θ'`, then the expected
inner product `𝔼[⟪gradL (θ ω), g (θ ω) (S ω) - gradL (θ ω)⟫]` vanishes. -/
theorem integral_inner_grad_sub_eq_zero_of_indepFun {Ω β E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {θ : Ω → E} {S : Ω → β} {gradL : E → E} {g : E → β → E}
    (hind : ProbabilityTheory.IndepFun θ S P) (hθm : AEMeasurable θ P) (hSm : AEMeasurable S P)
    (hint_prod : Integrable (fun p : E × β ↦ ⟪gradL p.1, g p.1 p.2 - gradL p.1⟫)
      ((P.map θ).prod (P.map S)))
    (hint_g : ∀ θ' : E, Integrable (fun s : β ↦ g θ' s - gradL θ') (P.map S))
    (hunbiased : ∀ θ' : E, ∫ ω, (g θ' (S ω) - gradL θ') ∂P = 0) :
    ∫ ω, ⟪gradL (θ ω), g (θ ω) (S ω) - gradL (θ ω)⟫ ∂P = 0 := by
  have hpair_eq : P.map (fun ω ↦ (θ ω, S ω)) = (P.map θ).prod (P.map S) :=
    hind.map_prod_eq_prod_map_map hθm hSm
  have hpush : ∫ ω, ⟪gradL (θ ω), g (θ ω) (S ω) - gradL (θ ω)⟫ ∂P =
      ∫ p : E × β, ⟪gradL p.1, g p.1 p.2 - gradL p.1⟫ ∂((P.map θ).prod (P.map S)) := by
    rw [← hpair_eq, integral_map (hθm.prodMk hSm) (hpair_eq ▸ hint_prod.aestronglyMeasurable)]
  rw [hpush, integral_prod _ hint_prod]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun θ' ↦ ?_)
  have hcomm := (innerSL ℝ (gradL θ')).integral_comp_comm (hint_g θ')
  have hzero : ∫ s, (g θ' s - gradL θ') ∂(P.map S) = 0 := by
    rw [integral_map hSm (hint_g θ').aestronglyMeasurable]
    exact hunbiased θ'
  simpa [innerSL_apply_apply, hzero, map_zero] using hcomm

end SGDConvergence

/-! ### 2. Log-Density Gradient Chain Rule and Lipschitz Gradient Bound -/

section LogDensityGrad

/-- Chain rule for the negative log-density (`\label{Eq:gradOfmcL}`): if `0 < q θ` and
`HasFDerivAt q (innerSL ℝ g) θ`, then `θ' ↦ Real.log (1 / q θ')` has Fréchet gradient
`-(q θ)⁻¹ • g` at `θ`. -/
theorem hasFDerivAt_log_inv_density {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {q : E → ℝ} {θ g : E} (hq : 0 < q θ) (hd : HasFDerivAt q (innerSL ℝ g) θ) :
    HasFDerivAt (fun θ' ↦ Real.log (1 / q θ')) (innerSL ℝ (-(q θ)⁻¹ • g)) θ := by
  have hfun : (fun θ' ↦ Real.log (1 / q θ')) = fun θ' ↦ -Real.log (q θ') := by
    ext θ'; rw [one_div, Real.log_inv]
  have hlin : -((q θ)⁻¹ • innerSL ℝ g) = innerSL ℝ (-(q θ)⁻¹ • g) := by
    ext v
    simp only [neg_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, inner_smul_left,
      RCLike.conj_to_real, neg_smul, inner_neg_left]
  rw [hfun, ← hlin]
  exact (hd.log hq.ne').neg

/-- Block Fréchet gradient of the per-sample MILR loss (`\label{Eq:gradOfmcL}`,
`\label{Eq:gradOfmcLEmprc}`) on
`WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m'))`. -/
theorem hasFDerivAt_milSampleLoss {X Y : Type*} {m m' : ℕ}
    (qYX : X → Y → EuclideanSpace ℝ (Fin m) → ℝ) (qY : Y → EuclideanSpace ℝ (Fin m') → ℝ)
    (lam : ℝ) (x : X) (y : Y)
    (θ : WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m')))
    (gradQYX : EuclideanSpace ℝ (Fin m)) (gradQY : EuclideanSpace ℝ (Fin m'))
    (hqYX : 0 < qYX x y (WithLp.ofLp θ).1) (hqY : 0 < qY y (WithLp.ofLp θ).2)
    (hdYX : HasFDerivAt (qYX x y) (innerSL ℝ gradQYX) (WithLp.ofLp θ).1)
    (hdY : HasFDerivAt (qY y) (innerSL ℝ gradQY) (WithLp.ofLp θ).2) :
    HasFDerivAt
      (fun θ' : WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m')) ↦
        lam * Real.log (1 / qY y (WithLp.ofLp θ').2) +
          Real.log (1 / qYX x y (WithLp.ofLp θ').1))
      (innerSL ℝ (WithLp.toLp 2
        (-(qYX x y (WithLp.ofLp θ).1)⁻¹ • gradQYX,
          -lam • (qY y (WithLp.ofLp θ).2)⁻¹ • gradQY))) θ := by
  let p₁ : WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m')) →L[ℝ]
      EuclideanSpace ℝ (Fin m) :=
    LinearMap.mkContinuous
      { toFun := fun z ↦ (WithLp.ofLp z).1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      1 (fun z ↦ by
        rw [one_mul]
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
          rw [WithLp.prod_norm_sq_eq_of_L2]; exact le_add_of_nonneg_right (sq_nonneg _)))
  let p₂ : WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m')) →L[ℝ]
      EuclideanSpace ℝ (Fin m') :=
    LinearMap.mkContinuous
      { toFun := fun z ↦ (WithLp.ofLp z).2, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      1 (fun z ↦ by
        rw [one_mul]
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
          rw [WithLp.prod_norm_sq_eq_of_L2]; exact le_add_of_nonneg_left (sq_nonneg _)))
  have hp₁ : ∀ z, p₁ z = (WithLp.ofLp z).1 := fun _ ↦ rfl
  have hp₂ : ∀ z, p₂ z = (WithLp.ofLp z).2 := fun _ ↦ rfl
  have h1 := (hasFDerivAt_log_inv_density hqYX hdYX).comp θ p₁.hasFDerivAt
  have h2 := ((hasFDerivAt_log_inv_density hqY hdY).comp θ p₂.hasFDerivAt).const_mul lam
  have hfun : (fun θ' ↦ lam * Real.log (1 / qY y (WithLp.ofLp θ').2) +
      Real.log (1 / qYX x y (WithLp.ofLp θ').1)) =
      fun θ' ↦ lam * ((fun u ↦ Real.log (1 / qY y u)) ∘ ⇑p₂) θ' +
        ((fun u ↦ Real.log (1 / qYX x y u)) ∘ ⇑p₁) θ' := rfl
  have hlin : lam • ((innerSL ℝ (-(qY y (WithLp.ofLp θ).2)⁻¹ • gradQY)).comp p₂) +
      (innerSL ℝ (-(qYX x y (WithLp.ofLp θ).1)⁻¹ • gradQYX)).comp p₁ =
      innerSL ℝ (WithLp.toLp 2 (-(qYX x y (WithLp.ofLp θ).1)⁻¹ • gradQYX,
          -lam • (qY y (WithLp.ofLp θ).2)⁻¹ • gradQY)) := by
    ext v
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      smul_eq_mul, WithLp.prod_inner_apply, hp₁, hp₂, inner_smul_left, inner_neg_left,
      RCLike.conj_to_real, neg_smul]
    ring
  rw [hfun, ← hlin]
  exact h2.add h1

/-- On any real inner product space, a global `L`-Lipschitz function with Fréchet gradient `g` at
`θ` satisfies `‖g‖ ≤ L`. -/
theorem norm_grad_le_of_lipschitz {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {θ g : E} {L : ℝ} (hL : 0 ≤ L) (hd : HasFDerivAt f (innerSL ℝ g) θ)
    (hLip : ∀ θ₁ θ₂, |f θ₁ - f θ₂| ≤ L * ‖θ₁ - θ₂‖) : ‖g‖ ≤ L := by
  by_cases hg : g = 0
  · simp [hg, hL]
  · have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
    have hpath : HasDerivAt (fun t : ℝ ↦ θ + t • g) g 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const g).const_add θ
    have hf0 : HasFDerivAt f (innerSL ℝ g) (θ + (0 : ℝ) • g) := by
      simpa only [zero_smul, add_zero] using hd
    have hderiv : HasDerivAt (fun t : ℝ ↦ f (θ + t • g)) (‖g‖ ^ 2) 0 := by
      simpa only [Function.comp_def, innerSL_apply_apply, real_inner_self_eq_norm_sq] using
        hf0.comp_hasDerivAt 0 hpath
    have htend : Tendsto (fun t : ℝ ↦ t⁻¹ * (f (θ + t • g) - f θ)) (𝓝[>] 0) (𝓝 (‖g‖ ^ 2)) := by
      have hsub : Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun t ht ↦ ne_of_gt ht
      simpa only [zero_smul, add_zero, zero_add, smul_eq_mul] using
        (hasDerivAt_iff_tendsto_slope_zero.mp hderiv).mono_left (nhdsWithin_mono 0 hsub)
    have hbound : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ * (f (θ + t • g) - f θ) ≤ L * ‖g‖ := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have h1 : f (θ + t • g) - f θ ≤ L * (t * ‖g‖) := by
        calc f (θ + t • g) - f θ ≤ |f (θ + t • g) - f θ| := le_abs_self _
          _ ≤ L * ‖(θ + t • g) - θ‖ := hLip _ _
          _ = L * (t * ‖g‖) := by rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
      calc t⁻¹ * (f (θ + t • g) - f θ) ≤ t⁻¹ * (L * (t * ‖g‖)) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr ht.le)
        _ = L * ‖g‖ := by field_simp [ht.ne']
    have hsq : ‖g‖ ^ 2 ≤ L * ‖g‖ := le_of_tendsto htend hbound
    nlinarith

end LogDensityGrad

/-! ### 3. Distributional and Empirical MILR Objectives, Gradients, and Algorithm 1 -/

section MILRObjective

/-- **MILR Distributional Loss (`\label{Defn:DistributionalLoss}`)**:
`ℒ(θ) = λ_ent * 𝔼_{p_Y}[log (1 / q_Y(Y; θ_Y))] + 𝔼_{p_{X,Y}}[log (1 / q_{Y|X}(Y|X; θ_{Y|X}))]`
on `θ = (θ_{Y|X}, θ_Y) ∈ WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m'))`. -/
def milDistributionalLoss {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {m m' : ℕ}
    (P_XY : Measure (X × Y)) (P_Y : Measure Y)
    (qYX : X → Y → EuclideanSpace ℝ (Fin m) → ℝ)
    (qY : Y → EuclideanSpace ℝ (Fin m') → ℝ) (lam : ℝ)
    (θ : WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m'))) : ℝ :=
  lam * ∫ y, Real.log (1 / qY y (WithLp.ofLp θ).2) ∂P_Y +
    ∫ z : X × Y, Real.log (1 / qYX z.1 z.2 (WithLp.ofLp θ).1) ∂P_XY

/-- Defining equation for `milDistributionalLoss`. -/
theorem milDistributionalLoss_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {m m' : ℕ} (P_XY : Measure (X × Y)) (P_Y : Measure Y)
    (qYX : X → Y → EuclideanSpace ℝ (Fin m) → ℝ)
    (qY : Y → EuclideanSpace ℝ (Fin m') → ℝ) (lam : ℝ)
    (θ : WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m'))) :
    milDistributionalLoss P_XY P_Y qYX qY lam θ =
      lam * ∫ y, Real.log (1 / qY y (WithLp.ofLp θ).2) ∂P_Y +
        ∫ z : X × Y, Real.log (1 / qYX z.1 z.2 (WithLp.ofLp θ).1) ∂P_XY := by
  unfold milDistributionalLoss; rfl

/-- **MILR Distributional Gradient (`\label{Eq:gradOfmcL}`)**: block gradient
`∇ℒ(θ) = (𝔼_{p_{X,Y}}[-q_{Y|X}⁻¹ ∇ q_{Y|X}], λ_ent • 𝔼_{p_Y}[-q_Y⁻¹ ∇ q_Y])`. -/
def milDistributionalGrad {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {m m' : ℕ}
    (P_XY : Measure (X × Y)) (P_Y : Measure Y)
    (qYX : X → Y → EuclideanSpace ℝ (Fin m) → ℝ)
    (gradQYX : X → Y → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (qY : Y → EuclideanSpace ℝ (Fin m') → ℝ)
    (gradQY : Y → EuclideanSpace ℝ (Fin m') → EuclideanSpace ℝ (Fin m')) (lam : ℝ)
    (θ : WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m'))) :
    WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m')) :=
  WithLp.toLp 2
    (∫ z : X × Y, -(qYX z.1 z.2 (WithLp.ofLp θ).1)⁻¹ • gradQYX z.1 z.2 (WithLp.ofLp θ).1 ∂P_XY,
      lam • ∫ y : Y, -(qY y (WithLp.ofLp θ).2)⁻¹ • gradQY y (WithLp.ofLp θ).2 ∂P_Y)

/-- Defining equation for `milDistributionalGrad`. -/
theorem milDistributionalGrad_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {m m' : ℕ} (P_XY : Measure (X × Y)) (P_Y : Measure Y)
    (qYX : X → Y → EuclideanSpace ℝ (Fin m) → ℝ)
    (gradQYX : X → Y → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (qY : Y → EuclideanSpace ℝ (Fin m') → ℝ)
    (gradQY : Y → EuclideanSpace ℝ (Fin m') → EuclideanSpace ℝ (Fin m')) (lam : ℝ)
    (θ : WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m'))) :
    milDistributionalGrad P_XY P_Y qYX gradQYX qY gradQY lam θ =
      WithLp.toLp 2
        (∫ z : X × Y, -(qYX z.1 z.2 (WithLp.ofLp θ).1)⁻¹ •
            gradQYX z.1 z.2 (WithLp.ofLp θ).1 ∂P_XY,
          lam • ∫ y : Y, -(qY y (WithLp.ofLp θ).2)⁻¹ • gradQY y (WithLp.ofLp θ).2 ∂P_Y) := by
  unfold milDistributionalGrad; rfl

/-- **Empirical Mini-Batch MILR Loss (`\label{Alg:SGD}`)**: average of per-sample losses
`N⁻¹ ∑_i (λ_ent log (1 / q_Y(Y_i; θ_Y)) + log (1 / q_{Y|X}(Y_i|X_i; θ_{Y|X})))`. -/
def milBatchLoss {X Y : Type*} {m m' N : ℕ}
    (qYX : X → Y → EuclideanSpace ℝ (Fin m) → ℝ)
    (qY : Y → EuclideanSpace ℝ (Fin m') → ℝ) (lam : ℝ)
    (θ : WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m')))
    (S : Fin N → X × Y) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N,
    (lam * Real.log (1 / qY (S i).2 (WithLp.ofLp θ).2) +
      Real.log (1 / qYX (S i).1 (S i).2 (WithLp.ofLp θ).1))

/-- Defining equation for `milBatchLoss`. -/
theorem milBatchLoss_def {X Y : Type*} {m m' N : ℕ}
    (qYX : X → Y → EuclideanSpace ℝ (Fin m) → ℝ)
    (qY : Y → EuclideanSpace ℝ (Fin m') → ℝ) (lam : ℝ)
    (θ : WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m')))
    (S : Fin N → X × Y) :
    milBatchLoss qYX qY lam θ S =
      (N : ℝ)⁻¹ * ∑ i : Fin N,
        (lam * Real.log (1 / qY (S i).2 (WithLp.ofLp θ).2) +
          Real.log (1 / qYX (S i).1 (S i).2 (WithLp.ofLp θ).1)) := by
  unfold milBatchLoss; rfl

/-- **Empirical Mini-Batch MILR Gradient (`\label{Alg:SGD}`, `\label{Eq:gradOfmcLEmprc}`)**:
average of per-sample block negative log-density gradients over the mini-batch `S`. -/
def milBatchGrad {X Y : Type*} {m m' N : ℕ}
    (qYX : X → Y → EuclideanSpace ℝ (Fin m) → ℝ)
    (gradQYX : X → Y → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (qY : Y → EuclideanSpace ℝ (Fin m') → ℝ)
    (gradQY : Y → EuclideanSpace ℝ (Fin m') → EuclideanSpace ℝ (Fin m')) (lam : ℝ)
    (θ : WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m')))
    (S : Fin N → X × Y) :
    WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m')) :=
  (N : ℝ)⁻¹ • ∑ i : Fin N, WithLp.toLp 2
    (-(qYX (S i).1 (S i).2 (WithLp.ofLp θ).1)⁻¹ • gradQYX (S i).1 (S i).2 (WithLp.ofLp θ).1,
      -lam • (qY (S i).2 (WithLp.ofLp θ).2)⁻¹ • gradQY (S i).2 (WithLp.ofLp θ).2)

/-- Defining equation for `milBatchGrad`. -/
theorem milBatchGrad_def {X Y : Type*} {m m' N : ℕ}
    (qYX : X → Y → EuclideanSpace ℝ (Fin m) → ℝ)
    (gradQYX : X → Y → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (qY : Y → EuclideanSpace ℝ (Fin m') → ℝ)
    (gradQY : Y → EuclideanSpace ℝ (Fin m') → EuclideanSpace ℝ (Fin m')) (lam : ℝ)
    (θ : WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m')))
    (S : Fin N → X × Y) :
    milBatchGrad qYX gradQYX qY gradQY lam θ S =
      (N : ℝ)⁻¹ • ∑ i : Fin N, WithLp.toLp 2
        (-(qYX (S i).1 (S i).2 (WithLp.ofLp θ).1)⁻¹ • gradQYX (S i).1 (S i).2 (WithLp.ofLp θ).1,
          -lam • (qY (S i).2 (WithLp.ofLp θ).2)⁻¹ • gradQY (S i).2 (WithLp.ofLp θ).2) := by
  unfold milBatchGrad; rfl

private lemma abs_log_inv_sub_le {q0 a b : ℝ} (hq0 : 0 < q0) (ha : q0 ≤ a) (hb : q0 ≤ b) :
    |Real.log (1 / a) - Real.log (1 / b)| ≤ q0⁻¹ * |a - b| := by
  have ha_pos : 0 < a := lt_of_lt_of_le hq0 ha
  have hb_pos : 0 < b := lt_of_lt_of_le hq0 hb
  have hsub : Real.log (1 / a) - Real.log (1 / b) = Real.log b - Real.log a := by
    rw [one_div, one_div, Real.log_inv, Real.log_inv]; ring
  rw [hsub]
  rcases le_total a b with hab | hba
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log ha_pos hab)),
      abs_of_nonpos (sub_nonpos.mpr hab), ← Real.log_div hb_pos.ne' ha_pos.ne']
    have hlog := Real.log_le_sub_one_of_pos (div_pos hb_pos ha_pos)
    have hdiv : b / a - 1 = a⁻¹ * (b - a) := by field_simp [ha_pos.ne']
    have hinv : a⁻¹ ≤ q0⁻¹ := inv_anti₀ hq0 ha
    calc Real.log (b / a) ≤ a⁻¹ * (b - a) := by linarith
      _ ≤ q0⁻¹ * (b - a) := mul_le_mul_of_nonneg_right hinv (sub_nonneg.mpr hab)
      _ = q0⁻¹ * -(a - b) := by ring
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hb_pos hba)),
      abs_of_nonneg (sub_nonneg.mpr hba), neg_sub, ← Real.log_div ha_pos.ne' hb_pos.ne']
    have hlog := Real.log_le_sub_one_of_pos (div_pos ha_pos hb_pos)
    have hdiv : a / b - 1 = b⁻¹ * (a - b) := by field_simp [hb_pos.ne']
    have hinv : b⁻¹ ≤ q0⁻¹ := inv_anti₀ hq0 hb
    calc Real.log (a / b) ≤ b⁻¹ * (a - b) := by linarith
      _ ≤ q0⁻¹ * (a - b) := mul_le_mul_of_nonneg_right hinv (sub_nonneg.mpr hba)

private lemma hasFDerivAt_integral_log_inv_density {α E : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {q : α → E → ℝ} {gradQ : α → E → E} {θ : E} {L q0 : ℝ}
    (hL : 0 ≤ L) (hq0 : 0 < q0) (hq_lb : ∀ a θ', q0 ≤ q a θ')
    (hLip : ∀ a θ₁ θ₂, |q a θ₁ - q a θ₂| ≤ L * ‖θ₁ - θ₂‖)
    (hd : ∀ a, HasFDerivAt (q a) (innerSL ℝ (gradQ a θ)) θ)
    (hq_meas : ∀ θ', AEStronglyMeasurable (fun a ↦ Real.log (1 / q a θ')) μ)
    (hq_int : Integrable (fun a ↦ Real.log (1 / q a θ)) μ)
    (hgrad_meas : AEStronglyMeasurable (fun a ↦ -(q a θ)⁻¹ • gradQ a θ) μ) :
    HasFDerivAt (fun θ' ↦ ∫ a, Real.log (1 / q a θ') ∂μ)
      (innerSL ℝ (∫ a, -(q a θ)⁻¹ • gradQ a θ ∂μ)) θ := by
  have hscore_bound (a : α) : ‖-(q a θ)⁻¹ • gradQ a θ‖ ≤ L / q0 := by
    have hq_pos : 0 < q a θ := lt_of_lt_of_le hq0 (hq_lb a θ)
    have hg_le : ‖gradQ a θ‖ ≤ L := norm_grad_le_of_lipschitz hL (hd a) (hLip a)
    rw [neg_smul, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hq_pos.le),
      div_eq_inv_mul]
    exact mul_le_mul (inv_anti₀ hq0 (hq_lb a θ)) hg_le (norm_nonneg _) (inv_nonneg.mpr hq0.le)
  have hscore_int : Integrable (fun a ↦ -(q a θ)⁻¹ • gradQ a θ) μ :=
    Integrable.of_bound hgrad_meas (L / q0) (Filter.Eventually.of_forall hscore_bound)
  have hF'_meas : AEStronglyMeasurable (fun a ↦ innerSL ℝ (-(q a θ)⁻¹ • gradQ a θ)) μ :=
    (innerSL ℝ (E := E)).continuous.comp_aestronglyMeasurable hgrad_meas
  have h_lipsch : ∀ᵐ a ∂μ, ∀ θ' ∈ (Set.univ : Set E),
      ‖Real.log (1 / q a θ') - Real.log (1 / q a θ)‖ ≤ (L / q0) * ‖θ' - θ‖ :=
    Filter.Eventually.of_forall fun a θ' _ ↦ by
      rw [Real.norm_eq_abs]
      calc |Real.log (1 / q a θ') - Real.log (1 / q a θ)|
          ≤ q0⁻¹ * |q a θ' - q a θ| := abs_log_inv_sub_le hq0 (hq_lb a θ') (hq_lb a θ)
        _ ≤ q0⁻¹ * (L * ‖θ' - θ‖) := mul_le_mul_of_nonneg_left (hLip a θ' θ) (by positivity)
        _ = (L / q0) * ‖θ' - θ‖ := by rw [div_eq_inv_mul]; ring
  have h_diff : ∀ᵐ a ∂μ, HasFDerivAt (fun θ' ↦ Real.log (1 / q a θ'))
      (innerSL ℝ (-(q a θ)⁻¹ • gradQ a θ)) θ :=
    Filter.Eventually.of_forall fun a ↦
      hasFDerivAt_log_inv_density (lt_of_lt_of_le hq0 (hq_lb a θ)) (hd a)
  have hres := (hasFDerivAt_integral_of_dominated_loc_of_lip' (s := Set.univ) Filter.univ_mem
    (fun θ' _ ↦ hq_meas θ') hq_int hF'_meas h_lipsch (integrable_const (L / q0)) h_diff).2
  rwa [(innerSL ℝ (E := E)).integral_comp_comm hscore_int] at hres

/-- **Fréchet gradient of the distributional MILR loss (`\label{Eq:gradOfmcL}`)**:
differentiating `milDistributionalLoss` under the integral signs yields `milDistributionalGrad`. -/
theorem hasFDerivAt_milDistributionalLoss {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {m m' : ℕ} {P_XY : Measure (X × Y)} {P_Y : Measure Y}
    [IsFiniteMeasure P_XY] [IsFiniteMeasure P_Y]
    (qYX : X → Y → EuclideanSpace ℝ (Fin m) → ℝ)
    (gradQYX : X → Y → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (qY : Y → EuclideanSpace ℝ (Fin m') → ℝ)
    (gradQY : Y → EuclideanSpace ℝ (Fin m') → EuclideanSpace ℝ (Fin m'))
    (lam : ℝ) (θ : WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m')))
    {Lt qt0 Lb qb0 : ℝ} (hLt : 0 ≤ Lt) (hqt0 : 0 < qt0) (hLb : 0 ≤ Lb) (hqb0 : 0 < qb0)
    (hqYX_lb : ∀ x y θ₁, qt0 ≤ qYX x y θ₁) (hqY_lb : ∀ y θ₂, qb0 ≤ qY y θ₂)
    (hLipYX : ∀ x y θ₁ θ₂, |qYX x y θ₁ - qYX x y θ₂| ≤ Lt * ‖θ₁ - θ₂‖)
    (hLipY : ∀ y θ₁ θ₂, |qY y θ₁ - qY y θ₂| ≤ Lb * ‖θ₁ - θ₂‖)
    (hdYX : ∀ x y, HasFDerivAt (qYX x y) (innerSL ℝ (gradQYX x y (WithLp.ofLp θ).1))
      (WithLp.ofLp θ).1)
    (hdY : ∀ y, HasFDerivAt (qY y) (innerSL ℝ (gradQY y (WithLp.ofLp θ).2)) (WithLp.ofLp θ).2)
    (hqYX_meas : ∀ θ₁, AEStronglyMeasurable (fun z : X × Y ↦ Real.log (1 / qYX z.1 z.2 θ₁)) P_XY)
    (hqY_meas : ∀ θ₂, AEStronglyMeasurable (fun y : Y ↦ Real.log (1 / qY y θ₂)) P_Y)
    (hqYX_int : Integrable (fun z : X × Y ↦ Real.log (1 / qYX z.1 z.2 (WithLp.ofLp θ).1)) P_XY)
    (hqY_int : Integrable (fun y : Y ↦ Real.log (1 / qY y (WithLp.ofLp θ).2)) P_Y)
    (hgradYX_meas : AEStronglyMeasurable
      (fun z : X × Y ↦ -(qYX z.1 z.2 (WithLp.ofLp θ).1)⁻¹ •
        gradQYX z.1 z.2 (WithLp.ofLp θ).1) P_XY)
    (hgradY_meas : AEStronglyMeasurable
      (fun y : Y ↦ -(qY y (WithLp.ofLp θ).2)⁻¹ • gradQY y (WithLp.ofLp θ).2) P_Y) :
    HasFDerivAt (milDistributionalLoss P_XY P_Y qYX qY lam)
      (innerSL ℝ (milDistributionalGrad P_XY P_Y qYX gradQYX qY gradQY lam θ)) θ := by
  let p₁ : WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m')) →L[ℝ]
      EuclideanSpace ℝ (Fin m) :=
    LinearMap.mkContinuous
      { toFun := fun z ↦ (WithLp.ofLp z).1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      1 (fun z ↦ by
        rw [one_mul]
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
          rw [WithLp.prod_norm_sq_eq_of_L2]; exact le_add_of_nonneg_right (sq_nonneg _)))
  let p₂ : WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m')) →L[ℝ]
      EuclideanSpace ℝ (Fin m') :=
    LinearMap.mkContinuous
      { toFun := fun z ↦ (WithLp.ofLp z).2, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      1 (fun z ↦ by
        rw [one_mul]
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
          rw [WithLp.prod_norm_sq_eq_of_L2]; exact le_add_of_nonneg_left (sq_nonneg _)))
  have hp₁ : ∀ z, p₁ z = (WithLp.ofLp z).1 := fun _ ↦ rfl
  have hp₂ : ∀ z, p₂ z = (WithLp.ofLp z).2 := fun _ ↦ rfl
  have hd_XY := (hasFDerivAt_integral_log_inv_density (μ := P_XY) (q := fun z : X × Y ↦ qYX z.1 z.2)
    (gradQ := fun z : X × Y ↦ gradQYX z.1 z.2) hLt hqt0 (fun z θ₁ ↦ hqYX_lb z.1 z.2 θ₁)
    (fun z θ₁ θ₂ ↦ hLipYX z.1 z.2 θ₁ θ₂) (fun z ↦ hdYX z.1 z.2) hqYX_meas hqYX_int
    hgradYX_meas).comp θ p₁.hasFDerivAt
  have hd_Y := ((hasFDerivAt_integral_log_inv_density (μ := P_Y) (q := qY) (gradQ := gradQY)
    hLb hqb0 hqY_lb hLipY hdY hqY_meas hqY_int hgradY_meas).comp θ p₂.hasFDerivAt).const_mul lam
  have hfun : milDistributionalLoss P_XY P_Y qYX qY lam =
      fun θ' ↦ lam * ((fun u ↦ ∫ y, Real.log (1 / qY y u) ∂P_Y) ∘ ⇑p₂) θ' +
        ((fun u ↦ ∫ z : X × Y, Real.log (1 / qYX z.1 z.2 u) ∂P_XY) ∘ ⇑p₁) θ' := by
    ext θ'; simp [milDistributionalLoss_def, hp₁, hp₂]
  have hlin : lam • ((innerSL ℝ (∫ y : Y, -(qY y (WithLp.ofLp θ).2)⁻¹ •
        gradQY y (WithLp.ofLp θ).2 ∂P_Y)).comp p₂) +
      (innerSL ℝ (∫ z : X × Y, -(qYX z.1 z.2 (WithLp.ofLp θ).1)⁻¹ •
        gradQYX z.1 z.2 (WithLp.ofLp θ).1 ∂P_XY)).comp p₁ =
      innerSL ℝ (milDistributionalGrad P_XY P_Y qYX gradQYX qY gradQY lam θ) := by
    ext v
    simp only [milDistributionalGrad_def, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, smul_eq_mul, WithLp.prod_inner_apply, hp₁, hp₂, inner_smul_left,
      RCLike.conj_to_real]
    ring
  rw [hfun, ← hlin]
  exact hd_Y.add hd_XY

/-- **Fréchet gradient of the empirical mini-batch MILR loss (`\label{Eq:gradOfmcLEmprc}`)**:
differentiating `milBatchLoss` yields `milBatchGrad`. -/
theorem hasFDerivAt_milBatchLoss {X Y : Type*} {m m' N : ℕ}
    (qYX : X → Y → EuclideanSpace ℝ (Fin m) → ℝ)
    (gradQYX : X → Y → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (qY : Y → EuclideanSpace ℝ (Fin m') → ℝ)
    (gradQY : Y → EuclideanSpace ℝ (Fin m') → EuclideanSpace ℝ (Fin m'))
    (lam : ℝ) (θ : WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m')))
    (S : Fin N → X × Y)
    (hqYX : ∀ i : Fin N, 0 < qYX (S i).1 (S i).2 (WithLp.ofLp θ).1)
    (hqY : ∀ i : Fin N, 0 < qY (S i).2 (WithLp.ofLp θ).2)
    (hdYX : ∀ i : Fin N, HasFDerivAt (qYX (S i).1 (S i).2)
      (innerSL ℝ (gradQYX (S i).1 (S i).2 (WithLp.ofLp θ).1)) (WithLp.ofLp θ).1)
    (hdY : ∀ i : Fin N, HasFDerivAt (qY (S i).2)
      (innerSL ℝ (gradQY (S i).2 (WithLp.ofLp θ).2)) (WithLp.ofLp θ).2) :
    HasFDerivAt (fun θ' ↦ milBatchLoss qYX qY lam θ' S)
      (innerSL ℝ (milBatchGrad qYX gradQYX qY gradQY lam θ S)) θ := by
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    hasFDerivAt_milSampleLoss qYX qY lam (S i).1 (S i).2 θ
      (gradQYX (S i).1 (S i).2 (WithLp.ofLp θ).1) (gradQY (S i).2 (WithLp.ofLp θ).2)
      (hqYX i) (hqY i) (hdYX i) (hdY i)
  have hscaled := hsum.const_mul (N : ℝ)⁻¹
  have hfun : (fun θ' ↦ milBatchLoss qYX qY lam θ' S) =
      fun θ' ↦ (N : ℝ)⁻¹ * ∑ i : Fin N,
        (lam * Real.log (1 / qY (S i).2 (WithLp.ofLp θ').2) +
          Real.log (1 / qYX (S i).1 (S i).2 (WithLp.ofLp θ').1)) := by
    ext θ'; exact milBatchLoss_def qYX qY lam θ' S
  have hlin : (N : ℝ)⁻¹ • ∑ i : Fin N, innerSL ℝ (WithLp.toLp 2
        (-(qYX (S i).1 (S i).2 (WithLp.ofLp θ).1)⁻¹ • gradQYX (S i).1 (S i).2 (WithLp.ofLp θ).1,
          -lam • (qY (S i).2 (WithLp.ofLp θ).2)⁻¹ • gradQY (S i).2 (WithLp.ofLp θ).2)) =
      innerSL ℝ (milBatchGrad qYX gradQYX qY gradQY lam θ S) := by
    rw [milBatchGrad_def, map_smul, map_sum]
  rw [hfun, ← hlin]
  exact hscaled

private def inlL2 {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] : E₁ →L[ℝ] WithLp 2 (E₁ × E₂) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 (x, 0)
      map_add' := fun _ _ ↦ by apply WithLp.ofLp_injective; simp
      map_smul' := fun _ _ ↦ by apply WithLp.ofLp_injective; simp }
    1 (fun x ↦ by
      rw [one_mul]
      exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
        rw [WithLp.prod_norm_sq_eq_of_L2]; simp)).le)

private def inrL2 {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] : E₂ →L[ℝ] WithLp 2 (E₁ × E₂) :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ WithLp.toLp 2 (0, y)
      map_add' := fun _ _ ↦ by apply WithLp.ofLp_injective; simp
      map_smul' := fun _ _ ↦ by apply WithLp.ofLp_injective; simp }
    1 (fun y ↦ by
      rw [one_mul]
      exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
        rw [WithLp.prod_norm_sq_eq_of_L2]; simp)).le)

private lemma toLp_pair_eq_inlL2_add_inrL2 {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] (x : E₁) (y : E₂) :
    WithLp.toLp 2 (x, y) = inlL2 x + inrL2 y := by
  apply WithLp.ofLp_injective
  change (x, y) = (x, 0) + (0, y)
  simp only [Prod.mk_add_mk, add_zero, zero_add]

private lemma integral_toLp_pair {Ω E₁ E₂ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
    {f₁ : Ω → E₁} {f₂ : Ω → E₂} (hf₁ : Integrable f₁ P) (hf₂ : Integrable f₂ P) :
    Integrable (fun ω ↦ WithLp.toLp 2 (f₁ ω, f₂ ω)) P ∧
      ∫ ω, WithLp.toLp 2 (f₁ ω, f₂ ω) ∂P = WithLp.toLp 2 (∫ ω, f₁ ω ∂P, ∫ ω, f₂ ω ∂P) := by
  have h1 : Integrable (fun ω ↦ inlL2 (E₂ := E₂) (f₁ ω)) P := (inlL2 (E₂ := E₂)).integrable_comp hf₁
  have h2 : Integrable (fun ω ↦ inrL2 (E₁ := E₁) (f₂ ω)) P := (inrL2 (E₁ := E₁)).integrable_comp hf₂
  have hfun : (fun ω ↦ WithLp.toLp 2 (f₁ ω, f₂ ω)) =
      fun ω ↦ inlL2 (E₂ := E₂) (f₁ ω) + inrL2 (E₁ := E₁) (f₂ ω) := by
    ext ω; exact toLp_pair_eq_inlL2_add_inrL2 (f₁ ω) (f₂ ω)
  refine ⟨hfun ▸ h1.add h2, ?_⟩
  rw [hfun, MeasureTheory.integral_add h1 h2, (inlL2 (E₂ := E₂)).integral_comp_comm hf₁,
    (inrL2 (E₁ := E₁)).integral_comp_comm hf₂, ← toLp_pair_eq_inlL2_add_inrL2]

private lemma milBatchGrad_unbiased_aux {Ω X Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace Y] {m m' N : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {P_XY : Measure (X × Y)} {P_Y : Measure Y}
    (qYX : X → Y → EuclideanSpace ℝ (Fin m) → ℝ)
    (gradQYX : X → Y → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (qY : Y → EuclideanSpace ℝ (Fin m') → ℝ)
    (gradQY : Y → EuclideanSpace ℝ (Fin m') → EuclideanSpace ℝ (Fin m'))
    (lam : ℝ) (hN : 0 < N) (B : Ω → Fin N → X × Y)
    (θ' : WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m')))
    (hscoreYX_int : ∀ i : Fin N, Integrable (fun ω ↦
      -(qYX (B ω i).1 (B ω i).2 (WithLp.ofLp θ').1)⁻¹ •
        gradQYX (B ω i).1 (B ω i).2 (WithLp.ofLp θ').1) P)
    (hscoreY_int : ∀ i : Fin N, Integrable (fun ω ↦
      -(qY (B ω i).2 (WithLp.ofLp θ').2)⁻¹ • gradQY (B ω i).2 (WithLp.ofLp θ').2) P)
    (hscoreYX_mean : ∀ i : Fin N,
      ∫ ω, -(qYX (B ω i).1 (B ω i).2 (WithLp.ofLp θ').1)⁻¹ •
        gradQYX (B ω i).1 (B ω i).2 (WithLp.ofLp θ').1 ∂P =
      ∫ z : X × Y, -(qYX z.1 z.2 (WithLp.ofLp θ').1)⁻¹ •
        gradQYX z.1 z.2 (WithLp.ofLp θ').1 ∂P_XY)
    (hscoreY_mean : ∀ i : Fin N,
      ∫ ω, -(qY (B ω i).2 (WithLp.ofLp θ').2)⁻¹ • gradQY (B ω i).2 (WithLp.ofLp θ').2 ∂P =
      ∫ y : Y, -(qY y (WithLp.ofLp θ').2)⁻¹ • gradQY y (WithLp.ofLp θ').2 ∂P_Y) :
    ∫ ω, (milBatchGrad qYX gradQYX qY gradQY lam θ' (B ω) -
      milDistributionalGrad P_XY P_Y qYX gradQYX qY gradQY lam θ') ∂P = 0 := by
  let sampleGrad : X × Y → WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m')) :=
    fun z ↦ WithLp.toLp 2
      (-(qYX z.1 z.2 (WithLp.ofLp θ').1)⁻¹ • gradQYX z.1 z.2 (WithLp.ofLp θ').1,
        lam • (-(qY z.2 (WithLp.ofLp θ').2)⁻¹ • gradQY z.2 (WithLp.ofLp θ').2))
  have hbatch (ω : Ω) : milBatchGrad qYX gradQYX qY gradQY lam θ' (B ω) =
      (N : ℝ)⁻¹ • ∑ i : Fin N, sampleGrad (B ω i) := by
    rw [milBatchGrad_def]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [sampleGrad]
    simp only [neg_smul, smul_neg]
  have hY_smul (i : Fin N) : Integrable (fun ω ↦
      lam • (-(qY (B ω i).2 (WithLp.ofLp θ').2)⁻¹ • gradQY (B ω i).2 (WithLp.ofLp θ').2)) P :=
    (hscoreY_int i).smul lam
  have hpair (i : Fin N) := integral_toLp_pair (hscoreYX_int i) (hY_smul i)
  have hmean (i : Fin N) : ∫ ω, sampleGrad (B ω i) ∂P =
      milDistributionalGrad P_XY P_Y qYX gradQYX qY gradQY lam θ' := by
    dsimp only [sampleGrad]
    rw [(hpair i).2, MeasureTheory.integral_smul, hscoreYX_mean i, hscoreY_mean i,
      milDistributionalGrad_def]
  simp_rw [hbatch]
  exact minibatch_grad_unbiased hN (fun i ω ↦ B ω i) sampleGrad
    (milDistributionalGrad P_XY P_Y qYX gradQYX qY gradQY lam θ') (fun i ↦ (hpair i).1) hmean

/-- **Algorithm 1 Convergence Rate for MILR (`\label{Alg:SGD}`, `\label{Thm:cnvgcRt}`)**:
wires mini-batch MILR gradients `milBatchGrad` and distributional MILR loss/gradient
`(milDistributionalLoss, milDistributionalGrad)` into Theorem 4.1, deriving gradient
unbiasedness internally from fresh-batch independence (`IndepFun (θ t) (S t) P`) and
identically distributed per-sample scores. -/
theorem sgd_milr_convergence_rate {Ω X Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace Y] {m m' N T : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {P_XY : Measure (X × Y)} {P_Y : Measure Y}
    (qYX : X → Y → EuclideanSpace ℝ (Fin m) → ℝ)
    (gradQYX : X → Y → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (qY : Y → EuclideanSpace ℝ (Fin m') → ℝ)
    (gradQY : Y → EuclideanSpace ℝ (Fin m') → EuclideanSpace ℝ (Fin m'))
    {lam s ε : ℝ} (hN : 0 < N) (hs : 0 < s) (hT : 0 < T)
    (hL : TauCeti.HasLipschitzGrad s
      (milDistributionalLoss P_XY P_Y qYX qY lam)
      (milDistributionalGrad P_XY P_Y qYX gradQYX qY gradQY lam))
    (hbdd : BddBelow (Set.range (milDistributionalLoss P_XY P_Y qYX qY lam)))
    (η : ℕ → ℝ) (hη0 : ∀ t < T, 0 < η t) (hη : ∀ t < T, η t < 2 / s)
    (θ : ℕ → Ω → WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m')))
    (S : ℕ → Ω → Fin N → X × Y)
    (θ₀ : WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m')))
    (hinit : θ 0 = fun _ ↦ θ₀)
    (hstep : ∀ t < T, ∀ ω, θ (t + 1) ω =
      sgdStep (θ t ω) (milBatchGrad qYX gradQYX qY gradQY lam (θ t ω) (S t ω)) (η t))
    (hind : ∀ t < T, ProbabilityTheory.IndepFun (θ t) (S t) P)
    (hθm : ∀ t < T, AEMeasurable (θ t) P) (hSm : ∀ t < T, AEMeasurable (S t) P)
    (hscoreYX_int : ∀ t < T, ∀ (θ₁ : EuclideanSpace ℝ (Fin m)) (i : Fin N), Integrable (fun ω ↦
      -(qYX (S t ω i).1 (S t ω i).2 θ₁)⁻¹ • gradQYX (S t ω i).1 (S t ω i).2 θ₁) P)
    (hscoreY_int : ∀ t < T, ∀ (θ₂ : EuclideanSpace ℝ (Fin m')) (i : Fin N), Integrable (fun ω ↦
      -(qY (S t ω i).2 θ₂)⁻¹ • gradQY (S t ω i).2 θ₂) P)
    (hscoreYX_mean : ∀ t < T, ∀ (θ₁ : EuclideanSpace ℝ (Fin m)) (i : Fin N),
      ∫ ω, -(qYX (S t ω i).1 (S t ω i).2 θ₁)⁻¹ • gradQYX (S t ω i).1 (S t ω i).2 θ₁ ∂P =
      ∫ z : X × Y, -(qYX z.1 z.2 θ₁)⁻¹ • gradQYX z.1 z.2 θ₁ ∂P_XY)
    (hscoreY_mean : ∀ t < T, ∀ (θ₂ : EuclideanSpace ℝ (Fin m')) (i : Fin N),
      ∫ ω, -(qY (S t ω i).2 θ₂)⁻¹ • gradQY (S t ω i).2 θ₂ ∂P =
      ∫ y : Y, -(qY y θ₂)⁻¹ • gradQY y θ₂ ∂P_Y)
    (hint_prod : ∀ t < T, Integrable
      (fun p : WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m')) ×
          (Fin N → X × Y) ↦
        ⟪milDistributionalGrad P_XY P_Y qYX gradQYX qY gradQY lam p.1,
          milBatchGrad qYX gradQYX qY gradQY lam p.1 p.2 -
            milDistributionalGrad P_XY P_Y qYX gradQYX qY gradQY lam p.1⟫)
      ((P.map (θ t)).prod (P.map (S t))))
    (hint_g : ∀ t < T, ∀ θ', Integrable (fun s : Fin N → X × Y ↦
      milBatchGrad qYX gradQYX qY gradQY lam θ' s -
        milDistributionalGrad P_XY P_Y qYX gradQYX qY gradQY lam θ') (P.map (S t)))
    (hint_grad : ∀ t < T, Integrable (fun ω ↦
      ‖milDistributionalGrad P_XY P_Y qYX gradQYX qY gradQY lam (θ t ω)‖ ^ 2) P)
    (hint_L : ∀ t ≤ T, Integrable (fun ω ↦
      milDistributionalLoss P_XY P_Y qYX qY lam (θ t ω)) P)
    (hint_err : ∀ t < T, Integrable (fun ω ↦
      ‖milBatchGrad qYX gradQYX qY gradQY lam (θ t ω) (S t ω) -
        milDistributionalGrad P_XY P_Y qYX gradQYX qY gradQY lam (θ t ω)‖ ^ 2) P)
    (hε : 0 < ε)
    (hT_bound :
      (milDistributionalLoss P_XY P_Y qYX qY lam θ₀ -
          sInf (Set.range (milDistributionalLoss P_XY P_Y qYX qY lam))) /
        ((Finset.range T).inf' (Finset.nonempty_range_iff.mpr hT.ne')
          (fun t ↦ η t - s / 2 * (η t) ^ 2) * ε) +
        2 / (s * (Finset.range T).inf' (Finset.nonempty_range_iff.mpr hT.ne')
          (fun t ↦ η t - s / 2 * (η t) ^ 2) * ε) *
          ∑ t ∈ Finset.range T, ∫ ω,
            ‖milBatchGrad qYX gradQYX qY gradQY lam (θ t ω) (S t ω) -
              milDistributionalGrad P_XY P_Y qYX gradQYX qY gradQY lam (θ t ω)‖ ^ 2 ∂P ≤
        (T : ℝ)) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω,
      ‖milDistributionalGrad P_XY P_Y qYX gradQYX qY gradQY lam (θ t ω)‖ ^ 2 ∂P ≤ ε := by
  let gradL := milDistributionalGrad P_XY P_Y qYX gradQYX qY gradQY lam
  let gBatch := fun θ' (s : Fin N → X × Y) ↦ milBatchGrad qYX gradQYX qY gradQY lam θ' s
  have h_unbiased : ∀ t < T,
      ∫ ω, ⟪gradL (θ t ω), gBatch (θ t ω) (S t ω) - gradL (θ t ω)⟫ ∂P = 0 := fun t ht ↦
    integral_inner_grad_sub_eq_zero_of_indepFun (hind t ht) (hθm t ht) (hSm t ht)
      (hint_prod t ht) (hint_g t ht) fun θ' ↦
      milBatchGrad_unbiased_aux qYX gradQYX qY gradQY lam hN (S t) θ'
        (hscoreYX_int t ht (WithLp.ofLp θ').1) (hscoreY_int t ht (WithLp.ofLp θ').2)
        (hscoreYX_mean t ht (WithLp.ofLp θ').1) (hscoreY_mean t ht (WithLp.ofLp θ').2)
  have hint_inner : ∀ t < T, Integrable
      (fun ω ↦ ⟪gradL (θ t ω), gBatch (θ t ω) (S t ω) - gradL (θ t ω)⟫) P := by
    intro t ht
    have hpair_eq : P.map (fun ω ↦ (θ t ω, S t ω)) = (P.map (θ t)).prod (P.map (S t)) :=
      (hind t ht).map_prod_eq_prod_map_map (hθm t ht) (hSm t ht)
    exact (integrable_map_measure (hpair_eq ▸ (hint_prod t ht).aestronglyMeasurable)
      ((hθm t ht).prodMk (hSm t ht))).mp (hpair_eq.symm ▸ hint_prod t ht)
  exact sgd_convergence_rate_of_bddBelow hL hs hT η hη0 hη θ (fun t ω ↦ gBatch (θ t ω) (S t ω))
    hstep h_unbiased hint_grad hint_L hint_err hint_inner hbdd θ₀ hinit hε hT_bound

end MILRObjective

/-! ### 4. Counterexample to Literal Unsquared Conclusion and Non-Degenerate Witness -/

section CounterexampleAndWitness

/-- **Counterexample to the literal unsquared conclusion of Theorem 4.1 / Theorem A.3**
(`00AISTAT_main.tex`, lines 363, 673): on `E = ℝ` with `ℒ θ = θ² / 2`, `s = 1`, `η = 1 / 2`,
`θ₀ = 1 / 10`, `T = 2`, `ε = 1 / 150`, and exact gradients, all hypotheses hold yet the average
unsquared gradient norm strictly exceeds `ε`. -/
theorem not_sgd_unsquared_grad_norm_le_eps :
    ¬ ∀ (s ε : ℝ) (ℒ gradL : ℝ → ℝ) (T : ℕ) (η : ℕ → ℝ) (θ₀ : ℝ) (θ g : ℕ → Unit → ℝ),
      TauCeti.HasLipschitzGrad s ℒ gradL → 0 < s → BddBelow (Set.range ℒ) → 0 < T →
      (∀ t < T, 0 < η t) → (∀ t < T, η t < 2 / s) → θ 0 = (fun _ ↦ θ₀) →
      (∀ t < T, ∀ ω, θ (t + 1) ω = sgdStep (θ t ω) (g t ω) (η t)) →
      (∀ t < T, ∫ ω, ⟪gradL (θ t ω), g t ω - gradL (θ t ω)⟫ ∂(Measure.dirac ()) = 0) →
      (∀ t < T, Integrable (fun ω ↦ ‖gradL (θ t ω)‖ ^ 2) (Measure.dirac ())) →
      (∀ t ≤ T, Integrable (fun ω ↦ ℒ (θ t ω)) (Measure.dirac ())) →
      (∀ t < T, Integrable (fun ω ↦ ‖g t ω - gradL (θ t ω)‖ ^ 2) (Measure.dirac ())) →
      (∀ t < T, Integrable (fun ω ↦ ⟪gradL (θ t ω), g t ω - gradL (θ t ω)⟫)
        (Measure.dirac ())) → 0 < ε →
      (∀ hT : 0 < T, (ℒ θ₀ - sInf (Set.range ℒ)) /
          ((Finset.range T).inf' (Finset.nonempty_range_iff.mpr hT.ne')
            (fun t ↦ η t - s / 2 * (η t) ^ 2) * ε) +
        2 / (s * (Finset.range T).inf' (Finset.nonempty_range_iff.mpr hT.ne')
            (fun t ↦ η t - s / 2 * (η t) ^ 2) * ε) *
          ∑ t ∈ Finset.range T, ∫ ω, ‖g t ω - gradL (θ t ω)‖ ^ 2 ∂(Measure.dirac ()) ≤ (T : ℝ)) →
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.Ico 1 T, ∫ ω, ‖gradL (θ t ω)‖ ∂(Measure.dirac ()) ≤ ε := by
  intro hall
  let ℒ : ℝ → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
  let θ : ℕ → Unit → ℝ := fun t _ ↦ (1 / 10 : ℝ) * (1 / 2 : ℝ) ^ t
  let g : ℕ → Unit → ℝ := fun t ω ↦ θ t ω
  have hbdd : BddBelow (Set.range ℒ) := ⟨0, by rintro _ ⟨x, rfl⟩; positivity⟩
  have hinf : sInf (Set.range ℒ) = 0 :=
    le_antisymm (csInf_le hbdd ⟨0, by simp [ℒ]⟩)
      (le_csInf ⟨ℒ 0, 0, rfl⟩ (by rintro _ ⟨x, rfl⟩; positivity))
  have hint_unit (f : Unit → ℝ) : Integrable f (Measure.dirac ()) := by
    have : f = fun _ ↦ f () := by ext ⟨⟩; rfl
    rw [this]; exact integrable_const (f ())
  have hbound := hall 1 (1 / 150) ℒ id 2 (fun _ ↦ 1 / 2) (1 / 10) θ g
    TauCeti.hasLipschitzGrad_half_norm_sq (by norm_num) hbdd (by decide)
    (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num) (by ext _; simp [θ])
    (fun t _ _ ↦ by simp only [θ, g, sgdStep_def, smul_eq_mul, pow_succ]; ring)
    (fun _ _ ↦ by simp [g]) (fun _ _ ↦ hint_unit _) (fun _ _ ↦ hint_unit _)
    (fun _ _ ↦ hint_unit _) (fun _ _ ↦ hint_unit _) (by norm_num)
    (fun _ ↦ by
      have hα : (Finset.range 2).inf' (Finset.nonempty_range_iff.mpr (by decide))
          (fun _ ↦ (1 / 2 : ℝ) - 1 / 2 * (1 / 2) ^ 2) = 3 / 8 := by
        have hr : Finset.range 2 = {0, 1} := by decide
        simp only [hr]; norm_num
      rw [hα, hinf]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, integral_dirac, g,
        id_eq, sub_self, norm_zero, sq, mul_zero, add_zero, ℒ, Real.norm_eq_abs]
      norm_num)
  have hIco : Finset.Ico 1 2 = {1} := by decide
  rw [hIco, Finset.sum_singleton, integral_dirac] at hbound
  simp only [id_eq, θ, pow_one, Real.norm_eq_abs] at hbound
  norm_num at hbound

/-- Unconditional non-degenerate witness for `sgd_convergence_rate_of_bddBelow` on
`EuclideanSpace ℝ (Fin 2)` with `ℒ θ = ‖θ‖² / 2`, `s = 1`, uniform probability measure on `Bool`,
nonzero initialization `θ₀ = (1, 0)`, and nontrivial zero-mean stochastic gradient noise. -/
theorem witness_sgd_convergence_rate :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P)
      (θ g : ℕ → Bool → EuclideanSpace ℝ (Fin 2)),
      θ 0 = (fun _ ↦ WithLp.toLp 2 ![1, 0]) ∧ (∀ ω, ‖g 0 ω - θ 0 ω‖ = 1) ∧
      (2 : ℝ)⁻¹ * ∑ t ∈ Finset.range 2, ∫ ω, ‖θ t ω‖ ^ 2 ∂P ≤ 5 / 2 := by
  let P : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac false +
    (1 / 2 : ℝ≥0∞) • Measure.dirac true
  have hP_prob : IsProbabilityMeasure P := ⟨by
    simp only [P, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply, mem_univ,
      indicator_of_mem, Pi.one_apply, mul_one]
    rw [← two_mul, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]⟩
  let θ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let ξ : Bool → EuclideanSpace ℝ (Fin 2) := fun b ↦ WithLp.toLp 2 ![0, if b then (1 : ℝ) else -1]
  let θ : ℕ → Bool → EuclideanSpace ℝ (Fin 2) := fun t b ↦
    match t with | 0 => θ₀ | 1 => -ξ b | _ => 0
  let g : ℕ → Bool → EuclideanSpace ℝ (Fin 2) := fun t b ↦
    match t with | 0 => θ₀ + ξ b | _ => θ t b
  have hξ_norm (b : Bool) : ‖ξ b‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; cases b <;> simp [ξ]
  have hθ₀_norm : ‖θ₀‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [θ₀]
  have hinner0 (b : Bool) : ⟪θ₀, ξ b⟫ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    cases b <;> simp [θ₀, ξ]
  have hbdd : BddBelow (Set.range fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 / 2) :=
    ⟨0, by rintro _ ⟨x, rfl⟩; positivity⟩
  have hinf : sInf (Set.range fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 / 2) = 0 := by
    refine le_antisymm (csInf_le hbdd ⟨0, by simp⟩) (le_csInf ⟨0, 0, by simp⟩ ?_)
    rintro _ ⟨x, rfl⟩; positivity
  have hint_P {f : Bool → ℝ} : Integrable f P := by
    refine Integrable.add_measure ?_ ?_ <;>
      exact (integrable_dirac (by simp)).smul_measure (by simp)
  have hrate := sgd_convergence_rate_of_bddBelow (P := P)
    (ℒ := fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 / 2) (gradL := id) (s := 1) (ε := 5 / 2)
    TauCeti.hasLipschitzGrad_half_norm_sq (by norm_num) (T := 2) (by decide)
    (fun _ ↦ 1) (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num) θ g
    (fun t ht b ↦ by interval_cases t <;> simp [θ, g, sgdStep_def])
    (fun t ht ↦ by interval_cases t <;> simp [θ, g, hinner0])
    (fun _ _ ↦ hint_P) (fun _ _ ↦ hint_P) (fun _ _ ↦ hint_P) (fun _ _ ↦ hint_P) hbdd θ₀ rfl
    (by norm_num) (by
      have hα : (Finset.range 2).inf' (Finset.nonempty_range_iff.mpr (by decide))
          (fun _ ↦ (1 : ℝ) - 1 / 2 * (1 : ℝ) ^ 2) = 1 / 2 := by
        have hr : Finset.range 2 = {0, 1} := by decide
        simp only [hr]; norm_num
      have herr0 : ∫ ω, ‖g 0 ω - θ 0 ω‖ ^ 2 ∂P = 1 := by
        have hc : (fun ω ↦ ‖g 0 ω - θ 0 ω‖ ^ 2) = fun _ ↦ (1 : ℝ) := by
          ext b; simp [θ, g, hξ_norm b]
        rw [hc, MeasureTheory.integral_const, probReal_univ, one_smul]
      rw [hα, hinf, hθ₀_norm]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, id_eq]
      rw [herr0]
      simp only [g, θ, sub_self, norm_zero, sq, mul_zero, integral_zero, add_zero]
      norm_num)
  exact ⟨P, hP_prob, θ, g, rfl, fun b ↦ by simp [θ, g, hξ_norm b], hrate⟩

end CounterexampleAndWitness

end Papers.arxiv_2211_12685

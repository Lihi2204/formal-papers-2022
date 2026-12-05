module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Colin Hagemeyer, "Learning Linear
   Symmetries in Data Using Moment Matching", arXiv:2204.01213 (v1),
   https://arxiv.org/abs/2204.01213. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.StrongLaw
public import Papers.arxiv_2204_01213.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Finite-Sample Eigenvector Perturbation Bounds, Consistency, and MMD Fine-Tuning

This module formalizes Sections 5.1, 5.1.1, 5.3, 5.4, and Section 6 from Colin Hagemeyer,
*Learning Linear Symmetries in Data Using Moment Matching* (`arXiv:2204.01213v1`):
- Normalized mean coordinate ranking score, Squared Exponential kernel, and Mahalanobis
  Squared Exponential kernel (Section 5.1);
- Proposition 9 (repaired): equivalence between CLT-based Bayesian model selection likelihood
  inequality and the normalized sample-mean threshold (Section 5.1.1);
- Theorem 1: finite-sample eigenvalue and eigenvector perturbation bounds and projected sample
  mean error bound under an eigenvalue separation gap (Section 5.3);
- Corollary 2: strong consistency and `√n`-consistency of projected sample means along estimated
  eigenvectors, including specialization under second- and fourth-moment bounds and the strong law
  of large numbers (`strong_law_sample_mean`, Section 5.3);
- Corollary 3 (repaired): consistency in probability of thresholded symmetry-direction
  indicators `𝕀(|μ̂_k| < a_n)` when `a_n → 0` and `(√n * a_n)⁻¹ → 0` (Section 5.3);
- Covariance-adjusted ranking statistic (Section 5.4) and linear MMD fine-tuning parameterization
  `W D Wᵀ` (Section 6).
-/

public section

open Filter MeasureTheory ProbabilityTheory InnerProductSpace
open scoped ENNReal NNReal Real RealInnerProductSpace Matrix Topology

namespace Papers.arxiv_2204_01213

section Section5_1

/-- **Section 5.1** (`arXiv:2204.01213v1`, line 524): Standard-deviation-normalized mean
coordinate score `|a_i| / √λ_i` used to rank eigenvector directions for negation. -/
@[expose] noncomputable def normalizedMeanScore (a lam : ℝ) : ℝ :=
  |a| / Real.sqrt lam

lemma normalizedMeanScore_def :
    normalizedMeanScore = fun a lam : ℝ => |a| / Real.sqrt lam :=
  rfl

@[simp]
lemma normalizedMeanScore_apply (a lam : ℝ) :
    normalizedMeanScore a lam = |a| / Real.sqrt lam :=
  rfl

lemma normalizedMeanScore_nonneg (a lam : ℝ) :
    0 ≤ normalizedMeanScore a lam :=
  div_nonneg (abs_nonneg a) (Real.sqrt_nonneg lam)

/-- **Section 5.1** (`arXiv:2204.01213v1`, line 528): Squared Exponential (RBF) kernel
`k(x, x') = exp(-‖x - x'‖²)` used for Maximum Mean Discrepancy model selection. -/
@[expose] noncomputable def sqExpKernel {E : Type*} [NormedAddCommGroup E] (x x' : E) : ℝ :=
  Real.exp (-‖x - x'‖ ^ 2)

lemma sqExpKernel_def {E : Type*} [NormedAddCommGroup E] :
    (sqExpKernel : E → E → ℝ) = fun x x' => Real.exp (-‖x - x'‖ ^ 2) :=
  rfl

@[simp]
lemma sqExpKernel_apply {E : Type*} [NormedAddCommGroup E] (x x' : E) :
    sqExpKernel x x' = Real.exp (-‖x - x'‖ ^ 2) :=
  rfl

lemma sqExpKernel_self {E : Type*} [NormedAddCommGroup E] (x : E) :
    sqExpKernel x x = 1 := by
  simp [sqExpKernel]

lemma sqExpKernel_symm {E : Type*} [NormedAddCommGroup E] (x x' : E) :
    sqExpKernel x x' = sqExpKernel x' x := by
  simp [sqExpKernel, norm_sub_rev]

lemma sqExpKernel_pos {E : Type*} [NormedAddCommGroup E] (x x' : E) :
    0 < sqExpKernel x x' :=
  Real.exp_pos _

lemma sqExpKernel_le_one {E : Type*} [NormedAddCommGroup E] (x x' : E) :
    sqExpKernel x x' ≤ 1 := by
  rw [sqExpKernel_apply, Real.exp_le_one_iff]
  nlinarith [norm_nonneg (x - x')]

/-- **Section 5.1** (`arXiv:2204.01213v1`, line 528): Mahalanobis / precision-weighted Squared
Exponential kernel `k_{Ω'}(x, x') = exp(-⟪x - x', Ω' (x - x')⟫ / 2)`. -/
@[expose] noncomputable def mahalanobisSqExpKernel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (Ω' : E →L[ℝ] E) (x x' : E) : ℝ :=
  Real.exp (-⟪x - x', Ω' (x - x')⟫ / 2)

lemma mahalanobisSqExpKernel_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (Ω' : E →L[ℝ] E) :
    mahalanobisSqExpKernel Ω' = fun x x' => Real.exp (-⟪x - x', Ω' (x - x')⟫ / 2) :=
  rfl

@[simp]
lemma mahalanobisSqExpKernel_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (Ω' : E →L[ℝ] E) (x x' : E) :
    mahalanobisSqExpKernel Ω' x x' = Real.exp (-⟪x - x', Ω' (x - x')⟫ / 2) :=
  rfl

lemma mahalanobisSqExpKernel_self {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (Ω' : E →L[ℝ] E) (x : E) :
    mahalanobisSqExpKernel Ω' x x = 1 := by
  simp [mahalanobisSqExpKernel]

lemma mahalanobisSqExpKernel_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (Ω' : E →L[ℝ] E) (x x' : E) :
    0 < mahalanobisSqExpKernel Ω' x x' :=
  Real.exp_pos _

end Section5_1

section Proposition9

/-- **Proposition 9 (repaired)** (`arXiv:2204.01213v1`, Section 5.1.1, lines 557–575): Under the
CLT Gaussian approximations `m₀ : 𝒩(0, λ / N)` and `m₁ : 𝒩(0, λ + λ / N)` with `N ≥ 1` and
`λ > 0`, the fixed-vector model `m₁` assigns strictly higher likelihood to `x` than the unfixed
model `m₀` if and only if `|x| / √λ > √((N + 1) log(N + 1)) / N`. -/
theorem prop_clt_bayesian_model_selection {N : ℕ} (hN : 1 ≤ N) {lam : ℝ} (hlam : 0 < lam)
    (x : ℝ) :
    let v₀ : ℝ≥0 := ⟨lam / N, by positivity⟩
    let v₁ : ℝ≥0 := ⟨lam + lam / N, by positivity⟩
    ProbabilityTheory.gaussianPDFReal 0 v₀ x < ProbabilityTheory.gaussianPDFReal 0 v₁ x ↔
      Real.sqrt ((N + 1 : ℝ) * Real.log (N + 1)) / N < |x| / Real.sqrt lam := by
  intro v₀ v₁
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hNp1 : (1 : ℝ) < (N : ℝ) + 1 := by linarith
  have hNp1_pos : (0 : ℝ) < (N : ℝ) + 1 := by linarith
  have hv₀_val : (v₀ : ℝ) = lam / N := rfl
  have hv₁_val : (v₁ : ℝ) = lam * ((N : ℝ) + 1) / N := by
    change lam + lam / N = lam * ((N : ℝ) + 1) / N
    field_simp
  have hc₀_pos : 0 < Real.sqrt (2 * Real.pi * (v₀ : ℝ)) := by
    rw [hv₀_val]
    positivity
  have hc₁_eq : Real.sqrt (2 * Real.pi * (v₁ : ℝ)) =
      Real.sqrt (2 * Real.pi * (v₀ : ℝ)) * Real.sqrt ((N : ℝ) + 1) := by
    have hmul : 2 * Real.pi * (v₁ : ℝ) = (2 * Real.pi * (v₀ : ℝ)) * ((N : ℝ) + 1) := by
      rw [hv₀_val, hv₁_val]
      ring
    rw [hmul, Real.sqrt_mul (by positivity)]
  have hc₁_pos : 0 < Real.sqrt (2 * Real.pi * (v₁ : ℝ)) := by
    rw [hc₁_eq]
    positivity
  have hpdf : ProbabilityTheory.gaussianPDFReal 0 v₀ x < ProbabilityTheory.gaussianPDFReal 0 v₁ x ↔
      Real.sqrt ((N : ℝ) + 1) * Real.exp (-x ^ 2 / (2 * (v₀ : ℝ))) <
        Real.exp (-x ^ 2 / (2 * (v₁ : ℝ))) := by
    rw [ProbabilityTheory.gaussianPDFReal, ProbabilityTheory.gaussianPDFReal]
    simp only [sub_zero]
    rw [← mul_lt_mul_iff_of_pos_left hc₁_pos]
    have h_lhs : Real.sqrt (2 * Real.pi * (v₁ : ℝ)) *
        ((Real.sqrt (2 * Real.pi * (v₀ : ℝ)))⁻¹ * Real.exp (-x ^ 2 / (2 * (v₀ : ℝ)))) =
        Real.sqrt ((N : ℝ) + 1) * Real.exp (-x ^ 2 / (2 * (v₀ : ℝ))) := by
      rw [hc₁_eq]
      field_simp [hc₀_pos.ne']
    have h_rhs : Real.sqrt (2 * Real.pi * (v₁ : ℝ)) *
        ((Real.sqrt (2 * Real.pi * (v₁ : ℝ)))⁻¹ * Real.exp (-x ^ 2 / (2 * (v₁ : ℝ)))) =
        Real.exp (-x ^ 2 / (2 * (v₁ : ℝ))) := by
      field_simp [hc₁_pos.ne']
    rw [h_lhs, h_rhs]
  have hlog : Real.sqrt ((N : ℝ) + 1) * Real.exp (-x ^ 2 / (2 * (v₀ : ℝ))) <
      Real.exp (-x ^ 2 / (2 * (v₁ : ℝ))) ↔
      Real.log ((N : ℝ) + 1) / 2 + (-x ^ 2 / (2 * (v₀ : ℝ))) <
        -x ^ 2 / (2 * (v₁ : ℝ)) := by
    have hpos_lhs : 0 < Real.sqrt ((N : ℝ) + 1) * Real.exp (-x ^ 2 / (2 * (v₀ : ℝ))) := by
      positivity
    rw [← Real.log_lt_log_iff hpos_lhs (Real.exp_pos _),
      Real.log_mul (Real.sqrt_ne_zero'.mpr hNp1_pos) (Real.exp_ne_zero _),
      Real.log_sqrt hNp1_pos.le, Real.log_exp, Real.log_exp]
  have halg : Real.log ((N : ℝ) + 1) / 2 + (-x ^ 2 / (2 * (v₀ : ℝ))) <
      -x ^ 2 / (2 * (v₁ : ℝ)) ↔
      ((N : ℝ) + 1) * Real.log ((N : ℝ) + 1) / (N : ℝ) ^ 2 < x ^ 2 / lam := by
    rw [hv₀_val, hv₁_val]
    have h1 : -x ^ 2 / (2 * (lam / N)) = -(x ^ 2 * N) / (2 * lam) := by
      field_simp
    have h2 : -x ^ 2 / (2 * (lam * ((N : ℝ) + 1) / N)) =
        -(x ^ 2 * N) / (2 * lam * ((N : ℝ) + 1)) := by
      field_simp
    rw [h1, h2]
    have hl : (Real.log ((N : ℝ) + 1) / 2 + -(x ^ 2 * N) / (2 * lam)) *
        (2 * lam * ((N : ℝ) + 1)) =
        Real.log ((N : ℝ) + 1) * (lam * ((N : ℝ) + 1)) - x ^ 2 * N * ((N : ℝ) + 1) := by
      field_simp
      ring
    have hr : -(x ^ 2 * N) / (2 * lam * ((N : ℝ) + 1)) * (2 * lam * ((N : ℝ) + 1)) =
        -(x ^ 2 * N) := by
      field_simp
    constructor <;> intro h
    · have hmul := mul_lt_mul_of_pos_right h (show 0 < 2 * lam * ((N : ℝ) + 1) by positivity)
      rw [hl, hr] at hmul
      rw [div_lt_div_iff₀ (by positivity) hlam]
      nlinarith
    · rw [div_lt_div_iff₀ (by positivity) hlam] at h
      have h3 : (Real.log ((N : ℝ) + 1) / 2 + -(x ^ 2 * N) / (2 * lam)) *
          (2 * lam * ((N : ℝ) + 1)) <
          -(x ^ 2 * N) / (2 * lam * ((N : ℝ) + 1)) * (2 * lam * ((N : ℝ) + 1)) := by
        rw [hl, hr]
        nlinarith
      exact lt_of_mul_lt_mul_right h3 (by positivity)
  have hsq : ((N : ℝ) + 1) * Real.log ((N : ℝ) + 1) / (N : ℝ) ^ 2 < x ^ 2 / lam ↔
      Real.sqrt (((N : ℝ) + 1) * Real.log ((N : ℝ) + 1)) / N < |x| / Real.sqrt lam := by
    have hlog_pos : 0 < Real.log ((N : ℝ) + 1) := Real.log_pos hNp1
    have hnum_nonneg : 0 ≤ ((N : ℝ) + 1) * Real.log ((N : ℝ) + 1) := by positivity
    have hL_nonneg : 0 ≤ Real.sqrt (((N : ℝ) + 1) * Real.log ((N : ℝ) + 1)) / N := by positivity
    have hR_nonneg : 0 ≤ |x| / Real.sqrt lam := by positivity
    have hL_sq : (Real.sqrt (((N : ℝ) + 1) * Real.log ((N : ℝ) + 1)) / N) ^ 2 =
        ((N : ℝ) + 1) * Real.log ((N : ℝ) + 1) / (N : ℝ) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hnum_nonneg]
    have hR_sq : (|x| / Real.sqrt lam) ^ 2 = x ^ 2 / lam := by
      rw [div_pow, sq_abs, Real.sq_sqrt hlam.le]
    rw [← hL_sq, ← hR_sq]
    exact ⟨fun h => lt_of_pow_lt_pow_left₀ 2 hR_nonneg h,
      fun h => pow_lt_pow_left₀ h hL_nonneg two_ne_zero⟩
  exact hpdf.trans (hlog.trans (halg.trans hsq))

/-- Equality boundary of **Proposition 9 (repaired)** (`arXiv:2204.01213v1`, Section 5.1.1):
the two Gaussian densities are equal if and only if `|x| / √λ = √((N + 1) log(N + 1)) / N`. -/
theorem prop_clt_bayesian_model_selection_eq {N : ℕ} (hN : 1 ≤ N) {lam : ℝ} (hlam : 0 < lam)
    (x : ℝ) :
    let v₀ : ℝ≥0 := ⟨lam / N, by positivity⟩
    let v₁ : ℝ≥0 := ⟨lam + lam / N, by positivity⟩
    ProbabilityTheory.gaussianPDFReal 0 v₀ x = ProbabilityTheory.gaussianPDFReal 0 v₁ x ↔
      |x| / Real.sqrt lam = Real.sqrt ((N + 1 : ℝ) * Real.log (N + 1)) / N := by
  intro v₀ v₁
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hNp1 : (1 : ℝ) < (N : ℝ) + 1 := by linarith
  have hNp1_pos : (0 : ℝ) < (N : ℝ) + 1 := by linarith
  have hv₀_val : (v₀ : ℝ) = lam / N := rfl
  have hv₁_val : (v₁ : ℝ) = lam * ((N : ℝ) + 1) / N := by
    change lam + lam / N = lam * ((N : ℝ) + 1) / N
    field_simp
  have hc₀_pos : 0 < Real.sqrt (2 * Real.pi * (v₀ : ℝ)) := by
    rw [hv₀_val]
    positivity
  have hc₁_eq : Real.sqrt (2 * Real.pi * (v₁ : ℝ)) =
      Real.sqrt (2 * Real.pi * (v₀ : ℝ)) * Real.sqrt ((N : ℝ) + 1) := by
    have hmul : 2 * Real.pi * (v₁ : ℝ) = (2 * Real.pi * (v₀ : ℝ)) * ((N : ℝ) + 1) := by
      rw [hv₀_val, hv₁_val]
      ring
    rw [hmul, Real.sqrt_mul (by positivity)]
  have hc₁_pos : 0 < Real.sqrt (2 * Real.pi * (v₁ : ℝ)) := by
    rw [hc₁_eq]
    positivity
  have hpdf : ProbabilityTheory.gaussianPDFReal 0 v₀ x = ProbabilityTheory.gaussianPDFReal 0 v₁ x ↔
      Real.sqrt ((N : ℝ) + 1) * Real.exp (-x ^ 2 / (2 * (v₀ : ℝ))) =
        Real.exp (-x ^ 2 / (2 * (v₁ : ℝ))) := by
    rw [ProbabilityTheory.gaussianPDFReal, ProbabilityTheory.gaussianPDFReal]
    simp only [sub_zero]
    rw [← mul_right_inj' hc₁_pos.ne']
    have h_lhs : Real.sqrt (2 * Real.pi * (v₁ : ℝ)) *
        ((Real.sqrt (2 * Real.pi * (v₀ : ℝ)))⁻¹ * Real.exp (-x ^ 2 / (2 * (v₀ : ℝ)))) =
        Real.sqrt ((N : ℝ) + 1) * Real.exp (-x ^ 2 / (2 * (v₀ : ℝ))) := by
      rw [hc₁_eq]
      field_simp [hc₀_pos.ne']
    have h_rhs : Real.sqrt (2 * Real.pi * (v₁ : ℝ)) *
        ((Real.sqrt (2 * Real.pi * (v₁ : ℝ)))⁻¹ * Real.exp (-x ^ 2 / (2 * (v₁ : ℝ)))) =
        Real.exp (-x ^ 2 / (2 * (v₁ : ℝ))) := by
      field_simp [hc₁_pos.ne']
    rw [h_lhs, h_rhs]
  have hlog : Real.sqrt ((N : ℝ) + 1) * Real.exp (-x ^ 2 / (2 * (v₀ : ℝ))) =
      Real.exp (-x ^ 2 / (2 * (v₁ : ℝ))) ↔
      Real.log ((N : ℝ) + 1) / 2 + (-x ^ 2 / (2 * (v₀ : ℝ))) =
        -x ^ 2 / (2 * (v₁ : ℝ)) := by
    have hpos_lhs : 0 < Real.sqrt ((N : ℝ) + 1) * Real.exp (-x ^ 2 / (2 * (v₀ : ℝ))) := by
      positivity
    rw [← Real.log_injOn_pos.eq_iff hpos_lhs (Real.exp_pos _),
      Real.log_mul (Real.sqrt_ne_zero'.mpr hNp1_pos) (Real.exp_ne_zero _),
      Real.log_sqrt hNp1_pos.le, Real.log_exp, Real.log_exp]
  have halg : Real.log ((N : ℝ) + 1) / 2 + (-x ^ 2 / (2 * (v₀ : ℝ))) =
      -x ^ 2 / (2 * (v₁ : ℝ)) ↔
      x ^ 2 / lam = ((N : ℝ) + 1) * Real.log ((N : ℝ) + 1) / (N : ℝ) ^ 2 := by
    rw [hv₀_val, hv₁_val]
    have hden : 2 * lam * ((N : ℝ) + 1) ≠ 0 := by positivity
    have hl : (Real.log ((N : ℝ) + 1) / 2 + -x ^ 2 / (2 * (lam / N))) *
        (2 * lam * ((N : ℝ) + 1)) =
        Real.log ((N : ℝ) + 1) * lam * ((N : ℝ) + 1) - x ^ 2 * N * ((N : ℝ) + 1) := by
      field_simp
      ring
    have hr : (-x ^ 2 / (2 * (lam * ((N : ℝ) + 1) / N))) * (2 * lam * ((N : ℝ) + 1)) =
        -(x ^ 2 * N) := by
      field_simp
    constructor <;> intro h
    · have hmul := congrArg (· * (2 * lam * ((N : ℝ) + 1))) h
      rw [hl, hr] at hmul
      rw [div_eq_div_iff hlam.ne' (by positivity)]
      nlinarith
    · rw [div_eq_div_iff hlam.ne' (by positivity)] at h
      apply mul_right_cancel₀ hden
      rw [hl, hr]
      nlinarith
  have hsq : x ^ 2 / lam = ((N : ℝ) + 1) * Real.log ((N : ℝ) + 1) / (N : ℝ) ^ 2 ↔
      |x| / Real.sqrt lam = Real.sqrt (((N : ℝ) + 1) * Real.log ((N : ℝ) + 1)) / N := by
    have hlog_pos : 0 < Real.log ((N : ℝ) + 1) := Real.log_pos hNp1
    have hnum_nonneg : 0 ≤ ((N : ℝ) + 1) * Real.log ((N : ℝ) + 1) := by positivity
    have hL_nonneg : 0 ≤ |x| / Real.sqrt lam := by positivity
    have hR_nonneg : 0 ≤ Real.sqrt (((N : ℝ) + 1) * Real.log ((N : ℝ) + 1)) / N := by positivity
    have hL_sq : (|x| / Real.sqrt lam) ^ 2 = x ^ 2 / lam := by
      rw [div_pow, sq_abs, Real.sq_sqrt hlam.le]
    have hR_sq : (Real.sqrt (((N : ℝ) + 1) * Real.log ((N : ℝ) + 1)) / N) ^ 2 =
        ((N : ℝ) + 1) * Real.log ((N : ℝ) + 1) / (N : ℝ) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hnum_nonneg]
    constructor
    · intro heq
      have hsq_eq : (|x| / Real.sqrt lam) ^ 2 =
          (Real.sqrt (((N : ℝ) + 1) * Real.log ((N : ℝ) + 1)) / N) ^ 2 := by
        rw [hL_sq, hR_sq, heq]
      have habs_eq := congrArg Real.sqrt hsq_eq
      rwa [Real.sqrt_sq hL_nonneg, Real.sqrt_sq hR_nonneg] at habs_eq
    · intro heq
      rw [← hL_sq, ← hR_sq, heq]
  exact hpdf.trans (hlog.trans (halg.trans hsq))

/-- Unfixed-direction regime of **Proposition 9 (repaired)** (`arXiv:2204.01213v1`,
Section 5.1.1): `m₀` assigns strictly higher likelihood than `m₁` if and only if
`|x| / √λ < √((N + 1) log(N + 1)) / N`. -/
theorem prop_clt_bayesian_model_selection_gt {N : ℕ} (hN : 1 ≤ N) {lam : ℝ} (hlam : 0 < lam)
    (x : ℝ) :
    let v₀ : ℝ≥0 := ⟨lam / N, by positivity⟩
    let v₁ : ℝ≥0 := ⟨lam + lam / N, by positivity⟩
    ProbabilityTheory.gaussianPDFReal 0 v₁ x < ProbabilityTheory.gaussianPDFReal 0 v₀ x ↔
      |x| / Real.sqrt lam < Real.sqrt ((N + 1 : ℝ) * Real.log (N + 1)) / N := by
  intro v₀ v₁
  have h1 : ProbabilityTheory.gaussianPDFReal 0 v₀ x < ProbabilityTheory.gaussianPDFReal 0 v₁ x ↔
      Real.sqrt ((N + 1 : ℝ) * Real.log (N + 1)) / N < |x| / Real.sqrt lam :=
    prop_clt_bayesian_model_selection hN hlam x
  have h2 : ProbabilityTheory.gaussianPDFReal 0 v₀ x = ProbabilityTheory.gaussianPDFReal 0 v₁ x ↔
      |x| / Real.sqrt lam = Real.sqrt ((N + 1 : ℝ) * Real.log (N + 1)) / N :=
    prop_clt_bayesian_model_selection_eq hN hlam x
  constructor
  · intro hgt
    have hnot1 : ¬ Real.sqrt ((N + 1 : ℝ) * Real.log (N + 1)) / N < |x| / Real.sqrt lam := by
      rw [← h1]; exact not_lt.mpr hgt.le
    have hnot2 : |x| / Real.sqrt lam ≠ Real.sqrt ((N + 1 : ℝ) * Real.log (N + 1)) / N :=
      fun heq => hgt.ne' (h2.mpr heq)
    exact lt_of_le_of_ne (not_lt.mp hnot1) hnot2
  · intro hlt
    have hnot1 : ¬ ProbabilityTheory.gaussianPDFReal 0 v₀ x <
        ProbabilityTheory.gaussianPDFReal 0 v₁ x := by
      rw [h1]; exact not_lt.mpr hlt.le
    have hnot2 : ProbabilityTheory.gaussianPDFReal 0 v₀ x ≠
        ProbabilityTheory.gaussianPDFReal 0 v₁ x :=
      fun heq => hlt.ne (h2.mp heq)
    exact lt_of_le_of_ne (not_lt.mp hnot1) hnot2.symm

end Proposition9

section Theorem1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Section 5.3** (`arXiv:2204.01213v1`, Eq. 652): Eigenvector perturbation bound function
`g(ε₂, δ) = √(2 (1 - √(1 - ε₂² / δ²)))`. -/
@[expose] noncomputable def eigenvectorPerturbationBound (eps2 delta : ℝ) : ℝ :=
  Real.sqrt (2 * (1 - Real.sqrt (1 - eps2 ^ 2 / delta ^ 2)))

lemma eigenvectorPerturbationBound_def :
    eigenvectorPerturbationBound =
      fun eps2 delta : ℝ => Real.sqrt (2 * (1 - Real.sqrt (1 - eps2 ^ 2 / delta ^ 2))) :=
  rfl

@[simp]
lemma eigenvectorPerturbationBound_apply (eps2 delta : ℝ) :
    eigenvectorPerturbationBound eps2 delta =
      Real.sqrt (2 * (1 - Real.sqrt (1 - eps2 ^ 2 / delta ^ 2))) :=
  rfl

lemma eigenvectorPerturbationBound_nonneg (eps2 delta : ℝ) :
    0 ≤ eigenvectorPerturbationBound eps2 delta :=
  Real.sqrt_nonneg _

lemma eigenvectorPerturbationBound_le_linear {eps2 delta : ℝ} (hdelta : 0 < delta)
    (heps2_nonneg : 0 ≤ eps2) (heps2_lt : eps2 < delta) :
    eigenvectorPerturbationBound eps2 delta ≤ Real.sqrt 2 * eps2 / delta := by
  have ht_nonneg : 0 ≤ eps2 ^ 2 / delta ^ 2 := by positivity
  have ht_lt_one : eps2 ^ 2 / delta ^ 2 < 1 := by
    rw [div_lt_one (sq_pos_of_pos hdelta)]
    exact pow_lt_pow_left₀ heps2_lt heps2_nonneg two_ne_zero
  have h1mt_nonneg : 0 ≤ 1 - eps2 ^ 2 / delta ^ 2 := by linarith
  have h1mt_le_sqrt : 1 - eps2 ^ 2 / delta ^ 2 ≤ Real.sqrt (1 - eps2 ^ 2 / delta ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith
  have hinner : 2 * (1 - Real.sqrt (1 - eps2 ^ 2 / delta ^ 2)) ≤
      (Real.sqrt 2 * eps2 / delta) ^ 2 := by
    have hsq : (Real.sqrt 2 * eps2 / delta) ^ 2 = 2 * (eps2 ^ 2 / delta ^ 2) := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    rw [hsq]
    linarith
  calc
    eigenvectorPerturbationBound eps2 delta
        = Real.sqrt (2 * (1 - Real.sqrt (1 - eps2 ^ 2 / delta ^ 2))) := rfl
    _ ≤ Real.sqrt ((Real.sqrt 2 * eps2 / delta) ^ 2) := Real.sqrt_le_sqrt hinner
    _ = Real.sqrt 2 * eps2 / delta := Real.sqrt_sq (by positivity)

omit [FiniteDimensional ℝ E] in
private lemma expansion_norm_sq_eq {d : ℕ} (v : OrthonormalBasis (Fin d) ℝ E) (c : Fin d → ℝ) :
    ‖∑ i : Fin d, c i • v i‖ ^ 2 = ∑ i : Fin d, (c i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  have hcoord : ∀ i : Fin d, ⟪∑ j : Fin d, c j • v j, v i⟫ = c i := by
    intro i
    rw [sum_inner]
    refine (Finset.sum_eq_single i ?_ ?_).trans ?_
    · intro j _ hji
      rw [real_inner_smul_left, v.orthonormal.2 hji, mul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
    · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, v.orthonormal.1 i, one_pow, mul_one]
  calc
    ⟪∑ i : Fin d, c i • v i, ∑ i : Fin d, c i • v i⟫
        = ∑ i : Fin d, ⟪∑ j : Fin d, c j • v j, v i⟫ * ⟪v i, ∑ j : Fin d, c j • v j⟫ :=
          (v.sum_inner_mul_inner _ _).symm
    _ = ∑ i : Fin d, (c i) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have h1 : ⟪v i, ∑ j : Fin d, c j • v j⟫ = c i :=
            (real_inner_comm _ _).symm.trans (hcoord i)
          rw [hcoord i, h1, sq]

omit [FiniteDimensional ℝ E] in
private lemma operator_diff_eigenvec_norm_sq {d : ℕ} (v : OrthonormalBasis (Fin d) ℝ E)
    (Sigma Sigma_hat : E →ₗ[ℝ] E) (lam : Fin d → ℝ)
    (hv : ∀ i, Sigma (v i) = lam i • v i) {u_hat : E} {l_hat : ℝ}
    (hu_hat : Sigma_hat u_hat = l_hat • u_hat) :
    ‖(Sigma_hat - Sigma) u_hat‖ ^ 2 = ∑ i : Fin d, ⟪u_hat, v i⟫ ^ 2 * (l_hat - lam i) ^ 2 := by
  have hrepr : u_hat = ∑ i : Fin d, ⟪u_hat, v i⟫ • v i := by
    have h0 := (v.sum_repr u_hat).symm
    refine h0.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [v.repr_apply_apply, real_inner_comm]
  have hdiff : (Sigma_hat - Sigma) u_hat =
      ∑ i : Fin d, (⟪u_hat, v i⟫ * (l_hat - lam i)) • v i := by
    calc
      (Sigma_hat - Sigma) u_hat = Sigma_hat u_hat - Sigma u_hat := rfl
      _ = l_hat • u_hat - Sigma (∑ i : Fin d, ⟪u_hat, v i⟫ • v i) := by
          conv_lhs => rw [hu_hat]
          conv_lhs => rhs; rw [hrepr]
      _ = l_hat • (∑ i : Fin d, ⟪u_hat, v i⟫ • v i) -
            ∑ i : Fin d, ⟪u_hat, v i⟫ • (lam i • v i) := by
          rw [map_sum]
          congr 1
          · congr 1
          · refine Finset.sum_congr rfl fun i _ => ?_
            rw [map_smul, hv i]
      _ = ∑ i : Fin d, (⟪u_hat, v i⟫ * (l_hat - lam i)) • v i := by
          rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_smul, smul_smul, ← sub_smul]
          congr 1
          ring
  rw [hdiff, expansion_norm_sq_eq v]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- **Section 5.3** (`arXiv:2204.01213v1`, lines 618–625): Under the pairwise eigenvalue gap
`2δ ≤ |λ_i - λ_j|` and operator-norm error `‖Σ̂ - Σ‖ < δ`, every unit eigenvector `v̂_m` of
`Σ̂` has a unique population eigenvalue `λ_k` within distance `δ` of `λ̂_m`. -/
theorem existsUnique_matched_eigenvalue {d : ℕ} (v : OrthonormalBasis (Fin d) ℝ E)
    (Sigma Sigma_hat : E →ₗ[ℝ] E) (lam : Fin d → ℝ) (hv : ∀ i, Sigma (v i) = lam i • v i)
    {u_hat : E} (hu_norm : ‖u_hat‖ = 1) {l_hat : ℝ} (hu_hat : Sigma_hat u_hat = l_hat • u_hat)
    {delta : ℝ} (hdelta : 0 < delta)
    (hgap : ∀ i j : Fin d, i ≠ j → 2 * delta ≤ |lam i - lam j|)
    (hcov : ‖(Sigma_hat - Sigma).toContinuousLinearMap‖ < delta) :
    ∃! k : Fin d, |l_hat - lam k| < delta := by
  have hex : ∃ k : Fin d, |l_hat - lam k| < delta := by
    by_contra hno
    push Not at hno
    have hnorm_lt : ‖(Sigma_hat - Sigma) u_hat‖ < delta := by
      calc
        ‖(Sigma_hat - Sigma) u_hat‖ = ‖(Sigma_hat - Sigma).toContinuousLinearMap u_hat‖ := rfl
        _ ≤ ‖(Sigma_hat - Sigma).toContinuousLinearMap‖ * ‖u_hat‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖(Sigma_hat - Sigma).toContinuousLinearMap‖ := by rw [hu_norm, mul_one]
        _ < delta := hcov
    have hsq_lt : ‖(Sigma_hat - Sigma) u_hat‖ ^ 2 < delta ^ 2 :=
      pow_lt_pow_left₀ hnorm_lt (norm_nonneg _) two_ne_zero
    have hunit : ∑ i : Fin d, ⟪u_hat, v i⟫ ^ 2 = 1 := by
      have hrepr : u_hat = ∑ i : Fin d, ⟪u_hat, v i⟫ • v i := by
        have h0 := (v.sum_repr u_hat).symm
        refine h0.trans (Finset.sum_congr rfl fun i _ => ?_)
        rw [v.repr_apply_apply, real_inner_comm]
      have h1 : ‖u_hat‖ ^ 2 = ∑ i : Fin d, ⟪u_hat, v i⟫ ^ 2 := by
        conv_lhs => rw [hrepr]
        exact expansion_norm_sq_eq v _
      rw [hu_norm, one_pow] at h1
      exact h1.symm
    have hlower : delta ^ 2 ≤ ∑ i : Fin d, ⟪u_hat, v i⟫ ^ 2 * (l_hat - lam i) ^ 2 := by
      calc
        delta ^ 2 = ∑ i : Fin d, ⟪u_hat, v i⟫ ^ 2 * delta ^ 2 := by
          rw [← Finset.sum_mul, hunit, one_mul]
        _ ≤ ∑ i : Fin d, ⟪u_hat, v i⟫ ^ 2 * (l_hat - lam i) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hsq : delta ^ 2 ≤ (l_hat - lam i) ^ 2 := by
            calc
              delta ^ 2 ≤ |l_hat - lam i| ^ 2 := pow_le_pow_left₀ hdelta.le (hno i) 2
              _ = (l_hat - lam i) ^ 2 := sq_abs _
          exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    rw [operator_diff_eigenvec_norm_sq v Sigma Sigma_hat lam hv hu_hat] at hsq_lt
    linarith
  obtain ⟨k, hk⟩ := hex
  refine ⟨k, hk, fun j hj => ?_⟩
  by_contra hjk
  have h1 := hgap j k hjk
  have h2 : |lam j - lam k| ≤ |l_hat - lam j| + |l_hat - lam k| := by
    calc
      |lam j - lam k| = |(l_hat - lam k) - (l_hat - lam j)| := by ring_nf
      _ ≤ |l_hat - lam k| + |l_hat - lam j| := abs_sub _ _
      _ = |l_hat - lam j| + |l_hat - lam k| := add_comm _ _
  linarith

private lemma perturbation_core_le {d : ℕ} (v : OrthonormalBasis (Fin d) ℝ E)
    (Sigma Sigma_hat : E →ₗ[ℝ] E) (lam : Fin d → ℝ) (hv : ∀ i, Sigma (v i) = lam i • v i)
    {u_hat : E} (hu_norm : ‖u_hat‖ = 1) {l_hat : ℝ} (hu_hat : Sigma_hat u_hat = l_hat • u_hat)
    {delta eps2 : ℝ} (hdelta : 0 < delta) (heps2_lt : eps2 < delta)
    (hgap : ∀ i j : Fin d, i ≠ j → 2 * delta ≤ |lam i - lam j|)
    (hcov : ‖(Sigma_hat - Sigma).toContinuousLinearMap‖ ≤ eps2)
    {k : Fin d} (hmatch : |l_hat - lam k| < delta) (halign : 0 ≤ ⟪u_hat, v k⟫) :
    ‖u_hat - v k‖ ≤ eigenvectorPerturbationBound eps2 delta ∧
      (l_hat - lam k) ^ 2 ≤ eps2 ^ 2 / (1 - eps2 ^ 2 / delta ^ 2) := by
  have heps2_nonneg : 0 ≤ eps2 := le_trans (norm_nonneg _) hcov
  have hnorm_le : ‖(Sigma_hat - Sigma) u_hat‖ ≤ eps2 := by
    calc
      ‖(Sigma_hat - Sigma) u_hat‖ = ‖(Sigma_hat - Sigma).toContinuousLinearMap u_hat‖ := rfl
      _ ≤ ‖(Sigma_hat - Sigma).toContinuousLinearMap‖ * ‖u_hat‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖(Sigma_hat - Sigma).toContinuousLinearMap‖ := by rw [hu_norm, mul_one]
      _ ≤ eps2 := hcov
  have hsq_le : ∑ i : Fin d, ⟪u_hat, v i⟫ ^ 2 * (l_hat - lam i) ^ 2 ≤ eps2 ^ 2 := by
    rw [← operator_diff_eigenvec_norm_sq v Sigma Sigma_hat lam hv hu_hat]
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  have hunit : ∑ i : Fin d, ⟪u_hat, v i⟫ ^ 2 = 1 := by
    have hrepr : u_hat = ∑ i : Fin d, ⟪u_hat, v i⟫ • v i := by
      have h0 := (v.sum_repr u_hat).symm
      refine h0.trans (Finset.sum_congr rfl fun i _ => ?_)
      rw [v.repr_apply_apply, real_inner_comm]
    have h1 : ‖u_hat‖ ^ 2 = ∑ i : Fin d, ⟪u_hat, v i⟫ ^ 2 := by
      conv_lhs => rw [hrepr]
      exact expansion_norm_sq_eq v _
    rw [hu_norm, one_pow] at h1
    exact h1.symm
  have hoff_ge : ∀ i ∈ Finset.univ.erase k,
      ⟪u_hat, v i⟫ ^ 2 * delta ^ 2 ≤ ⟪u_hat, v i⟫ ^ 2 * (l_hat - lam i) ^ 2 := by
    intro i hi
    have hik : i ≠ k := (Finset.mem_erase.mp hi).1
    have hgap_ik := hgap i k hik
    have htri : |lam i - lam k| ≤ |l_hat - lam i| + |l_hat - lam k| := by
      calc
        |lam i - lam k| = |(l_hat - lam k) - (l_hat - lam i)| := by ring_nf
        _ ≤ |l_hat - lam k| + |l_hat - lam i| := abs_sub _ _
        _ = |l_hat - lam i| + |l_hat - lam k| := add_comm _ _
    have hdist : delta ≤ |l_hat - lam i| := by linarith
    have hsq : delta ^ 2 ≤ (l_hat - lam i) ^ 2 := by
      calc
        delta ^ 2 ≤ |l_hat - lam i| ^ 2 := pow_le_pow_left₀ hdelta.le hdist 2
        _ = (l_hat - lam i) ^ 2 := sq_abs _
    exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
  have hsplit : ⟪u_hat, v k⟫ ^ 2 * (l_hat - lam k) ^ 2 +
      delta ^ 2 * ∑ i ∈ Finset.univ.erase k, ⟪u_hat, v i⟫ ^ 2 ≤ eps2 ^ 2 := by
    have hsum_eq := (Finset.add_sum_erase Finset.univ
      (fun i => ⟪u_hat, v i⟫ ^ 2 * (l_hat - lam i) ^ 2) (Finset.mem_univ k)).symm
    have hoff_sum : delta ^ 2 * ∑ i ∈ Finset.univ.erase k, ⟪u_hat, v i⟫ ^ 2 ≤
        ∑ i ∈ Finset.univ.erase k, ⟪u_hat, v i⟫ ^ 2 * (l_hat - lam i) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [mul_comm]
      exact hoff_ge i hi
    linarith
  have hoff_bound : ∑ i ∈ Finset.univ.erase k, ⟪u_hat, v i⟫ ^ 2 ≤ eps2 ^ 2 / delta ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hdelta)]
    have hdiag_nonneg : 0 ≤ ⟪u_hat, v k⟫ ^ 2 * (l_hat - lam k) ^ 2 := by positivity
    linarith
  have hak_sq : 1 - eps2 ^ 2 / delta ^ 2 ≤ ⟪u_hat, v k⟫ ^ 2 := by
    have hunit_split : ⟪u_hat, v k⟫ ^ 2 +
        ∑ i ∈ Finset.univ.erase k, ⟪u_hat, v i⟫ ^ 2 = 1 := by
      rw [Finset.add_sum_erase Finset.univ (fun i => ⟪u_hat, v i⟫ ^ 2) (Finset.mem_univ k)]
      exact hunit
    linarith
  have h1m_pos : 0 < 1 - eps2 ^ 2 / delta ^ 2 := by
    rw [sub_pos, div_lt_one (sq_pos_of_pos hdelta)]
    exact pow_lt_pow_left₀ heps2_lt heps2_nonneg two_ne_zero
  have hak_ge : Real.sqrt (1 - eps2 ^ 2 / delta ^ 2) ≤ ⟪u_hat, v k⟫ := by
    calc
      Real.sqrt (1 - eps2 ^ 2 / delta ^ 2) ≤ Real.sqrt (⟪u_hat, v k⟫ ^ 2) :=
        Real.sqrt_le_sqrt hak_sq
      _ = ⟪u_hat, v k⟫ := Real.sqrt_sq halign
  have hdiff_sq : ‖u_hat - v k‖ ^ 2 = 2 * (1 - ⟪u_hat, v k⟫) := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm (v k) u_hat,
      hu_norm, v.orthonormal.1 k]
    ring
  refine ⟨?_, ?_⟩
  · have hsq_bound : ‖u_hat - v k‖ ^ 2 ≤
        2 * (1 - Real.sqrt (1 - eps2 ^ 2 / delta ^ 2)) := by
      rw [hdiff_sq]
      linarith
    calc
      ‖u_hat - v k‖ = Real.sqrt (‖u_hat - v k‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (2 * (1 - Real.sqrt (1 - eps2 ^ 2 / delta ^ 2))) :=
          Real.sqrt_le_sqrt hsq_bound
      _ = eigenvectorPerturbationBound eps2 delta := rfl
  · rw [le_div_iff₀ h1m_pos]
    have hoff_nonneg : 0 ≤ delta ^ 2 * ∑ i ∈ Finset.univ.erase k, ⟪u_hat, v i⟫ ^ 2 := by
      positivity
    have hdiag_le : ⟪u_hat, v k⟫ ^ 2 * (l_hat - lam k) ^ 2 ≤ eps2 ^ 2 := by linarith
    calc
      (l_hat - lam k) ^ 2 * (1 - eps2 ^ 2 / delta ^ 2)
          = (1 - eps2 ^ 2 / delta ^ 2) * (l_hat - lam k) ^ 2 := mul_comm _ _
      _ ≤ ⟪u_hat, v k⟫ ^ 2 * (l_hat - lam k) ^ 2 :=
          mul_le_mul_of_nonneg_right hak_sq (sq_nonneg _)
      _ ≤ eps2 ^ 2 := hdiag_le

/-- Non-strict operator-norm version of the eigenvector perturbation bound (`arXiv:2204.01213v1`,
Section 5.3, Eqs. 652 & 658) evaluated directly at `ε₂ = ‖Σ̂ - Σ‖ < δ`. -/
theorem eigenvector_perturbation_bound_le {d : ℕ} (v : OrthonormalBasis (Fin d) ℝ E)
    (Sigma Sigma_hat : E →ₗ[ℝ] E) (lam : Fin d → ℝ) (hv : ∀ i, Sigma (v i) = lam i • v i)
    {u_hat : E} (hu_norm : ‖u_hat‖ = 1) {l_hat : ℝ} (hu_hat : Sigma_hat u_hat = l_hat • u_hat)
    {delta : ℝ} (hdelta : 0 < delta)
    (hgap : ∀ i j : Fin d, i ≠ j → 2 * delta ≤ |lam i - lam j|)
    (hcov : ‖(Sigma_hat - Sigma).toContinuousLinearMap‖ < delta)
    {k : Fin d} (hmatch : |l_hat - lam k| < delta) (halign : 0 ≤ ⟪u_hat, v k⟫) :
    ‖u_hat - v k‖ ≤
        eigenvectorPerturbationBound ‖(Sigma_hat - Sigma).toContinuousLinearMap‖ delta ∧
      (l_hat - lam k) ^ 2 ≤
        ‖(Sigma_hat - Sigma).toContinuousLinearMap‖ ^ 2 /
          (1 - ‖(Sigma_hat - Sigma).toContinuousLinearMap‖ ^ 2 / delta ^ 2) :=
  perturbation_core_le v Sigma Sigma_hat lam hv hu_norm hu_hat hdelta hcov hgap le_rfl hmatch halign

/-- **Section 5.3 Eigenvector & Eigenvalue Perturbation Bound** (`arXiv:2204.01213v1`,
lines 649–660, Eqs. 652 & 658): Given `‖Σ̂ - Σ‖_{op} < ε₂ < δ`, eigenvalue gap
`2δ ≤ |λ_i - λ_j|`, matched eigenvalue `|λ̂_k - λ_k| < δ`, and sign alignment `0 ≤ ⟪v̂_k, v_k⟫`,
both `‖v̂_k - v_k‖ < g(ε₂, δ)` and `(λ̂_k - λ_k)² < ε₂² / (1 - ε₂² / δ²)` hold strictly. -/
theorem eigenvector_perturbation_bound {d : ℕ} (v : OrthonormalBasis (Fin d) ℝ E)
    (Sigma Sigma_hat : E →ₗ[ℝ] E) (lam : Fin d → ℝ) (hv : ∀ i, Sigma (v i) = lam i • v i)
    {u_hat : E} (hu_norm : ‖u_hat‖ = 1) {l_hat : ℝ} (hu_hat : Sigma_hat u_hat = l_hat • u_hat)
    {delta eps2 : ℝ} (hdelta : 0 < delta) (heps2_lt : eps2 < delta)
    (hgap : ∀ i j : Fin d, i ≠ j → 2 * delta ≤ |lam i - lam j|)
    (hcov : ‖(Sigma_hat - Sigma).toContinuousLinearMap‖ < eps2)
    {k : Fin d} (hmatch : |l_hat - lam k| < delta) (halign : 0 ≤ ⟪u_hat, v k⟫) :
    ‖u_hat - v k‖ < eigenvectorPerturbationBound eps2 delta ∧
      (l_hat - lam k) ^ 2 < eps2 ^ 2 / (1 - eps2 ^ 2 / delta ^ 2) := by
  have heps2_pos : 0 < eps2 := lt_of_le_of_lt (norm_nonneg _) hcov
  have hmid_lt : ‖(Sigma_hat - Sigma).toContinuousLinearMap‖ <
      (‖(Sigma_hat - Sigma).toContinuousLinearMap‖ + eps2) / 2 := by linarith
  set eps' := (‖(Sigma_hat - Sigma).toContinuousLinearMap‖ + eps2) / 2
  have heps'_lt_eps2 : eps' < eps2 := by dsimp only [eps']; linarith
  have heps'_lt_delta : eps' < delta := lt_trans heps'_lt_eps2 heps2_lt
  have heps'_pos : 0 < eps' := lt_of_le_of_lt (norm_nonneg _) hmid_lt
  obtain ⟨hvec_le, heval_le⟩ :=
    perturbation_core_le v Sigma Sigma_hat lam hv hu_norm hu_hat hdelta heps'_lt_delta hgap
      hmid_lt.le hmatch halign
  have hsq_strict : eps' ^ 2 / delta ^ 2 < eps2 ^ 2 / delta ^ 2 :=
    div_lt_div_of_pos_right (pow_lt_pow_left₀ heps'_lt_eps2 heps'_pos.le two_ne_zero)
      (sq_pos_of_pos hdelta)
  have h1m_pos : 0 < 1 - eps2 ^ 2 / delta ^ 2 := by
    rw [sub_pos, div_lt_one (sq_pos_of_pos hdelta)]
    exact pow_lt_pow_left₀ heps2_lt heps2_pos.le two_ne_zero
  have hg_lt : eigenvectorPerturbationBound eps' delta <
      eigenvectorPerturbationBound eps2 delta := by
    apply Real.sqrt_lt_sqrt (by
      have h1m' : 0 ≤ 1 - eps' ^ 2 / delta ^ 2 := by linarith
      have hle1 : Real.sqrt (1 - eps' ^ 2 / delta ^ 2) ≤ 1 := by
        rw [Real.sqrt_le_left zero_le_one, one_pow]
        have : 0 ≤ eps' ^ 2 / delta ^ 2 := by positivity
        linarith
      linarith)
    have hsqrt_lt : Real.sqrt (1 - eps2 ^ 2 / delta ^ 2) <
        Real.sqrt (1 - eps' ^ 2 / delta ^ 2) :=
      Real.sqrt_lt_sqrt h1m_pos.le (by linarith)
    linarith
  have heval_lt : eps' ^ 2 / (1 - eps' ^ 2 / delta ^ 2) <
      eps2 ^ 2 / (1 - eps2 ^ 2 / delta ^ 2) := by
    have hnum_lt : eps' ^ 2 < eps2 ^ 2 :=
      pow_lt_pow_left₀ heps'_lt_eps2 heps'_pos.le two_ne_zero
    have hden_lt : 1 - eps2 ^ 2 / delta ^ 2 < 1 - eps' ^ 2 / delta ^ 2 := by linarith
    exact div_lt_div₀ hnum_lt hden_lt.le (by positivity) h1m_pos
  exact ⟨lt_of_le_of_lt hvec_le hg_lt, lt_of_le_of_lt heval_le heval_lt⟩

/-- **Theorem 1** (`arXiv:2204.01213v1`, Section 5.3, Eq. 676): Under the mean coordinate error
bound `|⟪μ̂, v_k⟫ - ⟪μ, v_k⟫| < ε_{1k}`, covariance operator error bound `‖Σ̂ - Σ‖_{op} < ε₂ < δ`,
eigenvalue separation gap `2δ ≤ |λ_i - λ_j|`, matched eigenvalue `|λ̂_k - λ_k| < δ`, and sign
alignment `0 ≤ ⟪v̂_k, v_k⟫`, the projected sample mean error satisfies
`|⟪μ̂, v̂_k⟫ - ⟪μ, v_k⟫| < ε_{1k} + √2 (d + 1) ‖μ̂‖ √(1 - √(1 - ε₂² / δ²))`. -/
theorem thm_projected_mean_error_bound {d : ℕ} (v : OrthonormalBasis (Fin d) ℝ E)
    (Sigma Sigma_hat : E →ₗ[ℝ] E) (lam : Fin d → ℝ) (hv : ∀ i, Sigma (v i) = lam i • v i)
    {u_hat : E} (hu_norm : ‖u_hat‖ = 1) {l_hat : ℝ} (hu_hat : Sigma_hat u_hat = l_hat • u_hat)
    (μ μ_hat : E) {eps1_k eps2 delta : ℝ} (hdelta : 0 < delta) (heps2_lt : eps2 < delta)
    {k : Fin d} (hmean : |⟪μ_hat, v k⟫ - ⟪μ, v k⟫| < eps1_k)
    (hcov : ‖(Sigma_hat - Sigma).toContinuousLinearMap‖ < eps2)
    (hgap : ∀ i j : Fin d, i ≠ j → 2 * delta ≤ |lam i - lam j|)
    (hmatch : |l_hat - lam k| < delta) (halign : 0 ≤ ⟪u_hat, v k⟫) :
    |⟪μ_hat, u_hat⟫ - ⟪μ, v k⟫| <
      eps1_k + Real.sqrt 2 * ((d : ℝ) + 1) * ‖μ_hat‖ *
        Real.sqrt (1 - Real.sqrt (1 - eps2 ^ 2 / delta ^ 2)) := by
  have hvec_le : ‖u_hat - v k‖ ≤ eigenvectorPerturbationBound eps2 delta :=
    (eigenvector_perturbation_bound v Sigma Sigma_hat lam hv hu_norm hu_hat hdelta heps2_lt hgap
      hcov hmatch halign).1.le
  have htri : |⟪μ_hat, u_hat⟫ - ⟪μ, v k⟫| ≤
      |⟪μ_hat, v k⟫ - ⟪μ, v k⟫| + ‖μ_hat‖ * ‖u_hat - v k‖ := by
    calc
      |⟪μ_hat, u_hat⟫ - ⟪μ, v k⟫|
          = |(⟪μ_hat, v k⟫ - ⟪μ, v k⟫) + ⟪μ_hat, u_hat - v k⟫| := by
            rw [inner_sub_right]
            ring_nf
      _ ≤ |⟪μ_hat, v k⟫ - ⟪μ, v k⟫| + |⟪μ_hat, u_hat - v k⟫| := abs_add_le _ _
      _ ≤ |⟪μ_hat, v k⟫ - ⟪μ, v k⟫| + ‖μ_hat‖ * ‖u_hat - v k‖ :=
            add_le_add_right (abs_real_inner_le_norm μ_hat (u_hat - v k)) _
  have hd_ge : (1 : ℝ) ≤ (d : ℝ) + 1 := by
    have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    linarith
  have hg_nonneg : 0 ≤ eigenvectorPerturbationBound eps2 delta :=
    eigenvectorPerturbationBound_nonneg eps2 delta
  have hfactor_eq : Real.sqrt 2 * ((d : ℝ) + 1) * ‖μ_hat‖ *
      Real.sqrt (1 - Real.sqrt (1 - eps2 ^ 2 / delta ^ 2)) =
      ((d : ℝ) + 1) * (‖μ_hat‖ * eigenvectorPerturbationBound eps2 delta) := by
    rw [eigenvectorPerturbationBound_apply,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hterm_le : ‖μ_hat‖ * ‖u_hat - v k‖ ≤
      ((d : ℝ) + 1) * (‖μ_hat‖ * eigenvectorPerturbationBound eps2 delta) := by
    calc
      ‖μ_hat‖ * ‖u_hat - v k‖
          ≤ ‖μ_hat‖ * eigenvectorPerturbationBound eps2 delta :=
            mul_le_mul_of_nonneg_left hvec_le (norm_nonneg _)
      _ ≤ ((d : ℝ) + 1) * (‖μ_hat‖ * eigenvectorPerturbationBound eps2 delta) :=
            le_mul_of_one_le_left (by positivity) hd_ge
  rw [hfactor_eq]
  linarith

end Theorem1

section Corollary2

variable {Ω : Type*} [MeasurableSpace Ω]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Corollary 2 (part 1)** (`arXiv:2204.01213v1`, Section 5.3, lines 682–687): Under an
eigenvalue separation gap `2δ ≤ |λ_i - λ_j|`, if `(μ̂_n, Σ̂_n)` is strongly consistent for
`(μ, Σ)`, then for any matched sign-aligned unit eigenvectors `v̂_{n,k}`, the projected sample
mean `⟪μ̂_n, v̂_{n,k}⟫` converges almost surely to `⟪μ, v_k⟫`. -/
theorem coro_sample_mean_strong_consistency {P : Measure Ω} {d : ℕ}
    (v : OrthonormalBasis (Fin d) ℝ E) (Sigma : E →ₗ[ℝ] E) (lam : Fin d → ℝ)
    (hv : ∀ i, Sigma (v i) = lam i • v i) {delta : ℝ} (hdelta : 0 < delta)
    (hgap : ∀ i j : Fin d, i ≠ j → 2 * delta ≤ |lam i - lam j|)
    (μ : E) (μ_hat : ℕ → Ω → E) (Sigma_hat : ℕ → Ω → (E →ₗ[ℝ] E))
    (v_hat : ℕ → Ω → Fin d → E) (lam_hat : ℕ → Ω → Fin d → ℝ)
    (hnorm_hat : ∀ n ω i, ‖v_hat n ω i‖ = 1)
    (hv_hat : ∀ n ω i, Sigma_hat n ω (v_hat n ω i) = lam_hat n ω i • v_hat n ω i)
    (k : Fin d)
    (hmatch : ∀ n ω, ‖(Sigma_hat n ω - Sigma).toContinuousLinearMap‖ < delta →
      |lam_hat n ω k - lam k| < delta)
    (halign : ∀ n ω, 0 ≤ ⟪v_hat n ω k, v k⟫)
    (hμ_as : ∀ᵐ ω ∂P, Tendsto (fun n => μ_hat n ω) atTop (𝓝 μ))
    (hSigma_as : ∀ᵐ ω ∂P,
      Tendsto (fun n => ‖(Sigma_hat n ω - Sigma).toContinuousLinearMap‖) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, Tendsto (fun n => ⟪μ_hat n ω, v_hat n ω k⟫) atTop (𝓝 ⟪μ, v k⟫) := by
  filter_upwards [hμ_as, hSigma_as] with ω hμ_ω hSigma_ω
  have hcov_small : ∀ᶠ n in atTop, ‖(Sigma_hat n ω - Sigma).toContinuousLinearMap‖ < delta :=
    hSigma_ω.eventually (gt_mem_nhds hdelta)
  have hvec_tendsto : Tendsto (fun n => v_hat n ω k) atTop (𝓝 (v k)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' ?_
      ((hSigma_ω.const_mul (Real.sqrt 2 / delta)).trans_eq (congrArg nhds (mul_zero _)))
    filter_upwards [hcov_small] with n hn
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have hpert := (eigenvector_perturbation_bound_le v Sigma (Sigma_hat n ω) lam hv
      (hnorm_hat n ω k) (hv_hat n ω k) hdelta hgap hn (hmatch n ω hn) (halign n ω)).1
    have hlin := eigenvectorPerturbationBound_le_linear hdelta (norm_nonneg _) hn
    calc
      ‖v_hat n ω k - v k‖
          ≤ eigenvectorPerturbationBound
              ‖(Sigma_hat n ω - Sigma).toContinuousLinearMap‖ delta := hpert
      _ ≤ Real.sqrt 2 * ‖(Sigma_hat n ω - Sigma).toContinuousLinearMap‖ / delta := hlin
      _ = Real.sqrt 2 / delta * ‖(Sigma_hat n ω - Sigma).toContinuousLinearMap‖ := by ring
  exact hμ_ω.inner hvec_tendsto

/-- **Corollary 2 (part 2)** (`arXiv:2204.01213v1`, Section 5.3, lines 682–687): Under an
eigenvalue separation gap `2δ ≤ |λ_i - λ_j|`, if `√n ‖μ̂_n - μ‖` and `√n ‖Σ̂_n - Σ‖_{op}` are
bounded in probability (`O_P(1)`), then `√n |⟪μ̂_n, v̂_{n,k}⟫ - ⟪μ, v_k⟫|` is bounded in
probability. -/
theorem coro_sample_mean_sqrt_n_consistency {P : Measure Ω} {d : ℕ}
    (v : OrthonormalBasis (Fin d) ℝ E) (Sigma : E →ₗ[ℝ] E) (lam : Fin d → ℝ)
    (hv : ∀ i, Sigma (v i) = lam i • v i) {delta : ℝ} (hdelta : 0 < delta)
    (hgap : ∀ i j : Fin d, i ≠ j → 2 * delta ≤ |lam i - lam j|)
    (μ : E) (μ_hat : ℕ → Ω → E) (Sigma_hat : ℕ → Ω → (E →ₗ[ℝ] E))
    (v_hat : ℕ → Ω → Fin d → E) (lam_hat : ℕ → Ω → Fin d → ℝ)
    (hnorm_hat : ∀ n ω i, ‖v_hat n ω i‖ = 1)
    (hv_hat : ∀ n ω i, Sigma_hat n ω (v_hat n ω i) = lam_hat n ω i • v_hat n ω i)
    (k : Fin d)
    (hmatch : ∀ n ω, ‖(Sigma_hat n ω - Sigma).toContinuousLinearMap‖ < delta →
      |lam_hat n ω k - lam k| < delta)
    (halign : ∀ n ω, 0 ≤ ⟪v_hat n ω k, v k⟫)
    (hμ_op1 : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧
      ∀ᶠ n : ℕ in atTop, P {ω | M < Real.sqrt n * ‖μ_hat n ω - μ‖} ≤ ENNReal.ofReal ε)
    (hSigma_op1 : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧
      ∀ᶠ n : ℕ in atTop, P {ω | M < Real.sqrt n * ‖(Sigma_hat n ω - Sigma).toContinuousLinearMap‖} ≤
        ENNReal.ofReal ε) :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧
      ∀ᶠ n : ℕ in atTop, P {ω | M < Real.sqrt n * |⟪μ_hat n ω, v_hat n ω k⟫ - ⟪μ, v k⟫|} ≤
        ENNReal.ofReal ε := by
  intro ε hε
  obtain ⟨M₁, hM₁_pos, hM₁_ev⟩ := hμ_op1 (ε / 2) (half_pos hε)
  obtain ⟨M₂, hM₂_pos, hM₂_ev⟩ := hSigma_op1 (ε / 2) (half_pos hε)
  set M := M₁ + (‖μ‖ + M₁) * (Real.sqrt 2 / delta) * M₂
  have hM_pos : 0 < M := by
    have : 0 ≤ (‖μ‖ + M₁) * (Real.sqrt 2 / delta) * M₂ := by positivity
    linarith
  refine ⟨M, hM_pos, ?_⟩
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((M₂ / delta) ^ 2 + 1)
  filter_upwards [hM₁_ev, hM₂_ev, eventually_ge_atTop (max 1 N₀)] with n hn₁ hn₂ hn_ge
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (le_trans (le_max_left 1 N₀) hn_ge)
  have hsqrtn_ge1 : 1 ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hn1
  have hsqrtn_pos : 0 < Real.sqrt n := by linarith
  have hM₂_div_lt : M₂ / Real.sqrt n < delta := by
    have hn_gt : (M₂ / delta) ^ 2 < (n : ℝ) := by
      have : (N₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_trans (le_max_right 1 N₀) hn_ge)
      linarith
    have hlt : M₂ / delta < Real.sqrt n := by
      calc
        M₂ / delta = Real.sqrt ((M₂ / delta) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ < Real.sqrt n := Real.sqrt_lt_sqrt (sq_nonneg _) hn_gt
    rw [div_lt_iff₀ hsqrtn_pos]
    rwa [div_lt_iff₀ hdelta, mul_comm] at hlt
  have hsub : {ω | M < Real.sqrt n * |⟪μ_hat n ω, v_hat n ω k⟫ - ⟪μ, v k⟫|} ⊆
      {ω | M₁ < Real.sqrt n * ‖μ_hat n ω - μ‖} ∪
        {ω | M₂ < Real.sqrt n * ‖(Sigma_hat n ω - Sigma).toContinuousLinearMap‖} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot hω
    obtain ⟨h1, h2⟩ := hnot
    have hμ_diff_le : ‖μ_hat n ω - μ‖ ≤ M₁ := by
      have : ‖μ_hat n ω - μ‖ ≤ M₁ / Real.sqrt n := (le_div_iff₀' hsqrtn_pos).mpr h1
      exact this.trans (div_le_self hM₁_pos.le hsqrtn_ge1)
    have hμ_hat_norm : ‖μ_hat n ω‖ ≤ ‖μ‖ + M₁ := by
      calc
        ‖μ_hat n ω‖ = ‖(μ_hat n ω - μ) + μ‖ := by rw [sub_add_cancel]
        _ ≤ ‖μ_hat n ω - μ‖ + ‖μ‖ := norm_add_le _ _
        _ ≤ M₁ + ‖μ‖ := add_le_add_left hμ_diff_le _
        _ = ‖μ‖ + M₁ := add_comm _ _
    have hcov_lt : ‖(Sigma_hat n ω - Sigma).toContinuousLinearMap‖ < delta := by
      have : ‖(Sigma_hat n ω - Sigma).toContinuousLinearMap‖ ≤ M₂ / Real.sqrt n :=
        (le_div_iff₀' hsqrtn_pos).mpr h2
      exact lt_of_le_of_lt this hM₂_div_lt
    have hvec_le : ‖v_hat n ω k - v k‖ ≤
        (Real.sqrt 2 / delta) * ‖(Sigma_hat n ω - Sigma).toContinuousLinearMap‖ := by
      have hpert := (eigenvector_perturbation_bound_le v Sigma (Sigma_hat n ω) lam hv
        (hnorm_hat n ω k) (hv_hat n ω k) hdelta hgap hcov_lt (hmatch n ω hcov_lt) (halign n ω)).1
      have hlin := eigenvectorPerturbationBound_le_linear hdelta (norm_nonneg _) hcov_lt
      calc
        ‖v_hat n ω k - v k‖
            ≤ eigenvectorPerturbationBound
                ‖(Sigma_hat n ω - Sigma).toContinuousLinearMap‖ delta := hpert
        _ ≤ Real.sqrt 2 * ‖(Sigma_hat n ω - Sigma).toContinuousLinearMap‖ / delta := hlin
        _ = (Real.sqrt 2 / delta) * ‖(Sigma_hat n ω - Sigma).toContinuousLinearMap‖ := by ring
    have herr_le : |⟪μ_hat n ω, v_hat n ω k⟫ - ⟪μ, v k⟫| ≤
        ‖μ_hat n ω‖ * ‖v_hat n ω k - v k‖ + ‖μ_hat n ω - μ‖ := by
      calc
        |⟪μ_hat n ω, v_hat n ω k⟫ - ⟪μ, v k⟫|
            = |⟪μ_hat n ω, v_hat n ω k - v k⟫ + ⟪μ_hat n ω - μ, v k⟫| := by
              rw [inner_sub_right, inner_sub_left]
              ring_nf
        _ ≤ |⟪μ_hat n ω, v_hat n ω k - v k⟫| + |⟪μ_hat n ω - μ, v k⟫| := abs_add_le _ _
        _ ≤ ‖μ_hat n ω‖ * ‖v_hat n ω k - v k‖ + ‖μ_hat n ω - μ‖ * ‖v k‖ :=
              add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
        _ = ‖μ_hat n ω‖ * ‖v_hat n ω k - v k‖ + ‖μ_hat n ω - μ‖ := by
              rw [v.orthonormal.1 k, mul_one]
    have hscaled_le : Real.sqrt n * |⟪μ_hat n ω, v_hat n ω k⟫ - ⟪μ, v k⟫| ≤ M := by
      calc
        Real.sqrt n * |⟪μ_hat n ω, v_hat n ω k⟫ - ⟪μ, v k⟫|
            ≤ Real.sqrt n * (‖μ_hat n ω‖ * ‖v_hat n ω k - v k‖ + ‖μ_hat n ω - μ‖) :=
              mul_le_mul_of_nonneg_left herr_le hsqrtn_pos.le
        _ ≤ Real.sqrt n * ((‖μ‖ + M₁) * ((Real.sqrt 2 / delta) *
              ‖(Sigma_hat n ω - Sigma).toContinuousLinearMap‖) + ‖μ_hat n ω - μ‖) := by
              refine mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) hsqrtn_pos.le
              exact mul_le_mul hμ_hat_norm hvec_le (norm_nonneg _) (by positivity)
        _ = (‖μ‖ + M₁) * (Real.sqrt 2 / delta) *
              (Real.sqrt n * ‖(Sigma_hat n ω - Sigma).toContinuousLinearMap‖) +
              Real.sqrt n * ‖μ_hat n ω - μ‖ := by ring
        _ ≤ (‖μ‖ + M₁) * (Real.sqrt 2 / delta) * M₂ + M₁ :=
              add_le_add (mul_le_mul_of_nonneg_left h2 (by positivity)) h1
        _ = M := add_comm _ _
    exact not_lt.mpr hscaled_le hω
  calc
    P {ω | M < Real.sqrt n * |⟪μ_hat n ω, v_hat n ω k⟫ - ⟪μ, v k⟫|}
        ≤ P ({ω | M₁ < Real.sqrt n * ‖μ_hat n ω - μ‖} ∪
            {ω | M₂ < Real.sqrt n * ‖(Sigma_hat n ω - Sigma).toContinuousLinearMap‖}) :=
          measure_mono hsub
    _ ≤ P {ω | M₁ < Real.sqrt n * ‖μ_hat n ω - μ‖} +
          P {ω | M₂ < Real.sqrt n * ‖(Sigma_hat n ω - Sigma).toContinuousLinearMap‖} :=
          measure_union_le _ _
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hn₁ hn₂
    _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

/-- Chebyshev / Markov `O_P(1)` bound from an `O(1/n)` mean-squared error rate (as holds for
the i.i.d. sample mean under finite second moment and the i.i.d. sample covariance under finite
fourth moment). -/
theorem op1_of_sq_integral_le {F : Type*} [NormedAddCommGroup F] {P : Measure Ω}
    (θ_hat : ℕ → Ω → F) (θ : F) (hmeas : ∀ n, Measurable (fun ω => ‖θ_hat n ω - θ‖))
    (hint : ∀ n : ℕ, 1 ≤ n → Integrable (fun ω => ‖θ_hat n ω - θ‖ ^ 2) P)
    {C : ℝ} (hC : 0 ≤ C) (hmse : ∀ n : ℕ, 1 ≤ n → ∫ ω, ‖θ_hat n ω - θ‖ ^ 2 ∂P ≤ C / (n : ℝ)) :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧
      ∀ᶠ n : ℕ in atTop, P {ω | M < Real.sqrt n * ‖θ_hat n ω - θ‖} ≤ ENNReal.ofReal ε := by
  intro ε hε
  set M := Real.sqrt (C / ε) + 1
  have hM_pos : 0 < M := by positivity
  refine ⟨M, hM_pos, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_sq : C / ε ≤ M ^ 2 := by
    have h1 : Real.sqrt (C / ε) ≤ M := by dsimp only [M]; linarith
    calc
      C / ε = Real.sqrt (C / ε) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ M ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  have hsub : {ω | M < Real.sqrt n * ‖θ_hat n ω - θ‖} ⊆
      {ω | ENNReal.ofReal (M ^ 2 / n) ≤ ENNReal.ofReal (‖θ_hat n ω - θ‖ ^ 2)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    apply ENNReal.ofReal_le_ofReal
    rw [div_le_iff₀' hn_pos]
    have hsq : M ^ 2 ≤ (Real.sqrt n * ‖θ_hat n ω - θ‖) ^ 2 :=
      pow_le_pow_left₀ hM_pos.le hω.le 2
    have hsq_eq : (Real.sqrt n * ‖θ_hat n ω - θ‖) ^ 2 = (n : ℝ) * ‖θ_hat n ω - θ‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hn_pos.le]
    linarith
  have hc_pos : 0 < ENNReal.ofReal (M ^ 2 / n) := ENNReal.ofReal_pos.mpr (by positivity)
  have hc_ne_top : ENNReal.ofReal (M ^ 2 / n) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmeas_enn : Measurable (fun ω => ENNReal.ofReal (‖θ_hat n ω - θ‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp ((hmeas n).pow_const 2)
  have hnonneg : 0 ≤ᵐ[P] fun ω => ‖θ_hat n ω - θ‖ ^ 2 :=
    Filter.Eventually.of_forall fun _ => sq_nonneg _
  have hmarkov_mul : ENNReal.ofReal (M ^ 2 / n) *
      P {ω | ENNReal.ofReal (M ^ 2 / n) ≤ ENNReal.ofReal (‖θ_hat n ω - θ‖ ^ 2)} ≤
      ENNReal.ofReal (C / n) := by
    calc
      ENNReal.ofReal (M ^ 2 / n) *
          P {ω | ENNReal.ofReal (M ^ 2 / n) ≤ ENNReal.ofReal (‖θ_hat n ω - θ‖ ^ 2)}
          ≤ ∫⁻ ω, ENNReal.ofReal (‖θ_hat n ω - θ‖ ^ 2) ∂P :=
            mul_meas_ge_le_lintegral hmeas_enn _
      _ = ENNReal.ofReal (∫ ω, ‖θ_hat n ω - θ‖ ^ 2 ∂P) :=
            (ofReal_integral_eq_lintegral_ofReal (hint n hn) hnonneg).symm
      _ ≤ ENNReal.ofReal (C / n) := ENNReal.ofReal_le_ofReal (hmse n hn)
  have hmarkov : P {ω | ENNReal.ofReal (M ^ 2 / n) ≤ ENNReal.ofReal (‖θ_hat n ω - θ‖ ^ 2)} ≤
      ENNReal.ofReal (C / M ^ 2) := by
    rw [ENNReal.mul_le_iff_le_inv hc_pos.ne' hc_ne_top, inv_eq_one_div,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_div_of_pos (by positivity)] at hmarkov_mul
    have hdiv_eq : 1 / (M ^ 2 / (n : ℝ)) * (C / (n : ℝ)) = C / M ^ 2 := by
      field_simp [hn_pos.ne']
    have hmul_ofReal : ENNReal.ofReal (1 / (M ^ 2 / (n : ℝ))) * ENNReal.ofReal (C / (n : ℝ)) =
        ENNReal.ofReal (C / M ^ 2) := by
      rw [← ENNReal.ofReal_mul (by positivity), hdiv_eq]
    rwa [hmul_ofReal] at hmarkov_mul
  calc
    P {ω | M < Real.sqrt n * ‖θ_hat n ω - θ‖}
        ≤ P {ω | ENNReal.ofReal (M ^ 2 / n) ≤ ENNReal.ofReal (‖θ_hat n ω - θ‖ ^ 2)} :=
          measure_mono hsub
    _ ≤ ENNReal.ofReal (C / M ^ 2) := hmarkov
    _ ≤ ENNReal.ofReal ε := by
          apply ENNReal.ofReal_le_ofReal
          rw [div_le_iff₀ (sq_pos_of_pos hM_pos)]
          have : C ≤ ε * M ^ 2 := (div_le_iff₀' hε).mp hM_sq
          linarith

/-- Specialization of **Corollary 2** (`arXiv:2204.01213v1`, Section 5.3) to estimators
satisfying `O(1/n)` mean-squared error bounds (such as i.i.d. sample mean with finite 2nd moment
and i.i.d. sample covariance with finite 4th moment). -/
theorem coro_sample_mean_sqrt_n_consistency_of_mse
    {P : Measure Ω} {d : ℕ}
    (v : OrthonormalBasis (Fin d) ℝ E) (Sigma : E →ₗ[ℝ] E) (lam : Fin d → ℝ)
    (hv : ∀ i, Sigma (v i) = lam i • v i) {delta : ℝ} (hdelta : 0 < delta)
    (hgap : ∀ i j : Fin d, i ≠ j → 2 * delta ≤ |lam i - lam j|)
    (μ : E) (μ_hat : ℕ → Ω → E) (Sigma_hat : ℕ → Ω → (E →ₗ[ℝ] E))
    (v_hat : ℕ → Ω → Fin d → E) (lam_hat : ℕ → Ω → Fin d → ℝ)
    (hnorm_hat : ∀ n ω i, ‖v_hat n ω i‖ = 1)
    (hv_hat : ∀ n ω i, Sigma_hat n ω (v_hat n ω i) = lam_hat n ω i • v_hat n ω i)
    (k : Fin d)
    (hmatch : ∀ n ω, ‖(Sigma_hat n ω - Sigma).toContinuousLinearMap‖ < delta →
      |lam_hat n ω k - lam k| < delta)
    (halign : ∀ n ω, 0 ≤ ⟪v_hat n ω k, v k⟫)
    (hμ_meas : ∀ n, Measurable (fun ω => ‖μ_hat n ω - μ‖))
    (hSigma_meas : ∀ n, Measurable (fun ω => ‖(Sigma_hat n ω - Sigma).toContinuousLinearMap‖))
    (hμ_int : ∀ n : ℕ, 1 ≤ n → Integrable (fun ω => ‖μ_hat n ω - μ‖ ^ 2) P)
    (hSigma_int : ∀ n : ℕ, 1 ≤ n →
      Integrable (fun ω => ‖(Sigma_hat n ω - Sigma).toContinuousLinearMap‖ ^ 2) P)
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hμ_mse : ∀ n : ℕ, 1 ≤ n → ∫ ω, ‖μ_hat n ω - μ‖ ^ 2 ∂P ≤ C₁ / (n : ℝ))
    (hSigma_mse : ∀ n : ℕ, 1 ≤ n →
      ∫ ω, ‖(Sigma_hat n ω - Sigma).toContinuousLinearMap‖ ^ 2 ∂P ≤ C₂ / (n : ℝ)) :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧
      ∀ᶠ n : ℕ in atTop, P {ω | M < Real.sqrt n * |⟪μ_hat n ω, v_hat n ω k⟫ - ⟪μ, v k⟫|} ≤
        ENNReal.ofReal ε :=
  coro_sample_mean_sqrt_n_consistency v Sigma lam hv hdelta hgap μ μ_hat Sigma_hat v_hat lam_hat
    hnorm_hat hv_hat k hmatch halign
    (op1_of_sq_integral_le μ_hat μ hμ_meas hμ_int hC₁ hμ_mse)
    (op1_of_sq_integral_le (fun n ω => (Sigma_hat n ω).toContinuousLinearMap)
      Sigma.toContinuousLinearMap hSigma_meas hSigma_int hC₂ hSigma_mse)

/-- Strong law of large numbers for the sample mean `n⁻¹ ∑_{i < n} X_i` on `E`. -/
theorem strong_law_sample_mean [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω}
    (X : ℕ → Ω → E) (hint : Integrable (X 0) P)
    (hindep : Pairwise (Function.onFun (IndepFun · · P) X))
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i ω)
      atTop (𝓝 (∫ ω, X 0 ω ∂P)) :=
  ProbabilityTheory.strong_law_ae X hint hindep hident

end Corollary2

section Corollary3

variable {Ω : Type*} [MeasurableSpace Ω]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Section 5.3** (`arXiv:2204.01213v1`, Corollary 3, lines 692–695): Population unfixed-direction
indicator `T_i(P) = 1` if `μ_i = 0` and `0` otherwise. -/
@[expose] noncomputable def popIndicator (mu_k : ℝ) : ℝ :=
  if mu_k = 0 then 1 else 0

lemma popIndicator_def :
    popIndicator = fun mu_k : ℝ => if mu_k = 0 then (1 : ℝ) else 0 :=
  rfl

@[simp]
lemma popIndicator_zero : popIndicator 0 = 1 :=
  ite_eq_left_iff.mpr fun h => absurd rfl h

@[simp]
lemma popIndicator_of_ne_zero {mu_k : ℝ} (h : mu_k ≠ 0) : popIndicator mu_k = 0 :=
  ite_eq_right_iff.mpr fun h0 => absurd h0 h

/-- **Section 5.3** (`arXiv:2204.01213v1`, Corollary 3 repaired, line 695): Thresholded sample
indicator `T̂_i(𝒟) = 𝕀(|μ̂_i| < a_n)`. -/
@[expose] noncomputable def estIndicator (mu_hat_k a : ℝ) : ℝ :=
  if |mu_hat_k| < a then 1 else 0

lemma estIndicator_def :
    estIndicator = fun mu_hat_k a : ℝ => if |mu_hat_k| < a then (1 : ℝ) else 0 :=
  rfl

@[simp]
lemma estIndicator_of_lt {mu_hat_k a : ℝ} (h : |mu_hat_k| < a) : estIndicator mu_hat_k a = 1 :=
  ite_eq_left_iff.mpr fun hnot => absurd h hnot

@[simp]
lemma estIndicator_of_ge {mu_hat_k a : ℝ} (h : a ≤ |mu_hat_k|) : estIndicator mu_hat_k a = 0 :=
  ite_eq_right_iff.mpr fun hlt => absurd hlt (not_lt.mpr h)

/-- **Corollary 3 (repaired)** (`arXiv:2204.01213v1`, Section 5.3, lines 691–696): For any
threshold sequence `a_n > 0` satisfying `a_n → 0` and `(√n * a_n)⁻¹ → 0`, the threshold estimator
`𝕀(|⟪μ̂_n, v̂_{n,k}⟫| < a_n)` converges in probability to `popIndicator ⟪μ, v_k⟫`. -/
theorem coro_threshold_estimator_consistency [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsFiniteMeasure P] {d : ℕ}
    (v : OrthonormalBasis (Fin d) ℝ E) (Sigma : E →ₗ[ℝ] E) (lam : Fin d → ℝ)
    (hv : ∀ i, Sigma (v i) = lam i • v i) {delta : ℝ} (hdelta : 0 < delta)
    (hgap : ∀ i j : Fin d, i ≠ j → 2 * delta ≤ |lam i - lam j|)
    (μ : E) (μ_hat : ℕ → Ω → E) (Sigma_hat : ℕ → Ω → (E →ₗ[ℝ] E))
    (v_hat : ℕ → Ω → Fin d → E) (lam_hat : ℕ → Ω → Fin d → ℝ)
    (hnorm_hat : ∀ n ω i, ‖v_hat n ω i‖ = 1)
    (hv_hat : ∀ n ω i, Sigma_hat n ω (v_hat n ω i) = lam_hat n ω i • v_hat n ω i)
    (k : Fin d)
    (hmatch : ∀ n ω, ‖(Sigma_hat n ω - Sigma).toContinuousLinearMap‖ < delta →
      |lam_hat n ω k - lam k| < delta)
    (halign : ∀ n ω, 0 ≤ ⟪v_hat n ω k, v k⟫)
    (hμ_as : ∀ᵐ ω ∂P, Tendsto (fun n => μ_hat n ω) atTop (𝓝 μ))
    (hSigma_as : ∀ᵐ ω ∂P,
      Tendsto (fun n => ‖(Sigma_hat n ω - Sigma).toContinuousLinearMap‖) atTop (𝓝 0))
    (hμ_op1 : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧
      ∀ᶠ n : ℕ in atTop, P {ω | M < Real.sqrt n * ‖μ_hat n ω - μ‖} ≤ ENNReal.ofReal ε)
    (hSigma_op1 : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧
      ∀ᶠ n : ℕ in atTop, P {ω | M < Real.sqrt n * ‖(Sigma_hat n ω - Sigma).toContinuousLinearMap‖} ≤
        ENNReal.ofReal ε)
    (hμ_meas : ∀ n, Measurable (μ_hat n))
    (hv_meas : ∀ n, Measurable (fun ω => v_hat n ω k))
    (a : ℕ → ℝ) (ha_pos : ∀ᶠ n : ℕ in atTop, 0 < a n)
    (ha_zero : Tendsto a atTop (𝓝 0))
    (ha_rate : Tendsto (fun n : ℕ => (Real.sqrt n * a n)⁻¹) atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ω => estIndicator ⟪μ_hat n ω, v_hat n ω k⟫ (a n)) atTop
      (fun _ => popIndicator ⟪μ, v k⟫) := by
  by_cases hmu : ⟪μ, v k⟫ = 0
  · rw [tendstoInMeasure_iff_dist]
    intro ε hε
    rw [ENNReal.tendsto_atTop_zero]
    intro δ hδ
    have hη_pos : 0 < if δ = ⊤ then (1 : ℝ) else δ.toReal / 2 := by
      split_ifs with htop
      · exact zero_lt_one
      · exact half_pos (ENNReal.toReal_pos hδ.ne' htop)
    set η := if δ = ⊤ then (1 : ℝ) else δ.toReal / 2
    have hη_le : ENNReal.ofReal η ≤ δ := by
      dsimp only [η]
      split_ifs with htop
      · simp [htop]
      · exact (ENNReal.ofReal_le_ofReal (half_le_self ENNReal.toReal_nonneg)).trans
          (ENNReal.ofReal_toReal_le)
    obtain ⟨M, hM_pos, hM_ev⟩ := coro_sample_mean_sqrt_n_consistency v Sigma lam hv hdelta hgap μ
      μ_hat Sigma_hat v_hat lam_hat hnorm_hat hv_hat k hmatch halign hμ_op1 hSigma_op1 η hη_pos
    have hrate_ev : ∀ᶠ n : ℕ in atTop, (Real.sqrt n * a n)⁻¹ < M⁻¹ :=
      ha_rate.eventually (gt_mem_nhds (inv_pos.mpr hM_pos))
    refine Filter.eventually_atTop.mp ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ), ha_pos, hM_ev, hrate_ev] with n hn1 hna hnM hnrate
    have hprod_pos : 0 < Real.sqrt n * a n :=
      mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))) hna
    have hMa : M < Real.sqrt n * a n :=
      (inv_lt_inv₀ hprod_pos hM_pos).mp hnrate
    have hsub : {ω | ε ≤ dist (estIndicator ⟪μ_hat n ω, v_hat n ω k⟫ (a n))
        (popIndicator ⟪μ, v k⟫)} ⊆
        {ω | M < Real.sqrt n * |⟪μ_hat n ω, v_hat n ω k⟫ - ⟪μ, v k⟫|} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, hmu, popIndicator_zero, sub_zero] at hω ⊢
      have hnot_lt : ¬ |⟪μ_hat n ω, v_hat n ω k⟫| < a n := by
        intro hlt
        rw [estIndicator_of_lt hlt, dist_self] at hω
        linarith
      have hge : a n ≤ |⟪μ_hat n ω, v_hat n ω k⟫| := not_lt.mp hnot_lt
      calc
        M < Real.sqrt n * a n := hMa
        _ ≤ Real.sqrt n * |⟪μ_hat n ω, v_hat n ω k⟫| :=
            mul_le_mul_of_nonneg_left hge (Real.sqrt_nonneg _)
    exact (measure_mono hsub).trans (hnM.trans hη_le)
  · have hmeas_ae : ∀ᵐ ω ∂P, Tendsto (fun n => ⟪μ_hat n ω, v_hat n ω k⟫) atTop (𝓝 ⟪μ, v k⟫) :=
      coro_sample_mean_strong_consistency v Sigma lam hv hdelta hgap μ μ_hat Sigma_hat v_hat lam_hat
        hnorm_hat hv_hat k hmatch halign hμ_as hSigma_as
    have hf_meas : ∀ n, AEStronglyMeasurable
        (fun ω => estIndicator ⟪μ_hat n ω, v_hat n ω k⟫ (a n)) P := by
      intro n
      have hinner : Measurable (fun ω => ⟪μ_hat n ω, v_hat n ω k⟫) :=
        continuous_inner.measurable.comp ((hμ_meas n).prodMk (hv_meas n))
      have hind : Measurable (fun y : ℝ => estIndicator y (a n)) :=
        Measurable.ite (measurableSet_lt measurable_norm measurable_const)
          measurable_const measurable_const
      exact (hind.comp hinner).aestronglyMeasurable
    have hae_ind : ∀ᵐ ω ∂P, Tendsto (fun n => estIndicator ⟪μ_hat n ω, v_hat n ω k⟫ (a n))
        atTop (𝓝 (popIndicator ⟪μ, v k⟫)) := by
      filter_upwards [hmeas_ae] with ω hω
      rw [popIndicator_of_ne_zero hmu]
      have hc_pos : 0 < |⟪μ, v k⟫| := abs_pos.mpr hmu
      have hnorm_ev : ∀ᶠ n in atTop, |⟪μ, v k⟫| / 2 < |⟪μ_hat n ω, v_hat n ω k⟫| :=
        hω.norm.eventually (lt_mem_nhds (half_lt_self hc_pos))
      have ha_ev : ∀ᶠ n in atTop, a n < |⟪μ, v k⟫| / 2 :=
        ha_zero.eventually (gt_mem_nhds (half_pos hc_pos))
      refine tendsto_nhds_of_eventually_eq ?_
      filter_upwards [hnorm_ev, ha_ev] with n hn ha
      exact estIndicator_of_ge (le_trans ha.le hn.le)
    exact tendstoInMeasure_of_tendsto_ae hf_meas hae_ind

end Corollary3

section Section5_4AndSection6

/-- **Section 5.4** (`arXiv:2204.01213v1`, Eq. 706): Covariance-adjusted ranking statistic
`T_k(𝒟) = μ̂_k / (√λ_k + ∑_{i ≠ k} ((|μ̂_i| - |μ̂_k|)_+ / |λ_i - λ_k|) corr_{i,k})`. -/
@[expose] noncomputable def covAdjustedRanking {d : ℕ} (mu_hat lam : Fin d → ℝ)
    (corr : Fin d → Fin d → ℝ) (k : Fin d) : ℝ :=
  mu_hat k / (Real.sqrt (lam k) +
    ∑ i ∈ Finset.univ.erase k,
      max 0 (|mu_hat i| - |mu_hat k|) / |lam i - lam k| * corr i k)

lemma covAdjustedRanking_def {d : ℕ} :
    (covAdjustedRanking : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → Fin d → ℝ) → Fin d → ℝ) =
      fun mu_hat lam corr k =>
        mu_hat k / (Real.sqrt (lam k) +
          ∑ i ∈ Finset.univ.erase k,
            max 0 (|mu_hat i| - |mu_hat k|) / |lam i - lam k| * corr i k) :=
  rfl

@[simp]
lemma covAdjustedRanking_apply {d : ℕ} (mu_hat lam : Fin d → ℝ)
    (corr : Fin d → Fin d → ℝ) (k : Fin d) :
    covAdjustedRanking mu_hat lam corr k =
      mu_hat k / (Real.sqrt (lam k) +
        ∑ i ∈ Finset.univ.erase k,
          max 0 (|mu_hat i| - |mu_hat k|) / |lam i - lam k| * corr i k) :=
  rfl

lemma covAdjustedRanking_zero_corr {d : ℕ} (mu_hat lam : Fin d → ℝ) (k : Fin d) :
    covAdjustedRanking mu_hat lam 0 k = mu_hat k / Real.sqrt (lam k) := by
  simp [covAdjustedRanking]

lemma abs_covAdjustedRanking_le_normalizedMeanScore {d : ℕ} (mu_hat lam : Fin d → ℝ)
    (corr : Fin d → Fin d → ℝ) (k : Fin d) (hlam : 0 < lam k)
    (hcorr : ∀ i ∈ Finset.univ.erase k, 0 ≤ corr i k) :
    |covAdjustedRanking mu_hat lam corr k| ≤ normalizedMeanScore (mu_hat k) (lam k) := by
  have hsqrt_pos : 0 < Real.sqrt (lam k) := Real.sqrt_pos.mpr hlam
  have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.univ.erase k,
      max 0 (|mu_hat i| - |mu_hat k|) / |lam i - lam k| * corr i k := by
    refine Finset.sum_nonneg fun i hi => ?_
    have hmax : 0 ≤ max 0 (|mu_hat i| - |mu_hat k|) := le_max_left 0 _
    have habs : 0 ≤ |lam i - lam k| := abs_nonneg _
    exact mul_nonneg (div_nonneg hmax habs) (hcorr i hi)
  have hden_pos : 0 < Real.sqrt (lam k) +
      ∑ i ∈ Finset.univ.erase k,
        max 0 (|mu_hat i| - |mu_hat k|) / |lam i - lam k| * corr i k := by linarith
  rw [covAdjustedRanking_apply, normalizedMeanScore_apply, abs_div, abs_of_pos hden_pos]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hsqrt_pos (by linarith)

/-- **Section 6** (`arXiv:2204.01213v1`, line 715): Fine-tuned linear symmetry parameterization
`A_W = W D Wᵀ` initialized at the covariance eigenbasis `W = V` with fixed sign diagonal `D`. -/
@[expose] def fineTunedSymmetry {n : Type*} [Fintype n] (W D : Matrix n n ℝ) : Matrix n n ℝ :=
  W * D * Wᵀ

lemma fineTunedSymmetry_def {n : Type*} [Fintype n] :
    (fineTunedSymmetry : Matrix n n ℝ → Matrix n n ℝ → Matrix n n ℝ) =
      fun W D => W * D * Wᵀ :=
  rfl

@[simp]
lemma fineTunedSymmetry_apply {n : Type*} [Fintype n] (W D : Matrix n n ℝ) :
    fineTunedSymmetry W D = W * D * Wᵀ :=
  rfl

lemma fineTunedSymmetry_isSymm {n : Type*} [Fintype n] (W D : Matrix n n ℝ) (hD : D.IsSymm) :
    (fineTunedSymmetry W D).IsSymm := by
  rw [Matrix.IsSymm, fineTunedSymmetry_apply, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hD.eq, Matrix.mul_assoc]

lemma fineTunedSymmetry_sq {n : Type*} [Fintype n] [DecidableEq n] (W D : Matrix n n ℝ)
    (hW : Wᵀ * W = 1) (hD : D * D = 1) :
    fineTunedSymmetry W D * fineTunedSymmetry W D = 1 := by
  calc
    (W * D * Wᵀ) * (W * D * Wᵀ)
        = W * (D * ((Wᵀ * W) * D)) * Wᵀ := by simp only [Matrix.mul_assoc]
    _ = W * (D * D) * Wᵀ := by rw [hW, Matrix.one_mul]
    _ = W * Wᵀ := by rw [hD, Matrix.mul_one]
    _ = 1 := mul_eq_one_comm.mp hW

end Section5_4AndSection6

end Papers.arxiv_2204_01213

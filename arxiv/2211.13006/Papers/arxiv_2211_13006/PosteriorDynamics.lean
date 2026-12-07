module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangming Meng, Yoshiyuki Kabashima,
   "Quantized Compressed Sensing with Score-based Generative Models", arXiv:2211.13006 (v4),
   https://arxiv.org/abs/2211.13006. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_13006.PseudoLikelihoodScore

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bayesian Posterior Score Decomposition, Geometric Annealing, and QCS-SGM Dynamics

This module formalizes Section 3 and Algorithm 1 of Meng and Kabashima (2022):
* the Bayesian decomposition of the posterior score into the prior score and the likelihood score
  `∇_x log p(x ∣ y) = ∇_x log p(x) + ∇_x log p(y ∣ x)`,
* its combination with the noise-perturbed pseudo-likelihood score `Aᵀ G(β_t, y, A, x̃)` for
  quantized, 1-bit, and linear measurements,
* the geometric noise-scale annealing schedule `β_t = β_max (β_min / β_max)^((t - 1) / (T - 1))`
  and its strict monotonicity,
* the annealed Langevin transition steps and nested loops of Algorithm 1 (QCS-SGM), and
* a joint non-vacuity verification on a concrete `2 × 3` compressed sensing problem.

## Main declarations

* `Papers.arxiv_2211_13006.bayesPosteriorUnnorm`, `bayes_score_decomposition`, and
  `bayes_score_decomposition_normalized`: exact additive decomposition of
  `∇_x log (p(x) p(y ∣ x))` and `∇_x log (bayesPosteriorDensity lik prior x)`.
* `Papers.arxiv_2211_13006.qcs_posterior_score_approx`,
  `qcs_posterior_score_approx_of_jointProb`, `qcs_posterior_score_approx_1bit`, and
  `qcs_posterior_score_approx_linear`: combined posterior score formulas for quantized, 1-bit, and
  unquantized linear measurements.
* `Papers.arxiv_2211_13006.geometricNoiseSchedule` and `geometricNoiseSchedule_strictAnti`:
  geometric annealing schedule `β_t` and proof that it strictly decreases for `β_min < β_max`.
* `Papers.arxiv_2211_13006.qcsSgmStepSize`, `qcsSgmDrift`, `qcsSgmDrift_signQuantizer_eq`,
  `qcsSgmStep`, `qcsSgmInnerLoop`, and `qcsSgmAnnealedLoop`: discrete-time annealed Langevin MCMC
  dynamics of Algorithm 1.
* `Papers.arxiv_2211_13006.example_qcsSgm_joint_nonvacuity`: simultaneous satisfaction of all
  hypotheses of the main score theorems on a non-degenerate `2 × 3` compressed sensing system.

## Source correspondence

* `iclr2023_conference.tex` (`arXiv:2211.13006v4`):
  Section 2.2 (eqs. (6)–(8)), Section 3 (eq. (10)), Section 3.2 (Algorithm 1,
  `iclr2023_conference.tex:281-300`), and Appendix A (geometric annealing schedule).

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Real Matrix
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2211_13006

section BayesianDecomposition

/-- Unnormalized Bayesian posterior density `p(x) p(y ∣ x)` up to the `x`-independent
marginal evidence `p(y)`. -/
def bayesPosteriorUnnorm {N : Type*} (prior lik : EuclideanSpace ℝ N → ℝ)
    (x : EuclideanSpace ℝ N) : ℝ :=
  prior x * lik x

/-- Unfolding lemma for `bayesPosteriorUnnorm`. -/
theorem bayesPosteriorUnnorm_def {N : Type*} (prior lik : EuclideanSpace ℝ N → ℝ)
    (x : EuclideanSpace ℝ N) :
    bayesPosteriorUnnorm prior lik x = prior x * lik x := by
  rfl

/-- **Bayesian score decomposition**:
Whenever the prior density `p(x)` and likelihood `p(y ∣ x)` are strictly positive and
differentiable at `x`, the gradient of the log posterior decomposes additively as
`∇_x log p(x ∣ y) = ∇_x log p(x) + ∇_x log p(y ∣ x)`. -/
theorem bayes_score_decomposition {N : Type*} [Fintype N]
    {prior lik : EuclideanSpace ℝ N → ℝ} {x : EuclideanSpace ℝ N}
    (hprior_pos : 0 < prior x) (hlik_pos : 0 < lik x)
    (hprior_diff : DifferentiableAt ℝ prior x) (hlik_diff : DifferentiableAt ℝ lik x) :
    gradient (fun u ↦ Real.log (bayesPosteriorUnnorm prior lik u)) x =
      gradient (fun u ↦ Real.log (prior u)) x + gradient (fun u ↦ Real.log (lik u)) x := by
  have hfd_prior := hprior_diff.hasFDerivAt.log hprior_pos.ne'
  have hfd_lik := hlik_diff.hasFDerivAt.log hlik_pos.ne'
  have hcongr : (fun u ↦ Real.log (bayesPosteriorUnnorm prior lik u)) =ᶠ[nhds x]
      ((fun u ↦ Real.log (prior u)) + fun u ↦ Real.log (lik u)) := by
    have hnear : ∀ᶠ u in nhds x, 0 < prior u ∧ 0 < lik u :=
      (hprior_diff.continuousAt.eventually (lt_mem_nhds hprior_pos)).and
        (hlik_diff.continuousAt.eventually (lt_mem_nhds hlik_pos))
    refine hnear.mono fun u ⟨hp, hl⟩ ↦ ?_
    dsimp only [Pi.add_apply]
    rw [bayesPosteriorUnnorm_def, Real.log_mul hp.ne' hl.ne']
  have hfd_sum := (hfd_prior.add hfd_lik).congr_of_eventuallyEq hcongr
  rw [hfd_sum.hasGradientAt.gradient, hfd_prior.hasGradientAt.gradient,
    hfd_lik.hasGradientAt.gradient, map_add]

/-- Normalized Bayesian score decomposition: using `bayesPosteriorDensity lik prior`, whenever the
normalizing evidence integral `∫ u, lik u * prior u ∂volume` is strictly positive, `0 < prior x`,
`0 < lik x`, and both `prior` and `lik` are differentiable at `x`,
`∇_x log (bayesPosteriorDensity lik prior x) = ∇_x log (prior x) + ∇_x log (lik x)`. -/
theorem bayes_score_decomposition_normalized {N : Type*} [Fintype N]
    {prior lik : EuclideanSpace ℝ N → ℝ} {x : EuclideanSpace ℝ N}
    (hnorm : 0 < ∫ u : EuclideanSpace ℝ N, lik u * prior u
      ∂(volume : Measure (EuclideanSpace ℝ N)))
    (hprior_pos : 0 < prior x) (hlik_pos : 0 < lik x)
    (hprior_diff : DifferentiableAt ℝ prior x) (hlik_diff : DifferentiableAt ℝ lik x) :
    gradient (fun u ↦ Real.log (bayesPosteriorDensity lik prior u)) x =
      gradient (fun u ↦ Real.log (prior u)) x + gradient (fun u ↦ Real.log (lik u)) x := by
  let Z : ℝ := ∫ u : EuclideanSpace ℝ N, lik u * prior u
    ∂(volume : Measure (EuclideanSpace ℝ N))
  have hcongr : (fun u ↦ Real.log (bayesPosteriorDensity lik prior u)) =ᶠ[nhds x]
      (fun u ↦ Real.log (bayesPosteriorUnnorm prior lik u) - Real.log Z) := by
    have hnear : ∀ᶠ u in nhds x, 0 < prior u ∧ 0 < lik u :=
      (hprior_diff.continuousAt.eventually (lt_mem_nhds hprior_pos)).and
        (hlik_diff.continuousAt.eventually (lt_mem_nhds hlik_pos))
    refine hnear.mono fun u ⟨hp, hl⟩ ↦ ?_
    have hprod_pos : 0 < bayesPosteriorUnnorm prior lik u := mul_pos hp hl
    have hdiv : bayesPosteriorDensity lik prior u = bayesPosteriorUnnorm prior lik u / Z := by
      rw [bayesPosteriorDensity_def, bayesPosteriorUnnorm_def, mul_comm]
    change Real.log (bayesPosteriorDensity lik prior u) =
      Real.log (bayesPosteriorUnnorm prior lik u) - Real.log Z
    rw [hdiv, Real.log_div hprod_pos.ne' hnorm.ne']
  have hdiff_unnorm : DifferentiableAt ℝ (fun u ↦ Real.log (bayesPosteriorUnnorm prior lik u)) x :=
    ((hprior_diff.mul hlik_diff).log (mul_pos hprior_pos hlik_pos).ne')
  have hgrad_sub :
      HasGradientAt (fun u ↦ Real.log (bayesPosteriorUnnorm prior lik u) - Real.log Z)
        (gradient (fun u ↦ Real.log (bayesPosteriorUnnorm prior lik u)) x) x :=
    (hdiff_unnorm.hasFDerivAt.sub_const (Real.log Z)).hasGradientAt
  rw [(hgrad_sub.congr_of_eventuallyEq hcongr).gradient]
  exact bayes_score_decomposition hprior_pos hlik_pos hprior_diff hlik_diff

/-- Noise-perturbed posterior score approximation (quantized case, factorized):
combining the Bayesian score decomposition with the closed-form pseudo-likelihood score, for a
positive differentiable noise-perturbed prior density `p_β(x̃)`, positive per-coordinate effective
noise variance `0 < σ² + β² ‖a_m‖₂²`, and non-degenerate quantization intervals `l m < u m`,
`∇_{x̃} log (p_β(x̃) p_β(y ∣ x̃)) = ∇_{x̃} log p_β(x̃) + Aᵀ G(β, y, A, x̃)`. -/
theorem qcs_posterior_score_approx {M N : Type*} [Fintype M] [Fintype N] [DecidableEq M]
    {pBeta : EuclideanSpace ℝ N → ℝ} (β : ℝ) {σ : ℝ}
    {l u : M → EReal} (hlu : ∀ m, l m < u m) (A : Matrix M N ℝ)
    (hvar : ∀ m, 0 < effectiveNoiseVar β σ (rowVec A m))
    {xTilde : EuclideanSpace ℝ N} (hp_pos : 0 < pBeta xTilde)
    (hp_diff : DifferentiableAt ℝ pBeta xTilde) :
    gradient (fun x ↦ Real.log (bayesPosteriorUnnorm pBeta
        (quantizedPseudoLikelihood β σ l u A) x)) xTilde =
      gradient (fun x ↦ Real.log (pBeta x)) xTilde +
        Aᵀ.toEuclideanLin (quantizedScoreVec β σ l u A xTilde) := by
  have hlik_pos_all : ∀ x : EuclideanSpace ℝ N, 0 < quantizedPseudoLikelihood β σ l u A x := by
    intro x
    rw [quantizedPseudoLikelihood_def]
    exact Finset.prod_pos fun m _ ↦ quantizedBinProb_pos β (hlu m) (rowVec A m) (hvar m) x
  have hlik_diff : DifferentiableAt ℝ (quantizedPseudoLikelihood β σ l u A) xTilde := by
    have hgrad := hasGradientAt_log_quantizedPseudoLikelihood β hlu A hvar xTilde
    have hexp := (hgrad.hasFDerivAt.exp).differentiableAt
    have heq : (fun x ↦ Real.exp (Real.log (quantizedPseudoLikelihood β σ l u A x))) =
        quantizedPseudoLikelihood β σ l u A :=
      funext fun x ↦ Real.exp_log (hlik_pos_all x)
    rwa [heq] at hexp
  rw [bayes_score_decomposition hp_pos (hlik_pos_all xTilde) hp_diff hlik_diff,
    gradient_log_quantizedPseudoLikelihood β hlu A hvar xTilde]

/-- Noise-perturbed posterior score approximation (quantized case, joint probability):
when `w ~ N(0, I_N)` and `n ~ N(0, σ² I_M)` are independent, `A` is row-orthogonal
(`IsRowOrthogonal A`), and every coordinate has positive effective noise variance
`0 < σ² + β² ‖a_m‖₂²`,
`∇_{x̃} log (p_β(x̃) ℙ(y ∣ x̃)) = ∇_{x̃} log p_β(x̃) + Aᵀ G(β, y, A, x̃)`. -/
theorem qcs_posterior_score_approx_of_jointProb {Ω M N : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [Fintype M] [Fintype N] [DecidableEq M] [DecidableEq N]
    {pBeta : EuclideanSpace ℝ N → ℝ} (β : ℝ) {σ : ℝ}
    {l u : M → EReal} (hlu : ∀ m, l m < u m) {A : Matrix M N ℝ} (hA : IsRowOrthogonal A)
    (hvar : ∀ m, 0 < effectiveNoiseVar β σ (rowVec A m))
    {w : Ω → EuclideanSpace ℝ N} {n : Ω → EuclideanSpace ℝ M}
    (hw : HasLaw w (stdGaussian (EuclideanSpace ℝ N)) P)
    (hn : HasLaw n (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix M M ℝ))) P)
    (hindep : w ⟂ᵢ[P] n) {xTilde : EuclideanSpace ℝ N} (hp_pos : 0 < pBeta xTilde)
    (hp_diff : DifferentiableAt ℝ pBeta xTilde) :
    gradient (fun x ↦ Real.log (bayesPosteriorUnnorm pBeta
        (fun x' ↦ P.real {ω |
          ∀ m, l m ≤ ((A.toEuclideanLin (perturbedSignal x' β w ω) + n ω) m : EReal) ∧
            ((A.toEuclideanLin (perturbedSignal x' β w ω) + n ω) m : EReal) < u m}) x)) xTilde =
      gradient (fun x ↦ Real.log (pBeta x)) xTilde +
        Aᵀ.toEuclideanLin (quantizedScoreVec β σ l u A xTilde) := by
  have hfun : (fun x : EuclideanSpace ℝ N ↦ Real.log (bayesPosteriorUnnorm pBeta
      (fun x' ↦ P.real {ω |
        ∀ m, l m ≤ ((A.toEuclideanLin (perturbedSignal x' β w ω) + n ω) m : EReal) ∧
          ((A.toEuclideanLin (perturbedSignal x' β w ω) + n ω) m : EReal) < u m}) x)) =
      fun x ↦ Real.log (bayesPosteriorUnnorm pBeta
        (quantizedPseudoLikelihood β σ l u A) x) := by
    funext x
    simp only [bayesPosteriorUnnorm_def,
      quantizedJointProb_eq_pseudoLikelihood β hlu hA hvar hw hn hindep x]
  rw [hfun]
  exact qcs_posterior_score_approx β hlu A hvar hp_pos hp_diff

/-- Noise-perturbed posterior score approximation (1-bit sign measurements):
when `w ~ N(0, I_N)` and `n ~ N(0, σ² I_M)` are independent, `A` is row-orthogonal
(`IsRowOrthogonal A`), and every coordinate has positive effective noise variance
`0 < σ² + β² ‖a_m‖₂²`, the gradient of
`log (p_β(x̃) ℙ(signQuantizer.quantizesVec (A (x̃ + β w) + n) y))` equals
`∇_{x̃} log p_β(x̃) + Aᵀ G(β, y, A, x̃)` with 1-bit score vector `oneBitScoreVec`. -/
theorem qcs_posterior_score_approx_1bit {Ω M N : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [Fintype M] [Fintype N] [DecidableEq M] [DecidableEq N]
    {pBeta : EuclideanSpace ℝ N → ℝ} (β : ℝ) {σ : ℝ} (y : M → SignBit)
    {A : Matrix M N ℝ} (hA : IsRowOrthogonal A)
    (hvar : ∀ m, 0 < effectiveNoiseVar β σ (rowVec A m))
    {w : Ω → EuclideanSpace ℝ N} {n : Ω → EuclideanSpace ℝ M}
    (hw : HasLaw w (stdGaussian (EuclideanSpace ℝ N)) P)
    (hn : HasLaw n (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix M M ℝ))) P)
    (hindep : w ⟂ᵢ[P] n) {xTilde : EuclideanSpace ℝ N} (hp_pos : 0 < pBeta xTilde)
    (hp_diff : DifferentiableAt ℝ pBeta xTilde) :
    gradient (fun x ↦ Real.log (bayesPosteriorUnnorm pBeta
        (fun x' ↦ P.real {ω |
          signQuantizer.quantizesVec (A.toEuclideanLin (perturbedSignal x' β w ω) + n ω) y})
        x)) xTilde =
      gradient (fun x ↦ Real.log (pBeta x)) xTilde +
        Aᵀ.toEuclideanLin (oneBitScoreVec β σ y A xTilde) := by
  have hlu : ∀ m : M, signQuantizer.lower (y m) < signQuantizer.upper (y m) := by
    intro m
    cases y m <;> simp
  have hset : ∀ x' : EuclideanSpace ℝ N,
      {ω | signQuantizer.quantizesVec (A.toEuclideanLin (perturbedSignal x' β w ω) + n ω) y} =
        {ω | ∀ m, signQuantizer.lower (y m) ≤
            ((A.toEuclideanLin (perturbedSignal x' β w ω) + n ω) m : EReal) ∧
          ((A.toEuclideanLin (perturbedSignal x' β w ω) + n ω) m : EReal) <
            signQuantizer.upper (y m)} := by
    intro x'
    ext ω
    simp [ScalarQuantizer.quantizesVec_def, ScalarQuantizer.quantizesTo_def]
  simp_rw [hset]
  rw [qcs_posterior_score_approx_of_jointProb β hlu hA hvar hw hn hindep hp_pos hp_diff]
  congr 2
  ext m
  simp only [quantizedScoreVec_apply, oneBitScoreVec_apply]
  exact quantizedScoreCoord_signQuantizer_eq β (y m) (rowVec A m) (hvar m) xTilde

/-- Noise-perturbed posterior score approximation (unquantized linear measurements):
whenever the effective noise covariance `σ² I_M + β² A Aᵀ` is positive definite (`hcov`),
`∇_{x̃} log (p_β(x̃) linearPseudoLikelihood β σ y A x̃) =
∇_{x̃} log p_β(x̃) + Aᵀ (σ² I_M + β² A Aᵀ)⁻¹ (y - A x̃)`. -/
theorem qcs_posterior_score_approx_linear {M N : Type*} [Fintype M] [Fintype N]
    [DecidableEq M] [DecidableEq N] {pBeta : EuclideanSpace ℝ N → ℝ} (β : ℝ) {σ : ℝ}
    (y : EuclideanSpace ℝ M) (A : Matrix M N ℝ)
    (hcov : (effectiveNoiseCov β σ A).PosDef)
    {xTilde : EuclideanSpace ℝ N} (hp_pos : 0 < pBeta xTilde)
    (hp_diff : DifferentiableAt ℝ pBeta xTilde) :
    gradient (fun x ↦ Real.log (bayesPosteriorUnnorm pBeta
        (linearPseudoLikelihood β σ y A) x)) xTilde =
      gradient (fun x ↦ Real.log (pBeta x)) xTilde +
        Aᵀ.toEuclideanLin
          ((effectiveNoiseCov β σ A)⁻¹.toEuclideanLin (y - A.toEuclideanLin xTilde)) := by
  have hlik_pos : ∀ x : EuclideanSpace ℝ N, 0 < linearPseudoLikelihood β σ y A x := by
    intro x
    rw [linearPseudoLikelihood_def]
    exact TauCeti.Probability.multivariateGaussianPDFReal_pos hcov.det_pos _ _
  have hlik_diff : DifferentiableAt ℝ (linearPseudoLikelihood β σ y A) xTilde := by
    have hfun : linearPseudoLikelihood β σ y A =
        fun x ↦ (2 * π) ^ (-(Fintype.card M : ℝ) / 2) *
          (effectiveNoiseCov β σ A).det ^ (-(1 : ℝ) / 2) *
          Real.exp (-⟪y - A.toEuclideanLin x,
            (effectiveNoiseCov β σ A)⁻¹.toEuclideanLin (y - A.toEuclideanLin x)⟫ / 2) := by
      funext x
      rw [linearPseudoLikelihood_def, TauCeti.Probability.multivariateGaussianPDFReal_def]
    rw [hfun]
    have hlin : DifferentiableAt ℝ (fun x : EuclideanSpace ℝ N ↦ y - A.toEuclideanLin x) xTilde :=
      (A.toEuclideanLin.toContinuousLinearMap.differentiableAt (x := xTilde)).const_sub y
    have hquad : DifferentiableAt ℝ (fun x : EuclideanSpace ℝ N ↦
        ⟪y - A.toEuclideanLin x,
          (effectiveNoiseCov β σ A)⁻¹.toEuclideanLin (y - A.toEuclideanLin x)⟫) xTilde :=
      hlin.inner ℝ
        (((effectiveNoiseCov β σ A)⁻¹.toEuclideanLin.toContinuousLinearMap.differentiableAt).comp
          xTilde hlin)
    have hexp : DifferentiableAt ℝ (fun x : EuclideanSpace ℝ N ↦
        Real.exp (-⟪y - A.toEuclideanLin x,
          (effectiveNoiseCov β σ A)⁻¹.toEuclideanLin (y - A.toEuclideanLin x)⟫ / 2)) xTilde := by
      convert (hquad.neg.mul_const (2⁻¹ : ℝ)).exp using 2
      simp [div_eq_mul_inv]
    exact hexp.const_mul _
  rw [bayes_score_decomposition hp_pos (hlik_pos xTilde) hp_diff hlik_diff,
    corollary_noise_likelihood_score_linear β y A hcov xTilde]

end BayesianDecomposition

section GeometricSchedule

/-- Geometric noise annealing schedule
`β_t = β_max (β_min / β_max)^(t / (T - 1))` for 0-indexed `t : Fin T` (corresponding to
`1`-indexed `t' = t + 1 ∈ {1, ..., T}` in `β_max (β_min / β_max)^((t' - 1) / (T - 1))`). -/
noncomputable def geometricNoiseSchedule (βMax βMin : ℝ) (T : ℕ) (t : Fin T) : ℝ :=
  βMax * (βMin / βMax) ^ ((t.1 : ℝ) / ((T - 1 : ℕ) : ℝ))

/-- Unfolding lemma for `geometricNoiseSchedule`. -/
theorem geometricNoiseSchedule_def (βMax βMin : ℝ) (T : ℕ) (t : Fin T) :
    geometricNoiseSchedule βMax βMin T t =
      βMax * (βMin / βMax) ^ ((t.1 : ℝ) / ((T - 1 : ℕ) : ℝ)) := by
  rfl

/-- At `t = 0` (`t' = 1`), `geometricNoiseSchedule` starts at `β_max`. -/
theorem geometricNoiseSchedule_zero (βMax βMin : ℝ) {T : ℕ} (hT : 0 < T) :
    geometricNoiseSchedule βMax βMin T ⟨0, hT⟩ = βMax := by
  simp [geometricNoiseSchedule_def]

/-- At `t = T - 1` (`t' = T`) for `1 < T` and `β_max ≠ 0`, `geometricNoiseSchedule` ends at
`β_min`. -/
theorem geometricNoiseSchedule_last {βMax : ℝ} (hMax : βMax ≠ 0) (βMin : ℝ)
    {T : ℕ} (hT : 1 < T) :
    geometricNoiseSchedule βMax βMin T ⟨T - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = βMin := by
  have hT1 : ((T - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [geometricNoiseSchedule_def, div_self hT1, Real.rpow_one, mul_div_cancel₀ _ hMax]

/-- For positive endpoints `β_max > 0` and `β_min > 0`, every scheduled noise level `β_t` is
strictly positive. -/
theorem geometricNoiseSchedule_pos {βMax βMin : ℝ} (hMax : 0 < βMax) (hMin : 0 < βMin)
    (T : ℕ) (t : Fin T) :
    0 < geometricNoiseSchedule βMax βMin T t := by
  rw [geometricNoiseSchedule_def]
  exact mul_pos hMax (Real.rpow_pos_of_pos (div_pos hMin hMax) _)

/-- Whenever `1 < T` and `0 < β_min < β_max`, the geometric noise schedule `t ↦ β_t` is strictly
decreasing (`β_0 > β_1 > ⋯ > β_{T-1}`). -/
theorem geometricNoiseSchedule_strictAnti {βMax βMin : ℝ} (hMin : 0 < βMin)
    (hLt : βMin < βMax) {T : ℕ} (hT : 1 < T) :
    StrictAnti (geometricNoiseSchedule βMax βMin T) := by
  intro i j hij
  have hMax : 0 < βMax := lt_trans hMin hLt
  have hratio_pos : 0 < βMin / βMax := div_pos hMin hMax
  have hratio_lt : βMin / βMax < 1 := (div_lt_one hMax).mpr hLt
  have hT1_pos : (0 : ℝ) < ((T - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexp : (i.1 : ℝ) / ((T - 1 : ℕ) : ℝ) < (j.1 : ℝ) / ((T - 1 : ℕ) : ℝ) :=
    div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) hT1_pos
  rw [geometricNoiseSchedule_def, geometricNoiseSchedule_def]
  exact mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow_of_exponent_gt hratio_pos hratio_lt hexp) hMax

end GeometricSchedule

section QCSSGMAlgorithm

/-- Annealed Langevin step-size schedule `α = ε β² / β_T²`. -/
noncomputable def qcsSgmStepSize (ε β βT : ℝ) : ℝ :=
  ε * β ^ 2 / βT ^ 2

/-- Unfolding lemma for `qcsSgmStepSize`. -/
theorem qcsSgmStepSize_def (ε β βT : ℝ) :
    qcsSgmStepSize ε β βT = ε * β ^ 2 / βT ^ 2 := by
  rfl

/-- Positivity of the step size `α_t` whenever `ε > 0`, `β ≠ 0`, and `β_T ≠ 0`. -/
theorem qcsSgmStepSize_pos {ε β βT : ℝ} (hε : 0 < ε) (hβ : β ≠ 0) (hβT : βT ≠ 0) :
    0 < qcsSgmStepSize ε β βT := by
  rw [qcsSgmStepSize_def]
  have h1 : 0 < ε * β ^ 2 := mul_pos hε (sq_pos_of_ne_zero hβ)
  have h2 : 0 < βT ^ 2 := sq_pos_of_ne_zero hβT
  exact div_pos h1 h2

/-- At the final noise level `β = β_T ≠ 0`, the step size equals `ε`. -/
theorem qcsSgmStepSize_last (ε : ℝ) {βT : ℝ} (hβT : βT ≠ 0) :
    qcsSgmStepSize ε βT βT = ε := by
  rw [qcsSgmStepSize_def, mul_div_cancel_right₀ _ (pow_ne_zero 2 hβT)]

/-- Combined posterior drift `s_θ(x̃, β) + Aᵀ G(β, y, A, x̃)` for annealed posterior Langevin
updates. -/
noncomputable def qcsSgmDrift {M N : Type*} [Fintype M] [Fintype N] [DecidableEq M]
    (scoreNet : EuclideanSpace ℝ N → ℝ → EuclideanSpace ℝ N)
    (β σ : ℝ) (l u : M → EReal) (A : Matrix M N ℝ)
    (xTilde : EuclideanSpace ℝ N) : EuclideanSpace ℝ N :=
  scoreNet xTilde β + Aᵀ.toEuclideanLin (quantizedScoreVec β σ l u A xTilde)

/-- Unfolding lemma for `qcsSgmDrift`. -/
theorem qcsSgmDrift_def {M N : Type*} [Fintype M] [Fintype N] [DecidableEq M]
    (scoreNet : EuclideanSpace ℝ N → ℝ → EuclideanSpace ℝ N)
    (β σ : ℝ) (l u : M → EReal) (A : Matrix M N ℝ)
    (xTilde : EuclideanSpace ℝ N) :
    qcsSgmDrift scoreNet β σ l u A xTilde =
      scoreNet xTilde β + Aᵀ.toEuclideanLin (quantizedScoreVec β σ l u A xTilde) := by
  rfl

/-- Exact-score consistency: when `scoreNet x β` matches the noise-perturbed prior score
`∇_x log p_{β}(x)` and every coordinate has positive effective noise variance
`0 < σ² + β² ‖a_m‖₂²`, `qcsSgmDrift` equals the exact Bayesian score gradient
`∇_x log (p_{β}(x) p_{β}(y ∣ x))`. -/
theorem qcsSgmDrift_eq_posterior_score {M N : Type*} [Fintype M] [Fintype N] [DecidableEq M]
    {pBeta : EuclideanSpace ℝ N → ℝ}
    {scoreNet : EuclideanSpace ℝ N → ℝ → EuclideanSpace ℝ N}
    (β : ℝ) {σ : ℝ} {l u : M → EReal} (hlu : ∀ m, l m < u m)
    (A : Matrix M N ℝ) (hvar : ∀ m, 0 < effectiveNoiseVar β σ (rowVec A m))
    {xTilde : EuclideanSpace ℝ N}
    (hp_pos : 0 < pBeta xTilde) (hp_diff : DifferentiableAt ℝ pBeta xTilde)
    (hscore : scoreNet xTilde β = gradient (fun x ↦ Real.log (pBeta x)) xTilde) :
    qcsSgmDrift scoreNet β σ l u A xTilde =
      gradient (fun x ↦ Real.log (bayesPosteriorUnnorm pBeta
        (quantizedPseudoLikelihood β σ l u A) x)) xTilde := by
  rw [qcsSgmDrift_def, hscore, ← qcs_posterior_score_approx β hlu A hvar hp_pos hp_diff]

/-- 1-bit specialization of `qcsSgmDrift`: under `signQuantizer` thresholds and positive
effective noise variances `0 < σ² + β² ‖a_m‖₂²`, `qcsSgmDrift` simplifies to
`s_θ(x̃, β) + Aᵀ oneBitScoreVec(β, y, A, x̃)`. -/
theorem qcsSgmDrift_signQuantizer_eq {M N : Type*} [Fintype M] [Fintype N] [DecidableEq M]
    (scoreNet : EuclideanSpace ℝ N → ℝ → EuclideanSpace ℝ N)
    (β : ℝ) {σ : ℝ} (y : M → SignBit) (A : Matrix M N ℝ)
    (hvar : ∀ m, 0 < effectiveNoiseVar β σ (rowVec A m))
    (xTilde : EuclideanSpace ℝ N) :
    qcsSgmDrift scoreNet β σ (fun m ↦ signQuantizer.lower (y m))
        (fun m ↦ signQuantizer.upper (y m)) A xTilde =
      scoreNet xTilde β + Aᵀ.toEuclideanLin (oneBitScoreVec β σ y A xTilde) := by
  rw [qcsSgmDrift_def]
  congr 2
  ext m
  simp only [quantizedScoreVec_apply, oneBitScoreVec_apply]
  exact quantizedScoreCoord_signQuantizer_eq β (y m) (rowVec A m) (hvar m) xTilde

/-- Single annealed Langevin transition update:
`x + α [s_θ(x, β) + Aᵀ G(β, y, A, x)] + √(2 α) z` with step size `α = qcsSgmStepSize ε β β_T`. -/
noncomputable def qcsSgmStep {M N : Type*} [Fintype M] [Fintype N] [DecidableEq M]
    (scoreNet : EuclideanSpace ℝ N → ℝ → EuclideanSpace ℝ N)
    (β βT ε σ : ℝ) (l u : M → EReal) (A : Matrix M N ℝ)
    (x z : EuclideanSpace ℝ N) : EuclideanSpace ℝ N :=
  let α := qcsSgmStepSize ε β βT
  x + α • qcsSgmDrift scoreNet β σ l u A x + Real.sqrt (2 * α) • z

/-- Unfolding lemma for `qcsSgmStep`. -/
theorem qcsSgmStep_def {M N : Type*} [Fintype M] [Fintype N] [DecidableEq M]
    (scoreNet : EuclideanSpace ℝ N → ℝ → EuclideanSpace ℝ N)
    (β βT ε σ : ℝ) (l u : M → EReal) (A : Matrix M N ℝ)
    (x z : EuclideanSpace ℝ N) :
    qcsSgmStep scoreNet β βT ε σ l u A x z =
      x + qcsSgmStepSize ε β βT • qcsSgmDrift scoreNet β σ l u A x +
        Real.sqrt (2 * qcsSgmStepSize ε β βT) • z := by
  rfl

/-- Inner Langevin loop of `K` steps at fixed noise scale `β`, consuming Gaussian innovations
`z : Fin K → EuclideanSpace ℝ N`. -/
noncomputable def qcsSgmInnerLoop {M N : Type*} [Fintype M] [Fintype N] [DecidableEq M]
    (scoreNet : EuclideanSpace ℝ N → ℝ → EuclideanSpace ℝ N)
    (β βT ε σ : ℝ) (l u : M → EReal) (A : Matrix M N ℝ) :
    (K : ℕ) → EuclideanSpace ℝ N → (Fin K → EuclideanSpace ℝ N) → EuclideanSpace ℝ N
  | 0, x0, _ => x0
  | K + 1, x0, z =>
      qcsSgmStep scoreNet β βT ε σ l u A
        (qcsSgmInnerLoop scoreNet β βT ε σ l u A K x0 (fun k ↦ z k.castSucc))
        (z (Fin.last K))

@[simp]
theorem qcsSgmInnerLoop_zero {M N : Type*} [Fintype M] [Fintype N] [DecidableEq M]
    (scoreNet : EuclideanSpace ℝ N → ℝ → EuclideanSpace ℝ N)
    (β βT ε σ : ℝ) (l u : M → EReal) (A : Matrix M N ℝ)
    (x0 : EuclideanSpace ℝ N) (z : Fin 0 → EuclideanSpace ℝ N) :
    qcsSgmInnerLoop scoreNet β βT ε σ l u A 0 x0 z = x0 := by
  rfl

/-- Unfolding recurrence for `qcsSgmInnerLoop` at `K + 1` steps. -/
theorem qcsSgmInnerLoop_succ {M N : Type*} [Fintype M] [Fintype N] [DecidableEq M]
    (scoreNet : EuclideanSpace ℝ N → ℝ → EuclideanSpace ℝ N)
    (β βT ε σ : ℝ) (l u : M → EReal) (A : Matrix M N ℝ)
    (K : ℕ) (x0 : EuclideanSpace ℝ N) (z : Fin (K + 1) → EuclideanSpace ℝ N) :
    qcsSgmInnerLoop scoreNet β βT ε σ l u A (K + 1) x0 z =
      qcsSgmStep scoreNet β βT ε σ l u A
        (qcsSgmInnerLoop scoreNet β βT ε σ l u A K x0 (fun k ↦ z k.castSucc))
        (z (Fin.last K)) := by
  rfl

/-- Full outer annealed loop across `T` scheduled noise scales with state handoff
`x_{t+1}^0 ← x_t^K`. -/
noncomputable def qcsSgmAnnealedLoop {M N : Type*} [Fintype M] [Fintype N] [DecidableEq M]
    (scoreNet : EuclideanSpace ℝ N → ℝ → EuclideanSpace ℝ N)
    {T : ℕ} (βSched : Fin T → ℝ) (βT ε σ : ℝ) (l u : M → EReal) (A : Matrix M N ℝ)
    (K : ℕ) (xInit : EuclideanSpace ℝ N)
    (z : Fin T → Fin K → EuclideanSpace ℝ N) : EuclideanSpace ℝ N :=
  Fin.dfoldl T (fun _ ↦ EuclideanSpace ℝ N)
    (fun t x ↦ qcsSgmInnerLoop scoreNet (βSched t) βT ε σ l u A K x (z t))
    xInit

end QCSSGMAlgorithm

section JointNonVacuity

/-- **Joint intended-domain non-vacuity witness**:
On the concrete `2 × 3` compressed sensing matrix `A = !![1, 1, 0; 1, -1, 1]`, noise `σ = 1/2`
(as well as noiseless `σ = 0`), annealing schedule `β_max = 10, β_min = 1/10, T = 3`, 1-bit sign
measurements `y = (+1, -1)`, and isotropic Gaussian prior `N(0, I_3)`, all structural, regularity,
positivity, and strict monotonicity hypotheses of the quantized score, posterior score, and
geometric schedule theorems hold simultaneously. -/
theorem example_qcsSgm_joint_nonvacuity :
    let A : Matrix (Fin 2) (Fin 3) ℝ := !![1, 1, 0; 1, -1, 1]
    let y : Fin 2 → SignBit := ![SignBit.pos, SignBit.neg]
    let pPrior : EuclideanSpace ℝ (Fin 3) → ℝ :=
      TauCeti.Probability.multivariateGaussianPDFReal 0 (1 : Matrix (Fin 3) (Fin 3) ℝ)
    let sched := geometricNoiseSchedule 10 (1 / 10) 3
    IsRowOrthogonal A ∧
      StrictAnti sched ∧
      (∀ m : Fin 2, signQuantizer.lower (y m) < signQuantizer.upper (y m)) ∧
      (∀ x : EuclideanSpace ℝ (Fin 3), 0 < pPrior x) ∧
      (∀ t : Fin 3, ∀ x : EuclideanSpace ℝ (Fin 3),
        0 < quantizedPseudoLikelihood (sched t) (1 / 2)
          (fun m ↦ signQuantizer.lower (y m)) (fun m ↦ signQuantizer.upper (y m)) A x) ∧
      (∀ t : Fin 3, ∀ m : Fin 2, 0 < effectiveNoiseVar (sched t) 0 (rowVec A m)) ∧
      (∀ x : EuclideanSpace ℝ (Fin 3), DifferentiableAt ℝ pPrior x) := by
  intro A y pPrior sched
  have hsched_pos : ∀ t : Fin 3, 0 < sched t :=
    fun t ↦ geometricNoiseSchedule_pos (by norm_num) (by norm_num) 3 t
  have hvar_half : ∀ t : Fin 3, ∀ m : Fin 2,
      0 < effectiveNoiseVar (sched t) (1 / 2) (rowVec A m) :=
    fun t m ↦ effectiveNoiseVar_pos (sched t) (by norm_num) (rowVec A m)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact example_compressedSensingMatrix_isRowOrthogonal.1
  · exact geometricNoiseSchedule_strictAnti (by norm_num) (by norm_num) (by omega)
  · intro m
    fin_cases m <;> simp [y]
  · intro x
    dsimp only [pPrior]
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def, Matrix.det_one]
    positivity
  · intro t x
    rw [quantizedPseudoLikelihood_def]
    refine Finset.prod_pos fun m _ ↦ ?_
    refine quantizedBinProb_pos (sched t) ?_ (rowVec A m) (hvar_half t m) x
    fin_cases m <;> simp [y]
  · intro t m
    refine effectiveNoiseVar_pos_of_row_ne_zero (hsched_pos t).ne' 0 ?_
    intro h0
    have hnorm := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ ‖v‖ ^ 2) h0
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hnorm
    fin_cases m
    · dsimp at hnorm
      have h2 := example_compressedSensingMatrix_isRowOrthogonal.2.1
      change ‖rowVec A (0 : Fin 2)‖ ^ 2 = 2 at h2
      linarith
    · dsimp at hnorm
      have h3 := example_compressedSensingMatrix_isRowOrthogonal.2.2
      change ‖rowVec A (1 : Fin 2)‖ ^ 2 = 3 at h3
      linarith
  · intro x
    have hfun : pPrior = fun u : EuclideanSpace ℝ (Fin 3) ↦
        (2 * π) ^ (-(Fintype.card (Fin 3) : ℝ) / 2) *
          (1 : Matrix (Fin 3) (Fin 3) ℝ).det ^ (-(1 : ℝ) / 2) *
          Real.exp (-⟪u - 0,
            (1 : Matrix (Fin 3) (Fin 3) ℝ)⁻¹.toEuclideanLin (u - 0)⟫ / 2) :=
      TauCeti.Probability.multivariateGaussianPDFReal_def 0 (1 : Matrix (Fin 3) (Fin 3) ℝ)
    rw [hfun]
    have hlin : DifferentiableAt ℝ (fun u : EuclideanSpace ℝ (Fin 3) ↦ u - 0) x :=
      differentiableAt_id.sub_const 0
    have hquad : DifferentiableAt ℝ (fun u : EuclideanSpace ℝ (Fin 3) ↦
        ⟪u - 0, (1 : Matrix (Fin 3) (Fin 3) ℝ)⁻¹.toEuclideanLin (u - 0)⟫) x :=
      hlin.inner ℝ
        (((1 : Matrix (Fin 3)
          (Fin 3) ℝ)⁻¹.toEuclideanLin.toContinuousLinearMap.differentiableAt).comp
          x hlin)
    have hexp : DifferentiableAt ℝ (fun u : EuclideanSpace ℝ (Fin 3) ↦
        Real.exp (-⟪u - 0,
          (1 : Matrix (Fin 3) (Fin 3) ℝ)⁻¹.toEuclideanLin (u - 0)⟫ / 2)) x := by
      convert (hquad.neg.mul_const (2⁻¹ : ℝ)).exp using 2
      simp [div_eq_mul_inv]
    exact hexp.const_mul _

end JointNonVacuity

end Papers.arxiv_2211_13006

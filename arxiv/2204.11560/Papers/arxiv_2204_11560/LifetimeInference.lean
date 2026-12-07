module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Narayanaswamy Balakrishnan, Elena Castilla,
   María Jaenada, Leandro Pardo, "Robust inference for non-destructive one-shot device testing
   under step-stress model with exponential lifetimes", arXiv:2204.11560 (v1),
   https://arxiv.org/abs/2204.11560v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Probability.Distributions.Exponential
public import Papers.arxiv_2204_11560.Defs
public import Papers.arxiv_2204_11560.EstimatingEquationsAndInformation
public import Papers.arxiv_2204_11560.MultinomialCLT
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Exponential.Quantile

/-!
# Point Estimation and Confidence Intervals for Reliability, Quantiles, and Mean Lifetime

Asymptotic distribution theory and direct and transformed confidence intervals for normal-operating
reliability, lifetime quantiles, and mean lifetime under the step-stress cumulative exposure
exponential model:

1. **Step-stress and normal-operating lifetime functionals**: `stepStressReliability` with its
   cumulative-hazard and stagewise shifted-exponential representations, and exact bridges from
   `reliability`, `lifetimeQuantile`, and `meanLifetime` to `ProbabilityTheory.expMeasure`.
2. **Fréchet derivatives and Delta-method asymptotic normality**: exact Fréchet derivatives at
   interior parameters (`0 < θ 0`), non-vanishing gradients, strict positivity of asymptotic
   quadratic variances, and asymptotic Gaussian laws of plug-in estimators.
3. **Direct, logit-transformed, and log-transformed confidence intervals**: plug-in symmetric CIs
   (`reliabilityDirectCI`, `quantileDirectCI`, `meanLifetimeDirectCI`), logit-transformed
   reliability CIs (`logitReliability`, `reliabilityLogitCI`) with `(0, 1)` range preservation and
   log-odds inversion equivalence, and log-transformed quantile/mean-lifetime CIs (`quantileLogCI`,
   `meanLifetimeLogCI`) with `(0, ∞)` range preservation, all achieving asymptotic coverage
   `1 - α_ci`.

## Main declarations

- `Papers.arxiv_2204_11560.stepStressReliability`, `stepStressReliability_eq_exp_neg_cumHazard`,
  `stepStressReliability_eq_stage_shifted`, `stepStressReliability_eq_reliability_shifted`.
- `Papers.arxiv_2204_11560.one_sub_cdf_expMeasure_eq_reliability`, `reliability_lifetimeQuantile`,
  `cdf_expMeasure_lifetimeQuantile`, `quantile_expMeasure_eq_lifetimeQuantile`,
  `integral_expMeasure_eq_meanLifetime`.
- `Papers.arxiv_2204_11560.hasFDerivAt_reliability`, `hasFDerivAt_lifetimeQuantile`,
  `hasFDerivAt_meanLifetime`, `tendstoInDistribution_reliability`,
  `tendstoInDistribution_lifetimeQuantile`, `tendstoInDistribution_meanLifetime`.
- `Papers.arxiv_2204_11560.reliabilityDirectCI`, `quantileDirectCI`, `meanLifetimeDirectCI`,
  `logitReliability`, `reliabilityLogitCI`, `quantileLogCI`, `meanLifetimeLogCI`,
  `reliabilityLogitCI_subset_Ioo`, `reliability_mem_reliabilityLogitCI_iff`,
  `quantileLogCI_subset_Ioi`, `meanLifetimeLogCI_subset_Ioi`,
  `tendsto_coverage_reliabilityDirectCI`, `tendsto_coverage_quantileDirectCI`,
  `tendsto_coverage_meanLifetimeDirectCI`, `tendsto_coverage_reliabilityLogitCI`,
  `tendsto_coverage_quantileLogCI`, `tendsto_coverage_meanLifetimeLogCI`.

## Source correspondence

Formalizes Section 5 (`sec:interval`) of `arXiv:2204.11560v1` (`ssalt_exponential_paper.tex`):
`eq:survival`, `eq:quantiles`, `eq:loglinearmean`, `thm:asymptoticreliability`,
`thm:asymptoticquantiles`, `thm:asymptoticmean`, and `eq:logitreliability`.

## Formalization Notes

In `thm:asymptoticquantiles`, the prose writes $h_1(\boldsymbol{\theta}) =
\theta_0^{-1}\exp(-\theta_1 x_0)$ (omitting $-\log(1 - \alpha)$) while displaying the gradient of
$Q_{1-\alpha}$; `hasFDerivAt_lifetimeQuantile` proves `quantileGrad` is the exact gradient of
`lifetimeQuantile`. See `README.md#formalization-notes`.
-/

open ContinuousLinearMap Filter MeasureTheory ProbabilityTheory Real Set
open scoped Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2204_11560

private lemma innerSL_eq_proj_combo (v : EuclideanSpace ℝ (Fin 2)) :
    innerSL ℝ v = v 0 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
      v 1 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) := by
  ext w; simp only [innerSL_apply_apply, add_apply, smul_apply, PiLp.proj_apply, smul_eq_mul,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two]; ring

private lemma hasFDerivAt_rate (x₀ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun θ' ↦ rate θ' x₀)
      (Real.exp (θ 1 * x₀) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (rate θ x₀ * x₀) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) θ := by
  rw [show (fun θ' ↦ rate θ' x₀) = fun θ' ↦ θ' 0 * Real.exp (θ' 1 * x₀) from
    funext fun θ' ↦ rate_def θ' x₀]
  have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := θ)
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := θ)
  refine (h0.mul ((Real.hasDerivAt_exp _).comp_hasFDerivAt θ (h1.mul_const x₀))).congr_fderiv ?_
  ext v; simp only [add_apply, smul_apply, PiLp.proj_apply, smul_eq_mul, rate_def,
    Function.comp_apply]; ring

private lemma continuous_rate (x₀ : ℝ) : Continuous (fun θ ↦ rate θ x₀) := by
  rw [show (fun θ ↦ rate θ x₀) = fun θ ↦ θ 0 * Real.exp (θ 1 * x₀) from
    funext fun θ ↦ rate_def θ x₀]
  exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.mul
    (Real.continuous_exp.comp ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.mul
      continuous_const))

private lemma continuous_reliability (x₀ t : ℝ) : Continuous (reliability x₀ t) := by
  rw [funext (reliability_def x₀ t)]
  exact Real.continuous_exp.comp (((continuous_rate x₀).mul continuous_const).neg)

private lemma measurable_lifetimeQuantile (x₀ q : ℝ) : Measurable (lifetimeQuantile x₀ q) := by
  rw [funext (lifetimeQuantile_def x₀ q)]
  exact measurable_const.div (continuous_rate x₀).measurable

private lemma measurable_meanLifetime (x₀ : ℝ) : Measurable (meanLifetime x₀) := by
  rw [funext (meanLifetime_def x₀)]; exact (continuous_rate x₀).measurable.inv

private lemma measurable_asympCov {k L : ℕ} (plan : StepStressPlan k L) (β : ℝ) :
    Measurable (fun θ ↦ asympCov plan β θ) := by
  have hcell : Continuous (fun θ ↦ cellProb plan θ) := continuous_cellProb plan
  have hW : Measurable (fun θ ↦ jacobianW plan θ) := (continuous_jacobianW plan).measurable
  have hWT : Measurable (fun θ ↦ (jacobianW plan θ)ᵀ) :=
    Measurable.of_eval_matrix _ fun r j ↦ (Matrix.measurable_apply (i := j) (j := r)).comp hW
  have hdiag (γ : ℝ) : Measurable (fun θ ↦ diagProbPow plan γ θ) := by
    refine Measurable.of_eval_matrix _ fun i j ↦ ?_
    simp only [diagProbPow_def, Matrix.diagonal_apply]; split_ifs
    · exact ((continuous_apply i).comp hcell).measurable.pow_const γ
    · exact measurable_const
  have hJ : Measurable (fun θ ↦ infoJ plan β θ) := by
    rw [funext (infoJ_def plan β)]
    exact TauCeti.measurable_matrix_mul.comp
      ((TauCeti.measurable_matrix_mul.comp (hWT.prodMk (hdiag (β - 1)))).prodMk hW)
  have hvv : Measurable (fun θ ↦ Matrix.vecMulVec (fun j ↦ cellProb plan θ j ^ β)
      (fun j ↦ cellProb plan θ j ^ β)) :=
    Measurable.of_eval_matrix _ fun i j ↦
      (((continuous_apply i).comp hcell).measurable.pow_const β).mul
        (((continuous_apply j).comp hcell).measurable.pow_const β)
  have hmid : Measurable (fun θ ↦ diagProbPow plan (2 * β - 1) θ -
      Matrix.vecMulVec (fun j ↦ cellProb plan θ j ^ β) (fun j ↦ cellProb plan θ j ^ β)) :=
    Measurable.of_eval_matrix _ fun i j ↦
      (Matrix.measurable_apply.comp (hdiag (2 * β - 1))).sub (Matrix.measurable_apply.comp hvv)
  have hK : Measurable (fun θ ↦ infoK plan β θ) := by
    rw [funext (infoK_def plan β)]
    exact TauCeti.measurable_matrix_mul.comp
      ((TauCeti.measurable_matrix_mul.comp (hWT.prodMk hmid)).prodMk hW)
  rw [funext (asympCov_def plan β)]
  exact ((hJ.inv).mul hK).mul hJ.inv

private lemma measurable_quadVar_comp {k L : ℕ} (plan : StepStressPlan k L) (β : ℝ)
    {grad : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hg : Measurable grad) :
    Measurable (fun θ ↦ quadVar plan β θ (grad θ)) := by
  have heq : (fun θ ↦ quadVar plan β θ (grad θ)) =
      fun θ ↦ ∑ r : Fin 2, grad θ r * ∑ s : Fin 2, asympCov plan β θ r s * grad θ s := by
    ext θ; simp only [quadVar_def, dotProduct, Matrix.mulVec]
  rw [heq]; refine Finset.measurable_sum _ fun r _ ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) r).measurable.comp hg).mul <|
      Finset.measurable_sum _ fun s _ ↦
        (Matrix.measurable_apply.comp (measurable_asympCov plan β)).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) s).measurable.comp hg)

private lemma continuousAt_quadVar_comp {k L : ℕ} (plan : StepStressPlan k L) (hk : 2 ≤ k) (β : ℝ)
    {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0)
    {grad : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hg : ContinuousAt grad θ₀) :
    ContinuousAt (fun θ ↦ quadVar plan β θ (grad θ)) θ₀ := by
  have heq : (fun θ ↦ quadVar plan β θ (grad θ)) =
      fun θ ↦ ∑ r : Fin 2, grad θ r * ∑ s : Fin 2, asympCov plan β θ r s * grad θ s := by
    ext θ; simp only [quadVar_def, dotProduct, Matrix.mulVec]
  rw [heq]; have hcov := continuousAt_asympCov plan hk β hθ₀
  refine tendsto_finsetSum _ fun r _ ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) r).continuous.continuousAt.comp hg).mul <|
      tendsto_finsetSum _ fun s _ ↦
        (((continuous_apply s).continuousAt.comp
          ((continuous_apply r).continuousAt.comp hcov)).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) s).continuous.continuousAt.comp hg))

private lemma tendsto_measureReal_abs_sub_comp_of_continuousAt
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsFiniteMeasure (P N)]
    {Y : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin 2)} {θ₀ : EuclideanSpace ℝ (Fin 2)}
    (hY : ∀ δ : ℝ, 0 < δ → Tendsto (fun N ↦ (P N).real {ω | δ ≤ ‖Y N ω - θ₀‖}) atTop (𝓝 0))
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContinuousAt f θ₀) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N ↦ (P N).real {ω | ε ≤ |f (Y N ω) - f θ₀|}) atTop (𝓝 0) := by
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hf ε hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun N ↦ measureReal_mono fun ω hω ↦ ?_)
    (hY δ hδ_pos)
  by_contra hge
  have hlt : ‖Y N ω - θ₀‖ < δ := not_le.mp hge
  have hf_lt : |f (Y N ω) - f θ₀| < ε := by
    simpa only [Real.dist_eq] using hδ (by simpa only [dist_eq_norm] using hlt)
  exact not_le_of_gt hf_lt hω

private lemma tendsto_measureReal_of_eq_on_compl
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsFiniteMeasure (P N)]
    {A B E : (N : ℕ) → Set (Ω N)} {c : ℝ}
    (heq : ∀ᶠ N in atTop, ∀ ω, ω ∉ E N → (ω ∈ A N ↔ ω ∈ B N))
    (hE : Tendsto (fun N ↦ (P N).real (E N)) atTop (𝓝 0))
    (hB : Tendsto (fun N ↦ (P N).real (B N)) atTop (𝓝 c)) :
    Tendsto (fun N ↦ (P N).real (A N)) atTop (𝓝 c) := by
  suffices hdiff : Tendsto (fun N ↦ (P N).real (A N) - (P N).real (B N)) atTop (𝓝 0) by
    simpa only [sub_add_cancel, zero_add] using hdiff.add hB
  refine tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hE
  filter_upwards [heq] with N hN
  rw [sub_zero, Real.norm_eq_abs, abs_sub_le_iff]
  have hAB : A N ⊆ B N ∪ E N := fun ω hA ↦
    by_cases (fun hmem : ω ∈ E N ↦ Or.inr hmem) (fun hnmem ↦ Or.inl ((hN ω hnmem).mp hA))
  have hBA : B N ⊆ A N ∪ E N := fun ω hB' ↦
    by_cases (fun hmem : ω ∈ E N ↦ Or.inr hmem) (fun hnmem ↦ Or.inl ((hN ω hnmem).mpr hB'))
  exact ⟨by linarith [(measureReal_mono (μ := P N) hAB).trans (measureReal_union_le _ _)],
    by linarith [(measureReal_mono (μ := P N) hBA).trans (measureReal_union_le _ _)]⟩

private lemma quadVar_smul {k L : ℕ} (plan : StepStressPlan k L) (β : ℝ)
    (θ v : EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    quadVar plan β θ (c • v) = c ^ 2 * quadVar plan β θ v := by
  simp only [quadVar_def, WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
    smul_eq_mul]; ring

private lemma measurable_of_coords {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (h0 : Measurable fun θ ↦ g θ 0) (h1 : Measurable fun θ ↦ g θ 1) : Measurable g := by
  let e : (Fin 2 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm
  have heq : g = fun θ ↦ e (fun r ↦ g θ r) := by ext θ r; rfl
  rw [heq]; exact e.continuous.measurable.comp (Measurable.of_eval fun r ↦ by
    fin_cases r <;> assumption)

private lemma continuousAt_of_coords {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {θ : EuclideanSpace ℝ (Fin 2)} (h0 : ContinuousAt (fun θ' ↦ g θ' 0) θ)
    (h1 : ContinuousAt (fun θ' ↦ g θ' 1) θ) : ContinuousAt g θ := by
  let e : (Fin 2 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm
  have heq : g = fun θ' ↦ e (fun r ↦ g θ' r) := by ext θ' r; rfl
  rw [heq]; exact e.continuous.continuousAt.comp (continuousAt_pi.mpr fun r ↦ by
    fin_cases r <;> assumption)

private lemma tendsto_coverage_delta_symm {k L : ℕ} (plan : StepStressPlan k L) (hk : 2 ≤ k)
    (β α_ci : ℝ) (hα_ci : α_ci ∈ Set.Ioo 0 1)
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0)
    {θ_hat : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin 2)}
    (hθ_meas : ∀ N, AEMeasurable (θ_hat N) (P N))
    {Z : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hCLT : TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) • (θ_hat N ω - θ₀)) atTop Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 (asympCov plan β θ₀)) P')
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg_meas : Measurable g)
    {grad : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hgrad_meas : Measurable grad) (hgrad_cont : ContinuousAt grad θ₀)
    (hg_fderiv : HasFDerivAt g (innerSL ℝ (grad θ₀)) θ₀) (hgrad_ne : grad θ₀ ≠ 0) :
    Tendsto (fun N ↦ (P N).real {ω | g θ₀ ∈ Set.Icc
      (g (θ_hat N ω) - stdNormQuantile (1 - α_ci / 2) *
        √(quadVar plan β (θ_hat N ω) (grad (θ_hat N ω))) / √(N : ℝ))
      (g (θ_hat N ω) + stdNormQuantile (1 - α_ci / 2) *
        √(quadVar plan β (θ_hat N ω) (grad (θ_hat N ω))) / √(N : ℝ))})
      atTop (𝓝 (1 - α_ci)) := by
  let σ_hat : EuclideanSpace ℝ (Fin 2) → ℝ := fun θ ↦ √(quadVar plan β θ (grad θ))
  let σ₀ : ℝ := σ_hat θ₀
  let z : ℝ := stdNormQuantile (1 - α_ci / 2)
  have hz_pos : 0 < z := stdNormQuantile_pos (by linarith [hα_ci.2]) (by linarith [hα_ci.1])
  have hq_pos : 0 < quadVar plan β θ₀ (grad θ₀) := quadVar_pos plan hk β hθ₀ hgrad_ne
  have hσ₀_pos : 0 < σ₀ := Real.sqrt_pos.mpr hq_pos
  have hr : Tendsto (fun N : ℕ ↦ √(N : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hcons : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun N ↦ (P N).real {ω | δ ≤ ‖θ_hat N ω - θ₀‖}) atTop (𝓝 0) :=
    fun _ hδ ↦ tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul hr hCLT hδ
  have hσ_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun N ↦ (P N).real {ω | ε ≤ |σ_hat (θ_hat N ω) - σ₀|}) atTop (𝓝 0) :=
    fun _ hε ↦ tendsto_measureReal_abs_sub_comp_of_continuousAt hcons
      (continuousAt_quadVar_comp plan hk β hθ₀ hgrad_cont).sqrt hε
  have hσ_aem : ∀ N, AEMeasurable (fun ω ↦ σ_hat (θ_hat N ω)) (P N) :=
    fun N ↦ Real.continuous_sqrt.measurable.comp_aemeasurable
      ((measurable_quadVar_comp plan β hgrad_meas).comp_aemeasurable (hθ_meas N))
  have hS : (asympCov plan β θ₀).PosSemidef := (asympCov_posDef plan hk β hθ₀).posSemidef
  let v₀ : ℝ≥0 := ⟨σ₀ ^ 2, sq_nonneg σ₀⟩
  have hv_eq : (⟨(grad θ₀).ofLp ⬝ᵥ (asympCov plan β θ₀).mulVec (grad θ₀).ofLp,
      hS.dotProduct_mulVec_nonneg (grad θ₀).ofLp⟩ : ℝ≥0) = v₀ :=
    NNReal.eq ((quadVar_def plan β θ₀ (grad θ₀)).symm.trans (Real.sq_sqrt hq_pos.le).symm)
  have hW_law : HasLaw (id : ℝ → ℝ)
      (gaussianReal 0 ⟨(grad θ₀).ofLp ⬝ᵥ (asympCov plan β θ₀).mulVec (grad θ₀).ofLp,
        hS.dotProduct_mulVec_nonneg (grad θ₀).ofLp⟩)
      (gaussianReal 0 v₀) := hv_eq ▸ HasLaw.id
  have hdelta := tendstoInDistribution_smul_sub_gaussianReal_of_hasFDerivAt
    (P'' := gaussianReal 0 v₀) hS hr hCLT hZ
    (fun N ↦ hg_meas.comp_aemeasurable (hθ_meas N)) hg_fderiv hW_law
  have hstd := tendstoInDistribution_div_gaussianReal_std (P'' := gaussianReal 0 1) hσ₀_pos hdelta
    HasLaw.id HasLaw.id hσ_aem hσ_prob
  have hcov_piv := tendsto_measureReal_abs_le_of_tendstoInDistribution_gaussianReal hz_pos.le
    hstd HasLaw.id
  have hlim_val : stdNormCdf (z - 0) + stdNormCdf (z + 0) - 1 = 1 - α_ci := by
    rw [sub_zero, add_zero, stdNormCdf_stdNormQuantile ⟨by linarith [hα_ci.2],
      by linarith [hα_ci.1]⟩]; ring
  rw [hlim_val] at hcov_piv
  refine tendsto_measureReal_of_eq_on_compl
    (E := fun N ↦ {ω | σ₀ / 2 ≤ |σ_hat (θ_hat N ω) - σ₀|}) ?_ (hσ_prob (σ₀ / 2) (half_pos hσ₀_pos))
    hcov_piv
  filter_upwards [eventually_ge_atTop 1] with N hN ω hω
  have hω' : |σ_hat (θ_hat N ω) - σ₀| < σ₀ / 2 := not_le.mp hω
  have hσ_pos : 0 < σ_hat (θ_hat N ω) := by linarith [(abs_lt.mp hω').1]
  have hN_pos : 0 < √(N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  change g θ₀ ∈ Set.Icc _ _ ↔ |(√(N : ℝ) * (g (θ_hat N ω) - g θ₀)) / σ_hat (θ_hat N ω)| ≤ z
  rw [Set.mem_Icc, abs_div, abs_mul, abs_of_pos hN_pos, abs_of_pos hσ_pos, div_le_iff₀ hσ_pos,
    show √(N : ℝ) * |g (θ_hat N ω) - g θ₀| ≤ z * σ_hat (θ_hat N ω) ↔
      |g (θ_hat N ω) - g θ₀| ≤ z * σ_hat (θ_hat N ω) / √(N : ℝ) by
      rw [le_div_iff₀ hN_pos, mul_comm], abs_le]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma tendsto_coverage_log_pos {k L : ℕ} (plan : StepStressPlan k L) (hk : 2 ≤ k)
    (β α_ci : ℝ) (hα_ci : α_ci ∈ Set.Ioo 0 1)
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0)
    {θ_hat : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin 2)}
    (hθ_meas : ∀ N, AEMeasurable (θ_hat N) (P N))
    {Z : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hCLT : TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) • (θ_hat N ω - θ₀)) atTop Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 (asympCov plan β θ₀)) P')
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg_meas : Measurable g)
    (hg_pos : ∀ {θ : EuclideanSpace ℝ (Fin 2)}, 0 < θ 0 → 0 < g θ)
    {grad : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hgrad_meas : Measurable grad) (hgrad_cont : ContinuousAt grad θ₀)
    (hg_fderiv : HasFDerivAt g (innerSL ℝ (grad θ₀)) θ₀) (hgrad_ne : grad θ₀ ≠ 0) :
    Tendsto (fun N ↦ (P N).real {ω | g θ₀ ∈
      let Q := g (θ_hat N ω)
      let w := stdNormQuantile (1 - α_ci / 2) / √(N : ℝ) *
        (√(quadVar plan β (θ_hat N ω) (grad (θ_hat N ω))) / Q)
      Set.Icc (Q * Real.exp (-w)) (Q * Real.exp w)}) atTop (𝓝 (1 - α_ci)) := by
  let gL : EuclideanSpace ℝ (Fin 2) → ℝ := fun θ ↦ Real.log (g θ)
  let gradL : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun θ ↦ (g θ)⁻¹ • grad θ
  have hg0 : 0 < g θ₀ := hg_pos hθ₀
  have hfderivL : HasFDerivAt gL (innerSL ℝ (gradL θ₀)) θ₀ :=
    ((hg_fderiv.log hg0.ne').congr_fderiv (by ext v; simp [gradL]))
  have hsymm := tendsto_coverage_delta_symm plan hk β α_ci hα_ci hθ₀ hθ_meas hCLT hZ
    (g := gL) (Real.measurable_log.comp hg_meas) (grad := gradL) (hg_meas.inv.smul hgrad_meas)
    ((hg_fderiv.continuousAt.inv₀ hg0.ne').smul hgrad_cont) hfderivL
    (smul_ne_zero (inv_ne_zero hg0.ne') hgrad_ne)
  have hr : Tendsto (fun N : ℕ ↦ √(N : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hE : Tendsto (fun N ↦ (P N).real {ω | θ₀ 0 / 2 ≤ ‖θ_hat N ω - θ₀‖}) atTop (𝓝 0) :=
    tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul hr hCLT (half_pos hθ₀)
  refine tendsto_measureReal_of_eq_on_compl
    (E := fun N ↦ {ω | θ₀ 0 / 2 ≤ ‖θ_hat N ω - θ₀‖}) ?_ hE hsymm
  refine Eventually.of_forall fun N ω hω ↦ ?_
  have hω' : ‖θ_hat N ω - θ₀‖ < θ₀ 0 / 2 := not_le.mp hω
  have hcoord : |θ_hat N ω 0 - θ₀ 0| ≤ ‖θ_hat N ω - θ₀‖ := by
    simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (θ_hat N ω - θ₀) 0
  have hθ_pos : 0 < θ_hat N ω 0 := by linarith [(abs_lt.mp (lt_of_le_of_lt hcoord hω')).1]
  have hQ_hat : 0 < g (θ_hat N ω) := hg_pos hθ_pos
  set Q := g (θ_hat N ω)
  set w := stdNormQuantile (1 - α_ci / 2) / √(N : ℝ) *
    (√(quadVar plan β (θ_hat N ω) (grad (θ_hat N ω))) / Q)
  have hwidth : stdNormQuantile (1 - α_ci / 2) *
      √(quadVar plan β (θ_hat N ω) (gradL (θ_hat N ω))) / √(N : ℝ) = w := by
    dsimp only [gradL, w, Q]
    rw [quadVar_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hQ_hat.le)]
    ring
  change g θ₀ ∈ Set.Icc (Q * Real.exp (-w)) (Q * Real.exp w) ↔
    Real.log (g θ₀) ∈ Set.Icc (Real.log Q - _) (Real.log Q + _)
  rw [hwidth, Set.mem_Icc, Set.mem_Icc,
    ← Real.log_le_log_iff (mul_pos hQ_hat (Real.exp_pos _)) hg0,
    ← Real.log_le_log_iff hg0 (mul_pos hQ_hat (Real.exp_pos _)),
    Real.log_mul hQ_hat.ne' (Real.exp_pos _).ne', Real.log_mul hQ_hat.ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_exp, sub_eq_add_neg]

public section

/-! ### 1. Step-Stress & Normal-Operating Lifetime Functionals and `expMeasure` Bridges -/

/-- Step-stress survival (reliability) function $R_T(t; \boldsymbol{\theta}) = 1 -
G_T(t; \boldsymbol{\theta})$ under the cumulative exposure exponential model. -/
noncomputable def stepStressReliability {k L : ℕ} (plan : StepStressPlan k L)
    (θ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  1 - cumExpCdf plan θ t

lemma stepStressReliability_def {k L : ℕ} (plan : StepStressPlan k L)
    (θ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    stepStressReliability plan θ t = 1 - cumExpCdf plan θ t := by rfl

/-- Cumulative-hazard representation $R_T(t; \boldsymbol{\theta}) =
\exp(-H_T(t; \boldsymbol{\theta}))$ of `stepStressReliability`. -/
theorem stepStressReliability_eq_exp_neg_cumHazard {k L : ℕ} (plan : StepStressPlan k L)
    (θ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    stepStressReliability plan θ t = Real.exp (-cumHazard plan θ t) := by
  rw [stepStressReliability_def plan, cumExpCdf_def plan]; ring

/-- The step-stress reliability `stepStressReliability plan θ t` is strictly positive everywhere. -/
theorem stepStressReliability_pos {k L : ℕ} (plan : StepStressPlan k L)
    (θ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    0 < stepStressReliability plan θ t := by
  rw [stepStressReliability_eq_exp_neg_cumHazard plan]; exact Real.exp_pos _

@[simp]
lemma stepStressReliability_zero {k L : ℕ} (plan : StepStressPlan k L)
    (θ : EuclideanSpace ℝ (Fin 2)) :
    stepStressReliability plan θ 0 = 1 := by simp [stepStressReliability_def plan]

/-- Stagewise shifted-exponential formula $R_T(t) = \exp(-\lambda_i (t + a_{i-1} - \tau_i))$ on any
stress stage $i$ ($\tau_i \le t$ and either $i + 1 = k$ or $t \le \tau_{i+1}$). -/
theorem stepStressReliability_eq_stage_shifted {k L : ℕ} (plan : StepStressPlan k L)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : 0 < θ 0) {i : Fin k} {t : ℝ}
    (hlo : plan.stressChange i.castSucc ≤ t)
    (hhi : i.val + 1 = k ∨ t ≤ plan.stressChange i.succ) :
    stepStressReliability plan θ t =
      Real.exp (-(stageRate plan θ i * (t + shift plan θ i - plan.stressChange i.castSucc))) := by
  rw [stepStressReliability_eq_exp_neg_cumHazard,
    cumHazard_eq_stageRate_mul_shifted plan hθ hlo hhi]

/-- Stagewise identification of `stepStressReliability` with the constant-stress survival function
`reliability` evaluated at stress level `plan.stress i` and shifted exposure time
`t + shift plan θ i - plan.stressChange i.castSucc`. -/
theorem stepStressReliability_eq_reliability_shifted {k L : ℕ} (plan : StepStressPlan k L)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : 0 < θ 0) {i : Fin k} {t : ℝ}
    (hlo : plan.stressChange i.castSucc ≤ t)
    (hhi : i.val + 1 = k ∨ t ≤ plan.stressChange i.succ) :
    stepStressReliability plan θ t =
      reliability (plan.stress i) (t + shift plan θ i - plan.stressChange i.castSucc) θ := by
  rw [stepStressReliability_eq_stage_shifted plan hθ hlo hhi, reliability_def, stageRate_def,
    rate_def]

@[simp]
lemma reliability_zero (x₀ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    reliability x₀ 0 θ = 1 := by simp [reliability_def]

/-- For $\theta_0 > 0$ and positive mission time $t > 0$, `reliability x₀ t θ < 1`. -/
lemma reliability_lt_one {x₀ t : ℝ} {θ : EuclideanSpace ℝ (Fin 2)} (hθ : 0 < θ 0) (ht : 0 < t) :
    reliability x₀ t θ < 1 := by
  rw [reliability_def]
  exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos (rate_pos hθ x₀) ht))

/-- For $\theta_0 > 0$ and $\alpha \in (0, 1)$, the $(1 - \alpha)$-survival quantile
`lifetimeQuantile x₀ α θ` is strictly positive. -/
lemma lifetimeQuantile_pos {x₀ α : ℝ} {θ : EuclideanSpace ℝ (Fin 2)} (hθ : 0 < θ 0)
    (hα : α ∈ Set.Ioo 0 1) :
    0 < lifetimeQuantile x₀ α θ := by
  rw [lifetimeQuantile_def]
  exact div_pos (neg_pos.mpr (Real.log_neg (by linarith [hα.2]) (by linarith [hα.1])))
    (rate_pos hθ x₀)

/-- For $\theta_0 > 0$, the normal-operating mean lifetime `meanLifetime x₀ θ` is strictly
positive. -/
lemma meanLifetime_pos (x₀ : ℝ) {θ : EuclideanSpace ℝ (Fin 2)} (hθ : 0 < θ 0) :
    0 < meanLifetime x₀ θ := by
  rw [meanLifetime_def]; exact inv_pos.mpr (rate_pos hθ x₀)

/-- For $\theta_0 > 0$ and $t \ge 0$, the survival probability
`1 - cdf (expMeasure (rate θ x₀)) t` equals `reliability x₀ t θ`. -/
theorem one_sub_cdf_expMeasure_eq_reliability {x₀ t : ℝ} {θ : EuclideanSpace ℝ (Fin 2)}
    (hθ : 0 < θ 0) (ht : 0 ≤ t) :
    1 - ProbabilityTheory.cdf (ProbabilityTheory.expMeasure (rate θ x₀)) t =
      reliability x₀ t θ := by
  rw [ProbabilityTheory.cdf_expMeasure_eq (rate_pos hθ x₀), ite_eq_left ht, reliability_def]; ring

/-- Exact survival-quantile inversion: for $\theta_0 > 0$ and $\alpha \in (0, 1)$,
`reliability x₀ (lifetimeQuantile x₀ α θ) θ = 1 - α`. -/
theorem reliability_lifetimeQuantile {x₀ α : ℝ} {θ : EuclideanSpace ℝ (Fin 2)}
    (hθ : 0 < θ 0) (hα : α ∈ Set.Ioo 0 1) :
    reliability x₀ (lifetimeQuantile x₀ α θ) θ = 1 - α := by
  have hr : rate θ x₀ ≠ 0 := (rate_pos hθ x₀).ne'
  rw [reliability_def, lifetimeQuantile_def]
  have hcancel : -(rate θ x₀ * (-Real.log (1 - α) / rate θ x₀)) = Real.log (1 - α) := by
    field_simp [hr]
  rw [hcancel, Real.exp_log (by linarith [hα.2])]

/-- Exact CDF-quantile inversion on `ProbabilityTheory.expMeasure`: for $\theta_0 > 0$ and
$\alpha \in (0, 1)$, `cdf (expMeasure (rate θ x₀)) (lifetimeQuantile x₀ α θ) = α`. -/
theorem cdf_expMeasure_lifetimeQuantile {x₀ α : ℝ} {θ : EuclideanSpace ℝ (Fin 2)}
    (hθ : 0 < θ 0) (hα : α ∈ Set.Ioo 0 1) :
    ProbabilityTheory.cdf (ProbabilityTheory.expMeasure (rate θ x₀))
      (lifetimeQuantile x₀ α θ) = α := by
  have hq : 0 ≤ lifetimeQuantile x₀ α θ := (lifetimeQuantile_pos (x₀ := x₀) hθ hα).le
  have hsurv := one_sub_cdf_expMeasure_eq_reliability (x₀ := x₀) (t := lifetimeQuantile x₀ α θ)
    hθ hq
  rw [reliability_lifetimeQuantile hθ hα] at hsurv; linarith

/-- Identification of `lifetimeQuantile x₀ α θ` with the canonical `Measure.quantile` of
`ProbabilityTheory.expMeasure (rate θ x₀)` for $\theta_0 > 0$ and $\alpha \in (0, 1)$. -/
theorem quantile_expMeasure_eq_lifetimeQuantile {x₀ α : ℝ} {θ : EuclideanSpace ℝ (Fin 2)}
    (hθ : 0 < θ 0) (hα : α ∈ Set.Ioo 0 1) :
    (ProbabilityTheory.expMeasure (rate θ x₀)).quantile α = lifetimeQuantile x₀ α θ := by
  rw [TauCeti.Probability.quantile_expMeasure (rate_pos hθ x₀) hα, lifetimeQuantile_def]

/-- Exact mean-lifetime expectation identity on `ProbabilityTheory.expMeasure`: for $\theta_0 > 0$,
$\int t \, d(\mathrm{expMeasure}(\lambda_0))(t) = \mathrm{meanLifetime}(x_0, \boldsymbol{\theta})$.
-/
theorem integral_expMeasure_eq_meanLifetime (x₀ : ℝ) {θ : EuclideanSpace ℝ (Fin 2)}
    (hθ : 0 < θ 0) :
    ∫ t, t ∂(ProbabilityTheory.expMeasure (rate θ x₀)) = meanLifetime x₀ θ := by
  rw [TauCeti.Probability.integral_id_expMeasure (rate_pos hθ x₀), meanLifetime_def]

/-! ### 2. Exact Fréchet Derivatives and Non-Vanishing Gradients -/

/-- Exact Fréchet derivative of $\boldsymbol{\theta}' \mapsto R_0(t; \boldsymbol{\theta}')$ at any
interior parameter $\boldsymbol{\theta}$ ($\theta_0 > 0$). -/
theorem hasFDerivAt_reliability (x₀ t : ℝ) {θ : EuclideanSpace ℝ (Fin 2)} (hθ : 0 < θ 0) :
    HasFDerivAt (reliability x₀ t) (innerSL ℝ (reliabilityGrad x₀ t θ)) θ := by
  rw [show reliability x₀ t = fun θ' ↦ Real.exp (-(rate θ' x₀ * t)) from
    funext (reliability_def x₀ t)]
  refine ((Real.hasDerivAt_exp _).comp_hasFDerivAt θ
    (((hasFDerivAt_rate x₀ θ).mul_const t).neg)).congr_fderiv ?_
  rw [innerSL_eq_proj_combo]; ext v
  simp only [smul_apply, neg_apply, add_apply, PiLp.proj_apply, Pi.neg_apply, smul_eq_mul,
    reliabilityGrad_apply_zero, reliabilityGrad_apply_one, reliability_def, rate_def]
  field_simp [hθ.ne']; ring

/-- For $\theta_0 > 0$ and $t \neq 0$, `reliabilityGrad x₀ t θ` is nonzero. -/
theorem reliabilityGrad_ne_zero {x₀ t : ℝ} {θ : EuclideanSpace ℝ (Fin 2)}
    (hθ : 0 < θ 0) (ht : t ≠ 0) : reliabilityGrad x₀ t θ ≠ 0 := fun h0 ↦
  (mul_ne_zero (neg_ne_zero.mpr (reliability_pos x₀ t θ).ne')
    (div_ne_zero (mul_ne_zero (rate_pos hθ x₀).ne' ht) hθ.ne'))
    (by simpa [reliabilityGrad_apply_zero] using
      congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h0)

/-- Exact Fréchet derivative of $\boldsymbol{\theta}' \mapsto \mathrm{E}_T(\boldsymbol{\theta}')$
at any interior parameter $\boldsymbol{\theta}$ ($\theta_0 > 0$). -/
theorem hasFDerivAt_meanLifetime (x₀ : ℝ) {θ : EuclideanSpace ℝ (Fin 2)} (hθ : 0 < θ 0) :
    HasFDerivAt (meanLifetime x₀) (innerSL ℝ (meanLifetimeGrad x₀ θ)) θ := by
  rw [show meanLifetime x₀ = fun θ' ↦ (θ' 0)⁻¹ * Real.exp (-(θ' 1 * x₀)) from
    funext (meanLifetime_eq_inv_mul_exp x₀)]
  have h0 : HasFDerivAt (fun θ' : EuclideanSpace ℝ (Fin 2) ↦ (θ' 0)⁻¹)
      ((-(θ 0 ^ 2)⁻¹) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) θ :=
    (hasDerivAt_inv hθ.ne').comp_hasFDerivAt θ
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := θ))
  have h1 : HasFDerivAt (fun θ' : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-(θ' 1 * x₀)))
      ((Real.exp (-(θ 1 * x₀)) * (-x₀)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) θ := by
    refine ((Real.hasDerivAt_exp _).comp_hasFDerivAt θ
      ((((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := θ)).mul_const x₀).neg)
      ).congr_fderiv ?_
    ext v; simp only [smul_apply, neg_apply, PiLp.proj_apply, Pi.neg_apply, smul_eq_mul]; ring
  refine (h0.mul h1).congr_fderiv ?_
  rw [innerSL_eq_proj_combo]; ext v
  simp only [add_apply, smul_apply, PiLp.proj_apply, smul_eq_mul, meanLifetimeGrad_apply_zero,
    meanLifetimeGrad_apply_one]
  field_simp [hθ.ne']; ring

/-- For $\theta_0 > 0$, `meanLifetimeGrad x₀ θ` is nonzero. -/
theorem meanLifetimeGrad_ne_zero (x₀ : ℝ) {θ : EuclideanSpace ℝ (Fin 2)} (hθ : 0 < θ 0) :
    meanLifetimeGrad x₀ θ ≠ 0 := fun h0 ↦ by
  have h := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h0
  simp only [meanLifetimeGrad_apply_zero, PiLp.zero_apply] at h
  exact mul_ne_zero (div_ne_zero (by norm_num) (pow_ne_zero 2 hθ.ne')) (Real.exp_pos _).ne' h

/-- Exact Fréchet derivative of $\boldsymbol{\theta}' \mapsto
Q_{1-\alpha}(\boldsymbol{\theta}')$ at any interior parameter $\boldsymbol{\theta}$
($\theta_0 > 0$). -/
theorem hasFDerivAt_lifetimeQuantile (x₀ α : ℝ) {θ : EuclideanSpace ℝ (Fin 2)} (hθ : 0 < θ 0) :
    HasFDerivAt (lifetimeQuantile x₀ α) (innerSL ℝ (quantileGrad x₀ α θ)) θ := by
  rw [show lifetimeQuantile x₀ α = fun θ' ↦ (-Real.log (1 - α)) * meanLifetime x₀ θ' from
    funext fun θ' ↦ by rw [lifetimeQuantile_def, meanLifetime_def, div_eq_mul_inv]]
  refine ((hasFDerivAt_meanLifetime x₀ hθ).const_mul (-Real.log (1 - α))).congr_fderiv ?_
  rw [innerSL_eq_proj_combo, innerSL_eq_proj_combo]; ext v
  simp only [smul_apply, add_apply, PiLp.proj_apply, smul_eq_mul, quantileGrad_apply_zero,
    quantileGrad_apply_one, meanLifetimeGrad_apply_zero, meanLifetimeGrad_apply_one]
  ring

/-- For $\theta_0 > 0$ and $\alpha \in (0, 1)$, `quantileGrad x₀ α θ` is nonzero. -/
theorem quantileGrad_ne_zero {x₀ α : ℝ} {θ : EuclideanSpace ℝ (Fin 2)}
    (hθ : 0 < θ 0) (hα : α ∈ Set.Ioo 0 1) : quantileGrad x₀ α θ ≠ 0 := fun h0 ↦ by
  have h := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h0
  simp only [quantileGrad_apply_zero, PiLp.zero_apply] at h
  exact mul_ne_zero (div_ne_zero (Real.log_neg (by linarith [hα.2]) (by linarith [hα.1])).ne
    (pow_ne_zero 2 hθ.ne')) (Real.exp_pos _).ne' h

/-! ### 3. Delta-Method Asymptotic Normality and Direct/Transformed Confidence Intervals -/

/-- Direct two-sided $100(1 - \alpha_{\mathrm{ci}})\%$ asymptotic confidence interval
$\widehat{R}_0^\beta(t) \pm z_{1-\alpha_{\mathrm{ci}}/2} \sigma(\widehat{R}_0^\beta(t)) / \sqrt{N}$
for `reliability x₀ t θ`. -/
noncomputable def reliabilityDirectCI {k L : ℕ} (plan : StepStressPlan k L)
    (β x₀ t α_ci : ℝ) (N : ℕ) (θ_hat : EuclideanSpace ℝ (Fin 2)) : Set ℝ :=
  let R := reliability x₀ t θ_hat
  let half := stdNormQuantile (1 - α_ci / 2) *
    √(quadVar plan β θ_hat (reliabilityGrad x₀ t θ_hat)) / √(N : ℝ)
  Set.Icc (R - half) (R + half)

lemma reliabilityDirectCI_def {k L : ℕ} (plan : StepStressPlan k L)
    (β x₀ t α_ci : ℝ) (N : ℕ) (θ_hat : EuclideanSpace ℝ (Fin 2)) :
    reliabilityDirectCI plan β x₀ t α_ci N θ_hat =
      Set.Icc (reliability x₀ t θ_hat - stdNormQuantile (1 - α_ci / 2) *
          √(quadVar plan β θ_hat (reliabilityGrad x₀ t θ_hat)) / √(N : ℝ))
        (reliability x₀ t θ_hat + stdNormQuantile (1 - α_ci / 2) *
          √(quadVar plan β θ_hat (reliabilityGrad x₀ t θ_hat)) / √(N : ℝ)) := by rfl

/-- Direct two-sided $100(1 - \alpha_{\mathrm{ci}})\%$ asymptotic confidence interval
$\widehat{Q}_{1-q}^\beta \pm z_{1-\alpha_{\mathrm{ci}}/2} \sigma(\widehat{Q}_{1-q}^\beta) /
\sqrt{N}$ for `lifetimeQuantile x₀ q θ`. -/
noncomputable def quantileDirectCI {k L : ℕ} (plan : StepStressPlan k L)
    (β x₀ q α_ci : ℝ) (N : ℕ) (θ_hat : EuclideanSpace ℝ (Fin 2)) : Set ℝ :=
  let Q := lifetimeQuantile x₀ q θ_hat
  let half := stdNormQuantile (1 - α_ci / 2) *
    √(quadVar plan β θ_hat (quantileGrad x₀ q θ_hat)) / √(N : ℝ)
  Set.Icc (Q - half) (Q + half)

lemma quantileDirectCI_def {k L : ℕ} (plan : StepStressPlan k L)
    (β x₀ q α_ci : ℝ) (N : ℕ) (θ_hat : EuclideanSpace ℝ (Fin 2)) :
    quantileDirectCI plan β x₀ q α_ci N θ_hat =
      Set.Icc (lifetimeQuantile x₀ q θ_hat - stdNormQuantile (1 - α_ci / 2) *
          √(quadVar plan β θ_hat (quantileGrad x₀ q θ_hat)) / √(N : ℝ))
        (lifetimeQuantile x₀ q θ_hat + stdNormQuantile (1 - α_ci / 2) *
          √(quadVar plan β θ_hat (quantileGrad x₀ q θ_hat)) / √(N : ℝ)) := by rfl

/-- Direct two-sided $100(1 - \alpha_{\mathrm{ci}})\%$ asymptotic confidence interval
$\widehat{\mathrm{E}}_T^\beta \pm z_{1-\alpha_{\mathrm{ci}}/2} \sigma(\widehat{\mathrm{E}}_T^\beta)
/ \sqrt{N}$ for `meanLifetime x₀ θ`. -/
noncomputable def meanLifetimeDirectCI {k L : ℕ} (plan : StepStressPlan k L)
    (β x₀ α_ci : ℝ) (N : ℕ) (θ_hat : EuclideanSpace ℝ (Fin 2)) : Set ℝ :=
  let E := meanLifetime x₀ θ_hat
  let half := stdNormQuantile (1 - α_ci / 2) *
    √(quadVar plan β θ_hat (meanLifetimeGrad x₀ θ_hat)) / √(N : ℝ)
  Set.Icc (E - half) (E + half)

lemma meanLifetimeDirectCI_def {k L : ℕ} (plan : StepStressPlan k L)
    (β x₀ α_ci : ℝ) (N : ℕ) (θ_hat : EuclideanSpace ℝ (Fin 2)) :
    meanLifetimeDirectCI plan β x₀ α_ci N θ_hat =
      Set.Icc (meanLifetime x₀ θ_hat - stdNormQuantile (1 - α_ci / 2) *
          √(quadVar plan β θ_hat (meanLifetimeGrad x₀ θ_hat)) / √(N : ℝ))
        (meanLifetime x₀ θ_hat + stdNormQuantile (1 - α_ci / 2) *
          √(quadVar plan β θ_hat (meanLifetimeGrad x₀ θ_hat)) / √(N : ℝ)) := by rfl

/-- Logit-transformed normal-operating reliability
$\phi(\boldsymbol{\theta}) = \log(R_0(t; \boldsymbol{\theta}) / (1 - R_0(t; \boldsymbol{\theta})))$.
-/
noncomputable def logitReliability (x₀ t : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.log (reliability x₀ t θ / (1 - reliability x₀ t θ))

lemma logitReliability_def (x₀ t : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    logitReliability x₀ t θ = Real.log (reliability x₀ t θ / (1 - reliability x₀ t θ)) := by rfl

/-- Logit-inverted two-sided $100(1 - \alpha_{\mathrm{ci}})\%$ asymptotic confidence interval
$[R / (R + (1 - R) S),\, R / (R + (1 - R) / S)]$ for `reliability x₀ t θ`. -/
noncomputable def reliabilityLogitCI {k L : ℕ} (plan : StepStressPlan k L)
    (β x₀ t α_ci : ℝ) (N : ℕ) (θ_hat : EuclideanSpace ℝ (Fin 2)) : Set ℝ :=
  let R := reliability x₀ t θ_hat
  let S := Real.exp (stdNormQuantile (1 - α_ci / 2) / √(N : ℝ) *
    (√(quadVar plan β θ_hat (reliabilityGrad x₀ t θ_hat)) / (R * (1 - R))))
  Set.Icc (R / (R + (1 - R) * S)) (R / (R + (1 - R) / S))

lemma reliabilityLogitCI_def {k L : ℕ} (plan : StepStressPlan k L)
    (β x₀ t α_ci : ℝ) (N : ℕ) (θ_hat : EuclideanSpace ℝ (Fin 2)) :
    reliabilityLogitCI plan β x₀ t α_ci N θ_hat =
      let R := reliability x₀ t θ_hat
      let S := Real.exp (stdNormQuantile (1 - α_ci / 2) / √(N : ℝ) *
        (√(quadVar plan β θ_hat (reliabilityGrad x₀ t θ_hat)) / (R * (1 - R))))
      Set.Icc (R / (R + (1 - R) * S)) (R / (R + (1 - R) / S)) := by rfl

/-- Log-transformed two-sided $100(1 - \alpha_{\mathrm{ci}})\%$ asymptotic confidence interval
$\widehat{Q}_{1-q}^\beta \exp(\mp \frac{z_{1-\alpha_{\mathrm{ci}}/2}}{\sqrt{N}}
\frac{\sigma(\widehat{Q}_{1-q}^\beta)}{\widehat{Q}_{1-q}^\beta})$ for `lifetimeQuantile x₀ q θ`. -/
noncomputable def quantileLogCI {k L : ℕ} (plan : StepStressPlan k L)
    (β x₀ q α_ci : ℝ) (N : ℕ) (θ_hat : EuclideanSpace ℝ (Fin 2)) : Set ℝ :=
  let Q := lifetimeQuantile x₀ q θ_hat
  let w := stdNormQuantile (1 - α_ci / 2) / √(N : ℝ) *
    (√(quadVar plan β θ_hat (quantileGrad x₀ q θ_hat)) / Q)
  Set.Icc (Q * Real.exp (-w)) (Q * Real.exp w)

lemma quantileLogCI_def {k L : ℕ} (plan : StepStressPlan k L)
    (β x₀ q α_ci : ℝ) (N : ℕ) (θ_hat : EuclideanSpace ℝ (Fin 2)) :
    quantileLogCI plan β x₀ q α_ci N θ_hat =
      let Q := lifetimeQuantile x₀ q θ_hat
      let w := stdNormQuantile (1 - α_ci / 2) / √(N : ℝ) *
        (√(quadVar plan β θ_hat (quantileGrad x₀ q θ_hat)) / Q)
      Set.Icc (Q * Real.exp (-w)) (Q * Real.exp w) := by rfl

/-- Log-transformed two-sided $100(1 - \alpha_{\mathrm{ci}})\%$ asymptotic confidence interval
$\widehat{\mathrm{E}}_T^\beta \exp(\mp \frac{z_{1-\alpha_{\mathrm{ci}}/2}}{\sqrt{N}}
\frac{\sigma(\widehat{\mathrm{E}}_T^\beta)}{\widehat{\mathrm{E}}_T^\beta})$ for
`meanLifetime x₀ θ`. -/
noncomputable def meanLifetimeLogCI {k L : ℕ} (plan : StepStressPlan k L)
    (β x₀ α_ci : ℝ) (N : ℕ) (θ_hat : EuclideanSpace ℝ (Fin 2)) : Set ℝ :=
  let E := meanLifetime x₀ θ_hat
  let w := stdNormQuantile (1 - α_ci / 2) / √(N : ℝ) *
    (√(quadVar plan β θ_hat (meanLifetimeGrad x₀ θ_hat)) / E)
  Set.Icc (E * Real.exp (-w)) (E * Real.exp w)

lemma meanLifetimeLogCI_def {k L : ℕ} (plan : StepStressPlan k L)
    (β x₀ α_ci : ℝ) (N : ℕ) (θ_hat : EuclideanSpace ℝ (Fin 2)) :
    meanLifetimeLogCI plan β x₀ α_ci N θ_hat =
      let E := meanLifetime x₀ θ_hat
      let w := stdNormQuantile (1 - α_ci / 2) / √(N : ℝ) *
        (√(quadVar plan β θ_hat (meanLifetimeGrad x₀ θ_hat)) / E)
      Set.Icc (E * Real.exp (-w)) (E * Real.exp w) := by rfl

/-- **Range preservation of `reliabilityLogitCI`**: whenever $t > 0$ and $\widehat{\theta}_0 > 0$,
`reliabilityLogitCI plan β x₀ t α_ci N θ_hat` lies strictly inside $(0, 1)$. -/
theorem reliabilityLogitCI_subset_Ioo {k L : ℕ} (plan : StepStressPlan k L)
    (β x₀ : ℝ) {t : ℝ} (ht : 0 < t) (α_ci : ℝ) (N : ℕ)
    {θ_hat : EuclideanSpace ℝ (Fin 2)} (hθ_hat : 0 < θ_hat 0) :
    reliabilityLogitCI plan β x₀ t α_ci N θ_hat ⊆ Set.Ioo 0 1 := by
  intro r hr; rw [reliabilityLogitCI_def] at hr; dsimp only at hr
  set R := reliability x₀ t θ_hat
  set S := Real.exp (stdNormQuantile (1 - α_ci / 2) / √(N : ℝ) *
    (√(quadVar plan β θ_hat (reliabilityGrad x₀ t θ_hat)) / (R * (1 - R))))
  have hR_pos : 0 < R := reliability_pos x₀ t θ_hat
  have hR1_pos : 0 < 1 - R := sub_pos.mpr (reliability_lt_one hθ_hat ht)
  have hS_pos : 0 < S := Real.exp_pos _
  exact ⟨(div_pos hR_pos (by positivity)).trans_le hr.1,
    hr.2.trans_lt ((div_lt_one (by positivity)).mpr (lt_add_of_pos_right R
      (div_pos hR1_pos hS_pos)))⟩

/-- **Exact logit-CI inversion equivalence** on $(0, 1)$: for $t > 0$, $\widehat{\theta}_0 > 0$,
and any $r \in (0, 1)$, $r$ belongs to `reliabilityLogitCI` if and only if its log-odds
$\log(r / (1 - r))$ belongs to the symmetric Delta-method confidence interval around
`logitReliability x₀ t θ_hat`. -/
theorem mem_reliabilityLogitCI_iff_log_odds {k L : ℕ} (plan : StepStressPlan k L)
    (β x₀ : ℝ) {t : ℝ} (ht : 0 < t) (α_ci : ℝ) (N : ℕ)
    {θ_hat : EuclideanSpace ℝ (Fin 2)} (hθ_hat : 0 < θ_hat 0) {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    r ∈ reliabilityLogitCI plan β x₀ t α_ci N θ_hat ↔
      Real.log (r / (1 - r)) ∈ Set.Icc
        (logitReliability x₀ t θ_hat - stdNormQuantile (1 - α_ci / 2) / √(N : ℝ) *
          (√(quadVar plan β θ_hat (reliabilityGrad x₀ t θ_hat)) /
            (reliability x₀ t θ_hat * (1 - reliability x₀ t θ_hat))))
        (logitReliability x₀ t θ_hat + stdNormQuantile (1 - α_ci / 2) / √(N : ℝ) *
          (√(quadVar plan β θ_hat (reliabilityGrad x₀ t θ_hat)) /
            (reliability x₀ t θ_hat * (1 - reliability x₀ t θ_hat)))) := by
  rw [reliabilityLogitCI_def, logitReliability_def]; dsimp only
  set R := reliability x₀ t θ_hat
  set w := stdNormQuantile (1 - α_ci / 2) / √(N : ℝ) *
    (√(quadVar plan β θ_hat (reliabilityGrad x₀ t θ_hat)) / (R * (1 - R)))
  set S := Real.exp w
  have hR0 : 0 < R := reliability_pos x₀ t θ_hat
  have hR1 : 0 < 1 - R := sub_pos.mpr (reliability_lt_one hθ_hat ht)
  have hr0 : 0 < r := hr.1
  have hr1 : 0 < 1 - r := sub_pos.mpr hr.2
  have hS : 0 < S := Real.exp_pos w
  set U := R / (1 - R)
  set u := r / (1 - r)
  have hU : 0 < U := div_pos hR0 hR1
  have hu : 0 < u := div_pos hr0 hr1
  have hlo_eq : R / (R + (1 - R) * S) ≤ r ↔ U / S ≤ u := by
    rw [div_le_iff₀ (by positivity), div_le_iff₀ hS]
    dsimp only [U, u]; rw [div_le_iff₀ hR1, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hr1]
    exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  have hhi_eq : r ≤ R / (R + (1 - R) / S) ↔ u ≤ U * S := by
    rw [le_div_iff₀ (by positivity)]
    dsimp only [U, u]; rw [div_mul_eq_mul_div, div_le_div_iff₀ hr1 hR1]
    have hmulS : r * (R + (1 - R) / S) ≤ R ↔ r * (R * S + (1 - R)) ≤ R * S := by
      rw [← mul_le_mul_iff_left₀ hS, show r * (R + (1 - R) / S) * S = r * (R * S + (1 - R)) by
        field_simp [hS.ne']]
    rw [hmulS]; exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  have hlog_lo : Real.log U - w ≤ Real.log u ↔ U / S ≤ u := by
    rw [show Real.log U - w = Real.log (U / S) by rw [Real.log_div hU.ne' hS.ne', Real.log_exp],
      Real.log_le_log_iff (div_pos hU hS) hu]
  have hlog_hi : Real.log u ≤ Real.log U + w ↔ u ≤ U * S := by
    rw [show Real.log U + w = Real.log (U * S) by rw [Real.log_mul hU.ne' hS.ne', Real.log_exp],
      Real.log_le_log_iff hu (mul_pos hU hS)]
  simp only [Set.mem_Icc, hlo_eq, hhi_eq, hlog_lo, hlog_hi]

/-- **Exact logit-CI inversion equivalence** specialized to `reliability x₀ t θ` ($t > 0$,
$\theta_0 > 0$, $\widehat{\theta}_0 > 0$). -/
theorem reliability_mem_reliabilityLogitCI_iff {k L : ℕ} (plan : StepStressPlan k L)
    (β x₀ : ℝ) {t : ℝ} (ht : 0 < t) (α_ci : ℝ) (N : ℕ)
    {θ θ_hat : EuclideanSpace ℝ (Fin 2)} (hθ : 0 < θ 0) (hθ_hat : 0 < θ_hat 0) :
    reliability x₀ t θ ∈ reliabilityLogitCI plan β x₀ t α_ci N θ_hat ↔
      logitReliability x₀ t θ ∈ Set.Icc
        (logitReliability x₀ t θ_hat - stdNormQuantile (1 - α_ci / 2) / √(N : ℝ) *
          (√(quadVar plan β θ_hat (reliabilityGrad x₀ t θ_hat)) /
            (reliability x₀ t θ_hat * (1 - reliability x₀ t θ_hat))))
        (logitReliability x₀ t θ_hat + stdNormQuantile (1 - α_ci / 2) / √(N : ℝ) *
          (√(quadVar plan β θ_hat (reliabilityGrad x₀ t θ_hat)) /
            (reliability x₀ t θ_hat * (1 - reliability x₀ t θ_hat)))) :=
  mem_reliabilityLogitCI_iff_log_odds plan β x₀ ht α_ci N hθ_hat
    ⟨reliability_pos x₀ t θ, reliability_lt_one hθ ht⟩

/-- **Positivity preservation of `quantileLogCI`**: whenever $q \in (0, 1)$ and
$\widehat{\theta}_0 > 0$, `quantileLogCI plan β x₀ q α_ci N θ_hat ⊆ Set.Ioi 0`. -/
theorem quantileLogCI_subset_Ioi {k L : ℕ} (plan : StepStressPlan k L)
    (β x₀ : ℝ) {q : ℝ} (hq : q ∈ Set.Ioo 0 1) (α_ci : ℝ) (N : ℕ)
    {θ_hat : EuclideanSpace ℝ (Fin 2)} (hθ_hat : 0 < θ_hat 0) :
    quantileLogCI plan β x₀ q α_ci N θ_hat ⊆ Set.Ioi 0 := by
  intro y (hy : y ∈ quantileLogCI plan β x₀ q α_ci N θ_hat)
  exact (mul_pos (lifetimeQuantile_pos hθ_hat hq) (Real.exp_pos _)).trans_le hy.1

/-- **Positivity preservation of `meanLifetimeLogCI`**: whenever $\widehat{\theta}_0 > 0$,
`meanLifetimeLogCI plan β x₀ α_ci N θ_hat ⊆ Set.Ioi 0`. -/
theorem meanLifetimeLogCI_subset_Ioi {k L : ℕ} (plan : StepStressPlan k L)
    (β x₀ α_ci : ℝ) (N : ℕ) {θ_hat : EuclideanSpace ℝ (Fin 2)} (hθ_hat : 0 < θ_hat 0) :
    meanLifetimeLogCI plan β x₀ α_ci N θ_hat ⊆ Set.Ioi 0 := by
  intro y (hy : y ∈ meanLifetimeLogCI plan β x₀ α_ci N θ_hat)
  exact (mul_pos (meanLifetime_pos x₀ hθ_hat) (Real.exp_pos _)).trans_le hy.1

/-- Nonnegativity of `quadVar plan β θ₀ v` when $k \ge 2$ and $\theta_{0,0} > 0$. -/
lemma quadVar_nonneg {k L : ℕ} (plan : StepStressPlan k L) (hk : 2 ≤ k) (β : ℝ)
    {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0) (v : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ quadVar plan β θ₀ v := by
  rw [quadVar_def]
  simpa only [star_trivial] using
    (asympCov_posDef plan hk β hθ₀).posSemidef.dotProduct_mulVec_nonneg v.ofLp

/-- Strict positivity of the asymptotic reliability variance
`quadVar plan β θ₀ (reliabilityGrad x₀ t θ₀)` when $k \ge 2$, $\theta_0 > 0$, and $t \neq 0$. -/
theorem quadVar_reliabilityGrad_pos {k L : ℕ} (plan : StepStressPlan k L) (hk : 2 ≤ k)
    (β x₀ : ℝ) {t : ℝ} (ht : t ≠ 0) {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0) :
    0 < quadVar plan β θ₀ (reliabilityGrad x₀ t θ₀) :=
  quadVar_pos plan hk β hθ₀ (reliabilityGrad_ne_zero hθ₀ ht)

/-- Strict positivity of the asymptotic quantile variance
`quadVar plan β θ₀ (quantileGrad x₀ q θ₀)` when $k \ge 2$, $\theta_0 > 0$, and $q \in (0, 1)$. -/
theorem quadVar_quantileGrad_pos {k L : ℕ} (plan : StepStressPlan k L) (hk : 2 ≤ k)
    (β x₀ : ℝ) {q : ℝ} (hq : q ∈ Set.Ioo 0 1) {θ₀ : EuclideanSpace ℝ (Fin 2)}
    (hθ₀ : 0 < θ₀ 0) :
    0 < quadVar plan β θ₀ (quantileGrad x₀ q θ₀) :=
  quadVar_pos plan hk β hθ₀ (quantileGrad_ne_zero hθ₀ hq)

/-- Strict positivity of the asymptotic mean-lifetime variance
`quadVar plan β θ₀ (meanLifetimeGrad x₀ θ₀)` when $k \ge 2$ and $\theta_0 > 0$. -/
theorem quadVar_meanLifetimeGrad_pos {k L : ℕ} (plan : StepStressPlan k L) (hk : 2 ≤ k)
    (β x₀ : ℝ) {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0) :
    0 < quadVar plan β θ₀ (meanLifetimeGrad x₀ θ₀) :=
  quadVar_pos plan hk β hθ₀ (meanLifetimeGrad_ne_zero x₀ hθ₀)

end

private lemma nnreal_quadVar_eq {k L : ℕ} (plan : StepStressPlan k L) (hk : 2 ≤ k) (β : ℝ)
    {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0) (v : EuclideanSpace ℝ (Fin 2)) :
    (⟨v.ofLp ⬝ᵥ (asympCov plan β θ₀).mulVec v.ofLp,
      (asympCov_posDef plan hk β hθ₀).posSemidef.dotProduct_mulVec_nonneg v.ofLp⟩ : ℝ≥0) =
      ⟨quadVar plan β θ₀ v, quadVar_nonneg plan hk β hθ₀ v⟩ :=
  NNReal.eq (quadVar_def plan β θ₀ v).symm

private lemma measurable_reliabilityGrad (x₀ t : ℝ) : Measurable (reliabilityGrad x₀ t) :=
  measurable_of_coords
    (by simp only [reliabilityGrad_apply_zero]
        exact (continuous_reliability x₀ t).neg.measurable.mul
          (((continuous_rate x₀).mul continuous_const).measurable.div
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable))
    (by simp only [reliabilityGrad_apply_one]
        exact ((continuous_reliability x₀ t).neg.mul
          (((continuous_rate x₀).mul continuous_const).mul continuous_const)).measurable)

private lemma continuousAt_reliabilityGrad (x₀ t : ℝ) {θ : EuclideanSpace ℝ (Fin 2)}
    (hθ : 0 < θ 0) : ContinuousAt (reliabilityGrad x₀ t) θ :=
  continuousAt_of_coords
    (by simp only [reliabilityGrad_apply_zero]
        exact (continuous_reliability x₀ t).neg.continuousAt.mul
          (((continuous_rate x₀).mul continuous_const).continuousAt.div
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.continuousAt hθ.ne'))
    (by simp only [reliabilityGrad_apply_one]
        exact ((continuous_reliability x₀ t).neg.mul
          (((continuous_rate x₀).mul continuous_const).mul continuous_const)).continuousAt)

private lemma measurable_meanLifetimeGrad (x₀ : ℝ) : Measurable (meanLifetimeGrad x₀) :=
  let hexp : Continuous (fun θ : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-(θ 1 * x₀))) :=
    Real.continuous_exp.comp
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.mul continuous_const).neg)
  measurable_of_coords
    (by simp only [meanLifetimeGrad_apply_zero]
        exact (measurable_const.div
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 2).measurable).mul
          hexp.measurable)
    (by simp only [meanLifetimeGrad_apply_one]
        exact (measurable_const.div
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable).mul hexp.measurable)

private lemma continuousAt_meanLifetimeGrad (x₀ : ℝ) {θ : EuclideanSpace ℝ (Fin 2)}
    (hθ : 0 < θ 0) : ContinuousAt (meanLifetimeGrad x₀) θ :=
  let hexp : Continuous (fun θ' : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-(θ' 1 * x₀))) :=
    Real.continuous_exp.comp
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.mul continuous_const).neg)
  continuousAt_of_coords
    (by simp only [meanLifetimeGrad_apply_zero]
        exact (continuousAt_const.div
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 2).continuousAt
          (pow_ne_zero 2 hθ.ne')).mul hexp.continuousAt)
    (by simp only [meanLifetimeGrad_apply_one]
        exact (continuousAt_const.div
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.continuousAt hθ.ne').mul
          hexp.continuousAt)

private lemma quantileGrad_eq_smul_meanLifetimeGrad (x₀ q : ℝ) :
    quantileGrad x₀ q = fun θ ↦ (-Real.log (1 - q)) • meanLifetimeGrad x₀ θ := by
  ext θ r; fin_cases r
  · simp only [Fin.zero_eta, PiLp.smul_apply, smul_eq_mul, quantileGrad_apply_zero,
      meanLifetimeGrad_apply_zero]; ring
  · simp only [Fin.mk_one, PiLp.smul_apply, smul_eq_mul, quantileGrad_apply_one,
      meanLifetimeGrad_apply_one]; ring

private lemma measurable_quantileGrad (x₀ q : ℝ) : Measurable (quantileGrad x₀ q) := by
  rw [quantileGrad_eq_smul_meanLifetimeGrad]
  exact (measurable_meanLifetimeGrad x₀).const_smul (-Real.log (1 - q))

private lemma continuousAt_quantileGrad (x₀ q : ℝ) {θ : EuclideanSpace ℝ (Fin 2)}
    (hθ : 0 < θ 0) : ContinuousAt (quantileGrad x₀ q) θ := by
  rw [quantileGrad_eq_smul_meanLifetimeGrad]
  exact (continuousAt_meanLifetimeGrad x₀ hθ).const_smul (-Real.log (1 - q))

public section

section Asymptotics

variable {k L : ℕ} (plan : StepStressPlan k L) (hk : 2 ≤ k) (β x₀ : ℝ)
  {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
  {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
  {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0)
  {θ_hat : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin 2)}
  (hθ_meas : ∀ N, AEMeasurable (θ_hat N) (P N))
  {Z : Ω' → EuclideanSpace ℝ (Fin 2)}
  (hCLT : TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) • (θ_hat N ω - θ₀)) atTop Z P P')
  (hZ : HasLaw Z (multivariateGaussian 0 (asympCov plan β θ₀)) P')

include hk hθ₀ hθ_meas hCLT hZ

/-- **Asymptotic normality of plug-in reliability**: if $\sqrt{N}(\widehat{\boldsymbol{\theta}}_N -
\boldsymbol{\theta}_0)$ converges in distribution to $\mathcal{N}(\boldsymbol{0},
\boldsymbol{\Sigma}_\beta(\boldsymbol{\theta}_0))$ ($k \ge 2$, $\theta_{0,0} > 0$), then
$\sqrt{N}(R_0(t; \widehat{\boldsymbol{\theta}}_N) - R_0(t; \boldsymbol{\theta}_0))$ converges in
distribution to $\mathcal{N}(0, \sigma(R_0(t))^2)$. -/
theorem tendstoInDistribution_reliability (t : ℝ)
    {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {W : Ω'' → ℝ} (hW : HasLaw W (gaussianReal 0
      ⟨quadVar plan β θ₀ (reliabilityGrad x₀ t θ₀), quadVar_nonneg plan hk β hθ₀ _⟩) P'') :
    TendstoInDistribution
      (fun (N : ℕ) ω ↦ √(N : ℝ) * (reliability x₀ t (θ_hat N ω) - reliability x₀ t θ₀))
      atTop W P P'' :=
  tendstoInDistribution_smul_sub_gaussianReal_of_hasFDerivAt
    (asympCov_posDef plan hk β hθ₀).posSemidef
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) hCLT hZ
    (fun N ↦ (continuous_reliability x₀ t).measurable.comp_aemeasurable (hθ_meas N))
    (hasFDerivAt_reliability x₀ t hθ₀) ((nnreal_quadVar_eq plan hk β hθ₀ _).symm ▸ hW)

/-- **Asymptotic normality of plug-in lifetime quantiles**: if
$\sqrt{N}(\widehat{\boldsymbol{\theta}}_N - \boldsymbol{\theta}_0)$ converges in distribution to
$\mathcal{N}(\boldsymbol{0}, \boldsymbol{\Sigma}_\beta(\boldsymbol{\theta}_0))$ ($k \ge 2$,
$\theta_{0,0} > 0$), then $\sqrt{N}(Q_{1-q}(\widehat{\boldsymbol{\theta}}_N) -
Q_{1-q}(\boldsymbol{\theta}_0))$ converges in distribution to $\mathcal{N}(0, \sigma(Q_{1-q})^2)$.
-/
theorem tendstoInDistribution_lifetimeQuantile (q : ℝ)
    {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {W : Ω'' → ℝ} (hW : HasLaw W (gaussianReal 0
      ⟨quadVar plan β θ₀ (quantileGrad x₀ q θ₀), quadVar_nonneg plan hk β hθ₀ _⟩) P'') :
    TendstoInDistribution
      (fun (N : ℕ) ω ↦ √(N : ℝ) * (lifetimeQuantile x₀ q (θ_hat N ω) - lifetimeQuantile x₀ q θ₀))
      atTop W P P'' :=
  tendstoInDistribution_smul_sub_gaussianReal_of_hasFDerivAt
    (asympCov_posDef plan hk β hθ₀).posSemidef
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) hCLT hZ
    (fun N ↦ (measurable_lifetimeQuantile x₀ q).comp_aemeasurable (hθ_meas N))
    (hasFDerivAt_lifetimeQuantile x₀ q hθ₀) ((nnreal_quadVar_eq plan hk β hθ₀ _).symm ▸ hW)

/-- **Asymptotic normality of plug-in mean lifetime**: if
$\sqrt{N}(\widehat{\boldsymbol{\theta}}_N - \boldsymbol{\theta}_0)$ converges in distribution to
$\mathcal{N}(\boldsymbol{0}, \boldsymbol{\Sigma}_\beta(\boldsymbol{\theta}_0))$ ($k \ge 2$,
$\theta_{0,0} > 0$), then $\sqrt{N}(\mathrm{E}_T(\widehat{\boldsymbol{\theta}}_N) -
\mathrm{E}_T(\boldsymbol{\theta}_0))$ converges in distribution to
$\mathcal{N}(0, \sigma(\mathrm{E}_T)^2)$. -/
theorem tendstoInDistribution_meanLifetime
    {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {W : Ω'' → ℝ} (hW : HasLaw W (gaussianReal 0
      ⟨quadVar plan β θ₀ (meanLifetimeGrad x₀ θ₀), quadVar_nonneg plan hk β hθ₀ _⟩) P'') :
    TendstoInDistribution
      (fun (N : ℕ) ω ↦ √(N : ℝ) * (meanLifetime x₀ (θ_hat N ω) - meanLifetime x₀ θ₀))
      atTop W P P'' :=
  tendstoInDistribution_smul_sub_gaussianReal_of_hasFDerivAt
    (asympCov_posDef plan hk β hθ₀).posSemidef
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) hCLT hZ
    (fun N ↦ (measurable_meanLifetime x₀).comp_aemeasurable (hθ_meas N))
    (hasFDerivAt_meanLifetime x₀ hθ₀) ((nnreal_quadVar_eq plan hk β hθ₀ _).symm ▸ hW)

/-- Asymptotic coverage $1 - \alpha_{\mathrm{ci}}$ of `reliabilityDirectCI` for $t \neq 0$,
$k \ge 2$, $\theta_{0,0} > 0$, and $\alpha_{\mathrm{ci}} \in (0, 1)$. -/
theorem tendsto_coverage_reliabilityDirectCI {t α_ci : ℝ} (ht : t ≠ 0)
    (hα_ci : α_ci ∈ Set.Ioo 0 1) :
    Tendsto (fun N ↦ (P N).real {ω | reliability x₀ t θ₀ ∈
      reliabilityDirectCI plan β x₀ t α_ci N (θ_hat N ω)}) atTop (𝓝 (1 - α_ci)) :=
  tendsto_coverage_delta_symm plan hk β α_ci hα_ci hθ₀ hθ_meas hCLT hZ
    (continuous_reliability x₀ t).measurable (measurable_reliabilityGrad x₀ t)
    (continuousAt_reliabilityGrad x₀ t hθ₀) (hasFDerivAt_reliability x₀ t hθ₀)
    (reliabilityGrad_ne_zero hθ₀ ht)

/-- Asymptotic coverage $1 - \alpha_{\mathrm{ci}}$ of `quantileDirectCI` for $q \in (0, 1)$,
$k \ge 2$, $\theta_{0,0} > 0$, and $\alpha_{\mathrm{ci}} \in (0, 1)$. -/
theorem tendsto_coverage_quantileDirectCI {q α_ci : ℝ} (hq : q ∈ Set.Ioo 0 1)
    (hα_ci : α_ci ∈ Set.Ioo 0 1) :
    Tendsto (fun N ↦ (P N).real {ω | lifetimeQuantile x₀ q θ₀ ∈
      quantileDirectCI plan β x₀ q α_ci N (θ_hat N ω)}) atTop (𝓝 (1 - α_ci)) :=
  tendsto_coverage_delta_symm plan hk β α_ci hα_ci hθ₀ hθ_meas hCLT hZ
    (measurable_lifetimeQuantile x₀ q) (measurable_quantileGrad x₀ q)
    (continuousAt_quantileGrad x₀ q hθ₀) (hasFDerivAt_lifetimeQuantile x₀ q hθ₀)
    (quantileGrad_ne_zero hθ₀ hq)

/-- Asymptotic coverage $1 - \alpha_{\mathrm{ci}}$ of `meanLifetimeDirectCI` for $k \ge 2$,
$\theta_{0,0} > 0$, and $\alpha_{\mathrm{ci}} \in (0, 1)$. -/
theorem tendsto_coverage_meanLifetimeDirectCI {α_ci : ℝ} (hα_ci : α_ci ∈ Set.Ioo 0 1) :
    Tendsto (fun N ↦ (P N).real {ω | meanLifetime x₀ θ₀ ∈
      meanLifetimeDirectCI plan β x₀ α_ci N (θ_hat N ω)}) atTop (𝓝 (1 - α_ci)) :=
  tendsto_coverage_delta_symm plan hk β α_ci hα_ci hθ₀ hθ_meas hCLT hZ
    (measurable_meanLifetime x₀) (measurable_meanLifetimeGrad x₀)
    (continuousAt_meanLifetimeGrad x₀ hθ₀) (hasFDerivAt_meanLifetime x₀ hθ₀)
    (meanLifetimeGrad_ne_zero x₀ hθ₀)

/-- Asymptotic coverage $1 - \alpha_{\mathrm{ci}}$ of the logit-transformed confidence interval
`reliabilityLogitCI` for $t > 0$, $k \ge 2$, $\theta_{0,0} > 0$, and
$\alpha_{\mathrm{ci}} \in (0, 1)$. -/
theorem tendsto_coverage_reliabilityLogitCI {t α_ci : ℝ} (ht : 0 < t)
    (hα_ci : α_ci ∈ Set.Ioo 0 1) :
    Tendsto (fun N ↦ (P N).real {ω | reliability x₀ t θ₀ ∈
      reliabilityLogitCI plan β x₀ t α_ci N (θ_hat N ω)}) atTop (𝓝 (1 - α_ci)) := by
  let gradL : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun θ ↦ (reliability x₀ t θ * (1 - reliability x₀ t θ))⁻¹ • reliabilityGrad x₀ t θ
  have hR0_pos : 0 < reliability x₀ t θ₀ := reliability_pos x₀ t θ₀
  have hR0_lt : reliability x₀ t θ₀ < 1 := reliability_lt_one hθ₀ ht
  have hprod_pos : 0 < reliability x₀ t θ₀ * (1 - reliability x₀ t θ₀) :=
    mul_pos hR0_pos (sub_pos.mpr hR0_lt)
  have hg_meas : Measurable (logitReliability x₀ t) := by
    rw [funext (logitReliability_def x₀ t)]
    exact Real.measurable_log.comp ((continuous_reliability x₀ t).measurable.div
      (continuous_const.sub (continuous_reliability x₀ t)).measurable)
  have hgrad_meas : Measurable gradL :=
    (((continuous_reliability x₀ t).mul
      (continuous_const.sub (continuous_reliability x₀ t))).measurable.inv).smul
      (measurable_reliabilityGrad x₀ t)
  have hgrad_cont : ContinuousAt gradL θ₀ :=
    (((continuous_reliability x₀ t).mul
      (continuous_const.sub (continuous_reliability x₀ t))).continuousAt.inv₀
      hprod_pos.ne').smul (continuousAt_reliabilityGrad x₀ t hθ₀)
  have hg_fderiv : HasFDerivAt (logitReliability x₀ t) (innerSL ℝ (gradL θ₀)) θ₀ := by
    have hd := hasFDerivAt_reliability x₀ t hθ₀
    have heq : logitReliability x₀ t =ᶠ[𝓝 θ₀]
        fun θ ↦ Real.log (reliability x₀ t θ) - Real.log (1 - reliability x₀ t θ) := by
      have hopen : IsOpen {θ : EuclideanSpace ℝ (Fin 2) | 0 < θ 0} :=
        isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
      filter_upwards [hopen.mem_nhds hθ₀] with θ (hθ : 0 < θ 0)
      rw [logitReliability_def, Real.log_div (reliability_pos x₀ t θ).ne'
        (sub_pos.mpr (reliability_lt_one hθ ht)).ne']
    refine (((hd.log hR0_pos.ne').sub
      ((hd.const_sub 1).log (sub_pos.mpr hR0_lt).ne')).congr_of_eventuallyEq heq).congr_fderiv ?_
    ext v; simp only [gradL, smul_apply, sub_apply, neg_apply, innerSL_apply_apply,
      real_inner_smul_left, smul_eq_mul]
    field_simp [hR0_pos.ne', (sub_pos.mpr hR0_lt).ne']; ring
  have hsymm := tendsto_coverage_delta_symm plan hk β α_ci hα_ci hθ₀ hθ_meas hCLT hZ
    (g := logitReliability x₀ t) hg_meas (grad := gradL) hgrad_meas hgrad_cont hg_fderiv
    (smul_ne_zero (inv_ne_zero hprod_pos.ne') (reliabilityGrad_ne_zero hθ₀ ht.ne'))
  have hr : Tendsto (fun N : ℕ ↦ √(N : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hE : Tendsto (fun N ↦ (P N).real {ω | θ₀ 0 / 2 ≤ ‖θ_hat N ω - θ₀‖}) atTop (𝓝 0) :=
    tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul hr hCLT (half_pos hθ₀)
  refine tendsto_measureReal_of_eq_on_compl
    (E := fun N ↦ {ω | θ₀ 0 / 2 ≤ ‖θ_hat N ω - θ₀‖}) ?_ hE hsymm
  refine Eventually.of_forall fun N ω hω ↦ ?_
  have hω' : ‖θ_hat N ω - θ₀‖ < θ₀ 0 / 2 := not_le.mp hω
  have hcoord : |θ_hat N ω 0 - θ₀ 0| ≤ ‖θ_hat N ω - θ₀‖ := by
    simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (θ_hat N ω - θ₀) 0
  have hθ_pos : 0 < θ_hat N ω 0 := by linarith [(abs_lt.mp (lt_of_le_of_lt hcoord hω')).1]
  have hprod_hat : 0 < reliability x₀ t (θ_hat N ω) * (1 - reliability x₀ t (θ_hat N ω)) :=
    mul_pos (reliability_pos x₀ t (θ_hat N ω)) (sub_pos.mpr (reliability_lt_one hθ_pos ht))
  have hwidth : stdNormQuantile (1 - α_ci / 2) *
      √(quadVar plan β (θ_hat N ω) (gradL (θ_hat N ω))) / √(N : ℝ) =
      stdNormQuantile (1 - α_ci / 2) / √(N : ℝ) *
        (√(quadVar plan β (θ_hat N ω) (reliabilityGrad x₀ t (θ_hat N ω))) /
          (reliability x₀ t (θ_hat N ω) * (1 - reliability x₀ t (θ_hat N ω)))) := by
    dsimp only [gradL]
    rw [quadVar_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hprod_hat.le)]
    ring
  change reliability x₀ t θ₀ ∈ reliabilityLogitCI plan β x₀ t α_ci N (θ_hat N ω) ↔
    logitReliability x₀ t θ₀ ∈ Set.Icc _ _
  rw [reliability_mem_reliabilityLogitCI_iff plan β x₀ ht α_ci N hθ₀ hθ_pos, hwidth]

/-- Asymptotic coverage $1 - \alpha_{\mathrm{ci}}$ of the log-transformed quantile confidence
interval `quantileLogCI` for $q \in (0, 1)$, $k \ge 2$, $\theta_{0,0} > 0$, and
$\alpha_{\mathrm{ci}} \in (0, 1)$. -/
theorem tendsto_coverage_quantileLogCI {q α_ci : ℝ} (hq : q ∈ Set.Ioo 0 1)
    (hα_ci : α_ci ∈ Set.Ioo 0 1) :
    Tendsto (fun N ↦ (P N).real {ω | lifetimeQuantile x₀ q θ₀ ∈
      quantileLogCI plan β x₀ q α_ci N (θ_hat N ω)}) atTop (𝓝 (1 - α_ci)) :=
  tendsto_coverage_log_pos plan hk β α_ci hα_ci hθ₀ hθ_meas hCLT hZ
    (measurable_lifetimeQuantile x₀ q) (fun hθ ↦ lifetimeQuantile_pos hθ hq)
    (measurable_quantileGrad x₀ q) (continuousAt_quantileGrad x₀ q hθ₀)
    (hasFDerivAt_lifetimeQuantile x₀ q hθ₀) (quantileGrad_ne_zero hθ₀ hq)

/-- Asymptotic coverage $1 - \alpha_{\mathrm{ci}}$ of the log-transformed mean-lifetime confidence
interval `meanLifetimeLogCI` for $k \ge 2$, $\theta_{0,0} > 0$, and
$\alpha_{\mathrm{ci}} \in (0, 1)$. -/
theorem tendsto_coverage_meanLifetimeLogCI {α_ci : ℝ} (hα_ci : α_ci ∈ Set.Ioo 0 1) :
    Tendsto (fun N ↦ (P N).real {ω | meanLifetime x₀ θ₀ ∈
      meanLifetimeLogCI plan β x₀ α_ci N (θ_hat N ω)}) atTop (𝓝 (1 - α_ci)) :=
  tendsto_coverage_log_pos plan hk β α_ci hα_ci hθ₀ hθ_meas hCLT hZ
    (measurable_meanLifetime x₀) (fun hθ ↦ meanLifetime_pos x₀ hθ)
    (measurable_meanLifetimeGrad x₀) (continuousAt_meanLifetimeGrad x₀ hθ₀)
    (hasFDerivAt_meanLifetime x₀ hθ₀) (meanLifetimeGrad_ne_zero x₀ hθ₀)

end Asymptotics
end
end Papers.arxiv_2204_11560

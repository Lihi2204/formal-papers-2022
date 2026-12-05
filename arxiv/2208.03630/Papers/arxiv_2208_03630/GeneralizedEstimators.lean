module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul W. Vos, "Generalized Estimators,
   Slope, Efficiency, and Fisher Information Bounds", arXiv:2208.03630,
   https://arxiv.org/abs/2208.03630. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FisherInformation.LambdaInformation.Scalar
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2208_03630.Defs

import PaperLib.InformationTheory.FisherInformation.ExponentialFamily
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Probability.Moments.Tilted
import TauCeti.Probability.Distributions.Tilted

/-!
# Generalized Estimators, Continuum-of-Hypotheses Preorders, and Squared Slope

Formalization of Sections 2 and 3 of Paul W. Vos, *Generalized Estimators, Slope, Efficiency, and
Fisher Information Bounds*, developing continuum-of-hypotheses preorders on sample spaces, the
space $\mathcal{G}$ of generalized estimators, the fundamental estimating equation, parameter
invariance on $M$, positive continuous-multiplier equivalence, variance standardization, induced
point estimators, the subspace $\mathcal{H}$ arising from point estimators, the squared slope
$\Lambda(g)$ with its reparametrization tensor laws, and concrete instantiations on the Gaussian
location family.

## Main declarations

- `Papers.arxiv_2208_03630.stdStat_preserves_preorder`,
  `Papers.arxiv_2208_03630.integral_stdStat`,
  `Papers.arxiv_2208_03630.variance_stdStat`,
  `Papers.arxiv_2208_03630.testPreorder_neg_iff`: zero-mean unit-variance standardization
  properties and preorder reversal under negation.
- `Papers.arxiv_2208_03630.neg_mem_isGenEstimator_eq_zero`,
  `Papers.arxiv_2208_03630.not_neg_mem_isGenEstimator_of_pos_lambda`,
  `Papers.arxiv_2208_03630.fundamentalEq_of_hasScoreAt`,
  `Papers.arxiv_2208_03630.fundamentalEq_of_density`,
  `Papers.arxiv_2208_03630.score_isGenEstimator`: generalized estimators $\mathcal{G}$,
  antisymmetry exclusion for $-g$, the fundamental identity $-\mathbb{E}[g'] = \mathbb{E}[g \ell']
  = \mathrm{Cov}(g, \ell')$, and membership of the score function.
- `Papers.arxiv_2208_03630.map_coordRep_eq_of_charts`,
  `Papers.arxiv_2208_03630.measure_tail_congr_of_genEquiv`,
  `Papers.arxiv_2208_03630.stdGenEstimator_eq_stdStat`,
  `Papers.arxiv_2208_03630.stdScore_mem_genEquiv`,
  `Papers.arxiv_2208_03630.IsGenEstimator.stdGenEstimator`,
  `Papers.arxiv_2208_03630.isInducedPointEstimate_congr_of_genEquiv`: chart invariance,
  equivalence $\sim$, tail-area congruence, standardized generalized estimators $\bar{g}$ and
  score $\hat{s}$, closure of $\mathcal{G}$ under standardization, and induced point estimates.
- `Papers.arxiv_2208_03630.deriv_pointToGen_of_unbiased`,
  `Papers.arxiv_2208_03630.pointToGen_isGenEstimator`,
  `Papers.arxiv_2208_03630.pointToGen_isGenEstimator_of_unbiased`,
  `Papers.arxiv_2208_03630.genEstimatorLambda_pointToGen_of_unbiased`,
  `Papers.arxiv_2208_03630.pointEstimator_sq_bias_of_unbiased`: embedding of point estimators into
  $\mathcal{H} \subset \mathcal{G}$ via `InformationTheory.centeredTestStat`, slope $-1$ and
  positive $\Lambda$ for unbiased point estimators, and strict bias of squared unbiased point
  estimators.
- `Papers.arxiv_2208_03630.genEstimatorLambda_eq_sq_integral_deriv_stdGenEstimator`,
  `Papers.arxiv_2208_03630.genEstimatorLambda_congr_of_genEquiv`,
  `Papers.arxiv_2208_03630.genEstimatorLambda_reparam_tensor`,
  `Papers.arxiv_2208_03630.pointEstimatorLambda_reparam_tensor`,
  `Papers.arxiv_2208_03630.integral_deriv_score_eq_neg_fisherInfo`,
  `Papers.arxiv_2208_03630.integral_deriv_stdScore_eq_neg_sqrt_fisherInfo`,
  `Papers.arxiv_2208_03630.abs_integral_deriv_stdScore_eq_sqrt_fisherInfo`: squared slope
  $\Lambda(g)$ and $\Lambda(u)$, tensor transformation laws, and mean slopes of the score and
  standardized score.
- `Papers.arxiv_2208_03630.gaussianLocationChart`,
  `Papers.arxiv_2208_03630.gaussianLocation_isGenEstimator`,
  `Papers.arxiv_2208_03630.gaussianLocation_isGenEstimator_via_score`,
  `Papers.arxiv_2208_03630.gaussianLocation_pointToGen_id_isGenEstimator`,
  `Papers.arxiv_2208_03630.gaussianLocation_linearReparam_tensor`,
  `Papers.arxiv_2208_03630.gaussianLocation_not_neg_mem_isGenEstimator`,
  `Papers.arxiv_2208_03630.gaussianLocation_tail_congr`,
  `Papers.arxiv_2208_03630.gaussianLocation_pointToGen_id_unbiased_pos`: unconditional
  instantiations on `ProbabilityTheory.gaussianReal θ 1`.
-/

public section

namespace Papers.arxiv_2208_03630

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

section StatisticalModelAndPreorder

/-- Standardizing a statistic with positive variance preserves the induced sample-space preorder. -/
theorem stdStat_preserves_preorder {𝒴 : Type*} [MeasurableSpace 𝒴] (μ : Measure 𝒴)
    (T : 𝒴 → ℝ) (hvar : 0 < variance T μ) (y₁ y₂ : 𝒴) :
    (testPreorder (stdStat μ T)).le y₁ y₂ ↔ (testPreorder T).le y₁ y₂ := by
  have hinv : 0 < (√(variance T μ))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hvar)
  have heq : stdStat μ T =
      fun y ↦ (√(variance T μ))⁻¹ * T y + -(∫ z, T z ∂μ) / √(variance T μ) := by
    ext y; rw [stdStat_apply]; ring
  rw [heq]
  exact testPreorder_affine_iff T hinv _ y₁ y₂

/-- A standardized statistic has mean zero under a probability measure. -/
theorem integral_stdStat {𝒴 : Type*} [MeasurableSpace 𝒴] (μ : Measure 𝒴)
    [IsProbabilityMeasure μ] {T : 𝒴 → ℝ} (hT : Integrable T μ) :
    ∫ y, stdStat μ T y ∂μ = 0 := by
  simp_rw [stdStat_apply]
  rw [integral_div, integral_sub hT (integrable_const _), integral_const,
    probReal_univ, one_smul, sub_self, zero_div]

/-- A standardized statistic with positive variance has unit variance under a probability
measure. -/
theorem variance_stdStat {𝒴 : Type*} [MeasurableSpace 𝒴] (μ : Measure 𝒴)
    [IsProbabilityMeasure μ] {T : 𝒴 → ℝ} (hT : AEStronglyMeasurable T μ)
    (hvar : 0 < variance T μ) :
    variance (stdStat μ T) μ = 1 := by
  have heq : stdStat μ T = fun y ↦ (√(variance T μ))⁻¹ * (T y - ∫ z, T z ∂μ) := by
    ext y; rw [stdStat_apply]; ring
  rw [heq, variance_const_mul, variance_sub_const hT, inv_pow, Real.sq_sqrt hvar.le,
    inv_mul_cancel₀ hvar.ne']

/-- Negating a test statistic $T \mapsto -T$ reverses the induced sample-space preorder on `𝒴`. -/
theorem testPreorder_neg_iff {𝒴 : Type*} (T : 𝒴 → ℝ) (y₁ y₂ : 𝒴) :
    (testPreorder (fun y ↦ -T y)).le y₁ y₂ ↔ (testPreorder T).le y₂ y₁ := by
  simp only [testPreorder_le_iff, neg_le_neg_iff]

/-- Negating a test statistic $T \mapsto -T$ reverses strict comparisons in `testPreorder`. -/
theorem testPreorder_neg_lt_iff {𝒴 : Type*} (T : 𝒴 → ℝ) (y₁ y₂ : 𝒴) :
    (testPreorder (fun y ↦ -T y)).lt y₁ y₂ ↔ (testPreorder T).lt y₂ y₁ := by
  simp only [testPreorder_lt_iff, neg_lt_neg_iff]

end StatisticalModelAndPreorder

section GeneralizedEstimators

/-- If both `g` and `-g` belong to the generalized estimator space $\mathcal{G}$, then their
score inner product and squared slope $\Lambda(g)$ vanish identically on $\Theta$. -/
theorem neg_mem_isGenEstimator_eq_zero {𝒴 : Type*} [MeasurableSpace 𝒴]
    {P : ℝ → Measure 𝒴} {Θ : Set ℝ} {score g : ℝ → 𝒴 → ℝ}
    (hg : IsGenEstimator P Θ score g)
    (hneg : IsGenEstimator P Θ score (fun θ y ↦ -g θ y)) :
    ∀ θ ∈ Θ, ∫ y, g θ y * score θ y ∂(P θ) = 0 ∧
      InformationTheory.genEstimatorLambda P g θ = 0 := by
  intro θ hθ
  have hpos : 0 ≤ ∫ y, g θ y * score θ y ∂(P θ) := hg.integral_mul_score_nonneg hθ
  have hneg_ge : 0 ≤ ∫ y, (-g θ y) * score θ y ∂(P θ) := hneg.integral_mul_score_nonneg hθ
  have hneg_eq : ∫ y, (-g θ y) * score θ y ∂(P θ) = -∫ y, g θ y * score θ y ∂(P θ) := by
    simp_rw [neg_mul, integral_neg]
  have hinner : ∫ y, g θ y * score θ y ∂(P θ) = 0 := by linarith
  refine ⟨hinner, ?_⟩
  have hderiv : ∫ y, deriv (fun s ↦ g s y) θ ∂(P θ) = 0 := by
    have hfund := hg.fundamental_eq hθ
    linarith
  rw [InformationTheory.genEstimatorLambda_def, hderiv]
  simp

/-- If $g \in \mathcal{G}$ has strictly positive squared slope $\Lambda(g)(\theta) > 0$ at
some $\theta \in \Theta$, then $-g$ does not belong to $\mathcal{G}$. -/
theorem not_neg_mem_isGenEstimator_of_pos_lambda {𝒴 : Type*} [MeasurableSpace 𝒴]
    {P : ℝ → Measure 𝒴} {Θ : Set ℝ} {score g : ℝ → 𝒴 → ℝ}
    (hg : IsGenEstimator P Θ score g) {θ : ℝ} (hθ : θ ∈ Θ)
    (hlam : 0 < InformationTheory.genEstimatorLambda P g θ) :
    ¬ IsGenEstimator P Θ score (fun θ y ↦ -g θ y) := by
  intro hneg
  have hzero := (neg_mem_isGenEstimator_eq_zero hg hneg θ hθ).2
  linarith

/-- Fundamental equation of generalized estimation under quadratic-mean score regularity
`InformationTheory.HasScoreAt P θ u`: $-\mathbb{E}_\theta[g'(\theta)] = \mathbb{E}_\theta[g(\theta)
u] = \mathrm{Cov}_{P_\theta}(g(\theta), u)$. -/
theorem fundamentalEq_of_hasScoreAt {𝒴 : Type*} [MeasurableSpace 𝒴]
    {P : ℝ → Measure 𝒴} {θ : ℝ} {u : Lp ℝ 2 (P θ)}
    (hP : InformationTheory.HasScoreAt P θ u)
    {g : ℝ → 𝒴 → ℝ} {g' : 𝒴 → ℝ}
    (hgθ_meas : Measurable (g θ)) (hgθ_lp : ∀ᶠ s in 𝓝 θ, MemLp (g θ) 2 (P s))
    (hgθ_cont : ContinuousAt (fun s ↦ ∫ y, g θ y ^ 2 ∂(P s)) θ)
    (hg'_meas : Measurable g') (hg'_lp : ∀ᶠ s in 𝓝 θ, MemLp g' 2 (P s))
    (hg'_cont : ContinuousAt (fun s ↦ ∫ y, g' y ^ 2 ∂(P s)) θ)
    (hg_lp : ∀ᶠ s in 𝓝 θ, MemLp (g s) 2 (P s))
    (hg_rem : Filter.Tendsto (fun h : ℝ ↦
      h⁻¹ ^ 2 * ∫ y, (g (θ + h) y - g θ y - h * g' y) ^ 2 ∂(P (θ + h)))
      (𝓝[≠] 0) (𝓝 0))
    (hg_mean : ∀ᶠ s in 𝓝 θ, ∫ y, g s y ∂(P s) = 0)
    (hg_deriv : ∀ᵐ y ∂(P θ), HasDerivAt (fun s ↦ g s y) (g' y) θ) :
    -∫ y, deriv (fun s ↦ g s y) θ ∂(P θ) = ∫ y, g θ y * u y ∂(P θ) ∧
      ∫ y, g θ y * u y ∂(P θ) = cov[g θ, u; P θ] := by
  have h1 := hP.integral_deriv_ae_eq_neg_covariance hgθ_meas hgθ_lp hgθ_cont
    hg'_meas hg'_lp hg'_cont hg_lp hg_rem hg_mean hg_deriv
  have h2 := hP.integral_mul_score_eq_covariance hgθ_lp.self_of_nhds
  exact ⟨by linarith, h2⟩

/-- Fundamental equation of generalized estimation for smooth positive densities `p` via
dominated differentiation under the integral sign. -/
theorem fundamentalEq_of_density {𝒴 : Type*} [MeasurableSpace 𝒴]
    {μ : Measure 𝒴} {p p' g g' : ℝ → 𝒴 → ℝ} {θ₀ : ℝ} {U : Set ℝ}
    (hU : U ∈ 𝓝 θ₀)
    (hp_pos : ∀ y, 0 < p θ₀ y)
    (hp_diff : ∀ y, ∀ s ∈ U, HasDerivAt (fun t ↦ p t y) (p' s y) s)
    (hg_diff : ∀ y, ∀ s ∈ U, HasDerivAt (fun t ↦ g t y) (g' s y) s)
    (hgp_meas : ∀ᶠ s in 𝓝 θ₀, AEStronglyMeasurable (fun y ↦ g s y * p s y) μ)
    (hgp_int : Integrable (fun y ↦ g θ₀ y * p θ₀ y) μ)
    (hg'p_meas : AEStronglyMeasurable (fun y ↦ g' θ₀ y * p θ₀ y) μ)
    (hgp'_meas : AEStronglyMeasurable (fun y ↦ g θ₀ y * p' θ₀ y) μ)
    (hg'p_int : Integrable (fun y ↦ g' θ₀ y * p θ₀ y) μ)
    {bound : 𝒴 → ℝ} (hbound_int : Integrable bound μ)
    (hbound : ∀ᵐ y ∂μ, ∀ s ∈ U, |g' s y * p s y + g s y * p' s y| ≤ bound y)
    (hmean : ∀ᶠ s in 𝓝 θ₀, ∫ y, g s y * p s y ∂μ = 0) :
    -∫ y, g' θ₀ y * p θ₀ y ∂μ =
      ∫ y, g θ₀ y * deriv (fun s ↦ Real.log (p s y)) θ₀ * p θ₀ y ∂μ := by
  have hderiv_prod : ∀ᵐ y ∂μ, ∀ s ∈ U,
      HasDerivAt (fun t ↦ g t y * p t y) (g' s y * p s y + g s y * p' s y) s :=
    ae_of_all _ fun y s hs ↦ (hg_diff y s hs).mul (hp_diff y s hs)
  have hbound_norm : ∀ᵐ y ∂μ, ∀ s ∈ U, ‖g' s y * p s y + g s y * p' s y‖ ≤ bound y :=
    hbound.mono fun y hy s hs ↦ (Real.norm_eq_abs _).trans_le (hy s hs)
  obtain ⟨hsum_int, hderiv_int⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hU
    hgp_meas hgp_int (hg'p_meas.add hgp'_meas) hbound_norm hbound_int hderiv_prod
  have hgp'_int : Integrable (fun y ↦ g θ₀ y * p' θ₀ y) μ :=
    (hsum_int.sub hg'p_int).congr (ae_of_all _ fun y ↦ by rw [Pi.sub_apply]; ring)
  have hderiv_zero : HasDerivAt (fun s ↦ ∫ y, g s y * p s y ∂μ) 0 θ₀ :=
    (hasDerivAt_const θ₀ (0 : ℝ)).congr_of_eventuallyEq hmean
  have hsum_zero : ∫ y, (g' θ₀ y * p θ₀ y + g θ₀ y * p' θ₀ y) ∂μ = 0 :=
    hderiv_int.unique hderiv_zero
  rw [integral_add hg'p_int hgp'_int] at hsum_zero
  have hneg : -∫ y, g' θ₀ y * p θ₀ y ∂μ = ∫ y, g θ₀ y * p' θ₀ y ∂μ := by linarith
  rw [hneg]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  have hlog : HasDerivAt (fun s ↦ Real.log (p s y)) (p' θ₀ y / p θ₀ y) θ₀ :=
    (hp_diff y θ₀ (mem_of_mem_nhds hU)).log (hp_pos y).ne'
  rw [hlog.deriv, mul_assoc, div_mul_cancel₀ _ (hp_pos y).ne']

/-- Under standard quadratic-mean and $L^2$-remainder score regularity on an open set $\Theta$,
the score function itself belongs to $\mathcal{G}$. -/
theorem score_isGenEstimator {𝒴 : Type*} [MeasurableSpace 𝒴]
    {P : ℝ → Measure 𝒴} {Θ : Set ℝ} (hΘ : IsOpen Θ) {score : ℝ → 𝒴 → ℝ}
    (u : ∀ θ, Lp ℝ 2 (P θ))
    (hP : ∀ θ ∈ Θ, InformationTheory.HasScoreAt P θ (u θ))
    (hscore_meas : ∀ θ ∈ Θ, Measurable (score θ))
    (hscore_ae : ∀ θ ∈ Θ, (score θ : 𝒴 → ℝ) =ᵐ[P θ] u θ)
    (hscore_diff : ∀ y, DifferentiableOn ℝ (fun θ ↦ score θ y) Θ)
    (score' : ℝ → 𝒴 → ℝ)
    (hscore'_meas : ∀ θ ∈ Θ, Measurable (score' θ))
    (hscore'_lp : ∀ θ ∈ Θ, ∀ᶠ s in 𝓝 θ, MemLp (score' θ) 2 (P s))
    (hscore'_cont : ∀ θ ∈ Θ, ContinuousAt (fun s ↦ ∫ y, score' θ y ^ 2 ∂(P s)) θ)
    (hscoreθ_lp : ∀ θ ∈ Θ, ∀ᶠ s in 𝓝 θ, MemLp (score θ) 2 (P s))
    (hscore_lp : ∀ θ ∈ Θ, ∀ᶠ s in 𝓝 θ, MemLp (score s) 2 (P s))
    (hscore_cont : ∀ θ ∈ Θ, ContinuousAt (fun s ↦ ∫ y, score θ y ^ 2 ∂(P s)) θ)
    (hscore_rem : ∀ θ ∈ Θ, Filter.Tendsto (fun h : ℝ ↦
      h⁻¹ ^ 2 * ∫ y, (score (θ + h) y - score θ y - h * score' θ y) ^ 2 ∂(P (θ + h)))
      (𝓝[≠] 0) (𝓝 0))
    (hscore_deriv : ∀ θ ∈ Θ, ∀ᵐ y ∂(P θ), HasDerivAt (fun s ↦ score s y) (score' θ y) θ) :
    IsGenEstimator P Θ score score := by
  have hmean : ∀ θ ∈ Θ, ∫ y, score θ y ∂(P θ) = 0 := fun θ hθ ↦ by
    rw [integral_congr_ae (hscore_ae θ hθ), (hP θ hθ).integral_eq_zero]
  rw [isGenEstimator_iff]
  refine ⟨hscore_meas, hmean, ?_, hscore_diff, ?_, ?_⟩
  · intro θ hθ
    exact (Lp.memLp (u θ)).ae_eq (hscore_ae θ hθ).symm
  · intro θ hθ
    have hmean_ev : ∀ᶠ s in 𝓝 θ, ∫ y, score s y ∂(P s) = 0 :=
      eventually_of_mem (hΘ.mem_nhds hθ) hmean
    obtain ⟨hfund, _⟩ := fundamentalEq_of_hasScoreAt (hP θ hθ) (hscore_meas θ hθ)
      (hscoreθ_lp θ hθ) (hscore_cont θ hθ) (hscore'_meas θ hθ) (hscore'_lp θ hθ)
      (hscore'_cont θ hθ) (hscore_lp θ hθ) (hscore_rem θ hθ) hmean_ev (hscore_deriv θ hθ)
    rw [hfund]
    exact integral_congr_ae ((hscore_ae θ hθ).mono fun y hy ↦ by dsimp only; rw [hy])
  · intro θ _
    exact integral_nonneg fun y ↦ mul_self_nonneg (score θ y)

/-- Parameter invariance of generalized estimator distributions: for any two charts `C₁` and `C₂`
agreeing at `m₀ : M`, the sampling distributions of `coordRep C₁ gM (C₁.coord m₀)` and
`coordRep C₂ gM (C₂.coord m₀)` coincide. -/
theorem map_coordRep_eq_of_charts {M 𝒴 : Type*} [MeasurableSpace 𝒴]
    (C₁ C₂ : StatModelChart M 𝒴) (gM : M → 𝒴 → ℝ) (m₀ : M)
    (hmodel : C₁.model m₀ = C₂.model m₀) :
    (C₁.paramMeasure (C₁.coord m₀)).map (coordRep C₁ gM (C₁.coord m₀)) =
      (C₂.paramMeasure (C₂.coord m₀)).map (coordRep C₂ gM (C₂.coord m₀)) := by
  rw [C₁.paramMeasure_coord, C₂.paramMeasure_coord, hmodel]
  congr 1
  ext y
  rw [coordRep_eq_at_point, coordRep_eq_at_point]

/-- Reflexivity of `GenEquiv`. -/
theorem genEquiv_refl {𝒴 : Type*} (Θ : Set ℝ) (g : ℝ → 𝒴 → ℝ) :
    GenEquiv Θ g g := by
  rw [genEquiv_iff]
  exact ⟨fun _ ↦ 1, continuousOn_const, fun _ _ ↦ zero_lt_one, fun _ _ y ↦ (one_mul (g _ y)).symm⟩

/-- Symmetry of `GenEquiv`. -/
theorem genEquiv_symm {𝒴 : Type*} {Θ : Set ℝ} {g₁ g₂ : ℝ → 𝒴 → ℝ}
    (h : GenEquiv Θ g₁ g₂) : GenEquiv Θ g₂ g₁ := by
  rw [genEquiv_iff] at h ⊢
  obtain ⟨k, hk_cont, hk_pos, hk_eq⟩ := h
  refine ⟨fun θ ↦ (k θ)⁻¹, hk_cont.inv₀ fun θ hθ ↦ (hk_pos θ hθ).ne',
    fun θ hθ ↦ inv_pos.mpr (hk_pos θ hθ), fun θ hθ y ↦ ?_⟩
  rw [hk_eq θ hθ y, inv_mul_cancel_left₀ (hk_pos θ hθ).ne']

/-- Transitivity of `GenEquiv`. -/
theorem genEquiv_trans {𝒴 : Type*} {Θ : Set ℝ} {g₁ g₂ g₃ : ℝ → 𝒴 → ℝ}
    (h₁₂ : GenEquiv Θ g₁ g₂) (h₂₃ : GenEquiv Θ g₂ g₃) : GenEquiv Θ g₁ g₃ := by
  rw [genEquiv_iff] at h₁₂ h₂₃ ⊢
  obtain ⟨k₁, h1c, h1p, h1e⟩ := h₁₂
  obtain ⟨k₂, h2c, h2p, h2e⟩ := h₂₃
  refine ⟨fun θ ↦ k₁ θ * k₂ θ, h1c.mul h2c, fun θ hθ ↦ mul_pos (h1p θ hθ) (h2p θ hθ),
    fun θ hθ y ↦ ?_⟩
  rw [h1e θ hθ y, h2e θ hθ y, mul_assoc]

/-- `GenEquiv Θ` is an equivalence relation on `ℝ → 𝒴 → ℝ`. -/
theorem genEquiv_equivalence {𝒴 : Type*} (Θ : Set ℝ) :
    Equivalence (GenEquiv (𝒴 := 𝒴) Θ) :=
  ⟨genEquiv_refl Θ, genEquiv_symm, genEquiv_trans⟩

/-- Equivalent generalized estimators induce identical sample-space preorders at every
$\theta \in \Theta$. -/
theorem genEquiv_preorder_iff {𝒴 : Type*} {Θ : Set ℝ} {g₁ g₂ : ℝ → 𝒴 → ℝ}
    (h : GenEquiv Θ g₁ g₂) {θ : ℝ} (hθ : θ ∈ Θ) (y₁ y₂ : 𝒴) :
    (testPreorder (g₁ θ)).le y₁ y₂ ↔ (testPreorder (g₂ θ)).le y₁ y₂ := by
  rw [genEquiv_iff] at h
  obtain ⟨k, _, hk_pos, hk_eq⟩ := h
  simp only [testPreorder_le_iff, hk_eq θ hθ y₁, hk_eq θ hθ y₂,
    mul_le_mul_iff_right₀ (hk_pos θ hθ)]

/-- Equivalent generalized estimators $g_1 \sim g_2$ assign identical probabilities at every
$\theta \in \Theta$ to the lower, upper, and two-sided tail events generated by any sample
$y_0 \in \mathcal{Y}$. -/
theorem measure_tail_congr_of_genEquiv {𝒴 : Type*} [MeasurableSpace 𝒴]
    {P : ℝ → Measure 𝒴} {Θ : Set ℝ} {g₁ g₂ : ℝ → 𝒴 → ℝ}
    (h : GenEquiv Θ g₁ g₂) {θ : ℝ} (hθ : θ ∈ Θ) (y₀ : 𝒴) :
    P θ {y | g₁ θ y ≤ g₁ θ y₀} = P θ {y | g₂ θ y ≤ g₂ θ y₀} ∧
      P θ {y | g₁ θ y₀ ≤ g₁ θ y} = P θ {y | g₂ θ y₀ ≤ g₂ θ y} ∧
      P θ {y | |g₁ θ y₀| ≤ |g₁ θ y|} = P θ {y | |g₂ θ y₀| ≤ |g₂ θ y|} := by
  rw [genEquiv_iff] at h
  obtain ⟨k, _, hk_pos, hk_eq⟩ := h
  have hkθ : 0 < k θ := hk_pos θ hθ
  have hlo : {y | g₁ θ y ≤ g₁ θ y₀} = {y | g₂ θ y ≤ g₂ θ y₀} := by
    ext y
    simp only [Set.mem_ofPred_eq, hk_eq θ hθ y, hk_eq θ hθ y₀, mul_le_mul_iff_right₀ hkθ]
  have hhi : {y | g₁ θ y₀ ≤ g₁ θ y} = {y | g₂ θ y₀ ≤ g₂ θ y} := by
    ext y
    simp only [Set.mem_ofPred_eq, hk_eq θ hθ y, hk_eq θ hθ y₀, mul_le_mul_iff_right₀ hkθ]
  have htwo : {y | |g₁ θ y₀| ≤ |g₁ θ y|} = {y | |g₂ θ y₀| ≤ |g₂ θ y|} := by
    ext y
    simp only [Set.mem_ofPred_eq, hk_eq θ hθ y, hk_eq θ hθ y₀, abs_mul, abs_of_pos hkθ,
      mul_le_mul_iff_right₀ hkθ]
  exact ⟨congrArg (P θ) hlo, congrArg (P θ) hhi, congrArg (P θ) htwo⟩

/-- Strict-inequality counterpart of `measure_tail_congr_of_genEquiv` for equivalent
generalized estimators $g_1 \sim g_2$. -/
theorem measure_tail_lt_congr_of_genEquiv {𝒴 : Type*} [MeasurableSpace 𝒴]
    {P : ℝ → Measure 𝒴} {Θ : Set ℝ} {g₁ g₂ : ℝ → 𝒴 → ℝ}
    (h : GenEquiv Θ g₁ g₂) {θ : ℝ} (hθ : θ ∈ Θ) (y₀ : 𝒴) :
    P θ {y | g₁ θ y < g₁ θ y₀} = P θ {y | g₂ θ y < g₂ θ y₀} ∧
      P θ {y | g₁ θ y₀ < g₁ θ y} = P θ {y | g₂ θ y₀ < g₂ θ y} ∧
      P θ {y | |g₁ θ y₀| < |g₁ θ y|} = P θ {y | |g₂ θ y₀| < |g₂ θ y|} := by
  rw [genEquiv_iff] at h
  obtain ⟨k, _, hk_pos, hk_eq⟩ := h
  have hkθ : 0 < k θ := hk_pos θ hθ
  have hlo : {y | g₁ θ y < g₁ θ y₀} = {y | g₂ θ y < g₂ θ y₀} := by
    ext y
    simp only [Set.mem_ofPred_eq, hk_eq θ hθ y, hk_eq θ hθ y₀, mul_lt_mul_iff_right₀ hkθ]
  have hhi : {y | g₁ θ y₀ < g₁ θ y} = {y | g₂ θ y₀ < g₂ θ y} := by
    ext y
    simp only [Set.mem_ofPred_eq, hk_eq θ hθ y, hk_eq θ hθ y₀, mul_lt_mul_iff_right₀ hkθ]
  have htwo : {y | |g₁ θ y₀| < |g₁ θ y|} = {y | |g₂ θ y₀| < |g₂ θ y|} := by
    ext y
    simp only [Set.mem_ofPred_eq, hk_eq θ hθ y, hk_eq θ hθ y₀, abs_mul, abs_of_pos hkθ,
      mul_lt_mul_iff_right₀ hkθ]
  exact ⟨congrArg (P θ) hlo, congrArg (P θ) hhi, congrArg (P θ) htwo⟩

/-- When `g θ` has zero expectation under `P θ`, the standardized generalized estimator
`stdGenEstimator P g θ` coincides pointwise with the standardized statistic `stdStat (P θ)
  (g θ)`. -/
theorem stdGenEstimator_eq_stdStat {𝒴 : Type*} [MeasurableSpace 𝒴]
    {P : ℝ → Measure 𝒴} {g : ℝ → 𝒴 → ℝ} {θ : ℝ}
    (hmean : ∫ y, g θ y ∂(P θ) = 0) (y : 𝒴) :
    stdGenEstimator P g θ y = stdStat (P θ) (g θ) y := by
  rw [stdGenEstimator_apply, stdStat_apply, hmean, sub_zero]

/-- The standardized generalized estimator $\bar{g}$ has zero mean whenever $g$ has zero mean. -/
theorem integral_stdGenEstimator {𝒴 : Type*} [MeasurableSpace 𝒴]
    {P : ℝ → Measure 𝒴} {g : ℝ → 𝒴 → ℝ} {θ : ℝ}
    (hmean : ∫ y, g θ y ∂(P θ) = 0) :
    ∫ y, stdGenEstimator P g θ y ∂(P θ) = 0 := by
  simp_rw [stdGenEstimator_apply]
  rw [integral_div, hmean, zero_div]

/-- The standardized generalized estimator $\bar{g}$ has unit variance whenever
$\mathrm{Var}_{P_\theta}(g(\theta)) > 0$. -/
theorem variance_stdGenEstimator {𝒴 : Type*} [MeasurableSpace 𝒴]
    {P : ℝ → Measure 𝒴} {g : ℝ → 𝒴 → ℝ} {θ : ℝ}
    (hvar : 0 < variance (g θ) (P θ)) :
    variance (stdGenEstimator P g θ) (P θ) = 1 := by
  have heq : stdGenEstimator P g θ = fun y ↦ (√(variance (g θ) (P θ)))⁻¹ * g θ y := by
    ext y; rw [stdGenEstimator_apply]; ring
  rw [heq, variance_const_mul, inv_pow, Real.sq_sqrt hvar.le, inv_mul_cancel₀ hvar.ne']

/-- When $s \mapsto \mathrm{Var}_{P_s}(g(s))$ is continuous and strictly positive on $\Theta$,
$\bar{g}$ belongs to the equivalence class $[g]$. -/
theorem genEquiv_stdGenEstimator {𝒴 : Type*} [MeasurableSpace 𝒴]
    {P : ℝ → Measure 𝒴} {Θ : Set ℝ} {g : ℝ → 𝒴 → ℝ}
    (hvar_cont : ContinuousOn (fun θ ↦ variance (g θ) (P θ)) Θ)
    (hvar_pos : ∀ θ ∈ Θ, 0 < variance (g θ) (P θ)) :
    GenEquiv Θ (stdGenEstimator P g) g := by
  rw [genEquiv_iff]
  refine ⟨fun θ ↦ (√(variance (g θ) (P θ)))⁻¹, ?_, ?_, fun θ _ y ↦ ?_⟩
  · exact hvar_cont.sqrt.inv₀ fun θ hθ ↦ (Real.sqrt_pos.mpr (hvar_pos θ hθ)).ne'
  · exact fun θ hθ ↦ inv_pos.mpr (Real.sqrt_pos.mpr (hvar_pos θ hθ))
  · rw [stdGenEstimator_apply]; ring

/-- When $s \mapsto \mathrm{Var}_{P_s}(\mathrm{score}(s))$ is continuous and strictly positive on
$\Theta$, the standardized score $\hat{s} = \ell' / \sqrt{V(\ell')}$ belongs to the equivalence
class $[\ell']$. -/
theorem stdScore_mem_genEquiv {𝒴 : Type*} [MeasurableSpace 𝒴]
    {P : ℝ → Measure 𝒴} {Θ : Set ℝ} {score : ℝ → 𝒴 → ℝ}
    (hvar_cont : ContinuousOn (fun θ ↦ variance (score θ) (P θ)) Θ)
    (hvar_pos : ∀ θ ∈ Θ, 0 < variance (score θ) (P θ)) :
    GenEquiv Θ (stdGenEstimator P score) score :=
  genEquiv_stdGenEstimator hvar_cont hvar_pos

private lemma integral_deriv_stdGenEstimator_eq_div_sqrt_variance
    {𝒴 : Type*} [MeasurableSpace 𝒴] {P : ℝ → Measure 𝒴} {g : ℝ → 𝒴 → ℝ} {θ : ℝ}
    (hmean : ∫ y, g θ y ∂(P θ) = 0)
    (hg_int : Integrable (g θ) (P θ))
    (hg_diff : ∀ y, DifferentiableAt ℝ (fun s ↦ g s y) θ)
    (hg'_int : Integrable (fun y ↦ deriv (fun s ↦ g s y) θ) (P θ))
    (hvar_pos : 0 < variance (g θ) (P θ))
    (hvar_diff : DifferentiableAt ℝ (fun s ↦ variance (g s) (P s)) θ) :
    ∫ y, deriv (fun s ↦ stdGenEstimator P g s y) θ ∂(P θ) =
      (∫ y, deriv (fun s ↦ g s y) θ ∂(P θ)) / √(variance (g θ) (P θ)) := by
  let v : ℝ → ℝ := fun s ↦ variance (g s) (P s)
  have hv_has : HasDerivAt v (deriv v θ) θ := hvar_diff.hasDerivAt
  have hsqrt_pos : 0 < √(v θ) := Real.sqrt_pos.mpr hvar_pos
  have hsqrt_has : HasDerivAt (fun s ↦ √(v s)) (1 / (2 * √(v θ)) * deriv v θ) θ :=
    (Real.hasDerivAt_sqrt hvar_pos.ne').comp θ hv_has
  have hinv_has : HasDerivAt (fun s ↦ (√(v s))⁻¹)
      (-(1 / (2 * √(v θ)) * deriv v θ) / √(v θ) ^ 2) θ :=
    hsqrt_has.inv hsqrt_pos.ne'
  set c : ℝ := (√(v θ))⁻¹
  set c' : ℝ := -(1 / (2 * √(v θ)) * deriv v θ) / √(v θ) ^ 2
  have hderiv_std : ∀ y : 𝒴,
      deriv (fun s ↦ stdGenEstimator P g s y) θ = deriv (fun s ↦ g s y) θ * c + g θ y * c' := by
    intro y
    have hprod : HasDerivAt (fun s ↦ g s y * (√(v s))⁻¹)
        (deriv (fun s ↦ g s y) θ * c + g θ y * c') θ :=
      (hg_diff y).hasDerivAt.mul hinv_has
    have heq_fun : (fun s ↦ stdGenEstimator P g s y) = fun s ↦ g s y * (√(v s))⁻¹ := by
      ext s; rw [stdGenEstimator_apply]; ring
    rw [heq_fun, hprod.deriv]
  simp_rw [hderiv_std]
  rw [integral_add (hg'_int.mul_const c) (hg_int.mul_const c'), integral_mul_const,
    integral_mul_const, hmean, zero_mul, add_zero, div_eq_mul_inv]

/-- Closure of the generalized estimator space $\mathcal{G}$ under variance standardization: if
$g \in \mathcal{G}$ has integrable values and parameter derivatives on an open set $\Theta$, with
strictly positive differentiable variance on $\Theta$, then $\bar{g} = g / \sqrt{V(g)}$ also
belongs to $\mathcal{G}$. -/
theorem IsGenEstimator.stdGenEstimator {𝒴 : Type*} [MeasurableSpace 𝒴]
    {P : ℝ → Measure 𝒴} {Θ : Set ℝ} {score g : ℝ → 𝒴 → ℝ}
    (hg : IsGenEstimator P Θ score g) (hΘ : IsOpen Θ)
    (hg_int : ∀ θ ∈ Θ, Integrable (g θ) (P θ))
    (hg'_int : ∀ θ ∈ Θ, Integrable (fun y ↦ deriv (fun s ↦ g s y) θ) (P θ))
    (hvar_pos : ∀ θ ∈ Θ, 0 < variance (g θ) (P θ))
    (hvar_diff : DifferentiableOn ℝ (fun s ↦ variance (g s) (P s)) Θ) :
    IsGenEstimator P Θ score (stdGenEstimator P g) := by
  rw [isGenEstimator_iff]
  refine ⟨fun θ hθ ↦ ?_, fun θ hθ ↦ ?_, fun θ hθ ↦ ?_, fun y θ hθ ↦ ?_, fun θ hθ ↦ ?_,
    fun θ hθ ↦ ?_⟩
  · have heq : arxiv_2208_03630.stdGenEstimator P g θ =
        fun y ↦ g θ y / √(variance (g θ) (P θ)) := by
      ext y; rw [stdGenEstimator_apply]
    rw [heq]
    exact (hg.measurable hθ).div_const _
  · exact integral_stdGenEstimator (hg.integral_eq_zero hθ)
  · have heq : arxiv_2208_03630.stdGenEstimator P g θ =
        fun y ↦ (√(variance (g θ) (P θ)))⁻¹ * g θ y := by
      ext y; rw [stdGenEstimator_apply, div_eq_inv_mul]
    rw [heq]
    exact (hg.memLp hθ).const_mul _
  · have heq : (fun s ↦ arxiv_2208_03630.stdGenEstimator P g s y) =
        fun s ↦ g s y / √(variance (g s) (P s)) := by
      ext s; rw [stdGenEstimator_apply]
    rw [heq]
    have hg_at : DifferentiableAt ℝ (fun s ↦ g s y) θ :=
      (hg.differentiableOn y).differentiableAt (hΘ.mem_nhds hθ)
    have hv_at : DifferentiableAt ℝ (fun s ↦ variance (g s) (P s)) θ :=
      hvar_diff.differentiableAt (hΘ.mem_nhds hθ)
    have hsqrt_at : DifferentiableAt ℝ (fun s ↦ √(variance (g s) (P s))) θ :=
      ((Real.hasDerivAt_sqrt (hvar_pos θ hθ).ne').comp θ hv_at.hasDerivAt).differentiableAt
    exact (hg_at.div hsqrt_at (Real.sqrt_pos.mpr (hvar_pos θ hθ)).ne').differentiableWithinAt
  · have hg_diff : ∀ y, DifferentiableAt ℝ (fun s ↦ g s y) θ := fun y ↦
      (hg.differentiableOn y).differentiableAt (hΘ.mem_nhds hθ)
    have hv_at : DifferentiableAt ℝ (fun s ↦ variance (g s) (P s)) θ :=
      hvar_diff.differentiableAt (hΘ.mem_nhds hθ)
    rw [integral_deriv_stdGenEstimator_eq_div_sqrt_variance (hg.integral_eq_zero hθ)
      (hg_int θ hθ) hg_diff (hg'_int θ hθ) (hvar_pos θ hθ) hv_at]
    have hconst : ∫ y, arxiv_2208_03630.stdGenEstimator P g θ y * score θ y ∂(P θ) =
        (√(variance (g θ) (P θ)))⁻¹ * ∫ y, g θ y * score θ y ∂(P θ) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [stdGenEstimator_apply]
      ring
    rw [hconst, ← hg.fundamental_eq hθ]
    ring
  · have hconst : ∫ y, arxiv_2208_03630.stdGenEstimator P g θ y * score θ y ∂(P θ) =
        (√(variance (g θ) (P θ)))⁻¹ * ∫ y, g θ y * score θ y ∂(P θ) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [stdGenEstimator_apply]
      ring
    rw [hconst]
    exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (hg.integral_mul_score_nonneg hθ)

/-- Equivalent generalized estimators have identical standardized representatives $\bar{g}_1 =
\bar{g}_2$. -/
theorem stdGenEstimator_eq_of_genEquiv {𝒴 : Type*} [MeasurableSpace 𝒴]
    {P : ℝ → Measure 𝒴} {Θ : Set ℝ} {g₁ g₂ : ℝ → 𝒴 → ℝ}
    (h : GenEquiv Θ g₁ g₂) {θ : ℝ} (hθ : θ ∈ Θ) (y : 𝒴) :
    stdGenEstimator P g₁ θ y = stdGenEstimator P g₂ θ y := by
  rw [genEquiv_iff] at h
  obtain ⟨k, _, hk_pos, hk_eq⟩ := h
  have hg1_fun : g₁ θ = fun z ↦ k θ * g₂ θ z := funext (hk_eq θ hθ)
  have hvar : variance (g₁ θ) (P θ) = k θ ^ 2 * variance (g₂ θ) (P θ) := by
    rw [hg1_fun, variance_const_mul]
  rw [stdGenEstimator_apply, stdGenEstimator_apply, hvar, hg1_fun,
    Real.sqrt_mul (sq_nonneg (k θ)), Real.sqrt_sq (hk_pos θ hθ).le]
  by_cases hv : √(variance (g₂ θ) (P θ)) = 0
  · simp [hv]
  · field_simp [(hk_pos θ hθ).ne', hv]

/-- Equivalent generalized estimators $g_1 \sim g_2$ assign identical standardized tail
probabilities at every threshold $t \in \mathbb{R}$ and parameter $\theta \in \Theta$. -/
theorem measure_stdGenEstimator_tail_congr_of_genEquiv {𝒴 : Type*} [MeasurableSpace 𝒴]
    {P : ℝ → Measure 𝒴} {Θ : Set ℝ} {g₁ g₂ : ℝ → 𝒴 → ℝ}
    (h : GenEquiv Θ g₁ g₂) {θ : ℝ} (hθ : θ ∈ Θ) (t : ℝ) :
    P θ {y | stdGenEstimator P g₁ θ y ≤ t} = P θ {y | stdGenEstimator P g₂ θ y ≤ t} ∧
      P θ {y | t ≤ stdGenEstimator P g₁ θ y} = P θ {y | t ≤ stdGenEstimator P g₂ θ y} ∧
      P θ {y | t ≤ |stdGenEstimator P g₁ θ y|} = P θ {y | t ≤ |stdGenEstimator P g₂ θ y|} := by
  have heq : ∀ y, stdGenEstimator P g₁ θ y = stdGenEstimator P g₂ θ y :=
    stdGenEstimator_eq_of_genEquiv h hθ
  have h1 : {y | stdGenEstimator P g₁ θ y ≤ t} = {y | stdGenEstimator P g₂ θ y ≤ t} := by
    ext y; simp only [Set.mem_ofPred_eq, heq y]
  have h2 : {y | t ≤ stdGenEstimator P g₁ θ y} = {y | t ≤ stdGenEstimator P g₂ θ y} := by
    ext y; simp only [Set.mem_ofPred_eq, heq y]
  have h3 : {y | t ≤ |stdGenEstimator P g₁ θ y|} = {y | t ≤ |stdGenEstimator P g₂ θ y|} := by
    ext y; simp only [Set.mem_ofPred_eq, heq y]
  exact ⟨congrArg (P θ) h1, congrArg (P θ) h2, congrArg (P θ) h3⟩

/-- Parameter invariance of the standardized generalized estimator $\bar{g}$ under a coordinate
reparameterization $\theta = \tau(\xi)$. -/
theorem stdGenEstimator_reparam {𝒴 : Type*} [MeasurableSpace 𝒴]
    {PΞ PΘ : ℝ → Measure 𝒴} {gΞ gΘ : ℝ → 𝒴 → ℝ} {τ : ℝ → ℝ} {ξ : ℝ}
    (hP : PΞ ξ = PΘ (τ ξ)) (hg : ∀ y, gΞ ξ y = gΘ (τ ξ) y) (y : 𝒴) :
    stdGenEstimator PΞ gΞ ξ y = stdGenEstimator PΘ gΘ (τ ξ) y := by
  have hg_fun : gΞ ξ = gΘ (τ ξ) := funext hg
  rw [stdGenEstimator_apply, stdGenEstimator_apply, hg_fun, hP]

/-- Invariance of the standardized score $\hat{s} = \ell' / \sqrt{V(\ell')}$ under an
orientation-preserving reparameterization $\theta = \tau(\xi)$ with $\tau'(\xi) > 0$. -/
theorem stdScore_reparam {𝒴 : Type*} [MeasurableSpace 𝒴]
    {PΞ PΘ : ℝ → Measure 𝒴} {ℓ scoreΞ scoreΘ : ℝ → 𝒴 → ℝ}
    {τ : ℝ → ℝ} {τ'ξ ξ : ℝ}
    (hP : PΞ ξ = PΘ (τ ξ))
    (hτ : HasDerivAt τ τ'ξ ξ)
    (hτ_pos : 0 < τ'ξ)
    (hℓ : ∀ y, HasDerivAt (fun θ ↦ ℓ θ y) (scoreΘ (τ ξ) y) (τ ξ))
    (hscoreΞ : ∀ y, scoreΞ ξ y = deriv (fun s ↦ ℓ (τ s) y) ξ)
    (y : 𝒴) :
    stdGenEstimator PΞ scoreΞ ξ y = stdGenEstimator PΘ scoreΘ (τ ξ) y := by
  have hchain : ∀ z, scoreΞ ξ z = τ'ξ * scoreΘ (τ ξ) z := fun z ↦ by
    have hcomp : HasDerivAt (fun s ↦ ℓ (τ s) z) (scoreΘ (τ ξ) z * τ'ξ) ξ :=
      (hℓ z).comp ξ hτ
    rw [hscoreΞ z, hcomp.deriv, mul_comm]
  have hs_fun : scoreΞ ξ = fun z ↦ τ'ξ * scoreΘ (τ ξ) z := funext hchain
  have hvar : variance (scoreΞ ξ) (PΞ ξ) = τ'ξ ^ 2 * variance (scoreΘ (τ ξ)) (PΘ (τ ξ)) := by
    rw [hs_fun, hP, variance_const_mul]
  rw [stdGenEstimator_apply, stdGenEstimator_apply, hvar, hs_fun,
    Real.sqrt_mul (sq_nonneg τ'ξ), Real.sqrt_sq hτ_pos.le]
  by_cases hv : √(variance (scoreΘ (τ ξ)) (PΘ (τ ξ))) = 0
  · simp [hv]
  · field_simp [hτ_pos.ne', hv]

/-- Equivalent generalized estimators define the exact same induced point estimates. -/
theorem isInducedPointEstimate_congr_of_genEquiv {𝒴 : Type*}
    {Θ : Set ℝ} {g₁ g₂ : ℝ → 𝒴 → ℝ} (h : GenEquiv Θ g₁ g₂) (θ : ℝ) (y : 𝒴) :
    IsInducedPointEstimate Θ g₁ θ y ↔ IsInducedPointEstimate Θ g₂ θ y := by
  rw [genEquiv_iff] at h
  simp only [isInducedPointEstimate_iff]
  obtain ⟨k, _, hk_pos, hk_eq⟩ := h
  refine ⟨fun ⟨hθ, hg1⟩ ↦ ⟨hθ, ?_⟩, fun ⟨hθ, hg2⟩ ↦ ⟨hθ, ?_⟩⟩
  · rw [hk_eq θ hθ y, mul_eq_zero] at hg1
    exact hg1.resolve_left (hk_pos θ hθ).ne'
  · rw [hk_eq θ hθ y, hg2, mul_zero]

end GeneralizedEstimators

section PointToGeneralized

/-- Bridge from `pointToGen` to `InformationTheory.centeredTestStat`. -/
theorem pointToGen_eq_centeredTestStat {𝒴 : Type*} [MeasurableSpace 𝒴]
    (P : ℝ → Measure 𝒴) (u : 𝒴 → ℝ) :
    pointToGen P u = InformationTheory.centeredTestStat P u := by
  ext θ y
  rw [pointToGen_apply, meanFunc_apply, InformationTheory.centeredTestStat_apply]

/-- Centered point estimators have zero expectation under $P_\theta$. -/
theorem integral_pointToGen {𝒴 : Type*} [MeasurableSpace 𝒴]
    {P : ℝ → Measure 𝒴} {u : 𝒴 → ℝ} {θ : ℝ}
    [IsProbabilityMeasure (P θ)] (hu : Integrable u (P θ)) :
    ∫ y, pointToGen P u θ y ∂(P θ) = 0 := by
  rw [pointToGen_eq_centeredTestStat]
  exact InformationTheory.integral_centeredTestStat hu

/-- Centering by $\mathbb{E}_{P_\theta}[u]$ preserves variance under $P_\theta$. -/
theorem variance_pointToGen {𝒴 : Type*} [MeasurableSpace 𝒴]
    {P : ℝ → Measure 𝒴} {u : 𝒴 → ℝ} {θ : ℝ}
    [IsProbabilityMeasure (P θ)] (hu : AEStronglyMeasurable u (P θ)) :
    variance (pointToGen P u θ) (P θ) = variance u (P θ) := by
  rw [pointToGen_eq_centeredTestStat]
  exact InformationTheory.variance_centeredTestStat hu

/-- Parameter derivative of `pointToGen P u s y`:
$\partial_\theta h(\theta, y) = -\upsilon'(\theta)$ is independent of $y$. -/
theorem deriv_pointToGen {𝒴 : Type*} [MeasurableSpace 𝒴]
    {P : ℝ → Measure 𝒴} {u : 𝒴 → ℝ} {θ : ℝ}
    (hd : DifferentiableAt ℝ (meanFunc P u) θ) (y : 𝒴) :
    deriv (fun s ↦ pointToGen P u s y) θ = -deriv (meanFunc P u) θ := by
  simp_rw [pointToGen_apply]
  exact ((hasDerivAt_const θ (u y)).sub hd.hasDerivAt).congr_deriv (zero_sub _) |>.deriv

/-- For an unbiased point estimator $u$ on an open set $\Theta$, every graph
$\theta \mapsto h(\theta, y) = u(y) - \mathbb{E}_{P_\theta}[u]$ has slope $-1$ on $\Theta$. -/
theorem deriv_pointToGen_of_unbiased {𝒴 : Type*} [MeasurableSpace 𝒴]
    {P : ℝ → Measure 𝒴} {Θ : Set ℝ} (hΘ : IsOpen Θ) {u : 𝒴 → ℝ}
    (hunb : ∀ θ ∈ Θ, meanFunc P u θ = θ) {θ : ℝ} (hθ : θ ∈ Θ) (y : 𝒴) :
    deriv (fun s ↦ pointToGen P u s y) θ = -1 := by
  have hev : (fun s ↦ pointToGen P u s y) =ᶠ[𝓝 θ] fun s ↦ u y - s :=
    eventually_of_mem (hΘ.mem_nhds hθ) fun s hs ↦ by
      dsimp only
      rw [pointToGen_apply, hunb s hs]
  rw [hev.deriv_eq]
  exact ((hasDerivAt_const θ (u y)).sub (hasDerivAt_id θ)).congr_deriv (zero_sub 1) |>.deriv

/-- For an unbiased point estimator $u$ on an open set $\Theta$, `pointToGen P u` has
parameter derivative $-1$ at every $\theta \in \Theta$ and $y \in \mathcal{Y}$. -/
theorem hasDerivAt_pointToGen_of_unbiased {𝒴 : Type*} [MeasurableSpace 𝒴]
    {P : ℝ → Measure 𝒴} {Θ : Set ℝ} (hΘ : IsOpen Θ) {u : 𝒴 → ℝ}
    (hunb : ∀ θ ∈ Θ, meanFunc P u θ = θ) {θ : ℝ} (hθ : θ ∈ Θ) (y : 𝒴) :
    HasDerivAt (fun s ↦ pointToGen P u s y) (-1) θ := by
  have hev : (fun s ↦ pointToGen P u s y) =ᶠ[𝓝 θ] fun s ↦ u y - s :=
    eventually_of_mem (hΘ.mem_nhds hθ) fun s hs ↦ by
      dsimp only
      rw [pointToGen_apply, hunb s hs]
  exact (((hasDerivAt_const θ (u y)).sub (hasDerivAt_id θ)).congr_deriv
    (zero_sub 1)).congr_of_eventuallyEq hev

/-- Under quadratic-mean score regularity `HasScoreAt P θ uScore`, the derivative of `meanFunc P u`
equals the score inner product and covariance $\mathrm{Cov}_{P_\theta}(u, u_{\mathrm{score}})$. -/
theorem deriv_meanFunc_eq_covariance {𝒴 : Type*} [MeasurableSpace 𝒴]
    {P : ℝ → Measure 𝒴} {θ : ℝ} {uScore : Lp ℝ 2 (P θ)}
    (hP : InformationTheory.HasScoreAt P θ uScore)
    {u : 𝒴 → ℝ} (hu_meas : Measurable u)
    (hu_lp : ∀ᶠ s in 𝓝 θ, MemLp u 2 (P s))
    (hu_cont : ContinuousAt (fun s ↦ ∫ y, u y ^ 2 ∂(P s)) θ) :
    deriv (meanFunc P u) θ = ∫ y, u y * uScore y ∂(P θ) ∧
      ∫ y, u y * uScore y ∂(P θ) = cov[u, uScore; P θ] := by
  rw [meanFunc_def]
  have h1 := hP.deriv_integral_of_continuousAt_integral_sq hu_meas hu_lp hu_cont
  have h2 := hP.integral_mul_score_eq_covariance hu_lp.self_of_nhds
  exact ⟨h1, h2⟩

/-- A square-integrable point estimator $u$ with nondecreasing mean function on an open interval
$\Theta$ maps into $\mathcal{H} \subset \mathcal{G}$ via `pointToGen`. -/
theorem pointToGen_isGenEstimator {𝒴 : Type*} [MeasurableSpace 𝒴]
    {P : ℝ → Measure 𝒴} {Θ : Set ℝ} (hΘ : IsOpen Θ) {score : ℝ → 𝒴 → ℝ}
    (uScore : ∀ θ, Lp ℝ 2 (P θ))
    (hP : ∀ θ ∈ Θ, InformationTheory.HasScoreAt P θ (uScore θ))
    (hscore_ae : ∀ θ ∈ Θ, (score θ : 𝒴 → ℝ) =ᵐ[P θ] uScore θ)
    {u : 𝒴 → ℝ} (hu_meas : Measurable u)
    (hu_lp : ∀ θ ∈ Θ, ∀ᶠ s in 𝓝 θ, MemLp u 2 (P s))
    (hu_cont : ∀ θ ∈ Θ, ContinuousAt (fun s ↦ ∫ y, u y ^ 2 ∂(P s)) θ)
    (hmean_diff : DifferentiableOn ℝ (meanFunc P u) Θ)
    (hmean_nonneg : ∀ θ ∈ Θ, 0 ≤ deriv (meanFunc P u) θ) :
    IsGenEstimator P Θ score (pointToGen P u) := by
  have hmem_fn : ∀ θ ∈ Θ, MemLp (pointToGen P u θ) 2 (P θ) := fun θ hθ ↦ by
    have : IsProbabilityMeasure (P θ) := (hP θ hθ).isProbabilityMeasure
    rw [pointToGen_def]
    exact (hu_lp θ hθ).self_of_nhds.sub (memLp_const _)
  have hcov_fn : ∀ θ ∈ Θ,
      deriv (meanFunc P u) θ = ∫ y, pointToGen P u θ y * score θ y ∂(P θ) := by
    intro θ hθ
    have hPθ := hP θ hθ
    have : IsProbabilityMeasure (P θ) := hPθ.isProbabilityMeasure
    obtain ⟨hd_eq, _⟩ := deriv_meanFunc_eq_covariance hPθ hu_meas (hu_lp θ hθ) (hu_cont θ hθ)
    rw [hd_eq, hPθ.integral_mul_eq_integral_sub_integral_mul (hu_lp θ hθ).self_of_nhds]
    exact integral_congr_ae ((hscore_ae θ hθ).symm.mono fun y hy ↦ by
      dsimp only; rw [pointToGen_apply, meanFunc_apply, hy])
  rw [isGenEstimator_iff]
  refine ⟨fun θ _ ↦ ?_, ?_, hmem_fn, ?_, ?_, ?_⟩
  · rw [pointToGen_def]
    exact hu_meas.sub_const _
  · intro θ hθ
    have : IsProbabilityMeasure (P θ) := (hP θ hθ).isProbabilityMeasure
    exact integral_pointToGen ((hu_lp θ hθ).self_of_nhds.integrable one_le_two)
  · intro y θ hθ
    simp_rw [pointToGen_apply]
    exact (differentiableWithinAt_const (u y)).sub (hmean_diff θ hθ)
  · intro θ hθ
    have : IsProbabilityMeasure (P θ) := (hP θ hθ).isProbabilityMeasure
    have hd_at : DifferentiableAt ℝ (meanFunc P u) θ :=
      hmean_diff.differentiableAt (hΘ.mem_nhds hθ)
    have hlhs : -∫ y, deriv (fun s ↦ pointToGen P u s y) θ ∂(P θ) = deriv (meanFunc P u) θ := by
      simp_rw [deriv_pointToGen hd_at]
      rw [integral_const, probReal_univ, one_smul, neg_neg]
    rw [hlhs, hcov_fn θ hθ]
  · intro θ hθ
    rw [← hcov_fn θ hθ]
    exact hmean_nonneg θ hθ

/-- Under quadratic-mean score regularity on an open set $\Theta$, every unbiased,
square-integrable point estimator $u$ embeds into $\mathcal{H} \subset \mathcal{G}$ via
`pointToGen`. -/
theorem pointToGen_isGenEstimator_of_unbiased {𝒴 : Type*} [MeasurableSpace 𝒴]
    {P : ℝ → Measure 𝒴} {Θ : Set ℝ} (hΘ : IsOpen Θ) {score : ℝ → 𝒴 → ℝ}
    (uScore : ∀ θ, Lp ℝ 2 (P θ))
    (hP : ∀ θ ∈ Θ, InformationTheory.HasScoreAt P θ (uScore θ))
    (hscore_ae : ∀ θ ∈ Θ, (score θ : 𝒴 → ℝ) =ᵐ[P θ] uScore θ)
    {u : 𝒴 → ℝ} (hu_meas : Measurable u)
    (hu_lp : ∀ θ ∈ Θ, ∀ᶠ s in 𝓝 θ, MemLp u 2 (P s))
    (hu_cont : ∀ θ ∈ Θ, ContinuousAt (fun s ↦ ∫ y, u y ^ 2 ∂(P s)) θ)
    (hunb : ∀ θ ∈ Θ, meanFunc P u θ = θ) :
    IsGenEstimator P Θ score (pointToGen P u) := by
  refine pointToGen_isGenEstimator hΘ uScore hP hscore_ae hu_meas hu_lp hu_cont
    (differentiableOn_id.congr hunb) fun θ hθ ↦ ?_
  have hev : meanFunc P u =ᶠ[𝓝 θ] id := eventually_of_mem (hΘ.mem_nhds hθ) hunb
  rw [hev.deriv_eq, deriv_id]
  exact zero_le_one

/-- For an unbiased, square-integrable point estimator $u$ on an open set $\Theta$ under
quadratic-mean score regularity, $\mathrm{Var}_{P_\theta}(u) > 0$ and the squared slope
$\Lambda(\mathrm{pointToGen}\,P\,u)(\theta) = \mathrm{Var}_{P_\theta}(u)^{-1}$ is strictly
positive for every $\theta \in \Theta$. -/
theorem genEstimatorLambda_pointToGen_of_unbiased {𝒴 : Type*} [MeasurableSpace 𝒴]
    {P : ℝ → Measure 𝒴} {Θ : Set ℝ} (hΘ : IsOpen Θ) {θ : ℝ} (hθ : θ ∈ Θ)
    {uScore : Lp ℝ 2 (P θ)} (hP : InformationTheory.HasScoreAt P θ uScore)
    {u : 𝒴 → ℝ} (hu_meas : Measurable u)
    (hu_lp : ∀ᶠ s in 𝓝 θ, MemLp u 2 (P s))
    (hu_cont : ContinuousAt (fun s ↦ ∫ y, u y ^ 2 ∂(P s)) θ)
    (hunb : ∀ s ∈ Θ, meanFunc P u s = s) :
    InformationTheory.genEstimatorLambda P (pointToGen P u) θ = (variance u (P θ))⁻¹ ∧
      0 < variance u (P θ) ∧
      0 < InformationTheory.genEstimatorLambda P (pointToGen P u) θ := by
  have : IsProbabilityMeasure (P θ) := hP.isProbabilityMeasure
  have hunb_ev : ∀ᶠ s in 𝓝 θ, ∫ y, u y ∂(P s) = s :=
    eventually_of_mem (hΘ.mem_nhds hθ) fun s hs ↦ by
      simpa only [meanFunc_apply] using hunb s hs
  have hcr := hP.one_le_variance_mul_fisherInfo_of_unbiased hu_meas hu_lp hu_cont hunb_ev
  have hvar_pos : 0 < variance u (P θ) := by
    rcases eq_or_lt_of_le (variance_nonneg u (P θ)) with h0 | hpos
    · rw [← h0, zero_mul] at hcr; linarith
    · exact hpos
  have hd : DifferentiableAt ℝ (meanFunc P u) θ :=
    (differentiableOn_id.congr hunb).differentiableAt (hΘ.mem_nhds hθ)
  have hlam_eq :
      InformationTheory.genEstimatorLambda P (pointToGen P u) θ = (variance u (P θ))⁻¹ := by
    rw [meanFunc_def] at hd
    rw [pointToGen_eq_centeredTestStat,
      InformationTheory.genEstimatorLambda_centeredTestStat_eq_pointEstimatorLambda
        hu_meas.aestronglyMeasurable hd,
      InformationTheory.pointEstimatorLambda_of_unbiased hunb_ev]
  exact ⟨hlam_eq, hvar_pos, hlam_eq ▸ inv_pos.mpr hvar_pos⟩

/-- If a point estimator $u : \mathcal{Y} \to \Theta$ is unbiased for $\theta$, then $u(y)$ is an
induced point estimate of $h(\theta, y) = u(y) - \theta$. -/
theorem isInducedPointEstimate_pointToGen_of_unbiased {𝒴 : Type*} [MeasurableSpace 𝒴]
    {P : ℝ → Measure 𝒴} {Θ : Set ℝ} {u : 𝒴 → ℝ}
    (hu_mem : ∀ y, u y ∈ Θ) (hunb : ∀ θ ∈ Θ, meanFunc P u θ = θ) (y : 𝒴) :
    IsInducedPointEstimate Θ (pointToGen P u) (u y) y := by
  rw [isInducedPointEstimate_iff]
  refine ⟨hu_mem y, ?_⟩
  rw [pointToGen_apply, hunb (u y) (hu_mem y), sub_self]

/-- Uniqueness of the induced point estimate $u(y)$ when $u : \mathcal{Y} \to \Theta$ is
unbiased. -/
theorem isInducedPointEstimate_pointToGen_iff_of_unbiased {𝒴 : Type*} [MeasurableSpace 𝒴]
    {P : ℝ → Measure 𝒴} {Θ : Set ℝ} {u : 𝒴 → ℝ}
    (hu_mem : ∀ y, u y ∈ Θ) (hunb : ∀ θ ∈ Θ, meanFunc P u θ = θ) (θ : ℝ) (y : 𝒴) :
    IsInducedPointEstimate Θ (pointToGen P u) θ y ↔ θ = u y := by
  rw [isInducedPointEstimate_iff]
  refine ⟨fun ⟨hθ, h0⟩ ↦ ?_, ?_⟩
  · rw [pointToGen_apply, hunb θ hθ, sub_eq_zero] at h0
    exact h0.symm
  · rintro rfl
    have h := isInducedPointEstimate_pointToGen_of_unbiased hu_mem hunb y
    rwa [isInducedPointEstimate_iff] at h

/-- Positive affine transformations $k_1 u + k_2$ ($k_1 > 0$) of a point estimator induce
equivalent generalized estimators $k_1 u + k_2 - \mathbb{E}[k_1 u + k_2] \sim u - \mathbb{E}[u]$. -/
theorem pointToGen_affine_equiv {𝒴 : Type*} [MeasurableSpace 𝒴]
    {P : ℝ → Measure 𝒴} {Θ : Set ℝ} {u : 𝒴 → ℝ}
    (hprob : ∀ θ ∈ Θ, IsProbabilityMeasure (P θ))
    (hu_int : ∀ θ ∈ Θ, Integrable u (P θ))
    {k₁ : ℝ} (hk₁ : 0 < k₁) (k₂ : ℝ) :
    GenEquiv Θ (pointToGen P (fun y ↦ k₁ * u y + k₂)) (pointToGen P u) := by
  rw [genEquiv_iff]
  refine ⟨fun _ ↦ k₁, continuousOn_const, fun _ _ ↦ hk₁, fun θ hθ y ↦ ?_⟩
  have : IsProbabilityMeasure (P θ) := hprob θ hθ
  simp only [pointToGen_apply, meanFunc_apply]
  rw [integral_add ((hu_int θ hθ).const_mul k₁) (integrable_const k₂), integral_const_mul,
    integral_const, probReal_univ, one_smul]
  ring

/-- Parameter invariance of `pointToGen` under reparameterization $P_\Xi(\xi) =
P_\Theta(\tau(\xi))$: $h_\Xi(\xi, y) = u(y) - \upsilon(\tau(\xi))$. -/
theorem pointToGen_reparam {𝒴 : Type*} [MeasurableSpace 𝒴]
    {PΞ PΘ : ℝ → Measure 𝒴} (u : 𝒴 → ℝ) {τ : ℝ → ℝ} {ξ : ℝ}
    (hP : PΞ ξ = PΘ (τ ξ)) (y : 𝒴) :
    pointToGen PΞ u ξ y = pointToGen PΘ u (τ ξ) y := by
  rw [pointToGen_apply, pointToGen_apply, meanFunc_apply, meanFunc_apply, hP]

/-- Non-invariance of point estimator distributions under nonlinear reparameterization: if
$\hat{\theta} = u(y)$ is unbiased for $\theta$ with positive variance, then $\hat{\theta}^2$ has
strictly positive bias $\mathbb{E}[\hat{\theta}^2] = \theta^2 + \mathrm{Var}(\hat{\theta}) >
\theta^2$ for $\theta^2$. -/
theorem pointEstimator_sq_bias_of_unbiased {𝒴 : Type*} [MeasurableSpace 𝒴]
    {μ : Measure 𝒴} [IsProbabilityMeasure μ] {u : 𝒴 → ℝ} {θ : ℝ}
    (hu_mem : MemLp u 2 μ) (hunb : ∫ y, u y ∂μ = θ) (hvar : 0 < variance u μ) :
    θ ^ 2 < ∫ y, u y ^ 2 ∂μ ∧ ∫ y, u y ^ 2 ∂μ = θ ^ 2 + variance u μ := by
  have hveq : variance u μ = (∫ y, u y ^ 2 ∂μ) - θ ^ 2 := by
    rw [variance_eq_sub hu_mem, hunb]; rfl
  exact ⟨by linarith, by linarith⟩

end PointToGeneralized

section SquaredSlope

/-- The squared slope $\Lambda(g)(\theta) = (\mathbb{E}_\theta[\partial_\theta g])^2 /
\mathrm{Var}_{P_\theta}(g(\theta))$ equals $(\mathbb{E}_\theta[\partial_\theta \bar{g}])^2$,
the squared mean slope of the standardized generalized estimator $\bar{g}$. -/
theorem genEstimatorLambda_eq_sq_integral_deriv_stdGenEstimator
    {𝒴 : Type*} [MeasurableSpace 𝒴] {P : ℝ → Measure 𝒴} {g : ℝ → 𝒴 → ℝ} {θ : ℝ}
    (hmean : ∫ y, g θ y ∂(P θ) = 0)
    (hg_int : Integrable (g θ) (P θ))
    (hg_diff : ∀ y, DifferentiableAt ℝ (fun s ↦ g s y) θ)
    (hg'_int : Integrable (fun y ↦ deriv (fun s ↦ g s y) θ) (P θ))
    (hvar_pos : 0 < variance (g θ) (P θ))
    (hvar_diff : DifferentiableAt ℝ (fun s ↦ variance (g s) (P s)) θ) :
    InformationTheory.genEstimatorLambda P g θ =
      (∫ y, deriv (fun s ↦ stdGenEstimator P g s y) θ ∂(P θ)) ^ 2 := by
  rw [integral_deriv_stdGenEstimator_eq_div_sqrt_variance hmean hg_int hg_diff hg'_int
    hvar_pos hvar_diff, InformationTheory.genEstimatorLambda_def, div_pow,
    Real.sq_sqrt hvar_pos.le]

/-- Invariance of squared slope $\Lambda(g_1)(\theta) = \Lambda(g_2)(\theta)$ under equivalence
$g_1 \sim g_2$ on an open set $\Theta$. -/
theorem genEstimatorLambda_congr_of_genEquiv
    {𝒴 : Type*} [MeasurableSpace 𝒴] {P : ℝ → Measure 𝒴} {Θ : Set ℝ}
    (hΘ : IsOpen Θ) {g₁ g₂ : ℝ → 𝒴 → ℝ} (h : GenEquiv Θ g₁ g₂) {θ : ℝ} (hθ : θ ∈ Θ)
    (hmean₂ : ∫ y, g₂ θ y ∂(P θ) = 0)
    (hg₂_int : Integrable (g₂ θ) (P θ))
    (hg₁_diff : ∀ y, DifferentiableAt ℝ (fun s ↦ g₁ s y) θ)
    (hg₂_diff : ∀ y, DifferentiableAt ℝ (fun s ↦ g₂ s y) θ)
    (hg₂'_int : Integrable (fun y ↦ deriv (fun s ↦ g₂ s y) θ) (P θ)) :
    InformationTheory.genEstimatorLambda P g₁ θ =
      InformationTheory.genEstimatorLambda P g₂ θ := by
  rw [genEquiv_iff] at h
  obtain ⟨k, hk_cont, hk_pos, hk_eq⟩ := h
  have hΘ_nhds : Θ ∈ 𝓝 θ := hΘ.mem_nhds hθ
  have hkθ_pos : 0 < k θ := hk_pos θ hθ
  have hderiv_eq :
      ∫ y, deriv (fun s ↦ g₁ s y) θ ∂(P θ) = k θ * ∫ y, deriv (fun s ↦ g₂ s y) θ ∂(P θ) := by
    by_cases hzero : ∀ y, g₂ θ y = 0
    · have hpt : ∀ y, deriv (fun s ↦ g₁ s y) θ = k θ * deriv (fun s ↦ g₂ s y) θ := by
        intro y
        have hk_shift : Tendsto (fun h : ℝ ↦ k (θ + h)) (𝓝[≠] 0) (𝓝 (k θ)) := by
          have hadd : Tendsto (fun h : ℝ ↦ θ + h) (𝓝[≠] 0) (𝓝 θ) := by
            simpa only [add_zero] using
              ((by fun_prop : Continuous fun h : ℝ ↦ θ + h).tendsto 0).mono_left
                nhdsWithin_le_nhds
          exact (hk_cont.continuousAt hΘ_nhds).tendsto.comp hadd
        have hg₂_slope : Tendsto (fun h : ℝ ↦ h⁻¹ • (g₂ (θ + h) y - g₂ θ y))
            (𝓝[≠] 0) (𝓝 (deriv (fun s ↦ g₂ s y) θ)) :=
          hasDerivAt_iff_tendsto_slope_zero.mp (hg₂_diff y).hasDerivAt
        have hprod_lim : Tendsto (fun h : ℝ ↦ h⁻¹ • (k (θ + h) * g₂ (θ + h) y - k θ * g₂ θ y))
            (𝓝[≠] 0) (𝓝 (k θ * deriv (fun s ↦ g₂ s y) θ)) := by
          refine (hk_shift.mul hg₂_slope).congr fun h ↦ ?_
          rw [hzero y, mul_zero, sub_zero, sub_zero, smul_eq_mul, smul_eq_mul]
          ring
        have hhas_prod : HasDerivAt (fun s ↦ k s * g₂ s y) (k θ * deriv (fun s ↦ g₂ s y) θ) θ :=
          hasDerivAt_iff_tendsto_slope_zero.mpr hprod_lim
        have hhas : HasDerivAt (fun s ↦ g₁ s y) (k θ * deriv (fun s ↦ g₂ s y) θ) θ :=
          hhas_prod.congr_of_eventuallyEq (eventually_of_mem hΘ_nhds fun s hs ↦ hk_eq s hs y)
        exact hhas.deriv
      simp_rw [hpt, integral_const_mul]
    · push Not at hzero
      obtain ⟨y₀, hy₀⟩ := hzero
      have hne_ev : ∀ᶠ s in 𝓝 θ, g₂ s y₀ ≠ 0 := (hg₂_diff y₀).continuousAt.eventually_ne hy₀
      have hk_ev : k =ᶠ[𝓝 θ] fun s ↦ g₁ s y₀ / g₂ s y₀ := by
        filter_upwards [hΘ_nhds, hne_ev] with s hs hne
        rw [hk_eq s hs y₀, mul_div_cancel_right₀ _ hne]
      have hk_diff : DifferentiableAt ℝ k θ :=
        ((hg₁_diff y₀).div (hg₂_diff y₀) hy₀).congr_of_eventuallyEq hk_ev
      have hpt : ∀ y, deriv (fun s ↦ g₁ s y) θ =
          deriv k θ * g₂ θ y + k θ * deriv (fun s ↦ g₂ s y) θ := fun y ↦ by
        have hev : (fun s ↦ g₁ s y) =ᶠ[𝓝 θ] fun s ↦ k s * g₂ s y :=
          eventually_of_mem hΘ_nhds fun s hs ↦ hk_eq s hs y
        rw [hev.deriv_eq]
        exact (hk_diff.hasDerivAt.mul (hg₂_diff y).hasDerivAt).deriv
      simp_rw [hpt]
      rw [integral_add (hg₂_int.const_mul (deriv k θ)) (hg₂'_int.const_mul (k θ)),
        integral_const_mul, integral_const_mul, hmean₂, mul_zero, zero_add]
  have hg₁_fun : g₁ θ = fun y ↦ k θ * g₂ θ y := funext (hk_eq θ hθ)
  have hvar_eq : variance (g₁ θ) (P θ) = k θ ^ 2 * variance (g₂ θ) (P θ) := by
    rw [hg₁_fun, variance_const_mul]
  rw [InformationTheory.genEstimatorLambda_def, InformationTheory.genEstimatorLambda_def,
    hderiv_eq, hvar_eq, mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hkθ_pos.ne')

/-- Reparameterization tensor law for squared slope: under $\theta = \tau(\xi)$ with
`HasDerivAt τ τ'ξ ξ`, $\Lambda(g_\Xi)(\xi) = \tau'(\xi)^2 \Lambda(g_\Theta)(\tau(\xi))$. -/
theorem genEstimatorLambda_reparam_tensor
    {𝒴 : Type*} [MeasurableSpace 𝒴] {PΞ PΘ : ℝ → Measure 𝒴}
    {gΞ gΘ : ℝ → 𝒴 → ℝ} {τ : ℝ → ℝ} {τ'ξ ξ : ℝ}
    (hP : PΞ ξ = PΘ (τ ξ))
    (hg : ∀ᶠ s in 𝓝 ξ, ∀ y, gΞ s y = gΘ (τ s) y)
    (hτ : HasDerivAt τ τ'ξ ξ)
    (hgΘ_diff : ∀ y, DifferentiableAt ℝ (fun θ ↦ gΘ θ y) (τ ξ)) :
    InformationTheory.genEstimatorLambda PΞ gΞ ξ =
      τ'ξ ^ 2 * InformationTheory.genEstimatorLambda PΘ gΘ (τ ξ) := by
  have hderiv_pt : ∀ y, deriv (fun s ↦ gΞ s y) ξ = deriv (fun θ ↦ gΘ θ y) (τ ξ) * τ'ξ := by
    intro y
    have hev : (fun s ↦ gΞ s y) =ᶠ[𝓝 ξ] fun s ↦ gΘ (τ s) y := hg.mono fun s hs ↦ hs y
    have hcomp : HasDerivAt (fun s ↦ gΘ (τ s) y) (deriv (fun θ ↦ gΘ θ y) (τ ξ) * τ'ξ) ξ :=
      (hgΘ_diff y).hasDerivAt.comp ξ hτ
    rw [hev.deriv_eq, hcomp.deriv]
  have hgΞ_fun : gΞ ξ = gΘ (τ ξ) := funext (hg.self_of_nhds)
  have hvar_eq : variance (gΞ ξ) (PΞ ξ) = variance (gΘ (τ ξ)) (PΘ (τ ξ)) := by
    rw [hgΞ_fun, hP]
  rw [InformationTheory.genEstimatorLambda_def, InformationTheory.genEstimatorLambda_def,
    hvar_eq, hP]
  simp_rw [hderiv_pt]
  rw [integral_mul_const, mul_pow]
  ring

/-- Reparameterization tensor law using a local inverse $\sigma$ when $\tau'(\xi) \neq 0$ and
$g_\Xi$ is differentiable at $\xi$. -/
theorem genEstimatorLambda_reparam_tensor_of_localInverse
    {𝒴 : Type*} [MeasurableSpace 𝒴] {PΞ PΘ : ℝ → Measure 𝒴}
    {gΞ gΘ : ℝ → 𝒴 → ℝ} {τ σ : ℝ → ℝ} {τ'ξ ξ : ℝ}
    (hP : PΞ ξ = PΘ (τ ξ))
    (hg : ∀ᶠ s in 𝓝 ξ, ∀ y, gΞ s y = gΘ (τ s) y)
    (hτ : HasDerivAt τ τ'ξ ξ) (hτ' : τ'ξ ≠ 0)
    (hσ_cont : ContinuousAt σ (τ ξ))
    (hσ_inv : ∀ᶠ θ in 𝓝 (τ ξ), τ (σ θ) = θ)
    (hσ_at : σ (τ ξ) = ξ)
    (hgΞ_diff : ∀ y, DifferentiableAt ℝ (fun s ↦ gΞ s y) ξ) :
    InformationTheory.genEstimatorLambda PΞ gΞ ξ =
      τ'ξ ^ 2 * InformationTheory.genEstimatorLambda PΘ gΘ (τ ξ) := by
  have hτ_at : HasDerivAt τ τ'ξ (σ (τ ξ)) := by rw [hσ_at]; exact hτ
  have hσ_deriv : HasDerivAt σ τ'ξ⁻¹ (τ ξ) :=
    HasDerivAt.of_local_left_inverse hσ_cont hτ_at hτ' hσ_inv
  have hgΘ_diff : ∀ y, DifferentiableAt ℝ (fun θ ↦ gΘ θ y) (τ ξ) := by
    intro y
    have hg_ev : ∀ᶠ s in 𝓝 (σ (τ ξ)), ∀ y, gΞ s y = gΘ (τ s) y := by
      rw [hσ_at]; exact hg
    have hev : (fun θ ↦ gΘ θ y) =ᶠ[𝓝 (τ ξ)] fun θ ↦ gΞ (σ θ) y := by
      filter_upwards [hσ_inv, hσ_cont.tendsto.eventually hg_ev] with θ hτσ hgs
      rw [hgs y, hτσ]
    have hgΞ_at : DifferentiableAt ℝ (fun s ↦ gΞ s y) (σ (τ ξ)) := by
      rw [hσ_at]; exact hgΞ_diff y
    exact (hgΞ_at.comp (τ ξ) hσ_deriv.differentiableAt).congr_of_eventuallyEq hev
  exact genEstimatorLambda_reparam_tensor hP hg hτ hgΘ_diff

/-- Bridging point estimator squared slope `InformationTheory.pointEstimatorLambda` with
generalized estimator squared slope of `pointToGen P u`. -/
theorem pointEstimatorLambda_eq_genEstimatorLambda_pointToGen
    {𝒴 : Type*} [MeasurableSpace 𝒴] {P : ℝ → Measure 𝒴} {u : 𝒴 → ℝ} {θ : ℝ}
    [IsProbabilityMeasure (P θ)] (hu : AEStronglyMeasurable u (P θ))
    (hd : DifferentiableAt ℝ (meanFunc P u) θ) :
    InformationTheory.pointEstimatorLambda P u θ =
      InformationTheory.genEstimatorLambda P (pointToGen P u) θ := by
  rw [meanFunc_def] at hd
  rw [pointToGen_eq_centeredTestStat]
  exact (InformationTheory.genEstimatorLambda_centeredTestStat_eq_pointEstimatorLambda hu hd).symm

/-- Reparameterization tensor law for point estimator squared slope: under
$P_\Xi =_{\mathcal{N}(\xi)} P_\Theta \circ \tau$ with `HasDerivAt τ τ'ξ ξ`,
$\Lambda_\Xi(u)(\xi) = \tau'(\xi)^2 \Lambda_\Theta(u)(\tau(\xi))$. -/
theorem pointEstimatorLambda_reparam_tensor
    {𝒴 : Type*} [MeasurableSpace 𝒴] {PΞ PΘ : ℝ → Measure 𝒴}
    (u : 𝒴 → ℝ) {τ : ℝ → ℝ} {τ'ξ ξ : ℝ}
    (hP : PΞ =ᶠ[𝓝 ξ] fun s ↦ PΘ (τ s))
    (hτ : HasDerivAt τ τ'ξ ξ)
    (hd : DifferentiableAt ℝ (meanFunc PΘ u) (τ ξ)) :
    InformationTheory.pointEstimatorLambda PΞ u ξ =
      τ'ξ ^ 2 * InformationTheory.pointEstimatorLambda PΘ u (τ ξ) := by
  have hP_at : PΞ ξ = PΘ (τ ξ) := hP.self_of_nhds
  have hmean_ev : (fun s ↦ ∫ y, u y ∂(PΞ s)) =ᶠ[𝓝 ξ] fun s ↦ meanFunc PΘ u (τ s) :=
    hP.mono fun s hs ↦ by dsimp only; rw [hs, meanFunc_apply]
  have hcomp : HasDerivAt (fun s ↦ meanFunc PΘ u (τ s)) (deriv (meanFunc PΘ u) (τ ξ) * τ'ξ) ξ :=
    hd.hasDerivAt.comp ξ hτ
  have hderiv_eq :
      deriv (fun s ↦ ∫ y, u y ∂(PΞ s)) ξ = deriv (fun θ ↦ ∫ y, u y ∂(PΘ θ)) (τ ξ) * τ'ξ := by
    rw [hmean_ev.deriv_eq, hcomp.deriv, ← meanFunc_def]
  rw [InformationTheory.pointEstimatorLambda_def, InformationTheory.pointEstimatorLambda_def,
    hderiv_eq, hP_at, mul_pow]
  ring

/-- For an unbiased point estimator $u$ on an open set $\Theta$, the squared slope equals the
reciprocal variance $\Lambda(u)(\theta) = \mathrm{Var}_{P_\theta}(u)^{-1}$. -/
theorem pointEstimatorLambda_unbiased_eq_inv_variance
    {𝒴 : Type*} [MeasurableSpace 𝒴] {P : ℝ → Measure 𝒴} {Θ : Set ℝ}
    (hΘ : IsOpen Θ) {u : 𝒴 → ℝ} (hunb : ∀ θ ∈ Θ, meanFunc P u θ = θ)
    {θ : ℝ} (hθ : θ ∈ Θ) :
    InformationTheory.pointEstimatorLambda P u θ = (variance u (P θ))⁻¹ := by
  simp_rw [meanFunc_apply] at hunb
  exact InformationTheory.pointEstimatorLambda_of_unbiased
    (eventually_of_mem (hΘ.mem_nhds hθ) hunb)

/-- The negated mean slope of the score function equals the Fisher information:
$-\mathbb{E}_\theta[\partial_\theta \mathrm{score}(\theta)] = I(\theta)$. -/
theorem integral_deriv_score_eq_neg_fisherInfo {𝒴 : Type*} [MeasurableSpace 𝒴]
    {P : ℝ → Measure 𝒴} {Θ : Set ℝ} {score : ℝ → 𝒴 → ℝ}
    (hscore : IsGenEstimator P Θ score score) {θ : ℝ} (hθ : θ ∈ Θ)
    {u : Lp ℝ 2 (P θ)} (hP : InformationTheory.HasScoreAt P θ u)
    (hscore_ae : (score θ : 𝒴 → ℝ) =ᵐ[P θ] u) :
    -∫ y, deriv (fun s ↦ score s y) θ ∂(P θ) = (InformationTheory.fisherInfo P θ).toReal := by
  rw [hscore.fundamental_eq hθ, hP.toReal_fisherInfo_eq_integral_sq]
  refine integral_congr_ae (hscore_ae.mono fun y hy ↦ ?_)
  dsimp only
  rw [hy, sq]

/-- The mean slope of the standardized score $\hat{s} = \mathrm{score} / \sqrt{V(\mathrm{score})}$
equals $-\sqrt{I(\theta)}$. -/
theorem integral_deriv_stdScore_eq_neg_sqrt_fisherInfo {𝒴 : Type*} [MeasurableSpace 𝒴]
    {P : ℝ → Measure 𝒴} {Θ : Set ℝ} (hΘ : IsOpen Θ) {score : ℝ → 𝒴 → ℝ}
    (hscore : IsGenEstimator P Θ score score) {θ : ℝ} (hθ : θ ∈ Θ)
    {u : Lp ℝ 2 (P θ)} (hP : InformationTheory.HasScoreAt P θ u)
    (hscore_ae : (score θ : 𝒴 → ℝ) =ᵐ[P θ] u)
    (hderiv_int : Integrable (fun y ↦ deriv (fun s ↦ score s y) θ) (P θ))
    (hvar_pos : 0 < variance (score θ) (P θ))
    (hvar_diff : DifferentiableAt ℝ (fun s ↦ variance (score s) (P s)) θ) :
    ∫ y, deriv (fun s ↦ stdGenEstimator P score s y) θ ∂(P θ) =
      -√((InformationTheory.fisherInfo P θ).toReal) := by
  have : IsProbabilityMeasure (P θ) := hP.isProbabilityMeasure
  have hscore_int : Integrable (score θ) (P θ) := (hscore.memLp hθ).integrable one_le_two
  have hscore_diff : ∀ y, DifferentiableAt ℝ (fun s ↦ score s y) θ := fun y ↦
    (hscore.differentiableOn y).differentiableAt (hΘ.mem_nhds hθ)
  rw [integral_deriv_stdGenEstimator_eq_div_sqrt_variance (hscore.integral_eq_zero hθ)
    hscore_int hscore_diff hderiv_int hvar_pos hvar_diff]
  have hderiv_fi : ∫ y, deriv (fun s ↦ score s y) θ ∂(P θ) =
      -(InformationTheory.fisherInfo P θ).toReal := by
    linarith [integral_deriv_score_eq_neg_fisherInfo hscore hθ hP hscore_ae]
  have hvar_fi : variance (score θ) (P θ) = (InformationTheory.fisherInfo P θ).toReal := by
    rw [variance_congr hscore_ae, ← hP.toReal_fisherInfo_eq_variance]
  rw [hderiv_fi, hvar_fi, neg_div, Real.div_sqrt]

/-- The absolute mean slope of the standardized score
$\hat{s} = \mathrm{score} / \sqrt{V(\mathrm{score})}$ equals $\sqrt{I(\theta)}$. -/
theorem abs_integral_deriv_stdScore_eq_sqrt_fisherInfo {𝒴 : Type*} [MeasurableSpace 𝒴]
    {P : ℝ → Measure 𝒴} {Θ : Set ℝ} (hΘ : IsOpen Θ) {score : ℝ → 𝒴 → ℝ}
    (hscore : IsGenEstimator P Θ score score) {θ : ℝ} (hθ : θ ∈ Θ)
    {u : Lp ℝ 2 (P θ)} (hP : InformationTheory.HasScoreAt P θ u)
    (hscore_ae : (score θ : 𝒴 → ℝ) =ᵐ[P θ] u)
    (hderiv_int : Integrable (fun y ↦ deriv (fun s ↦ score s y) θ) (P θ))
    (hvar_pos : 0 < variance (score θ) (P θ))
    (hvar_diff : DifferentiableAt ℝ (fun s ↦ variance (score s) (P s)) θ) :
    |∫ y, deriv (fun s ↦ stdGenEstimator P score s y) θ ∂(P θ)| =
      √((InformationTheory.fisherInfo P θ).toReal) := by
  rw [integral_deriv_stdScore_eq_neg_sqrt_fisherInfo hΘ hscore hθ hP hscore_ae hderiv_int
    hvar_pos hvar_diff, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]

end SquaredSlope

section GaussianLocationInstantiation

/-- Statistical model chart for the unit-variance normal location family
$\{N(\theta, 1) : \theta \in \mathbb{R}\}$. -/
noncomputable def gaussianLocationChart : StatModelChart ℝ ℝ where
  model θ := ProbabilityTheory.gaussianReal θ 1
  isProbability _ := inferInstance
  coord := id
  paramSet := Set.univ
  isOpen_paramSet := isOpen_univ
  ordConnected_paramSet := Set.ordConnected_univ
  coordInv := id
  left_inv _ := rfl
  right_inv _ _ := rfl
  mem_paramSet _ := Set.mem_univ _

/-- Instantiation of `IsGenEstimator` on the standard normal location family `gaussianReal θ 1`
with $g(\theta, y) = y - \theta$ and $\mathrm{score}(\theta, y) = y - \theta$. -/
theorem gaussianLocation_isGenEstimator :
    IsGenEstimator (fun θ ↦ ProbabilityTheory.gaussianReal θ 1) Set.univ
      (fun θ y ↦ y - θ) (fun θ y ↦ y - θ) := by
  rw [isGenEstimator_iff]
  refine ⟨fun θ _ ↦ measurable_id.sub_const θ, ?_, ?_, fun y ↦ ?_, ?_, ?_⟩
  · intro θ _
    have hint_id : Integrable (fun y : ℝ ↦ y) (ProbabilityTheory.gaussianReal θ 1) :=
      (ProbabilityTheory.memLp_id_gaussianReal' 1 (by norm_num)).integrable le_rfl
    rw [integral_sub hint_id (integrable_const θ), ProbabilityTheory.integral_id_gaussianReal,
      integral_const, probReal_univ, one_smul, sub_self]
  · intro θ _
    exact (ProbabilityTheory.memLp_id_gaussianReal' 2 (by norm_num)).sub (memLp_const θ)
  · exact ((differentiable_const y).sub differentiable_id).differentiableOn
  · intro θ _
    have hderiv : ∀ y : ℝ, deriv (fun s : ℝ ↦ y - s) θ = -1 := fun y ↦
      ((hasDerivAt_const θ y).sub (hasDerivAt_id θ)).congr_deriv (zero_sub 1) |>.deriv
    simp_rw [hderiv, integral_const, probReal_univ, one_smul, neg_neg]
    have hsq : (fun y : ℝ ↦ (y - θ) * (y - θ)) = fun y : ℝ ↦ (y - θ) ^ 2 := by
      ext y; ring
    have hvar_eq : variance (fun y : ℝ ↦ y) (ProbabilityTheory.gaussianReal θ 1) =
        ∫ y : ℝ, (y - θ) ^ 2 ∂(ProbabilityTheory.gaussianReal θ 1) := by
      rw [variance_eq_integral measurable_id'.aemeasurable,
        ProbabilityTheory.integral_id_gaussianReal]
    rw [hsq, ← hvar_eq, ProbabilityTheory.variance_fun_id_gaussianReal]
    norm_num
  · intro θ _
    exact integral_nonneg fun y ↦ mul_self_nonneg (y - θ)

/-- Exact squared slope $\Lambda(g)(\theta) = 1$ for $g(\theta, y) = y - \theta$ on the unit-
variance Gaussian location family. -/
theorem gaussianLocation_genEstimatorLambda (θ : ℝ) :
    InformationTheory.genEstimatorLambda (fun s ↦ ProbabilityTheory.gaussianReal s 1)
      (fun s y ↦ y - s) θ = 1 := by
  have hderiv : ∀ y : ℝ, deriv (fun s : ℝ ↦ y - s) θ = -1 := fun y ↦
    ((hasDerivAt_const θ y).sub (hasDerivAt_id θ)).congr_deriv (zero_sub 1) |>.deriv
  have hvar : variance (fun y : ℝ ↦ y - θ) (ProbabilityTheory.gaussianReal θ 1) = 1 := by
    rw [variance_sub_const measurable_id'.aestronglyMeasurable,
      ProbabilityTheory.variance_fun_id_gaussianReal]
    norm_num
  rw [InformationTheory.genEstimatorLambda_def, hvar]
  simp_rw [hderiv, integral_const, probReal_univ, one_smul]
  norm_num

/-- Quadratic-mean score regularity `InformationTheory.HasScoreAt` for `gaussianReal θ 1` with
score `fun y ↦ y - θ`. -/
theorem gaussianLocation_hasScoreAt (θ : ℝ) :
    ∃ u : Lp ℝ 2 (ProbabilityTheory.gaussianReal θ 1),
      InformationTheory.HasScoreAt (fun s ↦ ProbabilityTheory.gaussianReal s 1) θ u ∧
      ((u : ℝ → ℝ) =ᵐ[ProbabilityTheory.gaussianReal θ 1] fun y ↦ y - θ) := by
  let μ₀ : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  let X : ℝ → ℝ := fun x ↦ x
  have hmem : ∀ s : ℝ, s ∈ interior (ProbabilityTheory.integrableExpSet X μ₀) := fun s ↦ by
    rw [ProbabilityTheory.integrableExpSet_fun_id_gaussianReal, interior_univ]
    exact Set.mem_univ s
  have hscore := InformationTheory.hasScoreAt_tilted_mul (X := X) (μ := μ₀) (hmem θ)
  have htilt : ∀ s : ℝ, μ₀.tilted (fun x ↦ s * X x) = ProbabilityTheory.gaussianReal s 1 :=
    fun s ↦ by
      rw [show (fun x ↦ s * X x) = (s * ·) from rfl,
        TauCeti.Probability.gaussianReal_tilted_mul 0 1 s, NNReal.coe_one, one_mul, zero_add]
  have hlp : MemLp (fun y : ℝ ↦ y - θ) 2 (ProbabilityTheory.gaussianReal θ 1) :=
    (ProbabilityTheory.memLp_id_gaussianReal 2).sub (memLp_const θ)
  let u : Lp ℝ 2 (ProbabilityTheory.gaussianReal θ 1) := hlp.toLp (fun y ↦ y - θ)
  have hu_ae : (u : ℝ → ℝ) =ᵐ[ProbabilityTheory.gaussianReal θ 1] fun y ↦ y - θ :=
    MemLp.coeFn_toLp hlp
  have hcgf : deriv (ProbabilityTheory.cgf X μ₀) θ = θ := by
    rw [← ProbabilityTheory.integral_tilted_mul_self (hmem θ), htilt θ]
    exact ProbabilityTheory.integral_id_gaussianReal
  have hae : (InformationTheory.tiltedScore X μ₀ (hmem θ) : ℝ → ℝ) =ᵐ[
      μ₀.tilted (fun x ↦ θ * X x)] u := by
    have hu_ae' : (u : ℝ → ℝ) =ᵐ[μ₀.tilted (fun x ↦ θ * X x)] fun y ↦ y - θ := by
      rw [htilt θ]; exact hu_ae
    filter_upwards [InformationTheory.tiltedScore_ae_eq (hmem θ), hu_ae'] with y hy1 hy2
    rw [hy1, hcgf, hy2]
  exact ⟨u, hscore.congr_nhds (Eventually.of_forall htilt) hae, hu_ae⟩

/-- Unconditional non-vacuity witness instantiating `score_isGenEstimator` on `gaussianReal θ 1`. -/
theorem gaussianLocation_isGenEstimator_via_score :
    IsGenEstimator (fun θ ↦ ProbabilityTheory.gaussianReal θ 1) Set.univ
      (fun θ y ↦ y - θ) (fun θ y ↦ y - θ) := by
  let u : ∀ θ : ℝ, Lp ℝ 2 (ProbabilityTheory.gaussianReal θ 1) :=
    fun θ ↦ (gaussianLocation_hasScoreAt θ).choose
  have hP : ∀ θ ∈ (Set.univ : Set ℝ),
      InformationTheory.HasScoreAt (fun s ↦ ProbabilityTheory.gaussianReal s 1) θ (u θ) :=
    fun θ _ ↦ (gaussianLocation_hasScoreAt θ).choose_spec.1
  have hae : ∀ θ ∈ (Set.univ : Set ℝ),
      ((fun y : ℝ ↦ y - θ) : ℝ → ℝ) =ᵐ[ProbabilityTheory.gaussianReal θ 1] u θ :=
    fun θ _ ↦ (gaussianLocation_hasScoreAt θ).choose_spec.2.symm
  refine score_isGenEstimator isOpen_univ u hP (fun θ _ ↦ measurable_id.sub_const θ) hae
    (fun y ↦ ((differentiable_const y).sub differentiable_id).differentiableOn)
    (fun _ _ ↦ -1) (fun _ _ ↦ measurable_const)
    (fun _ _ ↦ Eventually.of_forall fun _ ↦ memLp_const (-1)) ?_
    (fun θ _ ↦ Eventually.of_forall fun s ↦
      (ProbabilityTheory.memLp_id_gaussianReal 2).sub (memLp_const θ))
    (fun _ _ ↦ Eventually.of_forall fun s ↦
      (ProbabilityTheory.memLp_id_gaussianReal 2).sub (memLp_const s)) ?_ ?_ ?_
  · intro θ _
    have hconst : (fun s : ℝ ↦ ∫ _ : ℝ, (-1 : ℝ) ^ 2 ∂(ProbabilityTheory.gaussianReal s 1)) =
        fun _ ↦ 1 := funext fun _ ↦ by norm_num
    rw [hconst]
    exact continuousAt_const
  · intro θ _
    have hpoly : (fun s : ℝ ↦ ∫ y : ℝ, (y - θ) ^ 2 ∂(ProbabilityTheory.gaussianReal s 1)) =
        fun s ↦ 1 + (s - θ) ^ 2 := by
      ext s
      have hmem_s : MemLp (fun y : ℝ ↦ y - θ) 2 (ProbabilityTheory.gaussianReal s 1) :=
        (ProbabilityTheory.memLp_id_gaussianReal 2).sub (memLp_const θ)
      have hvar_s : variance (fun y : ℝ ↦ y - θ) (ProbabilityTheory.gaussianReal s 1) = 1 := by
        rw [variance_sub_const measurable_id'.aestronglyMeasurable,
          ProbabilityTheory.variance_fun_id_gaussianReal]
        norm_num
      have hint_id : Integrable (fun y : ℝ ↦ y) (ProbabilityTheory.gaussianReal s 1) :=
        (ProbabilityTheory.memLp_id_gaussianReal' 1 (by norm_num)).integrable le_rfl
      have hint_s : ∫ y : ℝ, (y - θ) ∂(ProbabilityTheory.gaussianReal s 1) = s - θ := by
        rw [integral_sub hint_id (integrable_const θ), ProbabilityTheory.integral_id_gaussianReal,
          integral_const, probReal_univ, one_smul]
      have hveq := variance_eq_sub hmem_s
      rw [hvar_s, hint_s] at hveq
      change (1 : ℝ) = (∫ y : ℝ, (y - θ) ^ 2 ∂(ProbabilityTheory.gaussianReal s 1)) - (s - θ) ^ 2
        at hveq
      linarith
    rw [hpoly]
    fun_prop
  · intro θ _
    have hzero : ∀ h : ℝ,
        (fun y : ℝ ↦ (y - (θ + h) - (y - θ) - h * (-1)) ^ 2) = fun _ ↦ 0 :=
      fun h ↦ funext fun y ↦ by ring
    simp_rw [hzero, integral_zero, mul_zero]
    exact tendsto_const_nhds
  · intro θ _
    exact ae_of_all _ fun y ↦
      ((hasDerivAt_const θ y).sub (hasDerivAt_id θ)).congr_deriv (zero_sub 1)

/-- Unconditional non-vacuity witness instantiating `pointToGen_isGenEstimator` for the identity
point estimator `u = id` on `gaussianReal θ 1`. -/
theorem gaussianLocation_pointToGen_id_isGenEstimator :
    IsGenEstimator (fun θ ↦ ProbabilityTheory.gaussianReal θ 1) Set.univ
      (fun θ y ↦ y - θ) (pointToGen (fun θ ↦ ProbabilityTheory.gaussianReal θ 1) id) := by
  let uScore : ∀ θ : ℝ, Lp ℝ 2 (ProbabilityTheory.gaussianReal θ 1) :=
    fun θ ↦ (gaussianLocation_hasScoreAt θ).choose
  have hP : ∀ θ ∈ (Set.univ : Set ℝ),
      InformationTheory.HasScoreAt (fun s ↦ ProbabilityTheory.gaussianReal s 1) θ (uScore θ) :=
    fun θ _ ↦ (gaussianLocation_hasScoreAt θ).choose_spec.1
  have hae : ∀ θ ∈ (Set.univ : Set ℝ),
      ((fun y : ℝ ↦ y - θ) : ℝ → ℝ) =ᵐ[ProbabilityTheory.gaussianReal θ 1] uScore θ :=
    fun θ _ ↦ (gaussianLocation_hasScoreAt θ).choose_spec.2.symm
  have hmean_eq : meanFunc (fun θ ↦ ProbabilityTheory.gaussianReal θ 1) id = id := by
    ext θ
    rw [meanFunc_apply]
    exact ProbabilityTheory.integral_id_gaussianReal
  refine pointToGen_isGenEstimator isOpen_univ uScore hP hae measurable_id
    (fun _ _ ↦ Eventually.of_forall fun s ↦ ProbabilityTheory.memLp_id_gaussianReal 2) ?_ ?_ ?_
  · intro θ _
    have hpoly : (fun s : ℝ ↦ ∫ y : ℝ, (id y) ^ 2 ∂(ProbabilityTheory.gaussianReal s 1)) =
        fun s ↦ 1 + s ^ 2 := by
      ext s
      have hveq : variance (fun y : ℝ ↦ y) (ProbabilityTheory.gaussianReal s 1) =
          (∫ y : ℝ, (id y) ^ 2 ∂(ProbabilityTheory.gaussianReal s 1)) -
            (∫ y : ℝ, y ∂(ProbabilityTheory.gaussianReal s 1)) ^ 2 :=
        variance_eq_sub (ProbabilityTheory.memLp_id_gaussianReal 2)
      have hvar_s : variance (fun y : ℝ ↦ y) (ProbabilityTheory.gaussianReal s 1) = 1 := by
        rw [ProbabilityTheory.variance_fun_id_gaussianReal]
        norm_num
      have hint_s : ∫ y : ℝ, y ∂(ProbabilityTheory.gaussianReal s 1) = s :=
        ProbabilityTheory.integral_id_gaussianReal
      rw [hvar_s, hint_s] at hveq
      linarith
    rw [hpoly]
    fun_prop
  · rw [hmean_eq]
    exact differentiable_id.differentiableOn
  · rw [hmean_eq]
    intro θ _
    simp

/-- Unconditional non-vacuity witness instantiating `genEstimatorLambda_reparam_tensor` on the
linear reparametrization `τ ξ = 2 * ξ + 1` over `gaussianReal θ 1`. -/
theorem gaussianLocation_linearReparam_tensor (ξ : ℝ) :
    InformationTheory.genEstimatorLambda
      (fun s ↦ ProbabilityTheory.gaussianReal (2 * s + 1) 1)
      (fun s y ↦ y - (2 * s + 1)) ξ =
      2 ^ 2 * InformationTheory.genEstimatorLambda
        (fun θ ↦ ProbabilityTheory.gaussianReal θ 1)
        (fun θ y ↦ y - θ) (2 * ξ + 1) := by
  have hτ : HasDerivAt (fun s : ℝ ↦ 2 * s + 1) 2 ξ := by
    simpa using ((hasDerivAt_id ξ).const_mul 2).add_const 1
  exact genEstimatorLambda_reparam_tensor (τ := fun s : ℝ ↦ 2 * s + 1)
    rfl (Eventually.of_forall fun _ _ ↦ rfl) hτ
    fun y ↦ (differentiableAt_const y).sub differentiableAt_id

/-- Exact squared slope $\Lambda = 4$ under the linear reparametrization $\tau(\xi) = 2\xi + 1$
on `gaussianReal θ 1`. -/
theorem gaussianLocation_linearReparam_lambda (ξ : ℝ) :
    InformationTheory.genEstimatorLambda
      (fun s ↦ ProbabilityTheory.gaussianReal (2 * s + 1) 1)
      (fun s y ↦ y - (2 * s + 1)) ξ = 4 := by
  rw [gaussianLocation_linearReparam_tensor, gaussianLocation_genEstimatorLambda]
  norm_num

/-- Non-vacuity witness for `not_neg_mem_isGenEstimator_of_pos_lambda`: since
$g(\theta, y) = y - \theta \in \mathcal{G}$ has $\Lambda(g)(0) = 1 > 0$ on `gaussianReal θ 1`,
$-g$ does not belong to $\mathcal{G}$. -/
theorem gaussianLocation_not_neg_mem_isGenEstimator :
    ¬ IsGenEstimator (fun θ ↦ ProbabilityTheory.gaussianReal θ 1) Set.univ
      (fun θ y ↦ y - θ) (fun θ y ↦ -(y - θ)) := by
  refine not_neg_mem_isGenEstimator_of_pos_lambda gaussianLocation_isGenEstimator
    (Set.mem_univ (0 : ℝ)) ?_
  rw [gaussianLocation_genEstimatorLambda]
  exact zero_lt_one

/-- Non-vacuity witness for `measure_tail_congr_of_genEquiv`: rescaling $y - \theta$ by the
strictly positive continuous multiplier $\theta^2 + 1$ preserves lower, upper, and two-sided
tail probabilities under `gaussianReal θ 1`. -/
theorem gaussianLocation_tail_congr (θ y₀ : ℝ) :
    ProbabilityTheory.gaussianReal θ 1
        {y | (θ ^ 2 + 1) * (y - θ) ≤ (θ ^ 2 + 1) * (y₀ - θ)} =
      ProbabilityTheory.gaussianReal θ 1 {y | y - θ ≤ y₀ - θ} ∧
    ProbabilityTheory.gaussianReal θ 1
        {y | (θ ^ 2 + 1) * (y₀ - θ) ≤ (θ ^ 2 + 1) * (y - θ)} =
      ProbabilityTheory.gaussianReal θ 1 {y | y₀ - θ ≤ y - θ} ∧
    ProbabilityTheory.gaussianReal θ 1
        {y | |(θ ^ 2 + 1) * (y₀ - θ)| ≤ |(θ ^ 2 + 1) * (y - θ)|} =
      ProbabilityTheory.gaussianReal θ 1 {y | |y₀ - θ| ≤ |y - θ|} := by
  have heq : GenEquiv Set.univ (fun θ y ↦ (θ ^ 2 + 1) * (y - θ)) (fun θ y ↦ y - θ) := by
    rw [genEquiv_iff]
    refine ⟨fun θ ↦ θ ^ 2 + 1, by fun_prop, fun θ _ ↦ by positivity, fun _ _ _ ↦ rfl⟩
  exact measure_tail_congr_of_genEquiv (P := fun θ ↦ ProbabilityTheory.gaussianReal θ 1)
    heq (Set.mem_univ θ) y₀

/-- Non-vacuity witness for `pointToGen_isGenEstimator_of_unbiased` and
`genEstimatorLambda_pointToGen_of_unbiased` for `u = id` on `gaussianReal θ 1`. -/
theorem gaussianLocation_pointToGen_id_unbiased_pos (θ : ℝ) :
    IsGenEstimator (fun s ↦ ProbabilityTheory.gaussianReal s 1) Set.univ
        (fun s y ↦ y - s) (pointToGen (fun s ↦ ProbabilityTheory.gaussianReal s 1) id) ∧
      InformationTheory.genEstimatorLambda (fun s ↦ ProbabilityTheory.gaussianReal s 1)
        (pointToGen (fun s ↦ ProbabilityTheory.gaussianReal s 1) id) θ = 1 ∧
      0 < InformationTheory.genEstimatorLambda (fun s ↦ ProbabilityTheory.gaussianReal s 1)
        (pointToGen (fun s ↦ ProbabilityTheory.gaussianReal s 1) id) θ := by
  let uScore : ∀ s : ℝ, Lp ℝ 2 (ProbabilityTheory.gaussianReal s 1) :=
    fun s ↦ (gaussianLocation_hasScoreAt s).choose
  have hP : ∀ s ∈ (Set.univ : Set ℝ),
      InformationTheory.HasScoreAt (fun t ↦ ProbabilityTheory.gaussianReal t 1) s (uScore s) :=
    fun s _ ↦ (gaussianLocation_hasScoreAt s).choose_spec.1
  have hae : ∀ s ∈ (Set.univ : Set ℝ),
      ((fun y : ℝ ↦ y - s) : ℝ → ℝ) =ᵐ[ProbabilityTheory.gaussianReal s 1] uScore s :=
    fun s _ ↦ (gaussianLocation_hasScoreAt s).choose_spec.2.symm
  have hunb : ∀ s ∈ (Set.univ : Set ℝ),
      meanFunc (fun t ↦ ProbabilityTheory.gaussianReal t 1) id s = s := fun s _ ↦ by
    rw [meanFunc_apply]
    exact ProbabilityTheory.integral_id_gaussianReal
  have hcont : ∀ s ∈ (Set.univ : Set ℝ),
      ContinuousAt (fun t : ℝ ↦ ∫ y : ℝ, (id y) ^ 2 ∂(ProbabilityTheory.gaussianReal t 1)) s := by
    intro s _
    have hpoly :
        (fun t : ℝ ↦ ∫ y : ℝ, (id y) ^ 2 ∂(ProbabilityTheory.gaussianReal t 1)) =
          fun t ↦ 1 + t ^ 2 := by
      ext t
      have hveq : variance (fun y : ℝ ↦ y) (ProbabilityTheory.gaussianReal t 1) =
          (∫ y : ℝ, (id y) ^ 2 ∂(ProbabilityTheory.gaussianReal t 1)) -
            (∫ y : ℝ, y ∂(ProbabilityTheory.gaussianReal t 1)) ^ 2 :=
        variance_eq_sub (ProbabilityTheory.memLp_id_gaussianReal 2)
      have hvar : variance (fun y : ℝ ↦ y) (ProbabilityTheory.gaussianReal t 1) = 1 := by
        rw [ProbabilityTheory.variance_fun_id_gaussianReal]
        norm_num
      have hint : ∫ y : ℝ, y ∂(ProbabilityTheory.gaussianReal t 1) = t :=
        ProbabilityTheory.integral_id_gaussianReal
      rw [hvar, hint] at hveq
      linarith
    rw [hpoly]
    fun_prop
  have hmem := pointToGen_isGenEstimator_of_unbiased isOpen_univ uScore hP hae measurable_id
    (fun _ _ ↦ Eventually.of_forall fun t ↦ ProbabilityTheory.memLp_id_gaussianReal 2) hcont hunb
  obtain ⟨hlam, _, hpos⟩ := genEstimatorLambda_pointToGen_of_unbiased isOpen_univ
    (Set.mem_univ θ) (hP θ (Set.mem_univ θ)) measurable_id
    (Eventually.of_forall fun t ↦ ProbabilityTheory.memLp_id_gaussianReal 2)
    (hcont θ (Set.mem_univ θ)) hunb
  have hvar1 : variance (id : ℝ → ℝ) (ProbabilityTheory.gaussianReal θ 1) = 1 := by
    change variance (fun y : ℝ ↦ y) (ProbabilityTheory.gaussianReal θ 1) = 1
    rw [ProbabilityTheory.variance_fun_id_gaussianReal]
    norm_num
  rw [hvar1, inv_one] at hlam
  exact ⟨hmem, hlam, hpos⟩

end GaussianLocationInstantiation

end Papers.arxiv_2208_03630

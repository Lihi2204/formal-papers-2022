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

public import PaperLib.Statistics.Clustering.Standardization
public import PaperLib.Statistics.Dependence.Correlation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2208_03630.GeneralizedEstimators

import PaperLib.InformationTheory.FisherInformation.ExponentialFamily
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Tilted
import TauCeti.Probability.Moments.Covariance

/-!
# Fisher Information Bounds, Pointwise Variance, and Generalized Confidence Intervals

Formalization of Sections 4 and 5 of Paul W. Vos, *Generalized Estimators, Slope, Efficiency, and
Fisher Information Bounds* (Section 6 on $\mathcal{G}_{\mathrm{lrt}}$ is formalized in
`Papers.arxiv_2208_03630.LogLikelihoodRatio`):

1. **Fisher Information Bounds and Efficiencies (Section 4.1)**: product i.i.d. Fisher information
   $I = n I_1$ (`fisherInfo_iidSampleMeasure`), additive log-likelihood derivatives
   (`deriv_sum_logLik_eq`), Pearson correlation `ProbabilityTheory.pearsonCorr`, the correlation
   identity $-\mathbb{E}[g'] = \rho(g, \ell')\sqrt{V(g) I}$ (`neg_integral_deriv_eq_corr_mul_sqrt`),
   squared-slope decompositions $\Lambda(g) = \rho^2(g, \ell') I \le I$ and
   $\Lambda(\hat{\theta}) = \rho^2(\hat{\theta}, \ell') I \le I$, Cramér–Rao variance lower
   bounds, $V$-efficiency vs. $\Lambda$-efficiency
   (`varEfficiency_eq_pointEstimatorLambdaEff_of_unbiased`), reparametrization invariance of
   $\Lambda$-efficiency (`genEstimatorLambdaEff_reparam`, `pointEstimatorLambdaEff_reparam`), and
   effective sample size $n(g) = \rho^2 n$ (`effectiveSampleSize`,
   `effectiveSampleSize_loss_eq`).
2. **Pointwise Variance vs. Tangent-Bundle Slope (Section 4.2)**: sufficient-statistic reduction
   `map_sampleMean_iidBivarNormal_eq_bivarNormalSufficient_sampleMean` from $n$ i.i.d. isotropic
   unit-variance bivariate normal draws to `bivarNormalSufficient n μ`, intersecting linear
   submanifolds `bivarM1`, `bivarM2` and tangent circle submanifolds `bivarCircleM1`,
   `bivarCircleM2`, circle loci, constant variances $1 / n$, Fisher informations $n$, correlations,
   squared slopes on both circle manifolds, and limits as $\theta \to 0$ and $R \to \infty$
   (`tendsto_pointEstimatorLambda_bivarCircleM1_radius_atTop`).
3. **Generalized Confidence Intervals (Section 5)**: level-$k$ confidence sets
   `genConfidenceInterval`, invariance under `GenEquiv` and parameter transformations, interval
   connectedness under monotonicity/antitonicity, linear-approximation intervals
   $\hat{\theta} \pm k |b|^{-1}$ (`linearApproxConfidenceInterval_eq_Ioo`,
   `linearApproxConfidenceInterval_eq_Ioo_of_neg`) with $|b|^{-1} = \sqrt{V(\hat{\theta})}$,
   tangent slope $-\sqrt{\Lambda(u)(u(y))}$ at the estimate
   (`deriv_stdGenEstimator_pointToGen_at_estimate`), and non-invariance under nonlinear
   reparametrization (`linearApproxConfidenceInterval_not_reparam_invariant`).
-/

public section

namespace Papers.arxiv_2208_03630

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

section FisherInformationBounds

/-! ### Section 4.1: Product Fisher Information, Correlation Equation, and Efficiency -/

/-- Product i.i.d. sampling measure $P_\theta^{\otimes n}$ on `Fin n → 𝒳`. -/
noncomputable def iidSampleMeasure {𝒳 : Type*} [MeasurableSpace 𝒳]
    (n : ℕ) (P₁ : ℝ → Measure 𝒳) (θ : ℝ) : Measure (Fin n → 𝒳) :=
  Measure.pi fun _ : Fin n ↦ P₁ θ

/-- Definitional unfolding of `iidSampleMeasure`. -/
lemma iidSampleMeasure_def {𝒳 : Type*} [MeasurableSpace 𝒳] (n : ℕ) (P₁ : ℝ → Measure 𝒳) :
    iidSampleMeasure n P₁ = fun θ ↦ Measure.pi fun _ : Fin n ↦ P₁ θ := by rfl

/-- Pointwise evaluation of `iidSampleMeasure`. -/
@[simp, grind =] theorem iidSampleMeasure_apply {𝒳 : Type*} [MeasurableSpace 𝒳]
    (n : ℕ) (P₁ : ℝ → Measure 𝒳) (θ : ℝ) :
    iidSampleMeasure n P₁ θ = Measure.pi fun _ : Fin n ↦ P₁ θ := by rfl

/-- Every i.i.d. product measure of probability measures is a probability measure. -/
instance instIsProbabilityMeasureIidSampleMeasure {𝒳 : Type*} [MeasurableSpace 𝒳]
    (n : ℕ) (P₁ : ℝ → Measure 𝒳) (θ : ℝ) [IsProbabilityMeasure (P₁ θ)] :
    IsProbabilityMeasure (iidSampleMeasure n P₁ θ) := by
  rw [iidSampleMeasure_apply]; infer_instance

/-- Additivity of Fisher information on i.i.d. samples in `ℝ≥0∞`:
$I_{P_1^{\otimes n}}(\theta) = n \, I_{P_1}(\theta)$. -/
theorem fisherInfo_iidSampleMeasure_ennreal {𝒳 : Type*} [MeasurableSpace 𝒳] (n : ℕ)
    {P₁ : ℝ → Measure 𝒳} {θ : ℝ} {u₁ : Lp ℝ 2 (P₁ θ)}
    (hP₁ : InformationTheory.HasScoreAt P₁ θ u₁) :
    InformationTheory.fisherInfo (iidSampleMeasure n P₁) θ =
      (n : ℝ≥0∞) * InformationTheory.fisherInfo P₁ θ := by
  simpa only [iidSampleMeasure_def, Fintype.card_fin] using hP₁.fisherInfo_pi (ι := Fin n)

/-- Additivity of Fisher information on i.i.d. samples in `ℝ`:
$I_{P_1^{\otimes n}}(\theta) = n \, I_{P_1}(\theta)$. -/
theorem fisherInfo_iidSampleMeasure {𝒳 : Type*} [MeasurableSpace 𝒳] (n : ℕ)
    {P₁ : ℝ → Measure 𝒳} {θ : ℝ} {u₁ : Lp ℝ 2 (P₁ θ)}
    (hP₁ : InformationTheory.HasScoreAt P₁ θ u₁) :
    (InformationTheory.fisherInfo (iidSampleMeasure n P₁) θ).toReal =
      n * (InformationTheory.fisherInfo P₁ θ).toReal := by
  rw [fisherInfo_iidSampleMeasure_ennreal n hP₁, ENNReal.toReal_mul, ENNReal.toReal_natCast]

/-- Derivative of an i.i.d. additive log-likelihood $\ell(\theta, y) = \sum_{i=1}^n
\ell_1(\theta, y_i)$ with respect to $\theta$. -/
theorem deriv_sum_logLik_eq {𝒳 : Type*} (n : ℕ) (ℓ₁ : ℝ → 𝒳 → ℝ) {θ : ℝ}
    (hdiff : ∀ x, DifferentiableAt ℝ (fun s ↦ ℓ₁ s x) θ) (y : Fin n → 𝒳) :
    deriv (fun s ↦ ∑ i : Fin n, ℓ₁ s (y i)) θ =
      ∑ i : Fin n, deriv (fun s ↦ ℓ₁ s (y i)) θ := by
  rw [show (fun s ↦ ∑ i : Fin n, ℓ₁ s (y i)) = ∑ i : Fin n, fun s ↦ ℓ₁ s (y i) from
    by ext s; simp]
  exact deriv_sum fun i _ ↦ hdiff (y i)

private lemma covariance_eq_zero_of_variance_eq_zero {𝒴 : Type*} [MeasurableSpace 𝒴]
    {P : Measure 𝒴} [IsFiniteMeasure P] {X Y : 𝒴 → ℝ}
    (hX : MemLp X 2 P) (hvar : variance X P = 0) : cov[X, Y; P] = 0 := by
  have hae : (fun y ↦ (X y - P[X]) ^ 2) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      (hX.sub (memLp_const P[X])).integrable_sq).mp
      ((variance_eq_integral hX.aemeasurable).symm.trans hvar)
  refine integral_eq_zero_of_ae (hae.mono fun y hy ↦ ?_)
  have hy0 : X y - P[X] = 0 := sq_eq_zero_iff.mp hy
  simp [hy0]

private lemma neg_integral_deriv_eq_covariance_of_isGenEstimator {𝒴 : Type*} [MeasurableSpace 𝒴]
    {P : ℝ → Measure 𝒴} {Θ : Set ℝ} {score g : ℝ → 𝒴 → ℝ} {θ : ℝ}
    (hg : IsGenEstimator P Θ score g) (hθ : θ ∈ Θ)
    {u : Lp ℝ 2 (P θ)} (hP : InformationTheory.HasScoreAt P θ u)
    (hscore_ae : (score θ : 𝒴 → ℝ) =ᵐ[P θ] u) :
    -∫ y, deriv (fun s ↦ g s y) θ ∂(P θ) = cov[g θ, u; P θ] := by
  have : IsProbabilityMeasure (P θ) := hP.isProbabilityMeasure
  have hint_eq : ∫ y, g θ y * score θ y ∂(P θ) = ∫ y, g θ y * (u : 𝒴 → ℝ) y ∂(P θ) :=
    integral_congr_ae (hscore_ae.mono fun y hy ↦ by dsimp only; rw [hy])
  rw [hg.fundamental_eq hθ, hint_eq, hP.integral_mul_score_eq_covariance (hg.memLp hθ)]

/-- Correlation equation for generalized estimators:
$-\mathbb{E}_\theta[g'(\theta)] = \rho_{P_\theta}(g(\theta), u)
\sqrt{\mathrm{Var}_{P_\theta}(g(\theta)) \, I_P(\theta)}$. -/
theorem neg_integral_deriv_eq_corr_mul_sqrt {𝒴 : Type*} [MeasurableSpace 𝒴]
    {P : ℝ → Measure 𝒴} {Θ : Set ℝ} {score g : ℝ → 𝒴 → ℝ} {θ : ℝ}
    (hg : IsGenEstimator P Θ score g) (hθ : θ ∈ Θ)
    {u : Lp ℝ 2 (P θ)} (hP : InformationTheory.HasScoreAt P θ u)
    (hscore_ae : (score θ : 𝒴 → ℝ) =ᵐ[P θ] u) :
    -∫ y, deriv (fun s ↦ g s y) θ ∂(P θ) =
      ProbabilityTheory.pearsonCorr (g θ) u (P θ) *
        √(variance (g θ) (P θ) * (InformationTheory.fisherInfo P θ).toReal) := by
  have : IsProbabilityMeasure (P θ) := hP.isProbabilityMeasure
  rw [neg_integral_deriv_eq_covariance_of_isGenEstimator hg hθ hP hscore_ae,
    hP.toReal_fisherInfo_eq_variance, ProbabilityTheory.pearsonCorr_def,
    Real.sqrt_mul (variance_nonneg (g θ) (P θ))]
  rcases eq_or_lt_of_le (variance_nonneg (g θ) (P θ)) with hvg | hvg
  · rw [covariance_eq_zero_of_variance_eq_zero (hg.memLp hθ) hvg.symm]; simp [← hvg]
  rcases eq_or_lt_of_le (variance_nonneg (u : 𝒴 → ℝ) (P θ)) with hvu | hvu
  · rw [covariance_comm, covariance_eq_zero_of_variance_eq_zero (Lp.memLp u) hvu.symm]
    simp [← hvu]
  have h1 : √(variance (g θ) (P θ)) ≠ 0 := (Real.sqrt_pos.mpr hvg).ne'
  have h2 : √(variance (u : 𝒴 → ℝ) (P θ)) ≠ 0 := (Real.sqrt_pos.mpr hvu).ne'
  field_simp [h1, h2]

/-- Standardized correlation equation via `HasScoreAt` quadratic-mean remainder regularity. -/
theorem stdGenEstimator_integral_deriv_eq_neg_corr_mul_sqrt {𝒴 : Type*} [MeasurableSpace 𝒴]
    {P : ℝ → Measure 𝒴} {θ : ℝ} {u : Lp ℝ 2 (P θ)}
    (hP : InformationTheory.HasScoreAt P θ u) {g : ℝ → 𝒴 → ℝ} {g' : 𝒴 → ℝ}
    (hgθ_meas : Measurable (g θ)) (hgθ_lp : ∀ᶠ s in 𝓝 θ, MemLp (g θ) 2 (P s))
    (hgθ_cont : ContinuousAt (fun s ↦ ∫ y, g θ y ^ 2 ∂(P s)) θ)
    (hg'_meas : Measurable g') (hg'_lp : ∀ᶠ s in 𝓝 θ, MemLp g' 2 (P s))
    (hg'_cont : ContinuousAt (fun s ↦ ∫ y, g' y ^ 2 ∂(P s)) θ)
    (hg_lp : ∀ᶠ s in 𝓝 θ, MemLp (g s) 2 (P s))
    (hg_rem : Filter.Tendsto (fun h : ℝ ↦
      h⁻¹ ^ 2 * ∫ y, (g (θ + h) y - g θ y - h * g' y) ^ 2 ∂(P (θ + h)))
      (𝓝[≠] 0) (𝓝 0))
    (hg_mean : ∀ᶠ s in 𝓝 θ, ∫ y, g s y ∂(P s) = 0)
    (hI : 0 < (InformationTheory.fisherInfo P θ).toReal) :
    (∫ y, g' y ∂(P θ)) / √(variance (g θ) (P θ)) =
      -ProbabilityTheory.pearsonCorr (g θ) u (P θ) *
        √((InformationTheory.fisherInfo P θ).toReal) := by
  rw [ProbabilityTheory.pearsonCorr_def]
  exact hP.integral_div_sqrt_variance_eq_neg_corr_mul_sqrt_fisherInfo hgθ_meas hgθ_lp hgθ_cont
    hg'_meas hg'_lp hg'_cont hg_lp hg_rem hg_mean hI

private lemma sq_cov_div_var_eq_sq_corr_mul_var {𝒴 : Type*} [MeasurableSpace 𝒴]
    {P : Measure 𝒴} [IsFiniteMeasure P] {X Y : 𝒴 → ℝ} (hY : MemLp Y 2 P) :
    cov[X, Y; P] ^ 2 / variance X P =
      ProbabilityTheory.pearsonCorr X Y P ^ 2 * variance Y P := by
  rw [ProbabilityTheory.pearsonCorr_def]
  rcases eq_or_lt_of_le (variance_nonneg X P) with hX0 | hXpos
  · simp [← hX0]
  rcases eq_or_lt_of_le (variance_nonneg Y P) with hY0 | hYpos
  · rw [covariance_comm, covariance_eq_zero_of_variance_eq_zero hY hY0.symm]; simp [← hY0]
  have h1 : √(variance X P) ≠ 0 := (Real.sqrt_pos.mpr hXpos).ne'
  have h2 : √(variance Y P) ≠ 0 := (Real.sqrt_pos.mpr hYpos).ne'
  rw [div_pow, mul_pow, Real.sq_sqrt hXpos.le, Real.sq_sqrt hYpos.le]
  field_simp [h1, h2, hXpos.ne', hYpos.ne']

/-- Fisher information slope decomposition for generalized estimators:
$\Lambda(g)(\theta) = \rho_{P_\theta}(g(\theta), u)^2 I_P(\theta)$. -/
theorem genEstimatorLambda_eq_sq_corr_mul_fisherInfo {𝒴 : Type*} [MeasurableSpace 𝒴]
    {P : ℝ → Measure 𝒴} {Θ : Set ℝ} {score g : ℝ → 𝒴 → ℝ} {θ : ℝ}
    (hg : IsGenEstimator P Θ score g) (hθ : θ ∈ Θ)
    {u : Lp ℝ 2 (P θ)} (hP : InformationTheory.HasScoreAt P θ u)
    (hscore_ae : (score θ : 𝒴 → ℝ) =ᵐ[P θ] u) :
    InformationTheory.genEstimatorLambda P g θ =
      ProbabilityTheory.pearsonCorr (g θ) u (P θ) ^ 2 *
        (InformationTheory.fisherInfo P θ).toReal := by
  have : IsProbabilityMeasure (P θ) := hP.isProbabilityMeasure
  rw [InformationTheory.genEstimatorLambda_def, ← neg_sq (∫ y, deriv (fun s ↦ g s y) θ ∂(P θ)),
    neg_integral_deriv_eq_covariance_of_isGenEstimator hg hθ hP hscore_ae,
    hP.toReal_fisherInfo_eq_variance]
  exact sq_cov_div_var_eq_sq_corr_mul_var (Lp.memLp u)

/-- Fisher information upper bound for generalized estimators: $\Lambda(g)(\theta) \le I_P(\theta)$.
-/
theorem genEstimatorLambda_le_fisherInfo {𝒴 : Type*} [MeasurableSpace 𝒴]
    {P : ℝ → Measure 𝒴} {Θ : Set ℝ} {score g : ℝ → 𝒴 → ℝ} {θ : ℝ}
    (hg : IsGenEstimator P Θ score g) (hθ : θ ∈ Θ)
    {u : Lp ℝ 2 (P θ)} (hP : InformationTheory.HasScoreAt P θ u)
    (hscore_ae : (score θ : 𝒴 → ℝ) =ᵐ[P θ] u) :
    InformationTheory.genEstimatorLambda P g θ ≤ (InformationTheory.fisherInfo P θ).toReal := by
  have : IsProbabilityMeasure (P θ) := hP.isProbabilityMeasure
  rw [genEstimatorLambda_eq_sq_corr_mul_fisherInfo hg hθ hP hscore_ae]
  have hcorr : ProbabilityTheory.pearsonCorr (g θ) u (P θ) ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _)
      (ProbabilityTheory.abs_pearsonCorr_le_one (hg.memLp hθ) (Lp.memLp u))
  calc
    ProbabilityTheory.pearsonCorr (g θ) u (P θ) ^ 2 * (InformationTheory.fisherInfo P θ).toReal
      ≤ 1 * (InformationTheory.fisherInfo P θ).toReal :=
        mul_le_mul_of_nonneg_right hcorr ENNReal.toReal_nonneg
    _ = (InformationTheory.fisherInfo P θ).toReal := one_mul _

/-- Attainment of the Fisher information upper bound by the score function:
$\Lambda(u_{\mathrm{param}})(\theta) = I_P(\theta)$. -/
theorem genEstimatorLambda_score_eq_fisherInfo {𝒴 : Type*} [MeasurableSpace 𝒴]
    {P : ℝ → Measure 𝒴} {θ : ℝ} {u : Lp ℝ 2 (P θ)}
    (hP : InformationTheory.HasScoreAt P θ u) {score : ℝ → 𝒴 → ℝ}
    (hI : 0 < (InformationTheory.fisherInfo P θ).toReal)
    (hscore_ae : (score θ : 𝒴 → ℝ) =ᵐ[P θ] u)
    (hscore'_eq : ∫ y, deriv (fun s ↦ score s y) θ ∂(P θ) = -variance u (P θ)) :
    InformationTheory.genEstimatorLambda P score θ = (InformationTheory.fisherInfo P θ).toReal :=
  hP.genEstimatorLambda_eq_fisherInfo_of_score hI hscore_ae hscore'_eq

/-- Fisher information slope decomposition for point estimators:
$\Lambda(\hat{\theta})(\theta) = \rho_{P_\theta}(\hat{\theta}, u)^2 I_P(\theta)$. -/
theorem pointEstimatorLambda_eq_sq_corr_mul_fisherInfo {𝒴 : Type*} [MeasurableSpace 𝒴]
    {P : ℝ → Measure 𝒴} {θ : ℝ} {u : Lp ℝ 2 (P θ)}
    (hP : InformationTheory.HasScoreAt P θ u) {T : 𝒴 → ℝ}
    (hT_meas : Measurable T) (hT_lp : ∀ᶠ s in 𝓝 θ, MemLp T 2 (P s))
    (hT_cont : ContinuousAt (fun s ↦ ∫ y, T y ^ 2 ∂(P s)) θ) :
    InformationTheory.pointEstimatorLambda P T θ =
      ProbabilityTheory.pearsonCorr T u (P θ) ^ 2 *
        (InformationTheory.fisherInfo P θ).toReal := by
  have : IsProbabilityMeasure (P θ) := hP.isProbabilityMeasure
  rw [InformationTheory.pointEstimatorLambda_def,
    hP.deriv_integral_of_continuousAt_integral_sq hT_meas hT_lp hT_cont,
    hP.integral_mul_score_eq_covariance hT_lp.self_of_nhds,
    hP.toReal_fisherInfo_eq_variance]
  exact sq_cov_div_var_eq_sq_corr_mul_var (Lp.memLp u)

/-- Fisher information upper bound for point estimators: $\Lambda(\hat{\theta})(\theta) \le
I_P(\theta)$. -/
theorem pointEstimatorLambda_le_fisherInfo {𝒴 : Type*} [MeasurableSpace 𝒴]
    {P : ℝ → Measure 𝒴} {θ : ℝ} {u : Lp ℝ 2 (P θ)}
    (hP : InformationTheory.HasScoreAt P θ u) {T : 𝒴 → ℝ}
    (hT_meas : Measurable T) (hT_lp : ∀ᶠ s in 𝓝 θ, MemLp T 2 (P s))
    (hT_cont : ContinuousAt (fun s ↦ ∫ y, T y ^ 2 ∂(P s)) θ) :
    InformationTheory.pointEstimatorLambda P T θ ≤ (InformationTheory.fisherInfo P θ).toReal :=
  hP.pointEstimatorLambda_le_fisherInfo hT_meas hT_lp hT_cont

/-- Variance identity and lower bound in terms of correlation and Fisher information: when
$\rho \neq 0$, $I_P(\theta) > 0$, and $\mathrm{Var}_{P_\theta}(\hat{\theta}) > 0$,
$\mathrm{Var}_{P_\theta}(\hat{\theta}) = \frac{(\upsilon'(\theta))^2}{\rho^2 I_P(\theta)} \ge
\frac{(\upsilon'(\theta))^2}{I_P(\theta)}$. -/
theorem variance_eq_sq_deriv_div_sq_corr_mul_fisherInfo {𝒴 : Type*} [MeasurableSpace 𝒴]
    {P : ℝ → Measure 𝒴} {θ : ℝ} {u : Lp ℝ 2 (P θ)}
    (hP : InformationTheory.HasScoreAt P θ u) {T : 𝒴 → ℝ}
    (hT_meas : Measurable T) (hT_lp : ∀ᶠ s in 𝓝 θ, MemLp T 2 (P s))
    (hT_cont : ContinuousAt (fun s ↦ ∫ y, T y ^ 2 ∂(P s)) θ)
    (hcorr : ProbabilityTheory.pearsonCorr T u (P θ) ≠ 0)
    (hI : 0 < (InformationTheory.fisherInfo P θ).toReal)
    (hvar : 0 < variance T (P θ)) :
    variance T (P θ) =
      deriv (meanFunc P T) θ ^ 2 /
        (ProbabilityTheory.pearsonCorr T u (P θ) ^ 2 *
          (InformationTheory.fisherInfo P θ).toReal) ∧
      deriv (meanFunc P T) θ ^ 2 / (InformationTheory.fisherInfo P θ).toReal ≤
        variance T (P θ) := by
  have : IsProbabilityMeasure (P θ) := hP.isProbabilityMeasure
  have hlam := pointEstimatorLambda_eq_sq_corr_mul_fisherInfo hP hT_meas hT_lp hT_cont
  rw [InformationTheory.pointEstimatorLambda_def] at hlam
  have hdenom :
      ProbabilityTheory.pearsonCorr T u (P θ) ^ 2 *
        (InformationTheory.fisherInfo P θ).toReal ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hcorr) hI.ne'
  have hderiv_eq : deriv (meanFunc P T) θ = deriv (fun t ↦ ∫ x, T x ∂(P t)) θ := by
    rw [meanFunc_def]
  have hveq : variance T (P θ) =
      deriv (meanFunc P T) θ ^ 2 /
        (ProbabilityTheory.pearsonCorr T u (P θ) ^ 2 *
          (InformationTheory.fisherInfo P θ).toReal) := by
    rw [div_eq_iff hvar.ne'] at hlam
    rw [hderiv_eq, eq_div_iff hdenom]; linarith
  refine ⟨hveq, ?_⟩
  rw [hderiv_eq, div_le_iff₀ hI]
  exact hP.sq_deriv_le_variance_mul_fisherInfo hT_meas hT_lp hT_cont EventuallyEq.rfl

/-- Unconditional Cramér–Rao variance lower bound for general biased estimators
(without $\rho \neq 0$): $(\upsilon'(\theta))^2 / I_P(\theta) \le \mathrm{Var}_{P_\theta}(T)$
whenever $I_P(\theta) > 0$. -/
theorem sq_deriv_div_fisherInfo_le_variance {𝒴 : Type*} [MeasurableSpace 𝒴]
    {P : ℝ → Measure 𝒴} {θ : ℝ} {u : Lp ℝ 2 (P θ)}
    (hP : InformationTheory.HasScoreAt P θ u) {T : 𝒴 → ℝ}
    (hT_meas : Measurable T) (hT_lp : ∀ᶠ s in 𝓝 θ, MemLp T 2 (P s))
    (hT_cont : ContinuousAt (fun s ↦ ∫ y, T y ^ 2 ∂(P s)) θ)
    (hI : 0 < (InformationTheory.fisherInfo P θ).toReal) :
    deriv (meanFunc P T) θ ^ 2 / (InformationTheory.fisherInfo P θ).toReal ≤
      variance T (P θ) := by
  have hderiv_eq : deriv (meanFunc P T) θ = deriv (fun t ↦ ∫ x, T x ∂(P t)) θ := by
    rw [meanFunc_def]
  rw [hderiv_eq, div_le_iff₀ hI]
  exact hP.sq_deriv_le_variance_mul_fisherInfo hT_meas hT_lp hT_cont EventuallyEq.rfl

/-- Unbiased Cramér–Rao lower bound: if $\mathbb{E}_{P_s}[T] = s$ near $\theta$, then
$I_P(\theta)^{-1} \le \mathrm{Var}_{P_\theta}(T)$. -/
theorem inv_fisherInfo_le_variance_of_unbiased {𝒴 : Type*} [MeasurableSpace 𝒴]
    {P : ℝ → Measure 𝒴} {θ : ℝ} {u : Lp ℝ 2 (P θ)}
    (hP : InformationTheory.HasScoreAt P θ u) {T : 𝒴 → ℝ}
    (hT_meas : Measurable T) (hT_lp : ∀ᶠ s in 𝓝 θ, MemLp T 2 (P s))
    (hT_cont : ContinuousAt (fun s ↦ ∫ y, T y ^ 2 ∂(P s)) θ)
    (hunb : ∀ᶠ s in 𝓝 θ, meanFunc P T s = s) :
    (InformationTheory.fisherInfo P θ).toReal⁻¹ ≤ variance T (P θ) := by
  rw [inv_eq_one_div]
  exact hP.inv_fisherInfo_le_variance_of_unbiased hT_meas hT_lp hT_cont
    (hunb.mono fun s hs ↦ by rwa [← meanFunc_apply])

/-- Variance efficiency $\mathrm{Eff}^V(\hat{\theta}) = I_P(\theta)^{-1} /
\mathrm{Var}_{P_\theta}(\hat{\theta})$ of an estimator. -/
noncomputable def varEfficiency {𝒴 : Type*} [MeasurableSpace 𝒴]
    (P : ℝ → Measure 𝒴) (u : 𝒴 → ℝ) (θ : ℝ) : ℝ :=
  (InformationTheory.fisherInfo P θ).toReal⁻¹ / variance u (P θ)

/-- Definitional unfolding of `varEfficiency`. -/
lemma varEfficiency_def {𝒴 : Type*} [MeasurableSpace 𝒴]
    (P : ℝ → Measure 𝒴) (u : 𝒴 → ℝ) (θ : ℝ) :
    varEfficiency P u θ = (InformationTheory.fisherInfo P θ).toReal⁻¹ / variance u (P θ) := by rfl

/-- Pointwise evaluation of `varEfficiency`. -/
@[simp, grind =]
theorem varEfficiency_apply {𝒴 : Type*} [MeasurableSpace 𝒴]
    (P : ℝ → Measure 𝒴) (u : 𝒴 → ℝ) (θ : ℝ) :
    varEfficiency P u θ = (InformationTheory.fisherInfo P θ).toReal⁻¹ / variance u (P θ) := by rfl

/-- $\Lambda$-efficiency of a generalized estimator equals its squared correlation with the score:
$\mathrm{Eff}^\Lambda(g) = \rho_{P_\theta}(g(\theta), u)^2$. -/
theorem genEstimatorLambdaEff_eq_sq_corr {𝒴 : Type*} [MeasurableSpace 𝒴]
    {P : ℝ → Measure 𝒴} {Θ : Set ℝ} {score g : ℝ → 𝒴 → ℝ} {θ : ℝ}
    (hg : IsGenEstimator P Θ score g) (hθ : θ ∈ Θ)
    {u : Lp ℝ 2 (P θ)} (hP : InformationTheory.HasScoreAt P θ u)
    (hscore_ae : (score θ : 𝒴 → ℝ) =ᵐ[P θ] u) :
    InformationTheory.genEstimatorLambdaEff P g θ =
      ProbabilityTheory.pearsonCorr (g θ) u (P θ) ^ 2 := by
  rw [InformationTheory.genEstimatorLambdaEff_def,
    genEstimatorLambda_eq_sq_corr_mul_fisherInfo hg hθ hP hscore_ae]
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := InformationTheory.fisherInfo P θ)) with
    hI0 | hIpos
  · rw [← hI0, div_zero, ProbabilityTheory.pearsonCorr_def, ← hP.toReal_fisherInfo_eq_variance,
      ← hI0]
    simp
  · exact mul_div_cancel_right₀ _ hIpos.ne'

/-- $\Lambda$-efficiency of a generalized estimator is bounded above by $1$. -/
theorem genEstimatorLambdaEff_le_one {𝒴 : Type*} [MeasurableSpace 𝒴]
    {P : ℝ → Measure 𝒴} {Θ : Set ℝ} {score g : ℝ → 𝒴 → ℝ} {θ : ℝ}
    (hg : IsGenEstimator P Θ score g) (hθ : θ ∈ Θ)
    {u : Lp ℝ 2 (P θ)} (hP : InformationTheory.HasScoreAt P θ u)
    (hscore_ae : (score θ : 𝒴 → ℝ) =ᵐ[P θ] u) :
    InformationTheory.genEstimatorLambdaEff P g θ ≤ 1 := by
  have : IsProbabilityMeasure (P θ) := hP.isProbabilityMeasure
  rw [genEstimatorLambdaEff_eq_sq_corr hg hθ hP hscore_ae, ← sq_abs]
  exact pow_le_one₀ (abs_nonneg _)
    (ProbabilityTheory.abs_pearsonCorr_le_one (hg.memLp hθ) (Lp.memLp u))

/-- $\Lambda$-efficiency of a point estimator equals its squared correlation with the score:
$\mathrm{Eff}^\Lambda(\hat{\theta}) = \rho_{P_\theta}(\hat{\theta}, u)^2$. -/
theorem pointEstimatorLambdaEff_eq_sq_corr {𝒴 : Type*} [MeasurableSpace 𝒴]
    {P : ℝ → Measure 𝒴} {θ : ℝ} {u : Lp ℝ 2 (P θ)}
    (hP : InformationTheory.HasScoreAt P θ u) {T : 𝒴 → ℝ}
    (hT_meas : Measurable T) (hT_lp : ∀ᶠ s in 𝓝 θ, MemLp T 2 (P s))
    (hT_cont : ContinuousAt (fun s ↦ ∫ y, T y ^ 2 ∂(P s)) θ) :
    InformationTheory.pointEstimatorLambdaEff P T θ =
      ProbabilityTheory.pearsonCorr T u (P θ) ^ 2 := by
  rw [InformationTheory.pointEstimatorLambdaEff_def,
    pointEstimatorLambda_eq_sq_corr_mul_fisherInfo hP hT_meas hT_lp hT_cont]
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := InformationTheory.fisherInfo P θ)) with
    hI0 | hIpos
  · rw [← hI0, div_zero, ProbabilityTheory.pearsonCorr_def, ← hP.toReal_fisherInfo_eq_variance,
      ← hI0]
    simp
  · exact mul_div_cancel_right₀ _ hIpos.ne'

/-- $\Lambda$-efficiency of a point estimator is bounded above by $1$. -/
theorem pointEstimatorLambdaEff_le_one {𝒴 : Type*} [MeasurableSpace 𝒴]
    {P : ℝ → Measure 𝒴} {θ : ℝ} {u : Lp ℝ 2 (P θ)}
    (hP : InformationTheory.HasScoreAt P θ u) {T : 𝒴 → ℝ}
    (hT_meas : Measurable T) (hT_lp : ∀ᶠ s in 𝓝 θ, MemLp T 2 (P s))
    (hT_cont : ContinuousAt (fun s ↦ ∫ y, T y ^ 2 ∂(P s)) θ) :
    InformationTheory.pointEstimatorLambdaEff P T θ ≤ 1 := by
  have : IsProbabilityMeasure (P θ) := hP.isProbabilityMeasure
  rw [pointEstimatorLambdaEff_eq_sq_corr hP hT_meas hT_lp hT_cont, ← sq_abs]
  exact pow_le_one₀ (abs_nonneg _)
    (ProbabilityTheory.abs_pearsonCorr_le_one hT_lp.self_of_nhds (Lp.memLp u))

/-- Coincidence of $V$-efficiency and $\Lambda$-efficiency for locally unbiased point estimators:
$\mathrm{Eff}^V(\hat{\theta}) = \mathrm{Eff}^\Lambda(\hat{\theta})$. -/
theorem varEfficiency_eq_pointEstimatorLambdaEff_of_unbiased {𝒴 : Type*} [MeasurableSpace 𝒴]
    {P : ℝ → Measure 𝒴} {u : 𝒴 → ℝ} {θ : ℝ}
    (hunb : ∀ᶠ s in 𝓝 θ, meanFunc P u s = s) :
    varEfficiency P u θ = InformationTheory.pointEstimatorLambdaEff P u θ := by
  rw [varEfficiency_def, InformationTheory.pointEstimatorLambdaEff_def,
    InformationTheory.pointEstimatorLambda_of_unbiased
      (hunb.mono fun s hs ↦ by rwa [← meanFunc_apply]),
    div_eq_mul_inv, div_eq_mul_inv, mul_comm]

/-- Coincidence of $V$-efficiency with squared correlation $\rho^2(\hat{\theta}, u)$ for locally
unbiased estimators. -/
theorem varEfficiency_eq_sq_corr_of_unbiased {𝒴 : Type*} [MeasurableSpace 𝒴]
    {P : ℝ → Measure 𝒴} {θ : ℝ} {score : Lp ℝ 2 (P θ)}
    (hP : InformationTheory.HasScoreAt P θ score) {u : 𝒴 → ℝ}
    (hu_meas : Measurable u) (hu_lp : ∀ᶠ s in 𝓝 θ, MemLp u 2 (P s))
    (hu_cont : ContinuousAt (fun s ↦ ∫ y, u y ^ 2 ∂(P s)) θ)
    (hunb : ∀ᶠ s in 𝓝 θ, meanFunc P u s = s) :
    varEfficiency P u θ = ProbabilityTheory.pearsonCorr u score (P θ) ^ 2 := by
  rw [varEfficiency_eq_pointEstimatorLambdaEff_of_unbiased hunb,
    pointEstimatorLambdaEff_eq_sq_corr hP hu_meas hu_lp hu_cont]

/-- Real Fisher information transforms by $\tau'(\xi)^2$ under $\theta = \tau(\xi)$. -/
theorem toReal_fisherInfo_reparam {𝒴 : Type*} [MeasurableSpace 𝒴]
    {PΞ PΘ : ℝ → Measure 𝒴} {τ : ℝ → ℝ} {τ'ξ ξ : ℝ}
    (hP_eq : PΞ =ᶠ[𝓝 ξ] fun s ↦ PΘ (τ s)) (hτ : HasDerivAt τ τ'ξ ξ)
    {u : Lp ℝ 2 (PΘ (τ ξ))} (hP : InformationTheory.HasScoreAt PΘ (τ ξ) u) :
    (InformationTheory.fisherInfo PΞ ξ).toReal =
      τ'ξ ^ 2 * (InformationTheory.fisherInfo PΘ (τ ξ)).toReal := by
  rw [InformationTheory.fisherInfo_congr_nhds hP_eq,
    hP.fisherInfo_comp_hasDerivAt hτ, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sq_nonneg τ'ξ)]

/-- Reparametrization invariance of $\Lambda$-efficiency for generalized estimators: under
$\theta = \tau(\xi)$ with $\tau'(\xi) \neq 0$,
$\mathrm{Eff}^\Lambda_{P_\Xi}(g_\Xi)(\xi) =
  \mathrm{Eff}^\Lambda_{P_\Theta}(g_\Theta)(\tau(\xi))$. -/
theorem genEstimatorLambdaEff_reparam
    {𝒴 : Type*} [MeasurableSpace 𝒴] {PΞ PΘ : ℝ → Measure 𝒴}
    {gΞ gΘ : ℝ → 𝒴 → ℝ} {τ : ℝ → ℝ} {τ'ξ ξ : ℝ}
    (hP_eq : PΞ =ᶠ[𝓝 ξ] fun s ↦ PΘ (τ s))
    (hg : ∀ᶠ s in 𝓝 ξ, ∀ y, gΞ s y = gΘ (τ s) y)
    (hτ : HasDerivAt τ τ'ξ ξ)
    (hτ' : τ'ξ ≠ 0)
    (hgΘ_diff : ∀ y, DifferentiableAt ℝ (fun θ ↦ gΘ θ y) (τ ξ))
    {u : Lp ℝ 2 (PΘ (τ ξ))}
    (hP : InformationTheory.HasScoreAt PΘ (τ ξ) u) :
    InformationTheory.genEstimatorLambdaEff PΞ gΞ ξ =
      InformationTheory.genEstimatorLambdaEff PΘ gΘ (τ ξ) := by
  have hnum := genEstimatorLambda_reparam_tensor hP_eq.self_of_nhds hg hτ hgΘ_diff
  have hfi := toReal_fisherInfo_reparam hP_eq hτ hP
  rw [InformationTheory.genEstimatorLambdaEff_def,
    InformationTheory.genEstimatorLambdaEff_def, hnum, hfi]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hτ')

/-- Reparametrization invariance of $\Lambda$-efficiency for point estimators: under
$\theta = \tau(\xi)$ with $\tau'(\xi) \neq 0$,
$\mathrm{Eff}^\Lambda_{P_\Xi}(u)(\xi) = \mathrm{Eff}^\Lambda_{P_\Theta}(u)(\tau(\xi))$. -/
theorem pointEstimatorLambdaEff_reparam
    {𝒴 : Type*} [MeasurableSpace 𝒴] {PΞ PΘ : ℝ → Measure 𝒴}
    {u : 𝒴 → ℝ} {τ : ℝ → ℝ} {τ'ξ ξ : ℝ}
    (hP_eq : PΞ =ᶠ[𝓝 ξ] fun s ↦ PΘ (τ s))
    (hτ : HasDerivAt τ τ'ξ ξ)
    (hτ' : τ'ξ ≠ 0)
    (hd : DifferentiableAt ℝ (meanFunc PΘ u) (τ ξ))
    {uScore : Lp ℝ 2 (PΘ (τ ξ))}
    (hP : InformationTheory.HasScoreAt PΘ (τ ξ) uScore) :
    InformationTheory.pointEstimatorLambdaEff PΞ u ξ =
      InformationTheory.pointEstimatorLambdaEff PΘ u (τ ξ) := by
  have hmean_ev : meanFunc PΞ u =ᶠ[𝓝 ξ] fun s ↦ meanFunc PΘ u (τ s) := by
    filter_upwards [hP_eq] with s hs
    rw [meanFunc_apply, meanFunc_apply, hs]
  have hderiv : deriv (meanFunc PΞ u) ξ = deriv (meanFunc PΘ u) (τ ξ) * τ'ξ :=
    ((hd.hasDerivAt.comp ξ hτ).congr_of_eventuallyEq hmean_ev).deriv
  have hlam : InformationTheory.pointEstimatorLambda PΞ u ξ =
      τ'ξ ^ 2 * InformationTheory.pointEstimatorLambda PΘ u (τ ξ) := by
    rw [InformationTheory.pointEstimatorLambda_def, InformationTheory.pointEstimatorLambda_def,
      ← meanFunc_def PΞ u, ← meanFunc_def PΘ u, hderiv, hP_eq.self_of_nhds]
    ring
  have hfi := toReal_fisherInfo_reparam hP_eq hτ hP
  rw [InformationTheory.pointEstimatorLambdaEff_def,
    InformationTheory.pointEstimatorLambdaEff_def, hlam, hfi]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hτ')

/-- Effective sample size $n(g) = n \, \mathrm{Eff}^\Lambda(g)$ of a generalized estimator $g$ on
an i.i.d. sample of size $n$. -/
noncomputable def effectiveSampleSize {𝒳 : Type*} [MeasurableSpace 𝒳] (n : ℕ)
    (P₁ : ℝ → Measure 𝒳) (g : ℝ → (Fin n → 𝒳) → ℝ) (θ : ℝ) : ℝ :=
  n * InformationTheory.genEstimatorLambdaEff (iidSampleMeasure n P₁) g θ

/-- Definitional unfolding of `effectiveSampleSize`. -/
lemma effectiveSampleSize_def {𝒳 : Type*} [MeasurableSpace 𝒳] (n : ℕ)
    (P₁ : ℝ → Measure 𝒳) (g : ℝ → (Fin n → 𝒳) → ℝ) (θ : ℝ) :
    effectiveSampleSize n P₁ g θ =
      n * InformationTheory.genEstimatorLambdaEff (iidSampleMeasure n P₁) g θ := by rfl

/-- Pointwise evaluation of `effectiveSampleSize`. -/
@[simp, grind =]
theorem effectiveSampleSize_apply {𝒳 : Type*} [MeasurableSpace 𝒳] (n : ℕ)
    (P₁ : ℝ → Measure 𝒳) (g : ℝ → (Fin n → 𝒳) → ℝ) (θ : ℝ) :
    effectiveSampleSize n P₁ g θ =
      n * InformationTheory.genEstimatorLambdaEff (iidSampleMeasure n P₁) g θ := by rfl

/-- Effective sample size formula $n(g) = \rho^2(g, \ell') \, n$. -/
theorem effectiveSampleSize_eq_mul_sq_corr {𝒳 : Type*} [MeasurableSpace 𝒳] (n : ℕ)
    {P₁ : ℝ → Measure 𝒳} {Θ : Set ℝ} {score g : ℝ → (Fin n → 𝒳) → ℝ} {θ : ℝ}
    (hg : IsGenEstimator (iidSampleMeasure n P₁) Θ score g) (hθ : θ ∈ Θ)
    {u : Lp ℝ 2 (iidSampleMeasure n P₁ θ)}
    (hP : InformationTheory.HasScoreAt (iidSampleMeasure n P₁) θ u)
    (hscore_ae : (score θ : (Fin n → 𝒳) → ℝ) =ᵐ[iidSampleMeasure n P₁ θ] u) :
    effectiveSampleSize n P₁ g θ =
      ProbabilityTheory.pearsonCorr (g θ) u (iidSampleMeasure n P₁ θ) ^ 2 * n := by
  rw [effectiveSampleSize_apply, genEstimatorLambdaEff_eq_sq_corr hg hθ hP hscore_ae, mul_comm]

/-- Squared slope on i.i.d. samples in terms of effective sample size:
$\Lambda_n(g)(\theta) = n(g) \, I_1(\theta)$. -/
theorem genEstimatorLambda_iid_eq_effectiveSampleSize_mul {𝒳 : Type*} [MeasurableSpace 𝒳] (n : ℕ)
    (hn : 1 ≤ n) {P₁ : ℝ → Measure 𝒳} {θ : ℝ} {u₁ : Lp ℝ 2 (P₁ θ)}
    (hP₁ : InformationTheory.HasScoreAt P₁ θ u₁)
    (hI₁ : 0 < (InformationTheory.fisherInfo P₁ θ).toReal)
    (g : ℝ → (Fin n → 𝒳) → ℝ) :
    InformationTheory.genEstimatorLambda (iidSampleMeasure n P₁) g θ =
      effectiveSampleSize n P₁ g θ * (InformationTheory.fisherInfo P₁ θ).toReal := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [effectiveSampleSize_apply, InformationTheory.genEstimatorLambdaEff_def,
    fisherInfo_iidSampleMeasure n hP₁]
  field_simp [hn_pos.ne', hI₁.ne']

/-- Observation loss and Fisher information loss of using $g$ rather than the score on $n$ i.i.d.
observations: $n - n(g) = (1 - \rho^2) n$ and
$I_n(\theta) - \Lambda_n(g)(\theta) = (n - n(g)) I_1(\theta) = (1 - \rho^2) n I_1(\theta)$. -/
theorem effectiveSampleSize_loss_eq {𝒳 : Type*} [MeasurableSpace 𝒳] (n : ℕ) (hn : 1 ≤ n)
    {P₁ : ℝ → Measure 𝒳} {Θ : Set ℝ} {score g : ℝ → (Fin n → 𝒳) → ℝ} {θ : ℝ}
    (hg : IsGenEstimator (iidSampleMeasure n P₁) Θ score g) (hθ : θ ∈ Θ)
    {u₁ : Lp ℝ 2 (P₁ θ)} (hP₁ : InformationTheory.HasScoreAt P₁ θ u₁)
    (hI₁ : 0 < (InformationTheory.fisherInfo P₁ θ).toReal)
    {u : Lp ℝ 2 (iidSampleMeasure n P₁ θ)}
    (hP : InformationTheory.HasScoreAt (iidSampleMeasure n P₁) θ u)
    (hscore_ae : (score θ : (Fin n → 𝒳) → ℝ) =ᵐ[iidSampleMeasure n P₁ θ] u) :
    ((n : ℝ) - effectiveSampleSize n P₁ g θ =
        (1 - ProbabilityTheory.pearsonCorr (g θ) u (iidSampleMeasure n P₁ θ) ^ 2) * n) ∧
      ((InformationTheory.fisherInfo (iidSampleMeasure n P₁) θ).toReal -
          InformationTheory.genEstimatorLambda (iidSampleMeasure n P₁) g θ =
        ((n : ℝ) - effectiveSampleSize n P₁ g θ) * (InformationTheory.fisherInfo P₁ θ).toReal) ∧
      ((InformationTheory.fisherInfo (iidSampleMeasure n P₁) θ).toReal -
          InformationTheory.genEstimatorLambda (iidSampleMeasure n P₁) g θ =
        (1 - ProbabilityTheory.pearsonCorr (g θ) u (iidSampleMeasure n P₁ θ) ^ 2) * n *
          (InformationTheory.fisherInfo P₁ θ).toReal) := by
  have hng := effectiveSampleSize_eq_mul_sq_corr n hg hθ hP hscore_ae
  have hobs : (n : ℝ) - effectiveSampleSize n P₁ g θ =
      (1 - ProbabilityTheory.pearsonCorr (g θ) u (iidSampleMeasure n P₁ θ) ^ 2) * n := by
    rw [hng]; ring
  have hfi : (InformationTheory.fisherInfo (iidSampleMeasure n P₁) θ).toReal -
      InformationTheory.genEstimatorLambda (iidSampleMeasure n P₁) g θ =
      ((n : ℝ) - effectiveSampleSize n P₁ g θ) * (InformationTheory.fisherInfo P₁ θ).toReal := by
    rw [fisherInfo_iidSampleMeasure n hP₁,
      genEstimatorLambda_iid_eq_effectiveSampleSize_mul n hn hP₁ hI₁ g]; ring
  exact ⟨hobs, hfi, by rw [hfi, hobs]⟩

end FisherInformationBounds

section BivariateNormalPointwiseVariance

/-! ### Section 4.2: Pointwise Variance vs. Tangent-Bundle Slope on Bivariate Normal Submanifolds -/

/-- Minimal sufficient statistic distribution $N(\mu_1, 1/n) \otimes N(\mu_2, 1/n)$ for $n$
independent observations from an isotropic unit-variance bivariate normal model with mean $\mu$. -/
noncomputable def bivarNormalSufficient (n : ℕ) (μ : ℝ × ℝ) : Measure (ℝ × ℝ) :=
  (ProbabilityTheory.gaussianReal μ.1 (1 / n : ℝ≥0)).prod
    (ProbabilityTheory.gaussianReal μ.2 (1 / n : ℝ≥0))

/-- Definitional unfolding of `bivarNormalSufficient`. -/
lemma bivarNormalSufficient_def (n : ℕ) : bivarNormalSufficient n = fun μ : ℝ × ℝ ↦
    (ProbabilityTheory.gaussianReal μ.1 (1 / n : ℝ≥0)).prod
      (ProbabilityTheory.gaussianReal μ.2 (1 / n : ℝ≥0)) := by rfl

/-- Pointwise evaluation of `bivarNormalSufficient`. -/
@[simp, grind =] theorem bivarNormalSufficient_apply (n : ℕ) (μ : ℝ × ℝ) :
    bivarNormalSufficient n μ = (ProbabilityTheory.gaussianReal μ.1 (1 / n : ℝ≥0)).prod
      (ProbabilityTheory.gaussianReal μ.2 (1 / n : ℝ≥0)) := by rfl

/-- Every `bivarNormalSufficient n μ` is a probability measure. -/
instance instIsProbabilityMeasureBivarNormalSufficient (n : ℕ) (μ : ℝ × ℝ) :
    IsProbabilityMeasure (bivarNormalSufficient n μ) := by
  rw [bivarNormalSufficient_apply]; infer_instance

private lemma map_prod_prod_comm {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (μ₁ : Measure α) (μ₂ : Measure β) (μ₃ : Measure γ) (μ₄ : Measure δ)
    [SFinite μ₁] [SFinite μ₂] [SFinite μ₃] [SFinite μ₄] :
    ((μ₁.prod μ₂).prod (μ₃.prod μ₄)).map (fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))) =
      (μ₁.prod μ₃).prod (μ₂.prod μ₄) := by
  have h1 := MeasureTheory.measurePreserving_prodAssoc μ₁ μ₂ (μ₃.prod μ₄)
  have h2 := (MeasurePreserving.id μ₁).prod
    ((MeasureTheory.measurePreserving_prodAssoc μ₂ μ₃ μ₄).symm MeasurableEquiv.prodAssoc)
  have h3 := (MeasurePreserving.id μ₁).prod
    ((Measure.measurePreserving_swap (μ := μ₂) (ν := μ₃)).prod (MeasurePreserving.id μ₄))
  have h4 := (MeasurePreserving.id μ₁).prod
    (MeasureTheory.measurePreserving_prodAssoc μ₃ μ₂ μ₄)
  have h5 := (MeasureTheory.measurePreserving_prodAssoc μ₁ μ₃ (μ₂.prod μ₄)).symm
    MeasurableEquiv.prodAssoc
  exact (h5.comp (h4.comp (h3.comp (h2.comp h1)))).map_eq

private lemma map_sum_iidBivarNormal (n : ℕ) (μ : ℝ × ℝ) :
    (Measure.pi fun _ : Fin n ↦ bivarNormalSufficient 1 μ).map
        (fun x : Fin n → ℝ × ℝ ↦ (∑ i : Fin n, (x i).1, ∑ i : Fin n, (x i).2)) =
      (gaussianReal (n * μ.1) n).prod (gaussianReal (n * μ.2) n) := by
  induction n with
  | zero =>
    have hconst : (fun x : Fin 0 → ℝ × ℝ ↦ (∑ i : Fin 0, (x i).1, ∑ i : Fin 0, (x i).2)) =
        fun _ ↦ ((0, 0) : ℝ × ℝ) := by
      ext x <;> simp
    rw [hconst, Measure.map_const, measure_univ, one_smul]
    simp [Measure.dirac_prod_dirac]
  | succ n ih =>
    have hmp := (MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (n + 1) ↦ bivarNormalSufficient 1 μ) 0).map_eq
    let f₁ : (ℝ × ℝ) × (Fin n → ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) :=
      Prod.map id (fun y : Fin n → ℝ × ℝ ↦ (∑ i : Fin n, (y i).1, ∑ i : Fin n, (y i).2))
    let f₂ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ := fun p ↦ (p.1.1 + p.2.1, p.1.2 + p.2.2)
    have hmeas_sum_n : Measurable (fun y : Fin n → ℝ × ℝ ↦
        (∑ i : Fin n, (y i).1, ∑ i : Fin n, (y i).2)) := by fun_prop
    have hf₁_meas : Measurable f₁ := measurable_id.prodMap hmeas_sum_n
    have hf₂_meas : Measurable f₂ := by fun_prop
    have hcomp_eq : (fun x : Fin (n + 1) → ℝ × ℝ ↦
        (∑ i : Fin (n + 1), (x i).1, ∑ i : Fin (n + 1), (x i).2)) =
        f₂ ∘ f₁ ∘ MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ × ℝ) 0 := by
      ext x
      · simp [f₂, f₁, Fin.sum_univ_succ, Fin.tail]
      · simp [f₂, f₁, Fin.sum_univ_succ, Fin.tail]
    rw [hcomp_eq, ← Measure.map_map hf₂_meas
        (hf₁_meas.comp (MeasurableEquiv.piFinSuccAbove _ 0).measurable),
      ← Measure.map_map hf₁_meas (MeasurableEquiv.piFinSuccAbove _ 0).measurable, hmp]
    have hmap₁ : ((bivarNormalSufficient 1 μ).prod
        (Measure.pi fun _ : Fin n ↦ bivarNormalSufficient 1 μ)).map f₁ =
        ((gaussianReal μ.1 1).prod (gaussianReal μ.2 1)).prod
          ((gaussianReal (n * μ.1) n).prod (gaussianReal (n * μ.2) n)) := by
      dsimp only [f₁]
      rw [← Measure.map_prod_map _ _ measurable_id hmeas_sum_n,
        Measure.map_id, ih, bivarNormalSufficient_apply]
      simp
    rw [hmap₁]
    let swap : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) :=
      fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))
    let g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ :=
      Prod.map (fun p : ℝ × ℝ ↦ p.1 + p.2) (fun q : ℝ × ℝ ↦ q.1 + q.2)
    have hf₂_comm : f₂ = g ∘ swap := rfl
    have hswap_meas : Measurable swap := by fun_prop
    have hadd_meas : Measurable (fun p : ℝ × ℝ ↦ p.1 + p.2) := by fun_prop
    rw [hf₂_comm, ← Measure.map_map (hadd_meas.prodMap hadd_meas) hswap_meas,
      map_prod_prod_comm]
    rw [← Measure.map_prod_map _ _ hadd_meas hadd_meas]
    change ((gaussianReal μ.1 1) ∗ (gaussianReal (n * μ.1) n)).prod
        ((gaussianReal μ.2 1) ∗ (gaussianReal (n * μ.2) n)) =
      (gaussianReal (((n + 1 : ℕ) : ℝ) * μ.1) (n + 1 : ℕ)).prod
        (gaussianReal (((n + 1 : ℕ) : ℝ) * μ.2) (n + 1 : ℕ))
    rw [gaussianReal_conv_gaussianReal, gaussianReal_conv_gaussianReal]
    push_cast
    ring_nf

/-- Pushing forward $n$ i.i.d. isotropic unit-variance bivariate normal draws by the sample mean
yields the minimal sufficient statistic distribution `bivarNormalSufficient n μ`. -/
theorem map_sampleMean_iidBivarNormal_eq_bivarNormalSufficient
    {n : ℕ} (hn : 0 < n) (μ : ℝ × ℝ) :
    (Measure.pi fun _ : Fin n ↦ bivarNormalSufficient 1 μ).map
        (fun x : Fin n → ℝ × ℝ ↦
          ((n : ℝ)⁻¹ * ∑ i : Fin n, (x i).1, (n : ℝ)⁻¹ * ∑ i : Fin n, (x i).2)) =
      bivarNormalSufficient n μ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmeas_sum : Measurable (fun x : Fin n → ℝ × ℝ ↦
      (∑ i : Fin n, (x i).1, ∑ i : Fin n, (x i).2)) := by fun_prop
  have hmeas_mul : Measurable ((n : ℝ)⁻¹ * ·) := measurable_const_mul (n : ℝ)⁻¹
  have hmeas_scale : Measurable (Prod.map ((n : ℝ)⁻¹ * ·) ((n : ℝ)⁻¹ * ·)) :=
    hmeas_mul.prodMap hmeas_mul
  have hcomp : (fun x : Fin n → ℝ × ℝ ↦
      ((n : ℝ)⁻¹ * ∑ i : Fin n, (x i).1, (n : ℝ)⁻¹ * ∑ i : Fin n, (x i).2)) =
      Prod.map ((n : ℝ)⁻¹ * ·) ((n : ℝ)⁻¹ * ·) ∘
        (fun x : Fin n → ℝ × ℝ ↦ (∑ i : Fin n, (x i).1, ∑ i : Fin n, (x i).2)) := rfl
  rw [hcomp, ← Measure.map_map hmeas_scale hmeas_sum, map_sum_iidBivarNormal,
    ← Measure.map_prod_map _ _ hmeas_mul hmeas_mul,
    gaussianReal_map_const_mul, gaussianReal_map_const_mul, bivarNormalSufficient_apply]
  have hmean₁ : (n : ℝ)⁻¹ * ((n : ℝ) * μ.1) = μ.1 := by field_simp [hn_pos.ne']
  have hmean₂ : (n : ℝ)⁻¹ * ((n : ℝ) * μ.2) = μ.2 := by field_simp [hn_pos.ne']
  have hvar : (NNReal.mk ((n : ℝ)⁻¹ ^ 2) (sq_nonneg _) : ℝ≥0) * (n : ℝ≥0) = (1 / n : ℝ≥0) := by
    ext; push_cast; field_simp [hn_pos.ne']
  rw [hmean₁, hmean₂, hvar]

/-- Pushing forward $n$ i.i.d. isotropic unit-variance bivariate normal draws by
`ProbabilityTheory.sampleMean` yields `bivarNormalSufficient n μ`. -/
theorem map_sampleMean_iidBivarNormal_eq_bivarNormalSufficient_sampleMean
    {n : ℕ} (hn : 0 < n) (μ : ℝ × ℝ) :
    (Measure.pi fun _ : Fin n ↦ bivarNormalSufficient 1 μ).map
        (fun x : Fin n → ℝ × ℝ ↦
          (ProbabilityTheory.sampleMean (fun i ↦ (x i).1),
            ProbabilityTheory.sampleMean (fun i ↦ (x i).2))) =
      bivarNormalSufficient n μ := by
  have heq : (fun x : Fin n → ℝ × ℝ ↦
      (ProbabilityTheory.sampleMean (fun i ↦ (x i).1),
        ProbabilityTheory.sampleMean (fun i ↦ (x i).2))) =
      fun x : Fin n → ℝ × ℝ ↦
        ((n : ℝ)⁻¹ * ∑ i : Fin n, (x i).1, (n : ℝ)⁻¹ * ∑ i : Fin n, (x i).2) := by
    ext x <;> simp only [ProbabilityTheory.sampleMean_apply, Fintype.card_fin, div_eq_inv_mul]
  rw [heq]
  exact map_sampleMean_iidBivarNormal_eq_bivarNormalSufficient hn μ

/-- Horizontal linear submanifold $M_1$ with mean parameterization $\mu(\theta) = (\theta, 0)$. -/
noncomputable def bivarM1 (n : ℕ) (θ : ℝ) : Measure (ℝ × ℝ) := bivarNormalSufficient n (θ, 0)

/-- Definitional unfolding of `bivarM1`. -/
lemma bivarM1_def (n : ℕ) : bivarM1 n = fun θ ↦ bivarNormalSufficient n (θ, 0) := by rfl

/-- Pointwise evaluation of `bivarM1`. -/
@[simp, grind =] theorem bivarM1_apply (n : ℕ) (θ : ℝ) :
    bivarM1 n θ = bivarNormalSufficient n (θ, 0) := by rfl

/-- Vertical linear submanifold $M_2$ with mean parameterization $\mu(\theta) = (0, \theta)$. -/
noncomputable def bivarM2 (n : ℕ) (θ : ℝ) : Measure (ℝ × ℝ) := bivarNormalSufficient n (0, θ)

/-- Definitional unfolding of `bivarM2`. -/
lemma bivarM2_def (n : ℕ) : bivarM2 n = fun θ ↦ bivarNormalSufficient n (0, θ) := by rfl

/-- Pointwise evaluation of `bivarM2`. -/
@[simp, grind =] theorem bivarM2_apply (n : ℕ) (θ : ℝ) :
    bivarM2 n θ = bivarNormalSufficient n (0, θ) := by rfl

/-- Intersection of $M_1$ and $M_2$ at $\theta = 0$. -/
theorem bivarM1_zero_eq_bivarM2_zero (n : ℕ) : bivarM1 n 0 = bivarM2 n 0 := by
  rw [bivarM1_apply, bivarM2_apply]

/-- First coordinate sample mean estimator $\bar{x}_1(y_1, y_2) = y_1$. -/
def xbar1 (y : ℝ × ℝ) : ℝ := y.1

/-- Definitional unfolding of `xbar1`. -/
lemma xbar1_def : xbar1 = fun y : ℝ × ℝ ↦ y.1 := by rfl

/-- Pointwise evaluation of `xbar1`. -/
@[simp, grind =] theorem xbar1_apply (y : ℝ × ℝ) : xbar1 y = y.1 := by rfl

/-- Second coordinate sample mean estimator $\bar{x}_2(y_1, y_2) = y_2$. -/
def xbar2 (y : ℝ × ℝ) : ℝ := y.2

/-- Definitional unfolding of `xbar2`. -/
lemma xbar2_def : xbar2 = fun y : ℝ × ℝ ↦ y.2 := by rfl

/-- Pointwise evaluation of `xbar2`. -/
@[simp, grind =] theorem xbar2_apply (y : ℝ × ℝ) : xbar2 y = y.2 := by rfl

/-- Expectation of `xbar1` under `bivarNormalSufficient n μ` equals `μ.1`. -/
theorem integral_xbar1_bivarNormalSufficient (n : ℕ) (μ : ℝ × ℝ) :
    ∫ y, xbar1 y ∂(bivarNormalSufficient n μ) = μ.1 := by
  rw [bivarNormalSufficient_apply]
  change ∫ y : ℝ × ℝ, y.1 ∂((gaussianReal μ.1 (1 / n : ℝ≥0)).prod
    (gaussianReal μ.2 (1 / n : ℝ≥0))) = μ.1
  rw [integral_fun_fst (fun x : ℝ ↦ x), probReal_univ, one_smul, integral_id_gaussianReal]

/-- Expectation of `xbar2` under `bivarNormalSufficient n μ` equals `μ.2`. -/
theorem integral_xbar2_bivarNormalSufficient (n : ℕ) (μ : ℝ × ℝ) :
    ∫ y, xbar2 y ∂(bivarNormalSufficient n μ) = μ.2 := by
  rw [bivarNormalSufficient_apply]
  change ∫ y : ℝ × ℝ, y.2 ∂((gaussianReal μ.1 (1 / n : ℝ≥0)).prod
    (gaussianReal μ.2 (1 / n : ℝ≥0))) = μ.2
  rw [integral_fun_snd (fun y : ℝ ↦ y), probReal_univ, one_smul, integral_id_gaussianReal]

/-- Variance of `xbar1` under `bivarNormalSufficient n μ` equals `1 / n`. -/
theorem variance_xbar1_bivarNormalSufficient (n : ℕ) (μ : ℝ × ℝ) :
    variance xbar1 (bivarNormalSufficient n μ) = 1 / (n : ℝ) := by
  have hm : Measurable xbar1 := by rw [xbar1_def]; exact measurable_fst
  have hmap : (bivarNormalSufficient n μ).map xbar1 = gaussianReal μ.1 (1 / n : ℝ≥0) := by
    rw [bivarNormalSufficient_apply]; exact Measure.fst_prod
  rw [← variance_id_map hm.aemeasurable, hmap, variance_id_gaussianReal]; simp

/-- Variance of `xbar2` under `bivarNormalSufficient n μ` equals `1 / n`. -/
theorem variance_xbar2_bivarNormalSufficient (n : ℕ) (μ : ℝ × ℝ) :
    variance xbar2 (bivarNormalSufficient n μ) = 1 / (n : ℝ) := by
  have hm : Measurable xbar2 := by rw [xbar2_def]; exact measurable_snd
  have hmap : (bivarNormalSufficient n μ).map xbar2 = gaussianReal μ.2 (1 / n : ℝ≥0) := by
    rw [bivarNormalSufficient_apply]; exact Measure.snd_prod
  rw [← variance_id_map hm.aemeasurable, hmap, variance_id_gaussianReal]; simp

/-- Expectation of `xbar1` on $M_1$ equals $\theta$. -/
theorem integral_xbar1_bivarM1 (n : ℕ) (θ : ℝ) : ∫ y, xbar1 y ∂(bivarM1 n θ) = θ :=
  integral_xbar1_bivarNormalSufficient n (θ, 0)

/-- Expectation of `xbar2` on $M_1$ equals `0`. -/
theorem integral_xbar2_bivarM1 (n : ℕ) (θ : ℝ) : ∫ y, xbar2 y ∂(bivarM1 n θ) = 0 :=
  integral_xbar2_bivarNormalSufficient n (θ, 0)

/-- Expectation of `xbar1` on $M_2$ equals `0`. -/
theorem integral_xbar1_bivarM2 (n : ℕ) (θ : ℝ) : ∫ y, xbar1 y ∂(bivarM2 n θ) = 0 :=
  integral_xbar1_bivarNormalSufficient n (0, θ)

/-- Expectation of `xbar2` on $M_2$ equals $\theta$. -/
theorem integral_xbar2_bivarM2 (n : ℕ) (θ : ℝ) : ∫ y, xbar2 y ∂(bivarM2 n θ) = θ :=
  integral_xbar2_bivarNormalSufficient n (0, θ)

/-- Variance of `xbar1` on $M_1$ equals `1 / n`. -/
theorem variance_xbar1_bivarM1 (n : ℕ) (θ : ℝ) : variance xbar1 (bivarM1 n θ) = 1 / (n : ℝ) :=
  variance_xbar1_bivarNormalSufficient n (θ, 0)

/-- Variance of `xbar2` on $M_1$ equals `1 / n`. -/
theorem variance_xbar2_bivarM1 (n : ℕ) (θ : ℝ) : variance xbar2 (bivarM1 n θ) = 1 / (n : ℝ) :=
  variance_xbar2_bivarNormalSufficient n (θ, 0)

/-- Variance of `xbar1` on $M_2$ equals `1 / n`. -/
theorem variance_xbar1_bivarM2 (n : ℕ) (θ : ℝ) : variance xbar1 (bivarM2 n θ) = 1 / (n : ℝ) :=
  variance_xbar1_bivarNormalSufficient n (0, θ)

/-- Variance of `xbar2` on $M_2$ equals `1 / n`. -/
theorem variance_xbar2_bivarM2 (n : ℕ) (θ : ℝ) : variance xbar2 (bivarM2 n θ) = 1 / (n : ℝ) :=
  variance_xbar2_bivarNormalSufficient n (0, θ)

private lemma hasScoreAt_gaussianReal {v : ℝ≥0} (hv : (v : ℝ) ≠ 0) (θ : ℝ) :
    ∃ u : Lp ℝ 2 (gaussianReal θ v),
      InformationTheory.HasScoreAt (fun s : ℝ ↦ gaussianReal s v) θ u ∧
      ((u : ℝ → ℝ) =ᵐ[gaussianReal θ v] fun x ↦ (x - θ) / (v : ℝ)) ∧
      InformationTheory.fisherInfo (fun s : ℝ ↦ gaussianReal s v) θ = ENNReal.ofReal (v : ℝ)⁻¹ := by
  let μ₀ : Measure ℝ := gaussianReal 0 v; let X : ℝ → ℝ := fun x ↦ x; let c : ℝ := (v : ℝ)⁻¹
  have hmem : ∀ t : ℝ, t ∈ interior (ProbabilityTheory.integrableExpSet X μ₀) := fun t ↦ by
    rw [ProbabilityTheory.integrableExpSet_fun_id_gaussianReal, interior_univ]; exact Set.mem_univ t
  let t₀ : ℝ := c * θ
  have hscore_t := InformationTheory.hasScoreAt_tilted_mul (X := X) (μ := μ₀) (hmem t₀)
  have htilt_eq : ∀ s : ℝ, μ₀.tilted (fun x ↦ (c * s) * X x) = gaussianReal s v := fun s ↦ by
    rw [show (fun x ↦ (c * s) * X x) = fun x ↦ (c * s) * x from rfl,
      TauCeti.Probability.gaussianReal_tilted_mul 0 v (c * s), zero_add, ← mul_assoc,
      show (v : ℝ) * c = 1 from mul_inv_cancel₀ hv, one_mul]
  have hφ : HasDerivAt (fun s : ℝ ↦ c * s) c θ :=
    ((hasDerivAt_id' θ).const_mul c).congr_deriv (mul_one c)
  have hcomp := hscore_t.comp_hasDerivAt hφ
  have hlp : MemLp (fun x : ℝ ↦ (x - θ) / (v : ℝ)) 2 (gaussianReal θ v) :=
    (((memLp_id_gaussianReal 2).sub (memLp_const θ)).const_mul c).ae_eq
      (ae_of_all _ fun x ↦ by simp [c, div_eq_mul_inv, mul_comm])
  let u : Lp ℝ 2 (gaussianReal θ v) := hlp.toLp (fun x ↦ (x - θ) / (v : ℝ))
  let u_fn : ℝ → ℝ := u
  have hu_ae : u_fn =ᵐ[gaussianReal θ v] fun x ↦ (x - θ) / (v : ℝ) := MemLp.coeFn_toLp hlp
  have hcgf : deriv (ProbabilityTheory.cgf X μ₀) t₀ = θ := by
    rw [← ProbabilityTheory.integral_tilted_mul_self (hmem t₀), htilt_eq θ]
    exact integral_id_gaussianReal
  have hae_congr : (((c • InformationTheory.tiltedScore X μ₀ (hmem t₀) :
      Lp ℝ 2 (μ₀.tilted (fun x ↦ (c * θ) * X x))) : ℝ → ℝ)) =ᵐ[
      μ₀.tilted (fun x ↦ (c * θ) * X x)] u_fn := by
    have hu_ae' : u_fn =ᵐ[μ₀.tilted (fun x ↦ (c * θ) * X x)] fun x ↦ (x - θ) / (v : ℝ) := by
      rw [htilt_eq θ]; exact hu_ae
    filter_upwards [Lp.coeFn_smul c (InformationTheory.tiltedScore X μ₀ (hmem t₀)),
      InformationTheory.tiltedScore_ae_eq (hmem t₀), hu_ae'] with x hx1 hx2 hx3
    rw [hx1, Pi.smul_apply, smul_eq_mul, hx2, hcgf, hx3]; dsimp only [X, c]; ring
  have hscore_u := hcomp.congr_nhds (Eventually.of_forall htilt_eq) hae_congr
  have hfi : InformationTheory.fisherInfo (fun s : ℝ ↦ gaussianReal s v) θ = ENNReal.ofReal c := by
    have hvar_u : variance u_fn (gaussianReal θ v) = c := by
      rw [variance_congr hu_ae, show (fun x : ℝ ↦ (x - θ) / (v : ℝ)) = fun x : ℝ ↦ c * (x - θ)
          from funext fun x ↦ by dsimp only [c]; ring,
        variance_const_mul, variance_sub_const measurable_id'.aestronglyMeasurable]
      change c ^ 2 * variance (fun x : ℝ ↦ x) (gaussianReal θ v) = c
      rw [variance_fun_id_gaussianReal]; dsimp only [c]; field_simp [hv]
    rw [← ENNReal.ofReal_toReal hscore_u.fisherInfo_ne_top,
      hscore_u.toReal_fisherInfo_eq_variance, hvar_u]
  exact ⟨u, hscore_u, hu_ae, hfi⟩

private lemma hasScoreAt_bivarNormalSufficient_comp {n : ℕ} (hn : 1 ≤ n)
    {P : ℝ → Measure (ℝ × ℝ)} {μ₁ μ₂ : ℝ → ℝ}
    (hP : ∀ s, P s = bivarNormalSufficient n (μ₁ s, μ₂ s))
    {μ₁' μ₂' θ : ℝ} (hμ₁ : HasDerivAt μ₁ μ₁' θ) (hμ₂ : HasDerivAt μ₂ μ₂' θ) :
    ∃ w : Lp ℝ 2 (P θ), InformationTheory.HasScoreAt P θ w ∧
      ((w : ℝ × ℝ → ℝ) =ᵐ[P θ] fun y ↦ (n : ℝ) * (μ₁' * (y.1 - μ₁ θ) + μ₂' * (y.2 - μ₂ θ))) ∧
      (InformationTheory.fisherInfo P θ).toReal = n * (μ₁' ^ 2 + μ₂' ^ 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let v : ℝ≥0 := (1 / n : ℝ≥0)
  have hv_coe : (v : ℝ) = (n : ℝ)⁻¹ := by simp [v]
  have hv_ne : (v : ℝ) ≠ 0 := by rw [hv_coe]; exact inv_ne_zero hn_pos.ne'
  obtain ⟨u₁, hu₁, hu₁_ae, hfi₁⟩ := hasScoreAt_gaussianReal hv_ne (μ₁ θ)
  obtain ⟨u₂, hu₂, hu₂_ae, hfi₂⟩ := hasScoreAt_gaussianReal hv_ne (μ₂ θ)
  have hP₁ := hu₁.comp_hasDerivAt hμ₁; have hP₂ := hu₂.comp_hasDerivAt hμ₂
  have hprod := hP₁.prod hP₂
  have hfam_eq : ∀ s : ℝ, (gaussianReal (μ₁ s) v).prod (gaussianReal (μ₂ s) v) = P s :=
    fun s ↦ by rw [hP s, bivarNormalSufficient_apply]
  have : IsProbabilityMeasure (P θ) := by rw [hP θ]; infer_instance
  let f_w : ℝ × ℝ → ℝ := fun y ↦ (n : ℝ) * (μ₁' * (y.1 - μ₁ θ) + μ₂' * (y.2 - μ₂ θ))
  have hlp_w : MemLp f_w 2 (P θ) := by
    have hlp1 : MemLp (fun y : ℝ × ℝ ↦ y.1 - μ₁ θ) 2 (P θ) := by
      rw [hP θ, bivarNormalSufficient_apply]; exact ((memLp_id_gaussianReal 2).comp_fst _).sub
        (memLp_const _)
    have hlp2 : MemLp (fun y : ℝ × ℝ ↦ y.2 - μ₂ θ) 2 (P θ) := by
      rw [hP θ, bivarNormalSufficient_apply]; exact ((memLp_id_gaussianReal 2).comp_snd _).sub
        (memLp_const _)
    exact ((hlp1.const_mul μ₁').add (hlp2.const_mul μ₂')).const_mul (n : ℝ)
  let w : Lp ℝ 2 (P θ) := hlp_w.toLp f_w; let w_fn : ℝ × ℝ → ℝ := w
  have hw_ae : w_fn =ᵐ[P θ] f_w := MemLp.coeFn_toLp hlp_w
  have h1_ae : ((μ₁' • u₁ : Lp ℝ 2 (gaussianReal (μ₁ θ) v)) : ℝ → ℝ) =ᵐ[gaussianReal (μ₁ θ) v]
      fun x ↦ (n : ℝ) * (μ₁' * (x - μ₁ θ)) := by
    filter_upwards [Lp.coeFn_smul μ₁' u₁, hu₁_ae] with x hx1 hx2
    rw [hx1, Pi.smul_apply, smul_eq_mul, hx2, hv_coe, div_inv_eq_mul]; ring
  have h2_ae : ((μ₂' • u₂ : Lp ℝ 2 (gaussianReal (μ₂ θ) v)) : ℝ → ℝ) =ᵐ[gaussianReal (μ₂ θ) v]
      fun y ↦ (n : ℝ) * (μ₂' * (y - μ₂ θ)) := by
    filter_upwards [Lp.coeFn_smul μ₂' u₂, hu₂_ae] with y hy1 hy2
    rw [hy1, Pi.smul_apply, smul_eq_mul, hy2, hv_coe, div_inv_eq_mul]; ring
  have hfst := measurePreserving_fst (μ := gaussianReal (μ₁ θ) v)
    (ν := gaussianReal (μ₂ θ) v) |>.quasiMeasurePreserving.ae_eq_comp h1_ae
  have hsnd := measurePreserving_snd (μ := gaussianReal (μ₁ θ) v)
    (ν := gaussianReal (μ₂ θ) v) |>.quasiMeasurePreserving.ae_eq_comp h2_ae
  have hae_congr : (((hP₁.memLp_prod_add hP₂).toLp
      (fun z : ℝ × ℝ ↦ (μ₁' • u₁) z.1 + (μ₂' • u₂) z.2) :
      Lp ℝ 2 ((gaussianReal (μ₁ θ) v).prod (gaussianReal (μ₂ θ) v))) : ℝ × ℝ → ℝ) =ᵐ[
      (gaussianReal (μ₁ θ) v).prod (gaussianReal (μ₂ θ) v)] w_fn := by
    have hw_ae' : w_fn =ᵐ[(gaussianReal (μ₁ θ) v).prod (gaussianReal (μ₂ θ) v)] f_w := by
      rw [hfam_eq θ]; exact hw_ae
    filter_upwards [MemLp.coeFn_toLp (hP₁.memLp_prod_add hP₂), hfst, hsnd, hw_ae'] with
      z hz hz1 hz2 hzw
    dsimp only [Function.comp_apply] at hz1 hz2; rw [hz, hz1, hz2, hzw]; dsimp only [f_w]; ring
  have hw_score := hprod.congr_nhds (Eventually.of_forall hfam_eq) hae_congr
  have hfi : (InformationTheory.fisherInfo P θ).toReal = n * (μ₁' ^ 2 + μ₂' ^ 2) := by
    have hfi_prod := hP₁.fisherInfo_prod hP₂
    rw [hu₁.fisherInfo_comp_hasDerivAt hμ₁, hu₂.fisherInfo_comp_hasDerivAt hμ₂, hfi₁, hfi₂]
      at hfi_prod
    have hfi_enn : InformationTheory.fisherInfo P θ = ENNReal.ofReal (n * (μ₁' ^ 2 + μ₂' ^ 2)) := by
      rw [show P = fun s ↦ (gaussianReal (μ₁ s) v).prod (gaussianReal (μ₂ s) v) from
          (funext hfam_eq).symm, hfi_prod,
        ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _),
        ← ENNReal.ofReal_add (by positivity) (by positivity), hv_coe, inv_inv]
      congr 1; ring
    rw [hfi_enn, ENNReal.toReal_ofReal (by positivity)]
  exact ⟨w, hw_score, hw_ae, hfi⟩

/-- Fisher information on $M_1$ equals $n$ for all $n \ge 1$ and $\theta \in \mathbb{R}$. -/
theorem fisherInfo_bivarM1 (n : ℕ) (hn : 1 ≤ n) (θ : ℝ) :
    (InformationTheory.fisherInfo (bivarM1 n) θ).toReal = n := by
  obtain ⟨_, _, _, hfi⟩ := hasScoreAt_bivarNormalSufficient_comp hn (bivarM1_apply n)
    (hasDerivAt_id' θ) (hasDerivAt_const θ (0 : ℝ))
  simpa using hfi

/-- Fisher information on $M_2$ equals $n$ for all $n \ge 1$ and $\theta \in \mathbb{R}$. -/
theorem fisherInfo_bivarM2 (n : ℕ) (hn : 1 ≤ n) (θ : ℝ) :
    (InformationTheory.fisherInfo (bivarM2 n) θ).toReal = n := by
  obtain ⟨_, _, _, hfi⟩ := hasScoreAt_bivarNormalSufficient_comp hn (bivarM2_apply n)
    (hasDerivAt_const θ (0 : ℝ)) (hasDerivAt_id' θ)
  simpa using hfi

/-- Squared slope $\Lambda_{M_1}(\bar{x}_1)(\theta) = n$ on the horizontal manifold $M_1$. -/
theorem pointEstimatorLambda_bivarM1_xbar1 (n : ℕ) (θ : ℝ) :
    InformationTheory.pointEstimatorLambda (bivarM1 n) xbar1 θ = n := by
  rw [InformationTheory.pointEstimatorLambda_def]; simp_rw [integral_xbar1_bivarM1]
  rw [deriv_id'', one_pow, variance_xbar1_bivarM1, one_div_one_div]

/-- Squared slope $\Lambda_{M_1}(\bar{x}_2)(\theta) = 0$ on the horizontal manifold $M_1$. -/
theorem pointEstimatorLambda_bivarM1_xbar2 (n : ℕ) (θ : ℝ) :
    InformationTheory.pointEstimatorLambda (bivarM1 n) xbar2 θ = 0 := by
  rw [InformationTheory.pointEstimatorLambda_def]; simp_rw [integral_xbar2_bivarM1]; simp

/-- $\Lambda$-efficiency of $\bar{x}_1$ on $M_1$ equals $1$ ($n \ge 1$). -/
theorem pointEstimatorLambdaEff_bivarM1_xbar1 (n : ℕ) (hn : 1 ≤ n) (θ : ℝ) :
    InformationTheory.pointEstimatorLambdaEff (bivarM1 n) xbar1 θ = 1 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [InformationTheory.pointEstimatorLambdaEff_def, pointEstimatorLambda_bivarM1_xbar1,
    fisherInfo_bivarM1 n hn θ, div_self hn0]

/-- $\Lambda$-efficiency $\mathrm{Eff}^\Lambda_{M_1}(\bar{x}_2)(\theta) = 0$ on $M_1$. -/
theorem pointEstimatorLambdaEff_bivarM1_xbar2 (n : ℕ) (θ : ℝ) :
    InformationTheory.pointEstimatorLambdaEff (bivarM1 n) xbar2 θ = 0 := by
  rw [InformationTheory.pointEstimatorLambdaEff_def, pointEstimatorLambda_bivarM1_xbar2, zero_div]

/-- Squared slope $\Lambda_{M_2}(\bar{x}_1)(\theta) = 0$ on the vertical manifold $M_2$. -/
theorem pointEstimatorLambda_bivarM2_xbar1 (n : ℕ) (θ : ℝ) :
    InformationTheory.pointEstimatorLambda (bivarM2 n) xbar1 θ = 0 := by
  rw [InformationTheory.pointEstimatorLambda_def]; simp_rw [integral_xbar1_bivarM2]; simp

/-- Squared slope $\Lambda_{M_2}(\bar{x}_2)(\theta) = n$ on the vertical manifold $M_2$. -/
theorem pointEstimatorLambda_bivarM2_xbar2 (n : ℕ) (θ : ℝ) :
    InformationTheory.pointEstimatorLambda (bivarM2 n) xbar2 θ = n := by
  rw [InformationTheory.pointEstimatorLambda_def]; simp_rw [integral_xbar2_bivarM2]
  rw [deriv_id'', one_pow, variance_xbar2_bivarM2, one_div_one_div]

/-- $\Lambda$-efficiency of $\bar{x}_2$ on $M_2$ equals $1$ ($n \ge 1$). -/
theorem pointEstimatorLambdaEff_bivarM2_xbar2 (n : ℕ) (hn : 1 ≤ n) (θ : ℝ) :
    InformationTheory.pointEstimatorLambdaEff (bivarM2 n) xbar2 θ = 1 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [InformationTheory.pointEstimatorLambdaEff_def, pointEstimatorLambda_bivarM2_xbar2,
    fisherInfo_bivarM2 n hn θ, div_self hn0]

/-- On $M_1$ ($n \ge 1$), $\bar{x}_1$ has correlation $1$ with the score while $\bar{x}_2$ has
correlation $0$ with the score. -/
theorem pearsonCorr_bivarM1 (n : ℕ) (hn : 1 ≤ n) (θ : ℝ) :
    ∃ u : Lp ℝ 2 (bivarM1 n θ), InformationTheory.HasScoreAt (bivarM1 n) θ u ∧
      ProbabilityTheory.pearsonCorr xbar1 u (bivarM1 n θ) = 1 ∧
      ProbabilityTheory.pearsonCorr xbar2 u (bivarM1 n θ) = 0 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨u, hu, hu_ae, hfi⟩ := hasScoreAt_bivarNormalSufficient_comp hn (bivarM1_apply n)
    (hasDerivAt_id' θ) (hasDerivAt_const θ (0 : ℝ))
  have hae : (u : ℝ × ℝ → ℝ) =ᵐ[bivarM1 n θ] fun y ↦ (n : ℝ) * (y.1 - θ) :=
    hu_ae.mono fun y hy ↦ by rw [hy]; ring
  have hlp1 : MemLp (fun x : ℝ ↦ x) 2 (gaussianReal (θ, 0).1 (1 / n : ℝ≥0)) :=
    memLp_id_gaussianReal 2
  have hlp2 : MemLp (fun x : ℝ ↦ x) 2 (gaussianReal (θ, 0).2 (1 / n : ℝ≥0)) :=
    memLp_id_gaussianReal 2
  have hint1 : Integrable (fun y : ℝ × ℝ ↦ y.1)
      ((gaussianReal (θ, 0).1 (1 / n : ℝ≥0)).prod (gaussianReal (θ, 0).2 (1 / n : ℝ≥0))) :=
    (hlp1.integrable one_le_two).comp_fst _
  have hcov1 : cov[xbar1, u; bivarM1 n θ] = 1 := by
    rw [TauCeti.covariance_congr_ae EventuallyEq.rfl hae, bivarM1_apply,
      bivarNormalSufficient_apply, covariance_const_mul_right, covariance_sub_const_right hint1,
      show xbar1 = fun y : ℝ × ℝ ↦ y.1 from rfl,
      covariance_self hint1.aestronglyMeasurable.aemeasurable,
      show (fun y : ℝ × ℝ ↦ y.1) = xbar1 from rfl,
      ← bivarNormalSufficient_apply n (θ, 0), ← bivarM1_apply, variance_xbar1_bivarM1,
      mul_one_div_cancel hn_pos.ne']
  have hcov2 : cov[xbar2, u; bivarM1 n θ] = 0 := by
    rw [TauCeti.covariance_congr_ae EventuallyEq.rfl hae, bivarM1_apply,
      bivarNormalSufficient_apply, covariance_const_mul_right, covariance_sub_const_right hint1,
      covariance_comm, show xbar2 = fun p : ℝ × ℝ ↦ p.2 from rfl,
      covariance_fst_snd_prod hlp1 hlp2, mul_zero]
  have hvaru : variance (u : ℝ × ℝ → ℝ) (bivarM1 n θ) = n := by
    rw [← hu.toReal_fisherInfo_eq_variance]; simpa using hfi
  refine ⟨u, hu, ?_, ?_⟩
  · rw [ProbabilityTheory.pearsonCorr_def, hcov1, variance_xbar1_bivarM1, hvaru, one_div, one_div,
      Real.sqrt_inv, inv_mul_cancel₀ (Real.sqrt_pos.mpr hn_pos).ne', inv_one]
  · rw [ProbabilityTheory.pearsonCorr_def, hcov2, zero_div]

/-- Tangent circle submanifold $M_1^{\mathrm{circ}}$ of radius $R$ centered at $(0, R)$, with
mean parameterization $\mu(\theta) = (R \sin(\theta / R), R(1 - \cos(\theta / R)))$. -/
noncomputable def bivarCircleM1 (n : ℕ) (R θ : ℝ) : Measure (ℝ × ℝ) :=
  bivarNormalSufficient n (R * Real.sin (θ / R), R * (1 - Real.cos (θ / R)))

/-- Definitional unfolding of `bivarCircleM1`. -/
lemma bivarCircleM1_def (n : ℕ) (R : ℝ) : bivarCircleM1 n R = fun θ ↦
    bivarNormalSufficient n (R * Real.sin (θ / R), R * (1 - Real.cos (θ / R))) := by rfl

/-- Pointwise evaluation of `bivarCircleM1`. -/
@[simp, grind =] theorem bivarCircleM1_apply (n : ℕ) (R θ : ℝ) : bivarCircleM1 n R θ =
    bivarNormalSufficient n (R * Real.sin (θ / R), R * (1 - Real.cos (θ / R))) := by rfl

/-- Tangent circle submanifold $M_2^{\mathrm{circ}}$ of radius $R$ centered at $(R, 0)$, with
mean parameterization $\mu(\theta) = (R(1 - \cos(\theta / R)), R \sin(\theta / R))$. -/
noncomputable def bivarCircleM2 (n : ℕ) (R θ : ℝ) : Measure (ℝ × ℝ) :=
  bivarNormalSufficient n (R * (1 - Real.cos (θ / R)), R * Real.sin (θ / R))

/-- Definitional unfolding of `bivarCircleM2`. -/
lemma bivarCircleM2_def (n : ℕ) (R : ℝ) : bivarCircleM2 n R = fun θ ↦
    bivarNormalSufficient n (R * (1 - Real.cos (θ / R)), R * Real.sin (θ / R)) := by rfl

/-- Pointwise evaluation of `bivarCircleM2`. -/
@[simp, grind =] theorem bivarCircleM2_apply (n : ℕ) (R θ : ℝ) : bivarCircleM2 n R θ =
    bivarNormalSufficient n (R * (1 - Real.cos (θ / R)), R * Real.sin (θ / R)) := by rfl

/-- Intersection of $M_1^{\mathrm{circ}}$ and $M_2^{\mathrm{circ}}$ at $\theta = 0$. -/
theorem bivarCircleM1_zero_eq (n : ℕ) (R : ℝ) :
    bivarCircleM1 n R 0 = bivarNormalSufficient n (0, 0) ∧
      bivarCircleM2 n R 0 = bivarNormalSufficient n (0, 0) := by
  simp [bivarCircleM1_apply, bivarCircleM2_apply]

/-- Expectation of `xbar1` along $M_1^{\mathrm{circ}}$ equals $R \sin(\theta / R)$. -/
theorem integral_xbar1_bivarCircleM1 (n : ℕ) (R θ : ℝ) :
    ∫ y, xbar1 y ∂(bivarCircleM1 n R θ) = R * Real.sin (θ / R) :=
  integral_xbar1_bivarNormalSufficient n _

/-- Expectation of `xbar2` along $M_1^{\mathrm{circ}}$ equals $R(1 - \cos(\theta / R))$. -/
theorem integral_xbar2_bivarCircleM1 (n : ℕ) (R θ : ℝ) :
    ∫ y, xbar2 y ∂(bivarCircleM1 n R θ) = R * (1 - Real.cos (θ / R)) :=
  integral_xbar2_bivarNormalSufficient n _

/-- Constant variance $1 / n$ of `xbar1` along all $\theta \in \mathbb{R}$ on $M_1^{\mathrm{circ}}$.
-/
theorem variance_xbar1_bivarCircleM1 (n : ℕ) (R θ : ℝ) :
    variance xbar1 (bivarCircleM1 n R θ) = 1 / (n : ℝ) := variance_xbar1_bivarNormalSufficient n _

/-- Constant variance $1 / n$ of `xbar2` along all $\theta \in \mathbb{R}$ on $M_1^{\mathrm{circ}}$.
-/
theorem variance_xbar2_bivarCircleM1 (n : ℕ) (R θ : ℝ) :
    variance xbar2 (bivarCircleM1 n R θ) = 1 / (n : ℝ) := variance_xbar2_bivarNormalSufficient n _

/-- Constant variance $1 / n$ of `xbar1` along $M_2^{\mathrm{circ}}$. -/
theorem variance_xbar1_bivarCircleM2 (n : ℕ) (R θ : ℝ) :
    variance xbar1 (bivarCircleM2 n R θ) = 1 / (n : ℝ) :=
  variance_xbar1_bivarNormalSufficient n _

/-- Constant variance $1 / n$ of `xbar2` along $M_2^{\mathrm{circ}}$. -/
theorem variance_xbar2_bivarCircleM2 (n : ℕ) (R θ : ℝ) :
    variance xbar2 (bivarCircleM2 n R θ) = 1 / (n : ℝ) :=
  variance_xbar2_bivarNormalSufficient n _

/-- Mean curve of $M_1^{\mathrm{circ}}$ lies on the circle of radius $R$ centered at $(0, R)$. -/
theorem bivarCircleM1_on_circle (n : ℕ) (R θ : ℝ) :
    (∫ y, xbar1 y ∂(bivarCircleM1 n R θ)) ^ 2 +
      (∫ y, xbar2 y ∂(bivarCircleM1 n R θ) - R) ^ 2 = R ^ 2 := by
  rw [integral_xbar1_bivarCircleM1, integral_xbar2_bivarCircleM1]
  have h : R * (1 - Real.cos (θ / R)) - R = -(R * Real.cos (θ / R)) := by ring
  rw [h, neg_sq, mul_pow, mul_pow, ← mul_add, Real.sin_sq_add_cos_sq, mul_one]

/-- Mean curve of $M_2^{\mathrm{circ}}$ lies on the circle of radius $R$ centered at $(R, 0)$. -/
theorem bivarCircleM2_on_circle (n : ℕ) (R θ : ℝ) :
    (∫ y, xbar1 y ∂(bivarCircleM2 n R θ) - R) ^ 2 +
      (∫ y, xbar2 y ∂(bivarCircleM2 n R θ)) ^ 2 = R ^ 2 := by
  rw [bivarCircleM2_apply, integral_xbar1_bivarNormalSufficient,
    integral_xbar2_bivarNormalSufficient]
  have h : R * (1 - Real.cos (θ / R)) - R = -(R * Real.cos (θ / R)) := by ring
  rw [h, neg_sq, mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]

private lemma hasDerivAt_circleX (R θ : ℝ) (hR : R ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ R * Real.sin (s / R)) (Real.cos (θ / R)) θ := by
  have h := ((Real.hasDerivAt_sin (θ / R)).comp θ ((hasDerivAt_id' θ).div_const R)).const_mul R
  exact h.congr_deriv (by field_simp [hR])

private lemma hasDerivAt_circleY (R θ : ℝ) (hR : R ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ R * (1 - Real.cos (s / R))) (Real.sin (θ / R)) θ := by
  have h := ((hasDerivAt_const θ (1 : ℝ)).sub
    ((Real.hasDerivAt_cos (θ / R)).comp θ ((hasDerivAt_id' θ).div_const R))).const_mul R
  exact h.congr_deriv (by field_simp [hR]; ring)

/-- Constant Fisher information $I_{M_1^{\mathrm{circ}}}(\theta) = n$ on $M_1^{\mathrm{circ}}$. -/
theorem fisherInfo_bivarCircleM1 (n : ℕ) (hn : 1 ≤ n) {R : ℝ} (hR : 0 < R) (θ : ℝ) :
    (InformationTheory.fisherInfo (bivarCircleM1 n R) θ).toReal = n := by
  obtain ⟨_, _, _, hfi⟩ := hasScoreAt_bivarNormalSufficient_comp hn (bivarCircleM1_apply n R)
    (hasDerivAt_circleX R θ hR.ne') (hasDerivAt_circleY R θ hR.ne')
  rw [hfi, Real.cos_sq_add_sin_sq, mul_one]

/-- Constant Fisher information $I_{M_2^{\mathrm{circ}}}(\theta) = n$ on $M_2^{\mathrm{circ}}$. -/
theorem fisherInfo_bivarCircleM2 (n : ℕ) (hn : 1 ≤ n) {R : ℝ} (hR : 0 < R) (θ : ℝ) :
    (InformationTheory.fisherInfo (bivarCircleM2 n R) θ).toReal = n := by
  obtain ⟨_, _, _, hfi⟩ := hasScoreAt_bivarNormalSufficient_comp hn (bivarCircleM2_apply n R)
    (hasDerivAt_circleY R θ hR.ne') (hasDerivAt_circleX R θ hR.ne')
  rw [hfi, Real.sin_sq_add_cos_sq, mul_one]

/-- Squared slope $\Lambda_{M_1^{\mathrm{circ}}}(\bar{x}_1)(\theta) = n \cos^2(\theta / R)$. -/
theorem pointEstimatorLambda_bivarCircleM1_xbar1 (n : ℕ) {R : ℝ} (hR : 0 < R) (θ : ℝ) :
    InformationTheory.pointEstimatorLambda (bivarCircleM1 n R) xbar1 θ =
      n * Real.cos (θ / R) ^ 2 := by
  rw [InformationTheory.pointEstimatorLambda_def]; simp_rw [integral_xbar1_bivarCircleM1]
  rw [(hasDerivAt_circleX R θ hR.ne').deriv, variance_xbar1_bivarCircleM1,
    one_div, div_inv_eq_mul, mul_comm]

/-- Squared slope $\Lambda_{M_1^{\mathrm{circ}}}(\bar{x}_2)(\theta) = n \sin^2(\theta / R)$. -/
theorem pointEstimatorLambda_bivarCircleM1_xbar2 (n : ℕ) {R : ℝ} (hR : 0 < R) (θ : ℝ) :
    InformationTheory.pointEstimatorLambda (bivarCircleM1 n R) xbar2 θ =
      n * Real.sin (θ / R) ^ 2 := by
  rw [InformationTheory.pointEstimatorLambda_def]; simp_rw [integral_xbar2_bivarCircleM1]
  rw [(hasDerivAt_circleY R θ hR.ne').deriv, variance_xbar2_bivarCircleM1,
    one_div, div_inv_eq_mul, mul_comm]

/-- At $\theta = 0$ on $M_1^{\mathrm{circ}}$, $\Lambda(\bar{x}_1)(0) = n$ and
$\Lambda(\bar{x}_2)(0) = 0$. -/
theorem pointEstimatorLambda_bivarCircleM1_zero (n : ℕ) {R : ℝ} (hR : 0 < R) :
    InformationTheory.pointEstimatorLambda (bivarCircleM1 n R) xbar1 0 = n ∧
      InformationTheory.pointEstimatorLambda (bivarCircleM1 n R) xbar2 0 = 0 := by
  rw [pointEstimatorLambda_bivarCircleM1_xbar1 n hR 0,
    pointEstimatorLambda_bivarCircleM1_xbar2 n hR 0]; simp

/-- Squared slope $\Lambda_{M_2^{\mathrm{circ}}}(\bar{x}_1)(\theta) = n \sin^2(\theta / R)$. -/
theorem pointEstimatorLambda_bivarCircleM2_xbar1 (n : ℕ) {R : ℝ} (hR : 0 < R) (θ : ℝ) :
    InformationTheory.pointEstimatorLambda (bivarCircleM2 n R) xbar1 θ =
      n * Real.sin (θ / R) ^ 2 := by
  rw [InformationTheory.pointEstimatorLambda_def]
  simp_rw [bivarCircleM2_apply, integral_xbar1_bivarNormalSufficient,
    variance_xbar1_bivarNormalSufficient]
  rw [(hasDerivAt_circleY R θ hR.ne').deriv, one_div, div_inv_eq_mul, mul_comm]

/-- Squared slope $\Lambda_{M_2^{\mathrm{circ}}}(\bar{x}_2)(\theta) = n \cos^2(\theta / R)$. -/
theorem pointEstimatorLambda_bivarCircleM2_xbar2 (n : ℕ) {R : ℝ} (hR : 0 < R) (θ : ℝ) :
    InformationTheory.pointEstimatorLambda (bivarCircleM2 n R) xbar2 θ =
      n * Real.cos (θ / R) ^ 2 := by
  rw [InformationTheory.pointEstimatorLambda_def]
  simp_rw [bivarCircleM2_apply, integral_xbar2_bivarNormalSufficient,
    variance_xbar2_bivarNormalSufficient]
  rw [(hasDerivAt_circleX R θ hR.ne').deriv, one_div, div_inv_eq_mul, mul_comm]

/-- As $\theta \to 0$ on $M_1^{\mathrm{circ}}$,
$\Lambda_{M_1^{\mathrm{circ}}}(\bar{x}_1)(\theta) \to n$ and
$\Lambda_{M_1^{\mathrm{circ}}}(\bar{x}_2)(\theta) \to 0$. -/
theorem tendsto_pointEstimatorLambda_bivarCircleM1_zero (n : ℕ) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun θ ↦ InformationTheory.pointEstimatorLambda (bivarCircleM1 n R) xbar1 θ)
        (𝓝 0) (𝓝 (n : ℝ)) ∧
      Tendsto (fun θ ↦ InformationTheory.pointEstimatorLambda (bivarCircleM1 n R) xbar2 θ)
        (𝓝 0) (𝓝 0) := by
  simp_rw [pointEstimatorLambda_bivarCircleM1_xbar1 n hR,
    pointEstimatorLambda_bivarCircleM1_xbar2 n hR]
  refine ⟨?_, ?_⟩
  · have hcont : Continuous (fun θ : ℝ ↦ (n : ℝ) * Real.cos (θ / R) ^ 2) :=
      continuous_const.mul ((Real.continuous_cos.comp (continuous_id.div_const R)).pow 2)
    simpa using hcont.tendsto 0
  · have hcont : Continuous (fun θ : ℝ ↦ (n : ℝ) * Real.sin (θ / R) ^ 2) :=
      continuous_const.mul ((Real.continuous_sin.comp (continuous_id.div_const R)).pow 2)
    simpa using hcont.tendsto 0

/-- As $R \to \infty$ at fixed $\theta$, $\Lambda_{M_1^{\mathrm{circ}}}(\bar{x}_1)(\theta) \to n$
and $\Lambda_{M_1^{\mathrm{circ}}}(\bar{x}_2)(\theta) \to 0$. -/
theorem tendsto_pointEstimatorLambda_bivarCircleM1_radius_atTop (n : ℕ) (θ : ℝ) :
    Tendsto (fun R : ℝ ↦ InformationTheory.pointEstimatorLambda (bivarCircleM1 n R) xbar1 θ)
        atTop (𝓝 (n : ℝ)) ∧
      Tendsto (fun R : ℝ ↦ InformationTheory.pointEstimatorLambda (bivarCircleM1 n R) xbar2 θ)
        atTop (𝓝 0) := by
  have hdiv : Tendsto (fun R : ℝ ↦ θ / R) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  refine ⟨?_, ?_⟩
  · have hev : (fun R : ℝ ↦ InformationTheory.pointEstimatorLambda (bivarCircleM1 n R) xbar1 θ)
        =ᶠ[atTop] fun R : ℝ ↦ (n : ℝ) * Real.cos (θ / R) ^ 2 :=
      (eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦ pointEstimatorLambda_bivarCircleM1_xbar1 n hR θ
    have hlim : Tendsto (fun R : ℝ ↦ (n : ℝ) * Real.cos (θ / R) ^ 2) atTop
        (𝓝 ((n : ℝ) * Real.cos 0 ^ 2)) :=
      tendsto_const_nhds.mul (((Real.continuous_cos.tendsto 0).comp hdiv).pow 2)
    rw [Real.cos_zero, one_pow, mul_one] at hlim
    exact hlim.congr' hev.symm
  · have hev : (fun R : ℝ ↦ InformationTheory.pointEstimatorLambda (bivarCircleM1 n R) xbar2 θ)
        =ᶠ[atTop] fun R : ℝ ↦ (n : ℝ) * Real.sin (θ / R) ^ 2 :=
      (eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦ pointEstimatorLambda_bivarCircleM1_xbar2 n hR θ
    have hlim : Tendsto (fun R : ℝ ↦ (n : ℝ) * Real.sin (θ / R) ^ 2) atTop
        (𝓝 ((n : ℝ) * Real.sin 0 ^ 2)) :=
      tendsto_const_nhds.mul (((Real.continuous_sin.tendsto 0).comp hdiv).pow 2)
    rw [Real.sin_zero, zero_pow two_ne_zero, mul_zero] at hlim
    exact hlim.congr' hev.symm

end BivariateNormalPointwiseVariance

section ConfidenceIntervals

/-! ### Section 5: Generalized Confidence Intervals and Linear Slope Approximations -/

/-- Generalized confidence set $\{\theta \in \Theta : -k < \bar{g}(\theta, y) < k\}$ at level $k$
induced by a generalized estimator `g` and sample `y`. -/
noncomputable def genConfidenceInterval {𝒴 : Type*} [MeasurableSpace 𝒴]
    (P : ℝ → Measure 𝒴) (g : ℝ → 𝒴 → ℝ) (Θ : Set ℝ) (k : ℝ) (y : 𝒴) : Set ℝ :=
  {θ ∈ Θ | -k < stdGenEstimator P g θ y ∧ stdGenEstimator P g θ y < k}

/-- Definitional unfolding of `genConfidenceInterval`. -/
lemma genConfidenceInterval_def {𝒴 : Type*} [MeasurableSpace 𝒴]
    (P : ℝ → Measure 𝒴) (g : ℝ → 𝒴 → ℝ) (Θ : Set ℝ) (k : ℝ) (y : 𝒴) :
    genConfidenceInterval P g Θ k y =
      {θ ∈ Θ | -k < stdGenEstimator P g θ y ∧ stdGenEstimator P g θ y < k} := by rfl

/-- Membership characterization for `genConfidenceInterval`. -/
@[simp, grind =]
theorem mem_genConfidenceInterval_iff {𝒴 : Type*} [MeasurableSpace 𝒴]
    (P : ℝ → Measure 𝒴) (g : ℝ → 𝒴 → ℝ) (Θ : Set ℝ) (k : ℝ) (y : 𝒴) (θ : ℝ) :
    θ ∈ genConfidenceInterval P g Θ k y ↔
      θ ∈ Θ ∧ -k < stdGenEstimator P g θ y ∧ stdGenEstimator P g θ y < k := Iff.rfl

/-- Absolute-value membership characterization for `genConfidenceInterval`. -/
theorem mem_genConfidenceInterval_iff_abs_lt {𝒴 : Type*} [MeasurableSpace 𝒴]
    (P : ℝ → Measure 𝒴) (g : ℝ → 𝒴 → ℝ) (Θ : Set ℝ) (k : ℝ) (y : 𝒴) (θ : ℝ) :
    θ ∈ genConfidenceInterval P g Θ k y ↔
      θ ∈ Θ ∧ |stdGenEstimator P g θ y| < k := by
  rw [mem_genConfidenceInterval_iff, abs_lt]

/-- Equivalence invariance of generalized confidence intervals: if $g_1 \sim g_2$ on $\Theta$,
then $g_1$ and $g_2$ produce identical confidence sets. -/
theorem genConfidenceInterval_congr_of_genEquiv {𝒴 : Type*} [MeasurableSpace 𝒴]
    {P : ℝ → Measure 𝒴} {Θ : Set ℝ} {g₁ g₂ : ℝ → 𝒴 → ℝ}
    (h : GenEquiv Θ g₁ g₂) (k : ℝ) (y : 𝒴) :
    genConfidenceInterval P g₁ Θ k y = genConfidenceInterval P g₂ Θ k y := by
  ext θ; simp only [mem_genConfidenceInterval_iff]
  constructor
  · rintro ⟨hθ, hlt⟩; rw [stdGenEstimator_eq_of_genEquiv h hθ y] at hlt; exact ⟨hθ, hlt⟩
  · rintro ⟨hθ, hlt⟩; rw [← stdGenEstimator_eq_of_genEquiv h hθ y] at hlt; exact ⟨hθ, hlt⟩

/-- Pointwise parameter invariance of generalized confidence sets under $\tau : \Xi \to \Theta$.
-/
theorem mem_genConfidenceInterval_reparam {𝒴 : Type*} [MeasurableSpace 𝒴]
    {PΞ PΘ : ℝ → Measure 𝒴} {gΞ gΘ : ℝ → 𝒴 → ℝ} {Ξ Θ : Set ℝ} {τ : ℝ → ℝ}
    (hτ : ∀ ξ ∈ Ξ, τ ξ ∈ Θ) (hP : ∀ ξ ∈ Ξ, PΞ ξ = PΘ (τ ξ))
    (hg : ∀ ξ ∈ Ξ, ∀ y', gΞ ξ y' = gΘ (τ ξ) y') (k : ℝ) (y : 𝒴) {ξ : ℝ} (hξ : ξ ∈ Ξ) :
    ξ ∈ genConfidenceInterval PΞ gΞ Ξ k y ↔ τ ξ ∈ genConfidenceInterval PΘ gΘ Θ k y := by
  simp only [mem_genConfidenceInterval_iff, hξ, hτ ξ hξ, true_and,
    stdGenEstimator_reparam (hP ξ hξ) (hg ξ hξ) y]

/-- Set-level parameter invariance of generalized confidence sets under a bijection
$\tau : \Xi \to \Theta$. -/
theorem genConfidenceInterval_reparam {𝒴 : Type*} [MeasurableSpace 𝒴]
    {PΞ PΘ : ℝ → Measure 𝒴} {gΞ gΘ : ℝ → 𝒴 → ℝ} {Ξ Θ : Set ℝ} {τ : ℝ → ℝ}
    (hbij : Set.BijOn τ Ξ Θ) (hP : ∀ ξ ∈ Ξ, PΞ ξ = PΘ (τ ξ))
    (hg : ∀ ξ ∈ Ξ, ∀ y', gΞ ξ y' = gΘ (τ ξ) y') (k : ℝ) (y : 𝒴) :
    τ '' genConfidenceInterval PΞ gΞ Ξ k y = genConfidenceInterval PΘ gΘ Θ k y := by
  ext θ; constructor
  · rintro ⟨ξ, hξ_ci, rfl⟩
    exact (mem_genConfidenceInterval_reparam hbij.mapsTo hP hg k y hξ_ci.1).mp hξ_ci
  · intro hθ_ci; obtain ⟨ξ, hξ, rfl⟩ := hbij.surjOn hθ_ci.1
    exact ⟨ξ, (mem_genConfidenceInterval_reparam hbij.mapsTo hP hg k y hξ).mpr hθ_ci, rfl⟩

/-- Order-connectedness of generalized confidence sets when $\theta \mapsto \bar{g}(\theta, y)$
is monotone on $\Theta$. -/
theorem ordConnected_genConfidenceInterval_of_mono {𝒴 : Type*} [MeasurableSpace 𝒴]
    {P : ℝ → Measure 𝒴} {g : ℝ → 𝒴 → ℝ} {Θ : Set ℝ}
    (hΘ : Θ.OrdConnected) (k : ℝ) (y : 𝒴)
    (hmono : MonotoneOn (fun θ ↦ stdGenEstimator P g θ y) Θ) :
    (genConfidenceInterval P g Θ k y).OrdConnected := by
  refine ⟨fun θ₁ h₁ θ₂ h₂ θ hθ ↦ ⟨hΘ.out h₁.1 h₂.1 hθ,
    lt_of_lt_of_le h₁.2.1 (hmono h₁.1 (hΘ.out h₁.1 h₂.1 hθ) hθ.1),
    lt_of_le_of_lt (hmono (hΘ.out h₁.1 h₂.1 hθ) h₂.1 hθ.2) h₂.2.2⟩⟩

/-- Order-connectedness of generalized confidence sets when $\theta \mapsto \bar{g}(\theta, y)$
is antitone on $\Theta$. -/
theorem ordConnected_genConfidenceInterval_of_antitone {𝒴 : Type*} [MeasurableSpace 𝒴]
    {P : ℝ → Measure 𝒴} {g : ℝ → 𝒴 → ℝ} {Θ : Set ℝ}
    (hΘ : Θ.OrdConnected) (k : ℝ) (y : 𝒴)
    (hanti : AntitoneOn (fun θ ↦ stdGenEstimator P g θ y) Θ) :
    (genConfidenceInterval P g Θ k y).OrdConnected := by
  refine ⟨fun θ₁ h₁ θ₂ h₂ θ hθ ↦ ⟨hΘ.out h₁.1 h₂.1 hθ,
    lt_of_lt_of_le h₂.2.1 (hanti (hΘ.out h₁.1 h₂.1 hθ) h₂.1 hθ.2),
    lt_of_le_of_lt (hanti h₁.1 (hΘ.out h₁.1 h₂.1 hθ) hθ.1) h₁.2.2⟩⟩

/-- Confidence interval of a linear approximation $b(\theta - \hat{\theta})$ with nonzero slope $b$:
$\{\theta : -k < b(\theta - \hat{\theta}) < k\} =
(\hat{\theta} - k |b|^{-1}, \hat{\theta} + k |b|^{-1})$. -/
theorem linearApproxConfidenceInterval_eq_Ioo {b : ℝ} (hb : b ≠ 0) (θhat k : ℝ) :
    {θ : ℝ | -k < b * (θ - θhat) ∧ b * (θ - θhat) < k} =
      Set.Ioo (θhat - k * |b|⁻¹) (θhat + k * |b|⁻¹) := by
  have hb_pos : 0 < |b| := abs_pos.mpr hb
  ext θ; simp only [Set.mem_ofPred_eq, Set.mem_Ioo, ← abs_lt, abs_mul]
  rw [← lt_div_iff₀' hb_pos, div_eq_mul_inv, abs_sub_lt_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Negative-slope form of `linearApproxConfidenceInterval_eq_Ioo`: for $b < 0$,
$\{\theta : -k < b(\theta - \hat{\theta}) < k\} = (\hat{\theta} + k / b, \hat{\theta} - k / b)$. -/
theorem linearApproxConfidenceInterval_eq_Ioo_of_neg {b : ℝ} (hb : b < 0) (θhat k : ℝ) :
    {θ : ℝ | -k < b * (θ - θhat) ∧ b * (θ - θhat) < k} =
      Set.Ioo (θhat + k / b) (θhat - k / b) := by
  rw [linearApproxConfidenceInterval_eq_Ioo hb.ne θhat k, abs_of_neg hb]; congr 1 <;> ring

/-- Reciprocal slope $|b|^{-1}$ for $b = -\sqrt{\Lambda(\hat{\theta})}$ equals standard error
$\sqrt{\mathrm{Var}_{P_\theta}(\hat{\theta})}$. -/
theorem inv_abs_slope_eq_sqrt_variance {𝒴 : Type*} [MeasurableSpace 𝒴]
    {P : ℝ → Measure 𝒴} {u : 𝒴 → ℝ} {θ : ℝ}
    (hunb : ∀ᶠ s in 𝓝 θ, meanFunc P u s = s) (hvar : 0 < variance u (P θ)) :
    |(-√(InformationTheory.pointEstimatorLambda P u θ))|⁻¹ = √(variance u (P θ)) := by
  rw [InformationTheory.pointEstimatorLambda_of_unbiased
      (hunb.mono fun s hs ↦ by rwa [← meanFunc_apply]),
    abs_neg, abs_of_pos (Real.sqrt_pos.mpr (inv_pos.mpr hvar)), Real.sqrt_inv, inv_inv]

/-- Unbiased standard-error interval $\hat{\theta} \pm k \sqrt{\mathrm{Var}(\hat{\theta})}$
from the linear approximation with slope $b = -\sqrt{\Lambda(\hat{\theta})}$. -/
theorem linearApproxConfidenceInterval_unbiased_eq_Ioo {𝒴 : Type*} [MeasurableSpace 𝒴]
    {P : ℝ → Measure 𝒴} {u : 𝒴 → ℝ} {θ : ℝ}
    (hunb : ∀ᶠ s in 𝓝 θ, meanFunc P u s = s)
    (hvar : 0 < variance u (P θ)) (θhat k : ℝ) :
    let b := -√(InformationTheory.pointEstimatorLambda P u θ)
    {θ' : ℝ | -k < b * (θ' - θhat) ∧ b * (θ' - θhat) < k} =
      Set.Ioo (θhat - k * √(variance u (P θ))) (θhat + k * √(variance u (P θ))) := by
  intro b
  have hb : b ≠ 0 := by
    dsimp [b]
    rw [InformationTheory.pointEstimatorLambda_of_unbiased
      (hunb.mono fun s hs ↦ by rwa [← meanFunc_apply])]
    exact neg_ne_zero.mpr (Real.sqrt_pos.mpr (inv_pos.mpr hvar)).ne'
  rw [linearApproxConfidenceInterval_eq_Ioo hb θhat k, inv_abs_slope_eq_sqrt_variance hunb hvar]

/-- Sharp continuous-variance version of `deriv_stdGenEstimator_pointToGen_at_estimate`: for an
unbiased point estimator `u` on an open set `Θ`, the parameter derivative of
$\bar{h}(\theta, y) = (u(y) - \theta)/\sqrt{V_\theta(u)}$ at $\theta_0 = u(y) \in \Theta$
equals $-\sqrt{\Lambda(u)(u(y))}$. -/
theorem deriv_stdGenEstimator_pointToGen_at_estimate_of_continuousAt {𝒴 : Type*} [MeasurableSpace 𝒴]
    {P : ℝ → Measure 𝒴} {Θ : Set ℝ} (hΘ : IsOpen Θ) {u : 𝒴 → ℝ}
    (hprob : ∀ θ ∈ Θ, IsProbabilityMeasure (P θ)) (hu_meas : ∀ θ ∈ Θ, AEStronglyMeasurable u (P θ))
    (hunb : ∀ θ ∈ Θ, meanFunc P u θ = θ) {y : 𝒴} (hy : u y ∈ Θ)
    (hvar_pos : 0 < variance u (P (u y)))
    (hvar_cont : ContinuousAt (fun s ↦ variance u (P s)) (u y)) :
    deriv (fun s ↦ stdGenEstimator P (pointToGen P u) s y) (u y) =
      -√(InformationTheory.pointEstimatorLambda P u (u y)) := by
  have hΘ_nhds : Θ ∈ 𝓝 (u y) := hΘ.mem_nhds hy
  have hstd_ev : (fun s ↦ stdGenEstimator P (pointToGen P u) s y) =ᶠ[𝓝 (u y)]
      fun s ↦ (u y - s) * (√(variance u (P s)))⁻¹ := by
    filter_upwards [hΘ_nhds] with s hs
    have : IsProbabilityMeasure (P s) := hprob s hs
    rw [stdGenEstimator_apply, pointToGen_apply, hunb s hs,
      variance_pointToGen (hu_meas s hs), div_eq_mul_inv]
  have hderiv_phi : HasDerivAt (fun s : ℝ ↦ (u y - s) * (√(variance u (P s)))⁻¹)
      (-(√(variance u (P (u y))))⁻¹) (u y) := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hadd : Tendsto (fun t : ℝ ↦ u y + t) (𝓝[≠] 0) (𝓝 (u y)) := by
      have hc : Tendsto (fun t : ℝ ↦ u y + t) (𝓝 0) (𝓝 (u y + 0)) :=
        (continuousAt_const.add continuousAt_id).tendsto
      rw [add_zero] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    have hinv_cont : ContinuousAt (fun s ↦ -(√(variance u (P s)))⁻¹) (u y) :=
      ((hvar_cont.sqrt).inv₀ (Real.sqrt_pos.mpr hvar_pos).ne').neg
    refine (hinv_cont.tendsto.comp hadd).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [Function.comp_apply, sub_self, zero_mul, sub_zero, smul_eq_mul,
      show u y - (u y + t) = -t by ring, neg_mul, mul_neg, ← mul_assoc,
      inv_mul_cancel₀ ht, one_mul]
  have hderiv := (hderiv_phi.congr_of_eventuallyEq hstd_ev).deriv
  have hunb_nhds : ∀ᶠ s in 𝓝 (u y), ∫ x, u x ∂(P s) = s :=
    eventually_of_mem hΘ_nhds fun s hs ↦ by rw [← meanFunc_apply, hunb s hs]
  rw [hderiv, InformationTheory.pointEstimatorLambda_of_unbiased hunb_nhds, Real.sqrt_inv]

/-- For an unbiased point estimator `u` on an open set `Θ` with positive differentiable variance at
$\theta_0 = u(y) \in \Theta$, the tangent slope of $\theta \mapsto \bar{h}(\theta, y)$ at the
estimate $u(y)$ equals $-\sqrt{\Lambda(u)(u(y))}$. -/
theorem deriv_stdGenEstimator_pointToGen_at_estimate {𝒴 : Type*} [MeasurableSpace 𝒴]
    {P : ℝ → Measure 𝒴} {Θ : Set ℝ} (hΘ : IsOpen Θ) {u : 𝒴 → ℝ}
    (hprob : ∀ θ ∈ Θ, IsProbabilityMeasure (P θ)) (hu_meas : ∀ θ ∈ Θ, AEStronglyMeasurable u (P θ))
    (hunb : ∀ θ ∈ Θ, meanFunc P u θ = θ) {y : 𝒴} (hy : u y ∈ Θ)
    (hvar_pos : 0 < variance u (P (u y)))
    (hvar_diff : DifferentiableAt ℝ (fun s ↦ variance u (P s)) (u y)) :
    deriv (fun s ↦ stdGenEstimator P (pointToGen P u) s y) (u y) =
      -√(InformationTheory.pointEstimatorLambda P u (u y)) :=
  deriv_stdGenEstimator_pointToGen_at_estimate_of_continuousAt hΘ hprob hu_meas hunb hy hvar_pos
    hvar_diff.continuousAt

private lemma Ioo_eq_Ioo_endpoints {a₁ b₁ a₂ b₂ : ℝ} (hab : a₁ < b₁)
    (h : Set.Ioo a₁ b₁ = Set.Ioo a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hmid : (a₁ + b₁) / 2 ∈ Set.Ioo a₁ b₁ := ⟨by linarith, by linarith⟩
  rw [h] at hmid
  have hab₂ : a₂ < b₂ := lt_trans hmid.1 hmid.2
  have ha : a₁ = a₂ := by
    by_contra! hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hm1 : a₁ < min b₁ a₂ := lt_min hab hlt
      have hm : (a₁ + min b₁ a₂) / 2 ∈ Set.Ioo a₁ b₁ :=
        ⟨by linarith, lt_of_lt_of_le (by linarith) (min_le_left b₁ a₂)⟩
      rw [h] at hm
      have : a₂ < min b₁ a₂ := by linarith [hm.1]
      exact (min_le_right b₁ a₂).not_gt this
    · have hm1 : a₂ < min b₂ a₁ := lt_min hab₂ hlt
      have hm : (a₂ + min b₂ a₁) / 2 ∈ Set.Ioo a₂ b₂ :=
        ⟨by linarith, lt_of_lt_of_le (by linarith) (min_le_left b₂ a₁)⟩
      rw [← h] at hm
      have : a₁ < min b₂ a₁ := by linarith [hm.1]
      exact (min_le_right b₂ a₁).not_gt this
  have hb : b₁ = b₂ := by
    by_contra! hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hm1 : max a₂ b₁ < b₂ := max_lt hab₂ hlt
      have hm : (max a₂ b₁ + b₂) / 2 ∈ Set.Ioo a₂ b₂ :=
        ⟨lt_of_le_of_lt (le_max_left a₂ b₁) (by linarith), by linarith⟩
      rw [← h] at hm
      have : max a₂ b₁ < b₁ := by linarith [hm.2]
      exact (le_max_right a₂ b₁).not_gt this
    · have hm1 : max a₁ b₂ < b₁ := max_lt hab hlt
      have hm : (max a₁ b₂ + b₁) / 2 ∈ Set.Ioo a₁ b₁ :=
        ⟨lt_of_le_of_lt (le_max_left a₁ b₂) (by linarith), by linarith⟩
      rw [h] at hm
      have : max a₁ b₂ < b₂ := by linarith [hm.2]
      exact (le_max_right a₁ b₂).not_gt this
  exact ⟨ha, hb⟩

/-- Non-invariance of linear-approximation confidence intervals under nonlinear reparametrization:
for any center $\xi_0 \in \mathbb{R}$ and half-width $\delta > 0$, the exponential image
$\exp((\xi_0 - \delta, \xi_0 + \delta))$ is not a symmetric interval around $\exp(\xi_0)$. -/
theorem linearApproxConfidenceInterval_not_reparam_invariant (ξ₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ¬ ∃ r : ℝ, Real.exp '' Set.Ioo (ξ₀ - δ) (ξ₀ + δ) =
      Set.Ioo (Real.exp ξ₀ - r) (Real.exp ξ₀ + r) := by
  rintro ⟨r, hr⟩
  have himg : Real.exp '' Set.Ioo (ξ₀ - δ) (ξ₀ + δ) =
      Set.Ioo (Real.exp (ξ₀ - δ)) (Real.exp (ξ₀ + δ)) := by
    ext y; constructor
    · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
      exact ⟨Real.exp_lt_exp.mpr hx1, Real.exp_lt_exp.mpr hx2⟩
    · rintro ⟨hy1, hy2⟩
      have hy_pos : 0 < y := lt_trans (Real.exp_pos _) hy1
      exact ⟨Real.log y, ⟨(Real.lt_log_iff_exp_lt hy_pos).mpr hy1,
        (Real.log_lt_iff_lt_exp hy_pos).mpr hy2⟩, Real.exp_log hy_pos⟩
  rw [himg] at hr
  have hab : Real.exp (ξ₀ - δ) < Real.exp (ξ₀ + δ) := Real.exp_lt_exp.mpr (by linarith)
  obtain ⟨hlo, hhi⟩ := Ioo_eq_Ioo_endpoints hab hr
  have hsum : Real.exp (ξ₀ + δ) + Real.exp (ξ₀ - δ) = 2 * Real.exp ξ₀ := by linarith
  have he : 1 < Real.exp δ := Real.one_lt_exp_iff.mpr hδ
  have he_pos : 0 < Real.exp δ := Real.exp_pos δ
  have hgap : 0 < Real.exp ξ₀ * ((Real.exp δ - 1) ^ 2 / Real.exp δ) :=
    mul_pos (Real.exp_pos ξ₀) (div_pos (sq_pos_of_pos (sub_pos.mpr he)) he_pos)
  have hdecomp : Real.exp (ξ₀ + δ) + Real.exp (ξ₀ - δ) - 2 * Real.exp ξ₀ =
      Real.exp ξ₀ * ((Real.exp δ - 1) ^ 2 / Real.exp δ) := by
    rw [Real.exp_add, Real.exp_sub]
    field_simp [he_pos.ne']
    ring
  linarith

end ConfidenceIntervals

end Papers.arxiv_2208_03630

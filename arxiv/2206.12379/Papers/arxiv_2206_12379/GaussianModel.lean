module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Agustin G. Nogales, "The Bayes Estimator of
   a Conditional Density: Consistency", arXiv:2206.12379 (v1), https://arxiv.org/abs/2206.12379.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2206_12379.Framework

import Mathlib.MeasureTheory.Integral.Pi

/-!
# Bivariate Normal Bayesian Conditional Density Model

This module formalizes the bivariate normal model with normal prior of Agustín G. Nogales,
*"The Bayes Estimator of a Conditional Density: Consistency"*, `arXiv:2206.12379v1`
(Section 5, Example 3, lines 488–521), under standard Lean axioms.

Given a real parameter $\theta \in \mathbb{R}$ with normal prior $Q = N(\mu, \tau^2)$ ($\tau > 0$),
each observation $(X_1, X_2)$ has the bivariate normal distribution
$$N_2\!\left(\begin{pmatrix} \theta \\ \theta \end{pmatrix},
  \sigma^2 \begin{pmatrix} 1 & \rho \\ \rho & 1 \end{pmatrix}\right)$$
on $\mathbb{R} \times \mathbb{R}$ with $\sigma > 0$ and $\rho \in (-1, 1)$.

## Main declarations

- **Prior and bivariate normal sampling model**:
  `bivNormPrior`, `bivNormMargVar`, `bivNormCondVar`, `bivNormJointDensity`,
  `bivNormJointDensity_eq_mul_gaussianPDFReal`, `bivNormKernel`, `integral_snd_bivNormJointDensity`,
  `map_fst_bivNormKernel`, `bivNormCondDensity_eq_gaussianPDFReal`, `bivNormCondDensity_eq_exp`,
  `condDistrib_bivNormKernel`, `condDistrib_bivNormKernel_ae_volume`, `injective_bivNormKernel`.
- **Conjugate posterior and posterior predictive conditional distribution**:
  `bivNormSumStat`, `bivNormDenom`, `bivNormPostVar`, `bivNormPostMean`, `bivNormPredVar`,
  `bivNormPredCorr`, `bivNormPredCondMean`, `bivNormPredCondVar`, `bivNormSampleMargDensity`,
  `prod_bivNormJointDensity_mul_prior_eq`, `samplePosterior_bivNorm_ae_eq`,
  `integral_bivNormJointDensity_gaussianReal`, `samplePosteriorPredictive_bivNorm_ae_eq`,
  `bivNormBayesCondDensity_ae_eq`, `condDistrib_samplePosteriorPredictive_bivNorm_ae`,
  `condDistrib_samplePosteriorPredictive_bivNorm_ae_volume`.
- **Counterexample to the displayed predictive parameter formulas**:
  `bivNormPaperAn`, `bivNormPaperRho1`, `bivNormPaperSigma1Sq`, `bivNormPaperM1`,
  `bivNormPaperCondMean`, `bivNormPredCondMean_counterexample_eq_one`,
  `bivNormPaperCondMean_counterexample_eq_zero`, `bivNormPaperCondMean_ne_predCondMean`,
  `not_ae_condDistrib_eq_bivNormPaperGaussian_volume`,
  `not_ae_extendedJointMeasure_condDistrib_eq_bivNormPaperGaussian`.

## Source correspondence

- **Section 5, Example 3** (lines 488–521): bivariate normal sampling kernel $R_\theta$ on
  $\mathbb{R}^2$, Gaussian prior $Q = N(\mu, \tau^2)$, conditional Lebesgue density
  $f_\theta^{X_2 \mid X_1 = x_1}$ (lines 516–517), conjugate posterior law $R_{n, x'}^*$,
  posterior predictive law $(R_{n, x'}^*)^R$, and Bayes conditional density estimator
  $(f_{n, x'}^*)^{p_2 \mid p_1 = x_1}$.

## Formalization Notes

In `arXiv:2206.12379v1`, Section 5, Example 3 (lines 509–513), the displayed parameters $\rho_1$,
$\sigma_1^2$, and $m_1(x')$ quoted for the posterior predictive conditional distribution do not
match the actual Bayesian posterior predictive conditional law of the stated model. For instance,
at $\mu = 0$, $\sigma = 1$, $\tau = 1$, $\rho = 0$, and $n = 1$, the displayed formula gives
$\rho_1 = 0$ and conditional mean $s_1(x') / 10$ (independent of $x_1$, equal to $0$ at
$x'_0 = ((0, 0))$ and $x_1 = 4$), whereas the posterior given $x'$ is $N(s_1(x') / 3, 1 / 3)$, the
predictive correlation is $\rho_n = 1 / 4$, and the true conditional mean is
$(s_1(x') + x_1) / 4$ (equal to $1$ at $x'_0$ and $x_1 = 4$). Both the exact repaired closed form
for all $n \in \mathbb{N}$ and a measure-theoretic refutation of the displayed formula modulo
arbitrary null sets are formalized below.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2206_12379

/-! ### Prior and bivariate normal joint Lebesgue density -/

/-- Normal prior measure $Q = N(\mu, \tau^2)$ on the real parameter space $\Theta = \mathbb{R}$. -/
noncomputable def bivNormPrior (μ τ : ℝ) : Measure ℝ :=
  ProbabilityTheory.gaussianReal μ (Real.toNNReal (τ ^ 2))

/-- Unfolding equation for `bivNormPrior`. -/
@[grind =] theorem bivNormPrior_def (μ τ : ℝ) :
    bivNormPrior μ τ = ProbabilityTheory.gaussianReal μ (Real.toNNReal (τ ^ 2)) := rfl

instance (μ τ : ℝ) : IsProbabilityMeasure (bivNormPrior μ τ) := by
  unfold bivNormPrior; infer_instance

/-- Marginal variance $\sigma^2 \in \mathbb{R}_{\ge 0}$ of each coordinate under the bivariate
normal model. -/
noncomputable def bivNormMargVar (σ : ℝ) : ℝ≥0 :=
  Real.toNNReal (σ ^ 2)

/-- Unfolding equation for `bivNormMargVar`. -/
@[grind =] theorem bivNormMargVar_def (σ : ℝ) :
    bivNormMargVar σ = Real.toNNReal (σ ^ 2) := rfl

/-- Coercion of `bivNormMargVar σ` to `ℝ` equals $\sigma^2$. -/
@[simp, grind =] theorem coe_bivNormMargVar (σ : ℝ) :
    (bivNormMargVar σ : ℝ) = σ ^ 2 :=
  Real.coe_toNNReal (σ ^ 2) (sq_nonneg σ)

private lemma toNNReal_ne_zero_of_pos {x : ℝ} (hx : 0 < x) : Real.toNNReal x ≠ 0 := by
  intro h
  have h0 : (Real.toNNReal x : ℝ) = 0 := by simp [h]
  rw [Real.coe_toNNReal x hx.le] at h0
  linarith

/-- `bivNormMargVar σ` is nonzero whenever $\sigma > 0$. -/
theorem bivNormMargVar_ne_zero {σ : ℝ} (hσ : 0 < σ) : bivNormMargVar σ ≠ 0 :=
  toNNReal_ne_zero_of_pos (sq_pos_of_pos hσ)

/-- Conditional variance $\sigma^2 (1 - \rho^2) \in \mathbb{R}_{\ge 0}$ of $X_2$ given $X_1 = x_1$
under the bivariate normal model. -/
noncomputable def bivNormCondVar (σ ρ : ℝ) : ℝ≥0 :=
  Real.toNNReal (σ ^ 2 * (1 - ρ ^ 2))

/-- Unfolding equation for `bivNormCondVar`. -/
@[grind =] theorem bivNormCondVar_def (σ ρ : ℝ) :
    bivNormCondVar σ ρ = Real.toNNReal (σ ^ 2 * (1 - ρ ^ 2)) := rfl

private lemma one_sub_sq_pos {ρ : ℝ} (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) : 0 < 1 - ρ ^ 2 := by
  have h1 : 0 < 1 - ρ := by linarith
  have h2 : 0 < 1 + ρ := by linarith
  nlinarith

/-- Coercion of `bivNormCondVar σ ρ` to `ℝ` equals $\sigma^2 (1 - \rho^2)$ for
$\rho \in (-1, 1)$. -/
theorem coe_bivNormCondVar {σ ρ : ℝ} (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) :
    (bivNormCondVar σ ρ : ℝ) = σ ^ 2 * (1 - ρ ^ 2) :=
  Real.coe_toNNReal _ (mul_nonneg (sq_nonneg σ) (one_sub_sq_pos hρ₁ hρ₂).le)

/-- `bivNormCondVar σ ρ` is nonzero whenever $\sigma > 0$ and $\rho \in (-1, 1)$. -/
theorem bivNormCondVar_ne_zero {σ ρ : ℝ} (hσ : 0 < σ) (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) :
    bivNormCondVar σ ρ ≠ 0 :=
  toNNReal_ne_zero_of_pos (mul_pos (sq_pos_of_pos hσ) (one_sub_sq_pos hρ₁ hρ₂))

/-- Joint Lebesgue density on $\mathbb{R} \times \mathbb{R}$ of the bivariate normal distribution
with mean $(\theta, \theta)$, common variance $\sigma^2$, and correlation $\rho$. -/
noncomputable def bivNormJointDensity (σ ρ θ : ℝ) (x : ℝ × ℝ) : ℝ :=
  (1 / (2 * Real.pi * σ ^ 2 * Real.sqrt (1 - ρ ^ 2))) *
    Real.exp (-(((x.1 - θ) ^ 2 - 2 * ρ * (x.1 - θ) * (x.2 - θ) + (x.2 - θ) ^ 2) /
      (2 * σ ^ 2 * (1 - ρ ^ 2))))

/-- Unfolding equation for `bivNormJointDensity`. -/
@[grind =] theorem bivNormJointDensity_def (σ ρ θ : ℝ) (x : ℝ × ℝ) :
    bivNormJointDensity σ ρ θ x =
      (1 / (2 * Real.pi * σ ^ 2 * Real.sqrt (1 - ρ ^ 2))) *
        Real.exp (-(((x.1 - θ) ^ 2 - 2 * ρ * (x.1 - θ) * (x.2 - θ) + (x.2 - θ) ^ 2) /
          (2 * σ ^ 2 * (1 - ρ ^ 2)))) := rfl

/-- Evaluation of `bivNormJointDensity` on an explicit coordinate pair $(x_1, x_2)$. -/
@[simp, grind =] theorem bivNormJointDensity_mk (σ ρ θ x₁ x₂ : ℝ) :
    bivNormJointDensity σ ρ θ (x₁, x₂) =
      (1 / (2 * Real.pi * σ ^ 2 * Real.sqrt (1 - ρ ^ 2))) *
        Real.exp (-(((x₁ - θ) ^ 2 - 2 * ρ * (x₁ - θ) * (x₂ - θ) + (x₂ - θ) ^ 2) /
          (2 * σ ^ 2 * (1 - ρ ^ 2)))) := rfl

/-- `bivNormJointDensity` is nonnegative everywhere. -/
theorem bivNormJointDensity_nonneg (σ ρ θ : ℝ) (x : ℝ × ℝ) :
    0 ≤ bivNormJointDensity σ ρ θ x := by
  rw [bivNormJointDensity]
  positivity

/-- `bivNormJointDensity` is strictly positive for $\sigma > 0$ and $\rho \in (-1, 1)$. -/
theorem bivNormJointDensity_pos {σ ρ : ℝ} (hσ : 0 < σ) (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1)
    (θ : ℝ) (x : ℝ × ℝ) : 0 < bivNormJointDensity σ ρ θ x := by
  have hρ : 0 < 1 - ρ ^ 2 := one_sub_sq_pos hρ₁ hρ₂
  rw [bivNormJointDensity]
  positivity

/-- Joint measurability of `Function.uncurry (bivNormJointDensity σ ρ)`. -/
@[fun_prop] theorem measurable_uncurry_bivNormJointDensity (σ ρ : ℝ) :
    Measurable (Function.uncurry (bivNormJointDensity σ ρ)) := by
  unfold Function.uncurry bivNormJointDensity
  fun_prop

/-- Measurability of $x \mapsto \mathrm{bivNormJointDensity}\,\sigma\,\rho\,\theta\,x$. -/
@[fun_prop] theorem measurable_bivNormJointDensity (σ ρ θ : ℝ) :
    Measurable (bivNormJointDensity σ ρ θ) := by
  unfold bivNormJointDensity
  fun_prop

/-- Exact marginal-conditional factorization of `bivNormJointDensity` as the product of the marginal
one-dimensional Gaussian density $N(\theta, \sigma^2)$ in $x_1$ and the conditional Gaussian density
$N((1 - \rho)\theta + \rho x_1, \sigma^2(1 - \rho^2))$ in $x_2$. -/
theorem bivNormJointDensity_eq_mul_gaussianPDFReal {σ ρ : ℝ}
    (hσ : 0 < σ) (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) (θ x₁ x₂ : ℝ) :
    bivNormJointDensity σ ρ θ (x₁, x₂) =
      ProbabilityTheory.gaussianPDFReal θ (bivNormMargVar σ) x₁ *
        ProbabilityTheory.gaussianPDFReal ((1 - ρ) * θ + ρ * x₁) (bivNormCondVar σ ρ) x₂ := by
  have hρ : 0 < 1 - ρ ^ 2 := one_sub_sq_pos hρ₁ hρ₂
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hpi : 0 < 2 * Real.pi * σ ^ 2 := by positivity
  rw [bivNormJointDensity_mk, ProbabilityTheory.gaussianPDFReal, ProbabilityTheory.gaussianPDFReal,
    coe_bivNormMargVar, coe_bivNormCondVar hρ₁ hρ₂]
  have hpre : 1 / (2 * Real.pi * σ ^ 2 * Real.sqrt (1 - ρ ^ 2)) =
      (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ *
        (Real.sqrt (2 * Real.pi * (σ ^ 2 * (1 - ρ ^ 2))))⁻¹ := by
    rw [← mul_inv, ← Real.sqrt_mul hpi.le]
    have hmul : 2 * Real.pi * σ ^ 2 * (2 * Real.pi * (σ ^ 2 * (1 - ρ ^ 2))) =
        (2 * Real.pi * σ ^ 2) ^ 2 * (1 - ρ ^ 2) := by ring
    rw [hmul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hpi.le, one_div]
  have hexp : -(((x₁ - θ) ^ 2 - 2 * ρ * (x₁ - θ) * (x₂ - θ) + (x₂ - θ) ^ 2) /
        (2 * σ ^ 2 * (1 - ρ ^ 2))) =
      -(x₁ - θ) ^ 2 / (2 * σ ^ 2) +
        -(x₂ - ((1 - ρ) * θ + ρ * x₁)) ^ 2 / (2 * (σ ^ 2 * (1 - ρ ^ 2))) := by
    have hne1 : σ ^ 2 ≠ 0 := hσ2.ne'
    have hne2 : 1 - ρ ^ 2 ≠ 0 := hρ.ne'
    field_simp
    ring
  rw [hpre, hexp, Real.exp_add]
  ring

/-- Integrating `bivNormJointDensity` over the second coordinate $x_2$ recovers the first marginal
Gaussian density $N(\theta, \sigma^2)$ at $x_1$. -/
theorem integral_snd_bivNormJointDensity {σ ρ : ℝ} (hσ : 0 < σ) (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1)
    (θ x₁ : ℝ) :
    ∫ x₂, bivNormJointDensity σ ρ θ (x₁, x₂) ∂volume =
      ProbabilityTheory.gaussianPDFReal θ (bivNormMargVar σ) x₁ := by
  simp_rw [bivNormJointDensity_eq_mul_gaussianPDFReal hσ hρ₁ hρ₂ θ x₁]
  rw [integral_const_mul,
    ProbabilityTheory.integral_gaussianPDFReal_eq_one _ (bivNormCondVar_ne_zero hσ hρ₁ hρ₂),
    mul_one]

/-- `bivNormJointDensity` is integrable with respect to planar Lebesgue measure
`volume.prod volume`. -/
theorem integrable_bivNormJointDensity {σ ρ : ℝ} (hσ : 0 < σ) (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1)
    (θ : ℝ) : Integrable (bivNormJointDensity σ ρ θ) (volume.prod volume) := by
  refine ⟨(measurable_bivNormJointDensity σ ρ θ).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (bivNormJointDensity_nonneg σ ρ θ)),
    lintegral_prod _ (measurable_bivNormJointDensity σ ρ θ).ennreal_ofReal.aemeasurable]
  have h1 : ∀ x₁ : ℝ, ∫⁻ x₂, ENNReal.ofReal (bivNormJointDensity σ ρ θ (x₁, x₂)) ∂volume =
      ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal θ (bivNormMargVar σ) x₁) := fun x₁ ↦ by
    simp_rw [bivNormJointDensity_eq_mul_gaussianPDFReal hσ hρ₁ hρ₂ θ x₁]
    have hnn := ProbabilityTheory.gaussianPDFReal_nonneg θ (bivNormMargVar σ) x₁
    simp_rw [ENNReal.ofReal_mul hnn]
    rw [lintegral_const_mul _ (ProbabilityTheory.measurable_gaussianPDFReal _ _).ennreal_ofReal,
      ProbabilityTheory.lintegral_gaussianPDFReal_eq_one _ (bivNormCondVar_ne_zero hσ hρ₁ hρ₂),
      mul_one]
  simp_rw [h1]
  rw [ProbabilityTheory.lintegral_gaussianPDFReal_eq_one _ (bivNormMargVar_ne_zero hσ)]
  exact ENNReal.one_lt_top

/-- Conditional Lebesgue density of $X_2$ given $X_1 = x_1$ equals `gaussianPDFReal` with mean
$(1 - \rho)\theta + \rho x_1$ and variance $\sigma^2(1 - \rho^2)$. -/
theorem bivNormCondDensity_eq_gaussianPDFReal {σ ρ : ℝ} (hσ : 0 < σ) (hρ₁ : -1 < ρ)
    (hρ₂ : ρ < 1) (θ x₁ x₂ : ℝ) :
    bivNormJointDensity σ ρ θ (x₁, x₂) /
        (∫ t, bivNormJointDensity σ ρ θ (x₁, t) ∂volume) =
      ProbabilityTheory.gaussianPDFReal ((1 - ρ) * θ + ρ * x₁) (bivNormCondVar σ ρ) x₂ := by
  rw [integral_snd_bivNormJointDensity hσ hρ₁ hρ₂ θ x₁,
    bivNormJointDensity_eq_mul_gaussianPDFReal hσ hρ₁ hρ₂ θ x₁ x₂,
    mul_div_cancel_left₀ _
      (ProbabilityTheory.gaussianPDFReal_pos θ (bivNormMargVar σ) x₁
        (bivNormMargVar_ne_zero hσ)).ne']

/-- Explicit exponential formula for the conditional Lebesgue density of $X_2$ given $X_1 = x_1$. -/
theorem bivNormCondDensity_eq_exp {σ ρ : ℝ} (hσ : 0 < σ) (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1)
    (θ x₁ x₂ : ℝ) :
    bivNormJointDensity σ ρ θ (x₁, x₂) /
        (∫ t, bivNormJointDensity σ ρ θ (x₁, t) ∂volume) =
      (1 / (σ * Real.sqrt (2 * Real.pi * (1 - ρ ^ 2)))) *
        Real.exp (-(1 / (2 * σ ^ 2 * (1 - ρ ^ 2))) * (x₂ - (1 - ρ) * θ - ρ * x₁) ^ 2) := by
  rw [bivNormCondDensity_eq_gaussianPDFReal hσ hρ₁ hρ₂ θ x₁ x₂,
    ProbabilityTheory.gaussianPDFReal, coe_bivNormCondVar hρ₁ hρ₂]
  have hρ : 0 < 1 - ρ ^ 2 := one_sub_sq_pos hρ₁ hρ₂
  have hpre : (Real.sqrt (2 * Real.pi * (σ ^ 2 * (1 - ρ ^ 2))))⁻¹ =
      1 / (σ * Real.sqrt (2 * Real.pi * (1 - ρ ^ 2))) := by
    have hmul : 2 * Real.pi * (σ ^ 2 * (1 - ρ ^ 2)) =
        σ ^ 2 * (2 * Real.pi * (1 - ρ ^ 2)) := by ring
    rw [hmul, Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.le, one_div]
  have hexp : -(x₂ - ((1 - ρ) * θ + ρ * x₁)) ^ 2 / (2 * (σ ^ 2 * (1 - ρ ^ 2))) =
      -(1 / (2 * σ ^ 2 * (1 - ρ ^ 2))) * (x₂ - (1 - ρ) * θ - ρ * x₁) ^ 2 := by
    have hne1 : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
    have hne2 : 1 - ρ ^ 2 ≠ 0 := hρ.ne'
    field_simp
    ring
  rw [hpre, hexp]

/-! ### Bivariate normal sampling Markov kernel and parameter identifiability -/

private noncomputable def bivNormMargKernel (σ : ℝ) : Kernel ℝ ℝ where
  toFun θ := ProbabilityTheory.gaussianReal θ (bivNormMargVar σ)
  measurable' :=
    ProbabilityTheory.measurable_gaussianReal.comp (measurable_id.prodMk measurable_const)

@[simp] private lemma bivNormMargKernel_apply (σ θ : ℝ) :
    bivNormMargKernel σ θ = ProbabilityTheory.gaussianReal θ (bivNormMargVar σ) := rfl

private instance (σ : ℝ) : IsMarkovKernel (bivNormMargKernel σ) :=
  ⟨fun θ ↦ by rw [bivNormMargKernel_apply]; infer_instance⟩

private noncomputable def bivNormCondKernelPair (σ ρ : ℝ) : Kernel (ℝ × ℝ) ℝ where
  toFun p := ProbabilityTheory.gaussianReal ((1 - ρ) * p.1 + ρ * p.2) (bivNormCondVar σ ρ)
  measurable' :=
    ProbabilityTheory.measurable_gaussianReal.comp
      (((measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd)).prodMk
        measurable_const)

@[simp] private lemma bivNormCondKernelPair_apply (σ ρ : ℝ) (p : ℝ × ℝ) :
    bivNormCondKernelPair σ ρ p =
      ProbabilityTheory.gaussianReal ((1 - ρ) * p.1 + ρ * p.2) (bivNormCondVar σ ρ) := rfl

private instance (σ ρ : ℝ) : IsMarkovKernel (bivNormCondKernelPair σ ρ) :=
  ⟨fun p ↦ by rw [bivNormCondKernelPair_apply]; infer_instance⟩

private theorem withDensity_bivNormJointDensity_eq_compProd {σ ρ : ℝ}
    (hσ : 0 < σ) (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) (θ : ℝ) :
    (volume.prod volume).withDensity (fun x ↦ ENNReal.ofReal (bivNormJointDensity σ ρ θ x)) =
      (bivNormMargKernel σ ⊗ₖ bivNormCondKernelPair σ ρ) θ := by
  rw [Kernel.compProd_apply_eq_compProd_sectR]
  refine (Measure.ext_prod fun {A₁} {A₂} hA₁ hA₂ ↦ ?_).symm
  rw [withDensity_apply _ (hA₁.prod hA₂), ← Measure.prod_restrict,
    lintegral_prod _ (measurable_bivNormJointDensity σ ρ θ).ennreal_ofReal.aemeasurable,
    Measure.compProd_apply_prod hA₁ hA₂]
  symm
  rw [bivNormMargKernel_apply,
    ProbabilityTheory.gaussianReal_of_var_ne_zero θ (bivNormMargVar_ne_zero hσ),
    restrict_withDensity hA₁,
    lintegral_withDensity_eq_lintegral_mul _ (ProbabilityTheory.measurable_gaussianPDF _ _)
      ((Kernel.sectR (bivNormCondKernelPair σ ρ) θ).measurable_coe hA₂)]
  refine setLIntegral_congr_fun hA₁ fun x₁ _ ↦ ?_
  dsimp only [Pi.mul_apply, Kernel.sectR_apply]
  rw [bivNormCondKernelPair_apply,
    ProbabilityTheory.gaussianReal_apply _ (bivNormCondVar_ne_zero hσ hρ₁ hρ₂) A₂,
    ← lintegral_const_mul _ (ProbabilityTheory.measurable_gaussianPDF _ _)]
  refine lintegral_congr fun x₂ ↦ ?_
  rw [ProbabilityTheory.gaussianPDF_def, ProbabilityTheory.gaussianPDF_def,
    ← ENNReal.ofReal_mul (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _),
    ← bivNormJointDensity_eq_mul_gaussianPDFReal hσ hρ₁ hρ₂ θ x₁ x₂]

/-- Bivariate normal sampling Markov kernel $R : \mathrm{Kernel}\,\mathbb{R}\,(\mathbb{R} \times
\mathbb{R})$ sending $\theta$ to the measure with joint Lebesgue density
`bivNormJointDensity σ ρ θ`. -/
noncomputable def bivNormKernel (σ ρ : ℝ) (hσ : 0 < σ) (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) :
    Kernel ℝ (ℝ × ℝ) where
  toFun θ := (volume.prod volume).withDensity
    (fun x ↦ ENNReal.ofReal (bivNormJointDensity σ ρ θ x))
  measurable' := by
    have heq : (fun θ ↦ (volume.prod volume).withDensity
          (fun x ↦ ENNReal.ofReal (bivNormJointDensity σ ρ θ x))) =
        ⇑(bivNormMargKernel σ ⊗ₖ bivNormCondKernelPair σ ρ) :=
      funext (withDensity_bivNormJointDensity_eq_compProd hσ hρ₁ hρ₂)
    rw [heq]
    exact (bivNormMargKernel σ ⊗ₖ bivNormCondKernelPair σ ρ).measurable

/-- Evaluation of `bivNormKernel` at $\theta \in \mathbb{R}$ as a planar `withDensity` measure. -/
@[simp, grind =] theorem bivNormKernel_apply (σ ρ : ℝ) (hσ : 0 < σ) (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1)
    (θ : ℝ) :
    bivNormKernel σ ρ hσ hρ₁ hρ₂ θ =
      (volume.prod volume).withDensity
        (fun x ↦ ENNReal.ofReal (bivNormJointDensity σ ρ θ x)) := rfl

private theorem bivNormKernel_eq_compProd {σ ρ : ℝ} (hσ : 0 < σ) (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) :
    bivNormKernel σ ρ hσ hρ₁ hρ₂ = bivNormMargKernel σ ⊗ₖ bivNormCondKernelPair σ ρ := by
  ext θ : 1
  exact withDensity_bivNormJointDensity_eq_compProd hσ hρ₁ hρ₂ θ

instance (σ ρ : ℝ) (hσ : 0 < σ) (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) :
    IsMarkovKernel (bivNormKernel σ ρ hσ hρ₁ hρ₂) := by
  rw [bivNormKernel_eq_compProd hσ hρ₁ hρ₂]
  infer_instance

/-- First coordinate marginal of `bivNormKernel` at $\theta$ is $N(\theta, \sigma^2)$. -/
@[grind =] theorem map_fst_bivNormKernel {σ ρ : ℝ} (hσ : 0 < σ) (hρ₁ : -1 < ρ)
    (hρ₂ : ρ < 1) (θ : ℝ) :
    (bivNormKernel σ ρ hσ hρ₁ hρ₂ θ).map Prod.fst =
      ProbabilityTheory.gaussianReal θ (bivNormMargVar σ) := by
  rw [bivNormKernel_eq_compProd hσ hρ₁ hρ₂, ← Kernel.fst_apply, Kernel.fst_compProd,
    bivNormMargKernel_apply]

/-- Regular conditional distribution of $X_2$ given $X_1$ under `bivNormKernel` agrees almost
everywhere with respect to the first marginal with $x_1 \mapsto N((1 - \rho)\theta + \rho x_1,
\sigma^2(1 - \rho^2))$. -/
theorem condDistrib_bivNormKernel {σ ρ : ℝ} (hσ : 0 < σ) (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) (θ : ℝ) :
    condDistrib Prod.snd Prod.fst (bivNormKernel σ ρ hσ hρ₁ hρ₂ θ) =ᵐ[(bivNormKernel σ ρ hσ hρ₁
        hρ₂ θ).map Prod.fst]
      fun x₁ ↦ ProbabilityTheory.gaussianReal ((1 - ρ) * θ + ρ * x₁) (bivNormCondVar σ ρ) := by
  have hcd := condDistrib_ae_eq_of_measure_eq_compProd
    (μ := bivNormKernel σ ρ hσ hρ₁ hρ₂ θ)
    measurable_fst.aemeasurable measurable_snd.aemeasurable
    (κ := Kernel.sectR (bivNormCondKernelPair σ ρ) θ)
    (by
      have hid : (fun x : ℝ × ℝ ↦ (x.1, x.2)) = id := rfl
      rw [hid, Measure.map_id, map_fst_bivNormKernel hσ hρ₁ hρ₂ θ,
        bivNormKernel_eq_compProd hσ hρ₁ hρ₂, Kernel.compProd_apply_eq_compProd_sectR,
        bivNormMargKernel_apply])
  exact hcd

/-- Regular conditional distribution of $X_2$ given $X_1$ under `bivNormKernel` agrees Lebesgue
almost everywhere with $x_1 \mapsto N((1 - \rho)\theta + \rho x_1, \sigma^2(1 - \rho^2))$. -/
theorem condDistrib_bivNormKernel_ae_volume {σ ρ : ℝ} (hσ : 0 < σ) (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1)
    (θ : ℝ) :
    condDistrib Prod.snd Prod.fst (bivNormKernel σ ρ hσ hρ₁ hρ₂ θ) =ᵐ[volume]
      fun x₁ ↦ ProbabilityTheory.gaussianReal ((1 - ρ) * θ + ρ * x₁) (bivNormCondVar σ ρ) := by
  have hcd := condDistrib_bivNormKernel hσ hρ₁ hρ₂ θ
  rw [map_fst_bivNormKernel hσ hρ₁ hρ₂ θ] at hcd
  exact (ProbabilityTheory.gaussianReal_absolutelyContinuous' θ (bivNormMargVar_ne_zero hσ)).ae_le
    hcd

/-- Identifiability of the location parameter $\theta$ in `bivNormKernel`. -/
theorem injective_bivNormKernel {σ ρ : ℝ} (hσ : 0 < σ) (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) :
    Function.Injective (bivNormKernel σ ρ hσ hρ₁ hρ₂) := by
  intro θ₁ θ₂ h
  have hmap := congr_arg (fun ν : Measure (ℝ × ℝ) ↦ ν.map Prod.fst) h
  rw [map_fst_bivNormKernel hσ hρ₁ hρ₂ θ₁, map_fst_bivNormKernel hσ hρ₁ hρ₂ θ₂] at hmap
  exact (ProbabilityTheory.gaussianReal_ext_iff.mp hmap).1

/-! ### Conjugate posterior parameters and completion of squares -/

/-- Sufficient sum statistic $s_1(x') = \sum_{i = 1}^n (x'_{i, 1} + x'_{i, 2})$ of an $n$-sample. -/
def bivNormSumStat (n : ℕ) (x' : Fin n → ℝ × ℝ) : ℝ :=
  ∑ i : Fin n, ((x' i).1 + (x' i).2)

/-- Unfolding equation for `bivNormSumStat`. -/
@[simp, grind =] theorem bivNormSumStat_def (n : ℕ) (x' : Fin n → ℝ × ℝ) :
    bivNormSumStat n x' = ∑ i : Fin n, ((x' i).1 + (x' i).2) := rfl

/-- Conjugate precision denominator $2 n \tau^2 + \sigma^2 (1 + \rho)$. -/
def bivNormDenom (σ τ ρ : ℝ) (n : ℕ) : ℝ :=
  2 * (n : ℝ) * τ ^ 2 + σ ^ 2 * (1 + ρ)

/-- Unfolding equation for `bivNormDenom`. -/
@[simp, grind =] theorem bivNormDenom_def (σ τ ρ : ℝ) (n : ℕ) :
    bivNormDenom σ τ ρ n = 2 * (n : ℝ) * τ ^ 2 + σ ^ 2 * (1 + ρ) := rfl

/-- `bivNormDenom` is strictly positive for $\sigma > 0$ and $\rho > -1$. -/
theorem bivNormDenom_pos {σ : ℝ} (τ : ℝ) {ρ : ℝ} (hσ : 0 < σ) (hρ₁ : -1 < ρ) (n : ℕ) :
    0 < bivNormDenom σ τ ρ n := by
  rw [bivNormDenom]
  have h1 : 0 < 1 + ρ := by linarith
  have h2 : 0 ≤ 2 * (n : ℝ) * τ ^ 2 := by positivity
  have h3 : 0 < σ ^ 2 * (1 + ρ) := mul_pos (sq_pos_of_pos hσ) h1
  linarith

/-- Posterior variance $\tau_n^2 = \sigma^2 \tau^2 (1 + \rho) / (2 n \tau^2 + \sigma^2(1 + \rho))$
of $\theta$ given an $n$-sample. -/
noncomputable def bivNormPostVar (σ τ ρ : ℝ) (n : ℕ) : ℝ :=
  σ ^ 2 * τ ^ 2 * (1 + ρ) / bivNormDenom σ τ ρ n

/-- Unfolding equation for `bivNormPostVar`. -/
@[grind =] theorem bivNormPostVar_def (σ τ ρ : ℝ) (n : ℕ) :
    bivNormPostVar σ τ ρ n = σ ^ 2 * τ ^ 2 * (1 + ρ) / bivNormDenom σ τ ρ n := rfl

/-- `bivNormPostVar` is strictly positive for $\sigma > 0$, $\tau > 0$, and $\rho > -1$. -/
theorem bivNormPostVar_pos {σ τ ρ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hρ₁ : -1 < ρ) (n : ℕ) :
    0 < bivNormPostVar σ τ ρ n := by
  rw [bivNormPostVar]
  have h1 : 0 < 1 + ρ := by linarith
  exact div_pos (mul_pos (mul_pos (sq_pos_of_pos hσ) (sq_pos_of_pos hτ)) h1)
    (bivNormDenom_pos τ hσ hρ₁ n)

/-- Posterior mean $m_n(x') = \frac{s_1(x') \tau^2 + \mu \sigma^2 (1 + \rho)}{2 n \tau^2 +
\sigma^2(1 + \rho)}$ of $\theta$ given an $n$-sample $x'$. -/
noncomputable def bivNormPostMean (μ σ τ ρ : ℝ) (n : ℕ) (x' : Fin n → ℝ × ℝ) : ℝ :=
  (bivNormSumStat n x' * τ ^ 2 + μ * σ ^ 2 * (1 + ρ)) / bivNormDenom σ τ ρ n

/-- Unfolding equation for `bivNormPostMean`. -/
@[grind =] theorem bivNormPostMean_def (μ σ τ ρ : ℝ) (n : ℕ) (x' : Fin n → ℝ × ℝ) :
    bivNormPostMean μ σ τ ρ n x' =
      (bivNormSumStat n x' * τ ^ 2 + μ * σ ^ 2 * (1 + ρ)) / bivNormDenom σ τ ρ n := rfl

/-- Posterior predictive marginal variance $\sigma_n^2 = \sigma^2 + \tau_n^2$. -/
noncomputable def bivNormPredVar (σ τ ρ : ℝ) (n : ℕ) : ℝ :=
  σ ^ 2 + bivNormPostVar σ τ ρ n

/-- Unfolding equation for `bivNormPredVar`. -/
@[grind =] theorem bivNormPredVar_def (σ τ ρ : ℝ) (n : ℕ) :
    bivNormPredVar σ τ ρ n = σ ^ 2 + bivNormPostVar σ τ ρ n := rfl

/-- `bivNormPredVar` is strictly positive for $\sigma > 0$, $\tau > 0$, and $\rho > -1$. -/
theorem bivNormPredVar_pos {σ τ ρ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hρ₁ : -1 < ρ) (n : ℕ) :
    0 < bivNormPredVar σ τ ρ n :=
  add_pos (sq_pos_of_pos hσ) (bivNormPostVar_pos hσ hτ hρ₁ n)

/-- Posterior predictive correlation $\rho_n = \frac{\rho \sigma^2 + \tau_n^2}{\sigma^2 + \tau_n^2}$
between the coordinates $(X_1, X_2)$ of a fresh observation. -/
noncomputable def bivNormPredCorr (σ τ ρ : ℝ) (n : ℕ) : ℝ :=
  (ρ * σ ^ 2 + bivNormPostVar σ τ ρ n) / bivNormPredVar σ τ ρ n

/-- Unfolding equation for `bivNormPredCorr`. -/
@[grind =] theorem bivNormPredCorr_def (σ τ ρ : ℝ) (n : ℕ) :
    bivNormPredCorr σ τ ρ n = (ρ * σ ^ 2 + bivNormPostVar σ τ ρ n) / bivNormPredVar σ τ ρ n := rfl

/-- The posterior predictive correlation $\rho_n$ lies strictly in $(-1, 1)$ whenever $\sigma > 0$,
$\tau > 0$, and $\rho \in (-1, 1)$. -/
theorem bivNormPredCorr_bounds {σ τ ρ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hρ₁ : -1 < ρ)
    (hρ₂ : ρ < 1) (n : ℕ) :
    -1 < bivNormPredCorr σ τ ρ n ∧ bivNormPredCorr σ τ ρ n < 1 := by
  have hv : 0 < bivNormPostVar σ τ ρ n := bivNormPostVar_pos hσ hτ hρ₁ n
  have hpv : 0 < bivNormPredVar σ τ ρ n := bivNormPredVar_pos hσ hτ hρ₁ n
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  rw [bivNormPredCorr]
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ hpv, bivNormPredVar]
    nlinarith
  · rw [div_lt_iff₀ hpv, bivNormPredVar]
    nlinarith

/-- Posterior predictive conditional mean $(1 - \rho_n) m_n(x') + \rho_n x_1$ of $X_2$ given
$X_1 = x_1$ and an $n$-sample $x'$. -/
noncomputable def bivNormPredCondMean (μ σ τ ρ : ℝ) (n : ℕ) (x' : Fin n → ℝ × ℝ) (x₁ : ℝ) : ℝ :=
  (1 - bivNormPredCorr σ τ ρ n) * bivNormPostMean μ σ τ ρ n x' + bivNormPredCorr σ τ ρ n * x₁

/-- Unfolding equation for `bivNormPredCondMean`. -/
@[grind =] theorem bivNormPredCondMean_def (μ σ τ ρ : ℝ) (n : ℕ) (x' : Fin n → ℝ × ℝ) (x₁ : ℝ) :
    bivNormPredCondMean μ σ τ ρ n x' x₁ =
      (1 - bivNormPredCorr σ τ ρ n) * bivNormPostMean μ σ τ ρ n x' +
        bivNormPredCorr σ τ ρ n * x₁ := rfl

/-- Posterior predictive conditional variance $\sigma_n^2 (1 - \rho_n^2)$ of $X_2$ given $X_1 = x_1$
and an $n$-sample $x'$. -/
noncomputable def bivNormPredCondVar (σ τ ρ : ℝ) (n : ℕ) : ℝ :=
  bivNormPredVar σ τ ρ n * (1 - bivNormPredCorr σ τ ρ n ^ 2)

/-- Unfolding equation for `bivNormPredCondVar`. -/
@[grind =] theorem bivNormPredCondVar_def (σ τ ρ : ℝ) (n : ℕ) :
    bivNormPredCondVar σ τ ρ n = bivNormPredVar σ τ ρ n * (1 - bivNormPredCorr σ τ ρ n ^ 2) := rfl

/-- `bivNormPredCondVar` is strictly positive for $\sigma > 0$, $\tau > 0$, and
$\rho \in (-1, 1)$. -/
theorem bivNormPredCondVar_pos {σ τ ρ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hρ₁ : -1 < ρ)
    (hρ₂ : ρ < 1) (n : ℕ) : 0 < bivNormPredCondVar σ τ ρ n := by
  have hb := bivNormPredCorr_bounds hσ hτ hρ₁ hρ₂ n
  exact mul_pos (bivNormPredVar_pos hσ hτ hρ₁ n) (one_sub_sq_pos hb.1 hb.2)

/-- Marginal sample Lebesgue density $C(x') > 0$ obtained by integrating the product likelihood
against the normal prior $Q = N(\mu, \tau^2)$. -/
noncomputable def bivNormSampleMargDensity (μ σ τ ρ : ℝ) (n : ℕ) (x' : Fin n → ℝ × ℝ) : ℝ :=
  (1 / (2 * Real.pi * σ ^ 2 * Real.sqrt (1 - ρ ^ 2))) ^ n *
    (Real.sqrt (2 * Real.pi * τ ^ 2))⁻¹ *
    Real.sqrt (2 * Real.pi * bivNormPostVar σ τ ρ n) *
    Real.exp (bivNormPostMean μ σ τ ρ n x' ^ 2 / (2 * bivNormPostVar σ τ ρ n) -
      μ ^ 2 / (2 * τ ^ 2) -
      ∑ i : Fin n, (((x' i).1 ^ 2 - 2 * ρ * (x' i).1 * (x' i).2 + (x' i).2 ^ 2) /
        (2 * σ ^ 2 * (1 - ρ ^ 2))))

/-- Unfolding equation for `bivNormSampleMargDensity`. -/
@[grind =] theorem bivNormSampleMargDensity_def (μ σ τ ρ : ℝ) (n : ℕ) (x' : Fin n → ℝ × ℝ) :
    bivNormSampleMargDensity μ σ τ ρ n x' =
      (1 / (2 * Real.pi * σ ^ 2 * Real.sqrt (1 - ρ ^ 2))) ^ n *
        (Real.sqrt (2 * Real.pi * τ ^ 2))⁻¹ *
        Real.sqrt (2 * Real.pi * bivNormPostVar σ τ ρ n) *
        Real.exp (bivNormPostMean μ σ τ ρ n x' ^ 2 / (2 * bivNormPostVar σ τ ρ n) -
          μ ^ 2 / (2 * τ ^ 2) -
          ∑ i : Fin n, (((x' i).1 ^ 2 - 2 * ρ * (x' i).1 * (x' i).2 + (x' i).2 ^ 2) /
            (2 * σ ^ 2 * (1 - ρ ^ 2)))) := rfl

/-- `bivNormSampleMargDensity` is strictly positive at every sample $x'$. -/
theorem bivNormSampleMargDensity_pos (μ : ℝ) {σ τ ρ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) (n : ℕ) (x' : Fin n → ℝ × ℝ) :
    0 < bivNormSampleMargDensity μ σ τ ρ n x' := by
  have hρ : 0 < 1 - ρ ^ 2 := one_sub_sq_pos hρ₁ hρ₂
  have hv : 0 < bivNormPostVar σ τ ρ n := bivNormPostVar_pos hσ hτ hρ₁ n
  rw [bivNormSampleMargDensity]
  positivity

/-- Gaussian product completion of squares in $\theta$: the $n$-sample likelihood times the normal
prior density factors into `bivNormSampleMargDensity μ σ τ ρ n x'` (independent of $\theta$) times
the Gaussian posterior density with mean `bivNormPostMean` and variance `bivNormPostVar`. -/
theorem prod_bivNormJointDensity_mul_prior_eq (μ : ℝ) {σ τ ρ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) (n : ℕ) (x' : Fin n → ℝ × ℝ) (θ : ℝ) :
    (∏ i : Fin n, bivNormJointDensity σ ρ θ (x' i)) *
        ProbabilityTheory.gaussianPDFReal μ (Real.toNNReal (τ ^ 2)) θ =
      bivNormSampleMargDensity μ σ τ ρ n x' *
        ProbabilityTheory.gaussianPDFReal (bivNormPostMean μ σ τ ρ n x')
          (Real.toNNReal (bivNormPostVar σ τ ρ n)) θ := by
  have hρ : 0 < 1 - ρ ^ 2 := one_sub_sq_pos hρ₁ hρ₂
  have h1p : 0 < 1 + ρ := by linarith
  have h1m : 0 < 1 - ρ := by linarith
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hτ2 : 0 < τ ^ 2 := sq_pos_of_pos hτ
  have hD : 0 < bivNormDenom σ τ ρ n := bivNormDenom_pos τ hσ hρ₁ n
  have hv : 0 < bivNormPostVar σ τ ρ n := bivNormPostVar_pos hσ hτ hρ₁ n
  have hprod : ∏ i : Fin n, bivNormJointDensity σ ρ θ (x' i) =
      (1 / (2 * Real.pi * σ ^ 2 * Real.sqrt (1 - ρ ^ 2))) ^ n *
        Real.exp (∑ i : Fin n, -((((x' i).1 - θ) ^ 2 - 2 * ρ * ((x' i).1 - θ) * ((x' i).2 - θ) +
          ((x' i).2 - θ) ^ 2) / (2 * σ ^ 2 * (1 - ρ ^ 2)))) := by
    simp_rw [bivNormJointDensity_def, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
      ← Real.exp_sum]
  have hterm : ∀ i : Fin n,
      -((((x' i).1 - θ) ^ 2 - 2 * ρ * ((x' i).1 - θ) * ((x' i).2 - θ) + ((x' i).2 - θ) ^ 2) /
          (2 * σ ^ 2 * (1 - ρ ^ 2))) =
        -(θ ^ 2 / (σ ^ 2 * (1 + ρ))) + (((x' i).1 + (x' i).2) * θ / (σ ^ 2 * (1 + ρ))) -
          (((x' i).1 ^ 2 - 2 * ρ * (x' i).1 * (x' i).2 + (x' i).2 ^ 2) /
            (2 * σ ^ 2 * (1 - ρ ^ 2))) := fun i ↦ by
    have hfac : 1 - ρ ^ 2 = (1 - ρ) * (1 + ρ) := by ring
    rw [hfac]
    have hne1 : σ ^ 2 ≠ 0 := hσ2.ne'
    have hne2 : 1 - ρ ≠ 0 := h1m.ne'
    have hne3 : 1 + ρ ≠ 0 := h1p.ne'
    field_simp
    ring
  have hsum : (∑ i : Fin n, -((((x' i).1 - θ) ^ 2 - 2 * ρ * ((x' i).1 - θ) * ((x' i).2 - θ) +
        ((x' i).2 - θ) ^ 2) / (2 * σ ^ 2 * (1 - ρ ^ 2)))) =
      -((n : ℝ) * (θ ^ 2 / (σ ^ 2 * (1 + ρ)))) +
        (bivNormSumStat n x' * θ / (σ ^ 2 * (1 + ρ))) -
        ∑ i : Fin n, (((x' i).1 ^ 2 - 2 * ρ * (x' i).1 * (x' i).2 + (x' i).2 ^ 2) /
          (2 * σ ^ 2 * (1 - ρ ^ 2))) := by
    simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul, ← Finset.sum_div, ← Finset.sum_mul, bivNormSumStat_def]
    ring
  rw [hprod, hsum, ProbabilityTheory.gaussianPDFReal, ProbabilityTheory.gaussianPDFReal,
    Real.coe_toNNReal (τ ^ 2) hτ2.le, Real.coe_toNNReal _ hv.le, bivNormSampleMargDensity]
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi * bivNormPostVar σ τ ρ n) :=
    Real.sqrt_pos.mpr (by positivity)
  have hquad : -((n : ℝ) * (θ ^ 2 / (σ ^ 2 * (1 + ρ)))) +
        (bivNormSumStat n x' * θ / (σ ^ 2 * (1 + ρ))) -
        (∑ i : Fin n, (((x' i).1 ^ 2 - 2 * ρ * (x' i).1 * (x' i).2 + (x' i).2 ^ 2) /
          (2 * σ ^ 2 * (1 - ρ ^ 2)))) +
        -(θ - μ) ^ 2 / (2 * τ ^ 2) =
      (bivNormPostMean μ σ τ ρ n x' ^ 2 / (2 * bivNormPostVar σ τ ρ n) -
        μ ^ 2 / (2 * τ ^ 2) -
        ∑ i : Fin n, (((x' i).1 ^ 2 - 2 * ρ * (x' i).1 * (x' i).2 + (x' i).2 ^ 2) /
          (2 * σ ^ 2 * (1 - ρ ^ 2)))) +
        -(θ - bivNormPostMean μ σ τ ρ n x') ^ 2 / (2 * bivNormPostVar σ τ ρ n) := by
    rw [bivNormPostMean, bivNormPostVar, bivNormDenom]
    have hne_s : σ ^ 2 ≠ 0 := hσ2.ne'
    have hne_t : τ ^ 2 ≠ 0 := hτ2.ne'
    have hne_p : 1 + ρ ≠ 0 := h1p.ne'
    have hne_d : 2 * (n : ℝ) * τ ^ 2 + σ ^ 2 * (1 + ρ) ≠ 0 := hD.ne'
    field_simp
    ring
  calc
    (1 / (2 * Real.pi * σ ^ 2 * Real.sqrt (1 - ρ ^ 2))) ^ n *
        Real.exp (-((n : ℝ) * (θ ^ 2 / (σ ^ 2 * (1 + ρ)))) +
          (bivNormSumStat n x' * θ / (σ ^ 2 * (1 + ρ))) -
          ∑ i : Fin n, (((x' i).1 ^ 2 - 2 * ρ * (x' i).1 * (x' i).2 + (x' i).2 ^ 2) /
            (2 * σ ^ 2 * (1 - ρ ^ 2)))) *
        ((Real.sqrt (2 * Real.pi * τ ^ 2))⁻¹ * Real.exp (-(θ - μ) ^ 2 / (2 * τ ^ 2)))
      = (1 / (2 * Real.pi * σ ^ 2 * Real.sqrt (1 - ρ ^ 2))) ^ n *
          (Real.sqrt (2 * Real.pi * τ ^ 2))⁻¹ *
          (Real.exp (-((n : ℝ) * (θ ^ 2 / (σ ^ 2 * (1 + ρ)))) +
            (bivNormSumStat n x' * θ / (σ ^ 2 * (1 + ρ))) -
            ∑ i : Fin n, (((x' i).1 ^ 2 - 2 * ρ * (x' i).1 * (x' i).2 + (x' i).2 ^ 2) /
              (2 * σ ^ 2 * (1 - ρ ^ 2)))) *
            Real.exp (-(θ - μ) ^ 2 / (2 * τ ^ 2))) := by ring
    _ = (1 / (2 * Real.pi * σ ^ 2 * Real.sqrt (1 - ρ ^ 2))) ^ n *
          (Real.sqrt (2 * Real.pi * τ ^ 2))⁻¹ *
          (Real.exp (bivNormPostMean μ σ τ ρ n x' ^ 2 / (2 * bivNormPostVar σ τ ρ n) -
            μ ^ 2 / (2 * τ ^ 2) -
            ∑ i : Fin n, (((x' i).1 ^ 2 - 2 * ρ * (x' i).1 * (x' i).2 + (x' i).2 ^ 2) /
              (2 * σ ^ 2 * (1 - ρ ^ 2)))) *
            Real.exp (-(θ - bivNormPostMean μ σ τ ρ n x') ^ 2 /
              (2 * bivNormPostVar σ τ ρ n))) := by
          rw [← Real.exp_add, hquad, Real.exp_add]
    _ = (1 / (2 * Real.pi * σ ^ 2 * Real.sqrt (1 - ρ ^ 2))) ^ n *
          (Real.sqrt (2 * Real.pi * τ ^ 2))⁻¹ *
          Real.sqrt (2 * Real.pi * bivNormPostVar σ τ ρ n) *
          Real.exp (bivNormPostMean μ σ τ ρ n x' ^ 2 / (2 * bivNormPostVar σ τ ρ n) -
            μ ^ 2 / (2 * τ ^ 2) -
            ∑ i : Fin n, (((x' i).1 ^ 2 - 2 * ρ * (x' i).1 * (x' i).2 + (x' i).2 ^ 2) /
              (2 * σ ^ 2 * (1 - ρ ^ 2)))) *
          ((Real.sqrt (2 * Real.pi * bivNormPostVar σ τ ρ n))⁻¹ *
            Real.exp (-(θ - bivNormPostMean μ σ τ ρ n x') ^ 2 /
              (2 * bivNormPostVar σ τ ρ n))) := by
          have hinv := mul_inv_cancel₀ hsqrt_pos.ne'
          linear_combination
            (1 / (2 * Real.pi * σ ^ 2 * Real.sqrt (1 - ρ ^ 2))) ^ n *
              (Real.sqrt (2 * Real.pi * τ ^ 2))⁻¹ *
              Real.exp (bivNormPostMean μ σ τ ρ n x' ^ 2 / (2 * bivNormPostVar σ τ ρ n) -
                μ ^ 2 / (2 * τ ^ 2) -
                ∑ i : Fin n, (((x' i).1 ^ 2 - 2 * ρ * (x' i).1 * (x' i).2 + (x' i).2 ^ 2) /
                  (2 * σ ^ 2 * (1 - ρ ^ 2)))) *
              Real.exp (-(θ - bivNormPostMean μ σ τ ρ n x') ^ 2 /
                (2 * bivNormPostVar σ τ ρ n)) * (-hinv)

/-- Integrating the $n$-sample product likelihood against `bivNormPrior μ τ` yields
`bivNormSampleMargDensity μ σ τ ρ n x'`. -/
theorem integral_prod_bivNormJointDensity_prior (μ : ℝ) {σ τ ρ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) (n : ℕ) (x' : Fin n → ℝ × ℝ) :
    ∫ θ, (∏ i : Fin n, bivNormJointDensity σ ρ θ (x' i)) ∂(bivNormPrior μ τ) =
      bivNormSampleMargDensity μ σ τ ρ n x' := by
  rw [bivNormPrior,
    ProbabilityTheory.integral_gaussianReal_eq_integral_smul
      (toNNReal_ne_zero_of_pos (sq_pos_of_pos hτ))]
  have hcongr : ∀ θ,
      ProbabilityTheory.gaussianPDFReal μ (Real.toNNReal (τ ^ 2)) θ •
        (∏ i : Fin n, bivNormJointDensity σ ρ θ (x' i)) =
      bivNormSampleMargDensity μ σ τ ρ n x' *
        ProbabilityTheory.gaussianPDFReal (bivNormPostMean μ σ τ ρ n x')
          (Real.toNNReal (bivNormPostVar σ τ ρ n)) θ := fun θ ↦ by
    rw [smul_eq_mul, mul_comm, prod_bivNormJointDensity_mul_prior_eq μ hσ hτ hρ₁ hρ₂ n x' θ]
  simp_rw [hcongr]
  rw [integral_const_mul,
    ProbabilityTheory.integral_gaussianPDFReal_eq_one _
      (toNNReal_ne_zero_of_pos (bivNormPostVar_pos hσ hτ hρ₁ n)),
    mul_one]

private theorem iidSampleKernel_bivNorm_eq_withDensity {σ ρ : ℝ} (hσ : 0 < σ) (hρ₁ : -1 < ρ)
    (hρ₂ : ρ < 1) (n : ℕ) (θ : ℝ) :
    iidSampleKernel (Fin n) (bivNormKernel σ ρ hσ hρ₁ hρ₂) θ =
      (Measure.pi fun _ : Fin n ↦ volume.prod (volume : Measure ℝ)).withDensity
        (fun x' ↦ ENNReal.ofReal (∏ i : Fin n, bivNormJointDensity σ ρ θ (x' i))) := by
  rw [iidSampleKernel_eq_pi]
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have hind : (Set.univ.pi s).indicator
        (fun x' : Fin n → ℝ × ℝ ↦
          ENNReal.ofReal (∏ i : Fin n, bivNormJointDensity σ ρ θ (x' i))) =
      fun x' ↦
        ENNReal.ofReal (∏ i : Fin n, (s i).indicator (bivNormJointDensity σ ρ θ) (x' i)) := by
    ext x'
    by_cases hx' : x' ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx',
        Finset.prod_congr rfl fun i _ ↦ (Set.indicator_of_mem (hx' i (Set.mem_univ i)) _).symm]
    · rw [Set.indicator_of_notMem hx']
      simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hx'
      rcases hx' with ⟨i₀, hi₀⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _),
        ENNReal.ofReal_zero]
  rw [hind]
  have hint_prod : Integrable (fun x' : Fin n → ℝ × ℝ ↦
        ∏ i : Fin n, (s i).indicator (bivNormJointDensity σ ρ θ) (x' i))
      (Measure.pi fun _ : Fin n ↦ volume.prod (volume : Measure ℝ)) :=
    Integrable.fintype_prod fun i ↦ (integrable_bivNormJointDensity hσ hρ₁ hρ₂ θ).indicator (hs i)
  have hnn_prod : ∀ x' : Fin n → ℝ × ℝ,
      0 ≤ ∏ i : Fin n, (s i).indicator (bivNormJointDensity σ ρ θ) (x' i) := fun x' ↦
    Finset.prod_nonneg fun i _ ↦
      Set.indicator_nonneg (fun x _ ↦ bivNormJointDensity_nonneg σ ρ θ x) _
  rw [← ofReal_integral_eq_lintegral_ofReal hint_prod (ae_of_all _ hnn_prod),
    integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg fun i _ ↦
      integral_nonneg fun x ↦ Set.indicator_nonneg (fun y _ ↦ bivNormJointDensity_nonneg σ ρ θ y) x]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [bivNormKernel_apply, withDensity_apply _ (hs i), ← lintegral_indicator (hs i),
    ofReal_integral_eq_lintegral_ofReal
      ((integrable_bivNormJointDensity hσ hρ₁ hρ₂ θ).indicator (hs i))
      (ae_of_all _ fun x ↦ Set.indicator_nonneg (fun y _ ↦ bivNormJointDensity_nonneg σ ρ θ y) x)]
  exact lintegral_congr fun x ↦ by
    by_cases hx : x ∈ s i <;> simp [hx]

/-- Conjugate posterior distribution: for `(samplePriorPredictive (Fin n) ...)`-almost every sample
$x'$, the posterior `samplePosterior` at $x'$ equals the normal distribution with mean
`bivNormPostMean μ σ τ ρ n x'` and variance `bivNormPostVar σ τ ρ n`. -/
theorem samplePosterior_bivNorm_ae_eq (μ : ℝ) {σ τ ρ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) (n : ℕ) :
    ∀ᵐ x' ∂samplePriorPredictive (Fin n) (bivNormPrior μ τ) (bivNormKernel σ ρ hσ hρ₁ hρ₂),
      samplePosterior (Fin n) (bivNormPrior μ τ) (bivNormKernel σ ρ hσ hρ₁ hρ₂) x' =
        ProbabilityTheory.gaussianReal (bivNormPostMean μ σ τ ρ n x')
          (Real.toNNReal (bivNormPostVar σ τ ρ n)) := by
  let p : ℝ → (Fin n → ℝ × ℝ) → ℝ := fun θ x' ↦ ∏ i : Fin n, bivNormJointDensity σ ρ θ (x' i)
  have hp_meas : Measurable (Function.uncurry p) := by
    refine Continuous.measurable ?_
    unfold Function.uncurry
    dsimp only [p]
    unfold bivNormJointDensity
    fun_prop
  have hp_nonneg : ∀ θ x', 0 ≤ p θ x' := fun θ x' ↦
    Finset.prod_nonneg fun i _ ↦ bivNormJointDensity_nonneg σ ρ θ (x' i)
  filter_upwards [posterior_ae_eq_withDensity (bivNormPrior μ τ)
      (iidSampleKernel (Fin n) (bivNormKernel σ ρ hσ hρ₁ hρ₂))
      (Measure.pi fun _ : Fin n ↦ volume.prod (volume : Measure ℝ))
      hp_meas hp_nonneg (iidSampleKernel_bivNorm_eq_withDensity hσ hρ₁ hρ₂ n)] with x' hx'
  have hr_meas : Measurable fun θ ↦
      ENNReal.ofReal (p θ x' / bivNormSampleMargDensity μ σ τ ρ n x') :=
    ((hp_meas.comp (measurable_id.prodMk measurable_const)).div measurable_const).ennreal_ofReal
  have hint_eq : ∫ θ', p θ' x' ∂bivNormPrior μ τ = bivNormSampleMargDensity μ σ τ ρ n x' :=
    integral_prod_bivNormJointDensity_prior μ hσ hτ hρ₁ hρ₂ n x'
  simp_rw [hint_eq] at hx'
  rw [samplePosterior_def, hx', bivNormPrior,
    ProbabilityTheory.gaussianReal_of_var_ne_zero μ (toNNReal_ne_zero_of_pos (sq_pos_of_pos hτ)),
    ProbabilityTheory.gaussianReal_of_var_ne_zero _
      (toNNReal_ne_zero_of_pos (bivNormPostVar_pos hσ hτ hρ₁ n)),
    ← withDensity_mul _ (ProbabilityTheory.measurable_gaussianPDF _ _) hr_meas]
  congr 1
  ext θ
  dsimp only [Pi.mul_apply, p]
  rw [ProbabilityTheory.gaussianPDF_def, ProbabilityTheory.gaussianPDF_def,
    ← ENNReal.ofReal_mul (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)]
  congr 1
  have hC_pos := bivNormSampleMargDensity_pos μ hσ hτ hρ₁ hρ₂ n x'
  have hprod_eq := prod_bivNormJointDensity_mul_prior_eq μ hσ hτ hρ₁ hρ₂ n x' θ
  calc
    ProbabilityTheory.gaussianPDFReal μ (Real.toNNReal (τ ^ 2)) θ *
        ((∏ i : Fin n, bivNormJointDensity σ ρ θ (x' i)) /
          bivNormSampleMargDensity μ σ τ ρ n x')
      = ((∏ i : Fin n, bivNormJointDensity σ ρ θ (x' i)) *
          ProbabilityTheory.gaussianPDFReal μ (Real.toNNReal (τ ^ 2)) θ) /
          bivNormSampleMargDensity μ σ τ ρ n x' := by ring
    _ = ProbabilityTheory.gaussianPDFReal (bivNormPostMean μ σ τ ρ n x')
          (Real.toNNReal (bivNormPostVar σ τ ρ n)) θ := by
        rw [hprod_eq, mul_div_cancel_left₀ _ hC_pos.ne']

/-! ### Posterior predictive joint and conditional distributions -/

/-- Pointwise completion-of-squares factorization of `bivNormJointDensity` multiplied by a 1D
Gaussian density in $\theta$. -/
theorem bivNormJointDensity_mul_gaussianPDFReal_eq {σ ρ : ℝ} (hσ : 0 < σ) (hρ₁ : -1 < ρ)
    (hρ₂ : ρ < 1) (m : ℝ) {v : ℝ} (hv : 0 < v) (θ x₁ x₂ : ℝ) :
    bivNormJointDensity σ ρ θ (x₁, x₂) *
        ProbabilityTheory.gaussianPDFReal m (Real.toNNReal v) θ =
      bivNormJointDensity (Real.sqrt (σ ^ 2 + v)) ((ρ * σ ^ 2 + v) / (σ ^ 2 + v)) m (x₁, x₂) *
        ProbabilityTheory.gaussianPDFReal
          (((x₁ + x₂) * v + m * σ ^ 2 * (1 + ρ)) / (2 * v + σ ^ 2 * (1 + ρ)))
          (Real.toNNReal (σ ^ 2 * v * (1 + ρ) / (2 * v + σ ^ 2 * (1 + ρ)))) θ := by
  have hρ : 0 < 1 - ρ ^ 2 := one_sub_sq_pos hρ₁ hρ₂
  have h1p : 0 < 1 + ρ := by linarith
  have h1m : 0 < 1 - ρ := by linarith
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hsv : 0 < σ ^ 2 + v := add_pos hσ2 hv
  let D : ℝ := 2 * v + σ ^ 2 * (1 + ρ)
  have hD : 0 < D := by positivity
  let v₁ : ℝ := σ ^ 2 * v * (1 + ρ) / D
  have hv₁ : 0 < v₁ := div_pos (by positivity) hD
  let r₁ : ℝ := (ρ * σ ^ 2 + v) / (σ ^ 2 + v)
  have hr₁_sub : 1 - r₁ ^ 2 = (1 - ρ) * σ ^ 2 * D / (σ ^ 2 + v) ^ 2 := by
    dsimp only [r₁, D]
    have hne : σ ^ 2 + v ≠ 0 := hsv.ne'
    field_simp
    ring
  have hr₁_pos : 0 < 1 - r₁ ^ 2 := by
    rw [hr₁_sub]; exact div_pos (by positivity) (sq_pos_of_pos hsv)
  rw [bivNormJointDensity_mk, bivNormJointDensity_mk, ProbabilityTheory.gaussianPDFReal,
    ProbabilityTheory.gaussianPDFReal, Real.coe_toNNReal v hv.le, Real.coe_toNNReal v₁ hv₁.le,
    Real.sq_sqrt hsv.le]
  change (1 / (2 * Real.pi * σ ^ 2 * Real.sqrt (1 - ρ ^ 2))) *
      Real.exp (-(((x₁ - θ) ^ 2 - 2 * ρ * (x₁ - θ) * (x₂ - θ) + (x₂ - θ) ^ 2) /
        (2 * σ ^ 2 * (1 - ρ ^ 2)))) *
      ((Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(θ - m) ^ 2 / (2 * v))) =
    (1 / (2 * Real.pi * (σ ^ 2 + v) * Real.sqrt (1 - r₁ ^ 2))) *
      Real.exp (-(((x₁ - m) ^ 2 - 2 * r₁ * (x₁ - m) * (x₂ - m) + (x₂ - m) ^ 2) /
        (2 * (σ ^ 2 + v) * (1 - r₁ ^ 2)))) *
      ((Real.sqrt (2 * Real.pi * v₁))⁻¹ *
        Real.exp (-(θ - ((x₁ + x₂) * v + m * σ ^ 2 * (1 + ρ)) / D) ^ 2 / (2 * v₁)))
  have hpre : (1 / (2 * Real.pi * σ ^ 2 * Real.sqrt (1 - ρ ^ 2))) *
        (Real.sqrt (2 * Real.pi * v))⁻¹ =
      (1 / (2 * Real.pi * (σ ^ 2 + v) * Real.sqrt (1 - r₁ ^ 2))) *
        (Real.sqrt (2 * Real.pi * v₁))⁻¹ := by
    simp only [one_div, ← mul_inv]
    congr 1
    have hL_pos : 0 < 2 * Real.pi * σ ^ 2 * Real.sqrt (1 - ρ ^ 2) * Real.sqrt (2 * Real.pi * v) :=
      by positivity
    have hR_pos : 0 < 2 * Real.pi * (σ ^ 2 + v) * Real.sqrt (1 - r₁ ^ 2) *
        Real.sqrt (2 * Real.pi * v₁) := by positivity
    rw [← Real.sqrt_sq hL_pos.le, ← Real.sqrt_sq hR_pos.le]
    congr 1
    simp_rw [mul_pow]
    rw [Real.sq_sqrt hρ.le, Real.sq_sqrt (by positivity),
      Real.sq_sqrt hr₁_pos.le, Real.sq_sqrt (by positivity), hr₁_sub]
    dsimp only [v₁]
    have hfac : 1 - ρ ^ 2 = (1 - ρ) * (1 + ρ) := by ring
    rw [hfac]
    have hne1 : σ ^ 2 + v ≠ 0 := hsv.ne'
    have hne2 : D ≠ 0 := hD.ne'
    field_simp
  have hexp : -(((x₁ - θ) ^ 2 - 2 * ρ * (x₁ - θ) * (x₂ - θ) + (x₂ - θ) ^ 2) /
        (2 * σ ^ 2 * (1 - ρ ^ 2))) + -(θ - m) ^ 2 / (2 * v) =
      -(((x₁ - m) ^ 2 - 2 * r₁ * (x₁ - m) * (x₂ - m) + (x₂ - m) ^ 2) /
        (2 * (σ ^ 2 + v) * (1 - r₁ ^ 2))) +
        -(θ - ((x₁ + x₂) * v + m * σ ^ 2 * (1 + ρ)) / D) ^ 2 / (2 * v₁) := by
    rw [hr₁_sub]
    dsimp only [r₁, v₁, D]
    have hfac : 1 - ρ ^ 2 = (1 - ρ) * (1 + ρ) := by ring
    rw [hfac]
    have hne_s : σ ^ 2 ≠ 0 := hσ2.ne'
    have hne_v : v ≠ 0 := hv.ne'
    have hne_1m : 1 - ρ ≠ 0 := h1m.ne'
    have hne_1p : 1 + ρ ≠ 0 := h1p.ne'
    have hne_sv : σ ^ 2 + v ≠ 0 := hsv.ne'
    have hne_d : 2 * v + σ ^ 2 * (1 + ρ) ≠ 0 := hD.ne'
    field_simp
    ring
  calc
    (1 / (2 * Real.pi * σ ^ 2 * Real.sqrt (1 - ρ ^ 2))) *
        Real.exp (-(((x₁ - θ) ^ 2 - 2 * ρ * (x₁ - θ) * (x₂ - θ) + (x₂ - θ) ^ 2) /
          (2 * σ ^ 2 * (1 - ρ ^ 2)))) *
        ((Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(θ - m) ^ 2 / (2 * v)))
      = ((1 / (2 * Real.pi * σ ^ 2 * Real.sqrt (1 - ρ ^ 2))) *
          (Real.sqrt (2 * Real.pi * v))⁻¹) *
          (Real.exp (-(((x₁ - θ) ^ 2 - 2 * ρ * (x₁ - θ) * (x₂ - θ) + (x₂ - θ) ^ 2) /
            (2 * σ ^ 2 * (1 - ρ ^ 2)))) * Real.exp (-(θ - m) ^ 2 / (2 * v))) := by ring
    _ = ((1 / (2 * Real.pi * (σ ^ 2 + v) * Real.sqrt (1 - r₁ ^ 2))) *
          (Real.sqrt (2 * Real.pi * v₁))⁻¹) *
          (Real.exp (-(((x₁ - m) ^ 2 - 2 * r₁ * (x₁ - m) * (x₂ - m) + (x₂ - m) ^ 2) /
            (2 * (σ ^ 2 + v) * (1 - r₁ ^ 2)))) *
            Real.exp (-(θ - ((x₁ + x₂) * v + m * σ ^ 2 * (1 + ρ)) / D) ^ 2 / (2 * v₁))) := by
        rw [hpre, ← Real.exp_add, hexp, Real.exp_add]
    _ = (1 / (2 * Real.pi * (σ ^ 2 + v) * Real.sqrt (1 - r₁ ^ 2))) *
          Real.exp (-(((x₁ - m) ^ 2 - 2 * r₁ * (x₁ - m) * (x₂ - m) + (x₂ - m) ^ 2) /
            (2 * (σ ^ 2 + v) * (1 - r₁ ^ 2)))) *
          ((Real.sqrt (2 * Real.pi * v₁))⁻¹ *
            Real.exp (-(θ - ((x₁ + x₂) * v + m * σ ^ 2 * (1 + ρ)) / D) ^ 2 / (2 * v₁))) := by
        ring

/-- Gaussian location convolution of `bivNormJointDensity`: integrating `bivNormJointDensity σ ρ θ`
over $\theta \sim N(m, v)$ ($v > 0$) yields the bivariate normal density with mean $(m, m)$,
marginal variance $\sigma^2 + v$, and correlation $(\rho \sigma^2 + v) / (\sigma^2 + v)$. -/
theorem integral_bivNormJointDensity_gaussianReal {σ ρ : ℝ} (hσ : 0 < σ) (hρ₁ : -1 < ρ)
    (hρ₂ : ρ < 1) (m : ℝ) {v : ℝ} (hv : 0 < v) (x₁ x₂ : ℝ) :
    ∫ θ, bivNormJointDensity σ ρ θ (x₁, x₂)
        ∂(ProbabilityTheory.gaussianReal m (Real.toNNReal v)) =
      bivNormJointDensity (Real.sqrt (σ ^ 2 + v)) ((ρ * σ ^ 2 + v) / (σ ^ 2 + v)) m (x₁, x₂) := by
  have hv₁_pos : 0 < σ ^ 2 * v * (1 + ρ) / (2 * v + σ ^ 2 * (1 + ρ)) := by
    have h1p : 0 < 1 + ρ := by linarith
    have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
    exact div_pos (by positivity) (by positivity)
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul (toNNReal_ne_zero_of_pos hv)]
  have hcongr : ∀ θ,
      ProbabilityTheory.gaussianPDFReal m (Real.toNNReal v) θ •
        bivNormJointDensity σ ρ θ (x₁, x₂) =
      bivNormJointDensity (Real.sqrt (σ ^ 2 + v)) ((ρ * σ ^ 2 + v) / (σ ^ 2 + v)) m (x₁, x₂) *
        ProbabilityTheory.gaussianPDFReal
          (((x₁ + x₂) * v + m * σ ^ 2 * (1 + ρ)) / (2 * v + σ ^ 2 * (1 + ρ)))
          (Real.toNNReal (σ ^ 2 * v * (1 + ρ) / (2 * v + σ ^ 2 * (1 + ρ)))) θ := fun θ ↦ by
    rw [smul_eq_mul, mul_comm, bivNormJointDensity_mul_gaussianPDFReal_eq hσ hρ₁ hρ₂ m hv θ x₁ x₂]
  simp_rw [hcongr]
  rw [integral_const_mul,
    ProbabilityTheory.integral_gaussianPDFReal_eq_one _ (toNNReal_ne_zero_of_pos hv₁_pos),
    mul_one]

/-- Posterior predictive joint density integral against the Gaussian posterior law. -/
theorem integral_bivNormJointDensity_post_eq (μ : ℝ) {σ τ ρ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) (n : ℕ) (x' : Fin n → ℝ × ℝ) (x₁ x₂ : ℝ) :
    ∫ θ, bivNormJointDensity σ ρ θ (x₁, x₂)
        ∂(ProbabilityTheory.gaussianReal (bivNormPostMean μ σ τ ρ n x')
          (Real.toNNReal (bivNormPostVar σ τ ρ n))) =
      bivNormJointDensity (Real.sqrt (bivNormPredVar σ τ ρ n)) (bivNormPredCorr σ τ ρ n)
        (bivNormPostMean μ σ τ ρ n x') (x₁, x₂) :=
  integral_bivNormJointDensity_gaussianReal hσ hρ₁ hρ₂ (bivNormPostMean μ σ τ ρ n x')
    (bivNormPostVar_pos hσ hτ hρ₁ n) x₁ x₂

/-- For `(samplePriorPredictive (Fin n) ...)`-almost every $x'$, `samplePosteriorPredictive` at $x'$
coincides with `bivNormKernel` evaluated at standard deviation $\sqrt{\sigma_n^2}$, correlation
$\rho_n$, and mean $m_n(x')$. -/
theorem samplePosteriorPredictive_bivNorm_ae_eq (μ : ℝ) {σ τ ρ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) (n : ℕ) :
    ∀ᵐ x' ∂samplePriorPredictive (Fin n) (bivNormPrior μ τ) (bivNormKernel σ ρ hσ hρ₁ hρ₂),
      samplePosteriorPredictive (Fin n) (bivNormPrior μ τ) (bivNormKernel σ ρ hσ hρ₁ hρ₂) x' =
        bivNormKernel (Real.sqrt (bivNormPredVar σ τ ρ n)) (bivNormPredCorr σ τ ρ n)
          (Real.sqrt_pos.mpr (bivNormPredVar_pos hσ hτ hρ₁ n))
          (bivNormPredCorr_bounds hσ hτ hρ₁ hρ₂ n).1
          (bivNormPredCorr_bounds hσ hτ hρ₁ hρ₂ n).2
          (bivNormPostMean μ σ τ ρ n x') := by
  filter_upwards [samplePosterior_bivNorm_ae_eq μ hσ hτ hρ₁ hρ₂ n] with x' hx'
  have hpred : samplePosteriorPredictive (Fin n) (bivNormPrior μ τ)
        (bivNormKernel σ ρ hσ hρ₁ hρ₂) x' =
      priorPredictive (samplePosterior (Fin n) (bivNormPrior μ τ)
        (bivNormKernel σ ρ hσ hρ₁ hρ₂) x') (bivNormKernel σ ρ hσ hρ₁ hρ₂) := rfl
  rw [hpred, priorPredictive_eq_withDensity
    (samplePosterior (Fin n) (bivNormPrior μ τ) (bivNormKernel σ ρ hσ hρ₁ hρ₂) x')
    (bivNormKernel σ ρ hσ hρ₁ hρ₂) (volume.prod volume)
    (measurable_uncurry_bivNormJointDensity σ ρ) (bivNormJointDensity_nonneg σ ρ)
    (bivNormKernel_apply σ ρ hσ hρ₁ hρ₂), bivNormKernel_apply]
  congr 1
  ext ⟨x₁, x₂⟩
  rw [hx', integral_bivNormJointDensity_post_eq μ hσ hτ hρ₁ hρ₂ n x' x₁ x₂]

private lemma bivNormCondVar_pred_eq {σ τ ρ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hρ₁ : -1 < ρ)
    (n : ℕ) :
    bivNormCondVar (Real.sqrt (bivNormPredVar σ τ ρ n)) (bivNormPredCorr σ τ ρ n) =
      Real.toNNReal (bivNormPredCondVar σ τ ρ n) := by
  rw [bivNormCondVar, Real.sq_sqrt (bivNormPredVar_pos hσ hτ hρ₁ n).le, bivNormPredCondVar]

/-- Repaired closed form of the Bayes conditional density estimator: for
`(samplePriorPredictive (Fin n) ...)`-almost every $x'$ and all $x_1, x_2 \in \mathbb{R}$, the
ratio of the posterior predictive joint density to its first marginal density equals the Gaussian
density with mean `bivNormPredCondMean μ σ τ ρ n x' x₁` and variance
`bivNormPredCondVar σ τ ρ n`. -/
theorem bivNormBayesCondDensity_ae_eq (μ : ℝ) {σ τ ρ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) (n : ℕ) :
    ∀ᵐ x' ∂samplePriorPredictive (Fin n) (bivNormPrior μ τ) (bivNormKernel σ ρ hσ hρ₁ hρ₂),
      ∀ x₁ x₂ : ℝ,
        (∫ θ, bivNormJointDensity σ ρ θ (x₁, x₂)
            ∂(samplePosterior (Fin n) (bivNormPrior μ τ) (bivNormKernel σ ρ hσ hρ₁ hρ₂) x')) /
          (∫ t, (∫ θ, bivNormJointDensity σ ρ θ (x₁, t)
            ∂(samplePosterior (Fin n) (bivNormPrior μ τ) (bivNormKernel σ ρ hσ hρ₁ hρ₂) x'))
            ∂volume) =
          ProbabilityTheory.gaussianPDFReal (bivNormPredCondMean μ σ τ ρ n x' x₁)
            (Real.toNNReal (bivNormPredCondVar σ τ ρ n)) x₂ := by
  filter_upwards [samplePosterior_bivNorm_ae_eq μ hσ hτ hρ₁ hρ₂ n] with x' hx' x₁ x₂
  simp_rw [hx', integral_bivNormJointDensity_post_eq μ hσ hτ hρ₁ hρ₂ n x' x₁]
  rw [bivNormCondDensity_eq_gaussianPDFReal (Real.sqrt_pos.mpr (bivNormPredVar_pos hσ hτ hρ₁ n))
    (bivNormPredCorr_bounds hσ hτ hρ₁ hρ₂ n).1 (bivNormPredCorr_bounds hσ hτ hρ₁ hρ₂ n).2
    (bivNormPostMean μ σ τ ρ n x') x₁ x₂, bivNormCondVar_pred_eq hσ hτ hρ₁ n,
    bivNormPredCondMean]

private lemma condDistrib_eq_of_eq {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ]
    {X : α → β} {Y : α → γ} {μ₁ μ₂ : Measure α} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (h : μ₁ = μ₂) :
    condDistrib Y X μ₁ = condDistrib Y X μ₂ := by
  subst h
  rfl

/-- Repaired closed form of the regular conditional distribution of $X_2$ given $X_1$ under
`samplePosteriorPredictive`, almost everywhere with respect to the first predictive marginal. -/
theorem condDistrib_samplePosteriorPredictive_bivNorm_ae (μ : ℝ) {σ τ ρ : ℝ}
    (hσ : 0 < σ) (hτ : 0 < τ) (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) (n : ℕ) :
    ∀ᵐ x' ∂samplePriorPredictive (Fin n) (bivNormPrior μ τ) (bivNormKernel σ ρ hσ hρ₁ hρ₂),
      condDistrib Prod.snd Prod.fst
          (samplePosteriorPredictive (Fin n) (bivNormPrior μ τ)
            (bivNormKernel σ ρ hσ hρ₁ hρ₂) x') =ᵐ[(samplePosteriorPredictive (Fin n)
            (bivNormPrior μ τ) (bivNormKernel σ ρ hσ hρ₁ hρ₂) x').map Prod.fst]
        fun x₁ ↦ ProbabilityTheory.gaussianReal (bivNormPredCondMean μ σ τ ρ n x' x₁)
          (Real.toNNReal (bivNormPredCondVar σ τ ρ n)) := by
  filter_upwards [samplePosteriorPredictive_bivNorm_ae_eq μ hσ hτ hρ₁ hρ₂ n] with x' hx'
  rw [condDistrib_eq_of_eq hx', hx']
  simpa only [bivNormCondVar_pred_eq hσ hτ hρ₁ n, bivNormPredCondMean_def] using
    condDistrib_bivNormKernel (Real.sqrt_pos.mpr (bivNormPredVar_pos hσ hτ hρ₁ n))
      (bivNormPredCorr_bounds hσ hτ hρ₁ hρ₂ n).1 (bivNormPredCorr_bounds hσ hτ hρ₁ hρ₂ n).2
      (bivNormPostMean μ σ τ ρ n x')

/-- Repaired closed form of the regular conditional distribution of $X_2$ given $X_1$ under
`samplePosteriorPredictive`, Lebesgue almost everywhere in $x_1$. -/
theorem condDistrib_samplePosteriorPredictive_bivNorm_ae_volume (μ : ℝ) {σ τ ρ : ℝ}
    (hσ : 0 < σ) (hτ : 0 < τ) (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) (n : ℕ) :
    ∀ᵐ x' ∂samplePriorPredictive (Fin n) (bivNormPrior μ τ) (bivNormKernel σ ρ hσ hρ₁ hρ₂),
      condDistrib Prod.snd Prod.fst
          (samplePosteriorPredictive (Fin n) (bivNormPrior μ τ)
            (bivNormKernel σ ρ hσ hρ₁ hρ₂) x') =ᵐ[volume]
        fun x₁ ↦ ProbabilityTheory.gaussianReal (bivNormPredCondMean μ σ τ ρ n x' x₁)
          (Real.toNNReal (bivNormPredCondVar σ τ ρ n)) := by
  filter_upwards [samplePosteriorPredictive_bivNorm_ae_eq μ hσ hτ hρ₁ hρ₂ n] with x' hx'
  rw [condDistrib_eq_of_eq hx']
  simpa only [bivNormCondVar_pred_eq hσ hτ hρ₁ n, bivNormPredCondMean_def] using
    condDistrib_bivNormKernel_ae_volume (Real.sqrt_pos.mpr (bivNormPredVar_pos hσ hτ hρ₁ n))
      (bivNormPredCorr_bounds hσ hτ hρ₁ hρ₂ n).1 (bivNormPredCorr_bounds hσ hτ hρ₁ hρ₂ n).2
      (bivNormPostMean μ σ τ ρ n x')

/-! ### Counterexample to the displayed predictive parameter formulas -/

/-- Auxiliary quantity $a_n(\rho, \sigma, \tau) := 2(n + 1)(1 + \rho) + \sigma^2 / \tau^2$
displayed in the source preprint. -/
noncomputable def bivNormPaperAn (σ τ ρ : ℝ) (n : ℕ) : ℝ :=
  2 * ((n : ℝ) + 1) * (1 + ρ) + σ ^ 2 / τ ^ 2

/-- Unfolding equation for `bivNormPaperAn`. -/
@[grind =] theorem bivNormPaperAn_def (σ τ ρ : ℝ) (n : ℕ) :
    bivNormPaperAn σ τ ρ n = 2 * ((n : ℝ) + 1) * (1 + ρ) + σ ^ 2 / τ ^ 2 := rfl

/-- Correlation quantity $\rho_1$ displayed in the source preprint. -/
noncomputable def bivNormPaperRho1 (σ τ ρ : ℝ) (n : ℕ) : ℝ :=
  -((bivNormPaperAn σ τ ρ n + (1 - ρ) / (1 + ρ)) /
    (bivNormPaperAn σ τ ρ n - (1 - ρ) / (1 + ρ))) * ρ

/-- Unfolding equation for `bivNormPaperRho1`. -/
@[grind =] theorem bivNormPaperRho1_def (σ τ ρ : ℝ) (n : ℕ) :
    bivNormPaperRho1 σ τ ρ n =
      -((bivNormPaperAn σ τ ρ n + (1 - ρ) / (1 + ρ)) /
        (bivNormPaperAn σ τ ρ n - (1 - ρ) / (1 + ρ))) * ρ := rfl

/-- Variance quantity $\sigma_1^2$ displayed in the source preprint. -/
noncomputable def bivNormPaperSigma1Sq (σ τ ρ : ℝ) (n : ℕ) : ℝ :=
  (bivNormPaperAn σ τ ρ n / (bivNormPaperAn σ τ ρ n - (1 - ρ) / (1 + ρ))) * σ ^ 2

/-- Unfolding equation for `bivNormPaperSigma1Sq`. -/
@[grind =] theorem bivNormPaperSigma1Sq_def (σ τ ρ : ℝ) (n : ℕ) :
    bivNormPaperSigma1Sq σ τ ρ n =
      (bivNormPaperAn σ τ ρ n / (bivNormPaperAn σ τ ρ n - (1 - ρ) / (1 + ρ))) * σ ^ 2 := rfl

/-- Mean quantity $m_1(x')$ displayed in the source preprint. -/
noncomputable def bivNormPaperM1 (μ σ τ ρ : ℝ) (n : ℕ) (x' : Fin n → ℝ × ℝ) : ℝ :=
  (bivNormSumStat n x' + (1 + ρ) * (σ ^ 2 / τ ^ 2) * μ) /
    (2 * (1 - bivNormPaperRho1 σ τ ρ n) * (1 + ρ) ^ 2 * σ ^ 2 * bivNormPaperAn σ τ ρ n)

/-- Unfolding equation for `bivNormPaperM1`. -/
@[grind =] theorem bivNormPaperM1_def (μ σ τ ρ : ℝ) (n : ℕ) (x' : Fin n → ℝ × ℝ) :
    bivNormPaperM1 μ σ τ ρ n x' =
      (bivNormSumStat n x' + (1 + ρ) * (σ ^ 2 / τ ^ 2) * μ) /
        (2 * (1 - bivNormPaperRho1 σ τ ρ n) * (1 + ρ) ^ 2 * σ ^ 2 *
          bivNormPaperAn σ τ ρ n) := rfl

/-- Conditional mean $(1 - \rho_1) m_1(x') + \rho_1 x_1$ displayed in the source preprint. -/
noncomputable def bivNormPaperCondMean (μ σ τ ρ : ℝ) (n : ℕ) (x' : Fin n → ℝ × ℝ) (x₁ : ℝ) : ℝ :=
  (1 - bivNormPaperRho1 σ τ ρ n) * bivNormPaperM1 μ σ τ ρ n x' + bivNormPaperRho1 σ τ ρ n * x₁

/-- Unfolding equation for `bivNormPaperCondMean`. -/
@[grind =] theorem bivNormPaperCondMean_def (μ σ τ ρ : ℝ) (n : ℕ) (x' : Fin n → ℝ × ℝ)
    (x₁ : ℝ) :
    bivNormPaperCondMean μ σ τ ρ n x' x₁ =
      (1 - bivNormPaperRho1 σ τ ρ n) * bivNormPaperM1 μ σ τ ρ n x' +
        bivNormPaperRho1 σ τ ρ n * x₁ := rfl

/-- At $\mu = 0$, $\sigma = 1$, $\tau = 1$, $\rho = 0$, $n = 1$, $x'_0 = ((0, 0))$, and $x_1 = 4$,
the true posterior predictive conditional mean equals $1$. -/
theorem bivNormPredCondMean_counterexample_eq_one :
    bivNormPredCondMean 0 1 1 0 1 (fun _ : Fin 1 ↦ ((0 : ℝ), (0 : ℝ))) 4 = 1 := by
  simp [bivNormPredCondMean, bivNormPredCorr, bivNormPredVar, bivNormPostMean, bivNormPostVar,
    bivNormDenom, bivNormSumStat]
  norm_num

/-- At $\mu = 0$, $\sigma = 1$, $\tau = 1$, $\rho = 0$, $n = 1$, $x'_0 = ((0, 0))$, and $x_1 = 4$,
the displayed conditional mean `bivNormPaperCondMean` equals $0$. -/
theorem bivNormPaperCondMean_counterexample_eq_zero :
    bivNormPaperCondMean 0 1 1 0 1 (fun _ : Fin 1 ↦ ((0 : ℝ), (0 : ℝ))) 4 = 0 := by
  simp [bivNormPaperCondMean, bivNormPaperM1, bivNormPaperRho1, bivNormPaperAn, bivNormSumStat]

/-- Pointwise discrepancy between `bivNormPaperCondMean` and `bivNormPredCondMean` on genuine
non-degenerate parameters ($\mu = 0$, $\sigma = 1$, $\tau = 1$, $\rho = 0$, $n = 1$). -/
theorem bivNormPaperCondMean_ne_predCondMean :
    bivNormPaperCondMean 0 1 1 0 1 (fun _ : Fin 1 ↦ ((0 : ℝ), (0 : ℝ))) 4 ≠
      bivNormPredCondMean 0 1 1 0 1 (fun _ : Fin 1 ↦ ((0 : ℝ), (0 : ℝ))) 4 := by
  rw [bivNormPaperCondMean_counterexample_eq_zero, bivNormPredCondMean_counterexample_eq_one]
  norm_num

private lemma eq_linear_of_predCondMean_eq_paperCondMean (x' : Fin 1 → ℝ × ℝ) (x₁ : ℝ)
    (h : bivNormPredCondMean 0 1 1 0 1 x' x₁ = bivNormPaperCondMean 0 1 1 0 1 x' x₁) :
    x₁ = -(3 / 5 : ℝ) * bivNormSumStat 1 x' := by
  have htrue : bivNormPredCondMean 0 1 1 0 1 x' x₁ = (bivNormSumStat 1 x' + x₁) / 4 := by
    simp [bivNormPredCondMean, bivNormPredCorr, bivNormPredVar, bivNormPostMean, bivNormPostVar,
      bivNormDenom]
    ring
  have hpaper : bivNormPaperCondMean 0 1 1 0 1 x' x₁ = bivNormSumStat 1 x' / 10 := by
    simp [bivNormPaperCondMean, bivNormPaperM1, bivNormPaperRho1, bivNormPaperAn]
    ring
  rw [htrue, hpaper] at h
  linarith

private lemma not_ae_volume_eq_const (c : ℝ) : ¬ (∀ᵐ x₁ : ℝ ∂volume, x₁ = c) := by
  intro hae
  have hne : ∀ᵐ x₁ : ℝ ∂volume, x₁ ≠ c := by
    rw [ae_iff]
    have hset : {x₁ : ℝ | ¬ x₁ ≠ c} = {c} := by ext x₁; simp
    rw [hset]
    exact measure_singleton c
  have hfalse : ∀ᵐ _ : ℝ ∂volume, False := by
    filter_upwards [hae, hne] with x₁ hx₁ hnx₁ using hnx₁ hx₁
  rw [ae_iff] at hfalse
  have huniv : {x₁ : ℝ | ¬ False} = Set.univ := by ext; simp
  rw [huniv, Real.volume_univ] at hfalse
  exact ENNReal.top_ne_zero hfalse

/-- Measure-theoretic refutation on `(samplePriorPredictive (Fin 1) ...)` and Lebesgue measure:
even modulo arbitrary null sets of samples $x'$ and test coordinates $x_1$, the displayed Gaussian
conditional law does not agree almost everywhere with `condDistrib` of `samplePosteriorPredictive`
at $\mu = 0$, $\sigma = 1$, $\tau = 1$, $\rho = 0$, and $n = 1$. -/
theorem not_ae_condDistrib_eq_bivNormPaperGaussian_volume :
    ¬ (∀ᵐ x' ∂samplePriorPredictive (Fin 1) (bivNormPrior 0 1)
          (bivNormKernel 1 0 zero_lt_one (by norm_num) (by norm_num)),
        ∀ᵐ x₁ ∂volume,
          condDistrib Prod.snd Prod.fst
              (samplePosteriorPredictive (Fin 1) (bivNormPrior 0 1)
                (bivNormKernel 1 0 zero_lt_one (by norm_num) (by norm_num)) x') x₁ =
            ProbabilityTheory.gaussianReal (bivNormPaperCondMean 0 1 1 0 1 x' x₁)
              (Real.toNNReal (bivNormPaperSigma1Sq 1 1 0 1 *
                (1 - bivNormPaperRho1 1 1 0 1 ^ 2)))) := by
  intro hpaper
  have htrue := condDistrib_samplePosteriorPredictive_bivNorm_ae_volume 0 zero_lt_one zero_lt_one
    (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1) 1
  have hboth := htrue.and hpaper
  rcases hboth.exists with ⟨x', hx'_true, hx'_paper⟩
  have hae_eq : ∀ᵐ x₁ ∂volume, x₁ = -(3 / 5 : ℝ) * bivNormSumStat 1 x' := by
    filter_upwards [hx'_true, hx'_paper] with x₁ ht hp
    have hg := ht.symm.trans hp
    exact eq_linear_of_predCondMean_eq_paperCondMean x' x₁
      (ProbabilityTheory.gaussianReal_ext_iff.mp hg).1
  exact not_ae_volume_eq_const _ hae_eq

/-- Full joint measure-theoretic refutation on `extendedJointMeasure`: at $\mu = 0$, $\sigma = 1$,
$\tau = 1$, $\rho = 0$, and $n = 1$, it is false that for `extendedJointMeasure`-almost every
$(x', x, \theta)$, `condDistrib` of `samplePosteriorPredictive` at `(projSample p, projTestFst p)`
equals the Gaussian distribution with displayed parameters `bivNormPaperCondMean`,
`bivNormPaperSigma1Sq`, and `bivNormPaperRho1`. -/
theorem not_ae_extendedJointMeasure_condDistrib_eq_bivNormPaperGaussian :
    ¬ (∀ᵐ p ∂extendedJointMeasure (Fin 1) (bivNormPrior 0 1)
          (bivNormKernel 1 0 zero_lt_one (by norm_num) (by norm_num)),
        condDistrib Prod.snd Prod.fst
            (samplePosteriorPredictive (Fin 1) (bivNormPrior 0 1)
              (bivNormKernel 1 0 zero_lt_one (by norm_num) (by norm_num)) (projSample p))
            (projTestFst p) =
          ProbabilityTheory.gaussianReal
            (bivNormPaperCondMean 0 1 1 0 1 (projSample p) (projTestFst p))
            (Real.toNNReal (bivNormPaperSigma1Sq 1 1 0 1 *
              (1 - bivNormPaperRho1 1 1 0 1 ^ 2)))) := by
  intro hpaper
  let Q₀ := bivNormPrior 0 1
  let R₀ := bivNormKernel 1 0 zero_lt_one (by norm_num) (by norm_num)
  let v_paper := Real.toNNReal (bivNormPaperSigma1Sq 1 1 0 1 * (1 - bivNormPaperRho1 1 1 0 1 ^ 2))
  have htrue_x' := condDistrib_samplePosteriorPredictive_bivNorm_ae_volume 0 zero_lt_one
    zero_lt_one (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1) 1
  have htrue_lift : ∀ᵐ p ∂extendedJointMeasure (Fin 1) Q₀ R₀,
      condDistrib Prod.snd Prod.fst (samplePosteriorPredictive (Fin 1) Q₀ R₀ (projSample p))
          =ᵐ[volume]
        fun x₁ ↦ ProbabilityTheory.gaussianReal
          (bivNormPredCondMean 0 1 1 0 1 (projSample p) x₁)
          (Real.toNNReal (bivNormPredCondVar 1 1 0 1)) := by
    refine ae_of_ae_map (p := fun x' ↦
        condDistrib Prod.snd Prod.fst (samplePosteriorPredictive (Fin 1) Q₀ R₀ x') =ᵐ[volume]
          fun x₁ ↦ ProbabilityTheory.gaussianReal (bivNormPredCondMean 0 1 1 0 1 x' x₁)
            (Real.toNNReal (bivNormPredCondVar 1 1 0 1)))
      measurable_projSample.aemeasurable ?_
    rwa [map_projSample_extendedJointMeasure]
  have hcomb := htrue_lift.and hpaper
  let invReord : (Fin 1 → ℝ × ℝ) × (ℝ × ℝ) × ℝ → ℝ × ((Fin 1 → ℝ × ℝ) × (ℝ × ℝ)) :=
    fun p ↦ (p.2.2, (p.1, p.2.1))
  have hinv_meas : Measurable invReord := by fun_prop
  have hmap_inv : (extendedJointMeasure (Fin 1) Q₀ R₀).map invReord =
      Q₀ ⊗ₘ (iidSampleKernel (Fin 1) R₀ ×ₖ R₀) := by
    rw [extendedJointMeasure_def, Measure.map_map hinv_meas (by fun_prop)]
    exact Measure.map_id'
  have hae_cp : ∀ᵐ z ∂(Q₀ ⊗ₘ (iidSampleKernel (Fin 1) R₀ ×ₖ R₀)),
      (condDistrib Prod.snd Prod.fst (samplePosteriorPredictive (Fin 1) Q₀ R₀ z.2.1)
          =ᵐ[volume]
        fun x₁ ↦ ProbabilityTheory.gaussianReal
          (bivNormPredCondMean 0 1 1 0 1 z.2.1 x₁)
          (Real.toNNReal (bivNormPredCondVar 1 1 0 1))) ∧
      condDistrib Prod.snd Prod.fst (samplePosteriorPredictive (Fin 1) Q₀ R₀ z.2.1) z.2.2.1 =
        ProbabilityTheory.gaussianReal (bivNormPaperCondMean 0 1 1 0 1 z.2.1 z.2.2.1) v_paper := by
    have hpull := ae_of_ae_map (μ := (extendedJointMeasure (Fin 1) Q₀ R₀).map invReord)
      (f := fun z : ℝ × ((Fin 1 → ℝ × ℝ) × (ℝ × ℝ)) ↦ (z.2.1, z.2.2, z.1))
      (by fun_prop)
      (by
        have hcomp_id : ((fun z : ℝ × ((Fin 1 → ℝ × ℝ) × (ℝ × ℝ)) ↦ (z.2.1, z.2.2, z.1)) ∘
            invReord) = id := rfl
        rw [Measure.map_map (by fun_prop) hinv_meas, hcomp_id, Measure.map_id]
        exact hcomb)
    rwa [hmap_inv] at hpull
  obtain ⟨θ₀, hθ₀⟩ := (Measure.ae_ae_of_ae_compProd hae_cp).exists
  rw [Kernel.prod_apply] at hθ₀
  obtain ⟨x'₀, hx'₀⟩ := (Measure.ae_ae_of_ae_prod hθ₀).exists
  have hR₀_eq : R₀ θ₀ = (bivNormMargKernel 1 θ₀) ⊗ₘ
      Kernel.sectR (bivNormCondKernelPair 1 0) θ₀ := by
    dsimp only [R₀]
    rw [bivNormKernel_eq_compProd zero_lt_one (by norm_num) (by norm_num),
      Kernel.compProd_apply_eq_compProd_sectR]
  rw [hR₀_eq] at hx'₀
  have hae_x₁_marg := Measure.ae_ae_of_ae_compProd hx'₀
  rw [bivNormMargKernel_apply] at hae_x₁_marg
  have hae_x₁_vol : ∀ᵐ x₁ ∂volume,
      ∀ᵐ _ ∂(Kernel.sectR (bivNormCondKernelPair 1 0) θ₀ x₁),
        (condDistrib Prod.snd Prod.fst (samplePosteriorPredictive (Fin 1) Q₀ R₀ x'₀)
            =ᵐ[volume]
          fun t ↦ ProbabilityTheory.gaussianReal (bivNormPredCondMean 0 1 1 0 1 x'₀ t)
            (Real.toNNReal (bivNormPredCondVar 1 1 0 1))) ∧
        condDistrib Prod.snd Prod.fst (samplePosteriorPredictive (Fin 1) Q₀ R₀ x'₀) x₁ =
          ProbabilityTheory.gaussianReal (bivNormPaperCondMean 0 1 1 0 1 x'₀ x₁) v_paper :=
    (ProbabilityTheory.gaussianReal_absolutelyContinuous' θ₀
      (bivNormMargVar_ne_zero zero_lt_one)).ae_le hae_x₁_marg
  obtain ⟨_, hx₁_wit⟩ := Filter.Eventually.exists hae_x₁_vol
  obtain ⟨_, hgood_x'₀, _⟩ := hx₁_wit.exists
  have hae_paper_x'₀ : ∀ᵐ x₁ ∂volume,
      condDistrib Prod.snd Prod.fst (samplePosteriorPredictive (Fin 1) Q₀ R₀ x'₀) x₁ =
        ProbabilityTheory.gaussianReal (bivNormPaperCondMean 0 1 1 0 1 x'₀ x₁) v_paper := by
    filter_upwards [hae_x₁_vol] with x₁ hx₁
    obtain ⟨_, _, hp⟩ := hx₁.exists
    exact hp
  have hae_eq : ∀ᵐ x₁ ∂volume, x₁ = -(3 / 5 : ℝ) * bivNormSumStat 1 x'₀ := by
    filter_upwards [hgood_x'₀, hae_paper_x'₀] with x₁ ht hp
    exact eq_linear_of_predCondMean_eq_paperCondMean x'₀ x₁
      (ProbabilityTheory.gaussianReal_ext_iff.mp (ht.symm.trans hp)).1
  exact not_ae_volume_eq_const _ hae_eq

end Papers.arxiv_2206_12379

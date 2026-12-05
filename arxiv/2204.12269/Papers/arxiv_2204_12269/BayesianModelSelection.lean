module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Ecker, K. Schlacher, M. Schöberl,
   "Observer Design for an Inertia Wheel Pendulum with Static Friction", arXiv:2204.12269 (v1),
   https://arxiv.org/abs/2204.12269, DOI: https://doi.org/10.1016/j.ifacol.2022.09.114. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Probabilistic Model Selection via the Bayes Factor

This module formalizes the probabilistic model-switching framework for nonlinear state observers
with incomplete state measurements from Lukas Ecker, Kurt Schlacher, and Markus Schöberl,
*"Observer Design for an Inertia Wheel Pendulum with Static Friction"* (`arXiv:2204.12269v1`).

When a mechanical system switches between non-sticking ($M_1$) and sticking ($M_2$) dynamics
under a state-dependent static friction condition, an observer with access only to noisy outputs
$y_k = h(x_k) + v_k$ evaluates competing one-step propagated state estimates
$\hat{x}_{M_d,k} = f_{M_d,k}(\hat{x}_{k-1})$ by comparing the posterior model probabilities
given the current measurement $y_k$.

## Main declarations

- **Additive-noise conditional output density and pushforward measure**:
  `Papers.arxiv_2204_12269.condOutputDensity`,
  `Papers.arxiv_2204_12269.comp_sub_output_eq_condOutputDensity`,
  `Papers.arxiv_2204_12269.map_add_const_withDensity_eq_condOutputDensity`,
  `Papers.arxiv_2204_12269.integral_condOutputDensity_eq`,
  `Papers.arxiv_2204_12269.isProbabilityMeasure_withDensity_condOutputDensity`,
  `Papers.arxiv_2204_12269.integral_condOutputDensity_eq_one_of_isProbabilityMeasure`.
- **Multi-model and two-model marginal mixture densities and Bayes' rule**:
  `Papers.arxiv_2204_12269.marginalOutputDensityGeneral`,
  `Papers.arxiv_2204_12269.modelPosteriorProbGeneral`,
  `Papers.arxiv_2204_12269.sum_modelPosteriorProbGeneral_eq_one`,
  `Papers.arxiv_2204_12269.setIntegral_modelPosteriorProbGeneral_mul_marginal`,
  `Papers.arxiv_2204_12269.exists_multiModel_gaussian_witness`,
  `Papers.arxiv_2204_12269.marginalOutputDensity`,
  `Papers.arxiv_2204_12269.modelPosteriorProb₁`,
  `Papers.arxiv_2204_12269.modelPosteriorProb₂`,
  `Papers.arxiv_2204_12269.modelPosteriorProb₁_add_modelPosteriorProb₂_eq_one`,
  `Papers.arxiv_2204_12269.isProbabilityMeasure_withDensity_marginalOutputDensity`,
  `Papers.arxiv_2204_12269.setIntegral_modelPosteriorProb₁_mul_marginal`,
  `Papers.arxiv_2204_12269.setIntegral_modelPosteriorProb₂_mul_marginal`.
- **Posterior odds, Bayes factor, equal-prior simplification, and switching rule**:
  `Papers.arxiv_2204_12269.posteriorModelRatio`,
  `Papers.arxiv_2204_12269.bayesFactor`,
  `Papers.arxiv_2204_12269.observerBayesFactor`,
  `Papers.arxiv_2204_12269.selectModelByBayesFactor`,
  `Papers.arxiv_2204_12269.posteriorModelRatio_eq_bayesFactor_mul`,
  `Papers.arxiv_2204_12269.posteriorModelRatio_eq_bayesFactor`,
  `Papers.arxiv_2204_12269.one_lt_bayesFactor_iff`,
  `Papers.arxiv_2204_12269.bayesFactor_lt_one_iff`,
  `Papers.arxiv_2204_12269.bayesFactor_eq_one_iff`.
- **Zero-mean Gaussian measurement noise and laboratory demonstrator benchmark**:
  `Papers.arxiv_2204_12269.condOutputDensity_gaussian_pos`,
  `Papers.arxiv_2204_12269.isProbabilityMeasure_condOutputDensity_gaussian`,
  `Papers.arxiv_2204_12269.observerBayesFactor_gaussian_eq_exp`,
  `Papers.arxiv_2204_12269.one_lt_observerBayesFactor_gaussian_iff`,
  `Papers.arxiv_2204_12269.observerBayesFactor_gaussian_lt_one_iff`,
  `Papers.arxiv_2204_12269.observerBayesFactor_gaussian_eq_one_iff`,
  `Papers.arxiv_2204_12269.labNoiseVarNNReal`,
  `Papers.arxiv_2204_12269.pendulumAngleOutput`,
  `Papers.arxiv_2204_12269.exists_bidirectional_labNoise_switching_witness`.

## Source correspondence

Anchored to `ifacconf.tex` (`arXiv:2204.12269v1`):

- Section 3.1 (`sec:EKF`, zero-mean Gaussian measurement perturbation $v_k \sim (0, R_k)$):
  Gaussian specialization on `ProbabilityTheory.gaussianPDFReal 0 v`.
- Section 3.4 (Model selection, additive output equation $y_k = h(x_k) + v_k$, Bayes factor $K$,
  marginal mixture density, equal-prior reduction, and perturbation density composition):
  `Papers.arxiv_2204_12269.condOutputDensity`,
  `Papers.arxiv_2204_12269.marginalOutputDensityGeneral`,
  `Papers.arxiv_2204_12269.modelPosteriorProbGeneral`,
  `Papers.arxiv_2204_12269.marginalOutputDensity`,
  `Papers.arxiv_2204_12269.modelPosteriorProb₁`,
  `Papers.arxiv_2204_12269.modelPosteriorProb₂`,
  `Papers.arxiv_2204_12269.posteriorModelRatio`,
  `Papers.arxiv_2204_12269.bayesFactor`,
  `Papers.arxiv_2204_12269.observerBayesFactor`,
  `Papers.arxiv_2204_12269.selectModelByBayesFactor`, and associated theorems.
- Section 4.2 (Observer performance, laboratory measurement covariance $R = 0.001$ and
  maximum-posterior stiction/non-stiction model selection):
  `Papers.arxiv_2204_12269.labNoiseVarNNReal` and three-dimensional pendulum-output benchmark
  theorems.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2204_12269

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-! ### 1. Additive-Noise Conditional Output Density and Pushforward Law -/

section CondOutputDensity

/-- Conditional output density `p_Y(y | M_d) = p_V(y - h(xHat))` induced by an additive output
perturbation `y = h(xHat) + v` with perturbation density `pV`. -/
def condOutputDensity {X E : Type*} [Sub E] (pV : E → ℝ) (h : X → E) (xHat : X) (y : E) : ℝ :=
  pV (y - h xHat)

lemma condOutputDensity_def {X E : Type*} [Sub E] (pV : E → ℝ) (h : X → E) (xHat : X) :
    condOutputDensity pV h xHat = fun y ↦ pV (y - h xHat) := rfl

@[simp, grind =]
lemma condOutputDensity_apply {X E : Type*} [Sub E] (pV : E → ℝ) (h : X → E) (xHat : X) (y : E) :
    condOutputDensity pV h xHat y = pV (y - h xHat) := rfl

/-- Pointwise composition identity expressing the conditional output density at a propagated state
estimate `fMd xHatPrev` as `(pV ∘ fun y ↦ y - h (fMd xHatPrev)) yk`. -/
theorem comp_sub_output_eq_condOutputDensity {X E : Type*} [Sub E]
    (pV : E → ℝ) (h : X → E) (fMd : X → X) (xHatPrev : X) (yk : E) :
    (pV ∘ fun y ↦ y - h (fMd xHatPrev)) yk = condOutputDensity pV h (fMd xHatPrev) yk := rfl

/-- Function-level composition identity `(pV ∘ fun y ↦ y - h (fMd xHatPrev)) =
condOutputDensity pV h (fMd xHatPrev)`. -/
theorem comp_sub_output_eq_condOutputDensity_fun {X E : Type*} [Sub E]
    (pV : E → ℝ) (h : X → E) (fMd : X → X) (xHatPrev : X) :
    (pV ∘ fun y ↦ y - h (fMd xHatPrev)) = condOutputDensity pV h (fMd xHatPrev) := rfl

/-- Nonnegativity of `condOutputDensity pV h xHat` when `pV` is everywhere nonnegative. -/
theorem condOutputDensity_nonneg {X E : Type*} [Sub E] {pV : E → ℝ}
    (hpV : ∀ v, 0 ≤ pV v) (h : X → E) (xHat : X) (y : E) :
    0 ≤ condOutputDensity pV h xHat y := hpV (y - h xHat)

/-- Strict positivity of `condOutputDensity pV h xHat` when `pV` is everywhere positive. -/
theorem condOutputDensity_pos {X E : Type*} [Sub E] {pV : E → ℝ}
    (hpV : ∀ v, 0 < pV v) (h : X → E) (xHat : X) (y : E) :
    0 < condOutputDensity pV h xHat y := hpV (y - h xHat)

/-- Evaluating `condOutputDensity pV h xHat` at `h xHat + v` recovers `pV v`. -/
@[grind =]
lemma condOutputDensity_add_cancel_left {X E : Type*} [AddCommGroup E]
    (pV : E → ℝ) (h : X → E) (xHat : X) (v : E) :
    condOutputDensity pV h xHat (h xHat + v) = pV v := by
  rw [condOutputDensity_apply, add_sub_cancel_left]

/-- Measurability of `condOutputDensity pV h xHat` on `ℝ` for measurable `pV`. -/
@[fun_prop]
theorem measurable_condOutputDensity {X : Type*} {pV : ℝ → ℝ} (hpV : Measurable pV)
    (h : X → ℝ) (xHat : X) : Measurable (condOutputDensity pV h xHat) := by
  rw [condOutputDensity_def]
  exact hpV.comp (measurable_id.sub_const (h xHat))

/-- On `ℝ` with Lebesgue measure, `condOutputDensity pV h xHat` is Bochner integrable iff `pV` is
Bochner integrable. -/
theorem integrable_condOutputDensity_iff {X : Type*} (pV : ℝ → ℝ) (h : X → ℝ) (xHat : X) :
    Integrable (condOutputDensity pV h xHat) volume ↔ Integrable pV volume := by
  rw [condOutputDensity_def]
  exact ⟨fun hint ↦ by simpa only [add_sub_cancel_right] using hint.comp_add_right (h xHat),
    fun hpV ↦ hpV.comp_sub_right (h xHat)⟩

/-- Pushing forward the Lebesgue measure weighted by `ENNReal.ofReal ∘ pV` along the additive
output map `v ↦ h xHat + v` yields the Lebesgue measure weighted by
`ENNReal.ofReal ∘ condOutputDensity pV h xHat`. -/
theorem map_add_const_withDensity_eq_condOutputDensity {X : Type*}
    (pV : ℝ → ℝ) (h : X → ℝ) (xHat : X) :
    (volume.withDensity (fun v ↦ ENNReal.ofReal (pV v))).map (fun v ↦ h xHat + v) =
      volume.withDensity (fun y ↦ ENNReal.ofReal (condOutputDensity pV h xHat y)) := by
  refine Measure.ext fun s hs ↦ ?_
  have hshift : Measurable (fun v : ℝ ↦ h xHat + v) := measurable_const_add (h xHat)
  rw [Measure.map_apply hshift hs, withDensity_apply _ (hs.preimage hshift),
    withDensity_apply _ hs, ← lintegral_indicator (hs.preimage hshift), ← lintegral_indicator hs,
    ← lintegral_add_left_eq_self
      (s.indicator fun y ↦ ENNReal.ofReal (condOutputDensity pV h xHat y)) (h xHat)]
  refine lintegral_congr fun v ↦ ?_
  by_cases hv : h xHat + v ∈ s <;> simp [Set.mem_preimage, hv]

/-- Translation invariance of the Bochner integral of `condOutputDensity pV h xHat` over `ℝ`. -/
theorem integral_condOutputDensity_eq {X : Type*} (pV : ℝ → ℝ) (h : X → ℝ) (xHat : X) :
    ∫ y, condOutputDensity pV h xHat y = ∫ v, pV v := by
  rw [condOutputDensity_def]
  exact integral_sub_right_eq_self pV (h xHat)

/-- If `volume.withDensity (fun v ↦ ENNReal.ofReal (pV v))` is a probability measure on `ℝ`, then
so is `volume.withDensity (fun y ↦ ENNReal.ofReal (condOutputDensity pV h xHat y))`. -/
theorem isProbabilityMeasure_withDensity_condOutputDensity {X : Type*} {pV : ℝ → ℝ}
    (hprob : IsProbabilityMeasure (volume.withDensity (fun v ↦ ENNReal.ofReal (pV v))))
    (h : X → ℝ) (xHat : X) :
    IsProbabilityMeasure
      (volume.withDensity (fun y ↦ ENNReal.ofReal (condOutputDensity pV h xHat y))) where
  measure_univ := by
    rw [← map_add_const_withDensity_eq_condOutputDensity pV h xHat,
      Measure.map_apply (measurable_const_add (h xHat)) MeasurableSet.univ,
      Set.preimage_univ, hprob.measure_univ]

/-- For a measurable nonnegative perturbation density `pV : ℝ → ℝ` generating a probability
measure with respect to Lebesgue measure, `condOutputDensity pV h xHat` integrates to `1`. -/
theorem integral_condOutputDensity_eq_one_of_isProbabilityMeasure {X : Type*}
    {pV : ℝ → ℝ} (hpV_meas : Measurable pV) (hpV_nonneg : ∀ v, 0 ≤ pV v)
    (hprob : IsProbabilityMeasure (volume.withDensity (fun v ↦ ENNReal.ofReal (pV v))))
    (h : X → ℝ) (xHat : X) : ∫ y, condOutputDensity pV h xHat y = 1 := by
  rw [integral_condOutputDensity_eq,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hpV_nonneg)
      hpV_meas.aestronglyMeasurable]
  have huniv := hprob.measure_univ
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at huniv
  rw [huniv, ENNReal.toReal_one]

end CondOutputDensity

/-! ### 2. Multi-Model and Two-Model Marginal Mixture Densities and Bayes' Theorem -/

section MultiModelBayes

/-- Marginal output density `p_Y(y) = ∑ d, p_Y(y | M_d) * Pr(M_d)` across a finite family of
candidate models indexed by `ι`. -/
def marginalOutputDensityGeneral {ι Y : Type*} [Fintype ι]
    (pYGiven : ι → Y → ℝ) (prior : ι → ℝ) (y : Y) : ℝ :=
  ∑ d : ι, pYGiven d y * prior d

lemma marginalOutputDensityGeneral_def {ι Y : Type*} [Fintype ι]
    (pYGiven : ι → Y → ℝ) (prior : ι → ℝ) :
    marginalOutputDensityGeneral pYGiven prior = fun y ↦ ∑ d : ι, pYGiven d y * prior d := rfl

@[simp, grind =]
lemma marginalOutputDensityGeneral_apply {ι Y : Type*} [Fintype ι]
    (pYGiven : ι → Y → ℝ) (prior : ι → ℝ) (y : Y) :
    marginalOutputDensityGeneral pYGiven prior y = ∑ d : ι, pYGiven d y * prior d := rfl

/-- Posterior model probability `Pr(M_d | Y = y) = p_Y(y | M_d) * Pr(M_d) / p_Y(y)` for model
`d : ι` given measurement `y`. -/
noncomputable def modelPosteriorProbGeneral {ι Y : Type*} [Fintype ι]
    (pYGiven : ι → Y → ℝ) (prior : ι → ℝ) (d : ι) (y : Y) : ℝ :=
  pYGiven d y * prior d / marginalOutputDensityGeneral pYGiven prior y

lemma modelPosteriorProbGeneral_def {ι Y : Type*} [Fintype ι]
    (pYGiven : ι → Y → ℝ) (prior : ι → ℝ) (d : ι) :
    modelPosteriorProbGeneral pYGiven prior d =
      fun y ↦ pYGiven d y * prior d / marginalOutputDensityGeneral pYGiven prior y := rfl

@[simp, grind =]
lemma modelPosteriorProbGeneral_apply {ι Y : Type*} [Fintype ι]
    (pYGiven : ι → Y → ℝ) (prior : ι → ℝ) (d : ι) (y : Y) :
    modelPosteriorProbGeneral pYGiven prior d y =
      pYGiven d y * prior d / marginalOutputDensityGeneral pYGiven prior y := rfl

/-- Nonnegativity of `marginalOutputDensityGeneral` for nonnegative conditional densities and
model priors at `y`. -/
theorem marginalOutputDensityGeneral_nonneg {ι Y : Type*} [Fintype ι]
    {pYGiven : ι → Y → ℝ} {prior : ι → ℝ} {y : Y}
    (hpY : ∀ d, 0 ≤ pYGiven d y) (hpr : ∀ d, 0 ≤ prior d) :
    0 ≤ marginalOutputDensityGeneral pYGiven prior y :=
  Finset.sum_nonneg fun d _ ↦ mul_nonneg (hpY d) (hpr d)

/-- Strict positivity of `marginalOutputDensityGeneral` when all summands are nonnegative and at
least one model has strictly positive conditional density and prior weight. -/
theorem marginalOutputDensityGeneral_pos_of_exists {ι Y : Type*} [Fintype ι]
    {pYGiven : ι → Y → ℝ} {prior : ι → ℝ} {y : Y}
    (hpY : ∀ d, 0 ≤ pYGiven d y) (hpr : ∀ d, 0 ≤ prior d)
    (hex : ∃ d, 0 < pYGiven d y ∧ 0 < prior d) :
    0 < marginalOutputDensityGeneral pYGiven prior y := by
  rcases hex with ⟨d₀, hp₀, hq₀⟩
  exact Finset.sum_pos' (fun d _ ↦ mul_nonneg (hpY d) (hpr d))
    ⟨d₀, Finset.mem_univ d₀, mul_pos hp₀ hq₀⟩

/-- Nonnegativity of `modelPosteriorProbGeneral` when `0 ≤ pYGiven d y`, `0 ≤ prior d`, and
`0 < marginalOutputDensityGeneral pYGiven prior y`. -/
theorem modelPosteriorProbGeneral_nonneg {ι Y : Type*} [Fintype ι]
    {pYGiven : ι → Y → ℝ} {prior : ι → ℝ} {d : ι} {y : Y}
    (hpY : 0 ≤ pYGiven d y) (hpr : 0 ≤ prior d)
    (hmarg : 0 < marginalOutputDensityGeneral pYGiven prior y) :
    0 ≤ modelPosteriorProbGeneral pYGiven prior d y :=
  div_nonneg (mul_nonneg hpY hpr) hmarg.le

/-- Upper bound `modelPosteriorProbGeneral pYGiven prior d y ≤ 1` for nonnegative conditional
densities and priors with strictly positive marginal density. -/
theorem modelPosteriorProbGeneral_le_one {ι Y : Type*} [Fintype ι]
    {pYGiven : ι → Y → ℝ} {prior : ι → ℝ} {d : ι} {y : Y}
    (hpY : ∀ i, 0 ≤ pYGiven i y) (hpr : ∀ i, 0 ≤ prior i)
    (hmarg : 0 < marginalOutputDensityGeneral pYGiven prior y) :
    modelPosteriorProbGeneral pYGiven prior d y ≤ 1 := by
  rw [modelPosteriorProbGeneral_apply, div_le_one hmarg, marginalOutputDensityGeneral_apply]
  exact Finset.single_le_sum (fun i _ ↦ mul_nonneg (hpY i) (hpr i)) (Finset.mem_univ d)

/-- The posterior model probabilities across `ι` sum to `1` whenever the marginal output density
at `y` is strictly positive. -/
theorem sum_modelPosteriorProbGeneral_eq_one {ι Y : Type*} [Fintype ι]
    {pYGiven : ι → Y → ℝ} {prior : ι → ℝ} {y : Y}
    (hmarg : 0 < marginalOutputDensityGeneral pYGiven prior y) :
    ∑ d : ι, modelPosteriorProbGeneral pYGiven prior d y = 1 := by
  simp only [modelPosteriorProbGeneral_apply]
  rw [← Finset.sum_div, ← marginalOutputDensityGeneral_apply, div_self hmarg.ne']

/-- Pointwise Bayes product identity `Pr(M_d | Y = y) * p_Y(y) = p_Y(y | M_d) * Pr(M_d)` whenever
`0 < marginalOutputDensityGeneral pYGiven prior y`. -/
theorem modelPosteriorProbGeneral_mul_marginal {ι Y : Type*} [Fintype ι]
    {pYGiven : ι → Y → ℝ} {prior : ι → ℝ} {d : ι} {y : Y}
    (hmarg : 0 < marginalOutputDensityGeneral pYGiven prior y) :
    modelPosteriorProbGeneral pYGiven prior d y *
      marginalOutputDensityGeneral pYGiven prior y = pYGiven d y * prior d := by
  rw [modelPosteriorProbGeneral_apply, div_mul_cancel₀ _ hmarg.ne']

/-- If every conditional density `pYGiven d` is integrable on `ℝ` with integral `1` and the model
priors sum to `1`, then `marginalOutputDensityGeneral pYGiven prior` integrates to `1`. -/
theorem integral_marginalOutputDensityGeneral_eq_one {ι : Type*} [Fintype ι]
    {pYGiven : ι → ℝ → ℝ} {prior : ι → ℝ} (hint : ∀ d, Integrable (pYGiven d) volume)
    (hone : ∀ d, ∫ y, pYGiven d y = 1) (hpr_sum : ∑ d : ι, prior d = 1) :
    ∫ y, marginalOutputDensityGeneral pYGiven prior y = 1 := by
  simp only [marginalOutputDensityGeneral_apply]
  rw [integral_finsetSum _ fun d _ ↦ (hint d).mul_const (prior d)]
  have hterm : ∀ d : ι, (∫ y, pYGiven d y * prior d) = prior d := fun d ↦ by
    rw [integral_mul_const, hone d, one_mul]
  simpa only [hterm] using hpr_sum

/-- Under normalized nonnegative conditional densities and a normalized nonnegative prior on `ι`,
the Lebesgue measure weighted by `marginalOutputDensityGeneral pYGiven prior` is a probability
measure on `ℝ`. -/
theorem isProbabilityMeasure_withDensity_marginalOutputDensityGeneral {ι : Type*} [Fintype ι]
    {pYGiven : ι → ℝ → ℝ} {prior : ι → ℝ}
    (hint : ∀ d, Integrable (pYGiven d) volume) (hone : ∀ d, ∫ y, pYGiven d y = 1)
    (hpY_nonneg : ∀ d y, 0 ≤ pYGiven d y) (hpr_nonneg : ∀ d, 0 ≤ prior d)
    (hpr_sum : ∑ d : ι, prior d = 1) :
    IsProbabilityMeasure (volume.withDensity
      (fun y ↦ ENNReal.ofReal (marginalOutputDensityGeneral pYGiven prior y))) where
  measure_univ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hmarg_int : Integrable (marginalOutputDensityGeneral pYGiven prior) volume := by
      rw [marginalOutputDensityGeneral_def]
      exact integrable_finsetSum _ fun d _ ↦ (hint d).mul_const (prior d)
    have hmarg_nn : 0 ≤ᵐ[volume] marginalOutputDensityGeneral pYGiven prior :=
      Filter.Eventually.of_forall fun y ↦
        marginalOutputDensityGeneral_nonneg (fun d ↦ hpY_nonneg d y) hpr_nonneg
    rw [← ofReal_integral_eq_lintegral_ofReal hmarg_int hmarg_nn,
      integral_marginalOutputDensityGeneral_eq_one hint hone hpr_sum, ENNReal.ofReal_one]

/-- Measure-theoretic Bayes' rule over any measurable output event `B : Set ℝ` on which the
multi-model marginal output density is strictly positive. -/
theorem setIntegral_modelPosteriorProbGeneral_mul_marginal {ι : Type*} [Fintype ι]
    (pYGiven : ι → ℝ → ℝ) (prior : ι → ℝ) (d : ι) {B : Set ℝ} (hB : MeasurableSet B)
    (hpos : ∀ y ∈ B, 0 < marginalOutputDensityGeneral pYGiven prior y) :
    ∫ y in B, modelPosteriorProbGeneral pYGiven prior d y *
      marginalOutputDensityGeneral pYGiven prior y = prior d * ∫ y in B, pYGiven d y := by
  have hcongr : Set.EqOn (fun y ↦ modelPosteriorProbGeneral pYGiven prior d y *
      marginalOutputDensityGeneral pYGiven prior y) (fun y ↦ prior d * pYGiven d y) B :=
    fun y hy ↦ by
      dsimp only
      rw [modelPosteriorProbGeneral_mul_marginal (hpos y hy), mul_comm]
  rw [setIntegral_congr_fun hB hcongr, integral_const_mul]

/-- Non-degenerate multi-model witness on `ι = Fin 2` with distinct Gaussian conditional densities
(variances `1` and `2`, means `0` and `1`) and unequal positive priors `1 / 3` and `2 / 3`,
certifying `IsProbabilityMeasure` and the set-wise Bayes identity on every measurable `B : Set ℝ`.
-/
theorem exists_multiModel_gaussian_witness :
    ∃ (pYGiven : Fin 2 → ℝ → ℝ) (prior : Fin 2 → ℝ),
      pYGiven 0 ≠ pYGiven 1 ∧ prior 0 ≠ prior 1 ∧
      IsProbabilityMeasure (volume.withDensity
        (fun y ↦ ENNReal.ofReal (marginalOutputDensityGeneral pYGiven prior y))) ∧
      ∀ (d : Fin 2) (B : Set ℝ), MeasurableSet B →
        ∫ y in B, modelPosteriorProbGeneral pYGiven prior d y *
          marginalOutputDensityGeneral pYGiven prior y = prior d * ∫ y in B, pYGiven d y := by
  let v₁ : NNReal := 1
  let v₂ : NNReal := 2
  let pYGiven : Fin 2 → ℝ → ℝ := fun d y ↦ if d = 0 then gaussianPDFReal 0 v₁ y
    else gaussianPDFReal 1 v₂ y
  let prior : Fin 2 → ℝ := fun d ↦ if d = 0 then 1 / 3 else 2 / 3
  have hv₁ : v₁ ≠ 0 := by norm_num [v₁]
  have hv₂ : v₂ ≠ 0 := by norm_num [v₂]
  refine ⟨pYGiven, prior, ?_, ?_, ?_, fun d B hB ↦ ?_⟩
  · intro heq
    have h0 : gaussianPDFReal 0 v₁ 0 = gaussianPDFReal 1 v₂ 0 := by
      simpa [pYGiven, Fin.zero_ne_one.symm] using congrFun heq 0
    have hlt : gaussianPDFReal 1 v₂ 0 < gaussianPDFReal 0 v₁ 0 := by
      rw [gaussianPDFReal_def, gaussianPDFReal_def]
      dsimp only
      have hexp1 : Real.exp (-(0 - (0 : ℝ)) ^ 2 / (2 * (v₁ : ℝ))) = 1 := by simp
      have hexp2 : Real.exp (-(0 - (1 : ℝ)) ^ 2 / (2 * (v₂ : ℝ))) < 1 := by
        rw [Real.exp_lt_one_iff]
        have hv2r : (0 : ℝ) < (v₂ : ℝ) := by norm_num [v₂]
        exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
      have hsq : (√(2 * Real.pi * (v₂ : ℝ)))⁻¹ ≤ (√(2 * Real.pi * (v₁ : ℝ)))⁻¹ := by
        refine inv_anti₀ (Real.sqrt_pos.mpr (by norm_num [v₁]; positivity))
          (Real.sqrt_le_sqrt ?_)
        have hv1r : (v₁ : ℝ) = 1 := by norm_num [v₁]
        have hv2r : (v₂ : ℝ) = 2 := by norm_num [v₂]
        rw [hv1r, hv2r]
        linarith [Real.pi_pos]
      have hinv2_pos : 0 < (√(2 * Real.pi * (v₂ : ℝ)))⁻¹ :=
        inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num [v₂]; positivity))
      calc
        (√(2 * Real.pi * (v₂ : ℝ)))⁻¹ * Real.exp (-(0 - (1 : ℝ)) ^ 2 / (2 * (v₂ : ℝ)))
            < (√(2 * Real.pi * (v₂ : ℝ)))⁻¹ * 1 := mul_lt_mul_of_pos_left hexp2 hinv2_pos
        _ = (√(2 * Real.pi * (v₂ : ℝ)))⁻¹ := mul_one _
        _ ≤ (√(2 * Real.pi * (v₁ : ℝ)))⁻¹ := hsq
        _ = (√(2 * Real.pi * (v₁ : ℝ)))⁻¹ * 1 := (mul_one _).symm
        _ = (√(2 * Real.pi * (v₁ : ℝ)))⁻¹ * Real.exp (-(0 - (0 : ℝ)) ^ 2 / (2 * (v₁ : ℝ))) := by
          rw [hexp1]
    exact hlt.ne' h0
  · simp [prior]; norm_num
  · refine isProbabilityMeasure_withDensity_marginalOutputDensityGeneral ?_ ?_ ?_ ?_ ?_
    · intro d; fin_cases d
      · simpa [pYGiven] using integrable_gaussianPDFReal 0 v₁
      · simpa [pYGiven] using integrable_gaussianPDFReal 1 v₂
    · intro d; fin_cases d
      · simpa [pYGiven] using integral_gaussianPDFReal_eq_one 0 hv₁
      · simpa [pYGiven] using integral_gaussianPDFReal_eq_one 1 hv₂
    · intro d y; fin_cases d
      · exact (gaussianPDFReal_pos 0 v₁ y hv₁).le
      · exact (gaussianPDFReal_pos 1 v₂ y hv₂).le
    · intro d; fin_cases d <;> norm_num [prior]
    · simp [Fin.sum_univ_two, prior]; norm_num
  · refine setIntegral_modelPosteriorProbGeneral_mul_marginal pYGiven prior d hB fun y _ ↦ ?_
    refine marginalOutputDensityGeneral_pos_of_exists (fun i ↦ ?_) (fun i ↦ ?_) ⟨0, ?_, ?_⟩
    · fin_cases i
      · exact (gaussianPDFReal_pos 0 v₁ y hv₁).le
      · exact (gaussianPDFReal_pos 1 v₂ y hv₂).le
    · fin_cases i <;> norm_num [prior]
    · exact gaussianPDFReal_pos 0 v₁ y hv₁
    · norm_num [prior]

end MultiModelBayes

section TwoModelBayes

/-- Two-model marginal output density `p_Y(y_k) = p_Y(y_k | M₁) * Pr(M₁) + p_Y(y_k | M₂) * Pr(M₂)`
for competing non-sticking (`M₁`) and sticking (`M₂`) models. -/
def marginalOutputDensity (pY₁ pY₂ pr₁ pr₂ : ℝ) : ℝ := pY₁ * pr₁ + pY₂ * pr₂

lemma marginalOutputDensity_def (pY₁ pY₂ pr₁ : ℝ) :
    marginalOutputDensity pY₁ pY₂ pr₁ = fun pr₂ ↦ pY₁ * pr₁ + pY₂ * pr₂ := rfl

@[simp, grind =]
lemma marginalOutputDensity_apply (pY₁ pY₂ pr₁ pr₂ : ℝ) :
    marginalOutputDensity pY₁ pY₂ pr₁ pr₂ = pY₁ * pr₁ + pY₂ * pr₂ := rfl

/-- Posterior probability `Pr(M₁ | Y = y_k) = p_Y(y_k | M₁) * Pr(M₁) / p_Y(y_k)` of `M₁`. -/
noncomputable def modelPosteriorProb₁ (pY₁ pY₂ pr₁ pr₂ : ℝ) : ℝ :=
  pY₁ * pr₁ / marginalOutputDensity pY₁ pY₂ pr₁ pr₂

lemma modelPosteriorProb₁_def (pY₁ pY₂ pr₁ : ℝ) :
    modelPosteriorProb₁ pY₁ pY₂ pr₁ =
      fun pr₂ ↦ pY₁ * pr₁ / marginalOutputDensity pY₁ pY₂ pr₁ pr₂ := rfl

@[simp, grind =]
lemma modelPosteriorProb₁_apply (pY₁ pY₂ pr₁ pr₂ : ℝ) :
    modelPosteriorProb₁ pY₁ pY₂ pr₁ pr₂ = pY₁ * pr₁ / marginalOutputDensity pY₁ pY₂ pr₁ pr₂ := rfl

/-- Posterior probability `Pr(M₂ | Y = y_k) = p_Y(y_k | M₂) * Pr(M₂) / p_Y(y_k)` of `M₂`. -/
noncomputable def modelPosteriorProb₂ (pY₁ pY₂ pr₁ pr₂ : ℝ) : ℝ :=
  pY₂ * pr₂ / marginalOutputDensity pY₁ pY₂ pr₁ pr₂

lemma modelPosteriorProb₂_def (pY₁ pY₂ pr₁ : ℝ) :
    modelPosteriorProb₂ pY₁ pY₂ pr₁ =
      fun pr₂ ↦ pY₂ * pr₂ / marginalOutputDensity pY₁ pY₂ pr₁ pr₂ := rfl

@[simp, grind =]
lemma modelPosteriorProb₂_apply (pY₁ pY₂ pr₁ pr₂ : ℝ) :
    modelPosteriorProb₂ pY₁ pY₂ pr₁ pr₂ = pY₂ * pr₂ / marginalOutputDensity pY₁ pY₂ pr₁ pr₂ := rfl

/-- Specialization of `marginalOutputDensityGeneral` over `Fin 2` to `marginalOutputDensity`. -/
theorem marginalOutputDensityGeneral_fin2 {Y : Type*}
    (pYGiven : Fin 2 → Y → ℝ) (prior : Fin 2 → ℝ) (y : Y) :
    marginalOutputDensityGeneral pYGiven prior y =
      marginalOutputDensity (pYGiven 0 y) (pYGiven 1 y) (prior 0) (prior 1) := by
  rw [marginalOutputDensityGeneral_apply, Fin.sum_univ_two, marginalOutputDensity_apply]

/-- Specialization of `modelPosteriorProbGeneral` at `0 : Fin 2` to `modelPosteriorProb₁`. -/
theorem modelPosteriorProbGeneral_fin2_zero {Y : Type*}
    (pYGiven : Fin 2 → Y → ℝ) (prior : Fin 2 → ℝ) (y : Y) :
    modelPosteriorProbGeneral pYGiven prior 0 y =
      modelPosteriorProb₁ (pYGiven 0 y) (pYGiven 1 y) (prior 0) (prior 1) := by
  rw [modelPosteriorProbGeneral_apply, marginalOutputDensityGeneral_fin2, modelPosteriorProb₁_apply]

/-- Specialization of `modelPosteriorProbGeneral` at `1 : Fin 2` to `modelPosteriorProb₂`. -/
theorem modelPosteriorProbGeneral_fin2_one {Y : Type*}
    (pYGiven : Fin 2 → Y → ℝ) (prior : Fin 2 → ℝ) (y : Y) :
    modelPosteriorProbGeneral pYGiven prior 1 y =
      modelPosteriorProb₂ (pYGiven 0 y) (pYGiven 1 y) (prior 0) (prior 1) := by
  rw [modelPosteriorProbGeneral_apply, marginalOutputDensityGeneral_fin2, modelPosteriorProb₂_apply]

/-- Nonnegativity of `marginalOutputDensity` for nonnegative conditional densities and priors. -/
theorem marginalOutputDensity_nonneg {pY₁ pY₂ pr₁ pr₂ : ℝ}
    (hpY₁ : 0 ≤ pY₁) (hpY₂ : 0 ≤ pY₂) (hpr₁ : 0 ≤ pr₁) (hpr₂ : 0 ≤ pr₂) :
    0 ≤ marginalOutputDensity pY₁ pY₂ pr₁ pr₂ :=
  add_nonneg (mul_nonneg hpY₁ hpr₁) (mul_nonneg hpY₂ hpr₂)

/-- Strict positivity of `marginalOutputDensity` when `0 ≤ pY₁`, `0 < pY₂`, `0 ≤ pr₁`, `0 < pr₂`. -/
theorem marginalOutputDensity_pos_of_right {pY₁ pY₂ pr₁ pr₂ : ℝ}
    (hpY₁ : 0 ≤ pY₁) (hpY₂ : 0 < pY₂) (hpr₁ : 0 ≤ pr₁) (hpr₂ : 0 < pr₂) :
    0 < marginalOutputDensity pY₁ pY₂ pr₁ pr₂ :=
  add_pos_of_nonneg_of_pos (mul_nonneg hpY₁ hpr₁) (mul_pos hpY₂ hpr₂)

/-- Strict positivity of `marginalOutputDensity` when `0 < pY₁`, `0 ≤ pY₂`, `0 < pr₁`, `0 ≤ pr₂`. -/
theorem marginalOutputDensity_pos_of_left {pY₁ pY₂ pr₁ pr₂ : ℝ}
    (hpY₁ : 0 < pY₁) (hpY₂ : 0 ≤ pY₂) (hpr₁ : 0 < pr₁) (hpr₂ : 0 ≤ pr₂) :
    0 < marginalOutputDensity pY₁ pY₂ pr₁ pr₂ :=
  add_pos_of_pos_of_nonneg (mul_pos hpY₁ hpr₁) (mul_nonneg hpY₂ hpr₂)

/-- Nonnegativity of `modelPosteriorProb₁` when `0 ≤ pY₁`, `0 ≤ pr₁`, and `0 < marginal`. -/
theorem modelPosteriorProb₁_nonneg {pY₁ pY₂ pr₁ pr₂ : ℝ}
    (hpY₁ : 0 ≤ pY₁) (hpr₁ : 0 ≤ pr₁) (hmarg : 0 < marginalOutputDensity pY₁ pY₂ pr₁ pr₂) :
    0 ≤ modelPosteriorProb₁ pY₁ pY₂ pr₁ pr₂ :=
  div_nonneg (mul_nonneg hpY₁ hpr₁) hmarg.le

/-- Nonnegativity of `modelPosteriorProb₂` when `0 ≤ pY₂`, `0 ≤ pr₂`, and `0 < marginal`. -/
theorem modelPosteriorProb₂_nonneg {pY₁ pY₂ pr₁ pr₂ : ℝ}
    (hpY₂ : 0 ≤ pY₂) (hpr₂ : 0 ≤ pr₂) (hmarg : 0 < marginalOutputDensity pY₁ pY₂ pr₁ pr₂) :
    0 ≤ modelPosteriorProb₂ pY₁ pY₂ pr₁ pr₂ :=
  div_nonneg (mul_nonneg hpY₂ hpr₂) hmarg.le

/-- Partition of unity `modelPosteriorProb₁ + modelPosteriorProb₂ = 1` whenever
`0 < marginalOutputDensity pY₁ pY₂ pr₁ pr₂`. -/
theorem modelPosteriorProb₁_add_modelPosteriorProb₂_eq_one {pY₁ pY₂ pr₁ pr₂ : ℝ}
    (hmarg : 0 < marginalOutputDensity pY₁ pY₂ pr₁ pr₂) :
    modelPosteriorProb₁ pY₁ pY₂ pr₁ pr₂ + modelPosteriorProb₂ pY₁ pY₂ pr₁ pr₂ = 1 := by
  rw [modelPosteriorProb₁_apply, modelPosteriorProb₂_apply, ← add_div,
    ← marginalOutputDensity_apply, div_self hmarg.ne']

/-- If `pY₁` and `pY₂` are Bochner integrable densities with integral `1` and `pr₁ + pr₂ = 1`,
then the two-model marginal output density integrates to `1`. -/
theorem integral_marginalOutputDensity_eq_one {pY₁ pY₂ : ℝ → ℝ} {pr₁ pr₂ : ℝ}
    (hint₁ : Integrable pY₁ volume) (hint₂ : Integrable pY₂ volume)
    (hone₁ : ∫ y, pY₁ y = 1) (hone₂ : ∫ y, pY₂ y = 1) (hpr : pr₁ + pr₂ = 1) :
    ∫ y, marginalOutputDensity (pY₁ y) (pY₂ y) pr₁ pr₂ = 1 := by
  let pYGiven : Fin 2 → ℝ → ℝ := fun d ↦ if d = 0 then pY₁ else pY₂
  let prior : Fin 2 → ℝ := fun d ↦ if d = 0 then pr₁ else pr₂
  have heq : (fun y ↦ marginalOutputDensity (pY₁ y) (pY₂ y) pr₁ pr₂) =
      marginalOutputDensityGeneral pYGiven prior := by ext y; simp [pYGiven, prior]
  rw [congr_arg (fun f ↦ ∫ y, f y) heq]
  refine integral_marginalOutputDensityGeneral_eq_one ?_ ?_ ?_
  · intro d; fin_cases d <;> simp [pYGiven, hint₁, hint₂]
  · intro d; fin_cases d <;> simp [pYGiven, hone₁, hone₂]
  · simpa [prior, Fin.sum_univ_two] using hpr

/-- For normalized nonnegative conditional output densities `pY₁, pY₂ : ℝ → ℝ` and nonnegative
priors satisfying `pr₁ + pr₂ = 1`, the Lebesgue measure weighted by `marginalOutputDensity` is a
probability measure on `ℝ`. -/
theorem isProbabilityMeasure_withDensity_marginalOutputDensity {pY₁ pY₂ : ℝ → ℝ} {pr₁ pr₂ : ℝ}
    (hint₁ : Integrable pY₁ volume) (hint₂ : Integrable pY₂ volume)
    (hone₁ : ∫ y, pY₁ y = 1) (hone₂ : ∫ y, pY₂ y = 1)
    (hpY₁ : ∀ y, 0 ≤ pY₁ y) (hpY₂ : ∀ y, 0 ≤ pY₂ y)
    (hpr₁ : 0 ≤ pr₁) (hpr₂ : 0 ≤ pr₂) (hpr : pr₁ + pr₂ = 1) :
    IsProbabilityMeasure (volume.withDensity
      (fun y ↦ ENNReal.ofReal (marginalOutputDensity (pY₁ y) (pY₂ y) pr₁ pr₂))) where
  measure_univ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hmarg_int : Integrable (fun y ↦ marginalOutputDensity (pY₁ y) (pY₂ y) pr₁ pr₂) volume :=
      (hint₁.mul_const pr₁).add (hint₂.mul_const pr₂)
    have hmarg_nn : 0 ≤ᵐ[volume] fun y ↦ marginalOutputDensity (pY₁ y) (pY₂ y) pr₁ pr₂ :=
      Filter.Eventually.of_forall fun y ↦ marginalOutputDensity_nonneg (hpY₁ y) (hpY₂ y) hpr₁ hpr₂
    rw [← ofReal_integral_eq_lintegral_ofReal hmarg_int hmarg_nn,
      integral_marginalOutputDensity_eq_one hint₁ hint₂ hone₁ hone₂ hpr, ENNReal.ofReal_one]

/-- Two-model measure-theoretic Bayes' rule for `M₁` over any measurable output event `B` where
the marginal density is strictly positive. -/
theorem setIntegral_modelPosteriorProb₁_mul_marginal
    (pY₁ pY₂ : ℝ → ℝ) (pr₁ pr₂ : ℝ) {B : Set ℝ} (hB : MeasurableSet B)
    (hpos : ∀ y ∈ B, 0 < marginalOutputDensity (pY₁ y) (pY₂ y) pr₁ pr₂) :
    ∫ y in B, modelPosteriorProb₁ (pY₁ y) (pY₂ y) pr₁ pr₂ *
      marginalOutputDensity (pY₁ y) (pY₂ y) pr₁ pr₂ = pr₁ * ∫ y in B, pY₁ y := by
  have hcongr : Set.EqOn (fun y ↦ modelPosteriorProb₁ (pY₁ y) (pY₂ y) pr₁ pr₂ *
      marginalOutputDensity (pY₁ y) (pY₂ y) pr₁ pr₂) (fun y ↦ pr₁ * pY₁ y) B := fun y hy ↦ by
    dsimp only; rw [modelPosteriorProb₁_apply, div_mul_cancel₀ _ (hpos y hy).ne', mul_comm]
  rw [setIntegral_congr_fun hB hcongr, integral_const_mul]

/-- Two-model measure-theoretic Bayes' rule for `M₂` over any measurable output event `B` where
the marginal density is strictly positive. -/
theorem setIntegral_modelPosteriorProb₂_mul_marginal
    (pY₁ pY₂ : ℝ → ℝ) (pr₁ pr₂ : ℝ) {B : Set ℝ} (hB : MeasurableSet B)
    (hpos : ∀ y ∈ B, 0 < marginalOutputDensity (pY₁ y) (pY₂ y) pr₁ pr₂) :
    ∫ y in B, modelPosteriorProb₂ (pY₁ y) (pY₂ y) pr₁ pr₂ *
      marginalOutputDensity (pY₁ y) (pY₂ y) pr₁ pr₂ = pr₂ * ∫ y in B, pY₂ y := by
  have hcongr : Set.EqOn (fun y ↦ modelPosteriorProb₂ (pY₁ y) (pY₂ y) pr₁ pr₂ *
      marginalOutputDensity (pY₁ y) (pY₂ y) pr₁ pr₂) (fun y ↦ pr₂ * pY₂ y) B := fun y hy ↦ by
    dsimp only; rw [modelPosteriorProb₂_apply, div_mul_cancel₀ _ (hpos y hy).ne', mul_comm]
  rw [setIntegral_congr_fun hB hcongr, integral_const_mul]

end TwoModelBayes

/-! ### 3. Posterior Odds, Bayes Factor, Equal-Prior Simplification, and Switching Rule -/

section BayesFactor

/-- Posterior odds ratio `Pr(M₁ | Y = y_k) / Pr(M₂ | Y = y_k)` between models `M₁` and `M₂`. -/
noncomputable def posteriorModelRatio (pY₁ pY₂ pr₁ pr₂ : ℝ) : ℝ :=
  modelPosteriorProb₁ pY₁ pY₂ pr₁ pr₂ / modelPosteriorProb₂ pY₁ pY₂ pr₁ pr₂

lemma posteriorModelRatio_def (pY₁ pY₂ pr₁ : ℝ) :
    posteriorModelRatio pY₁ pY₂ pr₁ =
      fun pr₂ ↦ modelPosteriorProb₁ pY₁ pY₂ pr₁ pr₂ / modelPosteriorProb₂ pY₁ pY₂ pr₁ pr₂ := rfl

@[simp, grind =]
lemma posteriorModelRatio_apply (pY₁ pY₂ pr₁ pr₂ : ℝ) :
    posteriorModelRatio pY₁ pY₂ pr₁ pr₂ =
      modelPosteriorProb₁ pY₁ pY₂ pr₁ pr₂ / modelPosteriorProb₂ pY₁ pY₂ pr₁ pr₂ := rfl

/-- Likelihood-ratio Bayes factor `K = p_Y(y_k | M₁) / p_Y(y_k | M₂)` comparing `M₁` to `M₂`. -/
noncomputable def bayesFactor (pY₁ pY₂ : ℝ) : ℝ := pY₁ / pY₂

lemma bayesFactor_def (pY₁ : ℝ) : bayesFactor pY₁ = fun pY₂ ↦ pY₁ / pY₂ := rfl

@[simp, grind =]
lemma bayesFactor_apply (pY₁ pY₂ : ℝ) : bayesFactor pY₁ pY₂ = pY₁ / pY₂ := rfl

/-- Observer-level Bayes factor comparing one-step state predictions `fM₁ xHatPrev` and
`fM₂ xHatPrev` against measurement `yk` under output map `h` and perturbation density `pV`. -/
noncomputable def observerBayesFactor {X E : Type*} [Sub E]
    (pV : E → ℝ) (h : X → E) (fM₁ fM₂ : X → X) (xHatPrev : X) (yk : E) : ℝ :=
  bayesFactor (condOutputDensity pV h (fM₁ xHatPrev) yk)
    (condOutputDensity pV h (fM₂ xHatPrev) yk)

lemma observerBayesFactor_def {X E : Type*} [Sub E]
    (pV : E → ℝ) (h : X → E) (fM₁ fM₂ : X → X) (xHatPrev : X) :
    observerBayesFactor pV h fM₁ fM₂ xHatPrev = fun yk ↦
      bayesFactor (condOutputDensity pV h (fM₁ xHatPrev) yk)
        (condOutputDensity pV h (fM₂ xHatPrev) yk) := rfl

@[simp, grind =]
lemma observerBayesFactor_apply {X E : Type*} [Sub E]
    (pV : E → ℝ) (h : X → E) (fM₁ fM₂ : X → X) (xHatPrev : X) (yk : E) :
    observerBayesFactor pV h fM₁ fM₂ xHatPrev yk =
      pV (yk - h (fM₁ xHatPrev)) / pV (yk - h (fM₂ xHatPrev)) := rfl

/-- Threshold model-selection rule returning `estM₁` when `1 < K` and `estM₂` otherwise. -/
noncomputable def selectModelByBayesFactor {α : Type*} (K : ℝ) (estM₁ estM₂ : α) : α :=
  if 1 < K then estM₁ else estM₂

lemma selectModelByBayesFactor_def {α : Type*} (K : ℝ) (estM₁ : α) :
    selectModelByBayesFactor K estM₁ = fun estM₂ ↦ if 1 < K then estM₁ else estM₂ := rfl

@[simp, grind =]
lemma selectModelByBayesFactor_apply {α : Type*} (K : ℝ) (estM₁ estM₂ : α) :
    selectModelByBayesFactor K estM₁ estM₂ = if 1 < K then estM₁ else estM₂ := rfl

/-- When `1 < K`, `selectModelByBayesFactor` selects `estM₁`. -/
theorem selectModelByBayesFactor_of_one_lt {α : Type*} {K : ℝ} (hK : 1 < K) (estM₁ estM₂ : α) :
    selectModelByBayesFactor K estM₁ estM₂ = estM₁ := ite_eq_left hK

/-- When `K ≤ 1`, `selectModelByBayesFactor` selects `estM₂`. -/
theorem selectModelByBayesFactor_of_le_one {α : Type*} {K : ℝ} (hK : K ≤ 1) (estM₁ estM₂ : α) :
    selectModelByBayesFactor K estM₁ estM₂ = estM₂ := ite_eq_right (not_lt.mpr hK)

/-- When `K < 1`, `selectModelByBayesFactor` selects `estM₂`. -/
theorem selectModelByBayesFactor_of_lt_one {α : Type*} {K : ℝ} (hK : K < 1) (estM₁ estM₂ : α) :
    selectModelByBayesFactor K estM₁ estM₂ = estM₂ :=
  selectModelByBayesFactor_of_le_one hK.le estM₁ estM₂

/-- Under `0 ≤ pY₁`, `0 < pY₂`, `0 < pr₁`, and `0 < pr₂`, the posterior odds ratio factors as the
product of `bayesFactor pY₁ pY₂` and the prior odds `pr₁ / pr₂`. -/
theorem posteriorModelRatio_eq_bayesFactor_mul {pY₁ pY₂ pr₁ pr₂ : ℝ}
    (hpY₁ : 0 ≤ pY₁) (hpY₂ : 0 < pY₂) (hpr₁ : 0 < pr₁) (hpr₂ : 0 < pr₂) :
    posteriorModelRatio pY₁ pY₂ pr₁ pr₂ = bayesFactor pY₁ pY₂ * (pr₁ / pr₂) := by
  have hmarg := marginalOutputDensity_pos_of_right hpY₁ hpY₂ hpr₁.le hpr₂
  rw [posteriorModelRatio_apply, modelPosteriorProb₁_apply, modelPosteriorProb₂_apply,
    bayesFactor_apply, div_div_div_cancel_right₀ hmarg.ne', mul_div_mul_comm]

/-- Equal-prior simplification: when `pr₁ = pr₂` with `0 < pr₁`, `0 ≤ pY₁`, and `0 < pY₂`, the
posterior model probability ratio equals `bayesFactor pY₁ pY₂`. -/
theorem posteriorModelRatio_eq_bayesFactor {pY₁ pY₂ pr₁ pr₂ : ℝ}
    (hpY₁ : 0 ≤ pY₁) (hpY₂ : 0 < pY₂) (hpr₁ : 0 < pr₁) (hpr : pr₁ = pr₂) :
    posteriorModelRatio pY₁ pY₂ pr₁ pr₂ = bayesFactor pY₁ pY₂ := by
  rw [posteriorModelRatio_eq_bayesFactor_mul hpY₁ hpY₂ hpr₁ (hpr ▸ hpr₁), ← hpr,
    div_self hpr₁.ne', mul_one]

/-- Under equal positive model priors (`0 < pr₁`, `pr₁ = pr₂`) with `0 ≤ pY₁` and `0 < pY₂`,
`1 < bayesFactor pY₁ pY₂` holds iff `M₁` has strictly larger posterior probability than `M₂`. -/
theorem one_lt_bayesFactor_iff {pY₁ pY₂ pr₁ pr₂ : ℝ}
    (hpY₁ : 0 ≤ pY₁) (hpY₂ : 0 < pY₂) (hpr₁ : 0 < pr₁) (hpr : pr₁ = pr₂) :
    1 < bayesFactor pY₁ pY₂ ↔
      modelPosteriorProb₂ pY₁ pY₂ pr₁ pr₂ < modelPosteriorProb₁ pY₁ pY₂ pr₁ pr₂ := by
  have hmarg := marginalOutputDensity_pos_of_right hpY₁ hpY₂ hpr₁.le (hpr ▸ hpr₁)
  rw [bayesFactor_apply, one_lt_div hpY₂, modelPosteriorProb₂_apply, modelPosteriorProb₁_apply,
    div_lt_div_iff_of_pos_right hmarg, ← hpr, mul_lt_mul_iff_left₀ hpr₁]

/-- Under equal positive model priors (`0 < pr₁`, `pr₁ = pr₂`) with `0 ≤ pY₁` and `0 < pY₂`,
`bayesFactor pY₁ pY₂ < 1` holds iff `M₂` has strictly larger posterior probability than `M₁`. -/
theorem bayesFactor_lt_one_iff {pY₁ pY₂ pr₁ pr₂ : ℝ}
    (hpY₁ : 0 ≤ pY₁) (hpY₂ : 0 < pY₂) (hpr₁ : 0 < pr₁) (hpr : pr₁ = pr₂) :
    bayesFactor pY₁ pY₂ < 1 ↔
      modelPosteriorProb₁ pY₁ pY₂ pr₁ pr₂ < modelPosteriorProb₂ pY₁ pY₂ pr₁ pr₂ := by
  have hmarg := marginalOutputDensity_pos_of_right hpY₁ hpY₂ hpr₁.le (hpr ▸ hpr₁)
  rw [bayesFactor_apply, div_lt_one hpY₂, modelPosteriorProb₁_apply, modelPosteriorProb₂_apply,
    div_lt_div_iff_of_pos_right hmarg, ← hpr, mul_lt_mul_iff_left₀ hpr₁]

/-- Under equal positive model priors (`0 < pr₁`, `pr₁ = pr₂`) with `0 ≤ pY₁` and `0 < pY₂`,
`bayesFactor pY₁ pY₂ = 1` holds iff `M₁` and `M₂` have equal posterior probabilities. -/
theorem bayesFactor_eq_one_iff {pY₁ pY₂ pr₁ pr₂ : ℝ}
    (hpY₁ : 0 ≤ pY₁) (hpY₂ : 0 < pY₂) (hpr₁ : 0 < pr₁) (hpr : pr₁ = pr₂) :
    bayesFactor pY₁ pY₂ = 1 ↔
      modelPosteriorProb₁ pY₁ pY₂ pr₁ pr₂ = modelPosteriorProb₂ pY₁ pY₂ pr₁ pr₂ := by
  have hmarg := marginalOutputDensity_pos_of_right hpY₁ hpY₂ hpr₁.le (hpr ▸ hpr₁)
  rw [bayesFactor_apply, div_eq_one_iff_eq hpY₂.ne', modelPosteriorProb₁_apply,
    modelPosteriorProb₂_apply, div_left_inj₀ hmarg.ne', ← hpr, mul_eq_mul_right_iff]
  exact ⟨Or.inl, fun h ↦ h.resolve_right hpr₁.ne'⟩

/-- Observer-level equal-prior identity connecting the posterior model probability ratio of the
two propagated state estimates directly to `observerBayesFactor`. -/
theorem posteriorModelRatio_condOutputDensity_eq_observerBayesFactor {X E : Type*} [Sub E]
    {pV : E → ℝ} {h : X → E} {fM₁ fM₂ : X → X} {xHatPrev : X} {yk : E} {pr₁ pr₂ : ℝ}
    (hp₁ : 0 ≤ condOutputDensity pV h (fM₁ xHatPrev) yk)
    (hp₂ : 0 < condOutputDensity pV h (fM₂ xHatPrev) yk)
    (hpr₁ : 0 < pr₁) (hpr : pr₁ = pr₂) :
    posteriorModelRatio (condOutputDensity pV h (fM₁ xHatPrev) yk)
      (condOutputDensity pV h (fM₂ xHatPrev) yk) pr₁ pr₂ =
        observerBayesFactor pV h fM₁ fM₂ xHatPrev yk :=
  posteriorModelRatio_eq_bayesFactor hp₁ hp₂ hpr₁ hpr

end BayesFactor

/-! ### 4. Zero-Mean Gaussian Perturbation Specialization and Laboratory Benchmark -/

section GaussianNoise

/-- Under zero-mean Gaussian perturbation `gaussianPDFReal 0 v`, the conditional output density at
state estimate `xHat` coincides with the Gaussian density centered at `h xHat`. -/
theorem condOutputDensity_gaussian_eq_gaussianPDFReal {X : Type*} (v : NNReal)
    (h : X → ℝ) (xHat : X) (y : ℝ) :
    condOutputDensity (gaussianPDFReal 0 v) h xHat y = gaussianPDFReal (h xHat) v y := by
  rw [condOutputDensity_apply, gaussianPDFReal_sub, zero_add]

/-- For nonzero noise variance `v ≠ 0`, the Gaussian conditional output density is strictly
positive for every measurement `y : ℝ`. -/
theorem condOutputDensity_gaussian_pos {X : Type*} {v : NNReal} (hv : v ≠ 0)
    (h : X → ℝ) (xHat : X) (y : ℝ) :
    0 < condOutputDensity (gaussianPDFReal 0 v) h xHat y :=
  gaussianPDFReal_pos 0 v (y - h xHat) hv

/-- Bochner integrability of the Gaussian conditional output density for arbitrary variance `v`. -/
theorem integrable_condOutputDensity_gaussian {X : Type*} (v : NNReal) (h : X → ℝ) (xHat : X) :
    Integrable (condOutputDensity (gaussianPDFReal 0 v) h xHat) volume :=
  (integrable_condOutputDensity_iff (gaussianPDFReal 0 v) h xHat).mpr
    (integrable_gaussianPDFReal 0 v)

/-- For nonzero noise variance `v ≠ 0`, the Lebesgue measure weighted by the Gaussian conditional
output density is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_condOutputDensity_gaussian {X : Type*} {v : NNReal} (hv : v ≠ 0)
    (h : X → ℝ) (xHat : X) :
    IsProbabilityMeasure (volume.withDensity
      (fun y ↦ ENNReal.ofReal (condOutputDensity (gaussianPDFReal 0 v) h xHat y))) := by
  have hprob : IsProbabilityMeasure
      (volume.withDensity (fun x ↦ ENNReal.ofReal (gaussianPDFReal 0 v x))) := by
    rw [← gaussianPDF_def, ← gaussianReal_of_var_ne_zero 0 hv]; infer_instance
  exact isProbabilityMeasure_withDensity_condOutputDensity hprob h xHat

/-- For nonzero noise variance `v ≠ 0`, the Gaussian conditional output density integrates to `1`.
-/
theorem integral_condOutputDensity_gaussian_eq_one {X : Type*} {v : NNReal} (hv : v ≠ 0)
    (h : X → ℝ) (xHat : X) :
    ∫ y, condOutputDensity (gaussianPDFReal 0 v) h xHat y = 1 := by
  rw [integral_condOutputDensity_eq]
  exact integral_gaussianPDFReal_eq_one 0 hv

/-- Closed-form exponential formula for the observer Bayes factor under zero-mean Gaussian
measurement perturbation with variance `v ≠ 0`. -/
theorem observerBayesFactor_gaussian_eq_exp {X : Type*} {v : NNReal} (hv : v ≠ 0)
    (h : X → ℝ) (fM₁ fM₂ : X → X) (xHatPrev : X) (yk : ℝ) :
    observerBayesFactor (gaussianPDFReal 0 v) h fM₁ fM₂ xHatPrev yk =
      Real.exp (((yk - h (fM₂ xHatPrev)) ^ 2 - (yk - h (fM₁ xHatPrev)) ^ 2) / (2 * (v : ℝ))) := by
  rw [observerBayesFactor_apply, gaussianPDFReal_def]; dsimp only
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hc_ne : (√(2 * Real.pi * (v : ℝ)))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_ne_zero'.mpr (by positivity))
  rw [mul_div_mul_left _ _ hc_ne, ← Real.exp_sub]; congr 1
  have h2v : (2 : ℝ) * (v : ℝ) ≠ 0 := by positivity
  field_simp [h2v]; ring

/-- Under zero-mean Gaussian measurement perturbation (`v ≠ 0`), `1 < observerBayesFactor ...`
holds iff model `M₁` has strictly smaller absolute output innovation than `M₂`. -/
theorem one_lt_observerBayesFactor_gaussian_iff {X : Type*} {v : NNReal} (hv : v ≠ 0)
    (h : X → ℝ) (fM₁ fM₂ : X → X) (xHatPrev : X) (yk : ℝ) :
    1 < observerBayesFactor (gaussianPDFReal 0 v) h fM₁ fM₂ xHatPrev yk ↔
      |yk - h (fM₁ xHatPrev)| < |yk - h (fM₂ xHatPrev)| := by
  have hv_pos : (0 : ℝ) < 2 * (v : ℝ) :=
    mul_pos two_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))
  rw [observerBayesFactor_gaussian_eq_exp hv h fM₁ fM₂ xHatPrev yk, Real.one_lt_exp_iff,
    div_pos_iff_of_pos_right hv_pos, sub_pos, sq_lt_sq]

/-- Under zero-mean Gaussian measurement perturbation (`v ≠ 0`), `observerBayesFactor ... < 1`
holds iff model `M₂` has strictly smaller absolute output innovation than `M₁`. -/
theorem observerBayesFactor_gaussian_lt_one_iff {X : Type*} {v : NNReal} (hv : v ≠ 0)
    (h : X → ℝ) (fM₁ fM₂ : X → X) (xHatPrev : X) (yk : ℝ) :
    observerBayesFactor (gaussianPDFReal 0 v) h fM₁ fM₂ xHatPrev yk < 1 ↔
      |yk - h (fM₂ xHatPrev)| < |yk - h (fM₁ xHatPrev)| := by
  have hv_pos : (0 : ℝ) < 2 * (v : ℝ) :=
    mul_pos two_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))
  rw [observerBayesFactor_gaussian_eq_exp hv h fM₁ fM₂ xHatPrev yk, Real.exp_lt_one_iff,
    div_neg_iff, sub_neg]
  exact ⟨fun h ↦ h.elim (fun ⟨_, h2v⟩ ↦ by linarith) (fun ⟨hsq, _⟩ ↦ sq_lt_sq.mp hsq),
    fun habs ↦ Or.inr ⟨sq_lt_sq.mpr habs, hv_pos⟩⟩

/-- Under zero-mean Gaussian measurement perturbation (`v ≠ 0`), `observerBayesFactor ... = 1`
holds iff the two models produce equal absolute output innovations. -/
theorem observerBayesFactor_gaussian_eq_one_iff {X : Type*} {v : NNReal} (hv : v ≠ 0)
    (h : X → ℝ) (fM₁ fM₂ : X → X) (xHatPrev : X) (yk : ℝ) :
    observerBayesFactor (gaussianPDFReal 0 v) h fM₁ fM₂ xHatPrev yk = 1 ↔
      |yk - h (fM₁ xHatPrev)| = |yk - h (fM₂ xHatPrev)| := by
  have h2v : (2 : ℝ) * (v : ℝ) ≠ 0 := mul_ne_zero two_ne_zero (NNReal.coe_ne_zero.mpr hv)
  rw [observerBayesFactor_gaussian_eq_exp hv h fM₁ fM₂ xHatPrev yk, Real.exp_eq_one_iff,
    div_eq_zero_iff, sub_eq_zero]
  exact ⟨fun h ↦ h.elim (fun hsq ↦ (sq_eq_sq_iff_abs_eq_abs _ _).mp hsq.symm)
      (fun hz ↦ absurd hz h2v),
    fun habs ↦ Or.inl ((sq_eq_sq_iff_abs_eq_abs _ _).mpr habs.symm)⟩

/-- End-to-end characterization under zero-mean Gaussian measurement noise (`v ≠ 0`) and equal
positive priors (`0 < pr₁`, `pr₁ = pr₂`): model `M₁` has strictly larger posterior probability
than `M₂` given `yk` iff `|yk - h (fM₁ xHatPrev)| < |yk - h (fM₂ xHatPrev)|`. -/
theorem posterior_lt_posterior_gaussian_iff_innovation_lt {X : Type*} {v : NNReal} (hv : v ≠ 0)
    {pr₁ pr₂ : ℝ} (hpr₁ : 0 < pr₁) (hpr : pr₁ = pr₂)
    (h : X → ℝ) (fM₁ fM₂ : X → X) (xHatPrev : X) (yk : ℝ) :
    modelPosteriorProb₂ (condOutputDensity (gaussianPDFReal 0 v) h (fM₁ xHatPrev) yk)
        (condOutputDensity (gaussianPDFReal 0 v) h (fM₂ xHatPrev) yk) pr₁ pr₂ <
      modelPosteriorProb₁ (condOutputDensity (gaussianPDFReal 0 v) h (fM₁ xHatPrev) yk)
        (condOutputDensity (gaussianPDFReal 0 v) h (fM₂ xHatPrev) yk) pr₁ pr₂ ↔
      |yk - h (fM₁ xHatPrev)| < |yk - h (fM₂ xHatPrev)| := by
  have hp₁ := (condOutputDensity_gaussian_pos hv h (fM₁ xHatPrev) yk).le
  have hp₂ := condOutputDensity_gaussian_pos hv h (fM₂ xHatPrev) yk
  rw [← one_lt_bayesFactor_iff hp₁ hp₂ hpr₁ hpr,
    ← one_lt_observerBayesFactor_gaussian_iff hv h fM₁ fM₂ xHatPrev yk]
  rfl

/-! ### 5. Laboratory Measurement Noise Variance (`R = 0.001`) and 3D Pendulum Benchmarks -/

/-- Laboratory measurement noise variance `R = 0.001` used for the Gaussian observer evaluation
on the inertia wheel pendulum demonstrator. -/
def labNoiseVarNNReal : NNReal := ⟨0.001, by norm_num⟩

lemma labNoiseVarNNReal_def : labNoiseVarNNReal = ⟨0.001, by norm_num⟩ := rfl

@[simp, grind =]
lemma coe_labNoiseVarNNReal : (labNoiseVarNNReal : ℝ) = 0.001 := rfl

/-- Strict positivity of `labNoiseVarNNReal`. -/
theorem labNoiseVarNNReal_pos : 0 < labNoiseVarNNReal := by
  rw [← NNReal.coe_pos, coe_labNoiseVarNNReal]; norm_num

/-- Non-vanishing of `labNoiseVarNNReal`. -/
theorem labNoiseVarNNReal_ne_zero : labNoiseVarNNReal ≠ 0 := labNoiseVarNNReal_pos.ne'

/-- Pendulum-angle measurement map `(φ₁, ω₁, ω₂) ↦ φ₁` on the three-dimensional inertia wheel
pendulum state space `ℝ × ℝ × ℝ`. -/
def pendulumAngleOutput (x : ℝ × ℝ × ℝ) : ℝ := x.1

lemma pendulumAngleOutput_def : pendulumAngleOutput = fun x : ℝ × ℝ × ℝ ↦ x.1 := rfl

@[simp, grind =]
lemma pendulumAngleOutput_apply (x : ℝ × ℝ × ℝ) : pendulumAngleOutput x = x.1 := rfl

/-- Benchmark theorem on `(φ₁, ω₁, ω₂) ∈ ℝ³` at laboratory noise variance `R = 0.001` and equal
priors `1 / 2`: when `yk` is strictly closer to `fM₁`'s predicted pendulum angle than to `fM₂`'s,
`1 < K`, `M₁` has strictly larger posterior probability, and `selectModelByBayesFactor` picks `M₁`.
-/
theorem selectModelByBayesFactor_labNoise_eq_first_of_closer
    (fM₁ fM₂ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (xHatPrev : ℝ × ℝ × ℝ) (yk : ℝ)
    (hcloser : |yk - pendulumAngleOutput (fM₁ xHatPrev)| <
      |yk - pendulumAngleOutput (fM₂ xHatPrev)|) :
    1 < observerBayesFactor (gaussianPDFReal 0 labNoiseVarNNReal)
        pendulumAngleOutput fM₁ fM₂ xHatPrev yk ∧
      modelPosteriorProb₂ (condOutputDensity (gaussianPDFReal 0 labNoiseVarNNReal)
          pendulumAngleOutput (fM₁ xHatPrev) yk)
        (condOutputDensity (gaussianPDFReal 0 labNoiseVarNNReal)
          pendulumAngleOutput (fM₂ xHatPrev) yk) (1 / 2) (1 / 2) <
      modelPosteriorProb₁ (condOutputDensity (gaussianPDFReal 0 labNoiseVarNNReal)
          pendulumAngleOutput (fM₁ xHatPrev) yk)
        (condOutputDensity (gaussianPDFReal 0 labNoiseVarNNReal)
          pendulumAngleOutput (fM₂ xHatPrev) yk) (1 / 2) (1 / 2) ∧
      selectModelByBayesFactor (observerBayesFactor (gaussianPDFReal 0 labNoiseVarNNReal)
        pendulumAngleOutput fM₁ fM₂ xHatPrev yk) (fM₁ xHatPrev) (fM₂ xHatPrev) = fM₁ xHatPrev := by
  have hK := (one_lt_observerBayesFactor_gaussian_iff labNoiseVarNNReal_ne_zero
    pendulumAngleOutput fM₁ fM₂ xHatPrev yk).mpr hcloser
  have hpost := (posterior_lt_posterior_gaussian_iff_innovation_lt labNoiseVarNNReal_ne_zero
    (by norm_num : (0 : ℝ) < 1 / 2) rfl pendulumAngleOutput fM₁ fM₂ xHatPrev yk).mpr hcloser
  exact ⟨hK, hpost, selectModelByBayesFactor_of_one_lt hK (fM₁ xHatPrev) (fM₂ xHatPrev)⟩

/-- Benchmark theorem on `(φ₁, ω₁, ω₂) ∈ ℝ³` at laboratory noise variance `R = 0.001` and equal
priors `1 / 2`: when `yk` is strictly closer to `fM₂`'s predicted pendulum angle than to `fM₁`'s,
`K < 1`, `M₂` has strictly larger posterior probability, and `selectModelByBayesFactor` picks `M₂`.
-/
theorem selectModelByBayesFactor_labNoise_eq_second_of_closer
    (fM₁ fM₂ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (xHatPrev : ℝ × ℝ × ℝ) (yk : ℝ)
    (hcloser : |yk - pendulumAngleOutput (fM₂ xHatPrev)| <
      |yk - pendulumAngleOutput (fM₁ xHatPrev)|) :
    observerBayesFactor (gaussianPDFReal 0 labNoiseVarNNReal)
        pendulumAngleOutput fM₁ fM₂ xHatPrev yk < 1 ∧
      modelPosteriorProb₁ (condOutputDensity (gaussianPDFReal 0 labNoiseVarNNReal)
          pendulumAngleOutput (fM₁ xHatPrev) yk)
        (condOutputDensity (gaussianPDFReal 0 labNoiseVarNNReal)
          pendulumAngleOutput (fM₂ xHatPrev) yk) (1 / 2) (1 / 2) <
      modelPosteriorProb₂ (condOutputDensity (gaussianPDFReal 0 labNoiseVarNNReal)
          pendulumAngleOutput (fM₁ xHatPrev) yk)
        (condOutputDensity (gaussianPDFReal 0 labNoiseVarNNReal)
          pendulumAngleOutput (fM₂ xHatPrev) yk) (1 / 2) (1 / 2) ∧
      selectModelByBayesFactor (observerBayesFactor (gaussianPDFReal 0 labNoiseVarNNReal)
        pendulumAngleOutput fM₁ fM₂ xHatPrev yk) (fM₁ xHatPrev) (fM₂ xHatPrev) = fM₂ xHatPrev := by
  have hK := (observerBayesFactor_gaussian_lt_one_iff labNoiseVarNNReal_ne_zero
    pendulumAngleOutput fM₁ fM₂ xHatPrev yk).mpr hcloser
  have hp₁ := (condOutputDensity_gaussian_pos labNoiseVarNNReal_ne_zero
    pendulumAngleOutput (fM₁ xHatPrev) yk).le
  have hp₂ := condOutputDensity_gaussian_pos labNoiseVarNNReal_ne_zero
    pendulumAngleOutput (fM₂ xHatPrev) yk
  have hpost := (bayesFactor_lt_one_iff hp₁ hp₂ (by norm_num : (0 : ℝ) < 1 / 2) rfl).mp hK
  exact ⟨hK, hpost, selectModelByBayesFactor_of_lt_one hK (fM₁ xHatPrev) (fM₂ xHatPrev)⟩

/-- Non-degenerate bidirectional switching witness on `ℝ × ℝ × ℝ` with `labNoiseVarNNReal`
(`R = 0.001`) and equal priors `1 / 2`: there exist distinct candidate state predictions such that
measurement `0.10` yields `1 < K` (selecting `M₁`), measurement `0.05` yields `K < 1` (selecting
`M₂`), and the two-model marginal output density defines a probability measure satisfying the
set-wise Bayes identity on every measurable set `B : Set ℝ`. -/
theorem exists_bidirectional_labNoise_switching_witness :
    ∃ (fM₁ fM₂ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (xHatPrev : ℝ × ℝ × ℝ),
      fM₁ xHatPrev ≠ fM₂ xHatPrev ∧
      1 < observerBayesFactor (gaussianPDFReal 0 labNoiseVarNNReal)
          pendulumAngleOutput fM₁ fM₂ xHatPrev 0.10 ∧
      selectModelByBayesFactor (observerBayesFactor (gaussianPDFReal 0 labNoiseVarNNReal)
        pendulumAngleOutput fM₁ fM₂ xHatPrev 0.10) (fM₁ xHatPrev) (fM₂ xHatPrev) = fM₁ xHatPrev ∧
      observerBayesFactor (gaussianPDFReal 0 labNoiseVarNNReal)
          pendulumAngleOutput fM₁ fM₂ xHatPrev 0.05 < 1 ∧
      selectModelByBayesFactor (observerBayesFactor (gaussianPDFReal 0 labNoiseVarNNReal)
        pendulumAngleOutput fM₁ fM₂ xHatPrev 0.05) (fM₁ xHatPrev) (fM₂ xHatPrev) = fM₂ xHatPrev ∧
      IsProbabilityMeasure (volume.withDensity fun y ↦ ENNReal.ofReal
        (marginalOutputDensity
          (condOutputDensity (gaussianPDFReal 0 labNoiseVarNNReal)
            pendulumAngleOutput (fM₁ xHatPrev) y)
          (condOutputDensity (gaussianPDFReal 0 labNoiseVarNNReal)
            pendulumAngleOutput (fM₂ xHatPrev) y) (1 / 2) (1 / 2))) ∧
      ∀ B : Set ℝ, MeasurableSet B →
        ∫ y in B, modelPosteriorProb₁
            (condOutputDensity (gaussianPDFReal 0 labNoiseVarNNReal)
              pendulumAngleOutput (fM₁ xHatPrev) y)
            (condOutputDensity (gaussianPDFReal 0 labNoiseVarNNReal)
              pendulumAngleOutput (fM₂ xHatPrev) y) (1 / 2) (1 / 2) *
          marginalOutputDensity
            (condOutputDensity (gaussianPDFReal 0 labNoiseVarNNReal)
              pendulumAngleOutput (fM₁ xHatPrev) y)
            (condOutputDensity (gaussianPDFReal 0 labNoiseVarNNReal)
              pendulumAngleOutput (fM₂ xHatPrev) y) (1 / 2) (1 / 2) =
        (1 / 2) * ∫ y in B, condOutputDensity (gaussianPDFReal 0 labNoiseVarNNReal)
          pendulumAngleOutput (fM₁ xHatPrev) y := by
  let fM₁ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x ↦ (x.1 + 0.10, x.2.1 + 0.02, x.2.2 - 0.05)
  let fM₂ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x ↦ (x.1 + 0.05, x.2.1 + 0.01, 0)
  let xHatPrev : ℝ × ℝ × ℝ := (0, 1, 1)
  refine ⟨fM₁, fM₂, xHatPrev, ?_, ?_⟩
  · intro heq
    have h1 := congr_arg Prod.fst heq
    dsimp [fM₁, fM₂, xHatPrev] at h1; norm_num at h1
  · have hcloser₁ : |(0.10 : ℝ) - pendulumAngleOutput (fM₁ xHatPrev)| <
        |(0.10 : ℝ) - pendulumAngleOutput (fM₂ xHatPrev)| := by
      simp [pendulumAngleOutput_apply, fM₁, fM₂, xHatPrev]; norm_num
    have hcloser₂ : |(0.05 : ℝ) - pendulumAngleOutput (fM₂ xHatPrev)| <
        |(0.05 : ℝ) - pendulumAngleOutput (fM₁ xHatPrev)| := by
      simp [pendulumAngleOutput_apply, fM₁, fM₂, xHatPrev]; norm_num
    obtain ⟨hK₁, _, hsel₁⟩ :=
      selectModelByBayesFactor_labNoise_eq_first_of_closer fM₁ fM₂ xHatPrev 0.10 hcloser₁
    obtain ⟨hK₂, _, hsel₂⟩ :=
      selectModelByBayesFactor_labNoise_eq_second_of_closer fM₁ fM₂ xHatPrev 0.05 hcloser₂
    refine ⟨hK₁, hsel₁, hK₂, hsel₂, ?_, fun B hB ↦ ?_⟩
    · exact isProbabilityMeasure_withDensity_marginalOutputDensity
        (integrable_condOutputDensity_gaussian labNoiseVarNNReal pendulumAngleOutput (fM₁ xHatPrev))
        (integrable_condOutputDensity_gaussian labNoiseVarNNReal pendulumAngleOutput (fM₂ xHatPrev))
        (integral_condOutputDensity_gaussian_eq_one labNoiseVarNNReal_ne_zero
          pendulumAngleOutput (fM₁ xHatPrev))
        (integral_condOutputDensity_gaussian_eq_one labNoiseVarNNReal_ne_zero
          pendulumAngleOutput (fM₂ xHatPrev))
        (fun y ↦ (condOutputDensity_gaussian_pos labNoiseVarNNReal_ne_zero
          pendulumAngleOutput (fM₁ xHatPrev) y).le)
        (fun y ↦ (condOutputDensity_gaussian_pos labNoiseVarNNReal_ne_zero
          pendulumAngleOutput (fM₂ xHatPrev) y).le)
        (by norm_num) (by norm_num) (by norm_num)
    · exact setIntegral_modelPosteriorProb₁_mul_marginal _ _ (1 / 2) (1 / 2) hB fun y _ ↦
        marginalOutputDensity_pos_of_right
          (condOutputDensity_gaussian_pos labNoiseVarNNReal_ne_zero
            pendulumAngleOutput (fM₁ xHatPrev) y).le
          (condOutputDensity_gaussian_pos labNoiseVarNNReal_ne_zero
            pendulumAngleOutput (fM₂ xHatPrev) y)
          (by norm_num) (by norm_num)

end GaussianNoise

end Papers.arxiv_2204_12269

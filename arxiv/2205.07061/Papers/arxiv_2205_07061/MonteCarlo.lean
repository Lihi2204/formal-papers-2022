module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea M. Tonello, Nunzio A. Letizia,
   "MIND: Maximum Mutual Information Based Neural Decoder", arXiv:2205.07061 (v1),
   https://arxiv.org/abs/2205.07061. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2205_07061.Defs
public import Papers.arxiv_2205_07061.Discriminator
public import Papers.arxiv_2205_07061.Supervised
public import Papers.arxiv_2205_07061.SupervisedDecoding
public import Papers.arxiv_2205_07061.Estimation

import TauCeti.Probability.StrongLaw

/-!
# Strong-Law Convergence of MIND Monte Carlo Estimators

Formalization under standard Lean axioms of the Monte Carlo estimators in Section 5
(, `MIND.tex`, `arXiv:2205.07061v1`):

1. **Source prior and source entropy**: Eq. `\eqref{eq:monte-carlo_source}` (`mcSourcePriorEst`),
   plug-in source entropy estimator `mcSourceEntropyEst`, and almost-sure convergence under
   $P_Y^{\otimes \mathbb{N}}$ via `Real.continuous_mul_log` (without requiring $P_X(\mathbf{x}_i)
   > 0$).
2. **Conditional entropy and normalized mutual information rate**: Eq. (22) (`mcCondEntropyEst`)
   and plug-in mutual-information-rate estimator `mcNormalizedMutualInfoRateEst`, with optimal
   discriminator forms valid for all $0 \le p_X(i) p_{Y|X}(i, y)$.
3. **Decoding error probability**: Eq. (24) (`mcErrorProbEst`) and strong-law convergence to
   Bayes / `IsRatioSupervisedMINDDecoder` `posteriorDecodingErrorProb` and `decodingErrorProb`.
4. **Automatic-integrability posterior corollaries**: `*_ae_of_isPosterior` variants inferring
   integrability from measurability, nonnegativity, and unit fiber sum.

## Main declarations

* `mcSourcePriorEst`, `tendsto_mcSourcePriorEst_ae`,
  `tendsto_mcSourcePriorEst_optimalDiscriminator_ae`, `tendsto_mcSourcePriorEst_ae_of_isPosterior`.
* `mcSourceEntropyEst`, `tendsto_mcSourceEntropyEst_ae`,
  `tendsto_mcSourceEntropyEst_optimalDiscriminator_ae`,
  `tendsto_mcSourceEntropyEst_ae_of_isPosterior`.
* `mcCondEntropyEst`, `tendsto_mcCondEntropyEst_ae`,
  `tendsto_mcCondEntropyEst_optimalDiscriminator_ae`,
  `tendsto_mcCondEntropyEst_ae_of_isPosterior`.
* `mcNormalizedMutualInfoRateEst`, `tendsto_mcNormalizedMutualInfoRateEst_ae`,
  `tendsto_mcNormalizedMutualInfoRateEst_optimalDiscriminator_ae`,
  `tendsto_mcNormalizedMutualInfoRateEst_ae_of_isPosterior`.
* `mcErrorProbEst`, `tendsto_mcErrorProbEst_ae`,
  `tendsto_mcErrorProbEst_optimalDiscriminator_ae`,
  `tendsto_mcErrorProbEst_of_isRatioSupervisedMINDDecoder_ae`,
  `tendsto_mcErrorProbEst_decodingErrorProb_of_isRatioSupervisedMINDDecoder_ae`,
  `tendsto_mcErrorProbEst_ae_of_isPosterior`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_07061

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### Source Prior and Source Entropy Estimators (Eq. `\eqref{eq:monte-carlo_source}`) -/

section SourceEstimators

/-- Monte Carlo estimator of the source prior $P_X(\mathbf{x}_i)$ from `N` i.i.d. channel output
observations `ys : ℕ → β` (Eq. `\eqref{eq:monte-carlo_source}`):
$\widehat{P}_X^{(N)}(\mathbf{x}_i) = \frac{1}{N}\sum_{j=1}^N P_{X|Y}(\mathbf{x}_i \mid y_j)$. -/
noncomputable def mcSourcePriorEst {M : ℕ} {β : Type*}
    (pXgivenY : Fin M → β → ℝ) (i : Fin M) (N : ℕ) (ys : ℕ → β) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, pXgivenY i (ys j)

/-- Definitional unfolding of `mcSourcePriorEst`. -/
theorem mcSourcePriorEst_def {M : ℕ} {β : Type*}
    (pXgivenY : Fin M → β → ℝ) (i : Fin M) (N : ℕ) (ys : ℕ → β) :
    mcSourcePriorEst pXgivenY i N ys =
      (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, pXgivenY i (ys j) := rfl

/-- Pointwise evaluation of `mcSourcePriorEst`. -/
@[simp, grind =]
theorem mcSourcePriorEst_apply {M : ℕ} {β : Type*}
    (pXgivenY : Fin M → β → ℝ) (i : Fin M) (N : ℕ) (ys : ℕ → β) :
    mcSourcePriorEst pXgivenY i N ys =
      (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, pXgivenY i (ys j) := rfl

/-- Almost-sure convergence under $P_Y^{\otimes \mathbb{N}}$ of `mcSourcePriorEst` to the true
source prior $P_X(\mathbf{x}_i) = \mathbb{E}_{y \sim P_Y}[P_{X|Y}(\mathbf{x}_i \mid y)]$. -/
theorem tendsto_mcSourcePriorEst_ae {M : ℕ} {β : Type*} [MeasurableSpace β]
    (P_Y : Measure β) [IsProbabilityMeasure P_Y]
    (pX : Fin M → ℝ) (pXgivenY : Fin M → β → ℝ) (i : Fin M)
    (hpX : pX i = ∫ y : β, pXgivenY i y ∂P_Y)
    (hint : Integrable (pXgivenY i) P_Y) :
    ∀ᵐ ys ∂(Measure.infinitePi fun _ : ℕ ↦ P_Y),
      Tendsto (fun N : ℕ ↦ mcSourcePriorEst pXgivenY i N ys) atTop (𝓝 (pX i)) := by
  have hsl := TauCeti.Probability.strong_law_ae_infinitePi P_Y hint
  filter_upwards [hsl] with ys hys
  simpa only [mcSourcePriorEst_apply, smul_eq_mul, ← hpX] using hys

/-- Almost-sure convergence of the optimal-discriminator Monte Carlo source-prior estimator
under `0 < pY y` and `0 ≤ pX i * pYgivenX i y`. -/
theorem tendsto_mcSourcePriorEst_optimalDiscriminator_ae {M : ℕ} {β : Type*} [MeasurableSpace β]
    (P_Y : Measure β) [IsProbabilityMeasure P_Y]
    (pY : β → ℝ) (pX : Fin M → ℝ) (pYgivenX pXgivenY : Fin M → β → ℝ) (i : Fin M)
    (hpX : pX i = ∫ y : β, pXgivenY i y ∂P_Y)
    (hpY : ∀ y : β, 0 < pY y)
    (hjoint : ∀ y : β, 0 ≤ pX i * pYgivenX i y)
    (hbayes : ∀ y : β, pXgivenY i y * pY y = pX i * pYgivenX i y)
    (hint : Integrable (pXgivenY i) P_Y) :
    ∀ᵐ ys ∂(Measure.infinitePi fun _ : ℕ ↦ P_Y),
      Tendsto (fun N : ℕ ↦ mcSourcePriorEst
        (discriminatorPosterior (optimalSupervisedDiscriminator pY pX pYgivenX)) i N ys)
        atTop (𝓝 (pX i)) := by
  have hsl := tendsto_mcSourcePriorEst_ae P_Y pX pXgivenY i hpX hint
  filter_upwards [hsl] with ys hys
  simpa only [mcSourcePriorEst_apply, discriminatorPosterior_optimal_eq (hpY _) (hjoint _)
    (hbayes _)] using hys

/-- Automatic-integrability corollary for `mcSourcePriorEst` on valid posteriors. -/
theorem tendsto_mcSourcePriorEst_ae_of_isPosterior {M : ℕ} {β : Type*} [MeasurableSpace β]
    (P_Y : Measure β) [IsProbabilityMeasure P_Y]
    (pX : Fin M → ℝ) (pXgivenY : Fin M → β → ℝ) (i : Fin M)
    (hpX : pX i = ∫ y : β, pXgivenY i y ∂P_Y)
    (hpXgivenY_meas : ∀ j : Fin M, Measurable (pXgivenY j))
    (hpXgivenY_nn : ∀ (j : Fin M) (y : β), 0 ≤ pXgivenY j y)
    (hpXgivenY_sum : ∀ y : β, ∑ j : Fin M, pXgivenY j y = 1) :
    ∀ᵐ ys ∂(Measure.infinitePi fun _ : ℕ ↦ P_Y),
      Tendsto (fun N : ℕ ↦ mcSourcePriorEst pXgivenY i N ys) atTop (𝓝 (pX i)) :=
  tendsto_mcSourcePriorEst_ae P_Y pX pXgivenY i hpX
    (integrable_condPosterior P_Y pXgivenY hpXgivenY_meas hpXgivenY_nn hpXgivenY_sum i)

/-- Plug-in Monte Carlo estimator of the discrete source entropy $H(X)$ in bits:
$\widehat{H}^{(N)}(X) = H(\widehat{P}_X^{(N)})$. -/
noncomputable def mcSourceEntropyEst {M : ℕ} {β : Type*}
    (pXgivenY : Fin M → β → ℝ) (N : ℕ) (ys : ℕ → β) : ℝ :=
  sourceEntropyBits (fun i ↦ mcSourcePriorEst pXgivenY i N ys)

/-- Definitional unfolding of `mcSourceEntropyEst`. -/
theorem mcSourceEntropyEst_def {M : ℕ} {β : Type*}
    (pXgivenY : Fin M → β → ℝ) (N : ℕ) (ys : ℕ → β) :
    mcSourceEntropyEst pXgivenY N ys =
      sourceEntropyBits (fun i ↦ mcSourcePriorEst pXgivenY i N ys) := rfl

/-- Pointwise evaluation of `mcSourceEntropyEst`. -/
@[simp, grind =]
theorem mcSourceEntropyEst_apply {M : ℕ} {β : Type*}
    (pXgivenY : Fin M → β → ℝ) (N : ℕ) (ys : ℕ → β) :
    mcSourceEntropyEst pXgivenY N ys =
      sourceEntropyBits (fun i ↦ mcSourcePriorEst pXgivenY i N ys) := rfl

/-- Almost-sure convergence under $P_Y^{\otimes \mathbb{N}}$ of `mcSourceEntropyEst` to
`sourceEntropyBits pX` via `Real.continuous_mul_log` (no `0 < pX i` positivity required). -/
theorem tendsto_mcSourceEntropyEst_ae {M : ℕ} {β : Type*} [MeasurableSpace β]
    (P_Y : Measure β) [IsProbabilityMeasure P_Y]
    (pX : Fin M → ℝ) (pXgivenY : Fin M → β → ℝ)
    (hpX : ∀ i : Fin M, pX i = ∫ y : β, pXgivenY i y ∂P_Y)
    (hint : ∀ i : Fin M, Integrable (pXgivenY i) P_Y) :
    ∀ᵐ ys ∂(Measure.infinitePi fun _ : ℕ ↦ P_Y),
      Tendsto (fun N : ℕ ↦ mcSourceEntropyEst pXgivenY N ys) atTop
        (𝓝 (sourceEntropyBits pX)) := by
  have hall : ∀ᵐ ys ∂(Measure.infinitePi fun _ : ℕ ↦ P_Y), ∀ i : Fin M,
      Tendsto (fun N : ℕ ↦ mcSourcePriorEst pXgivenY i N ys) atTop (𝓝 (pX i)) :=
    ae_all_iff.mpr fun i ↦ tendsto_mcSourcePriorEst_ae P_Y pX pXgivenY i (hpX i) (hint i)
  filter_upwards [hall] with ys hys
  have hterm : ∀ i : Fin M, Tendsto
      (fun N : ℕ ↦ mcSourcePriorEst pXgivenY i N ys *
        Real.logb 2 (mcSourcePriorEst pXgivenY i N ys))
      atTop (𝓝 (pX i * Real.logb 2 (pX i))) := fun i ↦ by
    have hcont := ((Real.continuous_mul_log.tendsto (pX i)).comp (hys i)).div_const (Real.log 2)
    simpa only [Function.comp_def, Real.logb, mul_div_assoc] using hcont
  simpa only [mcSourceEntropyEst_apply, sourceEntropyBits_apply] using
    (tendsto_finsetSum Finset.univ fun i _ ↦ hterm i).neg

/-- Optimal-discriminator form of `tendsto_mcSourceEntropyEst_ae` valid for all
`0 ≤ pX i * pYgivenX i y`. -/
theorem tendsto_mcSourceEntropyEst_optimalDiscriminator_ae {M : ℕ} {β : Type*} [MeasurableSpace β]
    (P_Y : Measure β) [IsProbabilityMeasure P_Y]
    (pY : β → ℝ) (pX : Fin M → ℝ) (pYgivenX pXgivenY : Fin M → β → ℝ)
    (hpX : ∀ i : Fin M, pX i = ∫ y : β, pXgivenY i y ∂P_Y)
    (hpY : ∀ y : β, 0 < pY y)
    (hjoint : ∀ (i : Fin M) (y : β), 0 ≤ pX i * pYgivenX i y)
    (hbayes : ∀ (i : Fin M) (y : β), pXgivenY i y * pY y = pX i * pYgivenX i y)
    (hint : ∀ i : Fin M, Integrable (pXgivenY i) P_Y) :
    ∀ᵐ ys ∂(Measure.infinitePi fun _ : ℕ ↦ P_Y),
      Tendsto (fun N : ℕ ↦ mcSourceEntropyEst
        (discriminatorPosterior (optimalSupervisedDiscriminator pY pX pYgivenX)) N ys)
        atTop (𝓝 (sourceEntropyBits pX)) := by
  have hsl := tendsto_mcSourceEntropyEst_ae P_Y pX pXgivenY hpX hint
  filter_upwards [hsl] with ys hys
  simpa only [mcSourceEntropyEst_apply, mcSourcePriorEst_apply,
    discriminatorPosterior_optimal_eq (hpY _) (hjoint _ _) (hbayes _ _)] using hys

/-- Automatic-integrability corollary for `mcSourceEntropyEst` on valid posteriors. -/
theorem tendsto_mcSourceEntropyEst_ae_of_isPosterior {M : ℕ} {β : Type*} [MeasurableSpace β]
    (P_Y : Measure β) [IsProbabilityMeasure P_Y]
    (pX : Fin M → ℝ) (pXgivenY : Fin M → β → ℝ)
    (hpX : ∀ i : Fin M, pX i = ∫ y : β, pXgivenY i y ∂P_Y)
    (hpXgivenY_meas : ∀ i : Fin M, Measurable (pXgivenY i))
    (hpXgivenY_nn : ∀ (i : Fin M) (y : β), 0 ≤ pXgivenY i y)
    (hpXgivenY_sum : ∀ y : β, ∑ i : Fin M, pXgivenY i y = 1) :
    ∀ᵐ ys ∂(Measure.infinitePi fun _ : ℕ ↦ P_Y),
      Tendsto (fun N : ℕ ↦ mcSourceEntropyEst pXgivenY N ys) atTop
        (𝓝 (sourceEntropyBits pX)) :=
  tendsto_mcSourceEntropyEst_ae P_Y pX pXgivenY hpX fun i ↦
    integrable_condPosterior P_Y pXgivenY hpXgivenY_meas hpXgivenY_nn hpXgivenY_sum i

end SourceEstimators

/-! ### Conditional Entropy and Normalized Mutual Information Rate Estimators (Eq. 22) -/

section RateEstimators

/-- Monte Carlo estimator of conditional entropy $H(X \mid Y)$ from `N` i.i.d. observations
(Eq. 22): $\widehat{H}^{(N)}(X \mid Y) =
-\frac{1}{N} \sum_{j=1}^N \sum_{i=1}^M P_{X|Y}(\mathbf{x}_i \mid y_j)
\log_2 P_{X|Y}(\mathbf{x}_i \mid y_j)$. -/
noncomputable def mcCondEntropyEst {M : ℕ} {β : Type*}
    (pXgivenY : Fin M → β → ℝ) (N : ℕ) (ys : ℕ → β) : ℝ :=
  -(N : ℝ)⁻¹ *
    ∑ j ∈ Finset.range N, ∑ i : Fin M, pXgivenY i (ys j) * Real.logb 2 (pXgivenY i (ys j))

/-- Definitional unfolding of `mcCondEntropyEst`. -/
theorem mcCondEntropyEst_def {M : ℕ} {β : Type*}
    (pXgivenY : Fin M → β → ℝ) (N : ℕ) (ys : ℕ → β) :
    mcCondEntropyEst pXgivenY N ys = -(N : ℝ)⁻¹ *
      ∑ j ∈ Finset.range N, ∑ i : Fin M, pXgivenY i (ys j) * Real.logb 2 (pXgivenY i (ys j)) := rfl

/-- Pointwise evaluation of `mcCondEntropyEst`. -/
@[simp, grind =]
theorem mcCondEntropyEst_apply {M : ℕ} {β : Type*}
    (pXgivenY : Fin M → β → ℝ) (N : ℕ) (ys : ℕ → β) :
    mcCondEntropyEst pXgivenY N ys = -(N : ℝ)⁻¹ *
      ∑ j ∈ Finset.range N, ∑ i : Fin M, pXgivenY i (ys j) * Real.logb 2 (pXgivenY i (ys j)) := rfl

/-- Almost-sure convergence under $P_Y^{\otimes \mathbb{N}}$ of `mcCondEntropyEst` to
`conditionalEntropyBits P_Y pXgivenY` (Eq. 22). -/
theorem tendsto_mcCondEntropyEst_ae {M : ℕ} {β : Type*} [MeasurableSpace β]
    (P_Y : Measure β) [IsProbabilityMeasure P_Y] (pXgivenY : Fin M → β → ℝ)
    (hint : Integrable (fun y : β ↦ ∑ i : Fin M, pXgivenY i y * Real.logb 2 (pXgivenY i y)) P_Y) :
    ∀ᵐ ys ∂(Measure.infinitePi fun _ : ℕ ↦ P_Y),
      Tendsto (fun N : ℕ ↦ mcCondEntropyEst pXgivenY N ys) atTop
        (𝓝 (conditionalEntropyBits P_Y pXgivenY)) := by
  have hsl := TauCeti.Probability.strong_law_ae_infinitePi P_Y hint
  filter_upwards [hsl] with ys hys
  rw [conditionalEntropyBits_def]
  refine hys.neg.congr fun N ↦ ?_
  rw [mcCondEntropyEst_apply, smul_eq_mul]; ring

/-- Optimal-discriminator form of `tendsto_mcCondEntropyEst_ae` valid for all
`0 ≤ pX i * pYgivenX i y`. -/
theorem tendsto_mcCondEntropyEst_optimalDiscriminator_ae {M : ℕ} {β : Type*} [MeasurableSpace β]
    (P_Y : Measure β) [IsProbabilityMeasure P_Y]
    (pY : β → ℝ) (pX : Fin M → ℝ) (pYgivenX pXgivenY : Fin M → β → ℝ)
    (hpY : ∀ y : β, 0 < pY y)
    (hjoint : ∀ (i : Fin M) (y : β), 0 ≤ pX i * pYgivenX i y)
    (hbayes : ∀ (i : Fin M) (y : β), pXgivenY i y * pY y = pX i * pYgivenX i y)
    (hint : Integrable (fun y : β ↦ ∑ i : Fin M, pXgivenY i y * Real.logb 2 (pXgivenY i y)) P_Y) :
    ∀ᵐ ys ∂(Measure.infinitePi fun _ : ℕ ↦ P_Y),
      Tendsto (fun N : ℕ ↦ mcCondEntropyEst
        (discriminatorPosterior (optimalSupervisedDiscriminator pY pX pYgivenX)) N ys)
        atTop (𝓝 (conditionalEntropyBits P_Y pXgivenY)) := by
  have hsl := tendsto_mcCondEntropyEst_ae P_Y pXgivenY hint
  filter_upwards [hsl] with ys hys
  simpa only [mcCondEntropyEst_apply, discriminatorPosterior_optimal_eq (hpY _) (hjoint _ _)
    (hbayes _ _)] using hys

/-- Automatic-integrability corollary for `mcCondEntropyEst` on valid posteriors. -/
theorem tendsto_mcCondEntropyEst_ae_of_isPosterior {M : ℕ} {β : Type*} [MeasurableSpace β]
    (P_Y : Measure β) [IsProbabilityMeasure P_Y] (pXgivenY : Fin M → β → ℝ)
    (hpXgivenY_meas : ∀ i : Fin M, Measurable (pXgivenY i))
    (hpXgivenY_nn : ∀ (i : Fin M) (y : β), 0 ≤ pXgivenY i y)
    (hpXgivenY_sum : ∀ y : β, ∑ i : Fin M, pXgivenY i y = 1) :
    ∀ᵐ ys ∂(Measure.infinitePi fun _ : ℕ ↦ P_Y),
      Tendsto (fun N : ℕ ↦ mcCondEntropyEst pXgivenY N ys) atTop
        (𝓝 (conditionalEntropyBits P_Y pXgivenY)) :=
  tendsto_mcCondEntropyEst_ae P_Y pXgivenY
    (integrable_condEntropyIntegrand P_Y pXgivenY hpXgivenY_meas hpXgivenY_nn hpXgivenY_sum)

/-- Plug-in Monte Carlo estimator of the normalized mutual information rate $I_n(X; Y)$:
$\widehat{I}_n^{(N)}(X; Y) = \frac{1}{n}\bigl(\widehat{H}^{(N)}(X) -
\widehat{H}^{(N)}(X \mid Y)\bigr)$. -/
noncomputable def mcNormalizedMutualInfoRateEst {M : ℕ} {β : Type*}
    (n : ℕ) (pXgivenY : Fin M → β → ℝ) (N : ℕ) (ys : ℕ → β) : ℝ :=
  (mcSourceEntropyEst pXgivenY N ys - mcCondEntropyEst pXgivenY N ys) / n

/-- Definitional unfolding of `mcNormalizedMutualInfoRateEst`. -/
theorem mcNormalizedMutualInfoRateEst_def {M : ℕ} {β : Type*}
    (n : ℕ) (pXgivenY : Fin M → β → ℝ) (N : ℕ) (ys : ℕ → β) :
    mcNormalizedMutualInfoRateEst n pXgivenY N ys =
      (mcSourceEntropyEst pXgivenY N ys - mcCondEntropyEst pXgivenY N ys) / n := rfl

/-- Pointwise evaluation of `mcNormalizedMutualInfoRateEst`. -/
@[simp, grind =]
theorem mcNormalizedMutualInfoRateEst_apply {M : ℕ} {β : Type*}
    (n : ℕ) (pXgivenY : Fin M → β → ℝ) (N : ℕ) (ys : ℕ → β) :
    mcNormalizedMutualInfoRateEst n pXgivenY N ys =
      (mcSourceEntropyEst pXgivenY N ys - mcCondEntropyEst pXgivenY N ys) / n := rfl

/-- Almost-sure convergence under $P_Y^{\otimes \mathbb{N}}$ of `mcNormalizedMutualInfoRateEst`
to `normalizedMutualInfoRate n pX P_Y pXgivenY`. -/
theorem tendsto_mcNormalizedMutualInfoRateEst_ae {M : ℕ} {β : Type*} [MeasurableSpace β]
    (n : ℕ) (P_Y : Measure β) [IsProbabilityMeasure P_Y]
    (pX : Fin M → ℝ) (pXgivenY : Fin M → β → ℝ)
    (hpX : ∀ i : Fin M, pX i = ∫ y : β, pXgivenY i y ∂P_Y)
    (hint_post : ∀ i : Fin M, Integrable (pXgivenY i) P_Y)
    (hint_ent : Integrable
      (fun y : β ↦ ∑ i : Fin M, pXgivenY i y * Real.logb 2 (pXgivenY i y)) P_Y) :
    ∀ᵐ ys ∂(Measure.infinitePi fun _ : ℕ ↦ P_Y),
      Tendsto (fun N : ℕ ↦ mcNormalizedMutualInfoRateEst n pXgivenY N ys) atTop
        (𝓝 (normalizedMutualInfoRate n pX P_Y pXgivenY)) := by
  have h1 := tendsto_mcSourceEntropyEst_ae P_Y pX pXgivenY hpX hint_post
  have h2 := tendsto_mcCondEntropyEst_ae P_Y pXgivenY hint_ent
  filter_upwards [h1, h2] with ys hys1 hys2
  simpa only [mcNormalizedMutualInfoRateEst_apply, normalizedMutualInfoRate_def] using
    (hys1.sub hys2).div_const (n : ℝ)

/-- Optimal-discriminator form of `tendsto_mcNormalizedMutualInfoRateEst_ae` valid for all
`0 ≤ pX i * pYgivenX i y`. -/
theorem tendsto_mcNormalizedMutualInfoRateEst_optimalDiscriminator_ae {M : ℕ} {β : Type*}
    [MeasurableSpace β] (n : ℕ) (P_Y : Measure β) [IsProbabilityMeasure P_Y]
    (pY : β → ℝ) (pX : Fin M → ℝ) (pYgivenX pXgivenY : Fin M → β → ℝ)
    (hpX : ∀ i : Fin M, pX i = ∫ y : β, pXgivenY i y ∂P_Y)
    (hpY : ∀ y : β, 0 < pY y)
    (hjoint : ∀ (i : Fin M) (y : β), 0 ≤ pX i * pYgivenX i y)
    (hbayes : ∀ (i : Fin M) (y : β), pXgivenY i y * pY y = pX i * pYgivenX i y)
    (hint_post : ∀ i : Fin M, Integrable (pXgivenY i) P_Y)
    (hint_ent : Integrable
      (fun y : β ↦ ∑ i : Fin M, pXgivenY i y * Real.logb 2 (pXgivenY i y)) P_Y) :
    ∀ᵐ ys ∂(Measure.infinitePi fun _ : ℕ ↦ P_Y),
      Tendsto (fun N : ℕ ↦ mcNormalizedMutualInfoRateEst n
        (discriminatorPosterior (optimalSupervisedDiscriminator pY pX pYgivenX)) N ys)
        atTop (𝓝 (normalizedMutualInfoRate n pX P_Y pXgivenY)) := by
  have hsl := tendsto_mcNormalizedMutualInfoRateEst_ae n P_Y pX pXgivenY hpX hint_post hint_ent
  filter_upwards [hsl] with ys hys
  simpa only [mcNormalizedMutualInfoRateEst_apply, mcSourceEntropyEst_apply,
    mcSourcePriorEst_apply, mcCondEntropyEst_apply,
    discriminatorPosterior_optimal_eq (hpY _) (hjoint _ _) (hbayes _ _)] using hys

/-- Automatic-integrability corollary for `mcNormalizedMutualInfoRateEst` on valid posteriors. -/
theorem tendsto_mcNormalizedMutualInfoRateEst_ae_of_isPosterior {M : ℕ} {β : Type*}
    [MeasurableSpace β] (n : ℕ) (P_Y : Measure β) [IsProbabilityMeasure P_Y]
    (pX : Fin M → ℝ) (pXgivenY : Fin M → β → ℝ)
    (hpX : ∀ i : Fin M, pX i = ∫ y : β, pXgivenY i y ∂P_Y)
    (hpXgivenY_meas : ∀ i : Fin M, Measurable (pXgivenY i))
    (hpXgivenY_nn : ∀ (i : Fin M) (y : β), 0 ≤ pXgivenY i y)
    (hpXgivenY_sum : ∀ y : β, ∑ i : Fin M, pXgivenY i y = 1) :
    ∀ᵐ ys ∂(Measure.infinitePi fun _ : ℕ ↦ P_Y),
      Tendsto (fun N : ℕ ↦ mcNormalizedMutualInfoRateEst n pXgivenY N ys) atTop
        (𝓝 (normalizedMutualInfoRate n pX P_Y pXgivenY)) :=
  tendsto_mcNormalizedMutualInfoRateEst_ae n P_Y pX pXgivenY hpX
    (fun i ↦ integrable_condPosterior P_Y pXgivenY hpXgivenY_meas hpXgivenY_nn hpXgivenY_sum i)
    (integrable_condEntropyIntegrand P_Y pXgivenY hpXgivenY_meas hpXgivenY_nn hpXgivenY_sum)

end RateEstimators

/-! ### Decoding Error Probability Estimator (Eq. 24) -/

section ErrorEstimator

/-- Monte Carlo estimator of the minimum decoding error probability $P_e$ from `N` i.i.d.
observations (Eq. 24): $\widehat{P}_e^{(N)} =
1 - \frac{1}{N} \sum_{j=1}^N \max_{i \in \{1, \dots, M\}} P_{X|Y}(\mathbf{x}_i \mid y_j)$. -/
noncomputable def mcErrorProbEst {M : ℕ} [NeZero M] {β : Type*}
    (pXgivenY : Fin M → β → ℝ) (N : ℕ) (ys : ℕ → β) : ℝ :=
  1 - (N : ℝ)⁻¹ *
    ∑ j ∈ Finset.range N, Finset.univ.sup' Finset.univ_nonempty (fun i : Fin M ↦ pXgivenY i (ys j))

/-- Definitional unfolding of `mcErrorProbEst`. -/
theorem mcErrorProbEst_def {M : ℕ} [NeZero M] {β : Type*}
    (pXgivenY : Fin M → β → ℝ) (N : ℕ) (ys : ℕ → β) :
    mcErrorProbEst pXgivenY N ys = 1 - (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N,
      Finset.univ.sup' Finset.univ_nonempty (fun i : Fin M ↦ pXgivenY i (ys j)) := rfl

/-- Pointwise evaluation of `mcErrorProbEst`. -/
@[simp, grind =]
theorem mcErrorProbEst_apply {M : ℕ} [NeZero M] {β : Type*}
    (pXgivenY : Fin M → β → ℝ) (N : ℕ) (ys : ℕ → β) :
    mcErrorProbEst pXgivenY N ys = 1 - (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N,
      Finset.univ.sup' Finset.univ_nonempty (fun i : Fin M ↦ pXgivenY i (ys j)) := rfl

/-- Almost-sure convergence under $P_Y^{\otimes \mathbb{N}}$ of `mcErrorProbEst` to the Bayes
minimum decoding error probability
$1 - \mathbb{E}_{y \sim P_Y}[\max_i P_{X|Y}(\mathbf{x}_i \mid y)]$ (Eq. 24). -/
theorem tendsto_mcErrorProbEst_ae {M : ℕ} [NeZero M] {β : Type*} [MeasurableSpace β]
    (P_Y : Measure β) [IsProbabilityMeasure P_Y] (pXgivenY : Fin M → β → ℝ)
    (hint : Integrable
      (fun y : β ↦ Finset.univ.sup' Finset.univ_nonempty (fun i : Fin M ↦ pXgivenY i y)) P_Y) :
    ∀ᵐ ys ∂(Measure.infinitePi fun _ : ℕ ↦ P_Y),
      Tendsto (fun N : ℕ ↦ mcErrorProbEst pXgivenY N ys) atTop
        (𝓝 (1 - ∫ y : β, Finset.univ.sup' Finset.univ_nonempty (fun i : Fin M ↦ pXgivenY i y)
          ∂P_Y)) := by
  have hsl := TauCeti.Probability.strong_law_ae_infinitePi P_Y hint
  filter_upwards [hsl] with ys hys
  refine (tendsto_const_nhds (x := (1 : ℝ)).sub hys).congr fun N ↦ ?_
  rw [mcErrorProbEst_apply, smul_eq_mul]

/-- Optimal-discriminator convergence of `mcErrorProbEst` to `posteriorDecodingErrorProb P_Y
pXgivenY gStar` for any MAP decoder `gStar`, valid for all `0 ≤ pX i * pYgivenX i y`. -/
theorem tendsto_mcErrorProbEst_optimalDiscriminator_ae {M : ℕ} [NeZero M] {β : Type*}
    [MeasurableSpace β] (P_Y : Measure β) [IsProbabilityMeasure P_Y]
    (pY : β → ℝ) (pX : Fin M → ℝ) (pYgivenX pXgivenY : Fin M → β → ℝ) (gStar : β → Fin M)
    (hpY : ∀ y : β, 0 < pY y)
    (hjoint : ∀ (i : Fin M) (y : β), 0 ≤ pX i * pYgivenX i y)
    (hbayes : ∀ (i : Fin M) (y : β), pXgivenY i y * pY y = pX i * pYgivenX i y)
    (hMAP : ∀ (y : β) (i : Fin M), pXgivenY i y ≤ pXgivenY (gStar y) y)
    (hint : Integrable
      (fun y : β ↦ Finset.univ.sup' Finset.univ_nonempty (fun i : Fin M ↦ pXgivenY i y)) P_Y) :
    ∀ᵐ ys ∂(Measure.infinitePi fun _ : ℕ ↦ P_Y),
      Tendsto (fun N : ℕ ↦ mcErrorProbEst
        (discriminatorPosterior (optimalSupervisedDiscriminator pY pX pYgivenX)) N ys)
        atTop (𝓝 (posteriorDecodingErrorProb P_Y pXgivenY gStar)) := by
  have heq := (posteriorDecodingErrorProb_optimal_eq P_Y pXgivenY gStar hMAP).symm
  have hsl := tendsto_mcErrorProbEst_ae P_Y pXgivenY hint
  filter_upwards [hsl] with ys hys
  simpa only [mcErrorProbEst_apply, discriminatorPosterior_optimal_eq (hpY _) (hjoint _ _)
    (hbayes _ _), heq] using hys

/-- Direct convergence of `mcErrorProbEst (discriminatorPosterior D*)` to
`posteriorDecodingErrorProb P_Y pXgivenY gMIND` for any `IsRatioSupervisedMINDDecoder`. -/
theorem tendsto_mcErrorProbEst_of_isRatioSupervisedMINDDecoder_ae {M : ℕ} [NeZero M] {β : Type*}
    [MeasurableSpace β] (P_Y : Measure β) [IsProbabilityMeasure P_Y]
    (pY : β → ℝ) (pX : Fin M → ℝ) (pYgivenX pXgivenY : Fin M → β → ℝ) (gMIND : β → Fin M)
    (hpY : ∀ y : β, 0 < pY y)
    (hjoint : ∀ (i : Fin M) (y : β), 0 ≤ pX i * pYgivenX i y)
    (hbayes : ∀ (i : Fin M) (y : β), pXgivenY i y * pY y = pX i * pYgivenX i y)
    (hMIND : IsRatioSupervisedMINDDecoder (optimalSupervisedDiscriminator pY pX pYgivenX) gMIND)
    (hint : Integrable
      (fun y : β ↦ Finset.univ.sup' Finset.univ_nonempty (fun i : Fin M ↦ pXgivenY i y)) P_Y) :
    ∀ᵐ ys ∂(Measure.infinitePi fun _ : ℕ ↦ P_Y),
      Tendsto (fun N : ℕ ↦ mcErrorProbEst
        (discriminatorPosterior (optimalSupervisedDiscriminator pY pX pYgivenX)) N ys)
        atTop (𝓝 (posteriorDecodingErrorProb P_Y pXgivenY gMIND)) := by
  have hMAP : ∀ (y : β) (i : Fin M), pXgivenY i y ≤ pXgivenY (gMIND y) y := by
    simpa [isLogMAPDecoder_iff] using (isRatioSupervisedMINDDecoder_optimal_iff_isLogMAPDecoder
      pY pX pYgivenX pXgivenY gMIND hpY hjoint hbayes).mp hMIND
  exact tendsto_mcErrorProbEst_optimalDiscriminator_ae P_Y pY pX pYgivenX pXgivenY gMIND
    hpY hjoint hbayes hMAP hint

/-- Direct convergence of `mcErrorProbEst (discriminatorPosterior D*)` to the joint-measure
`decodingErrorProb P_XY gMIND` for any measurable `IsRatioSupervisedMINDDecoder`. -/
theorem tendsto_mcErrorProbEst_decodingErrorProb_of_isRatioSupervisedMINDDecoder_ae
    {M : ℕ} [NeZero M] {β : Type*} [MeasurableSpace β]
    {μ_Y : Measure β} [SigmaFinite μ_Y] (P_Y : Measure β) [IsProbabilityMeasure P_Y]
    (P_XY : Measure (Fin M × β)) (pY : β → ℝ) (pX : Fin M → ℝ) (pYgivenX : Fin M → β → ℝ)
    {pXY : Fin M → β → ℝ} (pXgivenY : Fin M → β → ℝ) (gMIND : β → Fin M)
    (hpY_meas : Measurable pY) (hpY : ∀ y : β, 0 < pY y)
    (hPY : P_Y = μ_Y.withDensity (fun y ↦ ENNReal.ofReal (pY y)))
    (hPXY : P_XY = (Measure.count.prod μ_Y).withDensity
      (fun z : Fin M × β ↦ ENNReal.ofReal (pXY z.1 z.2)))
    (hpXgivenY_meas : ∀ i : Fin M, Measurable (pXgivenY i))
    (hpXgivenY_nn : ∀ (i : Fin M) (y : β), 0 ≤ pXgivenY i y)
    (hjoint : ∀ (i : Fin M) (y : β), 0 ≤ pX i * pYgivenX i y)
    (hbayes_xy : ∀ (i : Fin M) (y : β), pXgivenY i y * pY y = pXY i y)
    (hbayes : ∀ (i : Fin M) (y : β), pXgivenY i y * pY y = pX i * pYgivenX i y)
    (hMIND : IsRatioSupervisedMINDDecoder (optimalSupervisedDiscriminator pY pX pYgivenX) gMIND)
    (hgMIND : Measurable gMIND)
    (hint : Integrable
      (fun y : β ↦ Finset.univ.sup' Finset.univ_nonempty (fun i : Fin M ↦ pXgivenY i y)) P_Y) :
    ∀ᵐ ys ∂(Measure.infinitePi fun _ : ℕ ↦ P_Y),
      Tendsto (fun N : ℕ ↦ mcErrorProbEst
        (discriminatorPosterior (optimalSupervisedDiscriminator pY pX pYgivenX)) N ys)
        atTop (𝓝 (decodingErrorProb P_XY gMIND)) := by
  rw [decodingErrorProb_eq_posteriorDecodingErrorProb hpY_meas (fun y ↦ (hpY y).le) hPY hPXY
    hpXgivenY_meas hpXgivenY_nn hbayes_xy gMIND hgMIND]
  exact tendsto_mcErrorProbEst_of_isRatioSupervisedMINDDecoder_ae P_Y pY pX pYgivenX pXgivenY gMIND
    hpY hjoint hbayes hMIND hint

/-- Automatic-integrability corollary for `mcErrorProbEst` on valid posteriors. -/
theorem tendsto_mcErrorProbEst_ae_of_isPosterior {M : ℕ} [NeZero M] {β : Type*}
    [MeasurableSpace β] (P_Y : Measure β) [IsProbabilityMeasure P_Y]
    (pXgivenY : Fin M → β → ℝ)
    (hpXgivenY_meas : ∀ i : Fin M, Measurable (pXgivenY i))
    (hpXgivenY_nn : ∀ (i : Fin M) (y : β), 0 ≤ pXgivenY i y)
    (hpXgivenY_sum : ∀ y : β, ∑ i : Fin M, pXgivenY i y = 1) :
    ∀ᵐ ys ∂(Measure.infinitePi fun _ : ℕ ↦ P_Y),
      Tendsto (fun N : ℕ ↦ mcErrorProbEst pXgivenY N ys) atTop
        (𝓝 (1 - ∫ y : β, Finset.univ.sup' Finset.univ_nonempty (fun i : Fin M ↦ pXgivenY i y)
          ∂P_Y)) :=
  tendsto_mcErrorProbEst_ae P_Y pXgivenY
    (integrable_supPosterior P_Y pXgivenY hpXgivenY_meas hpXgivenY_nn hpXgivenY_sum)

end ErrorEstimator

end Papers.arxiv_2205_07061

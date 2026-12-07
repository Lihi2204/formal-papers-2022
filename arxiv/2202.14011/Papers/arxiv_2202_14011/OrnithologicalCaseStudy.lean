module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Måns Karlsson, Ola Hössjer, "Classification
   Under Partial Reject Options", arXiv:2202.14011v1, https://arxiv.org/abs/2202.14011. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_14011.MultiBlock
public import Papers.arxiv_2202_14011.OneBlock
public import Mathlib.Probability.Independence.InfinitePi
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Normed.Field.Basic
import TauCeti.Probability.StrongLaw

/-!
# Ornithological Case Study: MCMC Predictive Convergence and Cross-Validation

Formalization of Section 5 of Karlsson and Hössjer, *Classification Under
Partial Reject Options* (`arXiv:2202.14011v1`), covering the warbler data set parameters, tilted
posterior distributions and multivariate normal predictive densities with Monte Carlo SLLN
convergence, leave-one-out cross-validation rates, binary reward hierarchy and monotonicity/
non-monotonicity results, $a = 0$ optimality for $\tilde{R}_2$, and species weight normalizations.
Section 6 (discussion extensions and indifference-zone penalty repair) lives in
`Papers.arxiv_2202_14011.DiscussionExtensions`.

## Main declarations

* `Papers.arxiv_2202_14011.WarblerTrait`, `Papers.arxiv_2202_14011.warblerCounts`,
  `Papers.arxiv_2202_14011.warblerBlockSizes`, `Papers.arxiv_2202_14011.sum_warblerCounts`,
  `Papers.arxiv_2202_14011.sum_warblerBlockSizes`: three-dimensional trait space
  `EuclideanSpace ℝ (Fin 3)`, empirical sample counts (`409, 414, 41, 18`, total `882`), and
  three-block partition (`![2, 1, 1]`).
* `Papers.arxiv_2202_14011.posteriorNormalizer`,
  `Papers.arxiv_2202_14011.posteriorTiltedPrior`,
  `Papers.arxiv_2202_14011.integral_posteriorTiltedPrior`,
  `Papers.arxiv_2202_14011.posteriorPredictiveDensity`,
  `Papers.arxiv_2202_14011.mvnLikelihood`,
  `Papers.arxiv_2202_14011.mvnLikelihood_le_of_posDef`,
  `Papers.arxiv_2202_14011.integrable_mvnLikelihood`,
  `Papers.arxiv_2202_14011.mcPredictiveDensity`,
  `Papers.arxiv_2202_14011.tendsto_mcPredictiveDensity_ae`,
  `Papers.arxiv_2202_14011.tendsto_mcBayesPosterior_ae`: Bayesian parameter posterior, MVN
  predictive likelihood, and simultaneous a.s. Monte Carlo convergence on `Measure.infinitePi`.
* `Papers.arxiv_2202_14011.cvRewardRate`, `Papers.arxiv_2202_14011.cvNonRewardRate`,
  `Papers.arxiv_2202_14011.binaryPointReward`, `Papers.arxiv_2202_14011.binaryBlockExactReward`,
  `Papers.arxiv_2202_14011.binaryInclReward`, `Papers.arxiv_2202_14011.binaryBlockInclReward`,
  `Papers.arxiv_2202_14011.binaryReward_chain_le`,
  `Papers.arxiv_2202_14011.compositePropOptClassifier_antitone`,
  `Papers.arxiv_2202_14011.monotone_cvNonRewardRate_ratio`,
  `Papers.arxiv_2202_14011.cvBudgetCost`, `Papers.arxiv_2202_14011.cvBudgetCost_le_of_not_le`,
  `Papers.arxiv_2202_14011.oneBlock_compositePropReward_eq`,
  `Papers.arxiv_2202_14011.oneBlock_compositeClassifier_eq_mMPClassifier`,
  `Papers.arxiv_2202_14011.binaryBlockExactReward_le_zero_a`,
  `Papers.arxiv_2202_14011.cvNonRewardRate_zero_a_le`,
  `Papers.arxiv_2202_14011.warblerWeightBird`, `Papers.arxiv_2202_14011.warblerWeightSpec`,
  `Papers.arxiv_2202_14011.warblerWeightRare`: leave-one-out CV rate, binary evaluation rewards,
  monotonicity of $\tilde{R}_3, \tilde{R}_4$, $K = 1$ conformal connection, $a = 0$ optimality for
  $\tilde{R}_2$, and CV weighting schemes.
* `Papers.arxiv_2202_14011.exists_non_monotone_cvNonRewardRate_binaryPoint`,
  `Papers.arxiv_2202_14011.exists_non_monotone_cvNonRewardRate_binaryBlockExact`,
  `Papers.arxiv_2202_14011.exists_nondegenerate_cv_witness`: concrete non-monotonicity
  counterexamples for $\tilde{R}_1, \tilde{R}_2$ and full Section 5 witness.

## Source correspondence

From `Class_part_reject_6.tex`, Section 5 (lines 589--803):

* Section 5.1, Table 1: `WarblerTrait`, `warblerCounts`, `warblerBlockSizes`,
  `sum_warblerCounts`, `sum_warblerBlockSizes`.
* Section 5.2, equations (52), (53), (54):
  `posteriorNormalizer`, `posteriorTiltedPrior`, `isProbabilityMeasure_posteriorTiltedPrior`,
  `integral_posteriorTiltedPrior`, `posteriorPredictiveDensity`, `mvnLikelihood`,
  `mvnLikelihood_le_of_posDef`, `integrable_mvnLikelihood`, `mcPredictiveDensity`,
  `tendsto_mcPredictiveDensity_ae`, `tendsto_mcBayesPosterior_ae`.
* Section 5.3, equations (55), (56), (57), Table 2, equation (58): `cvRewardRate`,
  `cvNonRewardRate`, `binaryPointReward`, `binaryBlockExactReward`, `binaryInclReward`,
  `binaryBlockInclReward`, `binaryReward_chain_le`, `compositePropOptClassifier_antitone`,
  `monotone_cvNonRewardRate_ratio`, `monotone_cvNonRewardRate_ratio_binaryIncl`,
  `monotone_cvNonRewardRate_ratio_binaryBlockIncl`, `cvBudgetCost`, `le_cvBudgetCost_of_mem`,
  `oneBlock_compositePropReward_eq`, `oneBlock_compositeClassifier_eq_mMPClassifier`,
  `binaryBlockExactReward_le_zero_a`, `cvNonRewardRate_zero_a_le`, `warblerWeightBird`,
  `warblerWeightSpec`, `warblerWeightRare`, `sum_warblerWeightBird`, `sum_warblerWeightSpec`,
  `sum_warblerWeightRare`, `exists_non_monotone_cvNonRewardRate_binaryPoint`,
  `exists_non_monotone_cvNonRewardRate_binaryBlockExact`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2202_14011

/-! ### Section 5.1: Ornithological data set parameters -/

section OrnithologicalData

/-- Three-dimensional trait measurement space (`wing length`, `notch length`, `notch position`). -/
abbrev WarblerTrait : Type := EuclideanSpace ℝ (Fin 3)

/-- Sample counts `n_i` per warbler species ordered by block (`Reed warbler = 409`,
`Marsh warbler = 414`, `Blyth's reed warbler = 41`, `Paddyfield warbler = 18`). -/
def warblerCounts : Fin 4 → ℕ
  | 0 => 409
  | 1 => 414
  | 2 => 41
  | 3 => 18

lemma warblerCounts_def : warblerCounts = ![409, 414, 41, 18] := by
  ext i
  fin_cases i <;> rfl

/-- Three-block partition sizes `![2, 1, 1]` grouping the two common breeders together and placing
`Blyth's reed warbler` and `Paddyfield warbler` in singleton blocks. -/
@[expose] def warblerBlockSizes : Fin 3 → ℕ
  | 0 => 2
  | 1 => 1
  | 2 => 1

lemma warblerBlockSizes_def : warblerBlockSizes = ![2, 1, 1] := by
  ext k
  fin_cases k <;> rfl

lemma sum_warblerCounts : ∑ i : Fin 4, warblerCounts i = 882 := by
  rw [Fin.sum_univ_four]
  rfl

lemma sum_warblerBlockSizes : ∑ k : Fin 3, warblerBlockSizes k = 4 := by
  rw [Fin.sum_univ_three]
  rfl

end OrnithologicalData

/-! ### Section 5.2: Posterior predictive model and Monte Carlo convergence -/

section PosteriorPredictive

/-- Unnormalized marginal data likelihood $P(\mathcal{D}_i) = \int P(\theta) f(\mathcal{D}_i;
\theta)\,d\theta$ for a single taxon under prior measure $\mu_0$. -/
noncomputable def posteriorNormalizer {Θ : Type*} [MeasurableSpace Θ] (μ₀ : Measure Θ)
    (likData : Θ → ℝ) : ℝ :=
  ∫ θ, likData θ ∂μ₀

lemma posteriorNormalizer_def {Θ : Type*} [MeasurableSpace Θ] (μ₀ : Measure Θ)
    (likData : Θ → ℝ) :
    posteriorNormalizer μ₀ likData = ∫ θ, likData θ ∂μ₀ := by rfl

/-- Normalized parameter posterior measure $P(\theta_i \mid \mathcal{D}_i)$ formed by tilting
prior `μ₀` by nonnegative likelihood `likData` and normalizing by `∫ likData dμ₀`. -/
noncomputable def posteriorTiltedPrior {Θ : Type*} [MeasurableSpace Θ] (μ₀ : Measure Θ)
    (likData : Θ → ℝ) : Measure Θ :=
  (μ₀.withDensity fun θ ↦ ENNReal.ofReal (likData θ / posteriorNormalizer μ₀ likData))

lemma posteriorTiltedPrior_def {Θ : Type*} [MeasurableSpace Θ] (μ₀ : Measure Θ)
    (likData : Θ → ℝ) :
    posteriorTiltedPrior μ₀ likData =
      μ₀.withDensity fun θ ↦ ENNReal.ofReal (likData θ / posteriorNormalizer μ₀ likData) := by rfl

lemma isProbabilityMeasure_posteriorTiltedPrior {Θ : Type*} [MeasurableSpace Θ]
    (μ₀ : Measure Θ) {likData : Θ → ℝ}
    (hnonneg : ∀ θ, 0 ≤ likData θ) (hint : Integrable likData μ₀)
    (hZ : 0 < posteriorNormalizer μ₀ likData) :
    IsProbabilityMeasure (posteriorTiltedPrior μ₀ likData) := by
  constructor
  rw [posteriorTiltedPrior, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hint.div_const _)
      (ae_of_all _ fun θ ↦ div_nonneg (hnonneg θ) hZ.le),
    integral_div, ← posteriorNormalizer_def, div_self hZ.ne', ENNReal.ofReal_one]

/-- Exact density integration formula against `posteriorTiltedPrior`:
$\int g(\theta)\,dP(\theta \mid \mathcal{D}) = P(\mathcal{D})^{-1} \int g(\theta)
f(\mathcal{D}; \theta)\,d\mu_0(\theta)$. -/
theorem integral_posteriorTiltedPrior {Θ : Type*} [MeasurableSpace Θ] (μ₀ : Measure Θ)
    {likData g : Θ → ℝ} (hmeas : Measurable likData) (hnonneg : ∀ θ, 0 ≤ likData θ)
    (hZ : 0 ≤ posteriorNormalizer μ₀ likData) :
    ∫ θ, g θ ∂posteriorTiltedPrior μ₀ likData =
      ∫ θ, (likData θ / posteriorNormalizer μ₀ likData) * g θ ∂μ₀ := by
  let w : Θ → ℝ≥0 := fun θ ↦ (likData θ / posteriorNormalizer μ₀ likData).toNNReal
  have hw_meas : Measurable w := (hmeas.div_const _).real_toNNReal
  have hwith : (fun θ ↦ ENNReal.ofReal (likData θ / posteriorNormalizer μ₀ likData)) =
      fun θ ↦ (w θ : ℝ≥0∞) := by
    ext θ
    rw [ENNReal.ofReal_eq_coe_nnreal (div_nonneg (hnonneg θ) hZ)]
    simp only [w, Real.toNNReal_of_nonneg (div_nonneg (hnonneg θ) hZ)]
  rw [posteriorTiltedPrior, hwith, integral_withDensity_eq_integral_smul hw_meas]
  refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
  simp only [w, NNReal.smul_def, smul_eq_mul,
    Real.coe_toNNReal _ (div_nonneg (hnonneg θ) hZ)]

/-- Posterior predictive density $f_i(z) = \int f(z; \theta) \, dP(\theta \mid \mathcal{D}_i)$
obtained by averaging the likelihood over the posterior parameter law `Q`. -/
noncomputable def posteriorPredictiveDensity {Θ Z : Type*} [MeasurableSpace Θ]
    (Q : Measure Θ) (f : Z → Θ → ℝ) (z : Z) : ℝ :=
  ∫ θ, f z θ ∂Q

lemma posteriorPredictiveDensity_def {Θ Z : Type*} [MeasurableSpace Θ]
    (Q : Measure Θ) (f : Z → Θ → ℝ) :
    posteriorPredictiveDensity Q f = fun z ↦ ∫ θ, f z θ ∂Q := by rfl

@[simp, grind =]
lemma posteriorPredictiveDensity_apply {Θ Z : Type*} [MeasurableSpace Θ]
    (Q : Measure Θ) (f : Z → Θ → ℝ) (z : Z) :
    posteriorPredictiveDensity Q f z = ∫ θ, f z θ ∂Q := by rfl

/-- Multivariate normal observation likelihood $f(z; (\mu, \Sigma))$ on `EuclideanSpace ℝ (Fin d)`
using `TauCeti.Probability.multivariateGaussianPDFReal`. -/
noncomputable def mvnLikelihood (d : ℕ) (z : EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal θ.1 θ.2 z

lemma mvnLikelihood_def (d : ℕ) (z : EuclideanSpace ℝ (Fin d)) :
    mvnLikelihood d z = fun θ ↦ TauCeti.Probability.multivariateGaussianPDFReal θ.1 θ.2 z := by rfl

lemma mvnLikelihood_nonneg (d : ℕ) (z : EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ mvnLikelihood d z θ :=
  TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _

/-- Pointwise upper bound on the MVN likelihood when the covariance matrix `θ.2` is positive
definite: $f(z; (\mu, \Sigma)) \le (2\pi)^{-d/2} (\det \Sigma)^{-1/2}$. -/
theorem mvnLikelihood_le_of_posDef {d : ℕ} (z : EuclideanSpace ℝ (Fin d))
    {θ : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ} (hS : θ.2.PosDef) :
    mvnLikelihood d z θ ≤ (2 * π) ^ (-(d : ℝ) / 2) * θ.2.det ^ (-(1 : ℝ) / 2) := by
  rw [mvnLikelihood, TauCeti.Probability.multivariateGaussianPDFReal_def, Fintype.card_fin]
  have hpos : (Matrix.toEuclideanLin θ.2⁻¹).IsPositive :=
    Matrix.isPositive_toEuclideanLin_iff.mpr hS.inv.posSemidef
  have hquad : 0 ≤ ⟪z - θ.1, θ.2⁻¹.toEuclideanLin (z - θ.1)⟫ := by
    simpa [real_inner_comm] using hpos.re_inner_nonneg_left (z - θ.1)
  have hexp : Real.exp (-⟪z - θ.1, θ.2⁻¹.toEuclideanLin (z - θ.1)⟫ / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  have hdet : 0 < θ.2.det := hS.det_pos
  have hc : 0 ≤ (2 * π) ^ (-(d : ℝ) / 2) * θ.2.det ^ (-(1 : ℝ) / 2) := by positivity
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp hc

/-- Integrability of `mvnLikelihood d z` against any probability posterior `Q` whenever
`θ ↦ (2π)^{-d/2} (det Σ)^{-1/2}` is `Q`-integrable and `θ.2.PosDef` holds `Q`-almost
everywhere. -/
theorem integrable_mvnLikelihood {d : ℕ} [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    [MeasurableSpace (Matrix (Fin d) (Fin d) ℝ)]
    (Q : Measure (EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ))
    (z : EuclideanSpace ℝ (Fin d))
    (hmeas : AEStronglyMeasurable (mvnLikelihood d z) Q)
    (hposdef : ∀ᵐ θ ∂Q, θ.2.PosDef)
    (hint_det : Integrable (fun θ : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ ↦
      (2 * π) ^ (-(d : ℝ) / 2) * θ.2.det ^ (-(1 : ℝ) / 2)) Q) :
    Integrable (mvnLikelihood d z) Q := by
  refine hint_det.mono' hmeas ?_
  filter_upwards [hposdef] with θ hS
  rw [Real.norm_of_nonneg (mvnLikelihood_nonneg d z θ)]
  exact mvnLikelihood_le_of_posDef z hS

/-- Monte Carlo posterior predictive approximation
$\hat{f}_i(z) = L^{-1} \sum_{l=0}^{L-1} f_i(z; \theta_{il})$. -/
noncomputable def mcPredictiveDensity {Θ Z : Type*} (f : Z → Θ → ℝ)
    (z : Z) (L : ℕ) (sample : ℕ → Θ) : ℝ :=
  (L : ℝ)⁻¹ * ∑ l ∈ Finset.range L, f z (sample l)

lemma mcPredictiveDensity_def {Θ Z : Type*} (f : Z → Θ → ℝ) (z : Z) (L : ℕ) (sample : ℕ → Θ) :
    mcPredictiveDensity f z L sample = (L : ℝ)⁻¹ * ∑ l ∈ Finset.range L, f z (sample l) := by rfl

lemma mcPredictiveDensity_nonneg {Θ Z : Type*} {f : Z → Θ → ℝ} {z : Z}
    (hf : ∀ θ, 0 ≤ f z θ) (L : ℕ) (sample : ℕ → Θ) :
    0 ≤ mcPredictiveDensity f z L sample := by
  rw [mcPredictiveDensity_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg L))
    (Finset.sum_nonneg fun _ _ ↦ hf _)

private lemma tendsto_finset_sum_seq {ι α M : Type*} [TopologicalSpace M] [AddCommMonoid M]
    [ContinuousAdd M] (s : Finset ι) {f : ι → α → M} {g : ι → M} {l : Filter α}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Simultaneous strong law across all $N$ taxa on the canonical i.i.d. draw measure
`Measure.infinitePi (fun _ ↦ Measure.pi Q)`: almost surely, every taxon's Monte Carlo predictive
density `mcPredictiveDensity (f i) z L (fun l ↦ ω l i)` converges to
`posteriorPredictiveDensity (Q i) (f i) z` as $L \to \infty$. -/
theorem tendsto_mcPredictiveDensity_ae {N : ℕ} {Θ : Fin N → Type*}
    [∀ i, MeasurableSpace (Θ i)] {Z : Type*} (Q : (i : Fin N) → Measure (Θ i))
    [∀ i, IsProbabilityMeasure (Q i)] (f : (i : Fin N) → Z → Θ i → ℝ) (z : Z)
    (hint : ∀ i, Integrable (f i z) (Q i)) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ Measure.pi Q), ∀ i : Fin N,
      Tendsto (fun L ↦ mcPredictiveDensity (f i) z L (fun l ↦ ω l i)) atTop
        (𝓝 (posteriorPredictiveDensity (Q i) (f i) z)) := by
  rw [ae_all_iff]
  intro i
  let eval_i : ((j : Fin N) → Θ j) → Θ i := Function.eval i
  have heval_mp : MeasurePreserving eval_i (Measure.pi Q) (Q i) :=
    measurePreserving_eval Q i
  have hint_prod : Integrable (fun x : (j : Fin N) → Θ j ↦ f i z (eval_i x)) (Measure.pi Q) :=
    (heval_mp.integrable_comp (hint i).1).mpr (hint i)
  have hsl := TauCeti.Probability.strong_law_ae_infinitePi (Measure.pi Q) hint_prod
  have hint_eq : (∫ x : (j : Fin N) → Θ j, f i z (eval_i x) ∂Measure.pi Q) =
      posteriorPredictiveDensity (Q i) (f i) z := by
    rw [posteriorPredictiveDensity_apply, ← heval_mp.map_eq,
      integral_map (measurable_pi_apply i).aemeasurable (by rw [heval_mp.map_eq]; exact (hint i).1)]
  filter_upwards [hsl] with ω hω
  simpa only [mcPredictiveDensity_def, smul_eq_mul, hint_eq] using hω

/-- Plug-in Bayes posterior convergence: whenever `bayesMarginalDensity` of the exact posterior
predictive densities is nonzero at $z$, the MC plug-in posterior probabilities converge a.s.
as $L \to \infty$ to the exact posterior predictive Bayes probabilities across all $N$ taxa
simultaneously. -/
theorem tendsto_mcBayesPosterior_ae {N : ℕ} {Θ : Fin N → Type*}
    [∀ i, MeasurableSpace (Θ i)] {Z : Type*} (prior : Fin N → ℝ)
    (Q : (i : Fin N) → Measure (Θ i)) [∀ i, IsProbabilityMeasure (Q i)]
    (f : (i : Fin N) → Z → Θ i → ℝ) (z : Z)
    (hint : ∀ i, Integrable (f i z) (Q i))
    (hmarg : ProbabilityTheory.bayesMarginalDensity prior
      (fun i _ ↦ posteriorPredictiveDensity (Q i) (f i) z) z ≠ 0) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ Measure.pi Q), ∀ i : Fin N,
      Tendsto
        (fun L ↦ ProbabilityTheory.bayesPosterior prior
          (fun j _ ↦ mcPredictiveDensity (f j) z L (fun l ↦ ω l j)) i z)
        atTop
        (𝓝 (ProbabilityTheory.bayesPosterior prior
          (fun j _ ↦ posteriorPredictiveDensity (Q j) (f j) z) i z)) := by
  filter_upwards [tendsto_mcPredictiveDensity_ae Q f z hint] with ω hω
  have hnum : ∀ j : Fin N, Tendsto
      (fun L ↦ ProbabilityTheory.bayesDiscriminant prior
        (fun k _ ↦ mcPredictiveDensity (f k) z L (fun l ↦ ω l k)) j z)
      atTop
      (𝓝 (ProbabilityTheory.bayesDiscriminant prior
        (fun k _ ↦ posteriorPredictiveDensity (Q k) (f k) z) j z)) := fun j ↦ by
    simpa only [ProbabilityTheory.bayesDiscriminant_apply] using (hω j).const_mul (prior j)
  have hden : Tendsto
      (fun L ↦ ProbabilityTheory.bayesMarginalDensity prior
        (fun k _ ↦ mcPredictiveDensity (f k) z L (fun l ↦ ω l k)) z)
      atTop
      (𝓝 (ProbabilityTheory.bayesMarginalDensity prior
        (fun k _ ↦ posteriorPredictiveDensity (Q k) (f k) z) z)) := by
    simp_rw [ProbabilityTheory.bayesMarginalDensity_apply]
    exact tendsto_finset_sum_seq Finset.univ fun j _ ↦ hnum j
  intro i
  simp_rw [ProbabilityTheory.bayesPosterior_apply]
  exact (hnum i).div hden hmarg

end PosteriorPredictive

/-! ### Section 5.3: Cross-validation rate, binary rewards, monotonicity, and weights -/

section CrossValidation

/-- Weighted leave-one-out cross-validation reward rate
$R^{\mathrm{cv}}(\tilde{R}, \hat{I}) = \sum_{i=1}^N (w_i / n_i) \sum_{j=1}^{n_i}
\tilde{R}(\hat{I}_{(-i,j)}(z_{ij}), i)$, using leave-one-out posterior vectors `pLOO i j`. -/
noncomputable def cvRewardRate {N : ℕ} (n : Fin N → ℕ) (w : Fin N → ℝ)
    (Rtilde : Finset (Fin N) → Fin N → ℝ)
    (classifier : (Fin N → ℝ) → Finset (Fin N))
    (pLOO : (i : Fin N) → Fin (n i) → (Fin N → ℝ)) : ℝ :=
  ∑ i : Fin N, (w i / (n i : ℝ)) * ∑ j : Fin (n i), Rtilde (classifier (pLOO i j)) i

lemma cvRewardRate_def {N : ℕ} (n : Fin N → ℕ) (w : Fin N → ℝ)
    (Rtilde : Finset (Fin N) → Fin N → ℝ)
    (classifier : (Fin N → ℝ) → Finset (Fin N))
    (pLOO : (i : Fin N) → Fin (n i) → (Fin N → ℝ)) :
    cvRewardRate n w Rtilde classifier pLOO =
      ∑ i : Fin N, (w i / (n i : ℝ)) * ∑ j : Fin (n i), Rtilde (classifier (pLOO i j)) i := by rfl

/-- Cross-validation non-reward rate $1 - R^{\mathrm{cv}}(\tilde{R}, \hat{I})$. -/
noncomputable def cvNonRewardRate {N : ℕ} (n : Fin N → ℕ) (w : Fin N → ℝ)
    (Rtilde : Finset (Fin N) → Fin N → ℝ)
    (classifier : (Fin N → ℝ) → Finset (Fin N))
    (pLOO : (i : Fin N) → Fin (n i) → (Fin N → ℝ)) : ℝ :=
  1 - cvRewardRate n w Rtilde classifier pLOO

lemma cvNonRewardRate_def {N : ℕ} (n : Fin N → ℕ) (w : Fin N → ℝ)
    (Rtilde : Finset (Fin N) → Fin N → ℝ)
    (classifier : (Fin N → ℝ) → Finset (Fin N))
    (pLOO : (i : Fin N) → Fin (n i) → (Fin N → ℝ)) :
    cvNonRewardRate n w Rtilde classifier pLOO =
      1 - cvRewardRate n w Rtilde classifier pLOO := by rfl

lemma cvNonRewardRate_le_cvNonRewardRate_of_reward_le {N : ℕ} {n : Fin N → ℕ} {w : Fin N → ℝ}
    (hw : ∀ i, 0 ≤ w i) (Rtilde : Finset (Fin N) → Fin N → ℝ)
    (C₁ C₂ : (Fin N → ℝ) → Finset (Fin N))
    (pLOO : (i : Fin N) → Fin (n i) → (Fin N → ℝ))
    (hpt : ∀ i (j : Fin (n i)), Rtilde (C₁ (pLOO i j)) i ≤ Rtilde (C₂ (pLOO i j)) i) :
    cvNonRewardRate n w Rtilde C₂ pLOO ≤ cvNonRewardRate n w Rtilde C₁ pLOO := by
  rw [cvNonRewardRate_def, cvNonRewardRate_def, sub_le_sub_iff_left, cvRewardRate_def,
    cvRewardRate_def]
  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun j _ ↦ hpt i j) (div_nonneg (hw i) (Nat.cast_nonneg _))

/-- $\tilde{R}_1(\mathcal{I}, i) = 1(\mathcal{I} = \{i\})$ (correct point classification). -/
def binaryPointReward {κ : Type*} [DecidableEq κ] (I : Finset κ) (i : κ) : ℝ :=
  if I = {i} then 1 else 0

/-- $\tilde{R}_2(\mathcal{I}, i) = 1(i \in \mathcal{I} \wedge \mathcal{I} \subseteq
\mathcal{N}_{k(i)})$ (correct category included and no wrong-block categories). -/
def binaryBlockExactReward {K : ℕ} {κ : Type*} [DecidableEq κ] (blockOf : κ → Fin K)
    (I : Finset κ) (i : κ) : ℝ :=
  if i ∈ I ∧ ∀ j ∈ I, blockOf j = blockOf i then 1 else 0

/-- $\tilde{R}_3(\mathcal{I}, i) = 1(i \in \mathcal{I})$ (correct category included). -/
def binaryInclReward {κ : Type*} [DecidableEq κ] (I : Finset κ) (i : κ) : ℝ :=
  if i ∈ I then 1 else 0

/-- $\tilde{R}_4(\mathcal{I}, i) = 1(\mathcal{I} \cap \mathcal{N}_{k(i)} \ne \emptyset)$
(some category from the correct block included). -/
def binaryBlockInclReward {K : ℕ} {κ : Type*} (blockOf : κ → Fin K)
    (I : Finset κ) (i : κ) : ℝ :=
  if ∃ j ∈ I, blockOf j = blockOf i then 1 else 0

@[simp, grind =]
lemma binaryPointReward_apply {κ : Type*} [DecidableEq κ] (I : Finset κ) (i : κ) :
    binaryPointReward I i = if I = {i} then 1 else 0 := by rfl

@[simp, grind =]
lemma binaryBlockExactReward_apply {K : ℕ} {κ : Type*} [DecidableEq κ] (blockOf : κ → Fin K)
    (I : Finset κ) (i : κ) :
    binaryBlockExactReward blockOf I i =
      if i ∈ I ∧ ∀ j ∈ I, blockOf j = blockOf i then 1 else 0 := by rfl

@[simp, grind =]
lemma binaryInclReward_apply {κ : Type*} [DecidableEq κ] (I : Finset κ) (i : κ) :
    binaryInclReward I i = if i ∈ I then 1 else 0 := by rfl

@[simp, grind =]
lemma binaryBlockInclReward_apply {K : ℕ} {κ : Type*} (blockOf : κ → Fin K)
    (I : Finset κ) (i : κ) :
    binaryBlockInclReward blockOf I i = if ∃ j ∈ I, blockOf j = blockOf i then 1 else 0 := by rfl

lemma binaryBlockExactReward_eq_one_iff {K : ℕ} {κ : Type*} [DecidableEq κ] (blockOf : κ → Fin K)
    (I : Finset κ) (i : κ) :
    binaryBlockExactReward blockOf I i = 1 ↔ i ∈ I ∧ ∀ j ∈ I, blockOf j = blockOf i := by
  rw [binaryBlockExactReward_apply]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by norm_num) h

lemma binaryBlockExactReward_eq_zero_iff {K : ℕ} {κ : Type*} [DecidableEq κ] (blockOf : κ → Fin K)
    (I : Finset κ) (i : κ) :
    binaryBlockExactReward blockOf I i = 0 ↔ ¬ (i ∈ I ∧ ∀ j ∈ I, blockOf j = blockOf i) := by
  rw [binaryBlockExactReward_apply]
  split_ifs with h
  · exact iff_of_false (by norm_num) (not_not.mpr h)
  · exact iff_of_true rfl h

lemma binaryInclReward_eq_one_iff {κ : Type*} [DecidableEq κ] (I : Finset κ) (i : κ) :
    binaryInclReward I i = 1 ↔ i ∈ I := by
  rw [binaryInclReward_apply]; split_ifs with h <;> simp [h]

lemma binaryInclReward_eq_zero_iff {κ : Type*} [DecidableEq κ] (I : Finset κ) (i : κ) :
    binaryInclReward I i = 0 ↔ i ∉ I := by
  rw [binaryInclReward_apply]; split_ifs with h <;> simp [h]

lemma binaryBlockInclReward_eq_one_iff {K : ℕ} {κ : Type*} (blockOf : κ → Fin K)
    (I : Finset κ) (i : κ) :
    binaryBlockInclReward blockOf I i = 1 ↔ ∃ j ∈ I, blockOf j = blockOf i := by
  rw [binaryBlockInclReward_apply]; split_ifs with h <;> simp [h]

lemma binaryBlockInclReward_eq_zero_iff {K : ℕ} {κ : Type*} (blockOf : κ → Fin K)
    (I : Finset κ) (i : κ) :
    binaryBlockInclReward blockOf I i = 0 ↔ ¬ ∃ j ∈ I, blockOf j = blockOf i := by
  rw [binaryBlockInclReward_apply]; split_ifs with h <;> simp [h]

/-- Monotone chain of binary rewards:
$\tilde{R}_1(\mathcal{I}, i) \le \tilde{R}_2(\mathcal{I}, i) \le \tilde{R}_3(\mathcal{I}, i)
\le \tilde{R}_4(\mathcal{I}, i)$. -/
theorem binaryReward_chain_le {K : ℕ} {κ : Type*} [DecidableEq κ] (blockOf : κ → Fin K)
    (I : Finset κ) (i : κ) :
    binaryPointReward I i ≤ binaryBlockExactReward blockOf I i ∧
      binaryBlockExactReward blockOf I i ≤ binaryInclReward I i ∧
      binaryInclReward I i ≤ binaryBlockInclReward blockOf I i := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [binaryPointReward_apply, binaryBlockExactReward_apply]
    split_ifs with h1 h2
    · exact le_rfl
    · subst h1
      exact absurd ⟨Finset.mem_singleton_self i, fun j hj ↦ by
        rw [Finset.mem_singleton.mp hj]⟩ h2
    · norm_num
    · exact le_rfl
  · simp only [binaryBlockExactReward_apply, binaryInclReward_apply]
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd h1.1 h2
    · norm_num
    · exact le_rfl
  · simp only [binaryInclReward_apply, binaryBlockInclReward_apply]
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd ⟨i, h1, rfl⟩ h2
    · norm_num
    · exact le_rfl

/-- Subset monotonicity of $\tilde{R}_3$: `I ⊆ J → binaryInclReward I i ≤ binaryInclReward J i`. -/
lemma binaryInclReward_mono {κ : Type*} [DecidableEq κ] {I J : Finset κ} (hIJ : I ⊆ J)
    (i : κ) :
    binaryInclReward I i ≤ binaryInclReward J i := by
  rw [binaryInclReward_apply, binaryInclReward_apply]
  split_ifs with hI hJ <;> [exact le_rfl; exact absurd (hIJ hI) hJ; norm_num; exact le_rfl]

/-- Subset monotonicity of $\tilde{R}_4$:
`I ⊆ J → binaryBlockInclReward blockOf I i ≤ binaryBlockInclReward blockOf J i`. -/
lemma binaryBlockInclReward_mono {K : ℕ} {κ : Type*} (blockOf : κ → Fin K)
    {I J : Finset κ} (hIJ : I ⊆ J) (i : κ) :
    binaryBlockInclReward blockOf I i ≤ binaryBlockInclReward blockOf J i := by
  rw [binaryBlockInclReward_apply, binaryBlockInclReward_apply]
  split_ifs with hI hJ
  · exact le_rfl
  · obtain ⟨j, hj, hblk⟩ := hI; exact absurd ⟨j, hIJ hj, hblk⟩ hJ
  · norm_num
  · exact le_rfl

/-- Antitonicity of the optimal composite proportion-based classifier $\hat{I}_{(a, b)}$ with
respect to `(a, b)`: increasing `a` and `b` shrinks the classified set whenever `p` is a valid
probability distribution (`0 ≤ p` and `∑ p = 1`). -/
theorem compositePropOptClassifier_antitone {K : ℕ} (blockSizes : Fin K → ℕ)
    {p : Fin (∑ k : Fin K, blockSizes k) → ℝ} (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    compositeClassifier blockSizes p (compositePropOptCount blockSizes p a₂ b₂) ⊆
      compositeClassifier blockSizes p (compositePropOptCount blockSizes p a₁ b₁) := by
  intro i hi
  rw [mem_compositeClassifier_iff] at hi ⊢
  refine lt_of_lt_of_le hi ?_
  set k := (finSigmaFinEquiv.symm i).1
  have hP0 : 0 ≤ blockProb blockSizes p k := blockProb_nonneg hp k
  have hP1 : 0 ≤ 1 - blockProb blockSizes p k := by
    have hle : blockProb blockSizes p k ≤ ∑ j : Fin K, blockProb blockSizes p j :=
      Finset.single_le_sum (fun j _ ↦ blockProb_nonneg hp j) (Finset.mem_univ k)
    rw [sum_blockProb_eq_sum, hsum] at hle
    linarith
  rw [compositePropOptCount_apply, compositePropOptCount_apply]
  refine max_le_max ?_ ?_
  · split_ifs with hk h2 h1
    · exact le_rfl
    · exact absurd (le_trans (mul_le_mul_of_nonneg_left hb hP1) h2) h1
    · exact Nat.zero_le _
    · exact le_rfl
    · exact le_rfl
  · refine Finset.sup_le fun t ht ↦ Finset.le_sup (f := fun s : Fin (blockSizes k) ↦ (s : ℕ) + 1) ?_
    rw [Finset.mem_filter] at ht ⊢
    exact ⟨Finset.mem_univ _, ht.2.1, (add_le_add (mul_le_mul_of_nonneg_left ha hP0)
      (mul_le_mul_of_nonneg_left hb hP1)).trans ht.2.2⟩

/-- Monotonicity of the cross-validation non-reward rate
$b \mapsto 1 - R_{\varepsilon b, b}^{\mathrm{cv}}$ along any ray $a = \varepsilon b$
($\varepsilon \ge 0$) when $\tilde{R}$ is subset-monotone (in particular for $\tilde{R}_3$ and
$\tilde{R}_4$). -/
theorem monotone_cvNonRewardRate_ratio {K : ℕ} (blockSizes : Fin K → ℕ)
    (n : Fin (∑ k : Fin K, blockSizes k) → ℕ) (w : Fin (∑ k : Fin K, blockSizes k) → ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (Rtilde : Finset (Fin (∑ k : Fin K, blockSizes k)) → Fin (∑ k : Fin K, blockSizes k) → ℝ)
    (hR_mono : ∀ i {I J}, I ⊆ J → Rtilde I i ≤ Rtilde J i)
    (pLOO : (i : Fin (∑ k : Fin K, blockSizes k)) → Fin (n i) →
      (Fin (∑ k : Fin K, blockSizes k) → ℝ))
    (hp : ∀ i j x, 0 ≤ pLOO i j x) (hsum : ∀ i j, ∑ x, pLOO i j x = 1)
    {ε : ℝ} (hε : 0 ≤ ε) :
    Monotone (fun b ↦ cvNonRewardRate n w Rtilde
      (fun p ↦ compositeClassifier blockSizes p (compositePropOptCount blockSizes p (ε * b) b))
      pLOO) := fun _ _ hb ↦
  cvNonRewardRate_le_cvNonRewardRate_of_reward_le hw Rtilde _ _ pLOO fun i j ↦
    hR_mono i (compositePropOptClassifier_antitone blockSizes (hp i j) (hsum i j)
      (mul_le_mul_of_nonneg_left hb hε) hb)

/-- Specialized monotonicity of $b \mapsto 1 - R_{\varepsilon b, b}^{\mathrm{cv}}(\tilde{R}_3)$ for
$\varepsilon \ge 0$. -/
theorem monotone_cvNonRewardRate_ratio_binaryIncl {K : ℕ} (blockSizes : Fin K → ℕ)
    (n : Fin (∑ k : Fin K, blockSizes k) → ℕ) (w : Fin (∑ k : Fin K, blockSizes k) → ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (pLOO : (i : Fin (∑ k : Fin K, blockSizes k)) → Fin (n i) →
      (Fin (∑ k : Fin K, blockSizes k) → ℝ))
    (hp : ∀ i j x, 0 ≤ pLOO i j x) (hsum : ∀ i j, ∑ x, pLOO i j x = 1)
    {ε : ℝ} (hε : 0 ≤ ε) :
    Monotone (fun b ↦ cvNonRewardRate n w binaryInclReward
      (fun p ↦ compositeClassifier blockSizes p (compositePropOptCount blockSizes p (ε * b) b))
      pLOO) :=
  monotone_cvNonRewardRate_ratio blockSizes n w hw binaryInclReward
    (fun i _ _ h ↦ binaryInclReward_mono h i) pLOO hp hsum hε

/-- Specialized monotonicity of $b \mapsto 1 - R_{\varepsilon b, b}^{\mathrm{cv}}(\tilde{R}_4)$ for
$\varepsilon \ge 0$. -/
theorem monotone_cvNonRewardRate_ratio_binaryBlockIncl {K : ℕ} (blockSizes : Fin K → ℕ)
    (n : Fin (∑ k : Fin K, blockSizes k) → ℕ) (w : Fin (∑ k : Fin K, blockSizes k) → ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (pLOO : (i : Fin (∑ k : Fin K, blockSizes k)) → Fin (n i) →
      (Fin (∑ k : Fin K, blockSizes k) → ℝ))
    (hp : ∀ i j x, 0 ≤ pLOO i j x) (hsum : ∀ i j, ∑ x, pLOO i j x = 1)
    {ε : ℝ} (hε : 0 ≤ ε) :
    Monotone (fun b ↦ cvNonRewardRate n w (binaryBlockInclReward (adjacentBlockOf blockSizes))
      (fun p ↦ compositeClassifier blockSizes p (compositePropOptCount blockSizes p (ε * b) b))
      pLOO) :=
  monotone_cvNonRewardRate_ratio blockSizes n w hw
    (binaryBlockInclReward (adjacentBlockOf blockSizes))
    (fun i _ _ h ↦ binaryBlockInclReward_mono _ h i) pLOO hp hsum hε

/-- Cross-validated budget cost $b_{\varepsilon\delta} = \sup \{b \ge 0 \mid
1 - R_{\varepsilon b, b}^{\mathrm{cv}} \le \delta\}$. -/
noncomputable def cvBudgetCost {N : ℕ} (n : Fin N → ℕ) (w : Fin N → ℝ)
    (Rtilde : Finset (Fin N) → Fin N → ℝ)
    (classifier : ℝ → (Fin N → ℝ) → Finset (Fin N))
    (pLOO : (i : Fin N) → Fin (n i) → (Fin N → ℝ)) (δ : ℝ) : ℝ :=
  sSup {b : ℝ | 0 ≤ b ∧ cvNonRewardRate n w Rtilde (classifier b) pLOO ≤ δ}

@[grind =]
lemma cvBudgetCost_apply {N : ℕ} (n : Fin N → ℕ) (w : Fin N → ℝ)
    (Rtilde : Finset (Fin N) → Fin N → ℝ) (classifier : ℝ → (Fin N → ℝ) → Finset (Fin N))
    (pLOO : (i : Fin N) → Fin (n i) → (Fin N → ℝ)) (δ : ℝ) :
    cvBudgetCost n w Rtilde classifier pLOO δ =
      sSup {b : ℝ | 0 ≤ b ∧ cvNonRewardRate n w Rtilde (classifier b) pLOO ≤ δ} := by rfl

/-- Budget-cost monotonicity guarantee: any `b ≥ 0` satisfying the budget constraint is at most
`cvBudgetCost` (when bounded above), and any `b` exceeding `cvBudgetCost` violates the budget
constraint when `0 ≤ b`. -/
theorem le_cvBudgetCost_of_mem {N : ℕ} {n : Fin N → ℕ} {w : Fin N → ℝ}
    {Rtilde : Finset (Fin N) → Fin N → ℝ}
    {classifier : ℝ → (Fin N → ℝ) → Finset (Fin N)}
    {pLOO : (i : Fin N) → Fin (n i) → (Fin N → ℝ)} {δ b : ℝ}
    (hbdd : BddAbove {c : ℝ | 0 ≤ c ∧ cvNonRewardRate n w Rtilde (classifier c) pLOO ≤ δ})
    (hb0 : 0 ≤ b) (hb_le : cvNonRewardRate n w Rtilde (classifier b) pLOO ≤ δ) :
    b ≤ cvBudgetCost n w Rtilde classifier pLOO δ :=
  le_csSup hbdd ⟨hb0, hb_le⟩

theorem cvBudgetCost_le_of_not_le {N : ℕ} {n : Fin N → ℕ} {w : Fin N → ℝ}
    {Rtilde : Finset (Fin N) → Fin N → ℝ}
    {classifier : ℝ → (Fin N → ℝ) → Finset (Fin N)}
    {pLOO : (i : Fin N) → Fin (n i) → (Fin N → ℝ)} {δ b : ℝ}
    (hb0 : 0 ≤ b) (hgt : cvBudgetCost n w Rtilde classifier pLOO δ < b)
    (hbdd : BddAbove {c : ℝ | 0 ≤ c ∧ cvNonRewardRate n w Rtilde (classifier c) pLOO ≤ δ}) :
    δ < cvNonRewardRate n w Rtilde (classifier b) pLOO := by
  by_contra hle; push Not at hle
  exact absurd (le_cvBudgetCost_of_mem hbdd hb0 hle) (not_le_of_gt hgt)

/-- Single-block ($K = 1$) conformal correspondence: on a single block of size $N$,
`compositePropReward (adjacentBlockOf (fun _ ↦ N)) a b` equals `propReward a`. -/
theorem oneBlock_compositePropReward_eq {N : ℕ} (a b : ℝ) :
    compositePropReward (adjacentBlockOf (fun _ : Fin 1 ↦ N)) a b = propReward a := by
  ext I i
  have hblk : adjacentBlockOf (fun _ : Fin 1 ↦ N) i = 0 := Subsingleton.elim _ _
  have hslice : blockSlice (adjacentBlockOf (fun _ : Fin 1 ↦ N)) I 0 = I := by
    ext j; simp only [mem_blockSlice_iff, and_iff_left_iff_imp]; intro _
    exact Subsingleton.elim _ _
  simp only [compositePropReward_apply, hblk, hslice, sub_self, mul_zero, add_zero,
    propReward_apply, max_comm]

private lemma oneBlock_pos_of_sum_eq_one_aux {N : ℕ} {p : Fin (∑ _ : Fin 1, N) → ℝ}
    (hsum : ∑ i, p i = 1) : 0 < N :=
  Nat.pos_of_ne_zero fun hN ↦ by
    have h0 : ∑ i : Fin (∑ _ : Fin 1, N), p i = 0 :=
      Finset.sum_eq_zero fun i _ ↦ absurd i.2 (by simp [hN])
    linarith

/-- Single-block ($K = 1$) classifier correspondence: on a single block with valid distribution `p`,
`compositeClassifier` with `compositePropOptCount` reduces to the image of the one-block $m$-MP
classifier `mMPClassifier ... (propInclusionIdx ... a)`. -/
theorem oneBlock_compositeClassifier_eq_mMPClassifier {N : ℕ}
    {p : Fin (∑ _ : Fin 1, N) → ℝ} (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (a b : ℝ) :
    compositeClassifier (fun _ : Fin 1 ↦ N) p
        (compositePropOptCount (fun _ : Fin 1 ↦ N) p a b) =
      (mMPClassifier (withinBlockPosterior (fun _ : Fin 1 ↦ N) p 0)
        (propInclusionIdx (withinBlockPosterior (fun _ : Fin 1 ↦ N) p 0) a)).image
        (fun j : Fin N ↦ finSigmaFinEquiv ⟨0, j⟩) := by
  have hNpos : 0 < N := oneBlock_pos_of_sum_eq_one_aux hsum
  have : NeZero N := ⟨hNpos.ne'⟩
  have hP0 : blockProb (fun _ : Fin 1 ↦ N) p 0 = 1 := by
    simpa [Fin.sum_univ_one] using (sum_blockProb_eq_sum (fun _ : Fin 1 ↦ N) p).trans hsum
  have hcount : compositePropOptCount (fun _ : Fin 1 ↦ N) p a b 0 =
      propInclusionIdx (withinBlockPosterior (fun _ : Fin 1 ↦ N) p 0) a := by
    rw [compositePropOptCount_apply, dite_eq_left (by simpa using hNpos), hP0, sub_self,
      zero_mul, one_mul, add_zero, propInclusionIdx_def,
      ite_eq_left (blockOrderedDesc_nonneg hp 0 ⟨0, hNpos⟩)]
    simp only [blockOrderedDesc_apply]
  ext i
  have hi0 : (finSigmaFinEquiv.symm i).1 = 0 := Subsingleton.elim _ _
  rw [mem_compositeClassifier_iff, hi0, hcount, Finset.mem_image]
  constructor
  · intro hlt
    refine ⟨(finSigmaFinEquiv.symm i).2, (mem_mMPClassifier_iff _ _ _).mpr hlt, ?_⟩
    have hpair : (⟨0, (finSigmaFinEquiv.symm i).2⟩ : (k : Fin 1) × Fin N) =
        finSigmaFinEquiv.symm i := Sigma.ext hi0.symm (by simp)
    rw [hpair, Equiv.apply_symm_apply]
  · rintro ⟨j, hj, rfl⟩; rw [Equiv.symm_apply_apply]; exact (mem_mMPClassifier_iff _ _ _).mp hj

/-- Single-block ($K = 1$) conformal equivalence: for arbitrary `a b : ℝ`, the composite optimal
classifier equals either the embedded `conformalClassifier` at threshold `a` (when
$a \le p_{(N)}$) or the top-posterior singleton (when $p_{(N)} < a$). -/
theorem oneBlock_binaryIncl_conformal_equiv {N : ℕ} {p : Fin (∑ _ : Fin 1, N) → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (a b : ℝ) :
    compositeClassifier (fun _ : Fin 1 ↦ N) p
        (compositePropOptCount (fun _ : Fin 1 ↦ N) p a b) =
      (conformalClassifier (withinBlockPosterior (fun _ : Fin 1 ↦ N) p 0) a).image
          (fun j : Fin N ↦ finSigmaFinEquiv ⟨0, j⟩) ∨
      compositeClassifier (fun _ : Fin 1 ↦ N) p
          (compositePropOptCount (fun _ : Fin 1 ↦ N) p a b) =
        {finSigmaFinEquiv ⟨0, Tuple.sortDesc
          (withinBlockPosterior (fun _ : Fin 1 ↦ N) p 0)
          ⟨0, Nat.pos_of_ne_zero fun hN ↦ by
            have h0 : ∑ i : Fin (∑ _ : Fin 1, N), p i = 0 :=
              Finset.sum_eq_zero fun i _ ↦ absurd i.2 (by simp [hN])
            linarith⟩⟩} := by
  have : NeZero N := ⟨(oneBlock_pos_of_sum_eq_one_aux hsum).ne'⟩
  have hcls := oneBlock_compositeClassifier_eq_mMPClassifier hp hsum a b
  rcases le_or_gt a (orderedDesc (withinBlockPosterior (fun _ : Fin 1 ↦ N) p 0) 0) with hle | hgt
  · left; rw [hcls, (mMPClassifier_propInclusionIdx_eq_filter hle).2, conformalClassifier_def]
  · right
    rw [hcls, (propInclusionIdx_eq_one_of_gt hgt).2, mapSingleton_def, Finset.image_singleton]
    simp

/-- $a = 0$ optimality for $\tilde{R}_2$: shrinking `a` down to `0` preserves which blocks are
non-empty while enlarging the true block, so $\tilde{R}_2(\hat{I}_{(a, b)}, i) \le
\tilde{R}_2(\hat{I}_{(0, b)}, i)$ for every $a \ge 0$, $b \in \mathbb{R}$. -/
theorem binaryBlockExactReward_le_zero_a {K : ℕ} (blockSizes : Fin K → ℕ)
    {p : Fin (∑ k : Fin K, blockSizes k) → ℝ} (hp : ∀ x, 0 ≤ p x) {a : ℝ} (ha : 0 ≤ a) (b : ℝ)
    (i : Fin (∑ k : Fin K, blockSizes k)) :
    binaryBlockExactReward (adjacentBlockOf blockSizes)
        (compositeClassifier blockSizes p (compositePropOptCount blockSizes p a b)) i ≤
      binaryBlockExactReward (adjacentBlockOf blockSizes)
        (compositeClassifier blockSizes p (compositePropOptCount blockSizes p 0 b)) i := by
  have hslice_ne : ∀ k : Fin K,
      (compositePropOptCount blockSizes p a b k = 0 ↔
        compositePropOptCount blockSizes p 0 b k = 0) := fun k ↦ by
    have hle_count : compositePropOptCount blockSizes p a b k ≤
        compositePropOptCount blockSizes p 0 b k := by
      have hP0 : 0 ≤ blockProb blockSizes p k := blockProb_nonneg hp k
      rw [compositePropOptCount_apply, compositePropOptCount_apply]
      refine max_le_max le_rfl (Finset.sup_le fun t ht ↦ ?_)
      rw [Finset.mem_filter] at ht
      refine Finset.le_sup (f := fun s : Fin (blockSizes k) ↦ (s : ℕ) + 1) ?_
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, ht.2.1, by linarith [mul_nonneg hP0 ha, ht.2.2]⟩
    constructor
    · intro ha0; by_contra hb0
      have hb_pos : 0 < compositePropOptCount blockSizes p 0 b k := Nat.pos_of_ne_zero hb0
      rw [compositePropOptCount_apply] at ha0 hb_pos
      have hfirst0 : (if hk : 0 < blockSizes k then
          if (1 - blockProb blockSizes p k) * b ≤ blockOrderedDesc blockSizes p k ⟨0, hk⟩ then
            1 else 0 else 0) = 0 := by omega
      rw [hfirst0, max_eq_right (Nat.zero_le _)] at hb_pos
      have hfilt_ne : ((Finset.univ : Finset (Fin (blockSizes k))).filter
          fun t : Fin (blockSizes k) ↦
            1 ≤ (t : ℕ) ∧ blockProb blockSizes p k * 0 + (1 - blockProb blockSizes p k) * b ≤
              blockOrderedDesc blockSizes p k t).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        rw [hempty, Finset.sup_empty, Nat.bot_eq_zero] at hb_pos; omega
      obtain ⟨t, ht⟩ := hfilt_ne
      have hkpos : 0 < blockSizes k := Fin.pos t
      rw [dite_eq_left hkpos] at hfirst0
      have hcond0 : (1 - blockProb blockSizes p k) * b ≤ blockOrderedDesc blockSizes p k t := by
        have h2 := (Finset.mem_filter.mp ht).2.2; linarith
      have htop : blockOrderedDesc blockSizes p k t ≤ blockOrderedDesc blockSizes p k ⟨0, hkpos⟩ :=
        antitone_blockOrderedDesc blockSizes p k (Fin.mk_le_mk.mpr (Nat.zero_le t.1))
      have hnot : ¬ (1 - blockProb blockSizes p k) * b ≤
          blockOrderedDesc blockSizes p k ⟨0, hkpos⟩ := fun h ↦ by
        rw [ite_eq_left h] at hfirst0; norm_num at hfirst0
      exact hnot (hcond0.trans htop)
    · intro hb0; omega
  have hsub : compositeClassifier blockSizes p (compositePropOptCount blockSizes p a b) ⊆
      compositeClassifier blockSizes p (compositePropOptCount blockSizes p 0 b) := by
    intro x hx; rw [mem_compositeClassifier_iff] at hx ⊢
    have hP0 : 0 ≤ blockProb blockSizes p (finSigmaFinEquiv.symm x).1 := blockProb_nonneg hp _
    refine lt_of_lt_of_le hx ?_
    rw [compositePropOptCount_apply, compositePropOptCount_apply]
    refine max_le_max le_rfl (Finset.sup_le fun t ht ↦ ?_)
    rw [Finset.mem_filter] at ht
    refine Finset.le_sup (f := fun s : Fin (blockSizes (finSigmaFinEquiv.symm x).1) ↦
      (s : ℕ) + 1) ?_
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, ht.2.1, by linarith [mul_nonneg hP0 ha, ht.2.2]⟩
  rw [binaryBlockExactReward_apply, binaryBlockExactReward_apply]
  split_ifs with ha_good hb_good
  · exact le_rfl
  · exfalso; apply hb_good
    refine ⟨hsub ha_good.1, fun j hj ↦ ?_⟩
    rw [mem_compositeClassifier_iff] at hj
    set l := (finSigmaFinEquiv.symm j).1
    have hpos_a : 0 < compositePropOptCount blockSizes p a b l :=
      Nat.pos_of_ne_zero fun h0 ↦
        absurd ((hslice_ne l).mp h0) (lt_of_le_of_lt (Nat.zero_le _) hj).ne'
    have hmem_top : finSigmaFinEquiv ⟨l, Tuple.sortDesc (withinBlockPosterior blockSizes p l)
        ⟨0, lt_of_lt_of_le hpos_a (compositePropOptCount_le blockSizes p a b l)⟩⟩ ∈
        compositeClassifier blockSizes p (compositePropOptCount blockSizes p a b) := by
      rw [mem_compositeClassifier_iff, Equiv.symm_apply_apply]; simpa using hpos_a
    have hblk := ha_good.2 _ hmem_top
    rw [adjacentBlockOf_finSigmaFinEquiv, adjacentBlockOf_apply] at hblk
    simp only [adjacentBlockOf_apply]
    exact hblk
  · norm_num
  · exact le_rfl

/-- Choosing $a = 0$ minimizes the cross-validated non-reward rate
$1 - R_{a, b}^{\mathrm{cv}}(\tilde{R}_2)$ across all $a \ge 0$ for any fixed $b : \mathbb{R}$. -/
theorem cvNonRewardRate_zero_a_le {K : ℕ} (blockSizes : Fin K → ℕ)
    (n : Fin (∑ k : Fin K, blockSizes k) → ℕ) (w : Fin (∑ k : Fin K, blockSizes k) → ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (pLOO : (i : Fin (∑ k : Fin K, blockSizes k)) → Fin (n i) →
      (Fin (∑ k : Fin K, blockSizes k) → ℝ))
    (hp : ∀ i j x, 0 ≤ pLOO i j x) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    cvNonRewardRate n w (binaryBlockExactReward (adjacentBlockOf blockSizes))
        (fun p ↦ compositeClassifier blockSizes p (compositePropOptCount blockSizes p 0 b))
        pLOO ≤
      cvNonRewardRate n w (binaryBlockExactReward (adjacentBlockOf blockSizes))
        (fun p ↦ compositeClassifier blockSizes p (compositePropOptCount blockSizes p a b))
        pLOO :=
  cvNonRewardRate_le_cvNonRewardRate_of_reward_le hw
    (binaryBlockExactReward (adjacentBlockOf blockSizes)) _ _ pLOO fun i j ↦
      binaryBlockExactReward_le_zero_a blockSizes (hp i j) ha b i

/-- Observation-equal cross-validation weight $w_i^{(\mathrm{bird})} = n_i / \sum_j n_j$. -/
noncomputable def warblerWeightBird {N : ℕ} (n : Fin N → ℕ) (i : Fin N) : ℝ :=
  (n i : ℝ) / ∑ j : Fin N, (n j : ℝ)

@[grind =]
lemma warblerWeightBird_apply {N : ℕ} (n : Fin N → ℕ) (i : Fin N) :
    warblerWeightBird n i = (n i : ℝ) / ∑ j : Fin N, (n j : ℝ) := by rfl

/-- Species-equal cross-validation weight $w_i^{(\mathrm{spec})} = 1 / N$. -/
noncomputable def warblerWeightSpec (N : ℕ) (_i : Fin N) : ℝ :=
  (1 : ℝ) / (N : ℝ)

@[grind =]
lemma warblerWeightSpec_apply (N : ℕ) (i : Fin N) :
    warblerWeightSpec N i = (1 : ℝ) / (N : ℝ) := by rfl

/-- Rarity-weighted cross-validation weight
$w_i^{(\mathrm{rare})} = 1 / \sum_{j=1}^N (\pi_i / \pi_j)$. -/
noncomputable def warblerWeightRare {N : ℕ} (π_real : Fin N → ℝ) (i : Fin N) : ℝ :=
  1 / ∑ j : Fin N, π_real i / π_real j

@[grind =]
lemma warblerWeightRare_apply {N : ℕ} (π_real : Fin N → ℝ) (i : Fin N) :
    warblerWeightRare π_real i = 1 / ∑ j : Fin N, π_real i / π_real j := by rfl

lemma warblerWeightBird_nonneg {N : ℕ} (n : Fin N → ℕ) (i : Fin N) :
    0 ≤ warblerWeightBird n i := by rw [warblerWeightBird]; positivity

lemma sum_warblerWeightBird {N : ℕ} {n : Fin N → ℕ} (hpos : 0 < ∑ j : Fin N, n j) :
    ∑ i : Fin N, warblerWeightBird n i = 1 := by
  simp_rw [warblerWeightBird, ← Finset.sum_div, ← Nat.cast_sum]
  exact div_self (Nat.cast_ne_zero.mpr hpos.ne')

lemma warblerWeightSpec_nonneg (N : ℕ) (i : Fin N) : 0 ≤ warblerWeightSpec N i := by
  rw [warblerWeightSpec]; positivity

lemma sum_warblerWeightSpec {N : ℕ} [NeZero N] : ∑ i : Fin N, warblerWeightSpec N i = 1 := by
  simp only [warblerWeightSpec, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_one_div_cancel (Nat.cast_ne_zero.mpr (NeZero.ne N))

lemma warblerWeightRare_nonneg {N : ℕ} {π_real : Fin N → ℝ} (hπ : ∀ i, 0 < π_real i) (i : Fin N) :
    0 ≤ warblerWeightRare π_real i := by
  rw [warblerWeightRare]
  exact div_nonneg zero_le_one (Finset.sum_nonneg fun j _ ↦ div_nonneg (hπ i).le (hπ j).le)

lemma sum_warblerWeightRare {N : ℕ} [NeZero N] {π_real : Fin N → ℝ} (hπ : ∀ i, 0 < π_real i) :
    ∑ i : Fin N, warblerWeightRare π_real i = 1 := by
  have hsum_pos : 0 < ∑ j : Fin N, (π_real j)⁻¹ :=
    Finset.sum_pos (fun j _ ↦ inv_pos.mpr (hπ j)) Finset.univ_nonempty
  have hterm : ∀ i : Fin N, warblerWeightRare π_real i =
      (π_real i)⁻¹ / ∑ j : Fin N, (π_real j)⁻¹ := fun i ↦ by
    rw [warblerWeightRare]
    have hsum_eq : ∑ j : Fin N, π_real i / π_real j = π_real i * ∑ j : Fin N, (π_real j)⁻¹ := by
      simp_rw [div_eq_mul_inv, ← Finset.mul_sum]
    rw [hsum_eq, div_mul_eq_div_div, one_div, div_eq_mul_inv, mul_comm]
  simp_rw [hterm, ← Finset.sum_div]
  exact div_self hsum_pos.ne'

end CrossValidation

/-! ### Section 5 non-monotonicity counterexamples and concrete witness -/

section Witnesses

private def cvBlockSizes : Fin 2 → ℕ
  | 0 => 2
  | 1 => 1

private lemma cvBlockSizes_sum_three : ∑ k : Fin 2, cvBlockSizes k = 3 := by
  rw [Fin.sum_univ_two]; rfl

private def cvFin3ToSum : Fin 3 ≃ Fin (∑ k : Fin 2, cvBlockSizes k) :=
  finCongr cvBlockSizes_sum_three.symm

private lemma cvFin3_0 : cvFin3ToSum 0 = finSigmaFinEquiv ⟨0, ⟨0, by decide⟩⟩ := by decide
private lemma cvFin3_1 : cvFin3ToSum 1 = finSigmaFinEquiv ⟨0, ⟨1, by decide⟩⟩ := by decide
private lemma cvFin3_2 : cvFin3ToSum 2 = finSigmaFinEquiv ⟨1, ⟨0, by decide⟩⟩ := by decide

private noncomputable def cvPLOOVec (i : Fin (∑ k : Fin 2, cvBlockSizes k)) (_j : Fin 1) :
    Fin (∑ k : Fin 2, cvBlockSizes k) → ℝ :=
  if i = cvFin3ToSum 0 then fun x ↦ ![3 / 5, 1 / 5, 1 / 5] (cvFin3ToSum.symm x)
  else fun x ↦ ![1 / 3, 1 / 3, 1 / 3] (cvFin3ToSum.symm x)

private lemma cvVec_nonneg_left (y : Fin 3) : 0 ≤ (![3 / 5, 1 / 5, 1 / 5] : Fin 3 → ℝ) y := by
  fin_cases y <;> norm_num

private lemma cvVec_nonneg_right (y : Fin 3) : 0 ≤ (![1 / 3, 1 / 3, 1 / 3] : Fin 3 → ℝ) y := by
  fin_cases y <;> norm_num

private lemma cvPLOOVec_nonneg (i : Fin (∑ k : Fin 2, cvBlockSizes k)) (j : Fin 1)
    (x : Fin (∑ k : Fin 2, cvBlockSizes k)) :
    0 ≤ cvPLOOVec i j x := by
  rw [cvPLOOVec]; split_ifs
  · exact cvVec_nonneg_left _
  · exact cvVec_nonneg_right _

private lemma cvPLOOVec_sum (i : Fin (∑ k : Fin 2, cvBlockSizes k)) (j : Fin 1) :
    ∑ x, cvPLOOVec i j x = 1 := by
  rw [cvPLOOVec]
  split_ifs <;>
    · rw [← Equiv.sum_comp cvFin3ToSum]; simp only [Equiv.symm_apply_apply, Fin.sum_univ_three]
      norm_num

private lemma cvP0_0_eval (j : Fin (cvBlockSizes 0)) :
    withinBlockPosterior cvBlockSizes (cvPLOOVec (cvFin3ToSum 0) 0) 0 j =
      if j.1 = 0 then 3 / 5 else 1 / 5 := by
  rw [withinBlockPosterior_apply, cvPLOOVec, ite_eq_left rfl]
  rcases Nat.eq_zero_or_pos j.1 with hj | hj
  · have hj0 : j = ⟨0, by decide⟩ := Fin.ext hj
    subst hj0; simp only [← cvFin3_0, Equiv.symm_apply_apply, ↓reduceIte]; norm_num
  · have hlt : j.1 < 2 := j.2
    have hj1 : j = ⟨1, by decide⟩ := Fin.ext (by change j.1 = 1; omega)
    subst hj1; simp only [← cvFin3_1, Equiv.symm_apply_apply]
    rw [ite_eq_right (by decide : ((⟨1, by decide⟩ : Fin (cvBlockSizes 0)) : ℕ) ≠ 0)]; norm_num

private lemma cvP0_1_eval (j : Fin (cvBlockSizes 1)) :
    withinBlockPosterior cvBlockSizes (cvPLOOVec (cvFin3ToSum 0) 0) 1 j = 1 / 5 := by
  rw [withinBlockPosterior_apply, cvPLOOVec, ite_eq_left rfl]
  have hlt : j.1 < 1 := j.2
  have hj0 : j = ⟨0, by decide⟩ := Fin.ext (by change j.1 = 0; omega)
  subst hj0; simp only [← cvFin3_2, Equiv.symm_apply_apply]; norm_num

private lemma cvSort_p0_0 :
    Tuple.sortDesc (withinBlockPosterior cvBlockSizes (cvPLOOVec (cvFin3ToSum 0) 0) 0) =
      Equiv.refl (Fin (cvBlockSizes 0)) := by
  set σ := Tuple.sortDesc (withinBlockPosterior cvBlockSizes (cvPLOOVec (cvFin3ToSum 0) 0) 0)
  have hanti := Tuple.antitone_sortDesc
    (withinBlockPosterior cvBlockSizes (cvPLOOVec (cvFin3ToSum 0) 0) 0)
  let i0 : Fin (cvBlockSizes 0) := ⟨0, by decide⟩
  let i1 : Fin (cvBlockSizes 0) := ⟨1, by decide⟩
  have hle01 := hanti (Fin.mk_le_mk.mpr (by decide : (0 : ℕ) ≤ 1) : i0 ≤ i1)
  simp only [Function.comp_apply, cvP0_0_eval] at hle01
  have h0 : σ i0 = i0 := by
    by_contra hne
    have hlt0 : (σ i0).1 < 2 := (σ i0).2
    have h01 : (σ i0).1 = 1 := by have : (σ i0).1 ≠ 0 := fun h ↦ hne (Fin.ext h); omega
    have h10 : (σ i1).1 = 0 := by
      by_contra h1ne; have hlt1 : (σ i1).1 < 2 := (σ i1).2
      exact absurd (σ.injective (Fin.ext (by omega : (σ i0).1 = (σ i1).1))) (by decide)
    rw [ite_eq_left h10, ite_eq_right (by omega : (σ i0).1 ≠ 0)] at hle01; norm_num at hle01
  have h1 : σ i1 = i1 := by
    by_contra hne; have hlt1 : (σ i1).1 < 2 := (σ i1).2
    have h10 : (σ i1).1 = 0 := by have : (σ i1).1 ≠ 1 := fun h ↦ hne (Fin.ext h); omega
    exact absurd (σ.injective (h0.trans (Fin.ext h10).symm)) (by decide)
  ext k; rcases Nat.eq_zero_or_pos k.1 with hk | hk
  · rw [show k = i0 from Fin.ext hk, h0]; rfl
  · have hlt : k.1 < 2 := k.2; rw [show k = i1 from Fin.ext (by change k.1 = 1; omega), h1]; rfl

private lemma sum_fin_one_block {α : Type*} [AddCommMonoid α] {n : ℕ} (hn : n = 1) (f : Fin n → α) :
    ∑ j : Fin n, f j = f ⟨0, hn ▸ Nat.one_pos⟩ := by subst hn; exact Fin.sum_univ_one f

private lemma sum_fin_two_block {α : Type*} [AddCommMonoid α] {n : ℕ} (hn : n = 2) (f : Fin n → α) :
    ∑ j : Fin n, f j = f ⟨0, hn ▸ by decide⟩ + f ⟨1, hn ▸ by decide⟩ := by
  subst hn; exact Fin.sum_univ_two f

private lemma fin3_val_cases (y : Fin 3) : y = 0 ∨ y = 1 ∨ y = 2 := by
  rcases y with ⟨n, hn⟩; interval_cases n <;> simp

private lemma fin4_val_cases (y : Fin 4) : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by
  rcases y with ⟨n, hn⟩; interval_cases n <;> simp

private lemma cvP0_stats :
    blockProb cvBlockSizes (cvPLOOVec (cvFin3ToSum 0) 0) 0 = 4 / 5 ∧
    blockProb cvBlockSizes (cvPLOOVec (cvFin3ToSum 0) 0) 1 = 1 / 5 ∧
    blockOrderedDesc cvBlockSizes (cvPLOOVec (cvFin3ToSum 0) 0) 0 ⟨0, by decide⟩ = 3 / 5 ∧
    blockOrderedDesc cvBlockSizes (cvPLOOVec (cvFin3ToSum 0) 0) 0 ⟨1, by decide⟩ = 1 / 5 ∧
    blockOrderedDesc cvBlockSizes (cvPLOOVec (cvFin3ToSum 0) 0) 1 ⟨0, by decide⟩ = 1 / 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [blockProb_apply, sum_fin_two_block (rfl : cvBlockSizes 0 = 2), cvP0_0_eval, cvP0_0_eval];
      norm_num
  · rw [blockProb_apply, sum_fin_one_block (rfl : cvBlockSizes 1 = 1), cvP0_1_eval]
  · rw [blockOrderedDesc_apply, orderedDesc_apply, cvSort_p0_0, Equiv.refl_apply, cvP0_0_eval];
      norm_num
  · rw [blockOrderedDesc_apply, orderedDesc_apply, cvSort_p0_0, Equiv.refl_apply, cvP0_0_eval];
      norm_num
  · rw [blockOrderedDesc_apply, orderedDesc_apply, cvP0_1_eval]

private lemma cvRest_stats (i : Fin (∑ k : Fin 2, cvBlockSizes k)) (hi : i ≠ cvFin3ToSum 0) :
    (∀ t : Fin (cvBlockSizes 0), blockOrderedDesc cvBlockSizes (cvPLOOVec i 0) 0 t = 1 / 3) ∧
    (∀ t : Fin (cvBlockSizes 1), blockOrderedDesc cvBlockSizes (cvPLOOVec i 0) 1 t = 1 / 3) ∧
    blockProb cvBlockSizes (cvPLOOVec i 0) 0 = 2 / 3 ∧
    blockProb cvBlockSizes (cvPLOOVec i 0) 1 = 1 / 3 := by
  have heval : ∀ (k : Fin 2) (j : Fin (cvBlockSizes k)),
      withinBlockPosterior cvBlockSizes (cvPLOOVec i 0) k j = 1 / 3 := fun k j ↦ by
    rw [withinBlockPosterior_apply, cvPLOOVec, ite_eq_right hi]
    rcases fin3_val_cases (cvFin3ToSum.symm (finSigmaFinEquiv ⟨k, j⟩)) with h | h | h <;> simp [h]
  refine ⟨fun t ↦ by rw [blockOrderedDesc_apply, orderedDesc_apply, heval],
    fun t ↦ by rw [blockOrderedDesc_apply, orderedDesc_apply, heval], ?_, ?_⟩
  · rw [blockProb_apply, sum_fin_two_block (rfl : cvBlockSizes 0 = 2), heval, heval]; norm_num
  · rw [blockProb_apply, sum_fin_one_block (rfl : cvBlockSizes 1 = 1), heval]

private lemma cvOptCount_full_of_small {p : Fin (∑ k : Fin 2, cvBlockSizes k) → ℝ} {b : ℝ}
    (hP0 : (1 - blockProb cvBlockSizes p 0) * b + blockProb cvBlockSizes p 0 * b ≤
      blockOrderedDesc cvBlockSizes p 0 ⟨1, by decide⟩)
    (hP1 : (1 - blockProb cvBlockSizes p 1) * b ≤
      blockOrderedDesc cvBlockSizes p 1 ⟨0, by decide⟩) :
    compositePropOptCount cvBlockSizes p b b = ![2, 1] := by
  ext k; rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1) with rfl | rfl
  · refine le_antisymm (compositePropOptCount_le cvBlockSizes p b b 0) ?_
    rw [compositePropOptCount_apply]
    refine le_max_of_le_right
      (le_trans (by decide : 2 ≤ (⟨1, by decide⟩ : Fin (cvBlockSizes 0)).1 + 1)
        (Finset.le_sup (f := fun s : Fin (cvBlockSizes 0) ↦ s.1 + 1)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide, by linarith⟩)))
  · refine le_antisymm (compositePropOptCount_le cvBlockSizes p b b 1) ?_
    rw [compositePropOptCount_apply]; refine le_max_of_le_left ?_
    rw [dite_eq_left (by decide : 0 < cvBlockSizes 1), ite_eq_left hP1]; exact le_rfl

private lemma cvOptCount_empty_of_large {p : Fin (∑ k : Fin 2, cvBlockSizes k) → ℝ} {b : ℝ}
    (hb0 : 0 ≤ b)
    (h0 : ∀ t : Fin (cvBlockSizes 0),
      blockOrderedDesc cvBlockSizes p 0 t < (1 - blockProb cvBlockSizes p 0) * b)
    (hP0 : 0 ≤ blockProb cvBlockSizes p 0)
    (h1 : blockOrderedDesc cvBlockSizes p 1 ⟨0, by decide⟩ <
      (1 - blockProb cvBlockSizes p 1) * b) :
    compositePropOptCount cvBlockSizes p b b = ![0, 0] := by
  ext k; fin_cases k
  · change compositePropOptCount cvBlockSizes p b b 0 = 0
    refine Nat.le_zero.mp ?_
    rw [compositePropOptCount_apply, max_le_iff]
    refine ⟨?_, Finset.sup_le fun t ht ↦ ?_⟩
    · rw [dite_eq_left (by decide : 0 < cvBlockSizes 0),
        ite_eq_right (not_le_of_gt (h0 ⟨0, by decide⟩))]
    · exfalso; have hcost := (Finset.mem_filter.mp ht).2.2; linarith [mul_nonneg hP0 hb0, h0 t]
  · change compositePropOptCount cvBlockSizes p b b 1 = 0
    refine Nat.le_zero.mp ?_
    rw [compositePropOptCount_apply, max_le_iff]
    refine ⟨?_, Finset.sup_le fun t ht ↦ ?_⟩
    · rw [dite_eq_left (by decide : 0 < cvBlockSizes 1), ite_eq_right (not_le_of_gt h1)]
    · exfalso; have ht1 : 1 ≤ t.1 := (Finset.mem_filter.mp ht).2.1
      have hlt : t.1 < 1 := t.2; omega

private lemma cvOptCount_p0_mid {b : ℝ} (hb1 : 1 / 4 < b) (hb2 : b < 3 / 5) :
    compositePropOptCount cvBlockSizes (cvPLOOVec (cvFin3ToSum 0) 0) b b = ![1, 0] := by
  obtain ⟨hP0, hP1, hord0_0, hord0_1, hord1_0⟩ := cvP0_stats
  ext k; fin_cases k
  · have hle0 : compositePropOptCount cvBlockSizes (cvPLOOVec (cvFin3ToSum 0) 0) b b 0 ≤ 1 := by
      rw [compositePropOptCount_apply, max_le_iff]
      refine ⟨by split_ifs <;> omega, Finset.sup_le fun t ht ↦ ?_⟩
      exfalso
      have ht1 : 1 ≤ t.1 := (Finset.mem_filter.mp ht).2.1
      have hcost := (Finset.mem_filter.mp ht).2.2
      have hlt : t.1 < 2 := t.2
      have hteq : t = ⟨1, by decide⟩ := Fin.ext (by change t.1 = 1; omega)
      rw [hteq, hP0, hord0_1] at hcost; linarith
    have hge0 : 1 ≤ compositePropOptCount cvBlockSizes (cvPLOOVec (cvFin3ToSum 0) 0) b b 0 := by
      rw [compositePropOptCount_apply]; refine le_max_of_le_left ?_
      rw [dite_eq_left (by decide : 0 < cvBlockSizes 0), hP0, hord0_0, ite_eq_left (by linarith)]
    exact le_antisymm hle0 hge0
  · change compositePropOptCount cvBlockSizes (cvPLOOVec (cvFin3ToSum 0) 0) b b 1 = 0
    refine Nat.le_zero.mp ?_
    rw [compositePropOptCount_apply, max_le_iff]
    refine ⟨?_, Finset.sup_le fun t ht ↦ ?_⟩
    · rw [dite_eq_left (by decide : 0 < cvBlockSizes 1), hP1, hord1_0,
        ite_eq_right (not_le_of_gt (by linarith))]
    · exfalso; have ht1 : 1 ≤ t.1 := (Finset.mem_filter.mp ht).2.1
      have hlt : t.1 < 1 := t.2; omega

private lemma cvCls_p0_mid {b : ℝ} (hb1 : 1 / 4 < b) (hb2 : b < 3 / 5) :
    compositeClassifier cvBlockSizes (cvPLOOVec (cvFin3ToSum 0) 0)
        (compositePropOptCount cvBlockSizes (cvPLOOVec (cvFin3ToSum 0) 0) b b) =
      {cvFin3ToSum 0} := by
  rw [cvOptCount_p0_mid hb1 hb2]; ext x
  rw [mem_compositeClassifier_iff, Finset.mem_singleton]
  constructor
  · intro hlt
    have hk0 : (finSigmaFinEquiv.symm x).1 = 0 := by
      by_contra hne
      have hk1 : (finSigmaFinEquiv.symm x).1 = 1 := by
        have h := (finSigmaFinEquiv.symm x).1.2; ext; omega
      simp [hk1] at hlt
    let j : Fin (cvBlockSizes 0) := hk0 ▸ (finSigmaFinEquiv.symm x).2
    have hpair : finSigmaFinEquiv.symm x = ⟨0, j⟩ := Sigma.ext hk0 (by simp [j])
    have hlt' :
        ((Tuple.sortDesc (withinBlockPosterior cvBlockSizes (cvPLOOVec (cvFin3ToSum 0) 0) 0)).symm
          j : ℕ) < 1 := by rw [hpair] at hlt; simpa using hlt
    rw [cvSort_p0_0, Equiv.refl_symm, Equiv.refl_apply] at hlt'
    have hj0 : j = ⟨0, by decide⟩ := Fin.ext (by change j.1 = 0; omega)
    calc x = finSigmaFinEquiv (finSigmaFinEquiv.symm x) := (Equiv.apply_symm_apply _ _).symm
      _ = finSigmaFinEquiv ⟨0, ⟨0, by decide⟩⟩ := by rw [hpair, hj0]
      _ = cvFin3ToSum 0 := cvFin3_0.symm
  · rintro rfl; rw [cvFin3_0, Equiv.symm_apply_apply]
    change
      ((Tuple.sortDesc (withinBlockPosterior cvBlockSizes (cvPLOOVec (cvFin3ToSum 0) 0) 0)).symm
        ⟨0, by decide⟩ : ℕ) < 1
    rw [cvSort_p0_0, Equiv.refl_symm, Equiv.refl_apply]; norm_num

private lemma cvFull_eq (p : Fin (∑ k : Fin 2, cvBlockSizes k) → ℝ) :
    compositeClassifier cvBlockSizes p ![2, 1] = Finset.univ := by
  have heq : (![2, 1] : Fin 2 → ℕ) = cvBlockSizes := by ext k; fin_cases k <;> rfl
  rw [heq, compositeClassifier_blockSizes]

private lemma cvEmpty_eq (p : Fin (∑ k : Fin 2, cvBlockSizes k) → ℝ) :
    compositeClassifier cvBlockSizes p ![0, 0] = ∅ := by
  have heq : (![0, 0] : Fin 2 → ℕ) = 0 := by ext k; fin_cases k <;> rfl
  rw [heq, compositeClassifier_zero]

private lemma cvOptCount_all_b1 (i : Fin (∑ k : Fin 2, cvBlockSizes k)) :
    compositePropOptCount cvBlockSizes (cvPLOOVec i 0) (1 / 5) (1 / 5) = ![2, 1] := by
  by_cases hi : i = cvFin3ToSum 0
  · subst hi; obtain ⟨hP0, hP1, _, hord0_1, hord1_0⟩ := cvP0_stats
    exact cvOptCount_full_of_small (by rw [hP0, hord0_1]; norm_num) (by rw [hP1, hord1_0]; norm_num)
  · obtain ⟨hord0, hord1, hP0, hP1⟩ := cvRest_stats i hi
    exact cvOptCount_full_of_small (by rw [hP0, hord0]; norm_num) (by rw [hP1, hord1]; norm_num)

private lemma cvOptCount_all_b3 (i : Fin (∑ k : Fin 2, cvBlockSizes k)) :
    compositePropOptCount cvBlockSizes (cvPLOOVec i 0) 4 4 = ![0, 0] := by
  by_cases hi : i = cvFin3ToSum 0
  · subst hi; obtain ⟨hP0, hP1, hord0_0, hord0_1, hord1_0⟩ := cvP0_stats
    refine cvOptCount_empty_of_large (by norm_num) (fun t ↦ ?_) (by rw [hP0]; norm_num)
      (by rw [hP1, hord1_0]; norm_num)
    rcases Nat.eq_zero_or_pos t.1 with ht0 | ht_pos
    · rw [show t = ⟨0, by decide⟩ from Fin.ext ht0, hP0, hord0_0]; norm_num
    · have hlt : t.1 < 2 := t.2
      rw [show t = ⟨1, by decide⟩ from Fin.ext (by change t.1 = 1; omega), hP0, hord0_1]; norm_num
  · obtain ⟨hord0, hord1, hP0, hP1⟩ := cvRest_stats i hi
    exact cvOptCount_empty_of_large (by norm_num)
      (fun t ↦ by rw [hP0, hord0]; norm_num) (by rw [hP0]; norm_num) (by rw [hP1, hord1]; norm_num)

private lemma cvWeights_nonneg (i : Fin (∑ k : Fin 2, cvBlockSizes k)) :
    0 ≤ (![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ) (cvFin3ToSum.symm i) := by
  rcases fin3_val_cases (cvFin3ToSum.symm i) with h | h | h <;> simp [h]

private lemma cvWeights_pos (i : Fin (∑ k : Fin 2, cvBlockSizes k)) :
    0 < (![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ) (cvFin3ToSum.symm i) := by
  rcases fin3_val_cases (cvFin3ToSum.symm i) with h | h | h <;> simp [h]

private lemma cvNonRewardRate_eq_one_of_zero {N : ℕ} (n : Fin N → ℕ) (w : Fin N → ℝ)
    (Rtilde : Finset (Fin N) → Fin N → ℝ) (C : (Fin N → ℝ) → Finset (Fin N))
    (pLOO : (i : Fin N) → Fin (n i) → (Fin N → ℝ))
    (h0 : ∀ i (j : Fin (n i)), Rtilde (C (pLOO i j)) i = 0) :
    cvNonRewardRate n w Rtilde C pLOO = 1 := by
  rw [cvNonRewardRate_def, cvRewardRate_def]
  have hsum0 : ∑ i : Fin N, (w i / (n i : ℝ)) * ∑ j : Fin (n i), Rtilde (C (pLOO i j)) i = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [Finset.sum_eq_zero fun j _ ↦ h0 i j, mul_zero]
  rw [hsum0, sub_zero]

private lemma cvNonRewardRate_le_half_at_mid
    {Rtilde : Finset (Fin (∑ k : Fin 2, cvBlockSizes k)) →
      Fin (∑ k : Fin 2, cvBlockSizes k) → ℝ}
    (hR0 : ∀ I i, 0 ≤ Rtilde I i) (hR_sing : Rtilde {cvFin3ToSum 0} (cvFin3ToSum 0) = 1) :
    cvNonRewardRate (fun _ ↦ 1) (fun i ↦ ![1 / 2, 1 / 4, 1 / 4] (cvFin3ToSum.symm i)) Rtilde
      (fun p ↦ compositeClassifier cvBlockSizes p
        (compositePropOptCount cvBlockSizes p (1 / 2) (1 / 2)))
      cvPLOOVec ≤ 1 / 2 := by
  let w : Fin (∑ k : Fin 2, cvBlockSizes k) → ℝ :=
    fun i ↦ ![1 / 2, 1 / 4, 1 / 4] (cvFin3ToSum.symm i)
  have hterm0 : 1 / 2 ≤ w (cvFin3ToSum 0) * ∑ j : Fin 1,
      Rtilde (compositeClassifier cvBlockSizes (cvPLOOVec (cvFin3ToSum 0) j)
        (compositePropOptCount cvBlockSizes (cvPLOOVec (cvFin3ToSum 0) j) (1 / 2) (1 / 2)))
        (cvFin3ToSum 0) := by
    rw [Fin.sum_univ_one, cvCls_p0_mid (by norm_num) (by norm_num), hR_sing, mul_one]
    dsimp only [w]; rw [Equiv.symm_apply_apply]; norm_num
  have hle_sum : 1 / 2 ≤ cvRewardRate (fun _ ↦ 1) w Rtilde
      (fun p ↦ compositeClassifier cvBlockSizes p
        (compositePropOptCount cvBlockSizes p (1 / 2) (1 / 2)))
      cvPLOOVec := by
    rw [cvRewardRate_def]
    refine hterm0.trans ?_
    simpa [Nat.cast_one, div_one] using Finset.single_le_sum (f := fun i ↦
      (w i / ((1 : ℕ) : ℝ)) * ∑ j : Fin 1,
        Rtilde (compositeClassifier cvBlockSizes (cvPLOOVec i j)
          (compositePropOptCount cvBlockSizes (cvPLOOVec i j) (1 / 2) (1 / 2))) i)
      (fun i _ ↦ mul_nonneg (div_nonneg (cvWeights_nonneg i) (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun j _ ↦ hR0 _ _))
      (Finset.mem_univ (cvFin3ToSum 0))
  rw [cvNonRewardRate_def]; linarith

/-- Non-monotonicity counterexample for $\tilde{R}_1$: on a genuine two-block three-category CV
dataset with `0 < w` (`∑ w = 1`) and valid posterior probability vectors along the ray $a = b$,
$1 - R_{b, b}^{\mathrm{cv}}(\tilde{R}_1)$ strictly drops from $b = 1/5$ to $b = 1/2$ and then
strictly rises again at $b = 4$. -/
theorem exists_non_monotone_cvNonRewardRate_binaryPoint :
    ∃ (blockSizes : Fin 2 → ℕ) (n : Fin (∑ k, blockSizes k) → ℕ)
      (w : Fin (∑ k, blockSizes k) → ℝ)
      (pLOO : (i : Fin (∑ k, blockSizes k)) → Fin (n i) → (Fin (∑ k, blockSizes k) → ℝ))
      (b₁ b₂ b₃ : ℝ),
      0 < b₁ ∧ b₁ < b₂ ∧ b₂ < b₃ ∧
      (∀ i, 0 < n i) ∧ (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧
      (∀ i j x, 0 ≤ pLOO i j x) ∧ (∀ i j, ∑ x, pLOO i j x = 1) ∧
      cvNonRewardRate n w binaryPointReward
        (fun p ↦ compositeClassifier blockSizes p (compositePropOptCount blockSizes p b₂ b₂)) pLOO <
      cvNonRewardRate n w binaryPointReward
        (fun p ↦ compositeClassifier blockSizes p (compositePropOptCount blockSizes p b₁ b₁)) pLOO ∧
      cvNonRewardRate n w binaryPointReward
        (fun p ↦ compositeClassifier blockSizes p (compositePropOptCount blockSizes p b₂ b₂)) pLOO <
      cvNonRewardRate n w binaryPointReward
        (fun p ↦ compositeClassifier blockSizes p (compositePropOptCount blockSizes p b₃ b₃))
        pLOO := by
  let w : Fin (∑ k : Fin 2, cvBlockSizes k) → ℝ :=
    fun i ↦ ![1 / 2, 1 / 4, 1 / 4] (cvFin3ToSum.symm i)
  have hw_sum : ∑ i, w i = 1 := by
    dsimp only [w]; rw [← Equiv.sum_comp cvFin3ToSum]
    simp only [Equiv.symm_apply_apply, Fin.sum_univ_three]; norm_num
  have hcard_univ : (Finset.univ : Finset (Fin (∑ k : Fin 2, cvBlockSizes k))).card = 3 := by
    rw [Finset.card_univ, Fintype.card_fin, cvBlockSizes_sum_three]
  have hrate_b1 : cvNonRewardRate (fun _ ↦ 1) w binaryPointReward
      (fun p ↦ compositeClassifier cvBlockSizes p
        (compositePropOptCount cvBlockSizes p (1 / 5) (1 / 5)))
      cvPLOOVec = 1 :=
    cvNonRewardRate_eq_one_of_zero _ _ _ _ _ fun i j ↦ by
      rw [Fin.eq_zero j, cvOptCount_all_b1 i, cvFull_eq, binaryPointReward_apply]
      have hne : (Finset.univ : Finset (Fin (∑ k : Fin 2, cvBlockSizes k))) ≠ {i} := fun h ↦ by
        have hc := congrArg Finset.card h; rw [hcard_univ, Finset.card_singleton] at hc; omega
      exact ite_eq_right hne
  have hrate_b3 : cvNonRewardRate (fun _ ↦ 1) w binaryPointReward
      (fun p ↦ compositeClassifier cvBlockSizes p (compositePropOptCount cvBlockSizes p 4 4))
      cvPLOOVec = 1 :=
    cvNonRewardRate_eq_one_of_zero _ _ _ _ _ fun i j ↦ by
      rw [Fin.eq_zero j, cvOptCount_all_b3 i, cvEmpty_eq, binaryPointReward_apply]
      exact ite_eq_right (Finset.singleton_nonempty i).ne_empty.symm
  have hmid : cvNonRewardRate (fun _ ↦ 1) w binaryPointReward
      (fun p ↦ compositeClassifier cvBlockSizes p
        (compositePropOptCount cvBlockSizes p (1 / 2) (1 / 2)))
      cvPLOOVec ≤ 1 / 2 :=
    cvNonRewardRate_le_half_at_mid (Rtilde := binaryPointReward)
      (fun I i ↦ by rw [binaryPointReward_apply]; split_ifs <;> norm_num)
      (by simp [binaryPointReward_apply])
  refine ⟨cvBlockSizes, fun _ ↦ 1, w, cvPLOOVec, 1 / 5, 1 / 2, 4,
    by norm_num, by norm_num, by norm_num, fun _ ↦ Nat.one_pos, cvWeights_pos, hw_sum,
    cvPLOOVec_nonneg, cvPLOOVec_sum, ?_, ?_⟩ <;> linarith

/-- Non-monotonicity counterexample for $\tilde{R}_2$: on a genuine two-block three-category CV
dataset, $1 - R_{b, b}^{\mathrm{cv}}(\tilde{R}_2)$ strictly drops from $b = 1/5$ (where `univ`
mixes blocks) to $b = 1/2$ and then strictly rises again at $b = 4$ (where the classifier is
empty). -/
theorem exists_non_monotone_cvNonRewardRate_binaryBlockExact :
    ∃ (blockSizes : Fin 2 → ℕ) (n : Fin (∑ k, blockSizes k) → ℕ)
      (w : Fin (∑ k, blockSizes k) → ℝ)
      (pLOO : (i : Fin (∑ k, blockSizes k)) → Fin (n i) → (Fin (∑ k, blockSizes k) → ℝ))
      (b₁ b₂ b₃ : ℝ),
      0 < b₁ ∧ b₁ < b₂ ∧ b₂ < b₃ ∧
      (∀ i, 0 < n i) ∧ (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧
      (∀ i j x, 0 ≤ pLOO i j x) ∧ (∀ i j, ∑ x, pLOO i j x = 1) ∧
      cvNonRewardRate n w (binaryBlockExactReward (adjacentBlockOf blockSizes))
        (fun p ↦ compositeClassifier blockSizes p (compositePropOptCount blockSizes p b₂ b₂)) pLOO <
      cvNonRewardRate n w (binaryBlockExactReward (adjacentBlockOf blockSizes))
        (fun p ↦ compositeClassifier blockSizes p (compositePropOptCount blockSizes p b₁ b₁)) pLOO ∧
      cvNonRewardRate n w (binaryBlockExactReward (adjacentBlockOf blockSizes))
        (fun p ↦ compositeClassifier blockSizes p (compositePropOptCount blockSizes p b₂ b₂)) pLOO <
      cvNonRewardRate n w (binaryBlockExactReward (adjacentBlockOf blockSizes))
        (fun p ↦ compositeClassifier blockSizes p (compositePropOptCount blockSizes p b₃ b₃))
        pLOO := by
  let w : Fin (∑ k : Fin 2, cvBlockSizes k) → ℝ :=
    fun i ↦ ![1 / 2, 1 / 4, 1 / 4] (cvFin3ToSum.symm i)
  have hw_sum : ∑ i, w i = 1 := by
    dsimp only [w]; rw [← Equiv.sum_comp cvFin3ToSum]
    simp only [Equiv.symm_apply_apply, Fin.sum_univ_three]; norm_num
  have hrate_b1 :
      cvNonRewardRate (fun _ ↦ 1) w (binaryBlockExactReward (adjacentBlockOf cvBlockSizes))
        (fun p ↦ compositeClassifier cvBlockSizes p
          (compositePropOptCount cvBlockSizes p (1 / 5) (1 / 5)))
        cvPLOOVec = 1 :=
    cvNonRewardRate_eq_one_of_zero _ _ _ _ _ fun i j ↦ by
      rw [Fin.eq_zero j, cvOptCount_all_b1 i, cvFull_eq, binaryBlockExactReward_apply]
      have hbad : ¬ (i ∈ (Finset.univ : Finset (Fin (∑ k : Fin 2, cvBlockSizes k))) ∧
          ∀ s ∈ (Finset.univ : Finset (Fin (∑ k : Fin 2, cvBlockSizes k))),
            adjacentBlockOf cvBlockSizes s = adjacentBlockOf cvBlockSizes i) := fun ⟨_, hall⟩ ↦ by
        have h0 := hall (finSigmaFinEquiv ⟨0, ⟨0, by decide⟩⟩) (Finset.mem_univ _)
        have h1 := hall (finSigmaFinEquiv ⟨1, ⟨0, by decide⟩⟩) (Finset.mem_univ _)
        rw [adjacentBlockOf_finSigmaFinEquiv] at h0 h1
        exact Fin.zero_ne_one (by rw [h0, h1])
      exact ite_eq_right hbad
  have hrate_b3 :
      cvNonRewardRate (fun _ ↦ 1) w (binaryBlockExactReward (adjacentBlockOf cvBlockSizes))
        (fun p ↦ compositeClassifier cvBlockSizes p (compositePropOptCount cvBlockSizes p 4 4))
        cvPLOOVec = 1 :=
    cvNonRewardRate_eq_one_of_zero _ _ _ _ _ fun i j ↦ by
      rw [Fin.eq_zero j, cvOptCount_all_b3 i, cvEmpty_eq, binaryBlockExactReward_apply]
      exact ite_eq_right (by simp)
  have hmid :
      cvNonRewardRate (fun _ ↦ 1) w (binaryBlockExactReward (adjacentBlockOf cvBlockSizes))
        (fun p ↦ compositeClassifier cvBlockSizes p
          (compositePropOptCount cvBlockSizes p (1 / 2) (1 / 2)))
        cvPLOOVec ≤ 1 / 2 :=
    cvNonRewardRate_le_half_at_mid (Rtilde := binaryBlockExactReward (adjacentBlockOf cvBlockSizes))
      (fun I i ↦ by rw [binaryBlockExactReward_apply]; split_ifs <;> norm_num)
      (by rw [binaryBlockExactReward_apply]
          exact ite_eq_left ⟨Finset.mem_singleton_self _,
            fun s hs ↦ by rw [Finset.mem_singleton.mp hs]⟩)
  refine ⟨cvBlockSizes, fun _ ↦ 1, w, cvPLOOVec, 1 / 5, 1 / 2, 4,
    by norm_num, by norm_num, by norm_num, fun _ ↦ Nat.one_pos, cvWeights_pos, hw_sum,
    cvPLOOVec_nonneg, cvPLOOVec_sum, ?_, ?_⟩ <;> linarith

/-- Concrete ornithological case-study witness tying together the warbler species parameters
(`warblerCounts`, `warblerBlockSizes`), the 3D MVN predictive likelihood `mvnLikelihood 3`,
normalized species and rarity CV weights, $a = 0$ optimality for $\tilde{R}_2$, and monotone
$\tilde{R}_3$ rates satisfying a positive budget constraint. -/
theorem exists_nondegenerate_cv_witness :
    ∃ (π_real : Fin 4 → ℝ) (z : WarblerTrait)
      (θ : EuclideanSpace ℝ (Fin 3) × Matrix (Fin 3) (Fin 3) ℝ)
      (pLOO : (i : Fin (∑ k, warblerBlockSizes k)) →
        Fin ((warblerCounts ∘ finCongr sum_warblerBlockSizes) i) →
        (Fin (∑ k, warblerBlockSizes k) → ℝ))
      (δ : ℝ),
      (∀ i, 0 < π_real i) ∧ (∑ i, π_real i = 1) ∧
      θ.2.PosDef ∧
      mvnLikelihood 3 z θ ≤ (2 * π) ^ (-(3 : ℝ) / 2) * θ.2.det ^ (-(1 : ℝ) / 2) ∧
      ∑ i, warblerWeightBird (warblerCounts ∘ finCongr sum_warblerBlockSizes) i = 1 ∧
      ∑ i, warblerWeightSpec 4 i = 1 ∧
      ∑ i, warblerWeightRare π_real i = 1 ∧
      (∀ i j x, 0 ≤ pLOO i j x) ∧ (∀ i j, ∑ x, pLOO i j x = 1) ∧
      0 < δ ∧ δ < 1 ∧
      Monotone (fun b ↦ cvNonRewardRate (warblerCounts ∘ finCongr sum_warblerBlockSizes)
        (warblerWeightBird (warblerCounts ∘ finCongr sum_warblerBlockSizes)) binaryInclReward
        (fun p ↦ compositeClassifier warblerBlockSizes p
          (compositePropOptCount warblerBlockSizes p (b / 2) b)) pLOO) ∧
      (∀ a ≥ 0, ∀ b : ℝ,
        cvNonRewardRate (warblerCounts ∘ finCongr sum_warblerBlockSizes) (warblerWeightSpec 4)
          (binaryBlockExactReward (adjacentBlockOf warblerBlockSizes))
          (fun p ↦ compositeClassifier warblerBlockSizes p
            (compositePropOptCount warblerBlockSizes p 0 b)) pLOO ≤
        cvNonRewardRate (warblerCounts ∘ finCongr sum_warblerBlockSizes) (warblerWeightSpec 4)
          (binaryBlockExactReward (adjacentBlockOf warblerBlockSizes))
          (fun p ↦ compositeClassifier warblerBlockSizes p
            (compositePropOptCount warblerBlockSizes p a b)) pLOO) ∧
      (0 : ℝ) < cvBudgetCost (warblerCounts ∘ finCongr sum_warblerBlockSizes)
        (warblerWeightBird (warblerCounts ∘ finCongr sum_warblerBlockSizes)) binaryInclReward
        (fun b p ↦ compositeClassifier warblerBlockSizes p
          (compositePropOptCount warblerBlockSizes p (b / 2) b)) pLOO δ := by
  let e : Fin (∑ k : Fin 3, warblerBlockSizes k) ≃ Fin 4 := finCongr sum_warblerBlockSizes
  let counts : Fin (∑ k : Fin 3, warblerBlockSizes k) → ℕ := warblerCounts ∘ e
  let π_real : Fin 4 → ℝ := ![409 / 882, 414 / 882, 41 / 882, 18 / 882]
  have hπ_pos : ∀ i, 0 < π_real i := fun i ↦ by fin_cases i <;> norm_num [π_real]
  have hπ_sum : ∑ i, π_real i = 1 := by rw [Fin.sum_univ_four]; norm_num [π_real]
  let z : WarblerTrait := 0
  let θ : EuclideanSpace ℝ (Fin 3) × Matrix (Fin 3) (Fin 3) ℝ := (0, 1)
  have hS : θ.2.PosDef := Matrix.PosDef.one
  let pLOO : (i : Fin (∑ k, warblerBlockSizes k)) → Fin (counts i) →
      (Fin (∑ k, warblerBlockSizes k) → ℝ) := fun i _ x ↦ if i = x then (2 : ℝ) / 5 else 1 / 5
  have hp_nn : ∀ i j x, 0 ≤ pLOO i j x := fun i j x ↦ by dsimp only [pLOO]; split_ifs <;> norm_num
  have hp_sum : ∀ i j, ∑ x, pLOO i j x = 1 := fun i j ↦ by
    dsimp only [pLOO]
    have hcongr : ∑ x : Fin (∑ k, warblerBlockSizes k), (if i = x then (2 : ℝ) / 5 else 1 / 5) =
        ∑ y : Fin 4, (if e i = y then (2 : ℝ) / 5 else 1 / 5) :=
      Fintype.sum_equiv e _ _ fun x ↦ by simp only [e.apply_eq_iff_eq]
    rw [hcongr, Fin.sum_univ_four]
    rcases fin4_val_cases (e i) with h | h | h | h <;> simp [h] <;> norm_num
  have hcnt_pos : 0 < ∑ j : Fin (∑ k, warblerBlockSizes k), counts j := by
    have hsum : ∑ j, counts j = 882 := by simpa [counts, Equiv.sum_comp e] using sum_warblerCounts
    omega
  have hwb_sum : ∑ i, warblerWeightBird counts i = 1 := sum_warblerWeightBird hcnt_pos
  have hmono : Monotone (fun b ↦ cvNonRewardRate counts (warblerWeightBird counts) binaryInclReward
      (fun p ↦ compositeClassifier warblerBlockSizes p
        (compositePropOptCount warblerBlockSizes p (b / 2) b)) pLOO) := by
    have hrat := monotone_cvNonRewardRate_ratio_binaryIncl warblerBlockSizes counts
      (warblerWeightBird counts) (warblerWeightBird_nonneg counts) pLOO hp_nn hp_sum
      (ε := (1 / 2 : ℝ)) (by norm_num)
    simpa [one_div, mul_comm, div_eq_mul_inv] using hrat
  have hzero_a : ∀ a ≥ 0, ∀ b : ℝ,
      cvNonRewardRate counts (warblerWeightSpec 4)
        (binaryBlockExactReward (adjacentBlockOf warblerBlockSizes))
        (fun p ↦ compositeClassifier warblerBlockSizes p
          (compositePropOptCount warblerBlockSizes p 0 b)) pLOO ≤
      cvNonRewardRate counts (warblerWeightSpec 4)
        (binaryBlockExactReward (adjacentBlockOf warblerBlockSizes))
        (fun p ↦ compositeClassifier warblerBlockSizes p
          (compositePropOptCount warblerBlockSizes p a b)) pLOO := fun _ ha b ↦
    cvNonRewardRate_zero_a_le warblerBlockSizes counts (warblerWeightSpec 4)
      (warblerWeightSpec_nonneg 4) pLOO hp_nn ha b
  have hblock_le : ∀ i j k, blockProb warblerBlockSizes (pLOO i j) k ≤ 4 / 5 := fun i j k ↦ by
    have hPsum : ∑ l : Fin 3, blockProb warblerBlockSizes (pLOO i j) l = 1 := by
      rw [sum_blockProb_eq_sum, hp_sum i j]
    have hl_ge : ∀ l : Fin 3, 1 / 5 ≤ blockProb warblerBlockSizes (pLOO i j) l := fun l ↦ by
      have hkpos : 0 < warblerBlockSizes l := by fin_cases l <;> decide
      let t0 : Fin (warblerBlockSizes l) := ⟨0, hkpos⟩
      have hterm : (1 / 5 : ℝ) ≤ withinBlockPosterior warblerBlockSizes (pLOO i j) l t0 := by
        rw [withinBlockPosterior_apply]; dsimp only [pLOO]; split_ifs <;> norm_num
      rw [blockProb_apply]
      exact hterm.trans (Finset.single_le_sum
        (fun t _ ↦ withinBlockPosterior_nonneg (hp_nn i j) l t) (Finset.mem_univ t0))
    have h0 := hl_ge 0; have h1 := hl_ge 1; have h2 := hl_ge 2
    rw [Fin.sum_univ_three] at hPsum
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    rcases hk with rfl | rfl | rfl <;> linarith
  have hord_le : ∀ i j k t,
      blockOrderedDesc warblerBlockSizes (pLOO i j) k t ≤ 2 / 5 := fun i j k t ↦ by
    rw [blockOrderedDesc_apply, orderedDesc_apply, withinBlockPosterior_apply]
    dsimp only [pLOO]; split_ifs <;> norm_num
  have hopt_empty : ∀ b : ℝ, 2 < b → ∀ i j k,
      compositePropOptCount warblerBlockSizes (pLOO i j) (b / 2) b k = 0 := fun b hb i j k ↦ by
    have hP0 := blockProb_nonneg (hp_nn i j) k
    have hlow : (2 / 5 : ℝ) < (1 - blockProb warblerBlockSizes (pLOO i j) k) * b := by
      nlinarith [hblock_le i j k]
    refine Nat.le_zero.mp ?_
    rw [compositePropOptCount_apply, max_le_iff]
    refine ⟨?_, Finset.sup_le fun t ht ↦ ?_⟩
    · split_ifs with hk _
      · exfalso; linarith [hord_le i j k ⟨0, hk⟩]
      all_goals exact le_rfl
    · exfalso; have hcost := (Finset.mem_filter.mp ht).2.2
      have hPa : 0 ≤ blockProb warblerBlockSizes (pLOO i j) k * (b / 2) :=
        mul_nonneg hP0 (div_nonneg (by linarith) (by norm_num))
      linarith [hord_le i j k t]
  have hbdd : BddAbove {b : ℝ | 0 ≤ b ∧ cvNonRewardRate counts (warblerWeightBird counts)
      binaryInclReward (fun p ↦ compositeClassifier warblerBlockSizes p
        (compositePropOptCount warblerBlockSizes p (b / 2) b)) pLOO ≤ (1 / 20 : ℝ)} := by
    refine ⟨2, fun b ⟨_, hle⟩ ↦ ?_⟩
    by_contra hgt; push Not at hgt
    have hrate1 : cvNonRewardRate counts (warblerWeightBird counts) binaryInclReward
        (fun p ↦ compositeClassifier warblerBlockSizes p
          (compositePropOptCount warblerBlockSizes p (b / 2) b)) pLOO = 1 :=
      cvNonRewardRate_eq_one_of_zero _ _ _ _ _ fun i j ↦ by
        have hcount0 : compositePropOptCount warblerBlockSizes (pLOO i j) (b / 2) b = 0 := by
          ext k; exact hopt_empty b hgt i j k
        rw [hcount0, compositeClassifier_zero, binaryInclReward_apply]; simp
    linarith
  have hmem_one : (1 / 5 : ℝ) ∈ {b : ℝ | 0 ≤ b ∧ cvNonRewardRate counts (warblerWeightBird counts)
      binaryInclReward (fun p ↦ compositeClassifier warblerBlockSizes p
        (compositePropOptCount warblerBlockSizes p (b / 2) b)) pLOO ≤ (1 / 20 : ℝ)} := by
    refine ⟨by norm_num, ?_⟩
    have hfull : ∀ i j,
        compositePropOptCount warblerBlockSizes (pLOO i j) ((1 / 5 : ℝ) / 2) (1 / 5) =
          warblerBlockSizes := fun i j ↦ by
      ext k
      have hP0 := blockProb_nonneg (hp_nn i j) k
      have hP1 : blockProb warblerBlockSizes (pLOO i j) k ≤ 1 := by
        have hsumP := sum_blockProb_eq_sum warblerBlockSizes (pLOO i j)
        rw [hp_sum i j] at hsumP
        exact (Finset.single_le_sum (fun l _ ↦ blockProb_nonneg (hp_nn i j) l)
          (Finset.mem_univ k)).trans hsumP.le
      have hord_ge : ∀ t : Fin (warblerBlockSizes k),
          (1 / 5 : ℝ) ≤ blockOrderedDesc warblerBlockSizes (pLOO i j) k t := fun t ↦ by
        rw [blockOrderedDesc_apply, orderedDesc_apply, withinBlockPosterior_apply]
        dsimp only [pLOO]; split_ifs <;> norm_num
      have hcost_le : blockProb warblerBlockSizes (pLOO i j) k * ((1 / 5 : ℝ) / 2) +
          (1 - blockProb warblerBlockSizes (pLOO i j) k) * (1 / 5 : ℝ) ≤ 1 / 5 := by linarith
      have hkpos : 0 < warblerBlockSizes k := by fin_cases k <;> decide
      have hle := compositePropOptCount_le warblerBlockSizes (pLOO i j) ((1 / 5 : ℝ) / 2) (1 / 5) k
      have hge : warblerBlockSizes k ≤
          compositePropOptCount warblerBlockSizes (pLOO i j) ((1 / 5 : ℝ) / 2) (1 / 5) k := by
        let tlast : Fin (warblerBlockSizes k) :=
          ⟨warblerBlockSizes k - 1, Nat.sub_lt hkpos Nat.one_pos⟩
        rcases Nat.eq_zero_or_pos (tlast : ℕ) with ht0 | ht_pos
        · have hk1 : warblerBlockSizes k = 1 := by change warblerBlockSizes k - 1 = 0 at ht0; omega
          have hleft : 1 ≤ compositePropOptCount warblerBlockSizes (pLOO i j)
              ((1 / 5 : ℝ) / 2) (1 / 5) k := by
            rw [compositePropOptCount_apply]; refine le_max_of_le_left ?_
            rw [dite_eq_left hkpos, ite_eq_left (by linarith [hord_ge ⟨0, hkpos⟩])]
          omega
        · rw [compositePropOptCount_apply]
          have hmem_last : tlast ∈ Finset.filter (fun s : Fin (warblerBlockSizes k) ↦
              1 ≤ s.1 ∧ blockProb warblerBlockSizes (pLOO i j) k * ((1 / 5 : ℝ) / 2) +
                (1 - blockProb warblerBlockSizes (pLOO i j) k) * (1 / 5 : ℝ) ≤
                blockOrderedDesc warblerBlockSizes (pLOO i j) k s) Finset.univ :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ tlast, ht_pos, hcost_le.trans (hord_ge tlast)⟩
          have hsup := Finset.le_sup (f := fun s : Fin (warblerBlockSizes k) ↦ s.1 + 1) hmem_last
          have hlast_eq : tlast.1 + 1 = warblerBlockSizes k := by
            change warblerBlockSizes k - 1 + 1 = _; omega
          exact le_trans (hlast_eq.symm.le.trans hsup) (le_max_right _ _)
      exact le_antisymm hle hge
    have hrate0 : cvNonRewardRate counts (warblerWeightBird counts) binaryInclReward
        (fun p ↦ compositeClassifier warblerBlockSizes p
          (compositePropOptCount warblerBlockSizes p ((1 / 5 : ℝ) / 2) (1 / 5))) pLOO = 0 := by
      rw [cvNonRewardRate_def, cvRewardRate_def]
      have hterm : ∀ i, ∀ j : Fin (counts i), binaryInclReward
          (compositeClassifier warblerBlockSizes (pLOO i j)
            (compositePropOptCount warblerBlockSizes (pLOO i j) ((1 / 5 : ℝ) / 2) (1 / 5))) i = 1 :=
        fun i j ↦ by rw [hfull i j, compositeClassifier_blockSizes, binaryInclReward_apply]; simp
      have hcnt_each : ∀ i, (counts i : ℝ) ≠ 0 := fun i ↦ Nat.cast_ne_zero.mpr (by
        dsimp only [counts]
        rcases fin4_val_cases (e i) with h | h | h | h <;> simp [h, warblerCounts])
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        div_mul_cancel₀ _ (hcnt_each _), hwb_sum, sub_self]
    linarith
  exact ⟨π_real, z, θ, pLOO, (1 / 20 : ℝ), hπ_pos, hπ_sum, hS, mvnLikelihood_le_of_posDef z hS,
    hwb_sum, sum_warblerWeightSpec, sum_warblerWeightRare hπ_pos, hp_nn, hp_sum, by norm_num,
    by norm_num, hmono, hzero_a,
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 5) (le_csSup hbdd hmem_one)⟩

end Witnesses

end Papers.arxiv_2202_14011

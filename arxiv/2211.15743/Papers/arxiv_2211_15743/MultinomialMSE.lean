module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dong Li, Ruoming Jin, Zhenming Liu, Bin
   Ren, Jing Gao, Zhi Liu, "Towards Reliable Item Sampling for Recommendation Evaluation",
   arXiv:2211.15743 (v3), https://arxiv.org/abs/2211.15743. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_15743.RankSamplingDefs
public import TauCeti.Probability.Distributions.Categorical.Basic
public import TauCeti.Probability.Distributions.Multinomial.Moments

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import TauCeti.Probability.Distributions.Multinomial.Sampling

/-!
# Mean Squared Error Decomposition and Multinomial Variance Reduction

Expectation, bias-variance MSE decomposition, Jensen upper bounds, and multinomial reduction of
the conditional stratum variance term $\mathcal{L}_2$ for item-sampling top-$K$ evaluation,
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2211_15743.integral_sum_mul_multinomialMeasure`,
  `Papers.arxiv_2211_15743.variance_sum_mul_multinomialMeasure`:
  mean and variance of linear combinations of multinomial counts (`sec:app_linear`,
  `eq:A_equation`).
- `Papers.arxiv_2211_15743.integral_empSampledDist`,
  `Papers.arxiv_2211_15743.integral_sampledEstimator`,
  `Papers.arxiv_2211_15743.integral_sampledEstimator_eq_sum_integral_empSampledDist`,
  `Papers.arxiv_2211_15743.mse_eq_bias_sq_add_variance`,
  `Papers.arxiv_2211_15743.mse_eq_last0`,
  `Papers.arxiv_2211_15743.integral_globalMetric_eq`,
  `Papers.arxiv_2211_15743.mse_eq_last0_expectation`,
  `Papers.arxiv_2211_15743.bias_sq_le_biasLoss`,
  `Papers.arxiv_2211_15743.variance_sampledEstimator_le_strata`:
  unbiasedness of expected sampled distribution, exact bias-variance MSE decompositions (including
  the $\mathbb{E}[\widehat{T} - \mathbb{E}T]^2$ formulation), and Jensen bounds on bias and strata
  fluctuations (`sec:newestimator`, `eq:t_et`, `eq:last0`).
- `Papers.arxiv_2211_15743.strataVariance_eq_condVar`,
  `Papers.arxiv_2211_15743.mse_le_biasLoss_add_strataVarianceLoss`,
  `Papers.arxiv_2211_15743.mse_le_totalLoss`,
  `Papers.arxiv_2211_15743.strataVarianceLoss_eq_total_condVar_of_pos`:
  multinomial variance reduction per nonempty stratum and final MSE upper bounds (`sec:analysisl2`,
  `sec:l2_re`, `eq:L2`).
- `Papers.arxiv_2211_15743.expected_sampledRecallAtK_ne_recallAtK`,
  `Papers.arxiv_2211_15743.erratum_strataVarianceLoss_lt_unweightedVarianceLoss`,
  `Papers.arxiv_2211_15743.mse_hypotheses_nonvacuous`:
  inconsistency witness (`Recall_S@1 ≠ Recall@1`), counterexample for unoccupied rank strata
  (`P(R) = 0`), and joint non-vacuity witness.

## Source correspondence

- `arXiv:2211.15743v3`, Section 3 (`arxiv_text/estimator.tex`, `sec:newestimator`), equations
  `(eq:t_et)`, `(eq:last0)`, `(eq:L1)`, `(eq:L2)`, Section 3.1 (`sec:analysisl2`), and
  `arxiv_text/appendix.tex` (`sec:mse_re`, `eqn:last_1`, `sec:app_linear`, `eq:A_equation`,
  `sec:l2_re`).
-/

public section

namespace Papers.arxiv_2211_15743

open MeasureTheory ProbabilityTheory Convexity TauCeti.Probability
open scoped NNReal

noncomputable section

section MultinomialLinearMoments

private lemma memLp_two_cast_apply_multinomialMeasure {ι : Type*} [Fintype ι]
    (m : ℕ) (p : StdSimplex NNReal ι) (i : ι) :
    MemLp (fun k : ι → ℕ ↦ (k i : ℝ)) 2 (multinomialMeasure m p) := by
  have hm : Measurable (fun k : ι → ℕ ↦ (k i : ℝ)) := by fun_prop
  exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2
    (integrable_multinomialMeasure _ m p)

private lemma measurable_sum_mul_multinomial {ι : Type*} [Fintype ι] (w : ι → ℝ) :
    Measurable (fun k : ι → ℕ ↦ ∑ i : ι, w i * (k i : ℝ)) := by
  fun_prop

/-- Expectation of a linear combination of multinomial counts (`sec:app_linear`). -/
theorem integral_sum_mul_multinomialMeasure {ι : Type*} [Fintype ι]
    (m : ℕ) (p : StdSimplex NNReal ι) (w : ι → ℝ) :
    ∫ k : ι → ℕ, ∑ i : ι, w i * (k i : ℝ) ∂(multinomialMeasure m p) =
      (m : ℝ) * ∑ i : ι, w i * (p.weights i : ℝ) := by
  rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_multinomialMeasure _ m p]
  simp_rw [integral_const_mul, integral_cast_apply_multinomialMeasure]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Variance of a linear combination of multinomial counts (`eq:A_equation`). -/
theorem variance_sum_mul_multinomialMeasure {ι : Type*} [Fintype ι]
    (m : ℕ) (p : StdSimplex NNReal ι) (w : ι → ℝ) :
    Var[fun k : ι → ℕ ↦ ∑ i : ι, w i * (k i : ℝ); multinomialMeasure m p] =
      (m : ℝ) * (∑ i : ι, w i ^ 2 * (p.weights i : ℝ) -
        (∑ i : ι, w i * (p.weights i : ℝ)) ^ 2) := by
  classical
  let _ := isProbabilityMeasure_multinomialMeasure m p
  have hmem : ∀ i : ι,
      MemLp (fun k : ι → ℕ ↦ w i * (k i : ℝ)) 2 (multinomialMeasure m p) :=
    fun i ↦ (memLp_two_cast_apply_multinomialMeasure m p i).const_mul (w i)
  rw [variance_fun_sum hmem]
  simp_rw [covariance_const_mul_left, covariance_const_mul_right,
    covariance_cast_apply_multinomialMeasure]
  have hterm : ∀ i j : ι,
      w i * (w j * ((m : ℝ) * ((if i = j then (p.weights i : ℝ) else 0) -
        (p.weights i : ℝ) * (p.weights j : ℝ)))) =
      (m : ℝ) * ((if i = j then w i ^ 2 * (p.weights i : ℝ) else 0) -
        (w i * (p.weights i : ℝ)) * (w j * (p.weights j : ℝ))) := by
    intro i j
    split_ifs with hij
    · subst hij; ring
    · ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have hdiag :
      (∑ i : ι, ∑ j : ι, if i = j then w i ^ 2 * (p.weights i : ℝ) else 0) =
        ∑ i : ι, w i ^ 2 * (p.weights i : ℝ) :=
    Finset.sum_congr rfl fun i _ ↦ by simp
  have hoff :
      (∑ i : ι, ∑ j : ι, (w i * (p.weights i : ℝ)) * (w j * (p.weights j : ℝ))) =
        (∑ i : ι, w i * (p.weights i : ℝ)) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
  rw [hdiag, hoff]

/-- Expectation of a linear combination of any random vector having a multinomial law. -/
theorem integral_sum_mul_of_hasLaw_multinomial {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [Fintype ι] {m : ℕ} {p : StdSimplex NNReal ι}
    {X : Ω → ι → ℕ} (hX : HasLaw X (multinomialMeasure m p) μ) (w : ι → ℝ) :
    ∫ ω, ∑ i : ι, w i * (X ω i : ℝ) ∂μ = (m : ℝ) * ∑ i : ι, w i * (p.weights i : ℝ) := by
  let f : (ι → ℕ) → ℝ := fun k ↦ ∑ i : ι, w i * (k i : ℝ)
  have hf : AEStronglyMeasurable f (multinomialMeasure m p) :=
    (measurable_sum_mul_multinomial w).aestronglyMeasurable
  change μ[f ∘ X] = _
  rw [hX.integral_comp hf]
  exact integral_sum_mul_multinomialMeasure m p w

/-- Variance of a linear combination of any random vector having a multinomial law. -/
theorem variance_sum_mul_of_hasLaw_multinomial {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [Fintype ι] {m : ℕ} {p : StdSimplex NNReal ι}
    {X : Ω → ι → ℕ} (hX : HasLaw X (multinomialMeasure m p) μ) (w : ι → ℝ) :
    Var[fun ω ↦ ∑ i : ι, w i * (X ω i : ℝ); μ] =
      (m : ℝ) * (∑ i : ι, w i ^ 2 * (p.weights i : ℝ) -
        (∑ i : ι, w i * (p.weights i : ℝ)) ^ 2) := by
  let f : (ι → ℕ) → ℝ := fun k ↦ ∑ i : ι, w i * (k i : ℝ)
  have hf : Measurable f := measurable_sum_mul_multinomial w
  have hfX : AEMeasurable (fun ω ↦ f (X ω)) μ := hf.aemeasurable.comp_aemeasurable hX.aemeasurable
  change Var[fun ω ↦ f (X ω); μ] = _
  rw [← covariance_self hfX, hX.covariance_fun_comp hf.aemeasurable hf.aemeasurable,
    covariance_self hf.aemeasurable]
  exact variance_sum_mul_multinomialMeasure m p w

end MultinomialLinearMoments

section BiasVarianceMSE

private lemma memLp_two_comp_rank {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {n : ℕ} {Y : Ω → Fin n} (hY : AEMeasurable Y μ) (x : Fin n → ℝ) :
    MemLp (fun ω ↦ x (Y ω)) 2 μ := by
  have hm : AEStronglyMeasurable (fun ω ↦ x (Y ω)) μ :=
    ((measurable_of_countable x).comp_aemeasurable hY).aestronglyMeasurable
  refine MemLp.of_bound hm (∑ j : Fin n, ‖x j‖) ?_
  filter_upwards with ω
  exact Finset.single_le_sum (f := fun j : Fin n ↦ ‖x j‖) (fun _ _ ↦ norm_nonneg _)
    (Finset.mem_univ (Y ω))

/-- The sampled estimator `sampledEstimator (fun u ↦ r u ω) x` is in `L^2(μ)`. -/
theorem memLp_two_sampledEstimator {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {M N n : ℕ} {hN : 2 ≤ N} {hn : 1 ≤ n}
    {R : Fin M → Fin N} {r : Fin M → Ω → Fin n}
    (hr_law : ∀ u, HasLaw (r u) (categoricalMeasure (condRankSimplex N n hN hn (R u))) μ)
    (x : Fin n → ℝ) :
    MemLp (fun ω ↦ sampledEstimator (fun u ↦ r u ω) x) 2 μ := by
  simp_rw [sampledEstimator_def]
  refine MemLp.const_mul ?_ (1 / (M : ℝ))
  exact memLp_finsetSum Finset.univ fun u _ ↦
    memLp_two_comp_rank (hr_law u).aemeasurable x

/-- Expectation of the sampled metric estimator (`eq:t_et`). -/
theorem integral_sampledEstimator {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M N n : ℕ} {hN : 2 ≤ N} {hn : 1 ≤ n}
    (R : Fin M → Fin N) {r : Fin M → Ω → Fin n}
    (hr_law : ∀ u, HasLaw (r u) (categoricalMeasure (condRankSimplex N n hN hn (R u))) μ)
    (x : Fin n → ℝ) :
    μ[fun ω ↦ sampledEstimator (fun u ↦ r u ω) x] =
      ∑ j : Fin n, expectedSampledDist hN (empRankDist R) j * x j := by
  simp_rw [sampledEstimator_def]
  rw [integral_const_mul,
    integral_finsetSum Finset.univ fun u _ ↦
      (memLp_two_comp_rank (hr_law u).aemeasurable x).integrable one_le_two]
  have hu : ∀ u : Fin M,
      ∫ ω, x (r u ω) ∂μ = ∑ j : Fin n, condRankProb hN (R u) j * x j := by
    intro u
    have hcomp := (hr_law u).integral_comp
      ((measurable_of_countable x).aestronglyMeasurable
        (μ := categoricalMeasure (condRankSimplex N n hN hn (R u))))
    change (∫ ω, x (r u ω) ∂μ) = _ at hcomp
    rw [hcomp, integral_categoricalMeasure]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [smul_eq_mul]
  simp_rw [hu]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpull :
      (1 / (M : ℝ)) * ∑ u : Fin M, condRankProb hN (R u) j * x j =
        ((1 / (M : ℝ)) * ∑ u : Fin M, condRankProb hN (R u) j) * x j := by
    rw [← Finset.sum_mul, mul_assoc]
  rw [hpull]
  have hgm := globalMetric_eq_sum_empRankDist (fun k ↦ condRankProb hN k j) R
  rw [globalMetric_def] at hgm
  rw [hgm, expectedSampledDist_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- Unbiasedness of the empirical sampled rank distribution (`eq:t_et`):
$\mathbb{E}[\tilde{P}(r)] = P(r)$. -/
theorem integral_empSampledDist {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M N n : ℕ} {hN : 2 ≤ N} {hn : 1 ≤ n}
    (R : Fin M → Fin N) {r : Fin M → Ω → Fin n}
    (hr_law : ∀ u, HasLaw (r u) (categoricalMeasure (condRankSimplex N n hN hn (R u))) μ)
    (j : Fin n) :
    μ[fun ω ↦ empSampledDist (fun u ↦ r u ω) j] = expectedSampledDist hN (empRankDist R) j := by
  have heq : (fun ω ↦ empSampledDist (fun u ↦ r u ω) j) =
      fun ω ↦ sampledEstimator (fun u ↦ r u ω) (fun j' ↦ if j' = j then (1 : ℝ) else 0) := by
    ext ω
    rw [empSampledDist_def, sampledEstimator_def, Finset.card_filter]
    simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, one_div]
    ring
  rw [heq, integral_sampledEstimator R hr_law]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Expectation of the sampled estimator in terms of $\mathbb{E}[\tilde{P}(r)]$ (`eq:t_et`). -/
theorem integral_sampledEstimator_eq_sum_integral_empSampledDist {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {M N n : ℕ} {hN : 2 ≤ N} {hn : 1 ≤ n}
    (R : Fin M → Fin N) {r : Fin M → Ω → Fin n}
    (hr_law : ∀ u, HasLaw (r u) (categoricalMeasure (condRankSimplex N n hN hn (R u))) μ)
    (x : Fin n → ℝ) :
    μ[fun ω ↦ sampledEstimator (fun u ↦ r u ω) x] =
      ∑ j : Fin n, μ[fun ω ↦ empSampledDist (fun u ↦ r u ω) j] * x j := by
  rw [integral_sampledEstimator R hr_law x]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_empSampledDist R hr_law j]

/-- Bias-variance decomposition of the MSE of the sampled metric estimator (`eq:last0`). -/
theorem mse_eq_bias_sq_add_variance {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M N n : ℕ} {hN : 2 ≤ N} {hn : 1 ≤ n}
    (R : Fin M → Fin N) {r : Fin M → Ω → Fin n}
    (hr_law : ∀ u, HasLaw (r u) (categoricalMeasure (condRankSimplex N n hN hn (R u))) μ)
    (metric : Fin N → ℝ) (x : Fin n → ℝ) :
    ∫ ω, (sampledEstimator (fun u ↦ r u ω) x - globalMetric metric R) ^ 2 ∂μ =
      (μ[fun ω ↦ sampledEstimator (fun u ↦ r u ω) x] - globalMetric metric R) ^ 2 +
        Var[fun ω ↦ sampledEstimator (fun u ↦ r u ω) x; μ] := by
  let T : Ω → ℝ := fun ω ↦ sampledEstimator (fun u ↦ r u ω) x
  let c : ℝ := globalMetric metric R
  have hT : MemLp T 2 μ := memLp_two_sampledEstimator hr_law x
  have hTc : MemLp (fun ω ↦ T ω - c) 2 μ := hT.sub (memLp_const c)
  have hvar := variance_eq_sub hTc
  rw [variance_sub_const hT.aestronglyMeasurable c] at hvar
  have hint : μ[fun ω ↦ T ω - c] = μ[T] - c := by
    rw [integral_sub (hT.integrable one_le_two) (integrable_const c), integral_const]
    simp
  rw [hint] at hvar
  change Var[T; μ] = (∫ ω, (T ω - c) ^ 2 ∂μ) - (μ[T] - c) ^ 2 at hvar
  linarith

/-- Exact double-sum MSE decomposition matching `(eq:last0)` and `(eqn:last_1)`. -/
theorem mse_eq_last0 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M N n : ℕ} {hN : 2 ≤ N} {hn : 1 ≤ n}
    (R : Fin M → Fin N) {r : Fin M → Ω → Fin n}
    (hr_law : ∀ u, HasLaw (r u) (categoricalMeasure (condRankSimplex N n hN hn (R u))) μ)
    (metric : Fin N → ℝ) (x : Fin n → ℝ) :
    ∫ ω, (sampledEstimator (fun u ↦ r u ω) x - ∑ k : Fin N, empRankDist R k * metric k) ^ 2 ∂μ =
      (∑ j : Fin n, ∑ k : Fin N, condRankProb hN k j * empRankDist R k * x j -
        ∑ k : Fin N, empRankDist R k * metric k) ^ 2 +
      ∫ ω, (∑ j : Fin n, ∑ k : Fin N,
          condRankEmpDist R (fun u ↦ r u ω) k j * empRankDist R k * x j -
        ∑ j : Fin n, ∑ k : Fin N,
          condRankProb hN k j * empRankDist R k * x j) ^ 2 ∂μ := by
  let T : Ω → ℝ := fun ω ↦ sampledEstimator (fun u ↦ r u ω) x
  have hT : MemLp T 2 μ := memLp_two_sampledEstimator hr_law x
  have hbias :
      μ[T] = ∑ j : Fin n, ∑ k : Fin N, condRankProb hN k j * empRankDist R k * x j := by
    rw [integral_sampledEstimator R hr_law x]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [expectedSampledDist_def, Finset.sum_mul]
  have hvar : Var[T; μ] = ∫ ω, (∑ j : Fin n, ∑ k : Fin N,
      condRankEmpDist R (fun u ↦ r u ω) k j * empRankDist R k * x j -
    ∑ j : Fin n, ∑ k : Fin N, condRankProb hN k j * empRankDist R k * x j) ^ 2 ∂μ := by
    rw [variance_eq_integral hT.aemeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hTω : T ω = ∑ j : Fin n, ∑ k : Fin N,
        condRankEmpDist R (fun u ↦ r u ω) k j * empRankDist R k * x j := by
      dsimp only [T]
      rw [sampledEstimator_eq_sum_empSampledDist]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [empSampledDist_eq_sum_empRankDist_mul_condRankEmpDist R, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    dsimp only
    rw [hTω, hbias]
  rw [← globalMetric_eq_sum_empRankDist metric R,
    mse_eq_bias_sq_add_variance R hr_law metric x, hbias, hvar]

/-- Expectation of the deterministic global metric written as a rank-weighted sum. -/
theorem integral_globalMetric_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M N : ℕ} (metric : Fin N → ℝ) (R : Fin M → Fin N) :
    μ[fun _ : Ω ↦ globalMetric metric R] = ∑ k : Fin N, empRankDist R k * metric k := by
  rw [integral_const]
  simp [globalMetric_eq_sum_empRankDist]

/-- Exact double-sum MSE decomposition around $\mathbb{E}[T]$ (`eq:last0`, `eqn:last_1`). -/
theorem mse_eq_last0_expectation {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M N n : ℕ} {hN : 2 ≤ N} {hn : 1 ≤ n}
    (R : Fin M → Fin N) {r : Fin M → Ω → Fin n}
    (hr_law : ∀ u, HasLaw (r u) (categoricalMeasure (condRankSimplex N n hN hn (R u))) μ)
    (metric : Fin N → ℝ) (x : Fin n → ℝ) :
    ∫ ω, (sampledEstimator (fun u ↦ r u ω) x - μ[fun _ ↦ globalMetric metric R]) ^ 2 ∂μ =
      (∑ j : Fin n, ∑ k : Fin N, condRankProb hN k j * empRankDist R k * x j -
        ∑ k : Fin N, empRankDist R k * metric k) ^ 2 +
      ∫ ω, (∑ j : Fin n, ∑ k : Fin N,
          condRankEmpDist R (fun u ↦ r u ω) k j * empRankDist R k * x j -
        ∑ j : Fin n, ∑ k : Fin N,
          condRankProb hN k j * empRankDist R k * x j) ^ 2 ∂μ := by
  rw [integral_globalMetric_eq metric R]
  exact mse_eq_last0 R hr_law metric x

private lemma sum_sq_jensen {M N : ℕ} (hM : 1 ≤ M) (R : Fin M → Fin N) (f : Fin N → ℝ) :
    (∑ k : Fin N, empRankDist R k * f k) ^ 2 ≤ ∑ k : Fin N, empRankDist R k * f k ^ 2 := by
  have hconv : ConvexOn ℝ Set.univ (fun t : ℝ ↦ t ^ 2) := Even.convexOn_pow (by decide : Even 2)
  have hj := hconv.map_sum_le (t := Finset.univ) (w := empRankDist R) (p := f)
    (fun k _ ↦ empRankDist_nonneg R k) (sum_empRankDist_eq_one hM R) (fun _ _ ↦ Set.mem_univ _)
  simpa only [smul_eq_mul] using hj

/-- Jensen's inequality bound on the squared bias term (`estimator.tex:67-70`). -/
theorem bias_sq_le_biasLoss {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M N n : ℕ} (hM : 1 ≤ M) {hN : 2 ≤ N} {hn : 1 ≤ n}
    (R : Fin M → Fin N) {r : Fin M → Ω → Fin n}
    (hr_law : ∀ u, HasLaw (r u) (categoricalMeasure (condRankSimplex N n hN hn (R u))) μ)
    (metric : Fin N → ℝ) (x : Fin n → ℝ) :
    (μ[fun ω ↦ sampledEstimator (fun u ↦ r u ω) x] - globalMetric metric R) ^ 2 ≤
      biasLoss hN (empRankDist R) metric x := by
  rw [integral_sampledEstimator R hr_law x, globalMetric_eq_sum_empRankDist]
  have hexp :
      ∑ j : Fin n, expectedSampledDist hN (empRankDist R) j * x j =
        ∑ k : Fin N, empRankDist R k * ∑ j : Fin n, condRankProb hN k j * x j := by
    simp_rw [expectedSampledDist_def, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexp, ← Finset.sum_sub_distrib]
  have hdiff :
      (∑ k : Fin N, (empRankDist R k * ∑ j : Fin n, condRankProb hN k j * x j -
          empRankDist R k * metric k)) =
        ∑ k : Fin N, empRankDist R k * (∑ j : Fin n, condRankProb hN k j * x j - metric k) :=
    Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hdiff, biasLoss_def]
  exact sum_sq_jensen hM R fun k ↦ ∑ j : Fin n, condRankProb hN k j * x j - metric k

private lemma sampledEstimator_sub_integral_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M N n : ℕ} {hN : 2 ≤ N} {hn : 1 ≤ n}
    (R : Fin M → Fin N) {r : Fin M → Ω → Fin n}
    (hr_law : ∀ u, HasLaw (r u) (categoricalMeasure (condRankSimplex N n hN hn (R u))) μ)
    (x : Fin n → ℝ) (ω : Ω) :
    sampledEstimator (fun u ↦ r u ω) x - μ[fun ω' ↦ sampledEstimator (fun u ↦ r u ω') x] =
      ∑ k : Fin N, empRankDist R k *
        ∑ j : Fin n, (condRankEmpDist R (fun u ↦ r u ω) k j - condRankProb hN k j) * x j := by
  rw [sampledEstimator_eq_sum_empSampledDist, integral_sampledEstimator R hr_law x]
  simp_rw [empSampledDist_eq_sum_empRankDist_mul_condRankEmpDist R, expectedSampledDist_def,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; rw [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma memLp_two_strataFluctuation {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {M N n : ℕ} (hN : 2 ≤ N)
    (R : Fin M → Fin N) {r : Fin M → Ω → Fin n} (hr_meas : ∀ u, AEMeasurable (r u) μ)
    (k : Fin N) (x : Fin n → ℝ) :
    MemLp (fun ω ↦
      ∑ j : Fin n, (condRankEmpDist R (fun u ↦ r u ω) k j - condRankProb hN k j) * x j) 2 μ := by
  classical
  let s := Finset.univ.filter fun u : Fin M ↦ R u = k
  have hmem_ind : ∀ u : Fin M, ∀ j : Fin n,
      MemLp (fun ω ↦ if r u ω = j then (1 : ℝ) else 0) 2 μ := by
    intro u j
    have hm : AEStronglyMeasurable (fun ω ↦ if r u ω = j then (1 : ℝ) else 0) μ :=
      ((Measurable.ite (measurableSet_singleton j) measurable_const
        measurable_const).comp_aemeasurable (hr_meas u)).aestronglyMeasurable
    exact MemLp.of_bound hm 1 (Filter.Eventually.of_forall fun ω ↦ by split_ifs <;> norm_num)
  have hmem_card : ∀ j : Fin n,
      MemLp (fun ω ↦ ((s.filter fun u ↦ r u ω = j).card : ℝ)) 2 μ := by
    intro j
    have heq : (fun ω ↦ ((s.filter fun u ↦ r u ω = j).card : ℝ)) =
        fun ω ↦ ∑ u ∈ s, if r u ω = j then (1 : ℝ) else 0 := by
      ext ω
      simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [heq]
    exact memLp_finsetSum s fun u _ ↦ hmem_ind u j
  have hmem_emp : ∀ j : Fin n, MemLp (fun ω ↦ condRankEmpDist R (fun u ↦ r u ω) k j) 2 μ := by
    intro j
    by_cases hs : s.card = 0
    · have heq : (fun ω ↦ condRankEmpDist R (fun u ↦ r u ω) k j) = fun _ ↦ 0 := by
        ext ω
        rw [condRankEmpDist_def]
        dsimp only
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hs h)]
      rw [heq]
      exact memLp_const 0
    · have heq : (fun ω ↦ condRankEmpDist R (fun u ↦ r u ω) k j) =
          fun ω ↦ ((s.filter fun u ↦ r u ω = j).card : ℝ) * (s.card : ℝ)⁻¹ := by
        ext ω
        rw [condRankEmpDist_def]
        dsimp only
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hs), div_eq_mul_inv]
      rw [heq]
      exact (hmem_card j).mul_const (s.card : ℝ)⁻¹
  exact memLp_finsetSum Finset.univ fun j _ ↦
    ((hmem_emp j).sub (memLp_const (condRankProb hN k j))).mul_const (x j)

/-- Jensen's inequality bound on the variance via conditional strata fluctuations
(`estimator.tex`). -/
theorem variance_sampledEstimator_le_strata {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M N n : ℕ} (hM : 1 ≤ M) {hN : 2 ≤ N} {hn : 1 ≤ n}
    (R : Fin M → Fin N) {r : Fin M → Ω → Fin n}
    (hr_law : ∀ u, HasLaw (r u) (categoricalMeasure (condRankSimplex N n hN hn (R u))) μ)
    (x : Fin n → ℝ) :
    Var[fun ω ↦ sampledEstimator (fun u ↦ r u ω) x; μ] ≤
      ∑ k : Fin N, empRankDist R k *
        ∫ ω, (∑ j : Fin n,
          (condRankEmpDist R (fun u ↦ r u ω) k j - condRankProb hN k j) * x j) ^ 2 ∂μ := by
  let T : Ω → ℝ := fun ω ↦ sampledEstimator (fun u ↦ r u ω) x
  let D : Fin N → Ω → ℝ := fun k ω ↦
    ∑ j : Fin n, (condRankEmpDist R (fun u ↦ r u ω) k j - condRankProb hN k j) * x j
  have hT : MemLp T 2 μ := memLp_two_sampledEstimator hr_law x
  have hD : ∀ k : Fin N, MemLp (D k) 2 μ :=
    fun k ↦ memLp_two_strataFluctuation hN R (fun u ↦ (hr_law u).aemeasurable) k x
  rw [variance_eq_integral hT.aemeasurable]
  have hpt : ∀ ω : Ω, (T ω - μ[T]) ^ 2 ≤ ∑ k : Fin N, empRankDist R k * (D k ω) ^ 2 := by
    intro ω
    rw [sampledEstimator_sub_integral_eq R hr_law x ω]
    exact sum_sq_jensen hM R (fun k ↦ D k ω)
  have hleft : Integrable (fun ω ↦ (T ω - μ[T]) ^ 2) μ := (hT.sub (memLp_const _)).integrable_sq
  have hterm : ∀ k : Fin N, Integrable (fun ω ↦ empRankDist R k * (D k ω) ^ 2) μ :=
    fun k ↦ (hD k).integrable_sq.const_mul (empRankDist R k)
  have hright : Integrable (fun ω ↦ ∑ k : Fin N, empRankDist R k * (D k ω) ^ 2) μ :=
    integrable_finsetSum Finset.univ fun k _ ↦ hterm k
  calc
    ∫ ω, (T ω - μ[T]) ^ 2 ∂μ ≤ ∫ ω, ∑ k : Fin N, empRankDist R k * (D k ω) ^ 2 ∂μ :=
      integral_mono hleft hright hpt
    _ = ∑ k : Fin N, ∫ ω, empRankDist R k * (D k ω) ^ 2 ∂μ :=
      integral_finsetSum Finset.univ fun k _ ↦ hterm k
    _ = ∑ k : Fin N, empRankDist R k * ∫ ω, (D k ω) ^ 2 ∂μ :=
      Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _

end BiasVarianceMSE

section MultinomialVarianceReduction

private lemma hasLaw_strataCounts_multinomial {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {M N n : ℕ} {hN : 2 ≤ N} {hn : 1 ≤ n}
    (R : Fin M → Fin N) {r : Fin M → Ω → Fin n}
    (hr_law : ∀ u, HasLaw (r u) (categoricalMeasure (condRankSimplex N n hN hn (R u))) μ)
    (hind : iIndepFun r μ) (k : Fin N) :
    HasLaw (fun ω (j : Fin n) ↦
        ((Finset.univ.filter fun u : Fin M ↦ R u = k).filter fun u ↦ r u ω = j).card)
      (multinomialMeasure (Finset.univ.filter fun u : Fin M ↦ R u = k).card
        (condRankSimplex N n hN hn k)) μ := by
  classical
  let J := {u : Fin M // R u = k}
  have hind_k : iIndepFun (fun u : J ↦ r u.1) μ := hind.precomp Subtype.val_injective
  have hX_k : ∀ u : J, HasLaw (r u.1) (categoricalMeasure (condRankSimplex N n hN hn k)) μ := by
    intro u
    simpa only [u.2] using hr_law u.1
  have hmulti := hind_k.hasLaw_card_filter_multinomialMeasure hX_k (Finset.univ : Finset J)
  have hcard :
      (Finset.univ : Finset J).card = (Finset.univ.filter fun u : Fin M ↦ R u = k).card := by
    simpa [J] using Fintype.card_subtype (fun u : Fin M ↦ R u = k)
  rw [hcard] at hmulti
  refine hmulti.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  funext j
  symm
  refine Finset.card_bij (fun u _ ↦ u.1) ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact ⟨u.2, hu⟩
  · intro u₁ _ u₂ _ h
    exact Subtype.ext h
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    exact ⟨⟨v, hv.1⟩, by simp [hv.2], rfl⟩

/-- Exact multinomial reduction of a nonempty stratum's variance contribution (`sec:analysisl2`). -/
theorem strataVariance_eq_condVar {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {M N n : ℕ} {hN : 2 ≤ N} {hn : 1 ≤ n}
    (R : Fin M → Fin N) {r : Fin M → Ω → Fin n}
    (hr_law : ∀ u, HasLaw (r u) (categoricalMeasure (condRankSimplex N n hN hn (R u))) μ)
    (hind : iIndepFun r μ) {k : Fin N} (hk : 0 < empRankDist R k) (x : Fin n → ℝ) :
    empRankDist R k * ∫ ω, (∑ j : Fin n,
        (condRankEmpDist R (fun u ↦ r u ω) k j - condRankProb hN k j) * x j) ^ 2 ∂μ =
      (1 / (M : ℝ)) * condVar hN k x := by
  classical
  let s := Finset.univ.filter fun u : Fin M ↦ R u = k
  have hs0 : s.card ≠ 0 := by
    intro hs
    rw [empRankDist_def] at hk
    change ((s.card : ℝ) / (M : ℝ)) > 0 at hk
    rw [hs, Nat.cast_zero, zero_div] at hk
    exact lt_irrefl 0 hk
  have hs_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hs0)
  let X : Ω → Fin n → ℕ := fun ω j ↦ (s.filter fun u ↦ r u ω = j).card
  have hX_law : HasLaw X (multinomialMeasure s.card (condRankSimplex N n hN hn k)) μ :=
    hasLaw_strataCounts_multinomial R hr_law hind k
  let Y : Ω → ℝ := fun ω ↦ ∑ j : Fin n, x j * (X ω j : ℝ)
  have hY_mean : μ[Y] = (s.card : ℝ) * ∑ j : Fin n, x j * condRankProb hN k j := by
    simpa [Y, condRankSimplex_weights_apply] using integral_sum_mul_of_hasLaw_multinomial hX_law x
  have hY_var : Var[Y; μ] = (s.card : ℝ) * condVar hN k x := by
    rw [condVar_def]
    simpa only [Y, condRankSimplex_weights_apply] using
      variance_sum_mul_of_hasLaw_multinomial hX_law x
  have hY_meas : AEMeasurable Y μ :=
    (measurable_sum_mul_multinomial x).aemeasurable.comp_aemeasurable hX_law.aemeasurable
  have hrew : ∀ ω : Ω,
      ∑ j : Fin n, (condRankEmpDist R (fun u ↦ r u ω) k j - condRankProb hN k j) * x j =
        (1 / (s.card : ℝ)) * (Y ω - μ[Y]) := by
    intro ω
    have hce : ∀ j : Fin n,
        condRankEmpDist R (fun u ↦ r u ω) k j = (X ω j : ℝ) / (s.card : ℝ) := by
      intro j
      rw [condRankEmpDist_def]
      dsimp only
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hs0)]
    simp_rw [hce, hY_mean, sub_mul, Finset.sum_sub_distrib]
    dsimp only [Y]
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      field_simp [hs_pos.ne']
  have hsq : ∀ ω : Ω,
      (∑ j : Fin n, (condRankEmpDist R (fun u ↦ r u ω) k j - condRankProb hN k j) * x j) ^ 2 =
        (1 / (s.card : ℝ) ^ 2) * (Y ω - μ[Y]) ^ 2 := fun ω ↦ by rw [hrew ω]; ring
  simp_rw [hsq]
  rw [integral_const_mul, ← variance_eq_integral hY_meas, hY_var, empRankDist_def]
  change ((s.card : ℝ) / (M : ℝ)) * ((1 / (s.card : ℝ) ^ 2) * ((s.card : ℝ) * condVar hN k x)) =
    (1 / (M : ℝ)) * condVar hN k x
  field_simp [hs_pos.ne']

/-- Exact identification of the Jensen variance sum with `strataVarianceLoss` (`sec:l2_re`). -/
theorem strataSum_eq_strataVarianceLoss {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {M N n : ℕ} {hN : 2 ≤ N} {hn : 1 ≤ n}
    (R : Fin M → Fin N) {r : Fin M → Ω → Fin n}
    (hr_law : ∀ u, HasLaw (r u) (categoricalMeasure (condRankSimplex N n hN hn (R u))) μ)
    (hind : iIndepFun r μ) (x : Fin n → ℝ) :
    ∑ k : Fin N, empRankDist R k * ∫ ω, (∑ j : Fin n,
        (condRankEmpDist R (fun u ↦ r u ω) k j - condRankProb hN k j) * x j) ^ 2 ∂μ =
      strataVarianceLoss M hN (empRankDist R) x := by
  rw [strataVarianceLoss_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs with hk
  · exact strataVariance_eq_condVar R hr_law hind hk x
  · have h0 : empRankDist R k = 0 := le_antisymm (not_lt.1 hk) (empRankDist_nonneg R k)
    rw [h0, zero_mul]

/-- MSE upper bound via `biasLoss` and exact `strataVarianceLoss`. -/
theorem mse_le_biasLoss_add_strataVarianceLoss {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M N n : ℕ} (hM : 1 ≤ M) {hN : 2 ≤ N} {hn : 1 ≤ n}
    (R : Fin M → Fin N) {r : Fin M → Ω → Fin n}
    (hr_law : ∀ u, HasLaw (r u) (categoricalMeasure (condRankSimplex N n hN hn (R u))) μ)
    (hind : iIndepFun r μ) (metric : Fin N → ℝ) (x : Fin n → ℝ) :
    ∫ ω, (sampledEstimator (fun u ↦ r u ω) x - globalMetric metric R) ^ 2 ∂μ ≤
      biasLoss hN (empRankDist R) metric x + strataVarianceLoss M hN (empRankDist R) x := by
  rw [mse_eq_bias_sq_add_variance R hr_law metric x]
  refine add_le_add (bias_sq_le_biasLoss hM R hr_law metric x) ?_
  calc
    Var[fun ω ↦ sampledEstimator (fun u ↦ r u ω) x; μ] ≤
        ∑ k : Fin N, empRankDist R k * ∫ ω, (∑ j : Fin n,
          (condRankEmpDist R (fun u ↦ r u ω) k j - condRankProb hN k j) * x j) ^ 2 ∂μ :=
      variance_sampledEstimator_le_strata hM R hr_law x
    _ = strataVarianceLoss M hN (empRankDist R) x :=
      strataSum_eq_strataVarianceLoss R hr_law hind x

/-- Final MSE upper bound `MSE ≤ ℒ = ℒ₁ + ℒ₂` (`sec:newestimator`, `eq:new_loss`). -/
theorem mse_le_totalLoss {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M N n : ℕ} (hM : 1 ≤ M) {hN : 2 ≤ N} {hn : 1 ≤ n}
    (R : Fin M → Fin N) {r : Fin M → Ω → Fin n}
    (hr_law : ∀ u, HasLaw (r u) (categoricalMeasure (condRankSimplex N n hN hn (R u))) μ)
    (hind : iIndepFun r μ) (metric : Fin N → ℝ) (x : Fin n → ℝ) :
    ∫ ω, (sampledEstimator (fun u ↦ r u ω) x - globalMetric metric R) ^ 2 ∂μ ≤
      totalLoss M hN (empRankDist R) metric x := by
  rw [totalLoss_def]
  exact (mse_le_biasLoss_add_strataVarianceLoss hM R hr_law hind metric x).trans
    (add_le_add le_rfl (strataVarianceLoss_le_unweightedVarianceLoss M hN hn (empRankDist R) x))

/-- When every global rank appears at least once (`P(R) > 0`), `strataVarianceLoss` equals
the paper's unweighted variance surrogate `ℒ₂` (`eq:L2`). -/
theorem strataVarianceLoss_eq_total_condVar_of_pos {M N n : ℕ} (hN : 2 ≤ N)
    (R : Fin M → Fin N) (hpos : ∀ k, 0 < empRankDist R k) (x : Fin n → ℝ) :
    strataVarianceLoss M hN (empRankDist R) x = unweightedVarianceLoss M hN x :=
  strataVarianceLoss_eq_unweightedVarianceLoss hN hpos x

end MultinomialVarianceReduction

section ErratumAndNonVacuity

private lemma condVar_fin2_eval {N : ℕ} (hN : 2 ≤ N) (k : Fin N) :
    condVar (n := 2) hN k (fun j ↦ (j.val : ℝ)) =
      (rankParam N hN k : ℝ) - (rankParam N hN k : ℝ) ^ 2 := by
  rw [condVar_def, Fin.sum_univ_two, Fin.sum_univ_two]
  have h1 : condRankProb hN k (1 : Fin 2) = (rankParam N hN k : ℝ) := by
    rw [condRankProb_eq]
    norm_num
  simp [h1]

/-- Erratum witness: when some global rank `R` has `P(R) = 0`, the exact strata variance term
`strataVarianceLoss` can be strictly smaller than `unweightedVarianceLoss` (`0 < 1/4`). -/
theorem erratum_strataVarianceLoss_lt_unweightedVarianceLoss :
    let R : Fin 1 → Fin 3 := fun _ ↦ 0
    let x : Fin 2 → ℝ := fun j ↦ (j.val : ℝ)
    strataVarianceLoss 1 (by omega) (empRankDist R) x <
      unweightedVarianceLoss (N := 3) 1 (by omega) x := by
  intro R x
  have hP0 : empRankDist R 0 = 1 := by rw [empRankDist_def]; simp [R]
  have hP1 : empRankDist R 1 = 0 := by rw [empRankDist_def]; simp [R]
  have hP2 : empRankDist R 2 = 0 := by rw [empRankDist_def]; simp [R]
  have hV0 : condVar (N := 3) (by omega) 0 x = 0 := by
    rw [condVar_fin2_eval (N := 3) (by omega) 0, rankParam_coe]; norm_num
  have hV1 : condVar (N := 3) (by omega) 1 x = 1 / 4 := by
    rw [condVar_fin2_eval (N := 3) (by omega) 1, rankParam_coe]; norm_num
  have hV2 : condVar (N := 3) (by omega) 2 x = 0 := by
    rw [condVar_fin2_eval (N := 3) (by omega) 2, rankParam_coe]; norm_num
  rw [strataVarianceLoss_def, unweightedVarianceLoss_def, Fin.sum_univ_three, Fin.sum_univ_three]
  rw [hP0, hP1, hP2, hV0, hV1, hV2]
  norm_num

/-- Joint non-vacuity witness for the probability measure, conditional categorical laws, mutual
independence, and MSE upper bounds on a non-degenerate model. -/
theorem mse_hypotheses_nonvacuous :
    let R : Fin 2 → Fin 3 := ![0, 1]
    let r : Fin 2 → (Fin 2 → Fin 2) → Fin 2 := fun u ω ↦ ω u
    let μ : Measure (Fin 2 → Fin 2) :=
      Measure.pi fun u ↦ categoricalMeasure (condRankSimplex 3 2 (by omega) (by omega) (R u))
    let metric : Fin 3 → ℝ := fun k ↦ (k.val : ℝ)
    let x : Fin 2 → ℝ := fun j ↦ (j.val : ℝ)
    IsProbabilityMeasure μ ∧
      (∀ u, HasLaw (r u) (categoricalMeasure (condRankSimplex 3 2 (by omega) (by omega) (R u)))
        μ) ∧
      iIndepFun r μ ∧
      (∫ ω, (sampledEstimator (fun u ↦ r u ω) x - globalMetric metric R) ^ 2 ∂μ ≤
        biasLoss (by omega) (empRankDist R) metric x +
          strataVarianceLoss 2 (by omega) (empRankDist R) x) ∧
      (∫ ω, (sampledEstimator (fun u ↦ r u ω) x - globalMetric metric R) ^ 2 ∂μ ≤
        totalLoss 2 (by omega) (empRankDist R) metric x) := by
  intro R r μ metric x
  have hprob : IsProbabilityMeasure μ := inferInstance
  have hlaw :
      ∀ u, HasLaw (r u) (categoricalMeasure (condRankSimplex 3 2 (by omega) (by omega) (R u)))
        μ :=
    fun u ↦ (measurePreserving_eval
      (fun u ↦ categoricalMeasure (condRankSimplex 3 2 (by omega) (by omega) (R u))) u).hasLaw
  have hind : iIndepFun r μ :=
    iIndepFun_pi
      (μ := fun u ↦ categoricalMeasure (condRankSimplex 3 2 (by omega) (by omega) (R u)))
      (fun _ ↦ aemeasurable_id)
  refine ⟨hprob, hlaw, hind, ?_, ?_⟩
  · exact mse_le_biasLoss_add_strataVarianceLoss (by omega) R hlaw hind metric x
  · exact mse_le_totalLoss (by omega) R hlaw hind metric x

/-- Inconsistency witness (`sec:problem`): even in expectation, `Recall_S@1` (`sampledRecallAtK`)
disagrees with the true global metric `Recall@1` (`3 / 4 ≠ 1 / 2`). -/
theorem expected_sampledRecallAtK_ne_recallAtK :
    let R : Fin 2 → Fin 3 := ![0, 1]
    let r : Fin 2 → (Fin 2 → Fin 2) → Fin 2 := fun u ω ↦ ω u
    let μ : Measure (Fin 2 → Fin 2) :=
      Measure.pi fun u ↦ categoricalMeasure (condRankSimplex 3 2 (by omega) (by omega) (R u))
    IsProbabilityMeasure μ ∧
      (∀ u, HasLaw (r u) (categoricalMeasure (condRankSimplex 3 2 (by omega) (by omega) (R u)))
        μ) ∧
      μ[fun ω ↦ sampledRecallAtK 1 (fun u ↦ r u ω)] = 3 / 4 ∧
      recallAtK 1 R = 1 / 2 ∧
      μ[fun ω ↦ sampledRecallAtK 1 (fun u ↦ r u ω)] ≠ recallAtK 1 R := by
  intro R r μ
  have hprob : IsProbabilityMeasure μ := inferInstance
  have hlaw :
      ∀ u, HasLaw (r u) (categoricalMeasure (condRankSimplex 3 2 (by omega) (by omega) (R u)))
        μ :=
    fun u ↦ (measurePreserving_eval
      (fun u ↦ categoricalMeasure (condRankSimplex 3 2 (by omega) (by omega) (R u))) u).hasLaw
  have hcond : ∀ k : Fin 3, condRankProb (n := 2) (by omega) k 0 =
      1 - (k.val : ℝ) / 2 := fun k ↦ by
    rw [condRankProb_eq, rankParam_coe]
    norm_num
  have hP0 : empRankDist R 0 = 1 / 2 := by
    rw [empRankDist_def]
    have hcard : (Finset.univ.filter fun u : Fin 2 ↦ R u = 0).card = 1 := by decide
    rw [hcard]
    norm_num
  have hP1 : empRankDist R 1 = 1 / 2 := by
    rw [empRankDist_def]
    have hcard : (Finset.univ.filter fun u : Fin 2 ↦ R u = 1).card = 1 := by decide
    rw [hcard]
    norm_num
  have hP2 : empRankDist R 2 = 0 := by
    rw [empRankDist_def]
    have hcard : (Finset.univ.filter fun u : Fin 2 ↦ R u = 2).card = 0 := by decide
    rw [hcard]
    norm_num
  have hexp : μ[fun ω ↦ sampledRecallAtK 1 (fun u ↦ r u ω)] = 3 / 4 := by
    simp_rw [sampledRecallAtK_eq_sampledEstimator]
    rw [integral_sampledEstimator R hlaw, Fin.sum_univ_two]
    simp only [Fin.val_zero, zero_add, le_refl, ↓reduceIte, mul_one, Fin.val_one, Nat.reduceAdd,
      Nat.not_ofNat_le_one, mul_zero, add_zero, expectedSampledDist_def, Fin.sum_univ_three,
      hcond, hP0, hP1, hP2]
    norm_num
  have hrec : recallAtK 1 R = 1 / 2 := by
    rw [recallAtK_def, topKMetric_def, Fin.sum_univ_two]
    simp [R]
  refine ⟨hprob, hlaw, hexp, hrec, ?_⟩
  rw [hexp, hrec]
  norm_num

end ErratumAndNonVacuity

end

end Papers.arxiv_2211_15743

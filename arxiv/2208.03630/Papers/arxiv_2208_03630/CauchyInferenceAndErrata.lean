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

public import Papers.arxiv_2208_03630.CauchyDensityAndKL
public import Papers.arxiv_2208_03630.CauchyMedianScore
public import Papers.arxiv_2208_03630.FisherInformationBounds
public import Papers.arxiv_2208_03630.GeneralizedEstimators
public import Papers.arxiv_2208_03630.LogLikelihoodRatio

import PaperLib.InformationTheory.FisherInformation.DataProcessing.Basic
import PaperLib.InformationTheory.FisherInformation.LambdaInformation.Scalar
import PaperLib.InformationTheory.FisherInformation.Score.Tensorization
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import TauCeti.Data.Fin.Tuple.OrderStatistic
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Cauchy.Basic

/-!
# Cauchy Location Family Inference, Efficiency, and Log-Likelihood Sign Note

Formalization of Sections 7.3.1–7.3.3 of Paul W. Vos, *Generalized Estimators, Slope, Efficiency,
and Fisher Information Bounds* (Sections 7.3.4–7.3.6 on order-statistic spacing ancillarity, score
$E$-ancillarity at infinity, observed vs. expected Fisher information intervals, and KL interval
lengths are formalized in `Papers.arxiv_2208_03630.CauchyAncillaryAndIntervals`):

1. **$n$-Sample Cauchy Location Family, Repaired Log-Likelihood, and Score**:
   `cauchyIidMeasure`, `cauchySampleScore`, `cauchyStdScore`, repaired `cauchyLogLik` with
   derivative `cauchySampleScore` and upper bound `-n log π`, `hasScoreAt_cauchyIidMeasure`,
   `fisherInfo_cauchyIidMeasure` (`n / 2`), `cauchySampleScore_isGenEstimator`,
   `cauchyStdScore_isGenEstimator`, `genEstimatorLambda_cauchySampleScore`,
   `genEstimatorLambda_cauchyStdScore`, `cauchyLrtStat` (`lrtLambda_cauchyLrtStat`), and
   `IsGenLrtEstimator` instantiations (`cauchyLogLik_isGenLrtEstimator`,
   `cauchyLrtStat_isGenLrtEstimator`).
2. **Log-Likelihood Sign Note**:
   `cauchyLogLikPaper` (Eq. `eq:cauchyloglik` without the leading minus sign) has derivative
   `-cauchySampleScore`, is unbounded above on $\mathbb{R}$ for every $n \ge 1$
   (`cauchyLogLikPaper_not_bddAbove`), and attains a strict global minimum at the true MLE
   (`cauchyLogLikPaper_counterexample`, `cauchyLogLikPaper_zero_strictGlobalMin`).
3. **Non-Uniqueness of the Cauchy MLE**:
   bimodal sample `(-2, 2)` of size $n = 2$ with three distinct score roots
   $-\sqrt{3} < 0 < \sqrt{3}$ (`cauchySampleScore_multi_roots`), where $0$ is a strict local
   minimum and $\pm\sqrt{3}$ attain the global maximum (`cauchyLogLik_bimodal_strictLocalMin`).
4. **Cauchy Sample Median vs. Median Score vs. Full Score**:
   $n = 1$ and $n = 3$ evaluations (`cauchyMedian_n1_eval`, `cauchyMedian_n1_score_eq_full`,
   `cauchyMedian_n3_variance_infinite`), `cauchyMedianEffectiveSampleSize`, unbiasedness and
   positive finite variance for $k \ge 1, 2$ (`integrable_id_cauchyMedianMeasure`,
   `integral_cauchyMedianMeasure_id`, `integral_cauchySampleMedian_eq`,
   `variance_cauchyMedianMeasure_id_eq_zero`, `variance_cauchyMedianMeasure_id_pos`,
   `pointEstimatorLambda_cauchyMedian_pos`), generalized estimator embeddings $h_{\mathrm{med}}$
   and $\bar{h}_{\mathrm{med}}$ (`pointToGen_cauchyMedian_eq`,
   `cauchyMedianPointToGen_isGenEstimator`, `cauchyMedianStdPointToGen_isGenEstimator`), strict
   inequality $\Lambda(\tilde{s}) < \Lambda(\hat{s})$ for all $k \ge 1$
   (`cauchyMedianScore_lt_cauchySampleScore_of_pos`), strict ordering
   $\Lambda(\tilde{\theta}) < \Lambda(\tilde{s}) \le \Lambda(\hat{s})$
   (`cauchyMedian_point_lt_score_le_full`), and point median effective sample size
   `cauchyMedian_point_effectiveSampleSize`.

## Source correspondence

- `m2rev1.tex` (arXiv:2208.03630, Section 7.3, lines 789–875).

## Formalization notes

- Equation (`eq:cauchyloglik`) (`m2rev1.tex`, line 796) omits the leading minus sign on
  $\sum \log((x_i - \theta)^2 + 1)$, making $\ell(\theta; y)$ unbounded above and turning the true
  MLE into a strict global minimum (`cauchyLogLikPaper_not_bddAbove`,
  `cauchyLogLikPaper_counterexample`); the repaired log-likelihood is `cauchyLogLik`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2208_03630

private lemma coeFn_lp_cast_ae {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
    (h : μ = ν) (u : Lp ℝ 2 μ) :
    (u : Ω → ℝ) =ᵐ[μ] ((h ▸ u : Lp ℝ 2 ν) : Ω → ℝ) := by
  subst h
  rfl

private lemma hasScoreAt_congr_nhds_eq {Ω : Type*} [MeasurableSpace Ω]
    {P Q : ℝ → Measure Ω} {θ : ℝ} {u : Lp ℝ 2 (P θ)}
    (hP : InformationTheory.HasScoreAt P θ u) (hPQ : ∀ t, P t = Q t) :
    InformationTheory.HasScoreAt Q θ ((hPQ θ) ▸ u) :=
  hP.congr_nhds (Eventually.of_forall hPQ) (coeFn_lp_cast_ae (hPQ θ) u)

/-! ### Section 7.3.1: n-Sample Cauchy Location Family, Repaired Log-Likelihood, and Score -/

section CauchyIidModel

/-- Product i.i.d. measure $P_\theta^{\otimes n}$ for $n$ unit-scale Cauchy observations with
location parameter $\theta$. -/
noncomputable def cauchyIidMeasure (n : ℕ) (θ : ℝ) : Measure (Fin n → ℝ) :=
  iidSampleMeasure n (fun s ↦ cauchyMeasure s 1) θ

/-- Definitional unfolding of `cauchyIidMeasure`. -/
lemma cauchyIidMeasure_def (n : ℕ) :
    cauchyIidMeasure n = fun θ ↦ iidSampleMeasure n (fun s ↦ cauchyMeasure s 1) θ := by rfl

/-- Pointwise evaluation of `cauchyIidMeasure`. -/
@[simp, grind =]
theorem cauchyIidMeasure_apply (n : ℕ) (θ : ℝ) :
    cauchyIidMeasure n θ = iidSampleMeasure n (fun s ↦ cauchyMeasure s 1) θ := by rfl

/-- Every `cauchyIidMeasure n θ` is a probability measure. -/
instance instIsProbabilityMeasureCauchyIidMeasure (n : ℕ) (θ : ℝ) :
    IsProbabilityMeasure (cauchyIidMeasure n θ) := by
  rw [cauchyIidMeasure_apply]
  infer_instance

/-- Sample score function $s(\theta, y) = \sum_{i=1}^n \frac{2(y_i - \theta)}{(y_i - \theta)^2 + 1}$
for $n$ i.i.d. unit-scale Cauchy observations. -/
noncomputable def cauchySampleScore (n : ℕ) (θ : ℝ) (y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, cauchySingleScore θ (y i)

/-- Definitional unfolding of `cauchySampleScore`. -/
lemma cauchySampleScore_def (n : ℕ) :
    cauchySampleScore n = fun θ y ↦ ∑ i : Fin n, cauchySingleScore θ (y i) := by rfl

/-- Pointwise evaluation of `cauchySampleScore`. -/
@[simp, grind =]
theorem cauchySampleScore_apply (n : ℕ) (θ : ℝ) (y : Fin n → ℝ) :
    cauchySampleScore n θ y = ∑ i : Fin n, cauchySingleScore θ (y i) := by rfl

/-- Continuity of `cauchySampleScore n θ`. -/
@[fun_prop]
theorem continuous_cauchySampleScore (n : ℕ) (θ : ℝ) : Continuous (cauchySampleScore n θ) := by
  rw [cauchySampleScore_def]
  fun_prop

/-- Measurability of `cauchySampleScore n θ`. -/
@[fun_prop]
theorem measurable_cauchySampleScore (n : ℕ) (θ : ℝ) : Measurable (cauchySampleScore n θ) :=
  (continuous_cauchySampleScore n θ).measurable

/-- Standardized Cauchy sample score
$\hat{s}(\theta) = \sqrt{2 / n} \sum_{i=1}^n \frac{2(y_i - \theta)}{(y_i - \theta)^2 + 1}$. -/
noncomputable def cauchyStdScore (n : ℕ) (θ : ℝ) (y : Fin n → ℝ) : ℝ :=
  √(2 / (n : ℝ)) * cauchySampleScore n θ y

/-- Definitional unfolding of `cauchyStdScore`. -/
lemma cauchyStdScore_def (n : ℕ) :
    cauchyStdScore n = fun θ y ↦ √(2 / (n : ℝ)) * cauchySampleScore n θ y := by rfl

/-- Pointwise evaluation of `cauchyStdScore`. -/
@[simp, grind =]
theorem cauchyStdScore_apply (n : ℕ) (θ : ℝ) (y : Fin n → ℝ) :
    cauchyStdScore n θ y = √(2 / (n : ℝ)) * cauchySampleScore n θ y := by rfl

/-- Repaired log-likelihood
$\ell(\theta; y) = -\sum_{i=1}^n \log((y_i - \theta)^2 + 1) - n \log \pi$
for the $n$-sample Cauchy location family. -/
noncomputable def cauchyLogLik (n : ℕ) (θ : ℝ) (y : Fin n → ℝ) : ℝ :=
  -∑ i : Fin n, Real.log ((y i - θ) ^ 2 + 1) - n * Real.log Real.pi

/-- Definitional unfolding of `cauchyLogLik`. -/
lemma cauchyLogLik_def (n : ℕ) :
    cauchyLogLik n =
      fun θ y ↦ -∑ i : Fin n, Real.log ((y i - θ) ^ 2 + 1) - n * Real.log Real.pi := by rfl

/-- Pointwise evaluation of `cauchyLogLik`. -/
@[simp, grind =]
theorem cauchyLogLik_apply (n : ℕ) (θ : ℝ) (y : Fin n → ℝ) :
    cauchyLogLik n θ y =
      -∑ i : Fin n, Real.log ((y i - θ) ^ 2 + 1) - n * Real.log Real.pi := by rfl

private lemma hasDerivAt_neg_log_cauchy (x θ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ -Real.log ((x - s) ^ 2 + 1)) (cauchySingleScore θ x) θ := by
  have h1 : HasDerivAt (fun s : ℝ ↦ x - s) (-1) θ := (hasDerivAt_id' θ).const_sub x
  have h2 : HasDerivAt (fun s : ℝ ↦ (x - s) ^ 2 + 1) (2 * (x - θ) ^ 1 * (-1)) θ :=
    (h1.pow 2).add_const 1
  have h3 : HasDerivAt (fun s : ℝ ↦ Real.log ((x - s) ^ 2 + 1))
      ((2 * (x - θ) ^ 1 * (-1)) / ((x - θ) ^ 2 + 1)) θ :=
    h2.log (by positivity)
  refine h3.neg.congr_deriv ?_
  rw [cauchySingleScore_apply]
  ring

/-- Derivative of the repaired Cauchy log-likelihood equals `cauchySampleScore`. -/
theorem hasDerivAt_cauchyLogLik (n : ℕ) (θ : ℝ) (y : Fin n → ℝ) :
    HasDerivAt (fun s ↦ cauchyLogLik n s y) (cauchySampleScore n θ y) θ := by
  have hsum : HasDerivAt (fun s : ℝ ↦ ∑ i : Fin n, -Real.log ((y i - s) ^ 2 + 1))
      (∑ i : Fin n, cauchySingleScore θ (y i)) θ := by
    have h := HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ hasDerivAt_neg_log_cauchy (y i) θ
    simpa only [Finset.sum_fn] using h
  have hsub := hsum.sub_const ((n : ℝ) * Real.log Real.pi)
  refine hsub.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
  simp [cauchyLogLik_apply, Finset.sum_neg_distrib]

/-- Upper bound `cauchyLogLik n s y ≤ -n * Real.log π`. -/
theorem cauchyLogLik_le (n : ℕ) (s : ℝ) (y : Fin n → ℝ) :
    cauchyLogLik n s y ≤ -(n : ℝ) * Real.log Real.pi := by
  rw [cauchyLogLik_apply]
  have hsum : 0 ≤ ∑ i : Fin n, Real.log ((y i - s) ^ 2 + 1) :=
    Finset.sum_nonneg fun i _ ↦ Real.log_nonneg (by linarith [sq_nonneg (y i - s)])
  linarith

/-- The repaired Cauchy log-likelihood is bounded above on $\mathbb{R}$. -/
theorem cauchyLogLik_bddAbove (n : ℕ) (y : Fin n → ℝ) :
    BddAbove (Set.range fun s : ℝ ↦ cauchyLogLik n s y) :=
  ⟨-(n : ℝ) * Real.log Real.pi, by rintro _ ⟨s, rfl⟩; exact cauchyLogLik_le n s y⟩

/-- The paper's Eq. (`eq:cauchyloglik`) expression omitting the leading minus sign:
$\ell_{\mathrm{paper}}(\theta; y) = \sum_{i=1}^n \log((y_i - \theta)^2 + 1) - n \log \pi$. -/
noncomputable def cauchyLogLikPaper (n : ℕ) (θ : ℝ) (y : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, Real.log ((y i - θ) ^ 2 + 1)) - n * Real.log Real.pi

/-- Definitional unfolding of `cauchyLogLikPaper`. -/
lemma cauchyLogLikPaper_def (n : ℕ) :
    cauchyLogLikPaper n =
      fun θ y ↦ (∑ i : Fin n, Real.log ((y i - θ) ^ 2 + 1)) - n * Real.log Real.pi := by rfl

/-- Pointwise evaluation of `cauchyLogLikPaper`. -/
@[simp, grind =]
theorem cauchyLogLikPaper_apply (n : ℕ) (θ : ℝ) (y : Fin n → ℝ) :
    cauchyLogLikPaper n θ y =
      (∑ i : Fin n, Real.log ((y i - θ) ^ 2 + 1)) - n * Real.log Real.pi := by rfl

/-- The paper's Eq. (`eq:cauchyloglik`) has derivative equal to the negative score
`-cauchySampleScore`. -/
theorem cauchyLogLikPaper_deriv_neg_score (n : ℕ) (θ : ℝ) (y : Fin n → ℝ) :
    HasDerivAt (fun s ↦ cauchyLogLikPaper n s y) (-cauchySampleScore n θ y) θ := by
  have h := (hasDerivAt_cauchyLogLik n θ y).neg.sub_const (2 * (n : ℝ) * Real.log Real.pi)
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
  simp [cauchyLogLikPaper_apply, cauchyLogLik_apply]
  ring

/-- For every sample size $n \ge 1$ and sample $y$, the paper's Eq. (`eq:cauchyloglik`) is
unbounded above on $\mathbb{R}$, so $\sup_{\theta \in \mathbb{R}} \ell_{\mathrm{paper}}(\theta; y)$
does not exist in $\mathbb{R}$. -/
theorem cauchyLogLikPaper_not_bddAbove {n : ℕ} (hn : 1 ≤ n) (y : Fin n → ℝ) :
    ¬ BddAbove (Set.range fun s : ℝ ↦ cauchyLogLikPaper n s y) := by
  rintro ⟨M, hM⟩
  let i₀ : Fin n := ⟨0, by omega⟩
  let B : ℝ := M + (n : ℝ) * Real.log Real.pi + 1
  let s : ℝ := y i₀ + √(Real.exp B)
  have hs_le : cauchyLogLikPaper n s y ≤ M := hM ⟨s, rfl⟩
  have hlog_nn : ∀ i : Fin n, 0 ≤ Real.log ((y i - s) ^ 2 + 1) :=
    fun i ↦ Real.log_nonneg (by linarith [sq_nonneg (y i - s)])
  have hterm_le : Real.log ((y i₀ - s) ^ 2 + 1) ≤
      ∑ i : Fin n, Real.log ((y i - s) ^ 2 + 1) :=
    Finset.single_le_sum (fun i _ ↦ hlog_nn i) (Finset.mem_univ i₀)
  have hsq : (y i₀ - s) ^ 2 = Real.exp B := by
    dsimp only [s]
    rw [show y i₀ - (y i₀ + √(Real.exp B)) = -√(Real.exp B) by ring, neg_sq,
      Real.sq_sqrt (Real.exp_pos B).le]
  have hB_lt : B < Real.log ((y i₀ - s) ^ 2 + 1) := by
    have hexp_lt : Real.exp B < (y i₀ - s) ^ 2 + 1 := by linarith
    exact (Real.log_lt_log (Real.exp_pos B) hexp_lt).trans_eq' (Real.log_exp B)
  rw [cauchyLogLikPaper_apply] at hs_le
  dsimp only [B] at hB_lt
  linarith

/-- Concrete counterexample to Eq. (`eq:cauchyloglik`) at $n = 1$, $y = (0)$: while the true
log-likelihood strictly decreases away from the MLE $\theta = 0$, the paper's unnegated expression
strictly increases. -/
theorem cauchyLogLikPaper_counterexample :
    let y : Fin 1 → ℝ := fun _ ↦ 0
    cauchyLogLik 1 1 y < cauchyLogLik 1 0 y ∧
      cauchyLogLikPaper 1 0 y < cauchyLogLikPaper 1 1 y := by
  intro y
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  simp only [cauchyLogLik_apply, cauchyLogLikPaper_apply, Fin.sum_univ_one, Nat.cast_one, one_mul,
    y, zero_sub, neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
    Real.log_one, even_two, Even.neg_pow, one_pow]
  norm_num
  exact ⟨by linarith, by linarith⟩

/-- At $n = 1$, $y = (0)$, $\theta = 0$ is a strict global maximum of the repaired log-likelihood
`cauchyLogLik` and a strict global minimum of Eq. (`eq:cauchyloglik`). -/
theorem cauchyLogLikPaper_zero_strictGlobalMin :
    let y : Fin 1 → ℝ := fun _ ↦ 0
    ∀ θ : ℝ, θ ≠ 0 →
      cauchyLogLik 1 θ y < cauchyLogLik 1 0 y ∧
        cauchyLogLikPaper 1 0 y < cauchyLogLikPaper 1 θ y := by
  intro y θ hθ
  have hlog_pos : 0 < Real.log (θ ^ 2 + 1) :=
    Real.log_pos (by linarith [sq_pos_of_ne_zero hθ])
  simp only [cauchyLogLik_apply, cauchyLogLikPaper_apply, Fin.sum_univ_one, Nat.cast_one, one_mul,
    y, zero_sub, neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
    Real.log_one, even_two, Even.neg_pow]
  exact ⟨by linarith, by linarith⟩

/-- Quadratic-mean score regularity `HasScoreAt` for the $n$-sample Cauchy location family
`cauchyIidMeasure n`. -/
theorem hasScoreAt_cauchyIidMeasure (n : ℕ) (θ : ℝ) :
    ∃ u : Lp ℝ 2 (cauchyIidMeasure n θ),
      InformationTheory.HasScoreAt (cauchyIidMeasure n) θ u ∧
        (u : (Fin n → ℝ) → ℝ) =ᵐ[cauchyIidMeasure n θ] cauchySampleScore n θ := by
  have hpi := (hasScoreAt_cauchyMeasure θ).pi (ι := Fin n)
  let f : (Fin n → ℝ) → ℝ := fun y ↦ ∑ i : Fin n, (cauchySingleScoreLp θ : ℝ → ℝ) (y i)
  have hPQ : ∀ t, (Measure.pi fun _ : Fin n ↦ cauchyMeasure t 1) = cauchyIidMeasure n t :=
    fun t ↦ by rw [cauchyIidMeasure_apply, iidSampleMeasure_apply]
  let u_pi := ((hasScoreAt_cauchyMeasure θ).memLp_pi_sum (Fin n)).toLp f
  let u : Lp ℝ 2 (cauchyIidMeasure n θ) := (hPQ θ) ▸ u_pi
  refine ⟨u, hasScoreAt_congr_nhds_eq hpi hPQ, ?_⟩
  have hae1 : (u : (Fin n → ℝ) → ℝ) =ᵐ[cauchyIidMeasure n θ] f := by
    have h1 := coeFn_lp_cast_ae (hPQ θ) u_pi
    have h2 : (u_pi : (Fin n → ℝ) → ℝ) =ᵐ[Measure.pi fun _ : Fin n ↦ cauchyMeasure θ 1] f :=
      MemLp.coeFn_toLp ((hasScoreAt_cauchyMeasure θ).memLp_pi_sum (Fin n))
    have h12 : (u : (Fin n → ℝ) → ℝ) =ᵐ[Measure.pi fun _ : Fin n ↦ cauchyMeasure θ 1] f :=
      h1.symm.trans h2
    exact (hPQ θ).symm.absolutelyContinuous.ae_le h12
  have hae_coord : ∀ i : Fin n,
      (fun y : Fin n → ℝ ↦ (cauchySingleScoreLp θ : ℝ → ℝ) (y i)) =ᵐ[cauchyIidMeasure n θ]
        fun y : Fin n → ℝ ↦ cauchySingleScore θ (y i) := fun i ↦ by
    rw [cauchyIidMeasure_apply, iidSampleMeasure_apply]
    exact (measurePreserving_eval (fun _ : Fin n ↦ cauchyMeasure θ 1)
      i).quasiMeasurePreserving.ae_eq_comp (cauchySingleScoreLp_ae_eq θ)
  filter_upwards [hae1, ae_all_iff.mpr hae_coord] with y hy1 hy_all
  rw [hy1, cauchySampleScore_apply]
  exact Finset.sum_congr rfl fun i _ ↦ hy_all i

/-- The Fisher information of the $n$-sample Cauchy location family equals $n / 2$. -/
theorem fisherInfo_cauchyIidMeasure (n : ℕ) (θ : ℝ) :
    (InformationTheory.fisherInfo (cauchyIidMeasure n) θ).toReal = (n : ℝ) / 2 := by
  rw [cauchyIidMeasure_def, fisherInfo_iidSampleMeasure n (hasScoreAt_cauchyMeasure θ),
    fisherInfo_cauchyMeasure θ]
  ring

/-- For $n \ge 1$, the standardized sample score `stdGenEstimator (cauchyIidMeasure n)
(cauchySampleScore n)` equals `cauchyStdScore n`. -/
theorem stdGenEstimator_cauchySampleScore {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) (y : Fin n → ℝ) :
    stdGenEstimator (cauchyIidMeasure n) (cauchySampleScore n) θ y =
      cauchyStdScore n θ y := by
  obtain ⟨u, hu, hu_ae⟩ := hasScoreAt_cauchyIidMeasure n θ
  have hvar : variance (cauchySampleScore n θ) (cauchyIidMeasure n θ) = (n : ℝ) / 2 := by
    rw [variance_congr hu_ae.symm, ← hu.toReal_fisherInfo_eq_variance,
      fisherInfo_cauchyIidMeasure n θ]
  rw [stdGenEstimator_apply, cauchyStdScore_apply, hvar]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hinv : (√((n : ℝ) / 2))⁻¹ = √(2 / (n : ℝ)) := by
    rw [← Real.sqrt_inv, inv_div]
  rw [div_eq_mul_inv, hinv, mul_comm]

private noncomputable def cauchySingleScoreDeriv (θ x : ℝ) : ℝ :=
  2 * ((x - θ) ^ 2 - 1) / ((x - θ) ^ 2 + 1) ^ 2

private noncomputable def cauchySingleScoreDeriv2 (θ x : ℝ) : ℝ :=
  4 * (x - θ) * ((x - θ) ^ 2 - 3) / ((x - θ) ^ 2 + 1) ^ 3

private lemma hasDerivAt_cauchySingleScore (x θ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ cauchySingleScore s x) (cauchySingleScoreDeriv θ x) θ := by
  have hsub : HasDerivAt (fun s : ℝ ↦ x - s) (-1) θ := (hasDerivAt_id' θ).const_sub x
  have hnum : HasDerivAt (fun s : ℝ ↦ 2 * (x - s)) (-2) θ := by
    simpa using hsub.const_mul 2
  have hden : HasDerivAt (fun s : ℝ ↦ (x - s) ^ 2 + 1) (-2 * (x - θ)) θ := by
    simpa using (hsub.pow 2).add_const 1
  refine (hnum.div hden (by positivity : (x - θ) ^ 2 + 1 ≠ 0)).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ by rw [Pi.div_apply, cauchySingleScore_apply])
    |>.congr_deriv (by rw [cauchySingleScoreDeriv]; ring)

private lemma abs_cauchySingleScoreDeriv_le (θ x : ℝ) :
    |cauchySingleScoreDeriv θ x| ≤ 2 := by
  rw [cauchySingleScoreDeriv, abs_div, abs_mul, abs_of_pos zero_lt_two,
    abs_of_pos (by positivity : 0 < ((x - θ) ^ 2 + 1) ^ 2), div_le_iff₀ (by positivity)]
  have h1 : |(x - θ) ^ 2 - 1| ≤ (x - θ) ^ 2 + 1 :=
    abs_le.mpr ⟨by nlinarith [sq_nonneg (x - θ)], by nlinarith [sq_nonneg (x - θ)]⟩
  have h2 : (x - θ) ^ 2 + 1 ≤ ((x - θ) ^ 2 + 1) ^ 2 :=
    le_self_pow₀ (by linarith [sq_nonneg (x - θ)]) two_ne_zero
  nlinarith

private lemma hasDerivAt_cauchySingleScoreDeriv (x θ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ cauchySingleScoreDeriv s x) (cauchySingleScoreDeriv2 θ x) θ := by
  have hsub : HasDerivAt (fun s : ℝ ↦ x - s) (-1) θ := (hasDerivAt_id' θ).const_sub x
  have hnum : HasDerivAt (fun s : ℝ ↦ 2 * ((x - s) ^ 2 - 1)) (-4 * (x - θ)) θ :=
    ((hsub.pow 2).sub_const 1).const_mul 2 |>.congr_deriv (by ring)
  have hden : HasDerivAt (fun s : ℝ ↦ ((x - s) ^ 2 + 1) ^ 2)
      (2 * ((x - θ) ^ 2 + 1) ^ 1 * (-2 * (x - θ))) θ :=
    (by simpa using (hsub.pow 2).add_const 1 :
      HasDerivAt (fun s ↦ (x - s) ^ 2 + 1) (-2 * (x - θ)) θ).pow 2
  refine (hnum.div hden (by positivity : ((x - θ) ^ 2 + 1) ^ 2 ≠ 0)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
  rw [cauchySingleScoreDeriv2]
  have hd : (x - θ) ^ 2 + 1 ≠ 0 := by positivity
  field_simp [hd]
  ring

private lemma abs_cauchySingleScoreDeriv2_le (θ x : ℝ) :
    |cauchySingleScoreDeriv2 θ x| ≤ 6 := by
  rw [cauchySingleScoreDeriv2, abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
    abs_of_pos (by positivity : 0 < ((x - θ) ^ 2 + 1) ^ 3), div_le_iff₀ (by positivity)]
  set t := x - θ
  have ht1 : 2 * |t| ≤ t ^ 2 + 1 := by nlinarith [sq_nonneg (|t| - 1), sq_abs t]
  have ht2 : |t ^ 2 - 3| ≤ 3 * (t ^ 2 + 1) :=
    abs_le.mpr ⟨by nlinarith [sq_nonneg t], by nlinarith [sq_nonneg t]⟩
  have hmul : 4 * |t| * |t ^ 2 - 3| ≤ 6 * (t ^ 2 + 1) ^ 2 := by
    calc
      4 * |t| * |t ^ 2 - 3| = (2 * (2 * |t|)) * |t ^ 2 - 3| := by ring
      _ ≤ (2 * (t ^ 2 + 1)) * (3 * (t ^ 2 + 1)) :=
          mul_le_mul (by linarith) ht2 (abs_nonneg _) (by positivity)
      _ = 6 * (t ^ 2 + 1) ^ 2 := by ring
  have hpow : (t ^ 2 + 1) ^ 2 ≤ (t ^ 2 + 1) ^ 3 :=
    pow_le_pow_right₀ (by linarith [sq_nonneg t]) (by norm_num)
  nlinarith

private lemma cauchySingleScore_taylor_bound (θ h x : ℝ) :
    |cauchySingleScore (θ + h) x - cauchySingleScore θ x -
      h * cauchySingleScoreDeriv θ x| ≤ 6 * h ^ 2 := by
  have hderiv_lip : ∀ s ∈ Set.uIcc θ (θ + h),
      ‖cauchySingleScoreDeriv s x - cauchySingleScoreDeriv θ x‖ ≤ 6 * |h| := by
    intro s hs
    have hsub_le : |s - θ| ≤ |h| := by
      rcases le_or_gt h 0 with hh | hh
      · rw [Set.uIcc_of_ge (by linarith)] at hs
        rw [abs_of_nonpos (sub_nonpos.mpr hs.2), abs_of_nonpos hh]
        linarith [hs.1]
      · rw [Set.uIcc_of_le (by linarith)] at hs
        rw [abs_of_nonneg (sub_nonneg.mpr hs.1), abs_of_nonneg hh.le]
        linarith [hs.2]
    have hmvt := (convex_uIcc θ s).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ ↦ (hasDerivAt_cauchySingleScoreDeriv x z).hasDerivWithinAt)
      (fun z _ ↦ by rw [Real.norm_eq_abs]; exact abs_cauchySingleScoreDeriv2_le z x)
      Set.left_mem_uIcc Set.right_mem_uIcc
    rw [Real.norm_eq_abs] at hmvt
    exact hmvt.trans (mul_le_mul_of_nonneg_left hsub_le (by norm_num))
  have hmvt2 := (convex_uIcc θ (θ + h)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ ↦ ((hasDerivAt_cauchySingleScore x s).sub
      (((hasDerivAt_id' s).mul_const (cauchySingleScoreDeriv θ x)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (one_mul _))).hasDerivWithinAt)
    hderiv_lip Set.left_mem_uIcc Set.right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt2
  have hφ : ((fun s ↦ cauchySingleScore s x) - fun y ↦ y * cauchySingleScoreDeriv θ x) (θ + h) -
      ((fun s ↦ cauchySingleScore s x) - fun y ↦ y * cauchySingleScoreDeriv θ x) θ =
      cauchySingleScore (θ + h) x - cauchySingleScore θ x - h * cauchySingleScoreDeriv θ x := by
    simp only [Pi.sub_apply]
    ring
  rw [hφ, add_sub_cancel_left] at hmvt2
  calc
    |cauchySingleScore (θ + h) x - cauchySingleScore θ x - h * cauchySingleScoreDeriv θ x|
      ≤ 6 * |h| * |h| := hmvt2
    _ = 6 * h ^ 2 := by rw [← sq_abs h]; ring

private lemma continuousAt_integral_sq_of_bdd {𝒴 : Type*} [MeasurableSpace 𝒴]
    {P : ℝ → Measure 𝒴} {θ : ℝ} {u : Lp ℝ 2 (P θ)}
    (hu : InformationTheory.HasScoreAt P θ u) {f : 𝒴 → ℝ} (hf : Measurable f)
    {M : ℝ} (hfM : ∀ y, |f y| ≤ M) :
    ContinuousAt (fun s ↦ ∫ y, f y ^ 2 ∂(P s)) θ := by
  refine (hu.hasDerivAt_integral_of_bdd (hf.pow_const 2) ⟨M ^ 2, fun y ↦ ?_⟩).continuousAt
  rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hfM y) 2

/-- The sample score `cauchySampleScore n` belongs to $\mathcal{G}$ on $\mathbb{R}$. -/
theorem cauchySampleScore_isGenEstimator (n : ℕ) :
    IsGenEstimator (cauchyIidMeasure n) Set.univ (cauchySampleScore n) (cauchySampleScore n) := by
  have hmean : ∀ θ : ℝ, ∫ y, cauchySampleScore n θ y ∂(cauchyIidMeasure n θ) = 0 := fun θ ↦ by
    obtain ⟨u, hu, hu_ae⟩ := hasScoreAt_cauchyIidMeasure n θ
    rw [integral_congr_ae hu_ae.symm, hu.integral_eq_zero]
  have hbdd_g : ∀ (s : ℝ) (y : Fin n → ℝ), |cauchySampleScore n s y| ≤ n := fun s y ↦ by
    rw [cauchySampleScore_apply]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦
      abs_cauchySingleScore_le_one s (y i)).trans_eq (by simp))
  rw [isGenEstimator_iff]
  refine ⟨fun θ _ ↦ measurable_cauchySampleScore n θ, fun θ _ ↦ hmean θ, ?_, fun y θ _ ↦ ?_,
    ?_, fun θ _ ↦ integral_nonneg fun y ↦ mul_self_nonneg (cauchySampleScore n θ y)⟩
  · intro θ _
    obtain ⟨u, _, hu_ae⟩ := hasScoreAt_cauchyIidMeasure n θ
    exact (Lp.memLp u).ae_eq hu_ae
  · have hsum := HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ hasDerivAt_cauchySingleScore (y i) θ
    exact (hsum.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
      simp [cauchySampleScore_apply])).differentiableAt.differentiableWithinAt
  · intro θ _
    obtain ⟨u, hu, hu_ae⟩ := hasScoreAt_cauchyIidMeasure n θ
    let g' : (Fin n → ℝ) → ℝ := fun y ↦ ∑ i : Fin n, cauchySingleScoreDeriv θ (y i)
    have hc_term : ∀ i : Fin n, Continuous fun y : Fin n → ℝ ↦ cauchySingleScoreDeriv θ (y i) :=
      fun i ↦ Continuous.div (by fun_prop) (by fun_prop) fun y ↦ by positivity
    have hg'_meas : Measurable g' := (by dsimp only [g']; fun_prop : Continuous g').measurable
    have hbdd_g' : ∀ y : Fin n → ℝ, |g' y| ≤ 2 * (n : ℝ) := fun y ↦ by
      dsimp only [g']
      exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦
        abs_cauchySingleScoreDeriv_le θ (y i)).trans_eq (by simp; ring))
    have hgθ_lp : ∀ᶠ s in 𝓝 θ, MemLp (cauchySampleScore n θ) 2 (cauchyIidMeasure n s) :=
      Eventually.of_forall fun s ↦
        MemLp.of_bound (measurable_cauchySampleScore n θ).aestronglyMeasurable n
          (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hbdd_g θ y)
    have hg'_lp : ∀ᶠ s in 𝓝 θ, MemLp g' 2 (cauchyIidMeasure n s) :=
      Eventually.of_forall fun s ↦
        MemLp.of_bound hg'_meas.aestronglyMeasurable (2 * (n : ℝ))
          (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hbdd_g' y)
    have hg_lp : ∀ᶠ s in 𝓝 θ, MemLp (cauchySampleScore n s) 2 (cauchyIidMeasure n s) :=
      Eventually.of_forall fun s ↦
        MemLp.of_bound (measurable_cauchySampleScore n s).aestronglyMeasurable n
          (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hbdd_g s y)
    have hg_rem : Tendsto (fun h : ℝ ↦
        h⁻¹ ^ 2 * ∫ y, (cauchySampleScore n (θ + h) y - cauchySampleScore n θ y -
          h * g' y) ^ 2 ∂(cauchyIidMeasure n (θ + h))) (𝓝[≠] 0) (𝓝 0) := by
      have hid : Tendsto (fun h : ℝ ↦ h) (𝓝[≠] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have hupper : Tendsto (fun h : ℝ ↦ (6 * (n : ℝ)) ^ 2 * h ^ 2) (𝓝[≠] 0) (𝓝 0) := by
        simpa only [zero_pow two_ne_zero, mul_zero] using (hid.pow 2).const_mul ((6 * (n : ℝ)) ^ 2)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
        (Eventually.of_forall fun _ ↦
          mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)) ?_
      filter_upwards [self_mem_nhdsWithin] with h hh_ne
      have hh0 : h ≠ 0 := hh_ne
      have hpt : ∀ y : Fin n → ℝ,
          (cauchySampleScore n (θ + h) y - cauchySampleScore n θ y - h * g' y) ^ 2 ≤
            ((6 * (n : ℝ)) * h ^ 2) ^ 2 := fun y ↦ by
        rw [← sq_abs]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        have hsum_eq : cauchySampleScore n (θ + h) y - cauchySampleScore n θ y - h * g' y =
            ∑ i : Fin n, (cauchySingleScore (θ + h) (y i) - cauchySingleScore θ (y i) -
              h * cauchySingleScoreDeriv θ (y i)) := by
          dsimp only [g']
          simp only [cauchySampleScore_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
        rw [hsum_eq]
        exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦
          cauchySingleScore_taylor_bound θ h (y i)).trans_eq (by simp; ring))
      have hint_meas : AEStronglyMeasurable (fun y : Fin n → ℝ ↦
          (cauchySampleScore n (θ + h) y - cauchySampleScore n θ y - h * g' y) ^ 2)
          (cauchyIidMeasure n (θ + h)) :=
        (((measurable_cauchySampleScore n (θ + h)).sub (measurable_cauchySampleScore n θ)).sub
          (hg'_meas.const_mul h)).pow_const 2 |>.aestronglyMeasurable
      have hint_le : ∫ y, (cauchySampleScore n (θ + h) y - cauchySampleScore n θ y -
          h * g' y) ^ 2 ∂(cauchyIidMeasure n (θ + h)) ≤ ((6 * (n : ℝ)) * h ^ 2) ^ 2 :=
        (integral_mono_ae ((integrable_const _).mono' hint_meas
          (ae_of_all _ fun y ↦ (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hpt y)))
          (integrable_const _) (ae_of_all _ hpt)).trans_eq (by simp)
      calc
        h⁻¹ ^ 2 * ∫ y, (cauchySampleScore n (θ + h) y - cauchySampleScore n θ y -
            h * g' y) ^ 2 ∂(cauchyIidMeasure n (θ + h))
          ≤ h⁻¹ ^ 2 * ((6 * (n : ℝ)) * h ^ 2) ^ 2 :=
              mul_le_mul_of_nonneg_left hint_le (sq_nonneg h⁻¹)
        _ = (6 * (n : ℝ)) ^ 2 * h ^ 2 := by field_simp [hh0]
    have hg_deriv : ∀ᵐ y ∂(cauchyIidMeasure n θ),
        HasDerivAt (fun s ↦ cauchySampleScore n s y) (g' y) θ := ae_of_all _ fun y ↦ by
      have hsum := HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ hasDerivAt_cauchySingleScore (y i) θ
      exact hsum.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
        simp [cauchySampleScore_apply])
    obtain ⟨hfund, _⟩ := fundamentalEq_of_hasScoreAt hu (measurable_cauchySampleScore n θ)
      hgθ_lp (continuousAt_integral_sq_of_bdd hu (measurable_cauchySampleScore n θ) (hbdd_g θ))
      hg'_meas hg'_lp (continuousAt_integral_sq_of_bdd hu hg'_meas hbdd_g')
      hg_lp hg_rem (Eventually.of_forall hmean) hg_deriv
    rw [hfund]
    exact integral_congr_ae (hu_ae.mono fun y hy ↦ by dsimp only; rw [hy])

private lemma isGenEstimator_const_mul {𝒴 : Type*} [MeasurableSpace 𝒴]
    {P : ℝ → Measure 𝒴} {Θ : Set ℝ} {score g : ℝ → 𝒴 → ℝ}
    (hg : IsGenEstimator P Θ score g) {c : ℝ} (hc : 0 < c) :
    IsGenEstimator P Θ score (fun θ y ↦ c * g θ y) := by
  rw [isGenEstimator_iff]
  refine ⟨fun θ hθ ↦ (hg.measurable hθ).const_mul c, fun θ hθ ↦ ?_,
    fun θ hθ ↦ (hg.memLp hθ).const_mul c, fun y ↦ (hg.differentiableOn y).const_mul c,
    fun θ hθ ↦ ?_, fun θ hθ ↦ ?_⟩
  · rw [integral_const_mul, hg.integral_eq_zero hθ, mul_zero]
  · simp_rw [deriv_const_mul_field]
    rw [integral_const_mul, ← mul_neg, hg.fundamental_eq hθ,
      show (fun y ↦ c * g θ y * score θ y) = fun y ↦ c * (g θ y * score θ y) by
        ext y; ring,
      integral_const_mul]
  · rw [show (fun y ↦ c * g θ y * score θ y) = fun y ↦ c * (g θ y * score θ y) by
        ext y; ring,
      integral_const_mul]
    exact mul_nonneg hc.le (hg.integral_mul_score_nonneg hθ)

/-- For $n \ge 1$, the standardized sample score `cauchyStdScore n` belongs to $\mathcal{G}$ on
$\mathbb{R}$. -/
theorem cauchyStdScore_isGenEstimator {n : ℕ} (hn : 1 ≤ n) :
    IsGenEstimator (cauchyIidMeasure n) Set.univ (cauchySampleScore n) (cauchyStdScore n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc : 0 < √(2 / (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  rw [cauchyStdScore_def]
  exact isGenEstimator_const_mul (cauchySampleScore_isGenEstimator n) hc

private lemma integral_deriv_cauchySampleScore_eq (n : ℕ) (θ : ℝ)
    {u : Lp ℝ 2 (cauchyIidMeasure n θ)}
    (hu : InformationTheory.HasScoreAt (cauchyIidMeasure n) θ u)
    (hu_ae : (u : (Fin n → ℝ) → ℝ) =ᵐ[cauchyIidMeasure n θ] cauchySampleScore n θ) :
    ∫ y, deriv (fun s ↦ cauchySampleScore n s y) θ ∂(cauchyIidMeasure n θ) =
      -variance (u : (Fin n → ℝ) → ℝ) (cauchyIidMeasure n θ) := by
  have hfund := (cauchySampleScore_isGenEstimator n).fundamental_eq (Set.mem_univ θ)
  have hvar_u : variance (u : (Fin n → ℝ) → ℝ) (cauchyIidMeasure n θ) =
      ∫ y, cauchySampleScore n θ y * cauchySampleScore n θ y ∂(cauchyIidMeasure n θ) := by
    rw [variance_eq_integral (Lp.memLp u).aemeasurable, hu.integral_eq_zero]
    simp_rw [sub_zero, sq]
    exact integral_congr_ae (hu_ae.mono fun y hy ↦ by dsimp only; rw [hy])
  linarith

/-- For $n \ge 1$, `cauchySampleScore n` attains the Fisher information bound $n / 2$, has unit
$\Lambda$-efficiency, and has effective sample size $n$. -/
theorem genEstimatorLambda_cauchySampleScore {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) :
    InformationTheory.genEstimatorLambda (cauchyIidMeasure n) (cauchySampleScore n) θ =
      (n : ℝ) / 2 ∧
    InformationTheory.genEstimatorLambdaEff (cauchyIidMeasure n) (cauchySampleScore n) θ = 1 ∧
    effectiveSampleSize n (fun s ↦ cauchyMeasure s 1) (cauchySampleScore n) θ = n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨u, hu, hu_ae⟩ := hasScoreAt_cauchyIidMeasure n θ
  have hI_eq : (InformationTheory.fisherInfo (cauchyIidMeasure n) θ).toReal = (n : ℝ) / 2 :=
    fisherInfo_cauchyIidMeasure n θ
  have hI_pos : 0 < (InformationTheory.fisherInfo (cauchyIidMeasure n) θ).toReal := by
    rw [hI_eq]
    positivity
  have hscore'_eq := integral_deriv_cauchySampleScore_eq n θ hu hu_ae
  have hlam : InformationTheory.genEstimatorLambda (cauchyIidMeasure n)
      (cauchySampleScore n) θ = (n : ℝ) / 2 := by
    rw [genEstimatorLambda_score_eq_fisherInfo hu hI_pos hu_ae.symm hscore'_eq, hI_eq]
  have heff : InformationTheory.genEstimatorLambdaEff (cauchyIidMeasure n)
      (cauchySampleScore n) θ = 1 := by
    rw [InformationTheory.genEstimatorLambdaEff_def, hlam, hI_eq, div_self (by positivity)]
  have hess : effectiveSampleSize n (fun s ↦ cauchyMeasure s 1) (cauchySampleScore n) θ = n := by
    rw [effectiveSampleSize_apply,
      show iidSampleMeasure n (fun s ↦ cauchyMeasure s 1) = cauchyIidMeasure n from
        (cauchyIidMeasure_def n).symm,
      heff, mul_one]
  exact ⟨hlam, heff, hess⟩

/-- For $n \ge 1$, the standardized sample score `cauchyStdScore n` attains the Fisher
information bound $n / 2$ and has unit $\Lambda$-efficiency. -/
theorem genEstimatorLambda_cauchyStdScore {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) :
    InformationTheory.genEstimatorLambda (cauchyIidMeasure n) (cauchyStdScore n) θ =
      (n : ℝ) / 2 ∧
    InformationTheory.genEstimatorLambdaEff (cauchyIidMeasure n) (cauchyStdScore n) θ = 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc_pos : 0 < √(2 / (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hdiff : ∀ y : Fin n → ℝ, DifferentiableAt ℝ (fun s ↦ cauchySampleScore n s y) θ :=
    fun y ↦ differentiableWithinAt_univ.mp
      ((cauchySampleScore_isGenEstimator n).differentiableOn y θ (Set.mem_univ θ))
  have hderiv : ∀ y : Fin n → ℝ, deriv (fun s ↦ cauchyStdScore n s y) θ =
      √(2 / (n : ℝ)) * deriv (fun s ↦ cauchySampleScore n s y) θ := fun y ↦ by
    simp_rw [cauchyStdScore_apply]
    exact ((hdiff y).hasDerivAt.const_mul (√(2 / (n : ℝ)))).deriv
  have hvar : variance (cauchyStdScore n θ) (cauchyIidMeasure n θ) =
      √(2 / (n : ℝ)) ^ 2 * variance (cauchySampleScore n θ) (cauchyIidMeasure n θ) := by
    rw [show cauchyStdScore n θ = fun y ↦ √(2 / (n : ℝ)) * cauchySampleScore n θ y from
        funext (cauchyStdScore_apply n θ), variance_const_mul]
  have hlam : InformationTheory.genEstimatorLambda (cauchyIidMeasure n) (cauchyStdScore n) θ =
      (n : ℝ) / 2 := by
    rw [InformationTheory.genEstimatorLambda_def]
    simp_rw [hderiv]
    rw [integral_const_mul, mul_pow, hvar,
      mul_div_mul_left _ _ (pow_ne_zero 2 hc_pos.ne'),
      ← InformationTheory.genEstimatorLambda_def,
      (genEstimatorLambda_cauchySampleScore hn θ).1]
  have heff : InformationTheory.genEstimatorLambdaEff (cauchyIidMeasure n) (cauchyStdScore n) θ =
      1 := by
    rw [InformationTheory.genEstimatorLambdaEff_def, hlam, fisherInfo_cauchyIidMeasure n θ,
      div_self (by positivity)]
  exact ⟨hlam, heff⟩

/-- Log-likelihood-ratio generalized estimator
$\widehat{S}(\theta; y) = 2(\ell(\theta; y) - \sup_{s \in \mathbb{R}} \ell(s; y))$ for $n$
i.i.d. unit-scale Cauchy observations. -/
noncomputable def cauchyLrtStat (n : ℕ) (θ : ℝ) (y : Fin n → ℝ) : ℝ :=
  lrtStat (cauchyLogLik n) Set.univ θ y

/-- Definitional unfolding of `cauchyLrtStat`. -/
lemma cauchyLrtStat_def (n : ℕ) :
    cauchyLrtStat n = fun θ y ↦ lrtStat (cauchyLogLik n) Set.univ θ y := by rfl

/-- Pointwise evaluation of `cauchyLrtStat`. -/
@[simp, grind =] theorem cauchyLrtStat_apply (n : ℕ) (θ : ℝ) (y : Fin n → ℝ) :
    cauchyLrtStat n θ y = lrtStat (cauchyLogLik n) Set.univ θ y := by rfl

private lemma cauchyLogLik_bddAbove_univ (n : ℕ) (y : Fin n → ℝ) :
    BddAbove (Set.range fun s : Set.univ ↦ cauchyLogLik n s.1 y) :=
  ⟨-(n : ℝ) * Real.log Real.pi, by rintro _ ⟨s, rfl⟩; exact cauchyLogLik_le n s.1 y⟩

/-- Nonpositivity of `cauchyLrtStat n θ y`. -/
theorem cauchyLrtStat_nonpos (n : ℕ) (θ : ℝ) (y : Fin n → ℝ) : cauchyLrtStat n θ y ≤ 0 := by
  rw [cauchyLrtStat_apply]
  exact lrtStat_nonpos (Set.mem_univ θ) (cauchyLogLik_bddAbove_univ n y)

/-- Vanishing supremum $\sup_{\theta \in \mathbb{R}} \widehat{S}(\theta; y) = 0$. -/
theorem iSup_cauchyLrtStat_eq_zero (n : ℕ) (y : Fin n → ℝ) :
    (⨆ θ : ℝ, cauchyLrtStat n θ y) = 0 := by
  have hsub := iSup_lrtStat_eq_zero Set.univ_nonempty (cauchyLogLik_bddAbove_univ n y)
  have heq : (⨆ θ : ℝ, cauchyLrtStat n θ y) =
      ⨆ s : Set.univ, lrtStat (cauchyLogLik n) Set.univ s.1 y := by
    let e : ℝ ≃ Set.univ := (Equiv.Set.univ ℝ).symm
    rw [show (fun θ : ℝ ↦ cauchyLrtStat n θ y) =
        (fun s : Set.univ ↦ lrtStat (cauchyLogLik n) Set.univ s.1 y) ∘ e from rfl]
    exact e.iSup_congr fun _ ↦ rfl
  rw [heq, hsub]

/-- For $n \ge 1$, the Cauchy log-likelihood-ratio statistic `cauchyLrtStat n` attains the
Fisher information bound $\Lambda(\widehat{S})(\theta) = n / 2$. -/
theorem lrtLambda_cauchyLrtStat {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) :
    lrtLambda (cauchyIidMeasure n) (cauchyLrtStat n) θ = (n : ℝ) / 2 := by
  obtain ⟨u, hu, hu_ae⟩ := hasScoreAt_cauchyIidMeasure n θ
  have hI_eq : (InformationTheory.fisherInfo (cauchyIidMeasure n) θ).toReal = (n : ℝ) / 2 :=
    fisherInfo_cauchyIidMeasure n θ
  have hI_pos : 0 < (InformationTheory.fisherInfo (cauchyIidMeasure n) θ).toReal := by
    rw [hI_eq]; positivity
  have hdiff : ∀ y : Fin n → ℝ, DifferentiableAt ℝ (fun s ↦ cauchySampleScore n s y) θ :=
    fun y ↦ differentiableWithinAt_univ.mp
      ((cauchySampleScore_isGenEstimator n).differentiableOn y θ (Set.mem_univ θ))
  rw [cauchyLrtStat_def,
    lrtLambda_lrtStat_eq_fisherInfo isOpen_univ (Set.mem_univ θ) hu hI_pos
      (fun s _ y ↦ hasDerivAt_cauchyLogLik n s y) (cauchyLogLik_bddAbove_univ n) hdiff hu_ae.symm
      (integral_deriv_cauchySampleScore_eq n θ hu hu_ae), hI_eq]

private lemma iSup_univ_eq_iSup_rat {f : ℝ → ℝ} (hf : Continuous f)
    (hbdd : BddAbove (Set.range fun s : (Set.univ : Set ℝ) ↦ f s.1)) :
    (⨆ s : (Set.univ : Set ℝ), f s.1) = ⨆ q : ℚ, f q := by
  have hbdd_q : BddAbove (Set.range fun q : ℚ ↦ f q) := by
    obtain ⟨M, hM⟩ := hbdd
    exact ⟨M, by rintro _ ⟨q, rfl⟩; exact hM ⟨⟨q, Set.mem_univ _⟩, rfl⟩⟩
  refine le_antisymm (ciSup_le fun s ↦ le_of_forall_pos_lt_add fun ε hε ↦ ?_)
    (ciSup_le fun q ↦ le_ciSup hbdd ⟨q, Set.mem_univ _⟩)
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := s.1)) ε hε
  obtain ⟨q, hq⟩ := Metric.denseRange_iff.mp (Rat.denseRange_cast (𝕜 := ℝ)) s.1 δ hδ
  rw [dist_comm] at hq
  have hfq := hcont hq
  rw [Real.dist_eq, abs_lt] at hfq
  linarith [le_ciSup hbdd_q q]

/-- The repaired Cauchy log-likelihood `cauchyLogLik n` belongs to $\mathcal{G}_{\mathrm{lrt}}$
on $\mathbb{R}$. -/
theorem cauchyLogLik_isGenLrtEstimator (n : ℕ) :
    IsGenLrtEstimator (cauchyIidMeasure n) Set.univ (cauchySampleScore n) (cauchyLogLik n) := by
  have hderiv_eq : (fun θ y ↦ deriv (fun s ↦ cauchyLogLik n s y) θ) = cauchySampleScore n := by
    ext θ y; exact (hasDerivAt_cauchyLogLik n θ y).deriv
  have hmeas_sup : Measurable (fun y : Fin n → ℝ ↦
      ⨆ s : (Set.univ : Set ℝ), cauchyLogLik n s.1 y) := by
    rw [show (fun y : Fin n → ℝ ↦ ⨆ s : (Set.univ : Set ℝ), cauchyLogLik n s.1 y) =
        fun y ↦ ⨆ q : ℚ, cauchyLogLik n q y from funext fun y ↦
      iSup_univ_eq_iSup_rat (continuous_iff_continuousAt.mpr fun s ↦
        (hasDerivAt_cauchyLogLik n s y).continuousAt) (cauchyLogLik_bddAbove_univ n y)]
    refine measurable_of_Ioi fun a ↦ ?_
    have hbdd_q : ∀ y : Fin n → ℝ, BddAbove (Set.range fun q : ℚ ↦ cauchyLogLik n q y) :=
      fun y ↦ ⟨-(n : ℝ) * Real.log Real.pi, by rintro _ ⟨q, rfl⟩; exact cauchyLogLik_le n q y⟩
    rw [show (fun y : Fin n → ℝ ↦ ⨆ q : ℚ, cauchyLogLik n q y) ⁻¹' Set.Ioi a =
        ⋃ q : ℚ, (cauchyLogLik n q) ⁻¹' Set.Ioi a from by
      ext y; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_iUnion, lt_ciSup_iff (hbdd_q y)]]
    exact MeasurableSet.iUnion fun q : ℚ ↦
      (by rw [cauchyLogLik_def]; fun_prop : Measurable (cauchyLogLik n q)) measurableSet_Ioi
  rw [isGenLrtEstimator_iff, hderiv_eq]
  exact ⟨cauchySampleScore_isGenEstimator n,
    fun y θ _ ↦ (hasDerivAt_cauchyLogLik n θ y).differentiableAt.differentiableWithinAt,
    cauchyLogLik_bddAbove_univ n, hmeas_sup⟩

/-- The Cauchy log-likelihood-ratio statistic `cauchyLrtStat n` belongs to
$\mathcal{G}_{\mathrm{lrt}}$ on $\mathbb{R}$. -/
theorem cauchyLrtStat_isGenLrtEstimator (n : ℕ) :
    IsGenLrtEstimator (cauchyIidMeasure n) Set.univ (cauchySampleScore n) (cauchyLrtStat n) := by
  rw [show cauchyLrtStat n = lrtStat (cauchyLogLik n) Set.univ from
    funext fun θ ↦ funext fun y ↦ cauchyLrtStat_apply n θ y]
  exact (cauchyLogLik_isGenLrtEstimator n).lrtStat isOpen_univ Set.univ_nonempty

end CauchyIidModel

/-! ### Section 7.3.2: Non-Uniqueness of the Cauchy MLE -/

section MultipleScoreRoots

/-- For sample size $n = 2$ and observations $y = (-2, 2)$, the sample score equation
$s(\theta; y) = 0$ admits three distinct roots $-\sqrt{3} < 0 < \sqrt{3}$. -/
theorem cauchySampleScore_multi_roots :
    let y : Fin 2 → ℝ := fun i ↦ if i.1 = 0 then -2 else 2
    IsInducedPointEstimate Set.univ (cauchySampleScore 2) (-√3) y ∧
      IsInducedPointEstimate Set.univ (cauchySampleScore 2) 0 y ∧
      IsInducedPointEstimate Set.univ (cauchySampleScore 2) (√3) y ∧
      -√3 < (0 : ℝ) ∧ (0 : ℝ) < √3 := by
  intro y
  have hsqrt_pos : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [isInducedPointEstimate_iff, Set.mem_univ, true_and]
  refine ⟨?_, ?_, ?_, neg_lt_zero.mpr hsqrt_pos, hsqrt_pos⟩
  · rw [cauchySampleScore_apply, Fin.sum_univ_two, cauchySingleScore_apply,
      cauchySingleScore_apply]
    change 2 * (-2 - -√3) / ((-2 - -√3) ^ 2 + 1) + 2 * (2 - -√3) / ((2 - -√3) ^ 2 + 1) = 0
    have hd1 : (-2 - -√3) ^ 2 + 1 ≠ 0 := by positivity
    have hd2 : (2 - -√3) ^ 2 + 1 ≠ 0 := by positivity
    field_simp [hd1, hd2]; linear_combination (4 * √3) * hsq
  · rw [cauchySampleScore_apply, Fin.sum_univ_two, cauchySingleScore_apply,
      cauchySingleScore_apply]
    change 2 * (-2 - 0) / ((-2 - 0) ^ 2 + 1) + 2 * (2 - 0) / ((2 - 0) ^ 2 + 1) = 0; norm_num
  · rw [cauchySampleScore_apply, Fin.sum_univ_two, cauchySingleScore_apply,
      cauchySingleScore_apply]
    change 2 * (-2 - √3) / ((-2 - √3) ^ 2 + 1) + 2 * (2 - √3) / ((2 - √3) ^ 2 + 1) = 0
    have hd1 : (-2 - √3) ^ 2 + 1 ≠ 0 := by positivity
    have hd2 : (2 - √3) ^ 2 + 1 ≠ 0 := by positivity
    field_simp [hd1, hd2]; linear_combination (-4 * √3) * hsq

/-- For $n = 2$ and $y = (-2, 2)$, the central root $\theta = 0$ is a strict local minimum of
`cauchyLogLik 2 · y`, while both $\pm\sqrt{3}$ attain the global maximum. -/
theorem cauchyLogLik_bimodal_strictLocalMin :
    let y : Fin 2 → ℝ := fun i ↦ if i.1 = 0 then -2 else 2
    cauchyLogLik 2 0 y < cauchyLogLik 2 (√3) y ∧
      cauchyLogLik 2 0 y < cauchyLogLik 2 (-√3) y ∧
      (∀ θ ∈ Set.Ioo (-√3) (√3), θ ≠ 0 → cauchyLogLik 2 0 y < cauchyLogLik 2 θ y) ∧
      (∀ θ : ℝ, cauchyLogLik 2 θ y ≤ cauchyLogLik 2 (√3) y) := by
  intro y
  have hsq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hll : ∀ θ : ℝ,
      cauchyLogLik 2 θ y = -Real.log (16 + (θ ^ 2 - 3) ^ 2) - 2 * Real.log Real.pi := fun θ ↦ by
    rw [cauchyLogLik_apply, Fin.sum_univ_two]
    have ha : 0 < ((-2 : ℝ) - θ) ^ 2 + 1 := by positivity
    have hb : 0 < ((2 : ℝ) - θ) ^ 2 + 1 := by positivity
    have hprod : ((-2 - θ) ^ 2 + 1) * ((2 - θ) ^ 2 + 1) = 16 + (θ ^ 2 - 3) ^ 2 := by ring
    change -(Real.log ((-2 - θ) ^ 2 + 1) + Real.log ((2 - θ) ^ 2 + 1)) - 2 * Real.log Real.pi = _
    rw [← Real.log_mul ha.ne' hb.ne', hprod]
  have h0 : cauchyLogLik 2 0 y = -Real.log 25 - 2 * Real.log Real.pi := by
    rw [hll]; norm_num
  have hp : cauchyLogLik 2 (√3) y = -Real.log 16 - 2 * Real.log Real.pi := by
    rw [hll, hsq]; norm_num
  have hm : cauchyLogLik 2 (-√3) y = -Real.log 16 - 2 * Real.log Real.pi := by
    rw [hll, neg_sq, hsq]; norm_num
  have h16 : Real.log 16 < Real.log 25 := Real.log_lt_log (by norm_num) (by norm_num)
  refine ⟨by linarith, by linarith, fun θ hθ hθ0 ↦ ?_, fun θ ↦ ?_⟩
  · have hθsq_lt : θ ^ 2 < 3 := by nlinarith [hθ.1, hθ.2, hsq]
    have hθsq_pos : 0 < θ ^ 2 := sq_pos_of_ne_zero hθ0
    have hlt25 : 16 + (θ ^ 2 - 3) ^ 2 < 25 := by nlinarith
    have hlog := Real.log_lt_log (by positivity : 0 < 16 + (θ ^ 2 - 3) ^ 2) hlt25
    rw [hll θ, h0]; linarith
  · have hge16 : (16 : ℝ) ≤ 16 + (θ ^ 2 - 3) ^ 2 := by linarith [sq_nonneg (θ ^ 2 - 3)]
    have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hge16
    rw [hll θ, hp]; linarith

end MultipleScoreRoots

/-! ### Section 7.3.3: Cauchy Sample Median vs. Median Score vs. Full Score -/

section CauchySampleMedianComparison

private lemma not_memLp_id_cauchyMedianMeasure_of_not_int {k : ℕ} {θ : ℝ}
    (hnot : ¬ Integrable (fun z : ℝ ↦ z ^ 2 * cauchyMedianPDFReal k θ z) volume) :
    ¬ MemLp (id : ℝ → ℝ) 2 (cauchyMedianMeasure k θ) := by
  intro hmem
  have hint : Integrable (fun z : ℝ ↦ z ^ 2) (cauchyMedianMeasure k θ) := hmem.integrable_sq
  rw [cauchyMedianMeasure_def,
    TauCeti.Probability.integrable_withDensity_ofReal_iff
      (measurable_cauchyMedianPDFReal k θ).aemeasurable
      (ae_of_all _ fun z ↦ (cauchyMedianPDFReal_pos k θ z).le)] at hint
  exact hnot (hint.congr (ae_of_all _ fun z ↦ by simp [smul_eq_mul, mul_comm]))

/-- At sample size $n = 1$ ($k = 0$), the median score attains $\Lambda(\tilde{s})(\theta) = 1 / 2$
whereas the point estimator $\tilde{\theta}(y) = y_1$ has $\Lambda_{\tilde{\theta}}(\theta) = 0$
due to infinite variance. -/
theorem cauchyMedian_n1_eval (θ : ℝ) :
    InformationTheory.genEstimatorLambda (cauchyMedianMeasure 0) (cauchyMedianScore 0) θ = 1 / 2 ∧
      InformationTheory.pointEstimatorLambda (cauchyMedianMeasure 0) id θ = 0 := by
  have hmed_eq : cauchyMedianMeasure 0 = fun s : ℝ ↦ cauchyMeasure s 1 := by
    ext s E hE
    rw [cauchyMedianMeasure_def, cauchyMeasure_of_scale_ne_zero s one_ne_zero,
      withDensity_apply _ hE, withDensity_apply _ hE]
    refine setLIntegral_congr_fun hE fun z _ ↦ ?_
    rw [cauchyPDF_def, cauchyPDFReal_def, cauchyMedianPDFReal_apply]
    simp [NNReal.coe_one, mul_comm, add_comm]
  have hlam : InformationTheory.genEstimatorLambda (cauchyMedianMeasure 0)
      (cauchyMedianScore 0) θ = 1 / 2 := by
    rw [genEstimatorLambda_cauchyMedianScore 0 θ, hmed_eq, fisherInfo_cauchyMeasure θ]
  have hnot_mem : ¬ MemLp (id : ℝ → ℝ) 2 (cauchyMedianMeasure 0 θ) :=
    not_memLp_id_cauchyMedianMeasure_of_not_int (not_integrable_sq_cauchyMedianPDFReal_zero θ)
  have hvar0 : variance (id : ℝ → ℝ) (cauchyMedianMeasure 0 θ) = 0 :=
    variance_of_not_memLp measurable_id.aestronglyMeasurable hnot_mem
  have hpt0 : InformationTheory.pointEstimatorLambda (cauchyMedianMeasure 0) id θ = 0 := by
    rw [InformationTheory.pointEstimatorLambda_def, hvar0, div_zero]
  exact ⟨hlam, hpt0⟩

/-- At sample size $n = 3$ ($k = 1$), the sample median still has infinite variance
(`¬ MemLp id 2 (cauchyMedianMeasure 1 θ)`), so $\Lambda_{\tilde{\theta}}(\theta) = 0$ while
$\Lambda(\tilde{s})(\theta) > 0$. -/
theorem cauchyMedian_n3_variance_infinite (θ : ℝ) :
    ¬ MemLp (id : ℝ → ℝ) 2 (cauchyMedianMeasure 1 θ) ∧
      InformationTheory.pointEstimatorLambda (cauchyMedianMeasure 1) id θ = 0 ∧
      0 < InformationTheory.genEstimatorLambda (cauchyMedianMeasure 1) (cauchyMedianScore 1) θ := by
  have hnot_mem : ¬ MemLp (id : ℝ → ℝ) 2 (cauchyMedianMeasure 1 θ) :=
    not_memLp_id_cauchyMedianMeasure_of_not_int (not_integrable_sq_cauchyMedianPDFReal_one θ)
  have hvar0 : variance (id : ℝ → ℝ) (cauchyMedianMeasure 1 θ) = 0 :=
    variance_of_not_memLp measurable_id.aestronglyMeasurable hnot_mem
  have hpt0 : InformationTheory.pointEstimatorLambda (cauchyMedianMeasure 1) id θ = 0 := by
    rw [InformationTheory.pointEstimatorLambda_def, hvar0, div_zero]
  have hpos : 0 < InformationTheory.genEstimatorLambda (cauchyMedianMeasure 1)
      (cauchyMedianScore 1) θ := by
    rw [genEstimatorLambda_cauchyMedianScore 1 θ]
    exact fisherInfo_cauchyMedianMeasure_pos 1 θ
  exact ⟨hnot_mem, hpt0, hpos⟩

/-- Effective sample size of the Cauchy median score relative to the full $n = 2k + 1$ sample:
$n(\tilde{s}) = (2k + 1) \Lambda(\tilde{s})(\theta) / \Lambda(\hat{s})(\theta)$. -/
noncomputable def cauchyMedianEffectiveSampleSize (k : ℕ) (θ : ℝ) : ℝ :=
  (2 * k + 1 : ℝ) *
    InformationTheory.genEstimatorLambda (cauchyMedianMeasure k) (cauchyMedianScore k) θ /
    InformationTheory.genEstimatorLambda (cauchyIidMeasure (2 * k + 1))
      (cauchySampleScore (2 * k + 1)) θ

/-- Definitional unfolding of `cauchyMedianEffectiveSampleSize`. -/
lemma cauchyMedianEffectiveSampleSize_def (k : ℕ) :
    cauchyMedianEffectiveSampleSize k = fun θ ↦ (2 * k + 1 : ℝ) *
      InformationTheory.genEstimatorLambda (cauchyMedianMeasure k) (cauchyMedianScore k) θ /
      InformationTheory.genEstimatorLambda (cauchyIidMeasure (2 * k + 1))
        (cauchySampleScore (2 * k + 1)) θ := by
  rfl

/-- Pointwise evaluation of `cauchyMedianEffectiveSampleSize`. -/
@[simp, grind =]
theorem cauchyMedianEffectiveSampleSize_apply (k : ℕ) (θ : ℝ) :
    cauchyMedianEffectiveSampleSize k θ = (2 * k + 1 : ℝ) *
      InformationTheory.genEstimatorLambda (cauchyMedianMeasure k) (cauchyMedianScore k) θ /
      InformationTheory.genEstimatorLambda (cauchyIidMeasure (2 * k + 1))
        (cauchySampleScore (2 * k + 1)) θ := by
  rfl

/-- At sample size $n = 1$ ($k = 0$), the median score $\tilde{s}$ equals the full-sample score
$\hat{s}$ in $\Lambda$-information, giving effective sample size $n(\tilde{s}) = 1$. -/
theorem cauchyMedian_n1_score_eq_full (θ : ℝ) :
    InformationTheory.genEstimatorLambda (cauchyMedianMeasure 0) (cauchyMedianScore 0) θ =
      InformationTheory.genEstimatorLambda (cauchyIidMeasure 1) (cauchySampleScore 1) θ ∧
      cauchyMedianEffectiveSampleSize 0 θ = 1 := by
  have hmed : InformationTheory.genEstimatorLambda
      (cauchyMedianMeasure 0) (cauchyMedianScore 0) θ = 1 / 2 := (cauchyMedian_n1_eval θ).1
  have hfull : InformationTheory.genEstimatorLambda
      (cauchyIidMeasure 1) (cauchySampleScore 1) θ = 1 / 2 := by
    simpa using (genEstimatorLambda_cauchySampleScore le_rfl θ).1
  refine ⟨hmed.trans hfull.symm, ?_⟩
  simp [cauchyMedianEffectiveSampleSize_apply, hmed, hfull]

private lemma map_cauchySampleMedian_eq (k : ℕ) (θ : ℝ) :
    (cauchyIidMeasure (2 * k + 1) θ).map (cauchySampleMedian k) = cauchyMedianMeasure k θ := by
  rw [cauchyIidMeasure_apply, iidSampleMeasure_apply, cauchySampleMedian_def,
    cauchyMedianMeasure_eq_map_orderStatistic]

private lemma integrable_mul_cauchyMedianPDFReal_zero {k : ℕ} (hk : 1 ≤ k) :
    Integrable (fun w : ℝ ↦ w * cauchyMedianPDFReal k 0 w) volume := by
  let C : ℝ := ((Nat.factorial (2 * k + 1) : ℝ) / (Nat.factorial k : ℝ) ^ 2) *
    (1 / 4) ^ (k - 1) * Real.pi⁻¹
  refine ((integrable_cauchyMedianPDFReal k 0).add
    ((integrable_cauchyPDFReal 0 (γ := 1)).const_mul C)).mono' (by fun_prop)
    (ae_of_all _ fun w ↦ ?_)
  have hpdf_nn : 0 ≤ cauchyMedianPDFReal k 0 w := (cauchyMedianPDFReal_pos k 0 w).le
  have hcauchy_nn : 0 ≤ cauchyPDFReal 0 1 w := (cauchyPDF_pos 0 one_ne_zero w).le
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpdf_nn]
  by_cases hw : |w| ≤ 1
  · exact (mul_le_of_le_one_left hpdf_nn hw).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) hcauchy_nn))
  · push Not at hw
    have hw_pos : 0 < |w| := zero_lt_one.trans hw
    have hsub_ub : 1 / 2 - Real.arctan |w| / Real.pi ≤ |w|⁻¹ / Real.pi := by
      rw [show 1 / 2 - Real.arctan |w| / Real.pi = Real.arctan |w|⁻¹ / Real.pi by
        rw [Real.arctan_inv_of_pos hw_pos]; field_simp [Real.pi_ne_zero]]
      exact div_le_div_of_nonneg_right (Real.arctan_le_self (inv_nonneg.mpr hw_pos.le))
        Real.pi_pos.le
    have hadd_ub : 1 / 2 + Real.arctan |w| / Real.pi ≤ 1 := by
      have hdiv : Real.arctan |w| / Real.pi < 1 / 2 :=
        (div_lt_iff₀ Real.pi_pos).mpr (by linarith [Real.arctan_lt_pi_div_two |w|])
      linarith
    have harctan_abs : Real.arctan w ^ 2 = Real.arctan |w| ^ 2 := by
      rcases abs_choice w with h | h <;> simp [h]
    have hq_ub : 1 / 4 - Real.arctan w ^ 2 / Real.pi ^ 2 ≤ |w|⁻¹ / Real.pi := by
      have hnn : 0 ≤ 1 / 2 + Real.arctan |w| / Real.pi :=
        add_nonneg (by norm_num) (div_nonneg (Real.arctan_nonneg.mpr hw_pos.le) Real.pi_pos.le)
      rw [harctan_abs, show 1 / 4 - Real.arctan |w| ^ 2 / Real.pi ^ 2 =
          (1 / 2 - Real.arctan |w| / Real.pi) * (1 / 2 + Real.arctan |w| / Real.pi) by ring]
      exact (mul_le_mul hsub_ub hadd_ub hnn (by positivity)).trans_eq (mul_one _)
    have hq_nn : 0 ≤ 1 / 4 - Real.arctan w ^ 2 / Real.pi ^ 2 := by
      have hsq : Real.arctan w ^ 2 ≤ (Real.pi / 2) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan w, Real.arctan_lt_pi_div_two w⟩).le 2
      have hdiv : Real.arctan w ^ 2 / Real.pi ^ 2 ≤ 1 / 4 :=
        (div_le_iff₀ (sq_pos_of_pos Real.pi_pos)).mpr
          (by linarith [show (Real.pi / 2) ^ 2 * 4 = 1 * Real.pi ^ 2 by ring])
      linarith
    have hq_q : 1 / 4 - Real.arctan w ^ 2 / Real.pi ^ 2 ≤ 1 / 4 := by
      linarith [div_nonneg (sq_nonneg (Real.arctan w)) (sq_nonneg Real.pi)]
    have hpow_ub : (1 / 4 - Real.arctan w ^ 2 / Real.pi ^ 2) ^ k ≤
        (1 / 4) ^ (k - 1) * (|w|⁻¹ / Real.pi) := by
      conv_lhs => rw [show k = (k - 1) + 1 from (Nat.sub_add_cancel hk).symm, pow_add, pow_one]
      exact mul_le_mul (pow_le_pow_left₀ hq_nn hq_q (k - 1)) hq_ub hq_nn (by positivity)
    have hfac_nn : 0 ≤ (Nat.factorial (2 * k + 1) : ℝ) / (Nat.factorial k : ℝ) ^ 2 := by
      positivity
    have hinv_nn : 0 ≤ (1 + w ^ 2)⁻¹ := by positivity
    calc
      |w| * cauchyMedianPDFReal k 0 w = ((Nat.factorial (2 * k + 1) : ℝ) /
          (Nat.factorial k : ℝ) ^ 2) * (1 / 4 - Real.arctan w ^ 2 / Real.pi ^ 2) ^ k *
          (|w| * (Real.pi⁻¹ * (1 + w ^ 2)⁻¹)) := by rw [cauchyMedianPDFReal_apply, sub_zero]; ring
      _ ≤ ((Nat.factorial (2 * k + 1) : ℝ) / (Nat.factorial k : ℝ) ^ 2) *
          ((1 / 4) ^ (k - 1) * (|w|⁻¹ / Real.pi)) * (|w| * (Real.pi⁻¹ * (1 + w ^ 2)⁻¹)) := by
          gcongr
      _ = C * cauchyPDFReal 0 1 w := by
          rw [cauchyPDFReal_def, sub_zero, NNReal.coe_one, one_pow, mul_one]
          dsimp only [C]; field_simp [hw_pos.ne']; ring
      _ ≤ cauchyMedianPDFReal k 0 w + C * cauchyPDFReal 0 1 w := le_add_of_nonneg_left hpdf_nn

/-- For every odd sample size $n = 2k + 1 \ge 3$ ($k \ge 1$) and $\theta \in \mathbb{R}$, the
identity map is integrable under `cauchyMedianMeasure k θ`. -/
theorem integrable_id_cauchyMedianMeasure {k : ℕ} (hk : 1 ≤ k) (θ : ℝ) :
    Integrable (id : ℝ → ℝ) (cauchyMedianMeasure k θ) := by
  rw [cauchyMedianMeasure_def, TauCeti.Probability.integrable_withDensity_ofReal_iff
    (measurable_cauchyMedianPDFReal k θ).aemeasurable
    (ae_of_all _ fun z ↦ (cauchyMedianPDFReal_pos k θ z).le)]
  have hshift : Integrable (fun z : ℝ ↦ (z - θ) * cauchyMedianPDFReal k θ z) volume :=
    ((integrable_mul_cauchyMedianPDFReal_zero hk).comp_sub_right θ).congr
      (ae_of_all _ fun z ↦ by simp [cauchyMedianPDFReal_apply])
  exact (hshift.add ((integrable_cauchyMedianPDFReal k θ).const_mul θ)).congr
    (ae_of_all _ fun z ↦ by simp only [Pi.add_apply, smul_eq_mul, id_eq]; ring)

/-- For every odd sample size $n = 2k + 1 \ge 3$ ($k \ge 1$) and $\theta \in \mathbb{R}$, the
sample median distribution `cauchyMedianMeasure k θ` is unbiased for $\theta$. -/
theorem integral_cauchyMedianMeasure_id {k : ℕ} (hk : 1 ≤ k) (θ : ℝ) :
    ∫ z, z ∂(cauchyMedianMeasure k θ) = θ := by
  have hint0 : ∫ w, w * cauchyMedianPDFReal k 0 w = 0 := by
    have heq := integral_neg_eq_self (fun w : ℝ ↦ w * cauchyMedianPDFReal k 0 w) volume
    have hneg : ∫ w, (-w) * cauchyMedianPDFReal k 0 (-w) =
        -∫ w, w * cauchyMedianPDFReal k 0 w := by
      rw [show (fun w : ℝ ↦ (-w) * cauchyMedianPDFReal k 0 (-w)) =
          fun w : ℝ ↦ -(w * cauchyMedianPDFReal k 0 w) from funext fun w ↦ by
        simp [cauchyMedianPDFReal_apply], integral_neg]
    linarith
  have hshift : Integrable (fun z : ℝ ↦ (z - θ) * cauchyMedianPDFReal k θ z) volume :=
    ((integrable_mul_cauchyMedianPDFReal_zero hk).comp_sub_right θ).congr
      (ae_of_all _ fun z ↦ by simp [cauchyMedianPDFReal_apply])
  rw [cauchyMedianMeasure_def, TauCeti.Probability.integral_withDensity_ofReal
    (measurable_cauchyMedianPDFReal k θ).aemeasurable
    (ae_of_all _ fun z ↦ (cauchyMedianPDFReal_pos k θ z).le)]
  simp_rw [smul_eq_mul]
  rw [show (fun z : ℝ ↦ cauchyMedianPDFReal k θ z * z) = fun z : ℝ ↦
      (z - θ) * cauchyMedianPDFReal k θ z + θ * cauchyMedianPDFReal k θ z from funext fun z ↦ by
        ring,
    integral_add hshift ((integrable_cauchyMedianPDFReal k θ).const_mul θ),
    integral_const_mul, integral_cauchyMedianPDFReal_eq_one k θ, mul_one,
    ← integral_add_right_eq_self (fun z : ℝ ↦ (z - θ) * cauchyMedianPDFReal k θ z) θ]
  simpa [cauchyMedianPDFReal_apply] using hint0

/-- For every odd sample size $n = 2k + 1 \ge 3$ ($k \ge 1$) and $\theta \in \mathbb{R}$, the
sample median `cauchySampleMedian k` is an unbiased point estimator of $\theta$ under the i.i.d.
Cauchy model. -/
theorem integral_cauchySampleMedian_eq {k : ℕ} (hk : 1 ≤ k) (θ : ℝ) :
    ∫ y, cauchySampleMedian k y ∂(cauchyIidMeasure (2 * k + 1) θ) = θ := by
  have hint := integral_map (μ := cauchyIidMeasure (2 * k + 1) θ)
    (measurable_cauchySampleMedian k).aemeasurable measurable_id.aestronglyMeasurable
  simp_rw [id_eq, map_cauchySampleMedian_eq, integral_cauchyMedianMeasure_id hk θ] at hint
  exact hint.symm

private lemma cauchyMedianMeasure_eq_map_add_const (k : ℕ) (θ : ℝ) :
    cauchyMedianMeasure k θ = (cauchyMedianMeasure k 0).map (fun w : ℝ ↦ w + θ) := by
  ext s hs
  have hm : Measurable (fun w : ℝ ↦ w + θ) := by fun_prop
  rw [Measure.map_apply hm hs, cauchyMedianMeasure_apply k θ hs,
    cauchyMedianMeasure_apply k 0 (hm hs), ← lintegral_indicator hs,
    ← lintegral_indicator (hm hs), ← lintegral_add_right_eq_self
      (s.indicator fun z ↦ ENNReal.ofReal (cauchyMedianPDFReal k θ z)) θ]
  refine lintegral_congr fun w ↦ ?_
  by_cases hw : w + θ ∈ s <;> simp [hw, cauchyMedianPDFReal_apply]

/-- Translation invariance of the Cauchy sample median variance:
$\mathrm{Var}_{P_{\mathrm{med},\theta}}(\mathrm{id}) =
\mathrm{Var}_{P_{\mathrm{med},0}}(\mathrm{id})$ for all $k \in \mathbb{N}$ and
$\theta \in \mathbb{R}$. -/
theorem variance_cauchyMedianMeasure_id_eq_zero (k : ℕ) (θ : ℝ) :
    variance (id : ℝ → ℝ) (cauchyMedianMeasure k θ) =
      variance (id : ℝ → ℝ) (cauchyMedianMeasure k 0) := by
  have hm : Measurable (fun w : ℝ ↦ w + θ) := by fun_prop
  rw [cauchyMedianMeasure_eq_map_add_const k θ,
    variance_map measurable_id.aemeasurable hm.aemeasurable]
  exact variance_add_const measurable_id.aestronglyMeasurable θ

private lemma memLp_id_cauchyMedianMeasure_of_two_le {k : ℕ} (hk : 2 ≤ k) (s : ℝ) :
    MemLp (id : ℝ → ℝ) 2 (cauchyMedianMeasure k s) := by
  rw [memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable, cauchyMedianMeasure_def,
    TauCeti.Probability.integrable_withDensity_ofReal_iff
      (measurable_cauchyMedianPDFReal k s).aemeasurable
      (ae_of_all _ fun z ↦ (cauchyMedianPDFReal_pos k s z).le)]
  exact (integrable_sq_cauchyMedianPDFReal_of_two_le hk s).congr
    (ae_of_all _ fun z ↦ by simp [smul_eq_mul, mul_comm])

/-- For every $k \ge 2$ ($n = 2k + 1 \ge 5$) and $\theta \in \mathbb{R}$, the sample median has
strictly positive variance. -/
theorem variance_cauchyMedianMeasure_id_pos {k : ℕ} (hk : 2 ≤ k) (θ : ℝ) :
    0 < variance (id : ℝ → ℝ) (cauchyMedianMeasure k θ) := by
  rw [variance_cauchyMedianMeasure_id_eq_zero k θ, variance_eq_integral measurable_id.aemeasurable]
  simp_rw [id_eq]
  rw [integral_cauchyMedianMeasure_id (by omega) 0, cauchyMedianMeasure_def,
    TauCeti.Probability.integral_withDensity_ofReal
      (measurable_cauchyMedianPDFReal k 0).aemeasurable
      (ae_of_all _ fun z ↦ (cauchyMedianPDFReal_pos k 0 z).le)]
  simp_rw [sub_zero, smul_eq_mul, mul_comm (cauchyMedianPDFReal k 0 _)]
  refine (integral_pos_iff_support_of_nonneg
    (fun z ↦ mul_nonneg (sq_nonneg z) (cauchyMedianPDFReal_pos k 0 z).le)
    (integrable_sq_cauchyMedianPDFReal_of_two_le hk 0)).mpr ?_
  have hsub : Set.Ioo (1 : ℝ) 2 ⊆ Function.support (fun z ↦ z ^ 2 * cauchyMedianPDFReal k 0 z) :=
    fun z hz ↦ (mul_pos (sq_pos_of_pos (zero_lt_one.trans hz.1))
      (cauchyMedianPDFReal_pos k 0 z)).ne'
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Real.volume_Ioo]; norm_num

/-- For every $k \ge 2$ ($n = 2k + 1 \ge 5$) and $\theta \in \mathbb{R}$, the median point
estimator has $\Lambda_{\tilde{\theta}}(\theta) = \mathrm{Var}(\tilde{\theta})^{-1} > 0$. -/
theorem pointEstimatorLambda_cauchyMedian_pos {k : ℕ} (hk : 2 ≤ k) (θ : ℝ) :
    InformationTheory.pointEstimatorLambda (cauchyMedianMeasure k) id θ =
        (variance (id : ℝ → ℝ) (cauchyMedianMeasure k θ))⁻¹ ∧
      0 < InformationTheory.pointEstimatorLambda (cauchyMedianMeasure k) id θ := by
  have heq := InformationTheory.pointEstimatorLambda_of_unbiased (P := cauchyMedianMeasure k)
    (T := id) (θ := θ) (Eventually.of_forall fun s ↦ integral_cauchyMedianMeasure_id (by omega) s)
  exact ⟨heq, heq ▸ inv_pos.mpr (variance_cauchyMedianMeasure_id_pos hk θ)⟩

/-- For $k \ge 1$, the generalized estimator $h_{\mathrm{med}}(\theta, z)$ induced by the Cauchy
sample median equals $z - \theta$. -/
theorem pointToGen_cauchyMedian_eq {k : ℕ} (hk : 1 ≤ k) (θ z : ℝ) :
    pointToGen (cauchyMedianMeasure k) id θ z = z - θ := by
  simp only [pointToGen_apply, meanFunc_apply, id_eq, integral_cauchyMedianMeasure_id hk θ]

private lemma continuousAt_integral_sq_cauchyMedianMeasure {k : ℕ} (hk : 2 ≤ k) (θ : ℝ) :
    ContinuousAt (fun s ↦ ∫ z : ℝ, (id z) ^ 2 ∂(cauchyMedianMeasure k s)) θ := by
  rw [show (fun s ↦ ∫ z : ℝ, (id z) ^ 2 ∂(cauchyMedianMeasure k s)) =
      fun s ↦ variance (id : ℝ → ℝ) (cauchyMedianMeasure k 0) + s ^ 2 from funext fun s ↦ by
    have hveq := variance_eq_sub (memLp_id_cauchyMedianMeasure_of_two_le hk s)
    rw [variance_cauchyMedianMeasure_id_eq_zero k s] at hveq
    change variance (id : ℝ → ℝ) (cauchyMedianMeasure k 0) =
      (∫ z : ℝ, (id z) ^ 2 ∂(cauchyMedianMeasure k s)) -
        (∫ z : ℝ, z ∂(cauchyMedianMeasure k s)) ^ 2 at hveq
    rw [integral_cauchyMedianMeasure_id (by omega) s] at hveq
    linarith]
  fun_prop

/-- For $k \ge 2$ ($n = 2k + 1 \ge 5$), the median generalized estimator
$h_{\mathrm{med}}(\theta, z) = z - \theta$ belongs to $\mathcal{G}$ on $\mathbb{R}$. -/
theorem cauchyMedianPointToGen_isGenEstimator {k : ℕ} (hk : 2 ≤ k) :
    IsGenEstimator (cauchyMedianMeasure k) Set.univ (cauchyMedianScore k)
      (pointToGen (cauchyMedianMeasure k) id) := by
  have hmean_eq : meanFunc (cauchyMedianMeasure k) id = id := by
    ext s; rw [meanFunc_apply]; exact integral_cauchyMedianMeasure_id (by omega) s
  refine pointToGen_isGenEstimator isOpen_univ
    (fun s ↦ (hasScoreAt_cauchyMedianMeasure k s).choose)
    (fun s _ ↦ (hasScoreAt_cauchyMedianMeasure k s).choose_spec.1)
    (fun s _ ↦ (hasScoreAt_cauchyMedianMeasure k s).choose_spec.2.symm) measurable_id
    (fun _ _ ↦ Eventually.of_forall (memLp_id_cauchyMedianMeasure_of_two_le hk))
    (fun s _ ↦ continuousAt_integral_sq_cauchyMedianMeasure hk s)
    (by rw [hmean_eq]; exact differentiable_id.differentiableOn)
    (fun _ _ ↦ by rw [hmean_eq]; simp)

/-- For $k \ge 2$ ($n = 2k + 1 \ge 5$), the standardized median generalized estimator
$\bar{h}_{\mathrm{med}}(\theta, z) = (z - \theta) / \sqrt{V(\tilde{\theta})}$ belongs to
$\mathcal{G}$ on $\mathbb{R}$. -/
theorem cauchyMedianStdPointToGen_isGenEstimator {k : ℕ} (hk : 2 ≤ k) :
    IsGenEstimator (cauchyMedianMeasure k) Set.univ (cauchyMedianScore k)
      (stdGenEstimator (cauchyMedianMeasure k) (pointToGen (cauchyMedianMeasure k) id)) := by
  refine (cauchyMedianPointToGen_isGenEstimator hk).stdGenEstimator isOpen_univ
    (fun θ _ ↦ ((cauchyMedianPointToGen_isGenEstimator hk).memLp (Set.mem_univ θ)).integrable
      one_le_two)
    (fun θ _ ↦ ?_) (fun θ _ ↦ ?_) ?_
  · simp_rw [show ∀ z : ℝ, deriv (fun s ↦ pointToGen (cauchyMedianMeasure k) id s z) θ = -1 from
      fun z ↦ deriv_pointToGen_of_unbiased isOpen_univ
        (fun s _ ↦ by rw [meanFunc_apply]; exact integral_cauchyMedianMeasure_id (by omega) s)
        (Set.mem_univ θ) z]
    exact integrable_const (-1 : ℝ)
  · rw [variance_pointToGen measurable_id.aestronglyMeasurable]
    exact variance_cauchyMedianMeasure_id_pos hk θ
  · rw [show (fun s : ℝ ↦
        variance (pointToGen (cauchyMedianMeasure k) id s) (cauchyMedianMeasure k s)) =
        fun _ ↦ variance (id : ℝ → ℝ) (cauchyMedianMeasure k 0) from funext fun s ↦ by
      rw [variance_pointToGen measurable_id.aestronglyMeasurable,
        variance_cauchyMedianMeasure_id_eq_zero k s]]
    exact differentiableOn_const _

private lemma cauchyMedian_point_lt_fisherInfo_of_two_le {k : ℕ} (hk : 2 ≤ k) (θ : ℝ) :
    InformationTheory.pointEstimatorLambda (cauchyMedianMeasure k) id θ <
      (InformationTheory.fisherInfo (cauchyMedianMeasure k) θ).toReal := by
  obtain ⟨u, hu, hu_ae⟩ := hasScoreAt_cauchyMedianMeasure k θ
  have hI_pos : 0 < (InformationTheory.fisherInfo (cauchyMedianMeasure k) θ).toReal :=
    fisherInfo_cauchyMedianMeasure_pos k θ
  have hT_lp : ∀ᶠ s in 𝓝 θ, MemLp (id : ℝ → ℝ) 2 (cauchyMedianMeasure k s) :=
    Eventually.of_forall (memLp_id_cauchyMedianMeasure_of_two_le hk)
  have hT_cont : ContinuousAt (fun s ↦ ∫ z : ℝ, (id z) ^ 2 ∂(cauchyMedianMeasure k s)) θ :=
    continuousAt_integral_sq_cauchyMedianMeasure hk θ
  have hle := hu.pointEstimatorLambda_le_fisherInfo measurable_id hT_lp hT_cont
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  obtain ⟨a, b, _, hae⟩ :=
    (hu.pointEstimatorLambda_eq_fisherInfo_iff measurable_id hT_lp hT_cont hI_pos).mp heq
  have hae_vol : ∀ᵐ z : ℝ ∂volume, z = a * cauchyMedianScore k θ z + b := by
    refine (volume_ac_cauchyMedianMeasure k θ).ae_le ?_
    filter_upwards [hae, hu_ae] with z hz1 hz2
    change id z = a * u z + b at hz1
    rw [id_eq, hz2] at hz1
    exact hz1
  let M : ℝ := |a| * (1 + 4 * (k : ℝ)) + |b| + 1
  have hsub : Set.Ioi M ⊆ {z : ℝ | z ≠ a * cauchyMedianScore k θ z + b} := by
    intro z hz hzeq
    have hm : |a * cauchyMedianScore k θ z| ≤ |a| * (1 + 4 * (k : ℝ)) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_cauchyMedianScore_le k θ z) (abs_nonneg a)
    have h2 : |a * cauchyMedianScore k θ z + b| ≤ |a| * (1 + 4 * (k : ℝ)) + |b| :=
      (abs_add_le _ _).trans (add_le_add hm le_rfl)
    have h1 : a * cauchyMedianScore k θ z + b ≤ |a * cauchyMedianScore k θ z + b| := le_abs_self _
    have hzM : M < z := hz
    dsimp only [M] at hzM
    linarith
  have hvol0 : volume (Set.Ioi M) = 0 := measure_mono_null hsub (ae_iff.mp hae_vol)
  simp [Real.volume_Ioi] at hvol0

/-- For every odd sample size $n = 2k + 1$ and $\theta \in \mathbb{R}$:
1. The pushforward of `cauchyIidMeasure (2 * k + 1) θ` under `cauchySampleMedian k` equals
   `cauchyMedianMeasure k θ`, so `pointEstimatorLambda` of `cauchySampleMedian k` under the i.i.d.
   model equals `pointEstimatorLambda (cauchyMedianMeasure k) id θ`.
2. Strict inequality $\Lambda_{\tilde{\theta}}(\theta) < \Lambda(\tilde{s})(\theta) \le
   \Lambda(\hat{s})(\theta)$ holds for all $k \in \mathbb{N}$ (equality $\Lambda(\tilde{s}) =
   \Lambda(\hat{s})$ at $k = 0$, strict inequality for $k \ge 1$).
3. The effective sample size of the median score satisfies
   $n(\tilde{s}) = 2 \Lambda(\tilde{s})(\theta) \le 2k + 1$. -/
theorem cauchyMedian_point_lt_score_le_full (k : ℕ) (θ : ℝ) :
    (cauchyIidMeasure (2 * k + 1) θ).map (cauchySampleMedian k) = cauchyMedianMeasure k θ ∧
    InformationTheory.pointEstimatorLambda (cauchyIidMeasure (2 * k + 1))
        (cauchySampleMedian k) θ =
      InformationTheory.pointEstimatorLambda (cauchyMedianMeasure k) id θ ∧
    InformationTheory.pointEstimatorLambda (cauchyIidMeasure (2 * k + 1))
        (cauchySampleMedian k) θ <
      InformationTheory.genEstimatorLambda (cauchyMedianMeasure k) (cauchyMedianScore k) θ ∧
    InformationTheory.genEstimatorLambda (cauchyMedianMeasure k) (cauchyMedianScore k) θ ≤
      InformationTheory.genEstimatorLambda (cauchyIidMeasure (2 * k + 1))
        (cauchySampleScore (2 * k + 1)) θ ∧
    cauchyMedianEffectiveSampleSize k θ =
      2 * InformationTheory.genEstimatorLambda (cauchyMedianMeasure k)
        (cauchyMedianScore k) θ ∧
    cauchyMedianEffectiveSampleSize k θ ≤ 2 * k + 1 := by
  have hpt_eq : InformationTheory.pointEstimatorLambda (cauchyIidMeasure (2 * k + 1))
      (cauchySampleMedian k) θ =
      InformationTheory.pointEstimatorLambda (cauchyMedianMeasure k) id θ := by
    have hint_eq : (fun s : ℝ ↦ ∫ y, cauchySampleMedian k y ∂(cauchyIidMeasure (2 * k + 1) s)) =
        fun s : ℝ ↦ ∫ z : ℝ, id z ∂(cauchyMedianMeasure k s) := by
      ext s
      rw [← map_cauchySampleMedian_eq k s,
        integral_map (measurable_cauchySampleMedian k).aemeasurable
        measurable_id.aestronglyMeasurable]
      simp
    have hvar_eq : variance (cauchySampleMedian k) (cauchyIidMeasure (2 * k + 1) θ) =
        variance (id : ℝ → ℝ) (cauchyMedianMeasure k θ) := by
      rw [← map_cauchySampleMedian_eq k θ, variance_map measurable_id.aemeasurable
        (measurable_cauchySampleMedian k).aemeasurable]
      rfl
    rw [InformationTheory.pointEstimatorLambda_def, InformationTheory.pointEstimatorLambda_def,
      hint_eq, hvar_eq]
  have hpt_lt : InformationTheory.pointEstimatorLambda (cauchyIidMeasure (2 * k + 1))
      (cauchySampleMedian k) θ <
      InformationTheory.genEstimatorLambda (cauchyMedianMeasure k) (cauchyMedianScore k) θ := by
    rw [hpt_eq, genEstimatorLambda_cauchyMedianScore k θ]
    rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk1
    · obtain rfl : k = 0 := Nat.lt_one_iff.mp hk0
      have h1 := cauchyMedian_n1_eval θ
      rw [genEstimatorLambda_cauchyMedianScore 0 θ] at h1
      linarith
    · have h3 := cauchyMedian_n3_variance_infinite θ
      rw [genEstimatorLambda_cauchyMedianScore 1 θ] at h3
      linarith
    · exact cauchyMedian_point_lt_fisherInfo_of_two_le hk1 θ
  obtain ⟨u_iid, hu_iid, _⟩ := hasScoreAt_cauchyIidMeasure (2 * k + 1) θ
  obtain ⟨u_med, hu_med, _⟩ := hasScoreAt_cauchyMedianMeasure k θ
  have hPQ : ∀ s : ℝ, cauchyMedianMeasure k s =
      (cauchyIidMeasure (2 * k + 1) s).map (cauchySampleMedian k) :=
    fun s ↦ (map_cauchySampleMedian_eq k s).symm
  have hu_map := hasScoreAt_congr_nhds_eq hu_med hPQ
  have hfi_le_enn : InformationTheory.fisherInfo (cauchyMedianMeasure k) θ ≤
      InformationTheory.fisherInfo (cauchyIidMeasure (2 * k + 1)) θ := by
    rw [InformationTheory.fisherInfo_congr_nhds (Eventually.of_forall hPQ)]
    exact hu_iid.fisherInfo_map_le (measurable_cauchySampleMedian k) hu_map
  have hfi_le : (InformationTheory.fisherInfo (cauchyMedianMeasure k) θ).toReal ≤
      (InformationTheory.fisherInfo (cauchyIidMeasure (2 * k + 1)) θ).toReal :=
    ENNReal.toReal_mono hu_iid.fisherInfo_ne_top hfi_le_enn
  obtain ⟨hfull_eq, _, _⟩ := genEstimatorLambda_cauchySampleScore (by omega : 1 ≤ 2 * k + 1) θ
  have hmed_le_full : InformationTheory.genEstimatorLambda (cauchyMedianMeasure k)
      (cauchyMedianScore k) θ ≤
      InformationTheory.genEstimatorLambda (cauchyIidMeasure (2 * k + 1))
        (cauchySampleScore (2 * k + 1)) θ := by
    rw [genEstimatorLambda_cauchyMedianScore k θ, hfull_eq,
      ← fisherInfo_cauchyIidMeasure (2 * k + 1) θ]
    exact hfi_le
  have hn_pos : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
  have hess_eq : cauchyMedianEffectiveSampleSize k θ =
      2 * InformationTheory.genEstimatorLambda (cauchyMedianMeasure k)
        (cauchyMedianScore k) θ := by
    rw [cauchyMedianEffectiveSampleSize_apply, hfull_eq]
    push_cast
    field_simp [hn_pos.ne']
  have hess_le : cauchyMedianEffectiveSampleSize k θ ≤ 2 * k + 1 := by
    rw [hess_eq]
    have hle' := hmed_le_full
    rw [hfull_eq] at hle'
    push_cast at hle'
    linarith
  exact ⟨map_cauchySampleMedian_eq k θ, hpt_eq, hpt_lt, hmed_le_full, hess_eq, hess_le⟩

/-- For every odd sample size $n = 2k + 1 \ge 3$ ($k \ge 1$) and every $\theta \in \mathbb{R}$,
the Cauchy median score suffers a strict loss of $\Lambda$-information relative to the full-sample
score: $\Lambda(\tilde{s})(\theta) < \Lambda(\hat{s})(\theta)$. -/
theorem cauchyMedianScore_lt_cauchySampleScore_of_pos {k : ℕ} (hk : 1 ≤ k) (θ : ℝ) :
    InformationTheory.genEstimatorLambda (cauchyMedianMeasure k) (cauchyMedianScore k) θ <
      InformationTheory.genEstimatorLambda (cauchyIidMeasure (2 * k + 1))
        (cauchySampleScore (2 * k + 1)) θ := by
  have hPQ : ∀ s : ℝ,
      cauchyMedianMeasure k s = (cauchyIidMeasure (2 * k + 1) s).map (cauchySampleMedian k) :=
    fun s ↦ (map_cauchySampleMedian_eq k s).symm
  obtain ⟨u_iid, hu_iid, hu_iid_ae⟩ := hasScoreAt_cauchyIidMeasure (2 * k + 1) θ
  obtain ⟨u_med, hu_med, hu_med_ae⟩ := hasScoreAt_cauchyMedianMeasure k θ
  let u_map : Lp ℝ 2 ((cauchyIidMeasure (2 * k + 1) θ).map (cauchySampleMedian k)) :=
    (hPQ θ) ▸ u_med
  have hu_map := hasScoreAt_congr_nhds_eq hu_med hPQ
  let hmp : MeasurePreserving (cauchySampleMedian k) (cauchyIidMeasure (2 * k + 1) θ)
      ((cauchyIidMeasure (2 * k + 1) θ).map (cauchySampleMedian k)) :=
    ⟨measurable_cauchySampleMedian k, rfl⟩
  let w : Lp ℝ 2 (cauchyIidMeasure (2 * k + 1) θ) :=
    Lp.compMeasurePreserving (cauchySampleMedian k) hmp u_map
  have hdecomp := hu_iid.norm_sq_eq_add_norm_sq_map (measurable_cauchySampleMedian k) hu_map
  have hdiff_pos : 0 < ‖u_iid - w‖ ^ 2 := by
    refine lt_of_le_of_ne (sq_nonneg _) fun hzero ↦ ?_
    have huw_eq : u_iid = w := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero.symm))
    have hu_map_ae :
        (u_map : ℝ → ℝ) =ᵐ[(cauchyIidMeasure (2 * k + 1) θ).map (cauchySampleMedian k)]
          cauchyMedianScore k θ := by
      have h1 := coeFn_lp_cast_ae (hPQ θ) u_med
      have h2 : (u_map : ℝ → ℝ) =ᵐ[cauchyMedianMeasure k θ] cauchyMedianScore k θ :=
        h1.symm.trans hu_med_ae
      exact (hPQ θ).symm.absolutelyContinuous.ae_le h2
    have hw_ae1 := Lp.coeFn_compMeasurePreserving u_map hmp
    have hw_ae2 :
        (fun y ↦ (u_map : ℝ → ℝ) (cauchySampleMedian k y)) =ᵐ[cauchyIidMeasure (2 * k + 1) θ]
          fun y ↦ cauchyMedianScore k θ (cauchySampleMedian k y) :=
      hmp.quasiMeasurePreserving.ae_eq_comp hu_map_ae
    have hu_eq_w : (u_iid : (Fin (2 * k + 1) → ℝ) → ℝ) =ᵐ[cauchyIidMeasure (2 * k + 1) θ]
        (w : (Fin (2 * k + 1) → ℝ) → ℝ) := by rw [huw_eq]
    have hae_eq : cauchySampleScore (2 * k + 1) θ =ᵐ[cauchyIidMeasure (2 * k + 1) θ]
        fun y ↦ cauchyMedianScore k θ (cauchySampleMedian k y) :=
      (hu_iid_ae.symm.trans hu_eq_w).trans (hw_ae1.trans hw_ae2)
    let y₀ : Fin (2 * k + 1) → ℝ := fun i ↦ if i.1 = 0 then θ - 1 else θ
    have hy₀_score : cauchySampleScore (2 * k + 1) θ y₀ = -1 := by
      rw [cauchySampleScore_apply, Fin.sum_univ_succ]
      have h0 : cauchySingleScore θ (y₀ 0) = -1 := by
        simp [y₀, cauchySingleScore_apply]
        norm_num
      have htail : ∑ i : Fin (2 * k), cauchySingleScore θ (y₀ i.succ) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          simp [y₀, cauchySingleScore_apply]
      rw [h0, htail, add_zero]
    have hmed_zero : cauchyMedianScore k θ θ = 0 := by
      simp [cauchyMedianScore_apply]
    obtain ⟨δ₁, hδ₁, hcont_med⟩ :=
      Metric.continuousAt_iff.mp ((continuous_cauchyMedianScore k θ).continuousAt (x := θ)) (1 / 4)
        (by norm_num)
    obtain ⟨δ₂, hδ₂, hcont_full⟩ :=
      Metric.continuousAt_iff.mp
        ((continuous_cauchySampleScore (2 * k + 1) θ).continuousAt (x := y₀)) (1 / 4)
        (by norm_num)
    let δ : ℝ := min (1 / 4) (min δ₁ δ₂)
    have hδ : 0 < δ := lt_min (by norm_num) (lt_min hδ₁ hδ₂)
    have hδ_quarter : δ ≤ 1 / 4 := min_le_left _ _
    have hδ₁_le : δ ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
    have hδ₂_le : δ ≤ δ₂ := (min_le_right _ _).trans (min_le_right _ _)
    let B : Set (Fin (2 * k + 1) → ℝ) := Set.pi Set.univ fun i ↦ Set.Ioo (y₀ i - δ) (y₀ i + δ)
    have hB_sub : B ⊆ {y : Fin (2 * k + 1) → ℝ |
        cauchySampleScore (2 * k + 1) θ y ≠ cauchyMedianScore k θ (cauchySampleMedian k y)} := by
      intro y hy hEq
      have hdist_full : dist y y₀ < δ₂ := (dist_pi_lt_iff hδ₂).mpr fun i ↦ by
        rw [Real.dist_eq, abs_lt]
        have hi := hy i (Set.mem_univ i)
        constructor <;> linarith [hi.1, hi.2]
      have hfull_err : |cauchySampleScore (2 * k + 1) θ y - (-1)| < 1 / 4 := by
        have hlt := hcont_full hdist_full
        rwa [Real.dist_eq, hy₀_score] at hlt
      have hlo_med : θ - δ < cauchySampleMedian k y := by
        by_contra! hle
        rw [cauchySampleMedian_apply, TauCeti.orderStatistic_le_iff] at hle
        dsimp only at hle
        have hsub0 : Finset.univ.filter (fun i : Fin (2 * k + 1) ↦ y i ≤ θ - δ) ⊆ {0} := by
          intro i hi
          rw [Finset.mem_filter] at hi
          by_contra hne
          rw [Finset.mem_singleton] at hne
          have hne_val : i.1 ≠ 0 := fun h0 ↦ hne (Fin.ext h0)
          have hi_mem : y i ∈ Set.Ioo (y₀ i - δ) (y₀ i + δ) := hy i (Set.mem_univ i)
          have hy₀i : y₀ i = θ := ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hne_val
          rw [hy₀i] at hi_mem
          linarith [hi.2, hi_mem.1]
        have hcard_le : (Finset.univ.filter (fun i : Fin (2 * k + 1) ↦ y i ≤ θ - δ)).card ≤ 1 :=
          (Finset.card_le_card hsub0).trans_eq (Finset.card_singleton 0)
        omega
      have hhi_med : cauchySampleMedian k y < θ + δ := by
        rw [cauchySampleMedian_apply, TauCeti.orderStatistic_lt_iff]
        dsimp only
        have hall : Finset.univ.filter (fun i : Fin (2 * k + 1) ↦ y i < θ + δ) = Finset.univ := by
          rw [Finset.filter_eq_self]
          intro i _
          have hi_mem : y i ∈ Set.Ioo (y₀ i - δ) (y₀ i + δ) := hy i (Set.mem_univ i)
          dsimp only [y₀] at hi_mem
          split_ifs at hi_mem
          · linarith [hi_mem.2]
          · exact hi_mem.2
        rw [hall, Finset.card_univ, Fintype.card_fin]
        omega
      have hdist_med : dist (cauchySampleMedian k y) θ < δ₁ := by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith
      have hmed_err : |cauchyMedianScore k θ (cauchySampleMedian k y)| < 1 / 4 := by
        have hlt := hcont_med hdist_med
        rwa [Real.dist_eq, hmed_zero, sub_zero] at hlt
      have h1 : cauchySampleScore (2 * k + 1) θ y < -3 / 4 := by
        linarith [(abs_lt.mp hfull_err).2]
      have h2 : -1 / 4 < cauchyMedianScore k θ (cauchySampleMedian k y) := by
        linarith [(abs_lt.mp hmed_err).1]
      linarith [hEq]
    have hac : volume ≪ cauchyMeasure θ 1 := by
      rw [cauchyMeasure_of_scale_ne_zero θ one_ne_zero]
      refine withDensity_absolutelyContinuous' (measurable_cauchyPDF θ 1).aemeasurable
        (ae_of_all _ fun x ↦ ?_)
      rw [cauchyPDF_def]
      exact (ENNReal.ofReal_pos.mpr (cauchyPDF_pos θ one_ne_zero x)).ne'
    have hfac_ne : ∀ i : Fin (2 * k + 1),
        cauchyMeasure θ 1 (Set.Ioo (y₀ i - δ) (y₀ i + δ)) ≠ 0 := fun i h0 ↦ by
      have hvol0 := hac h0
      rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hvol0
      linarith
    have hB_ne : cauchyIidMeasure (2 * k + 1) θ B ≠ 0 := by
      rw [cauchyIidMeasure_apply, iidSampleMeasure_apply]
      dsimp only [B]
      rw [Measure.pi_pi]
      exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hfac_ne i
    exact hB_ne (measure_mono_null hB_sub (ae_iff.mp hae_eq))
  have hfi_iid : (InformationTheory.fisherInfo (cauchyIidMeasure (2 * k + 1)) θ).toReal =
      ‖u_iid‖ ^ 2 := hu_iid.toReal_fisherInfo
  have hfi_med : (InformationTheory.fisherInfo (cauchyMedianMeasure k) θ).toReal =
      ‖u_map‖ ^ 2 := by
    rw [InformationTheory.fisherInfo_congr_nhds (Eventually.of_forall hPQ),
      hu_map.toReal_fisherInfo]
  rw [genEstimatorLambda_cauchyMedianScore k θ,
    (genEstimatorLambda_cauchySampleScore (by omega : 1 ≤ 2 * k + 1) θ).1,
    ← fisherInfo_cauchyIidMeasure (2 * k + 1) θ, hfi_iid, hfi_med, hdecomp]
  linarith

/-- For every odd sample size $n = 2k + 1$ and $\theta \in \mathbb{R}$, the effective sample size
of the point median satisfies $n(\tilde{\theta}) = (2k + 1)\mathrm{Eff}^\Lambda(\tilde{\theta}) =
2 \Lambda_{\tilde{\theta}}(\theta) < n(\tilde{s})$. -/
theorem cauchyMedian_point_effectiveSampleSize (k : ℕ) (θ : ℝ) :
    (2 * k + 1 : ℝ) * InformationTheory.pointEstimatorLambdaEff
        (cauchyIidMeasure (2 * k + 1)) (cauchySampleMedian k) θ =
      2 * InformationTheory.pointEstimatorLambda
        (cauchyIidMeasure (2 * k + 1)) (cauchySampleMedian k) θ ∧
    (2 * k + 1 : ℝ) * InformationTheory.pointEstimatorLambdaEff
        (cauchyIidMeasure (2 * k + 1)) (cauchySampleMedian k) θ <
      cauchyMedianEffectiveSampleSize k θ := by
  have hn_pos : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
  have hfi : (InformationTheory.fisherInfo (cauchyIidMeasure (2 * k + 1)) θ).toReal =
      (2 * (k : ℝ) + 1) / 2 := by
    rw [fisherInfo_cauchyIidMeasure]
    push_cast
    ring
  have heq : (2 * (k : ℝ) + 1) * InformationTheory.pointEstimatorLambdaEff
      (cauchyIidMeasure (2 * k + 1)) (cauchySampleMedian k) θ =
      2 * InformationTheory.pointEstimatorLambda
        (cauchyIidMeasure (2 * k + 1)) (cauchySampleMedian k) θ := by
    rw [InformationTheory.pointEstimatorLambdaEff_def, hfi]
    field_simp [hn_pos.ne']
  have hcomp := cauchyMedian_point_lt_score_le_full k θ
  have hlt : (2 * (k : ℝ) + 1) * InformationTheory.pointEstimatorLambdaEff
      (cauchyIidMeasure (2 * k + 1)) (cauchySampleMedian k) θ <
      cauchyMedianEffectiveSampleSize k θ := by
    rw [heq, hcomp.2.2.2.2.1]
    linarith [hcomp.2.2.1]
  exact ⟨by simpa using heq, by simpa using hlt⟩

/-- For every odd sample size $n = 2k + 1 \ge 3$ ($k \ge 1$) and $\theta \in \mathbb{R}$, the
effective sample size of the median score is strictly less than $2k + 1$. -/
theorem cauchyMedianEffectiveSampleSize_lt_of_pos {k : ℕ} (hk : 1 ≤ k) (θ : ℝ) :
    cauchyMedianEffectiveSampleSize k θ < 2 * k + 1 := by
  have hess := (cauchyMedian_point_lt_score_le_full k θ).2.2.2.2.1
  have hlt := cauchyMedianScore_lt_cauchySampleScore_of_pos hk θ
  have hfull := (genEstimatorLambda_cauchySampleScore (by omega : 1 ≤ 2 * k + 1) θ).1
  rw [hfull] at hlt
  push_cast at hlt ⊢
  linarith

end CauchySampleMedianComparison

end Papers.arxiv_2208_03630

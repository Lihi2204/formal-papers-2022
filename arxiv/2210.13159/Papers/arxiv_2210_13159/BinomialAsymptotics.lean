module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan-Hendrik Lorenz, Florian Wörz, "Towards
   an Understanding of Long-Tailed Runtimes of SLS Algorithms", arXiv:2210.13159 (v1),
   https://arxiv.org/abs/2210.13159. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.JohnsonSB
public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import TauCeti.Probability.Distributions.Binomial.Basic
public import Mathlib.Probability.CentralLimitTheorem

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import TauCeti.Probability.Distributions.Bernoulli.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Reciprocal Lognormal–Johnson $S_B$ Bridges, Slutsky's Theorem, and Log-Binomial Asymptotics

Formalization of distributional bridges and asymptotic normality lemmas under standard Lean
axioms: reciprocal lognormal and Johnson $S_B$ laws, order in probability $O_p(a_n)$, estimator
consistency and $\sqrt{n}$-consistency, Slutsky's theorem, and asymptotic normality/lognormality
of log-binomials and independent binomial log-ratios.

## Main declarations

* `hasLaw_one_div_add_logNormal`, `hasLaw_one_div_logNormal`
* `IsOrderInProb`, `IsConsistentEstimator`, `IsSqrtNConsistentEstimator`, `sampleMean`,
  `sampleMean_isSqrtNConsistentEstimator`, `sampleMean_isConsistentEstimator`, `slutsky_add_mul`
* `tendstoInDistribution_binomial_sampleMean_sub`,
  `tendsto_measureReal_log_binomial_taylor_remainder`, `tendstoInDistribution_log_binomial`,
  `tendstoInDistribution_log_binomial_std`, `tendstoInDistribution_exp_log_binomial_std`,
  `tendstoInDistribution_log_ratio_indep_binomial`,
  `tendstoInDistribution_exp_log_ratio_indep_binomial`

## Source correspondence

`main.tex` (Section 4.4 and Appendices B.2–B.3):
* `\label{lem:1/1+Y_for_Y_LogN_ist_SB_verteilt}`, `\label{sec:FirstAppProof}`:
  `hasLaw_one_div_add_logNormal`.
* `\label{lem:InverseOfLogNormal}`: `hasLaw_one_div_logNormal`.
* `\label{sec:SecondAppendixProof}`, `\label{ex:SqrtNConsistentEstimator}`: `IsOrderInProb`,
  `IsConsistentEstimator`, `IsSqrtNConsistentEstimator`, `sampleMean`,
  `sampleMean_isSqrtNConsistentEstimator`, `sampleMean_isConsistentEstimator`, `slutsky_add_mul`.
* `\label{lem:log_binomial_normal}`: `tendstoInDistribution_binomial_sampleMean_sub`,
  `tendsto_measureReal_log_binomial_taylor_remainder`, `tendstoInDistribution_log_binomial`,
  `tendstoInDistribution_log_binomial_std`.
* `\label{cor:binomial_lognormal}`: `tendstoInDistribution_exp_log_binomial_std`,
  `tendstoInDistribution_log_ratio_indep_binomial`,
  `tendstoInDistribution_exp_log_ratio_indep_binomial`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2210_13159

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

section ReciprocalLognormal

/-- If $Y \sim \mathrm{LogN}(\mu, \sigma^2)$ and $c > 0$, then $(c + Y)^{-1}$ follows
$\mathrm{SB}((\mu - \ln c)/\sigma, \sigma^{-1}, c^{-1}, 0)$. -/
theorem hasLaw_one_div_add_logNormal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} {μ c σ : ℝ}
    (hY : HasLaw Y (TauCeti.Probability.logNormalMeasure μ (NNReal.mk (σ ^ 2) (sq_nonneg σ))) P)
    (hc : 0 < c) (hσ : 0 < σ) :
    HasLaw (fun ω ↦ 1 / (c + Y ω))
      (johnsonSBMeasure ((μ - Real.log c) / σ) σ⁻¹ c⁻¹ 0) P := by
  simpa only [one_div] using hY.inv_add_logNormalMeasure hc hσ

/-- The reciprocal of $X \sim \mathrm{LogN}(\mu, v)$ follows $\mathrm{LogN}(-\mu, v)$. -/
theorem hasLaw_one_div_logNormal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μ : ℝ} {v : ℝ≥0}
    (hX : HasLaw X (TauCeti.Probability.logNormalMeasure μ v) P) :
    HasLaw (fun ω ↦ 1 / X ω) (TauCeti.Probability.logNormalMeasure (-μ) v) P := by
  simpa only [one_div] using hX.inv_logNormalMeasure

end ReciprocalLognormal

section OrderInProbAndSlutsky

/-- Stochastic boundedness $X_n \in O_p(a_n)$ along `l`: eventually $a_n \neq 0$, and for
every $\varepsilon > 0$ there is $M > 0$ with eventually $P_n(|X_n / a_n| > M) < \varepsilon$. -/
def IsOrderInProb {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (P : (i : ι) → Measure (Ω i)) (X : (i : ι) → Ω i → ℝ) (a : ι → ℝ) (l : Filter ι) : Prop :=
  (∀ᶠ n in l, a n ≠ 0) ∧
    ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in l, (P n).real {ω | M < |X n ω / a n|} < ε

/-- Unapplied definitional unfolding of `IsOrderInProb`. -/
theorem isOrderInProb_def {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (P : (i : ι) → Measure (Ω i)) (X : (i : ι) → Ω i → ℝ) (a : ι → ℝ) (l : Filter ι) :
    IsOrderInProb P X a l = ((∀ᶠ n in l, a n ≠ 0) ∧ ∀ ε : ℝ, 0 < ε →
      ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in l, (P n).real {ω | M < |X n ω / a n|} < ε) := by rw [IsOrderInProb]

/-- Characterization of `IsOrderInProb`. -/
@[simp]
theorem isOrderInProb_iff {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (P : (i : ι) → Measure (Ω i)) (X : (i : ι) → Ω i → ℝ) (a : ι → ℝ) (l : Filter ι) :
    IsOrderInProb P X a l ↔ (∀ᶠ n in l, a n ≠ 0) ∧ ∀ ε : ℝ, 0 < ε →
      ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in l, (P n).real {ω | M < |X n ω / a n|} < ε :=
  Iff.of_eq (isOrderInProb_def P X a l)

/-- Consistency in probability $\hat{\theta}_n \to_p \theta$ along `l`. -/
def IsConsistentEstimator {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (P : (i : ι) → Measure (Ω i)) (thetaHat : (i : ι) → Ω i → ℝ) (theta : ℝ)
    (l : Filter ι) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {ω | ε ≤ |thetaHat n ω - theta|}) l (𝓝 0)

/-- Unapplied definitional unfolding of `IsConsistentEstimator`. -/
theorem isConsistentEstimator_def {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (P : (i : ι) → Measure (Ω i)) (thetaHat : (i : ι) → Ω i → ℝ) (theta : ℝ) (l : Filter ι) :
    IsConsistentEstimator P thetaHat theta l = (∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ |thetaHat n ω - theta|}) l (𝓝 0)) := by
  rw [IsConsistentEstimator]

/-- Characterization of `IsConsistentEstimator`. -/
@[simp]
theorem isConsistentEstimator_iff {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (P : (i : ι) → Measure (Ω i)) (thetaHat : (i : ι) → Ω i → ℝ) (theta : ℝ) (l : Filter ι) :
    IsConsistentEstimator P thetaHat theta l ↔ ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ |thetaHat n ω - theta|}) l (𝓝 0) :=
  Iff.of_eq (isConsistentEstimator_def P thetaHat theta l)

/-- $\sqrt{n}$-consistency of an estimator: $\hat{\theta}_n - \theta \in O_p(n^{-1/2})$. -/
def IsSqrtNConsistentEstimator {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) (thetaHat : (n : ℕ) → Ω n → ℝ) (theta : ℝ)
    (l : Filter ℕ := atTop) : Prop :=
  IsOrderInProb P (fun n ω ↦ thetaHat n ω - theta) (fun n ↦ (Real.sqrt (n : ℝ))⁻¹) l

/-- Unapplied definitional unfolding of `IsSqrtNConsistentEstimator`. -/
theorem isSqrtNConsistentEstimator_def {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) (thetaHat : (n : ℕ) → Ω n → ℝ) (theta : ℝ) (l : Filter ℕ) :
    IsSqrtNConsistentEstimator P thetaHat theta l =
      IsOrderInProb P (fun n ω ↦ thetaHat n ω - theta) (fun n ↦ (Real.sqrt (n : ℝ))⁻¹) l := by
  rw [IsSqrtNConsistentEstimator]

/-- Characterization of `IsSqrtNConsistentEstimator`. -/
@[simp]
theorem isSqrtNConsistentEstimator_iff {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) (thetaHat : (n : ℕ) → Ω n → ℝ) (theta : ℝ) (l : Filter ℕ) :
    IsSqrtNConsistentEstimator P thetaHat theta l ↔ (∀ᶠ n : ℕ in l, Real.sqrt (n : ℝ) ≠ 0) ∧
      ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧
        ∀ᶠ n : ℕ in l, (P n).real {ω | M < |thetaHat n ω - theta| * Real.sqrt (n : ℝ)} < ε := by
  simp only [isSqrtNConsistentEstimator_def, isOrderInProb_iff, ne_eq, inv_eq_zero,
    div_inv_eq_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]

/-- The empirical sample mean $\overline{X}_n = n^{-1} \sum_{k=0}^{n-1} X_k$. -/
def sampleMean {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ k ∈ Finset.range n, X k ω) / (n : ℝ)

/-- Unapplied definitional unfolding of `sampleMean`. -/
theorem sampleMean_def {Ω : Type*} (X : ℕ → Ω → ℝ) :
    sampleMean X = fun n ω ↦ (∑ k ∈ Finset.range n, X k ω) / (n : ℝ) := by
  ext n ω; rw [sampleMean]

/-- Pointwise evaluation of `sampleMean`. -/
@[simp]
theorem sampleMean_apply {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    sampleMean X n ω = (∑ k ∈ Finset.range n, X k ω) / (n : ℝ) := by rw [sampleMean]

private lemma tendstoInDistribution_congr_limit {ι Ω' Ω'' : Type*} {Ω : ι → Type*}
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {X : (i : ι) → Ω i → E} {Z : Ω' → E} {W : Ω'' → E} {l : Filter ι}
    (hXZ : TendstoInDistribution X l Z P P') (hW : AEMeasurable W P'')
    (hmap : P'.map Z = P''.map W) : TendstoInDistribution X l W P P'' :=
  ⟨hXZ.forall_aemeasurable, hW, (ProbabilityMeasure.toMeasure_injective hmap : (⟨P'.map Z,
    inferInstance⟩ : ProbabilityMeasure E) = ⟨P''.map W, inferInstance⟩) ▸ hXZ.tendsto⟩

private lemma exists_eventually_measureReal_abs_lt_of_tendstoInDistribution
    {ι Ω' : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : (i : ι) → Ω i → ℝ} {Z : Ω' → ℝ} {l : Filter ι}
    (hXZ : TendstoInDistribution X l Z P P') {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ i in l, (P i).real {ω | M < |X i ω|} < ε := by
  let C : ℕ → Set ℝ := fun M ↦ {x : ℝ | (M : ℝ) + 1 ≤ |x|}
  have hC_closed (M : ℕ) : IsClosed (C M) := isClosed_le continuous_const continuous_abs
  have hC_anti : Antitone C := fun a b hab x hx ↦ by
    dsimp [C] at hx ⊢; linarith [show (a : ℝ) ≤ b from Nat.cast_le.mpr hab]
  have hC_inter : (⋂ M : ℕ, C M) = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦
    let ⟨M, hM⟩ := exists_nat_gt |x|
    not_le_of_gt hM (le_trans (le_add_of_nonneg_right zero_le_one) (Set.mem_iInter.mp hx M))
  have htend : Tendsto (fun M : ℕ ↦ (P'.map Z) (C M)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, hC_inter, measure_empty] using tendsto_measure_iInter_atTop
      (fun M ↦ (hC_closed M).nullMeasurableSet) hC_anti ⟨0, measure_ne_top (P'.map Z) _⟩
  obtain ⟨M, hM⟩ :=
    (htend.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hε)))).exists
  have hlt : (l.limsup fun i ↦ ((P i).map (X i)) (C M)) < ENNReal.ofReal ε :=
    (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hXZ.tendsto (hC_closed M)).trans_lt
      (hM.trans ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self hε)))
  refine ⟨(M : ℝ) + 1, by positivity, ?_⟩
  filter_upwards [eventually_lt_of_limsup_lt hlt] with i hi
  rw [Measure.map_apply_of_aemeasurable (hXZ.forall_aemeasurable i)
    (hC_closed M).measurableSet] at hi
  exact (measureReal_mono (show {ω | (M : ℝ) + 1 < |X i ω|} ⊆ X i ⁻¹' C M from
    fun _ h ↦ by dsimp [C] at h ⊢; exact le_of_lt h)).trans_lt (ENNReal.toReal_lt_of_lt_ofReal hi)

/-- Any sequence whose rescaling $(a_n)^{-1} X_n$ converges in distribution along `l` (with
eventually nonzero scales $a_n$) satisfies $X_n \in O_p(a_n)$. -/
theorem isOrderInProb_of_tendstoInDistribution {ι Ω' : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : (i : ι) → Ω i → ℝ} {a : ι → ℝ} {Z : Ω' → ℝ} {l : Filter ι}
    (ha : ∀ᶠ n in l, a n ≠ 0)
    (hXZ : TendstoInDistribution (fun n ω ↦ (a n)⁻¹ * X n ω) l Z P P') :
    IsOrderInProb P X a l := by
  refine ⟨ha, fun ε hε ↦ ?_⟩
  obtain ⟨M, hM, hev⟩ := exists_eventually_measureReal_abs_lt_of_tendstoInDistribution hXZ hε
  exact ⟨M, hM, hev.mono fun n hn ↦ by simpa only [inv_mul_eq_div] using hn⟩

/-- If $\sqrt{n}(\hat{\theta}_n - \theta)$ converges in distribution along `l`, then
$\hat{\theta}_n$ is $\sqrt{n}$-consistent for $\theta$. -/
theorem isSqrtNConsistentEstimator_of_tendstoInDistribution {Ω' : Type*} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {thetaHat : (n : ℕ) → Ω n → ℝ} {theta : ℝ} {Z : Ω' → ℝ} {l : Filter ℕ}
    (hl : ∀ᶠ n : ℕ in l, (0 : ℕ) < n) (hXZ : TendstoInDistribution
      (fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) * (thetaHat n ω - theta)) l Z P P') :
    IsSqrtNConsistentEstimator P thetaHat theta l :=
  isOrderInProb_of_tendstoInDistribution
    (hl.mono fun n hn ↦ inv_ne_zero (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hn)))
    (by simpa only [inv_inv] using hXZ)

/-- If $r_n(\hat{\theta}_n - \theta)$ converges in distribution with $r_n \to +\infty$, then
$\hat{\theta}_n$ is consistent for $\theta$. -/
theorem isConsistentEstimator_of_tendstoInDistribution {ι Ω' : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {thetaHat : (i : ι) → Ω i → ℝ} {theta : ℝ} {r : ι → ℝ} {Z : Ω' → ℝ} {l : Filter ι}
    (hr : Tendsto r l atTop)
    (hXZ : TendstoInDistribution (fun i ω ↦ r i * (thetaHat i ω - theta)) l Z P P') :
    IsConsistentEstimator P thetaHat theta l := fun _ hε ↦ by
  simpa only [smul_eq_mul, Real.norm_eq_abs] using
    tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul hr hXZ hε

private lemma tendstoInDistribution_sqrt_mul_sampleMean_sub {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : MemLp (X 0) 2 P)
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) * (sampleMean X n ω - P[X 0]))
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 Var[X 0; P].toNNReal) := by
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub
    (HasLaw.id (μ := gaussianReal 0 Var[X 0; P].toNNReal)) hX hindep hident
  have h_aem (n : ℕ) :
      AEMeasurable (fun ω ↦ Real.sqrt (n : ℝ) * (sampleMean X n ω - P[X 0])) P :=
    (((Finset.aemeasurable_fun_sum _ fun k _ ↦
      (hident k).aemeasurable_fst).div_const _).sub_const _).const_mul _
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hclt h_aem fun ε hε ↦
    tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have heq (ω : Ω) : Real.sqrt (n : ℝ) * (sampleMean X n ω - P[X 0]) =
      (Real.sqrt (n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, X k ω - (n : ℝ) * P[X 0]) := by
    simp only [sampleMean_apply]; field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']
    rw [Real.sq_sqrt hn_pos.le]
  simp only [heq, dist_self, show {ω : Ω | ε ≤ (0 : ℝ)} = ∅ from
    Set.eq_empty_of_forall_notMem fun _ h ↦ not_le_of_gt hε h, measureReal_empty]

/-- The sample mean of i.i.d. variables with finite second moment is $\sqrt{n}$-consistent. -/
theorem sampleMean_isSqrtNConsistentEstimator {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : MemLp (X 0) 2 P)
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P) :
    IsSqrtNConsistentEstimator (fun _ ↦ P) (sampleMean X) P[X 0] :=
  isSqrtNConsistentEstimator_of_tendstoInDistribution (eventually_ge_atTop 1)
    (tendstoInDistribution_sqrt_mul_sampleMean_sub hX hindep hident)

/-- The sample mean of i.i.d. variables with finite second moment is consistent. -/
theorem sampleMean_isConsistentEstimator {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : MemLp (X 0) 2 P)
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P) :
    IsConsistentEstimator (fun _ ↦ P) (sampleMean X) P[X 0] atTop :=
  isConsistentEstimator_of_tendstoInDistribution
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    (tendstoInDistribution_sqrt_mul_sampleMean_sub hX hindep hident)

/-- **Slutsky's theorem**: if $X_n \to_d Z$ along a countably generated filter `l`, $A_n \to_p a$,
and $B_n \to_p b$ (with $A_n, B_n$ a.e. measurable), then $A_n + B_n X_n \to_d a + b Z$. -/
theorem slutsky_add_mul {ι Ω' : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {l : Filter ι} [l.IsCountablyGenerated] {X A B : (i : ι) → Ω i → ℝ} {Z : Ω' → ℝ} {a b : ℝ}
    (hXZ : TendstoInDistribution X l Z P P') (hA : ∀ i, AEMeasurable (A i) (P i))
    (hB : ∀ i, AEMeasurable (B i) (P i)) (hAa : IsConsistentEstimator P A a l)
    (hBb : IsConsistentEstimator P B b l) :
    TendstoInDistribution (fun i ω ↦ A i ω + B i ω * X i ω) l (fun ω' ↦ a + b * Z ω') P P' := by
  refine hXZ.continuous_comp_prodMk_of_tendsto_measure_dist_ge
    (W := fun i ω ↦ (A i ω, B i ω)) (c := (a, b)) (g := fun p : ℝ × ℝ × ℝ ↦ p.2.1 + p.2.2 * p.1)
    (by fun_prop) (fun i ↦ (hA i).prodMk (hB i)) fun ε hε ↦ ?_
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun i ↦ ?_)
    (by simpa only [add_zero] using (hAa ε hε).add (hBb ε hε))
  refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_union_le _ _)
  simp only [Set.mem_union, Set.mem_ofPred_eq, Prod.dist_eq, Real.dist_eq, le_sup_iff] at hω ⊢
  exact hω

end OrderInProbAndSlutsky

section LogBinomialAsymptotics

private lemma tendsto_charFun_binomial_sampleMean {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) (t : ℝ) :
    Tendsto (fun n ↦ charFun ((Bin(ℝ, m n, ⟨p, hp0.le, hp1.le⟩)).map
        (fun y ↦ Real.sqrt (m n : ℝ) * (y / (m n : ℝ) - p))) t) atTop
      (𝓝 (Complex.exp (-((p * (1 - p) : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2))) := by
  let pI : unitInterval := ⟨p, hp0.le, hp1.le⟩
  let s₀ : ℝ := Real.sqrt (p * (1 - p))
  have hp1_pos : 0 < 1 - p := sub_pos.mpr hp1
  have hs₀_pos : 0 < s₀ := Real.sqrt_pos.mpr (mul_pos hp0 hp1_pos)
  have hs₀_sq : s₀ ^ 2 = p * (1 - p) := Real.sq_sqrt (mul_pos hp0 hp1_pos).le
  let μ₀ : Measure ℝ := Ber((1 : ℝ), 0, pI)
  let U : ℝ → ℝ := fun x ↦ (x - p) / s₀
  have hU_int : ∫ x, U x ∂μ₀ = 0 := by
    rw [integral_bernoulliMeasure]; dsimp [U, pI]; field_simp [hs₀_pos.ne']; ring
  have hU_sq : ∫ x, (U x) ^ 2 ∂μ₀ = 1 := by
    rw [integral_bernoulliMeasure]; simp only [smul_eq_mul, U, pI, div_pow, hs₀_sq]
    field_simp [hp0.ne', hp1_pos.ne']; ring
  have hclt := (tendsto_charFun_inv_sqrt_mul_pow (P := μ₀) (X := U) (by fun_prop)
    hU_int hU_sq (s₀ * t)).comp hm
  have hlim_eq : Complex.exp (-((s₀ * t : ℝ) : ℂ) ^ 2 / 2) =
      Complex.exp (-((p * (1 - p) : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2) := by
    congr 1; push_cast
    rw [mul_pow, show (s₀ : ℂ) ^ 2 = (p : ℂ) * (1 - p) from by exact_mod_cast hs₀_sq]; ring
  refine (hlim_eq ▸ hclt).congr' ?_
  filter_upwards [hm.eventually (eventually_ge_atTop 1)] with n hn
  have hn_pos : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr hn
  have hsq_pos : 0 < Real.sqrt (m n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsq_sq : Real.sqrt (m n : ℝ) ^ 2 = (m n : ℝ) := Real.sq_sqrt hn_pos.le
  let s : ℝ := (Real.sqrt (m n : ℝ))⁻¹ * t
  have hlin (y : ℝ) : Real.sqrt (m n : ℝ) * (y / (m n : ℝ) - p) =
      (Real.sqrt (m n : ℝ))⁻¹ * y + (-(Real.sqrt (m n : ℝ) * p)) := by
    field_simp [hn_pos.ne', hsq_pos.ne']; rw [hsq_sq]; ring
  have hLHS :
      charFun ((Bin(ℝ, m n, pI)).map (fun y ↦ Real.sqrt (m n : ℝ) * (y / (m n : ℝ) - p))) t =
        (1 - (p : ℂ) + (p : ℂ) * Complex.exp (Complex.I * (s : ℂ))) ^ (m n) *
          Complex.exp (((-(Real.sqrt (m n : ℝ) * p) : ℝ) : ℂ) * (t : ℂ) * Complex.I) := by
    rw [show (Bin(ℝ, m n, pI)).map (fun y ↦ Real.sqrt (m n : ℝ) * (y / (m n : ℝ) - p)) =
        ((Bin(ℝ, m n, pI)).map ((Real.sqrt (m n : ℝ))⁻¹ * ·)).map
          (· + (-(Real.sqrt (m n : ℝ) * p))) from by
        rw [Measure.map_congr (ae_of_all _ hlin)]
        exact (Measure.map_map (continuous_id.add continuous_const).measurable
          (continuous_const.mul continuous_id).measurable).symm,
      charFun_map_add_const, charFun_map_mul, TauCeti.Probability.charFun_map_cast_binomial]
    simp only [Real.inner_apply]; dsimp [pI, s]; push_cast; ring
  have hmapU : μ₀.map U = (μ₀.map (· + (-p))).map (s₀⁻¹ * ·) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    exact Measure.map_congr (ae_of_all _ fun x ↦ by
      simp only [Function.comp_def, U, sub_eq_add_neg, inv_mul_eq_div])
  have hm_relC :
      ((m n : ℕ) : ℂ) * (Real.sqrt (m n : ℝ) : ℂ)⁻¹ = (Real.sqrt (m n : ℝ) : ℂ) := by
    exact_mod_cast (by field_simp [hsq_pos.ne']; exact hsq_sq.symm :
      (m n : ℝ) * (Real.sqrt (m n : ℝ))⁻¹ = Real.sqrt (m n : ℝ))
  have hRHS :
      (charFun (μ₀.map U) ((Real.sqrt (m n : ℝ))⁻¹ * (s₀ * t))) ^ (m n) =
        (1 - (p : ℂ) + (p : ℂ) * Complex.exp (Complex.I * (s : ℂ))) ^ (m n) *
          Complex.exp (((-(Real.sqrt (m n : ℝ) * p) : ℝ) : ℂ) * (t : ℂ) * Complex.I) := by
    rw [hmapU, charFun_map_mul, show s₀⁻¹ * ((Real.sqrt (m n : ℝ))⁻¹ * (s₀ * t)) = s from by
      dsimp [s]; field_simp [hs₀_pos.ne'], charFun_map_add_const,
      TauCeti.Probability.charFun_bernoulliMeasure, mul_pow, ← Complex.exp_nat_mul]
    simp only [Real.inner_apply]; dsimp [pI, s]; congr 2; push_cast
    rw [show (m n : ℂ) * (-(p : ℂ) * ((Real.sqrt (m n : ℝ) : ℂ)⁻¹ * t) * Complex.I) =
      -(((m n : ℂ) * (Real.sqrt (m n : ℝ) : ℂ)⁻¹) * p * t * Complex.I) from by ring, hm_relC]
    ring
  exact hRHS.trans hLHS.symm

/-- Central limit theorem for binomial sample means across varying probability spaces: if
$Y_n \sim \mathrm{Bin}(m_n, p)$ with $p \in (0, 1)$ and $m_n \to \infty$, then
$\sqrt{m_n}(Y_n / m_n - p) \to_d \mathcal{N}(0, p(1 - p))$. -/
theorem tendstoInDistribution_binomial_sampleMean_sub {Ω' : Type*} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {m : ℕ → ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hm : Tendsto m atTop atTop)
    {Y : (n : ℕ) → Ω n → ℝ}
    (hY : ∀ n, HasLaw (Y n) ((binomial (m n) ⟨p, hp0.le, hp1.le⟩).map Nat.cast) (P n))
    {W : Ω' → ℝ} (hW : HasLaw W (gaussianReal 0
      (NNReal.mk (p * (1 - p)) (mul_nonneg hp0.le (sub_nonneg.mpr hp1.le)))) P') :
    TendstoInDistribution (fun n ω ↦ Real.sqrt (m n : ℝ) * (Y n ω / (m n : ℝ) - p))
      atTop W P P' := by
  have hX_aem (n : ℕ) :
      AEMeasurable (fun ω ↦ Real.sqrt (m n : ℝ) * (Y n ω / (m n : ℝ) - p)) (P n) :=
    (((hY n).aemeasurable.div_const _).sub_const _).const_mul _
  refine tendstoInDistribution_iff_tendsto_charFun hX_aem hW.aemeasurable |>.mpr fun t ↦ ?_
  rw [show charFun (P'.map W) t = Complex.exp (-((p * (1 - p) : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2) by
    rw [hW.map_eq, charFun_gaussianReal]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_mk]; ring_nf]
  refine (tendsto_charFun_binomial_sampleMean hp0 hp1 hm t).congr fun n ↦
    congrArg (fun μ ↦ charFun μ t) (Eq.symm ?_)
  rw [← (hY n).map_eq, AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hY n).aemeasurable]
  rfl

/-- Asymptotic Taylor remainder convergence in probability for $\log(Y_n / m_n)$ around $p$:
$\sqrt{m_n} (\log(Y_n / m_n) - \log p - (Y_n / m_n - p) / p) \to_p 0$. -/
theorem tendsto_measureReal_log_binomial_taylor_remainder {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {m : ℕ → ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hm : Tendsto m atTop atTop)
    {Y : (n : ℕ) → Ω n → ℝ}
    (hY : ∀ n, HasLaw (Y n) ((binomial (m n) ⟨p, hp0.le, hp1.le⟩).map Nat.cast) (P n))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real {ω | ε ≤ |Real.sqrt (m n : ℝ) *
      (Real.log (Y n ω / (m n : ℝ)) - Real.log p - (Y n ω / (m n : ℝ) - p) / p)|})
      atTop (𝓝 0) := by
  let v : ℝ≥0 := NNReal.mk (p * (1 - p)) (mul_nonneg hp0.le (sub_nonneg.mpr hp1.le))
  refine (tendsto_measureReal_norm_smul_sub_fderiv_ge (Y := fun n ω ↦ Y n ω / (m n : ℝ))
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hm))
    (tendstoInDistribution_binomial_sampleMean_sub hp0 hp1 hm hY
      (HasLaw.id (μ := gaussianReal 0 v)))
    (Real.hasDerivAt_log hp0.ne').hasFDerivAt hε).congr
    fun n ↦ congrArg (P n).real (Set.ext fun ω ↦ ?_)
  simp only [Set.mem_ofPred_eq, Function.comp_def, Real.norm_eq_abs, smul_eq_mul,
    ContinuousLinearMap.toSpanSingleton_apply]
  rw [show Real.sqrt (m n : ℝ) * (Real.log (Y n ω / (m n : ℝ)) - Real.log p) -
      Real.sqrt (m n : ℝ) * (Y n ω / (m n : ℝ) - p) * p⁻¹ = Real.sqrt (m n : ℝ) *
        (Real.log (Y n ω / (m n : ℝ)) - Real.log p - (Y n ω / (m n : ℝ) - p) / p) from by ring]

/-- Log-binomial asymptotic normality: if $Y_n \sim \mathrm{Bin}(m_n, p)$ with $p \in (0, 1)$ and
$m_n \to \infty$, then $\sqrt{m_n}(\log(Y_n / m_n) - \log p) \to_d \mathcal{N}(0, (1 - p)/p)$. -/
theorem tendstoInDistribution_log_binomial {Ω' : Type*} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {m : ℕ → ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hm : Tendsto m atTop atTop)
    {Y : (n : ℕ) → Ω n → ℝ}
    (hY : ∀ n, HasLaw (Y n) ((binomial (m n) ⟨p, hp0.le, hp1.le⟩).map Nat.cast) (P n))
    {W : Ω' → ℝ} (hW : HasLaw W (gaussianReal 0
      (NNReal.mk ((1 - p) / p) (div_nonneg (sub_nonneg.mpr hp1.le) hp0.le))) P') :
    TendstoInDistribution (fun n ω ↦ Real.sqrt (m n : ℝ) * (Real.log (Y n ω / (m n : ℝ)) -
      Real.log p)) atTop W P P' := by
  let v₀ : ℝ≥0 := NNReal.mk (p * (1 - p)) (mul_nonneg hp0.le (sub_nonneg.mpr hp1.le))
  let v₁ : ℝ≥0 := NNReal.mk ((1 - p) / p) (div_nonneg (sub_nonneg.mpr hp1.le) hp0.le)
  have hdelta := (tendstoInDistribution_binomial_sampleMean_sub hp0 hp1 hm hY
    (HasLaw.id (μ := gaussianReal 0 v₀))).smul_sub_of_measurable_of_hasFDerivAt
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hm))
    (fun n ↦ (hY n).aemeasurable.div_const _) Real.measurable_log
    (Real.hasDerivAt_log hp0.ne').hasFDerivAt
  have hlim_law : HasLaw (fun x : ℝ ↦ ContinuousLinearMap.toSpanSingleton ℝ p⁻¹ x)
      (gaussianReal 0 v₁) (gaussianReal 0 v₀) := by
    have hv : NNReal.mk (p⁻¹ ^ 2) (sq_nonneg p⁻¹) * v₀ = v₁ := by
      ext; simp only [NNReal.coe_mul, NNReal.coe_mk, v₀, v₁]; field_simp [hp0.ne']
    simpa only [id_eq, mul_zero, hv, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
      mul_comm _ p⁻¹] using gaussianReal_const_mul (HasLaw.id (μ := gaussianReal 0 v₀)) p⁻¹
  exact tendstoInDistribution_congr_limit hdelta hW.aemeasurable
    (hlim_law.map_eq.trans hW.map_eq.symm)

private lemma tendsto_measureReal_binomial_nonpos {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {m : ℕ → ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hm : Tendsto m atTop atTop)
    {Y : (n : ℕ) → Ω n → ℝ}
    (hY : ∀ n, HasLaw (Y n) ((binomial (m n) ⟨p, hp0.le, hp1.le⟩).map Nat.cast) (P n)) :
    Tendsto (fun n ↦ (P n).real {ω | Y n ω ≤ 0}) atTop (𝓝 0) := by
  have hcons := isConsistentEstimator_of_tendstoInDistribution
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hm))
    (tendstoInDistribution_binomial_sampleMean_sub hp0 hp1 hm hY (HasLaw.id (μ := gaussianReal 0
      (NNReal.mk (p * (1 - p)) (mul_nonneg hp0.le (sub_nonneg.mpr hp1.le))))))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ (hcons p hp0)
  filter_upwards [hm.eventually (eventually_ge_atTop 1)] with n _
  refine measureReal_mono fun ω (hω : Y n ω ≤ 0) ↦ ?_
  have hle : Y n ω / (m n : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hω (Nat.cast_nonneg _)
  simp only [Set.mem_ofPred_eq, abs_of_nonpos (sub_nonpos.mpr (hle.trans hp0.le)), neg_sub]
  linarith

/-- Standardized log-binomial asymptotic normality:
$\sqrt{m_n p / (1 - p)} (\log Y_n - \log(m_n p)) \to_d \mathcal{N}(0, 1)$. -/
theorem tendstoInDistribution_log_binomial_std {Ω' : Type*} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {m : ℕ → ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hm : Tendsto m atTop atTop)
    {Y : (n : ℕ) → Ω n → ℝ}
    (hY : ∀ n, HasLaw (Y n) ((binomial (m n) ⟨p, hp0.le, hp1.le⟩).map Nat.cast) (P n))
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution (fun n ω ↦ Real.sqrt ((m n : ℝ) * p / (1 - p)) *
      (Real.log (Y n ω) - Real.log ((m n : ℝ) * p))) atTop Z P P' := by
  let v₁ : ℝ≥0 := NNReal.mk ((1 - p) / p) (div_nonneg (sub_nonneg.mpr hp1.le) hp0.le)
  have hp1_pos : 0 < 1 - p := sub_pos.mpr hp1
  let c : ℝ := Real.sqrt (p / (1 - p))
  have hc_law : HasLaw (fun x : ℝ ↦ c * x) (gaussianReal 0 1) (gaussianReal 0 v₁) := by
    have hv : NNReal.mk (c ^ 2) (sq_nonneg c) * v₁ = 1 := by
      ext; simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, v₁, c]
      rw [Real.sq_sqrt (div_pos hp0 hp1_pos).le]; field_simp [hp0.ne', hp1_pos.ne']
    simpa only [id_eq, mul_zero, hv] using
      gaussianReal_const_mul (HasLaw.id (μ := gaussianReal 0 v₁)) c
  have hlog_std := tendstoInDistribution_congr_limit
    ((tendstoInDistribution_log_binomial hp0 hp1 hm hY
      (HasLaw.id (μ := gaussianReal 0 v₁))).continuous_comp (g := fun x ↦ c * x) (by fun_prop))
    hZ.aemeasurable (hc_law.map_eq.trans hZ.map_eq.symm)
  have h_aem (n : ℕ) : AEMeasurable (fun ω ↦ Real.sqrt ((m n : ℝ) * p / (1 - p)) *
      (Real.log (Y n ω) - Real.log ((m n : ℝ) * p))) (P n) :=
    ((Real.measurable_log.comp_aemeasurable (hY n).aemeasurable).sub_const _).const_mul _
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hlog_std h_aem fun ε hε ↦
    squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      (tendsto_measureReal_binomial_nonpos hp0 hp1 hm hY)
  filter_upwards [hm.eventually (eventually_ge_atTop 1)] with n hn
  refine measureReal_mono fun ω hω ↦ by_contra fun hlt ↦ ?_
  have hYpos : 0 < Y n ω := not_le.mp hlt
  have hn_pos : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr hn
  have hsqrt : c * Real.sqrt (m n : ℝ) = Real.sqrt ((m n : ℝ) * p / (1 - p)) := by
    dsimp [c]; rw [← Real.sqrt_mul (div_pos hp0 hp1_pos).le]; congr 1; ring
  have heq : Real.sqrt ((m n : ℝ) * p / (1 - p)) * (Real.log (Y n ω) - Real.log ((m n : ℝ) * p)) =
      c * (Real.sqrt (m n : ℝ) * (Real.log (Y n ω / (m n : ℝ)) - Real.log p)) := by
    rw [← hsqrt, Real.log_div hYpos.ne' hn_pos.ne', Real.log_mul hn_pos.ne' hp0.ne']; ring
  exact not_le_of_gt hε (by simpa only [Set.mem_ofPred_eq, Function.comp_def, heq, dist_self]
    using hω)

/-- Standardized exponential log-binomial asymptotic lognormality:
$\exp\bigl(\sqrt{m_n p / (1 - p)}(\log Y_n - \log(m_n p))\bigr) \to_d \mathrm{LogN}(0, 1)$. -/
theorem tendstoInDistribution_exp_log_binomial_std {Ω' : Type*} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {m : ℕ → ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hm : Tendsto m atTop atTop)
    {Y : (n : ℕ) → Ω n → ℝ}
    (hY : ∀ n, HasLaw (Y n) ((binomial (m n) ⟨p, hp0.le, hp1.le⟩).map Nat.cast) (P n))
    {W : Ω' → ℝ} (hW : HasLaw W (TauCeti.Probability.logNormalMeasure 0 1) P') :
    TendstoInDistribution (fun n ω ↦ Real.exp (Real.sqrt ((m n : ℝ) * p / (1 - p)) *
      (Real.log (Y n ω) - Real.log ((m n : ℝ) * p)))) atTop W P P' :=
  tendstoInDistribution_congr_limit ((tendstoInDistribution_log_binomial_std hp0 hp1 hm hY
    (HasLaw.id (μ := gaussianReal 0 1))).continuous_comp (g := Real.exp) Real.continuous_exp)
    hW.aemeasurable
    ((TauCeti.Probability.logNormalMeasure_map_exp 0 1).symm.trans hW.map_eq.symm)

private lemma tendsto_charFun_const_mul_stdNormal {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)]
    {P : (j : ℕ) → Measure (Ω j)} [∀ j, IsProbabilityMeasure (P j)]
    {U : (j : ℕ) → Ω j → ℝ} {c : ℕ → ℝ} {c₀ : ℝ}
    (hU : TendstoInDistribution U atTop (id : ℝ → ℝ) P (gaussianReal 0 1))
    (hc : Tendsto c atTop (𝓝 c₀)) (t : ℝ) :
    Tendsto (fun j ↦ charFun ((P j).map (fun ω ↦ c j * U j ω)) t) atTop
      (𝓝 (Complex.exp (-((c₀ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2)))) := by
  have hcU : TendstoInDistribution (fun j ω ↦ c j * U j ω) atTop (fun x : ℝ ↦ c₀ * x)
      P (gaussianReal 0 1) := by
    refine hU.continuous_comp_prodMk_of_tendsto_measure_dist_ge (W := fun j _ ↦ c j) (c := c₀)
      (g := fun q : ℝ × ℝ ↦ q.2 * q.1) (by fun_prop) (fun _ ↦ aemeasurable_const) fun ε hε ↦
        tendsto_const_nhds.congr' ?_
    filter_upwards [hc.eventually (Metric.ball_mem_nhds c₀ hε)] with j hj
    rw [show {ω : Ω j | ε ≤ dist (c j) c₀} = ∅ from
      Set.eq_empty_of_forall_notMem fun _ h ↦ not_le_of_gt hj h, measureReal_empty]
  have hcf_lim : charFun ((gaussianReal 0 1).map (fun x : ℝ ↦ c₀ * x)) t =
      Complex.exp (-((c₀ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2)) := by
    rw [charFun_map_mul, charFun_gaussianReal]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_one,
      Complex.ofReal_one, one_mul, Complex.ofReal_mul]; ring_nf
  exact hcf_lim ▸ hcU.tendsto_charFun t

private lemma sqrt_div_mul_sqrt_div_eq_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt (a / b) * Real.sqrt (b / a) = 1 := by
  rw [← Real.sqrt_mul (div_nonneg ha.le hb.le), div_mul_div_cancel₀ hb.ne', div_self ha.ne',
    Real.sqrt_one]

/-- Asymptotic normality of the log-ratio of two independent binomial variables: if
$Y_k \sim \mathrm{Bin}(m_1(k), p_1)$ and $Z_k \sim \mathrm{Bin}(m_2(k), p_2)$ are independent for
each $k$ with $p_1, p_2 \in (0, 1)$ and $m_1(k), m_2(k) \to \infty$, then
$(\log(Y_k / Z_k) - \log((m_1(k) p_1)/(m_2(k) p_2))) /
\sqrt{(1 - p_1)/(m_1(k) p_1) + (1 - p_2)/(m_2(k) p_2)} \to_d \mathcal{N}(0, 1)$. -/
theorem tendstoInDistribution_log_ratio_indep_binomial {Ω' : Type*} {Ω : ℕ → Type*}
    [∀ k, MeasurableSpace (Ω k)] {P : (k : ℕ) → Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {m₁ m₂ : ℕ → ℕ} {p₁ p₂ : ℝ} (hp₁₀ : 0 < p₁) (hp₁₁ : p₁ < 1) (hp₂₀ : 0 < p₂) (hp₂₁ : p₂ < 1)
    (hm₁ : Tendsto m₁ atTop atTop) (hm₂ : Tendsto m₂ atTop atTop) {Y Z : (k : ℕ) → Ω k → ℝ}
    (hY : ∀ k, HasLaw (Y k) ((binomial (m₁ k) ⟨p₁, hp₁₀.le, hp₁₁.le⟩).map Nat.cast) (P k))
    (hZ : ∀ k, HasLaw (Z k) ((binomial (m₂ k) ⟨p₂, hp₂₀.le, hp₂₁.le⟩).map Nat.cast) (P k))
    (hYZ : ∀ k, IndepFun (Y k) (Z k) (P k)) {W : Ω' → ℝ} (hW : HasLaw W (gaussianReal 0 1) P') :
    TendstoInDistribution (fun k ω ↦ (Real.log (Y k ω / Z k ω) -
        Real.log ((m₁ k * p₁) / (m₂ k * p₂))) /
        Real.sqrt ((1 - p₁) / ((m₁ k : ℝ) * p₁) + (1 - p₂) / ((m₂ k : ℝ) * p₂)))
      atTop W P P' := by
  let σ₁ : ℕ → ℝ := fun k ↦ Real.sqrt ((1 - p₁) / ((m₁ k : ℝ) * p₁))
  let σ₂ : ℕ → ℝ := fun k ↦ Real.sqrt ((1 - p₂) / ((m₂ k : ℝ) * p₂))
  let τ : ℕ → ℝ := fun k ↦
    Real.sqrt ((1 - p₁) / ((m₁ k : ℝ) * p₁) + (1 - p₂) / ((m₂ k : ℝ) * p₂))
  let U : (k : ℕ) → Ω k → ℝ := fun k ω ↦
    Real.sqrt ((m₁ k : ℝ) * p₁ / (1 - p₁)) * (Real.log (Y k ω) - Real.log ((m₁ k : ℝ) * p₁))
  let V : (k : ℕ) → Ω k → ℝ := fun k ω ↦
    Real.sqrt ((m₂ k : ℝ) * p₂ / (1 - p₂)) * (Real.log (Z k ω) - Real.log ((m₂ k : ℝ) * p₂))
  let α : ℕ → ℝ := fun k ↦ σ₁ k / τ k
  let β : ℕ → ℝ := fun k ↦ σ₂ k / τ k
  have hU_aem (k : ℕ) : AEMeasurable (U k) (P k) :=
    ((Real.measurable_log.comp_aemeasurable (hY k).aemeasurable).sub_const _).const_mul _
  have hV_aem (k : ℕ) : AEMeasurable (V k) (P k) :=
    ((Real.measurable_log.comp_aemeasurable (hZ k).aemeasurable).sub_const _).const_mul _
  have hcomb_charFun :
      TendstoInDistribution (fun k ω ↦ α k * U k ω + (-β k) * V k ω) atTop W P P' := by
    refine tendstoInDistribution_iff_tendsto_charFun
      (fun k ↦ ((hU_aem k).const_mul _).add ((hV_aem k).const_mul _)) hW.aemeasurable |>.mpr
      fun t ↦ ?_
    rw [show charFun (P'.map W) t = Complex.exp (-(t : ℂ) ^ 2 / 2) by
      rw [hW.map_eq, charFun_gaussianReal]
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_one,
        Complex.ofReal_one, one_mul]; ring_nf]
    refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
    have hx_mem (j : ℕ) : (α (ns j), β (ns j)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
      ⟨⟨div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), div_le_one_of_le₀
        (Real.sqrt_le_sqrt (le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hp₂₁.le)
          (mul_nonneg (Nat.cast_nonneg _) hp₂₀.le)))) (Real.sqrt_nonneg _)⟩,
       ⟨div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), div_le_one_of_le₀
        (Real.sqrt_le_sqrt (le_add_of_nonneg_left (div_nonneg (sub_nonneg.mpr hp₁₁.le)
          (mul_nonneg (Nat.cast_nonneg _) hp₁₀.le)))) (Real.sqrt_nonneg _)⟩⟩
    obtain ⟨⟨a₀, b₀⟩, _, ms, hms, hlim_ab⟩ :=
      (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hx_mem
    let φ : ℕ → ℕ := ns ∘ ms
    have hφ : Tendsto φ atTop atTop := hns.comp hms.tendsto_atTop
    have hlim_a := (continuous_fst.tendsto (a₀, b₀)).comp hlim_ab
    have hlim_b := (continuous_snd.tendsto (a₀, b₀)).comp hlim_ab
    have hab_sq : a₀ ^ 2 + b₀ ^ 2 = 1 := by
      have hev_sq : ∀ᶠ j : ℕ in atTop, (α (φ j)) ^ 2 + (β (φ j)) ^ 2 = 1 := by
        filter_upwards [(hm₁.comp hφ).eventually (eventually_ge_atTop 1),
          (hm₂.comp hφ).eventually (eventually_ge_atTop 1)] with j hj1 hj2
        have hv1 : 0 < (1 - p₁) / ((m₁ (φ j) : ℝ) * p₁) :=
          div_pos (sub_pos.mpr hp₁₁) (mul_pos (Nat.cast_pos.mpr hj1) hp₁₀)
        have hv2 : 0 < (1 - p₂) / ((m₂ (φ j) : ℝ) * p₂) :=
          div_pos (sub_pos.mpr hp₂₁) (mul_pos (Nat.cast_pos.mpr hj2) hp₂₀)
        dsimp [α, β, σ₁, σ₂, τ]
        rw [div_pow, div_pow, Real.sq_sqrt hv1.le, Real.sq_sqrt hv2.le,
          Real.sq_sqrt (add_pos hv1 hv2).le, ← add_div, div_self (add_pos hv1 hv2).ne']
      exact tendsto_nhds_unique ((hlim_a.pow 2).add (hlim_b.pow 2))
        (tendsto_const_nhds.congr' (hev_sq.mono fun _ h ↦ h.symm))
    have hprod := (tendsto_charFun_const_mul_stdNormal
      (tendstoInDistribution_log_binomial_std hp₁₀ hp₁₁ (hm₁.comp hφ) (fun j ↦ hY (φ j))
        (HasLaw.id (μ := gaussianReal 0 1))) hlim_a t).mul
      (tendsto_charFun_const_mul_stdNormal
        (tendstoInDistribution_log_binomial_std hp₂₀ hp₂₁ (hm₂.comp hφ) (fun j ↦ hZ (φ j))
          (HasLaw.id (μ := gaussianReal 0 1))) hlim_b.neg t)
    have hexp_prod : Complex.exp (-((a₀ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2)) *
        Complex.exp (-(((-b₀ : ℝ) : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2)) =
          Complex.exp (-(t : ℂ) ^ 2 / 2) := by
      rw [← Complex.exp_add]; congr 1
      have hab_sqC : (a₀ : ℂ) ^ 2 + (b₀ : ℂ) ^ 2 = 1 := by exact_mod_cast hab_sq
      push_cast; linear_combination -((t : ℂ) ^ 2 / 2) * hab_sqC
    refine ⟨ms, (hexp_prod ▸ hprod).congr fun j ↦ ?_⟩
    have hindep_j : IndepFun (fun ω ↦ α (φ j) * U (φ j) ω)
        (fun ω ↦ (-β (φ j)) * V (φ j) ω) (P (φ j)) :=
      (hYZ (φ j)).comp (((Real.measurable_log.sub_const _).const_mul _).const_mul _)
        (((Real.measurable_log.sub_const _).const_mul _).const_mul _)
    exact (congrFun (hindep_j.charFun_map_fun_add_eq_mul ((hU_aem (φ j)).const_mul _)
      ((hV_aem (φ j)).const_mul _)) t).symm
  have hr_aem (k : ℕ) : AEMeasurable (fun ω ↦ (Real.log (Y k ω / Z k ω) -
      Real.log ((m₁ k * p₁) / (m₂ k * p₂))) / τ k) (P k) :=
    (((Real.measurable_log.comp_aemeasurable
      ((hY k).aemeasurable.div (hZ k).aemeasurable)).sub_const _).div_const _)
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hcomb_charFun hr_aem fun ε hε ↦ ?_
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ (by
    simpa only [add_zero] using (tendsto_measureReal_binomial_nonpos hp₁₀ hp₁₁ hm₁ hY).add
      (tendsto_measureReal_binomial_nonpos hp₂₀ hp₂₁ hm₂ hZ))
  filter_upwards [hm₁.eventually (eventually_ge_atTop 1),
    hm₂.eventually (eventually_ge_atTop 1)] with k hk₁ hk₂
  have hm₁_pos : (0 : ℝ) < (m₁ k : ℝ) := Nat.cast_pos.mpr hk₁
  have hm₂_pos : (0 : ℝ) < (m₂ k : ℝ) := Nat.cast_pos.mpr hk₂
  refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_union_le _ _)
  by_cases hYZ_pos : 0 < Y k ω ∧ 0 < Z k ω
  · have hU_eq : σ₁ k * U k ω = Real.log (Y k ω) - Real.log ((m₁ k : ℝ) * p₁) := by
      dsimp [σ₁, U]; rw [← mul_assoc,
        sqrt_div_mul_sqrt_div_eq_one (sub_pos.mpr hp₁₁) (mul_pos hm₁_pos hp₁₀), one_mul]
    have hV_eq : σ₂ k * V k ω = Real.log (Z k ω) - Real.log ((m₂ k : ℝ) * p₂) := by
      dsimp [σ₂, V]; rw [← mul_assoc,
        sqrt_div_mul_sqrt_div_eq_one (sub_pos.mpr hp₂₁) (mul_pos hm₂_pos hp₂₀), one_mul]
    have heq : (Real.log (Y k ω / Z k ω) - Real.log ((m₁ k * p₁) / (m₂ k * p₂))) / τ k =
        α k * U k ω + (-β k) * V k ω := by
      rw [Real.log_div hYZ_pos.1.ne' hYZ_pos.2.ne',
        Real.log_div (mul_pos hm₁_pos hp₁₀).ne' (mul_pos hm₂_pos hp₂₀).ne',
        sub_sub_sub_comm, ← hU_eq, ← hV_eq]
      dsimp [α, β]; ring
    dsimp only [τ] at heq; simp only [Set.mem_ofPred_eq] at hω; rw [heq, dist_self] at hω
    exact False.elim (not_le_of_gt hε hω)
  · rw [not_and_or, not_lt, not_lt] at hYZ_pos
    simpa only [Set.mem_union, Set.mem_ofPred_eq] using hYZ_pos

/-- Asymptotic lognormality of the standardized log-ratio of two independent binomials. -/
theorem tendstoInDistribution_exp_log_ratio_indep_binomial {Ω' : Type*} {Ω : ℕ → Type*}
    [∀ k, MeasurableSpace (Ω k)] {P : (k : ℕ) → Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {m₁ m₂ : ℕ → ℕ} {p₁ p₂ : ℝ} (hp₁₀ : 0 < p₁) (hp₁₁ : p₁ < 1) (hp₂₀ : 0 < p₂) (hp₂₁ : p₂ < 1)
    (hm₁ : Tendsto m₁ atTop atTop) (hm₂ : Tendsto m₂ atTop atTop) {Y Z : (k : ℕ) → Ω k → ℝ}
    (hY : ∀ k, HasLaw (Y k) ((binomial (m₁ k) ⟨p₁, hp₁₀.le, hp₁₁.le⟩).map Nat.cast) (P k))
    (hZ : ∀ k, HasLaw (Z k) ((binomial (m₂ k) ⟨p₂, hp₂₀.le, hp₂₁.le⟩).map Nat.cast) (P k))
    (hYZ : ∀ k, IndepFun (Y k) (Z k) (P k))
    {W : Ω' → ℝ} (hW : HasLaw W (TauCeti.Probability.logNormalMeasure 0 1) P') :
    TendstoInDistribution (fun k ω ↦ Real.exp ((Real.log (Y k ω / Z k ω) -
        Real.log ((m₁ k * p₁) / (m₂ k * p₂))) /
        Real.sqrt ((1 - p₁) / ((m₁ k : ℝ) * p₁) + (1 - p₂) / ((m₂ k : ℝ) * p₂))))
      atTop W P P' :=
  tendstoInDistribution_congr_limit ((tendstoInDistribution_log_ratio_indep_binomial hp₁₀ hp₁₁
    hp₂₀ hp₂₁ hm₁ hm₂ hY hZ hYZ (HasLaw.id (μ := gaussianReal 0 1))).continuous_comp
    (g := Real.exp) Real.continuous_exp) hW.aemeasurable
    ((TauCeti.Probability.logNormalMeasure_map_exp 0 1).symm.trans hW.map_eq.symm)

end LogBinomialAsymptotics

end Papers.arxiv_2210_13159

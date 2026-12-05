module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prajakta Bedekar, Anthony J. Kearsley,
   Paul N. Patrone, "Prevalence Estimation and Optimal Classification Methods to Account for Time
   Dependence in Antibody Levels", arXiv:2208.02127 (v1), https://arxiv.org/abs/2208.02127.
   Original paper copyright (c) 2022 the author(s) (contribution of NIST, not subject to
   copyright in the United States), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Probability.MonteCarlo.Multilevel.Basic
public import Papers.arxiv_2208_02127.PrevalenceEstimation
public import TauCeti.Probability.Distributions.Binomial.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Monte Carlo Unbiasedness and Variance of Prevalence Estimators

Formalizes Equation `(8)` and Appendix A (Lemma A.1 and Theorem A.2) of Prajakta Bedekar,
Anthony J. Kearsley, and Paul N. Patrone, *Prevalence Estimation and Optimal Classification Methods
to Account for Time Dependence in Antibody Levels* (`arXiv:2208.02127v1`).

## Main declarations

- `Papers.arxiv_2208_02127.mcHitCount`, `Papers.arxiv_2208_02127.mcTotalMassEst`: Monte Carlo
  estimator $\widehat{Q}_P(T) = \frac{1}{S} \sum_{i=1}^S \mathds{1}_P(\mathbf{r}_i)$.
- `Papers.arxiv_2208_02127.hasLaw_mcHitCount_binomial`,
  `Papers.arxiv_2208_02127.estimatorBias_mcTotalMassEst_eq_zero`,
  `Papers.arxiv_2208_02127.variance_mcTotalMassEst_eq`,
  `Papers.arxiv_2208_02127.variance_incidenceEst_zero_eq`: Binomial law
  $S \widehat{Q}_P(T) \sim \mathrm{Binomial}(S, Q_P(T))$, zero bias
  $\mathbb{E}[\widehat{Q}_P(T)] = Q_P(T)$ (Lemma A.1), and exact Monte Carlo variances
  $\mathrm{Var}[\widehat{Q}_P(T)]$ and $\mathrm{Var}[\widehat{f}(0)]$.
- `Papers.arxiv_2208_02127.estimatorBias_incidenceEst_eq_zero`,
  `Papers.arxiv_2208_02127.estimatorBias_prevalenceEst_eq_zero`,
  `Papers.arxiv_2208_02127.estimatorBias_mcPrevalenceEst_eq_zero`,
  `Papers.arxiv_2208_02127.exists_nondegenerate_prevalenceEstimation_model`: unbiasedness of
  $\widehat{f}(t)$ and $\widehat{q}(T)$ (Theorem A.2) together with concrete Monte Carlo
  probability-space witness.

## Source correspondence

- Subsection 2.2, Equation `(8)`:
  `Papers.arxiv_2208_02127.mcHitCount`, `Papers.arxiv_2208_02127.mcTotalMassEst`.
- Appendix A (`Unbiasedness of the Estimators`):
  - Lemma A.1: `Papers.arxiv_2208_02127.hasLaw_mcHitCount_binomial`,
    `Papers.arxiv_2208_02127.integral_mcTotalMassEst_eq`,
    `Papers.arxiv_2208_02127.estimatorBias_mcTotalMassEst_eq_zero`,
    `Papers.arxiv_2208_02127.variance_mcTotalMassEst_eq`.
  - Theorem A.2: `Papers.arxiv_2208_02127.integral_incidenceEst_eq`,
    `Papers.arxiv_2208_02127.estimatorBias_incidenceEst_eq_zero`,
    `Papers.arxiv_2208_02127.integral_prevalenceEst_eq`,
    `Papers.arxiv_2208_02127.estimatorBias_prevalenceEst_eq_zero`,
    `Papers.arxiv_2208_02127.estimatorBias_mcPrevalenceEst_eq_zero`.
-/

public section

namespace Papers.arxiv_2208_02127

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

section MonteCarloEstimator

/-- Binary hit count $\sum_{i=1}^S \mathds{1}_{D_P}(X_i)$ for $S$ samples falling in $D_P$. -/
@[expose] noncomputable def mcHitCount {E Ωs : Type*} (DP : Set E) (S : ℕ)
    (X : Fin S → Ωs → E) (ω : Ωs) : ℕ :=
  ∑ i : Fin S, DP.indicator (fun _ ↦ 1) (X i ω)

/-- Definitional unfolding of `Papers.arxiv_2208_02127.mcHitCount`. -/
lemma mcHitCount_def {E Ωs : Type*} (DP : Set E) (S : ℕ)
    (X : Fin S → Ωs → E) (ω : Ωs) :
    mcHitCount DP S X ω = ∑ i : Fin S, DP.indicator (fun _ ↦ 1) (X i ω) := rfl

/-- Monte Carlo estimator $\widehat{Q}_P(T) = \frac{1}{S} \sum_{i=1}^S \mathds{1}_{D_P}(X_i)$
of the positive-region probability mass. -/
@[expose] noncomputable def mcTotalMassEst {E Ωs : Type*} (DP : Set E)
    (S : ℕ) (X : Fin S → Ωs → E) (ω : Ωs) : ℝ :=
  (S : ℝ)⁻¹ * (mcHitCount DP S X ω : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2208_02127.mcTotalMassEst`. -/
lemma mcTotalMassEst_def {E Ωs : Type*} (DP : Set E)
    (S : ℕ) (X : Fin S → Ωs → E) (ω : Ωs) :
    mcTotalMassEst DP S X ω = (S : ℝ)⁻¹ * (mcHitCount DP S X ω : ℝ) := rfl

private lemma hasLaw_indicator_bernoulli {E Ωs : Type*} [MeasurableSpace E] [MeasurableSpace Ωs]
    {P : Measure Ωs} [IsProbabilityMeasure P] {DP : Set E}
    (hDP : MeasurableSet DP) {Y : Ωs → E} (hY : Measurable Y) {p : unitInterval}
    (hp : P (Y ⁻¹' DP) = ENNReal.ofReal (p : ℝ)) :
    HasLaw (fun ω ↦ DP.indicator (fun _ ↦ (1 : ℕ)) (Y ω)) Ber((1 : ℕ), 0, p) P := by
  let ind : E → ℕ := DP.indicator (fun _ ↦ (1 : ℕ))
  have hind_meas : Measurable ind := measurable_const.indicator hDP
  refine ⟨hind_meas.comp hY |>.aemeasurable, Measure.ext_iff_singleton.mpr fun k ↦ ?_⟩
  change (Measure.map (ind ∘ Y) P) {k} = Ber((1 : ℕ), 0, p) {k}
  rw [Measure.map_apply (hind_meas.comp hY) (measurableSet_singleton k),
    ProbabilityTheory.bernoulliMeasure_apply]
  · rcases eq_or_ne k 1 with rfl | hk1
    · have hpre : (ind ∘ Y) ⁻¹' ({1} : Set ℕ) = Y ⁻¹' DP := by
        ext ω; by_cases h : Y ω ∈ DP <;> simp [ind, h]
      rw [hpre, hp, ENNReal.ofReal_eq_coe_nnreal (unitInterval.nonneg p)]
      rfl
    · rcases eq_or_ne k 0 with rfl | hk0
      · have hpre : (ind ∘ Y) ⁻¹' ({0} : Set ℕ) = (Y ⁻¹' DP)ᶜ := by
          ext ω; by_cases h : Y ω ∈ DP <;> simp [ind, h]
        rw [hpre, measure_compl (hY hDP) (measure_ne_top P _), measure_univ, hp,
          ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (unitInterval.nonneg p),
          ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr (unitInterval.le_one p))]
        rfl
      · have hpre : (ind ∘ Y) ⁻¹' ({k} : Set ℕ) = ∅ := by
          ext ω; by_cases h : Y ω ∈ DP <;> simp [ind, h, Ne.symm hk1, Ne.symm hk0]
        rw [hpre, measure_empty]
        simp [hk1.symm, hk0.symm]
  · exact measurableSet_singleton k

/-- Binomial distribution law for the hit count $S \widehat{Q}_P(T) \sim \mathrm{Binomial}(S, p)$
when samples $X_1, \dots, X_S$ are independent with common hitting probability $p$. -/
theorem hasLaw_mcHitCount_binomial {E Ωs : Type*} [MeasurableSpace E] [MeasurableSpace Ωs]
    {P : Measure Ωs} {DP : Set E}
    (hDP : MeasurableSet DP) {S : ℕ} {X : Fin S → Ωs → E}
    (hindep : iIndepFun X P) (hX : ∀ i, Measurable (X i))
    {p : unitInterval} (hp : ∀ i, P (X i ⁻¹' DP) = ENNReal.ofReal (p : ℝ)) :
    HasLaw (mcHitCount DP S X) Bin(S, p) P := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let ind : E → ℕ := DP.indicator (fun _ ↦ (1 : ℕ))
  have hind_meas : Measurable ind := measurable_const.indicator hDP
  have hindep_ind : iIndepFun (fun i ω ↦ ind (X i ω)) P :=
    hindep.comp (fun _ ↦ ind) (fun _ ↦ hind_meas)
  have hber : ∀ i, HasLaw (fun ω ↦ ind (X i ω)) Ber((1 : ℕ), 0, p) P :=
    fun i ↦ hasLaw_indicator_bernoulli hDP (hX i) (hp i)
  have hsum := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hindep_ind hber
  rw [Fintype.card_fin] at hsum
  exact hsum

/-- Integrability of the Monte Carlo estimator $\widehat{Q}_P(T)$. -/
theorem integrable_mcTotalMassEst {E Ωs : Type*} [MeasurableSpace Ωs]
    {P : Measure Ωs} [IsFiniteMeasure P] {DP : Set E}
    {S : ℕ} {X : Fin S → Ωs → E}
    (hX : ∀ i, MeasurableSet (X i ⁻¹' DP)) :
    Integrable (mcTotalMassEst DP S X) P := by
  have hmeas : Measurable (mcTotalMassEst DP S X) := by
    refine measurable_const.mul (measurable_from_top.comp ?_)
    exact Finset.measurable_sum Finset.univ fun i _ ↦ by
      have hind_eq : (fun ω ↦ DP.indicator (fun _ ↦ (1 : ℕ)) (X i ω)) =
          (X i ⁻¹' DP).indicator (fun _ ↦ (1 : ℕ)) := rfl
      rw [hind_eq]
      exact measurable_const.indicator (hX i)
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
  rw [mcTotalMassEst_def, Real.norm_of_nonneg (by positivity)]
  rcases Nat.eq_zero_or_pos S with rfl | hS
  · simp [mcHitCount_def]
  · have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
    have hcnt : (mcHitCount DP S X ω : ℝ) ≤ S := by
      have hle : mcHitCount DP S X ω ≤ S := calc
        mcHitCount DP S X ω = ∑ i : Fin S, DP.indicator (fun _ ↦ (1 : ℕ)) (X i ω) := rfl
        _ ≤ ∑ _i : Fin S, 1 :=
          Finset.sum_le_sum fun i _ ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) _
        _ = S := by simp
      exact_mod_cast hle
    calc
      (S : ℝ)⁻¹ * (mcHitCount DP S X ω : ℝ) ≤ (S : ℝ)⁻¹ * S := by gcongr
      _ = 1 := inv_mul_cancel₀ hSpos.ne'

/-- Expectation of the Monte Carlo estimator $\widehat{Q}_P(T)$:
$\mathbb{E}[\widehat{Q}_P(T)] = p$ when $S \neq 0$ and $X_1, \dots, X_S$ are independent with
common hitting probability $p$. -/
theorem integral_mcTotalMassEst_eq {E Ωs : Type*} [MeasurableSpace E] [MeasurableSpace Ωs]
    {P : Measure Ωs} {DP : Set E}
    (hDP : MeasurableSet DP) {S : ℕ} (hS : S ≠ 0) {X : Fin S → Ωs → E}
    (hindep : iIndepFun X P) (hX : ∀ i, Measurable (X i))
    {p : unitInterval} (hp : ∀ i, P (X i ⁻¹' DP) = ENNReal.ofReal (p : ℝ)) :
    ∫ ω, mcTotalMassEst DP S X ω ∂P = (p : ℝ) := by
  have hbin : HasLaw (mcHitCount DP S X) Bin(S, p) P :=
    hasLaw_mcHitCount_binomial hDP hindep hX hp
  have hcast : HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, S, p) Bin(S, p) :=
    ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  have hbinR : HasLaw (fun ω ↦ (mcHitCount DP S X ω : ℝ)) Bin(ℝ, S, p) P := hcast.comp hbin
  have hint : ∫ ω, (mcHitCount DP S X ω : ℝ) ∂P = (p : ℝ) * S :=
    integral_of_hasLaw_binomial hbinR
  have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS)
  simp_rw [mcTotalMassEst_def]
  rw [integral_const_mul, hint]
  field_simp

/-- Zero-bias statement for $\widehat{Q}_P(T)$:
`estimatorBias (mcTotalMassEst DP S X) p P = 0` when $S \neq 0$ and $X_1, \dots, X_S$ are
independent with common hitting probability $p$. -/
theorem estimatorBias_mcTotalMassEst_eq_zero {E Ωs : Type*} [MeasurableSpace E]
    [MeasurableSpace Ωs] {P : Measure Ωs} {DP : Set E}
    (hDP : MeasurableSet DP) {S : ℕ} (hS : S ≠ 0) {X : Fin S → Ωs → E}
    (hindep : iIndepFun X P) (hX : ∀ i, Measurable (X i))
    {p : unitInterval} (hp : ∀ i, P (X i ⁻¹' DP) = ENNReal.ofReal (p : ℝ)) :
    estimatorBias (mcTotalMassEst DP S X) (p : ℝ) P = 0 := by
  rw [estimatorBias_apply, integral_mcTotalMassEst_eq hDP hS hindep hX hp, sub_self]

/-- Exact variance of the Monte Carlo estimator $\widehat{Q}_P(T)$:
$$\mathrm{Var}[\widehat{Q}_P(T); \mathbb{P}] = \frac{p (1 - p)}{S}.$$ -/
theorem variance_mcTotalMassEst_eq {E Ωs : Type*} [MeasurableSpace E] [MeasurableSpace Ωs]
    {P : Measure Ωs} {DP : Set E}
    (hDP : MeasurableSet DP) {S : ℕ} (hS : S ≠ 0) {X : Fin S → Ωs → E}
    (hindep : iIndepFun X P) (hX : ∀ i, Measurable (X i))
    {p : unitInterval} (hp : ∀ i, P (X i ⁻¹' DP) = ENNReal.ofReal (p : ℝ)) :
    variance (mcTotalMassEst DP S X) P = (p : ℝ) * (1 - (p : ℝ)) / S := by
  have hbin : HasLaw (mcHitCount DP S X) Bin(S, p) P :=
    hasLaw_mcHitCount_binomial hDP hindep hX hp
  have hcast : HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, S, p) Bin(S, p) :=
    ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  have hbinR : HasLaw (fun ω ↦ (mcHitCount DP S X ω : ℝ)) Bin(ℝ, S, p) P := hcast.comp hbin
  have hvar : variance (fun ω ↦ (mcHitCount DP S X ω : ℝ)) P = (p : ℝ) * (1 - p) * S :=
    TauCeti.Probability.variance_of_hasLaw_binomial hbinR
  have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS)
  change variance (fun ω ↦ (S : ℝ)⁻¹ * (mcHitCount DP S X ω : ℝ)) P = _
  rw [variance_const_mul, hvar]
  field_simp

private lemma totalRegionMass_hitProb {E Ωs : Type*} [MeasurableSpace E] [MeasurableSpace Ωs]
    {ρ : Measure E} {Ω DP : Set E} (hDP : MeasurableSet DP) (hDPΩ : DP ⊆ Ω)
    {N : E → ℝ} {R : E → ℕ → ℝ} {f : ℕ → ℝ} {T : ℕ}
    (hN_nonneg : ∀ᵐ r ∂(ρ.restrict Ω), 0 ≤ N r) (hN_int : IntegrableOn N Ω ρ)
    (hN_one : ∫ r in Ω, N r ∂ρ = 1)
    (hR_nonneg : ∀ t ≤ T, ∀ᵐ r ∂(ρ.restrict Ω), 0 ≤ R r t)
    (hR_int : ∀ t ≤ T, IntegrableOn (fun r ↦ R r t) Ω ρ)
    (hR_one : ∀ t ≤ T, ∫ r in Ω, R r t ∂ρ = 1)
    (hR0 : ∀ᵐ r ∂(ρ.restrict Ω), R r 0 = N r)
    (hf : ∀ t ≤ T, 0 ≤ f t) (hq : cumulativePrevalence f T ≤ 1)
    {P : Measure Ωs} {S : ℕ} {X : Fin S → Ωs → E}
    (hX_meas : ∀ i, Measurable (X i))
    (hX_law : ∀ i, HasLaw (X i) (totalProbMeasure ρ Ω N R f T) P) :
    ∃ p : unitInterval, (p : ℝ) = totalRegionMass ρ DP N R f T ∧
      ∀ i, P (X i ⁻¹' DP) = ENNReal.ofReal (p : ℝ) := by
  let μQ := totalProbMeasure ρ Ω N R f T
  have hprob : IsProbabilityMeasure μQ := isProbabilityMeasure_totalProbMeasure
    hN_nonneg hN_int hN_one hR_nonneg hR_int hR_one hR0 hf hq
  have hint_Q : IntegrableOn (fun r ↦ totalDensity N R f r T) Ω ρ :=
    integrableOn_totalDensity f hN_int hR_int
  have hae_Q : ∀ᵐ r ∂(ρ.restrict Ω), 0 ≤ totalDensity N R f r T := by
    have hall : ∀ᵐ r ∂(ρ.restrict Ω), ∀ t ≤ T, 0 ≤ R r t := by
      rw [ae_all_iff]
      intro t
      by_cases ht : t ≤ T
      · exact (hR_nonneg t ht).mono fun r hr _ ↦ hr
      · exact ae_of_all _ fun _ h ↦ absurd h ht
    filter_upwards [hN_nonneg, hall] with r hrN hrR
    exact totalDensity_nonneg hrN hrR hf hq
  have hQP_real : totalRegionMass ρ DP N R f T = μQ.real DP := by
    change ∫ r in DP, totalDensity N R f r T ∂ρ =
      (domainDensityMeasure ρ Ω (fun r ↦ totalDensity N R f r T)).real DP
    exact (domainDensityMeasure_real_eq_of_subset hae_Q hint_Q hDP hDPΩ).symm
  let p : unitInterval := ⟨totalRegionMass ρ DP N R f T,
    by rw [hQP_real]; exact measureReal_nonneg,
    by rw [hQP_real]; exact measureReal_le_one⟩
  refine ⟨p, rfl, fun i ↦ ?_⟩
  have hmap : P.map (X i) = μQ := (hX_law i).map_eq
  have h1 : P (X i ⁻¹' DP) = μQ DP := by rw [← hmap, Measure.map_apply (hX_meas i) hDP]
  rw [h1, show (p : ℝ) = μQ.real DP from hQP_real, ofReal_measureReal]

/-- Direct measure-model bridge for $\widehat{Q}_P(T)$: when $X_1, \dots, X_S$ are independent
draws from `totalProbMeasure ρ Ω N R f T` and $D_P \subseteq \Omega$ is measurable,
$\widehat{Q}_P(T)$ is an unbiased estimator of `totalRegionMass ρ DP N R f T` with variance
$\frac{Q_P(T)(1 - Q_P(T))}{S}$. -/
theorem estimatorBias_and_variance_mcTotalMassEst_of_totalProbMeasure
    {E Ωs : Type*} [MeasurableSpace E] [MeasurableSpace Ωs]
    {ρ : Measure E} {Ω DP : Set E}
    (hDP : MeasurableSet DP) (hDPΩ : DP ⊆ Ω)
    {N : E → ℝ} {R : E → ℕ → ℝ} {f : ℕ → ℝ} {T : ℕ}
    (hN_nonneg : ∀ᵐ r ∂(ρ.restrict Ω), 0 ≤ N r) (hN_int : IntegrableOn N Ω ρ)
    (hN_one : ∫ r in Ω, N r ∂ρ = 1)
    (hR_nonneg : ∀ t ≤ T, ∀ᵐ r ∂(ρ.restrict Ω), 0 ≤ R r t)
    (hR_int : ∀ t ≤ T, IntegrableOn (fun r ↦ R r t) Ω ρ)
    (hR_one : ∀ t ≤ T, ∫ r in Ω, R r t ∂ρ = 1)
    (hR0 : ∀ᵐ r ∂(ρ.restrict Ω), R r 0 = N r)
    (hf : ∀ t ≤ T, 0 ≤ f t) (hq : cumulativePrevalence f T ≤ 1)
    {P : Measure Ωs} {S : ℕ} (hS : S ≠ 0) {X : Fin S → Ωs → E}
    (hindep : iIndepFun X P) (hX_meas : ∀ i, Measurable (X i))
    (hX_law : ∀ i, HasLaw (X i) (totalProbMeasure ρ Ω N R f T) P) :
    let QP := totalRegionMass ρ DP N R f T
    (∫ ω, mcTotalMassEst DP S X ω ∂P = QP) ∧
      estimatorBias (mcTotalMassEst DP S X) QP P = 0 ∧
      variance (mcTotalMassEst DP S X) P = QP * (1 - QP) / S := by
  dsimp only
  obtain ⟨p, hp_eq, hp_law⟩ := totalRegionMass_hitProb hDP hDPΩ hN_nonneg hN_int hN_one
    hR_nonneg hR_int hR_one hR0 hf hq hX_meas hX_law
  rw [← hp_eq]
  exact ⟨integral_mcTotalMassEst_eq hDP hS hindep hX_meas hp_law,
    estimatorBias_mcTotalMassEst_eq_zero hDP hS hindep hX_meas hp_law,
    variance_mcTotalMassEst_eq hDP hS hindep hX_meas hp_law⟩

end MonteCarloEstimator

section UnbiasednessTheorem

variable {E : Type*} [MeasurableSpace E]

/-- Deterministic exactness of `Papers.arxiv_2208_02127.incidenceEst`: when
$\widehat{Q}_P(k) = Q_P(k)$ for all $k \in \{1, \dots, t + 1\}$, $R_P(1) \neq N_P$,
$R(\cdot, 0) = N$ $\rho$-a.e. on $D_P$, and $f(s) \ge 0$ for all $s \le t + 1$, the recursive
estimator $\widehat{f}(t)$ equals $f(t)$ for every $t \in \mathbb{N}$. -/
theorem incidenceEst_eq_of_eq_totalRegionMass {ρ : Measure E} {DP : Set E} {N : E → ℝ}
    {R : E → ℕ → ℝ} {f QHat : ℕ → ℝ} {t : ℕ}
    (hN_int : IntegrableOn N DP ρ)
    (hR_int : ∀ s ≤ t + 1, IntegrableOn (fun r ↦ R r s) DP ρ)
    (hR0 : ∀ᵐ r ∂(ρ.restrict DP), R r 0 = N r)
    (hf : ∀ s ≤ t + 1, 0 ≤ f s)
    (hRP1 : respRegionMass ρ DP R 1 - negRegionMass ρ DP N ≠ 0)
    (hQ : ∀ k, 1 ≤ k → k ≤ t + 1 → QHat k = totalRegionMass ρ DP N R f k) :
    incidenceEst QHat (negRegionMass ρ DP N) (respRegionMass ρ DP R) t = f t := by
  induction t using Nat.strong_induction_on with
  | _ k ih =>
    rw [incidenceEst_def]
    set NP := negRegionMass ρ DP N
    set RP := respRegionMass ρ DP R
    have hQk1 : QHat (k + 1) = totalRegionMass ρ DP N R f (k + 1) :=
      hQ (k + 1) (by omega) le_rfl
    have hQP_succ : totalRegionMass ρ DP N R f (k + 1) =
        NP + f k * (RP 1 - NP) + ∑ s ∈ range k, f s * (RP (k + 1 - s) - NP) :=
      totalRegionMass_succ_eq k hN_int hR_int hR0 hf
    have hih : ∑ s ∈ range k, incidenceEst QHat NP RP s * alphaCoeff (RP (k + 1 - s)) NP (RP 1) =
        ∑ s ∈ range k, f s * ((RP (k + 1 - s) - NP) / (RP 1 - NP)) := by
      refine sum_congr rfl fun s hs ↦ ?_
      have hsk : s < k := mem_range.mp hs
      rw [ih s hsk (fun u hu ↦ hR_int u (by omega)) (fun u hu ↦ hf u (by omega))
        (fun j hj1 hjs ↦ hQ j hj1 (by omega)), alphaCoeff_def]
    rw [hih, betaCoeff_def, hQk1, hQP_succ]
    have hdiv : (∑ s ∈ range k, f s * (RP (k + 1 - s) - NP)) / (RP 1 - NP) =
        ∑ s ∈ range k, f s * ((RP (k + 1 - s) - NP) / (RP 1 - NP)) := by
      rw [sum_div]; refine sum_congr rfl fun s _ ↦ ?_; ring
    calc
      ((NP + f k * (RP 1 - NP) + ∑ s ∈ range k, f s * (RP (k + 1 - s) - NP)) - NP) /
            (RP 1 - NP) -
          ∑ s ∈ range k, f s * ((RP (k + 1 - s) - NP) / (RP 1 - NP))
        = (f k * (RP 1 - NP)) / (RP 1 - NP) := by
          have hnum : (NP + f k * (RP 1 - NP) + ∑ s ∈ range k, f s * (RP (k + 1 - s) - NP)) - NP =
              f k * (RP 1 - NP) + ∑ s ∈ range k, f s * (RP (k + 1 - s) - NP) := by ring
          rw [hnum, add_div, hdiv, add_sub_cancel_right]
      _ = f k := mul_div_cancel_right₀ (f k) hRP1

/-- Deterministic exactness of `Papers.arxiv_2208_02127.prevalenceEst`: when
$\widehat{Q}_P(k) = Q_P(k)$ for all $1 \le k \le T + 1$ and $R_P(1) \neq N_P$,
$\widehat{q}(T) = q(T)$. -/
theorem prevalenceEst_eq_of_eq_totalRegionMass {ρ : Measure E} {DP : Set E} {N : E → ℝ}
    {R : E → ℕ → ℝ} {f QHat : ℕ → ℝ} {T : ℕ}
    (hN_int : IntegrableOn N DP ρ)
    (hR_int : ∀ s ≤ T + 1, IntegrableOn (fun r ↦ R r s) DP ρ)
    (hR0 : ∀ᵐ r ∂(ρ.restrict DP), R r 0 = N r)
    (hf : ∀ s ≤ T + 1, 0 ≤ f s)
    (hRP1 : respRegionMass ρ DP R 1 - negRegionMass ρ DP N ≠ 0)
    (hQ : ∀ k, 1 ≤ k → k ≤ T + 1 → QHat k = totalRegionMass ρ DP N R f k) :
    prevalenceEst QHat (negRegionMass ρ DP N) (respRegionMass ρ DP R) T =
      cumulativePrevalence f T := by
  rw [prevalenceEst_def, cumulativePrevalence_def]
  refine sum_congr rfl fun t ht ↦ ?_
  have htT : t ≤ T := Nat.lt_succ_iff.mp (mem_range.mp ht)
  exact incidenceEst_eq_of_eq_totalRegionMass hN_int
    (fun s hs ↦ hR_int s (by omega)) hR0 (fun s hs ↦ hf s (by omega)) hRP1
    (fun k hk1 hkt ↦ hQ k hk1 (by omega))

/-- Integrability of the random daily incidence estimator $\omega \mapsto \widehat{f}_\omega(t)$
from integrability of the random mass estimators $\widehat{Q}_P(1), \dots, \widehat{Q}_P(t + 1)$. -/
theorem integrable_incidenceEst {Ωs : Type*} [MeasurableSpace Ωs]
    {P : Measure Ωs} [IsFiniteMeasure P]
    {QHat : ℕ → Ωs → ℝ} {NP : ℝ} {RP : ℕ → ℝ} {t : ℕ}
    (hQ_int : ∀ k, 1 ≤ k → k ≤ t + 1 → Integrable (QHat k) P) :
    Integrable (fun ω ↦ incidenceEst (fun k ↦ QHat k ω) NP RP t) P := by
  induction t using Nat.strong_induction_on with
  | _ k ih =>
    have hfun : (fun ω ↦ incidenceEst (fun j ↦ QHat j ω) NP RP k) =
        fun ω ↦ (QHat (k + 1) ω - NP) / (RP 1 - NP) - ∑ s ∈ range k,
          incidenceEst (fun j ↦ QHat j ω) NP RP s * alphaCoeff (RP (k + 1 - s)) NP (RP 1) := by
      ext ω; rw [incidenceEst_def, betaCoeff_def]
    rw [hfun]
    have hbeta : Integrable (fun ω ↦ (QHat (k + 1) ω - NP) / (RP 1 - NP)) P :=
      ((hQ_int (k + 1) (by omega) le_rfl).sub (integrable_const NP)).div_const (RP 1 - NP)
    have hsum : Integrable (fun ω ↦ ∑ s ∈ range k,
        incidenceEst (fun j ↦ QHat j ω) NP RP s * alphaCoeff (RP (k + 1 - s)) NP (RP 1)) P :=
      integrable_finsetSum (range k) fun s hs ↦
        (ih s (mem_range.mp hs) (fun j hj1 hjs ↦
          hQ_int j hj1 (by have := mem_range.mp hs; omega))).mul_const _
    exact hbeta.sub hsum

/-- Integrability of the random cumulative prevalence estimator
$\omega \mapsto \widehat{q}_\omega(T)$. -/
theorem integrable_prevalenceEst {Ωs : Type*} [MeasurableSpace Ωs]
    {P : Measure Ωs} [IsFiniteMeasure P]
    {QHat : ℕ → Ωs → ℝ} {NP : ℝ} {RP : ℕ → ℝ} {T : ℕ}
    (hQ_int : ∀ k, 1 ≤ k → k ≤ T + 1 → Integrable (QHat k) P) :
    Integrable (fun ω ↦ prevalenceEst (fun k ↦ QHat k ω) NP RP T) P := by
  simp_rw [prevalenceEst_def]
  exact integrable_finsetSum (range (T + 1)) fun t ht ↦
    integrable_incidenceEst (fun k hk1 hkt ↦
      hQ_int k hk1 (hkt.trans (Nat.add_le_add_right (Nat.lt_succ_iff.mp (mem_range.mp ht)) 1)))

/-- Expectation of the random incidence estimator $\omega \mapsto \widehat{f}_\omega(t)$ equals
$f(t)$ whenever each $\widehat{Q}_P(k)$ ($1 \le k \le t + 1$) is integrable with expectation
$Q_P(k)$, $R(\cdot, 0) = N$ $\rho$-a.e. on $D_P$, $f(s) \ge 0$, and $R_P(1) \neq N_P$. -/
theorem integral_incidenceEst_eq {Ωs : Type*} [MeasurableSpace Ωs]
    {P : Measure Ωs} [IsProbabilityMeasure P]
    {ρ : Measure E} {DP : Set E} {N : E → ℝ} {R : E → ℕ → ℝ} {f : ℕ → ℝ}
    {QHat : ℕ → Ωs → ℝ} {t : ℕ}
    (hN_int : IntegrableOn N DP ρ)
    (hR_int : ∀ s ≤ t + 1, IntegrableOn (fun r ↦ R r s) DP ρ)
    (hR0 : ∀ᵐ r ∂(ρ.restrict DP), R r 0 = N r)
    (hf : ∀ s ≤ t + 1, 0 ≤ f s)
    (hRP1 : respRegionMass ρ DP R 1 - negRegionMass ρ DP N ≠ 0)
    (hQ_int : ∀ k, 1 ≤ k → k ≤ t + 1 → Integrable (QHat k) P)
    (hQ_exp : ∀ k, 1 ≤ k → k ≤ t + 1 → ∫ ω, QHat k ω ∂P = totalRegionMass ρ DP N R f k) :
    ∫ ω, incidenceEst (fun k ↦ QHat k ω) (negRegionMass ρ DP N) (respRegionMass ρ DP R) t ∂P =
      f t := by
  set NP := negRegionMass ρ DP N
  set RP := respRegionMass ρ DP R
  induction t using Nat.strong_induction_on with
  | _ k ih =>
    have hbeta_int : Integrable (fun ω ↦ betaCoeff (QHat (k + 1) ω) NP (RP 1)) P := by
      simp_rw [betaCoeff_def]
      exact ((hQ_int (k + 1) (by omega) le_rfl).sub (integrable_const NP)).div_const (RP 1 - NP)
    have hterm_int : ∀ s ∈ range k, Integrable (fun ω ↦
        incidenceEst (fun j ↦ QHat j ω) NP RP s * alphaCoeff (RP (k + 1 - s)) NP (RP 1)) P :=
      fun s hs ↦ (integrable_incidenceEst (fun j hj1 hjs ↦
        hQ_int j hj1 (by have := mem_range.mp hs; omega))).mul_const _
    have hlin : ∫ ω, incidenceEst (fun j ↦ QHat j ω) NP RP k ∂P =
        incidenceEst (fun j ↦ ∫ ω, QHat j ω ∂P) NP RP k := by
      rw [incidenceEst_def (fun j ↦ ∫ ω, QHat j ω ∂P)]
      have hfun : (fun ω ↦ incidenceEst (fun j ↦ QHat j ω) NP RP k) =
          fun ω ↦ betaCoeff (QHat (k + 1) ω) NP (RP 1) - ∑ s ∈ range k,
            incidenceEst (fun j ↦ QHat j ω) NP RP s * alphaCoeff (RP (k + 1 - s)) NP (RP 1) := by
        ext ω; exact incidenceEst_def _ NP RP k
      have hbeta_exp : ∫ ω, betaCoeff (QHat (k + 1) ω) NP (RP 1) ∂P =
          betaCoeff (∫ ω, QHat (k + 1) ω ∂P) NP (RP 1) := by
        simp_rw [betaCoeff_def]
        rw [integral_div, integral_sub (hQ_int (k + 1) (by omega) le_rfl) (integrable_const NP),
          integral_const, smul_eq_mul, probReal_univ, one_mul]
      rw [hfun, integral_sub hbeta_int (integrable_finsetSum (range k) hterm_int), hbeta_exp,
        integral_finsetSum (range k) hterm_int]
      refine congrArg _ (sum_congr rfl fun s hs ↦ ?_)
      have hsk : s < k := mem_range.mp hs
      rw [integral_mul_const, ih s hsk (fun u hu ↦ hR_int u (by omega)) (fun u hu ↦ hf u (by omega))
        (fun j hj1 hjs ↦ hQ_int j hj1 (by omega)) (fun j hj1 hjs ↦ hQ_exp j hj1 (by omega)),
        incidenceEst_eq_of_eq_totalRegionMass hN_int (fun u hu ↦ hR_int u (by omega)) hR0
          (fun u hu ↦ hf u (by omega)) hRP1 (fun j hj1 hjs ↦ hQ_exp j hj1 (by omega))]
    rw [hlin]
    exact incidenceEst_eq_of_eq_totalRegionMass hN_int hR_int hR0 hf hRP1 hQ_exp

/-- Unbiasedness of $\widehat{f}(t)$:
`estimatorBias (fun ω ↦ incidenceEst (fun k ↦ QHat k ω) NP RP t) (f t) P = 0`. -/
theorem estimatorBias_incidenceEst_eq_zero {Ωs : Type*} [MeasurableSpace Ωs]
    {P : Measure Ωs} [IsProbabilityMeasure P]
    {ρ : Measure E} {DP : Set E} {N : E → ℝ} {R : E → ℕ → ℝ} {f : ℕ → ℝ}
    {QHat : ℕ → Ωs → ℝ} {t : ℕ}
    (hN_int : IntegrableOn N DP ρ)
    (hR_int : ∀ s ≤ t + 1, IntegrableOn (fun r ↦ R r s) DP ρ)
    (hR0 : ∀ᵐ r ∂(ρ.restrict DP), R r 0 = N r)
    (hf : ∀ s ≤ t + 1, 0 ≤ f s)
    (hRP1 : respRegionMass ρ DP R 1 - negRegionMass ρ DP N ≠ 0)
    (hQ_int : ∀ k, 1 ≤ k → k ≤ t + 1 → Integrable (QHat k) P)
    (hQ_exp : ∀ k, 1 ≤ k → k ≤ t + 1 → ∫ ω, QHat k ω ∂P = totalRegionMass ρ DP N R f k) :
    estimatorBias (fun ω ↦ incidenceEst (fun k ↦ QHat k ω) (negRegionMass ρ DP N)
      (respRegionMass ρ DP R) t) (f t) P = 0 := by
  rw [estimatorBias_apply, integral_incidenceEst_eq hN_int hR_int hR0 hf hRP1 hQ_int hQ_exp,
    sub_self]

/-- Expectation of the cumulative prevalence estimator $\omega \mapsto \widehat{q}_\omega(T)$
equals $q(T)$ whenever each $\widehat{Q}_P(k)$ ($1 \le k \le T + 1$) is integrable with
expectation $Q_P(k)$, $R(\cdot, 0) = N$ $\rho$-a.e. on $D_P$, $f(s) \ge 0$, and
$R_P(1) \neq N_P$. -/
theorem integral_prevalenceEst_eq {Ωs : Type*} [MeasurableSpace Ωs]
    {P : Measure Ωs} [IsProbabilityMeasure P]
    {ρ : Measure E} {DP : Set E} {N : E → ℝ} {R : E → ℕ → ℝ} {f : ℕ → ℝ}
    {QHat : ℕ → Ωs → ℝ} {T : ℕ}
    (hN_int : IntegrableOn N DP ρ)
    (hR_int : ∀ s ≤ T + 1, IntegrableOn (fun r ↦ R r s) DP ρ)
    (hR0 : ∀ᵐ r ∂(ρ.restrict DP), R r 0 = N r)
    (hf : ∀ s ≤ T + 1, 0 ≤ f s)
    (hRP1 : respRegionMass ρ DP R 1 - negRegionMass ρ DP N ≠ 0)
    (hQ_int : ∀ k, 1 ≤ k → k ≤ T + 1 → Integrable (QHat k) P)
    (hQ_exp : ∀ k, 1 ≤ k → k ≤ T + 1 → ∫ ω, QHat k ω ∂P = totalRegionMass ρ DP N R f k) :
    ∫ ω, prevalenceEst (fun k ↦ QHat k ω) (negRegionMass ρ DP N) (respRegionMass ρ DP R) T ∂P =
      cumulativePrevalence f T := by
  simp_rw [prevalenceEst_def]
  rw [integral_finsetSum (range (T + 1)) fun t ht ↦ integrable_incidenceEst
    (fun k hk1 hkt ↦ hQ_int k hk1
      (hkt.trans (Nat.add_le_add_right (Nat.lt_succ_iff.mp (mem_range.mp ht)) 1))),
    cumulativePrevalence_def]
  refine sum_congr rfl fun t ht ↦ ?_
  have htT : t ≤ T := Nat.lt_succ_iff.mp (mem_range.mp ht)
  exact integral_incidenceEst_eq hN_int (fun s hs ↦ hR_int s (by omega)) hR0
    (fun s hs ↦ hf s (by omega)) hRP1
    (fun k hk1 hkt ↦ hQ_int k hk1 (by omega)) (fun k hk1 hkt ↦ hQ_exp k hk1 (by omega))

/-- Unbiasedness of $\widehat{q}(T)$:
`estimatorBias (fun ω ↦ prevalenceEst (fun k ↦ QHat k ω) NP RP T) (cumulativePrevalence f T) P`
equals $0$. -/
theorem estimatorBias_prevalenceEst_eq_zero {Ωs : Type*} [MeasurableSpace Ωs]
    {P : Measure Ωs} [IsProbabilityMeasure P]
    {ρ : Measure E} {DP : Set E} {N : E → ℝ} {R : E → ℕ → ℝ} {f : ℕ → ℝ}
    {QHat : ℕ → Ωs → ℝ} {T : ℕ}
    (hN_int : IntegrableOn N DP ρ)
    (hR_int : ∀ s ≤ T + 1, IntegrableOn (fun r ↦ R r s) DP ρ)
    (hR0 : ∀ᵐ r ∂(ρ.restrict DP), R r 0 = N r)
    (hf : ∀ s ≤ T + 1, 0 ≤ f s)
    (hRP1 : respRegionMass ρ DP R 1 - negRegionMass ρ DP N ≠ 0)
    (hQ_int : ∀ k, 1 ≤ k → k ≤ T + 1 → Integrable (QHat k) P)
    (hQ_exp : ∀ k, 1 ≤ k → k ≤ T + 1 → ∫ ω, QHat k ω ∂P = totalRegionMass ρ DP N R f k) :
    estimatorBias (fun ω ↦ prevalenceEst (fun k ↦ QHat k ω) (negRegionMass ρ DP N)
      (respRegionMass ρ DP R) T) (cumulativePrevalence f T) P = 0 := by
  rw [estimatorBias_apply, integral_prevalenceEst_eq hN_int hR_int hR0 hf hRP1 hQ_int hQ_exp,
    sub_self]

/-- Full end-to-end Monte Carlo unbiasedness of $\widehat{f}(t)$ and $\widehat{q}(T)$
instantiated directly on daily i.i.d. serology sample batches
$X_{k, 1}, \dots, X_{k, S} \sim \mu_Q(k)$ ($k = 1, \dots, T + 1$). -/
theorem estimatorBias_mcPrevalenceEst_eq_zero {Ωs : Type*}
    [MeasurableSpace Ωs] {ρ : Measure E} {Ω DP : Set E}
    (hDP : MeasurableSet DP) (hDPΩ : DP ⊆ Ω)
    {N : E → ℝ} {R : E → ℕ → ℝ} {f : ℕ → ℝ} {T : ℕ}
    (hN_nonneg : ∀ᵐ r ∂(ρ.restrict Ω), 0 ≤ N r) (hN_int : IntegrableOn N Ω ρ)
    (hN_one : ∫ r in Ω, N r ∂ρ = 1)
    (hR_nonneg : ∀ t ≤ T + 1, ∀ᵐ r ∂(ρ.restrict Ω), 0 ≤ R r t)
    (hR_int : ∀ t ≤ T + 1, IntegrableOn (fun r ↦ R r t) Ω ρ)
    (hR_one : ∀ t ≤ T + 1, ∫ r in Ω, R r t ∂ρ = 1)
    (hR0 : ∀ᵐ r ∂(ρ.restrict Ω), R r 0 = N r)
    (hf : ∀ t ≤ T + 1, 0 ≤ f t) (hq : cumulativePrevalence f (T + 1) ≤ 1)
    (hRP1 : respRegionMass ρ DP R 1 - negRegionMass ρ DP N ≠ 0)
    {P : Measure Ωs} [IsProbabilityMeasure P] {S : ℕ} (hS : S ≠ 0)
    (X : ℕ → Fin S → Ωs → E)
    (hindep : ∀ k, 1 ≤ k → k ≤ T + 1 → iIndepFun (X k) P)
    (hX_meas : ∀ k, 1 ≤ k → k ≤ T + 1 → ∀ i, Measurable (X k i))
    (hX_law : ∀ k, 1 ≤ k → k ≤ T + 1 →
      ∀ i, HasLaw (X k i) (totalProbMeasure ρ Ω N R f k) P) :
    let QHat : ℕ → Ωs → ℝ := fun k ↦ mcTotalMassEst DP S (X k)
    let NP : ℝ := negRegionMass ρ DP N
    let RP : ℕ → ℝ := respRegionMass ρ DP R
    (∀ t ≤ T, estimatorBias (fun ω ↦ incidenceEst (fun k ↦ QHat k ω) NP RP t) (f t) P = 0) ∧
      estimatorBias (fun ω ↦ prevalenceEst (fun k ↦ QHat k ω) NP RP T)
        (cumulativePrevalence f T) P = 0 := by
  dsimp only
  let QHat : ℕ → Ωs → ℝ := fun k ↦ mcTotalMassEst DP S (X k)
  have hq_mono : ∀ k ≤ T + 1, cumulativePrevalence f k ≤ 1 := fun k hk ↦
    (monotoneOn_cumulativePrevalence hf (Set.mem_Iic.mpr (by omega))
      (Set.mem_Iic.mpr le_rfl) hk).trans hq
  have hQ_int : ∀ k, 1 ≤ k → k ≤ T + 1 → Integrable (QHat k) P := fun k hk1 hkT ↦
    integrable_mcTotalMassEst (fun i ↦ (hX_meas k hk1 hkT i) hDP)
  have hQ_exp : ∀ k, 1 ≤ k → k ≤ T + 1 →
      ∫ ω, QHat k ω ∂P = totalRegionMass ρ DP N R f k := fun k hk1 hkT ↦
    (estimatorBias_and_variance_mcTotalMassEst_of_totalProbMeasure hDP hDPΩ
      hN_nonneg hN_int hN_one
      (fun t ht ↦ hR_nonneg t (ht.trans hkT)) (fun t ht ↦ hR_int t (ht.trans hkT))
      (fun t ht ↦ hR_one t (ht.trans hkT)) hR0 (fun t ht ↦ hf t (ht.trans hkT))
      (hq_mono k hkT) hS (hindep k hk1 hkT) (hX_meas k hk1 hkT) (hX_law k hk1 hkT)).1
  have hN_int_DP : IntegrableOn N DP ρ := hN_int.mono_set hDPΩ
  have hR_int_DP : ∀ s ≤ T + 1, IntegrableOn (fun r ↦ R r s) DP ρ :=
    fun s hs ↦ (hR_int s hs).mono_set hDPΩ
  have hR0_DP : ∀ᵐ r ∂(ρ.restrict DP), R r 0 = N r :=
    ae_restrict_of_ae_restrict_of_subset hDPΩ hR0
  refine ⟨fun t ht ↦ estimatorBias_incidenceEst_eq_zero hN_int_DP
    (fun s hs ↦ hR_int_DP s (by omega)) hR0_DP (fun s hs ↦ hf s (by omega)) hRP1
    (fun k hk1 hkt ↦ hQ_int k hk1 (by omega)) (fun k hk1 hkt ↦ hQ_exp k hk1 (by omega)),
    estimatorBias_prevalenceEst_eq_zero hN_int_DP hR_int_DP hR0_DP hf hRP1 hQ_int hQ_exp⟩

/-- Exact variance of the day-$0$ incidence estimator $\widehat{f}(0) = \beta_P(1)$:
$$\mathrm{Var}[\widehat{f}(0); \mathbb{P}] =
  \frac{p(1 - p)}{S (R_P(1) - N_P)^2}.$$ -/
theorem variance_incidenceEst_zero_eq {Ωs : Type*} [MeasurableSpace Ωs]
    {P : Measure Ωs} {ρ : Measure E} {DP : Set E} (hDP : MeasurableSet DP)
    {N : E → ℝ} {R : E → ℕ → ℝ} {S : ℕ} (hS : S ≠ 0) {X : ℕ → Fin S → Ωs → E}
    (hindep : iIndepFun (X 1) P) (hX : ∀ i, Measurable (X 1 i))
    {p : unitInterval} (hp : ∀ i, P (X 1 i ⁻¹' DP) = ENNReal.ofReal (p : ℝ))
    (hRP1 : respRegionMass ρ DP R 1 - negRegionMass ρ DP N ≠ 0) :
    variance (fun ω ↦ incidenceEst (fun k ↦ mcTotalMassEst DP S (X k) ω)
        (negRegionMass ρ DP N) (respRegionMass ρ DP R) 0) P =
      ((p : ℝ) * (1 - (p : ℝ))) /
        ((S : ℝ) * (respRegionMass ρ DP R 1 - negRegionMass ρ DP N) ^ 2) := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  set NP := negRegionMass ρ DP N
  set RP := respRegionMass ρ DP R
  have hfun : (fun ω ↦ incidenceEst (fun k ↦ mcTotalMassEst DP S (X k) ω) NP RP 0) =
      fun ω ↦ (RP 1 - NP)⁻¹ * (mcTotalMassEst DP S (X 1) ω - NP) := by
    ext ω; rw [incidenceEst_zero, betaCoeff_def, div_eq_inv_mul]
  have hmeas : AEStronglyMeasurable (mcTotalMassEst DP S (X 1)) P :=
    (integrable_mcTotalMassEst fun i ↦ (hX i) hDP).aestronglyMeasurable
  have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS)
  rw [hfun, variance_const_mul, variance_sub_const hmeas,
    variance_mcTotalMassEst_eq hDP hS hindep hX hp]
  field_simp

/-- Measure-model bridge for $\mathrm{Var}[\widehat{f}(0)]$: when $X_{1, 1}, \dots, X_{1, S}$ are
independent draws from `totalProbMeasure ρ Ω N R f 1`,
$$\mathrm{Var}[\widehat{f}(0); \mathbb{P}] =
  \frac{Q_P(1)(1 - Q_P(1))}{S (R_P(1) - N_P)^2}.$$ -/
theorem variance_incidenceEst_zero_of_totalProbMeasure {Ωs : Type*} [MeasurableSpace Ωs]
    {P : Measure Ωs} {ρ : Measure E} {Ω DP : Set E}
    (hDP : MeasurableSet DP) (hDPΩ : DP ⊆ Ω)
    {N : E → ℝ} {R : E → ℕ → ℝ} {f : ℕ → ℝ}
    (hN_nonneg : ∀ᵐ r ∂(ρ.restrict Ω), 0 ≤ N r) (hN_int : IntegrableOn N Ω ρ)
    (hN_one : ∫ r in Ω, N r ∂ρ = 1)
    (hR_nonneg : ∀ t ≤ 1, ∀ᵐ r ∂(ρ.restrict Ω), 0 ≤ R r t)
    (hR_int : ∀ t ≤ 1, IntegrableOn (fun r ↦ R r t) Ω ρ)
    (hR_one : ∀ t ≤ 1, ∫ r in Ω, R r t ∂ρ = 1)
    (hR0 : ∀ᵐ r ∂(ρ.restrict Ω), R r 0 = N r)
    (hf : ∀ t ≤ 1, 0 ≤ f t) (hq : cumulativePrevalence f 1 ≤ 1)
    (hRP1 : respRegionMass ρ DP R 1 - negRegionMass ρ DP N ≠ 0)
    {S : ℕ} (hS : S ≠ 0) {X : ℕ → Fin S → Ωs → E}
    (hindep : iIndepFun (X 1) P) (hX_meas : ∀ i, Measurable (X 1 i))
    (hX_law : ∀ i, HasLaw (X 1 i) (totalProbMeasure ρ Ω N R f 1) P) :
    let Q1 := totalRegionMass ρ DP N R f 1
    variance (fun ω ↦ incidenceEst (fun k ↦ mcTotalMassEst DP S (X k) ω)
        (negRegionMass ρ DP N) (respRegionMass ρ DP R) 0) P =
      (Q1 * (1 - Q1)) /
        ((S : ℝ) * (respRegionMass ρ DP R 1 - negRegionMass ρ DP N) ^ 2) := by
  dsimp only
  obtain ⟨p, hp_eq, hp_law⟩ := totalRegionMass_hitProb hDP hDPΩ hN_nonneg hN_int hN_one
    hR_nonneg hR_int hR_one hR0 hf hq hX_meas hX_law
  rw [← hp_eq]
  exact variance_incidenceEst_zero_eq hDP hS hindep hX_meas hp_law hRP1

end UnbiasednessTheorem

section NonVacuityWitness

private lemma setIntegral_succ_mul_pow_Icc {n : ℕ} {a b : ℝ} (hab : a ≤ b) :
    ∫ r in Set.Icc a b, ((n : ℝ) + 1) * r ^ n = b ^ (n + 1) - a ^ (n + 1) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_const_mul, integral_pow]
  have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- Concrete non-degenerate Monte Carlo probability space witness on
$\Omega_{\mathrm{sample}} = (\mathrm{Fin}\, 3 \to \mathrm{Fin}\, 2 \to \mathbb{R})$ with
product measure $P = \bigotimes_{k=0}^2 \bigotimes_{i=0}^1 \mu_Q(k)$ for $\Omega = [0, 1]$,
$D_P = [1/2, 1]$, $N(r) = 1$, $R(r, t) = (t + 1) r^t$, $f(t) = 1/10$, horizon $T = 1$, and
$S = 2$ samples per day: verifies `IsProbabilityMeasure P`, `iIndepFun` and `HasLaw` for the
sample batches, $R_P(1) \neq N_P$, zero estimator bias for $\widehat{f}(t)$ ($t \le 1$) and
$\widehat{q}(1)$, and strictly positive variance of $\widehat{f}(0)$. -/
theorem exists_nondegenerate_prevalenceEstimation_model :
    let Ω : Set ℝ := Set.Icc 0 1
    let DP : Set ℝ := Set.Icc (1 / 2) 1
    let N : ℝ → ℝ := fun _ ↦ 1
    let R : ℝ → ℕ → ℝ := fun r t ↦ ((t : ℝ) + 1) * r ^ t
    let f : ℕ → ℝ := fun _ ↦ 1 / 10
    let P : Measure (Fin 3 → Fin 2 → ℝ) :=
      Measure.pi fun k : Fin 3 ↦ Measure.pi fun _ : Fin 2 ↦ totalProbMeasure volume Ω N R f k.1
    let X : ℕ → Fin 2 → (Fin 3 → Fin 2 → ℝ) → ℝ :=
      fun k i ω ↦ if hk : k < 3 then ω ⟨k, hk⟩ i else 0
    let QHat : ℕ → (Fin 3 → Fin 2 → ℝ) → ℝ := fun k ↦ mcTotalMassEst DP 2 (X k)
    let NP : ℝ := negRegionMass volume DP N
    let RP : ℕ → ℝ := respRegionMass volume DP R
    IsProbabilityMeasure P ∧
      (∀ k, 1 ≤ k → k ≤ 2 → iIndepFun (X k) P) ∧
      (∀ k, 1 ≤ k → k ≤ 2 → ∀ i, HasLaw (X k i) (totalProbMeasure volume Ω N R f k) P) ∧
      RP 1 - NP ≠ 0 ∧
      (∀ t ≤ 1, estimatorBias (fun ω ↦ incidenceEst (fun k ↦ QHat k ω) NP RP t) (f t) P = 0) ∧
      estimatorBias (fun ω ↦ prevalenceEst (fun k ↦ QHat k ω) NP RP 1)
        (cumulativePrevalence f 1) P = 0 ∧
      0 < variance (fun ω ↦ incidenceEst (fun k ↦ QHat k ω) NP RP 0) P := by
  dsimp only
  set Ω : Set ℝ := Set.Icc 0 1
  set DP : Set ℝ := Set.Icc (1 / 2) 1
  let N : ℝ → ℝ := fun _ ↦ 1
  let R : ℝ → ℕ → ℝ := fun r t ↦ ((t : ℝ) + 1) * r ^ t
  let f : ℕ → ℝ := fun _ ↦ 1 / 10
  let μ₀ : ℕ → Measure ℝ := fun k ↦ totalProbMeasure volume Ω N R f k
  let μ : Fin 3 → Measure (Fin 2 → ℝ) := fun k ↦ Measure.pi fun _ : Fin 2 ↦ μ₀ k.1
  let P : Measure (Fin 3 → Fin 2 → ℝ) := Measure.pi μ
  let X : ℕ → Fin 2 → (Fin 3 → Fin 2 → ℝ) → ℝ :=
    fun k i ω ↦ if hk : k < 3 then ω ⟨k, hk⟩ i else 0
  let QHat : ℕ → (Fin 3 → Fin 2 → ℝ) → ℝ := fun k ↦ mcTotalMassEst DP 2 (X k)
  let NP : ℝ := negRegionMass volume DP N
  let RP : ℕ → ℝ := respRegionMass volume DP R
  have hDP : MeasurableSet DP := measurableSet_Icc
  have hDPΩ : DP ⊆ Ω := Set.Icc_subset_Icc_left (by norm_num)
  have hN_nonneg : ∀ᵐ r ∂(volume.restrict Ω), 0 ≤ N r := ae_of_all _ fun _ ↦ zero_le_one
  have hN_int : IntegrableOn N Ω volume :=
    continuousOn_const.integrableOn_compact isCompact_Icc
  have hN_one : ∫ r in Ω, N r = 1 := by
    have h0 := setIntegral_succ_mul_pow_Icc (n := 0) (a := (0 : ℝ)) (b := 1) zero_le_one
    simp only [Nat.cast_zero, zero_add, pow_zero, mul_one, pow_one, sub_zero] at h0; exact h0
  have hR_nonneg : ∀ t, ∀ᵐ r ∂(volume.restrict Ω), 0 ≤ R r t := fun t ↦
    (ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ fun r hr ↦
      mul_nonneg (by positivity) (pow_nonneg hr.1 t))
  have hR_int : ∀ t, IntegrableOn (fun r ↦ R r t) Ω volume := fun t ↦
    ((continuous_const.mul (continuous_pow t)).continuousOn).integrableOn_compact isCompact_Icc
  have hR_one : ∀ t, ∫ r in Ω, R r t = 1 := fun t ↦ by
    have ht := setIntegral_succ_mul_pow_Icc (n := t) (a := (0 : ℝ)) (b := 1) zero_le_one
    simp only [one_pow, zero_pow (Nat.succ_ne_zero t), sub_zero] at ht; exact ht
  have hR0 : ∀ᵐ r ∂(volume.restrict Ω), R r 0 = N r := ae_of_all _ fun r ↦ by simp [R, N]
  have hf : ∀ t, 0 ≤ f t := fun _ ↦ by norm_num [f]
  have hq : ∀ k ≤ 2, cumulativePrevalence f k ≤ 1 := fun k hk ↦ by
    simp only [cumulativePrevalence_def, f, sum_const, card_range, nsmul_eq_mul]
    have hk_le : ((k + 1 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast Nat.succ_le_succ hk
    linarith
  have hprob_μ₀ : ∀ k ≤ 2, IsProbabilityMeasure (μ₀ k) := fun k hk ↦
    isProbabilityMeasure_totalProbMeasure hN_nonneg hN_int hN_one
      (fun t _ ↦ hR_nonneg t) (fun t _ ↦ hR_int t) (fun t _ ↦ hR_one t) hR0
      (fun t _ ↦ hf t) (hq k hk)
  have hprob_μ : ∀ k : Fin 3, IsProbabilityMeasure (μ k) := fun k ↦
    let _ : IsProbabilityMeasure (μ₀ k.1) := hprob_μ₀ k.1 (Nat.lt_succ_iff.mp k.isLt)
    Measure.pi.instIsProbabilityMeasure _
  have hprob_P : IsProbabilityMeasure P :=
    @Measure.pi.instIsProbabilityMeasure _ _ _ _ _ (fun k ↦ hprob_μ k)
  have hX_meas : ∀ k, 1 ≤ k → k ≤ 2 → ∀ i, Measurable (X k i) := by
    intro k _ hk i
    have hk3 : k < 3 := by omega
    have heq : X k i = fun ω : Fin 3 → Fin 2 → ℝ ↦ ω ⟨k, hk3⟩ i := by ext ω; simp [X, hk3]
    rw [heq]; exact (measurable_pi_apply i).comp (measurable_pi_apply (⟨k, hk3⟩ : Fin 3))
  have hX_law : ∀ k, 1 ≤ k → k ≤ 2 → ∀ i, HasLaw (X k i) (μ₀ k) P := by
    intro k _ hk i
    have hk3 : k < 3 := by omega
    have heq : X k i = (fun x : Fin 2 → ℝ ↦ x i) ∘ (fun ω : Fin 3 → Fin 2 → ℝ ↦ ω ⟨k, hk3⟩) := by
      ext ω; simp [X, hk3]
    rw [heq]
    let _ : IsProbabilityMeasure (μ₀ k) := hprob_μ₀ k hk
    have h1 : HasLaw (Function.eval i) (μ₀ k) (μ ⟨k, hk3⟩) :=
      (measurePreserving_eval (fun _ : Fin 2 ↦ μ₀ k) i).hasLaw
    have h2 : HasLaw (Function.eval (⟨k, hk3⟩ : Fin 3)) (μ ⟨k, hk3⟩) P :=
      @MeasurePreserving.hasLaw _ _ _ _ _ _ _
        (@measurePreserving_eval _ _ _ _ μ (fun j ↦ hprob_μ j) ⟨k, hk3⟩)
    exact h1.comp h2
  have hindep : ∀ k, 1 ≤ k → k ≤ 2 → iIndepFun (X k) P := by
    intro k hk1 hk2
    have hk3 : k < 3 := by omega
    let _ : IsProbabilityMeasure P := hprob_P
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hX_meas k hk1 hk2 i).aemeasurable)]
    have heval : (fun (ω : Fin 3 → Fin 2 → ℝ) (i : Fin 2) ↦ X k i ω) =
        Function.eval (⟨k, hk3⟩ : Fin 3) := by ext ω i; simp [X, hk3]
    have hmp : Measure.map (Function.eval (⟨k, hk3⟩ : Fin 3)) P = μ ⟨k, hk3⟩ :=
      (@measurePreserving_eval _ _ _ _ μ (fun j ↦ hprob_μ j) ⟨k, hk3⟩).map_eq
    rw [heval, hmp]
    refine congrArg Measure.pi (funext fun i ↦ (hX_law k hk1 hk2 i).map_eq.symm)
  have hNP : NP = 1 / 2 := by
    have h0 := setIntegral_succ_mul_pow_Icc (n := 0) (a := (1 : ℝ) / 2) (b := 1) (by norm_num)
    simp only [Nat.cast_zero, zero_add, pow_zero, mul_one, pow_one] at h0
    change ∫ r in DP, (1 : ℝ) = 1 / 2
    rw [h0]; norm_num
  have hRP1_val : RP 1 = 3 / 4 := by
    have ht := setIntegral_succ_mul_pow_Icc (n := 1) (a := (1 : ℝ) / 2) (b := 1) (by norm_num)
    simp only [one_pow] at ht
    change ∫ r in DP, ((1 : ℕ) + 1 : ℝ) * r ^ 1 = 3 / 4
    rw [ht]; norm_num
  have hRP1 : RP 1 - NP ≠ 0 := by rw [hRP1_val, hNP]; norm_num
  have hbias := @estimatorBias_mcPrevalenceEst_eq_zero ℝ _ (Fin 3 → Fin 2 → ℝ) _
    volume Ω DP hDP hDPΩ N R f 1 hN_nonneg hN_int hN_one
    (fun t _ ↦ hR_nonneg t) (fun t _ ↦ hR_int t) (fun t _ ↦ hR_one t) hR0
    (fun t _ ↦ hf t) (hq 2 le_rfl) hRP1 P hprob_P 2 (by decide) X hindep hX_meas hX_law
  have hQ1 : totalRegionMass volume DP N R f 1 = 21 / 40 := by
    rw [totalRegionMass_eq_add_sum (hN_int.mono_set hDPΩ) (fun t _ ↦ (hR_int t).mono_set hDPΩ)
      (ae_restrict_of_ae_restrict_of_subset hDPΩ hR0) (fun t _ ↦ hf t)]
    simp only [range_one, sum_singleton, tsub_zero, f]
    change NP + (1 / 10 : ℝ) * (RP 1 - NP) = 21 / 40
    rw [hNP, hRP1_val]; norm_num
  have hvar := @variance_incidenceEst_zero_of_totalProbMeasure ℝ _ (Fin 3 → Fin 2 → ℝ) _
    P volume Ω DP hDP hDPΩ N R f hN_nonneg hN_int hN_one
    (fun t _ ↦ hR_nonneg t) (fun t _ ↦ hR_int t) (fun t _ ↦ hR_one t) hR0
    (fun t _ ↦ hf t) (hq 1 (by decide)) hRP1 2 (by decide) X
    (hindep 1 (by decide) (by decide)) (hX_meas 1 (by decide) (by decide))
    (hX_law 1 (by decide) (by decide))
  have hvar_pos : 0 < variance (fun ω ↦ incidenceEst (fun k ↦ QHat k ω) NP RP 0) P := by
    change 0 < variance (fun ω ↦ incidenceEst (fun k ↦ mcTotalMassEst DP 2 (X k) ω) NP RP 0) P
    rw [hvar, hQ1]
    change 0 < 21 / 40 * (1 - 21 / 40) / ((2 : ℝ) * (RP 1 - NP) ^ 2)
    rw [hNP, hRP1_val]; norm_num
  exact ⟨hprob_P, hindep, hX_law, hRP1, hbias.1, hbias.2, hvar_pos⟩

end NonVacuityWitness

end Papers.arxiv_2208_02127

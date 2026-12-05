module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Krinsman, "Statistics of
   High-Throughput Characterization of Microbial Interactions", arXiv:2210.09080 (v1),
   https://arxiv.org/abs/2210.09080. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Moments.Covariance
public import Papers.arxiv_2210_09080.Defs

import Mathlib.Probability.StrongLaw
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Papers.arxiv_2210_09080.CumulantsMoments
import Papers.arxiv_2210_09080.MarkovProjections
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Plug-In and Effective Estimands for Density Concentration and Strain Frequencies

This module formalizes the empirical conditional sample-moment strong-law helpers together with
the plug-in estimators, effective population estimands, exact parameter recovery theorems,
prior-mixture invariance, and strong / in-probability consistency results for density
concentration (`zetaD`) and strain frequencies (`f`) from Chapter 6 of `arXiv:2210.09080v1`,
proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2210.09080».condSampleCov_eq_sub`,
  `Papers.«arxiv-2210.09080».tendsto_ae_sampleMean_fin`,
  `Papers.«arxiv-2210.09080».tendsto_ae_sampleVar_fin`,
  `Papers.«arxiv-2210.09080».tendsto_ae_condSampleMean_event`: empirical conditional moment
  identities and strong-law consistency helpers.
* `Papers.«arxiv-2210.09080».effectiveDensityConc`,
  `Papers.«arxiv-2210.09080».pluginDensityConc`,
  `Papers.«arxiv-2210.09080».effectiveDensityConc_krinsmanNBMeasure`,
  `Papers.«arxiv-2210.09080».tendstoInMeasure_toReal_pluginDensityConc_of_lt`: density
  concentration estimand, plug-in estimator, NB/Poisson recovery, and consistency.
* `Papers.«arxiv-2210.09080».effectiveFreq`, `Papers.«arxiv-2210.09080».pluginFreq`,
  `Papers.«arxiv-2210.09080».effectiveFreq_hierarchical_dirichletMultinomial`,
  `Papers.«arxiv-2210.09080».integral_effectiveFreq_eq`,
  `Papers.«arxiv-2210.09080».effectiveFreq_bind_eq`,
  `Papers.«arxiv-2210.09080».tendstoInMeasure_pluginFreq`: effective and plug-in strain
  frequencies, Multinomial/DirMult recovery, prior-mixture invariance, and consistency.

## Source correspondence

* `hetero_estimator_performance/chapter.tex:35–63`: Section 1.
* `hetero_estimator_performance/density_plugin.tex:6–59` (`eq:NB_variance_review` through
  `eq:effective_dconcentration`): Section 2.
* `hetero_estimator_performance/frequencies.tex:1–35` (`eq:frequency_review` through
  `eq:hEx_frequencies_match_effective_explanation`): Section 3.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2210_09080

open Convexity Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal Function NNReal Topology

noncomputable section

/-! ### 1. Empirical Sample-Moment Identities and Strong-Law Lemmas -/

section EmpiricalSLLN

/-- Algebraic second-moment decomposition of `condSampleCov` on any `A : Finset δ`. -/
theorem condSampleCov_eq_sub {δ : Type*} (X Y : δ → ℝ) (A : Finset δ) :
    condSampleCov X Y A =
      condSampleMean (fun d ↦ X d * Y d) A - condSampleMean X A * condSampleMean Y A := by
  by_cases hA : A.card = 0
  · rw [condSampleCov_def, condSampleMean_def, condSampleMean_def, condSampleMean_def, hA]
    simp
  · have hc : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA
    set mx : ℝ := condSampleMean X A
    set my : ℝ := condSampleMean Y A
    have hx : ∑ d ∈ A, X d = (A.card : ℝ) * mx := by
      rw [show mx = (∑ d ∈ A, X d) / (A.card : ℝ) from condSampleMean_def X A]
      exact (mul_div_cancel₀ _ hc).symm
    have hy : ∑ d ∈ A, Y d = (A.card : ℝ) * my := by
      rw [show my = (∑ d ∈ A, Y d) / (A.card : ℝ) from condSampleMean_def Y A]
      exact (mul_div_cancel₀ _ hc).symm
    have hexp : (∑ d ∈ A, (X d - mx) * (Y d - my)) =
        (∑ d ∈ A, X d * Y d) - my * (∑ d ∈ A, X d) - mx * (∑ d ∈ A, Y d) +
          (A.card : ℝ) * (mx * my) := by
      have hterm : ∀ d ∈ A, (X d - mx) * (Y d - my) =
          X d * Y d - my * X d - mx * Y d + mx * my := fun _ _ ↦ by ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const,
        nsmul_eq_mul]
    rw [condSampleCov_def, hexp, hx, hy, condSampleMean_def]
    field_simp [hc]; ring

/-- Algebraic second-moment decomposition of `condSampleVar` on any `A : Finset δ`. -/
theorem condSampleVar_eq_sub {δ : Type*} (X : δ → ℝ) (A : Finset δ) :
    condSampleVar X A = condSampleMean (fun d ↦ X d ^ 2) A - condSampleMean X A ^ 2 := by
  have h : condSampleVar X A = condSampleCov X X A := by
    rw [condSampleVar_def, condSampleCov_def]
    simp_rw [sq]
  rw [h, condSampleCov_eq_sub]
  simp_rw [sq]

/-- Algebraic second-moment decomposition of `sampleVar` over `δ`. -/
theorem sampleVar_eq_sub {δ : Type*} [Fintype δ] (X : δ → ℝ) :
    sampleVar X = sampleMean (fun d ↦ X d ^ 2) - sampleMean X ^ 2 := by
  have hmean (Y : δ → ℝ) : sampleMean Y = condSampleMean Y Finset.univ := by
    rw [sampleMean_def, condSampleMean_def, Finset.card_univ]
  rw [sampleVar_def, hmean, hmean, ← condSampleVar_eq_sub, condSampleVar_def, Finset.card_univ]

/-- Equivalence between `sampleMean` on `Fin D` and `condSampleMean` on `Finset.range D`. -/
theorem sampleMean_fin_eq_condSampleMean_range (D : ℕ) (X : ℕ → ℝ) :
    sampleMean (fun i : Fin D ↦ X i) = condSampleMean X (Finset.range D) := by
  rw [sampleMean_def, condSampleMean_def, Fin.sum_univ_eq_sum_range, Fintype.card_fin,
    Finset.card_range]

/-- Equivalence between `sampleVar` on `Fin D` and `condSampleVar` on `Finset.range D`. -/
theorem sampleVar_fin_eq_condSampleVar_range (D : ℕ) (X : ℕ → ℝ) :
    sampleVar (fun i : Fin D ↦ X i) = condSampleVar X (Finset.range D) := by
  rw [sampleVar_eq_sub, condSampleVar_eq_sub,
    sampleMean_fin_eq_condSampleMean_range D (fun i ↦ X i ^ 2),
    sampleMean_fin_eq_condSampleMean_range D X]

/-- Strong law of large numbers for `condSampleMean · (Finset.range D)` of pairwise independent
identically distributed integrable real random variables. -/
theorem tendsto_ae_condSampleMean_range {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} (hint : Integrable (X 0) μ) (hindep : Pairwise ((· ⟂ᵢ[μ] ·) on X))
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun D : ℕ ↦ condSampleMean (fun i ↦ X i ω) (Finset.range D))
      atTop (𝓝 (∫ ω', X 0 ω' ∂μ)) := by
  simpa only [condSampleMean_def, Finset.card_range] using
    strong_law_ae_real X hint hindep hident

/-- Strong law of large numbers for `sampleMean (fun i : Fin D ↦ X i ω)`. -/
theorem tendsto_ae_sampleMean_fin {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} (hint : Integrable (X 0) μ) (hindep : Pairwise ((· ⟂ᵢ[μ] ·) on X))
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun D : ℕ ↦ sampleMean (fun i : Fin D ↦ X i ω))
      atTop (𝓝 (∫ ω', X 0 ω' ∂μ)) := by
  filter_upwards [tendsto_ae_condSampleMean_range hint hindep hident] with ω hω
  exact hω.congr fun D ↦ (sampleMean_fin_eq_condSampleMean_range D (fun i ↦ X i ω)).symm

/-- Strong law of large numbers for `condSampleVar · (Finset.range D)` of pairwise independent
identically distributed `L²` random variables. -/
theorem tendsto_ae_condSampleVar_range {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ → Ω → ℝ} (hmem : MemLp (N 0) 2 μ)
    (hindep : Pairwise ((· ⟂ᵢ[μ] ·) on N)) (hident : ∀ i, IdentDistrib (N i) (N 0) μ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun D : ℕ ↦ condSampleVar (fun i ↦ N i ω) (Finset.range D))
      atTop (𝓝 (Var[N 0; μ])) := by
  have hm1 := tendsto_ae_condSampleMean_range (hmem.integrable one_le_two) hindep hident
  have hindep_sq : Pairwise ((· ⟂ᵢ[μ] ·) on fun i ω ↦ N i ω ^ 2) :=
    fun i j hij ↦ (hindep hij).comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  have hident_sq : ∀ i, IdentDistrib (fun ω ↦ N i ω ^ 2) (fun ω ↦ N 0 ω ^ 2) μ μ :=
    fun i ↦ (hident i).comp (measurable_id.pow_const 2)
  have hm2 := tendsto_ae_condSampleMean_range hmem.integrable_sq hindep_sq hident_sq
  filter_upwards [hm1, hm2] with ω hω1 hω2
  simp_rw [condSampleVar_eq_sub]
  rw [variance_eq_sub hmem]
  exact hω2.sub (hω1.pow 2)

/-- Strong law of large numbers for `sampleVar (fun i : Fin D ↦ N i ω)`. -/
theorem tendsto_ae_sampleVar_fin {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ → Ω → ℝ} (hmem : MemLp (N 0) 2 μ)
    (hindep : Pairwise ((· ⟂ᵢ[μ] ·) on N)) (hident : ∀ i, IdentDistrib (N i) (N 0) μ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun D : ℕ ↦ sampleVar (fun i : Fin D ↦ N i ω))
      atTop (𝓝 (Var[N 0; μ])) := by
  filter_upwards [tendsto_ae_condSampleVar_range hmem hindep hident] with ω hω
  exact hω.congr fun D ↦ (sampleVar_fin_eq_condSampleVar_range D (fun i ↦ N i ω)).symm

private lemma cond_integral_eq_div_real {α : Type*} [MeasurableSpace α] (P : Measure α)
    (E : Set α) (g : α → ℝ) :
    ∫ x, g x ∂P[|E] = (∫ x in E, g x ∂P) / P.real E := by
  change ∫ x, g x ∂((P E)⁻¹ • P.restrict E) = (∫ x in E, g x ∂P) / P.real E
  rw [integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def, smul_eq_mul, inv_mul_eq_div]

/-- Strong law of large numbers for `condSampleMean` conditioned on a decidable predicate `p` of
nonzero probability for i.i.d. bounded observables on a countable discrete space. -/
theorem tendsto_ae_condSampleMean_event {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [Countable α] [MeasurableSingletonClass α] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Measure α} {K : ℕ → Ω → α} (hlaw : HasLaw (K 0) P μ)
    (hindep : Pairwise ((· ⟂ᵢ[μ] ·) on K)) (hident : ∀ i, IdentDistrib (K i) (K 0) μ μ)
    {p : α → Prop} [DecidablePred p] (hE : P {k | p k} ≠ 0) {g : α → ℝ} {C : ℝ}
    (hC : ∀ k, p k → ‖g k‖ ≤ C) :
    ∀ᵐ ω ∂μ, Tendsto (fun D : ℕ ↦
      condSampleMean (fun j : Fin D ↦ g (K j ω))
        (Finset.univ.filter fun j : Fin D ↦ p (K j ω)))
      atTop (𝓝 (∫ k, g k ∂P[|{k | p k}])) := by
  set E : Set α := {k | p k}
  have : IsProbabilityMeasure P := hlaw.isProbabilityMeasure_iff.mp inferInstance
  have hmeas_gE : Measurable (E.indicator g) := measurable_of_countable _
  have hmeas_1E : Measurable (E.indicator (1 : α → ℝ)) := measurable_of_countable _
  have hint_num : Integrable (fun ω ↦ E.indicator g (K 0 ω)) μ := by
    refine Integrable.of_bound (hmeas_gE.aemeasurable.comp_aemeasurable
      hlaw.aemeasurable).aestronglyMeasurable (max C 0) (.of_forall fun ω ↦ ?_)
    by_cases hk : p (K 0 ω)
    · rw [indicator_of_mem hk]
      exact (hC _ hk).trans (le_max_left C 0)
    · rw [indicator_of_notMem hk, norm_zero]
      exact le_max_right C 0
  have hint_den : Integrable (fun ω ↦ E.indicator (1 : α → ℝ) (K 0 ω)) μ := by
    refine Integrable.of_bound (hmeas_1E.aemeasurable.comp_aemeasurable
      hlaw.aemeasurable).aestronglyMeasurable 1 (.of_forall fun ω ↦ ?_)
    by_cases hk : p (K 0 ω)
    · rw [indicator_of_mem hk, Pi.one_apply, norm_one]
    · rw [indicator_of_notMem hk, norm_zero]; exact zero_le_one
  have hnum := tendsto_ae_sampleMean_fin (X := fun i ω ↦ E.indicator g (K i ω)) hint_num
    (fun i j hij ↦ (hindep hij).comp hmeas_gE hmeas_gE)
    (fun i ↦ (hident i).comp hmeas_gE)
  have hden := tendsto_ae_sampleMean_fin (X := fun i ω ↦ E.indicator (1 : α → ℝ) (K i ω))
    hint_den (fun i j hij ↦ (hindep hij).comp hmeas_1E hmeas_1E)
    (fun i ↦ (hident i).comp hmeas_1E)
  have hnum_lim : ∫ ω, E.indicator g (K 0 ω) ∂μ = ∫ k in E, g k ∂P := by
    rw [show (fun ω ↦ E.indicator g (K 0 ω)) = E.indicator g ∘ K 0 from rfl,
      hlaw.integral_comp hmeas_gE.aestronglyMeasurable, integral_indicator (.of_discrete)]
  have hden_lim : ∫ ω, E.indicator (1 : α → ℝ) (K 0 ω) ∂μ = P.real E := by
    rw [show (fun ω ↦ E.indicator (1 : α → ℝ) (K 0 ω)) =
        E.indicator (1 : α → ℝ) ∘ K 0 from rfl,
      hlaw.integral_comp hmeas_1E.aestronglyMeasurable, integral_indicator_one (.of_discrete)]
  have hPE_ne : P.real E ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hE, measure_ne_top P E⟩
  filter_upwards [hnum, hden] with ω hω_num hω_den
  rw [hnum_lim] at hω_num
  rw [hden_lim] at hω_den
  rw [cond_integral_eq_div_real P E g]
  refine (hω_num.div hω_den hPE_ne).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with D hD
  have hD' : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD
  dsimp only [Pi.div_apply]
  rw [sampleMean_def, sampleMean_def, condSampleMean_def, Fintype.card_fin,
    div_div_div_cancel_right₀ hD', Finset.sum_filter, Finset.card_filter, Nat.cast_sum]
  refine congrArg₂ (· / ·) ?_ ?_
  · exact Finset.sum_congr rfl fun j _ ↦ by by_cases hj : p (K j ω) <;> simp [E, hj]
  · exact Finset.sum_congr rfl fun j _ ↦ by by_cases hj : p (K j ω) <;> simp [E, hj]

end EmpiricalSLLN

/-! ### 2. Density Concentration `ζ_D` Plug-In and Effective Estimands -/

section DensityConcentration

/-- Overdispersion `(Var[N] - 𝔼[N]) / 𝔼[N] = 𝔼[N] / (zetaD * S)` of `krinsmanNBMeasure`
(`density_plugin.tex:16`, `eq:NB_overdispersion_with_NB_moments`). -/
theorem nb_overdispersion_eq_mean_div {zetaD lam S : ℝ}
    (hzetaD : 0 < zetaD) (hlam : 0 < lam) (hS : 0 < S) :
    (Var[(Nat.cast : ℕ → ℝ); krinsmanNBMeasure (zetaD * S) lam] -
        ∫ n : ℕ, (n : ℝ) ∂krinsmanNBMeasure (zetaD * S) lam) /
      (∫ n : ℕ, (n : ℝ) ∂krinsmanNBMeasure (zetaD * S) lam) =
      (∫ n : ℕ, (n : ℝ) ∂krinsmanNBMeasure (zetaD * S) lam) / (zetaD * S) := by
  have hr : 0 < zetaD * S := mul_pos hzetaD hS
  rw [integral_natCast_krinsmanNBMeasure hr hlam.le,
    variance_natCast_krinsmanNBMeasure hr hlam.le]
  field_simp [hlam.ne', hr.ne']; ring

/-- Exact moment inversion `(𝔼[N])^2 / (S * (Var[N] - 𝔼[N])) = zetaD` under `krinsmanNBMeasure`
(`density_plugin.tex:22`, `eq:dconcentration_formula_NB`). -/
theorem nb_overdispersion_inversion {zetaD lam S : ℝ}
    (hzetaD : 0 < zetaD) (hlam : 0 < lam) (hS : 0 < S) :
    (∫ n : ℕ, (n : ℝ) ∂krinsmanNBMeasure (zetaD * S) lam) ^ 2 /
      (S * (Var[(Nat.cast : ℕ → ℝ); krinsmanNBMeasure (zetaD * S) lam] -
        ∫ n : ℕ, (n : ℝ) ∂krinsmanNBMeasure (zetaD * S) lam)) = zetaD := by
  have hr : 0 < zetaD * S := mul_pos hzetaD hS
  rw [integral_natCast_krinsmanNBMeasure hr hlam.le,
    variance_natCast_krinsmanNBMeasure hr hlam.le]
  field_simp [hlam.ne', hS.ne', hzetaD.ne']; ring

/-- Extended non-negative density concentration map on `(mean, variance)` pairs, sending `v ≤ m`
to `⊤` and `m < v` to `ENNReal.ofReal (m ^ 2 / (S * (v - m)))`. -/
def densityConcFromMoments (S m v : ℝ) : ℝ≥0∞ :=
  if v ≤ m then ⊤ else ENNReal.ofReal (m ^ 2 / (S * (v - m)))

theorem densityConcFromMoments_def (S m v : ℝ) :
    densityConcFromMoments S m v =
      if v ≤ m then ⊤ else ENNReal.ofReal (m ^ 2 / (S * (v - m))) := (rfl)

/-- Effective density concentration `(ζ_D)_{eff} ∈ [0, ∞]` of a real-valued count random variable
`X` under `μ` (`density_plugin.tex:44`, `eq:effective_dconcentration`). -/
def effectiveDensityConc {Ω : Type*} [MeasurableSpace Ω] (S : ℝ) (X : Ω → ℝ)
    (μ : Measure Ω) : ℝ≥0∞ :=
  densityConcFromMoments S (∫ ω, X ω ∂μ) (Var[X; μ])

theorem effectiveDensityConc_def {Ω : Type*} [MeasurableSpace Ω] (S : ℝ) (X : Ω → ℝ)
    (μ : Measure Ω) :
    effectiveDensityConc S X μ = densityConcFromMoments S (∫ ω, X ω ∂μ) (Var[X; μ]) := (rfl)

/-- Finite-sample plug-in density concentration estimator `ζ̂_D ∈ [0, ∞]`
(`density_plugin.tex:30`, `eq:dconcentration_plugin`). -/
def pluginDensityConc {δ : Type*} [Fintype δ] (S : ℝ) (X : δ → ℝ) : ℝ≥0∞ :=
  densityConcFromMoments S (sampleMean X) (sampleVar X)

theorem pluginDensityConc_def {δ : Type*} [Fintype δ] (S : ℝ) (X : δ → ℝ) :
    pluginDensityConc S X = densityConcFromMoments S (sampleMean X) (sampleVar X) := (rfl)

theorem pluginDensityConc_eq_top_of_le {δ : Type*} [Fintype δ] (S : ℝ) {X : δ → ℝ}
    (h : sampleVar X ≤ sampleMean X) : pluginDensityConc S X = ⊤ := by
  rw [pluginDensityConc_def, densityConcFromMoments_def,
    ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot]

theorem pluginDensityConc_eq_ofReal_of_lt {δ : Type*} [Fintype δ] (S : ℝ) {X : δ → ℝ}
    (h : sampleMean X < sampleVar X) :
    pluginDensityConc S X =
      ENNReal.ofReal (sampleMean X ^ 2 / (S * (sampleVar X - sampleMean X))) := by
  rw [pluginDensityConc_def, densityConcFromMoments_def,
    ite_eq_right_iff.mpr fun hle ↦ absurd h (not_lt_of_ge hle)]

/-- Exact parameter recovery of `zetaD` by `effectiveDensityConc` under `krinsmanNBMeasure`. -/
theorem effectiveDensityConc_krinsmanNBMeasure {zetaD lam S : ℝ}
    (hzetaD : 0 < zetaD) (hlam : 0 < lam) (hS : 0 < S) :
    effectiveDensityConc S (Nat.cast : ℕ → ℝ) (krinsmanNBMeasure (zetaD * S) lam) =
      ENNReal.ofReal zetaD := by
  have hr : 0 < zetaD * S := mul_pos hzetaD hS
  have hlt : ∫ n : ℕ, (n : ℝ) ∂krinsmanNBMeasure (zetaD * S) lam <
      Var[(Nat.cast : ℕ → ℝ); krinsmanNBMeasure (zetaD * S) lam] := by
    rw [integral_natCast_krinsmanNBMeasure hr hlam.le,
      variance_natCast_krinsmanNBMeasure hr hlam.le]
    have hpos : 0 < lam * (lam / (zetaD * S)) := by positivity
    linarith
  rw [effectiveDensityConc_def, densityConcFromMoments_def,
    ite_eq_right_iff.mpr fun hle ↦ absurd hlt (not_lt_of_ge hle),
    nb_overdispersion_inversion hzetaD hlam hS]

/-- Under a homogeneous `poissonMeasure lam`, variance equals mean and `effectiveDensityConc = ⊤`.
-/
theorem effectiveDensityConc_poissonMeasure (S : ℝ) (lam : ℝ≥0) :
    effectiveDensityConc S (Nat.cast : ℕ → ℝ) (poissonMeasure lam) = ⊤ := by
  have hm : ∫ n : ℕ, (n : ℝ) ∂poissonMeasure lam = (lam : ℝ) := by
    have h := integral_id_map_cast_poissonMeasure lam
    rwa [integral_map Measurable.of_discrete.aemeasurable (by fun_prop)] at h
  have hv : Var[(Nat.cast : ℕ → ℝ); poissonMeasure lam] = (lam : ℝ) :=
    variance_natCast_poissonMeasure lam
  rw [effectiveDensityConc_def, densityConcFromMoments_def, hm, hv,
    ite_eq_left_iff.mpr fun hnot ↦ absurd le_rfl hnot]

/-- Expectation `p * lam` of a `p`-scaled Poisson random variable (`density_plugin.tex:56`). -/
theorem integral_scaled_poisson {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℕ}
    {lam : ℝ≥0} (hX : HasLaw X (poissonMeasure lam) μ) (p : ℝ) :
    ∫ ω, p * (X ω : ℝ) ∂μ = p * (lam : ℝ) := by
  have hm : ∫ n : ℕ, (n : ℝ) ∂poissonMeasure lam = (lam : ℝ) := by
    have h := integral_id_map_cast_poissonMeasure lam
    rwa [integral_map Measurable.of_discrete.aemeasurable (by fun_prop)] at h
  have hint_map : ∫ ω, (X ω : ℝ) ∂μ = ∫ n : ℕ, (n : ℝ) ∂poissonMeasure lam := by
    rw [← hX.map_eq, integral_map hX.aemeasurable (by fun_prop)]
  rw [integral_const_mul, hint_map, hm]

/-- Variance `p ^ 2 * lam` of a `p`-scaled Poisson random variable (`density_plugin.tex:56`). -/
theorem variance_scaled_poisson {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℕ}
    {lam : ℝ≥0} (hX : HasLaw X (poissonMeasure lam) μ) (p : ℝ) :
    Var[fun ω ↦ p * (X ω : ℝ); μ] = p ^ 2 * (lam : ℝ) := by
  have hvar_X : Var[fun ω ↦ (X ω : ℝ); μ] = (lam : ℝ) := by
    rw [← variance_natCast_poissonMeasure lam, ← hX.map_eq,
      variance_map (by fun_prop) hX.aemeasurable]
    rfl
  rw [show (fun ω ↦ p * (X ω : ℝ)) = fun ω ↦ (X ω : ℝ) * p by ext ω; ring,
    variance_mul_const, hvar_X]
  ring

/-- Under-dispersion `Var[p * X] < 𝔼[p * X]` for `X ~ Pois(lam)` with `0 < lam` and `0 < p < 1`,
yielding `effectiveDensityConc = ⊤` (`density_plugin.tex:56`). -/
theorem variance_scaled_poisson_lt_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℕ} {lam : ℝ≥0} (hX : HasLaw X (poissonMeasure lam) μ) (hlam : 0 < lam)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Var[fun ω ↦ p * (X ω : ℝ); μ] < ∫ ω, p * (X ω : ℝ) ∂μ := by
  rw [variance_scaled_poisson hX p, integral_scaled_poisson hX p]
  have hlam' : (0 : ℝ) < lam := NNReal.coe_pos.mpr hlam
  have hp2 : p ^ 2 < p := by nlinarith
  exact mul_lt_mul_of_pos_right hp2 hlam'

theorem effectiveDensityConc_scaled_poisson_eq_top {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℕ} {lam : ℝ≥0} (hX : HasLaw X (poissonMeasure lam) μ)
    (hlam : 0 < lam) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (S : ℝ) :
    effectiveDensityConc S (fun ω ↦ p * (X ω : ℝ)) μ = ⊤ := by
  have hle := (variance_scaled_poisson_lt_integral hX hlam hp0 hp1).le
  rw [effectiveDensityConc_def, densityConcFromMoments_def,
    ite_eq_left_iff.mpr fun hnot ↦ absurd hle hnot]

/-- Almost-sure consistency of `pluginDensityConc` in `ℝ≥0∞` when `𝔼[N 0] < Var[N 0]`
(`density_plugin.tex:54`). -/
theorem tendsto_ae_pluginDensityConc_of_lt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ → Ω → ℝ} {S : ℝ} (hS : 0 < S) (hmem : MemLp (N 0) 2 μ)
    (hindep : Pairwise ((· ⟂ᵢ[μ] ·) on N)) (hident : ∀ i, IdentDistrib (N i) (N 0) μ μ)
    (hover : ∫ ω, N 0 ω ∂μ < Var[N 0; μ]) :
    ∀ᵐ ω ∂μ, Tendsto (fun D : ℕ ↦ pluginDensityConc S (fun i : Fin D ↦ N i ω))
      atTop (𝓝 (effectiveDensityConc S (N 0) μ)) := by
  filter_upwards [tendsto_ae_sampleMean_fin (hmem.integrable one_le_two) hindep hident,
    tendsto_ae_sampleVar_fin hmem hindep hident] with ω hm hv
  have hdiff : Tendsto (fun D : ℕ ↦ sampleVar (fun i : Fin D ↦ N i ω) -
      sampleMean (fun i : Fin D ↦ N i ω)) atTop (𝓝 (Var[N 0; μ] - ∫ x, N 0 x ∂μ)) :=
    hv.sub hm
  have hpos : 0 < Var[N 0; μ] - ∫ x, N 0 x ∂μ := sub_pos.mpr hover
  have hev_lt : ∀ᶠ D : ℕ in atTop,
      sampleMean (fun i : Fin D ↦ N i ω) < sampleVar (fun i : Fin D ↦ N i ω) := by
    filter_upwards [hdiff.eventually (lt_mem_nhds hpos)] with D hD
    linarith
  have hreal : Tendsto (fun D : ℕ ↦ sampleMean (fun i : Fin D ↦ N i ω) ^ 2 /
      (S * (sampleVar (fun i : Fin D ↦ N i ω) - sampleMean (fun i : Fin D ↦ N i ω))))
      atTop (𝓝 ((∫ x, N 0 x ∂μ) ^ 2 / (S * (Var[N 0; μ] - ∫ x, N 0 x ∂μ)))) :=
    (hm.pow 2).div (tendsto_const_nhds.mul hdiff) (mul_pos hS hpos).ne'
  rw [effectiveDensityConc_def, densityConcFromMoments_def,
    ite_eq_right_iff.mpr fun hle ↦ absurd hover (not_lt_of_ge hle)]
  refine (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal).congr' ?_
  filter_upwards [hev_lt] with D hD
  exact (pluginDensityConc_eq_ofReal_of_lt S hD).symm

/-- Almost-sure consistency of `(pluginDensityConc ...).toReal` on `ℝ` when `𝔼[N 0] < Var[N 0]`.
-/
theorem tendsto_ae_toReal_pluginDensityConc_of_lt {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ → Ω → ℝ} {S : ℝ} (hS : 0 < S)
    (hmem : MemLp (N 0) 2 μ) (hindep : Pairwise ((· ⟂ᵢ[μ] ·) on N))
    (hident : ∀ i, IdentDistrib (N i) (N 0) μ μ) (hover : ∫ ω, N 0 ω ∂μ < Var[N 0; μ]) :
    ∀ᵐ ω ∂μ, Tendsto (fun D : ℕ ↦ (pluginDensityConc S (fun i : Fin D ↦ N i ω)).toReal)
      atTop (𝓝 (effectiveDensityConc S (N 0) μ).toReal) := by
  have hne_top : effectiveDensityConc S (N 0) μ ≠ ⊤ := by
    rw [effectiveDensityConc_def, densityConcFromMoments_def,
      ite_eq_right_iff.mpr fun hle ↦ absurd hover (not_lt_of_ge hle)]
    exact ENNReal.ofReal_ne_top
  filter_upwards [tendsto_ae_pluginDensityConc_of_lt hS hmem hindep hident hover] with ω hω
  exact (ENNReal.continuousAt_toReal hne_top).tendsto.comp hω

/-- Convergence in probability (`TendstoInMeasure`) of `(pluginDensityConc ...).toReal` when
`𝔼[N 0] < Var[N 0]` (`density_plugin.tex:54`). -/
theorem tendstoInMeasure_toReal_pluginDensityConc_of_lt {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ → Ω → ℝ} {S : ℝ} (hS : 0 < S)
    (hmem : MemLp (N 0) 2 μ) (hindep : Pairwise ((· ⟂ᵢ[μ] ·) on N))
    (hident : ∀ i, IdentDistrib (N i) (N 0) μ μ) (hover : ∫ ω, N 0 ω ∂μ < Var[N 0; μ]) :
    TendstoInMeasure μ
      (fun (D : ℕ) ω ↦ (pluginDensityConc S (fun i : Fin D ↦ N i ω)).toReal)
      atTop (fun _ ↦ (effectiveDensityConc S (N 0) μ).toReal) := by
  refine tendstoInMeasure_of_tendsto_ae (fun D ↦ ?_)
    (tendsto_ae_toReal_pluginDensityConc_of_lt hS hmem hindep hident hover)
  have hmeas_i (i : Fin D) : AEMeasurable (N i) μ := (hident i).aemeasurable_fst
  have hm : AEMeasurable (fun ω ↦ sampleMean (fun i : Fin D ↦ N i ω)) μ := by
    simp_rw [sampleMean_def]
    exact (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ hmeas_i i).div_const _
  have hv : AEMeasurable (fun ω ↦ sampleVar (fun i : Fin D ↦ N i ω)) μ := by
    simp_rw [sampleVar_eq_sub]
    have hm2 : AEMeasurable (fun ω ↦ sampleMean (fun i : Fin D ↦ N i ω ^ 2)) μ := by
      simp_rw [sampleMean_def]
      exact (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
        (hmeas_i i).pow_const 2).div_const _
    exact hm2.sub (hm.pow_const 2)
  have hmap : Measurable fun p : ℝ × ℝ ↦ (densityConcFromMoments S p.1 p.2).toReal := by
    have hset : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
      measurableSet_le measurable_snd measurable_fst
    have hbr : Measurable fun p : ℝ × ℝ ↦
        (ENNReal.ofReal (p.1 ^ 2 / (S * (p.2 - p.1)))).toReal :=
      ENNReal.measurable_toReal.comp (ENNReal.measurable_ofReal.comp
        ((measurable_fst.pow_const 2).div
          (measurable_const.mul (measurable_snd.sub measurable_fst))))
    have heq : (fun p : ℝ × ℝ ↦ (densityConcFromMoments S p.1 p.2).toReal) =
        fun p : ℝ × ℝ ↦ if p.2 ≤ p.1 then (0 : ℝ)
          else (ENNReal.ofReal (p.1 ^ 2 / (S * (p.2 - p.1)))).toReal := by
      ext p; by_cases hp : p.2 ≤ p.1 <;> simp [densityConcFromMoments_def, hp]
    rw [heq]
    exact Measurable.ite hset measurable_const hbr
  exact (hmap.comp_aemeasurable (hm.prodMk hv)).aestronglyMeasurable

/-- Under-dispersed regime `Var[N 0] < 𝔼[N 0]`: `pluginDensityConc` is almost surely eventually
equal to `⊤` (`density_plugin.tex:56`). -/
theorem eventually_eq_top_pluginDensityConc_ae_of_gt {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ → Ω → ℝ} (S : ℝ) (hmem : MemLp (N 0) 2 μ)
    (hindep : Pairwise ((· ⟂ᵢ[μ] ·) on N)) (hident : ∀ i, IdentDistrib (N i) (N 0) μ μ)
    (hunder : Var[N 0; μ] < ∫ ω, N 0 ω ∂μ) :
    ∀ᵐ ω ∂μ, ∀ᶠ D : ℕ in atTop, pluginDensityConc S (fun i : Fin D ↦ N i ω) = ⊤ := by
  filter_upwards [tendsto_ae_sampleMean_fin (hmem.integrable one_le_two) hindep hident,
    tendsto_ae_sampleVar_fin hmem hindep hident] with ω hm hv
  have hdiff := hm.sub hv
  filter_upwards [hdiff.eventually (lt_mem_nhds (sub_pos.mpr hunder))] with D hD
  exact pluginDensityConc_eq_top_of_le S (by linarith)

end DensityConcentration

/-! ### 3. Effective and Plug-In Strain Frequencies -/

section StrainFrequencies

private lemma multinomialMeasure_totalCount_eq_one {ι : Type*} [Fintype ι] (n : ℕ)
    (f : StdSimplex ℝ≥0 ι) : multinomialMeasure n f {k | totalCount k = n} = 1 := by
  classical
  let _ := isProbabilityMeasure_multinomialMeasure n f
  rw [← prob_compl_eq_zero_iff (.of_discrete), multinomialMeasure_def, _root_.sum_apply]
  exact Finset.sum_eq_zero fun k hk ↦ by
    simp [(totalCount_def k).trans (Finset.mem_piAntidiag.mp hk).1]

/-- Support concentration `P {k | totalCount k = n} = 1` of the scaled Dirichlet-Multinomial law
`dirichletMultinomialMeasure n (fun i ↦ zetaC * S * f i)`. -/
theorem dirichletMultinomial_scaled_totalCount_eq_one {ι : Type*} [Fintype ι] [Nonempty ι]
    {zetaC : ℝ} {f : ι → ℝ} (hzetaC : 0 < zetaC) (hf_pos : ∀ i, 0 < f i) (n : ℕ) :
    dirichletMultinomialMeasure n (fun i ↦ zetaC * (Fintype.card ι : ℝ) * f i)
      {k | totalCount k = n} = 1 := by
  classical
  have hS : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have ha : ∀ s, 0 < zetaC * (Fintype.card ι : ℝ) * f s :=
    fun s ↦ mul_pos (mul_pos hzetaC hS) (hf_pos s)
  let _ := isProbabilityMeasure_dirichletMultinomialMeasure ha n
  rw [← prob_compl_eq_zero_iff (.of_discrete), dirichletMultinomialMeasure_eq_sum_dirac ha n,
    _root_.sum_apply]
  exact Finset.sum_eq_zero fun k hk ↦ by
    simp [(totalCount_def k).trans (Finset.mem_piAntidiag.mp hk).1]

/-- Conditional expectation `𝔼[k s | totalCount k = n] = n * f_s` under a hierarchical
Multinomial law (`frequencies.tex:6` `eq:frequency_review`, `compositional_plugin.tex:420`
`eq:simple_moment_equation`). -/
theorem integral_eval_cond_hierarchical_multinomial {ι : Type*} [Fintype ι] {μ : Measure ℕ}
    [IsProbabilityMeasure μ] (f : StdSimplex ℝ≥0 ι) {n : ℕ} (hn : μ {n} ≠ 0) (s : ι) :
    ∫ k, (k s : ℝ) ∂((hierarchicalCountMeasure μ
        (fun m ↦ multinomialMeasure m f))[|{k | totalCount k = n}]) =
      (n : ℝ) * (f.weights s : ℝ) := by
  rw [cond_hierarchicalCountMeasure_totalCount (fun m ↦ isProbabilityMeasure_multinomialMeasure m f)
    (fun m ↦ multinomialMeasure_totalCount_eq_one m f) hn, integral_cast_apply_multinomialMeasure]

/-- Conditional expectation `𝔼[k s | totalCount k = n] = n * f s` under a hierarchical
Dirichlet-Multinomial law (`frequencies.tex:6`, `compositional_plugin.tex:420`). -/
theorem integral_eval_cond_hierarchical_dirichletMultinomial {ι : Type*} [Fintype ι] [Nonempty ι]
    {μ : Measure ℕ} [IsProbabilityMeasure μ] {zetaC : ℝ} {f : ι → ℝ} (hzetaC : 0 < zetaC)
    (hf_pos : ∀ i, 0 < f i) (hf_sum : ∑ i, f i = 1) {n : ℕ} (hn : μ {n} ≠ 0) (s : ι) :
    ∫ k, (k s : ℝ) ∂((hierarchicalCountMeasure μ (fun m ↦
        dirichletMultinomialMeasure m
          (fun i ↦ zetaC * (Fintype.card ι : ℝ) * f i)))[|{k | totalCount k = n}]) =
      (n : ℝ) * f s := by
  have hS : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have ha : ∀ i, 0 < zetaC * (Fintype.card ι : ℝ) * f i :=
    fun i ↦ mul_pos (mul_pos hzetaC hS) (hf_pos i)
  rw [cond_hierarchicalCountMeasure_totalCount
    (fun m ↦ isProbabilityMeasure_dirichletMultinomialMeasure ha m)
    (fun m ↦ dirichletMultinomial_scaled_totalCount_eq_one hzetaC hf_pos m) hn,
    integral_eval_dirichletMultinomial_scaled hzetaC hf_pos hf_sum n s]

/-- Effective strain frequency `(f_s)_{eff} = 𝔼[k s / totalCount k | totalCount k ≥ 1]`
(`frequencies.tex:12`, `eq:frequency_review_contd`). -/
def effectiveFreq {ι : Type*} [Fintype ι] (P : Measure (ι → ℕ)) (s : ι) : ℝ :=
  ∫ k, (k s : ℝ) / (totalCount k : ℝ) ∂P[|{k | 1 ≤ totalCount k}]

theorem effectiveFreq_def {ι : Type*} [Fintype ι] (P : Measure (ι → ℕ)) (s : ι) :
    effectiveFreq P s = ∫ k, (k s : ℝ) / (totalCount k : ℝ) ∂P[|{k | 1 ≤ totalCount k}] := (rfl)

private lemma norm_coord_div_totalCount_le_one {ι : Type*} [Fintype ι] (k : ι → ℕ) (s : ι) :
    ‖(k s : ℝ) / (totalCount k : ℝ)‖ ≤ 1 := by
  have hle : (k s : ℝ) ≤ (totalCount k : ℝ) := by
    rw [totalCount_def]
    exact_mod_cast Finset.single_le_sum (fun i _ ↦ Nat.zero_le (k i)) (Finset.mem_univ s)
  have hnonneg : 0 ≤ (k s : ℝ) / (totalCount k : ℝ) := by positivity
  rw [Real.norm_of_nonneg hnonneg]
  rcases eq_or_ne (totalCount k) 0 with h0 | hpos
  · simp [h0]
  · exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hpos))).mpr hle

/-- Fiber-sum representation of `effectiveFreq` matching `eq:frequency_review_contd`. -/
theorem effectiveFreq_eq_tsum_cond {ι : Type*} [Fintype ι] (P : Measure (ι → ℕ))
    [IsFiniteMeasure P] (s : ι) :
    effectiveFreq P s = ∑' n : ℕ, if 1 ≤ n then
      (P[|{k | 1 ≤ totalCount k}]).real {k | totalCount k = n} *
        ((∫ k, (k s : ℝ) ∂P[|{k | totalCount k = n}]) / (n : ℝ))
      else 0 := by
  set Q : Measure (ι → ℕ) := P[|{k | 1 ≤ totalCount k}]
  have hintQ : Integrable (fun k : ι → ℕ ↦ (k s : ℝ) / (totalCount k : ℝ)) Q :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
      (.of_forall fun k ↦ norm_coord_div_totalCount_le_one k s)
  have hfibration : Q = Measure.sum (fun n : ℕ ↦ Q.restrict {k | totalCount k = n}) := by
    ext A hA
    rw [Measure.sum_apply _ hA]
    have hunion : A = ⋃ n : ℕ, A ∩ {k | totalCount k = n} := by
      ext k; simp
    have hdisj : Pairwise (Disjoint on fun n : ℕ ↦ A ∩ {k | totalCount k = n}) :=
      fun m n hmn ↦ Set.disjoint_left.mpr fun k hm hn ↦ hmn (hm.2.symm.trans hn.2)
    conv_lhs => rw [hunion, measure_iUnion hdisj (fun _ ↦ hA.inter (.of_discrete))]
    exact tsum_congr fun n ↦ by rw [Measure.restrict_apply hA]
  rw [effectiveFreq_def]
  change ∫ k, (k s : ℝ) / (totalCount k : ℝ) ∂Q = _
  conv_lhs => rw [hfibration]
  rw [integral_sum_measure (hfibration ▸ hintQ)]
  refine tsum_congr fun n ↦ ?_
  by_cases hn : 1 ≤ n
  · simp only [hn, ↓reduceIte]
    have hsub : {k : ι → ℕ | totalCount k = n} ⊆ {k | 1 ≤ totalCount k} :=
      fun k hk ↦ by simp only [Set.mem_ofPred_eq] at hk ⊢; omega
    have hrestrict : Q.restrict {k | totalCount k = n} =
        ENNReal.ofReal (Q.real {k | totalCount k = n}) • P[|{k | totalCount k = n}] := by
      by_cases hPn : P {k | totalCount k = n} = 0
      · have hQn : Q {k | totalCount k = n} = 0 := cond_absolutelyContinuous hPn
        simp [Measure.restrict_eq_zero.mpr hQn, measureReal_def, hQn]
      · ext B hB
        rw [Measure.restrict_apply hB, smul_apply, smul_eq_mul, measureReal_def,
          ENNReal.ofReal_toReal (measure_ne_top Q _), cond_apply (.of_discrete),
          cond_apply (.of_discrete), cond_apply (.of_discrete),
          Set.inter_eq_right.mpr hsub, Set.inter_comm B _,
          Set.inter_eq_right.mpr (Set.inter_subset_left.trans hsub), mul_assoc]
        congr 1
        rw [← mul_assoc, ENNReal.mul_inv_cancel hPn (measure_ne_top P _), one_mul]
    rw [hrestrict, integral_smul_measure, ENNReal.toReal_ofReal measureReal_nonneg, smul_eq_mul]
    congr 1
    have hae : ∀ᵐ k ∂P[|{k | totalCount k = n}],
        (k s : ℝ) / (totalCount k : ℝ) = (k s : ℝ) / (n : ℝ) := by
      filter_upwards [ae_cond_mem (.of_discrete (s := {k : ι → ℕ | totalCount k = n}))] with k hk
      rw [hk]
    rw [integral_congr_ae hae, integral_div]
  · simp only [hn, ↓reduceIte]
    have hdisj : {k : ι → ℕ | 1 ≤ totalCount k} ∩ {k | totalCount k = n} = ∅ := by
      ext k; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      omega
    have hQ0 : Q {k | totalCount k = n} = 0 := by
      rw [cond_apply (.of_discrete), hdisj, measure_empty, mul_zero]
    rw [Measure.restrict_eq_zero.mpr hQ0, integral_zero_measure]

/-- Finite-sample plug-in strain frequency estimator `f̂_s` (`frequencies.tex:17`,
`eq:frequency_plugin`). -/
def pluginFreq {δ ι : Type*} [Fintype δ] [Fintype ι] (N₀ : δ → ι → ℕ) (s : ι) : ℝ :=
  condSampleMean (fun d ↦ (N₀ d s : ℝ) / (totalCount (N₀ d) : ℝ))
    (Finset.univ.filter fun d ↦ 1 ≤ totalCount (N₀ d))

theorem pluginFreq_def {δ ι : Type*} [Fintype δ] [Fintype ι] (N₀ : δ → ι → ℕ) (s : ι) :
    pluginFreq N₀ s =
      condSampleMean (fun d ↦ (N₀ d s : ℝ) / (totalCount (N₀ d) : ℝ))
        (Finset.univ.filter fun d ↦ 1 ≤ totalCount (N₀ d)) := (rfl)

/-- Exact equality between `pluginFreq` and the stratified-by-count sum in `eq:frequency_plugin`.
-/
theorem pluginFreq_eq_sum_condSampleMean {δ ι : Type*} [Fintype δ] [Fintype ι]
    (N₀ : δ → ι → ℕ) {M : ℕ} (hM : ∀ d, totalCount (N₀ d) ≤ M) (s : ι) :
    pluginFreq N₀ s = ∑ n ∈ Finset.Icc 1 M,
      (condSampleMean (fun d ↦ (N₀ d s : ℝ))
          (Finset.univ.filter fun d ↦ totalCount (N₀ d) = n) / (n : ℝ)) *
        (((Finset.univ.filter fun d ↦ totalCount (N₀ d) = n).card : ℝ) /
          ((Finset.univ.filter fun d ↦ 1 ≤ totalCount (N₀ d)).card : ℝ)) := by
  classical
  set A₁ := Finset.univ.filter fun d : δ ↦ 1 ≤ totalCount (N₀ d)
  rw [pluginFreq_def, condSampleMean_def]
  have hterm (n : ℕ) : (condSampleMean (fun d ↦ (N₀ d s : ℝ))
        (Finset.univ.filter fun d ↦ totalCount (N₀ d) = n) / (n : ℝ)) *
      (((Finset.univ.filter fun d ↦ totalCount (N₀ d) = n).card : ℝ) / (A₁.card : ℝ)) =
      (∑ d ∈ Finset.univ.filter (fun d ↦ totalCount (N₀ d) = n),
        (N₀ d s : ℝ) / (totalCount (N₀ d) : ℝ)) / (A₁.card : ℝ) := by
    set An := Finset.univ.filter fun d : δ ↦ totalCount (N₀ d) = n
    have hsum_eq : (∑ d ∈ An, (N₀ d s : ℝ) / (totalCount (N₀ d) : ℝ)) =
        (∑ d ∈ An, (N₀ d s : ℝ)) / (n : ℝ) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2]
    rw [hsum_eq, condSampleMean_def]
    by_cases hAn : An.card = 0
    · rw [Finset.card_eq_zero.mp hAn]; simp
    · have hc : (An.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hAn
      field_simp [hc]
  simp_rw [hterm, ← Finset.sum_div]
  congr 1
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_Icc]
    exact ⟨fun h1 ↦ ⟨totalCount (N₀ d), ⟨h1, hM d⟩, rfl⟩, fun ⟨n, ⟨h1, _⟩, hn⟩ ↦ hn ▸ h1⟩
  · intro m _ n _ hmn
    exact Finset.disjoint_left.mpr fun d hm hn ↦
      hmn ((Finset.mem_filter.mp hm).2.symm.trans (Finset.mem_filter.mp hn).2)

/-- Exact recovery `effectiveFreq = f s` for any hierarchical law whose conditional expectation at
count `n ≥ 1` equals `n * f s`. -/
theorem effectiveFreq_hierarchical_eq {ι : Type*} [Fintype ι] {μ : Measure ℕ}
    [IsProbabilityMeasure μ] {κ : ℕ → Measure (ι → ℕ)}
    (hκ_prob : ∀ n, IsProbabilityMeasure (κ n))
    (hκ_supp : ∀ n, κ n {k | totalCount k = n} = 1) {f : ι → ℝ} {s : ι}
    (hmean : ∀ n, 1 ≤ n → ∫ k, (k s : ℝ) ∂κ n = (n : ℝ) * f s)
    (hpos : hierarchicalCountMeasure μ κ {k | 1 ≤ totalCount k} ≠ 0) :
    effectiveFreq (hierarchicalCountMeasure μ κ) s = f s := by
  set P := hierarchicalCountMeasure μ κ
  have hK : Measurable κ := measurable_of_countable _
  have : IsProbabilityMeasure P := isProbabilityMeasure_hierarchicalCountMeasure hκ_prob
  have : IsProbabilityMeasure (μ.bind κ) :=
    isProbabilityMeasure_bind hK.aemeasurable (.of_forall hκ_prob)
  set A : Set (ι → ℕ) := {k | 1 ≤ totalCount k}
  have hPA : P.real A ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hpos, measure_ne_top P A⟩
  rw [effectiveFreq_def, cond_integral_eq_div_real P A]
  have hint : Integrable (A.indicator fun k : ι → ℕ ↦ (k s : ℝ) / (totalCount k : ℝ))
      (μ.bind κ) := by
    refine Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
      (.of_forall fun k ↦ ?_)
    by_cases hk : k ∈ A
    · rw [indicator_of_mem hk]; exact norm_coord_div_totalCount_le_one k s
    · rw [indicator_of_notMem hk, norm_zero]; exact zero_le_one
  have hset : ∫ k in A, (k s : ℝ) / (totalCount k : ℝ) ∂P = P.real A * f s := by
    rw [← integral_indicator (.of_discrete),
      show P = μ.bind κ from hierarchicalCountMeasure_def μ κ,
      Measure.integral_bind hK.aemeasurable hint]
    have hinner (n : ℕ) : ∫ k, A.indicator (fun k ↦ (k s : ℝ) / (totalCount k : ℝ)) k ∂κ n =
        ({m : ℕ | 1 ≤ m}.indicator (fun _ ↦ f s)) n := by
      let _ := hκ_prob n
      have hae_n : ∀ᵐ k ∂κ n, totalCount k = n := by
        rw [ae_iff]
        exact (prob_compl_eq_zero_iff (.of_discrete)).mpr (hκ_supp n)
      by_cases hn : 1 ≤ n
      · have hae : ∀ᵐ k ∂κ n,
            A.indicator (fun k ↦ (k s : ℝ) / (totalCount k : ℝ)) k = (k s : ℝ) / (n : ℝ) := by
          filter_upwards [hae_n] with k hk
          have hkA : k ∈ A := by simp [A, hk, hn]
          rw [indicator_of_mem hkA, hk]
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [integral_congr_ae hae, integral_div, hmean n hn, mul_div_cancel_left₀ _ hn0,
          indicator_of_mem hn]
      · have hae : ∀ᵐ k ∂κ n,
            A.indicator (fun k ↦ (k s : ℝ) / (totalCount k : ℝ)) k = 0 := by
          filter_upwards [hae_n] with k hk
          have hkA : k ∉ A := by simp [A, hk, hn]
          rw [indicator_of_notMem hkA]
        rw [integral_congr_ae hae, integral_zero, indicator_of_notMem hn]
    simp_rw [hinner]
    rw [integral_indicator (.of_discrete), integral_const, smul_eq_mul]
    have hmap : P A = μ {m | 1 ≤ m} := by
      rw [← map_totalCount_hierarchicalCountMeasure μ hκ_prob hκ_supp,
        Measure.map_apply (.of_discrete) (.of_discrete)]
      rfl
    rw [measureReal_def, Measure.restrict_apply_univ, ← hmap,
      show P = μ.bind κ from hierarchicalCountMeasure_def μ κ, ← measureReal_def]
  rw [hset, mul_div_cancel_left₀ _ hPA]

/-- Exact recovery `effectiveFreq = f.weights s` on any hierarchical Multinomial mixture with
`P {k | 1 ≤ totalCount k} ≠ 0` (`frequencies.tex:12`). -/
theorem effectiveFreq_hierarchical_multinomial {ι : Type*} [Fintype ι] {μ : Measure ℕ}
    [IsProbabilityMeasure μ] (f : StdSimplex ℝ≥0 ι)
    (hpos : hierarchicalCountMeasure μ (fun n ↦ multinomialMeasure n f)
      {k | 1 ≤ totalCount k} ≠ 0) (s : ι) :
    effectiveFreq (hierarchicalCountMeasure μ (fun n ↦ multinomialMeasure n f)) s =
      (f.weights s : ℝ) :=
  effectiveFreq_hierarchical_eq (f := fun i ↦ (f.weights i : ℝ))
    (fun n ↦ isProbabilityMeasure_multinomialMeasure n f)
    (fun n ↦ multinomialMeasure_totalCount_eq_one n f)
    (fun n _ ↦ integral_cast_apply_multinomialMeasure n f s) hpos

/-- Exact recovery `effectiveFreq = f s` on any hierarchical Dirichlet-Multinomial mixture with
`P {k | 1 ≤ totalCount k} ≠ 0` (`frequencies.tex:12`). -/
theorem effectiveFreq_hierarchical_dirichletMultinomial {ι : Type*} [Fintype ι] [Nonempty ι]
    {μ : Measure ℕ} [IsProbabilityMeasure μ] {zetaC : ℝ} {f : ι → ℝ} (hzetaC : 0 < zetaC)
    (hf_pos : ∀ i, 0 < f i) (hf_sum : ∑ i, f i = 1)
    (hpos : hierarchicalCountMeasure μ
      (fun n ↦ dirichletMultinomialMeasure n (fun i ↦ zetaC * (Fintype.card ι : ℝ) * f i))
      {k | 1 ≤ totalCount k} ≠ 0) (s : ι) :
    effectiveFreq (hierarchicalCountMeasure μ
      (fun n ↦ dirichletMultinomialMeasure n (fun i ↦ zetaC * (Fintype.card ι : ℝ) * f i))) s =
      f s := by
  have hS : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have ha : ∀ i, 0 < zetaC * (Fintype.card ι : ℝ) * f i :=
    fun i ↦ mul_pos (mul_pos hzetaC hS) (hf_pos i)
  exact effectiveFreq_hierarchical_eq
    (fun n ↦ isProbabilityMeasure_dirichletMultinomialMeasure ha n)
    (fun n ↦ dirichletMultinomial_scaled_totalCount_eq_one hzetaC hf_pos n)
    (fun n _ ↦ integral_eval_dirichletMultinomial_scaled hzetaC hf_pos hf_sum n s) hpos

/-- Prior-mixture invariance of effective frequencies at the integral level
(`frequencies.tex:28`, `eq:hEx_frequencies_match_effective_explanation`). -/
theorem integral_effectiveFreq_eq {Ξ ι : Type*} [MeasurableSpace Ξ] [Fintype ι]
    {π : Measure Ξ} [IsProbabilityMeasure π] {P : Ξ → Measure (ι → ℕ)} {f : ι → ℝ} {s : ι}
    (hP : ∀ ξ, effectiveFreq (P ξ) s = f s) :
    ∫ ξ, effectiveFreq (P ξ) s ∂π = f s := by
  simp_rw [hP, integral_const, probReal_univ, one_smul]

/-- Prior-mixture invariance of `effectiveFreq` on the mixed law `π.bind P` itself (`hExhNBDM`,
`hExhPoDM`, `frequencies.tex:28`). -/
theorem effectiveFreq_bind_eq {Ξ ι : Type*} [MeasurableSpace Ξ] [Fintype ι]
    {π : Measure Ξ} [IsProbabilityMeasure π] {P : Ξ → Measure (ι → ℕ)}
    (hP_meas : Measurable P) (hP_prob : ∀ ξ, IsProbabilityMeasure (P ξ))
    {f : ι → ℝ} {s : ι}
    (hP_freq : ∀ ξ, P ξ {k | 1 ≤ totalCount k} ≠ 0 → effectiveFreq (P ξ) s = f s)
    (hpos : (π.bind P) {k | 1 ≤ totalCount k} ≠ 0) :
    effectiveFreq (π.bind P) s = f s := by
  have : IsProbabilityMeasure (π.bind P) :=
    isProbabilityMeasure_bind hP_meas.aemeasurable (.of_forall hP_prob)
  set A : Set (ι → ℕ) := {k | 1 ≤ totalCount k}
  have hbindA : (π.bind P).real A ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨hpos, measure_ne_top (π.bind P) A⟩
  rw [effectiveFreq_def, cond_integral_eq_div_real (π.bind P) A]
  have hint : Integrable (A.indicator fun k : ι → ℕ ↦ (k s : ℝ) / (totalCount k : ℝ))
      (π.bind P) :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
      (.of_forall fun k ↦ by
        by_cases hk : k ∈ A
        · simpa [hk] using norm_coord_div_totalCount_le_one k s
        · simp [hk])
  rw [← integral_indicator (.of_discrete), Measure.integral_bind hP_meas.aemeasurable hint]
  have hxi (ξ : Ξ) : ∫ k, A.indicator (fun k ↦ (k s : ℝ) / (totalCount k : ℝ)) k ∂P ξ =
      (P ξ).real A * f s := by
    let _ := hP_prob ξ
    rw [integral_indicator (.of_discrete)]
    by_cases h0 : P ξ A = 0
    · simp [Measure.restrict_eq_zero.mpr h0, measureReal_def, h0]
    · have hreal_ne : (P ξ).real A ≠ 0 :=
        ENNReal.toReal_ne_zero.mpr ⟨h0, measure_ne_top (P ξ) A⟩
      have hfreq := hP_freq ξ h0
      rw [effectiveFreq_def, cond_integral_eq_div_real (P ξ) A] at hfreq
      exact (div_eq_iff hreal_ne).mp hfreq |>.trans (mul_comm _ _)
  simp_rw [hxi, integral_mul_const]
  have hmass : ∫ ξ, (P ξ).real A ∂π = (π.bind P).real A := by
    have hmeasA : Measurable fun ξ ↦ P ξ A := (Measure.measurable_coe (.of_discrete)).comp hP_meas
    rw [measureReal_def, Measure.bind_apply (.of_discrete) hP_meas.aemeasurable,
      ← integral_toReal hmeasA.aemeasurable (.of_forall fun ξ ↦ by
        let _ := hP_prob ξ; exact measure_lt_top (P ξ) A)]
    rfl
  rw [hmass, mul_div_cancel_left₀ _ hbindA]

/-- Almost-sure SLLN consistency of `pluginFreq` to `effectiveFreq` (`frequencies.tex:23`). -/
theorem tendsto_ae_pluginFreq {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure (ι → ℕ)}
    {K : ℕ → Ω → ι → ℕ} (hlaw : HasLaw (K 0) P μ)
    (hindep : Pairwise ((· ⟂ᵢ[μ] ·) on K)) (hident : ∀ i, IdentDistrib (K i) (K 0) μ μ)
    (hpos : P {k | 1 ≤ totalCount k} ≠ 0) (s : ι) :
    ∀ᵐ ω ∂μ, Tendsto (fun D : ℕ ↦ pluginFreq (fun j : Fin D ↦ K j ω) s)
      atTop (𝓝 (effectiveFreq P s)) := by
  filter_upwards [tendsto_ae_condSampleMean_event (p := fun k ↦ 1 ≤ totalCount k)
    hlaw hindep hident hpos (fun k _ ↦ norm_coord_div_totalCount_le_one k s)] with ω hω
  simpa only [pluginFreq_def, effectiveFreq_def] using hω

/-- In-probability consistency (`TendstoInMeasure`) of `pluginFreq` to `effectiveFreq`. -/
theorem tendstoInMeasure_pluginFreq {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure (ι → ℕ)}
    {K : ℕ → Ω → ι → ℕ} (hlaw : HasLaw (K 0) P μ)
    (hindep : Pairwise ((· ⟂ᵢ[μ] ·) on K)) (hident : ∀ i, IdentDistrib (K i) (K 0) μ μ)
    (hpos : P {k | 1 ≤ totalCount k} ≠ 0) (s : ι) :
    TendstoInMeasure μ (fun (D : ℕ) ω ↦ pluginFreq (fun j : Fin D ↦ K j ω) s)
      atTop (fun _ ↦ effectiveFreq P s) := by
  refine tendstoInMeasure_of_tendsto_ae (fun D ↦ ?_)
    (tendsto_ae_pluginFreq hlaw hindep hident hpos s)
  have hmeas_vec : AEMeasurable (fun ω (j : Fin D) ↦ K j ω) μ :=
    AEMeasurable.of_eval fun j ↦ (hident j).aemeasurable_fst
  exact ((measurable_of_countable (fun N₀ : Fin D → ι → ℕ ↦ pluginFreq N₀ s)).comp_aemeasurable
    hmeas_vec).aestronglyMeasurable

end StrainFrequencies

end

end Papers.arxiv_2210_09080

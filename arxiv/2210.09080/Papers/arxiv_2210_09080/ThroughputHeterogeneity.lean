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

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Papers.arxiv_2210_09080.Defs

import Papers.arxiv_2210_09080.CumulantsMoments
import Papers.arxiv_2210_09080.MarkovProjections
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Data Throughput and Categorical Goodness-of-Fit Tests

This module formalizes Chapter 5 (`data_throughput/`) of `arXiv:2210.09080v1`:

1. Finite-sample gluttonous and picky treatment/control droplet subsets, strain-count strata,
   subset inclusions, and expected throughput formulas under identically distributed droplets.
2. Pearson categorical divergence, its exact bridge to `InformationTheory.chiSqDiv`, the global
   picky `(1 + S + S.choose 2 + 1)`-category and pairwise gluttonous `4`-category goodness-of-fit
   probability vectors and swap symmetries, and the `D`-scaling identity together with a `D = 2`
   counterexample to the unscaled divergence equality in `pairwise.tex:125–147`.

## Main declarations

* `Papers.«arxiv-2210.09080».gluttonousTreatmentDroplets`,
  `Papers.«arxiv-2210.09080».gluttonousControlDroplets`,
  `Papers.«arxiv-2210.09080».pickyTreatmentDroplets`,
  `Papers.«arxiv-2210.09080».pickyControlDroplets`,
  `Papers.«arxiv-2210.09080».strainCountStrata`.
* `Papers.«arxiv-2210.09080».pearsonCatDiv`,
  `Papers.«arxiv-2210.09080».toReal_chiSqDiv_eq_pearsonCatDiv`,
  `Papers.«arxiv-2210.09080».GlobalPickyCat`,
  `Papers.«arxiv-2210.09080».globalPickyProbs`,
  `Papers.«arxiv-2210.09080».pairwiseGluttonousProbs`,
  `Papers.«arxiv-2210.09080».pairwise_pearson_divergence_scaling_counterexample`.

## Source correspondence

* `data_throughput/definition.tex:59–163`, `data_throughput/methods.tex:33,49`: sample gluttonous
  and picky droplet groups, expected throughputs, and strain-count strata.
* `data_throughput/divergence.tex:6`, `data_throughput/global.tex:16–147`,
  `data_throughput/pairwise.tex:17–148`: Pearson categorical divergence, global picky GoF, and
  pairwise gluttonous GoF.

## Formalization notes

* `data_throughput/pairwise.tex:125–147` (`eq:unconditional_pearson_divergence_vectors` vs.
  `eq:unconditional_pairwise_pearson_divergence`): the Pearson categorical divergence of
  `D⁻¹ • M̂` relative to `D⁻¹ • M` equals `D⁻¹ * ∑ (M̂ - M)² / M`, differing by a factor of `D`
  from the Pearson `χ²` statistic `∑ (M̂ - M)² / M` for `D ≠ 1` (see
  `pairwise_pearson_divergence_scaling_counterexample` for `D = 2`).
-/

public section

namespace Papers.arxiv_2210_09080

open Convexity Filter InformationTheory MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

noncomputable section

/-! ### 1. Sample Gluttonous & Picky Droplet Groups and Expected Throughput -/

section GluttonousDroplets

/-- Gluttonous treatment droplet group `{d | 0 < N₀ d s₁ ∧ 0 < N₀ d s₂}`
(`data_throughput/definition.tex:64`, `eq:formal_gluttonous_treatment_definition`). -/
def gluttonousTreatmentDroplets {δ ι : Type*} [Fintype δ] (N₀ : δ → ι → ℕ) (s₁ s₂ : ι) :
    Finset δ :=
  Finset.univ.filter fun d ↦ 0 < N₀ d s₁ ∧ 0 < N₀ d s₂

theorem gluttonousTreatmentDroplets_def {δ ι : Type*} [Fintype δ] (N₀ : δ → ι → ℕ) (s₁ s₂ : ι) :
    gluttonousTreatmentDroplets N₀ s₁ s₂ =
      Finset.univ.filter fun d ↦ 0 < N₀ d s₁ ∧ 0 < N₀ d s₂ :=
  (rfl)

@[simp, grind =]
theorem mem_gluttonousTreatmentDroplets {δ ι : Type*} [Fintype δ] {N₀ : δ → ι → ℕ} {s₁ s₂ : ι}
    {d : δ} : d ∈ gluttonousTreatmentDroplets N₀ s₁ s₂ ↔ 0 < N₀ d s₁ ∧ 0 < N₀ d s₂ := by
  simp [gluttonousTreatmentDroplets_def]

/-- Indicator-product characterization of `gluttonousTreatmentDroplets`
(`data_throughput/definition.tex:67`, `eq:formal_gluttonous_treatment_definition`). -/
theorem mem_gluttonousTreatmentDroplets_iff_mul {δ ι : Type*} [Fintype δ] {N₀ : δ → ι → ℕ}
    {s₁ s₂ : ι} {d : δ} :
    d ∈ gluttonousTreatmentDroplets N₀ s₁ s₂ ↔
      strainPresence (N₀ d) s₁ * strainPresence (N₀ d) s₂ = 1 := by
  rw [mem_gluttonousTreatmentDroplets, mul_eq_one]
  rcases Nat.eq_zero_or_pos (N₀ d s₁) with h1 | h1 <;>
    rcases Nat.eq_zero_or_pos (N₀ d s₂) with h2 | h2 <;>
    simp [strainPresence_def, h1, h2, Nat.succ_le_of_lt]

/-- Gluttonous control droplet group `{d | 0 < N₀ d s₂ ∧ N₀ d s₁ = 0}`
(`data_throughput/definition.tex:78`, `eq:formal_gluttonous_control_definition`). -/
def gluttonousControlDroplets {δ ι : Type*} [Fintype δ] (N₀ : δ → ι → ℕ) (s₁ s₂ : ι) : Finset δ :=
  Finset.univ.filter fun d ↦ 0 < N₀ d s₂ ∧ N₀ d s₁ = 0

theorem gluttonousControlDroplets_def {δ ι : Type*} [Fintype δ] (N₀ : δ → ι → ℕ) (s₁ s₂ : ι) :
    gluttonousControlDroplets N₀ s₁ s₂ =
      Finset.univ.filter fun d ↦ 0 < N₀ d s₂ ∧ N₀ d s₁ = 0 :=
  (rfl)

@[simp, grind =]
theorem mem_gluttonousControlDroplets {δ ι : Type*} [Fintype δ] {N₀ : δ → ι → ℕ} {s₁ s₂ : ι}
    {d : δ} : d ∈ gluttonousControlDroplets N₀ s₁ s₂ ↔ 0 < N₀ d s₂ ∧ N₀ d s₁ = 0 := by
  simp [gluttonousControlDroplets_def]

/-- Indicator-product characterization of `gluttonousControlDroplets`
(`data_throughput/definition.tex:81`, `eq:formal_gluttonous_control_definition`). -/
theorem mem_gluttonousControlDroplets_iff_mul {δ ι : Type*} [Fintype δ] {N₀ : δ → ι → ℕ}
    {s₁ s₂ : ι} {d : δ} :
    d ∈ gluttonousControlDroplets N₀ s₁ s₂ ↔
      strainAbsence (N₀ d) s₁ * strainPresence (N₀ d) s₂ = 1 := by
  rw [mem_gluttonousControlDroplets, mul_eq_one, and_comm]
  rcases Nat.eq_zero_or_pos (N₀ d s₁) with h1 | h1
  · rcases Nat.eq_zero_or_pos (N₀ d s₂) with h2 | h2 <;>
      simp [strainPresence_def, h1, h2, Nat.succ_le_of_lt]
  · simp [strainPresence_def, h1.ne', Nat.succ_le_of_lt h1]

end GluttonousDroplets

section PickyDroplets

/-- Picky treatment droplet group `{d | strainSupport (N₀ d) = {s₁, s₂}}`
(`data_throughput/definition.tex:113`, `eq:formal_picky_treatment_definition`). -/
def pickyTreatmentDroplets {δ ι : Type*} [Fintype δ] [Fintype ι] [DecidableEq ι]
    (N₀ : δ → ι → ℕ) (s₁ s₂ : ι) : Finset δ :=
  Finset.univ.filter fun d ↦ strainSupport (N₀ d) = {s₁, s₂}

theorem pickyTreatmentDroplets_def {δ ι : Type*} [Fintype δ] [Fintype ι] [DecidableEq ι]
    (N₀ : δ → ι → ℕ) (s₁ s₂ : ι) :
    pickyTreatmentDroplets N₀ s₁ s₂ =
      Finset.univ.filter fun d ↦ strainSupport (N₀ d) = {s₁, s₂} :=
  (rfl)

@[simp, grind =]
theorem mem_pickyTreatmentDroplets {δ ι : Type*} [Fintype δ] [Fintype ι] [DecidableEq ι]
    {N₀ : δ → ι → ℕ} {s₁ s₂ : ι} {d : δ} :
    d ∈ pickyTreatmentDroplets N₀ s₁ s₂ ↔ strainSupport (N₀ d) = {s₁, s₂} := by
  simp [pickyTreatmentDroplets_def]

/-- Picky control droplet group `{d | strainSupport (N₀ d) = {s₂}}`
(`data_throughput/definition.tex:131`, `eq:formal_picky_control_definition`). -/
def pickyControlDroplets {δ ι : Type*} [Fintype δ] [Fintype ι] [DecidableEq ι]
    (N₀ : δ → ι → ℕ) (s₂ : ι) : Finset δ :=
  Finset.univ.filter fun d ↦ strainSupport (N₀ d) = {s₂}

theorem pickyControlDroplets_def {δ ι : Type*} [Fintype δ] [Fintype ι] [DecidableEq ι]
    (N₀ : δ → ι → ℕ) (s₂ : ι) :
    pickyControlDroplets N₀ s₂ = Finset.univ.filter fun d ↦ strainSupport (N₀ d) = {s₂} :=
  (rfl)

@[simp, grind =]
theorem mem_pickyControlDroplets {δ ι : Type*} [Fintype δ] [Fintype ι] [DecidableEq ι]
    {N₀ : δ → ι → ℕ} {s₂ : ι} {d : δ} :
    d ∈ pickyControlDroplets N₀ s₂ ↔ strainSupport (N₀ d) = {s₂} := by
  simp [pickyControlDroplets_def]

/-- Every picky treatment droplet group is a subset of its gluttonous counterpart
(`data_throughput/definition.tex:149`). -/
theorem pickyTreatmentDroplets_subset_gluttonous {δ ι : Type*} [Fintype δ] [Fintype ι]
    [DecidableEq ι] (N₀ : δ → ι → ℕ) (s₁ s₂ : ι) :
    pickyTreatmentDroplets N₀ s₁ s₂ ⊆ gluttonousTreatmentDroplets N₀ s₁ s₂ := by
  intro d hd
  have hmem := pickyTreatmentSet_subset_gluttonous s₁ s₂
    (mem_pickyTreatmentSet.mpr (mem_pickyTreatmentDroplets.mp hd))
  simpa [mem_gluttonousTreatmentSet, mem_strainSupport] using hmem

/-- For distinct strains `s₁ ≠ s₂`, every picky control droplet group is a subset of its gluttonous
counterpart (`data_throughput/definition.tex:149`). -/
theorem pickyControlDroplets_subset_gluttonous {δ ι : Type*} [Fintype δ] [Fintype ι]
    [DecidableEq ι] (N₀ : δ → ι → ℕ) {s₁ s₂ : ι} (h : s₁ ≠ s₂) :
    pickyControlDroplets N₀ s₂ ⊆ gluttonousControlDroplets N₀ s₁ s₂ := by
  intro d hd
  have hmem := pickyControlSet_subset_gluttonous h
    (mem_pickyControlSet.mpr (mem_pickyControlDroplets.mp hd))
  simpa [mem_gluttonousControlSet, mem_strainSupport] using hmem

/-- Droplet stratum `{d | strainRichness (N₀ d) = n}` with exactly `n` present strains
(`data_throughput/methods.tex:33`, `eq:strain_count_strata_general`). -/
def strainCountStrata {δ ι : Type*} [Fintype δ] [Fintype ι] (N₀ : δ → ι → ℕ) (n : ℕ) : Finset δ :=
  Finset.univ.filter fun d ↦ strainRichness (N₀ d) = n

theorem strainCountStrata_def {δ ι : Type*} [Fintype δ] [Fintype ι] (N₀ : δ → ι → ℕ) (n : ℕ) :
    strainCountStrata N₀ n = Finset.univ.filter fun d ↦ strainRichness (N₀ d) = n :=
  (rfl)

@[simp, grind =]
theorem mem_strainCountStrata {δ ι : Type*} [Fintype δ] [Fintype ι] {N₀ : δ → ι → ℕ} {n : ℕ}
    {d : δ} : d ∈ strainCountStrata N₀ n ↔ strainRichness (N₀ d) = n := by
  simp [strainCountStrata_def]

end PickyDroplets

section ExpectedDropletThroughput

private lemma integral_card_filter_hasLaw {δ ι Ω : Type*} [Fintype δ] [Finite ι]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N₀ : δ → Ω → ι → ℕ} {P : Measure (ι → ℕ)} (hN₀ : ∀ d, HasLaw (N₀ d) P μ)
    (E : Set (ι → ℕ)) [DecidablePred (· ∈ E)] :
    ∫ ω, ((Finset.univ.filter fun d : δ ↦ N₀ d ω ∈ E).card : ℝ) ∂μ =
      (Fintype.card δ : ℝ) * P.real E := by
  let ind : (ι → ℕ) → ℝ := E.indicator 1
  have hind_meas : Measurable ind := Measurable.of_discrete
  have hcard (ω : Ω) : ((Finset.univ.filter fun d : δ ↦ N₀ d ω ∈ E).card : ℝ) =
      ∑ d : δ, ind (N₀ d ω) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    by_cases h : N₀ d ω ∈ E <;> simp [ind, h]
  have hint (d : δ) : Integrable (fun ω ↦ ind (N₀ d ω)) μ := by
    refine Integrable.of_bound (hind_meas.aestronglyMeasurable.comp_aemeasurable (hN₀ d).1) 1 ?_
    filter_upwards with ω
    by_cases h : N₀ d ω ∈ E <;> simp [ind, h]
  have hterm (d : δ) : ∫ ω, ind (N₀ d ω) ∂μ = P.real E := by
    have hmap := integral_map (hN₀ d).aemeasurable hind_meas.aestronglyMeasurable
    rw [(hN₀ d).map_eq] at hmap
    exact hmap.symm.trans (integral_indicator_one (.of_discrete))
  simp_rw [hcard]
  rw [integral_finsetSum Finset.univ fun d _ ↦ hint d]
  simp [hterm]

/-- Expected gluttonous treatment group size under identically distributed droplets
(`data_throughput/definition.tex:95`, `eq:expected_number_gluttonous_treatments`). -/
theorem integral_card_gluttonousTreatmentDroplets {δ ι Ω : Type*} [Fintype δ] [Fintype ι]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N₀ : δ → Ω → ι → ℕ} {P : Measure (ι → ℕ)} (hN₀ : ∀ d, HasLaw (N₀ d) P μ) (s₁ s₂ : ι) :
    ∫ ω, ((gluttonousTreatmentDroplets (fun d ↦ N₀ d ω) s₁ s₂).card : ℝ) ∂μ =
      (Fintype.card δ : ℝ) * gluttonousTreatmentProb s₁ s₂ P := by
  classical
  have hset : {k : ι → ℕ | 0 < k s₁ ∧ 0 < k s₂} =
      {k | strainSupport k ∈ gluttonousTreatmentSet s₁ s₂} := by
    ext k; simp
  rw [gluttonousTreatmentProb_def, supportGroupProb_def, ← hset]
  exact integral_card_filter_hasLaw hN₀ {k : ι → ℕ | 0 < k s₁ ∧ 0 < k s₂}

/-- Second-moment representation `D * 𝔼[S^{(s₁)}(0) S^{(s₂)}(0)]` of the expected gluttonous
treatment group size (`data_throughput/definition.tex:95`,
`eq:expected_number_gluttonous_treatments`). -/
theorem integral_card_gluttonousTreatmentDroplets_eq_moment {δ ι Ω : Type*} [Fintype δ] [Finite ι]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N₀ : δ → Ω → ι → ℕ} {P : Measure (ι → ℕ)}
    (hN₀ : ∀ d, HasLaw (N₀ d) P μ) (s₁ s₂ : ι) :
    ∫ ω, ((gluttonousTreatmentDroplets (fun d ↦ N₀ d ω) s₁ s₂).card : ℝ) ∂μ =
      (Fintype.card δ : ℝ) * ∫ k, (strainPresence k s₁ : ℝ) * (strainPresence k s₂ : ℝ) ∂P := by
  let _ := Fintype.ofFinite ι
  rw [integral_card_gluttonousTreatmentDroplets hN₀, gluttonousTreatmentProb_def,
    supportGroupProb_def, ← integral_indicator_one (.of_discrete)]
  congr 1; refine integral_congr_ae (ae_of_all P fun k ↦ ?_)
  by_cases h1 : 1 ≤ k s₁ <;> by_cases h2 : 1 ≤ k s₂ <;>
    simp [Set.indicator, mem_gluttonousTreatmentSet, mem_strainSupport, strainPresence_def, h1, h2,
      Nat.pos_iff_ne_zero] <;> omega

/-- Expected gluttonous control group size under identically distributed droplets
(`data_throughput/definition.tex:100`, `eq:expected_number_gluttonous_controls`). -/
theorem integral_card_gluttonousControlDroplets {δ ι Ω : Type*} [Fintype δ] [Fintype ι]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N₀ : δ → Ω → ι → ℕ} {P : Measure (ι → ℕ)} (hN₀ : ∀ d, HasLaw (N₀ d) P μ) (s₁ s₂ : ι) :
    ∫ ω, ((gluttonousControlDroplets (fun d ↦ N₀ d ω) s₁ s₂).card : ℝ) ∂μ =
      (Fintype.card δ : ℝ) * gluttonousControlProb s₁ s₂ P := by
  classical
  have hset : {k : ι → ℕ | 0 < k s₂ ∧ k s₁ = 0} =
      {k | strainSupport k ∈ gluttonousControlSet s₁ s₂} := by
    ext k; simp
  rw [gluttonousControlProb_def, supportGroupProb_def, ← hset]
  exact integral_card_filter_hasLaw hN₀ {k : ι → ℕ | 0 < k s₂ ∧ k s₁ = 0}

/-- Second-moment representation `D * 𝔼[S^{(s₂)}(0) - S^{(s₁)}(0) S^{(s₂)}(0)]` of the expected
gluttonous control group size (`data_throughput/definition.tex:100`,
`eq:expected_number_gluttonous_controls`). -/
theorem integral_card_gluttonousControlDroplets_eq_moment {δ ι Ω : Type*} [Fintype δ] [Finite ι]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N₀ : δ → Ω → ι → ℕ} {P : Measure (ι → ℕ)}
    (hN₀ : ∀ d, HasLaw (N₀ d) P μ) (s₁ s₂ : ι) :
    ∫ ω, ((gluttonousControlDroplets (fun d ↦ N₀ d ω) s₁ s₂).card : ℝ) ∂μ =
      (Fintype.card δ : ℝ) *
        ∫ k, ((strainPresence k s₂ : ℝ) -
          (strainPresence k s₁ : ℝ) * (strainPresence k s₂ : ℝ)) ∂P := by
  let _ := Fintype.ofFinite ι
  rw [integral_card_gluttonousControlDroplets hN₀, gluttonousControlProb_def,
    supportGroupProb_def, ← integral_indicator_one (.of_discrete)]
  congr 1; refine integral_congr_ae (ae_of_all P fun k ↦ ?_)
  by_cases h1 : 1 ≤ k s₁ <;> by_cases h2 : 1 ≤ k s₂ <;>
    simp [Set.indicator, mem_gluttonousControlSet, mem_strainSupport, strainPresence_def, h1, h2,
      Nat.pos_iff_ne_zero] <;> omega

/-- Expected picky treatment group size under identically distributed droplets
(`data_throughput/definition.tex:155`, `eq:expected_number_picky_treatments`). -/
theorem integral_card_pickyTreatmentDroplets {δ ι Ω : Type*} [Fintype δ] [Fintype ι]
    [DecidableEq ι] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N₀ : δ → Ω → ι → ℕ} {P : Measure (ι → ℕ)} (hN₀ : ∀ d, HasLaw (N₀ d) P μ) (s₁ s₂ : ι) :
    ∫ ω, ((pickyTreatmentDroplets (fun d ↦ N₀ d ω) s₁ s₂).card : ℝ) ∂μ =
      (Fintype.card δ : ℝ) * pickyTreatmentProb s₁ s₂ P := by
  simp_rw [pickyTreatmentDroplets_def, pickyTreatmentProb_def, supportGroupProb_def,
    mem_pickyTreatmentSet]
  exact integral_card_filter_hasLaw hN₀ {k : ι → ℕ | strainSupport k = {s₁, s₂}}

/-- Expected picky control group size under identically distributed droplets
(`data_throughput/definition.tex:160`, `eq:expected_number_picky_controls`). -/
theorem integral_card_pickyControlDroplets {δ ι Ω : Type*} [Fintype δ] [Fintype ι]
    [DecidableEq ι] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N₀ : δ → Ω → ι → ℕ} {P : Measure (ι → ℕ)} (hN₀ : ∀ d, HasLaw (N₀ d) P μ) (s₂ : ι) :
    ∫ ω, ((pickyControlDroplets (fun d ↦ N₀ d ω) s₂).card : ℝ) ∂μ =
      (Fintype.card δ : ℝ) * pickyControlProb s₂ P := by
  simp_rw [pickyControlDroplets_def, pickyControlProb_def, supportGroupProb_def,
    mem_pickyControlSet]
  exact integral_card_filter_hasLaw hN₀ {k : ι → ℕ | strainSupport k = {s₂}}

/-- Expected number of droplets with exactly `n` present strains
(`data_throughput/methods.tex:33`, `eq:strain_count_strata_general`). -/
theorem integral_card_strainCountStrata {δ ι Ω : Type*} [Fintype δ] [Fintype ι]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N₀ : δ → Ω → ι → ℕ} {P : Measure (ι → ℕ)} (hN₀ : ∀ d, HasLaw (N₀ d) P μ) (n : ℕ) :
    ∫ ω, ((strainCountStrata (fun d ↦ N₀ d ω) n).card : ℝ) ∂μ =
      (Fintype.card δ : ℝ) * P.real {k | strainRichness k = n} :=
  integral_card_filter_hasLaw hN₀ {k | strainRichness k = n}

end ExpectedDropletThroughput

section StrainCountStrataProbs

variable {ι : Type*} [Fintype ι]

/-- Decomposition of `P(strainRichness k = n)` over `n`-element strain subsets
(`data_throughput/methods.tex:39`, `eq:strain_count_strata_general`). -/
theorem measureReal_strainRichness_eq_sum_powersetCard (P : Measure (ι → ℕ)) [IsFiniteMeasure P]
    (n : ℕ) :
    P.real {k | strainRichness k = n} =
      ∑ A ∈ Finset.powersetCard n (Finset.univ : Finset ι), P.real {k | strainSupport k = A} := by
  classical
  have hpart : {k : ι → ℕ | strainRichness k = n} =
      ⋃ A ∈ Finset.powersetCard n (Finset.univ : Finset ι), {k | strainSupport k = A} := by
    ext k
    simp [strainRichness_eq_card_strainSupport, Finset.mem_powersetCard]
  rw [hpart, measureReal_biUnion_finset]
  · intro A _ B _ hAB
    exact Set.disjoint_left.mpr fun k hkA hkB ↦ hAB (hkA.symm.trans hkB)
  · intro _ _; exact .of_discrete

private lemma hPoMuMeasure_real_strainSupport_eq (lam : ℝ≥0) (f : StdSimplex ℝ≥0 ι)
    (A : Finset ι) :
    (hPoMuMeasure lam f).real {k | strainSupport k = A} =
      Real.exp (-(1 - ∑ s ∈ A, (f.weights s : ℝ)) * (lam : ℝ)) *
        ∏ s ∈ A, (1 - Real.exp (-(f.weights s : ℝ) * (lam : ℝ))) := by
  classical
  have hset : {k : ι → ℕ | strainSupport k = A} =
      Set.univ.pi (fun s ↦ if s ∈ A then {m : ℕ | 0 < m} else {0}) := by
    ext k
    simp only [Set.mem_ofPred_eq, Finset.ext_iff, mem_strainSupport, Set.mem_pi, Set.mem_univ,
      forall_const]
    exact forall_congr' fun s ↦ by split_ifs with hs <;> simp [hs, Nat.pos_iff_ne_zero]
  have hpos (r : ℝ≥0) : (poissonMeasure r).real {m : ℕ | 0 < m} = 1 - Real.exp (-(r : ℝ)) := by
    have hc : ({0} : Set ℕ)ᶜ = {m : ℕ | 0 < m} := by ext m; simp [Nat.pos_iff_ne_zero]
    rw [← hc, measureReal_compl (.of_discrete), probReal_univ, poissonMeasure_real_singleton]
    simp
  rw [hPoMuMeasure_eq_hPoMuIndepMeasure, hPoMuIndepMeasure_def, hset, measureReal_def,
    Measure.pi_pi, ENNReal.toReal_prod]
  change (∏ s : ι, (poissonMeasure (lam * f.weights s)).real
      (if s ∈ A then {m : ℕ | 0 < m} else {0})) = _
  rw [← Finset.prod_mul_prod_compl A]
  have h1 : (∏ s ∈ A, (poissonMeasure (lam * f.weights s)).real
      (if s ∈ A then {m : ℕ | 0 < m} else {0})) =
      ∏ s ∈ A, (1 - Real.exp (-(f.weights s : ℝ) * (lam : ℝ))) :=
    Finset.prod_congr rfl fun s hs ↦ by
      rw [ite_eq_left hs, hpos]
      simp [NNReal.coe_mul, mul_comm (lam : ℝ)]
  have h2 : (∏ s ∈ Aᶜ, (poissonMeasure (lam * f.weights s)).real
      (if s ∈ A then {m : ℕ | 0 < m} else {0})) =
      Real.exp (-(1 - ∑ s ∈ A, (f.weights s : ℝ)) * (lam : ℝ)) := by
    have hcongr : (∏ s ∈ Aᶜ, (poissonMeasure (lam * f.weights s)).real
        (if s ∈ A then {m : ℕ | 0 < m} else {0})) =
        ∏ s ∈ Aᶜ, Real.exp (-((f.weights s : ℝ) * (lam : ℝ))) :=
      Finset.prod_congr rfl fun s hs ↦ by
        have hs' : s ∉ A := Finset.mem_compl.mp hs
        rw [ite_eq_right hs', poissonMeasure_real_singleton]
        simp [NNReal.coe_mul, mul_comm (lam : ℝ)]
    have hsum1 : ∑ s : ι, (f.weights s : ℝ) = 1 := by exact_mod_cast f.total_of_fintype
    have hcompl : ∑ s ∈ Aᶜ, (f.weights s : ℝ) = 1 - ∑ s ∈ A, (f.weights s : ℝ) := by
      linarith [Finset.sum_add_sum_compl A (fun s ↦ (f.weights s : ℝ))]
    rw [hcongr, ← Real.exp_sum]
    congr 1
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul, hcompl, neg_mul]
  rw [h1, h2, mul_comm]

/-- Closed-form `hPoMu` probability of observing exactly `n` present strains
(`data_throughput/methods.tex:49`, `eq:strain_count_strata_hPoMu`). -/
theorem hPoMuMeasure_real_strainRichness_eq (lam : ℝ≥0) (f : StdSimplex ℝ≥0 ι) (n : ℕ) :
    (hPoMuMeasure lam f).real {k | strainRichness k = n} =
      ∑ A ∈ Finset.powersetCard n (Finset.univ : Finset ι),
        Real.exp (-(1 - ∑ s ∈ A, (f.weights s : ℝ)) * (lam : ℝ)) *
          ∏ s ∈ A, (1 - Real.exp (-(f.weights s : ℝ) * (lam : ℝ))) := by
  let _ := isProbabilityMeasure_hPoMuMeasure lam f
  rw [measureReal_strainRichness_eq_sum_powersetCard]
  exact Finset.sum_congr rfl fun A _ ↦ hPoMuMeasure_real_strainSupport_eq lam f A

end StrainCountStrataProbs

/-! ### 2. Pearson Categorical Divergence, Global Picky GoF, and Pairwise Gluttonous GoF -/

section PearsonDivergence

/-- Pearson categorical (`χ²`) divergence `∑ i, (v i - w i) ^ 2 / w i` of `v` relative to `w`
(`data_throughput/divergence.tex:6`, `eq:pearson_divergence_definition`). -/
def pearsonCatDiv {α : Type*} [Fintype α] (v w : α → ℝ) : ℝ :=
  ∑ i, (v i - w i) ^ 2 / w i

theorem pearsonCatDiv_def {α : Type*} [Fintype α] (v w : α → ℝ) :
    pearsonCatDiv v w = ∑ i, (v i - w i) ^ 2 / w i :=
  (rfl)

@[simp, grind =]
theorem pearsonCatDiv_self {α : Type*} [Fintype α] (v : α → ℝ) : pearsonCatDiv v v = 0 := by
  simp [pearsonCatDiv_def]

/-- Non-negativity of `pearsonCatDiv v w` when `w` has non-negative entries. -/
theorem pearsonCatDiv_nonneg {α : Type*} [Fintype α] {v w : α → ℝ} (hw : ∀ i, 0 ≤ w i) :
    0 ≤ pearsonCatDiv v w :=
  Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (hw i)

/-- Identity of indiscernibles for `pearsonCatDiv` on strictly positive reference weights `w`
(`data_throughput/divergence.tex:6`). -/
theorem pearsonCatDiv_eq_zero_iff {α : Type*} [Fintype α] {v w : α → ℝ} (hw : ∀ i, 0 < w i) :
    pearsonCatDiv v w = 0 ↔ v = w := by
  rw [pearsonCatDiv_def, Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ ↦ div_nonneg (sq_nonneg _) (hw i).le)]
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h i _ ↦ by simp [h]⟩
  have hi := div_eq_zero_iff.mp (h i (Finset.mem_univ i))
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hi.resolve_right (hw i).ne'))

/-- On any finite measurable space with singleton measurability, `InformationTheory.chiSqDiv μ ν`
equals `ENNReal.ofReal (pearsonCatDiv (fun i ↦ μ.real {i}) (fun i ↦ ν.real {i}))` whenever every
singleton has strictly positive `ν`-mass. -/
theorem chiSqDiv_eq_ofReal_pearsonCatDiv {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ ν : Measure α) [IsFiniteMeasure ν]
    (hν : ∀ i, 0 < ν.real {i}) :
    chiSqDiv μ ν =
      ENNReal.ofReal (pearsonCatDiv (fun i ↦ μ.real {i}) (fun i ↦ ν.real {i})) := by
  have hν_ne (i : α) : ν {i} ≠ 0 := fun h0 ↦ by
    have hi := hν i
    simp [measureReal_def, h0] at hi
  rw [chiSqDiv_of_ac (TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero hν_ne),
    lintegral_fintype, pearsonCatDiv_def,
    ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ div_nonneg (sq_nonneg _) (hν i).le)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have htop : ν {i} ≠ ⊤ := measure_ne_top ν {i}
  rw [Measure.rnDeriv_eq_measure_singleton_div (hν_ne i) htop, ENNReal.toReal_div,
    ← measureReal_def, ← measureReal_def, ← ENNReal.ofReal_toReal htop, ← measureReal_def,
    ← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  have hpos := (hν i).ne'
  field_simp [hpos]

/-- Exact real-valued agreement between `(InformationTheory.chiSqDiv μ ν).toReal` and
`pearsonCatDiv` on finite/probability measures with strictly positive reference weights. -/
theorem toReal_chiSqDiv_eq_pearsonCatDiv {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ ν : Measure α) [IsFiniteMeasure ν]
    (hν : ∀ i, 0 < ν.real {i}) :
    (chiSqDiv μ ν).toReal = pearsonCatDiv (fun i ↦ μ.real {i}) (fun i ↦ ν.real {i}) := by
  rw [chiSqDiv_eq_ofReal_pearsonCatDiv μ ν hν,
    ENNReal.toReal_ofReal (pearsonCatDiv_nonneg fun i ↦ (hν i).le)]

end PearsonDivergence

section GlobalPickyGoF

/-- Mutually exclusive strain-support categories for the global picky goodness-of-fit test
(`data_throughput/global.tex:15–21`, `eq:global_num_categories`). -/
inductive GlobalPickyCat (ι : Type*) [Fintype ι] : Type _
  | empty : GlobalPickyCat ι
  | single (s : ι) : GlobalPickyCat ι
  | pair (A : {A : Finset ι // A ∈ Finset.powersetCard 2 (Finset.univ : Finset ι)}) :
      GlobalPickyCat ι
  | threePlus : GlobalPickyCat ι

/-- Symmetric two-strain picky probability formula `p_global^{(s₁, s₂)}` under `hPoMu`
(`data_throughput/global.tex:45–53`, `eq:global_test_probs`). -/
def globalPickyPairProb {ι : Type*} (lam : ℝ≥0) (f : StdSimplex ℝ≥0 ι) (s₁ s₂ : ι) : ℝ :=
  (1 - Real.exp (-(f.weights s₁ : ℝ) * (lam : ℝ))) *
    (1 - Real.exp (-(f.weights s₂ : ℝ) * (lam : ℝ))) *
    Real.exp (-(1 - ((f.weights s₁ : ℝ) + (f.weights s₂ : ℝ))) * (lam : ℝ))

theorem globalPickyPairProb_def {ι : Type*} (lam : ℝ≥0) (f : StdSimplex ℝ≥0 ι) (s₁ s₂ : ι) :
    globalPickyPairProb lam f s₁ s₂ =
      (1 - Real.exp (-(f.weights s₁ : ℝ) * (lam : ℝ))) *
        (1 - Real.exp (-(f.weights s₂ : ℝ) * (lam : ℝ))) *
        Real.exp (-(1 - ((f.weights s₁ : ℝ) + (f.weights s₂ : ℝ))) * (lam : ℝ)) :=
  (rfl)

/-- Swap symmetry `p_global^{(s₁, s₂)} = p_global^{(s₂, s₁)}` (`data_throughput/global.tex:121`,
`eq:comment_global_test`). -/
theorem globalPickyPairProb_comm {ι : Type*} (lam : ℝ≥0) (f : StdSimplex ℝ≥0 ι) (s₁ s₂ : ι) :
    globalPickyPairProb lam f s₁ s₂ = globalPickyPairProb lam f s₂ s₁ := by
  rw [globalPickyPairProb_def, globalPickyPairProb_def,
    add_comm (f.weights s₁ : ℝ) (f.weights s₂ : ℝ)]
  ring

section GlobalPickyFintype

variable {ι : Type*} [Fintype ι]

/-- Canonical equivalence decomposing `GlobalPickyCat ι` into `1 + S + S.choose 2 + 1` summands. -/
def globalPickyCatEquiv :
    ((Unit ⊕ ι) ⊕ ({A : Finset ι // A ∈ Finset.powersetCard 2 (Finset.univ : Finset ι)} ⊕ Unit)) ≃
      GlobalPickyCat ι where
  toFun
    | .inl (.inl ()) => .empty
    | .inl (.inr s) => .single s
    | .inr (.inl A) => .pair A
    | .inr (.inr ()) => .threePlus
  invFun
    | .empty => .inl (.inl ())
    | .single s => .inl (.inr s)
    | .pair A => .inr (.inl A)
    | .threePlus => .inr (.inr ())
  left_inv x := by rcases x with ((⟨⟩ | s) | (A | ⟨⟩)) <;> rfl
  right_inv c := by rcases c with (_ | s | A | _) <;> rfl

/-- Finite-type instance on `GlobalPickyCat ι`. -/
instance instFintypeGlobalPickyCat : Fintype (GlobalPickyCat ι) :=
  Fintype.ofEquiv _ globalPickyCatEquiv

/-- Number of categories `1 + S + S.choose 2 + 1` in the global picky goodness-of-fit test
(`data_throughput/global.tex:17`, `eq:global_num_categories`). -/
theorem card_globalPickyCat :
    Fintype.card (GlobalPickyCat ι) =
      1 + Fintype.card ι + (Fintype.card ι).choose 2 + 1 := by
  rw [← Fintype.card_congr globalPickyCatEquiv]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_univ]
  ring

/-- Swap symmetry of observed picky treatment droplet groups
(`data_throughput/global.tex:125`, `eq:comment_global_test`). -/
theorem pickyTreatmentDroplets_comm {δ : Type*} [Fintype δ] [DecidableEq ι]
    (N₀ : δ → ι → ℕ) (s₁ s₂ : ι) :
    pickyTreatmentDroplets N₀ s₁ s₂ = pickyTreatmentDroplets N₀ s₂ s₁ := by
  ext d; rw [mem_pickyTreatmentDroplets, mem_pickyTreatmentDroplets, Finset.pair_comm]

/-- For distinct strains `s₁ ≠ s₂`, `globalPickyPairProb` equals `pickyTreatmentProb` under
`hPoMuMeasure` (`data_throughput/global.tex:45–53`). -/
theorem globalPickyPairProb_eq_pickyTreatmentProb [DecidableEq ι] {s₁ s₂ : ι} (hne : s₁ ≠ s₂)
    (lam : ℝ≥0) (f : StdSimplex ℝ≥0 ι) :
    globalPickyPairProb lam f s₁ s₂ = pickyTreatmentProb s₁ s₂ (hPoMuMeasure lam f) := by
  rw [pickyTreatmentProb_hPoMuMeasure hne, globalPickyPairProb_def]; ring_nf

/-- Strain-support event in `Set (ι → ℕ)` associated with a global picky category. -/
def globalPickyEvent : GlobalPickyCat ι → Set (ι → ℕ)
  | .empty => {k | strainSupport k = ∅}
  | .single s => {k | strainSupport k = {s}}
  | .pair A => {k | strainSupport k = A.1}
  | .threePlus => {k | 3 ≤ strainRichness k}

theorem globalPickyEvent_def (c : GlobalPickyCat ι) :
    globalPickyEvent c =
      match c with
      | .empty => {k | strainSupport k = ∅}
      | .single s => {k | strainSupport k = {s}}
      | .pair A => {k | strainSupport k = A.1}
      | .threePlus => {k | 3 ≤ strainRichness k} :=
  (rfl)

/-- Null-hypothesis category probability vector `p_global` under `hPoMu(λ, f)`
(`data_throughput/global.tex:29–59`, `eq:global_test_probs`). -/
def globalPickyProbs (lam : ℝ≥0) (f : StdSimplex ℝ≥0 ι) : GlobalPickyCat ι → ℝ
  | .empty => Real.exp (-(lam : ℝ))
  | .single s =>
      (1 - Real.exp (-(f.weights s : ℝ) * (lam : ℝ))) *
        Real.exp (-(1 - (f.weights s : ℝ)) * (lam : ℝ))
  | .pair A =>
      (∏ s ∈ A.1, (1 - Real.exp (-(f.weights s : ℝ) * (lam : ℝ)))) *
        Real.exp (-(1 - ∑ s ∈ A.1, (f.weights s : ℝ)) * (lam : ℝ))
  | .threePlus =>
      1 - Real.exp (-(lam : ℝ)) -
        (∑ s : ι, (1 - Real.exp (-(f.weights s : ℝ) * (lam : ℝ))) *
          Real.exp (-(1 - (f.weights s : ℝ)) * (lam : ℝ))) -
        ∑ A : {A : Finset ι // A ∈ Finset.powersetCard 2 (Finset.univ : Finset ι)},
          (∏ s ∈ A.1, (1 - Real.exp (-(f.weights s : ℝ) * (lam : ℝ)))) *
            Real.exp (-(1 - ∑ s ∈ A.1, (f.weights s : ℝ)) * (lam : ℝ))

theorem globalPickyProbs_def (lam : ℝ≥0) (f : StdSimplex ℝ≥0 ι) (c : GlobalPickyCat ι) :
    globalPickyProbs lam f c =
      match c with
      | .empty => Real.exp (-(lam : ℝ))
      | .single s =>
          (1 - Real.exp (-(f.weights s : ℝ) * (lam : ℝ))) *
            Real.exp (-(1 - (f.weights s : ℝ)) * (lam : ℝ))
      | .pair A =>
          (∏ s ∈ A.1, (1 - Real.exp (-(f.weights s : ℝ) * (lam : ℝ)))) *
            Real.exp (-(1 - ∑ s ∈ A.1, (f.weights s : ℝ)) * (lam : ℝ))
      | .threePlus =>
          1 - Real.exp (-(lam : ℝ)) -
            (∑ s : ι, (1 - Real.exp (-(f.weights s : ℝ) * (lam : ℝ))) *
              Real.exp (-(1 - (f.weights s : ℝ)) * (lam : ℝ))) -
            ∑ A : {A : Finset ι // A ∈ Finset.powersetCard 2 (Finset.univ : Finset ι)},
              (∏ s ∈ A.1, (1 - Real.exp (-(f.weights s : ℝ) * (lam : ℝ)))) *
                Real.exp (-(1 - ∑ s ∈ A.1, (f.weights s : ℝ)) * (lam : ℝ)) :=
  (rfl)

private lemma sum_over_globalPickyCat (g : GlobalPickyCat ι → ℝ) :
    (∑ c : GlobalPickyCat ι, g c) =
      g .empty + (∑ s : ι, g (.single s)) +
        (∑ A : {A : Finset ι // A ∈ Finset.powersetCard 2 (Finset.univ : Finset ι)}, g (.pair A)) +
        g .threePlus := by
  rw [← Equiv.sum_comp globalPickyCatEquiv g]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, globalPickyCatEquiv, Equiv.coe_fn_mk]
  ring

/-- The global picky category probabilities sum to `1` (`data_throughput/global.tex:55–58`). -/
theorem sum_globalPickyProbs (lam : ℝ≥0) (f : StdSimplex ℝ≥0 ι) :
    ∑ c : GlobalPickyCat ι, globalPickyProbs lam f c = 1 := by
  rw [sum_over_globalPickyCat]
  simp only [globalPickyProbs_def]
  ring

/-- Every global picky category probability equals the exact `hPoMuMeasure` probability of its
category event (`data_throughput/global.tex:29–59`, `eq:global_test_probs`). -/
theorem globalPickyProbs_eq_hPoMuMeasure (lam : ℝ≥0) (f : StdSimplex ℝ≥0 ι)
    (c : GlobalPickyCat ι) :
    globalPickyProbs lam f c = (hPoMuMeasure lam f).real (globalPickyEvent c) := by
  let P := hPoMuMeasure lam f
  let _ := isProbabilityMeasure_hPoMuMeasure lam f
  have h0 : P.real {k | strainSupport k = ∅} = Real.exp (-(lam : ℝ)) := by
    simpa using hPoMuMeasure_real_strainSupport_eq lam f ∅
  have h1 (s : ι) : P.real {k | strainSupport k = {s}} = globalPickyProbs lam f (.single s) := by
    simpa [globalPickyProbs_def, mul_comm] using hPoMuMeasure_real_strainSupport_eq lam f {s}
  have h2 (A : {A : Finset ι // A ∈ Finset.powersetCard 2 (Finset.univ : Finset ι)}) :
      P.real {k | strainSupport k = A.1} = globalPickyProbs lam f (.pair A) := by
    simpa [globalPickyProbs_def, mul_comm] using hPoMuMeasure_real_strainSupport_eq lam f A.1
  rcases c with (_ | s | A | _)
  · exact h0.symm
  · exact (h1 s).symm
  · exact (h2 A).symm
  · simp only [globalPickyEvent_def, globalPickyProbs_def]
    have hcompl : {k : ι → ℕ | 3 ≤ strainRichness k} =
        ({k | strainRichness k = 0} ∪ {k | strainRichness k = 1} ∪
          {k | strainRichness k = 2})ᶜ := by
      ext k; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_union]; omega
    have hd01 : Disjoint {k : ι → ℕ | strainRichness k = 0} {k | strainRichness k = 1} := by
      rw [Set.disjoint_left]; intro k a b; simp only [Set.mem_ofPred_eq] at a b; omega
    have hd012 : Disjoint ({k : ι → ℕ | strainRichness k = 0} ∪ {k | strainRichness k = 1})
        {k | strainRichness k = 2} := by
      rw [Set.disjoint_left]; intro k h b
      simp only [Set.mem_union, Set.mem_ofPred_eq] at h b
      rcases h with a | a <;> omega
    rw [hcompl, measureReal_compl (.of_discrete), probReal_univ,
      measureReal_union hd012 (.of_discrete), measureReal_union hd01 (.of_discrete)]
    have hr0 : P.real {k | strainRichness k = 0} = Real.exp (-(lam : ℝ)) := by
      rw [measureReal_strainRichness_eq_sum_powersetCard, Finset.powersetCard_zero,
        Finset.sum_singleton, h0]
    have hr1 : P.real {k | strainRichness k = 1} =
        ∑ s : ι, globalPickyProbs lam f (.single s) := by
      rw [measureReal_strainRichness_eq_sum_powersetCard, Finset.powersetCard_one,
        Finset.sum_map]
      exact Finset.sum_congr rfl fun s _ ↦ h1 s
    have hr2 : P.real {k | strainRichness k = 2} =
        ∑ A : {A : Finset ι // A ∈ Finset.powersetCard 2 (Finset.univ : Finset ι)},
          globalPickyProbs lam f (.pair A) := by
      rw [measureReal_strainRichness_eq_sum_powersetCard, ← Finset.sum_coe_sort]
      exact Finset.sum_congr rfl fun A _ ↦ h2 A
    rw [hr0, hr1, hr2]
    simp only [globalPickyProbs_def]
    ring

/-- All global picky category probabilities are non-negative
(`data_throughput/global.tex:29–59`). -/
theorem globalPickyProbs_nonneg (lam : ℝ≥0) (f : StdSimplex ℝ≥0 ι) (c : GlobalPickyCat ι) :
    0 ≤ globalPickyProbs lam f c := by
  rw [globalPickyProbs_eq_hPoMuMeasure]
  exact measureReal_nonneg

/-- Observed global picky category counts across a finite droplet batch `N₀ : δ → ι → ℕ`
(`data_throughput/global.tex:92–114`, `eq:global_test_observed`). -/
def globalPickyObserved {δ : Type*} [Fintype δ] [DecidableEq ι] (N₀ : δ → ι → ℕ) :
    GlobalPickyCat ι → ℕ
  | .empty => (Finset.univ.filter fun d ↦ strainSupport (N₀ d) = ∅).card
  | .single s => (pickyControlDroplets N₀ s).card
  | .pair A => (Finset.univ.filter fun d ↦ strainSupport (N₀ d) = A.1).card
  | .threePlus => (Finset.univ.filter fun d ↦ 3 ≤ strainRichness (N₀ d)).card

theorem globalPickyObserved_def {δ : Type*} [Fintype δ] [DecidableEq ι] (N₀ : δ → ι → ℕ)
    (c : GlobalPickyCat ι) :
    globalPickyObserved N₀ c =
      match c with
      | .empty => (Finset.univ.filter fun d ↦ strainSupport (N₀ d) = ∅).card
      | .single s => (pickyControlDroplets N₀ s).card
      | .pair A => (Finset.univ.filter fun d ↦ strainSupport (N₀ d) = A.1).card
      | .threePlus => (Finset.univ.filter fun d ↦ 3 ≤ strainRichness (N₀ d)).card :=
  (rfl)

/-- Observed global picky counts partition the droplet batch of size `Fintype.card δ`
(`data_throughput/global.tex:111–113`, `eq:global_test_observed`). -/
theorem sum_globalPickyObserved {δ : Type*} [Fintype δ] [DecidableEq ι] (N₀ : δ → ι → ℕ) :
    (∑ c : GlobalPickyCat ι, (globalPickyObserved N₀ c : ℝ)) = (Fintype.card δ : ℝ) := by
  let Pairs := {A : Finset ι // A ∈ Finset.powersetCard 2 (Finset.univ : Finset ι)}
  rw [sum_over_globalPickyCat]
  have classify (d : δ) :
      (if strainSupport (N₀ d) = ∅ then (1 : ℝ) else 0) +
        (∑ s : ι, if strainSupport (N₀ d) = {s} then (1 : ℝ) else 0) +
        (∑ A : Pairs, if strainSupport (N₀ d) = A.1 then (1 : ℝ) else 0) +
        (if 3 ≤ strainRichness (N₀ d) then (1 : ℝ) else 0) = 1 := by
    set S := strainSupport (N₀ d)
    have hrich : strainRichness (N₀ d) = S.card := strainRichness_eq_card_strainSupport (N₀ d)
    rcases (by omega : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 ∨ 3 ≤ S.card) with h0 | h1 | h2 | h3
    · have hSe : S = ∅ := Finset.card_eq_zero.mp h0
      have hs : (∑ s : ι, if S = {s} then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun s _ ↦ ite_eq_right fun h ↦ by simp [hSe] at h
      have hp : (∑ A : Pairs, if S = A.1 then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun A _ ↦ ite_eq_right fun h ↦ by
          have hc := (Finset.mem_powersetCard.mp A.2).2; rw [← h, h0] at hc; omega
      have h3f : ¬ 3 ≤ strainRichness (N₀ d) := by rw [hrich, h0]; omega
      rw [ite_eq_left hSe, hs, hp, ite_eq_right h3f]; ring
    · obtain ⟨s₀, hs₀⟩ := Finset.card_eq_one.mp h1
      have hSe : ¬ S = ∅ := by rw [hs₀]; exact Finset.singleton_ne_empty s₀
      have hs : (∑ s : ι, if S = {s} then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single s₀]
        · exact ite_eq_left hs₀
        · intro s _ hsne
          exact ite_eq_right fun h ↦ hsne (Finset.singleton_injective (h.symm.trans hs₀))
        · intro hmem; exact absurd (Finset.mem_univ s₀) hmem
      have hp : (∑ A : Pairs, if S = A.1 then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun A _ ↦ ite_eq_right fun h ↦ by
          have hc := (Finset.mem_powersetCard.mp A.2).2; rw [← h, h1] at hc; omega
      have h3f : ¬ 3 ≤ strainRichness (N₀ d) := by rw [hrich, h1]; omega
      rw [ite_eq_right hSe, hs, hp, ite_eq_right h3f]; ring
    · have hA_mem : S ∈ Finset.powersetCard 2 (Finset.univ : Finset ι) :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, h2⟩
      have hSe : ¬ S = ∅ := fun h ↦ by simp [h] at h2
      have hs : (∑ s : ι, if S = {s} then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun s _ ↦ ite_eq_right fun h ↦ by simp [h] at h2
      have hp : (∑ A : Pairs, if S = A.1 then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single (⟨S, hA_mem⟩ : Pairs)]
        · exact ite_eq_left rfl
        · intro A _ hne; exact ite_eq_right fun h ↦ hne (Subtype.ext h.symm)
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have h3f : ¬ 3 ≤ strainRichness (N₀ d) := by rw [hrich, h2]; omega
      rw [ite_eq_right hSe, hs, hp, ite_eq_right h3f]; ring
    · have hSe : ¬ S = ∅ := fun h ↦ by simp [h] at h3
      have hs : (∑ s : ι, if S = {s} then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun s _ ↦ ite_eq_right fun h ↦ by simp [h] at h3
      have hp : (∑ A : Pairs, if S = A.1 then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun A _ ↦ ite_eq_right fun h ↦ by
          have hc := (Finset.mem_powersetCard.mp A.2).2; rw [← h] at hc; omega
      have h3t : 3 ≤ strainRichness (N₀ d) := by rwa [hrich]
      rw [ite_eq_right hSe, hs, hp, ite_eq_left h3t]; ring
  have hcard_eq (p : δ → Prop) [DecidablePred p] :
      ((Finset.univ.filter p).card : ℝ) = ∑ d : δ, if p d then (1 : ℝ) else 0 := by
    rw [Finset.card_filter, Nat.cast_sum]; simp
  simp only [globalPickyObserved_def, pickyControlDroplets_def, hcard_eq]
  have hcomm1 : (∑ s : ι, ∑ d : δ, if strainSupport (N₀ d) = {s} then (1 : ℝ) else 0) =
      ∑ d : δ, ∑ s : ι, if strainSupport (N₀ d) = {s} then (1 : ℝ) else 0 := Finset.sum_comm
  have hcomm2 : (∑ A : Pairs, ∑ d : δ, if strainSupport (N₀ d) = A.1 then (1 : ℝ) else 0) =
      ∑ d : δ, ∑ A : Pairs, if strainSupport (N₀ d) = A.1 then (1 : ℝ) else 0 := Finset.sum_comm
  rw [hcomm1, hcomm2]
  calc _ = ∑ d : δ,
      ((if strainSupport (N₀ d) = ∅ then (1 : ℝ) else 0) +
        (∑ s : ι, if strainSupport (N₀ d) = {s} then (1 : ℝ) else 0) +
        (∑ A : Pairs, if strainSupport (N₀ d) = A.1 then (1 : ℝ) else 0) +
        (if 3 ≤ strainRichness (N₀ d) then (1 : ℝ) else 0)) := by
          simp only [Finset.sum_add_distrib]
    _ = ∑ _d : δ, (1 : ℝ) := Finset.sum_congr rfl fun d _ ↦ classify d
    _ = (Fintype.card δ : ℝ) := by simp

end GlobalPickyFintype

end GlobalPickyGoF

section PairwiseGluttonousGoF

/-- Four-category probability vector `p_{i, j}^{(s₁, s₂)}` on `Fin 2 × Fin 2` for the pairwise
gluttonous goodness-of-fit test (`data_throughput/pairwise.tex:18–50`,
`eq:unconditional_prob_defns`). -/
def pairwiseGluttonousProbs {ι : Type*} (lam : ℝ≥0) (f : StdSimplex ℝ≥0 ι) (s₁ s₂ : ι)
    (c : Fin 2 × Fin 2) : ℝ :=
  (if c.1 = 0 then Real.exp (-(f.weights s₁ : ℝ) * (lam : ℝ))
    else 1 - Real.exp (-(f.weights s₁ : ℝ) * (lam : ℝ))) *
  (if c.2 = 0 then Real.exp (-(f.weights s₂ : ℝ) * (lam : ℝ))
    else 1 - Real.exp (-(f.weights s₂ : ℝ) * (lam : ℝ)))

theorem pairwiseGluttonousProbs_def {ι : Type*} (lam : ℝ≥0) (f : StdSimplex ℝ≥0 ι) (s₁ s₂ : ι)
    (c : Fin 2 × Fin 2) :
    pairwiseGluttonousProbs lam f s₁ s₂ c =
      (if c.1 = 0 then Real.exp (-(f.weights s₁ : ℝ) * (lam : ℝ))
        else 1 - Real.exp (-(f.weights s₁ : ℝ) * (lam : ℝ))) *
      (if c.2 = 0 then Real.exp (-(f.weights s₂ : ℝ) * (lam : ℝ))
        else 1 - Real.exp (-(f.weights s₂ : ℝ) * (lam : ℝ))) :=
  (rfl)

/-- Non-negativity of all four pairwise gluttonous probabilities. -/
theorem pairwiseGluttonousProbs_nonneg {ι : Type*} (lam : ℝ≥0) (f : StdSimplex ℝ≥0 ι) (s₁ s₂ : ι)
    (c : Fin 2 × Fin 2) : 0 ≤ pairwiseGluttonousProbs lam f s₁ s₂ c := by
  rw [pairwiseGluttonousProbs_def]
  have h1 : Real.exp (-(f.weights s₁ : ℝ) * (lam : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [NNReal.coe_nonneg (f.weights s₁), NNReal.coe_nonneg lam])
  have h2 : Real.exp (-(f.weights s₂ : ℝ) * (lam : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [NNReal.coe_nonneg (f.weights s₂), NNReal.coe_nonneg lam])
  refine mul_nonneg ?_ ?_
  · split_ifs <;> linarith [Real.exp_pos (-(f.weights s₁ : ℝ) * (lam : ℝ))]
  · split_ifs <;> linarith [Real.exp_pos (-(f.weights s₂ : ℝ) * (lam : ℝ))]

/-- The four pairwise gluttonous probabilities sum to `1` (`data_throughput/pairwise.tex:18–50`). -/
theorem sum_pairwiseGluttonousProbs {ι : Type*} (lam : ℝ≥0) (f : StdSimplex ℝ≥0 ι) (s₁ s₂ : ι) :
    ∑ c : Fin 2 × Fin 2, pairwiseGluttonousProbs lam f s₁ s₂ c = 1 := by
  simp only [pairwiseGluttonousProbs_def, Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num
  ring

/-- For distinct strains `s₁ ≠ s₂`, `pairwiseGluttonousProbs` equals the joint binary-presence
probability under `hPoMuMeasure lam f` (`data_throughput/pairwise.tex:18–50`,
`eq:unconditional_prob_defns`). -/
theorem pairwiseGluttonousProbs_eq_hPoMuMeasure {ι : Type*} [Fintype ι] {s₁ s₂ : ι}
    (hne : s₁ ≠ s₂) (lam : ℝ≥0) (f : StdSimplex ℝ≥0 ι) (c : Fin 2 × Fin 2) :
    pairwiseGluttonousProbs lam f s₁ s₂ c =
      (hPoMuMeasure lam f).real
        {k | strainPresence k s₁ = c.1.val ∧ strainPresence k s₂ = c.2.val} := by
  classical
  let bSet : Fin 2 → Set ℕ := fun b ↦ if b = 0 then {0} else {m : ℕ | 0 < m}
  have hb_meas (r : ℝ≥0) (b : Fin 2) :
      (poissonMeasure r).real (bSet b) =
        if b = 0 then Real.exp (-(r : ℝ)) else 1 - Real.exp (-(r : ℝ)) := by
    by_cases hb0 : b = 0
    · subst hb0; simp [bSet, poissonMeasure_real_singleton]
    · have hc : ({0} : Set ℕ)ᶜ = {m : ℕ | 0 < m} := by ext m; simp [Nat.pos_iff_ne_zero]
      rw [show bSet b = {m : ℕ | 0 < m} from ite_eq_right hb0, ite_eq_right hb0, ← hc,
        measureReal_compl (.of_discrete), probReal_univ, poissonMeasure_real_singleton]
      simp
  have hset : {k : ι → ℕ | strainPresence k s₁ = c.1.val ∧ strainPresence k s₂ = c.2.val} =
      Set.univ.pi (fun s ↦ if s = s₁ then bSet c.1 else if s = s₂ then bSet c.2 else Set.univ) := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_const]
    have hiff (s : ι) (b : Fin 2) : strainPresence k s = b.val ↔ k s ∈ bSet b := by
      rcases b with ⟨_ | _ | _, hb⟩
      · rcases Nat.eq_zero_or_pos (k s) with hk | hk
        · simp [bSet, strainPresence_def, hk]
        · simp [bSet, strainPresence_def, hk.ne', Nat.succ_le_of_lt hk]
      · have h10 : ¬ ((⟨1, hb⟩ : Fin 2) = 0) := by simp
        rw [show bSet ⟨1, hb⟩ = {m : ℕ | 0 < m} from ite_eq_right h10]
        rcases Nat.eq_zero_or_pos (k s) with hk | hk
        · simp [strainPresence_def, hk]
        · simp [strainPresence_def, hk, Nat.succ_le_of_lt hk]
      · omega
    rw [hiff s₁ c.1, hiff s₂ c.2]
    refine ⟨fun ⟨h1, h2⟩ s ↦ ?_, fun h ↦ ⟨by simpa using h s₁, by simpa [hne.symm] using h s₂⟩⟩
    split_ifs with hs1 hs2
    · exact hs1 ▸ h1
    · exact hs2 ▸ h2
    · trivial
  rw [hPoMuMeasure_eq_hPoMuIndepMeasure, hPoMuIndepMeasure_def, hset, measureReal_def,
    Measure.pi_pi, ENNReal.toReal_prod]
  change _ = ∏ s : ι, (poissonMeasure (lam * f.weights s)).real
    (if s = s₁ then bSet c.1 else if s = s₂ then bSet c.2 else Set.univ)
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₁),
    ← Finset.mul_prod_erase (Finset.univ.erase s₁) _
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ s₂⟩),
    Finset.prod_eq_one fun s hs ↦ by
      simp [(Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1, (Finset.mem_erase.mp hs).1,
        probReal_univ],
    mul_one]
  simp only [↓reduceIte, hne.symm, hb_meas, pairwiseGluttonousProbs_def, NNReal.coe_mul]
  ring_nf

/-- Observed four-category droplet counts `\hat{M}_{i, j}^{(s₁, s₂)}` for the pairwise gluttonous
test (`data_throughput/pairwise.tex:72–98`, `eq:observed_counts_defns`). -/
def pairwiseGluttonousObserved {δ ι : Type*} [Fintype δ] (N₀ : δ → ι → ℕ) (s₁ s₂ : ι)
    (c : Fin 2 × Fin 2) : ℕ :=
  (Finset.univ.filter fun d ↦
    strainPresence (N₀ d) s₁ = c.1.val ∧ strainPresence (N₀ d) s₂ = c.2.val).card

theorem pairwiseGluttonousObserved_def {δ ι : Type*} [Fintype δ] (N₀ : δ → ι → ℕ) (s₁ s₂ : ι)
    (c : Fin 2 × Fin 2) :
    pairwiseGluttonousObserved N₀ s₁ s₂ c =
      (Finset.univ.filter fun d ↦
        strainPresence (N₀ d) s₁ = c.1.val ∧ strainPresence (N₀ d) s₂ = c.2.val).card :=
  (rfl)

/-- Observed pairwise gluttonous counts sum to `Fintype.card δ`. -/
theorem sum_pairwiseGluttonousObserved {δ ι : Type*} [Fintype δ] (N₀ : δ → ι → ℕ) (s₁ s₂ : ι) :
    ∑ c : Fin 2 × Fin 2, pairwiseGluttonousObserved N₀ s₁ s₂ c = Fintype.card δ := by
  simp_rw [pairwiseGluttonousObserved_def, Finset.card_filter]
  rw [Finset.sum_comm]
  have h1 (d : δ) : (∑ c : Fin 2 × Fin 2,
      if strainPresence (N₀ d) s₁ = c.1.val ∧ strainPresence (N₀ d) s₂ = c.2.val then 1 else 0) =
      1 := by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
    rcases Nat.eq_zero_or_pos (N₀ d s₁) with h₁ | h₁ <;>
      rcases Nat.eq_zero_or_pos (N₀ d s₂) with h₂ | h₂ <;>
      simp [strainPresence_def, h₁, h₂, Nat.succ_le_of_lt]
  simp [h1]

/-- Swap symmetry `p_{i, j}^{(s₁, s₂)} = p_{j, i}^{(s₂, s₁)}` (`data_throughput/pairwise.tex:105`,
`eq:pairwise_defns_symmetry`). -/
theorem pairwiseGluttonousProbs_swap {ι : Type*} (lam : ℝ≥0) (f : StdSimplex ℝ≥0 ι) (s₁ s₂ : ι)
    (c : Fin 2 × Fin 2) :
    pairwiseGluttonousProbs lam f s₁ s₂ c = pairwiseGluttonousProbs lam f s₂ s₁ c.swap := by
  simp [pairwiseGluttonousProbs_def, mul_comm]

/-- Swap symmetry `\hat{M}_{i, j}^{(s₁, s₂)} = \hat{M}_{j, i}^{(s₂, s₁)}`
(`data_throughput/pairwise.tex:105`, `eq:pairwise_defns_symmetry`). -/
theorem pairwiseGluttonousObserved_swap {δ ι : Type*} [Fintype δ] (N₀ : δ → ι → ℕ) (s₁ s₂ : ι)
    (c : Fin 2 × Fin 2) :
    pairwiseGluttonousObserved N₀ s₁ s₂ c = pairwiseGluttonousObserved N₀ s₂ s₁ c.swap := by
  simp only [pairwiseGluttonousObserved_def, Prod.fst_swap, Prod.snd_swap]
  congr 1; ext d; simp [and_comm]

/-- Swap invariance of the pairwise gluttonous Pearson divergence under `(s₁, s₂) ↔ (s₂, s₁)`
(`data_throughput/pairwise.tex:120`). -/
theorem pearsonCatDiv_pairwiseGluttonous_swap {δ ι : Type*} [Fintype δ] (N₀ : δ → ι → ℕ)
    (lam : ℝ≥0) (f : StdSimplex ℝ≥0 ι) (s₁ s₂ : ι) (D : ℝ) :
    pearsonCatDiv (fun c ↦ (pairwiseGluttonousObserved N₀ s₁ s₂ c : ℝ) / D)
        (pairwiseGluttonousProbs lam f s₁ s₂) =
      pearsonCatDiv (fun c ↦ (pairwiseGluttonousObserved N₀ s₂ s₁ c : ℝ) / D)
        (pairwiseGluttonousProbs lam f s₂ s₁) := by
  rw [pearsonCatDiv_def, pearsonCatDiv_def, ← Equiv.sum_comp (Equiv.prodComm (Fin 2) (Fin 2))]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  change ((pairwiseGluttonousObserved N₀ s₁ s₂ c.swap : ℝ) / D -
      pairwiseGluttonousProbs lam f s₁ s₂ c.swap) ^ 2 /
      pairwiseGluttonousProbs lam f s₁ s₂ c.swap = _
  rw [← pairwiseGluttonousObserved_swap N₀ s₂ s₁ c, ← pairwiseGluttonousProbs_swap lam f s₂ s₁ c]

/-- Exact `D`-scaling identity relating the Pearson `χ²` count statistic to `D` times the
empirical-frequency Pearson categorical divergence (`data_throughput/pairwise.tex:127–147`). -/
theorem pearsonCatDiv_mul_scaling {α : Type*} [Fintype α] (Mhat p : α → ℝ) {D : ℝ}
    (hD : 0 < D) :
    (∑ c, (Mhat c - D * p c) ^ 2 / (D * p c)) =
      D * pearsonCatDiv (fun c ↦ Mhat c / D) p := by
  rw [pearsonCatDiv_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hp : p c = 0
  · simp [hp]
  · have hDp : D * p c ≠ 0 := mul_ne_zero hD.ne' hp
    field_simp [hD.ne', hp, hDp]

/-- Scaling both arguments of `pearsonCatDiv` by `D⁻¹` scales the sum by `D⁻¹`
(`data_throughput/pairwise.tex:127–147`). -/
theorem pearsonCatDiv_smul_inv_eq {α : Type*} [Fintype α] (Mhat M : α → ℝ) {D : ℝ}
    (hD : D ≠ 0) :
    pearsonCatDiv (D⁻¹ • Mhat) (D⁻¹ • M) =
      D⁻¹ * ∑ c, (Mhat c - M c) ^ 2 / M c := by
  rw [pearsonCatDiv_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases hM : M c = 0
  · simp [hM]
  · field_simp [hD, hM]

/-- **Counterexample to the unscaled equality in `data_throughput/pairwise.tex:125–147`**
(`arXiv:2210.09080v1`): on a genuine two-strain `hPoMu` model (`ι = Fin 2`, `s₁ = 0 ≠ 1 = s₂`,
`lam = 1`, uniform positive frequencies `f = (1/2, 1/2)`) and a `D = 2`-droplet batch
`N₀ : Fin 2 → Fin 2 → ℕ`, the Pearson categorical divergence of `D⁻¹ • M̂` relative to `D⁻¹ • M`
(`eq:unconditional_pearson_divergence_vectors`) strictly differs from
`∑ c, (M̂ c - M c) ^ 2 / M c` (`eq:unconditional_pairwise_pearson_divergence`). -/
theorem pairwise_pearson_divergence_scaling_counterexample :
    ∃ (f : StdSimplex ℝ≥0 (Fin 2)) (N₀ : Fin 2 → Fin 2 → ℕ),
      (∀ s, 0 < f.weights s) ∧
      let D : ℝ := (Fintype.card (Fin 2) : ℝ)
      let p : Fin 2 × Fin 2 → ℝ := pairwiseGluttonousProbs 1 f 0 1
      let Mhat : Fin 2 × Fin 2 → ℝ := fun c ↦ (pairwiseGluttonousObserved N₀ 0 1 c : ℝ)
      let M : Fin 2 × Fin 2 → ℝ := fun c ↦ D * p c
      D = 2 ∧
      pearsonCatDiv (D⁻¹ • Mhat) (D⁻¹ • M) ≠ ∑ c, (Mhat c - M c) ^ 2 / M c := by
  let w : Fin 2 →₀ ℝ≥0 := Finsupp.equivFunOnFinite.symm fun _ ↦ (2⁻¹ : ℝ≥0)
  have hw_apply (i : Fin 2) : w i = (2⁻¹ : ℝ≥0) := by simp [w]
  let f : StdSimplex ℝ≥0 (Fin 2) :=
    ⟨w, fun i ↦ by rw [hw_apply]; norm_num, by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two, hw_apply, hw_apply]; norm_num⟩
  refine ⟨f, fun _ _ ↦ 0, fun i ↦ by change 0 < w i; rw [hw_apply]; norm_num, ?_⟩
  dsimp only
  have hD : (Fintype.card (Fin 2) : ℝ) = 2 := by norm_num
  refine ⟨hD, ?_⟩
  rw [hD, pearsonCatDiv_smul_inv_eq _ _ (by norm_num : (2 : ℝ) ≠ 0)]
  intro heq
  have hsum_zero : (∑ c : Fin 2 × Fin 2,
      ((pairwiseGluttonousObserved (fun _ _ : Fin 2 ↦ 0) (0 : Fin 2) 1 c : ℝ) -
        2 * pairwiseGluttonousProbs 1 f 0 1 c) ^ 2 /
        (2 * pairwiseGluttonousProbs 1 f 0 1 c)) = 0 := by linarith
  have hM_pos (c : Fin 2 × Fin 2) : 0 < 2 * pairwiseGluttonousProbs 1 f 0 1 c := by
    rw [pairwiseGluttonousProbs_def]
    have hexp_lt : Real.exp (-(2⁻¹ : ℝ) * (1 : ℝ)) < 1 :=
      Real.exp_lt_one_iff.mpr (by norm_num)
    have hexp_pos : 0 < Real.exp (-(2⁻¹ : ℝ) * (1 : ℝ)) := Real.exp_pos _
    have hf0 : (f.weights 0 : ℝ) = 2⁻¹ := by change (w 0 : ℝ) = 2⁻¹; rw [hw_apply]; norm_num
    have hf1 : (f.weights 1 : ℝ) = 2⁻¹ := by change (w 1 : ℝ) = 2⁻¹; rw [hw_apply]; norm_num
    rw [hf0, hf1, NNReal.coe_one]
    rcases c with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp <;> nlinarith
  have hdiv0 : pearsonCatDiv
      (fun c ↦ (pairwiseGluttonousObserved (fun _ _ : Fin 2 ↦ 0) (0 : Fin 2) 1 c : ℝ))
      (fun c ↦ 2 * pairwiseGluttonousProbs 1 f 0 1 c) = 0 := hsum_zero
  have hfun := (pearsonCatDiv_eq_zero_iff hM_pos).mp hdiv0
  have h11 := congrFun hfun (1, 1)
  have hobs11 : (pairwiseGluttonousObserved (fun _ _ : Fin 2 ↦ 0) (0 : Fin 2) 1 (1, 1) : ℝ) =
      0 := by simp [pairwiseGluttonousObserved_def, strainPresence_def]
  linarith [hM_pos (1, 1)]

end PairwiseGluttonousGoF

end

end Papers.arxiv_2210_09080

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyu Zheng, Alex Infanger, and
   Peter W. Glynn, "A Short Proof of a Convex Representation for Stationary Distributions of Markov
   Chains with an Application to State Space Truncation", arXiv:2208.03446v1 (2022-08-06),
   https://arxiv.org/abs/2208.03446. Original paper copyright (c) 2022 Zeyu Zheng, Alex Infanger,
   and Peter W. Glynn, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2208_03446.ConvexRep
public import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Truncation Expectation and Total Variation Bounds via Normalized Neumann Mixtures

This module formalizes the reward expectation bounds, total variation mixture bounds, and
optimality results from Section 3 of Zeyu Zheng, Alex Infanger, and Peter W. Glynn,
*"A Short Proof of a Convex Representation for Stationary Distributions of Markov Chains with an
Application to State Space Truncation"* (`arXiv:2208.03446v1`).

## Main declarations

* `Papers.«arxiv-2208.03446».tvHalfDist`: the total variation distance `(1 / 2) * tvDist μ ν`
  normalized to `[0, 1]` for probability measures, together with `tvHalfDist_def`,
  `tvHalfDist_nonneg`, `tvHalfDist_self`, `tvHalfDist_comm`, `tvHalfDist_triangle`,
  `tvHalfDist_le_one`, `abs_measureReal_sub_le_tvHalfDist`, `tvHalfDist_le_iff`, and
  `tvHalfDist_eq_sSup_abs`.
* `Papers.«arxiv-2208.03446».iInf_lintegral_le_lintegral_comp`,
  `Papers.«arxiv-2208.03446».lintegral_comp_le_iSup_lintegral`,
  `Papers.«arxiv-2208.03446».iInf_lintegral_normalizedNeumannKernel_le_of_mem`,
  `Papers.«arxiv-2208.03446».lintegral_le_iSup_normalizedNeumannKernel_of_mem`,
  `Papers.«arxiv-2208.03446».neumannMixture_dirac`,
  `Papers.«arxiv-2208.03446».normalizedNeumannKernel_mem_dominatedInvariantMeasures`,
  `Papers.«arxiv-2208.03446».iInf_lintegral_dominatedInvariantMeasures_eq`, and
  `Papers.«arxiv-2208.03446».iSup_lintegral_dominatedInvariantMeasures_eq`: `ℝ≥0∞`-valued
  reward expectation bounds and sharpness over `dominatedInvariantMeasures G`.
* `Papers.«arxiv-2208.03446».integrable_comp_of_integrable_of_bddAbove`,
  `Papers.«arxiv-2208.03446».sInf_integral_le_integral_comp_of_integrable`,
  `Papers.«arxiv-2208.03446».integral_comp_le_sSup_integral_of_integrable`,
  `Papers.«arxiv-2208.03446».sInf_integral_normalizedNeumannKernel_le_of_mem_of_integrable`,
  `Papers.«arxiv-2208.03446».sInf_integral_normalizedNeumannKernel_le_of_mem_of_bddAbove`,
  `Papers.«arxiv-2208.03446».integral_le_sSup_normalizedNeumannKernel_of_mem_of_integrable`,
  `Papers.«arxiv-2208.03446».sInf_integral_dominatedInvariantMeasures_eq_of_integrable`,
  `Papers.«arxiv-2208.03446».sSup_integral_dominatedInvariantMeasures_eq_of_integrable`,
  `Papers.«arxiv-2208.03446».sInf_integral_le_integral_comp`,
  `Papers.«arxiv-2208.03446».integral_comp_le_sSup_integral`,
  `Papers.«arxiv-2208.03446».sInf_integral_normalizedNeumannKernel_le_of_mem`,
  `Papers.«arxiv-2208.03446».integral_le_sSup_normalizedNeumannKernel_of_mem`,
  `Papers.«arxiv-2208.03446».sInf_integral_dominatedInvariantMeasures_eq`, and
  `Papers.«arxiv-2208.03446».sSup_integral_dominatedInvariantMeasures_eq`: real-valued reward
  expectation bounds and sharpness for nonnegative integrable and bounded measurable functions.
* `Papers.«arxiv-2208.03446».tvHalfDist_comp_le_sSup`,
  `Papers.«arxiv-2208.03446».tvDist_comp_le_sSup`,
  `Papers.«arxiv-2208.03446».sSup_tvHalfDist_comp_eq`,
  `Papers.«arxiv-2208.03446».sSup_tvDist_comp_eq`,
  `Papers.«arxiv-2208.03446».tvHalfDist_neumannMixture_le`,
  `Papers.«arxiv-2208.03446».tvDist_neumannMixture_le`,
  `Papers.«arxiv-2208.03446».sSup_tvHalfDist_neumannMixture_eq`,
  `Papers.«arxiv-2208.03446».sSup_tvDist_neumannMixture_eq`,
  `Papers.«arxiv-2208.03446».tvHalfDist_neumannMixtureProb_le_of_mem`, and
  `Papers.«arxiv-2208.03446».tvDist_neumannMixtureProb_le_of_mem`: total variation mixture bounds
  and their optimality over all probability mixing measures.

## Source correspondence

* `elsarticle-template.tex` (lines 276–316):
  Section 3 reward expectation bounds (`\eqref{eq:3.1}`, line 281), total variation convention
  (line 293), mixture total variation bound (`\eqref{eq:3.2}`), optimality (line 309), and
  approximation error bound (`\eqref{eq:13}`).

## Formalization notes

* Lines 272–315 (`elsarticle-template.tex`, `arXiv:2208.03446v1`):
  Section 3 applies Theorem 1 without restating the standing finite-potential hypothesis
  `0 < ∑_{n=0}^∞ G^n(x, S) < ∞` (`∀ x, neumannMass G x < ⊤`, recorded in
  `Papers/arxiv-2208.03446/README.md`, `## Formalization Notes`). In `ℝ≥0∞`, `\eqref{eq:3.1}`
  holds unconditionally for any measurable `r : S → ℝ≥0∞`; in `ℝ`, the `Integrable` and
  boundedness hypotheses on `r : S → ℝ` handle Lean's Bochner integral totalization.
-/

@[expose] public section

namespace Papers.arxiv_2208_03446

open MeasureTheory Filter ProbabilityTheory ProbabilityTheory.Kernel
open scoped ENNReal Topology ProbabilityTheory

section TotalVariationHalf

variable {α : Type*} [MeasurableSpace α]

/-- Half of Mathlib's total variation distance, normalized to take values in `[0, 1]` on
probability measures and equal to `sup_B |μ.real B - ν.real B|` when `μ Set.univ = ν Set.univ`. -/
noncomputable def tvHalfDist (μ ν : Measure α) : ℝ :=
  (1 / 2 : ℝ) * MeasureTheory.tvDist μ ν

/-- Defining formula for `tvHalfDist`. -/
theorem tvHalfDist_def (μ ν : Measure α) :
    tvHalfDist μ ν = (1 / 2 : ℝ) * tvDist μ ν :=
  rfl

/-- `tvHalfDist` is always nonnegative. -/
@[simp]
theorem tvHalfDist_nonneg {μ ν : Measure α} : 0 ≤ tvHalfDist μ ν := by
  rw [tvHalfDist_def]
  exact mul_nonneg (by norm_num) tvDist_nonneg

/-- `tvHalfDist` from a measure to itself is zero. -/
@[simp]
theorem tvHalfDist_self (μ : Measure α) : tvHalfDist μ μ = 0 := by
  simp [tvHalfDist_def]

/-- `tvHalfDist` is symmetric. -/
theorem tvHalfDist_comm (μ ν : Measure α) : tvHalfDist μ ν = tvHalfDist ν μ := by
  simp only [tvHalfDist_def, tvDist_comm]

/-- Triangle inequality for `tvHalfDist` with a finite intermediate measure. -/
theorem tvHalfDist_triangle (μ ν ξ : Measure α) [IsFiniteMeasure ν] :
    tvHalfDist μ ξ ≤ tvHalfDist μ ν + tvHalfDist ν ξ := by
  rw [tvHalfDist_def, tvHalfDist_def, tvHalfDist_def, ← mul_add]
  exact mul_le_mul_of_nonneg_left (tvDist_triangle μ ν ξ) (by norm_num)

/-- The half total variation distance between two probability measures is at most `1`. -/
theorem tvHalfDist_le_one (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : tvHalfDist μ ν ≤ 1 := by
  rw [tvHalfDist_def]
  have h_le : tvDist μ ν ≤ 2 := by
    calc
      tvDist μ ν ≤ μ.real Set.univ + ν.real Set.univ := tvDist_le_add
      _ = 1 + 1 := by simp [Measure.real]
      _ = 2 := by norm_num
  linarith

private lemma measureReal_sub_le_tvHalfDist {μ ν : Measure α} [IsFiniteMeasure μ]
    (h : μ Set.univ = ν Set.univ) {B : Set α} (hB : MeasurableSet B) :
    μ.real B - ν.real B ≤ tvHalfDist μ ν := by
  have hν : IsFiniteMeasure ν := ⟨h ▸ measure_lt_top μ Set.univ⟩
  have h_etv : etvDist μ ν ≤ 2 * ENNReal.ofReal (tvHalfDist μ ν) := by
    have h2 : (2 : ℝ≥0∞) * ENNReal.ofReal (tvHalfDist μ ν) = ENNReal.ofReal (tvDist μ ν) := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num), tvHalfDist_def]
      ring_nf
    rw [h2, ofReal_tvDist μ ν]
  have h_le := (etvDist_le_two_mul_iff h).1 h_etv B hB
  have h_real : μ.real B ≤ ν.real B + tvHalfDist μ ν := by
    have h_ne : ν B + ENNReal.ofReal (tvHalfDist μ ν) ≠ ⊤ :=
      ENNReal.add_ne_top.2 ⟨measure_ne_top ν B, ENNReal.ofReal_ne_top⟩
    have h_toReal := ENNReal.toReal_mono h_ne h_le
    rw [ENNReal.toReal_add (measure_ne_top ν B) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal tvHalfDist_nonneg] at h_toReal
    exact h_toReal
  linarith

/-- For two finite measures of equal total mass, `tvHalfDist μ ν` bounds `|μ.real B - ν.real B|`
for every measurable event `B`. -/
theorem abs_measureReal_sub_le_tvHalfDist {μ ν : Measure α} [IsFiniteMeasure μ]
    (h : μ Set.univ = ν Set.univ) {B : Set α} (hB : MeasurableSet B) :
    |μ.real B - ν.real B| ≤ tvHalfDist μ ν := by
  have hν : IsFiniteMeasure ν := ⟨h ▸ measure_lt_top μ Set.univ⟩
  refine abs_sub_le_iff.2 ⟨measureReal_sub_le_tvHalfDist h hB, ?_⟩
  rw [tvHalfDist_comm]
  exact measureReal_sub_le_tvHalfDist h.symm hB

/-- For two finite measures of equal total mass and `0 ≤ c`, `tvHalfDist μ ν ≤ c` holds if and
only if `|μ.real B - ν.real B| ≤ c` for all measurable sets `B`. -/
theorem tvHalfDist_le_iff {μ ν : Measure α} [IsFiniteMeasure μ]
    (h : μ Set.univ = ν Set.univ) {c : ℝ} (hc : 0 ≤ c) :
    tvHalfDist μ ν ≤ c ↔ ∀ B : Set α, MeasurableSet B → |μ.real B - ν.real B| ≤ c := by
  have hν : IsFiniteMeasure ν := ⟨h ▸ measure_lt_top μ Set.univ⟩
  constructor
  · intro htv B hB
    exact (abs_measureReal_sub_le_tvHalfDist h hB).trans htv
  · intro h_all
    have h_etv : etvDist μ ν ≤ 2 * ENNReal.ofReal c := by
      refine (etvDist_le_two_mul_iff h).2 fun B hB ↦ ?_
      have h_sub : μ.real B ≤ ν.real B + c := by
        linarith [(abs_sub_le_iff.1 (h_all B hB)).1]
      calc
        μ B = ENNReal.ofReal (μ.real B) := (ofReal_measureReal (measure_ne_top μ B)).symm
        _ ≤ ENNReal.ofReal (ν.real B + c) := ENNReal.ofReal_le_ofReal h_sub
        _ = ENNReal.ofReal (ν.real B) + ENNReal.ofReal c :=
          ENNReal.ofReal_add measureReal_nonneg hc
        _ = ν B + ENNReal.ofReal c := by rw [ofReal_measureReal (measure_ne_top ν B)]
    have h_ofReal : ENNReal.ofReal (tvDist μ ν) ≤ ENNReal.ofReal (2 * c) := by
      rw [ofReal_tvDist μ ν, ENNReal.ofReal_mul (by norm_num),
        show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num]
      exact h_etv
    have h_tv : tvDist μ ν ≤ 2 * c := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h_ofReal
    rw [tvHalfDist_def]
    linarith

/-- Characterization of `tvHalfDist` as the supremum of `|μ.real B - ν.real B|` over all
measurable sets `B`, for two finite measures of equal total mass. -/
theorem tvHalfDist_eq_sSup_abs {μ ν : Measure α} [IsFiniteMeasure μ]
    (h : μ Set.univ = ν Set.univ) :
    tvHalfDist μ ν =
      sSup (Set.range fun B : {B : Set α // MeasurableSet B} ↦ |μ.real B.1 - ν.real B.1|) := by
  let s : Set ℝ := Set.range fun B : {B : Set α // MeasurableSet B} ↦ |μ.real B.1 - ν.real B.1|
  have hs_ne : s.Nonempty := ⟨|μ.real ∅ - ν.real ∅|, ⟨∅, .empty⟩, rfl⟩
  have hs_bdd : BddAbove s :=
    ⟨tvHalfDist μ ν, Set.forall_mem_range.2 fun B ↦ abs_measureReal_sub_le_tvHalfDist h B.2⟩
  have hs_nonneg : 0 ≤ sSup s :=
    (abs_nonneg (μ.real ∅ - ν.real ∅)).trans (le_csSup hs_bdd ⟨⟨∅, .empty⟩, rfl⟩)
  refine le_antisymm ?_ (csSup_le hs_ne (Set.forall_mem_range.2 fun B ↦
    abs_measureReal_sub_le_tvHalfDist h B.2))
  exact (tvHalfDist_le_iff h hs_nonneg).2 fun B hB ↦ le_csSup hs_bdd ⟨⟨B, hB⟩, rfl⟩

end TotalVariationHalf

section ENNRealRewardBounds

variable {S : Type*} [MeasurableSpace S]

/-- Lower bound on the `ℝ≥0∞`-expectation of a measurable function under a mixture of a kernel
by a probability measure. -/
theorem iInf_lintegral_le_lintegral_comp (κ : Kernel S S) (η : ProbabilityMeasure S)
    {r : S → ℝ≥0∞} (hr : Measurable r) :
    ⨅ x : S, ∫⁻ y, r y ∂κ x ≤ ∫⁻ y, r y ∂(κ ∘ₘ (η : Measure S)) := by
  rw [Measure.lintegral_bind κ.aemeasurable hr.aemeasurable]
  calc
    ⨅ x : S, ∫⁻ y, r y ∂κ x
      = (⨅ x : S, ∫⁻ y, r y ∂κ x) * (η : Measure S) Set.univ := by simp
    _ = ∫⁻ _ : S, ⨅ x : S, ∫⁻ y, r y ∂κ x ∂(η : Measure S) :=
      (MeasureTheory.lintegral_const _).symm
    _ ≤ ∫⁻ x, ∫⁻ y, r y ∂κ x ∂(η : Measure S) :=
      lintegral_mono fun x ↦ iInf_le (fun z ↦ ∫⁻ y, r y ∂κ z) x

/-- Upper bound on the `ℝ≥0∞`-expectation of a measurable function under a mixture of a kernel
by a probability measure. -/
theorem lintegral_comp_le_iSup_lintegral (κ : Kernel S S) (η : ProbabilityMeasure S)
    {r : S → ℝ≥0∞} (hr : Measurable r) :
    ∫⁻ y, r y ∂(κ ∘ₘ (η : Measure S)) ≤ ⨆ x : S, ∫⁻ y, r y ∂κ x := by
  rw [Measure.lintegral_bind κ.aemeasurable hr.aemeasurable]
  calc
    ∫⁻ x, ∫⁻ y, r y ∂κ x ∂(η : Measure S)
      ≤ ∫⁻ _ : S, ⨆ x : S, ∫⁻ y, r y ∂κ x ∂(η : Measure S) :=
        lintegral_mono fun x ↦ le_iSup (fun z ↦ ∫⁻ y, r y ∂κ z) x
    _ = (⨆ x : S, ∫⁻ y, r y ∂κ x) * (η : Measure S) Set.univ :=
      MeasureTheory.lintegral_const _
    _ = ⨆ x : S, ∫⁻ y, r y ∂κ x := by simp

/-- Lower Courtois–Semal reward bound in `ℝ≥0∞` for every invariant distribution
`π ∈ dominatedInvariantMeasures G`. -/
theorem iInf_lintegral_normalizedNeumannKernel_le_of_mem {G : Kernel S S} (hG : IsSubMarkov G)
    (hfin : ∀ x, neumannMass G x < ⊤) {π : ProbabilityMeasure S}
    (hπ : π ∈ dominatedInvariantMeasures G) {r : S → ℝ≥0∞} (hr : Measurable r) :
    ⨅ x : S, ∫⁻ y, r y ∂normalizedNeumannKernel G x ≤ ∫⁻ y, r y ∂(π : Measure S) := by
  obtain ⟨η, hη⟩ := (courtois_semal_convex_rep_of_lt_top hG hfin π).1 hπ
  rw [hη, neumannMixture_def]
  exact iInf_lintegral_le_lintegral_comp (normalizedNeumannKernel G) η hr

/-- Upper Courtois–Semal reward bound in `ℝ≥0∞` for every invariant distribution
`π ∈ dominatedInvariantMeasures G`. -/
theorem lintegral_le_iSup_normalizedNeumannKernel_of_mem {G : Kernel S S} (hG : IsSubMarkov G)
    (hfin : ∀ x, neumannMass G x < ⊤) {π : ProbabilityMeasure S}
    (hπ : π ∈ dominatedInvariantMeasures G) {r : S → ℝ≥0∞} (hr : Measurable r) :
    ∫⁻ y, r y ∂(π : Measure S) ≤ ⨆ x : S, ∫⁻ y, r y ∂normalizedNeumannKernel G x := by
  obtain ⟨η, hη⟩ := (courtois_semal_convex_rep_of_lt_top hG hfin π).1 hπ
  rw [hη, neumannMixture_def]
  exact lintegral_comp_le_iSup_lintegral (normalizedNeumannKernel G) η hr

/-- Evaluating `neumannMixture` against a Dirac point mass recovers the corresponding row of
`normalizedNeumannKernel`. -/
@[simp, grind =]
theorem neumannMixture_dirac (G : Kernel S S) (x : S) :
    neumannMixture G (Measure.dirac x) = normalizedNeumannKernel G x := by
  rw [neumannMixture_def, Measure.dirac_bind (normalizedNeumannKernel G).measurable]

/-- Each row `normalizedNeumannKernel G x` belongs to `dominatedInvariantMeasures G` when `G` is
substochastic with everywhere finite Neumann mass. -/
theorem normalizedNeumannKernel_mem_dominatedInvariantMeasures {G : Kernel S S}
    (hG : IsSubMarkov G) (hfin : ∀ x, neumannMass G x < ⊤) (x : S) :
    ⟨normalizedNeumannKernel G x,
      (isMarkovKernel_normalizedNeumannKernel hfin).isProbabilityMeasure x⟩ ∈
      dominatedInvariantMeasures G := by
  exact (courtois_semal_convex_rep_of_lt_top hG hfin _).2
    ⟨⟨Measure.dirac x, Measure.dirac.isProbabilityMeasure⟩, by simp⟩

/-- Sharpness of the lower Courtois–Semal bound in `ℝ≥0∞`: the infimum over
`dominatedInvariantMeasures G` coincides with the infimum over rows
`normalizedNeumannKernel G x`. -/
theorem iInf_lintegral_dominatedInvariantMeasures_eq {G : Kernel S S} (hG : IsSubMarkov G)
    (hfin : ∀ x, neumannMass G x < ⊤) {r : S → ℝ≥0∞} (hr : Measurable r) :
    ⨅ π : dominatedInvariantMeasures G, ∫⁻ y, r y ∂(π.1 : Measure S) =
      ⨅ x : S, ∫⁻ y, r y ∂normalizedNeumannKernel G x := by
  refine le_antisymm ?_ (le_iInf fun π ↦ iInf_lintegral_normalizedNeumannKernel_le_of_mem
    hG hfin π.2 hr)
  refine le_iInf fun x ↦ ?_
  let πx : ProbabilityMeasure S :=
    ⟨normalizedNeumannKernel G x,
      (isMarkovKernel_normalizedNeumannKernel hfin).isProbabilityMeasure x⟩
  exact iInf_le (fun π : dominatedInvariantMeasures G ↦ ∫⁻ y, r y ∂(π.1 : Measure S))
    ⟨πx, normalizedNeumannKernel_mem_dominatedInvariantMeasures hG hfin x⟩

/-- Sharpness of the upper Courtois–Semal bound in `ℝ≥0∞`: the supremum over
`dominatedInvariantMeasures G` coincides with the supremum over rows
`normalizedNeumannKernel G x`. -/
theorem iSup_lintegral_dominatedInvariantMeasures_eq {G : Kernel S S} (hG : IsSubMarkov G)
    (hfin : ∀ x, neumannMass G x < ⊤) {r : S → ℝ≥0∞} (hr : Measurable r) :
    ⨆ π : dominatedInvariantMeasures G, ∫⁻ y, r y ∂(π.1 : Measure S) =
      ⨆ x : S, ∫⁻ y, r y ∂normalizedNeumannKernel G x := by
  refine le_antisymm (iSup_le fun π ↦ lintegral_le_iSup_normalizedNeumannKernel_of_mem
    hG hfin π.2 hr) ?_
  refine iSup_le fun x ↦ ?_
  let πx : ProbabilityMeasure S :=
    ⟨normalizedNeumannKernel G x,
      (isMarkovKernel_normalizedNeumannKernel hfin).isProbabilityMeasure x⟩
  exact le_iSup (fun π : dominatedInvariantMeasures G ↦ ∫⁻ y, r y ∂(π.1 : Measure S))
    ⟨πx, normalizedNeumannKernel_mem_dominatedInvariantMeasures hG hfin x⟩

end ENNRealRewardBounds

section RealRewardBounds

variable {S : Type*} [MeasurableSpace S]

private lemma integrable_of_nonneg_le (μ : Measure S) [IsFiniteMeasure μ] {r : S → ℝ}
    (hr_meas : Measurable r) (hr_nonneg : ∀ y, 0 ≤ r y) (hr_bdd : ∃ C : ℝ, ∀ y, r y ≤ C) :
    Integrable r μ := by
  obtain ⟨C, hC⟩ := hr_bdd
  exact Integrable.of_mem_Icc 0 C hr_meas.aemeasurable (ae_of_all _ fun y ↦ ⟨hr_nonneg y, hC y⟩)

private lemma integral_le_of_isProbabilityMeasure (μ : Measure S) [IsProbabilityMeasure μ]
    {r : S → ℝ} (hr_meas : Measurable r) (hr_nonneg : ∀ y, 0 ≤ r y) {C : ℝ} (hC : ∀ y, r y ≤ C) :
    ∫ y, r y ∂μ ≤ C := by
  have hr_int := integrable_of_nonneg_le μ hr_meas hr_nonneg ⟨C, hC⟩
  calc
    ∫ y, r y ∂μ ≤ ∫ _ : S, C ∂μ := integral_mono hr_int (integrable_const C) hC
    _ = C := by simp

/-- Integrability of a nonnegative measurable reward against a kernel mixture whenever all row
expectations are integrable and bounded above. -/
theorem integrable_comp_of_integrable_of_bddAbove (κ : Kernel S S)
    (η : ProbabilityMeasure S) {r : S → ℝ} (hr_meas : Measurable r)
    (hr_nonneg : ∀ y, 0 ≤ r y) (h_int_row : ∀ x, Integrable r (κ x))
    (h_bdd : BddAbove (Set.range fun x : S ↦ ∫ y, r y ∂κ x)) :
    Integrable r (κ ∘ₘ (η : Measure S)) := by
  let J : ℝ := sSup (Set.range fun x : S ↦ ∫ y, r y ∂κ x)
  have h_lint_le : ∫⁻ y, ENNReal.ofReal (r y) ∂(κ ∘ₘ (η : Measure S)) ≤ ENNReal.ofReal J := by
    calc
      ∫⁻ y, ENNReal.ofReal (r y) ∂(κ ∘ₘ (η : Measure S))
        ≤ ⨆ x : S, ∫⁻ y, ENNReal.ofReal (r y) ∂κ x :=
          lintegral_comp_le_iSup_lintegral κ η (ENNReal.measurable_ofReal.comp hr_meas)
      _ ≤ ENNReal.ofReal J := by
          refine iSup_le fun x ↦ ?_
          rw [← ofReal_integral_eq_lintegral_ofReal (h_int_row x) (ae_of_all _ hr_nonneg)]
          exact ENNReal.ofReal_le_ofReal (le_csSup h_bdd ⟨x, rfl⟩)
  exact ⟨hr_meas.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ hr_nonneg)).2
      (h_lint_le.trans_lt ENNReal.ofReal_lt_top)⟩

/-- Lower bound on the real-valued expectation of a nonnegative measurable reward function under a
kernel mixture, assuming integrability against each kernel row and against the mixture. -/
theorem sInf_integral_le_integral_comp_of_integrable (κ : Kernel S S)
    (η : ProbabilityMeasure S) {r : S → ℝ} (hr_meas : Measurable r) (hr_nonneg : ∀ y, 0 ≤ r y)
    (h_int_row : ∀ x, Integrable r (κ x)) (h_int_comp : Integrable r (κ ∘ₘ (η : Measure S))) :
    sInf (Set.range fun x : S ↦ ∫ y, r y ∂κ x) ≤ ∫ y, r y ∂(κ ∘ₘ (η : Measure S)) := by
  let I : ℝ := sInf (Set.range fun x : S ↦ ∫ y, r y ∂κ x)
  have hI_bdd : BddBelow (Set.range fun x : S ↦ ∫ y, r y ∂κ x) :=
    ⟨0, Set.forall_mem_range.2 fun x ↦ integral_nonneg hr_nonneg⟩
  have h_ofReal_le : ENNReal.ofReal I ≤ ENNReal.ofReal (∫ y, r y ∂(κ ∘ₘ (η : Measure S))) := by
    calc
      ENNReal.ofReal I ≤ ⨅ x : S, ∫⁻ y, ENNReal.ofReal (r y) ∂κ x := by
        refine le_iInf fun x ↦ ?_
        rw [← ofReal_integral_eq_lintegral_ofReal (h_int_row x) (ae_of_all _ hr_nonneg)]
        exact ENNReal.ofReal_le_ofReal (csInf_le hI_bdd ⟨x, rfl⟩)
      _ ≤ ∫⁻ y, ENNReal.ofReal (r y) ∂(κ ∘ₘ (η : Measure S)) :=
        iInf_lintegral_le_lintegral_comp κ η (ENNReal.measurable_ofReal.comp hr_meas)
      _ = ENNReal.ofReal (∫ y, r y ∂(κ ∘ₘ (η : Measure S))) :=
        (ofReal_integral_eq_lintegral_ofReal h_int_comp (ae_of_all _ hr_nonneg)).symm
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hr_nonneg)).1 h_ofReal_le

/-- Upper bound on the real-valued expectation of a nonnegative measurable reward function under a
kernel mixture, assuming integrability against each kernel row and a bounded-above set of row
expectations. -/
theorem integral_comp_le_sSup_integral_of_integrable (κ : Kernel S S)
    (η : ProbabilityMeasure S) {r : S → ℝ} (hr_meas : Measurable r) (hr_nonneg : ∀ y, 0 ≤ r y)
    (h_int_row : ∀ x, Integrable r (κ x))
    (h_bdd : BddAbove (Set.range fun x : S ↦ ∫ y, r y ∂κ x)) :
    ∫ y, r y ∂(κ ∘ₘ (η : Measure S)) ≤ sSup (Set.range fun x : S ↦ ∫ y, r y ∂κ x) := by
  let J : ℝ := sSup (Set.range fun x : S ↦ ∫ y, r y ∂κ x)
  have hS : Nonempty S := η.nonempty
  obtain ⟨x₀⟩ := hS
  have hJ_nonneg : 0 ≤ J :=
    (integral_nonneg hr_nonneg).trans (le_csSup h_bdd ⟨x₀, rfl⟩)
  have h_lint_le : ∫⁻ y, ENNReal.ofReal (r y) ∂(κ ∘ₘ (η : Measure S)) ≤ ENNReal.ofReal J := by
    calc
      ∫⁻ y, ENNReal.ofReal (r y) ∂(κ ∘ₘ (η : Measure S))
        ≤ ⨆ x : S, ∫⁻ y, ENNReal.ofReal (r y) ∂κ x :=
          lintegral_comp_le_iSup_lintegral κ η (ENNReal.measurable_ofReal.comp hr_meas)
      _ ≤ ENNReal.ofReal J := by
          refine iSup_le fun x ↦ ?_
          rw [← ofReal_integral_eq_lintegral_ofReal (h_int_row x) (ae_of_all _ hr_nonneg)]
          exact ENNReal.ofReal_le_ofReal (le_csSup h_bdd ⟨x, rfl⟩)
  have hr_int_comp : Integrable r (κ ∘ₘ (η : Measure S)) :=
    integrable_comp_of_integrable_of_bddAbove κ η hr_meas hr_nonneg h_int_row h_bdd
  have h_ofReal_le : ENNReal.ofReal (∫ y, r y ∂(κ ∘ₘ (η : Measure S))) ≤ ENNReal.ofReal J := by
    rw [ofReal_integral_eq_lintegral_ofReal hr_int_comp (ae_of_all _ hr_nonneg)]
    exact h_lint_le
  exact (ENNReal.ofReal_le_ofReal_iff hJ_nonneg).1 h_ofReal_le

/-- Lower Courtois–Semal reward bound in `ℝ` for a nonnegative measurable reward function
integrable against every row `normalizedNeumannKernel G x` and against
`π ∈ dominatedInvariantMeasures G`. -/
theorem sInf_integral_normalizedNeumannKernel_le_of_mem_of_integrable {G : Kernel S S}
    (hG : IsSubMarkov G) (hfin : ∀ x, neumannMass G x < ⊤) {π : ProbabilityMeasure S}
    (hπ : π ∈ dominatedInvariantMeasures G) {r : S → ℝ} (hr_meas : Measurable r)
    (hr_nonneg : ∀ y, 0 ≤ r y)
    (h_int_row : ∀ x, Integrable r (normalizedNeumannKernel G x))
    (h_int_π : Integrable r (π : Measure S)) :
    sInf (Set.range fun x : S ↦ ∫ y, r y ∂normalizedNeumannKernel G x) ≤
      ∫ y, r y ∂(π : Measure S) := by
  obtain ⟨η, hη⟩ := (courtois_semal_convex_rep_of_lt_top hG hfin π).1 hπ
  rw [hη, neumannMixture_def] at h_int_π ⊢
  exact sInf_integral_le_integral_comp_of_integrable (normalizedNeumannKernel G) η hr_meas
    hr_nonneg h_int_row h_int_π

/-- Lower Courtois–Semal reward bound in `ℝ` for a nonnegative measurable reward integrable
against every row `normalizedNeumannKernel G x` with bounded-above row expectations. -/
theorem sInf_integral_normalizedNeumannKernel_le_of_mem_of_bddAbove {G : Kernel S S}
    (hG : IsSubMarkov G) (hfin : ∀ x, neumannMass G x < ⊤) {π : ProbabilityMeasure S}
    (hπ : π ∈ dominatedInvariantMeasures G) {r : S → ℝ} (hr_meas : Measurable r)
    (hr_nonneg : ∀ y, 0 ≤ r y)
    (h_int_row : ∀ x, Integrable r (normalizedNeumannKernel G x))
    (h_bdd : BddAbove (Set.range fun x : S ↦ ∫ y, r y ∂normalizedNeumannKernel G x)) :
    sInf (Set.range fun x : S ↦ ∫ y, r y ∂normalizedNeumannKernel G x) ≤
      ∫ y, r y ∂(π : Measure S) := by
  obtain ⟨η, hη⟩ := (courtois_semal_convex_rep_of_lt_top hG hfin π).1 hπ
  rw [hη, neumannMixture_def]
  exact sInf_integral_le_integral_comp_of_integrable (normalizedNeumannKernel G) η hr_meas
    hr_nonneg h_int_row
    (integrable_comp_of_integrable_of_bddAbove (normalizedNeumannKernel G) η hr_meas hr_nonneg
      h_int_row h_bdd)

/-- Upper Courtois–Semal reward bound in `ℝ` for a nonnegative measurable reward function
integrable against every row `normalizedNeumannKernel G x` with bounded-above row expectations,
for any `π ∈ dominatedInvariantMeasures G`. -/
theorem integral_le_sSup_normalizedNeumannKernel_of_mem_of_integrable {G : Kernel S S}
    (hG : IsSubMarkov G) (hfin : ∀ x, neumannMass G x < ⊤) {π : ProbabilityMeasure S}
    (hπ : π ∈ dominatedInvariantMeasures G) {r : S → ℝ} (hr_meas : Measurable r)
    (hr_nonneg : ∀ y, 0 ≤ r y)
    (h_int_row : ∀ x, Integrable r (normalizedNeumannKernel G x))
    (h_bdd : BddAbove (Set.range fun x : S ↦ ∫ y, r y ∂normalizedNeumannKernel G x)) :
    ∫ y, r y ∂(π : Measure S) ≤
      sSup (Set.range fun x : S ↦ ∫ y, r y ∂normalizedNeumannKernel G x) := by
  obtain ⟨η, hη⟩ := (courtois_semal_convex_rep_of_lt_top hG hfin π).1 hπ
  rw [hη, neumannMixture_def]
  exact integral_comp_le_sSup_integral_of_integrable (normalizedNeumannKernel G) η hr_meas
    hr_nonneg h_int_row h_bdd

/-- Sharpness of the lower Courtois–Semal reward bound in `ℝ` for a nonnegative measurable reward
function integrable against every `π ∈ dominatedInvariantMeasures G`. -/
theorem sInf_integral_dominatedInvariantMeasures_eq_of_integrable {G : Kernel S S}
    (hG : IsSubMarkov G) (hfin : ∀ x, neumannMass G x < ⊤) {r : S → ℝ}
    (hr_meas : Measurable r) (hr_nonneg : ∀ y, 0 ≤ r y)
    (h_int_all : ∀ π ∈ dominatedInvariantMeasures G, Integrable r (π : Measure S)) :
    sInf ((fun π : ProbabilityMeasure S ↦ ∫ y, r y ∂(π : Measure S)) ''
        dominatedInvariantMeasures G) =
      sInf (Set.range fun x : S ↦ ∫ y, r y ∂normalizedNeumannKernel G x) := by
  by_cases hS : Nonempty S
  · let lhsSet : Set ℝ :=
      (fun π : ProbabilityMeasure S ↦ ∫ y, r y ∂(π : Measure S)) '' dominatedInvariantMeasures G
    let rhsSet : Set ℝ := Set.range fun x : S ↦ ∫ y, r y ∂normalizedNeumannKernel G x
    have h_int_row : ∀ x, Integrable r (normalizedNeumannKernel G x) := fun x ↦
      h_int_all _ (normalizedNeumannKernel_mem_dominatedInvariantMeasures hG hfin x)
    have hlhs_ne : lhsSet.Nonempty := by
      obtain ⟨x₀⟩ := hS
      exact ⟨_, ⟨_, normalizedNeumannKernel_mem_dominatedInvariantMeasures hG hfin x₀, rfl⟩⟩
    have hlhs_bdd : BddBelow lhsSet :=
      ⟨0, by rintro _ ⟨π, -, rfl⟩; exact integral_nonneg hr_nonneg⟩
    have hrhs_ne : rhsSet.Nonempty := Set.range_nonempty _
    refine le_antisymm ?_ ?_
    · refine le_csInf hrhs_ne ?_
      rintro _ ⟨x, rfl⟩
      exact csInf_le hlhs_bdd
        ⟨_, normalizedNeumannKernel_mem_dominatedInvariantMeasures hG hfin x, rfl⟩
    · refine le_csInf hlhs_ne ?_
      rintro _ ⟨π, hπ, rfl⟩
      exact sInf_integral_normalizedNeumannKernel_le_of_mem_of_integrable hG hfin hπ hr_meas
        hr_nonneg h_int_row (h_int_all π hπ)
  · have : IsEmpty S := not_nonempty_iff.mp hS
    have : IsEmpty (ProbabilityMeasure S) := ⟨fun η ↦ hS η.nonempty⟩
    rw [Set.eq_empty_of_isEmpty (dominatedInvariantMeasures G), Set.image_empty, Set.range_eq_empty]

/-- Sharpness of the upper Courtois–Semal reward bound in `ℝ` for a nonnegative measurable reward
function integrable against every row `normalizedNeumannKernel G x` with bounded-above row
expectations. -/
theorem sSup_integral_dominatedInvariantMeasures_eq_of_integrable {G : Kernel S S}
    (hG : IsSubMarkov G) (hfin : ∀ x, neumannMass G x < ⊤) {r : S → ℝ}
    (hr_meas : Measurable r) (hr_nonneg : ∀ y, 0 ≤ r y)
    (h_int_row : ∀ x, Integrable r (normalizedNeumannKernel G x))
    (h_bdd : BddAbove (Set.range fun x : S ↦ ∫ y, r y ∂normalizedNeumannKernel G x)) :
    sSup ((fun π : ProbabilityMeasure S ↦ ∫ y, r y ∂(π : Measure S)) ''
        dominatedInvariantMeasures G) =
      sSup (Set.range fun x : S ↦ ∫ y, r y ∂normalizedNeumannKernel G x) := by
  by_cases hS : Nonempty S
  · let lhsSet : Set ℝ :=
      (fun π : ProbabilityMeasure S ↦ ∫ y, r y ∂(π : Measure S)) '' dominatedInvariantMeasures G
    let rhsSet : Set ℝ := Set.range fun x : S ↦ ∫ y, r y ∂normalizedNeumannKernel G x
    have hlhs_ne : lhsSet.Nonempty := by
      obtain ⟨x₀⟩ := hS
      exact ⟨_, ⟨_, normalizedNeumannKernel_mem_dominatedInvariantMeasures hG hfin x₀, rfl⟩⟩
    have hlhs_bdd : BddAbove lhsSet := by
      refine ⟨sSup rhsSet, ?_⟩
      rintro _ ⟨π, hπ, rfl⟩
      exact integral_le_sSup_normalizedNeumannKernel_of_mem_of_integrable hG hfin hπ hr_meas
        hr_nonneg h_int_row h_bdd
    have hrhs_ne : rhsSet.Nonempty := Set.range_nonempty _
    refine le_antisymm ?_ ?_
    · refine csSup_le hlhs_ne ?_
      rintro _ ⟨π, hπ, rfl⟩
      exact integral_le_sSup_normalizedNeumannKernel_of_mem_of_integrable hG hfin hπ hr_meas
        hr_nonneg h_int_row h_bdd
    · refine csSup_le hrhs_ne ?_
      rintro _ ⟨x, rfl⟩
      exact le_csSup hlhs_bdd
        ⟨_, normalizedNeumannKernel_mem_dominatedInvariantMeasures hG hfin x, rfl⟩
  · have : IsEmpty S := not_nonempty_iff.mp hS
    have : IsEmpty (ProbabilityMeasure S) := ⟨fun η ↦ hS η.nonempty⟩
    rw [Set.eq_empty_of_isEmpty (dominatedInvariantMeasures G), Set.image_empty, Set.range_eq_empty]

/-- Lower bound on the real-valued expectation of a nonnegative bounded measurable reward
function under a mixture of a Markov kernel by a probability measure. -/
theorem sInf_integral_le_integral_comp (κ : Kernel S S) [IsMarkovKernel κ]
    (η : ProbabilityMeasure S) {r : S → ℝ} (hr_meas : Measurable r) (hr_nonneg : ∀ y, 0 ≤ r y)
    (hr_bdd : ∃ C : ℝ, ∀ y, r y ≤ C) :
    sInf (Set.range fun x : S ↦ ∫ y, r y ∂κ x) ≤ ∫ y, r y ∂(κ ∘ₘ (η : Measure S)) :=
  sInf_integral_le_integral_comp_of_integrable κ η hr_meas hr_nonneg
    (fun x ↦ integrable_of_nonneg_le (κ x) hr_meas hr_nonneg hr_bdd)
    (integrable_of_nonneg_le _ hr_meas hr_nonneg hr_bdd)

/-- Upper bound on the real-valued expectation of a nonnegative bounded measurable reward
function under a mixture of a Markov kernel by a probability measure. -/
theorem integral_comp_le_sSup_integral (κ : Kernel S S) [IsMarkovKernel κ]
    (η : ProbabilityMeasure S) {r : S → ℝ} (hr_meas : Measurable r) (hr_nonneg : ∀ y, 0 ≤ r y)
    (hr_bdd : ∃ C : ℝ, ∀ y, r y ≤ C) :
    ∫ y, r y ∂(κ ∘ₘ (η : Measure S)) ≤ sSup (Set.range fun x : S ↦ ∫ y, r y ∂κ x) := by
  obtain ⟨C, hC⟩ := hr_bdd
  exact integral_comp_le_sSup_integral_of_integrable κ η hr_meas hr_nonneg
    (fun x ↦ integrable_of_nonneg_le (κ x) hr_meas hr_nonneg ⟨C, hC⟩)
    ⟨C, Set.forall_mem_range.2 fun x ↦
      integral_le_of_isProbabilityMeasure (κ x) hr_meas hr_nonneg hC⟩

/-- Lower Courtois–Semal reward bound in `ℝ` for a nonnegative bounded measurable reward function
and any `π ∈ dominatedInvariantMeasures G`. -/
theorem sInf_integral_normalizedNeumannKernel_le_of_mem {G : Kernel S S} (hG : IsSubMarkov G)
    (hfin : ∀ x, neumannMass G x < ⊤) {π : ProbabilityMeasure S}
    (hπ : π ∈ dominatedInvariantMeasures G) {r : S → ℝ} (hr_meas : Measurable r)
    (hr_nonneg : ∀ y, 0 ≤ r y) (hr_bdd : ∃ C : ℝ, ∀ y, r y ≤ C) :
    sInf (Set.range fun x : S ↦ ∫ y, r y ∂normalizedNeumannKernel G x) ≤
      ∫ y, r y ∂(π : Measure S) := by
  have hM : IsMarkovKernel (normalizedNeumannKernel G) :=
    isMarkovKernel_normalizedNeumannKernel hfin
  exact sInf_integral_normalizedNeumannKernel_le_of_mem_of_integrable hG hfin hπ hr_meas hr_nonneg
    (fun x ↦ integrable_of_nonneg_le (normalizedNeumannKernel G x) hr_meas hr_nonneg hr_bdd)
    (integrable_of_nonneg_le (π : Measure S) hr_meas hr_nonneg hr_bdd)

/-- Upper Courtois–Semal reward bound in `ℝ` for a nonnegative bounded measurable reward function
and any `π ∈ dominatedInvariantMeasures G`. -/
theorem integral_le_sSup_normalizedNeumannKernel_of_mem {G : Kernel S S} (hG : IsSubMarkov G)
    (hfin : ∀ x, neumannMass G x < ⊤) {π : ProbabilityMeasure S}
    (hπ : π ∈ dominatedInvariantMeasures G) {r : S → ℝ} (hr_meas : Measurable r)
    (hr_nonneg : ∀ y, 0 ≤ r y) (hr_bdd : ∃ C : ℝ, ∀ y, r y ≤ C) :
    ∫ y, r y ∂(π : Measure S) ≤
      sSup (Set.range fun x : S ↦ ∫ y, r y ∂normalizedNeumannKernel G x) := by
  obtain ⟨C, hC⟩ := hr_bdd
  have hM : IsMarkovKernel (normalizedNeumannKernel G) :=
    isMarkovKernel_normalizedNeumannKernel hfin
  exact integral_le_sSup_normalizedNeumannKernel_of_mem_of_integrable hG hfin hπ hr_meas hr_nonneg
    (fun x ↦ integrable_of_nonneg_le (normalizedNeumannKernel G x) hr_meas hr_nonneg ⟨C, hC⟩)
    ⟨C, Set.forall_mem_range.2 fun x ↦
      integral_le_of_isProbabilityMeasure (normalizedNeumannKernel G x) hr_meas hr_nonneg hC⟩

/-- Sharpness of the lower Courtois–Semal reward bound in `ℝ`: the infimum over
`dominatedInvariantMeasures G` equals the infimum over rows `normalizedNeumannKernel G x`. -/
theorem sInf_integral_dominatedInvariantMeasures_eq {G : Kernel S S}
    (hG : IsSubMarkov G) (hfin : ∀ x, neumannMass G x < ⊤) {r : S → ℝ}
    (hr_meas : Measurable r) (hr_nonneg : ∀ y, 0 ≤ r y) (hr_bdd : ∃ C : ℝ, ∀ y, r y ≤ C) :
    sInf ((fun π : ProbabilityMeasure S ↦ ∫ y, r y ∂(π : Measure S)) ''
        dominatedInvariantMeasures G) =
      sInf (Set.range fun x : S ↦ ∫ y, r y ∂normalizedNeumannKernel G x) :=
  sInf_integral_dominatedInvariantMeasures_eq_of_integrable hG hfin hr_meas hr_nonneg
    fun π _ ↦ integrable_of_nonneg_le (π : Measure S) hr_meas hr_nonneg hr_bdd

/-- Sharpness of the upper Courtois–Semal reward bound in `ℝ`: the supremum over
`dominatedInvariantMeasures G` equals the supremum over rows `normalizedNeumannKernel G x`. -/
theorem sSup_integral_dominatedInvariantMeasures_eq {G : Kernel S S}
    (hG : IsSubMarkov G) (hfin : ∀ x, neumannMass G x < ⊤) {r : S → ℝ}
    (hr_meas : Measurable r) (hr_nonneg : ∀ y, 0 ≤ r y) (hr_bdd : ∃ C : ℝ, ∀ y, r y ≤ C) :
    sSup ((fun π : ProbabilityMeasure S ↦ ∫ y, r y ∂(π : Measure S)) ''
        dominatedInvariantMeasures G) =
      sSup (Set.range fun x : S ↦ ∫ y, r y ∂normalizedNeumannKernel G x) := by
  obtain ⟨C, hC⟩ := hr_bdd
  have hM : IsMarkovKernel (normalizedNeumannKernel G) :=
    isMarkovKernel_normalizedNeumannKernel hfin
  exact sSup_integral_dominatedInvariantMeasures_eq_of_integrable hG hfin hr_meas hr_nonneg
    (fun x ↦ integrable_of_nonneg_le (normalizedNeumannKernel G x) hr_meas hr_nonneg ⟨C, hC⟩)
    ⟨C, Set.forall_mem_range.2 fun x ↦
      integral_le_of_isProbabilityMeasure (normalizedNeumannKernel G x) hr_meas hr_nonneg hC⟩

end RealRewardBounds

section TotalVariationMixtureBounds

variable {S : Type*} [MeasurableSpace S]

private lemma measureReal_comp_eq_integral (κ : Kernel S S) [IsMarkovKernel κ]
    (η : ProbabilityMeasure S) {B : Set S} (hB : MeasurableSet B) :
    (κ ∘ₘ (η : Measure S)).real B = ∫ x, (κ x).real B ∂(η : Measure S) := by
  rw [Measure.real, Measure.bind_apply hB κ.aemeasurable]
  have h_lt : ∀ᵐ x ∂(η : Measure S), κ x B < ⊤ :=
    ae_of_all _ fun x ↦ (measure_mono (Set.subset_univ B)).trans_lt (by simp)
  exact (integral_toReal (κ.measurable_coe hB).aemeasurable h_lt).symm

private lemma sSup_range_two_mul {α : Type*} [Nonempty α] {f : α → ℝ}
    (hf : BddAbove (Set.range f)) :
    sSup (Set.range fun a ↦ 2 * f a) = 2 * sSup (Set.range f) := by
  have h_ne : (Set.range f).Nonempty := Set.range_nonempty f
  have h_ne2 : (Set.range fun a ↦ (2 : ℝ) * f a).Nonempty := Set.range_nonempty _
  obtain ⟨M, hM⟩ := hf
  have h_bdd2 : BddAbove (Set.range fun a ↦ (2 : ℝ) * f a) :=
    ⟨2 * M, Set.forall_mem_range.2 fun a ↦
      mul_le_mul_of_nonneg_left (hM ⟨a, rfl⟩) (by norm_num)⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le h_ne2 ?_
    rintro _ ⟨a, rfl⟩
    exact mul_le_mul_of_nonneg_left (le_csSup ⟨M, hM⟩ ⟨a, rfl⟩) (by norm_num)
  · have h_div : sSup (Set.range f) ≤ (1 / 2 : ℝ) * sSup (Set.range fun a ↦ 2 * f a) := by
      refine csSup_le h_ne ?_
      rintro _ ⟨a, rfl⟩
      have h_le := le_csSup h_bdd2 ⟨a, rfl⟩
      linarith
    linarith

/-- Total variation bound on mixtures of a Markov kernel against two probability distributions,
using the normalized `[0, 1]` total variation distance `tvHalfDist`. -/
theorem tvHalfDist_comp_le_sSup (κ : Kernel S S) [IsMarkovKernel κ]
    (η₁ η₂ : ProbabilityMeasure S) :
    tvHalfDist (κ ∘ₘ (η₁ : Measure S)) (κ ∘ₘ (η₂ : Measure S)) ≤
      sSup (Set.range fun p : S × S ↦ tvHalfDist (κ p.1) (κ p.2)) := by
  let D : ℝ := sSup (Set.range fun p : S × S ↦ tvHalfDist (κ p.1) (κ p.2))
  have h_bdd : BddAbove (Set.range fun p : S × S ↦ tvHalfDist (κ p.1) (κ p.2)) :=
    ⟨1, Set.forall_mem_range.2 fun p ↦ tvHalfDist_le_one (κ p.1) (κ p.2)⟩
  have hD_nonneg : 0 ≤ D := by
    obtain ⟨x₀⟩ := η₁.nonempty
    exact (tvHalfDist_nonneg).trans (le_csSup h_bdd ⟨(x₀, x₀), rfl⟩)
  have h_univ : (κ ∘ₘ (η₁ : Measure S)) Set.univ = (κ ∘ₘ (η₂ : Measure S)) Set.univ := by simp
  refine (tvHalfDist_le_iff h_univ hD_nonneg).2 fun B hB ↦ ?_
  have h_one_side : ∀ μ₁ μ₂ : ProbabilityMeasure S,
      (κ ∘ₘ (μ₁ : Measure S)).real B - (κ ∘ₘ (μ₂ : Measure S)).real B ≤ D := by
    intro μ₁ μ₂
    have h_meas : Measurable (fun x : S ↦ (κ x).real B) := (κ.measurable_coe hB).ennreal_toReal
    have h_int₁ : Integrable (fun x : S ↦ (κ x).real B) (μ₁ : Measure S) :=
      integrable_of_nonneg_le _ h_meas (fun _ ↦ measureReal_nonneg) ⟨1, fun _ ↦ measureReal_le_one⟩
    have h_int₂ : Integrable (fun x : S ↦ (κ x).real B) (μ₂ : Measure S) :=
      integrable_of_nonneg_le _ h_meas (fun _ ↦ measureReal_nonneg) ⟨1, fun _ ↦ measureReal_le_one⟩
    have h_pt : ∀ x y : S, (κ x).real B ≤ (κ y).real B + D := fun x y ↦ by
      have h_abs : |(κ x).real B - (κ y).real B| ≤ tvHalfDist (κ x) (κ y) :=
        abs_measureReal_sub_le_tvHalfDist (by simp) hB
      have h_le_D : tvHalfDist (κ x) (κ y) ≤ D := le_csSup h_bdd ⟨(x, y), rfl⟩
      linarith [(abs_sub_le_iff.1 h_abs).1]
    have h_step₁ : ∀ y : S, (κ ∘ₘ (μ₁ : Measure S)).real B - D ≤ (κ y).real B := fun y ↦ by
      rw [measureReal_comp_eq_integral κ μ₁ hB]
      have h_univ₁ : (μ₁ : Measure S).real Set.univ = 1 := by simp [Measure.real]
      have h_le : ∫ x, (κ x).real B ∂(μ₁ : Measure S) ≤
          ∫ _ : S, ((κ y).real B + D) ∂(μ₁ : Measure S) :=
        integral_mono h_int₁ (integrable_const _) fun x ↦ h_pt x y
      rw [integral_const, smul_eq_mul, h_univ₁, one_mul] at h_le
      linarith
    have h_step₂ : (κ ∘ₘ (μ₁ : Measure S)).real B - D ≤ (κ ∘ₘ (μ₂ : Measure S)).real B := by
      rw [measureReal_comp_eq_integral κ μ₂ hB]
      have h_univ₂ : (μ₂ : Measure S).real Set.univ = 1 := by simp [Measure.real]
      have h_le : ∫ _ : S, ((κ ∘ₘ (μ₁ : Measure S)).real B - D) ∂(μ₂ : Measure S) ≤
          ∫ y, (κ y).real B ∂(μ₂ : Measure S) :=
        integral_mono (integrable_const _) h_int₂ h_step₁
      rwa [integral_const, smul_eq_mul, h_univ₂, one_mul] at h_le
    linarith
  exact abs_sub_le_iff.2 ⟨h_one_side η₁ η₂, h_one_side η₂ η₁⟩

/-- Total variation bound on mixtures of a Markov kernel against two probability distributions,
using Mathlib's `tvDist`. -/
theorem tvDist_comp_le_sSup (κ : Kernel S S) [IsMarkovKernel κ]
    (η₁ η₂ : ProbabilityMeasure S) :
    tvDist (κ ∘ₘ (η₁ : Measure S)) (κ ∘ₘ (η₂ : Measure S)) ≤
      sSup (Set.range fun p : S × S ↦ tvDist (κ p.1) (κ p.2)) := by
  have h_ne : Nonempty (S × S) := ⟨(η₁.nonempty.some, η₁.nonempty.some)⟩
  have h_half := tvHalfDist_comp_le_sSup κ η₁ η₂
  have h_two : tvDist (κ ∘ₘ (η₁ : Measure S)) (κ ∘ₘ (η₂ : Measure S)) =
      2 * tvHalfDist (κ ∘ₘ (η₁ : Measure S)) (κ ∘ₘ (η₂ : Measure S)) := by
    rw [tvHalfDist_def]; ring
  have h_fun : (fun p : S × S ↦ tvDist (κ p.1) (κ p.2)) =
      fun p : S × S ↦ 2 * tvHalfDist (κ p.1) (κ p.2) := by
    funext p; rw [tvHalfDist_def]; ring
  have h_bdd : BddAbove (Set.range fun p : S × S ↦ tvHalfDist (κ p.1) (κ p.2)) :=
    ⟨1, Set.forall_mem_range.2 fun p ↦ tvHalfDist_le_one (κ p.1) (κ p.2)⟩
  rw [h_two, h_fun, sSup_range_two_mul h_bdd]
  exact mul_le_mul_of_nonneg_left h_half (by norm_num)

/-- Sharpness of `tvHalfDist_comp_le_sSup`: the supremum over all pairs of mixing probability
measures equals the supremum over pairs of points `(x, y) : S × S`. -/
theorem sSup_tvHalfDist_comp_eq (κ : Kernel S S) [IsMarkovKernel κ] :
    sSup (Set.range fun p : ProbabilityMeasure S × ProbabilityMeasure S ↦
        tvHalfDist (κ ∘ₘ (p.1 : Measure S)) (κ ∘ₘ (p.2 : Measure S))) =
      sSup (Set.range fun p : S × S ↦ tvHalfDist (κ p.1) (κ p.2)) := by
  by_cases hS : Nonempty S
  · let lhsSet : Set ℝ := Set.range fun p : ProbabilityMeasure S × ProbabilityMeasure S ↦
      tvHalfDist (κ ∘ₘ (p.1 : Measure S)) (κ ∘ₘ (p.2 : Measure S))
    let rhsSet : Set ℝ := Set.range fun p : S × S ↦ tvHalfDist (κ p.1) (κ p.2)
    obtain ⟨x₀⟩ := hS
    have : Nonempty (S × S) := ⟨(x₀, x₀)⟩
    let δ₀ : ProbabilityMeasure S := ⟨Measure.dirac x₀, Measure.dirac.isProbabilityMeasure⟩
    have hlhs_ne : lhsSet.Nonempty := ⟨_, ⟨(δ₀, δ₀), rfl⟩⟩
    have hlhs_bdd : BddAbove lhsSet :=
      ⟨1, Set.forall_mem_range.2 fun p ↦ tvHalfDist_le_one _ _⟩
    have hrhs_ne : rhsSet.Nonempty := Set.range_nonempty _
    refine le_antisymm ?_ ?_
    · refine csSup_le hlhs_ne ?_
      rintro _ ⟨p, rfl⟩
      exact tvHalfDist_comp_le_sSup κ p.1 p.2
    · refine csSup_le hrhs_ne ?_
      rintro _ ⟨p, rfl⟩
      let δ₁ : ProbabilityMeasure S := ⟨Measure.dirac p.1, Measure.dirac.isProbabilityMeasure⟩
      let δ₂ : ProbabilityMeasure S := ⟨Measure.dirac p.2, Measure.dirac.isProbabilityMeasure⟩
      have h_eq : tvHalfDist (κ p.1) (κ p.2) =
          tvHalfDist (κ ∘ₘ (δ₁ : Measure S)) (κ ∘ₘ (δ₂ : Measure S)) := by
        simp only [δ₁, δ₂, ProbabilityMeasure.coe_mk, Measure.dirac_bind κ.measurable]
      change tvHalfDist (κ p.1) (κ p.2) ≤ sSup lhsSet
      rw [h_eq]
      exact le_csSup hlhs_bdd ⟨(δ₁, δ₂), rfl⟩
  · have : IsEmpty S := not_nonempty_iff.mp hS
    have : IsEmpty (ProbabilityMeasure S) := ⟨fun η ↦ hS η.nonempty⟩
    rw [Set.range_eq_empty, Set.range_eq_empty]

/-- Sharpness of `tvDist_comp_le_sSup`: the supremum over all pairs of mixing probability
measures equals the supremum over pairs of points `(x, y) : S × S`. -/
theorem sSup_tvDist_comp_eq (κ : Kernel S S) [IsMarkovKernel κ] :
    sSup (Set.range fun p : ProbabilityMeasure S × ProbabilityMeasure S ↦
        tvDist (κ ∘ₘ (p.1 : Measure S)) (κ ∘ₘ (p.2 : Measure S))) =
      sSup (Set.range fun p : S × S ↦ tvDist (κ p.1) (κ p.2)) := by
  by_cases hS : Nonempty S
  · obtain ⟨x₀⟩ := hS
    have : Nonempty (S × S) := ⟨(x₀, x₀)⟩
    let δ₀ : ProbabilityMeasure S := ⟨Measure.dirac x₀, Measure.dirac.isProbabilityMeasure⟩
    have h_ne_prob : Nonempty (ProbabilityMeasure S × ProbabilityMeasure S) := ⟨(δ₀, δ₀)⟩
    have h_half := sSup_tvHalfDist_comp_eq κ
    have h_lhs_fun :
        (fun p : ProbabilityMeasure S × ProbabilityMeasure S ↦
          tvDist (κ ∘ₘ (p.1 : Measure S)) (κ ∘ₘ (p.2 : Measure S))) =
        fun p : ProbabilityMeasure S × ProbabilityMeasure S ↦
          2 * tvHalfDist (κ ∘ₘ (p.1 : Measure S)) (κ ∘ₘ (p.2 : Measure S)) := by
      funext p; rw [tvHalfDist_def]; ring
    have h_rhs_fun : (fun p : S × S ↦ tvDist (κ p.1) (κ p.2)) =
        fun p : S × S ↦ 2 * tvHalfDist (κ p.1) (κ p.2) := by
      funext p; rw [tvHalfDist_def]; ring
    have h_lhs_bdd : BddAbove (Set.range fun p : ProbabilityMeasure S × ProbabilityMeasure S ↦
        tvHalfDist (κ ∘ₘ (p.1 : Measure S)) (κ ∘ₘ (p.2 : Measure S))) :=
      ⟨1, Set.forall_mem_range.2 fun p ↦ tvHalfDist_le_one _ _⟩
    have h_rhs_bdd : BddAbove (Set.range fun p : S × S ↦ tvHalfDist (κ p.1) (κ p.2)) :=
      ⟨1, Set.forall_mem_range.2 fun p ↦ tvHalfDist_le_one _ _⟩
    rw [h_lhs_fun, h_rhs_fun, sSup_range_two_mul h_lhs_bdd, sSup_range_two_mul h_rhs_bdd, h_half]
  · have : IsEmpty S := not_nonempty_iff.mp hS
    have : IsEmpty (ProbabilityMeasure S) := ⟨fun η ↦ hS η.nonempty⟩
    rw [Set.range_eq_empty, Set.range_eq_empty]

/-- Total variation distance between any two normalized Neumann mixtures is bounded above by the
supremum pairwise `tvHalfDist` between rows of `normalizedNeumannKernel G`. -/
theorem tvHalfDist_neumannMixture_le {G : Kernel S S} (hfin : ∀ x, neumannMass G x < ⊤)
    (η₁ η₂ : ProbabilityMeasure S) :
    tvHalfDist (neumannMixture G (η₁ : Measure S)) (neumannMixture G (η₂ : Measure S)) ≤
      sSup (Set.range fun p : S × S ↦
        tvHalfDist (normalizedNeumannKernel G p.1) (normalizedNeumannKernel G p.2)) := by
  have hM : IsMarkovKernel (normalizedNeumannKernel G) :=
    isMarkovKernel_normalizedNeumannKernel hfin
  rw [neumannMixture_def, neumannMixture_def]
  exact tvHalfDist_comp_le_sSup (normalizedNeumannKernel G) η₁ η₂

/-- Total variation distance (`tvDist`) between any two normalized Neumann mixtures is bounded
above by the supremum pairwise `tvDist` between rows of `normalizedNeumannKernel G`. -/
theorem tvDist_neumannMixture_le {G : Kernel S S} (hfin : ∀ x, neumannMass G x < ⊤)
    (η₁ η₂ : ProbabilityMeasure S) :
    tvDist (neumannMixture G (η₁ : Measure S)) (neumannMixture G (η₂ : Measure S)) ≤
      sSup (Set.range fun p : S × S ↦
        tvDist (normalizedNeumannKernel G p.1) (normalizedNeumannKernel G p.2)) := by
  have hM : IsMarkovKernel (normalizedNeumannKernel G) :=
    isMarkovKernel_normalizedNeumannKernel hfin
  rw [neumannMixture_def, neumannMixture_def]
  exact tvDist_comp_le_sSup (normalizedNeumannKernel G) η₁ η₂

/-- Sharpness of the normalized Neumann mixture bound: the supremum of `tvHalfDist` over all
pairs of mixing probability measures equals the supremum over pairs of rows. -/
theorem sSup_tvHalfDist_neumannMixture_eq {G : Kernel S S}
    (hfin : ∀ x, neumannMass G x < ⊤) :
    sSup (Set.range fun p : ProbabilityMeasure S × ProbabilityMeasure S ↦
        tvHalfDist (neumannMixture G (p.1 : Measure S)) (neumannMixture G (p.2 : Measure S))) =
      sSup (Set.range fun p : S × S ↦
        tvHalfDist (normalizedNeumannKernel G p.1) (normalizedNeumannKernel G p.2)) := by
  have hM : IsMarkovKernel (normalizedNeumannKernel G) :=
    isMarkovKernel_normalizedNeumannKernel hfin
  simp_rw [neumannMixture_def]
  exact sSup_tvHalfDist_comp_eq (normalizedNeumannKernel G)

/-- Sharpness of the normalized Neumann mixture bound in `tvDist`: the supremum of `tvDist`
over all pairs of mixing probability measures equals the supremum over pairs of rows. -/
theorem sSup_tvDist_neumannMixture_eq {G : Kernel S S}
    (hfin : ∀ x, neumannMass G x < ⊤) :
    sSup (Set.range fun p : ProbabilityMeasure S × ProbabilityMeasure S ↦
        tvDist (neumannMixture G (p.1 : Measure S)) (neumannMixture G (p.2 : Measure S))) =
      sSup (Set.range fun p : S × S ↦
        tvDist (normalizedNeumannKernel G p.1) (normalizedNeumannKernel G p.2)) := by
  have hM : IsMarkovKernel (normalizedNeumannKernel G) :=
    isMarkovKernel_normalizedNeumannKernel hfin
  simp_rw [neumannMixture_def]
  exact sSup_tvDist_comp_eq (normalizedNeumannKernel G)

/-- Truncation approximation error bound in `tvHalfDist`: any normalized Neumann mixture
`neumannMixtureProb G hfin η'` approximates any `π ∈ dominatedInvariantMeasures G` within the
row diameter `sSup` of pairwise `tvHalfDist` distances between rows of
`normalizedNeumannKernel G`. -/
theorem tvHalfDist_neumannMixtureProb_le_of_mem {G : Kernel S S} (hG : IsSubMarkov G)
    (hfin : ∀ x, neumannMass G x < ⊤) {π : ProbabilityMeasure S}
    (hπ : π ∈ dominatedInvariantMeasures G) (η' : ProbabilityMeasure S) :
    tvHalfDist (neumannMixtureProb G hfin η' : Measure S) (π : Measure S) ≤
      sSup (Set.range fun p : S × S ↦
        tvHalfDist (normalizedNeumannKernel G p.1) (normalizedNeumannKernel G p.2)) := by
  obtain ⟨η, hη⟩ := (courtois_semal_convex_rep_of_lt_top hG hfin π).1 hπ
  rw [coe_neumannMixtureProb, hη]
  exact tvHalfDist_neumannMixture_le hfin η' η

/-- Truncation approximation error bound in `tvDist`: any normalized Neumann mixture
`neumannMixtureProb G hfin η'` approximates any `π ∈ dominatedInvariantMeasures G` within the
row diameter `sSup` of pairwise `tvDist` distances between rows of
`normalizedNeumannKernel G`. -/
theorem tvDist_neumannMixtureProb_le_of_mem {G : Kernel S S} (hG : IsSubMarkov G)
    (hfin : ∀ x, neumannMass G x < ⊤) {π : ProbabilityMeasure S}
    (hπ : π ∈ dominatedInvariantMeasures G) (η' : ProbabilityMeasure S) :
    tvDist (neumannMixtureProb G hfin η' : Measure S) (π : Measure S) ≤
      sSup (Set.range fun p : S × S ↦
        tvDist (normalizedNeumannKernel G p.1) (normalizedNeumannKernel G p.2)) := by
  obtain ⟨η, hη⟩ := (courtois_semal_convex_rep_of_lt_top hG hfin π).1 hπ
  rw [coe_neumannMixtureProb, hη]
  exact tvDist_neumannMixture_le hfin η' η

end TotalVariationMixtureBounds

end Papers.arxiv_2208_03446

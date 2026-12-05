module

/- Source paper attribution (adapted work):
Muriel Felipe Pérez-Ortiz, Tyron Lardy, Rianne de Heide, Peter D. Grünwald,
"E-statistics, group invariance and anytime valid testing",
arXiv:2208.07610 (https://arxiv.org/abs/2208.07610, DOI: https://doi.org/10.1214/24-aos2394).
Copyright © 2022–2024 the authors. Licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/,
legalcode: https://creativecommons.org/licenses/by/4.0/legalcode).
Provided without warranty (CC BY 4.0 Section 5). Adapted as an AI-generated Lean 4 formalization;
no endorsement by the authors is implied. -/

public import PaperLib.MeasureTheory.Group.FoelnerVanHove
public import PaperLib.MeasureTheory.Group.FolnerWitnesses
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.GroupTheory.Amenable.LocallyCompact
public import TauCeti.MeasureTheory.Group.ModularCharacter
public import TauCeti.MeasureTheory.Group.TypeTags

import PaperLib.MeasureTheory.Group.FolnerExistence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.GroupTheory.Amenable.Abelian

/-!
# Amenability, Right-Haar Prior Sequences, and Technical Likelihood-Ratio Bounds

Amenability criteria, normalized right-Haar restrictions, right/left Haar modular identities, and
the three technical lemmas supporting the main KL-minimization theorem for group-invariant
e-statistics in Muriel Felipe Pérez-Ortiz, Tyron Lardy, Rianne de Heide, and Peter D. Grünwald,
*E-statistics, group invariance and anytime valid testing* (`arXiv:2208.07610`).

## Main declarations

- **Amenability definitions and normalized restrictions**:
  - `Papers.«arxiv-2208.07610».normalizedRestriction` (`_def`, `_apply`, `_apply'`, `_apply_univ`,
    `isProbabilityMeasure_normalizedRestriction`, `lintegral_normalizedRestriction`,
    `integral_normalizedRestriction`, `tendsto_normalizedRestriction_J_one`): normalized
    restriction `(ρ C)⁻¹ • ρ.restrict C` of a measure `ρ` to a set `C`.
  - `Papers.«arxiv-2208.07610».HasAlmostRightInvariantProbs` (`_def`, `_iff`): Hunt–Stein style
    almost right-invariant probability measure sequence on a measurable group `G`.
  - `Papers.«arxiv-2208.07610».HasBondarAmenabilitySeq` (`_def`, `_iff`): Bondar's Condition $A_1$
    (increasing compact symmetric subsets `C i` with `ρ(C i) / ρ(C i * K) → 1`).
  - `Papers.«arxiv-2208.07610».hasAlmostRightInvariantProbs_of_amenable`: every locally compact
    σ-compact Hausdorff amenable group with a regular right Haar measure admits almost
    right-invariant probability measures.
  - `Papers.«arxiv-2208.07610».hasBondarAmenabilitySeq_of_isCompactRightFolnerSeq`: monotone
    symmetric compact right Følner sequences satisfy Bondar's Condition $A_1$.
  - `Papers.«arxiv-2208.07610».exists_prior_sequences_of_amenable`: direct construction of compact
    prior sequences `J, K, L` from `TauCeti.Amenable G`.
  - `Papers.«arxiv-2208.07610».exists_prior_sequences_of_bondarAmenable`: construction of
    increasing compact symmetric neighborhood exhaustions `J, K, L` of `1` covering `G` from
    `HasBondarAmenabilitySeq G ρ`.
- **Right/left Haar and modular character identities**:
  - `Papers.«arxiv-2208.07610».isMulRightInvariant_inv_haar`,
    `Papers.«arxiv-2208.07610».lintegral_inv_eq`,
    `Papers.«arxiv-2208.07610».lintegral_rightHaar_eq_lintegral_modularCharacter`,
    `Papers.«arxiv-2208.07610».lintegral_mul_right_inv`,
    `Papers.«arxiv-2208.07610».setLIntegral_inv_mul_eq_modularCharacter_mul`.
- **Technical likelihood-ratio bounds**:
  - `Papers.«arxiv-2208.07610».subset_inv_mul_singleton_of_mem`,
    `Papers.«arxiv-2208.07610».first_term_bound`: uniform upper bound on the log-ratio of
    right-Haar mixture densities over `N * L` in terms of `-Real.log (∫⁻ g in L, p g ∂μ).toReal`.
  - `Papers.«arxiv-2208.07610».bayesPosterior` (`_def`, `_apply`,
    `isProbabilityMeasure_bayesPosterior`, `bayesPosterior_absolutelyContinuous`,
    `ae_pos_bayesPosterior`, `lintegral_bayesPosterior`),
    `Papers.«arxiv-2208.07610».second_term_bound`: Jensen-type upper bound on the log-ratio of
    prior-mixed densities by the Bayes posterior expectation of the log-likelihood ratio.
- **Concrete non-vacuity witnesses on `Multiplicative ℝ`**:
  - `Papers.«arxiv-2208.07610».hasAlmostRightInvariantProbs_multiplicativeReal`,
    `Papers.«arxiv-2208.07610».hasBondarAmenabilitySeq_multiplicativeReal`,
    `Papers.«arxiv-2208.07610».first_term_bound_witness_multiplicativeReal`,
    `Papers.«arxiv-2208.07610».second_term_bound_witness_multiplicativeReal`.

## Source correspondence

- `HaarPaper.tex`:
  - `\label{def:amenability_as_huntstein}`, `\label{eq:amenability_as_huntstein}`:
    `HasAlmostRightInvariantProbs`, `hasAlmostRightInvariantProbs_of_amenable`.
  - Remark on left/right Haar measures and the modular function (lines 928–943):
    `isMulRightInvariant_inv_haar`, `lintegral_inv_eq`,
    `lintegral_rightHaar_eq_lintegral_modularCharacter`, `lintegral_mul_right_inv`.
  - `\label{ass:amenability}`: `HasBondarAmenabilitySeq`,
    `hasBondarAmenabilitySeq_of_isCompactRightFolnerSeq`.
  - `\label{eq:main_theo_measures_definition}`: `normalizedRestriction` and its API.
  - `\label{lem:prior_sequence_existence}`: `exists_prior_sequences_of_bondarAmenable`,
    `exists_prior_sequences_of_amenable`.
  - `\label{lem:first_term_bound}`: `setLIntegral_inv_mul_eq_modularCharacter_mul`,
    `subset_inv_mul_singleton_of_mem`, `first_term_bound`.
  - `\label{lem:second_term_bound}`: `bayesPosterior`, `second_term_bound`.

-/

public section

open scoped ENNReal NNReal Pointwise Topology symmDiff
open Filter MeasureTheory Set TauCeti

namespace Papers.arxiv_2208_07610

/-! ### 1. Normalized restrictions of a measure -/

section NormalizedRestriction

variable {G : Type*} [MeasurableSpace G]

/-- The normalized restriction of a measure `ρ` to a subset `C ⊆ G`:
`π(B) = ρ(B ∩ C) / ρ(C)`, defined as `(ρ C)⁻¹ • ρ.restrict C`. -/
@[expose] noncomputable def normalizedRestriction (ρ : Measure G) (C : Set G) : Measure G :=
  (ρ C)⁻¹ • ρ.restrict C

/-- Definitional characterization of `normalizedRestriction`. -/
theorem normalizedRestriction_def (ρ : Measure G) (C : Set G) :
    normalizedRestriction ρ C = (ρ C)⁻¹ • ρ.restrict C := rfl

/-- Evaluation of `normalizedRestriction ρ C` on a measurable set `B`. -/
@[simp, grind =]
theorem normalizedRestriction_apply (ρ : Measure G) (C : Set G) {B : Set G}
    (hB : MeasurableSet B) :
    normalizedRestriction ρ C B = (ρ C)⁻¹ * ρ (B ∩ C) := by
  rw [normalizedRestriction_def, smul_apply, smul_eq_mul, Measure.restrict_apply hB]

/-- Evaluation of `normalizedRestriction ρ C` on an arbitrary set `B` when `C` is measurable. -/
theorem normalizedRestriction_apply' (ρ : Measure G) {C : Set G} (hC : MeasurableSet C)
    (B : Set G) :
    normalizedRestriction ρ C B = (ρ C)⁻¹ * ρ (B ∩ C) := by
  rw [normalizedRestriction_def, smul_apply, smul_eq_mul, Measure.restrict_apply' hC]

/-- Evaluation of `normalizedRestriction ρ C` on the whole space `Set.univ`. -/
theorem normalizedRestriction_apply_univ (ρ : Measure G) (C : Set G) :
    normalizedRestriction ρ C univ = (ρ C)⁻¹ * ρ C := by
  rw [normalizedRestriction_apply ρ C MeasurableSet.univ, univ_inter]

/-- If `C` has strictly positive finite measure under `ρ`, then `normalizedRestriction ρ C` is a
probability measure. -/
theorem isProbabilityMeasure_normalizedRestriction {ρ : Measure G} {C : Set G}
    (h0 : ρ C ≠ 0) (htop : ρ C ≠ ⊤) :
    IsProbabilityMeasure (normalizedRestriction ρ C) :=
  ⟨by rw [normalizedRestriction_apply_univ, ENNReal.inv_mul_cancel h0 htop]⟩

/-- Lower Lebesgue integral with respect to `normalizedRestriction ρ C`. -/
theorem lintegral_normalizedRestriction (ρ : Measure G) (C : Set G) (f : G → ℝ≥0∞) :
    ∫⁻ g, f g ∂normalizedRestriction ρ C = (ρ C)⁻¹ * ∫⁻ g in C, f g ∂ρ := by
  rw [normalizedRestriction_def, lintegral_smul_measure, smul_eq_mul]

/-- Bochner integral with respect to `normalizedRestriction ρ C`. -/
theorem integral_normalizedRestriction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ : Measure G) (C : Set G) (f : G → E) :
    ∫ g, f g ∂normalizedRestriction ρ C = (ρ C).toReal⁻¹ • ∫ g in C, f g ∂ρ := by
  rw [normalizedRestriction_def, integral_smul_measure, ENNReal.toReal_inv]

/-- If `1 ∈ K i` and `1 ∈ L i` for all `i`, and `(ρ (J i)).toReal / (ρ (J i * K i * L i)).toReal`
converges to `1`, then the normalized restriction of `ρ` to `J i * K i * L i` assigns mass tending
to `1` to `J i`. -/
theorem tendsto_normalizedRestriction_J_one [Group G] {ρ : Measure G}
    {J K L : ℕ → Set G} (hJm : ∀ i, MeasurableSet (J i))
    (h1K : ∀ i, (1 : G) ∈ K i) (h1L : ∀ i, (1 : G) ∈ L i)
    (hlim : Tendsto (fun i ↦ (ρ (J i)).toReal / (ρ (J i * K i * L i)).toReal) atTop (𝓝 1)) :
    Tendsto (fun i ↦ (normalizedRestriction ρ (J i * K i * L i) (J i)).toReal) atTop (𝓝 1) := by
  refine hlim.congr fun i ↦ ?_
  have hsub : J i ⊆ J i * K i * L i := fun x hx ↦
    Set.mem_mul.mpr ⟨x * 1, Set.mem_mul.mpr ⟨x, hx, 1, h1K i, rfl⟩, 1, h1L i, by simp⟩
  rw [normalizedRestriction_apply ρ (J i * K i * L i) (hJm i), inter_eq_left.mpr hsub,
    ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_inv_mul]

end NormalizedRestriction

/-! ### 2. Amenability definitions and prior-sequence existence -/

section AmenabilityDefs

/-- A measurable group `G` has **almost right-invariant probability measures** (Hunt–Stein
amenability) if there exists a sequence of probability measures `π : ℕ → Measure G` such that
`|π k B - π k (B * {g})| → 0` for every measurable set `B ⊆ G` and every `g : G`. -/
@[expose] def HasAlmostRightInvariantProbs (G : Type*) [Group G] [MeasurableSpace G] : Prop :=
  ∃ π : ℕ → Measure G, (∀ k, IsProbabilityMeasure (π k)) ∧
    ∀ B : Set G, MeasurableSet B → ∀ g : G,
      Tendsto (fun k ↦ |(π k B).toReal - (π k (B * {g})).toReal|) atTop (𝓝 0)

/-- Definitional characterization of `HasAlmostRightInvariantProbs`. -/
theorem hasAlmostRightInvariantProbs_def (G : Type*) [Group G] [MeasurableSpace G] :
    HasAlmostRightInvariantProbs G ↔
      ∃ π : ℕ → Measure G, (∀ k, IsProbabilityMeasure (π k)) ∧
        ∀ B : Set G, MeasurableSet B → ∀ g : G,
          Tendsto (fun k ↦ |(π k B).toReal - (π k (B * {g})).toReal|) atTop (𝓝 0) := Iff.rfl

/-- Logical characterization of `HasAlmostRightInvariantProbs`. -/
@[simp, grind =]
theorem hasAlmostRightInvariantProbs_iff (G : Type*) [Group G] [MeasurableSpace G] :
    HasAlmostRightInvariantProbs G ↔
      ∃ π : ℕ → Measure G, (∀ k, IsProbabilityMeasure (π k)) ∧
        ∀ B : Set G, MeasurableSet B → ∀ g : G,
          Tendsto (fun k ↦ |(π k B).toReal - (π k (B * {g})).toReal|) atTop (𝓝 0) := Iff.rfl

/-- **Bondar's Condition $A_1$** (`ass:amenability`) for a topological measurable group `G` and a
measure `ρ`: there exists an increasing sequence `C : ℕ → Set G` of compact symmetric subsets of
strictly positive `ρ`-measure such that `(ρ (C i)).toReal / (ρ (C i * K)).toReal → 1` for every
nonempty compact subset `K ⊆ G`. -/
@[expose] def HasBondarAmenabilitySeq (G : Type*) [Group G] [TopologicalSpace G]
    [MeasurableSpace G] (ρ : Measure G) : Prop :=
  ∃ C : ℕ → Set G, Monotone C ∧ (∀ i, IsCompact (C i)) ∧ (∀ i, (C i)⁻¹ = C i) ∧
    (∀ i, 0 < ρ (C i)) ∧
    ∀ K : Set G, IsCompact K → K.Nonempty →
      Tendsto (fun i ↦ (ρ (C i)).toReal / (ρ (C i * K)).toReal) atTop (𝓝 1)

/-- Definitional characterization of `HasBondarAmenabilitySeq`. -/
theorem hasBondarAmenabilitySeq_def (G : Type*) [Group G] [TopologicalSpace G]
    [MeasurableSpace G] (ρ : Measure G) :
    HasBondarAmenabilitySeq G ρ ↔
      ∃ C : ℕ → Set G, Monotone C ∧ (∀ i, IsCompact (C i)) ∧ (∀ i, (C i)⁻¹ = C i) ∧
        (∀ i, 0 < ρ (C i)) ∧
        ∀ K : Set G, IsCompact K → K.Nonempty →
          Tendsto (fun i ↦ (ρ (C i)).toReal / (ρ (C i * K)).toReal) atTop (𝓝 1) := Iff.rfl

/-- Logical characterization of `HasBondarAmenabilitySeq`. -/
@[simp, grind =]
theorem hasBondarAmenabilitySeq_iff (G : Type*) [Group G] [TopologicalSpace G]
    [MeasurableSpace G] (ρ : Measure G) :
    HasBondarAmenabilitySeq G ρ ↔
      ∃ C : ℕ → Set G, Monotone C ∧ (∀ i, IsCompact (C i)) ∧ (∀ i, (C i)⁻¹ = C i) ∧
        (∀ i, 0 < ρ (C i)) ∧
        ∀ K : Set G, IsCompact K → K.Nonempty →
          Tendsto (fun i ↦ (ρ (C i)).toReal / (ρ (C i * K)).toReal) atTop (𝓝 1) := Iff.rfl

end AmenabilityDefs

section AmenabilityHelpers

private lemma measure_mul_singleton_right {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul G] {ρ : Measure G} [ρ.IsMulRightInvariant] (s : Set G) (g : G) :
    ρ (s * {g}) = ρ s := by
  have h : s * {g} = (· * g⁻¹) ⁻¹' s := by
    ext x
    simp only [Set.mem_mul, Set.mem_singleton_iff, Set.mem_preimage]
    exact ⟨fun ⟨a, ha, b, hb, hab⟩ ↦ by subst hb; simpa [← hab] using ha,
      fun hx ↦ ⟨x * g⁻¹, hx, g, rfl, by simp⟩⟩
  rw [h, measure_preimage_mul_right]

private lemma toReal_le_add_symmDiff {G : Type*} [MeasurableSpace G]
    {ρ : Measure G} {A B : Set G} (hA : ρ A ≠ ⊤) (hB : ρ B ≠ ⊤) :
    (ρ A).toReal ≤ (ρ B).toReal + (ρ (symmDiff A B)).toReal := by
  have hS : ρ (symmDiff A B) ≠ ⊤ := measure_symmDiff_ne_top hA hB
  rw [← ENNReal.toReal_add hB hS]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hB, hS⟩)
    ((measure_mono fun x hx ↦ by
      by_cases hxB : x ∈ B
      · exact Or.inl hxB
      · exact Or.inr (Or.inl ⟨hx, hxB⟩)).trans (measure_union_le _ _))

private lemma abs_toReal_sub_toReal_le_symmDiff {G : Type*} [MeasurableSpace G]
    {ρ : Measure G} {A B : Set G} (hA : ρ A ≠ ⊤) (hB : ρ B ≠ ⊤) :
    |(ρ A).toReal - (ρ B).toReal| ≤ (ρ (symmDiff A B)).toReal :=
  abs_le.mpr ⟨by linarith [symmDiff_comm B A ▸ toReal_le_add_symmDiff hB hA],
    by linarith [toReal_le_add_symmDiff hA hB]⟩

private lemma tendsto_one_sub_one_div_add_one :
    Tendsto (fun i : ℕ ↦ 1 - 1 / ((i : ℝ) + 1)) atTop (𝓝 1) := by
  simpa only [sub_zero] using
    (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat

private lemma subset_mul_mul_of_one_mem {G : Type*} [Group G] {J K L : Set G}
    (h1K : (1 : G) ∈ K) (h1L : (1 : G) ∈ L) : J ⊆ J * K * L := fun x hx ↦
  Set.mem_mul.mpr ⟨x * 1, Set.mem_mul.mpr ⟨x, hx, 1, h1K, rfl⟩, 1, h1L, by simp⟩

private lemma exists_compact_symm_nhds_exhaustion (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SigmaCompactSpace G] :
    ∃ M : ℕ → Set G, Monotone M ∧ (∀ i, IsCompact (M i)) ∧ (∀ i, (M i)⁻¹ = M i) ∧
      (∀ i, M i ∈ 𝓝 (1 : G)) ∧ (⋃ i, M i = univ) := by
  let E : CompactExhaustion G := CompactExhaustion.choice G
  obtain ⟨U, hUc, hU1⟩ := exists_compact_mem_nhds (1 : G)
  let M : ℕ → Set G := fun i ↦ (U ∪ E i) ∪ (U ∪ E i)⁻¹
  refine ⟨M, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have hsub : U ∪ E i ⊆ U ∪ E j := union_subset_union_right U (E.subset hij)
    exact union_subset_union hsub (inv_subset_inv.mpr hsub)
  · intro i
    exact (hUc.union (E.isCompact i)).union (hUc.union (E.isCompact i)).inv
  · intro i
    ext x
    simp only [M, Set.mem_inv, Set.mem_union, inv_inv]
    exact or_comm
  · intro i
    exact Filter.mem_of_superset hU1 (subset_union_left.trans subset_union_left)
  · refine eq_univ_of_forall fun x ↦ ?_
    obtain ⟨i, hi⟩ := mem_iUnion.mp (E.iUnion_eq ▸ mem_univ x)
    exact mem_iUnion.mpr ⟨i, Or.inl (Or.inr hi)⟩

private lemma tendsto_div_mul_right_one_of_isCompactRightFolnerSeq {G : Type*} [Group G]
    [TopologicalSpace G] [ContinuousMul G] [MeasurableSpace G] {ρ : Measure G}
    [IsFiniteMeasureOnCompacts ρ] {F : ℕ → Set G} (hF : IsCompactRightFolnerSeq ρ F)
    {K : Set G} (hKc : IsCompact K) (h1K : (1 : G) ∈ K) :
    Tendsto (fun n ↦ (ρ (F n)).toReal / (ρ (F n * K)).toReal) atTop (𝓝 1) := by
  have hKne : K.Nonempty := ⟨1, h1K⟩
  have hup : Tendsto (fun n ↦ 1 + (ρ (symmDiff (F n * K) (F n))).toReal / (ρ (F n)).toReal)
      atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (hF.tendsto_symmDiff_div hKc hKne)
  have hratio : Tendsto (fun n ↦ (ρ (F n * K)).toReal / (ρ (F n)).toReal) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun n ↦ ?_) (fun n ↦ ?_)
    · rw [one_le_div (hF.measure_toReal_pos n)]
      exact ENNReal.toReal_mono ((hF.isCompact n).mul hKc).measure_lt_top.ne
        (measure_mono fun x hx ↦ Set.mem_mul.mpr ⟨x, hx, 1, h1K, mul_one x⟩)
    · have hpos := hF.measure_toReal_pos n
      have hle := toReal_le_add_symmDiff
        ((hF.isCompact n).mul hKc).measure_lt_top.ne (hF.measure_ne_top n)
      calc (ρ (F n * K)).toReal / (ρ (F n)).toReal
          ≤ ((ρ (F n)).toReal + (ρ (symmDiff (F n * K) (F n))).toReal) / (ρ (F n)).toReal :=
            div_le_div_of_nonneg_right hle hpos.le
        _ = 1 + (ρ (symmDiff (F n * K) (F n))).toReal / (ρ (F n)).toReal := by
            rw [add_div, div_self hpos.ne']
  simpa using (hratio.inv₀ one_ne_zero).congr fun n ↦ by rw [inv_div]

end AmenabilityHelpers

section AmenabilityBridges

/-- Every locally compact σ-compact Hausdorff amenable group carrying a regular right Haar measure
admits a sequence of almost right-invariant probability measures (built by normalizing right-Haar
restrictions along a compact right Følner sequence). -/
theorem hasAlmostRightInvariantProbs_of_amenable {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SigmaCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] [Amenable G] (ρ : Measure G) [ρ.IsMulRightInvariant]
    [ρ.IsOpenPosMeasure] [ρ.Regular] :
    HasAlmostRightInvariantProbs G := by
  obtain ⟨F, hF⟩ := exists_isCompactRightFolnerSeq_of_amenable ρ
  refine ⟨fun k ↦ normalizedRestriction ρ (F k), fun k ↦ ?_, fun B hB g ↦ ?_⟩
  · exact isProbabilityMeasure_normalizedRestriction (hF.measure_pos k).ne' (hF.measure_ne_top k)
  · have hlim := hF.tendsto_symmDiff_div (isCompact_singleton (x := g⁻¹)) (singleton_nonempty g⁻¹)
    refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun k ↦ ?_) hlim
    have hFm : MeasurableSet (F k) := (hF.isCompact k).isClosed.measurableSet
    have hF_pos : 0 < (ρ (F k)).toReal := hF.measure_toReal_pos k
    have hBg_eq : (B * {g} ∩ F k) * {g⁻¹} = B ∩ (F k * {g⁻¹}) := by
      ext x
      simp only [Set.mem_mul, Set.mem_inter_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨y, ⟨⟨a, ha, b, hb, hy⟩, hFy⟩, c, hc, rfl⟩
        rw [hb] at hy; rw [hc, ← hy]
        exact ⟨by simpa [mul_assoc] using ha, a * g, hy ▸ hFy, g⁻¹, rfl, rfl⟩
      · rintro ⟨hxB, y, hyF, c, hc, rfl⟩
        rw [hc] at hxB ⊢
        exact ⟨y, ⟨⟨y * g⁻¹, hxB, g, rfl, by simp⟩, hyF⟩, g⁻¹, rfl, rfl⟩
    have hmeas_shift : ρ (B * {g} ∩ F k) = ρ (B ∩ (F k * {g⁻¹})) := by
      rw [← hBg_eq, measure_mul_singleton_right]
    have h1_ne : ρ (B ∩ F k) ≠ ⊤ :=
      ne_top_of_le_ne_top (hF.measure_ne_top k) (measure_mono inter_subset_right)
    have hFg_ne : ρ (F k * {g⁻¹}) ≠ ⊤ :=
      ((hF.isCompact k).mul (isCompact_singleton (x := g⁻¹))).measure_lt_top.ne
    have h2_ne : ρ (B ∩ (F k * {g⁻¹})) ≠ ⊤ :=
      ne_top_of_le_ne_top hFg_ne (measure_mono inter_subset_right)
    have hsymm_sub : symmDiff (B ∩ F k) (B ∩ (F k * {g⁻¹})) ⊆ symmDiff (F k * {g⁻¹}) (F k) := by
      intro x hx
      rcases hx with ⟨⟨hxB, hxF⟩, hno⟩ | ⟨⟨hxB, hxFg⟩, hno⟩
      · exact Or.inr ⟨hxF, fun hxFg ↦ hno ⟨hxB, hxFg⟩⟩
      · exact Or.inl ⟨hxFg, fun hxF ↦ hno ⟨hxB, hxF⟩⟩
    have hsymm_ne : ρ (symmDiff (F k * {g⁻¹}) (F k)) ≠ ⊤ :=
      measure_symmDiff_ne_top hFg_ne (hF.measure_ne_top k)
    rw [normalizedRestriction_apply' ρ hFm B, normalizedRestriction_apply' ρ hFm (B * {g}),
      hmeas_shift, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ← mul_sub, abs_mul, abs_inv, abs_of_pos hF_pos, inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ hF_pos.le
    exact (abs_toReal_sub_toReal_le_symmDiff h1_ne h2_ne).trans
      (ENNReal.toReal_mono hsymm_ne (measure_mono hsymm_sub))

/-- Any monotone sequence of symmetric compact sets forming a compact right Følner sequence for a
right-invariant measure `ρ` finite on compacts satisfies Bondar's Condition $A_1$. -/
theorem hasBondarAmenabilitySeq_of_isCompactRightFolnerSeq {G : Type*} [Group G]
    [TopologicalSpace G] [ContinuousMul G] [MeasurableSpace G] [MeasurableMul G]
    {ρ : Measure G} [IsFiniteMeasureOnCompacts ρ] [ρ.IsMulRightInvariant]
    {F : ℕ → Set G} (hF : IsCompactRightFolnerSeq ρ F) (hmono : Monotone F)
    (hsymm : ∀ i, (F i)⁻¹ = F i) :
    HasBondarAmenabilitySeq G ρ := by
  refine ⟨F, hmono, hF.isCompact, hsymm, hF.measure_pos, fun K hKc hKne ↦ ?_⟩
  obtain ⟨k₀, hk₀⟩ := hKne
  let K' : Set G := K * {k₀⁻¹}
  have hK'c : IsCompact K' := hKc.mul (isCompact_singleton (x := k₀⁻¹))
  have h1K' : (1 : G) ∈ K' := Set.mem_mul.mpr ⟨k₀, hk₀, k₀⁻¹, rfl, mul_inv_cancel k₀⟩
  have hlim := tendsto_div_mul_right_one_of_isCompactRightFolnerSeq hF hK'c h1K'
  refine hlim.congr fun n ↦ ?_
  have hmul : F n * K = (F n * K') * {k₀} := by
    ext x
    simp only [K', Set.mem_mul, Set.mem_singleton_iff]
    constructor
    · rintro ⟨a, ha, k, hk, rfl⟩
      exact ⟨a * (k * k₀⁻¹), ⟨a, ha, k * k₀⁻¹, ⟨k, hk, k₀⁻¹, rfl, rfl⟩, rfl⟩, k₀, rfl,
        by simp [mul_assoc]⟩
    · rintro ⟨_, ⟨a, ha, _, ⟨k, hk, b, hb, rfl⟩, rfl⟩, c, hc, rfl⟩
      subst hb; subst hc
      exact ⟨a, ha, k, hk, by simp [mul_assoc]⟩
  rw [hmul, measure_mul_singleton_right]

/-- Direct existence of prior-defining compact sequences `J, K, L` from `TauCeti.Amenable G`:
`J i` is compact with `0 < ρ (J i)`, `K` and `L` are increasing compact symmetric neighborhoods
of `1` covering `G`, and `(ρ (J i)).toReal / (ρ (J i * K i * L i)).toReal → 1`. -/
theorem exists_prior_sequences_of_amenable {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SigmaCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] [Amenable G] (ρ : Measure G) [ρ.IsMulRightInvariant]
    [ρ.IsOpenPosMeasure] [ρ.Regular] :
    ∃ J K L : ℕ → Set G,
      (∀ i, IsCompact (J i)) ∧ (∀ i, 0 < ρ (J i)) ∧
      Monotone K ∧ (∀ i, IsCompact (K i)) ∧ (∀ i, (K i)⁻¹ = K i) ∧
        (∀ i, K i ∈ 𝓝 (1 : G)) ∧ (⋃ i, K i = univ) ∧
      Monotone L ∧ (∀ i, IsCompact (L i)) ∧ (∀ i, (L i)⁻¹ = L i) ∧
        (∀ i, L i ∈ 𝓝 (1 : G)) ∧ (⋃ i, L i = univ) ∧
      Tendsto (fun i ↦ (ρ (J i)).toReal / (ρ (J i * K i * L i)).toReal) atTop (𝓝 1) := by
  obtain ⟨F, hF⟩ := exists_isCompactRightFolnerSeq_of_amenable ρ
  obtain ⟨M, hM_mono, hM_comp, hM_symm, hM_nhds, hM_cov⟩ := exists_compact_symm_nhds_exhaustion G
  have h1M : ∀ i, (1 : G) ∈ M i := fun i ↦ mem_of_mem_nhds (hM_nhds i)
  have hex : ∀ i : ℕ, ∃ n : ℕ,
      1 - 1 / ((i : ℝ) + 1) ≤ (ρ (F n)).toReal / (ρ (F n * (M i * M i))).toReal := by
    intro i
    have hlim := tendsto_div_mul_right_one_of_isCompactRightFolnerSeq hF
      ((hM_comp i).mul (hM_comp i))
      (Set.mem_mul.mpr ⟨1, h1M i, 1, h1M i, one_mul 1⟩)
    have hlt : 1 - 1 / ((i : ℝ) + 1) < 1 := by
      have : (0 : ℝ) < 1 / ((i : ℝ) + 1) := by positivity
      linarith
    exact (hlim.eventually (Ici_mem_nhds hlt)).exists
  choose l hl using hex
  refine ⟨fun i ↦ F (l i), M, M, fun i ↦ hF.isCompact (l i), fun i ↦ hF.measure_pos (l i),
    hM_mono, hM_comp, hM_symm, hM_nhds, hM_cov, hM_mono, hM_comp, hM_symm, hM_nhds, hM_cov, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_one_sub_one_div_add_one
    tendsto_const_nhds (fun i ↦ by rw [mul_assoc]; exact hl i) fun i ↦ ?_
  have hsub : F (l i) ⊆ F (l i) * M i * M i := subset_mul_mul_of_one_mem (h1M i) (h1M i)
  have hden_ne : ρ (F (l i) * M i * M i) ≠ ⊤ :=
    (((hF.isCompact (l i)).mul (hM_comp i)).mul (hM_comp i)).measure_lt_top.ne
  have hden_pos : 0 < (ρ (F (l i) * M i * M i)).toReal :=
    ENNReal.toReal_pos ((hF.measure_pos (l i)).trans_le (measure_mono hsub)).ne' hden_ne
  exact (div_le_one hden_pos).mpr (ENNReal.toReal_mono hden_ne (measure_mono hsub))

/-- Existence of increasing compact symmetric neighborhood exhaustions `J, K, L` of `1` covering
`G` with `(ρ (J i)).toReal / (ρ (J i * K i * L i)).toReal → 1` under Bondar's Condition $A_1$. -/
theorem exists_prior_sequences_of_bondarAmenable {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SigmaCompactSpace G]
    [MeasurableSpace G] {ρ : Measure G} [IsFiniteMeasureOnCompacts ρ]
    (hB : HasBondarAmenabilitySeq G ρ) :
    ∃ J K L : ℕ → Set G,
      Monotone J ∧ (∀ i, IsCompact (J i)) ∧ (∀ i, (J i)⁻¹ = J i) ∧
        (∀ i, J i ∈ 𝓝 (1 : G)) ∧ (⋃ i, J i = univ) ∧ (∀ i, 0 < ρ (J i)) ∧
      Monotone K ∧ (∀ i, IsCompact (K i)) ∧ (∀ i, (K i)⁻¹ = K i) ∧
        (∀ i, K i ∈ 𝓝 (1 : G)) ∧ (⋃ i, K i = univ) ∧
      Monotone L ∧ (∀ i, IsCompact (L i)) ∧ (∀ i, (L i)⁻¹ = L i) ∧
        (∀ i, L i ∈ 𝓝 (1 : G)) ∧ (⋃ i, L i = univ) ∧
      Tendsto (fun i ↦ (ρ (J i)).toReal / (ρ (J i * K i * L i)).toReal) atTop (𝓝 1) := by
  classical
  obtain ⟨C, hC_mono, hC_comp, hC_symm, hC_pos, hC_lim⟩ := hB
  have hC0_ne : (C 0).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    exact (hC_pos 0).ne' (by simp [h])
  obtain ⟨c₀, hc₀⟩ := hC0_ne
  obtain ⟨M, hM_mono, hM_comp, hM_symm, hM_nhds, hM_cov⟩ := exists_compact_symm_nhds_exhaustion G
  have h1M : ∀ i, (1 : G) ∈ M i := fun i ↦ mem_of_mem_nhds (hM_nhds i)
  let W : ℕ → Set G := fun i ↦ (M i * M i) ∪ ((c₀⁻¹ * ·) '' (M i * M i * M i))
  have hW_comp : ∀ i, IsCompact (W i) := fun i ↦
    ((hM_comp i).mul (hM_comp i)).union
      ((((hM_comp i).mul (hM_comp i)).mul (hM_comp i)).image (continuous_const_mul c₀⁻¹))
  have hW_ne : ∀ i, (W i).Nonempty := fun i ↦
    ⟨1, Or.inl (Set.mem_mul.mpr ⟨1, h1M i, 1, h1M i, one_mul 1⟩)⟩
  have hstep : ∀ i m : ℕ, ∃ n : ℕ, m ≤ n ∧
      1 - 1 / ((i : ℝ) + 1) ≤ (ρ (C n)).toReal / (ρ (C n * W i)).toReal := by
    intro i m
    have hlim := hC_lim (W i) (hW_comp i) (hW_ne i)
    have hlt : 1 - 1 / ((i : ℝ) + 1) < 1 := by
      have hpos : (0 : ℝ) < 1 / ((i : ℝ) + 1) := by positivity
      linarith
    have hev := (hlim.eventually (Ici_mem_nhds hlt)).and (eventually_ge_atTop m)
    obtain ⟨n, hn1, hn2⟩ := hev.exists
    exact ⟨n, hn2, hn1⟩
  let l : ℕ → ℕ := Nat.rec (Classical.choose (hstep 0 0))
    fun i prev ↦ Classical.choose (hstep (i + 1) prev)
  have hl_mono : Monotone l := monotone_nat_of_le_succ fun i ↦
    (Classical.choose_spec (hstep (i + 1) (l i))).1
  have hl_bound : ∀ i : ℕ,
      1 - 1 / ((i : ℝ) + 1) ≤ (ρ (C (l i))).toReal / (ρ (C (l i) * W i)).toReal := fun i ↦ by
    cases i with
    | zero => exact (Classical.choose_spec (hstep 0 0)).2
    | succ i => exact (Classical.choose_spec (hstep (i + 1) (l i))).2
  let J : ℕ → Set G := fun i ↦ C (l i) ∪ M i
  refine ⟨J, M, M, ?_, ?_, ?_, ?_, ?_, ?_,
    hM_mono, hM_comp, hM_symm, hM_nhds, hM_cov, hM_mono, hM_comp, hM_symm, hM_nhds, hM_cov, ?_⟩
  · exact fun i j hij ↦ union_subset_union (hC_mono (hl_mono hij)) (hM_mono hij)
  · exact fun i ↦ (hC_comp (l i)).union (hM_comp i)
  · intro i
    ext x
    simp only [J, Set.mem_inv, Set.mem_union]
    rw [← Set.mem_inv, hC_symm, ← Set.mem_inv, hM_symm]
  · exact fun i ↦ Filter.mem_of_superset (hM_nhds i) subset_union_right
  · refine eq_univ_of_forall fun x ↦ ?_
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hM_cov ▸ mem_univ x)
    exact mem_iUnion.mpr ⟨i, Or.inr hi⟩
  · exact fun i ↦ (hC_pos (l i)).trans_le (measure_mono subset_union_left)
  · have hJ_comp : ∀ i, IsCompact (J i) := fun i ↦ (hC_comp (l i)).union (hM_comp i)
    have hJ_sub : ∀ i, J i ⊆ J i * M i * M i := fun i ↦ subset_mul_mul_of_one_mem (h1M i) (h1M i)
    have hJMM_ne : ∀ i, ρ (J i * M i * M i) ≠ ⊤ := fun i ↦
      (((hJ_comp i).mul (hM_comp i)).mul (hM_comp i)).measure_lt_top.ne
    have hJMM_pos : ∀ i, 0 < (ρ (J i * M i * M i)).toReal := fun i ↦
      ENNReal.toReal_pos ((hC_pos (l i)).trans_le
        (measure_mono (subset_union_left.trans (hJ_sub i)))).ne' (hJMM_ne i)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_one_sub_one_div_add_one
      tendsto_const_nhds (fun i ↦ ?_)
      (fun i ↦ (div_le_one (hJMM_pos i)).mpr (ENNReal.toReal_mono (hJMM_ne i)
        (measure_mono (hJ_sub i))))
    have hsub_CW : J i * M i * M i ⊆ C (l i) * W i := by
      intro x hx
      rw [mul_assoc] at hx
      obtain ⟨a, haJ, b, hbMM, rfl⟩ := Set.mem_mul.mp hx
      rcases haJ with haC | haM
      · exact Set.mem_mul.mpr ⟨a, haC, b, Or.inl hbMM, rfl⟩
      · have hab : a * b ∈ M i * M i * M i := by
          rw [mul_assoc]; exact Set.mem_mul.mpr ⟨a, haM, b, hbMM, rfl⟩
        exact Set.mem_mul.mpr ⟨c₀, hC_mono (Nat.zero_le _) hc₀, c₀⁻¹ * (a * b),
          Or.inr ⟨a * b, hab, rfl⟩, by simp⟩
    have hCW_ne : ρ (C (l i) * W i) ≠ ⊤ := ((hC_comp (l i)).mul (hW_comp i)).measure_lt_top.ne
    have hnum : (ρ (C (l i))).toReal ≤ (ρ (J i)).toReal :=
      ENNReal.toReal_mono (hJ_comp i).measure_lt_top.ne (measure_mono subset_union_left)
    have hden : (ρ (J i * M i * M i)).toReal ≤ (ρ (C (l i) * W i)).toReal :=
      ENNReal.toReal_mono hCW_ne (measure_mono hsub_CW)
    exact (hl_bound i).trans <|
      (div_le_div_of_nonneg_right hnum ENNReal.toReal_nonneg).trans
        (div_le_div_of_nonneg_left ENNReal.toReal_nonneg (hJMM_pos i) hden)

end AmenabilityBridges

/-! ### 3. Right/left Haar and modular character identities -/

section HaarInvBasic

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableInv G]

/-- The inverse `μ.inv` of a left-invariant measure `μ` is right-invariant. -/
theorem isMulRightInvariant_inv_haar [MeasurableMul G] (μ : Measure G) [μ.IsMulLeftInvariant] :
    μ.inv.IsMulRightInvariant := inferInstance

/-- Lower Lebesgue integration against the inverted measure `μ.inv` equals integration of the
inverted integrand against `μ`. -/
theorem lintegral_inv_eq (μ : Measure G) (f : G → ℝ≥0∞) :
    ∫⁻ g, f g ∂μ.inv = ∫⁻ g, f g⁻¹ ∂μ := by
  have h := lintegral_map_equiv (μ := μ) f (MeasurableEquiv.inv G)
  simpa [Measure.inv] using h

end HaarInvBasic

section HaarModularIdentities

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- For a regular left Haar measure `μ`, the associated right Haar measure `μ.inv` has density
`Measure.modularCharacter` with respect to `μ`. -/
theorem lintegral_rightHaar_eq_lintegral_modularCharacter (μ : Measure G) [μ.IsHaarMeasure]
    [μ.Regular] (f : G → ℝ≥0∞) :
    ∫⁻ g, f g ∂μ.inv = ∫⁻ g, (Measure.modularCharacter g : ℝ≥0∞) * f g ∂μ := by
  rw [lintegral_inv_eq μ f, TauCeti.lintegral_inv_eq_lintegral_modularCharacter_mul_of_regular]

/-- Change of variables `g ↦ g⁻¹ * h` from the right Haar measure `μ.inv` to the regular left Haar
measure `μ`, picking up the modular factor `Measure.modularCharacter h`. -/
theorem lintegral_mul_right_inv (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (f : G → ℝ≥0∞) (h : G) :
    ∫⁻ g, f (g⁻¹ * h) ∂μ.inv = (Measure.modularCharacter h : ℝ≥0∞) * ∫⁻ g, f g ∂μ := by
  rw [lintegral_inv_eq μ (fun g ↦ f (g⁻¹ * h))]
  simp only [inv_inv]
  exact TauCeti.lintegral_mul_right_eq_modularCharacter_mul_of_regular f h

/-- Set-restricted change of variables `g ↦ g⁻¹ * h` from the right Haar measure `μ.inv` to the
regular left Haar measure `μ`:
`∫⁻ g in S, q (g⁻¹ * h) ∂μ.inv = Measure.modularCharacter h * ∫⁻ g in S⁻¹ * {h}, q g ∂μ`. -/
theorem setLIntegral_inv_mul_eq_modularCharacter_mul (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    {S : Set G} (hS : MeasurableSet S) (q : G → ℝ≥0∞) (h : G) :
    ∫⁻ g in S, q (g⁻¹ * h) ∂μ.inv =
      (Measure.modularCharacter h : ℝ≥0∞) * ∫⁻ g in S⁻¹ * {h}, q g ∂μ := by
  have hSh_eq : S⁻¹ * {h} = (· * h⁻¹) ⁻¹' S⁻¹ := by
    ext x
    simp only [Set.mem_mul, Set.mem_inv, Set.mem_singleton_iff, Set.mem_preimage]
    exact ⟨fun ⟨a, ha, _, rfl, hx⟩ ↦ by simpa [← hx] using ha,
      fun hx ↦ ⟨x * h⁻¹, hx, h, rfl, by simp⟩⟩
  have hSh_meas : MeasurableSet (S⁻¹ * {h}) := by
    rw [hSh_eq]
    exact hS.inv.preimage (measurable_mul_const h⁻¹)
  have hind : ∀ g : G,
      (S⁻¹ * {h}).indicator q (g⁻¹ * h) = S.indicator (fun u ↦ q (u⁻¹ * h)) g := fun g ↦ by
    have hmem : g⁻¹ * h ∈ S⁻¹ * {h} ↔ g ∈ S := by
      rw [hSh_eq, Set.mem_preimage, Set.mem_inv]
      simp
    by_cases hg : g ∈ S
    · rw [indicator_of_mem (hmem.mpr hg), indicator_of_mem hg]
    · rw [indicator_of_notMem (mt hmem.mp hg), indicator_of_notMem hg]
  rw [← lintegral_indicator hS, ← lintegral_indicator hSh_meas]
  simp_rw [← hind]
  exact lintegral_mul_right_inv μ ((S⁻¹ * {h}).indicator q) h

end HaarModularIdentities

/-! ### 4. First technical bound (`lem:first_term_bound`) -/

section FirstTermBound

/-- If `h ∈ N` and `L` is symmetric (`L⁻¹ = L`), then `L ⊆ (N * L)⁻¹ * {h}`. -/
theorem subset_inv_mul_singleton_of_mem {G : Type*} [Group G] {N L : Set G} {h : G}
    (hh : h ∈ N) (hL : L⁻¹ = L) :
    L ⊆ (N * L)⁻¹ * {h} := by
  intro x hx
  have hxinv : x⁻¹ ∈ L := by rw [← hL]; simpa using hx
  have hmem : h * x⁻¹ ∈ N * L := Set.mem_mul.mpr ⟨h, hh, x⁻¹, hxinv, rfl⟩
  refine Set.mem_mul.mpr ⟨(h * x⁻¹)⁻¹, ?_, h, rfl, by simp [mul_inv_rev, mul_assoc]⟩
  rw [Set.mem_inv, inv_inv]
  exact hmem

/-- **First technical bound** (`lem:first_term_bound`): for regular left Haar measure `μ` with
associated right Haar measure `ρ := μ.inv`, normalized densities `q, p` with respect to `μ`,
compact sets `N, L ⊆ G` with `L` symmetric, and any `h ∈ N`,
`Real.log ((∫⁻ g in N * L, q (g⁻¹ * h) ∂μ.inv).toReal / (∫⁻ g in N * L, p (g⁻¹ * h) ∂μ.inv).toReal)
  ≤ -Real.log (∫⁻ g in L, p g ∂μ).toReal`,
whenever `0 < ∫⁻ g in L, p g ∂μ`. -/
theorem first_term_bound {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    {q p : G → ℝ≥0∞} (hq1 : ∫⁻ g, q g ∂μ = 1) (hp1 : ∫⁻ g, p g ∂μ = 1)
    {N L : Set G} (hNc : IsCompact N) (hLc : IsCompact L) (hLsymm : L⁻¹ = L)
    {h : G} (hh : h ∈ N) (hpL_pos : 0 < ∫⁻ g in L, p g ∂μ) :
    Real.log ((∫⁻ g in N * L, q (g⁻¹ * h) ∂μ.inv).toReal /
        (∫⁻ g in N * L, p (g⁻¹ * h) ∂μ.inv).toReal) ≤
      -Real.log (∫⁻ g in L, p g ∂μ).toReal := by
  have hNLm : MeasurableSet (N * L) := (hNc.mul hLc).isClosed.measurableSet
  rw [setLIntegral_inv_mul_eq_modularCharacter_mul μ hNLm q h,
    setLIntegral_inv_mul_eq_modularCharacter_mul μ hNLm p h,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal]
  have hc_pos : (0 : ℝ) < (Measure.modularCharacter h : ℝ) :=
    NNReal.coe_pos.mpr (Measure.modularCharacterFun_pos h)
  rw [mul_div_mul_left _ _ hc_pos.ne']
  set S : Set G := (N * L)⁻¹ * {h}
  have hLS : L ⊆ S := subset_inv_mul_singleton_of_mem hh hLsymm
  have hqS_le1 : ∫⁻ g in S, q g ∂μ ≤ 1 := (setLIntegral_le_lintegral S q).trans_eq hq1
  have hpS_le1 : ∫⁻ g in S, p g ∂μ ≤ 1 := (setLIntegral_le_lintegral S p).trans_eq hp1
  have hpL_le_hpS : ∫⁻ g in L, p g ∂μ ≤ ∫⁻ g in S, p g ∂μ := lintegral_mono_set hLS
  have hpL_le1 : ∫⁻ g in L, p g ∂μ ≤ 1 := hpL_le_hpS.trans hpS_le1
  have hpL_ne_top : ∫⁻ g in L, p g ∂μ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hpL_le1
  have hpS_ne_top : ∫⁻ g in S, p g ∂μ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hpS_le1
  have hqS_ne_top : ∫⁻ g in S, q g ∂μ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hqS_le1
  have hPL_pos : 0 < (∫⁻ g in L, p g ∂μ).toReal := ENNReal.toReal_pos hpL_pos.ne' hpL_ne_top
  have hPL_le1 : (∫⁻ g in L, p g ∂μ).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hpL_le1
  have hPL_le_PS : (∫⁻ g in L, p g ∂μ).toReal ≤ (∫⁻ g in S, p g ∂μ).toReal :=
    ENNReal.toReal_mono hpS_ne_top hpL_le_hpS
  have hQS_le1 : (∫⁻ g in S, q g ∂μ).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hqS_le1
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := ∫⁻ g in S, q g ∂μ)) with hQ0 | hQpos
  · rw [← hQ0, zero_div, Real.log_zero]
    exact neg_nonneg.mpr (Real.log_nonpos hPL_pos.le hPL_le1)
  · have hPS_pos : 0 < (∫⁻ g in S, p g ∂μ).toReal := hPL_pos.trans_le hPL_le_PS
    have hdiv_pos : 0 < (∫⁻ g in S, q g ∂μ).toReal / (∫⁻ g in S, p g ∂μ).toReal :=
      div_pos hQpos hPS_pos
    have hdiv_le : (∫⁻ g in S, q g ∂μ).toReal / (∫⁻ g in S, p g ∂μ).toReal ≤
        ((∫⁻ g in L, p g ∂μ).toReal)⁻¹ := by
      rw [← one_div]
      exact (div_le_div_of_nonneg_right hQS_le1 hPS_pos.le).trans
        (one_div_le_one_div_of_le hPL_pos hPL_le_PS)
    calc Real.log ((∫⁻ g in S, q g ∂μ).toReal / (∫⁻ g in S, p g ∂μ).toReal)
        ≤ Real.log (((∫⁻ g in L, p g ∂μ).toReal)⁻¹) := Real.log_le_log hdiv_pos hdiv_le
      _ = -Real.log (∫⁻ g in L, p g ∂μ).toReal := Real.log_inv _

end FirstTermBound

/-! ### 5. Bayes posterior and second technical bound (`lem:second_term_bound`) -/

section SecondTermBound

variable {G : Type*} [MeasurableSpace G]

/-- The Bayes posterior measure obtained by reweighting a prior measure `π` by a likelihood
`q : G → ℝ≥0∞`: `bayesPosterior π q = (∫⁻ g, q g ∂π)⁻¹ • π.withDensity q`. -/
@[expose] noncomputable def bayesPosterior (π : Measure G) (q : G → ℝ≥0∞) : Measure G :=
  (∫⁻ g, q g ∂π)⁻¹ • π.withDensity q

/-- Definitional characterization of `bayesPosterior`. -/
theorem bayesPosterior_def (π : Measure G) (q : G → ℝ≥0∞) :
    bayesPosterior π q = (∫⁻ g, q g ∂π)⁻¹ • π.withDensity q := rfl

/-- Evaluation of `bayesPosterior π q` on a measurable set `B`. -/
@[simp, grind =]
theorem bayesPosterior_apply (π : Measure G) (q : G → ℝ≥0∞) {B : Set G} (hB : MeasurableSet B) :
    bayesPosterior π q B = (∫⁻ g, q g ∂π)⁻¹ * ∫⁻ g in B, q g ∂π := by
  rw [bayesPosterior_def, smul_apply, smul_eq_mul, withDensity_apply _ hB]

/-- If `q` has strictly positive finite integral under `π`, then `bayesPosterior π q` is a
probability measure. -/
theorem isProbabilityMeasure_bayesPosterior {π : Measure G} {q : G → ℝ≥0∞}
    (hq0 : ∫⁻ g, q g ∂π ≠ 0) (hqtop : ∫⁻ g, q g ∂π ≠ ⊤) :
    IsProbabilityMeasure (bayesPosterior π q) :=
  ⟨by rw [bayesPosterior_apply π q MeasurableSet.univ, setLIntegral_univ,
    ENNReal.inv_mul_cancel hq0 hqtop]⟩

/-- The Bayes posterior `bayesPosterior π q` is absolutely continuous with respect to `π`. -/
theorem bayesPosterior_absolutelyContinuous (π : Measure G) (q : G → ℝ≥0∞) :
    bayesPosterior π q ≪ π :=
  Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous π q)

/-- Under the Bayes posterior `bayesPosterior π q`, the likelihood `q` is strictly positive almost
everywhere. -/
theorem ae_pos_bayesPosterior {π : Measure G} {q : G → ℝ≥0∞} (hq : Measurable q) :
    ∀ᵐ g ∂bayesPosterior π q, 0 < q g := by
  rw [ae_iff]
  have hset : {g | ¬ 0 < q g} = q ⁻¹' {0} := by ext g; simp
  have hmeas : MeasurableSet (q ⁻¹' {0}) := hq (measurableSet_singleton 0)
  rw [hset, bayesPosterior_apply π q hmeas]
  have hzero : ∫⁻ g in q ⁻¹' {0}, q g ∂π = 0 := by
    rw [setLIntegral_congr_fun hmeas fun g hg ↦ hg, lintegral_zero]
  rw [hzero, mul_zero]

/-- Lower Lebesgue integral with respect to `bayesPosterior π q` for a measurable integrand `f`. -/
theorem lintegral_bayesPosterior (π : Measure G) {q : G → ℝ≥0∞} (hq : Measurable q)
    {f : G → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ g, f g ∂bayesPosterior π q = (∫⁻ g, q g ∂π)⁻¹ * ∫⁻ g, q g * f g ∂π := by
  rw [bayesPosterior_def, lintegral_smul_measure, smul_eq_mul,
    lintegral_withDensity_eq_lintegral_mul π hq hf]
  rfl

/-- **Second technical bound** (`lem:second_term_bound`): for any measure `π` on `G` and
measurable nonnegative functions `q, p : G → ℝ≥0∞` with strictly positive finite integrals under
`π`, if `0 < p` almost everywhere under `π_post := bayesPosterior π q` and
`g ↦ Real.log ((q g).toReal / (p g).toReal)` is `π_post`-integrable, then
`Real.log ((∫⁻ g, q g ∂π).toReal / (∫⁻ g, p g ∂π).toReal)
  ≤ ∫ g, Real.log ((q g).toReal / (p g).toReal) ∂bayesPosterior π q`. -/
theorem second_term_bound (π : Measure G) {q p : G → ℝ≥0∞} (hq : Measurable q) (hp : Measurable p)
    (hq0 : 0 < ∫⁻ g, q g ∂π) (hqtop : ∫⁻ g, q g ∂π ≠ ⊤)
    (hp0 : 0 < ∫⁻ g, p g ∂π) (hptop : ∫⁻ g, p g ∂π ≠ ⊤)
    (hp_pos : ∀ᵐ g ∂bayesPosterior π q, 0 < p g)
    (hint : Integrable (fun g ↦ Real.log ((q g).toReal / (p g).toReal)) (bayesPosterior π q)) :
    Real.log ((∫⁻ g, q g ∂π).toReal / (∫⁻ g, p g ∂π).toReal) ≤
      ∫ g, Real.log ((q g).toReal / (p g).toReal) ∂bayesPosterior π q := by
  set πpost : Measure G := bayesPosterior π q
  have : IsProbabilityMeasure πpost := isProbabilityMeasure_bayesPosterior hq0.ne' hqtop
  have hac : πpost ≪ π := bayesPosterior_absolutelyContinuous π q
  have hq_lt_top : ∀ᵐ g ∂π, q g < ⊤ := ae_lt_top hq hqtop
  have hp_lt_top : ∀ᵐ g ∂π, p g < ⊤ := ae_lt_top hp hptop
  have hq_pos_post : ∀ᵐ g ∂πpost, 0 < q g := ae_pos_bayesPosterior hq
  have hq_top_post : ∀ᵐ g ∂πpost, q g < ⊤ := hac.ae_le hq_lt_top
  have hp_top_post : ∀ᵐ g ∂πpost, p g < ⊤ := hac.ae_le hp_lt_top
  let f : G → ℝ := fun g ↦ (p g).toReal / (q g).toReal
  have hf_meas : Measurable f := hp.ennreal_toReal.div hq.ennreal_toReal
  have hf_nonneg : ∀ g, 0 ≤ f g := fun g ↦ div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hf_lint_le : ∫⁻ g, ENNReal.ofReal (f g) ∂πpost ≤
      (∫⁻ g, q g ∂π)⁻¹ * ∫⁻ g, p g ∂π := by
    rw [lintegral_bayesPosterior π hq hf_meas.ennreal_ofReal]
    refine mul_le_mul_right (lintegral_mono_ae ?_) _
    filter_upwards [hq_lt_top, hp_lt_top] with g hqg hpg
    by_cases hqz : q g = 0
    · simp [hqz]
    · have hqR : 0 < (q g).toReal := ENNReal.toReal_pos hqz hqg.ne
      rw [← ENNReal.ofReal_toReal hqg.ne, ← ENNReal.ofReal_mul hqR.le]
      dsimp only [f]
      rw [mul_div_cancel₀ _ hqR.ne', ENNReal.ofReal_toReal hpg.ne]
  have hratio_ne_top : (∫⁻ g, q g ∂π)⁻¹ * ∫⁻ g, p g ∂π ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hq0.ne') hptop
  have hf_int : Integrable f πpost :=
    ⟨hf_meas.aestronglyMeasurable, (show ∫⁻ g, ‖f g‖ₑ ∂πpost < ⊤ from by
      simpa [Real.eNorm_eq_ofReal (hf_nonneg _)] using
        hf_lint_le.trans_lt hratio_ne_top.lt_top)⟩
  set c : ℝ := (∫⁻ g, p g ∂π).toReal / (∫⁻ g, q g ∂π).toReal
  have hQ_pos : 0 < (∫⁻ g, q g ∂π).toReal := ENNReal.toReal_pos hq0.ne' hqtop
  have hP_pos : 0 < (∫⁻ g, p g ∂π).toReal := ENNReal.toReal_pos hp0.ne' hptop
  have hc_pos : 0 < c := div_pos hP_pos hQ_pos
  have hf_int_le_c : ∫ g, f g ∂πpost ≤ c := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hf_nonneg) hf_meas.aestronglyMeasurable]
    refine (ENNReal.toReal_mono hratio_ne_top hf_lint_le).trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, inv_mul_eq_div]
  have hpoint : ∀ᵐ g ∂πpost,
      -Real.log ((q g).toReal / (p g).toReal) - Real.log c ≤ f g / c - 1 := by
    filter_upwards [hq_pos_post, hq_top_post, hp_pos, hp_top_post] with g hq1 hq2 hp1 hp2
    have hqR : 0 < (q g).toReal := ENNReal.toReal_pos hq1.ne' hq2.ne
    have hpR : 0 < (p g).toReal := ENNReal.toReal_pos hp1.ne' hp2.ne
    have hfR : 0 < f g := div_pos hpR hqR
    have hlog_eq : -Real.log ((q g).toReal / (p g).toReal) = Real.log (f g) := by
      rw [← Real.log_inv, inv_div]
    rw [hlog_eq, ← Real.log_div hfR.ne' hc_pos.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hfR hc_pos)
  have hint_neg : Integrable (fun g ↦ -Real.log ((q g).toReal / (p g).toReal)) πpost := hint.neg
  have h_int_ineq := integral_mono_ae
    (hint_neg.sub (integrable_const (Real.log c)))
    ((hf_int.div_const c).sub (integrable_const (1 : ℝ))) hpoint
  have h_lhs :
      ∫ g, (-Real.log ((q g).toReal / (p g).toReal) - Real.log c) ∂πpost =
        -(∫ g, Real.log ((q g).toReal / (p g).toReal) ∂πpost) - Real.log c := by
    rw [integral_sub hint_neg (integrable_const _), integral_neg, integral_const,
      probReal_univ, one_smul]
  have h_rhs :
      ∫ g, (f g / c - 1) ∂πpost = (∫ g, f g ∂πpost) / c - 1 := by
    rw [integral_sub (hf_int.div_const c) (integrable_const _), integral_div, integral_const,
      probReal_univ, one_smul]
  change ∫ g, (-Real.log ((q g).toReal / (p g).toReal) - Real.log c) ∂πpost ≤
    ∫ g, (f g / c - 1) ∂πpost at h_int_ineq
  rw [h_lhs, h_rhs] at h_int_ineq
  have hdiv_le1 : (∫ g, f g ∂πpost) / c ≤ 1 := (div_le_one hc_pos).mpr hf_int_le_c
  have hneg_log_c : -Real.log c = Real.log ((∫⁻ g, q g ∂π).toReal / (∫⁻ g, p g ∂π).toReal) := by
    rw [← Real.log_inv, inv_div]
  linarith

end SecondTermBound

/-! ### 6. Concrete non-vacuity witnesses on `Multiplicative ℝ` -/

section Witnesses

private lemma multiplicativeRealVolume_isHaarMeasure :
    multiplicativeRealVolume.IsHaarMeasure :=
  multiplicativeRealVolume_def ▸
    TauCeti.instIsHaarMeasureMultiplicative (volume : Measure ℝ)

private lemma multiplicativeRealVolume_regular : multiplicativeRealVolume.Regular :=
  multiplicativeRealVolume_def ▸ inferInstanceAs (volume : Measure ℝ).Regular

private lemma multiplicativeRealVolume_isMulRightInvariant :
    multiplicativeRealVolume.IsMulRightInvariant := by
  have : multiplicativeRealVolume.IsHaarMeasure := multiplicativeRealVolume_isHaarMeasure
  exact ⟨fun g ↦ by
    simpa [mul_comm] using
      Measure.IsMulLeftInvariant.map_mul_left_eq_self (μ := multiplicativeRealVolume) g⟩

private lemma multiplicativeRealVolume_symmInterval (n : ℕ) :
    multiplicativeRealVolume (symmIntervalMultReal n) = ENNReal.ofReal (2 * ((n : ℝ) + 1)) := by
  rw [multiplicativeRealVolume_def]
  change (volume : Measure ℝ) (Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)) = _
  rw [Real.volume_Icc]
  congr 1; ring

private lemma symmIntervalMultReal_inv (n : ℕ) :
    (symmIntervalMultReal n)⁻¹ = symmIntervalMultReal n := by
  ext x
  simp only [Set.mem_inv, mem_symmIntervalMultReal_iff, toAdd_inv]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Non-vacuity witness: `Multiplicative ℝ` admits almost right-invariant probability measures. -/
theorem hasAlmostRightInvariantProbs_multiplicativeReal :
    HasAlmostRightInvariantProbs (Multiplicative ℝ) := by
  have := multiplicativeRealVolume_isHaarMeasure
  have := multiplicativeRealVolume_regular
  have := multiplicativeRealVolume_isMulRightInvariant
  exact hasAlmostRightInvariantProbs_of_amenable multiplicativeRealVolume

/-- Non-vacuity witness: `Multiplicative ℝ` with Lebesgue measure satisfies Bondar's Condition
$A_1$ via the symmetric real intervals `[-(n + 1), n + 1]`. -/
theorem hasBondarAmenabilitySeq_multiplicativeReal :
    HasBondarAmenabilitySeq (Multiplicative ℝ) multiplicativeRealVolume := by
  have := multiplicativeRealVolume_isHaarMeasure
  have := multiplicativeRealVolume_isMulRightInvariant
  refine hasBondarAmenabilitySeq_of_isCompactRightFolnerSeq
    isTwoSidedFolnerSeq_symmIntervalMultReal.toRight (fun i j hij x hx ↦ ?_)
    symmIntervalMultReal_inv
  rw [mem_symmIntervalMultReal_iff] at hx ⊢
  have hij' : (i : ℝ) ≤ j := Nat.cast_le.mpr hij
  exact ⟨by linarith, by linarith⟩

/-- Non-vacuity witness for `first_term_bound` on `Multiplicative ℝ`: taking uniform densities
`q` on `[-1, 1]` and `p` on `[-2, 2]` with `N = L = [-1, 1]` and `h = 1` satisfies all hypotheses
of `first_term_bound` with strictly positive upper bound `Real.log 2`. -/
theorem first_term_bound_witness_multiplicativeReal :
    ∃ (q p : Multiplicative ℝ → ℝ≥0∞) (N L : Set (Multiplicative ℝ)) (h : Multiplicative ℝ),
      (∫⁻ g, q g ∂multiplicativeRealVolume = 1) ∧
      (∫⁻ g, p g ∂multiplicativeRealVolume = 1) ∧
      IsCompact N ∧ IsCompact L ∧ L⁻¹ = L ∧ h ∈ N ∧
      0 < ∫⁻ g in L, p g ∂multiplicativeRealVolume ∧
      Real.log ((∫⁻ g in N * L, q (g⁻¹ * h) ∂multiplicativeRealVolume.inv).toReal /
          (∫⁻ g in N * L, p (g⁻¹ * h) ∂multiplicativeRealVolume.inv).toReal) ≤
        -Real.log (∫⁻ g in L, p g ∂multiplicativeRealVolume).toReal ∧
      0 < -Real.log (∫⁻ g in L, p g ∂multiplicativeRealVolume).toReal := by
  have := multiplicativeRealVolume_isHaarMeasure
  have := multiplicativeRealVolume_regular
  let N : Set (Multiplicative ℝ) := symmIntervalMultReal 0
  let q : Multiplicative ℝ → ℝ≥0∞ := N.indicator (fun _ ↦ (2 : ℝ≥0∞)⁻¹)
  let p : Multiplicative ℝ → ℝ≥0∞ := (symmIntervalMultReal 1).indicator (fun _ ↦ (4 : ℝ≥0∞)⁻¹)
  have hNc : IsCompact N := isTwoSidedFolnerSeq_symmIntervalMultReal.toLeft.isCompact 0
  have h1c : IsCompact (symmIntervalMultReal 1) :=
    isTwoSidedFolnerSeq_symmIntervalMultReal.toLeft.isCompact 1
  have hNm : MeasurableSet N := hNc.isClosed.measurableSet
  have h1m : MeasurableSet (symmIntervalMultReal 1) := h1c.isClosed.measurableSet
  have h1N : (1 : Multiplicative ℝ) ∈ N := by simp [N, mem_symmIntervalMultReal_iff]
  have hvol0 : multiplicativeRealVolume N = 2 := by
    rw [multiplicativeRealVolume_symmInterval 0]; norm_num
  have hvol1 : multiplicativeRealVolume (symmIntervalMultReal 1) = 4 := by
    rw [multiplicativeRealVolume_symmInterval 1]; norm_num
  have hq1 : ∫⁻ g, q g ∂multiplicativeRealVolume = 1 := by
    rw [lintegral_indicator hNm, setLIntegral_const, hvol0,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
  have hp1 : ∫⁻ g, p g ∂multiplicativeRealVolume = 1 := by
    rw [lintegral_indicator h1m, setLIntegral_const, hvol1,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
  have hsub01 : N ⊆ symmIntervalMultReal 1 := fun x hx ↦ by
    rw [mem_symmIntervalMultReal_iff] at hx ⊢; norm_num at hx ⊢; constructor <;> linarith
  have hpL : ∫⁻ g in N, p g ∂multiplicativeRealVolume = (2 : ℝ≥0∞)⁻¹ := by
    rw [setLIntegral_congr_fun hNm (g := fun _ ↦ (4 : ℝ≥0∞)⁻¹)
        (fun x hx ↦ indicator_of_mem (hsub01 hx) _), setLIntegral_const, hvol0,
      show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), mul_assoc,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
  have hpL_pos : 0 < ∫⁻ g in N, p g ∂multiplicativeRealVolume := by
    rw [hpL]; exact ENNReal.inv_pos.mpr (by norm_num)
  have hbound := first_term_bound multiplicativeRealVolume hq1 hp1 hNc hNc
    (symmIntervalMultReal_inv 0) h1N hpL_pos
  have hrhs_pos : 0 < -Real.log (∫⁻ g in N, p g ∂multiplicativeRealVolume).toReal := by
    rw [hpL, ENNReal.toReal_inv, ENNReal.toReal_ofNat, Real.log_inv, neg_neg]
    exact Real.log_pos one_lt_two
  exact ⟨q, p, N, N, 1, hq1, hp1, hNc, hNc, symmIntervalMultReal_inv 0, h1N, hpL_pos, hbound,
    hrhs_pos⟩

/-- Non-vacuity witness for `second_term_bound` on `Multiplicative ℝ`: taking the uniform prior
`π` on `[-1, 1]`, `q(x) = 1` for `x ≤ 0` and `q(x) = 3` for `x > 0`, and `p(x) = 1` satisfies all
hypotheses of `second_term_bound` with strictly positive left-hand side `Real.log 2`. -/
theorem second_term_bound_witness_multiplicativeReal :
    ∃ (π : Measure (Multiplicative ℝ)) (q p : Multiplicative ℝ → ℝ≥0∞),
      IsProbabilityMeasure π ∧ Measurable q ∧ Measurable p ∧
      0 < ∫⁻ g, q g ∂π ∧ ∫⁻ g, q g ∂π ≠ ⊤ ∧
      0 < ∫⁻ g, p g ∂π ∧ ∫⁻ g, p g ∂π ≠ ⊤ ∧
      (∀ᵐ g ∂bayesPosterior π q, 0 < p g) ∧
      Integrable (fun g ↦ Real.log ((q g).toReal / (p g).toReal)) (bayesPosterior π q) ∧
      Real.log ((∫⁻ g, q g ∂π).toReal / (∫⁻ g, p g ∂π).toReal) ≤
        ∫ g, Real.log ((q g).toReal / (p g).toReal) ∂bayesPosterior π q ∧
      0 < Real.log ((∫⁻ g, q g ∂π).toReal / (∫⁻ g, p g ∂π).toReal) := by
  let C : Set (Multiplicative ℝ) := symmIntervalMultReal 0
  let π : Measure (Multiplicative ℝ) := normalizedRestriction multiplicativeRealVolume C
  have hCm : MeasurableSet C :=
    (isTwoSidedFolnerSeq_symmIntervalMultReal.toLeft.isCompact 0).isClosed.measurableSet
  have hvolC : multiplicativeRealVolume C = 2 := by
    rw [multiplicativeRealVolume_symmInterval 0]; norm_num
  have hπprob : IsProbabilityMeasure π :=
    isProbabilityMeasure_normalizedRestriction (by rw [hvolC]; norm_num) (by rw [hvolC]; norm_num)
  let A : Set (Multiplicative ℝ) := {g | g.toAdd ≤ 0}
  have hAm : MeasurableSet A := measurableSet_Iic (a := (0 : ℝ))
  let q : Multiplicative ℝ → ℝ≥0∞ := fun g ↦ if g ∈ A then 1 else 3
  let p : Multiplicative ℝ → ℝ≥0∞ := fun _ ↦ 1
  have hqm : Measurable q := Measurable.ite hAm measurable_const measurable_const
  have hpm : Measurable p := measurable_const
  have hvolCA : multiplicativeRealVolume (C ∩ A) = 1 := by
    have hCA : C ∩ A = {g : Multiplicative ℝ | -1 ≤ g.toAdd ∧ g.toAdd ≤ 0} := by
      ext g
      simp only [C, A, mem_inter_iff, mem_symmIntervalMultReal_iff, mem_ofPred_eq, Nat.cast_zero,
        zero_add]
      exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, by linarith⟩, h2⟩⟩
    rw [hCA, multiplicativeRealVolume_def]; change (volume : Measure ℝ) (Icc (-1 : ℝ) 0) = 1
    rw [Real.volume_Icc]; norm_num
  have hvolCAc : multiplicativeRealVolume (C ∩ Aᶜ) = 1 := by
    have hCAc : C ∩ Aᶜ = {g : Multiplicative ℝ | 0 < g.toAdd ∧ g.toAdd ≤ 1} := by
      ext g
      simp only [C, A, mem_inter_iff, mem_symmIntervalMultReal_iff, mem_compl_iff,
        mem_ofPred_eq, not_le, Nat.cast_zero, zero_add]
      exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨by linarith, h2⟩, h1⟩⟩
    rw [hCAc, multiplicativeRealVolume_def]; change (volume : Measure ℝ) (Ioc (0 : ℝ) 1) = 1
    rw [Real.volume_Ioc]; norm_num
  have hq_int : ∫⁻ g, q g ∂π = 2 := by
    rw [lintegral_normalizedRestriction, hvolC, ← inter_union_compl C A,
      lintegral_union (hCm.inter hAm.compl)
        (disjoint_compl_right.mono inter_subset_right inter_subset_right)]
    have h1 : ∫⁻ g in C ∩ A, q g ∂multiplicativeRealVolume = 1 := by
      rw [setLIntegral_congr_fun (hCm.inter hAm) (g := fun _ ↦ (1 : ℝ≥0∞))
        (fun g hg ↦ by simp [q, hg.2]), setLIntegral_const, hvolCA, one_mul]
    have h2 : ∫⁻ g in C ∩ Aᶜ, q g ∂multiplicativeRealVolume = 3 := by
      rw [setLIntegral_congr_fun (hCm.inter hAm.compl) (g := fun _ ↦ (3 : ℝ≥0∞))
        (fun g hg ↦ by have hnot : g ∉ A := hg.2; simp [q, hnot]),
        setLIntegral_const, hvolCAc, mul_one]
    rw [h1, h2, show (1 : ℝ≥0∞) + 3 = 2 * 2 by norm_num, ← mul_assoc,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  have hp_int : ∫⁻ g, p g ∂π = 1 := by simp [p, measure_univ]
  have hq0 : 0 < ∫⁻ g, q g ∂π := by rw [hq_int]; norm_num
  have hqtop : ∫⁻ g, q g ∂π ≠ ⊤ := by rw [hq_int]; norm_num
  have hp0 : 0 < ∫⁻ g, p g ∂π := by rw [hp_int]; norm_num
  have hptop : ∫⁻ g, p g ∂π ≠ ⊤ := by rw [hp_int]; norm_num
  have hp_pos : ∀ᵐ g ∂bayesPosterior π q, 0 < p g := .of_forall fun _ ↦ by simp [p]
  have := isProbabilityMeasure_bayesPosterior hq0.ne' hqtop
  have hint : Integrable (fun g ↦ Real.log ((q g).toReal / (p g).toReal)) (bayesPosterior π q) := by
    refine Integrable.of_bound
      ((hqm.ennreal_toReal.div hpm.ennreal_toReal).log.aestronglyMeasurable) (Real.log 3)
      (.of_forall fun g ↦ ?_)
    rw [Real.norm_eq_abs]
    by_cases hg : g ∈ A
    · simp [q, p, hg, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)]
    · simp [q, p, hg, abs_of_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3))]
  have hbound := second_term_bound π hqm hpm hq0 hqtop hp0 hptop hp_pos hint
  have hlhs_pos : 0 < Real.log ((∫⁻ g, q g ∂π).toReal / (∫⁻ g, p g ∂π).toReal) := by
    rw [hq_int, hp_int]; norm_num; exact Real.log_pos one_lt_two
  exact ⟨π, q, p, hπprob, hqm, hpm, hq0, hqtop, hp0, hptop, hp_pos, hint, hbound, hlhs_pos⟩

end Witnesses

end Papers.arxiv_2208_07610

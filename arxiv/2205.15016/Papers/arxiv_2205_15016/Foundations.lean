module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Saki, Usef Faghihi, "A Fundamental
   Probabilistic Fuzzy Logic Framework Suitable for Causal Reasoning", arXiv:2205.15016 (v1),
   https://arxiv.org/abs/2205.15016. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Lattice.TriangularNormDuality
public import PaperLib.Logic.ManyValued.CompositionalInference
public import PaperLib.Statistics.Causal.PotentialOutcome
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Foundations of Probabilistic Fuzzy Logic (Sections 3–6)

This module formalizes Sections 3, 4, 5, and 6 of Amir Saki and Usef Faghihi, *"A Fundamental
Probabilistic Fuzzy Logic Framework Suitable for Causal Reasoning"* (`arXiv:2205.15016v1`):

1. **Kolmogorov Probability Axioms & Complement Rule**: nonnegativity, unit total mass, countable
   and finite disjoint additivity, and the complement rules `P Eᶜ = 1 - P E` and
   `P.real Eᶜ = 1 - P.real E`.
2. **Fuzzy Sets, Fuzzy Attributes & $t$-Norm Conjunction**: unit-interval fuzzy attributes
   `FuzzyAttribute Ω := Ω → unitInterval`, order isomorphism to `FuzzySet.LFuzzySet unitInterval Ω`,
   crisp subset indicator identification `crispFuzzySet`, pointwise $t$-norm conjunction
   `fuzzyConj`, and the piecewise-linear fuzzy attributes `attrLow10`, `attrMedium10`, `attrHigh10`
   on `[0, 10]` (including exact values at `4` and Ruspini partition unity).
3. **Classic Binary Causal Inference & Ignorability Identification**: potential-outcome average
   treatment effect identification under ignorability and strict treatment overlap.
4. **Diamond Property, Golden Property & Bernoulli Counterexample**: `SatisfiesDiamondProperty`,
   `SatisfiesGoldenProperty`, the `Bernoulli(3/5)` and `Bernoulli(7/10)` impossibility and
   row-normalization counterexamples for `TNorm.godel`, algebraic factorization properties, and
   the Golden Property base-point normalization identity.

## Main declarations

- `kolmogorov_nonneg`, `kolmogorov_real_nonneg`, `kolmogorov_univ`, `kolmogorov_real_univ`,
  `kolmogorov_iUnion`, `kolmogorov_compl`, `kolmogorov_real_compl`, `kolmogorov_union`,
  `kolmogorov_real_union`, `kolmogorov_biUnion_finset`, `kolmogorov_real_biUnion_finset`,
  `kolmogorov_real_iUnion_fintype`: Kolmogorov axioms, complement laws, and finite disjoint
  additivity.
- `FuzzyAttribute`, `fuzzyAttributeOrderIsoLFuzzySet`, `crispFuzzySet_injective`,
  `isCrispFuzzySet_iff_exists_crispFuzzySet`, `fuzzyConj`, `fuzzyConj_comm`, `fuzzyConj_assoc`,
  `fuzzyConj_mono`, `fuzzyConj_top_right`, `fuzzyConj_top_left`, `fuzzyConj_bot_right`,
  `fuzzyConj_bot_left`, `fuzzyConj_crispFuzzySet`: fuzzy attributes and $t$-norm conjunction.
- `attrLow10`, `attrMedium10`, `attrHigh10`, `attrPartition10`, `coe_attrLow10_four`,
  `coe_attrMedium10_four`, `coe_attrHigh10_four`, `attr10_sum_eq_one_on_Icc`,
  `isRuspiniPartition_attrPartition10`: piecewise-linear fuzzy attributes on `[0, 10]`.
- `avgTreatmentEffect_eq_sub_integral`, `sub_integral_eq_sub_cond_integral`,
  `sub_cond_integral_potential_eq_realized`, `causal_ate_identification`,
  `avgTreatmentEffect_eq_cond_realized_sub`, `causal_ate_identification_of_indepFun_pair`,
  `exists_causal_identification_witness`: binary causal identification under ignorability.
- `eventProb`, `diamondRatio`, `SatisfiesDiamondAt`, `SatisfiesDiamondProperty`,
  `SatisfiesGoldenProperty`, `satisfiesDiamondProperty_product_of_indepFun`, `bernoulliX`,
  `bernoulliY`, `HasBernoulliMarginals`, `exists_bernoulliJointMeasure`,
  `bernoulli_diamond_ratios_gt_one`, `not_exists_bernoulli_diamond_godel`,
  `bernoulliRowNormalized`, `bernoulli_rowNormalized_totalProb_ne`,
  `not_exists_bernoulli_golden_godel_real`, `not_exists_bernoulli_golden_godel`,
  `joint_prob_eq_of_satisfiesDiamondProperty`, `diamond_op_comm_on_realized_probs`,
  `SatisfiesDiamondProperty.symm`, `diamond_op_one_right_of_ae_eq`,
  `SatisfiesDiamondProperty.cond_prob_eq_of_ae_eq`, `diamond_op_assoc_on_realized_probs`,
  `golden_base_prob_eq_of_ae_mem`, `golden_base_prob_eq`: Diamond and Golden properties,
  Bernoulli counterexamples, and algebraic/normalization laws.

## Source correspondence

From `arXiv:2205.15016`
(`A_FUNDAMENTAL_PROBABILISTIC_FUZZY_LOGIC_FRAMEWORK_SUITABLE_FOR_CAUSAL_REASONING.tex`,
`arXiv:2205.15016v1`, lines 172–455):

- Section 3 (`\label{Probability Theory}`, lines 172–195): `kolmogorov_nonneg`,
  `kolmogorov_real_nonneg`, `kolmogorov_univ`, `kolmogorov_real_univ`, `kolmogorov_iUnion`,
  `kolmogorov_compl`, `kolmogorov_real_compl`, `kolmogorov_union`, `kolmogorov_real_union`,
  `kolmogorov_biUnion_finset`, `kolmogorov_real_biUnion_finset`, `kolmogorov_real_iUnion_fintype`.
- Section 4 (`\label{Fuzzy Preliminaries}`, `\label{fuzzyattributes}`, `\label{tnorms}`,
  lines 234–310): `FuzzyAttribute`, `fuzzyAttributeOrderIsoLFuzzySet`, `crispFuzzySet_injective`,
  `isCrispFuzzySet_iff_exists_crispFuzzySet`, `fuzzyConj`, `fuzzyConj_comm`, `fuzzyConj_assoc`,
  `fuzzyConj_mono`, `fuzzyConj_top_right`, `fuzzyConj_top_left`, `fuzzyConj_bot_right`,
  `fuzzyConj_bot_left`, `fuzzyConj_crispFuzzySet`, `attrLow10`, `attrMedium10`, `attrHigh10`,
  `attrPartition10`, `coe_attrLow10_four`, `coe_attrMedium10_four`, `coe_attrHigh10_four`,
  `attr10_sum_eq_one_on_Icc`, `isRuspiniPartition_attrPartition10`.
- Section 5 (`\label{cuasalinference}`, lines 312–366): `avgTreatmentEffect_eq_sub_integral`,
  `sub_integral_eq_sub_cond_integral`, `sub_cond_integral_potential_eq_realized`,
  `causal_ate_identification`, `avgTreatmentEffect_eq_cond_realized_sub`,
  `causal_ate_identification_of_indepFun_pair`, `exists_causal_identification_witness`.
- Section 6 (`\label{Problem Setting and Some Motivations}`, `\label{DiamondProperty}`,
  `\eqref{diamondequation}`, `\label{Golden Property}`,
  `\label{FuzzyBasedAssignment Machanism}`, lines 368–455): `eventProb`, `diamondRatio`,
  `SatisfiesDiamondAt`, `SatisfiesDiamondProperty`, `SatisfiesGoldenProperty`,
  `satisfiesDiamondProperty_product_of_indepFun`, `bernoulliX`, `bernoulliY`,
  `HasBernoulliMarginals`, `exists_bernoulliJointMeasure`, `bernoulli_diamond_ratios_gt_one`,
  `not_exists_bernoulli_diamond_godel`, `bernoulliRowNormalized`,
  `bernoulli_rowNormalized_totalProb_ne`, `not_exists_bernoulli_golden_godel_real`,
  `not_exists_bernoulli_golden_godel`, `joint_prob_eq_of_satisfiesDiamondProperty`,
  `diamond_op_comm_on_realized_probs`, `SatisfiesDiamondProperty.symm`,
  `diamond_op_one_right_of_ae_eq`, `SatisfiesDiamondProperty.cond_prob_eq_of_ae_eq`,
  `diamond_op_assoc_on_realized_probs`, `golden_base_prob_eq_of_ae_mem`, `golden_base_prob_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2205_15016

open Function MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal NNReal

section KolmogorovAxioms

/-- First Kolmogorov axiom: every event has nonnegative probability in `ℝ≥0∞`. -/
theorem kolmogorov_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (E : Set Ω) :
    0 ≤ P E :=
  zero_le

/-- First Kolmogorov axiom in real-valued form: `0 ≤ P.real E`. -/
theorem kolmogorov_real_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (E : Set Ω) :
    0 ≤ P.real E :=
  measureReal_nonneg

/-- Second Kolmogorov axiom: the sample space has total probability `1`. -/
theorem kolmogorov_univ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] : P Set.univ = 1 :=
  measure_univ

/-- Second Kolmogorov axiom in real-valued form: `P.real Set.univ = 1`. -/
theorem kolmogorov_real_univ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] : P.real Set.univ = 1 :=
  probReal_univ

/-- Third Kolmogorov axiom: countable additivity on pairwise disjoint measurable events. -/
theorem kolmogorov_iUnion {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {E : ℕ → Set Ω}
    (hm : ∀ n, MeasurableSet (E n)) (hd : Pairwise (Disjoint on E)) :
    P (⋃ n, E n) = ∑' n, P (E n) :=
  measure_iUnion hd hm

/-- Complement probability rule `P Eᶜ = 1 - P E` derived from Kolmogorov's axioms. -/
theorem kolmogorov_compl {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {E : Set Ω} (hE : MeasurableSet E) :
    P Eᶜ = 1 - P E :=
  prob_compl_eq_one_sub hE

/-- Real-valued complement probability rule `P.real Eᶜ = 1 - P.real E`. -/
theorem kolmogorov_real_compl {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {E : Set Ω} (hE : MeasurableSet E) :
    P.real Eᶜ = 1 - P.real E :=
  probReal_compl_eq_one_sub hE

/-- Binary disjoint additivity of a measure `P` in `ℝ≥0∞`. -/
theorem kolmogorov_union {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {E₁ E₂ : Set Ω}
    (hd : Disjoint E₁ E₂) (hE₂ : MeasurableSet E₂) :
    P (E₁ ∪ E₂) = P E₁ + P E₂ :=
  measure_union hd hE₂

/-- Binary disjoint additivity of a finite measure `P` in `ℝ`. -/
theorem kolmogorov_real_union {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {E₁ E₂ : Set Ω} (hd : Disjoint E₁ E₂) (hE₂ : MeasurableSet E₂) :
    P.real (E₁ ∪ E₂) = P.real E₁ + P.real E₂ :=
  measureReal_union hd hE₂

/-- Finite disjoint additivity over an arbitrary `Finset` of measurable events in `ℝ≥0∞`. -/
theorem kolmogorov_biUnion_finset {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {s : Finset ι} {E : ι → Set Ω} (hd : Set.PairwiseDisjoint (↑s) E)
    (hm : ∀ i ∈ s, MeasurableSet (E i)) :
    P (⋃ i ∈ s, E i) = ∑ i ∈ s, P (E i) :=
  measure_biUnion_finset hd hm

/-- Finite disjoint additivity over an arbitrary `Finset` of measurable events in `ℝ`. -/
theorem kolmogorov_real_biUnion_finset {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {s : Finset ι} {E : ι → Set Ω} (hd : Set.PairwiseDisjoint (↑s) E)
    (hm : ∀ i ∈ s, MeasurableSet (E i)) :
    P.real (⋃ i ∈ s, E i) = ∑ i ∈ s, P.real (E i) :=
  measureReal_biUnion_finset hd hm

/-- Finite disjoint additivity over a finite index type `ι` of measurable events in `ℝ`. -/
theorem kolmogorov_real_iUnion_fintype {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) [IsFiniteMeasure P] {E : ι → Set Ω} (hd : Pairwise (Disjoint on E))
    (hm : ∀ i, MeasurableSet (E i)) :
    P.real (⋃ i, E i) = ∑ i, P.real (E i) :=
  measureReal_iUnion_fintype hd hm

end KolmogorovAxioms

section FuzzyAttributes

/-- A fuzzy attribute (or fuzzy subset) on a sample space `Ω`, represented by its membership
function `Ω → unitInterval` taking values in `[0, 1]`. -/
abbrev FuzzyAttribute (Ω : Type*) := Ω → unitInterval

/-- Order isomorphism identifying `FuzzyAttribute Ω` with unit-interval-valued
`FuzzySet.LFuzzySet unitInterval Ω`. -/
def fuzzyAttributeOrderIsoLFuzzySet (Ω : Type*) :
    FuzzyAttribute Ω ≃o FuzzySet.LFuzzySet unitInterval Ω :=
  fuzzySetOrderIsoLFuzzySet Ω

/-- Pointwise evaluation of `fuzzyAttributeOrderIsoLFuzzySet`. -/
@[simp, grind =]
lemma fuzzyAttributeOrderIsoLFuzzySet_apply {Ω : Type*} (A : FuzzyAttribute Ω) (ω : Ω) :
    fuzzyAttributeOrderIsoLFuzzySet Ω A ω = A ω := rfl

/-- Pointwise evaluation of the inverse of `fuzzyAttributeOrderIsoLFuzzySet`. -/
@[simp, grind =]
lemma fuzzyAttributeOrderIsoLFuzzySet_symm_apply {Ω : Type*}
    (μ : FuzzySet.LFuzzySet unitInterval Ω) (ω : Ω) :
    (fuzzyAttributeOrderIsoLFuzzySet Ω).symm μ ω = μ ω := rfl

/-- Crisp indicator embedding `s ↦ crispFuzzySet s` from `Set Ω` into `FuzzyAttribute Ω` is
injective. -/
theorem crispFuzzySet_injective {Ω : Type*} :
    Function.Injective (crispFuzzySet (U := Ω)) := by
  intro s t h
  ext ω
  have hω := congrFun h ω
  by_cases hs : ω ∈ s <;> by_cases ht : ω ∈ t
  · exact iff_of_true hs ht
  · exfalso
    rw [crispFuzzySet_of_mem hs, crispFuzzySet_of_notMem ht] at hω
    exact one_ne_zero hω
  · exfalso
    rw [crispFuzzySet_of_notMem hs, crispFuzzySet_of_mem ht] at hω
    exact zero_ne_one hω
  · exact iff_of_false hs ht

/-- A fuzzy attribute `A : FuzzyAttribute Ω` is crisp if and only if it is the indicator fuzzy
set `crispFuzzySet s` of some subset `s : Set Ω`. -/
theorem isCrispFuzzySet_iff_exists_crispFuzzySet {Ω : Type*} {A : FuzzyAttribute Ω} :
    IsCrispFuzzySet A ↔ ∃ s : Set Ω, A = crispFuzzySet s := by
  refine ⟨fun hA ↦ ⟨{ω | A ω = 1}, funext fun ω ↦ ?_⟩,
    fun ⟨s, hs⟩ ↦ hs ▸ isCrispFuzzySet_crispFuzzySet s⟩
  rcases hA ω with h0 | h1
  · have hnot : ω ∉ {ω' | A ω' = 1} := fun hmem ↦ zero_ne_one (h0.symm.trans hmem)
    rw [h0, crispFuzzySet_of_notMem hnot]
  · rw [h1, crispFuzzySet_of_mem h1]

/-- Pointwise $t$-norm conjunction `(A & B)(ω) = T(A(ω), B(ω))` of two fuzzy attributes `A` and `B`
with respect to a triangular norm `T`. -/
def fuzzyConj {Ω : Type*} (T : TNorm) (A B : FuzzyAttribute Ω) : FuzzyAttribute Ω :=
  fun ω ↦ T (A ω) (B ω)

/-- Function-level definitional unfolding of `fuzzyConj`. -/
lemma fuzzyConj_def {Ω : Type*} (T : TNorm) (A B : FuzzyAttribute Ω) :
    fuzzyConj T A B = fun ω ↦ T (A ω) (B ω) := rfl

/-- Pointwise evaluation of `fuzzyConj`. -/
@[simp, grind =]
lemma fuzzyConj_apply {Ω : Type*} (T : TNorm) (A B : FuzzyAttribute Ω) (ω : Ω) :
    fuzzyConj T A B ω = T (A ω) (B ω) := rfl

/-- Commutativity of $t$-norm conjunction on fuzzy attributes. -/
theorem fuzzyConj_comm {Ω : Type*} (T : TNorm) (A B : FuzzyAttribute Ω) :
    fuzzyConj T A B = fuzzyConj T B A :=
  funext fun ω ↦ T.comm (A ω) (B ω)

/-- Associativity of $t$-norm conjunction on fuzzy attributes. -/
theorem fuzzyConj_assoc {Ω : Type*} (T : TNorm) (A B C : FuzzyAttribute Ω) :
    fuzzyConj T (fuzzyConj T A B) C = fuzzyConj T A (fuzzyConj T B C) :=
  funext fun ω ↦ T.assoc (A ω) (B ω) (C ω)

/-- Joint monotonicity of $t$-norm conjunction on fuzzy attributes. -/
theorem fuzzyConj_mono {Ω : Type*} (T : TNorm) {A₁ A₂ B₁ B₂ : FuzzyAttribute Ω}
    (hA : A₁ ≤ A₂) (hB : B₁ ≤ B₂) :
    fuzzyConj T A₁ B₁ ≤ fuzzyConj T A₂ B₂ :=
  fun ω ↦ T.mono (hA ω) (hB ω)

/-- Right `1`-neutrality of $t$-norm conjunction: `fuzzyConj T A ⊤ = A`. -/
@[simp]
theorem fuzzyConj_top_right {Ω : Type*} (T : TNorm) (A : FuzzyAttribute Ω) :
    fuzzyConj T A ⊤ = A :=
  funext fun ω ↦ T.one_right (A ω)

/-- Left `1`-neutrality of $t$-norm conjunction: `fuzzyConj T ⊤ A = A`. -/
@[simp]
theorem fuzzyConj_top_left {Ω : Type*} (T : TNorm) (A : FuzzyAttribute Ω) :
    fuzzyConj T ⊤ A = A :=
  funext fun ω ↦ T.one_left (A ω)

/-- Right `0`-annihilation of $t$-norm conjunction: `fuzzyConj T A ⊥ = ⊥`. -/
@[simp]
theorem fuzzyConj_bot_right {Ω : Type*} (T : TNorm) (A : FuzzyAttribute Ω) :
    fuzzyConj T A ⊥ = ⊥ :=
  funext fun ω ↦ T.zero_right (A ω)

/-- Left `0`-annihilation of $t$-norm conjunction: `fuzzyConj T ⊥ A = ⊥`. -/
@[simp]
theorem fuzzyConj_bot_left {Ω : Type*} (T : TNorm) (A : FuzzyAttribute Ω) :
    fuzzyConj T ⊥ A = ⊥ :=
  funext fun ω ↦ T.zero_left (A ω)

/-- Agreement of $t$-norm conjunction with crisp set intersection on indicator fuzzy sets:
`fuzzyConj T (crispFuzzySet s) (crispFuzzySet t) = crispFuzzySet (s ∩ t)`. -/
theorem fuzzyConj_crispFuzzySet {Ω : Type*} (T : TNorm) (s t : Set Ω) :
    fuzzyConj T (crispFuzzySet s) (crispFuzzySet t) = crispFuzzySet (s ∩ t) := by
  funext ω
  by_cases hs : ω ∈ s <;> by_cases ht : ω ∈ t
  · rw [fuzzyConj_apply, crispFuzzySet_of_mem hs, crispFuzzySet_of_mem ht,
      crispFuzzySet_of_mem (by simp [hs, ht]), T.one_left]
  · rw [fuzzyConj_apply, crispFuzzySet_of_mem hs, crispFuzzySet_of_notMem ht,
      crispFuzzySet_of_notMem (by simp [ht]), T.zero_right]
  · rw [fuzzyConj_apply, crispFuzzySet_of_notMem hs, crispFuzzySet_of_mem ht,
      crispFuzzySet_of_notMem (by simp [hs]), T.zero_left]
  · rw [fuzzyConj_apply, crispFuzzySet_of_notMem hs, crispFuzzySet_of_notMem ht,
      crispFuzzySet_of_notMem (by simp [hs]), T.zero_left]

/-- Gödel $t$-norm conjunction agrees with pointwise lattice meet `A ⊓ B`. -/
theorem fuzzyConj_godel_eq_inf {Ω : Type*} (A B : FuzzyAttribute Ω) :
    fuzzyConj TNorm.godel A B = A ⊓ B :=
  funext fun ω ↦ TNorm.godel_apply (A ω) (B ω)

/-- Pointwise dominance between triangular norms lifts to `fuzzyConj`. -/
theorem fuzzyConj_le_fuzzyConj_of_le {Ω : Type*} {T₁ T₂ : TNorm} (hT : T₁ ≤ T₂)
    (A B : FuzzyAttribute Ω) :
    fuzzyConj T₁ A B ≤ fuzzyConj T₂ A B :=
  fun ω ↦ hT (A ω) (B ω)

/-- Piecewise-linear "low" fuzzy attribute on `[0, 10]`, equal to `1 - x / 5` on `[0, 5]` and `0`
on `[5, 10]`. -/
noncomputable def attrLow10 (x : ℝ) : unitInterval :=
  ⟨max 0 (min 1 ((5 - x) / 5)),
    le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩

/-- Real-valued formula for `attrLow10`. -/
@[simp, grind =]
lemma coe_attrLow10 (x : ℝ) : (attrLow10 x : ℝ) = max 0 (min 1 ((5 - x) / 5)) := rfl

/-- Piecewise-linear "medium" fuzzy attribute on `[0, 10]`, equal to `x / 5` on `[0, 5]` and
`(10 - x) / 5` on `[5, 10]`. -/
noncomputable def attrMedium10 (x : ℝ) : unitInterval :=
  ⟨max 0 (min (x / 5) ((10 - x) / 5)),
    le_max_left 0 _,
    max_le zero_le_one (by
      linarith [min_le_left (x / 5) ((10 - x) / 5), min_le_right (x / 5) ((10 - x) / 5)])⟩

/-- Real-valued formula for `attrMedium10`. -/
@[simp, grind =]
lemma coe_attrMedium10 (x : ℝ) :
    (attrMedium10 x : ℝ) = max 0 (min (x / 5) ((10 - x) / 5)) := rfl

/-- Piecewise-linear "high" fuzzy attribute on `[0, 10]`, equal to `0` on `[0, 5]` and
`(x - 5) / 5` on `[5, 10]`. -/
noncomputable def attrHigh10 (x : ℝ) : unitInterval :=
  ⟨max 0 (min 1 ((x - 5) / 5)),
    le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩

/-- Real-valued formula for `attrHigh10`. -/
@[simp, grind =]
lemma coe_attrHigh10 (x : ℝ) : (attrHigh10 x : ℝ) = max 0 (min 1 ((x - 5) / 5)) := rfl

/-- On `[0, 5]`, `attrLow10 x` equals `1 - x / 5`. -/
lemma coe_attrLow10_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc 0 5) :
    (attrLow10 x : ℝ) = 1 - x / 5 := by
  rcases hx with ⟨h0, h5⟩
  rw [coe_attrLow10, min_eq_right (by linarith), max_eq_right (by linarith)]
  ring

/-- For `5 ≤ x`, `attrLow10 x` vanishes. -/
lemma coe_attrLow10_of_ge_five {x : ℝ} (hx : 5 ≤ x) :
    (attrLow10 x : ℝ) = 0 := by
  rw [coe_attrLow10, min_eq_right (by linarith), max_eq_left (by linarith)]

/-- On `[0, 5]`, `attrMedium10 x` equals `x / 5`. -/
lemma coe_attrMedium10_of_mem_Icc_left {x : ℝ} (hx : x ∈ Set.Icc 0 5) :
    (attrMedium10 x : ℝ) = x / 5 := by
  rcases hx with ⟨h0, h5⟩
  rw [coe_attrMedium10, min_eq_left (by linarith), max_eq_right (by linarith)]

/-- On `[5, 10]`, `attrMedium10 x` equals `(10 - x) / 5`. -/
lemma coe_attrMedium10_of_mem_Icc_right {x : ℝ} (hx : x ∈ Set.Icc 5 10) :
    (attrMedium10 x : ℝ) = (10 - x) / 5 := by
  rcases hx with ⟨h5, h10⟩
  rw [coe_attrMedium10, min_eq_right (by linarith), max_eq_right (by linarith)]

/-- For `x ≤ 5`, `attrHigh10 x` vanishes. -/
lemma coe_attrHigh10_of_le_five {x : ℝ} (hx : x ≤ 5) :
    (attrHigh10 x : ℝ) = 0 := by
  rw [coe_attrHigh10, min_eq_right (by linarith), max_eq_left (by linarith)]

/-- On `[5, 10]`, `attrHigh10 x` equals `(x - 5) / 5`. -/
lemma coe_attrHigh10_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc 5 10) :
    (attrHigh10 x : ℝ) = (x - 5) / 5 := by
  rcases hx with ⟨h5, h10⟩
  rw [coe_attrHigh10, min_eq_right (by linarith), max_eq_right (by linarith)]

/-- Exact membership degree of `4` in `attrLow10`: `1 / 5`. -/
theorem coe_attrLow10_four : (attrLow10 4 : ℝ) = 1 / 5 := by
  rw [coe_attrLow10_of_mem_Icc ⟨by norm_num, by norm_num⟩]
  norm_num

/-- Exact membership degree of `4` in `attrMedium10`: `4 / 5`. -/
theorem coe_attrMedium10_four : (attrMedium10 4 : ℝ) = 4 / 5 := by
  rw [coe_attrMedium10_of_mem_Icc_left ⟨by norm_num, by norm_num⟩]

/-- Exact membership degree of `4` in `attrHigh10`: `0`. -/
theorem coe_attrHigh10_four : (attrHigh10 4 : ℝ) = 0 :=
  coe_attrHigh10_of_le_five (by norm_num)

/-- Ruspini partition sum of `attrLow10`, `attrMedium10`, and `attrHigh10` on `[0, 10]`. -/
theorem attr10_sum_eq_one_on_Icc {x : ℝ} (hx : x ∈ Set.Icc 0 10) :
    (attrLow10 x : ℝ) + (attrMedium10 x : ℝ) + (attrHigh10 x : ℝ) = 1 := by
  by_cases h5 : x ≤ 5
  · rw [coe_attrLow10_of_mem_Icc ⟨hx.1, h5⟩, coe_attrMedium10_of_mem_Icc_left ⟨hx.1, h5⟩,
      coe_attrHigh10_of_le_five h5]
    ring
  · have h5' : 5 ≤ x := le_of_not_ge h5
    rw [coe_attrLow10_of_ge_five h5', coe_attrMedium10_of_mem_Icc_right ⟨h5', hx.2⟩,
      coe_attrHigh10_of_mem_Icc ⟨h5', hx.2⟩]
    ring

/-- Global Ruspini partition sum of `attrLow10`, `attrMedium10`, and `attrHigh10` on `ℝ`. -/
theorem attr10_sum_eq_one (x : ℝ) :
    (attrLow10 x : ℝ) + (attrMedium10 x : ℝ) + (attrHigh10 x : ℝ) = 1 := by
  simp only [coe_attrLow10, coe_attrMedium10, coe_attrHigh10, max_def, min_def]
  split_ifs <;> linarith

/-- The three-element linguistic fuzzy partition `(low, medium, high)` on `ℝ`. -/
noncomputable def attrPartition10 : Fin 3 → FuzzyAttribute ℝ :=
  ![attrLow10, attrMedium10, attrHigh10]

/-- `attrPartition10` forms a Ruspini partition of `ℝ`. -/
theorem isRuspiniPartition_attrPartition10 : IsRuspiniPartition attrPartition10 := by
  rw [isRuspiniPartition_iff]
  intro x
  rw [Fin.sum_univ_three]
  exact attr10_sum_eq_one x

/-- Restriction of `attrPartition10` to `[0, 10]` forms a Ruspini partition of `Set.Icc 0 10`. -/
theorem isRuspiniPartition_attrPartition10_Icc :
    IsRuspiniPartition (fun i (x : Set.Icc (0 : ℝ) 10) ↦ attrPartition10 i x.1) := by
  rw [isRuspiniPartition_iff]
  intro x
  rw [Fin.sum_univ_three]
  exact attr10_sum_eq_one_on_Icc x.2

/-- Continuity of `attrLow10` on `ℝ`. -/
theorem continuous_attrLow10 : Continuous attrLow10 :=
  Continuous.subtype_mk
    (continuous_const.max (continuous_const.min ((continuous_const.sub continuous_id).div_const 5)))
    _

/-- Continuity of `attrMedium10` on `ℝ`. -/
theorem continuous_attrMedium10 : Continuous attrMedium10 :=
  Continuous.subtype_mk
    (continuous_const.max
      ((continuous_id.div_const 5).min ((continuous_const.sub continuous_id).div_const 5)))
    _

/-- Continuity of `attrHigh10` on `ℝ`. -/
theorem continuous_attrHigh10 : Continuous attrHigh10 :=
  Continuous.subtype_mk
    (continuous_const.max (continuous_const.min ((continuous_id.sub continuous_const).div_const 5)))
    _

/-- `attrLow10` is a normal fuzzy attribute (attaining `1` at `0`). -/
theorem isNormalFuzzySet_attrLow10 : IsNormalFuzzySet attrLow10 := by
  rw [isNormalFuzzySet_iff]
  refine ⟨0, Subtype.ext ?_⟩
  rw [coe_attrLow10_of_mem_Icc ⟨le_rfl, by norm_num⟩]
  norm_num

/-- `attrMedium10` is a normal fuzzy attribute (attaining `1` at `5`). -/
theorem isNormalFuzzySet_attrMedium10 : IsNormalFuzzySet attrMedium10 := by
  rw [isNormalFuzzySet_iff]
  refine ⟨5, Subtype.ext ?_⟩
  rw [coe_attrMedium10_of_mem_Icc_left ⟨by norm_num, le_rfl⟩]
  norm_num

/-- `attrHigh10` is a normal fuzzy attribute (attaining `1` at `10`). -/
theorem isNormalFuzzySet_attrHigh10 : IsNormalFuzzySet attrHigh10 := by
  rw [isNormalFuzzySet_iff]
  refine ⟨10, Subtype.ext ?_⟩
  rw [coe_attrHigh10_of_mem_Icc ⟨by norm_num, le_rfl⟩]
  norm_num

end FuzzyAttributes

section CausalInference

private lemma integral_cond_eq_setAverage {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (s : Set Ω) (f : Ω → ℝ) :
    ∫ ω, f ω ∂P[|s] = ⨍ ω in s, f ω ∂P := by
  rw [ProbabilityTheory.cond, ← setAverage_eq']

/-- Linearity step of binary ATE: `avgTreatmentEffect (Bool.rec Y₀ Y₁) P = ∫ Y₁ ∂P - ∫ Y₀ ∂P`. -/
theorem avgTreatmentEffect_eq_sub_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y₀ Y₁ : Ω → ℝ} (hY₀ : Integrable Y₀ P) (hY₁ : Integrable Y₁ P) :
    avgTreatmentEffect (Bool.rec Y₀ Y₁) P = (∫ ω, Y₁ ω ∂P) - (∫ ω, Y₀ ω ∂P) :=
  avgTreatmentEffect_eq_sub (Y := Bool.rec Y₀ Y₁) hY₀ hY₁

/-- Ignorability step of binary ATE identification: under `IndepFun Y₀ T P`, `IndepFun Y₁ T P`,
and positive treatment/control probabilities, marginal expectations equal conditional expectations
given `T = true` and `T = false`. -/
theorem sub_integral_eq_sub_cond_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : Ω → Bool} (hT : Measurable T)
    {Y₀ Y₁ : Ω → ℝ} (hY₀ : Integrable Y₀ P) (hY₁ : Integrable Y₁ P)
    (h₁ : 0 < P.real {ω | T ω = true}) (h₀ : 0 < P.real {ω | T ω = false})
    (hind₀ : IndepFun Y₀ T P) (hind₁ : IndepFun Y₁ T P) :
    (∫ ω, Y₁ ω ∂P) - (∫ ω, Y₀ ω ∂P) =
      (∫ ω, Y₁ ω ∂P[|{ω | T ω = true}]) - (∫ ω, Y₀ ω ∂P[|{ω | T ω = false}]) := by
  have h₁' : P {ω | T ω = true} ≠ 0 :=
    (measureReal_ne_zero_iff (measure_ne_top P _)).mp h₁.ne'
  have h₀' : P {ω | T ω = false} ≠ 0 :=
    (measureReal_ne_zero_iff (measure_ne_top P _)).mp h₀.ne'
  rw [integral_cond_eq_setAverage, integral_cond_eq_setAverage,
    setAverage_true_eq_integral_of_indepFun (Y := Bool.rec Y₀ Y₁) hT h₁' hY₁ hind₁.symm,
    setAverage_false_eq_integral_of_indepFun (Y := Bool.rec Y₀ Y₁) hT h₀' hY₀ hind₀.symm]

/-- Consistency step of binary ATE identification: conditional expectations of potential outcomes
given `T = true` and `T = false` equal conditional expectations of the realized outcome
`realizedOutcome T (Bool.rec Y₀ Y₁)`. -/
theorem sub_cond_integral_potential_eq_realized {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : Ω → Bool} (hT : Measurable T) (Y₀ Y₁ : Ω → ℝ) :
    (∫ ω, Y₁ ω ∂P[|{ω | T ω = true}]) - (∫ ω, Y₀ ω ∂P[|{ω | T ω = false}]) =
      (∫ ω, realizedOutcome T (Bool.rec Y₀ Y₁) ω ∂P[|{ω | T ω = true}]) -
        (∫ ω, realizedOutcome T (Bool.rec Y₀ Y₁) ω ∂P[|{ω | T ω = false}]) := by
  rw [integral_cond_eq_setAverage, integral_cond_eq_setAverage,
    integral_cond_eq_setAverage, integral_cond_eq_setAverage,
    ← setAverage_realizedOutcome_true (Y := Bool.rec Y₀ Y₁) hT,
    ← setAverage_realizedOutcome_false (Y := Bool.rec Y₀ Y₁) hT]

/-- Full three-step binary causal identification chain under ignorability and treatment overlap. -/
theorem causal_ate_identification {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : Ω → Bool} (hT : Measurable T)
    {Y₀ Y₁ : Ω → ℝ} (hY₀ : Integrable Y₀ P) (hY₁ : Integrable Y₁ P)
    (h₁ : 0 < P.real {ω | T ω = true}) (h₀ : 0 < P.real {ω | T ω = false})
    (hind₀ : IndepFun Y₀ T P) (hind₁ : IndepFun Y₁ T P) :
    avgTreatmentEffect (Bool.rec Y₀ Y₁) P = (∫ ω, Y₁ ω ∂P) - (∫ ω, Y₀ ω ∂P) ∧
    (∫ ω, Y₁ ω ∂P) - (∫ ω, Y₀ ω ∂P) =
      (∫ ω, Y₁ ω ∂P[|{ω | T ω = true}]) - (∫ ω, Y₀ ω ∂P[|{ω | T ω = false}]) ∧
    (∫ ω, Y₁ ω ∂P[|{ω | T ω = true}]) - (∫ ω, Y₀ ω ∂P[|{ω | T ω = false}]) =
      (∫ ω, realizedOutcome T (Bool.rec Y₀ Y₁) ω ∂P[|{ω | T ω = true}]) -
        (∫ ω, realizedOutcome T (Bool.rec Y₀ Y₁) ω ∂P[|{ω | T ω = false}]) :=
  ⟨avgTreatmentEffect_eq_sub_integral hY₀ hY₁,
    sub_integral_eq_sub_cond_integral hT hY₀ hY₁ h₁ h₀ hind₀ hind₁,
    sub_cond_integral_potential_eq_realized hT Y₀ Y₁⟩

/-- Direct identification of `avgTreatmentEffect (Bool.rec Y₀ Y₁) P` as the difference of
conditional expectations of `realizedOutcome T (Bool.rec Y₀ Y₁)` given `T = true` and
`T = false`. -/
theorem avgTreatmentEffect_eq_cond_realized_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : Ω → Bool} (hT : Measurable T)
    {Y₀ Y₁ : Ω → ℝ} (hY₀ : Integrable Y₀ P) (hY₁ : Integrable Y₁ P)
    (h₁ : 0 < P.real {ω | T ω = true}) (h₀ : 0 < P.real {ω | T ω = false})
    (hind₀ : IndepFun Y₀ T P) (hind₁ : IndepFun Y₁ T P) :
    avgTreatmentEffect (Bool.rec Y₀ Y₁) P =
      (∫ ω, realizedOutcome T (Bool.rec Y₀ Y₁) ω ∂P[|{ω | T ω = true}]) -
        (∫ ω, realizedOutcome T (Bool.rec Y₀ Y₁) ω ∂P[|{ω | T ω = false}]) := by
  rcases causal_ate_identification hT hY₀ hY₁ h₁ h₀ hind₀ hind₁ with ⟨hstep₁, hstep₂, hstep₃⟩
  exact hstep₁.trans (hstep₂.trans hstep₃)

/-- Binary causal identification under joint independence `IndepFun (fun ω ↦ (Y₀ ω, Y₁ ω)) T P`
of the potential-outcome pair `(Y₀, Y₁)` from treatment assignment `T`. -/
theorem causal_ate_identification_of_indepFun_pair {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : Ω → Bool} (hT : Measurable T)
    {Y₀ Y₁ : Ω → ℝ} (hY₀ : Integrable Y₀ P) (hY₁ : Integrable Y₁ P)
    (h₁ : 0 < P.real {ω | T ω = true}) (h₀ : 0 < P.real {ω | T ω = false})
    (hind : IndepFun (fun ω ↦ (Y₀ ω, Y₁ ω)) T P) :
    avgTreatmentEffect (Bool.rec Y₀ Y₁) P =
      (∫ ω, realizedOutcome T (Bool.rec Y₀ Y₁) ω ∂P[|{ω | T ω = true}]) -
        (∫ ω, realizedOutcome T (Bool.rec Y₀ Y₁) ω ∂P[|{ω | T ω = false}]) :=
  avgTreatmentEffect_eq_cond_realized_sub hT hY₀ hY₁ h₁ h₀
    (hind.comp measurable_fst measurable_id)
    (hind.comp measurable_snd measurable_id)

private noncomputable def fairCoinPMF : PMF Bool :=
  PMF.ofFintype (fun _ : Bool ↦ ((1 / 2 : ℝ≥0) : ℝ≥0∞)) (by
    rw [Fintype.sum_bool, ← ENNReal.coe_add, add_halves, ENNReal.coe_one])

/-- Non-vacuity witness showing that the ignorability, overlap, and integrability hypotheses of
`causal_ate_identification` are jointly satisfied on a non-degenerate probability space. -/
theorem exists_causal_identification_witness :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (T : Bool → Bool) (Y₀ Y₁ : Bool → ℝ),
      Measurable T ∧ Integrable Y₀ P ∧ Integrable Y₁ P ∧
      0 < P.real {ω | T ω = true} ∧ 0 < P.real {ω | T ω = false} ∧
      IndepFun Y₀ T P ∧ IndepFun Y₁ T P ∧
      avgTreatmentEffect (Bool.rec Y₀ Y₁) P = 1 := by
  let P : Measure Bool := fairCoinPMF.toMeasure
  let T : Bool → Bool := id
  let Y₀ : Bool → ℝ := fun _ ↦ 0
  let Y₁ : Bool → ℝ := fun _ ↦ 1
  have hT : Measurable T := measurable_id
  have hY₀ : Integrable Y₀ P := integrable_const 0
  have hY₁ : Integrable Y₁ P := integrable_const 1
  have hpre_true : ({ω : Bool | T ω = true} : Set Bool) = {true} := by
    ext b; cases b <;> simp [T]
  have hpre_false : ({ω : Bool | T ω = false} : Set Bool) = {false} := by
    ext b; cases b <;> simp [T]
  have h1_meas : P {ω | T ω = true} = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [hpre_true, fairCoinPMF.toMeasure_apply_singleton true (measurableSet_singleton true)]
    rfl
  have h0_meas : P {ω | T ω = false} = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [hpre_false, fairCoinPMF.toMeasure_apply_singleton false (measurableSet_singleton false)]
    rfl
  have h₁ : 0 < P.real {ω | T ω = true} := by
    rw [measureReal_def, h1_meas, ENNReal.coe_toReal]
    norm_num
  have h₀ : 0 < P.real {ω | T ω = false} := by
    rw [measureReal_def, h0_meas, ENNReal.coe_toReal]
    norm_num
  have hind₀ : IndepFun Y₀ T P := indepFun_const_left (0 : ℝ) T
  have hind₁ : IndepFun Y₁ T P := indepFun_const_left (1 : ℝ) T
  have hate : avgTreatmentEffect (Bool.rec Y₀ Y₁) P = 1 := by
    rw [avgTreatmentEffect_eq_sub_integral hY₀ hY₁]
    simp only [Y₀, Y₁, integral_const, probReal_univ, smul_eq_mul, mul_one, mul_zero, sub_zero]
  exact ⟨P, inferInstance, T, Y₀, Y₁, hT, hY₀, hY₁, h₁, h₀, hind₀, hind₁, hate⟩

end CausalInference

section DiamondAndGoldenProperties

/-- Real-valued probability `P.real E` of an event `E` packaged as an element of `[0, 1]`. -/
noncomputable def eventProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (E : Set Ω) : unitInterval :=
  ⟨P.real E, measureReal_nonneg, measureReal_le_one⟩

/-- Real coercion of `eventProb P E` equals `P.real E`. -/
@[simp, grind =]
lemma coe_eventProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (E : Set Ω) :
    (eventProb P E : ℝ) = P.real E := rfl

/-- `eventProb P Set.univ` equals `1`. -/
@[simp]
lemma eventProb_univ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] :
    eventProb P Set.univ = 1 :=
  Subtype.ext probReal_univ

/-- `eventProb P ∅` equals `0`. -/
@[simp]
lemma eventProb_empty {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] :
    eventProb P ∅ = 0 :=
  Subtype.ext measureReal_empty

/-- If `E` holds `P`-almost everywhere, then `eventProb P E = 1`. -/
lemma eventProb_eq_one_of_ae_mem {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E : Set Ω} (hE : ∀ᵐ ω ∂P, ω ∈ E) :
    eventProb P E = 1 := by
  have heq : E =ᵐ[P] Set.univ := by
    filter_upwards [hE] with ω hω
    exact iff_of_true hω (Set.mem_univ ω)
  exact Subtype.ext ((measureReal_congr heq).trans probReal_univ)

/-- The Diamond ratio `T(P(X = x), P(Y = y)) / P(Y = y)` associated with random variables
`X, Y : Ω → ℝ` and a triangular norm `T`. -/
noncomputable def diamondRatio {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X Y : Ω → ℝ) (T : TNorm) (x y : ℝ) : ℝ :=
  (T (eventProb P (X ⁻¹' {x})) (eventProb P (Y ⁻¹' {y})) : ℝ) / P.real (Y ⁻¹' {y})

/-- Definitional unfolding of `diamondRatio`. -/
lemma diamondRatio_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X Y : Ω → ℝ) (T : TNorm) (x y : ℝ) :
    diamondRatio P X Y T x y =
      (T (eventProb P (X ⁻¹' {x})) (eventProb P (Y ⁻¹' {y})) : ℝ) / P.real (Y ⁻¹' {y}) := rfl

/-- The conditional distribution of `X` given `Y = y` satisfies the Diamond Property with
respect to the triangular norm `T` when `P(X = x | Y = y) = T(P(X = x), P(Y = y)) / P(Y = y)`
for every `x : ℝ`. -/
def SatisfiesDiamondAt {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X Y : Ω → ℝ) (T : TNorm) (y : ℝ) : Prop :=
  ∀ x : ℝ,
    (P[|Y ⁻¹' {y}]).real (X ⁻¹' {x}) =
      (T (eventProb P (X ⁻¹' {x})) (eventProb P (Y ⁻¹' {y})) : ℝ) / P.real (Y ⁻¹' {y})

/-- Definitional unfolding of `SatisfiesDiamondAt`. -/
@[simp, grind =]
lemma satisfiesDiamondAt_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {T : TNorm} {y : ℝ} :
    SatisfiesDiamondAt P X Y T y ↔
      ∀ x : ℝ,
        (P[|Y ⁻¹' {y}]).real (X ⁻¹' {x}) =
          (T (eventProb P (X ⁻¹' {x})) (eventProb P (Y ⁻¹' {y})) : ℝ) / P.real (Y ⁻¹' {y}) :=
  Iff.rfl

/-- Random variables `X, Y : Ω → ℝ` satisfy the Diamond Property with respect to a triangular
norm `T` when `SatisfiesDiamondAt P X Y T y` holds for every `y : ℝ` with
`0 < P.real (Y ⁻¹' {y})`. -/
def SatisfiesDiamondProperty {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X Y : Ω → ℝ) (T : TNorm) : Prop :=
  ∀ y : ℝ, 0 < P.real (Y ⁻¹' {y}) → SatisfiesDiamondAt P X Y T y

/-- Definitional unfolding of `SatisfiesDiamondProperty`. -/
@[simp, grind =]
lemma satisfiesDiamondProperty_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {T : TNorm} :
    SatisfiesDiamondProperty P X Y T ↔
      ∀ y : ℝ, 0 < P.real (Y ⁻¹' {y}) → SatisfiesDiamondAt P X Y T y :=
  Iff.rfl

/-- The conditional distribution of `X` given `Y = y` satisfies the Golden Property with respect
to base point `x₀ : ℝ` and triangular norm `T` when
`P(X = x | Y = y) = T(P(X = x), P(Y = y)) / P(Y = y)` for every `x ≠ x₀`. -/
def SatisfiesGoldenProperty {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X Y : Ω → ℝ) (T : TNorm) (y x₀ : ℝ) : Prop :=
  ∀ x : ℝ, x ≠ x₀ →
    (P[|Y ⁻¹' {y}]).real (X ⁻¹' {x}) =
      (T (eventProb P (X ⁻¹' {x})) (eventProb P (Y ⁻¹' {y})) : ℝ) / P.real (Y ⁻¹' {y})

/-- Definitional unfolding of `SatisfiesGoldenProperty`. -/
@[simp, grind =]
lemma satisfiesGoldenProperty_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {T : TNorm} {y x₀ : ℝ} :
    SatisfiesGoldenProperty P X Y T y x₀ ↔
      ∀ x : ℝ, x ≠ x₀ →
        (P[|Y ⁻¹' {y}]).real (X ⁻¹' {x}) =
          (T (eventProb P (X ⁻¹' {x})) (eventProb P (Y ⁻¹' {y})) : ℝ) / P.real (Y ⁻¹' {y}) :=
  Iff.rfl

/-- `SatisfiesDiamondAt` at `y` implies `SatisfiesGoldenProperty` at `y` for any base point `x₀`. -/
theorem SatisfiesDiamondAt.satisfiesGoldenProperty {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} {T : TNorm} {y : ℝ}
    (hD : SatisfiesDiamondAt P X Y T y) (x₀ : ℝ) :
    SatisfiesGoldenProperty P X Y T y x₀ :=
  fun x _ ↦ hD x

/-- `SatisfiesDiamondProperty` implies `SatisfiesGoldenProperty` at every `y` with
`0 < P.real (Y ⁻¹' {y})` and every base point `x₀`. -/
theorem SatisfiesDiamondProperty.satisfiesGoldenProperty {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} {T : TNorm}
    (hD : SatisfiesDiamondProperty P X Y T) {y : ℝ} (hy : 0 < P.real (Y ⁻¹' {y})) (x₀ : ℝ) :
    SatisfiesGoldenProperty P X Y T y x₀ :=
  (hD y hy).satisfiesGoldenProperty x₀

private lemma cond_real_apply_of_measurable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {s t : Set Ω} (hs : MeasurableSet s) :
    (P[|s]).real t = P.real (s ∩ t) / P.real s := by
  rw [measureReal_def, cond_apply hs, ENNReal.toReal_mul, ENNReal.toReal_inv,
    div_eq_inv_mul, measureReal_def, measureReal_def]

/-- Any pair of independent random variables `X, Y : Ω → ℝ` with `Y` measurable satisfies the
Diamond Property with respect to the product $t$-norm `TNorm.product`. -/
theorem satisfiesDiamondProperty_product_of_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hY : Measurable Y) (hind : IndepFun X Y P) :
    SatisfiesDiamondProperty P X Y TNorm.product := by
  intro y _ x
  have hinter : P (X ⁻¹' {x} ∩ Y ⁻¹' {y}) = P (X ⁻¹' {x}) * P (Y ⁻¹' {y}) :=
    hind.measure_inter_preimage_eq_mul {x} {y}
      (measurableSet_singleton x) (measurableSet_singleton y)
  have hinter_real : P.real (Y ⁻¹' {y} ∩ X ⁻¹' {x}) = P.real (X ⁻¹' {x}) * P.real (Y ⁻¹' {y}) := by
    rw [Set.inter_comm, measureReal_def, hinter, ENNReal.toReal_mul, measureReal_def,
      measureReal_def]
  rw [cond_real_apply_of_measurable P (hY (measurableSet_singleton y)), hinter_real,
    TNorm.coe_product, coe_eventProb, coe_eventProb]

/-- First coordinate projection on `Fin 2 × Fin 2` viewed as a `{0, 1}`-valued random variable. -/
def bernoulliX (ω : Fin 2 × Fin 2) : ℝ := (ω.1.val : ℝ)

/-- Second coordinate projection on `Fin 2 × Fin 2` viewed as a `{0, 1}`-valued random variable. -/
def bernoulliY (ω : Fin 2 × Fin 2) : ℝ := (ω.2.val : ℝ)

/-- Predicate stating that a measure `P` on `Fin 2 × Fin 2` assigns `bernoulliX = 1` probability
`p` and `bernoulliY = 1` probability `q`. -/
def HasBernoulliMarginals (P : Measure (Fin 2 × Fin 2)) (p q : ℝ) : Prop :=
  P.real (bernoulliX ⁻¹' {1}) = p ∧ P.real (bernoulliY ⁻¹' {1}) = q

/-- Definitional unfolding of `HasBernoulliMarginals`. -/
@[simp, grind =]
lemma hasBernoulliMarginals_iff {P : Measure (Fin 2 × Fin 2)} {p q : ℝ} :
    HasBernoulliMarginals P p q ↔
      P.real (bernoulliX ⁻¹' {1}) = p ∧ P.real (bernoulliY ⁻¹' {1}) = q :=
  Iff.rfl

private instance instMeasurableSingletonClassFin2Prod :
    MeasurableSingletonClass (Fin 2 × Fin 2) where
  measurableSet_singleton ω := by
    rw [← Set.singleton_prod_singleton]
    exact (measurableSet_singleton ω.1).prod (measurableSet_singleton ω.2)

private lemma measurable_bernoulliX : Measurable bernoulliX :=
  measurable_of_finite bernoulliX

private lemma measurable_bernoulliY : Measurable bernoulliY :=
  measurable_of_finite bernoulliY

private noncomputable def bernoulliIndepWeightNN (ω : Fin 2 × Fin 2) : ℝ≥0 :=
  (if ω.1 = 1 then (3 / 5 : ℝ≥0) else 2 / 5) *
    (if ω.2 = 1 then (7 / 10 : ℝ≥0) else 3 / 10)

private noncomputable def bernoulliIndepPMF : PMF (Fin 2 × Fin 2) :=
  PMF.ofFintype (fun ω ↦ (bernoulliIndepWeightNN ω : ℝ≥0∞)) (by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
      ← ENNReal.coe_add, ← ENNReal.coe_add, ← ENNReal.coe_add]
    have hsum :
        (bernoulliIndepWeightNN (0, 0) + bernoulliIndepWeightNN (0, 1)) +
          (bernoulliIndepWeightNN (1, 0) + bernoulliIndepWeightNN (1, 1)) = 1 := by
      dsimp [bernoulliIndepWeightNN]
      norm_num
    rw [hsum, ENNReal.coe_one])

/-- Existence of a joint probability measure on `Fin 2 × Fin 2` with `Bernoulli(3/5)` and
`Bernoulli(7/10)` marginals (constructed via the independent product PMF). -/
theorem exists_bernoulliJointMeasure :
    ∃ (P : Measure (Fin 2 × Fin 2)) (_ : IsProbabilityMeasure P),
      HasBernoulliMarginals P (3 / 5) (7 / 10) := by
  let P : Measure (Fin 2 × Fin 2) := bernoulliIndepPMF.toMeasure
  have hX1 : P.real (bernoulliX ⁻¹' {1}) = 3 / 5 := by
    rw [measureReal_def, bernoulliIndepPMF.toMeasure_apply_fintype, Fintype.sum_prod_type,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    have h00 : (0, (0 : Fin 2)) ∉ bernoulliX ⁻¹' {1} := by simp [bernoulliX]
    have h01 : (0, (1 : Fin 2)) ∉ bernoulliX ⁻¹' {1} := by simp [bernoulliX]
    have h10 : (1, (0 : Fin 2)) ∈ bernoulliX ⁻¹' {1} := by simp [bernoulliX]
    have h11 : (1, (1 : Fin 2)) ∈ bernoulliX ⁻¹' {1} := by simp [bernoulliX]
    simp only [Set.indicator_of_notMem h00, Set.indicator_of_notMem h01,
      Set.indicator_of_mem h10, Set.indicator_of_mem h11, zero_add]
    change (bernoulliIndepPMF (1, 0) + bernoulliIndepPMF (1, 1)).toReal = 3 / 5
    rw [bernoulliIndepPMF, PMF.ofFintype_apply, PMF.ofFintype_apply, ← ENNReal.coe_add,
      ENNReal.coe_toReal]
    dsimp [bernoulliIndepWeightNN]
    norm_num
  have hY1 : P.real (bernoulliY ⁻¹' {1}) = 7 / 10 := by
    rw [measureReal_def, bernoulliIndepPMF.toMeasure_apply_fintype, Fintype.sum_prod_type,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    have h00 : (0, (0 : Fin 2)) ∉ bernoulliY ⁻¹' {1} := by simp [bernoulliY]
    have h01 : (0, (1 : Fin 2)) ∈ bernoulliY ⁻¹' {1} := by simp [bernoulliY]
    have h10 : (1, (0 : Fin 2)) ∉ bernoulliY ⁻¹' {1} := by simp [bernoulliY]
    have h11 : (1, (1 : Fin 2)) ∈ bernoulliY ⁻¹' {1} := by simp [bernoulliY]
    simp only [Set.indicator_of_notMem h00, Set.indicator_of_mem h01,
      Set.indicator_of_notMem h10, Set.indicator_of_mem h11, zero_add]
    change (bernoulliIndepPMF (0, 1) + bernoulliIndepPMF (1, 1)).toReal = 7 / 10
    rw [bernoulliIndepPMF, PMF.ofFintype_apply, PMF.ofFintype_apply, ← ENNReal.coe_add,
      ENNReal.coe_toReal]
    dsimp [bernoulliIndepWeightNN]
    norm_num
  exact ⟨P, inferInstance, hX1, hY1⟩

private lemma bernoulliX_preimage_zero_eq_compl :
    bernoulliX ⁻¹' {0} = (bernoulliX ⁻¹' {1})ᶜ := by
  ext ⟨i, j⟩
  fin_cases i <;> simp [bernoulliX]

private lemma bernoulliY_preimage_zero_eq_compl :
    bernoulliY ⁻¹' {0} = (bernoulliY ⁻¹' {1})ᶜ := by
  ext ⟨i, j⟩
  fin_cases j <;> simp [bernoulliY]

private lemma bernoulli_zero_marginals {P : Measure (Fin 2 × Fin 2)}
    [IsProbabilityMeasure P] (hP : HasBernoulliMarginals P (3 / 5) (7 / 10)) :
    P.real (bernoulliX ⁻¹' {0}) = 2 / 5 ∧ P.real (bernoulliY ⁻¹' {0}) = 3 / 10 := by
  have hX0 : P.real (bernoulliX ⁻¹' {0}) = 2 / 5 := by
    rw [bernoulliX_preimage_zero_eq_compl,
      kolmogorov_real_compl P (measurable_bernoulliX (measurableSet_singleton 1)), hP.1]
    norm_num
  have hY0 : P.real (bernoulliY ⁻¹' {0}) = 3 / 10 := by
    rw [bernoulliY_preimage_zero_eq_compl,
      kolmogorov_real_compl P (measurable_bernoulliY (measurableSet_singleton 1)), hP.2]
    norm_num
  exact ⟨hX0, hY0⟩

private lemma bernoulli_godel_individual_ratios {P : Measure (Fin 2 × Fin 2)}
    [IsProbabilityMeasure P] (hP : HasBernoulliMarginals P (3 / 5) (7 / 10)) :
    diamondRatio P bernoulliX bernoulliY TNorm.godel 1 1 = 6 / 7 ∧
    diamondRatio P bernoulliX bernoulliY TNorm.godel 0 1 = 4 / 7 ∧
    diamondRatio P bernoulliX bernoulliY TNorm.godel 1 0 = 1 ∧
    diamondRatio P bernoulliX bernoulliY TNorm.godel 0 0 = 1 := by
  rcases bernoulli_zero_marginals hP with ⟨hX0, hY0⟩
  have hX1 := hP.1
  have hY1 := hP.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [diamondRatio_def, TNorm.coe_godel, coe_eventProb, coe_eventProb, hX1, hY1]
    norm_num
  · rw [diamondRatio_def, TNorm.coe_godel, coe_eventProb, coe_eventProb, hX0, hY1]
    norm_num
  · rw [diamondRatio_def, TNorm.coe_godel, coe_eventProb, coe_eventProb, hX1, hY0]
    norm_num
  · rw [diamondRatio_def, TNorm.coe_godel, coe_eventProb, coe_eventProb, hX0, hY0]
    norm_num

/-- For any probability measure `P` on `Fin 2 × Fin 2` with `Bernoulli(3/5)` and `Bernoulli(7/10)`
marginals, the Gödel $t$-norm Diamond ratios sum to `10 / 7 > 1` at `Y = 1` and to `2 > 1` at
`Y = 0`. -/
theorem bernoulli_diamond_ratios_gt_one {P : Measure (Fin 2 × Fin 2)}
    [IsProbabilityMeasure P] (hP : HasBernoulliMarginals P (3 / 5) (7 / 10)) :
    (diamondRatio P bernoulliX bernoulliY TNorm.godel 1 1 +
        diamondRatio P bernoulliX bernoulliY TNorm.godel 0 1 = 10 / 7 ∧
      (1 : ℝ) < diamondRatio P bernoulliX bernoulliY TNorm.godel 1 1 +
        diamondRatio P bernoulliX bernoulliY TNorm.godel 0 1) ∧
    (diamondRatio P bernoulliX bernoulliY TNorm.godel 1 0 +
        diamondRatio P bernoulliX bernoulliY TNorm.godel 0 0 = 2 ∧
      (1 : ℝ) < diamondRatio P bernoulliX bernoulliY TNorm.godel 1 0 +
        diamondRatio P bernoulliX bernoulliY TNorm.godel 0 0) := by
  rcases bernoulli_godel_individual_ratios hP with ⟨r11, r01, r10, r00⟩
  rw [r11, r01, r10, r00]
  norm_num

/-- No probability measure on `Fin 2 × Fin 2` with `Bernoulli(3/5)` and `Bernoulli(7/10)`
marginals satisfies `SatisfiesDiamondProperty` with respect to `TNorm.godel`. -/
theorem not_exists_bernoulli_diamond_godel :
    ¬ ∃ (P : Measure (Fin 2 × Fin 2)) (_ : IsProbabilityMeasure P),
      HasBernoulliMarginals P (3 / 5) (7 / 10) ∧
        SatisfiesDiamondProperty P bernoulliX bernoulliY TNorm.godel := by
  rintro ⟨P, hprob, hP, hDiam⟩
  have hY1_pos : 0 < P.real (bernoulliY ⁻¹' {1}) := by
    rw [hP.2]
    norm_num
  have hY1_ne : P (bernoulliY ⁻¹' {1}) ≠ 0 :=
    (measureReal_ne_zero_iff (measure_ne_top P _)).mp hY1_pos.ne'
  have hcond_prob : IsProbabilityMeasure P[|bernoulliY ⁻¹' {1}] :=
    cond_isProbabilityMeasure hY1_ne
  have hsum_one :
      (P[|bernoulliY ⁻¹' {1}]).real (bernoulliX ⁻¹' {1}) +
        (P[|bernoulliY ⁻¹' {1}]).real (bernoulliX ⁻¹' {0}) = 1 := by
    rw [bernoulliX_preimage_zero_eq_compl,
      @kolmogorov_real_compl _ _ P[|bernoulliY ⁻¹' {1}] hcond_prob _
        (measurable_bernoulliX (measurableSet_singleton 1))]
    ring
  have h11 : (P[|bernoulliY ⁻¹' {1}]).real (bernoulliX ⁻¹' {1}) =
      diamondRatio P bernoulliX bernoulliY TNorm.godel 1 1 :=
    hDiam 1 hY1_pos 1
  have h01 : (P[|bernoulliY ⁻¹' {1}]).real (bernoulliX ⁻¹' {0}) =
      diamondRatio P bernoulliX bernoulliY TNorm.godel 0 1 :=
    hDiam 1 hY1_pos 0
  rcases bernoulli_diamond_ratios_gt_one hP with ⟨⟨hsum_ratios, _⟩, -⟩
  rw [h11, h01, hsum_ratios] at hsum_one
  norm_num at hsum_one

/-- Row-normalized conditional probability table obtained by dividing the Gödel Diamond ratios
for `Bernoulli(3/5)` and `Bernoulli(7/10)` by each row sum: `(3/5, 2/5)` at `y = 1` and
`(1/2, 1/2)` at `y = 0`. -/
noncomputable def bernoulliRowNormalized (x y : Fin 2) : ℝ :=
  if y = 1 then
    (if x = 1 then (6 / 7 : ℝ) else 4 / 7) / (10 / 7)
  else
    (1 : ℝ) / 2

/-- Explicit values of `bernoulliRowNormalized`: `(3/5, 2/5)` at `y = 1` and `(1/2, 1/2)` at
`y = 0`. -/
theorem bernoulliRowNormalized_values :
    bernoulliRowNormalized 1 1 = 3 / 5 ∧
    bernoulliRowNormalized 0 1 = 2 / 5 ∧
    bernoulliRowNormalized 1 0 = 1 / 2 ∧
    bernoulliRowNormalized 0 0 = 1 / 2 := by
  dsimp [bernoulliRowNormalized]
  norm_num

/-- The row-normalized conditional distribution `bernoulliRowNormalized` violates the law of
total probability at `X = 1`: `(3/5) * (7/10) + (1/2) * (3/10) = 57/100 ≠ 3/5`. -/
theorem bernoulli_rowNormalized_totalProb_ne :
    bernoulliRowNormalized 1 1 * (7 / 10 : ℝ) + bernoulliRowNormalized 1 0 * (3 / 10 : ℝ) =
      57 / 100 ∧
    bernoulliRowNormalized 1 1 * (7 / 10 : ℝ) + bernoulliRowNormalized 1 0 * (3 / 10 : ℝ) ≠
      (3 / 5 : ℝ) := by
  rcases bernoulliRowNormalized_values with ⟨h11, -, h10, -⟩
  rw [h11, h10]
  norm_num

private lemma bernoulli_total_prob_X {P : Measure (Fin 2 × Fin 2)} [IsProbabilityMeasure P]
    (s : Set (Fin 2 × Fin 2)) :
    P.real s =
      P.real (bernoulliY ⁻¹' {1} ∩ s) + P.real (bernoulliY ⁻¹' {0} ∩ s) := by
  have hs : MeasurableSet s := s.toFinite.measurableSet
  have hY0 : MeasurableSet (bernoulliY ⁻¹' {0}) :=
    measurable_bernoulliY (measurableSet_singleton 0)
  have hunion : (bernoulliY ⁻¹' {1} ∩ s) ∪ (bernoulliY ⁻¹' {0} ∩ s) = s := by
    ext ⟨i, j⟩
    fin_cases j <;> simp [bernoulliY]
  have hdisj : Disjoint (bernoulliY ⁻¹' {1} ∩ s) (bernoulliY ⁻¹' {0} ∩ s) := by
    rw [bernoulliY_preimage_zero_eq_compl]
    exact disjoint_compl_right.mono inf_le_left inf_le_left
  nth_rw 1 [← hunion]
  exact kolmogorov_real_union P hdisj (hY0.inter hs)

/-- No probability measure on `Fin 2 × Fin 2` with `Bernoulli(3/5)` and `Bernoulli(7/10)`
marginals simultaneously satisfies `SatisfiesGoldenProperty` at both `y = 0` and `y = 1` for any
real base point `x₀ : ℝ` with respect to `TNorm.godel`. -/
theorem not_exists_bernoulli_golden_godel_real (x₀ : ℝ) :
    ¬ ∃ (P : Measure (Fin 2 × Fin 2)) (_ : IsProbabilityMeasure P),
      HasBernoulliMarginals P (3 / 5) (7 / 10) ∧
        SatisfiesGoldenProperty P bernoulliX bernoulliY TNorm.godel 0 x₀ ∧
        SatisfiesGoldenProperty P bernoulliX bernoulliY TNorm.godel 1 x₀ := by
  rintro ⟨P, hprob, hP, hG0, hG1⟩
  rcases bernoulli_zero_marginals hP with ⟨hX0, hY0⟩
  rcases bernoulli_godel_individual_ratios hP with ⟨r11, r01, r10, r00⟩
  have hX1 := hP.1
  have hY1 := hP.2
  have hY1_meas : MeasurableSet (bernoulliY ⁻¹' {1}) :=
    measurable_bernoulliY (measurableSet_singleton 1)
  have hY0_meas : MeasurableSet (bernoulliY ⁻¹' {0}) :=
    measurable_bernoulliY (measurableSet_singleton 0)
  by_cases hx₀ : (0 : ℝ) = x₀
  · have h1ne : (1 : ℝ) ≠ x₀ := by linarith
    have heq1 : P.real (bernoulliY ⁻¹' {1} ∩ bernoulliX ⁻¹' {1}) / (7 / 10) = 6 / 7 := by
      have h := hG1 1 h1ne
      rw [← diamondRatio_def, r11, cond_real_apply_of_measurable P hY1_meas, hY1] at h
      exact h
    have heq0 : P.real (bernoulliY ⁻¹' {0} ∩ bernoulliX ⁻¹' {1}) / (3 / 10) = 1 := by
      have h := hG0 1 h1ne
      rw [← diamondRatio_def, r10, cond_real_apply_of_measurable P hY0_meas, hY0] at h
      exact h
    have htot := bernoulli_total_prob_X (P := P) (bernoulliX ⁻¹' {1})
    linarith
  · have h0ne : (0 : ℝ) ≠ x₀ := hx₀
    have heq1 : P.real (bernoulliY ⁻¹' {1} ∩ bernoulliX ⁻¹' {0}) / (7 / 10) = 4 / 7 := by
      have h := hG1 0 h0ne
      rw [← diamondRatio_def, r01, cond_real_apply_of_measurable P hY1_meas, hY1] at h
      exact h
    have heq0 : P.real (bernoulliY ⁻¹' {0} ∩ bernoulliX ⁻¹' {0}) / (3 / 10) = 1 := by
      have h := hG0 0 h0ne
      rw [← diamondRatio_def, r00, cond_real_apply_of_measurable P hY0_meas, hY0] at h
      exact h
    have htot := bernoulli_total_prob_X (P := P) (bernoulliX ⁻¹' {0})
    linarith

/-- No probability measure on `Fin 2 × Fin 2` with `Bernoulli(3/5)` and `Bernoulli(7/10)`
marginals simultaneously satisfies `SatisfiesGoldenProperty` at both `y = 0` and `y = 1` for any
base point `x₀ : Fin 2` with respect to `TNorm.godel`. -/
theorem not_exists_bernoulli_golden_godel :
    ¬ ∃ (P : Measure (Fin 2 × Fin 2)) (_ : IsProbabilityMeasure P) (x₀ : Fin 2),
      HasBernoulliMarginals P (3 / 5) (7 / 10) ∧
        SatisfiesGoldenProperty P bernoulliX bernoulliY TNorm.godel 0 (x₀.val : ℝ) ∧
        SatisfiesGoldenProperty P bernoulliX bernoulliY TNorm.godel 1 (x₀.val : ℝ) := by
  rintro ⟨P, hprob, x₀, hP, hG0, hG1⟩
  exact not_exists_bernoulli_golden_godel_real (x₀.val : ℝ) ⟨P, hprob, hP, hG0, hG1⟩

/-- Joint probability factorization implied by `SatisfiesDiamondAt`: if `Y` is measurable and
`SatisfiesDiamondAt P X Y T y` holds, then `P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y}) = T(P(X = x), P(Y = y))`
for every `x : ℝ`. -/
theorem joint_prob_eq_of_satisfiesDiamondAt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hY : Measurable Y) {T : TNorm} {y : ℝ} (hD : SatisfiesDiamondAt P X Y T y) (x : ℝ) :
    P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y}) =
      (T (eventProb P (X ⁻¹' {x})) (eventProb P (Y ⁻¹' {y})) : ℝ) := by
  by_cases hy : 0 < P.real (Y ⁻¹' {y})
  · have h := hD x
    rw [cond_real_apply_of_measurable P (hY (measurableSet_singleton y)), Set.inter_comm] at h
    exact ((div_eq_iff hy.ne').mp h).trans (div_mul_cancel₀ _ hy.ne')
  · have hy0 : P.real (Y ⁻¹' {y}) = 0 := le_antisymm (not_lt.mp hy) measureReal_nonneg
    have hinter0 : P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y}) = 0 :=
      measureReal_mono_null Set.inter_subset_right hy0 (measure_ne_top P _)
    have hev0 : eventProb P (Y ⁻¹' {y}) = 0 := Subtype.ext hy0
    rw [hinter0, hev0, T.zero_right, Set.Icc.coe_zero]

/-- Joint probability factorization implied by `SatisfiesDiamondProperty`: for all `x, y : ℝ`,
`P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y}) = T(P(X = x), P(Y = y))`. -/
theorem joint_prob_eq_of_satisfiesDiamondProperty {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hY : Measurable Y) {T : TNorm} (hD : SatisfiesDiamondProperty P X Y T) (x y : ℝ) :
    P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y}) =
      (T (eventProb P (X ⁻¹' {x})) (eventProb P (Y ⁻¹' {y})) : ℝ) := by
  by_cases hy : 0 < P.real (Y ⁻¹' {y})
  · exact joint_prob_eq_of_satisfiesDiamondAt hY (hD y hy) x
  · have hy0 : P.real (Y ⁻¹' {y}) = 0 := le_antisymm (not_lt.mp hy) measureReal_nonneg
    have hinter0 : P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y}) = 0 :=
      measureReal_mono_null Set.inter_subset_right hy0 (measure_ne_top P _)
    have hev0 : eventProb P (Y ⁻¹' {y}) = 0 := Subtype.ext hy0
    rw [hinter0, hev0, T.zero_right, Set.Icc.coe_zero]

/-- Symmetry on realized probability pairs: any binary operation `F : [0, 1] × [0, 1] → [0, 1]`
satisfying the Diamond equation for both `(X, Y)` and `(Y, X)` at positive-probability values
`(x, y)` commutes on `(P(X = x), P(Y = y))`. -/
theorem diamond_op_comm_on_realized_probs {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y)
    (F : unitInterval → unitInterval → unitInterval) {x y : ℝ}
    (hx : 0 < P.real (X ⁻¹' {x})) (hy : 0 < P.real (Y ⁻¹' {y}))
    (hXY : (P[|Y ⁻¹' {y}]).real (X ⁻¹' {x}) =
      (F (eventProb P (X ⁻¹' {x})) (eventProb P (Y ⁻¹' {y})) : ℝ) / P.real (Y ⁻¹' {y}))
    (hYX : (P[|X ⁻¹' {x}]).real (Y ⁻¹' {y}) =
      (F (eventProb P (Y ⁻¹' {y})) (eventProb P (X ⁻¹' {x})) : ℝ) / P.real (X ⁻¹' {x})) :
    F (eventProb P (X ⁻¹' {x})) (eventProb P (Y ⁻¹' {y})) =
      F (eventProb P (Y ⁻¹' {y})) (eventProb P (X ⁻¹' {x})) := by
  rw [cond_real_apply_of_measurable P (hY (measurableSet_singleton y)), Set.inter_comm] at hXY
  rw [cond_real_apply_of_measurable P (hX (measurableSet_singleton x))] at hYX
  have h1 : (F (eventProb P (X ⁻¹' {x})) (eventProb P (Y ⁻¹' {y})) : ℝ) =
      P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y}) :=
    (((div_eq_iff hy.ne').mp hXY).trans (div_mul_cancel₀ _ hy.ne')).symm
  have h2 : (F (eventProb P (Y ⁻¹' {y})) (eventProb P (X ⁻¹' {x})) : ℝ) =
      P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y}) :=
    (((div_eq_iff hx.ne').mp hYX).trans (div_mul_cancel₀ _ hx.ne')).symm
  exact Subtype.ext (h1.trans h2.symm)

/-- Symmetry of `SatisfiesDiamondProperty` in `(X, Y)` for measurable random variables. -/
theorem SatisfiesDiamondProperty.symm {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) {T : TNorm}
    (hD : SatisfiesDiamondProperty P X Y T) :
    SatisfiesDiamondProperty P Y X T := by
  intro x _ y
  rw [cond_real_apply_of_measurable P (hX (measurableSet_singleton x)),
    joint_prob_eq_of_satisfiesDiamondProperty hY hD x y, T.comm]

/-- Right `1`-identity on realized probability values: if `Y = y` almost surely and a binary
operation `F : [0, 1] × [0, 1] → [0, 1]` satisfies the Diamond equation for `X` given `Y = y`,
then `P(Y = y) = 1` and `F(P(X = x), 1) = P(X = x)`. -/
theorem diamond_op_one_right_of_ae_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hY : Measurable Y) (F : unitInterval → unitInterval → unitInterval) {x y : ℝ}
    (hae : ∀ᵐ ω ∂P, Y ω = y)
    (hXY : (P[|Y ⁻¹' {y}]).real (X ⁻¹' {x}) =
      (F (eventProb P (X ⁻¹' {x})) (eventProb P (Y ⁻¹' {y})) : ℝ) / P.real (Y ⁻¹' {y})) :
    eventProb P (Y ⁻¹' {y}) = 1 ∧
      F (eventProb P (X ⁻¹' {x})) 1 = eventProb P (X ⁻¹' {x}) := by
  have hev : eventProb P (Y ⁻¹' {y}) = 1 :=
    eventProb_eq_one_of_ae_mem (hae.mono fun _ hω ↦ hω)
  have hY_real : P.real (Y ⁻¹' {y}) = 1 := by
    rw [← coe_eventProb, hev, Set.Icc.coe_one]
  have hY_meas : MeasurableSet (Y ⁻¹' {y}) := hY (measurableSet_singleton y)
  have hY_compl : P (Y ⁻¹' {y})ᶜ = 0 := by
    rw [kolmogorov_compl P hY_meas,
      (ENNReal.toReal_eq_one_iff (P (Y ⁻¹' {y}))).mp hY_real, tsub_self]
  have hinter : P.real (Y ⁻¹' {y} ∩ X ⁻¹' {x}) = P.real (X ⁻¹' {x}) := by
    rw [Set.inter_comm, measureReal_def, measure_inter_conull hY_compl, ← measureReal_def]
  have hcond : (P[|Y ⁻¹' {y}]).real (X ⁻¹' {x}) = P.real (X ⁻¹' {x}) := by
    rw [cond_real_apply_of_measurable P hY_meas, hinter, hY_real, div_one]
  refine ⟨hev, Subtype.ext ?_⟩
  rw [hcond, hev, hY_real, div_one] at hXY
  exact hXY.symm

/-- When `Y = y` almost surely and `SatisfiesDiamondProperty P X Y T` holds, `1` acts as the
right identity on `P(X = x)` and conditioning on `Y = y` leaves `P(X = x)` unchanged. -/
theorem SatisfiesDiamondProperty.cond_prob_eq_of_ae_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hY : Measurable Y) {T : TNorm} (hD : SatisfiesDiamondProperty P X Y T) {y : ℝ}
    (hae : ∀ᵐ ω ∂P, Y ω = y) (x : ℝ) :
    eventProb P (Y ⁻¹' {y}) = 1 ∧
      T (eventProb P (X ⁻¹' {x})) (eventProb P (Y ⁻¹' {y})) = eventProb P (X ⁻¹' {x}) ∧
      (P[|Y ⁻¹' {y}]).real (X ⁻¹' {x}) = P.real (X ⁻¹' {x}) := by
  have hev : eventProb P (Y ⁻¹' {y}) = 1 :=
    eventProb_eq_one_of_ae_mem (hae.mono fun _ hω ↦ hω)
  have hY_pos : 0 < P.real (Y ⁻¹' {y}) := by
    rw [← coe_eventProb, hev, Set.Icc.coe_one]
    exact zero_lt_one
  rcases diamond_op_one_right_of_ae_eq hY T hae (hD y hY_pos x) with ⟨-, hF1⟩
  refine ⟨hev, ?_, ?_⟩
  · rw [hev]
    exact hF1
  · rw [hD y hY_pos x, hev, hF1, ← coe_eventProb, hev, Set.Icc.coe_one, div_one, coe_eventProb]

/-- Associativity on realized probability triples: if `F : [0, 1] × [0, 1] → [0, 1]` satisfies
the Diamond factorizations for `(X, Y)` at `(x, y)`, `(Y, Z)` at `(y, z)`, `((X, Y), Z)` at
`((x, y), z)`, and `(X, (Y, Z))` at `(x, (y, z))` with positive denominators, then
`F(F(P(X = x), P(Y = y)), P(Z = z)) = F(P(X = x), F(P(Y = y), P(Z = z)))`. -/
theorem diamond_op_assoc_on_realized_probs {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y Z : Ω → ℝ}
    (hY : Measurable Y) (hZ : Measurable Z)
    (F : unitInterval → unitInterval → unitInterval) {x y z : ℝ}
    (hy : 0 < P.real (Y ⁻¹' {y})) (hz : 0 < P.real (Z ⁻¹' {z}))
    (hyz : 0 < P.real (Y ⁻¹' {y} ∩ Z ⁻¹' {z}))
    (hXY : (P[|Y ⁻¹' {y}]).real (X ⁻¹' {x}) =
      (F (eventProb P (X ⁻¹' {x})) (eventProb P (Y ⁻¹' {y})) : ℝ) / P.real (Y ⁻¹' {y}))
    (hYZ : (P[|Z ⁻¹' {z}]).real (Y ⁻¹' {y}) =
      (F (eventProb P (Y ⁻¹' {y})) (eventProb P (Z ⁻¹' {z})) : ℝ) / P.real (Z ⁻¹' {z}))
    (hXYZ_left : (P[|Z ⁻¹' {z}]).real (X ⁻¹' {x} ∩ Y ⁻¹' {y}) =
      (F (eventProb P (X ⁻¹' {x} ∩ Y ⁻¹' {y})) (eventProb P (Z ⁻¹' {z})) : ℝ) /
        P.real (Z ⁻¹' {z}))
    (hXYZ_right : (P[|Y ⁻¹' {y} ∩ Z ⁻¹' {z}]).real (X ⁻¹' {x}) =
      (F (eventProb P (X ⁻¹' {x})) (eventProb P (Y ⁻¹' {y} ∩ Z ⁻¹' {z})) : ℝ) /
        P.real (Y ⁻¹' {y} ∩ Z ⁻¹' {z})) :
    F (F (eventProb P (X ⁻¹' {x})) (eventProb P (Y ⁻¹' {y}))) (eventProb P (Z ⁻¹' {z})) =
      F (eventProb P (X ⁻¹' {x}))
        (F (eventProb P (Y ⁻¹' {y})) (eventProb P (Z ⁻¹' {z}))) := by
  have hFXY : F (eventProb P (X ⁻¹' {x})) (eventProb P (Y ⁻¹' {y})) =
      eventProb P (X ⁻¹' {x} ∩ Y ⁻¹' {y}) := by
    rw [cond_real_apply_of_measurable P (hY (measurableSet_singleton y)), Set.inter_comm] at hXY
    exact Subtype.ext (((div_eq_iff hy.ne').mp hXY).trans (div_mul_cancel₀ _ hy.ne')).symm
  have hFYZ : F (eventProb P (Y ⁻¹' {y})) (eventProb P (Z ⁻¹' {z})) =
      eventProb P (Y ⁻¹' {y} ∩ Z ⁻¹' {z}) := by
    rw [cond_real_apply_of_measurable P (hZ (measurableSet_singleton z)), Set.inter_comm] at hYZ
    exact Subtype.ext (((div_eq_iff hz.ne').mp hYZ).trans (div_mul_cancel₀ _ hz.ne')).symm
  have hL : (F (eventProb P (X ⁻¹' {x} ∩ Y ⁻¹' {y})) (eventProb P (Z ⁻¹' {z})) : ℝ) =
      P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y} ∩ Z ⁻¹' {z}) := by
    rw [cond_real_apply_of_measurable P (hZ (measurableSet_singleton z)),
      Set.inter_comm] at hXYZ_left
    exact (((div_eq_iff hz.ne').mp hXYZ_left).trans (div_mul_cancel₀ _ hz.ne')).symm
  have hR : (F (eventProb P (X ⁻¹' {x})) (eventProb P (Y ⁻¹' {y} ∩ Z ⁻¹' {z})) : ℝ) =
      P.real (X ⁻¹' {x} ∩ Y ⁻¹' {y} ∩ Z ⁻¹' {z}) := by
    have hYZ_meas : MeasurableSet (Y ⁻¹' {y} ∩ Z ⁻¹' {z}) :=
      (hY (measurableSet_singleton y)).inter (hZ (measurableSet_singleton z))
    rw [cond_real_apply_of_measurable P hYZ_meas, Set.inter_comm, ← Set.inter_assoc] at hXYZ_right
    exact (((div_eq_iff hyz.ne').mp hXYZ_right).trans (div_mul_cancel₀ _ hyz.ne')).symm
  rw [hFXY, hFYZ]
  exact Subtype.ext (hL.trans hR.symm)

/-- Base-point normalization identity for the Golden Property: if `X` takes values almost
surely in a finite set `S : Finset ℝ` containing `x₀`, `0 < P.real (Y ⁻¹' {y})`, and the
conditional distribution of `X` given `Y = y` satisfies `SatisfiesGoldenProperty P X Y T y x₀`,
then `P(X = x₀ | Y = y) = 1 - ∑ x ∈ S.erase x₀, T(P(X = x), P(Y = y)) / P(Y = y)`. -/
theorem golden_base_prob_eq_of_ae_mem {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : Measurable X)
    {T : TNorm} {y x₀ : ℝ} (hy : 0 < P.real (Y ⁻¹' {y})) {S : Finset ℝ} (hx₀ : x₀ ∈ S)
    (hS : ∀ᵐ ω ∂P, X ω ∈ S) (hGold : SatisfiesGoldenProperty P X Y T y x₀) :
    (P[|Y ⁻¹' {y}]).real (X ⁻¹' {x₀}) =
      1 - ∑ x ∈ S.erase x₀,
        (T (eventProb P (X ⁻¹' {x})) (eventProb P (Y ⁻¹' {y})) : ℝ) / P.real (Y ⁻¹' {y}) := by
  classical
  have hY_ne : P (Y ⁻¹' {y}) ≠ 0 :=
    (measureReal_ne_zero_iff (measure_ne_top P _)).mp hy.ne'
  have hcond_prob : IsProbabilityMeasure P[|Y ⁻¹' {y}] :=
    cond_isProbabilityMeasure hY_ne
  have hS_meas : MeasurableSet (X ⁻¹' (S : Set ℝ)) :=
    hX S.measurableSet
  have hS_compl_null : P (X ⁻¹' (S : Set ℝ))ᶜ = 0 := by
    rw [ae_iff] at hS
    exact hS
  have hcond_compl_null : P[|Y ⁻¹' {y}] (X ⁻¹' (S : Set ℝ))ᶜ = 0 :=
    cond_absolutelyContinuous hS_compl_null
  have hcond_univ : (P[|Y ⁻¹' {y}]).real (X ⁻¹' (S : Set ℝ)) = 1 := by
    have h1 := @kolmogorov_real_compl _ _ P[|Y ⁻¹' {y}] hcond_prob _ hS_meas
    have h0 : (P[|Y ⁻¹' {y}]).real (X ⁻¹' (S : Set ℝ))ᶜ = 0 := by
      rw [measureReal_def, hcond_compl_null, ENNReal.toReal_zero]
    linarith
  have hunion : (⋃ x ∈ S, X ⁻¹' {x}) = X ⁻¹' (S : Set ℝ) := by
    ext ω
    simp
  have hdisj : Set.PairwiseDisjoint (↑S : Set ℝ) (fun x ↦ X ⁻¹' {x}) := by
    intro a _ b _ hab
    exact Set.disjoint_left.mpr fun ω ha hb ↦ hab (ha.symm.trans hb)
  have hsum_all : ∑ x ∈ S, (P[|Y ⁻¹' {y}]).real (X ⁻¹' {x}) = 1 := by
    rw [← kolmogorov_real_biUnion_finset P[|Y ⁻¹' {y}] hdisj
      (fun x _ ↦ hX (measurableSet_singleton x)), hunion, hcond_univ]
  rw [← Finset.add_sum_erase _ _ hx₀] at hsum_all
  have herase :
      ∑ x ∈ S.erase x₀, (P[|Y ⁻¹' {y}]).real (X ⁻¹' {x}) =
        ∑ x ∈ S.erase x₀,
          (T (eventProb P (X ⁻¹' {x})) (eventProb P (Y ⁻¹' {y})) : ℝ) / P.real (Y ⁻¹' {y}) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    exact hGold x (Finset.ne_of_mem_erase hx)
  linarith

/-- Base-point normalization identity for the Golden Property when `X` takes all its values in
a finite set `S : Finset ℝ` containing `x₀`. -/
theorem golden_base_prob_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : Measurable X)
    {T : TNorm} {y x₀ : ℝ} (hy : 0 < P.real (Y ⁻¹' {y})) {S : Finset ℝ} (hx₀ : x₀ ∈ S)
    (hS : ∀ ω, X ω ∈ S) (hGold : SatisfiesGoldenProperty P X Y T y x₀) :
    (P[|Y ⁻¹' {y}]).real (X ⁻¹' {x₀}) =
      1 - ∑ x ∈ S.erase x₀,
        (T (eventProb P (X ⁻¹' {x})) (eventProb P (Y ⁻¹' {y})) : ℝ) / P.real (Y ⁻¹' {y}) :=
  golden_base_prob_eq_of_ae_mem hX hy hx₀ (Filter.Eventually.of_forall hS) hGold

end DiamondAndGoldenProperties

end Papers.arxiv_2205_15016


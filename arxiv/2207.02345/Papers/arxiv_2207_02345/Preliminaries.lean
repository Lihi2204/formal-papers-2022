module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael J. Neely, "Random Variables with
   Measurability Constraints with Application to Opportunistic Scheduling", arXiv:2207.02345,
   https://arxiv.org/abs/2207.02345. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.HasLaw

import PaperLib.SetTheory.Descriptive.LusinNovikov
import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.Topology.Instances.CantorSet
import TauCeti.MeasureTheory.MeasurableSpace.CountablyGenerated
import TauCeti.MeasureTheory.Measure.Lebesgue.CantorSet

/-!
# Preliminaries on Borel Spaces, Cylindrical Sigma-Algebras, and Control Constraints

This module formalizes the measure-theoretic preliminaries, Borel isomorphism lemmas, countable
coordinate factorization on arbitrary products, and shared stochastic control and opportunistic
scheduling constraint predicates for Michael J. Neely, *Random Variables with Measurability
Constraints with Application to Opportunistic Scheduling* (`arXiv:2207.02345`), proved under
standard Lean axioms.

## Main declarations

- **Uncountability of `[0, 1]` and Borel space characterization**:
  `not_countable_unitInterval`, `not_countable_univ_unitInterval`,
  `exists_measurableSet_unitInterval_measurableEquiv`,
  `standardBorelSpace_of_measurableEquiv_measurableSet_unitInterval`,
  `standardBorelSpace_iff_exists_measurableSet_unitInterval_measurableEquiv`.
- **Uniform random variables on `[0, 1]`**:
  `IsUniformUnitInterval`, `isUniformUnitInterval_def`, `isUniformUnitInterval_iff`,
  `IsUniformUnitInterval.measurable`, `IsUniformUnitInterval.aemeasurable`,
  `IsUniformUnitInterval.map_eq`, `IsUniformUnitInterval.measurePreserving`,
  `IsUniformUnitInterval.hasLaw`, `IsUniformUnitInterval.isProbabilityMeasure`,
  `IsUniformUnitInterval.measure_preimage`, `IsUniformUnitInterval.congr_ae`,
  `isUniformUnitInterval_id`.
- **Sigma-algebras of arbitrary unions and single-coordinate cylindrical sigma-algebras**:
  `iSup_eq_generateFrom_iUnion`, `sSup_image_eq_iSup_subtype`,
  `iSup_subtype_eq_generateFrom_biUnion`, `sSup_image_eq_generateFrom_biUnion`,
  `iSup_subtype_mono`, `iSup_subtype_le_iSup`,
  `pi_eq_generateFrom_subsingletonCoordCylinders`, `pi_eq_generateFrom_singleCoordCylinders`.
- **Shared causal sigma-algebras and stochastic control constraint predicates**:
  `causalSigma`, `causalSigma_def`, `le_causalSigma_of_fin`, `le_causalSigma_of_le`,
  `le_causalSigma_self`, `le_causalSigma_right`, `measurable_state_causalSigma_of_fin`,
  `measurable_state_causalSigma_of_le`, `measurable_state_causalSigma_self`, `causalSigma_mono`,
  `causalSigma_le_of_forall_le`, `causalSigma_le`, `IsCausalMeasurable`, `isCausalMeasurable_def`,
  `isCausalMeasurable_iff`, `IsCausalMeasurable.measurable_step`, `IsCausalMeasurable.measurable`,
  `HasMeasurableChoice`, `hasMeasurableChoice_def`, `hasMeasurableChoice_iff`,
  `HasMeasurableChoice.nonempty`, `HasMeasurableChoice.of_discrete`, `IsMeasurableConstraintGraph`,
  `isMeasurableConstraintGraph_def`, `isMeasurableConstraintGraph_iff`,
  `IsMeasurableConstraintGraph.measurableSet_graph`,
  `IsMeasurableConstraintGraph.measurableSet_mem`,
  `IsMeasurableConstraintGraph.measurableSet_fiber`,
  `IsMeasurableConstraintGraph.of_countable_discrete`, `IsBoundedNonemptyConstraint`,
  `isBoundedNonemptyConstraint_def`, `isBoundedNonemptyConstraint_iff`,
  `IsBoundedNonemptyConstraint.nonempty`, `IsBoundedNonemptyConstraint.isBounded_fiber`,
  `IsBoundedNonemptyConstraint.isBounded_iUnion`, `IsBoundedNonemptyConstraint.exists_norm_le`.
- **Countable powers of `[0, 1]`, uncountable Borel subsets, and null Borel embeddings**:
  `not_countable_pi_unitInterval`, `unitIntervalPiCountableMeasurableEquiv`,
  `nonempty_unitInterval_measurableEquiv_countable_pi`, `unitIntervalPiNatMeasurableEquiv`,
  `nonempty_unitInterval_measurableEquiv_nat_pi`,
  `nonempty_measurableEquiv_unitInterval_of_not_countable`,
  `exists_measurableEmbedding_unitInterval_range_volume_zero`.
- **Composition, multidimensional expansion, and countable coordinate factorization**:
  `measurable_comp_of_subsigma`, `measurable_pi_of_forall_measurable`,
  `measurable_iSup_pi_of_forall_measurable`, `measurable_iSup_subtype_pi_of_forall_measurable`,
  `exists_countable_subset_measurable_comp_restrict`.

## Source correspondence

- `random-variable-representation17.tex`:
  - Section II-A (Terminology, lines 238–272):
    - Borel spaces as measurable spaces isomorphic to Borel subsets of $[0, 1]$ (line 254):
      `standardBorelSpace_iff_exists_measurableSet_unitInterval_measurableEquiv`,
      `exists_measurableSet_unitInterval_measurableEquiv`,
      `standardBorelSpace_of_measurableEquiv_measurableSet_unitInterval`.
    - Cylindrical product $\sigma$-algebra generated by single-coordinate cylinders (lines 259–268)
      and $\sigma$-algebras generated by arbitrary unions:
      `iSup_eq_generateFrom_iUnion`, `sSup_image_eq_iSup_subtype`,
      `iSup_subtype_eq_generateFrom_biUnion`, `sSup_image_eq_generateFrom_biUnion`,
      `pi_eq_generateFrom_subsingletonCoordCylinders`, `pi_eq_generateFrom_singleCoordCylinders`.
    - Uniform distribution $U \sim \mathcal{U}[0, 1]$ (line 271):
      `IsUniformUnitInterval` and its law/congruence lemmas.
  - Section II-B (Standard results, lines 274–318):
    - Lemma 1 (`\label{lem:bijection}`, line 286):
      `unitIntervalPiNatMeasurableEquiv`, `nonempty_unitInterval_measurableEquiv_nat_pi`,
      `unitIntervalPiCountableMeasurableEquiv`,
      `nonempty_unitInterval_measurableEquiv_countable_pi`.
    - Lemma 2 (`\label{lem:uncountable-isomorphism}`, line 290) and null Borel embedding into
      $[0, 1]$ (used in `\label{cor:sure-kallenberg}`):
      `nonempty_measurableEquiv_unitInterval_of_not_countable`,
      `exists_measurableEmbedding_unitInterval_range_volume_zero`.
    - Lemma 3 (`\label{lem:standard2}`, lines 302–318) and countable coordinate factorization on
      arbitrary products:
      `measurable_comp_of_subsigma`, `measurable_pi_of_forall_measurable`,
      `measurable_iSup_pi_of_forall_measurable`,
      `measurable_iSup_subtype_pi_of_forall_measurable`,
      `exists_countable_subset_measurable_comp_restrict`.
  - Section IV (Stochastic control and Opportunistic scheduling, lines 571–593, 758):
    - Causal measurability constraint `\eqref{eq:control1}` (line 572):
      `causalSigma`, `IsCausalMeasurable`.
    - Assumption 1 (`\label{assumption:1}`, line 588): `HasMeasurableChoice`.
    - Assumption 2 (`\label{assumption:2}`, line 591): `IsMeasurableConstraintGraph`.
    - Assumption 3 (`\label{assumption:3}`, line 758): `IsBoundedNonemptyConstraint`.
-/

public section

open scoped MeasureTheory

namespace Papers.arxiv_2207_02345

/-! ### Borel space characterization via Borel subsets of `[0, 1]` -/

/-- The unit interval `[0, 1]` is uncountable as a type. -/
theorem not_countable_unitInterval : ¬ Countable unitInterval := by
  rw [Set.countable_coe_iff, unitInterval, Cardinal.Real.Icc_countable_iff]
  norm_num

/-- The universal subset of the unit interval `[0, 1]` is not countable. -/
theorem not_countable_univ_unitInterval : ¬ (Set.univ : Set unitInterval).Countable := by
  rw [Set.countable_univ_iff]
  exact not_countable_unitInterval

/-- Every standard Borel space is measurably equivalent to a Borel measurable subset of `[0, 1]`. -/
theorem exists_measurableSet_unitInterval_measurableEquiv
    (V : Type*) [MeasurableSpace V] [StandardBorelSpace V] :
    ∃ A : Set unitInterval, MeasurableSet A ∧ Nonempty (V ≃ᵐ A) := by
  let eReal : ℝ ≃ᵐ unitInterval :=
    PolishSpace.measurableEquivOfNotCountable (not_countable (α := ℝ)) not_countable_unitInterval
  have hf : MeasurableEmbedding (fun v : V ↦ eReal (MeasureTheory.embeddingReal V v)) :=
    eReal.measurableEmbedding.comp (MeasureTheory.measurableEmbedding_embeddingReal V)
  exact ⟨Set.range (fun v : V ↦ eReal (MeasureTheory.embeddingReal V v)),
    hf.measurableSet_range, ⟨hf.equivRange⟩⟩

/-- Any measurable space measurably equivalent to a measurable subset of `[0, 1]` is a standard
Borel space. -/
theorem standardBorelSpace_of_measurableEquiv_measurableSet_unitInterval
    {V : Type*} [MeasurableSpace V] {A : Set unitInterval}
    (hA : MeasurableSet A) (e : V ≃ᵐ A) : StandardBorelSpace V := by
  have : StandardBorelSpace A := hA.standardBorel
  exact e.measurableEmbedding.standardBorel

/-- Characterization of standard Borel spaces as measurable spaces measurably equivalent to a
measurable subset of the unit interval `[0, 1]`. -/
theorem standardBorelSpace_iff_exists_measurableSet_unitInterval_measurableEquiv
    (V : Type*) [MeasurableSpace V] :
    StandardBorelSpace V ↔ ∃ A : Set unitInterval, MeasurableSet A ∧ Nonempty (V ≃ᵐ A) :=
  ⟨fun _ ↦ exists_measurableSet_unitInterval_measurableEquiv V,
    fun ⟨_, hA, ⟨e⟩⟩ ↦ standardBorelSpace_of_measurableEquiv_measurableSet_unitInterval hA e⟩

/-! ### Uniform random variables on `[0, 1]` -/

/-- A `[0, 1]`-valued random element `U : Ω → unitInterval` is uniformly distributed on `[0, 1]`
under `P` if `U` is measurable and its pushforward measure `P.map U` equals Lebesgue `volume` on
`unitInterval`. -/
def IsUniformUnitInterval {Ω : Type*} [MeasurableSpace Ω]
    (U : Ω → unitInterval) (P : MeasureTheory.Measure Ω) : Prop :=
  Measurable U ∧ P.map U = MeasureTheory.volume

/-- Definitional unfolding of `IsUniformUnitInterval`. -/
theorem isUniformUnitInterval_def {Ω : Type*} [MeasurableSpace Ω]
    (U : Ω → unitInterval) (P : MeasureTheory.Measure Ω) :
    IsUniformUnitInterval U P = (Measurable U ∧ P.map U = MeasureTheory.volume) := by rfl

/-- Defining equivalence for `IsUniformUnitInterval`. -/
@[simp, grind =]
theorem isUniformUnitInterval_iff {Ω : Type*} [MeasurableSpace Ω]
    {U : Ω → unitInterval} {P : MeasureTheory.Measure Ω} :
    IsUniformUnitInterval U P ↔ Measurable U ∧ P.map U = MeasureTheory.volume := by rfl

/-- A uniform `[0, 1]` random variable is measurable. -/
theorem IsUniformUnitInterval.measurable {Ω : Type*} [MeasurableSpace Ω]
    {U : Ω → unitInterval} {P : MeasureTheory.Measure Ω}
    (hU : IsUniformUnitInterval U P) : Measurable U := hU.1

/-- A uniform `[0, 1]` random variable is almost everywhere measurable. -/
theorem IsUniformUnitInterval.aemeasurable {Ω : Type*} [MeasurableSpace Ω]
    {U : Ω → unitInterval} {P : MeasureTheory.Measure Ω}
    (hU : IsUniformUnitInterval U P) : AEMeasurable U P := hU.measurable.aemeasurable

/-- Pushforward law identity `P.map U = volume` for a uniform `[0, 1]` random variable. -/
theorem IsUniformUnitInterval.map_eq {Ω : Type*} [MeasurableSpace Ω]
    {U : Ω → unitInterval} {P : MeasureTheory.Measure Ω}
    (hU : IsUniformUnitInterval U P) : P.map U = MeasureTheory.volume := hU.2

/-- A uniform `[0, 1]` random variable is measure-preserving into `(unitInterval, volume)`. -/
theorem IsUniformUnitInterval.measurePreserving {Ω : Type*} [MeasurableSpace Ω]
    {U : Ω → unitInterval} {P : MeasureTheory.Measure Ω}
    (hU : IsUniformUnitInterval U P) :
    MeasureTheory.MeasurePreserving U P MeasureTheory.volume :=
  ⟨hU.measurable, hU.map_eq⟩

/-- Bridge from `IsUniformUnitInterval` to `ProbabilityTheory.HasLaw`. -/
theorem IsUniformUnitInterval.hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {U : Ω → unitInterval} {P : MeasureTheory.Measure Ω}
    (hU : IsUniformUnitInterval U P) :
    ProbabilityTheory.HasLaw U MeasureTheory.volume P :=
  ⟨hU.aemeasurable, hU.map_eq⟩

/-- Any measure supporting a uniform `[0, 1]` random variable is a probability measure. -/
theorem IsUniformUnitInterval.isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    {U : Ω → unitInterval} {P : MeasureTheory.Measure Ω}
    (hU : IsUniformUnitInterval U P) : MeasureTheory.IsProbabilityMeasure P :=
  hU.hasLaw.isProbabilityMeasure

/-- Preimage measure formula for a uniform `[0, 1]` random variable on measurable sets. -/
theorem IsUniformUnitInterval.measure_preimage {Ω : Type*} [MeasurableSpace Ω]
    {U : Ω → unitInterval} {P : MeasureTheory.Measure Ω}
    (hU : IsUniformUnitInterval U P) {B : Set unitInterval} (hB : MeasurableSet B) :
    P (U ⁻¹' B) = MeasureTheory.volume B := by
  rw [← MeasureTheory.Measure.map_apply hU.measurable hB, hU.map_eq]

/-- Stability of `IsUniformUnitInterval` under measurable `P`-almost-everywhere modification. -/
theorem IsUniformUnitInterval.congr_ae {Ω : Type*} [MeasurableSpace Ω]
    {U W : Ω → unitInterval} {P : MeasureTheory.Measure Ω}
    (hU : IsUniformUnitInterval U P) (hW : Measurable W)
    (hWU : W =ᵐ[P] U) : IsUniformUnitInterval W P :=
  ⟨hW, by rw [MeasureTheory.Measure.map_congr hWU, hU.map_eq]⟩

/-- The identity map on `unitInterval` is uniformly distributed under Lebesgue `volume`. -/
theorem isUniformUnitInterval_id :
    IsUniformUnitInterval (id : unitInterval → unitInterval) MeasureTheory.volume :=
  ⟨measurable_id, MeasureTheory.Measure.map_id⟩

/-! ### Sigma-algebras of arbitrary unions and single-coordinate cylindrical sigma-algebras -/

/-- The supremum `⨆ j, H j` of an indexed family of $\sigma$-algebras on `Ω` equals the
$\sigma$-algebra generated by the union of their measurable sets. -/
theorem iSup_eq_generateFrom_iUnion {Ω J : Type*} (H : J → MeasurableSpace Ω) :
    (⨆ j : J, H j) =
      MeasurableSpace.generateFrom (⋃ j : J, {A : Set Ω | MeasurableSet[H j] A}) :=
  (MeasurableSpace.generateFrom_iUnion_measurableSet H).symm

/-- For a subset `S : Set J`, `sSup (H '' S)` coincides with the subtype-indexed supremum
`⨆ j : S, H j.1`. -/
theorem sSup_image_eq_iSup_subtype {Ω J : Type*} (H : J → MeasurableSpace Ω) (S : Set J) :
    sSup (H '' S) = (⨆ j : S, H j.1) :=
  sSup_image'

/-- For `S : Set J`, the subtype-indexed supremum `⨆ j : S, H j.1` equals `generateFrom` of the
union of `{A | MeasurableSet[H j.1] A}` over `j : S`. -/
theorem iSup_subtype_eq_generateFrom_biUnion {Ω J : Type*}
    (H : J → MeasurableSpace Ω) (S : Set J) :
    (⨆ j : S, H j.1) =
      MeasurableSpace.generateFrom (⋃ j : S, {A : Set Ω | MeasurableSet[H j.1] A}) :=
  iSup_eq_generateFrom_iUnion (fun j : S ↦ H j.1)

/-- For `S : Set J`, `sSup (H '' S)` equals `generateFrom` of the union of
`{A | MeasurableSet[H j.1] A}` over `j : S`. -/
theorem sSup_image_eq_generateFrom_biUnion {Ω J : Type*}
    (H : J → MeasurableSpace Ω) (S : Set J) :
    sSup (H '' S) =
      MeasurableSpace.generateFrom (⋃ j : S, {A : Set Ω | MeasurableSet[H j.1] A}) := by
  rw [sSup_image_eq_iSup_subtype, iSup_subtype_eq_generateFrom_biUnion]

/-- Monotonicity of `⨆ j : S, H j.1` with respect to set inclusion `S₁ ⊆ S₂`. -/
theorem iSup_subtype_mono {Ω J : Type*} (H : J → MeasurableSpace Ω)
    {S₁ S₂ : Set J} (hS : S₁ ⊆ S₂) :
    (⨆ j : S₁, H j.1) ≤ (⨆ j : S₂, H j.1) :=
  iSup_le fun j ↦ le_iSup_of_le ⟨j.1, hS j.2⟩ le_rfl

/-- For any subset `S : Set J`, `⨆ j : S, H j.1 ≤ ⨆ j : J, H j`. -/
theorem iSup_subtype_le_iSup {Ω J : Type*} (H : J → MeasurableSpace Ω) (S : Set J) :
    (⨆ j : S, H j.1) ≤ (⨆ j : J, H j) :=
  iSup_le fun j ↦ le_iSup H j.1

/-- On any indexed product `∀ j : J, Ω_j j` (including empty, countable, or uncountable `J`), the
product $\sigma$-algebra `MeasurableSpace.pi` is generated by cylindrical sets `Set.univ.pi A`
with `A j` measurable for every `j` and `A j = Set.univ` for all but at most one index `j`. -/
theorem pi_eq_generateFrom_subsingletonCoordCylinders
    {J : Type*} {Ω_j : J → Type*} [∀ j, MeasurableSpace (Ω_j j)] :
    (MeasurableSpace.pi : MeasurableSpace (∀ j, Ω_j j)) =
      MeasurableSpace.generateFrom
        {C : Set (∀ j, Ω_j j) | ∃ A : ∀ j, Set (Ω_j j),
          (∀ j, MeasurableSet (A j)) ∧ {j : J | A j ≠ Set.univ}.Subsingleton ∧
            C = Set.univ.pi A} := by
  classical
  apply le_antisymm
  · rw [MeasurableSpace.pi_eq_generateFrom_projections]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨j₀, S, hS, rfl⟩
    refine MeasurableSpace.measurableSet_generateFrom
      ⟨Function.update (fun _ ↦ Set.univ) j₀ S, ?_, ?_, ?_⟩
    · intro j
      by_cases hj : j = j₀
      · subst hj; simpa using hS
      · simp [hj]
    · intro j₁ hj₁ j₂ hj₂
      have h₁ : j₁ = j₀ := by
        by_contra hne
        exact hj₁ (Function.update_of_ne hne S (fun _ ↦ Set.univ))
      have h₂ : j₂ = j₀ := by
        by_contra hne
        exact hj₂ (Function.update_of_ne hne S (fun _ ↦ Set.univ))
      exact h₁.trans h₂.symm
    · ext x
      simp only [Function.eval, Set.mem_preimage, Set.mem_univ_pi]
      refine ⟨fun hx j ↦ ?_, fun hx ↦ by simpa using hx j₀⟩
      by_cases hj : j = j₀
      · subst hj; simpa using hx
      · simp [hj]
  · refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨A, hA_meas, hA_sub, rfl⟩
    by_cases hne : {j : J | A j ≠ Set.univ}.Nonempty
    · obtain ⟨j₀, hj₀⟩ := hne
      have heq : Set.univ.pi A = Function.eval j₀ ⁻¹' A j₀ := by
        ext x
        simp only [Set.mem_univ_pi, Function.eval, Set.mem_preimage]
        refine ⟨fun hx ↦ hx j₀, fun hxj₀ j ↦ ?_⟩
        by_cases hj : j = j₀
        · subst hj; exact hxj₀
        · have hAuniv : A j = Set.univ := by
            by_contra hAj
            exact hj (hA_sub hAj hj₀)
          simp [hAuniv]
      rw [heq]
      exact measurable_pi_apply j₀ (hA_meas j₀)
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      have hAuniv : ∀ j, A j = Set.univ := fun j ↦ by
        by_contra hj
        exact Set.notMem_empty j (hne ▸ hj)
      have heq : Set.univ.pi A = Set.univ := by
        ext x
        simp [hAuniv]
      rw [heq]
      exact MeasurableSet.univ

/-- When `J` is nonempty, `MeasurableSpace.pi` on `∀ j : J, Ω_j j` equals `generateFrom` of the
cylindrical sets `Set.univ.pi A` where every `A j` is measurable and `∃ j₀, ∀ j ≠ j₀, A j = univ`.
-/
theorem pi_eq_generateFrom_singleCoordCylinders
    {J : Type*} [Nonempty J] {Ω_j : J → Type*} [∀ j, MeasurableSpace (Ω_j j)] :
    (MeasurableSpace.pi : MeasurableSpace (∀ j, Ω_j j)) =
      MeasurableSpace.generateFrom
        {C : Set (∀ j, Ω_j j) | ∃ A : ∀ j, Set (Ω_j j),
          (∀ j, MeasurableSet (A j)) ∧ (∃ j₀ : J, ∀ j ≠ j₀, A j = Set.univ) ∧
            C = Set.univ.pi A} := by
  rw [pi_eq_generateFrom_subsingletonCoordCylinders]
  congr 1
  ext C
  refine ⟨?_, ?_⟩
  · rintro ⟨A, hAm, hAsub, rfl⟩
    refine ⟨A, hAm, ?_, rfl⟩
    by_cases hne : {j : J | A j ≠ Set.univ}.Nonempty
    · obtain ⟨j₀, hj₀⟩ := hne
      refine ⟨j₀, fun j hj ↦ ?_⟩
      by_contra hAj
      exact hj (hAsub hAj hj₀)
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨Classical.arbitrary J, fun j _ ↦ ?_⟩
      by_contra hAj
      exact Set.notMem_empty j (hne ▸ hAj)
  · rintro ⟨A, hAm, ⟨j₀, hj₀⟩, rfl⟩
    refine ⟨A, hAm, ?_, rfl⟩
    intro j₁ hj₁ j₂ hj₂
    have h₁ : j₁ = j₀ := by
      by_contra hne
      exact hj₁ (hj₀ j₁ hne)
    have h₂ : j₂ = j₀ := by
      by_contra hne
      exact hj₂ (hj₀ j₂ hne)
    exact h₁.trans h₂.symm

/-! ### Shared causal sigma-algebras and stochastic control predicates -/

/-- The causal decision $\sigma$-algebra at step `k : ℕ`, generated by the observed states
`S 0, …, S k` together with an auxiliary randomization $\sigma$-algebra `G`. -/
@[instance_reducible]
def causalSigma {Ω Ω_S : Type*} [mS : MeasurableSpace Ω_S]
    (S : ℕ → Ω → Ω_S) (G : MeasurableSpace Ω) (k : ℕ) : MeasurableSpace Ω :=
  (⨆ i : Fin (k + 1), mS.comap (S i)) ⊔ G

/-- Definitional unfolding of `causalSigma`. -/
theorem causalSigma_def {Ω Ω_S : Type*} [mS : MeasurableSpace Ω_S]
    (S : ℕ → Ω → Ω_S) (G : MeasurableSpace Ω) (k : ℕ) :
    causalSigma S G k = (⨆ i : Fin (k + 1), mS.comap (S i)) ⊔ G := by rfl

/-- Each state pullback `mS.comap (S i)` for `i : Fin (k + 1)` is contained in
`causalSigma S G k`. -/
theorem le_causalSigma_of_fin {Ω Ω_S : Type*} [mS : MeasurableSpace Ω_S]
    {S : ℕ → Ω → Ω_S} {G : MeasurableSpace Ω} {k : ℕ} (i : Fin (k + 1)) :
    mS.comap (S i) ≤ causalSigma S G k :=
  le_sup_of_le_left (le_iSup (fun j : Fin (k + 1) ↦ mS.comap (S j)) i)

/-- Each state pullback `mS.comap (S i)` for `i ≤ k` is contained in `causalSigma S G k`. -/
theorem le_causalSigma_of_le {Ω Ω_S : Type*} [mS : MeasurableSpace Ω_S]
    {S : ℕ → Ω → Ω_S} {G : MeasurableSpace Ω} {i k : ℕ} (hik : i ≤ k) :
    mS.comap (S i) ≤ causalSigma S G k :=
  le_causalSigma_of_fin ⟨i, Nat.lt_succ_of_le hik⟩

/-- The current-step state pullback `mS.comap (S k)` is contained in `causalSigma S G k`. -/
theorem le_causalSigma_self {Ω Ω_S : Type*} [mS : MeasurableSpace Ω_S]
    {S : ℕ → Ω → Ω_S} {G : MeasurableSpace Ω} {k : ℕ} :
    mS.comap (S k) ≤ causalSigma S G k :=
  le_causalSigma_of_le le_rfl

/-- The randomization $\sigma$-algebra `G` is contained in `causalSigma S G k`. -/
theorem le_causalSigma_right {Ω Ω_S : Type*} [MeasurableSpace Ω_S]
    {S : ℕ → Ω → Ω_S} {G : MeasurableSpace Ω} {k : ℕ} :
    G ≤ causalSigma S G k :=
  le_sup_right

/-- For `i : Fin (k + 1)`, the state `S i` is measurable with respect to `causalSigma S G k`. -/
theorem measurable_state_causalSigma_of_fin {Ω Ω_S : Type*} [MeasurableSpace Ω_S]
    {S : ℕ → Ω → Ω_S} {G : MeasurableSpace Ω} {k : ℕ} (i : Fin (k + 1)) :
    Measurable[causalSigma S G k] (S i) :=
  measurable_iff_comap_le.mpr (le_causalSigma_of_fin i)

/-- For `i ≤ k`, the state `S i` is measurable with respect to `causalSigma S G k`. -/
theorem measurable_state_causalSigma_of_le {Ω Ω_S : Type*} [MeasurableSpace Ω_S]
    {S : ℕ → Ω → Ω_S} {G : MeasurableSpace Ω} {i k : ℕ} (hik : i ≤ k) :
    Measurable[causalSigma S G k] (S i) :=
  measurable_iff_comap_le.mpr (le_causalSigma_of_le hik)

/-- The current state `S k` is measurable with respect to `causalSigma S G k`. -/
theorem measurable_state_causalSigma_self {Ω Ω_S : Type*} [MeasurableSpace Ω_S]
    {S : ℕ → Ω → Ω_S} {G : MeasurableSpace Ω} {k : ℕ} :
    Measurable[causalSigma S G k] (S k) :=
  measurable_state_causalSigma_of_le le_rfl

/-- The causal $\sigma$-algebras `causalSigma S G` form a monotone filtration in `k`. -/
theorem causalSigma_mono {Ω Ω_S : Type*} [MeasurableSpace Ω_S]
    (S : ℕ → Ω → Ω_S) (G : MeasurableSpace Ω) :
    Monotone (causalSigma S G) := by
  intro j k hjk
  refine sup_le (iSup_le fun i ↦ ?_) le_causalSigma_right
  exact le_causalSigma_of_le ((Nat.lt_succ_iff.mp i.2).trans hjk)

/-- If `S i` is measurable for all `i ≤ k` and `G ≤ mΩ`, then `causalSigma S G k ≤ mΩ`. -/
theorem causalSigma_le_of_forall_le {Ω Ω_S : Type*} {G : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace Ω_S] {S : ℕ → Ω → Ω_S} {k : ℕ}
    (hS : ∀ i ≤ k, Measurable (S i)) (hG : G ≤ mΩ) :
    causalSigma S G k ≤ mΩ :=
  sup_le (iSup_le fun i ↦ (hS i.1 (Nat.lt_succ_iff.mp i.2)).comap_le) hG

/-- If every `S i` is measurable on `(Ω, mΩ)` and `G ≤ mΩ`, then `causalSigma S G k ≤ mΩ`. -/
theorem causalSigma_le {Ω Ω_S : Type*} {G : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace Ω_S] {S : ℕ → Ω → Ω_S} {k : ℕ}
    (hS : ∀ i, Measurable (S i)) (hG : G ≤ mΩ) :
    causalSigma S G k ≤ mΩ :=
  causalSigma_le_of_forall_le (fun i _ ↦ hS i) hG

/-- A sequence of decisions `X : ℕ → Ω → Ω_X` is causally measurable with respect to the state
sequence `S` and randomization $\sigma$-algebra `G` if `X k` is `causalSigma S G k`-measurable for
every `k : ℕ`. -/
def IsCausalMeasurable {Ω Ω_S Ω_X : Type*} [MeasurableSpace Ω_S] [MeasurableSpace Ω_X]
    (S : ℕ → Ω → Ω_S) (G : MeasurableSpace Ω) (X : ℕ → Ω → Ω_X) : Prop :=
  ∀ k : ℕ, Measurable[causalSigma S G k] (X k)

/-- Definitional unfolding of `IsCausalMeasurable`. -/
theorem isCausalMeasurable_def {Ω Ω_S Ω_X : Type*} [MeasurableSpace Ω_S] [MeasurableSpace Ω_X]
    (S : ℕ → Ω → Ω_S) (G : MeasurableSpace Ω) (X : ℕ → Ω → Ω_X) :
    IsCausalMeasurable S G X = ∀ k : ℕ, Measurable[causalSigma S G k] (X k) := by rfl

/-- Defining equivalence for `IsCausalMeasurable`. -/
@[simp, grind =]
theorem isCausalMeasurable_iff {Ω Ω_S Ω_X : Type*} [MeasurableSpace Ω_S] [MeasurableSpace Ω_X]
    {S : ℕ → Ω → Ω_S} {G : MeasurableSpace Ω} {X : ℕ → Ω → Ω_X} :
    IsCausalMeasurable S G X ↔ ∀ k : ℕ, Measurable[causalSigma S G k] (X k) := by rfl

/-- Extraction of step-`k` causal measurability from `IsCausalMeasurable`. -/
theorem IsCausalMeasurable.measurable_step {Ω Ω_S Ω_X : Type*}
    [MeasurableSpace Ω_S] [MeasurableSpace Ω_X]
    {S : ℕ → Ω → Ω_S} {G : MeasurableSpace Ω} {X : ℕ → Ω → Ω_X}
    (hX : IsCausalMeasurable S G X) (k : ℕ) :
    Measurable[causalSigma S G k] (X k) :=
  hX k

/-- Every causally measurable decision sequence is ambiently measurable when the states `S k` are
measurable and `G ≤ mΩ`. -/
theorem IsCausalMeasurable.measurable {Ω Ω_S Ω_X : Type*} {G : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace Ω_S] [MeasurableSpace Ω_X]
    {S : ℕ → Ω → Ω_S} {X : ℕ → Ω → Ω_X}
    (hX : IsCausalMeasurable S G X) (hS : ∀ k, Measurable (S k)) (hG : G ≤ mΩ) :
    ∀ k, Measurable (X k) :=
  fun k ↦ (hX k).mono (causalSigma_le hS hG) le_rfl

/-- Existence of a deterministic measurable selector `ψ : Ω_S → Ω_X` satisfying `ψ s ∈ C s` for
every state `s : Ω_S`. -/
def HasMeasurableChoice {Ω_S Ω_X : Type*} [MeasurableSpace Ω_S] [MeasurableSpace Ω_X]
    (C : Ω_S → Set Ω_X) : Prop :=
  ∃ ψ : Ω_S → Ω_X, Measurable ψ ∧ ∀ s, ψ s ∈ C s

/-- Definitional unfolding of `HasMeasurableChoice`. -/
theorem hasMeasurableChoice_def {Ω_S Ω_X : Type*} [MeasurableSpace Ω_S] [MeasurableSpace Ω_X]
    (C : Ω_S → Set Ω_X) :
    HasMeasurableChoice C = ∃ ψ : Ω_S → Ω_X, Measurable ψ ∧ ∀ s, ψ s ∈ C s := by rfl

/-- Defining equivalence for `HasMeasurableChoice`. -/
@[simp, grind =]
theorem hasMeasurableChoice_iff {Ω_S Ω_X : Type*} [MeasurableSpace Ω_S] [MeasurableSpace Ω_X]
    {C : Ω_S → Set Ω_X} :
    HasMeasurableChoice C ↔ ∃ ψ : Ω_S → Ω_X, Measurable ψ ∧ ∀ s, ψ s ∈ C s := by rfl

/-- If `C` admits a measurable selector, every constraint set `C s` is nonempty. -/
theorem HasMeasurableChoice.nonempty {Ω_S Ω_X : Type*} [MeasurableSpace Ω_S] [MeasurableSpace Ω_X]
    {C : Ω_S → Set Ω_X} (hC : HasMeasurableChoice C) (s : Ω_S) :
    (C s).Nonempty := by
  obtain ⟨ψ, -, hψ⟩ := hC
  exact ⟨ψ s, hψ s⟩

/-- On a discrete measurable state space `Ω_S`, any fiberwise nonempty correspondence `C` admits a
measurable selector. -/
theorem HasMeasurableChoice.of_discrete {Ω_S Ω_X : Type*} [MeasurableSpace Ω_S]
    [DiscreteMeasurableSpace Ω_S] [MeasurableSpace Ω_X] {C : Ω_S → Set Ω_X}
    (hC : ∀ s, (C s).Nonempty) :
    HasMeasurableChoice C := by
  choose ψ hψ using hC
  exact ⟨ψ, Measurable.of_discrete, hψ⟩

/-- Product-measurability of the constraint graph `{(s, x) : Ω_S × Ω_X | x ∈ C s}`. -/
def IsMeasurableConstraintGraph {Ω_S Ω_X : Type*} [MeasurableSpace Ω_S] [MeasurableSpace Ω_X]
    (C : Ω_S → Set Ω_X) : Prop :=
  MeasurableSet {p : Ω_S × Ω_X | p.2 ∈ C p.1}

/-- Definitional unfolding of `IsMeasurableConstraintGraph`. -/
theorem isMeasurableConstraintGraph_def {Ω_S Ω_X : Type*}
    [MeasurableSpace Ω_S] [MeasurableSpace Ω_X] (C : Ω_S → Set Ω_X) :
    IsMeasurableConstraintGraph C = MeasurableSet {p : Ω_S × Ω_X | p.2 ∈ C p.1} := by rfl

/-- Defining equivalence for `IsMeasurableConstraintGraph`. -/
@[simp, grind =]
theorem isMeasurableConstraintGraph_iff {Ω_S Ω_X : Type*}
    [MeasurableSpace Ω_S] [MeasurableSpace Ω_X] {C : Ω_S → Set Ω_X} :
    IsMeasurableConstraintGraph C ↔ MeasurableSet {p : Ω_S × Ω_X | p.2 ∈ C p.1} := by rfl

/-- Direct projection of graph measurability from `IsMeasurableConstraintGraph`. -/
theorem IsMeasurableConstraintGraph.measurableSet_graph {Ω_S Ω_X : Type*}
    [MeasurableSpace Ω_S] [MeasurableSpace Ω_X] {C : Ω_S → Set Ω_X}
    (hC : IsMeasurableConstraintGraph C) :
    MeasurableSet {p : Ω_S × Ω_X | p.2 ∈ C p.1} := hC

/-- Under `IsMeasurableConstraintGraph C`, `{a | g a ∈ C (f a)}` is measurable for any measurable
maps `f : α → Ω_S` and `g : α → Ω_X`. -/
theorem IsMeasurableConstraintGraph.measurableSet_mem {α Ω_S Ω_X : Type*}
    [MeasurableSpace α] [MeasurableSpace Ω_S] [MeasurableSpace Ω_X]
    {C : Ω_S → Set Ω_X} (hC : IsMeasurableConstraintGraph C)
    {f : α → Ω_S} {g : α → Ω_X} (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {a : α | g a ∈ C (f a)} :=
  hC.preimage (hf.prodMk hg)

/-- Under `IsMeasurableConstraintGraph C`, every fiber `C s` is measurable in `Ω_X`. -/
theorem IsMeasurableConstraintGraph.measurableSet_fiber {Ω_S Ω_X : Type*}
    [MeasurableSpace Ω_S] [MeasurableSpace Ω_X] {C : Ω_S → Set Ω_X}
    (hC : IsMeasurableConstraintGraph C) (s : Ω_S) :
    MeasurableSet (C s) :=
  hC.measurableSet_mem measurable_const measurable_id

/-- On a countable discrete measurable state space `Ω_S`, any correspondence `C` with measurable
fibers `C s` has a measurable constraint graph. -/
theorem IsMeasurableConstraintGraph.of_countable_discrete {Ω_S Ω_X : Type*}
    [MeasurableSpace Ω_S] [DiscreteMeasurableSpace Ω_S] [Countable Ω_S] [MeasurableSpace Ω_X]
    {C : Ω_S → Set Ω_X} (hC : ∀ s, MeasurableSet (C s)) :
    IsMeasurableConstraintGraph C := by
  have heq : {p : Ω_S × Ω_X | p.2 ∈ C p.1} = ⋃ s : Ω_S, ({s} : Set Ω_S) ×ˢ C s := by
    ext ⟨s, x⟩
    simp
  rw [IsMeasurableConstraintGraph, heq]
  exact MeasurableSet.iUnion fun s ↦ (MeasurableSet.of_discrete).prod (hC s)

/-- Uniform boundedness and fiberwise nonemptiness of a set-valued constraint `C : Ω_S → Set E`
into a seminormed group `E`: there exists a bounded set `D ⊆ E` containing every `C s`, with each
`C s` nonempty. -/
def IsBoundedNonemptyConstraint {Ω_S E : Type*} [SeminormedAddCommGroup E]
    (C : Ω_S → Set E) : Prop :=
  ∃ D : Set E, Bornology.IsBounded D ∧ ∀ s, (C s).Nonempty ∧ C s ⊆ D

/-- Definitional unfolding of `IsBoundedNonemptyConstraint`. -/
theorem isBoundedNonemptyConstraint_def {Ω_S E : Type*} [SeminormedAddCommGroup E]
    (C : Ω_S → Set E) :
    IsBoundedNonemptyConstraint C =
      (∃ D : Set E, Bornology.IsBounded D ∧ ∀ s, (C s).Nonempty ∧ C s ⊆ D) := by rfl

/-- Defining equivalence for `IsBoundedNonemptyConstraint`. -/
@[simp, grind =]
theorem isBoundedNonemptyConstraint_iff {Ω_S E : Type*} [SeminormedAddCommGroup E]
    {C : Ω_S → Set E} :
    IsBoundedNonemptyConstraint C ↔
      ∃ D : Set E, Bornology.IsBounded D ∧ ∀ s, (C s).Nonempty ∧ C s ⊆ D := by rfl

/-- Every fiber `C s` of an `IsBoundedNonemptyConstraint` correspondence is nonempty. -/
theorem IsBoundedNonemptyConstraint.nonempty {Ω_S E : Type*} [SeminormedAddCommGroup E]
    {C : Ω_S → Set E} (hC : IsBoundedNonemptyConstraint C) (s : Ω_S) :
    (C s).Nonempty := by
  obtain ⟨_, _, hD⟩ := hC
  exact (hD s).1

/-- Every fiber `C s` of an `IsBoundedNonemptyConstraint` correspondence is bounded. -/
theorem IsBoundedNonemptyConstraint.isBounded_fiber {Ω_S E : Type*} [SeminormedAddCommGroup E]
    {C : Ω_S → Set E} (hC : IsBoundedNonemptyConstraint C) (s : Ω_S) :
    Bornology.IsBounded (C s) := by
  obtain ⟨D, hDbdd, hD⟩ := hC
  exact hDbdd.subset (hD s).2

/-- The union `⋃ s, C s` of all constraint fibers is bounded under `IsBoundedNonemptyConstraint`. -/
theorem IsBoundedNonemptyConstraint.isBounded_iUnion {Ω_S E : Type*} [SeminormedAddCommGroup E]
    {C : Ω_S → Set E} (hC : IsBoundedNonemptyConstraint C) :
    Bornology.IsBounded (⋃ s, C s) := by
  obtain ⟨D, hDbdd, hD⟩ := hC
  exact hDbdd.subset (Set.iUnion_subset fun s ↦ (hD s).2)

/-- Uniform norm bound `∃ M ≥ 0, ∀ s, ∀ x ∈ C s, ‖x‖ ≤ M` for `IsBoundedNonemptyConstraint`. -/
theorem IsBoundedNonemptyConstraint.exists_norm_le {Ω_S E : Type*} [SeminormedAddCommGroup E]
    {C : Ω_S → Set E} (hC : IsBoundedNonemptyConstraint C) :
    ∃ M ≥ (0 : ℝ), ∀ s, ∀ x ∈ C s, ‖x‖ ≤ M := by
  obtain ⟨D, hDbdd, hD⟩ := hC
  obtain ⟨R, hR⟩ := (isBounded_iff_forall_norm_le (s := D)).mp hDbdd
  refine ⟨max R 0, le_max_right R 0, fun s x hx ↦ ?_⟩
  exact (hR x ((hD s).2 hx)).trans (le_max_left R 0)

/-! ### Borel isomorphisms of `[0, 1]` with countable powers and uncountable Borel sets -/

/-- For any nonempty index type `K`, the function space `K → unitInterval` is uncountable. -/
theorem not_countable_pi_unitInterval (K : Type*) [Nonempty K] :
    ¬ Countable (K → unitInterval) := by
  intro _
  exact not_countable_unitInterval (Function.const_injective (α := K)).countable

/-- Measurable isomorphism between `[0, 1]` and `[0, 1]^K` for any nonempty countable type `K`. -/
noncomputable def unitIntervalPiCountableMeasurableEquiv
    (K : Type*) [Countable K] [Nonempty K] :
    unitInterval ≃ᵐ (K → unitInterval) :=
  PolishSpace.measurableEquivOfNotCountable
    not_countable_unitInterval (not_countable_pi_unitInterval K)

/-- Existence of a measurable isomorphism between `[0, 1]` and `[0, 1]^K` for any nonempty
countable type `K`. -/
theorem nonempty_unitInterval_measurableEquiv_countable_pi
    (K : Type*) [Countable K] [Nonempty K] :
    Nonempty (unitInterval ≃ᵐ (K → unitInterval)) :=
  ⟨unitIntervalPiCountableMeasurableEquiv K⟩

/-- Measurable isomorphism between `[0, 1]` and the countable product `[0, 1]^ℕ`. -/
noncomputable def unitIntervalPiNatMeasurableEquiv :
    unitInterval ≃ᵐ (ℕ → unitInterval) :=
  unitIntervalPiCountableMeasurableEquiv ℕ

/-- Existence of a measurable isomorphism between `[0, 1]` and `[0, 1]^ℕ`. -/
theorem nonempty_unitInterval_measurableEquiv_nat_pi :
    Nonempty (unitInterval ≃ᵐ (ℕ → unitInterval)) :=
  ⟨unitIntervalPiNatMeasurableEquiv⟩

/-- Kuratowski's Borel isomorphism for uncountable Borel subsets: every uncountable measurable
subset `D` of a standard Borel space `V` is measurably isomorphic to `[0, 1]`. -/
theorem nonempty_measurableEquiv_unitInterval_of_not_countable
    {V : Type*} [MeasurableSpace V] [StandardBorelSpace V] {D : Set V}
    (hD_meas : MeasurableSet D) (hD_unc : ¬ D.Countable) :
    Nonempty (D ≃ᵐ unitInterval) := by
  have : StandardBorelSpace D := hD_meas.standardBorel
  have hD_type_unc : ¬ Countable D := by
    rwa [← Set.countable_coe_iff] at hD_unc
  exact ⟨PolishSpace.measurableEquivOfNotCountable hD_type_unc not_countable_unitInterval⟩

/-- Every standard Borel space `V` admits a measurable embedding into `unitInterval` whose range is
measurable and has Lebesgue measure `0` (constructed via the ternary Cantor set). -/
theorem exists_measurableEmbedding_unitInterval_range_volume_zero
    (V : Type*) [MeasurableSpace V] [StandardBorelSpace V] :
    ∃ e : V → unitInterval, MeasurableEmbedding e ∧
      MeasurableSet (Set.range e) ∧
      (MeasureTheory.volume : MeasureTheory.Measure unitInterval) (Set.range e) = 0 := by
  have _ : CompactSpace cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
  have hinc : MeasurableEmbedding (Set.inclusion cantorSet_subset_unitInterval) :=
    (continuous_inclusion cantorSet_subset_unitInterval).isClosedEmbedding
      (Set.inclusion_injective cantorSet_subset_unitInterval) |>.measurableEmbedding
  have hcantor : MeasurableEmbedding cantorSetHomeomorphNatToBool.symm :=
    cantorSetHomeomorphNatToBool.symm.toMeasurableEquiv.measurableEmbedding
  have hbool : MeasurableEmbedding
      (PolishSpace.measurableEquivNatBoolOfNotCountable (not_countable (α := ℝ))) :=
    (PolishSpace.measurableEquivNatBoolOfNotCountable
      (not_countable (α := ℝ))).measurableEmbedding
  let e : V → unitInterval := fun v ↦
    Set.inclusion cantorSet_subset_unitInterval
      (cantorSetHomeomorphNatToBool.symm
        (PolishSpace.measurableEquivNatBoolOfNotCountable (not_countable (α := ℝ))
          (MeasureTheory.embeddingReal V v)))
  have he : MeasurableEmbedding e :=
    hinc.comp (hcantor.comp (hbool.comp (MeasureTheory.measurableEmbedding_embeddingReal V)))
  refine ⟨e, he, he.measurableSet_range, ?_⟩
  rw [unitInterval.volume_apply]
  refine MeasureTheory.measure_mono_null ?_ TauCeti.volume_cantorSet
  rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
  exact (cantorSetHomeomorphNatToBool.symm _).2

/-! ### Composition, multidimensional expansion, and countable coordinate factorization -/

/-- Composition with an ambiently measurable map `g : Ω₂ → Ω₃` preserves `H`-measurability of
`f : Ω₁ → Ω₂` for any $\sigma$-algebra `H` on `Ω₁`. -/
theorem measurable_comp_of_subsigma {Ω₁ Ω₂ Ω₃ : Type*} {H : MeasurableSpace Ω₁}
    [MeasurableSpace Ω₂] [MeasurableSpace Ω₃] {f : Ω₁ → Ω₂} {g : Ω₂ → Ω₃}
    (hf : Measurable[H] f) (hg : Measurable g) :
    Measurable[H] (g ∘ f) :=
  fun _ hs ↦ hf (hg hs)

/-- Multidimensional expansion: if `Y j : Ω → Ω_j j` is measurable for every `j : J`, then
`ω ↦ (fun j ↦ Y j ω)` is measurable into the product space `∀ j, Ω_j j`. -/
theorem measurable_pi_of_forall_measurable {Ω J : Type*} [MeasurableSpace Ω]
    {Ω_j : J → Type*} [∀ j, MeasurableSpace (Ω_j j)] {Y : ∀ j : J, Ω → Ω_j j}
    (hY : ∀ j : J, Measurable (Y j)) :
    Measurable (fun ω j ↦ Y j ω) :=
  Measurable.of_eval hY

/-- Sub-$\sigma$-algebra multidimensional expansion: if `Y j : Ω → Ω_j j` is `H j`-measurable for
each `j : J`, then `ω ↦ (fun j ↦ Y j ω)` is `⨆ j : J, H j`-measurable. -/
theorem measurable_iSup_pi_of_forall_measurable {Ω J : Type*}
    {Ω_j : J → Type*} [∀ j, MeasurableSpace (Ω_j j)] {H : J → MeasurableSpace Ω}
    {Y : ∀ j : J, Ω → Ω_j j} (hY : ∀ j : J, Measurable[H j] (Y j)) :
    Measurable[⨆ j : J, H j] (fun ω j ↦ Y j ω) := by
  let _ : MeasurableSpace Ω := ⨆ j : J, H j
  exact Measurable.of_eval fun j ↦ (hY j).mono (le_iSup H j) le_rfl

/-- Subtype-indexed multidimensional expansion: for `S : Set J`, if `Y j` is `H j.1`-measurable for
each `j : S`, then `ω ↦ (fun j : S ↦ Y j ω)` is `⨆ j : S, H j.1`-measurable. -/
theorem measurable_iSup_subtype_pi_of_forall_measurable {Ω J : Type*}
    {Ω_j : J → Type*} [∀ j, MeasurableSpace (Ω_j j)] {H : J → MeasurableSpace Ω}
    {S : Set J} {Y : ∀ j : S, Ω → Ω_j j.1}
    (hY : ∀ j : S, Measurable[H j.1] (Y j)) :
    Measurable[⨆ j : S, H j.1] (fun ω (j : S) ↦ Y j ω) :=
  measurable_iSup_pi_of_forall_measurable (Ω_j := fun j : S ↦ Ω_j j.1)
    (H := fun j : S ↦ H j.1) hY

/-- Every measurable map `g : (∀ j : J, Ω_j j) → V` from an arbitrary product of measurable spaces
into a nonempty standard Borel space `V` factors measurably through the restriction to a countable
subset `J₀ : Set J` of coordinates. -/
theorem exists_countable_subset_measurable_comp_restrict
    {J : Type*} {Ω_j : J → Type*} [∀ j, MeasurableSpace (Ω_j j)]
    {V : Type*} [MeasurableSpace V] [StandardBorelSpace V] [Nonempty V]
    {g : (∀ j, Ω_j j) → V} (hg : Measurable g) :
    ∃ (J₀ : Set J) (f : (∀ j : J₀, Ω_j j.1) → V),
      J₀.Countable ∧ Measurable f ∧ ∀ x, g x = f (fun j ↦ x j.1) := by
  let P : Set (Set (∀ j, Ω_j j)) :=
    {S | ∃ (j : J) (A : Set (Ω_j j)), MeasurableSet A ∧ Function.eval j ⁻¹' A = S}
  have hP : (MeasurableSpace.pi : MeasurableSpace (∀ j, Ω_j j)) =
      MeasurableSpace.generateFrom P :=
    MeasurableSpace.pi_eq_generateFrom_projections
  have hgen_pre : ∀ n : ℕ, MeasurableSet[MeasurableSpace.generateFrom P]
      (g ⁻¹' MeasurableSpace.natGeneratingSequence V n) := fun n ↦ by
    rw [← hP]
    exact hg (MeasurableSpace.measurableSet_natGeneratingSequence n)
  choose D hDP hDcount hDmeas using fun n : ℕ ↦
    (hgen_pre n).exists_countable_subset_generateFrom
  let R : Set (Set (∀ j, Ω_j j)) := ⋃ n : ℕ, D n
  have hRcount : R.Countable := Set.countable_iUnion hDcount
  have hRP : R ⊆ P := Set.iUnion_subset hDP
  have _ : Countable R := hRcount.to_subtype
  choose idx A hAmeas hAeq using fun r : R ↦ hRP r.2
  let J₀ : Set J := Set.range idx
  let res : (∀ j, Ω_j j) → (∀ j : J₀, Ω_j j.1) := fun x j ↦ x j.1
  let mRes : MeasurableSpace (∀ j, Ω_j j) :=
    MeasurableSpace.comap res (MeasurableSpace.pi : MeasurableSpace (∀ j : J₀, Ω_j j.1))
  have hR_le : MeasurableSpace.generateFrom R ≤ mRes := by
    refine MeasurableSpace.generateFrom_le fun s hs ↦ ?_
    let r : R := ⟨s, hs⟩
    change MeasurableSet[mRes] r.1
    rw [← hAeq r]
    exact ⟨Function.eval (⟨idx r, Set.mem_range_self r⟩ : J₀) ⁻¹' A r,
      measurable_pi_apply _ (hAmeas r), rfl⟩
  have hg_res : Measurable[mRes] g := by
    refine (@measurable_iff_comap_le _ _ mRes _ g).mpr ?_
    rw [← MeasurableSpace.generateFrom_natGeneratingSequence V, MeasurableSpace.comap_generateFrom]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact hR_le _ (MeasurableSpace.generateFrom_mono (Set.subset_iUnion D n) _ (hDmeas n))
  obtain ⟨f, hf_meas, hgf⟩ := hg_res.exists_eq_measurable_comp
  exact ⟨J₀, f, Set.countable_range idx, hf_meas, fun x ↦ congr_fun hgf x⟩

end Papers.arxiv_2207_02345

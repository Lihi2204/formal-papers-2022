module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Shattuck and Carl Wagner,
   "A Further Look at the Bayes Blind Spot", arXiv:2206.02068 (v1),
   https://arxiv.org/abs/2206.02068. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Order.Setoid.Partition
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Primer on Jeffrey Conditioning and the Bayes Blind Spot (`arXiv:2206.02068v1`, Section 2)

This module formalizes Section 2 ("A primer on Jeffrey conditioning") and the relevant foundations
from Notes 1, 3, 4, and 5 of Mark Shattuck and Carl Wagner, *A Further Look at the Bayes Blind
Spot* (`arXiv:2206.02068v1`), together with the canonical bridges between probability measures on
countable discrete measurable spaces, `PMF X`, and the $\ell^1$ probability simplex
`l1ProbSimplex X` used in Sections 3–5.

## Main declarations

- **Strict coherence and partitions**:
  - `IsStrictlyCoherent`, `isStrictlyCoherent_def`,
    `isStrictlyCoherent_iff`,
    `IsStrictlyCoherent.isProbabilityMeasure`,
    `IsStrictlyCoherent.measure_ne_zero`,
    `IsStrictlyCoherent.measure_pos`,
    `IsStrictlyCoherent.measure_real_pos`,
    `measurableSet_of_countable`,
    `measurableSpace_eq_top_of_countable`,
    `isStrictlyCoherent_iff_singleton`,
    `isStrictlyCoherent_iff_singleton_real_pos`.
  - `IsCountableMeasurablePartition`,
    `isCountableMeasurablePartition_def`,
    `isCountableMeasurablePartition_iff`,
    `IsCountableMeasurablePartition.isPartition`,
    `IsCountableMeasurablePartition.countable`,
    `IsCountableMeasurablePartition.measurableSet`,
    `isCountableMeasurablePartition_iff_isPartition`.
  - `trivialPartition`, `trivialPartition_def`,
    `mem_trivialPartition_iff`, `isPartition_trivialPartition`,
    `isCountableMeasurablePartition_trivialPartition`,
    `ne_trivialPartition_iff`.
  - `IsPartitionCoarser`, `isPartitionCoarser_def`,
    `isPartitionCoarser_iff`, `IsPartitionCoarser.refl`,
    `IsPartitionCoarser.trans`, `isPartitionCoarser_iff_sUnion`.
- **Jeffrey conditioning and the Bayes blind spot**:
  - `ComesFromByJC`, `comesFromByJC_def`,
    `comesFromByJC_iff`, `comesFromByJC_iff_real`,
    `IsRigidOnPartition`, `isRigidOnPartition_def`,
    `isRigidOnPartition_iff`, `isRigidOnPartition_iff_real`.
  - `comesFromByJC_iff_isRigidOnPartition`,
    `comesFromByJC_iff_ratio_eq`,
    `comesFromByJC_iff_ennreal_ratio_eq`,
    `tfae_comesFromByJC`, `comesFromByJC_trivialPartition`.
  - `jcCoarsestPartition`, `jcCoarsestPartition_def`,
    `mem_jcCoarsestPartition_iff`,
    `isPartition_jcCoarsestPartition`,
    `isCountableMeasurablePartition_jcCoarsestPartition`,
    `comesFromByJC_jcCoarsestPartition`,
    `jcCoarsestPartition_ne_trivialPartition_iff`,
    `jcCoarsestPartition_eq_trivialPartition_iff`,
    `isPartitionCoarser_jcCoarsestPartition`,
    `exists_nontrivial_comesFromByJC_iff`,
    `exists_isCountableMeasurablePartition_comesFromByJC_iff`.
  - `bayesBlindSpot`, `bayesBlindSpot_def`,
    `mem_bayesBlindSpot_iff`, `bayesBlindSpotFamily`,
    `bayesBlindSpotFamily_def`, `mem_bayesBlindSpotFamily_iff`,
    `bayesBlindSpotFamily_singleton`,
    `mem_bayesBlindSpot_iff_injective`,
    `mem_bayesBlindSpot_iff_injective_of_isProbabilityMeasure`,
    `mem_bayesBlindSpotFamily_iff_injective_of_isProbabilityMeasure`,
    `mem_bayesBlindSpotFamily_iff_injective`.
- **$\ell^1$ probability simplex, `PMF`, and discrete measure bridges**:
  - `l1ProbSimplex`, `l1ProbSimplex_def`,
    `mem_l1ProbSimplex_iff`, `isClosed_l1ProbSimplex`,
    `instCompleteSpaceL1ProbSimplex`,
    `instMeasurableSpaceL1ProbSimplex`,
    `instBorelSpaceL1ProbSimplex`.
  - `l1ProbSimplex.apply_nonneg`, `l1ProbSimplex.summable`,
    `l1ProbSimplex.tsum_eq_one`, `l1ProbSimplex.hasSum`,
    `l1ProbSimplex.apply_le_one`, `l1ProbSimplex.norm_val`,
    `l1ProbSimplex.summable_abs_sub`,
    `l1ProbSimplex.dist_eq_tsum`, `l1ProbSimplex.ext`,
    `l1ProbSimplex.continuous_apply`,
    `l1ProbSimplex.measurable_apply`,
    `l1ProbSimplex.mkOfHasSum`,
    `l1ProbSimplex.mkOfHasSum_apply`,
    `l1ProbSimplex.dirac`, `l1ProbSimplex.dirac_apply`,
    `l1ProbSimplex.dirac_apply_self`,
    `l1ProbSimplex.dirac_apply_of_ne`,
    `l1ProbSimplex.instNonempty`.
  - `l1ProbSimplexEquivPMF`, `l1ProbSimplexEquivPMF_apply`,
    `toReal_l1ProbSimplexEquivPMF_apply`,
    `l1ProbSimplexEquivPMF_symm_apply`, `pmfEquivMeasure`,
    `l1ProbSimplexEquivMeasure`,
    `measureReal_l1ProbSimplexEquivMeasure_singleton`,
    `l1ProbSimplexEquivMeasure_symm_apply`,
    `isStrictlyCoherent_l1ProbSimplexEquivMeasure_iff`.
  - `simplexBlindSpot`, `simplexBlindSpot_def`,
    `simplexBlindSpotFamily`, `simplexBlindSpotFamily_def`,
    `mem_simplexBlindSpotFamily_iff`,
    `simplexBlindSpotFamily_singleton`, `pmfBlindSpot`,
    `pmfBlindSpot_def`, `pmfBlindSpotFamily`,
    `pmfBlindSpotFamily_def`, `mem_pmfBlindSpotFamily_iff`,
    `pmfBlindSpotFamily_singleton`,
    `mem_simplexBlindSpot_iff_mem_bayesBlindSpot`,
    `mem_simplexBlindSpotFamily_iff_mem_bayesBlindSpotFamily`,
    `mem_simplexBlindSpot_iff_injective`,
    `mem_simplexBlindSpotFamily_iff_injective`,
    `mem_pmfBlindSpot_iff_mem_bayesBlindSpot`,
    `mem_pmfBlindSpot_iff_injective`,
    `mem_pmfBlindSpotFamily_iff_injective`,
    `preimage_l1ProbSimplexEquivPMF_pmfBlindSpot`,
    `preimage_l1ProbSimplexEquivPMF_pmfBlindSpotFamily`,
    `image_l1ProbSimplexEquivPMF_simplexBlindSpot`,
    `image_l1ProbSimplexEquivMeasure_simplexBlindSpot`,
    `image_val_l1ProbSimplexEquivMeasure_simplexBlindSpotFamily`,
    `image_l1ProbSimplexEquivMeasure_eq_preimage_bayesBlindSpot`,
    `image_l1ProbSimplexEquivMeasure_simplexBlindSpotFamily_eq_preimage`,
    `uniformFinTwoSimplex`,
    `mem_simplexBlindSpot_uniformFinTwoSimplex_iff`.

## Source correspondence

- **Strict coherence & Note 4** (`main.tex`, line 64 & lines 218–219): `IsStrictlyCoherent`,
  `isStrictlyCoherent_iff_singleton`, `isStrictlyCoherent_iff_singleton_real_pos`.
- **Discrete sigma-algebra & Notes 1, 3** (`main.tex`, lines 212, 216):
  `measurableSet_of_countable`, `measurableSpace_eq_top_of_countable`,
  `isCountableMeasurablePartition_iff_isPartition`.
- **Jeffrey conditioning formula (2.1)** (, `main.tex`, lines 64–67):
  `ComesFromByJC`, `comesFromByJC_iff_real`.
- **Rigidity condition (2.2)** (, `main.tex`, lines 70–73):
  `IsRigidOnPartition`, `isRigidOnPartition_iff_real`.
- **Theorem 2.1** (, `main.tex`, lines 69–79, equivalences `(2.1) ↔ (2.2) ↔ (2.3)`):
  `comesFromByJC_iff_isRigidOnPartition`, `comesFromByJC_iff_ratio_eq`,
  `comesFromByJC_iff_ennreal_ratio_eq`, `tfae_comesFromByJC`.
- **Trivial partition & total reassessment** (`main.tex`, lines 84–85):
  `trivialPartition`, `ne_trivialPartition_iff`, `comesFromByJC_trivialPartition`.
- **Theorem 2.2** (, `main.tex`, lines 89–94):
  `exists_nontrivial_comesFromByJC_iff`,
  `exists_isCountableMeasurablePartition_comesFromByJC_iff`.
- **Coarsest partition Remark & Note 5** (`main.tex`, line 96 & line 220):
  `IsPartitionCoarser`, `isPartitionCoarser_iff_sUnion`, `jcCoarsestPartition`,
  `comesFromByJC_jcCoarsestPartition`, `isPartitionCoarser_jcCoarsestPartition`.
- **Bayes blind spot & Corollary 2.3** (, `main.tex`, lines 58, 100–102, 108):
  `bayesBlindSpot`, `bayesBlindSpotFamily`, `mem_bayesBlindSpot_iff_injective`,
  `mem_bayesBlindSpot_iff_injective_of_isProbabilityMeasure`.
- **Sequential representation $S \subset \ell^1(X)$** (`main.tex`, lines 108, 123–125, 171):
  `l1ProbSimplex`, `l1ProbSimplexEquivPMF`, `l1ProbSimplexEquivMeasure`, `simplexBlindSpot`,
  `simplexBlindSpotFamily`, `pmfBlindSpot`, `pmfBlindSpotFamily`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2206_02068

open ProbabilityTheory

/-! ### 1. Strict Coherence and Partitions -/

section StrictCoherence

variable {X : Type*} [MeasurableSpace X]

/-- A probability measure `p` on a measurable space `X` is strictly coherent if `p A ≠ 0` for every
nonempty measurable set `A`. -/
def IsStrictlyCoherent (p : Measure X) : Prop :=
  IsProbabilityMeasure p ∧ ∀ A : Set X, MeasurableSet A → A.Nonempty → p A ≠ 0

/-- Unfolding equation for `IsStrictlyCoherent`. -/
theorem isStrictlyCoherent_def (p : Measure X) :
    IsStrictlyCoherent p =
      (IsProbabilityMeasure p ∧ ∀ A : Set X, MeasurableSet A → A.Nonempty → p A ≠ 0) :=
  rfl

@[simp, grind =]
theorem isStrictlyCoherent_iff {p : Measure X} :
    IsStrictlyCoherent p ↔
      IsProbabilityMeasure p ∧ ∀ A : Set X, MeasurableSet A → A.Nonempty → p A ≠ 0 :=
  Iff.rfl

/-- Every strictly coherent measure is a probability measure. -/
theorem IsStrictlyCoherent.isProbabilityMeasure {p : Measure X} (hp : IsStrictlyCoherent p) :
    IsProbabilityMeasure p :=
  hp.1

/-- A strictly coherent measure assigns nonzero measure to every nonempty measurable set. -/
theorem IsStrictlyCoherent.measure_ne_zero {p : Measure X} (hp : IsStrictlyCoherent p)
    {A : Set X} (hA : MeasurableSet A) (hne : A.Nonempty) : p A ≠ 0 :=
  hp.2 A hA hne

/-- A strictly coherent measure assigns positive `ℝ≥0∞`-measure to every nonempty measurable set. -/
theorem IsStrictlyCoherent.measure_pos {p : Measure X} (hp : IsStrictlyCoherent p)
    {A : Set X} (hA : MeasurableSet A) (hne : A.Nonempty) : 0 < p A :=
  pos_iff_ne_zero.mpr (hp.measure_ne_zero hA hne)

/-- A strictly coherent measure assigns positive real measure to every nonempty measurable set. -/
theorem IsStrictlyCoherent.measure_real_pos {p : Measure X} (hp : IsStrictlyCoherent p)
    {A : Set X} (hA : MeasurableSet A) (hne : A.Nonempty) : 0 < p.real A := by
  have : IsProbabilityMeasure p := hp.isProbabilityMeasure
  exact ENNReal.toReal_pos (hp.measure_ne_zero hA hne) (measure_ne_top p A)

end StrictCoherence

section DiscreteStrictCoherence

/-- On a countable measurable space with measurable singletons, every subset is measurable. -/
theorem measurableSet_of_countable {X : Type*} [Countable X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (A : Set X) : MeasurableSet A :=
  A.to_countable.measurableSet

/-- On a countable type, any measurable space structure in which singletons are measurable
coincides with the discrete sigma-algebra `⊤`. -/
theorem measurableSpace_eq_top_of_countable {X : Type*} [Countable X] [MeasurableSpace X]
    [MeasurableSingletonClass X] : (‹MeasurableSpace X› : MeasurableSpace X) = ⊤ := by
  ext A
  simp [measurableSet_of_countable A]

/-- On a measurable space with measurable singletons, strict coherence is equivalent to being a
probability measure whose singleton masses are all nonzero. -/
theorem isStrictlyCoherent_iff_singleton {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {p : Measure X} :
    IsStrictlyCoherent p ↔ IsProbabilityMeasure p ∧ ∀ x : X, p {x} ≠ 0 := by
  refine ⟨fun hp ↦ ⟨hp.1, fun x ↦ hp.2 {x} (measurableSet_singleton x) ⟨x, rfl⟩⟩, ?_⟩
  rintro ⟨hprob, hsing⟩
  refine ⟨hprob, fun A _ ⟨x, hx⟩ h0 ↦ hsing x ?_⟩
  exact measure_mono_null (Set.singleton_subset_iff.mpr hx) h0

/-- On a measurable space with measurable singletons, strict coherence is equivalent to being a
probability measure whose real singleton masses are all strictly positive. -/
theorem isStrictlyCoherent_iff_singleton_real_pos {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {p : Measure X} :
    IsStrictlyCoherent p ↔ IsProbabilityMeasure p ∧ ∀ x : X, 0 < p.real {x} := by
  rw [isStrictlyCoherent_iff_singleton]
  refine and_congr_right fun hprob ↦ forall_congr' fun x ↦ ?_
  rw [Measure.real_def, ENNReal.toReal_pos_iff]
  exact ⟨fun hx ↦ ⟨pos_iff_ne_zero.mpr hx, measure_lt_top p {x}⟩, fun hx ↦ hx.1.ne'⟩

end DiscreteStrictCoherence

section Partitions

/-- A collection `E` of subsets of `X` is a countable measurable partition if it partitions `X`, is
countable, and consists of measurable sets. -/
def IsCountableMeasurablePartition {X : Type*} [MeasurableSpace X] (E : Set (Set X)) : Prop :=
  Setoid.IsPartition E ∧ E.Countable ∧ ∀ B ∈ E, MeasurableSet B

/-- Unfolding equation for `IsCountableMeasurablePartition`. -/
theorem isCountableMeasurablePartition_def {X : Type*} [MeasurableSpace X] (E : Set (Set X)) :
    IsCountableMeasurablePartition E =
      (Setoid.IsPartition E ∧ E.Countable ∧ ∀ B ∈ E, MeasurableSet B) :=
  rfl

@[simp, grind =]
theorem isCountableMeasurablePartition_iff {X : Type*} [MeasurableSpace X] {E : Set (Set X)} :
    IsCountableMeasurablePartition E ↔
      Setoid.IsPartition E ∧ E.Countable ∧ ∀ B ∈ E, MeasurableSet B :=
  Iff.rfl

/-- Underlying `Setoid.IsPartition` of a countable measurable partition. -/
theorem IsCountableMeasurablePartition.isPartition {X : Type*} [MeasurableSpace X]
    {E : Set (Set X)} (hE : IsCountableMeasurablePartition E) : Setoid.IsPartition E :=
  hE.1

/-- Countability of a countable measurable partition. -/
theorem IsCountableMeasurablePartition.countable {X : Type*} [MeasurableSpace X]
    {E : Set (Set X)} (hE : IsCountableMeasurablePartition E) : E.Countable :=
  hE.2.1

/-- Measurability of every block of a countable measurable partition. -/
theorem IsCountableMeasurablePartition.measurableSet {X : Type*} [MeasurableSpace X]
    {E : Set (Set X)} (hE : IsCountableMeasurablePartition E) {B : Set X} (hB : B ∈ E) :
    MeasurableSet B :=
  hE.2.2 B hB

/-- On a countable measurable space with measurable singletons, every setoid partition is
automatically countable and measurable. -/
theorem isCountableMeasurablePartition_iff_isPartition {X : Type*} [Countable X]
    [MeasurableSpace X] [MeasurableSingletonClass X] {E : Set (Set X)} :
    IsCountableMeasurablePartition E ↔ Setoid.IsPartition E := by
  refine ⟨IsCountableMeasurablePartition.isPartition, fun hE ↦ ⟨hE, ?_, ?_⟩⟩
  · rw [← Set.countable_coe_iff]
    let rep : E → X := fun B ↦ (Setoid.nonempty_of_mem_partition hE B.2).some
    have hrep : Function.Injective rep := by
      intro B₁ B₂ hEq
      have hx₁ : rep B₁ ∈ B₁.1 := (Setoid.nonempty_of_mem_partition hE B₁.2).some_mem
      have hx₂ : rep B₁ ∈ B₂.1 := hEq ▸ (Setoid.nonempty_of_mem_partition hE B₂.2).some_mem
      exact Subtype.ext (Setoid.eq_of_mem_eqv_class hE.2 B₁.2 hx₁ B₂.2 hx₂)
    exact hrep.countable
  · exact fun B _ ↦ measurableSet_of_countable B

/-- The trivial partition `{{x} : x ∈ X}` of `X` into singleton blocks. -/
def trivialPartition (X : Type*) : Set (Set X) :=
  Set.range singleton

/-- Unfolding equation for `trivialPartition`. -/
theorem trivialPartition_def (X : Type*) : trivialPartition X = Set.range singleton :=
  rfl

@[simp, grind =]
theorem mem_trivialPartition_iff {X : Type*} {B : Set X} :
    B ∈ trivialPartition X ↔ ∃ x : X, {x} = B :=
  Set.mem_range

/-- The singleton family `trivialPartition X` forms a partition of `X`. -/
theorem isPartition_trivialPartition (X : Type*) : Setoid.IsPartition (trivialPartition X) := by
  refine ⟨?_, fun x ↦ ⟨{x}, ⟨⟨x, rfl⟩, rfl⟩, ?_⟩⟩
  · rintro ⟨x, hx⟩
    exact Set.singleton_ne_empty x hx
  · rintro B ⟨⟨y, rfl⟩, hxy⟩
    exact congrArg singleton hxy.symm

/-- On a countable measurable space with measurable singletons, `trivialPartition X` is a countable
measurable partition. -/
theorem isCountableMeasurablePartition_trivialPartition (X : Type*) [Countable X]
    [MeasurableSpace X] [MeasurableSingletonClass X] :
    IsCountableMeasurablePartition (trivialPartition X) :=
  isCountableMeasurablePartition_iff_isPartition.mpr (isPartition_trivialPartition X)

/-- A partition `E` of `X` is nontrivial (`E ≠ trivialPartition X`) if and only if some block of `E`
contains at least two distinct elements. -/
theorem ne_trivialPartition_iff {X : Type*} {E : Set (Set X)} (hE : Setoid.IsPartition E) :
    E ≠ trivialPartition X ↔ ∃ B ∈ E, ∃ x ∈ B, ∃ x' ∈ B, x ≠ x' := by
  constructor
  · intro hne
    by_contra! hall
    apply hne
    ext B
    constructor
    · intro hB
      obtain ⟨x, hx⟩ := Setoid.nonempty_of_mem_partition hE hB
      exact ⟨x, Set.ext fun y ↦ ⟨fun hy ↦ hy ▸ hx, fun hy ↦ hall B hB y hy x hx⟩⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨C, ⟨hCE, hxC⟩, _⟩ := hE.2 x
      have hCeq : C = {x} := by
        ext y
        exact ⟨fun hy ↦ hall C hCE y hy x hxC, fun hy ↦ hy.symm ▸ hxC⟩
      exact hCeq ▸ hCE
  · rintro ⟨B, hB, x, hx, x', hx', hxx'⟩ hEq
    rw [hEq, mem_trivialPartition_iff] at hB
    obtain ⟨y, rfl⟩ := hB
    exact hxx' (hx.trans hx'.symm)

/-- For collections `E` and `F` of subsets of `X`, `IsPartitionCoarser E F` states that `F` is
coarser than `E`: every block of `E` is contained in some block of `F`. -/
def IsPartitionCoarser {X : Type*} (E F : Set (Set X)) : Prop :=
  ∀ B ∈ E, ∃ C ∈ F, B ⊆ C

/-- Unfolding equation for `IsPartitionCoarser`. -/
theorem isPartitionCoarser_def {X : Type*} (E F : Set (Set X)) :
    IsPartitionCoarser E F = (∀ B ∈ E, ∃ C ∈ F, B ⊆ C) :=
  rfl

@[simp, grind =]
theorem isPartitionCoarser_iff {X : Type*} {E F : Set (Set X)} :
    IsPartitionCoarser E F ↔ ∀ B ∈ E, ∃ C ∈ F, B ⊆ C :=
  Iff.rfl

/-- Reflexivity of the coarseness preorder `IsPartitionCoarser`. -/
theorem IsPartitionCoarser.refl {X : Type*} (E : Set (Set X)) : IsPartitionCoarser E E :=
  fun B hB ↦ ⟨B, hB, Subset.rfl⟩

/-- Transitivity of the coarseness preorder `IsPartitionCoarser`. -/
theorem IsPartitionCoarser.trans {X : Type*} {E F G : Set (Set X)}
    (hEF : IsPartitionCoarser E F) (hFG : IsPartitionCoarser F G) : IsPartitionCoarser E G := by
  intro B hB
  obtain ⟨C, hCF, hBC⟩ := hEF B hB
  obtain ⟨D, hDG, hCD⟩ := hFG C hCF
  exact ⟨D, hDG, hBC.trans hCD⟩

/-- Between partitions `E` and `F` of `X`, `F` is coarser than `E` if and only if every block of `F`
is a union of blocks from `E`. -/
theorem isPartitionCoarser_iff_sUnion {X : Type*} {E F : Set (Set X)}
    (hE : Setoid.IsPartition E) (hF : Setoid.IsPartition F) :
    IsPartitionCoarser E F ↔ ∀ C ∈ F, ∃ S ⊆ E, C = ⋃₀ S := by
  constructor
  · intro hEF C hCF
    refine ⟨{B ∈ E | B ⊆ C}, fun B hB ↦ hB.1, Subset.antisymm ?_ ?_⟩
    · intro x hxC
      obtain ⟨B, ⟨hBE, hxB⟩, _⟩ := hE.2 x
      obtain ⟨C', hC'F, hBC'⟩ := hEF B hBE
      have hCC' : C = C' := Setoid.eq_of_mem_eqv_class hF.2 hCF hxC hC'F (hBC' hxB)
      exact Set.mem_sUnion.mpr ⟨B, ⟨hBE, hCC' ▸ hBC'⟩, hxB⟩
    · exact Set.sUnion_subset fun B hB ↦ hB.2
  · intro hUnion B hBE
    obtain ⟨x, hxB⟩ := Setoid.nonempty_of_mem_partition hE hBE
    obtain ⟨C, ⟨hCF, hxC⟩, _⟩ := hF.2 x
    obtain ⟨S, hSE, hCS⟩ := hUnion C hCF
    rw [hCS, Set.mem_sUnion] at hxC
    obtain ⟨B', hB'S, hxB'⟩ := hxC
    have hBB' : B = B' := Setoid.eq_of_mem_eqv_class hE.2 hBE hxB (hSE hB'S) hxB'
    refine ⟨C, hCF, ?_⟩
    rw [hCS, hBB']
    exact Set.subset_sUnion_of_mem hB'S

end Partitions

/-! ### 2. Jeffrey Conditioning and Section 2 Characterizations -/

section JeffreyConditioningGeneral

variable {X : Type*} [MeasurableSpace X]

/-- A measure `q` comes from `p` by Jeffrey conditioning on `E` if
`q A = ∑' B : E, q B.1 * cond p B.1 A` for every measurable set `A`. -/
def ComesFromByJC (p : Measure X) (E : Set (Set X)) (q : Measure X) : Prop :=
  ∀ A : Set X, MeasurableSet A → q A = ∑' B : E, q B.1 * cond p B.1 A

/-- Unfolding equation for `ComesFromByJC`. -/
theorem comesFromByJC_def (p : Measure X) (E : Set (Set X)) (q : Measure X) :
    ComesFromByJC p E q =
      (∀ A : Set X, MeasurableSet A → q A = ∑' B : E, q B.1 * cond p B.1 A) :=
  rfl

@[simp, grind =]
theorem comesFromByJC_iff {p : Measure X} {E : Set (Set X)} {q : Measure X} :
    ComesFromByJC p E q ↔
      ∀ A : Set X, MeasurableSet A → q A = ∑' B : E, q B.1 * cond p B.1 A :=
  Iff.rfl

/-- The Jeffrey rigidity condition on `E`: for every block `B ∈ E` with `0 < q B` and every
measurable set `A`, the conditional probabilities `cond q B A` and `cond p B A` agree. -/
def IsRigidOnPartition (p : Measure X) (E : Set (Set X)) (q : Measure X) : Prop :=
  ∀ B ∈ E, 0 < q B → ∀ A : Set X, MeasurableSet A → cond q B A = cond p B A

/-- Unfolding equation for `IsRigidOnPartition`. -/
theorem isRigidOnPartition_def (p : Measure X) (E : Set (Set X)) (q : Measure X) :
    IsRigidOnPartition p E q =
      (∀ B ∈ E, 0 < q B → ∀ A : Set X, MeasurableSet A → cond q B A = cond p B A) :=
  rfl

@[simp, grind =]
theorem isRigidOnPartition_iff {p : Measure X} {E : Set (Set X)} {q : Measure X} :
    IsRigidOnPartition p E q ↔
      ∀ B ∈ E, 0 < q B → ∀ A : Set X, MeasurableSet A → cond q B A = cond p B A :=
  Iff.rfl

private lemma cond_apply_le_one (μ : Measure X) (B A : Set X) : cond μ B A ≤ 1 := by
  refine (measure_mono (Set.subset_univ A)).trans ?_
  rcases eq_or_ne (μ B) 0 with h0 | h0
  · rw [cond_eq_zero.mpr (Or.inr h0)]; simp
  rcases eq_or_ne (μ B) ∞ with htop | htop
  · rw [cond_eq_zero.mpr (Or.inl htop)]; simp
  · have : IsProbabilityMeasure (cond μ B) := cond_isProbabilityMeasure_of_finite h0 htop
    simp [measure_univ]

private lemma cond_apply_ne_top (μ : Measure X) (B A : Set X) : cond μ B A ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (cond_apply_le_one μ B A)

/-- Real-valued conditional probability characterization of `IsRigidOnPartition`. -/
theorem isRigidOnPartition_iff_real {p : Measure X} {E : Set (Set X)} {q : Measure X} :
    IsRigidOnPartition p E q ↔
      ∀ B ∈ E, 0 < q B → ∀ A : Set X, MeasurableSet A →
        (cond q B).real A = (cond p B).real A := by
  refine forall₂_congr fun B _ ↦ imp_congr_right fun _ ↦ forall₂_congr fun A _ ↦ ?_
  simp only [Measure.real_def]
  exact (ENNReal.toReal_eq_toReal_iff' (cond_apply_ne_top q B A) (cond_apply_ne_top p B A)).symm

private lemma measure_eq_tsum_inter_of_isCountableMeasurablePartition (μ : Measure X)
    {E : Set (Set X)} (hE : IsCountableMeasurablePartition E) {A : Set X} (hA : MeasurableSet A) :
    μ A = ∑' B : E, μ (B.1 ∩ A) := by
  have : Countable E := hE.countable.to_subtype
  have hUnion : (⋃ B : E, B.1 ∩ A) = A := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Subtype.exists]
    refine ⟨fun ⟨_, _, _, hxA⟩ ↦ hxA, fun hxA ↦ ?_⟩
    obtain ⟨B, ⟨hBE, hxB⟩, _⟩ := hE.isPartition.2 x
    exact ⟨B, hBE, hxB, hxA⟩
  have hDisj : Pairwise fun B₁ B₂ : E ↦ Disjoint (B₁.1 ∩ A) (B₂.1 ∩ A) := by
    intro B₁ B₂ hne
    exact (hE.isPartition.pairwiseDisjoint B₁.2 B₂.2 (Subtype.coe_ne_coe.mpr hne)).mono
      Set.inter_subset_left Set.inter_subset_left
  calc
    μ A = μ (⋃ B : E, B.1 ∩ A) := by rw [hUnion]
    _ = ∑' B : E, μ (B.1 ∩ A) := measure_iUnion hDisj (fun B ↦ (hE.measurableSet B.2).inter hA)

/-- Real-valued total-probability characterization of `ComesFromByJC` for a probability measure `q`
on a countable measurable partition `E`. -/
theorem comesFromByJC_iff_real {p q : Measure X} {E : Set (Set X)} [IsProbabilityMeasure q]
    (hE : IsCountableMeasurablePartition E) :
    ComesFromByJC p E q ↔
      ∀ A : Set X, MeasurableSet A → q.real A = ∑' B : E, q.real B.1 * (cond p B.1).real A := by
  refine forall₂_congr fun A _ ↦ ?_
  have hsum_q : (∑' B : E, q B.1) = 1 := by
    have huniv := measure_eq_tsum_inter_of_isCountableMeasurablePartition q hE MeasurableSet.univ
    simpa [Set.inter_univ, measure_univ] using huniv.symm
  have hterm_le : (fun B : E ↦ q B.1 * cond p B.1 A) ≤ fun B : E ↦ q B.1 := fun B ↦
    mul_le_of_le_one_right (zero_le : 0 ≤ q B.1) (cond_apply_le_one p B.1 A)
  have htsum_ne_top : (∑' B : E, q B.1 * cond p B.1 A) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((tsum_le_tsum hterm_le).trans_eq hsum_q)
  have hterm_ne_top : ∀ B : E, q B.1 * cond p B.1 A ≠ ∞ := fun B ↦
    ENNReal.mul_ne_top (measure_ne_top q B.1) (cond_apply_ne_top p B.1 A)
  have htoReal :
      (∑' B : E, q B.1 * cond p B.1 A).toReal = ∑' B : E, q.real B.1 * (cond p B.1).real A := by
    rw [ENNReal.tsum_toReal_eq hterm_ne_top]
    exact tsum_congr fun B ↦ by simp [Measure.real_def, ENNReal.toReal_mul]
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top q A) htsum_ne_top, Measure.real_def, htoReal]

/-- On any measurable space and countable measurable partition `E`, a probability measure `q` comes
from `p` by Jeffrey conditioning on `E` if and only if `q` satisfies the rigidity condition
`IsRigidOnPartition p E q`. -/
theorem comesFromByJC_iff_isRigidOnPartition {p q : Measure X} {E : Set (Set X)}
    [IsProbabilityMeasure q] (hE : IsCountableMeasurablePartition E) :
    ComesFromByJC p E q ↔ IsRigidOnPartition p E q := by
  constructor
  · intro hJC B₀ hB₀ hqB₀ A hA
    have hB₀_meas : MeasurableSet B₀ := hE.measurableSet hB₀
    have happ := hJC (B₀ ∩ A) (hB₀_meas.inter hA)
    let b₀ : E := ⟨B₀, hB₀⟩
    have hsingle : (∑' B : E, q B.1 * cond p B.1 (B₀ ∩ A)) = q B₀ * cond p B₀ (B₀ ∩ A) := by
      refine tsum_eq_single b₀ fun B hne ↦ ?_
      have hdisj : Disjoint B.1 B₀ :=
        hE.isPartition.pairwiseDisjoint B.2 hB₀ (Subtype.coe_ne_coe.mpr hne)
      have hempty : B.1 ∩ (B₀ ∩ A) = ∅ := by
        rw [← Set.inter_assoc, hdisj.inter_eq, Set.empty_inter]
      rw [cond_apply (hE.measurableSet B.2), hempty, measure_empty, mul_zero, mul_zero]
    rw [hsingle, cond_inter_self hB₀_meas] at happ
    rw [cond_apply hB₀_meas, happ, ← mul_assoc,
      ENNReal.inv_mul_cancel hqB₀.ne' (measure_ne_top q B₀), one_mul]
  · intro hRigid A hA
    rw [measure_eq_tsum_inter_of_isCountableMeasurablePartition q hE hA]
    refine tsum_congr fun B ↦ ?_
    rcases eq_or_lt_of_le (zero_le : 0 ≤ q B.1) with hzero | hpos
    · have hinter : q (B.1 ∩ A) = 0 := measure_mono_null Set.inter_subset_left hzero.symm
      rw [hinter, ← hzero, zero_mul]
    · rw [← hRigid B.1 B.2 hpos A hA, mul_comm, cond_mul_eq_inter (hE.measurableSet B.2)]

end JeffreyConditioningGeneral

section JeffreyConditioningDiscrete

private lemma ratio_real_eq_iff_ennreal {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {p q : Measure X} (hp : IsStrictlyCoherent p) [IsProbabilityMeasure q] (x x' : X) :
    q.real {x} / p.real {x} = q.real {x'} / p.real {x'} ↔
      q {x} / p {x} = q {x'} / p {x'} := by
  have : IsProbabilityMeasure p := hp.isProbabilityMeasure
  have hpx₀ : p {x} ≠ 0 := hp.measure_ne_zero (measurableSet_singleton x) ⟨x, rfl⟩
  have hpx'₀ : p {x'} ≠ 0 := hp.measure_ne_zero (measurableSet_singleton x') ⟨x', rfl⟩
  have hdiv₁ : q {x} / p {x} ≠ ∞ := ENNReal.div_ne_top (measure_ne_top q {x}) hpx₀
  have hdiv₂ : q {x'} / p {x'} ≠ ∞ := ENNReal.div_ne_top (measure_ne_top q {x'}) hpx'₀
  rw [← ENNReal.toReal_eq_toReal_iff' hdiv₁ hdiv₂, ENNReal.toReal_div, ENNReal.toReal_div,
    Measure.real_def, Measure.real_def, Measure.real_def, Measure.real_def]

variable {X : Type*} [Countable X] [MeasurableSpace X] [MeasurableSingletonClass X]

private lemma measure_subset_eq_mul_of_singleton_eq {p q : Measure X} {B S : Set X} {c : ℝ≥0∞}
    (hSB : S ⊆ B) (hqp : ∀ x ∈ B, q {x} = c * p {x}) : q S = c * p S := by
  have hS : MeasurableSet S := measurableSet_of_countable S
  rw [← q.tsum_indicator_apply_singleton S hS, ← p.tsum_indicator_apply_singleton S hS,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun x ↦ ?_
  by_cases hxS : x ∈ S
  · simp [Set.indicator_of_mem hxS, hqp x (hSB hxS)]
  · simp [Set.indicator_of_notMem hxS]

/-- On a countable measurable space with measurable singletons, a probability measure `q` comes from
a strictly coherent prior `p` by Jeffrey conditioning on a partition `E` if and only if the
`ℝ≥0∞`-singleton ratios `q {x} / p {x}` are constant on each block of `E`. -/
theorem comesFromByJC_iff_ennreal_ratio_eq {p q : Measure X} {E : Set (Set X)}
    (hp : IsStrictlyCoherent p) [IsProbabilityMeasure q] (hE : Setoid.IsPartition E) :
    ComesFromByJC p E q ↔
      ∀ B ∈ E, ∀ x ∈ B, ∀ x' ∈ B, q {x} / p {x} = q {x'} / p {x'} := by
  have : IsProbabilityMeasure p := hp.isProbabilityMeasure
  have hE_cm : IsCountableMeasurablePartition E :=
    isCountableMeasurablePartition_iff_isPartition.mpr hE
  rw [comesFromByJC_iff_isRigidOnPartition hE_cm]
  constructor
  · intro hRigid B hB x hx x' hx'
    rcases eq_or_lt_of_le (zero_le : 0 ≤ q B) with hq0 | hqpos
    · have hqx : q {x} = 0 :=
        measure_mono_null (Set.singleton_subset_iff.mpr hx) hq0.symm
      have hqx' : q {x'} = 0 :=
        measure_mono_null (Set.singleton_subset_iff.mpr hx') hq0.symm
      simp [hqx, hqx']
    · have hcond_eq : ∀ y ∈ B, q {y} / p {y} = q B / p B := by
        intro y hy
        have hcy := hRigid B hB hqpos {y} (measurableSet_singleton y)
        have hBy : B ∩ {y} = {y} := Set.inter_eq_self_of_subset_right
          (Set.singleton_subset_iff.mpr hy)
        rw [cond_apply (hE_cm.measurableSet hB), cond_apply (hE_cm.measurableSet hB), hBy] at hcy
        have hpy₀ : p {y} ≠ 0 := hp.measure_ne_zero (measurableSet_singleton y) ⟨y, rfl⟩
        have hmul : q {y} = q B * ((p B)⁻¹ * p {y}) := by
          have h := congrArg (q B * ·) hcy
          rwa [← mul_assoc, ENNReal.mul_inv_cancel hqpos.ne' (measure_ne_top q B), one_mul] at h
        calc
          q {y} / p {y} = (q B * (p B)⁻¹) * (p {y} * (p {y})⁻¹) := by
            rw [hmul, ENNReal.div_eq_inv_mul]; ring
          _ = q B / p B := by
            rw [ENNReal.mul_inv_cancel hpy₀ (measure_ne_top p {y}), mul_one,
              ENNReal.div_eq_inv_mul, mul_comm]
      rw [hcond_eq x hx, hcond_eq x' hx']
  · intro hRatio B hB hqpos A _
    obtain ⟨x₀, hx₀⟩ := Setoid.nonempty_of_mem_partition hE hB
    let c : ℝ≥0∞ := q {x₀} / p {x₀}
    have hpx₀ : p {x₀} ≠ 0 := hp.measure_ne_zero (measurableSet_singleton x₀) ⟨x₀, rfl⟩
    have hc_ne_top : c ≠ ∞ := ENNReal.div_ne_top (measure_ne_top q {x₀}) hpx₀
    have hqp : ∀ x ∈ B, q {x} = c * p {x} := by
      intro x hx
      have hpx : p {x} ≠ 0 := hp.measure_ne_zero (measurableSet_singleton x) ⟨x, rfl⟩
      calc
        q {x} = (q {x} / p {x}) * p {x} :=
          (ENNReal.div_mul_cancel hpx (measure_ne_top p {x})).symm
        _ = c * p {x} := by rw [hRatio B hB x hx x₀ hx₀]
    have hqB : q B = c * p B :=
      measure_subset_eq_mul_of_singleton_eq Subset.rfl hqp
    have hqBA : q (B ∩ A) = c * p (B ∩ A) :=
      measure_subset_eq_mul_of_singleton_eq Set.inter_subset_left hqp
    have hc_ne_zero : c ≠ 0 := fun hc0 ↦ hqpos.ne' (by simp [hqB, hc0])
    rw [cond_apply (hE_cm.measurableSet hB), cond_apply (hE_cm.measurableSet hB), hqB, hqBA,
      ENNReal.mul_inv (Or.inl hc_ne_zero) (Or.inl hc_ne_top)]
    calc
      (c⁻¹ * (p B)⁻¹) * (c * p (B ∩ A)) = (c⁻¹ * c) * ((p B)⁻¹ * p (B ∩ A)) := by ring
      _ = (p B)⁻¹ * p (B ∩ A) := by rw [ENNReal.inv_mul_cancel hc_ne_zero hc_ne_top, one_mul]

/-- On a countable measurable space with measurable singletons, a probability measure `q` comes from
a strictly coherent prior `p` by Jeffrey conditioning on a partition `E` if and only if the real
singleton ratios `q.real {x} / p.real {x}` are constant on each block of `E`. -/
theorem comesFromByJC_iff_ratio_eq {p q : Measure X} {E : Set (Set X)}
    (hp : IsStrictlyCoherent p) [IsProbabilityMeasure q] (hE : Setoid.IsPartition E) :
    ComesFromByJC p E q ↔
      ∀ B ∈ E, ∀ x ∈ B, ∀ x' ∈ B, q.real {x} / p.real {x} = q.real {x'} / p.real {x'} := by
  rw [comesFromByJC_iff_ennreal_ratio_eq hp hE]
  refine forall₂_congr fun B _ ↦ forall₂_congr fun x _ ↦ forall₂_congr fun x' _ ↦ ?_
  exact (ratio_real_eq_iff_ennreal hp x x').symm

/-- Three-way equivalence between the total-probability formula, conditional rigidity, and constant
blockwise singleton probability ratios for Jeffrey conditioning on a countable discrete space. -/
theorem tfae_comesFromByJC {p q : Measure X} {E : Set (Set X)}
    (hp : IsStrictlyCoherent p) [IsProbabilityMeasure q] (hE : Setoid.IsPartition E) :
    List.TFAE
      [ComesFromByJC p E q,
       IsRigidOnPartition p E q,
       ∀ B ∈ E, ∀ x ∈ B, ∀ x' ∈ B, q.real {x} / p.real {x} = q.real {x'} / p.real {x'}] := by
  tfae_have 1 ↔ 2 :=
    comesFromByJC_iff_isRigidOnPartition (isCountableMeasurablePartition_iff_isPartition.mpr hE)
  tfae_have 1 ↔ 3 := comesFromByJC_iff_ratio_eq hp hE
  tfae_finish

/-- On a countable measurable space with measurable singletons, every probability measure `q` comes
from any strictly coherent prior `p` by Jeffrey conditioning on `trivialPartition X` (total
reassessment). -/
theorem comesFromByJC_trivialPartition {p q : Measure X} (hp : IsStrictlyCoherent p)
    [IsProbabilityMeasure q] : ComesFromByJC p (trivialPartition X) q := by
  rw [comesFromByJC_iff_ratio_eq hp (isPartition_trivialPartition X)]
  rintro B ⟨y, rfl⟩ x rfl x' rfl
  rfl

end JeffreyConditioningDiscrete

/-! ### 3. Coarsest Partition, Nontrivial Accessibility, and the Bayes Blind Spot -/

section CoarsestPartitionAndBlindSpot

/-- The partition of `X` into level sets (fibers over the range) of the singleton ratio map
`fun x ↦ q.real {x} / p.real {x}`. -/
def jcCoarsestPartition {X : Type*} [MeasurableSpace X] (p q : Measure X) : Set (Set X) :=
  (fun r : ℝ ↦ {x : X | q.real {x} / p.real {x} = r}) ''
    Set.range (fun x : X ↦ q.real {x} / p.real {x})

/-- Unfolding equation for `jcCoarsestPartition`. -/
theorem jcCoarsestPartition_def {X : Type*} [MeasurableSpace X] (p q : Measure X) :
    jcCoarsestPartition p q =
      (fun r : ℝ ↦ {x : X | q.real {x} / p.real {x} = r}) ''
        Set.range (fun x : X ↦ q.real {x} / p.real {x}) :=
  rfl

@[simp, grind =]
theorem mem_jcCoarsestPartition_iff {X : Type*} [MeasurableSpace X] {p q : Measure X}
    {B : Set X} :
    B ∈ jcCoarsestPartition p q ↔
      ∃ x₀ : X, {x : X | q.real {x} / p.real {x} = q.real {x₀} / p.real {x₀}} = B := by
  simp [jcCoarsestPartition]

private lemma jcCoarsestPartition_eq_classes_ker {X : Type*} [MeasurableSpace X]
    (p q : Measure X) :
    jcCoarsestPartition p q =
      (Setoid.ker (fun x : X ↦ q.real {x} / p.real {x})).classes := by
  ext B
  simp only [mem_jcCoarsestPartition_iff, Setoid.classes, Setoid.ker_def, Set.mem_ofPred_eq]
  exact exists_congr fun x₀ ↦ eq_comm

/-- The ratio-fiber family `jcCoarsestPartition p q` forms a partition of `X`. -/
theorem isPartition_jcCoarsestPartition {X : Type*} [MeasurableSpace X] (p q : Measure X) :
    Setoid.IsPartition (jcCoarsestPartition p q) := by
  rw [jcCoarsestPartition_eq_classes_ker]
  exact Setoid.isPartition_classes _

/-- On a countable measurable space with measurable singletons, `jcCoarsestPartition p q` is a
countable measurable partition. -/
theorem isCountableMeasurablePartition_jcCoarsestPartition {X : Type*} [Countable X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (p q : Measure X) :
    IsCountableMeasurablePartition (jcCoarsestPartition p q) :=
  isCountableMeasurablePartition_iff_isPartition.mpr (isPartition_jcCoarsestPartition p q)

/-- On a countable measurable space with measurable singletons, any probability measure `q` comes
from any strictly coherent prior `p` by Jeffrey conditioning on `jcCoarsestPartition p q`. -/
theorem comesFromByJC_jcCoarsestPartition {X : Type*} [Countable X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {p q : Measure X} (hp : IsStrictlyCoherent p)
    [IsProbabilityMeasure q] :
    ComesFromByJC p (jcCoarsestPartition p q) q := by
  rw [comesFromByJC_iff_ratio_eq hp (isPartition_jcCoarsestPartition p q)]
  intro B hB x hx x' hx'
  rw [mem_jcCoarsestPartition_iff] at hB
  obtain ⟨x₀, rfl⟩ := hB
  exact hx.trans hx'.symm

/-- The ratio-fiber partition `jcCoarsestPartition p q` is nontrivial if and only if two distinct
points share the same real singleton ratio `q.real {x} / p.real {x}`. -/
theorem jcCoarsestPartition_ne_trivialPartition_iff {X : Type*} [MeasurableSpace X]
    {p q : Measure X} :
    jcCoarsestPartition p q ≠ trivialPartition X ↔
      ∃ x x' : X, x ≠ x' ∧ q.real {x} / p.real {x} = q.real {x'} / p.real {x'} := by
  rw [ne_trivialPartition_iff (isPartition_jcCoarsestPartition p q)]
  constructor
  · rintro ⟨B, hB, x, hx, x', hx', hne⟩
    rw [mem_jcCoarsestPartition_iff] at hB
    obtain ⟨x₀, rfl⟩ := hB
    exact ⟨x, x', hne, hx.trans hx'.symm⟩
  · rintro ⟨x, x', hne, hEq⟩
    exact ⟨{y | q.real {y} / p.real {y} = q.real {x} / p.real {x}},
      mem_jcCoarsestPartition_iff.mpr ⟨x, rfl⟩, x, rfl, x', hEq.symm, hne⟩

/-- The ratio-fiber partition `jcCoarsestPartition p q` equals `trivialPartition X` if and only if
the singleton ratio map `fun x ↦ q.real {x} / p.real {x}` is injective. -/
theorem jcCoarsestPartition_eq_trivialPartition_iff {X : Type*} [MeasurableSpace X]
    {p q : Measure X} :
    jcCoarsestPartition p q = trivialPartition X ↔
      Function.Injective (fun x : X ↦ q.real {x} / p.real {x}) := by
  rw [← not_iff_not, ← ne_eq, jcCoarsestPartition_ne_trivialPartition_iff, Function.Injective]
  push Not
  exact ⟨fun ⟨x, x', hne, hEq⟩ ↦ ⟨x, x', hEq, hne⟩, fun ⟨x, x', hEq, hne⟩ ↦ ⟨x, x', hne, hEq⟩⟩

/-- Among all partitions `E` of a countable discrete space on which `q` comes from a strictly
coherent prior `p` by Jeffrey conditioning, `jcCoarsestPartition p q` is the coarsest. -/
theorem isPartitionCoarser_jcCoarsestPartition {X : Type*} [Countable X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {p q : Measure X} (hp : IsStrictlyCoherent p)
    [IsProbabilityMeasure q] {E : Set (Set X)} (hE : Setoid.IsPartition E)
    (hJC : ComesFromByJC p E q) :
    IsPartitionCoarser E (jcCoarsestPartition p q) := by
  have hRatio := (comesFromByJC_iff_ratio_eq hp hE).mp hJC
  intro B hBE
  obtain ⟨x₀, hx₀⟩ := Setoid.nonempty_of_mem_partition hE hBE
  refine ⟨{x | q.real {x} / p.real {x} = q.real {x₀} / p.real {x₀}},
    mem_jcCoarsestPartition_iff.mpr ⟨x₀, rfl⟩, ?_⟩
  exact fun x hx ↦ hRatio B hBE x hx x₀ hx₀

/-- On a countable measurable space with measurable singletons, a probability measure `q` comes from
a strictly coherent prior `p` by Jeffrey conditioning on some nontrivial partition if and only if
two distinct elements have equal singleton probability ratios. -/
theorem exists_nontrivial_comesFromByJC_iff {X : Type*} [Countable X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {p q : Measure X} (hp : IsStrictlyCoherent p)
    [IsProbabilityMeasure q] :
    (∃ E : Set (Set X), Setoid.IsPartition E ∧ E ≠ trivialPartition X ∧ ComesFromByJC p E q) ↔
      ∃ x x' : X, x ≠ x' ∧ q.real {x} / p.real {x} = q.real {x'} / p.real {x'} := by
  constructor
  · rintro ⟨E, hE, hne, hJC⟩
    obtain ⟨B, hBE, x, hx, x', hx', hxx'⟩ := (ne_trivialPartition_iff hE).mp hne
    exact ⟨x, x', hxx', (comesFromByJC_iff_ratio_eq hp hE).mp hJC B hBE x hx x' hx'⟩
  · intro hex
    refine ⟨jcCoarsestPartition p q, isPartition_jcCoarsestPartition p q,
      jcCoarsestPartition_ne_trivialPartition_iff.mpr hex,
      comesFromByJC_jcCoarsestPartition hp⟩

/-- Countable-measurable-partition formulation of nontrivial Jeffrey accessibility on a countable
measurable space with measurable singletons. -/
theorem exists_isCountableMeasurablePartition_comesFromByJC_iff {X : Type*} [Countable X]
    [MeasurableSpace X] [MeasurableSingletonClass X] {p q : Measure X}
    (hp : IsStrictlyCoherent p) [IsProbabilityMeasure q] :
    (∃ E : Set (Set X),
        IsCountableMeasurablePartition E ∧ E ≠ trivialPartition X ∧ ComesFromByJC p E q) ↔
      ∃ x x' : X, x ≠ x' ∧ q.real {x} / p.real {x} = q.real {x'} / p.real {x'} := by
  simp_rw [isCountableMeasurablePartition_iff_isPartition]
  exact exists_nontrivial_comesFromByJC_iff hp

/-- The Bayes blind spot `bayesBlindSpot p` of a prior measure `p`: the set of all probability
measures `q` that do not come from `p` by Jeffrey conditioning on any nontrivial countable
measurable partition of `X`. -/
def bayesBlindSpot {X : Type*} [MeasurableSpace X] (p : Measure X) : Set (Measure X) :=
  {q | IsProbabilityMeasure q ∧
    ¬ ∃ E : Set (Set X),
      IsCountableMeasurablePartition E ∧ E ≠ trivialPartition X ∧ ComesFromByJC p E q}

/-- Unfolding equation for `bayesBlindSpot`. -/
theorem bayesBlindSpot_def {X : Type*} [MeasurableSpace X] (p : Measure X) :
    bayesBlindSpot p =
      {q | IsProbabilityMeasure q ∧
        ¬ ∃ E : Set (Set X),
          IsCountableMeasurablePartition E ∧ E ≠ trivialPartition X ∧ ComesFromByJC p E q} :=
  rfl

@[simp, grind =]
theorem mem_bayesBlindSpot_iff {X : Type*} [MeasurableSpace X] {p q : Measure X} :
    q ∈ bayesBlindSpot p ↔
      IsProbabilityMeasure q ∧
        ¬ ∃ E : Set (Set X),
          IsCountableMeasurablePartition E ∧ E ≠ trivialPartition X ∧ ComesFromByJC p E q :=
  Iff.rfl

/-- The joint Bayes blind spot `bayesBlindSpotFamily P` of a family `P` of priors, defined as the
intersection `⋂ p ∈ P, bayesBlindSpot p`. -/
def bayesBlindSpotFamily {X : Type*} [MeasurableSpace X] (P : Set (Measure X)) : Set (Measure X) :=
  ⋂ p ∈ P, bayesBlindSpot p

/-- Unfolding equation for `bayesBlindSpotFamily`. -/
theorem bayesBlindSpotFamily_def {X : Type*} [MeasurableSpace X] (P : Set (Measure X)) :
    bayesBlindSpotFamily P = ⋂ p ∈ P, bayesBlindSpot p :=
  rfl

@[simp, grind =]
theorem mem_bayesBlindSpotFamily_iff {X : Type*} [MeasurableSpace X] {P : Set (Measure X)}
    {q : Measure X} :
    q ∈ bayesBlindSpotFamily P ↔ ∀ p ∈ P, q ∈ bayesBlindSpot p :=
  Set.mem_iInter₂

@[simp]
theorem bayesBlindSpotFamily_singleton {X : Type*} [MeasurableSpace X] (p : Measure X) :
    bayesBlindSpotFamily {p} = bayesBlindSpot p := by
  simp [bayesBlindSpotFamily]

/-- On a countable measurable space with measurable singletons, a measure `q` belongs to the Bayes
blind spot of a strictly coherent prior `p` if and only if `q` is a probability measure and the
singleton ratio map `fun x ↦ q.real {x} / p.real {x}` is injective. -/
theorem mem_bayesBlindSpot_iff_injective {X : Type*} [Countable X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {p q : Measure X} (hp : IsStrictlyCoherent p) :
    q ∈ bayesBlindSpot p ↔
      IsProbabilityMeasure q ∧ Function.Injective (fun x : X ↦ q.real {x} / p.real {x}) := by
  rw [mem_bayesBlindSpot_iff]
  refine and_congr_right fun hq ↦ ?_
  rw [exists_isCountableMeasurablePartition_comesFromByJC_iff hp]
  constructor
  · intro hnot x x' hEq
    by_contra hne
    exact hnot ⟨x, x', hne, hEq⟩
  · rintro hinj ⟨x, x', hne, hEq⟩
    exact hne (hinj hEq)

/-- On a countable measurable space with measurable singletons, a probability measure `q` belongs to
the Bayes blind spot of a strictly coherent prior `p` if and only if the singleton ratio map
`fun x ↦ q.real {x} / p.real {x}` is injective. -/
theorem mem_bayesBlindSpot_iff_injective_of_isProbabilityMeasure {X : Type*} [Countable X]
    [MeasurableSpace X] [MeasurableSingletonClass X] {p q : Measure X}
    (hp : IsStrictlyCoherent p) [IsProbabilityMeasure q] :
    q ∈ bayesBlindSpot p ↔ Function.Injective (fun x : X ↦ q.real {x} / p.real {x}) := by
  simpa [‹IsProbabilityMeasure q›] using mem_bayesBlindSpot_iff_injective (q := q) hp

/-- On a countable measurable space with measurable singletons, a probability measure `q` belongs to
`bayesBlindSpotFamily P` for a family `P` of strictly coherent priors if and only if for every
`p ∈ P`, `fun x ↦ q.real {x} / p.real {x}` is injective. -/
theorem mem_bayesBlindSpotFamily_iff_injective_of_isProbabilityMeasure {X : Type*} [Countable X]
    [MeasurableSpace X] [MeasurableSingletonClass X] {P : Set (Measure X)} {q : Measure X}
    (hP : ∀ p ∈ P, IsStrictlyCoherent p) [IsProbabilityMeasure q] :
    q ∈ bayesBlindSpotFamily P ↔
      ∀ p ∈ P, Function.Injective (fun x : X ↦ q.real {x} / p.real {x}) := by
  rw [mem_bayesBlindSpotFamily_iff]
  exact forall₂_congr fun p hpP ↦
    mem_bayesBlindSpot_iff_injective_of_isProbabilityMeasure (hP p hpP)

/-- On a countable measurable space with measurable singletons, for a nonempty family `P` of
strictly coherent priors, a measure `q` belongs to `bayesBlindSpotFamily P` if and only if `q` is a
probability measure and `fun x ↦ q.real {x} / p.real {x}` is injective for every `p ∈ P`. -/
theorem mem_bayesBlindSpotFamily_iff_injective {X : Type*} [Countable X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {P : Set (Measure X)} {q : Measure X}
    (hPne : P.Nonempty) (hP : ∀ p ∈ P, IsStrictlyCoherent p) :
    q ∈ bayesBlindSpotFamily P ↔
      IsProbabilityMeasure q ∧
        ∀ p ∈ P, Function.Injective (fun x : X ↦ q.real {x} / p.real {x}) := by
  obtain ⟨p₀, hp₀⟩ := hPne
  rw [mem_bayesBlindSpotFamily_iff]
  constructor
  · intro hall
    have hq0 := (mem_bayesBlindSpot_iff_injective (hP p₀ hp₀)).mp (hall p₀ hp₀)
    have : IsProbabilityMeasure q := hq0.1
    exact ⟨hq0.1, fun p hpP ↦
      (mem_bayesBlindSpot_iff_injective_of_isProbabilityMeasure (hP p hpP)).mp (hall p hpP)⟩
  · rintro ⟨hq, hinj⟩ p hpP
    exact (mem_bayesBlindSpot_iff_injective_of_isProbabilityMeasure (hP p hpP)).mpr (hinj p hpP)

end CoarsestPartitionAndBlindSpot

/-! ### 4. The $\ell^1$ Probability Simplex `l1ProbSimplex X` -/

section L1ProbSimplex

/-- The $\ell^1$ probability simplex on `X`: the subset of `lp (fun _ : X ↦ ℝ) 1` consisting of
nonnegative sequences summing to `1`. -/
def l1ProbSimplex (X : Type*) : Set (lp (fun _ : X ↦ ℝ) 1) :=
  {s | (∀ x, 0 ≤ s x) ∧ ∑' x, s x = 1}

/-- Unfolding equation for `l1ProbSimplex`. -/
theorem l1ProbSimplex_def (X : Type*) :
    l1ProbSimplex X = {s : lp (fun _ : X ↦ ℝ) 1 | (∀ x, 0 ≤ s x) ∧ ∑' x, s x = 1} :=
  rfl

@[simp, grind =]
theorem mem_l1ProbSimplex_iff {X : Type*} {s : lp (fun _ : X ↦ ℝ) 1} :
    s ∈ l1ProbSimplex X ↔ (∀ x, 0 ≤ s x) ∧ ∑' x, s x = 1 :=
  Iff.rfl

/-- The $\ell^1$ probability simplex `l1ProbSimplex X` is a closed subset of
`lp (fun _ : X ↦ ℝ) 1`. -/
theorem isClosed_l1ProbSimplex (X : Type*) : IsClosed (l1ProbSimplex X) := by
  have h_eq : l1ProbSimplex X =
      (⋂ x : X, (lp.evalCLM ℝ (fun _ : X ↦ ℝ) 1 x) ⁻¹' Set.Ici 0) ∩
        (lp.tsumCLM ℝ X ℝ) ⁻¹' {1} := by
    ext s
    simp only [l1ProbSimplex, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage,
      Set.mem_Ici, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    rfl
  rw [h_eq]
  refine IsClosed.inter ?_ (isClosed_singleton.preimage (lp.tsumCLM ℝ X ℝ).continuous)
  exact isClosed_iInter fun x ↦ isClosed_Ici.preimage (lp.evalCLM ℝ (fun _ : X ↦ ℝ) 1 x).continuous

/-- As a closed subset of the complete metric space `lp (fun _ : X ↦ ℝ) 1`, the subtype
`l1ProbSimplex X` is a complete metric space. -/
instance instCompleteSpaceL1ProbSimplex (X : Type*) : CompleteSpace (l1ProbSimplex X) :=
  (isClosed_l1ProbSimplex X).completeSpace_coe

/-- Canonical Borel measurable space on `l1ProbSimplex X` induced by the $\ell^1$ norm topology. -/
instance instMeasurableSpaceL1ProbSimplex (X : Type*) : MeasurableSpace (l1ProbSimplex X) :=
  borel (l1ProbSimplex X)

/-- The measurable space on `l1ProbSimplex X` is the Borel sigma-algebra of its $\ell^1$ metric
topology. -/
instance instBorelSpaceL1ProbSimplex (X : Type*) : BorelSpace (l1ProbSimplex X) :=
  ⟨rfl⟩

namespace l1ProbSimplex

variable {X : Type*}

/-- Every coordinate of `s : l1ProbSimplex X` is nonnegative. -/
theorem apply_nonneg (s : l1ProbSimplex X) (x : X) : 0 ≤ (s : lp (fun _ : X ↦ ℝ) 1) x :=
  s.2.1 x

/-- Every element of `l1ProbSimplex X` is summable. -/
theorem summable (s : l1ProbSimplex X) : Summable (fun x ↦ (s : lp (fun _ : X ↦ ℝ) 1) x) :=
  (lp.memℓp (s : lp (fun _ : X ↦ ℝ) 1)).summable_of_one

@[simp]
theorem tsum_eq_one (s : l1ProbSimplex X) : (∑' x, (s : lp (fun _ : X ↦ ℝ) 1) x) = 1 :=
  s.2.2

/-- Every element of `l1ProbSimplex X` has unconditional sum `1`. -/
theorem hasSum (s : l1ProbSimplex X) : HasSum (fun x ↦ (s : lp (fun _ : X ↦ ℝ) 1) x) 1 :=
  tsum_eq_one s ▸ (summable s).hasSum

/-- Every coordinate of `s : l1ProbSimplex X` is at most `1`. -/
theorem apply_le_one (s : l1ProbSimplex X) (x : X) : (s : lp (fun _ : X ↦ ℝ) 1) x ≤ 1 :=
  (summable s).le_tsum x (fun y _ ↦ apply_nonneg s y) |>.trans_eq (tsum_eq_one s)

@[simp]
theorem norm_val (s : l1ProbSimplex X) : ‖(s : lp (fun _ : X ↦ ℝ) 1)‖ = 1 := by
  have hp : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by simp
  rw [lp.norm_eq_tsum_rpow hp (s : lp (fun _ : X ↦ ℝ) 1)]
  simp only [ENNReal.toReal_one, Real.rpow_one, div_self one_ne_zero]
  have hcongr : (∑' x, ‖(s : lp (fun _ : X ↦ ℝ) 1) x‖) = ∑' x, (s : lp (fun _ : X ↦ ℝ) 1) x :=
    tsum_congr fun x ↦ Real.norm_of_nonneg (apply_nonneg s x)
  rw [hcongr, tsum_eq_one]

/-- For `s, t : l1ProbSimplex X`, the coordinatewise absolute differences `|s x - t x|` are
summable. -/
theorem summable_abs_sub (s t : l1ProbSimplex X) :
    Summable (fun x ↦ |(s : lp (fun _ : X ↦ ℝ) 1) x - (t : lp (fun _ : X ↦ ℝ) 1) x|) := by
  have hp : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by simp
  have h := (lp.memℓp ((s : lp (fun _ : X ↦ ℝ) 1) - (t : lp (fun _ : X ↦ ℝ) 1))).summable hp
  simpa [Real.norm_eq_abs] using h

/-- The metric distance on `l1ProbSimplex X` equals the $\ell^1$ series `∑' x, |s x - t x|`. -/
theorem dist_eq_tsum (s t : l1ProbSimplex X) :
    dist s t = ∑' x, |(s : lp (fun _ : X ↦ ℝ) 1) x - (t : lp (fun _ : X ↦ ℝ) 1) x| := by
  have hp : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by simp
  change dist (s : lp (fun _ : X ↦ ℝ) 1) (t : lp (fun _ : X ↦ ℝ) 1) = _
  rw [dist_eq_norm, lp.norm_eq_tsum_rpow hp]
  simp [Real.norm_eq_abs]

@[ext]
theorem ext {s t : l1ProbSimplex X}
    (h : ∀ x, (s : lp (fun _ : X ↦ ℝ) 1) x = (t : lp (fun _ : X ↦ ℝ) 1) x) : s = t :=
  Subtype.ext (lp.ext (funext h))

/-- Coordinate evaluation `s ↦ s x` on `l1ProbSimplex X` is continuous. -/
theorem continuous_apply (x : X) :
    Continuous (fun s : l1ProbSimplex X ↦ (s : lp (fun _ : X ↦ ℝ) 1) x) :=
  (lp.evalCLM ℝ (fun _ : X ↦ ℝ) 1 x).continuous.comp continuous_subtype_val

/-- Coordinate evaluation `s ↦ s x` on `l1ProbSimplex X` is Borel-measurable. -/
theorem measurable_apply (x : X) :
    Measurable (fun s : l1ProbSimplex X ↦ (s : lp (fun _ : X ↦ ℝ) 1) x) :=
  (continuous_apply x).measurable

/-- Construct an element of `l1ProbSimplex X` from a nonnegative function `f : X → ℝ` satisfying
`HasSum f 1`. -/
def mkOfHasSum (f : X → ℝ) (hf_nn : ∀ x, 0 ≤ f x) (hf_sum : HasSum f 1) : l1ProbSimplex X :=
  ⟨⟨f, memℓp_gen (by
      have hcongr : (fun x ↦ ‖f x‖ ^ (1 : ℝ≥0∞).toReal) = f := by
        ext x
        simp [Real.norm_of_nonneg (hf_nn x)]
      rw [hcongr]
      exact hf_sum.summable)⟩,
    hf_nn, hf_sum.tsum_eq⟩

@[simp]
theorem mkOfHasSum_apply (f : X → ℝ) (hf_nn : ∀ x, 0 ≤ f x) (hf_sum : HasSum f 1) (x : X) :
    ((mkOfHasSum f hf_nn hf_sum : l1ProbSimplex X) : lp (fun _ : X ↦ ℝ) 1) x = f x :=
  rfl

/-- The point-mass distribution in `l1ProbSimplex X` concentrated at `x`. -/
def dirac (x : X) : l1ProbSimplex X := by
  classical
  exact mkOfHasSum (fun y ↦ if y = x then 1 else 0)
    (fun y ↦ by split_ifs <;> norm_num)
    (hasSum_ite_eq x (1 : ℝ))

@[simp]
theorem dirac_apply [DecidableEq X] (x y : X) :
    ((dirac x : l1ProbSimplex X) : lp (fun _ : X ↦ ℝ) 1) y = if y = x then 1 else 0 := by
  simp only [dirac, mkOfHasSum_apply]
  split_ifs <;> rfl

@[simp]
theorem dirac_apply_self (x : X) :
    ((dirac x : l1ProbSimplex X) : lp (fun _ : X ↦ ℝ) 1) x = 1 := by
  classical
  simp

/-- At any coordinate `y ≠ x`, the point mass `dirac x` evaluates to `0`. -/
theorem dirac_apply_of_ne {x y : X} (hyx : y ≠ x) :
    ((dirac x : l1ProbSimplex X) : lp (fun _ : X ↦ ℝ) 1) y = 0 := by
  classical
  simp [hyx]

/-- Whenever `X` is nonempty, `l1ProbSimplex X` is nonempty. -/
instance instNonempty [Nonempty X] : Nonempty (l1ProbSimplex X) :=
  Nonempty.map dirac ‹Nonempty X›

end l1ProbSimplex

end L1ProbSimplex

/-! ### 5. Canonical Bridges Between `l1ProbSimplex X`, `PMF X`, and `Measure X` -/

section Bridges

/-- Canonical equivalence between the $\ell^1$ probability simplex `l1ProbSimplex X` and `PMF X`. -/
def l1ProbSimplexEquivPMF {X : Type*} : l1ProbSimplex X ≃ PMF X where
  toFun s :=
    ⟨fun x ↦ ENNReal.ofReal ((s : lp (fun _ : X ↦ ℝ) 1) x), by
      let g : X → ℝ≥0 := fun x ↦ ⟨(s : lp (fun _ : X ↦ ℝ) 1) x, l1ProbSimplex.apply_nonneg s x⟩
      have hg_real : HasSum (fun x ↦ (g x : ℝ)) (1 : ℝ≥0) := l1ProbSimplex.hasSum s
      have hg_nn : HasSum g 1 := NNReal.hasSum_coe.mp hg_real
      have hg_enn : HasSum (fun x ↦ (g x : ℝ≥0∞)) 1 := ENNReal.hasSum_coe.mpr hg_nn
      refine hg_enn.congr_fun fun x ↦ ?_
      exact ENNReal.ofReal_eq_coe_nnreal (l1ProbSimplex.apply_nonneg s x)⟩
  invFun p :=
    l1ProbSimplex.mkOfHasSum (fun x ↦ (p x).toReal) (fun _ ↦ ENNReal.toReal_nonneg) (by
      let g : X → ℝ≥0 := fun x ↦ (p x).toNNReal
      have hg_enn : HasSum (fun x ↦ (g x : ℝ≥0∞)) 1 :=
        p.hasSum_coe_one.congr_fun fun x ↦ ENNReal.coe_toNNReal (p.apply_ne_top x)
      have hg_nn : HasSum g 1 := ENNReal.hasSum_coe.mp hg_enn
      exact NNReal.hasSum_coe.mpr hg_nn)
  left_inv s := by
    ext x
    exact ENNReal.toReal_ofReal (l1ProbSimplex.apply_nonneg s x)
  right_inv p := by
    ext x
    exact ENNReal.ofReal_toReal (p.apply_ne_top x)

/-- Evaluation of `l1ProbSimplexEquivPMF` in `ℝ≥0∞`. -/
theorem l1ProbSimplexEquivPMF_apply {X : Type*} (s : l1ProbSimplex X) (x : X) :
    l1ProbSimplexEquivPMF s x = ENNReal.ofReal ((s : lp (fun _ : X ↦ ℝ) 1) x) :=
  rfl

@[simp]
theorem toReal_l1ProbSimplexEquivPMF_apply {X : Type*} (s : l1ProbSimplex X) (x : X) :
    (l1ProbSimplexEquivPMF s x).toReal = (s : lp (fun _ : X ↦ ℝ) 1) x :=
  ENNReal.toReal_ofReal (l1ProbSimplex.apply_nonneg s x)

@[simp]
theorem l1ProbSimplexEquivPMF_symm_apply {X : Type*} (p : PMF X) (x : X) :
    ((l1ProbSimplexEquivPMF.symm p : l1ProbSimplex X) : lp (fun _ : X ↦ ℝ) 1) x = (p x).toReal :=
  rfl

/-- Canonical equivalence between `PMF X` and probability measures on a countable measurable space
`X` with measurable singletons. -/
def pmfEquivMeasure {X : Type*} [Countable X] [MeasurableSpace X] [MeasurableSingletonClass X] :
    PMF X ≃ {q : Measure X // IsProbabilityMeasure q} where
  toFun p := ⟨p.toMeasure, inferInstance⟩
  invFun q :=
    have : IsProbabilityMeasure q.1 := q.2
    q.1.toPMF
  left_inv p := PMF.toMeasure_toPMF p
  right_inv q := by
    have : IsProbabilityMeasure q.1 := q.2
    exact Subtype.ext (Measure.toPMF_toMeasure q.1)

/-- Canonical equivalence between `l1ProbSimplex X` and probability measures on a countable
measurable space `X` with measurable singletons. -/
def l1ProbSimplexEquivMeasure {X : Type*} [Countable X] [MeasurableSpace X]
    [MeasurableSingletonClass X] :
    l1ProbSimplex X ≃ {q : Measure X // IsProbabilityMeasure q} :=
  l1ProbSimplexEquivPMF.trans pmfEquivMeasure

@[simp]
theorem measureReal_l1ProbSimplexEquivMeasure_singleton {X : Type*} [Countable X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (s : l1ProbSimplex X) (x : X) :
    (l1ProbSimplexEquivMeasure s).1.real {x} = (s : lp (fun _ : X ↦ ℝ) 1) x := by
  change ((l1ProbSimplexEquivPMF s).toMeasure {x}).toReal = _
  rw [PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x),
    toReal_l1ProbSimplexEquivPMF_apply]

@[simp]
theorem l1ProbSimplexEquivMeasure_symm_apply {X : Type*} [Countable X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (q : {q : Measure X // IsProbabilityMeasure q}) (x : X) :
    ((l1ProbSimplexEquivMeasure.symm q : l1ProbSimplex X) : lp (fun _ : X ↦ ℝ) 1) x =
      q.1.real {x} := by
  have : IsProbabilityMeasure q.1 := q.2
  change (q.1.toPMF x).toReal = q.1.real {x}
  rw [Measure.toPMF_apply, Measure.real_def]

/-- Strict coherence of the probability measure associated to `p : l1ProbSimplex X` is equivalent to
strict positivity of all coordinates of `p`. -/
theorem isStrictlyCoherent_l1ProbSimplexEquivMeasure_iff {X : Type*} [Countable X]
    [MeasurableSpace X] [MeasurableSingletonClass X] {p : l1ProbSimplex X} :
    IsStrictlyCoherent (l1ProbSimplexEquivMeasure p).1 ↔
      ∀ x : X, 0 < (p : lp (fun _ : X ↦ ℝ) 1) x := by
  rw [isStrictlyCoherent_iff_singleton_real_pos]
  simp [(l1ProbSimplexEquivMeasure p).2]

/-! ### 6. Sequential and `PMF` Bayes Blind Spots and Canonical Bridges -/

/-- The Bayes blind spot on `l1ProbSimplex X` of a prior `p : l1ProbSimplex X`, pulled back directly
from `bayesBlindSpot` on the discrete measurable space `(X, ⊤)` via `l1ProbSimplexEquivMeasure`. -/
def simplexBlindSpot {X : Type*} [Countable X] (p : l1ProbSimplex X) : Set (l1ProbSimplex X) :=
  {q |
    let mX : MeasurableSpace X := ⊤
    have : @MeasurableSingletonClass X mX := ⟨fun _ ↦ trivial⟩
    (@l1ProbSimplexEquivMeasure X _ mX _ q).1 ∈
      @bayesBlindSpot X mX (@l1ProbSimplexEquivMeasure X _ mX _ p).1}

/-- Unfolding equation for `simplexBlindSpot`. -/
theorem simplexBlindSpot_def {X : Type*} [Countable X] (p : l1ProbSimplex X) :
    simplexBlindSpot p =
      {q |
        let mX : MeasurableSpace X := ⊤
        have : @MeasurableSingletonClass X mX := ⟨fun _ ↦ trivial⟩
        (@l1ProbSimplexEquivMeasure X _ mX _ q).1 ∈
          @bayesBlindSpot X mX (@l1ProbSimplexEquivMeasure X _ mX _ p).1} :=
  rfl

/-- The joint Bayes blind spot on `l1ProbSimplex X` of a family `P` of priors, defined as the
intersection `⋂ p ∈ P, simplexBlindSpot p`. -/
def simplexBlindSpotFamily {X : Type*} [Countable X] (P : Set (l1ProbSimplex X)) :
    Set (l1ProbSimplex X) :=
  ⋂ p ∈ P, simplexBlindSpot p

/-- Unfolding equation for `simplexBlindSpotFamily`. -/
theorem simplexBlindSpotFamily_def {X : Type*} [Countable X] (P : Set (l1ProbSimplex X)) :
    simplexBlindSpotFamily P = ⋂ p ∈ P, simplexBlindSpot p :=
  rfl

@[simp, grind =]
theorem mem_simplexBlindSpotFamily_iff {X : Type*} [Countable X] {P : Set (l1ProbSimplex X)}
    {q : l1ProbSimplex X} :
    q ∈ simplexBlindSpotFamily P ↔ ∀ p ∈ P, q ∈ simplexBlindSpot p :=
  Set.mem_iInter₂

@[simp]
theorem simplexBlindSpotFamily_singleton {X : Type*} [Countable X] (p : l1ProbSimplex X) :
    simplexBlindSpotFamily {p} = simplexBlindSpot p := by
  simp [simplexBlindSpotFamily]

/-- The Bayes blind spot on `PMF X` of a prior `p : PMF X`, pulled back directly from
`bayesBlindSpot` on `(X, ⊤)` via `PMF.toMeasure`. -/
def pmfBlindSpot {X : Type*} [Countable X] (p : PMF X) : Set (PMF X) :=
  {q |
    let mX : MeasurableSpace X := ⊤
    have : @MeasurableSingletonClass X mX := ⟨fun _ ↦ trivial⟩
    (@pmfEquivMeasure X _ mX _ q).1 ∈ @bayesBlindSpot X mX (@pmfEquivMeasure X _ mX _ p).1}

/-- Unfolding equation for `pmfBlindSpot`. -/
theorem pmfBlindSpot_def {X : Type*} [Countable X] (p : PMF X) :
    pmfBlindSpot p =
      {q |
        let mX : MeasurableSpace X := ⊤
        have : @MeasurableSingletonClass X mX := ⟨fun _ ↦ trivial⟩
        (@pmfEquivMeasure X _ mX _ q).1 ∈ @bayesBlindSpot X mX (@pmfEquivMeasure X _ mX _ p).1} :=
  rfl

/-- The joint Bayes blind spot on `PMF X` of a family `P` of priors, defined as the intersection
`⋂ p ∈ P, pmfBlindSpot p`. -/
def pmfBlindSpotFamily {X : Type*} [Countable X] (P : Set (PMF X)) : Set (PMF X) :=
  ⋂ p ∈ P, pmfBlindSpot p

/-- Unfolding equation for `pmfBlindSpotFamily`. -/
theorem pmfBlindSpotFamily_def {X : Type*} [Countable X] (P : Set (PMF X)) :
    pmfBlindSpotFamily P = ⋂ p ∈ P, pmfBlindSpot p :=
  rfl

@[simp, grind =]
theorem mem_pmfBlindSpotFamily_iff {X : Type*} [Countable X] {P : Set (PMF X)} {q : PMF X} :
    q ∈ pmfBlindSpotFamily P ↔ ∀ p ∈ P, q ∈ pmfBlindSpot p :=
  Set.mem_iInter₂

@[simp]
theorem pmfBlindSpotFamily_singleton {X : Type*} [Countable X] (p : PMF X) :
    pmfBlindSpotFamily {p} = pmfBlindSpot p := by
  simp [pmfBlindSpotFamily]

/-- On any countable measurable space `X` with measurable singletons, membership in
`simplexBlindSpot p` agrees with membership of `(l1ProbSimplexEquivMeasure q).1` in
`bayesBlindSpot (l1ProbSimplexEquivMeasure p).1`. -/
theorem mem_simplexBlindSpot_iff_mem_bayesBlindSpot {X : Type*} [Countable X]
    [mX : MeasurableSpace X] [hm : MeasurableSingletonClass X] {p q : l1ProbSimplex X} :
    q ∈ simplexBlindSpot p ↔
      (l1ProbSimplexEquivMeasure q).1 ∈ bayesBlindSpot (l1ProbSimplexEquivMeasure p).1 := by
  have htop : mX = ⊤ := @measurableSpace_eq_top_of_countable X _ mX hm
  subst htop
  rfl

/-- On any countable measurable space `X` with measurable singletons, membership in
`simplexBlindSpotFamily P` agrees with membership in `bayesBlindSpotFamily` of the corresponding
family of probability measures. -/
theorem mem_simplexBlindSpotFamily_iff_mem_bayesBlindSpotFamily {X : Type*} [Countable X]
    [MeasurableSpace X] [MeasurableSingletonClass X] {P : Set (l1ProbSimplex X)}
    {q : l1ProbSimplex X} :
    q ∈ simplexBlindSpotFamily P ↔
      (l1ProbSimplexEquivMeasure q).1 ∈
        bayesBlindSpotFamily ((fun p ↦ (l1ProbSimplexEquivMeasure p).1) '' P) := by
  rw [mem_simplexBlindSpotFamily_iff, mem_bayesBlindSpotFamily_iff, Set.forall_mem_image]
  exact forall₂_congr fun p _ ↦ mem_simplexBlindSpot_iff_mem_bayesBlindSpot

/-- Characterization of `simplexBlindSpot p` via injectivity of coordinatewise probability ratios
when all coordinates of `p` are positive. -/
theorem mem_simplexBlindSpot_iff_injective {X : Type*} [Countable X] {p q : l1ProbSimplex X}
    (hp : ∀ x : X, 0 < (p : lp (fun _ : X ↦ ℝ) 1) x) :
    q ∈ simplexBlindSpot p ↔
      Function.Injective (fun x : X ↦
        (q : lp (fun _ : X ↦ ℝ) 1) x / (p : lp (fun _ : X ↦ ℝ) 1) x) := by
  let mX : MeasurableSpace X := ⊤
  have : @MeasurableSingletonClass X mX := ⟨fun _ ↦ trivial⟩
  rw [@mem_simplexBlindSpot_iff_mem_bayesBlindSpot X _ mX _ p q]
  have hp_coh : @IsStrictlyCoherent X mX (@l1ProbSimplexEquivMeasure X _ mX _ p).1 :=
    (@isStrictlyCoherent_l1ProbSimplexEquivMeasure_iff X _ mX _ p).mpr hp
  have : @IsProbabilityMeasure X mX (@l1ProbSimplexEquivMeasure X _ mX _ q).1 :=
    (@l1ProbSimplexEquivMeasure X _ mX _ q).2
  rw [@mem_bayesBlindSpot_iff_injective_of_isProbabilityMeasure X _ mX _ _ _ hp_coh this]
  simp only [@measureReal_l1ProbSimplexEquivMeasure_singleton X _ mX _]

/-- Characterization of `simplexBlindSpotFamily P` via injectivity of coordinatewise probability
ratios for every `p ∈ P` when every member of `P` has all coordinates positive. -/
theorem mem_simplexBlindSpotFamily_iff_injective {X : Type*} [Countable X]
    {P : Set (l1ProbSimplex X)} {q : l1ProbSimplex X}
    (hpos : ∀ p ∈ P, ∀ x : X, 0 < (p : lp (fun _ : X ↦ ℝ) 1) x) :
    q ∈ simplexBlindSpotFamily P ↔
      ∀ p ∈ P, Function.Injective (fun x : X ↦
        (q : lp (fun _ : X ↦ ℝ) 1) x / (p : lp (fun _ : X ↦ ℝ) 1) x) := by
  rw [mem_simplexBlindSpotFamily_iff]
  exact forall₂_congr fun p hpP ↦ mem_simplexBlindSpot_iff_injective (hpos p hpP)

/-- On any countable measurable space `X` with measurable singletons, membership in `pmfBlindSpot p`
agrees with membership of `q.toMeasure` in `bayesBlindSpot p.toMeasure`. -/
theorem mem_pmfBlindSpot_iff_mem_bayesBlindSpot {X : Type*} [Countable X]
    [mX : MeasurableSpace X] [hm : MeasurableSingletonClass X] {p q : PMF X} :
    q ∈ pmfBlindSpot p ↔ q.toMeasure ∈ bayesBlindSpot p.toMeasure := by
  have htop : mX = ⊤ := @measurableSpace_eq_top_of_countable X _ mX hm
  subst htop
  rfl

/-- Characterization of `pmfBlindSpot p` via injectivity of real singleton probability ratios when
`p` has strictly positive mass everywhere. -/
theorem mem_pmfBlindSpot_iff_injective {X : Type*} [Countable X] {p q : PMF X}
    (hp : ∀ x : X, p x ≠ 0) :
    q ∈ pmfBlindSpot p ↔ Function.Injective (fun x : X ↦ (q x).toReal / (p x).toReal) := by
  let mX : MeasurableSpace X := ⊤
  have : @MeasurableSingletonClass X mX := ⟨fun _ ↦ trivial⟩
  rw [@mem_pmfBlindSpot_iff_mem_bayesBlindSpot X _ mX _ p q]
  have hp_coh : @IsStrictlyCoherent X mX (@PMF.toMeasure X mX p) := by
    rw [@isStrictlyCoherent_iff_singleton X mX _]
    refine ⟨inferInstance, fun x ↦ ?_⟩
    rw [@PMF.toMeasure_apply_singleton X mX p x trivial]
    exact hp x
  rw [@mem_bayesBlindSpot_iff_injective_of_isProbabilityMeasure X _ mX _ _ _ hp_coh inferInstance]
  simp only [Measure.real_def, @PMF.toMeasure_apply_singleton X mX _ _ trivial]

/-- Characterization of `pmfBlindSpotFamily P` via injectivity of real singleton probability ratios
when every `p ∈ P` has strictly positive mass everywhere. -/
theorem mem_pmfBlindSpotFamily_iff_injective {X : Type*} [Countable X] {P : Set (PMF X)}
    {q : PMF X} (hpos : ∀ p ∈ P, ∀ x : X, p x ≠ 0) :
    q ∈ pmfBlindSpotFamily P ↔
      ∀ p ∈ P, Function.Injective (fun x : X ↦ (q x).toReal / (p x).toReal) := by
  rw [mem_pmfBlindSpotFamily_iff]
  exact forall₂_congr fun p hpP ↦ mem_pmfBlindSpot_iff_injective (hpos p hpP)

/-- Pulling back `pmfBlindSpot` along `l1ProbSimplexEquivPMF` yields `simplexBlindSpot`. -/
@[simp]
theorem preimage_l1ProbSimplexEquivPMF_pmfBlindSpot {X : Type*} [Countable X]
    (p : l1ProbSimplex X) :
    l1ProbSimplexEquivPMF ⁻¹' pmfBlindSpot (l1ProbSimplexEquivPMF p) = simplexBlindSpot p :=
  rfl

/-- Pulling back `pmfBlindSpotFamily` along `l1ProbSimplexEquivPMF` yields
`simplexBlindSpotFamily`. -/
theorem preimage_l1ProbSimplexEquivPMF_pmfBlindSpotFamily {X : Type*} [Countable X]
    (P : Set (l1ProbSimplex X)) :
    l1ProbSimplexEquivPMF ⁻¹' pmfBlindSpotFamily (l1ProbSimplexEquivPMF '' P) =
      simplexBlindSpotFamily P := by
  ext q
  rw [Set.mem_preimage, mem_pmfBlindSpotFamily_iff, Set.forall_mem_image,
    mem_simplexBlindSpotFamily_iff]
  rfl

/-- Pushing forward `simplexBlindSpot p` along `l1ProbSimplexEquivPMF` yields
`pmfBlindSpot (l1ProbSimplexEquivPMF p)`. -/
theorem image_l1ProbSimplexEquivPMF_simplexBlindSpot {X : Type*} [Countable X]
    (p : l1ProbSimplex X) :
    l1ProbSimplexEquivPMF '' simplexBlindSpot p = pmfBlindSpot (l1ProbSimplexEquivPMF p) := by
  rw [← preimage_l1ProbSimplexEquivPMF_pmfBlindSpot, Equiv.image_preimage]

/-- On any countable measurable space `X` with measurable singletons, the image of
`simplexBlindSpot p` in `Measure X` under `l1ProbSimplexEquivMeasure` equals
`bayesBlindSpot (l1ProbSimplexEquivMeasure p).1`. -/
theorem image_l1ProbSimplexEquivMeasure_simplexBlindSpot {X : Type*} [Countable X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (p : l1ProbSimplex X) :
    (fun q ↦ (l1ProbSimplexEquivMeasure q).1) '' simplexBlindSpot p =
      bayesBlindSpot (l1ProbSimplexEquivMeasure p).1 := by
  ext ν
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact mem_simplexBlindSpot_iff_mem_bayesBlindSpot.mp hq
  · intro hν
    have hprob : IsProbabilityMeasure ν := hν.1
    let q : l1ProbSimplex X := l1ProbSimplexEquivMeasure.symm ⟨ν, hprob⟩
    have hq_val : (l1ProbSimplexEquivMeasure q).1 = ν := by
      simp [q]
    exact ⟨q, mem_simplexBlindSpot_iff_mem_bayesBlindSpot.mpr (hq_val.symm ▸ hν), hq_val⟩

/-- On any countable measurable space `X` with measurable singletons and any nonempty family `P` of
priors in `l1ProbSimplex X`, the image of `simplexBlindSpotFamily P` in `Measure X` equals
`bayesBlindSpotFamily` of the image family. -/
theorem image_val_l1ProbSimplexEquivMeasure_simplexBlindSpotFamily {X : Type*} [Countable X]
    [MeasurableSpace X] [MeasurableSingletonClass X] {P : Set (l1ProbSimplex X)}
    (hP : P.Nonempty) :
    (fun q ↦ (l1ProbSimplexEquivMeasure q).1) '' simplexBlindSpotFamily P =
      bayesBlindSpotFamily ((fun p ↦ (l1ProbSimplexEquivMeasure p).1) '' P) := by
  obtain ⟨p₀, hp₀⟩ := hP
  ext ν
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact mem_simplexBlindSpotFamily_iff_mem_bayesBlindSpotFamily.mp hq
  · intro hν
    have hν₀ : ν ∈ bayesBlindSpot (l1ProbSimplexEquivMeasure p₀).1 :=
      mem_bayesBlindSpotFamily_iff.mp hν _ ⟨p₀, hp₀, rfl⟩
    have hprob : IsProbabilityMeasure ν := hν₀.1
    let q : l1ProbSimplex X := l1ProbSimplexEquivMeasure.symm ⟨ν, hprob⟩
    have hq_val : (l1ProbSimplexEquivMeasure q).1 = ν := by
      simp [q]
    exact ⟨q, mem_simplexBlindSpotFamily_iff_mem_bayesBlindSpotFamily.mpr (hq_val.symm ▸ hν),
      hq_val⟩

/-- Subtype-level image characterization of `simplexBlindSpot p` under
`l1ProbSimplexEquivMeasure`. -/
theorem image_l1ProbSimplexEquivMeasure_eq_preimage_bayesBlindSpot {X : Type*} [Countable X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (p : l1ProbSimplex X) :
    l1ProbSimplexEquivMeasure '' simplexBlindSpot p =
      Subtype.val ⁻¹' bayesBlindSpot (l1ProbSimplexEquivMeasure p).1 := by
  rw [Equiv.image_eq_preimage_symm]
  ext μ
  simp only [Set.mem_preimage, mem_simplexBlindSpot_iff_mem_bayesBlindSpot,
    Equiv.apply_symm_apply]

/-- Subtype-level image characterization of `simplexBlindSpotFamily P` under
`l1ProbSimplexEquivMeasure`. -/
theorem image_l1ProbSimplexEquivMeasure_simplexBlindSpotFamily_eq_preimage {X : Type*} [Countable X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (P : Set (l1ProbSimplex X)) :
    l1ProbSimplexEquivMeasure '' simplexBlindSpotFamily P =
      Subtype.val ⁻¹' bayesBlindSpotFamily ((fun p ↦ (l1ProbSimplexEquivMeasure p).1) '' P) := by
  rw [Equiv.image_eq_preimage_symm]
  ext μ
  simp only [Set.mem_preimage, mem_simplexBlindSpotFamily_iff_mem_bayesBlindSpotFamily,
    Equiv.apply_symm_apply]

end Bridges

/-! ### 7. Concrete Benchmark Sanity Check on `Fin 2` -/

section BenchmarkFin2

/-- The uniform distribution `(1 / 2, 1 / 2)` on `Fin 2` as an element of
`l1ProbSimplex (Fin 2)`. -/
def uniformFinTwoSimplex : l1ProbSimplex (Fin 2) :=
  l1ProbSimplex.mkOfHasSum (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ by norm_num) (by
    convert hasSum_fintype (fun _ : Fin 2 ↦ (1 / 2 : ℝ))
    norm_num)

/-- For the uniform prior `p = (1 / 2, 1 / 2)` on `Fin 2`, a distribution `q` lies in
`simplexBlindSpot uniformFinTwoSimplex` if and only if `q 0 ≠ 1 / 2`. -/
theorem mem_simplexBlindSpot_uniformFinTwoSimplex_iff (q : l1ProbSimplex (Fin 2)) :
    q ∈ simplexBlindSpot uniformFinTwoSimplex ↔
      (q : lp (fun _ : Fin 2 ↦ ℝ) 1) 0 ≠ 1 / 2 := by
  have hp : ∀ i : Fin 2, 0 < (uniformFinTwoSimplex : lp (fun _ : Fin 2 ↦ ℝ) 1) i := by
    intro i
    simp [uniformFinTwoSimplex]
  rw [mem_simplexBlindSpot_iff_injective hp]
  have hsum : (q : lp (fun _ : Fin 2 ↦ ℝ) 1) 0 + (q : lp (fun _ : Fin 2 ↦ ℝ) 1) 1 = 1 := by
    have htsum := l1ProbSimplex.tsum_eq_one q
    rwa [tsum_fintype, Fin.sum_univ_two] at htsum
  constructor
  · intro hinj hq0
    have hq1 : (q : lp (fun _ : Fin 2 ↦ ℝ) 1) 1 = 1 / 2 := by linarith
    have heq :
        (q : lp (fun _ : Fin 2 ↦ ℝ) 1) 0 /
            (uniformFinTwoSimplex : lp (fun _ : Fin 2 ↦ ℝ) 1) 0 =
          (q : lp (fun _ : Fin 2 ↦ ℝ) 1) 1 /
            (uniformFinTwoSimplex : lp (fun _ : Fin 2 ↦ ℝ) 1) 1 := by
      simp [uniformFinTwoSimplex, hq0, hq1]
    exact absurd (hinj heq) (by decide)
  · intro hne i j hij
    simp only [uniformFinTwoSimplex, l1ProbSimplex.mkOfHasSum_apply] at hij
    have hval : (q : lp (fun _ : Fin 2 ↦ ℝ) 1) i = (q : lp (fun _ : Fin 2 ↦ ℝ) 1) j := by
      linarith
    fin_cases i <;> fin_cases j
    · rfl
    · dsimp at hval; exfalso; apply hne; linarith
    · dsimp at hval; exfalso; apply hne; linarith
    · rfl

end BenchmarkFin2

end Papers.arxiv_2206_02068

end

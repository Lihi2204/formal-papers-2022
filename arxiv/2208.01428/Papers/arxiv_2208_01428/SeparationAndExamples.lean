module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. P. S. Bhaskara Rao, Alexander Steinicke,
   "Complements and Improvements Regarding Distributivity of the Product for $\sigma$-Algebras
   with Respect to the Intersection", arXiv:2208.01428 (v1), https://arxiv.org/abs/2208.01428.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.MeasurableSpace.CountableCocountable
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated

import PaperLib.SetTheory.Descriptive.KunenMartin
import PaperLib.SetTheory.Descriptive.UniversalProjective
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.MeasurableSpace.Analytic
import TauCeti.MeasureTheory.MeasurableSpace.CountablyGenerated
import TauCeti.SetTheory.Descriptive.PerfectSet

/-!
# Point Separation, Examples, and the Diagonal Obstruction to Distributivity

This module formalizes the first part of Section 3 of Bhaskara Rao and Steinicke
(`arXiv:2208.01428v1`), studying separated and countably separated $\sigma$-algebras, four
benchmark examples separating countable generation from countable separation, and the diagonal
obstruction to distributivity of products of $\sigma$-algebras over binary intersections, all in
standard Lean axioms.

## Main declarations

- `IsDirectedSeparator`, `IsSymmetricSeparator`: directed (ordered-pair) and symmetric
  (unordered-pair) point-separating families of subsets, together with equivalences at the
  $\sigma$-algebra level to `MeasurableSpace.SeparatesPoints` and
  `MeasurableSpace.CountablySeparated`.
- `singleton_eq_inter_of_isSymmetricSeparator`, `singleton_eq_inter_of_isDirectedSeparator`,
  `measurableSingletonClass_of_exists_countable_isSymmetricSeparator`: representation of singletons
  as intersections over separating families and measurability of singletons in countably separated
  spaces.
- `isSymmetricSeparator_range_of_generateFrom_separatesPoints`,
  `isDirectedSeparator_range_union_compl_of_generateFrom_separatesPoints`,
  `realZeroAvoidingGenerator`, `borel_real_eq_generateFrom_realZeroAvoidingGenerator`,
  `not_isDirectedSeparator_range_realZeroAvoidingGenerator`,
  `realZeroAvoidingGenerator_counterexample`: every countable generator of a
  point-separating $\sigma$-algebra is a symmetric separator (and becomes a directed separator upon
  adjoining complements), whereas a zero-avoiding Borel generator on $\mathbb{R}$ refutes the
  literal directed-separator conclusion without complements.
- `countablyGenerated_and_countablySeparated_of_separable_metric`, `translationInvariantBorel`,
  `countablyGenerated_translationInvariantBorel`,
  `not_countablySeparated_translationInvariantBorel`, `analyticGeneratedUnitInterval`,
  `countablySeparated_analyticGeneratedUnitInterval`,
  `not_countablyGenerated_analyticGeneratedUnitInterval`,
  `not_countablyGenerated_and_not_countablySeparated_countableCocountable`: the four benchmark
  measurable spaces exhibiting all combinations of countable generation and countable separation.
- `diagonal_eq_iInter_of_isSymmetricSeparator`,
  `measurableSet_diagonal_prod_self_of_countablySeparated`,
  `countablySeparated_right_of_measurableSet_diagonal_prod`,
  `not_countable_of_countablySeparated_not_inf`,
  `sup_prod_inf_ne_of_not_countablySeparated_inf`: diagonal measurability in countably separated
  squares, Musiał's converse diagonal criterion, and failure of
  $((\mathcal{D} \vee \mathcal{B}) \otimes \mathcal{B}) \cap
  ((\mathcal{D} \vee \mathcal{B}) \otimes \mathcal{D}) =
  (\mathcal{D} \vee \mathcal{B}) \otimes (\mathcal{D} \cap \mathcal{B})$ whenever $\mathcal{B}$
  and $\mathcal{D}$ are countably separated $\sigma$-algebras whose intersection is not.

## Source correspondence

- Section 3, Definition 3.1(i)–(ii) (`main.tex` lines 254–260):
  `IsDirectedSeparator`, `IsSymmetricSeparator`,
  `separatesPoints_iff_exists_isDirectedSeparator`,
  `separatesPoints_iff_exists_isSymmetricSeparator`,
  `countablySeparated_iff_exists_countable_isDirectedSeparator`,
  `countablySeparated_iff_exists_countable_isSymmetricSeparator`.
- Section 3, Remark 3.2(i)–(ii) (`main.tex` lines 261–267):
  `singleton_eq_inter_of_isSymmetricSeparator`, `singleton_eq_inter_of_isDirectedSeparator`,
  `measurableSingletonClass_of_exists_countable_isSymmetricSeparator`,
  `isSymmetricSeparator_range_of_generateFrom_separatesPoints`,
  `isDirectedSeparator_range_union_compl_of_generateFrom_separatesPoints`,
  `countablySeparated_of_generateFrom_separatesPoints`.
- Section 3, Example 3.3(a)–(d) (`main.tex` lines 268–275):
  `countablyGenerated_and_countablySeparated_of_separable_metric`,
  `translationInvariantBorel`, `translationInvariantBorel_eq_comap`,
  `countablyGenerated_translationInvariantBorel`,
  `not_countablySeparated_translationInvariantBorel`,
  `intCast_mem_of_one_mem_translationInvariantBorel`,
  `UnitInterval`, `analyticGeneratedUnitInterval`, `borel_le_analyticGeneratedUnitInterval`,
  `countablySeparated_analyticGeneratedUnitInterval`,
  `not_countablyGenerated_analyticGeneratedUnitInterval`,
  `not_countablyGenerated_and_not_countablySeparated_countableCocountable`.
- Section 3, Theorem 3.4 (, `main.tex` lines 279–301):
  `diagonal_eq_iInter_of_isSymmetricSeparator`,
  `measurableSet_diagonal_prod_self_of_countablySeparated`,
  `countablySeparated_right_of_measurableSet_diagonal_prod`,
  `not_countable_of_countablySeparated_not_inf`,
  `sup_prod_inf_ne_of_not_countablySeparated_inf`.

## Formalization Notes

- In Remark 3.2(ii) (`main.tex` line 265) of `arXiv:2208.01428v1`, Definition 3.1(i) defines a
  separator in the directed sense ($\forall x \ne y,\, \exists i,\, x \in A_i \land y \notin A_i$),
  whereas the proof of Remark 3.2(ii) establishes only symmetric separation
  ($\forall x \ne y,\, \exists i,\, \neg (x \in A_i \leftrightarrow y \in A_i)$) for an arbitrary
  countable generating sequence $(A_i)_{i \ge 1}$. Replacing every Borel generator of $\mathbb{R}$
  containing $0$ by its complement (`realZeroAvoidingGenerator`) yields a countable generator of
  $\mathcal{B}(\mathbb{R})$ containing no set to which $0$ belongs, so it does not separate $0$ from
  $1$ in the directed sense (`not_isDirectedSeparator_range_realZeroAvoidingGenerator`); symmetric
  separation (`isSymmetricSeparator_range_of_generateFrom_separatesPoints`) and directed separation
  after adjoining complements
  (`isDirectedSeparator_range_union_compl_of_generateFrom_separatesPoints`) hold unconditionally.
-/

@[expose] public section

namespace Papers.arxiv_2208_01428

open Function MeasurableSpace MeasureTheory Set
open scoped ENNReal symmDiff

/-! ### Directed and Symmetric Point-Separating Families -/

/-- A family `S` of subsets of `Y` is a *directed separator* if for every ordered pair of distinct
points `x ≠ y` in `Y`, some set `A ∈ S` contains `x` and omits `y`. -/
def IsDirectedSeparator {Y : Type*} (S : Set (Set Y)) : Prop :=
  ∀ ⦃x y : Y⦄, x ≠ y → ∃ A ∈ S, x ∈ A ∧ y ∉ A

/-- Explicit definitional formula for `IsDirectedSeparator`. -/
theorem isDirectedSeparator_def {Y : Type*} (S : Set (Set Y)) :
    IsDirectedSeparator S = (∀ ⦃x y : Y⦄, x ≠ y → ∃ A ∈ S, x ∈ A ∧ y ∉ A) :=
  rfl

/-- Unfolding equivalence for `IsDirectedSeparator`. -/
@[simp, grind =]
theorem isDirectedSeparator_iff {Y : Type*} {S : Set (Set Y)} :
    IsDirectedSeparator S ↔ ∀ ⦃x y : Y⦄, x ≠ y → ∃ A ∈ S, x ∈ A ∧ y ∉ A :=
  Iff.rfl

/-- A family `S` of subsets of `Y` is a *symmetric separator* if for every pair of distinct points
`x ≠ y` in `Y`, some set `A ∈ S` distinguishes membership of `x` and `y`. -/
def IsSymmetricSeparator {Y : Type*} (S : Set (Set Y)) : Prop :=
  ∀ ⦃x y : Y⦄, x ≠ y → ∃ A ∈ S, ¬ (x ∈ A ↔ y ∈ A)

/-- Explicit definitional formula for `IsSymmetricSeparator`. -/
theorem isSymmetricSeparator_def {Y : Type*} (S : Set (Set Y)) :
    IsSymmetricSeparator S = (∀ ⦃x y : Y⦄, x ≠ y → ∃ A ∈ S, ¬ (x ∈ A ↔ y ∈ A)) :=
  rfl

/-- Unfolding equivalence for `IsSymmetricSeparator`. -/
@[simp, grind =]
theorem isSymmetricSeparator_iff {Y : Type*} {S : Set (Set Y)} :
    IsSymmetricSeparator S ↔ ∀ ⦃x y : Y⦄, x ≠ y → ∃ A ∈ S, ¬ (x ∈ A ↔ y ∈ A) :=
  Iff.rfl

/-- Every directed separator is a symmetric separator. -/
theorem IsDirectedSeparator.isSymmetricSeparator {Y : Type*} {S : Set (Set Y)}
    (hS : IsDirectedSeparator S) : IsSymmetricSeparator S := by
  intro x y hxy
  obtain ⟨A, hAS, hx, hy⟩ := hS hxy
  exact ⟨A, hAS, fun hiff ↦ hy (hiff.mp hx)⟩

/-- Adjoining complements converts any symmetric separator into a directed separator. -/
theorem IsSymmetricSeparator.isDirectedSeparator_union_compl {Y : Type*} {S : Set (Set Y)}
    (hS : IsSymmetricSeparator S) : IsDirectedSeparator (S ∪ compl '' S) := by
  intro x y hxy
  obtain ⟨A, hAS, hA⟩ := hS hxy
  by_cases hx : x ∈ A
  · refine ⟨A, Or.inl hAS, hx, fun hy ↦ hA ⟨fun _ ↦ hy, fun _ ↦ hx⟩⟩
  · have hy : y ∈ A := by
      by_contra hny
      exact hA ⟨fun h ↦ False.elim (hx h), fun h ↦ False.elim (hny h)⟩
    exact ⟨Aᶜ, Or.inr ⟨A, hAS, rfl⟩, hx, by simpa using hy⟩

/-- A measurable space `m` separates points if and only if `m` contains a directed separator. -/
theorem separatesPoints_iff_exists_isDirectedSeparator {Y : Type*} [m : MeasurableSpace Y] :
    SeparatesPoints Y ↔ ∃ S : Set (Set Y), (∀ A ∈ S, MeasurableSet A) ∧ IsDirectedSeparator S := by
  refine ⟨fun _ ↦ ⟨{A | MeasurableSet A}, fun _ hA ↦ hA, fun x y hxy ↦ ?_⟩,
    fun ⟨S, hSm, hS⟩ ↦ ⟨fun x y hxy ↦ ?_⟩⟩
  · obtain ⟨A, hAm, hx, hy⟩ := exists_measurableSet_of_ne hxy
    exact ⟨A, hAm, hx, hy⟩
  · by_contra hne
    obtain ⟨A, hAS, hx, hy⟩ := hS hne
    exact hy (hxy A (hSm A hAS) hx)

/-- A measurable space `m` separates points if and only if `m` contains a symmetric separator. -/
theorem separatesPoints_iff_exists_isSymmetricSeparator {Y : Type*} [m : MeasurableSpace Y] :
    SeparatesPoints Y ↔
      ∃ S : Set (Set Y), (∀ A ∈ S, MeasurableSet A) ∧ IsSymmetricSeparator S := by
  refine ⟨fun h ↦ ?_, fun ⟨S, hSm, hS⟩ ↦ ?_⟩
  · obtain ⟨S, hSm, hSd⟩ := separatesPoints_iff_exists_isDirectedSeparator.mp h
    exact ⟨S, hSm, hSd.isSymmetricSeparator⟩
  · rw [separatesPoints_iff]
    intro x y hxy
    by_contra hne
    obtain ⟨A, hAS, hA⟩ := hS hne
    exact hA (hxy A (hSm A hAS))

/-- A measurable space `m` is countably separated if and only if `m` contains a countable symmetric
separator. -/
theorem countablySeparated_iff_exists_countable_isSymmetricSeparator {Y : Type*}
    [m : MeasurableSpace Y] :
    CountablySeparated Y ↔
      ∃ S : Set (Set Y), S.Countable ∧ (∀ A ∈ S, MeasurableSet A) ∧ IsSymmetricSeparator S := by
  rw [countablySeparated_def]
  refine ⟨fun ⟨S, hSc, hSm, hS⟩ ↦ ⟨S, hSc, hSm, fun x y hxy ↦ ?_⟩,
    fun ⟨S, hSc, hSm, hS⟩ ↦ ⟨⟨S, hSc, hSm, fun x _ y _ hxy ↦ ?_⟩⟩⟩
  · by_contra! hall
    exact hxy (hS x (mem_univ x) y (mem_univ y) hall)
  · by_contra hne
    obtain ⟨A, hAS, hA⟩ := hS hne
    exact hA (hxy A hAS)

/-- A measurable space `m` is countably separated if and only if `m` contains a countable directed
separator. -/
theorem countablySeparated_iff_exists_countable_isDirectedSeparator {Y : Type*}
    [m : MeasurableSpace Y] :
    CountablySeparated Y ↔
      ∃ S : Set (Set Y), S.Countable ∧ (∀ A ∈ S, MeasurableSet A) ∧ IsDirectedSeparator S := by
  rw [countablySeparated_iff_exists_countable_isSymmetricSeparator]
  refine ⟨fun ⟨S, hSc, hSm, hS⟩ ↦ ⟨S ∪ compl '' S, hSc.union (hSc.image compl), ?_,
      hS.isDirectedSeparator_union_compl⟩,
    fun ⟨S, hSc, hSm, hS⟩ ↦ ⟨S, hSc, hSm, hS.isSymmetricSeparator⟩⟩
  rintro B (hBS | ⟨A, hAS, rfl⟩)
  · exact hSm B hBS
  · exact (hSm A hAS).compl

/-! ### Singletons, Countable Generators, and the Zero-Avoiding Counterexample -/

/-- For any symmetric separator `S` on `Y` and any `x : Y`, the singleton `{x}` equals the
intersection of all `A ∈ S` containing `x` with the complements of all `A ∈ S` omitting `x`. -/
theorem singleton_eq_inter_of_isSymmetricSeparator {Y : Type*} {S : Set (Set Y)}
    (hS : IsSymmetricSeparator S) (x : Y) :
    ({x} : Set Y) = (⋂ A ∈ {A ∈ S | x ∈ A}, A) ∩ (⋂ A ∈ {A ∈ S | x ∉ A}, Aᶜ) := by
  ext y
  simp only [mem_singleton_iff, mem_inter_iff, mem_iInter, mem_ofPred_eq, mem_compl_iff]
  refine ⟨?_, fun ⟨hy1, hy2⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨fun A hA ↦ hA.2, fun A hA ↦ hA.2⟩
  · by_contra hne
    obtain ⟨A, hAS, hA⟩ := hS (Ne.symm hne)
    by_cases hx : x ∈ A
    · exact hA ⟨fun _ ↦ hy1 A ⟨hAS, hx⟩, fun _ ↦ hx⟩
    · exact hA ⟨fun h ↦ False.elim (hx h), fun h ↦ False.elim (hy2 A ⟨hAS, hx⟩ h)⟩

/-- For any directed separator `S` on `Y` and any `x : Y`, the singleton `{x}` equals the
intersection of all `A ∈ S` containing `x` with the complements of all `A ∈ S` omitting `x`. -/
theorem singleton_eq_inter_of_isDirectedSeparator {Y : Type*} {S : Set (Set Y)}
    (hS : IsDirectedSeparator S) (x : Y) :
    ({x} : Set Y) = (⋂ A ∈ {A ∈ S | x ∈ A}, A) ∩ (⋂ A ∈ {A ∈ S | x ∉ A}, Aᶜ) :=
  singleton_eq_inter_of_isSymmetricSeparator hS.isSymmetricSeparator x

/-- If a measurable space `m` admits a countable symmetric separator of measurable sets, then every
singleton is measurable. -/
theorem measurableSingletonClass_of_exists_countable_isSymmetricSeparator {Y : Type*}
    [m : MeasurableSpace Y]
    (h : ∃ S : Set (Set Y), S.Countable ∧ (∀ A ∈ S, MeasurableSet A) ∧ IsSymmetricSeparator S) :
    MeasurableSingletonClass Y := by
  have : CountablySeparated Y :=
    countablySeparated_iff_exists_countable_isSymmetricSeparator.mpr h
  exact measurableSingletonClass_of_countablySeparated

/-- If a measurable space `m` separates points and is generated by a sequence `A : ℕ → Set Y`, then
`Set.range A` is a symmetric separator. -/
theorem isSymmetricSeparator_range_of_generateFrom_separatesPoints {Y : Type*}
    {m : MeasurableSpace Y} {A : ℕ → Set Y} (hgen : m = generateFrom (range A))
    (hsep : @SeparatesPoints Y m) :
    IsSymmetricSeparator (range A) := by
  subst hgen
  intro x y hxy
  by_contra! hall
  exact hxy (@separating_of_generateFrom Y (range A) hsep x y hall)

/-- If a measurable space `m` separates points and is generated by `A : ℕ → Set Y`, then adjoining
complements to `Set.range A` yields a countable directed separator inside `m`. -/
theorem isDirectedSeparator_range_union_compl_of_generateFrom_separatesPoints {Y : Type*}
    {m : MeasurableSpace Y} {A : ℕ → Set Y} (hgen : m = generateFrom (range A))
    (hsep : @SeparatesPoints Y m) :
    IsDirectedSeparator (range A ∪ compl '' range A) :=
  (isSymmetricSeparator_range_of_generateFrom_separatesPoints hgen hsep
    ).isDirectedSeparator_union_compl

/-- Any measurable space generated by a sequence `A : ℕ → Set Y` that separates points is countably
separated. -/
theorem countablySeparated_of_generateFrom_separatesPoints {Y : Type*} {m : MeasurableSpace Y}
    {A : ℕ → Set Y} (hgen : m = generateFrom (range A)) (hsep : @SeparatesPoints Y m) :
    @CountablySeparated Y m := by
  let _ : MeasurableSpace Y := m
  have : CountablyGenerated Y := ⟨⟨range A, countable_range A, hgen⟩⟩
  exact @countablySeparated_of_separatesPoints Y m this hsep

/-- A countable Borel generator on `ℝ` obtained by replacing every set in
`MeasurableSpace.natGeneratingSequence ℝ` containing `0` by its complement, so that `0` belongs to
none of the generating sets. -/
noncomputable def realZeroAvoidingGenerator (n : ℕ) : Set ℝ := by
  classical
  exact if (0 : ℝ) ∈ natGeneratingSequence ℝ n then
    (natGeneratingSequence ℝ n)ᶜ
  else
    natGeneratingSequence ℝ n

/-- For every `n : ℕ`, `0 : ℝ` does not belong to `realZeroAvoidingGenerator n`. -/
@[simp]
theorem zero_notMem_realZeroAvoidingGenerator (n : ℕ) :
    (0 : ℝ) ∉ realZeroAvoidingGenerator n := by
  classical
  simp only [realZeroAvoidingGenerator]
  split_ifs with h <;> simp [h]

/-- The sequence `realZeroAvoidingGenerator` generates the Borel $\sigma$-algebra on `ℝ`. -/
theorem borel_real_eq_generateFrom_realZeroAvoidingGenerator :
    (inferInstance : MeasurableSpace ℝ) = generateFrom (range realZeroAvoidingGenerator) := by
  classical
  refine le_antisymm ?_ ?_
  · rw [← generateFrom_natGeneratingSequence ℝ]
    refine generateFrom_le ?_
    rintro _ ⟨n, rfl⟩
    have hmem : MeasurableSet[generateFrom (range realZeroAvoidingGenerator)]
        (realZeroAvoidingGenerator n) := measurableSet_generateFrom ⟨n, rfl⟩
    by_cases h0 : (0 : ℝ) ∈ natGeneratingSequence ℝ n
    · have heq : realZeroAvoidingGenerator n = (natGeneratingSequence ℝ n)ᶜ := by
        simp [realZeroAvoidingGenerator, h0]
      rw [← compl_compl (natGeneratingSequence ℝ n), ← heq]
      exact hmem.compl
    · have heq : realZeroAvoidingGenerator n = natGeneratingSequence ℝ n := by
        simp [realZeroAvoidingGenerator, h0]
      rwa [← heq]
  · refine generateFrom_le ?_
    rintro _ ⟨n, rfl⟩
    simp only [realZeroAvoidingGenerator]
    split_ifs
    · exact (measurableSet_natGeneratingSequence n).compl
    · exact measurableSet_natGeneratingSequence n

/-- The Borel $\sigma$-algebra on `ℝ` separates points. -/
theorem separatesPoints_borel_real : @SeparatesPoints ℝ inferInstance :=
  inferInstance

/-- Counterexample to the literal directed-separator conclusion for an arbitrary countable
generator: `Set.range realZeroAvoidingGenerator` generates the point-separating Borel
$\sigma$-algebra on `ℝ`, yet no set in `Set.range realZeroAvoidingGenerator` contains `0` and omits
`1`. -/
theorem not_isDirectedSeparator_range_realZeroAvoidingGenerator :
    ¬ IsDirectedSeparator (range realZeroAvoidingGenerator) := by
  intro hdir
  obtain ⟨A, ⟨n, rfl⟩, h0, -⟩ := hdir (zero_ne_one : (0 : ℝ) ≠ 1)
  exact zero_notMem_realZeroAvoidingGenerator n h0

/-- Bundled counterexample to the literal directed-separator conclusion of Remark 3.2(ii):
`realZeroAvoidingGenerator` generates the point-separating Borel $\sigma$-algebra on `ℝ`, yet its
range is not a directed separator. -/
theorem realZeroAvoidingGenerator_counterexample :
    (inferInstance : MeasurableSpace ℝ) = generateFrom (range realZeroAvoidingGenerator) ∧
      @SeparatesPoints ℝ inferInstance ∧
      ¬ IsDirectedSeparator (range realZeroAvoidingGenerator) :=
  ⟨borel_real_eq_generateFrom_realZeroAvoidingGenerator, separatesPoints_borel_real,
    not_isDirectedSeparator_range_realZeroAvoidingGenerator⟩

/-! ### Benchmark Examples Separating Countable Generation and Countable Separation -/

/-- Every separable metric space equipped with its Borel $\sigma$-algebra is both countably
generated and countably separated. -/
theorem countablyGenerated_and_countablySeparated_of_separable_metric (Y : Type*)
    [MetricSpace Y] [TopologicalSpace.SeparableSpace Y] [MeasurableSpace Y] [BorelSpace Y] :
    CountablyGenerated Y ∧ CountablySeparated Y :=
  ⟨inferInstance, inferInstance⟩

/-- The $\sigma$-algebra of Borel subsets of `ℝ` that are invariant under translation by `a : ℝ`. -/
@[instance_reducible]
def translationInvariantBorel (a : ℝ) : MeasurableSpace ℝ where
  MeasurableSet' B := MeasurableSet B ∧ ∀ x : ℝ, x + a ∈ B ↔ x ∈ B
  measurableSet_empty := ⟨MeasurableSet.empty, fun _ ↦ Iff.rfl⟩
  measurableSet_compl _ hB := ⟨hB.1.compl, fun x ↦ not_iff_not.mpr (hB.2 x)⟩
  measurableSet_iUnion _ hf :=
    ⟨MeasurableSet.iUnion fun i ↦ (hf i).1,
      fun x ↦ mem_iUnion.trans <| (exists_congr fun i ↦ (hf i).2 x).trans mem_iUnion.symm⟩

/-- Explicit predicate formula for `translationInvariantBorel`. -/
theorem translationInvariantBorel_def (a : ℝ) :
    (translationInvariantBorel a).MeasurableSet' =
      fun B : Set ℝ ↦ MeasurableSet B ∧ ∀ x : ℝ, x + a ∈ B ↔ x ∈ B :=
  rfl

/-- Characterization of measurability in `translationInvariantBorel a`. -/
@[simp]
theorem measurableSet_translationInvariantBorel_iff {a : ℝ} {B : Set ℝ} :
    MeasurableSet[translationInvariantBorel a] B ↔
      MeasurableSet B ∧ ∀ x : ℝ, x + a ∈ B ↔ x ∈ B :=
  Iff.rfl

/-- If a set `B ⊆ ℝ` is invariant under translation by `a`, then shifting by any integer multiple
`k * a` preserves membership in `B`. -/
private theorem add_intCast_mul_mem_iff_of_translationInvariant {a : ℝ} {B : Set ℝ}
    (hinv : ∀ x : ℝ, x + a ∈ B ↔ x ∈ B) (x : ℝ) (k : ℤ) :
    x + (k : ℝ) * a ∈ B ↔ x ∈ B := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have hstep : x + (((n : ℤ) + 1 : ℤ) : ℝ) * a = (x + ((n : ℤ) : ℝ) * a) + a := by
      push_cast
      ring
    rw [hstep, hinv, ih]
  | pred n ih =>
    let z : ℤ := -(n : ℤ)
    have hstep : x + ((z - 1 : ℤ) : ℝ) * a = (x + (z : ℝ) * a) - a := by
      push_cast
      ring
    have hback : (x + (z : ℝ) * a - a) + a = x + (z : ℝ) * a := by ring
    rw [hstep, ← hinv (x + (z : ℝ) * a - a), hback]
    exact ih

/-- Any `1`-translation-invariant Borel set `B ⊆ ℝ` containing `1` contains every integer `k : ℤ`.
-/
theorem intCast_mem_of_one_mem_translationInvariantBorel {B : Set ℝ}
    (hB : MeasurableSet[translationInvariantBorel 1] B) (h1 : (1 : ℝ) ∈ B) (k : ℤ) :
    (k : ℝ) ∈ B := by
  have hk := add_intCast_mul_mem_iff_of_translationInvariant hB.2 1 (k - 1)
  have heq : (1 : ℝ) + ((k - 1 : ℤ) : ℝ) * 1 = (k : ℝ) := by
    push_cast
    ring
  rw [heq] at hk
  exact hk.mpr h1

/-- For any nonzero period `a ≠ 0`, `translationInvariantBorel a` coincides with the pullback of the
Borel $\sigma$-algebra on `ℝ` along the fundamental-domain reduction `x ↦ x - ⌊x / a⌋ * a`. -/
theorem translationInvariantBorel_eq_comap {a : ℝ} (ha : a ≠ 0) :
    translationInvariantBorel a =
      MeasurableSpace.comap (fun x : ℝ ↦ x - ⌊x / a⌋ * a) inferInstance := by
  let r : ℝ → ℝ := fun x ↦ x - ⌊x / a⌋ * a
  have hr_meas : Measurable r := by
    have hfl : Measurable (fun x : ℝ ↦ (⌊x / a⌋ : ℝ)) :=
      (measurable_of_countable (Int.cast : ℤ → ℝ)).comp (measurable_id.div_const a).floor
    exact measurable_id.sub (hfl.mul_const a)
  have hr_per : ∀ x : ℝ, r (x + a) = r x := by
    intro x
    have hdiv : (x + a) / a = x / a + 1 := by
      rw [add_div, div_self ha]
    dsimp [r]
    rw [hdiv, Int.floor_add_one]
    push_cast
    ring
  ext B
  rw [measurableSet_translationInvariantBorel_iff, MeasurableSpace.measurableSet_comap]
  refine ⟨fun ⟨hBm, hBinv⟩ ↦ ⟨B, hBm, ?_⟩, ?_⟩
  · ext x
    change r x ∈ B ↔ x ∈ B
    have hx : r x + (⌊x / a⌋ : ℝ) * a = x := sub_add_cancel x _
    rw [← add_intCast_mul_mem_iff_of_translationInvariant hBinv (r x) ⌊x / a⌋, hx]
  · rintro ⟨C, hCm, rfl⟩
    refine ⟨hr_meas hCm, fun x ↦ ?_⟩
    change r (x + a) ∈ C ↔ r x ∈ C
    rw [hr_per]

/-- For every nonzero `a : ℝ`, the `a`-translation-invariant Borel $\sigma$-algebra on `ℝ` is
countably generated. -/
theorem countablyGenerated_translationInvariantBorel {a : ℝ} (ha : a ≠ 0) :
    @CountablyGenerated ℝ (translationInvariantBorel a) := by
  rw [translationInvariantBorel_eq_comap ha]
  exact CountablyGenerated.comap _

/-- For every nonzero `a : ℝ`, the `a`-translation-invariant Borel $\sigma$-algebra on `ℝ` does not
separate points. -/
theorem not_separatesPoints_translationInvariantBorel {a : ℝ} (ha : a ≠ 0) :
    ¬ @SeparatesPoints ℝ (translationInvariantBorel a) := by
  intro hsep
  have h0a : (0 : ℝ) = a :=
    @SeparatesPoints.separates ℝ (translationInvariantBorel a) hsep 0 a fun B hB h0 ↦ by
      have := (hB.2 0).mpr h0
      simpa using this
  exact ha h0a.symm

/-- For every nonzero `a : ℝ`, the `a`-translation-invariant Borel $\sigma$-algebra on `ℝ` is not
countably separated. -/
theorem not_countablySeparated_translationInvariantBorel {a : ℝ} (ha : a ≠ 0) :
    ¬ @CountablySeparated ℝ (translationInvariantBorel a) := by
  intro hcs
  let _ : MeasurableSpace ℝ := translationInvariantBorel a
  have : MeasurableSingletonClass ℝ := measurableSingletonClass_of_countablySeparated
  exact not_separatesPoints_translationInvariantBorel ha inferInstance

/-- The compact unit interval `[0, 1] ⊆ ℝ`. -/
abbrev UnitInterval : Type := Set.Icc (0 : ℝ) 1

/-- The $\sigma$-algebra on `[0, 1]` generated by all analytic subsets of `[0, 1]`. -/
@[instance_reducible]
def analyticGeneratedUnitInterval : MeasurableSpace UnitInterval :=
  generateFrom {A : Set UnitInterval | AnalyticSet A}

/-- Explicit definitional formula for `analyticGeneratedUnitInterval`. -/
theorem analyticGeneratedUnitInterval_def :
    analyticGeneratedUnitInterval = generateFrom {A : Set UnitInterval | AnalyticSet A} :=
  rfl

/-- The Borel $\sigma$-algebra on `UnitInterval` is coarser than
`analyticGeneratedUnitInterval`. -/
theorem borel_le_analyticGeneratedUnitInterval :
    (inferInstance : MeasurableSpace UnitInterval) ≤ analyticGeneratedUnitInterval := by
  have : PolishSpace UnitInterval := CompactSpace.polishSpace_of_metrizableSpace
  intro B hB
  exact measurableSet_generateFrom hB.analyticSet

/-- The $\sigma$-algebra `analyticGeneratedUnitInterval` generated by the analytic subsets of
`[0, 1]` is countably separated. -/
theorem countablySeparated_analyticGeneratedUnitInterval :
    @CountablySeparated UnitInterval analyticGeneratedUnitInterval :=
  CountablySeparated.mono borel_le_analyticGeneratedUnitInterval

/-- Pullback of Lebesgue measure on `ℝ` to `UnitInterval`. -/
private noncomputable def unitIntervalMeasure : Measure UnitInterval :=
  Measure.comap (Subtype.val : UnitInterval → ℝ) volume

private theorem unitIntervalMeasure_apply {s : Set UnitInterval} (hs : MeasurableSet s) :
    unitIntervalMeasure s = volume ((Subtype.val : UnitInterval → ℝ) '' s) := by
  refine Measure.comap_apply _ Subtype.val_injective (fun t ht ↦ ?_) volume hs
  exact (MeasurableEmbedding.subtype_coe isClosed_Icc.measurableSet).measurableSet_image.mpr ht

private theorem unitIntervalMeasure_univ : unitIntervalMeasure univ = 1 := by
  rw [unitIntervalMeasure_apply MeasurableSet.univ, image_univ, Subtype.range_val, Real.volume_Icc]
  norm_num

private instance : IsFiniteMeasure unitIntervalMeasure :=
  ⟨by rw [unitIntervalMeasure_univ]; exact ENNReal.one_lt_top⟩

private instance : NullSingletonClass unitIntervalMeasure := by
  refine ⟨fun x ↦ ?_⟩
  rw [unitIntervalMeasure_apply (measurableSet_singleton x), image_singleton, measure_singleton]

/-- The $\sigma$-algebra `analyticGeneratedUnitInterval` generated by all analytic subsets of
`[0, 1]` is not countably generated. -/
theorem not_countablyGenerated_analyticGeneratedUnitInterval :
    ¬ @CountablyGenerated UnitInterval analyticGeneratedUnitInterval := by
  have : PolishSpace UnitInterval := CompactSpace.polishSpace_of_metrizableSpace
  have : PolishSpace (ℕ → Bool) := CompactSpace.polishSpace_of_metrizableSpace
  rintro ⟨⟨C, hCc, hCgen⟩⟩
  let C' : Set (Set UnitInterval) := insert ∅ C
  have hC'c : C'.Countable := hCc.insert ∅
  have hC'ne : C'.Nonempty := insert_nonempty ∅ C
  obtain ⟨E, hErange⟩ := hC'c.exists_eq_range hC'ne
  have hgen : analyticGeneratedUnitInterval = generateFrom (range E) := by
    rw [← hErange, MeasurableSpace.generateFrom_insert_empty, ← hCgen]
  have hEnull : ∀ n : ℕ, NullMeasurableSet (E n) unitIntervalMeasure := fun n ↦ by
    have hEm : MeasurableSet[analyticGeneratedUnitInterval] (E n) := by
      rw [hgen]
      exact measurableSet_generateFrom ⟨n, rfl⟩
    exact NullMeasurableSet.of_generateFrom_analyticSet unitIntervalMeasure hEm
  choose B hBm hEB using fun n ↦ hEnull n
  let N : ℕ → Set UnitInterval := fun n ↦ toMeasurable unitIntervalMeasure (E n ∆ B n)
  have hNm : ∀ n, MeasurableSet (N n) := fun n ↦ measurableSet_toMeasurable _ _
  have hN0 : ∀ n, unitIntervalMeasure (N n) = 0 := fun n ↦ by
    rw [measure_toMeasurable, symmDiff_def]
    obtain ⟨h1, h2⟩ := ae_eq_set.mp (hEB n)
    exact measure_union_null h1 h2
  let M : Set UnitInterval := ⋃ n, N n
  have hMm : MeasurableSet M := MeasurableSet.iUnion hNm
  have hM0 : unitIntervalMeasure M = 0 := measure_iUnion_null hN0
  let K : Set UnitInterval := Mᶜ
  have hKm : MeasurableSet K := hMm.compl
  have hKunc : ¬ K.Countable := by
    intro hKc
    have hK0 : unitIntervalMeasure K = 0 := hKc.measure_zero unitIntervalMeasure
    have huniv0 : unitIntervalMeasure univ = 0 := by
      rw [← union_compl_self M]
      exact measure_union_null hM0 hK0
    rw [unitIntervalMeasure_univ] at huniv0
    exact one_ne_zero huniv0
  obtain ⟨f, hfrange, hfcont, hfinj⟩ :=
    hKm.analyticSet.exists_nat_bool_injection_of_not_countable hKunc
  have hpre_eq : ∀ n : ℕ, f ⁻¹' (E n) = f ⁻¹' (B n) := by
    intro n
    ext z
    have hfzK : f z ∈ K := hfrange (mem_range_self z)
    have hfzN : f z ∉ N n := fun hmem ↦ hfzK (mem_iUnion.mpr ⟨n, hmem⟩)
    have hnot_symm : f z ∉ E n ∆ B n := fun hsymm ↦ hfzN (subset_toMeasurable _ _ hsymm)
    simp only [mem_preimage]
    by_contra hiff
    apply hnot_symm
    rw [mem_symmDiff]
    by_cases hzE : f z ∈ E n
    · exact Or.inl ⟨hzE, fun hzB ↦ hiff ⟨fun _ ↦ hzB, fun _ ↦ hzE⟩⟩
    · have hzB : f z ∈ B n := by
        by_contra hnzB
        exact hiff ⟨fun h ↦ False.elim (hzE h), fun h ↦ False.elim (hnzB h)⟩
      exact Or.inr ⟨hzB, hzE⟩
  have hf_meas : @Measurable (ℕ → Bool) UnitInterval inferInstance
      analyticGeneratedUnitInterval f := by
    rw [hgen]
    refine measurable_generateFrom ?_
    rintro _ ⟨n, rfl⟩
    rw [hpre_eq n]
    exact hfcont.measurable (hBm n)
  have hcantor_unc : ¬ (univ : Set (ℕ → Bool)).Countable := by
    rw [countable_univ_iff]
    intro hc
    exact MeasurableSpace.not_countablyGenerated_countableCocountable_nat_bool
      (MeasurableSpace.countablyGenerated_countableCocountable_iff.mpr hc)
  obtain ⟨S, hSsig, hSnpi⟩ :=
    Descriptive.exists_isProjectiveSigma_not_isProjectivePi_of_polish hcantor_unc 1
  have hSan : AnalyticSet S := Descriptive.isProjectiveSigma_one_iff_analyticSet.mp hSsig
  have hSnm : ¬ MeasurableSet S := by
    intro hSm
    apply hSnpi
    rw [Descriptive.isProjectivePi_iff, Descriptive.isProjectiveSigma_one_iff_analyticSet]
    exact hSm.compl.analyticSet
  have himg_an : AnalyticSet (f '' S) := hSan.image_of_continuous hfcont
  have himg_meas : MeasurableSet[analyticGeneratedUnitInterval] (f '' S) :=
    measurableSet_generateFrom himg_an
  have hSpre_meas : MeasurableSet (f ⁻¹' (f '' S)) := hf_meas himg_meas
  rw [preimage_image_eq S hfinj] at hSpre_meas
  exact hSnm hSpre_meas

/-- On any uncountable type `Y`, the countable-cocountable $\sigma$-algebra is neither countably
generated nor countably separated. -/
theorem not_countablyGenerated_and_not_countablySeparated_countableCocountable {Y : Type*}
    (hY : ¬ Countable Y) :
    ¬ @CountablyGenerated Y (countableCocountable Y) ∧
      ¬ @CountablySeparated Y (countableCocountable Y) :=
  ⟨mt countablyGenerated_countableCocountable_iff.mp hY,
    mt countablySeparated_countableCocountable_iff.mp hY⟩

/-! ### Diagonal Measurability and Failure of Product-Intersection Distributivity -/

/-- For any symmetric separator `Set.range A` indexed by `ℕ` on `X`, the diagonal of `X × X` is the
countable intersection of `(A n ×ˢ A n) ∪ (A n)ᶜ ×ˢ (A n)ᶜ`. -/
theorem diagonal_eq_iInter_of_isSymmetricSeparator {X : Type*} {A : ℕ → Set X}
    (hA : IsSymmetricSeparator (range A)) :
    diagonal X = ⋂ n : ℕ, (A n ×ˢ A n) ∪ ((A n)ᶜ ×ˢ (A n)ᶜ) := by
  ext ⟨x, y⟩
  simp only [mem_diagonal_iff, mem_iInter, mem_union, mem_prod, mem_compl_iff]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro rfl n
    by_cases hx : x ∈ A n
    · exact Or.inl ⟨hx, hx⟩
    · exact Or.inr ⟨hx, hx⟩
  · by_contra hne
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := hA hne
    rcases h n with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact hn ⟨fun _ ↦ hy, fun _ ↦ hx⟩
    · exact hn ⟨fun h' ↦ False.elim (hx h'), fun h' ↦ False.elim (hy h')⟩

/-- If a measurable space `m` on `X` is countably separated, then the diagonal `Set.diagonal X` is
measurable in `m.prod m`. -/
theorem measurableSet_diagonal_prod_self_of_countablySeparated {X : Type*} {m : MeasurableSpace X}
    (hm : @CountablySeparated X m) :
    MeasurableSet[m.prod m] (diagonal X) := by
  let _ : MeasurableSpace X := m
  obtain ⟨S, hSc, hSm, hS⟩ :=
    (countablySeparated_iff_exists_countable_isSymmetricSeparator (m := m)).mp hm
  let S' : Set (Set X) := insert ∅ S
  have hS'c : S'.Countable := hSc.insert ∅
  obtain ⟨A, hAeq⟩ := hS'c.exists_eq_range (insert_nonempty ∅ S)
  have hAm : ∀ n, MeasurableSet[m] (A n) := by
    intro n
    have hmem : A n ∈ S' := hAeq ▸ mem_range_self n
    rcases mem_insert_iff.mp hmem with hAn0 | hSmem
    · rw [hAn0]
      exact MeasurableSet.empty
    · exact hSm _ hSmem
  have hAsym : IsSymmetricSeparator (range A) := by
    rw [← hAeq]
    intro x y hxy
    obtain ⟨B, hBS, hB⟩ := hS hxy
    exact ⟨B, mem_insert_of_mem ∅ hBS, hB⟩
  rw [diagonal_eq_iInter_of_isSymmetricSeparator hAsym]
  exact MeasurableSet.iInter fun n ↦
    ((hAm n).prod (hAm n)).union ((hAm n).compl.prod (hAm n).compl)

/-- **Musiał's diagonal criterion**: if the diagonal `Set.diagonal X` belongs to `mH.prod mI` for
two $\sigma$-algebras `mH` and `mI` on `X`, then `mI` is countably separated. -/
theorem countablySeparated_right_of_measurableSet_diagonal_prod {X : Type*}
    (mH mI : MeasurableSpace X) (hΔ : MeasurableSet[mH.prod mI] (diagonal X)) :
    @CountablySeparated X mI := by
  have hprod : mH.prod mI =
      generateFrom (image2 (· ×ˢ ·) {s : Set X | MeasurableSet[mH] s}
        {t : Set X | MeasurableSet[mI] t}) :=
    (@generateFrom_prod X X mH mI).symm
  rw [hprod] at hΔ
  obtain ⟨R, hRsub, hRc, hΔR⟩ := hΔ.exists_countable_subset_generateFrom
  choose! u hu v hv huv using fun w (hw : w ∈ R) ↦ hRsub hw
  let S : Set (Set X) := v '' R
  have hSc : S.Countable := hRc.image v
  have hSm : ∀ A ∈ S, MeasurableSet[mI] A := by
    rintro _ ⟨w, hw, rfl⟩
    exact hv w hw
  have hle : generateFrom R ≤ mH.prod (generateFrom S) := by
    refine generateFrom_le fun w hw ↦ ?_
    rw [← huv w hw]
    exact @MeasurableSet.prod X X mH (generateFrom S) (u w) (v w) (hu w hw)
      (measurableSet_generateFrom (mem_image_of_mem v hw))
  have hΔS : MeasurableSet[mH.prod (generateFrom S)] (diagonal X) := hle _ hΔR
  refine (@countablySeparated_iff_exists_countable_isSymmetricSeparator X mI).mpr
    ⟨S, hSc, hSm, fun x y hxy ↦ ?_⟩
  have hsec_meas : MeasurableSet[generateFrom S] (Prod.mk x ⁻¹' diagonal X) := by
    have hmk : @Measurable X (X × X) (generateFrom S) (mH.prod (generateFrom S)) (Prod.mk x) :=
      let _ : MeasurableSpace X := generateFrom S
      (@measurable_const X X mH (generateFrom S) x).prodMk
        (@measurable_id X (generateFrom S))
    exact hmk hΔS
  have hsec_eq : Prod.mk x ⁻¹' diagonal X = ({x} : Set X) := by
    ext z
    simp [mem_diagonal_iff, eq_comm]
  rw [hsec_eq] at hsec_meas
  by_contra! hall
  have hmem := (forall_generateFrom_mem_iff_mem_iff.mpr hall) {x} hsec_meas
  exact hxy (mem_singleton_iff.mp (hmem.mp (mem_singleton x))).symm

/-- If two $\sigma$-algebras `mB` and `mD` on `X` are countably separated while their intersection
`mB ⊓ mD` is not countably separated, then `X` is uncountable. -/
theorem not_countable_of_countablySeparated_not_inf {X : Type*} {mB mD : MeasurableSpace X}
    (hB : @CountablySeparated X mB) (hD : @CountablySeparated X mD)
    (hBD : ¬ @MeasurableSpace.CountablySeparated X (mB ⊓ mD)) :
    ¬ Countable X := by
  intro hc
  have hsingB : @MeasurableSingletonClass X mB :=
    @measurableSingletonClass_of_countablySeparated X mB hB
  have hsingD : @MeasurableSingletonClass X mD :=
    @measurableSingletonClass_of_countablySeparated X mD hD
  let _ : MeasurableSpace X := mB ⊓ mD
  have hsingBD : MeasurableSingletonClass X :=
    ⟨fun x ↦ ⟨@measurableSet_singleton X mB hsingB x, @measurableSet_singleton X mD hsingD x⟩⟩
  have : SeparatesPoints X := inferInstance
  have : CountablyGenerated X := inferInstance
  exact hBD inferInstance

/-- Whenever `mB` and `mD` are countably separated $\sigma$-algebras on `X` whose intersection
`mB ⊓ mD` is not countably separated, distributivity of products over intersections fails for
`mA = mD ⊔ mB`:
`((mD ⊔ mB).prod mB) ⊓ ((mD ⊔ mB).prod mD) ≠ (mD ⊔ mB).prod (mD ⊓ mB)`. -/
theorem sup_prod_inf_ne_of_not_countablySeparated_inf {X : Type*} {mB mD : MeasurableSpace X}
    (hB : @CountablySeparated X mB) (hD : @CountablySeparated X mD)
    (hBD : ¬ @CountablySeparated X (mB ⊓ mD)) :
    ((mD ⊔ mB).prod mB) ⊓ ((mD ⊔ mB).prod mD) ≠ (mD ⊔ mB).prod (mD ⊓ mB) := by
  intro heq
  have hΔB : MeasurableSet[(mD ⊔ mB).prod mB] (diagonal X) :=
    MeasurableSpace.prod_mono le_sup_right le_rfl _
      (measurableSet_diagonal_prod_self_of_countablySeparated hB)
  have hΔD : MeasurableSet[(mD ⊔ mB).prod mD] (diagonal X) :=
    MeasurableSpace.prod_mono le_sup_left le_rfl _
      (measurableSet_diagonal_prod_self_of_countablySeparated hD)
  have hΔlhs : MeasurableSet[((mD ⊔ mB).prod mB) ⊓ ((mD ⊔ mB).prod mD)] (diagonal X) :=
    ⟨hΔB, hΔD⟩
  rw [heq] at hΔlhs
  have hcs_DB : @CountablySeparated X (mD ⊓ mB) :=
    countablySeparated_right_of_measurableSet_diagonal_prod (mD ⊔ mB) (mD ⊓ mB) hΔlhs
  rw [inf_comm] at hcs_DB
  exact hBD hcs_DB

end Papers.arxiv_2208_01428

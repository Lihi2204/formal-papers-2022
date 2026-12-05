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

import Mathlib.Analysis.Real.Cardinality
import TauCeti.MeasureTheory.Constructions.Polish.Analytic
import TauCeti.MeasureTheory.MeasurableSpace.CountablyGenerated
import TauCeti.MeasureTheory.MeasurableSpace.Graph

/-!
# Distributivity of Product $\sigma$-Algebras and Blackwell Spaces

This module formalizes the theory of set-theoretic atoms of $\sigma$-algebras, analytic measurable
spaces, Blackwell and strongly Blackwell spaces, atoms of product $\sigma$-algebras, and the
atom-theoretic characterization of distributivity of product $\sigma$-algebras over binary
intersections, proved unconditionally under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2208_01428.IsSigmaAtom`, `Papers.arxiv_2208_01428.IsSigmaAtom.disjoint`,
  `Papers.arxiv_2208_01428.IsAtomicSigmaAlgebra`,
  `Papers.arxiv_2208_01428.isSigmaAtom_singleton_countableCocountable`,
  `Papers.arxiv_2208_01428.isAtomicSigmaAlgebra_countableCocountable`: minimal nonempty
  measurable sets (atoms) of a $\sigma$-algebra, pairwise disjointness of distinct atoms, atomic
  $\sigma$-algebras, bridges to `measurableAtom` on countably generated spaces, and atomicity of
  the countable-cocountable $\sigma$-algebra.
- `Papers.arxiv_2208_01428.isAnalyticSubsetUnitInterval_iff`,
  `Papers.arxiv_2208_01428.IsAnalyticMeasurableSpace`,
  `Papers.arxiv_2208_01428.isAnalyticMeasurableSpace_of_analyticSet_unitInterval`,
  `Papers.arxiv_2208_01428.isAnalyticMeasurableSpace_of_standardBorelSpace`: analytic subsets of
  $[0, 1]$ as continuous images of Polish spaces and analytic measurable spaces.
- `Papers.arxiv_2208_01428.eq_of_isAnalyticMeasurableSpace_of_atoms_eq`: the Blackwell–Mackey
  theorem showing that any two countably generated sub-$\sigma$-algebras of an analytic measurable
  space having the same atoms coincide, proved via Boolean coordinate maps and Lusin's First
  Separation Theorem.
- `Papers.arxiv_2208_01428.IsBlackwellSpace`,
  `Papers.arxiv_2208_01428.IsLiteralBlackwellSpace`,
  `Papers.arxiv_2208_01428.countable_of_isLiteralBlackwellSpace`,
  `Papers.arxiv_2208_01428.not_isLiteralBlackwellSpace_unitInterval`,
  `Papers.arxiv_2208_01428.IsStronglyBlackwellSpace`: Blackwell and strongly Blackwell spaces,
  the hierarchy `IsAnalyticMeasurableSpace → IsStronglyBlackwellSpace → IsBlackwellSpace`, unit
  interval and analytic subspace instances, and the counterexample to the literal unguarded wording
  of Blackwell spaces on $[0, 1]$.
- `Papers.arxiv_2208_01428.IsCartesianProduct`,
  `Papers.arxiv_2208_01428.IsSigmaAtom.prod`,
  `Papers.arxiv_2208_01428.isAtomicSigmaAlgebra_prod`,
  `Papers.arxiv_2208_01428.exists_isSigmaAtom_eq_prod_of_isSigmaAtom_prod`,
  `Papers.arxiv_2208_01428.isCartesianProduct_of_isSigmaAtom_prod`: products of atomic
  $\sigma$-algebras are atomic and their atoms are Cartesian products of factor atoms.
- `Papers.arxiv_2208_01428.atoms_eq_of_prod_inf_eq`,
  `Papers.arxiv_2208_01428.atoms_isCartesianProduct_of_atoms_eq`,
  `Papers.arxiv_2208_01428.prod_inf_eq_of_atoms_isCartesianProduct_of_sub_stronglyBlackwell`,
  `Papers.arxiv_2208_01428.prod_inf_eq_of_atoms_isCartesianProduct_of_stronglyBlackwell`,
  `Papers.arxiv_2208_01428.prod_inf_eq_of_atoms_isCartesianProduct`,
  `Papers.arxiv_2208_01428.prod_inf_eq_tfae`: characterization of
  $(\mathcal{A} \otimes \mathcal{F}) \cap (\mathcal{A} \otimes \mathcal{G}) =
  \mathcal{A} \otimes (\mathcal{F} \cap \mathcal{G})$ via equality of atoms and Cartesian-product
  structure of atoms on strongly Blackwell spaces, together with a concrete non-degenerate witness
  on $[0, 1] \times [0, 1]$ with non-comparable sub-$\sigma$-algebras of uncountable atom-set
  intersection.

## Source correspondence

`main.tex` (arXiv:2208.01428v1, Sections 2 and 4):
- Section 2 (line 223, countable-cocountable $\sigma$-algebra remark):
  `isSigmaAtom_singleton_countableCocountable`, `isAtomicSigmaAlgebra_countableCocountable`.
- Definition 4.1(i)–(ii) (, lines 352–361): `IsSigmaAtom`,
  `IsSigmaAtom.disjoint`, `IsAtomicSigmaAlgebra`, `IsSigmaAtom.eq_measurableAtom`,
  `isSigmaAtom_measurableAtom_of_countablyGenerated`,
  `isAtomicSigmaAlgebra_of_countablyGenerated`, `setOf_isSigmaAtom_eq_range_measurableAtom`.
- Definition 4.2(i)–(ii) (, lines 363–372):
  `isAnalyticSubsetUnitInterval_iff`, `IsAnalyticMeasurableSpace`,
  `isAnalyticMeasurableSpace_of_analyticSet_unitInterval`.
- Lemma 4.3 (, lines 377–379):
  `eq_of_isAnalyticMeasurableSpace_of_atoms_eq`.
- Definition 4.4(i)–(ii) (, lines 384–391): `IsBlackwellSpace`,
  `isBlackwellSpace_iff_forall_countablySeparated`, `IsLiteralBlackwellSpace`,
  `IsStronglyBlackwellSpace`, `IsAnalyticMeasurableSpace.isStronglyBlackwellSpace`,
  `IsStronglyBlackwellSpace.isBlackwellSpace`, `isStronglyBlackwellSpace_unitInterval`,
  `isBlackwellSpace_unitInterval`, `isBlackwellSpace_of_analyticSet_unitInterval`.
- Lemma 4.5 (, lines 403–408): `IsCartesianProduct`, `IsSigmaAtom.prod`,
  `isAtomicSigmaAlgebra_prod`, `exists_isSigmaAtom_eq_prod_of_isSigmaAtom_prod`,
  `isCartesianProduct_of_isSigmaAtom_prod`.
- Theorem 4.6 (lines 410–421; note the minor carrier typo $(X, \mathcal{M})$ for
  $(X \times U, \mathcal{M})$ on line 416): `atoms_eq_of_prod_inf_eq`,
  `atoms_isCartesianProduct_of_atoms_eq`,
  `prod_inf_eq_of_atoms_isCartesianProduct_of_sub_stronglyBlackwell`,
  `prod_inf_eq_of_atoms_isCartesianProduct_of_stronglyBlackwell`,
  `prod_inf_eq_of_atoms_isCartesianProduct`, `prod_inf_eq_tfae`,
  `unitIntervalFoldWitness_satisfies_hypotheses_and_distributes`.

## Formalization Notes

In Definition 4.4(i) (`main.tex` line 388, arXiv:2208.01428v1), a countably generated and
separated measurable space $(Y, \mathcal{C})$ is literally called Blackwell if "the only separated
sub-$\sigma$-algebra of $\mathcal{C}$ is itself", omitting "countably generated" (or equivalently
"countably separated", as used by the authors themselves in Example 3.5(b), line 334, and in
Blackwell (1956) and Bhaskara Rao & Rao (1981), Proposition 5). On any uncountable space $(Y,
\mathcal{C})$, the countable-cocountable $\sigma$-algebra is a separated sub-$\sigma$-algebra of
$\mathcal{C}$ that is not countably generated, so the literal condition forces $Y$ to be countable
(`countable_of_isLiteralBlackwellSpace`) and fails on $([0, 1], \mathcal{B}([0, 1]))$
(`not_isLiteralBlackwellSpace_unitInterval`, witnessed by `countableCocountable_unitInterval_lt`).
`IsBlackwellSpace` formalizes the standard repaired definition requiring the sub-$\sigma$-algebra
to be countably generated (equivalently countably separated,
`isBlackwellSpace_iff_forall_countablySeparated`). See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2208_01428

open Set Function MeasureTheory MeasurableSpace

/-! ### Atoms and atomic $\sigma$-algebras -/

/-- A subset $K \subseteq Y$ is a set-theoretic atom of a $\sigma$-algebra $m$ on $Y$ if $K$ is
$m$-measurable, nonempty, and minimal among nonempty $m$-measurable subsets under inclusion. -/
def IsSigmaAtom {Y : Type*} (m : MeasurableSpace Y) (K : Set Y) : Prop :=
  MeasurableSet[m] K ∧ K.Nonempty ∧
    ∀ L : Set Y, MeasurableSet[m] L → L.Nonempty → L ⊆ K → L = K

/-- Explicit equation unfolding `IsSigmaAtom`. -/
theorem isSigmaAtom_def {Y : Type*} (m : MeasurableSpace Y) (K : Set Y) :
    IsSigmaAtom m K =
      (MeasurableSet[m] K ∧ K.Nonempty ∧
        ∀ L : Set Y, MeasurableSet[m] L → L.Nonempty → L ⊆ K → L = K) :=
  rfl

/-- Equivalence unfolding `IsSigmaAtom`. -/
@[simp, grind =]
theorem isSigmaAtom_iff {Y : Type*} {m : MeasurableSpace Y} {K : Set Y} :
    IsSigmaAtom m K ↔
      MeasurableSet[m] K ∧ K.Nonempty ∧
        ∀ L : Set Y, MeasurableSet[m] L → L.Nonempty → L ⊆ K → L = K :=
  Iff.rfl

/-- Every $m$-measurable set either contains a given $m$-atom $K$ or is disjoint from $K$. -/
theorem IsSigmaAtom.subset_or_disjoint {Y : Type*} {m : MeasurableSpace Y} {K E : Set Y}
    (hK : IsSigmaAtom m K) (hE : MeasurableSet[m] E) : K ⊆ E ∨ Disjoint E K := by
  rcases (E ∩ K).eq_empty_or_nonempty with hemp | hne
  · exact Or.inr (disjoint_iff_inter_eq_empty.mpr hemp)
  · have hEK : E ∩ K = K := hK.2.2 (E ∩ K) (hE.inter hK.1) hne inter_subset_right
    exact Or.inl (hEK ▸ inter_subset_left)

/-- Any two distinct atoms of the same $\sigma$-algebra are disjoint. -/
theorem IsSigmaAtom.disjoint {Y : Type*} {m : MeasurableSpace Y} {K₁ K₂ : Set Y}
    (h₁ : IsSigmaAtom m K₁) (h₂ : IsSigmaAtom m K₂) (hne : K₁ ≠ K₂) : Disjoint K₁ K₂ := by
  rw [disjoint_iff_inter_eq_empty]
  by_contra h
  obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.mpr h
  have heq₁ : K₁ ∩ K₂ = K₁ := h₁.2.2 (K₁ ∩ K₂) (h₁.1.inter h₂.1) ⟨y, hy⟩ inter_subset_left
  have heq₂ : K₁ ∩ K₂ = K₂ := h₂.2.2 (K₁ ∩ K₂) (h₁.1.inter h₂.1) ⟨y, hy⟩ inter_subset_right
  exact hne (heq₁.symm.trans heq₂)

/-- A $\sigma$-algebra $m$ on $Y$ is atomic if $Y$ equals the union of all $m$-atoms. -/
def IsAtomicSigmaAlgebra {Y : Type*} (m : MeasurableSpace Y) : Prop :=
  ⋃₀ {K : Set Y | IsSigmaAtom m K} = Set.univ

/-- Explicit equation unfolding `IsAtomicSigmaAlgebra`. -/
theorem isAtomicSigmaAlgebra_def {Y : Type*} (m : MeasurableSpace Y) :
    IsAtomicSigmaAlgebra m = (⋃₀ {K : Set Y | IsSigmaAtom m K} = Set.univ) :=
  rfl

/-- Equivalence unfolding `IsAtomicSigmaAlgebra`. -/
@[simp, grind =]
theorem isAtomicSigmaAlgebra_iff {Y : Type*} {m : MeasurableSpace Y} :
    IsAtomicSigmaAlgebra m ↔ ⋃₀ {K : Set Y | IsSigmaAtom m K} = Set.univ :=
  Iff.rfl

/-- A $\sigma$-algebra $m$ on $Y$ is atomic if and only if every point of $Y$ belongs to some
$m$-atom. -/
theorem isAtomicSigmaAlgebra_iff_forall_exists_mem {Y : Type*} {m : MeasurableSpace Y} :
    IsAtomicSigmaAlgebra m ↔ ∀ y : Y, ∃ K : Set Y, IsSigmaAtom m K ∧ y ∈ K := by
  rw [isAtomicSigmaAlgebra_iff, eq_univ_iff_forall]
  simp only [mem_sUnion, mem_ofPred_eq]

/-- Any $m$-atom $K$ containing a point $y$ coincides with the measurable atom
`@measurableAtom Y m y`. -/
theorem IsSigmaAtom.eq_measurableAtom {Y : Type*} {m : MeasurableSpace Y} {K : Set Y}
    (hK : IsSigmaAtom m K) {y : Y} (hy : y ∈ K) : K = @measurableAtom Y m y := by
  let _ : MeasurableSpace Y := m
  refine Subset.antisymm (fun z hz ↦ ?_) (measurableAtom_subset hK.1 hy)
  simp only [measurableAtom, mem_iInter]
  intro s hys hs
  have heq : s ∩ K = K := hK.2.2 (s ∩ K) (hs.inter hK.1) ⟨y, hys, hy⟩ inter_subset_right
  exact (heq ▸ hz).1

/-- In a countably generated measurable space, the measurable atom `@measurableAtom Y m y` of
every point $y \in Y$ is a set-theoretic atom of $m$. -/
theorem isSigmaAtom_measurableAtom_of_countablyGenerated {Y : Type*} (m : MeasurableSpace Y)
    [hcg : @MeasurableSpace.CountablyGenerated Y m] (y : Y) :
    IsSigmaAtom m (@measurableAtom Y m y) := by
  let _ : MeasurableSpace Y := m
  refine ⟨measurableSet_measurableAtom y, ⟨y, mem_measurableAtom_self y⟩, ?_⟩
  rintro L hLm ⟨z, hz⟩ hsub
  have heq : measurableAtom z = measurableAtom y := measurableAtom_eq_of_mem (hsub hz)
  exact Subset.antisymm hsub (heq ▸ measurableAtom_subset hLm hz)

/-- Every countably generated $\sigma$-algebra is atomic. -/
theorem isAtomicSigmaAlgebra_of_countablyGenerated {Y : Type*} (m : MeasurableSpace Y)
    [hcg : @MeasurableSpace.CountablyGenerated Y m] : IsAtomicSigmaAlgebra m :=
  isAtomicSigmaAlgebra_iff_forall_exists_mem.mpr fun y ↦
    ⟨@measurableAtom Y m y, isSigmaAtom_measurableAtom_of_countablyGenerated m y,
      @mem_measurableAtom_self Y m y⟩

/-- In a countably generated $\sigma$-algebra $m$, the collection of $m$-atoms coincides with the
range of `@measurableAtom Y m`. -/
theorem setOf_isSigmaAtom_eq_range_measurableAtom {Y : Type*} (m : MeasurableSpace Y)
    [hcg : @MeasurableSpace.CountablyGenerated Y m] :
    {K : Set Y | IsSigmaAtom m K} = Set.range (@measurableAtom Y m) := by
  ext K
  simp only [mem_ofPred_eq, mem_range]
  refine ⟨fun hK ↦ ?_, ?_⟩
  · obtain ⟨y, hy⟩ := hK.2.1
    exact ⟨y, (hK.eq_measurableAtom hy).symm⟩
  · rintro ⟨y, rfl⟩
    exact isSigmaAtom_measurableAtom_of_countablyGenerated m y

/-- Every singleton `{y}` is a set-theoretic atom of the countable-cocountable $\sigma$-algebra on
`Y`. -/
theorem isSigmaAtom_singleton_countableCocountable (Y : Type*) (y : Y) :
    IsSigmaAtom (MeasurableSpace.countableCocountable Y) {y} := by
  refine ⟨MeasurableSpace.measurableSet_countableCocountable_iff.mpr
      (Or.inl (Set.countable_singleton y)),
    Set.singleton_nonempty y, fun L _ hLne hLsub ↦ ?_⟩
  obtain ⟨z, hz⟩ := hLne
  have hzy : z = y := Set.mem_singleton_iff.mp (hLsub hz)
  exact Set.Subset.antisymm hLsub (Set.singleton_subset_iff.mpr (hzy ▸ hz))

/-- The countable-cocountable $\sigma$-algebra on any type `Y` is atomic. -/
theorem isAtomicSigmaAlgebra_countableCocountable (Y : Type*) :
    IsAtomicSigmaAlgebra (MeasurableSpace.countableCocountable Y) :=
  isAtomicSigmaAlgebra_iff_forall_exists_mem.mpr fun y ↦
    ⟨{y}, isSigmaAtom_singleton_countableCocountable Y y, Set.mem_singleton y⟩

/-! ### Analytic subsets of $[0, 1]$ and analytic measurable spaces -/

/-- The closed unit interval $[0, 1] \subseteq \mathbb{R}$ is a Polish space. -/
private theorem polishSpace_unitInterval : PolishSpace (Set.Icc (0 : ℝ) 1) :=
  isClosed_Icc.polishSpace

/-- The closed unit interval $[0, 1] \subseteq \mathbb{R}$ is a standard Borel space. -/
private theorem standardBorelSpace_unitInterval : StandardBorelSpace (Set.Icc (0 : ℝ) 1) := by
  have : PolishSpace (Set.Icc (0 : ℝ) 1) := polishSpace_unitInterval
  infer_instance

/-- The closed unit interval $[0, 1] \subseteq \mathbb{R}$ is uncountable. -/
private theorem not_countable_unitInterval : ¬ Countable (Set.Icc (0 : ℝ) 1) := by
  rw [Set.countable_coe_iff, Cardinal.Real.Icc_countable_iff]
  norm_num

/-- A subset $A$ of the unit interval $[0, 1]$ is analytic if and only if it is the continuous
image of some Polish space. -/
theorem isAnalyticSubsetUnitInterval_iff {A : Set (Set.Icc (0 : ℝ) 1)} :
    MeasureTheory.AnalyticSet A ↔
      ∃ (P : Type) (tP : TopologicalSpace P) (_ : @PolishSpace P tP)
        (f : P → Set.Icc (0 : ℝ) 1), @Continuous P _ tP _ f ∧ Set.range f = A :=
  MeasureTheory.analyticSet_iff_exists_polishSpace_range

/-- A measurable space $Y$ is an analytic measurable space if its $\sigma$-algebra is countably
generated, contains all singletons, and $Y$ is measurably isomorphic to an analytic subset of the
closed unit interval $[0, 1]$. -/
def IsAnalyticMeasurableSpace (Y : Type*) [MeasurableSpace Y] : Prop :=
  MeasurableSpace.CountablyGenerated Y ∧ MeasurableSingletonClass Y ∧
    ∃ A : Set (Set.Icc (0 : ℝ) 1), MeasureTheory.AnalyticSet A ∧ Nonempty (Y ≃ᵐ A)

/-- Explicit equation unfolding `IsAnalyticMeasurableSpace`. -/
theorem isAnalyticMeasurableSpace_def (Y : Type*) [MeasurableSpace Y] :
    IsAnalyticMeasurableSpace Y =
      (MeasurableSpace.CountablyGenerated Y ∧ MeasurableSingletonClass Y ∧
        ∃ A : Set (Set.Icc (0 : ℝ) 1), MeasureTheory.AnalyticSet A ∧ Nonempty (Y ≃ᵐ A)) :=
  rfl

/-- Equivalence unfolding `IsAnalyticMeasurableSpace`. -/
@[simp, grind =]
theorem isAnalyticMeasurableSpace_iff {Y : Type*} [MeasurableSpace Y] :
    IsAnalyticMeasurableSpace Y ↔
      MeasurableSpace.CountablyGenerated Y ∧ MeasurableSingletonClass Y ∧
        ∃ A : Set (Set.Icc (0 : ℝ) 1), MeasureTheory.AnalyticSet A ∧ Nonempty (Y ≃ᵐ A) :=
  Iff.rfl

/-- Every analytic subset $A \subseteq [0, 1]$, equipped with the subspace Borel
$\sigma$-algebra, is an analytic measurable space. -/
theorem isAnalyticMeasurableSpace_of_analyticSet_unitInterval
    {A : Set (Set.Icc (0 : ℝ) 1)} (hA : MeasureTheory.AnalyticSet A) :
    IsAnalyticMeasurableSpace A :=
  ⟨inferInstance, inferInstance, A, hA, ⟨MeasurableEquiv.refl A⟩⟩

/-- Every standard Borel space is an analytic measurable space. -/
theorem isAnalyticMeasurableSpace_of_standardBorelSpace {Y : Type*} [MeasurableSpace Y]
    [StandardBorelSpace Y] : IsAnalyticMeasurableSpace Y := by
  have : PolishSpace (Set.Icc (0 : ℝ) 1) := polishSpace_unitInterval
  refine ⟨inferInstance, inferInstance, ?_⟩
  by_cases hY : Countable Y
  · obtain ⟨j, hj⟩ := exists_injective_nat Y
    let k : ℕ → Set.Icc (0 : ℝ) 1 := fun n ↦
      ⟨1 / ((n : ℝ) + 2), ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩⟩
    have hk : Injective k := by
      intro m n hmn
      have hval : (((m : ℝ) + 2)⁻¹ : ℝ) = ((n : ℝ) + 2)⁻¹ := by
        simpa [k, one_div] using congrArg Subtype.val hmn
      have heq : (m : ℝ) + 2 = (n : ℝ) + 2 := inv_inj.mp hval
      have hcast : (m : ℝ) = (n : ℝ) := by linarith
      exact Nat.cast_injective hcast
    let f : Y → Set.Icc (0 : ℝ) 1 := k ∘ j
    have hf : Injective f := hk.comp hj
    have hcnt : (Set.range f).Countable := Set.countable_range f
    have hA_an : MeasureTheory.AnalyticSet (Set.range f) := hcnt.measurableSet.analyticSet
    have : Countable (Set.range f) := hcnt.to_subtype
    refine ⟨Set.range f, hA_an, ⟨⟨Equiv.ofInjective f hf, .of_discrete, .of_discrete⟩⟩⟩
  · let e : Y ≃ᵐ Set.Icc (0 : ℝ) 1 :=
      PolishSpace.measurableEquivOfNotCountable hY not_countable_unitInterval
    exact ⟨Set.univ, isClosed_univ.analyticSet,
      ⟨e.trans (MeasurableEquiv.Set.univ (Set.Icc (0 : ℝ) 1)).symm⟩⟩

/-! ### The Blackwell–Mackey Theorem -/

/-- Auxiliary transport characterization: for a bijection $e : Y \simeq A$, a set $L \subseteq A$
is measurable in `m.comap e.symm` if and only if $e^{-1}(L)$ is $m$-measurable. -/
private theorem measurableSet_comap_symm_iff {Y A : Type*} (m : MeasurableSpace Y) (e : Y ≃ A)
    {L : Set A} :
    MeasurableSet[m.comap e.symm] L ↔ MeasurableSet[m] (e ⁻¹' L) := by
  rw [MeasurableSpace.measurableSet_comap]
  refine ⟨?_, fun h ↦ ⟨e ⁻¹' L, h, e.symm_preimage_preimage L⟩⟩
  rintro ⟨S, hS, rfl⟩
  have hpre : e ⁻¹' (e.symm ⁻¹' S) = S := by
    ext y
    simp
  rwa [hpre]

/-- Auxiliary transport characterization: a bijection $e : Y \simeq A$ identifies atoms of
`m.comap e.symm` with images of $m$-atoms. -/
private theorem isSigmaAtom_comap_symm_iff {Y A : Type*} (m : MeasurableSpace Y) (e : Y ≃ A)
    {L : Set A} :
    IsSigmaAtom (m.comap e.symm) L ↔ IsSigmaAtom m (e ⁻¹' L) := by
  simp only [isSigmaAtom_iff, measurableSet_comap_symm_iff]
  refine and_congr_right fun _ ↦ ?_
  have hne_iff : L.Nonempty ↔ (e ⁻¹' L).Nonempty :=
    ⟨fun ⟨a, ha⟩ ↦ ⟨e.symm a, by simpa using ha⟩, fun ⟨y, hy⟩ ↦ ⟨e y, hy⟩⟩
  refine and_congr hne_iff ⟨fun h N hNm hNne hNsub ↦ ?_, fun h M hMm hMne hMsub ↦ ?_⟩
  · have hMN : e '' N ⊆ L := image_subset_iff.mpr hNsub
    have heq : e '' N = L := h (e '' N) (by simpa [e.preimage_image] using hNm)
      (hNne.image e) hMN
    simpa [e.preimage_image] using congrArg (preimage e) heq
  · have hpre_ne : (e ⁻¹' M).Nonempty :=
      let ⟨a, ha⟩ := hMne
      ⟨e.symm a, by simpa using ha⟩
    have heq : e ⁻¹' M = e ⁻¹' L := h (e ⁻¹' M) hMm hpre_ne (preimage_mono hMsub)
    simpa [e.image_preimage] using congrArg (image e) heq

/-- On an analytic subset $A \subseteq [0, 1]$, any countable family $S$ of subspace-Borel sets is
generated by a map $g : A \to (\mathbb{N} \to \mathrm{Bool})$ that sends every subspace-Borel set
$T \subseteq A$ to an analytic subset of $\mathbb{N} \to \mathrm{Bool}$. -/
private theorem exists_comap_nat_bool_analyticSet_image
    {A : Set (Set.Icc (0 : ℝ) 1)} (hA : MeasureTheory.AnalyticSet A)
    {S : Set (Set A)} (hSc : S.Countable) (hS_meas : ∀ s ∈ S, MeasurableSet s) :
    ∃ g : A → ℕ → Bool,
      MeasurableSpace.comap g inferInstance = generateFrom S ∧
      ∀ T : Set A, MeasurableSet T → MeasureTheory.AnalyticSet (g '' T) := by
  have : PolishSpace (Set.Icc (0 : ℝ) 1) := polishSpace_unitInterval
  have : PolishSpace (Set.Icc (0 : ℝ) 1 × (ℕ → Bool)) := ⟨⟩
  obtain ⟨g, hg_meas, hg_comap⟩ := hSc.exists_measurable_comap_eq_generateFrom hS_meas
  have hcoord : ∀ n : ℕ, ∃ C : Set (Set.Icc (0 : ℝ) 1),
      MeasurableSet C ∧ ((↑) : A → Set.Icc (0 : ℝ) 1) ⁻¹' C = {a : A | g a n = true} := by
    intro n
    have hm : MeasurableSet {a : A | g a n = true} :=
      ((measurable_pi_apply n).comp hg_meas) (measurableSet_singleton true)
    exact MeasurableSpace.measurableSet_comap.mp hm
  choose C hC_meas hC_pre using hcoord
  classical
  let gExt : Set.Icc (0 : ℝ) 1 → ℕ → Bool := fun x n ↦ decide (x ∈ C n)
  have hgExt_meas : Measurable gExt := by
    rw [measurable_pi_iff]
    intro n
    refine measurable_to_bool ?_
    convert hC_meas n
    ext x
    simp [gExt]
  have hgExt_eq : ∀ a : A, gExt a.1 = g a := by
    intro a
    funext n
    have hmem := Set.ext_iff.mp (hC_pre n) a
    simp only [mem_preimage, mem_ofPred_eq] at hmem
    cases hgan : g a n <;> simp [gExt, hmem, hgan]
  have hgraph_an : MeasureTheory.AnalyticSet gExt.graph :=
    hgExt_meas.measurableSet_graph.analyticSet
  refine ⟨g, hg_comap, fun T hT ↦ ?_⟩
  obtain ⟨U, hU_meas, hU_pre⟩ := MeasurableSpace.measurableSet_comap.mp hT
  have hcoe_eq : ((↑) : A → Set.Icc (0 : ℝ) 1) '' T = A ∩ U := by
    rw [← hU_pre, Subtype.image_preimage_coe, inter_comm]
  have hcoe_an : MeasureTheory.AnalyticSet (((↑) : A → Set.Icc (0 : ℝ) 1) '' T) := by
    rw [hcoe_eq]
    exact hA.inter_measurableSet hU_meas
  have hrel_eq : g '' T = SetRel.image gExt.graph (((↑) : A → Set.Icc (0 : ℝ) 1) '' T) := by
    ext b
    simp only [mem_image, SetRel.mem_image, mem_graph]
    refine ⟨?_, ?_⟩
    · rintro ⟨a, haT, rfl⟩
      exact ⟨a.1, ⟨a, haT, rfl⟩, hgExt_eq a⟩
    · rintro ⟨_, ⟨a, haT, rfl⟩, hb⟩
      exact ⟨a, haT, (hgExt_eq a).symm.trans hb⟩
  rw [hrel_eq]
  exact hgraph_an.relImage hcoe_an

/-- Core inclusion for the Blackwell–Mackey theorem directly on an analytic subspace
$A \subseteq [0, 1]$ equipped with its subspace Borel $\sigma$-algebra. -/
private theorem le_of_analyticSet_unitInterval_of_atoms_eq
    {A : Set (Set.Icc (0 : ℝ) 1)} (hA : MeasureTheory.AnalyticSet A)
    {mW mV : MeasurableSpace A}
    (hWC : mW ≤ Subtype.instMeasurableSpace)
    (hVC : mV ≤ Subtype.instMeasurableSpace)
    (hW_cg : @MeasurableSpace.CountablyGenerated A mW)
    (hV_cg : @MeasurableSpace.CountablyGenerated A mV)
    (hatoms : {K : Set A | IsSigmaAtom mW K} = {K : Set A | IsSigmaAtom mV K}) :
    mW ≤ mV := by
  intro E hEW
  obtain ⟨S, hSc, hSV⟩ := hV_cg.isCountablyGenerated
  have hS_meas : ∀ s ∈ S, @MeasurableSet A Subtype.instMeasurableSpace s := fun s hs ↦
    hVC s (hSV ▸ measurableSet_generateFrom hs)
  obtain ⟨g, hg_comap, himg_an⟩ := exists_comap_nat_bool_analyticSet_image hA hSc hS_meas
  have hmV_eq : mV = MeasurableSpace.comap g inferInstance := hSV.trans hg_comap.symm
  have hE_an : MeasureTheory.AnalyticSet (g '' E) := himg_an E (hWC E hEW)
  have hEc_an : MeasureTheory.AnalyticSet (g '' Eᶜ) := himg_an Eᶜ (hWC Eᶜ hEW.compl)
  have hdisj : Disjoint (g '' E) (g '' Eᶜ) := by
    rw [disjoint_iff_inter_eq_empty]
    by_contra hne
    obtain ⟨b, ⟨a₁, ha₁E, rfl⟩, ⟨a₂, ha₂Ec, hga₂⟩⟩ := nonempty_iff_ne_empty.mpr hne
    have ha₂_atomV : a₂ ∈ @measurableAtom A mV a₁ := by
      simp only [measurableAtom, mem_iInter]
      intro T ha₁T hTV
      rw [hmV_eq, MeasurableSpace.measurableSet_comap] at hTV
      obtain ⟨Q, _, rfl⟩ := hTV
      change g a₂ ∈ Q
      rwa [hga₂]
    have hatomW_in_V : IsSigmaAtom mV (@measurableAtom A mW a₁) := by
      have hw : @measurableAtom A mW a₁ ∈ {K : Set A | IsSigmaAtom mW K} :=
        isSigmaAtom_measurableAtom_of_countablyGenerated mW a₁
      rwa [hatoms] at hw
    have hatom_eq : @measurableAtom A mW a₁ = @measurableAtom A mV a₁ :=
      hatomW_in_V.eq_measurableAtom (@mem_measurableAtom_self A mW a₁)
    have ha₂_atomW : a₂ ∈ @measurableAtom A mW a₁ := by
      rw [hatom_eq]
      exact ha₂_atomV
    exact ha₂Ec ((@measurableAtom_subset A mW E a₁ hEW ha₁E) ha₂_atomW)
  obtain ⟨B, hEB, hdisjB, hB_meas⟩ := hE_an.measurablySeparable hEc_an hdisj
  have hpreB : g ⁻¹' B = E := by
    refine Subset.antisymm (fun a haB ↦ ?_) (image_subset_iff.mp hEB)
    by_contra haE
    exact Set.disjoint_left.mp hdisjB ⟨a, haE, rfl⟩ haB
  rw [hmV_eq]
  exact ⟨B, hB_meas, hpreB⟩

/-- **Blackwell–Mackey Theorem**: if $Y$ is an analytic measurable space and $m_W, m_V$ are
countably generated sub-$\sigma$-algebras of the ambient $\sigma$-algebra on $Y$ having the same
set-theoretic atoms, then $m_W = m_V$. -/
theorem eq_of_isAnalyticMeasurableSpace_of_atoms_eq {Y : Type*} [mC : MeasurableSpace Y]
    (hY : IsAnalyticMeasurableSpace Y) {mW mV : MeasurableSpace Y}
    (hWC : mW ≤ mC) (hVC : mV ≤ mC)
    (hW_cg : @MeasurableSpace.CountablyGenerated Y mW)
    (hV_cg : @MeasurableSpace.CountablyGenerated Y mV)
    (hatoms : {K : Set Y | IsSigmaAtom mW K} = {K : Set Y | IsSigmaAtom mV K}) :
    mW = mV := by
  obtain ⟨_, _, A, hA, ⟨e⟩⟩ := hY
  let e₀ : Y ≃ A := @MeasurableEquiv.toEquiv Y A mC Subtype.instMeasurableSpace e
  have he_symm : @Measurable A Y Subtype.instMeasurableSpace mC e₀.symm :=
    @MeasurableEquiv.measurable_invFun Y A mC Subtype.instMeasurableSpace e
  have hW'C : mW.comap e₀.symm ≤ Subtype.instMeasurableSpace :=
    (MeasurableSpace.comap_mono hWC).trans he_symm.comap_le
  have hV'C : mV.comap e₀.symm ≤ Subtype.instMeasurableSpace :=
    (MeasurableSpace.comap_mono hVC).trans he_symm.comap_le
  have hW'_cg : @MeasurableSpace.CountablyGenerated A (mW.comap e₀.symm) :=
    @MeasurableSpace.CountablyGenerated.comap A Y mW hW_cg e₀.symm
  have hV'_cg : @MeasurableSpace.CountablyGenerated A (mV.comap e₀.symm) :=
    @MeasurableSpace.CountablyGenerated.comap A Y mV hV_cg e₀.symm
  have hatoms' :
      {K : Set A | IsSigmaAtom (mW.comap e₀.symm) K} =
        {K : Set A | IsSigmaAtom (mV.comap e₀.symm) K} := by
    ext L
    simp only [mem_ofPred_eq, isSigmaAtom_comap_symm_iff mW e₀, isSigmaAtom_comap_symm_iff mV e₀]
    simpa only [mem_ofPred_eq] using Set.ext_iff.mp hatoms (e₀ ⁻¹' L)
  have hle₁ : mW.comap e₀.symm ≤ mV.comap e₀.symm :=
    le_of_analyticSet_unitInterval_of_atoms_eq hA hW'C hV'C hW'_cg hV'_cg hatoms'
  have hle₂ : mV.comap e₀.symm ≤ mW.comap e₀.symm :=
    le_of_analyticSet_unitInterval_of_atoms_eq hA hV'C hW'C hV'_cg hW'_cg hatoms'.symm
  have heq' : mW.comap e₀.symm = mV.comap e₀.symm := le_antisymm hle₁ hle₂
  ext E
  have hEW : MeasurableSet[mW] E ↔ MeasurableSet[mW.comap e₀.symm] (e₀ '' E) := by
    rw [measurableSet_comap_symm_iff mW e₀, e₀.preimage_image]
  have hEV : MeasurableSet[mV] E ↔ MeasurableSet[mV.comap e₀.symm] (e₀ '' E) := by
    rw [measurableSet_comap_symm_iff mV e₀, e₀.preimage_image]
  rw [hEW, hEV, heq']

/-! ### Blackwell spaces, strongly Blackwell spaces, and the literal-wording counterexample -/

/-- A measurable space $(Y, m_C)$ is a **Blackwell space** if $m_C$ is countably generated,
separates points, and every countably generated point-separating sub-$\sigma$-algebra of $m_C$
equals $m_C$. -/
def IsBlackwellSpace (Y : Type*) [mC : MeasurableSpace Y] : Prop :=
  MeasurableSpace.CountablyGenerated Y ∧ MeasurableSpace.SeparatesPoints Y ∧
    ∀ mW : MeasurableSpace Y, mW ≤ mC →
      @MeasurableSpace.CountablyGenerated Y mW →
      @MeasurableSpace.SeparatesPoints Y mW → mW = mC

/-- Explicit equation unfolding `IsBlackwellSpace`. -/
theorem isBlackwellSpace_def (Y : Type*) [mC : MeasurableSpace Y] :
    IsBlackwellSpace Y =
      (MeasurableSpace.CountablyGenerated Y ∧ MeasurableSpace.SeparatesPoints Y ∧
        ∀ mW : MeasurableSpace Y, mW ≤ mC →
          @MeasurableSpace.CountablyGenerated Y mW →
          @MeasurableSpace.SeparatesPoints Y mW → mW = mC) :=
  rfl

/-- Equivalence unfolding `IsBlackwellSpace`. -/
@[simp, grind =]
theorem isBlackwellSpace_iff {Y : Type*} [mC : MeasurableSpace Y] :
    IsBlackwellSpace Y ↔
      MeasurableSpace.CountablyGenerated Y ∧ MeasurableSpace.SeparatesPoints Y ∧
        ∀ mW : MeasurableSpace Y, mW ≤ mC →
          @MeasurableSpace.CountablyGenerated Y mW →
          @MeasurableSpace.SeparatesPoints Y mW → mW = mC :=
  Iff.rfl

/-- Equivalent characterization of `IsBlackwellSpace`: $(Y, m_C)$ is Blackwell if and only if $m_C$
is countably generated, separates points, and the only countably separated sub-$\sigma$-algebra of
$m_C$ is $m_C$ itself. -/
theorem isBlackwellSpace_iff_forall_countablySeparated {Y : Type*} [mC : MeasurableSpace Y] :
    IsBlackwellSpace Y ↔
      MeasurableSpace.CountablyGenerated Y ∧ MeasurableSpace.SeparatesPoints Y ∧
        ∀ mW : MeasurableSpace Y, mW ≤ mC →
          @MeasurableSpace.CountablySeparated Y mW → mW = mC := by
  rw [isBlackwellSpace_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h mW hWC hW_cs ↦ ?_, ?_⟩
  · obtain ⟨mW₀, hW₀_cg, hW₀_sep, hW₀W⟩ :=
      @MeasurableSpace.exists_countablyGenerated_le_of_countablySeparated Y mW hW_cs
    have heq : mW₀ = mC := h mW₀ (hW₀W.trans hWC) hW₀_cg hW₀_sep
    exact le_antisymm hWC (heq ▸ hW₀W)
  · intro h mW hWC hW_cg hW_sep
    have hW_cs : @MeasurableSpace.CountablySeparated Y mW :=
      @MeasurableSpace.countablySeparated_of_separatesPoints Y mW hW_cg hW_sep
    exact h mW hWC hW_cs

/-- Literal unguarded version of the Blackwell space condition in which *every* point-separating
sub-$\sigma$-algebra (without assuming countable generation or countable separation) is required to
coincide with $m_C$. -/
def IsLiteralBlackwellSpace (Y : Type*) [mC : MeasurableSpace Y] : Prop :=
  MeasurableSpace.CountablyGenerated Y ∧ MeasurableSpace.SeparatesPoints Y ∧
    ∀ mW : MeasurableSpace Y, mW ≤ mC →
      @MeasurableSpace.SeparatesPoints Y mW → mW = mC

/-- Explicit equation unfolding `IsLiteralBlackwellSpace`. -/
theorem isLiteralBlackwellSpace_def (Y : Type*) [mC : MeasurableSpace Y] :
    IsLiteralBlackwellSpace Y =
      (MeasurableSpace.CountablyGenerated Y ∧ MeasurableSpace.SeparatesPoints Y ∧
        ∀ mW : MeasurableSpace Y, mW ≤ mC →
          @MeasurableSpace.SeparatesPoints Y mW → mW = mC) :=
  rfl

/-- Equivalence unfolding `IsLiteralBlackwellSpace`. -/
@[simp, grind =]
theorem isLiteralBlackwellSpace_iff {Y : Type*} [mC : MeasurableSpace Y] :
    IsLiteralBlackwellSpace Y ↔
      MeasurableSpace.CountablyGenerated Y ∧ MeasurableSpace.SeparatesPoints Y ∧
        ∀ mW : MeasurableSpace Y, mW ≤ mC →
          @MeasurableSpace.SeparatesPoints Y mW → mW = mC :=
  Iff.rfl

/-- Any measurable space satisfying `IsLiteralBlackwellSpace` has a countable underlying carrier,
because the countable-cocountable $\sigma$-algebra separates points and is coarser than any
countably generated point-separating $\sigma$-algebra. -/
theorem countable_of_isLiteralBlackwellSpace {Y : Type*} [mC : MeasurableSpace Y]
    (h : IsLiteralBlackwellSpace Y) : Countable Y := by
  obtain ⟨hcg, hsep, hmax⟩ := h
  have : MeasurableSpace.CountablySeparated Y :=
    @MeasurableSpace.countablySeparated_of_separatesPoints Y mC hcg hsep
  have : MeasurableSingletonClass Y :=
    MeasurableSpace.measurableSingletonClass_of_countablySeparated
  have hle : MeasurableSpace.countableCocountable Y ≤ mC :=
    MeasurableSpace.countableCocountable_le_of_measurableSingletonClass
  have heq : MeasurableSpace.countableCocountable Y = mC :=
    hmax (MeasurableSpace.countableCocountable Y) hle
      (MeasurableSpace.separatesPoints_countableCocountable Y)
  have hcg_cc : @MeasurableSpace.CountablyGenerated Y (MeasurableSpace.countableCocountable Y) :=
    heq.symm ▸ hcg
  exact MeasurableSpace.countablyGenerated_countableCocountable_iff.mp hcg_cc

/-- On the unit interval $[0, 1]$, the countable-cocountable $\sigma$-algebra is a strictly
coarser point-separating sub-$\sigma$-algebra of the Borel $\sigma$-algebra. -/
theorem countableCocountable_unitInterval_lt :
    MeasurableSpace.countableCocountable (Set.Icc (0 : ℝ) 1) <
      (inferInstance : MeasurableSpace (Set.Icc (0 : ℝ) 1)) := by
  refine lt_of_le_of_ne MeasurableSpace.countableCocountable_le_of_measurableSingletonClass ?_
  intro heq
  have hcg : @MeasurableSpace.CountablyGenerated (Set.Icc (0 : ℝ) 1)
      (MeasurableSpace.countableCocountable (Set.Icc (0 : ℝ) 1)) :=
    heq.symm ▸ (inferInstance : MeasurableSpace.CountablyGenerated (Set.Icc (0 : ℝ) 1))
  exact not_countable_unitInterval
    (MeasurableSpace.countablyGenerated_countableCocountable_iff.mp hcg)

/-- On the unit interval $[0, 1]$ equipped with its Borel $\sigma$-algebra, the ambient space is
countably generated and separates points, yet `countableCocountable (Set.Icc (0 : ℝ) 1)` is a
point-separating sub-$\sigma$-algebra strictly coarser than the Borel $\sigma$-algebra. -/
theorem unitInterval_countableCocountable_counterexample :
    MeasurableSpace.CountablyGenerated (Set.Icc (0 : ℝ) 1) ∧
      MeasurableSpace.SeparatesPoints (Set.Icc (0 : ℝ) 1) ∧
      @MeasurableSpace.SeparatesPoints (Set.Icc (0 : ℝ) 1)
        (MeasurableSpace.countableCocountable (Set.Icc (0 : ℝ) 1)) ∧
      MeasurableSpace.countableCocountable (Set.Icc (0 : ℝ) 1) <
        (inferInstance : MeasurableSpace (Set.Icc (0 : ℝ) 1)) :=
  ⟨inferInstance, inferInstance,
    MeasurableSpace.separatesPoints_countableCocountable (Set.Icc (0 : ℝ) 1),
    countableCocountable_unitInterval_lt⟩

/-- Counterexample on $([0, 1], \mathcal{B}([0, 1]))$: the unit interval with its Borel
$\sigma$-algebra does not satisfy the unguarded predicate `IsLiteralBlackwellSpace`, witnessed by
the proper point-separating sub-$\sigma$-algebra `countableCocountable (Set.Icc (0 : ℝ) 1)`. -/
theorem not_isLiteralBlackwellSpace_unitInterval :
    ¬ IsLiteralBlackwellSpace (Set.Icc (0 : ℝ) 1) := by
  intro h
  exact countableCocountable_unitInterval_lt.ne
    (h.2.2 (MeasurableSpace.countableCocountable (Set.Icc (0 : ℝ) 1))
      countableCocountable_unitInterval_lt.le
      (MeasurableSpace.separatesPoints_countableCocountable (Set.Icc (0 : ℝ) 1)))

/-- A measurable space $(Y, m_C)$ is **strongly Blackwell** if $m_C$ is countably generated,
separates points, and any two countably generated sub-$\sigma$-algebras of $m_C$ with the same
atoms coincide. -/
def IsStronglyBlackwellSpace (Y : Type*) [mC : MeasurableSpace Y] : Prop :=
  MeasurableSpace.CountablyGenerated Y ∧ MeasurableSpace.SeparatesPoints Y ∧
    ∀ mW mV : MeasurableSpace Y, mW ≤ mC → mV ≤ mC →
      @MeasurableSpace.CountablyGenerated Y mW →
      @MeasurableSpace.CountablyGenerated Y mV →
      {K : Set Y | IsSigmaAtom mW K} = {K : Set Y | IsSigmaAtom mV K} → mW = mV

/-- Explicit equation unfolding `IsStronglyBlackwellSpace`. -/
theorem isStronglyBlackwellSpace_def (Y : Type*) [mC : MeasurableSpace Y] :
    IsStronglyBlackwellSpace Y =
      (MeasurableSpace.CountablyGenerated Y ∧ MeasurableSpace.SeparatesPoints Y ∧
        ∀ mW mV : MeasurableSpace Y, mW ≤ mC → mV ≤ mC →
          @MeasurableSpace.CountablyGenerated Y mW →
          @MeasurableSpace.CountablyGenerated Y mV →
          {K : Set Y | IsSigmaAtom mW K} = {K : Set Y | IsSigmaAtom mV K} → mW = mV) :=
  rfl

/-- Equivalence unfolding `IsStronglyBlackwellSpace`. -/
@[simp, grind =]
theorem isStronglyBlackwellSpace_iff {Y : Type*} [mC : MeasurableSpace Y] :
    IsStronglyBlackwellSpace Y ↔
      MeasurableSpace.CountablyGenerated Y ∧ MeasurableSpace.SeparatesPoints Y ∧
        ∀ mW mV : MeasurableSpace Y, mW ≤ mC → mV ≤ mC →
          @MeasurableSpace.CountablyGenerated Y mW →
          @MeasurableSpace.CountablyGenerated Y mV →
          {K : Set Y | IsSigmaAtom mW K} = {K : Set Y | IsSigmaAtom mV K} → mW = mV :=
  Iff.rfl

/-- Every analytic measurable space is strongly Blackwell. -/
theorem IsAnalyticMeasurableSpace.isStronglyBlackwellSpace {Y : Type*} [mC : MeasurableSpace Y]
    (hY : IsAnalyticMeasurableSpace Y) : IsStronglyBlackwellSpace Y := by
  have hcg : MeasurableSpace.CountablyGenerated Y := hY.1
  have : MeasurableSingletonClass Y := hY.2.1
  exact ⟨hcg, inferInstance, fun _ _ hWC hVC hW_cg hV_cg hatoms ↦
    @eq_of_isAnalyticMeasurableSpace_of_atoms_eq Y mC hY _ _ hWC hVC hW_cg hV_cg hatoms⟩

/-- Every strongly Blackwell space is a Blackwell space. -/
theorem IsStronglyBlackwellSpace.isBlackwellSpace {Y : Type*} [mC : MeasurableSpace Y]
    (hY : IsStronglyBlackwellSpace Y) : IsBlackwellSpace Y := by
  obtain ⟨hC_cg, hC_sep, hstrong⟩ := hY
  have hC_cs : @MeasurableSpace.CountablySeparated Y mC :=
    @MeasurableSpace.countablySeparated_of_separatesPoints Y mC hC_cg hC_sep
  have hC_sing : @MeasurableSingletonClass Y mC :=
    @MeasurableSpace.measurableSingletonClass_of_countablySeparated Y mC hC_cs
  refine ⟨hC_cg, hC_sep, fun mW hWC hW_cg hW_sep ↦ ?_⟩
  have hW_cs : @MeasurableSpace.CountablySeparated Y mW :=
    @MeasurableSpace.countablySeparated_of_separatesPoints Y mW hW_cg hW_sep
  have hW_sing : @MeasurableSingletonClass Y mW :=
    @MeasurableSpace.measurableSingletonClass_of_countablySeparated Y mW hW_cs
  have hatoms : {K : Set Y | IsSigmaAtom mW K} = {K : Set Y | IsSigmaAtom mC K} := by
    rw [@setOf_isSigmaAtom_eq_range_measurableAtom Y mW hW_cg,
      @setOf_isSigmaAtom_eq_range_measurableAtom Y mC hC_cg]
    congr 1
    funext y
    rw [@measurableAtom_of_measurableSingletonClass Y mW hW_sing y,
      @measurableAtom_of_measurableSingletonClass Y mC hC_sing y]
  exact hstrong mW mC hWC le_rfl hW_cg hC_cg hatoms

/-- Every standard Borel space is strongly Blackwell. -/
theorem isStronglyBlackwellSpace_of_standardBorelSpace {Y : Type*} [MeasurableSpace Y]
    [StandardBorelSpace Y] : IsStronglyBlackwellSpace Y :=
  (isAnalyticMeasurableSpace_of_standardBorelSpace (Y := Y)).isStronglyBlackwellSpace

/-- Every standard Borel space is a Blackwell space. -/
theorem isBlackwellSpace_of_standardBorelSpace {Y : Type*} [MeasurableSpace Y]
    [StandardBorelSpace Y] : IsBlackwellSpace Y :=
  (isStronglyBlackwellSpace_of_standardBorelSpace (Y := Y)).isBlackwellSpace

/-- The closed unit interval $[0, 1]$ equipped with its Borel $\sigma$-algebra is strongly
Blackwell. -/
theorem isStronglyBlackwellSpace_unitInterval :
    IsStronglyBlackwellSpace (Set.Icc (0 : ℝ) 1) := by
  have : StandardBorelSpace (Set.Icc (0 : ℝ) 1) := standardBorelSpace_unitInterval
  exact isStronglyBlackwellSpace_of_standardBorelSpace

/-- The closed unit interval $[0, 1]$ equipped with its Borel $\sigma$-algebra is a Blackwell
space. -/
theorem isBlackwellSpace_unitInterval :
    IsBlackwellSpace (Set.Icc (0 : ℝ) 1) :=
  isStronglyBlackwellSpace_unitInterval.isBlackwellSpace

/-- Every analytic subset $A \subseteq [0, 1]$, equipped with the subspace Borel
$\sigma$-algebra, is strongly Blackwell. -/
theorem isStronglyBlackwellSpace_of_analyticSet_unitInterval
    {A : Set (Set.Icc (0 : ℝ) 1)} (hA : MeasureTheory.AnalyticSet A) :
    IsStronglyBlackwellSpace A :=
  (isAnalyticMeasurableSpace_of_analyticSet_unitInterval hA).isStronglyBlackwellSpace

/-- Every analytic subset $A \subseteq [0, 1]$, equipped with the subspace Borel
$\sigma$-algebra, is a Blackwell space. -/
theorem isBlackwellSpace_of_analyticSet_unitInterval
    {A : Set (Set.Icc (0 : ℝ) 1)} (hA : MeasureTheory.AnalyticSet A) :
    IsBlackwellSpace A :=
  (isStronglyBlackwellSpace_of_analyticSet_unitInterval hA).isBlackwellSpace

/-! ### Atoms of product $\sigma$-algebras -/

/-- A subset $K \subseteq X \times Y$ is a Cartesian product (measurable or non-measurable
rectangle) if $K = B \times C$ for some subsets $B \subseteq X$ and $C \subseteq Y$. -/
def IsCartesianProduct {X Y : Type*} (K : Set (X × Y)) : Prop :=
  ∃ (B : Set X) (C : Set Y), K = B ×ˢ C

/-- Explicit equation unfolding `IsCartesianProduct`. -/
theorem isCartesianProduct_def {X Y : Type*} (K : Set (X × Y)) :
    IsCartesianProduct K = ∃ (B : Set X) (C : Set Y), K = B ×ˢ C :=
  rfl

/-- Equivalence unfolding `IsCartesianProduct`. -/
@[simp, grind =]
theorem isCartesianProduct_iff {X Y : Type*} {K : Set (X × Y)} :
    IsCartesianProduct K ↔ ∃ (B : Set X) (C : Set Y), K = B ×ˢ C :=
  Iff.rfl

/-- If $B \subseteq X$ is an atom of $m_B$ and $C \subseteq Y$ is an atom of $m_C$, then the
rectangle $B \times C$ is an atom of the product $\sigma$-algebra $m_B \otimes m_C$. -/
theorem IsSigmaAtom.prod {X Y : Type*} {mB : MeasurableSpace X} {mC : MeasurableSpace Y}
    {B : Set X} {C : Set Y} (hB : IsSigmaAtom mB B) (hC : IsSigmaAtom mC C) :
    IsSigmaAtom (mB.prod mC) (B ×ˢ C) := by
  let mBC : MeasurableSpace (X × Y) :=
    { MeasurableSet' := fun A ↦ B ×ˢ C ⊆ A ∨ Disjoint A (B ×ˢ C)
      measurableSet_empty := Or.inr disjoint_bot_left
      measurableSet_compl := fun A hA ↦ by
        rcases hA with hsub | hdisj
        · exact Or.inr (disjoint_compl_left_iff_subset.mpr hsub)
        · exact Or.inl (fun p hp hpA ↦ Set.disjoint_left.mp hdisj hpA hp)
      measurableSet_iUnion := fun f hf ↦ by
        by_cases h : ∃ n, B ×ˢ C ⊆ f n
        · obtain ⟨n, hn⟩ := h
          exact Or.inl (hn.trans (subset_iUnion f n))
        · push Not at h
          exact Or.inr (disjoint_iUnion_left.mpr fun n ↦ (hf n).resolve_left (h n)) }
  have hle : mB.prod mC ≤ mBC := by
    change @Prod.instMeasurableSpace X Y mB mC ≤ mBC
    rw [← @generateFrom_prod X Y mB mC]
    refine generateFrom_le ?_
    rintro _ ⟨S, hS, T, hT, rfl⟩
    rcases hB.subset_or_disjoint hS with hBS | hSB
    · rcases hC.subset_or_disjoint hT with hCT | hTC
      · exact Or.inl (prod_mono hBS hCT)
      · exact Or.inr (disjoint_left.mpr fun p hp₁ hp₂ ↦ Set.disjoint_left.mp hTC hp₁.2 hp₂.2)
    · exact Or.inr (disjoint_left.mpr fun p hp₁ hp₂ ↦ Set.disjoint_left.mp hSB hp₁.1 hp₂.1)
  refine ⟨@MeasurableSet.prod X Y mB mC B C hB.1 hC.1, hB.2.1.prod hC.2.1, ?_⟩
  intro L hLm hLne hLsub
  rcases hle L hLm with hBC_sub | hdisj
  · exact Subset.antisymm hLsub hBC_sub
  · exact False.elim (hLne.ne_empty (hdisj.eq_bot_of_le hLsub))

/-- The product of two atomic $\sigma$-algebras is atomic. -/
theorem isAtomicSigmaAlgebra_prod {X Y : Type*} {mB : MeasurableSpace X} {mC : MeasurableSpace Y}
    (hB : IsAtomicSigmaAlgebra mB) (hC : IsAtomicSigmaAlgebra mC) :
    IsAtomicSigmaAlgebra (mB.prod mC) := by
  rw [isAtomicSigmaAlgebra_iff_forall_exists_mem] at hB hC ⊢
  rintro ⟨x, y⟩
  obtain ⟨B, hBa, hx⟩ := hB x
  obtain ⟨C, hCa, hy⟩ := hC y
  exact ⟨B ×ˢ C, hBa.prod hCa, ⟨hx, hy⟩⟩

/-- Every atom of a product $m_B \otimes m_C$ of two atomic $\sigma$-algebras is the Cartesian
product of an $m_B$-atom and an $m_C$-atom. -/
theorem exists_isSigmaAtom_eq_prod_of_isSigmaAtom_prod {X Y : Type*}
    {mB : MeasurableSpace X} {mC : MeasurableSpace Y}
    (hB : IsAtomicSigmaAlgebra mB) (hC : IsAtomicSigmaAlgebra mC)
    {K : Set (X × Y)} (hK : IsSigmaAtom (mB.prod mC) K) :
    ∃ (B : Set X) (C : Set Y), IsSigmaAtom mB B ∧ IsSigmaAtom mC C ∧ K = B ×ˢ C := by
  obtain ⟨⟨x, y⟩, hxy⟩ := hK.2.1
  obtain ⟨B, hBa, hx⟩ := isAtomicSigmaAlgebra_iff_forall_exists_mem.mp hB x
  obtain ⟨C, hCa, hy⟩ := isAtomicSigmaAlgebra_iff_forall_exists_mem.mp hC y
  refine ⟨B, C, hBa, hCa, ?_⟩
  by_contra hne
  have hdisj : Disjoint K (B ×ˢ C) := hK.disjoint (hBa.prod hCa) hne
  exact Set.disjoint_left.mp hdisj hxy ⟨hx, hy⟩

/-- Every atom of a product $m_B \otimes m_C$ of two atomic $\sigma$-algebras is a Cartesian
product. -/
theorem isCartesianProduct_of_isSigmaAtom_prod {X Y : Type*}
    {mB : MeasurableSpace X} {mC : MeasurableSpace Y}
    (hB : IsAtomicSigmaAlgebra mB) (hC : IsAtomicSigmaAlgebra mC)
    {K : Set (X × Y)} (hK : IsSigmaAtom (mB.prod mC) K) :
    IsCartesianProduct K := by
  obtain ⟨B, C, _, _, rfl⟩ := exists_isSigmaAtom_eq_prod_of_isSigmaAtom_prod hB hC hK
  exact ⟨B, C, rfl⟩

/-! ### Characterization of distributivity via atoms on strongly Blackwell spaces -/

private theorem prod_inf_le {X U : Type*} (mA : MeasurableSpace X) (mF mG : MeasurableSpace U) :
    mA.prod (mF ⊓ mG) ≤ (mA.prod mF) ⊓ (mA.prod mG) :=
  le_inf (MeasurableSpace.prod_mono le_rfl inf_le_left)
    (MeasurableSpace.prod_mono le_rfl inf_le_right)

/-- If $(m_A \otimes m_F) \cap (m_A \otimes m_G) = m_A \otimes (m_F \cap m_G)$, then both
$\sigma$-algebras have identical families of atoms. -/
theorem atoms_eq_of_prod_inf_eq {X U : Type*} {mA : MeasurableSpace X}
    {mF mG : MeasurableSpace U}
    (h : (mA.prod mF) ⊓ (mA.prod mG) = mA.prod (mF ⊓ mG)) :
    {K : Set (X × U) | IsSigmaAtom ((mA.prod mF) ⊓ (mA.prod mG)) K} =
      {K : Set (X × U) | IsSigmaAtom (mA.prod (mF ⊓ mG)) K} := by
  rw [h]

/-- If $m_A$ and $m_F \cap m_G$ are atomic and $(m_A \otimes m_F) \cap (m_A \otimes m_G)$ has the
same atoms as $m_A \otimes (m_F \cap m_G)$, then every atom of
$(m_A \otimes m_F) \cap (m_A \otimes m_G)$ is a Cartesian product. -/
theorem atoms_isCartesianProduct_of_atoms_eq {X U : Type*} {mA : MeasurableSpace X}
    {mF mG : MeasurableSpace U} (hA : IsAtomicSigmaAlgebra mA)
    (hFG : IsAtomicSigmaAlgebra (mF ⊓ mG))
    (hatoms : {K : Set (X × U) | IsSigmaAtom ((mA.prod mF) ⊓ (mA.prod mG)) K} =
      {K : Set (X × U) | IsSigmaAtom (mA.prod (mF ⊓ mG)) K})
    {K : Set (X × U)} (hK : IsSigmaAtom ((mA.prod mF) ⊓ (mA.prod mG)) K) :
    IsCartesianProduct K := by
  have hK' : IsSigmaAtom (mA.prod (mF ⊓ mG)) K := (Set.ext_iff.mp hatoms K).mp hK
  exact isCartesianProduct_of_isSigmaAtom_prod hA hFG hK'

/-- If $(m_A \otimes m_F) \cap (m_A \otimes m_G)$ is a sub-$\sigma$-algebra of a strongly
Blackwell space $(X \times U, m_M)$, both $(m_A \otimes m_F) \cap (m_A \otimes m_G)$ and
$m_A \otimes (m_F \cap m_G)$ are countably generated, and all atoms of
$(m_A \otimes m_F) \cap (m_A \otimes m_G)$ are Cartesian products, then
$(m_A \otimes m_F) \cap (m_A \otimes m_G) = m_A \otimes (m_F \cap m_G)$. -/
theorem prod_inf_eq_of_atoms_isCartesianProduct_of_sub_stronglyBlackwell {X U : Type*}
    {mA : MeasurableSpace X} {mF mG : MeasurableSpace U} {mM : MeasurableSpace (X × U)}
    (hM : @IsStronglyBlackwellSpace (X × U) mM)
    (hle : (mA.prod mF) ⊓ (mA.prod mG) ≤ mM)
    (hJ_cg : @MeasurableSpace.CountablyGenerated (X × U) ((mA.prod mF) ⊓ (mA.prod mG)))
    (hP_cg : @MeasurableSpace.CountablyGenerated (X × U) (mA.prod (mF ⊓ mG)))
    (hcart : ∀ K : Set (X × U),
      IsSigmaAtom ((mA.prod mF) ⊓ (mA.prod mG)) K → IsCartesianProduct K) :
    (mA.prod mF) ⊓ (mA.prod mG) = mA.prod (mF ⊓ mG) := by
  have hPJ : mA.prod (mF ⊓ mG) ≤ (mA.prod mF) ⊓ (mA.prod mG) := prod_inf_le mA mF mG
  have hatoms :
      {K : Set (X × U) | IsSigmaAtom ((mA.prod mF) ⊓ (mA.prod mG)) K} =
        {K : Set (X × U) | IsSigmaAtom (mA.prod (mF ⊓ mG)) K} := by
    rw [@setOf_isSigmaAtom_eq_range_measurableAtom (X × U) ((mA.prod mF) ⊓ (mA.prod mG)) hJ_cg,
      @setOf_isSigmaAtom_eq_range_measurableAtom (X × U) (mA.prod (mF ⊓ mG)) hP_cg]
    congr 1
    funext p
    have hKp_atom : IsSigmaAtom ((mA.prod mF) ⊓ (mA.prod mG))
        (@measurableAtom (X × U) ((mA.prod mF) ⊓ (mA.prod mG)) p) :=
      @isSigmaAtom_measurableAtom_of_countablyGenerated (X × U)
        ((mA.prod mF) ⊓ (mA.prod mG)) hJ_cg p
    obtain ⟨S, T, hST⟩ := hcart _ hKp_atom
    have hpST : p ∈ S ×ˢ T :=
      hST ▸ @mem_measurableAtom_self (X × U) ((mA.prod mF) ⊓ (mA.prod mG)) p
    have hST_J : MeasurableSet[(mA.prod mF) ⊓ (mA.prod mG)] (S ×ˢ T) := hST ▸ hKp_atom.1
    have hAF := (@measurableSet_prod_of_nonempty X U mA mF S T ⟨p, hpST⟩).mp hST_J.1
    have hAG := (@measurableSet_prod_of_nonempty X U mA mG S T ⟨p, hpST⟩).mp hST_J.2
    have hST_P : MeasurableSet[mA.prod (mF ⊓ mG)] (S ×ˢ T) :=
      @MeasurableSet.prod X U mA (mF ⊓ mG) S T hAF.1 ⟨hAF.2, hAG.2⟩
    have hKP_meas : MeasurableSet[mA.prod (mF ⊓ mG)]
        (@measurableAtom (X × U) ((mA.prod mF) ⊓ (mA.prod mG)) p) := hST.symm ▸ hST_P
    have hsub₁ : @measurableAtom (X × U) (mA.prod (mF ⊓ mG)) p ⊆
        @measurableAtom (X × U) ((mA.prod mF) ⊓ (mA.prod mG)) p :=
      @measurableAtom_subset (X × U) (mA.prod (mF ⊓ mG)) _ p hKP_meas
        (@mem_measurableAtom_self (X × U) ((mA.prod mF) ⊓ (mA.prod mG)) p)
    have hsub₂ : @measurableAtom (X × U) ((mA.prod mF) ⊓ (mA.prod mG)) p ⊆
        @measurableAtom (X × U) (mA.prod (mF ⊓ mG)) p :=
      @measurableAtom_subset (X × U) ((mA.prod mF) ⊓ (mA.prod mG)) _ p
        (hPJ _ (@MeasurableSpace.measurableSet_measurableAtom (X × U) (mA.prod (mF ⊓ mG)) hP_cg p))
        (@mem_measurableAtom_self (X × U) (mA.prod (mF ⊓ mG)) p)
    exact Subset.antisymm hsub₂ hsub₁
  exact hM.2.2 _ _ hle (hPJ.trans hle) hJ_cg hP_cg hatoms

/-- Specialization when $(m_A \otimes m_F) \cap (m_A \otimes m_G)$ is itself strongly Blackwell: if
$m_A \otimes (m_F \cap m_G)$ is countably generated and all atoms of
$(m_A \otimes m_F) \cap (m_A \otimes m_G)$ are Cartesian products, then
$(m_A \otimes m_F) \cap (m_A \otimes m_G) = m_A \otimes (m_F \cap m_G)$. -/
theorem prod_inf_eq_of_atoms_isCartesianProduct_of_stronglyBlackwell {X U : Type*}
    {mA : MeasurableSpace X} {mF mG : MeasurableSpace U}
    (hJ_sb : @IsStronglyBlackwellSpace (X × U) ((mA.prod mF) ⊓ (mA.prod mG)))
    (hP_cg : @MeasurableSpace.CountablyGenerated (X × U) (mA.prod (mF ⊓ mG)))
    (hcart : ∀ K : Set (X × U),
      IsSigmaAtom ((mA.prod mF) ⊓ (mA.prod mG)) K → IsCartesianProduct K) :
    (mA.prod mF) ⊓ (mA.prod mG) = mA.prod (mF ⊓ mG) :=
  prod_inf_eq_of_atoms_isCartesianProduct_of_sub_stronglyBlackwell hJ_sb le_rfl hJ_sb.1 hP_cg hcart

/-- Combined disjunction form: if $(m_A \otimes m_F) \cap (m_A \otimes m_G)$ is either strongly
Blackwell itself or a sub-$\sigma$-algebra of some strongly Blackwell space on $X \times U$, both
$(m_A \otimes m_F) \cap (m_A \otimes m_G)$ and $m_A \otimes (m_F \cap m_G)$ are countably
generated, and all atoms of $(m_A \otimes m_F) \cap (m_A \otimes m_G)$ are Cartesian products,
then $(m_A \otimes m_F) \cap (m_A \otimes m_G) = m_A \otimes (m_F \cap m_G)$. -/
theorem prod_inf_eq_of_atoms_isCartesianProduct {X U : Type*}
    {mA : MeasurableSpace X} {mF mG : MeasurableSpace U}
    (hsb : @IsStronglyBlackwellSpace (X × U) ((mA.prod mF) ⊓ (mA.prod mG)) ∨
      ∃ mM : MeasurableSpace (X × U), @IsStronglyBlackwellSpace (X × U) mM ∧
        (mA.prod mF) ⊓ (mA.prod mG) ≤ mM)
    (hJ_cg : @MeasurableSpace.CountablyGenerated (X × U) ((mA.prod mF) ⊓ (mA.prod mG)))
    (hP_cg : @MeasurableSpace.CountablyGenerated (X × U) (mA.prod (mF ⊓ mG)))
    (hcart : ∀ K : Set (X × U),
      IsSigmaAtom ((mA.prod mF) ⊓ (mA.prod mG)) K → IsCartesianProduct K) :
    (mA.prod mF) ⊓ (mA.prod mG) = mA.prod (mF ⊓ mG) := by
  rcases hsb with hJ_sb | ⟨mM, hM, hle⟩
  · exact prod_inf_eq_of_atoms_isCartesianProduct_of_sub_stronglyBlackwell
      hJ_sb le_rfl hJ_cg hP_cg hcart
  · exact prod_inf_eq_of_atoms_isCartesianProduct_of_sub_stronglyBlackwell
      hM hle hJ_cg hP_cg hcart

/-- Three-way equivalence (`List.TFAE`) between product-intersection distributivity, equality of
atom families, and all atoms of $(m_A \otimes m_F) \cap (m_A \otimes m_G)$ being Cartesian
products when $m_A$ and $m_F \cap m_G$ are atomic and $(m_A \otimes m_F) \cap (m_A \otimes m_G)$
lies in a strongly Blackwell space with countably generated product $\sigma$-algebras. -/
theorem prod_inf_eq_tfae {X U : Type*} {mA : MeasurableSpace X} {mF mG : MeasurableSpace U}
    (hA : IsAtomicSigmaAlgebra mA) (hFG : IsAtomicSigmaAlgebra (mF ⊓ mG))
    (hsb : @IsStronglyBlackwellSpace (X × U) ((mA.prod mF) ⊓ (mA.prod mG)) ∨
      ∃ mM : MeasurableSpace (X × U), @IsStronglyBlackwellSpace (X × U) mM ∧
        (mA.prod mF) ⊓ (mA.prod mG) ≤ mM)
    (hJ_cg : @MeasurableSpace.CountablyGenerated (X × U) ((mA.prod mF) ⊓ (mA.prod mG)))
    (hP_cg : @MeasurableSpace.CountablyGenerated (X × U) (mA.prod (mF ⊓ mG))) :
    List.TFAE
      [(mA.prod mF) ⊓ (mA.prod mG) = mA.prod (mF ⊓ mG),
       {K : Set (X × U) | IsSigmaAtom ((mA.prod mF) ⊓ (mA.prod mG)) K} =
         {K : Set (X × U) | IsSigmaAtom (mA.prod (mF ⊓ mG)) K},
       ∀ K : Set (X × U),
         IsSigmaAtom ((mA.prod mF) ⊓ (mA.prod mG)) K → IsCartesianProduct K] := by
  tfae_have 1 → 2 := atoms_eq_of_prod_inf_eq
  tfae_have 2 → 3 := fun hatoms K hK ↦ atoms_isCartesianProduct_of_atoms_eq hA hFG hatoms hK
  tfae_have 3 → 1 := prod_inf_eq_of_atoms_isCartesianProduct hsb hJ_cg hP_cg
  tfae_finish

/-! ### Concrete non-degenerate intended-domain witness on $[0, 1] \times [0, 1]$ -/

private abbrev UnitInterval := Set.Icc (0 : ℝ) 1
private abbrev unitIntervalBorel : MeasurableSpace UnitInterval := inferInstance

/-- Continuous idempotent left-folding map on $[0, 1]$ folding $[0, 1/3]$ across $1/6$ while fixing
$[1/3, 1]$. -/
noncomputable def unitIntervalFoldLeft (u : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨max (u : ℝ) (1 / 3 - (u : ℝ)), by
    exact ⟨by linarith [u.2.1, le_max_left (u : ℝ) (1 / 3 - (u : ℝ))],
      max_le u.2.2 (by linarith [u.2.1])⟩⟩

/-- Explicit formula for the real value of `unitIntervalFoldLeft`. -/
@[simp, grind =]
theorem coe_unitIntervalFoldLeft (u : Set.Icc (0 : ℝ) 1) :
    (unitIntervalFoldLeft u : ℝ) = max (u : ℝ) (1 / 3 - (u : ℝ)) :=
  rfl

/-- Continuous idempotent right-folding map on $[0, 1]$ folding $[2/3, 1]$ across $5/6$ while
fixing $[0, 2/3]$. -/
noncomputable def unitIntervalFoldRight (u : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨min (u : ℝ) (5 / 3 - (u : ℝ)), by
    exact ⟨le_min u.2.1 (by linarith [u.2.2]),
      by linarith [u.2.2, min_le_left (u : ℝ) (5 / 3 - (u : ℝ))]⟩⟩

/-- Explicit formula for the real value of `unitIntervalFoldRight`. -/
@[simp, grind =]
theorem coe_unitIntervalFoldRight (u : Set.Icc (0 : ℝ) 1) :
    (unitIntervalFoldRight u : ℝ) = min (u : ℝ) (5 / 3 - (u : ℝ)) :=
  rfl

/-- Sub-$\sigma$-algebra on $[0, 1]$ pulled back from $\mathcal{B}([0, 1])$ along
`unitIntervalFoldLeft`. -/
@[instance_reducible]
noncomputable def unitIntervalFoldLeftSigmaAlgebra : MeasurableSpace (Set.Icc (0 : ℝ) 1) :=
  MeasurableSpace.comap unitIntervalFoldLeft inferInstance

/-- Explicit definition of `unitIntervalFoldLeftSigmaAlgebra`. -/
theorem unitIntervalFoldLeftSigmaAlgebra_def :
    unitIntervalFoldLeftSigmaAlgebra = MeasurableSpace.comap unitIntervalFoldLeft inferInstance :=
  rfl

/-- Sub-$\sigma$-algebra on $[0, 1]$ pulled back from $\mathcal{B}([0, 1])$ along
`unitIntervalFoldRight`. -/
@[instance_reducible]
noncomputable def unitIntervalFoldRightSigmaAlgebra : MeasurableSpace (Set.Icc (0 : ℝ) 1) :=
  MeasurableSpace.comap unitIntervalFoldRight inferInstance

/-- Explicit definition of `unitIntervalFoldRightSigmaAlgebra`. -/
theorem unitIntervalFoldRightSigmaAlgebra_def :
    unitIntervalFoldRightSigmaAlgebra =
      MeasurableSpace.comap unitIntervalFoldRight inferInstance :=
  rfl

private theorem measurable_unitIntervalFoldLeft : Measurable unitIntervalFoldLeft :=
  (Continuous.subtype_mk
    (continuous_subtype_val.max (continuous_const.sub continuous_subtype_val)) _).measurable

private theorem measurable_unitIntervalFoldRight : Measurable unitIntervalFoldRight :=
  (Continuous.subtype_mk
    (continuous_subtype_val.min (continuous_const.sub continuous_subtype_val)) _).measurable

private theorem unitIntervalFoldLeft_idem :
    unitIntervalFoldLeft ∘ unitIntervalFoldLeft = unitIntervalFoldLeft := by
  funext u; ext; simp only [Function.comp_apply, coe_unitIntervalFoldLeft]
  have hle : 1 / 3 - max (u : ℝ) (1 / 3 - (u : ℝ)) ≤ max (u : ℝ) (1 / 3 - (u : ℝ)) := by
    linarith [le_max_left (u : ℝ) (1 / 3 - (u : ℝ)), le_max_right (u : ℝ) (1 / 3 - (u : ℝ))]
  exact max_eq_left hle

private theorem unitIntervalFoldRight_idem :
    unitIntervalFoldRight ∘ unitIntervalFoldRight = unitIntervalFoldRight := by
  funext u; ext; simp only [Function.comp_apply, coe_unitIntervalFoldRight]
  have hle : min (u : ℝ) (5 / 3 - (u : ℝ)) ≤ 5 / 3 - min (u : ℝ) (5 / 3 - (u : ℝ)) := by
    linarith [min_le_left (u : ℝ) (5 / 3 - (u : ℝ)), min_le_right (u : ℝ) (5 / 3 - (u : ℝ))]
  exact min_eq_left hle

private theorem unitIntervalFold_comm :
    unitIntervalFoldRight ∘ unitIntervalFoldLeft =
      unitIntervalFoldLeft ∘ unitIntervalFoldRight := by
  funext u; ext
  simp only [Function.comp_apply, coe_unitIntervalFoldLeft, coe_unitIntervalFoldRight]
  have hu0 : (0 : ℝ) ≤ u := u.2.1
  have hu1 : (u : ℝ) ≤ 1 := u.2.2
  by_cases h1 : (u : ℝ) ≤ 1 / 3
  · have hmax : max (u : ℝ) (1 / 3 - (u : ℝ)) ≤ 1 / 3 := max_le h1 (by linarith)
    rw [min_eq_left (by linarith : (u : ℝ) ≤ 5 / 3 - u), min_eq_left (by linarith)]
  · rw [max_eq_left (by linarith)]
    by_cases h2 : (u : ℝ) ≤ 5 / 6
    · rw [min_eq_left (by linarith), max_eq_left (by linarith)]
    · rw [min_eq_right (by linarith), max_eq_left (by linarith)]

private theorem comap_inf_comap_of_idem_comm {α : Type*} [m : MeasurableSpace α] {p q : α → α}
    (hp : Measurable p) (hq : Measurable q) (hpi : p ∘ p = p) (hqi : q ∘ q = q)
    (hcomm : p ∘ q = q ∘ p) :
    m.comap p ⊓ m.comap q = m.comap (p ∘ q) := by
  refine le_antisymm ?_ (le_inf ?_ ?_)
  · rintro E ⟨⟨A, hAm, rfl⟩, ⟨B, _, hBE⟩⟩
    have hpE : p ⁻¹' (p ⁻¹' A) = p ⁻¹' A := congrArg (· ⁻¹' A) hpi
    have hqE : q ⁻¹' (p ⁻¹' A) = p ⁻¹' A := hBE ▸ congrArg (· ⁻¹' B) hqi
    exact ⟨p ⁻¹' A, hp hAm, (congrArg (q ⁻¹' ·) hpE).trans hqE⟩
  · rw [hcomm, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hq.comap_le
  · rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hp.comap_le

private theorem measurableAtom_comap_eq_preimage_singleton {α β : Type*} [mβ : MeasurableSpace β]
    [MeasurableSingletonClass β] (f : α → β) (a : α) :
    @measurableAtom α (mβ.comap f) a = f ⁻¹' {f a} := by
  let _ : MeasurableSpace α := mβ.comap f
  refine Subset.antisymm (measurableAtom_subset ⟨{f a}, measurableSet_singleton (f a), rfl⟩ rfl)
    fun x hx ↦ ?_
  simp only [measurableAtom, mem_iInter]
  rintro S _ ⟨T, _, rfl⟩
  change f x ∈ T
  rwa [mem_preimage.mp hx]

/-- Joint non-degenerate intended-domain witness on $X = U = [0, 1]$: with $m_A = \mathcal{B}([0,
1])$ and the sub-$\sigma$-algebras `unitIntervalFoldLeftSigmaAlgebra` and
`unitIntervalFoldRightSigmaAlgebra`, the ambient space $([0, 1] \times [0, 1], \mathcal{B})$ is
strongly Blackwell, the two sub-$\sigma$-algebras are non-comparable sub-$\sigma$-algebras of
$\mathcal{B}([0, 1])$ whose intersection has uncountably many atoms, all hypotheses of the strongly
Blackwell distributivity theorem hold simultaneously, and $(m_A \otimes m_F) \cap (m_A \otimes m_G)
= m_A \otimes (m_F \cap m_G)$. -/
theorem unitIntervalFoldWitness_satisfies_hypotheses_and_distributes :
    IsStronglyBlackwellSpace (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) ∧
      ¬ (unitIntervalFoldLeftSigmaAlgebra ≤ unitIntervalFoldRightSigmaAlgebra) ∧
      ¬ (unitIntervalFoldRightSigmaAlgebra ≤ unitIntervalFoldLeftSigmaAlgebra) ∧
      IsAtomicSigmaAlgebra (inferInstance : MeasurableSpace (Set.Icc (0 : ℝ) 1)) ∧
      IsAtomicSigmaAlgebra
        (unitIntervalFoldLeftSigmaAlgebra ⊓ unitIntervalFoldRightSigmaAlgebra) ∧
      ¬ ({K : Set (Set.Icc (0 : ℝ) 1) |
          IsSigmaAtom (unitIntervalFoldLeftSigmaAlgebra ⊓ unitIntervalFoldRightSigmaAlgebra)
            K}).Countable ∧
      ((inferInstance : MeasurableSpace (Set.Icc (0 : ℝ) 1)).prod
          unitIntervalFoldLeftSigmaAlgebra) ⊓
          ((inferInstance : MeasurableSpace (Set.Icc (0 : ℝ) 1)).prod
            unitIntervalFoldRightSigmaAlgebra) ≤
        (inferInstance : MeasurableSpace (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)) ∧
      @MeasurableSpace.CountablyGenerated (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)
        (((inferInstance : MeasurableSpace (Set.Icc (0 : ℝ) 1)).prod
            unitIntervalFoldLeftSigmaAlgebra) ⊓
          ((inferInstance : MeasurableSpace (Set.Icc (0 : ℝ) 1)).prod
            unitIntervalFoldRightSigmaAlgebra)) ∧
      @MeasurableSpace.CountablyGenerated (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)
        ((inferInstance : MeasurableSpace (Set.Icc (0 : ℝ) 1)).prod
          (unitIntervalFoldLeftSigmaAlgebra ⊓ unitIntervalFoldRightSigmaAlgebra)) ∧
      (∀ K : Set (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1),
        IsSigmaAtom
          (((inferInstance : MeasurableSpace (Set.Icc (0 : ℝ) 1)).prod
              unitIntervalFoldLeftSigmaAlgebra) ⊓
            ((inferInstance : MeasurableSpace (Set.Icc (0 : ℝ) 1)).prod
              unitIntervalFoldRightSigmaAlgebra)) K →
        IsCartesianProduct K) ∧
      ((inferInstance : MeasurableSpace (Set.Icc (0 : ℝ) 1)).prod
          unitIntervalFoldLeftSigmaAlgebra) ⊓
          ((inferInstance : MeasurableSpace (Set.Icc (0 : ℝ) 1)).prod
            unitIntervalFoldRightSigmaAlgebra) =
        (inferInstance : MeasurableSpace (Set.Icc (0 : ℝ) 1)).prod
          (unitIntervalFoldLeftSigmaAlgebra ⊓ unitIntervalFoldRightSigmaAlgebra) := by
  have : StandardBorelSpace UnitInterval := standardBorelSpace_unitInterval
  let r : UnitInterval → UnitInterval := unitIntervalFoldRight ∘ unitIntervalFoldLeft
  have hM : IsStronglyBlackwellSpace (UnitInterval × UnitInterval) :=
    isStronglyBlackwellSpace_of_standardBorelSpace
  have hmF_le : unitIntervalFoldLeftSigmaAlgebra ≤ unitIntervalBorel :=
    measurable_unitIntervalFoldLeft.comap_le
  have hFG_eq : unitIntervalFoldLeftSigmaAlgebra ⊓ unitIntervalFoldRightSigmaAlgebra =
      MeasurableSpace.comap r inferInstance := by
    rw [inf_comm]
    exact comap_inf_comap_of_idem_comm measurable_unitIntervalFoldRight
      measurable_unitIntervalFoldLeft unitIntervalFoldRight_idem unitIntervalFoldLeft_idem
      unitIntervalFold_comm
  have hprod_comap : ∀ f : UnitInterval → UnitInterval,
      unitIntervalBorel.prod (MeasurableSpace.comap f inferInstance) =
        MeasurableSpace.comap (Prod.map (id : UnitInterval → UnitInterval) f) inferInstance := by
    intro f
    change _ = MeasurableSpace.comap _ (unitIntervalBorel.prod unitIntervalBorel)
    rw [MeasurableSpace.comap_prodMap, MeasurableSpace.comap_id]
  have hJ_eq : (unitIntervalBorel.prod unitIntervalFoldLeftSigmaAlgebra) ⊓
      (unitIntervalBorel.prod unitIntervalFoldRightSigmaAlgebra) =
      MeasurableSpace.comap (Prod.map (id : UnitInterval → UnitInterval) r) inferInstance := by
    rw [unitIntervalFoldLeftSigmaAlgebra_def, unitIntervalFoldRightSigmaAlgebra_def,
      hprod_comap unitIntervalFoldLeft, hprod_comap unitIntervalFoldRight, inf_comm]
    exact comap_inf_comap_of_idem_comm
      (measurable_id.prodMap measurable_unitIntervalFoldRight)
      (measurable_id.prodMap measurable_unitIntervalFoldLeft)
      (funext fun ⟨_, u⟩ ↦ Prod.ext rfl (congrFun unitIntervalFoldRight_idem u))
      (funext fun ⟨_, u⟩ ↦ Prod.ext rfl (congrFun unitIntervalFoldLeft_idem u))
      (funext fun ⟨_, u⟩ ↦ Prod.ext rfl (congrFun unitIntervalFold_comm u))
  have hnot_FG : ¬ (unitIntervalFoldLeftSigmaAlgebra ≤ unitIntervalFoldRightSigmaAlgebra) := by
    intro hle
    let u₁ : UnitInterval := ⟨1, ⟨by norm_num, by norm_num⟩⟩
    let u₂ : UnitInterval := ⟨2 / 3, ⟨by norm_num, by norm_num⟩⟩
    have h1_F : MeasurableSet[unitIntervalFoldLeftSigmaAlgebra] ({u₁} : Set UnitInterval) := by
      refine ⟨{u₁}, measurableSet_singleton u₁, ?_⟩
      ext u; simp only [mem_preimage, mem_singleton_iff, Subtype.ext_iff, coe_unitIntervalFoldLeft]
      refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; norm_num [u₁]⟩
      rcases max_cases (u : ℝ) (1 / 3 - (u : ℝ)) with ⟨hm, _⟩ | ⟨hm, _⟩ <;>
        linarith [u.2.1, u.2.2, show (u₁ : ℝ) = 1 from rfl]
    obtain ⟨S, _, hS⟩ := hle {u₁} h1_F
    have hsame : unitIntervalFoldRight u₂ = unitIntervalFoldRight u₁ := by
      ext; simp [u₁, u₂]; norm_num
    have hu₁S : unitIntervalFoldRight u₁ ∈ S :=
      show u₁ ∈ unitIntervalFoldRight ⁻¹' S from hS.symm ▸ mem_singleton u₁
    have hu₂_mem : u₂ ∈ ({u₁} : Set UnitInterval) :=
      hS ▸ show unitIntervalFoldRight u₂ ∈ S from hsame ▸ hu₁S
    have hval : (2 / 3 : ℝ) = 1 := congrArg Subtype.val (mem_singleton_iff.mp hu₂_mem)
    norm_num at hval
  have hnot_GF : ¬ (unitIntervalFoldRightSigmaAlgebra ≤ unitIntervalFoldLeftSigmaAlgebra) := by
    intro hle
    let u₀ : UnitInterval := ⟨0, ⟨by norm_num, by norm_num⟩⟩
    let u₃ : UnitInterval := ⟨1 / 3, ⟨by norm_num, by norm_num⟩⟩
    have h0_G : MeasurableSet[unitIntervalFoldRightSigmaAlgebra] ({u₀} : Set UnitInterval) := by
      refine ⟨{u₀}, measurableSet_singleton u₀, ?_⟩
      ext u; simp only [mem_preimage, mem_singleton_iff, Subtype.ext_iff, coe_unitIntervalFoldRight]
      refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; norm_num [u₀]⟩
      rcases min_cases (u : ℝ) (5 / 3 - (u : ℝ)) with ⟨hm, _⟩ | ⟨hm, _⟩ <;>
        linarith [u.2.1, u.2.2, show (u₀ : ℝ) = 0 from rfl]
    obtain ⟨S, _, hS⟩ := hle {u₀} h0_G
    have hsame : unitIntervalFoldLeft u₃ = unitIntervalFoldLeft u₀ := by
      ext; simp [u₀, u₃]
    have hu₀S : unitIntervalFoldLeft u₀ ∈ S :=
      show u₀ ∈ unitIntervalFoldLeft ⁻¹' S from hS.symm ▸ mem_singleton u₀
    have hu₃_mem : u₃ ∈ ({u₀} : Set UnitInterval) :=
      hS ▸ show unitIntervalFoldLeft u₃ ∈ S from hsame ▸ hu₀S
    have hval : (1 / 3 : ℝ) = 0 := congrArg Subtype.val (mem_singleton_iff.mp hu₃_mem)
    norm_num at hval
  have hFG_cg : @MeasurableSpace.CountablyGenerated UnitInterval
      (unitIntervalFoldLeftSigmaAlgebra ⊓ unitIntervalFoldRightSigmaAlgebra) := by
    rw [hFG_eq]
    exact MeasurableSpace.CountablyGenerated.comap r
  have hA_at : IsAtomicSigmaAlgebra unitIntervalBorel :=
    isAtomicSigmaAlgebra_of_countablyGenerated unitIntervalBorel
  have hFG_at : IsAtomicSigmaAlgebra
      (unitIntervalFoldLeftSigmaAlgebra ⊓ unitIntervalFoldRightSigmaAlgebra) :=
    @isAtomicSigmaAlgebra_of_countablyGenerated _ _ hFG_cg
  have hFG_uncount : ¬ ({K : Set UnitInterval |
      IsSigmaAtom (unitIntervalFoldLeftSigmaAlgebra ⊓ unitIntervalFoldRightSigmaAlgebra)
        K}).Countable := by
    intro hcnt
    let emb : Set.Icc (1 / 3 : ℝ) (2 / 3) → UnitInterval :=
      fun x ↦ ⟨x.1, ⟨by linarith [x.2.1], by linarith [x.2.2]⟩⟩
    have hr_emb : ∀ x, r (emb x) = emb x := fun x ↦ by
      ext; simp only [r, Function.comp_apply, coe_unitIntervalFoldLeft, coe_unitIntervalFoldRight]
      change min (max x.1 (1 / 3 - x.1)) (5 / 3 - max x.1 (1 / 3 - x.1)) = x.1
      rw [max_eq_left (by linarith [x.2.1]), min_eq_left (by linarith [x.2.2])]
    let atomMap : Set.Icc (1 / 3 : ℝ) (2 / 3) → Set UnitInterval :=
      fun x ↦ @measurableAtom _
        (unitIntervalFoldLeftSigmaAlgebra ⊓ unitIntervalFoldRightSigmaAlgebra) (emb x)
    have hrange_sub : Set.range atomMap ⊆ {K : Set UnitInterval |
        IsSigmaAtom (unitIntervalFoldLeftSigmaAlgebra ⊓ unitIntervalFoldRightSigmaAlgebra) K} := by
      rintro _ ⟨x, rfl⟩
      exact @isSigmaAtom_measurableAtom_of_countablyGenerated _ _ hFG_cg (emb x)
    have hinj : Injective atomMap := by
      intro x y hxy
      have hx_mem : emb x ∈ atomMap y := hxy ▸ @mem_measurableAtom_self _
        (unitIntervalFoldLeftSigmaAlgebra ⊓ unitIntervalFoldRightSigmaAlgebra) (emb x)
      have hatom_eq : atomMap y = r ⁻¹' {r (emb y)} := by
        dsimp only [atomMap]; rw [hFG_eq]
        exact measurableAtom_comap_eq_preimage_singleton r (emb y)
      rw [hatom_eq, mem_preimage, mem_singleton_iff, hr_emb x, hr_emb y] at hx_mem
      exact Subtype.ext (congrArg (fun z : UnitInterval ↦ z.1) hx_mem)
    have : Countable (Set.range atomMap) := (hcnt.mono hrange_sub).to_subtype
    have hmid_cnt : Countable (Set.Icc (1 / 3 : ℝ) (2 / 3)) :=
      (Equiv.ofInjective atomMap hinj).countable_iff.mpr inferInstance
    have hmid_set : (Set.Icc (1 / 3 : ℝ) (2 / 3)).Countable := Set.countable_coe_iff.mpr hmid_cnt
    rw [Cardinal.Real.Icc_countable_iff] at hmid_set
    norm_num at hmid_set
  have hle_M : (unitIntervalBorel.prod unitIntervalFoldLeftSigmaAlgebra) ⊓
      (unitIntervalBorel.prod unitIntervalFoldRightSigmaAlgebra) ≤
        (inferInstance : MeasurableSpace (UnitInterval × UnitInterval)) :=
    inf_le_left.trans (MeasurableSpace.prod_mono le_rfl hmF_le)
  have hJ_cg : @MeasurableSpace.CountablyGenerated (UnitInterval × UnitInterval)
      ((unitIntervalBorel.prod unitIntervalFoldLeftSigmaAlgebra) ⊓
        (unitIntervalBorel.prod unitIntervalFoldRightSigmaAlgebra)) := by
    rw [hJ_eq]; exact MeasurableSpace.CountablyGenerated.comap (Prod.map id r)
  have hP_cg : @MeasurableSpace.CountablyGenerated (UnitInterval × UnitInterval)
      (unitIntervalBorel.prod
        (unitIntervalFoldLeftSigmaAlgebra ⊓ unitIntervalFoldRightSigmaAlgebra)) := by
    rw [hFG_eq, hprod_comap r]; exact MeasurableSpace.CountablyGenerated.comap (Prod.map id r)
  have hcart : ∀ K : Set (UnitInterval × UnitInterval),
      IsSigmaAtom ((unitIntervalBorel.prod unitIntervalFoldLeftSigmaAlgebra) ⊓
        (unitIntervalBorel.prod unitIntervalFoldRightSigmaAlgebra)) K → IsCartesianProduct K := by
    intro K hK
    obtain ⟨⟨x, u⟩, hxu⟩ := hK.2.1
    rw [hK.eq_measurableAtom hxu]
    have hatom : @measurableAtom (UnitInterval × UnitInterval)
        ((unitIntervalBorel.prod unitIntervalFoldLeftSigmaAlgebra) ⊓
          (unitIntervalBorel.prod unitIntervalFoldRightSigmaAlgebra)) (x, u) =
        Prod.map id r ⁻¹' {Prod.map id r (x, u)} := by
      rw [hJ_eq]; exact measurableAtom_comap_eq_preimage_singleton (Prod.map id r) (x, u)
    rw [hatom]; refine ⟨{x}, r ⁻¹' {r u}, ?_⟩; ext ⟨x', u'⟩; simp
  have hdist :=
    prod_inf_eq_of_atoms_isCartesianProduct_of_sub_stronglyBlackwell hM hle_M hJ_cg hP_cg hcart
  exact ⟨hM, hnot_FG, hnot_GF, hA_at, hFG_at, hFG_uncount, hle_M, hJ_cg, hP_cg, hcart, hdist⟩

end Papers.arxiv_2208_01428

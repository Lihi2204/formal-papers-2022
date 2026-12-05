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
public import Mathlib.Order.Setoid.Partition
public import TauCeti.MeasureTheory.MeasurableSpace.CountablyGenerated

/-!
# Distributivity of Product $\sigma$-Algebras for Countable Partitions

This module formalizes the introductory product-lattice laws and the positive distributivity
results for $\sigma$-algebras given by countable partitions from K. P. S. Bhaskara Rao and
Alexander Steinicke, *Complements and Improvements Regarding Distributivity of the Product for
$\sigma$-Algebras with Respect to the Intersection* (`arXiv:2208.01428v1`), in Lean with standard
axioms.

Given a measurable space $(X, \mathcal{A})$ and two $\sigma$-algebras $\mathcal{F}, \mathcal{G}$
on $U$, the product $\sigma$-algebra always satisfies the inequality
$\mathcal{A} \otimes (\mathcal{F} \cap \mathcal{G}) \subseteq
(\mathcal{A} \otimes \mathcal{F}) \cap (\mathcal{A} \otimes \mathcal{G})$ and distributes over
suprema: $(\mathcal{A} \otimes \mathcal{F}) \vee (\mathcal{A} \otimes \mathcal{G}) =
\mathcal{A} \otimes (\mathcal{F} \vee \mathcal{G})$. Equality in the intersection law holds
whenever $\mathcal{A}$, $\mathcal{F}$, $\mathcal{G}$, or $\mathcal{F} \cap \mathcal{G}$ is given
by a countable partition, and more generally whenever at least one of $\mathcal{A}, \mathcal{F},
\mathcal{G}$ has the property that every countably generated sub-$\sigma$-algebra is given by a
countable partition (such as the countable-cocountable $\sigma$-algebra).

## Main declarations

- `Papers.arxiv_2208_01428.prod_inf_le_inf_prod`,
  `Papers.arxiv_2208_01428.prod_sup_eq_sup_prod`: general inclusion with respect to $\cap$ and
  exact distributivity of $\otimes$ with respect to $\vee$.
- `Papers.arxiv_2208_01428.IsGivenByCountablePartition`,
  `Papers.arxiv_2208_01428.isGivenByCountablePartition_def`,
  `Papers.arxiv_2208_01428.isGivenByCountablePartition_iff`,
  `Papers.arxiv_2208_01428.isGivenByCountablePartition_iff_isPartition_generateFrom`:
  $\sigma$-algebras given by a countable partition and equivalence with generation by a countable
  `Setoid.IsPartition`.
- `Papers.arxiv_2208_01428.IsGivenByCountablePartition.countablyGenerated`,
  `Papers.arxiv_2208_01428.isGivenByCountablePartition_of_countable`,
  `Papers.arxiv_2208_01428.measurableSet_prod_iff_existsUnique_pieceFamily`,
  `Papers.arxiv_2208_01428.IsGivenByCountablePartition.of_le`: countable generation, automatic
  satisfaction on countable carriers, existence and uniqueness of piece-indexed rectangle-union
  decompositions in $\mathcal{C} \otimes \mathcal{D}$, and downward closure to
  sub-$\sigma$-algebras.
- `Papers.arxiv_2208_01428.prod_inf_eq_of_isGivenByCountablePartition_left`,
  `Papers.arxiv_2208_01428.prod_inf_eq_of_isGivenByCountablePartition_inf`,
  `Papers.arxiv_2208_01428.prod_inf_eq_of_isGivenByCountablePartition_right`: distributivity
  $(\mathcal{A} \otimes \mathcal{F}) \cap (\mathcal{A} \otimes \mathcal{G}) =
  \mathcal{A} \otimes (\mathcal{F} \cap \mathcal{G})$ when $\mathcal{A}$,
  $\mathcal{F} \cap \mathcal{G}$, or one of $\mathcal{F}, \mathcal{G}$ is given by a countable
  partition.
- `Papers.arxiv_2208_01428.HasCountablePartitionSubalgebras`,
  `Papers.arxiv_2208_01428.hasCountablePartitionSubalgebras_def`,
  `Papers.arxiv_2208_01428.hasCountablePartitionSubalgebras_iff`,
  `Papers.arxiv_2208_01428.hasCountablePartitionSubalgebras_countableCocountable`,
  `Papers.arxiv_2208_01428.not_isGivenByCountablePartition_countableCocountable`,
  `Papers.arxiv_2208_01428.infinite_and_countablyGenerated_countableCocountable_nat`,
  `Papers.arxiv_2208_01428.prod_inf_eq_of_hasCountablePartitionSubalgebras`: $\sigma$-algebras
  whose countably generated sub-$\sigma$-algebras are given by countable partitions, verification
  for `MeasurableSpace.countableCocountable`, failure of `IsGivenByCountablePartition` on
  uncountable types, counterexample on `ℕ` to the "any infinite set" remark, and distributivity
  when one of $\mathcal{A}, \mathcal{F}, \mathcal{G}$ has this property.
- `Papers.arxiv_2208_01428.isGivenByCountablePartition_bot`,
  `Papers.arxiv_2208_01428.prod_inf_eq_of_inf_eq_bot`,
  `Papers.arxiv_2208_01428.isGivenByCountablePartition_of_finite_measurableSet`,
  `Papers.arxiv_2208_01428.prod_inf_eq_of_finite_inf`: specializations to the trivial and finite
  intersection $\sigma$-algebras.

## Source correspondence

`main.tex` (`arXiv:2208.01428v1`):
- Section 1, display inclusions after  (lines 179–187):
  `prod_inf_le_inf_prod`, `prod_sup_eq_sup_prod`.
- Section 2, opening paragraph (line 199):
  `IsGivenByCountablePartition`, `isGivenByCountablePartition_iff_isPartition_generateFrom`,
  `IsGivenByCountablePartition.countablyGenerated`, `isGivenByCountablePartition_of_countable`,
  `measurableSet_prod_iff_existsUnique_pieceFamily`.
- Section 2, first theorem (lines 200–207):
  `prod_inf_eq_of_isGivenByCountablePartition_left`.
- Section 2, second theorem and sub-$\sigma$-algebra step (lines 211–221):
  `IsGivenByCountablePartition.of_le`, `prod_inf_eq_of_isGivenByCountablePartition_inf`,
  `prod_inf_eq_of_isGivenByCountablePartition_right`.
- Section 2, countable-cocountable discussion and first part of
  (lines 223–238):
  `HasCountablePartitionSubalgebras`, `hasCountablePartitionSubalgebras_countableCocountable`,
  `not_isGivenByCountablePartition_countableCocountable`,
  `infinite_and_countablyGenerated_countableCocountable_nat`,
  `prod_inf_eq_of_hasCountablePartitionSubalgebras` (the second part of
   relies on Section 3 and is formalized in
  `UncountableCounterexamples.lean`).
- Section 2, closing remark (line 245):
  `isGivenByCountablePartition_bot`, `prod_inf_eq_of_inf_eq_bot`,
  `isGivenByCountablePartition_of_finite_measurableSet`, `prod_inf_eq_of_finite_inf`.

## Formalization Notes

In `main.tex` (line 223), a parenthetical remark states that the
countable-cocountable $\sigma$-algebra on any infinite set is not countably generated. In fact,
countable generation fails precisely on uncountable sets, while on the countably infinite set `ℕ`
the countable-cocountable $\sigma$-algebra is countably generated (witnessed by
`Papers.arxiv_2208_01428.infinite_and_countablyGenerated_countableCocountable_nat`; see
`README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2208_01428

open MeasurableSpace Set
open scoped MeasureTheory

/-! ### Basic product $\sigma$-algebra laws -/

section BasicLaws

variable {X U : Type*}

/-- For any $\sigma$-algebra `mA` on `X` and $\sigma$-algebras `mF`, `mG` on `U`, the product with
their intersection is coarser than the intersection of the two product $\sigma$-algebras:
$\mathcal{A} \otimes (\mathcal{F} \cap \mathcal{G}) \le
(\mathcal{A} \otimes \mathcal{F}) \cap (\mathcal{A} \otimes \mathcal{G})$. -/
theorem prod_inf_le_inf_prod (mA : MeasurableSpace X) (mF mG : MeasurableSpace U) :
    mA.prod (mF ⊓ mG) ≤ (mA.prod mF) ⊓ (mA.prod mG) :=
  le_inf (prod_mono le_rfl inf_le_left) (prod_mono le_rfl inf_le_right)

/-- The product $\sigma$-algebra distributes over the supremum $\vee$ of $\sigma$-algebras in the
right factor:
$(\mathcal{A} \otimes \mathcal{F}) \vee (\mathcal{A} \otimes \mathcal{G}) =
\mathcal{A} \otimes (\mathcal{F} \vee \mathcal{G})$. -/
theorem prod_sup_eq_sup_prod (mA : MeasurableSpace X) (mF mG : MeasurableSpace U) :
    (mA.prod mF) ⊔ (mA.prod mG) = mA.prod (mF ⊔ mG) := by
  simp only [MeasurableSpace.prod, comap_sup]
  ac_rfl

end BasicLaws

/-! ### $\sigma$-algebras given by countable partitions -/

section CountablePartitionDefs

variable {Y Z : Type*}

/-- A $\sigma$-algebra `m` on `Y` is given by a countable partition if there exists an at most
countable pairwise disjoint family `P` of nonempty subsets of `Y` such that the `m`-measurable sets
are precisely the unions of subfamilies of `P`. -/
def IsGivenByCountablePartition (m : MeasurableSpace Y) : Prop :=
  ∃ P : Set (Set Y), P.Countable ∧ (∀ C ∈ P, C.Nonempty) ∧ P.PairwiseDisjoint id ∧
    ∀ A : Set Y, MeasurableSet[m] A ↔ ∃ S ⊆ P, A = ⋃₀ S

/-- Explicit predicate unfolding for `IsGivenByCountablePartition`. -/
theorem isGivenByCountablePartition_def {m : MeasurableSpace Y} :
    IsGivenByCountablePartition m =
      ∃ P : Set (Set Y), P.Countable ∧ (∀ C ∈ P, C.Nonempty) ∧ P.PairwiseDisjoint id ∧
        ∀ A : Set Y, MeasurableSet[m] A ↔ ∃ S ⊆ P, A = ⋃₀ S :=
  rfl

/-- A $\sigma$-algebra `m` is given by a countable partition if and only if its measurable sets are
the unions of subfamilies of an at most countable pairwise disjoint family of nonempty sets. -/
@[simp, grind =]
theorem isGivenByCountablePartition_iff {m : MeasurableSpace Y} :
    IsGivenByCountablePartition m ↔
      ∃ P : Set (Set Y), P.Countable ∧ (∀ C ∈ P, C.Nonempty) ∧ P.PairwiseDisjoint id ∧
        ∀ A : Set Y, MeasurableSet[m] A ↔ ∃ S ⊆ P, A = ⋃₀ S :=
  Iff.rfl

/-- For an at most countable partition `P` of `Y`, the `generateFrom P`-measurable sets are
precisely the unions of subfamilies of `P`. -/
private lemma measurableSet_generateFrom_of_countable_isPartition {P : Set (Set Y)}
    (hP : Setoid.IsPartition P) (hP_cnt : P.Countable) (A : Set Y) :
    MeasurableSet[generateFrom P] A ↔ ∃ S ⊆ P, A = ⋃₀ S := by
  let mP : MeasurableSpace Y :=
    { MeasurableSet' B := ∃ S ⊆ P, B = ⋃₀ S
      measurableSet_empty := ⟨∅, empty_subset P, sUnion_empty.symm⟩
      measurableSet_compl := by
        rintro _ ⟨S, hSP, rfl⟩
        refine ⟨P \ S, sdiff_subset, ?_⟩
        ext y
        obtain ⟨C, ⟨hCP, hyC⟩, hCuniq⟩ := hP.2 y
        simp only [mem_compl_iff, mem_sUnion, mem_sdiff]
        constructor
        · intro hny
          exact ⟨C, ⟨hCP, fun hCS ↦ hny ⟨C, hCS, hyC⟩⟩, hyC⟩
        · rintro ⟨C', ⟨hC'P, hC'S⟩, hyC'⟩ ⟨C'', hC''S, hyC''⟩
          have h1 : C' = C := hCuniq C' ⟨hC'P, hyC'⟩
          have h2 : C'' = C := hCuniq C'' ⟨hSP hC''S, hyC''⟩
          exact hC'S (h1.trans h2.symm ▸ hC''S)
      measurableSet_iUnion := by
        intro f hf
        choose S hSP hfS using hf
        refine ⟨⋃ n, S n, iUnion_subset hSP, ?_⟩
        rw [sUnion_iUnion]
        exact iUnion_congr hfS }
  have hmP_eq : generateFrom P = mP := by
    refine le_antisymm ?_ ?_
    · refine generateFrom_le fun C hCP ↦
        ⟨{C}, singleton_subset_iff.mpr hCP, (sUnion_singleton C).symm⟩
    · rintro B ⟨S, hSP, rfl⟩
      exact MeasurableSet.sUnion (hP_cnt.mono hSP) fun C hCS ↦ measurableSet_generateFrom (hSP hCS)
  exact MeasurableSpace.ext_iff.mp hmP_eq A

/-- A $\sigma$-algebra `m` on `Y` is given by a countable partition if and only if it is generated
by an at most countable `Setoid.IsPartition` of `Y`. -/
theorem isGivenByCountablePartition_iff_isPartition_generateFrom {m : MeasurableSpace Y} :
    IsGivenByCountablePartition m ↔
      ∃ P : Set (Set Y), Setoid.IsPartition P ∧ P.Countable ∧ m = generateFrom P := by
  constructor
  · rintro ⟨P, hP_cnt, hP_ne, hP_disj, hP_gen⟩
    have hcover : ∀ y : Y, ∃ C ∈ P, y ∈ C := by
      intro y
      obtain ⟨S, hSP, huniv⟩ := (hP_gen univ).mp (@MeasurableSet.univ Y m)
      have hy : y ∈ ⋃₀ S := huniv ▸ mem_univ y
      obtain ⟨C, hCS, hyC⟩ := mem_sUnion.mp hy
      exact ⟨C, hSP hCS, hyC⟩
    have hnot_empty : (∅ : Set Y) ∉ P := fun he ↦ (hP_ne ∅ he).ne_empty rfl
    have hPart : Setoid.IsPartition P :=
      hP_disj.isPartition_of_exists_of_ne_empty hcover hnot_empty
    refine ⟨P, hPart, hP_cnt, ?_⟩
    ext A
    rw [hP_gen A, measurableSet_generateFrom_of_countable_isPartition hPart hP_cnt A]
  · rintro ⟨P, hPart, hP_cnt, rfl⟩
    refine ⟨P, hP_cnt, fun C hCP ↦ Setoid.nonempty_of_mem_partition hPart hCP,
      hPart.pairwiseDisjoint, ?_⟩
    intro A
    exact measurableSet_generateFrom_of_countable_isPartition hPart hP_cnt A

/-- Every $\sigma$-algebra given by a countable partition is countably generated. -/
theorem IsGivenByCountablePartition.countablyGenerated {m : MeasurableSpace Y}
    (hm : IsGivenByCountablePartition m) : @MeasurableSpace.CountablyGenerated Y m := by
  obtain ⟨P, -, hP_cnt, hP_eq⟩ := isGivenByCountablePartition_iff_isPartition_generateFrom.mp hm
  exact @MeasurableSpace.CountablyGenerated.mk Y m ⟨P, hP_cnt, hP_eq⟩

/-- On an at most countable type `Y`, every $\sigma$-algebra is given by a countable partition
(namely, its measurable atoms). -/
theorem isGivenByCountablePartition_of_countable [Countable Y] (m : MeasurableSpace Y) :
    IsGivenByCountablePartition m := by
  let : MeasurableSpace Y := m
  refine ⟨range (@measurableAtom Y m), countable_range _, ?_, ?_, ?_⟩
  · rintro _ ⟨y, rfl⟩
    exact ⟨y, mem_measurableAtom_self y⟩
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne
    refine disjoint_measurableAtom_of_notMem fun hx ↦ hne ?_
    exact measurableAtom_eq_of_mem hx
  · intro A
    constructor
    · intro hA
      refine ⟨(@measurableAtom Y m) '' A, image_subset_range _ _, ?_⟩
      ext y
      simp only [mem_sUnion, mem_image, exists_exists_and_eq_and]
      refine ⟨fun hy ↦ ⟨y, hy, mem_measurableAtom_self y⟩, ?_⟩
      rintro ⟨x, hxA, hyx⟩
      exact measurableAtom_subset hA hxA hyx
    · rintro ⟨S, hSP, rfl⟩
      have hScnt : S.Countable := (countable_range (@measurableAtom Y m)).mono hSP
      refine MeasurableSet.sUnion hScnt fun C hCS ↦ ?_
      obtain ⟨y, rfl⟩ := hSP hCS
      exact MeasurableSet.measurableAtom_of_countable y

/-- If `mC` on `Y` is given by a countable partition `P`, then a subset `B` of `Y × Z` is
measurable in `mC.prod mD` if and only if it admits a unique representation
`B = ⋃ C : P, C.1 ×ˢ D C` with each `D C` measurable in `mD`. -/
theorem measurableSet_prod_iff_existsUnique_pieceFamily {mC : MeasurableSpace Y}
    {P : Set (Set Y)} (hP_cnt : P.Countable) (hP_ne : ∀ C ∈ P, C.Nonempty)
    (hP_disj : P.PairwiseDisjoint id)
    (hP_gen : ∀ A : Set Y, MeasurableSet[mC] A ↔ ∃ S ⊆ P, A = ⋃₀ S)
    (mD : MeasurableSpace Z) (B : Set (Y × Z)) :
    MeasurableSet[mC.prod mD] B ↔
      ∃! D : P → Set Z, (∀ C : P, MeasurableSet[mD] (D C)) ∧ B = ⋃ C : P, C.1 ×ˢ D C := by
  have : Countable P := hP_cnt.to_subtype
  have hcover : ∀ y : Y, ∃ C : P, y ∈ C.1 := by
    intro y
    obtain ⟨S, hSP, huniv⟩ := (hP_gen univ).mp (@MeasurableSet.univ Y mC)
    have hy : y ∈ ⋃₀ S := huniv ▸ mem_univ y
    obtain ⟨C, hCS, hyC⟩ := mem_sUnion.mp hy
    exact ⟨⟨C, hSP hCS⟩, hyC⟩
  have huniq_piece : ∀ {C C' : P} {y : Y}, y ∈ C.1 → y ∈ C'.1 → C = C' := by
    intro C C' y hy hy'
    apply Subtype.ext
    by_contra hne
    exact Set.disjoint_left.mp (hP_disj C.2 C'.2 hne) hy hy'
  have hD_unique : ∀ {D₁ D₂ : P → Set Z},
      (⋃ C : P, C.1 ×ˢ D₁ C) = (⋃ C : P, C.1 ×ˢ D₂ C) → D₁ = D₂ := by
    intro D₁ D₂ heq
    funext C
    obtain ⟨y, hyC⟩ := hP_ne C.1 C.2
    ext z
    have hmem : (y, z) ∈ (⋃ C' : P, C'.1 ×ˢ D₁ C') ↔ (y, z) ∈ (⋃ C' : P, C'.1 ×ˢ D₂ C') := by
      rw [heq]
    have hiff : ∀ D : P → Set Z, (y, z) ∈ (⋃ C' : P, C'.1 ×ˢ D C') ↔ z ∈ D C := by
      intro D
      simp only [mem_iUnion, mem_prod]
      refine ⟨?_, fun hz ↦ ⟨C, hyC, hz⟩⟩
      rintro ⟨C', hyC', hz⟩
      rwa [← huniq_piece hyC hyC'] at hz
    exact (hiff D₁).symm.trans (hmem.trans (hiff D₂))
  constructor
  · intro hB
    have hex : ∃ F : P → Set Z, (∀ C : P, MeasurableSet[mD] (F C)) ∧ B = ⋃ C : P, C.1 ×ˢ F C := by
      let mProd : MeasurableSpace (Y × Z) :=
        { MeasurableSet' E := ∃ F : P → Set Z, (∀ C : P, MeasurableSet[mD] (F C)) ∧
            E = ⋃ C : P, C.1 ×ˢ F C
          measurableSet_empty := ⟨fun _ ↦ ∅, fun _ ↦ @MeasurableSet.empty Z mD, by simp⟩
          measurableSet_compl := by
            rintro _ ⟨F, hFm, rfl⟩
            refine ⟨fun C ↦ (F C)ᶜ, fun C ↦ (hFm C).compl, ?_⟩
            ext ⟨y, z⟩
            obtain ⟨C, hyC⟩ := hcover y
            simp only [mem_compl_iff, mem_iUnion, mem_prod]
            constructor
            · intro hnyz
              exact ⟨C, hyC, fun hz ↦ hnyz ⟨C, hyC, hz⟩⟩
            · rintro ⟨C', hyC', hnz⟩ ⟨C'', hyC'', hz⟩
              have heqC : C' = C'' := huniq_piece hyC' hyC''
              exact hnz (heqC ▸ hz)
          measurableSet_iUnion := by
            intro g hg
            choose F hFm hgF using hg
            refine ⟨fun C ↦ ⋃ n, F n C, fun C ↦ MeasurableSet.iUnion fun n ↦ hFm n C, ?_⟩
            ext ⟨y, z⟩
            simp only [hgF, mem_iUnion, mem_prod]
            exact ⟨fun ⟨n, C, hy, hz⟩ ↦ ⟨C, hy, n, hz⟩, fun ⟨C, hy, n, hz⟩ ↦ ⟨n, C, hy, hz⟩⟩ }
      have hle : mC.prod mD ≤ mProd := by
        refine sup_le ?_ ?_
        · rintro _ ⟨A, hA, rfl⟩
          obtain ⟨S, hSP, rfl⟩ := (hP_gen A).mp hA
          classical
          refine ⟨fun C ↦ if C.1 ∈ S then univ else ∅, ?_, ?_⟩
          · intro C
            dsimp only
            split_ifs
            · exact @MeasurableSet.univ Z mD
            · exact @MeasurableSet.empty Z mD
          · ext ⟨y, z⟩
            simp only [mem_preimage, mem_sUnion, mem_iUnion, mem_prod]
            constructor
            · rintro ⟨C, hCS, hyC⟩
              exact ⟨⟨C, hSP hCS⟩, hyC, by simp [hCS]⟩
            · rintro ⟨C, hyC, hz⟩
              by_cases hCS : C.1 ∈ S
              · exact ⟨C.1, hCS, hyC⟩
              · simp [hCS] at hz
        · rintro _ ⟨E, hE, rfl⟩
          refine ⟨fun _ ↦ E, fun _ ↦ hE, ?_⟩
          ext ⟨y, z⟩
          obtain ⟨C, hyC⟩ := hcover y
          simp only [mem_preimage, mem_iUnion, mem_prod]
          exact ⟨fun hz ↦ ⟨C, hyC, hz⟩, fun ⟨_, _, hz⟩ ↦ hz⟩
      exact hle B hB
    obtain ⟨F, hFm, hBF⟩ := hex
    refine ⟨F, ⟨hFm, hBF⟩, ?_⟩
    rintro F' ⟨-, hBF'⟩
    exact hD_unique (hBF'.symm.trans hBF)
  · rintro ⟨D, ⟨hDm, rfl⟩, -⟩
    refine @MeasurableSet.iUnion (Y × Z) P (mC.prod mD) _ _ fun C ↦ ?_
    have hCm : MeasurableSet[mC] C.1 :=
      (hP_gen C.1).mpr ⟨{C.1}, singleton_subset_iff.mpr C.2, (sUnion_singleton C.1).symm⟩
    exact @MeasurableSet.prod Y Z mC mD C.1 (D C) hCm (hDm C)

/-- Any sub-$\sigma$-algebra `m' ≤ m` of a $\sigma$-algebra `m` given by a countable partition is
itself given by a countable partition. -/
theorem IsGivenByCountablePartition.of_le {m' m : MeasurableSpace Y} (hle : m' ≤ m)
    (hm : IsGivenByCountablePartition m) : IsGivenByCountablePartition m' := by
  obtain ⟨P, hP_cnt, hP_ne, hP_disj, hP_gen⟩ := hm
  have : Countable P := hP_cnt.to_subtype
  have hcover : ∀ y : Y, ∃ C : P, y ∈ C.1 := by
    intro y
    obtain ⟨S, hSP, huniv⟩ := (hP_gen univ).mp (@MeasurableSet.univ Y m)
    have hy : y ∈ ⋃₀ S := huniv ▸ mem_univ y
    obtain ⟨C, hCS, hyC⟩ := mem_sUnion.mp hy
    exact ⟨⟨C, hSP hCS⟩, hyC⟩
  have huniq_piece : ∀ {C C' : P} {y : Y}, y ∈ C.1 → y ∈ C'.1 → C = C' := by
    intro C C' y hy hy'
    apply Subtype.ext
    by_contra hne
    exact Set.disjoint_left.mp (hP_disj C.2 C'.2 hne) hy hy'
  let u : Set P → Set Y := fun S ↦ ⋃ C ∈ S, C.1
  have hu_empty : u ∅ = ∅ := by simp [u]
  have hu_iUnion : ∀ f : ℕ → Set P, u (⋃ n, f n) = ⋃ n, u (f n) := by
    intro f
    ext y
    simp only [u, mem_iUnion]
    exact ⟨fun ⟨C, ⟨n, hn⟩, hy⟩ ↦ ⟨n, C, hn, hy⟩, fun ⟨n, C, hn, hy⟩ ↦ ⟨C, ⟨n, hn⟩, hy⟩⟩
  have hu_compl : ∀ S : Set P, u Sᶜ = (u S)ᶜ := by
    intro S
    ext y
    obtain ⟨C, hyC⟩ := hcover y
    simp only [u, mem_iUnion, mem_compl_iff]
    constructor
    · rintro ⟨C', hC'nS, hyC'⟩ ⟨C'', hC''S, hyC''⟩
      have heq : C' = C'' := huniq_piece hyC' hyC''
      exact hC'nS (heq ▸ hC''S)
    · intro hny
      exact ⟨C, fun hCS ↦ hny ⟨C, hCS, hyC⟩, hyC⟩
  let mP : MeasurableSpace P :=
    { MeasurableSet' S := MeasurableSet[m'] (u S)
      measurableSet_empty := by
        rw [hu_empty]
        exact @MeasurableSet.empty Y m'
      measurableSet_compl S hS := by
        rw [hu_compl]
        exact hS.compl
      measurableSet_iUnion f hf := by
        rw [hu_iUnion]
        exact MeasurableSet.iUnion hf }
  obtain ⟨Q, hQ_cnt, hQ_ne, hQ_disj, hQ_gen⟩ := isGivenByCountablePartition_of_countable mP
  refine ⟨u '' Q, hQ_cnt.image u, ?_, ?_, ?_⟩
  · rintro _ ⟨T, hTQ, rfl⟩
    obtain ⟨C, hCT⟩ := hQ_ne T hTQ
    obtain ⟨y, hyC⟩ := hP_ne C.1 C.2
    exact ⟨y, mem_biUnion hCT hyC⟩
  · rintro _ ⟨T₁, hT₁Q, rfl⟩ _ ⟨T₂, hT₂Q, rfl⟩ hne
    have hTne : T₁ ≠ T₂ := fun h ↦ hne (congrArg u h)
    refine Set.disjoint_left.mpr ?_
    intro y hy₁ hy₂
    obtain ⟨C₁, hC₁T₁, hyC₁⟩ := mem_iUnion₂.mp hy₁
    obtain ⟨C₂, hC₂T₂, hyC₂⟩ := mem_iUnion₂.mp hy₂
    have hCeq : C₁ = C₂ := huniq_piece hyC₁ hyC₂
    exact Set.disjoint_left.mp (hQ_disj hT₁Q hT₂Q hTne) hC₁T₁ (hCeq ▸ hC₂T₂)
  · intro A
    constructor
    · intro hA
      obtain ⟨S₀, hS₀P, rfl⟩ := (hP_gen A).mp (hle A hA)
      let S : Set P := Subtype.val ⁻¹' S₀
      have huS : u S = ⋃₀ S₀ := by
        ext y
        simp only [u, S, mem_iUnion, mem_preimage, mem_sUnion]
        exact ⟨fun ⟨C, hCS₀, hyC⟩ ↦ ⟨C.1, hCS₀, hyC⟩,
          fun ⟨C, hCS₀, hyC⟩ ↦ ⟨⟨C, hS₀P hCS₀⟩, hCS₀, hyC⟩⟩
      have hSm : MeasurableSet[mP] S := by
        change MeasurableSet[m'] (u S)
        rwa [huS]
      obtain ⟨R, hRQ, hSR⟩ := (hQ_gen S).mp hSm
      refine ⟨u '' R, image_mono hRQ, ?_⟩
      rw [← huS, hSR]
      ext y
      simp only [u, sUnion_image, mem_sUnion, mem_iUnion]
      exact ⟨fun ⟨C, ⟨T, hTR, hCT⟩, hyC⟩ ↦ ⟨T, hTR, C, hCT, hyC⟩,
        fun ⟨T, hTR, C, hCT, hyC⟩ ↦ ⟨C, ⟨T, hTR, hCT⟩, hyC⟩⟩
    · rintro ⟨R', hR'uQ, rfl⟩
      have hR'cnt : R'.Countable := (hQ_cnt.image u).mono hR'uQ
      refine @MeasurableSet.sUnion Y m' R' hR'cnt fun B hBR' ↦ ?_
      obtain ⟨T, hTQ, rfl⟩ := hR'uQ hBR'
      have hTm : MeasurableSet[mP] T :=
        (hQ_gen T).mpr ⟨{T}, singleton_subset_iff.mpr hTQ, (sUnion_singleton T).symm⟩
      exact hTm

end CountablePartitionDefs

/-! ### Distributivity when a factor or the intersection is given by a countable partition -/

section DistributivityCountablePartition

variable {X U : Type*}

/-- If `mA` is given by a countable partition of `X`, then for any $\sigma$-algebras `mF`, `mG` on
`U`, the product $\sigma$-algebra distributes over the intersection:
$(\mathcal{A} \otimes \mathcal{F}) \cap (\mathcal{A} \otimes \mathcal{G}) =
\mathcal{A} \otimes (\mathcal{F} \cap \mathcal{G})$. -/
theorem prod_inf_eq_of_isGivenByCountablePartition_left {mA : MeasurableSpace X}
    (hA : IsGivenByCountablePartition mA) (mF mG : MeasurableSpace U) :
    (mA.prod mF) ⊓ (mA.prod mG) = mA.prod (mF ⊓ mG) := by
  refine le_antisymm ?_ (prod_inf_le_inf_prod mA mF mG)
  obtain ⟨P, hP_cnt, hP_ne, hP_disj, hP_gen⟩ := hA
  have : Countable P := hP_cnt.to_subtype
  intro B ⟨hBF, hBG⟩
  obtain ⟨F, ⟨hFm, hBF_eq⟩, -⟩ :=
    (measurableSet_prod_iff_existsUnique_pieceFamily hP_cnt hP_ne hP_disj hP_gen mF B).mp hBF
  have hGm : ∀ C : P, MeasurableSet[mG] (F C) := by
    intro C
    obtain ⟨x, hxC⟩ := hP_ne C.1 C.2
    have hsec : Prod.mk x ⁻¹' B = F C := by
      ext u
      rw [hBF_eq]
      simp only [mem_preimage, mem_iUnion, mem_prod]
      refine ⟨?_, fun hu ↦ ⟨C, hxC, hu⟩⟩
      rintro ⟨C', hxC', hu⟩
      have hCeq : C' = C := by
        apply Subtype.ext
        by_contra hne
        exact Set.disjoint_left.mp (hP_disj C'.2 C.2 hne) hxC' hxC
      rwa [hCeq] at hu
    rw [← hsec]
    exact @measurable_prodMk_left X U mA mG x B hBG
  rw [hBF_eq]
  refine @MeasurableSet.iUnion (X × U) P (mA.prod (mF ⊓ mG)) _ _ fun C ↦ ?_
  have hCm : MeasurableSet[mA] C.1 :=
    (hP_gen C.1).mpr ⟨{C.1}, singleton_subset_iff.mpr C.2, (sUnion_singleton C.1).symm⟩
  exact @MeasurableSet.prod X U mA (mF ⊓ mG) C.1 (F C) hCm ⟨hFm C, hGm C⟩

/-- If the intersection `mF ⊓ mG` on `U` is given by a countable partition, then for any
$\sigma$-algebra `mA` on `X`, the product $\sigma$-algebra distributes over the intersection:
$(\mathcal{A} \otimes \mathcal{F}) \cap (\mathcal{A} \otimes \mathcal{G}) =
\mathcal{A} \otimes (\mathcal{F} \cap \mathcal{G})$. -/
theorem prod_inf_eq_of_isGivenByCountablePartition_inf (mA : MeasurableSpace X)
    {mF mG : MeasurableSpace U} (hFG : IsGivenByCountablePartition (mF ⊓ mG)) :
    (mA.prod mF) ⊓ (mA.prod mG) = mA.prod (mF ⊓ mG) := by
  refine le_antisymm ?_ (prod_inf_le_inf_prod mA mF mG)
  obtain ⟨P, hP_cnt, hP_ne, hP_disj, hP_gen⟩ := hFG
  have : Countable P := hP_cnt.to_subtype
  intro B ⟨hBF, hBG⟩
  have hBx_mem : ∀ x : X, MeasurableSet[mF ⊓ mG] (Prod.mk x ⁻¹' B) := fun x ↦
    ⟨@measurable_prodMk_left X U mA mF x B hBF, @measurable_prodMk_left X U mA mG x B hBG⟩
  let A : P → Set X := fun H ↦ {x : X | H.1 ⊆ Prod.mk x ⁻¹' B}
  have hA_eq : ∀ H : P, A H = (fun x : X ↦ (x, (hP_ne H.1 H.2).some)) ⁻¹' B := by
    intro H
    let uH : U := (hP_ne H.1 H.2).some
    have huH : uH ∈ H.1 := (hP_ne H.1 H.2).some_mem
    ext x
    simp only [A, mem_ofPred_eq, mem_preimage]
    refine ⟨fun hsub ↦ hsub huH, fun hxu ↦ ?_⟩
    obtain ⟨S, hSP, hBxS⟩ := (hP_gen (Prod.mk x ⁻¹' B)).mp (hBx_mem x)
    have huS : uH ∈ ⋃₀ S := hBxS ▸ hxu
    obtain ⟨H', hH'S, huH'⟩ := mem_sUnion.mp huS
    have hHeq : H.1 = H' := by
      by_contra hne
      exact Set.disjoint_left.mp (hP_disj H.2 (hSP hH'S) hne) huH huH'
    rw [hBxS, hHeq]
    exact subset_sUnion_of_mem hH'S
  have hAm : ∀ H : P, MeasurableSet[mA] (A H) := by
    intro H
    rw [hA_eq H]
    exact @measurable_prodMk_right X U mA mF ((hP_ne H.1 H.2).some) B hBF
  have hB_eq : B = ⋃ H : P, A H ×ˢ H.1 := by
    ext ⟨x, u⟩
    simp only [A, mem_iUnion, mem_prod, mem_ofPred_eq]
    constructor
    · intro hxu
      obtain ⟨S, hSP, hBxS⟩ := (hP_gen (Prod.mk x ⁻¹' B)).mp (hBx_mem x)
      have huS : u ∈ ⋃₀ S := hBxS ▸ hxu
      obtain ⟨H, hHS, huH⟩ := mem_sUnion.mp huS
      refine ⟨⟨H, hSP hHS⟩, ?_, huH⟩
      rw [hBxS]
      exact subset_sUnion_of_mem hHS
    · rintro ⟨H, hxH, huH⟩
      exact hxH huH
  rw [hB_eq]
  refine @MeasurableSet.iUnion (X × U) P (mA.prod (mF ⊓ mG)) _ _ fun H ↦ ?_
  have hHm : MeasurableSet[mF ⊓ mG] H.1 :=
    (hP_gen H.1).mpr ⟨{H.1}, singleton_subset_iff.mpr H.2, (sUnion_singleton H.1).symm⟩
  exact @MeasurableSet.prod X U mA (mF ⊓ mG) (A H) H.1 (hAm H) hHm

/-- If at least one of `mF` and `mG` on `U` is given by a countable partition, then for any
$\sigma$-algebra `mA` on `X`, the product $\sigma$-algebra distributes over the intersection:
$(\mathcal{A} \otimes \mathcal{F}) \cap (\mathcal{A} \otimes \mathcal{G}) =
\mathcal{A} \otimes (\mathcal{F} \cap \mathcal{G})$. -/
theorem prod_inf_eq_of_isGivenByCountablePartition_right (mA : MeasurableSpace X)
    {mF mG : MeasurableSpace U}
    (h : IsGivenByCountablePartition mF ∨ IsGivenByCountablePartition mG) :
    (mA.prod mF) ⊓ (mA.prod mG) = mA.prod (mF ⊓ mG) := by
  refine prod_inf_eq_of_isGivenByCountablePartition_inf mA ?_
  rcases h with hF | hG
  · exact hF.of_le inf_le_left
  · exact hG.of_le inf_le_right

end DistributivityCountablePartition

/-! ### Countable-partition sub-$\sigma$-algebras and countable-cocountable spaces -/

section SubalgebrasAndRemarks

variable {X Y U : Type*}

/-- A $\sigma$-algebra `m` on `Y` has countable-partition sub-$\sigma$-algebras if every countably
generated sub-$\sigma$-algebra `m₀ ≤ m` is given by a countable partition. -/
def HasCountablePartitionSubalgebras (m : MeasurableSpace Y) : Prop :=
  ∀ m₀ : MeasurableSpace Y, m₀ ≤ m → @MeasurableSpace.CountablyGenerated Y m₀ →
    IsGivenByCountablePartition m₀

/-- Explicit predicate unfolding for `HasCountablePartitionSubalgebras`. -/
theorem hasCountablePartitionSubalgebras_def {m : MeasurableSpace Y} :
    HasCountablePartitionSubalgebras m =
      ∀ m₀ : MeasurableSpace Y, m₀ ≤ m → @MeasurableSpace.CountablyGenerated Y m₀ →
        IsGivenByCountablePartition m₀ :=
  rfl

/-- A $\sigma$-algebra `m` satisfies `HasCountablePartitionSubalgebras` if and only if every
countably generated sub-$\sigma$-algebra `m₀ ≤ m` satisfies `IsGivenByCountablePartition`. -/
@[simp, grind =]
theorem hasCountablePartitionSubalgebras_iff {m : MeasurableSpace Y} :
    HasCountablePartitionSubalgebras m ↔
      ∀ m₀ : MeasurableSpace Y, m₀ ≤ m → @MeasurableSpace.CountablyGenerated Y m₀ →
        IsGivenByCountablePartition m₀ :=
  Iff.rfl

/-- Helper: if `S` is a countable `m₀`-measurable subset of `Y` such that every `m₀`-measurable set
is either contained in `S` or contains `Sᶜ`, then `m₀` is given by a countable partition. -/
private lemma isGivenByCountablePartition_of_countable_carrier_or_compl {m₀ : MeasurableSpace Y}
    {S : Set Y} (hS_cnt : S.Countable) (hS_meas : MeasurableSet[m₀] S)
    (hconst_compl : ∀ E : Set Y, MeasurableSet[m₀] E → E ⊆ S ∨ Sᶜ ⊆ E) :
    IsGivenByCountablePartition m₀ := by
  have : Countable S := hS_cnt.to_subtype
  let mSub : MeasurableSpace S := m₀.comap Subtype.val
  obtain ⟨Q, hQ_cnt, hQ_ne, hQ_disj, hQ_gen⟩ := isGivenByCountablePartition_of_countable mSub
  let QY : Set (Set Y) := (fun T : Set S ↦ Subtype.val '' T) '' Q
  have hQY_ne : ∀ C ∈ QY, C.Nonempty := by
    rintro _ ⟨T, hTQ, rfl⟩
    exact (hQ_ne T hTQ).image Subtype.val
  have hQY_disj : QY.PairwiseDisjoint id := by
    rintro _ ⟨T₁, hT₁Q, rfl⟩ _ ⟨T₂, hT₂Q, rfl⟩ hne
    have hTne : T₁ ≠ T₂ := fun h ↦ hne (congrArg _ h)
    exact Set.disjoint_image_of_injective Subtype.val_injective (hQ_disj hT₁Q hT₂Q hTne)
  have hQY_meas : ∀ C ∈ QY, MeasurableSet[m₀] C := by
    rintro _ ⟨T, hTQ, rfl⟩
    have hTm : MeasurableSet[mSub] T :=
      (hQ_gen T).mpr ⟨{T}, singleton_subset_iff.mpr hTQ, (sUnion_singleton T).symm⟩
    obtain ⟨E, hEm, rfl⟩ := hTm
    change MeasurableSet[m₀] (Subtype.val '' (Subtype.val ⁻¹' E))
    rw [Subtype.image_preimage_coe]
    exact @MeasurableSet.inter Y m₀ S E hS_meas hEm
  by_cases hSc_ne : Sᶜ.Nonempty
  · refine ⟨insert Sᶜ QY, (hQ_cnt.image _).insert Sᶜ, ?_, ?_, ?_⟩
    · rintro C (rfl | hCQY)
      · exact hSc_ne
      · exact hQY_ne C hCQY
    · refine hQY_disj.insert fun C hCQY _ ↦ ?_
      obtain ⟨T, -, rfl⟩ := hCQY
      exact Set.disjoint_left.mpr fun y hySc hyT ↦ hySc (Subtype.coe_image_subset S T hyT)
    · intro A
      constructor
      · intro hA
        obtain ⟨R, hRQ, hpre⟩ := (hQ_gen (Subtype.val ⁻¹' A)).mp ⟨A, hA, rfl⟩
        let RY : Set (Set Y) := (fun T : Set S ↦ Subtype.val '' T) '' R
        have hRY_sub : RY ⊆ QY := image_mono hRQ
        have hAS_eq : A ∩ S = ⋃₀ RY := by
          calc
            A ∩ S = Subtype.val '' (Subtype.val ⁻¹' A) := by
              rw [Subtype.image_preimage_coe, inter_comm]
            _ = Subtype.val '' (⋃₀ R) := by rw [hpre]
            _ = ⋃₀ RY := by ext y; simp [RY]
        rcases hconst_compl A hA with hAS | hScA
        · exact ⟨RY, hRY_sub.trans (subset_insert Sᶜ QY),
            by rw [← hAS_eq, inter_eq_left.mpr hAS]⟩
        · refine ⟨insert Sᶜ RY, insert_subset_insert hRY_sub, ?_⟩
          rw [sUnion_insert, ← hAS_eq]
          ext y
          by_cases hyS : y ∈ S
          · simp [hyS]
          · exact ⟨fun _ ↦ Or.inl hyS, fun _ ↦ hScA hyS⟩
      · rintro ⟨R', hR'sub, rfl⟩
        refine @MeasurableSet.sUnion Y m₀ R' (((hQ_cnt.image _).insert Sᶜ).mono hR'sub)
          fun C hCR' ↦ ?_
        rcases hR'sub hCR' with rfl | hCQY
        · exact hS_meas.compl
        · exact hQY_meas C hCQY
  · have hS_univ : S = univ := compl_empty_iff.mp (not_nonempty_iff_eq_empty.mp hSc_ne)
    refine ⟨QY, hQ_cnt.image _, hQY_ne, hQY_disj, fun A ↦ ⟨fun hA ↦ ?_, ?_⟩⟩
    · obtain ⟨R, hRQ, hpre⟩ := (hQ_gen (Subtype.val ⁻¹' A)).mp ⟨A, hA, rfl⟩
      let RY : Set (Set Y) := (fun T : Set S ↦ Subtype.val '' T) '' R
      refine ⟨RY, image_mono hRQ, ?_⟩
      calc
        A = A ∩ S := by rw [hS_univ, inter_univ]
        _ = Subtype.val '' (Subtype.val ⁻¹' A) := by
          rw [Subtype.image_preimage_coe, inter_comm]
        _ = Subtype.val '' (⋃₀ R) := by rw [hpre]
        _ = ⋃₀ RY := by ext y; simp [RY]
    · rintro ⟨R', hR'sub, rfl⟩
      exact @MeasurableSet.sUnion Y m₀ R' ((hQ_cnt.image _).mono hR'sub)
        fun C hCR' ↦ hQY_meas C (hR'sub hCR')

/-- Every countably generated sub-$\sigma$-algebra of the countable-cocountable $\sigma$-algebra on
any type `Y` is given by a countable partition. -/
theorem hasCountablePartitionSubalgebras_countableCocountable (Y : Type*) :
    HasCountablePartitionSubalgebras (MeasurableSpace.countableCocountable Y) := by
  intro m₀ hle hcg
  obtain ⟨b, hb_cnt, rfl⟩ := hcg.isCountablyGenerated
  classical
  let f : Set Y → Set Y := fun A ↦ if A.Countable then A else Aᶜ
  let b' : Set (Set Y) := f '' b
  have hb'_cnt : b'.Countable := hb_cnt.image f
  have hb'_sub_cnt : ∀ B ∈ b', B.Countable := by
    rintro _ ⟨A, hAb, rfl⟩
    dsimp only [f]
    split_ifs with hAc
    · exact hAc
    · have hmA : MeasurableSet[countableCocountable Y] A :=
        hle A (measurableSet_generateFrom hAb)
      exact (measurableSet_countableCocountable_iff.mp hmA).resolve_left hAc
  have hgen_eq : generateFrom b' = generateFrom b := by
    refine le_antisymm ?_ ?_
    · refine generateFrom_le ?_
      rintro _ ⟨A, hAb, rfl⟩
      dsimp only [f]
      split_ifs
      · exact measurableSet_generateFrom hAb
      · exact (measurableSet_generateFrom hAb).compl
    · refine generateFrom_le fun A hAb ↦ ?_
      by_cases hAc : A.Countable
      · exact measurableSet_generateFrom ⟨A, hAb, by simp [f, hAc]⟩
      · exact MeasurableSet.of_compl (measurableSet_generateFrom ⟨A, hAb, by simp [f, hAc]⟩)
  rw [← hgen_eq]
  let S : Set Y := ⋃₀ b'
  have hS_cnt : S.Countable := hb'_cnt.sUnion hb'_sub_cnt
  have hS_meas : MeasurableSet[generateFrom b'] S :=
    MeasurableSet.sUnion hb'_cnt fun B hBb' ↦ measurableSet_generateFrom hBb'
  refine isGivenByCountablePartition_of_countable_carrier_or_compl hS_cnt hS_meas fun E hE ↦ ?_
  let mS : MeasurableSpace Y :=
    { MeasurableSet' D := D ⊆ S ∨ Sᶜ ⊆ D
      measurableSet_empty := Or.inl (empty_subset S)
      measurableSet_compl D hD := by
        rcases hD with hDS | hScD
        · exact Or.inr (compl_subset_compl.mpr hDS)
        · exact Or.inl fun y hyD ↦ by_contra fun hyS ↦ hyD (hScD hyS)
      measurableSet_iUnion g hg := by
        by_cases hall : ∀ n, g n ⊆ S
        · exact Or.inl (iUnion_subset hall)
        · push Not at hall
          obtain ⟨n, hn⟩ := hall
          exact Or.inr (((hg n).resolve_left hn).trans (subset_iUnion g n)) }
  have hmS : generateFrom b' ≤ mS :=
    generateFrom_le fun B hBb' ↦ Or.inl (subset_sUnion_of_mem hBb')
  exact hmS E hE

/-- On an uncountable type `Y`, the countable-cocountable $\sigma$-algebra is not itself given by a
countable partition. -/
theorem not_isGivenByCountablePartition_countableCocountable (hY : ¬ Countable Y) :
    ¬ IsGivenByCountablePartition (MeasurableSpace.countableCocountable Y) := by
  intro hm
  exact hY (MeasurableSpace.countablyGenerated_countableCocountable_iff.mp hm.countablyGenerated)

/-- Counterexample to the parenthetical remark in Section 2 (`main.tex`, line 223) that the
countable-cocountable $\sigma$-algebra on any infinite set is not countably generated: `ℕ` is
infinite, yet `MeasurableSpace.countableCocountable ℕ` is countably generated. -/
theorem infinite_and_countablyGenerated_countableCocountable_nat :
    Infinite ℕ ∧
      @MeasurableSpace.CountablyGenerated ℕ (MeasurableSpace.countableCocountable ℕ) :=
  ⟨inferInstance, MeasurableSpace.countablyGenerated_countableCocountable_nat⟩

/-- Helper: every set in `mC.prod mD` already belongs to `mC₀.prod mD₀` for some countably
generated sub-$\sigma$-algebras `mC₀ ≤ mC` and `mD₀ ≤ mD`. -/
private lemma exists_countablyGenerated_le_prod {Y Z : Type*} (mC : MeasurableSpace Y)
    (mD : MeasurableSpace Z) {B : Set (Y × Z)} (hB : MeasurableSet[mC.prod mD] B) :
    ∃ (mC₀ : MeasurableSpace Y) (mD₀ : MeasurableSpace Z),
      mC₀ ≤ mC ∧ mD₀ ≤ mD ∧
      @MeasurableSpace.CountablyGenerated Y mC₀ ∧
      @MeasurableSpace.CountablyGenerated Z mD₀ ∧
      MeasurableSet[mC₀.prod mD₀] B := by
  let : MeasurableSpace Y := mC
  let : MeasurableSpace Z := mD
  have hB' : MeasurableSet[generateFrom
      (image2 (· ×ˢ ·) {s : Set Y | MeasurableSet[mC] s} {t : Set Z | MeasurableSet[mD] t})] B := by
    rwa [generateFrom_prod]
  obtain ⟨R, hRsub, hRcnt, hBR⟩ := MeasurableSet.exists_countable_subset_generateFrom hB'
  choose! u hu v hv huv using fun w (hw : w ∈ R) ↦ hRsub hw
  let mC₀ : MeasurableSpace Y := generateFrom (u '' R)
  let mD₀ : MeasurableSpace Z := generateFrom (v '' R)
  refine ⟨mC₀, mD₀, generateFrom_le (forall_mem_image.mpr hu),
    generateFrom_le (forall_mem_image.mpr hv),
    @MeasurableSpace.CountablyGenerated.mk Y mC₀ ⟨u '' R, hRcnt.image u, rfl⟩,
    @MeasurableSpace.CountablyGenerated.mk Z mD₀ ⟨v '' R, hRcnt.image v, rfl⟩, ?_⟩
  have hstep : generateFrom R ≤ mC₀.prod mD₀ := by
    refine generateFrom_le fun w hw ↦ ?_
    rw [← huv w hw]
    exact @MeasurableSet.prod Y Z mC₀ mD₀ (u w) (v w)
      (measurableSet_generateFrom (mem_image_of_mem u hw))
      (measurableSet_generateFrom (mem_image_of_mem v hw))
  exact hstep B hBR

/-- If at least one of the three $\sigma$-algebras `mA`, `mF`, `mG` has the property that every
countably generated sub-$\sigma$-algebra is given by a countable partition, then
$(\mathcal{A} \otimes \mathcal{F}) \cap (\mathcal{A} \otimes \mathcal{G}) =
\mathcal{A} \otimes (\mathcal{F} \cap \mathcal{G})$. -/
theorem prod_inf_eq_of_hasCountablePartitionSubalgebras
    {mA : MeasurableSpace X} {mF mG : MeasurableSpace U}
    (h : HasCountablePartitionSubalgebras mA ∨ HasCountablePartitionSubalgebras mF ∨
      HasCountablePartitionSubalgebras mG) :
    (mA.prod mF) ⊓ (mA.prod mG) = mA.prod (mF ⊓ mG) := by
  refine le_antisymm ?_ (prod_inf_le_inf_prod mA mF mG)
  intro B ⟨hBF, hBG⟩
  rcases h with hA | hF | hG
  · obtain ⟨mA₀, mF₀, hmA₀, hmF₀, hcgA₀, -, hBF₀⟩ :=
      exists_countablyGenerated_le_prod mA mF hBF
    obtain ⟨mA₁, mG₀, hmA₁, hmG₀, hcgA₁, -, hBG₀⟩ :=
      exists_countablyGenerated_le_prod mA mG hBG
    let mA₂ : MeasurableSpace X := mA₀ ⊔ mA₁
    have hmA₂ : mA₂ ≤ mA := sup_le hmA₀ hmA₁
    have hcgA₂ : @MeasurableSpace.CountablyGenerated X mA₂ := hcgA₀.sup hcgA₁
    have hpartA₂ : IsGivenByCountablePartition mA₂ := hA mA₂ hmA₂ hcgA₂
    have hBF₂ : MeasurableSet[mA₂.prod mF] B :=
      prod_mono le_sup_left hmF₀ B hBF₀
    have hBG₂ : MeasurableSet[mA₂.prod mG] B :=
      prod_mono le_sup_right hmG₀ B hBG₀
    have hB_inf : MeasurableSet[mA₂.prod (mF ⊓ mG)] B := by
      rw [← prod_inf_eq_of_isGivenByCountablePartition_left hpartA₂ mF mG]
      exact ⟨hBF₂, hBG₂⟩
    exact prod_mono hmA₂ le_rfl B hB_inf
  · obtain ⟨mA₀, mF₀, hmA₀, hmF₀, -, hcgF₀, hBF₀⟩ :=
      exists_countablyGenerated_le_prod mA mF hBF
    have hpartF₀ : IsGivenByCountablePartition mF₀ := hF mF₀ hmF₀ hcgF₀
    have hBF' : MeasurableSet[mA.prod mF₀] B := prod_mono hmA₀ le_rfl B hBF₀
    have hB_inf : MeasurableSet[mA.prod (mF₀ ⊓ mG)] B := by
      rw [← prod_inf_eq_of_isGivenByCountablePartition_right mA (Or.inl hpartF₀)]
      exact ⟨hBF', hBG⟩
    exact prod_mono le_rfl (inf_le_inf_right mG hmF₀) B hB_inf
  · obtain ⟨mA₁, mG₀, hmA₁, hmG₀, -, hcgG₀, hBG₀⟩ :=
      exists_countablyGenerated_le_prod mA mG hBG
    have hpartG₀ : IsGivenByCountablePartition mG₀ := hG mG₀ hmG₀ hcgG₀
    have hBG' : MeasurableSet[mA.prod mG₀] B := prod_mono hmA₁ le_rfl B hBG₀
    have hB_inf : MeasurableSet[mA.prod (mF ⊓ mG₀)] B := by
      rw [← prod_inf_eq_of_isGivenByCountablePartition_right mA (Or.inr hpartG₀)]
      exact ⟨hBF, hBG'⟩
    exact prod_mono le_rfl (inf_le_inf_left mF hmG₀) B hB_inf

/-- The trivial $\sigma$-algebra `⊥` (`{∅, Y}`) on any type `Y` is given by a countable
partition. -/
theorem isGivenByCountablePartition_bot (Y : Type*) :
    IsGivenByCountablePartition (⊥ : MeasurableSpace Y) := by
  by_cases hY : Nonempty Y
  · refine ⟨{univ}, countable_singleton univ, ?_, pairwiseDisjoint_singleton univ id, ?_⟩
    · rintro _ rfl
      exact univ_nonempty
    · intro A
      rw [measurableSet_bot_iff]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨∅, empty_subset _, sUnion_empty.symm⟩
        · exact ⟨{univ}, Subset.rfl, (sUnion_singleton univ).symm⟩
      · rintro ⟨S, hSub, rfl⟩
        by_cases hS : S = ∅
        · exact Or.inl (by simp [hS])
        · obtain ⟨C, hCS⟩ := nonempty_iff_ne_empty.mpr hS
          have hCu : C = univ := hSub hCS
          have hSeq : S = {univ} :=
            Subset.antisymm hSub (singleton_subset_iff.mpr (hCu ▸ hCS))
          exact Or.inr (by simp [hSeq])
  · have : IsEmpty Y := not_nonempty_iff.mp hY
    exact isGivenByCountablePartition_of_countable ⊥

/-- If `mF ⊓ mG = ⊥` is the trivial $\sigma$-algebra on `U`, then
$(\mathcal{A} \otimes \mathcal{F}) \cap (\mathcal{A} \otimes \mathcal{G}) =
\mathcal{A} \otimes (\mathcal{F} \cap \mathcal{G})$. -/
theorem prod_inf_eq_of_inf_eq_bot (mA : MeasurableSpace X) {mF mG : MeasurableSpace U}
    (hbot : mF ⊓ mG = ⊥) :
    (mA.prod mF) ⊓ (mA.prod mG) = mA.prod (mF ⊓ mG) :=
  prod_inf_eq_of_isGivenByCountablePartition_inf mA
    (hbot ▸ isGivenByCountablePartition_bot U)

/-- Any finite $\sigma$-algebra `m` on `Y` (meaning `m` has only finitely many measurable subsets)
is given by a countable partition. -/
theorem isGivenByCountablePartition_of_finite_measurableSet {m : MeasurableSpace Y}
    (hfin : {s : Set Y | MeasurableSet[m] s}.Finite) :
    IsGivenByCountablePartition m := by
  let : MeasurableSpace Y := m
  have hMeasAtom : ∀ y : Y, MeasurableSet[m] (measurableAtom y) := by
    intro y
    let F : Set (Set Y) := {s : Set Y | MeasurableSet[m] s ∧ y ∈ s}
    have hFfin : F.Finite := hfin.subset fun s hs ↦ hs.1
    have hAtom_eq : measurableAtom y = ⋂₀ F := by
      ext z
      simp only [measurableAtom, F, mem_iInter, mem_sInter, mem_ofPred_eq, and_imp]
      exact ⟨fun h s hs hy ↦ h s hy hs, fun h s hy hs ↦ h s hs hy⟩
    rw [hAtom_eq]
    exact MeasurableSet.sInter hFfin.countable fun s hs ↦ hs.1
  let P : Set (Set Y) := range (@measurableAtom Y m)
  have hP_sub : P ⊆ {s : Set Y | MeasurableSet[m] s} := by
    rintro _ ⟨y, rfl⟩
    exact hMeasAtom y
  have hP_cnt : P.Countable := (hfin.subset hP_sub).countable
  refine ⟨P, hP_cnt, ?_, ?_, ?_⟩
  · rintro _ ⟨y, rfl⟩
    exact ⟨y, mem_measurableAtom_self y⟩
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne
    exact disjoint_measurableAtom_of_notMem fun hx ↦ hne (measurableAtom_eq_of_mem hx)
  · intro A
    constructor
    · intro hA
      refine ⟨(@measurableAtom Y m) '' A, image_subset_range _ _, ?_⟩
      ext y
      simp only [mem_sUnion, mem_image, exists_exists_and_eq_and]
      refine ⟨fun hy ↦ ⟨y, hy, mem_measurableAtom_self y⟩, ?_⟩
      rintro ⟨x, hxA, hyx⟩
      exact measurableAtom_subset hA hxA hyx
    · rintro ⟨S, hSP, rfl⟩
      exact MeasurableSet.sUnion (hP_cnt.mono hSP) fun C hCS ↦ hP_sub (hSP hCS)

/-- If the intersection `mF ⊓ mG` on `U` has only finitely many measurable subsets, then
$(\mathcal{A} \otimes \mathcal{F}) \cap (\mathcal{A} \otimes \mathcal{G}) =
\mathcal{A} \otimes (\mathcal{F} \cap \mathcal{G})$. -/
theorem prod_inf_eq_of_finite_inf (mA : MeasurableSpace X) {mF mG : MeasurableSpace U}
    (hfin : {s : Set U | MeasurableSet[mF ⊓ mG] s}.Finite) :
    (mA.prod mF) ⊓ (mA.prod mG) = mA.prod (mF ⊓ mG) :=
  prod_inf_eq_of_isGivenByCountablePartition_inf mA
    (isGivenByCountablePartition_of_finite_measurableSet hfin)

end SubalgebrasAndRemarks

end Papers.arxiv_2208_01428

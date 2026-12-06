module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mosarof Sarkar, Shubh N. Singh, "Green's
   relations and unit-regularity for semigroup of transformations whose characters are
   bijective", arXiv:2212.14239 (v1), https://arxiv.org/abs/2212.14239v1. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Semigroup.PartitionTransformation
public import PaperLib.GroupTheory.Semigroup.RegularSubsemigroup

import Mathlib.SetTheory.Cardinal.Finite

/-!
# Unit Group, Regularity, and Unit-Regularity of $\mathcal{B}(X, \mathcal{P})$

This module formalizes the Section 2 unit-group identities and Section 3 regularity and
unit-regularity theorems of Sarkar and Singh (`arXiv:2212.14239v1`) for the monoid
$\mathcal{B}(X, \mathcal{P})$ (`Semigroup.bijectiveCharacterSubmonoid`) of partition-preserving
transformations on `(Function.End X)ᵐᵒᵖ` whose induced character map on the block index set is a
bijection:

1. **Unit group of $\mathcal{B}(X, \mathcal{P})$ and infinite-partition counterexample**:
   characterization of units of $\mathcal{B}(X, \mathcal{P})$ via bijectivity of all block
   restrictions (`isUnit_bijectiveCharacterSubmonoid_iff`), equality of underlying unit sets
   $U(\mathcal{B}(X, \mathcal{P})) = S(X, \mathcal{P})$
   (`bijectiveCharacterUnits_eq_partitionUnits`), unconditional inclusion
   $S(X, \mathcal{P}) \subseteq T(X, \mathcal{P}) \cap \mathrm{Sym}(X)$
   (`partitionUnits_subset_partition_inter_bijective`), unconditional sharp equality
   $S(X, \mathcal{P}) = \mathcal{B}(X, \mathcal{P}) \cap \mathrm{Sym}(X)$
   (`partitionUnits_eq_bijectiveCharacter_inter_bijective`), finite-partition equality
   $S(X, \mathcal{P}) = T(X, \mathcal{P}) \cap \mathrm{Sym}(X)$
   (`partitionUnits_eq_partition_inter_bijective_of_finite`), and an explicit infinite-partition
   counterexample on $\mathbb{Z}$ (`intHalfSingletonPairPartition`, `intAddTwo`) witnessing
   $S(\mathbb{Z}, \mathcal{P}) \neq T(\mathbb{Z}, \mathcal{P}) \cap \mathrm{Sym}(\mathbb{Z})$.
2. **Von Neumann regularity of $\mathcal{B}(X, \mathcal{P})$**:
   every element of $\mathcal{B}(X, \mathcal{P})$ is regular
   (`isRegular_bijectiveCharacterSubmonoid`, `regularSet_bijectiveCharacterSubmonoid`).
3. **Elementwise unit-regularity in $\mathcal{B}(X, \mathcal{P})$**:
   $f \in \mathrm{ureg}(\mathcal{B}(X, \mathcal{P}))$ if and only if
   $\mathrm{c}(f|_{P_i}) = \mathrm{d}(f|_{P_i})$ for every $i \in I$
   (`isUnitRegularElem_bijectiveCharacterSubmonoid_iff`,
   `mem_unitRegularSet_bijectiveCharacterSubmonoid_iff`).
4. **Global unit-regularity of $\mathcal{B}(X, \mathcal{P})$ and intended-domain benchmark**:
   $\mathcal{B}(X, \mathcal{P})$ is a unit-regular monoid if and only if $\mathcal{P}$ is uniform
   and every block of $\mathcal{P}$ is finite
   (`isUnitRegular_bijectiveCharacterSubmonoid_iff`), illustrated on the non-trivial infinite
   partition $\mathbb{N} \times \mathrm{Fin}\,3$ into three-element fibers
   (`not_isTrivial_and_isUnitRegular_natFinThreePartition`), where
   $\mathcal{B}(X, \mathcal{P})$ is unit-regular while $\mathrm{End}(X)^{\mathrm{op}}$ is not.

## Main declarations

- `Papers.arxiv_2212_14239.bijectiveCharacterUnits`,
  `Papers.arxiv_2212_14239.coe_mem_bijectiveCharacterUnits_iff`,
  `Papers.arxiv_2212_14239.isUnit_bijectiveCharacterSubmonoid_iff`,
  `Papers.arxiv_2212_14239.bijectiveCharacterUnits_eq_partitionUnits`,
  `Papers.arxiv_2212_14239.partitionUnits_subset_partition_inter_bijective`,
  `Papers.arxiv_2212_14239.partitionUnits_eq_bijectiveCharacter_inter_bijective`,
  `Papers.arxiv_2212_14239.partitionUnits_eq_partition_inter_bijective_of_finite`
- `Papers.arxiv_2212_14239.intHalfSingletonPairBlock`,
  `Papers.arxiv_2212_14239.intHalfSingletonPairPartition`,
  `Papers.arxiv_2212_14239.intAddTwo`,
  `Papers.arxiv_2212_14239.intAddTwo_mem_partition_inter_bijective_notMem_partitionUnits`,
  `Papers.arxiv_2212_14239.partitionUnits_ne_partition_inter_bijective_intHalfSingletonPair`
- `Papers.arxiv_2212_14239.isRegular_bijectiveCharacterSubmonoid`,
  `Papers.arxiv_2212_14239.regularSet_bijectiveCharacterSubmonoid`
- `Papers.arxiv_2212_14239.isUnitRegularElem_bijectiveCharacterSubmonoid_iff`,
  `Papers.arxiv_2212_14239.mem_unitRegularSet_bijectiveCharacterSubmonoid_iff`,
  `Papers.arxiv_2212_14239.isUnitRegular_bijectiveCharacterSubmonoid_iff`
- `Papers.arxiv_2212_14239.natFinThreeBlock`,
  `Papers.arxiv_2212_14239.natFinThreePartition`,
  `Papers.arxiv_2212_14239.not_isTrivial_and_isUnitRegular_natFinThreePartition`

## Source correspondence

- `main.tex` (`arXiv:2212.14239v1`):
  - Section 2 preliminaries: reused directly from
    `PaperLib.GroupTheory.Semigroup.{UnitRegular,PartitionTransformation}`
    (`Function.range_comp_isTransversal_ker`, `Semigroup.partitionCharacter_mul`,
    `Semigroup.existsUnique_blockFamily_iff_mem_partitionSubmonoid`,
    `Semigroup.isUnit_partitionSubmonoid_iff_bijective`).
  - Section 2 unit-group identities (`U(B(X, P)) = S(X, P)` and relation with
    `T(X, P) ∩ Sym(X)`, line 168): `Papers.arxiv_2212_14239.bijectiveCharacterUnits`,
    `Papers.arxiv_2212_14239.isUnit_bijectiveCharacterSubmonoid_iff`,
    `Papers.arxiv_2212_14239.bijectiveCharacterUnits_eq_partitionUnits`,
    `Papers.arxiv_2212_14239.partitionUnits_subset_partition_inter_bijective`,
    `Papers.arxiv_2212_14239.partitionUnits_eq_bijectiveCharacter_inter_bijective`,
    `Papers.arxiv_2212_14239.partitionUnits_eq_partition_inter_bijective_of_finite`,
    `Papers.arxiv_2212_14239.intAddTwo_mem_partition_inter_bijective_notMem_partitionUnits`,
    `Papers.arxiv_2212_14239.partitionUnits_ne_partition_inter_bijective_intHalfSingletonPair`.
  - Section 3, Proposition 3.1 (lines 224–240):
    `Papers.arxiv_2212_14239.isRegular_bijectiveCharacterSubmonoid`,
    `Papers.arxiv_2212_14239.regularSet_bijectiveCharacterSubmonoid`.
  - Section 3, Theorem 3.2 (`\label{ureg-element}`, lines 250–274):
    `Papers.arxiv_2212_14239.isUnitRegularElem_bijectiveCharacterSubmonoid_iff`,
    `Papers.arxiv_2212_14239.mem_unitRegularSet_bijectiveCharacterSubmonoid_iff`.
  - Section 3, Theorem 3.3 (lines 283–328):
    `Papers.arxiv_2212_14239.isUnitRegular_bijectiveCharacterSubmonoid_iff`,
    `Papers.arxiv_2212_14239.not_isTrivial_and_isUnitRegular_natFinThreePartition`.

## Formalization Notes

- Section 2 (`main.tex`, line 168) remarks in passing that
  $S(X, \mathcal{P}) = T(X, \mathcal{P}) \cap \mathrm{Sym}(X)$ alongside
  $U(\mathcal{B}(X, \mathcal{P})) = S(X, \mathcal{P})$. While
  $U(\mathcal{B}(X, \mathcal{P})) = S(X, \mathcal{P})$ and the inclusion
  $S(X, \mathcal{P}) \subseteq T(X, \mathcal{P}) \cap \mathrm{Sym}(X)$ hold for every partition,
  a bijection $f \in T(X, \mathcal{P}) \cap \mathrm{Sym}(X)$ on an infinite partition can merge
  distinct blocks into a larger block so that $f^{-1} \notin T(X, \mathcal{P})$
  (`partitionUnits_ne_partition_inter_bijective_intHalfSingletonPair`). The unconditional equality
  is $S(X, \mathcal{P}) = \mathcal{B}(X, \mathcal{P}) \cap \mathrm{Sym}(X)$
  (`partitionUnits_eq_bijectiveCharacter_inter_bijective`), and
  $S(X, \mathcal{P}) = T(X, \mathcal{P}) \cap \mathrm{Sym}(X)$ holds whenever the index set $I$ is
  finite (`partitionUnits_eq_partition_inter_bijective_of_finite`). All Section 3 proofs in the
  paper use Theorem 2.4 rather than the passing Section 2 remark and hold in
  full generality.
-/

public section

universe u v

namespace Papers.arxiv_2212_14239

open Semigroup

/-! ### 1. Unit group of $\mathcal{B}(X, \mathcal{P})$ and infinite-partition counterexample -/

section Units

/-- The set $U(\mathcal{B}(X, \mathcal{P})) \subseteq \mathrm{End}(X)^{\mathrm{op}}$ of underlying
transformations of units of `Semigroup.bijectiveCharacterSubmonoid hP`. -/
def bijectiveCharacterUnits {I : Type v} {X : Type u} {P : I → Set X}
    (hP : IndexedPartition P) : Set (Function.End X)ᵐᵒᵖ :=
  {f | ∃ u : (bijectiveCharacterSubmonoid hP)ˣ,
    ((u : bijectiveCharacterSubmonoid hP) : (Function.End X)ᵐᵒᵖ) = f}

lemma bijectiveCharacterUnits_def {I : Type v} {X : Type u} {P : I → Set X}
    (hP : IndexedPartition P) :
    bijectiveCharacterUnits hP =
      {f | ∃ u : (bijectiveCharacterSubmonoid hP)ˣ,
        ((u : bijectiveCharacterSubmonoid hP) : (Function.End X)ᵐᵒᵖ) = f} := by
  rfl

@[simp, grind =]
theorem coe_mem_bijectiveCharacterUnits_iff {I : Type v} {X : Type u} {P : I → Set X}
    {hP : IndexedPartition P} {f : bijectiveCharacterSubmonoid hP} :
    (f : (Function.End X)ᵐᵒᵖ) ∈ bijectiveCharacterUnits hP ↔ IsUnit f :=
  ⟨fun ⟨u, hu⟩ ↦ ⟨u, Subtype.ext hu⟩, fun ⟨u, hu⟩ ↦ ⟨u, congrArg Subtype.val hu⟩⟩

private def setEqEquiv {α : Type*} {s t : Set α} (h : s = t) : ↥s ≃ ↥t where
  toFun x := ⟨x.1, h ▸ x.2⟩
  invFun y := ⟨y.1, h.symm ▸ y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def liftPartitionUnit {I : Type v} {X : Type u} {P : I → Set X}
    (hP : IndexedPartition P) (u : (partitionSubmonoid P)ˣ) :
    (bijectiveCharacterSubmonoid hP)ˣ where
  val := ⟨(u.val : (Function.End X)ᵐᵒᵖ), (mem_bijectiveCharacterSubmonoid_iff hP).mpr
    ⟨u.val.2, u.isUnit.map (partitionCharacter hP)⟩⟩
  inv := ⟨(u.inv : (Function.End X)ᵐᵒᵖ), (mem_bijectiveCharacterSubmonoid_iff hP).mpr
    ⟨u.inv.2, u⁻¹.isUnit.map (partitionCharacter hP)⟩⟩
  val_inv := Subtype.ext (by
    simpa only [Submonoid.coe_mul, OneMemClass.coe_one] using congrArg Subtype.val u.val_inv)
  inv_val := Subtype.ext (by
    simpa only [Submonoid.coe_mul, OneMemClass.coe_one] using congrArg Subtype.val u.inv_val)

/-- An element `f : bijectiveCharacterSubmonoid hP` is a unit of $\mathcal{B}(X, \mathcal{P})$ if
and only if every block restriction `bijectiveBlockRestriction hP f i` is bijective. -/
theorem isUnit_bijectiveCharacterSubmonoid_iff {I : Type v} {X : Type u} {P : I → Set X}
    (hP : IndexedPartition P) (f : bijectiveCharacterSubmonoid hP) :
    IsUnit f ↔ ∀ i : I, Function.Bijective (bijectiveBlockRestriction hP f i) := by
  have hunit_iff : IsUnit f ↔ IsUnit (toPartitionSubmonoid hP f) := by
    refine ⟨fun hf ↦ hf.map (toPartitionSubmonoid hP), fun ⟨u, hu⟩ ↦ ?_⟩
    refine ⟨liftPartitionUnit hP u, Subtype.ext ?_⟩
    exact (congrArg Subtype.val hu).trans (coe_toPartitionSubmonoid hP f)
  have hchar_unit : IsUnit (partitionCharacter hP (toPartitionSubmonoid hP f)) := by
    obtain ⟨hf, hχ⟩ := (mem_bijectiveCharacterSubmonoid_iff hP).mp f.2
    have heq : (⟨(f : (Function.End X)ᵐᵒᵖ), hf⟩ : partitionSubmonoid P) =
        toPartitionSubmonoid hP f := Subtype.ext (coe_toPartitionSubmonoid hP f).symm
    rwa [← heq]
  rw [hunit_iff, isUnit_partitionSubmonoid_iff hP]
  simp only [hchar_unit, and_true]
  refine forall_congr' fun i ↦ ?_
  let e : ↥(P (charPerm hP f i)) ≃
      ↥(P ((partitionCharacter hP (toPartitionSubmonoid hP f)).unop i)) :=
    setEqEquiv (congrArg P (charPerm_apply hP f i))
  have hcomp : ⇑e ∘ bijectiveBlockRestriction hP f i =
      blockRestriction hP (toPartitionSubmonoid hP f) i := by
    funext x
    apply Subtype.ext
    change (bijectiveBlockRestriction hP f i x : X) =
      (blockRestriction hP (toPartitionSubmonoid hP f) i x : X)
    rw [coe_bijectiveBlockRestriction_apply, coe_blockRestriction_apply, coe_toPartitionSubmonoid]
  rw [← hcomp]
  exact Equiv.comp_bijective (bijectiveBlockRestriction hP f i) e

/-- The set of underlying transformations of units of $\mathcal{B}(X, \mathcal{P})$ coincides with
$S(X, \mathcal{P})$, the set of underlying transformations of units of $T(X, \mathcal{P})$. -/
theorem bijectiveCharacterUnits_eq_partitionUnits {I : Type v} {X : Type u} {P : I → Set X}
    (hP : IndexedPartition P) :
    bijectiveCharacterUnits hP = partitionUnits P := by
  ext f
  rw [bijectiveCharacterUnits_def, partitionUnits_def]
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨Units.map (toPartitionSubmonoid hP) u, ?_⟩,
    fun ⟨u, hu⟩ ↦ ⟨liftPartitionUnit hP u, hu⟩⟩
  simpa only [Units.coe_map, coe_toPartitionSubmonoid] using hu

/-- Every unit of `partitionSubmonoid P` preserves `P` and has a bijective underlying map:
$S(X, \mathcal{P}) \subseteq T(X, \mathcal{P}) \cap \mathrm{Sym}(X)$. -/
theorem partitionUnits_subset_partition_inter_bijective {I : Type v} {X : Type u}
    (P : I → Set X) :
    partitionUnits P ⊆
      (partitionSubmonoid P : Set (Function.End X)ᵐᵒᵖ) ∩ {f | Function.Bijective f.unop} := by
  intro f hf
  rw [partitionUnits_def] at hf
  obtain ⟨u, rfl⟩ := hf
  have hu : IsUnit ((u : partitionSubmonoid P) : (Function.End X)ᵐᵒᵖ) :=
    u.isUnit.map (partitionSubmonoid P).subtype
  obtain ⟨v, hv⟩ := hu
  refine ⟨SetLike.coe_mem (u : partitionSubmonoid P), ?_⟩
  rw [← hv]
  exact ⟨fun x y h ↦ by
      have hinv := congrFun (congrArg MulOpposite.unop v.val_inv)
      exact (hinv x).symm.trans ((congrArg v.inv.unop h).trans (hinv y)),
    fun y ↦ ⟨v.inv.unop y, congrFun (congrArg MulOpposite.unop v.inv_val) y⟩⟩

/-- For any indexed partition `hP`, a transformation belongs to $S(X, \mathcal{P})$ if and only if
it belongs to $\mathcal{B}(X, \mathcal{P})$ and is bijective on `X`:
$S(X, \mathcal{P}) = \mathcal{B}(X, \mathcal{P}) \cap \mathrm{Sym}(X)$. -/
theorem partitionUnits_eq_bijectiveCharacter_inter_bijective {I : Type v} {X : Type u}
    {P : I → Set X} (hP : IndexedPartition P) :
    partitionUnits P =
      (bijectiveCharacterSubmonoid hP : Set (Function.End X)ᵐᵒᵖ) ∩
        {f | Function.Bijective f.unop} := by
  rw [← bijectiveCharacterUnits_eq_partitionUnits hP]
  ext f
  constructor
  · intro hf
    have hsub := partitionUnits_subset_partition_inter_bijective P
      (bijectiveCharacterUnits_eq_partitionUnits hP ▸ hf)
    rw [bijectiveCharacterUnits_def] at hf
    obtain ⟨u, rfl⟩ := hf
    exact ⟨SetLike.coe_mem (u : bijectiveCharacterSubmonoid hP), hsub.2⟩
  · rintro ⟨hfB, hbij⟩
    let fB : bijectiveCharacterSubmonoid hP := ⟨f, hfB⟩
    change (fB : (Function.End X)ᵐᵒᵖ) ∈ bijectiveCharacterUnits hP
    rw [coe_mem_bijectiveCharacterUnits_iff, isUnit_bijectiveCharacterSubmonoid_iff hP fB]
    intro i
    refine ⟨fun x₁ x₂ hx ↦ Subtype.ext (hbij.1 (by
        simpa only [coe_bijectiveBlockRestriction_apply] using congrArg Subtype.val hx)),
      fun y ↦ ?_⟩
    obtain ⟨x, hx⟩ := hbij.2 y.1
    have hidx : hP.index x = i := by
      apply (charPerm hP fB).injective
      rw [← index_unop_apply_eq_charPerm hP fB x]
      change hP.index (f.unop x) = charPerm hP fB i
      rw [hx]
      exact hP.mem_iff_index_eq.mp y.2
    refine ⟨⟨x, hP.mem_iff_index_eq.mpr hidx⟩, Subtype.ext ?_⟩
    rw [coe_bijectiveBlockRestriction_apply]
    exact hx

/-- When the index type `I` is finite, $S(X, \mathcal{P})$ equals the intersection
$T(X, \mathcal{P}) \cap \mathrm{Sym}(X)$. -/
theorem partitionUnits_eq_partition_inter_bijective_of_finite {I : Type v} {X : Type u}
    {P : I → Set X} [Finite I] (hP : IndexedPartition P) :
    partitionUnits P =
      (partitionSubmonoid P : Set (Function.End X)ᵐᵒᵖ) ∩ {f | Function.Bijective f.unop} := by
  refine Set.Subset.antisymm (partitionUnits_subset_partition_inter_bijective P) ?_
  rintro f ⟨hfP, hbij⟩
  rw [partitionUnits_eq_bijectiveCharacter_inter_bijective hP]
  refine ⟨?_, hbij⟩
  change f ∈ bijectiveCharacterSubmonoid hP
  rw [bijectiveCharacterSubmonoid_eq_rangeIntersectingSubmonoid_of_finite hP,
    mem_rangeIntersectingSubmonoid_iff]
  refine ⟨hfP, fun i ↦ ?_⟩
  obtain ⟨x, hx⟩ := hbij.2 (hP.some i)
  exact ⟨hP.some i, ⟨x, hx⟩, hP.some_mem i⟩

end Units

section InfinitePartitionCounterexample

open scoped Function

/-- Indexed family of blocks on `ℤ` consisting of singletons `{i}` for `i < 0` and adjacent pairs
`{2 * i, 2 * i + 1}` for `i ≥ 0`. -/
def intHalfSingletonPairBlock (i : ℤ) : Set ℤ :=
  if i < 0 then {i} else {2 * i, 2 * i + 1}

lemma intHalfSingletonPairBlock_def (i : ℤ) :
    intHalfSingletonPairBlock i = if i < 0 then {i} else {2 * i, 2 * i + 1} := by
  rfl

/-- `intHalfSingletonPairBlock` forms an `IndexedPartition` of `ℤ`. -/
noncomputable def intHalfSingletonPairPartition :
    IndexedPartition intHalfSingletonPairBlock := by
  refine IndexedPartition.mk' intHalfSingletonPairBlock ?_ ?_ ?_
  · intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    rw [intHalfSingletonPairBlock_def] at hxi hxj
    split_ifs at hxi hxj with hi hj hj
    · simp only [Set.mem_singleton_iff] at hxi hxj
      exact hij (hxi.symm.trans hxj)
    · simp only [Set.mem_singleton_iff, Set.mem_insert_iff] at hxi hxj
      rcases hxj with rfl | rfl <;> omega
    · simp only [Set.mem_singleton_iff, Set.mem_insert_iff] at hxi hxj
      rcases hxi with rfl | rfl <;> omega
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxi hxj
      rcases hxi with rfl | rfl <;> rcases hxj with h | h <;> omega
  · intro i
    rw [intHalfSingletonPairBlock_def]
    split_ifs
    · exact ⟨i, Set.mem_singleton i⟩
    · exact ⟨2 * i, Set.mem_insert _ _⟩
  · intro x
    by_cases hx : x < 0
    · refine ⟨x, ?_⟩
      simp only [intHalfSingletonPairBlock_def, hx, ↓reduceIte, Set.mem_singleton_iff]
    · refine ⟨x / 2, ?_⟩
      have hdiv : ¬ x / 2 < 0 := by omega
      simp only [intHalfSingletonPairBlock_def, hdiv, ↓reduceIte, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      omega

/-- The translation `x ↦ x + 2` in `(Function.End ℤ)ᵐᵒᵖ`. -/
def intAddTwo : (Function.End ℤ)ᵐᵒᵖ :=
  MulOpposite.op (fun x : ℤ ↦ x + 2)

lemma intAddTwo_def : intAddTwo = MulOpposite.op (fun x : ℤ ↦ x + 2) := by
  rfl

@[simp, grind =]
theorem unop_intAddTwo_apply (x : ℤ) : intAddTwo.unop x = x + 2 := by
  rfl

/-- The bijection `x ↦ x + 2` on `ℤ` preserves `intHalfSingletonPairBlock` (merging `{-2}` and
`{-1}` into `{0, 1}`) yet is not a unit of `partitionSubmonoid intHalfSingletonPairBlock` because
its inverse `x ↦ x - 2` splits `{0, 1}` across `{-2}` and `{-1}`. -/
theorem intAddTwo_mem_partition_inter_bijective_notMem_partitionUnits :
    intAddTwo ∈
        (partitionSubmonoid intHalfSingletonPairBlock : Set (Function.End ℤ)ᵐᵒᵖ) ∩
          {f : (Function.End ℤ)ᵐᵒᵖ | Function.Bijective f.unop} ∧
      intAddTwo ∉ partitionUnits intHalfSingletonPairBlock := by
  have hfP : intAddTwo ∈ partitionSubmonoid intHalfSingletonPairBlock := by
    rw [mem_partitionSubmonoid_iff, preservesPartition_iff]
    intro i
    by_cases hi2 : i < -2
    · refine ⟨i + 2, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      have hi0 : i < 0 := by omega
      have hi2' : i + 2 < 0 := by omega
      simp only [intHalfSingletonPairBlock_def, hi0, hi2', ↓reduceIte,
        Set.mem_singleton_iff] at hx ⊢
      simp only [unop_intAddTwo_apply, hx]
    · by_cases hi0 : i < 0
      · refine ⟨0, ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        simp only [intHalfSingletonPairBlock_def, hi0, lt_irrefl (0 : ℤ), ↓reduceIte,
          Set.mem_singleton_iff, Set.mem_insert_iff] at hx ⊢
        simp only [unop_intAddTwo_apply]
        omega
      · refine ⟨i + 1, ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        have hi1 : ¬ i + 1 < 0 := by omega
        simp only [intHalfSingletonPairBlock_def, hi0, hi1, ↓reduceIte, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx ⊢
        simp only [unop_intAddTwo_apply]
        rcases hx with rfl | rfl <;> omega
  have hbij : Function.Bijective intAddTwo.unop :=
    ⟨fun x₁ x₂ h ↦ by simp only [unop_intAddTwo_apply] at h; omega,
      fun y ↦ ⟨y - 2, by simp only [unop_intAddTwo_apply]; omega⟩⟩
  refine ⟨⟨hfP, hbij⟩, fun hmem ↦ ?_⟩
  rw [partitionUnits_eq_bijectiveCharacter_inter_bijective intHalfSingletonPairPartition] at hmem
  let fB : bijectiveCharacterSubmonoid intHalfSingletonPairPartition := ⟨intAddTwo, hmem.1⟩
  have h_neg2 : charPerm intHalfSingletonPairPartition fB (-2) = 0 := by
    rw [charPerm_apply_eq_iff]
    rintro _ ⟨x, hx, rfl⟩
    simp only [intHalfSingletonPairBlock_def, show (-2 : ℤ) < 0 by omega, lt_irrefl (0 : ℤ),
      ↓reduceIte, Set.mem_singleton_iff, Set.mem_insert_iff] at hx ⊢
    change intAddTwo.unop x = 2 * 0 ∨ intAddTwo.unop x = 2 * 0 + 1
    simp only [unop_intAddTwo_apply, hx]
    omega
  have h_neg1 : charPerm intHalfSingletonPairPartition fB (-1) = 0 := by
    rw [charPerm_apply_eq_iff]
    rintro _ ⟨x, hx, rfl⟩
    simp only [intHalfSingletonPairBlock_def, show (-1 : ℤ) < 0 by omega, lt_irrefl (0 : ℤ),
      ↓reduceIte, Set.mem_singleton_iff, Set.mem_insert_iff] at hx ⊢
    change intAddTwo.unop x = 2 * 0 ∨ intAddTwo.unop x = 2 * 0 + 1
    simp only [unop_intAddTwo_apply, hx]
    omega
  have heq : (-2 : ℤ) = -1 :=
    (charPerm intHalfSingletonPairPartition fB).injective (h_neg2.trans h_neg1.symm)
  omega

/-- On the infinite carrier `ℤ` (`Nonempty ℤ`), $S(\mathbb{Z}, \mathcal{P})$ is strictly smaller
than $T(\mathbb{Z}, \mathcal{P}) \cap \mathrm{Sym}(\mathbb{Z})$ for
`intHalfSingletonPairBlock`. -/
theorem partitionUnits_ne_partition_inter_bijective_intHalfSingletonPair :
    Nonempty ℤ ∧
      partitionUnits intHalfSingletonPairBlock ≠
        (partitionSubmonoid intHalfSingletonPairBlock : Set (Function.End ℤ)ᵐᵒᵖ) ∩
          {f : (Function.End ℤ)ᵐᵒᵖ | Function.Bijective f.unop} := by
  refine ⟨⟨0⟩, fun heq ↦ ?_⟩
  obtain ⟨hmem, hnot⟩ := intAddTwo_mem_partition_inter_bijective_notMem_partitionUnits
  exact hnot (heq ▸ hmem)

end InfinitePartitionCounterexample

/-! ### 2. Von Neumann regularity of $\mathcal{B}(X, \mathcal{P})$ -/

section Regularity

/-- For any indexed partition `hP`, the monoid $\mathcal{B}(X, \mathcal{P})$ of transformations
whose characters are bijective is von Neumann regular. -/
theorem isRegular_bijectiveCharacterSubmonoid {I : Type v} {X : Type u}
    {P : I → Set X} (hP : IndexedPartition P) :
    Semigroup.IsRegular (bijectiveCharacterSubmonoid hP) := by
  classical
  intro f
  let α : Equiv.Perm I := (charPerm hP f).symm
  let g₀ : X → X := fun y ↦
    if hy : ∃ x : X, f.1.unop x = y then hy.choose else hP.some (α (hP.index y))
  have hg_block : ∀ i : I, g₀ '' P i ⊆ P (α i) := by
    rintro i _ ⟨y, hyP, rfl⟩
    have hy_idx : hP.index y = i := hP.mem_iff_index_eq.mp hyP
    dsimp only [g₀]
    split_ifs with hy
    · apply hP.mem_iff_index_eq.mpr
      have hfx : hP.index (f.1.unop hy.choose) = charPerm hP f (hP.index hy.choose) :=
        index_unop_apply_eq_charPerm hP f hy.choose
      rw [hy.choose_spec, hy_idx] at hfx
      simpa only [α, Equiv.symm_apply_apply] using congrArg α hfx.symm
    · rw [hy_idx]
      exact hP.some_mem (α i)
  refine ⟨mkBijectiveCharacter hP g₀ α hg_block, ?_⟩
  rw [isInnerInverse_iff]
  ext1
  refine MulOpposite.unop_injective (funext fun x ↦ ?_)
  have hx : ∃ a : X, f.1.unop a = f.1.unop x := ⟨x, rfl⟩
  change f.1.unop
    (((mkBijectiveCharacter hP g₀ α hg_block : bijectiveCharacterSubmonoid hP) :
      (Function.End X)ᵐᵒᵖ).unop (f.1.unop x)) = f.1.unop x
  rw [unop_coe_mkBijectiveCharacter_apply]
  dsimp only [g₀]
  simp only [hx, ↓reduceDIte]
  exact hx.choose_spec

/-- The set of regular elements of `bijectiveCharacterSubmonoid hP` is the entire monoid. -/
theorem regularSet_bijectiveCharacterSubmonoid {I : Type v} {X : Type u} {P : I → Set X}
    (hP : IndexedPartition P) :
    Semigroup.regularSet (bijectiveCharacterSubmonoid hP) = Set.univ :=
  Semigroup.regularSet_eq_univ_iff.mpr (isRegular_bijectiveCharacterSubmonoid hP)

end Regularity

/-! ### 3. Unit-regular elements and global unit-regularity of $\mathcal{B}(X, \mathcal{P})$ -/

section UnitRegularity

private lemma exists_equiv_comp_eq_of_collapseCard_eq_deficitCard {A B : Type u} {φ : A → B}
    (hcd : Function.collapseCard φ = Function.deficitCard φ) :
    ∃ ψ : B ≃ A, ∀ x : A, φ (ψ (φ x)) = φ x := by
  classical
  let T : Set A := Set.range (Quotient.out : Quotient (Setoid.ker φ) → A)
  obtain ⟨eCompl⟩ := Cardinal.eq.mp hcd.symm
  let eRange : ↑(Set.range φ) ≃ ↑T :=
    (Setoid.quotientKerEquivRange φ).symm.trans
      (Equiv.ofInjective (Quotient.out : Quotient (Setoid.ker φ) → A) Quotient.out_injective)
  let ψ : B ≃ A :=
    (Equiv.Set.sumCompl (Set.range φ)).symm.trans
      ((Equiv.sumCongr eRange eCompl).trans (Equiv.Set.sumCompl T))
  refine ⟨ψ, fun x ↦ ?_⟩
  have hx_mem : φ x ∈ Set.range φ := ⟨x, rfl⟩
  have hsum : (Equiv.Set.sumCompl (Set.range φ)).symm (φ x) = Sum.inl ⟨φ x, hx_mem⟩ :=
    Equiv.Set.sumCompl_symm_apply_of_mem hx_mem
  have hψ_apply : ψ (φ x) = (eRange ⟨φ x, hx_mem⟩).1 := by
    simp only [ψ, Equiv.trans_apply, hsum, Equiv.sumCongr_apply, Sum.map_inl,
      Equiv.Set.sumCompl_apply_inl]
  have hq : (Setoid.quotientKerEquivRange φ).symm ⟨φ x, hx_mem⟩ = Quotient.mk (Setoid.ker φ) x :=
    (Setoid.quotientKerEquivRange φ).symm_apply_eq.mpr rfl
  have heRange : (eRange ⟨φ x, hx_mem⟩).1 = (Quotient.mk (Setoid.ker φ) x).out := by
    simp only [eRange, Equiv.trans_apply, hq]
    rfl
  rw [hψ_apply, heRange]
  exact Setoid.ker_apply_mk_out x

private lemma collapseCard_comp_equiv {A B C : Type*} (e : B ≃ C) (φ : A → B) :
    Function.collapseCard (⇑e ∘ φ) = Function.collapseCard φ := by
  have hker : Setoid.ker (⇑e ∘ φ) = Setoid.ker φ :=
    Setoid.ext fun _ _ ↦ e.injective.eq_iff
  rw [Function.collapseCard_def, Function.collapseCard_def, hker]

private lemma deficitCard_comp_equiv {A : Type*} {B C : Type u} (e : B ≃ C) (φ : A → B) :
    Function.deficitCard (⇑e ∘ φ) = Function.deficitCard φ := by
  rw [Function.deficitCard_def, Function.deficitCard_def]
  exact Cardinal.mk_congr
    { toFun := fun z ↦ ⟨e.symm z.1, fun ⟨x, hx⟩ ↦
        z.2 ⟨x, (congrArg e hx).trans (e.apply_symm_apply z.1)⟩⟩
      invFun := fun y ↦ ⟨e y.1, fun ⟨x, hx⟩ ↦ y.2 ⟨x, e.injective hx⟩⟩
      left_inv := fun z ↦ Subtype.ext (e.apply_symm_apply z.1)
      right_inv := fun y ↦ Subtype.ext (e.symm_apply_apply y.1) }

/-- An element `f : bijectiveCharacterSubmonoid hP` is unit-regular in $\mathcal{B}(X, \mathcal{P})$
if and only if every block restriction `bijectiveBlockRestriction hP f i` has equal collapse
cardinal and range-deficiency cardinal: $\mathrm{c}(f|_{P_i}) = \mathrm{d}(f|_{P_i})$ for all
$i \in I$. -/
theorem isUnitRegularElem_bijectiveCharacterSubmonoid_iff {I : Type v} {X : Type u}
    {P : I → Set X} (hP : IndexedPartition P) (f : bijectiveCharacterSubmonoid hP) :
    Monoid.IsUnitRegularElem f ↔
      ∀ i : I, Function.collapseCard (bijectiveBlockRestriction hP f i) =
        Function.deficitCard (bijectiveBlockRestriction hP f i) := by
  rw [Monoid.isUnitRegularElem_iff]
  constructor
  · rintro ⟨u, hu⟩ i
    let g : bijectiveCharacterSubmonoid hP := u
    let j : I := charPerm hP f i
    have hgj : charPerm hP g j = i := by
      apply (charPerm hP f).injective
      simpa only [j, charPerm_mul, Equiv.trans_apply] using
        congrArg (fun h ↦ charPerm hP h i) hu
    have hbij_g : Function.Bijective (bijectiveBlockRestriction hP g j) :=
      (isUnit_bijectiveCharacterSubmonoid_iff hP g).mp u.isUnit j
    let ej : ↥(P j) ≃ ↥(P i) :=
      (Equiv.ofBijective (bijectiveBlockRestriction hP g j) hbij_g).trans
        (setEqEquiv (congrArg P hgj))
    have hej_coe : ∀ y : ↥(P j), (ej y : X) = g.1.unop y.1 := fun y ↦ by
      change (bijectiveBlockRestriction hP g j y : X) = g.1.unop y.1
      exact coe_bijectiveBlockRestriction_apply hP g j y
    let fi : ↥(P i) → ↥(P j) := bijectiveBlockRestriction hP f i
    have hreg : ∀ x : ↥(P i), fi (ej (fi x)) = fi x := fun x ↦ Subtype.ext <| by
      rw [coe_bijectiveBlockRestriction_apply, hej_coe, coe_bijectiveBlockRestriction_apply]
      exact congrFun (congrArg MulOpposite.unop (congrArg Subtype.val hu)) x.1
    have hT : (Setoid.ker fi).IsTransversal (Set.range (⇑ej ∘ fi)) :=
      Function.range_comp_isTransversal_ker hreg
    rw [Function.collapseCard_eq_cardinal_compl hT, Function.deficitCard_def]
    exact Cardinal.mk_congr
      { toFun := fun x ↦ ⟨ej.symm x.1, fun ⟨z, hz⟩ ↦
          x.2 ⟨z, (congrArg ej hz).trans (ej.apply_symm_apply x.1)⟩⟩
        invFun := fun y ↦ ⟨ej y.1, fun ⟨z, hz⟩ ↦ y.2 ⟨z, ej.injective hz⟩⟩
        left_inv := fun x ↦ Subtype.ext (ej.apply_symm_apply x.1)
        right_inv := fun y ↦ Subtype.ext (ej.symm_apply_apply y.1) }
  · intro hcd
    classical
    have hex : ∀ j : I, ∃ ψ : ↥(P (charPerm hP f j)) ≃ ↥(P j),
        ∀ x : ↥(P j), bijectiveBlockRestriction hP f j (ψ (bijectiveBlockRestriction hP f j x)) =
          bijectiveBlockRestriction hP f j x :=
      fun j ↦ exists_equiv_comp_eq_of_collapseCard_eq_deficitCard (hcd j)
    choose ψ hψ using hex
    let α : Equiv.Perm I := (charPerm hP f).symm
    let hblk : (i : I) → ↥(P i) ≃ ↥(P (α i)) := fun i ↦
      (setEqEquiv (congrArg P ((charPerm hP f).apply_symm_apply i).symm)).trans (ψ (α i))
    let g₀ : X → X := fun y ↦ (hblk (hP.index y) ⟨y, hP.mem_index y⟩).1
    have hg_apply : ∀ (i : I) {y : X} (hy : y ∈ P i), g₀ y = (hblk i ⟨y, hy⟩).1 := by
      intro i y hy
      have hidx : i = hP.index y := (hP.mem_iff_index_eq.mp hy).symm
      subst hidx
      rfl
    have hg_sub : ∀ i : I, g₀ '' P i ⊆ P (α i) := by
      rintro i _ ⟨y, hy, rfl⟩
      rw [hg_apply i hy]
      exact (hblk i ⟨y, hy⟩).2
    let gB : bijectiveCharacterSubmonoid hP := mkBijectiveCharacter hP g₀ α hg_sub
    have hgB_unit : IsUnit gB := by
      rw [isUnit_bijectiveCharacterSubmonoid_iff hP gB]
      intro i
      have hchar_g : charPerm hP gB i = α i :=
        congrFun (congrArg DFunLike.coe (charPerm_mkBijectiveCharacter hP g₀ α hg_sub)) i
      let ec' : ↥(P (α i)) ≃ ↥(P (charPerm hP gB i)) :=
        setEqEquiv (congrArg P hchar_g.symm)
      have hcomp : bijectiveBlockRestriction hP gB i = ⇑((hblk i).trans ec') := by
        funext y
        apply Subtype.ext
        rw [coe_bijectiveBlockRestriction_apply]
        change ((gB : bijectiveCharacterSubmonoid hP) : (Function.End X)ᵐᵒᵖ).unop y.1 =
          (hblk i y).1
        rw [unop_coe_mkBijectiveCharacter_apply]
        exact hg_apply i y.2
      rw [hcomp]
      exact ((hblk i).trans ec').bijective
    refine ⟨hgB_unit.unit, Subtype.ext (MulOpposite.unop_injective (funext fun x ↦ ?_))⟩
    have hu_val : (hgB_unit.unit : bijectiveCharacterSubmonoid hP) = gB := hgB_unit.unit_spec
    change ((f * (hgB_unit.unit : bijectiveCharacterSubmonoid hP) * f :
      bijectiveCharacterSubmonoid hP) : (Function.End X)ᵐᵒᵖ).unop x = f.1.unop x
    rw [hu_val]
    let j : I := hP.index x
    have hxj : x ∈ P j := hP.mem_index x
    let z : X := f.1.unop x
    have hzj : z ∈ P (charPerm hP f j) := image_block_subset_charPerm hP f j ⟨x, hxj, rfl⟩
    have hgz : g₀ z = (ψ j (bijectiveBlockRestriction hP f j ⟨x, hxj⟩)).1 := by
      rw [hg_apply (charPerm hP f j) hzj]
      have hαj : ∀ (k : I) (hk : k = j) (hz' : z ∈ P (charPerm hP f k)),
          (ψ k ⟨z, hz'⟩).1 = (ψ j (bijectiveBlockRestriction hP f j ⟨x, hxj⟩)).1 := by
        rintro k rfl _
        congr 2
        apply Subtype.ext
        exact (coe_bijectiveBlockRestriction_apply hP f j ⟨x, hxj⟩).symm
      exact hαj (α (charPerm hP f j)) ((charPerm hP f).symm_apply_apply j) _
    change f.1.unop (((gB : bijectiveCharacterSubmonoid hP) : (Function.End X)ᵐᵒᵖ).unop z) =
      f.1.unop x
    rw [unop_coe_mkBijectiveCharacter_apply, hgz]
    have hstep := congrArg Subtype.val (hψ j ⟨x, hxj⟩)
    rwa [coe_bijectiveBlockRestriction_apply, coe_bijectiveBlockRestriction_apply] at hstep

/-- Membership characterization of `Monoid.unitRegularSet (bijectiveCharacterSubmonoid hP)` by
blockwise equality of collapse cardinal and range-deficiency cardinal. -/
theorem mem_unitRegularSet_bijectiveCharacterSubmonoid_iff {I : Type v} {X : Type u}
    {P : I → Set X} (hP : IndexedPartition P) (f : bijectiveCharacterSubmonoid hP) :
    f ∈ Monoid.unitRegularSet (bijectiveCharacterSubmonoid hP) ↔
      ∀ i : I, Function.collapseCard (bijectiveBlockRestriction hP f i) =
        Function.deficitCard (bijectiveBlockRestriction hP f i) := by
  rw [Monoid.mem_unitRegularSet_iff, isUnitRegularElem_bijectiveCharacterSubmonoid_iff]

/-- The monoid `bijectiveCharacterSubmonoid hP` is unit-regular if and only if the partition `P` is
uniform and every block `P i` is finite. -/
theorem isUnitRegular_bijectiveCharacterSubmonoid_iff {I : Type v} {X : Type u}
    {P : I → Set X} (hP : IndexedPartition P) :
    Monoid.IsUnitRegular (bijectiveCharacterSubmonoid hP) ↔
      IndexedPartition.IsUniform P ∧ ∀ i : I, (P i).Finite := by
  rw [Monoid.isUnitRegular_iff]
  constructor
  · intro hureg
    refine ⟨IndexedPartition.isUniform_iff.mpr fun j k ↦ ?_, fun i ↦ ?_⟩
    · by_contra hne
      classical
      have : Nonempty ↥(P j) := ⟨⟨hP.some j, hP.some_mem j⟩⟩
      have : Nonempty ↥(P k) := ⟨⟨hP.some k, hP.some_mem k⟩⟩
      obtain ⟨φ, hφ⟩ :=
        Function.exists_collapseCard_ne_deficitCard (X := ↥(P j)) (Y := ↥(P k)) (Or.inl hne)
      let α : Equiv.Perm I := Equiv.swap j k
      let f₀ : X → X := fun x ↦
        if hx : hP.index x = j then (φ ⟨x, hP.mem_iff_index_eq.mpr hx⟩).1
        else hP.some (α (hP.index x))
      have hf_sub : ∀ i : I, f₀ '' P i ⊆ P (α i) := by
        rintro i _ ⟨x, hxi, rfl⟩
        have hidx : hP.index x = i := hP.mem_iff_index_eq.mp hxi
        by_cases hij : i = j
        · subst hij
          simp only [f₀, hidx, ↓reduceDIte]
          simpa only [α, Equiv.swap_apply_left] using (φ ⟨x, hxi⟩).2
        · simp only [f₀, hidx, hij, ↓reduceDIte]
          exact hP.some_mem (α i)
      let fB : bijectiveCharacterSubmonoid hP := mkBijectiveCharacter hP f₀ α hf_sub
      have hchar_j : charPerm hP fB j = k := by
        rw [charPerm_mkBijectiveCharacter]
        exact Equiv.swap_apply_left j k
      let ec : ↥(P k) ≃ ↥(P (charPerm hP fB j)) := setEqEquiv (congrArg P hchar_j.symm)
      have hbr : bijectiveBlockRestriction hP fB j = ⇑ec ∘ φ := by
        funext x
        apply Subtype.ext
        have hidx : hP.index x.1 = j := hP.mem_iff_index_eq.mp x.2
        rw [coe_bijectiveBlockRestriction_apply, unop_coe_mkBijectiveCharacter_apply]
        simp only [f₀, hidx, ↓reduceDIte]
        rfl
      have hj_eq := (isUnitRegularElem_bijectiveCharacterSubmonoid_iff hP fB).mp (hureg fB) j
      rw [hbr, collapseCard_comp_equiv, deficitCard_comp_equiv] at hj_eq
      exact hφ hj_eq
    · by_contra hinf
      classical
      have hinf_coe : Infinite ↥(P i) := not_finite_iff_infinite.mp hinf
      have : Nonempty ↥(P i) := ⟨⟨hP.some i, hP.some_mem i⟩⟩
      obtain ⟨ψ, hψ⟩ := Function.exists_collapseCard_ne_deficitCard
        (X := ↥(P i)) (Y := ↥(P i)) (Or.inr (Or.inl hinf_coe))
      let g₀ : X → X := fun x ↦ if hx : x ∈ P i then (ψ ⟨x, hx⟩).1 else x
      have hg_sub : ∀ k : I, g₀ '' P k ⊆ P ((1 : Equiv.Perm I) k) := by
        rintro k _ ⟨x, hxk, rfl⟩
        change g₀ x ∈ P k
        by_cases hki : k = i
        · subst hki
          simp only [g₀, hxk, ↓reduceDIte]
          exact (ψ ⟨x, hxk⟩).2
        · have hxni : x ∉ P i := fun hxi ↦ hki (hP.eq_of_mem hxk hxi)
          simp only [g₀, hxni, ↓reduceDIte]
          exact hxk
      let gB : bijectiveCharacterSubmonoid hP := mkBijectiveCharacter hP g₀ 1 hg_sub
      have hchar_i : charPerm hP gB i = i := by
        rw [charPerm_mkBijectiveCharacter]
        rfl
      let ec : ↥(P i) ≃ ↥(P (charPerm hP gB i)) := setEqEquiv (congrArg P hchar_i.symm)
      have hbr : bijectiveBlockRestriction hP gB i = ⇑ec ∘ ψ := by
        funext x
        apply Subtype.ext
        rw [coe_bijectiveBlockRestriction_apply, unop_coe_mkBijectiveCharacter_apply]
        simp only [g₀, x.2, ↓reduceDIte]
        rfl
      have hi_eq := (isUnitRegularElem_bijectiveCharacterSubmonoid_iff hP gB).mp (hureg gB) i
      rw [hbr, collapseCard_comp_equiv, deficitCard_comp_equiv] at hi_eq
      exact hψ hi_eq
  · rintro ⟨hunif, hfin⟩ f
    rw [isUnitRegularElem_bijectiveCharacterSubmonoid_iff hP f]
    intro i
    have : Finite ↥(P i) := hfin i
    exact Function.collapseCard_eq_deficitCard_of_finite
      (IndexedPartition.isUniform_iff.mp hunif i (charPerm hP f i))
      (bijectiveBlockRestriction hP f i)

end UnitRegularity

/-! ### 4. Non-degenerate intended-domain benchmark on $\mathbb{N} \times \mathrm{Fin}\,3$ -/

section Benchmark

/-- First-coordinate fiber block `{p : ℕ × Fin 3 | p.1 = n}` of cardinality `3`. -/
def natFinThreeBlock (n : ℕ) : Set (ℕ × Fin 3) :=
  {p | p.1 = n}

lemma natFinThreeBlock_def (n : ℕ) :
    natFinThreeBlock n = {p | p.1 = n} := by
  rfl

@[simp, grind =]
theorem mem_natFinThreeBlock_iff {n : ℕ} {p : ℕ × Fin 3} :
    p ∈ natFinThreeBlock n ↔ p.1 = n := by
  rfl

/-- Canonical `IndexedPartition` of `ℕ × Fin 3` into three-element fibers `natFinThreeBlock n`. -/
def natFinThreePartition : IndexedPartition natFinThreeBlock where
  eq_of_mem h₁ h₂ := h₁.symm.trans h₂
  some n := (n, 0)
  some_mem _ := rfl
  index p := p.1
  mem_index _ := rfl

@[simp, grind =]
theorem natFinThreePartition_some (n : ℕ) :
    natFinThreePartition.some n = (n, 0) := by
  rfl

@[simp, grind =]
theorem natFinThreePartition_index (p : ℕ × Fin 3) :
    natFinThreePartition.index p = p.1 := by
  rfl

private def natFinThreeBlockEquiv (n : ℕ) : ↥(natFinThreeBlock n) ≃ Fin 3 where
  toFun x := x.1.2
  invFun k := ⟨(n, k), rfl⟩
  left_inv x := Subtype.ext (Prod.ext x.2.symm rfl)
  right_inv _ := rfl

/-- On the infinite set `ℕ × Fin 3` equipped with the non-trivial uniform three-element fiber
partition `natFinThreePartition`, the monoid `bijectiveCharacterSubmonoid natFinThreePartition` is
unit-regular while the ambient full transformation monoid `(Function.End (ℕ × Fin 3))ᵐᵒᵖ` is not
unit-regular. -/
theorem not_isTrivial_and_isUnitRegular_natFinThreePartition :
    ¬ IndexedPartition.IsTrivial natFinThreeBlock ∧
      Infinite (ℕ × Fin 3) ∧
      Monoid.IsUnitRegular (bijectiveCharacterSubmonoid natFinThreePartition) ∧
      ¬ Monoid.IsUnitRegular (Function.End (ℕ × Fin 3))ᵐᵒᵖ := by
  have hnot_triv : ¬ IndexedPartition.IsTrivial natFinThreeBlock := by
    rw [IndexedPartition.isTrivial_iff]
    rintro (hsing | hsub)
    · have h01 : ((0 : ℕ), (0 : Fin 3)) = (0, 1) :=
        hsing 0 (mem_natFinThreeBlock_iff.mpr rfl) (mem_natFinThreeBlock_iff.mpr rfl)
      exact Fin.zero_ne_one (congrArg Prod.snd h01)
    · exact Nat.zero_ne_one (hsub.elim 0 1)
  have hinf : Infinite (ℕ × Fin 3) :=
    Infinite.of_injective (fun n : ℕ ↦ (n, (0 : Fin 3))) fun _ _ h ↦ congrArg Prod.fst h
  have hureg : Monoid.IsUnitRegular (bijectiveCharacterSubmonoid natFinThreePartition) := by
    rw [isUnitRegular_bijectiveCharacterSubmonoid_iff]
    refine ⟨IndexedPartition.isUniform_iff.mpr fun m n ↦
      Cardinal.mk_congr ((natFinThreeBlockEquiv m).trans (natFinThreeBlockEquiv n).symm),
      fun n ↦ ?_⟩
    exact Set.finite_coe_iff.mp (Finite.of_equiv (Fin 3) (natFinThreeBlockEquiv n).symm)
  have hnot_ureg : ¬ Monoid.IsUnitRegular (Function.End (ℕ × Fin 3))ᵐᵒᵖ := by
    rw [isUnitRegular_endOp_iff_finite]
    exact @not_finite (ℕ × Fin 3) hinf
  exact ⟨hnot_triv, hinf, hureg, hnot_ureg⟩

end Benchmark

end Papers.arxiv_2212_14239

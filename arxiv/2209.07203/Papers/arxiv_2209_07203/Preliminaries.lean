module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard Rybołowicz and Carlos
   Zapata-Carratalá, "Biunit pairs in semiheaps and associated semigroups", arXiv:2209.07203
   (2022-09-15), https://arxiv.org/abs/2209.07203. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.Semiheap.Basic
public import PaperLib.Algebra.Semiheap.Defs
public import PaperLib.Algebra.Semiheap.Embedding

import Mathlib.Algebra.Group.Ext

/-!
# Preliminaries: Section 1 Recalls, Variant Semigroups, and Heap-Group Specialization

This module formalizes the Section 1 (`\label{sec:pre}`) recalls and paper-specific preliminary
constructions from the Introduction and Section 1 of Rybołowicz and Zapata-Carratalá
(`arXiv:2209.07203v1`), inside `namespace Papers.«arxiv-2209.07203»` on top of
`PaperLib.Algebra.Semiheap` and `PaperLib.CategoryTheory.Dagger`:

- **Section 1 recalls (`wagner_involutedMonoid_of_biunit`, `wagner_biunitEquivStarMonoid`,
  `wagner_exists_embedding_biunit`, `wagner_exists_embedding_starMonoid`,
  `heap_pointedEquivGroup`, `heap_exists_embedding_group`)**: 1-to-1 recalls of Wagner's
  biunit-to-involuted-monoid theorem (`\label{monoidsemiheap}`), bijective correspondence
  (Corollary after `\label{monoidsemiheap}`), semiheap embedding theorems (`\label{embedsemiheap}`),
  and the heap-to-group correspondence and embedding remark at the end of Section 1.
- **Hickey's variant semigroups (`semigroupVariant`)**: for any semigroup `S` and `c : S`,
  `semigroupVariant S c` equips `S` with the sandwich multiplication `x * c * y`. In a semiheap `S`
  with a biunit `e`, `retractSemigroup_eq_variant` identifies `Semiheap.retractSemigroup S a`
  strictly with the variant of `he.monoid.toSemigroup` at `Ternar.middleShift e e a = ⁅e, a, e⁆`.
- **Relational vs. dagger-hom semiheaps (`relCatHomSemiheapEquivSetRel`)**: a canonical
  `TernarEquiv` given by `CategoryTheory.RelCat.Hom.rel` identifying the dagger-category hom-set
  semiheap on `X ⟶ Y` in `CategoryTheory.RelCat` with `SetRel.semiheap X Y`.
- **Non-isomorphic retract semigroups (`setRel_finTwo_retract_nonIso`)**: in
  `SetRel.semiheap (Fin 2) (Fin 2)`, the retract semigroup at `SetRel.id` has `SetRel.id` as a
  two-sided identity (`setRel_retract_id_mul`, `setRel_retract_id_twoSidedId`), whereas the retract
  semigroup at `⊥` (`∅`) is constantly `⊥` and admits no identity (`setRel_retract_bot_mul`,
  `setRel_retract_bot_no_id`); hence the two retract semigroups are not multiplicatively isomorphic.
- **Specialization of Wagner's correspondence to heaps and groups**: `groupStarMul` equips any
  group with `star x = x⁻¹`, `heapOfGroup_eq_ofStarMul` equates `Heap.ofGroup` with
  `Semiheap.ofStarMul` whenever `star = inv`, `starMonoid_groupOfAllBiunit` promotes any star
  monoid in which every element satisfies `e * star e = 1 ∧ star e * e = 1` to a group whose
  `Heap.ofGroup` recovers `Semiheap.ofStarMul` (`starMonoid_ofGroup_groupOfAllBiunit`,
  `starMonoid_exists_heap_ofStarMul_iff`), and `heap_biunitEquivStarMonoid_compat` (with
  `heap_biunitEquivStarMonoid_symm_ofAllBiunit`) shows how `Semiheap.biunitEquivStarMonoid`
  restricts on heaps and groups to `Heap.pointedEquivGroup`.

## Main declarations

- Section 1 recalls: `wagner_involutedMonoid_of_biunit`, `wagner_biunitEquivStarMonoid`,
  `wagner_exists_embedding_biunit`, `wagner_exists_embedding_starMonoid`,
  `heap_pointedEquivGroup`, `heap_exists_embedding_group`.
- Hickey's variant semigroups: `semigroupVariant`, `semigroupVariant_mul`,
  `retractSemigroup_eq_variant`.
- Relational and dagger-hom semiheaps: `relCatHomSemiheapEquivSetRel`,
  `relCatHomSemiheapEquivSetRel_apply`, `relCatHomSemiheapEquivSetRel_symm_apply`,
  `setRel_retract_id_mul`, `setRel_retract_id_twoSidedId`, `setRel_retract_bot_mul`,
  `setRel_retract_bot_no_id`, `setRel_finTwo_retract_nonIso`.
- Heap-group specialization: `groupStarMul`, `groupStarMul_star`, `heapOfGroup_eq_ofStarMul`,
  `starMonoid_groupOfAllBiunit`, `starMonoid_groupOfAllBiunit_mul`,
  `starMonoid_groupOfAllBiunit_one`, `starMonoid_groupOfAllBiunit_inv`,
  `starMonoid_ofGroup_groupOfAllBiunit`, `starMonoid_exists_heap_ofStarMul_iff`,
  `heap_biunitEquivStarMonoid_compat`, `heap_biunitEquivStarMonoid_symm_ofAllBiunit`.

## Source correspondence

`Biunitpairs_arxiv.tex` (`arXiv:2209.07203v1`, Introduction and
Section 1 `\label{sec:pre}`):
- Non-isomorphic retract semigroups at distinct elements (Introduction): `setRel_retract_id_mul`,
  `setRel_retract_id_twoSidedId`, `setRel_retract_bot_mul`, `setRel_retract_bot_no_id`,
  `setRel_finTwo_retract_nonIso`.
- Binary relations and dagger-category hom-sets (`\label{sec:pre}`):
  `relCatHomSemiheapEquivSetRel`, `relCatHomSemiheapEquivSetRel_apply`,
  `relCatHomSemiheapEquivSetRel_symm_apply`.
- Involuted semigroups and groups (`\label{exm:sg-to-sh}`): `groupStarMul`, `groupStarMul_star`,
  `heapOfGroup_eq_ofStarMul`.
- Wagner's involuted monoid theorem (`\label{monoidsemiheap}`): `wagner_involutedMonoid_of_biunit`.
- Wagner's biunit-to-involuted-monoid bijection (Corollary after `\label{monoidsemiheap}`):
  `wagner_biunitEquivStarMonoid`.
- Wagner's embedding theorems (`\label{embedsemiheap}`): `wagner_exists_embedding_biunit`,
  `wagner_exists_embedding_starMonoid`.
- Hickey's variant remark for retract semigroups with a biunit: `semigroupVariant`,
  `semigroupVariant_mul`, `retractSemigroup_eq_variant`.
- Heap-group specialization (end of `\label{sec:pre}`): `heap_pointedEquivGroup`,
  `heap_exists_embedding_group`, `starMonoid_groupOfAllBiunit`,
  `starMonoid_ofGroup_groupOfAllBiunit`, `starMonoid_exists_heap_ofStarMul_iff`,
  `heap_biunitEquivStarMonoid_compat`, `heap_biunitEquivStarMonoid_symm_ofAllBiunit`.
-/

public section

universe u

namespace Papers.arxiv_2209_07203

/-! ### Section 1: Wagner's Correspondence, Embeddings, and Heap-Group Recalls -/

/-- **Wagner's Theorem (`\label{monoidsemiheap}`)**: given a semiheap `S` and a biunit `e : S`,
`he.monoid` and `he.starMul` form an involuted monoid with multiplication `⁅x, e, y⁆`, identity
`e`, and star `⁅e, x, e⁆`, recovering the semiheap bracket via `⁅a, b, c⁆ = a * star b * c`; for
any other biunit `u : S`, `he.starMulEquiv hu` gives the star-monoid isomorphism `x ↦ ⁅x, e, u⁆`.
-/
theorem wagner_involutedMonoid_of_biunit {S : Type*} [Semiheap S] {e : S}
    (he : Semiheap.IsBiunit e) :
    (∀ x y : S, he.monoid.mul x y = Ternar.br x e y) ∧
    he.monoid.one = e ∧
    (∀ x : S, @Star.star S he.starMul.toStar x = Ternar.br e x e) ∧
    (∀ a b c : S,
      Ternar.br a b c =
        he.monoid.mul (he.monoid.mul a (@Star.star S he.starMul.toStar b)) c) ∧
    (∀ {u : S} (hu : Semiheap.IsBiunit u),
      ∀ x : S, (he.starMulEquiv hu) x = Ternar.br x e u) :=
  ⟨he.monoid_mul, he.monoid_one, he.star_apply, he.br_eq_retract_middleShift,
    fun hu ↦ he.starMulEquiv_apply hu⟩

/-- **Wagner's Correspondence** (Corollary after `\label{monoidsemiheap}`): canonical bijection
between semiheaps equipped with a chosen biunit and involuted monoids. -/
abbrev wagner_biunitEquivStarMonoid (S : Type*) :
    ((s : Semiheap S) × { e : S // @Semiheap.IsBiunit S s.toTernar e }) ≃
      ((m : Monoid S) × (@StarMul S m.toMul)) :=
  Semiheap.biunitEquivStarMonoid S

/-- **Wagner's Embedding Theorem (`\label{embedsemiheap}`, part 1)**: every semiheap `S` embeds
via an injective `TernarHom` into a semiheap admitting a biunit element. -/
theorem wagner_exists_embedding_biunit {S : Type u} [Semiheap S] :
    ∃ (T : Type u) (_ : Semiheap T) (e : T) (f : TernarHom S T),
      Semiheap.IsBiunit e ∧ Function.Injective f :=
  Semiheap.exists_embedding_biunit

/-- **Wagner's Embedding Theorem (`\label{embedsemiheap}`, part 2)**: every semiheap `S` embeds
injectively into an involuted monoid `M` via a map satisfying
`f ⁅a, b, c⁆ = f a * star (f b) * f c`. -/
theorem wagner_exists_embedding_starMonoid {S : Type u} [Semiheap S] :
    ∃ (M : Type u) (_ : Monoid M) (_ : StarMul M) (f : S → M),
      Function.Injective f ∧
        ∀ a b c : S, f (Ternar.br a b c) = f a * star (f b) * f c :=
  Semiheap.exists_embedding_starMonoid

/-- Canonical bijection between pointed heap structures on `H` and group structures on `H`
(final remark of Section 1, `\label{sec:pre}`). -/
abbrev heap_pointedEquivGroup (H : Type*) : ((_ : Heap H) × H) ≃ Group H :=
  Heap.pointedEquivGroup H

/-- **Wagner's Embedding Theorem for Heaps** (final remark of Section 1, `\label{sec:pre}`):
every heap `H` embeds injectively into a group `G` via a map satisfying
`f ⁅a, b, c⁆ = f a * (f b)⁻¹ * f c`. -/
theorem heap_exists_embedding_group {H : Type u} [Heap H] :
    ∃ (G : Type u) (_ : Group G) (f : H → G),
      Function.Injective f ∧ ∀ a b c : H, f (Ternar.br a b c) = f a * (f b)⁻¹ * f c :=
  Heap.exists_embedding_group

/-! ### Section 2: Hickey's Variant Semigroup and Biunit Retracts -/

/-- Given a semigroup `S` and a sandwich element `c : S`, Hickey's *variant* semigroup equips `S`
with the associative multiplication `(x, y) ↦ x * c * y`. -/
@[expose, instance_reducible]
def semigroupVariant (S : Type*) [Semigroup S] (c : S) : Semigroup S where
  mul x y := x * c * y
  mul_assoc x y z := by
    change x * c * y * c * z = x * c * (y * c * z)
    simp only [mul_assoc]

/-- Multiplication in `semigroupVariant S c` is `(x, y) ↦ x * c * y`. -/
theorem semigroupVariant_mul {S : Type*} [Semigroup S] (c x y : S) :
    (semigroupVariant S c).mul x y = x * c * y := rfl

/-- In a semiheap `S` with a biunit `e`, the `a`-retract semigroup `Semiheap.retractSemigroup S a`
equals Hickey's variant of the `e`-retract monoid `he.monoid.toSemigroup` at
`Ternar.middleShift e e a = ⁅e, a, e⁆`. -/
theorem retractSemigroup_eq_variant {S : Type*} [Semiheap S] {e : S}
    (he : Semiheap.IsBiunit e) (a : S) :
    Semiheap.retractSemigroup S a =
      @semigroupVariant S he.monoid.toSemigroup (Ternar.middleShift e e a) := by
  refine Semigroup.ext (funext fun x ↦ funext fun y ↦ ?_)
  rw [Semiheap.retractSemigroup_mul, @semigroupVariant_mul S he.monoid.toSemigroup]
  change Ternar.br x a y = he.monoid.mul (he.monoid.mul x (Ternar.middleShift e e a)) y
  rw [he.monoid_mul, he.monoid_mul]
  exact he.br_eq_retract_middleShift x a y

/-! ### Section 3: Relational vs. Dagger-Hom Semiheaps and Non-Isomorphic Retracts -/

/-- Canonical `TernarEquiv` identifying the dagger-category hom-set semiheap on `X ⟶ Y` in
`CategoryTheory.RelCat` (`CategoryTheory.DaggerCategory.homSemiheap`) with `SetRel.semiheap X Y`
via `CategoryTheory.RelCat.Hom.rel`. -/
@[expose]
def relCatHomSemiheapEquivSetRel (X Y : CategoryTheory.RelCat.{u}) :
    @TernarEquiv (X ⟶ Y) (SetRel X Y)
      (@CategoryTheory.DaggerCategory.homSemiheap CategoryTheory.RelCat _ X Y).toTernar
      (SetRel.semiheap X Y).toTernar :=
  @TernarEquiv.mk (X ⟶ Y) (SetRel X Y)
    (@CategoryTheory.DaggerCategory.homSemiheap CategoryTheory.RelCat _ X Y).toTernar
    (SetRel.semiheap X Y).toTernar
    { toFun := CategoryTheory.RelCat.Hom.rel
      invFun := CategoryTheory.RelCat.Hom.ofRel
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
    (fun f g h ↦ by
      change CategoryTheory.RelCat.Hom.rel
          ((@CategoryTheory.DaggerCategory.homSemiheap CategoryTheory.RelCat _ X Y).toTernar.br
            f g h) =
        (SetRel.semiheap X Y).toTernar.br f.rel g.rel h.rel
      rw [@CategoryTheory.DaggerCategory.homSemiheap_br CategoryTheory.RelCat _ X Y,
        @SetRel.semiheap_br X Y]
      rw [CategoryTheory.RelCat.Hom.rel_comp, CategoryTheory.RelCat.Hom.rel_comp,
        CategoryTheory.RelCat.dagger_rel]
      exact (SetRel.comp_assoc h.rel g.rel.inv f.rel).symm)

/-- Forward evaluation of `relCatHomSemiheapEquivSetRel`. -/
@[simp]
theorem relCatHomSemiheapEquivSetRel_apply {X Y : CategoryTheory.RelCat.{u}} (f : X ⟶ Y) :
    relCatHomSemiheapEquivSetRel X Y f = f.rel := rfl

/-- Inverse evaluation of `relCatHomSemiheapEquivSetRel`. -/
@[simp]
theorem relCatHomSemiheapEquivSetRel_symm_apply {X Y : CategoryTheory.RelCat.{u}}
    (R : SetRel X Y) :
    (@TernarEquiv.symm (X ⟶ Y) (SetRel X Y)
      (@CategoryTheory.DaggerCategory.homSemiheap CategoryTheory.RelCat _ X Y).toTernar
      (SetRel.semiheap X Y).toTernar
      (relCatHomSemiheapEquivSetRel X Y)) R = CategoryTheory.RelCat.Hom.ofRel R := rfl

section SetRelWitness

open scoped SetRel

/-- Multiplication in the retract semigroup of `SetRel.semiheap α α` at `SetRel.id` reverses
relational composition: `R₁ * R₂ = R₂ ○ R₁`. -/
theorem setRel_retract_id_mul {α : Type*} (R₁ R₂ : SetRel α α) :
    (@Semiheap.retractSemigroup _ (SetRel.semiheap α α) SetRel.id).mul R₁ R₂ = R₂ ○ R₁ := by
  rw [@Semiheap.retractSemigroup_mul _ (SetRel.semiheap α α) SetRel.id, @SetRel.semiheap_br α α]
  rw [SetRel.inv_id, SetRel.comp_id]

/-- `SetRel.id` is a two-sided identity in the retract semigroup of `SetRel.semiheap α α` at
`SetRel.id`. -/
theorem setRel_retract_id_twoSidedId {α : Type*} (R : SetRel α α) :
    (@Semiheap.retractSemigroup _ (SetRel.semiheap α α) SetRel.id).mul SetRel.id R = R ∧
    (@Semiheap.retractSemigroup _ (SetRel.semiheap α α) SetRel.id).mul R SetRel.id = R := by
  rw [setRel_retract_id_mul, setRel_retract_id_mul, SetRel.comp_id, SetRel.id_comp]
  exact ⟨rfl, rfl⟩

/-- Multiplication in the retract semigroup of `SetRel.semiheap α β` at `⊥` (`∅`) is constantly
`⊥`. -/
theorem setRel_retract_bot_mul {α β : Type*} (R₁ R₂ : SetRel α β) :
    (@Semiheap.retractSemigroup _ (SetRel.semiheap α β) ⊥).mul R₁ R₂ = ⊥ := by
  rw [@Semiheap.retractSemigroup_mul _ (SetRel.semiheap α β) ⊥, @SetRel.semiheap_br α β]
  rw [Set.bot_eq_empty, SetRel.inv_empty, SetRel.comp_empty, SetRel.empty_comp]

/-- When `α` and `β` are nonempty, the retract semigroup of `SetRel.semiheap α β` at `⊥` has
neither a left nor a right identity. -/
theorem setRel_retract_bot_no_id {α β : Type*} [Nonempty α] [Nonempty β] :
    ¬ ∃ e : SetRel α β, ∀ R : SetRel α β,
      (@Semiheap.retractSemigroup _ (SetRel.semiheap α β) ⊥).mul e R = R ∨
      (@Semiheap.retractSemigroup _ (SetRel.semiheap α β) ⊥).mul R e = R := by
  rintro ⟨e, he⟩
  have hmem : (Classical.arbitrary α, Classical.arbitrary β) ∈ (Set.univ : SetRel α β) := trivial
  rcases he Set.univ with h | h <;> rw [setRel_retract_bot_mul] at h
  · rw [← h] at hmem
    exact hmem
  · rw [← h] at hmem
    exact hmem

/-- In `SetRel.semiheap (Fin 2) (Fin 2)`, the retract semigroups at `SetRel.id` and at `⊥` (`∅`)
are not isomorphic. -/
theorem setRel_finTwo_retract_nonIso :
    IsEmpty (@MulEquiv _ _
      (@Semiheap.retractSemigroup _ (SetRel.semiheap (Fin 2) (Fin 2)) SetRel.id).toMul
      (@Semiheap.retractSemigroup _ (SetRel.semiheap (Fin 2) (Fin 2)) ⊥).toMul) := by
  refine ⟨fun e ↦ ?_⟩
  rcases e with ⟨eqv, hmap⟩
  apply setRel_retract_bot_no_id (α := Fin 2) (β := Fin 2)
  refine ⟨eqv SetRel.id, fun R' ↦ Or.inl ?_⟩
  obtain ⟨R, rfl⟩ := eqv.surjective R'
  have hcompat := hmap SetRel.id R
  change eqv ((@Semiheap.retractSemigroup _ (SetRel.semiheap (Fin 2) (Fin 2)) SetRel.id).mul
      SetRel.id R) =
    (@Semiheap.retractSemigroup _ (SetRel.semiheap (Fin 2) (Fin 2)) ⊥).mul
      (eqv SetRel.id) (eqv R) at hcompat
  rw [(setRel_retract_id_twoSidedId R).1] at hcompat
  exact hcompat.symm

end SetRelWitness

/-! ### Section 4: Specialization of Wagner's Correspondence to Heaps and Groups -/

/-- Equips a group `G` with the `StarMul` involution `star x = x⁻¹`. -/
@[expose, instance_reducible]
def groupStarMul (G : Type*) [Group G] : StarMul G where
  star x := x⁻¹
  star_involutive := inv_inv
  star_mul := mul_inv_rev

/-- Evaluation of `star` under `groupStarMul`. -/
theorem groupStarMul_star (G : Type*) [Group G] (x : G) :
    @Star.star G (groupStarMul G).toStar x = x⁻¹ := rfl

/-- When a group `G` carries a `StarMul` involution satisfying `∀ x : G, star x = x⁻¹`, the
underlying semiheap of `Heap.ofGroup G` equals `Semiheap.ofStarMul G`. -/
theorem heapOfGroup_eq_ofStarMul (G : Type*) [Group G] [StarMul G]
    (hstar : ∀ x : G, star x = x⁻¹) :
    (Heap.ofGroup G).toSemiheap = Semiheap.ofStarMul G := by
  refine Semiheap.ext fun a b c ↦ ?_
  rw [Heap.ofGroup_br, Semiheap.ofStarMul_br, hstar b]

/-- A star monoid `M` in which every element `e` satisfies `e * star e = 1 ∧ star e * e = 1`
carries a `Group` structure extending its monoid with `inv := star`. -/
@[expose, instance_reducible]
def starMonoid_groupOfAllBiunit (M : Type*) [Monoid M] [StarMul M]
    (hbi : ∀ e : M, e * star e = 1 ∧ star e * e = 1) : Group M :=
  { (inferInstance : Monoid M) with
    inv := star
    inv_mul_cancel := fun e ↦ (hbi e).2 }

/-- Multiplication in `starMonoid_groupOfAllBiunit` agrees with the ambient monoid. -/
theorem starMonoid_groupOfAllBiunit_mul {M : Type*} [Monoid M] [StarMul M]
    (hbi : ∀ e : M, e * star e = 1 ∧ star e * e = 1) (x y : M) :
    (starMonoid_groupOfAllBiunit M hbi).mul x y = x * y := rfl

/-- Identity element in `starMonoid_groupOfAllBiunit` agrees with the ambient monoid. -/
theorem starMonoid_groupOfAllBiunit_one {M : Type*} [Monoid M] [StarMul M]
    (hbi : ∀ e : M, e * star e = 1 ∧ star e * e = 1) :
    (starMonoid_groupOfAllBiunit M hbi).one = 1 := rfl

/-- Inversion in `starMonoid_groupOfAllBiunit` is `star`. -/
theorem starMonoid_groupOfAllBiunit_inv {M : Type*} [Monoid M] [StarMul M]
    (hbi : ∀ e : M, e * star e = 1 ∧ star e * e = 1) (x : M) :
    (starMonoid_groupOfAllBiunit M hbi).inv x = star x := rfl

/-- The group heap `Heap.ofGroup` of `starMonoid_groupOfAllBiunit` has underlying semiheap equal
to `Semiheap.ofStarMul M`. -/
theorem starMonoid_ofGroup_groupOfAllBiunit (M : Type*) [Monoid M] [StarMul M]
    (hbi : ∀ e : M, e * star e = 1 ∧ star e * e = 1) :
    (@Heap.ofGroup M (starMonoid_groupOfAllBiunit M hbi)).toSemiheap = Semiheap.ofStarMul M :=
  @heapOfGroup_eq_ofStarMul M (starMonoid_groupOfAllBiunit M hbi) _ fun x ↦
    (starMonoid_groupOfAllBiunit_inv hbi x).symm

/-- For a star monoid `M`, `Semiheap.ofStarMul M` extends to a `Heap` iff every element `e : M`
satisfies `e * star e = 1 ∧ star e * e = 1`. -/
theorem starMonoid_exists_heap_ofStarMul_iff (M : Type*) [Monoid M] [StarMul M] :
    (∃ h : Heap M, h.toSemiheap = Semiheap.ofStarMul M) ↔
      ∀ e : M, e * star e = 1 ∧ star e * e = 1 := by
  refine ⟨?_, fun hbi ↦
    ⟨@Heap.ofGroup M (starMonoid_groupOfAllBiunit M hbi),
      starMonoid_ofGroup_groupOfAllBiunit M hbi⟩⟩
  rintro ⟨h, hh⟩ e
  have hbi : @Semiheap.IsBiunit M (Semiheap.ofStarMul M).toTernar e := by
    have hb := @Heap.isBiunit M h e
    rwa [hh] at hb
  exact (Semiheap.ofStarMul_isBiunit_iff e).1 hbi

/-- Compatibility of Wagner's biunit bijection `Semiheap.biunitEquivStarMonoid` with the
pointed-heap-to-group bijection `Heap.pointedEquivGroup`: on any pointed heap `(h, e)`,
`Semiheap.biunitEquivStarMonoid` produces `((Heap.pointedEquivGroup H ⟨h, e⟩).toMonoid,
groupStarMul)`, and conversely `(Semiheap.biunitEquivStarMonoid H).symm` on
`(g.toMonoid, groupStarMul)` produces `(Heap.pointedEquivGroup H).symm g` viewed as a semiheap with
biunit. -/
theorem heap_biunitEquivStarMonoid_compat (H : Type*) :
    (∀ (h : Heap H) (e : H),
      Semiheap.biunitEquivStarMonoid H ⟨h.toSemiheap, ⟨e, @Heap.isBiunit H h e⟩⟩ =
        ⟨(Heap.pointedEquivGroup H ⟨h, e⟩).toMonoid,
          @groupStarMul H (Heap.pointedEquivGroup H ⟨h, e⟩)⟩) ∧
    (∀ (g : Group H),
      (Semiheap.biunitEquivStarMonoid H).symm ⟨g.toMonoid, @groupStarMul H g⟩ =
        ⟨((Heap.pointedEquivGroup H).symm g).1.toSemiheap,
          ⟨((Heap.pointedEquivGroup H).symm g).2,
            @Heap.isBiunit H ((Heap.pointedEquivGroup H).symm g).1
              ((Heap.pointedEquivGroup H).symm g).2⟩⟩) := by
  refine ⟨fun h e ↦ ?_, fun g ↦ ?_⟩
  · rw [Semiheap.biunitEquivStarMonoid_apply, Heap.pointedEquivGroup_apply]
    have hm : (@Semiheap.IsBiunit.monoid H h.toSemiheap e (@Heap.isBiunit H h e)) =
        (@Heap.toGroup H h e).toMonoid := Monoid.ext rfl
    have hsm : ∀ {m₁ m₂ : Monoid H}, m₁ = m₂ →
        ∀ (s₁ : @StarMul H m₁.toMul) (s₂ : @StarMul H m₂.toMul),
        (∀ x : H, @Star.star H s₁.toStar x = @Star.star H s₂.toStar x) →
        HEq s₁ s₂ := by
      rintro m₁ _ rfl s₁ s₂ hst
      exact heq_of_eq (StarMul.ext hst)
    refine Sigma.ext hm (hsm hm _ _ fun _ ↦ rfl)
  · rw [Semiheap.biunitEquivStarMonoid_symm_apply, Heap.pointedEquivGroup_symm_apply]
    have hs : @Semiheap.ofStarMul H g.toSemigroup (@groupStarMul H g) =
        (@Heap.ofGroup H g).toSemiheap :=
      (@heapOfGroup_eq_ofStarMul H g (@groupStarMul H g) (groupStarMul_star H)).symm
    have hsub : ∀ {s₁ s₂ : Semiheap H}, s₁ = s₂ →
        ∀ (h₁ : @Semiheap.IsBiunit H s₁.toTernar g.one)
          (h₂ : @Semiheap.IsBiunit H s₂.toTernar g.one),
        HEq (⟨g.one, h₁⟩ : { x // @Semiheap.IsBiunit H s₁.toTernar x })
          (⟨g.one, h₂⟩ : { x // @Semiheap.IsBiunit H s₂.toTernar x }) := by
      rintro s₁ _ rfl h₁ h₂
      rfl
    exact Sigma.ext hs (hsub hs _ _)

/-- Whenever every element of a star monoid `(H, m, sm)` satisfies
`e * star e = 1 ∧ star e * e = 1`, `(m, sm)` equals `(g.toMonoid, groupStarMul)` for
`g := starMonoid_groupOfAllBiunit H hbi`, and `(Semiheap.biunitEquivStarMonoid H).symm ⟨m, sm⟩`
factors through `(Heap.pointedEquivGroup H).symm g`. -/
theorem heap_biunitEquivStarMonoid_symm_ofAllBiunit (H : Type*) [Monoid H] [StarMul H]
    (hbi : ∀ e : H, e * star e = 1 ∧ star e * e = 1) :
    let g := starMonoid_groupOfAllBiunit H hbi
    (⟨‹Monoid H›, ‹StarMul H›⟩ : (m : Monoid H) × @StarMul H m.toMul) =
      ⟨g.toMonoid, @groupStarMul H g⟩ ∧
    (Semiheap.biunitEquivStarMonoid H).symm ⟨‹Monoid H›, ‹StarMul H›⟩ =
      ⟨((Heap.pointedEquivGroup H).symm g).1.toSemiheap,
        ⟨((Heap.pointedEquivGroup H).symm g).2,
          @Heap.isBiunit H ((Heap.pointedEquivGroup H).symm g).1
            ((Heap.pointedEquivGroup H).symm g).2⟩⟩ := by
  intro g
  have hpair : (⟨‹Monoid H›, ‹StarMul H›⟩ : (m : Monoid H) × @StarMul H m.toMul) =
      ⟨g.toMonoid, @groupStarMul H g⟩ := by
    have hm : ‹Monoid H› = g.toMonoid :=
      Monoid.ext (funext fun x ↦ funext fun y ↦ (starMonoid_groupOfAllBiunit_mul hbi x y).symm)
    have hsm : ∀ {m₁ m₂ : Monoid H}, m₁ = m₂ →
        ∀ (s₁ : @StarMul H m₁.toMul) (s₂ : @StarMul H m₂.toMul),
        (∀ x : H, @Star.star H s₁.toStar x = @Star.star H s₂.toStar x) →
        HEq s₁ s₂ := by
      rintro m₁ _ rfl s₁ s₂ hst
      exact heq_of_eq (StarMul.ext hst)
    refine Sigma.ext hm (hsm hm _ _ fun x ↦ ?_)
    rw [@groupStarMul_star H g]
  refine ⟨hpair, ?_⟩
  rw [hpair]
  exact (heap_biunitEquivStarMonoid_compat H).2 g

end Papers.arxiv_2209_07203

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iosif Petrakis, Max Zeuner, "Pre-measure
   spaces and pre-integration spaces in predicative Bishop-Cheng measure theory",
   arXiv:2207.08684v4, https://arxiv.org/abs/2207.08684, DOI:
   https://doi.org/10.46298/lmcs-20(4:2)2024. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08684.SubsetFamily

/-!
# Families of Partial Functions and Families of Complemented Subsets

This module formalizes Section 5 of Petrakis and Zeuner, *Pre-measure spaces and
pre-integration spaces in predicative Bishop-Cheng measure theory*: set-indexed families and
sets of partial functions (`PartialFunFamily`, `IsPartialFunSet`, `reindexedSet`), and
set-indexed families and sets of complemented subsets (`ComplementedFamily`,
`IsComplementedSet`, `reindexedSet`, `detachableComplementedFamily`, `charFunFamily`).

## Main declarations

- `Papers.arxiv_2207_08684.BishopMeasure.PartialFunFamily`,
  `Papers.arxiv_2207_08684.BishopMeasure.PartialFunFamily.Hom`,
  `Papers.arxiv_2207_08684.BishopMeasure.PartialFunFamily.Equiv`,
  `Papers.arxiv_2207_08684.BishopMeasure.PartialFunFamily.IsStronglyExtensional`,
  `Papers.arxiv_2207_08684.BishopMeasure.PartialFunFamily.IsPartialFunSet`,
  `Papers.arxiv_2207_08684.BishopMeasure.partialFunIndexSetoid`,
  `Papers.arxiv_2207_08684.BishopMeasure.PartialFunFamily.reindexedSet`
- `Papers.arxiv_2207_08684.BishopMeasure.ComplementedFamily`,
  `Papers.arxiv_2207_08684.BishopMeasure.ComplementedFamily.Hom`,
  `Papers.arxiv_2207_08684.BishopMeasure.ComplementedFamily.Equiv`,
  `Papers.arxiv_2207_08684.BishopMeasure.ComplementedFamily.IsComplementedSet`,
  `Papers.arxiv_2207_08684.BishopMeasure.complIndexSetoid`,
  `Papers.arxiv_2207_08684.BishopMeasure.ComplementedFamily.reindexedSet`,
  `Papers.arxiv_2207_08684.BishopMeasure.detachableComplementedFamily`,
  `Papers.arxiv_2207_08684.BishopMeasure.ComplementedFamily.or`,
  `Papers.arxiv_2207_08684.BishopMeasure.ComplementedFamily.and`,
  `Papers.arxiv_2207_08684.BishopMeasure.ComplementedFamily.neg`,
  `Papers.arxiv_2207_08684.BishopMeasure.ComplementedFamily.diff`,
  `Papers.arxiv_2207_08684.BishopMeasure.ComplementedFamily.charFunFamily`

## Source correspondence

`PetrakisZeuner.tex` (Section 5, lines 1698–1823):
- Definition 5.1 (lines 1720–1756): `PartialFunFamily`, `PartialFunFamily.Hom`,
  `PartialFunFamily.Equiv`, `PartialFunFamily.IsStronglyExtensional`.
- Definition 5.2 (lines 1762–1781): `PartialFunFamily.IsPartialFunSet`,
  `partialFunIndexSetoid`, `PartialFunFamily.reindexedSet`.
- Definition 5.3 (lines 1784–1823): `ComplementedFamily`, `ComplementedFamily.Hom`,
  `ComplementedFamily.Equiv`, `ComplementedFamily.IsComplementedSet`, `complIndexSetoid`,
  `ComplementedFamily.reindexedSet`, `detachableComplementedFamily`,
  `ComplementedFamily.or`, `ComplementedFamily.and`, `ComplementedFamily.neg`,
  `ComplementedFamily.diff`, `ComplementedFamily.charFunFamily`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_08684.BishopMeasure

open scoped Papers.arxiv_2207_08684.BishopMeasure

universe uᵢ u v v₁ v₂ v₃ w

/-! ### 6. Families and Sets of Partial Functions -/

/-- An `I`-indexed family of partial functions from `X` to `Y`, consisting of a domain family
`domFamily : SubsetFamily I X` together with compatible functions
`apply i : (domFamily.subset i).Carrier → Y`. -/
structure PartialFunFamily.{uᵢ₀, u₀, v₀, w₀} (I : Type uᵢ₀) (X : Type u₀) (Y : Type w₀)
    [Setoid I] [Setoid X] [Setoid Y] where
  /-- The `I`-family of domain subsets in `X`. -/
  domFamily : SubsetFamily.{uᵢ₀, u₀, v₀} I X
  /-- The underlying function on the `i`-th domain carrier. -/
  apply : ∀ i : I, (domFamily.subset i).Carrier → Y
  /-- Preservation of equivalence on each domain carrier. -/
  apply_map_equiv : ∀ (i : I) {a b : (domFamily.subset i).Carrier}, a ≈ b → apply i a ≈ apply i b
  /-- Compatibility of `apply` with the transport embeddings of `domFamily`. -/
  apply_trans : ∀ {i j : I} (h : i ≈ j) (a : (domFamily.subset i).Carrier),
    apply j (domFamily.trans h a) ≈ apply i a

namespace PartialFunFamily

section Basic
variable {I : Type uᵢ} {X : Type u} {Y : Type w} [Setoid I] [Setoid X] [Setoid Y]

/-- The partial function `f_i = (λ₀(i), E_i, f_i)` at index `i : I`. -/
@[expose] def partialFun (F : PartialFunFamily.{uᵢ, u, v, w} I X Y) (i : I) :
    PartialFun.{u, v, w} X Y where
  dom := F.domFamily.subset i
  toFun := F.apply i
  map_equiv h := F.apply_map_equiv i h

/-- Domain of `F.partialFun i`. -/
@[simp] lemma partialFun_dom (F : PartialFunFamily.{uᵢ, u, v, w} I X Y) (i : I) :
    (F.partialFun i).dom = F.domFamily.subset i := rfl

/-- Evaluation of `(F.partialFun i).toFun`. -/
@[simp, grind =] lemma partialFun_toFun (F : PartialFunFamily.{uᵢ, u, v, w} I X Y) (i : I)
    (a : (F.domFamily.subset i).Carrier) : (F.partialFun i).toFun a = F.apply i a := rfl

/-- Equivalent indices yield equivalent partial functions in a `PartialFunFamily`. -/
theorem partialFun_equiv_of_equiv (F : PartialFunFamily.{uᵢ, u, v, w} I X Y) {i j : I}
    (h : i ≈ j) : PartialFun.Equiv (F.partialFun i) (F.partialFun j) :=
  ⟨⟨⟨F.domFamily.trans h, fun a ↦ F.apply_trans h a⟩⟩,
   ⟨⟨F.domFamily.trans (Setoid.symm h), fun b ↦ F.apply_trans (Setoid.symm h) b⟩⟩⟩

end Basic

/-- A morphism `F ⟹ G` between `I`-families of partial functions from `X` to `Y`. -/
@[ext]
structure Hom {I : Type uᵢ} {X : Type u} {Y : Type w} [Setoid I] [Setoid X] [Setoid Y]
    (F : PartialFunFamily.{uᵢ, u, v₁, w} I X Y)
    (G : PartialFunFamily.{uᵢ, u, v₂, w} I X Y) where
  /-- Componentwise domain embedding `F.domFamily.subset i ⊆ G.domFamily.subset i`. -/
  app : ∀ i : I, SubsetEmbedding (F.domFamily.subset i) (G.domFamily.subset i)
  /-- Agreement of partial function values along `app i`. -/
  comm_apply : ∀ (i : I) (a : (F.domFamily.subset i).Carrier), G.apply i (app i a) ≈ F.apply i a

namespace Hom
variable {I : Type uᵢ} {X : Type u} {Y : Type w} [Setoid I] [Setoid X] [Setoid Y]
  {F : PartialFunFamily.{uᵢ, u, v₁, w} I X Y}
  {G : PartialFunFamily.{uᵢ, u, v₂, w} I X Y}
  {H : PartialFunFamily.{uᵢ, u, v₃, w} I X Y}

/-- Identity morphism on a `PartialFunFamily`. -/
@[expose] protected def id (F : PartialFunFamily.{uᵢ, u, v, w} I X Y) : F.Hom F where
  app i := SubsetEmbedding.id (F.domFamily.subset i)
  comm_apply _ a := Setoid.refl (F.apply _ a)

/-- Componentwise evaluation of `PartialFunFamily.Hom.id`. -/
@[simp, grind =] lemma id_app (F : PartialFunFamily.{uᵢ, u, v, w} I X Y) (i : I) :
    (Hom.id F).app i = SubsetEmbedding.id (F.domFamily.subset i) := rfl

/-- Composition of morphisms of partial function families. -/
@[expose] protected def comp (Ξ : G.Hom H) (Ψ : F.Hom G) : F.Hom H where
  app i := (Ξ.app i).comp (Ψ.app i)
  comm_apply i a := Setoid.trans (Ξ.comm_apply i (Ψ.app i a)) (Ψ.comm_apply i a)

/-- Componentwise evaluation of `PartialFunFamily.Hom.comp`. -/
@[simp, grind =] lemma comp_app (Ξ : G.Hom H) (Ψ : F.Hom G) (i : I) :
    (Ξ.comp Ψ).app i = (Ξ.app i).comp (Ψ.app i) := rfl

/-- Forgetful morphism on the underlying domain subset families. -/
@[expose] def toSubsetFamilyHom (Ψ : F.Hom G) : F.domFamily.Hom G.domFamily := ⟨Ψ.app⟩

/-- Componentwise subfunction witness `F.partialFun i ≤ G.partialFun i`. -/
@[expose] def toPartialFunLE (Ψ : F.Hom G) (i : I) :
    PartialFunLE (F.partialFun i) (G.partialFun i) :=
  ⟨Ψ.app i, Ψ.comm_apply i⟩

/-- Pointwise equivalence of morphisms of partial function families. -/
@[expose] protected def Equiv (Ψ Φ : F.Hom G) : Prop :=
  ∀ (i : I) (a : (F.domFamily.subset i).Carrier), Ψ.app i a ≈ Φ.app i a

/-- Unfolding lemma for `PartialFunFamily.Hom.Equiv`. -/
lemma equiv_def (Ψ Φ : F.Hom G) :
    Hom.Equiv Ψ Φ ↔ ∀ (i : I) (a : (F.domFamily.subset i).Carrier), Ψ.app i a ≈ Φ.app i a :=
  Iff.rfl

/-- Reflexivity of `PartialFunFamily.Hom.Equiv`. -/
lemma equiv_refl (Ψ : F.Hom G) : Hom.Equiv Ψ Ψ := fun _ a ↦ Setoid.refl (Ψ.app _ a)

/-- Symmetry of `PartialFunFamily.Hom.Equiv`. -/
lemma equiv_symm {Ψ Φ : F.Hom G} (h : Hom.Equiv Ψ Φ) : Hom.Equiv Φ Ψ :=
  fun i a ↦ Setoid.symm (h i a)

/-- Transitivity of `PartialFunFamily.Hom.Equiv`. -/
lemma equiv_trans {Ψ Φ Θ : F.Hom G} (h₁ : Hom.Equiv Ψ Φ) (h₂ : Hom.Equiv Φ Θ) :
    Hom.Equiv Ψ Θ := fun i a ↦ Setoid.trans (h₁ i a) (h₂ i a)

/-- Setoid structure on `F.Hom G`. -/
instance instSetoidHom : Setoid (F.Hom G) where
  r := Hom.Equiv
  iseqv := ⟨equiv_refl, equiv_symm, equiv_trans⟩

/-- Equivalence on `PartialFunFamily.Hom` coincides with `Hom.Equiv`. -/
@[grind =] lemma setoid_equiv_iff (Ψ Φ : F.Hom G) : (Ψ ≈ Φ) ↔ Hom.Equiv Ψ Φ := Iff.rfl

/-- Any two morphisms `F.Hom G` are pointwise equivalent. -/
lemma equiv_all (Ψ Φ : F.Hom G) : Hom.Equiv Ψ Φ :=
  fun i a ↦ subsetEmbedding_unique (Ψ.app i) (Φ.app i) a

/-- Any morphism of partial function families automatically commutes with domain transport. -/
lemma natural (Ψ : F.Hom G) {i j : I} (h : i ≈ j) (a : (F.domFamily.subset i).Carrier) :
    Ψ.app j (F.domFamily.trans h a) ≈ G.domFamily.trans h (Ψ.app i a) :=
  Ψ.toSubsetFamilyHom.natural h a

end Hom

section FamilyEquiv
variable {I : Type uᵢ} {X : Type u} {Y : Type w} [Setoid I] [Setoid X] [Setoid Y]
  {F : PartialFunFamily.{uᵢ, u, v₁, w} I X Y}
  {G : PartialFunFamily.{uᵢ, u, v₂, w} I X Y}
  {H : PartialFunFamily.{uᵢ, u, v₃, w} I X Y}

/-- Equivalence `F =_{Fam(I, X, Y)} G` of `I`-families of partial functions. -/
@[expose] protected def Equiv (F : PartialFunFamily.{uᵢ, u, v₁, w} I X Y)
    (G : PartialFunFamily.{uᵢ, u, v₂, w} I X Y) : Prop :=
  ∃ (Ψ : F.Hom G) (Ξ : G.Hom F),
    Hom.Equiv (Ψ.comp Ξ) (Hom.id G) ∧ Hom.Equiv (Ξ.comp Ψ) (Hom.id F)

/-- Unfolding lemma for `PartialFunFamily.Equiv`. -/
lemma equiv_def :
    PartialFunFamily.Equiv F G ↔
      ∃ (Ψ : F.Hom G) (Ξ : G.Hom F),
        Hom.Equiv (Ψ.comp Ξ) (Hom.id G) ∧ Hom.Equiv (Ξ.comp Ψ) (Hom.id F) := Iff.rfl

/-- Two partial function families are equivalent iff their components are equivalent at every
index `i : I`. -/
lemma equiv_iff_forall_partialFun_equiv :
    PartialFunFamily.Equiv F G ↔ ∀ i : I, PartialFun.Equiv (F.partialFun i) (G.partialFun i) := by
  constructor
  · rintro ⟨Ψ, Ξ, _⟩ i; exact ⟨⟨Ψ.toPartialFunLE i⟩, ⟨Ξ.toPartialFunLE i⟩⟩
  · intro h; classical
    refine ⟨⟨fun i ↦ (Classical.choice (h i).1).emb, fun i ↦ (Classical.choice (h i).1).comm⟩,
      ⟨fun i ↦ (Classical.choice (h i).2).emb, fun i ↦ (Classical.choice (h i).2).comm⟩,
      Hom.equiv_all _ _, Hom.equiv_all _ _⟩

/-- Reflexivity of `PartialFunFamily.Equiv`. -/
lemma equiv_refl (F : PartialFunFamily.{uᵢ, u, v₁, w} I X Y) : PartialFunFamily.Equiv F F :=
  ⟨Hom.id F, Hom.id F, Hom.equiv_refl _, Hom.equiv_refl _⟩

/-- Symmetry of `PartialFunFamily.Equiv`. -/
lemma equiv_symm (h : PartialFunFamily.Equiv F G) : PartialFunFamily.Equiv G F :=
  let ⟨Ψ, Ξ, h₁, h₂⟩ := h; ⟨Ξ, Ψ, h₂, h₁⟩

/-- Transitivity of `PartialFunFamily.Equiv`. -/
lemma equiv_trans (h₁ : PartialFunFamily.Equiv F G) (h₂ : PartialFunFamily.Equiv G H) :
    PartialFunFamily.Equiv F H :=
  equiv_iff_forall_partialFun_equiv.mpr fun i ↦
    PartialFun.equiv_trans (equiv_iff_forall_partialFun_equiv.mp h₁ i)
      (equiv_iff_forall_partialFun_equiv.mp h₂ i)

/-- Setoid instance on `PartialFunFamily.{uᵢ, u, v, w} I X Y`. -/
instance instSetoidPartialFunFamily : Setoid (PartialFunFamily.{uᵢ, u, v, w} I X Y) where
  r := PartialFunFamily.Equiv
  iseqv := ⟨equiv_refl, equiv_symm, equiv_trans⟩

/-- Equivalence on `PartialFunFamily` coincides with `PartialFunFamily.Equiv`. -/
@[grind =] lemma setoid_equiv_iff (F₁ F₂ : PartialFunFamily.{uᵢ, u, v, w} I X Y) :
    (F₁ ≈ F₂) ↔ PartialFunFamily.Equiv F₁ F₂ := Iff.rfl

end FamilyEquiv

section StrongExtensionality

/-- A family of partial functions is strongly extensional when every component `F.partialFun i`
is strongly extensional. -/
class IsStronglyExtensional {I : Type uᵢ} {X : Type u} {Y : Type w}
    [Setoid I] [Setoid X] [Setoid Y] [Inequality X] [Inequality Y]
    (F : PartialFunFamily.{uᵢ, u, v, w} I X Y) : Prop where
  /-- Strong extensionality of each component partial function `F.partialFun i`. -/
  se' : ∀ i : I, (F.partialFun i).IsStronglyExtensional

/-- Unfolding lemma for `PartialFunFamily.IsStronglyExtensional`. -/
lemma isStronglyExtensional_iff {I : Type uᵢ} {X : Type u} {Y : Type w}
    [Setoid I] [Setoid X] [Setoid Y] [Inequality X] [Inequality Y]
    (F : PartialFunFamily.{uᵢ, u, v, w} I X Y) :
    F.IsStronglyExtensional ↔ ∀ i : I, (F.partialFun i).IsStronglyExtensional :=
  ⟨fun h ↦ h.se', fun h ↦ ⟨h⟩⟩

/-- Extract the `i`-th component of a strongly extensional `PartialFunFamily` as a
`StronglyExtPartialFun`. -/
@[expose] def toSEPartialFun {I : Type uᵢ} {X : Type u} {Y : Type w}
    [Setoid I] [Setoid X] [Setoid Y] [Inequality X] [Inequality Y]
    (F : PartialFunFamily.{uᵢ, u, v, w} I X Y) [F.IsStronglyExtensional] (i : I) :
    StronglyExtPartialFun.{u, v, w} X Y :=
  ⟨F.partialFun i, IsStronglyExtensional.se' i⟩

/-- Underlying partial function of `F.toSEPartialFun i`. -/
@[simp] lemma toSEPartialFun_val {I : Type uᵢ} {X : Type u} {Y : Type w}
    [Setoid I] [Setoid X] [Setoid Y] [Inequality X] [Inequality Y]
    (F : PartialFunFamily.{uᵢ, u, v, w} I X Y) [F.IsStronglyExtensional] (i : I) :
    (F.toSEPartialFun i).1 = F.partialFun i := rfl

/-- The constant `I`-indexed family of partial functions with value `f`. -/
@[expose] def constPartialFunFamily (I : Type uᵢ) {X : Type u} {Y : Type w}
    [Setoid I] [Setoid X] [Setoid Y] (f : PartialFun.{u, v, w} X Y) :
    PartialFunFamily.{uᵢ, u, v, w} I X Y where
  domFamily := SubsetFamily.constFamily I X f.dom
  apply _ a := f.toFun a
  apply_map_equiv _ {_ _} h := f.map_equiv h
  apply_trans _ _ := Setoid.refl _

/-- Domain family of `constPartialFunFamily I f`. -/
@[simp] lemma constPartialFunFamily_domFamily (I : Type uᵢ) {X : Type u} {Y : Type w}
    [Setoid I] [Setoid X] [Setoid Y] (f : PartialFun.{u, v, w} X Y) :
    (constPartialFunFamily I f).domFamily = SubsetFamily.constFamily I X f.dom := rfl

/-- Component evaluation of `constPartialFunFamily I f`. -/
@[simp] lemma constPartialFunFamily_partialFun (I : Type uᵢ) {X : Type u} {Y : Type w}
    [Setoid I] [Setoid X] [Setoid Y] (f : PartialFun.{u, v, w} X Y) (i : I) :
    (constPartialFunFamily I f).partialFun i = f := rfl

/-- If `f` is strongly extensional, then `constPartialFunFamily I f` is strongly extensional. -/
lemma constPartialFunFamily_isStronglyExtensional (I : Type uᵢ) {X : Type u} {Y : Type w}
    [Setoid I] [Setoid X] [Setoid Y] [Inequality X] [Inequality Y]
    {f : PartialFun.{u, v, w} X Y} (hf : f.IsStronglyExtensional) :
    (constPartialFunFamily I f).IsStronglyExtensional :=
  ⟨fun _ ↦ hf⟩

end StrongExtensionality

/-- A `PartialFunFamily` is a *set* of partial functions when `PartialFun.Equiv` on components
implies index equivalence `i ≈ j`. -/
class IsPartialFunSet {I : Type uᵢ} {X : Type u} {Y : Type w}
    [Setoid I] [Setoid X] [Setoid Y] (F : PartialFunFamily.{uᵢ, u, v, w} I X Y) : Prop where
  /-- Injectivity of `i ↦ F.partialFun i` up to `PartialFun.Equiv` and `≈`. -/
  inj_equiv : ∀ {i j : I}, PartialFun.Equiv (F.partialFun i) (F.partialFun j) → i ≈ j

/-- Unfolding characterization of `PartialFunFamily.IsPartialFunSet`. -/
lemma isPartialFunSet_iff {I : Type uᵢ} {X : Type u} {Y : Type w}
    [Setoid I] [Setoid X] [Setoid Y] (F : PartialFunFamily.{uᵢ, u, v, w} I X Y) :
    F.IsPartialFunSet ↔
      ∀ {i j : I}, PartialFun.Equiv (F.partialFun i) (F.partialFun j) → i ≈ j :=
  ⟨fun h ↦ h.inj_equiv, fun h ↦ ⟨h⟩⟩

end PartialFunFamily

/-- The reindexed setoid on `I` identifying indices whose partial functions in `F` are
equivalent. -/
@[expose, instance_reducible]
def partialFunIndexSetoid {I : Type uᵢ} {X : Type u} {Y : Type w}
    [Setoid I] [Setoid X] [Setoid Y]
    (F : PartialFunFamily.{uᵢ, u, v, w} I X Y) : Setoid I where
  r i j := PartialFun.Equiv (F.partialFun i) (F.partialFun j)
  iseqv := ⟨fun i ↦ PartialFun.equiv_refl (F.partialFun i), fun h ↦ PartialFun.equiv_symm h,
    fun h₁ h₂ ↦ PartialFun.equiv_trans h₁ h₂⟩

/-- Characterization of equivalence in `partialFunIndexSetoid F`. -/
lemma partialFunIndexSetoid_r {I : Type uᵢ} {X : Type u} {Y : Type w}
    [Setoid I] [Setoid X] [Setoid Y] (F : PartialFunFamily.{uᵢ, u, v, w} I X Y) (i j : I) :
    (partialFunIndexSetoid F).r i j ↔ PartialFun.Equiv (F.partialFun i) (F.partialFun j) :=
  Iff.rfl

/-- For a strongly extensional family, equivalence in `partialFunIndexSetoid F` agrees with
equivalence of strongly extensional partial functions. -/
lemma partialFunIndexSetoid_r_iff_se {I : Type uᵢ} {X : Type u} {Y : Type w}
    [Setoid I] [Setoid X] [Setoid Y] [Inequality X] [Inequality Y]
    (F : PartialFunFamily.{uᵢ, u, v, w} I X Y) [F.IsStronglyExtensional] (i j : I) :
    (partialFunIndexSetoid F).r i j ↔ F.toSEPartialFun i ≈ F.toSEPartialFun j :=
  (StronglyExtPartialFun.equiv_iff (F.toSEPartialFun i) (F.toSEPartialFun j)).symm

namespace PartialFunFamily

/-- Reindex a `PartialFunFamily` over `partialFunIndexSetoid F` using unique choice, turning
any partial function family into a set of partial functions. -/
@[expose] noncomputable def reindexedSet {I : Type uᵢ} {X : Type u} {Y : Type w}
    [Setoid I] [Setoid X] [Setoid Y] (F : PartialFunFamily.{uᵢ, u, v, w} I X Y) :
    @PartialFunFamily I X Y (partialFunIndexSetoid F) _ _ :=
  @PartialFunFamily.mk I X Y (partialFunIndexSetoid F) _ _
    (@SubsetFamily.mk I X (partialFunIndexSetoid F) _
      F.domFamily.subset
      (fun h ↦ by classical exact (Classical.choice ((partialFunIndexSetoid_r F _ _).mp h).1).emb)
      (fun _ a ↦ subsetEmbedding_unique _ (SubsetEmbedding.id _) a))
    F.apply
    F.apply_map_equiv
    (fun h a ↦ by
      classical exact (Classical.choice ((partialFunIndexSetoid_r F _ _).mp h).1).comm a)

/-- Component evaluation of `PartialFunFamily.reindexedSet`. -/
@[simp] lemma reindexedSet_partialFun {I : Type uᵢ} {X : Type u} {Y : Type w}
    [Setoid I] [Setoid X] [Setoid Y] (F : PartialFunFamily.{uᵢ, u, v, w} I X Y) (i : I) :
    (@PartialFunFamily.partialFun I X Y (partialFunIndexSetoid F) _ _ F.reindexedSet i) =
      F.partialFun i := rfl

/-- The reindexed family `F.reindexedSet` is a set of partial functions. -/
theorem reindexedSet_isPartialFunSet {I : Type uᵢ} {X : Type u} {Y : Type w}
    [Setoid I] [Setoid X] [Setoid Y] (F : PartialFunFamily.{uᵢ, u, v, w} I X Y) :
    @PartialFunFamily.IsPartialFunSet I X Y (partialFunIndexSetoid F) _ _ F.reindexedSet :=
  @PartialFunFamily.IsPartialFunSet.mk I X Y (partialFunIndexSetoid F) _ _ _ fun {_ _} h ↦ h

/-- Reindexing preserves strong extensionality of a partial function family. -/
lemma reindexedSet_isStronglyExtensional {I : Type uᵢ} {X : Type u} {Y : Type w}
    [Setoid I] [Setoid X] [Setoid Y] [Inequality X] [Inequality Y]
    (F : PartialFunFamily.{uᵢ, u, v, w} I X Y) [F.IsStronglyExtensional] :
    @PartialFunFamily.IsStronglyExtensional I X Y (partialFunIndexSetoid F) _ _ _ _
      F.reindexedSet :=
  @PartialFunFamily.IsStronglyExtensional.mk I X Y (partialFunIndexSetoid F) _ _ _ _ _
    fun i ↦ by rw [reindexedSet_partialFun]; exact IsStronglyExtensional.se' i

end PartialFunFamily

/-! ### 7. Families and Sets of Complemented Subsets -/

/-- An `I`-indexed family of complemented subsets of `(X, =_X, ≠_X)`, consisting of positive and
negative `SubsetFamily` components that are pointwise positively disjoint. -/
structure ComplementedFamily.{uᵢ₀, u₀, v₀} (I : Type uᵢ₀) (X : Type u₀)
    [Setoid I] [Setoid X] [Inequality X] where
  /-- The `I`-family of positive parts. -/
  posFamily : SubsetFamily.{uᵢ₀, u₀, v₀} I X
  /-- The `I`-family of negative parts. -/
  negFamily : SubsetFamily.{uᵢ₀, u₀, v₀} I X
  /-- Pointwise positive disjointness of `posFamily.subset i` and `negFamily.subset i`. -/
  apart' : ∀ i : I, Apart (posFamily.subset i) (negFamily.subset i)

namespace ComplementedFamily

section Basic
variable {I : Type uᵢ} {X : Type u} [Setoid I] [Setoid X] [Inequality X]

/-- The complemented subset `λ₀(i) = (λ₀¹(i), λ₀⁰(i))` at index `i : I`. -/
@[expose] def complSubset (C : ComplementedFamily.{uᵢ, u, v} I X) (i : I) :
    ComplementedSubset.{u, v} X :=
  ⟨C.posFamily.subset i, C.negFamily.subset i, C.apart' i⟩

/-- Positive part of `C.complSubset i`. -/
@[simp] lemma complSubset_pos (C : ComplementedFamily.{uᵢ, u, v} I X) (i : I) :
    (C.complSubset i).pos = C.posFamily.subset i := rfl

/-- Negative part of `C.complSubset i`. -/
@[simp] lemma complSubset_neg (C : ComplementedFamily.{uᵢ, u, v} I X) (i : I) :
    (C.complSubset i).neg = C.negFamily.subset i := rfl

/-- Equivalent indices yield equivalent complemented subsets in a `ComplementedFamily`. -/
theorem complSubset_equiv_of_equiv (C : ComplementedFamily.{uᵢ, u, v} I X) {i j : I}
    (h : i ≈ j) : (C.complSubset i).Equiv (C.complSubset j) :=
  ComplementedSubset.equiv_iff_subsetEquiv.mpr
    ⟨C.posFamily.elem_equiv_of_equiv h, C.negFamily.elem_equiv_of_equiv h⟩

end Basic

/-- A morphism `C ⟹ D` between `I`-families of complemented subsets of `X` is a pair of
morphisms on the positive and negative subset families. -/
@[ext]
structure Hom {I : Type uᵢ} {X : Type u} [Setoid I] [Setoid X] [Inequality X]
    (C : ComplementedFamily.{uᵢ, u, v₁} I X)
    (D : ComplementedFamily.{uᵢ, u, v₂} I X) where
  /-- Morphism on the positive subset families. -/
  posHom : C.posFamily.Hom D.posFamily
  /-- Morphism on the negative subset families. -/
  negHom : C.negFamily.Hom D.negFamily

namespace Hom
variable {I : Type uᵢ} {X : Type u} [Setoid I] [Setoid X] [Inequality X]
  {C : ComplementedFamily.{uᵢ, u, v₁} I X}
  {D : ComplementedFamily.{uᵢ, u, v₂} I X}
  {E : ComplementedFamily.{uᵢ, u, v₃} I X}

/-- Identity morphism on a `ComplementedFamily`. -/
@[expose] protected def id (C : ComplementedFamily.{uᵢ, u, v} I X) : C.Hom C :=
  ⟨SubsetFamily.Hom.id C.posFamily, SubsetFamily.Hom.id C.negFamily⟩

/-- Composition of morphisms of complemented subset families. -/
@[expose] protected def comp (Ξ : D.Hom E) (Ψ : C.Hom D) : C.Hom E :=
  ⟨Ξ.posHom.comp Ψ.posHom, Ξ.negHom.comp Ψ.negHom⟩

/-- Pointwise equivalence of morphisms of complemented subset families. -/
@[expose] protected def Equiv (Ψ Φ : C.Hom D) : Prop :=
  SubsetFamily.Hom.Equiv Ψ.posHom Φ.posHom ∧ SubsetFamily.Hom.Equiv Ψ.negHom Φ.negHom

/-- Unfolding lemma for `ComplementedFamily.Hom.Equiv`. -/
lemma equiv_def (Ψ Φ : C.Hom D) :
    Hom.Equiv Ψ Φ ↔
      SubsetFamily.Hom.Equiv Ψ.posHom Φ.posHom ∧ SubsetFamily.Hom.Equiv Ψ.negHom Φ.negHom :=
  Iff.rfl

/-- Reflexivity of `ComplementedFamily.Hom.Equiv`. -/
lemma equiv_refl (Ψ : C.Hom D) : Hom.Equiv Ψ Ψ :=
  ⟨SubsetFamily.Hom.equiv_refl _, SubsetFamily.Hom.equiv_refl _⟩

/-- Symmetry of `ComplementedFamily.Hom.Equiv`. -/
lemma equiv_symm {Ψ Φ : C.Hom D} (h : Hom.Equiv Ψ Φ) : Hom.Equiv Φ Ψ :=
  ⟨SubsetFamily.Hom.equiv_symm h.1, SubsetFamily.Hom.equiv_symm h.2⟩

/-- Transitivity of `ComplementedFamily.Hom.Equiv`. -/
lemma equiv_trans {Ψ Φ Θ : C.Hom D} (h₁ : Hom.Equiv Ψ Φ) (h₂ : Hom.Equiv Φ Θ) :
    Hom.Equiv Ψ Θ :=
  ⟨SubsetFamily.Hom.equiv_trans h₁.1 h₂.1, SubsetFamily.Hom.equiv_trans h₁.2 h₂.2⟩

/-- Setoid structure on `C.Hom D`. -/
instance instSetoidHom : Setoid (C.Hom D) where
  r := Hom.Equiv
  iseqv := ⟨equiv_refl, equiv_symm, equiv_trans⟩

/-- Equivalence on `ComplementedFamily.Hom` coincides with `Hom.Equiv`. -/
@[grind =] lemma setoid_equiv_iff (Ψ Φ : C.Hom D) : (Ψ ≈ Φ) ↔ Hom.Equiv Ψ Φ := Iff.rfl

/-- Any two morphisms `C.Hom D` are pointwise equivalent. -/
lemma equiv_all (Ψ Φ : C.Hom D) : Hom.Equiv Ψ Φ :=
  ⟨SubsetFamily.Hom.equiv_all _ _, SubsetFamily.Hom.equiv_all _ _⟩

end Hom

section FamilyEquiv
variable {I : Type uᵢ} {X : Type u} [Setoid I] [Setoid X] [Inequality X]
  {C : ComplementedFamily.{uᵢ, u, v₁} I X}
  {D : ComplementedFamily.{uᵢ, u, v₂} I X}
  {E : ComplementedFamily.{uᵢ, u, v₃} I X}

/-- Equivalence `C =_{Fam(I, B X)} D` of `I`-families of complemented subsets of `X`. -/
@[expose] protected def Equiv (C : ComplementedFamily.{uᵢ, u, v₁} I X)
    (D : ComplementedFamily.{uᵢ, u, v₂} I X) : Prop :=
  ∃ (Ψ : C.Hom D) (Ξ : D.Hom C),
    Hom.Equiv (Ψ.comp Ξ) (Hom.id D) ∧ Hom.Equiv (Ξ.comp Ψ) (Hom.id C)

/-- Unfolding lemma for `ComplementedFamily.Equiv`. -/
lemma equiv_def :
    ComplementedFamily.Equiv C D ↔
      ∃ (Ψ : C.Hom D) (Ξ : D.Hom C),
        Hom.Equiv (Ψ.comp Ξ) (Hom.id D) ∧ Hom.Equiv (Ξ.comp Ψ) (Hom.id C) := Iff.rfl

/-- Two complemented subset families are equivalent iff their components are equivalent at every
index `i : I`. -/
lemma equiv_iff_forall_complSubset_equiv :
    ComplementedFamily.Equiv C D ↔ ∀ i : I, (C.complSubset i).Equiv (D.complSubset i) := by
  constructor
  · rintro ⟨Ψ, Ξ, _⟩ i
    exact ComplementedSubset.equiv_iff_subsetEquiv.mpr
      ⟨⟨⟨Ψ.posHom.app i⟩, ⟨Ξ.posHom.app i⟩⟩, ⟨⟨Ψ.negHom.app i⟩, ⟨Ξ.negHom.app i⟩⟩⟩
  · intro h; classical
    have hpos : ∀ i : I, SubsetEquiv (C.posFamily.subset i) (D.posFamily.subset i) :=
      fun i ↦ (ComplementedSubset.equiv_iff_subsetEquiv.mp (h i)).1
    have hneg : ∀ i : I, SubsetEquiv (C.negFamily.subset i) (D.negFamily.subset i) :=
      fun i ↦ (ComplementedSubset.equiv_iff_subsetEquiv.mp (h i)).2
    refine ⟨⟨⟨fun i ↦ Classical.choice (hpos i).1⟩, ⟨fun i ↦ Classical.choice (hneg i).1⟩⟩,
      ⟨⟨fun i ↦ Classical.choice (hpos i).2⟩, ⟨fun i ↦ Classical.choice (hneg i).2⟩⟩,
      Hom.equiv_all _ _, Hom.equiv_all _ _⟩

/-- Reflexivity of `ComplementedFamily.Equiv`. -/
lemma equiv_refl (C : ComplementedFamily.{uᵢ, u, v₁} I X) : ComplementedFamily.Equiv C C :=
  ⟨Hom.id C, Hom.id C, Hom.equiv_refl _, Hom.equiv_refl _⟩

/-- Symmetry of `ComplementedFamily.Equiv`. -/
lemma equiv_symm (h : ComplementedFamily.Equiv C D) : ComplementedFamily.Equiv D C :=
  let ⟨Ψ, Ξ, h₁, h₂⟩ := h; ⟨Ξ, Ψ, h₂, h₁⟩

/-- Transitivity of `ComplementedFamily.Equiv`. -/
lemma equiv_trans (h₁ : ComplementedFamily.Equiv C D) (h₂ : ComplementedFamily.Equiv D E) :
    ComplementedFamily.Equiv C E :=
  equiv_iff_forall_complSubset_equiv.mpr fun i ↦
    ComplementedSubset.equiv_trans (equiv_iff_forall_complSubset_equiv.mp h₁ i)
      (equiv_iff_forall_complSubset_equiv.mp h₂ i)

/-- Setoid instance on `ComplementedFamily.{uᵢ, u, v} I X`. -/
instance instSetoidComplementedFamily : Setoid (ComplementedFamily.{uᵢ, u, v} I X) where
  r := ComplementedFamily.Equiv
  iseqv := ⟨equiv_refl, equiv_symm, equiv_trans⟩

/-- Equivalence on `ComplementedFamily` coincides with `ComplementedFamily.Equiv`. -/
@[grind =] lemma setoid_equiv_iff (C₁ C₂ : ComplementedFamily.{uᵢ, u, v} I X) :
    (C₁ ≈ C₂) ↔ ComplementedFamily.Equiv C₁ C₂ := Iff.rfl

end FamilyEquiv

/-- A `ComplementedFamily` is a *set* of complemented subsets when `ComplementedSubset.Equiv`
on components implies index equivalence `i ≈ j`. -/
class IsComplementedSet {I : Type uᵢ} {X : Type u} [Setoid I] [Setoid X] [Inequality X]
    (C : ComplementedFamily.{uᵢ, u, v} I X) : Prop where
  /-- Injectivity of `i ↦ C.complSubset i` up to `ComplementedSubset.Equiv` and `≈`. -/
  inj_equiv : ∀ {i j : I}, (C.complSubset i).Equiv (C.complSubset j) → i ≈ j

/-- Unfolding characterization of `ComplementedFamily.IsComplementedSet`. -/
lemma isComplementedSet_iff {I : Type uᵢ} {X : Type u} [Setoid I] [Setoid X]
    [Inequality X] (C : ComplementedFamily.{uᵢ, u, v} I X) :
    C.IsComplementedSet ↔
      ∀ {i j : I}, (C.complSubset i).Equiv (C.complSubset j) → i ≈ j :=
  ⟨fun h ↦ h.inj_equiv, fun h ↦ ⟨h⟩⟩

end ComplementedFamily

/-- The reindexed setoid on `I` identifying indices whose complemented subsets in `C` are
equivalent. -/
@[expose, instance_reducible]
def complIndexSetoid {I : Type uᵢ} {X : Type u} [Setoid I] [Setoid X] [Inequality X]
    (C : ComplementedFamily.{uᵢ, u, v} I X) : Setoid I where
  r i j := (C.complSubset i).Equiv (C.complSubset j)
  iseqv := ⟨fun i ↦ ComplementedSubset.equiv_refl (C.complSubset i),
    fun h ↦ ComplementedSubset.equiv_symm h, fun h₁ h₂ ↦ ComplementedSubset.equiv_trans h₁ h₂⟩

/-- Characterization of equivalence in `complIndexSetoid C`. -/
lemma complIndexSetoid_r {I : Type uᵢ} {X : Type u} [Setoid I] [Setoid X]
    [Inequality X] (C : ComplementedFamily.{uᵢ, u, v} I X) (i j : I) :
    (complIndexSetoid C).r i j ↔ (C.complSubset i).Equiv (C.complSubset j) := Iff.rfl

namespace ComplementedFamily

/-- Reindex a `ComplementedFamily` over `complIndexSetoid C` using unique choice, turning any
complemented subset family into a set of complemented subsets. -/
@[expose]
noncomputable def reindexedSet {I : Type uᵢ} {X : Type u} [Setoid I] [Setoid X] [Inequality X]
    (C : ComplementedFamily.{uᵢ, u, v} I X) :
    @ComplementedFamily I X (complIndexSetoid C) _ _ :=
  @ComplementedFamily.mk I X (complIndexSetoid C) _ _
    (@SubsetFamily.mk I X (complIndexSetoid C) _
      C.posFamily.subset
      (fun {i j} h ↦ by
        classical
        exact Classical.choice
          (ComplementedSubset.equiv_iff_subsetEquiv.mp ((complIndexSetoid_r C _ _).mp h)).1.1)
      (fun _ a ↦ subsetEmbedding_unique _ (SubsetEmbedding.id _) a))
    (@SubsetFamily.mk I X (complIndexSetoid C) _
      C.negFamily.subset
      (fun {i j} h ↦ by
        classical
        exact Classical.choice
          (ComplementedSubset.equiv_iff_subsetEquiv.mp ((complIndexSetoid_r C _ _).mp h)).2.1)
      (fun _ b ↦ subsetEmbedding_unique _ (SubsetEmbedding.id _) b))
    C.apart'

/-- Component evaluation of `ComplementedFamily.reindexedSet`. -/
@[simp] lemma reindexedSet_complSubset {I : Type uᵢ} {X : Type u} [Setoid I] [Setoid X]
    [Inequality X] (C : ComplementedFamily.{uᵢ, u, v} I X) (i : I) :
    (@ComplementedFamily.complSubset I X (complIndexSetoid C) _ _ C.reindexedSet i) =
      C.complSubset i := rfl

/-- The reindexed family `C.reindexedSet` is a set of complemented subsets. -/
theorem reindexedSet_isComplementedSet {I : Type uᵢ} {X : Type u} [Setoid I] [Setoid X]
    [Inequality X] (C : ComplementedFamily.{uᵢ, u, v} I X) :
    @ComplementedFamily.IsComplementedSet I X (complIndexSetoid C) _ _ C.reindexedSet :=
  @ComplementedFamily.IsComplementedSet.mk I X (complIndexSetoid C) _ _ _ fun {_ _} h ↦ h

end ComplementedFamily

/-- The `SetoidHom X Bool`-indexed family `f ↦ (δ₀¹(f), δ₀⁰(f))` of complemented detachable
subsets of `X`. -/
@[expose] def detachableComplementedFamily (X : Type u) [Setoid X] :
    @ComplementedFamily (SetoidHom X Bool) X (eqSetoid (SetoidHom X Bool)) _
      (detachableInequality X) :=
  @ComplementedFamily.mk (SetoidHom X Bool) X (eqSetoid (SetoidHom X Bool)) _
    (detachableInequality X)
    (detachablePosFamily X)
    (detachableNegFamily X)
    delta0_apart

/-- Component evaluation of `detachableComplementedFamily X`. -/
@[simp] lemma detachableComplementedFamily_complSubset (X : Type u) [Setoid X]
    (f : SetoidHom X Bool) :
    (@ComplementedFamily.complSubset (SetoidHom X Bool) X (eqSetoid _) _
      (detachableInequality X) (detachableComplementedFamily X) f) = detachableSubset f := rfl

/-- `detachableComplementedFamily X` is a set of complemented subsets of `X`. -/
theorem detachableComplementedFamily_isComplementedSet (X : Type u) [Setoid X] :
    @ComplementedFamily.IsComplementedSet (SetoidHom X Bool) X (eqSetoid _) _
      (detachableInequality X) (detachableComplementedFamily X) := by
  refine @ComplementedFamily.IsComplementedSet.mk (SetoidHom X Bool) X (eqSetoid _) _
    (detachableInequality X) _ fun {f g} h ↦ ?_
  have hpos :
      SubsetEquiv
        (@SubsetFamily.subset _ _ (eqSetoid _) _ (detachablePosFamily X) f)
        (@SubsetFamily.subset _ _ (eqSetoid _) _ (detachablePosFamily X) g) :=
    ((@ComplementedSubset.equiv_iff_subsetEquiv X _ (detachableInequality X) _ _).mp h).1
  exact @SubsetFamily.IsSubsetSet.inj_equiv _ _ (eqSetoid _) _
    (detachablePosFamily X) (detachablePosFamily_isSubsetSet X) _ _ hpos

namespace ComplementedFamily

section Operations
variable {I : Type uᵢ} {X : Type u} [Setoid I] [Setoid X] [Inequality X]

/-- Pointwise disjunction `C ∨ D` of two `I`-families of complemented subsets. -/
@[expose] def or (C : ComplementedFamily.{uᵢ, u, v₁} I X)
    (D : ComplementedFamily.{uᵢ, u, v₂} I X) : ComplementedFamily.{uᵢ, u, max v₁ v₂} I X where
  posFamily := ((C.posFamily.inter D.posFamily).union (C.posFamily.inter D.negFamily)).union
    (C.negFamily.inter D.posFamily)
  negFamily := C.negFamily.inter D.negFamily
  apart' i := (cOr (C.complSubset i) (D.complSubset i)).apart

/-- Pointwise conjunction `C ∧ D` of two `I`-families of complemented subsets. -/
@[expose] def and (C : ComplementedFamily.{uᵢ, u, v₁} I X)
    (D : ComplementedFamily.{uᵢ, u, v₂} I X) : ComplementedFamily.{uᵢ, u, max v₁ v₂} I X where
  posFamily := C.posFamily.inter D.posFamily
  negFamily := ((C.posFamily.inter D.negFamily).union (C.negFamily.inter D.posFamily)).union
    (C.negFamily.inter D.negFamily)
  apart' i := (cAnd (C.complSubset i) (D.complSubset i)).apart

/-- Pointwise complement `-C` of an `I`-family of complemented subsets. -/
@[expose] def neg (C : ComplementedFamily.{uᵢ, u, v} I X) : ComplementedFamily.{uᵢ, u, v} I X where
  posFamily := C.negFamily
  negFamily := C.posFamily
  apart' i := apart_symm (C.apart' i)

/-- Pointwise difference `C - D = C ∧ (-D)` of two `I`-families of complemented subsets. -/
@[expose] def diff (C : ComplementedFamily.{uᵢ, u, v₁} I X)
    (D : ComplementedFamily.{uᵢ, u, v₂} I X) : ComplementedFamily.{uᵢ, u, max v₁ v₂} I X :=
  C.and D.neg

/-- Component evaluation of `ComplementedFamily.or`. -/
@[simp] lemma or_complSubset (C : ComplementedFamily.{uᵢ, u, v₁} I X)
    (D : ComplementedFamily.{uᵢ, u, v₂} I X) (i : I) :
    (C.or D).complSubset i = cOr (C.complSubset i) (D.complSubset i) := rfl

/-- Component evaluation of `ComplementedFamily.and`. -/
@[simp] lemma and_complSubset (C : ComplementedFamily.{uᵢ, u, v₁} I X)
    (D : ComplementedFamily.{uᵢ, u, v₂} I X) (i : I) :
    (C.and D).complSubset i = cAnd (C.complSubset i) (D.complSubset i) := rfl

/-- Component evaluation of `ComplementedFamily.neg`. -/
@[simp] lemma neg_complSubset (C : ComplementedFamily.{uᵢ, u, v} I X) (i : I) :
    C.neg.complSubset i = cNeg (C.complSubset i) := rfl

/-- Component evaluation of `ComplementedFamily.diff`. -/
@[simp] lemma diff_complSubset (C : ComplementedFamily.{uᵢ, u, v₁} I X)
    (D : ComplementedFamily.{uᵢ, u, v₂} I X) (i : I) :
    (C.diff D).complSubset i = cDiff (C.complSubset i) (D.complSubset i) := rfl

/-- `ComplementedFamily.or` respects `ComplementedFamily.Equiv`. -/
lemma or_congr {C₁ : ComplementedFamily.{uᵢ, u, v₁} I X}
    {C₂ : ComplementedFamily.{uᵢ, u, v₂} I X}
    {D₁ : ComplementedFamily.{uᵢ, u, v₃} I X}
    {D₂ : ComplementedFamily.{uᵢ, u, v} I X}
    (hC : ComplementedFamily.Equiv C₁ C₂) (hD : ComplementedFamily.Equiv D₁ D₂) :
    ComplementedFamily.Equiv (C₁.or D₁) (C₂.or D₂) :=
  equiv_iff_forall_complSubset_equiv.mpr fun i ↦
    cOr_congr (equiv_iff_forall_complSubset_equiv.mp hC i)
      (equiv_iff_forall_complSubset_equiv.mp hD i)

/-- `ComplementedFamily.and` respects `ComplementedFamily.Equiv`. -/
lemma and_congr {C₁ : ComplementedFamily.{uᵢ, u, v₁} I X}
    {C₂ : ComplementedFamily.{uᵢ, u, v₂} I X}
    {D₁ : ComplementedFamily.{uᵢ, u, v₃} I X}
    {D₂ : ComplementedFamily.{uᵢ, u, v} I X}
    (hC : ComplementedFamily.Equiv C₁ C₂) (hD : ComplementedFamily.Equiv D₁ D₂) :
    ComplementedFamily.Equiv (C₁.and D₁) (C₂.and D₂) :=
  equiv_iff_forall_complSubset_equiv.mpr fun i ↦
    cAnd_congr (equiv_iff_forall_complSubset_equiv.mp hC i)
      (equiv_iff_forall_complSubset_equiv.mp hD i)

/-- `ComplementedFamily.neg` respects `ComplementedFamily.Equiv`. -/
lemma neg_congr {C₁ : ComplementedFamily.{uᵢ, u, v₁} I X}
    {C₂ : ComplementedFamily.{uᵢ, u, v₂} I X}
    (hC : ComplementedFamily.Equiv C₁ C₂) :
    ComplementedFamily.Equiv C₁.neg C₂.neg :=
  equiv_iff_forall_complSubset_equiv.mpr fun i ↦
    cNeg_congr (equiv_iff_forall_complSubset_equiv.mp hC i)

/-- `ComplementedFamily.diff` respects `ComplementedFamily.Equiv`. -/
lemma diff_congr {C₁ : ComplementedFamily.{uᵢ, u, v₁} I X}
    {C₂ : ComplementedFamily.{uᵢ, u, v₂} I X}
    {D₁ : ComplementedFamily.{uᵢ, u, v₃} I X}
    {D₂ : ComplementedFamily.{uᵢ, u, v} I X}
    (hC : ComplementedFamily.Equiv C₁ C₂) (hD : ComplementedFamily.Equiv D₁ D₂) :
    ComplementedFamily.Equiv (C₁.diff D₁) (C₂.diff D₂) :=
  and_congr hC (neg_congr hD)

/-- The `I`-family of characteristic partial functions `i ↦ χ(C.complSubset i)` associated to
a `ComplementedFamily`. -/
@[expose] def charFunFamily (C : ComplementedFamily.{uᵢ, u, v} I X) :
    PartialFunFamily.{uᵢ, u, v, 0} I X Bool where
  domFamily := C.posFamily.union C.negFamily
  apply i z := (charFunPartial (C.complSubset i)).toFun z
  apply_map_equiv i {_ _} h := (charFunPartial (C.complSubset i)).map_equiv h
  apply_trans {_ _} _ z := by
    cases z with
    | inl _ => exact Setoid.refl true
    | inr _ => exact Setoid.refl false

/-- Component evaluation of `C.charFunFamily`. -/
@[simp] lemma charFunFamily_partialFun (C : ComplementedFamily.{uᵢ, u, v} I X) (i : I) :
    C.charFunFamily.partialFun i = charFunPartial (C.complSubset i) := rfl

/-- The characteristic partial function family of any `ComplementedFamily` is strongly
extensional. -/
instance instIsStronglyExtensionalCharFunFamily (C : ComplementedFamily.{uᵢ, u, v} I X) :
    C.charFunFamily.IsStronglyExtensional :=
  ⟨fun i ↦ by rw [charFunFamily_partialFun]; exact charFun_isStronglyExtensional (C.complSubset i)⟩

/-- Each component `C.charFunFamily.toSEPartialFun i` agrees with `charFun (C.complSubset i)`. -/
@[simp] lemma charFunFamily_toSEPartialFun (C : ComplementedFamily.{uᵢ, u, v} I X) (i : I) :
    C.charFunFamily.toSEPartialFun i = charFun (C.complSubset i) := rfl

/-- `ComplementedFamily.charFunFamily` preserves equivalence of families. -/
theorem charFunFamily_congr {C : ComplementedFamily.{uᵢ, u, v₁} I X}
    {D : ComplementedFamily.{uᵢ, u, v₂} I X} (h : ComplementedFamily.Equiv C D) :
    PartialFunFamily.Equiv C.charFunFamily D.charFunFamily :=
  PartialFunFamily.equiv_iff_forall_partialFun_equiv.mpr fun i ↦ by
    simpa only [charFunFamily_partialFun, charFun_val] using
      charFun_congr (equiv_iff_forall_complSubset_equiv.mp h i)

end Operations

end ComplementedFamily

end Papers.arxiv_2207_08684.BishopMeasure

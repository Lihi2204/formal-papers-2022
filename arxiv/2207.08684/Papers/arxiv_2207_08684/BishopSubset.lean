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

public import Mathlib.Basic.Rel
public import Mathlib.Order.Setoid.Basic

/-!
# Bishop Sets with Inequality, Subsets, and Partial Functions

This module develops the predicative Bishop Set Theory (BST) foundations for sets with
inequalities, discreteness, tightness, setoid homomorphisms, universe-polymorphic Bishop
subsets, subset embeddings, partial functions, and strongly extensional partial functions
from Section 3 of Petrakis and Zeuner, *Pre-measure spaces and pre-integration spaces in
predicative Bishop-Cheng measure theory*.

## Main declarations

- `Papers.arxiv_2207_08684.BishopMeasure.Inequality`,
  `Papers.arxiv_2207_08684.BishopMeasure.Neq` (`≢`),
  `Papers.arxiv_2207_08684.BishopMeasure.IsDiscrete`,
  `Papers.arxiv_2207_08684.BishopMeasure.IsTight`,
  `Papers.arxiv_2207_08684.BishopMeasure.eqSetoid`,
  `Papers.arxiv_2207_08684.BishopMeasure.neInequality`,
  `Papers.arxiv_2207_08684.BishopMeasure.SetoidHom`
- `Papers.arxiv_2207_08684.BishopMeasure.BishopSubset`,
  `Papers.arxiv_2207_08684.BishopMeasure.SubsetEmbedding`,
  `Papers.arxiv_2207_08684.BishopMeasure.SubsetLE`,
  `Papers.arxiv_2207_08684.BishopMeasure.SubsetEquiv`,
  `Papers.arxiv_2207_08684.BishopMeasure.BishopSubset.inter`,
  `Papers.arxiv_2207_08684.BishopMeasure.BishopSubset.union`
- `Papers.arxiv_2207_08684.BishopMeasure.PartialFun`,
  `Papers.arxiv_2207_08684.BishopMeasure.PartialFunLE`,
  `Papers.arxiv_2207_08684.BishopMeasure.PartialFun.LE`,
  `Papers.arxiv_2207_08684.BishopMeasure.PartialFun.Equiv`,
  `Papers.arxiv_2207_08684.BishopMeasure.StronglyExtPartialFun`

## Source correspondence

`PetrakisZeuner.tex` (Section 3, lines 1118–1164, 1208–1215):
- Preliminaries on subsets (lines 1118–1123): `BishopSubset`, `SubsetEmbedding`, `inter`, `union`.
- Definition 3.1 (lines 1128–1164): `PartialFun`, `PartialFun.IsTotal`, `PartialFunLE`,
  `PartialFun.LE`, `PartialFun.Equiv`, `StronglyExtPartialFun`.
- Lines 1208–1215: `subsetEmbedding_isStronglyExtensional`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_08684.BishopMeasure

universe u v v₁ v₂ v₃ w

/-! ### 1. Sets with Inequality, Discreteness, Tightness, and Setoid Homomorphisms -/

/-- An inequality relation on a setoid `X`, packaged as a `SetRel X X` that is symmetric,
incompatible with `≈`, and respects `≈` in both arguments. -/
class Inequality (X : Type u) [Setoid X] where
  /-- The underlying binary relation of the inequality. -/
  rel : SetRel X X
  /-- Symmetry of the inequality relation. -/
  symm' : ∀ {x y : X}, (x, y) ∈ rel → (y, x) ∈ rel
  /-- Equivalent elements cannot be related by the inequality. -/
  not_of_equiv' : ∀ {x y : X}, x ≈ y → (x, y) ∉ rel
  /-- The inequality respects `≈` in both coordinates. -/
  respects' : ∀ {x x' y y' : X}, x ≈ x' → y ≈ y' → (x, y) ∈ rel → (x', y') ∈ rel

/-- The inequality relation `x ≢ y` induced by `[Inequality X]`. -/
@[expose] def Neq {X : Type u} [Setoid X] [Inequality X] (x y : X) : Prop := (x, y) ∈ Inequality.rel

/-- Notation `x ≢ y` for the Bishop setoid inequality `Neq x y`. -/
scoped infix:50 " ≢ " => Neq

/-- A setoid with inequality is *discrete* if `x ≈ y ∨ x ≢ y` holds for all `x, y`. -/
class IsDiscrete (X : Type u) [Setoid X] [Inequality X] : Prop where
  /-- Decidability dichotomy between `≈` and `≢`. -/
  discrete' : ∀ x y : X, x ≈ y ∨ x ≢ y

/-- A setoid with inequality is *tight* if `¬ (x ≢ y)` implies `x ≈ y`. -/
class IsTight (X : Type u) [Setoid X] [Inequality X] : Prop where
  /-- Tightness: `¬ (x ≢ y)` implies `x ≈ y`. -/
  tight' : ∀ x y : X, ¬ (x ≢ y) → x ≈ y

section NeqLemmas
variable {X : Type u} [Setoid X] [Inequality X]

/-- Definitional unfolding of `Neq`. -/
@[grind =] lemma neq_def (x y : X) : (x ≢ y) ↔ (x, y) ∈ Inequality.rel := Iff.rfl
/-- Symmetry of `≢`. -/
lemma neq_symm {x y : X} (h : x ≢ y) : y ≢ x := Inequality.symm' h
/-- Equivalent elements do not satisfy `≢`. -/
lemma not_neq_of_equiv {x y : X} (h : x ≈ y) : ¬ (x ≢ y) := Inequality.not_of_equiv' h
/-- The inequality `≢` respects `≈` in both arguments. -/
lemma neq_respects {x x' y y' : X} (hx : x ≈ x') (hy : y ≈ y') (h : x ≢ y) : x' ≢ y' :=
  Inequality.respects' hx hy h
/-- Irreflexivity of `≢`. -/
lemma neq_irrefl (x : X) : ¬ (x ≢ x) := not_neq_of_equiv (Setoid.refl x)
/-- Distinct elements under `≢` are not equivalent under `≈`. -/
lemma not_equiv_of_neq {x y : X} (h : x ≢ y) : ¬ (x ≈ y) := fun he ↦ not_neq_of_equiv he h
/-- Unfolding lemma for `IsDiscrete`. -/
lemma isDiscrete_iff : IsDiscrete X ↔ ∀ x y : X, x ≈ y ∨ x ≢ y := ⟨fun h ↦ h.discrete', fun h ↦ ⟨h⟩⟩
/-- In a discrete setoid with inequality, `x ≈ y ∨ x ≢ y` holds for all `x, y`. -/
lemma equiv_or_neq [IsDiscrete X] (x y : X) : x ≈ y ∨ x ≢ y := IsDiscrete.discrete' x y
/-- Unfolding lemma for `IsTight`. -/
lemma isTight_iff : IsTight X ↔ ∀ x y : X, ¬ (x ≢ y) → x ≈ y := ⟨fun h ↦ h.tight', fun h ↦ ⟨h⟩⟩
/-- In a tight setoid with inequality, `¬ (x ≢ y)` implies `x ≈ y`. -/
lemma equiv_of_not_neq [IsTight X] {x y : X} (h : ¬ (x ≢ y)) : x ≈ y := IsTight.tight' x y h
/-- Every discrete setoid with inequality is tight. -/
lemma isTight_of_isDiscrete [IsDiscrete X] : IsTight X :=
  ⟨fun x y h ↦ (equiv_or_neq x y).elim id fun hne ↦ False.elim (h hne)⟩

end NeqLemmas

/-- The equality setoid on an arbitrary type `α`. -/
@[expose, instance_reducible] def eqSetoid (α : Type u) : Setoid α := ⟨(· = ·), eq_equivalence⟩

/-- Characterization of equivalence in `eqSetoid α`. -/
@[grind =] lemma eqSetoid_r {α : Type u} (x y : α) : (eqSetoid α).r x y ↔ x = y := Iff.rfl

/-- The standard inequality `x ≠ y` on `(α, eqSetoid α)`. -/
@[expose, instance_reducible] def neInequality (α : Type u) : @Inequality α (eqSetoid α) :=
  @Inequality.mk α (eqSetoid α) { p : α × α | p.1 ≠ p.2 }
    (fun h ↦ h.symm) (fun h hne ↦ hne h) (fun hx hy h ↦ hx ▸ hy ▸ h)

/-- Characterization of `Neq` for `neInequality α`. -/
lemma neInequality_neq_iff {α : Type u} (x y : α) :
    @Neq α (eqSetoid α) (neInequality α) x y ↔ x ≠ y := Iff.rfl

/-- Classical discreteness of `(α, eqSetoid α, neInequality α)`. -/
lemma isDiscrete_neInequality (α : Type u) : @IsDiscrete α (eqSetoid α) (neInequality α) := by
  classical exact @IsDiscrete.mk α (eqSetoid α) (neInequality α) fun x y ↦ eq_or_ne x y

/-- Tightness of `(α, eqSetoid α, neInequality α)`. -/
lemma isTight_neInequality (α : Type u) : @IsTight α (eqSetoid α) (neInequality α) :=
  @IsTight.mk α (eqSetoid α) (neInequality α) fun _ _ h ↦ not_ne_iff.mp h

/-- Scoped equality setoid instance on `Bool`. -/
scoped instance instSetoidBool : Setoid Bool := eqSetoid Bool
/-- Scoped inequality instance on `Bool`. -/
scoped instance instInequalityBool : Inequality Bool := neInequality Bool
/-- Scoped discreteness instance on `Bool`. -/
scoped instance instIsDiscreteBool : IsDiscrete Bool where
  discrete' a b := by
    cases a <;> cases b
    · exact Or.inl rfl
    · exact Or.inr Bool.noConfusion
    · exact Or.inr Bool.noConfusion
    · exact Or.inl rfl
/-- Scoped tightness instance on `Bool`. -/
scoped instance instIsTightBool : IsTight Bool := isTight_of_isDiscrete
/-- Equivalence on `Bool` coincides with propositional equality. -/
@[grind =] lemma equiv_bool_iff (a b : Bool) : (a ≈ b) ↔ a = b := Iff.rfl
/-- Inequality `≢` on `Bool` coincides with `≠`. -/
@[simp, grind =] lemma neq_bool_iff (a b : Bool) : (a ≢ b) ↔ a ≠ b := Iff.rfl

/-- A setoid homomorphism (Bishop function) between setoids `X` and `Y`. -/
structure SetoidHom (X : Type u) (Y : Type w) [Setoid X] [Setoid Y] where
  /-- The underlying function on carriers. -/
  toFun : X → Y
  /-- Preservation of the setoid equivalence relations. -/
  map_equiv : ∀ {x y : X}, x ≈ y → toFun x ≈ toFun y

namespace SetoidHom

/-- The identity setoid homomorphism on `X`. -/
@[expose] protected def id (X : Type u) [Setoid X] : SetoidHom X X := ⟨fun x ↦ x, fun h ↦ h⟩

section Basic
variable {X : Type u} {Y : Type v} {Z : Type w} [Setoid X] [Setoid Y] [Setoid Z]

/-- Coercion of a `SetoidHom` to its underlying function. -/
instance instFunLike : FunLike (SetoidHom X Y) X Y where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Extensionality for `SetoidHom` via underlying function values. -/
@[ext] lemma ext {f g : SetoidHom X Y} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h
/-- Simplification of a coerced `SetoidHom.mk`. -/
@[simp] lemma coe_mk (f : X → Y) (hf : ∀ {x y : X}, x ≈ y → f x ≈ f y) :
    ((SetoidHom.mk f hf : SetoidHom X Y) : X → Y) = f := rfl
/-- Evaluation of the identity setoid homomorphism. -/
@[simp, grind =] lemma id_apply (x : X) : SetoidHom.id X x = x := rfl
/-- Composition of two setoid homomorphisms. -/
@[expose] protected def comp (g : SetoidHom Y Z) (f : SetoidHom X Y) : SetoidHom X Z :=
  ⟨fun x ↦ g (f x), fun h ↦ g.map_equiv (f.map_equiv h)⟩
/-- Evaluation of a composite setoid homomorphism. -/
@[simp, grind =] lemma comp_apply (g : SetoidHom Y Z) (f : SetoidHom X Y) (x : X) :
    (g.comp f) x = g (f x) := rfl
/-- Right identity law for composition of setoid homomorphisms. -/
@[simp] lemma comp_id (f : SetoidHom X Y) : f.comp (SetoidHom.id X) = f := rfl
/-- Left identity law for composition of setoid homomorphisms. -/
@[simp] lemma id_comp (f : SetoidHom X Y) : (SetoidHom.id Y).comp f = f := rfl
/-- Associativity of composition of setoid homomorphisms. -/
lemma comp_assoc {W : Type*} [Setoid W]
    (h : SetoidHom Z W) (g : SetoidHom Y Z) (f : SetoidHom X Y) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

end Basic

/-- Strong extensionality of a setoid homomorphism: `f x ≢ f y` implies `x ≢ y`. -/
@[expose] def IsStronglyExtensional {X : Type u} {Y : Type w} [Setoid X] [Setoid Y]
    [Inequality X] [Inequality Y] (f : SetoidHom X Y) : Prop :=
  ∀ {x y : X}, f x ≢ f y → x ≢ y

/-- Characterization of `SetoidHom.IsStronglyExtensional`. -/
lemma isStronglyExtensional_iff {X : Type u} {Y : Type w} [Setoid X] [Setoid Y]
    [Inequality X] [Inequality Y] (f : SetoidHom X Y) :
    f.IsStronglyExtensional ↔ ∀ {x y : X}, f x ≢ f y → x ≢ y := Iff.rfl

/-- The identity homomorphism is strongly extensional. -/
lemma isStronglyExtensional_id (X : Type u) [Setoid X] [Inequality X] :
    (SetoidHom.id X).IsStronglyExtensional := fun h ↦ h

/-- Composition of strongly extensional homomorphisms is strongly extensional. -/
lemma isStronglyExtensional_comp {X : Type u} {Y : Type v} {Z : Type w}
    [Setoid X] [Setoid Y] [Setoid Z] [Inequality X] [Inequality Y] [Inequality Z]
    {g : SetoidHom Y Z} {f : SetoidHom X Y}
    (hg : g.IsStronglyExtensional) (hf : f.IsStronglyExtensional) :
    (g.comp f).IsStronglyExtensional := fun h ↦ hf (hg h)

end SetoidHom

/-! ### 2. Bishop Subsets and Embeddings -/

/-- A Bishop subset `(A, =_A, i_A)` of a setoid `X`: a carrier setoid together with an
embedding `toFun : Carrier → X` that preserves and reflects equivalence. -/
structure BishopSubset.{u₀, v₀} (X : Type u₀) [Setoid X] where
  /-- The underlying carrier type of the subset. -/
  Carrier : Type v₀
  /-- The intrinsic equivalence relation on `Carrier`. -/
  setoid : Setoid Carrier
  /-- The embedding map from `Carrier` into `X`. -/
  toFun : Carrier → X
  /-- Preservation of equivalence along `toFun`. -/
  map_equiv : ∀ {a b : Carrier}, setoid.r a b → toFun a ≈ toFun b
  /-- Reflection of equivalence along `toFun` (embedding property). -/
  inj_of_equiv : ∀ {a b : Carrier}, toFun a ≈ toFun b → setoid.r a b

namespace BishopSubset

/-- Every `BishopSubset X` carrier carries its bundled `Setoid`. -/
instance instSetoidCarrier {X : Type u} [Setoid X] (A : BishopSubset.{u, v} X) :
    Setoid A.Carrier := A.setoid

/-- The canonical inequality on a `BishopSubset X` induced by an inequality on `X`. -/
@[expose, instance_reducible]
def canonicalInequality {X : Type u} [Setoid X] [Inequality X]
    (A : BishopSubset.{u, v} X) : Inequality A.Carrier where
  rel := { p : A.Carrier × A.Carrier | A.toFun p.1 ≢ A.toFun p.2 }
  symm' h := neq_symm h
  not_of_equiv' h hne := not_neq_of_equiv (A.map_equiv h) hne
  respects' hx hy h := neq_respects (A.map_equiv hx) (A.map_equiv hy) h

/-- Every `BishopSubset X` inherits the canonical inequality from `[Inequality X]`. -/
instance instInequalityCarrier {X : Type u} [Setoid X] [Inequality X]
    (A : BishopSubset.{u, v} X) : Inequality A.Carrier := A.canonicalInequality

/-- The full subset `(X, id)` of `X`. -/
@[expose] def univ (X : Type u) [Setoid X] : BishopSubset.{u, u} X :=
  ⟨X, inferInstance, fun x ↦ x, fun h ↦ h, fun h ↦ h⟩

/-- The empty subset of `X`. -/
@[expose] def empty (X : Type u) [Setoid X] : BishopSubset.{u, 0} X :=
  ⟨PEmpty, ⟨fun _ _ ↦ True, ⟨fun _ ↦ trivial, fun h ↦ h, fun h _ ↦ h⟩⟩,
    PEmpty.elim, fun {a} ↦ PEmpty.elim a, fun {a} ↦ PEmpty.elim a⟩

section Constructions
variable {X : Type u} [Setoid X]

/-- Characterization of equivalence on `A.Carrier` in terms of `X`. -/
@[grind =] lemma equiv_iff (A : BishopSubset.{u, v} X) (a b : A.Carrier) :
    (a ≈ b) ↔ A.toFun a ≈ A.toFun b := ⟨A.map_equiv, A.inj_of_equiv⟩
/-- Characterization of the canonical inequality on `A.Carrier`. -/
@[grind =] lemma neq_iff [Inequality X] (A : BishopSubset.{u, v} X) (a b : A.Carrier) :
    (a ≢ b) ↔ A.toFun a ≢ A.toFun b := Iff.rfl
/-- The embedding of a `BishopSubset` as a `SetoidHom`. -/
@[expose] def toSetoidHom (A : BishopSubset.{u, v} X) : SetoidHom A.Carrier X :=
  ⟨A.toFun, A.map_equiv⟩
/-- Evaluation of `BishopSubset.toSetoidHom`. -/
@[simp, grind =] lemma toSetoidHom_apply (A : BishopSubset.{u, v} X) (a : A.Carrier) :
    A.toSetoidHom a = A.toFun a := rfl
/-- Evaluation of `(BishopSubset.univ X).toFun`. -/
@[simp, grind =] lemma univ_toFun (x : X) : (BishopSubset.univ X).toFun x = x := rfl
/-- A subset of `X` defined by a predicate `P : X → Prop`. -/
@[expose] def ofPred (P : X → Prop) : BishopSubset.{u, u} X :=
  ⟨{ x : X // P x }, Setoid.comap Subtype.val inferInstance, fun x ↦ x.1, fun h ↦ h, fun h ↦ h⟩
/-- Evaluation of `(BishopSubset.ofPred P).toFun`. -/
@[simp, grind =] lemma ofPred_toFun (P : X → Prop)
    (x : (BishopSubset.ofPred P).Carrier) : (BishopSubset.ofPred P).toFun x = x.1 := rfl
/-- Setoid membership characterization for `BishopSubset.ofPred P` when `P` respects `≈`. -/
lemma exists_ofPred_equiv_iff {P : X → Prop} (hP : ∀ {x y : X}, x ≈ y → P x → P y) (x : X) :
    (∃ a : (BishopSubset.ofPred P).Carrier, (BishopSubset.ofPred P).toFun a ≈ x) ↔ P x :=
  ⟨fun ⟨a, ha⟩ ↦ hP ha (show { y : X // P y } from a).2,
   fun hx ↦ ⟨(⟨x, hx⟩ : { y : X // P y }), Setoid.refl x⟩⟩
/-- The intersection of two Bishop subsets `A` and `B` of `X`. -/
@[expose] def inter (A : BishopSubset.{u, v₁} X) (B : BishopSubset.{u, v₂} X) :
    BishopSubset.{u, max v₁ v₂} X :=
  ⟨{ p : A.Carrier × B.Carrier // A.toFun p.1 ≈ B.toFun p.2 },
    Setoid.comap (fun p ↦ A.toFun p.1.1) inferInstance, fun p ↦ A.toFun p.1.1,
    fun h ↦ h, fun h ↦ h⟩
/-- Evaluation of `(A.inter B).toFun`. -/
@[simp, grind =] lemma inter_toFun (A : BishopSubset.{u, v₁} X) (B : BishopSubset.{u, v₂} X)
    (p : (A.inter B).Carrier) : (A.inter B).toFun p = A.toFun p.1.1 := rfl
/-- The underlying map for `A.union B`. -/
@[expose] def unionToFun (A : BishopSubset.{u, v₁} X) (B : BishopSubset.{u, v₂} X) :
    A.Carrier ⊕ B.Carrier → X
  | Sum.inl a => A.toFun a
  | Sum.inr b => B.toFun b
/-- The union of two Bishop subsets `A` and `B` of `X`. -/
@[expose] def union (A : BishopSubset.{u, v₁} X) (B : BishopSubset.{u, v₂} X) :
    BishopSubset.{u, max v₁ v₂} X :=
  ⟨A.Carrier ⊕ B.Carrier, Setoid.comap (unionToFun A B) inferInstance,
    unionToFun A B, fun h ↦ h, fun h ↦ h⟩
/-- Evaluation of `(A.union B).toFun` on `Sum.inl`. -/
@[simp, grind =] lemma union_toFun_inl (A : BishopSubset.{u, v₁} X) (B : BishopSubset.{u, v₂} X)
    (a : A.Carrier) : (A.union B).toFun (Sum.inl a) = A.toFun a := rfl
/-- Evaluation of `(A.union B).toFun` on `Sum.inr`. -/
@[simp, grind =] lemma union_toFun_inr (A : BishopSubset.{u, v₁} X) (B : BishopSubset.{u, v₂} X)
    (b : B.Carrier) : (A.union B).toFun (Sum.inr b) = B.toFun b := rfl

end Constructions

end BishopSubset

/-- A witness of subset inclusion `A ⊆ B` for Bishop subsets of `X`. -/
structure SubsetEmbedding {X : Type u} [Setoid X]
    (A : BishopSubset.{u, v₁} X) (B : BishopSubset.{u, v₂} X) where
  /-- The underlying map from `A.Carrier` to `B.Carrier`. -/
  toFun : A.Carrier → B.Carrier
  /-- Triangle commutativity over `X`. -/
  comm : ∀ a : A.Carrier, B.toFun (toFun a) ≈ A.toFun a

namespace SubsetEmbedding

variable {X : Type u} [Setoid X]
  {A : BishopSubset.{u, v₁} X} {B : BishopSubset.{u, v₂} X} {C : BishopSubset.{u, v₃} X}

/-- Coercion of a `SubsetEmbedding` to its underlying carrier map. -/
instance instFunLike : FunLike (SubsetEmbedding A B) A.Carrier B.Carrier where
  coe e := e.toFun
  coe_injective e₁ e₂ h := by cases e₁; cases e₂; congr

/-- Extensionality for `SubsetEmbedding`. -/
@[ext] lemma ext {e₁ e₂ : SubsetEmbedding A B} (h : ∀ a, e₁ a = e₂ a) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h
/-- Simplification of a coerced `SubsetEmbedding.mk`. -/
@[simp] lemma coe_mk (f : A.Carrier → B.Carrier) (hf : ∀ a, B.toFun (f a) ≈ A.toFun a) :
    ((SubsetEmbedding.mk f hf : SubsetEmbedding A B) : A.Carrier → B.Carrier) = f := rfl
/-- Every `SubsetEmbedding` preserves setoid equivalence. -/
lemma map_equiv (e : SubsetEmbedding A B) {a₁ a₂ : A.Carrier} (h : a₁ ≈ a₂) : e a₁ ≈ e a₂ :=
  B.inj_of_equiv
    (Setoid.trans (e.comm a₁) (Setoid.trans (A.map_equiv h) (Setoid.symm (e.comm a₂))))
/-- Every `SubsetEmbedding` reflects setoid equivalence. -/
lemma inj_of_equiv (e : SubsetEmbedding A B) {a₁ a₂ : A.Carrier} (h : e a₁ ≈ e a₂) : a₁ ≈ a₂ :=
  A.inj_of_equiv
    (Setoid.trans (Setoid.symm (e.comm a₁)) (Setoid.trans (B.map_equiv h) (e.comm a₂)))
/-- View a `SubsetEmbedding` as a `SetoidHom`. -/
@[expose] def toSetoidHom (e : SubsetEmbedding A B) : SetoidHom A.Carrier B.Carrier :=
  ⟨e, fun h ↦ e.map_equiv h⟩
/-- Evaluation of `SubsetEmbedding.toSetoidHom`. -/
@[simp, grind =] lemma toSetoidHom_apply (e : SubsetEmbedding A B) (a : A.Carrier) :
    e.toSetoidHom a = e a := rfl
/-- A `SubsetEmbedding` is automatically strongly extensional. -/
lemma toSetoidHom_isStronglyExtensional [Inequality X] (e : SubsetEmbedding A B) :
    e.toSetoidHom.IsStronglyExtensional :=
  fun {a₁ a₂} h ↦
    (A.neq_iff a₁ a₂).mpr (neq_respects (e.comm a₁) (e.comm a₂) ((B.neq_iff (e a₁) (e a₂)).mp h))
/-- Identity subset embedding `A ⊆ A`. -/
@[expose] protected def id (A : BishopSubset.{u, v} X) : SubsetEmbedding A A :=
  ⟨fun a ↦ a, fun a ↦ Setoid.refl (A.toFun a)⟩
/-- Evaluation of the identity `SubsetEmbedding`. -/
@[simp, grind =] lemma id_apply (A : BishopSubset.{u, v} X) (a : A.Carrier) :
    SubsetEmbedding.id A a = a := rfl
/-- Composition of subset embeddings `A ⊆ B` and `B ⊆ C`. -/
@[expose] protected def comp (g : SubsetEmbedding B C) (f : SubsetEmbedding A B) :
    SubsetEmbedding A C :=
  ⟨fun a ↦ g (f a), fun a ↦ Setoid.trans (g.comm (f a)) (f.comm a)⟩
/-- Evaluation of a composite `SubsetEmbedding`. -/
@[simp, grind =] lemma comp_apply (g : SubsetEmbedding B C) (f : SubsetEmbedding A B)
    (a : A.Carrier) : (g.comp f) a = g (f a) := rfl

end SubsetEmbedding

/-- Every `SubsetEmbedding` is strongly extensional with respect to canonical inequalities. -/
lemma subsetEmbedding_isStronglyExtensional {X : Type u} [Setoid X] [Inequality X]
    {A : BishopSubset.{u, v₁} X} {B : BishopSubset.{u, v₂} X}
    (e : SubsetEmbedding A B) {a₁ a₂ : A.Carrier} (h : e a₁ ≢ e a₂) : a₁ ≢ a₂ :=
  e.toSetoidHom_isStronglyExtensional h

/-- Subset inclusion `A ⊆ B` as existence of a `SubsetEmbedding A B`. -/
@[expose] def SubsetLE {X : Type u} [Setoid X]
    (A : BishopSubset.{u, v₁} X) (B : BishopSubset.{u, v₂} X) : Prop :=
  Nonempty (SubsetEmbedding A B)

/-- Subset equality `A =_{P(X)} B` as mutual subset inclusion. -/
@[expose] def SubsetEquiv {X : Type u} [Setoid X]
    (A : BishopSubset.{u, v₁} X) (B : BishopSubset.{u, v₂} X) : Prop :=
  SubsetLE A B ∧ SubsetLE B A

section SubsetOrderLemmas
variable {X : Type u} [Setoid X]
  {A : BishopSubset.{u, v₁} X} {B : BishopSubset.{u, v₂} X} {C : BishopSubset.{u, v₃} X}

/-- Unfolding lemma for `SubsetLE`. -/
lemma subsetLE_def : SubsetLE A B ↔ Nonempty (SubsetEmbedding A B) := Iff.rfl
/-- Unfolding lemma for `SubsetEquiv`. -/
lemma subsetEquiv_def : SubsetEquiv A B ↔ SubsetLE A B ∧ SubsetLE B A := Iff.rfl

/-- Pointwise characterization of `SubsetLE A B`. -/
lemma subsetLE_iff_forall_exists :
    SubsetLE A B ↔ ∀ a : A.Carrier, ∃ b : B.Carrier, B.toFun b ≈ A.toFun a := by
  constructor
  · rintro ⟨e⟩ a; exact ⟨e a, e.comm a⟩
  · intro h; classical
    exact ⟨⟨fun a ↦ Classical.choose (h a), fun a ↦ Classical.choose_spec (h a)⟩⟩

/-- Pointwise membership characterization for `A.inter B`. -/
lemma exists_inter_equiv_iff (x : X) :
    (∃ p : (A.inter B).Carrier, (A.inter B).toFun p ≈ x) ↔
      (∃ a : A.Carrier, A.toFun a ≈ x) ∧ (∃ b : B.Carrier, B.toFun b ≈ x) := by
  constructor
  · rintro ⟨⟨⟨a, b⟩, hab⟩, hax⟩
    exact ⟨⟨a, hax⟩, ⟨b, Setoid.trans (Setoid.symm hab) hax⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩; exact ⟨⟨(a, b), Setoid.trans ha (Setoid.symm hb)⟩, ha⟩

/-- Pointwise membership characterization for `A.union B`. -/
lemma exists_union_equiv_iff (x : X) :
    (∃ z : (A.union B).Carrier, (A.union B).toFun z ≈ x) ↔
      (∃ a : A.Carrier, A.toFun a ≈ x) ∨ (∃ b : B.Carrier, B.toFun b ≈ x) := by
  constructor
  · rintro ⟨z, hz⟩; cases z with | inl a => exact Or.inl ⟨a, hz⟩ | inr b => exact Or.inr ⟨b, hz⟩
  · rintro (⟨a, ha⟩ | ⟨b, hb⟩)
    · exact ⟨Sum.inl a, ha⟩
    · exact ⟨Sum.inr b, hb⟩

/-- Reflexivity of `SubsetLE`. -/
lemma subsetLE_refl (A : BishopSubset.{u, v₁} X) : SubsetLE A A := ⟨SubsetEmbedding.id A⟩
/-- Transitivity of `SubsetLE`. -/
lemma subsetLE_trans (h₁ : SubsetLE A B) (h₂ : SubsetLE B C) : SubsetLE A C := by
  rcases h₁ with ⟨e₁⟩; rcases h₂ with ⟨e₂⟩; exact ⟨e₂.comp e₁⟩
/-- Reflexivity of `SubsetEquiv`. -/
lemma subsetEquiv_refl (A : BishopSubset.{u, v₁} X) : SubsetEquiv A A :=
  ⟨subsetLE_refl A, subsetLE_refl A⟩
/-- Symmetry of `SubsetEquiv`. -/
lemma subsetEquiv_symm (h : SubsetEquiv A B) : SubsetEquiv B A := ⟨h.2, h.1⟩
/-- Transitivity of `SubsetEquiv`. -/
lemma subsetEquiv_trans (h₁ : SubsetEquiv A B) (h₂ : SubsetEquiv B C) : SubsetEquiv A C :=
  ⟨subsetLE_trans h₁.1 h₂.1, subsetLE_trans h₂.2 h₁.2⟩

/-- Pointwise extensionality for `SubsetEquiv`. -/
lemma subsetEquiv_of_forall_iff
    (h : ∀ x : X, (∃ a : A.Carrier, A.toFun a ≈ x) ↔ (∃ b : B.Carrier, B.toFun b ≈ x)) :
    SubsetEquiv A B :=
  ⟨subsetLE_iff_forall_exists.mpr fun a ↦ (h (A.toFun a)).mp ⟨a, Setoid.refl _⟩,
   subsetLE_iff_forall_exists.mpr fun b ↦ (h (B.toFun b)).mpr ⟨b, Setoid.refl _⟩⟩

/-- Every subset is included in `BishopSubset.univ X`. -/
lemma subsetLE_univ (A : BishopSubset.{u, v₁} X) : SubsetLE A (BishopSubset.univ X) :=
  ⟨⟨A.toFun, fun a ↦ Setoid.refl (A.toFun a)⟩⟩
/-- `BishopSubset.empty X` is included in every subset. -/
lemma empty_subsetLE (A : BishopSubset.{u, v₁} X) : SubsetLE (BishopSubset.empty X) A :=
  ⟨⟨PEmpty.elim, fun a ↦ PEmpty.elim a⟩⟩
/-- Left projection inclusion `A.inter B ⊆ A`. -/
lemma inter_subsetLE_left : SubsetLE (A.inter B) A :=
  ⟨⟨fun p ↦ p.1.1, fun p ↦ Setoid.refl (A.toFun p.1.1)⟩⟩
/-- Right projection inclusion `A.inter B ⊆ B`. -/
lemma inter_subsetLE_right : SubsetLE (A.inter B) B :=
  ⟨⟨fun p ↦ p.1.2, fun p ↦ Setoid.symm p.2⟩⟩
/-- Universal property of intersection for `SubsetLE`. -/
lemma subsetLE_inter (hA : SubsetLE C A) (hB : SubsetLE C B) : SubsetLE C (A.inter B) := by
  rcases hA with ⟨eA⟩; rcases hB with ⟨eB⟩
  exact ⟨⟨fun c ↦ ⟨(eA c, eB c), Setoid.trans (eA.comm c) (Setoid.symm (eB.comm c))⟩,
    fun c ↦ eA.comm c⟩⟩
/-- Left inclusion `A ⊆ A.union B`. -/
lemma subsetLE_union_left : SubsetLE A (A.union B) :=
  ⟨⟨Sum.inl, fun a ↦ Setoid.refl (A.toFun a)⟩⟩
/-- Right inclusion `B ⊆ A.union B`. -/
lemma subsetLE_union_right : SubsetLE B (A.union B) :=
  ⟨⟨Sum.inr, fun b ↦ Setoid.refl (B.toFun b)⟩⟩
/-- Universal property of union for `SubsetLE`. -/
lemma union_subsetLE (hA : SubsetLE A C) (hB : SubsetLE B C) : SubsetLE (A.union B) C := by
  rcases hA with ⟨eA⟩; rcases hB with ⟨eB⟩
  refine ⟨⟨fun z ↦ match z with | Sum.inl a => eA a | Sum.inr b => eB b, fun z ↦ ?_⟩⟩
  cases z with | inl a => exact eA.comm a | inr b => exact eB.comm b

end SubsetOrderLemmas

/-! ### 3. Partial Functions and Strongly Extensional Partial Functions -/

/-- A partial function from setoid `X` to setoid `Y`: a domain `dom : BishopSubset X`
together with an equivalence-preserving function `toFun : dom.Carrier → Y`. -/
structure PartialFun.{u₀, v₀, w₀} (X : Type u₀) (Y : Type w₀) [Setoid X] [Setoid Y] where
  /-- The domain subset of the partial function. -/
  dom : BishopSubset.{u₀, v₀} X
  /-- The function defined on the domain carrier. -/
  toFun : dom.Carrier → Y
  /-- Preservation of equivalence on the domain. -/
  map_equiv : ∀ {a b : dom.Carrier}, dom.setoid.r a b → toFun a ≈ toFun b

/-- A witness of subfunction relation `f ≤ g` between partial functions. -/
structure PartialFunLE {X : Type u} {Y : Type w} [Setoid X] [Setoid Y]
    (f : PartialFun.{u, v₁, w} X Y) (g : PartialFun.{u, v₂, w} X Y) where
  /-- The embedding of `f.dom` into `g.dom`. -/
  emb : SubsetEmbedding f.dom g.dom
  /-- Agreement of `g` and `f` along `emb` up to `≈`. -/
  comm : ∀ a : f.dom.Carrier, g.toFun (emb a) ≈ f.toFun a

namespace PartialFunLE
variable {X : Type u} {Y : Type w} [Setoid X] [Setoid Y]
  {f : PartialFun.{u, v₁, w} X Y} {g : PartialFun.{u, v₂, w} X Y}
  {h : PartialFun.{u, v₃, w} X Y}

/-- Identity witness `f ≤ f`. -/
@[expose] protected def id (f : PartialFun.{u, v, w} X Y) : PartialFunLE f f :=
  ⟨SubsetEmbedding.id f.dom, fun a ↦ Setoid.refl (f.toFun a)⟩
/-- Composition of subfunction witnesses `f ≤ g` and `g ≤ h`. -/
@[expose] protected def comp (ψ : PartialFunLE g h) (φ : PartialFunLE f g) : PartialFunLE f h :=
  ⟨ψ.emb.comp φ.emb, fun a ↦ Setoid.trans (ψ.comm (φ.emb a)) (φ.comm a)⟩

end PartialFunLE

namespace PartialFun

section Order
variable {X : Type u} {Y : Type w} [Setoid X] [Setoid Y]

/-- A partial function is *total* if its domain is equivalent to `BishopSubset.univ X`. -/
@[expose]
def IsTotal (f : PartialFun.{u, v, w} X Y) : Prop := SubsetEquiv (BishopSubset.univ X) f.dom
/-- Simplified characterization of totality of a partial function. -/
lemma isTotal_iff (f : PartialFun.{u, v, w} X Y) :
    f.IsTotal ↔ SubsetLE (BishopSubset.univ X) f.dom :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, subsetLE_univ f.dom⟩⟩
/-- Subfunction relation `f ≤ g` between partial functions from `X` to `Y`. -/
@[expose] protected def LE (f : PartialFun.{u, v₁, w} X Y) (g : PartialFun.{u, v₂, w} X Y) : Prop :=
  Nonempty (PartialFunLE f g)
/-- Equality `f =_{F(X,Y)} g` on partial functions as mutual subfunction inclusion. -/
@[expose]
protected def Equiv (f : PartialFun.{u, v₁, w} X Y) (g : PartialFun.{u, v₂, w} X Y) : Prop :=
  PartialFun.LE f g ∧ PartialFun.LE g f

variable {f : PartialFun.{u, v₁, w} X Y} {g : PartialFun.{u, v₂, w} X Y}
  {h : PartialFun.{u, v₃, w} X Y}

/-- Unfolding lemma for `PartialFun.LE`. -/
lemma le_def : PartialFun.LE f g ↔ Nonempty (PartialFunLE f g) := Iff.rfl
/-- Unfolding lemma for `PartialFun.Equiv`. -/
lemma equiv_def : PartialFun.Equiv f g ↔ PartialFun.LE f g ∧ PartialFun.LE g f := Iff.rfl
/-- Reflexivity of `PartialFun.LE`. -/
lemma le_refl (f : PartialFun.{u, v₁, w} X Y) : PartialFun.LE f f := ⟨PartialFunLE.id f⟩
/-- Transitivity of `PartialFun.LE`. -/
lemma le_trans (h₁ : PartialFun.LE f g) (h₂ : PartialFun.LE g h) : PartialFun.LE f h := by
  rcases h₁ with ⟨φ⟩; rcases h₂ with ⟨ψ⟩; exact ⟨ψ.comp φ⟩
/-- Reflexivity of `PartialFun.Equiv`. -/
lemma equiv_refl (f : PartialFun.{u, v₁, w} X Y) : PartialFun.Equiv f f := ⟨le_refl f, le_refl f⟩
/-- Symmetry of `PartialFun.Equiv`. -/
lemma equiv_symm (hfg : PartialFun.Equiv f g) : PartialFun.Equiv g f := ⟨hfg.2, hfg.1⟩
/-- Transitivity of `PartialFun.Equiv`. -/
lemma equiv_trans (h₁ : PartialFun.Equiv f g) (h₂ : PartialFun.Equiv g h) :
    PartialFun.Equiv f h := ⟨le_trans h₁.1 h₂.1, le_trans h₂.2 h₁.2⟩

/-- Pointwise characterization of `PartialFun.LE`. -/
lemma le_iff_forall_exists :
    PartialFun.LE f g ↔
      ∀ a : f.dom.Carrier, ∃ b : g.dom.Carrier,
        g.dom.toFun b ≈ f.dom.toFun a ∧ g.toFun b ≈ f.toFun a := by
  constructor
  · rintro ⟨φ⟩ a; exact ⟨φ.emb a, φ.emb.comm a, φ.comm a⟩
  · intro h; classical
    exact ⟨⟨⟨fun a ↦ Classical.choose (h a), fun a ↦ (Classical.choose_spec (h a)).1⟩,
      fun a ↦ (Classical.choose_spec (h a)).2⟩⟩

/-- Setoid instance on `PartialFun.{u, v, w} X Y` induced by `PartialFun.Equiv`. -/
instance instSetoidPartialFun : Setoid (PartialFun.{u, v, w} X Y) where
  r := PartialFun.Equiv
  iseqv := ⟨equiv_refl, equiv_symm, equiv_trans⟩
/-- Equivalence on `PartialFun` coincides with `PartialFun.Equiv`. -/
@[grind =] lemma setoid_equiv_iff (f₁ f₂ : PartialFun.{u, v, w} X Y) :
    (f₁ ≈ f₂) ↔ PartialFun.Equiv f₁ f₂ := Iff.rfl
/-- View a total `SetoidHom X Y` as a partial function on `BishopSubset.univ X`. -/
@[expose] def ofSetoidHom (f : SetoidHom X Y) : PartialFun.{u, u, w} X Y :=
  ⟨BishopSubset.univ X, f, fun h ↦ f.map_equiv h⟩
/-- Evaluation of `PartialFun.ofSetoidHom`. -/
@[simp, grind =] lemma ofSetoidHom_toFun (f : SetoidHom X Y) (x : X) :
    (ofSetoidHom f).toFun x = f x := rfl
/-- `PartialFun.ofSetoidHom f` is total. -/
lemma ofSetoidHom_isTotal (f : SetoidHom X Y) : (ofSetoidHom f).IsTotal :=
  subsetEquiv_refl (BishopSubset.univ X)

end Order

section StrongExtensionality
variable {X : Type u} {Y : Type w} [Setoid X] [Setoid Y] [Inequality X] [Inequality Y]

/-- Strong extensionality of a partial function: `f.toFun a ≢ f.toFun b` implies
`f.dom.toFun a ≢ f.dom.toFun b`. -/
@[expose] def IsStronglyExtensional (f : PartialFun.{u, v, w} X Y) : Prop :=
  ∀ {a b : f.dom.Carrier}, f.toFun a ≢ f.toFun b → f.dom.toFun a ≢ f.dom.toFun b
/-- Unfolding lemma for `PartialFun.IsStronglyExtensional`. -/
lemma isStronglyExtensional_iff (f : PartialFun.{u, v, w} X Y) :
    f.IsStronglyExtensional ↔
      ∀ {a b : f.dom.Carrier}, f.toFun a ≢ f.toFun b → f.dom.toFun a ≢ f.dom.toFun b := Iff.rfl
/-- A total `SetoidHom` yields a strongly extensional partial function iff it is strongly
extensional. -/
lemma isStronglyExtensional_ofSetoidHom_iff (f : SetoidHom X Y) :
    (ofSetoidHom f).IsStronglyExtensional ↔ f.IsStronglyExtensional := Iff.rfl

end StrongExtensionality

end PartialFun

/-- The subtype of strongly extensional partial functions from `X` to `Y`. -/
abbrev StronglyExtPartialFun.{u₀, v₀, w₀} (X : Type u₀) (Y : Type w₀) [Setoid X] [Setoid Y]
    [Inequality X] [Inequality Y] :=
  { f : PartialFun.{u₀, v₀, w₀} X Y // f.IsStronglyExtensional }

namespace StronglyExtPartialFun
variable {X : Type u} {Y : Type w} [Setoid X] [Setoid Y] [Inequality X] [Inequality Y]

/-- Scoped setoid instance on `StronglyExtPartialFun` induced by `PartialFun.Equiv`. -/
scoped instance instSetoid : Setoid (StronglyExtPartialFun.{u, v, w} X Y) :=
  Setoid.comap Subtype.val inferInstance
/-- Equivalence on `StronglyExtPartialFun` coincides with `PartialFun.Equiv`. -/
@[grind =] lemma equiv_iff (f g : StronglyExtPartialFun.{u, v, w} X Y) :
    (f ≈ g) ↔ PartialFun.Equiv f.1 g.1 := Iff.rfl

end StronglyExtPartialFun

end Papers.arxiv_2207_08684.BishopMeasure

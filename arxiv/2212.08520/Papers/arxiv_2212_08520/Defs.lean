module
/-
Source paper attribution (adapted work):
Authors: Abha Tripathi and S. P. Tiwari.
Title: "On categories of spaces with L-fuzzy partitions, L-fuzzy closure system spaces and
coalgebras (dialgebras)", arXiv:2212.08520 (v1), https://arxiv.org/abs/2212.08520.
Copyright (c) 2022 Abha Tripathi and S. P. Tiwari. Licensed under Creative Commons Attribution 4.0
International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/ (legal code:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties of any kind
(CC BY 4.0, Section 5 disclaimer of warranties).
Adaptation notice: This Lean 4 module is an AI-generated formalization adapted and modified
from the source preprint; nothing herein implies endorsement by the original authors or licensors.
-/

public import PaperLib.Logic.ManyValued.FuzzySet
public import PaperLib.Order.MultiplicativeLattice.Basic
public import Mathlib.Algebra.Order.Quantale
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Endofunctor.Algebra
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.Order.Closure
public import Mathlib.Order.Setoid.Partition

/-!
# Core Definitions for `arXiv:2212.08520v1`

Core categorical, lattice-theoretic, and $L$-fuzzy structures for Abha Tripathi and S. P. Tiwari,
*On categories of spaces with $L$-fuzzy partitions, $L$-fuzzy closure system spaces and coalgebras
(dialgebras)* (`arXiv:2212.08520v1`), reusing `PaperLib.Logic.ManyValued.FuzzySet`,
`PaperLib.Order.MultiplicativeLattice.Basic`, `Mathlib.Order.Closure`, and
`Mathlib.CategoryTheory`.
-/

namespace Papers.arxiv_2212_08520

public section

open CategoryTheory
open scoped Quantale

/-! ### 1. Categorical Preliminaries (Section 2.1) -/

/-- A category `C` is semiadditive (`Definition 2.2`) if each hom-type `B ⟶ D` carries an
additive commutative monoid structure distributing over composition on both sides. -/
class Semiadditive (C : Type*) [Category* C] where
  /-- The additive commutative monoid structure on each hom-type `B ⟶ D`. -/
  homAddCommMonoid : ∀ B D : C, AddCommMonoid (B ⟶ D)
  /-- Pre-composition distributes over addition. -/
  add_comp : ∀ (A B D : C) (f : A ⟶ B) (g h : B ⟶ D), f ≫ (g + h) = f ≫ g + f ≫ h
  /-- Post-composition distributes over addition. -/
  comp_add : ∀ (A B D : C) (f g : A ⟶ B) (h : B ⟶ D), (f + g) ≫ h = f ≫ h + g ≫ h

@[instance_reducible]
instance Semiadditive.instHomAddCommMonoid {C : Type*} [Category* C] [Semiadditive C]
    {B D : C} : AddCommMonoid (B ⟶ D) :=
  Semiadditive.homAddCommMonoid B D

@[reassoc]
lemma Semiadditive.add_comp_apply {C : Type*} [Category* C] [Semiadditive C]
    {A B D : C} (f : A ⟶ B) (g h : B ⟶ D) : f ≫ (g + h) = f ≫ g + f ≫ h :=
  Semiadditive.add_comp A B D f g h

@[reassoc]
lemma Semiadditive.comp_add_apply {C : Type*} [Category* C] [Semiadditive C]
    {A B D : C} (f g : A ⟶ B) (h : B ⟶ D) : (f + g) ≫ h = f ≫ h + g ≫ h :=
  Semiadditive.comp_add A B D f g h

/-- An `(F, G)`-dialgebra (`Definition 2.4`) for parallel functors `F G : C ⥤ D`. -/
@[ext] structure Dialgebra {C : Type*} [Category* C] {D : Type*} [Category* D]
    (F G : C ⥤ D) where
  /-- Underlying carrier object in `C`. -/
  carrier : C
  /-- Structure morphism `F.obj carrier ⟶ G.obj carrier`. -/
  str : F.obj carrier ⟶ G.obj carrier

/-- A homomorphism of `(F, G)`-dialgebras intertwining structure morphisms. -/
@[ext] structure Dialgebra.Hom {C : Type*} [Category* C] {D : Type*} [Category* D]
    {F G : C ⥤ D} (X Y : Dialgebra F G) where
  /-- Underlying morphism in `C`. -/
  f : X.carrier ⟶ Y.carrier
  /-- Dialgebra compatibility square. -/
  comm : F.map f ≫ Y.str = X.str ≫ G.map f := by cat_disch

attribute [reassoc (attr := simp)] Dialgebra.Hom.comm

/-- Universal-arrow left-adjoint property (`Definition 2.5`, `\label{adj0}`). -/
def IsUniversalArrowLeftAdjoint {C : Type*} [Category* C] {D : Type*} [Category* D]
    (F : C ⥤ D) (G : D ⥤ C) (Φ : 𝟭 C ⟶ F ⋙ G) : Prop :=
  ∀ (X : C) (Y : D) (f : X ⟶ G.obj Y), ∃! g : F.obj X ⟶ Y, Φ.app X ≫ G.map g = f

@[simp, grind =] lemma isUniversalArrowLeftAdjoint_iff {C : Type*} [Category* C]
    {D : Type*} [Category* D] {F : C ⥤ D} {G : D ⥤ C} {Φ : 𝟭 C ⟶ F ⋙ G} :
    IsUniversalArrowLeftAdjoint F G Φ ↔
      ∀ (X : C) (Y : D) (f : X ⟶ G.obj Y), ∃! g : F.obj X ⟶ Y, Φ.app X ≫ G.map g = f :=
  Iff.rfl

/-! ### 2. $L$-Fuzzy Sets, Extensions, Approximation Spaces, and Closure Spaces (Section 2.2) -/

/-- Scoped pointwise multiplication on `FuzzySet.LFuzzySet L X`. -/
scoped instance instMulLFuzzySet {L X : Type*} [Mul L] :
    Mul (FuzzySet.LFuzzySet L X) where mul A B := ⟨fun x ↦ A x * B x⟩

/-- Scoped pointwise unit on `FuzzySet.LFuzzySet L X`. -/
scoped instance instOneLFuzzySet {L X : Type*} [One L] :
    One (FuzzySet.LFuzzySet L X) where one := ⟨fun _ ↦ 1⟩

@[simp, grind =] lemma lFuzzySet_mul_apply {L X : Type*} [Mul L]
    (A B : FuzzySet.LFuzzySet L X) (x : X) : (A * B) x = A x * B x := rfl
@[simp, grind =] lemma lFuzzySet_one_apply {L X : Type*} [One L] (x : X) :
    (1 : FuzzySet.LFuzzySet L X) x = 1 := rfl
/-- Constant $L$-fuzzy set taking value `a` everywhere. -/
@[expose] def constFuzzy (X : Type*) {L : Type*} (a : L) : FuzzySet.LFuzzySet L X :=
  ⟨fun _ ↦ a⟩
@[simp, grind =] lemma constFuzzy_apply (X : Type*) {L : Type*} (a : L) (x : X) :
    constFuzzy X a x = a := rfl

/-- Crisp core `{x : X | A x = 1}` of an $L$-fuzzy set. -/
@[expose] def fuzzyCore {X L : Type*} [One L] (A : FuzzySet.LFuzzySet L X) : Set X :=
  {x : X | A x = 1}

@[simp, grind =] lemma mem_fuzzyCore_iff {X L : Type*} [One L]
    {A : FuzzySet.LFuzzySet L X} {x : X} : x ∈ fuzzyCore A ↔ A x = 1 := Iff.rfl

/-- Normality of an $L$-fuzzy set (`core(A) ≠ ∅`). -/
def IsNormalFuzzySet {X L : Type*} [One L] (A : FuzzySet.LFuzzySet L X) : Prop :=
  (fuzzyCore A).Nonempty

@[simp, grind =] lemma isNormalFuzzySet_iff {X L : Type*} [One L]
    {A : FuzzySet.LFuzzySet L X} : IsNormalFuzzySet A ↔ (fuzzyCore A).Nonempty := Iff.rfl

/-- Crisp characteristic $L$-fuzzy set of `s : Set X`. -/
@[expose] noncomputable def crispIndicator {X L : Type*} [Bot L] [One L] (s : Set X) :
    FuzzySet.LFuzzySet L X :=
  ⟨fun x ↦ @ite _ (x ∈ s) (Classical.propDecidable _) 1 ⊥⟩

/-- Zadeh's forward extension operator $\overrightarrow{\varphi}$ via `FuzzySet.LFuzzySet.map`. -/
abbrev zadehPush {X Y L : Type*} [CompleteLattice L] (φ : X → Y)
    (A : FuzzySet.LFuzzySet L X) : FuzzySet.LFuzzySet L Y :=
  FuzzySet.LFuzzySet.map φ A

/-- Zadeh's backward extension operator $\overleftarrow{\varphi}$. -/
@[expose] def zadehPull {X Y L : Type*} (φ : X → Y) (B : FuzzySet.LFuzzySet L Y) :
    FuzzySet.LFuzzySet L X :=
  ⟨B ∘ φ⟩

@[simp, grind =] lemma zadehPull_apply {X Y L : Type*} (φ : X → Y)
    (B : FuzzySet.LFuzzySet L Y) (x : X) : zadehPull φ B x = B (φ x) := rfl

/-- Pointwise residuated implication `(A → B)(x) = A x ⇨ᵣ B x` on $L$-fuzzy sets. -/
@[expose] def fuzzyImp {X L : Type*} [Semigroup L] [CompleteLattice L]
    (A B : FuzzySet.LFuzzySet L X) : FuzzySet.LFuzzySet L X :=
  ⟨fun x ↦ A x ⇨ᵣ B x⟩

@[simp, grind =] lemma fuzzyImp_apply {X L : Type*} [Semigroup L] [CompleteLattice L]
    (A B : FuzzySet.LFuzzySet L X) (x : X) : fuzzyImp A B x = A x ⇨ᵣ B x := rfl

/-- An $L$-fuzzy approximation space `(X, R)` (`Definitions 2.7–2.8`, `\label{rela}`). -/
@[ext] structure LFuzzyApproxSpace.{u, v} (L : Type u) where
  /-- Underlying carrier set. -/
  carrier : Type v
  /-- Binary $L$-fuzzy relation on `carrier`. -/
  rel : carrier → carrier → L

/-- Upper approximation operator $\overline{R}$ (`Definition 2.9`, `\label{lower}`). -/
@[expose] def upperApprox {L : Type*} [CompleteLattice L] [Mul L] {X : Type*}
    (R : X → X → L) (f : FuzzySet.LFuzzySet L X) : FuzzySet.LFuzzySet L X :=
  ⟨fun x ↦ ⨆ y : X, R x y * f y⟩

@[simp, grind =] lemma upperApprox_apply {L : Type*} [CompleteLattice L] [Mul L] {X : Type*}
    (R : X → X → L) (f : FuzzySet.LFuzzySet L X) (x : X) :
    upperApprox R f x = ⨆ y : X, R x y * f y := rfl

/-- Strongness condition $c(\mathbf{a} \otimes f) \ge \mathbf{a} \otimes c(f)$. -/
def IsStrongClosureOp {L : Type*} [CompleteLattice L] [Mul L] {X : Type*}
    (c : FuzzySet.LFuzzySet L X → FuzzySet.LFuzzySet L X) : Prop :=
  ∀ (a : L) (f : FuzzySet.LFuzzySet L X), constFuzzy X a * c f ≤ c (constFuzzy X a * f)

@[simp, grind =] lemma isStrongClosureOp_iff {L : Type*} [CompleteLattice L] [Mul L] {X : Type*}
    {c : FuzzySet.LFuzzySet L X → FuzzySet.LFuzzySet L X} :
    IsStrongClosureOp c ↔
      ∀ (a : L) (f : FuzzySet.LFuzzySet L X), constFuzzy X a * c f ≤ c (constFuzzy X a * f) :=
  Iff.rfl

/-- Predicate expressing that multiplication on `L` is idempotent (`a * a = a` for all `a`). -/
class IsIdempotentMul (L : Type*) [Mul L] : Prop where
  /-- Every element of `L` satisfies `a * a = a`. -/
  mul_idem : ∀ a : L, a * a = a

/-- An $L$-fuzzy Moore closure space `(X, c)` built on Mathlib's `ClosureOperator`. -/
@[ext] structure LFuzzyMooreClosureSpace.{u, v} (L : Type u) [CompleteLattice L] [One L] where
  /-- Underlying carrier set. -/
  carrier : Type v
  /-- Underlying `ClosureOperator` on `FuzzySet.LFuzzySet L carrier`. -/
  cl : ClosureOperator (FuzzySet.LFuzzySet L carrier)
  /-- Preservation of the constant-`1` fuzzy set. -/
  map_one : cl 1 = 1

/-- An $L$-fuzzy closure space `(X, c)` (`Definition 2.10`, `\label{closure}`) extending
`LFuzzyMooreClosureSpace` with binary join preservation `cl (f ⊔ g) = cl f ⊔ cl g`. -/
@[ext] structure LFuzzyClosureSpace.{u, v} (L : Type u) [CompleteLattice L] [One L]
    extends LFuzzyMooreClosureSpace.{u, v} L where
  /-- Binary join preservation (`Definition 2.10(iii)`). -/
  map_sup : ∀ f g : FuzzySet.LFuzzySet L carrier, cl (f ⊔ g) = cl f ⊔ cl g

/-! ### 3. Spaces with $L$-Fuzzy Partitions and Closure Systems (Sections 3–4) -/

/-- A space `(X, P)` with an $L$-fuzzy partition (`Definition 3.1`, `\label{FP}`). -/
@[ext] structure LFuzzyPartitionSpace.{u, v} (L : Type u) [CompleteLattice L] [One L] where
  /-- Underlying universe `X`. -/
  carrier : Type v
  /-- Partition index set `J`. -/
  idx : Type v
  /-- Indexed family of $L$-fuzzy blocks. -/
  part : idx → FuzzySet.LFuzzySet L carrier
  /-- Every block is normal (`core(A_j) ≠ ∅`). -/
  normal : ∀ j : idx, IsNormalFuzzySet (part j)
  /-- Every point belongs to the crisp core of a unique block. -/
  unique_core : ∀ x : carrier, ∃! j : idx, x ∈ fuzzyCore (part j)

/-- Predicate for an $L$-fuzzy closure system (`Definition 4.1`, `\label{FCS}`). -/
def IsLFuzzyClosureSystem {L : Type*} [CompleteLattice L] [One L] {X : Type*}
    (Υ : FuzzySet.LFuzzySet L X → L) : Prop :=
  Υ 1 = 1 ∧ ∀ S : Set (FuzzySet.LFuzzySet L X), (⨅ f ∈ S, Υ f) ≤ Υ (sInf S)

@[simp, grind =] lemma isLFuzzyClosureSystem_iff {L : Type*} [CompleteLattice L] [One L]
    {X : Type*} {Υ : FuzzySet.LFuzzySet L X → L} :
    IsLFuzzyClosureSystem Υ ↔
      Υ 1 = 1 ∧ ∀ S : Set (FuzzySet.LFuzzySet L X), (⨅ f ∈ S, Υ f) ≤ Υ (sInf S) :=
  Iff.rfl

/-- Enriched $L$-fuzzy closure system predicate (`Definition 4.1`). -/
def IsEnrichedClosureSystem {L : Type*} [Semigroup L] [CompleteLattice L] {X : Type*}
    (Υ : FuzzySet.LFuzzySet L X → L) : Prop :=
  ∀ (a : L) (f : FuzzySet.LFuzzySet L X), Υ f ≤ Υ (fuzzyImp (constFuzzy X a) f)

@[simp, grind =] lemma isEnrichedClosureSystem_iff {L : Type*} [Semigroup L] [CompleteLattice L]
    {X : Type*} {Υ : FuzzySet.LFuzzySet L X → L} :
    IsEnrichedClosureSystem Υ ↔
      ∀ (a : L) (f : FuzzySet.LFuzzySet L X), Υ f ≤ Υ (fuzzyImp (constFuzzy X a) f) :=
  Iff.rfl

/-- Strong $L$-fuzzy closure system predicate (`Definition 4.1`). -/
def IsStrongClosureSystem {L : Type*} [CompleteLattice L] [Mul L] {X : Type*}
    (Υ : FuzzySet.LFuzzySet L X → L) : Prop :=
  ∀ (a : L) (f : FuzzySet.LFuzzySet L X), Υ f ≤ Υ (constFuzzy X a * f)

@[simp, grind =] lemma isStrongClosureSystem_iff {L : Type*} [CompleteLattice L] [Mul L]
    {X : Type*} {Υ : FuzzySet.LFuzzySet L X → L} :
    IsStrongClosureSystem Υ ↔
      ∀ (a : L) (f : FuzzySet.LFuzzySet L X), Υ f ≤ Υ (constFuzzy X a * f) :=
  Iff.rfl

/-- An $L$-fuzzy closure system space `(X, Υ)` (`Definition 4.1`, `\label{FCS}`). -/
@[ext] structure LFuzzyClosureSystemSpace.{u, v} (L : Type u) [CompleteLattice L] [One L] where
  /-- Underlying carrier set. -/
  carrier : Type v
  /-- Closure system functional on `FuzzySet.LFuzzySet L carrier`. -/
  sys : FuzzySet.LFuzzySet L carrier → L
  /-- Proof of the $L$-fuzzy closure system axioms. -/
  isSystem : IsLFuzzyClosureSystem sys

end

end Papers.arxiv_2212_08520

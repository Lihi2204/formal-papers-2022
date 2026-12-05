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

public import Papers.arxiv_2212_08520.CategoryPrelims
public import Papers.arxiv_2212_08520.ResiduatedLattice

/-!
# Categories of $T_1$-Coalgebras and $(T_2, T_3)$-Dialgebras Over $L$-Fuzzy Sets

This module formalizes the endofunctors $T_1, T_2, T_3 : \mathrm{SET} \to \mathrm{SET}$, the
categories $\mathbf{COA}$ of lax $T_1$-coalgebras and $\mathbf{DIA}$ of lax $(T_2, T_3)$-dialgebras
(together with their positively graded variants), currying and uncurrying between coalgebras and
dialgebras, and Zadeh injectivity/surjectivity morphism-transfer criteria from Section 5 (lines
546–584, 607–646, and 669–723) of Abha Tripathi and S. P. Tiwari, *On categories of spaces with
$L$-fuzzy partitions, $L$-fuzzy closure system spaces and coalgebras (dialgebras)*
(`arXiv:2212.08520v1`), under standard Lean axioms:

1. **Double backward Zadeh operator, endofunctor $T_1$, and category $\mathbf{COA}$**
   (`Propositions 5.1–5.2`, `\label{T_1}`, `\label{T_1c}`): `doubleZadehPull`, `t1Functor`,
   `T1Coalgebra` (equivalent via `equivEndofunctorCoalgebra` to
   `CategoryTheory.Endofunctor.Coalgebra (t1Functor L)`), `T1Coalgebra.instCategory`,
   `T1Coalgebra.forget`, and the positively graded category `GradedT1Coalgebra` with embedding
   `coaToGradedFunctor`.
2. **Endofunctors $T_2, T_3$ and category $\mathbf{DIA}$** (`Propositions 5.5–5.7`, `\label{T_2}`,
   `\label{T_3}`, `\label{T_2c}`): `t2Functor`, `t3Functor`, `T2T3Dialgebra` (equivalent via
   `equivDialgebra` to `Dialgebra (t2Functor L) (t3Functor L)`), `T2T3Dialgebra.instCategory`,
   `T2T3Dialgebra.forget`, and the positively graded category `GradedT2T3Dialgebra` with embedding
   `diaToGradedFunctor`.
3. **Currying, uncurrying, and Zadeh injectivity/surjectivity morphism transfer** (`Propositions
   5.11–5.12`): object-level currying/uncurrying (`T1Coalgebra.toDialgebra`,
   `T2T3Dialgebra.toCoalgebra`, `coaEquivDiaObj`, `GradedT1Coalgebra.toGradedDialgebra`,
   `GradedT2T3Dialgebra.toGradedCoalgebra`), `COA`-to-`DIA` morphism transfer under injective
   `zadehPush` (`T1Coalgebra.Hom.toDialgebraHomOfInjective`), and `DIA`-to-`COA` morphism transfer
   under surjective `zadehPush` (`T2T3Dialgebra.Hom.toCoalgebraHomOfSurjective`).
-/

namespace Papers.arxiv_2212_08520

public section

open CategoryTheory

universe u

/-! ### 1. Double Backward Zadeh Operator, Endofunctor $T_1$, and Category `COA` -/

section DoubleZadehPull

/-- Double backward Zadeh extension operator
$\overleftarrow{\overleftarrow{\varphi}} : L^{L^X} \to L^{L^Y}$, sending a functional
`lam : FuzzySet.LFuzzySet L X → L` to `fun g ↦ lam (zadehPull φ g)`. -/
@[expose] def doubleZadehPull {L X Y : Type*} (φ : X → Y) (lam : FuzzySet.LFuzzySet L X → L) :
    FuzzySet.LFuzzySet L Y → L :=
  fun g ↦ lam (zadehPull φ g)

/-- Definitional unfolding of `doubleZadehPull`. -/
lemma doubleZadehPull_def {L X Y : Type*} (φ : X → Y) (lam : FuzzySet.LFuzzySet L X → L) :
    doubleZadehPull φ lam = fun g ↦ lam (zadehPull φ g) := rfl

@[simp, grind =] lemma doubleZadehPull_apply {L X Y : Type*} (φ : X → Y)
    (lam : FuzzySet.LFuzzySet L X → L) (g : FuzzySet.LFuzzySet L Y) :
    doubleZadehPull φ lam g = lam (zadehPull φ g) := rfl

@[simp] lemma doubleZadehPull_id {L X : Type*} (lam : FuzzySet.LFuzzySet L X → L) :
    doubleZadehPull id lam = lam := rfl

/-- Covariant functoriality of the double backward Zadeh extension operator:
`doubleZadehPull (ψ ∘ φ) lam = doubleZadehPull ψ (doubleZadehPull φ lam)`. -/
theorem doubleZadehPull_comp {L X Y Z : Type*} (ψ : Y → Z) (φ : X → Y)
    (lam : FuzzySet.LFuzzySet L X → L) :
    doubleZadehPull (ψ ∘ φ) lam = doubleZadehPull ψ (doubleZadehPull φ lam) := rfl

/-- Monotonicity of `doubleZadehPull φ` with respect to the pointwise order on functionals. -/
theorem doubleZadehPull_mono {L X Y : Type*} [Preorder L] (φ : X → Y) :
    Monotone (doubleZadehPull (L := L) φ) :=
  fun _ _ h g ↦ h (zadehPull φ g)

/-- Over a nontrivial complete lattice `L`, Zadeh's forward extension `zadehPush φ` is bijective
if and only if `φ` is bijective. -/
theorem bijective_zadehPush_iff {X Y L : Type*} [CompleteLattice L] [Nontrivial L] {φ : X → Y} :
    Function.Bijective (zadehPush (L := L) φ) ↔ Function.Bijective φ :=
  injective_zadehPush_iff.and surjective_zadehPush_iff

/-- Over any complete lattice `L`, `zadehPush id` is bijective. -/
theorem bijective_zadehPush_id (X L : Type*) [CompleteLattice L] :
    Function.Bijective (zadehPush (L := L) (id : X → X)) := by
  have hid : zadehPush (L := L) (id : X → X) = id := funext zadehPush_id
  rw [hid]
  exact Function.bijective_id

/-- Over any complete lattice `L`, bijectivity of `zadehPush` is closed under composition. -/
theorem bijective_zadehPush_comp {X Y Z L : Type*} [CompleteLattice L] {ψ : Y → Z} {φ : X → Y}
    (hψ : Function.Bijective (zadehPush (L := L) ψ))
    (hφ : Function.Bijective (zadehPush (L := L) φ)) :
    Function.Bijective (zadehPush (L := L) (ψ ∘ φ)) := by
  have hcomp : zadehPush (L := L) (ψ ∘ φ) = zadehPush ψ ∘ zadehPush φ :=
    funext (zadehPush_comp ψ φ)
  rw [hcomp]
  exact hψ.comp hφ

end DoubleZadehPull

/-- The covariant double-contravariant-power-set endofunctor $T_1 : \mathrm{SET} \to \mathrm{SET}$
on `Type u`, sending `X` to `FuzzySet.LFuzzySet L X → L` ($L^{L^X}$) and `φ : X ⟶ Y` to
`doubleZadehPull φ` (`Proposition 5.1`, `\label{T_1}`). -/
@[expose] def t1Functor (L : Type u) : Type u ⥤ Type u where
  obj X := FuzzySet.LFuzzySet L X → L
  map φ := TypeCat.ofHom (doubleZadehPull (L := L) φ)
  map_id X := by
    ext lam g
    simp [CategoryTheory.types_id]
  map_comp φ ψ := by
    ext lam h
    change doubleZadehPull (ψ ∘ φ) lam h = doubleZadehPull ψ (doubleZadehPull φ lam) h
    rw [doubleZadehPull_comp]

/-- Definitional action of `t1Functor L` on objects. -/
@[simp, grind =] lemma t1Functor_obj (L : Type u) (X : Type u) :
    (t1Functor L).obj X = (FuzzySet.LFuzzySet L X → L) := rfl

/-- Definitional action of `t1Functor L` on morphisms. -/
@[simp, grind =] lemma t1Functor_map (L : Type u) {X Y : Type u} (φ : X ⟶ Y) :
    (t1Functor L).map φ = TypeCat.ofHom (doubleZadehPull φ) := rfl

/-- Evaluation of `(t1Functor L).map φ` on `lam : FuzzySet.LFuzzySet L X → L` and
`g : FuzzySet.LFuzzySet L Y`. -/
lemma t1Functor_map_apply (L : Type u) {X Y : Type u} (φ : X ⟶ Y)
    (lam : FuzzySet.LFuzzySet L X → L) (g : FuzzySet.LFuzzySet L Y) :
    (t1Functor L).map φ lam g = lam (zadehPull φ g) := rfl

/-- Action of `(t1Functor L).map φ` expressed via `doubleZadehPull`. -/
lemma t1Functor_map_eq_doubleZadehPull (L : Type u) {X Y : Type u} (φ : X ⟶ Y)
    (lam : FuzzySet.LFuzzySet L X → L) :
    (t1Functor L).map φ lam = doubleZadehPull φ lam := rfl

/-- A $T_1$-coalgebra `(X, α_X)` over `L`, consisting of a carrier set `carrier : Type u` and a
structure map `str : carrier → FuzzySet.LFuzzySet L carrier → L` ($X \to L^{L^X}$). -/
@[ext] structure T1Coalgebra (L : Type u) where
  /-- The underlying carrier set `X`. -/
  carrier : Type u
  /-- The coalgebra structure map `α_X : X → FuzzySet.LFuzzySet L X → L`. -/
  str : carrier → FuzzySet.LFuzzySet L carrier → L

namespace T1Coalgebra

/-- Every `T1Coalgebra L` is canonically a coalgebra of the endofunctor `t1Functor L` on
`Type u`. -/
@[expose] def toEndofunctorCoalgebra {L : Type u} (X : T1Coalgebra.{u} L) :
    Endofunctor.Coalgebra (t1Functor L) where
  V := X.carrier
  str := TypeCat.ofHom X.str

/-- Definitional unfolding of `T1Coalgebra.toEndofunctorCoalgebra`. -/
lemma toEndofunctorCoalgebra_def {L : Type u} (X : T1Coalgebra.{u} L) :
    X.toEndofunctorCoalgebra = ⟨X.carrier, TypeCat.ofHom X.str⟩ := rfl

@[simp, grind =] lemma toEndofunctorCoalgebra_V {L : Type u} (X : T1Coalgebra.{u} L) :
    X.toEndofunctorCoalgebra.V = X.carrier := rfl

/-- Reconstructs a `T1Coalgebra L` from a coalgebra of the endofunctor `t1Functor L`. -/
@[expose] def ofEndofunctorCoalgebra {L : Type u} (X : Endofunctor.Coalgebra (t1Functor L)) :
    T1Coalgebra.{u} L where
  carrier := X.V
  str x := X.str x

end T1Coalgebra

/-- Equivalence between `T1Coalgebra L` and `Endofunctor.Coalgebra (t1Functor L)`. -/
@[expose] def equivEndofunctorCoalgebra (L : Type u) :
    T1Coalgebra.{u} L ≃ Endofunctor.Coalgebra (t1Functor L) where
  toFun := T1Coalgebra.toEndofunctorCoalgebra
  invFun := T1Coalgebra.ofEndofunctorCoalgebra
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] lemma equivEndofunctorCoalgebra_apply {L : Type u} (X : T1Coalgebra.{u} L) :
    equivEndofunctorCoalgebra L X = X.toEndofunctorCoalgebra := rfl

@[simp] lemma equivEndofunctorCoalgebra_symm_apply {L : Type u}
    (X : Endofunctor.Coalgebra (t1Functor L)) :
    (equivEndofunctorCoalgebra L).symm X = T1Coalgebra.ofEndofunctorCoalgebra X := rfl

namespace T1Coalgebra

/-- A lax homomorphism `φ : X → Y` of $T_1$-coalgebras (`COA`-morphism), satisfying
`doubleZadehPull toFun (X.str x) g ≤ Y.str (toFun x) g` for all `x` and `g`, i.e.,
`(T_1(φ) ∘ α_X) ≤ α_Y ∘ φ`. -/
@[ext] structure Hom {L : Type u} [LE L] (X Y : T1Coalgebra.{u} L) where
  /-- The underlying function between carrier sets. -/
  toFun : X.carrier → Y.carrier
  /-- The lax coalgebra homomorphism inequality `(T_1(φ) ∘ α_X)(x)(g) ≤ (α_Y ∘ φ)(x)(g)`. -/
  hom_le : ∀ (x : X.carrier) (g : FuzzySet.LFuzzySet L Y.carrier),
    doubleZadehPull toFun (X.str x) g ≤ Y.str (toFun x) g

/-- Pointwise lax coalgebra compatibility is equivalent to the function-level inequality
`doubleZadehPull φ ∘ X.str ≤ Y.str ∘ φ`. -/
theorem hom_le_iff_comp_le {L : Type u} [LE L] {X Y : T1Coalgebra.{u} L}
    (φ : X.carrier → Y.carrier) :
    (∀ (x : X.carrier) (g : FuzzySet.LFuzzySet L Y.carrier),
      doubleZadehPull φ (X.str x) g ≤ Y.str (φ x) g) ↔
      doubleZadehPull φ ∘ X.str ≤ Y.str ∘ φ := Iff.rfl

/-- Pointwise lax coalgebra compatibility is equivalent to
`(t1Functor L).map (TypeCat.ofHom φ) ∘ X.str ≤ Y.str ∘ φ`. -/
theorem hom_le_iff_t1Functor_comp_le {L : Type u} [LE L] {X Y : T1Coalgebra.{u} L}
    (φ : X.carrier → Y.carrier) :
    (∀ (x : X.carrier) (g : FuzzySet.LFuzzySet L Y.carrier),
      doubleZadehPull φ (X.str x) g ≤ Y.str (φ x) g) ↔
      ((t1Functor L).map (TypeCat.ofHom φ) ∘ X.str :
        X.carrier → FuzzySet.LFuzzySet L Y.carrier → L) ≤ Y.str ∘ φ := Iff.rfl

/-- $T_1$-coalgebras and their lax homomorphisms form a category (`COA`, `Proposition 5.2`,
`\label{T_1c}`). -/
instance instCategory {L : Type u} [Preorder L] : Category (T1Coalgebra.{u} L) where
  Hom := Hom
  id X :=
    { toFun := id
      hom_le := fun x g ↦ by simp }
  comp φ ψ :=
    { toFun := ψ.toFun ∘ φ.toFun
      hom_le := fun x h ↦ by
        rw [doubleZadehPull_comp]
        exact (doubleZadehPull_mono ψ.toFun (φ.hom_le x) h).trans (ψ.hom_le (φ.toFun x) h) }
  id_comp _ := Hom.ext rfl
  comp_id _ := Hom.ext rfl
  assoc _ _ _ := Hom.ext rfl

@[ext] lemma hom_ext {L : Type u} [Preorder L] {X Y : T1Coalgebra.{u} L} {φ ψ : X ⟶ Y}
    (h : φ.toFun = ψ.toFun) : φ = ψ :=
  Hom.ext h

@[simp, grind =] lemma id_toFun {L : Type u} [Preorder L] (X : T1Coalgebra.{u} L) :
    (𝟙 X : X ⟶ X).toFun = id := rfl

@[simp, grind =] lemma comp_toFun {L : Type u} [Preorder L] {X Y Z : T1Coalgebra.{u} L}
    (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    (φ ≫ ψ).toFun = ψ.toFun ∘ φ.toFun := rfl

/-- The forgetful functor `T1Coalgebra L ⥤ Type u` sending a $T_1$-coalgebra to its carrier. -/
@[expose] def forget (L : Type u) [Preorder L] : T1Coalgebra.{u} L ⥤ Type u where
  obj X := X.carrier
  map φ := TypeCat.ofHom φ.toFun

@[simp, grind =] lemma forget_obj (L : Type u) [Preorder L] (X : T1Coalgebra.{u} L) :
    (forget L).obj X = X.carrier := rfl

@[simp, grind =] lemma forget_map (L : Type u) [Preorder L] {X Y : T1Coalgebra.{u} L}
    (φ : X ⟶ Y) :
    (forget L).map φ = TypeCat.ofHom φ.toFun := rfl

/-- Evaluation of `(T1Coalgebra.forget L).map φ` at `x : X.carrier`. -/
lemma forget_map_apply (L : Type u) [Preorder L] {X Y : T1Coalgebra.{u} L}
    (φ : X ⟶ Y) (x : X.carrier) :
    (forget L).map φ x = φ.toFun x := rfl

end T1Coalgebra

/-- A $T_1$-coalgebra viewed as an object of the positively graded lax coalgebra category
`GradedT1Coalgebra L`, whose morphisms carry an existential grade `⊥ < l`. -/
@[ext] structure GradedT1Coalgebra (L : Type u) where
  /-- The underlying carrier set `X`. -/
  carrier : Type u
  /-- The coalgebra structure map `α_X : X → FuzzySet.LFuzzySet L X → L`. -/
  str : carrier → FuzzySet.LFuzzySet L carrier → L

/-- Views a `T1Coalgebra L` as an object of `GradedT1Coalgebra L`. -/
@[expose] def T1Coalgebra.toGraded {L : Type u} (X : T1Coalgebra.{u} L) : GradedT1Coalgebra.{u} L :=
  ⟨X.carrier, X.str⟩

namespace GradedT1Coalgebra

/-- Underlying ungraded `T1Coalgebra L` of a `GradedT1Coalgebra L`. -/
@[expose] def toT1Coalgebra {L : Type u} (X : GradedT1Coalgebra.{u} L) : T1Coalgebra.{u} L :=
  ⟨X.carrier, X.str⟩

@[simp] lemma toT1Coalgebra_toGraded {L : Type u} (X : T1Coalgebra.{u} L) :
    X.toGraded.toT1Coalgebra = X := rfl

@[simp] lemma toGraded_toT1Coalgebra {L : Type u} (X : GradedT1Coalgebra.{u} L) :
    X.toT1Coalgebra.toGraded = X := rfl

/-- A positively graded lax homomorphism `φ : X → Y` of $T_1$-coalgebras, witnessing the
existence of `l : L` with `⊥ < l` such that
`doubleZadehPull toFun (X.str x) g * l ≤ Y.str (toFun x) g` for all `x` and `g`. -/
@[ext] structure Hom {L : Type u} [Preorder L] [OrderBot L] [Mul L]
    (X Y : GradedT1Coalgebra.{u} L) where
  /-- The underlying function between carrier sets. -/
  toFun : X.carrier → Y.carrier
  /-- Existence of a strictly positive grade `⊥ < l` bounding the coalgebra laxity inequality. -/
  exists_grade : ∃ l : L, ⊥ < l ∧ ∀ (x : X.carrier) (g : FuzzySet.LFuzzySet L Y.carrier),
    doubleZadehPull toFun (X.str x) g * l ≤ Y.str (toFun x) g

/-- Over a nontrivial integral commutative quantale without bottom divisors, `GradedT1Coalgebra L`
forms a category under composition of functions and multiplication of positive grades. -/
instance instCategory {L : Type u} [CompleteLattice L] [CommMonoid L] [IsQuantale L]
    [MultiplicativeLattice.IsIntegral L] [Fact (MultiplicativeLattice.IsDomain L)]
    [Nontrivial L] :
    Category (GradedT1Coalgebra.{u} L) where
  Hom := Hom
  id X :=
    { toFun := id
      exists_grade := ⟨1, bot_lt_one, fun x g ↦ by simp⟩ }
  comp φ ψ :=
    { toFun := ψ.toFun ∘ φ.toFun
      exists_grade := by
        obtain ⟨l₁, hl₁, hφ⟩ := φ.exists_grade
        obtain ⟨l₂, hl₂, hψ⟩ := ψ.exists_grade
        refine ⟨l₁ * l₂, bot_lt_mul' hl₁ hl₂, fun x h ↦ ?_⟩
        rw [doubleZadehPull_comp, doubleZadehPull_apply, ← mul_assoc]
        exact (mul_le_mul_left (hφ x (zadehPull ψ.toFun h)) l₂).trans (hψ (φ.toFun x) h) }

section CategoryAPI

variable {L : Type u} [CompleteLattice L] [CommMonoid L] [IsQuantale L]
  [MultiplicativeLattice.IsIntegral L] [Fact (MultiplicativeLattice.IsDomain L)] [Nontrivial L]

@[ext] lemma hom_ext {X Y : GradedT1Coalgebra.{u} L} {φ ψ : X ⟶ Y} (h : φ.toFun = ψ.toFun) :
    φ = ψ :=
  Hom.ext h

@[simp, grind =] lemma id_toFun (X : GradedT1Coalgebra.{u} L) : (𝟙 X : X ⟶ X).toFun = id := rfl

@[simp, grind =] lemma comp_toFun {X Y Z : GradedT1Coalgebra.{u} L} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    (φ ≫ ψ).toFun = ψ.toFun ∘ φ.toFun := rfl

end CategoryAPI

/-- The forgetful functor `GradedT1Coalgebra L ⥤ Type u`. -/
@[expose] def forget (L : Type u) [CompleteLattice L] [CommMonoid L] [IsQuantale L]
    [MultiplicativeLattice.IsIntegral L] [Fact (MultiplicativeLattice.IsDomain L)]
    [Nontrivial L] :
    GradedT1Coalgebra.{u} L ⥤ Type u where
  obj X := X.carrier
  map φ := TypeCat.ofHom φ.toFun

end GradedT1Coalgebra

/-- Canonical faithful functor embedding ungraded `T1Coalgebra L` into `GradedT1Coalgebra L`
at unit grade `l = 1`. -/
def coaToGradedFunctor (L : Type u) [CompleteLattice L] [CommMonoid L] [IsQuantale L]
    [MultiplicativeLattice.IsIntegral L] [Fact (MultiplicativeLattice.IsDomain L)]
    [Nontrivial L] :
    T1Coalgebra.{u} L ⥤ GradedT1Coalgebra.{u} L where
  obj X := X.toGraded
  map φ :=
    { toFun := φ.toFun
      exists_grade := ⟨1, bot_lt_one, fun x g ↦ (mul_one _).le.trans (φ.hom_le x g)⟩ }
  map_id _ := GradedT1Coalgebra.Hom.ext rfl
  map_comp _ _ := GradedT1Coalgebra.Hom.ext rfl

/-! ### 2. Endofunctors $T_2, T_3$ and Category `DIA` -/

/-- The covariant endofunctor $T_2 : \mathrm{SET} \to \mathrm{SET}$ on `Type u`, sending `X` to
`X × FuzzySet.LFuzzySet L X` and `φ : X ⟶ Y` to `(φ, zadehPush φ)`
(`Proposition 5.5`, `\label{T_2}`). -/
@[expose] def t2Functor (L : Type u) [CompleteLattice L] : Type u ⥤ Type u where
  obj X := X × FuzzySet.LFuzzySet L X
  map φ := TypeCat.ofHom (fun p ↦ (φ p.1, zadehPush φ p.2))
  map_id X := by
    ext ⟨x, f⟩ <;> simp [CategoryTheory.types_id]
  map_comp φ ψ :=
    TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun ⟨_, f⟩ ↦ Prod.ext rfl (zadehPush_comp ψ φ f)))

/-- Definitional action of `t2Functor L` on objects. -/
@[simp, grind =] lemma t2Functor_obj (L : Type u) [CompleteLattice L] (X : Type u) :
    (t2Functor L).obj X = (X × FuzzySet.LFuzzySet L X) := rfl

/-- Definitional action of `t2Functor L` on morphisms. -/
@[simp, grind =] lemma t2Functor_map (L : Type u) [CompleteLattice L] {X Y : Type u} (φ : X ⟶ Y) :
    (t2Functor L).map φ = TypeCat.ofHom (fun p ↦ (φ p.1, zadehPush φ p.2)) := rfl

/-- Evaluation of `(t2Functor L).map φ` on a pair `p : X × FuzzySet.LFuzzySet L X`. -/
lemma t2Functor_map_apply (L : Type u) [CompleteLattice L] {X Y : Type u} (φ : X ⟶ Y)
    (p : X × FuzzySet.LFuzzySet L X) :
    (t2Functor L).map φ p = (φ p.1, zadehPush φ p.2) := rfl

/-- The constant endofunctor $T_3 : \mathrm{SET} \to \mathrm{SET}$ on `Type u`, sending every `X`
to `L` and every morphism `φ : X ⟶ Y` to `𝟙 L` (`Proposition 5.6`, `\label{T_3}`). -/
@[expose] def t3Functor (L : Type u) : Type u ⥤ Type u where
  obj _ := L
  map _ := 𝟙 L
  map_id _ := rfl
  map_comp _ _ := (Category.id_comp (𝟙 L)).symm

/-- Definitional action of `t3Functor L` on objects. -/
@[simp, grind =] lemma t3Functor_obj (L : Type u) (X : Type u) :
    (t3Functor L).obj X = L := rfl

/-- Definitional action of `t3Functor L` on morphisms. -/
@[simp, grind =] lemma t3Functor_map (L : Type u) {X Y : Type u} (φ : X ⟶ Y) :
    (t3Functor L).map φ = 𝟙 L := rfl

/-- Evaluation of `(t3Functor L).map φ` on `a : L`. -/
lemma t3Functor_map_apply (L : Type u) {X Y : Type u} (φ : X ⟶ Y) (a : L) :
    (t3Functor L).map φ a = a := rfl

/-- A $(T_2, T_3)$-dialgebra `(X, β_X)` over `L`, consisting of a carrier set `carrier : Type u`
and a structure map `str : carrier × FuzzySet.LFuzzySet L carrier → L` ($X \times L^X \to L$). -/
@[ext] structure T2T3Dialgebra (L : Type u) where
  /-- The underlying carrier set `X`. -/
  carrier : Type u
  /-- The dialgebra structure map `β_X : X × FuzzySet.LFuzzySet L X → L`. -/
  str : carrier × FuzzySet.LFuzzySet L carrier → L

namespace T2T3Dialgebra

/-- Every `T2T3Dialgebra L` is canonically a `(t2Functor L, t3Functor L)`-dialgebra in the sense
of `Dialgebra`. -/
@[expose] def toDialgebra {L : Type u} [CompleteLattice L] (X : T2T3Dialgebra.{u} L) :
    Dialgebra (t2Functor L) (t3Functor L) where
  carrier := X.carrier
  str := TypeCat.ofHom X.str

/-- Definitional unfolding of `T2T3Dialgebra.toDialgebra`. -/
lemma toDialgebra_def {L : Type u} [CompleteLattice L] (X : T2T3Dialgebra.{u} L) :
    X.toDialgebra = ⟨X.carrier, TypeCat.ofHom X.str⟩ := rfl

@[simp, grind =] lemma toDialgebra_carrier {L : Type u} [CompleteLattice L]
    (X : T2T3Dialgebra.{u} L) :
    X.toDialgebra.carrier = X.carrier := rfl

/-- Reconstructs a `T2T3Dialgebra L` from a `Dialgebra (t2Functor L) (t3Functor L)`. -/
@[expose] def ofDialgebra {L : Type u} [CompleteLattice L]
    (X : Dialgebra (t2Functor L) (t3Functor L)) : T2T3Dialgebra.{u} L where
  carrier := X.carrier
  str p := X.str p

end T2T3Dialgebra

/-- Equivalence between `T2T3Dialgebra L` and `Dialgebra (t2Functor L) (t3Functor L)`. -/
@[expose] def equivDialgebra (L : Type u) [CompleteLattice L] :
    T2T3Dialgebra.{u} L ≃ Dialgebra (t2Functor L) (t3Functor L) where
  toFun := T2T3Dialgebra.toDialgebra
  invFun := T2T3Dialgebra.ofDialgebra
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] lemma equivDialgebra_apply {L : Type u} [CompleteLattice L] (X : T2T3Dialgebra.{u} L) :
    equivDialgebra L X = X.toDialgebra := rfl

@[simp] lemma equivDialgebra_symm_apply {L : Type u} [CompleteLattice L]
    (X : Dialgebra (t2Functor L) (t3Functor L)) :
    (equivDialgebra L).symm X = T2T3Dialgebra.ofDialgebra X := rfl

namespace T2T3Dialgebra

/-- A lax homomorphism `φ : X → Y` of $(T_2, T_3)$-dialgebras (`DIA`-morphism), satisfying
`X.str (x, f) ≤ Y.str (toFun x, zadehPush toFun f)` for all `x` and `f`, i.e.,
`T_3(φ) ∘ β_X ≤ β_Y ∘ T_2(φ)`. -/
@[ext] structure Hom {L : Type u} [CompleteLattice L] (X Y : T2T3Dialgebra.{u} L) where
  /-- The underlying function between carrier sets. -/
  toFun : X.carrier → Y.carrier
  /-- The lax dialgebra homomorphism inequality `(T_3(φ) ∘ β_X)(x, f) ≤ (β_Y ∘ T_2(φ))(x, f)`. -/
  hom_le : ∀ (x : X.carrier) (f : FuzzySet.LFuzzySet L X.carrier),
    X.str (x, f) ≤ Y.str (toFun x, zadehPush toFun f)

/-- Pointwise lax dialgebra compatibility is equivalent to the function-level inequality
`(t3Functor L).map (TypeCat.ofHom φ) ∘ X.str ≤ Y.str ∘ (t2Functor L).map (TypeCat.ofHom φ)`. -/
theorem hom_le_iff_t2t3Functor_comp_le {L : Type u} [CompleteLattice L]
    {X Y : T2T3Dialgebra.{u} L} (φ : X.carrier → Y.carrier) :
    (∀ (x : X.carrier) (f : FuzzySet.LFuzzySet L X.carrier),
      X.str (x, f) ≤ Y.str (φ x, zadehPush φ f)) ↔
      ((t3Functor L).map (TypeCat.ofHom φ) ∘ X.str :
        X.carrier × FuzzySet.LFuzzySet L X.carrier → L) ≤
        Y.str ∘ (t2Functor L).map (TypeCat.ofHom φ) :=
  ⟨fun h ⟨x, f⟩ ↦ h x f, fun h x f ↦ h (x, f)⟩

/-- $(T_2, T_3)$-dialgebras and their lax homomorphisms form a category (`DIA`, `Proposition 5.7`,
`\label{T_2c}`). -/
instance instCategory {L : Type u} [CompleteLattice L] : Category (T2T3Dialgebra.{u} L) where
  Hom := Hom
  id X :=
    { toFun := id
      hom_le := fun x f ↦ by simp }
  comp φ ψ :=
    { toFun := ψ.toFun ∘ φ.toFun
      hom_le := fun x f ↦ by
        rw [zadehPush_comp]
        exact (φ.hom_le x f).trans (ψ.hom_le (φ.toFun x) (zadehPush φ.toFun f)) }
  id_comp _ := Hom.ext rfl
  comp_id _ := Hom.ext rfl
  assoc _ _ _ := Hom.ext rfl

@[ext] lemma hom_ext {L : Type u} [CompleteLattice L] {X Y : T2T3Dialgebra.{u} L} {φ ψ : X ⟶ Y}
    (h : φ.toFun = ψ.toFun) : φ = ψ :=
  Hom.ext h

@[simp, grind =] lemma id_toFun {L : Type u} [CompleteLattice L] (X : T2T3Dialgebra.{u} L) :
    (𝟙 X : X ⟶ X).toFun = id := rfl

@[simp, grind =] lemma comp_toFun {L : Type u} [CompleteLattice L] {X Y Z : T2T3Dialgebra.{u} L}
    (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    (φ ≫ ψ).toFun = ψ.toFun ∘ φ.toFun := rfl

/-- The forgetful functor `T2T3Dialgebra L ⥤ Type u` sending a $(T_2, T_3)$-dialgebra to its
carrier. -/
@[expose] def forget (L : Type u) [CompleteLattice L] : T2T3Dialgebra.{u} L ⥤ Type u where
  obj X := X.carrier
  map φ := TypeCat.ofHom φ.toFun

@[simp, grind =] lemma forget_obj (L : Type u) [CompleteLattice L] (X : T2T3Dialgebra.{u} L) :
    (forget L).obj X = X.carrier := rfl

@[simp, grind =] lemma forget_map (L : Type u) [CompleteLattice L]
    {X Y : T2T3Dialgebra.{u} L} (φ : X ⟶ Y) :
    (forget L).map φ = TypeCat.ofHom φ.toFun := rfl

/-- Evaluation of `(T2T3Dialgebra.forget L).map φ` at `x : X.carrier`. -/
lemma forget_map_apply (L : Type u) [CompleteLattice L]
    {X Y : T2T3Dialgebra.{u} L} (φ : X ⟶ Y) (x : X.carrier) :
    (forget L).map φ x = φ.toFun x := rfl

end T2T3Dialgebra

/-- A $(T_2, T_3)$-dialgebra viewed as an object of the positively graded lax dialgebra category
`GradedT2T3Dialgebra L`, whose morphisms carry an existential grade `⊥ < l`. -/
@[ext] structure GradedT2T3Dialgebra (L : Type u) where
  /-- The underlying carrier set `X`. -/
  carrier : Type u
  /-- The dialgebra structure map `β_X : X × FuzzySet.LFuzzySet L X → L`. -/
  str : carrier × FuzzySet.LFuzzySet L carrier → L

/-- Views a `T2T3Dialgebra L` as an object of `GradedT2T3Dialgebra L`. -/
@[expose] def T2T3Dialgebra.toGraded {L : Type u} (X : T2T3Dialgebra.{u} L) :
    GradedT2T3Dialgebra.{u} L :=
  ⟨X.carrier, X.str⟩

namespace GradedT2T3Dialgebra

/-- Underlying ungraded `T2T3Dialgebra L` of a `GradedT2T3Dialgebra L`. -/
@[expose] def toT2T3Dialgebra {L : Type u} (X : GradedT2T3Dialgebra.{u} L) : T2T3Dialgebra.{u} L :=
  ⟨X.carrier, X.str⟩

@[simp] lemma toT2T3Dialgebra_toGraded {L : Type u} (X : T2T3Dialgebra.{u} L) :
    X.toGraded.toT2T3Dialgebra = X := rfl

@[simp] lemma toGraded_toT2T3Dialgebra {L : Type u} (X : GradedT2T3Dialgebra.{u} L) :
    X.toT2T3Dialgebra.toGraded = X := rfl

/-- A positively graded lax homomorphism `φ : X → Y` of $(T_2, T_3)$-dialgebras, witnessing the
existence of `l : L` with `⊥ < l` such that
`X.str (x, f) * l ≤ Y.str (toFun x, zadehPush toFun f)` for all `x` and `f`. -/
@[ext] structure Hom {L : Type u} [CompleteLattice L] [Mul L]
    (X Y : GradedT2T3Dialgebra.{u} L) where
  /-- The underlying function between carrier sets. -/
  toFun : X.carrier → Y.carrier
  /-- Existence of a strictly positive grade `⊥ < l` bounding the dialgebra laxity inequality. -/
  exists_grade : ∃ l : L, ⊥ < l ∧ ∀ (x : X.carrier) (f : FuzzySet.LFuzzySet L X.carrier),
    X.str (x, f) * l ≤ Y.str (toFun x, zadehPush toFun f)

/-- Over a nontrivial integral commutative quantale without bottom divisors,
`GradedT2T3Dialgebra L` forms a category under composition of functions and multiplication of
positive grades. -/
instance instCategory {L : Type u} [CompleteLattice L] [CommMonoid L] [IsQuantale L]
    [MultiplicativeLattice.IsIntegral L] [Fact (MultiplicativeLattice.IsDomain L)]
    [Nontrivial L] :
    Category (GradedT2T3Dialgebra.{u} L) where
  Hom := Hom
  id X :=
    { toFun := id
      exists_grade := ⟨1, bot_lt_one, fun x f ↦ by simp⟩ }
  comp φ ψ :=
    { toFun := ψ.toFun ∘ φ.toFun
      exists_grade := by
        obtain ⟨l₁, hl₁, hφ⟩ := φ.exists_grade
        obtain ⟨l₂, hl₂, hψ⟩ := ψ.exists_grade
        refine ⟨l₁ * l₂, bot_lt_mul' hl₁ hl₂, fun x f ↦ ?_⟩
        rw [zadehPush_comp, ← mul_assoc]
        exact (mul_le_mul_left (hφ x f) l₂).trans (hψ (φ.toFun x) (zadehPush φ.toFun f)) }

section CategoryAPI

variable {L : Type u} [CompleteLattice L] [CommMonoid L] [IsQuantale L]
  [MultiplicativeLattice.IsIntegral L] [Fact (MultiplicativeLattice.IsDomain L)] [Nontrivial L]

@[ext] lemma hom_ext {X Y : GradedT2T3Dialgebra.{u} L} {φ ψ : X ⟶ Y} (h : φ.toFun = ψ.toFun) :
    φ = ψ :=
  Hom.ext h

@[simp, grind =] lemma id_toFun (X : GradedT2T3Dialgebra.{u} L) : (𝟙 X : X ⟶ X).toFun = id := rfl

@[simp, grind =] lemma comp_toFun {X Y Z : GradedT2T3Dialgebra.{u} L} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    (φ ≫ ψ).toFun = ψ.toFun ∘ φ.toFun := rfl

end CategoryAPI

/-- The forgetful functor `GradedT2T3Dialgebra L ⥤ Type u`. -/
@[expose] def forget (L : Type u) [CompleteLattice L] [CommMonoid L] [IsQuantale L]
    [MultiplicativeLattice.IsIntegral L] [Fact (MultiplicativeLattice.IsDomain L)]
    [Nontrivial L] :
    GradedT2T3Dialgebra.{u} L ⥤ Type u where
  obj X := X.carrier
  map φ := TypeCat.ofHom φ.toFun

end GradedT2T3Dialgebra

/-- Canonical faithful functor embedding ungraded `T2T3Dialgebra L` into `GradedT2T3Dialgebra L`
at unit grade `l = 1`. -/
def diaToGradedFunctor (L : Type u) [CompleteLattice L] [CommMonoid L] [IsQuantale L]
    [MultiplicativeLattice.IsIntegral L] [Fact (MultiplicativeLattice.IsDomain L)]
    [Nontrivial L] :
    T2T3Dialgebra.{u} L ⥤ GradedT2T3Dialgebra.{u} L where
  obj X := X.toGraded
  map φ :=
    { toFun := φ.toFun
      exists_grade := ⟨1, bot_lt_one, fun x f ↦ (mul_one _).le.trans (φ.hom_le x f)⟩ }
  map_id _ := GradedT2T3Dialgebra.Hom.ext rfl
  map_comp _ _ := GradedT2T3Dialgebra.Hom.ext rfl

/-! ### 3. Currying, Uncurrying, and Zadeh Injectivity/Surjectivity Transfer -/

/-- Uncurries a $T_1$-coalgebra `(X, α_X)` into the $(T_2, T_3)$-dialgebra `(X, β_{α_X})` given by
`β_{α_X}(x, f) = α_X(x)(f)` (`Section 5`, Construction (i)). -/
@[expose] def T1Coalgebra.toDialgebra {L : Type u} (X : T1Coalgebra.{u} L) : T2T3Dialgebra.{u} L :=
  ⟨X.carrier, fun p ↦ X.str p.1 p.2⟩

/-- Definitional unfolding of `T1Coalgebra.toDialgebra`. -/
lemma T1Coalgebra.toDialgebra_def {L : Type u} (X : T1Coalgebra.{u} L) :
    X.toDialgebra = ⟨X.carrier, fun p ↦ X.str p.1 p.2⟩ := rfl

@[simp, grind =] lemma T1Coalgebra.toDialgebra_carrier {L : Type u} (X : T1Coalgebra.{u} L) :
    X.toDialgebra.carrier = X.carrier := rfl

@[simp, grind =] lemma T1Coalgebra.toDialgebra_str {L : Type u} (X : T1Coalgebra.{u} L)
    (p : X.carrier × FuzzySet.LFuzzySet L X.carrier) :
    X.toDialgebra.str p = X.str p.1 p.2 := rfl

/-- Curries a $(T_2, T_3)$-dialgebra `(X, β_X)` into the $T_1$-coalgebra `(X, α_{β_X})` given by
`α_{β_X}(x)(f) = β_X(x, f)` (`Section 5`, Construction (ii)). -/
@[expose] def T2T3Dialgebra.toCoalgebra {L : Type u} (X : T2T3Dialgebra.{u} L)
  : T1Coalgebra.{u} L :=
  ⟨X.carrier, fun x f ↦ X.str (x, f)⟩

/-- Definitional unfolding of `T2T3Dialgebra.toCoalgebra`. -/
lemma T2T3Dialgebra.toCoalgebra_def {L : Type u} (X : T2T3Dialgebra.{u} L) :
    X.toCoalgebra = ⟨X.carrier, fun x f ↦ X.str (x, f)⟩ := rfl

@[simp, grind =] lemma T2T3Dialgebra.toCoalgebra_carrier {L : Type u} (X : T2T3Dialgebra.{u} L) :
    X.toCoalgebra.carrier = X.carrier := rfl

@[simp, grind =] lemma T2T3Dialgebra.toCoalgebra_str {L : Type u} (X : T2T3Dialgebra.{u} L)
    (x : X.carrier) (f : FuzzySet.LFuzzySet L X.carrier) :
    X.toCoalgebra.str x f = X.str (x, f) := rfl

/-- Currying after uncurrying on `T1Coalgebra L` is the identity. -/
@[simp] theorem T1Coalgebra.toCoalgebra_toDialgebra {L : Type u} (X : T1Coalgebra.{u} L) :
    X.toDialgebra.toCoalgebra = X := rfl

/-- Uncurrying after currying on `T2T3Dialgebra L` is the identity. -/
@[simp] theorem T2T3Dialgebra.toDialgebra_toCoalgebra {L : Type u} (X : T2T3Dialgebra.{u} L) :
    X.toCoalgebra.toDialgebra = X := rfl

/-- Object-level bijection between $T_1$-coalgebras and $(T_2, T_3)$-dialgebras given by
uncurrying and currying structure maps. -/
@[expose] def coaEquivDiaObj (L : Type u) : T1Coalgebra.{u} L ≃ T2T3Dialgebra.{u} L where
  toFun := T1Coalgebra.toDialgebra
  invFun := T2T3Dialgebra.toCoalgebra
  left_inv := T1Coalgebra.toCoalgebra_toDialgebra
  right_inv := T2T3Dialgebra.toDialgebra_toCoalgebra

@[simp] lemma coaEquivDiaObj_apply {L : Type u} (X : T1Coalgebra.{u} L) :
    coaEquivDiaObj L X = X.toDialgebra := rfl

@[simp] lemma coaEquivDiaObj_symm_apply {L : Type u} (X : T2T3Dialgebra.{u} L) :
    (coaEquivDiaObj L).symm X = X.toCoalgebra := rfl

/-- Uncurries a graded $T_1$-coalgebra into a graded $(T_2, T_3)$-dialgebra. -/
@[expose] def GradedT1Coalgebra.toGradedDialgebra {L : Type u} (X : GradedT1Coalgebra.{u} L) :
    GradedT2T3Dialgebra.{u} L :=
  ⟨X.carrier, fun p ↦ X.str p.1 p.2⟩

@[simp, grind =] lemma GradedT1Coalgebra.toGradedDialgebra_carrier {L : Type u}
    (X : GradedT1Coalgebra.{u} L) :
    X.toGradedDialgebra.carrier = X.carrier := rfl

@[simp, grind =] lemma GradedT1Coalgebra.toGradedDialgebra_str {L : Type u}
    (X : GradedT1Coalgebra.{u} L) (p : X.carrier × FuzzySet.LFuzzySet L X.carrier) :
    X.toGradedDialgebra.str p = X.str p.1 p.2 := rfl

/-- Curries a graded $(T_2, T_3)$-dialgebra into a graded $T_1$-coalgebra. -/
@[expose] def GradedT2T3Dialgebra.toGradedCoalgebra {L : Type u} (X : GradedT2T3Dialgebra.{u} L) :
    GradedT1Coalgebra.{u} L :=
  ⟨X.carrier, fun x f ↦ X.str (x, f)⟩

@[simp, grind =] lemma GradedT2T3Dialgebra.toGradedCoalgebra_carrier {L : Type u}
    (X : GradedT2T3Dialgebra.{u} L) :
    X.toGradedCoalgebra.carrier = X.carrier := rfl

@[simp, grind =] lemma GradedT2T3Dialgebra.toGradedCoalgebra_str {L : Type u}
    (X : GradedT2T3Dialgebra.{u} L) (x : X.carrier) (f : FuzzySet.LFuzzySet L X.carrier) :
    X.toGradedCoalgebra.str x f = X.str (x, f) := rfl

@[simp] theorem GradedT1Coalgebra.toGradedCoalgebra_toGradedDialgebra {L : Type u}
    (X : GradedT1Coalgebra.{u} L) :
    X.toGradedDialgebra.toGradedCoalgebra = X := rfl

@[simp] theorem GradedT2T3Dialgebra.toGradedDialgebra_toGradedCoalgebra {L : Type u}
    (X : GradedT2T3Dialgebra.{u} L) :
    X.toGradedCoalgebra.toGradedDialgebra = X := rfl

/-- Every `COA`-morphism `φ : X ⟶ Y` whose Zadeh forward extension `zadehPush φ.toFun` is
injective induces a `DIA`-morphism `X.toDialgebra ⟶ Y.toDialgebra` with the same underlying
function (`Proposition 5.11`). -/
@[expose] def T1Coalgebra.Hom.toDialgebraHomOfInjective {L : Type u} [CompleteLattice L]
    {X Y : T1Coalgebra.{u} L} (φ : X ⟶ Y)
    (hinj : Function.Injective (zadehPush (L := L) φ.toFun)) :
    X.toDialgebra ⟶ Y.toDialgebra where
  toFun := φ.toFun
  hom_le x f := by
    have hpull : zadehPull φ.toFun (zadehPush φ.toFun f) = f :=
      zadehPull_zadehPush_of_injective_zadehPush hinj f
    simpa [hpull] using φ.hom_le x (zadehPush φ.toFun f)

@[simp, grind =] lemma T1Coalgebra.Hom.toDialgebraHomOfInjective_toFun {L : Type u}
    [CompleteLattice L] {X Y : T1Coalgebra.{u} L} (φ : X ⟶ Y)
    (hinj : Function.Injective (zadehPush (L := L) φ.toFun)) :
    (φ.toDialgebraHomOfInjective hinj).toFun = φ.toFun := rfl

/-- Every `DIA`-morphism `φ : X ⟶ Y` whose Zadeh forward extension `zadehPush φ.toFun` is
surjective induces a `COA`-morphism `X.toCoalgebra ⟶ Y.toCoalgebra` with the same underlying
function (`Proposition 5.12`). -/
@[expose] def T2T3Dialgebra.Hom.toCoalgebraHomOfSurjective {L : Type u} [CompleteLattice L]
    {X Y : T2T3Dialgebra.{u} L} (φ : X ⟶ Y)
    (hsurj : Function.Surjective (zadehPush (L := L) φ.toFun)) :
    X.toCoalgebra ⟶ Y.toCoalgebra where
  toFun := φ.toFun
  hom_le x g :=
    (φ.hom_le x (zadehPull φ.toFun g)).trans_eq
      (congr_arg (fun h ↦ Y.str (φ.toFun x, h))
        (zadehPush_zadehPull_of_surjective_zadehPush hsurj g))

@[simp, grind =] lemma T2T3Dialgebra.Hom.toCoalgebraHomOfSurjective_toFun {L : Type u}
    [CompleteLattice L] {X Y : T2T3Dialgebra.{u} L} (φ : X ⟶ Y)
    (hsurj : Function.Surjective (zadehPush (L := L) φ.toFun)) :
    (φ.toCoalgebraHomOfSurjective hsurj).toFun = φ.toFun := rfl

end

end Papers.arxiv_2212_08520

module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aloïs Rosset, Helle Hvid Hansen, and Jörg Endrullis, "Algebraic Presentation of Semifree
Monads", arXiv:2205.05392 (v1), https://arxiv.org/abs/2205.05392. Original paper copyright (c)
2022 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, statements, and proofs translated and formalized in Lean
4; no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Endofunctor.Algebra
public import Mathlib.CategoryTheory.Limits.Preorder
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.CategoryTheory.Limits.Unit
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Papers.arxiv_2205_05392.MonadsAndSemialgebras

import Mathlib.CategoryTheory.EqToHom
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.CategoryTheory.Limits.Types.Limits

/-!
# Ideal Monads and the Semifree Comonad

Formalization under standard Lean axioms of Section 5 (ideal monads, semifree monads as ideal
monads, the algebra correspondence for ideal monads, non-pointedness of the semifree monad
endofunctor, and the comonad structure on the semifree construction) of Aloïs Rosset, Helle Hvid
Hansen, and Jörg Endrullis, *Algebraic Presentation of Semifree Monads* (`arXiv:2205.05392v1`).

## Main declarations

- **Ideal monads**: `IdealMonad`, `IdealMonad.toMonad`, `IdealMonad.restrict_iff_mu_eq`,
  `IdealMonad.μ_app_eq`, `semifreeIdealMonad`.
- **Algebras of ideal monads**: `IdealMonad.idealAlgebraProp`, `idealAlgebraForget`,
  `idealMonadAlgebraConcreteIso`, `idealMonadAlgebraEquiv`,
  `semifreeIdealMonad_idealAlgebraProp_iff`.
- **Non-pointedness of the semifree endofunctor**: `IsPointedEndofunctor`,
  `isPointed_semifreeMonadFunctor_of_isThin`, `semifreeMonadFunctor_isPointed_punit`,
  `semifreeMonadFunctor_isPointed_bool`, `terminalMonad`, `terminalMonadHom_semifree_app`,
  `isEmpty_terminalMonad_hom_semifree`, `not_isPointed_semifreeMonadFunctor`,
  `not_isPointed_semifreeMonadFunctor_type`.
- **Comonad structure on the semifree construction**: `semifreeMonadComonad`,
  `semifreeMonadFunctor_isCopointed`.

## Source correspondence

- `main.tex` (`arXiv:2205.05392v1`, Section 5, L1701–1825) and
  `appendix.tex` (L1130–1663):
  - Ideal monads (`\label{def:ideal_monad}`, Equations `(13)`–`(14)`, L1716–1736):
    `IdealMonad`, `IdealMonad.toMonad`, `IdealMonad.restrict_iff_mu_eq`, `IdealMonad.μ_app_eq`.
  - Example: semifree monads are ideal (L1755–1765): `semifreeIdealMonad`.
  - Algebras of ideal monads (`\label{lem:analogue_semialgebra_algebra_for_ideal_monads}`,
    Equation `(15)`, L1777–1791; `appendix.tex` L1134–1241):
    `IdealMonad.idealAlgebraProp`, `idealAlgebraForget`, `idealMonadAlgebraConcreteIso`,
    `idealMonadAlgebraEquiv`, `semifreeIdealMonad_idealAlgebraProp_iff`.
  - Non-pointedness of `(-)^s` (`\label{lem:semifree_construction_not_pointed_endofunctor}`,
    L1802–1804; `appendix.tex` L1246–1329): counterexamples
    `semifreeMonadFunctor_isPointed_punit`, `semifreeMonadFunctor_isPointed_bool`, and sharp
    repaired theorems `not_isPointed_semifreeMonadFunctor`,
    `not_isPointed_semifreeMonadFunctor_type`.
  - Comonad structure on `(-)^s` (`\label{lem:copointed_endofunctor}`, L1806–1816;
    `appendix.tex` L1331–1663): `semifreeMonadComonad`, `semifreeMonadFunctor_isCopointed`.

## Formalization Notes

- In `arXiv:2205.05392v1`, Lemma `\label{lem:semifree_construction_not_pointed_endofunctor}`
  (`main.tex` L1802–1804) states that `(-)^s` is not pointed for every category `C` with finite
  coproducts, while the proof in `appendix.tex` (L1246–1329) argues in `Set` using the terminal
  monad and disjointness of `inl` and `inr`. Over an arbitrary category with finite coproducts
  the unqualified statement does not hold: on any thin category with binary coproducts, such as
  `Discrete PUnit` or the two-object preorder category `Bool` (which has finite coproducts, a
  terminal object, and two non-isomorphic objects `false ≇ true`), `(-)^s` is pointed
  (`semifreeMonadFunctor_isPointed_punit`, `semifreeMonadFunctor_isPointed_bool`). Adding a
  terminal object and an object `X` with `coprod.inl ≠ terminal.from X ≫ coprod.inr` yields the
  sharp general theorem `not_isPointed_semifreeMonadFunctor` and its specialization
  `not_isPointed_semifreeMonadFunctor_type` to `Type u₁`.
-/

@[expose] public section

namespace Papers.arxiv_2205_05392

open CategoryTheory CategoryTheory.Limits

universe v₁ v₂ u₁ u₂

/-! ### Ideal Monads -/

/-- An ideal monad `(T, η, μ, T₀, m₀)` on a category `C` with binary coproducts consists of an
endofunctor `idealFunctor : C ⥤ C`, a monad structure on `semifreeEndofunctor idealFunctor`
with unit `coprod.inl` and multiplication `μ`, and a natural transformation
`m₀ : semifreeEndofunctor idealFunctor ⋙ idealFunctor ⟶ idealFunctor` to which `μ` restricts
along `coprod.inr`. -/
structure IdealMonad (C : Type u₁) [Category.{v₁} C] [HasBinaryCoproducts C] :
    Type max u₁ v₁ where
  /-- The ideal endofunctor `T₀ : C ⥤ C`. -/
  idealFunctor : C ⥤ C
  /-- The monad multiplication `μ : (Id + T₀) ∘ (Id + T₀) ⟶ Id + T₀`. -/
  μ : semifreeEndofunctor idealFunctor ⋙ semifreeEndofunctor idealFunctor ⟶
      semifreeEndofunctor idealFunctor
  /-- Associativity of the monad multiplication `μ`. -/
  assoc (X : C) :
    (semifreeEndofunctor idealFunctor).map (μ.app X) ≫ μ.app X =
      μ.app ((semifreeEndofunctor idealFunctor).obj X) ≫ μ.app X := by cat_disch
  /-- Left unit law for `coprod.inl` and `μ`. -/
  left_unit (X : C) :
    (coprod.inl : X ⨿ idealFunctor.obj X ⟶
        (X ⨿ idealFunctor.obj X) ⨿ idealFunctor.obj (X ⨿ idealFunctor.obj X)) ≫ μ.app X =
      𝟙 (X ⨿ idealFunctor.obj X) := by cat_disch
  /-- Right unit law for `coprod.inl` and `μ`. -/
  right_unit (X : C) :
    coprod.map (coprod.inl : X ⟶ X ⨿ idealFunctor.obj X)
        (idealFunctor.map (coprod.inl : X ⟶ X ⨿ idealFunctor.obj X)) ≫ μ.app X =
      𝟙 (X ⨿ idealFunctor.obj X) := by cat_disch
  /-- The restricted multiplication `m₀ : T₀ ∘ (Id + T₀) ⟶ T₀`. -/
  m₀ : semifreeEndofunctor idealFunctor ⋙ idealFunctor ⟶ idealFunctor
  /-- The restriction square `inr ≫ μ = m₀ ≫ inr`. -/
  restrict (X : C) :
    (coprod.inr : idealFunctor.obj (X ⨿ idealFunctor.obj X) ⟶
        (X ⨿ idealFunctor.obj X) ⨿ idealFunctor.obj (X ⨿ idealFunctor.obj X)) ≫ μ.app X =
      m₀.app X ≫ (coprod.inr : idealFunctor.obj X ⟶ X ⨿ idealFunctor.obj X)

attribute [reassoc (attr := simp)] IdealMonad.left_unit IdealMonad.right_unit IdealMonad.restrict

namespace IdealMonad

/-- The underlying monad `(semifreeEndofunctor I.idealFunctor, coprod.inl, I.μ)` of an
ideal monad `I`. -/
@[implicit_reducible]
noncomputable def toMonad {C : Type u₁} [Category.{v₁} C] [HasBinaryCoproducts C]
    (I : IdealMonad C) : Monad C where
  toFunctor := semifreeEndofunctor I.idealFunctor
  η :=
    { app := fun _ => coprod.inl
      naturality := fun _ _ _ => by
        dsimp
        simp }
  μ := I.μ
  assoc := I.assoc
  left_unit := I.left_unit
  right_unit := I.right_unit

/-- The underlying endofunctor of `I.toMonad` is `semifreeEndofunctor I.idealFunctor`. -/
@[simp]
theorem toMonad_toFunctor {C : Type u₁} [Category.{v₁} C] [HasBinaryCoproducts C]
    (I : IdealMonad C) : I.toMonad.toFunctor = semifreeEndofunctor I.idealFunctor :=
  rfl

/-- Evaluation of `I.toMonad` on an object `X : C`. -/
@[simp]
theorem toMonad_obj {C : Type u₁} [Category.{v₁} C] [HasBinaryCoproducts C]
    (I : IdealMonad C) (X : C) : I.toMonad.obj X = (X ⨿ I.idealFunctor.obj X) :=
  rfl

/-- Action of `I.toMonad` on a morphism `f : X ⟶ Y`. -/
@[simp]
theorem toMonad_map {C : Type u₁} [Category.{v₁} C] [HasBinaryCoproducts C]
    (I : IdealMonad C) {X Y : C} (f : X ⟶ Y) :
    I.toMonad.map f = coprod.map f (I.idealFunctor.map f) :=
  rfl

/-- The component at `X` of the unit of `I.toMonad` is `coprod.inl`. -/
@[simp]
theorem toMonad_η_app {C : Type u₁} [Category.{v₁} C] [HasBinaryCoproducts C]
    (I : IdealMonad C) (X : C) : I.toMonad.η.app X = coprod.inl :=
  rfl

/-- The component at `X` of the multiplication of `I.toMonad` is `I.μ.app X`. -/
@[simp]
theorem toMonad_μ_app {C : Type u₁} [Category.{v₁} C] [HasBinaryCoproducts C]
    (I : IdealMonad C) (X : C) : I.toMonad.μ.app X = I.μ.app X :=
  rfl

/-- Given an endofunctor `T₀ : C ⥤ C`, a multiplication `μ` on `semifreeEndofunctor T₀`
satisfying the left unit law with `coprod.inl`, and a natural transformation
`m₀ : semifreeEndofunctor T₀ ⋙ T₀ ⟶ T₀`, the restriction square `inr ≫ μ = m₀ ≫ inr`
commutes for all `X` if and only if `μ_X = [𝟙, m_{0,X} ≫ inr]` for all `X`. -/
theorem restrict_iff_mu_eq {C : Type u₁} [Category.{v₁} C] [HasBinaryCoproducts C]
    {T₀ : C ⥤ C}
    (μ : semifreeEndofunctor T₀ ⋙ semifreeEndofunctor T₀ ⟶ semifreeEndofunctor T₀)
    (hleft : ∀ X : C,
      (coprod.inl : X ⨿ T₀.obj X ⟶
          (X ⨿ T₀.obj X) ⨿ T₀.obj (X ⨿ T₀.obj X)) ≫ μ.app X = 𝟙 (X ⨿ T₀.obj X))
    (m₀ : semifreeEndofunctor T₀ ⋙ T₀ ⟶ T₀) :
    (∀ X : C,
      (coprod.inr : T₀.obj (X ⨿ T₀.obj X) ⟶
          (X ⨿ T₀.obj X) ⨿ T₀.obj (X ⨿ T₀.obj X)) ≫ μ.app X =
        m₀.app X ≫ (coprod.inr : T₀.obj X ⟶ X ⨿ T₀.obj X)) ↔
      (∀ X : C, μ.app X = coprod.desc (𝟙 (X ⨿ T₀.obj X)) (m₀.app X ≫ coprod.inr)) := by
  constructor
  · intro hRestr X
    apply coprod.hom_ext
    · rw [coprod.inl_desc]
      exact hleft X
    · rw [coprod.inr_desc]
      exact hRestr X
  · intro hMu X
    rw [hMu X, coprod.inr_desc]

/-- The multiplication of an ideal monad `I` is uniquely determined by `I.m₀` via
`I.μ.app X = coprod.desc (𝟙 (X ⨿ I.idealFunctor.obj X)) (I.m₀.app X ≫ coprod.inr)`. -/
theorem μ_app_eq {C : Type u₁} [Category.{v₁} C] [HasBinaryCoproducts C]
    (I : IdealMonad C) (X : C) :
    I.μ.app X = coprod.desc (𝟙 (X ⨿ I.idealFunctor.obj X)) (I.m₀.app X ≫ coprod.inr) :=
  (restrict_iff_mu_eq I.μ I.left_unit I.m₀).mp I.restrict X

end IdealMonad

/-! ### Semifree Monads Are Ideal -/

/-- Every semifree monad `semifreeMonad M` carries a canonical ideal monad structure with
ideal endofunctor `M` and restricted multiplication `M [η, 𝟙] ≫ μ`. -/
@[implicit_reducible]
noncomputable def semifreeIdealMonad {C : Type u₁} [Category.{v₁} C] [HasBinaryCoproducts C]
    (M : Monad C) : IdealMonad C where
  idealFunctor := (M : C ⥤ C)
  μ := (semifreeMonad M).μ
  assoc := (semifreeMonad M).assoc
  left_unit := (semifreeMonad M).left_unit
  right_unit := (semifreeMonad M).right_unit
  m₀ :=
    { app := fun X => M.map (coprod.desc (M.η.app X) (𝟙 (M.obj X))) ≫ M.μ.app X
      naturality := fun {X Y} f => by
        simp only [Functor.comp_map, semifreeEndofunctor_map]
        have hDesc : coprod.map f (M.map f) ≫ coprod.desc (M.η.app Y) (𝟙 (M.obj Y)) =
            coprod.desc (M.η.app X) (𝟙 (M.obj X)) ≫ M.map f := by
          apply coprod.hom_ext
          · simpa using M.η.naturality f
          · simp
        have hMu := M.μ.naturality f
        dsimp only [Functor.comp_map] at hMu
        rw [← M.map_comp_assoc, hDesc, M.map_comp_assoc, hMu, Category.assoc]
        rfl }
  restrict := fun X => by
    simp only [semifreeMonad_μ_app, coprod.inr_desc, Category.assoc]
    rfl

/-- The ideal endofunctor of `semifreeIdealMonad M` is the underlying functor of `M`. -/
@[simp]
theorem semifreeIdealMonad_idealFunctor {C : Type u₁} [Category.{v₁} C] [HasBinaryCoproducts C]
    (M : Monad C) : (semifreeIdealMonad M).idealFunctor = (M : C ⥤ C) :=
  rfl

/-- The component at `X` of the restricted multiplication of `semifreeIdealMonad M`. -/
@[simp]
theorem semifreeIdealMonad_m₀_app {C : Type u₁} [Category.{v₁} C] [HasBinaryCoproducts C]
    (M : Monad C) (X : C) :
    (semifreeIdealMonad M).m₀.app X =
      M.map (coprod.desc (M.η.app X) (𝟙 (M.obj X))) ≫ M.μ.app X :=
  rfl

/-- The underlying monad of `semifreeIdealMonad M` is definitionally `semifreeMonad M`. -/
@[simp]
theorem semifreeIdealMonad_toMonad {C : Type u₁} [Category.{v₁} C] [HasBinaryCoproducts C]
    (M : Monad C) : (semifreeIdealMonad M).toMonad = semifreeMonad M :=
  rfl

/-! ### Algebras of Ideal Monads -/

/-- The object property on functor algebras `Endofunctor.Algebra I.idealFunctor` cutting out
those `a : T₀ X ⟶ X` satisfying the ideal-algebra associativity square
`m_{0,X} ≫ a = T₀ [𝟙_X, a] ≫ a`. -/
def IdealMonad.idealAlgebraProp {C : Type u₁} [Category.{v₁} C] [HasBinaryCoproducts C]
    (I : IdealMonad C) : ObjectProperty (Endofunctor.Algebra I.idealFunctor) :=
  fun X => I.m₀.app X.a ≫ X.str = I.idealFunctor.map (coprod.desc (𝟙 X.a) X.str) ≫ X.str

/-- Unfolding characterization of `I.idealAlgebraProp X`. -/
@[simp]
theorem IdealMonad.idealAlgebraProp_iff {C : Type u₁} [Category.{v₁} C] [HasBinaryCoproducts C]
    (I : IdealMonad C) (X : Endofunctor.Algebra I.idealFunctor) :
    I.idealAlgebraProp X ↔
      I.m₀.app X.a ≫ X.str = I.idealFunctor.map (coprod.desc (𝟙 X.a) X.str) ≫ X.str :=
  Iff.rfl

/-- The forgetful functor from the full subcategory of ideal `I.idealFunctor`-algebras to `C`. -/
def idealAlgebraForget {C : Type u₁} [Category.{v₁} C] [HasBinaryCoproducts C]
    (I : IdealMonad C) : I.idealAlgebraProp.FullSubcategory ⥤ C :=
  I.idealAlgebraProp.ι ⋙ Endofunctor.Algebra.forget I.idealFunctor

/-- Evaluation of `idealAlgebraForget I` on an object. -/
@[simp]
theorem idealAlgebraForget_obj {C : Type u₁} [Category.{v₁} C] [HasBinaryCoproducts C]
    (I : IdealMonad C) (X : I.idealAlgebraProp.FullSubcategory) :
    (idealAlgebraForget I).obj X = X.obj.a :=
  rfl

/-- Action of `idealAlgebraForget I` on a morphism. -/
@[simp]
theorem idealAlgebraForget_map {C : Type u₁} [Category.{v₁} C] [HasBinaryCoproducts C]
    (I : IdealMonad C) {X Y : I.idealAlgebraProp.FullSubcategory} (f : X ⟶ Y) :
    (idealAlgebraForget I).map f = f.hom.f :=
  rfl

private lemma idealMonadAlgebra_a_eq_desc {C : Type u₁} [Category.{v₁} C] [HasBinaryCoproducts C]
    (I : IdealMonad C) (Y : I.toMonad.Algebra) :
    Y.a = coprod.desc (𝟙 Y.A)
      ((coprod.inr : I.idealFunctor.obj Y.A ⟶ Y.A ⨿ I.idealFunctor.obj Y.A) ≫ Y.a) := by
  apply coprod.hom_ext
  · simpa [coprod.inl_desc] using Y.unit
  · simp

/-- The concrete isomorphism between the Eilenberg–Moore category `I.toMonad.Algebra` of an
ideal monad `I` and the full subcategory `I.idealAlgebraProp.FullSubcategory` of functor
`I.idealFunctor`-algebras satisfying the ideal-algebra associativity square. -/
noncomputable def idealMonadAlgebraConcreteIso {C : Type u₁} [Category.{v₁} C]
    [HasBinaryCoproducts C] (I : IdealMonad C) :
    ConcreteCategoryIso I.toMonad.forget (idealAlgebraForget I) where
  hom :=
    { obj := fun Y =>
        { obj :=
            { a := Y.A
              str := (coprod.inr : I.idealFunctor.obj Y.A ⟶
                Y.A ⨿ I.idealFunctor.obj Y.A) ≫ Y.a }
          property := by
            have hDesc := idealMonadAlgebra_a_eq_desc I Y
            have hAssoc := congrArg
              (fun k : (Y.A ⨿ I.idealFunctor.obj Y.A) ⨿
                  I.idealFunctor.obj (Y.A ⨿ I.idealFunctor.obj Y.A) ⟶ Y.A =>
                (coprod.inr : I.idealFunctor.obj (Y.A ⨿ I.idealFunctor.obj Y.A) ⟶ _) ≫ k)
              Y.assoc
            simp only [IdealMonad.toMonad_μ_app, IdealMonad.toMonad_map,
              IdealMonad.restrict_assoc, coprod.inr_map_assoc] at hAssoc
            rw [IdealMonad.idealAlgebraProp_iff]
            dsimp
            rw [← hDesc]
            exact hAssoc }
      map := fun {Y₁ Y₂} g =>
        ObjectProperty.homMk
          { f := g.f
            h := by
              have hg := congrArg
                (fun k : Y₁.A ⨿ I.idealFunctor.obj Y₁.A ⟶ Y₂.A => coprod.inr ≫ k) g.h
              simpa [Category.assoc] using hg } }
  inv :=
    { obj := fun X =>
        { A := X.obj.a
          a := coprod.desc (𝟙 X.obj.a) X.obj.str
          unit := by simp
          assoc := by
            simp only [IdealMonad.toMonad_obj, IdealMonad.toMonad_μ_app, IdealMonad.toMonad_map]
            apply coprod.hom_ext
            · rw [IdealMonad.left_unit_assoc, coprod.inl_map_assoc]
              simp
            · rw [IdealMonad.restrict_assoc, coprod.inr_desc, coprod.inr_map_assoc, coprod.inr_desc]
              exact X.property }
      map := fun {X₁ X₂} g =>
        { f := g.hom.f
          h := by
            simp only [IdealMonad.toMonad_obj, IdealMonad.toMonad_map]
            apply coprod.hom_ext
            · simp
            · simp [g.hom.h] } }
  hom_inv_id :=
    Functor.ext_of_iso
      (NatIso.ofComponents
        (fun Y => Monad.Algebra.isoMk (Iso.refl _) (by
          dsimp
          rw [I.idealFunctor.map_id, coprod.map_id_id, Category.id_comp, Category.comp_id]
          exact idealMonadAlgebra_a_eq_desc I Y))
        (fun g => by
          ext
          simp))
      (fun Y => by
        cases Y with
        | mk A a unit assoc =>
          dsimp
          congr 1
          exact (idealMonadAlgebra_a_eq_desc I ⟨A, a, unit, assoc⟩).symm)
      (fun Y => by
        ext
        have hEq : ∀ {U V : I.toMonad.Algebra} (h : U = V),
            (eqToHom h).f = eqToHom (congrArg Monad.Algebra.A h) := fun h => by subst h; rfl
        rw [hEq]
        rfl)
  inv_hom_id :=
    Functor.ext_of_iso
      (NatIso.ofComponents
        (fun X => I.idealAlgebraProp.isoMk (Endofunctor.Algebra.isoMk (Iso.refl _) (by simp)))
        (fun g => by
          apply ObjectProperty.hom_ext
          ext
          simp))
      (fun X => by
        cases X with
        | mk alg prop =>
          cases alg with
          | mk a str =>
            apply ObjectProperty.FullSubcategory.ext
            dsimp
            congr 1
            simp)
      (fun X => by
        apply ObjectProperty.hom_ext
        ext
        have hEq : ∀ {U V : I.idealAlgebraProp.FullSubcategory} (h : U = V),
            (eqToHom h).hom.f = eqToHom (congrArg (fun Z => Z.obj.a) h) :=
          fun h => by subst h; rfl
        rw [hEq]
        rfl)
  forget_hom := rfl

/-- The carrier of `(idealMonadAlgebraConcreteIso I).hom.obj Y` is `Y.A`. -/
@[simp]
theorem idealMonadAlgebraConcreteIso_hom_obj_a {C : Type u₁} [Category.{v₁} C]
    [HasBinaryCoproducts C] (I : IdealMonad C) (Y : I.toMonad.Algebra) :
    ((idealMonadAlgebraConcreteIso I).hom.obj Y).obj.a = Y.A :=
  rfl

/-- The structure morphism of `(idealMonadAlgebraConcreteIso I).hom.obj Y` is `coprod.inr ≫ Y.a`. -/
@[simp]
theorem idealMonadAlgebraConcreteIso_hom_obj_str {C : Type u₁} [Category.{v₁} C]
    [HasBinaryCoproducts C] (I : IdealMonad C) (Y : I.toMonad.Algebra) :
    ((idealMonadAlgebraConcreteIso I).hom.obj Y).obj.str =
      (coprod.inr : I.idealFunctor.obj Y.A ⟶ Y.A ⨿ I.idealFunctor.obj Y.A) ≫ Y.a :=
  rfl

/-- The underlying morphism of `(idealMonadAlgebraConcreteIso I).hom.map g` is `g.f`. -/
@[simp]
theorem idealMonadAlgebraConcreteIso_hom_map_f {C : Type u₁} [Category.{v₁} C]
    [HasBinaryCoproducts C] (I : IdealMonad C) {Y₁ Y₂ : I.toMonad.Algebra} (g : Y₁ ⟶ Y₂) :
    ((idealMonadAlgebraConcreteIso I).hom.map g).hom.f = g.f :=
  rfl

/-- The carrier of `(idealMonadAlgebraConcreteIso I).inv.obj X` is `X.obj.a`. -/
@[simp]
theorem idealMonadAlgebraConcreteIso_inv_obj_A {C : Type u₁} [Category.{v₁} C]
    [HasBinaryCoproducts C] (I : IdealMonad C) (X : I.idealAlgebraProp.FullSubcategory) :
    ((idealMonadAlgebraConcreteIso I).inv.obj X).A = X.obj.a :=
  rfl

/-- The structure morphism of `(idealMonadAlgebraConcreteIso I).inv.obj X` is
`coprod.desc (𝟙 X.obj.a) X.obj.str`. -/
@[simp]
theorem idealMonadAlgebraConcreteIso_inv_obj_a {C : Type u₁} [Category.{v₁} C]
    [HasBinaryCoproducts C] (I : IdealMonad C) (X : I.idealAlgebraProp.FullSubcategory) :
    ((idealMonadAlgebraConcreteIso I).inv.obj X).a = coprod.desc (𝟙 X.obj.a) X.obj.str :=
  rfl

/-- The underlying morphism of `(idealMonadAlgebraConcreteIso I).inv.map g` is `g.hom.f`. -/
@[simp]
theorem idealMonadAlgebraConcreteIso_inv_map_f {C : Type u₁} [Category.{v₁} C]
    [HasBinaryCoproducts C] (I : IdealMonad C) {X₁ X₂ : I.idealAlgebraProp.FullSubcategory}
    (g : X₁ ⟶ X₂) : ((idealMonadAlgebraConcreteIso I).inv.map g).f = g.hom.f :=
  rfl

/-- The equivalence of categories `I.toMonad.Algebra ≌ I.idealAlgebraProp.FullSubcategory`
underlying `idealMonadAlgebraConcreteIso I`. -/
noncomputable def idealMonadAlgebraEquiv {C : Type u₁} [Category.{v₁} C]
    [HasBinaryCoproducts C] (I : IdealMonad C) :
    I.toMonad.Algebra ≌ I.idealAlgebraProp.FullSubcategory :=
  (idealMonadAlgebraConcreteIso I).toEquivalence

/-- For the ideal monad `semifreeIdealMonad M` associated to a monad `M`, an
`Endofunctor.Algebra (M : C ⥤ C)` satisfies the ideal-algebra associativity square if and only
if it satisfies the Eilenberg–Moore semialgebra associativity axiom. -/
theorem semifreeIdealMonad_idealAlgebraProp_iff {C : Type u₁} [Category.{v₁} C]
    [HasBinaryCoproducts C] (M : Monad C) (X : Endofunctor.Algebra (M : C ⥤ C)) :
    (semifreeIdealMonad M).idealAlgebraProp X ↔
      M.μ.app X.a ≫ X.str = (M : C ⥤ C).map X.str ≫ X.str := by
  rw [IdealMonad.idealAlgebraProp_iff]
  simp only [semifreeIdealMonad_m₀_app, semifreeIdealMonad_idealFunctor, Category.assoc]
  constructor
  · intro h
    have h' := congrArg
      (fun k : (M : C ⥤ C).obj (X.a ⨿ M.obj X.a) ⟶ X.a =>
        (M : C ⥤ C).map (coprod.inr : M.obj X.a ⟶ X.a ⨿ M.obj X.a) ≫ k) h
    rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, coprod.inr_desc, coprod.inr_desc,
      M.map_id, Category.id_comp] at h'
    exact h'
  · intro h
    let S : Semialgebra M := ⟨X.a, X.str, h⟩
    have hIdem : X.str ≫ M.η.app X.a ≫ X.str = X.str :=
      semialgebra_a_comp_eta_comp_a S
    have hDesc : coprod.desc (M.η.app X.a) (𝟙 (M.obj X.a)) ≫ X.str =
        coprod.desc (𝟙 X.a) X.str ≫ (M.η.app X.a ≫ X.str) := by
      apply coprod.hom_ext
      · simp
      · simpa using hIdem.symm
    calc
      M.map (coprod.desc (M.η.app X.a) (𝟙 (M.obj X.a))) ≫ M.μ.app X.a ≫ X.str
        = M.map (coprod.desc (M.η.app X.a) (𝟙 (M.obj X.a))) ≫ M.map X.str ≫ X.str := by
            rw [h]
      _ = M.map (coprod.desc (M.η.app X.a) (𝟙 (M.obj X.a)) ≫ X.str) ≫ X.str := by
            rw [← M.map_comp_assoc]
      _ = M.map (coprod.desc (𝟙 X.a) X.str ≫ (M.η.app X.a ≫ X.str)) ≫ X.str := by
            rw [hDesc]
      _ = M.map (coprod.desc (𝟙 X.a) X.str) ≫ M.map (M.η.app X.a) ≫ M.map X.str ≫ X.str := by
            simp only [M.map_comp, Category.assoc]
      _ = M.map (coprod.desc (𝟙 X.a) X.str) ≫ M.map (M.η.app X.a) ≫ M.μ.app X.a ≫ X.str := by
            rw [← h]
      _ = M.map (coprod.desc (𝟙 X.a) X.str) ≫ X.str := by
            rw [M.right_unit_assoc]

/-! ### Non-Pointedness of the Semifree Endofunctor -/

/-- An endofunctor `F : D ⥤ D` is pointed if it admits a natural transformation `𝟭 D ⟶ F`. -/
def IsPointedEndofunctor {D : Type u₂} [Category.{v₂} D] (F : D ⥤ D) : Prop :=
  Nonempty (𝟭 D ⟶ F)

/-- Unfolding characterization of `IsPointedEndofunctor F`. -/
@[simp]
theorem isPointedEndofunctor_iff {D : Type u₂} [Category.{v₂} D] (F : D ⥤ D) :
    IsPointedEndofunctor F ↔ Nonempty (𝟭 D ⟶ F) :=
  Iff.rfl

/-- On any thin category `C` with binary coproducts, `semifreeMonadFunctor C` is pointed,
with components given by `coprod.inr : M.obj X ⟶ X ⨿ M.obj X`. -/
theorem isPointed_semifreeMonadFunctor_of_isThin {C : Type u₁} [Category.{v₁} C]
    [HasBinaryCoproducts C] [Quiver.IsThin C] :
    IsPointedEndofunctor (semifreeMonadFunctor C) := by
  refine ⟨{
    app := fun M =>
      { app := fun _ => coprod.inr
        naturality := fun _ _ _ => Subsingleton.elim _ _
        app_η := fun _ => Subsingleton.elim _ _
        app_μ := fun _ => Subsingleton.elim _ _ }
    naturality := fun _ _ _ => by
      apply MonadHom.ext
      ext _
      exact Subsingleton.elim _ _ }⟩

/-- The single-object category `Discrete PUnit.{u₁ + 1}` has finite coproducts. -/
theorem hasFiniteCoproducts_punit : HasFiniteCoproducts (Discrete PUnit.{u₁ + 1}) :=
  inferInstance

/-- Counterexample showing that finite coproducts alone do not prevent `semifreeMonadFunctor`
from being pointed: on `Discrete PUnit.{u₁ + 1}`, `semifreeMonadFunctor` is pointed. -/
theorem semifreeMonadFunctor_isPointed_punit :
    IsPointedEndofunctor (semifreeMonadFunctor (Discrete PUnit.{u₁ + 1})) :=
  isPointed_semifreeMonadFunctor_of_isThin

/-- The two-object preorder category `Bool` (`false ≤ true`) has finite coproducts. -/
theorem hasFiniteCoproducts_bool : HasFiniteCoproducts Bool :=
  hasFiniteCoproducts_of_has_binary_and_initial

/-- The objects `false` and `true` are not isomorphic in the preorder category `Bool`. -/
theorem false_not_iso_true_bool : ¬ Nonempty ((false : Bool) ≅ true) := by
  rintro ⟨e⟩
  have h : (true : Bool) ≤ false := leOfHom e.inv
  exact Bool.noConfusion (h rfl)

/-- Non-degenerate counterexample showing that finite coproducts and a terminal object do not
prevent `semifreeMonadFunctor` from being pointed even in a category with two non-isomorphic
objects: on the preorder category `Bool`, `semifreeMonadFunctor Bool` is pointed. -/
theorem semifreeMonadFunctor_isPointed_bool :
    IsPointedEndofunctor (semifreeMonadFunctor Bool) :=
  isPointed_semifreeMonadFunctor_of_isThin

/-- The terminal monad on a category `C` with a terminal object `⊤_ C`, sending every object
to `⊤_ C` and every morphism to `𝟙 (⊤_ C)`. -/
@[implicit_reducible]
noncomputable def terminalMonad (C : Type u₁) [Category.{v₁} C] [HasTerminal C] : Monad C where
  toFunctor :=
    { obj := fun _ => ⊤_ C
      map := fun _ => 𝟙 (⊤_ C) }
  η :=
    { app := fun X => terminal.from X
      naturality := fun _ _ _ => by simp }
  μ :=
    { app := fun _ => 𝟙 (⊤_ C)
      naturality := fun _ _ _ => by simp }

/-- Evaluation of `terminalMonad C` on an object `X : C` is `⊤_ C`. -/
@[simp]
theorem terminalMonad_obj {C : Type u₁} [Category.{v₁} C] [HasTerminal C] (X : C) :
    (terminalMonad C).obj X = ⊤_ C :=
  rfl

/-- Action of `terminalMonad C` on a morphism `f : X ⟶ Y` is `𝟙 (⊤_ C)`. -/
@[simp]
theorem terminalMonad_map {C : Type u₁} [Category.{v₁} C] [HasTerminal C] {X Y : C} (f : X ⟶ Y) :
    (terminalMonad C).map f = 𝟙 (⊤_ C) :=
  rfl

/-- The component at `X` of the unit of `terminalMonad C` is `terminal.from X`. -/
@[simp]
theorem terminalMonad_η_app {C : Type u₁} [Category.{v₁} C] [HasTerminal C] (X : C) :
    (terminalMonad C).η.app X = terminal.from X :=
  rfl

/-- The component at `X` of the multiplication of `terminalMonad C` is `𝟙 (⊤_ C)`. -/
@[simp]
theorem terminalMonad_μ_app {C : Type u₁} [Category.{v₁} C] [HasTerminal C] (X : C) :
    (terminalMonad C).μ.app X = 𝟙 (⊤_ C) :=
  rfl

/-- On any category `C` with finite coproducts and a terminal object, any monad morphism
`τ : terminalMonad C ⟶ semifreeMonad (terminalMonad C)` has component `coprod.inr` at every
object `X : C`. -/
theorem terminalMonadHom_semifree_app {C : Type u₁} [Category.{v₁} C]
    [HasFiniteCoproducts C] [HasTerminal C]
    (τ : terminalMonad C ⟶ semifreeMonad (terminalMonad C)) (X : C) :
    τ.app X = (coprod.inr : ⊤_ C ⟶ X ⨿ ⊤_ C) := by
  have hBot : τ.app (⊥_ C) = (coprod.inr : ⊤_ C ⟶ (⊥_ C) ⨿ (⊤_ C)) := by
    have hDesc : coprod.desc (initial.to (⊤_ C)) (𝟙 (⊤_ C)) ≫
        (coprod.inr : ⊤_ C ⟶ (⊥_ C) ⨿ (⊤_ C)) = 𝟙 ((⊥_ C) ⨿ (⊤_ C)) := by
      apply coprod.hom_ext
      · exact initial.hom_ext _ _
      · simp
    calc
      τ.app (⊥_ C) = τ.app (⊥_ C) ≫ 𝟙 ((⊥_ C) ⨿ (⊤_ C)) := (Category.comp_id _).symm
      _ = τ.app (⊥_ C) ≫ coprod.desc (initial.to (⊤_ C)) (𝟙 (⊤_ C)) ≫ coprod.inr :=
          congrArg (τ.app (⊥_ C) ≫ ·) hDesc.symm
      _ = (τ.app (⊥_ C) ≫ coprod.desc (initial.to (⊤_ C)) (𝟙 (⊤_ C))) ≫ coprod.inr :=
          (Category.assoc _ _ _).symm
      _ = 𝟙 (⊤_ C) ≫ coprod.inr := by
          rw [terminal.hom_ext (τ.app (⊥_ C) ≫ coprod.desc (initial.to (⊤_ C)) (𝟙 (⊤_ C)))
            (𝟙 (⊤_ C))]
      _ = coprod.inr := Category.id_comp _
  have hNat := τ.naturality (initial.to X)
  simp only [terminalMonad_map, semifreeMonad_map, hBot] at hNat
  simpa using hNat

/-- If `C` has finite coproducts, a terminal object, and an object `X` with
`coprod.inl ≠ terminal.from X ≫ coprod.inr : X ⟶ X ⨿ ⊤_ C`, then there is no monad morphism
from `terminalMonad C` to `semifreeMonad (terminalMonad C)`. -/
theorem isEmpty_terminalMonad_hom_semifree {C : Type u₁} [Category.{v₁} C]
    [HasFiniteCoproducts C] [HasTerminal C] (X : C)
    (hX : (coprod.inl : X ⟶ X ⨿ ⊤_ C) ≠ terminal.from X ≫ coprod.inr) :
    IsEmpty (terminalMonad C ⟶ semifreeMonad (terminalMonad C)) :=
  ⟨fun τ => hX (by
    have hEta := τ.app_η X
    simp only [terminalMonad_η_app, semifreeMonad_η_app,
      terminalMonadHom_semifree_app τ X] at hEta
    exact hEta.symm)⟩

/-- If `C` has finite coproducts, a terminal object, and an object `X` with
`coprod.inl ≠ terminal.from X ≫ coprod.inr : X ⟶ X ⨿ ⊤_ C`, then the semifree endofunctor
`semifreeMonadFunctor C` is not pointed. -/
theorem not_isPointed_semifreeMonadFunctor {C : Type u₁} [Category.{v₁} C]
    [HasFiniteCoproducts C] [HasTerminal C] (X : C)
    (hX : (coprod.inl : X ⟶ X ⨿ ⊤_ C) ≠ terminal.from X ≫ coprod.inr) :
    ¬ IsPointedEndofunctor (semifreeMonadFunctor C) := by
  rintro ⟨τ⟩
  exact (isEmpty_terminalMonad_hom_semifree X hX).false (τ.app (terminalMonad C))

/-- On the category of types `Type u₁`, the semifree monad endofunctor is not pointed. -/
theorem not_isPointed_semifreeMonadFunctor_type :
    ¬ IsPointedEndofunctor (semifreeMonadFunctor (Type u₁)) := by
  refine not_isPointed_semifreeMonadFunctor (C := Type u₁) PUnit.{u₁ + 1} ?_
  intro hEq
  have hIso := congrArg (· ≫ (Types.binaryCoproductIso PUnit.{u₁ + 1} (⊤_ Type u₁)).hom) hEq
  have hApp := ConcreteCategory.congr_hom hIso PUnit.unit
  simp only [Category.assoc, Types.binaryCoproductIso_inl_comp_hom,
    Types.binaryCoproductIso_inr_comp_hom, ConcreteCategory.comp_apply,
    ConcreteCategory.hom_ofHom, TypeCat.Fun.coe_mk] at hApp
  exact Sum.inl_ne_inr hApp

/-! ### Comonad Structure on the Semifree Construction -/

/-- The counit component `ε_M : M^s ⟶ M` of the semifree comonad, given at `X` by
`coprod.desc (M.η.app X) (𝟙 (M.obj X))`. -/
@[implicit_reducible]
noncomputable def semifreeMonadComonadCounit {C : Type u₁} [Category.{v₁} C]
    [HasBinaryCoproducts C] (M : Monad C) : semifreeMonad M ⟶ M where
  app X := coprod.desc (M.η.app X) (𝟙 (M.obj X))
  naturality {X Y} f := by
    simp only [semifreeMonad_map]
    apply coprod.hom_ext
    · simpa using M.η.naturality f
    · simp
  app_η X := by simp
  app_μ X := by
    simp only [semifreeMonad_obj, semifreeMonad_μ_app, semifreeMonad_map]
    apply coprod.hom_ext
    · simp only [Category.assoc, coprod.inl_desc_assoc, coprod.inl_map_assoc,
        M.left_unit, Category.comp_id]
      exact Category.id_comp _
    · simp only [Category.assoc, coprod.inr_desc_assoc, coprod.inr_desc,
        coprod.inr_map_assoc, Category.id_comp, Category.comp_id]
      rfl

/-- The comultiplication component `δ_M : M^s ⟶ (M^s)^s` of the semifree comonad, given at
`X` by `coprod.map (𝟙 X) coprod.inr`. -/
@[implicit_reducible]
noncomputable def semifreeMonadComonadComult {C : Type u₁} [Category.{v₁} C]
    [HasBinaryCoproducts C] (M : Monad C) :
    semifreeMonad M ⟶ semifreeMonad (semifreeMonad M) where
  app X := coprod.map (𝟙 X) (coprod.inr : M.obj X ⟶ X ⨿ M.obj X)
  naturality {X Y} f := by
    simp only [semifreeMonad_map]
    apply coprod.hom_ext <;> simp
  app_η X := by simp
  app_μ X := by
    simp only [semifreeMonad_obj, semifreeMonad_μ_app, semifreeMonad_map]
    apply coprod.hom_ext
    · simp only [Category.assoc, coprod.inl_desc_assoc, coprod.inl_map_assoc,
        coprod.inl_desc, Category.comp_id]
      exact Category.id_comp _
    · simp only [Category.assoc, coprod.inr_desc_assoc, coprod.inr_map_assoc,
        coprod.inr_desc, semifreeMonad_η_app]
      rw [← M.map_comp_assoc]
      simp

/-- The comonad structure `((-)^s, ε, δ)` on `Monad C` for any category `C` with binary
coproducts, with counit `ε_{M,X} = [η_X, 𝟙_{MX}]` and comultiplication
`δ_{M,X} = 𝟙_X + inr`. -/
noncomputable def semifreeMonadComonad (C : Type u₁) [Category.{v₁} C] [HasBinaryCoproducts C] :
    Comonad (Monad C) where
  toFunctor := semifreeMonadFunctor C
  ε :=
    { app := semifreeMonadComonadCounit
      naturality := fun {M T} σ => by
        apply MonadHom.ext
        ext X
        change (coprod.map (𝟙 X) (σ.app X) ≫
            coprod.desc (T.η.app X) (𝟙 (T.obj X)) : X ⨿ M.obj X ⟶ T.obj X) =
          coprod.desc (M.η.app X) (𝟙 (M.obj X)) ≫ σ.app X
        apply coprod.hom_ext <;> simp }
  δ :=
    { app := semifreeMonadComonadComult
      naturality := fun {M T} σ => by
        apply MonadHom.ext
        ext X
        change (coprod.map (𝟙 X) (σ.app X) ≫
            coprod.map (𝟙 X) (coprod.inr : T.obj X ⟶ X ⨿ T.obj X) :
              X ⨿ M.obj X ⟶ X ⨿ (X ⨿ T.obj X)) =
          coprod.map (𝟙 X) (coprod.inr : M.obj X ⟶ X ⨿ M.obj X) ≫
            coprod.map (𝟙 X) (coprod.map (𝟙 X) (σ.app X))
        apply coprod.hom_ext <;> simp }
  coassoc M := by
    apply MonadHom.ext
    ext X
    change (coprod.map (𝟙 X) (coprod.inr : M.obj X ⟶ X ⨿ M.obj X) ≫
        coprod.map (𝟙 X) (coprod.map (𝟙 X) (coprod.inr : M.obj X ⟶ X ⨿ M.obj X)) :
          X ⨿ M.obj X ⟶ X ⨿ (X ⨿ (X ⨿ M.obj X))) =
      coprod.map (𝟙 X) (coprod.inr : M.obj X ⟶ X ⨿ M.obj X) ≫
        coprod.map (𝟙 X) (coprod.inr : X ⨿ M.obj X ⟶ X ⨿ (X ⨿ M.obj X))
    apply coprod.hom_ext <;> simp
  left_counit M := by
    apply MonadHom.ext
    ext X
    change (coprod.map (𝟙 X) (coprod.inr : M.obj X ⟶ X ⨿ M.obj X) ≫
        coprod.desc (coprod.inl : X ⟶ X ⨿ M.obj X) (𝟙 (X ⨿ M.obj X)) :
          X ⨿ M.obj X ⟶ X ⨿ M.obj X) = 𝟙 (X ⨿ M.obj X)
    apply coprod.hom_ext <;> simp
  right_counit M := by
    apply MonadHom.ext
    ext X
    change (coprod.map (𝟙 X) (coprod.inr : M.obj X ⟶ X ⨿ M.obj X) ≫
        coprod.map (𝟙 X) (coprod.desc (M.η.app X) (𝟙 (M.obj X))) :
          X ⨿ M.obj X ⟶ X ⨿ M.obj X) = 𝟙 (X ⨿ M.obj X)
    apply coprod.hom_ext <;> simp

/-- The underlying endofunctor of `semifreeMonadComonad C` is `semifreeMonadFunctor C`. -/
@[simp]
theorem semifreeMonadComonad_toFunctor (C : Type u₁) [Category.{v₁} C] [HasBinaryCoproducts C] :
    (semifreeMonadComonad C).toFunctor = semifreeMonadFunctor C :=
  rfl

/-- The component at `(M, X)` of the counit of `semifreeMonadComonad C`. -/
@[simp]
theorem semifreeMonadComonad_ε_app_app {C : Type u₁} [Category.{v₁} C] [HasBinaryCoproducts C]
    (M : Monad C) (X : C) :
    ((semifreeMonadComonad C).ε.app M).app X = coprod.desc (M.η.app X) (𝟙 (M.obj X)) :=
  rfl

/-- The component at `(M, X)` of the comultiplication of `semifreeMonadComonad C`. -/
@[simp]
theorem semifreeMonadComonad_δ_app_app {C : Type u₁} [Category.{v₁} C] [HasBinaryCoproducts C]
    (M : Monad C) (X : C) :
    ((semifreeMonadComonad C).δ.app M).app X =
      coprod.map (𝟙 X) (coprod.inr : M.obj X ⟶ X ⨿ M.obj X) :=
  rfl

/-- The semifree monad endofunctor `semifreeMonadFunctor C` is copointed. -/
theorem semifreeMonadFunctor_isCopointed (C : Type u₁) [Category.{v₁} C] [HasBinaryCoproducts C] :
    Nonempty (semifreeMonadFunctor C ⟶ 𝟭 (Monad C)) :=
  ⟨(semifreeMonadComonad C).ε⟩

end Papers.arxiv_2205_05392

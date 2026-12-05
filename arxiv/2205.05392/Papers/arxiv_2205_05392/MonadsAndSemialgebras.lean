module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aloïs Rosset, Helle Hvid Hansen, and Jörg Endrullis, "Algebraic Presentation of Semifree
Monads", arXiv:2205.05392 (v1), https://arxiv.org/abs/2205.05392. Original paper copyright (c)
2022 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, statements, and proofs translated and formalized in Lean
4; no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
public import Mathlib.CategoryTheory.Monad.Algebra

import Mathlib.CategoryTheory.EqToHom

/-!
# Monads, Semialgebras, Concrete Isomorphisms, and Semifree Monads

Formalization under standard Lean axioms of Section 2 (preliminaries on monads, Eilenberg–Moore
semialgebras, concrete category isomorphisms, free objects, the monad–algebra isomorphism
correspondence, semifree monads, functoriality of the semifree construction, and the
Petrişan–Sarkis concrete isomorphism) of Aloïs Rosset, Helle Hvid Hansen, and Jörg Endrullis,
*Algebraic Presentation of Semifree Monads* (`arXiv:2205.05392v1`).

## Main declarations

- **Eilenberg–Moore semialgebras**: `Semialgebra`, `Semialgebra.Hom`, `Semialgebra.isoMk`,
  `Semialgebra.forget`, `semialgebra_a_comp_eta_comp_a`.
- **Concrete categories & free objects**: `ConcreteCategoryIso`, `ConcreteCategoryIso.refl`,
  `ConcreteCategoryIso.symm`, `ConcreteCategoryIso.trans`, `ConcreteCategoryIso.toEquivalence`,
  `IsFreeObject`, `isFreeObject_iff`, `isFreeObject_map_of_concreteCategoryIso`,
  `isFreeObject_free_obj`, `monadIsoIffConcreteCategoryIso`,
  `monadIsoIffConcreteCategoryIso_type`.
- **Semifree monads & Petrişan–Sarkis isomorphism**: `semifreeEndofunctor`, `semifreeMonad`,
  `semifreeMonadFunctor`, `semifreeMonadIso`, `nonempty_semifreeMonadIso_of_nonempty_iso`,
  `semialgebraConcreteIsoSemifreeAlgebra`.

## Source correspondence

- `main.tex` (`arXiv:2205.05392v1`):
  - Eilenberg–Moore semialgebras (`\label{eqn:associativity_axiom2}`, L262–295):
    `Semialgebra`, `Semialgebra.Hom`, `Semialgebra.isoMk`, `Semialgebra.forget`.
  - Concrete categories and concrete isomorphisms (`\label{def:concrete}`, L391–395):
    `ConcreteCategoryIso`, `ConcreteCategoryIso.refl`, `ConcreteCategoryIso.symm`,
    `ConcreteCategoryIso.trans`, `ConcreteCategoryIso.toEquivalence`.
  - Monad isomorphism iff concrete isomorphism of Eilenberg–Moore categories
    (`\label{lem:isom_monads_iff_isom_algebras_cats}`, L399–407; `appendix.tex` L67–360):
    `monadIsoIffConcreteCategoryIso` (general category `C`) and
    `monadIsoIffConcreteCategoryIso_type` (specialized to `Type u₁`).
  - Semifree monad (`\label{def:semifree_monad}`, L450–457): `semifreeEndofunctor`,
    `semifreeMonad`.
  - Petrişan–Sarkis Theorem 3.4 (L460–463): `semialgebraConcreteIsoSemifreeAlgebra`.
  - Functoriality of the semifree construction (`\label{eq:semifree-functor-action-bis}`,
    L472–482; `appendix.tex` L453–549):
    `semifreeMonadFunctor`.
  - Isomorphism invariance of semifree monads
    (`\label{lem:monads_isomorphic_imply_semifree_monads_isomorphic}`, L486–507):
    `semifreeMonadIso`, `nonempty_semifreeMonadIso_of_nonempty_iso`.
  - Semialgebra idempotence identity (Equation `(6)`, L551–559):
    `semialgebra_a_comp_eta_comp_a`.
- `appendix.tex` (`arXiv:2205.05392v1`):
  - Preservation of free objects under concrete isomorphisms
    (`\label{lem:free_object_preserve_by_concrete_isom}`, L3–64):
    `IsFreeObject`, `isFreeObject_iff`, `isFreeObject_map_of_concreteCategoryIso`,
    `isFreeObject_free_obj`.

## Formalization Notes

- None.
-/

@[expose] public section

namespace Papers.arxiv_2205_05392

open CategoryTheory CategoryTheory.Limits

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

/-! ### Eilenberg–Moore Semialgebras -/

/-- An Eilenberg–Moore semialgebra for a monad `M` on `C`, consisting of a carrier object
`A : C` and an action morphism `a : M.obj A ⟶ A` satisfying the associativity axiom. -/
@[ext]
structure Semialgebra {C : Type u₁} [Category.{v₁} C] (M : Monad C) : Type max u₁ v₁ where
  /-- The underlying carrier object of a semialgebra. -/
  A : C
  /-- The structure morphism of a semialgebra. -/
  a : (M : C ⥤ C).obj A ⟶ A
  /-- The associativity axiom `μ_A ≫ a = M a ≫ a`. -/
  assoc : M.μ.app A ≫ a = (M : C ⥤ C).map a ≫ a := by cat_disch

attribute [reassoc] Semialgebra.assoc

namespace Semialgebra

/-- A morphism of Eilenberg–Moore semialgebras for a monad `M`. -/
@[ext]
structure Hom {C : Type u₁} [Category.{v₁} C] {M : Monad C} (X Y : Semialgebra M) where
  /-- The underlying morphism between carrier objects. -/
  f : X.A ⟶ Y.A
  /-- Compatibility of the morphism with the semialgebra structure maps. -/
  h : (M : C ⥤ C).map f ≫ Y.a = X.a ≫ f := by cat_disch

attribute [reassoc (attr := simp)] Hom.h

namespace Hom

/-- The identity morphism on an Eilenberg–Moore semialgebra. -/
def id {C : Type u₁} [Category.{v₁} C] {M : Monad C} (X : Semialgebra M) : Hom X X where
  f := 𝟙 X.A

instance {C : Type u₁} [Category.{v₁} C] {M : Monad C} (X : Semialgebra M) :
    Inhabited (Hom X X) :=
  ⟨{ f := 𝟙 _ }⟩

/-- Composition of Eilenberg–Moore semialgebra morphisms. -/
def comp {C : Type u₁} [Category.{v₁} C] {M : Monad C} {X Y Z : Semialgebra M}
    (f : Hom X Y) (g : Hom Y Z) : Hom X Z where
  f := f.f ≫ g.f

end Hom

/-- The category structure on Eilenberg–Moore semialgebras for a monad `M`. -/
instance {C : Type u₁} [Category.{v₁} C] (M : Monad C) : CategoryStruct (Semialgebra M) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp

/-- Extensionality for morphisms of Eilenberg–Moore semialgebras. -/
@[ext]
lemma Hom.ext' {C : Type u₁} [Category.{v₁} C] {M : Monad C} (X Y : Semialgebra M)
    (f g : X ⟶ Y) (h : f.f = g.f) : f = g :=
  Hom.ext h

/-- The underlying morphism of the identity semialgebra morphism is the identity. -/
@[simp]
theorem id_f {C : Type u₁} [Category.{v₁} C] {M : Monad C} (X : Semialgebra M) :
    (𝟙 X : X ⟶ X).f = 𝟙 X.A :=
  rfl

/-- The underlying morphism of a composition of semialgebra morphisms is the composition
of their underlying morphisms. -/
@[simp]
theorem comp_f {C : Type u₁} [Category.{v₁} C] {M : Monad C} {X Y Z : Semialgebra M}
    (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).f = f.f ≫ g.f :=
  rfl

/-- The category of Eilenberg–Moore semialgebras for a monad `M`. -/
instance {C : Type u₁} [Category.{v₁} C] (M : Monad C) : Category (Semialgebra M) where

/-- Construct an isomorphism of semialgebras from an isomorphism of carriers commuting
with the semialgebra structure morphisms. -/
@[simps]
def isoMk {C : Type u₁} [Category.{v₁} C] {M : Monad C} {X Y : Semialgebra M}
    (h : X.A ≅ Y.A)
    (w : (M : C ⥤ C).map h.hom ≫ Y.a = X.a ≫ h.hom := by cat_disch) : X ≅ Y where
  hom := { f := h.hom }
  inv :=
    { f := h.inv
      h := by
        rw [h.eq_comp_inv, Category.assoc, ← w, ← Functor.map_comp_assoc]
        simp }

/-- The forgetful functor from `M`-semialgebras to the underlying category `C`. -/
@[simps]
def forget {C : Type u₁} [Category.{v₁} C] (M : Monad C) : Semialgebra M ⥤ C where
  obj X := X.A
  map f := f.f

/-- The forgetful functor from `M`-semialgebras to `C` is faithful. -/
instance {C : Type u₁} [Category.{v₁} C] (M : Monad C) : (forget M).Faithful where
  map_injective h := Hom.ext h

end Semialgebra

/-- For any `M`-semialgebra `X`, the composite `X.a ≫ M.η.app X.A` is idempotent and
satisfies `X.a ≫ M.η.app X.A ≫ X.a = X.a`. -/
@[reassoc (attr := simp)]
theorem semialgebra_a_comp_eta_comp_a {C : Type u₁} [Category.{v₁} C] {M : Monad C}
    (X : Semialgebra M) : X.a ≫ M.η.app X.A ≫ X.a = X.a := by
  have hnat := M.η.naturality X.a
  dsimp only [Functor.id_map] at hnat
  rw [← Category.assoc, hnat, Category.assoc, ← X.assoc, M.left_unit_assoc]

/-! ### Concrete Categories, Concrete Isomorphisms, and Free Objects -/

/-- A concrete isomorphism between categories `D` and `E` over a base category `C` equipped
with functors `U : D ⥤ C` and `V : E ⥤ C`: a strict isomorphism of categories `hom : D ⥤ E`
and `inv : E ⥤ D` commuting strictly with the forgetful functors (`hom ⋙ V = U`). -/
@[ext]
structure ConcreteCategoryIso {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {E : Type u₃} [Category.{v₃} E] (U : D ⥤ C) (V : E ⥤ C) where
  /-- The forward functor from `D` to `E`. -/
  hom : D ⥤ E
  /-- The inverse functor from `E` to `D`. -/
  inv : E ⥤ D
  /-- Left strict inverse identity `hom ⋙ inv = 𝟭 D`. -/
  hom_inv_id : hom ⋙ inv = 𝟭 D
  /-- Right strict inverse identity `inv ⋙ hom = 𝟭 E`. -/
  inv_hom_id : inv ⋙ hom = 𝟭 E
  /-- Compatibility of `hom` with the forgetful functors `hom ⋙ V = U`. -/
  forget_hom : hom ⋙ V = U

attribute [simp] ConcreteCategoryIso.forget_hom

namespace ConcreteCategoryIso

/-- Compatibility of the inverse functor with the forgetful functors `inv ⋙ U = V`. -/
@[simp]
theorem forget_inv {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {E : Type u₃} [Category.{v₃} E] {U : D ⥤ C} {V : E ⥤ C}
    (e : ConcreteCategoryIso U V) : e.inv ⋙ U = V :=
  calc
    e.inv ⋙ U = e.inv ⋙ (e.hom ⋙ V) := by rw [e.forget_hom]
    _ = (e.inv ⋙ e.hom) ⋙ V := (Functor.assoc _ _ _).symm
    _ = 𝟭 E ⋙ V := by rw [e.inv_hom_id]
    _ = V := Functor.id_comp V

/-- The identity concrete isomorphism on `U : D ⥤ C`. -/
@[simps]
def refl {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (U : D ⥤ C) :
    ConcreteCategoryIso U U where
  hom := 𝟭 D
  inv := 𝟭 D
  hom_inv_id := Functor.comp_id _
  inv_hom_id := Functor.comp_id _
  forget_hom := Functor.id_comp _

/-- The inverse of a concrete isomorphism `e : ConcreteCategoryIso U V`. -/
@[simps]
def symm {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {E : Type u₃} [Category.{v₃} E] {U : D ⥤ C} {V : E ⥤ C}
    (e : ConcreteCategoryIso U V) : ConcreteCategoryIso V U where
  hom := e.inv
  inv := e.hom
  hom_inv_id := e.inv_hom_id
  inv_hom_id := e.hom_inv_id
  forget_hom := e.forget_inv

/-- Composition of concrete isomorphisms `e₁ : ConcreteCategoryIso U V` and
`e₂ : ConcreteCategoryIso V W`. -/
@[simps]
def trans {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {E : Type u₃} [Category.{v₃} E] {F : Type u₄} [Category.{v₄} F]
    {U : D ⥤ C} {V : E ⥤ C} {W : F ⥤ C}
    (e₁ : ConcreteCategoryIso U V) (e₂ : ConcreteCategoryIso V W) :
    ConcreteCategoryIso U W where
  hom := e₁.hom ⋙ e₂.hom
  inv := e₂.inv ⋙ e₁.inv
  hom_inv_id := by
    rw [Functor.assoc, ← Functor.assoc e₂.hom, e₂.hom_inv_id, Functor.id_comp, e₁.hom_inv_id]
  inv_hom_id := by
    rw [Functor.assoc, ← Functor.assoc e₁.inv, e₁.inv_hom_id, Functor.id_comp, e₂.inv_hom_id]
  forget_hom := by
    rw [Functor.assoc, e₂.forget_hom, e₁.forget_hom]

/-- The equivalence of categories `D ≌ E` underlying a concrete isomorphism. -/
def toEquivalence {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {E : Type u₃} [Category.{v₃} E] {U : D ⥤ C} {V : E ⥤ C}
    (e : ConcreteCategoryIso U V) : D ≌ E where
  functor := e.hom
  inverse := e.inv
  unitIso := eqToIso e.hom_inv_id.symm
  counitIso := eqToIso e.inv_hom_id
  functor_unitIso_comp X := by simp [eqToHom_map]

end ConcreteCategoryIso

/-- An object `Y : D` is free on `X : C` with respect to `U : D ⥤ C` if there exists a
universal morphism `η : X ⟶ U.obj Y` through which every `f : X ⟶ U.obj Z` factors
uniquely via `U.map g` for a unique `g : Y ⟶ Z`. -/
def IsFreeObject {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (U : D ⥤ C) (X : C) (Y : D) : Prop :=
  ∃ η : X ⟶ U.obj Y, ∀ (Z : D) (f : X ⟶ U.obj Z), ∃! g : Y ⟶ Z, η ≫ U.map g = f

/-- Unfolding characterization of `IsFreeObject U X Y`. -/
@[simp]
theorem isFreeObject_iff {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (U : D ⥤ C) (X : C) (Y : D) :
    IsFreeObject U X Y ↔
      ∃ η : X ⟶ U.obj Y, ∀ (Z : D) (f : X ⟶ U.obj Z), ∃! g : Y ⟶ Z, η ≫ U.map g = f :=
  Iff.rfl

/-- Concrete isomorphisms preserve free objects: if `Y : D` is free on `X : C` with respect
to `U : D ⥤ C` and `e : ConcreteCategoryIso U V`, then `e.hom.obj Y : E` is free on `X`
with respect to `V : E ⥤ C`. -/
theorem isFreeObject_map_of_concreteCategoryIso {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {E : Type u₃} [Category.{v₃} E]
    {U : D ⥤ C} {V : E ⥤ C} (e : ConcreteCategoryIso U V) {X : C} {Y : D}
    (hY : IsFreeObject U X Y) : IsFreeObject V X (e.hom.obj Y) := by
  obtain ⟨η, hη⟩ := hY
  have hObjY : U.obj Y = V.obj (e.hom.obj Y) := (Functor.congr_obj e.forget_hom Y).symm
  refine ⟨η ≫ eqToHom hObjY, fun Z f => ?_⟩
  have hObjZ : V.obj Z = U.obj (e.inv.obj Z) := (Functor.congr_obj e.forget_inv Z).symm
  have hY' : e.inv.obj (e.hom.obj Y) = Y := Functor.congr_obj e.hom_inv_id Y
  have hZ : e.hom.obj (e.inv.obj Z) = Z := Functor.congr_obj e.inv_hom_id Z
  let phi : (Y ⟶ e.inv.obj Z) ≃ (e.hom.obj Y ⟶ Z) :=
    { toFun := fun g => e.hom.map g ≫ eqToHom hZ
      invFun := fun k => eqToHom hY'.symm ≫ e.inv.map k
      left_inv := fun g => by
        have h := Functor.congr_hom e.hom_inv_id g
        simp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at h
        simp [h, eqToHom_map]
      right_inv := fun k => by
        have h := Functor.congr_hom e.inv_hom_id k
        simp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at h
        simp [h, eqToHom_map] }
  refine (Equiv.existsUnique_congr phi (fun {g} => ?_)).mp
    (hη (e.inv.obj Z) (f ≫ eqToHom hObjZ))
  have hHom := Functor.congr_hom e.forget_hom g
  simp only [Functor.comp_obj, Functor.comp_map] at hHom
  have hMap : V.map (phi g) = eqToHom hObjY.symm ≫ U.map g ≫ eqToHom hObjZ.symm := by
    dsimp only [Equiv.coe_fn_mk, phi]
    rw [Functor.map_comp, eqToHom_map, hHom]
    simp
  rw [Category.assoc, hMap]
  simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  constructor
  · intro hg
    rw [← Category.assoc, hg]
    simp
  · intro hg
    rw [← hg]
    simp

private def freeAlgHom {C : Type u₁} [Category.{v₁} C] (M : Monad C) (X : C)
    (Y : M.Algebra) (f : X ⟶ Y.A) : M.free.obj X ⟶ Y where
  f := M.map f ≫ Y.a
  h := by simp [← Y.assoc, ← M.μ.naturality_assoc]

private lemma eta_comp_freeAlgHom {C : Type u₁} [Category.{v₁} C] (M : Monad C) (X : C)
    (Y : M.Algebra) (f : X ⟶ Y.A) :
    M.η.app X ≫ (freeAlgHom M X Y f).f = f := by
  dsimp [freeAlgHom]
  rw [← M.η.naturality_assoc, Y.unit]
  simp

private lemma freeAlgHom_ext {C : Type u₁} [Category.{v₁} C] (M : Monad C) (X : C)
    (Y : M.Algebra) {g₁ g₂ : M.free.obj X ⟶ Y}
    (h : M.η.app X ≫ g₁.f = M.η.app X ≫ g₂.f) : g₁ = g₂ := by
  have hg₁ := g₁.h
  have hg₂ := g₂.h
  dsimp at hg₁ hg₂
  ext
  calc
    g₁.f = 𝟙 (M.obj X) ≫ g₁.f := (Category.id_comp _).symm
    _ = (M.map (M.η.app X) ≫ M.μ.app X) ≫ g₁.f := by simp
    _ = M.map (M.η.app X) ≫ M.map g₁.f ≫ Y.a := by rw [Category.assoc, ← hg₁]
    _ = (M.map (M.η.app X) ≫ M.map g₁.f) ≫ Y.a := (Category.assoc _ _ _).symm
    _ = M.map (M.η.app X ≫ g₁.f) ≫ Y.a := by rw [← M.map_comp]
    _ = M.map (M.η.app X ≫ g₂.f) ≫ Y.a := by rw [h]
    _ = (M.map (M.η.app X) ≫ M.map g₂.f) ≫ Y.a := by rw [M.map_comp]
    _ = M.map (M.η.app X) ≫ M.map g₂.f ≫ Y.a := Category.assoc _ _ _
    _ = (M.map (M.η.app X) ≫ M.μ.app X) ≫ g₂.f := by rw [hg₂, ← Category.assoc]
    _ = 𝟙 (M.obj X) ≫ g₂.f := by simp
    _ = g₂.f := Category.id_comp _

/-- For any monad `M` on `C` and object `X : C`, the free `M`-algebra `M.free.obj X` is
free on `X` with respect to `M.forget`. -/
theorem isFreeObject_free_obj {C : Type u₁} [Category.{v₁} C] (M : Monad C) (X : C) :
    IsFreeObject M.forget X (M.free.obj X) :=
  ⟨M.η.app X, fun Z f =>
    ⟨freeAlgHom M X Z f, eta_comp_freeAlgHom M X Z f,
      fun _ hg => freeAlgHom_ext M X Z (hg.trans (eta_comp_freeAlgHom M X Z f).symm)⟩⟩

private lemma algebra_eqToHom_f {C : Type u₁} [Category.{v₁} C] {M : Monad C}
    {X Y : M.Algebra} (h : X = Y) :
    (eqToHom h).f = eqToHom (congrArg Monad.Algebra.A h) := by
  subst h
  rfl

/-- An isomorphism of monads `M ≅ T` induces a concrete isomorphism between their
Eilenberg–Moore categories of algebras `M.Algebra` and `T.Algebra`. -/
def concreteCategoryIsoOfMonadIso {C : Type u₁} [Category.{v₁} C] {M T : Monad C}
    (e : M ≅ T) : ConcreteCategoryIso M.forget T.forget where
  hom := Monad.algebraFunctorOfMonadHom e.inv
  inv := Monad.algebraFunctorOfMonadHom e.hom
  hom_inv_id :=
    Functor.ext_of_iso
      (NatIso.ofComponents
        (fun X : M.Algebra =>
          let iso :
              (Monad.algebraFunctorOfMonadHom e.inv ⋙ Monad.algebraFunctorOfMonadHom e.hom).obj X ≅
                (𝟭 M.Algebra).obj X :=
            { hom :=
                { f := 𝟙 X.A
                  h := by
                    dsimp [Monad.algebraFunctorOfMonadHom]
                    rw [← Category.assoc, ← NatTrans.comp_app, ← MonadHom.comp_toNatTrans,
                      e.hom_inv_id, MonadHom.id_toNatTrans, NatTrans.id_app, Category.id_comp]
                    simp }
              inv :=
                { f := 𝟙 X.A
                  h := by
                    dsimp [Monad.algebraFunctorOfMonadHom]
                    simp only [Functor.map_id, Category.id_comp]
                    rw [← Category.assoc, ← NatTrans.comp_app, ← MonadHom.comp_toNatTrans,
                      e.hom_inv_id, MonadHom.id_toNatTrans, NatTrans.id_app, Category.id_comp,
                      Category.comp_id] }
              hom_inv_id := by
                ext
                exact Category.id_comp _
              inv_hom_id := by
                ext
                exact Category.id_comp _ }
          iso)
        (fun f => by
          ext
          exact (Category.comp_id _).trans (Category.id_comp _).symm))
      (fun X => by
        cases X
        dsimp [Monad.algebraFunctorOfMonadHom]
        congr 1
        rw [← Category.assoc, ← NatTrans.comp_app, ← MonadHom.comp_toNatTrans, e.hom_inv_id,
          MonadHom.id_toNatTrans, NatTrans.id_app, Category.id_comp])
      (fun X => by
        ext
        have hEq : ∀ {U V : M.Algebra} (h : U = V),
            (eqToHom h).f = eqToHom (congrArg Monad.Algebra.A h) := fun h => by subst h; rfl
        rw [hEq]
        rfl)
  inv_hom_id :=
    Functor.ext_of_iso
      (NatIso.ofComponents
        (fun X : T.Algebra =>
          let iso :
              (Monad.algebraFunctorOfMonadHom e.hom ⋙ Monad.algebraFunctorOfMonadHom e.inv).obj X ≅
                (𝟭 T.Algebra).obj X :=
            { hom :=
                { f := 𝟙 X.A
                  h := by
                    dsimp [Monad.algebraFunctorOfMonadHom]
                    rw [← Category.assoc, ← NatTrans.comp_app, ← MonadHom.comp_toNatTrans,
                      e.inv_hom_id, MonadHom.id_toNatTrans, NatTrans.id_app, Category.id_comp]
                    simp }
              inv :=
                { f := 𝟙 X.A
                  h := by
                    dsimp [Monad.algebraFunctorOfMonadHom]
                    simp only [Functor.map_id, Category.id_comp]
                    rw [← Category.assoc, ← NatTrans.comp_app, ← MonadHom.comp_toNatTrans,
                      e.inv_hom_id, MonadHom.id_toNatTrans, NatTrans.id_app, Category.id_comp,
                      Category.comp_id] }
              hom_inv_id := by
                ext
                exact Category.id_comp _
              inv_hom_id := by
                ext
                exact Category.id_comp _ }
          iso)
        (fun f => by
          ext
          exact (Category.comp_id _).trans (Category.id_comp _).symm))
      (fun X => by
        cases X
        dsimp [Monad.algebraFunctorOfMonadHom]
        congr 1
        rw [← Category.assoc, ← NatTrans.comp_app, ← MonadHom.comp_toNatTrans, e.inv_hom_id,
          MonadHom.id_toNatTrans, NatTrans.id_app, Category.id_comp])
      (fun X => by
        ext
        have hEq : ∀ {U V : T.Algebra} (h : U = V),
            (eqToHom h).f = eqToHom (congrArg Monad.Algebra.A h) := fun h => by subst h; rfl
        rw [hEq]
        rfl)
  forget_hom := rfl

private abbrev freeImage {C : Type u₁} [Category.{v₁} C] {M T : Monad C}
    (e : ConcreteCategoryIso M.forget T.forget) (X : C) : M.Algebra :=
  e.inv.obj (T.free.obj X)

private def freeImageCarrierIso {C : Type u₁} [Category.{v₁} C] {M T : Monad C}
    (e : ConcreteCategoryIso M.forget T.forget) (X : C) :
    (freeImage e X).A ≅ T.obj X :=
  eqToIso (Functor.congr_obj e.forget_inv (T.free.obj X))

private def freeToFreeImage {C : Type u₁} [Category.{v₁} C] {M T : Monad C}
    (e : ConcreteCategoryIso M.forget T.forget) (X : C) :
    M.free.obj X ⟶ freeImage e X :=
  freeAlgHom M X (freeImage e X) (T.η.app X ≫ (freeImageCarrierIso e X).inv)

private lemma eta_comp_freeToFreeImage {C : Type u₁} [Category.{v₁} C] {M T : Monad C}
    (e : ConcreteCategoryIso M.forget T.forget) (X : C) :
    M.η.app X ≫ (freeToFreeImage e X).f = T.η.app X ≫ (freeImageCarrierIso e X).inv :=
  eta_comp_freeAlgHom M X (freeImage e X) _

private def freeImageToFree {C : Type u₁} [Category.{v₁} C] {M T : Monad C}
    (e : ConcreteCategoryIso M.forget T.forget) (X : C) :
    freeImage e X ⟶ M.free.obj X :=
  let hHom : (e.hom.obj (M.free.obj X)).A = M.obj X :=
    Functor.congr_obj e.forget_hom (M.free.obj X)
  let psi0 : T.free.obj X ⟶ e.hom.obj (M.free.obj X) :=
    freeAlgHom T X (e.hom.obj (M.free.obj X)) (M.η.app X ≫ eqToHom hHom.symm)
  e.inv.map psi0 ≫ eqToHom (Functor.congr_obj e.hom_inv_id (M.free.obj X))

private lemma eta_comp_freeImageToFree {C : Type u₁} [Category.{v₁} C] {M T : Monad C}
    (e : ConcreteCategoryIso M.forget T.forget) (X : C) :
    T.η.app X ≫ (freeImageCarrierIso e X).inv ≫ (freeImageToFree e X).f = M.η.app X := by
  set hHom : (e.hom.obj (M.free.obj X)).A = M.obj X :=
    Functor.congr_obj e.forget_hom (M.free.obj X)
  set psi0 : T.free.obj X ⟶ e.hom.obj (M.free.obj X) :=
    freeAlgHom T X (e.hom.obj (M.free.obj X)) (M.η.app X ≫ eqToHom hHom.symm)
  have hpsi0 : T.η.app X ≫ psi0.f = M.η.app X ≫ eqToHom hHom.symm :=
    eta_comp_freeAlgHom T X (e.hom.obj (M.free.obj X)) _
  have hMap := Functor.congr_hom e.forget_inv psi0
  simp only [Functor.comp_obj, Functor.comp_map, Monad.forget_obj, Monad.forget_map,
    Monad.free_obj_A] at hMap
  have hf : (freeImageToFree e X).f =
      eqToHom (Functor.congr_obj e.forget_inv (T.free.obj X)) ≫ psi0.f ≫
        eqToHom (Functor.congr_obj e.forget_inv (e.hom.obj (M.free.obj X))).symm ≫
        eqToHom (congrArg Monad.Algebra.A (Functor.congr_obj e.hom_inv_id (M.free.obj X))) := by
    simp only [freeImageToFree, Monad.Algebra.comp_f]
    rw [algebra_eqToHom_f]
    change (e.inv.map psi0).f ≫ _ = _
    rw [hMap]
    simp only [Category.assoc]
  rw [hf]
  simp only [freeImageCarrierIso, eqToIso.inv, Functor.comp_obj]
  rw [← Category.assoc (eqToHom _), eqToHom_trans, eqToHom_refl, Category.id_comp,
    ← Category.assoc (T.η.app X), hpsi0]
  simp

private def freeIsoFreeImage {C : Type u₁} [Category.{v₁} C] {M T : Monad C}
    (e : ConcreteCategoryIso M.forget T.forget) (X : C) :
    M.free.obj X ≅ freeImage e X where
  hom := freeToFreeImage e X
  inv := freeImageToFree e X
  hom_inv_id := by
    apply freeAlgHom_ext M X (M.free.obj X)
    rw [Monad.Algebra.comp_f, Monad.Algebra.id_f, ← Category.assoc,
      eta_comp_freeToFreeImage, Category.assoc, eta_comp_freeImageToFree]
    simp
  inv_hom_id := by
    have hFaith : e.hom.Faithful := e.toEquivalence.faithful_functor
    apply hFaith.map_injective
    have hT : e.hom.obj (freeImage e X) = T.free.obj X :=
      Functor.congr_obj e.inv_hom_id (T.free.obj X)
    suffices h : eqToHom hT.symm ≫ e.hom.map (freeImageToFree e X ≫ freeToFreeImage e X) ≫
        eqToHom hT = 𝟙 (T.free.obj X) by
      rw [Functor.map_id]
      simpa [Category.assoc] using congrArg (fun k => eqToHom hT ≫ k ≫ eqToHom hT.symm) h
    apply freeAlgHom_ext T X (T.free.obj X)
    have hMap := Functor.congr_hom e.forget_hom (freeImageToFree e X ≫ freeToFreeImage e X)
    simp only [Functor.comp_obj, Functor.comp_map, Monad.forget_obj, Monad.forget_map] at hMap
    simp only [Monad.Algebra.comp_f, Monad.Algebra.id_f, algebra_eqToHom_f]
    rw [hMap, Monad.Algebra.comp_f]
    calc
      T.η.app X ≫ eqToHom (congrArg Monad.Algebra.A hT.symm) ≫
          (eqToHom (Functor.congr_obj e.forget_hom (freeImage e X)) ≫
            ((freeImageToFree e X).f ≫ (freeToFreeImage e X).f) ≫
            eqToHom (Functor.congr_obj e.forget_hom (freeImage e X)).symm) ≫
          eqToHom (congrArg Monad.Algebra.A hT)
        = (T.η.app X ≫ (freeImageCarrierIso e X).inv ≫ (freeImageToFree e X).f) ≫
            (freeToFreeImage e X).f ≫ (freeImageCarrierIso e X).hom := by
          simp [freeImageCarrierIso, Functor.comp_obj]
      _ = M.η.app X ≫ (freeToFreeImage e X).f ≫ (freeImageCarrierIso e X).hom := by
          rw [eta_comp_freeImageToFree]
      _ = (M.η.app X ≫ (freeToFreeImage e X).f) ≫ (freeImageCarrierIso e X).hom := by
          simp only [Category.assoc]
      _ = T.η.app X ≫ (freeImageCarrierIso e X).inv ≫ (freeImageCarrierIso e X).hom := by
          rw [eta_comp_freeToFreeImage, Category.assoc]
      _ = T.η.app X := by
          simp
    simp

private def componentIso {C : Type u₁} [Category.{v₁} C] {M T : Monad C}
    (e : ConcreteCategoryIso M.forget T.forget) (X : C) : M.obj X ≅ T.obj X :=
  M.forget.mapIso (freeIsoFreeImage e X) ≪≫ freeImageCarrierIso e X

private lemma eta_comp_componentIso {C : Type u₁} [Category.{v₁} C] {M T : Monad C}
    (e : ConcreteCategoryIso M.forget T.forget) (X : C) :
    M.η.app X ≫ (componentIso e X).hom = T.η.app X := by
  dsimp [componentIso, freeIsoFreeImage]
  rw [← Category.assoc, eta_comp_freeToFreeImage, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private lemma freeToFreeImage_f_eq {C : Type u₁} [Category.{v₁} C] {M T : Monad C}
    (e : ConcreteCategoryIso M.forget T.forget) (X : C) :
    (freeToFreeImage e X).f = (componentIso e X).hom ≫ (freeImageCarrierIso e X).inv := by
  simp [componentIso, freeIsoFreeImage]

private lemma forget_inv_map {C : Type u₁} [Category.{v₁} C] {M T : Monad C}
    (e : ConcreteCategoryIso M.forget T.forget) {X Y : T.Algebra} (f : X ⟶ Y) :
    (e.inv.map f).f = eqToHom (Functor.congr_obj e.forget_inv X) ≫ f.f ≫
      eqToHom (Functor.congr_obj e.forget_inv Y).symm := by
  simpa using Functor.congr_hom e.forget_inv f

private def monadIsoOfConcreteCategoryIso {C : Type u₁} [Category.{v₁} C] {M T : Monad C}
    (e : ConcreteCategoryIso M.forget T.forget) : M ≅ T := by
  refine MonadIso.mk (NatIso.ofComponents (componentIso e) fun {X Y} f => ?_)
    (eta_comp_componentIso e) fun X => ?_
  · have hAlg : M.free.map f ≫ freeToFreeImage e Y =
        freeToFreeImage e X ≫ e.inv.map (T.free.map f) := by
      apply freeAlgHom_ext M X (freeImage e Y)
      simp only [Monad.Algebra.comp_f, Monad.free_map_f, forget_inv_map]
      rw [← M.η.naturality_assoc f, eta_comp_freeToFreeImage,
        ← Category.assoc (M.η.app X), eta_comp_freeToFreeImage]
      simp only [freeImageCarrierIso, eqToIso.inv, Monad.free_obj_A,
        Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
        ← T.η.naturality_assoc f, Functor.id_map]
    have hf := congrArg Monad.Algebra.Hom.f hAlg
    simp only [Monad.Algebra.comp_f, Monad.free_map_f, forget_inv_map, Monad.free_obj_A,
      freeToFreeImage_f_eq, freeImageCarrierIso, eqToIso.inv] at hf
    have hf' := congrArg (fun k => k ≫ (freeImageCarrierIso e Y).hom) hf
    simpa [freeImageCarrierIso, Category.assoc] using hf'
  · let muM : M.free.obj (M.obj X) ⟶ M.free.obj X :=
      { f := M.μ.app X, h := M.assoc X }
    let muT : T.free.obj (T.obj X) ⟶ T.free.obj X :=
      { f := T.μ.app X, h := T.assoc X }
    have hAlg : muM ≫ freeToFreeImage e X =
        M.free.map (componentIso e X).hom ≫ freeToFreeImage e (T.obj X) ≫ e.inv.map muT := by
      apply freeAlgHom_ext M (M.obj X) (freeImage e X)
      simp only [Monad.Algebra.comp_f, Monad.free_map_f, forget_inv_map, muM, muT]
      rw [M.left_unit_assoc, ← M.η.naturality_assoc (componentIso e X).hom,
        ← Category.assoc (M.η.app (T.obj X)), eta_comp_freeToFreeImage]
      simp only [freeImageCarrierIso, eqToIso.inv, Monad.free_obj_A, Category.assoc,
        eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Functor.id_map]
      simp [T.left_unit_assoc, freeToFreeImage_f_eq, freeImageCarrierIso]
    have hf := congrArg Monad.Algebra.Hom.f hAlg
    simp only [Monad.Algebra.comp_f, Monad.free_map_f, forget_inv_map, muM, muT,
      Monad.free_obj_A, freeToFreeImage_f_eq, freeImageCarrierIso, eqToIso.inv] at hf
    have hf' := congrArg (fun k => k ≫ (freeImageCarrierIso e X).hom) hf
    simpa [freeImageCarrierIso, Category.assoc] using hf'

/-- Two monads `M` and `T` on a category `C` are isomorphic if and only if their
Eilenberg–Moore categories of algebras are concretely isomorphic over `C`. -/
theorem monadIsoIffConcreteCategoryIso {C : Type u₁} [Category.{v₁} C] (M T : Monad C) :
    Nonempty (M ≅ T) ↔ Nonempty (ConcreteCategoryIso M.forget T.forget) :=
  ⟨fun ⟨e⟩ => ⟨concreteCategoryIsoOfMonadIso e⟩,
   fun ⟨e⟩ => ⟨monadIsoOfConcreteCategoryIso e⟩⟩

/-- Specialization of `monadIsoIffConcreteCategoryIso` to monads on `Type u₁`: two monads
on `Type u₁` are isomorphic if and only if their Eilenberg–Moore categories of algebras
are concretely isomorphic over `Type u₁`. -/
theorem monadIsoIffConcreteCategoryIso_type (M T : Monad (Type u₁)) :
    Nonempty (M ≅ T) ↔ Nonempty (ConcreteCategoryIso M.forget T.forget) :=
  monadIsoIffConcreteCategoryIso M T

/-! ### Semifree Monads and the Petrişan–Sarkis Isomorphism -/

/-- The endofunctor `X ↦ X ⨿ F.obj X` underlying the semifree monad construction. -/
@[implicit_reducible, simps]
noncomputable def semifreeEndofunctor {C : Type u₁} [Category.{v₁} C] [HasBinaryCoproducts C]
    (F : C ⥤ C) : C ⥤ C where
  obj X := X ⨿ F.obj X
  map f := coprod.map f (F.map f)

/-- The semifree monad `M^s` on a category `C` with binary coproducts associated to a
monad `M`, with underlying functor `X ↦ X ⨿ M.obj X`, unit `coprod.inl`, and
multiplication `[𝟙, inr ∘ μ ∘ M [η, 𝟙]]`. -/
@[implicit_reducible]
noncomputable def semifreeMonad {C : Type u₁} [Category.{v₁} C] [HasBinaryCoproducts C]
    (M : Monad C) : Monad C where
  toFunctor := semifreeEndofunctor M
  η :=
    { app := fun _ => coprod.inl
      naturality := fun _ _ f => by
        dsimp
        simp }
  μ :=
    { app := fun X =>
        coprod.desc (𝟙 (X ⨿ M.obj X))
          (M.map (coprod.desc (M.η.app X) (𝟙 (M.obj X))) ≫ M.μ.app X ≫ coprod.inr)
      naturality := fun X Y f => by
        dsimp [semifreeEndofunctor]
        apply coprod.hom_ext
        · simp
        · simp only [coprod.inr_map_assoc, coprod.inr_desc, coprod.inr_desc_assoc]
          have hDesc : coprod.map f (M.map f) ≫ coprod.desc (M.η.app Y) (𝟙 (M.obj Y)) =
              coprod.desc (M.η.app X) (𝟙 (M.obj X)) ≫ M.map f := by
            apply coprod.hom_ext
            · simpa using M.η.naturality f
            · simp
          have hMu := M.μ.naturality_assoc f (coprod.inr : M.obj Y ⟶ Y ⨿ M.obj Y)
          dsimp only [Functor.comp_map] at hMu
          rw [← M.map_comp_assoc, hDesc, M.map_comp_assoc, Category.assoc, hMu]
          simp }
  assoc X := by
    dsimp [semifreeEndofunctor]
    apply coprod.hom_ext
    · simp
    · rw [coprod.inr_map_assoc, coprod.inr_desc]
      conv_rhs => rw [← Category.assoc, coprod.inr_desc]
      simp only [Category.assoc]
      rw [coprod.inr_desc]
      have hMu := M.μ.naturality_assoc (coprod.desc (M.η.app X) (𝟙 (M.obj X)))
        (M.μ.app X ≫ (coprod.inr : M.obj X ⟶ X ⨿ M.obj X))
      dsimp only [Functor.comp_map, Functor.id_obj] at hMu
      have hAssoc := congrArg (· ≫ (coprod.inr : M.obj X ⟶ X ⨿ M.obj X)) (M.assoc X)
      simp only [Category.assoc] at hAssoc
      rw [← M.map_comp_assoc, ← hMu, ← hAssoc, ← M.map_comp_assoc, ← M.map_comp_assoc]
      congr 2
      apply coprod.hom_ext
      · simp only [← Category.assoc, coprod.inl_desc, Category.id_comp]
        simpa using M.η.naturality_assoc (coprod.desc (M.η.app X) (𝟙 (M.obj X))) (M.μ.app X)
      · rw [← Category.assoc, coprod.inr_desc]
        conv_rhs => rw [← Category.assoc, ← Category.assoc, coprod.inr_desc]
        simp only [Category.assoc]
        rw [coprod.inr_desc]
        simp
  left_unit X := by
    dsimp
    simp
  right_unit X := by
    dsimp
    apply coprod.hom_ext
    · simp
    · rw [coprod.inr_map_assoc, coprod.inr_desc, ← M.map_comp_assoc, coprod.inl_desc,
        M.right_unit_assoc]
      simp

/-- The underlying endofunctor of `semifreeMonad M` is `semifreeEndofunctor M`. -/
@[simp]
theorem semifreeMonad_toFunctor {C : Type u₁} [Category.{v₁} C] [HasBinaryCoproducts C]
    (M : Monad C) : (semifreeMonad M).toFunctor = semifreeEndofunctor M :=
  rfl

/-- Evaluation of `semifreeMonad M` on an object `X : C`. -/
@[simp]
theorem semifreeMonad_obj {C : Type u₁} [Category.{v₁} C] [HasBinaryCoproducts C]
    (M : Monad C) (X : C) : (semifreeMonad M).obj X = (X ⨿ M.obj X) :=
  rfl

/-- Action of `semifreeMonad M` on a morphism `f : X ⟶ Y`. -/
@[simp]
theorem semifreeMonad_map {C : Type u₁} [Category.{v₁} C] [HasBinaryCoproducts C]
    (M : Monad C) {X Y : C} (f : X ⟶ Y) :
    (semifreeMonad M).map f = coprod.map f (M.map f) :=
  rfl

/-- The component at `X` of the unit of `semifreeMonad M`. -/
@[simp]
theorem semifreeMonad_η_app {C : Type u₁} [Category.{v₁} C] [HasBinaryCoproducts C]
    (M : Monad C) (X : C) : (semifreeMonad M).η.app X = coprod.inl :=
  rfl

/-- The component at `X` of the multiplication of `semifreeMonad M`. -/
@[simp]
theorem semifreeMonad_μ_app {C : Type u₁} [Category.{v₁} C] [HasBinaryCoproducts C]
    (M : Monad C) (X : C) :
    (semifreeMonad M).μ.app X =
      coprod.desc (𝟙 (X ⨿ M.obj X))
        (M.map (coprod.desc (M.η.app X) (𝟙 (M.obj X))) ≫ M.μ.app X ≫ coprod.inr) :=
  rfl

/-- The semifree construction as an endofunctor `Monad C ⥤ Monad C`, sending a monad
morphism `σ : M ⟶ T` to the monad morphism with components `coprod.map (𝟙 X) (σ.app X)`. -/
noncomputable def semifreeMonadFunctor (C : Type u₁) [Category.{v₁} C] [HasBinaryCoproducts C] :
    Monad C ⥤ Monad C where
  obj M := semifreeMonad M
  map {M T} σ :=
    { app := fun X => coprod.map (𝟙 X) (σ.app X)
      naturality := fun {X Y} f => by
        dsimp
        simp [σ.naturality]
      app_η := fun X => by
        dsimp
        simp
      app_μ := fun X => by
        simp only [semifreeMonad_obj, semifreeMonad_μ_app, semifreeMonad_map]
        apply coprod.hom_ext
        · rw [← Category.assoc, coprod.inl_desc]
          simp
        · rw [← Category.assoc, coprod.inr_desc]
          simp only [Category.assoc, coprod.inr_map_assoc]
          rw [coprod.inr_desc]
          have hNat := σ.naturality (coprod.desc (T.η.app X) (𝟙 (T.obj X)))
          dsimp only [Functor.id_obj] at hNat
          have hEta : M.η.app X ≫ σ.app X = T.η.app X := σ.app_η X
          dsimp only [Functor.id_obj] at hEta
          calc
            M.map (coprod.desc (M.η.app X) (𝟙 (M.obj X))) ≫ M.μ.app X ≫
                coprod.inr ≫ coprod.map (𝟙 X) (σ.app X)
              = M.map (coprod.desc (M.η.app X) (𝟙 (M.obj X))) ≫
                  (M.μ.app X ≫ σ.app X) ≫ coprod.inr := by
                simp
            _ = (M.map (coprod.desc (M.η.app X) (𝟙 (M.obj X))) ≫ M.map (σ.app X)) ≫
                  σ.app (T.obj X) ≫ T.μ.app X ≫ coprod.inr := by
                rw [σ.app_μ]
                simp only [Category.assoc]
            _ = M.map (coprod.desc (T.η.app X) (σ.app X)) ≫
                  σ.app (T.obj X) ≫ T.μ.app X ≫ coprod.inr := by
                rw [← M.map_comp, coprod.desc_comp, hEta, Category.id_comp]
            _ = (M.map (coprod.map (𝟙 X) (σ.app X)) ≫
                  M.map (coprod.desc (T.η.app X) (𝟙 (T.obj X)))) ≫
                  σ.app (T.obj X) ≫ T.μ.app X ≫ coprod.inr := by
                rw [← M.map_comp, coprod.map_desc, Category.id_comp, Category.comp_id]
                rfl
            _ = M.map (coprod.map (𝟙 X) (σ.app X)) ≫
                  (M.map (coprod.desc (T.η.app X) (𝟙 (T.obj X))) ≫ σ.app (T.obj X)) ≫
                  T.μ.app X ≫ coprod.inr := by
                simp only [Category.assoc]
            _ = M.map (coprod.map (𝟙 X) (σ.app X)) ≫ σ.app (X ⨿ T.obj X) ≫
                  T.map (coprod.desc (T.η.app X) (𝟙 (T.obj X))) ≫ T.μ.app X ≫ coprod.inr := by
                rw [hNat, Category.assoc] }
  map_id M := by
    ext X
    dsimp
    simp
  map_comp {M N T} σ τ := by
    apply MonadHom.ext
    ext X
    dsimp
    simp

/-- Evaluation of `semifreeMonadFunctor C` on a monad `M`. -/
@[simp]
theorem semifreeMonadFunctor_obj {C : Type u₁} [Category.{v₁} C] [HasBinaryCoproducts C]
    (M : Monad C) : (semifreeMonadFunctor C).obj M = semifreeMonad M :=
  rfl

/-- Component at `X` of the monad morphism `(semifreeMonadFunctor C).map σ`. -/
@[simp]
theorem semifreeMonadFunctor_map_app {C : Type u₁} [Category.{v₁} C] [HasBinaryCoproducts C]
    {M T : Monad C} (σ : M ⟶ T) (X : C) :
    ((semifreeMonadFunctor C).map σ).app X = coprod.map (𝟙 X) (σ.app X) :=
  rfl

/-- An isomorphism of monads `M ≅ T` induces an isomorphism `semifreeMonad M ≅ semifreeMonad T`. -/
noncomputable def semifreeMonadIso {C : Type u₁} [Category.{v₁} C] [HasBinaryCoproducts C]
    {M T : Monad C} (e : M ≅ T) : semifreeMonad M ≅ semifreeMonad T :=
  (semifreeMonadFunctor C).mapIso e

/-- The forward morphism of `semifreeMonadIso e` is `(semifreeMonadFunctor C).map e.hom`. -/
@[simp]
theorem semifreeMonadIso_hom {C : Type u₁} [Category.{v₁} C] [HasBinaryCoproducts C]
    {M T : Monad C} (e : M ≅ T) :
    (semifreeMonadIso e).hom = (semifreeMonadFunctor C).map e.hom :=
  rfl

/-- The inverse morphism of `semifreeMonadIso e` is `(semifreeMonadFunctor C).map e.inv`. -/
@[simp]
theorem semifreeMonadIso_inv {C : Type u₁} [Category.{v₁} C] [HasBinaryCoproducts C]
    {M T : Monad C} (e : M ≅ T) :
    (semifreeMonadIso e).inv = (semifreeMonadFunctor C).map e.inv :=
  rfl

/-- Isomorphic monads have isomorphic semifree monads. -/
theorem nonempty_semifreeMonadIso_of_nonempty_iso {C : Type u₁} [Category.{v₁} C]
    [HasBinaryCoproducts C] {M T : Monad C} (h : Nonempty (M ≅ T)) :
    Nonempty (semifreeMonad M ≅ semifreeMonad T) :=
  h.map semifreeMonadIso

/-- The Petrişan–Sarkis concrete isomorphism between the category of `M`-semialgebras and the
category of Eilenberg–Moore algebras of the semifree monad `semifreeMonad M`. -/
noncomputable def semialgebraConcreteIsoSemifreeAlgebra {C : Type u₁} [Category.{v₁} C]
    (M : Monad C) [HasBinaryCoproducts C] :
    ConcreteCategoryIso (Semialgebra.forget M) (semifreeMonad M).forget where
  hom :=
    { obj := fun X =>
        { A := X.A
          a := coprod.desc (𝟙 X.A) X.a
          unit := by
            simp only [semifreeMonad_η_app, coprod.inl_desc]
          assoc := by
            simp only [semifreeMonad_obj, semifreeMonad_μ_app, semifreeMonad_map]
            apply coprod.hom_ext
            · rw [← Category.assoc, coprod.inl_desc]
              simp
            · rw [← Category.assoc, coprod.inr_desc, coprod.inr_map_assoc, coprod.inr_desc]
              simp only [Category.assoc]
              rw [coprod.inr_desc, X.assoc, ← M.map_comp_assoc]
              have hDesc : coprod.desc (M.η.app X.A) (𝟙 (M.obj X.A)) ≫ X.a =
                  coprod.desc (𝟙 X.A) X.a ≫ (M.η.app X.A ≫ X.a) := by
                simp
              rw [hDesc, M.map_comp_assoc, M.map_comp_assoc, ← X.assoc]
              simp }
      map := fun {X Y} g =>
        { f := g.f
          h := by
            simp only [semifreeMonad_obj, semifreeMonad_map]
            apply coprod.hom_ext <;> simp } }
  inv :=
    { obj := fun Y =>
        { A := Y.A
          a := (coprod.inr : M.obj Y.A ⟶ Y.A ⨿ M.obj Y.A) ≫ Y.a
          assoc := by
            have h := Y.assoc
            simp only [semifreeMonad_obj] at h
            simp only [semifreeMonad_μ_app, semifreeMonad_map] at h
            have h' := congrArg (fun k : (Y.A ⨿ M.obj Y.A) ⨿ M.obj (Y.A ⨿ M.obj Y.A) ⟶ Y.A =>
              M.map coprod.inr ≫ coprod.inr ≫ k) h
            rw [← Category.assoc (coprod.inr : M.obj (Y.A ⨿ M.obj Y.A) ⟶ _) (coprod.desc _ _),
              coprod.inr_desc, Category.assoc, ← M.map_comp_assoc, coprod.inr_desc, Functor.map_id,
              Category.id_comp] at h'
            conv_rhs at h' =>
              rw [coprod.inr_map_assoc, ← M.map_comp_assoc]
            simpa [Category.assoc] using h' }
      map := fun {Y₁ Y₂} g =>
        { f := g.f
          h := by
            have hg := congrArg (fun k : Y₁.A ⨿ M.obj Y₁.A ⟶ Y₂.A => coprod.inr ≫ k) g.h
            simpa [Category.assoc] using hg } }
  hom_inv_id :=
    Functor.ext_of_iso
      (NatIso.ofComponents
        (fun X => Semialgebra.isoMk (Iso.refl _) (by simp))
        (fun g => by
          ext
          simp))
      (fun X => Semialgebra.ext rfl (by simp))
      (fun X => by
        ext
        have hEq : ∀ {U V : Semialgebra M} (h : U = V),
            (eqToHom h).f = eqToHom (congrArg Semialgebra.A h) := fun h => by subst h; rfl
        rw [hEq]
        rfl)
  inv_hom_id :=
    Functor.ext_of_iso
      (NatIso.ofComponents
        (fun Y => Monad.Algebra.isoMk (Iso.refl _) (by
          dsimp
          simp only [Functor.map_id, coprod.map_id_id, Category.id_comp, Category.comp_id]
          apply coprod.hom_ext
          · simpa [coprod.inl_desc] using Y.unit
          · simp))
        (fun g => by
          ext
          simp))
      (fun Y => by
        cases Y with
        | mk A a unit assoc =>
          dsimp
          congr 1
          change coprod.desc (𝟙 A) ((coprod.inr : M.obj A ⟶ A ⨿ M.obj A) ≫ a) =
            (a : A ⨿ M.obj A ⟶ A)
          apply coprod.hom_ext
          · simpa [coprod.inl_desc] using unit.symm
          · simp)
      (fun Y => by
        ext
        have hEq : ∀ {U V : (semifreeMonad M).Algebra} (h : U = V),
            (eqToHom h).f = eqToHom (congrArg Monad.Algebra.A h) := fun h => by subst h; rfl
        rw [hEq]
        rfl)
  forget_hom := rfl

/-- The carrier of `(semialgebraConcreteIsoSemifreeAlgebra M).hom.obj X` is `X.A`. -/
@[simp]
theorem semialgebraConcreteIsoSemifreeAlgebra_hom_obj_A {C : Type u₁} [Category.{v₁} C]
    (M : Monad C) [HasBinaryCoproducts C] (X : Semialgebra M) :
    ((semialgebraConcreteIsoSemifreeAlgebra M).hom.obj X).A = X.A :=
  rfl

/-- The structure morphism of `(semialgebraConcreteIsoSemifreeAlgebra M).hom.obj X` is
`coprod.desc (𝟙 X.A) X.a`. -/
@[simp]
theorem semialgebraConcreteIsoSemifreeAlgebra_hom_obj_a {C : Type u₁} [Category.{v₁} C]
    (M : Monad C) [HasBinaryCoproducts C] (X : Semialgebra M) :
    ((semialgebraConcreteIsoSemifreeAlgebra M).hom.obj X).a = coprod.desc (𝟙 X.A) X.a :=
  rfl

/-- The underlying morphism of `(semialgebraConcreteIsoSemifreeAlgebra M).hom.map g` is `g.f`. -/
@[simp]
theorem semialgebraConcreteIsoSemifreeAlgebra_hom_map_f {C : Type u₁} [Category.{v₁} C]
    (M : Monad C) [HasBinaryCoproducts C] {X Y : Semialgebra M} (g : X ⟶ Y) :
    ((semialgebraConcreteIsoSemifreeAlgebra M).hom.map g).f = g.f :=
  rfl

/-- The carrier of `(semialgebraConcreteIsoSemifreeAlgebra M).inv.obj Y` is `Y.A`. -/
@[simp]
theorem semialgebraConcreteIsoSemifreeAlgebra_inv_obj_A {C : Type u₁} [Category.{v₁} C]
    (M : Monad C) [HasBinaryCoproducts C] (Y : (semifreeMonad M).Algebra) :
    ((semialgebraConcreteIsoSemifreeAlgebra M).inv.obj Y).A = Y.A :=
  rfl

/-- The structure morphism of `(semialgebraConcreteIsoSemifreeAlgebra M).inv.obj Y` is
`coprod.inr ≫ Y.a`. -/
@[simp]
theorem semialgebraConcreteIsoSemifreeAlgebra_inv_obj_a {C : Type u₁} [Category.{v₁} C]
    (M : Monad C) [HasBinaryCoproducts C] (Y : (semifreeMonad M).Algebra) :
    ((semialgebraConcreteIsoSemifreeAlgebra M).inv.obj Y).a = (coprod.inr ≫ Y.a) :=
  rfl

/-- The underlying morphism of `(semialgebraConcreteIsoSemifreeAlgebra M).inv.map g` is `g.f`. -/
@[simp]
theorem semialgebraConcreteIsoSemifreeAlgebra_inv_map_f {C : Type u₁} [Category.{v₁} C]
    (M : Monad C) [HasBinaryCoproducts C] {Y₁ Y₂ : (semifreeMonad M).Algebra} (g : Y₁ ⟶ Y₂) :
    ((semialgebraConcreteIsoSemifreeAlgebra M).inv.map g).f = g.f :=
  rfl

end Papers.arxiv_2205_05392

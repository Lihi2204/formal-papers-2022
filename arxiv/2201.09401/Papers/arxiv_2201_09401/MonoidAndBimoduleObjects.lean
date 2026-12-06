module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Magnus Hellstrøm-Finnsen, "Hochschild
   Cohomology, Monoid Objects and Monoidal Categories", arXiv:2201.09401v1,
   https://arxiv.org/abs/2201.09401, DOI: https://doi.org/10.1007/s41980-020-00443-0. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Monoidal.Free.Basic
public import Mathlib.CategoryTheory.Monoidal.Internal.Module
public import Mathlib.Data.Matrix.Basic
public import TauCeti.CategoryTheory.Monoidal.Mod.Bimodule

import Mathlib.CategoryTheory.Monoidal.Free.Coherence

/-!
# Monoidal Coherence, Monoid Objects, and Module/Bimodule Objects

Formalization of Section 1 (`lines 870–1204`) of Magnus Hellstrøm-Finnsen,
*Hochschild cohomology, monoid objects and monoidal categories* (`arXiv:2201.09401v1`,
`hochschild_bims_jul_rev_submission.tex`), built over Mathlib's
`MonObj`, `Mon`, `ModObj`, `Mod`, `Bimod`, and `FreeMonoidalCategory`, together with TauCeti's
`Bimod.toLeftMod`.

All declarations reside in `namespace Papers.arxiv_2201_09401`.

## Main declarations

- **Monoidal coherence (Remark 1.2)**:
  - `Papers.arxiv_2201_09401.FreeMonoidalCategory.projectMapAux_eq`: any two parallel syntactic
    morphisms built from associators, unitors, and identities in `FreeMonoidalCategory.Hom` induce
    equal morphisms in any target monoidal category.
  - `Papers.arxiv_2201_09401.FreeMonoidalCategory.project_map_eq`: any two parallel morphisms in
    `FreeMonoidalCategory` have equal images under `FreeMonoidalCategory.project`.
- **Right module objects and category `RightMod` (Definition 1.6)**:
  - `Papers.arxiv_2201_09401.RightModObj`: right module object structure `(X, rsmul)` over a
    monoid object `M`, with axioms `rsmul_one`, `rsmul_assoc`, `RightModObj.rsmul_assoc_flip`,
    extensionality `RightModObj.ext`, and `RightModObj.regular`.
  - `Papers.arxiv_2201_09401.IsRightModHom`: predicate for morphisms respecting right `M`-module
    actions, closed under identities, composition, and isomorphisms.
  - `Papers.arxiv_2201_09401.RightMod`, `Papers.arxiv_2201_09401.RightMod.Hom`,
    `Papers.arxiv_2201_09401.RightMod.Hom.mk'`, `Papers.arxiv_2201_09401.RightMod.forget` (with
    `Faithful` and `ReflectsIsomorphisms`), `Papers.arxiv_2201_09401.RightMod.regular`, and
    `Papers.arxiv_2201_09401.RightMod.equivBimodTrivial` identifying `RightMod C M.X` with
    `Bimod (Mon.trivial C) M`.
- **Bimodule objects and morphism compatibility (Definition 1.7, Proposition 1.8)**:
  - `Papers.arxiv_2201_09401.Bimod.toRightMod`: forgetful functor `Bimod N M ⥤ RightMod C M.X`
    pairing with `Bimod.toLeftMod`.
  - `Papers.arxiv_2201_09401.Mod.equivBimodTrivial`: equivalence identifying `Mod C N.X` with
    `Bimod N (Mon.trivial C)`.
  - `Papers.arxiv_2201_09401.Bimod.homOfIsModHom`,
    `Papers.arxiv_2201_09401.Bimod.homEquivLeftRightHom`: lifting morphisms preserving left and
    right actions to `Bimod.Hom`.
  - `Papers.arxiv_2201_09401.Bimod.prism_comm_left_of_hom`,
    `Papers.arxiv_2201_09401.Bimod.prism_comm_right_of_hom`,
    `Papers.arxiv_2201_09401.Bimod.prism_comm_front_of_hom`,
    `Papers.arxiv_2201_09401.Bimod.prism_comm_of_hom`,
    `Papers.arxiv_2201_09401.Bimod.prism_comm_alt_of_hom`: commutativity of the 3D prism
    diagram from the proof of Proposition 1.8.
  - `Papers.arxiv_2201_09401.Bimod.homEquivModPair`,
    `Papers.arxiv_2201_09401.Bimod.existsUnique_hom_of_mod_rightMod`,
    `Papers.arxiv_2201_09401.Bimod.mem_range_toLeftMod_prod_toRightMod_map_iff`,
    `Papers.arxiv_2201_09401.Bimod.mem_range_toLeftMod_map_iff`,
    `Papers.arxiv_2201_09401.Bimod.mem_range_toRightMod_map_iff`,
    `Papers.arxiv_2201_09401.Bimod.isIso_iff_isIso_toLeftMod_and_toRightMod`: joint
    faithfulness, isomorphism reflection, and full-embedding characterization of `Bimod` relative to
    `Mod` and `RightMod`.
- **Noncommutative `ModuleCat ℤ` instantiation**:
  - `Papers.arxiv_2201_09401.matrixTwoIntMon`,
    `Papers.arxiv_2201_09401.matrixTwoInt_noncommutative`,
    `Papers.arxiv_2201_09401.matrixTwoInt_bimod_witness`: non-degenerate joint satisfiability and
    sharpness witness on `Matrix (Fin 2) (Fin 2) ℤ` in `ModuleCat ℤ`.

## Source correspondence

- `hochschild_bims_jul_rev_submission.tex`, Section 1:
  - Definition (Definition 1.1, `lines 875–925`): Mathlib `MonoidalCategory`.
  - Remark (Remark 1.2, `lines 927–930`):
    `Papers.arxiv_2201_09401.FreeMonoidalCategory.projectMapAux_eq`,
    `Papers.arxiv_2201_09401.FreeMonoidalCategory.project_map_eq`.
  - Definitions (Definition 1.3, `lines 936–1007`): Mathlib `MonObj`, `IsMonHom`, `Mon`.
  - Definitions (`lines 1011–1105`, Definition 1.6): Mathlib `ModObj`, `IsModHom`, `Mod`
    for left module objects; `Papers.arxiv_2201_09401.RightModObj`,
    `Papers.arxiv_2201_09401.IsRightModHom`, `Papers.arxiv_2201_09401.RightMod` for right
    module objects.
  - Definition (Definition 1.7, `lines 1109–1137`): Mathlib `Bimod`.
  - Proposition (Proposition 1.8, `lines 1143–1197`):
    `Papers.arxiv_2201_09401.Bimod.homOfIsModHom`,
    `Papers.arxiv_2201_09401.Bimod.homEquivLeftRightHom`,
    `Papers.arxiv_2201_09401.Bimod.prism_comm_left_of_hom`,
    `Papers.arxiv_2201_09401.Bimod.prism_comm_right_of_hom`,
    `Papers.arxiv_2201_09401.Bimod.prism_comm_front_of_hom`,
    `Papers.arxiv_2201_09401.Bimod.prism_comm_of_hom`,
    `Papers.arxiv_2201_09401.Bimod.prism_comm_alt_of_hom`.
  - Definition (`lines 1201–1203`): `Papers.arxiv_2201_09401.Bimod.toRightMod`,
    `Papers.arxiv_2201_09401.Bimod.homEquivModPair`,
    `Papers.arxiv_2201_09401.Bimod.mem_range_toLeftMod_prod_toRightMod_map_iff`,
    `Papers.arxiv_2201_09401.RightMod.equivBimodTrivial`,
    `Papers.arxiv_2201_09401.Mod.equivBimodTrivial`.
-/

public section

universe v₁ v₂ u₁ u₂

namespace Papers.arxiv_2201_09401

open CategoryTheory MonoidalCategory MonObj

/-! ### Monoidal coherence (Remark 1.2) -/

namespace FreeMonoidalCategory

/-- Any two parallel syntactic structural morphisms built out of associators, unitors, identities,
compositions, and tensor products in `FreeMonoidalCategory.Hom` evaluate to equal morphisms in any
target monoidal category `D`. -/
theorem projectMapAux_eq {A : Type u₁} {D : Type u₂} [Category.{v₂} D] [MonoidalCategory.{v₂} D]
    (f : A → D) {X Y : FreeMonoidalCategory A} (g h : FreeMonoidalCategory.Hom X Y) :
    FreeMonoidalCategory.projectMapAux f g = FreeMonoidalCategory.projectMapAux f h := by
  change FreeMonoidalCategory.projectMap f X Y ⟦g⟧ = FreeMonoidalCategory.projectMap f X Y ⟦h⟧
  rw [Subsingleton.elim (α := X ⟶ Y) ⟦g⟧ ⟦h⟧]

/-- Any two parallel morphisms in `FreeMonoidalCategory` have equal images under
`FreeMonoidalCategory.project`. -/
theorem project_map_eq {A : Type u₁} {D : Type u₂} [Category.{v₂} D] [MonoidalCategory.{v₂} D]
    (f : A → D) {X Y : FreeMonoidalCategory A} (g h : X ⟶ Y) :
    (FreeMonoidalCategory.project f).map g = (FreeMonoidalCategory.project f).map h :=
  congrArg (FreeMonoidalCategory.project f).map (Subsingleton.elim g h)

end FreeMonoidalCategory

/-! ### Right module objects and `RightMod` (Definition 1.6) -/

section RightModObj

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] (M : C) [MonObj M]

/-- A right module object over a monoid object `M` in a monoidal category `C` is an object
`X : C` equipped with a right action `rsmul : X ⊗ M ⟶ X` satisfying unitality and
associativity. -/
class RightModObj (X : C) where
  /-- The right action map `X ⊗ M ⟶ X`. -/
  rsmul : X ⊗ M ⟶ X
  /-- The multiplicative unit acts trivially on the right. -/
  rsmul_one (X) : X ◁ η[M] ≫ rsmul = (ρ_ X).hom := by cat_disch
  /-- The right action is compatible with multiplication in `M`. -/
  rsmul_assoc (X) :
      X ◁ μ[M] ≫ rsmul = (α_ X M M).inv ≫ rsmul ▷ M ≫ rsmul := by cat_disch

attribute [reassoc (attr := simp)] RightModObj.rsmul_one RightModObj.rsmul_assoc
attribute [nolint defsWithUnderscore] RightModObj.rsmul

namespace RightModObj

/-- Reassociated form of right-module associativity with the associator on the right-hand side. -/
@[reassoc]
theorem rsmul_assoc_flip (X : C) [RightModObj M X] :
    RightModObj.rsmul (M := M) (X := X) ▷ M ≫ RightModObj.rsmul (M := M) (X := X) =
      (α_ X M M).hom ≫ X ◁ μ[M] ≫ RightModObj.rsmul (M := M) (X := X) := by
  simp

/-- The regular right action of a monoid object `M` on itself via multiplication. -/
@[nolint defsWithUnderscore] abbrev regular : RightModObj M M where
  rsmul := μ[M]

attribute [local instance] regular in
@[simp]
lemma rsmul_eq_mul : RightModObj.rsmul (M := M) (X := M) = μ[M] := rfl

/-- Every object of `C` is canonically a right module over the trivial monoid `𝟙_ C`. -/
@[simps, nolint defsWithUnderscore]
instance instRightModObjTensorUnit (X : C) : RightModObj (𝟙_ C) X where
  rsmul := (ρ_ X).hom
  rsmul_assoc := by
    change X ◁ (λ_ (𝟙_ C)).hom ≫ (ρ_ X).hom =
      (α_ X (𝟙_ C) (𝟙_ C)).inv ≫ (ρ_ X).hom ▷ 𝟙_ C ≫ (ρ_ X).hom
    monoidal

@[ext]
theorem ext {X : C} (h₁ h₂ : RightModObj M X) (H : h₁.rsmul = h₂.rsmul) :
    h₁ = h₂ := by
  cases h₁
  cases h₂
  subst H
  rfl

end RightModObj

end RightModObj

section IsRightModHom

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] (M : C) [MonObj M]

/-- A morphism in `C` is a morphism of right `M`-module objects if it commutes with the right
action maps. -/
class IsRightModHom {X Y : C} [RightModObj M X] [RightModObj M Y] (f : X ⟶ Y) : Prop where
  /-- Compatibility of `f` with the right action of `M`. -/
  rsmul_hom : RightModObj.rsmul ≫ f = f ▷ M ≫ RightModObj.rsmul := by cat_disch

attribute [reassoc (attr := simp)] IsRightModHom.rsmul_hom

variable {X Y Z : C} [RightModObj M X] [RightModObj M Y] [RightModObj M Z]

/-- Identity morphisms preserve any right module action. -/
instance : IsRightModHom M (𝟙 X) where

/-- Compositions of right-module morphisms preserve the right module action. -/
instance (f : X ⟶ Y) (g : Y ⟶ Z) [IsRightModHom M f] [IsRightModHom M g] :
    IsRightModHom M (f ≫ g) where

/-- The inverse of a right-module isomorphism preserves the right module action. -/
instance (f : X ≅ Y) [IsRightModHom M f.hom] : IsRightModHom M f.inv where
  rsmul_hom := by simp [Iso.comp_inv_eq]

/-- The categorical inverse of an invertible right-module morphism preserves the right action. -/
instance (f : X ⟶ Y) [IsIso f] [IsRightModHom M f] : IsRightModHom M (inv f) where
  rsmul_hom := by simp [IsIso.comp_inv_eq]

end IsRightModHom

section RightMod

/-- A right module object bundled over a monoid object `M` in a monoidal category `C`. -/
structure RightMod (C : Type u₁) [Category.{v₁} C] [MonoidalCategory.{v₁} C] (M : C) [MonObj M]
    where
  /-- The underlying object in `C`. -/
  X : C
  /-- The right `M`-module object structure on `X`. -/
  [rightMod : RightModObj M X]

attribute [local instance] RightMod.rightMod
attribute [nolint defsWithUnderscore] RightMod.X RightMod.rightMod

namespace RightMod

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] {M : C} [MonObj M]

/-- A morphism of right `M`-module objects. -/
@[ext]
structure Hom (X Y : RightMod C M) where
  /-- The underlying morphism in `C`. -/
  hom : X.X ⟶ Y.X
  [isRightModHom : IsRightModHom M hom]

attribute [local instance] Hom.isRightModHom
attribute [nolint defsWithUnderscore] Hom.hom

/-- Construct a morphism in `RightMod C M` from an underlying morphism and compatibility with
the right action. -/
@[expose, nolint defsWithUnderscore] def Hom.mk' {X Y : RightMod C M} (f : X.X ⟶ Y.X)
    (rsmul_hom : RightModObj.rsmul ≫ f = f ▷ M ≫ RightModObj.rsmul := by cat_disch) :
    Hom X Y where
  hom := f
  isRightModHom := ⟨rsmul_hom⟩

@[simp]
theorem Hom.mk'_hom {X Y : RightMod C M} (f : X.X ⟶ Y.X)
    (rsmul_hom : RightModObj.rsmul ≫ f = f ▷ M ≫ RightModObj.rsmul) :
    (Hom.mk' f rsmul_hom).hom = f := rfl

/-- The identity morphism on a right module object. -/
@[expose, simps, nolint defsWithUnderscore]
def id (X : RightMod C M) : Hom X X where
  hom := 𝟙 X.X

/-- Inhabited instance for right module endomorphisms via the identity morphism. -/
@[nolint defsWithUnderscore]
instance homInhabited (X : RightMod C M) : Inhabited (Hom X X) :=
  ⟨id X⟩

/-- Composition of morphisms of right module objects. -/
@[expose, simps, nolint defsWithUnderscore]
def comp {X Y Z : RightMod C M} (f : Hom X Y) (g : Hom Y Z) : Hom X Z where
  hom := f.hom ≫ g.hom

/-- The category of right `M`-module objects in `C`. -/
@[nolint defsWithUnderscore]
instance : Category (RightMod C M) where
  Hom X Y := Hom X Y
  id := id
  comp f g := comp f g

@[ext]
lemma hom_ext {X Y : RightMod C M} {f₁ f₂ : X ⟶ Y} (h : f₁.hom = f₂.hom) : f₁ = f₂ :=
  Hom.ext h

@[simp]
theorem id_hom' (X : RightMod C M) : (𝟙 X : X ⟶ X).hom = 𝟙 X.X := rfl

@[simp, reassoc]
theorem comp_hom' {X Y Z : RightMod C M} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

/-- Construct an isomorphism in `RightMod C M` from an isomorphism in `C` respecting the right
action in the forward direction. -/
@[expose, simps!, nolint defsWithUnderscore]
def mkIso {X Y : RightMod C M} (e : X.X ≅ Y.X)
    (rsmul_hom : RightModObj.rsmul ≫ e.hom = e.hom ▷ M ≫ RightModObj.rsmul := by cat_disch) :
    X ≅ Y where
  hom := Hom.mk' e.hom rsmul_hom
  inv :=
    have : IsRightModHom M e.hom := ⟨rsmul_hom⟩
    ⟨e.inv⟩
  hom_inv_id := by ext; simp
  inv_hom_id := by ext; simp

variable (C M) in
/-- The forgetful functor from right `M`-module objects to `C`. -/
@[expose, simps, nolint defsWithUnderscore]
def forget : RightMod C M ⥤ C where
  obj X := X.X
  map f := f.hom

/-- The forgetful functor from `RightMod C M` to `C` is faithful. -/
instance : (forget C M).Faithful where
  map_injective h := hom_ext h

/-- The forgetful functor from `RightMod C M` to `C` reflects isomorphisms. -/
instance : (forget C M).ReflectsIsomorphisms where
  reflects f hf := by
    have : IsIso f.hom := hf
    exact ⟨⟨Hom.mk' (inv f.hom), by ext; simp, by ext; simp⟩⟩

variable (M) in
/-- A monoid object `M` regarded as a right module object over itself. -/
@[expose, simps, nolint defsWithUnderscore]
def regular : RightMod C M where
  X := M
  rightMod := .regular M

variable (M) in
/-- `RightMod C M` is inhabited by the regular right module `RightMod.regular M`. -/
@[nolint defsWithUnderscore]
instance instInhabited : Inhabited (RightMod C M) :=
  ⟨regular M⟩

end RightMod

end RightMod

/-! ### Bimodule objects, `Bimod.toRightMod`, and Proposition 1.8 -/

namespace Bimod

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]

/-- Forget the left action of a bimodule object, retaining its underlying right module object. -/
-- Reducibility lets action and map equalities compare morphisms on the unchanged carrier.
@[nolint defsWithUnderscore]
abbrev toRightMod (N M : Mon C) : Bimod N M ⥤ RightMod C M.X where
  obj X :=
    { X := X.X
      rightMod :=
        { rsmul := X.actRight
          rsmul_one := X.actRight_one
          rsmul_assoc := X.right_assoc } }
  map f := RightMod.Hom.mk' f.hom f.right_act_hom

@[simp]
theorem toRightMod_obj_X (N M : Mon C) (X : Bimod N M) :
    ((toRightMod N M).obj X).X = X.X := rfl

@[simp]
theorem toRightMod_rsmul (N M : Mon C) (X : Bimod N M) :
    ((toRightMod N M).obj X).rightMod.rsmul = X.actRight := rfl

@[simp]
theorem toRightMod_map_hom {N M : Mon C} {X Y : Bimod N M} (f : X ⟶ Y) :
    ((toRightMod N M).map f).hom = f.hom := rfl

end Bimod

namespace RightMod

attribute [local instance] rightMod Hom.isRightModHom

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]

/-- Right `M`-module objects are canonically equivalent to `(𝟙_ C)`-`M`-bimodules. -/
@[expose, nolint defsWithUnderscore]
def equivBimodTrivial (M : Mon C) : RightMod C M.X ≌ Bimod (Mon.trivial C) M where
  functor :=
    { obj X :=
        { X := X.X
          actLeft := (λ_ X.X).hom
          one_actLeft := by
            change 𝟙 (𝟙_ C) ▷ X.X ≫ (λ_ X.X).hom = (λ_ X.X).hom
            simp
          left_assoc := by
            change (λ_ (𝟙_ C)).hom ▷ X.X ≫ (λ_ X.X).hom =
              (α_ (𝟙_ C) (𝟙_ C) X.X).hom ≫ 𝟙_ C ◁ (λ_ X.X).hom ≫ (λ_ X.X).hom
            monoidal
          actRight := RightModObj.rsmul
          actRight_one := RightModObj.rsmul_one (M := M.X) X.X
          right_assoc := RightModObj.rsmul_assoc (M := M.X) X.X
          middle_assoc := by
            change (λ_ X.X).hom ▷ M.X ≫ RightModObj.rsmul =
              (α_ (𝟙_ C) X.X M.X).hom ≫ 𝟙_ C ◁ RightModObj.rsmul ≫ (λ_ X.X).hom
            rw [leftUnitor_naturality, leftUnitor_tensor_hom''_assoc, tensorHom_id] }
      map f :=
        { hom := f.hom
          left_act_hom := by
            change (λ_ _).hom ≫ f.hom = 𝟙_ C ◁ f.hom ≫ (λ_ _).hom
            simp
          right_act_hom := IsRightModHom.rsmul_hom } }
  inverse := Bimod.toRightMod (Mon.trivial C) M
  unitIso :=
    NatIso.ofComponents
      (fun X ↦
        { hom := RightMod.Hom.mk' (𝟙 X.X) (by simp)
          inv := RightMod.Hom.mk' (𝟙 X.X) (by simp)
          hom_inv_id := by ext; simp
          inv_hom_id := by ext; simp })
      (fun f ↦ by ext; simp)
  counitIso :=
    NatIso.ofComponents
      (fun B ↦
        _root_.Bimod.isoOfIso (Iso.refl B.X)
          (by
            have h1 : 𝟙 (Mon.trivial C).X ▷ B.X ≫ B.actLeft = (λ_ B.X).hom := B.one_actLeft
            rw [id_whiskerRight, Category.id_comp] at h1
            change (λ_ B.X).hom ≫ 𝟙 B.X = (Mon.trivial C).X ◁ 𝟙 B.X ≫ B.actLeft
            rw [whiskerLeft_id, Category.id_comp, Category.comp_id, h1])
          (by
            change B.actRight ≫ 𝟙 B.X = 𝟙 B.X ▷ M.X ≫ B.actRight
            rw [Category.comp_id, id_whiskerRight, Category.id_comp]))
      (fun {X Y} f ↦ by
        ext
        change f.hom ≫ 𝟙 Y.X = 𝟙 X.X ≫ f.hom
        simp)
  functor_unitIso_comp X := by
    ext
    change 𝟙 X.X ≫ 𝟙 X.X = 𝟙 X.X
    simp

@[simp]
theorem equivBimodTrivial_functor_obj_X (M : Mon C) (X : RightMod C M.X) :
    ((equivBimodTrivial M).functor.obj X).X = X.X := rfl

@[simp]
theorem equivBimodTrivial_functor_obj_actLeft (M : Mon C) (X : RightMod C M.X) :
    ((equivBimodTrivial M).functor.obj X).actLeft = (λ_ X.X).hom := rfl

@[simp]
theorem equivBimodTrivial_functor_obj_actRight (M : Mon C) (X : RightMod C M.X) :
    ((equivBimodTrivial M).functor.obj X).actRight = RightModObj.rsmul (M := M.X) (X := X.X) :=
  rfl

@[simp]
theorem equivBimodTrivial_functor_map_hom {M : Mon C} {X Y : RightMod C M.X} (f : X ⟶ Y) :
    ((equivBimodTrivial M).functor.map f).hom = f.hom := rfl

@[simp]
theorem equivBimodTrivial_inverse (M : Mon C) :
    (equivBimodTrivial M).inverse = Bimod.toRightMod (Mon.trivial C) M := rfl

@[simp]
theorem equivBimodTrivial_unitIso_hom_app_hom (M : Mon C) (X : RightMod C M.X) :
    ((equivBimodTrivial M).unitIso.hom.app X).hom = 𝟙 X.X := rfl

@[simp]
theorem equivBimodTrivial_unitIso_inv_app_hom (M : Mon C) (X : RightMod C M.X) :
    ((equivBimodTrivial M).unitIso.inv.app X).hom = 𝟙 X.X := rfl

@[simp]
theorem equivBimodTrivial_counitIso_hom_app_hom (M : Mon C) (B : Bimod (Mon.trivial C) M) :
    ((equivBimodTrivial M).counitIso.hom.app B).hom = 𝟙 B.X := rfl

@[simp]
theorem equivBimodTrivial_counitIso_inv_app_hom (M : Mon C) (B : Bimod (Mon.trivial C) M) :
    ((equivBimodTrivial M).counitIso.inv.app B).hom = 𝟙 B.X := rfl

end RightMod

namespace Mod

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]

/-- Left `N`-module objects are canonically equivalent to `N`-`(𝟙_ C)`-bimodules. -/
@[expose, nolint defsWithUnderscore]
def equivBimodTrivial (N : Mon C) : Mod C N.X ≌ Bimod N (Mon.trivial C) where
  functor :=
    { obj X :=
        { X := X.X
          actLeft := ModObj.smul (M := N.X) (X := X.X)
          one_actLeft := ModObj.one_smul_self N.X X.X
          left_assoc := ModObj.mul_smul_self N.X X.X
          actRight := (ρ_ X.X).hom
          actRight_one := by
            change X.X ◁ 𝟙 (𝟙_ C) ≫ (ρ_ X.X).hom = (ρ_ X.X).hom
            simp
          right_assoc := by
            change X.X ◁ (λ_ (𝟙_ C)).hom ≫ (ρ_ X.X).hom =
              (α_ X.X (𝟙_ C) (𝟙_ C)).inv ≫ (ρ_ X.X).hom ▷ 𝟙_ C ≫ (ρ_ X.X).hom
            monoidal
          middle_assoc := by
            change ModObj.smul (M := N.X) (X := X.X) ▷ 𝟙_ C ≫ (ρ_ X.X).hom =
              (α_ N.X X.X (𝟙_ C)).hom ≫ N.X ◁ (ρ_ X.X).hom ≫ ModObj.smul (M := N.X) (X := X.X)
            rw [rightUnitor_naturality]
            simp }
      map f :=
        { hom := f.hom
          left_act_hom := IsModHom.smul_hom
          right_act_hom := by
            change (ρ_ _).hom ≫ f.hom = f.hom ▷ 𝟙_ C ≫ (ρ_ _).hom
            simp } }
  inverse := Bimod.toLeftMod N (Mon.trivial C)
  unitIso :=
    NatIso.ofComponents
      (fun X ↦
        { hom := Mod.Hom.mk' (𝟙 X.X) (by simp)
          inv := Mod.Hom.mk' (𝟙 X.X) (by simp)
          hom_inv_id := by ext; simp
          inv_hom_id := by ext; simp })
      (fun f ↦ by ext; simp)
  counitIso :=
    NatIso.ofComponents
      (fun B ↦
        _root_.Bimod.isoOfIso (Iso.refl B.X)
          (by
            change B.actLeft ≫ 𝟙 B.X = N.X ◁ 𝟙 B.X ≫ B.actLeft
            rw [Category.comp_id, whiskerLeft_id, Category.id_comp])
          (by
            have h1 : B.X ◁ 𝟙 (Mon.trivial C).X ≫ B.actRight = (ρ_ B.X).hom := B.actRight_one
            rw [whiskerLeft_id, Category.id_comp] at h1
            change (ρ_ B.X).hom ≫ 𝟙 B.X = 𝟙 B.X ▷ (Mon.trivial C).X ≫ B.actRight
            rw [id_whiskerRight, Category.id_comp, Category.comp_id, h1]))
      (fun {X Y} f ↦ by
        ext
        change f.hom ≫ 𝟙 Y.X = 𝟙 X.X ≫ f.hom
        simp)
  functor_unitIso_comp X := by
    ext
    change 𝟙 X.X ≫ 𝟙 X.X = 𝟙 X.X
    simp

@[simp]
theorem equivBimodTrivial_functor_obj_X (N : Mon C) (X : Mod C N.X) :
    ((equivBimodTrivial N).functor.obj X).X = X.X := rfl

@[simp]
theorem equivBimodTrivial_functor_obj_actLeft (N : Mon C) (X : Mod C N.X) :
    ((equivBimodTrivial N).functor.obj X).actLeft = ModObj.smul (M := N.X) (X := X.X) := rfl

@[simp]
theorem equivBimodTrivial_functor_obj_actRight (N : Mon C) (X : Mod C N.X) :
    ((equivBimodTrivial N).functor.obj X).actRight = (ρ_ X.X).hom := rfl

@[simp]
theorem equivBimodTrivial_functor_map_hom {N : Mon C} {X Y : Mod C N.X} (f : X ⟶ Y) :
    ((equivBimodTrivial N).functor.map f).hom = f.hom := rfl

@[simp]
theorem equivBimodTrivial_inverse (N : Mon C) :
    (equivBimodTrivial N).inverse = Bimod.toLeftMod N (Mon.trivial C) := rfl

@[simp]
theorem equivBimodTrivial_unitIso_hom_app_hom (N : Mon C) (X : Mod C N.X) :
    ((equivBimodTrivial N).unitIso.hom.app X).hom = 𝟙 X.X := rfl

@[simp]
theorem equivBimodTrivial_unitIso_inv_app_hom (N : Mon C) (X : Mod C N.X) :
    ((equivBimodTrivial N).unitIso.inv.app X).hom = 𝟙 X.X := rfl

@[simp]
theorem equivBimodTrivial_counitIso_hom_app_hom (N : Mon C) (B : Bimod N (Mon.trivial C)) :
    ((equivBimodTrivial N).counitIso.hom.app B).hom = 𝟙 B.X := rfl

@[simp]
theorem equivBimodTrivial_counitIso_inv_app_hom (N : Mon C) (B : Bimod N (Mon.trivial C)) :
    ((equivBimodTrivial N).counitIso.inv.app B).hom = 𝟙 B.X := rfl

end Mod

namespace Bimod

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]

/-- Construct a morphism of `N`-`M`-bimodule objects from an underlying morphism `f : X.X ⟶ Y.X`
preserving the left `N`-action and the right `M`-action (Proposition 1.8). -/
@[expose, simps, nolint defsWithUnderscore]
def homOfIsModHom {N M : Mon C} {X Y : Bimod N M} (f : X.X ⟶ Y.X)
    (hfL : X.actLeft ≫ f = N.X ◁ f ≫ Y.actLeft)
    (hfR : X.actRight ≫ f = f ▷ M.X ≫ Y.actRight) : X ⟶ Y where
  hom := f
  left_act_hom := hfL
  right_act_hom := hfR

/-- Morphisms `X ⟶ Y` in `Bimod N M` are canonically equivalent to underlying morphisms
`f : X.X ⟶ Y.X` commuting with both the left `N`-action and the right `M`-action. -/
@[expose, simps, nolint defsWithUnderscore]
def homEquivLeftRightHom {N M : Mon C} (X Y : Bimod N M) :
    (X ⟶ Y) ≃
      { f : X.X ⟶ Y.X //
        X.actLeft ≫ f = N.X ◁ f ≫ Y.actLeft ∧
          X.actRight ≫ f = f ▷ M.X ≫ Y.actRight } where
  toFun F := ⟨F.hom, F.left_act_hom, F.right_act_hom⟩
  invFun f := homOfIsModHom f.1 f.2.1 f.2.2
  left_inv F := by ext; rfl
  right_inv _ := rfl

/-- Back face of the 3D prism diagram in the proof of Proposition 1.8: applying `actLeft`
then `actRight` then `f` equals applying `(N.X ◁ f) ▷ M.X` then `actLeft` then `actRight`. -/
theorem prism_comm_left_of_hom {N M : Mon C} {X Y : Bimod N M} (f : X.X ⟶ Y.X)
    (hfL : X.actLeft ≫ f = N.X ◁ f ≫ Y.actLeft)
    (hfR : X.actRight ≫ f = f ▷ M.X ≫ Y.actRight) :
    (X.actLeft ▷ M.X) ≫ X.actRight ≫ f =
      ((N.X ◁ f) ▷ M.X) ≫ (Y.actLeft ▷ M.X) ≫ Y.actRight := by
  rw [hfR, ← comp_whiskerRight_assoc, hfL, comp_whiskerRight_assoc]

/-- Front face of the 3D prism diagram in the proof of Proposition 1.8: applying `α`,
`N.X ◁ actRight`, `actLeft`, then `f` equals applying `(N.X ◁ f) ▷ M.X`, `α`, `N.X ◁ actRight`,
then `actLeft`. -/
theorem prism_comm_right_of_hom {N M : Mon C} {X Y : Bimod N M} (f : X.X ⟶ Y.X)
    (hfL : X.actLeft ≫ f = N.X ◁ f ≫ Y.actLeft)
    (hfR : X.actRight ≫ f = f ▷ M.X ≫ Y.actRight) :
    (α_ N.X X.X M.X).hom ≫ (N.X ◁ X.actRight) ≫ X.actLeft ≫ f =
      ((N.X ◁ f) ▷ M.X) ≫ (α_ N.X Y.X M.X).hom ≫ (N.X ◁ Y.actRight) ≫ Y.actLeft := by
  rw [hfL, ← whiskerLeft_comp_assoc, hfR, whiskerLeft_comp_assoc,
    associator_naturality_middle_assoc]

/-- Front-top face of the 3D prism diagram factored directly through `N.X ◁ (f ▷ M.X)`. -/
theorem prism_comm_front_of_hom {N M : Mon C} {X Y : Bimod N M} (f : X.X ⟶ Y.X)
    (hfL : X.actLeft ≫ f = N.X ◁ f ≫ Y.actLeft)
    (hfR : X.actRight ≫ f = f ▷ M.X ≫ Y.actRight) :
    (α_ N.X X.X M.X).hom ≫ (N.X ◁ X.actRight) ≫ X.actLeft ≫ f =
      (α_ N.X X.X M.X).hom ≫ (N.X ◁ (f ▷ M.X)) ≫ (N.X ◁ Y.actRight) ≫ Y.actLeft := by
  rw [prism_comm_right_of_hom f hfL hfR, associator_naturality_middle_assoc]

/-- Full 3D prism commutativity from Proposition 1.8 (`lines 1152–1193`): both paths from
`(N.X ⊗ X.X) ⊗ M.X` through `α`, `actLeft`, `actRight`, and `f` to `Y.X` commute. -/
theorem prism_comm_of_hom {N M : Mon C} {X Y : Bimod N M} (f : X.X ⟶ Y.X)
    (hfL : X.actLeft ≫ f = N.X ◁ f ≫ Y.actLeft)
    (hfR : X.actRight ≫ f = f ▷ M.X ≫ Y.actRight) :
    (X.actLeft ▷ M.X) ≫ X.actRight ≫ f =
      ((N.X ◁ f) ▷ M.X) ≫ (α_ N.X Y.X M.X).hom ≫ (N.X ◁ Y.actRight) ≫ Y.actLeft := by
  rw [prism_comm_left_of_hom f hfL hfR, _root_.Bimod.middle_assoc]

/-- Opposite diagonal of the 3D prism diagram from Proposition 1.8. -/
theorem prism_comm_alt_of_hom {N M : Mon C} {X Y : Bimod N M} (f : X.X ⟶ Y.X)
    (hfL : X.actLeft ≫ f = N.X ◁ f ≫ Y.actLeft)
    (hfR : X.actRight ≫ f = f ▷ M.X ≫ Y.actRight) :
    (α_ N.X X.X M.X).hom ≫ (N.X ◁ X.actRight) ≫ X.actLeft ≫ f =
      ((N.X ◁ f) ▷ M.X) ≫ (Y.actLeft ▷ M.X) ≫ Y.actRight := by
  rw [prism_comm_right_of_hom f hfL hfR, ← _root_.Bimod.middle_assoc]

/-- The forgetful functor from `Bimod N M` to `C` is faithful. -/
local instance forget_faithful (N M : Mon C) :
    (_root_.Bimod.forget (C := C) (A := N) (B := M)).Faithful where
  map_injective h := _root_.Bimod.hom_ext _ _ h

/-- The forgetful functor from `Bimod N M` to `C` reflects isomorphisms. -/
local instance forget_reflectsIsomorphisms (N M : Mon C) :
    (_root_.Bimod.forget (C := C) (A := N) (B := M)).ReflectsIsomorphisms where
  reflects {X Y} f hf := by
    have : IsIso f.hom := hf
    exact ⟨⟨(_root_.Bimod.isoOfIso (asIso f.hom) f.left_act_hom f.right_act_hom).inv,
      by ext; simp, by ext; simp⟩⟩

/-- Forgetting the right action is a faithful functor from `Bimod N M` to `Mod C N.X`. -/
local instance toLeftMod_faithful (N M : Mon C) :
    (CategoryTheory.Bimod.toLeftMod N M).Faithful where
  map_injective h := _root_.Bimod.hom_ext _ _ congr(($h).hom)

/-- Forgetting the left action is a faithful functor from `Bimod N M` to `RightMod C M.X`. -/
instance toRightMod_faithful (N M : Mon C) : (toRightMod N M).Faithful where
  map_injective h := _root_.Bimod.hom_ext _ _ congr(($h).hom)

/-- The pair functor `(toLeftMod N M, toRightMod N M)` into `Mod C N.X × RightMod C M.X` is
faithful. -/
instance prod_toLeftMod_toRightMod_faithful (N M : Mon C) :
    ((CategoryTheory.Bimod.toLeftMod N M).prod' (toRightMod N M)).Faithful where
  map_injective h := _root_.Bimod.hom_ext _ _ congr(($h).1.hom)

/-- Equivalence between `Bimod N M` morphisms and pairs of `Mod C N.X` and `RightMod C M.X`
morphisms agreeing on the underlying morphism in `C`. -/
@[expose, simps!, nolint defsWithUnderscore]
def homEquivModPair {N M : Mon C} (X Y : Bimod N M) :
    (X ⟶ Y) ≃
      { p : ((CategoryTheory.Bimod.toLeftMod N M).obj X ⟶
            (CategoryTheory.Bimod.toLeftMod N M).obj Y) ×
          ((toRightMod N M).obj X ⟶ (toRightMod N M).obj Y) // p.1.hom = p.2.hom } where
  toFun F := ⟨((CategoryTheory.Bimod.toLeftMod N M).map F, (toRightMod N M).map F), rfl⟩
  invFun p :=
    homOfIsModHom p.1.1.hom
      (by simpa using p.1.1.isModHom.smul_hom)
      (by
        have hR := p.1.2.isRightModHom.rsmul_hom
        change X.actRight ≫ p.1.2.hom = p.1.2.hom ▷ M.X ≫ Y.actRight at hR
        rwa [← p.2] at hR)
  left_inv F := by ext; rfl
  right_inv p := by
    rcases p with ⟨⟨g, h⟩, hgh⟩
    apply Subtype.ext
    ext
    · rfl
    · exact hgh

/-- Existence and uniqueness of a `Bimod N M` morphism lifting compatible left- and
right-module morphisms. -/
theorem existsUnique_hom_of_mod_rightMod {N M : Mon C} {X Y : Bimod N M}
    (g : (CategoryTheory.Bimod.toLeftMod N M).obj X ⟶
      (CategoryTheory.Bimod.toLeftMod N M).obj Y)
    (h : (toRightMod N M).obj X ⟶ (toRightMod N M).obj Y) (hgh : g.hom = h.hom) :
    ∃! F : X ⟶ Y,
      (CategoryTheory.Bimod.toLeftMod N M).map F = g ∧ (toRightMod N M).map F = h := by
  refine ⟨(homEquivModPair X Y).symm ⟨(g, h), hgh⟩, ?_, ?_⟩
  · constructor <;> ext
    · rfl
    · exact hgh
  · intro F ⟨hL, _⟩
    apply _root_.Bimod.hom_ext
    exact congrArg Mod.Hom.hom hL

/-- A pair `(g, h)` in `Mod C N.X × RightMod C M.X` lies in the image of
`(toLeftMod N M).prod' (toRightMod N M)` if and only if `g` and `h` induce the same underlying
morphism in `C`. -/
theorem mem_range_toLeftMod_prod_toRightMod_map_iff {N M : Mon C} {X Y : Bimod N M}
    (g : (CategoryTheory.Bimod.toLeftMod N M).obj X ⟶
      (CategoryTheory.Bimod.toLeftMod N M).obj Y)
    (h : (toRightMod N M).obj X ⟶ (toRightMod N M).obj Y) :
    (∃ F : X ⟶ Y,
      ((CategoryTheory.Bimod.toLeftMod N M).prod' (toRightMod N M)).map F = (g, h)) ↔
      g.hom = h.hom := by
  constructor
  · rintro ⟨F, hF⟩
    have hL : (CategoryTheory.Bimod.toLeftMod N M).map F = g := congrArg (fun p ↦ p.1) hF
    have hR : (toRightMod N M).map F = h := congrArg (fun p ↦ p.2) hF
    exact (congrArg Mod.Hom.hom hL).symm.trans (congrArg RightMod.Hom.hom hR)
  · intro hgh
    obtain ⟨F, ⟨hL, hR⟩, _⟩ := existsUnique_hom_of_mod_rightMod g h hgh
    exact ⟨F, Prod.ext hL hR⟩

/-- A morphism in `Mod C N.X` lifts to `Bimod N M` if and only if its underlying morphism in `C`
preserves the right `M`-action. -/
theorem mem_range_toLeftMod_map_iff {N M : Mon C} {X Y : Bimod N M}
    (g : (CategoryTheory.Bimod.toLeftMod N M).obj X ⟶ (CategoryTheory.Bimod.toLeftMod N M).obj Y) :
    (∃ F : X ⟶ Y, (CategoryTheory.Bimod.toLeftMod N M).map F = g) ↔
      X.actRight ≫ g.hom = g.hom ▷ M.X ≫ Y.actRight := by
  constructor
  · rintro ⟨F, rfl⟩
    exact F.right_act_hom
  · intro hgR
    refine ⟨homOfIsModHom g.hom (by simpa using g.isModHom.smul_hom) hgR, ?_⟩
    ext
    rfl

/-- A morphism in `RightMod C M.X` lifts to `Bimod N M` if and only if its underlying morphism in
`C` preserves the left `N`-action. -/
theorem mem_range_toRightMod_map_iff {N M : Mon C} {X Y : Bimod N M}
    (h : (toRightMod N M).obj X ⟶ (toRightMod N M).obj Y) :
    (∃ F : X ⟶ Y, (toRightMod N M).map F = h) ↔
      X.actLeft ≫ h.hom = N.X ◁ h.hom ≫ Y.actLeft := by
  constructor
  · rintro ⟨F, rfl⟩
    exact F.left_act_hom
  · intro hhL
    have hR := h.isRightModHom.rsmul_hom
    change X.actRight ≫ h.hom = h.hom ▷ M.X ≫ Y.actRight at hR
    refine ⟨homOfIsModHom h.hom hhL hR, ?_⟩
    ext
    rfl

/-- A morphism `F : X ⟶ Y` in `Bimod N M` is an isomorphism if and only if its images in
`Mod C N.X` and `RightMod C M.X` are both isomorphisms (and in fact either one suffices). -/
theorem isIso_iff_isIso_toLeftMod_and_toRightMod {N M : Mon C} {X Y : Bimod N M}
    (F : X ⟶ Y) :
    IsIso F ↔
      IsIso ((CategoryTheory.Bimod.toLeftMod N M).map F) ∧ IsIso ((toRightMod N M).map F) := by
  constructor
  · rintro ⟨G, hFG, hGF⟩
    refine ⟨⟨⟨(CategoryTheory.Bimod.toLeftMod N M).map G, ?_, ?_⟩⟩,
      ⟨⟨(toRightMod N M).map G, ?_, ?_⟩⟩⟩
    · ext; exact congrArg _root_.Bimod.Hom.hom hFG
    · ext; exact congrArg _root_.Bimod.Hom.hom hGF
    · ext; exact congrArg _root_.Bimod.Hom.hom hFG
    · ext; exact congrArg _root_.Bimod.Hom.hom hGF
  · rintro ⟨⟨⟨g, hLg, hgL⟩⟩, _⟩
    have hF : IsIso ((_root_.Bimod.forget (C := C) (A := N) (B := M)).map F) :=
      ⟨⟨g.hom, congrArg Mod.Hom.hom hLg, congrArg Mod.Hom.hom hgL⟩⟩
    exact (isIso_iff_of_reflects_iso F (_root_.Bimod.forget (C := C) (A := N) (B := M))).mp hF

end Bimod

/-! ### Noncommutative instantiation in `ModuleCat ℤ` -/

section Witness

/-- The ring of `2 × 2` integer matrices used to witness noncommutativity in `ModuleCat ℤ`. -/
@[nolint defsWithUnderscore]
abbrev Mat2Z : Type := Matrix (Fin 2) (Fin 2) ℤ

/-- The noncommutative ring `Matrix (Fin 2) (Fin 2) ℤ` viewed as a monoid object in
`ModuleCat ℤ` via `ModuleCat.MonModuleEquivalenceAlgebra.inverseObj`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def matrixTwoIntMon : Mon (ModuleCat.{0} ℤ) :=
  { X := ModuleCat.of ℤ (AlgCat.of ℤ Mat2Z)
    mon := ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of ℤ Mat2Z) }

private def matE12 : Mat2Z :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then (1 : ℤ) else 0

private def matE21 : Mat2Z :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then (1 : ℤ) else 0

/-- `matrixTwoIntMon` is genuinely noncommutative in `ModuleCat ℤ`. -/
theorem matrixTwoInt_noncommutative :
    ∃ a b : matrixTwoIntMon.X,
      μ[matrixTwoIntMon.X] (TensorProduct.tmul ℤ a b) ≠
        μ[matrixTwoIntMon.X] (TensorProduct.tmul ℤ b a) := by
  refine ⟨(matE12 : Mat2Z), (matE21 : Mat2Z), ?_⟩
  intro h
  have h00 : (matE12 * matE21) 0 0 = (matE21 * matE12) 0 0 :=
    congrArg (fun m : Mat2Z ↦ m 0 0) h
  simp [matE12, matE21, Matrix.mul_apply] at h00

private noncomputable def matLeftMul (a : Mat2Z) : matrixTwoIntMon.X ⟶ matrixTwoIntMon.X :=
  ModuleCat.ofHom (X := Mat2Z) (Y := Mat2Z)
    { toFun := fun x ↦ a * x
      map_add' := fun x y ↦ mul_add a x y
      map_smul' := fun r x ↦ mul_smul_comm r a x }

private noncomputable def matRightMul (a : Mat2Z) : matrixTwoIntMon.X ⟶ matrixTwoIntMon.X :=
  ModuleCat.ofHom (X := Mat2Z) (Y := Mat2Z)
    { toFun := fun x ↦ x * a
      map_add' := fun x y ↦ add_mul x y a
      map_smul' := fun r x ↦ smul_mul_assoc r x a }

/-- Non-degenerate joint satisfiability and sharpness witness on `matrixTwoIntMon`:
- The regular bimodule `Bimod.regular matrixTwoIntMon` supports a non-identity bimodule
  endomorphism `2 • 𝟙 _` constructed via `Bimod.homOfIsModHom` and satisfying
  `Bimod.prism_comm_of_hom`.
- Left multiplication by a noncentral matrix is a right-module morphism in `RightMod` that does
  not preserve the left action (hence does not lift along `Bimod.toRightMod`).
- Right multiplication by a noncentral matrix is a left-module morphism in `Mod` that does not
  preserve the right action (hence does not lift along `Bimod.toLeftMod`). -/
theorem matrixTwoInt_bimod_witness :
    let B := _root_.Bimod.regular matrixTwoIntMon
    (∃ F : B ⟶ B, F ≠ 𝟙 B ∧
      (B.actLeft ▷ matrixTwoIntMon.X) ≫ B.actRight ≫ F.hom =
        ((matrixTwoIntMon.X ◁ F.hom) ▷ matrixTwoIntMon.X) ≫
          (α_ matrixTwoIntMon.X B.X matrixTwoIntMon.X).hom ≫
          (matrixTwoIntMon.X ◁ B.actRight) ≫ B.actLeft) ∧
      (∃ h : (Bimod.toRightMod matrixTwoIntMon matrixTwoIntMon).obj B ⟶
          (Bimod.toRightMod matrixTwoIntMon matrixTwoIntMon).obj B,
        ¬ ∃ F : B ⟶ B, (Bimod.toRightMod matrixTwoIntMon matrixTwoIntMon).map F = h) ∧
      (∃ g : (CategoryTheory.Bimod.toLeftMod matrixTwoIntMon matrixTwoIntMon).obj B ⟶
          (CategoryTheory.Bimod.toLeftMod matrixTwoIntMon matrixTwoIntMon).obj B,
        ¬ ∃ F : B ⟶ B,
          (CategoryTheory.Bimod.toLeftMod matrixTwoIntMon matrixTwoIntMon).map F = g) := by
  intro B
  have h2L : B.actLeft ≫ ((2 : ℤ) • 𝟙 B.X) =
      matrixTwoIntMon.X ◁ ((2 : ℤ) • 𝟙 B.X) ≫ B.actLeft := by
    rw [two_zsmul]
    refine ModuleCat.MonoidalCategory.tensor_ext fun (x y : Mat2Z) ↦ ?_
    change x * y + x * y = x * (y + y)
    exact (mul_add x y y).symm
  have h2R : B.actRight ≫ ((2 : ℤ) • 𝟙 B.X) =
      ((2 : ℤ) • 𝟙 B.X) ▷ matrixTwoIntMon.X ≫ B.actRight := by
    rw [two_zsmul]
    refine ModuleCat.MonoidalCategory.tensor_ext fun (x y : Mat2Z) ↦ ?_
    change x * y + x * y = (x + x) * y
    exact (add_mul x x y).symm
  have hFne : Bimod.homOfIsModHom ((2 : ℤ) • 𝟙 B.X) h2L h2R ≠ 𝟙 B := by
    intro h
    have h1 := congrArg (fun φ : B ⟶ B ↦ φ.hom ((1 : Mat2Z) : B.X)) h
    have h00 : (((2 : ℤ) • (1 : Mat2Z)) 0 0) = ((1 : Mat2Z) 0 0) :=
      congrArg (fun m : Mat2Z ↦ m 0 0) h1
    simp at h00
  have hR_not : ¬ B.actLeft ≫ matLeftMul matE12 =
      matrixTwoIntMon.X ◁ matLeftMul matE12 ≫ B.actLeft := by
    intro h
    have heq := congrArg
      (fun φ : (matrixTwoIntMon.X ⊗ matrixTwoIntMon.X : ModuleCat ℤ) ⟶ matrixTwoIntMon.X ↦
        φ (TensorProduct.tmul ℤ (matE21 : matrixTwoIntMon.X) ((1 : Mat2Z) : matrixTwoIntMon.X))) h
    have h00 : (matE12 * (matE21 * (1 : Mat2Z))) 0 0 =
        (matE21 * (matE12 * (1 : Mat2Z))) 0 0 :=
      congrArg (fun m : Mat2Z ↦ m 0 0) heq
    simp [matE12, matE21, Matrix.mul_apply] at h00
  have hL_not : ¬ B.actRight ≫ matRightMul matE12 =
      matRightMul matE12 ▷ matrixTwoIntMon.X ≫ B.actRight := by
    intro h
    have heq := congrArg
      (fun φ : (matrixTwoIntMon.X ⊗ matrixTwoIntMon.X : ModuleCat ℤ) ⟶ matrixTwoIntMon.X ↦
        φ (TensorProduct.tmul ℤ ((1 : Mat2Z) : matrixTwoIntMon.X) (matE21 : matrixTwoIntMon.X))) h
    have h00 : (((1 : Mat2Z) * matE21) * matE12) 0 0 =
        (((1 : Mat2Z) * matE12) * matE21) 0 0 :=
      congrArg (fun m : Mat2Z ↦ m 0 0) heq
    simp [matE12, matE21, Matrix.mul_apply] at h00
  refine ⟨⟨Bimod.homOfIsModHom ((2 : ℤ) • 𝟙 B.X) h2L h2R, hFne,
      Bimod.prism_comm_of_hom ((2 : ℤ) • 𝟙 B.X) h2L h2R⟩, ?_, ?_⟩
  · refine ⟨RightMod.Hom.mk'
      (X := (Bimod.toRightMod matrixTwoIntMon matrixTwoIntMon).obj B)
      (Y := (Bimod.toRightMod matrixTwoIntMon matrixTwoIntMon).obj B)
      (matLeftMul matE12) (by
        refine ModuleCat.MonoidalCategory.tensor_ext fun (x y : Mat2Z) ↦ ?_
        change matE12 * (x * y) = (matE12 * x) * y
        exact (_root_.mul_assoc matE12 x y).symm), ?_⟩
    rw [Bimod.mem_range_toRightMod_map_iff]
    exact hR_not
  · refine ⟨Mod.Hom.mk'
      (M := (CategoryTheory.Bimod.toLeftMod matrixTwoIntMon matrixTwoIntMon).obj B)
      (N := (CategoryTheory.Bimod.toLeftMod matrixTwoIntMon matrixTwoIntMon).obj B)
      (matRightMul matE12) (by
        refine ModuleCat.MonoidalCategory.tensor_ext fun (x y : Mat2Z) ↦ ?_
        change (x * y) * matE12 = x * (y * matE12)
        exact _root_.mul_assoc x y matE12), ?_⟩
    rw [Bimod.mem_range_toLeftMod_map_iff]
    exact hL_not

end Witness

end Papers.arxiv_2201_09401

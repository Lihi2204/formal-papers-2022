module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Z. Lyu, X. Xie, H. Kou, "A note on the
   category of c-spaces", arXiv:2211.12734, https://arxiv.org/abs/2211.12734, DOI:
   https://doi.org/10.46298/entics.10362. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Topology.DomainTopology.DirectedTopCat

/-!
# Core Definitions: Exponential Objects, $\mathbf{CS}$, $\mathbf{LFC}$, and Product Homeomorphisms

This module defines the category-theoretic and topological structures used throughout the
formalization of Z. Lyu, X. Xie, and H. Kou, *A Note on the Category of c-spaces*
(`arXiv:2211.12734v2`):

- **Definition 2.3 (`ExponentialObject`)**: exponential object $Y^X$ with evaluation
  $\mathrm{App} : Y^X \times X \to Y$ and unique curried transpose $\bar{f} : Z \to Y^X$ in a
  cartesian monoidal category (`CartesianMonoidalCategory`), together with
  `ExponentialObject.ofClosed`, `ExponentialObject.closedOfForall`,
  `forall_nonempty_exponentialObject_iff_closed`, and
  `forall_nonempty_exponentialObject_iff_monoidalClosed`.
- **Categories $\mathbf{CS}$ (`CSpaceCat`) and $\mathbf{LFC}$ (`LFCSpaceCat`)**:
  full subcategories of `TopCat.{u}` cutting out $T_0$ $c$-spaces (`cSpaceProperty`) and locally
  finitary compact spaces (`lfcSpaceProperty`), equipped with their canonical finite topological
  products (`cartesianMonoidalOfTopSubcat`, `instCartesianMonoidalCategoryCSpaceCat`,
  `instCartesianMonoidalCategoryLFCSpaceCat`).
- **General product-point homeomorphism (`prodPointHomeomorph`)**: for any full subcategory of
  `TopCat.{u}` closed under `PUnit` and binary topological products, any `CartesianMonoidalCategory`
  structure realizes `A ⊗ B` via a canonical homeomorphism `(A ⊗ B).obj ≃ₜ A.obj × B.obj`.
-/

public section

namespace Papers.arxiv_2211_12734

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open TopologicalSpace

universe u v

/-! ### Definition 2.3: Exponential Objects in Categories with Binary Products -/

/-- **Definition 2.3 (Exponential Object)**:
Given two objects `X, Y` in a category `C` with binary products (`CartesianMonoidalCategory C`),
an *exponential object* from `X` to `Y` consists of an object `expObj` ($Y^X$) together with an
evaluation morphism `app : expObj ⊗ X ⟶ Y` ($\mathrm{App} : Y^X \times X \to Y$) such that for
every object `Z` and morphism `f : Z ⊗ X ⟶ Y`, there exists a unique transpose morphism
`curry f : Z ⟶ expObj` ($\bar{f} : Z \to Y^X$) making the diagram
`(curry f ▷ X) ≫ app = f` ($\mathrm{App} \circ (\bar{f} \times \mathrm{id}_X) = f$) commute. -/
structure ExponentialObject {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    (X Y : C) where
  /-- The exponential object $Y^X$. -/
  expObj : C
  /-- The evaluation morphism $\mathrm{App} : Y^X \times X \to Y$. -/
  app : expObj ⊗ X ⟶ Y
  /-- The curried transpose $\bar{f} : Z \to Y^X$ of $f : Z \times X \to Y$. -/
  curry : ∀ {Z : C}, (Z ⊗ X ⟶ Y) → (Z ⟶ expObj)
  /-- Commutativity of the evaluation triangle:
  $(\bar{f} \times \mathrm{id}_X) \gg \mathrm{App} = f$. -/
  curry_comp_app : ∀ {Z : C} (f : Z ⊗ X ⟶ Y), (curry f ▷ X) ≫ app = f
  /-- Uniqueness of the transpose $\bar{f} : Z \to Y^X$. -/
  curry_unique : ∀ {Z : C} (f : Z ⊗ X ⟶ Y) (g : Z ⟶ expObj),
    (g ▷ X) ≫ app = f → g = curry f

/-- In any cartesian monoidal category `C`, every `Closed X` instance induces an
`ExponentialObject X Y` for each object `Y` (using the canonical braiding `β_ _ X : Z ⊗ X ≅ X ⊗ Z`
to translate between left and right tensor products). -/
noncomputable def ExponentialObject.ofClosed {C : Type u} [Category.{v} C]
    [CartesianMonoidalCategory C] (X Y : C) [Closed X] :
    ExponentialObject X Y := by
  let : BraidedCategory C := .ofCartesianMonoidalCategory
  exact
    { expObj := (ihom X).obj Y
      app := (β_ ((ihom X).obj Y) X).hom ≫ (ihom.ev X).app Y
      curry := fun {_} f ↦ MonoidalClosed.curry ((β_ X _).hom ≫ f)
      curry_comp_app := fun {Z} f ↦ by
        rw [← Category.assoc, BraidedCategory.braiding_naturality_left, Category.assoc]
        have hev : (X ◁ MonoidalClosed.curry ((β_ X Z).hom ≫ f)) ≫ (ihom.ev X).app Y =
            (β_ X Z).hom ≫ f := by
          rw [← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
        rw [hev, ← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]
      curry_unique := fun {Z} f g hg ↦ by
        symm
        apply (MonoidalClosed.curry_eq_iff ((β_ X Z).hom ≫ f) g).mpr
        rw [MonoidalClosed.uncurry_eq]
        have hnat : (β_ X Z).hom ≫ (g ▷ X) = (X ◁ g) ≫ (β_ X ((ihom X).obj Y)).hom :=
          (BraidedCategory.braiding_naturality_right X g).symm
        have hg' : (β_ X Z).hom ≫ (g ▷ X) ≫ (β_ ((ihom X).obj Y) X).hom ≫ (ihom.ev X).app Y =
            (β_ X Z).hom ≫ f :=
          congrArg ((β_ X Z).hom ≫ ·) hg
        rw [← Category.assoc ((β_ X Z).hom), hnat, Category.assoc,
          ← Category.assoc (β_ X ((ihom X).obj Y)).hom] at hg'
        have hsymm : (β_ X ((ihom X).obj Y)).hom ≫ (β_ ((ihom X).obj Y) X).hom = 𝟙 _ :=
          SymmetricCategory.symmetry X ((ihom X).obj Y)
        rw [hsymm, Category.id_comp] at hg'
        exact hg'.symm }

/-- Conversely, if `X` admits an `ExponentialObject X Y` for every `Y : C`, then `X` is `Closed`
in `C`. -/
@[instance_reducible]
noncomputable def ExponentialObject.closedOfForall {C : Type u} [Category.{v} C]
    [CartesianMonoidalCategory C] (X : C) (E : ∀ Y : C, ExponentialObject X Y) :
    Closed X := by
  let : BraidedCategory C := .ofCartesianMonoidalCategory
  exact
  { rightAdj :=
      { obj := fun Y ↦ (E Y).expObj
        map := fun {Y₁ Y₂} g ↦ (E Y₂).curry ((E Y₁).app ≫ g)
        map_id := fun Y ↦ by
          symm
          apply (E Y).curry_unique
          rw [MonoidalCategory.id_whiskerRight, Category.id_comp, Category.comp_id]
        map_comp := fun {Y₁ Y₂ Y₃} g h ↦ by
          symm
          apply (E Y₃).curry_unique
          rw [MonoidalCategory.comp_whiskerRight, Category.assoc, (E Y₃).curry_comp_app,
            ← Category.assoc, (E Y₂).curry_comp_app, Category.assoc] }
    adj := Adjunction.mkOfHomEquiv
      { homEquiv := fun Z Y ↦
          { toFun := fun f ↦ (E Y).curry ((β_ Z X).hom ≫ f)
            invFun := fun g ↦ (β_ X Z).hom ≫ (g ▷ X) ≫ (E Y).app
            left_inv := fun f ↦ by
              dsimp
              rw [(E Y).curry_comp_app, ← Category.assoc, SymmetricCategory.symmetry,
                Category.id_comp]
            right_inv := fun g ↦ by
              dsimp
              symm
              apply (E Y).curry_unique
              rw [← Category.assoc, SymmetricCategory.symmetry, Category.id_comp] }
        homEquiv_naturality_left_symm := fun {Z' Z Y} k g ↦ by
          dsimp
          rw [MonoidalCategory.comp_whiskerRight, Category.assoc,
            ← Category.assoc (X ◁ k), BraidedCategory.braiding_naturality_right,
            Category.assoc]
        homEquiv_naturality_right := fun {Z Y Y'} f g ↦ by
          dsimp
          symm
          apply (E Y').curry_unique
          rw [MonoidalCategory.comp_whiskerRight, Category.assoc, (E Y').curry_comp_app,
            ← Category.assoc, (E Y).curry_comp_app, Category.assoc] } }

/-- An object `X` of a cartesian monoidal category `C` is `Closed` if and only if
`ExponentialObject X Y` is nonempty for every `Y : C`. -/
theorem forall_nonempty_exponentialObject_iff_closed {C : Type u} [Category.{v} C]
    [CartesianMonoidalCategory C] (X : C) :
    (∀ Y : C, Nonempty (ExponentialObject X Y)) ↔ Nonempty (Closed X) :=
  ⟨fun h ↦ ⟨ExponentialObject.closedOfForall X fun Y ↦ (h Y).some⟩,
    fun ⟨_⟩ Y ↦ ⟨ExponentialObject.ofClosed X Y⟩⟩

/-- A cartesian monoidal category `C` is cartesian closed (`MonoidalClosed C`) if and only if
every pair of objects `X, Y : C` admits an `ExponentialObject X Y`. -/
theorem forall_nonempty_exponentialObject_iff_monoidalClosed (C : Type u) [Category.{v} C]
    [CartesianMonoidalCategory C] :
    (∀ X Y : C, Nonempty (ExponentialObject X Y)) ↔ Nonempty (MonoidalClosed C) :=
  ⟨fun h ↦ ⟨{ closed := fun X ↦ ExponentialObject.closedOfForall X fun Y ↦ (h X Y).some }⟩,
    fun ⟨_⟩ X Y ↦ ⟨ExponentialObject.ofClosed X Y⟩⟩

/-! ### Full Subcategories $\mathbf{CS}$ (`CSpaceCat`) and $\mathbf{LFC}$ (`LFCSpaceCat`) -/

/-- Object property on `TopCat.{u}` cutting out ($T_0$) $c$-spaces (`T0Space X ∧ IsCSpace X`),
matching the paper's standing $T_0$ convention and Section 2, Example 2.2(2). -/
def cSpaceProperty : ObjectProperty TopCat.{u} :=
  fun X ↦ T0Space X ∧ IsCSpace X

/-- Definitional unfolding lemma for `cSpaceProperty`. -/
theorem cSpaceProperty_def (X : TopCat.{u}) :
    cSpaceProperty X = (T0Space X ∧ IsCSpace X) := by
  exact rfl

@[simp]
theorem cSpaceProperty_apply (X : TopCat.{u}) :
    cSpaceProperty X ↔ T0Space X ∧ IsCSpace X :=
  Iff.rfl

/-- The category $\mathbf{CS}$ of $c$-spaces with continuous maps, realized as a full subcategory of
`TopCat.{u}`. -/
abbrev CSpaceCat :=
  (cSpaceProperty.{u}).FullSubcategory

/-- Every object of `CSpaceCat.{u}` carries a `T0Space` instance. -/
instance instT0SpaceCSpaceCatObj (X : CSpaceCat.{u}) : T0Space X.obj :=
  ((cSpaceProperty_apply X.obj).mp X.property).1

/-- Every object of `CSpaceCat.{u}` carries an `IsCSpace` instance. -/
instance instIsCSpaceCSpaceCatObj (X : CSpaceCat.{u}) : IsCSpace X.obj :=
  ((cSpaceProperty_apply X.obj).mp X.property).2

/-- Object property on `TopCat.{u}` cutting out locally finitary compact spaces
(`IsLocallyFinitaryCompact`). -/
def lfcSpaceProperty : ObjectProperty TopCat.{u} :=
  fun X ↦ IsLocallyFinitaryCompact X

/-- Definitional unfolding lemma for `lfcSpaceProperty`. -/
theorem lfcSpaceProperty_def (X : TopCat.{u}) :
    lfcSpaceProperty X = IsLocallyFinitaryCompact X := by
  exact rfl

@[simp]
theorem lfcSpaceProperty_apply (X : TopCat.{u}) :
    lfcSpaceProperty X ↔ IsLocallyFinitaryCompact X :=
  Iff.rfl

/-- The category $\mathbf{LFC}$ of locally finitary compact spaces with continuous maps, realized
as a full subcategory of `TopCat.{u}`. -/
abbrev LFCSpaceCat :=
  (lfcSpaceProperty.{u}).FullSubcategory

/-- Every object of `LFCSpaceCat.{u}` carries an `IsLocallyFinitaryCompact` instance. -/
instance instIsLocallyFinitaryCompactLFCSpaceCatObj (X : LFCSpaceCat.{u}) :
    IsLocallyFinitaryCompact X.obj :=
  (lfcSpaceProperty_apply X.obj).mp X.property

/-- For any full subcategory `P.FullSubcategory` of `TopCat.{u}` closed under `PUnit` and
topological binary products `X × Y`, the topological product furnishes a canonical
`CartesianMonoidalCategory P.FullSubcategory` structure. -/
@[instance_reducible]
noncomputable def cartesianMonoidalOfTopSubcat {P : ObjectProperty TopCat.{u}}
    (h1 : P (TopCat.of PUnit.{u + 1}))
    (hprod : ∀ X Y : P.FullSubcategory, P (TopCat.of (X.obj × Y.obj))) :
    CartesianMonoidalCategory P.FullSubcategory :=
  let pt : P.FullSubcategory := ⟨TopCat.of PUnit.{u + 1}, h1⟩
  let prodObj (A B : P.FullSubcategory) : P.FullSubcategory :=
    ⟨TopCat.of (A.obj × B.obj), hprod A B⟩
  let prodFst (A B : P.FullSubcategory) : prodObj A B ⟶ A :=
    ObjectProperty.homMk (TopCat.ofHom ⟨Prod.fst, continuous_fst⟩)
  let prodSnd (A B : P.FullSubcategory) : prodObj A B ⟶ B :=
    ObjectProperty.homMk (TopCat.ofHom ⟨Prod.snd, continuous_snd⟩)
  let prodFan (A B : P.FullSubcategory) : BinaryFan A B :=
    BinaryFan.mk (prodFst A B) (prodSnd A B)
  let prodIsLimit (A B : P.FullSubcategory) : IsLimit (prodFan A B) :=
    { lift := fun S ↦ ObjectProperty.homMk (TopCat.ofHom
        ⟨fun s ↦ ((BinaryFan.fst S).hom s, (BinaryFan.snd S).hom s),
          (BinaryFan.fst S).hom.hom.continuous.prodMk (BinaryFan.snd S).hom.hom.continuous⟩)
      fac := by
        rintro S (_ | _)
        · apply ObjectProperty.hom_ext; ext x; rfl
        · apply ObjectProperty.hom_ext; ext x; rfl
      uniq := fun S m hm ↦ by
        apply ObjectProperty.hom_ext
        ext x
        refine Prod.ext ?_ ?_
        · exact ConcreteCategory.congr_hom (congrArg InducedCategory.Hom.hom (hm ⟨.left⟩)) x
        · exact ConcreteCategory.congr_hom (congrArg InducedCategory.Hom.hom (hm ⟨.right⟩)) x }
  let termIsTerminal : IsTerminal pt :=
    .ofUniqueHom (fun _ ↦ ObjectProperty.homMk (TopCat.ofHom (ContinuousMap.const _ PUnit.unit)))
      fun _ _ ↦ ObjectProperty.hom_ext _ (by ext _)
  .ofChosenFiniteProducts ⟨asEmptyCone pt, termIsTerminal⟩
    fun A B ↦ ⟨prodFan A B, prodIsLimit A B⟩

/-- Canonical `CartesianMonoidalCategory` structure on `CSpaceCat.{u}` ($\mathbf{CS}$) where binary
products are topological products `X × Y`. -/
noncomputable instance instCartesianMonoidalCategoryCSpaceCat :
    CartesianMonoidalCategory CSpaceCat.{u} :=
  cartesianMonoidalOfTopSubcat
    ((cSpaceProperty_apply _).mpr ⟨inferInstance, inferInstance⟩)
    fun X Y ↦ (cSpaceProperty_apply _).mpr ⟨inferInstance, IsCSpace.prod X.obj Y.obj⟩

/-- Canonical `CartesianMonoidalCategory` structure on `LFCSpaceCat.{u}` ($\mathbf{LFC}$) where
binary products are topological products `X × Y`. -/
noncomputable instance instCartesianMonoidalCategoryLFCSpaceCat :
    CartesianMonoidalCategory LFCSpaceCat.{u} :=
  cartesianMonoidalOfTopSubcat
    ((lfcSpaceProperty_apply _).mpr
      (@IsLocallyFinitaryCompact.of_isCSpace PUnit.{u + 1} _ inferInstance inferInstance))
    fun X Y ↦ (lfcSpaceProperty_apply _).mpr (IsLocallyFinitaryCompact.prod X.obj Y.obj)

/-- For any full subcategory `P.FullSubcategory` of `TopCat.{u}` containing `PUnit.{u + 1}` and
closed under binary topological products `A.obj × B.obj`, **any** `CartesianMonoidalCategory`
structure on `P.FullSubcategory` realizes the categorical product `(A ⊗ B).obj` via a canonical
homeomorphism `(A ⊗ B).obj ≃ₜ A.obj × B.obj` agreeing with `prodPointEquiv h1 A B`. -/
noncomputable def prodPointHomeomorph {P : ObjectProperty TopCat.{u}}
    (h1 : P (TopCat.of PUnit.{u + 1}))
    (hprod : ∀ A B : P.FullSubcategory, P (TopCat.of (A.obj × B.obj)))
    [CartesianMonoidalCategory P.FullSubcategory]
    (A B : P.FullSubcategory) :
    ((A ⊗ B : P.FullSubcategory).obj : Type u) ≃ₜ A.obj × B.obj :=
  let prodObj : P.FullSubcategory := ⟨TopCat.of (A.obj × B.obj), hprod A B⟩
  let pfst : prodObj ⟶ A := ObjectProperty.homMk (TopCat.ofHom ⟨Prod.fst, continuous_fst⟩)
  let psnd : prodObj ⟶ B := ObjectProperty.homMk (TopCat.ofHom ⟨Prod.snd, continuous_snd⟩)
  let proj : A ⊗ B ⟶ prodObj := ObjectProperty.homMk (TopCat.ofHom
    ⟨fun p ↦ ((CartesianMonoidalCategory.fst A B).hom p,
        (CartesianMonoidalCategory.snd A B).hom p),
      (CartesianMonoidalCategory.fst A B).hom.hom.continuous.prodMk
        (CartesianMonoidalCategory.snd A B).hom.hom.continuous⟩)
  let invMor : prodObj ⟶ A ⊗ B := CartesianMonoidalCategory.lift pfst psnd
  have hcomp_right : invMor ≫ proj = 𝟙 prodObj := by
    apply ObjectProperty.hom_ext
    ext ⟨a, b⟩
    · exact ConcreteCategory.congr_hom (congrArg InducedCategory.Hom.hom
        (CartesianMonoidalCategory.lift_fst pfst psnd)) (a, b)
    · exact ConcreteCategory.congr_hom (congrArg InducedCategory.Hom.hom
        (CartesianMonoidalCategory.lift_snd pfst psnd)) (a, b)
  { toEquiv := prodPointEquiv h1 A B
    continuous_toFun := proj.hom.hom.continuous
    continuous_invFun := by
      have h_inv_eq : (⇑(prodPointEquiv h1 A B).symm : A.obj × B.obj → (A ⊗ B).obj) =
          invMor.hom := by
        ext ⟨a, b⟩
        exact (prodPointEquiv h1 A B).injective (by
          rw [(prodPointEquiv h1 A B).apply_symm_apply]
          exact (ConcreteCategory.congr_hom (congrArg InducedCategory.Hom.hom hcomp_right)
            (a, b)).symm)
      change Continuous (⇑(prodPointEquiv h1 A B).symm)
      rw [h_inv_eq]
      exact invMor.hom.hom.continuous }

@[simp]
theorem prodPointHomeomorph_apply {P : ObjectProperty TopCat.{u}}
    (h1 : P (TopCat.of PUnit.{u + 1}))
    (hprod : ∀ A B : P.FullSubcategory, P (TopCat.of (A.obj × B.obj)))
    [CartesianMonoidalCategory P.FullSubcategory]
    (A B : P.FullSubcategory) (p : (A ⊗ B : P.FullSubcategory).obj) :
    prodPointHomeomorph h1 hprod A B p =
      ((CartesianMonoidalCategory.fst A B).hom p,
        (CartesianMonoidalCategory.snd A B).hom p) := by
  exact rfl

theorem prodPointHomeomorph_toEquiv {P : ObjectProperty TopCat.{u}}
    (h1 : P (TopCat.of PUnit.{u + 1}))
    (hprod : ∀ A B : P.FullSubcategory, P (TopCat.of (A.obj × B.obj)))
    [CartesianMonoidalCategory P.FullSubcategory]
    (A B : P.FullSubcategory) :
    (prodPointHomeomorph h1 hprod A B).toEquiv = prodPointEquiv h1 A B := by
  exact rfl

end Papers.arxiv_2211_12734

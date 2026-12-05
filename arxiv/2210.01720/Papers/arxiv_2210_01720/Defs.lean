module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruben Van Belle, "A categorical proof of
   the Carath\'eodory extension theorem", arXiv:2210.01720, https://arxiv.org/abs/2210.01720.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
public import Mathlib.CategoryTheory.Bicategory.Strict.Basic
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Order.CompleteLattice.Defs
public import Mathlib.Order.GaloisConnection.Defs
public import Mathlib.Order.Hom.Basic
public import Mathlib.SetTheory.Cardinal.Regular

/-!
# Shared Categorical Definitions for `arXiv:2210.01720`

Core definitions and APIs for strict 2-functors into posets and `Cat`, general/lax/colax/strict
`S`-transformations, left and right extensions of transformations along a strict transformation,
and `κ`-directed joins for a regular cardinal `κ`.

## Main declarations
- `StrictPosetFunctor`: strict 2-functor from a strict bicategory into posets, with canonical
  embedding `toStrictPseudofunctor` into `StrictPseudofunctor C Cat`.
- `StrictTrans`: strict 2-natural transformation between strict 2-functors `C → Cat`.
- `SigmaTrans`, `LaxSigmaTrans`, `ColaxSigmaTrans`, `StrictPosetTrans`: posets `[F, G]^S`,
  `[F, G]_l^S`, `[F, G]_c^S`, and `[F, G]_s` of general, lax, colax, and strict `S`-transformations.
- `IsLeftExtension`, `IsRightExtension`, `IsProperLeftExtension`, `IsProperRightExtension`,
  `pointwiseLan`, `pointwiseRan`: universal extensions and pointwise Kan extension formulas.
- `IsKappaDirected`, `PreservesKappaDirectedSup`: `κ`-directed subsets and `κ`-directed join
  preservation.

## Source correspondence
- Ruben Van Belle, *"A categorical proof of the Carathéodory extension theorem"*,
  `arXiv:2210.01720`, Section 2, Section 3, Section 4,
  and Section 5.

## Formalization Notes
- None in these base definitions (the inequality direction typo in the definition of left
  extension in Section 3 is corrected to match Lemma `\label{lem}` and the rest of the paper).
-/

public section

namespace Papers.arxiv_2210_01720

open CategoryTheory Bicategory

universe w v u v₁ u₁ u₂

/-- A strict 2-functor from a strict bicategory `C` into the 2-category of posets, monotone maps,
and pointwise inequalities. -/
structure StrictPosetFunctor (C : Type u) [Bicategory.{w, v} C] [Bicategory.Strict C] where
  /-- Underlying poset assigned to each object of `C`. -/
  obj : C → Type u₂
  /-- Partial order on each fiber `obj A`. -/
  instPartialOrder : ∀ A : C, PartialOrder (obj A)
  /-- Monotone map assigned to each 1-morphism `f : A ⟶ B`. -/
  map : ∀ {A B : C}, (A ⟶ B) → (obj A →o obj B)
  /-- Strict preservation of identity 1-morphisms. -/
  map_id : ∀ A : C, map (𝟙 A) = OrderHom.id
  /-- Strict preservation of composition of 1-morphisms. -/
  map_comp : ∀ {A B D : C} (f : A ⟶ B) (g : B ⟶ D), map (f ≫ g) = (map g).comp (map f)
  /-- Functoriality on 2-cells: a 2-cell `f ⟶ g` induces `map f ≤ map g`. -/
  map₂ : ∀ {A B : C} {f g : A ⟶ B}, (f ⟶ g) → map f ≤ map g

attribute [local instance] StrictPosetFunctor.instPartialOrder

namespace StrictPosetFunctor

variable {C : Type u} [Bicategory.{w, v} C] [Bicategory.Strict C]

@[simp]
lemma map_id_apply (G : StrictPosetFunctor.{w, v, u, u₂} C) (A : C) (x : G.obj A) :
    G.map (𝟙 A) x = x := by
  rw [G.map_id]
  rfl

@[simp]
lemma map_comp_apply (G : StrictPosetFunctor.{w, v, u, u₂} C) {A B D : C}
    (f : A ⟶ B) (g : B ⟶ D) (x : G.obj A) :
    G.map (f ≫ g) x = G.map g (G.map f x) := by
  rw [G.map_comp]
  rfl

lemma map_mono (G : StrictPosetFunctor.{w, v, u, u₂} C) {A B : C} (f : A ⟶ B) :
    Monotone (G.map f) :=
  (G.map f).monotone

lemma map₂_apply (G : StrictPosetFunctor.{w, v, u, u₂} C) {A B : C} {f g : A ⟶ B}
    (α : f ⟶ g) (x : G.obj A) :
    G.map f x ≤ G.map g x :=
  G.map₂ α x

/-- Any two morphisms with the same endpoints in `Cat.of α` for a preorder `α` are equal. -/
lemma catOf_hom_eq {α : Type u₂} [Preorder α] {x y : Cat.of α} (f g : x ⟶ y) : f = g :=
  @Subsingleton.elim (x ⟶ y) (Preorder.subsingleton_hom (α := α) x y) f g

/-- The canonical embedding of a poset-valued strict 2-functor into `StrictPseudofunctor C Cat`,
sending each object `A` to the poset category `Cat.of (G.obj A)`. -/
@[expose] def toStrictPseudofunctor (G : StrictPosetFunctor.{w, v, u, u₂} C) :
    StrictPseudofunctor C Cat.{u₂, u₂} :=
  StrictPseudofunctor.mk''
    { obj := fun A ↦ Cat.of (G.obj A)
      map := fun f ↦ (G.map f).toFunctor.toCatHom
      map₂ := fun α ↦
        NatTrans.toCatHom₂
          { app := fun x ↦ homOfLE (G.map₂ α x)
            naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }
      map₂_id := fun _ ↦ by
        apply Cat.Hom₂.ext
        ext x
        exact catOf_hom_eq _ _
      map₂_comp := fun _ _ ↦ by
        apply Cat.Hom₂.ext
        ext x
        exact catOf_hom_eq _ _
      map_id := fun A ↦ by
        apply Cat.ext
        refine CategoryTheory.Functor.ext (fun x ↦ G.map_id_apply A x) ?_
        intro _ _ _
        exact catOf_hom_eq _ _
      map_comp := fun f g ↦ by
        apply Cat.ext
        refine CategoryTheory.Functor.ext (fun x ↦ G.map_comp_apply f g x) ?_
        intro _ _ _
        exact catOf_hom_eq _ _
      map₂_whisker_left := fun _ _ _ _ ↦ by
        apply Cat.Hom₂.ext
        ext x
        exact catOf_hom_eq _ _
      map₂_whisker_right := fun _ _ ↦ by
        apply Cat.Hom₂.ext
        ext x
        exact catOf_hom_eq _ _ }

@[simp]
lemma toStrictPseudofunctor_obj (G : StrictPosetFunctor.{w, v, u, u₂} C) (A : C) :
    G.toStrictPseudofunctor.obj A = Cat.of (G.obj A) := by
  rfl

@[simp]
lemma toStrictPseudofunctor_map_obj (G : StrictPosetFunctor.{w, v, u, u₂} C) {A B : C}
    (f : A ⟶ B) (x : G.obj A) :
    (G.toStrictPseudofunctor.map f).toFunctor.obj x = G.map f x := by
  rfl

end StrictPosetFunctor

/-- A collection of 1-morphisms in a bicategory `C`. -/
abbrev MorphismSet (C : Type u) [Bicategory.{w, v} C] :=
  ∀ {A B : C}, (A ⟶ B) → Prop

/-- A strict 2-natural transformation between strict 2-functors `F, H : C → Cat`. -/
structure StrictTrans {C : Type u} [Bicategory.{w, v} C] [Bicategory.Strict C]
    (F H : StrictPseudofunctor C Cat.{v₁, u₁}) where
  /-- Component functor `F.obj A ⥤ H.obj A` for each object `A` of `C`. -/
  app : ∀ A : C, F.obj A ⟶ H.obj A
  /-- Strict naturality on 1-morphisms: `app A ≫ H.map f = F.map f ≫ app B`. -/
  naturality : ∀ {A B : C} (f : A ⟶ B), app A ≫ H.map f = F.map f ≫ app B
  /-- Strict naturality on 2-morphisms. -/
  naturality₂ : ∀ {A B : C} {f g : A ⟶ B} (α : f ⟶ g),
    app A ◁ H.map₂ α =
      eqToHom (naturality f) ≫ (F.map₂ α ▷ app B) ≫ eqToHom (naturality g).symm

namespace StrictTrans

variable {C : Type u} [Bicategory.{w, v} C] [Bicategory.Strict C]
variable {F H K : StrictPseudofunctor C Cat.{v₁, u₁}}

@[ext]
lemma ext {ι₁ ι₂ : StrictTrans F H} (h : ∀ A, ι₁.app A = ι₂.app A) : ι₁ = ι₂ := by
  cases ι₁
  cases ι₂
  simp only [mk.injEq]
  funext A
  exact h A

lemma naturality_obj (ι : StrictTrans F H) {A B : C} (f : A ⟶ B) (x : F.obj A) :
    (H.map f).toFunctor.obj ((ι.app A).toFunctor.obj x) =
      (ι.app B).toFunctor.obj ((F.map f).toFunctor.obj x) := by
  have h := congrArg (fun k ↦ k.toFunctor.obj x) (ι.naturality f)
  simpa [Cat.Hom.comp_obj] using h

/-- Identity strict transformation `F → F`. -/
def id (F : StrictPseudofunctor C Cat.{v₁, u₁}) : StrictTrans F F where
  app A := 𝟙 (F.obj A)
  naturality f := by simp
  naturality₂ α := by
    apply Cat.Hom₂.ext
    ext x
    simp

/-- Vertical composition of strict transformations. -/
def comp (ι : StrictTrans F H) (κ : StrictTrans H K) : StrictTrans F K where
  app A := ι.app A ≫ κ.app A
  naturality f := by
    calc (ι.app _ ≫ κ.app _) ≫ K.map f
        = ι.app _ ≫ (κ.app _ ≫ K.map f) := Strict.assoc _ _ _
      _ = ι.app _ ≫ (H.map f ≫ κ.app _) := by rw [κ.naturality]
      _ = (ι.app _ ≫ H.map f) ≫ κ.app _ := (Strict.assoc _ _ _).symm
      _ = (F.map f ≫ ι.app _) ≫ κ.app _ := by rw [ι.naturality]
      _ = F.map f ≫ (ι.app _ ≫ κ.app _) := Strict.assoc _ _ _
  naturality₂ {A B} {f g} α := by
    apply Cat.Hom₂.ext
    ext x
    have hκ := congrArg (fun η ↦ η.toNatTrans.app ((ι.app A).toFunctor.obj x)) (κ.naturality₂ α)
    have hι := congrArg (fun η ↦ (κ.app B).toFunctor.map (η.toNatTrans.app x)) (ι.naturality₂ α)
    simp only [Cat.whiskerLeft_app, Cat.whiskerRight_app, Cat.Hom₂.comp_app,
      Cat.eqToHom_app, CategoryTheory.Functor.map_comp] at hκ hι ⊢
    change (K.map₂ α).toNatTrans.app ((κ.app A).toFunctor.obj ((ι.app A).toFunctor.obj x)) =
      eqToHom _ ≫ (κ.app B).toFunctor.map
        ((ι.app B).toFunctor.map ((F.map₂ α).toNatTrans.app x)) ≫ eqToHom _
    rw [hκ, hι]
    simp only [eqToHom_map, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

/-- Build a strict transformation between poset-valued strict 2-functors from a natural family of
monotone maps. -/
def ofPoset {F' H' : StrictPosetFunctor.{w, v, u, u₁} C}
    (app : ∀ A : C, F'.obj A →o H'.obj A)
    (nat : ∀ {A B : C} (f : A ⟶ B) (x : F'.obj A),
      H'.map f (app A x) = app B (F'.map f x)) :
    StrictTrans F'.toStrictPseudofunctor H'.toStrictPseudofunctor where
  app A := (app A).toFunctor.toCatHom
  naturality {A B} f := by
    apply Cat.ext
    refine CategoryTheory.Functor.ext (fun x ↦ nat f x) ?_
    intro _ _ _
    exact StrictPosetFunctor.catOf_hom_eq _ _
  naturality₂ _ := by
    apply Cat.Hom₂.ext
    ext x
    exact StrictPosetFunctor.catOf_hom_eq _ _

@[simp]
lemma ofPoset_app_obj {F' H' : StrictPosetFunctor.{w, v, u, u₁} C}
    (app : ∀ A : C, F'.obj A →o H'.obj A)
    (nat : ∀ {A B : C} (f : A ⟶ B) (x : F'.obj A),
      H'.map f (app A x) = app B (F'.map f x)) (A : C) (x : F'.obj A) :
    ((ofPoset app nat).app A).toFunctor.obj x = app A x := by
  rfl

end StrictTrans

section Transformations

variable {C : Type u} [Bicategory.{w, v} C] [Bicategory.Strict C]
variable (F : StrictPseudofunctor C Cat.{v₁, u₁})
variable (G : StrictPosetFunctor.{w, v, u, u₂} C)
variable (S : MorphismSet C)

/-- A general `S`-transformation `τ : F → G` consists of a functor `τ_A : F A ⥤ G A` for each
object `A` of `C`, satisfying `G f ∘ τ_A = τ_B ∘ F f` for every morphism `f ∈ S`. -/
structure SigmaTrans where
  /-- Component functor `F.obj A ⥤ G.obj A` for each object `A`. -/
  app : ∀ A : C, F.obj A ⥤ G.obj A
  /-- Strictness on morphisms in `S`. -/
  strict_mem : ∀ {A B : C} {f : A ⟶ B}, S f → ∀ x : F.obj A,
    G.map f ((app A).obj x) = (app B).obj ((F.map f).toFunctor.obj x)

/-- A lax `S`-transformation `l : F → G` is an `S`-transformation satisfying
`τ_B (F f x) ≤ G f (τ_A x)` for all morphisms `f` in `C`. -/
structure LaxSigmaTrans extends SigmaTrans F G S where
  /-- Lax naturality inequality `τ_B (F f x) ≤ G f (τ_A x)` for all `f : A ⟶ B`. -/
  lax : ∀ {A B : C} (f : A ⟶ B) (x : F.obj A),
    (app B).obj ((F.map f).toFunctor.obj x) ≤ G.map f ((app A).obj x)

/-- A colax `S`-transformation `σ : F → G` is an `S`-transformation satisfying
`G f (τ_A x) ≤ τ_B (F f x)` for all morphisms `f` in `C`. -/
structure ColaxSigmaTrans extends SigmaTrans F G S where
  /-- Colax naturality inequality `G f (τ_A x) ≤ τ_B (F f x)` for all `f : A ⟶ B`. -/
  colax : ∀ {A B : C} (f : A ⟶ B) (x : F.obj A),
    G.map f ((app A).obj x) ≤ (app B).obj ((F.map f).toFunctor.obj x)

/-- A strict transformation `τ : F → G` into a poset-valued strict 2-functor `G` satisfies
`G f (τ_A x) = τ_B (F f x)` for all morphisms `f` in `C`. -/
structure StrictPosetTrans where
  /-- Component functor `F.obj A ⥤ G.obj A` for each object `A`. -/
  app : ∀ A : C, F.obj A ⥤ G.obj A
  /-- Strict naturality on all morphisms `f : A ⟶ B`. -/
  strict : ∀ {A B : C} (f : A ⟶ B) (x : F.obj A),
    G.map f ((app A).obj x) = (app B).obj ((F.map f).toFunctor.obj x)

end Transformations

namespace SigmaTrans

variable {C : Type u} [Bicategory.{w, v} C] [Bicategory.Strict C]
variable {F H : StrictPseudofunctor C Cat.{v₁, u₁}}
variable {G : StrictPosetFunctor.{w, v, u, u₂} C}
variable {S : MorphismSet C}

@[ext]
lemma ext {τ₁ τ₂ : SigmaTrans F G S}
    (h : ∀ A x, (τ₁.app A).obj x = (τ₂.app A).obj x) : τ₁ = τ₂ := by
  cases τ₁ with | mk app₁ s₁ =>
  cases τ₂ with | mk app₂ s₂ =>
  simp only [mk.injEq]
  funext A
  refine CategoryTheory.Functor.ext (fun x ↦ h A x) ?_
  intro _ _ _
  exact Subsingleton.elim _ _

/-- Pointwise partial order on `[F, G]^S`. -/
instance instPartialOrder : PartialOrder (SigmaTrans F G S) where
  le τ₁ τ₂ := ∀ A x, (τ₁.app A).obj x ≤ (τ₂.app A).obj x
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ A x := (h₁ A x).trans (h₂ A x)
  le_antisymm _ _ h₁ h₂ := ext fun A x ↦ le_antisymm (h₁ A x) (h₂ A x)

lemma le_iff {τ₁ τ₂ : SigmaTrans F G S} :
    τ₁ ≤ τ₂ ↔ ∀ A x, (τ₁.app A).obj x ≤ (τ₂.app A).obj x := by
  rfl

/-- Functoriality of a component `τ.app A` expressed as an order inequality. -/
lemma app_mono (τ : SigmaTrans F G S) {A : C} {x y : F.obj A} (h : x ⟶ y) :
    (τ.app A).obj x ≤ (τ.app A).obj y :=
  leOfHom ((τ.app A).map h)

/-- Helper constructor for an `S`-transformation from object maps respecting morphisms in `F A`. -/
def mkOfObj (obj : ∀ A : C, F.obj A → G.obj A)
    (mono : ∀ (A : C) {x y : F.obj A}, (x ⟶ y) → obj A x ≤ obj A y)
    (strict_mem : ∀ {A B : C} {f : A ⟶ B}, S f → ∀ x : F.obj A,
      G.map f (obj A x) = obj B ((F.map f).toFunctor.obj x)) :
    SigmaTrans F G S where
  app A :=
    { obj := obj A
      map := fun h ↦ homOfLE (mono A h)
      map_id := fun _ ↦ Subsingleton.elim _ _
      map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
  strict_mem := strict_mem

@[simp]
lemma mkOfObj_app_obj (obj : ∀ A : C, F.obj A → G.obj A)
    (mono : ∀ (A : C) {x y : F.obj A}, (x ⟶ y) → obj A x ≤ obj A y)
    (strict_mem : ∀ {A B : C} {f : A ⟶ B}, S f → ∀ x : F.obj A,
      G.map f (obj A x) = obj B ((F.map f).toFunctor.obj x)) (A : C) (x : F.obj A) :
    ((mkOfObj obj mono strict_mem).app A).obj x = obj A x := by
  rfl

/-- Precomposition (restriction) `- ∘ ι : [H, G]^S → [F, G]^S` along a strict transformation
`ι : F → H`. -/
def restrict (ι : StrictTrans F H) : SigmaTrans H G S →o SigmaTrans F G S where
  toFun τ :=
    { app := fun A ↦ (ι.app A).toFunctor ⋙ τ.app A
      strict_mem := fun {A B f} hf x ↦ by
        simp only [CategoryTheory.Functor.comp_obj]
        rw [τ.strict_mem hf ((ι.app A).toFunctor.obj x), ι.naturality_obj f x] }
  monotone' _ _ h A x := h A ((ι.app A).toFunctor.obj x)

@[simp]
lemma restrict_app_obj (ι : StrictTrans F H) (τ : SigmaTrans H G S) (A : C) (x : F.obj A) :
    ((restrict ι τ).app A).obj x = (τ.app A).obj ((ι.app A).toFunctor.obj x) := by
  rfl

end SigmaTrans

namespace LaxSigmaTrans

variable {C : Type u} [Bicategory.{w, v} C] [Bicategory.Strict C]
variable {F H : StrictPseudofunctor C Cat.{v₁, u₁}}
variable {G : StrictPosetFunctor.{w, v, u, u₂} C}
variable {S : MorphismSet C}

@[ext]
lemma ext {l₁ l₂ : LaxSigmaTrans F G S}
    (h : ∀ A x, (l₁.app A).obj x = (l₂.app A).obj x) : l₁ = l₂ := by
  cases l₁
  cases l₂
  congr 1
  exact SigmaTrans.ext h

/-- Pointwise partial order on `[F, G]_l^S`. -/
instance instPartialOrder : PartialOrder (LaxSigmaTrans F G S) where
  le l₁ l₂ := ∀ A x, (l₁.app A).obj x ≤ (l₂.app A).obj x
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ A x := (h₁ A x).trans (h₂ A x)
  le_antisymm _ _ h₁ h₂ := ext fun A x ↦ le_antisymm (h₁ A x) (h₂ A x)

lemma le_iff {l₁ l₂ : LaxSigmaTrans F G S} :
    l₁ ≤ l₂ ↔ ∀ A x, (l₁.app A).obj x ≤ (l₂.app A).obj x := by
  rfl

/-- The forgetful inclusion `U_l : [F, G]_l^S → [F, G]^S`. -/
def forget : LaxSigmaTrans F G S →o SigmaTrans F G S where
  toFun := toSigmaTrans
  monotone' _ _ h := h

@[simp]
lemma forget_app_obj (l : LaxSigmaTrans F G S) (A : C) (x : F.obj A) :
    ((forget l).app A).obj x = (l.app A).obj x := by
  rfl

lemma forget_le_iff {l₁ l₂ : LaxSigmaTrans F G S} :
    forget l₁ ≤ forget l₂ ↔ l₁ ≤ l₂ := by
  rfl

lemma forget_injective : Function.Injective (forget (F := F) (G := G) (S := S)) := by
  intro l₁ l₂ h
  exact ext fun A x ↦ congrArg (fun τ ↦ (τ.app A).obj x) h

/-- Precomposition (restriction) `- ∘ ι : [H, G]_l^S → [F, G]_l^S`. -/
def restrict (ι : StrictTrans F H) : LaxSigmaTrans H G S →o LaxSigmaTrans F G S where
  toFun l :=
    { toSigmaTrans := SigmaTrans.restrict ι l.toSigmaTrans
      lax := fun f x ↦ by
        simp only [SigmaTrans.restrict_app_obj]
        rw [← ι.naturality_obj f x]
        exact l.lax f ((ι.app _).toFunctor.obj x) }
  monotone' _ _ h A x := h A ((ι.app A).toFunctor.obj x)

@[simp]
lemma restrict_app_obj (ι : StrictTrans F H) (l : LaxSigmaTrans H G S) (A : C) (x : F.obj A) :
    ((restrict ι l).app A).obj x = (l.app A).obj ((ι.app A).toFunctor.obj x) := by
  rfl

@[simp]
lemma forget_restrict (ι : StrictTrans F H) (l : LaxSigmaTrans H G S) :
    forget (restrict ι l) = SigmaTrans.restrict ι (forget l) := by
  rfl

end LaxSigmaTrans

namespace ColaxSigmaTrans

variable {C : Type u} [Bicategory.{w, v} C] [Bicategory.Strict C]
variable {F H : StrictPseudofunctor C Cat.{v₁, u₁}}
variable {G : StrictPosetFunctor.{w, v, u, u₂} C}
variable {S : MorphismSet C}

@[ext]
lemma ext {σ₁ σ₂ : ColaxSigmaTrans F G S}
    (h : ∀ A x, (σ₁.app A).obj x = (σ₂.app A).obj x) : σ₁ = σ₂ := by
  cases σ₁
  cases σ₂
  congr 1
  exact SigmaTrans.ext h

/-- Pointwise partial order on `[F, G]_c^S`. -/
instance instPartialOrder : PartialOrder (ColaxSigmaTrans F G S) where
  le σ₁ σ₂ := ∀ A x, (σ₁.app A).obj x ≤ (σ₂.app A).obj x
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ A x := (h₁ A x).trans (h₂ A x)
  le_antisymm _ _ h₁ h₂ := ext fun A x ↦ le_antisymm (h₁ A x) (h₂ A x)

lemma le_iff {σ₁ σ₂ : ColaxSigmaTrans F G S} :
    σ₁ ≤ σ₂ ↔ ∀ A x, (σ₁.app A).obj x ≤ (σ₂.app A).obj x := by
  rfl

/-- The forgetful inclusion `U_c : [F, G]_c^S → [F, G]^S`. -/
def forget : ColaxSigmaTrans F G S →o SigmaTrans F G S where
  toFun := toSigmaTrans
  monotone' _ _ h := h

@[simp]
lemma forget_app_obj (σ : ColaxSigmaTrans F G S) (A : C) (x : F.obj A) :
    ((forget σ).app A).obj x = (σ.app A).obj x := by
  rfl

lemma forget_le_iff {σ₁ σ₂ : ColaxSigmaTrans F G S} :
    forget σ₁ ≤ forget σ₂ ↔ σ₁ ≤ σ₂ := by
  rfl

lemma forget_injective : Function.Injective (forget (F := F) (G := G) (S := S)) := by
  intro σ₁ σ₂ h
  exact ext fun A x ↦ congrArg (fun τ ↦ (τ.app A).obj x) h

/-- Precomposition (restriction) `- ∘ ι : [H, G]_c^S → [F, G]_c^S`. -/
def restrict (ι : StrictTrans F H) : ColaxSigmaTrans H G S →o ColaxSigmaTrans F G S where
  toFun σ :=
    { toSigmaTrans := SigmaTrans.restrict ι σ.toSigmaTrans
      colax := fun f x ↦ by
        simp only [SigmaTrans.restrict_app_obj]
        rw [← ι.naturality_obj f x]
        exact σ.colax f ((ι.app _).toFunctor.obj x) }
  monotone' _ _ h A x := h A ((ι.app A).toFunctor.obj x)

@[simp]
lemma restrict_app_obj (ι : StrictTrans F H) (σ : ColaxSigmaTrans H G S) (A : C) (x : F.obj A) :
    ((restrict ι σ).app A).obj x = (σ.app A).obj ((ι.app A).toFunctor.obj x) := by
  rfl

@[simp]
lemma forget_restrict (ι : StrictTrans F H) (σ : ColaxSigmaTrans H G S) :
    forget (restrict ι σ) = SigmaTrans.restrict ι (forget σ) := by
  rfl

end ColaxSigmaTrans

namespace StrictPosetTrans

variable {C : Type u} [Bicategory.{w, v} C] [Bicategory.Strict C]
variable {F H : StrictPseudofunctor C Cat.{v₁, u₁}}
variable {G : StrictPosetFunctor.{w, v, u, u₂} C}
variable {S : MorphismSet C}

@[ext]
lemma ext {τ₁ τ₂ : StrictPosetTrans F G}
    (h : ∀ A x, (τ₁.app A).obj x = (τ₂.app A).obj x) : τ₁ = τ₂ := by
  cases τ₁ with | mk app₁ s₁ =>
  cases τ₂ with | mk app₂ s₂ =>
  simp only [mk.injEq]
  funext A
  refine CategoryTheory.Functor.ext (fun x ↦ h A x) ?_
  intro _ _ _
  exact Subsingleton.elim _ _

/-- Pointwise partial order on `[F, G]_s`. -/
instance instPartialOrder : PartialOrder (StrictPosetTrans F G) where
  le τ₁ τ₂ := ∀ A x, (τ₁.app A).obj x ≤ (τ₂.app A).obj x
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ A x := (h₁ A x).trans (h₂ A x)
  le_antisymm _ _ h₁ h₂ := ext fun A x ↦ le_antisymm (h₁ A x) (h₂ A x)

lemma le_iff {τ₁ τ₂ : StrictPosetTrans F G} :
    τ₁ ≤ τ₂ ↔ ∀ A x, (τ₁.app A).obj x ≤ (τ₂.app A).obj x := by
  rfl

/-- Inclusion `[F, G]_s → [F, G]_l^S`. -/
def toLax (S : MorphismSet C) : StrictPosetTrans F G →o LaxSigmaTrans F G S where
  toFun τ :=
    { app := τ.app
      strict_mem := fun _ x ↦ τ.strict _ x
      lax := fun f x ↦ (τ.strict f x).ge }
  monotone' _ _ h := h

/-- Inclusion `[F, G]_s → [F, G]_c^S`. -/
def toColax (S : MorphismSet C) : StrictPosetTrans F G →o ColaxSigmaTrans F G S where
  toFun τ :=
    { app := τ.app
      strict_mem := fun _ x ↦ τ.strict _ x
      colax := fun f x ↦ (τ.strict f x).le }
  monotone' _ _ h := h

/-- Inclusion `[F, G]_s → [F, G]^S`. -/
def toSigma (S : MorphismSet C) : StrictPosetTrans F G →o SigmaTrans F G S where
  toFun τ :=
    { app := τ.app
      strict_mem := fun _ x ↦ τ.strict _ x }
  monotone' _ _ h := h

@[simp]
lemma toLax_app_obj (τ : StrictPosetTrans F G) (A : C) (x : F.obj A) :
    ((toLax S τ).app A).obj x = (τ.app A).obj x := by
  rfl

@[simp]
lemma toColax_app_obj (τ : StrictPosetTrans F G) (A : C) (x : F.obj A) :
    ((toColax S τ).app A).obj x = (τ.app A).obj x := by
  rfl

@[simp]
lemma toSigma_app_obj (τ : StrictPosetTrans F G) (A : C) (x : F.obj A) :
    ((toSigma S τ).app A).obj x = (τ.app A).obj x := by
  rfl

lemma toLax_le_iff {τ₁ τ₂ : StrictPosetTrans F G} :
    toLax S τ₁ ≤ toLax S τ₂ ↔ τ₁ ≤ τ₂ := by
  rfl

lemma toColax_le_iff {τ₁ τ₂ : StrictPosetTrans F G} :
    toColax S τ₁ ≤ toColax S τ₂ ↔ τ₁ ≤ τ₂ := by
  rfl

/-- Pullback property: an `S`-transformation that is both lax and colax is strict. -/
def ofLaxAndColax {l : LaxSigmaTrans F G S} {σ : ColaxSigmaTrans F G S}
    (h : LaxSigmaTrans.forget l = ColaxSigmaTrans.forget σ) : StrictPosetTrans F G where
  app := l.app
  strict f x := by
    have heq : ∀ A y, (l.app A).obj y = (σ.app A).obj y :=
      fun A y ↦ congrArg (fun τ ↦ (τ.app A).obj y) h
    refine le_antisymm ?_ (l.lax f x)
    rw [heq _ x, heq _ ((F.map f).toFunctor.obj x)]
    exact σ.colax f x

/-- Precomposition (restriction) `- ∘ ι : [H, G]_s → [F, G]_s`. -/
def restrict (ι : StrictTrans F H) : StrictPosetTrans H G →o StrictPosetTrans F G where
  toFun τ :=
    { app := fun A ↦ (ι.app A).toFunctor ⋙ τ.app A
      strict := fun f x ↦ by
        simp only [CategoryTheory.Functor.comp_obj]
        rw [τ.strict f ((ι.app _).toFunctor.obj x), ι.naturality_obj f x] }
  monotone' _ _ h A x := h A ((ι.app A).toFunctor.obj x)

@[simp]
lemma restrict_app_obj (ι : StrictTrans F H) (τ : StrictPosetTrans H G) (A : C) (x : F.obj A) :
    ((restrict ι τ).app A).obj x = (τ.app A).obj ((ι.app A).toFunctor.obj x) := by
  rfl

@[simp]
lemma toLax_restrict (ι : StrictTrans F H) (τ : StrictPosetTrans H G) :
    toLax S (restrict ι τ) = LaxSigmaTrans.restrict ι (toLax S τ) := by
  rfl

@[simp]
lemma toColax_restrict (ι : StrictTrans F H) (τ : StrictPosetTrans H G) :
    toColax S (restrict ι τ) = ColaxSigmaTrans.restrict ι (toColax S τ) := by
  rfl

/-- Identification of `StrictPosetTrans F G` with strict 2-natural transformations
`StrictTrans F G.toStrictPseudofunctor` when `v₁ = u₂` and `u₁ = u₂`. -/
def toStrictTrans {F' : StrictPseudofunctor C Cat.{u₂, u₂}}
    (τ : StrictPosetTrans F' G) : StrictTrans F' G.toStrictPseudofunctor where
  app A := (τ.app A).toCatHom
  naturality f := by
    apply Cat.ext
    refine CategoryTheory.Functor.ext (fun x ↦ τ.strict f x) ?_
    intro _ _ _
    exact StrictPosetFunctor.catOf_hom_eq _ _
  naturality₂ _ := by
    apply Cat.Hom₂.ext
    ext x
    exact StrictPosetFunctor.catOf_hom_eq _ _

/-- Inverse conversion from `StrictTrans F G.toStrictPseudofunctor` to `StrictPosetTrans F G`. -/
def ofStrictTrans {F' : StrictPseudofunctor C Cat.{u₂, u₂}}
    (τ : StrictTrans F' G.toStrictPseudofunctor) : StrictPosetTrans F' G where
  app A := (τ.app A).toFunctor
  strict f x := τ.naturality_obj f x

/-- Equivalence between `StrictPosetTrans F G` and `StrictTrans F G.toStrictPseudofunctor`. -/
def equivStrictTrans (F' : StrictPseudofunctor C Cat.{u₂, u₂})
    (G : StrictPosetFunctor.{w, v, u, u₂} C) :
    StrictPosetTrans F' G ≃ StrictTrans F' G.toStrictPseudofunctor where
  toFun := toStrictTrans
  invFun := ofStrictTrans
  left_inv _ := ext fun _ _ ↦ rfl
  right_inv _ := StrictTrans.ext fun A ↦ by
    apply Cat.ext
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
    intro _ _ _
    exact StrictPosetFunctor.catOf_hom_eq _ _

end StrictPosetTrans

section Extensions

variable {α β : Type*} [PartialOrder α] [PartialOrder β]

/-- `l` is the left extension of `x : α` along a monotone restriction map `r : β →o α`:
`x ≤ r l`, and `l ≤ y` for every `y : β` with `x ≤ r y`. -/
def IsLeftExtension (r : β →o α) (x : α) (l : β) : Prop :=
  x ≤ r l ∧ ∀ y : β, x ≤ r y → l ≤ y

lemma isLeftExtension_iff {r : β →o α} {x : α} {l : β} :
    IsLeftExtension r x l ↔ x ≤ r l ∧ ∀ y : β, x ≤ r y → l ≤ y :=
  Iff.rfl

/-- `u` is the right extension of `x : α` along a monotone restriction map `r : β →o α`:
`r u ≤ x`, and `y ≤ u` for every `y : β` with `r y ≤ x`. -/
def IsRightExtension (r : β →o α) (x : α) (u : β) : Prop :=
  r u ≤ x ∧ ∀ y : β, r y ≤ x → y ≤ u

lemma isRightExtension_iff {r : β →o α} {x : α} {u : β} :
    IsRightExtension r x u ↔ r u ≤ x ∧ ∀ y : β, r y ≤ x → y ≤ u :=
  Iff.rfl

lemma IsLeftExtension.unique {r : β →o α} {x : α} {l₁ l₂ : β}
    (h₁ : IsLeftExtension r x l₁) (h₂ : IsLeftExtension r x l₂) : l₁ = l₂ :=
  le_antisymm (h₁.2 l₂ h₂.1) (h₂.2 l₁ h₁.1)

lemma IsRightExtension.unique {r : β →o α} {x : α} {u₁ u₂ : β}
    (h₁ : IsRightExtension r x u₁) (h₂ : IsRightExtension r x u₂) : u₁ = u₂ :=
  le_antisymm (h₂.2 u₁ h₁.1) (h₁.2 u₂ h₂.1)

/-- A left extension `l` of `x` along `r` is proper if `r l = x`. -/
def IsProperLeftExtension (r : β →o α) (x : α) (l : β) : Prop :=
  IsLeftExtension r x l ∧ r l = x

lemma isProperLeftExtension_iff {r : β →o α} {x : α} {l : β} :
    IsProperLeftExtension r x l ↔ IsLeftExtension r x l ∧ r l = x :=
  Iff.rfl

/-- A right extension `u` of `x` along `r` is proper if `r u = x`. -/
def IsProperRightExtension (r : β →o α) (x : α) (u : β) : Prop :=
  IsRightExtension r x u ∧ r u = x

lemma isProperRightExtension_iff {r : β →o α} {x : α} {u : β} :
    IsProperRightExtension r x u ↔ IsRightExtension r x u ∧ r u = x :=
  Iff.rfl

/-- Pointwise left Kan extension formula of a functor `f : A ⥤ P` into a complete lattice `P`
along a functor `i : A ⥤ B`: `Lan_i f (y) = ⨆ (a : A) (_ : i.obj a ⟶ y), f.obj a`. -/
noncomputable def pointwiseLan {A B : Type*} [Category* A] [Category* B]
    {P : Type*} [CompleteLattice P] (i : A ⥤ B) (f : A ⥤ P) : B ⥤ P where
  obj y := ⨆ (a : A) (_ : i.obj a ⟶ y), f.obj a
  map g := homOfLE <| iSup₂_le fun a h ↦ le_iSup₂_of_le a (h ≫ g) le_rfl
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- Pointwise right Kan extension formula of a functor `f : A ⥤ P` into a complete lattice `P`
along a functor `i : A ⥤ B`: `Ran_i f (y) = ⨅ (a : A) (_ : y ⟶ i.obj a), f.obj a`. -/
noncomputable def pointwiseRan {A B : Type*} [Category* A] [Category* B]
    {P : Type*} [CompleteLattice P] (i : A ⥤ B) (f : A ⥤ P) : B ⥤ P where
  obj y := ⨅ (a : A) (_ : y ⟶ i.obj a), f.obj a
  map g := homOfLE <| le_iInf₂ fun a h ↦ iInf₂_le_of_le a (g ≫ h) le_rfl
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

@[simp]
lemma pointwiseLan_obj {A B : Type*} [Category* A] [Category* B]
    {P : Type*} [CompleteLattice P] (i : A ⥤ B) (f : A ⥤ P) (y : B) :
    (pointwiseLan i f).obj y = ⨆ (a : A) (_ : i.obj a ⟶ y), f.obj a := by
  rfl

@[simp]
lemma pointwiseRan_obj {A B : Type*} [Category* A] [Category* B]
    {P : Type*} [CompleteLattice P] (i : A ⥤ B) (f : A ⥤ P) (y : B) :
    (pointwiseRan i f).obj y = ⨅ (a : A) (_ : y ⟶ i.obj a), f.obj a := by
  rfl

/-- `pointwiseLan i f` satisfies the universal property of the left Kan extension of `f` along `i`
in the poset of functors `B ⥤ P`. -/
lemma pointwiseLan_le_iff {A B : Type*} [Category* A] [Category* B]
    {P : Type*} [CompleteLattice P] (i : A ⥤ B) (f : A ⥤ P) (g : B ⥤ P) :
    (∀ y, (pointwiseLan i f).obj y ≤ g.obj y) ↔ (∀ a, f.obj a ≤ g.obj (i.obj a)) := by
  constructor
  · intro h a
    exact (le_iSup₂_of_le a (𝟙 (i.obj a)) le_rfl).trans (h (i.obj a))
  · intro h y
    exact iSup₂_le fun a u ↦ (h a).trans (leOfHom (g.map u))

/-- `pointwiseRan i f` satisfies the universal property of the right Kan extension of `f` along `i`
in the poset of functors `B ⥤ P`. -/
lemma le_pointwiseRan_iff {A B : Type*} [Category* A] [Category* B]
    {P : Type*} [CompleteLattice P] (i : A ⥤ B) (f : A ⥤ P) (g : B ⥤ P) :
    (∀ y, g.obj y ≤ (pointwiseRan i f).obj y) ↔ (∀ a, g.obj (i.obj a) ≤ f.obj a) := by
  constructor
  · intro h a
    exact (h (i.obj a)).trans (iInf₂_le_of_le a (𝟙 (i.obj a)) le_rfl)
  · intro h y
    exact le_iInf₂ fun a u ↦ (leOfHom (g.map u)).trans (h a)

/-- If `i : A ⥤ B` is full, then `(pointwiseLan i f) ∘ i = f`. -/
lemma pointwiseLan_comp_of_full {A B : Type*} [Category* A] [Category* B]
    {P : Type*} [CompleteLattice P] (i : A ⥤ B) [i.Full] (f : A ⥤ P) (a : A) :
    (pointwiseLan i f).obj (i.obj a) = f.obj a := by
  refine le_antisymm ?_ (le_iSup₂_of_le a (𝟙 (i.obj a)) le_rfl)
  exact iSup₂_le fun a' u ↦ leOfHom (f.map (i.preimage u))

/-- If `i : A ⥤ B` is full, then `(pointwiseRan i f) ∘ i = f`. -/
lemma pointwiseRan_comp_of_full {A B : Type*} [Category* A] [Category* B]
    {P : Type*} [CompleteLattice P] (i : A ⥤ B) [i.Full] (f : A ⥤ P) (a : A) :
    (pointwiseRan i f).obj (i.obj a) = f.obj a := by
  refine le_antisymm (iInf₂_le_of_le a (𝟙 (i.obj a)) le_rfl) ?_
  exact le_iInf₂ fun a' u ↦ leOfHom (f.map (i.preimage u))

end Extensions

section KappaDirected

/-- A subset `S` of a preorder `P` is `κ`-directed if every family of elements of `S` indexed by
a type of cardinality strictly less than `κ` has an upper bound in `S`. -/
def IsKappaDirected {P : Type u} [Preorder P] (κ : Cardinal.{u}) (S : Set P) : Prop :=
  ∀ (I : Type u), Cardinal.mk I < κ → ∀ f : I → P, (∀ i, f i ∈ S) →
    ∃ s ∈ S, ∀ i, f i ≤ s

lemma isKappaDirected_iff {P : Type u} [Preorder P] {κ : Cardinal.{u}} {S : Set P} :
    IsKappaDirected κ S ↔
      ∀ (I : Type u), Cardinal.mk I < κ → ∀ f : I → P, (∀ i, f i ∈ S) →
        ∃ s ∈ S, ∀ i, f i ≤ s :=
  Iff.rfl

/-- A monotone map `φ : P → Q` between complete lattices preserves `κ`-directed joins if it
commutes with `sSup` on every `κ`-directed subset of `P`. -/
def PreservesKappaDirectedSup {P Q : Type u} [CompleteLattice P] [CompleteLattice Q]
    (κ : Cardinal.{u}) (φ : P → Q) : Prop :=
  ∀ S : Set P, IsKappaDirected κ S → φ (sSup S) = sSup (φ '' S)

lemma preservesKappaDirectedSup_iff {P Q : Type u} [CompleteLattice P] [CompleteLattice Q]
    {κ : Cardinal.{u}} {φ : P → Q} :
    PreservesKappaDirectedSup κ φ ↔
      ∀ S : Set P, IsKappaDirected κ S → φ (sSup S) = sSup (φ '' S) :=
  Iff.rfl

/-- Every `κ`-directed subset for a regular cardinal `κ` is nonempty and directed. -/
lemma IsKappaDirected.directedOn {P : Type u} [Preorder P] {κ : Cardinal.{u}}
    (hκ : κ.IsRegular) {S : Set P} (hS : IsKappaDirected κ S) :
    S.Nonempty ∧ DirectedOn (· ≤ ·) S := by
  constructor
  · have h0 : Cardinal.mk PEmpty.{u + 1} < κ := by
      simpa using hκ.pos
    obtain ⟨s, hs, _⟩ := hS PEmpty h0 PEmpty.elim (fun i ↦ PEmpty.elim i)
    exact ⟨s, hs⟩
  · intro x hx y hy
    have h2 : Cardinal.mk (ULift.{u} Bool) < κ := by
      simpa using hκ.nat_lt 2
    let f : ULift.{u} Bool → P := fun b ↦ if b.down then x else y
    have hf : ∀ b, f b ∈ S := fun b ↦ by
      cases b with | up b => cases b <;> assumption
    obtain ⟨z, hz, hle⟩ := hS (ULift.{u} Bool) h2 f hf
    exact ⟨z, hz, hle ⟨true⟩, hle ⟨false⟩⟩

/-- For `κ = ℵ₀`, a subset `S` is `ℵ₀`-directed if and only if it is nonempty and directed. -/
lemma isKappaDirected_aleph0_iff {P : Type u} [Preorder P] {S : Set P} :
    IsKappaDirected Cardinal.aleph0.{u} S ↔ S.Nonempty ∧ DirectedOn (· ≤ ·) S := by
  constructor
  · exact IsKappaDirected.directedOn Cardinal.isRegular_aleph0
  · rintro ⟨⟨s₀, hs₀⟩, hdir⟩ I hI f hf
    have : Finite I := Cardinal.lt_aleph0_iff_finite.mp hI
    classical
    have : Fintype I := Fintype.ofFinite I
    suffices ∀ t : Finset I, ∃ s ∈ S, ∀ i ∈ t, f i ≤ s by
      obtain ⟨s, hs, hle⟩ := this Finset.univ
      exact ⟨s, hs, fun i ↦ hle i (Finset.mem_univ i)⟩
    intro t
    induction t using Finset.induction with
    | empty => exact ⟨s₀, hs₀, fun _ hi ↦ False.elim (Finset.notMem_empty _ hi)⟩
    | @insert a t' ha ih =>
      obtain ⟨s, hs, hle⟩ := ih
      obtain ⟨u, hu, hfa, hsu⟩ := hdir (f a) (hf a) s hs
      refine ⟨u, hu, fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact hfa
      · exact (hle i hi').trans hsu

end KappaDirected

end Papers.arxiv_2210_01720

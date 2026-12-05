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

public import Papers.arxiv_2210_01720.ColaxCoends
public import Papers.arxiv_2210_01720.Defs
public import Papers.arxiv_2210_01720.LaxCoends
public import Papers.arxiv_2210_01720.MonadFormula
public import Papers.arxiv_2210_01720.Transformations

/-!
# Free Strictification Adjunctions (`arXiv:2210.01720`, Section 4)

Formalizes Propositions 4.3, 4.5, and 4.6 of Section 4 under standard Lean axioms: the coproduct
lift `F^#_#` (`sumLiftFunctor`), `Cat`-valued lax/colax/general transformations, the free
strictification bijections `[F^#, G]_s ≃ [F, G]_l`, `[F_#, G]_s ≃ [F, G]_c`, and
`[F^#_#, G]_s ≃ [F, G]`, their poset-valued order isomorphisms, adjunction units, the colax
counit `c' : F_# → F`, strict comparisons `l : F^#_# → F^#` and `c : F^#_# → F_#`, the diamond
identity `l ≫ l' = c ≫ c'`, and the Kan extension characterizations of `laxBar` and `colaxUnder`.

## Source correspondence
- Ruben Van Belle, *"A categorical proof of the Carathéodory extension theorem"*,
  `arXiv:2210.01720`, Section 4 (`\label{4}`: Propositions 4.3 `\label{Blackwell}`,
  4.5 `\label{blackwell}`, and 4.6, comparison diamond `l, l', c, c'`, and extension formulas).
-/

public section

namespace Papers.arxiv_2210_01720

open CategoryTheory Bicategory

attribute [local instance] StrictPosetFunctor.instPartialOrder
universe w v u v₁ u₁ v₂ u₂

section Helpers

variable {C : Type u} [Bicategory.{w, v} C] [Bicategory.Strict C]
variable {F H : StrictPseudofunctor C Cat.{v₁, u₁}}

omit [Bicategory.Strict C] in
private lemma strict_map₂_eqToHom_app (F : StrictPseudofunctor C Cat.{v₁, u₁}) {a b : C}
    {f g : a ⟶ b} (h : f = g) (y : F.obj a) :
    (F.map₂ (eqToHom h)).toNatTrans.app y = eqToHom (by rw [h]) := by subst h; simp
private lemma strictTrans_nat_map (τ : StrictTrans F H) {A B : C} (f : A ⟶ B) {x y : F.obj A}
    (u : x ⟶ y) :
    (H.map f).toFunctor.map ((τ.app A).toFunctor.map u) = eqToHom (τ.naturality_obj f x) ≫
      (τ.app B).toFunctor.map ((F.map f).toFunctor.map u) ≫ eqToHom (τ.naturality_obj f y).symm :=
  CategoryTheory.Functor.congr_hom (congrArg Cat.Hom.toFunctor (τ.naturality f)) u
private lemma strictTrans_nat₂_app (τ : StrictTrans F H) {A B : C} {f g : A ⟶ B} (α : f ⟶ g)
    (x : F.obj A) :
    (H.map₂ α).toNatTrans.app ((τ.app A).toFunctor.obj x) = eqToHom (τ.naturality_obj f x) ≫
      (τ.app B).toFunctor.map ((F.map₂ α).toNatTrans.app x) ≫
      eqToHom (τ.naturality_obj g x).symm := by
  have h := congrArg (fun η ↦ η.toNatTrans.app x) (τ.naturality₂ α)
  simpa only [Cat.whiskerLeft_app, Cat.whiskerRight_app, Cat.Hom₂.comp_app, Cat.eqToHom_app] using h
private def strictTransId (F : StrictPseudofunctor C Cat.{v₁, u₁}) : StrictTrans F F where
  app A := 𝟙 (F.obj A)
  naturality _ := by simp
  naturality₂ _ := by apply Cat.Hom₂.ext; ext x; simp
omit [Bicategory.Strict C] in
private lemma laxMorEq {A B : C} {g₁ g₂ : B ⟶ A} {y : F.obj B} (h : g₁ = g₂) :
    (⟨B, g₁, y⟩ : LaxLiftObj F A) = ⟨B, g₂, y⟩ := LaxLiftObj.ext rfl (heq_of_eq h) HEq.rfl
omit [Bicategory.Strict C] in
private lemma colaxMorEq {A B : C} {g₁ g₂ : B ⟶ A} {y : F.obj B} (h : g₁ = g₂) :
    (⟨B, g₁, y⟩ : ColaxLiftObj F A) = ⟨B, g₂, y⟩ := ColaxLiftObj.ext rfl (heq_of_eq h) HEq.rfl
private def laxLiftMapHom {A₁ A₂ : C} (f : A₁ ⟶ A₂) {x₁ x₂ : LaxLiftObj F A₁} (h : x₁ ⟶ x₂) :
    (⟨x₁.base, x₁.mor ≫ f, x₁.elem⟩ : LaxLiftObj F A₂) ⟶ ⟨x₂.base, x₂.mor ≫ f, x₂.elem⟩ :=
  (laxLiftMap F f).map h
private lemma laxLiftMapHom_mk {A₁ A₂ : C} (f : A₁ ⟶ A₂) {x₁ x₂ : LaxLiftObj F A₁}
    (φ : LaxLiftPreHom x₁ x₂) : laxLiftMapHom f (LaxLiftHom.mk φ) =
      LaxLiftHom.mk (x₁ := ⟨x₁.base, x₁.mor ≫ f, x₁.elem⟩) (x₂ := ⟨x₂.base, x₂.mor ≫ f, x₂.elem⟩)
        ⟨φ.s, eqToHom (Strict.assoc φ.s x₁.mor f).symm ≫ (φ.cell ▷ f), φ.hom⟩ := rfl
private def laxLiftMap₂App {A₁ A₂ : C} {f₁ f₂ : A₁ ⟶ A₂} (θ : f₁ ⟶ f₂) (x : LaxLiftObj F A₁) :
    (⟨x.base, x.mor ≫ f₁, x.elem⟩ : LaxLiftObj F A₂) ⟶ ⟨x.base, x.mor ≫ f₂, x.elem⟩ :=
  ((laxLiftFunctor F).map₂ θ).toNatTrans.app x
private lemma laxLiftMap₂App_eq {A₁ A₂ : C} {f₁ f₂ : A₁ ⟶ A₂} (θ : f₁ ⟶ f₂) (x : LaxLiftObj F A₁) :
    laxLiftMap₂App θ x =
      LaxLiftHom.mk (x₁ := ⟨x.base, x.mor ≫ f₁, x.elem⟩) (x₂ := ⟨x.base, x.mor ≫ f₂, x.elem⟩)
        ⟨𝟙 x.base, eqToHom (Strict.id_comp (x.mor ≫ f₁)) ≫ (x.mor ◁ θ),
          eqToHom (strict_map_id_obj F x.base x.elem).symm⟩ := rfl
private def colaxLiftMapHom {A₁ A₂ : C} (f : A₁ ⟶ A₂) {x₁ x₂ : ColaxLiftObj F A₁} (h : x₁ ⟶ x₂) :
    (⟨x₁.base, x₁.mor ≫ f, x₁.elem⟩ : ColaxLiftObj F A₂) ⟶ ⟨x₂.base, x₂.mor ≫ f, x₂.elem⟩ :=
  (colaxLiftMap F f).map h
private lemma colaxLiftMapHom_mk {A₁ A₂ : C} (f : A₁ ⟶ A₂) {x₁ x₂ : ColaxLiftObj F A₁}
    (φ : ColaxLiftPreHom x₁ x₂) : colaxLiftMapHom f (ColaxLiftHom.mk φ) =
      ColaxLiftHom.mk (x₁ := ⟨x₁.base, x₁.mor ≫ f, x₁.elem⟩)
        (x₂ := ⟨x₂.base, x₂.mor ≫ f, x₂.elem⟩)
        ⟨φ.s, (φ.cell ▷ f) ≫ eqToHom (Strict.assoc φ.s x₂.mor f), φ.hom⟩ := rfl
private def colaxLiftMap₂App {A₁ A₂ : C} {f₁ f₂ : A₁ ⟶ A₂} (θ : f₁ ⟶ f₂) (x : ColaxLiftObj F A₁) :
    (⟨x.base, x.mor ≫ f₁, x.elem⟩ : ColaxLiftObj F A₂) ⟶ ⟨x.base, x.mor ≫ f₂, x.elem⟩ :=
  ((colaxLiftFunctor F).map₂ θ).toNatTrans.app x
private lemma colaxLiftMap₂App_eq {A₁ A₂ : C} {f₁ f₂ : A₁ ⟶ A₂} (θ : f₁ ⟶ f₂)
    (x : ColaxLiftObj F A₁) : colaxLiftMap₂App θ x =
      ColaxLiftHom.mk (x₁ := ⟨x.base, x.mor ≫ f₁, x.elem⟩) (x₂ := ⟨x.base, x.mor ≫ f₂, x.elem⟩)
        ⟨𝟙 x.base, (x.mor ◁ θ) ≫ eqToHom (Strict.id_comp (x.mor ≫ f₂)).symm,
          eqToHom (strict_map_id_obj F x.base x.elem)⟩ := rfl

end Helpers

/-! ## Section 1: The Coproduct Lift `F^#_#` (`sumLiftFunctor`) -/

section SumLift

variable {C : Type u} [Bicategory.{w, v} C]
variable {F : StrictPseudofunctor C Cat.{v₁, u₁}}

/-- Objects of the coproduct lift category `F^#_# A = ∑_B C(B, A) × F B`. -/
@[ext]
structure SumLiftObj (F : StrictPseudofunctor C Cat.{v₁, u₁}) (A : C) : Type (max u v u₁) where
  /-- Base object `B` in `C`. -/
  base : C
  /-- 1-morphism `g : base ⟶ A` in `C`. -/
  mor : base ⟶ A
  /-- Object `y` of `F.obj base`. -/
  elem : F.obj base

/-- Morphisms in `F^#_# A`: pairs `(α : g₁ ⟶ g₂, u : y₁ ⟶ y₂)` within a fixed fiber `B`,
universe-lifted to `Type (max v w v₁)` to match `F^# A` and `F_# A`. -/
structure SumLiftHom {A : C} (x₁ x₂ : SumLiftObj F A) : Type (max v w v₁) where
  /-- Equality of base objects `x₁.base = x₂.base`. -/
  eq_base : x₁.base = x₂.base
  /-- Universe-lifted 2-cell `x₁.mor ⟶ x₂.mor` in `C(B, A)`. -/
  cellULift : ULift.{v} ((eq_base ▸ x₁.mor) ⟶ x₂.mor)
  /-- Morphism `x₁.elem ⟶ x₂.elem` in `F.obj B`. -/
  hom : (eq_base ▸ x₁.elem) ⟶ x₂.elem

/-- Extensionality for morphisms in `F^#_# A`. -/
lemma SumLiftHom.ext {A : C} {x₁ x₂ : SumLiftObj F A} {h₁ h₂ : SumLiftHom x₁ x₂}
    (hc : h₁.cellULift.down = h₂.cellULift.down) (hu : h₁.hom = h₂.hom) : h₁ = h₂ := by
  rcases h₁ with ⟨e₁, ⟨c₁⟩, u₁⟩; rcases h₂ with ⟨e₂, ⟨c₂⟩, u₂⟩; cases hc; cases hu; rfl

/-- Category structure on `SumLiftObj F A` (`∑_B C(B, A) × F B`). -/
instance instCategorySumLiftObj (F : StrictPseudofunctor C Cat.{v₁, u₁}) (A : C) :
    Category.{max v w v₁} (SumLiftObj F A) where
  Hom := SumLiftHom
  id x := ⟨rfl, ⟨𝟙 x.mor⟩, 𝟙 x.elem⟩
  comp := by
    rintro ⟨B₁, g₁, y₁⟩ ⟨B₂, g₂, y₂⟩ ⟨B₃, g₃, y₃⟩ ⟨e₁, ⟨α₁⟩, u₁⟩ ⟨e₂, ⟨α₂⟩, u₂⟩
    dsimp only at e₁ e₂ α₁ α₂ u₁ u₂; subst e₁; subst e₂; exact ⟨rfl, ⟨α₁ ≫ α₂⟩, u₁ ≫ u₂⟩
  id_comp := by
    rintro ⟨B₁, g₁, y₁⟩ ⟨B₂, g₂, y₂⟩ ⟨e, ⟨α⟩, u⟩
    dsimp only at e α u; subst e; exact SumLiftHom.ext (Category.id_comp α) (Category.id_comp u)
  comp_id := by
    rintro ⟨B₁, g₁, y₁⟩ ⟨B₂, g₂, y₂⟩ ⟨e, ⟨α⟩, u⟩
    dsimp only at e α u; subst e; exact SumLiftHom.ext (Category.comp_id α) (Category.comp_id u)
  assoc := by
    rintro ⟨B₁, g₁, y₁⟩ ⟨B₂, g₂, y₂⟩ ⟨B₃, g₃, y₃⟩ ⟨B₄, g₄, y₄⟩ ⟨e₁, ⟨α₁⟩, u₁⟩ ⟨e₂, ⟨α₂⟩, u₂⟩
      ⟨e₃, ⟨α₃⟩, u₃⟩
    dsimp only at e₁ e₂ e₃ α₁ α₂ α₃ u₁ u₂ u₃; subst e₁; subst e₂; subst e₃
    exact SumLiftHom.ext (Category.assoc α₁ α₂ α₃) (Category.assoc u₁ u₂ u₃)

/-- Constructor for a morphism in `F^#_# A` between objects with the same base `B`. -/
@[expose] def SumLiftHom.mkSame {A B : C} {g₁ g₂ : B ⟶ A} {y₁ y₂ : F.obj B}
    (α : g₁ ⟶ g₂) (u : y₁ ⟶ y₂) : (⟨B, g₁, y₁⟩ : SumLiftObj F A) ⟶ ⟨B, g₂, y₂⟩ := ⟨rfl, ⟨α⟩, u⟩
/-- Non-dependent eliminator for morphisms in `F^#_# A` reducing to `SumLiftHom.mkSame α u`. -/
@[expose] def SumLiftHom.elim {A : C} {motive : SumLiftObj F A → SumLiftObj F A → Sort*}
    (mk : ∀ {B : C} {g₁ g₂ : B ⟶ A} {y₁ y₂ : F.obj B} (_α : g₁ ⟶ g₂) (_u : y₁ ⟶ y₂),
      motive ⟨B, g₁, y₁⟩ ⟨B, g₂, y₂⟩)
    {x₁ x₂ : SumLiftObj F A} (h : x₁ ⟶ x₂) : motive x₁ x₂ := by
  rcases x₁ with ⟨B₁, g₁, y₁⟩; rcases x₂ with ⟨B₂, g₂, y₂⟩; rcases h with ⟨e, ⟨α⟩, u⟩
  dsimp only at e α u; subst e; exact mk α u
@[simp] lemma SumLiftHom.elim_mkSame {A : C} {motive : SumLiftObj F A → SumLiftObj F A → Sort*}
    (mk : ∀ {B : C} {g₁ g₂ : B ⟶ A} {y₁ y₂ : F.obj B} (_α : g₁ ⟶ g₂) (_u : y₁ ⟶ y₂),
      motive ⟨B, g₁, y₁⟩ ⟨B, g₂, y₂⟩)
    {B : C} {g₁ g₂ : B ⟶ A} {y₁ y₂ : F.obj B} (α : g₁ ⟶ g₂) (u : y₁ ⟶ y₂) :
    SumLiftHom.elim (motive := motive) mk (SumLiftHom.mkSame α u) = mk α u := rfl
/-- Induction principle for morphisms in `F^#_# A`. -/
@[elab_as_elim]
private lemma SumLiftHom.ind {A : C} {motive : ∀ {x₁ x₂ : SumLiftObj F A}, (x₁ ⟶ x₂) → Prop}
    (mk : ∀ {B : C} {g₁ g₂ : B ⟶ A} {y₁ y₂ : F.obj B} (α : g₁ ⟶ g₂) (u : y₁ ⟶ y₂),
      motive (SumLiftHom.mkSame α u))
    {x₁ x₂ : SumLiftObj F A} (h : x₁ ⟶ x₂) : motive h := by
  rcases x₁ with ⟨B₁, g₁, y₁⟩; rcases x₂ with ⟨B₂, g₂, y₂⟩; rcases h with ⟨e, ⟨α⟩, u⟩
  dsimp only at e α u; subst e; exact mk α u
@[simp] lemma sumLiftHom_id_eq {A : C} (x : SumLiftObj F A) :
    𝟙 x = SumLiftHom.mkSame (𝟙 x.mor) (𝟙 x.elem) := rfl
@[simp] lemma sumLiftHom_comp_mkSame {A B : C} {g₁ g₂ g₃ : B ⟶ A} {y₁ y₂ y₃ : F.obj B}
    (α₁ : g₁ ⟶ g₂) (u₁ : y₁ ⟶ y₂) (α₂ : g₂ ⟶ g₃) (u₂ : y₂ ⟶ y₃) :
    SumLiftHom.mkSame (F := F) α₁ u₁ ≫ SumLiftHom.mkSame α₂ u₂ =
      SumLiftHom.mkSame (α₁ ≫ α₂) (u₁ ≫ u₂) := rfl
private lemma sumMorEq {A B : C} {g₁ g₂ : B ⟶ A} {y : F.obj B} (h : g₁ = g₂) :
    (⟨B, g₁, y⟩ : SumLiftObj F A) = ⟨B, g₂, y⟩ := SumLiftObj.ext rfl (heq_of_eq h) HEq.rfl
lemma sumLiftObj_eqToHom_mor {A B : C} {g₁ g₂ : B ⟶ A} {y : F.obj B} (hg : g₁ = g₂) :
    (eqToHom (SumLiftObj.ext rfl (heq_of_eq hg) HEq.rfl) :
      (⟨B, g₁, y⟩ : SumLiftObj F A) ⟶ ⟨B, g₂, y⟩) =
      SumLiftHom.mkSame (eqToHom hg) (𝟙 y) := by subst hg; rfl

/-- Action of a 1-morphism `f : A₁ ⟶ A₂` on `SumLiftObj F A₁ ⥤ SumLiftObj F A₂`. -/
@[expose] def sumLiftMap (F : StrictPseudofunctor C Cat.{v₁, u₁}) {A₁ A₂ : C} (f : A₁ ⟶ A₂) :
    SumLiftObj F A₁ ⥤ SumLiftObj F A₂ where
  obj x := ⟨x.base, x.mor ≫ f, x.elem⟩
  map h := SumLiftHom.elim
    (motive := fun x₁ x₂ ↦ (⟨x₁.base, x₁.mor ≫ f, x₁.elem⟩ : SumLiftObj F A₂) ⟶
      ⟨x₂.base, x₂.mor ≫ f, x₂.elem⟩) (fun α u ↦ SumLiftHom.mkSame (α ▷ f) u) h
  map_id x := SumLiftHom.ext (id_whiskerRight x.mor f) rfl
  map_comp := by
    rintro ⟨B₁, g₁, y₁⟩ ⟨B₂, g₂, y₂⟩ ⟨B₃, g₃, y₃⟩ ⟨e₁, ⟨α₁⟩, u₁⟩ ⟨e₂, ⟨α₂⟩, u₂⟩
    dsimp only at e₁ e₂ α₁ α₂ u₁ u₂; subst e₁; subst e₂
    exact SumLiftHom.ext (comp_whiskerRight α₁ α₂ f) rfl
/-- Action of a 2-morphism `θ : f₁ ⟶ f₂` on `sumLiftMap F f₁ ⟶ sumLiftMap F f₂`. -/
@[expose] def sumLiftMap₂ (F : StrictPseudofunctor C Cat.{v₁, u₁}) {A₁ A₂ : C}
    {f₁ f₂ : A₁ ⟶ A₂} (θ : f₁ ⟶ f₂) : sumLiftMap F f₁ ⟶ sumLiftMap F f₂ where
  app x := SumLiftHom.mkSame (x.mor ◁ θ) (𝟙 x.elem)
  naturality {x₁ x₂} h := by
    induction h using SumLiftHom.ind with | mk α u =>
    exact SumLiftHom.ext (Bicategory.whisker_exchange α θ).symm
      ((Category.comp_id u).trans (Category.id_comp u).symm)
private def sumLiftMapHom {A₁ A₂ : C} (f : A₁ ⟶ A₂) {x₁ x₂ : SumLiftObj F A₁} (h : x₁ ⟶ x₂) :
    (⟨x₁.base, x₁.mor ≫ f, x₁.elem⟩ : SumLiftObj F A₂) ⟶ ⟨x₂.base, x₂.mor ≫ f, x₂.elem⟩ :=
  (sumLiftMap F f).map h
private lemma sumLiftMapHom_mkSame {A₁ A₂ B : C} (f : A₁ ⟶ A₂) {g₁ g₂ : B ⟶ A₁} {y₁ y₂ : F.obj B}
    (α : g₁ ⟶ g₂) (u : y₁ ⟶ y₂) :
    sumLiftMapHom f (SumLiftHom.mkSame (F := F) α u) = SumLiftHom.mkSame (α ▷ f) u := rfl

variable [Bicategory.Strict C]

lemma sumLiftMap_id (F : StrictPseudofunctor C Cat.{v₁, u₁}) (A : C) :
    (sumLiftMap F (𝟙 A)).toCatHom = 𝟙 (Cat.of (SumLiftObj F A)) := by
  apply Cat.ext; change sumLiftMap F (𝟙 A) = 𝟭 (SumLiftObj F A)
  refine CategoryTheory.Functor.ext (fun x ↦ sumMorEq (Strict.comp_id x.mor)) ?_
  intro x₁ x₂ h; induction h using SumLiftHom.ind with | mk α u =>
  rename_i B g₁ g₂ y₁ y₂
  change SumLiftHom.mkSame (α ▷ 𝟙 A) u = eqToHom (sumMorEq (Strict.comp_id g₁)) ≫
    SumLiftHom.mkSame α u ≫ eqToHom (sumMorEq (Strict.comp_id g₂).symm)
  rw [sumLiftObj_eqToHom_mor (Strict.comp_id g₁), sumLiftObj_eqToHom_mor (Strict.comp_id g₂).symm,
    sumLiftHom_comp_mkSame, sumLiftHom_comp_mkSame, strict_whiskerRight_id]
  simp only [Category.id_comp, Category.comp_id]

lemma sumLiftMap_comp (F : StrictPseudofunctor C Cat.{v₁, u₁}) {A₁ A₂ A₃ : C}
    (f : A₁ ⟶ A₂) (g : A₂ ⟶ A₃) :
    (sumLiftMap F (f ≫ g)).toCatHom = (sumLiftMap F f).toCatHom ≫ (sumLiftMap F g).toCatHom := by
  apply Cat.ext; change sumLiftMap F (f ≫ g) = sumLiftMap F f ⋙ sumLiftMap F g
  refine CategoryTheory.Functor.ext (fun x ↦ sumMorEq (Strict.assoc x.mor f g).symm) ?_
  intro x₁ x₂ h; induction h using SumLiftHom.ind with | mk α u =>
  rename_i B g₁ g₂ y₁ y₂
  change SumLiftHom.mkSame (α ▷ (f ≫ g)) u = eqToHom (sumMorEq (Strict.assoc g₁ f g).symm) ≫
    SumLiftHom.mkSame (α ▷ f ▷ g) u ≫ eqToHom (sumMorEq (Strict.assoc g₂ f g))
  rw [sumLiftObj_eqToHom_mor (Strict.assoc g₁ f g).symm,
    sumLiftObj_eqToHom_mor (Strict.assoc g₂ f g), sumLiftHom_comp_mkSame,
    sumLiftHom_comp_mkSame, strict_whiskerRight_comp]
  simp only [Category.id_comp, Category.comp_id]

/-- The coproduct lift strict 2-functor `F^#_# : C → Cat`. -/
@[expose] def sumLiftFunctor (F : StrictPseudofunctor C Cat.{v₁, u₁}) :
    StrictPseudofunctor C Cat.{max v w v₁, max u v u₁} :=
  StrictPseudofunctor.mk''
    { obj := fun A ↦ Cat.of (SumLiftObj F A)
      map := fun f ↦ (sumLiftMap F f).toCatHom
      map₂ := fun θ ↦ (sumLiftMap₂ F θ).toCatHom₂
      map₂_id := fun f ↦ by
        apply Cat.Hom₂.ext; ext ⟨B, g, y⟩
        change SumLiftHom.mkSame (g ◁ 𝟙 f) (𝟙 y) = SumLiftHom.mkSame (𝟙 (g ≫ f)) (𝟙 y)
        rw [whiskerLeft_id]
      map₂_comp := fun θ₁ θ₂ ↦ by
        apply Cat.Hom₂.ext; ext ⟨B, g, y⟩
        change SumLiftHom.mkSame (g ◁ (θ₁ ≫ θ₂)) (𝟙 y) =
          SumLiftHom.mkSame ((g ◁ θ₁) ≫ (g ◁ θ₂)) (𝟙 y ≫ 𝟙 y)
        rw [whiskerLeft_comp, Category.id_comp]
      map_id := sumLiftMap_id F
      map_comp := sumLiftMap_comp F
      map₂_whisker_left := fun {a b c} f {g g'} θ ↦ by
        apply Cat.Hom₂.ext; ext ⟨B, h, y⟩
        simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.eqToHom_app]
        change SumLiftHom.mkSame (h ◁ (f ◁ θ)) (𝟙 y) =
          eqToHom (sumMorEq (Strict.assoc h f g).symm) ≫ SumLiftHom.mkSame ((h ≫ f) ◁ θ) (𝟙 y) ≫
            eqToHom (sumMorEq (Strict.assoc h f g'))
        rw [sumLiftObj_eqToHom_mor (Strict.assoc h f g).symm,
          sumLiftObj_eqToHom_mor (Strict.assoc h f g'), sumLiftHom_comp_mkSame,
          sumLiftHom_comp_mkSame, strict_whiskerLeft_comp]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
          Category.id_comp, Category.comp_id]
      map₂_whisker_right := fun {a b c} {f f'} θ g ↦ by
        apply Cat.Hom₂.ext; ext ⟨B, h, y⟩
        simp only [Cat.Hom₂.comp_app, Cat.whiskerRight_app, Cat.eqToHom_app]
        change SumLiftHom.mkSame (h ◁ (θ ▷ g)) (𝟙 y) =
          eqToHom (sumMorEq (Strict.assoc h f g).symm) ≫ SumLiftHom.mkSame ((h ◁ θ) ▷ g) (𝟙 y) ≫
            eqToHom (sumMorEq (Strict.assoc h f' g))
        rw [sumLiftObj_eqToHom_mor (Strict.assoc h f g).symm,
          sumLiftObj_eqToHom_mor (Strict.assoc h f' g), sumLiftHom_comp_mkSame,
          sumLiftHom_comp_mkSame, strict_whiskerLeft_whiskerRight]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
          Category.id_comp, Category.comp_id] }

@[simp] lemma sumLiftFunctor_obj (F : StrictPseudofunctor C Cat.{v₁, u₁}) (A : C) :
    (sumLiftFunctor F).obj A = Cat.of (SumLiftObj F A) := rfl
@[simp] lemma sumLiftFunctor_map_obj (F : StrictPseudofunctor C Cat.{v₁, u₁}) {A₁ A₂ : C}
    (f : A₁ ⟶ A₂) (x : SumLiftObj F A₁) :
    ((sumLiftFunctor F).map f).toFunctor.obj x = ⟨x.base, x.mor ≫ f, x.elem⟩ := rfl
@[simp] lemma sumLiftFunctor_map_map_mkSame (F : StrictPseudofunctor C Cat.{v₁, u₁}) {A₁ A₂ : C}
    (f : A₁ ⟶ A₂) {B : C} {g₁ g₂ : B ⟶ A₁} {y₁ y₂ : F.obj B} (α : g₁ ⟶ g₂) (u : y₁ ⟶ y₂) :
    ((sumLiftFunctor F).map f).toFunctor.map (SumLiftHom.mkSame (F := F) α u) =
      SumLiftHom.mkSame (α ▷ f) u := rfl
@[simp] lemma sumLiftFunctor_map₂_app (F : StrictPseudofunctor C Cat.{v₁, u₁}) {A₁ A₂ : C}
    {f₁ f₂ : A₁ ⟶ A₂} (θ : f₁ ⟶ f₂) (x : SumLiftObj F A₁) :
    ((sumLiftFunctor F).map₂ θ).toNatTrans.app x = SumLiftHom.mkSame (x.mor ◁ θ) (𝟙 x.elem) := rfl

private def sumLiftMap₂App {A₁ A₂ : C} {f₁ f₂ : A₁ ⟶ A₂} (θ : f₁ ⟶ f₂) (x : SumLiftObj F A₁) :
    (⟨x.base, x.mor ≫ f₁, x.elem⟩ : SumLiftObj F A₂) ⟶ ⟨x.base, x.mor ≫ f₂, x.elem⟩ :=
  ((sumLiftFunctor F).map₂ θ).toNatTrans.app x

private lemma sumLiftMap₂App_eq {A₁ A₂ : C} {f₁ f₂ : A₁ ⟶ A₂} (θ : f₁ ⟶ f₂)
    (x : SumLiftObj F A₁) : sumLiftMap₂App θ x = SumLiftHom.mkSame (x.mor ◁ θ) (𝟙 x.elem) := rfl

end SumLift

/-! ## Section 2: `Cat`-Valued Lax, Colax, and General Transformations -/

section CatTransformations

variable {C : Type u} [Bicategory.{w, v} C]
variable {F : StrictPseudofunctor C Cat.{v₁, u₁}} {G : StrictPseudofunctor C Cat.{v₂, u₂}}

/-- A lax transformation `λ : F → G` between `Cat`-valued strict 2-functors. -/
structure LaxCatTrans (F : StrictPseudofunctor C Cat.{v₁, u₁})
    (G : StrictPseudofunctor C Cat.{v₂, u₂}) where
  /-- Component functor `λ_A : F A ⥤ G A`. -/
  app : ∀ A : C, F.obj A ⥤ G.obj A
  /-- Lax naturality 2-cell `(F f) ⋙ λ_B ⟶ λ_A ⋙ (G f)`. -/
  cell : ∀ {A B : C} (f : A ⟶ B), (F.map f).toFunctor ⋙ app B ⟶ app A ⋙ (G.map f).toFunctor
  /-- Unit coherence for `cell (𝟙 A)`. -/
  cell_id : ∀ (A : C) (x : F.obj A), (cell (𝟙 A)).app x =
    eqToHom (congrArg (app A).obj (strict_map_id_obj F A x)) ≫
      eqToHom (strict_map_id_obj G A ((app A).obj x)).symm
  /-- Composition coherence for `cell (f ≫ g)`. -/
  cell_comp : ∀ {A B D : C} (f : A ⟶ B) (g : B ⟶ D) (x : F.obj A), (cell (f ≫ g)).app x =
    eqToHom (congrArg (app D).obj (strict_map_comp_obj F f g x)) ≫
      (cell g).app ((F.map f).toFunctor.obj x) ≫ (G.map g).toFunctor.map ((cell f).app x) ≫
      eqToHom (strict_map_comp_obj G f g ((app A).obj x)).symm
  /-- 2-cell coherence for `γ : f ⟶ g`. -/
  cell_map₂ : ∀ {A B : C} {f g : A ⟶ B} (γ : f ⟶ g) (x : F.obj A),
    (cell f).app x ≫ (G.map₂ γ).toNatTrans.app ((app A).obj x) =
      (app B).map ((F.map₂ γ).toNatTrans.app x) ≫ (cell g).app x

/-- A colax transformation `σ : F → G` between `Cat`-valued strict 2-functors. -/
structure ColaxCatTrans (F : StrictPseudofunctor C Cat.{v₁, u₁})
    (G : StrictPseudofunctor C Cat.{v₂, u₂}) where
  /-- Component functor `σ_A : F A ⥤ G A`. -/
  app : ∀ A : C, F.obj A ⥤ G.obj A
  /-- Colax naturality 2-cell `σ_A ⋙ (G f) ⟶ (F f) ⋙ σ_B`. -/
  cell : ∀ {A B : C} (f : A ⟶ B), app A ⋙ (G.map f).toFunctor ⟶ (F.map f).toFunctor ⋙ app B
  /-- Unit coherence for `cell (𝟙 A)`. -/
  cell_id : ∀ (A : C) (x : F.obj A), (cell (𝟙 A)).app x =
    eqToHom (strict_map_id_obj G A ((app A).obj x)) ≫
      eqToHom (congrArg (app A).obj (strict_map_id_obj F A x)).symm
  /-- Composition coherence for `cell (f ≫ g)`. -/
  cell_comp : ∀ {A B D : C} (f : A ⟶ B) (g : B ⟶ D) (x : F.obj A), (cell (f ≫ g)).app x =
    eqToHom (strict_map_comp_obj G f g ((app A).obj x)) ≫
      (G.map g).toFunctor.map ((cell f).app x) ≫ (cell g).app ((F.map f).toFunctor.obj x) ≫
      eqToHom (congrArg (app D).obj (strict_map_comp_obj F f g x)).symm
  /-- 2-cell coherence for `γ : f ⟶ g`. -/
  cell_map₂ : ∀ {A B : C} {f g : A ⟶ B} (γ : f ⟶ g) (x : F.obj A),
    (G.map₂ γ).toNatTrans.app ((app A).obj x) ≫ (cell g).app x =
      (cell f).app x ≫ (app B).map ((F.map₂ γ).toNatTrans.app x)

/-- A general (`∅`-)transformation `μ : F → G` between `Cat`-valued strict 2-functors. -/
@[ext]
structure GeneralCatTrans (F : StrictPseudofunctor C Cat.{v₁, u₁})
    (G : StrictPseudofunctor C Cat.{v₂, u₂}) where
  /-- Component functor `μ_A : F A ⥤ G A`. -/
  app : ∀ A : C, F.obj A ⥤ G.obj A

/-- Forget the lax 2-cells of a `LaxCatTrans`. -/
def LaxCatTrans.toGeneral (l : LaxCatTrans F G) : GeneralCatTrans F G := ⟨l.app⟩
/-- Forget the colax 2-cells of a `ColaxCatTrans`. -/
def ColaxCatTrans.toGeneral (σ : ColaxCatTrans F G) : GeneralCatTrans F G := ⟨σ.app⟩
@[simp] lemma LaxCatTrans.toGeneral_app (l : LaxCatTrans F G) (A : C) :
    l.toGeneral.app A = l.app A := by rfl
@[simp] lemma ColaxCatTrans.toGeneral_app (σ : ColaxCatTrans F G) (A : C) :
    σ.toGeneral.app A = σ.app A := by rfl

lemma LaxCatTrans.ext {l₁ l₂ : LaxCatTrans F G} (happ : ∀ A, l₁.app A = l₂.app A)
    (hcell : ∀ {A B : C} (f : A ⟶ B) (x : F.obj A),
      (l₁.cell f).app x = eqToHom (by rw [happ B]) ≫ (l₂.cell f).app x ≫ eqToHom (by rw [happ A])) :
    l₁ = l₂ := by
  cases l₁; cases l₂; have h := funext happ; subst h
  congr 1; funext A B f; ext x; simpa using hcell f x
lemma ColaxCatTrans.ext {σ₁ σ₂ : ColaxCatTrans F G} (happ : ∀ A, σ₁.app A = σ₂.app A)
    (hcell : ∀ {A B : C} (f : A ⟶ B) (x : F.obj A),
      (σ₁.cell f).app x = eqToHom (by rw [happ A]) ≫ (σ₂.cell f).app x ≫ eqToHom (by rw [happ B])) :
    σ₁ = σ₂ := by
  cases σ₁; cases σ₂; have h := funext happ; subst h
  congr 1; funext A B f; ext x; simpa using hcell f x

end CatTransformations

/-! ## Section 3: Proposition 4.3 (`F ↦ F^#` Left Adjoint to `[C, Cat]_s → [C, Cat]_l`) -/

section Prop43

variable {C : Type u} [Bicategory.{w, v} C] [Bicategory.Strict C]
variable {F : StrictPseudofunctor C Cat.{v₁, u₁}}
variable {G : StrictPseudofunctor C Cat.{max v w v₁, max u v u₁}}

private def laxUnitMap {A : C} {x y : F.obj A} (u : x ⟶ y) :
    (⟨A, 𝟙 A, x⟩ : LaxLiftObj F A) ⟶ ⟨A, 𝟙 A, y⟩ :=
  LaxLiftHom.mk ⟨𝟙 A, eqToHom (Strict.id_comp (𝟙 A)), u ≫ eqToHom (strict_map_id_obj F A y).symm⟩
private def laxUnitCell {A B : C} (f : A ⟶ B) (x : F.obj A) :
    (⟨B, 𝟙 B, (F.map f).toFunctor.obj x⟩ : LaxLiftObj F B) ⟶ ⟨A, 𝟙 A ≫ f, x⟩ :=
  LaxLiftHom.mk ⟨f, eqToHom ((Strict.comp_id f).trans (Strict.id_comp f).symm), 𝟙 _⟩
private lemma laxUnitMap_id {A : C} (x : F.obj A) :
    laxUnitMap (F := F) (𝟙 x) = 𝟙 (⟨A, 𝟙 A, x⟩ : LaxLiftObj F A) :=
  congrArg LaxLiftHom.mk (LaxLiftPreHom.ext_mk_rfl rfl (Category.id_comp _))
private lemma laxUnitMap_comp {A : C} {x y z : F.obj A} (u : x ⟶ y) (v : y ⟶ z) :
    laxUnitMap (F := F) (u ≫ v) = laxUnitMap u ≫ laxUnitMap v := by
  dsimp only [laxUnitMap]; rw [laxLiftHom_comp_mk, LaxLiftPreHom.comp_mk]
  exact congrArg LaxLiftHom.mk <| LaxLiftPreHom.ext_mk' (Strict.id_comp (𝟙 A)).symm
    (by simp only [whiskerLeft_eqToHom, eqToHom_trans])
    (by simp only [strict_map_id_map, Category.assoc, eqToHom_trans_assoc, eqToHom_trans,
      eqToHom_refl, Category.id_comp])
private lemma laxUnitCell_nat {A B : C} (f : A ⟶ B) {x y : F.obj A} (u : x ⟶ y) :
    laxUnitMap (F := F) ((F.map f).toFunctor.map u) ≫ laxUnitCell f y =
      laxUnitCell f x ≫ laxLiftMapHom f (laxUnitMap u) := by
  dsimp only [laxUnitMap, laxUnitCell]; rw [laxLiftMapHom_mk]
  rw [laxLiftHom_comp_mk, laxLiftHom_comp_mk, LaxLiftPreHom.comp_mk, LaxLiftPreHom.comp_mk]
  exact congrArg LaxLiftHom.mk <|
    LaxLiftPreHom.ext_mk' ((Strict.comp_id f).trans (Strict.id_comp f).symm)
      (by simp only [whiskerLeft_eqToHom, eqToHom_whiskerRight, eqToHom_trans])
      (by simp only [CategoryTheory.Functor.map_comp, eqToHom_map, strict_map_id_map,
        Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp])
private lemma laxUnitCell_id (A : C) (x : F.obj A) :
    laxUnitCell (F := F) (𝟙 A) x = (eqToHom (LaxLiftObj.ext rfl
      (heq_of_eq (Strict.id_comp (𝟙 A)).symm) (heq_of_eq (strict_map_id_obj F A x))) :
      (⟨A, 𝟙 A, (F.map (𝟙 A)).toFunctor.obj x⟩ : LaxLiftObj F A) ⟶ ⟨A, 𝟙 A ≫ 𝟙 A, x⟩) := by
  rw [laxLiftObj_eqToHom_mor_elem (Strict.id_comp (𝟙 A)).symm (strict_map_id_obj F A x)]
  exact congrArg LaxLiftHom.mk (LaxLiftPreHom.ext_mk_rfl rfl (by simp))
private lemma laxUnitCell_comp {A B D : C} (f : A ⟶ B) (g : B ⟶ D) (x : F.obj A) :
    (eqToHom (LaxLiftObj.ext rfl HEq.rfl (heq_of_eq (strict_map_comp_obj F f g x))) :
        (⟨D, 𝟙 D, (F.map (f ≫ g)).toFunctor.obj x⟩ : LaxLiftObj F D) ⟶
          ⟨D, 𝟙 D, (F.map g).toFunctor.obj ((F.map f).toFunctor.obj x)⟩) ≫
      laxUnitCell g ((F.map f).toFunctor.obj x) ≫ laxLiftMapHom g (laxUnitCell f x) ≫
      eqToHom (laxMorEq (Strict.assoc (𝟙 A) f g)) = laxUnitCell (f ≫ g) x := by
  rw [laxLiftObj_eqToHom_elem (strict_map_comp_obj F f g x),
    laxLiftObj_eqToHom_mor (Strict.assoc (𝟙 A) f g)]
  dsimp only [laxUnitCell]; rw [laxLiftMapHom_mk]
  simp only [laxLiftHom_comp_mk, LaxLiftPreHom.comp_mk]
  exact congrArg LaxLiftHom.mk <| LaxLiftPreHom.ext_mk' (by simp)
    (by simp only [whiskerLeft_eqToHom, eqToHom_whiskerRight, eqToHom_trans])
    (by simp only [eqToHom_map, strict_map_id_map, eqToHom_trans, Category.id_comp])
private lemma laxUnitCell_map₂ {A B : C} {f g : A ⟶ B} (γ : f ⟶ g) (x : F.obj A) :
    laxUnitCell f x ≫ laxLiftMap₂App γ ⟨A, 𝟙 A, x⟩ =
      laxUnitMap ((F.map₂ γ).toNatTrans.app x) ≫ laxUnitCell g x := by
  have h₁ : laxUnitCell f x ≫ laxLiftMap₂App γ ⟨A, 𝟙 A, x⟩ =
      LaxLiftHom.mk (x₁ := ⟨B, 𝟙 B, (F.map f).toFunctor.obj x⟩) (x₂ := ⟨A, 𝟙 A ≫ g, x⟩)
        ⟨f, (γ ▷ 𝟙 B) ≫ eqToHom ((Strict.comp_id g).trans (Strict.id_comp g).symm), 𝟙 _⟩ := by
    rw [laxLiftMap₂App_eq]; dsimp only [laxUnitCell]
    rw [laxLiftHom_comp_mk, LaxLiftPreHom.comp_mk]
    exact congrArg LaxLiftHom.mk <| LaxLiftPreHom.ext_mk' (Strict.id_comp f)
      (by simp only [strict_whiskerLeft_id, strict_whiskerRight_id, Category.assoc,
        eqToHom_trans_assoc, eqToHom_trans])
      (by simp only [Category.id_comp, eqToHom_map, eqToHom_trans])
  have h₂ : laxUnitMap ((F.map₂ γ).toNatTrans.app x) ≫ laxUnitCell g x =
      LaxLiftHom.mk (x₁ := ⟨B, 𝟙 B, (F.map f).toFunctor.obj x⟩) (x₂ := ⟨A, 𝟙 A ≫ g, x⟩)
        ⟨g, eqToHom ((Strict.comp_id g).trans (Strict.id_comp g).symm),
          𝟙 ((F.map f).toFunctor.obj x) ≫ (F.map₂ γ).toNatTrans.app x⟩ := by
    dsimp only [laxUnitMap, laxUnitCell]; rw [laxLiftHom_comp_mk, LaxLiftPreHom.comp_mk]
    exact congrArg LaxLiftHom.mk <| LaxLiftPreHom.ext_mk' (Strict.comp_id g)
      (by simp only [whiskerLeft_eqToHom, eqToHom_trans])
      (by simp only [CategoryTheory.Functor.map_id, Category.assoc, eqToHom_trans,
        Category.id_comp])
  rw [h₁, h₂]
  exact laxLiftHom_sound (LaxLiftRel.mk (x₁ := ⟨B, 𝟙 B, (F.map f).toFunctor.obj x⟩)
    (x₂ := ⟨A, 𝟙 A ≫ g, x⟩) γ _ _)
private lemma laxLiftHom_factor {A : C} {x₁ x₂ : LaxLiftObj F A} (φ : LaxLiftPreHom x₁ x₂) :
    eqToHom (laxMorEq (Strict.id_comp x₁.mor).symm) ≫
      laxLiftMapHom x₁.mor (laxUnitMap φ.hom) ≫ laxLiftMapHom x₁.mor (laxUnitCell φ.s x₂.elem) ≫
      eqToHom (laxMorEq (Strict.assoc (𝟙 x₂.base) φ.s x₁.mor)) ≫
      laxLiftMap₂App φ.cell ⟨x₂.base, 𝟙 x₂.base, x₂.elem⟩ ≫
      eqToHom (laxMorEq (Strict.id_comp x₂.mor)) = LaxLiftHom.mk φ := by
  rcases x₁ with ⟨B₁, g₁, y₁⟩; rcases x₂ with ⟨B₂, g₂, y₂⟩; rcases φ with ⟨s, α, u⟩
  dsimp only at s α u
  rw [laxLiftObj_eqToHom_mor (Strict.id_comp g₁).symm,
    laxLiftObj_eqToHom_mor (Strict.assoc (𝟙 B₂) s g₁), laxLiftObj_eqToHom_mor (Strict.id_comp g₂),
    laxLiftMap₂App_eq]
  dsimp only [laxUnitMap, laxUnitCell]; rw [laxLiftMapHom_mk, laxLiftMapHom_mk]
  simp only [laxLiftHom_comp_mk, LaxLiftPreHom.comp_mk]
  exact congrArg LaxLiftHom.mk <| LaxLiftPreHom.ext_mk' (by simp)
    (by simp only [whiskerLeft_comp, whiskerLeft_id, strict_whiskerLeft_id, whiskerLeft_eqToHom,
      eqToHom_whiskerRight, Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id])
    (by simp only [eqToHom_map, strict_map_id_map, Category.assoc, eqToHom_trans_assoc,
      eqToHom_trans, eqToHom_refl, Category.id_comp])

private def laxApp (τ : StrictTrans (laxLiftFunctor F) G) (A : C) : LaxLiftObj F A ⥤ G.obj A :=
  (τ.app A).toFunctor
private lemma laxApp_nat_obj (τ : StrictTrans (laxLiftFunctor F) G) {A B : C} (f : A ⟶ B)
    (x : LaxLiftObj F A) : (G.map f).toFunctor.obj ((laxApp τ A).obj x) =
      (laxApp τ B).obj ⟨x.base, x.mor ≫ f, x.elem⟩ := τ.naturality_obj f x
private lemma laxApp_nat_map (τ : StrictTrans (laxLiftFunctor F) G) {A B : C} (f : A ⟶ B)
    {x y : LaxLiftObj F A} (u : x ⟶ y) : (G.map f).toFunctor.map ((laxApp τ A).map u) =
      eqToHom (laxApp_nat_obj τ f x) ≫ (laxApp τ B).map (laxLiftMapHom f u) ≫
        eqToHom (laxApp_nat_obj τ f y).symm := strictTrans_nat_map τ f u
private lemma laxApp_nat₂ (τ : StrictTrans (laxLiftFunctor F) G) {A B : C} {f g : A ⟶ B}
    (α : f ⟶ g) (x : LaxLiftObj F A) : (G.map₂ α).toNatTrans.app ((laxApp τ A).obj x) =
      eqToHom (laxApp_nat_obj τ f x) ≫ (laxApp τ B).map (laxLiftMap₂App α x) ≫
        eqToHom (laxApp_nat_obj τ g x).symm := strictTrans_nat₂_app τ α x

/-- Forward map `[F^#, G]_s → [F, G]_l`: restrict `τ : F^# → G` along `x ↦ (1_A, x)`. -/
def laxLiftStrictToLax (τ : StrictTrans (laxLiftFunctor F) G) : LaxCatTrans F G where
  app A :=
    { obj := fun x ↦ (laxApp τ A).obj ⟨A, 𝟙 A, x⟩
      map := fun u ↦ (laxApp τ A).map (laxUnitMap u)
      map_id := fun x ↦ by rw [laxUnitMap_id, (laxApp τ A).map_id]
      map_comp := fun u v ↦ by rw [laxUnitMap_comp, (laxApp τ A).map_comp] }
  cell {A B} f :=
    { app := fun x ↦ (laxApp τ B).map (laxUnitCell f x) ≫
        eqToHom (laxApp_nat_obj τ f ⟨A, 𝟙 A, x⟩).symm
      naturality := fun {x y} u ↦ by
        dsimp only [CategoryTheory.Functor.comp_map]; rw [laxApp_nat_map τ f, Category.assoc]
        simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        rw [← Category.assoc, ← (laxApp τ B).map_comp,
          ← Category.assoc _ ((laxApp τ B).map _), ← (laxApp τ B).map_comp, laxUnitCell_nat] }
  cell_id A x := by dsimp only; rw [laxUnitCell_id, eqToHom_map]; simp only [eqToHom_trans]
  cell_comp {A B D} f g x := by
    dsimp only; rw [CategoryTheory.Functor.map_comp, laxApp_nat_map τ g, eqToHom_map]
    have h := congrArg (fun k ↦ (laxApp τ D).map k ≫
      eqToHom (laxApp_nat_obj τ (f ≫ g) ⟨A, 𝟙 A, x⟩).symm) (laxUnitCell_comp f g x).symm
    simpa only [(laxApp τ D).map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc,
      eqToHom_trans, eqToHom_refl, Category.id_comp] using h
  cell_map₂ {A B} {f g} γ x := by
    dsimp only; rw [laxApp_nat₂ τ γ ⟨A, 𝟙 A, x⟩, Category.assoc]
    simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc, ← (laxApp τ B).map_comp,
      ← Category.assoc _ ((laxApp τ B).map _), ← (laxApp τ B).map_comp, laxUnitCell_map₂]

private def laxMapExpr {G' : StrictPseudofunctor C Cat.{v₂, u₂}} (l : LaxCatTrans F G') {A : C}
    {x₁ x₂ : LaxLiftObj F A} (φ : LaxLiftPreHom x₁ x₂) :
    (G'.map x₁.mor).toFunctor.obj ((l.app x₁.base).obj x₁.elem) ⟶
      (G'.map x₂.mor).toFunctor.obj ((l.app x₂.base).obj x₂.elem) :=
  (G'.map x₁.mor).toFunctor.map ((l.app x₁.base).map φ.hom) ≫
    (G'.map x₁.mor).toFunctor.map ((l.cell φ.s).app x₂.elem) ≫
    eqToHom (strict_map_comp_obj G' φ.s x₁.mor ((l.app x₂.base).obj x₂.elem)).symm ≫
    (G'.map₂ φ.cell).toNatTrans.app ((l.app x₂.base).obj x₂.elem)

/-- Component functor `F^# A ⥤ G A` induced by `l : LaxCatTrans F G`, sending `(g, y)` to
`(G g) (l_B y)`. -/
def laxLiftLaxToStrictApp {G' : StrictPseudofunctor C Cat.{v₂, u₂}} (l : LaxCatTrans F G')
    (A : C) : LaxLiftObj F A ⥤ G'.obj A where
  obj x := (G'.map x.mor).toFunctor.obj ((l.app x.base).obj x.elem)
  map h := LaxLiftHom.lift (laxMapExpr l) (fun {φ₁ φ₂} hr ↦ by
    cases hr with | mk γ α u =>
      dsimp only [laxMapExpr]
      rw [G'.map₂_comp, Cat.Hom₂.comp_app, strict_map₂_whisker_right_app,
        CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      congr 1; rw [← Category.assoc ((G'.map _).toFunctor.map ((l.cell _).app _)),
        ← CategoryTheory.Functor.map_comp, l.cell_map₂ γ, CategoryTheory.Functor.map_comp,
        Category.assoc]) h
  map_id x := by
    rw [laxLiftHom_id_eq, LaxLiftHom.lift_mk]
    have hid : LaxLiftPreHom.id x = ⟨𝟙 x.base, eqToHom (Strict.id_comp x.mor),
        eqToHom (strict_map_id_obj F x.base x.elem).symm⟩ := LaxLiftPreHom.id_mk
    rw [hid]; dsimp only [laxMapExpr]; rw [l.cell_id, strict_map₂_eqToHom_app]; simp [eqToHom_map]
  map_comp {x₁ x₂ x₃} h₁ h₂ := by
    induction h₁ using LaxLiftHom.ind with | mk φ =>
    induction h₂ using LaxLiftHom.ind with | mk ψ =>
    have hcomp : LaxLiftPreHom.comp φ ψ = ⟨ψ.s ≫ φ.s, eqToHom (Strict.assoc ψ.s φ.s x₁.mor) ≫
        (ψ.s ◁ φ.cell) ≫ ψ.cell, φ.hom ≫ (F.map φ.s).toFunctor.map ψ.hom ≫
        eqToHom (strict_map_comp_obj F ψ.s φ.s x₃.elem).symm⟩ := LaxLiftPreHom.comp_mk
    dsimp only [laxLiftHom_comp_mk, LaxLiftHom.lift_mk]; rw [hcomp]; dsimp only [laxMapExpr]
    rw [l.cell_comp ψ.s φ.s x₃.elem]
    simp only [G'.map₂_comp, Cat.Hom₂.comp_app, strict_map₂_eqToHom_app,
      strict_map₂_whisker_left_app, CategoryTheory.Functor.map_comp, eqToHom_map,
      Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    congr 1
    have hnat₁ := (l.cell φ.s).naturality ψ.hom
    dsimp only [CategoryTheory.Functor.comp_map] at hnat₁
    have hnat₂ := (G'.map₂ φ.cell).toNatTrans.naturality
      ((l.app x₂.base).map ψ.hom ≫ (l.cell ψ.s).app x₃.elem)
    dsimp only [CategoryTheory.Functor.comp_obj] at hnat₂; rw [strict_map_comp_map] at hnat₂
    have hnat₂' := congrArg
      (eqToHom (strict_map_comp_obj G' φ.s x₁.mor ((l.app x₂.base).obj x₂.elem)).symm ≫ ·) hnat₂
    simp only [CategoryTheory.Functor.map_comp, Category.assoc, eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp] at hnat₂'
    rw [← Category.assoc ((G'.map x₁.mor).toFunctor.map ((l.app x₁.base).map _)),
      ← CategoryTheory.Functor.map_comp, hnat₁, CategoryTheory.Functor.map_comp, Category.assoc]
    congr 1; simpa only [Category.assoc] using
      congrArg (· ≫ eqToHom _ ≫ (G'.map₂ ψ.cell).toNatTrans.app _) hnat₂'

/-- Backward map `[F, G]_l → [F^#, G]_s`: extend `l : F → G` to a strict transformation
`F^# → G`. -/
def laxLiftLaxToStrict (l : LaxCatTrans F G) : StrictTrans (laxLiftFunctor F) G where
  app A := (laxLiftLaxToStrictApp l A).toCatHom
  naturality {A B} f := by
    apply Cat.ext; refine CategoryTheory.Functor.ext
      (fun (x : LaxLiftObj F A) ↦ (strict_map_comp_obj G x.mor f ((l.app x.base).obj x.elem)).symm)
      ?_
    intro (x₁ : LaxLiftObj F A) (x₂ : LaxLiftObj F A) h; induction h using LaxLiftHom.ind with
    | mk φ =>
      change (G.map f).toFunctor.map (laxMapExpr l φ) =
        eqToHom (strict_map_comp_obj G x₁.mor f ((l.app x₁.base).obj x₁.elem)).symm ≫
        laxMapExpr l (x₁ := ⟨x₁.base, x₁.mor ≫ f, x₁.elem⟩) (x₂ := ⟨x₂.base, x₂.mor ≫ f, x₂.elem⟩)
          ⟨φ.s, eqToHom (Strict.assoc φ.s x₁.mor f).symm ≫ (φ.cell ▷ f), φ.hom⟩ ≫
        eqToHom (strict_map_comp_obj G x₂.mor f ((l.app x₂.base).obj x₂.elem))
      dsimp only [laxMapExpr]
      simp only [CategoryTheory.Functor.map_comp, strict_map_comp_map, G.map₂_comp,
        Cat.Hom₂.comp_app, strict_map₂_eqToHom_app, strict_map₂_whisker_right_app, eqToHom_map,
        Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
        Category.comp_id]
  naturality₂ {A B} {f g} θ := by
    apply Cat.Hom₂.ext; ext x; simp only [Cat.Hom₂.comp_app, Cat.eqToHom_app]
    change (G.map₂ θ).toNatTrans.app ((G.map x.mor).toFunctor.obj ((l.app x.base).obj x.elem)) =
      eqToHom (strict_map_comp_obj G x.mor f ((l.app x.base).obj x.elem)).symm ≫
      laxMapExpr l (x₁ := ⟨x.base, x.mor ≫ f, x.elem⟩) (x₂ := ⟨x.base, x.mor ≫ g, x.elem⟩)
        ⟨𝟙 x.base, eqToHom (Strict.id_comp (x.mor ≫ f)) ≫ (x.mor ◁ θ),
          eqToHom (strict_map_id_obj F x.base x.elem).symm⟩ ≫
      eqToHom (strict_map_comp_obj G x.mor g ((l.app x.base).obj x.elem))
    dsimp only [laxMapExpr]; rw [l.cell_id]
    simp only [G.map₂_comp, Cat.Hom₂.comp_app, strict_map₂_eqToHom_app,
      strict_map₂_whisker_left_app, eqToHom_map, Category.assoc, eqToHom_trans_assoc,
      eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- For strict 2-functors `F, G : C → Cat`, strict transformations `F^# → G` correspond
bijectively to lax transformations `F → G`. -/
def laxLiftStrictEquiv (F : StrictPseudofunctor C Cat.{v₁, u₁})
    (G : StrictPseudofunctor C Cat.{max v w v₁, max u v u₁}) :
    StrictTrans (laxLiftFunctor F) G ≃ LaxCatTrans F G where
  toFun := laxLiftStrictToLax
  invFun := laxLiftLaxToStrict
  left_inv τ := by
    refine StrictTrans.ext fun A ↦ ?_; apply Cat.ext
    have hobj : ∀ x : LaxLiftObj F A,
        (G.map x.mor).toFunctor.obj ((laxApp τ x.base).obj ⟨x.base, 𝟙 x.base, x.elem⟩) =
          (laxApp τ A).obj x := fun x ↦
      (laxApp_nat_obj τ x.mor ⟨x.base, 𝟙 x.base, x.elem⟩).trans <|
        congrArg (laxApp τ A).obj (laxMorEq (Strict.id_comp x.mor))
    refine CategoryTheory.Functor.ext hobj ?_
    intro (x₁ : LaxLiftObj F A) (x₂ : LaxLiftObj F A) h
    induction h using LaxLiftHom.ind with | mk φ =>
    change (G.map x₁.mor).toFunctor.map ((laxApp τ x₁.base).map (laxUnitMap φ.hom)) ≫
        (G.map x₁.mor).toFunctor.map ((laxApp τ x₁.base).map (laxUnitCell φ.s x₂.elem) ≫
          eqToHom (laxApp_nat_obj τ φ.s ⟨x₂.base, 𝟙 x₂.base, x₂.elem⟩).symm) ≫
        eqToHom (strict_map_comp_obj G φ.s x₁.mor
          ((laxApp τ x₂.base).obj ⟨x₂.base, 𝟙 x₂.base, x₂.elem⟩)).symm ≫
        (G.map₂ φ.cell).toNatTrans.app ((laxApp τ x₂.base).obj ⟨x₂.base, 𝟙 x₂.base, x₂.elem⟩) =
      eqToHom (hobj x₁) ≫ (laxApp τ A).map (LaxLiftHom.mk φ) ≫ eqToHom (hobj x₂).symm
    rw [CategoryTheory.Functor.map_comp, laxApp_nat_map τ x₁.mor, laxApp_nat_map τ x₁.mor,
      laxApp_nat₂ τ φ.cell, eqToHom_map]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← laxLiftHom_factor φ]
    simp only [(laxApp τ A).map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc,
      eqToHom_trans]
  right_inv l := by
    refine LaxCatTrans.ext (fun A ↦ ?_) (fun {A B} f x ↦ ?_)
    · refine CategoryTheory.Functor.ext (fun x ↦ strict_map_id_obj G A ((l.app A).obj x)) ?_
      intro x y u
      change laxMapExpr l (x₁ := ⟨A, 𝟙 A, x⟩) (x₂ := ⟨A, 𝟙 A, y⟩)
          ⟨𝟙 A, eqToHom (Strict.id_comp (𝟙 A)), u ≫ eqToHom (strict_map_id_obj F A y).symm⟩ =
        eqToHom (strict_map_id_obj G A ((l.app A).obj x)) ≫ (l.app A).map u ≫
          eqToHom (strict_map_id_obj G A ((l.app A).obj y)).symm
      dsimp only [laxMapExpr]; rw [l.cell_id, strict_map₂_eqToHom_app,
        CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
      simp [eqToHom_map, strict_map_id_map]
    · change laxMapExpr l (x₁ := ⟨B, 𝟙 B, (F.map f).toFunctor.obj x⟩) (x₂ := ⟨A, 𝟙 A ≫ f, x⟩)
            ⟨f, eqToHom ((Strict.comp_id f).trans (Strict.id_comp f).symm), 𝟙 _⟩ ≫
          eqToHom (strict_map_comp_obj G (𝟙 A) f ((l.app A).obj x)) =
        eqToHom (strict_map_id_obj G B ((l.app B).obj ((F.map f).toFunctor.obj x))) ≫
          (l.cell f).app x ≫
          eqToHom (congrArg (G.map f).toFunctor.obj (strict_map_id_obj G A ((l.app A).obj x)).symm)
      dsimp only [laxMapExpr]; rw [strict_map₂_eqToHom_app]
      simp only [CategoryTheory.Functor.map_id, Category.id_comp, strict_map_id_map,
        Category.assoc, eqToHom_trans, eqToHom_refl]

/-- The free lax strictification unit `F → F^#`, sending `x` to `(1_A, x)`. -/
def laxLiftUnit (F : StrictPseudofunctor C Cat.{v₁, u₁}) : LaxCatTrans F (laxLiftFunctor F) :=
  laxLiftStrictToLax (strictTransId (laxLiftFunctor F))
@[simp] lemma laxLiftUnit_app_obj (F : StrictPseudofunctor C Cat.{v₁, u₁}) (A : C) (x : F.obj A) :
    ((laxLiftUnit F).app A).obj x = ⟨A, 𝟙 A, x⟩ := by rfl

private lemma laxStrictPoset_eval {G : StrictPosetFunctor.{w, v, u, u₂} C}
    (τ : StrictPosetTrans (laxLiftFunctor F) G) (A : C) (x : LaxLiftObj F A) :
    G.map x.mor ((τ.app x.base).obj ⟨x.base, 𝟙 x.base, x.elem⟩) = (τ.app A).obj x := by
  rw [τ.strict x.mor ⟨x.base, 𝟙 x.base, x.elem⟩]
  exact congrArg (τ.app A).obj (laxMorEq (Strict.id_comp x.mor))

/-- Poset-valued free lax strictification order isomorphism `[F^#, G]_s ≃o [F, G]_l`. -/
def laxLiftStrictOrderIso (F : StrictPseudofunctor C Cat.{v₁, u₁})
    (G : StrictPosetFunctor.{w, v, u, u₂} C) :
    StrictPosetTrans (laxLiftFunctor F) G ≃o LaxSigmaTrans F G (MorphismSet.empty C) where
  toFun τ :=
    { app := fun A ↦
        { obj := fun x ↦ (τ.app A).obj ⟨A, 𝟙 A, x⟩
          map := fun u ↦ (τ.app A).map (laxUnitMap u)
          map_id := fun _ ↦ Subsingleton.elim _ _
          map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
      strict_mem := False.elim
      lax := fun f x ↦ by
        simpa [τ.strict f ⟨_, 𝟙 _, x⟩] using leOfHom ((τ.app _).map (laxUnitCell f x)) }
  invFun l :=
    { app := fun A ↦
        { obj := fun x ↦ G.map x.mor ((l.app x.base).obj x.elem)
          map := fun {x₁ x₂} h ↦ homOfLE <| LaxLiftHom.lift (fun φ ↦
              ((G.map_comp_apply φ.s x₁.mor _).symm ▸ G.map_mono x₁.mor
                ((leOfHom ((l.app x₁.base).map φ.hom)).trans (l.lax φ.s x₂.elem))).trans
                (G.map₂_apply φ.cell _)) (fun _ ↦ Subsingleton.elim _ _) h
          map_id := fun _ ↦ Subsingleton.elim _ _
          map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
      strict := fun f x ↦ (G.map_comp_apply x.mor f ((l.app x.base).obj x.elem)).symm }
  left_inv τ := StrictPosetTrans.ext fun A x ↦ laxStrictPoset_eval τ A x
  right_inv l := LaxSigmaTrans.ext fun A x ↦ G.map_id_apply A ((l.app A).obj x)
  map_rel_iff' {τ₁ τ₂} := ⟨fun h A x ↦ by
    rw [← laxStrictPoset_eval τ₁ A x, ← laxStrictPoset_eval τ₂ A x]
    exact G.map_mono x.mor (h x.base x.elem), fun h A x ↦ h A ⟨A, 𝟙 A, x⟩⟩
@[simp] lemma laxLiftStrictOrderIso_apply_app_obj (F : StrictPseudofunctor C Cat.{v₁, u₁})
    (G : StrictPosetFunctor.{w, v, u, u₂} C) (τ : StrictPosetTrans (laxLiftFunctor F) G)
    (A : C) (x : F.obj A) :
    ((laxLiftStrictOrderIso F G τ).app A).obj x = (τ.app A).obj ⟨A, 𝟙 A, x⟩ := by rfl
@[simp] lemma laxLiftStrictOrderIso_symm_apply_app_obj (F : StrictPseudofunctor C Cat.{v₁, u₁})
    (G : StrictPosetFunctor.{w, v, u, u₂} C) (l : LaxSigmaTrans F G (MorphismSet.empty C))
    (A : C) (x : LaxLiftObj F A) :
    (((laxLiftStrictOrderIso F G).symm l).app A).obj x =
      G.map x.mor ((l.app x.base).obj x.elem) := by rfl
end Prop43

/-! ## Section 4: Proposition 4.5 (`F ↦ F_#` Left Adjoint to `[C, Cat]_s → [C, Cat]_c`) -/

section Prop45

variable {C : Type u} [Bicategory.{w, v} C] [Bicategory.Strict C]
variable {F : StrictPseudofunctor C Cat.{v₁, u₁}}
variable {G : StrictPseudofunctor C Cat.{max v w v₁, max u v u₁}}

private def colaxUnitMap {A : C} {x y : F.obj A} (u : x ⟶ y) :
    (⟨A, 𝟙 A, x⟩ : ColaxLiftObj F A) ⟶ ⟨A, 𝟙 A, y⟩ :=
  ColaxLiftHom.mk ⟨𝟙 A, eqToHom (Strict.id_comp (𝟙 A)).symm, eqToHom (strict_map_id_obj F A x) ≫ u⟩
private def colaxUnitCell {A B : C} (f : A ⟶ B) (x : F.obj A) :
    (⟨A, 𝟙 A ≫ f, x⟩ : ColaxLiftObj F B) ⟶ ⟨B, 𝟙 B, (F.map f).toFunctor.obj x⟩ :=
  ColaxLiftHom.mk ⟨f, eqToHom ((Strict.id_comp f).trans (Strict.comp_id f).symm), 𝟙 _⟩
private lemma colaxUnitMap_id {A : C} (x : F.obj A) :
    colaxUnitMap (F := F) (𝟙 x) = 𝟙 (⟨A, 𝟙 A, x⟩ : ColaxLiftObj F A) :=
  congrArg ColaxLiftHom.mk (ColaxLiftPreHom.ext_mk_rfl rfl (Category.comp_id _))
private lemma colaxUnitMap_comp {A : C} {x y z : F.obj A} (u : x ⟶ y) (v : y ⟶ z) :
    colaxUnitMap (F := F) (u ≫ v) = colaxUnitMap u ≫ colaxUnitMap v := by
  dsimp only [colaxUnitMap]; rw [colaxLiftHom_comp_mk, ColaxLiftPreHom.comp_mk]
  exact congrArg ColaxLiftHom.mk <| ColaxLiftPreHom.ext_mk' (Strict.id_comp (𝟙 A)).symm
    (by simp only [whiskerLeft_eqToHom, eqToHom_trans])
    (by simp only [strict_map_id_map, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp])
private lemma colaxUnitCell_nat {A B : C} (f : A ⟶ B) {x y : F.obj A} (u : x ⟶ y) :
    colaxLiftMapHom f (colaxUnitMap u) ≫ colaxUnitCell f y =
      colaxUnitCell f x ≫ colaxUnitMap ((F.map f).toFunctor.map u) := by
  dsimp only [colaxUnitMap, colaxUnitCell]; rw [colaxLiftMapHom_mk]
  rw [colaxLiftHom_comp_mk, colaxLiftHom_comp_mk, ColaxLiftPreHom.comp_mk, ColaxLiftPreHom.comp_mk]
  exact congrArg ColaxLiftHom.mk <|
    ColaxLiftPreHom.ext_mk' ((Strict.id_comp f).trans (Strict.comp_id f).symm)
      (by simp only [whiskerLeft_eqToHom, eqToHom_whiskerRight, eqToHom_trans])
      (by simp only [CategoryTheory.Functor.map_comp, eqToHom_map, strict_map_id_map,
        eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id])
private lemma colaxUnitCell_id (A : C) (x : F.obj A) :
    colaxUnitCell (F := F) (𝟙 A) x = (eqToHom (ColaxLiftObj.ext rfl
      (heq_of_eq (Strict.id_comp (𝟙 A))) (heq_of_eq (strict_map_id_obj F A x).symm)) :
      (⟨A, 𝟙 A ≫ 𝟙 A, x⟩ : ColaxLiftObj F A) ⟶ ⟨A, 𝟙 A, (F.map (𝟙 A)).toFunctor.obj x⟩) := by
  rw [colaxLiftObj_eqToHom_mor_elem (Strict.id_comp (𝟙 A)) (strict_map_id_obj F A x).symm]
  exact congrArg ColaxLiftHom.mk (ColaxLiftPreHom.ext_mk_rfl rfl (by simp))
private lemma colaxUnitCell_comp {A B D : C} (f : A ⟶ B) (g : B ⟶ D) (x : F.obj A) :
    eqToHom (colaxMorEq (Strict.assoc (𝟙 A) f g).symm) ≫
      colaxLiftMapHom g (colaxUnitCell f x) ≫ colaxUnitCell g ((F.map f).toFunctor.obj x) ≫
      (eqToHom (ColaxLiftObj.ext rfl HEq.rfl (heq_of_eq (strict_map_comp_obj F f g x).symm)) :
        (⟨D, 𝟙 D, (F.map g).toFunctor.obj ((F.map f).toFunctor.obj x)⟩ : ColaxLiftObj F D) ⟶
          ⟨D, 𝟙 D, (F.map (f ≫ g)).toFunctor.obj x⟩) = colaxUnitCell (f ≫ g) x := by
  rw [colaxLiftObj_eqToHom_mor (Strict.assoc (𝟙 A) f g).symm,
    colaxLiftObj_eqToHom_elem (strict_map_comp_obj F f g x).symm]
  dsimp only [colaxUnitCell]; rw [colaxLiftMapHom_mk]
  simp only [colaxLiftHom_comp_mk, ColaxLiftPreHom.comp_mk]
  exact congrArg ColaxLiftHom.mk <| ColaxLiftPreHom.ext_mk' (by simp)
    (by simp only [whiskerLeft_eqToHom, eqToHom_whiskerRight, eqToHom_trans])
    (by simp only [CategoryTheory.Functor.map_id, eqToHom_map, strict_map_id_map, eqToHom_trans,
      eqToHom_refl, Category.id_comp, Category.comp_id])
private lemma colaxUnitCell_map₂ {A B : C} {f g : A ⟶ B} (γ : f ⟶ g) (x : F.obj A) :
    colaxLiftMap₂App γ ⟨A, 𝟙 A, x⟩ ≫ colaxUnitCell g x =
      colaxUnitCell f x ≫ colaxUnitMap ((F.map₂ γ).toNatTrans.app x) := by
  have h₁ : colaxLiftMap₂App γ ⟨A, 𝟙 A, x⟩ ≫ colaxUnitCell g x =
      ColaxLiftHom.mk (x₁ := ⟨A, 𝟙 A ≫ f, x⟩) (x₂ := ⟨B, 𝟙 B, (F.map g).toFunctor.obj x⟩)
        ⟨g, eqToHom ((Strict.id_comp f).trans (Strict.comp_id f).symm) ≫ (γ ▷ 𝟙 B), 𝟙 _⟩ := by
    rw [colaxLiftMap₂App_eq]; dsimp only [colaxUnitCell]
    rw [colaxLiftHom_comp_mk, ColaxLiftPreHom.comp_mk]
    exact congrArg ColaxLiftHom.mk <| ColaxLiftPreHom.ext_mk' (Strict.id_comp g)
      (by simp only [strict_whiskerLeft_id, strict_whiskerRight_id, Category.assoc,
        eqToHom_trans_assoc, eqToHom_trans])
      (by simp only [Category.comp_id, eqToHom_map, eqToHom_trans])
  have h₂ : colaxUnitCell f x ≫ colaxUnitMap ((F.map₂ γ).toNatTrans.app x) =
      ColaxLiftHom.mk (x₁ := ⟨A, 𝟙 A ≫ f, x⟩) (x₂ := ⟨B, 𝟙 B, (F.map g).toFunctor.obj x⟩)
        ⟨f, eqToHom ((Strict.id_comp f).trans (Strict.comp_id f).symm),
          (F.map₂ γ).toNatTrans.app x ≫ 𝟙 ((F.map g).toFunctor.obj x)⟩ := by
    dsimp only [colaxUnitMap, colaxUnitCell]; rw [colaxLiftHom_comp_mk, ColaxLiftPreHom.comp_mk]
    exact congrArg ColaxLiftHom.mk <| ColaxLiftPreHom.ext_mk' (Strict.comp_id f)
      (by simp only [whiskerLeft_eqToHom, eqToHom_trans])
      (by simp only [CategoryTheory.Functor.map_id, eqToHom_trans_assoc, Category.id_comp,
        Category.comp_id])
  rw [h₁, h₂]
  exact (colaxLiftHom_sound (ColaxLiftRel.mk (x₁ := ⟨A, 𝟙 A ≫ f, x⟩)
    (x₂ := ⟨B, 𝟙 B, (F.map g).toFunctor.obj x⟩) γ _ _)).symm
private lemma colaxLiftHom_factor {A : C} {x₁ x₂ : ColaxLiftObj F A} (φ : ColaxLiftPreHom x₁ x₂) :
    eqToHom (colaxMorEq (Strict.id_comp x₁.mor).symm) ≫
      colaxLiftMap₂App φ.cell ⟨x₁.base, 𝟙 x₁.base, x₁.elem⟩ ≫
      eqToHom (colaxMorEq (Strict.assoc (𝟙 x₁.base) φ.s x₂.mor).symm) ≫
      colaxLiftMapHom x₂.mor (colaxUnitCell φ.s x₁.elem) ≫
      colaxLiftMapHom x₂.mor (colaxUnitMap φ.hom) ≫
      eqToHom (colaxMorEq (Strict.id_comp x₂.mor)) = ColaxLiftHom.mk φ := by
  rcases x₁ with ⟨B₁, g₁, y₁⟩; rcases x₂ with ⟨B₂, g₂, y₂⟩; rcases φ with ⟨s, α, u⟩
  dsimp only at s α u
  rw [colaxLiftObj_eqToHom_mor (Strict.id_comp g₁).symm,
    colaxLiftObj_eqToHom_mor (Strict.assoc (𝟙 B₁) s g₂).symm,
    colaxLiftObj_eqToHom_mor (Strict.id_comp g₂), colaxLiftMap₂App_eq]
  dsimp only [colaxUnitMap, colaxUnitCell]; rw [colaxLiftMapHom_mk, colaxLiftMapHom_mk]
  simp only [colaxLiftHom_comp_mk, ColaxLiftPreHom.comp_mk]
  exact congrArg ColaxLiftHom.mk <| ColaxLiftPreHom.ext_mk' (by simp)
    (by simp only [whiskerLeft_comp, strict_whiskerLeft_id, whiskerLeft_eqToHom,
      eqToHom_whiskerRight, Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp])
    (by simp only [CategoryTheory.Functor.map_id, eqToHom_map, strict_map_id_map, Category.assoc,
      eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id])

private def colaxApp (τ : StrictTrans (colaxLiftFunctor F) G) (A : C) :
    ColaxLiftObj F A ⥤ G.obj A := (τ.app A).toFunctor
private lemma colaxApp_nat_obj (τ : StrictTrans (colaxLiftFunctor F) G) {A B : C} (f : A ⟶ B)
    (x : ColaxLiftObj F A) : (G.map f).toFunctor.obj ((colaxApp τ A).obj x) =
      (colaxApp τ B).obj ⟨x.base, x.mor ≫ f, x.elem⟩ := τ.naturality_obj f x
private lemma colaxApp_nat_map (τ : StrictTrans (colaxLiftFunctor F) G) {A B : C} (f : A ⟶ B)
    {x y : ColaxLiftObj F A} (u : x ⟶ y) : (G.map f).toFunctor.map ((colaxApp τ A).map u) =
      eqToHom (colaxApp_nat_obj τ f x) ≫ (colaxApp τ B).map (colaxLiftMapHom f u) ≫
        eqToHom (colaxApp_nat_obj τ f y).symm := strictTrans_nat_map τ f u
private lemma colaxApp_nat₂ (τ : StrictTrans (colaxLiftFunctor F) G) {A B : C} {f g : A ⟶ B}
    (α : f ⟶ g) (x : ColaxLiftObj F A) : (G.map₂ α).toNatTrans.app ((colaxApp τ A).obj x) =
      eqToHom (colaxApp_nat_obj τ f x) ≫ (colaxApp τ B).map (colaxLiftMap₂App α x) ≫
        eqToHom (colaxApp_nat_obj τ g x).symm := strictTrans_nat₂_app τ α x

/-- Forward map `[F_#, G]_s → [F, G]_c`: restrict `τ : F_# → G` along `x ↦ (1_A, x)`. -/
def colaxLiftStrictToColax (τ : StrictTrans (colaxLiftFunctor F) G) : ColaxCatTrans F G where
  app A :=
    { obj := fun x ↦ (colaxApp τ A).obj ⟨A, 𝟙 A, x⟩
      map := fun u ↦ (colaxApp τ A).map (colaxUnitMap u)
      map_id := fun x ↦ by rw [colaxUnitMap_id, (colaxApp τ A).map_id]
      map_comp := fun u v ↦ by rw [colaxUnitMap_comp, (colaxApp τ A).map_comp] }
  cell {A B} f :=
    { app := fun x ↦ eqToHom (colaxApp_nat_obj τ f ⟨A, 𝟙 A, x⟩) ≫
        (colaxApp τ B).map (colaxUnitCell f x)
      naturality := fun {x y} u ↦ by
        dsimp only [CategoryTheory.Functor.comp_map]
        rw [colaxApp_nat_map τ f, Category.assoc, Category.assoc, Category.assoc]
        simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        rw [← (colaxApp τ B).map_comp, ← (colaxApp τ B).map_comp, colaxUnitCell_nat] }
  cell_id A x := by dsimp only; rw [colaxUnitCell_id, eqToHom_map]; simp only [eqToHom_trans]
  cell_comp {A B D} f g x := by
    dsimp only; rw [CategoryTheory.Functor.map_comp, colaxApp_nat_map τ g, eqToHom_map]
    have h := congrArg (fun k ↦ eqToHom (colaxApp_nat_obj τ (f ≫ g) ⟨A, 𝟙 A, x⟩) ≫
      (colaxApp τ D).map k) (colaxUnitCell_comp f g x).symm
    simpa only [(colaxApp τ D).map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc,
      eqToHom_trans, eqToHom_refl, Category.id_comp] using h
  cell_map₂ {A B} {f g} γ x := by
    dsimp only; rw [colaxApp_nat₂ τ γ ⟨A, 𝟙 A, x⟩, Category.assoc, Category.assoc, Category.assoc]
    simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← (colaxApp τ B).map_comp, ← (colaxApp τ B).map_comp, colaxUnitCell_map₂]

private def colaxMapExpr {G' : StrictPseudofunctor C Cat.{v₂, u₂}} (σ : ColaxCatTrans F G') {A : C}
    {x₁ x₂ : ColaxLiftObj F A} (φ : ColaxLiftPreHom x₁ x₂) :
    (G'.map x₁.mor).toFunctor.obj ((σ.app x₁.base).obj x₁.elem) ⟶
      (G'.map x₂.mor).toFunctor.obj ((σ.app x₂.base).obj x₂.elem) :=
  (G'.map₂ φ.cell).toNatTrans.app ((σ.app x₁.base).obj x₁.elem) ≫
    eqToHom (strict_map_comp_obj G' φ.s x₂.mor ((σ.app x₁.base).obj x₁.elem)) ≫
    (G'.map x₂.mor).toFunctor.map ((σ.cell φ.s).app x₁.elem) ≫
    (G'.map x₂.mor).toFunctor.map ((σ.app x₂.base).map φ.hom)

/-- Component functor `F_# A ⥤ G A` induced by `σ : ColaxCatTrans F G`, sending `(g, y)` to
`(G g) (σ_B y)`. -/
@[expose] def colaxLiftColaxToStrictApp {G' : StrictPseudofunctor C Cat.{v₂, u₂}}
    (σ : ColaxCatTrans F G') (A : C) : ColaxLiftObj F A ⥤ G'.obj A where
  obj x := (G'.map x.mor).toFunctor.obj ((σ.app x.base).obj x.elem)
  map h := ColaxLiftHom.lift
    (fun φ ↦ (G'.map₂ φ.cell).toNatTrans.app ((σ.app _).obj _) ≫
      eqToHom (strict_map_comp_obj G' φ.s _ ((σ.app _).obj _)) ≫
      (G'.map _).toFunctor.map ((σ.cell φ.s).app _) ≫
      (G'.map _).toFunctor.map ((σ.app _).map φ.hom)) (fun {φ₁ φ₂} hr ↦ by
    cases hr with | mk γ α u =>
      rw [G'.map₂_comp, Cat.Hom₂.comp_app, strict_map₂_whisker_right_app,
        CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      congr 1; congr 1; rw [← Category.assoc ((G'.map _).toFunctor.map ((σ.cell _).app _)),
        ← CategoryTheory.Functor.map_comp, ← σ.cell_map₂ γ, CategoryTheory.Functor.map_comp,
        Category.assoc]) h
  map_id x := by
    rw [colaxLiftHom_id_eq, ColaxLiftHom.lift_mk]
    have hid : ColaxLiftPreHom.id x = ⟨𝟙 x.base, eqToHom (Strict.id_comp x.mor).symm,
        eqToHom (strict_map_id_obj F x.base x.elem)⟩ := ColaxLiftPreHom.id_mk
    rw [hid]; rw [σ.cell_id, strict_map₂_eqToHom_app]; simp [eqToHom_map]
  map_comp {x₁ x₂ x₃} h₁ h₂ := by
    induction h₁ using ColaxLiftHom.ind with | mk φ =>
    induction h₂ using ColaxLiftHom.ind with | mk ψ =>
    have hcomp : ColaxLiftPreHom.comp φ ψ = ⟨φ.s ≫ ψ.s, φ.cell ≫ (φ.s ◁ ψ.cell) ≫
        eqToHom (Strict.assoc φ.s ψ.s x₃.mor).symm, eqToHom (strict_map_comp_obj F φ.s ψ.s x₁.elem)
        ≫ (F.map ψ.s).toFunctor.map φ.hom ≫ ψ.hom⟩ := ColaxLiftPreHom.comp_mk
    dsimp only [colaxLiftHom_comp_mk, ColaxLiftHom.lift_mk]; rw [hcomp]
    rw [σ.cell_comp φ.s ψ.s x₁.elem]
    simp only [G'.map₂_comp, Cat.Hom₂.comp_app, strict_map₂_eqToHom_app,
      strict_map₂_whisker_left_app, CategoryTheory.Functor.map_comp, eqToHom_map,
      Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    congr 1; congr 1
    have hnat₁ := (σ.cell ψ.s).naturality φ.hom
    dsimp only [CategoryTheory.Functor.comp_map] at hnat₁
    have hnat₂ := (G'.map₂ ψ.cell).toNatTrans.naturality
      ((σ.cell φ.s).app x₁.elem ≫ (σ.app x₂.base).map φ.hom)
    dsimp only [CategoryTheory.Functor.comp_obj] at hnat₂; rw [strict_map_comp_map] at hnat₂
    have hnat₂' := congrArg
      (· ≫ eqToHom (strict_map_comp_obj G' ψ.s x₃.mor ((σ.app x₂.base).obj x₂.elem))) hnat₂
    simp only [CategoryTheory.Functor.map_comp, Category.assoc, eqToHom_trans, eqToHom_refl,
      Category.comp_id] at hnat₂'
    have hmid : (G'.map x₃.mor).toFunctor.map ((σ.cell ψ.s).app ((F.map φ.s).toFunctor.obj x₁.elem))
          ≫ (G'.map x₃.mor).toFunctor.map ((σ.app x₃.base).map ((F.map ψ.s).toFunctor.map φ.hom)) =
        (G'.map x₃.mor).toFunctor.map ((G'.map ψ.s).toFunctor.map ((σ.app x₂.base).map φ.hom)) ≫
          (G'.map x₃.mor).toFunctor.map ((σ.cell ψ.s).app x₂.elem) := by
      rw [← CategoryTheory.Functor.map_comp, ← hnat₁, CategoryTheory.Functor.map_comp]
    rw [← Category.assoc ((G'.map x₃.mor).toFunctor.map ((σ.cell ψ.s).app _)), hmid]
    simp only [← Category.assoc] at hnat₂' ⊢; rw [← hnat₂']

/-- Backward map `[F, G]_c → [F_#, G]_s`: extend `σ : F → G` to a strict transformation
`F_# → G`. -/
def colaxLiftColaxToStrict (σ : ColaxCatTrans F G) : StrictTrans (colaxLiftFunctor F) G where
  app A := (colaxLiftColaxToStrictApp σ A).toCatHom
  naturality {A B} f := by
    apply Cat.ext; refine CategoryTheory.Functor.ext
      (fun (x : ColaxLiftObj F A) ↦
        (strict_map_comp_obj G x.mor f ((σ.app x.base).obj x.elem)).symm) ?_
    intro (x₁ : ColaxLiftObj F A) (x₂ : ColaxLiftObj F A) h; induction h using ColaxLiftHom.ind with
    | mk φ =>
      change (G.map f).toFunctor.map (colaxMapExpr σ φ) =
        eqToHom (strict_map_comp_obj G x₁.mor f ((σ.app x₁.base).obj x₁.elem)).symm ≫
        colaxMapExpr σ (x₁ := ⟨x₁.base, x₁.mor ≫ f, x₁.elem⟩) (x₂ := ⟨x₂.base, x₂.mor ≫ f, x₂.elem⟩)
          ⟨φ.s, (φ.cell ▷ f) ≫ eqToHom (Strict.assoc φ.s x₂.mor f), φ.hom⟩ ≫
        eqToHom (strict_map_comp_obj G x₂.mor f ((σ.app x₂.base).obj x₂.elem))
      dsimp only [colaxMapExpr]
      simp only [CategoryTheory.Functor.map_comp, strict_map_comp_map, G.map₂_comp,
        Cat.Hom₂.comp_app, strict_map₂_eqToHom_app, strict_map₂_whisker_right_app, eqToHom_map,
        Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
        Category.comp_id]
  naturality₂ {A B} {f g} θ := by
    apply Cat.Hom₂.ext; ext x; simp only [Cat.Hom₂.comp_app, Cat.eqToHom_app]
    change (G.map₂ θ).toNatTrans.app ((G.map x.mor).toFunctor.obj ((σ.app x.base).obj x.elem)) =
      eqToHom (strict_map_comp_obj G x.mor f ((σ.app x.base).obj x.elem)).symm ≫
      colaxMapExpr σ (x₁ := ⟨x.base, x.mor ≫ f, x.elem⟩) (x₂ := ⟨x.base, x.mor ≫ g, x.elem⟩)
        ⟨𝟙 x.base, (x.mor ◁ θ) ≫ eqToHom (Strict.id_comp (x.mor ≫ g)).symm,
          eqToHom (strict_map_id_obj F x.base x.elem)⟩ ≫
      eqToHom (strict_map_comp_obj G x.mor g ((σ.app x.base).obj x.elem))
    dsimp only [colaxMapExpr]; rw [σ.cell_id]
    simp only [G.map₂_comp, Cat.Hom₂.comp_app, strict_map₂_eqToHom_app,
      strict_map₂_whisker_left_app, eqToHom_map, Category.assoc, eqToHom_trans_assoc,
      eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- For strict 2-functors `F, G : C → Cat`, strict transformations `F_# → G` correspond
bijectively to colax transformations `F → G`. -/
def colaxLiftStrictEquiv (F : StrictPseudofunctor C Cat.{v₁, u₁})
    (G : StrictPseudofunctor C Cat.{max v w v₁, max u v u₁}) :
    StrictTrans (colaxLiftFunctor F) G ≃ ColaxCatTrans F G where
  toFun := colaxLiftStrictToColax
  invFun := colaxLiftColaxToStrict
  left_inv τ := by
    refine StrictTrans.ext fun A ↦ ?_; apply Cat.ext
    have hobj : ∀ x : ColaxLiftObj F A,
        (G.map x.mor).toFunctor.obj ((colaxApp τ x.base).obj ⟨x.base, 𝟙 x.base, x.elem⟩) =
          (colaxApp τ A).obj x := fun x ↦
      (colaxApp_nat_obj τ x.mor ⟨x.base, 𝟙 x.base, x.elem⟩).trans <|
        congrArg (colaxApp τ A).obj (colaxMorEq (Strict.id_comp x.mor))
    refine CategoryTheory.Functor.ext hobj ?_
    intro (x₁ : ColaxLiftObj F A) (x₂ : ColaxLiftObj F A) h
    induction h using ColaxLiftHom.ind with | mk φ =>
    change (G.map₂ φ.cell).toNatTrans.app ((colaxApp τ x₁.base).obj ⟨x₁.base, 𝟙 x₁.base, x₁.elem⟩) ≫
        eqToHom (strict_map_comp_obj G φ.s x₂.mor
          ((colaxApp τ x₁.base).obj ⟨x₁.base, 𝟙 x₁.base, x₁.elem⟩)) ≫
        (G.map x₂.mor).toFunctor.map
          (eqToHom (colaxApp_nat_obj τ φ.s ⟨x₁.base, 𝟙 x₁.base, x₁.elem⟩) ≫
            (colaxApp τ x₂.base).map (colaxUnitCell φ.s x₁.elem)) ≫
        (G.map x₂.mor).toFunctor.map ((colaxApp τ x₂.base).map (colaxUnitMap φ.hom)) =
      eqToHom (hobj x₁) ≫ (colaxApp τ A).map (ColaxLiftHom.mk φ) ≫ eqToHom (hobj x₂).symm
    rw [CategoryTheory.Functor.map_comp, colaxApp_nat₂ τ φ.cell, colaxApp_nat_map τ x₂.mor,
      colaxApp_nat_map τ x₂.mor, eqToHom_map]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← colaxLiftHom_factor φ]
    simp only [(colaxApp τ A).map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc,
      eqToHom_trans]
  right_inv σ := by
    refine ColaxCatTrans.ext (fun A ↦ ?_) (fun {A B} f x ↦ ?_)
    · refine CategoryTheory.Functor.ext (fun x ↦ strict_map_id_obj G A ((σ.app A).obj x)) ?_
      intro x y u
      change colaxMapExpr σ (x₁ := ⟨A, 𝟙 A, x⟩) (x₂ := ⟨A, 𝟙 A, y⟩)
          ⟨𝟙 A, eqToHom (Strict.id_comp (𝟙 A)).symm, eqToHom (strict_map_id_obj F A x) ≫ u⟩ =
        eqToHom (strict_map_id_obj G A ((σ.app A).obj x)) ≫ (σ.app A).map u ≫
          eqToHom (strict_map_id_obj G A ((σ.app A).obj y)).symm
      dsimp only [colaxMapExpr]; rw [σ.cell_id, strict_map₂_eqToHom_app,
        CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
      simp [eqToHom_map, strict_map_id_map]
    · change eqToHom (strict_map_comp_obj G (𝟙 A) f ((σ.app A).obj x)).symm ≫
          colaxMapExpr σ (x₁ := ⟨A, 𝟙 A ≫ f, x⟩) (x₂ := ⟨B, 𝟙 B, (F.map f).toFunctor.obj x⟩)
            ⟨f, eqToHom ((Strict.id_comp f).trans (Strict.comp_id f).symm), 𝟙 _⟩ =
        eqToHom (congrArg (G.map f).toFunctor.obj (strict_map_id_obj G A ((σ.app A).obj x))) ≫
          (σ.cell f).app x ≫
          eqToHom (strict_map_id_obj G B ((σ.app B).obj ((F.map f).toFunctor.obj x))).symm
      dsimp only [colaxMapExpr]; rw [strict_map₂_eqToHom_app]; simp [strict_map_id_map]

/-- The free colax strictification unit `F → F_#`, sending `x` to `(1_A, x)`. -/
def colaxLiftUnit (F : StrictPseudofunctor C Cat.{v₁, u₁}) :
    ColaxCatTrans F (colaxLiftFunctor F) :=
  colaxLiftStrictToColax (strictTransId (colaxLiftFunctor F))
@[simp] lemma colaxLiftUnit_app_obj (F : StrictPseudofunctor C Cat.{v₁, u₁}) (A : C) (x : F.obj A) :
    ((colaxLiftUnit F).app A).obj x = ⟨A, 𝟙 A, x⟩ := by rfl

/-- The identity colax transformation `F → F`. -/
@[expose] def colaxCatTransId (F : StrictPseudofunctor C Cat.{v₁, u₁}) : ColaxCatTrans F F where
  app A := 𝟭 (F.obj A)
  cell f := 𝟙 (F.map f).toFunctor
  cell_id A x := by simp
  cell_comp f g x := by simp
  cell_map₂ γ x := by simp
/-- Component functor `c'_A : F_# A ⥤ F A` of the colax lift counit `c' : F_# → F`. -/
@[expose] def colaxLiftCounitApp (F : StrictPseudofunctor C Cat.{v₁, u₁}) (A : C) :
    ColaxLiftObj F A ⥤ F.obj A := colaxLiftColaxToStrictApp (colaxCatTransId F) A
@[simp] lemma colaxLiftCounitApp_obj (F : StrictPseudofunctor C Cat.{v₁, u₁}) (A : C)
    (x : ColaxLiftObj F A) :
    (colaxLiftCounitApp F A).obj x = (F.map x.mor).toFunctor.obj x.elem := by rfl
lemma colaxLiftCounitApp_map_mk (F : StrictPseudofunctor C Cat.{v₁, u₁}) (A : C)
    {x₁ x₂ : ColaxLiftObj F A} (φ : ColaxLiftPreHom x₁ x₂) :
    (colaxLiftCounitApp F A).map (ColaxLiftHom.mk φ) =
      (F.map₂ φ.cell).toNatTrans.app x₁.elem ≫
        eqToHom (strict_map_comp_obj F φ.s x₂.mor x₁.elem) ≫
        (F.map x₂.mor).toFunctor.map φ.hom := by
  change (F.map₂ φ.cell).toNatTrans.app x₁.elem ≫
    eqToHom (strict_map_comp_obj F φ.s x₂.mor x₁.elem) ≫
    (F.map x₂.mor).toFunctor.map (𝟙 _) ≫ (F.map x₂.mor).toFunctor.map φ.hom = _
  rw [CategoryTheory.Functor.map_id, Category.id_comp]
/-- The counit strict transformation `c' : F_# → F`. -/
def colaxLiftCounit (F : StrictPseudofunctor C Cat.{max v w, max u v}) :
    StrictTrans (colaxLiftFunctor F) F := colaxLiftColaxToStrict (colaxCatTransId F)
@[simp] lemma colaxLiftCounit_app_obj (F : StrictPseudofunctor C Cat.{max v w, max u v})
    (A : C) (x : ColaxLiftObj F A) :
    ((colaxLiftCounit F).app A).toFunctor.obj x = (F.map x.mor).toFunctor.obj x.elem := by rfl
private lemma colaxStrictPoset_eval {G : StrictPosetFunctor.{w, v, u, u₂} C}
    (τ : StrictPosetTrans (colaxLiftFunctor F) G) (A : C) (x : ColaxLiftObj F A) :
    G.map x.mor ((τ.app x.base).obj ⟨x.base, 𝟙 x.base, x.elem⟩) = (τ.app A).obj x := by
  rw [τ.strict x.mor ⟨x.base, 𝟙 x.base, x.elem⟩]
  exact congrArg (τ.app A).obj (colaxMorEq (Strict.id_comp x.mor))
/-- Poset-valued free colax strictification order isomorphism `[F_#, G]_s ≃o [F, G]_c`. -/
def colaxLiftStrictOrderIso (F : StrictPseudofunctor C Cat.{v₁, u₁})
    (G : StrictPosetFunctor.{w, v, u, u₂} C) :
    StrictPosetTrans (colaxLiftFunctor F) G ≃o ColaxSigmaTrans F G (MorphismSet.empty C) where
  toFun τ :=
    { app := fun A ↦
        { obj := fun x ↦ (τ.app A).obj ⟨A, 𝟙 A, x⟩
          map := fun u ↦ (τ.app A).map (colaxUnitMap u)
          map_id := fun _ ↦ Subsingleton.elim _ _
          map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
      strict_mem := False.elim
      colax := fun f x ↦ by
        simpa [τ.strict f ⟨_, 𝟙 _, x⟩] using leOfHom ((τ.app _).map (colaxUnitCell f x)) }
  invFun σ :=
    { app := fun A ↦
        { obj := fun x ↦ G.map x.mor ((σ.app x.base).obj x.elem)
          map := fun {x₁ x₂} h ↦ homOfLE <| ColaxLiftHom.lift (fun φ ↦
              ((G.map_comp_apply φ.s x₂.mor _ ▸ G.map₂_apply φ.cell _)).trans
                (G.map_mono x₂.mor
                  ((σ.colax φ.s x₁.elem).trans (leOfHom ((σ.app x₂.base).map φ.hom)))))
            (fun _ ↦ Subsingleton.elim _ _) h
          map_id := fun _ ↦ Subsingleton.elim _ _
          map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
      strict := fun f x ↦ (G.map_comp_apply x.mor f ((σ.app x.base).obj x.elem)).symm }
  left_inv τ := StrictPosetTrans.ext fun A x ↦ colaxStrictPoset_eval τ A x
  right_inv σ := ColaxSigmaTrans.ext fun A x ↦ G.map_id_apply A ((σ.app A).obj x)
  map_rel_iff' {τ₁ τ₂} := ⟨fun h A x ↦ by
    rw [← colaxStrictPoset_eval τ₁ A x, ← colaxStrictPoset_eval τ₂ A x]
    exact G.map_mono x.mor (h x.base x.elem), fun h A x ↦ h A ⟨A, 𝟙 A, x⟩⟩
@[simp] lemma colaxLiftStrictOrderIso_apply_app_obj (F : StrictPseudofunctor C Cat.{v₁, u₁})
    (G : StrictPosetFunctor.{w, v, u, u₂} C) (τ : StrictPosetTrans (colaxLiftFunctor F) G)
    (A : C) (x : F.obj A) :
    ((colaxLiftStrictOrderIso F G τ).app A).obj x = (τ.app A).obj ⟨A, 𝟙 A, x⟩ := by rfl
@[simp] lemma colaxLiftStrictOrderIso_symm_apply_app_obj (F : StrictPseudofunctor C Cat.{v₁, u₁})
    (G : StrictPosetFunctor.{w, v, u, u₂} C) (σ : ColaxSigmaTrans F G (MorphismSet.empty C))
    (A : C) (x : ColaxLiftObj F A) :
    (((colaxLiftStrictOrderIso F G).symm σ).app A).obj x =
      G.map x.mor ((σ.app x.base).obj x.elem) := by rfl

end Prop45

/-! ## Section 5: Proposition 4.6, Comparison Diamond, and Extension Formulas -/

section Prop46

variable {C : Type u} [Bicategory.{w, v} C] [Bicategory.Strict C]
variable {F : StrictPseudofunctor C Cat.{v₁, u₁}}
variable {G : StrictPseudofunctor C Cat.{max v w v₁, max u v u₁}}

private def sumApp (τ : StrictTrans (sumLiftFunctor F) G) (A : C) : SumLiftObj F A ⥤ G.obj A :=
  (τ.app A).toFunctor
private lemma sumApp_nat_obj (τ : StrictTrans (sumLiftFunctor F) G) {A B : C} (f : A ⟶ B)
    (x : SumLiftObj F A) : (G.map f).toFunctor.obj ((sumApp τ A).obj x) =
      (sumApp τ B).obj ⟨x.base, x.mor ≫ f, x.elem⟩ := τ.naturality_obj f x
private lemma sumApp_nat_map (τ : StrictTrans (sumLiftFunctor F) G) {A B : C} (f : A ⟶ B)
    {x y : SumLiftObj F A} (u : x ⟶ y) : (G.map f).toFunctor.map ((sumApp τ A).map u) =
      eqToHom (sumApp_nat_obj τ f x) ≫ (sumApp τ B).map (sumLiftMapHom f u) ≫
        eqToHom (sumApp_nat_obj τ f y).symm := strictTrans_nat_map τ f u
private lemma sumApp_nat₂ (τ : StrictTrans (sumLiftFunctor F) G) {A B : C} {f g : A ⟶ B}
    (α : f ⟶ g) (x : SumLiftObj F A) : (G.map₂ α).toNatTrans.app ((sumApp τ A).obj x) =
      eqToHom (sumApp_nat_obj τ f x) ≫ (sumApp τ B).map (sumLiftMap₂App α x) ≫
        eqToHom (sumApp_nat_obj τ g x).symm := strictTrans_nat₂_app τ α x

/-- Forward map `[F^#_#, G]_s → [F, G]`: restrict `τ : F^#_# → G` along `x ↦ (1_A, x)`. -/
def sumLiftStrictToGeneral (τ : StrictTrans (sumLiftFunctor F) G) : GeneralCatTrans F G where
  app A :=
    { obj := fun x ↦ (sumApp τ A).obj ⟨A, 𝟙 A, x⟩
      map := fun u ↦ (sumApp τ A).map (SumLiftHom.mkSame (𝟙 (𝟙 A)) u)
      map_id := fun x ↦ (sumApp τ A).map_id ⟨A, 𝟙 A, x⟩
      map_comp := fun u v ↦ by
        rw [← (sumApp τ A).map_comp, sumLiftHom_comp_mkSame, Category.id_comp] }

/-- Component functor `F^#_# A ⥤ G A` induced by `μ : GeneralCatTrans F G`. -/
def sumLiftGeneralToStrictApp {G' : StrictPseudofunctor C Cat.{v₂, u₂}} (μ : GeneralCatTrans F G')
    (A : C) : SumLiftObj F A ⥤ G'.obj A where
  obj x := (G'.map x.mor).toFunctor.obj ((μ.app x.base).obj x.elem)
  map h := SumLiftHom.elim
    (motive := fun x₁ x₂ ↦ (G'.map x₁.mor).toFunctor.obj ((μ.app x₁.base).obj x₁.elem) ⟶
      (G'.map x₂.mor).toFunctor.obj ((μ.app x₂.base).obj x₂.elem))
    (fun {B _ g₂ y₁ _} α u ↦
      (G'.map₂ α).toNatTrans.app ((μ.app B).obj y₁) ≫ (G'.map g₂).toFunctor.map ((μ.app B).map u)) h
  map_id x := by
    change (G'.map₂ (𝟙 x.mor)).toNatTrans.app ((μ.app x.base).obj x.elem) ≫
      (G'.map x.mor).toFunctor.map ((μ.app x.base).map (𝟙 x.elem)) = _; simp
  map_comp := by
    rintro ⟨B₁, g₁, y₁⟩ ⟨B₂, g₂, y₂⟩ ⟨B₃, g₃, y₃⟩ ⟨e₁, ⟨α₁⟩, u₁⟩ ⟨e₂, ⟨α₂⟩, u₂⟩
    dsimp only at e₁ e₂ α₁ α₂ u₁ u₂; subst e₁; subst e₂
    change (G'.map₂ (α₁ ≫ α₂)).toNatTrans.app ((μ.app B₁).obj y₁) ≫
        (G'.map g₃).toFunctor.map ((μ.app B₁).map (u₁ ≫ u₂)) =
      ((G'.map₂ α₁).toNatTrans.app ((μ.app B₁).obj y₁) ≫
        (G'.map g₂).toFunctor.map ((μ.app B₁).map u₁)) ≫
      ((G'.map₂ α₂).toNatTrans.app ((μ.app B₁).obj y₂) ≫
        (G'.map g₃).toFunctor.map ((μ.app B₁).map u₂))
    rw [G'.map₂_comp, Cat.Hom₂.comp_app, CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_comp, Category.assoc, Category.assoc]
    congr 1; rw [← Category.assoc ((G'.map₂ α₂).toNatTrans.app _),
      ← (G'.map₂ α₂).toNatTrans.naturality ((μ.app B₁).map u₁), Category.assoc]

/-- Backward map `[F, G] → [F^#_#, G]_s`: extend `μ : F → G` to a strict transformation. -/
def sumLiftGeneralToStrict (μ : GeneralCatTrans F G) : StrictTrans (sumLiftFunctor F) G where
  app A := (sumLiftGeneralToStrictApp μ A).toCatHom
  naturality {A B} f := by
    apply Cat.ext; refine CategoryTheory.Functor.ext
      (fun (x : SumLiftObj F A) ↦ (strict_map_comp_obj G x.mor f ((μ.app x.base).obj x.elem)).symm)
      ?_
    intro (x₁ : SumLiftObj F A) (x₂ : SumLiftObj F A) h; induction h using SumLiftHom.ind with
    | mk α u =>
      change (G.map f).toFunctor.map ((G.map₂ α).toNatTrans.app ((μ.app _).obj _) ≫
          (G.map _).toFunctor.map ((μ.app _).map u)) =
        eqToHom (strict_map_comp_obj G _ f ((μ.app _).obj _)).symm ≫
          ((G.map₂ (α ▷ f)).toNatTrans.app ((μ.app _).obj _) ≫
            (G.map (_ ≫ f)).toFunctor.map ((μ.app _).map u)) ≫
          eqToHom (strict_map_comp_obj G _ f ((μ.app _).obj _))
      simp only [CategoryTheory.Functor.map_comp, strict_map_comp_map,
        strict_map₂_whisker_right_app, Category.assoc, eqToHom_trans_assoc, eqToHom_trans,
        eqToHom_refl, Category.id_comp, Category.comp_id]
  naturality₂ {A B} {f g} θ := by
    apply Cat.Hom₂.ext; ext x; simp only [Cat.Hom₂.comp_app, Cat.eqToHom_app]
    change (G.map₂ θ).toNatTrans.app ((G.map x.mor).toFunctor.obj ((μ.app x.base).obj x.elem)) =
      eqToHom (strict_map_comp_obj G x.mor f ((μ.app x.base).obj x.elem)).symm ≫
        ((G.map₂ (x.mor ◁ θ)).toNatTrans.app ((μ.app x.base).obj x.elem) ≫
          (G.map (x.mor ≫ g)).toFunctor.map ((μ.app x.base).map (𝟙 x.elem))) ≫
        eqToHom (strict_map_comp_obj G x.mor g ((μ.app x.base).obj x.elem))
    rw [strict_map₂_whisker_left_app]
    simp only [CategoryTheory.Functor.map_id, Category.assoc, eqToHom_trans_assoc, eqToHom_trans,
      eqToHom_refl, Category.id_comp, Category.comp_id]

private lemma sumLiftHom_factor {A B : C} {g₁ g₂ : B ⟶ A} {y₁ y₂ : F.obj B}
    (α : g₁ ⟶ g₂) (u : y₁ ⟶ y₂) :
    eqToHom (sumMorEq (Strict.id_comp g₁).symm) ≫ sumLiftMap₂App α ⟨B, 𝟙 B, y₁⟩ ≫
      sumLiftMapHom g₂ (SumLiftHom.mkSame (𝟙 (𝟙 B)) u) ≫ eqToHom (sumMorEq (Strict.id_comp g₂)) =
    SumLiftHom.mkSame α u := by
  rw [sumLiftObj_eqToHom_mor (Strict.id_comp g₁).symm, sumLiftObj_eqToHom_mor (Strict.id_comp g₂),
    sumLiftMap₂App_eq, sumLiftMapHom_mkSame]
  simp only [sumLiftHom_comp_mkSame, strict_whiskerLeft_id, id_whiskerRight, Category.assoc,
    eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- For strict 2-functors `F, G : C → Cat`, strict transformations `F^#_# → G` correspond
bijectively to general transformations `F → G`. -/
def sumLiftStrictEquiv (F : StrictPseudofunctor C Cat.{v₁, u₁})
    (G : StrictPseudofunctor C Cat.{max v w v₁, max u v u₁}) :
    StrictTrans (sumLiftFunctor F) G ≃ GeneralCatTrans F G where
  toFun := sumLiftStrictToGeneral
  invFun := sumLiftGeneralToStrict
  left_inv τ := by
    refine StrictTrans.ext fun A ↦ ?_; apply Cat.ext
    have hobj : ∀ x : SumLiftObj F A,
        (G.map x.mor).toFunctor.obj ((sumApp τ x.base).obj ⟨x.base, 𝟙 x.base, x.elem⟩) =
          (sumApp τ A).obj x := fun x ↦
      (sumApp_nat_obj τ x.mor ⟨x.base, 𝟙 x.base, x.elem⟩).trans <|
        congrArg (sumApp τ A).obj (sumMorEq (Strict.id_comp x.mor))
    refine CategoryTheory.Functor.ext hobj ?_
    intro (x₁ : SumLiftObj F A) (x₂ : SumLiftObj F A) h
    induction h using SumLiftHom.ind with | mk α u =>
    change (G.map₂ α).toNatTrans.app ((sumApp τ _).obj ⟨_, 𝟙 _, _⟩) ≫
        (G.map _).toFunctor.map ((sumApp τ _).map (SumLiftHom.mkSame (𝟙 (𝟙 _)) u)) =
      eqToHom (hobj _) ≫ (sumApp τ A).map (SumLiftHom.mkSame α u) ≫ eqToHom (hobj _).symm
    rw [sumApp_nat₂ τ α, sumApp_nat_map τ _]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← sumLiftHom_factor α u]
    simp only [(sumApp τ A).map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc,
      eqToHom_trans]
  right_inv μ := by
    refine GeneralCatTrans.ext (funext fun A ↦ ?_)
    refine CategoryTheory.Functor.ext (fun x ↦ strict_map_id_obj G A ((μ.app A).obj x)) ?_
    intro x y u
    change (G.map₂ (𝟙 (𝟙 A))).toNatTrans.app ((μ.app A).obj x) ≫
        (G.map (𝟙 A)).toFunctor.map ((μ.app A).map u) =
      eqToHom (strict_map_id_obj G A ((μ.app A).obj x)) ≫ (μ.app A).map u ≫
        eqToHom (strict_map_id_obj G A ((μ.app A).obj y)).symm
    simp [strict_map_id_map]

/-- The free general strictification unit `F → F^#_#`, sending `x` to `(1_A, x)`. -/
def sumLiftUnit (F : StrictPseudofunctor C Cat.{v₁, u₁}) :
    GeneralCatTrans F (sumLiftFunctor F) :=
  sumLiftStrictToGeneral (strictTransId (sumLiftFunctor F))
@[simp] lemma sumLiftUnit_app_obj (F : StrictPseudofunctor C Cat.{v₁, u₁}) (A : C) (x : F.obj A) :
    ((sumLiftUnit F).app A).obj x = ⟨A, 𝟙 A, x⟩ := by rfl

/-- Component functor `l_A : F^#_# A ⥤ F^# A` sending `(g, y)` to `(g, y)`. -/
@[expose] def sumToLaxLiftApp (F : StrictPseudofunctor C Cat.{v₁, u₁}) (A : C) :
    SumLiftObj F A ⥤ LaxLiftObj F A where
  obj x := ⟨x.base, x.mor, x.elem⟩
  map h := SumLiftHom.elim
    (motive := fun x₁ x₂ ↦ (⟨x₁.base, x₁.mor, x₁.elem⟩ : LaxLiftObj F A) ⟶
      ⟨x₂.base, x₂.mor, x₂.elem⟩)
    (fun {B g₁ _ _ y₂} α u ↦ LaxLiftHom.mk ⟨𝟙 B, eqToHom (Strict.id_comp g₁) ≫ α,
      u ≫ eqToHom (strict_map_id_obj F B y₂).symm⟩) h
  map_id x := congrArg LaxLiftHom.mk (LaxLiftPreHom.ext_mk_rfl (Category.comp_id _)
    (Category.id_comp _))
  map_comp := by
    rintro ⟨B₁, g₁, y₁⟩ ⟨B₂, g₂, y₂⟩ ⟨B₃, g₃, y₃⟩ ⟨e₁, ⟨α₁⟩, u₁⟩ ⟨e₂, ⟨α₂⟩, u₂⟩
    dsimp only at e₁ e₂ α₁ α₂ u₁ u₂; subst e₁; subst e₂
    change LaxLiftHom.mk _ = LaxLiftHom.mk _ ≫ LaxLiftHom.mk _
    rw [laxLiftHom_comp_mk, LaxLiftPreHom.comp_mk]
    exact congrArg LaxLiftHom.mk <| LaxLiftPreHom.ext_mk' (Strict.id_comp (𝟙 B₁)).symm
      (by simp only [whiskerLeft_comp, strict_whiskerLeft_id, whiskerLeft_eqToHom, Category.assoc,
        eqToHom_trans_assoc, eqToHom_refl, Category.id_comp])
      (by simp only [strict_map_id_map, Category.assoc, eqToHom_trans_assoc, eqToHom_trans,
        eqToHom_refl, Category.id_comp])

/-- Comparison strict transformation `l : F^#_# → F^#`. -/
def sumToLaxLift (F : StrictPseudofunctor C Cat.{v₁, u₁}) :
    StrictTrans (sumLiftFunctor F) (laxLiftFunctor F) where
  app A := (sumToLaxLiftApp F A).toCatHom
  naturality {A B} f := by
    apply Cat.ext; refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
    intro (x₁ : SumLiftObj F A) (x₂ : SumLiftObj F A) h
    induction h using SumLiftHom.ind with | mk α u =>
    rename_i B g₁ g₂ y₁ y₂
    change laxLiftMapHom f (LaxLiftHom.mk (x₁ := ⟨B, g₁, y₁⟩) (x₂ := ⟨B, g₂, y₂⟩)
        ⟨𝟙 B, eqToHom (Strict.id_comp g₁) ≫ α, u ≫ eqToHom (strict_map_id_obj F B y₂).symm⟩) =
      𝟙 _ ≫ LaxLiftHom.mk (x₁ := ⟨B, g₁ ≫ f, y₁⟩) (x₂ := ⟨B, g₂ ≫ f, y₂⟩)
        ⟨𝟙 B, eqToHom (Strict.id_comp (g₁ ≫ f)) ≫ (α ▷ f),
          u ≫ eqToHom (strict_map_id_obj F B y₂).symm⟩ ≫ 𝟙 _
    rw [laxLiftMapHom_mk]; simp only [Category.id_comp, Category.comp_id]
    exact congrArg LaxLiftHom.mk
      (LaxLiftPreHom.ext_mk_rfl (by simp [comp_whiskerRight, eqToHom_whiskerRight]) rfl)
  naturality₂ {A B} {f g} θ := by
    apply Cat.Hom₂.ext; ext x; simp only [Cat.Hom₂.comp_app, Cat.eqToHom_app]
    change laxLiftMap₂App θ ⟨x.base, x.mor, x.elem⟩ =
      𝟙 _ ≫ LaxLiftHom.mk (x₁ := ⟨x.base, x.mor ≫ f, x.elem⟩) (x₂ := ⟨x.base, x.mor ≫ g, x.elem⟩)
        ⟨𝟙 x.base, eqToHom (Strict.id_comp _) ≫ (x.mor ◁ θ),
          𝟙 x.elem ≫ eqToHom (strict_map_id_obj F x.base x.elem).symm⟩ ≫ 𝟙 _
    rw [laxLiftMap₂App_eq]; simp only [Category.id_comp, Category.comp_id]
@[simp] lemma sumToLaxLift_app_obj (F : StrictPseudofunctor C Cat.{v₁, u₁}) (A : C)
    (x : SumLiftObj F A) :
    ((sumToLaxLift F).app A).toFunctor.obj x = ⟨x.base, x.mor, x.elem⟩ := by rfl
/-- `l : F^#_# → F^#` corresponds under the coproduct lift adjunction to the unit `F → F^#`. -/
theorem sumToLaxLift_eq_of_unit (F : StrictPseudofunctor C Cat.{v₁, u₁}) :
    sumToLaxLift F = (sumLiftStrictEquiv F (laxLiftFunctor F)).symm (laxLiftUnit F).toGeneral := by
  apply (sumLiftStrictEquiv F (laxLiftFunctor F)).injective; rw [Equiv.apply_symm_apply]
  refine GeneralCatTrans.ext (funext fun A ↦ CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_)
  intro x y u
  change LaxLiftHom.mk (x₁ := ⟨A, 𝟙 A, x⟩) (x₂ := ⟨A, 𝟙 A, y⟩) _ =
    𝟙 _ ≫ LaxLiftHom.mk (x₁ := ⟨A, 𝟙 A, x⟩) (x₂ := ⟨A, 𝟙 A, y⟩) _ ≫ 𝟙 _
  simp only [Category.id_comp, Category.comp_id]

/-- Component functor `c_A : F^#_# A ⥤ F_# A` sending `(g, y)` to `(g, y)`. -/
@[expose] def sumToColaxLiftApp (F : StrictPseudofunctor C Cat.{v₁, u₁}) (A : C) :
    SumLiftObj F A ⥤ ColaxLiftObj F A where
  obj x := ⟨x.base, x.mor, x.elem⟩
  map h := SumLiftHom.elim
    (motive := fun x₁ x₂ ↦ (⟨x₁.base, x₁.mor, x₁.elem⟩ : ColaxLiftObj F A) ⟶
      ⟨x₂.base, x₂.mor, x₂.elem⟩)
    (fun {B _ g₂ y₁ _} α u ↦ ColaxLiftHom.mk ⟨𝟙 B, α ≫ eqToHom (Strict.id_comp g₂).symm,
      eqToHom (strict_map_id_obj F B y₁) ≫ u⟩) h
  map_id x := congrArg ColaxLiftHom.mk (ColaxLiftPreHom.ext_mk_rfl (Category.id_comp _)
    (Category.comp_id _))
  map_comp := by
    rintro ⟨B₁, g₁, y₁⟩ ⟨B₂, g₂, y₂⟩ ⟨B₃, g₃, y₃⟩ ⟨e₁, ⟨α₁⟩, u₁⟩ ⟨e₂, ⟨α₂⟩, u₂⟩
    dsimp only at e₁ e₂ α₁ α₂ u₁ u₂; subst e₁; subst e₂
    change ColaxLiftHom.mk _ = ColaxLiftHom.mk _ ≫ ColaxLiftHom.mk _
    rw [colaxLiftHom_comp_mk, ColaxLiftPreHom.comp_mk]
    exact congrArg ColaxLiftHom.mk <| ColaxLiftPreHom.ext_mk' (Strict.id_comp (𝟙 B₁)).symm
      (by simp only [whiskerLeft_comp, strict_whiskerLeft_id, whiskerLeft_eqToHom, Category.assoc,
        eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp])
      (by simp only [strict_map_id_map, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp])
/-- Comparison strict transformation `c : F^#_# → F_#`. -/
def sumToColaxLift (F : StrictPseudofunctor C Cat.{v₁, u₁}) :
    StrictTrans (sumLiftFunctor F) (colaxLiftFunctor F) where
  app A := (sumToColaxLiftApp F A).toCatHom
  naturality {A B} f := by
    apply Cat.ext; refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
    intro (x₁ : SumLiftObj F A) (x₂ : SumLiftObj F A) h
    induction h using SumLiftHom.ind with | mk α u =>
    rename_i B g₁ g₂ y₁ y₂
    change colaxLiftMapHom f (ColaxLiftHom.mk (x₁ := ⟨B, g₁, y₁⟩) (x₂ := ⟨B, g₂, y₂⟩)
        ⟨𝟙 B, α ≫ eqToHom (Strict.id_comp g₂).symm, eqToHom (strict_map_id_obj F B y₁) ≫ u⟩) =
      𝟙 _ ≫ ColaxLiftHom.mk (x₁ := ⟨B, g₁ ≫ f, y₁⟩) (x₂ := ⟨B, g₂ ≫ f, y₂⟩)
        ⟨𝟙 B, (α ▷ f) ≫ eqToHom (Strict.id_comp (g₂ ≫ f)).symm,
          eqToHom (strict_map_id_obj F B y₁) ≫ u⟩ ≫ 𝟙 _
    rw [colaxLiftMapHom_mk]; simp only [Category.id_comp, Category.comp_id]
    exact congrArg ColaxLiftHom.mk
      (ColaxLiftPreHom.ext_mk_rfl (by simp [comp_whiskerRight, eqToHom_whiskerRight]) rfl)
  naturality₂ {A B} {f g} θ := by
    apply Cat.Hom₂.ext; ext x; simp only [Cat.Hom₂.comp_app, Cat.eqToHom_app]
    change colaxLiftMap₂App θ ⟨x.base, x.mor, x.elem⟩ =
      𝟙 _ ≫ ColaxLiftHom.mk (x₁ := ⟨x.base, x.mor ≫ f, x.elem⟩)
        (x₂ := ⟨x.base, x.mor ≫ g, x.elem⟩)
        ⟨𝟙 x.base, (x.mor ◁ θ) ≫ eqToHom (Strict.id_comp _).symm,
          eqToHom (strict_map_id_obj F x.base x.elem) ≫ 𝟙 x.elem⟩ ≫ 𝟙 _
    rw [colaxLiftMap₂App_eq]; simp only [Category.id_comp, Category.comp_id]
@[simp] lemma sumToColaxLift_app_obj (F : StrictPseudofunctor C Cat.{v₁, u₁}) (A : C)
    (x : SumLiftObj F A) :
    ((sumToColaxLift F).app A).toFunctor.obj x = ⟨x.base, x.mor, x.elem⟩ := by rfl
/-- `c : F^#_# → F_#` corresponds under the coproduct lift adjunction to the unit `F → F_#`. -/
theorem sumToColaxLift_eq_of_unit (F : StrictPseudofunctor C Cat.{v₁, u₁}) :
    sumToColaxLift F =
      (sumLiftStrictEquiv F (colaxLiftFunctor F)).symm (colaxLiftUnit F).toGeneral := by
  apply (sumLiftStrictEquiv F (colaxLiftFunctor F)).injective; rw [Equiv.apply_symm_apply]
  refine GeneralCatTrans.ext (funext fun A ↦ CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_)
  intro x y u
  change ColaxLiftHom.mk (x₁ := ⟨A, 𝟙 A, x⟩) (x₂ := ⟨A, 𝟙 A, y⟩) _ =
    𝟙 _ ≫ ColaxLiftHom.mk (x₁ := ⟨A, 𝟙 A, x⟩) (x₂ := ⟨A, 𝟙 A, y⟩) _ ≫ 𝟙 _
  simp only [Category.id_comp, Category.comp_id]

/-- Componentwise diamond commutativity `l_A ⋙ l'_A = c_A ⋙ c'_A` for arbitrary `F : C → Cat`. -/
theorem sumToLaxLiftApp_comp_counitApp (F : StrictPseudofunctor C Cat.{v₁, u₁}) (A : C) :
    sumToLaxLiftApp F A ⋙ laxLiftCounitApp F A =
      sumToColaxLiftApp F A ⋙ colaxLiftCounitApp F A := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
  intro x₁ x₂ h; induction h using SumLiftHom.ind with | mk α u =>
  rename_i B g₁ g₂ y₁ y₂
  change (laxLiftCounitApp F A).map (LaxLiftHom.mk (x₁ := ⟨B, g₁, y₁⟩) (x₂ := ⟨B, g₂, y₂⟩)
      ⟨𝟙 B, eqToHom (Strict.id_comp g₁) ≫ α, u ≫ eqToHom (strict_map_id_obj F B y₂).symm⟩) =
    𝟙 ((F.map g₁).toFunctor.obj y₁) ≫ (colaxLiftCounitApp F A).map
      (ColaxLiftHom.mk (x₁ := ⟨B, g₁, y₁⟩) (x₂ := ⟨B, g₂, y₂⟩)
        ⟨𝟙 B, α ≫ eqToHom (Strict.id_comp g₂).symm, eqToHom (strict_map_id_obj F B y₁) ≫ u⟩) ≫
    𝟙 ((F.map g₂).toFunctor.obj y₂)
  rw [laxLiftCounitApp_map_mk, colaxLiftCounitApp_map_mk]
  simp only [F.map₂_comp, Cat.Hom₂.comp_app, strict_map₂_eqToHom_app,
    CategoryTheory.Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp]
  exact ((F.map₂ α).toNatTrans.naturality u).trans (Category.comp_id _).symm
/-- Objectwise diamond commutativity `(l' ∘ l)_A(g, y) = (c' ∘ c)_A(g, y)` for `laxLiftCounit`
and `colaxLiftCounit`. -/
theorem sumToLaxLift_comp_laxLiftCounit_obj (F : StrictPseudofunctor C Cat.{max v w, max u v})
    (A : C) (x : SumLiftObj F A) :
    ((laxLiftCounit F).app A).toFunctor.obj (((sumToLaxLift F).app A).toFunctor.obj x) =
      ((colaxLiftCounit F).app A).toFunctor.obj (((sumToColaxLift F).app A).toFunctor.obj x) := by
  simp [laxLiftCounit_app_obj, colaxLiftCounit_app_obj]

private lemma sumStrictPoset_eval {G : StrictPosetFunctor.{w, v, u, u₂} C}
    (τ : StrictPosetTrans (sumLiftFunctor F) G) (A : C) (x : SumLiftObj F A) :
    G.map x.mor ((τ.app x.base).obj ⟨x.base, 𝟙 x.base, x.elem⟩) = (τ.app A).obj x := by
  rw [τ.strict x.mor ⟨x.base, 𝟙 x.base, x.elem⟩]
  exact congrArg (τ.app A).obj (sumMorEq (Strict.id_comp x.mor))
/-- Poset-valued free general strictification order isomorphism `[F^#_#, G]_s ≃o [F, G]`. -/
def sumLiftStrictOrderIso (F : StrictPseudofunctor C Cat.{v₁, u₁})
    (G : StrictPosetFunctor.{w, v, u, u₂} C) :
    StrictPosetTrans (sumLiftFunctor F) G ≃o SigmaTrans F G (MorphismSet.empty C) where
  toFun τ :=
    { app := fun A ↦
        { obj := fun x ↦ (τ.app A).obj ⟨A, 𝟙 A, x⟩
          map := fun u ↦ (τ.app A).map (SumLiftHom.mkSame (𝟙 (𝟙 A)) u)
          map_id := fun _ ↦ Subsingleton.elim _ _
          map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
      strict_mem := False.elim }
  invFun μ :=
    { app := fun A ↦
        { obj := fun x ↦ G.map x.mor ((μ.app x.base).obj x.elem)
          map := fun {x₁ x₂} h ↦ homOfLE <| by
            induction h using SumLiftHom.ind with | mk α u =>
            exact (G.map₂_apply α _).trans (G.map_mono _ (μ.app_mono u))
          map_id := fun _ ↦ Subsingleton.elim _ _
          map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
      strict := fun f x ↦ (G.map_comp_apply x.mor f ((μ.app x.base).obj x.elem)).symm }
  left_inv τ := StrictPosetTrans.ext fun A x ↦ sumStrictPoset_eval τ A x
  right_inv μ := SigmaTrans.ext fun A x ↦ G.map_id_apply A ((μ.app A).obj x)
  map_rel_iff' {τ₁ τ₂} := ⟨fun h A x ↦ by
    rw [← sumStrictPoset_eval τ₁ A x, ← sumStrictPoset_eval τ₂ A x]
    exact G.map_mono x.mor (h x.base x.elem), fun h A x ↦ h A ⟨A, 𝟙 A, x⟩⟩
@[simp] lemma sumLiftStrictOrderIso_apply_app_obj (F : StrictPseudofunctor C Cat.{v₁, u₁})
    (G : StrictPosetFunctor.{w, v, u, u₂} C) (τ : StrictPosetTrans (sumLiftFunctor F) G)
    (A : C) (x : F.obj A) :
    ((sumLiftStrictOrderIso F G τ).app A).obj x = (τ.app A).obj ⟨A, 𝟙 A, x⟩ := by rfl
@[simp] lemma sumLiftStrictOrderIso_symm_apply_app_obj (F : StrictPseudofunctor C Cat.{v₁, u₁})
    (G : StrictPosetFunctor.{w, v, u, u₂} C) (μ : SigmaTrans F G (MorphismSet.empty C))
    (A : C) (x : SumLiftObj F A) :
    (((sumLiftStrictOrderIso F G).symm μ).app A).obj x =
      G.map x.mor ((μ.app x.base).obj x.elem) := by rfl
/-- Restriction along `l : F^#_# → F^#` corresponds to `[F, G]_l → [F, G]`. -/
lemma sumLiftStrictOrderIso_restrict_sumToLaxLift (F : StrictPseudofunctor C Cat.{v₁, u₁})
    (G : StrictPosetFunctor.{w, v, u, u₂} C) (τ : StrictPosetTrans (laxLiftFunctor F) G) :
    sumLiftStrictOrderIso F G (StrictPosetTrans.restrict (sumToLaxLift F) τ) =
      LaxSigmaTrans.forget (laxLiftStrictOrderIso F G τ) :=
  SigmaTrans.ext fun A x ↦ by
    change ((StrictPosetTrans.restrict (sumToLaxLift F) τ).app A).obj
      (show (sumLiftFunctor F).obj A from ⟨A, 𝟙 A, x⟩) = _
    rw [StrictPosetTrans.restrict_app_obj, sumToLaxLift_app_obj, LaxSigmaTrans.forget_app_obj,
      laxLiftStrictOrderIso_apply_app_obj]
/-- Restriction along `c : F^#_# → F_#` corresponds to `[F, G]_c → [F, G]`. -/
lemma sumLiftStrictOrderIso_restrict_sumToColaxLift (F : StrictPseudofunctor C Cat.{v₁, u₁})
    (G : StrictPosetFunctor.{w, v, u, u₂} C) (τ : StrictPosetTrans (colaxLiftFunctor F) G) :
    sumLiftStrictOrderIso F G (StrictPosetTrans.restrict (sumToColaxLift F) τ) =
      ColaxSigmaTrans.forget (colaxLiftStrictOrderIso F G τ) :=
  SigmaTrans.ext fun A x ↦ by
    change ((StrictPosetTrans.restrict (sumToColaxLift F) τ).app A).obj
      (show (sumLiftFunctor F).obj A from ⟨A, 𝟙 A, x⟩) = _
    rw [StrictPosetTrans.restrict_app_obj, sumToColaxLift_app_obj, ColaxSigmaTrans.forget_app_obj,
      colaxLiftStrictOrderIso_apply_app_obj]

/-- Extension characterization of `L_c`: `L_c μ` is the left extension along `c : F^#_# → F_#`. -/
theorem isLeftExtension_colaxLift_leftAdjointColax {G : StrictPosetFunctor.{w, v, u, u₂} C}
    [HasCompleteFibers G] (μ : SigmaTrans F G (MorphismSet.empty C)) :
    IsLeftExtension (StrictPosetTrans.restrict (sumToColaxLift F))
      ((sumLiftStrictOrderIso F G).symm μ)
      ((colaxLiftStrictOrderIso F G).symm
        (leftAdjointColax preservesNonemptyInfOn_empty preservesInfOn_empty.hasColaxTop μ)) := by
  have hiff (ν : StrictPosetTrans (colaxLiftFunctor F) G) :
      (sumLiftStrictOrderIso F G).symm μ ≤ StrictPosetTrans.restrict (sumToColaxLift F) ν ↔
        (colaxLiftStrictOrderIso F G).symm (leftAdjointColax preservesNonemptyInfOn_empty
          preservesInfOn_empty.hasColaxTop μ) ≤ ν := by
    rw [← (sumLiftStrictOrderIso F G).le_iff_le, OrderIso.apply_symm_apply,
      sumLiftStrictOrderIso_restrict_sumToColaxLift,
      ← gc_leftAdjointColax_forget preservesNonemptyInfOn_empty preservesInfOn_empty.hasColaxTop,
      OrderIso.symm_apply_le]
  exact isLeftExtension_iff.mpr ⟨(hiff _).mpr le_rfl, fun ν hν ↦ (hiff ν).mp hν⟩
/-- Extension characterization of `R_l`: `R_l μ` is the right extension along `l : F^#_# → F^#`. -/
theorem isRightExtension_laxLift_rightAdjointLax {G : StrictPosetFunctor.{w, v, u, u₂} C}
    [HasCompleteFibers G] (μ : SigmaTrans F G (MorphismSet.empty C)) :
    IsRightExtension (StrictPosetTrans.restrict (sumToLaxLift F))
      ((sumLiftStrictOrderIso F G).symm μ)
      ((laxLiftStrictOrderIso F G).symm (rightAdjointLax preservesSupOn_empty μ)) := by
  have hiff (ν : StrictPosetTrans (laxLiftFunctor F) G) :
      StrictPosetTrans.restrict (sumToLaxLift F) ν ≤ (sumLiftStrictOrderIso F G).symm μ ↔
        ν ≤ (laxLiftStrictOrderIso F G).symm (rightAdjointLax preservesSupOn_empty μ) := by
    rw [← (sumLiftStrictOrderIso F G).le_iff_le, OrderIso.apply_symm_apply,
      sumLiftStrictOrderIso_restrict_sumToLaxLift,
      gc_forget_rightAdjointLax preservesSupOn_empty, OrderIso.le_symm_apply]
  exact isRightExtension_iff.mpr ⟨(hiff _).mpr le_rfl, fun ν hν ↦ (hiff ν).mp hν⟩
/-- Extension characterization of `laxBar`: `laxBar l` corresponds to the left extension along
`c : F^#_# → F_#` of `l̃ ∘ l`. -/
theorem isLeftExtension_colaxLift_laxBar {G : StrictPosetFunctor.{w, v, u, u₂} C}
    [HasCompleteFibers G] (l : LaxSigmaTrans F G (MorphismSet.empty C)) :
    IsLeftExtension (StrictPosetTrans.restrict (sumToColaxLift F))
      (StrictPosetTrans.restrict (sumToLaxLift F) ((laxLiftStrictOrderIso F G).symm l))
      ((colaxLiftStrictOrderIso F G).symm
        (laxBar preservesNonemptyInfOn_empty preservesInfOn_empty.hasColaxTop l)) := by
  have hres : StrictPosetTrans.restrict (sumToLaxLift F) ((laxLiftStrictOrderIso F G).symm l) =
      (sumLiftStrictOrderIso F G).symm (LaxSigmaTrans.forget l) :=
    (sumLiftStrictOrderIso F G).injective (by simp [sumLiftStrictOrderIso_restrict_sumToLaxLift])
  rw [hres, laxBar_apply]
  exact isLeftExtension_colaxLift_leftAdjointColax (LaxSigmaTrans.forget l)
/-- Extension characterization of `colaxUnder`: `colaxUnder σ` corresponds to the right
extension along `l : F^#_# → F^#` of `σ̃ ∘ c`. -/
theorem isRightExtension_laxLift_colaxUnder {G : StrictPosetFunctor.{w, v, u, u₂} C}
    [HasCompleteFibers G] (σ : ColaxSigmaTrans F G (MorphismSet.empty C)) :
    IsRightExtension (StrictPosetTrans.restrict (sumToLaxLift F))
      (StrictPosetTrans.restrict (sumToColaxLift F) ((colaxLiftStrictOrderIso F G).symm σ))
      ((laxLiftStrictOrderIso F G).symm (colaxUnder preservesSupOn_empty σ)) := by
  have hres : StrictPosetTrans.restrict (sumToColaxLift F) ((colaxLiftStrictOrderIso F G).symm σ) =
      (sumLiftStrictOrderIso F G).symm (ColaxSigmaTrans.forget σ) :=
    (sumLiftStrictOrderIso F G).injective (by simp [sumLiftStrictOrderIso_restrict_sumToColaxLift])
  rw [hres, colaxUnder_apply]
  exact isRightExtension_laxLift_rightAdjointLax (ColaxSigmaTrans.forget σ)

end Prop46

end Papers.arxiv_2210_01720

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

public import Papers.arxiv_2210_01720.LaxLiftCoend

/-!
# Colax Coends and the Colax Lift `F_#` (`arXiv:2210.01720`)

Formalization of Section 4, Proposition 4.4: the concrete construction of the colax lift strict
2-functor `F_# : C → Cat` and its universal property as a colax coend of `C(-, A) × F(-)`,
dual to Proposition 4.2, under standard Lean axioms.

## Main declarations
- `ColaxLiftObj`, `ColaxLiftPreHom`, `ColaxLiftRel`, `ColaxLiftHom`, `instCategoryColaxLiftObj`:
  objects and 2-cell-quotiented morphisms of the colax lift category `F_# A`.
- `colaxLiftMap`, `colaxLiftMap₂`, `colaxLiftFunctor`: strict 2-functor `F_# : C → Cat`.
- `colaxLiftCowedge`, `colaxLift_isColaxCoend`: canonical colax cowedge into `F_# A` and proof
  that `F_# A` is the colax coend of `C(-, A) × F(-)`.

## Source correspondence
- Ruben Van Belle, *"A categorical proof of the Carathéodory extension theorem"*,
  `arXiv:2210.01720`, Section 4, Proposition 4.4.

## Formalization Notes
- As in Proposition 4.2, morphisms of `F_# A` are presented as unquotiented triples `(s, α, u)`
  without quotienting by 2-cells `γ : s ⟶ s'` in `C`. We quotient hom-sets by the 2-cell
  congruence `ColaxLiftRel`, which is necessary and sufficient for 2-cell colax cowedge
  coherence and the left-adjointness property for arbitrary strict 2-categories `C`.
-/

public section

namespace Papers.arxiv_2210_01720

open CategoryTheory Bicategory

attribute [local instance] StrictPosetFunctor.instPartialOrder
universe w v u w' v' u' v₁ u₁ v₂ u₂

section ColaxLift

variable {C : Type u} [Bicategory.{w, v} C] [Bicategory.Strict C]

/-- Objects of the colax lift category `F_# A`: pairs `(g : B ⟶ A, y ∈ F B)`. -/
@[ext]
structure ColaxLiftObj (F : StrictPseudofunctor C Cat.{v₁, u₁}) (A : C) :
    Type (max u v u₁) where
  /-- Source object `B` of `g : B ⟶ A`. -/
  base : C
  /-- 1-morphism `g : base ⟶ A` in `C`. -/
  mor : base ⟶ A
  /-- Object `y` of `F.obj base`. -/
  elem : F.obj base

/-- Pre-morphisms in `F_# A` before quotienting by the 2-cell congruence: triples
`(s : B₁ ⟶ B₂, α : g₁ ⟶ s ≫ g₂, u : F s y₁ ⟶ y₂)`. -/
structure ColaxLiftPreHom {F : StrictPseudofunctor C Cat.{v₁, u₁}} {A : C}
    (x₁ x₂ : ColaxLiftObj F A) : Type (max v w v₁) where
  /-- 1-morphism `s : x₁.base ⟶ x₂.base` in `C`. -/
  s : x₁.base ⟶ x₂.base
  /-- 2-cell `α : x₁.mor ⟶ s ≫ x₂.mor` in `C`. -/
  cell : x₁.mor ⟶ s ≫ x₂.mor
  /-- Morphism `u : (F.map s) x₁.elem ⟶ x₂.elem` in `F.obj x₂.base`. -/
  hom : (F.map s).toFunctor.obj x₁.elem ⟶ x₂.elem

namespace ColaxLiftPreHom

variable {F : StrictPseudofunctor C Cat.{v₁, u₁}} {A : C}

/-- Identity pre-morphism on an object of `F_# A`. -/
@[expose] def id (x : ColaxLiftObj F A) : ColaxLiftPreHom x x where
  s := 𝟙 x.base
  cell := eqToHom (Strict.id_comp x.mor).symm
  hom := eqToHom (strict_map_id_obj F x.base x.elem)

/-- Composition of pre-morphisms in `F_# A`. -/
@[expose] def comp {x₁ x₂ x₃ : ColaxLiftObj F A}
    (φ : ColaxLiftPreHom x₁ x₂) (ψ : ColaxLiftPreHom x₂ x₃) :
    ColaxLiftPreHom x₁ x₃ where
  s := φ.s ≫ ψ.s
  cell := φ.cell ≫ (φ.s ◁ ψ.cell) ≫ eqToHom (Strict.assoc φ.s ψ.s x₃.mor).symm
  hom := eqToHom (strict_map_comp_obj F φ.s ψ.s x₁.elem) ≫
    (F.map ψ.s).toFunctor.map φ.hom ≫ ψ.hom

omit [Bicategory.Strict C] in
lemma ext_mk {x₁ x₂ : ColaxLiftObj F A}
    {s₁ s₂ : x₁.base ⟶ x₂.base}
    {c₁ : x₁.mor ⟶ s₁ ≫ x₂.mor} {c₂ : x₁.mor ⟶ s₂ ≫ x₂.mor}
    {u₁ : (F.map s₁).toFunctor.obj x₁.elem ⟶ x₂.elem}
    {u₂ : (F.map s₂).toFunctor.obj x₁.elem ⟶ x₂.elem}
    (hs : s₁ = s₂)
    (hcell : c₁ = c₂ ≫ eqToHom (by rw [hs]))
    (hhom : u₁ = eqToHom (by rw [hs]) ≫ u₂) :
    (⟨s₁, c₁, u₁⟩ : ColaxLiftPreHom x₁ x₂) = ⟨s₂, c₂, u₂⟩ := by
  subst hs
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hcell hhom
  subst hcell; subst hhom; rfl

omit [Bicategory.Strict C] in
lemma ext_mk_rfl {x₁ x₂ : ColaxLiftObj F A}
    {s : x₁.base ⟶ x₂.base}
    {c₁ c₂ : x₁.mor ⟶ s ≫ x₂.mor}
    {u₁ u₂ : (F.map s).toFunctor.obj x₁.elem ⟶ x₂.elem}
    (hcell : c₁ = c₂) (hhom : u₁ = u₂) :
    (⟨s, c₁, u₁⟩ : ColaxLiftPreHom x₁ x₂) = ⟨s, c₂, u₂⟩ := by
  subst hcell; subst hhom; rfl

lemma id_mk {B : C} {g : B ⟶ A} {y : F.obj B} :
    id (⟨B, g, y⟩ : ColaxLiftObj F A) =
      ⟨𝟙 B, eqToHom (Strict.id_comp g).symm, eqToHom (strict_map_id_obj F B y)⟩ := rfl

lemma comp_mk {B₁ B₂ B₃ : C} {g₁ : B₁ ⟶ A} {g₂ : B₂ ⟶ A} {g₃ : B₃ ⟶ A}
    {y₁ : F.obj B₁} {y₂ : F.obj B₂} {y₃ : F.obj B₃}
    {s₁ : B₁ ⟶ B₂} {c₁ : g₁ ⟶ s₁ ≫ g₂} {u₁ : (F.map s₁).toFunctor.obj y₁ ⟶ y₂}
    {s₂ : B₂ ⟶ B₃} {c₂ : g₂ ⟶ s₂ ≫ g₃} {u₂ : (F.map s₂).toFunctor.obj y₂ ⟶ y₃} :
    comp (x₁ := (⟨B₁, g₁, y₁⟩ : ColaxLiftObj F A)) (x₂ := ⟨B₂, g₂, y₂⟩) (x₃ := ⟨B₃, g₃, y₃⟩)
        ⟨s₁, c₁, u₁⟩ ⟨s₂, c₂, u₂⟩ =
      ⟨s₁ ≫ s₂, c₁ ≫ (s₁ ◁ c₂) ≫ eqToHom (Strict.assoc s₁ s₂ g₃).symm,
        eqToHom (strict_map_comp_obj F s₁ s₂ y₁) ≫ (F.map s₂).toFunctor.map u₁ ≫ u₂⟩ := rfl

omit [Bicategory.Strict C] in
lemma ext_mk' {B₁ B₂ : C} {g₁ : B₁ ⟶ A} {g₂ : B₂ ⟶ A}
    {y₁ : F.obj B₁} {y₂ : F.obj B₂}
    {s₁ s₂ : B₁ ⟶ B₂}
    {c₁ : g₁ ⟶ s₁ ≫ g₂} {c₂ : g₁ ⟶ s₂ ≫ g₂}
    {u₁ : (F.map s₁).toFunctor.obj y₁ ⟶ y₂}
    {u₂ : (F.map s₂).toFunctor.obj y₁ ⟶ y₂}
    (hs : s₁ = s₂)
    (hcell : c₁ = c₂ ≫ eqToHom (by rw [hs]))
    (hhom : u₁ = eqToHom (by rw [hs]) ≫ u₂) :
    (⟨s₁, c₁, u₁⟩ : ColaxLiftPreHom (⟨B₁, g₁, y₁⟩ : ColaxLiftObj F A) ⟨B₂, g₂, y₂⟩) =
      ⟨s₂, c₂, u₂⟩ :=
  ext_mk hs hcell hhom

omit [Bicategory.Strict C] in
lemma ext_mk_rfl' {B₁ B₂ : C} {g₁ : B₁ ⟶ A} {g₂ : B₂ ⟶ A}
    {y₁ : F.obj B₁} {y₂ : F.obj B₂}
    {s : B₁ ⟶ B₂}
    {c₁ c₂ : g₁ ⟶ s ≫ g₂}
    {u₁ u₂ : (F.map s).toFunctor.obj y₁ ⟶ y₂}
    (hcell : c₁ = c₂) (hhom : u₁ = u₂) :
    (⟨s, c₁, u₁⟩ : ColaxLiftPreHom (⟨B₁, g₁, y₁⟩ : ColaxLiftObj F A) ⟨B₂, g₂, y₂⟩) =
      ⟨s, c₂, u₂⟩ :=
  ext_mk_rfl hcell hhom

lemma id_comp {x₁ x₂ : ColaxLiftObj F A} (φ : ColaxLiftPreHom x₁ x₂) :
    comp (id x₁) φ = φ := by
  dsimp only [comp, id]
  refine ext_mk (Strict.id_comp φ.s) ?_ ?_
  · simp only [strict_whiskerLeft_id, Category.assoc, eqToHom_trans_assoc, eqToHom_trans,
      eqToHom_refl, Category.id_comp]
  · simp [eqToHom_map]

lemma comp_id {x₁ x₂ : ColaxLiftObj F A} (φ : ColaxLiftPreHom x₁ x₂) :
    comp φ (id x₂) = φ := by
  dsimp only [comp, id]
  refine ext_mk (Strict.comp_id φ.s) ?_ ?_
  · simp [whiskerLeft_eqToHom]
  · simp only [strict_map_id_map, Category.assoc, eqToHom_trans_assoc, eqToHom_trans,
      eqToHom_refl, Category.comp_id]

lemma assoc {x₁ x₂ x₃ x₄ : ColaxLiftObj F A}
    (φ : ColaxLiftPreHom x₁ x₂) (ψ : ColaxLiftPreHom x₂ x₃) (χ : ColaxLiftPreHom x₃ x₄) :
    comp (comp φ ψ) χ = comp φ (comp ψ χ) := by
  dsimp only [comp]
  refine ext_mk (Strict.assoc φ.s ψ.s χ.s) ?_ ?_
  · simp only [whiskerLeft_comp, whiskerLeft_eqToHom, strict_whiskerLeft_comp,
      Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  · simp only [Functor.map_comp, eqToHom_map, strict_map_comp_map,
      Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

end ColaxLiftPreHom

/-- Elementary 2-cell congruence relation on pre-morphisms of `F_# A`: for `γ : s ⟶ s'`,
`(s, α, (F.map₂ γ)_{y₁} ≫ u) ~ (s', α ≫ (γ ▷ g₂), u)`. -/
inductive ColaxLiftRel (F : StrictPseudofunctor C Cat.{v₁, u₁}) (A : C)
    {x₁ x₂ : ColaxLiftObj F A} : ColaxLiftPreHom x₁ x₂ → ColaxLiftPreHom x₁ x₂ → Prop where
  | mk {s s' : x₁.base ⟶ x₂.base} (γ : s ⟶ s') (α : x₁.mor ⟶ s ≫ x₂.mor)
      (u : (F.map s').toFunctor.obj x₁.elem ⟶ x₂.elem) :
      ColaxLiftRel F A ⟨s, α, (F.map₂ γ).toNatTrans.app x₁.elem ≫ u⟩
        ⟨s', α ≫ (γ ▷ x₂.mor), u⟩

lemma colaxLiftRel_comp_right {F : StrictPseudofunctor C Cat.{v₁, u₁}} {A : C}
    {x₁ x₂ x₃ : ColaxLiftObj F A} {φ₁ φ₂ : ColaxLiftPreHom x₁ x₂}
    (h : ColaxLiftRel F A φ₁ φ₂) (ψ : ColaxLiftPreHom x₂ x₃) :
    ColaxLiftRel F A (φ₁.comp ψ) (φ₂.comp ψ) := by
  cases h with
  | mk γ α u =>
    have h₁ : ColaxLiftPreHom.comp ⟨_, α, (F.map₂ γ).toNatTrans.app x₁.elem ≫ u⟩ ψ =
        ⟨_ ≫ ψ.s, α ≫ (_ ◁ ψ.cell) ≫ eqToHom (Strict.assoc _ ψ.s x₃.mor).symm,
          (F.map₂ (γ ▷ ψ.s)).toNatTrans.app x₁.elem ≫
            (eqToHom (strict_map_comp_obj F _ ψ.s x₁.elem) ≫
              (F.map ψ.s).toFunctor.map u ≫ ψ.hom)⟩ := by
      dsimp only [ColaxLiftPreHom.comp]
      refine ColaxLiftPreHom.ext_mk_rfl rfl ?_
      simp only [Functor.map_comp, strict_map₂_whisker_right_app, Category.assoc,
        eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    have h₂ : ColaxLiftPreHom.comp ⟨_, α ≫ (γ ▷ x₂.mor), u⟩ ψ =
        ⟨_ ≫ ψ.s,
          (α ≫ (_ ◁ ψ.cell) ≫ eqToHom (Strict.assoc _ ψ.s x₃.mor).symm) ≫
            ((γ ▷ ψ.s) ▷ x₃.mor),
          eqToHom (strict_map_comp_obj F _ ψ.s x₁.elem) ≫
            (F.map ψ.s).toFunctor.map u ≫ ψ.hom⟩ := by
      dsimp only [ColaxLiftPreHom.comp]
      refine ColaxLiftPreHom.ext_mk_rfl ?_ rfl
      have hex := Bicategory.whisker_exchange γ ψ.cell
      have hassoc := strict_whiskerRight_comp γ ψ.s x₃.mor
      calc (α ≫ (γ ▷ x₂.mor)) ≫ (_ ◁ ψ.cell) ≫ eqToHom (Strict.assoc _ ψ.s x₃.mor).symm
          = α ≫ ((γ ▷ x₂.mor) ≫ (_ ◁ ψ.cell)) ≫ eqToHom (Strict.assoc _ ψ.s x₃.mor).symm := by
            simp only [Category.assoc]
        _ = α ≫ ((_ ◁ ψ.cell) ≫ (γ ▷ (ψ.s ≫ x₃.mor))) ≫
              eqToHom (Strict.assoc _ ψ.s x₃.mor).symm := by
            rw [← hex]
        _ = (α ≫ (_ ◁ ψ.cell) ≫ eqToHom (Strict.assoc _ ψ.s x₃.mor).symm) ≫
              ((γ ▷ ψ.s) ▷ x₃.mor) := by
            rw [hassoc]
            simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    rw [h₁, h₂]
    exact ColaxLiftRel.mk (γ ▷ ψ.s) _ _

lemma colaxLiftRel_comp_left {F : StrictPseudofunctor C Cat.{v₁, u₁}} {A : C}
    {x₀ x₁ x₂ : ColaxLiftObj F A} (φ : ColaxLiftPreHom x₀ x₁)
    {ψ₁ ψ₂ : ColaxLiftPreHom x₁ x₂} (h : ColaxLiftRel F A ψ₁ ψ₂) :
    ColaxLiftRel F A (φ.comp ψ₁) (φ.comp ψ₂) := by
  cases h with
  | mk γ α u =>
    have h₁ : ColaxLiftPreHom.comp φ ⟨_, α, (F.map₂ γ).toNatTrans.app x₁.elem ≫ u⟩ =
        ⟨φ.s ≫ _, φ.cell ≫ (φ.s ◁ α) ≫ eqToHom (Strict.assoc φ.s _ x₂.mor).symm,
          (F.map₂ (φ.s ◁ γ)).toNatTrans.app x₀.elem ≫
            (eqToHom (strict_map_comp_obj F φ.s _ x₀.elem) ≫
              (F.map _).toFunctor.map φ.hom ≫ u)⟩ := by
      dsimp only [ColaxLiftPreHom.comp]
      refine ColaxLiftPreHom.ext_mk_rfl rfl ?_
      simp only [strict_map₂_whisker_left_app, Category.assoc]
      rw [← Category.assoc ((F.map _).toFunctor.map φ.hom),
        (F.map₂ γ).toNatTrans.naturality φ.hom]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    have h₂ : ColaxLiftPreHom.comp φ ⟨_, α ≫ (γ ▷ x₂.mor), u⟩ =
        ⟨φ.s ≫ _,
          (φ.cell ≫ (φ.s ◁ α) ≫ eqToHom (Strict.assoc φ.s _ x₂.mor).symm) ≫
            ((φ.s ◁ γ) ▷ x₂.mor),
          eqToHom (strict_map_comp_obj F φ.s _ x₀.elem) ≫
            (F.map _).toFunctor.map φ.hom ≫ u⟩ := by
      dsimp only [ColaxLiftPreHom.comp]
      refine ColaxLiftPreHom.ext_mk_rfl ?_ rfl
      simp only [whiskerLeft_comp, strict_whiskerLeft_whiskerRight, Category.assoc,
        eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [h₁, h₂]
    exact ColaxLiftRel.mk (φ.s ◁ γ) _ _

/-- Morphisms in `F_# A`: pre-morphisms quotiented by the 2-cell congruence `ColaxLiftRel`. -/
abbrev ColaxLiftHom (F : StrictPseudofunctor C Cat.{v₁, u₁}) (A : C)
    (x₁ x₂ : ColaxLiftObj F A) : Type (max v w v₁) :=
  Quot (ColaxLiftRel F A (x₁ := x₁) (x₂ := x₂))

/-- Category structure on `ColaxLiftObj F A` (`F_# A`). -/
instance instCategoryColaxLiftObj (F : StrictPseudofunctor C Cat.{v₁, u₁}) (A : C) :
    Category.{max v w v₁} (ColaxLiftObj F A) where
  Hom := ColaxLiftHom F A
  id x := Quot.mk _ (ColaxLiftPreHom.id x)
  comp f g :=
    Quot.liftOn f
      (fun φ ↦ Quot.liftOn g (fun ψ ↦ Quot.mk _ (φ.comp ψ))
        (fun _ _ h ↦ Quot.sound (colaxLiftRel_comp_left φ h)))
      (fun _ _ h ↦ Quot.inductionOn g fun ψ ↦ Quot.sound (colaxLiftRel_comp_right h ψ))
  id_comp f := Quot.inductionOn f fun φ ↦ congrArg (Quot.mk _) (ColaxLiftPreHom.id_comp φ)
  comp_id f := Quot.inductionOn f fun φ ↦ congrArg (Quot.mk _) (ColaxLiftPreHom.comp_id φ)
  assoc f g h :=
    Quot.inductionOn f fun φ ↦ Quot.inductionOn g fun ψ ↦ Quot.inductionOn h fun χ ↦
      congrArg (Quot.mk _) (ColaxLiftPreHom.assoc φ ψ χ)

/-- Quotient projection from pre-morphisms to morphisms in `F_# A`. -/
@[expose] def ColaxLiftHom.mk {F : StrictPseudofunctor C Cat.{v₁, u₁}} {A : C}
    {x₁ x₂ : ColaxLiftObj F A} (φ : ColaxLiftPreHom x₁ x₂) : x₁ ⟶ x₂ :=
  Quot.mk _ φ

/-- Induction principle on morphisms in `F_# A`. -/
lemma ColaxLiftHom.ind {F : StrictPseudofunctor C Cat.{v₁, u₁}} {A : C}
    {x₁ x₂ : ColaxLiftObj F A} {motive : (x₁ ⟶ x₂) → Prop}
    (mk : ∀ φ : ColaxLiftPreHom x₁ x₂, motive (ColaxLiftHom.mk φ)) (f : x₁ ⟶ x₂) :
    motive f :=
  Quot.inductionOn f mk

/-- Universal property for defining functions out of morphisms in `F_# A`. -/
@[expose] def ColaxLiftHom.lift {F : StrictPseudofunctor C Cat.{v₁, u₁}} {A : C}
    {x₁ x₂ : ColaxLiftObj F A} {β : Sort*}
    (f : ColaxLiftPreHom x₁ x₂ → β)
    (hf : ∀ {φ ψ}, ColaxLiftRel F A φ ψ → f φ = f ψ) : (x₁ ⟶ x₂) → β :=
  Quot.lift f fun _ _ h ↦ hf h

@[simp]
lemma ColaxLiftHom.lift_mk {F : StrictPseudofunctor C Cat.{v₁, u₁}} {A : C}
    {x₁ x₂ : ColaxLiftObj F A} {β : Sort*}
    (f : ColaxLiftPreHom x₁ x₂ → β)
    (hf : ∀ {φ ψ}, ColaxLiftRel F A φ ψ → f φ = f ψ) (φ : ColaxLiftPreHom x₁ x₂) :
    ColaxLiftHom.lift f hf (ColaxLiftHom.mk φ) = f φ := rfl

@[simp]
lemma colaxLiftHom_id_eq {F : StrictPseudofunctor C Cat.{v₁, u₁}} {A : C} (x : ColaxLiftObj F A) :
    𝟙 x = ColaxLiftHom.mk (ColaxLiftPreHom.id x) := rfl

@[simp]
lemma colaxLiftHom_comp_mk {F : StrictPseudofunctor C Cat.{v₁, u₁}} {A : C}
    {x₁ x₂ x₃ : ColaxLiftObj F A} (φ : ColaxLiftPreHom x₁ x₂) (ψ : ColaxLiftPreHom x₂ x₃) :
    ColaxLiftHom.mk φ ≫ ColaxLiftHom.mk ψ = ColaxLiftHom.mk (φ.comp ψ) := rfl

lemma colaxLiftHom_sound {F : StrictPseudofunctor C Cat.{v₁, u₁}} {A : C}
    {x₁ x₂ : ColaxLiftObj F A} {φ ψ : ColaxLiftPreHom x₁ x₂} (h : ColaxLiftRel F A φ ψ) :
    ColaxLiftHom.mk φ = ColaxLiftHom.mk ψ :=
  Quot.sound h

/-- Existence of a morphism in `F_# A` is equivalent to existence of a pre-morphism triple
`(s, α, u)`. -/
lemma colaxLiftHom_nonempty_iff {F : StrictPseudofunctor C Cat.{v₁, u₁}} {A : C}
    {x₁ x₂ : ColaxLiftObj F A} :
    Nonempty (x₁ ⟶ x₂) ↔ Nonempty (ColaxLiftPreHom x₁ x₂) :=
  ⟨fun ⟨f⟩ ↦ Quot.inductionOn f fun φ ↦ ⟨φ⟩, fun ⟨φ⟩ ↦ ⟨ColaxLiftHom.mk φ⟩⟩

lemma colaxLiftObj_eqToHom_mor {F : StrictPseudofunctor C Cat.{v₁, u₁}} {A : C}
    {B : C} {g₁ g₂ : B ⟶ A} {y : F.obj B} (hg : g₁ = g₂) :
    (eqToHom (ColaxLiftObj.ext rfl (heq_of_eq hg) HEq.rfl) :
      (⟨B, g₁, y⟩ : ColaxLiftObj F A) ⟶ ⟨B, g₂, y⟩) =
      ColaxLiftHom.mk ⟨𝟙 B, eqToHom (by rw [Strict.id_comp, hg]),
        eqToHom (strict_map_id_obj F B y)⟩ := by
  subst hg
  simp [ColaxLiftPreHom.id]

lemma colaxLiftObj_eqToHom_elem {F : StrictPseudofunctor C Cat.{v₁, u₁}} {A : C}
    {B : C} {g : B ⟶ A} {y₁ y₂ : F.obj B} (hy : y₁ = y₂) :
    (eqToHom (ColaxLiftObj.ext rfl HEq.rfl (heq_of_eq hy)) :
      (⟨B, g, y₁⟩ : ColaxLiftObj F A) ⟶ ⟨B, g, y₂⟩) =
      ColaxLiftHom.mk ⟨𝟙 B, eqToHom (Strict.id_comp g).symm,
        eqToHom (strict_map_id_obj F B y₁) ≫ eqToHom hy⟩ := by
  subst hy
  simp [ColaxLiftPreHom.id]

lemma colaxLiftObj_eqToHom_mor_elem {F : StrictPseudofunctor C Cat.{v₁, u₁}} {A : C}
    {B : C} {g₁ g₂ : B ⟶ A} {y₁ y₂ : F.obj B} (hg : g₁ = g₂) (hy : y₁ = y₂) :
    (eqToHom (ColaxLiftObj.ext rfl (heq_of_eq hg) (heq_of_eq hy)) :
      (⟨B, g₁, y₁⟩ : ColaxLiftObj F A) ⟶ ⟨B, g₂, y₂⟩) =
      ColaxLiftHom.mk ⟨𝟙 B, eqToHom (by rw [Strict.id_comp, hg]),
        eqToHom (strict_map_id_obj F B y₁) ≫ eqToHom hy⟩ := by
  subst hg; subst hy
  simp [ColaxLiftPreHom.id]

/-- Action of a 1-morphism `f : A₁ ⟶ A₂` on `ColaxLiftObj F A₁ ⥤ ColaxLiftObj F A₂`. -/
@[expose] def colaxLiftMap (F : StrictPseudofunctor C Cat.{v₁, u₁}) {A₁ A₂ : C} (f : A₁ ⟶ A₂) :
    ColaxLiftObj F A₁ ⥤ ColaxLiftObj F A₂ where
  obj x := ⟨x.base, x.mor ≫ f, x.elem⟩
  map {x₁ x₂} h := Quot.liftOn h
    (fun φ ↦ ColaxLiftHom.mk ⟨φ.s, (φ.cell ▷ f) ≫ eqToHom (Strict.assoc φ.s x₂.mor f), φ.hom⟩)
    (fun _ _ hr ↦ by
      cases hr with
      | mk γ α u =>
        apply colaxLiftHom_sound
        have h₂ : (⟨_, ((α ≫ (γ ▷ x₂.mor)) ▷ f) ≫ eqToHom (Strict.assoc _ x₂.mor f), u⟩ :
            ColaxLiftPreHom ⟨x₁.base, x₁.mor ≫ f, x₁.elem⟩ ⟨x₂.base, x₂.mor ≫ f, x₂.elem⟩) =
          ⟨_, ((α ▷ f) ≫ eqToHom (Strict.assoc _ x₂.mor f)) ≫
            (γ ▷ (x₂.mor ≫ f)), u⟩ := by
          refine ColaxLiftPreHom.ext_mk_rfl ?_ rfl
          rw [strict_whiskerRight_comp]
          simp only [comp_whiskerRight, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
            Category.id_comp]
        rw [h₂]
        exact ColaxLiftRel.mk
          (x₁ := ⟨x₁.base, x₁.mor ≫ f, x₁.elem⟩) (x₂ := ⟨x₂.base, x₂.mor ≫ f, x₂.elem⟩)
          γ ((α ▷ f) ≫ eqToHom (Strict.assoc _ x₂.mor f)) u)
  map_id x := by
    rcases x with ⟨B, g, y⟩
    change ColaxLiftHom.mk ⟨𝟙 B, (eqToHom (Strict.id_comp g).symm ▷ f) ≫
        eqToHom (Strict.assoc (𝟙 B) g f), eqToHom (strict_map_id_obj F B y)⟩ =
      ColaxLiftHom.mk (ColaxLiftPreHom.id (⟨B, g ≫ f, y⟩ : ColaxLiftObj F A₂))
    rw [ColaxLiftPreHom.id_mk]
    apply congrArg ColaxLiftHom.mk
    refine ColaxLiftPreHom.ext_mk_rfl' ?_ rfl
    simp [eqToHom_whiskerRight]
  map_comp {x₁ x₂ x₃} h₁ h₂ := by
    rcases x₁ with ⟨B₁, g₁, y₁⟩; rcases x₂ with ⟨B₂, g₂, y₂⟩; rcases x₃ with ⟨B₃, g₃, y₃⟩
    refine Quot.inductionOn h₁ fun ⟨s₁, c₁, u₁⟩ ↦ Quot.inductionOn h₂ fun ⟨s₂, c₂, u₂⟩ ↦ ?_
    dsimp only at s₁ c₁ u₁ s₂ c₂ u₂
    change ColaxLiftHom.mk (x₁ := (⟨B₁, g₁ ≫ f, y₁⟩ : ColaxLiftObj F A₂))
        (x₂ := ⟨B₃, g₃ ≫ f, y₃⟩) ⟨s₁ ≫ s₂,
        ((c₁ ≫ (s₁ ◁ c₂) ≫ eqToHom (Strict.assoc s₁ s₂ g₃).symm) ▷ f) ≫
          eqToHom (Strict.assoc (s₁ ≫ s₂) g₃ f),
        eqToHom (strict_map_comp_obj F s₁ s₂ y₁) ≫ (F.map s₂).toFunctor.map u₁ ≫ u₂⟩ =
      ColaxLiftHom.mk (ColaxLiftPreHom.comp
        (x₁ := (⟨B₁, g₁ ≫ f, y₁⟩ : ColaxLiftObj F A₂)) (x₂ := ⟨B₂, g₂ ≫ f, y₂⟩)
        (x₃ := ⟨B₃, g₃ ≫ f, y₃⟩)
        ⟨s₁, (c₁ ▷ f) ≫ eqToHom (Strict.assoc s₁ g₂ f), u₁⟩
        ⟨s₂, (c₂ ▷ f) ≫ eqToHom (Strict.assoc s₂ g₃ f), u₂⟩)
    rw [ColaxLiftPreHom.comp_mk]
    apply congrArg ColaxLiftHom.mk
    refine ColaxLiftPreHom.ext_mk_rfl' ?_ rfl
    simp only [comp_whiskerRight, whiskerLeft_comp, eqToHom_whiskerRight, whiskerLeft_eqToHom,
      strict_whiskerLeft_whiskerRight, Category.assoc, eqToHom_trans]

/-- Action of a 2-morphism `η : f₁ ⟶ f₂` on `colaxLiftMap F f₁ ⟶ colaxLiftMap F f₂`. -/
@[expose] def colaxLiftMap₂ (F : StrictPseudofunctor C Cat.{v₁, u₁}) {A₁ A₂ : C}
    {f₁ f₂ : A₁ ⟶ A₂} (η : f₁ ⟶ f₂) : colaxLiftMap F f₁ ⟶ colaxLiftMap F f₂ where
  app x := ColaxLiftHom.mk
    ⟨𝟙 x.base, (x.mor ◁ η) ≫ eqToHom (Strict.id_comp (x.mor ≫ f₂)).symm,
      eqToHom (strict_map_id_obj F x.base x.elem)⟩
  naturality {x₁ x₂} h := by
    rcases x₁ with ⟨B₁, g₁, y₁⟩; rcases x₂ with ⟨B₂, g₂, y₂⟩
    refine Quot.inductionOn h fun ⟨s, c, u⟩ ↦ ?_
    dsimp only at s c u
    change ColaxLiftHom.mk (ColaxLiftPreHom.comp
        (x₁ := (⟨B₁, g₁ ≫ f₁, y₁⟩ : ColaxLiftObj F A₂)) (x₂ := ⟨B₂, g₂ ≫ f₁, y₂⟩)
        (x₃ := ⟨B₂, g₂ ≫ f₂, y₂⟩)
        ⟨s, (c ▷ f₁) ≫ eqToHom (Strict.assoc s g₂ f₁), u⟩
        ⟨𝟙 B₂, (g₂ ◁ η) ≫ eqToHom (Strict.id_comp (g₂ ≫ f₂)).symm,
          eqToHom (strict_map_id_obj F B₂ y₂)⟩) =
      ColaxLiftHom.mk (ColaxLiftPreHom.comp
        (x₁ := (⟨B₁, g₁ ≫ f₁, y₁⟩ : ColaxLiftObj F A₂)) (x₂ := ⟨B₁, g₁ ≫ f₂, y₁⟩)
        (x₃ := ⟨B₂, g₂ ≫ f₂, y₂⟩)
        ⟨𝟙 B₁, (g₁ ◁ η) ≫ eqToHom (Strict.id_comp (g₁ ≫ f₂)).symm,
          eqToHom (strict_map_id_obj F B₁ y₁)⟩
        ⟨s, (c ▷ f₂) ≫ eqToHom (Strict.assoc s g₂ f₂), u⟩)
    rw [ColaxLiftPreHom.comp_mk, ColaxLiftPreHom.comp_mk]
    apply congrArg ColaxLiftHom.mk
    refine ColaxLiftPreHom.ext_mk' ((Strict.comp_id s).trans (Strict.id_comp s).symm) ?_ ?_
    · simp only [whiskerLeft_comp, whiskerLeft_eqToHom, strict_whiskerLeft_id, Category.assoc,
        eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
      have hex := Bicategory.whisker_exchange c η
      have hpe : (s ≫ g₂) ≫ f₂ = (s ≫ 𝟙 B₂) ≫ g₂ ≫ f₂ := by rw [Strict.comp_id, Strict.assoc]
      calc (c ▷ f₁) ≫ eqToHom (Strict.assoc s g₂ f₁) ≫ (s ◁ (g₂ ◁ η)) ≫
              eqToHom (by rw [Strict.comp_id])
          = (c ▷ f₁) ≫ ((s ≫ g₂) ◁ η) ≫ eqToHom hpe := by
            rw [strict_whiskerLeft_comp]
            simp only [Category.assoc, eqToHom_trans]
        _ = ((c ▷ f₁) ≫ ((s ≫ g₂) ◁ η)) ≫ eqToHom hpe := by simp only [Category.assoc]
        _ = ((g₁ ◁ η) ≫ (c ▷ f₂)) ≫ eqToHom hpe := by rw [← hex]
        _ = (g₁ ◁ η) ≫ (c ▷ f₂) ≫ eqToHom hpe := by simp only [Category.assoc]
    · simp only [strict_map_id_map, eqToHom_map, Category.assoc, eqToHom_trans_assoc,
        eqToHom_trans, eqToHom_refl, Category.comp_id]

lemma colaxLiftMap_id (F : StrictPseudofunctor C Cat.{v₁, u₁}) (A : C) :
    (colaxLiftMap F (𝟙 A)).toCatHom = 𝟙 (Cat.of (ColaxLiftObj F A)) := by
  apply Cat.ext
  change colaxLiftMap F (𝟙 A) = 𝟭 (ColaxLiftObj F A)
  refine CategoryTheory.Functor.ext
    (fun x ↦ ColaxLiftObj.ext rfl (heq_of_eq (Strict.comp_id x.mor)) HEq.rfl) ?_
  intro x₁ x₂ h
  rcases x₁ with ⟨B₁, g₁, y₁⟩; rcases x₂ with ⟨B₂, g₂, y₂⟩
  refine Quot.inductionOn h fun ⟨s, c, u⟩ ↦ ?_
  dsimp only at s c u
  change ColaxLiftHom.mk (x₁ := (⟨B₁, g₁ ≫ 𝟙 A, y₁⟩ : ColaxLiftObj F A))
      (x₂ := ⟨B₂, g₂ ≫ 𝟙 A, y₂⟩)
      ⟨s, (c ▷ 𝟙 A) ≫ eqToHom (Strict.assoc s g₂ (𝟙 A)), u⟩ =
    (eqToHom (ColaxLiftObj.ext rfl (heq_of_eq (Strict.comp_id g₁)) HEq.rfl) :
      (⟨B₁, g₁ ≫ 𝟙 A, y₁⟩ : ColaxLiftObj F A) ⟶ ⟨B₁, g₁, y₁⟩) ≫
    ColaxLiftHom.mk (x₁ := (⟨B₁, g₁, y₁⟩ : ColaxLiftObj F A)) (x₂ := ⟨B₂, g₂, y₂⟩) ⟨s, c, u⟩ ≫
    (eqToHom (ColaxLiftObj.ext rfl (heq_of_eq (Strict.comp_id g₂).symm) HEq.rfl) :
      (⟨B₂, g₂, y₂⟩ : ColaxLiftObj F A) ⟶ ⟨B₂, g₂ ≫ 𝟙 A, y₂⟩)
  rw [colaxLiftObj_eqToHom_mor (Strict.comp_id g₁),
    colaxLiftObj_eqToHom_mor (Strict.comp_id g₂).symm]
  simp only [colaxLiftHom_comp_mk, ColaxLiftPreHom.comp_mk]
  apply congrArg ColaxLiftHom.mk
  refine ColaxLiftPreHom.ext_mk' (by simp) ?_ ?_
  · simp only [strict_whiskerRight_id, strict_whiskerLeft_id, whiskerLeft_comp,
      whiskerLeft_eqToHom, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  · simp only [strict_map_id_map, eqToHom_map, Category.assoc,
      eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id]

lemma colaxLiftMap_comp (F : StrictPseudofunctor C Cat.{v₁, u₁}) {A₁ A₂ A₃ : C}
    (f : A₁ ⟶ A₂) (g : A₂ ⟶ A₃) :
    (colaxLiftMap F (f ≫ g)).toCatHom =
      (colaxLiftMap F f).toCatHom ≫ (colaxLiftMap F g).toCatHom := by
  apply Cat.ext
  change colaxLiftMap F (f ≫ g) = colaxLiftMap F f ⋙ colaxLiftMap F g
  refine CategoryTheory.Functor.ext
    (fun x ↦ ColaxLiftObj.ext rfl (heq_of_eq (Strict.assoc x.mor f g).symm) HEq.rfl) ?_
  intro x₁ x₂ h
  rcases x₁ with ⟨B₁, g₁, y₁⟩; rcases x₂ with ⟨B₂, g₂, y₂⟩
  refine Quot.inductionOn h fun ⟨s, c, u⟩ ↦ ?_
  dsimp only at s c u
  change ColaxLiftHom.mk (x₁ := (⟨B₁, g₁ ≫ (f ≫ g), y₁⟩ : ColaxLiftObj F A₃))
      (x₂ := ⟨B₂, g₂ ≫ (f ≫ g), y₂⟩)
      ⟨s, (c ▷ (f ≫ g)) ≫ eqToHom (Strict.assoc s g₂ (f ≫ g)), u⟩ =
    (eqToHom (ColaxLiftObj.ext rfl (heq_of_eq (Strict.assoc g₁ f g).symm) HEq.rfl) :
      (⟨B₁, g₁ ≫ (f ≫ g), y₁⟩ : ColaxLiftObj F A₃) ⟶ ⟨B₁, (g₁ ≫ f) ≫ g, y₁⟩) ≫
    ColaxLiftHom.mk (x₁ := (⟨B₁, (g₁ ≫ f) ≫ g, y₁⟩ : ColaxLiftObj F A₃))
      (x₂ := ⟨B₂, (g₂ ≫ f) ≫ g, y₂⟩)
      ⟨s, (((c ▷ f) ≫ eqToHom (Strict.assoc s g₂ f)) ▷ g) ≫
        eqToHom (Strict.assoc s (g₂ ≫ f) g), u⟩ ≫
    (eqToHom (ColaxLiftObj.ext rfl (heq_of_eq (Strict.assoc g₂ f g)) HEq.rfl) :
      (⟨B₂, (g₂ ≫ f) ≫ g, y₂⟩ : ColaxLiftObj F A₃) ⟶ ⟨B₂, g₂ ≫ (f ≫ g), y₂⟩)
  rw [colaxLiftObj_eqToHom_mor (Strict.assoc g₁ f g).symm,
    colaxLiftObj_eqToHom_mor (Strict.assoc g₂ f g)]
  simp only [colaxLiftHom_comp_mk, ColaxLiftPreHom.comp_mk]
  apply congrArg ColaxLiftHom.mk
  refine ColaxLiftPreHom.ext_mk' (by simp) ?_ ?_
  · simp only [strict_whiskerRight_comp, strict_whiskerLeft_id, comp_whiskerRight,
      whiskerLeft_comp, eqToHom_whiskerRight, whiskerLeft_eqToHom, Category.assoc,
      eqToHom_trans_assoc, eqToHom_trans]
  · simp only [strict_map_id_map, eqToHom_map, Category.assoc,
      eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- The colax lift strict 2-functor `F_# : C → Cat`. -/
@[expose] def colaxLiftFunctor (F : StrictPseudofunctor C Cat.{v₁, u₁}) :
    StrictPseudofunctor C Cat.{max v w v₁, max u v u₁} :=
  StrictPseudofunctor.mk''
    { obj := fun A ↦ Cat.of (ColaxLiftObj F A)
      map := fun f ↦ (colaxLiftMap F f).toCatHom
      map₂ := fun η ↦ (colaxLiftMap₂ F η).toCatHom₂
      map₂_id := fun f ↦ by
        apply Cat.Hom₂.ext; ext x
        rcases x with ⟨B, g, y⟩
        change ColaxLiftHom.mk ⟨𝟙 B, (g ◁ 𝟙 f) ≫ eqToHom (Strict.id_comp (g ≫ f)).symm,
            eqToHom (strict_map_id_obj F B y)⟩ =
          ColaxLiftHom.mk (ColaxLiftPreHom.id (⟨B, g ≫ f, y⟩ : ColaxLiftObj F _))
        rw [ColaxLiftPreHom.id_mk]
        apply congrArg ColaxLiftHom.mk
        refine ColaxLiftPreHom.ext_mk_rfl' ?_ rfl
        simp
      map₂_comp := fun η₁ η₂ ↦ by
        apply Cat.Hom₂.ext; ext x
        rcases x with ⟨B, g, y⟩
        change ColaxLiftHom.mk ⟨𝟙 B, (g ◁ (η₁ ≫ η₂)) ≫ eqToHom (Strict.id_comp (g ≫ _)).symm,
            eqToHom (strict_map_id_obj F B y)⟩ =
          ColaxLiftHom.mk (ColaxLiftPreHom.comp
            (x₁ := (⟨B, g ≫ _, y⟩ : ColaxLiftObj F _)) (x₂ := ⟨B, g ≫ _, y⟩)
            (x₃ := ⟨B, g ≫ _, y⟩)
            ⟨𝟙 B, (g ◁ η₁) ≫ eqToHom (Strict.id_comp (g ≫ _)).symm,
              eqToHom (strict_map_id_obj F B y)⟩
            ⟨𝟙 B, (g ◁ η₂) ≫ eqToHom (Strict.id_comp (g ≫ _)).symm,
              eqToHom (strict_map_id_obj F B y)⟩)
        rw [ColaxLiftPreHom.comp_mk]
        apply congrArg ColaxLiftHom.mk
        refine ColaxLiftPreHom.ext_mk' (Strict.id_comp (𝟙 B)).symm ?_ ?_
        · simp only [whiskerLeft_comp, whiskerLeft_eqToHom, strict_whiskerLeft_id,
            Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
        · simp only [strict_map_id_map, eqToHom_trans]
      map_id := colaxLiftMap_id F
      map_comp := colaxLiftMap_comp F
      map₂_whisker_left := fun {a b c} f {g g'} η ↦ by
        apply Cat.Hom₂.ext; ext x
        rcases x with ⟨B, h, y⟩
        simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.eqToHom_app]
        have h1 : (eqToHom (congrArg (fun k ↦ k.toFunctor.obj ⟨B, h, y⟩)
            (colaxLiftMap_comp F f g)) :
            (⟨B, h ≫ (f ≫ g), y⟩ : ColaxLiftObj F c) ⟶ ⟨B, (h ≫ f) ≫ g, y⟩) =
            ColaxLiftHom.mk ⟨𝟙 B, eqToHom (by rw [Strict.id_comp, Strict.assoc]),
              eqToHom (strict_map_id_obj F B y)⟩ :=
          colaxLiftObj_eqToHom_mor (Strict.assoc h f g).symm
        have h2 : (eqToHom (congrArg (fun k ↦ k.toFunctor.obj ⟨B, h, y⟩)
            (colaxLiftMap_comp F f g').symm) :
            (⟨B, (h ≫ f) ≫ g', y⟩ : ColaxLiftObj F c) ⟶ ⟨B, h ≫ (f ≫ g'), y⟩) =
            ColaxLiftHom.mk ⟨𝟙 B, eqToHom (by rw [Strict.id_comp, Strict.assoc]),
              eqToHom (strict_map_id_obj F B y)⟩ :=
          colaxLiftObj_eqToHom_mor (Strict.assoc h f g')
        change ColaxLiftHom.mk ⟨𝟙 B, (h ◁ (f ◁ η)) ≫
              eqToHom (Strict.id_comp (h ≫ (f ≫ g'))).symm,
            eqToHom (strict_map_id_obj F B y)⟩ =
          (eqToHom (congrArg (fun k ↦ k.toFunctor.obj ⟨B, h, y⟩) (colaxLiftMap_comp F f g)) :
            (⟨B, h ≫ (f ≫ g), y⟩ : ColaxLiftObj F c) ⟶ ⟨B, (h ≫ f) ≫ g, y⟩) ≫
          ColaxLiftHom.mk ⟨𝟙 B, ((h ≫ f) ◁ η) ≫ eqToHom (Strict.id_comp ((h ≫ f) ≫ g')).symm,
            eqToHom (strict_map_id_obj F B y)⟩ ≫
          (eqToHom (congrArg (fun k ↦ k.toFunctor.obj ⟨B, h, y⟩)
              (colaxLiftMap_comp F f g').symm) :
            (⟨B, (h ≫ f) ≫ g', y⟩ : ColaxLiftObj F c) ⟶ ⟨B, h ≫ (f ≫ g'), y⟩)
        rw [h1, h2]
        simp only [colaxLiftHom_comp_mk, ColaxLiftPreHom.comp_mk]
        apply congrArg ColaxLiftHom.mk
        refine ColaxLiftPreHom.ext_mk' (by simp) ?_ ?_
        · simp only [strict_whiskerLeft_id, strict_whiskerLeft_comp, whiskerLeft_comp,
            whiskerLeft_eqToHom, Category.assoc, eqToHom_trans_assoc, eqToHom_trans,
            eqToHom_refl, Category.id_comp]
        · simp [eqToHom_map]
      map₂_whisker_right := fun {a b c} {f f'} η g ↦ by
        apply Cat.Hom₂.ext; ext x
        rcases x with ⟨B, h, y⟩
        simp only [Cat.Hom₂.comp_app, Cat.whiskerRight_app, Cat.eqToHom_app]
        have h1 : (eqToHom (congrArg (fun k ↦ k.toFunctor.obj ⟨B, h, y⟩)
            (colaxLiftMap_comp F f g)) :
            (⟨B, h ≫ (f ≫ g), y⟩ : ColaxLiftObj F c) ⟶ ⟨B, (h ≫ f) ≫ g, y⟩) =
            ColaxLiftHom.mk ⟨𝟙 B, eqToHom (by rw [Strict.id_comp, Strict.assoc]),
              eqToHom (strict_map_id_obj F B y)⟩ :=
          colaxLiftObj_eqToHom_mor (Strict.assoc h f g).symm
        have h2 : (eqToHom (congrArg (fun k ↦ k.toFunctor.obj ⟨B, h, y⟩)
            (colaxLiftMap_comp F f' g).symm) :
            (⟨B, (h ≫ f') ≫ g, y⟩ : ColaxLiftObj F c) ⟶ ⟨B, h ≫ (f' ≫ g), y⟩) =
            ColaxLiftHom.mk ⟨𝟙 B, eqToHom (by rw [Strict.id_comp, Strict.assoc]),
              eqToHom (strict_map_id_obj F B y)⟩ :=
          colaxLiftObj_eqToHom_mor (Strict.assoc h f' g)
        change ColaxLiftHom.mk ⟨𝟙 B, (h ◁ (η ▷ g)) ≫
              eqToHom (Strict.id_comp (h ≫ (f' ≫ g))).symm,
            eqToHom (strict_map_id_obj F B y)⟩ =
          (eqToHom (congrArg (fun k ↦ k.toFunctor.obj ⟨B, h, y⟩) (colaxLiftMap_comp F f g)) :
            (⟨B, h ≫ (f ≫ g), y⟩ : ColaxLiftObj F c) ⟶ ⟨B, (h ≫ f) ≫ g, y⟩) ≫
          ColaxLiftHom.mk ⟨𝟙 B,
              (((h ◁ η) ≫ eqToHom (Strict.id_comp (h ≫ f')).symm) ▷ g) ≫
                eqToHom (Strict.assoc (𝟙 B) (h ≫ f') g),
            eqToHom (strict_map_id_obj F B y)⟩ ≫
          (eqToHom (congrArg (fun k ↦ k.toFunctor.obj ⟨B, h, y⟩)
              (colaxLiftMap_comp F f' g).symm) :
            (⟨B, (h ≫ f') ≫ g, y⟩ : ColaxLiftObj F c) ⟶ ⟨B, h ≫ (f' ≫ g), y⟩)
        rw [h1, h2]
        simp only [colaxLiftHom_comp_mk, ColaxLiftPreHom.comp_mk]
        apply congrArg ColaxLiftHom.mk
        refine ColaxLiftPreHom.ext_mk' (by simp) ?_ ?_
        · simp only [strict_whiskerLeft_id, strict_whiskerLeft_whiskerRight, whiskerLeft_comp,
            comp_whiskerRight, whiskerLeft_eqToHom, eqToHom_whiskerRight, Category.assoc,
            eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
        · simp [eqToHom_map] }

@[simp]
lemma colaxLiftFunctor_obj (F : StrictPseudofunctor C Cat.{v₁, u₁}) (A : C) :
    (colaxLiftFunctor F).obj A = Cat.of (ColaxLiftObj F A) := rfl

@[simp]
lemma colaxLiftFunctor_map_obj (F : StrictPseudofunctor C Cat.{v₁, u₁}) {A₁ A₂ : C}
    (f : A₁ ⟶ A₂) (x : ColaxLiftObj F A₁) :
    ((colaxLiftFunctor F).map f).toFunctor.obj x = ⟨x.base, x.mor ≫ f, x.elem⟩ := rfl

@[simp]
lemma colaxLiftFunctor_map_map_mk (F : StrictPseudofunctor C Cat.{v₁, u₁}) {A₁ A₂ : C}
    (f : A₁ ⟶ A₂) {x₁ x₂ : ColaxLiftObj F A₁} (φ : ColaxLiftPreHom x₁ x₂) :
    ((colaxLiftFunctor F).map f).toFunctor.map (ColaxLiftHom.mk φ) =
      ColaxLiftHom.mk (x₁ := ⟨x₁.base, x₁.mor ≫ f, x₁.elem⟩)
        (x₂ := ⟨x₂.base, x₂.mor ≫ f, x₂.elem⟩)
        ⟨φ.s, (φ.cell ▷ f) ≫ eqToHom (Strict.assoc φ.s x₂.mor f), φ.hom⟩ := rfl

@[simp]
lemma colaxLiftFunctor_map₂_app (F : StrictPseudofunctor C Cat.{v₁, u₁}) {A₁ A₂ : C}
    {f₁ f₂ : A₁ ⟶ A₂} (η : f₁ ⟶ f₂) (x : ColaxLiftObj F A₁) :
    ((colaxLiftFunctor F).map₂ η).toNatTrans.app x =
      ColaxLiftHom.mk (x₁ := ⟨x.base, x.mor ≫ f₁, x.elem⟩)
        (x₂ := ⟨x.base, x.mor ≫ f₂, x.elem⟩)
        ⟨𝟙 x.base, (x.mor ◁ η) ≫ eqToHom (Strict.id_comp (x.mor ≫ f₂)).symm,
          eqToHom (strict_map_id_obj F x.base x.elem)⟩ := rfl

end ColaxLift

/-! ## Colax Coend Universal Property of `F_#` -/

section ColaxCoend

variable {C : Type u} [Bicategory.{w, v} C] [Bicategory.Strict C]

attribute [local instance] uliftCategory

private abbrev colaxPtObj (F : StrictPseudofunctor C Cat.{v₁, u₁}) (A : C)
    (B₁ B₂ : C) (g : B₁ ⟶ A) (y : F.obj B₂) : HomProdCat F A B₁ B₂ :=
  (homProdUp F A B₁ B₂).obj (g, y)

private abbrev colaxPtMor (F : StrictPseudofunctor C Cat.{v₁, u₁}) (A : C)
    {B₁ B₂ : C} {g₁ g₂ : B₁ ⟶ A} {y₁ y₂ : F.obj B₂}
    (α : g₁ ⟶ g₂) (u : y₁ ⟶ y₂) :
    colaxPtObj F A B₁ B₂ g₁ y₁ ⟶ colaxPtObj F A B₁ B₂ g₂ y₂ :=
  (homProdUp F A B₁ B₂).map (α, u)

private lemma colax_prod_eqToHom_fst {D₁ : Type*} [Category D₁] {D₂ : Type*} [Category D₂]
    {a₁ a₂ : D₁} (b : D₂) (ha : a₁ = a₂) :
    (eqToHom (congrArg (fun a ↦ (a, b)) ha) : (a₁, b) ⟶ (a₂, b)) = (eqToHom ha, 𝟙 b) := by
  subst ha; rfl

private lemma colax_prod_eqToHom_snd {D₁ : Type*} [Category D₁] {D₂ : Type*} [Category D₂]
    (a : D₁) {b₁ b₂ : D₂} (hb : b₁ = b₂) :
    (eqToHom (congrArg (fun b ↦ (a, b)) hb) : (a, b₁) ⟶ (a, b₂)) = (𝟙 a, eqToHom hb) := by
  subst hb; rfl

/-- The canonical colax cowedge exhibiting `F_# A` as the colax coend of `C(-, A) × F(-)`. -/
def colaxLiftCowedge (F : StrictPseudofunctor C Cat.{v₁, u₁}) (A : C) :
    ColaxCowedge (homProdBifunctor F A) where
  pt := Cat.of (ColaxLiftObj F A)
  app B :=
    Functor.toCatHom
      (homProdDown F A B B ⋙
        ({ obj := fun p ↦ ⟨B, p.1, p.2⟩
           map := fun {p₁ p₂} h ↦ ColaxLiftHom.mk
             ⟨𝟙 B, h.1 ≫ eqToHom (Strict.id_comp p₂.1).symm,
               eqToHom (strict_map_id_obj F B p₁.2) ≫ h.2⟩
           map_id := fun p ↦ by
             apply congrArg ColaxLiftHom.mk
             change (⟨𝟙 B, 𝟙 p.1 ≫ eqToHom (Strict.id_comp p.1).symm,
                 eqToHom (strict_map_id_obj F B p.2) ≫ 𝟙 p.2⟩ :
                 ColaxLiftPreHom ⟨B, p.1, p.2⟩ ⟨B, p.1, p.2⟩) = ColaxLiftPreHom.id ⟨B, p.1, p.2⟩
             rw [ColaxLiftPreHom.id_mk]
             refine ColaxLiftPreHom.ext_mk_rfl ?_ ?_ <;> simp
           map_comp := fun h₁ h₂ ↦ by
             simp only [colaxLiftHom_comp_mk]
             apply congrArg ColaxLiftHom.mk
             rw [ColaxLiftPreHom.comp_mk]
             refine ColaxLiftPreHom.ext_mk (Strict.id_comp _).symm ?_ ?_
             · simp only [whiskerLeft_comp, whiskerLeft_eqToHom, strict_whiskerLeft_id,
                 Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
               exact Category.assoc _ _ _
             · simp only [strict_map_id_map, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
                 Category.id_comp]
               rfl } :
          ((B ⟶ A) × F.obj B) ⥤ ColaxLiftObj F A))
  cell {B₁ B₂} s :=
    NatTrans.toCatHom₂
      { app := fun p ↦ ColaxLiftHom.mk
          ⟨s, 𝟙 (s ≫ ((homProdDown F A B₂ B₁).obj p).1),
            𝟙 ((F.map s).toFunctor.obj ((homProdDown F A B₂ B₁).obj p).2)⟩
        naturality := fun {p₁ p₂} h ↦ by
          let g₁ := ((homProdDown F A B₂ B₁).obj p₁).1
          let y₁ := ((homProdDown F A B₂ B₁).obj p₁).2
          let g₂ := ((homProdDown F A B₂ B₁).obj p₂).1
          let y₂ := ((homProdDown F A B₂ B₁).obj p₂).2
          let α := ((homProdDown F A B₂ B₁).map h).1
          let u := ((homProdDown F A B₂ B₁).map h).2
          change ColaxLiftHom.mk (ColaxLiftPreHom.comp
              (x₁ := (⟨B₁, s ≫ g₁, y₁⟩ : ColaxLiftObj F A))
              (x₂ := ⟨B₁, s ≫ g₂, y₂⟩) (x₃ := ⟨B₂, g₂, (F.map s).toFunctor.obj y₂⟩)
              ⟨𝟙 B₁, (s ◁ α) ≫ eqToHom (Strict.id_comp (s ≫ g₂)).symm,
                eqToHom (strict_map_id_obj F B₁ y₁) ≫ u⟩
              ⟨s, 𝟙 (s ≫ g₂), 𝟙 _⟩) =
            ColaxLiftHom.mk (ColaxLiftPreHom.comp
              (x₁ := (⟨B₁, s ≫ g₁, y₁⟩ : ColaxLiftObj F A))
              (x₂ := ⟨B₂, g₁, (F.map s).toFunctor.obj y₁⟩)
              (x₃ := ⟨B₂, g₂, (F.map s).toFunctor.obj y₂⟩)
              ⟨s, 𝟙 (s ≫ g₁), 𝟙 _⟩
              ⟨𝟙 B₂, α ≫ eqToHom (Strict.id_comp g₂).symm,
                eqToHom (strict_map_id_obj F B₂ _ ) ≫ (F.map s).toFunctor.map u⟩)
          rw [ColaxLiftPreHom.comp_mk, ColaxLiftPreHom.comp_mk]
          apply congrArg ColaxLiftHom.mk
          refine ColaxLiftPreHom.ext_mk' ((Strict.id_comp s).trans (Strict.comp_id s).symm) ?_ ?_
          · simp only [whiskerLeft_comp, whiskerLeft_eqToHom, strict_whiskerLeft_id,
              Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
          · simp only [Functor.map_comp, strict_map_id_map, eqToHom_map, eqToHom_trans_assoc,
              eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id] }
  cell_id B := by
    apply Cat.Hom₂.ext; ext p
    let g := ((homProdDown F A B B).obj p).1
    let y := ((homProdDown F A B B).obj p).2
    simp only [Cat.eqToHom_app]
    change ColaxLiftHom.mk ⟨𝟙 B, 𝟙 (𝟙 B ≫ g), 𝟙 ((F.map (𝟙 B)).toFunctor.obj y)⟩ =
      (eqToHom (ColaxLiftObj.ext rfl (heq_of_eq (Strict.id_comp g))
          (heq_of_eq (strict_map_id_obj F B y).symm)) :
        (⟨B, 𝟙 B ≫ g, y⟩ : ColaxLiftObj F A) ⟶ ⟨B, g, (F.map (𝟙 B)).toFunctor.obj y⟩)
    rw [colaxLiftObj_eqToHom_mor_elem (Strict.id_comp g) (strict_map_id_obj F B y).symm]
    apply congrArg ColaxLiftHom.mk
    refine ColaxLiftPreHom.ext_mk_rfl' ?_ ?_ <;> simp
  cell_comp {B₁ B₂ B₃} s t := by
    apply Cat.Hom₂.ext; ext p
    let g := ((homProdDown F A B₃ B₁).obj p).1
    let y := ((homProdDown F A B₃ B₁).obj p).2
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.eqToHom_app]
    change ColaxLiftHom.mk ⟨s ≫ t, 𝟙 ((s ≫ t) ≫ g), 𝟙 ((F.map (s ≫ t)).toFunctor.obj y)⟩ =
      (eqToHom (ColaxLiftObj.ext rfl (heq_of_eq (Strict.assoc s t g)) HEq.rfl) :
        (⟨B₁, (s ≫ t) ≫ g, y⟩ : ColaxLiftObj F A) ⟶ ⟨B₁, s ≫ t ≫ g, y⟩) ≫
      ColaxLiftHom.mk (x₁ := (⟨B₁, s ≫ t ≫ g, y⟩ : ColaxLiftObj F A))
        (x₂ := ⟨B₂, t ≫ g, (F.map s).toFunctor.obj y⟩) ⟨s, 𝟙 (s ≫ t ≫ g), 𝟙 _⟩ ≫ eqToHom rfl ≫
      ColaxLiftHom.mk (x₁ := (⟨B₂, t ≫ g, (F.map s).toFunctor.obj y⟩ : ColaxLiftObj F A))
        (x₂ := ⟨B₃, g, (F.map t).toFunctor.obj ((F.map s).toFunctor.obj y)⟩)
        ⟨t, 𝟙 (t ≫ g), 𝟙 _⟩ ≫
      (eqToHom (ColaxLiftObj.ext rfl HEq.rfl (heq_of_eq (strict_map_comp_obj F s t y).symm)) :
        (⟨B₃, g, (F.map t).toFunctor.obj ((F.map s).toFunctor.obj y)⟩ : ColaxLiftObj F A) ⟶
          ⟨B₃, g, (F.map (s ≫ t)).toFunctor.obj y⟩)
    rw [colaxLiftObj_eqToHom_mor (Strict.assoc s t g),
      colaxLiftObj_eqToHom_elem (strict_map_comp_obj F s t y).symm]
    simp only [eqToHom_refl, Category.id_comp, colaxLiftHom_comp_mk, ColaxLiftPreHom.comp_mk]
    apply congrArg ColaxLiftHom.mk
    refine ColaxLiftPreHom.ext_mk' (by simp) ?_ ?_
    · simp only [whiskerLeft_eqToHom, eqToHom_trans, eqToHom_refl]
    · simp [eqToHom_map]
  cell_map₂ {B₁ B₂} {s s'} γ := by
    apply Cat.Hom₂.ext; ext p
    let g := ((homProdDown F A B₂ B₁).obj p).1
    let y := ((homProdDown F A B₂ B₁).obj p).2
    change (ColaxLiftHom.mk ⟨𝟙 B₁, (γ ▷ g) ≫ eqToHom (Strict.id_comp (s' ≫ g)).symm,
        eqToHom (strict_map_id_obj F B₁ y) ≫ 𝟙 y⟩ :
        (⟨B₁, s ≫ g, y⟩ : ColaxLiftObj F A) ⟶ ⟨B₁, s' ≫ g, y⟩) ≫
        (ColaxLiftHom.mk ⟨s', 𝟙 (s' ≫ g), 𝟙 _⟩ :
          ⟨B₁, s' ≫ g, y⟩ ⟶ ⟨B₂, g, (F.map s').toFunctor.obj y⟩) =
      (ColaxLiftHom.mk ⟨s, 𝟙 (s ≫ g), 𝟙 _⟩ :
        ⟨B₁, s ≫ g, y⟩ ⟶ ⟨B₂, g, (F.map s).toFunctor.obj y⟩) ≫
        (ColaxLiftHom.mk ⟨𝟙 B₂, 𝟙 g ≫ eqToHom (Strict.id_comp g).symm,
          eqToHom (strict_map_id_obj F B₂ _) ≫ (F.map₂ γ).toNatTrans.app y⟩ :
          ⟨B₂, g, (F.map s).toFunctor.obj y⟩ ⟶ ⟨B₂, g, (F.map s').toFunctor.obj y⟩)
    simp only [colaxLiftHom_comp_mk]
    have h₁ : ColaxLiftPreHom.comp
        (x₁ := ⟨B₁, s ≫ g, y⟩) (x₂ := ⟨B₁, s' ≫ g, y⟩)
        (x₃ := ⟨B₂, g, (F.map s').toFunctor.obj y⟩)
        ⟨𝟙 B₁, (γ ▷ g) ≫ eqToHom (Strict.id_comp (s' ≫ g)).symm,
          eqToHom (strict_map_id_obj F B₁ y) ≫ 𝟙 y⟩
        ⟨s', 𝟙 (s' ≫ g), 𝟙 _⟩ =
        ⟨s', 𝟙 (s ≫ g) ≫ (γ ▷ g), 𝟙 ((F.map s').toFunctor.obj y)⟩ := by
      rw [ColaxLiftPreHom.comp_mk]
      refine ColaxLiftPreHom.ext_mk (Strict.id_comp s') ?_ ?_
      · simp
      · simp [eqToHom_map]
    have h₂ : ColaxLiftPreHom.comp
        (x₁ := ⟨B₁, s ≫ g, y⟩) (x₂ := ⟨B₂, g, (F.map s).toFunctor.obj y⟩)
        (x₃ := ⟨B₂, g, (F.map s').toFunctor.obj y⟩)
        ⟨s, 𝟙 (s ≫ g), 𝟙 _⟩
        ⟨𝟙 B₂, 𝟙 g ≫ eqToHom (Strict.id_comp g).symm,
          eqToHom (strict_map_id_obj F B₂ _) ≫ (F.map₂ γ).toNatTrans.app y⟩ =
        ⟨s, 𝟙 (s ≫ g), (F.map₂ γ).toNatTrans.app y ≫ 𝟙 ((F.map s').toFunctor.obj y)⟩ := by
      rw [ColaxLiftPreHom.comp_mk]
      refine ColaxLiftPreHom.ext_mk (Strict.comp_id s) ?_ ?_
      · simp [whiskerLeft_eqToHom]
      · simp [strict_map_id_map]
    rw [h₁, h₂]
    exact (colaxLiftHom_sound
      (ColaxLiftRel.mk (x₁ := ⟨B₁, s ≫ g, y⟩) (x₂ := ⟨B₂, g, (F.map s').toFunctor.obj y⟩)
        γ (𝟙 (s ≫ g)) (𝟙 ((F.map s').toFunctor.obj y)))).symm

private lemma colaxCowedge_cell_id_app {S : StrictBifunctor C Cat.{v₂, u₂}} (ω : ColaxCowedge S)
    (B : C) (p : S.obj B B) :
    (ω.cell (𝟙 B)).toNatTrans.app p =
      eqToHom (congrArg (fun (k : S.obj B B ⟶ ω.pt) ↦ k.toFunctor.obj p)
        (show S.mapL (𝟙 B) B ≫ ω.app B = S.mapR B (𝟙 B) ≫ ω.app B by
          rw [S.mapL_id, S.mapR_id])) := by
  have h := congrArg (fun θ ↦ θ.toNatTrans.app p) (ω.cell_id B)
  simpa only [Cat.eqToHom_app] using h

private lemma colaxCowedge_cell_comp_app {S : StrictBifunctor C Cat.{v₂, u₂}} (ω : ColaxCowedge S)
    {B₁ B₂ B₃ : C} (s : B₁ ⟶ B₂) (t : B₂ ⟶ B₃) (p : S.obj B₃ B₁) :
    (ω.cell (s ≫ t)).toNatTrans.app p =
      eqToHom (congrArg (fun (k : S.obj B₃ B₁ ⟶ ω.pt) ↦ k.toFunctor.obj p)
        (show S.mapL (s ≫ t) B₁ ≫ ω.app B₁ = S.mapL t B₁ ≫ (S.mapL s B₁ ≫ ω.app B₁) by
          rw [S.mapL_comp, Strict.assoc])) ≫
        (ω.cell s).toNatTrans.app ((S.mapL t B₁).toFunctor.obj p) ≫
        eqToHom (congrArg (fun (k : S.obj B₃ B₁ ⟶ ω.pt) ↦ k.toFunctor.obj p)
          (show S.mapL t B₁ ≫ (S.mapR B₂ s ≫ ω.app B₂) =
              S.mapR B₃ s ≫ (S.mapL t B₂ ≫ ω.app B₂) by
            rw [← Strict.assoc, ← S.mapL_mapR_comm, Strict.assoc])) ≫
        (ω.cell t).toNatTrans.app ((S.mapR B₃ s).toFunctor.obj p) ≫
        eqToHom (congrArg (fun (k : S.obj B₃ B₁ ⟶ ω.pt) ↦ k.toFunctor.obj p)
          (show S.mapR B₃ s ≫ (S.mapR B₃ t ≫ ω.app B₃) = S.mapR B₃ (s ≫ t) ≫ ω.app B₃ by
            rw [← Strict.assoc, ← S.mapR_comp])) := by
  have h := congrArg (fun θ ↦ θ.toNatTrans.app p) (ω.cell_comp s t)
  simpa only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.eqToHom_app] using h

private lemma colax_cat_map_id_aux {D : Type*} [Category D] {X Y Z : D}
    {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ X} {e₁ : X = Y} {e₂ : Y = Z} {e₃ : Z = X}
    (hf : f = eqToHom e₁) (hg : g = eqToHom e₂) (hh : h = eqToHom e₃) :
    f ≫ g ≫ h = 𝟙 X := by
  subst e₁; subst e₂; rw [hf, hg, hh]; simp

private lemma colax_cat_comm_aux {D : Type*} [Category D] {X Y Y' Y'' Z : D}
    {L : X ⟶ Y'} {M : Y' ⟶ Y''} {R : Y'' ⟶ Z} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
    {e₁ : Y = Y'} {e₂ : Y' = Y''} {e₃ : Y'' = Y}
    (hL : L = f ≫ eqToHom e₁) (hM : M = eqToHom e₂) (hR : R = eqToHom e₃ ≫ g)
    (hfg : f ≫ g = h) :
    L ≫ M ≫ R = eqToHom rfl ≫ h ≫ eqToHom rfl := by
  subst e₁; subst e₂; rw [hL, hM, hR]; simp [hfg]

private lemma colax_cat_map_comp_aux {D : Type*} [Category D]
    {A₀ A₁ A₂ A₂' B₀ B₁ B₂ B₃ C₁ C₁' C₂ C₃ : D}
    {L : A₀ ⟶ A₂'} {M : A₂' ⟶ C₁'} {R : C₁' ⟶ C₃}
    {f₁ : A₀ ⟶ A₁} {f₂ : A₁ ⟶ A₂} {e₁ : A₂ = A₂'} {e₁' : A₂' = A₂}
    {c₁ : A₂ ⟶ B₁} {c₁' : A₁ ⟶ B₀} {g₁ : B₀ ⟶ B₁} {g₂ : B₀ ⟶ B₂}
    {g₃ : B₂ ⟶ B₃} {g₄ : B₁ ⟶ B₃} {c₂ : B₁ ⟶ C₁} {c₂' : B₃ ⟶ C₂}
    {e₂ : C₁ = C₁'} {e₂' : C₁' = C₁} {k₁ : C₁ ⟶ C₂} {k₂ : C₂ ⟶ C₃}
    (hL : L = f₁ ≫ f₂ ≫ eqToHom e₁)
    (hM : M = eqToHom e₁' ≫ c₁ ≫ eqToHom rfl ≫ c₂ ≫ eqToHom e₂)
    (hR : R = eqToHom e₂' ≫ k₁ ≫ k₂)
    (hnat1 : f₂ ≫ c₁ = c₁' ≫ g₁) (hmid : g₂ ≫ g₃ = g₁ ≫ g₄)
    (hnat2 : g₄ ≫ c₂' = c₂ ≫ k₁) :
    L ≫ M ≫ R = (f₁ ≫ c₁' ≫ g₂) ≫ (g₃ ≫ c₂' ≫ k₂) := by
  subst e₁; subst e₂; rw [hL, hM, hR]
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc]
  rw [← Category.assoc f₂ c₁, hnat1, Category.assoc, ← Category.assoc g₂ g₃, hmid, Category.assoc,
    ← Category.assoc g₄ c₂', hnat2, Category.assoc]

private lemma colax_cat_hom₂_comm_cell_app {D₁ D₂ D₃ : Cat.{v', u'}} {f₁ f₂ : D₁ ⟶ D₂}
    {g₁ g₂ : D₁ ⟶ D₃} {m : D₂ ⟶ D₃} {η : f₁ ⟶ f₂} {θ : g₁ ⟶ g₂}
    {h₁ : f₁ ≫ m = g₁} {h₂ : g₂ = f₂ ≫ m}
    (hc : η ▷ m = eqToHom h₁ ≫ θ ≫ eqToHom h₂) (p : D₁) :
    m.toFunctor.map (η.toNatTrans.app p) =
      eqToHom (congrArg (fun k ↦ k.toFunctor.obj p) h₁) ≫ θ.toNatTrans.app p ≫
        eqToHom (congrArg (fun k ↦ k.toFunctor.obj p) h₂) := by
  have h := congrArg (fun α ↦ α.toNatTrans.app p) hc
  simpa only [Cat.whiskerRight_app, Cat.Hom₂.comp_app, Cat.eqToHom_app] using h

private noncomputable def colaxLiftUniversalFun (F : StrictPseudofunctor C Cat.{v₁, u₁}) (A : C)
    (ω : ColaxCowedge (homProdBifunctor F A)) : ColaxLiftObj F A ⥤ ω.pt where
  obj x := (ω.app x.base).toFunctor.obj (colaxPtObj F A x.base x.base x.mor x.elem)
  map {x₁ x₂} h := Quot.liftOn h
    (fun φ ↦
      (ω.app x₁.base).toFunctor.map (colaxPtMor F A φ.cell (𝟙 x₁.elem)) ≫
        (ω.cell φ.s).toNatTrans.app (colaxPtObj F A x₂.base x₁.base x₂.mor x₁.elem) ≫
        (ω.app x₂.base).toFunctor.map (colaxPtMor F A (𝟙 x₂.mor) φ.hom))
    (fun _ _ hr ↦ by
      cases hr with
      | mk γ α u =>
        have h2 := congrArg
          (fun θ ↦ θ.toNatTrans.app (colaxPtObj F A x₂.base x₁.base x₂.mor x₁.elem))
          (ω.cell_map₂ γ)
        change (ω.app x₁.base).toFunctor.map (colaxPtMor F A (γ ▷ x₂.mor) (𝟙 x₁.elem)) ≫
            (ω.cell _).toNatTrans.app (colaxPtObj F A x₂.base x₁.base x₂.mor x₁.elem) =
          (ω.cell _).toNatTrans.app (colaxPtObj F A x₂.base x₁.base x₂.mor x₁.elem) ≫
            (ω.app x₂.base).toFunctor.map
              (colaxPtMor F A (𝟙 x₂.mor) ((F.map₂ γ).toNatTrans.app x₁.elem)) at h2
        have hL : colaxPtMor F A (α ≫ (γ ▷ x₂.mor)) (𝟙 x₁.elem) =
            colaxPtMor F A α (𝟙 x₁.elem) ≫ colaxPtMor F A (γ ▷ x₂.mor) (𝟙 x₁.elem) := by
          dsimp only [colaxPtMor]; rw [← Functor.map_comp]
          exact congrArg (homProdUp F A x₁.base x₁.base).map (Prod.ext rfl (by simp))
        have hR : colaxPtMor F A (𝟙 x₂.mor) ((F.map₂ γ).toNatTrans.app x₁.elem ≫ u) =
            colaxPtMor F A (𝟙 x₂.mor) ((F.map₂ γ).toNatTrans.app x₁.elem) ≫
              colaxPtMor F A (𝟙 x₂.mor) u := by
          dsimp only [colaxPtMor]; rw [← Functor.map_comp]
          exact congrArg (homProdUp F A x₂.base x₂.base).map (Prod.ext (by simp) rfl)
        have hL' := (congrArg (ω.app x₁.base).toFunctor.map hL).trans (Functor.map_comp _ _ _)
        have hR' := (congrArg (ω.app x₂.base).toFunctor.map hR).trans (Functor.map_comp _ _ _)
        have hmid := ((congrArg (_ ≫ ·) hR').trans (Category.assoc _ _ _).symm).trans
          ((congrArg (· ≫ _) h2.symm).trans (Category.assoc _ _ _))
        exact ((congrArg (_ ≫ ·) hmid).trans (Category.assoc _ _ _).symm).trans
          (congrArg (· ≫ _) hL'.symm))
  map_id x := by
    have hid := colaxCowedge_cell_id_app ω x.base (colaxPtObj F A x.base x.base x.mor x.elem)
    have hFst : colaxPtMor F A (eqToHom (Strict.id_comp x.mor).symm) (𝟙 x.elem) =
        eqToHom (congrArg (fun g' ↦ colaxPtObj F A x.base x.base g' x.elem)
          (Strict.id_comp x.mor).symm) := by
      dsimp only [colaxPtMor, colaxPtObj]; rw [← colax_prod_eqToHom_fst, eqToHom_map]
    have hSnd : colaxPtMor F A (𝟙 x.mor) (eqToHom (strict_map_id_obj F x.base x.elem)) =
        eqToHom (congrArg (fun y' ↦ colaxPtObj F A x.base x.base x.mor y')
          (strict_map_id_obj F x.base x.elem)) := by
      dsimp only [colaxPtMor, colaxPtObj]; rw [← colax_prod_eqToHom_snd, eqToHom_map]
    have h1 := (congrArg (ω.app x.base).toFunctor.map hFst).trans (eqToHom_map _ _)
    have h2 := (congrArg (ω.app x.base).toFunctor.map hSnd).trans (eqToHom_map _ _)
    exact colax_cat_map_id_aux h1 hid h2
  map_comp {x₁ x₂ x₃} h₁ h₂ :=
    Quot.inductionOn h₁ fun φ ↦ Quot.inductionOn h₂ fun ψ ↦ by
      have hcomp := colaxCowedge_cell_comp_app ω φ.s ψ.s
        (colaxPtObj F A x₃.base x₁.base x₃.mor x₁.elem)
      change (ω.cell (φ.s ≫ ψ.s)).toNatTrans.app (colaxPtObj F A x₃.base x₁.base x₃.mor x₁.elem) =
        eqToHom (congrArg (fun g' ↦ (ω.app x₁.base).toFunctor.obj
            (colaxPtObj F A x₁.base x₁.base g' x₁.elem)) (Strict.assoc φ.s ψ.s x₃.mor)) ≫
          (ω.cell φ.s).toNatTrans.app
            (colaxPtObj F A x₂.base x₁.base (ψ.s ≫ x₃.mor) x₁.elem) ≫
          eqToHom rfl ≫
          (ω.cell ψ.s).toNatTrans.app
            (colaxPtObj F A x₃.base x₂.base x₃.mor ((F.map φ.s).toFunctor.obj x₁.elem)) ≫
          eqToHom (congrArg (fun y' ↦ (ω.app x₃.base).toFunctor.obj
            (colaxPtObj F A x₃.base x₃.base x₃.mor y'))
            (strict_map_comp_obj F φ.s ψ.s x₁.elem).symm) at hcomp
      have hnat1 : (ω.app x₁.base).toFunctor.map (colaxPtMor F A (φ.s ◁ ψ.cell) (𝟙 x₁.elem)) ≫
            (ω.cell φ.s).toNatTrans.app
              (colaxPtObj F A x₂.base x₁.base (ψ.s ≫ x₃.mor) x₁.elem) =
          (ω.cell φ.s).toNatTrans.app (colaxPtObj F A x₂.base x₁.base x₂.mor x₁.elem) ≫
            (ω.app x₂.base).toFunctor.map
              (colaxPtMor F A ψ.cell (𝟙 ((F.map φ.s).toFunctor.obj x₁.elem))) := by
        have hn := (ω.cell φ.s).toNatTrans.naturality (colaxPtMor F A ψ.cell (𝟙 x₁.elem))
        change (ω.app x₁.base).toFunctor.map (colaxPtMor F A (φ.s ◁ ψ.cell) (𝟙 x₁.elem)) ≫
            (ω.cell φ.s).toNatTrans.app
              (colaxPtObj F A x₂.base x₁.base (ψ.s ≫ x₃.mor) x₁.elem) =
          (ω.cell φ.s).toNatTrans.app (colaxPtObj F A x₂.base x₁.base x₂.mor x₁.elem) ≫
            (ω.app x₂.base).toFunctor.map
              (colaxPtMor F A ψ.cell ((F.map φ.s).toFunctor.map (𝟙 x₁.elem))) at hn
        exact hn.trans (congrArg (_ ≫ ·) (congrArg (ω.app x₂.base).toFunctor.map
          (congrArg (colaxPtMor F A ψ.cell) ((F.map φ.s).toFunctor.map_id x₁.elem))))
      have hnat2 : (ω.app x₂.base).toFunctor.map (colaxPtMor F A (𝟙 (ψ.s ≫ x₃.mor)) φ.hom) ≫
            (ω.cell ψ.s).toNatTrans.app (colaxPtObj F A x₃.base x₂.base x₃.mor x₂.elem) =
          (ω.cell ψ.s).toNatTrans.app
              (colaxPtObj F A x₃.base x₂.base x₃.mor ((F.map φ.s).toFunctor.obj x₁.elem)) ≫
            (ω.app x₃.base).toFunctor.map
              (colaxPtMor F A (𝟙 x₃.mor) ((F.map ψ.s).toFunctor.map φ.hom)) := by
        have hn := (ω.cell ψ.s).toNatTrans.naturality (colaxPtMor F A (𝟙 x₃.mor) φ.hom)
        change (ω.app x₂.base).toFunctor.map (colaxPtMor F A (ψ.s ◁ 𝟙 x₃.mor) φ.hom) ≫
            (ω.cell ψ.s).toNatTrans.app (colaxPtObj F A x₃.base x₂.base x₃.mor x₂.elem) =
          (ω.cell ψ.s).toNatTrans.app
              (colaxPtObj F A x₃.base x₂.base x₃.mor ((F.map φ.s).toFunctor.obj x₁.elem)) ≫
            (ω.app x₃.base).toFunctor.map
              (colaxPtMor F A (𝟙 x₃.mor) ((F.map ψ.s).toFunctor.map φ.hom)) at hn
        exact (congrArg (· ≫ _) (congrArg (ω.app x₂.base).toFunctor.map
          (congrArg (fun α ↦ colaxPtMor F A α φ.hom) (whiskerLeft_id ψ.s x₃.mor).symm))).trans hn
      have hL1 : colaxPtMor F A
            (φ.cell ≫ (φ.s ◁ ψ.cell) ≫ eqToHom (Strict.assoc φ.s ψ.s x₃.mor).symm) (𝟙 x₁.elem) =
          colaxPtMor F A φ.cell (𝟙 x₁.elem) ≫
          colaxPtMor F A (φ.s ◁ ψ.cell) (𝟙 x₁.elem) ≫
          eqToHom (congrArg (fun g' ↦ colaxPtObj F A x₁.base x₁.base g' x₁.elem)
            (Strict.assoc φ.s ψ.s x₃.mor).symm) := by
        have hE : colaxPtMor F A (eqToHom (Strict.assoc φ.s ψ.s x₃.mor).symm) (𝟙 x₁.elem) =
            eqToHom (congrArg (fun g' ↦ colaxPtObj F A x₁.base x₁.base g' x₁.elem)
              (Strict.assoc φ.s ψ.s x₃.mor).symm) := by
          dsimp only [colaxPtMor, colaxPtObj]; rw [← colax_prod_eqToHom_fst, eqToHom_map]
        rw [← hE]; dsimp only [colaxPtMor]; rw [← Functor.map_comp, ← Functor.map_comp]
        exact congrArg (homProdUp F A x₁.base x₁.base).map (Prod.ext rfl (by simp))
      have hR1 : colaxPtMor F A (𝟙 x₃.mor)
            (eqToHom (strict_map_comp_obj F φ.s ψ.s x₁.elem) ≫
              (F.map ψ.s).toFunctor.map φ.hom ≫ ψ.hom) =
          eqToHom (congrArg (fun y' ↦ colaxPtObj F A x₃.base x₃.base x₃.mor y')
            (strict_map_comp_obj F φ.s ψ.s x₁.elem)) ≫
          colaxPtMor F A (𝟙 x₃.mor) ((F.map ψ.s).toFunctor.map φ.hom) ≫
          colaxPtMor F A (𝟙 x₃.mor) ψ.hom := by
        have hE : colaxPtMor F A (𝟙 x₃.mor) (eqToHom (strict_map_comp_obj F φ.s ψ.s x₁.elem)) =
            eqToHom (congrArg (fun y' ↦ colaxPtObj F A x₃.base x₃.base x₃.mor y')
              (strict_map_comp_obj F φ.s ψ.s x₁.elem)) := by
          dsimp only [colaxPtMor, colaxPtObj]; rw [← colax_prod_eqToHom_snd, eqToHom_map]
        rw [← hE]; dsimp only [colaxPtMor]; rw [← Functor.map_comp, ← Functor.map_comp]
        exact congrArg (homProdUp F A x₃.base x₃.base).map (Prod.ext (by simp) rfl)
      have hmid : colaxPtMor F A (𝟙 x₂.mor) φ.hom ≫ colaxPtMor F A ψ.cell (𝟙 x₂.elem) =
          colaxPtMor F A ψ.cell (𝟙 ((F.map φ.s).toFunctor.obj x₁.elem)) ≫
            colaxPtMor F A (𝟙 (ψ.s ≫ x₃.mor)) φ.hom := by
        dsimp only [colaxPtMor]; rw [← Functor.map_comp, ← Functor.map_comp]
        exact congrArg (homProdUp F A x₂.base x₂.base).map (Prod.ext (by simp) (by simp))
      have hL' := (congrArg (ω.app x₁.base).toFunctor.map hL1).trans
        ((Functor.map_comp _ _ _).trans (congrArg (_ ≫ ·)
          ((Functor.map_comp _ _ _).trans (congrArg (_ ≫ ·) (eqToHom_map _ _)))))
      have hR' := (congrArg (ω.app x₃.base).toFunctor.map hR1).trans
        ((Functor.map_comp _ _ _).trans ((congrArg (· ≫ _) (eqToHom_map _ _)).trans
          (congrArg (_ ≫ ·) (Functor.map_comp _ _ _))))
      have hmid' := (Functor.map_comp _ _ _).symm.trans
        ((congrArg (ω.app x₂.base).toFunctor.map hmid).trans (Functor.map_comp _ _ _))
      exact colax_cat_map_comp_aux hL' hcomp hR' hnat1 hmid' hnat2

private lemma colaxLift_universal_comm (F : StrictPseudofunctor C Cat.{v₁, u₁}) (A : C)
    (ω : ColaxCowedge (homProdBifunctor F A)) (B : C) :
    (colaxLiftCowedge F A).app B ≫ ((colaxLiftUniversalFun F A ω).toCatHom :
      (colaxLiftCowedge F A).pt ⟶ ω.pt) = ω.app B := by
  apply Cat.ext
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun {p₁ p₂} h ↦ ?_
  let g₂ := ((homProdDown F A B B).obj p₂).1
  let y₁ := ((homProdDown F A B B).obj p₁).2
  change (ω.app B).toFunctor.map
      (colaxPtMor F A (((homProdDown F A B B).map h).1 ≫ eqToHom (Strict.id_comp g₂).symm)
        (𝟙 y₁)) ≫
      (ω.cell (𝟙 B)).toNatTrans.app (colaxPtObj F A B B g₂ y₁) ≫
      (ω.app B).toFunctor.map
        (colaxPtMor F A (𝟙 g₂)
          (eqToHom (strict_map_id_obj F B y₁) ≫ ((homProdDown F A B B).map h).2)) =
    eqToHom rfl ≫ (ω.app B).toFunctor.map h ≫ eqToHom rfl
  have h₁ : colaxPtMor F A (((homProdDown F A B B).map h).1 ≫ eqToHom (Strict.id_comp g₂).symm)
        (𝟙 y₁) =
      colaxPtMor F A ((homProdDown F A B B).map h).1 (𝟙 y₁) ≫
        eqToHom (congrArg (fun g' ↦ colaxPtObj F A B B g' y₁) (Strict.id_comp g₂).symm) := by
    have hE : colaxPtMor F A (eqToHom (Strict.id_comp g₂).symm) (𝟙 y₁) =
        eqToHom (congrArg (fun g' ↦ colaxPtObj F A B B g' y₁) (Strict.id_comp g₂).symm) := by
      dsimp only [colaxPtMor, colaxPtObj]; rw [← colax_prod_eqToHom_fst, eqToHom_map]
    rw [← hE]; dsimp only [colaxPtMor]; rw [← Functor.map_comp]
    exact congrArg (homProdUp F A B B).map (Prod.ext rfl (by simp))
  have h₂ : colaxPtMor F A (𝟙 g₂)
        (eqToHom (strict_map_id_obj F B y₁) ≫ ((homProdDown F A B B).map h).2) =
      eqToHom (congrArg (fun y' ↦ colaxPtObj F A B B g₂ y') (strict_map_id_obj F B y₁)) ≫
        colaxPtMor F A (𝟙 g₂) ((homProdDown F A B B).map h).2 := by
    have hE : colaxPtMor F A (𝟙 g₂) (eqToHom (strict_map_id_obj F B y₁)) =
        eqToHom (congrArg (fun y' ↦ colaxPtObj F A B B g₂ y') (strict_map_id_obj F B y₁)) := by
      dsimp only [colaxPtMor, colaxPtObj]; rw [← colax_prod_eqToHom_snd, eqToHom_map]
    rw [← hE]; dsimp only [colaxPtMor]; rw [← Functor.map_comp]
    exact congrArg (homProdUp F A B B).map (Prod.ext (by simp) rfl)
  have hcomp : colaxPtMor F A ((homProdDown F A B B).map h).1 (𝟙 y₁) ≫
        colaxPtMor F A (𝟙 g₂) ((homProdDown F A B B).map h).2 = h := by
    dsimp only [colaxPtMor]; rw [← Functor.map_comp]
    have hp : ((((homProdDown F A B B).map h).1, 𝟙 y₁) :
          (((homProdDown F A B B).obj p₁).1, y₁) ⟶ (g₂, y₁)) ≫
        (𝟙 g₂, ((homProdDown F A B B).map h).2) = (homProdDown F A B B).map h :=
      Prod.ext (Category.comp_id _) (Category.id_comp _)
    rw [hp]; rfl
  have h1' := (congrArg (ω.app B).toFunctor.map h₁).trans
    ((Functor.map_comp _ _ _).trans (congrArg (_ ≫ ·) (eqToHom_map _ _)))
  have h2' := (congrArg (ω.app B).toFunctor.map h₂).trans
    ((Functor.map_comp _ _ _).trans (congrArg (· ≫ _) (eqToHom_map _ _)))
  have h3' := (Functor.map_comp _ _ _).symm.trans (congrArg (ω.app B).toFunctor.map hcomp)
  exact colax_cat_comm_aux h1' (colaxCowedge_cell_id_app ω B (colaxPtObj F A B B g₂ y₁)) h2' h3'

private lemma colaxLift_universal_comm_cell (F : StrictPseudofunctor C Cat.{v₁, u₁}) (A : C)
    (ω : ColaxCowedge (homProdBifunctor F A)) {B₁ B₂ : C} (s : B₁ ⟶ B₂) :
    (colaxLiftCowedge F A).cell s ▷ ((colaxLiftUniversalFun F A ω).toCatHom :
        (colaxLiftCowedge F A).pt ⟶ ω.pt) =
      eqToHom (by
          let u : (colaxLiftCowedge F A).pt ⟶ ω.pt := (colaxLiftUniversalFun F A ω).toCatHom
          exact (Strict.assoc _ _ u).trans (congrArg _ (colaxLift_universal_comm F A ω B₁))) ≫
        ω.cell s ≫
        eqToHom (by
          let u : (colaxLiftCowedge F A).pt ⟶ ω.pt := (colaxLiftUniversalFun F A ω).toCatHom
          exact ((Strict.assoc _ _ u).trans
            (congrArg _ (colaxLift_universal_comm F A ω B₂))).symm) := by
  apply Cat.Hom₂.ext; ext p
  simp only [Cat.Hom₂.comp_app, Cat.eqToHom_app]
  let g := ((homProdDown F A B₂ B₁).obj p).1
  let y := ((homProdDown F A B₂ B₁).obj p).2
  change (ω.app B₁).toFunctor.map (colaxPtMor F A (𝟙 (s ≫ g)) (𝟙 y)) ≫
      (ω.cell s).toNatTrans.app (colaxPtObj F A B₂ B₁ g y) ≫
      (ω.app B₂).toFunctor.map (colaxPtMor F A (𝟙 g) (𝟙 ((F.map s).toFunctor.obj y))) =
    eqToHom rfl ≫ (ω.cell s).toNatTrans.app (colaxPtObj F A B₂ B₁ g y) ≫ eqToHom rfl
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  have h1 : (ω.app B₁).toFunctor.map (colaxPtMor F A (𝟙 (s ≫ g)) (𝟙 y)) = 𝟙 _ :=
    (congrArg (ω.app B₁).toFunctor.map ((homProdUp F A B₁ B₁).map_id (s ≫ g, y))).trans
      (CategoryTheory.Functor.map_id _ _)
  have h2 : (ω.app B₂).toFunctor.map
      (colaxPtMor F A (𝟙 g) (𝟙 ((F.map s).toFunctor.obj y))) = 𝟙 _ :=
    (congrArg (ω.app B₂).toFunctor.map
      ((homProdUp F A B₂ B₂).map_id (g, (F.map s).toFunctor.obj y))).trans
      (CategoryTheory.Functor.map_id _ _)
  exact ((congrArg (· ≫ _) h1).trans (Category.id_comp _)).trans
    ((congrArg (_ ≫ ·) h2).trans (Category.comp_id _))

private lemma colaxLift_universal_uniq (F : StrictPseudofunctor C Cat.{v₁, u₁}) (A : C)
    (ω : ColaxCowedge (homProdBifunctor F A))
    (m : ColaxCowedgeHom (colaxLiftCowedge F A) ω) :
    m = ⟨(colaxLiftUniversalFun F A ω).toCatHom,
      colaxLift_universal_comm F A ω, colaxLift_universal_comm_cell F A ω⟩ := by
  apply ColaxCowedgeHom.ext; apply Cat.ext
  have hobj : ∀ x : ColaxLiftObj F A,
      m.hom.toFunctor.obj x =
        (ω.app x.base).toFunctor.obj (colaxPtObj F A x.base x.base x.mor x.elem) := fun x ↦
    congrArg (fun k ↦ k.toFunctor.obj (colaxPtObj F A x.base x.base x.mor x.elem))
      (m.comm x.base)
  have hfac : ∀ {x₁ x₂ : ColaxLiftObj F A} (φ : ColaxLiftPreHom x₁ x₂),
      ColaxLiftHom.mk φ =
        ((colaxLiftCowedge F A).app x₁.base).toFunctor.map
            (colaxPtMor F A φ.cell (𝟙 x₁.elem)) ≫
          ((colaxLiftCowedge F A).cell φ.s).toNatTrans.app
            (colaxPtObj F A x₂.base x₁.base x₂.mor x₁.elem) ≫
          ((colaxLiftCowedge F A).app x₂.base).toFunctor.map
            (colaxPtMor F A (𝟙 x₂.mor) φ.hom) := by
    intro x₁ x₂ φ
    change ColaxLiftHom.mk φ =
      (ColaxLiftHom.mk ⟨𝟙 x₁.base, φ.cell ≫ eqToHom (Strict.id_comp (φ.s ≫ x₂.mor)).symm,
          eqToHom (strict_map_id_obj F x₁.base x₁.elem) ≫ 𝟙 x₁.elem⟩ :
        x₁ ⟶ ⟨x₁.base, φ.s ≫ x₂.mor, x₁.elem⟩) ≫
      (ColaxLiftHom.mk ⟨φ.s, 𝟙 (φ.s ≫ x₂.mor), 𝟙 _⟩ :
        ⟨x₁.base, φ.s ≫ x₂.mor, x₁.elem⟩ ⟶
          ⟨x₂.base, x₂.mor, (F.map φ.s).toFunctor.obj x₁.elem⟩) ≫
      (ColaxLiftHom.mk ⟨𝟙 x₂.base, 𝟙 x₂.mor ≫ eqToHom (Strict.id_comp x₂.mor).symm,
          eqToHom (strict_map_id_obj F x₂.base _) ≫ φ.hom⟩ :
        ⟨x₂.base, x₂.mor, (F.map φ.s).toFunctor.obj x₁.elem⟩ ⟶ x₂)
    apply congrArg ColaxLiftHom.mk
    rw [ColaxLiftPreHom.comp_mk, ColaxLiftPreHom.comp_mk]
    refine ColaxLiftPreHom.ext_mk' (by simp) ?_ ?_
    · simp [whiskerLeft_eqToHom]
    · simp [strict_map_id_map, eqToHom_map]
  refine CategoryTheory.Functor.ext hobj ?_
  intro (x₁ : ColaxLiftObj F A) (x₂ : ColaxLiftObj F A) h
  refine Quot.inductionOn h fun φ ↦ ?_
  have h1 : m.hom.toFunctor.map (ColaxLiftHom.mk φ) =
      m.hom.toFunctor.map
        (((colaxLiftCowedge F A).app x₁.base).toFunctor.map
          (colaxPtMor F A φ.cell (𝟙 x₁.elem))) ≫
      m.hom.toFunctor.map
        (((colaxLiftCowedge F A).cell φ.s).toNatTrans.app
          (colaxPtObj F A x₂.base x₁.base x₂.mor x₁.elem)) ≫
      m.hom.toFunctor.map
        (((colaxLiftCowedge F A).app x₂.base).toFunctor.map
          (colaxPtMor F A (𝟙 x₂.mor) φ.hom)) := by
    rw [hfac φ]
    exact (m.hom.toFunctor.map_comp _ _).trans (congrArg (_ ≫ ·) (m.hom.toFunctor.map_comp _ _))
  have hm1 : m.hom.toFunctor.map
      (((colaxLiftCowedge F A).app x₁.base).toFunctor.map
        (colaxPtMor F A φ.cell (𝟙 x₁.elem))) =
      eqToHom (hobj x₁) ≫
        (ω.app x₁.base).toFunctor.map (colaxPtMor F A φ.cell (𝟙 x₁.elem)) ≫
        eqToHom (congrArg (fun k ↦ k.toFunctor.obj
          (colaxPtObj F A x₁.base x₁.base (φ.s ≫ x₂.mor) x₁.elem)) (m.comm x₁.base)).symm :=
    CategoryTheory.Functor.congr_hom (congrArg Cat.Hom.toFunctor (m.comm x₁.base))
      (colaxPtMor F A φ.cell (𝟙 x₁.elem))
  have hm2 : m.hom.toFunctor.map
      (((colaxLiftCowedge F A).app x₂.base).toFunctor.map (colaxPtMor F A (𝟙 x₂.mor) φ.hom)) =
      eqToHom (congrArg (fun k ↦ k.toFunctor.obj
          (colaxPtObj F A x₂.base x₂.base x₂.mor ((F.map φ.s).toFunctor.obj x₁.elem)))
          (m.comm x₂.base)) ≫
        (ω.app x₂.base).toFunctor.map (colaxPtMor F A (𝟙 x₂.mor) φ.hom) ≫
        eqToHom (hobj x₂).symm :=
    CategoryTheory.Functor.congr_hom (congrArg Cat.Hom.toFunctor (m.comm x₂.base))
      (colaxPtMor F A (𝟙 x₂.mor) φ.hom)
  have hmc : m.hom.toFunctor.map
      (((colaxLiftCowedge F A).cell φ.s).toNatTrans.app
        (colaxPtObj F A x₂.base x₁.base x₂.mor x₁.elem)) =
      eqToHom (congrArg (fun k ↦ k.toFunctor.obj
          (colaxPtObj F A x₁.base x₁.base (φ.s ≫ x₂.mor) x₁.elem)) (m.comm x₁.base)) ≫
        (ω.cell φ.s).toNatTrans.app (colaxPtObj F A x₂.base x₁.base x₂.mor x₁.elem) ≫
        eqToHom (congrArg (fun k ↦ k.toFunctor.obj
          (colaxPtObj F A x₂.base x₂.base x₂.mor ((F.map φ.s).toFunctor.obj x₁.elem)))
          (m.comm x₂.base)).symm :=
    colax_cat_hom₂_comm_cell_app (m.comm_cell φ.s)
      (colaxPtObj F A x₂.base x₁.base x₂.mor x₁.elem)
  have hconj : ∀ {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ω.pt}
      {f : a₁ ⟶ a₄} {f₁ : a₁ ⟶ a₂} {f₂ : a₂ ⟶ a₃} {f₃ : a₃ ⟶ a₄}
      {g₁ : b₁ ⟶ b₂} {g₂ : b₂ ⟶ b₃} {g₃ : b₃ ⟶ b₄}
      {p₁ : a₁ = b₁} {p₂ : b₂ = a₂} {p₂' : a₂ = b₂}
      {p₃ : b₃ = a₃} {p₃' : a₃ = b₃} {p₄ : b₄ = a₄},
      f = f₁ ≫ f₂ ≫ f₃ →
      f₁ = eqToHom p₁ ≫ g₁ ≫ eqToHom p₂ →
      f₂ = eqToHom p₂' ≫ g₂ ≫ eqToHom p₃ →
      f₃ = eqToHom p₃' ≫ g₃ ≫ eqToHom p₄ →
      f = eqToHom p₁ ≫ (g₁ ≫ g₂ ≫ g₃) ≫ eqToHom p₄ := by
    rintro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl _ rfl _ rfl h rfl rfl rfl
    simp [h]
  exact hconj h1 hm1 hmc hm2

/-- `colaxLiftCowedge F A` is a colax coend of `C(-, A) × F(-)` (an initial object in
`ColaxCowedge (homProdBifunctor F A)`). -/
noncomputable def colaxLift_isColaxCoend (F : StrictPseudofunctor C Cat.{v₁, u₁}) (A : C) :
    IsColaxCoend (colaxLiftCowedge F A) :=
  Limits.IsInitial.ofUniqueHom
    (fun ω ↦ ⟨(colaxLiftUniversalFun F A ω).toCatHom,
      colaxLift_universal_comm F A ω, colaxLift_universal_comm_cell F A ω⟩)
    (colaxLift_universal_uniq F A)

end ColaxCoend

end Papers.arxiv_2210_01720

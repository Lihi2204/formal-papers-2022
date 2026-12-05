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

public import Papers.arxiv_2210_01720.LaxCoends

/-!
# Lax Coend Universal Property of `F^#` (`arXiv:2210.01720`)

Formalization of the lax coend universal property in Section 4, Proposition 4.2:
the bifunctor `C(-, A) × F(-)`, the canonical lax cowedge `laxLiftCowedge F A`, and the proof
`laxLift_isLaxCoend` that `F^# A` is an initial lax cowedge, under standard Lean axioms.

## Main declarations
- `HomProdCat`, `homProdUp`, `homProdDown`, `homProdBifunctor`: universe-aligned strict
  2-bifunctor `C(-, A) × F(-) : Cᵒᵖ × C → Cat`.
- `laxLiftCowedge`: canonical lax cowedge into `F^# A`.
- `laxLift_isLaxCoend`: Proposition 4.2 proof that `F^# A` is the lax coend of `C(-, A) × F(-)`.

## Source correspondence
- Ruben Van Belle, *"A categorical proof of the Carathéodory extension theorem"*,
  `arXiv:2210.01720`, Section 4, Proposition 4.2.
-/

public section

namespace Papers.arxiv_2210_01720

open CategoryTheory Bicategory

attribute [local instance] StrictPosetFunctor.instPartialOrder
universe w v u w' v' u' v₁ u₁ v₂ u₂

section Prop42Coend

variable {C : Type u} [Bicategory.{w, v} C] [Bicategory.Strict C]

attribute [local instance] uliftCategory

/-- Universe-lifted product category `C(B₁, A) × F B₂` matching the universe of `F^# A`. -/
abbrev HomProdCat (F : StrictPseudofunctor C Cat.{v₁, u₁}) (A B₁ B₂ : C) :
    Type (max u v u₁) :=
  ULiftHom.{v} (ULift.{u} ((B₁ ⟶ A) × F.obj B₂))

/-- Canonical lifting functor `C(B₁, A) × F B₂ ⥤ HomProdCat F A B₁ B₂`. -/
@[expose] def homProdUp (F : StrictPseudofunctor C Cat.{v₁, u₁}) (A B₁ B₂ : C) :
    ((B₁ ⟶ A) × F.obj B₂) ⥤ HomProdCat F A B₁ B₂ :=
  ULift.upFunctor ⋙ ULiftHom.up

/-- Canonical unlifting functor `HomProdCat F A B₁ B₂ ⥤ C(B₁, A) × F B₂`. -/
@[expose] def homProdDown (F : StrictPseudofunctor C Cat.{v₁, u₁}) (A B₁ B₂ : C) :
    HomProdCat F A B₁ B₂ ⥤ ((B₁ ⟶ A) × F.obj B₂) :=
  ULiftHom.down ⋙ ULift.downFunctor

private lemma prod_eqToHom_fst {D₁ : Type*} [Category D₁] {D₂ : Type*} [Category D₂]
    {a₁ a₂ : D₁} (b : D₂) (ha : a₁ = a₂) :
    (eqToHom (congrArg (fun a ↦ (a, b)) ha) : (a₁, b) ⟶ (a₂, b)) = (eqToHom ha, 𝟙 b) := by
  subst ha; rfl

private lemma prod_eqToHom_snd {D₁ : Type*} [Category D₁] {D₂ : Type*} [Category D₂]
    (a : D₁) {b₁ b₂ : D₂} (hb : b₁ = b₂) :
    (eqToHom (congrArg (fun b ↦ (a, b)) hb) : (a, b₁) ⟶ (a, b₂)) = (𝟙 a, eqToHom hb) := by
  subst hb; rfl

omit [Bicategory.Strict C] in
private lemma homProd_conj_id {F : StrictPseudofunctor C Cat.{v₁, u₁}} {A B₁ B₂ : C}
    {G : ((B₁ ⟶ A) × F.obj B₂) ⥤ ((B₁ ⟶ A) × F.obj B₂)} (hG : G = 𝟭 _) :
    (homProdDown F A B₁ B₂ ⋙ G ⋙ homProdUp F A B₁ B₂).toCatHom =
      𝟙 (Cat.of (HomProdCat F A B₁ B₂)) := by
  apply Cat.ext
  rw [hG]
  rfl

omit [Bicategory.Strict C] in
private lemma homProd_conj_comp {F : StrictPseudofunctor C Cat.{v₁, u₁}}
    {A B₁ B₂ B₃ D₁ D₂ D₃ : C}
    {G₁ : ((B₁ ⟶ A) × F.obj D₁) ⥤ ((B₂ ⟶ A) × F.obj D₂)}
    {G₂ : ((B₂ ⟶ A) × F.obj D₂) ⥤ ((B₃ ⟶ A) × F.obj D₃)}
    {G₃ : ((B₁ ⟶ A) × F.obj D₁) ⥤ ((B₃ ⟶ A) × F.obj D₃)}
    (hG : G₃ = G₁ ⋙ G₂) :
    (homProdDown F A B₁ D₁ ⋙ G₃ ⋙ homProdUp F A B₃ D₃).toCatHom =
      (homProdDown F A B₁ D₁ ⋙ G₁ ⋙ homProdUp F A B₂ D₂).toCatHom ≫
        (homProdDown F A B₂ D₂ ⋙ G₂ ⋙ homProdUp F A B₃ D₃).toCatHom := by
  apply Cat.ext
  rw [hG]
  rfl

/-- Left contravariant action functor on `C(B₁, A) × F X` induced by `s : B₂ ⟶ B₁`. -/
@[expose] def homProdMapLFun (F : StrictPseudofunctor C Cat.{v₁, u₁}) (A : C)
    {B₁ B₂ : C} (s : B₂ ⟶ B₁) (X : C) : ((B₁ ⟶ A) × F.obj X) ⥤ ((B₂ ⟶ A) × F.obj X) where
  obj p := (s ≫ p.1, p.2)
  map h := (s ◁ h.1, h.2)
  map_id _ := Prod.ext (by simp) rfl
  map_comp _ _ := Prod.ext (by simp) rfl

/-- Right covariant action functor on `C(X, A) × F B₂` induced by `s : B₂ ⟶ B₁`. -/
@[expose] def homProdMapRFun (F : StrictPseudofunctor C Cat.{v₁, u₁}) (A : C)
    (X : C) {B₁ B₂ : C} (s : B₂ ⟶ B₁) : ((X ⟶ A) × F.obj B₂) ⥤ ((X ⟶ A) × F.obj B₁) where
  obj p := (p.1, (F.map s).toFunctor.obj p.2)
  map h := (h.1, (F.map s).toFunctor.map h.2)
  map_id _ := Prod.ext rfl (by simp)
  map_comp _ _ := Prod.ext rfl (by simp)

/-- Left 2-cell action on `C(B₁, A) × F X` induced by `γ : s ⟶ s'`. -/
@[expose] def homProdMap₂L (F : StrictPseudofunctor C Cat.{v₁, u₁}) (A : C)
    {B₁ B₂ : C} {s s' : B₂ ⟶ B₁} (γ : s ⟶ s') (X : C) :
    homProdMapLFun F A s X ⟶ homProdMapLFun F A s' X where
  app p := (γ ▷ p.1, 𝟙 p.2)
  naturality _ _ h := Prod.ext (Bicategory.whisker_exchange γ h.1)
    ((Category.comp_id h.2).trans (Category.id_comp h.2).symm)

/-- The strict 2-bifunctor `(B₁, B₂) ↦ C(B₁, A) × F B₂` (universe-lifted to match `F^# A`). -/
@[expose] def homProdBifunctor (F : StrictPseudofunctor C Cat.{v₁, u₁}) (A : C) :
    StrictBifunctor C Cat.{max v w v₁, max u v u₁} where
  obj B₁ B₂ := Cat.of (HomProdCat F A B₁ B₂)
  mapL {B₁ B₂} s X :=
    Functor.toCatHom (homProdDown F A B₁ X ⋙ homProdMapLFun F A s X ⋙ homProdUp F A B₂ X)
  mapR X {B₁ B₂} s :=
    Functor.toCatHom (homProdDown F A X B₂ ⋙ homProdMapRFun F A X s ⋙ homProdUp F A X B₁)
  map₂L {B₁ B₂} {s s'} γ X :=
    NatTrans.toCatHom₂
      (Functor.whiskerLeft (homProdDown F A B₁ X)
        (Functor.whiskerRight (homProdMap₂L F A γ X) (homProdUp F A B₂ X)))
  map₂R X {B₁ B₂} {s s'} γ :=
    NatTrans.toCatHom₂
      (Functor.whiskerLeft (homProdDown F A X B₂)
        (Functor.whiskerRight
          ({ app := fun p ↦ (𝟙 p.1, (F.map₂ γ).toNatTrans.app p.2)
             naturality := fun _ _ h ↦ Prod.ext
               ((Category.comp_id h.1).trans (Category.id_comp h.1).symm)
               ((F.map₂ γ).toNatTrans.naturality h.2) } :
            homProdMapRFun F A X s ⟶ homProdMapRFun F A X s')
          (homProdUp F A X B₁)))
  mapL_id B₁ B₂ := by
    refine homProd_conj_id (CategoryTheory.Functor.ext
      (fun p ↦ congrArg (fun g ↦ (g, p.2)) (Strict.id_comp p.1)) ?_)
    intro p₁ p₂ h
    change (𝟙 B₁ ◁ h.1, h.2) =
      (eqToHom (congrArg (fun g ↦ (g, p₁.2)) (Strict.id_comp p₁.1)) :
        (𝟙 B₁ ≫ p₁.1, p₁.2) ⟶ p₁) ≫ h ≫
      (eqToHom (congrArg (fun g ↦ (g, p₂.2)) (Strict.id_comp p₂.1).symm) :
        p₂ ⟶ (𝟙 B₁ ≫ p₂.1, p₂.2))
    rw [prod_eqToHom_fst p₁.2 (Strict.id_comp p₁.1),
      prod_eqToHom_fst p₂.2 (Strict.id_comp p₂.1).symm]
    exact Prod.ext (by simp [Strict.leftUnitor_eqToIso]) (by simp)
  mapL_comp t s B₂ := by
    refine homProd_conj_comp (CategoryTheory.Functor.ext
      (fun p ↦ congrArg (fun g ↦ (g, p.2)) (Strict.assoc t s p.1)) ?_)
    intro p₁ p₂ h
    change ((t ≫ s) ◁ h.1, h.2) =
      (eqToHom (congrArg (fun g ↦ (g, p₁.2)) (Strict.assoc t s p₁.1)) :
        ((t ≫ s) ≫ p₁.1, p₁.2) ⟶ (t ≫ s ≫ p₁.1, p₁.2)) ≫
      (t ◁ s ◁ h.1, h.2) ≫
      (eqToHom (congrArg (fun g ↦ (g, p₂.2)) (Strict.assoc t s p₂.1).symm) :
        (t ≫ s ≫ p₂.1, p₂.2) ⟶ ((t ≫ s) ≫ p₂.1, p₂.2))
    rw [prod_eqToHom_fst p₁.2 (Strict.assoc t s p₁.1),
      prod_eqToHom_fst p₂.2 (Strict.assoc t s p₂.1).symm]
    exact Prod.ext (by simp [Strict.associator_eqToIso]) (by simp)
  mapR_id B₁ B₂ := by
    refine homProd_conj_id (CategoryTheory.Functor.ext
      (fun p ↦ congrArg (fun y ↦ (p.1, y)) (strict_map_id_obj F B₂ p.2)) ?_)
    intro p₁ p₂ h
    change (h.1, (F.map (𝟙 B₂)).toFunctor.map h.2) =
      (eqToHom (congrArg (fun y ↦ (p₁.1, y)) (strict_map_id_obj F B₂ p₁.2)) :
        (p₁.1, (F.map (𝟙 B₂)).toFunctor.obj p₁.2) ⟶ p₁) ≫ h ≫
      (eqToHom (congrArg (fun y ↦ (p₂.1, y)) (strict_map_id_obj F B₂ p₂.2).symm) :
        p₂ ⟶ (p₂.1, (F.map (𝟙 B₂)).toFunctor.obj p₂.2))
    rw [prod_eqToHom_snd p₁.1 (strict_map_id_obj F B₂ p₁.2),
      prod_eqToHom_snd p₂.1 (strict_map_id_obj F B₂ p₂.2).symm]
    exact Prod.ext (by simp) (by simp [strict_map_id_map])
  mapR_comp B₁ {A₁ A₂ A₃} t s := by
    refine homProd_conj_comp (CategoryTheory.Functor.ext
      (fun p ↦ congrArg (fun y ↦ (p.1, y)) (strict_map_comp_obj F t s p.2)) ?_)
    intro p₁ p₂ h
    change (h.1, (F.map (t ≫ s)).toFunctor.map h.2) =
      (eqToHom (congrArg (fun y ↦ (p₁.1, y)) (strict_map_comp_obj F t s p₁.2)) :
        (p₁.1, (F.map (t ≫ s)).toFunctor.obj p₁.2) ⟶
          (p₁.1, (F.map s).toFunctor.obj ((F.map t).toFunctor.obj p₁.2))) ≫
      (h.1, (F.map s).toFunctor.map ((F.map t).toFunctor.map h.2)) ≫
      (eqToHom (congrArg (fun y ↦ (p₂.1, y)) (strict_map_comp_obj F t s p₂.2).symm) :
        (p₂.1, (F.map s).toFunctor.obj ((F.map t).toFunctor.obj p₂.2)) ⟶
          (p₂.1, (F.map (t ≫ s)).toFunctor.obj p₂.2))
    rw [prod_eqToHom_snd p₁.1 (strict_map_comp_obj F t s p₁.2),
      prod_eqToHom_snd p₂.1 (strict_map_comp_obj F t s p₂.2).symm]
    exact Prod.ext (by simp) (by simp [strict_map_comp_map])
  mapL_mapR_comm s t := by
    apply Cat.ext
    rfl
  map₂L_id {A₁ A₂} s B₂ := by
    apply Cat.Hom₂.ext; ext p
    simp only [Cat.Hom.toNatTrans_id, NatTrans.id_app, NatTrans.toCatHom₂_toNatTrans,
      Functor.whiskerLeft_app, Functor.whiskerRight_app]
    change (homProdUp F A A₂ B₂).map (𝟙 s ▷ ((homProdDown F A A₁ B₂).obj p).1, 𝟙 _) =
      𝟙 ((homProdUp F A A₂ B₂).obj
        ((homProdMapLFun F A s B₂).obj ((homProdDown F A A₁ B₂).obj p)))
    rw [id_whiskerRight]
    exact (homProdUp F A A₂ B₂).map_id _
  map₂L_comp {A₁ A₂} {s₁ s₂ s₃} γ₁ γ₂ B₂ := by
    apply Cat.Hom₂.ext; ext p
    simp only [Cat.Hom.toNatTrans_comp, NatTrans.comp_app, NatTrans.toCatHom₂_toNatTrans,
      Functor.whiskerLeft_app, Functor.whiskerRight_app]
    rw [← Functor.map_comp]
    dsimp only [homProdMap₂L]
    exact congrArg (homProdUp F A A₂ B₂).map
      (Prod.ext (comp_whiskerRight γ₁ γ₂ _) (Category.id_comp _).symm)
  map₂R_id B₁ {A₁ A₂} s := by
    apply Cat.Hom₂.ext; ext p
    simp only [Cat.Hom.toNatTrans_id, NatTrans.id_app, NatTrans.toCatHom₂_toNatTrans,
      Functor.whiskerLeft_app, Functor.whiskerRight_app, F.map₂_id]
    exact (homProdUp F A B₁ A₁).map_id
      ((homProdMapRFun F A B₁ s).obj ((homProdDown F A B₁ A₂).obj p))
  map₂R_comp B₁ {A₁ A₂} {s₁ s₂ s₃} γ₁ γ₂ := by
    apply Cat.Hom₂.ext; ext p
    simp only [Cat.Hom.toNatTrans_comp, NatTrans.comp_app, NatTrans.toCatHom₂_toNatTrans,
      Functor.whiskerLeft_app, Functor.whiskerRight_app, F.map₂_comp]
    rw [← Functor.map_comp]
    exact congrArg (homProdUp F A B₁ A₁).map (Prod.ext (Category.id_comp _).symm rfl)

/-- The canonical lax cowedge exhibiting `F^# A` as the lax coend of `C(-, A) × F(-)`
(Proposition 4.2). -/
def laxLiftCowedge (F : StrictPseudofunctor C Cat.{v₁, u₁}) (A : C) :
    LaxCowedge (homProdBifunctor F A) where
  pt := Cat.of (LaxLiftObj F A)
  app B :=
    Functor.toCatHom
      (homProdDown F A B B ⋙
        ({ obj := fun p ↦ ⟨B, p.1, p.2⟩
           map := fun {p₁ p₂} h ↦ LaxLiftHom.mk
             ⟨𝟙 B, eqToHom (Strict.id_comp p₁.1) ≫ h.1,
               h.2 ≫ eqToHom (strict_map_id_obj F B p₂.2).symm⟩
           map_id := fun p ↦ by
             apply congrArg LaxLiftHom.mk
             change (⟨𝟙 B, eqToHom (Strict.id_comp p.1) ≫ 𝟙 p.1,
                 𝟙 p.2 ≫ eqToHom (strict_map_id_obj F B p.2).symm⟩ :
                 LaxLiftPreHom ⟨B, p.1, p.2⟩ ⟨B, p.1, p.2⟩) = LaxLiftPreHom.id ⟨B, p.1, p.2⟩
             rw [LaxLiftPreHom.id_mk]
             refine LaxLiftPreHom.ext_mk_rfl ?_ ?_ <;> simp
           map_comp := fun h₁ h₂ ↦ by
             simp only [laxLiftHom_comp_mk]
             apply congrArg LaxLiftHom.mk
             rw [LaxLiftPreHom.comp_mk]
             refine LaxLiftPreHom.ext_mk (Strict.id_comp _).symm ?_ ?_
             · simp only [whiskerLeft_comp, whiskerLeft_eqToHom, strict_whiskerLeft_id,
                 Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
               rfl
             · simp only [strict_map_id_map, Category.assoc, eqToHom_trans_assoc,
                 eqToHom_trans, eqToHom_refl, Category.id_comp]
               exact Category.assoc _ _ _ } : ((B ⟶ A) × F.obj B) ⥤ LaxLiftObj F A))
  cell {B₁ B₂} s :=
    NatTrans.toCatHom₂
      { app := fun p ↦ LaxLiftHom.mk
          ⟨s, 𝟙 (s ≫ ((homProdDown F A B₁ B₂).obj p).1),
            𝟙 ((F.map s).toFunctor.obj ((homProdDown F A B₁ B₂).obj p).2)⟩
        naturality := fun {p₁ p₂} h ↦ by
          let g₁ := ((homProdDown F A B₁ B₂).obj p₁).1
          let y₁ := ((homProdDown F A B₁ B₂).obj p₁).2
          let g₂ := ((homProdDown F A B₁ B₂).obj p₂).1
          let y₂ := ((homProdDown F A B₁ B₂).obj p₂).2
          let α := ((homProdDown F A B₁ B₂).map h).1
          let u := ((homProdDown F A B₁ B₂).map h).2
          change LaxLiftHom.mk (LaxLiftPreHom.comp
              (x₁ := (⟨B₁, g₁, (F.map s).toFunctor.obj y₁⟩ : LaxLiftObj F A))
              (x₂ := ⟨B₁, g₂, (F.map s).toFunctor.obj y₂⟩) (x₃ := ⟨B₂, s ≫ g₂, y₂⟩)
              ⟨𝟙 B₁, eqToHom (Strict.id_comp g₁) ≫ α,
                (F.map s).toFunctor.map u ≫ eqToHom (strict_map_id_obj F B₁ _).symm⟩
              ⟨s, 𝟙 (s ≫ g₂), 𝟙 _⟩) =
            LaxLiftHom.mk (LaxLiftPreHom.comp
              (x₁ := (⟨B₁, g₁, (F.map s).toFunctor.obj y₁⟩ : LaxLiftObj F A))
              (x₂ := ⟨B₂, s ≫ g₁, y₁⟩) (x₃ := ⟨B₂, s ≫ g₂, y₂⟩)
              ⟨s, 𝟙 (s ≫ g₁), 𝟙 _⟩
              ⟨𝟙 B₂, eqToHom (Strict.id_comp (s ≫ g₁)) ≫ (s ◁ α),
                u ≫ eqToHom (strict_map_id_obj F B₂ y₂).symm⟩)
          rw [LaxLiftPreHom.comp_mk, LaxLiftPreHom.comp_mk]
          apply congrArg LaxLiftHom.mk
          refine LaxLiftPreHom.ext_mk' ((Strict.comp_id s).trans (Strict.id_comp s).symm) ?_ ?_
          · simp only [whiskerLeft_comp, whiskerLeft_eqToHom, strict_whiskerLeft_id,
              eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id]
          · simp only [Functor.map_comp, strict_map_id_map, eqToHom_map, Category.assoc,
              eqToHom_trans, eqToHom_refl, Category.id_comp] }
  cell_id B := by
    apply Cat.Hom₂.ext; ext p
    let g := ((homProdDown F A B B).obj p).1
    let y := ((homProdDown F A B B).obj p).2
    simp only [Cat.eqToHom_app]
    change LaxLiftHom.mk ⟨𝟙 B, 𝟙 (𝟙 B ≫ g), 𝟙 ((F.map (𝟙 B)).toFunctor.obj y)⟩ =
      (eqToHom (LaxLiftObj.ext rfl (heq_of_eq (Strict.id_comp g).symm)
          (heq_of_eq (strict_map_id_obj F B y))) :
        (⟨B, g, (F.map (𝟙 B)).toFunctor.obj y⟩ : LaxLiftObj F A) ⟶ ⟨B, 𝟙 B ≫ g, y⟩)
    rw [laxLiftObj_eqToHom_mor_elem (Strict.id_comp g).symm (strict_map_id_obj F B y)]
    apply congrArg LaxLiftHom.mk
    refine LaxLiftPreHom.ext_mk_rfl' ?_ ?_ <;> simp
  cell_comp {B₁ B₂ B₃} t s := by
    apply Cat.Hom₂.ext; ext p
    let g := ((homProdDown F A B₁ B₃).obj p).1
    let y := ((homProdDown F A B₁ B₃).obj p).2
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.eqToHom_app]
    change LaxLiftHom.mk ⟨t ≫ s, 𝟙 ((t ≫ s) ≫ g), 𝟙 ((F.map (t ≫ s)).toFunctor.obj y)⟩ =
      (eqToHom (LaxLiftObj.ext rfl HEq.rfl (heq_of_eq (strict_map_comp_obj F t s y))) :
        (⟨B₁, g, (F.map (t ≫ s)).toFunctor.obj y⟩ : LaxLiftObj F A) ⟶
          ⟨B₁, g, (F.map s).toFunctor.obj ((F.map t).toFunctor.obj y)⟩) ≫
      LaxLiftHom.mk (x₁ := (⟨B₁, g, (F.map s).toFunctor.obj ((F.map t).toFunctor.obj y)⟩ :
          LaxLiftObj F A)) (x₂ := ⟨B₂, s ≫ g, (F.map t).toFunctor.obj y⟩)
        ⟨s, 𝟙 (s ≫ g), 𝟙 _⟩ ≫ eqToHom rfl ≫
      LaxLiftHom.mk (x₁ := (⟨B₂, s ≫ g, (F.map t).toFunctor.obj y⟩ : LaxLiftObj F A))
        (x₂ := ⟨B₃, t ≫ s ≫ g, y⟩) ⟨t, 𝟙 (t ≫ s ≫ g), 𝟙 _⟩ ≫
      (eqToHom (LaxLiftObj.ext rfl (heq_of_eq (Strict.assoc t s g).symm) HEq.rfl) :
        (⟨B₃, t ≫ s ≫ g, y⟩ : LaxLiftObj F A) ⟶ ⟨B₃, (t ≫ s) ≫ g, y⟩)
    rw [laxLiftObj_eqToHom_elem (strict_map_comp_obj F t s y),
      laxLiftObj_eqToHom_mor (Strict.assoc t s g).symm]
    simp only [eqToHom_refl, Category.id_comp, laxLiftHom_comp_mk, LaxLiftPreHom.comp_mk]
    apply congrArg LaxLiftHom.mk
    refine LaxLiftPreHom.ext_mk' (by simp) ?_ ?_
    · simp only [whiskerLeft_id, whiskerLeft_eqToHom, eqToHom_trans, eqToHom_refl,
        Category.id_comp]
    · simp only [strict_map_id_map, eqToHom_map, eqToHom_trans, eqToHom_refl]
  cell_map₂ {B₁ B₂} {s s'} γ := by
    apply Cat.Hom₂.ext; ext p
    let g := ((homProdDown F A B₁ B₂).obj p).1
    let y := ((homProdDown F A B₁ B₂).obj p).2
    change (LaxLiftHom.mk ⟨𝟙 B₁, eqToHom (Strict.id_comp g) ≫ 𝟙 g,
        (F.map₂ γ).toNatTrans.app y ≫ eqToHom (strict_map_id_obj F B₁ _).symm⟩ :
        (⟨B₁, g, (F.map s).toFunctor.obj y⟩ : LaxLiftObj F A) ⟶
          ⟨B₁, g, (F.map s').toFunctor.obj y⟩) ≫
        (LaxLiftHom.mk ⟨s', 𝟙 (s' ≫ g), 𝟙 _⟩ :
          ⟨B₁, g, (F.map s').toFunctor.obj y⟩ ⟶ ⟨B₂, s' ≫ g, y⟩) =
      (LaxLiftHom.mk ⟨s, 𝟙 (s ≫ g), 𝟙 _⟩ :
        ⟨B₁, g, (F.map s).toFunctor.obj y⟩ ⟶ ⟨B₂, s ≫ g, y⟩) ≫
        (LaxLiftHom.mk ⟨𝟙 B₂, eqToHom (Strict.id_comp (s ≫ g)) ≫ (γ ▷ g),
          𝟙 y ≫ eqToHom (strict_map_id_obj F B₂ y).symm⟩ :
          ⟨B₂, s ≫ g, y⟩ ⟶ ⟨B₂, s' ≫ g, y⟩)
    simp only [laxLiftHom_comp_mk]
    have h₁ : LaxLiftPreHom.comp
        (x₁ := ⟨B₁, g, (F.map s).toFunctor.obj y⟩) (x₂ := ⟨B₁, g, (F.map s').toFunctor.obj y⟩)
        (x₃ := ⟨B₂, s' ≫ g, y⟩)
        ⟨𝟙 B₁, eqToHom (Strict.id_comp g) ≫ 𝟙 g,
          (F.map₂ γ).toNatTrans.app y ≫ eqToHom (strict_map_id_obj F B₁ _).symm⟩
        ⟨s', 𝟙 (s' ≫ g), 𝟙 _⟩ =
        ⟨s', 𝟙 (s' ≫ g), 𝟙 ((F.map s).toFunctor.obj y) ≫ (F.map₂ γ).toNatTrans.app y⟩ := by
      rw [LaxLiftPreHom.comp_mk]
      refine LaxLiftPreHom.ext_mk (Strict.comp_id s') ?_ ?_
      · simp
      · simp [strict_map_id_map]
    have h₂ : LaxLiftPreHom.comp
        (x₁ := ⟨B₁, g, (F.map s).toFunctor.obj y⟩) (x₂ := ⟨B₂, s ≫ g, y⟩)
        (x₃ := ⟨B₂, s' ≫ g, y⟩)
        ⟨s, 𝟙 (s ≫ g), 𝟙 _⟩
        ⟨𝟙 B₂, eqToHom (Strict.id_comp (s ≫ g)) ≫ (γ ▷ g),
          𝟙 y ≫ eqToHom (strict_map_id_obj F B₂ y).symm⟩ =
        ⟨s, (γ ▷ g) ≫ 𝟙 (s' ≫ g), 𝟙 ((F.map s).toFunctor.obj y)⟩ := by
      rw [LaxLiftPreHom.comp_mk]
      refine LaxLiftPreHom.ext_mk (Strict.id_comp s) ?_ ?_
      · simp
      · simp [eqToHom_map]
    rw [h₁, h₂]
    exact (laxLiftHom_sound
      (LaxLiftRel.mk (x₁ := ⟨B₁, g, (F.map s).toFunctor.obj y⟩) (x₂ := ⟨B₂, s' ≫ g, y⟩)
        γ (𝟙 (s' ≫ g)) (𝟙 ((F.map s).toFunctor.obj y)))).symm

private lemma cowedge_cell_id_app {S : StrictBifunctor C Cat.{v₂, u₂}} (ω : LaxCowedge S)
    (B : C) (p : S.obj B B) :
    (ω.cell (𝟙 B)).toNatTrans.app p =
      eqToHom (congrArg (fun (k : S.obj B B ⟶ ω.pt) ↦ k.toFunctor.obj p)
        (show S.mapR B (𝟙 B) ≫ ω.app B = S.mapL (𝟙 B) B ≫ ω.app B by
          rw [S.mapR_id, S.mapL_id])) := by
  have h := congrArg (fun θ ↦ θ.toNatTrans.app p) (ω.cell_id B)
  simpa only [Cat.eqToHom_app] using h

private lemma cowedge_cell_comp_app {S : StrictBifunctor C Cat.{v₂, u₂}} (ω : LaxCowedge S)
    {B₁ B₂ B₃ : C} (t : B₃ ⟶ B₂) (s : B₂ ⟶ B₁) (p : S.obj B₁ B₃) :
    (ω.cell (t ≫ s)).toNatTrans.app p =
      eqToHom (congrArg (fun (k : S.obj B₁ B₃ ⟶ ω.pt) ↦ k.toFunctor.obj p)
        (show S.mapR B₁ (t ≫ s) ≫ ω.app B₁ = S.mapR B₁ t ≫ (S.mapR B₁ s ≫ ω.app B₁) by
          rw [S.mapR_comp, Strict.assoc])) ≫
        (ω.cell s).toNatTrans.app ((S.mapR B₁ t).toFunctor.obj p) ≫
        eqToHom (congrArg (fun (k : S.obj B₁ B₃ ⟶ ω.pt) ↦ k.toFunctor.obj p)
          (show S.mapR B₁ t ≫ (S.mapL s B₂ ≫ ω.app B₂) =
              S.mapL s B₃ ≫ (S.mapR B₂ t ≫ ω.app B₂) by
            rw [← Strict.assoc, S.mapL_mapR_comm, Strict.assoc])) ≫
        (ω.cell t).toNatTrans.app ((S.mapL s B₃).toFunctor.obj p) ≫
        eqToHom (congrArg (fun (k : S.obj B₁ B₃ ⟶ ω.pt) ↦ k.toFunctor.obj p)
          (show S.mapL s B₃ ≫ (S.mapL t B₃ ≫ ω.app B₃) = S.mapL (t ≫ s) B₃ ≫ ω.app B₃ by
            rw [← Strict.assoc, ← S.mapL_comp])) := by
  have h := congrArg (fun θ ↦ θ.toNatTrans.app p) (ω.cell_comp t s)
  simpa only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.eqToHom_app] using h

private lemma cat_map_id_aux {D : Type*} [Category D] {X Y Z : D}
    {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ X} {e₁ : X = Y} {e₂ : Y = Z} {e₃ : Z = X}
    (hf : f = eqToHom e₁) (hg : g = eqToHom e₂) (hh : h = eqToHom e₃) :
    f ≫ g ≫ h = 𝟙 X := by
  subst e₁; subst e₂; rw [hf, hg, hh]; simp

private lemma cat_comm_aux {D : Type*} [Category D] {X Y Y' Y'' Z : D}
    {L : X ⟶ Y'} {M : Y' ⟶ Y''} {R : Y'' ⟶ Z} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
    {e₁ : Y = Y'} {e₂ : Y' = Y''} {e₃ : Y'' = Y}
    (hL : L = f ≫ eqToHom e₁) (hM : M = eqToHom e₂) (hR : R = eqToHom e₃ ≫ g)
    (hfg : f ≫ g = h) :
    L ≫ M ≫ R = eqToHom rfl ≫ h ≫ eqToHom rfl := by
  subst e₁; subst e₂; rw [hL, hM, hR]; simp [hfg]

private lemma cat_map_comp_aux {D : Type*} [Category D]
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

private noncomputable def laxLiftUniversalFun (F : StrictPseudofunctor C Cat.{v₁, u₁}) (A : C)
    (ω : LaxCowedge (homProdBifunctor F A)) : LaxLiftObj F A ⥤ ω.pt :=
  let ptObj (B₁ B₂ : C) (g : B₁ ⟶ A) (y : F.obj B₂) : HomProdCat F A B₁ B₂ :=
    (homProdUp F A B₁ B₂).obj (g, y)
  let ptMor {B₁ B₂ : C} {g₁ g₂ : B₁ ⟶ A} {y₁ y₂ : F.obj B₂}
      (α : g₁ ⟶ g₂) (u : y₁ ⟶ y₂) : ptObj B₁ B₂ g₁ y₁ ⟶ ptObj B₁ B₂ g₂ y₂ :=
    (homProdUp F A B₁ B₂).map (α, u)
  { obj := fun x ↦ (ω.app x.base).toFunctor.obj (ptObj x.base x.base x.mor x.elem)
    map := fun {x₁ x₂} h ↦ Quot.liftOn h
      (fun φ ↦
        (ω.app x₁.base).toFunctor.map (ptMor (𝟙 x₁.mor) φ.hom) ≫
          (ω.cell φ.s).toNatTrans.app (ptObj x₁.base x₂.base x₁.mor x₂.elem) ≫
          (ω.app x₂.base).toFunctor.map (ptMor φ.cell (𝟙 x₂.elem)))
      (fun _ _ hr ↦ by
        cases hr with
        | mk γ α u =>
          have h2 := congrArg
            (fun θ ↦ θ.toNatTrans.app (ptObj x₁.base x₂.base x₁.mor x₂.elem))
            (ω.cell_map₂ γ)
          change (ω.app x₁.base).toFunctor.map
              (ptMor (𝟙 x₁.mor) ((F.map₂ γ).toNatTrans.app x₂.elem)) ≫
              (ω.cell _).toNatTrans.app (ptObj x₁.base x₂.base x₁.mor x₂.elem) =
            (ω.cell _).toNatTrans.app (ptObj x₁.base x₂.base x₁.mor x₂.elem) ≫
              (ω.app x₂.base).toFunctor.map (ptMor (γ ▷ x₁.mor) (𝟙 x₂.elem)) at h2
          have hL : ptMor ((γ ▷ x₁.mor) ≫ α) (𝟙 x₂.elem) =
              ptMor (γ ▷ x₁.mor) (𝟙 x₂.elem) ≫ ptMor α (𝟙 x₂.elem) := by
            dsimp only [ptMor]; rw [← Functor.map_comp]
            exact congrArg (homProdUp F A x₂.base x₂.base).map (Prod.ext rfl (by simp))
          have hR : ptMor (𝟙 x₁.mor) (u ≫ (F.map₂ γ).toNatTrans.app x₂.elem) =
              ptMor (𝟙 x₁.mor) u ≫ ptMor (𝟙 x₁.mor) ((F.map₂ γ).toNatTrans.app x₂.elem) := by
            dsimp only [ptMor]; rw [← Functor.map_comp]
            exact congrArg (homProdUp F A x₁.base x₁.base).map (Prod.ext (by simp) rfl)
          have hL' := (congrArg (ω.app x₂.base).toFunctor.map hL).trans
            (Functor.map_comp _ _ _)
          have hR' := (congrArg (ω.app x₁.base).toFunctor.map hR).trans
            (Functor.map_comp _ _ _)
          have hmid := ((congrArg (_ ≫ ·) hL').trans (Category.assoc _ _ _).symm).trans
            ((congrArg (· ≫ _) h2.symm).trans (Category.assoc _ _ _))
          exact ((congrArg (_ ≫ ·) hmid).trans (Category.assoc _ _ _).symm).trans
            (congrArg (· ≫ _) hR'.symm))
    map_id := fun x ↦ by
      have hid := cowedge_cell_id_app ω x.base (ptObj x.base x.base x.mor x.elem)
      have hSnd : ptMor (𝟙 x.mor) (eqToHom (strict_map_id_obj F x.base x.elem).symm) =
          eqToHom (congrArg (fun y' ↦ ptObj x.base x.base x.mor y')
            (strict_map_id_obj F x.base x.elem).symm) := by
        dsimp only [ptMor, ptObj]; rw [← prod_eqToHom_snd, eqToHom_map]
      have hFst : ptMor (eqToHom (Strict.id_comp x.mor)) (𝟙 x.elem) =
          eqToHom (congrArg (fun g' ↦ ptObj x.base x.base g' x.elem)
            (Strict.id_comp x.mor)) := by
        dsimp only [ptMor, ptObj]; rw [← prod_eqToHom_fst, eqToHom_map]
      have h1 := (congrArg (ω.app x.base).toFunctor.map hSnd).trans (eqToHom_map _ _)
      have h2 := (congrArg (ω.app x.base).toFunctor.map hFst).trans (eqToHom_map _ _)
      exact cat_map_id_aux h1 hid h2
    map_comp := fun {x₁ x₂ x₃} h₁ h₂ ↦
      Quot.inductionOn h₁ fun φ ↦ Quot.inductionOn h₂ fun ψ ↦ by
        have hcomp := cowedge_cell_comp_app ω ψ.s φ.s (ptObj x₁.base x₃.base x₁.mor x₃.elem)
        change (ω.cell (ψ.s ≫ φ.s)).toNatTrans.app (ptObj x₁.base x₃.base x₁.mor x₃.elem) =
          eqToHom (congrArg (fun y' ↦ (ω.app x₁.base).toFunctor.obj
              (ptObj x₁.base x₁.base x₁.mor y')) (strict_map_comp_obj F ψ.s φ.s x₃.elem)) ≫
            (ω.cell φ.s).toNatTrans.app
              (ptObj x₁.base x₂.base x₁.mor ((F.map ψ.s).toFunctor.obj x₃.elem)) ≫
            eqToHom rfl ≫
            (ω.cell ψ.s).toNatTrans.app (ptObj x₂.base x₃.base (φ.s ≫ x₁.mor) x₃.elem) ≫
            eqToHom (congrArg (fun g' ↦ (ω.app x₃.base).toFunctor.obj
              (ptObj x₃.base x₃.base g' x₃.elem)) (Strict.assoc ψ.s φ.s x₁.mor).symm) at hcomp
        have hnat1 : (ω.app x₁.base).toFunctor.map
              (ptMor (𝟙 x₁.mor) ((F.map φ.s).toFunctor.map ψ.hom)) ≫
              (ω.cell φ.s).toNatTrans.app
                (ptObj x₁.base x₂.base x₁.mor ((F.map ψ.s).toFunctor.obj x₃.elem)) =
            (ω.cell φ.s).toNatTrans.app (ptObj x₁.base x₂.base x₁.mor x₂.elem) ≫
              (ω.app x₂.base).toFunctor.map (ptMor (𝟙 (φ.s ≫ x₁.mor)) ψ.hom) := by
          have hn := (ω.cell φ.s).toNatTrans.naturality (ptMor (𝟙 x₁.mor) ψ.hom)
          change (ω.app x₁.base).toFunctor.map
              (ptMor (𝟙 x₁.mor) ((F.map φ.s).toFunctor.map ψ.hom)) ≫
              (ω.cell φ.s).toNatTrans.app
                (ptObj x₁.base x₂.base x₁.mor ((F.map ψ.s).toFunctor.obj x₃.elem)) =
            (ω.cell φ.s).toNatTrans.app (ptObj x₁.base x₂.base x₁.mor x₂.elem) ≫
              (ω.app x₂.base).toFunctor.map (ptMor (φ.s ◁ 𝟙 x₁.mor) ψ.hom) at hn
          exact hn.trans (congrArg (_ ≫ ·) (congrArg (ω.app x₂.base).toFunctor.map
            (congrArg (fun α ↦ ptMor α ψ.hom) (whiskerLeft_id φ.s x₁.mor))))
        have hnat2 : (ω.app x₂.base).toFunctor.map
              (ptMor φ.cell (𝟙 ((F.map ψ.s).toFunctor.obj x₃.elem))) ≫
              (ω.cell ψ.s).toNatTrans.app (ptObj x₂.base x₃.base x₂.mor x₃.elem) =
            (ω.cell ψ.s).toNatTrans.app (ptObj x₂.base x₃.base (φ.s ≫ x₁.mor) x₃.elem) ≫
              (ω.app x₃.base).toFunctor.map (ptMor (ψ.s ◁ φ.cell) (𝟙 x₃.elem)) := by
          have hn := (ω.cell ψ.s).toNatTrans.naturality (ptMor φ.cell (𝟙 x₃.elem))
          change (ω.app x₂.base).toFunctor.map
              (ptMor φ.cell ((F.map ψ.s).toFunctor.map (𝟙 x₃.elem))) ≫
              (ω.cell ψ.s).toNatTrans.app (ptObj x₂.base x₃.base x₂.mor x₃.elem) =
            (ω.cell ψ.s).toNatTrans.app (ptObj x₂.base x₃.base (φ.s ≫ x₁.mor) x₃.elem) ≫
              (ω.app x₃.base).toFunctor.map (ptMor (ψ.s ◁ φ.cell) (𝟙 x₃.elem)) at hn
          exact (congrArg (· ≫ _) (congrArg (ω.app x₂.base).toFunctor.map
            (congrArg (ptMor φ.cell) ((F.map ψ.s).toFunctor.map_id x₃.elem).symm))).trans hn
        have hL1 : ptMor (𝟙 x₁.mor) (φ.hom ≫ (F.map φ.s).toFunctor.map ψ.hom ≫
              eqToHom (strict_map_comp_obj F ψ.s φ.s x₃.elem).symm) =
            ptMor (𝟙 x₁.mor) φ.hom ≫
            ptMor (𝟙 x₁.mor) ((F.map φ.s).toFunctor.map ψ.hom) ≫
            eqToHom (congrArg (fun y' ↦ ptObj x₁.base x₁.base x₁.mor y')
              (strict_map_comp_obj F ψ.s φ.s x₃.elem).symm) := by
          have hE : ptMor (𝟙 x₁.mor) (eqToHom (strict_map_comp_obj F ψ.s φ.s x₃.elem).symm) =
              eqToHom (congrArg (fun y' ↦ ptObj x₁.base x₁.base x₁.mor y')
                (strict_map_comp_obj F ψ.s φ.s x₃.elem).symm) := by
            dsimp only [ptMor, ptObj]; rw [← prod_eqToHom_snd, eqToHom_map]
          rw [← hE]; dsimp only [ptMor]; rw [← Functor.map_comp, ← Functor.map_comp]
          exact congrArg (homProdUp F A x₁.base x₁.base).map (Prod.ext (by simp) rfl)
        have hR1 : ptMor (eqToHom (Strict.assoc ψ.s φ.s x₁.mor) ≫ (ψ.s ◁ φ.cell) ≫ ψ.cell)
              (𝟙 x₃.elem) =
            eqToHom (congrArg (fun g' ↦ ptObj x₃.base x₃.base g' x₃.elem)
              (Strict.assoc ψ.s φ.s x₁.mor)) ≫
            ptMor (ψ.s ◁ φ.cell) (𝟙 x₃.elem) ≫
            ptMor ψ.cell (𝟙 x₃.elem) := by
          have hE : ptMor (eqToHom (Strict.assoc ψ.s φ.s x₁.mor)) (𝟙 x₃.elem) =
              eqToHom (congrArg (fun g' ↦ ptObj x₃.base x₃.base g' x₃.elem)
                (Strict.assoc ψ.s φ.s x₁.mor)) := by
            dsimp only [ptMor, ptObj]; rw [← prod_eqToHom_fst, eqToHom_map]
          rw [← hE]; dsimp only [ptMor]; rw [← Functor.map_comp, ← Functor.map_comp]
          exact congrArg (homProdUp F A x₃.base x₃.base).map (Prod.ext rfl (by simp))
        have hmid : ptMor φ.cell (𝟙 x₂.elem) ≫ ptMor (𝟙 x₂.mor) ψ.hom =
            ptMor (𝟙 (φ.s ≫ x₁.mor)) ψ.hom ≫
              ptMor φ.cell (𝟙 ((F.map ψ.s).toFunctor.obj x₃.elem)) := by
          dsimp only [ptMor]; rw [← Functor.map_comp, ← Functor.map_comp]
          exact congrArg (homProdUp F A x₂.base x₂.base).map (Prod.ext (by simp) (by simp))
        have hL' := (congrArg (ω.app x₁.base).toFunctor.map hL1).trans
          ((Functor.map_comp _ _ _).trans (congrArg (_ ≫ ·)
            ((Functor.map_comp _ _ _).trans (congrArg (_ ≫ ·) (eqToHom_map _ _)))))
        have hR' := (congrArg (ω.app x₃.base).toFunctor.map hR1).trans
          ((Functor.map_comp _ _ _).trans ((congrArg (· ≫ _) (eqToHom_map _ _)).trans
            (congrArg (_ ≫ ·) (Functor.map_comp _ _ _))))
        have hmid' := (Functor.map_comp _ _ _).symm.trans
          ((congrArg (ω.app x₂.base).toFunctor.map hmid).trans (Functor.map_comp _ _ _))
        exact cat_map_comp_aux hL' hcomp hR' hnat1 hmid' hnat2 }

private abbrev homProdPtObj (F : StrictPseudofunctor C Cat.{v₁, u₁}) (A : C)
    (B₁ B₂ : C) (g : B₁ ⟶ A) (y : F.obj B₂) : HomProdCat F A B₁ B₂ :=
  (homProdUp F A B₁ B₂).obj (g, y)

private abbrev homProdPtMor (F : StrictPseudofunctor C Cat.{v₁, u₁}) (A : C)
    {B₁ B₂ : C} {g₁ g₂ : B₁ ⟶ A} {y₁ y₂ : F.obj B₂}
    (α : g₁ ⟶ g₂) (u : y₁ ⟶ y₂) :
    homProdPtObj F A B₁ B₂ g₁ y₁ ⟶ homProdPtObj F A B₁ B₂ g₂ y₂ :=
  (homProdUp F A B₁ B₂).map (α, u)

private lemma laxLift_universal_comm (F : StrictPseudofunctor C Cat.{v₁, u₁}) (A : C)
    (ω : LaxCowedge (homProdBifunctor F A)) (B : C) :
    (laxLiftCowedge F A).app B ≫ ((laxLiftUniversalFun F A ω).toCatHom :
      (laxLiftCowedge F A).pt ⟶ ω.pt) = ω.app B := by
  apply Cat.ext
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun {p₁ p₂} h ↦ ?_
  let g₁ := ((homProdDown F A B B).obj p₁).1
  let y₁ := ((homProdDown F A B B).obj p₁).2
  let y₂ := ((homProdDown F A B B).obj p₂).2
  change (ω.app B).toFunctor.map (homProdPtMor F A (𝟙 g₁) (((homProdDown F A B B).map h).2 ≫
        eqToHom (strict_map_id_obj F B y₂).symm)) ≫
      (ω.cell (𝟙 B)).toNatTrans.app (homProdPtObj F A B B g₁ y₂) ≫
      (ω.app B).toFunctor.map
        (homProdPtMor F A (eqToHom (Strict.id_comp g₁) ≫ ((homProdDown F A B B).map h).1) (𝟙 y₂)) =
    eqToHom rfl ≫ (ω.app B).toFunctor.map h ≫ eqToHom rfl
  have h₁ : homProdPtMor F A (𝟙 g₁) (((homProdDown F A B B).map h).2 ≫
        eqToHom (strict_map_id_obj F B y₂).symm) =
      homProdPtMor F A (𝟙 g₁) ((homProdDown F A B B).map h).2 ≫
        eqToHom (congrArg (fun y' ↦ homProdPtObj F A B B g₁ y')
          (strict_map_id_obj F B y₂).symm) := by
    have hE : homProdPtMor F A (𝟙 g₁) (eqToHom (strict_map_id_obj F B y₂).symm) =
        eqToHom (congrArg (fun y' ↦ homProdPtObj F A B B g₁ y')
          (strict_map_id_obj F B y₂).symm) := by
      dsimp only [homProdPtMor, homProdPtObj]; rw [← prod_eqToHom_snd, eqToHom_map]
    rw [← hE]; dsimp only [homProdPtMor]; rw [← Functor.map_comp]
    exact congrArg (homProdUp F A B B).map (Prod.ext (by simp) rfl)
  have h₂ : homProdPtMor F A (eqToHom (Strict.id_comp g₁) ≫ ((homProdDown F A B B).map h).1)
        (𝟙 y₂) =
      eqToHom (congrArg (fun g' ↦ homProdPtObj F A B B g' y₂) (Strict.id_comp g₁)) ≫
        homProdPtMor F A ((homProdDown F A B B).map h).1 (𝟙 y₂) := by
    have hE : homProdPtMor F A (eqToHom (Strict.id_comp g₁)) (𝟙 y₂) =
        eqToHom (congrArg (fun g' ↦ homProdPtObj F A B B g' y₂) (Strict.id_comp g₁)) := by
      dsimp only [homProdPtMor, homProdPtObj]; rw [← prod_eqToHom_fst, eqToHom_map]
    rw [← hE]; dsimp only [homProdPtMor]; rw [← Functor.map_comp]
    exact congrArg (homProdUp F A B B).map (Prod.ext rfl (by simp))
  have hcomp : homProdPtMor F A (𝟙 g₁) ((homProdDown F A B B).map h).2 ≫
        homProdPtMor F A ((homProdDown F A B B).map h).1 (𝟙 y₂) = h := by
    dsimp only [homProdPtMor]; rw [← Functor.map_comp]
    have hp : ((𝟙 g₁, ((homProdDown F A B B).map h).2) : (g₁, y₁) ⟶ (g₁, y₂)) ≫
        (((homProdDown F A B B).map h).1, 𝟙 y₂) = (homProdDown F A B B).map h :=
      Prod.ext (Category.id_comp _) (Category.comp_id _)
    rw [hp]; rfl
  have h1' := (congrArg (ω.app B).toFunctor.map h₁).trans
    ((Functor.map_comp _ _ _).trans (congrArg (_ ≫ ·) (eqToHom_map _ _)))
  have h2' := (congrArg (ω.app B).toFunctor.map h₂).trans
    ((Functor.map_comp _ _ _).trans (congrArg (· ≫ _) (eqToHom_map _ _)))
  have h3' := (Functor.map_comp _ _ _).symm.trans (congrArg (ω.app B).toFunctor.map hcomp)
  exact cat_comm_aux h1' (cowedge_cell_id_app ω B (homProdPtObj F A B B g₁ y₂)) h2' h3'

private lemma laxLift_universal_comm_cell (F : StrictPseudofunctor C Cat.{v₁, u₁}) (A : C)
    (ω : LaxCowedge (homProdBifunctor F A)) {B₁ B₂ : C} (s : B₂ ⟶ B₁) :
    (laxLiftCowedge F A).cell s ▷ ((laxLiftUniversalFun F A ω).toCatHom :
        (laxLiftCowedge F A).pt ⟶ ω.pt) =
      eqToHom (by
          let u : (laxLiftCowedge F A).pt ⟶ ω.pt := (laxLiftUniversalFun F A ω).toCatHom
          exact (Strict.assoc _ _ u).trans (congrArg _ (laxLift_universal_comm F A ω B₁))) ≫
        ω.cell s ≫
        eqToHom (by
          let u : (laxLiftCowedge F A).pt ⟶ ω.pt := (laxLiftUniversalFun F A ω).toCatHom
          exact ((Strict.assoc _ _ u).trans
            (congrArg _ (laxLift_universal_comm F A ω B₂))).symm) := by
  apply Cat.Hom₂.ext; ext p
  simp only [Cat.Hom₂.comp_app, Cat.eqToHom_app]
  let g := ((homProdDown F A B₁ B₂).obj p).1
  let y := ((homProdDown F A B₁ B₂).obj p).2
  change (ω.app B₁).toFunctor.map (homProdPtMor F A (𝟙 g) (𝟙 ((F.map s).toFunctor.obj y))) ≫
      (ω.cell s).toNatTrans.app (homProdPtObj F A B₁ B₂ g y) ≫
      (ω.app B₂).toFunctor.map (homProdPtMor F A (𝟙 (s ≫ g)) (𝟙 y)) =
    eqToHom rfl ≫ (ω.cell s).toNatTrans.app (homProdPtObj F A B₁ B₂ g y) ≫ eqToHom rfl
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  have h1 : (ω.app B₁).toFunctor.map
      (homProdPtMor F A (𝟙 g) (𝟙 ((F.map s).toFunctor.obj y))) = 𝟙 _ :=
    (congrArg (ω.app B₁).toFunctor.map
      ((homProdUp F A B₁ B₁).map_id (g, (F.map s).toFunctor.obj y))).trans
      (CategoryTheory.Functor.map_id _ _)
  have h2 : (ω.app B₂).toFunctor.map (homProdPtMor F A (𝟙 (s ≫ g)) (𝟙 y)) = 𝟙 _ :=
    (congrArg (ω.app B₂).toFunctor.map
      ((homProdUp F A B₂ B₂).map_id (s ≫ g, y))).trans (CategoryTheory.Functor.map_id _ _)
  exact ((congrArg (· ≫ _) h1).trans (Category.id_comp _)).trans
    ((congrArg (_ ≫ ·) h2).trans (Category.comp_id _))

private lemma cat_hom₂_comm_cell_app {D₁ D₂ D₃ : Cat.{v', u'}} {f₁ f₂ : D₁ ⟶ D₂}
    {g₁ g₂ : D₁ ⟶ D₃} {m : D₂ ⟶ D₃} {η : f₁ ⟶ f₂} {θ : g₁ ⟶ g₂}
    {h₁ : f₁ ≫ m = g₁} {h₂ : g₂ = f₂ ≫ m}
    (hc : η ▷ m = eqToHom h₁ ≫ θ ≫ eqToHom h₂) (p : D₁) :
    m.toFunctor.map (η.toNatTrans.app p) =
      eqToHom (congrArg (fun k ↦ k.toFunctor.obj p) h₁) ≫ θ.toNatTrans.app p ≫
        eqToHom (congrArg (fun k ↦ k.toFunctor.obj p) h₂) := by
  have h := congrArg (fun α ↦ α.toNatTrans.app p) hc
  simpa only [Cat.whiskerRight_app, Cat.Hom₂.comp_app, Cat.eqToHom_app] using h

private lemma laxLift_universal_uniq (F : StrictPseudofunctor C Cat.{v₁, u₁}) (A : C)
    (ω : LaxCowedge (homProdBifunctor F A))
    (m : LaxCowedgeHom (laxLiftCowedge F A) ω) :
    m = ⟨(laxLiftUniversalFun F A ω).toCatHom,
      laxLift_universal_comm F A ω, laxLift_universal_comm_cell F A ω⟩ := by
  apply LaxCowedgeHom.ext; apply Cat.ext
  have hobj : ∀ x : LaxLiftObj F A,
      m.hom.toFunctor.obj x =
        (ω.app x.base).toFunctor.obj (homProdPtObj F A x.base x.base x.mor x.elem) := fun x ↦
    congrArg (fun k ↦ k.toFunctor.obj (homProdPtObj F A x.base x.base x.mor x.elem))
      (m.comm x.base)
  have hfac : ∀ {x₁ x₂ : LaxLiftObj F A} (φ : LaxLiftPreHom x₁ x₂),
      LaxLiftHom.mk φ =
        ((laxLiftCowedge F A).app x₁.base).toFunctor.map (homProdPtMor F A (𝟙 x₁.mor) φ.hom) ≫
          ((laxLiftCowedge F A).cell φ.s).toNatTrans.app
            (homProdPtObj F A x₁.base x₂.base x₁.mor x₂.elem) ≫
          ((laxLiftCowedge F A).app x₂.base).toFunctor.map
            (homProdPtMor F A φ.cell (𝟙 x₂.elem)) := by
    intro x₁ x₂ φ
    change LaxLiftHom.mk φ =
      (LaxLiftHom.mk ⟨𝟙 x₁.base, eqToHom (Strict.id_comp x₁.mor) ≫ 𝟙 x₁.mor,
          φ.hom ≫ eqToHom (strict_map_id_obj F x₁.base _).symm⟩ :
        x₁ ⟶ ⟨x₁.base, x₁.mor, (F.map φ.s).toFunctor.obj x₂.elem⟩) ≫
      (LaxLiftHom.mk ⟨φ.s, 𝟙 (φ.s ≫ x₁.mor), 𝟙 _⟩ :
        ⟨x₁.base, x₁.mor, (F.map φ.s).toFunctor.obj x₂.elem⟩ ⟶
          ⟨x₂.base, φ.s ≫ x₁.mor, x₂.elem⟩) ≫
      (LaxLiftHom.mk ⟨𝟙 x₂.base, eqToHom (Strict.id_comp (φ.s ≫ x₁.mor)) ≫ φ.cell,
          𝟙 x₂.elem ≫ eqToHom (strict_map_id_obj F x₂.base x₂.elem).symm⟩ :
        ⟨x₂.base, φ.s ≫ x₁.mor, x₂.elem⟩ ⟶ x₂)
    apply congrArg LaxLiftHom.mk
    rw [LaxLiftPreHom.comp_mk, LaxLiftPreHom.comp_mk]
    refine LaxLiftPreHom.ext_mk' (by simp) ?_ ?_
    · simp [whiskerLeft_eqToHom]
    · simp [strict_map_id_map, eqToHom_map]
  refine CategoryTheory.Functor.ext hobj ?_
  intro (x₁ : LaxLiftObj F A) (x₂ : LaxLiftObj F A) h
  refine Quot.inductionOn h fun φ ↦ ?_
  have h1 : m.hom.toFunctor.map (LaxLiftHom.mk φ) =
      m.hom.toFunctor.map
        (((laxLiftCowedge F A).app x₁.base).toFunctor.map (homProdPtMor F A (𝟙 x₁.mor) φ.hom)) ≫
      m.hom.toFunctor.map
        (((laxLiftCowedge F A).cell φ.s).toNatTrans.app
          (homProdPtObj F A x₁.base x₂.base x₁.mor x₂.elem)) ≫
      m.hom.toFunctor.map
        (((laxLiftCowedge F A).app x₂.base).toFunctor.map
          (homProdPtMor F A φ.cell (𝟙 x₂.elem))) := by
    rw [hfac φ]
    exact (m.hom.toFunctor.map_comp _ _).trans (congrArg (_ ≫ ·) (m.hom.toFunctor.map_comp _ _))
  have hm1 : m.hom.toFunctor.map
      (((laxLiftCowedge F A).app x₁.base).toFunctor.map (homProdPtMor F A (𝟙 x₁.mor) φ.hom)) =
      eqToHom (hobj x₁) ≫ (ω.app x₁.base).toFunctor.map (homProdPtMor F A (𝟙 x₁.mor) φ.hom) ≫
        eqToHom (congrArg (fun k ↦ k.toFunctor.obj
          (homProdPtObj F A x₁.base x₁.base x₁.mor ((F.map φ.s).toFunctor.obj x₂.elem)))
          (m.comm x₁.base)).symm :=
    CategoryTheory.Functor.congr_hom (congrArg Cat.Hom.toFunctor (m.comm x₁.base))
      (homProdPtMor F A (𝟙 x₁.mor) φ.hom)
  have hm2 : m.hom.toFunctor.map
      (((laxLiftCowedge F A).app x₂.base).toFunctor.map (homProdPtMor F A φ.cell (𝟙 x₂.elem))) =
      eqToHom (congrArg (fun k ↦ k.toFunctor.obj
          (homProdPtObj F A x₂.base x₂.base (φ.s ≫ x₁.mor) x₂.elem)) (m.comm x₂.base)) ≫
        (ω.app x₂.base).toFunctor.map (homProdPtMor F A φ.cell (𝟙 x₂.elem)) ≫
        eqToHom (hobj x₂).symm :=
    CategoryTheory.Functor.congr_hom (congrArg Cat.Hom.toFunctor (m.comm x₂.base))
      (homProdPtMor F A φ.cell (𝟙 x₂.elem))
  have hmc : m.hom.toFunctor.map
      (((laxLiftCowedge F A).cell φ.s).toNatTrans.app
        (homProdPtObj F A x₁.base x₂.base x₁.mor x₂.elem)) =
      eqToHom (congrArg (fun k ↦ k.toFunctor.obj
          (homProdPtObj F A x₁.base x₁.base x₁.mor ((F.map φ.s).toFunctor.obj x₂.elem)))
          (m.comm x₁.base)) ≫
        (ω.cell φ.s).toNatTrans.app (homProdPtObj F A x₁.base x₂.base x₁.mor x₂.elem) ≫
        eqToHom (congrArg (fun k ↦ k.toFunctor.obj
          (homProdPtObj F A x₂.base x₂.base (φ.s ≫ x₁.mor) x₂.elem)) (m.comm x₂.base)).symm :=
    cat_hom₂_comm_cell_app (m.comm_cell φ.s) (homProdPtObj F A x₁.base x₂.base x₁.mor x₂.elem)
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

/-- Proposition 4.2: `laxLiftCowedge F A` is a lax coend of `C(-, A) × F(-)`
(an initial object in `LaxCowedge (homProdBifunctor F A)`). -/
noncomputable def laxLift_isLaxCoend (F : StrictPseudofunctor C Cat.{v₁, u₁}) (A : C) :
    IsLaxCoend (laxLiftCowedge F A) :=
  Limits.IsInitial.ofUniqueHom
    (fun ω ↦ ⟨(laxLiftUniversalFun F A ω).toCatHom,
      laxLift_universal_comm F A ω, laxLift_universal_comm_cell F A ω⟩)
    (laxLift_universal_uniq F A)

end Prop42Coend

end Papers.arxiv_2210_01720

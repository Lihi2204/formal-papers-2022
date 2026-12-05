module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward Morehouse, "$2$-Categories from a
   Gray Perspective", arXiv:2203.08783, https://arxiv.org/abs/2203.08783. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.HigherDimensional.GrayCategory.Sesquicategory
public import PaperLib.CategoryTheory.HigherDimensional.GrayCategory.BoxCategory
public import PaperLib.CategoryTheory.HigherDimensional.GrayCategory.OplaxGray
public import PaperLib.CategoryTheory.HigherDimensional.GrayCategory.LaxGray
public import PaperLib.CategoryTheory.HigherDimensional.GrayCategory.TwoFunctor
public import PaperLib.CategoryTheory.HigherDimensional.GrayCategory.OplaxTwoTrans
public import PaperLib.CategoryTheory.HigherDimensional.GrayCategory.TwoCatGray

/-!
# Global Elements of 2-Categories and Gray-Interchanger Component Recovery

Formalizes Section 4 (*"Morphisms Between $2$-Categories"*) of Edward Morehouse's
*"$2$-Categories from a Gray Perspective"* (`arXiv:2203.08783v1`, CC BY 4.0) on `TwoCat` and
`TwoCategory` under standard Lean axioms:

1. **Global elements of a $2$-category `C : TwoCat.{u}`**:
   - $0$-cells `A : C` ↔ strict $2$-functors `globalObj A : TwoCat.terminal.{u} ⟶ C`
     (`globalObjEquiv`).
   - $1$-cells `f : A ⟶ B` ↔ oplax $2$-natural transformations `globalHom f : globalObj A ⟶
     globalObj B` whose unique arrow component is forced to be `eqToHom` by `nat_id`
     (`globalHom_nat_unique`, `globalHomEquiv`, `globalHom_id`, `globalHom_comp`).
   - $2$-cells `φ : f ⟶ f'` ↔ modifications `globalCell φ : globalHom f ⟶ globalHom f'`
     preserving vertical and horizontal compositions (`globalCellEquiv`, `globalCell_id`,
     `globalCell_comp`, `globalCell_hComp₂`).
   - Strict isomorphism of $2$-categories `globalElementsTwoCatIso : GlobalElementsTwoCat C ≅ C` in
     `TwoCat.{u}` between `BoxCategory.homTwoCategory TwoCat.terminal.{u} C` and `C`.
2. **Gray-interchanger recovery of component presentations**:
   - Preservation of horizontal identity $2$-cells (`twoFunctor_preserves_horizontal_id`) and
     prefixing a strict $2$-functor `F : C ⟶ D` via surface composition and $2$- and $3$-whiskering
     (`globalObj_comp_twoFunctor`, `globalHom_map_twoFunctor`, `globalCell_map₂_twoFunctor`,
     `surface_diagram_twoFunctor_grid`).
   - Recovering oplax transformation components `(globalObj A ◁₂ α).app terminalPt = α.app A` and
     `(OplaxGrayCategory.interchange (globalHom f) α).app terminalPt = α.nat f` definitionally,
     and deriving arrow-composition compatibility (`\eqref{transformation arrow composition
     compatibility}`) and disk naturality (`\eqref{transformation naturality for disks}`) directly
     from `OplaxGrayCategory.interchange_id_left`, `OplaxGrayCategory.interchange_comp_left`, and
     `OplaxGrayCategory.interchange_natural_left` in `TwoCat`.
   - Characterizations of pseudo and strict transformations via Gray-interchanger projections
     (`IsPseudoTwoTrans`, `IsStrictTwoTrans`, `isPseudoTwoTrans_iff_interchange_isIso`).
   - Recovering modification components `(globalObj A ◁₃ μ).app terminalPt = μ.app A` and deriving
     arrow naturality (`\eqref{modification naturality for arrows}`) directly from
     `OplaxGrayCategory.interchange_natural_right` in `TwoCat`, plus concrete non-degenerate
     instantiations on `walkArrowTwoCat` and `walkCellTwoCat`
     (`walkTwoCat_globalElements_nontrivial`).

## Source correspondence

- `content/parts/2-category_morphisms.tex` (Section 4, lines 1–485):
  Definitions of $2$-functor (lines 15–54), oplax/lax/pseudo/strict transformation (lines 135–172),
  `\eqref{transformation arrow composition compatibility}` (lines 152–156, 210–280),
  `\eqref{transformation naturality for disks}` (lines 160–162, 281–355), modification (lines
  372–390), and `\eqref{modification naturality for arrows}` (lines 386–388, 392–485).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_08783

open CategoryTheory
open scoped CategoryTheory.Sesquicategory CategoryTheory.TwoCategory CategoryTheory.BoxCategory

universe u

section TwoCatEvalHelpers

private lemma twoCat_trans_comp_app {C D : TwoCat.{u}} {F G H : C ⟶ D}
    (α : F ⟶ G) (β : G ⟶ H) (A : C) : (α ≫ β).app A = α.app A ≫ β.app A := rfl

private lemma twoCat_trans_eqToHom_app {C D : TwoCat.{u}} {F G : C ⟶ D}
    (h : F = G) (A : C) :
    (eqToHom h : F ⟶ G).app A = eqToHom (congrArg (fun K : C ⟶ D => K.obj A) h) := by
  cases h; rfl

private lemma twoCat_mod_id_app {C D : TwoCat.{u}} {F G : C ⟶ D}
    (α : F ⟶ G) (A : C) : (𝟙 α : α ⟶ α).app A = 𝟙 (α.app A) := rfl

private lemma twoCat_mod_comp_app {C D : TwoCat.{u}} {F G : C ⟶ D}
    {α β γ : F ⟶ G} (Γ : α ⟶ β) (Δ : β ⟶ γ) (A : C) :
    (Γ ≫ Δ).app A = Γ.app A ≫ Δ.app A := rfl

private lemma twoCat_mod_eqToHom_app {C D : TwoCat.{u}} {F G : C ⟶ D}
    {α β : F ⟶ G} (h : α = β) (A : C) :
    (eqToHom h : α ⟶ β).app A = eqToHom (congrArg (fun τ : F ⟶ G => τ.app A) h) := by
  cases h; rfl

private lemma hComp₂_id_framing {P : Type*} [TwoCategory P] {X Y : P}
    {m m' : X ⟶ Y} (u : X ⟶ X) (v : Y ⟶ Y) (hu : u = 𝟙 X) (hv : v = 𝟙 Y)
    (ψ : m ⟶ m') (h1 : m = u ≫ m ≫ v) (h2 : u ≫ m' ≫ v = m') :
    ψ = eqToHom h1 ≫ (𝟙 u ·₂ (ψ ·₂ 𝟙 v)) ≫ eqToHom h2 := by
  subst hu; subst hv
  simp [TwoCategory.id_hComp₂, TwoCategory.hComp₂_id]

end TwoCatEvalHelpers

/-! ## Global Elements of a 2-Category (`TwoCat.terminal.{u} ⟶ C`) -/

section GlobalElements

/-- The unique $0$-cell `⋆` of the singleton $2$-category `TwoCat.terminal.{u}`. -/
@[expose] def terminalPt : TwoCat.terminal.{u} := ⟨PUnit.unit⟩
theorem terminalPt_def : terminalPt.{u} = (⟨PUnit.unit⟩ : TwoCat.terminal.{u}) := by rfl

theorem terminalPt_eq (x : TwoCat.terminal.{u}) : x = terminalPt.{u} := by
  rcases x with ⟨⟨⟩⟩; rfl

theorem terminalHom_eq (u : terminalPt.{u} ⟶ terminalPt.{u}) : u = 𝟙 terminalPt.{u} := by
  rcases u with ⟨⟨⟩⟩; rfl

private lemma heq_id_of_eq {P : Type*} [Category P] {a b : P} (h : a = b) :
    HEq (𝟙 a) (𝟙 b) := by subst h; rfl

/-- Global element $2$-functor `1 ⟶ C` picking out a $0$-cell `A : C`. -/
@[expose] def globalObj {C : TwoCat.{u}} (A : C) : TwoCat.terminal.{u} ⟶ C where
  obj _ := A
  map _ := 𝟙 A
  map₂ _ := 𝟙 (𝟙 A)
  map_id _ := rfl
  map_comp _ _ := (Category.id_comp (𝟙 A)).symm
  map₂_id _ := rfl
  map₂_comp _ _ := (Category.id_comp (𝟙 (𝟙 A))).symm
  map₂_whiskerLeft _ _ := by simp
  map₂_whiskerRight _ _ := by simp
theorem globalObj_def {C : TwoCat.{u}} (A : C) : (globalObj A).obj = fun _ => A := by rfl
@[simp] theorem globalObj_obj {C : TwoCat.{u}} (A : C) (x : TwoCat.terminal.{u}) :
    (globalObj A).obj x = A := by rfl
@[simp] theorem globalObj_map {C : TwoCat.{u}} (A : C) {x y : TwoCat.terminal.{u}} (u : x ⟶ y) :
    (globalObj A).map u = 𝟙 A := by rfl
@[simp] theorem globalObj_map₂ {C : TwoCat.{u}} (A : C) {x y : TwoCat.terminal.{u}}
    {u v : x ⟶ y} (α : u ⟶ v) : (globalObj A).map₂ α = 𝟙 (𝟙 A) := by rfl

/-- Bijection `C.Carrier ≃ (TwoCat.terminal.{u} ⟶ C)` identifying $0$-cells of `C` with strict
$2$-functors out of the singleton $2$-category `1`. -/
def globalObjEquiv (C : TwoCat.{u}) : C.Carrier ≃ (TwoCat.terminal.{u} ⟶ C) where
  toFun := globalObj
  invFun F := F.obj terminalPt
  left_inv _ := rfl
  right_inv F := by
    refine TwoFunctor.ext (funext fun x => by rw [terminalPt_eq x]; rfl)
      (fun {x y} u => ?_) (fun {x y u v} α => ?_)
    · rcases x with ⟨⟨⟩⟩; rcases y with ⟨⟨⟩⟩; rcases u with ⟨⟨⟩⟩
      exact heq_of_eq (F.map_id terminalPt).symm
    · rcases x with ⟨⟨⟩⟩; rcases y with ⟨⟨⟩⟩; rcases u with ⟨⟨⟩⟩
      rcases v with ⟨⟨⟩⟩; rcases α with ⟨⟨⟩⟩
      exact (heq_id_of_eq (F.map_id terminalPt).symm).trans
        (heq_of_eq (F.map₂_id (𝟙 terminalPt)).symm)
@[simp] theorem globalObjEquiv_apply (C : TwoCat.{u}) (A : C) :
    globalObjEquiv C A = globalObj A := by rfl
@[simp] theorem globalObjEquiv_symm_apply (C : TwoCat.{u}) (F : TwoCat.terminal.{u} ⟶ C) :
    (globalObjEquiv C).symm F = F.obj terminalPt := by rfl

/-- Global element oplax $2$-natural transformation `globalObj A ⟶ globalObj B` picking out a
$1$-cell `f : A ⟶ B` in `C`. -/
@[expose] def globalHom {C : TwoCat.{u}} {A B : C} (f : A ⟶ B) : globalObj A ⟶ globalObj B where
  app _ := f
  nat _ := eqToHom ((Category.id_comp f).trans (Category.comp_id f).symm)
  nat_id _ := rfl
  nat_comp _ _ := by
    erw [Sesquicategory.whiskerLeft_eqToHom, Sesquicategory.whiskerRight_eqToHom,
      eqToHom_trans_assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_trans]
  nat_naturality _ := by
    erw [Sesquicategory.id_whiskerRight, Sesquicategory.whiskerLeft_id]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
theorem globalHom_def {C : TwoCat.{u}} {A B : C} (f : A ⟶ B) :
    (globalHom f).app = fun _ => f := by rfl
@[simp] theorem globalHom_app {C : TwoCat.{u}} {A B : C} (f : A ⟶ B) (x : TwoCat.terminal.{u}) :
    (globalHom f).app x = f := by rfl
@[simp] theorem globalHom_nat {C : TwoCat.{u}} {A B : C} (f : A ⟶ B)
    {x y : TwoCat.terminal.{u}} (u : x ⟶ y) :
    (globalHom f).nat u = eqToHom ((Category.id_comp f).trans (Category.comp_id f).symm) := by rfl

/-- For any oplax transformation `η : globalObj A ⟶ globalObj B`, its arrow-component disk on any
arrow `u : terminalPt ⟶ terminalPt` of `1` is uniquely forced by `η.nat_id` to be `eqToHom`. -/
theorem globalHom_nat_unique {C : TwoCat.{u}} {A B : C} (η : globalObj A ⟶ globalObj B)
    (u : terminalPt.{u} ⟶ terminalPt.{u}) :
    η.nat u =
      eqToHom ((Category.id_comp (η.app terminalPt)).trans
        (Category.comp_id (η.app terminalPt)).symm) := by
  rcases u with ⟨⟨⟩⟩
  exact η.nat_id terminalPt

/-- Bijection `(A ⟶ B) ≃ (globalObj A ⟶ globalObj B)` identifying $1$-cells in `C` with oplax
transformations between constant $2$-functors from `1`. -/
def globalHomEquiv {C : TwoCat.{u}} (A B : C) : (A ⟶ B) ≃ (globalObj A ⟶ globalObj B) where
  toFun := globalHom
  invFun η := η.app terminalPt
  left_inv _ := rfl
  right_inv η := by
    refine OplaxTwoTrans.ext (fun x => by rw [terminalPt_eq x]; rfl) (fun {x y} u => ?_)
    rcases x with ⟨⟨⟩⟩; rcases y with ⟨⟨⟩⟩; rcases u with ⟨⟨⟩⟩
    have hη := η.nat_id terminalPt
    erw [globalHom_nat, hη, eqToHom_trans_assoc, eqToHom_trans]
    rfl

@[simp] theorem globalHomEquiv_apply {C : TwoCat.{u}} (A B : C) (f : A ⟶ B) :
    globalHomEquiv A B f = globalHom f := by rfl

@[simp] theorem globalHomEquiv_symm_apply {C : TwoCat.{u}} (A B : C)
    (η : globalObj A ⟶ globalObj B) : (globalHomEquiv A B).symm η = η.app terminalPt := by rfl

/-- `globalHom` preserves identity $1$-cells. -/
@[simp] theorem globalHom_id {C : TwoCat.{u}} (A : C) :
    globalHom (𝟙 A) = 𝟙 (globalObj A) :=
  (globalHomEquiv A A).symm.injective rfl

/-- `globalHom` preserves composition of $1$-cells
(`globalHom (f ≫ g) = globalHom f ≫ globalHom g`). -/
@[simp] theorem globalHom_comp {C : TwoCat.{u}} {A B D : C} (f : A ⟶ B) (g : B ⟶ D) :
    globalHom (f ≫ g) = globalHom f ≫ globalHom g := by
  refine OplaxTwoTrans.ext (fun _ => rfl) (fun {x y} u => ?_)
  rcases x with ⟨⟨⟩⟩; rcases y with ⟨⟨⟩⟩; rcases u with ⟨⟨⟩⟩
  have h1 : (globalHom f ≫ globalHom g).nat (𝟙 terminalPt) = _ :=
    ((globalHom f).vcomp (globalHom g)).nat_id terminalPt
  erw [globalHom_nat, h1, eqToHom_trans_assoc, eqToHom_trans]
  rfl

/-- Global element modification `globalHom f ⟶ globalHom f'` picking out a $2$-cell `φ : f ⟶ f'`
in `C`. -/
@[expose] def globalCell {C : TwoCat.{u}} {A B : C} {f f' : A ⟶ B} (φ : f ⟶ f') :
    globalHom f ⟶ globalHom f' where
  app _ := φ
  nat _ := by
    erw [Sesquicategory.id_whiskerLeft, Sesquicategory.whiskerRight_id,
      globalHom_nat, globalHom_nat, Category.assoc, Category.assoc,
      eqToHom_trans, eqToHom_trans_assoc]
    rfl

theorem globalCell_def {C : TwoCat.{u}} {A B : C} {f f' : A ⟶ B} (φ : f ⟶ f') :
    (globalCell φ).app = fun _ => φ := by rfl

@[simp] theorem globalCell_app {C : TwoCat.{u}} {A B : C} {f f' : A ⟶ B} (φ : f ⟶ f')
    (x : TwoCat.terminal.{u}) : (globalCell φ).app x = φ := by rfl

/-- Bijection `(f ⟶ f') ≃ (globalHom f ⟶ globalHom f')` identifying $2$-cells in `C` with
modifications between global $1$-cell transformations. -/
def globalCellEquiv {C : TwoCat.{u}} {A B : C} (f f' : A ⟶ B) :
    (f ⟶ f') ≃ (globalHom f ⟶ globalHom f') where
  toFun := globalCell
  invFun Γ := Γ.app terminalPt
  left_inv _ := rfl
  right_inv Γ := TwoModification.hom_ext (fun x => by rw [terminalPt_eq x]; rfl)

@[simp] theorem globalCellEquiv_apply {C : TwoCat.{u}} {A B : C} (f f' : A ⟶ B) (φ : f ⟶ f') :
    globalCellEquiv f f' φ = globalCell φ := by rfl

@[simp] theorem globalCellEquiv_symm_apply {C : TwoCat.{u}} {A B : C} (f f' : A ⟶ B)
    (Γ : globalHom f ⟶ globalHom f') :
    (globalCellEquiv f f').symm Γ = Γ.app terminalPt := by rfl

/-- `globalCell` preserves vertical identity $2$-cells. -/
@[simp] theorem globalCell_id {C : TwoCat.{u}} {A B : C} (f : A ⟶ B) :
    globalCell (𝟙 f) = 𝟙 (globalHom f) :=
  TwoModification.hom_ext (fun _ => rfl)

/-- `globalCell` preserves vertical composition of $2$-cells. -/
@[simp] theorem globalCell_comp {C : TwoCat.{u}} {A B : C} {f f' f'' : A ⟶ B}
    (φ : f ⟶ f') (ψ : f' ⟶ f'') :
    globalCell (φ ≫ ψ) = globalCell φ ≫ globalCell ψ :=
  TwoModification.hom_ext (fun _ => rfl)

/-- `globalCell` intertwines horizontal $2$-cell composition `·₂` in `C` with horizontal $3$-cell
composition `·₃` in `TwoCat` along `globalHom_comp`. -/
theorem globalCell_hComp₂ {C : TwoCat.{u}} {A B D : C} {f f' : A ⟶ B} {g g' : B ⟶ D}
    (φ : f ⟶ f') (ψ : g ⟶ g') :
    globalCell (φ ·₂ ψ) =
      eqToHom (globalHom_comp f g) ≫ (globalCell φ ·₃ globalCell ψ) ≫
        eqToHom (globalHom_comp f' g').symm := by
  apply TwoModification.hom_ext
  intro x
  rw [terminalPt_eq x, twoCat_mod_comp_app, twoCat_mod_comp_app,
    twoCat_mod_eqToHom_app, twoCat_mod_eqToHom_app, TwoCat.hComp₃_twoCat_app]
  change φ ·₂ ψ = eqToHom rfl ≫ (φ ·₂ ψ) ≫ eqToHom rfl
  simp

/-- Bundled $2$-category `(1 ⟶ C)` of global elements of `C`, carrying the hom $2$-category
structure `BoxCategory.homTwoCategory TwoCat.terminal.{u} C` of `TwoCat`. -/
@[expose]
noncomputable def GlobalElementsTwoCat (C : TwoCat.{u}) : TwoCat.{u} :=
  @TwoCat.mk (TwoCat.terminal.{u} ⟶ C) (BoxCategory.homTwoCategory TwoCat.terminal.{u} C)

@[simp]
theorem globalElementsTwoCat_carrier (C : TwoCat.{u}) :
    (GlobalElementsTwoCat C).Carrier = (TwoCat.terminal.{u} ⟶ C) := by rfl

/-- Strict $2$-functor `C ⟶ GlobalElementsTwoCat C` sending `(A, f, φ)` to
`(globalObj A, globalHom f, globalCell φ)`. -/
noncomputable def toGlobalElementsTwoFunctor (C : TwoCat.{u}) :
    C ⟶ GlobalElementsTwoCat C where
  obj A := globalObj A
  map f := globalHom f
  map₂ φ := globalCell φ
  map_id A := globalHom_id A
  map_comp f g := globalHom_comp f g
  map₂_id f := globalCell_id f
  map₂_comp φ ψ := globalCell_comp φ ψ
  map₂_whiskerLeft {A B E} f {g₁ g₂} β := by
    change globalCell (f ◁₂ β) =
      eqToHom (globalHom_comp f g₁) ≫ ((𝟙 (globalHom f)) ·₃ globalCell β) ≫
        eqToHom (globalHom_comp f g₂).symm
    rw [← globalCell_id f, ← globalCell_hComp₂ (𝟙 f) β, TwoCategory.id_hComp₂]
  map₂_whiskerRight {A B E} {f₁ f₂} α g := by
    change globalCell (α ▷₂ g) =
      eqToHom (globalHom_comp f₁ g) ≫ (globalCell α ·₃ 𝟙 (globalHom g)) ≫
        eqToHom (globalHom_comp f₂ g).symm
    rw [← globalCell_id g, ← globalCell_hComp₂ α (𝟙 g), TwoCategory.hComp₂_id]

/-- Strict $2$-functor `GlobalElementsTwoCat C ⟶ C` evaluating global elements at `terminalPt`. -/
noncomputable def fromGlobalElementsTwoFunctor (C : TwoCat.{u}) :
    GlobalElementsTwoCat C ⟶ C where
  obj F := F.obj terminalPt
  map η := η.app terminalPt
  map₂ Γ := Γ.app terminalPt
  map_id _ := rfl
  map_comp _ _ := rfl
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  map₂_whiskerLeft {F G H} (η : F ⟶ G) {θ₁ θ₂ : G ⟶ H} (Δ : θ₁ ⟶ θ₂) := by
    change ((𝟙 η) ·₃ Δ).app terminalPt =
      eqToHom rfl ≫ (η.app terminalPt ◁₂ Δ.app terminalPt) ≫ eqToHom rfl
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact TwoCategory.id_hComp₂ (η.app terminalPt) (Δ.app terminalPt)
  map₂_whiskerRight {F G H} {η₁ η₂ : F ⟶ G} (Γ : η₁ ⟶ η₂) (θ : G ⟶ H) := by
    change (Γ ·₃ 𝟙 θ).app terminalPt =
      eqToHom rfl ≫ (Γ.app terminalPt ▷₂ θ.app terminalPt) ≫ eqToHom rfl
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact TwoCategory.hComp₂_id (Γ.app terminalPt) (θ.app terminalPt)

private lemma from_to_map_heq {C : TwoCat.{u}} {F G : TwoCat.terminal.{u} ⟶ C}
    (η : F ⟶ G) : HEq (globalHom (η.app terminalPt)) η := by
  obtain ⟨A, hF⟩ : ∃ A : C, F = globalObj A :=
    ⟨F.obj terminalPt, ((globalObjEquiv C).right_inv F).symm⟩
  obtain ⟨B, hG⟩ : ∃ B : C, G = globalObj B :=
    ⟨G.obj terminalPt, ((globalObjEquiv C).right_inv G).symm⟩
  cases hF; cases hG
  exact heq_of_eq ((globalHomEquiv A B).right_inv η)

private lemma from_to_map₂_heq {C : TwoCat.{u}} {F G : TwoCat.terminal.{u} ⟶ C}
    {η θ : F ⟶ G} (Γ : η ⟶ θ) : HEq (globalCell (Γ.app terminalPt)) Γ := by
  obtain ⟨A, hF⟩ : ∃ A : C, F = globalObj A :=
    ⟨F.obj terminalPt, ((globalObjEquiv C).right_inv F).symm⟩
  obtain ⟨B, hG⟩ : ∃ B : C, G = globalObj B :=
    ⟨G.obj terminalPt, ((globalObjEquiv C).right_inv G).symm⟩
  cases hF; cases hG
  obtain ⟨f, hη⟩ : ∃ f : A ⟶ B, η = globalHom f :=
    ⟨η.app terminalPt, ((globalHomEquiv A B).right_inv η).symm⟩
  obtain ⟨g, hθ⟩ : ∃ g : A ⟶ B, θ = globalHom g :=
    ⟨θ.app terminalPt, ((globalHomEquiv A B).right_inv θ).symm⟩
  cases hη; cases hθ
  exact heq_of_eq ((globalCellEquiv f g).right_inv Γ)

/-- **Global Elements Isomorphism**: for every small strict $2$-category `C : TwoCat.{u}`, the
hom $2$-category `GlobalElementsTwoCat C` (`BoxCategory.homTwoCategory TwoCat.terminal.{u} C`) is
strictly isomorphic to `C` in `TwoCat.{u}`. -/
noncomputable def globalElementsTwoCatIso (C : TwoCat.{u}) :
    GlobalElementsTwoCat C ≅ C where
  hom := fromGlobalElementsTwoFunctor C
  inv := toGlobalElementsTwoFunctor C
  hom_inv_id := TwoFunctor.ext
    (funext fun F => (globalObjEquiv C).right_inv F)
    (fun η => from_to_map_heq η)
    (fun Γ => from_to_map₂_heq Γ)
  inv_hom_id := TwoFunctor.ext rfl (fun _ => HEq.rfl) (fun _ => HEq.rfl)

@[simp]
theorem globalElementsTwoCatIso_hom (C : TwoCat.{u}) :
    (globalElementsTwoCatIso C).hom = fromGlobalElementsTwoFunctor C := by rfl

@[simp]
theorem globalElementsTwoCatIso_inv (C : TwoCat.{u}) :
    (globalElementsTwoCatIso C).inv = toGlobalElementsTwoFunctor C := by rfl

end GlobalElements

/-! ## Gray-Interchanger Recovery of Component Presentations -/

section GrayComponentRecovery

variable {C D : TwoCat.{u}}

/-- Every $2$-functor `F : C ⟶ D` preserves horizontal identity $2$-cells `𝟙 (𝟙 A)` along
`F.map_id A` (`2-category_morphisms.tex`, lines 46–53:
`F (1^2 A) = F (1 (1 A)) = 1 (F (1 A)) = 1 (1 (F A)) = 1^2 (F A)`). -/
theorem twoFunctor_preserves_horizontal_id (F : C ⟶ D) (A : C) :
    F.map₂ (𝟙 (𝟙 A)) =
      eqToHom (F.map_id A) ≫ 𝟙 (𝟙 (F.obj A)) ≫ eqToHom (F.map_id A).symm := by
  rw [F.map₂_id (𝟙 A)]
  simp

/-- Prefixing a $2$-functor `F : C ⟶ D` to a global $0$-cell `globalObj A` yields
`globalObj (F.obj A)`. -/
theorem globalObj_comp_twoFunctor (F : C ⟶ D) (A : C) :
    globalObj (F.obj A) = globalObj A ≫ F :=
  (globalObjEquiv D).symm.injective rfl

/-- Evaluating the right-whiskered global $1$-cell `globalHom f ▷₂ F` at `terminalPt` recovers
`F.map f` definitionally. -/
theorem whiskerRight_globalHom_app (F : C ⟶ D) {A B : C} (f : A ⟶ B) :
    (globalHom f ▷₂ F).app terminalPt = F.map f := by rfl

/-- Prefixing a $2$-functor `F : C ⟶ D` to a global $1$-cell `globalHom f` via right
$2$-whiskering yields `globalHom (F.map f)` along `globalObj_comp_twoFunctor`. -/
theorem globalHom_map_twoFunctor (F : C ⟶ D) {A B : C} (f : A ⟶ B) :
    globalHom (F.map f) =
      eqToHom (globalObj_comp_twoFunctor F A) ≫ (globalHom f ▷₂ F) ≫
        eqToHom (globalObj_comp_twoFunctor F B).symm := by
  refine OplaxTwoTrans.ext (fun x => ?_) (fun {x y} u => ?_)
  · rw [terminalPt_eq x, twoCat_trans_comp_app, twoCat_trans_comp_app,
      twoCat_trans_eqToHom_app, twoCat_trans_eqToHom_app]
    change F.map f = eqToHom rfl ≫ F.map f ≫ eqToHom rfl
    simp
  · rcases x with ⟨⟨⟩⟩; rcases y with ⟨⟨⟩⟩; rcases u with ⟨⟨⟩⟩
    let τ : globalObj (F.obj A) ⟶ globalObj (F.obj B) :=
      eqToHom (globalObj_comp_twoFunctor F A) ≫ (globalHom f ▷₂ F) ≫
        eqToHom (globalObj_comp_twoFunctor F B).symm
    have hτ := τ.nat_id terminalPt
    erw [globalHom_nat, hτ, eqToHom_trans_assoc, eqToHom_trans]
    rfl

/-- Evaluating the right-$3$-whiskered global $2$-cell `globalCell φ ▷₃ F` at `terminalPt` recovers
`F.map₂ φ` definitionally. -/
theorem whiskerRight₃_globalCell_app (F : C ⟶ D) {A B : C} {f f' : A ⟶ B} (φ : f ⟶ f') :
    (globalCell φ ▷₃ F).app terminalPt = F.map₂ φ := by rfl

/-- Prefixing a $2$-functor `F : C ⟶ D` to a global $2$-cell `globalCell φ` via right
$3$-whiskering yields `globalCell (F.map₂ φ)` along `globalHom_map_twoFunctor`. -/
theorem globalCell_map₂_twoFunctor (F : C ⟶ D) {A B : C} {f f' : A ⟶ B} (φ : f ⟶ f') :
    globalCell (F.map₂ φ) =
      eqToHom (globalHom_map_twoFunctor F f) ≫
        ((𝟙 (eqToHom (globalObj_comp_twoFunctor F A))) ·₃
          ((globalCell φ ▷₃ F) ·₃ 𝟙 (eqToHom (globalObj_comp_twoFunctor F B).symm))) ≫
        eqToHom (globalHom_map_twoFunctor F f').symm := by
  apply TwoModification.hom_ext
  intro x
  rw [terminalPt_eq x, twoCat_mod_comp_app, twoCat_mod_comp_app,
    twoCat_mod_eqToHom_app, twoCat_mod_eqToHom_app, TwoCat.hComp₃_twoCat_app,
    TwoCat.hComp₃_twoCat_app, twoCat_mod_id_app, twoCat_mod_id_app]
  exact hComp₂_id_framing
    ((eqToHom (globalObj_comp_twoFunctor F A)).app terminalPt)
    ((eqToHom (globalObj_comp_twoFunctor F B).symm).app terminalPt)
    ((twoCat_trans_eqToHom_app _ _).trans (eqToHom_refl _ _))
    ((twoCat_trans_eqToHom_app _ _).trans (eqToHom_refl _ _))
    (F.map₂ φ) _ _

/-- Surface-diagram grid example (`2-category_morphisms.tex`, lines 61–126): right $3$-whiskering a
$2 \times 2$ grid `(globalCell α ≫ globalCell γ) ·₃ (globalCell β ≫ globalCell δ)` by `F`
projects at `terminalPt` to `(F.map₂ α ≫ F.map₂ γ) ·₂ (F.map₂ β ≫ F.map₂ δ)`. -/
theorem surface_diagram_twoFunctor_grid (F : C ⟶ D) {A B E : C}
    {f f' f'' : A ⟶ B} {g g' g'' : B ⟶ E}
    (α : f ⟶ f') (γ : f' ⟶ f'') (β : g ⟶ g') (δ : g' ⟶ g'') :
    (((globalCell α ≫ globalCell γ) ·₃ (globalCell β ≫ globalCell δ)) ▷₃ F).app terminalPt =
      eqToHom (F.map_comp f g) ≫
        ((F.map₂ α ≫ F.map₂ γ) ·₂ (F.map₂ β ≫ F.map₂ δ)) ≫
        eqToHom (F.map_comp f'' g'').symm := by
  change F.map₂ ((α ≫ γ) ·₂ (β ≫ δ)) = _
  rw [F.map_hComp₂, F.map₂_comp, F.map₂_comp]

/-- **Oplax transformation object-component recovery**: for any `α : F ⟶ G` in `TwoCat`,
`(globalObj A ◁₂ α).app terminalPt = α.app A` definitionally. -/
theorem oplaxTrans_app_recovery {F G : C ⟶ D} (α : F ⟶ G) (A : C) :
    (globalObj A ◁₂ α).app terminalPt = α.app A := by rfl

/-- **Oplax transformation arrow-component recovery as Gray-interchanger projection**
(`2-category_morphisms.tex`, line 175): `(interchange (globalHom f) α).app terminalPt = α.nat f`
definitionally (`rfl`). -/
theorem oplaxTrans_nat_recovery {F G : C ⟶ D} (α : F ⟶ G) {A B : C} (f : A ⟶ B) :
    (OplaxGrayCategory.interchange (C := TwoCat.{u}) (globalHom f) α).app terminalPt =
      α.nat f := by rfl

/-- Derivation of arrow-identity compatibility `\eqref{transformation arrow composition
compatibility}` (first equation) directly by specializing `OplaxGrayCategory.interchange_id_left`
in `TwoCat` to `globalObj A` and `α`. -/
theorem oplaxTrans_nat_id_from_interchange {F G : C ⟶ D} (α : F ⟶ G) (A : C) :
    α.nat (𝟙 A) =
      eqToHom (by rw [F.map_id, G.map_id, Category.id_comp, Category.comp_id]) := by
  have h := congrArg (fun Γ => Γ.app terminalPt)
    (OplaxGrayCategory.interchange_id_left (C := TwoCat.{u}) (globalObj A) α)
  rw [TwoCat.interchange_twoCat_app, twoCat_mod_comp_app, twoCat_mod_comp_app,
    twoCat_mod_eqToHom_app, twoCat_mod_eqToHom_app, twoCat_mod_id_app] at h
  exact h.trans (by erw [Category.id_comp, eqToHom_trans]; rfl)

/-- Derivation of arrow-composition compatibility `\eqref{transformation arrow composition
compatibility}` (second equation, in horizontal-composition form
`(𝟙 (F f) ·₂ α g) ≫ (α f ·₂ 𝟙 (G g))`) directly by specializing
`OplaxGrayCategory.interchange_comp_left` in `TwoCat` to `globalHom f`, `globalHom g`, and `α`. -/
theorem oplaxTrans_nat_comp_from_interchange {F G : C ⟶ D} (α : F ⟶ G)
    {A B E : C} (f : A ⟶ B) (g : B ⟶ E) :
    α.nat (f ≫ g) =
      eqToHom (by rw [F.map_comp, Category.assoc]) ≫
        ((𝟙 (F.map f)) ·₂ α.nat g) ≫
        eqToHom (Category.assoc (F.map f) (α.app B) (G.map g)).symm ≫
        (α.nat f ·₂ 𝟙 (G.map g)) ≫
        eqToHom (by rw [Category.assoc, G.map_comp]) := by
  have h := congrArg (fun Γ => Γ.app terminalPt)
    (OplaxGrayCategory.interchange_comp_left (C := TwoCat.{u}) (globalHom f) (globalHom g) α)
  rw [TwoCat.interchange_twoCat_app, twoCat_mod_comp_app, twoCat_mod_comp_app,
    twoCat_mod_comp_app, twoCat_mod_comp_app, twoCat_mod_eqToHom_app, twoCat_mod_eqToHom_app,
    twoCat_mod_eqToHom_app, TwoCat.hComp₃_twoCat_app, TwoCat.hComp₃_twoCat_app,
    twoCat_mod_id_app, twoCat_mod_id_app] at h
  exact h

/-- Derivation of disk naturality `\eqref{transformation naturality for disks}` directly by
specializing `OplaxGrayCategory.interchange_natural_left` in `TwoCat` to `globalCell φ` and `α`
(yielding both the paper's `·₂`-form and whiskered form without invoking `α.nat_naturality`). -/
theorem oplaxTrans_disk_naturality_from_interchange {F G : C ⟶ D} (α : F ⟶ G)
    {A B : C} {f f' : A ⟶ B} (φ : f ⟶ f') :
    ((F.map₂ φ ·₂ 𝟙 (α.app B)) ≫ α.nat f' = α.nat f ≫ (𝟙 (α.app A) ·₂ G.map₂ φ)) ∧
      ((F.map₂ φ ▷₂ α.app B) ≫ α.nat f' = α.nat f ≫ (α.app A ◁₂ G.map₂ φ)) := by
  have h := congrArg (fun Γ => Γ.app terminalPt)
    (OplaxGrayCategory.interchange_natural_left (C := TwoCat.{u}) (globalCell φ) α)
  rw [twoCat_mod_comp_app, twoCat_mod_comp_app, TwoCat.hComp₃_twoCat_app,
    TwoCat.hComp₃_twoCat_app, twoCat_mod_id_app, twoCat_mod_id_app] at h
  have h' : (F.map₂ φ ·₂ 𝟙 (α.app B)) ≫ α.nat f' = α.nat f ≫ (𝟙 (α.app A) ·₂ G.map₂ φ) := h
  refine ⟨h', ?_⟩
  simpa only [TwoCategory.hComp₂_id, TwoCategory.id_hComp₂] using h'

/-- An oplax transformation `α : F ⟶ G` is **pseudo** if every arrow-component disk `α.nat f` is
an isomorphism in the hom-category `F.obj A ⟶ G.obj B` (`2-category_morphisms.tex`, lines
168–170). -/
def IsPseudoTwoTrans {F G : C ⟶ D} (α : F ⟶ G) : Prop :=
  ∀ {A B : C} (f : A ⟶ B), IsIso (α.nat f)

@[simp] theorem isPseudoTwoTrans_iff {F G : C ⟶ D} (α : F ⟶ G) :
    IsPseudoTwoTrans α ↔ ∀ {A B : C} (f : A ⟶ B), IsIso (α.nat f) := by rfl

/-- An oplax transformation `α : F ⟶ G` is **strict** if `F.map f ≫ α.app B = α.app A ≫ G.map f`
and `α.nat f = eqToHom _` for every $1$-cell `f : A ⟶ B` (`2-category_morphisms.tex`, lines
170–172). -/
def IsStrictTwoTrans {F G : C ⟶ D} (α : F ⟶ G) : Prop :=
  ∀ {A B : C} (f : A ⟶ B), ∃ h : F.map f ≫ α.app B = α.app A ≫ G.map f, α.nat f = eqToHom h

@[simp] theorem isStrictTwoTrans_iff {F G : C ⟶ D} (α : F ⟶ G) :
    IsStrictTwoTrans α ↔
      ∀ {A B : C} (f : A ⟶ B),
        ∃ h : F.map f ≫ α.app B = α.app A ≫ G.map f, α.nat f = eqToHom h := by rfl

/-- Every strict transformation is pseudo (`IsStrictTwoTrans α → IsPseudoTwoTrans α`). -/
theorem IsStrictTwoTrans.isPseudo {F G : C ⟶ D} {α : F ⟶ G} (h : IsStrictTwoTrans α) :
    IsPseudoTwoTrans α := by
  intro A B f
  rcases h f with ⟨_, hnat⟩
  rw [hnat]
  infer_instance

/-- Characterization of `IsPseudoTwoTrans α` via invertibility of Gray-interchanger modifications
`OplaxGrayCategory.interchange (globalHom f) α` in `TwoCat`. -/
theorem isPseudoTwoTrans_iff_interchange_isIso {F G : C ⟶ D} (α : F ⟶ G) :
    IsPseudoTwoTrans α ↔
      ∀ {A B : C} (f : A ⟶ B),
        IsIso (OplaxGrayCategory.interchange (C := TwoCat.{u}) (globalHom f) α) := by
  constructor
  · intro h A B f
    refine TwoModification.isIso_of_isIso_app _ (fun x => ?_)
    rw [terminalPt_eq x, oplaxTrans_nat_recovery]
    exact h f
  · intro h A B f
    have hIso := h f
    let e := @asIso _ _ _ _ (OplaxGrayCategory.interchange (C := TwoCat.{u}) (globalHom f) α) hIso
    exact ⟨⟨e.inv.app terminalPt,
      congrArg (fun Γ => Γ.app terminalPt) e.hom_inv_id,
      congrArg (fun Γ => Γ.app terminalPt) e.inv_hom_id⟩⟩

/-- **Modification object-component recovery**: for any modification `μ : α ⟶ β` in `TwoCat`,
`(globalObj A ◁₃ μ).app terminalPt = μ.app A` definitionally. -/
theorem modification_app_recovery {F G : C ⟶ D} {α β : F ⟶ G} (μ : α ⟶ β) (A : C) :
    (globalObj A ◁₃ μ).app terminalPt = μ.app A := by rfl

/-- Derivation of modification arrow naturality `\eqref{modification naturality for arrows}`
directly by specializing `OplaxGrayCategory.interchange_natural_right` in `TwoCat` to
`globalHom f` and `μ` (yielding both the paper's `·₂`-form and whiskered form without invoking
`μ.nat`). -/
theorem modification_arrow_naturality_from_interchange {F G : C ⟶ D} {α β : F ⟶ G}
    (μ : α ⟶ β) {A B : C} (f : A ⟶ B) :
    (((𝟙 (F.map f)) ·₂ μ.app B) ≫ β.nat f = α.nat f ≫ (μ.app A ·₂ 𝟙 (G.map f))) ∧
      ((F.map f ◁₂ μ.app B) ≫ β.nat f = α.nat f ≫ (μ.app A ▷₂ G.map f)) := by
  have h := congrArg (fun Γ => Γ.app terminalPt)
    (OplaxGrayCategory.interchange_natural_right (C := TwoCat.{u}) (globalHom f) μ)
  rw [twoCat_mod_comp_app, twoCat_mod_comp_app, TwoCat.hComp₃_twoCat_app,
    TwoCat.hComp₃_twoCat_app, twoCat_mod_id_app, twoCat_mod_id_app] at h
  have h' : ((𝟙 (F.map f)) ·₂ μ.app B) ≫ β.nat f = α.nat f ≫ (μ.app A ·₂ 𝟙 (G.map f)) := h
  refine ⟨h', ?_⟩
  simpa only [TwoCategory.id_hComp₂, TwoCategory.hComp₂_id] using h'

end GrayComponentRecovery

/-! ## Concrete Non-Degenerate Instantiation in `TwoCat` -/

section ConcreteModel

/-- Non-degenerate instantiation on `walkArrowTwoCat` and `walkCellTwoCat`:
`globalHom ⟨WalkCell1.p⟩ ≠ globalHom ⟨WalkCell1.q⟩`, `globalCell ⟨WalkCell2.theta⟩` is a genuine
non-identity modification between distinct global $1$-cells, and
`(interchange (globalHom ⟨step⟩) sepBeta)` recovers the non-invertible arrow component
`⟨WalkCell2.theta⟩`. -/
theorem walkTwoCat_globalElements_nontrivial :
    let pHom := globalHom (C := TwoCat.walkCellTwoCat.{u})
      (A := ⟨⟨false⟩⟩) (B := ⟨⟨true⟩⟩) ⟨TwoCat.WalkCell1.p⟩
    let qHom := globalHom (C := TwoCat.walkCellTwoCat.{u})
      (A := ⟨⟨false⟩⟩) (B := ⟨⟨true⟩⟩) ⟨TwoCat.WalkCell1.q⟩
    let stepHom := globalHom (C := TwoCat.walkArrowTwoCat.{u})
      (A := ⟨⟨false⟩⟩) (B := ⟨⟨true⟩⟩) ⟨TwoCat.WalkArrowHom0.step⟩
    pHom ≠ qHom ∧
      (globalCell (C := TwoCat.walkCellTwoCat.{u})
        (A := ⟨⟨false⟩⟩) (B := ⟨⟨true⟩⟩)
        (f := ⟨TwoCat.WalkCell1.p⟩) (f' := ⟨TwoCat.WalkCell1.q⟩)
        ⟨TwoCat.WalkCell2.theta⟩).app terminalPt = ⟨TwoCat.WalkCell2.theta⟩ ∧
      (OplaxGrayCategory.interchange (C := TwoCat.{u}) stepHom TwoCat.sepBeta.{u}).app
        terminalPt = ⟨TwoCat.WalkCell2.theta⟩ ∧
      ¬ IsPseudoTwoTrans TwoCat.sepBeta.{u} := by
  refine ⟨fun h => ?_, rfl, rfl, fun hp => ?_⟩
  · have happ : TwoCat.WalkCell1.p = TwoCat.WalkCell1.q :=
      congrArg (fun η => (η.app terminalPt).down) h
    cases happ
  · rw [isPseudoTwoTrans_iff_interchange_isIso] at hp
    have hIso := hp (A := ⟨⟨false⟩⟩) (B := ⟨⟨true⟩⟩) ⟨TwoCat.WalkArrowHom0.step⟩
    have heq : globalHom (C := TwoCat.walkArrowTwoCat.{u})
        (A := ⟨⟨false⟩⟩) (B := ⟨⟨true⟩⟩) ⟨TwoCat.WalkArrowHom0.step⟩ = TwoCat.sepAlpha.{u} := by
      refine OplaxTwoTrans.ext (fun x => by rw [terminalPt_eq x]; rfl) (fun {x y} u => ?_)
      rcases x with ⟨⟨⟩⟩; rcases y with ⟨⟨⟩⟩; rcases u with ⟨⟨⟩⟩
      rfl
    rw [heq] at hIso
    exact TwoCat.not_isIso_interchange_twoCat.{u} hIso

end ConcreteModel

end Papers.arxiv_2203_08783

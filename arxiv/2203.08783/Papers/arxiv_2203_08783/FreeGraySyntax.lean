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

public import Papers.arxiv_2203_08783.GrayComputads

/-!
# Separated Surface Diagrams and the Free Oplax Gray-Category `FreeGray`

Formalizes the syntactic construction of the free oplax Gray-category `FreeGray G` on a
Gray-computad `G` (`* = Gray`, Section 3 of Edward Morehouse's *"$2$-Categories from a Gray
Perspective"*, `arXiv:2203.08783v1`, CC BY 4.0) under standard Lean axioms: defines `FreeGray`,
separated ("photogenic") surface-diagram $3$-cell expressions `GrayCellExpr`, congruence
relations `GrayCellRel`, quotient $3$-cells `FreeGrayHom₃`, the `OplaxGrayCategory` instance
`instOplaxGrayCategoryFreeGray`, `diagGrayObj`, and the sesquicategory equivalence
`toFreeGraySesqui` / `fromFreeGraySesqui`.

## Source correspondence

Formalizes separated surface diagrams with binary interchangers and `FreeGray` in
`content/parts/diagram_semantics.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_08783

open CategoryTheory
open scoped CategoryTheory.Sesquicategory CategoryTheory.BoxCategory

universe u


/-! ## Free Oplax Gray-Category `FreeGray` on Separated Surface Diagrams -/

/-- Carrier of $0$-cells of `FreeGray G`, wrapping `FreeSesqui G.toSesquiComputad`. -/
@[ext]
structure FreeGray (G : GrayComputad.{u}) : Type u where
  /-- Wrap a $0$-cell of `FreeSesqui G.toSesquiComputad`. -/
  ofSesqui ::
  /-- Underlying $0$-cell in `FreeSesqui G.toSesquiComputad`. -/
  toSesqui : FreeSesqui G.toSesquiComputad

/-- Carrier of $1$-cells of `FreeGray G`, identical to $1$-cell paths of `FreeSesqui`. -/
@[ext]
structure FreeGrayHom₁ {G : GrayComputad.{u}} (a b : FreeGray G) : Type u where
  /-- Wrap a $1$-cell of `FreeSesqui` as a $1$-cell of `FreeGray G`. -/
  ofSesqui ::
  /-- Underlying $1$-cell path in `FreeSesqui G.toSesquiComputad`. -/
  toSesqui : a.toSesqui ⟶ b.toSesqui

@[instance_reducible]
instance instCategoryFreeGray (G : GrayComputad.{u}) : Category.{u} (FreeGray G) where
  Hom := FreeGrayHom₁
  id a := ⟨𝟙 a.toSesqui⟩
  comp f g := ⟨f.toSesqui ≫ g.toSesqui⟩
  id_comp f := FreeGrayHom₁.ext (Category.id_comp f.toSesqui)
  comp_id f := FreeGrayHom₁.ext (Category.comp_id f.toSesqui)
  assoc f g h := FreeGrayHom₁.ext (Category.assoc f.toSesqui g.toSesqui h.toSesqui)

/-- Carrier of $2$-cells of `FreeGray G`, identical to ordered string diagrams of `FreeSesqui`. -/
@[ext]
structure FreeGrayHom₂ {G : GrayComputad.{u}} {a b : FreeGray G} (f f' : a ⟶ b) : Type u where
  /-- Wrap an ordered string-diagram $2$-cell of `FreeSesqui`. -/
  ofSesqui ::
  /-- Underlying $2$-cell in `FreeSesqui G.toSesquiComputad`. -/
  toSesqui : f.toSesqui ⟶ f'.toSesqui

@[instance_reducible]
instance instCategoryFreeGrayHom₁ (G : GrayComputad.{u}) (a b : FreeGray G) :
    Category.{u} (a ⟶ b) where
  Hom := FreeGrayHom₂
  id f := ⟨𝟙 f.toSesqui⟩
  comp α β := ⟨α.toSesqui ≫ β.toSesqui⟩
  id_comp α := FreeGrayHom₂.ext (Category.id_comp α.toSesqui)
  comp_id α := FreeGrayHom₂.ext (Category.comp_id α.toSesqui)
  assoc α β γ := FreeGrayHom₂.ext (Category.assoc α.toSesqui β.toSesqui γ.toSesqui)

lemma freeGrayHom₂_eqToHom {G : GrayComputad.{u}} {a b : FreeGray G}
    {f f' : a ⟶ b} (h : f = f') :
    (⟨eqToHom (congrArg FreeGrayHom₁.toSesqui h)⟩ : f ⟶ f') = eqToHom h := by cases h; rfl

@[instance_reducible]
instance instSesquicategoryFreeGray (G : GrayComputad.{u}) :
    Sesquicategory.{u, u} (FreeGray G) where
  homCategory := instCategoryFreeGrayHom₁ G
  whiskerLeft := @fun {_ _ _} f {_ _} β => ⟨f.toSesqui ◁₂ β.toSesqui⟩
  whiskerRight := @fun {_ _ _ _ _} α g => ⟨α.toSesqui ▷₂ g.toSesqui⟩
  whiskerLeft_id f g := FreeGrayHom₂.ext (Sesquicategory.whiskerLeft_id f.toSesqui g.toSesqui)
  whiskerLeft_comp := @fun {_ _ _} f {_ _ _} β γ =>
    FreeGrayHom₂.ext (Sesquicategory.whiskerLeft_comp f.toSesqui β.toSesqui γ.toSesqui)
  id_whiskerRight f g := FreeGrayHom₂.ext (Sesquicategory.id_whiskerRight f.toSesqui g.toSesqui)
  comp_whiskerRight := @fun {_ _ _ _ _ _} α β g =>
    FreeGrayHom₂.ext (Sesquicategory.comp_whiskerRight α.toSesqui β.toSesqui g.toSesqui)
  id_whiskerLeft := @fun {_ _} {f f'} α => by
    refine (FreeGrayHom₂.ext (Sesquicategory.id_whiskerLeft α.toSesqui)).trans ?_
    rw [← freeGrayHom₂_eqToHom (Category.id_comp f),
      ← freeGrayHom₂_eqToHom (Category.id_comp f').symm]; rfl
  whiskerRight_id := @fun {_ _} {f f'} α => by
    refine (FreeGrayHom₂.ext (Sesquicategory.whiskerRight_id α.toSesqui)).trans ?_
    rw [← freeGrayHom₂_eqToHom (Category.comp_id f),
      ← freeGrayHom₂_eqToHom (Category.comp_id f').symm]; rfl
  comp_whiskerLeft := @fun {_ _ _ _} f g {h h'} γ => by
    refine (FreeGrayHom₂.ext
      (Sesquicategory.comp_whiskerLeft f.toSesqui g.toSesqui γ.toSesqui)).trans ?_
    rw [← freeGrayHom₂_eqToHom (Category.assoc f g h),
      ← freeGrayHom₂_eqToHom (Category.assoc f g h').symm]; rfl
  whiskerRight_comp := @fun {_ _ _ _} {f f'} α g h => by
    refine (FreeGrayHom₂.ext
      (Sesquicategory.whiskerRight_comp α.toSesqui g.toSesqui h.toSesqui)).trans ?_
    rw [← freeGrayHom₂_eqToHom (Category.assoc f g h).symm,
      ← freeGrayHom₂_eqToHom (Category.assoc f' g h)]; rfl
  whisker_assoc := @fun {_ _ _ _} f {g g'} β h => by
    refine (FreeGrayHom₂.ext
      (Sesquicategory.whisker_assoc f.toSesqui β.toSesqui h.toSesqui)).trans ?_
    rw [← freeGrayHom₂_eqToHom (Category.assoc f g h),
      ← freeGrayHom₂_eqToHom (Category.assoc f g' h).symm]; rfl

/-- View a $0$-generator of `G` as a $0$-cell of `FreeGray G`. -/
abbrev GrayComputad.freeObj (G : GrayComputad.{u}) (x : G.Gen₀) : FreeGray G :=
  ⟨G.toSesquiComputad.freeObj x⟩

/-- Wrap a $1$-cell of `FreeSesqui G.toSesquiComputad` as a $1$-cell of `FreeGray G`. -/
abbrev freeGrayHom₁OfSesqui {G : GrayComputad.{u}} {x y : FreeSesqui G.toSesquiComputad}
    (f : x ⟶ y) : (⟨x⟩ : FreeGray G) ⟶ ⟨y⟩ := ⟨f⟩

/-- View a $1$-cell path of `diag₁` as a $1$-cell of `FreeGray G`. -/
abbrev GrayComputad.freeHom {G : GrayComputad.{u}} {a b : G.Gen₀}
    (p : G.toOneComputad.freeObj a ⟶ G.toOneComputad.freeObj b) :
    G.freeObj a ⟶ G.freeObj b := freeGrayHom₁OfSesqui (G.toSesquiComputad.freeHom p)

/-- Wrap an ordered string-diagram $2$-cell of `FreeSesqui` as a $2$-cell of `FreeGray G`. -/
abbrev freeGrayHom₂OfSesqui {G : GrayComputad.{u}} {x y : FreeSesqui G.toSesquiComputad}
    {f f' : x ⟶ y} (α : f ⟶ f') : freeGrayHom₁OfSesqui f ⟶ freeGrayHom₁OfSesqui f' := ⟨α⟩

/-- View an ordered string-diagram $2$-cell of `FreeSesqui` as a $2$-cell of `FreeGray G`. -/
abbrev GrayComputad.freeCell₂ {G : GrayComputad.{u}} {a b : G.Gen₀}
    {p q : G.toOneComputad.freeObj a ⟶ G.toOneComputad.freeObj b}
    (δ : G.toSesquiComputad.freeHom p ⟶ G.toSesquiComputad.freeHom q) :
    G.freeHom p ⟶ G.freeHom q := freeGrayHom₂OfSesqui δ

/-- Inductive AST of separated ("photogenic") surface-diagram $3$-cell expressions generated by `G`,
elaborated with binary oplax interchangers at transverse crossings. -/
inductive GrayCellExpr (G : GrayComputad.{u}) :
    ∀ {a b : FreeGray G} {f f' : a ⟶ b}, (f ⟶ f') → (f ⟶ f') → Type u
  | gen (Γ : G.Gen₃) : GrayCellExpr G (G.freeCell₂ (G.dom₃ Γ)) (G.freeCell₂ (G.cod₃ Γ))
  | id {a b : FreeGray G} {f f' : a ⟶ b} (α : f ⟶ f') : GrayCellExpr G α α
  | vcomp {a b : FreeGray G} {f f' : a ⟶ b} {α β γ : f ⟶ f'} :
      GrayCellExpr G α β → GrayCellExpr G β γ → GrayCellExpr G α γ
  | hComp₃ {a b : FreeGray G} {f f' f'' : a ⟶ b} {α α' : f ⟶ f'} {β β' : f' ⟶ f''} :
      GrayCellExpr G α α' → GrayCellExpr G β β' → GrayCellExpr G (α ≫ β) (α' ≫ β')
  | whiskerLeft₃ {a b c : FreeGray G} (f : a ⟶ b) {g g' : b ⟶ c} {γ γ' : g ⟶ g'} :
      GrayCellExpr G γ γ' → GrayCellExpr G (f ◁₂ γ) (f ◁₂ γ')
  | whiskerRight₃ {a b c : FreeGray G} {f f' : a ⟶ b} {α α' : f ⟶ f'} :
      GrayCellExpr G α α' → (g : b ⟶ c) → GrayCellExpr G (α ▷₂ g) (α' ▷₂ g)
  | interchange {a b c : FreeGray G} {f f' : a ⟶ b} {g g' : b ⟶ c} (α : f ⟶ f') (β : g ⟶ g') :
      GrayCellExpr G ((α ▷₂ g) ≫ (f' ◁₂ β)) ((f ◁₂ β) ≫ (α ▷₂ g'))
  | eqToHom {a b : FreeGray G} {f f' : a ⟶ b} {α α' : f ⟶ f'} (h : α = α') : GrayCellExpr G α α'

/-- Generating congruence relations on `GrayCellExpr G` imposing the `Category`, `BoxCategory`, and
`OplaxGrayCategory` axioms on separated surface diagrams. -/
inductive GrayCellRel (G : GrayComputad.{u}) :
    ∀ {a b : FreeGray G} {f f' : a ⟶ b} {α α' : f ⟶ f'},
      GrayCellExpr G α α' → GrayCellExpr G α α' → Prop
  | vcomp_congr_left {a b : FreeGray G} {f f' : a ⟶ b} {α β γ : f ⟶ f'}
      {Γ Γ' : GrayCellExpr G α β} (Δ : GrayCellExpr G β γ) :
      GrayCellRel G Γ Γ' → GrayCellRel G (.vcomp Γ Δ) (.vcomp Γ' Δ)
  | vcomp_congr_right {a b : FreeGray G} {f f' : a ⟶ b} {α β γ : f ⟶ f'}
      (Γ : GrayCellExpr G α β) {Δ Δ' : GrayCellExpr G β γ} :
      GrayCellRel G Δ Δ' → GrayCellRel G (.vcomp Γ Δ) (.vcomp Γ Δ')
  | hComp₃_congr_left {a b : FreeGray G} {f f' f'' : a ⟶ b} {α α' : f ⟶ f'} {β β' : f' ⟶ f''}
      {Γ Γ' : GrayCellExpr G α α'} (Δ : GrayCellExpr G β β') :
      GrayCellRel G Γ Γ' → GrayCellRel G (.hComp₃ Γ Δ) (.hComp₃ Γ' Δ)
  | hComp₃_congr_right {a b : FreeGray G} {f f' f'' : a ⟶ b} {α α' : f ⟶ f'} {β β' : f' ⟶ f''}
      (Γ : GrayCellExpr G α α') {Δ Δ' : GrayCellExpr G β β'} :
      GrayCellRel G Δ Δ' → GrayCellRel G (.hComp₃ Γ Δ) (.hComp₃ Γ Δ')
  | whiskerLeft₃_congr {a b c : FreeGray G} (f : a ⟶ b) {g g' : b ⟶ c} {γ γ' : g ⟶ g'}
      {Φ Φ' : GrayCellExpr G γ γ'} :
      GrayCellRel G Φ Φ' → GrayCellRel G (.whiskerLeft₃ f Φ) (.whiskerLeft₃ f Φ')
  | whiskerRight₃_congr {a b c : FreeGray G} {f f' : a ⟶ b} {α α' : f ⟶ f'}
      {Γ Γ' : GrayCellExpr G α α'} (g : b ⟶ c) :
      GrayCellRel G Γ Γ' → GrayCellRel G (.whiskerRight₃ Γ g) (.whiskerRight₃ Γ' g)
  | eqToHom_rfl {a b : FreeGray G} {f f' : a ⟶ b} (α : f ⟶ f') :
      GrayCellRel G (.eqToHom (rfl : α = α)) (.id α)
  | id_vcomp {a b : FreeGray G} {f f' : a ⟶ b} {α α' : f ⟶ f'} (Γ : GrayCellExpr G α α') :
      GrayCellRel G (.vcomp (.id α) Γ) Γ
  | vcomp_id {a b : FreeGray G} {f f' : a ⟶ b} {α α' : f ⟶ f'} (Γ : GrayCellExpr G α α') :
      GrayCellRel G (.vcomp Γ (.id α')) Γ
  | vcomp_assoc {a b : FreeGray G} {f f' : a ⟶ b} {α β γ δ : f ⟶ f'}
      (Γ : GrayCellExpr G α β) (Δ : GrayCellExpr G β γ) (Λ : GrayCellExpr G γ δ) :
      GrayCellRel G (.vcomp (.vcomp Γ Δ) Λ) (.vcomp Γ (.vcomp Δ Λ))
  | hComp₃_id {a b : FreeGray G} {f f' f'' : a ⟶ b} (α : f ⟶ f') (β : f' ⟶ f'') :
      GrayCellRel G (.hComp₃ (.id α) (.id β)) (.id (α ≫ β))
  | hComp₃_id_left {a b : FreeGray G} {f f' : a ⟶ b} {α α' : f ⟶ f'} (Γ : GrayCellExpr G α α') :
      GrayCellRel G (.hComp₃ (.id (𝟙 f)) Γ)
        (.vcomp (.eqToHom (Category.id_comp α)) (.vcomp Γ (.eqToHom (Category.id_comp α').symm)))
  | hComp₃_id_right {a b : FreeGray G} {f f' : a ⟶ b} {α α' : f ⟶ f'} (Γ : GrayCellExpr G α α') :
      GrayCellRel G (.hComp₃ Γ (.id (𝟙 f')))
        (.vcomp (.eqToHom (Category.comp_id α)) (.vcomp Γ (.eqToHom (Category.comp_id α').symm)))
  | hComp₃_assoc {a b : FreeGray G} {f f' f'' f''' : a ⟶ b}
      {α α' : f ⟶ f'} {β β' : f' ⟶ f''} {γ γ' : f'' ⟶ f'''}
      (Γ : GrayCellExpr G α α') (Δ : GrayCellExpr G β β') (Λ : GrayCellExpr G γ γ') :
      GrayCellRel G (.hComp₃ (.hComp₃ Γ Δ) Λ)
        (.vcomp (.eqToHom (Category.assoc α β γ))
          (.vcomp (.hComp₃ Γ (.hComp₃ Δ Λ)) (.eqToHom (Category.assoc α' β' γ').symm)))
  | middle_four_exchange₃ {a b : FreeGray G} {f f' f'' : a ⟶ b}
      {α α' α'' : f ⟶ f'} {β β' β'' : f' ⟶ f''} (Γ : GrayCellExpr G α α')
      (Φ : GrayCellExpr G α' α'') (Δ : GrayCellExpr G β β') (Ψ : GrayCellExpr G β' β'') :
      GrayCellRel G (.hComp₃ (.vcomp Γ Φ) (.vcomp Δ Ψ)) (.vcomp (.hComp₃ Γ Δ) (.hComp₃ Φ Ψ))
  | id_whiskerRight₃ {a b c : FreeGray G} {f f' : a ⟶ b} (α : f ⟶ f') (g : b ⟶ c) :
      GrayCellRel G (.whiskerRight₃ (.id α) g) (.id (α ▷₂ g))
  | whiskerLeft₃_id {a b c : FreeGray G} (f : a ⟶ b) {g g' : b ⟶ c} (β : g ⟶ g') :
      GrayCellRel G (.whiskerLeft₃ f (.id β)) (.id (f ◁₂ β))
  | comp_whiskerRight₃ {a b c : FreeGray G} {f f' : a ⟶ b} {α α' α'' : f ⟶ f'}
      (Γ : GrayCellExpr G α α') (Γ' : GrayCellExpr G α' α'') (g : b ⟶ c) :
      GrayCellRel G (.whiskerRight₃ (.vcomp Γ Γ') g)
        (.vcomp (.whiskerRight₃ Γ g) (.whiskerRight₃ Γ' g))
  | whiskerLeft₃_comp {a b c : FreeGray G} (f : a ⟶ b) {g g' : b ⟶ c} {γ γ' γ'' : g ⟶ g'}
      (Φ : GrayCellExpr G γ γ') (Φ' : GrayCellExpr G γ' γ'') :
      GrayCellRel G (.whiskerLeft₃ f (.vcomp Φ Φ'))
        (.vcomp (.whiskerLeft₃ f Φ) (.whiskerLeft₃ f Φ'))
  | whiskerRight₃_hComp₃ {a b c : FreeGray G} {f f' f'' : a ⟶ b} {α α' : f ⟶ f'} {β β' : f' ⟶ f''}
      (Γ : GrayCellExpr G α α') (Δ : GrayCellExpr G β β') (g : b ⟶ c) :
      GrayCellRel G (.whiskerRight₃ (.hComp₃ Γ Δ) g)
        (.vcomp (.eqToHom (Sesquicategory.comp_whiskerRight α β g))
          (.vcomp (.hComp₃ (.whiskerRight₃ Γ g) (.whiskerRight₃ Δ g))
            (.eqToHom (Sesquicategory.comp_whiskerRight α' β' g).symm)))
  | whiskerLeft₃_hComp₃ {a b c : FreeGray G} (f : a ⟶ b) {g g' g'' : b ⟶ c}
      {γ γ' : g ⟶ g'} {δ δ' : g' ⟶ g''} (Φ : GrayCellExpr G γ γ') (Ψ : GrayCellExpr G δ δ') :
      GrayCellRel G (.whiskerLeft₃ f (.hComp₃ Φ Ψ))
        (.vcomp (.eqToHom (Sesquicategory.whiskerLeft_comp f γ δ))
          (.vcomp (.hComp₃ (.whiskerLeft₃ f Φ) (.whiskerLeft₃ f Ψ))
            (.eqToHom (Sesquicategory.whiskerLeft_comp f γ' δ').symm)))
  | whiskerRight₃_id {a b : FreeGray G} {f f' : a ⟶ b} {α α' : f ⟶ f'} (Γ : GrayCellExpr G α α') :
      GrayCellRel G (.whiskerRight₃ Γ (𝟙 b))
        (.vcomp (.eqToHom (Sesquicategory.whiskerRight_id α))
          (.vcomp (.hComp₃ (.id (eqToHom (Category.comp_id f)))
              (.hComp₃ Γ (.id (eqToHom (Category.comp_id f').symm))))
            (.eqToHom (Sesquicategory.whiskerRight_id α').symm)))
  | id_whiskerLeft₃ {a b : FreeGray G} {f f' : a ⟶ b} {α α' : f ⟶ f'} (Γ : GrayCellExpr G α α') :
      GrayCellRel G (.whiskerLeft₃ (𝟙 a) Γ)
        (.vcomp (.eqToHom (Sesquicategory.id_whiskerLeft α))
          (.vcomp (.hComp₃ (.id (eqToHom (Category.id_comp f)))
              (.hComp₃ Γ (.id (eqToHom (Category.id_comp f').symm))))
            (.eqToHom (Sesquicategory.id_whiskerLeft α').symm)))
  | whiskerRight₃_comp {a b c d : FreeGray G} {f f' : a ⟶ b} {α α' : f ⟶ f'}
      (Γ : GrayCellExpr G α α') (g : b ⟶ c) (h : c ⟶ d) :
      GrayCellRel G (.whiskerRight₃ Γ (g ≫ h))
        (.vcomp (.eqToHom (Sesquicategory.whiskerRight_comp α g h))
          (.vcomp (.hComp₃ (.id (eqToHom (Category.assoc f g h).symm))
              (.hComp₃ (.whiskerRight₃ (.whiskerRight₃ Γ g) h)
                (.id (eqToHom (Category.assoc f' g h)))))
            (.eqToHom (Sesquicategory.whiskerRight_comp α' g h).symm)))
  | comp_whiskerLeft₃ {a b c d : FreeGray G} (f : a ⟶ b) (g : b ⟶ c)
      {h h' : c ⟶ d} {γ γ' : h ⟶ h'} (Λ : GrayCellExpr G γ γ') :
      GrayCellRel G (.whiskerLeft₃ (f ≫ g) Λ)
        (.vcomp (.eqToHom (Sesquicategory.comp_whiskerLeft f g γ))
          (.vcomp (.hComp₃ (.id (eqToHom (Category.assoc f g h)))
              (.hComp₃ (.whiskerLeft₃ f (.whiskerLeft₃ g Λ))
                (.id (eqToHom (Category.assoc f g h').symm))))
            (.eqToHom (Sesquicategory.comp_whiskerLeft f g γ').symm)))
  | whisker_assoc₃ {a b c d : FreeGray G} (f : a ⟶ b) {g g' : b ⟶ c} {β β' : g ⟶ g'}
      (Δ : GrayCellExpr G β β') (h : c ⟶ d) :
      GrayCellRel G (.whiskerRight₃ (.whiskerLeft₃ f Δ) h)
        (.vcomp (.eqToHom (Sesquicategory.whisker_assoc f β h))
          (.vcomp (.hComp₃ (.id (eqToHom (Category.assoc f g h)))
              (.hComp₃ (.whiskerLeft₃ f (.whiskerRight₃ Δ h))
                (.id (eqToHom (Category.assoc f g' h).symm))))
            (.eqToHom (Sesquicategory.whisker_assoc f β' h).symm)))
  | interchange_id_left {a b c : FreeGray G} (f : a ⟶ b) {g g' : b ⟶ c} (β : g ⟶ g') :
      GrayCellRel G (.interchange (𝟙 f) β)
        (.vcomp (.eqToHom (by rw [Sesquicategory.id_whiskerRight, Category.id_comp]))
          (.vcomp (.id (f ◁₂ β))
            (.eqToHom (by rw [Sesquicategory.id_whiskerRight, Category.comp_id]))))
  | interchange_id_right {a b c : FreeGray G} {f f' : a ⟶ b} (α : f ⟶ f') (g : b ⟶ c) :
      GrayCellRel G (.interchange α (𝟙 g))
        (.vcomp (.eqToHom (by rw [Sesquicategory.whiskerLeft_id, Category.comp_id]))
          (.vcomp (.id (α ▷₂ g))
            (.eqToHom (by rw [Sesquicategory.whiskerLeft_id, Category.id_comp]))))
  | interchange_comp_left {a b c : FreeGray G} {f f' f'' : a ⟶ b} {g g' : b ⟶ c}
      (α : f ⟶ f') (α' : f' ⟶ f'') (β : g ⟶ g') :
      GrayCellRel G (.interchange (α ≫ α') β)
        (.vcomp (.eqToHom (by rw [Sesquicategory.comp_whiskerRight, Category.assoc]))
          (.vcomp (.hComp₃ (.id (α ▷₂ g)) (.interchange α' β))
            (.vcomp (.eqToHom (by simp only [Category.assoc]))
              (.vcomp (.hComp₃ (.interchange α β) (.id (α' ▷₂ g')))
                (.eqToHom (by rw [Sesquicategory.comp_whiskerRight, Category.assoc]))))))
  | interchange_comp_right {a b c : FreeGray G} {f f' : a ⟶ b} {g g' g'' : b ⟶ c}
      (α : f ⟶ f') (β : g ⟶ g') (β' : g' ⟶ g'') :
      GrayCellRel G (.interchange α (β ≫ β'))
        (.vcomp (.eqToHom (by rw [Sesquicategory.whiskerLeft_comp, ← Category.assoc]))
          (.vcomp (.hComp₃ (.interchange α β) (.id (f' ◁₂ β')))
            (.vcomp (.eqToHom (by simp only [Category.assoc]))
              (.vcomp (.hComp₃ (.id (f ◁₂ β)) (.interchange α β'))
                (.eqToHom (by rw [Sesquicategory.whiskerLeft_comp, Category.assoc]))))))
  | interchange_whiskerLeft {a b c d : FreeGray G} (f : a ⟶ b) {g g' : b ⟶ c}
      {h h' : c ⟶ d} (β : g ⟶ g') (γ : h ⟶ h') :
      GrayCellRel G (.interchange (f ◁₂ β) γ)
        (.vcomp (.eqToHom (eqToHom_whiskerLeft₂_interchange_src f β γ))
          (.vcomp (.hComp₃ (.id (eqToHom (Category.assoc f g h)))
              (.hComp₃ (.whiskerLeft₃ f (.interchange β γ))
                (.id (eqToHom (Category.assoc f g' h').symm))))
            (.eqToHom (eqToHom_whiskerLeft₂_interchange_tgt f β γ))))
  | interchange_whiskerRight {a b c d : FreeGray G} {f f' : a ⟶ b} {g g' : b ⟶ c}
      (α : f ⟶ f') (β : g ⟶ g') (h : c ⟶ d) :
      GrayCellRel G (.interchange α (β ▷₂ h))
        (.vcomp (.eqToHom (eqToHom_whiskerRight₂_interchange_src α β h))
          (.vcomp (.hComp₃ (.id (eqToHom (Category.assoc f g h).symm))
              (.hComp₃ (.whiskerRight₃ (.interchange α β) h)
                (.id (eqToHom (Category.assoc f' g' h)))))
            (.eqToHom (eqToHom_whiskerRight₂_interchange_tgt α β h))))
  | interchange_medial {a b c d : FreeGray G} {f f' : a ⟶ b} (α : f ⟶ f') (g : b ⟶ c)
      {h h' : c ⟶ d} (γ : h ⟶ h') :
      GrayCellRel G (.interchange (α ▷₂ g) γ)
        (.vcomp (.eqToHom (eqToHom_whiskerRight₂_left α g γ))
          (.vcomp (.hComp₃ (.id (eqToHom (Category.assoc f g h)))
              (.hComp₃ (.interchange α (g ◁₂ γ))
                (.id (eqToHom (Category.assoc f' g h').symm))))
            (.eqToHom (eqToHom_whiskerLeft₂_right α g γ))))
  | interchange_natural_left {a b c : FreeGray G} {f f' : a ⟶ b} {g g' : b ⟶ c}
      {α α' : f ⟶ f'} (Γ : GrayCellExpr G α α') (β : g ⟶ g') :
      GrayCellRel G
        (.vcomp (.hComp₃ (.whiskerRight₃ Γ g) (.id (f' ◁₂ β))) (.interchange α' β))
        (.vcomp (.interchange α β) (.hComp₃ (.id (f ◁₂ β)) (.whiskerRight₃ Γ g')))
  | interchange_natural_right {a b c : FreeGray G} {f f' : a ⟶ b} {g g' : b ⟶ c}
      (α : f ⟶ f') {β β' : g ⟶ g'} (Δ : GrayCellExpr G β β') :
      GrayCellRel G
        (.vcomp (.hComp₃ (.id (α ▷₂ g)) (.whiskerLeft₃ f' Δ)) (.interchange α β'))
        (.vcomp (.interchange α β) (.hComp₃ (.whiskerLeft₃ f Δ) (.id (α ▷₂ g'))))

/-- Quotient $3$-cells of `FreeGray G` by `Relation.EqvGen (GrayCellRel G)`. -/
def FreeGrayHom₃ (G : GrayComputad.{u}) {a b : FreeGray G} {f f' : a ⟶ b}
    (α α' : f ⟶ f') : Type u :=
  Quot (Relation.EqvGen (@GrayCellRel G a b f f' α α'))

lemma freeGray_wd₁ {G : GrayComputad.{u}} {a₁ b₁ a₂ b₂ : FreeGray G}
    {f₁ f₁' : a₁ ⟶ b₁} {f₂ f₂' : a₂ ⟶ b₂} {α₁ α₁' : f₁ ⟶ f₁'} {α₂ α₂' : f₂ ⟶ f₂'}
    (op : GrayCellExpr G α₁ α₁' → GrayCellExpr G α₂ α₂')
    (hop : ∀ {x y}, GrayCellRel G x y → GrayCellRel G (op x) (op y))
    {e₁ e₂ : GrayCellExpr G α₁ α₁'} (h : Relation.EqvGen (GrayCellRel G) e₁ e₂) :
    Quot.mk (Relation.EqvGen (GrayCellRel G)) (op e₁) =
      Quot.mk (Relation.EqvGen (GrayCellRel G)) (op e₂) := by
  induction h with
  | rel _ _ r => exact Quot.sound (.rel _ _ (hop r))
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

@[instance_reducible]
instance instCategoryFreeGrayHom₂ (G : GrayComputad.{u}) {a b : FreeGray G}
    (f f' : a ⟶ b) : Category.{u} (f ⟶ f') where
  Hom α α' := FreeGrayHom₃ G α α'
  id α := Quot.mk _ (.id α)
  comp := Quot.lift₂ (fun Γ Δ => Quot.mk _ (.vcomp Γ Δ))
    (fun Γ _ _ hΔ => freeGray_wd₁ (.vcomp Γ) (.vcomp_congr_right Γ) hΔ)
    (fun _ _ Δ hΓ => freeGray_wd₁ (fun x => .vcomp x Δ) (.vcomp_congr_left Δ) hΓ)
  id_comp := fun Γ => Quot.inductionOn Γ fun e => Quot.sound (.rel _ _ (.id_vcomp e))
  comp_id := fun Γ => Quot.inductionOn Γ fun e => Quot.sound (.rel _ _ (.vcomp_id e))
  assoc := fun Γ Δ Λ => Quot.inductionOn Γ fun a' => Quot.inductionOn Δ fun b' =>
    Quot.inductionOn Λ fun c' => Quot.sound (.rel _ _ (.vcomp_assoc a' b' c'))

lemma freeGray_eqToHom {G : GrayComputad.{u}} {a b : FreeGray G}
    {f f' : a ⟶ b} {α α' : f ⟶ f'} (h : α = α') :
    Quot.mk (Relation.EqvGen (GrayCellRel G)) (.eqToHom h) = (eqToHom h : α ⟶ α') := by
  cases h; exact Quot.sound (.rel _ _ (.eqToHom_rfl α))

@[instance_reducible]
instance instBoxCategoryFreeGray (G : GrayComputad.{u}) : BoxCategory.{u, u, u} (FreeGray G) where
  cellHomCategory := @fun {_ _} f f' => instCategoryFreeGrayHom₂ G f f'
  hComp₃ := @fun {_ _ _ _ _ _ _ _ _} Γ Δ =>
    Quot.lift₂ (fun g d => Quot.mk _ (.hComp₃ g d))
      (fun g _ _ hΔ => freeGray_wd₁ (.hComp₃ g) (.hComp₃_congr_right g) hΔ)
      (fun _ _ d hΓ => freeGray_wd₁ (fun x => .hComp₃ x d) (.hComp₃_congr_left d) hΓ) Γ Δ
  whiskerLeft₃ := @fun {_ _ _} f {_ _ _ _} Φ =>
    Quot.lift (fun e => Quot.mk _ (.whiskerLeft₃ f e))
      (fun _ _ h => freeGray_wd₁ (.whiskerLeft₃ f) (.whiskerLeft₃_congr f) h) Φ
  whiskerRight₃ := @fun {_ _ _ _ _ _ _} Γ g =>
    Quot.lift (fun e => Quot.mk _ (.whiskerRight₃ e g))
      (fun _ _ h => freeGray_wd₁ (fun x => .whiskerRight₃ x g) (.whiskerRight₃_congr g) h) Γ
  hComp₃_id α β := Quot.sound (.rel _ _ (.hComp₃_id α β))
  hComp₃_id_left := @fun {_ _ _ _ _ _} Γ => Quot.inductionOn Γ fun g => by
    refine (Quot.sound (.rel _ _ (.hComp₃_id_left g))).trans ?_
    rw [← freeGray_eqToHom, ← freeGray_eqToHom]; rfl
  hComp₃_id_right := @fun {_ _ _ _ _ _} Γ => Quot.inductionOn Γ fun g => by
    refine (Quot.sound (.rel _ _ (.hComp₃_id_right g))).trans ?_
    rw [← freeGray_eqToHom, ← freeGray_eqToHom]; rfl
  hComp₃_assoc := @fun {_ _ _ _ _ _ _ _ _ _ _ _} Γ Δ Λ =>
    Quot.inductionOn Γ fun g => Quot.inductionOn Δ fun d => Quot.inductionOn Λ fun l => by
      refine (Quot.sound (.rel _ _ (.hComp₃_assoc g d l))).trans ?_
      rw [← freeGray_eqToHom, ← freeGray_eqToHom]; rfl
  middle_four_exchange₃ := @fun {_ _ _ _ _ _ _ _ _ _ _} Γ Φ Δ Ψ =>
    Quot.inductionOn Γ fun g => Quot.inductionOn Φ fun p => Quot.inductionOn Δ fun d =>
      Quot.inductionOn Ψ fun q => Quot.sound (.rel _ _ (.middle_four_exchange₃ g p d q))
  id_whiskerRight₃ α g := Quot.sound (.rel _ _ (.id_whiskerRight₃ α g))
  whiskerLeft₃_id := @fun {_ _ _} f {_ _} β =>
    Quot.sound (Relation.EqvGen.rel _ _ (.whiskerLeft₃_id f β))
  comp_whiskerRight₃ := @fun {_ _ _ _ _ _ _ _} Γ Γ' g =>
    Quot.inductionOn Γ fun e => Quot.inductionOn Γ' fun e' =>
      Quot.sound (.rel _ _ (.comp_whiskerRight₃ e e' g))
  whiskerLeft₃_comp := @fun {_ _ _} f {_ _ _ _ _} Φ Φ' =>
    Quot.inductionOn Φ fun e => Quot.inductionOn Φ' fun e' =>
      Quot.sound (.rel _ _ (.whiskerLeft₃_comp f e e'))
  whiskerRight₃_hComp₃ := @fun {_ _ _ _ _ _ _ _ _ _} Γ Δ g =>
    Quot.inductionOn Γ fun e => Quot.inductionOn Δ fun d => by
      refine (Quot.sound (.rel _ _ (.whiskerRight₃_hComp₃ e d g))).trans ?_
      rw [← freeGray_eqToHom, ← freeGray_eqToHom]; rfl
  whiskerLeft₃_hComp₃ := @fun {_ _ _} f {_ _ _ _ _ _ _} Φ Ψ =>
    Quot.inductionOn Φ fun e => Quot.inductionOn Ψ fun d => by
      refine (Quot.sound (.rel _ _ (.whiskerLeft₃_hComp₃ f e d))).trans ?_
      rw [← freeGray_eqToHom, ← freeGray_eqToHom]; rfl
  whiskerRight₃_id := @fun {_ _ _ _ _ _} Γ => Quot.inductionOn Γ fun e => by
    refine (Quot.sound (.rel _ _ (.whiskerRight₃_id e))).trans ?_
    rw [← freeGray_eqToHom, ← freeGray_eqToHom]; rfl
  id_whiskerLeft₃ := @fun {_ _ _ _ _ _} Γ => Quot.inductionOn Γ fun e => by
    refine (Quot.sound (.rel _ _ (.id_whiskerLeft₃ e))).trans ?_
    rw [← freeGray_eqToHom, ← freeGray_eqToHom]; rfl
  whiskerRight₃_comp := @fun {_ _ _ _ _ _ _ _} Γ g h => Quot.inductionOn Γ fun e => by
    refine (Quot.sound (.rel _ _ (.whiskerRight₃_comp e g h))).trans ?_
    rw [← freeGray_eqToHom, ← freeGray_eqToHom]; rfl
  comp_whiskerLeft₃ := @fun {_ _ _ _} f g {_ _ _ _} Λ => Quot.inductionOn Λ fun e => by
    refine (Quot.sound (.rel _ _ (.comp_whiskerLeft₃ f g e))).trans ?_
    rw [← freeGray_eqToHom, ← freeGray_eqToHom]; rfl
  whisker_assoc₃ := @fun {_ _ _ _} f {_ _ _ _} Δ h => Quot.inductionOn Δ fun e => by
    refine (Quot.sound (.rel _ _ (.whisker_assoc₃ f e h))).trans ?_
    rw [← freeGray_eqToHom, ← freeGray_eqToHom]; rfl

@[instance_reducible]
instance instOplaxGrayCategoryFreeGray (G : GrayComputad.{u}) :
    OplaxGrayCategory.{u, u, u} (FreeGray G) where
  interchange α β := Quot.mk _ (.interchange α β)
  interchange_id_left := @fun {_ _ _} f {_ _} β => by
    refine (Quot.sound (Relation.EqvGen.rel _ _ (.interchange_id_left f β))).trans ?_
    rw [← freeGray_eqToHom, ← freeGray_eqToHom]; rfl
  interchange_id_right α g := by
    refine (Quot.sound (.rel _ _ (.interchange_id_right α g))).trans ?_
    rw [← freeGray_eqToHom, ← freeGray_eqToHom]; rfl
  interchange_comp_left α α' β := by
    refine (Quot.sound (.rel _ _ (.interchange_comp_left α α' β))).trans ?_
    rw [← freeGray_eqToHom, ← freeGray_eqToHom, ← freeGray_eqToHom]; rfl
  interchange_comp_right α β β' := by
    refine (Quot.sound (.rel _ _ (.interchange_comp_right α β β'))).trans ?_
    rw [← freeGray_eqToHom, ← freeGray_eqToHom, ← freeGray_eqToHom]; rfl
  interchange_whiskerLeft := @fun {_ _ _ _} f {_ _ _ _} β γ => by
    refine (Quot.sound (Relation.EqvGen.rel _ _ (.interchange_whiskerLeft f β γ))).trans ?_
    rw [← freeGray_eqToHom, ← freeGray_eqToHom]; rfl
  interchange_whiskerRight α β h := by
    refine (Quot.sound (.rel _ _ (.interchange_whiskerRight α β h))).trans ?_
    rw [← freeGray_eqToHom, ← freeGray_eqToHom]; rfl
  interchange_medial := @fun {_ _ _ _ _ _} α g {_ _} γ => by
    refine (Quot.sound (Relation.EqvGen.rel _ _ (.interchange_medial α g γ))).trans ?_
    rw [← freeGray_eqToHom, ← freeGray_eqToHom]; rfl
  interchange_natural_left := @fun {_ _ _ _ _ _ _ _ _} Γ β =>
    Quot.inductionOn Γ fun e => Quot.sound (.rel _ _ (.interchange_natural_left e β))
  interchange_natural_right := @fun {_ _ _ _ _ _ _} α {_ _} Δ =>
    Quot.inductionOn Δ fun e => Quot.sound (.rel _ _ (.interchange_natural_right α e))

/-- Object mapping of `diagGray`, bundling `FreeGray G` into `CatGray`. -/
abbrev diagGrayObj (G : CtdGray.{u}) : CatGray.{u} := OplaxGrayCat.of (FreeGray G)

/-- Singleton $3$-cell generator in `FreeGray G` corresponding to `Γ : G.Gen₃`. -/
def freeGrayGen {G : GrayComputad.{u}} (Γ : G.Gen₃) :
    G.freeCell₂ (G.dom₃ Γ) ⟶ G.freeCell₂ (G.cod₃ Γ) := Quot.mk _ (.gen Γ)

/-- Canonical strict sesquifunctor identifying `FreeSesqui G.toSesquiComputad` with the underlying
sesquicategory of `FreeGray G`. -/
def toFreeGraySesqui (G : GrayComputad.{u}) :
    diagSesObj G.toSesquiComputad ⟶ (diagGrayObj G).toSesquiCat where
  toFunctor :=
    { obj := FreeGray.ofSesqui, map := fun f => freeGrayHom₁OfSesqui f,
      map_id := fun _ => rfl, map_comp := fun _ _ => rfl }
  map₂ α := freeGrayHom₂OfSesqui α
  map₂_id _ := rfl
  map₂_comp _ := fun _ => rfl
  map₂_whiskerLeft := @fun {_ _ _} _ {_ _} _ => by
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]; rfl
  map₂_whiskerRight := @fun {_ _ _ _ _} _ _ => by
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]; rfl

/-- Inverse strict sesquifunctor projecting the underlying sesquicategory of `FreeGray G` to
`FreeSesqui G.toSesquiComputad`. -/
def fromFreeGraySesqui (G : GrayComputad.{u}) :
    (diagGrayObj G).toSesquiCat ⟶ diagSesObj G.toSesquiComputad where
  toFunctor :=
    { obj := FreeGray.toSesqui, map := FreeGrayHom₁.toSesqui,
      map_id := fun _ => rfl, map_comp := fun _ _ => rfl }
  map₂ := FreeGrayHom₂.toSesqui
  map₂_id _ := rfl
  map₂_comp _ := fun _ => rfl
  map₂_whiskerLeft := @fun {_ _ _} _ {_ _} _ => by
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]; rfl
  map₂_whiskerRight := @fun {_ _ _ _ _} _ _ => by
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]; rfl

lemma toFreeGray_comp_fromFreeGray (G : GrayComputad.{u}) :
    toFreeGraySesqui G ≫ fromFreeGraySesqui G = 𝟙 (diagSesObj G.toSesquiComputad) :=
  StrictSesquiFunctor.ext rfl (fun _ => by rfl)

lemma fromFreeGray_comp_toFreeGray (G : GrayComputad.{u}) :
    fromFreeGraySesqui G ≫ toFreeGraySesqui G = 𝟙 (diagGrayObj G).toSesquiCat :=
  StrictSesquiFunctor.ext rfl (fun _ => by rfl)

end Papers.arxiv_2203_08783

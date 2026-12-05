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

public import Papers.arxiv_2203_08783.FreeSesquicategory
public import PaperLib.CategoryTheory.HigherDimensional.GrayCategory.OplaxGray

/-!
# Gray-Computads and Small Oplax Gray-Categories (`CtdGray` and `CatGray`)

Formalizes the computad and category layer of the Gray-computad / oplax Gray-category
semantics (`* = Gray`) in Section 3 (*Diagram Semantics*) of Edward Morehouse's *"$2$-Categories
from a Gray Perspective"* (`arXiv:2203.08783v1`, CC BY 4.0) under standard Lean axioms:

1. **Gray-computads (`CtdGray`)**: `GrayComputad` with ordered string-diagram boundaries in
   `diagSes`, globularity laws `globularity₃_dom` and `globularity₃_cod` into `diag₁`, and
   morphisms `GrayComputadHom` forming `CtdGray`.
2. **Small oplax Gray-categories (`CatGray`)**: bundled `OplaxGrayCat` and strict Gray-functors
   `StrictGrayFunctor` forming `CatGray` (`instCategoryOplaxGrayCat`).

## Source correspondence

Formalizes Gray-computads (`CtdGray`) and small oplax Gray-categories (`CatGray`) in
`content/parts/diagram_semantics.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_08783

open CategoryTheory
open scoped CategoryTheory.Sesquicategory CategoryTheory.BoxCategory

universe u


/-! ## Gray-Computads and Globularity (`CtdGray`) -/

/-- Domain $1$-cell of a bundled $2$-cell `c : Cell₂ C` as a `Cell₁ C`. -/
def Cell₂.domCell₁ {C : Type u} [Sesquicategory.{u, u} C] (c : Cell₂ C) : Cell₁ C :=
  ⟨c.dom₀, c.cod₀, c.dom₁⟩

/-- Codomain $1$-cell of a bundled $2$-cell `c : Cell₂ C` as a `Cell₁ C`. -/
def Cell₂.codCell₁ {C : Type u} [Sesquicategory.{u, u} C] (c : Cell₂ C) : Cell₁ C :=
  ⟨c.dom₀, c.cod₀, c.cod₁⟩

/-- A **Gray-computad** extends a sesquicomputad with $3$-generators `Gen₃` whose boundaries
`dom₃, cod₃` are parallel ordered string diagrams in `diagSes.obj toSesquiComputad`. -/
@[ext]
structure GrayComputad extends SesquiComputad.{u} where
  /-- The type of $3$-generators. -/
  Gen₃ : Type u
  /-- $0$-cell source of a $3$-generator. -/
  src₃ : Gen₃ → Gen₀
  /-- $0$-cell target of a $3$-generator. -/
  tgt₃ : Gen₃ → Gen₀
  /-- $1$-cell domain dot diagram of a $3$-generator. -/
  dom₁₃ : ∀ Γ : Gen₃, toOneComputad.freeObj (src₃ Γ) ⟶ toOneComputad.freeObj (tgt₃ Γ)
  /-- $1$-cell codomain dot diagram of a $3$-generator. -/
  cod₁₃ : ∀ Γ : Gen₃, toOneComputad.freeObj (src₃ Γ) ⟶ toOneComputad.freeObj (tgt₃ Γ)
  /-- Domain $2$-cell (ordered string diagram) of a $3$-generator. -/
  dom₃ : ∀ Γ : Gen₃, toSesquiComputad.freeHom (dom₁₃ Γ) ⟶ toSesquiComputad.freeHom (cod₁₃ Γ)
  /-- Codomain $2$-cell (ordered string diagram) of a $3$-generator. -/
  cod₃ : ∀ Γ : Gen₃, toSesquiComputad.freeHom (dom₁₃ Γ) ⟶ toSesquiComputad.freeHom (cod₁₃ Γ)

namespace GrayComputad

/-- Domain $2$-cell of `Γ` bundled in `Cell₂ (diagSes.obj G.toSesquiComputad)`. -/
def domCell₃ (G : GrayComputad.{u}) (Γ : G.Gen₃) : Cell₂ (diagSes.obj G.toSesquiComputad) :=
  ⟨G.toSesquiComputad.freeObj (G.src₃ Γ), G.toSesquiComputad.freeObj (G.tgt₃ Γ),
    G.toSesquiComputad.freeHom (G.dom₁₃ Γ), G.toSesquiComputad.freeHom (G.cod₁₃ Γ), G.dom₃ Γ⟩

/-- Codomain $2$-cell of `Γ` bundled in `Cell₂ (diagSes.obj G.toSesquiComputad)`. -/
def codCell₃ (G : GrayComputad.{u}) (Γ : G.Gen₃) : Cell₂ (diagSes.obj G.toSesquiComputad) :=
  ⟨G.toSesquiComputad.freeObj (G.src₃ Γ), G.toSesquiComputad.freeObj (G.tgt₃ Γ),
    G.toSesquiComputad.freeHom (G.dom₁₃ Γ), G.toSesquiComputad.freeHom (G.cod₁₃ Γ), G.cod₃ Γ⟩

/-- First globularity law into `diag₁`: `dom ∘ dom = dom ∘ cod` for $3$-generators. -/
theorem globularity₃_dom (G : GrayComputad.{u}) :
    ((Cell₂.domCell₁ (C := diagSes.obj G.toSesquiComputad) ∘ G.domCell₃ :
        G.Gen₃ → Cell₁ (diag₁.obj G.toOneComputad))) =
      Cell₂.domCell₁ (C := diagSes.obj G.toSesquiComputad) ∘ G.codCell₃ := rfl

/-- Second globularity law into `diag₁`: `cod ∘ dom = cod ∘ cod` for $3$-generators. -/
theorem globularity₃_cod (G : GrayComputad.{u}) :
    ((Cell₂.codCell₁ (C := diagSes.obj G.toSesquiComputad) ∘ G.domCell₃ :
        G.Gen₃ → Cell₁ (diag₁.obj G.toOneComputad))) =
      Cell₂.codCell₁ (C := diagSes.obj G.toSesquiComputad) ∘ G.codCell₃ := rfl

end GrayComputad

lemma functor_map_heq_of_eq {C D : Type u} [Category.{u} C] [Category.{u} D]
    {F₁ F₂ : C ⥤ D} (h : F₁ = F₂) {a b : C} (f : a ⟶ b) : HEq (F₁.map f) (F₂.map f) := by
  subst h; rfl

/-- On $1$-cell paths, `(diagSes.map φ).toFunctor` agrees with `(diag₁.map φ.toOneComputadHom)`. -/
lemma diagSes_map_hom {G H : CtdSes.{u}} (φ : G ⟶ H) {a b : G.Gen₀}
    (p : G.toOneComputad.freeObj a ⟶ G.toOneComputad.freeObj b) :
    (diagSes.map φ).toFunctor.map (G.freeHom p) =
      H.freeHom ((diag₁.map φ.toOneComputadHom).toFunctor.map p) := by
  have hcat : diag₁.map φ.toOneComputadHom =
      lift₁ (φ.toOneComputadHom ≫ cone₁.app H.toOneComputad) :=
    lift₁_unique (φ.toOneComputadHom ≫ cone₁.app H.toOneComputad)
      (diag₁.map φ.toOneComputadHom) (cone₁.naturality φ.toOneComputadHom).symm
  exact eq_of_heq (functor_map_heq_of_eq (congrArg Cat.Hom.toFunctor hcat).symm p)

/-- Action of `diagSes.map φ` on ordered string-diagram $2$-cells with `freeMap` endpoints. -/
def freeMap₂ {G H : CtdSes.{u}} (φ : G ⟶ H) {a b : G.Gen₀}
    {p q : G.toOneComputad.freeObj a ⟶ G.toOneComputad.freeObj b}
    (δ : G.freeHom p ⟶ G.freeHom q) :
    H.freeHom (freeMap φ.toOneComputadHom p) ⟶ H.freeHom (freeMap φ.toOneComputadHom q) :=
  eqToHom (diagSes_map_hom φ p).symm ≫ (diagSes.map φ).map₂ δ ≫ eqToHom (diagSes_map_hom φ q)

/-- A morphism of Gray-computads preserving $0$-, $1$-, $2$-, and $3$-cell boundaries. -/
structure GrayComputadHom (G H : GrayComputad.{u}) extends
    SesquiComputadHom G.toSesquiComputad H.toSesquiComputad where
  /-- Map on $3$-generators. -/
  map₃ : G.Gen₃ → H.Gen₃
  /-- Preservation of $0$-cell source of a $3$-generator. -/
  map_src₃ : ∀ Γ : G.Gen₃, H.src₃ (map₃ Γ) = map₀ (G.src₃ Γ)
  /-- Preservation of $0$-cell target of a $3$-generator. -/
  map_tgt₃ : ∀ Γ : G.Gen₃, H.tgt₃ (map₃ Γ) = map₀ (G.tgt₃ Γ)
  /-- Preservation of $1$-cell domain of a $3$-generator. -/
  map_dom₁₃ : ∀ Γ : G.Gen₃,
    (diag₁.map toOneComputadHom).toFunctor.map (G.dom₁₃ Γ) =
      eqToHom (congrArg H.toOneComputad.freeObj (map_src₃ Γ).symm) ≫
        H.dom₁₃ (map₃ Γ) ≫ eqToHom (congrArg H.toOneComputad.freeObj (map_tgt₃ Γ))
  /-- Preservation of $1$-cell codomain of a $3$-generator. -/
  map_cod₁₃ : ∀ Γ : G.Gen₃,
    (diag₁.map toOneComputadHom).toFunctor.map (G.cod₁₃ Γ) =
      eqToHom (congrArg H.toOneComputad.freeObj (map_src₃ Γ).symm) ≫
        H.cod₁₃ (map₃ Γ) ≫ eqToHom (congrArg H.toOneComputad.freeObj (map_tgt₃ Γ))
  /-- Preservation of ordered string-diagram $2$-cell domain of a $3$-generator. -/
  map_dom₃ : ∀ Γ : G.Gen₃,
    (diagSes.map toSesquiComputadHom).map₂ (G.dom₃ Γ) =
      eqToHom ((diagSes_map_hom toSesquiComputadHom (G.dom₁₃ Γ)).trans (map_dom₁₃ Γ)) ≫
        (eqToHom (congrArg H.toSesquiComputad.freeObj (map_src₃ Γ).symm) ◁₂
          (H.dom₃ (map₃ Γ) ▷₂ eqToHom (congrArg H.toSesquiComputad.freeObj (map_tgt₃ Γ)))) ≫
        eqToHom ((diagSes_map_hom toSesquiComputadHom (G.cod₁₃ Γ)).trans (map_cod₁₃ Γ)).symm
  /-- Preservation of ordered string-diagram $2$-cell codomain of a $3$-generator. -/
  map_cod₃ : ∀ Γ : G.Gen₃,
    (diagSes.map toSesquiComputadHom).map₂ (G.cod₃ Γ) =
      eqToHom ((diagSes_map_hom toSesquiComputadHom (G.dom₁₃ Γ)).trans (map_dom₁₃ Γ)) ≫
        (eqToHom (congrArg H.toSesquiComputad.freeObj (map_src₃ Γ).symm) ◁₂
          (H.cod₃ (map₃ Γ) ▷₂ eqToHom (congrArg H.toSesquiComputad.freeObj (map_tgt₃ Γ)))) ≫
        eqToHom ((diagSes_map_hom toSesquiComputadHom (G.cod₁₃ Γ)).trans (map_cod₁₃ Γ)).symm

@[ext]
lemma GrayComputadHom.ext {G H : GrayComputad.{u}} {φ ψ : GrayComputadHom G H}
    (h₁ : φ.toSesquiComputadHom = ψ.toSesquiComputadHom) (h₃ : φ.map₃ = ψ.map₃) : φ = ψ := by
  rcases φ with ⟨φ₁, φ₃, _, _, _, _, _, _⟩; rcases ψ with ⟨ψ₁, ψ₃, _, _, _, _, _, _⟩
  dsimp at h₁ h₃; subst h₁ h₃; rfl

lemma whisker_eqToHom_heq {C : Type u} [Sesquicategory.{u, u} C]
    {a a' b b' : C} (hs : a' = a) (ht : b = b') {u' v' : a' ⟶ b'} {u v : a ⟶ b}
    (hu : u' = eqToHom hs ≫ u ≫ eqToHom ht) (hv : eqToHom hs ≫ v ≫ eqToHom ht = v')
    (α : u ⟶ v) :
    HEq (eqToHom hu ≫ (eqToHom hs ◁₂ (α ▷₂ eqToHom ht)) ≫ eqToHom hv) α := by
  cases hs; cases ht
  refine (eqToHom_comp_heq _ _ _).trans ?_
  rw [eqToHom_refl, eqToHom_refl, Sesquicategory.whiskerRight_id, Sesquicategory.id_whiskerLeft]
  exact eqToHom_conj_comp_heq _ _ _ _ α

lemma whisker_eqToHom_of_heq {C : Type u} [Sesquicategory.{u, u} C]
    {a a' b b' : C} {hs : a' = a} {ht : b = b'} {u' v' : a' ⟶ b'} {u v : a ⟶ b}
    (hu : u' = eqToHom hs ≫ u ≫ eqToHom ht) (hv : eqToHom hs ≫ v ≫ eqToHom ht = v')
    {α' : u' ⟶ v'} {α : u ⟶ v} (h : HEq α' α) :
    α' = eqToHom hu ≫ (eqToHom hs ◁₂ (α ▷₂ eqToHom ht)) ≫ eqToHom hv := by
  cases hs; cases ht
  have hu₀ : u' = u := by simpa using hu
  have hv₀ : v = v' := by simpa using hv
  cases hu₀; cases hv₀; cases h
  exact (eq_of_heq (whisker_eqToHom_heq rfl rfl hu hv α)).symm

lemma heq_of_whisker_eqToHom {C : Type u} [Sesquicategory.{u, u} C]
    {a a' b b' : C} {hs : a' = a} {ht : b = b'} {u' v' : a' ⟶ b'} {u v : a ⟶ b}
    {hu : u' = eqToHom hs ≫ u ≫ eqToHom ht} {hv : eqToHom hs ≫ v ≫ eqToHom ht = v'}
    {α' : u' ⟶ v'} {α : u ⟶ v}
    (h : α' = eqToHom hu ≫ (eqToHom hs ◁₂ (α ▷₂ eqToHom ht)) ≫ eqToHom hv) :
    HEq α' α := by
  rw [h]; exact whisker_eqToHom_heq hs ht hu hv α

lemma strictSesqui_map₂_heq {X Y : SesquiCat.{u}} (F : X ⟶ Y)
    {a₁ b₁ a₂ b₂ : X} (ha : a₁ = a₂) (hb : b₁ = b₂)
    {u₁ v₁ : a₁ ⟶ b₁} {u₂ v₂ : a₂ ⟶ b₂} (hu : HEq u₁ u₂) (hv : HEq v₁ v₂)
    {α₁ : u₁ ⟶ v₁} {α₂ : u₂ ⟶ v₂} (hα : HEq α₁ α₂) : HEq (F.map₂ α₁) (F.map₂ α₂) := by
  cases ha; cases hb; cases hu; cases hv; cases hα; rfl

lemma strictSesqui_congr_map₂ {X Y : SesquiCat.{u}} {F₁ F₂ : X ⟶ Y}
    (h : F₁ = F₂) {a b : X} {f f' : a ⟶ b} (δ : f ⟶ f') : HEq (F₁.map₂ δ) (F₂.map₂ δ) := by
  subst h; rfl

lemma map_bdry₁_comp {G H K : OneComputad.{u}}
    (φ : OneComputadHom G H) (ψ : OneComputadHom H K)
    {sG tG : G.Gen₀} {sH tH : H.Gen₀} {sK tK : K.Gen₀}
    (hsφ : sH = φ.map₀ sG) (htφ : tH = φ.map₀ tG) (hsψ : sK = ψ.map₀ sH) (htψ : tK = ψ.map₀ tH)
    (pG : G.freeObj sG ⟶ G.freeObj tG) (pH : H.freeObj sH ⟶ H.freeObj tH)
    (pK : K.freeObj sK ⟶ K.freeObj tK)
    (hφ : (diag₁.map φ).toFunctor.map pG =
      eqToHom (congrArg H.freeObj hsφ.symm) ≫ pH ≫ eqToHom (congrArg H.freeObj htφ))
    (hψ : (diag₁.map ψ).toFunctor.map pH =
      eqToHom (congrArg K.freeObj hsψ.symm) ≫ pK ≫ eqToHom (congrArg K.freeObj htψ)) :
    (diag₁.map (OneComputadHom.comp φ ψ)).toFunctor.map pG =
      eqToHom (congrArg K.freeObj (hsψ.trans (congrArg ψ.map₀ hsφ)).symm) ≫
        pK ≫ eqToHom (congrArg K.freeObj (htψ.trans (congrArg ψ.map₀ htφ))) := by
  rw [diag₁_map_comp_apply, hφ]
  change (diag₁.map ψ).toFunctor.map
      (eqToHom (congrArg H.freeObj hsφ.symm) ≫ pH ≫ eqToHom (congrArg H.freeObj htφ)) = _
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map, hψ]
  change eqToHom (congrArg (fun x => K.freeObj (ψ.map₀ x)) hsφ.symm) ≫
      (eqToHom (congrArg K.freeObj hsψ.symm) ≫ pK ≫ eqToHom (congrArg K.freeObj htψ)) ≫
      eqToHom (congrArg (fun x => K.freeObj (ψ.map₀ x)) htφ) = _
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

namespace GrayComputadHom

/-- Identity morphism on a Gray-computad. -/
def id (G : GrayComputad.{u}) : GrayComputadHom G G where
  toSesquiComputadHom := SesquiComputadHom.id G.toSesquiComputad
  map₃ Γ := Γ; map_src₃ _ := rfl; map_tgt₃ _ := rfl
  map_dom₁₃ Γ := by
    change (diag₁.map (OneComputadHom.id G.toOneComputad)).toFunctor.map (G.dom₁₃ Γ) =
      𝟙 _ ≫ G.dom₁₃ Γ ≫ 𝟙 _
    rw [diag₁_map_id_apply]; simp; rfl
  map_cod₁₃ Γ := by
    change (diag₁.map (OneComputadHom.id G.toOneComputad)).toFunctor.map (G.cod₁₃ Γ) =
      𝟙 _ ≫ G.cod₁₃ Γ ≫ 𝟙 _
    rw [diag₁_map_id_apply]; simp; rfl
  map_dom₃ Γ := whisker_eqToHom_of_heq _ _
    (strictSesqui_congr_map₂ (diagSes.map_id G.toSesquiComputad) (G.dom₃ Γ))
  map_cod₃ Γ := whisker_eqToHom_of_heq _ _
    (strictSesqui_congr_map₂ (diagSes.map_id G.toSesquiComputad) (G.cod₃ Γ))

/-- Composition of Gray-computad morphisms. -/
def comp {G H K : GrayComputad.{u}} (φ : GrayComputadHom G H)
    (ψ : GrayComputadHom H K) : GrayComputadHom G K where
  toSesquiComputadHom := SesquiComputadHom.comp φ.toSesquiComputadHom ψ.toSesquiComputadHom
  map₃ := ψ.map₃ ∘ φ.map₃
  map_src₃ Γ := (ψ.map_src₃ (φ.map₃ Γ)).trans (congrArg ψ.map₀ (φ.map_src₃ Γ))
  map_tgt₃ Γ := (ψ.map_tgt₃ (φ.map₃ Γ)).trans (congrArg ψ.map₀ (φ.map_tgt₃ Γ))
  map_dom₁₃ Γ := map_bdry₁_comp φ.toOneComputadHom ψ.toOneComputadHom
    (φ.map_src₃ Γ) (φ.map_tgt₃ Γ) (ψ.map_src₃ _) (ψ.map_tgt₃ _) _ _ _
    (φ.map_dom₁₃ Γ) (ψ.map_dom₁₃ _)
  map_cod₁₃ Γ := map_bdry₁_comp φ.toOneComputadHom ψ.toOneComputadHom
    (φ.map_src₃ Γ) (φ.map_tgt₃ Γ) (ψ.map_src₃ _) (ψ.map_tgt₃ _) _ _ _
    (φ.map_cod₁₃ Γ) (ψ.map_cod₁₃ _)
  map_dom₃ Γ := whisker_eqToHom_of_heq _ _ <|
    (strictSesqui_congr_map₂
      (diagSes.map_comp φ.toSesquiComputadHom ψ.toSesquiComputadHom) (G.dom₃ Γ)).trans <|
      (strictSesqui_map₂_heq (diagSes.map ψ.toSesquiComputadHom)
        (congrArg H.toSesquiComputad.freeObj (φ.map_src₃ Γ).symm)
        (congrArg H.toSesquiComputad.freeObj (φ.map_tgt₃ Γ).symm)
        (by rw [diagSes_map_hom, φ.map_dom₁₃]; exact eqToHom_comp_heq _ _ _)
        (by rw [diagSes_map_hom, φ.map_cod₁₃]; exact eqToHom_comp_heq _ _ _)
        (heq_of_whisker_eqToHom (φ.map_dom₃ Γ))).trans
      (heq_of_whisker_eqToHom (ψ.map_dom₃ (φ.map₃ Γ)))
  map_cod₃ Γ := whisker_eqToHom_of_heq _ _ <|
    (strictSesqui_congr_map₂
      (diagSes.map_comp φ.toSesquiComputadHom ψ.toSesquiComputadHom) (G.cod₃ Γ)).trans <|
      (strictSesqui_map₂_heq (diagSes.map ψ.toSesquiComputadHom)
        (congrArg H.toSesquiComputad.freeObj (φ.map_src₃ Γ).symm)
        (congrArg H.toSesquiComputad.freeObj (φ.map_tgt₃ Γ).symm)
        (by rw [diagSes_map_hom, φ.map_dom₁₃]; exact eqToHom_comp_heq _ _ _)
        (by rw [diagSes_map_hom, φ.map_cod₁₃]; exact eqToHom_comp_heq _ _ _)
        (heq_of_whisker_eqToHom (φ.map_cod₃ Γ))).trans
      (heq_of_whisker_eqToHom (ψ.map_cod₃ (φ.map₃ Γ)))

end GrayComputadHom

/-- The category `CtdGray` of Gray-computads. -/
abbrev CtdGray : Type (u + 1) := GrayComputad.{u}

instance instCategoryGrayComputad : Category.{u} CtdGray.{u} where
  Hom := GrayComputadHom; id := GrayComputadHom.id; comp := GrayComputadHom.comp
  id_comp _ := by ext <;> rfl
  comp_id _ := by ext <;> rfl
  assoc _ _ _ := by ext <;> rfl

@[simp]
lemma ctdGray_id_toSesqui (G : CtdGray.{u}) :
    @Eq (G.toSesquiComputad ⟶ G.toSesquiComputad) (𝟙 G : G ⟶ G).toSesquiComputadHom
      (𝟙 G.toSesquiComputad) := rfl

@[simp]
lemma ctdGray_comp_toSesqui {G H K : CtdGray.{u}} (φ : G ⟶ H) (ψ : H ⟶ K) :
    @Eq (G.toSesquiComputad ⟶ K.toSesquiComputad) (φ ≫ ψ).toSesquiComputadHom
      ((φ.toSesquiComputadHom : G.toSesquiComputad ⟶ H.toSesquiComputad) ≫
        ψ.toSesquiComputadHom) := rfl

@[simp] lemma ctdGray_id_map₃ (G : CtdGray.{u}) (Γ : G.Gen₃) : (𝟙 G : G ⟶ G).map₃ Γ = Γ := rfl

@[simp] lemma ctdGray_comp_map₃ {G H K : CtdGray.{u}} (φ : G ⟶ H) (ψ : H ⟶ K) (Γ : G.Gen₃) :
    (φ ≫ ψ).map₃ Γ = ψ.map₃ (φ.map₃ Γ) := rfl

/-! ## Bundled Small Oplax Gray-Categories and Strict Gray-Functors (`CatGray`) -/

/-- Bundled small oplax Gray-category `OplaxGrayCat.{u}`. -/
structure OplaxGrayCat : Type (u + 1) where
  /-- Underlying type of $0$-cells. -/
  obj : Type u
  /-- Bundled `OplaxGrayCategory` structure on `obj`. -/
  [inst : OplaxGrayCategory.{u, u, u} obj]

instance : CoeSort OplaxGrayCat.{u} (Type u) := ⟨OplaxGrayCat.obj⟩
scoped[Papers.arxiv_2203_08783] attribute [instance] OplaxGrayCat.inst
open scoped Papers.arxiv_2203_08783

/-- Construct a bundled `OplaxGrayCat` from a type with an `OplaxGrayCategory` instance. -/
abbrev OplaxGrayCat.of (C : Type u) [OplaxGrayCategory.{u, u, u} C] : OplaxGrayCat.{u} := ⟨C⟩

/-- Underlying bundled `SesquiCat` of an `OplaxGrayCat`. -/
abbrev OplaxGrayCat.toSesquiCat (C : OplaxGrayCat.{u}) : SesquiCat.{u} := ⟨C.obj⟩

/-- Action of a strict sesquifunctor on the source `(α ▷₂ g) ≫ (f' ◁₂ β)` of an interchanger. -/
lemma StrictSesquiFunctor.map₂_interchange_src {C D : SesquiCat.{u}}
    (F : StrictSesquiFunctor C D) {a b c : C} {f f' : a ⟶ b} {g g' : b ⟶ c}
    (α : f ⟶ f') (β : g ⟶ g') :
    F.map₂ ((α ▷₂ g) ≫ (f' ◁₂ β)) =
      eqToHom (F.toFunctor.map_comp f g) ≫
        ((F.map₂ α ▷₂ F.toFunctor.map g) ≫ (F.toFunctor.map f' ◁₂ F.map₂ β)) ≫
        eqToHom (F.toFunctor.map_comp f' g').symm := by
  rw [F.map₂_comp, F.map₂_whiskerRight, F.map₂_whiskerLeft]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- Action of a strict sesquifunctor on the target `(f ◁₂ β) ≫ (α ▷₂ g')` of an interchanger. -/
lemma StrictSesquiFunctor.map₂_interchange_tgt {C D : SesquiCat.{u}}
    (F : StrictSesquiFunctor C D) {a b c : C} {f f' : a ⟶ b} {g g' : b ⟶ c}
    (α : f ⟶ f') (β : g ⟶ g') :
    F.map₂ ((f ◁₂ β) ≫ (α ▷₂ g')) =
      eqToHom (F.toFunctor.map_comp f g) ≫
        ((F.toFunctor.map f ◁₂ F.map₂ β) ≫ (F.map₂ α ▷₂ F.toFunctor.map g')) ≫
        eqToHom (F.toFunctor.map_comp f' g').symm := by
  rw [F.map₂_comp, F.map₂_whiskerLeft, F.map₂_whiskerRight]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- A **strict Gray-functor** between small oplax Gray-categories preserves vertical and horizontal
$3$-cell composition, $1$-cell whiskerings of $3$-cells, and binary oplax interchangers. -/
structure StrictGrayFunctor (C D : OplaxGrayCat.{u}) extends
    StrictSesquiFunctor C.toSesquiCat D.toSesquiCat where
  /-- Action on $3$-cells. -/
  map₃ : ∀ {a b : C} {f f' : a ⟶ b} {α α' : f ⟶ f'}, (α ⟶ α') → (map₂ α ⟶ map₂ α')
  /-- Preservation of vertical identity $3$-cells. -/
  map₃_id : ∀ {a b : C} {f f' : a ⟶ b} (α : f ⟶ f'), map₃ (𝟙 α) = 𝟙 (map₂ α)
  /-- Preservation of vertical $3$-cell composition. -/
  map₃_comp : ∀ {a b : C} {f f' : a ⟶ b} {α α' α'' : f ⟶ f'} (Γ : α ⟶ α') (Δ : α' ⟶ α''),
    map₃ (Γ ≫ Δ) = map₃ Γ ≫ map₃ Δ
  /-- Preservation of horizontal $3$-cell composition `·₃` modulo `map₂_comp`. -/
  map₃_hComp₃ : ∀ {a b : C} {f f' f'' : a ⟶ b} {α α' : f ⟶ f'} {β β' : f' ⟶ f''}
    (Γ : α ⟶ α') (Δ : β ⟶ β'),
    map₃ (Γ ·₃ Δ) =
      eqToHom (map₂_comp α β) ≫ (map₃ Γ ·₃ map₃ Δ) ≫ eqToHom (map₂_comp α' β').symm
  /-- Preservation of left $3$-whiskering `◁₃` modulo `map₂_whiskerLeft`. -/
  map₃_whiskerLeft₃ : ∀ {a b c : C} (f : a ⟶ b) {g g' : b ⟶ c} {γ γ' : g ⟶ g'} (Φ : γ ⟶ γ'),
    map₃ (f ◁₃ Φ) =
      eqToHom (map₂_whiskerLeft f γ) ≫
        (𝟙 (eqToHom (toFunctor.map_comp f g)) ·₃
          ((toFunctor.map f ◁₃ map₃ Φ) ·₃ 𝟙 (eqToHom (toFunctor.map_comp f g').symm))) ≫
        eqToHom (map₂_whiskerLeft f γ').symm
  /-- Preservation of right $3$-whiskering `▷₃` modulo `map₂_whiskerRight`. -/
  map₃_whiskerRight₃ : ∀ {a b c : C} {f f' : a ⟶ b} {α α' : f ⟶ f'} (Γ : α ⟶ α') (g : b ⟶ c),
    map₃ (Γ ▷₃ g) =
      eqToHom (map₂_whiskerRight α g) ≫
        (𝟙 (eqToHom (toFunctor.map_comp f g)) ·₃
          ((map₃ Γ ▷₃ toFunctor.map g) ·₃ 𝟙 (eqToHom (toFunctor.map_comp f' g).symm))) ≫
        eqToHom (map₂_whiskerRight α' g).symm
  /-- Preservation of binary oplax interchangers `OplaxGrayCategory.interchange`. -/
  map₃_interchange : ∀ {a b c : C} {f f' : a ⟶ b} {g g' : b ⟶ c} (α : f ⟶ f') (β : g ⟶ g'),
    map₃ (OplaxGrayCategory.interchange α β) =
      eqToHom (toStrictSesquiFunctor.map₂_interchange_src α β) ≫
        (𝟙 (eqToHom (toFunctor.map_comp f g)) ·₃
          (OplaxGrayCategory.interchange (map₂ α) (map₂ β) ·₃
            𝟙 (eqToHom (toFunctor.map_comp f' g').symm))) ≫
        eqToHom (toStrictSesquiFunctor.map₂_interchange_tgt α β).symm

lemma eqToHom_hComp₃_id_heq {C : Type u} [BoxCategory.{u, u, u} C]
    {a b : C} {u u' v v' : a ⟶ b} (hu : u' = u) (hv : v = v') {α' β' : u' ⟶ v'} {α β : u ⟶ v}
    (ha : α' = eqToHom hu ≫ α ≫ eqToHom hv) (hb : β' = eqToHom hu ≫ β ≫ eqToHom hv)
    (Γ : α ⟶ β) :
    HEq (eqToHom ha ≫ (𝟙 (eqToHom hu) ·₃ (Γ ·₃ 𝟙 (eqToHom hv))) ≫ eqToHom hb.symm) Γ := by
  cases hu; cases hv
  refine (eqToHom_comp_heq _ _ _).trans ?_
  rw [eqToHom_refl, eqToHom_refl, BoxCategory.hComp₃_id_right, BoxCategory.hComp₃_id_left]
  exact eqToHom_conj_comp_heq _ _ _ _ Γ

lemma hComp₃_eqToHom_of_heq {C : Type u} [BoxCategory.{u, u, u} C]
    {a b : C} {u u' v v' : a ⟶ b} {hu : u' = u} {hv : v = v'} {α' β' : u' ⟶ v'} {α β : u ⟶ v}
    (ha : α' = eqToHom hu ≫ α ≫ eqToHom hv) (hb : eqToHom hu ≫ β ≫ eqToHom hv = β')
    {Γ' : α' ⟶ β'} {Γ : α ⟶ β} (h : HEq Γ' Γ) :
    Γ' = eqToHom ha ≫ (𝟙 (eqToHom hu) ·₃ (Γ ·₃ 𝟙 (eqToHom hv))) ≫ eqToHom hb := by
  cases hu; cases hv
  have ha₀ : α' = α := by simpa using ha
  have hb₀ : β = β' := by simpa using hb
  cases ha₀; cases hb₀; cases h
  exact (eq_of_heq (eqToHom_hComp₃_id_heq rfl rfl ha hb.symm Γ)).symm

lemma heq_of_hComp₃_eqToHom {C : Type u} [BoxCategory.{u, u, u} C]
    {a b : C} {u u' v v' : a ⟶ b} {hu : u' = u} {hv : v = v'} {α' β' : u' ⟶ v'} {α β : u ⟶ v}
    {ha : α' = eqToHom hu ≫ α ≫ eqToHom hv} {hb : eqToHom hu ≫ β ≫ eqToHom hv = β'}
    {Γ' : α' ⟶ β'} {Γ : α ⟶ β}
    (h : Γ' = eqToHom ha ≫ (𝟙 (eqToHom hu) ·₃ (Γ ·₃ 𝟙 (eqToHom hv))) ≫ eqToHom hb) :
    HEq Γ' Γ := by
  rw [h]; exact eqToHom_hComp₃_id_heq hu hv ha hb.symm Γ

lemma strictGray_map₃_heq {C D : OplaxGrayCat.{u}} (F : StrictGrayFunctor C D)
    {a₁ b₁ a₂ b₂ : C} (ha : a₁ = a₂) (hb : b₁ = b₂)
    {f₁ g₁ : a₁ ⟶ b₁} {f₂ g₂ : a₂ ⟶ b₂} (hf : HEq f₁ f₂) (hg : HEq g₁ g₂)
    {α₁ β₁ : f₁ ⟶ g₁} {α₂ β₂ : f₂ ⟶ g₂} (hα : HEq α₁ α₂) (hβ : HEq β₁ β₂)
    {Γ₁ : α₁ ⟶ β₁} {Γ₂ : α₂ ⟶ β₂} (hΓ : HEq Γ₁ Γ₂) : HEq (F.map₃ Γ₁) (F.map₃ Γ₂) := by
  cases ha; cases hb; cases hf; cases hg; cases hα; cases hβ; cases hΓ; rfl

namespace StrictGrayFunctor

@[ext]
lemma ext {C D : OplaxGrayCat.{u}} {F G : StrictGrayFunctor C D}
    (h₂ : F.toStrictSesquiFunctor = G.toStrictSesquiFunctor)
    (h₃ : ∀ {a b : C} {f f' : a ⟶ b} {α α' : f ⟶ f'} (Γ : α ⟶ α'), HEq (F.map₃ Γ) (G.map₃ Γ)) :
    F = G := by
  rcases F with ⟨F₂, F₃, _, _, _, _, _, _⟩; rcases G with ⟨G₂, G₃, _, _, _, _, _, _⟩
  dsimp at h₂; subst h₂; congr! 1; funext a b f f' α α' Γ; exact eq_of_heq (h₃ Γ)

@[simp]
lemma map₃_eqToHom {C D : OplaxGrayCat.{u}} (F : StrictGrayFunctor C D)
    {a b : C} {f f' : a ⟶ b} {α α' : f ⟶ f'} (h : α = α') :
    F.map₃ (eqToHom h) = eqToHom (congrArg F.map₂ h) := by
  cases h; simp [F.map₃_id]

/-- Identity strict Gray-functor. -/
def id (C : OplaxGrayCat.{u}) : StrictGrayFunctor C C where
  toStrictSesquiFunctor := StrictSesquiFunctor.id C.toSesquiCat
  map₃ Γ := Γ; map₃_id _ := rfl; map₃_comp _ _ := rfl
  map₃_hComp₃ := @fun {_ _ _ _ _ _ _ _ _} _ _ => (eq_of_heq (eqToHom_comp_heq _ _ _)).symm
  map₃_whiskerLeft₃ := @fun {_ _ _} _ {_ _ _ _} _ => hComp₃_eqToHom_of_heq _ _ HEq.rfl
  map₃_whiskerRight₃ := @fun {_ _ _ _ _ _ _} _ _ => hComp₃_eqToHom_of_heq _ _ HEq.rfl
  map₃_interchange := @fun {_ _ _ _ _ _ _} _ _ => hComp₃_eqToHom_of_heq _ _ HEq.rfl

/-- Composition of strict Gray-functors. -/
def comp {C D E : OplaxGrayCat.{u}} (F : StrictGrayFunctor C D)
    (G : StrictGrayFunctor D E) : StrictGrayFunctor C E where
  toStrictSesquiFunctor := F.toStrictSesquiFunctor.comp G.toStrictSesquiFunctor
  map₃ Γ := G.map₃ (F.map₃ Γ)
  map₃_id α := by rw [F.map₃_id, G.map₃_id]; rfl
  map₃_comp Γ Δ := by rw [F.map₃_comp, G.map₃_comp]; rfl
  map₃_hComp₃ := @fun {_ _ _ _ _} α α' β β' Γ Δ => by
    rw [F.map₃_hComp₃, G.map₃_comp, G.map₃_comp, G.map₃_eqToHom, G.map₃_eqToHom, G.map₃_hComp₃]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]; rfl
  map₃_whiskerLeft₃ := @fun {_ _ _} f {g g'} {_ _} Φ => hComp₃_eqToHom_of_heq _ _ <|
    (strictGray_map₃_heq G rfl rfl (heq_of_eq (F.toFunctor.map_comp f g))
      (heq_of_eq (F.toFunctor.map_comp f g'))
      (by rw [F.toStrictSesquiFunctor.map₂_whiskerLeft]; exact eqToHom_comp_heq _ _ _)
      (by rw [F.toStrictSesquiFunctor.map₂_whiskerLeft]; exact eqToHom_comp_heq _ _ _)
      (heq_of_hComp₃_eqToHom (F.map₃_whiskerLeft₃ f Φ))).trans
      (heq_of_hComp₃_eqToHom (G.map₃_whiskerLeft₃ (F.toFunctor.map f) (F.map₃ Φ)))
  map₃_whiskerRight₃ := @fun {_ _ _} {f f'} {_ _} Γ g => hComp₃_eqToHom_of_heq _ _ <|
    (strictGray_map₃_heq G rfl rfl (heq_of_eq (F.toFunctor.map_comp f g))
      (heq_of_eq (F.toFunctor.map_comp f' g))
      (by rw [F.toStrictSesquiFunctor.map₂_whiskerRight]; exact eqToHom_comp_heq _ _ _)
      (by rw [F.toStrictSesquiFunctor.map₂_whiskerRight]; exact eqToHom_comp_heq _ _ _)
      (heq_of_hComp₃_eqToHom (F.map₃_whiskerRight₃ Γ g))).trans
      (heq_of_hComp₃_eqToHom (G.map₃_whiskerRight₃ (F.map₃ Γ) (F.toFunctor.map g)))
  map₃_interchange := @fun {_ _ _} {f f'} {g g'} α β => hComp₃_eqToHom_of_heq _ _ <|
    (strictGray_map₃_heq G rfl rfl (heq_of_eq (F.toFunctor.map_comp f g))
      (heq_of_eq (F.toFunctor.map_comp f' g'))
      (by rw [F.toStrictSesquiFunctor.map₂_interchange_src]; exact eqToHom_comp_heq _ _ _)
      (by rw [F.toStrictSesquiFunctor.map₂_interchange_tgt]; exact eqToHom_comp_heq _ _ _)
      (heq_of_hComp₃_eqToHom (F.map₃_interchange α β))).trans
      (heq_of_hComp₃_eqToHom (G.map₃_interchange (F.map₂ α) (F.map₂ β)))

end StrictGrayFunctor

/-- The category `CatGray` of small oplax Gray-categories and strict Gray-functors. -/
abbrev CatGray : Type (u + 1) := OplaxGrayCat.{u}

instance instCategoryOplaxGrayCat : Category.{u} CatGray.{u} where
  Hom := StrictGrayFunctor; id := StrictGrayFunctor.id; comp := StrictGrayFunctor.comp
  id_comp F := StrictGrayFunctor.ext
    (StrictSesquiFunctor.ext (Functor.id_comp F.toFunctor) (fun _ => HEq.rfl)) (fun _ => HEq.rfl)
  comp_id F := StrictGrayFunctor.ext
    (StrictSesquiFunctor.ext (Functor.comp_id F.toFunctor) (fun _ => HEq.rfl)) (fun _ => HEq.rfl)
  assoc F G H := StrictGrayFunctor.ext
    (StrictSesquiFunctor.ext (Functor.assoc F.toFunctor G.toFunctor H.toFunctor)
      (fun _ => HEq.rfl)) (fun _ => HEq.rfl)

@[simp]
lemma catGray_id_toSesqui (C : CatGray.{u}) :
    @Eq (C.toSesquiCat ⟶ C.toSesquiCat) (𝟙 C : C ⟶ C).toStrictSesquiFunctor (𝟙 C.toSesquiCat) :=
  rfl

@[simp]
lemma catGray_comp_toSesqui {C D E : CatGray.{u}} (F : C ⟶ D) (G : D ⟶ E) :
    @Eq (C.toSesquiCat ⟶ E.toSesquiCat) (F ≫ G).toStrictSesquiFunctor
      ((F.toStrictSesquiFunctor : C.toSesquiCat ⟶ D.toSesquiCat) ≫ G.toStrictSesquiFunctor) :=
  rfl

@[simp]
lemma catGray_id_map₃ (C : CatGray.{u}) {a b : C} {f f' : a ⟶ b} {α α' : f ⟶ f'} (Γ : α ⟶ α') :
    (𝟙 C : C ⟶ C).map₃ Γ = Γ := rfl

@[simp]
lemma catGray_comp_map₃ {C D E : CatGray.{u}} (F : C ⟶ D) (G : D ⟶ E)
    {a b : C} {f f' : a ⟶ b} {α α' : f ⟶ f'} (Γ : α ⟶ α') :
    (F ≫ G).map₃ Γ = G.map₃ (F.map₃ Γ) := rfl

end Papers.arxiv_2203_08783

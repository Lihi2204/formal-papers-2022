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

public import Papers.arxiv_2203_08783.OneComputads
public import Mathlib.Logic.Relation
public import PaperLib.CategoryTheory.HigherDimensional.GrayCategory.Sesquicategory

/-!
# Diagram Semantics: Sesquicomputads, Free Sesquicategories, and Adjunction

Formalizes the sesquicategory layer of Section 3 (*Diagram Semantics*) of Edward Morehouse's
*"$2$-Categories from a Gray Perspective"* (`arXiv:2203.08783`, CC BY 4.0) in Lean with standard
axioms (extending `OneComputads.lean`):

1. **Sesquicomputads (`CtdSes`)**: `SesquiComputad` with boundaries in `diag₁` satisfying
   globularity into `diag₀`, and boundary-preserving morphisms `SesquiComputadHom`.
2. **Bundled small sesquicategories (`CatSes`)**: `SesquiCat` and strict sesquifunctors
   `StrictSesquiFunctor`.
3. **Free sesquicategory and adjunction (`diagSes ⊣ forgetSes`)**: inductive ordered string
   diagram $2$-cell terms (`SesquiCellExpr`) quotiented by `Relation.EqvGen` of the sesquicategory
   axioms (`FreeSesqui`), universal property `liftSes` (`liftSes_spec`, `liftSes_unique`),
   adjunction `diagSesAdjunction`, and explicit `left_adj_lawSes` / `right_adj_lawSes`.

## Source correspondence

Formalizes the sesquicomputad and free sesquicategory constructions in
`content/parts/diagram_semantics.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_08783

open CategoryTheory
open scoped CategoryTheory.Sesquicategory

universe u

/-! ## Sesquicomputads and Sesquicategories (`CtdSes`, `CatSes`, `diagSes ⊣ forgetSes`) -/

/-- A **sesquicomputad** ($2$-computad) extends a $1$-computad with $2$-generators `Gen₂`
having $0$-boundaries `src₂, tgt₂ : Gen₂ → Gen₀` and parallel $1$-cell boundaries
`dom₂, cod₂` in the free $1$-category `diag₁.obj toOneComputad`. -/
@[ext]
structure SesquiComputad extends OneComputad.{u} where
  /-- The type of $2$-generators. -/
  Gen₂ : Type u
  /-- $0$-cell source of a $2$-generator. -/
  src₂ : Gen₂ → Gen₀
  /-- $0$-cell target of a $2$-generator. -/
  tgt₂ : Gen₂ → Gen₀
  /-- Domain $1$-cell (ordered dot diagram) of a $2$-generator. -/
  dom₂ : ∀ α : Gen₂, toOneComputad.freeObj (src₂ α) ⟶ toOneComputad.freeObj (tgt₂ α)
  /-- Codomain $1$-cell (ordered dot diagram) of a $2$-generator. -/
  cod₂ : ∀ α : Gen₂, toOneComputad.freeObj (src₂ α) ⟶ toOneComputad.freeObj (tgt₂ α)

namespace SesquiComputad

/-- Domain $1$-cell of `α` bundled as a $1$-cell of `diag₁.obj G.toOneComputad`. -/
def domCell₂ (G : SesquiComputad.{u}) (α : G.Gen₂) : Cell₁ (diag₁.obj G.toOneComputad) :=
  ⟨G.toOneComputad.freeObj (G.src₂ α), G.toOneComputad.freeObj (G.tgt₂ α), G.dom₂ α⟩

/-- Codomain $1$-cell of `α` bundled as a $1$-cell of `diag₁.obj G.toOneComputad`. -/
def codCell₂ (G : SesquiComputad.{u}) (α : G.Gen₂) : Cell₁ (diag₁.obj G.toOneComputad) :=
  ⟨G.toOneComputad.freeObj (G.src₂ α), G.toOneComputad.freeObj (G.tgt₂ α), G.cod₂ α⟩

/-- First globularity law into `diag₀`: `dom ∘ dom = dom ∘ cod` for $2$-generators. -/
theorem globularity₂_dom (G : SesquiComputad.{u}) :
    ((Cell₁.dom (C := ↑(diag₁.obj G.toOneComputad)) ∘ G.domCell₂ :
        G.Gen₂ → diag₀.obj G.Gen₀)) =
      Cell₁.dom (C := ↑(diag₁.obj G.toOneComputad)) ∘ G.codCell₂ := rfl

/-- Second globularity law into `diag₀`: `cod ∘ dom = cod ∘ cod` for $2$-generators. -/
theorem globularity₂_cod (G : SesquiComputad.{u}) :
    ((Cell₁.cod (C := ↑(diag₁.obj G.toOneComputad)) ∘ G.domCell₂ :
        G.Gen₂ → diag₀.obj G.Gen₀)) =
      Cell₁.cod (C := ↑(diag₁.obj G.toOneComputad)) ∘ G.codCell₂ := rfl

end SesquiComputad

/-- A morphism of sesquicomputads preserving $0$-, $1$-, and $2$-cell boundaries. -/
structure SesquiComputadHom (G H : SesquiComputad.{u}) extends
    OneComputadHom G.toOneComputad H.toOneComputad where
  /-- Map on $2$-generators. -/
  map₂ : G.Gen₂ → H.Gen₂
  /-- Preservation of $0$-cell source of a $2$-generator. -/
  map_src₂ : ∀ α : G.Gen₂, H.src₂ (map₂ α) = map₀ (G.src₂ α)
  /-- Preservation of $0$-cell target of a $2$-generator. -/
  map_tgt₂ : ∀ α : G.Gen₂, H.tgt₂ (map₂ α) = map₀ (G.tgt₂ α)
  /-- Preservation of $1$-cell domain of a $2$-generator. -/
  map_dom₂ : ∀ α : G.Gen₂,
    (diag₁.map toOneComputadHom).toFunctor.map (G.dom₂ α) =
      eqToHom (congrArg H.toOneComputad.freeObj (map_src₂ α).symm) ≫
        H.dom₂ (map₂ α) ≫
        eqToHom (congrArg H.toOneComputad.freeObj (map_tgt₂ α))
  /-- Preservation of $1$-cell codomain of a $2$-generator. -/
  map_cod₂ : ∀ α : G.Gen₂,
    (diag₁.map toOneComputadHom).toFunctor.map (G.cod₂ α) =
      eqToHom (congrArg H.toOneComputad.freeObj (map_src₂ α).symm) ≫
        H.cod₂ (map₂ α) ≫
        eqToHom (congrArg H.toOneComputad.freeObj (map_tgt₂ α))

@[ext]
lemma SesquiComputadHom.ext {G H : SesquiComputad.{u}} {φ ψ : SesquiComputadHom G H}
    (h₁ : φ.toOneComputadHom = ψ.toOneComputadHom) (h₂ : φ.map₂ = ψ.map₂) : φ = ψ := by
  rcases φ with ⟨φ₁, φ₂, _, _, _, _⟩
  rcases ψ with ⟨ψ₁, ψ₂, _, _, _, _⟩
  dsimp at h₁ h₂
  subst h₁ h₂
  rfl

namespace SesquiComputadHom

/-- Identity morphism on a sesquicomputad. -/
def id (G : SesquiComputad.{u}) : SesquiComputadHom G G where
  toOneComputadHom := OneComputadHom.id G.toOneComputad
  map₂ := fun α => α
  map_src₂ _ := rfl
  map_tgt₂ _ := rfl
  map_dom₂ α := by
    rw [diag₁_map_id_apply]
    change G.dom₂ α = 𝟙 (G.toOneComputad.freeObj (G.src₂ α)) ≫
      G.dom₂ α ≫ 𝟙 (G.toOneComputad.freeObj (G.tgt₂ α))
    simp
  map_cod₂ α := by
    rw [diag₁_map_id_apply]
    change G.cod₂ α = 𝟙 (G.toOneComputad.freeObj (G.src₂ α)) ≫
      G.cod₂ α ≫ 𝟙 (G.toOneComputad.freeObj (G.tgt₂ α))
    simp

/-- Composition of sesquicomputad morphisms. -/
def comp {G H K : SesquiComputad.{u}} (φ : SesquiComputadHom G H)
    (ψ : SesquiComputadHom H K) : SesquiComputadHom G K where
  toOneComputadHom := OneComputadHom.comp φ.toOneComputadHom ψ.toOneComputadHom
  map₂ := ψ.map₂ ∘ φ.map₂
  map_src₂ α := (ψ.map_src₂ (φ.map₂ α)).trans (congrArg ψ.map₀ (φ.map_src₂ α))
  map_tgt₂ α := (ψ.map_tgt₂ (φ.map₂ α)).trans (congrArg ψ.map₀ (φ.map_tgt₂ α))
  map_dom₂ α := by
    rw [diag₁_map_comp_apply, φ.map_dom₂]
    change (diag₁.map ψ.toOneComputadHom).toFunctor.map
        (eqToHom (congrArg H.toOneComputad.freeObj (φ.map_src₂ α).symm) ≫
          H.dom₂ (φ.map₂ α) ≫
          eqToHom (congrArg H.toOneComputad.freeObj (φ.map_tgt₂ α))) = _
    rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map, ψ.map_dom₂]
    change eqToHom (congrArg (fun x => K.toOneComputad.freeObj (ψ.map₀ x))
          (φ.map_src₂ α).symm) ≫
        (eqToHom (congrArg K.toOneComputad.freeObj (ψ.map_src₂ (φ.map₂ α)).symm) ≫
          K.dom₂ (ψ.map₂ (φ.map₂ α)) ≫
          eqToHom (congrArg K.toOneComputad.freeObj (ψ.map_tgt₂ (φ.map₂ α)))) ≫
        eqToHom (congrArg (fun x => K.toOneComputad.freeObj (ψ.map₀ x))
          (φ.map_tgt₂ α)) =
      eqToHom (congrArg K.toOneComputad.freeObj
          ((ψ.map_src₂ (φ.map₂ α)).trans (congrArg ψ.map₀ (φ.map_src₂ α))).symm) ≫
        K.dom₂ (ψ.map₂ (φ.map₂ α)) ≫
        eqToHom (congrArg K.toOneComputad.freeObj
          ((ψ.map_tgt₂ (φ.map₂ α)).trans (congrArg ψ.map₀ (φ.map_tgt₂ α))))
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  map_cod₂ α := by
    rw [diag₁_map_comp_apply, φ.map_cod₂]
    change (diag₁.map ψ.toOneComputadHom).toFunctor.map
        (eqToHom (congrArg H.toOneComputad.freeObj (φ.map_src₂ α).symm) ≫
          H.cod₂ (φ.map₂ α) ≫
          eqToHom (congrArg H.toOneComputad.freeObj (φ.map_tgt₂ α))) = _
    rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map, ψ.map_cod₂]
    change eqToHom (congrArg (fun x => K.toOneComputad.freeObj (ψ.map₀ x))
          (φ.map_src₂ α).symm) ≫
        (eqToHom (congrArg K.toOneComputad.freeObj (ψ.map_src₂ (φ.map₂ α)).symm) ≫
          K.cod₂ (ψ.map₂ (φ.map₂ α)) ≫
          eqToHom (congrArg K.toOneComputad.freeObj (ψ.map_tgt₂ (φ.map₂ α)))) ≫
        eqToHom (congrArg (fun x => K.toOneComputad.freeObj (ψ.map₀ x))
          (φ.map_tgt₂ α)) =
      eqToHom (congrArg K.toOneComputad.freeObj
          ((ψ.map_src₂ (φ.map₂ α)).trans (congrArg ψ.map₀ (φ.map_src₂ α))).symm) ≫
        K.cod₂ (ψ.map₂ (φ.map₂ α)) ≫
        eqToHom (congrArg K.toOneComputad.freeObj
          ((ψ.map_tgt₂ (φ.map₂ α)).trans (congrArg ψ.map₀ (φ.map_tgt₂ α))))
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

end SesquiComputadHom

/-- The category `CtdSes` of sesquicomputads. -/
abbrev CtdSes : Type (u + 1) := SesquiComputad.{u}

instance instCategorySesquiComputad : Category.{u} CtdSes.{u} where
  Hom := SesquiComputadHom
  id := SesquiComputadHom.id
  comp := SesquiComputadHom.comp
  id_comp _ := by ext <;> rfl
  comp_id _ := by ext <;> rfl
  assoc _ _ _ := by ext <;> rfl

/-- Bundled small sesquicategory `SesquiCat.{u}`. -/
structure SesquiCat : Type (u + 1) where
  /-- Underlying type of $0$-cells. -/
  obj : Type u
  /-- Bundled `Sesquicategory` structure. -/
  [inst : Sesquicategory.{u, u} obj]

instance : CoeSort SesquiCat.{u} (Type u) := ⟨SesquiCat.obj⟩
scoped[Papers.arxiv_2203_08783] attribute [instance] SesquiCat.inst
open scoped Papers.arxiv_2203_08783

/-- Construct a bundled `SesquiCat` from a type equipped with a `Sesquicategory` instance. -/
def SesquiCat.of (C : Type u) [Sesquicategory.{u, u} C] : SesquiCat.{u} := ⟨C⟩

/-- A **strict sesquifunctor** between small sesquicategories strictly preserves $0$-cells,
$1$-cells, $2$-cell vertical composition and identities, and left/right $2$-whiskering (modulo
`eqToHom` for `Functor.map_comp`). -/
structure StrictSesquiFunctor (C D : SesquiCat.{u}) where
  /-- Underlying $1$-functor on $0$-cells and $1$-cells. -/
  toFunctor : C ⥤ D
  /-- Action on $2$-cells. -/
  map₂ : ∀ {a b : C} {f f' : a ⟶ b}, (f ⟶ f') → (toFunctor.map f ⟶ toFunctor.map f')
  /-- Preservation of vertical identity $2$-cells. -/
  map₂_id : ∀ {a b : C} (f : a ⟶ b), map₂ (𝟙 f) = 𝟙 (toFunctor.map f)
  /-- Preservation of vertical $2$-cell composition. -/
  map₂_comp : ∀ {a b : C} {f f' f'' : a ⟶ b} (α : f ⟶ f') (β : f' ⟶ f''),
    map₂ (α ≫ β) = map₂ α ≫ map₂ β
  /-- Preservation of left $2$-whiskering modulo `toFunctor.map_comp`. -/
  map₂_whiskerLeft : ∀ {a b c : C} (f : a ⟶ b) {g g' : b ⟶ c} (β : g ⟶ g'),
    map₂ (f ◁₂ β) =
      eqToHom (toFunctor.map_comp f g) ≫
        (toFunctor.map f ◁₂ map₂ β) ≫
        eqToHom (toFunctor.map_comp f g').symm
  /-- Preservation of right $2$-whiskering modulo `toFunctor.map_comp`. -/
  map₂_whiskerRight : ∀ {a b c : C} {f f' : a ⟶ b} (α : f ⟶ f') (g : b ⟶ c),
    map₂ (α ▷₂ g) =
      eqToHom (toFunctor.map_comp f g) ≫
        (map₂ α ▷₂ toFunctor.map g) ≫
        eqToHom (toFunctor.map_comp f' g).symm

namespace StrictSesquiFunctor

@[ext]
lemma ext {C D : SesquiCat.{u}} {F G : StrictSesquiFunctor C D}
    (h₁ : F.toFunctor = G.toFunctor)
    (h₂ : ∀ {a b : C} {f f' : a ⟶ b} (α : f ⟶ f'), HEq (F.map₂ α) (G.map₂ α)) :
    F = G := by
  rcases F with ⟨F₁, F₂, _, _, _, _⟩
  rcases G with ⟨G₁, G₂, _, _, _, _⟩
  dsimp at h₁
  subst h₁
  congr! 1
  funext a b f f' α
  exact eq_of_heq (h₂ α)

@[simp]
lemma map₂_eqToHom {C D : SesquiCat.{u}} (F : StrictSesquiFunctor C D)
    {a b : C} {f f' : a ⟶ b} (h : f = f') :
    F.map₂ (eqToHom h) = eqToHom (congrArg F.toFunctor.map h) := by
  cases h
  simp [F.map₂_id]

/-- Identity strict sesquifunctor. -/
@[simps]
def id (C : SesquiCat.{u}) : StrictSesquiFunctor C C where
  toFunctor := 𝟭 C
  map₂ α := α
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  map₂_whiskerLeft := @fun {_ _ _} _ {_ _} _ => by simp
  map₂_whiskerRight := @fun {_ _ _ _ _} _ _ => by simp

/-- Composition of strict sesquifunctors. -/
@[simps]
def comp {C D E : SesquiCat.{u}} (F : StrictSesquiFunctor C D)
    (G : StrictSesquiFunctor D E) : StrictSesquiFunctor C E where
  toFunctor := F.toFunctor ⋙ G.toFunctor
  map₂ α := G.map₂ (F.map₂ α)
  map₂_id f := by simp [F.map₂_id, G.map₂_id]
  map₂_comp := @fun {_ _ _ _ _} α β => by simp [F.map₂_comp, G.map₂_comp]
  map₂_whiskerLeft := @fun {_ _ _} f {_ _} β => by
    rw [F.map₂_whiskerLeft]
    simp only [G.map₂_comp, G.map₂_eqToHom, G.map₂_whiskerLeft, Category.assoc,
      eqToHom_trans_assoc, eqToHom_trans]
    rfl
  map₂_whiskerRight := @fun {_ _ _ _ _} α g => by
    rw [F.map₂_whiskerRight]
    simp only [G.map₂_comp, G.map₂_eqToHom, G.map₂_whiskerRight, Category.assoc,
      eqToHom_trans_assoc, eqToHom_trans]
    rfl

end StrictSesquiFunctor

/-- The category `CatSes` of small sesquicategories and strict sesquifunctors. -/
abbrev CatSes : Type (u + 1) := SesquiCat.{u}

instance instCategorySesquiCat : Category.{u} CatSes.{u} where
  Hom := StrictSesquiFunctor
  id := StrictSesquiFunctor.id
  comp := StrictSesquiFunctor.comp
  id_comp F := by
    apply StrictSesquiFunctor.ext (Functor.id_comp F.toFunctor)
    intro _ _ _ _ _
    rfl
  comp_id F := by
    apply StrictSesquiFunctor.ext (Functor.comp_id F.toFunctor)
    intro _ _ _ _ _
    rfl
  assoc F G H := by
    apply StrictSesquiFunctor.ext (Functor.assoc F.toFunctor G.toFunctor H.toFunctor)
    intro _ _ _ _ _
    rfl

@[simp]
lemma ctdSes_id_map₂ (G : CtdSes.{u}) (c : G.Gen₂) :
    (𝟙 G : G ⟶ G).map₂ c = c := rfl

@[simp]
lemma ctdSes_comp_map₂ {G H K : CtdSes.{u}} (φ : G ⟶ H) (ψ : H ⟶ K) (c : G.Gen₂) :
    (φ ≫ ψ).map₂ c = ψ.map₂ (φ.map₂ c) := rfl

@[simp]
lemma catSes_id_toFunctor (C : CatSes.{u}) :
    (𝟙 C : C ⟶ C).toFunctor = 𝟭 C := rfl

@[simp]
lemma catSes_id_map₂ (C : CatSes.{u}) {a b : C} {f f' : a ⟶ b} (α : f ⟶ f') :
    (𝟙 C : C ⟶ C).map₂ α = α := rfl

@[simp]
lemma catSes_comp_toFunctor {C D E : CatSes.{u}} (F : C ⟶ D) (G : D ⟶ E) :
    (F ≫ G).toFunctor = F.toFunctor ⋙ G.toFunctor := rfl

@[simp]
lemma catSes_comp_map₂ {C D E : CatSes.{u}} (F : C ⟶ D) (G : D ⟶ E)
    {a b : C} {f f' : a ⟶ b} (α : f ⟶ f') :
    (F ≫ G).map₂ α = G.map₂ (F.map₂ α) := rfl

/-- Bundled $2$-cell `(dom₀, cod₀, dom₁, cod₁, cell)` in a sesquicategory. -/
@[ext]
structure Cell₂ (C : Type u) [Sesquicategory.{u, u} C] where
  /-- Domain $0$-cell. -/
  dom₀ : C
  /-- Codomain $0$-cell. -/
  cod₀ : C
  /-- Domain $1$-cell. -/
  dom₁ : dom₀ ⟶ cod₀
  /-- Codomain $1$-cell. -/
  cod₁ : dom₀ ⟶ cod₀
  /-- The $2$-cell `dom₁ ⟶ cod₁`. -/
  cell : dom₁ ⟶ cod₁

/-- Construct a `Cell₂` from a $2$-cell `α : f ⟶ f'`. -/
def Cell₂.ofCell {C : Type u} [Sesquicategory.{u, u} C] {a b : C} {f f' : a ⟶ b}
    (α : f ⟶ f') : Cell₂ C :=
  ⟨a, b, f, f', α⟩

/-- Carrier type of the free sesquicategory `FreeSesqui G` on a sesquicomputad `G`. -/
def FreeSesqui (G : SesquiComputad.{u}) : Type u := Paths G.Vertex

@[instance_reducible]
instance instCategoryFreeSesqui (G : SesquiComputad.{u}) : Category.{u} (FreeSesqui G) :=
  Paths.categoryPaths G.Vertex

/-- Inductive AST of ordered $2$-cell string-diagram terms generated by a sesquicomputad `G`. -/
inductive SesquiCellExpr (G : SesquiComputad.{u}) :
    ∀ {a b : FreeSesqui G}, (a ⟶ b) → (a ⟶ b) → Type u
  | gen (α : G.Gen₂) :
      SesquiCellExpr G (G.dom₂ α) (G.cod₂ α)
  | id {a b : FreeSesqui G} (f : a ⟶ b) :
      SesquiCellExpr G f f
  | comp {a b : FreeSesqui G} {f g h : a ⟶ b} :
      SesquiCellExpr G f g → SesquiCellExpr G g h → SesquiCellExpr G f h
  | whiskerLeft {a b c : FreeSesqui G} (f : a ⟶ b) {g g' : b ⟶ c} :
      SesquiCellExpr G g g' → SesquiCellExpr G (f ≫ g) (f ≫ g')
  | whiskerRight {a b c : FreeSesqui G} {f f' : a ⟶ b} :
      SesquiCellExpr G f f' → (g : b ⟶ c) → SesquiCellExpr G (f ≫ g) (f' ≫ g)
  | eqToHom {a b : FreeSesqui G} {f f' : a ⟶ b} (h : f = f') :
      SesquiCellExpr G f f'

/-- Generating relations on `SesquiCellExpr G` for the free sesquicategory on `G`. -/
inductive SesquiCellRel (G : SesquiComputad.{u}) :
    ∀ {a b : FreeSesqui G} {f f' : a ⟶ b},
      SesquiCellExpr G f f' → SesquiCellExpr G f f' → Prop
  | comp_congr_left {a b : FreeSesqui G} {f g h : a ⟶ b}
      {α α' : SesquiCellExpr G f g} (β : SesquiCellExpr G g h) :
      SesquiCellRel G α α' → SesquiCellRel G (.comp α β) (.comp α' β)
  | comp_congr_right {a b : FreeSesqui G} {f g h : a ⟶ b}
      (α : SesquiCellExpr G f g) {β β' : SesquiCellExpr G g h} :
      SesquiCellRel G β β' → SesquiCellRel G (.comp α β) (.comp α β')
  | whiskerLeft_congr {a b c : FreeSesqui G} (f : a ⟶ b) {g g' : b ⟶ c}
      {β β' : SesquiCellExpr G g g'} :
      SesquiCellRel G β β' →
        SesquiCellRel G (.whiskerLeft f β) (.whiskerLeft f β')
  | whiskerRight_congr {a b c : FreeSesqui G} {f f' : a ⟶ b}
      {α α' : SesquiCellExpr G f f'} (g : b ⟶ c) :
      SesquiCellRel G α α' →
        SesquiCellRel G (.whiskerRight α g) (.whiskerRight α' g)
  | eqToHom_rfl {a b : FreeSesqui G} (f : a ⟶ b) :
      SesquiCellRel G (.eqToHom (rfl : f = f)) (.id f)
  | id_comp {a b : FreeSesqui G} {f f' : a ⟶ b} (α : SesquiCellExpr G f f') :
      SesquiCellRel G (.comp (.id f) α) α
  | comp_id {a b : FreeSesqui G} {f f' : a ⟶ b} (α : SesquiCellExpr G f f') :
      SesquiCellRel G (.comp α (.id f')) α
  | comp_assoc {a b : FreeSesqui G} {f g h k : a ⟶ b}
      (α : SesquiCellExpr G f g) (β : SesquiCellExpr G g h)
      (γ : SesquiCellExpr G h k) :
      SesquiCellRel G (.comp (.comp α β) γ) (.comp α (.comp β γ))
  | whiskerLeft_id {a b c : FreeSesqui G} (f : a ⟶ b) (g : b ⟶ c) :
      SesquiCellRel G (.whiskerLeft f (.id g)) (.id (f ≫ g))
  | whiskerLeft_comp {a b c : FreeSesqui G} (f : a ⟶ b) {g g' g'' : b ⟶ c}
      (β : SesquiCellExpr G g g') (γ : SesquiCellExpr G g' g'') :
      SesquiCellRel G (.whiskerLeft f (.comp β γ))
        (.comp (.whiskerLeft f β) (.whiskerLeft f γ))
  | id_whiskerRight {a b c : FreeSesqui G} (f : a ⟶ b) (g : b ⟶ c) :
      SesquiCellRel G (.whiskerRight (.id f) g) (.id (f ≫ g))
  | comp_whiskerRight {a b c : FreeSesqui G} {f f' f'' : a ⟶ b}
      (α : SesquiCellExpr G f f') (β : SesquiCellExpr G f' f'') (g : b ⟶ c) :
      SesquiCellRel G (.whiskerRight (.comp α β) g)
        (.comp (.whiskerRight α g) (.whiskerRight β g))
  | id_whiskerLeft {a b : FreeSesqui G} {f f' : a ⟶ b}
      (α : SesquiCellExpr G f f') :
      SesquiCellRel G (.whiskerLeft (𝟙 a) α)
        (.comp (.eqToHom (Category.id_comp f))
          (.comp α (.eqToHom (Category.id_comp f').symm)))
  | whiskerRight_id {a b : FreeSesqui G} {f f' : a ⟶ b}
      (α : SesquiCellExpr G f f') :
      SesquiCellRel G (.whiskerRight α (𝟙 b))
        (.comp (.eqToHom (Category.comp_id f))
          (.comp α (.eqToHom (Category.comp_id f').symm)))
  | comp_whiskerLeft {a b c d : FreeSesqui G} (f : a ⟶ b) (g : b ⟶ c)
      {h h' : c ⟶ d} (γ : SesquiCellExpr G h h') :
      SesquiCellRel G (.whiskerLeft (f ≫ g) γ)
        (.comp (.eqToHom (Category.assoc f g h))
          (.comp (.whiskerLeft f (.whiskerLeft g γ))
            (.eqToHom (Category.assoc f g h').symm)))
  | whiskerRight_comp {a b c d : FreeSesqui G} {f f' : a ⟶ b}
      (α : SesquiCellExpr G f f') (g : b ⟶ c) (h : c ⟶ d) :
      SesquiCellRel G (.whiskerRight α (g ≫ h))
        (.comp (.eqToHom (Category.assoc f g h).symm)
          (.comp (.whiskerRight (.whiskerRight α g) h)
            (.eqToHom (Category.assoc f' g h))))
  | whisker_assoc {a b c d : FreeSesqui G} (f : a ⟶ b) {g g' : b ⟶ c}
      (β : SesquiCellExpr G g g') (h : c ⟶ d) :
      SesquiCellRel G (.whiskerRight (.whiskerLeft f β) h)
        (.comp (.eqToHom (Category.assoc f g h))
          (.comp (.whiskerLeft f (.whiskerRight β h))
            (.eqToHom (Category.assoc f g' h).symm)))

/-- Quotient $2$-cells of `FreeSesqui G` by `Relation.EqvGen (SesquiCellRel G)`. -/
def FreeSesquiHom (G : SesquiComputad.{u}) {a b : FreeSesqui G} (f f' : a ⟶ b) : Type u :=
  Quot (Relation.EqvGen (@SesquiCellRel G a b f f'))

lemma freeSesqui_comp_wd_left {G : SesquiComputad.{u}} {a b : FreeSesqui G}
    {f g h : a ⟶ b} {α₁ α₂ : SesquiCellExpr G f g} (β : SesquiCellExpr G g h)
    (hα : Relation.EqvGen (SesquiCellRel G) α₁ α₂) :
    Quot.mk (Relation.EqvGen (SesquiCellRel G)) (.comp α₁ β) =
      Quot.mk (Relation.EqvGen (SesquiCellRel G)) (.comp α₂ β) := by
  induction hα with
  | rel _ _ r => exact Quot.sound (.rel _ _ (.comp_congr_left β r))
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

lemma freeSesqui_comp_wd_right {G : SesquiComputad.{u}} {a b : FreeSesqui G}
    {f g h : a ⟶ b} (α : SesquiCellExpr G f g) {β₁ β₂ : SesquiCellExpr G g h}
    (hβ : Relation.EqvGen (SesquiCellRel G) β₁ β₂) :
    Quot.mk (Relation.EqvGen (SesquiCellRel G)) (.comp α β₁) =
      Quot.mk (Relation.EqvGen (SesquiCellRel G)) (.comp α β₂) := by
  induction hβ with
  | rel _ _ r => exact Quot.sound (.rel _ _ (.comp_congr_right α r))
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

lemma freeSesqui_wl_wd {G : SesquiComputad.{u}} {a b c : FreeSesqui G}
    (f : a ⟶ b) {g g' : b ⟶ c} {β₁ β₂ : SesquiCellExpr G g g'}
    (hβ : Relation.EqvGen (SesquiCellRel G) β₁ β₂) :
    Quot.mk (Relation.EqvGen (SesquiCellRel G)) (.whiskerLeft f β₁) =
      Quot.mk (Relation.EqvGen (SesquiCellRel G)) (.whiskerLeft f β₂) := by
  induction hβ with
  | rel _ _ r => exact Quot.sound (.rel _ _ (.whiskerLeft_congr f r))
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

lemma freeSesqui_wr_wd {G : SesquiComputad.{u}} {a b c : FreeSesqui G}
    {f f' : a ⟶ b} {α₁ α₂ : SesquiCellExpr G f f'} (g : b ⟶ c)
    (hα : Relation.EqvGen (SesquiCellRel G) α₁ α₂) :
    Quot.mk (Relation.EqvGen (SesquiCellRel G)) (.whiskerRight α₁ g) =
      Quot.mk (Relation.EqvGen (SesquiCellRel G)) (.whiskerRight α₂ g) := by
  induction hα with
  | rel _ _ r => exact Quot.sound (.rel _ _ (.whiskerRight_congr g r))
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

@[instance_reducible]
instance instCategoryFreeSesquiHom (G : SesquiComputad.{u}) (a b : FreeSesqui G) :
    Category.{u} (a ⟶ b) where
  Hom f f' := FreeSesquiHom G f f'
  id f := Quot.mk _ (.id f)
  comp := Quot.lift₂ (fun α β => Quot.mk _ (.comp α β))
    (fun α _ _ hβ => freeSesqui_comp_wd_right α hβ)
    (fun _ _ β hα => freeSesqui_comp_wd_left β hα)
  id_comp := by
    intro f f' α
    refine Quot.inductionOn α (fun e => ?_)
    exact Quot.sound (.rel _ _ (.id_comp e))
  comp_id := by
    intro f f' α
    refine Quot.inductionOn α (fun e => ?_)
    exact Quot.sound (.rel _ _ (.comp_id e))
  assoc := by
    intro f g h k α β γ
    refine Quot.inductionOn α (fun a' => Quot.inductionOn β (fun b' => Quot.inductionOn γ
      (fun c' => Quot.sound (.rel _ _ (.comp_assoc a' b' c')))))

lemma freeSesqui_eqToHom {G : SesquiComputad.{u}} {a b : FreeSesqui G}
    {f f' : a ⟶ b} (h : f = f') :
    Quot.mk (Relation.EqvGen (SesquiCellRel G)) (.eqToHom h) =
      (eqToHom h : (f ⟶ f')) := by
  cases h
  exact Quot.sound (.rel _ _ (.eqToHom_rfl f))

@[instance_reducible]
instance instSesquicategoryFreeSesqui (G : SesquiComputad.{u}) :
    Sesquicategory.{u, u} (FreeSesqui G) where
  homCategory := instCategoryFreeSesquiHom G
  whiskerLeft := @fun {_ _ _} f {_ _} β =>
    Quot.lift (fun b => Quot.mk _ (.whiskerLeft f b))
      (fun _ _ h => freeSesqui_wl_wd f h) β
  whiskerRight := @fun {_ _ _ _ _} α g =>
    Quot.lift (fun a => Quot.mk _ (.whiskerRight a g))
      (fun _ _ h => freeSesqui_wr_wd g h) α
  whiskerLeft_id f g := Quot.sound (.rel _ _ (.whiskerLeft_id f g))
  whiskerLeft_comp := @fun {_ _ _} f {_ _ _} β γ => by
    refine Quot.inductionOn β (fun b => Quot.inductionOn γ (fun c => ?_))
    exact Quot.sound (.rel _ _ (.whiskerLeft_comp f b c))
  id_whiskerRight f g := Quot.sound (.rel _ _ (.id_whiskerRight f g))
  comp_whiskerRight := @fun {_ _ _ _ _ _} α β g => by
    refine Quot.inductionOn α (fun a => Quot.inductionOn β (fun b => ?_))
    exact Quot.sound (.rel _ _ (.comp_whiskerRight a b g))
  id_whiskerLeft := @fun {_ _ _ _} α => by
    refine Quot.inductionOn α (fun a => ?_)
    refine (Quot.sound (.rel _ _ (.id_whiskerLeft a))).trans ?_
    rw [← freeSesqui_eqToHom, ← freeSesqui_eqToHom]
    rfl
  whiskerRight_id := @fun {_ _ _ _} α => by
    refine Quot.inductionOn α (fun a => ?_)
    refine (Quot.sound (.rel _ _ (.whiskerRight_id a))).trans ?_
    rw [← freeSesqui_eqToHom, ← freeSesqui_eqToHom]
    rfl
  comp_whiskerLeft := @fun {_ _ _ _} f g {_ _} γ => by
    refine Quot.inductionOn γ (fun c => ?_)
    refine (Quot.sound (.rel _ _ (.comp_whiskerLeft f g c))).trans ?_
    rw [← freeSesqui_eqToHom, ← freeSesqui_eqToHom]
    rfl
  whiskerRight_comp := @fun {_ _ _ _ _ _} α g h => by
    refine Quot.inductionOn α (fun a => ?_)
    refine (Quot.sound (.rel _ _ (.whiskerRight_comp a g h))).trans ?_
    rw [← freeSesqui_eqToHom, ← freeSesqui_eqToHom]
    rfl
  whisker_assoc := @fun {_ _ _ _} f {_ _} β h => by
    refine Quot.inductionOn β (fun b => ?_)
    refine (Quot.sound (.rel _ _ (.whisker_assoc f b h))).trans ?_
    rw [← freeSesqui_eqToHom, ← freeSesqui_eqToHom]
    rfl

/-- View a $0$-generator of `G` as a $0$-cell of `FreeSesqui G`. -/
abbrev SesquiComputad.freeObj (G : SesquiComputad.{u}) (x : G.Gen₀) : FreeSesqui G :=
  G.vert x

/-- View a $1$-cell of `diag₁.obj G.toOneComputad` as a $1$-cell of `FreeSesqui G`. -/
abbrev SesquiComputad.freeHom {G : SesquiComputad.{u}} {a b : G.Gen₀}
    (p : G.toOneComputad.freeObj a ⟶ G.toOneComputad.freeObj b) :
    G.freeObj a ⟶ G.freeObj b :=
  p

/-- The singleton $2$-cell generator in `FreeSesqui G` corresponding to `α : G.Gen₂`. -/
def freeSesquiGen {G : SesquiComputad.{u}} (α : G.Gen₂) :
    G.freeHom (G.dom₂ α) ⟶ G.freeHom (G.cod₂ α) :=
  Quot.mk _ (.gen α)

end Papers.arxiv_2203_08783

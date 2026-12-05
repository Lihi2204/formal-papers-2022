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

public import Mathlib.CategoryTheory.PathCategory.Basic
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Low-Dimensional Computads: 0-Computads and 1-Computads

Formalizes the $0$-dimensional and $1$-dimensional diagram semantics from Section 3 of Edward
Morehouse's *"$2$-Categories from a Gray Perspective"* (`arXiv:2203.08783`, CC BY 4.0) in Lean
with standard axioms:

- `ZeroComputad`, `Ctd₀`, `Cat₀`, `diag₀`, `forget₀`, `diagZeroAdjunction` (with
  `right_adj_law₀`, `left_adj_law₀`): $0$-computads and discrete $0$-categories.
- `OneComputad`, `Ctd₁`, `Cat₁`, `diag₁`, `forget₁`, `diagOneAdjunction`: $1$-computads,
  dot-diagram free $1$-categories via `Paths`, and explicit unit/counit triangle laws.

## Source correspondence

Formalizes the $0$- and $1$-computad definitions and adjunctions in
`content/parts/diagram_semantics.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_08783

open CategoryTheory

universe u

/-! ## 0-Computads and 0-Categories (`Ctd₀`, `Cat₀`, `diag₀ ⊣ forget₀`) -/

/-- A **$0$-computad** consists of a type of $0$-generators `Gen₀`. -/
@[ext]
structure ZeroComputad : Type (u + 1) where
  /-- The type of $0$-generators. -/
  Gen₀ : Type u

/-- The category `Ctd₀` of $0$-computads and functions on $0$-generators. -/
abbrev Ctd₀ : Type (u + 1) := Type u

/-- The category `Cat₀` of small $0$-categories (discrete sets of $0$-cells). -/
abbrev Cat₀ : Type (u + 1) := Type u

/-- Free $0$-category functor `diag₀ : Ctd₀ ⥤ Cat₀`. -/
def diag₀ : Ctd₀.{u} ⥤ Cat₀.{u} := 𝟭 (Type u)

/-- Forgetful functor `forget₀ : Cat₀ ⥤ Ctd₀`. -/
def forget₀ : Cat₀.{u} ⥤ Ctd₀.{u} := 𝟭 (Type u)

/-- Unit `cone₀` of `diag₀ ⊣ forget₀`, sending each $0$-generator to itself. -/
def cone₀ : 𝟭 Ctd₀.{u} ⟶ diag₀.{u} ⋙ forget₀.{u} := 𝟙 (𝟭 (Type u))

/-- Counit `eval₀` of `diag₀ ⊣ forget₀`, evaluating a $0$-cell diagram to itself. -/
def eval₀ : forget₀.{u} ⋙ diag₀.{u} ⟶ 𝟭 Cat₀.{u} := 𝟙 (𝟭 (Type u))

/-- The free/forgetful adjunction `diag₀ ⊣ forget₀` on $0$-computads and $0$-categories. -/
def diagZeroAdjunction : diag₀.{u} ⊣ forget₀.{u} :=
  Adjunction.id

/-- Right adjunction law for `diag₀ ⊣ forget₀`. -/
theorem right_adj_law₀ (C : Cat₀.{u}) (x : forget₀.obj C) :
    (forget₀.map (eval₀.app C)) (cone₀.app (forget₀.obj C) x) = x := rfl

/-- Left adjunction law for `diag₀ ⊣ forget₀`. -/
theorem left_adj_law₀ (G : Ctd₀.{u}) (x : diag₀.obj G) :
    (eval₀.app (diag₀.obj G)) (diag₀.map (cone₀.app G) x) = x := rfl

/-! ## 1-Computads and 1-Categories (`Ctd₁`, `Cat₁`, `diag₁ ⊣ forget₁`) -/

/-- A **$1$-computad** (directed multigraph / quiver) consists of $0$-generators `Gen₀`,
$1$-generators `Gen₁`, and boundary maps `dom₁, cod₁ : Gen₁ → Gen₀`. -/
@[ext]
structure OneComputad extends ZeroComputad.{u} where
  /-- The type of $1$-generators. -/
  Gen₁ : Type u
  /-- Domain $0$-generator of a $1$-generator. -/
  dom₁ : Gen₁ → Gen₀
  /-- Codomain $0$-generator of a $1$-generator. -/
  cod₁ : Gen₁ → Gen₀

namespace OneComputad

/-- Vertex wrapper for a $1$-computad carrying its canonical quiver `toQuiver`. -/
def Vertex (G : OneComputad.{u}) : Type u := G.Gen₀

/-- View a $0$-generator of `G` as a vertex of `G.Vertex`. -/
def vert (G : OneComputad.{u}) (x : G.Gen₀) : G.Vertex := x

/-- Underlying `Quiver` on `G.Vertex` whose arrows `A ⟶ B` are $1$-generators with `dom₁ f = A`
and `cod₁ f = B`. -/
@[instance_reducible]
instance toQuiver (G : OneComputad.{u}) : Quiver.{u} G.Vertex where
  Hom A B := { f : G.Gen₁ // G.vert (G.dom₁ f) = A ∧ G.vert (G.cod₁ f) = B }

end OneComputad

/-- A morphism of $1$-computads preserving `dom₁` and `cod₁`. -/
@[ext]
structure OneComputadHom (G H : OneComputad.{u}) where
  /-- Map on $0$-generators. -/
  map₀ : G.Gen₀ → H.Gen₀
  /-- Map on $1$-generators. -/
  map₁ : G.Gen₁ → H.Gen₁
  /-- Preservation of $1$-generator domains. -/
  map_dom₁ : ∀ f : G.Gen₁, H.dom₁ (map₁ f) = map₀ (G.dom₁ f)
  /-- Preservation of $1$-generator codomains. -/
  map_cod₁ : ∀ f : G.Gen₁, H.cod₁ (map₁ f) = map₀ (G.cod₁ f)

namespace OneComputadHom

/-- Identity morphism on a $1$-computad. -/
@[simps]
def id (G : OneComputad.{u}) : OneComputadHom G G where
  map₀ := _root_.id
  map₁ := _root_.id
  map_dom₁ _ := rfl
  map_cod₁ _ := rfl

/-- Composition of $1$-computad morphisms. -/
@[simps]
def comp {G H K : OneComputad.{u}} (φ : OneComputadHom G H) (ψ : OneComputadHom H K) :
    OneComputadHom G K where
  map₀ := ψ.map₀ ∘ φ.map₀
  map₁ := ψ.map₁ ∘ φ.map₁
  map_dom₁ f := by dsimp; rw [ψ.map_dom₁, φ.map_dom₁]
  map_cod₁ f := by dsimp; rw [ψ.map_cod₁, φ.map_cod₁]

/-- Underlying prefunctor `G.Vertex ⥤q H.Vertex` induced by a $1$-computad morphism. -/
def toPrefunctor {G H : OneComputad.{u}} (φ : OneComputadHom G H) :
    G.Vertex ⥤q H.Vertex where
  obj := φ.map₀
  map {_ _} e :=
    ⟨φ.map₁ e.1, (congrArg H.vert (φ.map_dom₁ e.1)).trans (congrArg φ.map₀ e.2.1),
      (congrArg H.vert (φ.map_cod₁ e.1)).trans (congrArg φ.map₀ e.2.2)⟩

end OneComputadHom

/-- The category `Ctd₁` of $1$-computads. -/
abbrev Ctd₁ : Type (u + 1) := OneComputad.{u}

instance instCategoryOneComputad : Category.{u} Ctd₁.{u} where
  Hom := OneComputadHom
  id := OneComputadHom.id
  comp := OneComputadHom.comp
  id_comp φ := by ext <;> rfl
  comp_id φ := by ext <;> rfl
  assoc φ ψ χ := by ext <;> rfl

/-- The category `Cat₁` of small $1$-categories. -/
abbrev Cat₁ : Type (u + 1) := Cat.{u, u}

/-- Bundled $1$-cell `(dom, cod, hom)` in a small category or quiver, used as the $1$-generators
of `forget₁ C`. -/
@[ext]
structure Cell₁ (C : Type u) [Quiver.{u} C] where
  /-- Domain $0$-cell. -/
  dom : C
  /-- Codomain $0$-cell. -/
  cod : C
  /-- The $1$-cell `dom ⟶ cod`. -/
  hom : dom ⟶ cod

/-- Build a `Cell₁` from an arrow `f : A ⟶ B`. -/
def Cell₁.ofHom {C : Type u} [Quiver.{u} C] {A B : C} (f : A ⟶ B) : Cell₁ C :=
  ⟨A, B, f⟩

/-- Object mapping of `diag₁`, placing `Paths G.Vertex` into `Cat₁`. -/
abbrev diag₁Obj (G : OneComputad.{u}) : Cat₁.{u} :=
  Cat.of (Paths G.Vertex)

/-- Functorial action of `diag₁` on a $1$-computad morphism via `Paths.lift`. -/
def diag₁Map {G H : OneComputad.{u}} (φ : OneComputadHom G H) :
    diag₁Obj G ⟶ diag₁Obj H :=
  Functor.toCatHom (Paths.lift (φ.toPrefunctor ⋙q Paths.of H.Vertex))

/-- The **free $1$-category** functor `diag₁ : Ctd₁ ⥤ Cat₁`, mapping a $1$-computad `G` to
`Cat.of (Paths G.Vertex)`. -/
@[implicit_reducible]
def diag₁ : Ctd₁.{u} ⥤ Cat₁.{u} where
  obj := diag₁Obj
  map := diag₁Map
  map_id G := by
    ext1
    refine Paths.ext_functor (V := G.Vertex) (C := Paths G.Vertex) rfl fun a b e => ?_
    change (Paths.lift ((OneComputadHom.id G).toPrefunctor ⋙q Paths.of G.Vertex)).map e.toPath =
      eqToHom rfl ≫ (𝟭 (Paths G.Vertex)).map e.toPath ≫ eqToHom rfl
    rw [Paths.lift_toPath]
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  map_comp {G H K} φ ψ := by
    ext1
    refine Paths.ext_functor (V := G.Vertex) (C := Paths K.Vertex) rfl fun a b e => ?_
    change (Paths.lift ((OneComputadHom.comp φ ψ).toPrefunctor ⋙q
        Paths.of K.Vertex)).map e.toPath =
      eqToHom rfl ≫ (Paths.lift (φ.toPrefunctor ⋙q Paths.of H.Vertex) ⋙
        Paths.lift (ψ.toPrefunctor ⋙q Paths.of K.Vertex)).map e.toPath ≫ eqToHom rfl
    dsimp only [Functor.comp]
    rw [Paths.lift_toPath, Paths.lift_toPath]
    simp only [Prefunctor.comp_map, Paths.of_map, eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl

/-- View a $0$-generator of `G` as an object of `diag₁.obj G`. -/
abbrev OneComputad.freeObj (G : OneComputad.{u}) (x : G.Gen₀) : diag₁.obj G := G.vert x

/-- Singleton path in `diag₁.obj G` associated to a $1$-generator `f : G.Gen₁`. -/
def OneComputad.genPath (G : OneComputad.{u}) (f : G.Gen₁) :
    G.freeObj (G.dom₁ f) ⟶ G.freeObj (G.cod₁ f) :=
  @Quiver.Hom.toPath G.Vertex G.toQuiver (G.vert (G.dom₁ f)) (G.vert (G.cod₁ f)) ⟨f, rfl, rfl⟩

/-- Object mapping of `forget₁ : Cat₁ ⥤ Ctd₁`. -/
abbrev forget₁Obj (C : Cat₁.{u}) : Ctd₁.{u} :=
  { Gen₀ := C
    Gen₁ := Cell₁ C
    dom₁ := Cell₁.dom
    cod₁ := Cell₁.cod }

/-- The **forgetful functor** `forget₁ : Cat₁ ⥤ Ctd₁`, turning $1$-cells of a category into
$1$-generators. -/
@[implicit_reducible]
def forget₁ : Cat₁.{u} ⥤ Ctd₁.{u} where
  obj := forget₁Obj
  map F :=
    { map₀ := F.toFunctor.obj
      map₁ := fun c => ⟨F.toFunctor.obj c.dom, F.toFunctor.obj c.cod, F.toFunctor.map c.hom⟩
      map_dom₁ := fun _ => rfl
      map_cod₁ := fun _ => rfl }
  map_id C := by
    apply OneComputadHom.ext
    · rfl
    · funext x; cases x; rfl
  map_comp {C D E} F G := by
    apply OneComputadHom.ext
    · rfl
    · funext x; cases x; rfl

private lemma toPath_heq {V : Type u} [Quiver V] {a₁ a₂ b₁ b₂ : V}
    (ha : a₁ = a₂) (hb : b₁ = b₂) {e₁ : a₁ ⟶ b₁} {e₂ : a₂ ⟶ b₂} (he : HEq e₁ e₂) :
    HEq (Quiver.Hom.toPath e₁) (Quiver.Hom.toPath e₂) := by
  cases ha; cases hb; cases he; rfl

/-- Heterogeneous cancellation of `eqToHom` conjugation around a morphism. -/
lemma eqToHom_comp_heq {C : Type u} [Category.{u} C] {a b a' b' : C}
    (ha : a' = a) (hb : b = b') (f : a ⟶ b) :
    HEq (eqToHom ha ≫ f ≫ eqToHom hb) f := by
  cases ha; cases hb; simp

private lemma toQuiver_hom_heq {G : OneComputad.{u}} {a₁ a₂ b₁ b₂ : G.Vertex}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (f : G.Gen₁)
    (h₁ : G.vert (G.dom₁ f) = a₁ ∧ G.vert (G.cod₁ f) = b₁)
    (h₂ : G.vert (G.dom₁ f) = a₂ ∧ G.vert (G.cod₁ f) = b₂) :
    HEq (⟨f, h₁⟩ : a₁ ⟶ b₁) (⟨f, h₂⟩ : a₂ ⟶ b₂) := by
  cases ha; cases hb; rfl

/-- Heterogeneous cancellation of two nested `eqToHom` conjugations around a morphism. -/
lemma eqToHom_conj_comp_heq {C : Type u} [Category.{u} C]
    {a₁ a₂ a₃ b₁ b₂ b₃ : C} (p₁ : a₁ = a₂) (p₂ : a₂ = a₃) (q₁ : b₃ = b₂) (q₂ : b₂ = b₁)
    (f : a₃ ⟶ b₃) :
    HEq (eqToHom p₁ ≫ (eqToHom p₂ ≫ f ≫ eqToHom q₁) ≫ eqToHom q₂) f := by
  cases p₁; cases p₂; cases q₁; cases q₂; simp

/-- Unit `cone₁` of `diag₁ ⊣ forget₁`, sending each $1$-generator to its singleton path. -/
def cone₁ : 𝟭 Ctd₁.{u} ⟶ diag₁.{u} ⋙ forget₁.{u} where
  app G :=
    { map₀ := _root_.id
      map₁ := fun f => Cell₁.ofHom (G.genPath f)
      map_dom₁ := fun _ => rfl
      map_cod₁ := fun _ => rfl }
  naturality {G H} φ := by
    apply OneComputadHom.ext
    · rfl
    · funext f
      refine Cell₁.ext (φ.map_dom₁ f) (φ.map_cod₁ f) ?_
      dsimp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map,
        CategoryStruct.comp, OneComputadHom.comp_map₁, Function.comp_apply,
        forget₁, diag₁, diag₁Map, OneComputad.genPath, Cell₁.ofHom,
        Cat.Hom.toFunctor]
      change @Quiver.Hom.toPath H.Vertex H.toQuiver (H.vert (H.dom₁ (φ.map₁ f)))
          (H.vert (H.cod₁ (φ.map₁ f))) ⟨φ.map₁ f, rfl, rfl⟩ ≍
        (Paths.lift (φ.toPrefunctor ⋙q Paths.of H.Vertex)).map
          (@Quiver.Hom.toPath G.Vertex G.toQuiver (G.vert (G.dom₁ f)) (G.vert (G.cod₁ f))
            ⟨f, rfl, rfl⟩)
      rw [Paths.lift_toPath]
      dsimp only [Prefunctor.comp, Paths.of, OneComputadHom.toPrefunctor]
      exact toPath_heq (congrArg H.vert (φ.map_dom₁ f)) (congrArg H.vert (φ.map_cod₁ f))
        (toQuiver_hom_heq (congrArg H.vert (φ.map_dom₁ f)) (congrArg H.vert (φ.map_cod₁ f))
          (φ.map₁ f) _ _)

/-- Prefunctor `G.Vertex ⥤q C` extracted from `φ : G ⟶ forget₁.obj C`. -/
def oneComputadHomToPrefunctor {G : Ctd₁.{u}} {C : Cat₁.{u}} (φ : G ⟶ forget₁.obj C) :
    G.Vertex ⥤q C where
  obj := φ.map₀
  map {_ _} e :=
    eqToHom ((φ.map_dom₁ e.1).trans (congrArg φ.map₀ e.2.1)).symm ≫
      (φ.map₁ e.1).hom ≫
      eqToHom ((φ.map_cod₁ e.1).trans (congrArg φ.map₀ e.2.2))

/-- Universal lifting functor `lift₁` out of `diag₁.obj G` induced by `φ : G ⟶ forget₁.obj C`. -/
def lift₁ {G : Ctd₁.{u}} {C : Cat₁.{u}} (φ : G ⟶ forget₁.obj C) :
    diag₁.obj G ⟶ C :=
  Functor.toCatHom (Paths.lift (oneComputadHomToPrefunctor φ))

/-- Computation of `lift₁` on a singleton generator `e : G.Gen₁`. -/
@[simp]
lemma lift₁_gen {G : Ctd₁.{u}} {C : Cat₁.{u}} (φ : G ⟶ forget₁.obj C) (e : G.Gen₁) :
    (lift₁ φ).toFunctor.map (G.genPath e) =
      @eqToHom C _ _ _ (φ.map_dom₁ e).symm ≫ (φ.map₁ e).hom ≫ @eqToHom C _ _ _ (φ.map_cod₁ e) :=
  Paths.lift_toPath (oneComputadHomToPrefunctor φ) ⟨e, rfl, rfl⟩

/-- `lift₁ φ` restricts along `cone₁.app G` back to `φ`. -/
theorem lift₁_spec {G : Ctd₁.{u}} {C : Cat₁.{u}} (φ : G ⟶ forget₁.obj C) :
    cone₁.app G ≫ forget₁.map (lift₁ φ) = φ := by
  apply OneComputadHom.ext
  · rfl
  · funext x
    refine Cell₁.ext (φ.map_dom₁ x).symm (φ.map_cod₁ x).symm ?_
    change (lift₁ φ).toFunctor.map (G.genPath x) ≍ (φ.map₁ x).hom
    rw [lift₁_gen]
    exact @eqToHom_comp_heq C _ _ _ _ _ (φ.map_dom₁ x).symm (φ.map_cod₁ x) (φ.map₁ x).hom

/-- Uniqueness of the lift `lift₁ φ` out of `diag₁.obj G`, derived from `Paths.ext_functor`. -/
theorem lift₁_unique {G : Ctd₁.{u}} {C : Cat₁.{u}} (φ : G ⟶ forget₁.obj C)
    (Φ : diag₁.obj G ⟶ C) (hΦ : cone₁.app G ≫ forget₁.map Φ = φ) :
    Φ = lift₁ φ := by
  have hobj : Φ.toFunctor.obj = (lift₁ φ).toFunctor.obj := by
    funext x
    exact congrArg (fun k : G ⟶ forget₁.obj C => k.map₀ x) hΦ
  apply diag₁Map_ext_aux hobj
  intro a b ⟨e, ha, hb⟩
  cases ha
  cases hb
  have h1 : (cone₁.app G ≫ forget₁.map Φ).map₁ e = φ.map₁ e :=
    congrArg (fun k : G ⟶ forget₁.obj C => k.map₁ e) hΦ
  have hhom := (Cell₁.ext_iff.mp h1).2.2
  change Φ.toFunctor.map (G.genPath e) ≍ (φ.map₁ e).hom at hhom
  change Φ.toFunctor.map (G.genPath e) =
    @eqToHom C _ _ _ (congrFun hobj (G.vert (G.dom₁ e))) ≫
      (lift₁ φ).toFunctor.map (G.genPath e) ≫
      @eqToHom C _ _ _ (congrFun hobj.symm (G.vert (G.cod₁ e)))
  rw [lift₁_gen]
  have hr := @eqToHom_conj_comp_heq C _ _ _ _ _ _ _
    (congrFun hobj (G.vert (G.dom₁ e))) (φ.map_dom₁ e).symm
    (φ.map_cod₁ e) (congrFun hobj.symm (G.vert (G.cod₁ e))) (φ.map₁ e).hom
  exact eq_of_heq (hhom.trans hr.symm)
where
  diag₁Map_ext_aux {G : Ctd₁.{u}} {C : Cat₁.{u}} {F K : diag₁.obj G ⟶ C}
      (hobj : F.toFunctor.obj = K.toFunctor.obj)
      (hmap : ∀ (a b : G.Vertex) (e : a ⟶ b),
        (F.toFunctor : Paths G.Vertex ⥤ C).map e.toPath =
          eqToHom (congrFun hobj a) ≫
            (K.toFunctor : Paths G.Vertex ⥤ C).map e.toPath ≫
            eqToHom (congrFun hobj.symm b)) :
      F = K := by
    ext1
    exact Paths.ext_functor (V := G.Vertex) (C := C) hobj hmap

/-- Counit `eval₁` of `diag₁ ⊣ forget₁`, evaluating a path of $1$-cells to its composite. -/
def eval₁ : forget₁.{u} ⋙ diag₁.{u} ⟶ 𝟭 Cat₁.{u} where
  app C := lift₁ (𝟙 (forget₁.obj C))
  naturality {C D} F := by
    have h1 := lift₁_unique (φ := forget₁.map F)
      (Φ := (forget₁ ⋙ diag₁).map F ≫ lift₁ (𝟙 (forget₁.obj D))) (by
        dsimp
        rw [forget₁.map_comp, ← Category.assoc]
        have hn := cone₁.naturality (forget₁.map F)
        dsimp at hn
        rw [← hn, Category.assoc, lift₁_spec, Category.comp_id])
    have h2 := lift₁_unique (φ := forget₁.map F)
      (Φ := lift₁ (𝟙 (forget₁.obj C)) ≫ (𝟭 Cat₁).map F) (by
        dsimp
        rw [forget₁.map_comp, ← Category.assoc, lift₁_spec]
        rfl)
    exact h1.trans h2.symm

/-- The adjunction `diag₁ ⊣ forget₁` between $1$-computads and small $1$-categories. -/
def diagOneAdjunction : diag₁.{u} ⊣ forget₁.{u} where
  unit := cone₁
  counit := eval₁
  left_triangle_components G := by
    have h1 := lift₁_unique (φ := cone₁.app G)
      (Φ := diag₁.map (cone₁.app G) ≫ eval₁.app (diag₁.obj G)) (by
        dsimp only [eval₁, Functor.id_obj, Functor.comp_obj]
        rw [forget₁.map_comp, ← Category.assoc]
        have hn := cone₁.naturality (cone₁.app G)
        dsimp at hn
        rw [← hn, Category.assoc, lift₁_spec, Category.comp_id])
    have h2 := lift₁_unique (φ := cone₁.app G) (Φ := 𝟙 (diag₁.obj G)) (by
      dsimp only [Functor.id_obj]
      rw [forget₁.map_id]
      exact Category.comp_id _)
    exact h1.trans h2.symm
  right_triangle_components C := lift₁_spec (𝟙 (forget₁.obj C))

/-- Right adjunction law for `diag₁ ⊣ forget₁` on a $1$-cell `f : A ⟶ B` of `C`. -/
theorem right_adj_law₁ (C : Cat₁.{u}) {A B : C} (f : A ⟶ B) :
    (forget₁.map (eval₁.app C)).map₁ ((cone₁.app (forget₁.obj C)).map₁ (Cell₁.ofHom f)) =
      Cell₁.ofHom f := by
  have h := congrArg (fun k : forget₁.obj C ⟶ forget₁.obj C => k.map₁ (Cell₁.ofHom f))
    (diagOneAdjunction.right_triangle_components C)
  simpa [diagOneAdjunction, CategoryStruct.comp, OneComputadHom.comp_map₁,
    CategoryStruct.id, OneComputadHom.id_map₁] using h

/-- Compare two functors out of `Paths V` on arbitrary paths from equality on generators. -/
lemma paths_map_eq_rfl {V : Type u} [Quiver.{u, u} V]
    {C : Type u} [Category.{u} C] (F G : Paths V ⥤ C)
    (hobj : F.obj = G.obj)
    (hstep : ∀ {x y : V} (e : x ⟶ y),
      F.map (X := (x : Paths V)) (Y := (y : Paths V)) e.toPath =
        eqToHom (congrFun hobj x) ≫
          G.map (X := (x : Paths V)) (Y := (y : Paths V)) e.toPath ≫
          eqToHom (congrFun hobj y).symm)
    {x y : V} (q : @Quiver.Path V _ x y) :
    F.map (X := (x : Paths V)) (Y := (y : Paths V)) q =
      eqToHom (congrFun hobj x) ≫
        G.map (X := (x : Paths V)) (Y := (y : Paths V)) q ≫
        eqToHom (congrFun hobj y).symm := by
  induction q with
  | nil =>
    have hFid : F.map (X := (x : Paths V)) (Y := (x : Paths V)) Quiver.Path.nil =
        𝟙 (F.obj x) := F.map_id (x : Paths V)
    have hGid : G.map (X := (x : Paths V)) (Y := (x : Paths V)) Quiver.Path.nil =
        𝟙 (G.obj x) := G.map_id (x : Paths V)
    rw [hFid, hGid]
    simp
  | cons q' e ih =>
    rename_i b' c'
    have h1 : F.map (X := (x : Paths V)) (Y := (c' : Paths V)) (q'.cons e) =
        F.map (X := (x : Paths V)) (Y := (b' : Paths V)) q' ≫
          F.map (X := (b' : Paths V)) (Y := (c' : Paths V)) e.toPath :=
      F.map_comp (X := (x : Paths V)) (Y := (b' : Paths V)) (Z := (c' : Paths V)) q' e.toPath
    have h2 : G.map (X := (x : Paths V)) (Y := (c' : Paths V)) (q'.cons e) =
        G.map (X := (x : Paths V)) (Y := (b' : Paths V)) q' ≫
          G.map (X := (b' : Paths V)) (Y := (c' : Paths V)) e.toPath :=
      G.map_comp (X := (x : Paths V)) (Y := (b' : Paths V)) (Z := (c' : Paths V)) q' e.toPath
    rw [h1, ih, hstep e, h2]
    simp

/-- Left adjunction law for `diag₁ ⊣ forget₁` on any $1$-cell path `δ` in `diag₁.obj G`. -/
theorem left_adj_law₁ (G : Ctd₁.{u}) {A B : diag₁.obj G} (δ : A ⟶ B) :
    (eval₁.app (diag₁.obj G)).toFunctor.map ((diag₁.map (cone₁.app G)).toFunctor.map δ) =
      δ := by
  let F : Paths G.Vertex ⥤ Paths G.Vertex :=
    (diag₁.map (cone₁.app G)).toFunctor ⋙ (eval₁.app (diag₁Obj G)).toFunctor
  have h := paths_map_eq_rfl (V := G.Vertex) F (𝟭 (Paths G.Vertex)) rfl (fun {x y} e => by
    obtain ⟨f, hf₁, hf₂⟩ := e
    have hb : G.vert (G.dom₁ f) = x := hf₁
    have hc : G.vert (G.cod₁ f) = y := hf₂
    cases hb; cases hc
    dsimp only [F, Functor.comp_map, Functor.id_map]
    have hs₁ : (diag₁.map (cone₁.app G)).toFunctor.map
        (X := G.vert (G.dom₁ f)) (Y := G.vert (G.cod₁ f))
        (@Quiver.Hom.toPath G.Vertex G.toQuiver _ _ ⟨f, rfl, rfl⟩) =
        Quiver.Hom.toPath (⟨Cell₁.ofHom (G.genPath f), rfl, rfl⟩ :
          ((forget₁.obj (diag₁Obj G)).vert (G.vert (G.dom₁ f)) ⟶
            (forget₁.obj (diag₁Obj G)).vert (G.vert (G.cod₁ f)))) :=
      Paths.lift_toPath ((cone₁.app G).toPrefunctor ⋙q
        Paths.of (forget₁.obj (diag₁Obj G)).Vertex) ⟨f, rfl, rfl⟩
    have hs₂ : (eval₁.app (diag₁Obj G)).toFunctor.map
        (Quiver.Hom.toPath (⟨Cell₁.ofHom (G.genPath f), rfl, rfl⟩ :
          ((forget₁.obj (diag₁Obj G)).vert (G.vert (G.dom₁ f)) ⟶
            (forget₁.obj (diag₁Obj G)).vert (G.vert (G.cod₁ f))))) = G.genPath f := by
      have hl := Paths.lift_toPath (oneComputadHomToPrefunctor (𝟙 (forget₁.obj (diag₁Obj G))))
        ⟨Cell₁.ofHom (G.genPath f), rfl, rfl⟩
      refine hl.trans ?_
      dsimp [oneComputadHomToPrefunctor, CategoryStruct.id, OneComputadHom.id, Cell₁.ofHom]
      exact eq_of_heq (eqToHom_comp_heq rfl rfl (G.genPath f))
    refine (congrArg (eval₁.app (diag₁Obj G)).toFunctor.map hs₁).trans (hs₂.trans ?_)
    exact eq_of_heq (eqToHom_comp_heq rfl rfl (G.genPath f)).symm) δ
  exact h.trans (eq_of_heq (eqToHom_comp_heq rfl rfl δ))

/-- Action of `diag₁.map (OneComputadHom.id G)` on paths. -/
lemma diag₁_map_id_apply {G : OneComputad.{u}} {a b : G.Gen₀}
    (p : G.freeObj a ⟶ G.freeObj b) :
    (diag₁.map (OneComputadHom.id G)).toFunctor.map p = p := by
  have h := paths_map_eq_rfl (V := G.Vertex) (diag₁.map (OneComputadHom.id G)).toFunctor
    (𝟭 (Paths G.Vertex)) rfl (fun {x y} e => by
      obtain ⟨f, hf₁, hf₂⟩ := e
      cases hf₁; cases hf₂
      have hs := Paths.lift_toPath ((OneComputadHom.id G).toPrefunctor ⋙q Paths.of G.Vertex)
        ⟨f, rfl, rfl⟩
      change (Paths.lift ((OneComputadHom.id G).toPrefunctor ⋙q Paths.of G.Vertex)).map
          (Quiver.Hom.toPath ⟨f, rfl, rfl⟩) =
        eqToHom (C := Paths G.Vertex) rfl ≫ Quiver.Hom.toPath ⟨f, rfl, rfl⟩ ≫
          eqToHom (C := Paths G.Vertex) rfl
      rw [hs]
      simp only [Prefunctor.comp_map, Paths.of_map]
      rfl) p
  exact h.trans (eq_of_heq (eqToHom_comp_heq rfl rfl p))

/-- Action of `diag₁.map (OneComputadHom.comp φ ψ)` on paths. -/
lemma diag₁_map_comp_apply {G H K : OneComputad.{u}}
    (φ : OneComputadHom G H) (ψ : OneComputadHom H K) {a b : G.Gen₀}
    (p : G.freeObj a ⟶ G.freeObj b) :
    (diag₁.map (OneComputadHom.comp φ ψ)).toFunctor.map p =
      (diag₁.map ψ).toFunctor.map ((diag₁.map φ).toFunctor.map p) := by
  have h := paths_map_eq_rfl (V := G.Vertex) (diag₁.map (OneComputadHom.comp φ ψ)).toFunctor
    ((diag₁.map φ).toFunctor ⋙ (diag₁.map ψ).toFunctor) rfl (fun {x y} e => by
      have h1 := Paths.lift_toPath
        ((OneComputadHom.comp φ ψ).toPrefunctor ⋙q Paths.of K.Vertex) e
      have h2 := Paths.lift_toPath (φ.toPrefunctor ⋙q Paths.of H.Vertex) e
      have h3 := Paths.lift_toPath (ψ.toPrefunctor ⋙q Paths.of K.Vertex) (φ.toPrefunctor.map e)
      change (Paths.lift ((OneComputadHom.comp φ ψ).toPrefunctor ⋙q
          Paths.of K.Vertex)).map e.toPath =
        _ ≫ (Paths.lift (ψ.toPrefunctor ⋙q Paths.of K.Vertex)).map
          ((Paths.lift (φ.toPrefunctor ⋙q Paths.of H.Vertex)).map e.toPath) ≫ _
      rw [h1, h2]
      change ((φ.comp ψ).toPrefunctor ⋙q Paths.of K.Vertex).map e =
        _ ≫ (Paths.lift (ψ.toPrefunctor ⋙q Paths.of K.Vertex)).map
          ((φ.toPrefunctor.map e).toPath) ≫ _
      rw [h3]
      exact eq_of_heq (eqToHom_comp_heq _ _ _).symm) p
  exact h.trans (eq_of_heq (eqToHom_comp_heq _ _ _))

/-- Functorial action of `diag₁` on a $1$-computad morphism, preserving explicit `freeObj`
endpoints. -/
def freeMap {G H : OneComputad.{u}} (φ : G ⟶ H) {a b : G.Gen₀}
    (p : G.freeObj a ⟶ G.freeObj b) : H.freeObj (φ.map₀ a) ⟶ H.freeObj (φ.map₀ b) :=
  (diag₁.map φ).toFunctor.map p

/-- Definitional unfolding lemma for `freeMap`. -/
lemma freeMap_def {G H : OneComputad.{u}} (φ : G ⟶ H) {a b : G.Gen₀}
    (p : G.freeObj a ⟶ G.freeObj b) :
    freeMap φ p = (diag₁.map φ).toFunctor.map p := rfl

/-- `freeMap` on the identity morphism is the identity on paths. -/
lemma freeMap_id {G : OneComputad.{u}} {a b : G.Gen₀} (p : G.freeObj a ⟶ G.freeObj b) :
    freeMap (𝟙 G) p = p :=
  diag₁_map_id_apply p

/-- `freeMap` respects composition of $1$-computad morphisms. -/
lemma freeMap_comp {G H K : OneComputad.{u}} (φ : G ⟶ H) (ψ : H ⟶ K) {a b : G.Gen₀}
    (p : G.freeObj a ⟶ G.freeObj b) :
    freeMap (φ ≫ ψ) p = freeMap ψ (freeMap φ p) :=
  diag₁_map_comp_apply φ ψ p

/-- `freeMap` preserves composition of $1$-cell paths. -/
@[simp]
lemma freeMap_comp_hom {G H : OneComputad.{u}} (φ : G ⟶ H) {a b c : G.Gen₀}
    (p : G.freeObj a ⟶ G.freeObj b) (q : G.freeObj b ⟶ G.freeObj c) :
    freeMap φ (p ≫ q) = freeMap φ p ≫ freeMap φ q :=
  (diag₁.map φ).toFunctor.map_comp p q

/-- `freeMap` maps `eqToHom` between `freeObj` vertices to `eqToHom`. -/
@[simp]
lemma freeMap_eqToHom {G H : OneComputad.{u}} (φ : G ⟶ H) {a a' : G.Gen₀}
    (h : G.freeObj a = G.freeObj a') :
    freeMap φ (eqToHom h) = eqToHom (congrArg ((diag₁.map φ).toFunctor.obj) h) :=
  eqToHom_map _ h

/-- Evaluate a formal $1$-cell path `p` in `diag₁.obj (forget₁.obj (Cat.of C))` to a $1$-cell
`a ⟶ b` in `C` via `eval₁.app (Cat.of C)`. -/
def evalPath₁ {C : Type u} [Category.{u} C] {a b : C}
    (p : (forget₁.obj (Cat.of C)).freeObj a ⟶ (forget₁.obj (Cat.of C)).freeObj b) : a ⟶ b :=
  (eval₁.app (Cat.of C)).toFunctor.map p

/-- Definitional unfolding lemma for `evalPath₁`. -/
lemma evalPath₁_def {C : Type u} [Category.{u} C] {a b : C}
    (p : (forget₁.obj (Cat.of C)).freeObj a ⟶ (forget₁.obj (Cat.of C)).freeObj b) :
    evalPath₁ p = (eval₁.app (Cat.of C)).toFunctor.map p := rfl

/-- `evalPath₁` preserves composition of formal $1$-cell paths. -/
@[simp]
lemma evalPath₁_comp {C : Type u} [Category.{u} C] {a b c : C}
    (p : (forget₁.obj (Cat.of C)).freeObj a ⟶ (forget₁.obj (Cat.of C)).freeObj b)
    (q : (forget₁.obj (Cat.of C)).freeObj b ⟶ (forget₁.obj (Cat.of C)).freeObj c) :
    evalPath₁ (p ≫ q) = evalPath₁ p ≫ evalPath₁ q :=
  (eval₁.app (Cat.of C)).toFunctor.map_comp p q

/-- `evalPath₁` maps `eqToHom` paths to `eqToHom` in `C`. -/
@[simp]
lemma evalPath₁_eqToHom {C : Type u} [Category.{u} C] {a a' : C}
    (h : (forget₁.obj (Cat.of C)).freeObj a = (forget₁.obj (Cat.of C)).freeObj a') :
    evalPath₁ (eqToHom h) = eqToHom (congrArg ((eval₁.app (Cat.of C)).toFunctor.obj) h) :=
  eqToHom_map _ h

/-- Evaluate a formal $1$-cell path `p` of `G` into `C` along `φ : G ⟶ forget₁.obj (Cat.of C)`
with explicit `C`-typed endpoints `φ.map₀ a ⟶ φ.map₀ b`. -/
def liftPath₁ {G : Ctd₁.{u}} {C : Type u} [Category.{u} C]
    (φ : G ⟶ forget₁.obj (Cat.of C)) {a b : diag₁.obj G} (p : a ⟶ b) :
    @Quiver.Hom C _ (φ.map₀ a) (φ.map₀ b) :=
  (lift₁ φ).toFunctor.map p

/-- `liftPath₁` sends identity paths to identity $1$-cells in `C`. -/
@[simp]
lemma liftPath₁_id {G : Ctd₁.{u}} {C : Type u} [Category.{u} C]
    (φ : G ⟶ forget₁.obj (Cat.of C)) (a : diag₁.obj G) :
    liftPath₁ φ (𝟙 a) = @CategoryStruct.id C _ (φ.map₀ a) :=
  (lift₁ φ).toFunctor.map_id a

/-- `liftPath₁` preserves composition of $1$-cell paths. -/
@[simp]
lemma liftPath₁_comp {G : Ctd₁.{u}} {C : Type u} [Category.{u} C]
    (φ : G ⟶ forget₁.obj (Cat.of C)) {a b c : diag₁.obj G}
    (p : a ⟶ b) (q : b ⟶ c) :
    liftPath₁ φ (p ≫ q) = liftPath₁ φ p ≫ liftPath₁ φ q :=
  (lift₁ φ).toFunctor.map_comp p q

/-- `evalPath₁` evaluates singleton paths to the underlying morphism. -/
lemma evalPath₁_gen {C : Type u} [Category.{u} C] {a b : C} (f : a ⟶ b) :
    evalPath₁ ((forget₁.obj (Cat.of C)).genPath (Cell₁.ofHom f)) = f :=
  (lift₁_gen (𝟙 (forget₁.obj (Cat.of C))) (Cell₁.ofHom f)).trans (by
    dsimp [CategoryStruct.id, OneComputadHom.id, Cell₁.ofHom]
    exact eq_of_heq (eqToHom_comp_heq _ _ f))

/-- Naturality of `evalPath₁` under strict functors `F : C ⥤ D`. -/
lemma evalPath₁_naturality {C D : Type u} [Category.{u} C] [Category.{u} D] (F : C ⥤ D)
    {a b : C} (p : (forget₁.obj (Cat.of C)).freeObj a ⟶ (forget₁.obj (Cat.of C)).freeObj b) :
    evalPath₁ (freeMap (forget₁.map F.toCatHom) p) = F.map (evalPath₁ p) := by
  have h := paths_map_eq_rfl (V := (forget₁.obj (Cat.of C)).Vertex)
    ((diag₁.map (forget₁.map F.toCatHom)).toFunctor ⋙ (eval₁.app (Cat.of D)).toFunctor :
      Paths (forget₁.obj (Cat.of C)).Vertex ⥤ D)
    ((eval₁.app (Cat.of C)).toFunctor ⋙ F : Paths (forget₁.obj (Cat.of C)).Vertex ⥤ D)
    rfl (fun {x y} e => by
      obtain ⟨c, hc₁, hc₂⟩ := e
      have h₁ : (forget₁Obj (Cat.of C)).vert (Cell₁.dom c) = x := hc₁
      have h₂ : (forget₁Obj (Cat.of C)).vert (Cell₁.cod c) = y := hc₂
      cases h₁; cases h₂
      have hs₁ : (diag₁.map (forget₁.map F.toCatHom)).toFunctor.map
          (X := (forget₁Obj (Cat.of C)).vert c.dom)
          (Y := (forget₁Obj (Cat.of C)).vert c.cod)
          (@Quiver.Hom.toPath (forget₁Obj (Cat.of C)).Vertex
            (forget₁Obj (Cat.of C)).toQuiver _ _ ⟨c, rfl, rfl⟩) =
          @Quiver.Hom.toPath (forget₁Obj (Cat.of D)).Vertex
            (forget₁Obj (Cat.of D)).toQuiver
            ((forget₁Obj (Cat.of D)).vert (F.obj c.dom))
            ((forget₁Obj (Cat.of D)).vert (F.obj c.cod))
            ⟨⟨F.obj c.dom, F.obj c.cod, F.map c.hom⟩, rfl, rfl⟩ :=
        Paths.lift_toPath ((forget₁.map F.toCatHom).toPrefunctor ⋙q
          Paths.of (forget₁.obj (Cat.of D)).Vertex) ⟨c, rfl, rfl⟩
      have hs₂ : (eval₁.app (Cat.of D)).toFunctor.map
          (@Quiver.Hom.toPath (forget₁Obj (Cat.of D)).Vertex
            (forget₁Obj (Cat.of D)).toQuiver
            ((forget₁Obj (Cat.of D)).vert (F.obj c.dom))
            ((forget₁Obj (Cat.of D)).vert (F.obj c.cod))
            ⟨⟨F.obj c.dom, F.obj c.cod, F.map c.hom⟩, rfl, rfl⟩) = F.map c.hom := by
        have hlift := Paths.lift_toPath (oneComputadHomToPrefunctor (𝟙 (forget₁.obj (Cat.of D))))
          ⟨⟨F.obj c.dom, F.obj c.cod, F.map c.hom⟩, rfl, rfl⟩
        refine hlift.trans ?_
        dsimp [oneComputadHomToPrefunctor, CategoryStruct.id, OneComputadHom.id]
        exact eq_of_heq (eqToHom_comp_heq rfl rfl (F.map c.hom))
      have hs₃ : (eval₁.app (Cat.of C)).toFunctor.map
          (@Quiver.Hom.toPath (forget₁Obj (Cat.of C)).Vertex
            (forget₁Obj (Cat.of C)).toQuiver _ _ ⟨c, rfl, rfl⟩) = c.hom := by
        have hlift := Paths.lift_toPath (oneComputadHomToPrefunctor (𝟙 (forget₁.obj (Cat.of C))))
          ⟨c, rfl, rfl⟩
        refine hlift.trans ?_
        dsimp [oneComputadHomToPrefunctor, CategoryStruct.id, OneComputadHom.id]
        exact eq_of_heq (eqToHom_comp_heq rfl rfl c.hom)
      change (eval₁.app (Cat.of D)).toFunctor.map
          ((diag₁.map (forget₁.map F.toCatHom)).toFunctor.map
            (@Quiver.Hom.toPath (forget₁Obj (Cat.of C)).Vertex
              (forget₁Obj (Cat.of C)).toQuiver _ _ ⟨c, rfl, rfl⟩)) =
        eqToHom (C := D) rfl ≫ F.map ((eval₁.app (Cat.of C)).toFunctor.map
          (@Quiver.Hom.toPath (forget₁Obj (Cat.of C)).Vertex
            (forget₁Obj (Cat.of C)).toQuiver _ _ ⟨c, rfl, rfl⟩)) ≫ eqToHom (C := D) rfl
      erw [hs₁, hs₂, hs₃]
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl) p
  exact h.trans (eq_of_heq (eqToHom_comp_heq rfl rfl _))

/-- Evaluating `freeMap φ p` equals `liftPath₁ φ p`. -/
lemma evalPath₁_diag₁_map_eq_lift₁ {G : Ctd₁.{u}} {C : Type u} [Category.{u} C]
    (φ : G ⟶ forget₁.obj (Cat.of C)) {a b : G.Gen₀} (p : G.freeObj a ⟶ G.freeObj b) :
    evalPath₁ (freeMap φ p) = liftPath₁ φ p := by
  have h := paths_map_eq_rfl (V := G.Vertex)
    ((diag₁.map φ).toFunctor ⋙ (eval₁.app (Cat.of C)).toFunctor : Paths G.Vertex ⥤ C)
    (lift₁ φ).toFunctor rfl (fun {x y} e => by
      obtain ⟨f, hf₁, hf₂⟩ := e
      have hb : G.vert (G.dom₁ f) = x := hf₁
      have hc : G.vert (G.cod₁ f) = y := hf₂
      cases hb; cases hc
      have hs₁ : (diag₁.map φ).toFunctor.map (X := G.vert (G.dom₁ f))
          (Y := G.vert (G.cod₁ f))
          (@Quiver.Hom.toPath G.Vertex G.toQuiver _ _ ⟨f, rfl, rfl⟩) =
          Quiver.Hom.toPath (φ.toPrefunctor.map ⟨f, rfl, rfl⟩) :=
        Paths.lift_toPath (φ.toPrefunctor ⋙q Paths.of (forget₁.obj (Cat.of C)).Vertex)
          ⟨f, rfl, rfl⟩
      have hs₂ : (eval₁.app (Cat.of C)).toFunctor.map
          (Quiver.Hom.toPath (φ.toPrefunctor.map ⟨f, rfl, rfl⟩)) =
          @eqToHom C _ _ _ (φ.map_dom₁ f).symm ≫ (φ.map₁ f).hom ≫
            @eqToHom C _ _ _ (φ.map_cod₁ f) := by
        have hlift := Paths.lift_toPath (oneComputadHomToPrefunctor (𝟙 (forget₁.obj (Cat.of C))))
          (φ.toPrefunctor.map ⟨f, rfl, rfl⟩)
        refine hlift.trans ?_
        dsimp [oneComputadHomToPrefunctor, OneComputadHom.toPrefunctor,
          CategoryStruct.id, OneComputadHom.id]
        exact eq_of_heq ((@eqToHom_comp_heq C _ _ _ _ _ _ _ (φ.map₁ f).hom).trans
          (@eqToHom_comp_heq C _ _ _ _ _ (φ.map_dom₁ f).symm (φ.map_cod₁ f) (φ.map₁ f).hom).symm)
      have hs₃ : (lift₁ φ).toFunctor.map
          (@Quiver.Hom.toPath G.Vertex G.toQuiver _ _ ⟨f, rfl, rfl⟩) =
          @eqToHom C _ _ _ (φ.map_dom₁ f).symm ≫ (φ.map₁ f).hom ≫
            @eqToHom C _ _ _ (φ.map_cod₁ f) := by
        have hlift := Paths.lift_toPath (oneComputadHomToPrefunctor φ) ⟨f, rfl, rfl⟩
        refine hlift.trans ?_
        dsimp [oneComputadHomToPrefunctor]
        exact eq_of_heq ((@eqToHom_comp_heq C _ _ _ _ _ _ _ (φ.map₁ f).hom).trans
          (@eqToHom_comp_heq C _ _ _ _ _ (φ.map_dom₁ f).symm (φ.map_cod₁ f) (φ.map₁ f).hom).symm)
      have hL :
          ((diag₁.map φ).toFunctor ⋙ (eval₁.app (Cat.of C)).toFunctor).map
              (X := G.vert (G.dom₁ f)) (Y := G.vert (G.cod₁ f))
              (@Quiver.Hom.toPath G.Vertex G.toQuiver _ _ ⟨f, rfl, rfl⟩) =
            @eqToHom C _ _ _ (φ.map_dom₁ f).symm ≫ (φ.map₁ f).hom ≫
              @eqToHom C _ _ _ (φ.map_cod₁ f) :=
        (congrArg (eval₁.app (Cat.of C)).toFunctor.map hs₁).trans hs₂
      have hM :
          @eqToHom C _ _ _ (φ.map_dom₁ f).symm ≫ (φ.map₁ f).hom ≫
              @eqToHom C _ _ _ (φ.map_cod₁ f) =
            eqToHom (C := C) rfl ≫
              (@eqToHom C _ _ _ (φ.map_dom₁ f).symm ≫ (φ.map₁ f).hom ≫
                @eqToHom C _ _ _ (φ.map_cod₁ f)) ≫
              eqToHom (C := C) rfl := by
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      have hR :
          eqToHom (C := C) rfl ≫
              (lift₁ φ).toFunctor.map (X := G.vert (G.dom₁ f)) (Y := G.vert (G.cod₁ f))
                (@Quiver.Hom.toPath G.Vertex G.toQuiver _ _ ⟨f, rfl, rfl⟩) ≫
              eqToHom (C := C) rfl =
            eqToHom (C := C) rfl ≫
              (@eqToHom C _ _ _ (φ.map_dom₁ f).symm ≫ (φ.map₁ f).hom ≫
                @eqToHom C _ _ _ (φ.map_cod₁ f)) ≫
              eqToHom (C := C) rfl := by
        erw [hs₃]
        exact eq_of_heq ((eqToHom_comp_heq _ _ _).trans (eqToHom_comp_heq _ _ _).symm)
      exact (hL.trans hM).trans hR.symm) p
  exact h.trans (eq_of_heq (eqToHom_comp_heq rfl rfl _))

end Papers.arxiv_2203_08783

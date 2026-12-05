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

public import Mathlib.CategoryTheory.Whiskering
public import Papers.arxiv_2203_08783.OneComputads
public import Papers.arxiv_2203_08783.FreeSesquicategory
public import Papers.arxiv_2203_08783.TwoComputads
public import Papers.arxiv_2203_08783.FreeGrayCategory
public import Papers.arxiv_2203_08783.FunctorBoxes

/-!
# Compositor Semantics and the Oplax Interchanger

Formalizes Section 6 Part 2 (*"Compositor Semantics and Oplax Interchanger"*) of Edward
Morehouse's *"$2$-Categories from a Gray Perspective"* (`arXiv:2203.08783v1`, CC BY 4.0) under
standard Lean axioms:

1. **Generic adjunction compositor (`fdfFunctor`, `adjCompositor`)**: defines `fdf := forget ⋙
   diag ⋙ forget`, constructs `κ : fdf ⟶ fdf`, and proves idempotence (`adjCompositor_idempotent`)
   from `adj.right_triangle_components`.
2. **Concrete five-level compositors (`* ∈ {0, 1, ses, 2, Gray}`)**: instantiates `fdf*` and
   `compositor*`, proving singleton-diagram evaluation, invariance on generators, and idempotence.
3. **Unary-codomain $2$-computads and oplax interchanger (`θ^F`)**: constructs `forget₂Unary`,
   `fdf₂Lax`, `eval₂Unary`, and `compositorInterchanger`, proving the general diagram interchanger
   law (`eval₂Unary_map_diag₂_forget₂Unary`) and its unary specialization, composition
   compatibility (`\eqref{composite interchangers}`), naturality for oplax transformations
   (`\eqref{interchanger naturality}`), automatic stratification, and a witness on `NatLeTwoCat`.

## Source correspondence

- `content/parts/lax_functoriality.tex` (Section 6, lines
  1375–1632).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_08783

open CategoryTheory
open scoped CategoryTheory.Bicategory CategoryTheory.Sesquicategory CategoryTheory.TwoCategory
open scoped CategoryTheory.BoxCategory

universe v₁ v₂ u₁ u₂ u


/-! ## 1. Generic Adjunction Compositor (`fdf` and `κ`) -/

section GenericCompositor

variable {Ctd : Type u₁} {Cat : Type u₂} [Category.{v₁} Ctd] [Category.{v₂} Cat]

/-- Diagram-of-cells endofunctor `fdf := forget ⋙ diag ⋙ forget : Cat ⥤ Ctd`. -/
@[expose] def fdfFunctor (diag : Ctd ⥤ Cat) (forget : Cat ⥤ Ctd) : Cat ⥤ Ctd :=
  forget ⋙ diag ⋙ forget

@[simp, grind =]
theorem fdfFunctor_obj (diag : Ctd ⥤ Cat) (forget : Cat ⥤ Ctd) (C : Cat) :
    (fdfFunctor diag forget).obj C = forget.obj (diag.obj (forget.obj C)) := rfl

@[simp, grind =]
theorem fdfFunctor_map (diag : Ctd ⥤ Cat) (forget : Cat ⥤ Ctd) {C D : Cat} (F : C ⟶ D) :
    (fdfFunctor diag forget).map F = forget.map (diag.map (forget.map F)) := rfl

/-- Generic compositor natural transformation `κ : fdf ⟶ fdf` induced by `adj : diag ⊣ forget`,
evaluating a diagram of cells and wrapping the composite in a singleton diagram. -/
def adjCompositor {diag : Ctd ⥤ Cat} {forget : Cat ⥤ Ctd} (adj : diag ⊣ forget) :
    fdfFunctor diag forget ⟶ fdfFunctor diag forget where
  app C := forget.map (adj.counit.app C) ≫ adj.unit.app (forget.obj C)
  naturality {C D} F := by
    have hc := adj.counit.naturality F
    have hu := adj.unit.naturality (forget.map F)
    dsimp only [fdfFunctor, Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map]
      at hc hu ⊢
    rw [← Category.assoc, ← forget.map_comp, hc, forget.map_comp, Category.assoc, hu,
      ← Category.assoc]

@[simp, grind =]
theorem adjCompositor_app {diag : Ctd ⥤ Cat} {forget : Cat ⥤ Ctd} (adj : diag ⊣ forget)
    (C : Cat) :
    (adjCompositor adj).app C = forget.map (adj.counit.app C) ≫ adj.unit.app (forget.obj C) := by
  rfl

/-- Componentwise horizontal whisker decomposition
`κ_C = (eval ▷ forget)_C ≫ (forget ◁ cone)_C`. -/
theorem adjCompositor_app_whisker {diag : Ctd ⥤ Cat} {forget : Cat ⥤ Ctd}
    (adj : diag ⊣ forget) (C : Cat) :
    (adjCompositor adj).app C =
      (Functor.whiskerRight adj.counit forget).app C ≫
        (Functor.whiskerLeft forget adj.unit).app C := by
  rfl

/-- Idempotence of the compositor `κ ≫ κ = κ` by `adj.right_triangle_components`. -/
theorem adjCompositor_idempotent {diag : Ctd ⥤ Cat} {forget : Cat ⥤ Ctd}
    (adj : diag ⊣ forget) :
    adjCompositor adj ≫ adjCompositor adj = adjCompositor adj := by
  ext C
  dsimp only [NatTrans.comp_app, adjCompositor, fdfFunctor, Functor.comp_obj]
  rw [Category.assoc, ← Category.assoc (adj.unit.app (forget.obj C)) (forget.map _),
    adj.right_triangle_components C]
  simp only [Functor.id_obj, Category.id_comp]

end GenericCompositor


/-! ## 2. Concrete Compositors Across All Five Computad Levels -/

section ConcreteCompositors

private lemma freeMap_forget₁_genPath {C D : Type u} [Category.{u} C] [Category.{u} D]
    (F : C ⥤ D) {a b : C} (f : a ⟶ b) :
    freeMap (forget₁.map F.toCatHom) ((forget₁Obj (Cat.of C)).genPath (Cell₁.ofHom f)) =
      (forget₁Obj (Cat.of D)).genPath (Cell₁.ofHom (F.map f)) := by
  rw [freeMap_def]
  exact Paths.lift_toPath ((forget₁.map F.toCatHom).toPrefunctor ⋙q
    Paths.of (forget₁.obj (Cat.of D)).Vertex) ⟨Cell₁.ofHom f, rfl, rfl⟩

private lemma freeMap₂_gen {G H : CtdSes.{u}} (φ : G ⟶ H) (c : G.Gen₂) :
    HEq (freeMap₂ φ (freeSesquiGen c)) (freeSesquiGen (φ.map₂ c)) := by
  change HEq (eqToHom _ ≫ (liftSes (φ ≫ coneSesApp H)).map₂ (freeSesquiGen c) ≫ eqToHom _)
    (freeSesquiGen (φ.map₂ c))
  rw [liftSes_gen]
  refine (eqToHom_comp_heq _ _ _).trans ?_
  rw [liftSesExpr_gen]
  simp only [ctdSes_comp_map₂, coneSesApp_map₂_cell, coneSesCellHom_def]
  exact (whisker_eqToHom_heq (C := FreeSesqui H) _ _ _ _ _).trans (eqToHom_comp_heq _ _ _)

private lemma forgetSes_map_ofCell {X Y : CatSes.{u}} (F : X ⟶ Y) {a b : X} {f f' : a ⟶ b}
    (η : f ⟶ f') :
    (forgetSes.map F).map₂ (ForgetCell₂.ofCell η) = ForgetCell₂.ofCell (F.map₂ η) := by
  refine ForgetCell₂.ext rfl rfl (heq_of_eq (freeMap_forget₁_genPath F.toFunctor f))
    (heq_of_eq (freeMap_forget₁_genPath F.toFunctor f')) ?_
  change HEq (eqToHom _ ≫ F.map₂ (eqToHom _ ≫ η ≫ eqToHom _) ≫ eqToHom _)
    (eqToHom _ ≫ F.map₂ η ≫ eqToHom _)
  erw [F.map₂_comp, F.map₂_comp, F.map₂_eqToHom, F.map₂_eqToHom]
  exact (eqToHom_conj_comp_heq _ _ _ _ (F.map₂ η)).trans (eqToHom_comp_heq _ _ (F.map₂ η)).symm

/-- Diagram-of-$0$-cells endofunctor `fdf₀ : Cat₀ ⥤ Ctd₀`. -/
@[expose] def fdf₀ : Cat₀.{u} ⥤ Ctd₀.{u} := fdfFunctor diag₀.{u} forget₀.{u}

/-- Level-$0$ compositor `compositor₀ : fdf₀ ⟶ fdf₀`. -/
def compositor₀ : fdf₀.{u} ⟶ fdf₀.{u} := adjCompositor diagZeroAdjunction.{u}

/-- Idempotence of `compositor₀`. -/
theorem compositor₀_idempotent : compositor₀.{u} ≫ compositor₀.{u} = compositor₀.{u} :=
  adjCompositor_idempotent diagZeroAdjunction

/-- Evaluation of `compositor₀` on a $0$-cell diagram `x : fdf₀.obj C`. -/
theorem compositor₀_app (C : Cat₀.{u}) (x : fdf₀.obj C) : (compositor₀.app C) x = x := by rfl

/-- Diagram-of-$1$-cells endofunctor `fdf₁ : Cat₁ ⥤ Ctd₁`. -/
@[expose] def fdf₁ : Cat₁.{u} ⥤ Ctd₁.{u} := fdfFunctor diag₁.{u} forget₁.{u}

/-- Level-$1$ compositor `compositor₁ : fdf₁ ⟶ fdf₁`. -/
def compositor₁ : fdf₁.{u} ⟶ fdf₁.{u} := adjCompositor diagOneAdjunction.{u}

/-- Idempotence of `compositor₁`. -/
theorem compositor₁_idempotent : compositor₁.{u} ≫ compositor₁.{u} = compositor₁.{u} :=
  adjCompositor_idempotent diagOneAdjunction

/-- Action of `compositor₁.app C` on any dot-diagram path `p`. -/
theorem compositor₁_app_path (C : Cat₁.{u}) {a b : C}
    (p : (forget₁.obj C).freeObj a ⟶ (forget₁.obj C).freeObj b) :
    (compositor₁.app C).map₁ (Cell₁.ofHom p) =
      Cell₁.ofHom ((forget₁.obj C).genPath (Cell₁.ofHom (evalPath₁ p))) := by rfl

/-- Invariance of `compositor₁.app C` on singleton $1$-cell diagrams via `right_adj_law₁`. -/
theorem compositor₁_app_gen (C : Cat₁.{u}) {a b : C} (f : a ⟶ b) :
    (compositor₁.app C).map₁ ((cone₁.app (forget₁.obj C)).map₁ (Cell₁.ofHom f)) =
      (cone₁.app (forget₁.obj C)).map₁ (Cell₁.ofHom f) :=
  congrArg (cone₁.app (forget₁.obj C)).map₁ (right_adj_law₁ C f)

/-- Diagram-of-ordered-string-diagrams endofunctor `fdfSes : CatSes ⥤ CtdSes`. -/
@[expose] def fdfSes : CatSes.{u} ⥤ CtdSes.{u} := fdfFunctor diagSes.{u} forgetSes.{u}

/-- Level-sesqui compositor `compositorSes : fdfSes ⟶ fdfSes`. -/
def compositorSes : fdfSes.{u} ⟶ fdfSes.{u} := adjCompositor diagSesAdjunction.{u}

/-- Idempotence of `compositorSes`. -/
theorem compositorSes_idempotent : compositorSes.{u} ≫ compositorSes.{u} = compositorSes.{u} :=
  adjCompositor_idempotent diagSesAdjunction

/-- Action of `compositorSes.app C` on any ordered string diagram `δ` in `diagSes.obj
(forgetSes.obj C)`, evaluating `δ` to the singleton diagram of its composite `ForgetCell₂ C`. -/
theorem compositorSes_app_cell (C : CatSes.{u}) {a b : C}
    {d₁ c₁ : (forget₁Obj (Cat.of C)).freeObj a ⟶ (forget₁Obj (Cat.of C)).freeObj b}
    (δ : (forgetSes.obj C).freeHom d₁ ⟶ (forgetSes.obj C).freeHom c₁) :
    (compositorSes.app C).map₂ (ForgetCell₂.ofCell δ) =
      (coneSes.app (forgetSes.obj C)).map₂ (ForgetCell₂.ofCell (evalSes₂ δ)) :=
  congrArg (coneSes.app (forgetSes.obj C)).map₂ (forgetSes_map_ofCell (evalSes.app C) δ)

/-- Invariance of `compositorSes.app C` on singleton generators via `right_adj_lawSes`. -/
theorem compositorSes_app_gen (C : CatSes.{u}) (c : (forgetSes.obj C).Gen₂) :
    (compositorSes.app C).map₂ ((coneSes.app (forgetSes.obj C)).map₂ c) =
      (coneSes.app (forgetSes.obj C)).map₂ c :=
  congrArg (coneSes.app (forgetSes.obj C)).map₂ (right_adj_lawSes C c)

/-- Diagram-of-unordered-string-diagrams endofunctor `fdf₂ : Cat₂ ⥤ Ctd₂`. -/
@[expose] def fdf₂ : Cat₂.{u} ⥤ Ctd₂.{u} := fdfFunctor diag₂.{u} forget₂.{u}

/-- Level-$2$ compositor `compositor₂ : fdf₂ ⟶ fdf₂`. -/
def compositor₂ : fdf₂.{u} ⟶ fdf₂.{u} := adjCompositor diagTwoAdjunction.{u}

/-- Idempotence of `compositor₂`. -/
theorem compositor₂_idempotent : compositor₂.{u} ≫ compositor₂.{u} = compositor₂.{u} :=
  adjCompositor_idempotent diagTwoAdjunction

/-- Action of `compositor₂.app C` on any unordered string diagram `δ` in `diag₂.obj
(forget₂.obj C)`, evaluating `δ` to the singleton diagram of its composite `ForgetCell₂
C.Carrier`. -/
theorem compositor₂_app_cell (C : Cat₂.{u}) {a b : C}
    {d₁ c₁ : (forget₁Obj (Cat.of C)).freeObj a ⟶ (forget₁Obj (Cat.of C)).freeObj b}
    (δ : (forget₂.obj C).freeTwoHom d₁ ⟶ (forget₂.obj C).freeTwoHom c₁) :
    (compositor₂.app C).map₂ (ForgetCell₂.ofCell δ) =
      (cone₂.app (forget₂.obj C)).map₂ (ForgetCell₂.ofCell ((eval₂.app C).map₂ δ)) :=
  congrArg (cone₂.app (forget₂.obj C)).map₂
    (forgetSes_map_ofCell (twoCatToSesquiCat.map (eval₂.app C)) δ)

/-- Invariance of `compositor₂.app C` on singleton generators via `right_adj_law₂`. -/
theorem compositor₂_app_gen (C : Cat₂.{u}) (c : (forget₂.obj C).Gen₂) :
    (compositor₂.app C).map₂ ((cone₂.app (forget₂.obj C)).map₂ c) =
      (cone₂.app (forget₂.obj C)).map₂ c :=
  congrArg (cone₂.app (forget₂.obj C)).map₂ (right_adj_law₂ C c)

/-- Diagram-of-surface-diagrams endofunctor `fdfGray : CatGray ⥤ CtdGray`. -/
@[expose] def fdfGray : CatGray.{u} ⥤ CtdGray.{u} := fdfFunctor diagGray.{u} forgetGray.{u}

/-- Level-Gray compositor `compositorGray : fdfGray ⟶ fdfGray`. -/
def compositorGray : fdfGray.{u} ⟶ fdfGray.{u} := adjCompositor diagGrayAdjunction.{u}

/-- Idempotence of `compositorGray`. -/
theorem compositorGray_idempotent : compositorGray.{u} ≫ compositorGray.{u} = compositorGray.{u} :=
  adjCompositor_idempotent diagGrayAdjunction

private lemma forgetCell₃_ofCell_heq {C : Type u} [OplaxGrayCategory.{u, u, u} C]
    {a b : C} {f f' : a ⟶ b} {α α' : f ⟶ f'} (Γ : α ⟶ α') :
    HEq (ForgetCell₃.ofCell Γ).cell Γ :=
  eqToHom_hComp₃_id_heq (evalPath₁_gen f) (evalPath₁_gen f').symm
    (evalSes₂_ofCell α) (evalSes₂_ofCell α') Γ

private lemma forgetGrayMap₃_cell_heq {C D : CatGray.{u}} (F : C ⟶ D) (c : ForgetCell₃ C) :
    HEq (forgetGrayMap₃ F c).cell (F.map₃ c.cell) :=
  eqToHom_hComp₃_id_heq (evalPath₁_naturality F.toFunctor c.dom₁)
    (evalPath₁_naturality F.toFunctor c.cod₁).symm
    (evalSes₂_freeMap₂ F.toStrictSesquiFunctor c.dom₂)
    (evalSes₂_freeMap₂ F.toStrictSesquiFunctor c.cod₂) (F.map₃ c.cell)

private lemma forgetGray_map_ofCell {X Y : CatGray.{u}} (F : X ⟶ Y) {a b : X}
    {f f' : a ⟶ b} {α α' : f ⟶ f'} (σ : α ⟶ α') :
    (forgetGray.map F).map₃ (ForgetCell₃.ofCell σ) = ForgetCell₃.ofCell (F.map₃ σ) := by
  let φ := forgetSes.map F.toStrictSesquiFunctor
  let c := ForgetCell₃.ofCell σ
  change forgetGrayMap₃ F c = ForgetCell₃.ofCell (F.map₃ σ)
  refine ForgetCell₃.ext rfl rfl
    (heq_of_eq (freeMap_forget₁_genPath F.toFunctor f))
    (heq_of_eq (freeMap_forget₁_genPath F.toFunctor f'))
    ((freeMap₂_gen φ (ForgetCell₂.ofCell α)).trans (by rw [forgetSes_map_ofCell]; rfl))
    ((freeMap₂_gen φ (ForgetCell₂.ofCell α')).trans (by rw [forgetSes_map_ofCell]; rfl)) ?_
  refine (forgetGrayMap₃_cell_heq F c).trans ?_
  refine (strictGray_map₃_heq F rfl rfl
    (heq_of_eq (evalPath₁_gen f)) (heq_of_eq (evalPath₁_gen f'))
    ((heq_of_eq (evalSes₂_ofCell α)).trans (eqToHom_comp_heq _ _ _))
    ((heq_of_eq (evalSes₂_ofCell α')).trans (eqToHom_comp_heq _ _ _))
    (forgetCell₃_ofCell_heq σ)).trans (forgetCell₃_ofCell_heq (F.map₃ σ)).symm

/-- Action of `compositorGray.app C` on any separated surface diagram `σ` in `diagGray.obj
(forgetGray.obj C)`, evaluating `σ` to the singleton diagram of its composite `ForgetCell₃ C`. -/
theorem compositorGray_app_cell (C : CatGray.{u}) {a b : C}
    {d₁ c₁ : (forget₁Obj (Cat.of C)).freeObj a ⟶ (forget₁Obj (Cat.of C)).freeObj b}
    {d₂ c₂ : (forgetSesObj C.toSesquiCat).freeHom d₁ ⟶
      (forgetSesObj C.toSesquiCat).freeHom c₁}
    (σ : (forgetGray.obj C).freeCell₂ d₂ ⟶ (forgetGray.obj C).freeCell₂ c₂) :
    (compositorGray.app C).map₃ (ForgetCell₃.ofCell σ) =
      (coneGray.app (forgetGray.obj C)).map₃ (ForgetCell₃.ofCell ((evalGray.app C).map₃ σ)) :=
  congrArg (coneGray.app (forgetGray.obj C)).map₃ (forgetGray_map_ofCell (evalGray.app C) σ)

/-- Invariance of `compositorGray.app C` on singleton generators via `right_adj_lawGray`. -/
theorem compositorGray_app_gen (C : CatGray.{u}) (c : (forgetGray.obj C).Gen₃) :
    (compositorGray.app C).map₃ ((coneGray.app (forgetGray.obj C)).map₃ c) =
      (coneGray.app (forgetGray.obj C)).map₃ c :=
  congrArg (coneGray.app (forgetGray.obj C)).map₃ (right_adj_lawGray C c)

end ConcreteCompositors


/-! ## 3. Unary-Codomain 2-Computads, `forget₂Unary`, and `fdf₂Lax` -/

section UnaryCodomainComputads

/-- A unary-codomain $2$-generator of a $2$-category `C`: a $2$-cell from a $1$-cell path `dom₁`
to a single $1$-cell `cod₁ : dom₀ ⟶ cod₀`. -/
@[ext]
structure UnaryCell₂ (C : Type u) [TwoCategory.{u, u} C] where
  /-- Domain $0$-cell in `C`. -/
  dom₀ : C
  /-- Codomain $0$-cell in `C`. -/
  cod₀ : C
  /-- Formal $1$-cell path boundary for the domain. -/
  dom₁ : (forget₁Obj (Cat.of C)).freeObj dom₀ ⟶ (forget₁Obj (Cat.of C)).freeObj cod₀
  /-- Single $1$-cell codomain boundary. -/
  cod₁ : dom₀ ⟶ cod₀
  /-- Underlying $2$-cell `evalPath₁ dom₁ ⟶ cod₁` in `C`. -/
  cell : evalPath₁ dom₁ ⟶ cod₁

attribute [local instance] TwoCategory.toBicategory TwoCategory.instStrictToBicategory

private def edgeToHom {C : Type u} [Category.{u} C] {a b : (forget₁Obj (Cat.of C)).Vertex}
    (e : @Quiver.Hom (forget₁Obj (Cat.of C)).Vertex (forget₁Obj (Cat.of C)).toQuiver a b) :
    @Quiver.Hom C _ a b :=
  @Eq.ndrec C e.1.dom (fun x => @Quiver.Hom C _ x b)
    (@Eq.ndrec C e.1.cod (fun y => @Quiver.Hom C _ e.1.dom y) e.1.hom b e.2.2) a e.2.1

private def toCompPath {C : Type u} [Category.{u} C] {a : (forget₁Obj (Cat.of C)).Vertex} :
    ∀ {b : (forget₁Obj (Cat.of C)).Vertex},
      @Quiver.Path (forget₁Obj (Cat.of C)).Vertex (forget₁Obj (Cat.of C)).toQuiver a b →
      ComposablePath C a b
  | _, .nil => ComposablePath.nil (C := C) a
  | _, .cons q e => (toCompPath q).append (.single (edgeToHom e))

/-- Convert a formal `Quiver.Path` in `forget₁Obj (Cat.of C)` to a `ComposablePath C a b`. -/
def composablePathOfQuiverPath {C : Type u} [Category.{u} C] {a b : C}
    (p : (forget₁Obj (Cat.of C)).freeObj a ⟶ (forget₁Obj (Cat.of C)).freeObj b) :
    ComposablePath C a b :=
  toCompPath p

@[simp, grind =]
theorem composablePathOfQuiverPath_nil {C : Type u} [Category.{u} C] (a : C) :
    composablePathOfQuiverPath (𝟙 ((forget₁Obj (Cat.of C)).freeObj a)) = .nil a := by rfl

@[simp, grind =]
theorem composablePathOfQuiverPath_genPath {C : Type u} [Category.{u} C] {a b : C} (f : a ⟶ b) :
    composablePathOfQuiverPath ((forget₁Obj (Cat.of C)).genPath (Cell₁.ofHom f)) = .single f := by
  change toCompPath (Quiver.Path.nil.cons ⟨Cell₁.ofHom f, rfl, rfl⟩) = .single f; rfl

private lemma toCompPath_comp {C : Type u} [Category.{u} C] {a b c : (forget₁Obj (Cat.of C)).Vertex}
    (p : @Quiver.Path (forget₁Obj (Cat.of C)).Vertex (forget₁Obj (Cat.of C)).toQuiver a b)
    (q : @Quiver.Path (forget₁Obj (Cat.of C)).Vertex (forget₁Obj (Cat.of C)).toQuiver b c) :
    toCompPath (Quiver.Path.comp p q) = (toCompPath p).append (toCompPath q) := by
  induction q with
  | nil => exact (ComposablePath.append_nil (toCompPath p)).symm
  | cons q' e ih =>
    change (toCompPath (Quiver.Path.comp p q')).append (.single (edgeToHom e)) =
      (toCompPath p).append ((toCompPath q').append (.single (edgeToHom e)))
    erw [ih, ComposablePath.append_assoc]

/-- `composablePathOfQuiverPath` converts path composition `p ≫ q` into concatenation. -/
theorem composablePathOfQuiverPath_comp {C : Type u} [Category.{u} C] {a b c : C}
    (p : (forget₁Obj (Cat.of C)).freeObj a ⟶ (forget₁Obj (Cat.of C)).freeObj b)
    (q : (forget₁Obj (Cat.of C)).freeObj b ⟶ (forget₁Obj (Cat.of C)).freeObj c) :
    composablePathOfQuiverPath (p ≫ q) =
      (composablePathOfQuiverPath p).append (composablePathOfQuiverPath q) :=
  toCompPath_comp p q

/-- Arrowwise image under a lax functor commutes with path concatenation. -/
theorem ComposablePath.mapLax_append {C : Type u₁} [TwoCategory.{u₁, u₁} C]
    {D : Type u₂} [TwoCategory.{u₂, u₂} D] (F : LaxFunctor C D) :
    ∀ {a b c : C} (p : ComposablePath C a b) (q : ComposablePath C b c),
      (p.append q).mapLax F = (p.mapLax F).append (q.mapLax F)
  | _, _, _, .nil _, _ => rfl
  | _, _, _, .cons f p, q => congrArg (ComposablePath.cons (F.map f)) (p.mapLax_append F q)

private lemma pathComp_toCompPath {C : Type u} [Category.{u} C]
    {a : (forget₁Obj (Cat.of C)).Vertex} :
    ∀ {b : (forget₁Obj (Cat.of C)).Vertex}
      (p : @Quiver.Path (forget₁Obj (Cat.of C)).Vertex (forget₁Obj (Cat.of C)).toQuiver a b),
      pathComp (toCompPath p) = evalPath₁ (C := C) (a := (a : C)) (b := (b : C)) p
  | _, .nil => ((eval₁.app (Cat.of C)).toFunctor.map_id (a : C)).symm
  | b, .cons q e => by
    have he : evalPath₁ (C := C) (a := _) (b := (b : C)) (Quiver.Hom.toPath e) = edgeToHom e := by
      rcases e with ⟨⟨d, c, h⟩, h₁, h₂⟩
      change d = _ at h₁; change c = _ at h₂; subst h₁ h₂; exact evalPath₁_gen h
    have hcons : @Quiver.Path.cons (forget₁Obj (Cat.of C)).Vertex (forget₁Obj (Cat.of C)).toQuiver
        a _ b q e = Quiver.Path.comp q e.toPath := rfl
    erw [toCompPath, pathComp_append, pathComp_single, pathComp_toCompPath q, ← he, hcons,
      evalPath₁_comp]
    rfl

/-- Evaluating `composablePathOfQuiverPath p` via `pathComp` agrees with `evalPath₁ p`. -/
theorem pathComp_composablePathOfQuiverPath {C : Type u} [Category.{u} C] {a b : C}
    (p : (forget₁Obj (Cat.of C)).freeObj a ⟶ (forget₁Obj (Cat.of C)).freeObj b) :
    pathComp (composablePathOfQuiverPath p) = evalPath₁ p :=
  pathComp_toCompPath p

/-- $1$-computad morphism underlying a lax functor `F : LaxFunctor C D`. -/
@[expose] def laxFunctorToOneComputadHom {C D : Type u} [TwoCategory.{u, u} C]
    [TwoCategory.{u, u} D] (F : LaxFunctor C D) :
    forget₁Obj (Cat.of C) ⟶ forget₁Obj (Cat.of D) where
  map₀ := F.obj
  map₁ c := ⟨F.obj c.dom, F.obj c.cod, F.map c.hom⟩
  map_dom₁ _ := rfl
  map_cod₁ _ := rfl

private lemma freeMap_laxFunctorToOneComputadHom_genPath {C D : Type u}
    [TwoCategory.{u, u} C] [TwoCategory.{u, u} D] (F : LaxFunctor C D) {a b : C} (f : a ⟶ b) :
    freeMap (laxFunctorToOneComputadHom F) ((forget₁Obj (Cat.of C)).genPath (Cell₁.ofHom f)) =
      (forget₁Obj (Cat.of D)).genPath (Cell₁.ofHom (F.map f)) := by
  rw [freeMap_def]
  exact Paths.lift_toPath ((laxFunctorToOneComputadHom F).toPrefunctor ⋙q
    Paths.of (forget₁.obj (Cat.of D)).Vertex) ⟨Cell₁.ofHom f, rfl, rfl⟩

private lemma toCompPath_freeMap {C D : Type u} [TwoCategory.{u, u} C] [TwoCategory.{u, u} D]
    (F : LaxFunctor C D) {a : (forget₁Obj (Cat.of C)).Vertex} :
    ∀ {b : (forget₁Obj (Cat.of C)).Vertex}
      (p : @Quiver.Path (forget₁Obj (Cat.of C)).Vertex (forget₁Obj (Cat.of C)).toQuiver a b),
      toCompPath (freeMap (laxFunctorToOneComputadHom F) (a := (a : C)) (b := (b : C)) p) =
        (toCompPath p).mapLax F
  | _, .nil => by
    have hid : freeMap (laxFunctorToOneComputadHom F)
        (𝟙 ((forget₁Obj (Cat.of C)).freeObj (a : C))) =
        𝟙 ((forget₁Obj (Cat.of D)).freeObj (F.obj (a : C))) :=
      (freeMap_def _ _).trans ((diag₁.map _).toFunctor.map_id _)
    erw [hid]; rfl
  | b, .cons q e => by
    have he : freeMap (laxFunctorToOneComputadHom F) (a := _) (b := (b : C)) e.toPath =
        (forget₁Obj (Cat.of D)).genPath (Cell₁.ofHom (F.map (edgeToHom e))) := by
      rcases e with ⟨⟨d, c, h⟩, h₁, h₂⟩
      change d = _ at h₁; change c = _ at h₂; subst h₁ h₂
      exact freeMap_laxFunctorToOneComputadHom_genPath F h
    have hcons : @Quiver.Path.cons (forget₁Obj (Cat.of C)).Vertex (forget₁Obj (Cat.of C)).toQuiver
        a _ b q e = Quiver.Path.comp q e.toPath := rfl
    erw [hcons, freeMap_comp_hom, toCompPath_comp, toCompPath_freeMap F q, he]
    change ((toCompPath q).mapLax F).append
        (composablePathOfQuiverPath
          ((forget₁Obj (Cat.of D)).genPath (Cell₁.ofHom (F.map (edgeToHom e))))) =
      ((toCompPath q).append (.single (edgeToHom e))).mapLax F
    erw [composablePathOfQuiverPath_genPath, ComposablePath.mapLax_append]; rfl

/-- `composablePathOfQuiverPath` intertwines `freeMap` and `ComposablePath.mapLax F`. -/
theorem composablePathOfQuiverPath_freeMap {C D : Type u} [TwoCategory.{u, u} C]
    [TwoCategory.{u, u} D] (F : LaxFunctor C D) {a b : C}
    (p : (forget₁Obj (Cat.of C)).freeObj a ⟶ (forget₁Obj (Cat.of C)).freeObj b) :
    composablePathOfQuiverPath (freeMap (laxFunctorToOneComputadHom F) p) =
      (composablePathOfQuiverPath p).mapLax F :=
  toCompPath_freeMap F p

/-- Evaluating `freeMap (laxFunctorToOneComputadHom F) p` yields `mapPathComp F`. -/
theorem mapPathComp_composablePathOfQuiverPath {C D : Type u} [TwoCategory.{u, u} C]
    [TwoCategory.{u, u} D] (F : LaxFunctor C D) {a b : C}
    (p : (forget₁Obj (Cat.of C)).freeObj a ⟶ (forget₁Obj (Cat.of C)).freeObj b) :
    mapPathComp F (composablePathOfQuiverPath p) =
      evalPath₁ (freeMap (laxFunctorToOneComputadHom F) p) :=
  (pathComp_mapLax F (composablePathOfQuiverPath p)).symm.trans
    ((congrArg pathComp (composablePathOfQuiverPath_freeMap F p).symm).trans
      (pathComp_composablePathOfQuiverPath (freeMap (laxFunctorToOneComputadHom F) p)))

/-- Object mapping of `forget₂Unary : LaxCat₂ ⥤ Ctd₂`. -/
abbrev forget₂UnaryObj (C : LaxCat₂.{u}) : Ctd₂.{u} where
  toOneComputad := forget₁Obj (Cat.of C)
  Gen₂ := UnaryCell₂ C
  src₂ := UnaryCell₂.dom₀
  tgt₂ := UnaryCell₂.cod₀
  dom₂ := UnaryCell₂.dom₁
  cod₂ c := (forget₁Obj (Cat.of C)).genPath (Cell₁.ofHom c.cod₁)

private lemma eqToHom_left_heq {C : Type u} [Category.{u} C] {a b a' : C}
    (ha : a' = a) (f : a ⟶ b) : HEq (eqToHom ha ≫ f) f := by cases ha; simp

private lemma mapPathComp_id {C : Type u} [TwoCategory.{u, u} C] :
    ∀ {a b : C} (p : ComposablePath C a b),
      mapPathComp (LaxFunctor.id C) p = (LaxFunctor.id C).map (pathComp p)
  | _, _, .nil _ => rfl
  | _, _, .cons _ (.nil _) => rfl
  | _, _, .cons f (.cons g rest) => congrArg (f ≫ ·) (mapPathComp_id (.cons g rest))

private lemma laxPathComp_id {C : Type u} [TwoCategory.{u, u} C] :
    ∀ {a b : C} (p : ComposablePath C a b),
      laxPathComp (LaxFunctor.id C) p = eqToHom (mapPathComp_id p)
  | _, _, .nil A => by rw [laxPathComp_nil]; rfl
  | _, _, .cons f (.nil _) => (laxPathComp_single (LaxFunctor.id C) f).trans (eqToHom_refl _ _).symm
  | _, _, .cons f (.cons g rest) => by
    rw [laxPathComp_cons_cons, laxPathComp_id (.cons g rest), Sesquicategory.whiskerLeft_eqToHom]
    exact Category.comp_id _

private lemma laxPathComp_eqToHom_heq {C D : Type u} [TwoCategory.{u, u} C]
    [TwoCategory.{u, u} D] (G : LaxFunctor C D) {a b : C} {p q : ComposablePath C a b}
    (hpq : p = q) {v u' : G.obj a ⟶ G.obj b} (hv₁ : G.map (pathComp p) = v)
    (hv₂ : G.map (pathComp q) = v) (α : v ⟶ u') :
    HEq (laxPathComp G p ≫ eqToHom hv₁ ≫ α) (laxPathComp G q ≫ eqToHom hv₂ ≫ α) := by
  subst hpq; rfl

/-- Unary-codomain forgetful functor `forget₂Unary : LaxCat₂ ⥤ Ctd₂`, mapping lax functors via
the $n$-ary lax comparitor `laxPathComp F`. -/
@[expose, implicit_reducible]
def forget₂Unary : LaxCat₂.{u} ⥤ Ctd₂.{u} where
  obj := forget₂UnaryObj
  map {C D} F :=
    { toOneComputadHom := laxFunctorToOneComputadHom F
      map₂ c :=
        { dom₀ := F.obj c.dom₀, cod₀ := F.obj c.cod₀
          dom₁ := freeMap (laxFunctorToOneComputadHom F) c.dom₁, cod₁ := F.map c.cod₁
          cell := eqToHom (mapPathComp_composablePathOfQuiverPath F c.dom₁).symm ≫
            laxPathComp F (composablePathOfQuiverPath c.dom₁) ≫
            F.map₂ (eqToHom (pathComp_composablePathOfQuiverPath c.dom₁) ≫ c.cell) }
      map_src₂ _ := rfl
      map_tgt₂ _ := rfl
      map_dom₂ _ := by
        dsimp only [forget₂UnaryObj]
        erw [← freeMap_def, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      map_cod₂ _ := by
        dsimp only [forget₂UnaryObj]
        erw [← freeMap_def, freeMap_laxFunctorToOneComputadHom_genPath, eqToHom_refl, eqToHom_refl,
          Category.id_comp, Category.comp_id] }
  map_id C := by
    apply SesquiComputadHom.ext
    · apply OneComputadHom.ext rfl; funext x; cases x; rfl
    funext ⟨d₀, c₀, d₁, c₁, cell⟩
    have h1 : laxFunctorToOneComputadHom (𝟙 C : C ⟶ C) = 𝟙 (forget₁Obj (Cat.of C)) :=
      OneComputadHom.ext rfl (funext fun x => by cases x; rfl)
    refine UnaryCell₂.ext rfl rfl (by change HEq (freeMap _ d₁) d₁; rw [h1, freeMap_id]; rfl)
      HEq.rfl ?_
    change HEq (eqToHom _ ≫ laxPathComp (LaxFunctor.id C) (composablePathOfQuiverPath d₁) ≫
      (eqToHom _ ≫ cell)) cell
    rw [laxPathComp_id]
    exact (eqToHom_left_heq _ _).trans ((eqToHom_left_heq _ _).trans (eqToHom_left_heq _ cell))
  map_comp {C D E} F G := by
    apply SesquiComputadHom.ext
    · apply OneComputadHom.ext rfl; funext x; cases x; rfl
    funext ⟨d₀, c₀, d₁, c₁, cell⟩
    have h1 : laxFunctorToOneComputadHom (F ≫ G) =
        laxFunctorToOneComputadHom F ≫ laxFunctorToOneComputadHom G :=
      OneComputadHom.ext rfl (funext fun x => by cases x; rfl)
    refine UnaryCell₂.ext rfl rfl ?_ HEq.rfl ?_
    · change HEq (freeMap (laxFunctorToOneComputadHom (F ≫ G)) d₁)
        (freeMap (laxFunctorToOneComputadHom G) (freeMap (laxFunctorToOneComputadHom F) d₁))
      rw [h1, freeMap_comp]; rfl
    let p := composablePathOfQuiverPath d₁
    let fd₁ := freeMap (laxFunctorToOneComputadHom F) d₁
    change HEq (eqToHom _ ≫ laxPathComp (F.comp G) p ≫ G.map₂ (F.map₂ _))
      (eqToHom _ ≫ laxPathComp G (composablePathOfQuiverPath fd₁) ≫ G.map₂ _)
    rw [laxPathComp_comp F G p]
    refine (eqToHom_left_heq _ _).trans ?_
    erw [Category.assoc (eqToHom (mapPathComp_mapLax F G p).symm)]
    refine (eqToHom_left_heq _ _).trans (HEq.trans ?_ (eqToHom_left_heq _ _).symm)
    erw [Category.assoc (laxPathComp G (p.mapLax F)), Category.assoc (eqToHom _), ← G.map₂_comp,
      G.map₂_comp (eqToHom (pathComp_composablePathOfQuiverPath fd₁)),
      G.map₂_comp (eqToHom (mapPathComp_composablePathOfQuiverPath F d₁).symm),
      PrelaxFunctor.map₂_eqToHom, PrelaxFunctor.map₂_eqToHom, eqToHom_trans_assoc]
    exact (laxPathComp_eqToHom_heq G (composablePathOfQuiverPath_freeMap F d₁) _
      (congrArg G.map (pathComp_mapLax F p)) _).symm

@[simp, grind =]
theorem forget₂Unary_obj (C : LaxCat₂.{u}) : forget₂Unary.obj C = forget₂UnaryObj C := by rfl

@[simp, grind =]
theorem forget₂Unary_map_toOne {C D : LaxCat₂.{u}} (F : C ⟶ D) :
    (forget₂Unary.map F).toOneComputadHom = laxFunctorToOneComputadHom F := by rfl

/-- Diagram-of-unary-$2$-cells functor `fdf₂Lax := forget₂Unary ⋙ diag₂ ⋙ forget₂`. -/
@[expose] def fdf₂Lax : LaxCat₂.{u} ⥤ Ctd₂.{u} :=
  forget₂Unary.{u} ⋙ diag₂.{u} ⋙ forget₂.{u}

end UnaryCodomainComputads


/-! ## 4. `eval₂Unary` and the Oplax Interchanger `θ^F` -/

section OplaxInterchanger

/-- Embed a unary-codomain $2$-generator into `ForgetCell₂ C`. -/
@[expose] def unaryCellToForgetCell {C : Type u} [TwoCategory.{u, u} C] (c : UnaryCell₂ C) :
    ForgetCell₂ C where
  dom₀ := c.dom₀
  cod₀ := c.cod₀
  dom₁ := c.dom₁
  cod₁ := (forget₁Obj (Cat.of C)).genPath (Cell₁.ofHom c.cod₁)
  cell := c.cell ≫ eqToHom (evalPath₁_gen c.cod₁).symm

/-- Canonical embedding `forget₂Unary.obj C ⟶ forget₂.obj C.toTwoCat`. -/
@[expose] def unaryToForget₂ (C : LaxCat₂.{u}) :
    forget₂Unary.obj C ⟶ forget₂.obj C.toTwoCat where
  toOneComputadHom := 𝟙 (forget₁Obj (Cat.of C))
  map₂ := unaryCellToForgetCell
  map_src₂ _ := rfl
  map_tgt₂ _ := rfl
  map_dom₂ c := by
    change (diag₁.map (OneComputadHom.id (forget₁Obj (Cat.of C)))).toFunctor.map c.dom₁ =
      eqToHom rfl ≫ c.dom₁ ≫ eqToHom rfl
    rw [diag₁_map_id_apply]; simp; rfl
  map_cod₂ c := by
    change (diag₁.map (OneComputadHom.id (forget₁Obj (Cat.of C)))).toFunctor.map
        ((forget₁Obj (Cat.of C)).genPath (Cell₁.ofHom c.cod₁)) =
      eqToHom rfl ≫ (forget₁Obj (Cat.of C)).genPath (Cell₁.ofHom c.cod₁) ≫ eqToHom rfl
    rw [diag₁_map_id_apply]; simp; rfl

/-- Evaluation $2$-functor `eval₂Unary C : diag₂.obj (forget₂Unary.obj C) ⟶ C.toTwoCat`. -/
@[expose] def eval₂Unary (C : LaxCat₂.{u}) : diag₂.obj (forget₂Unary.obj C) ⟶ C.toTwoCat :=
  lift₂ (unaryToForget₂ C)

@[simp, grind =]
theorem eval₂Unary_obj (C : LaxCat₂.{u}) (a : diag₂.obj (forget₂Unary.obj C)) :
    (eval₂Unary C).obj a = a.toSesqui := by rfl

@[simp, grind =]
theorem eval₂Unary_map (C : LaxCat₂.{u}) {a b : diag₂.obj (forget₂Unary.obj C)} (f : a ⟶ b) :
    (eval₂Unary C).map f =
      evalPath₁ (C := C.Carrier) (a := (a.toSesqui : C.Carrier)) (b := (b.toSesqui : C.Carrier))
        f.toSesqui := by rfl

/-- View a vertex of `FreeSesqui (forget₂Unary.obj C)` as an object of `C.Carrier`. -/
@[expose] def unaryVertex {C : LaxCat₂.{u}} (x : FreeSesqui (forget₂Unary.obj C)) :
    C.Carrier := x

/-- Underlying `FreeSesqui` object of a $0$-cell in `diag₂.obj G`. -/
@[expose] def diagTwoVertex {G : TwoComputad.{u}} (a : diag₂.obj G) : FreeSesqui G :=
  FreeTwoCat.toSesqui a

/-- Underlying `FreeSesqui` $1$-cell path of a $1$-cell in `diag₂.obj G`. -/
@[expose] def diagTwoEdge {G : TwoComputad.{u}} {a b : diag₂.obj G} (f : a ⟶ b) :
    diagTwoVertex a ⟶ diagTwoVertex b :=
  FreeTwoHom₁.toSesqui f

attribute [local instance] TwoCategory.toBicategory TwoCategory.instStrictToBicategory

/-- Oplax compositor interchanger `θ^F` passing `κ` backward through a lax functor `F`,
defined by the $n$-ary lax comparitor `laxPathComp F p`. -/
def compositorInterchanger {C D : LaxCat₂.{u}} (F : C ⟶ D) {a b : C}
    (p : ComposablePath C a b) : mapPathComp F p ⟶ F.map (pathComp p) :=
  laxPathComp F p

@[simp, grind =]
theorem compositorInterchanger_apply {C D : LaxCat₂.{u}} (F : C ⟶ D) {a b : C}
    (p : ComposablePath C a b) : compositorInterchanger F p = laxPathComp F p := by rfl

private lemma freeTwoHom₁_toSesqui_heq {G : TwoComputad.{u}} {a₁ b₁ a₂ b₂ : FreeTwoCat G}
    (ha : a₁ = a₂) (hb : b₁ = b₂) {f₁ : a₁ ⟶ b₁} {f₂ : a₂ ⟶ b₂} (hf : HEq f₁ f₂) :
    HEq f₁.toSesqui f₂.toSesqui := by
  cases ha; cases hb; cases hf; rfl

private lemma diag₂_map_toOne_eq {G H : Ctd₂.{u}} (φ : G ⟶ H)
    {a b : diag₂.obj G} (f : a ⟶ b) :
    ((diag₂.map φ).map f).toSesqui =
      freeMap φ.toOneComputadHom (a := (a.toSesqui : G.Gen₀)) (b := (b.toSesqui : G.Gen₀))
        f.toSesqui := by
  have h1 : quotSesquiToTwo G ≫ twoCatToSesquiCat.map (diag₂.map φ) =
      diagSes.map φ ≫ quotSesquiToTwo H := by
    refine (descendTwo_spec G _).trans (liftSes_unique (φ ≫ cone₂App H) _ ?_).symm
    rw [forgetSes.map_comp, ← Category.assoc]
    erw [liftSes_spec (φ ≫ coneSesApp H)]
    rfl
  have h2 := functor_map_heq_of_eq (congrArg StrictSesquiFunctor.toFunctor h1) f.toSesqui
  have h3 : HEq ((diag₂.map φ).map f).toSesqui ((diagSes.map φ).toFunctor.map f.toSesqui) :=
    freeTwoHom₁_toSesqui_heq rfl rfl h2
  exact eq_of_heq (h3.trans (heq_of_eq (diagSes_map_hom φ f.toSesqui)))

private lemma eval₂Unary_comp_diag₂_eq {C D : LaxCat₂.{u}} (F : C ⟶ D) :
    quotSesquiToTwo (forget₂Unary.obj C) ≫
        twoCatToSesquiCat.map (diag₂.map (forget₂Unary.map F) ≫ eval₂Unary D) =
      liftSes (forget₂Unary.map F ≫ unaryToForget₂ D) := by
  apply liftSes_unique
  rw [forgetSes.map_comp, ← Category.assoc]
  have hcomp : coneSesApp (forget₂Unary.obj C) ≫
        forgetSes.map (quotSesquiToTwo (forget₂Unary.obj C)) =
      cone₂App (forget₂Unary.obj C) := rfl
  rw [hcomp]
  change cone₂App (forget₂Unary.obj C) ≫
      forget₂.map (diag₂.map (forget₂Unary.map F) ≫ eval₂Unary D) = _
  rw [forget₂.map_comp, ← Category.assoc]
  erw [lift₂_spec (forget₂Unary.map F ≫ cone₂App (forget₂Unary.obj D))]
  rw [Category.assoc]
  erw [lift₂_spec (unaryToForget₂ D)]

private def unaryPath {C : LaxCat₂.{u}} {a b : FreeSesqui (forget₂Unary.obj C)} (u : a ⟶ b) :
    ComposablePath C.Carrier (unaryVertex a) (unaryVertex b) :=
  toCompPath (C := C.Carrier) (a := unaryVertex a) (b := unaryVertex b) u

private lemma evalPath₁_freeMap_heq {G : OneComputad.{u}} {D : Type u} [Category.{u} D]
    {a b : G.Gen₀} (p : G.freeObj a ⟶ G.freeObj b) {φ ψ : G ⟶ forget₁Obj (Cat.of D)}
    (h : φ = ψ) : HEq (evalPath₁ (freeMap φ p)) (evalPath₁ (freeMap ψ p)) := by cases h; rfl

private lemma liftPath₁_unary_eq {C D : LaxCat₂.{u}} (F : C ⟶ D)
    {a b : FreeSesqui (forget₂Unary.obj C)} (u : a ⟶ b) :
    liftPath₁ (C := D.Carrier) (forget₂Unary.map F ≫ unaryToForget₂ D).toOneComputadHom u =
      mapPathComp F (unaryPath u) := by
  have h1 : (forget₂Unary.map F ≫ unaryToForget₂ D).toOneComputadHom =
      laxFunctorToOneComputadHom F := OneComputadHom.ext rfl rfl
  refine (evalPath₁_diag₁_map_eq_lift₁ (C := D.Carrier) _ u).symm.trans ?_
  exact (eq_of_heq (evalPath₁_freeMap_heq (D := D.Carrier) u h1)).trans
    (mapPathComp_composablePathOfQuiverPath F u).symm

private lemma liftPath₁_counit_eq {C : LaxCat₂.{u}}
    {a b : FreeSesqui (forget₂Unary.obj C)} (u : a ⟶ b) :
    liftPath₁ (C := C.Carrier) (unaryToForget₂ C).toOneComputadHom u = pathComp (unaryPath u) := by
  have h1 : (unaryToForget₂ C).toOneComputadHom = 𝟙 (forget₁Obj (Cat.of C)) := rfl
  refine (evalPath₁_diag₁_map_eq_lift₁ (C := C.Carrier) _ u).symm.trans ?_
  refine (eq_of_heq (evalPath₁_freeMap_heq (D := C.Carrier) u h1)).trans ?_
  erw [freeMap_id, pathComp_toCompPath]; rfl

private noncomputable def evalDNorm {C D : LaxCat₂.{u}} (F : C ⟶ D)
    {a b : FreeSesqui (forget₂Unary.obj C)} {u v : a ⟶ b}
    (e : SesquiCellExpr (forget₂Unary.obj C) u v) :
    mapPathComp F (unaryPath u) ⟶ mapPathComp F (unaryPath v) :=
  eqToHom (liftPath₁_unary_eq F u).symm ≫
    liftSesExpr (forget₂Unary.map F ≫ unaryToForget₂ D) e ≫
    eqToHom (liftPath₁_unary_eq F v)

private noncomputable def evalCNorm {C : LaxCat₂.{u}}
    {a b : FreeSesqui (forget₂Unary.obj C)} {u v : a ⟶ b}
    (e : SesquiCellExpr (forget₂Unary.obj C) u v) :
    pathComp (unaryPath u) ⟶ pathComp (unaryPath v) :=
  eqToHom (liftPath₁_counit_eq u).symm ≫
    liftSesExpr (unaryToForget₂ C) e ≫ eqToHom (liftPath₁_counit_eq v)

private lemma eqToHom_right_heq {C : Type u} [Category.{u} C] {a b b' : C}
    (f : a ⟶ b) (hb : b = b') : HEq (f ≫ eqToHom hb) f := by cases hb; simp

private lemma eqToHom_id_conj_eq {X : Type u} [Category.{u} X] {a b : X} (h : a = b) :
    eqToHom h ≫ 𝟙 b ≫ eqToHom h.symm = 𝟙 a := by cases h; simp

private lemma eqToHom_conj_comp {H : Type u} [Category.{u} H] {x x' y y' z z' : H}
    (hx : x = x') (hy : y' = y) (hz : z' = z) (α : x' ⟶ y') (β : y' ⟶ z') :
    eqToHom hx ≫ (α ≫ β) ≫ eqToHom hz =
      (eqToHom hx ≫ α ≫ eqToHom hy) ≫ (eqToHom hy.symm ≫ β ≫ eqToHom hz) := by
  cases hx; cases hy; cases hz; simp

private lemma evalDNorm_gen {C D : LaxCat₂.{u}} (F : C ⟶ D) (c : UnaryCell₂ C) :
    evalDNorm F (.gen c) =
      laxPathComp F (composablePathOfQuiverPath c.dom₁) ≫
        F.map₂ (eqToHom (pathComp_composablePathOfQuiverPath c.dom₁) ≫ c.cell) := by
  refine eq_of_heq ((eqToHom_comp_heq _ _ _).trans ?_)
  change HEq (eqToHom _ ≫ (eqToHom _ ◁₂ (_ ▷₂ eqToHom _)) ≫ eqToHom _) _
  refine (whisker_eqToHom_heq (C := D.Carrier) rfl rfl _ _ _).trans ?_
  dsimp only [forget₂Unary, unaryToForget₂, unaryCellToForgetCell]
  exact (eqToHom_right_heq _ _).trans
    (eqToHom_left_heq _ (laxPathComp F (composablePathOfQuiverPath c.dom₁) ≫
      F.map₂ (eqToHom (pathComp_composablePathOfQuiverPath c.dom₁) ≫ c.cell)))

private lemma evalCNorm_gen {C : LaxCat₂.{u}} (c : UnaryCell₂ C) :
    evalCNorm (.gen c) = eqToHom (pathComp_composablePathOfQuiverPath c.dom₁) ≫ c.cell := by
  refine eq_of_heq ((eqToHom_comp_heq _ _ _).trans ?_)
  change HEq (eqToHom _ ≫ (eqToHom _ ◁₂ (_ ▷₂ eqToHom _)) ≫ eqToHom _) _
  refine (whisker_eqToHom_heq (C := C.Carrier) rfl rfl _ _ _).trans ?_
  dsimp only [unaryToForget₂, unaryCellToForgetCell]
  exact (eqToHom_right_heq c.cell _).trans (eqToHom_left_heq _ c.cell).symm

private lemma whiskerLeft_heq {X : Type u} [Sesquicategory.{u, u} X] {x y z : X} {f₁ f₂ : x ⟶ y}
    (hf : f₁ = f₂) {g₁ g₁' g₂ g₂' : y ⟶ z} {β₁ : g₁ ⟶ g₁'} {β₂ : g₂ ⟶ g₂'}
    (hg : g₁ = g₂) (hg' : g₁' = g₂') (hβ : HEq β₁ β₂) : HEq (f₁ ◁₂ β₁) (f₂ ◁₂ β₂) := by
  cases hf; cases hg; cases hg'; cases hβ; rfl

private lemma whiskerRight_heq {X : Type u} [Sesquicategory.{u, u} X] {x y z : X}
    {f₁ f₁' f₂ f₂' : x ⟶ y} {g₁ g₂ : y ⟶ z} (hg : g₁ = g₂) {α₁ : f₁ ⟶ f₁'} {α₂ : f₂ ⟶ f₂'}
    (hf : f₁ = f₂) (hf' : f₁' = f₂') (hα : HEq α₁ α₂) : HEq (α₁ ▷₂ g₁) (α₂ ▷₂ g₂) := by
  cases hg; cases hf; cases hf'; cases hα; rfl

private lemma comp_heq {X : Type u} [Category.{u} X] {a₁ b₁ c₁ a₂ b₂ c₂ : X}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) {f₁ : a₁ ⟶ b₁} {g₁ : b₁ ⟶ c₁}
    {f₂ : a₂ ⟶ b₂} {g₂ : b₂ ⟶ c₂} (hf : HEq f₁ f₂) (hg : HEq g₁ g₂) :
    HEq (f₁ ≫ g₁) (f₂ ≫ g₂) := by
  cases ha; cases hb; cases hc; cases hf; cases hg; rfl

private lemma heq_map₂ {C D : LaxCat₂.{u}} (F : C ⟶ D) {a b : C}
    {u₁ u₂ v₁ v₂ : a ⟶ b} (hu : u₁ = u₂) (hv : v₁ = v₂)
    {α : u₁ ⟶ v₁} {β : u₂ ⟶ v₂} (h : HEq α β) : HEq (F.map₂ α) (F.map₂ β) := by
  cases hu; cases hv; cases h; rfl

private lemma laxPathComp_unaryPath_comp_heq {C D : LaxCat₂.{u}} (F : C ⟶ D)
    {a m b : FreeSesqui (forget₂Unary.obj C)} (u : a ⟶ m) (v : m ⟶ b) :
    HEq (laxPathComp F (unaryPath (u ≫ v)))
      ((laxPathComp F (unaryPath u) ·₂ laxPathComp F (unaryPath v)) ≫
        θ₂ F (pathComp (unaryPath u)) (pathComp (unaryPath v))) := by
  change HEq (laxPathComp F (toCompPath (Quiver.Path.comp u v))) _
  erw [toCompPath_comp, laxPathComp_append]
  exact eqToHom_comp_heq _ _ _

private lemma laxPathComp_hComp₂_slide {C D : LaxCat₂.{u}} (F : C ⟶ D) {a m b : C}
    {p₁ q₁ : ComposablePath C a m} {p₂ q₂ : ComposablePath C m b}
    {δ₁ : mapPathComp F p₁ ⟶ mapPathComp F q₁} {δ₂ : mapPathComp F p₂ ⟶ mapPathComp F q₂}
    {α : pathComp p₁ ⟶ pathComp q₁} {β : pathComp p₂ ⟶ pathComp q₂}
    (h₁ : δ₁ ≫ laxPathComp F q₁ = laxPathComp F p₁ ≫ F.map₂ α)
    (h₂ : δ₂ ≫ laxPathComp F q₂ = laxPathComp F p₂ ≫ F.map₂ β) :
    ((δ₁ ·₂ δ₂) ≫ (laxPathComp F q₁ ·₂ laxPathComp F q₂)) ≫ θ₂ F (pathComp q₁) (pathComp q₂) =
      ((laxPathComp F p₁ ·₂ laxPathComp F p₂) ≫ θ₂ F (pathComp p₁) (pathComp p₂)) ≫
        F.map₂ (α ·₂ β) := by
  rw [← TwoCategory.middle_four_exchange, h₁, h₂, TwoCategory.middle_four_exchange,
    Category.assoc, ← comparitor_comp_naturality, ← Category.assoc]

private lemma unaryPath_mapPathComp_comp {C D : LaxCat₂.{u}} (F : C ⟶ D)
    {a m b : FreeSesqui (forget₂Unary.obj C)} (u : a ⟶ m) (v : m ⟶ b) :
    mapPathComp F (unaryPath (u ≫ v)) =
      mapPathComp F (unaryPath u) ≫ mapPathComp F (unaryPath v) :=
  (congrArg (mapPathComp F) (toCompPath_comp u v)).trans (mapPathComp_append F _ _)

private lemma unaryPath_pathComp_comp {C : LaxCat₂.{u}}
    {a m b : FreeSesqui (forget₂Unary.obj C)} (u : a ⟶ m) (v : m ⟶ b) :
    pathComp (unaryPath (u ≫ v)) = pathComp (unaryPath u) ≫ pathComp (unaryPath v) :=
  (congrArg pathComp (toCompPath_comp u v)).trans (pathComp_append _ _)

private lemma laxPathComp_unaryGen {C D : LaxCat₂.{u}} (F : C ⟶ D) (c : UnaryCell₂ C) :
    laxPathComp F (unaryPath ((forget₂Unary.obj C).cod₂ c)) = 𝟙 (F.map c.cod₁) :=
  laxPathComp_single F c.cod₁

private lemma liftSesExpr_eqToHom_rfl {G : CtdSes.{u}} {C : CatSes.{u}} (φ : G ⟶ forgetSesObj C)
    {a b : FreeSesqui G} (u : a ⟶ b) :
    liftSesExpr φ (.eqToHom (rfl : u = u)) = 𝟙 (liftPath₁ (C := C) φ.toOneComputadHom u) := by
  rw [liftSesExpr_eqToHom]; simp

private lemma liftSesExpr_interchanger_law {C D : LaxCat₂.{u}} (F : C ⟶ D) :
    ∀ {a b : FreeSesqui (forget₂Unary.obj C)} {u v : a ⟶ b}
      (e : SesquiCellExpr (forget₂Unary.obj C) u v),
      evalDNorm F e ≫ laxPathComp F (unaryPath v) =
        laxPathComp F (unaryPath u) ≫ F.map₂ (evalCNorm e)
  | _, _, _, _, .gen c =>
    (congrArg₂ (· ≫ ·) (evalDNorm_gen F c) (laxPathComp_unaryGen F c)).trans
      ((Category.comp_id _).trans (congrArg (laxPathComp F _ ≫ F.map₂ ·) (evalCNorm_gen c).symm))
  | _, _, u, _, .id _ => by
    rename_i x y
    have hD : evalDNorm F (.id u) = 𝟙 _ :=
      @eqToHom_id_conj_eq (F.obj (unaryVertex x) ⟶ F.obj (unaryVertex y)) _ _ _
        (liftPath₁_unary_eq F u).symm
    have hC : evalCNorm (.id u) = 𝟙 _ :=
      @eqToHom_id_conj_eq (unaryVertex x ⟶ unaryVertex y) _ _ _ (liftPath₁_counit_eq u).symm
    rw [hD, hC, F.map₂_id, Category.id_comp, Category.comp_id]
  | _, _, _, _, .comp e₁ e₂ => by
    rename_i x y u w v
    have hD : evalDNorm F (.comp e₁ e₂) = evalDNorm F e₁ ≫ evalDNorm F e₂ := by
      dsimp only [evalDNorm]
      rw [liftSesExpr_comp]
      exact @eqToHom_conj_comp (F.obj (unaryVertex x) ⟶ F.obj (unaryVertex y)) _
        _ _ _ _ _ _ (liftPath₁_unary_eq F u).symm (liftPath₁_unary_eq F v)
        (liftPath₁_unary_eq F w)
        (liftSesExpr (forget₂Unary.map F ≫ unaryToForget₂ D) e₁)
        (liftSesExpr (forget₂Unary.map F ≫ unaryToForget₂ D) e₂)
    have hC : evalCNorm (.comp e₁ e₂) = evalCNorm e₁ ≫ evalCNorm e₂ := by
      dsimp only [evalCNorm]
      rw [liftSesExpr_comp]
      exact @eqToHom_conj_comp (unaryVertex x ⟶ unaryVertex y) _
        _ _ _ _ _ _ (liftPath₁_counit_eq u).symm (liftPath₁_counit_eq v)
        (liftPath₁_counit_eq w)
        (liftSesExpr (unaryToForget₂ C) e₁)
        (liftSesExpr (unaryToForget₂ C) e₂)
    rw [hD, hC, F.map₂_comp, Category.assoc, liftSesExpr_interchanger_law F e₂,
      ← Category.assoc, liftSesExpr_interchanger_law F e₁, Category.assoc]
  | _, _, _, _, .whiskerLeft u₁ e₂ => by
    rename_i u₂ v₂
    have hD : HEq (evalDNorm F (.whiskerLeft u₁ e₂))
        (mapPathComp F (unaryPath u₁) ◁₂ evalDNorm F e₂) := by
      rw [evalDNorm]
      change HEq (eqToHom _ ≫ (eqToHom _ ≫ (_ ◁₂ _) ≫ eqToHom _) ≫ eqToHom _) _
      refine (eqToHom_comp_heq _ _ _).trans ((eqToHom_comp_heq _ _ _).trans ?_)
      exact whiskerLeft_heq (liftPath₁_unary_eq F u₁) (liftPath₁_unary_eq F u₂)
        (liftPath₁_unary_eq F v₂) (eqToHom_comp_heq _ _ _).symm
    have hC : HEq (evalCNorm (.whiskerLeft u₁ e₂))
        (pathComp (unaryPath u₁) ◁₂ evalCNorm e₂) := by
      rw [evalCNorm]
      change HEq (eqToHom _ ≫ (eqToHom _ ≫ (_ ◁₂ _) ≫ eqToHom _) ≫ eqToHom _) _
      refine (eqToHom_comp_heq _ _ _).trans ((eqToHom_comp_heq _ _ _).trans ?_)
      exact whiskerLeft_heq (liftPath₁_counit_eq u₁) (liftPath₁_counit_eq u₂)
        (liftPath₁_counit_eq v₂) (eqToHom_comp_heq _ _ _).symm
    have hslide := laxPathComp_hComp₂_slide F (δ₁ := 𝟙 (mapPathComp F (unaryPath u₁)))
      (α := 𝟙 (pathComp (unaryPath u₁))) (by rw [Category.id_comp, F.map₂_id, Category.comp_id])
      (liftSesExpr_interchanger_law F e₂)
    rw [TwoCategory.id_hComp₂, TwoCategory.id_hComp₂, Category.assoc] at hslide
    exact eq_of_heq ((comp_heq (unaryPath_mapPathComp_comp F u₁ u₂)
      (unaryPath_mapPathComp_comp F u₁ v₂) (congrArg F.map (unaryPath_pathComp_comp u₁ v₂)) hD
      (laxPathComp_unaryPath_comp_heq F u₁ v₂)).trans ((heq_of_eq hslide).trans (comp_heq
      (unaryPath_mapPathComp_comp F u₁ u₂).symm
      (congrArg F.map (unaryPath_pathComp_comp u₁ u₂).symm)
      (congrArg F.map (unaryPath_pathComp_comp u₁ v₂).symm)
      (laxPathComp_unaryPath_comp_heq F u₁ u₂).symm
      (heq_map₂ F (unaryPath_pathComp_comp u₁ u₂).symm (unaryPath_pathComp_comp u₁ v₂).symm
        hC.symm))))
  | _, _, _, _, .whiskerRight e₁ u₂ => by
    rename_i u₁ v₁
    have hD : HEq (evalDNorm F (.whiskerRight e₁ u₂))
        (evalDNorm F e₁ ▷₂ mapPathComp F (unaryPath u₂)) := by
      rw [evalDNorm]
      change HEq (eqToHom _ ≫ (eqToHom _ ≫ (_ ▷₂ _) ≫ eqToHom _) ≫ eqToHom _) _
      refine (eqToHom_comp_heq _ _ _).trans ((eqToHom_comp_heq _ _ _).trans ?_)
      exact whiskerRight_heq (liftPath₁_unary_eq F u₂) (liftPath₁_unary_eq F u₁)
        (liftPath₁_unary_eq F v₁) (eqToHom_comp_heq _ _ _).symm
    have hC : HEq (evalCNorm (.whiskerRight e₁ u₂))
        (evalCNorm e₁ ▷₂ pathComp (unaryPath u₂)) := by
      rw [evalCNorm]
      change HEq (eqToHom _ ≫ (eqToHom _ ≫ (_ ▷₂ _) ≫ eqToHom _) ≫ eqToHom _) _
      refine (eqToHom_comp_heq _ _ _).trans ((eqToHom_comp_heq _ _ _).trans ?_)
      exact whiskerRight_heq (liftPath₁_counit_eq u₂) (liftPath₁_counit_eq u₁)
        (liftPath₁_counit_eq v₁) (eqToHom_comp_heq _ _ _).symm
    have hslide := laxPathComp_hComp₂_slide F (δ₂ := 𝟙 (mapPathComp F (unaryPath u₂)))
      (β := 𝟙 (pathComp (unaryPath u₂))) (liftSesExpr_interchanger_law F e₁)
      (by rw [Category.id_comp, F.map₂_id, Category.comp_id])
    rw [TwoCategory.hComp₂_id, TwoCategory.hComp₂_id, Category.assoc] at hslide
    exact eq_of_heq ((comp_heq (unaryPath_mapPathComp_comp F u₁ u₂)
      (unaryPath_mapPathComp_comp F v₁ u₂) (congrArg F.map (unaryPath_pathComp_comp v₁ u₂)) hD
      (laxPathComp_unaryPath_comp_heq F v₁ u₂)).trans ((heq_of_eq hslide).trans (comp_heq
      (unaryPath_mapPathComp_comp F u₁ u₂).symm
      (congrArg F.map (unaryPath_pathComp_comp u₁ u₂).symm)
      (congrArg F.map (unaryPath_pathComp_comp v₁ u₂).symm)
      (laxPathComp_unaryPath_comp_heq F u₁ u₂).symm
      (heq_map₂ F (unaryPath_pathComp_comp u₁ u₂).symm (unaryPath_pathComp_comp v₁ u₂).symm
        hC.symm))))
  | x, y, u, _, .eqToHom rfl => by
    have hD : evalDNorm F (.eqToHom (rfl : u = u)) = 𝟙 _ := by
      dsimp only [evalDNorm]
      rw [liftSesExpr_eqToHom_rfl]
      exact @eqToHom_id_conj_eq (F.obj (unaryVertex x) ⟶ F.obj (unaryVertex y)) _ _ _
        (liftPath₁_unary_eq F u).symm
    have hC : evalCNorm (.eqToHom (rfl : u = u)) = 𝟙 _ := by
      dsimp only [evalCNorm]
      rw [liftSesExpr_eqToHom_rfl]
      exact @eqToHom_id_conj_eq (unaryVertex x ⟶ unaryVertex y) _ _ _
        (liftPath₁_counit_eq u).symm
    simp only [hD, hC, F.map₂_id, Category.id_comp, Category.comp_id]

/-- Evaluating the pushforward of a $1$-cell boundary in `diag₂.obj (forget₂Unary.obj C)` under
`forget₂Unary.map F` yields `mapPathComp F`. -/
theorem eval₂Unary_map_diag₂ {C D : LaxCat₂.{u}} (F : C ⟶ D)
    {a b : diag₂.obj (forget₂Unary.obj C)} (f : a ⟶ b) :
    (eval₂Unary D).map ((diag₂.map (forget₂Unary.map F)).map f) =
      mapPathComp F (composablePathOfQuiverPath (C := C.Carrier)
        (a := unaryVertex (diagTwoVertex a)) (b := unaryVertex (diagTwoVertex b))
        (diagTwoEdge f)) := by
  rw [eval₂Unary_map]
  exact (congrArg (evalPath₁ (C := D.Carrier)) (diag₂_map_toOne_eq (forget₂Unary.map F) f)).trans
    (mapPathComp_composablePathOfQuiverPath F f.toSesqui).symm

/-- General diagram interchanger law for `θ^F`: pushing any unordered string diagram `d` in
`diag₂.obj (forget₂Unary.obj C)` forward along `diag₂.map (forget₂Unary.map F)` and evaluating
in `D` agrees with evaluating `d` in `C` across `compositorInterchanger F`. -/
theorem eval₂Unary_map_diag₂_forget₂Unary {C D : LaxCat₂.{u}} (F : C ⟶ D)
    {a b : diag₂.obj (forget₂Unary.obj C)} {f f' : a ⟶ b} (d : f ⟶ f') :
    let hdom : (eval₂Unary D).map ((diag₂.map (forget₂Unary.map F)).map f) =
        mapPathComp F (composablePathOfQuiverPath (C := C.Carrier)
          (a := unaryVertex (diagTwoVertex a)) (b := unaryVertex (diagTwoVertex b))
          (diagTwoEdge f)) := eval₂Unary_map_diag₂ F f
    let hcod : (eval₂Unary D).map ((diag₂.map (forget₂Unary.map F)).map f') =
        mapPathComp F (composablePathOfQuiverPath (C := C.Carrier)
          (a := unaryVertex (diagTwoVertex a)) (b := unaryVertex (diagTwoVertex b))
          (diagTwoEdge f')) := eval₂Unary_map_diag₂ F f'
    eqToHom hdom.symm ≫ (eval₂Unary D).map₂ ((diag₂.map (forget₂Unary.map F)).map₂ d) ≫
        eqToHom hcod ≫ compositorInterchanger F (composablePathOfQuiverPath (C := C.Carrier)
          (a := unaryVertex (diagTwoVertex a)) (b := unaryVertex (diagTwoVertex b))
          (diagTwoEdge f')) =
      compositorInterchanger F (composablePathOfQuiverPath (C := C.Carrier)
          (a := unaryVertex (diagTwoVertex a)) (b := unaryVertex (diagTwoVertex b))
          (diagTwoEdge f)) ≫
        F.map₂ (eqToHom (pathComp_composablePathOfQuiverPath (C := C.Carrier)
            (a := unaryVertex (diagTwoVertex a)) (b := unaryVertex (diagTwoVertex b))
            (diagTwoEdge f)) ≫
          (eval₂Unary C).map₂ d ≫
          eqToHom (pathComp_composablePathOfQuiverPath (C := C.Carrier)
            (a := unaryVertex (diagTwoVertex a)) (b := unaryVertex (diagTwoVertex b))
            (diagTwoEdge f')).symm) := by
  intro hdom hcod
  refine Quot.inductionOn d fun α => Quot.inductionOn α fun e => ?_
  change eqToHom hdom.symm ≫ (eval₂Unary D).map₂ ((diag₂.map (forget₂Unary.map F)).map₂
      (quotToFreeTwo₂ (Quot.mk _ e))) ≫ eqToHom hcod ≫
      compositorInterchanger F (unaryPath (diagTwoEdge f')) =
    compositorInterchanger F (unaryPath (diagTwoEdge f)) ≫
      F.map₂ (eqToHom (pathComp_composablePathOfQuiverPath (C := C.Carrier)
          (a := unaryVertex (diagTwoVertex a)) (b := unaryVertex (diagTwoVertex b))
          (diagTwoEdge f)) ≫
        (eval₂Unary C).map₂ (quotToFreeTwo₂ (Quot.mk _ e)) ≫
        eqToHom (pathComp_composablePathOfQuiverPath (C := C.Carrier)
          (a := unaryVertex (diagTwoVertex a)) (b := unaryVertex (diagTwoVertex b))
          (diagTwoEdge f')).symm)
  have hbridge : HEq ((eval₂Unary D).map₂ ((diag₂.map (forget₂Unary.map F)).map₂
      (quotToFreeTwo₂ (Quot.mk _ e)))) (liftSesExpr (forget₂Unary.map F ≫ unaryToForget₂ D) e) :=
    strictSesqui_congr_map₂ (eval₂Unary_comp_diag₂_eq F) (Quot.mk _ e)
  have hD : HEq (eqToHom hdom.symm ≫ (eval₂Unary D).map₂ ((diag₂.map (forget₂Unary.map F)).map₂
      (quotToFreeTwo₂ (Quot.mk _ e))) ≫ eqToHom hcod) (evalDNorm F e) :=
    (eqToHom_comp_heq _ _ _).trans (hbridge.trans (eqToHom_comp_heq _ _ _).symm)
  have hC : HEq (eqToHom (pathComp_composablePathOfQuiverPath (C := C.Carrier)
        (a := unaryVertex (diagTwoVertex a)) (b := unaryVertex (diagTwoVertex b))
        (diagTwoEdge f)) ≫
      (eval₂Unary C).map₂ (quotToFreeTwo₂ (Quot.mk _ e)) ≫
      eqToHom (pathComp_composablePathOfQuiverPath (C := C.Carrier)
        (a := unaryVertex (diagTwoVertex a)) (b := unaryVertex (diagTwoVertex b))
        (diagTwoEdge f')).symm) (evalCNorm e) :=
    (eqToHom_comp_heq _ _ _).trans ((strictSesqui_congr_map₂
      (descendTwo_spec (forget₂Unary.obj C) (liftSes (unaryToForget₂ C))) (Quot.mk _ e)).trans
      (eqToHom_comp_heq _ _ _).symm)
  have hlhs : eqToHom hdom.symm ≫ (eval₂Unary D).map₂ ((diag₂.map (forget₂Unary.map F)).map₂
        (quotToFreeTwo₂ (Quot.mk _ e))) ≫ eqToHom hcod ≫
        compositorInterchanger F (unaryPath (diagTwoEdge f')) =
      evalDNorm F e ≫ laxPathComp F (unaryPath (diagTwoEdge f')) :=
    (congrArg (eqToHom hdom.symm ≫ ·) (Category.assoc _ _ _).symm).trans
      ((Category.assoc _ _ _).symm.trans (eq_of_heq (comp_heq rfl rfl rfl hD HEq.rfl)))
  have hrhs : compositorInterchanger F (unaryPath (diagTwoEdge f)) ≫
        F.map₂ (eqToHom (pathComp_composablePathOfQuiverPath (C := C.Carrier)
            (a := unaryVertex (diagTwoVertex a)) (b := unaryVertex (diagTwoVertex b))
            (diagTwoEdge f)) ≫
          (eval₂Unary C).map₂ (quotToFreeTwo₂ (Quot.mk _ e)) ≫
          eqToHom (pathComp_composablePathOfQuiverPath (C := C.Carrier)
            (a := unaryVertex (diagTwoVertex a)) (b := unaryVertex (diagTwoVertex b))
            (diagTwoEdge f')).symm) =
      laxPathComp F (unaryPath (diagTwoEdge f)) ≫ F.map₂ (evalCNorm e) :=
    eq_of_heq (comp_heq rfl rfl rfl HEq.rfl (heq_map₂ F rfl rfl hC))
  exact hlhs.trans ((liftSesExpr_interchanger_law F e).trans hrhs.symm)

private lemma unary_cod_eqToHom_cancel {C D : LaxCat₂.{u}} (F : C ⟶ D) {a b : C}
    {g : a ⟶ b} {u : F.obj a ⟶ F.obj b} {q : ComposablePath C a b} (hq : q = .single g)
    (h₁ : u = mapPathComp F q) (h₂ : pathComp q = g) (h₃ : u = F.map g) :
    eqToHom h₁ ≫ compositorInterchanger F q ≫ eqToHom (congrArg F.map h₂) = eqToHom h₃ := by
  subst hq; simp [laxPathComp_single]

private lemma unary_rhs_eqToHom_cancel {C D : LaxCat₂.{u}} (F : C ⟶ D) {a b : C}
    {u v w g : a ⟶ b} (α : u ⟶ v) (h₁ : v = w) (h₂ : w = g) (h₃ : v = g) :
    F.map₂ (α ≫ eqToHom h₁) ≫ eqToHom (congrArg F.map h₂) = F.map₂ (α ≫ eqToHom h₃) := by
  cases h₁; cases h₂; simp

private lemma unary_reassoc_finish {C D : LaxCat₂.{u}} (F : C ⟶ D) {a b : C}
    {q₀ q₁ : ComposablePath C a b} {g : a ⟶ b} {u₀ v₀ : F.obj a ⟶ F.obj b} {w₀ w₁ : a ⟶ b}
    (h₁ : u₀ = mapPathComp F q₀) (h₂ : v₀ = mapPathComp F q₁) (hcod : v₀ = F.map g)
    (hcpath : q₁ = .single g) (hg_eq : pathComp q₁ = g)
    (hw₀ : pathComp q₀ = w₀) (hw₁ : w₁ = pathComp q₁) (hw₁g : w₁ = g)
    (M : u₀ ⟶ v₀) (N : w₀ ⟶ w₁)
    (hgen : eqToHom h₁.symm ≫ M ≫ eqToHom h₂ ≫ compositorInterchanger F q₁ =
      compositorInterchanger F q₀ ≫ F.map₂ (eqToHom hw₀ ≫ N ≫ eqToHom hw₁)) :
    eqToHom h₁.symm ≫ M ≫ eqToHom hcod =
      laxBox F q₀ (eqToHom hw₀ ≫ N ≫ eqToHom hw₁g) := by
  have hlhs : eqToHom h₁.symm ≫ M ≫ eqToHom hcod =
      (eqToHom h₁.symm ≫ M ≫ eqToHom h₂ ≫ compositorInterchanger F q₁) ≫
        eqToHom (congrArg F.map hg_eq) := by
    rw [Category.assoc, Category.assoc, Category.assoc,
      unary_cod_eqToHom_cancel F hcpath h₂ hg_eq hcod]
  have hrhs : (compositorInterchanger F q₀ ≫
          F.map₂ (eqToHom hw₀ ≫ N ≫ eqToHom hw₁)) ≫
        eqToHom (congrArg F.map hg_eq) =
      laxBox F q₀ (eqToHom hw₀ ≫ N ≫ eqToHom hw₁g) := by
    rw [Category.assoc, ← Category.assoc (eqToHom hw₀) N (eqToHom hw₁),
      unary_rhs_eqToHom_cancel F (eqToHom hw₀ ≫ N) hw₁ hg_eq hw₁g, Category.assoc,
      laxBox_apply, compositorInterchanger_apply]
  exact hlhs.trans ((congrArg (· ≫ eqToHom (congrArg F.map hg_eq)) hgen).trans hrhs)

/-- Unary-codomain specialization of `eval₂Unary_map_diag₂_forget₂Unary`: when `f'` is a
singleton `genPath (Cell₁.ofHom g)`, evaluating through `F` in `D` equals composing in `C` and
wrapping in `laxBox F p (eval_C d)`. -/
theorem eval₂Unary_map_diag₂_forget₂Unary_unary {C D : LaxCat₂.{u}} (F : C ⟶ D)
    {a₀ b₀ : C}
    (p₀ : (forget₁Obj (Cat.of C)).freeObj a₀ ⟶ (forget₁Obj (Cat.of C)).freeObj b₀)
    (g : a₀ ⟶ b₀)
    (d : (forget₂Unary.obj C).freeTwoHom p₀ ⟶
      (forget₂Unary.obj C).freeTwoHom ((forget₁Obj (Cat.of C)).genPath (Cell₁.ofHom g))) :
    let f : (forget₂Unary.obj C).freeTwoObj a₀ ⟶ (forget₂Unary.obj C).freeTwoObj b₀ :=
      (forget₂Unary.obj C).freeTwoHom p₀
    let f' : (forget₂Unary.obj C).freeTwoObj a₀ ⟶ (forget₂Unary.obj C).freeTwoObj b₀ :=
      (forget₂Unary.obj C).freeTwoHom ((forget₁Obj (Cat.of C)).genPath (Cell₁.ofHom g))
    let hdom : (eval₂Unary D).map ((diag₂.map (forget₂Unary.map F)).map f) =
        mapPathComp F (composablePathOfQuiverPath p₀) := eval₂Unary_map_diag₂ F f
    let hcod : (eval₂Unary D).map ((diag₂.map (forget₂Unary.map F)).map f') = F.map g :=
      (eval₂Unary_map_diag₂ F f').trans
        (by erw [composablePathOfQuiverPath_genPath, mapPathComp_single]; rfl)
    eqToHom hdom.symm ≫ (eval₂Unary D).map₂ ((diag₂.map (forget₂Unary.map F)).map₂ d) ≫
        eqToHom hcod =
      laxBox F (composablePathOfQuiverPath p₀)
        (eqToHom (pathComp_composablePathOfQuiverPath p₀) ≫ (eval₂Unary C).map₂ d ≫
          eqToHom (evalPath₁_gen g)) := by
  intro f f' hdom hcod
  have hcpath : composablePathOfQuiverPath ((forget₁Obj (Cat.of C)).genPath (Cell₁.ofHom g)) =
      .single g := composablePathOfQuiverPath_genPath g
  have hg_eq : pathComp (composablePathOfQuiverPath
      ((forget₁Obj (Cat.of C)).genPath (Cell₁.ofHom g))) = g := by
    erw [hcpath, pathComp_single]
  exact unary_reassoc_finish F hdom (eval₂Unary_map_diag₂ F f') hcod hcpath hg_eq
    (pathComp_composablePathOfQuiverPath p₀)
    (pathComp_composablePathOfQuiverPath
      ((forget₁Obj (Cat.of C)).genPath (Cell₁.ofHom g))).symm
    (evalPath₁_gen g)
    ((eval₂Unary D).map₂ ((diag₂.map (forget₂Unary.map F)).map₂ d)) ((eval₂Unary C).map₂ d)
    (eval₂Unary_map_diag₂_forget₂Unary F d)

/-- Composition compatibility `\eqref{composite interchangers}` for `θ^(F ≫ G)`. -/
theorem compositorInterchanger_comp {C D E : LaxCat₂.{u}} (F : C ⟶ D) (G : D ⟶ E)
    {a b : C} (p : ComposablePath C a b) :
    compositorInterchanger (F ≫ G) p =
      eqToHom (mapPathComp_mapLax F G p).symm ≫ compositorInterchanger G (p.mapLax F) ≫
        eqToHom (congrArg G.map (pathComp_mapLax F p)) ≫ G.map₂ (compositorInterchanger F p) :=
  laxPathComp_comp F G p

/-- Naturality of the oplax interchanger `\eqref{interchanger naturality}` with respect to an
oplax transformation `α : Lax.OplaxTrans F G`. -/
theorem compositorInterchanger_naturality {C D : LaxCat₂.{u}} {F G : C ⟶ D}
    (α : Lax.OplaxTrans F G) {a b : C} (p : ComposablePath C a b) :
    (compositorInterchanger F p ·₂ 𝟙 (α.app b)) ≫ α.naturality (pathComp p) =
      oplaxTransPathNat α p ≫ (𝟙 (α.app a) ·₂ compositorInterchanger G p) :=
  oplaxTrans_laxPathComp_compat α p

/-- Automatic stratification for `compositorInterchanger`: every mask partition of a
stratified diagram yields the same evaluation as sliding across `θ^F`. -/
theorem compositorInterchanger_stratified_sliding {C D : LaxCat₂.{u}} (F : C ⟶ D)
    {a b : C} {p p' : ComposablePath C a b} (mask : List Bool) (S : StratifiedDiagram C p p') :
    evalStratifiedByMask F mask S = compositorInterchanger F p ≫ F.map₂ (stratifiedComp S) ∧
      evalStratifiedByMask F mask S = mapStratifiedComp F S ≫ compositorInterchanger F p' := by
  refine ⟨stratified_independent_sliding F mask S, ?_⟩
  rw [stratified_independent_sliding, compositorInterchanger]
  exact laxPathComp_stratified_naturality F S

/-- Concrete non-degenerate witness on `NatLeTwoCat` and `natSqLaxFunctor`: `θ^F` at `[1, 1]`
maps between distinct $1$-cells (`2 ≠ 4`), and `forget₂Unary.map natSqLaxFunctor` acts
non-trivially on a $2$-cell generator of length $2$ with unary codomain `3 ↦ 9`. -/
theorem natSq_compositorInterchanger_nontrivial :
    let Cnat : LaxCat₂.{0} := LaxCat₂.of NatLeTwoCat
    let F : Cnat ⟶ Cnat := natSqLaxFunctor
    let e1 : NatLeTwoCat.pt ⟶ NatLeTwoCat.pt := (1 : Nat)
    let p : ComposablePath NatLeTwoCat .pt .pt := ComposablePath.pair (C := NatLeTwoCat) e1 e1
    mapPathComp F p ≠ F.map (pathComp p) ∧
      ∃ c : UnaryCell₂ NatLeTwoCat,
        evalPath₁ c.dom₁ = (2 : Nat) ∧ c.cod₁ = (3 : Nat) ∧
        evalPath₁ ((forget₂Unary.map F).map₂ c).dom₁ = (2 : Nat) ∧
        ((forget₂Unary.map F).map₂ c).cod₁ = (9 : Nat) ∧
        Nonempty (mapPathComp F (composablePathOfQuiverPath c.dom₁) ⟶
          F.map (pathComp (composablePathOfQuiverPath c.dom₁))) := by
  intro Cnat F e1 p
  have hne : mapPathComp F p ≠ F.map (pathComp p) := by
    intro hc; change (1 * 1 + 1 * 1 : Nat) = (1 + 1) * (1 + 1) at hc; omega
  let g1 : (forget₁Obj (Cat.of NatLeTwoCat)).freeObj .pt ⟶
      (forget₁Obj (Cat.of NatLeTwoCat)).freeObj .pt :=
    (forget₁Obj (Cat.of NatLeTwoCat)).genPath (Cell₁.ofHom e1)
  let dom₁ := g1 ≫ g1
  have hev : evalPath₁ dom₁ = (2 : Nat) := by
    dsimp only [dom₁, g1]; erw [evalPath₁_comp, evalPath₁_gen]; rfl
  let c : UnaryCell₂ NatLeTwoCat :=
    { dom₀ := .pt, cod₀ := .pt, dom₁ := dom₁, cod₁ := (3 : Nat), cell := eqToHom hev ≫ ⟨by decide⟩ }
  refine ⟨hne, c, hev, rfl, ?_, rfl, ⟨compositorInterchanger F (composablePathOfQuiverPath c.dom₁)⟩⟩
  change evalPath₁ (freeMap (laxFunctorToOneComputadHom F) (g1 ≫ g1)) = (2 : Nat)
  erw [freeMap_comp_hom, freeMap_laxFunctorToOneComputadHom_genPath, evalPath₁_comp, evalPath₁_gen]
  rfl

end OplaxInterchanger

end Papers.arxiv_2203_08783

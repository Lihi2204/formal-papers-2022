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

public import Papers.arxiv_2203_08783.FreeGraySyntax

/-!
# Forgetful Functor `forgetGray`, Unit Component `coneGrayApp`, and Expression Interpretation

Formalizes the forgetful functor `forgetGray : CatGray ⥤ CtdGray`, the unit component
`coneGrayApp`, generator transport (`transportCell₃`), and the interpretation `liftGrayExpr` of
separated surface-diagram expressions (`* = Gray`, Section 3 of Edward Morehouse's
*"$2$-Categories from a Gray Perspective"*, `arXiv:2203.08783v1`, CC BY 4.0) under standard
Lean axioms.

## Source correspondence

Formalizes `forgetGray`, `coneGrayApp`, and `liftGrayExpr` in
`content/parts/diagram_semantics.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_08783

open CategoryTheory
open scoped CategoryTheory.Sesquicategory CategoryTheory.BoxCategory

universe u


/-! ## Forgetful Functor `forgetGray`, Cone, Universal Lift `liftGray`, and Adjunction -/

/-- Evaluate a formal ordered string-diagram $2$-cell `δ` in `FreeSesqui (forgetSesObj ...)` to a
$2$-cell `evalPath₁ d₁ ⟶ evalPath₁ c₁` in `C` via `evalSes`. -/
def evalSes₂ {C : Type u} [Sesquicategory.{u, u} C] {a b : C}
    {d₁ c₁ : (forget₁Obj (Cat.of C)).freeObj a ⟶ (forget₁Obj (Cat.of C)).freeObj b}
    (δ : (forgetSesObj (SesquiCat.of C)).freeHom d₁ ⟶
      (forgetSesObj (SesquiCat.of C)).freeHom c₁) : evalPath₁ d₁ ⟶ evalPath₁ c₁ :=
  (evalSes.app (SesquiCat.of C)).map₂ δ

/-- Naturality of `evalSes₂` with respect to strict sesquifunctors via `freeMap₂`. -/
lemma evalSes₂_freeMap₂ {C D : CatSes.{u}} (F : C ⟶ D) {a b : C}
    {d₁ c₁ : (forget₁Obj (Cat.of C)).freeObj a ⟶ (forget₁Obj (Cat.of C)).freeObj b}
    (δ : (forgetSesObj C).freeHom d₁ ⟶ (forgetSesObj C).freeHom c₁) :
    evalSes₂ (C := D) (a := F.toFunctor.obj a) (b := F.toFunctor.obj b)
        (freeMap₂ (forgetSes.map F) δ) =
      eqToHom (evalPath₁_naturality F.toFunctor d₁) ≫
        F.map₂ (evalSes₂ δ) ≫ eqToHom (evalPath₁_naturality F.toFunctor c₁).symm := by
  have hnat := strictSesqui_congr_map₂ (evalSes.naturality F) δ
  have hev := strictSesqui_map₂_heq (evalSes.app D) rfl rfl
    (heq_of_eq (diagSes_map_hom (forgetSes.map F) d₁).symm)
    (heq_of_eq (diagSes_map_hom (forgetSes.map F) c₁).symm)
    (eqToHom_comp_heq (diagSes_map_hom (forgetSes.map F) d₁).symm
      (diagSes_map_hom (forgetSes.map F) c₁) ((diagSes.map (forgetSes.map F)).map₂ δ))
  exact eq_of_heq ((hev.trans hnat).trans (eqToHom_comp_heq _ _ _).symm)

/-- Bundled $3$-generator `(dom₀, cod₀, dom₁, cod₁, dom₂, cod₂, cell)` of `forgetGray.obj C`. -/
@[ext]
structure ForgetCell₃ (C : Type u) [OplaxGrayCategory.{u, u, u} C] where
  /-- Domain $0$-cell in `C`. -/
  dom₀ : C
  /-- Codomain $0$-cell in `C`. -/
  cod₀ : C
  /-- Formal $1$-cell path boundary for the $1$-domain. -/
  dom₁ : (forget₁Obj (Cat.of C)).freeObj dom₀ ⟶ (forget₁Obj (Cat.of C)).freeObj cod₀
  /-- Formal $1$-cell path boundary for the $1$-codomain. -/
  cod₁ : (forget₁Obj (Cat.of C)).freeObj dom₀ ⟶ (forget₁Obj (Cat.of C)).freeObj cod₀
  /-- Formal ordered string-diagram $2$-cell boundary for the $2$-domain. -/
  dom₂ : (forgetSesObj (SesquiCat.of C)).freeHom dom₁ ⟶
    (forgetSesObj (SesquiCat.of C)).freeHom cod₁
  /-- Formal ordered string-diagram $2$-cell boundary for the $2$-codomain. -/
  cod₂ : (forgetSesObj (SesquiCat.of C)).freeHom dom₁ ⟶
    (forgetSesObj (SesquiCat.of C)).freeHom cod₁
  /-- Underlying $3$-cell in `C` between the evaluated $2$-cell boundaries. -/
  cell : evalSes₂ dom₂ ⟶ evalSes₂ cod₂

lemma evalSes₂_ofCell {C : Type u} [Sesquicategory.{u, u} C] {a b : C} {f f' : a ⟶ b}
    (α : f ⟶ f') :
    evalSes₂ (a := a) (b := b)
        (freeSesquiGen (G := forgetSesObj (SesquiCat.of C)) (ForgetCell₂.ofCell α)) =
      eqToHom (evalPath₁_gen f) ≫ α ≫ eqToHom (evalPath₁_gen f').symm :=
  eq_of_heq (whisker_eqToHom_heq rfl rfl _ _ (ForgetCell₂.ofCell α).cell)

/-- Embed an actual $3$-cell `Γ : α ⟶ α'` of `C` into `ForgetCell₃ C` via singleton diagrams. -/
def ForgetCell₃.ofCell {C : Type u} [OplaxGrayCategory.{u, u, u} C] {a b : C} {f f' : a ⟶ b}
    {α α' : f ⟶ f'} (Γ : α ⟶ α') : ForgetCell₃ C :=
  let h₁ : evalPath₁ (a := a) (b := b)
      ((forget₁Obj (Cat.of C)).genPath (Cell₁.ofHom f)) = f := evalPath₁_gen f
  let h₁' : evalPath₁ (a := a) (b := b)
      ((forget₁Obj (Cat.of C)).genPath (Cell₁.ofHom f')) = f' := evalPath₁_gen f'
  { dom₀ := a
    cod₀ := b
    dom₁ := (forget₁Obj (Cat.of C)).genPath (Cell₁.ofHom f)
    cod₁ := (forget₁Obj (Cat.of C)).genPath (Cell₁.ofHom f')
    dom₂ := freeSesquiGen (G := forgetSesObj (SesquiCat.of C)) (ForgetCell₂.ofCell α)
    cod₂ := freeSesquiGen (G := forgetSesObj (SesquiCat.of C)) (ForgetCell₂.ofCell α')
    cell := eqToHom (evalSes₂_ofCell α) ≫
      (𝟙 (eqToHom h₁) ·₃ (Γ ·₃ 𝟙 (eqToHom h₁'.symm))) ≫
      eqToHom (evalSes₂_ofCell α').symm }

/-- Object mapping of `forgetGray : CatGray ⥤ CtdGray`. -/
abbrev forgetGrayObj (C : CatGray.{u}) : CtdGray.{u} :=
  { toSesquiComputad := forgetSesObj C.toSesquiCat, Gen₃ := ForgetCell₃ C,
    src₃ := ForgetCell₃.dom₀, tgt₃ := ForgetCell₃.cod₀, dom₁₃ := ForgetCell₃.dom₁,
    cod₁₃ := ForgetCell₃.cod₁, dom₃ := ForgetCell₃.dom₂, cod₃ := ForgetCell₃.cod₂ }

lemma freeMap₂_comp_heq {G H K : CtdSes.{u}} (φ : G ⟶ H) (ψ : H ⟶ K) {a b : G.Gen₀}
    {p q : G.toOneComputad.freeObj a ⟶ G.toOneComputad.freeObj b}
    (δ : G.freeHom p ⟶ G.freeHom q) :
    HEq (freeMap₂ (φ ≫ ψ) δ) (freeMap₂ ψ (freeMap₂ φ δ)) :=
  (eqToHom_comp_heq _ _ _).trans <| (strictSesqui_congr_map₂ (diagSes.map_comp φ ψ) δ).trans <|
    (strictSesqui_map₂_heq (diagSes.map ψ) rfl rfl (heq_of_eq (diagSes_map_hom φ p))
      (heq_of_eq (diagSes_map_hom φ q)) (eqToHom_comp_heq _ _ _).symm).trans
    (eqToHom_comp_heq _ _ _).symm

/-- Map on bundled $3$-generators `ForgetCell₃` induced by a strict Gray-functor `F`. -/
def forgetGrayMap₃ {C D : CatGray.{u}} (F : C ⟶ D) (c : ForgetCell₃ C) : ForgetCell₃ D where
  dom₀ := F.toFunctor.obj c.dom₀
  cod₀ := F.toFunctor.obj c.cod₀
  dom₁ := freeMap (forgetSes.map F.toStrictSesquiFunctor).toOneComputadHom c.dom₁
  cod₁ := freeMap (forgetSes.map F.toStrictSesquiFunctor).toOneComputadHom c.cod₁
  dom₂ := freeMap₂ (forgetSes.map F.toStrictSesquiFunctor) c.dom₂
  cod₂ := freeMap₂ (forgetSes.map F.toStrictSesquiFunctor) c.cod₂
  cell := eqToHom (evalSes₂_freeMap₂ F.toStrictSesquiFunctor c.dom₂) ≫
    (𝟙 (eqToHom (evalPath₁_naturality F.toFunctor c.dom₁)) ·₃
      (F.map₃ c.cell ·₃ 𝟙 (eqToHom (evalPath₁_naturality F.toFunctor c.cod₁).symm))) ≫
    eqToHom (evalSes₂_freeMap₂ F.toStrictSesquiFunctor c.cod₂).symm

lemma forgetGrayMap₃_cell {C D : CatGray.{u}} (F : C ⟶ D) (c : ForgetCell₃ C) :
    (forgetGrayMap₃ F c).cell =
      eqToHom (evalSes₂_freeMap₂ F.toStrictSesquiFunctor c.dom₂) ≫
        (𝟙 (eqToHom (evalPath₁_naturality F.toFunctor c.dom₁)) ·₃
          (F.map₃ c.cell ·₃ 𝟙 (eqToHom (evalPath₁_naturality F.toFunctor c.cod₁).symm))) ≫
        eqToHom (evalSes₂_freeMap₂ F.toStrictSesquiFunctor c.cod₂).symm := rfl

lemma forgetGrayMap₃_id (C : CatGray.{u}) (c : ForgetCell₃ C) :
    forgetGrayMap₃ (𝟙 C : C ⟶ C) c = c := by
  have hf₂ : forgetSes.map (𝟙 C : C ⟶ C).toStrictSesquiFunctor =
      𝟙 (forgetSes.obj C.toSesquiCat) := forgetSes.map_id C.toSesquiCat
  have hf₁ : (forgetSes.map (𝟙 C : C ⟶ C).toStrictSesquiFunctor).toOneComputadHom =
      𝟙 (forgetSes.obj C.toSesquiCat).toOneComputad :=
    congrArg SesquiComputadHom.toOneComputadHom hf₂
  refine ForgetCell₃.ext rfl rfl ?_ ?_ ?_ ?_ ?_
  · change HEq (freeMap (forgetSes.map (𝟙 C : C ⟶ C).toStrictSesquiFunctor).toOneComputadHom
        c.dom₁) c.dom₁
    rw [hf₁, freeMap_id]; rfl
  · change HEq (freeMap (forgetSes.map (𝟙 C : C ⟶ C).toStrictSesquiFunctor).toOneComputadHom
        c.cod₁) c.cod₁
    rw [hf₁, freeMap_id]; rfl
  · change HEq (freeMap₂ (forgetSes.map (𝟙 C : C ⟶ C).toStrictSesquiFunctor) c.dom₂) c.dom₂
    rw [hf₂]; exact (eqToHom_comp_heq _ _ _).trans (strictSesqui_congr_map₂ (diagSes.map_id _) _)
  · change HEq (freeMap₂ (forgetSes.map (𝟙 C : C ⟶ C).toStrictSesquiFunctor) c.cod₂) c.cod₂
    rw [hf₂]; exact (eqToHom_comp_heq _ _ _).trans (strictSesqui_congr_map₂ (diagSes.map_id _) _)
  · exact eqToHom_hComp₃_id_heq (evalPath₁_naturality (𝟙 C : C ⟶ C).toFunctor c.dom₁)
      (evalPath₁_naturality (𝟙 C : C ⟶ C).toFunctor c.cod₁).symm
      (evalSes₂_freeMap₂ (𝟙 C : C ⟶ C).toStrictSesquiFunctor c.dom₂)
      (evalSes₂_freeMap₂ (𝟙 C : C ⟶ C).toStrictSesquiFunctor c.cod₂) c.cell

lemma forgetGrayMap₃_comp {C D E : CatGray.{u}} (F : C ⟶ D) (G : D ⟶ E)
    (c : ForgetCell₃ C) :
    forgetGrayMap₃ (F ≫ G) c = forgetGrayMap₃ G (forgetGrayMap₃ F c) := by
  let φ := forgetSes.map F.toStrictSesquiFunctor
  let ψ := forgetSes.map G.toStrictSesquiFunctor
  have hf₂ : forgetSes.map (F ≫ G).toStrictSesquiFunctor = φ ≫ ψ :=
    forgetSes.map_comp F.toStrictSesquiFunctor G.toStrictSesquiFunctor
  have hf₁ : @Eq ((forgetSes.obj C.toSesquiCat).toOneComputad ⟶
        (forgetSes.obj E.toSesquiCat).toOneComputad)
      (forgetSes.map (F ≫ G).toStrictSesquiFunctor).toOneComputadHom
      ((φ.toOneComputadHom : (forgetSes.obj C.toSesquiCat).toOneComputad ⟶
          (forgetSes.obj D.toSesquiCat).toOneComputad) ≫ ψ.toOneComputadHom) :=
    congrArg SesquiComputadHom.toOneComputadHom hf₂
  refine ForgetCell₃.ext rfl rfl ?_ ?_ ?_ ?_ ?_
  · change HEq (freeMap (forgetSes.map (F ≫ G).toStrictSesquiFunctor).toOneComputadHom c.dom₁)
        (freeMap ψ.toOneComputadHom (freeMap φ.toOneComputadHom c.dom₁))
    rw [hf₁, freeMap_comp]; rfl
  · change HEq (freeMap (forgetSes.map (F ≫ G).toStrictSesquiFunctor).toOneComputadHom c.cod₁)
        (freeMap ψ.toOneComputadHom (freeMap φ.toOneComputadHom c.cod₁))
    rw [hf₁, freeMap_comp]; rfl
  · change HEq (freeMap₂ (forgetSes.map (F ≫ G).toStrictSesquiFunctor) c.dom₂)
        (freeMap₂ ψ (freeMap₂ φ c.dom₂))
    rw [hf₂]; exact freeMap₂_comp_heq φ ψ c.dom₂
  · change HEq (freeMap₂ (forgetSes.map (F ≫ G).toStrictSesquiFunctor) c.cod₂)
        (freeMap₂ ψ (freeMap₂ φ c.cod₂))
    rw [hf₂]; exact freeMap₂_comp_heq φ ψ c.cod₂
  · refine HEq.trans (eqToHom_hComp₃_id_heq (evalPath₁_naturality (F ≫ G).toFunctor c.dom₁)
        (evalPath₁_naturality (F ≫ G).toFunctor c.cod₁).symm
        (evalSes₂_freeMap₂ (F ≫ G).toStrictSesquiFunctor c.dom₂)
        (evalSes₂_freeMap₂ (F ≫ G).toStrictSesquiFunctor c.cod₂) ((F ≫ G).map₃ c.cell)) ?_
    rw [catGray_comp_map₃]; dsimp only [forgetGrayMap₃]
    refine HEq.trans (strictGray_map₃_heq G rfl rfl
        (heq_of_eq (evalPath₁_naturality F.toFunctor c.dom₁)).symm
        (heq_of_eq (evalPath₁_naturality F.toFunctor c.cod₁)).symm
        ((heq_of_eq (evalSes₂_freeMap₂ F.toStrictSesquiFunctor c.dom₂)).trans
          (eqToHom_comp_heq _ _ _)).symm
        ((heq_of_eq (evalSes₂_freeMap₂ F.toStrictSesquiFunctor c.cod₂)).trans
          (eqToHom_comp_heq _ _ _)).symm
        (eqToHom_hComp₃_id_heq (evalPath₁_naturality F.toFunctor c.dom₁)
          (evalPath₁_naturality F.toFunctor c.cod₁).symm
          (evalSes₂_freeMap₂ F.toStrictSesquiFunctor c.dom₂)
          (evalSes₂_freeMap₂ F.toStrictSesquiFunctor c.cod₂) (F.map₃ c.cell)).symm) ?_
    exact (eqToHom_hComp₃_id_heq (evalPath₁_naturality G.toFunctor _)
        (evalPath₁_naturality G.toFunctor _).symm
        (evalSes₂_freeMap₂ G.toStrictSesquiFunctor _)
        (evalSes₂_freeMap₂ G.toStrictSesquiFunctor _) _).symm

/-- The **forgetful functor** `forgetGray : CatGray ⥤ CtdGray`. -/
@[implicit_reducible]
def forgetGray : CatGray.{u} ⥤ CtdGray.{u} where
  obj := forgetGrayObj
  map {C D} F :=
    { toSesquiComputadHom := forgetSes.map F.toStrictSesquiFunctor
      map₃ := forgetGrayMap₃ F
      map_src₃ := fun _ => rfl, map_tgt₃ := fun _ => rfl
      map_dom₁₃ := fun _ => by
        dsimp only [forgetGrayObj, forgetGrayMap₃]; rw [← freeMap_def]
        erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      map_cod₁₃ := fun _ => by
        dsimp only [forgetGrayObj, forgetGrayMap₃]; rw [← freeMap_def]
        erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      map_dom₃ := fun _ => whisker_eqToHom_of_heq _ _ (eqToHom_comp_heq _ _ _).symm
      map_cod₃ := fun _ => whisker_eqToHom_of_heq _ _ (eqToHom_comp_heq _ _ _).symm }
  map_id C := GrayComputadHom.ext (forgetSes.map_id C.toSesquiCat)
    (funext fun c => forgetGrayMap₃_id C c)
  map_comp F G := GrayComputadHom.ext
    (forgetSes.map_comp F.toStrictSesquiFunctor G.toStrictSesquiFunctor)
    (funext fun c => forgetGrayMap₃_comp F G c)

@[simp] lemma forgetGray_obj (C : CatGray.{u}) : forgetGray.obj C = forgetGrayObj C := rfl

private lemma diagSes_map_comp_evalSes {G : CtdSes.{u}} {C : CatSes.{u}}
    (φ : G ⟶ forgetSesObj C) : diagSes.map φ ≫ evalSes.app C = liftSes φ := by
  apply liftSes_unique
  change coneSesApp G ≫
      forgetSes.map (liftSes (φ ≫ coneSesApp (forgetSesObj C)) ≫ liftSes (𝟙 (forgetSesObj C))) = φ
  rw [forgetSes.map_comp, ← Category.assoc]
  erw [liftSes_spec (φ ≫ coneSesApp (forgetSesObj C))]
  rw [Category.assoc]; erw [liftSes_spec (𝟙 (forgetSesObj C))]; exact Category.comp_id _

lemma coneGray_evalPath₁ {G : CtdGray.{u}} {a b : G.Gen₀}
    (p : G.toOneComputad.freeObj a ⟶ G.toOneComputad.freeObj b) :
    evalPath₁ (C := FreeGray G) (a := G.freeObj a) (b := G.freeObj b) (freeMap
      (coneSesApp G.toSesquiComputad ≫ forgetSes.map (toFreeGraySesqui G)).toOneComputadHom p) =
      G.freeHom p := by
  erw [evalPath₁_diag₁_map_eq_lift₁]
  have hcat := lift₁_unique
    (coneSesApp G.toSesquiComputad ≫ forgetSes.map (toFreeGraySesqui G)).toOneComputadHom
    (toFreeGraySesqui G).toFunctor.toCatHom rfl
  exact eq_of_heq (functor_map_heq_of_eq (congrArg Cat.Hom.toFunctor hcat).symm p)

lemma coneGray_evalSes₂ {G : CtdGray.{u}} {a b : G.Gen₀}
    {p q : G.toOneComputad.freeObj a ⟶ G.toOneComputad.freeObj b}
    (δ : G.toSesquiComputad.freeHom p ⟶ G.toSesquiComputad.freeHom q) :
    evalSes₂ (C := FreeGray G) (a := G.freeObj a) (b := G.freeObj b)
        (freeMap₂ (coneSesApp G.toSesquiComputad ≫ forgetSes.map (toFreeGraySesqui G)) δ) =
      eqToHom (coneGray_evalPath₁ p) ≫ G.freeCell₂ δ ≫ eqToHom (coneGray_evalPath₁ q).symm := by
  let ι := coneSesApp G.toSesquiComputad ≫ forgetSes.map (toFreeGraySesqui G)
  have hev : diagSes.map ι ≫ evalSes.app (diagGrayObj G).toSesquiCat = toFreeGraySesqui G :=
    (diagSes_map_comp_evalSes ι).trans (liftSes_unique ι (toFreeGraySesqui G) rfl).symm
  have h₁ := strictSesqui_map₂_heq (evalSes.app (diagGrayObj G).toSesquiCat) rfl rfl
    (heq_of_eq (diagSes_map_hom ι p).symm) (heq_of_eq (diagSes_map_hom ι q).symm)
    (eqToHom_comp_heq (diagSes_map_hom ι p).symm (diagSes_map_hom ι q) ((diagSes.map ι).map₂ δ))
  exact eq_of_heq ((h₁.trans (strictSesqui_congr_map₂ hev δ)).trans (eqToHom_comp_heq _ _ _).symm)

/-- Unit $3$-cell component of `coneGrayApp G` for $3$-generator `Γ`. -/
def coneGrayCellHom {G : CtdGray.{u}} (Γ : G.Gen₃) :
    evalSes₂ (C := FreeGray G) (a := G.freeObj (G.src₃ Γ)) (b := G.freeObj (G.tgt₃ Γ))
        (freeMap₂ (coneSesApp G.toSesquiComputad ≫ forgetSes.map (toFreeGraySesqui G))
          (G.dom₃ Γ)) ⟶
      evalSes₂ (C := FreeGray G) (a := G.freeObj (G.src₃ Γ)) (b := G.freeObj (G.tgt₃ Γ))
        (freeMap₂ (coneSesApp G.toSesquiComputad ≫ forgetSes.map (toFreeGraySesqui G))
          (G.cod₃ Γ)) :=
  eqToHom (coneGray_evalSes₂ (G.dom₃ Γ)) ≫
    (𝟙 (eqToHom (coneGray_evalPath₁ (G.dom₁₃ Γ))) ·₃
      (freeGrayGen Γ ·₃ 𝟙 (eqToHom (coneGray_evalPath₁ (G.cod₁₃ Γ)).symm))) ≫
    eqToHom (coneGray_evalSes₂ (G.cod₃ Γ)).symm

lemma coneGrayCellHom_def {G : CtdGray.{u}} (Γ : G.Gen₃) :
    coneGrayCellHom Γ =
      eqToHom (coneGray_evalSes₂ (G.dom₃ Γ)) ≫
        (𝟙 (eqToHom (coneGray_evalPath₁ (G.dom₁₃ Γ))) ·₃
          (freeGrayGen Γ ·₃ 𝟙 (eqToHom (coneGray_evalPath₁ (G.cod₁₃ Γ)).symm))) ≫
        eqToHom (coneGray_evalSes₂ (G.cod₃ Γ)).symm := rfl

/-- Unit component `coneGrayApp G : G ⟶ forgetGrayObj (diagGrayObj G)`. -/
def coneGrayApp (G : CtdGray.{u}) : G ⟶ forgetGrayObj (diagGrayObj G) where
  toSesquiComputadHom := coneSesApp G.toSesquiComputad ≫ forgetSes.map (toFreeGraySesqui G)
  map₃ Γ :=
    { dom₀ := G.freeObj (G.src₃ Γ), cod₀ := G.freeObj (G.tgt₃ Γ)
      dom₁ := freeMap
        (coneSesApp G.toSesquiComputad ≫ forgetSes.map (toFreeGraySesqui G)).toOneComputadHom
        (G.dom₁₃ Γ)
      cod₁ := freeMap
        (coneSesApp G.toSesquiComputad ≫ forgetSes.map (toFreeGraySesqui G)).toOneComputadHom
        (G.cod₁₃ Γ)
      dom₂ := freeMap₂ (coneSesApp G.toSesquiComputad ≫ forgetSes.map (toFreeGraySesqui G))
        (G.dom₃ Γ)
      cod₂ := freeMap₂ (coneSesApp G.toSesquiComputad ≫ forgetSes.map (toFreeGraySesqui G))
        (G.cod₃ Γ)
      cell := coneGrayCellHom Γ }
  map_src₃ := fun _ => rfl
  map_tgt₃ := fun _ => rfl
  map_dom₁₃ := fun _ => by
    rw [← freeMap_def]; erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  map_cod₁₃ := fun _ => by
    rw [← freeMap_def]; erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  map_dom₃ := fun _ => whisker_eqToHom_of_heq _ _ (eqToHom_comp_heq _ _ _).symm
  map_cod₃ := fun _ => whisker_eqToHom_of_heq _ _ (eqToHom_comp_heq _ _ _).symm

/-- Underlying strict sesquifunctor of `liftGray φ` on `FreeGray G`. -/
def liftGraySesqui {G : CtdGray.{u}} {C : CatGray.{u}} (φ : G ⟶ forgetGrayObj C) :
    (diagGrayObj G).toSesquiCat ⟶ C.toSesquiCat :=
  fromFreeGraySesqui G ≫ liftSes φ.toSesquiComputadHom

lemma liftGray_gen_heq_dom₁ {G : CtdGray.{u}} {C : CatGray.{u}} (φ : G ⟶ forgetGrayObj C)
    (Γ : G.Gen₃) :
    HEq (evalPath₁ (φ.map₃ Γ).dom₁) ((liftGraySesqui φ).toFunctor.map (G.freeHom (G.dom₁₃ Γ))) := by
  change HEq _ (liftPath₁ (C := C) φ.toOneComputadHom (G.dom₁₃ Γ))
  rw [← evalPath₁_diag₁_map_eq_lift₁, freeMap_def, φ.map_dom₁₃ Γ]
  rw [evalPath₁_comp, evalPath₁_comp, evalPath₁_eqToHom, evalPath₁_eqToHom]
  exact (eqToHom_comp_heq _ _ _).symm

lemma liftGray_gen_heq_cod₁ {G : CtdGray.{u}} {C : CatGray.{u}} (φ : G ⟶ forgetGrayObj C)
    (Γ : G.Gen₃) :
    HEq (evalPath₁ (φ.map₃ Γ).cod₁) ((liftGraySesqui φ).toFunctor.map (G.freeHom (G.cod₁₃ Γ))) := by
  change HEq _ (liftPath₁ (C := C) φ.toOneComputadHom (G.cod₁₃ Γ))
  rw [← evalPath₁_diag₁_map_eq_lift₁, freeMap_def, φ.map_cod₁₃ Γ]
  rw [evalPath₁_comp, evalPath₁_comp, evalPath₁_eqToHom, evalPath₁_eqToHom]
  exact (eqToHom_comp_heq _ _ _).symm

lemma liftGray_gen_heq_dom {G : CtdGray.{u}} {C : CatGray.{u}} (φ : G ⟶ forgetGrayObj C)
    (Γ : G.Gen₃) :
    HEq (evalSes₂ (φ.map₃ Γ).dom₂) ((liftGraySesqui φ).map₂ (G.freeCell₂ (G.dom₃ Γ))) :=
  (strictSesqui_map₂_heq (evalSes.app C.toSesquiCat) (φ.map_src₃ Γ).symm (φ.map_tgt₃ Γ).symm
    (by rw [diagSes_map_hom, φ.map_dom₁₃]; exact eqToHom_comp_heq _ _ _)
    (by rw [diagSes_map_hom, φ.map_cod₁₃]; exact eqToHom_comp_heq _ _ _)
    (heq_of_whisker_eqToHom (φ.map_dom₃ Γ))).symm.trans
    (strictSesqui_congr_map₂ (diagSes_map_comp_evalSes φ.toSesquiComputadHom) (G.dom₃ Γ))

lemma liftGray_gen_heq_cod {G : CtdGray.{u}} {C : CatGray.{u}} (φ : G ⟶ forgetGrayObj C)
    (Γ : G.Gen₃) :
    HEq (evalSes₂ (φ.map₃ Γ).cod₂) ((liftGraySesqui φ).map₂ (G.freeCell₂ (G.cod₃ Γ))) :=
  (strictSesqui_map₂_heq (evalSes.app C.toSesquiCat) (φ.map_src₃ Γ).symm (φ.map_tgt₃ Γ).symm
    (by rw [diagSes_map_hom, φ.map_dom₁₃]; exact eqToHom_comp_heq _ _ _)
    (by rw [diagSes_map_hom, φ.map_cod₁₃]; exact eqToHom_comp_heq _ _ _)
    (heq_of_whisker_eqToHom (φ.map_cod₃ Γ))).symm.trans
    (strictSesqui_congr_map₂ (diagSes_map_comp_evalSes φ.toSesquiComputadHom) (G.cod₃ Γ))

/-- Transport a $3$-cell in a box-category across equal $0$-cells and `HEq` $1$- and $2$-cells. -/
def transportCell₃ {C : Type u} [BoxCategory.{u, u, u} C]
    {a₁ b₁ a₂ b₂ : C} (ha : a₁ = a₂) (hb : b₁ = b₂)
    {f₁ g₁ : a₁ ⟶ b₁} {f₂ g₂ : a₂ ⟶ b₂} (hf : HEq f₁ f₂) (hg : HEq g₁ g₂)
    {α₁ β₁ : f₁ ⟶ g₁} {α₂ β₂ : f₂ ⟶ g₂} (hα : HEq α₁ α₂) (hβ : HEq β₁ β₂)
    (Γ : α₁ ⟶ β₁) : α₂ ⟶ β₂ := by
  cases ha; cases hb; cases hf; cases hg; cases hα; cases hβ; exact Γ

/-- Transporting a $3$-cell via `transportCell₃` preserves heterogeneous equality. -/
lemma transportCell₃_heq {C : Type u} [BoxCategory.{u, u, u} C]
    {a₁ b₁ a₂ b₂ : C} (ha : a₁ = a₂) (hb : b₁ = b₂)
    {f₁ g₁ : a₁ ⟶ b₁} {f₂ g₂ : a₂ ⟶ b₂} (hf : HEq f₁ f₂) (hg : HEq g₁ g₂)
    {α₁ β₁ : f₁ ⟶ g₁} {α₂ β₂ : f₂ ⟶ g₂} (hα : HEq α₁ α₂) (hβ : HEq β₁ β₂) (Γ : α₁ ⟶ β₁) :
    HEq (transportCell₃ ha hb hf hg hα hβ Γ) Γ := by
  cases ha; cases hb; cases hf; cases hg; cases hα; cases hβ; rfl

/-- Interpret separated surface-diagram expressions `GrayCellExpr G` into `C` along `φ`. -/
def liftGrayExpr {G : CtdGray.{u}} {C : CatGray.{u}} (φ : G ⟶ forgetGrayObj C) :
    ∀ {a b : FreeGray G} {f f' : a ⟶ b} {α α' : f ⟶ f'},
      GrayCellExpr G α α' → ((liftGraySesqui φ).map₂ α ⟶ (liftGraySesqui φ).map₂ α')
  | _, _, _, _, _, _, .gen Γ =>
    transportCell₃ (C := C) (φ.map_src₃ Γ) (φ.map_tgt₃ Γ)
      (liftGray_gen_heq_dom₁ φ Γ) (liftGray_gen_heq_cod₁ φ Γ)
      (liftGray_gen_heq_dom φ Γ) (liftGray_gen_heq_cod φ Γ) (φ.map₃ Γ).cell
  | _, _, _, _, _, _, .id α => 𝟙 ((liftGraySesqui φ).map₂ α)
  | _, _, _, _, _, _, .vcomp Γ Δ => liftGrayExpr φ Γ ≫ liftGrayExpr φ Δ
  | _, _, _, _, _, _, .hComp₃ Γ Δ =>
    eqToHom ((liftGraySesqui φ).map₂_comp _ _) ≫
      (liftGrayExpr φ Γ ·₃ liftGrayExpr φ Δ) ≫ eqToHom ((liftGraySesqui φ).map₂_comp _ _).symm
  | _, _, _, _, _, _, .whiskerLeft₃ f Φ =>
    eqToHom ((liftGraySesqui φ).map₂_whiskerLeft f _) ≫
      (𝟙 (eqToHom ((liftGraySesqui φ).toFunctor.map_comp f _)) ·₃
        (((liftGraySesqui φ).toFunctor.map f ◁₃ liftGrayExpr φ Φ) ·₃
          𝟙 (eqToHom ((liftGraySesqui φ).toFunctor.map_comp f _).symm))) ≫
      eqToHom ((liftGraySesqui φ).map₂_whiskerLeft f _).symm
  | _, _, _, _, _, _, .whiskerRight₃ Γ g =>
    eqToHom ((liftGraySesqui φ).map₂_whiskerRight _ g) ≫
      (𝟙 (eqToHom ((liftGraySesqui φ).toFunctor.map_comp _ g)) ·₃
        ((liftGrayExpr φ Γ ▷₃ (liftGraySesqui φ).toFunctor.map g) ·₃
          𝟙 (eqToHom ((liftGraySesqui φ).toFunctor.map_comp _ g).symm))) ≫
      eqToHom ((liftGraySesqui φ).map₂_whiskerRight _ g).symm
  | _, _, _, _, _, _, .interchange α β =>
    eqToHom ((liftGraySesqui φ).map₂_interchange_src α β) ≫
      (𝟙 (eqToHom ((liftGraySesqui φ).toFunctor.map_comp _ _)) ·₃
        (OplaxGrayCategory.interchange ((liftGraySesqui φ).map₂ α) ((liftGraySesqui φ).map₂ β) ·₃
          𝟙 (eqToHom ((liftGraySesqui φ).toFunctor.map_comp _ _).symm))) ≫
      eqToHom ((liftGraySesqui φ).map₂_interchange_tgt α β).symm
  | _, _, _, _, _, _, .eqToHom h => eqToHom (congrArg (liftGraySesqui φ).map₂ h)

@[simp] lemma liftGrayExpr_gen {G : CtdGray.{u}} {C : CatGray.{u}} (φ : G ⟶ forgetGrayObj C)
    (Γ : G.Gen₃) :
    liftGrayExpr φ (.gen Γ) =
      transportCell₃ (C := C) (φ.map_src₃ Γ) (φ.map_tgt₃ Γ)
        (liftGray_gen_heq_dom₁ φ Γ) (liftGray_gen_heq_cod₁ φ Γ)
        (liftGray_gen_heq_dom φ Γ) (liftGray_gen_heq_cod φ Γ) (φ.map₃ Γ).cell := rfl

@[simp] lemma liftGrayExpr_id {G : CtdGray.{u}} {C : CatGray.{u}} (φ : G ⟶ forgetGrayObj C)
    {a b : FreeGray G} {f f' : a ⟶ b} (α : f ⟶ f') :
    liftGrayExpr φ (.id α) = 𝟙 ((liftGraySesqui φ).map₂ α) := rfl

@[simp] lemma liftGrayExpr_vcomp {G : CtdGray.{u}} {C : CatGray.{u}} (φ : G ⟶ forgetGrayObj C)
    {a b : FreeGray G} {f f' : a ⟶ b} {α β γ : f ⟶ f'}
    (Γ : GrayCellExpr G α β) (Δ : GrayCellExpr G β γ) :
    liftGrayExpr φ (.vcomp Γ Δ) = liftGrayExpr φ Γ ≫ liftGrayExpr φ Δ := rfl

@[simp] lemma liftGrayExpr_hComp₃ {G : CtdGray.{u}} {C : CatGray.{u}} (φ : G ⟶ forgetGrayObj C)
    {a b : FreeGray G} {f f' f'' : a ⟶ b} {α α' : f ⟶ f'} {β β' : f' ⟶ f''}
    (Γ : GrayCellExpr G α α') (Δ : GrayCellExpr G β β') :
    liftGrayExpr φ (.hComp₃ Γ Δ) =
      eqToHom ((liftGraySesqui φ).map₂_comp α β) ≫
        (liftGrayExpr φ Γ ·₃ liftGrayExpr φ Δ) ≫
        eqToHom ((liftGraySesqui φ).map₂_comp α' β').symm := rfl

@[simp] lemma liftGrayExpr_whiskerLeft₃ {G : CtdGray.{u}} {C : CatGray.{u}}
    (φ : G ⟶ forgetGrayObj C) {a b c : FreeGray G} (f : a ⟶ b) {g g' : b ⟶ c} {γ γ' : g ⟶ g'}
    (Φ : GrayCellExpr G γ γ') :
    liftGrayExpr φ (.whiskerLeft₃ f Φ) =
      eqToHom ((liftGraySesqui φ).map₂_whiskerLeft f γ) ≫
        (𝟙 (eqToHom ((liftGraySesqui φ).toFunctor.map_comp f g)) ·₃
          (((liftGraySesqui φ).toFunctor.map f ◁₃ liftGrayExpr φ Φ) ·₃
            𝟙 (eqToHom ((liftGraySesqui φ).toFunctor.map_comp f g').symm))) ≫
        eqToHom ((liftGraySesqui φ).map₂_whiskerLeft f γ').symm := rfl

@[simp] lemma liftGrayExpr_whiskerRight₃ {G : CtdGray.{u}} {C : CatGray.{u}}
    (φ : G ⟶ forgetGrayObj C) {a b c : FreeGray G} {f f' : a ⟶ b} {α α' : f ⟶ f'}
    (Γ : GrayCellExpr G α α') (g : b ⟶ c) :
    liftGrayExpr φ (.whiskerRight₃ Γ g) =
      eqToHom ((liftGraySesqui φ).map₂_whiskerRight α g) ≫
        (𝟙 (eqToHom ((liftGraySesqui φ).toFunctor.map_comp f g)) ·₃
          ((liftGrayExpr φ Γ ▷₃ (liftGraySesqui φ).toFunctor.map g) ·₃
            𝟙 (eqToHom ((liftGraySesqui φ).toFunctor.map_comp f' g).symm))) ≫
        eqToHom ((liftGraySesqui φ).map₂_whiskerRight α' g).symm := rfl

@[simp] lemma liftGrayExpr_interchange {G : CtdGray.{u}} {C : CatGray.{u}}
    (φ : G ⟶ forgetGrayObj C) {a b c : FreeGray G} {f f' : a ⟶ b} {g g' : b ⟶ c}
    (α : f ⟶ f') (β : g ⟶ g') :
    liftGrayExpr φ (.interchange α β) =
      eqToHom ((liftGraySesqui φ).map₂_interchange_src α β) ≫
        (𝟙 (eqToHom ((liftGraySesqui φ).toFunctor.map_comp f g)) ·₃
          (OplaxGrayCategory.interchange ((liftGraySesqui φ).map₂ α)
            ((liftGraySesqui φ).map₂ β) ·₃
            𝟙 (eqToHom ((liftGraySesqui φ).toFunctor.map_comp f' g').symm))) ≫
        eqToHom ((liftGraySesqui φ).map₂_interchange_tgt α β).symm := rfl

@[simp] lemma liftGrayExpr_eqToHom {G : CtdGray.{u}} {C : CatGray.{u}} (φ : G ⟶ forgetGrayObj C)
    {a b : FreeGray G} {f f' : a ⟶ b} {α α' : f ⟶ f'} (h : α = α') :
    liftGrayExpr φ (.eqToHom h) = eqToHom (congrArg (liftGraySesqui φ).map₂ h) := rfl

end Papers.arxiv_2203_08783

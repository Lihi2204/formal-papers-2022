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

public import Papers.arxiv_2203_08783.SesquiComputads

/-!
# Free Sesquicategories and the Sesquicomputad Adjunction

Formalizes the forgetful functor `forgetSes : CatSes ⥤ CtdSes`, the universal lifting functor
`diagSes : CtdSes ⥤ CatSes` on free sesquicategories (`FreeSesqui`), the adjunction
`diagSes ⊣ forgetSes` (`diagSesAdjunction`), cone and evaluation maps (`coneSes`, `evalSes`), and
the left and right adjunction identities (`left_adj_lawSes`, `right_adj_lawSes`) from Section 3
(*Diagram Semantics*) of Edward Morehouse's *"$2$-Categories from a Gray Perspective"*
(`arXiv:2203.08783v1`, CC BY 4.0) under standard Lean axioms.

## Source correspondence

Formalizes the free sesquicategory adjunction `diag_ses ⊣ forget_ses`, unit `cone_ses`, counit
`eval_ses`, and triangle identities in
`content/parts/diagram_semantics.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_08783

open CategoryTheory
open scoped CategoryTheory.Sesquicategory

universe u

/-- Bundled $2$-generator `(dom₀, cod₀, dom₁, cod₁, cell)` of `forgetSes.obj C`: a pair of
parallel $1$-cell paths `dom₁, cod₁` in `diag₁.obj (forget₁.obj (Cat.of C))` together with a
$2$-cell in `C` between their evaluations under `evalPath₁`. -/
@[ext]
structure ForgetCell₂ (C : Type u) [Sesquicategory.{u, u} C] where
  /-- Domain $0$-cell in `C`. -/
  dom₀ : C
  /-- Codomain $0$-cell in `C`. -/
  cod₀ : C
  /-- Formal $1$-cell path boundary for the domain. -/
  dom₁ : (forget₁Obj (Cat.of C)).freeObj dom₀ ⟶ (forget₁Obj (Cat.of C)).freeObj cod₀
  /-- Formal $1$-cell path boundary for the codomain. -/
  cod₁ : (forget₁Obj (Cat.of C)).freeObj dom₀ ⟶ (forget₁Obj (Cat.of C)).freeObj cod₀
  /-- Underlying $2$-cell in `C` between the evaluated $1$-cell boundaries. -/
  cell : evalPath₁ dom₁ ⟶ evalPath₁ cod₁

/-- Embed an actual $2$-cell `η : f ⟶ f'` of `C` into `ForgetCell₂ C` via singleton paths. -/
def ForgetCell₂.ofCell {C : Type u} [Sesquicategory.{u, u} C] {a b : C} {f f' : a ⟶ b}
    (η : f ⟶ f') : ForgetCell₂ C where
  dom₀ := a
  cod₀ := b
  dom₁ := (forget₁Obj (Cat.of C)).genPath (Cell₁.ofHom f)
  cod₁ := (forget₁Obj (Cat.of C)).genPath (Cell₁.ofHom f')
  cell := eqToHom (evalPath₁_gen f) ≫ η ≫ eqToHom (evalPath₁_gen f').symm

/-- Object mapping of `forgetSes : CatSes ⥤ CtdSes`. -/
abbrev forgetSesObj (C : CatSes.{u}) : CtdSes.{u} :=
  { toOneComputad := forget₁Obj (Cat.of C)
    Gen₂ := ForgetCell₂ C
    src₂ := ForgetCell₂.dom₀
    tgt₂ := ForgetCell₂.cod₀
    dom₂ := ForgetCell₂.dom₁
    cod₂ := ForgetCell₂.cod₁ }

/-- The **forgetful functor** `forgetSes : CatSes ⥤ CtdSes`. -/
@[implicit_reducible]
def forgetSes : CatSes.{u} ⥤ CtdSes.{u} where
  obj := forgetSesObj
  map {C D} F :=
    { toOneComputadHom := forget₁.map F.toFunctor.toCatHom
      map₂ := fun c =>
        { dom₀ := F.toFunctor.obj c.dom₀
          cod₀ := F.toFunctor.obj c.cod₀
          dom₁ := freeMap (forget₁.map F.toFunctor.toCatHom) c.dom₁
          cod₁ := freeMap (forget₁.map F.toFunctor.toCatHom) c.cod₁
          cell :=
            eqToHom (evalPath₁_naturality F.toFunctor c.dom₁) ≫
              F.map₂ c.cell ≫
              eqToHom (evalPath₁_naturality F.toFunctor c.cod₁).symm }
      map_src₂ := fun _ => rfl
      map_tgt₂ := fun _ => rfl
      map_dom₂ := fun _ => by
        dsimp only [forgetSesObj]
        rw [← freeMap_def]
        erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      map_cod₂ := fun _ => by
        dsimp only [forgetSesObj]
        rw [← freeMap_def]
        erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] }
  map_id C := by
    apply SesquiComputadHom.ext
    · exact forget₁.map_id (Cat.of C)
    · funext c
      rcases c with ⟨d₀, c₀, d₁, c₁, cell⟩
      have hf : forget₁.map (StrictSesquiFunctor.toFunctor (𝟙 C)).toCatHom =
          𝟙 (forget₁.obj (Cat.of C)) := forget₁.map_id (Cat.of C)
      refine ForgetCell₂.ext rfl rfl ?_ ?_ ?_
      · change HEq (freeMap (forget₁.map (StrictSesquiFunctor.toFunctor (𝟙 C)).toCatHom) d₁) d₁
        rw [hf, freeMap_id]; rfl
      · change HEq (freeMap (forget₁.map (StrictSesquiFunctor.toFunctor (𝟙 C)).toCatHom) c₁) c₁
        rw [hf, freeMap_id]; rfl
      · change HEq
            (eqToHom (evalPath₁_naturality (𝟙 C : C ⟶ C).toFunctor d₁) ≫
              (𝟙 C : C ⟶ C).map₂ cell ≫
              eqToHom (evalPath₁_naturality (𝟙 C : C ⟶ C).toFunctor c₁).symm)
            cell
        rw [catSes_id_map₂]
        exact eqToHom_comp_heq _ _ cell
  map_comp {C D E} F G := by
    apply SesquiComputadHom.ext
    · exact forget₁.map_comp F.toFunctor.toCatHom G.toFunctor.toCatHom
    · funext c
      rcases c with ⟨d₀, c₀, d₁, c₁, cell⟩
      have hf := forget₁.map_comp F.toFunctor.toCatHom G.toFunctor.toCatHom
      refine ForgetCell₂.ext rfl rfl ?_ ?_ ?_
      · change HEq (freeMap (forget₁.map (F ≫ G).toFunctor.toCatHom) d₁)
          (freeMap (forget₁.map G.toFunctor.toCatHom)
            (freeMap (forget₁.map F.toFunctor.toCatHom) d₁))
        change forget₁.map (F ≫ G).toFunctor.toCatHom =
          forget₁.map F.toFunctor.toCatHom ≫ forget₁.map G.toFunctor.toCatHom at hf
        rw [hf, freeMap_comp]; rfl
      · change HEq (freeMap (forget₁.map (F ≫ G).toFunctor.toCatHom) c₁)
          (freeMap (forget₁.map G.toFunctor.toCatHom)
            (freeMap (forget₁.map F.toFunctor.toCatHom) c₁))
        change forget₁.map (F ≫ G).toFunctor.toCatHom =
          forget₁.map F.toFunctor.toCatHom ≫ forget₁.map G.toFunctor.toCatHom at hf
        rw [hf, freeMap_comp]; rfl
      · change HEq
            (eqToHom (evalPath₁_naturality (F ≫ G).toFunctor d₁) ≫
              (F ≫ G).map₂ cell ≫
              eqToHom (evalPath₁_naturality (F ≫ G).toFunctor c₁).symm)
            (eqToHom (evalPath₁_naturality G.toFunctor
                  (freeMap (forget₁.map F.toFunctor.toCatHom) d₁)) ≫
              G.map₂ (eqToHom (evalPath₁_naturality F.toFunctor d₁) ≫
                F.map₂ cell ≫
                eqToHom (evalPath₁_naturality F.toFunctor c₁).symm) ≫
              eqToHom (evalPath₁_naturality G.toFunctor
                (freeMap (forget₁.map F.toFunctor.toCatHom) c₁)).symm)
        have hL :
            HEq (eqToHom (evalPath₁_naturality (F ≫ G).toFunctor d₁) ≫
              (F ≫ G).map₂ cell ≫
              eqToHom (evalPath₁_naturality (F ≫ G).toFunctor c₁).symm)
              (G.map₂ (F.map₂ cell)) := by
          rw [catSes_comp_map₂]
          exact eqToHom_comp_heq _ _ _
        have hR :
            HEq (eqToHom (evalPath₁_naturality G.toFunctor
                  (freeMap (forget₁.map F.toFunctor.toCatHom) d₁)) ≫
                G.map₂ (eqToHom (evalPath₁_naturality F.toFunctor d₁) ≫
                  F.map₂ cell ≫
                  eqToHom (evalPath₁_naturality F.toFunctor c₁).symm) ≫
                eqToHom (evalPath₁_naturality G.toFunctor
                  (freeMap (forget₁.map F.toFunctor.toCatHom) c₁)).symm)
              (G.map₂ (F.map₂ cell)) := by
          simp only [G.map₂_comp, G.map₂_eqToHom]
          exact eqToHom_conj_comp_heq _ _ _ _ (G.map₂ (F.map₂ cell))
        exact hL.trans hR.symm

/-- Object mapping of `diagSes`, bundling `FreeSesqui G` into `CatSes`. -/
abbrev diagSesObj (G : CtdSes.{u}) : CatSes.{u} :=
  SesquiCat.of (FreeSesqui G)

/-- View a $0$-generator of `G` strictly as a term of `FreeSesqui G` (opaque to `G.toQuiver`). -/
def sesquiVertex (G : SesquiComputad.{u}) (x : G.Gen₀) : FreeSesqui G :=
  G.vert x

lemma coneSesCell_dom {G : CtdSes.{u}} (α : G.Gen₂) :
    @evalPath₁ (FreeSesqui G) (instCategoryFreeSesqui G)
        (sesquiVertex G (G.src₂ α)) (sesquiVertex G (G.tgt₂ α))
        (freeMap (cone₁.app G.toOneComputad) (G.dom₂ α)) =
      G.freeHom (G.dom₂ α) :=
  left_adj_law₁ G.toOneComputad (G.dom₂ α)

lemma coneSesCell_cod {G : CtdSes.{u}} (α : G.Gen₂) :
    @evalPath₁ (FreeSesqui G) (instCategoryFreeSesqui G)
        (sesquiVertex G (G.src₂ α)) (sesquiVertex G (G.tgt₂ α))
        (freeMap (cone₁.app G.toOneComputad) (G.cod₂ α)) =
      G.freeHom (G.cod₂ α) :=
  left_adj_law₁ G.toOneComputad (G.cod₂ α)

/-- Unit $2$-cell component of `coneSesApp G` for generator `α`. -/
def coneSesCellHom {G : CtdSes.{u}} (α : G.Gen₂) :
    @evalPath₁ (FreeSesqui G) (instCategoryFreeSesqui G)
        (sesquiVertex G (G.src₂ α)) (sesquiVertex G (G.tgt₂ α))
        (freeMap (cone₁.app G.toOneComputad) (G.dom₂ α)) ⟶
      @evalPath₁ (FreeSesqui G) (instCategoryFreeSesqui G)
        (sesquiVertex G (G.src₂ α)) (sesquiVertex G (G.tgt₂ α))
        (freeMap (cone₁.app G.toOneComputad) (G.cod₂ α)) :=
  eqToHom (coneSesCell_dom α) ≫ freeSesquiGen α ≫ eqToHom (coneSesCell_cod α).symm

/-- Unit component `coneSesApp G : G ⟶ forgetSesObj (diagSesObj G)`. -/
def coneSesApp (G : CtdSes.{u}) : G ⟶ forgetSesObj (diagSesObj G) where
  toOneComputadHom := cone₁.app G.toOneComputad
  map₂ α :=
    { dom₀ := G.freeObj (G.src₂ α)
      cod₀ := G.freeObj (G.tgt₂ α)
      dom₁ := freeMap (cone₁.app G.toOneComputad) (G.dom₂ α)
      cod₁ := freeMap (cone₁.app G.toOneComputad) (G.cod₂ α)
      cell := coneSesCellHom α }
  map_src₂ _ := rfl
  map_tgt₂ _ := rfl
  map_dom₂ _ := by
    dsimp only [forgetSesObj]
    change freeMap (cone₁.app G.toOneComputad) (G.dom₂ _) =
      eqToHom _ ≫ freeMap (cone₁.app G.toOneComputad) (G.dom₂ _) ≫ eqToHom _
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  map_cod₂ _ := by
    dsimp only [forgetSesObj]
    change freeMap (cone₁.app G.toOneComputad) (G.cod₂ _) =
      eqToHom _ ≫ freeMap (cone₁.app G.toOneComputad) (G.cod₂ _) ≫ eqToHom _
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

lemma lift₁_dom₂_eq {G : CtdSes.{u}} {C : CatSes.{u}} (φ : G ⟶ forgetSesObj C)
    (α : G.Gen₂) :
    liftPath₁ (C := C) φ.toOneComputadHom (G.dom₂ α) =
      eqToHom (C := C) (φ.map_src₂ α).symm ≫
        evalPath₁ (φ.map₂ α).dom₁ ≫
        eqToHom (C := C) (φ.map_tgt₂ α) := by
  have h1 := (evalPath₁_diag₁_map_eq_lift₁ (C := C) φ.toOneComputadHom (G.dom₂ α)).symm
  rw [h1, freeMap_def]
  erw [φ.map_dom₂ α]
  rw [evalPath₁_def]
  erw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  exact eq_of_heq ((eqToHom_comp_heq _ _ _).trans (eqToHom_comp_heq _ _ _).symm)

lemma lift₁_cod₂_eq {G : CtdSes.{u}} {C : CatSes.{u}} (φ : G ⟶ forgetSesObj C)
    (α : G.Gen₂) :
    liftPath₁ (C := C) φ.toOneComputadHom (G.cod₂ α) =
      eqToHom (C := C) (φ.map_src₂ α).symm ≫
        evalPath₁ (φ.map₂ α).cod₁ ≫
        eqToHom (C := C) (φ.map_tgt₂ α) := by
  have h1 := (evalPath₁_diag₁_map_eq_lift₁ (C := C) φ.toOneComputadHom (G.cod₂ α)).symm
  rw [h1, freeMap_def]
  erw [φ.map_cod₂ α]
  rw [evalPath₁_def]
  erw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  exact eq_of_heq ((eqToHom_comp_heq _ _ _).trans (eqToHom_comp_heq _ _ _).symm)

/-- Interpret syntactic $2$-cell expressions `SesquiCellExpr G` into a sesquicategory `C` along
`φ : G ⟶ forgetSesObj C`. -/
def liftSesExpr {G : CtdSes.{u}} {C : CatSes.{u}} (φ : G ⟶ forgetSesObj C) :
    ∀ {a b : FreeSesqui G} {f f' : a ⟶ b},
      SesquiCellExpr G f f' →
      (liftPath₁ (C := C) φ.toOneComputadHom f ⟶
        liftPath₁ (C := C) φ.toOneComputadHom f')
  | _, _, _, _, .gen α =>
    eqToHom (lift₁_dom₂_eq φ α) ≫
      (eqToHom (C := C) (φ.map_src₂ α).symm ◁₂
        ((φ.map₂ α).cell ▷₂ eqToHom (C := C) (φ.map_tgt₂ α))) ≫
      eqToHom (lift₁_cod₂_eq φ α).symm
  | _, _, _, _, .id f => 𝟙 (liftPath₁ (C := C) φ.toOneComputadHom f)
  | _, _, _, _, .comp α β => liftSesExpr φ α ≫ liftSesExpr φ β
  | _, _, _, _, .whiskerLeft f β =>
    eqToHom (liftPath₁_comp (C := C) φ.toOneComputadHom f _) ≫
      (liftPath₁ (C := C) φ.toOneComputadHom f ◁₂ liftSesExpr φ β) ≫
      eqToHom (liftPath₁_comp (C := C) φ.toOneComputadHom f _).symm
  | _, _, _, _, .whiskerRight α g =>
    eqToHom (liftPath₁_comp (C := C) φ.toOneComputadHom _ g) ≫
      (liftSesExpr φ α ▷₂ liftPath₁ (C := C) φ.toOneComputadHom g) ≫
      eqToHom (liftPath₁_comp (C := C) φ.toOneComputadHom _ g).symm
  | _, _, _, _, .eqToHom h => eqToHom (congrArg (liftPath₁ (C := C) φ.toOneComputadHom) h)

@[simp] theorem coneSesCellHom_def {G : CtdSes.{u}} (α : G.Gen₂) :
    coneSesCellHom α =
      eqToHom (coneSesCell_dom α) ≫ freeSesquiGen α ≫ eqToHom (coneSesCell_cod α).symm :=
  rfl

theorem coneSesApp_map₂_cell {G : CtdSes.{u}} (α : G.Gen₂) :
    ((coneSesApp G).map₂ α).cell = coneSesCellHom α :=
  rfl

@[simp] theorem liftSesExpr_gen {G : CtdSes.{u}} {C : CatSes.{u}} (φ : G ⟶ forgetSesObj C)
    (α : G.Gen₂) :
    liftSesExpr φ (.gen α) =
      eqToHom (lift₁_dom₂_eq φ α) ≫
        (eqToHom (C := C) (φ.map_src₂ α).symm ◁₂
          ((φ.map₂ α).cell ▷₂ eqToHom (C := C) (φ.map_tgt₂ α))) ≫
        eqToHom (lift₁_cod₂_eq φ α).symm :=
  rfl

@[simp] theorem liftSesExpr_id {G : CtdSes.{u}} {C : CatSes.{u}} (φ : G ⟶ forgetSesObj C)
    {a b : FreeSesqui G} (f : a ⟶ b) :
    liftSesExpr φ (.id f) = 𝟙 (liftPath₁ (C := C) φ.toOneComputadHom f) :=
  rfl

@[simp] theorem liftSesExpr_comp {G : CtdSes.{u}} {C : CatSes.{u}} (φ : G ⟶ forgetSesObj C)
    {a b : FreeSesqui G} {f g h : a ⟶ b}
    (α : SesquiCellExpr G f g) (β : SesquiCellExpr G g h) :
    liftSesExpr φ (.comp α β) = liftSesExpr φ α ≫ liftSesExpr φ β :=
  rfl

@[simp] theorem liftSesExpr_whiskerLeft {G : CtdSes.{u}} {C : CatSes.{u}}
    (φ : G ⟶ forgetSesObj C) {a b c : FreeSesqui G} (f : a ⟶ b) {g g' : b ⟶ c}
    (β : SesquiCellExpr G g g') :
    liftSesExpr φ (.whiskerLeft f β) =
      eqToHom (liftPath₁_comp (C := C) φ.toOneComputadHom f g) ≫
        (liftPath₁ (C := C) φ.toOneComputadHom f ◁₂ liftSesExpr φ β) ≫
        eqToHom (liftPath₁_comp (C := C) φ.toOneComputadHom f g').symm :=
  rfl

@[simp] theorem liftSesExpr_whiskerRight {G : CtdSes.{u}} {C : CatSes.{u}}
    (φ : G ⟶ forgetSesObj C) {a b c : FreeSesqui G} {f f' : a ⟶ b}
    (α : SesquiCellExpr G f f') (g : b ⟶ c) :
    liftSesExpr φ (.whiskerRight α g) =
      eqToHom (liftPath₁_comp (C := C) φ.toOneComputadHom f g) ≫
        (liftSesExpr φ α ▷₂ liftPath₁ (C := C) φ.toOneComputadHom g) ≫
        eqToHom (liftPath₁_comp (C := C) φ.toOneComputadHom f' g).symm :=
  rfl

@[simp] theorem liftSesExpr_eqToHom {G : CtdSes.{u}} {C : CatSes.{u}}
    (φ : G ⟶ forgetSesObj C) {a b : FreeSesqui G} {f g : a ⟶ b} (h : f = g) :
    liftSesExpr φ (.eqToHom h) = eqToHom (congrArg (liftPath₁ (C := C) φ.toOneComputadHom) h) :=
  rfl

private lemma eqToHom_id_eq {C : Type u} [Sesquicategory.{u, u} C]
    {a b : C} {f g : a ⟶ b} (h : f = g) :
    eqToHom h ≫ 𝟙 g ≫ eqToHom h.symm = 𝟙 f := by
  cases h; simp

private lemma eqToHom_cancel_mid {C : Type u} [Category.{u} C]
    {a b c d a' b' : C} (ha : a = a') (hb : b' = b)
    (f : a' ⟶ c) (hc₁ : c = d) (hc₂ : d = c) (g : c ⟶ b') :
    eqToHom ha ≫ f ≫ eqToHom hc₁ ≫ eqToHom hc₂ ≫ g ≫ eqToHom hb =
      eqToHom ha ≫ f ≫ g ≫ eqToHom hb := by
  cases ha; cases hb; cases hc₁; simp

private lemma whiskerLeft_eq_of_heq {C : Type u} [Sesquicategory.{u, u} C]
    {a b c : C} {f₁ f₂ : a ⟶ b} (hf : f₁ = f₂) {g g' : b ⟶ c} (β : g ⟶ g') :
    HEq (f₁ ◁₂ β) (f₂ ◁₂ β) := by
  cases hf; rfl

private lemma whiskerRight_eq_of_heq {C : Type u} [Sesquicategory.{u, u} C]
    {a b c : C} {f f' : a ⟶ b} (α : f ⟶ f') {g₁ g₂ : b ⟶ c} (hg : g₁ = g₂) :
    HEq (α ▷₂ g₁) (α ▷₂ g₂) := by
  cases hg; rfl

private lemma whiskerLeft_eqToHom' {C : Type u} [Sesquicategory.{u, u} C]
    {a b c : C} (f : a ⟶ b) {g g' : b ⟶ c} (h : g = g') :
    f ◁₂ eqToHom h = eqToHom (congrArg (f ≫ ·) h) := by
  cases h; simp

private lemma whiskerRight_eqToHom' {C : Type u} [Sesquicategory.{u, u} C]
    {a b c : C} {f f' : a ⟶ b} (h : f = f') (g : b ⟶ c) :
    eqToHom h ▷₂ g = eqToHom (congrArg (· ≫ g) h) := by
  cases h; simp

private lemma liftSesExpr_rel {G : CtdSes.{u}} {C : CatSes.{u}} (φ : G ⟶ forgetSesObj C) :
    ∀ {a b : FreeSesqui G} {f f' : a ⟶ b} {e₁ e₂ : SesquiCellExpr G f f'},
      SesquiCellRel G e₁ e₂ → liftSesExpr φ e₁ = liftSesExpr φ e₂ := by
  intro a b f f' e₁ e₂ hr
  induction hr with
  | comp_congr_left _ _ ih => dsimp [liftSesExpr]; rw [ih]
  | comp_congr_right _ _ ih => dsimp [liftSesExpr]; rw [ih]
  | whiskerLeft_congr _ _ ih => dsimp [liftSesExpr]; rw [ih]
  | whiskerRight_congr _ _ ih => dsimp [liftSesExpr]; rw [ih]
  | eqToHom_rfl _ => simp [liftSesExpr]
  | id_comp _ => simp [liftSesExpr]
  | comp_id _ => simp [liftSesExpr]
  | comp_assoc _ _ _ => simp [liftSesExpr, Category.assoc]
  | whiskerLeft_id f _ =>
    dsimp only [liftSesExpr]
    rw [Sesquicategory.whiskerLeft_id]
    exact eqToHom_id_eq (liftPath₁_comp (C := C) φ.toOneComputadHom f _)
  | whiskerLeft_comp _ _ _ =>
    dsimp only [liftSesExpr]
    rw [Sesquicategory.whiskerLeft_comp]
    simp only [Category.assoc]
    exact (eqToHom_cancel_mid _ _ _ _ _ _).symm
  | id_whiskerRight _ g =>
    dsimp only [liftSesExpr]
    rw [Sesquicategory.id_whiskerRight]
    exact eqToHom_id_eq (liftPath₁_comp (C := C) φ.toOneComputadHom _ g)
  | comp_whiskerRight _ _ _ =>
    dsimp only [liftSesExpr]
    rw [Sesquicategory.comp_whiskerRight]
    simp only [Category.assoc]
    exact (eqToHom_cancel_mid _ _ _ _ _ _).symm
  | id_whiskerLeft α =>
    dsimp only [liftSesExpr]
    refine eq_of_heq ((eqToHom_comp_heq _ _ _).trans ?_)
    have hw :
        HEq (liftPath₁ (C := C) φ.toOneComputadHom (𝟙 _) ◁₂ liftSesExpr φ α)
          (𝟙 _ ◁₂ liftSesExpr φ α) :=
      whiskerLeft_eq_of_heq (liftPath₁_id (C := C) φ.toOneComputadHom _) (liftSesExpr φ α)
    refine hw.trans ?_
    rw [Sesquicategory.id_whiskerLeft]
    exact (eqToHom_comp_heq _ _ _).trans (eqToHom_comp_heq _ _ _).symm
  | whiskerRight_id α =>
    dsimp only [liftSesExpr]
    refine eq_of_heq ((eqToHom_comp_heq _ _ _).trans ?_)
    have hw :
        HEq (liftSesExpr φ α ▷₂ liftPath₁ (C := C) φ.toOneComputadHom (𝟙 _))
          (liftSesExpr φ α ▷₂ 𝟙 _) :=
      whiskerRight_eq_of_heq (liftSesExpr φ α) (liftPath₁_id (C := C) φ.toOneComputadHom _)
    refine hw.trans ?_
    rw [Sesquicategory.whiskerRight_id]
    exact (eqToHom_comp_heq _ _ _).trans (eqToHom_comp_heq _ _ _).symm
  | comp_whiskerLeft f g γ =>
    dsimp only [liftSesExpr]
    refine eq_of_heq ((eqToHom_comp_heq _ _ _).trans ?_)
    have hw :
        HEq (liftPath₁ (C := C) φ.toOneComputadHom (f ≫ g) ◁₂ liftSesExpr φ γ)
          ((liftPath₁ (C := C) φ.toOneComputadHom f ≫
            liftPath₁ (C := C) φ.toOneComputadHom g) ◁₂ liftSesExpr φ γ) :=
      whiskerLeft_eq_of_heq (liftPath₁_comp (C := C) φ.toOneComputadHom f g) (liftSesExpr φ γ)
    refine hw.trans ?_
    rw [Sesquicategory.comp_whiskerLeft]
    refine (eqToHom_comp_heq _ _ _).trans ?_
    have hc :
        HEq (liftPath₁ (C := C) φ.toOneComputadHom f ◁₂
            (liftPath₁ (C := C) φ.toOneComputadHom g ◁₂ liftSesExpr φ γ))
          (liftPath₁ (C := C) φ.toOneComputadHom f ◁₂
            (eqToHom (liftPath₁_comp (C := C) φ.toOneComputadHom g _) ≫
              (liftPath₁ (C := C) φ.toOneComputadHom g ◁₂ liftSesExpr φ γ) ≫
              eqToHom (liftPath₁_comp (C := C) φ.toOneComputadHom g _).symm)) := by
      simp only [Sesquicategory.whiskerLeft_comp]
      erw [whiskerLeft_eqToHom', whiskerLeft_eqToHom']
      exact (eqToHom_comp_heq _ _ _).symm
    exact hc.trans (eqToHom_conj_comp_heq _ _ _ _ _).symm
  | whiskerRight_comp α g h =>
    dsimp only [liftSesExpr]
    refine eq_of_heq ((eqToHom_comp_heq _ _ _).trans ?_)
    have hw :
        HEq (liftSesExpr φ α ▷₂ liftPath₁ (C := C) φ.toOneComputadHom (g ≫ h))
          (liftSesExpr φ α ▷₂
            (liftPath₁ (C := C) φ.toOneComputadHom g ≫
              liftPath₁ (C := C) φ.toOneComputadHom h)) :=
      whiskerRight_eq_of_heq (liftSesExpr φ α) (liftPath₁_comp (C := C) φ.toOneComputadHom g h)
    refine hw.trans ?_
    rw [Sesquicategory.whiskerRight_comp]
    refine (eqToHom_comp_heq _ _ _).trans ?_
    have hc :
        HEq ((liftSesExpr φ α ▷₂ liftPath₁ (C := C) φ.toOneComputadHom g) ▷₂
            liftPath₁ (C := C) φ.toOneComputadHom h)
          ((eqToHom (liftPath₁_comp (C := C) φ.toOneComputadHom _ g) ≫
              (liftSesExpr φ α ▷₂ liftPath₁ (C := C) φ.toOneComputadHom g) ≫
              eqToHom (liftPath₁_comp (C := C) φ.toOneComputadHom _ g).symm) ▷₂
            liftPath₁ (C := C) φ.toOneComputadHom h) := by
      simp only [Sesquicategory.comp_whiskerRight]
      erw [whiskerRight_eqToHom', whiskerRight_eqToHom']
      exact (eqToHom_comp_heq _ _ _).symm
    exact hc.trans (eqToHom_conj_comp_heq _ _ _ _ _).symm
  | whisker_assoc f β h =>
    dsimp only [liftSesExpr]
    refine eq_of_heq ((eqToHom_comp_heq _ _ _).trans ?_)
    simp only [Sesquicategory.comp_whiskerRight]
    erw [whiskerRight_eqToHom', whiskerRight_eqToHom']
    refine (eqToHom_comp_heq _ _ _).trans ?_
    rw [Sesquicategory.whisker_assoc]
    refine (eqToHom_comp_heq _ _ _).trans ?_
    have hc :
        HEq (liftPath₁ (C := C) φ.toOneComputadHom f ◁₂
            (liftSesExpr φ β ▷₂ liftPath₁ (C := C) φ.toOneComputadHom h))
          (liftPath₁ (C := C) φ.toOneComputadHom f ◁₂
            (eqToHom (liftPath₁_comp (C := C) φ.toOneComputadHom _ h) ≫
              (liftSesExpr φ β ▷₂ liftPath₁ (C := C) φ.toOneComputadHom h) ≫
              eqToHom (liftPath₁_comp (C := C) φ.toOneComputadHom _ h).symm)) := by
      simp only [Sesquicategory.whiskerLeft_comp]
      erw [whiskerLeft_eqToHom', whiskerLeft_eqToHom']
      exact (eqToHom_comp_heq _ _ _).symm
    exact hc.trans (eqToHom_conj_comp_heq _ _ _ _ _).symm

/-- Universal strict sesquifunctor `liftSes φ : diagSesObj G ⟶ C` induced by
`φ : G ⟶ forgetSesObj C`. -/
def liftSes {G : CtdSes.{u}} {C : CatSes.{u}} (φ : G ⟶ forgetSesObj C) :
    diagSesObj G ⟶ C where
  toFunctor := (lift₁ φ.toOneComputadHom).toFunctor
  map₂ := Quot.lift (liftSesExpr φ) (fun _ _ h => by
    induction h with
    | rel _ _ r => exact liftSesExpr_rel φ r
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂)
  map₂_id _ := rfl
  map₂_comp α β := by
    refine Quot.inductionOn α (fun a => Quot.inductionOn β (fun b => rfl))
  map₂_whiskerLeft := @fun _ _ _ f _ _ β => by
    refine Quot.inductionOn β (fun b => rfl)
  map₂_whiskerRight := @fun _ _ _ _ _ α g => by
    refine Quot.inductionOn α (fun a => rfl)

@[simp]
lemma liftSes_gen {G : CtdSes.{u}} {C : CatSes.{u}} (φ : G ⟶ forgetSesObj C) (α : G.Gen₂) :
    (liftSes φ).map₂ (freeSesquiGen α) = liftSesExpr φ (.gen α) := rfl

private lemma forgetCell₂_whisker_heq {C : Type u} [Sesquicategory.{u, u} C]
    {d₀ c₀ a b : C} (hs : d₀ = a) (ht : c₀ = b)
    {d₁ c₁ : (forget₁Obj (Cat.of C)).freeObj d₀ ⟶ (forget₁Obj (Cat.of C)).freeObj c₀}
    (η : evalPath₁ d₁ ⟶ evalPath₁ c₁)
    {f₁ f₁' f₂ f₂' : a ⟶ b}
    (h₁ : f₁ = f₁') (h₂ : f₁' = eqToHom hs.symm ≫ evalPath₁ d₁ ≫ eqToHom ht)
    (h₃ : eqToHom hs.symm ≫ evalPath₁ c₁ ≫ eqToHom ht = f₂') (h₄ : f₂' = f₂) :
    HEq (eqToHom h₁ ≫
        (eqToHom h₂ ≫ (eqToHom hs.symm ◁₂ (η ▷₂ eqToHom ht)) ≫ eqToHom h₃) ≫
        eqToHom h₄) η := by
  cases hs; cases ht; cases h₁; cases h₄
  simp only [eqToHom_refl, Sesquicategory.whiskerRight_id, Sesquicategory.id_whiskerLeft,
    Category.id_comp, Category.comp_id]
  exact (eqToHom_conj_comp_heq _ _ _ _ _).trans (eqToHom_comp_heq _ _ η)

private lemma liftSes_gen_heq {G : CtdSes.{u}} {C : CatSes.{u}} (φ : G ⟶ forgetSesObj C)
    (α : G.Gen₂) :
    HEq (eqToHom (evalPath₁_diag₁_map_eq_lift₁ (C := C) φ.toOneComputadHom (G.dom₂ α)) ≫
        (liftSes φ).map₂ (freeSesquiGen α) ≫
        eqToHom (evalPath₁_diag₁_map_eq_lift₁ (C := C) φ.toOneComputadHom (G.cod₂ α)).symm)
      (φ.map₂ α).cell := by
  rw [liftSes_gen]
  dsimp only [liftSesExpr]
  exact forgetCell₂_whisker_heq (C := C) (φ.map_src₂ α) (φ.map_tgt₂ α)
    (φ.map₂ α).cell _ _ _ _

/-- `liftSes φ` restricts along `coneSesApp G` back to `φ`. -/
theorem liftSes_spec {G : CtdSes.{u}} {C : CatSes.{u}} (φ : G ⟶ forgetSesObj C) :
    coneSesApp G ≫ forgetSes.map (liftSes φ) = φ := by
  apply SesquiComputadHom.ext
  · exact lift₁_spec φ.toOneComputadHom
  · funext α
    have h1 : (coneSesApp G ≫ forgetSes.map (liftSes φ)).toOneComputadHom =
        φ.toOneComputadHom := lift₁_spec φ.toOneComputadHom
    have hs := congrArg (fun k : G.toOneComputad ⟶ forget₁.obj (Cat.of C) =>
      k.map₀ (G.src₂ α)) h1
    have ht := congrArg (fun k : G.toOneComputad ⟶ forget₁.obj (Cat.of C) =>
      k.map₀ (G.tgt₂ α)) h1
    have hdom :
        freeMap (coneSesApp G ≫ forgetSes.map (liftSes φ)).toOneComputadHom (G.dom₂ α) ≍
          freeMap φ.toOneComputadHom (G.dom₂ α) := by rw [h1]
    have hcod :
        freeMap (coneSesApp G ≫ forgetSes.map (liftSes φ)).toOneComputadHom (G.cod₂ α) ≍
          freeMap φ.toOneComputadHom (G.cod₂ α) := by rw [h1]
    refine ForgetCell₂.ext (hs.trans (φ.map_src₂ α).symm) (ht.trans (φ.map_tgt₂ α).symm)
      ?_ ?_ ?_
    · have hheq₁ :
          HEq (freeMap (coneSesApp G ≫ forgetSes.map (liftSes φ)).toOneComputadHom (G.dom₂ α))
            ((coneSesApp G ≫ forgetSes.map (liftSes φ)).map₂ α).dom₁ := by
        rw [freeMap_def]
        erw [(coneSesApp G ≫ forgetSes.map (liftSes φ)).map_dom₂ α]
        exact eqToHom_comp_heq _ _ _
      have hheq₂ :
          HEq (freeMap φ.toOneComputadHom (G.dom₂ α)) (φ.map₂ α).dom₁ := by
        rw [freeMap_def]
        erw [φ.map_dom₂ α]
        exact eqToHom_comp_heq _ _ _
      exact hheq₁.symm.trans (hdom.trans hheq₂)
    · have hheq₁ :
          HEq (freeMap (coneSesApp G ≫ forgetSes.map (liftSes φ)).toOneComputadHom (G.cod₂ α))
            ((coneSesApp G ≫ forgetSes.map (liftSes φ)).map₂ α).cod₁ := by
        rw [freeMap_def]
        erw [(coneSesApp G ≫ forgetSes.map (liftSes φ)).map_cod₂ α]
        exact eqToHom_comp_heq _ _ _
      have hheq₂ :
          HEq (freeMap φ.toOneComputadHom (G.cod₂ α)) (φ.map₂ α).cod₁ := by
        rw [freeMap_def]
        erw [φ.map_cod₂ α]
        exact eqToHom_comp_heq _ _ _
      exact hheq₁.symm.trans (hcod.trans hheq₂)
    · change HEq (eqToHom _ ≫ (liftSes φ).map₂ (coneSesCellHom α) ≫ eqToHom _)
        (φ.map₂ α).cell
      dsimp only [coneSesCellHom]
      erw [(liftSes φ).map₂_comp, (liftSes φ).map₂_comp,
        (liftSes φ).map₂_eqToHom, (liftSes φ).map₂_eqToHom]
      exact (eqToHom_conj_comp_heq _ _ _ _ ((liftSes φ).map₂ (freeSesquiGen α))).trans
        ((eqToHom_comp_heq _ _ ((liftSes φ).map₂ (freeSesquiGen α))).symm.trans
          (liftSes_gen_heq φ α))

private lemma liftSes_expr_unique {G : CtdSes.{u}} {C : CatSes.{u}}
    (Φ₁ Φ₂ : diagSesObj G ⟶ C) (hfun : Φ₁.toFunctor = Φ₂.toFunctor)
    (hgen : ∀ α : G.Gen₂, HEq (Φ₁.map₂ (freeSesquiGen α)) (Φ₂.map₂ (freeSesquiGen α))) :
    Φ₁ = Φ₂ := by
  rcases Φ₁ with ⟨F₁, m₁, mid₁, mcomp₁, mwl₁, mwr₁⟩
  rcases Φ₂ with ⟨F₂, m₂, mid₂, mcomp₂, mwl₂, mwr₂⟩
  dsimp at hfun hgen
  subst hfun
  have hm : ∀ {x y : FreeSesqui G} {u v : x ⟶ y} (e' : SesquiCellExpr G u v),
      m₁ (Quot.mk _ e') = m₂ (Quot.mk _ e') := by
    intro x y u v e'
    induction e' with
    | gen α => exact eq_of_heq (hgen α)
    | id f => exact (mid₁ f).trans (mid₂ f).symm
    | comp α β ih₁ ih₂ =>
      exact (@mcomp₁ _ _ _ _ _ (Quot.mk _ α) (Quot.mk _ β)).trans
        ((congrArg₂ (· ≫ ·) ih₁ ih₂).trans
          (@mcomp₂ _ _ _ _ _ (Quot.mk _ α) (Quot.mk _ β)).symm)
    | whiskerLeft f β ih =>
      exact (@mwl₁ _ _ _ f _ _ (Quot.mk _ β)).trans
        ((congrArg (fun x => eqToHom _ ≫ (F₁.map f ◁₂ x) ≫ eqToHom _) ih).trans
          (@mwl₂ _ _ _ f _ _ (Quot.mk _ β)).symm)
    | whiskerRight α g ih =>
      exact (@mwr₁ _ _ _ _ _ (Quot.mk _ α) g).trans
        ((congrArg (fun x => eqToHom _ ≫ (x ▷₂ F₁.map g) ≫ eqToHom _) ih).trans
          (@mwr₂ _ _ _ _ _ (Quot.mk _ α) g).symm)
    | eqToHom h =>
      cases h
      rw [freeSesqui_eqToHom, eqToHom_refl]
      exact (mid₁ _).trans (mid₂ _).symm
  refine StrictSesquiFunctor.ext rfl (fun {a b f f'} η =>
    Quot.inductionOn η (fun e => heq_of_eq (hm e)))

/-- Uniqueness of `liftSes φ : diagSesObj G ⟶ C`. -/
theorem liftSes_unique {G : CtdSes.{u}} {C : CatSes.{u}} (φ : G ⟶ forgetSesObj C)
    (Φ : diagSesObj G ⟶ C) (hΦ : coneSesApp G ≫ forgetSes.map Φ = φ) :
    Φ = liftSes φ := by
  have h1 : cone₁.app G.toOneComputad ≫ forget₁.map Φ.toFunctor.toCatHom =
      φ.toOneComputadHom := congrArg SesquiComputadHom.toOneComputadHom hΦ
  have hcat := lift₁_unique φ.toOneComputadHom Φ.toFunctor.toCatHom h1
  have hfun : Φ.toFunctor = (liftSes φ).toFunctor :=
    congrArg Cat.Hom.toFunctor hcat
  apply liftSes_expr_unique Φ (liftSes φ) hfun
  intro α
  have h2 : (coneSesApp G ≫ forgetSes.map Φ).map₂ α = φ.map₂ α :=
    congrArg (fun k : G ⟶ forgetSesObj C => k.map₂ α) hΦ
  have hcell := (ForgetCell₂.ext_iff.mp h2).2.2.2.2
  change HEq (eqToHom _ ≫ Φ.map₂ (coneSesCellHom α) ≫ eqToHom _) (φ.map₂ α).cell at hcell
  dsimp only [coneSesCellHom] at hcell
  erw [Φ.map₂_comp, Φ.map₂_comp, Φ.map₂_eqToHom, Φ.map₂_eqToHom] at hcell
  exact (eqToHom_conj_comp_heq _ _ _ _ (Φ.map₂ (freeSesquiGen α))).symm.trans
    (hcell.trans ((liftSes_gen_heq φ α).symm.trans
      (eqToHom_comp_heq _ _ ((liftSes φ).map₂ (freeSesquiGen α)))))

/-- The **free sesquicategory** functor `diagSes : CtdSes ⥤ CatSes`. -/
@[implicit_reducible]
def diagSes : CtdSes.{u} ⥤ CatSes.{u} where
  obj := diagSesObj
  map {G H} φ := liftSes (φ ≫ coneSesApp H)
  map_id G := by
    symm
    apply liftSes_unique
    erw [forgetSes.map_id]
    erw [Category.comp_id]
  map_comp {G H K} φ ψ := by
    symm
    apply liftSes_unique
    have ha := liftSes_spec (φ ≫ coneSesApp H)
    have hb := liftSes_spec (ψ ≫ coneSesApp K)
    change coneSesApp G ≫
        forgetSes.map (liftSes (φ ≫ coneSesApp H) ≫ liftSes (ψ ≫ coneSesApp K)) =
      (φ ≫ ψ) ≫ coneSesApp K
    rw [forgetSes.map_comp, ← Category.assoc]
    erw [ha]
    rw [Category.assoc]
    erw [hb]
    rw [Category.assoc]

/-- Unit `coneSes` of `diagSes ⊣ forgetSes`. -/
def coneSes : 𝟭 CtdSes.{u} ⟶ diagSes.{u} ⋙ forgetSes.{u} where
  app G := coneSesApp G
  naturality {_ H} φ := (liftSes_spec (φ ≫ coneSesApp H)).symm

/-- Counit `evalSes` of `diagSes ⊣ forgetSes`. -/
def evalSes : forgetSes.{u} ⋙ diagSes.{u} ⟶ 𝟭 CatSes.{u} where
  app C := liftSes (𝟙 (forgetSes.obj C))
  naturality {C D} F := by
    have h1 := liftSes_unique (φ := forgetSes.map F)
      (Φ := (forgetSes ⋙ diagSes).map F ≫ liftSes (𝟙 (forgetSes.obj D))) (by
        change coneSesApp (forgetSesObj C) ≫
            forgetSes.map (liftSes (forgetSes.map F ≫ coneSesApp (forgetSesObj D)) ≫
              liftSes (𝟙 (forgetSesObj D))) =
          forgetSes.map F
        rw [forgetSes.map_comp, ← Category.assoc]
        erw [liftSes_spec (forgetSes.map F ≫ coneSesApp (forgetSesObj D))]
        rw [Category.assoc]
        erw [liftSes_spec (𝟙 (forgetSesObj D))]
        exact Category.comp_id _)
    have h2 := liftSes_unique (φ := forgetSes.map F)
      (Φ := liftSes (𝟙 (forgetSes.obj C)) ≫ (𝟭 CatSes).map F) (by
        change coneSesApp (forgetSesObj C) ≫
            forgetSes.map (liftSes (𝟙 (forgetSesObj C)) ≫ F) =
          forgetSes.map F
        rw [forgetSes.map_comp, ← Category.assoc]
        erw [liftSes_spec (𝟙 (forgetSesObj C))]
        exact Category.id_comp _)
    exact h1.trans h2.symm

/-- The adjunction `diagSes ⊣ forgetSes` between sesquicomputads and small sesquicategories. -/
def diagSesAdjunction : diagSes.{u} ⊣ forgetSes.{u} where
  unit := coneSes
  counit := evalSes
  left_triangle_components G := by
    have h1 := liftSes_unique (φ := coneSes.app G)
      (Φ := diagSes.map (coneSes.app G) ≫ evalSes.app (diagSes.obj G)) (by
        change coneSesApp G ≫
            forgetSes.map (liftSes (coneSesApp G ≫ coneSesApp (forgetSesObj (diagSesObj G))) ≫
              liftSes (𝟙 (forgetSesObj (diagSesObj G)))) =
          coneSesApp G
        rw [forgetSes.map_comp, ← Category.assoc]
        erw [liftSes_spec (coneSesApp G ≫ coneSesApp (forgetSesObj (diagSesObj G)))]
        rw [Category.assoc]
        erw [liftSes_spec (𝟙 (forgetSesObj (diagSesObj G)))]
        exact Category.comp_id _)
    have h2 := liftSes_unique (φ := coneSes.app G) (Φ := 𝟙 (diagSes.obj G)) (by
      change coneSesApp G ≫ forgetSes.map (𝟙 (diagSes.obj G)) = coneSesApp G
      erw [forgetSes.map_id]
      exact Category.comp_id _)
    exact h1.trans h2.symm
  right_triangle_components C := liftSes_spec (𝟙 (forgetSes.obj C))

/-- Right adjunction law for `diagSes ⊣ forgetSes` on any $2$-generator `c : (forgetSes.obj C).Gen₂`
and in particular on singleton cells `ForgetCell₂.ofCell η`. -/
theorem right_adj_lawSes (C : CatSes.{u}) (c : (forgetSes.obj C).Gen₂) :
    (forgetSes.map (evalSes.app C)).map₂ ((coneSes.app (forgetSes.obj C)).map₂ c) = c := by
  have h := congrArg (fun k : forgetSes.obj C ⟶ forgetSes.obj C => k.map₂ c)
    (diagSesAdjunction.right_triangle_components C)
  simpa only [diagSesAdjunction, Adjunction.mkOfHomEquiv_unit_app,
    Adjunction.mkOfHomEquiv_counit_app, ctdSes_comp_map₂, ctdSes_id_map₂] using h

/-- Right adjunction law for `diagSes ⊣ forgetSes` specialized to a $2$-cell `η : f ⟶ f'` of
`C`. -/
theorem right_adj_lawSes_ofCell (C : CatSes.{u}) {a b : C} {f f' : a ⟶ b} (η : f ⟶ f') :
    (forgetSes.map (evalSes.app C)).map₂
        ((coneSes.app (forgetSes.obj C)).map₂ (ForgetCell₂.ofCell η)) =
      ForgetCell₂.ofCell η :=
  right_adj_lawSes C (ForgetCell₂.ofCell η)

private lemma strictSesquiFunctor_congr_map₂ {C D : SesquiCat.{u}} {F G : C ⟶ D}
    (h : F = G) {a b : C} {f f' : a ⟶ b} (δ : f ⟶ f') :
    HEq (F.map₂ δ) (G.map₂ δ) := by
  subst h
  rfl

/-- Left adjunction law for `diagSes ⊣ forgetSes` on any ordered string diagram $2$-cell `δ` in
`diagSes.obj G`. -/
theorem left_adj_lawSes (G : CtdSes.{u}) {a b : diagSes.obj G} {f f' : a ⟶ b} (δ : f ⟶ f') :
    HEq ((evalSes.app (diagSes.obj G)).map₂ ((diagSes.map (coneSes.app G)).map₂ δ)) δ :=
  strictSesquiFunctor_congr_map₂ (diagSesAdjunction.left_triangle_components G) δ

end Papers.arxiv_2203_08783

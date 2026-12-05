module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur Azevedo de Amorim, "On Pitts'
   Relational Properties of Domains", arXiv:2207.07053, https://arxiv.org/abs/2207.07053.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.Cones
public import Mathlib.CategoryTheory.Limits.IsLimit
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2207_07053.RelationalStructure

import Mathlib.Tactic.TFAE

/-!
# Embedding-Projection Pairs, Bilimits, and the Inverse Limit Construction

This module formalizes Section 2 (`sec:inverse-limit`, `main.tex:367-546`) of Arthur Azevedo
de Amorim, *"On Pitts' Relational Properties of Domains"* (`arXiv:2207.07053`):

- `EPPair`, `CEmb`, `CProj`, and `epFunctor`: embedding-projection pairs (`f^e ≫ f^p = 𝟙 X` and
  `f^p ≫ f^e ≤ 𝟙 Y`), uniqueness of each half, subcategories `\mathcal{C}^e` and `\mathcal{C}^p`,
  initiality of the terminal object `1` in `\mathcal{C}^e`, and the induced covariant functor
  `F^e : \mathcal{C}^e ⥤ \mathcal{C}^e`.
- Theorem `thm:bilimit-definition` (`main.tex:397-414`, Smyth–Plotkin limit-colimit coincidence):
  the four-way equivalence `bilimit_tfae` characterizing bilimits of chains of embeddings, together
  with `IsBilimit.isColimit` and `IsBilimit.isLimit`.
- `epFunctor_preserves_bilimit` (`main.tex:416-417`) and Theorem `thm:inverse-limit-construction`
  (`main.tex:420-461`): existence of minimal invariants when `C` has bilimits of chains of
  embeddings.
- Lemma `lem:bilimits-relational-structures` (`main.tex:486-514`): admissible relational
  structures create bilimits via `R = ⨅ n, (f_n^p)* X_n`, together with the dual characterization
  `R = ⨆ n, (f_n^e)_! X_n` (`main.tex:516-525`).
- Corollary `cor:inverse-limit-lifting` (`main.tex:527-531`) and the inverse-limit proof of
  Theorem `thm:minimal-invariant-relations` (`main.tex:535-546`).
-/

public section

universe u v w

open CategoryTheory CategoryTheory.Limits OmegaCompletePartialOrder

namespace Papers.arxiv_2207_07053

/-! ### Embedding-Projection Pairs (`main.tex:377-388`) -/

section EPPairs

variable {C : Type u} [Category.{v} C] [CpoCategory C]

/-- An *embedding-projection pair* (`main.tex:377-379`) between objects `X` and `Y` of a
`CPO`-category consists of morphisms `e : X ⟶ Y` (embedding) and `p : Y ⟶ X` (projection) such
that `e ≫ p = 𝟙 X` (`f^p ∘ f^e = 1_X`) and `p ≫ e ≤ 𝟙 Y` (`f^e ∘ f^p ⊑ 1_Y`). -/
structure EPPair (X Y : C) where
  /-- The embedding `f^e : X ⟶ Y`. -/
  e : X ⟶ Y
  /-- The projection `f^p : Y ⟶ X`. -/
  p : Y ⟶ X
  /-- Retraction law `e ≫ p = 𝟙 X` (in mathematical notation, `f^p ∘ f^e = 1_X`). -/
  e_comp_p : e ≫ p = 𝟙 X
  /-- Deflation law `p ≫ e ≤ 𝟙 Y` (in mathematical notation, `f^e ∘ f^p ⊑ 1_Y`). -/
  p_comp_e : p ≫ e ≤ 𝟙 Y

namespace EPPair

attribute [simp] e_comp_p

/-- Each embedding uniquely determines its projection (`main.tex:379`). -/
theorem p_unique {X Y : C} {f g : EPPair X Y} (h : f.e = g.e) : f.p = g.p := by
  apply le_antisymm
  · calc
      f.p = f.p ≫ 𝟙 X := (Category.comp_id _).symm
      _ = f.p ≫ (g.e ≫ g.p) := by rw [g.e_comp_p]
      _ = (f.p ≫ f.e) ≫ g.p := by rw [← Category.assoc, h]
      _ ≤ 𝟙 Y ≫ g.p := comp_le_comp f.p_comp_e le_rfl
      _ = g.p := Category.id_comp _
  · calc
      g.p = g.p ≫ 𝟙 X := (Category.comp_id _).symm
      _ = g.p ≫ (f.e ≫ f.p) := by rw [f.e_comp_p]
      _ = (g.p ≫ g.e) ≫ f.p := by rw [← Category.assoc, ← h]
      _ ≤ 𝟙 Y ≫ f.p := comp_le_comp g.p_comp_e le_rfl
      _ = f.p := Category.id_comp _

/-- Each projection uniquely determines its embedding (`main.tex:379`). -/
theorem e_unique {X Y : C} {f g : EPPair X Y} (h : f.p = g.p) : f.e = g.e := by
  apply le_antisymm
  · calc
      f.e = 𝟙 X ≫ f.e := (Category.id_comp _).symm
      _ = (g.e ≫ g.p) ≫ f.e := by rw [g.e_comp_p]
      _ = g.e ≫ (f.p ≫ f.e) := by rw [Category.assoc, h]
      _ ≤ g.e ≫ 𝟙 Y := comp_le_comp le_rfl f.p_comp_e
      _ = g.e := Category.comp_id _
  · calc
      g.e = 𝟙 X ≫ g.e := (Category.id_comp _).symm
      _ = (f.e ≫ f.p) ≫ g.e := by rw [f.e_comp_p]
      _ = f.e ≫ (g.p ≫ g.e) := by rw [Category.assoc, ← h]
      _ ≤ f.e ≫ 𝟙 Y := comp_le_comp le_rfl g.p_comp_e
      _ = f.e := Category.comp_id _

/-- Two embedding-projection pairs are equal iff their embeddings are equal. -/
@[ext]
theorem ext_e {X Y : C} {f g : EPPair X Y} (h : f.e = g.e) : f = g := by
  cases f
  cases g
  have hp := p_unique h
  congr

/-- Two embedding-projection pairs are equal iff their projections are equal. -/
theorem ext_p {X Y : C} {f g : EPPair X Y} (h : f.p = g.p) : f = g := by
  cases f
  cases g
  have he := e_unique h
  congr

/-- Identity embedding-projection pair. -/
@[expose]
def id (X : C) : EPPair X X where
  e := 𝟙 X
  p := 𝟙 X
  e_comp_p := Category.id_comp _
  p_comp_e := by rw [Category.id_comp]

/-- Embedding of `EPPair.id`. -/
@[simp]
theorem id_e (X : C) : (id X).e = 𝟙 X :=
  rfl

/-- Projection of `EPPair.id`. -/
@[simp]
theorem id_p (X : C) : (id X).p = 𝟙 X :=
  rfl

/-- Composition of embedding-projection pairs (`main.tex:380`). -/
@[expose]
def comp {X Y Z : C} (f : EPPair X Y) (g : EPPair Y Z) : EPPair X Z where
  e := f.e ≫ g.e
  p := g.p ≫ f.p
  e_comp_p := by
    rw [Category.assoc, ← Category.assoc g.e, g.e_comp_p, Category.id_comp, f.e_comp_p]
  p_comp_e := by
    calc
      (g.p ≫ f.p) ≫ (f.e ≫ g.e) = g.p ≫ (f.p ≫ f.e) ≫ g.e := by simp only [Category.assoc]
      _ ≤ g.p ≫ 𝟙 Y ≫ g.e := comp_le_comp le_rfl (comp_le_comp f.p_comp_e le_rfl)
      _ = g.p ≫ g.e := by rw [Category.id_comp]
      _ ≤ 𝟙 Z := g.p_comp_e

/-- Embedding of `EPPair.comp`. -/
@[simp]
theorem comp_e {X Y Z : C} (f : EPPair X Y) (g : EPPair Y Z) : (f.comp g).e = f.e ≫ g.e :=
  rfl

/-- Projection of `EPPair.comp`. -/
@[simp]
theorem comp_p {X Y Z : C} (f : EPPair X Y) (g : EPPair Y Z) : (f.comp g).p = g.p ≫ f.p :=
  rfl

/-- Every isomorphism yields an embedding-projection pair. -/
@[expose]
def ofIso {X Y : C} (i : X ≅ Y) : EPPair X Y where
  e := i.hom
  p := i.inv
  e_comp_p := i.hom_inv_id
  p_comp_e := le_of_eq i.inv_hom_id

/-- Embedding of `EPPair.ofIso`. -/
@[simp]
theorem ofIso_e {X Y : C} (i : X ≅ Y) : (ofIso i).e = i.hom :=
  rfl

/-- Projection of `EPPair.ofIso`. -/
@[simp]
theorem ofIso_p {X Y : C} (i : X ≅ Y) : (ofIso i).p = i.inv :=
  rfl

/-- Every embedding is a monomorphism (`main.tex:788`). -/
theorem mono_e {X Y : C} (f : EPPair X Y) : Mono f.e where
  right_cancellation {W} g h hgh := by
    calc
      g = g ≫ (f.e ≫ f.p) := by rw [f.e_comp_p, Category.comp_id]
      _ = (g ≫ f.e) ≫ f.p := by rw [Category.assoc]
      _ = (h ≫ f.e) ≫ f.p := by rw [hgh]
      _ = h := by rw [Category.assoc, f.e_comp_p, Category.comp_id]

/-- Every projection is an epimorphism. -/
theorem epi_p {X Y : C} (f : EPPair X Y) : Epi f.p where
  left_cancellation {Z} g h hgh := by
    calc
      g = (f.e ≫ f.p) ≫ g := by rw [f.e_comp_p, Category.id_comp]
      _ = f.e ≫ (f.p ≫ g) := by rw [Category.assoc]
      _ = f.e ≫ (f.p ≫ h) := by rw [hgh]
      _ = h := by rw [← Category.assoc, f.e_comp_p, Category.id_comp]

/-- The projection of a composite embedding-projection pair is the reversed composite. -/
theorem comp_p_eq {X Y Z : C} {f : EPPair X Y} {g : EPPair Y Z} {h : EPPair X Z}
    (he : f.e ≫ g.e = h.e) : g.p ≫ f.p = h.p :=
  p_unique (f := f.comp g) (g := h) he

end EPPair

/-- The subcategory `CEmb C` (`\mathcal{C}^e`, `main.tex:380-382`) of objects of `C` and
embeddings (represented by their uniquely determined embedding-projection pairs). -/
@[ext]
structure CEmb (C : Type u) where
  /-- The underlying object of `C`. -/
  obj : C

instance instCategoryCEmb : Category.{v} (CEmb C) where
  Hom X Y := EPPair X.obj Y.obj
  id X := EPPair.id X.obj
  comp f g := f.comp g
  id_comp _ := EPPair.ext_e (Category.id_comp _)
  comp_id _ := EPPair.ext_e (Category.comp_id _)
  assoc _ _ _ := EPPair.ext_e (Category.assoc _ _ _)

/-- The subcategory `CProj C` (`\mathcal{C}^p`, `main.tex:380-382`) of objects of `C` and
projections. -/
@[ext]
structure CProj (C : Type u) where
  /-- The underlying object of `C`. -/
  obj : C

instance instCategoryCProj : Category.{v} (CProj C) where
  Hom X Y := EPPair Y.obj X.obj
  id X := EPPair.id X.obj
  comp f g := g.comp f
  id_comp _ := EPPair.ext_e (Category.comp_id _)
  comp_id _ := EPPair.ext_e (Category.id_comp _)
  assoc _ _ _ := EPPair.ext_e (Category.assoc _ _ _).symm

end EPPairs

section EPFunctors

/-- The forgetful functor `CEmb C ⥤ C` taking an embedding-projection pair to its embedding. -/
@[expose]
def cEmbForget (C : Type u) [Category.{v} C] [CpoCategory C] : CEmb C ⥤ C where
  obj X := X.obj
  map f := f.e

/-- Object action of `cEmbForget`. -/
@[simp]
theorem cEmbForget_obj {C : Type u} [Category.{v} C] [CpoCategory C] (X : CEmb C) :
    (cEmbForget C).obj X = X.obj :=
  rfl

/-- Morphism action of `cEmbForget`. -/
@[simp]
theorem cEmbForget_map {C : Type u} [Category.{v} C] [CpoCategory C] {X Y : CEmb C} (f : X ⟶ Y) :
    (cEmbForget C).map f = f.e :=
  rfl

instance instFaithfulCEmbForget {C : Type u} [Category.{v} C] [CpoCategory C] :
    (cEmbForget C).Faithful where
  map_injective h := EPPair.ext_e h

/-- The forgetful functor `CProj C ⥤ C` taking an embedding-projection pair to its projection. -/
@[expose]
def cProjForget (C : Type u) [Category.{v} C] [CpoCategory C] : CProj C ⥤ C where
  obj X := X.obj
  map f := f.p

/-- Object action of `cProjForget`. -/
@[simp]
theorem cProjForget_obj {C : Type u} [Category.{v} C] [CpoCategory C] (X : CProj C) :
    (cProjForget C).obj X = X.obj :=
  rfl

/-- Morphism action of `cProjForget`. -/
@[simp]
theorem cProjForget_map {C : Type u} [Category.{v} C] [CpoCategory C] {X Y : CProj C} (f : X ⟶ Y) :
    (cProjForget C).map f = f.p :=
  rfl

instance instFaithfulCProjForget {C : Type u} [Category.{v} C] [CpoCategory C] :
    (cProjForget C).Faithful where
  map_injective h := EPPair.ext_p h

/-- Contravariant equivalence `(CEmb C)ᵒᵖ ≌ CProj C` (`main.tex:380-382`). -/
@[expose]
def cEmbOpEquivCProj (C : Type u) [Category.{v} C] [CpoCategory C] : (CEmb C)ᵒᵖ ≌ CProj C where
  functor :=
    { obj := fun X ↦ ⟨X.unop.obj⟩
      map := fun f ↦ f.unop }
  inverse :=
    { obj := fun X ↦ Opposite.op ⟨X.obj⟩
      map := fun f ↦ f.op }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

/-- In a pointed `CPO`-category, `⊥ : ⊤_ C ⟶ Y` is an embedding with projection
`terminal.from Y` (`main.tex:427-428`). -/
@[expose]
noncomputable def EPPair.botFromTerminal {C : Type u} [Category.{v} C] [PointedCpoCategory C]
    (Y : C) : EPPair (⊤_ C) Y where
  e := ⊥
  p := terminal.from Y
  e_comp_p := terminal.hom_ext _ _
  p_comp_e := by
    rw [comp_bot_eq]
    exact bot_le

/-- Embedding of `EPPair.botFromTerminal`. -/
@[simp]
theorem EPPair.botFromTerminal_e {C : Type u} [Category.{v} C] [PointedCpoCategory C] (Y : C) :
    (EPPair.botFromTerminal Y).e = ⊥ :=
  rfl

/-- Projection of `EPPair.botFromTerminal`. -/
@[simp]
theorem EPPair.botFromTerminal_p {C : Type u} [Category.{v} C] [PointedCpoCategory C] (Y : C) :
    (EPPair.botFromTerminal Y).p = terminal.from Y :=
  rfl

/-- `EPPair.botFromTerminal Y` is the unique embedding from `⊤_ C` to `Y` (`main.tex:433`). -/
theorem EPPair.eq_botFromTerminal {C : Type u} [Category.{v} C] [PointedCpoCategory C] {Y : C}
    (f : EPPair (⊤_ C) Y) : f = EPPair.botFromTerminal Y :=
  EPPair.ext_p (terminal.hom_ext f.p (terminal.from Y))

/-- The terminal object `1` of a pointed `CPO`-category `C` is initial in `CEmb C`
(`main.tex:433`). -/
noncomputable def isInitialTerminalCEmb {C : Type u} [Category.{v} C] [PointedCpoCategory C] :
    IsInitial (CEmb.mk (⊤_ C)) :=
  IsInitial.ofUniqueHom (fun Y ↦ EPPair.botFromTerminal Y.obj)
    fun _ f ↦ EPPair.eq_botFromTerminal f

/-- The covariant functor `F^e : CEmb C ⥤ CEmb C` induced by a mixed-variance `CPO`-functor
`F : Cᵒᵖ × C ⥤ C` (`main.tex:383-388`), sending `X` to `F(X, X)` and `(f^e, f^p)` to
`(F(f^p, f^e), F(f^e, f^p))`. -/
abbrev epFunctor {C : Type u} [Category.{v} C] [CpoCategory C] (F : Cᵒᵖ × C ⥤ C) [CpoFunctor F] :
    CEmb C ⥤ CEmb C where
  obj X := ⟨F.obj (Opposite.op X.obj, X.obj)⟩
  map {X Y} f :=
    { e := F.map (f.p.op, f.e)
      p := F.map (f.e.op, f.p)
      e_comp_p := by
        rw [← F.map_comp]
        change F.map (((f.e ≫ f.p).op, f.e ≫ f.p) :
          (Opposite.op X.obj, X.obj) ⟶ (Opposite.op X.obj, X.obj)) = _
        rw [f.e_comp_p, op_id]
        exact F.map_id (Opposite.op X.obj, X.obj)
      p_comp_e := by
        rw [← F.map_comp]
        change F.map (((f.p ≫ f.e).op, f.p ≫ f.e) :
          (Opposite.op Y.obj, Y.obj) ⟶ (Opposite.op Y.obj, Y.obj)) ≤ _
        calc
          F.map (((f.p ≫ f.e).op, f.p ≫ f.e) :
              (Opposite.op Y.obj, Y.obj) ⟶ (Opposite.op Y.obj, Y.obj))
              ≤ F.map (((𝟙 Y.obj).op, 𝟙 Y.obj) :
                (Opposite.op Y.obj, Y.obj) ⟶ (Opposite.op Y.obj, Y.obj)) :=
            CpoFunctor.map_le_map F ⟨f.p_comp_e, f.p_comp_e⟩
          _ = 𝟙 _ := by
            rw [op_id]
            exact F.map_id (Opposite.op Y.obj, Y.obj) }
  map_id X := by
    apply EPPair.ext_e
    change F.map (((𝟙 X.obj).op, 𝟙 X.obj) :
      (Opposite.op X.obj, X.obj) ⟶ (Opposite.op X.obj, X.obj)) = _
    rw [op_id]
    exact F.map_id (Opposite.op X.obj, X.obj)
  map_comp {X Y Z} f g := by
    apply EPPair.ext_e
    change F.map (((g.p ≫ f.p).op, f.e ≫ g.e) :
        (Opposite.op X.obj, X.obj) ⟶ (Opposite.op Z.obj, Z.obj)) =
      F.map ((f.p.op, f.e) : (Opposite.op X.obj, X.obj) ⟶ (Opposite.op Y.obj, Y.obj)) ≫
      F.map ((g.p.op, g.e) : (Opposite.op Y.obj, Y.obj) ⟶ (Opposite.op Z.obj, Z.obj))
    rw [op_comp, ← F.map_comp]
    rfl

end EPFunctors

/-! ### Chains of Embeddings and Bilimits (`thm:bilimit-definition`, `main.tex:397-414`) -/

section Bilimits

variable {C : Type u} [Category.{v} C] [CpoCategory C]

/-- The underlying diagram of embeddings `X^e : ℕ ⥤ C` of a chain `X : ℕ ⥤ CEmb C`. -/
abbrev embDiagram (X : ℕ ⥤ CEmb C) : ℕ ⥤ C :=
  X ⋙ cEmbForget C

/-- The corresponding contravariant diagram of projections `X^p : ℕᵒᵖ ⥤ C` (`main.tex:400`). -/
abbrev projDiagram (X : ℕ ⥤ CEmb C) : ℕᵒᵖ ⥤ C where
  obj n := (X.obj n.unop).obj
  map f := (X.map f.unop).p
  map_id _ := by
    change (X.map (𝟙 _)).p = 𝟙 _
    rw [X.map_id]
    rfl
  map_comp f g := by
    change (X.map (g.unop ≫ f.unop)).p = (X.map f.unop).p ≫ (X.map g.unop).p
    rw [X.map_comp]
    rfl

/-- A cocone of embeddings `f^e : X^e → Δ A` over a chain of embeddings `X` (`main.tex:406`). -/
@[ext]
structure EmbCocone (X : ℕ ⥤ CEmb C) (A : C) where
  /-- The component embedding-projection pair at each level `n`. -/
  ep : ∀ n : ℕ, EPPair (X.obj n).obj A
  /-- Cocone commutativity for embeddings: `X^e_{m ≤ n} ≫ f_n^e = f_m^e`. -/
  comm : ∀ {m n : ℕ} (h : m ≤ n), (X.map (homOfLE h)).e ≫ (ep n).e = (ep m).e

/-- A cone of projections `f^p : Δ A → X^p` over a chain of embeddings `X` (`main.tex:408`). -/
@[ext]
structure ProjCone (X : ℕ ⥤ CEmb C) (A : C) where
  /-- The component embedding-projection pair at each level `n`. -/
  ep : ∀ n : ℕ, EPPair (X.obj n).obj A
  /-- Cone commutativity for projections: `f_n^p ≫ X^p_{m ≤ n} = f_m^p`. -/
  comm : ∀ {m n : ℕ} (h : m ≤ n), (ep n).p ≫ (X.map (homOfLE h)).p = (ep m).p

namespace EmbCocone

variable {X : ℕ ⥤ CEmb C} {A : C}

/-- In a cocone of embeddings, the projections automatically form a cone of projections. -/
theorem comm_p (b : EmbCocone X A) {m n : ℕ} (h : m ≤ n) :
    (b.ep n).p ≫ (X.map (homOfLE h)).p = (b.ep m).p :=
  EPPair.comp_p_eq (b.comm h)

/-- View a cocone of embeddings as a cone of projections. -/
@[expose]
def toProjCone (b : EmbCocone X A) : ProjCone X A where
  ep := b.ep
  comm h := b.comm_p h

/-- The underlying `Cocone` of `embDiagram X` in `C`. -/
@[expose]
def toCocone (b : EmbCocone X A) : Cocone (embDiagram X) where
  pt := A
  ι :=
    { app := fun n ↦ (b.ep n).e
      naturality := fun {m n} f ↦ by
        have hf : f = homOfLE (leOfHom f) := (homOfLE_leOfHom f).symm
        rw [hf]
        change (X.map (homOfLE (leOfHom f))).e ≫ (b.ep n).e = (b.ep m).e ≫ 𝟙 A
        rw [Category.comp_id]
        exact b.comm (leOfHom f) }

/-- The underlying `Cone` of `projDiagram X` in `C`. -/
@[expose]
def toCone (b : EmbCocone X A) : Cone (projDiagram X) where
  pt := A
  π :=
    { app := fun n ↦ (b.ep n.unop).p
      naturality := fun {m n} f ↦ by
        have hf : f.unop = homOfLE (leOfHom f.unop) := (homOfLE_leOfHom f.unop).symm
        change 𝟙 A ≫ (b.ep n.unop).p = (b.ep m.unop).p ≫ (X.map f.unop).p
        rw [Category.id_comp, hf]
        exact (b.comm_p (leOfHom f.unop)).symm }

/-- The increasing chain `n ↦ f_n^p ≫ f_n^e` (in math notation `f_n^e ∘ f_n^p`) of idempotents
on `A` (`main.tex:407`). -/
@[expose]
def idempotentChain (b : EmbCocone X A) : Chain (A ⟶ A) where
  toFun n := (b.ep n).p ≫ (b.ep n).e
  monotone' m n h := by
    calc
      (b.ep m).p ≫ (b.ep m).e
          = ((b.ep n).p ≫ (X.map (homOfLE h)).p) ≫ ((X.map (homOfLE h)).e ≫ (b.ep n).e) := by
            rw [b.comm_p h, b.comm h]
      _ = (b.ep n).p ≫ ((X.map (homOfLE h)).p ≫ (X.map (homOfLE h)).e) ≫ (b.ep n).e := by
            simp only [Category.assoc]
      _ ≤ (b.ep n).p ≫ 𝟙 (X.obj n).obj ≫ (b.ep n).e :=
            comp_le_comp le_rfl (comp_le_comp (X.map (homOfLE h)).p_comp_e le_rfl)
      _ = (b.ep n).p ≫ (b.ep n).e := by rw [Category.id_comp]

/-- Action of a functor `G : CEmb C ⥤ CEmb D` on a cocone of embeddings. -/
@[expose]
def map {D : Type u} [Category.{v} D] [CpoCategory D] (b : EmbCocone X A)
    (G : CEmb C ⥤ CEmb D) : EmbCocone (X ⋙ G) (G.obj ⟨A⟩).obj where
  ep n := G.map (b.ep n)
  comm {m n} h := by
    have hc : X.map (homOfLE h) ≫ b.ep n = b.ep m := EPPair.ext_e (b.comm h)
    have hmap : G.map (X.map (homOfLE h)) ≫ G.map (b.ep n) = G.map (b.ep m) := by
      rw [← G.map_comp, hc]
    exact congrArg EPPair.e hmap

end EmbCocone

/-- View a cone of projections as a cocone of embeddings. -/
@[expose]
def ProjCone.toEmbCocone {X : ℕ ⥤ CEmb C} {A : C} (b : ProjCone X A) : EmbCocone X A where
  ep := b.ep
  comm h := EPPair.e_unique (f := (X.map (homOfLE h)).comp (b.ep _)) (g := b.ep _) (b.comm h)

/-- The bilimit condition (`main.tex:407`): `ωSup_n (f_n^p ≫ f_n^e) = 𝟙 A` (in mathematical
notation, `lim_n f_n^e ∘ f_n^p = 1_A`). -/
def IsBilimit {X : ℕ ⥤ CEmb C} {A : C} (b : EmbCocone X A) : Prop :=
  ωSup b.idempotentChain = 𝟙 A

/-- Characterization of `IsBilimit`. -/
theorem isBilimit_iff {X : ℕ ⥤ CEmb C} {A : C} (b : EmbCocone X A) :
    IsBilimit b ↔ ωSup b.idempotentChain = 𝟙 A := by
  unfold IsBilimit
  rfl

/-- If `b` is a bilimit cocone of embeddings, then `b.toCocone` is a colimiting cocone in `C`
(`main.tex:411`). -/
def IsBilimit.isColimit {X : ℕ ⥤ CEmb C} {A : C} {b : EmbCocone X A} (hb : IsBilimit b) :
    IsColimit b.toCocone where
  desc s :=
    let sι : ∀ n : ℕ, (X.obj n).obj ⟶ s.pt := fun n ↦ s.ι.app n
    ωSup
      { toFun := fun n ↦ (b.ep n).p ≫ sι n
        monotone' := fun m n h ↦ by
          have hs : (X.map (homOfLE h)).e ≫ sι n = sι m := s.w (homOfLE h)
          calc
            (b.ep m).p ≫ sι m
                = ((b.ep n).p ≫ (X.map (homOfLE h)).p) ≫ ((X.map (homOfLE h)).e ≫ sι n) := by
                  rw [b.comm_p h, hs]
            _ = (b.ep n).p ≫ ((X.map (homOfLE h)).p ≫ (X.map (homOfLE h)).e) ≫ sι n := by
                  simp only [Category.assoc]
            _ ≤ (b.ep n).p ≫ 𝟙 (X.obj n).obj ≫ sι n :=
                  comp_le_comp le_rfl (comp_le_comp (X.map (homOfLE h)).p_comp_e le_rfl)
            _ = (b.ep n).p ≫ sι n := by rw [Category.id_comp] }
  fac s k := by
    let sι : ∀ n : ℕ, (X.obj n).obj ⟶ s.pt := fun n ↦ s.ι.app n
    change (b.ep k).e ≫ ωSup { toFun := fun n ↦ (b.ep n).p ≫ sι n, monotone' := _ } = sι k
    rw [comp_ωSup]
    apply ωSup_eq_of_eventually_const _ (sι k) (N := k)
    intro n hkn
    change (b.ep k).e ≫ (b.ep n).p ≫ sι n = sι k
    have hs : (X.map (homOfLE hkn)).e ≫ sι n = sι k := s.w (homOfLE hkn)
    rw [← b.comm hkn, Category.assoc, ← Category.assoc (b.ep n).e, (b.ep n).e_comp_p,
      Category.id_comp, hs]
  uniq s m hm := by
    let m' : A ⟶ s.pt := m
    change m' = _
    rw [← Category.id_comp m', ← (isBilimit_iff b).1 hb, ωSup_comp]
    congr 1
    ext n
    change ((b.ep n).p ≫ (b.ep n).e) ≫ m' = (b.ep n).p ≫ s.ι.app n
    rw [Category.assoc]
    congr 1
    exact hm n

/-- If `b` is a bilimit cocone of embeddings, then `b.toCone` is a limiting cone in `C`
(`main.tex:412`). -/
def IsBilimit.isLimit {X : ℕ ⥤ CEmb C} {A : C} {b : EmbCocone X A} (hb : IsBilimit b) :
    IsLimit b.toCone where
  lift s :=
    ωSup
      { toFun := fun n ↦ s.π.app (Opposite.op n) ≫ (b.ep n).e
        monotone' := fun m n h ↦ by
          have hs : s.π.app (Opposite.op n) ≫ (X.map (homOfLE h)).p = s.π.app (Opposite.op m) :=
            s.w (homOfLE h).op
          calc
            s.π.app (Opposite.op m) ≫ (b.ep m).e
                = (s.π.app (Opposite.op n) ≫ (X.map (homOfLE h)).p) ≫
                    ((X.map (homOfLE h)).e ≫ (b.ep n).e) := by
                  rw [hs, b.comm h]
            _ = s.π.app (Opposite.op n) ≫ ((X.map (homOfLE h)).p ≫ (X.map (homOfLE h)).e) ≫
                  (b.ep n).e := by
                  simp only [Category.assoc]
            _ ≤ s.π.app (Opposite.op n) ≫ 𝟙 (X.obj n).obj ≫ (b.ep n).e :=
                  comp_le_comp le_rfl (comp_le_comp (X.map (homOfLE h)).p_comp_e le_rfl)
            _ = s.π.app (Opposite.op n) ≫ (b.ep n).e := by rw [Category.id_comp] }
  fac s k := by
    rw [ωSup_comp]
    apply ωSup_eq_of_eventually_const _ (s.π.app k) (N := k.unop)
    intro n hkn
    change (s.π.app (Opposite.op n) ≫ (b.ep n).e) ≫ (b.ep k.unop).p = s.π.app k
    have hs : s.π.app (Opposite.op n) ≫ (X.map (homOfLE hkn)).p = s.π.app k := s.w (homOfLE hkn).op
    rw [← b.comm_p hkn, Category.assoc, ← Category.assoc (b.ep n).e, (b.ep n).e_comp_p,
      Category.id_comp]
    exact hs
  uniq s m hm := by
    let m' : s.pt ⟶ A := m
    change m' = _
    rw [← Category.comp_id m', ← (isBilimit_iff b).1 hb, comp_ωSup]
    congr 1
    ext n
    change m' ≫ ((b.ep n).p ≫ (b.ep n).e) = s.π.app (Opposite.op n) ≫ (b.ep n).e
    rw [← Category.assoc]
    congr 1
    exact hm (Opposite.op n)

/-- Auxiliary transition morphism between levels `i` and `k` of a chain of embeddings:
`X^e_{i ≤ k}` when `i ≤ k`, and `X^p_{k ≤ i}` when `k ≤ i`. -/
private def embChainBridge (X : ℕ ⥤ CEmb C) (i k : ℕ) : (X.obj i).obj ⟶ (X.obj k).obj :=
  if h : i ≤ k then (X.map (homOfLE h)).e else (X.map (homOfLE (Nat.le_of_not_ge h))).p

private theorem embChainBridge_of_le (X : ℕ ⥤ CEmb C) {i k : ℕ} (h : i ≤ k) :
    embChainBridge X i k = (X.map (homOfLE h)).e :=
  dite_eq_left h

private theorem embChainBridge_of_ge (X : ℕ ⥤ CEmb C) {i k : ℕ} (h : k ≤ i) :
    embChainBridge X i k = (X.map (homOfLE h)).p := by
  by_cases hik : i ≤ k
  · have heq : i = k := le_antisymm hik h
    subst heq
    rw [embChainBridge_of_le X le_rfl]
    change (X.map (𝟙 i)).e = (X.map (𝟙 i)).p
    rw [X.map_id]
    rfl
  · exact dite_eq_right hik

private theorem embChainBridge_self (X : ℕ ⥤ CEmb C) (k : ℕ) :
    embChainBridge X k k = 𝟙 (X.obj k).obj := by
  rw [embChainBridge_of_le X le_rfl]
  change (X.map (𝟙 k)).e = 𝟙 _
  rw [X.map_id]
  rfl

private theorem emb_comp_bridge (X : ℕ ⥤ CEmb C) {i j : ℕ} (hij : i ≤ j) (k : ℕ) :
    (X.map (homOfLE hij)).e ≫ embChainBridge X j k = embChainBridge X i k := by
  by_cases hjk : j ≤ k
  · rw [embChainBridge_of_le X hjk, embChainBridge_of_le X (hij.trans hjk)]
    change ((X.map (homOfLE hij)) ≫ (X.map (homOfLE hjk))).e = _
    rw [← X.map_comp, homOfLE_comp]
  · have hkj : k ≤ j := Nat.le_of_not_ge hjk
    rw [embChainBridge_of_ge X hkj]
    by_cases hik : i ≤ k
    · rw [embChainBridge_of_le X hik]
      have hcomp : X.map (homOfLE hij) = X.map (homOfLE hik) ≫ X.map (homOfLE hkj) := by
        rw [← X.map_comp, homOfLE_comp]
      rw [hcomp]
      change ((X.map (homOfLE hik)).e ≫ (X.map (homOfLE hkj)).e) ≫ (X.map (homOfLE hkj)).p = _
      rw [Category.assoc, (X.map (homOfLE hkj)).e_comp_p, Category.comp_id]
    · have hki : k ≤ i := Nat.le_of_not_ge hik
      rw [embChainBridge_of_ge X hki]
      have hcomp : X.map (homOfLE hkj) = X.map (homOfLE hki) ≫ X.map (homOfLE hij) := by
        rw [← X.map_comp, homOfLE_comp]
      rw [hcomp]
      change (X.map (homOfLE hij)).e ≫ ((X.map (homOfLE hij)).p ≫ (X.map (homOfLE hki)).p) = _
      rw [← Category.assoc, (X.map (homOfLE hij)).e_comp_p, Category.id_comp]

private theorem bridge_comp_proj (X : ℕ ⥤ CEmb C) (k : ℕ) {i j : ℕ} (hij : i ≤ j) :
    embChainBridge X k j ≫ (X.map (homOfLE hij)).p = embChainBridge X k i := by
  by_cases hkj : k ≤ j
  · rw [embChainBridge_of_le X hkj]
    by_cases hki : k ≤ i
    · rw [embChainBridge_of_le X hki]
      have hcomp : X.map (homOfLE hkj) = X.map (homOfLE hki) ≫ X.map (homOfLE hij) := by
        rw [← X.map_comp, homOfLE_comp]
      rw [hcomp]
      change ((X.map (homOfLE hki)).e ≫ (X.map (homOfLE hij)).e) ≫ (X.map (homOfLE hij)).p = _
      rw [Category.assoc, (X.map (homOfLE hij)).e_comp_p, Category.comp_id]
    · have hik : i ≤ k := Nat.le_of_not_ge hki
      rw [embChainBridge_of_ge X hik]
      have hcomp : X.map (homOfLE hij) = X.map (homOfLE hik) ≫ X.map (homOfLE hkj) := by
        rw [← X.map_comp, homOfLE_comp]
      rw [hcomp]
      change (X.map (homOfLE hkj)).e ≫ ((X.map (homOfLE hkj)).p ≫ (X.map (homOfLE hik)).p) = _
      rw [← Category.assoc, (X.map (homOfLE hkj)).e_comp_p, Category.id_comp]
  · have hjk : j ≤ k := Nat.le_of_not_ge hkj
    rw [embChainBridge_of_ge X hjk, embChainBridge_of_ge X (hij.trans hjk)]
    change ((X.map (homOfLE hij)) ≫ (X.map (homOfLE hjk))).p = _
    rw [← X.map_comp, homOfLE_comp]

/-- Any colimit cocone of `embDiagram X` in `C` is a bilimit cocone of embeddings
(`thm:bilimit-definition`, (1) ⇒ (3), `main.tex:404-413`). -/
def embCoconeOfIsColimit {X : ℕ ⥤ CEmb C} {c : Cocone (embDiagram X)} (hc : IsColimit c) :
    { b : EmbCocone X c.pt // b.toCocone = c ∧ IsBilimit b } := by
  let coconeK : ∀ k : ℕ, Cocone (embDiagram X) := fun k ↦
    { pt := (X.obj k).obj
      ι :=
        { app := fun i ↦ embChainBridge X i k
          naturality := fun {i j} f ↦ by
            have hf : f = homOfLE (leOfHom f) := (homOfLE_leOfHom f).symm
            rw [hf]
            change (X.map (homOfLE (leOfHom f))).e ≫ embChainBridge X j k =
              embChainBridge X i k ≫ 𝟙 _
            rw [Category.comp_id]
            exact emb_comp_bridge X (leOfHom f) k } }
  let cι : ∀ n : ℕ, (X.obj n).obj ⟶ c.pt := fun n ↦ c.ι.app n
  let fp : ∀ k : ℕ, c.pt ⟶ (X.obj k).obj := fun k ↦ hc.desc (coconeK k)
  have hfp_fac : ∀ k i : ℕ, cι i ≫ fp k = embChainBridge X i k :=
    fun k i ↦ hc.fac (coconeK k) i
  have hfp_cone : ∀ {k m : ℕ} (h : k ≤ m), fp m ≫ (X.map (homOfLE h)).p = fp k := by
    intro k m h
    apply hc.hom_ext
    intro i
    change cι i ≫ fp m ≫ (X.map (homOfLE h)).p = cι i ≫ fp k
    rw [← Category.assoc, hfp_fac m i, hfp_fac k i]
    exact bridge_comp_proj X i h
  let idempCh : Chain (c.pt ⟶ c.pt) :=
    { toFun := fun k ↦ fp k ≫ cι k
      monotone' := fun k m h ↦ by
        have hc_comm : (X.map (homOfLE h)).e ≫ cι m = cι k := c.w (homOfLE h)
        calc
          fp k ≫ cι k
              = (fp m ≫ (X.map (homOfLE h)).p) ≫ ((X.map (homOfLE h)).e ≫ cι m) := by
                rw [hfp_cone h, hc_comm]
          _ = fp m ≫ ((X.map (homOfLE h)).p ≫ (X.map (homOfLE h)).e) ≫ cι m := by
                simp only [Category.assoc]
          _ ≤ fp m ≫ 𝟙 (X.obj m).obj ≫ cι m :=
                comp_le_comp le_rfl (comp_le_comp (X.map (homOfLE h)).p_comp_e le_rfl)
          _ = fp m ≫ cι m := by rw [Category.id_comp] }
  have hsup_eq_id : ωSup idempCh = 𝟙 c.pt := by
    apply hc.hom_ext
    intro i
    change cι i ≫ ωSup idempCh = cι i ≫ 𝟙 c.pt
    rw [Category.comp_id, comp_ωSup]
    apply ωSup_eq_of_eventually_const _ (cι i) (N := i)
    intro k hik
    change cι i ≫ fp k ≫ cι k = cι i
    rw [← Category.assoc, hfp_fac k i, embChainBridge_of_le X hik]
    exact c.w (homOfLE hik)
  let b : EmbCocone X c.pt :=
    { ep := fun k ↦
        { e := c.ι.app k
          p := fp k
          e_comp_p := by
            have hkk : c.ι.app k ≫ fp k = embChainBridge X k k := hfp_fac k k
            rw [embChainBridge_self] at hkk
            exact hkk
          p_comp_e := by
            rw [← hsup_eq_id]
            exact le_ωSup idempCh k }
      comm := fun {m n} h ↦ c.w (homOfLE h) }
  refine ⟨b, ?_, (isBilimit_iff b).2 hsup_eq_id⟩
  cases c
  rfl

/-- Any limit cone of `projDiagram X` in `C` comes from a bilimit cocone of embeddings
(`thm:bilimit-definition`, (2) ⇒ (4), `main.tex:405-413`). -/
def embCoconeOfIsLimit {X : ℕ ⥤ CEmb C} {c : Cone (projDiagram X)} (hc : IsLimit c) :
    { b : EmbCocone X c.pt // b.toCone = c ∧ IsBilimit b } := by
  let coneK : ∀ k : ℕ, Cone (projDiagram X) := fun k ↦
    { pt := (X.obj k).obj
      π :=
        { app := fun i ↦ embChainBridge X k i.unop
          naturality := fun {i j} f ↦ by
            have hf : f.unop = homOfLE (leOfHom f.unop) := (homOfLE_leOfHom f.unop).symm
            change 𝟙 _ ≫ embChainBridge X k j.unop = embChainBridge X k i.unop ≫ (X.map f.unop).p
            rw [Category.id_comp, hf]
            exact (bridge_comp_proj X k (leOfHom f.unop)).symm } }
  let fe : ∀ k : ℕ, (X.obj k).obj ⟶ c.pt := fun k ↦ hc.lift (coneK k)
  have hfe_fac : ∀ k i : ℕ, fe k ≫ c.π.app (Opposite.op i) = embChainBridge X k i :=
    fun k i ↦ hc.fac (coneK k) (Opposite.op i)
  have hfe_cocone : ∀ {k m : ℕ} (h : k ≤ m), (X.map (homOfLE h)).e ≫ fe m = fe k := by
    intro k m h
    apply hc.hom_ext
    intro i
    rw [Category.assoc, hfe_fac m i.unop, hfe_fac k i.unop]
    exact emb_comp_bridge X h i.unop
  let idempCh : Chain (c.pt ⟶ c.pt) :=
    { toFun := fun k ↦ c.π.app (Opposite.op k) ≫ fe k
      monotone' := fun k m h ↦ by
        have hc_comm : c.π.app (Opposite.op m) ≫ (X.map (homOfLE h)).p =
            c.π.app (Opposite.op k) := c.w (homOfLE h).op
        calc
          c.π.app (Opposite.op k) ≫ fe k
              = (c.π.app (Opposite.op m) ≫ (X.map (homOfLE h)).p) ≫
                  ((X.map (homOfLE h)).e ≫ fe m) := by
                rw [hc_comm, hfe_cocone h]
          _ = c.π.app (Opposite.op m) ≫ ((X.map (homOfLE h)).p ≫ (X.map (homOfLE h)).e) ≫
                fe m := by
                simp only [Category.assoc]
          _ ≤ c.π.app (Opposite.op m) ≫ 𝟙 (X.obj m).obj ≫ fe m :=
                comp_le_comp le_rfl (comp_le_comp (X.map (homOfLE h)).p_comp_e le_rfl)
          _ = c.π.app (Opposite.op m) ≫ fe m := by rw [Category.id_comp] }
  have hsup_eq_id : ωSup idempCh = 𝟙 c.pt := by
    apply hc.hom_ext
    intro i
    rw [Category.id_comp, ωSup_comp]
    apply ωSup_eq_of_eventually_const _ (c.π.app i) (N := i.unop)
    intro k hik
    change (c.π.app (Opposite.op k) ≫ fe k) ≫ c.π.app i = c.π.app i
    rw [Category.assoc, hfe_fac k i.unop, embChainBridge_of_ge X hik]
    exact c.w (homOfLE hik).op
  let b : EmbCocone X c.pt :=
    { ep := fun k ↦
        { e := fe k
          p := c.π.app (Opposite.op k)
          e_comp_p := by
            have hkk := hfe_fac k k
            rw [embChainBridge_self] at hkk
            exact hkk
          p_comp_e := by
            rw [← hsup_eq_id]
            exact le_ωSup idempCh k }
      comm := fun h ↦ hfe_cocone h }
  refine ⟨b, ?_, (isBilimit_iff b).2 hsup_eq_id⟩
  cases c
  rfl

/-- Theorem `thm:bilimit-definition` (`main.tex:397-414`, Smyth–Plotkin limit-colimit
coincidence): for a chain of embeddings `X : ℕ ⥤ CEmb C` and object `A : C`, the following four
conditions are equivalent:
1. `A` is a colimit of `X^e` in `C`;
2. `A` is a limit of `X^p` in `C`;
3. there is a cocone of embeddings `f^e : X^e → Δ A` with `ωSup_i (f_i^p ≫ f_i^e) = 𝟙 A`;
4. there is a cone of projections `f^p : Δ A → X^p` with `ωSup_i (f_i^p ≫ f_i^e) = 𝟙 A`. -/
theorem bilimit_tfae (X : ℕ ⥤ CEmb C) (A : C) :
    List.TFAE
      [ ∃ c : Cocone (embDiagram X), c.pt = A ∧ Nonempty (IsColimit c),
        ∃ c : Cone (projDiagram X), c.pt = A ∧ Nonempty (IsLimit c),
        ∃ b : EmbCocone X A, IsBilimit b,
        ∃ b : ProjCone X A, IsBilimit b.toEmbCocone ] := by
  tfae_have 1 → 3 := by
    rintro ⟨c, rfl, ⟨hc⟩⟩
    obtain ⟨b, _, hb⟩ := embCoconeOfIsColimit hc
    exact ⟨b, hb⟩
  tfae_have 3 → 4 := by
    rintro ⟨b, hb⟩
    exact ⟨b.toProjCone, hb⟩
  tfae_have 4 → 2 := by
    rintro ⟨b, hb⟩
    exact ⟨b.toEmbCocone.toCone, rfl, ⟨hb.isLimit⟩⟩
  tfae_have 2 → 3 := by
    rintro ⟨c, rfl, ⟨hc⟩⟩
    obtain ⟨b, _, hb⟩ := embCoconeOfIsLimit hc
    exact ⟨b, hb⟩
  tfae_have 3 → 1 := by
    rintro ⟨b, hb⟩
    exact ⟨b.toCocone, rfl, ⟨hb.isColimit⟩⟩
  tfae_finish

/-- Preservation of bilimits by `F^e` (`main.tex:416-417`): if `b` is a bilimit cocone of
embeddings in `C`, then `b.map (epFunctor F)` is a bilimit cocone in `C`. -/
theorem epFunctor_preserves_bilimit (F : Cᵒᵖ × C ⥤ C) [CpoFunctor F]
    {X : ℕ ⥤ CEmb C} {A : C} {b : EmbCocone X A} (hb : IsBilimit b) :
    IsBilimit (b.map (epFunctor F)) := by
  rw [isBilimit_iff]
  dsimp only [epFunctor]
  have hpair : ωScottContinuous
      (fun f : A ⟶ A ↦ ((f.op, f) : (Opposite.op A, A) ⟶ (Opposite.op A, A))) :=
    Prod.ωScottContinuous.prodMk (op_ωScottContinuous (X := A) (Y := A)) ωScottContinuous.id
  have hF : ωScottContinuous (fun f : A ⟶ A ↦ F.map ((f.op, f) :
      (Opposite.op A, A) ⟶ (Opposite.op A, A))) :=
    (CpoFunctor.map_ωScottContinuous F
      (X := (Opposite.op A, A)) (Y := (Opposite.op A, A))).comp hpair
  have hch : (b.map (epFunctor F)).idempotentChain =
      b.idempotentChain.map ⟨fun f ↦ F.map ((f.op, f) :
        (Opposite.op A, A) ⟶ (Opposite.op A, A)), hF.monotone⟩ := by
    ext n
    change F.map (((b.ep n).e.op, (b.ep n).p) :
        (Opposite.op A, A) ⟶ (Opposite.op (X.obj n).obj, (X.obj n).obj)) ≫
      F.map (((b.ep n).p.op, (b.ep n).e) :
        (Opposite.op (X.obj n).obj, (X.obj n).obj) ⟶ (Opposite.op A, A)) =
      F.map ((((b.ep n).p ≫ (b.ep n).e).op, (b.ep n).p ≫ (b.ep n).e) :
        (Opposite.op A, A) ⟶ (Opposite.op A, A))
    rw [← F.map_comp]
    rfl
  change ωSup (b.map (epFunctor F)).idempotentChain = 𝟙 (F.obj (Opposite.op A, A))
  rw [hch, ← hF.map_ωSup, (isBilimit_iff b).1 hb, op_id]
  exact F.map_id (Opposite.op A, A)

end Bilimits

/-- A `CPO`-category has bilimits of chains of embeddings if every chain `X : ℕ ⥤ CEmb C`
admits a bilimit cocone (`main.tex:422`). -/
def HasEmbChainBilimits (C : Type u) [Category.{v} C] [CpoCategory C] : Prop :=
  ∀ X : ℕ ⥤ CEmb C, ∃ (A : C) (b : EmbCocone X A), IsBilimit b

/-- Characterization of `HasEmbChainBilimits`. -/
theorem hasEmbChainBilimits_iff (C : Type u) [Category.{v} C] [CpoCategory C] :
    HasEmbChainBilimits C ↔ ∀ X : ℕ ⥤ CEmb C, ∃ (A : C) (b : EmbCocone X A), IsBilimit b :=
  Iff.rfl

/-! ### The Inverse Limit Construction (`thm:inverse-limit-construction`, `main.tex:420-461`) -/

section InverseLimitConstruction

variable {C : Type u} [Category.{v} C] [PointedCpoCategory C]
variable (F : Cᵒᵖ × C ⥤ C) [CpoFunctor F]

/-- Objects `X_n = (F^e)^n(1)` of the initial embedding chain (`main.tex:427`). -/
@[expose]
noncomputable def iterEmbObj : ℕ → CEmb C
  | 0 => ⟨⊤_ C⟩
  | n + 1 => (epFunctor F).obj (iterEmbObj n)

/-- Step embeddings `X_n ⟶ X_{n+1}` generated by `⊥ : 1 ⟶ F^e(1)` (`main.tex:427-429`). -/
@[expose]
noncomputable def iterEmbStep : ∀ n : ℕ, iterEmbObj F n ⟶ iterEmbObj F (n + 1)
  | 0 => EPPair.botFromTerminal _
  | n + 1 => (epFunctor F).map (iterEmbStep n)

/-- Transition embeddings `X_m ⟶ X_n` for `m ≤ n` built by composing `iterEmbStep`. -/
noncomputable def iterEmbTransition : ∀ {m n : ℕ}, m ≤ n → (iterEmbObj F m ⟶ iterEmbObj F n)
  | _, 0, h => by
    have hm : _ = 0 := Nat.eq_zero_of_le_zero h
    subst hm
    exact 𝟙 _
  | m, n + 1, h =>
    if hlt : m ≤ n then
      iterEmbTransition hlt ≫ iterEmbStep F n
    else by
      have heq : m = n + 1 := le_antisymm h (Nat.succ_le_of_lt (Nat.lt_of_not_ge hlt))
      subst heq
      exact 𝟙 _

/-- Identity law for `iterEmbTransition`. -/
theorem iterEmbTransition_refl (n : ℕ) :
    iterEmbTransition F (le_refl n) = 𝟙 (iterEmbObj F n) := by
  cases n with
  | zero => rfl
  | succ n =>
    conv_lhs => unfold iterEmbTransition
    exact dite_eq_right (Nat.not_succ_le_self n)

/-- Step law for `iterEmbTransition`. -/
theorem iterEmbTransition_succ {m n : ℕ} (h : m ≤ n) :
    iterEmbTransition F (Nat.le_succ_of_le h) = iterEmbTransition F h ≫ iterEmbStep F n := by
  conv_lhs => unfold iterEmbTransition
  exact dite_eq_left h

/-- Composition law for `iterEmbTransition`. -/
theorem iterEmbTransition_comp {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) :
    iterEmbTransition F hkm ≫ iterEmbTransition F hmn = iterEmbTransition F (hkm.trans hmn) := by
  induction n with
  | zero =>
    have hm : m = 0 := Nat.eq_zero_of_le_zero hmn
    have hk : k = 0 := Nat.eq_zero_of_le_zero (hkm.trans hmn)
    subst hm hk
    simp [iterEmbTransition_refl]
  | succ n ih =>
    by_cases hmn' : m ≤ n
    · rw [iterEmbTransition_succ F hmn', iterEmbTransition_succ F (hkm.trans hmn'),
        ← Category.assoc, ih hmn']
    · have heq : m = n + 1 := le_antisymm hmn (Nat.succ_le_of_lt (Nat.lt_of_not_ge hmn'))
      subst heq
      rw [iterEmbTransition_refl, Category.comp_id]

/-- The chain of embeddings `X_n = (F^e)^n(1)` as a functor `ℕ ⥤ CEmb C` (`main.tex:427-429`). -/
@[expose]
noncomputable def iterEmbChain : ℕ ⥤ CEmb C where
  obj := iterEmbObj F
  map f := iterEmbTransition F (leOfHom f)
  map_id n := iterEmbTransition_refl F n
  map_comp f g := (iterEmbTransition_comp F (leOfHom f) (leOfHom g)).symm

private theorem iterEmbTransition_shift {m n : ℕ} (h : m ≤ n) :
    (epFunctor F).map (iterEmbTransition F h) =
      iterEmbTransition F (Nat.add_le_add_right h 1) := by
  induction n with
  | zero =>
    have hm : m = 0 := Nat.eq_zero_of_le_zero h
    subst hm
    rw [iterEmbTransition_refl, iterEmbTransition_refl, (epFunctor F).map_id]
    rfl
  | succ n ih =>
    by_cases hmn : m ≤ n
    · rw [iterEmbTransition_succ F hmn, (epFunctor F).map_comp, ih hmn,
        iterEmbTransition_succ F (Nat.add_le_add_right hmn 1)]
      rfl
    · have heq : m = n + 1 := le_antisymm h (Nat.succ_le_of_lt (Nat.lt_of_not_ge hmn))
      subst heq
      rw [iterEmbTransition_refl, iterEmbTransition_refl, (epFunctor F).map_id]
      rfl

/-- Given a bilimit `g : iterEmbChain F → Δ D`, shifting by `F^e` and extending at `0` by `⊥`
produces a bilimit cocone `h : iterEmbChain F → Δ F(D, D)` (`main.tex:430-440`). -/
@[expose]
noncomputable def shiftedIterCocone {D : C} (g : EmbCocone (iterEmbChain F) D) :
    EmbCocone (iterEmbChain F) (F.obj (Opposite.op D, D)) where
  ep
    | 0 => EPPair.botFromTerminal _
    | n + 1 => (epFunctor F).map (g.ep n)
  comm {m n} h := by
    cases n with
    | zero =>
      have hm : m = 0 := Nat.eq_zero_of_le_zero h
      subst hm
      change (iterEmbTransition F (le_refl 0)).e ≫ _ = _
      rw [iterEmbTransition_refl]
      exact Category.id_comp _
    | succ n =>
      cases m with
      | zero =>
        have hbot := EPPair.eq_botFromTerminal
          ((iterEmbChain F).map (homOfLE h) ≫ (epFunctor F).map (g.ep n))
        exact congrArg EPPair.e hbot
      | succ m =>
        have hmn : m ≤ n := Nat.le_of_succ_le_succ h
        have htr : (iterEmbChain F).map (homOfLE h) =
            (epFunctor F).map ((iterEmbChain F).map (homOfLE hmn)) :=
          (iterEmbTransition_shift F hmn).symm
        have hg : (iterEmbChain F).map (homOfLE hmn) ≫ g.ep n = g.ep m :=
          EPPair.ext_e (g.comm hmn)
        have hcomp : (iterEmbChain F).map (homOfLE h) ≫ (epFunctor F).map (g.ep n) =
            (epFunctor F).map (g.ep m) := by
          have h1 : (epFunctor F).map ((iterEmbChain F).map (homOfLE hmn)) ≫
              (epFunctor F).map (g.ep n) = (epFunctor F).map (g.ep m) := by
            rw [← (epFunctor F).map_comp, hg]
          rw [htr]
          exact h1
        exact congrArg EPPair.e hcomp

/-- The shifted cocone `shiftedIterCocone` is a bilimit whenever `g` is (`main.tex:430-441`). -/
theorem isBilimit_shiftedIterCocone {D : C} {g : EmbCocone (iterEmbChain F) D}
    (hg : IsBilimit g) : IsBilimit (shiftedIterCocone F g) := by
  rw [isBilimit_iff, ← ωSup_shift]
  have hbil := (isBilimit_iff _).1 (epFunctor_preserves_bilimit F hg)
  exact hbil

/-- Theorem `thm:inverse-limit-construction` (`main.tex:420-461`, Smyth–Plotkin 1982):
if a pointed `CPO`-category `C` has bilimits of chains of embeddings, then every `CPO`-functor
`F : Cᵒᵖ × C ⥤ C` has a minimal invariant `i : F(D, D) ≅ D`. -/
theorem inverse_limit_construction (hbil : HasEmbChainBilimits C) :
    ∃ (D : C) (i : F.obj (Opposite.op D, D) ≅ D), IsMinimalInvariant F D i := by
  obtain ⟨D, g, hg⟩ := hbil (iterEmbChain F)
  let h := shiftedIterCocone F g
  have hh : IsBilimit h := isBilimit_shiftedIterCocone F hg
  let i : F.obj (Opposite.op D, D) ≅ D :=
    IsColimit.coconePointUniqueUpToIso hh.isColimit hg.isColimit
  refine ⟨D, i, ?_⟩
  have hi_comm : ∀ j : ℕ, (h.ep j).e ≫ i.hom = (g.ep j).e := fun j ↦
    IsColimit.comp_coconePointUniqueUpToIso_hom hh.isColimit hg.isColimit j
  have hpi : ∀ j : ℕ, projChain F D i j = (g.ep j).p ≫ (g.ep j).e := by
    intro j
    induction j with
    | zero =>
      have hg0 : g.ep 0 = EPPair.botFromTerminal D := EPPair.eq_botFromTerminal (g.ep 0)
      rw [projChain_zero, hg0]
      exact (comp_bot_eq (terminal.from D)).symm
    | succ j ih =>
      have he_eq : (h.ep (j + 1)).e ≫ i.hom = (g.ep (j + 1)).e := hi_comm (j + 1)
      have hp_eq : i.inv ≫ (h.ep (j + 1)).p = (g.ep (j + 1)).p :=
        EPPair.comp_p_eq (f := h.ep (j + 1)) (g := EPPair.ofIso i) (h := g.ep (j + 1)) he_eq
      rw [projChain_succ, projStep_eq, ih]
      have hcomp :
          F.map (((g.ep j).e.op, (g.ep j).p) :
              (Opposite.op D, D) ⟶ (Opposite.op (iterEmbObj F j).obj, (iterEmbObj F j).obj)) ≫
            F.map (((g.ep j).p.op, (g.ep j).e) :
              (Opposite.op (iterEmbObj F j).obj, (iterEmbObj F j).obj) ⟶ (Opposite.op D, D)) =
          F.map ((((g.ep j).p ≫ (g.ep j).e).op, (g.ep j).p ≫ (g.ep j).e) :
              (Opposite.op D, D) ⟶ (Opposite.op D, D)) := by
        rw [← F.map_comp]
        rfl
      calc
        i.inv ≫ F.map ((((g.ep j).p ≫ (g.ep j).e).op, (g.ep j).p ≫ (g.ep j).e) :
            (Opposite.op D, D) ⟶ (Opposite.op D, D)) ≫ i.hom
            = i.inv ≫ (F.map (((g.ep j).e.op, (g.ep j).p) :
                (Opposite.op D, D) ⟶ (Opposite.op (iterEmbObj F j).obj, (iterEmbObj F j).obj)) ≫
              F.map (((g.ep j).p.op, (g.ep j).e) :
                (Opposite.op (iterEmbObj F j).obj, (iterEmbObj F j).obj) ⟶ (Opposite.op D, D))) ≫
                i.hom := by rw [hcomp]
        _ = (i.inv ≫ (h.ep (j + 1)).p) ≫ ((h.ep (j + 1)).e ≫ i.hom) := by
              simp only [Category.assoc]
              rfl
        _ = (g.ep (j + 1)).p ≫ (g.ep (j + 1)).e := by rw [hp_eq, he_eq]
  have hch : projChain F D i = g.idempotentChain := by
    ext j
    exact hpi j
  rw [isMinimalInvariant_iff, hch]
  exact (isBilimit_iff g).1 hg

/-- Recursive helper constructing the `n`-th embedding-projection pair from `iterEmbObj F n`
to `D` given an isomorphism `i : F(D, D) ≅ D`. -/
@[expose]
noncomputable def minimalInvariantEP {D : C} (i : F.obj (Opposite.op D, D) ≅ D) :
    ∀ n : ℕ, EPPair (iterEmbObj F n).obj D
  | 0 => EPPair.botFromTerminal D
  | n + 1 => ((epFunctor F).map (minimalInvariantEP i n)).comp (EPPair.ofIso i)

private theorem iterEmbStep_comp_minimalInvariantEP {D : C} (i : F.obj (Opposite.op D, D) ≅ D) :
    ∀ k : ℕ, (iterEmbStep F k).e ≫ (minimalInvariantEP F i (k + 1)).e =
      (minimalInvariantEP F i k).e
  | 0 => congrArg EPPair.e (EPPair.eq_botFromTerminal (iterEmbStep F 0 ≫ minimalInvariantEP F i 1))
  | k + 1 => by
    have hcomp : iterEmbStep F k ≫ minimalInvariantEP F i (k + 1) = minimalInvariantEP F i k :=
      EPPair.ext_e (iterEmbStep_comp_minimalInvariantEP i k)
    have hmap : (epFunctor F).map (iterEmbStep F k) ≫
        (epFunctor F).map (minimalInvariantEP F i (k + 1)) =
        (epFunctor F).map (minimalInvariantEP F i k) := by
      rw [← (epFunctor F).map_comp, hcomp]
    have hmap_e : ((epFunctor F).map (iterEmbStep F k)).e ≫
        ((epFunctor F).map (minimalInvariantEP F i (k + 1))).e =
        ((epFunctor F).map (minimalInvariantEP F i k)).e := congrArg EPPair.e hmap
    change ((epFunctor F).map (iterEmbStep F k)).e ≫
        (((epFunctor F).map (minimalInvariantEP F i (k + 1))).e ≫ i.hom) =
      ((epFunctor F).map (minimalInvariantEP F i k)).e ≫ i.hom
    dsimp only [epFunctor] at hmap_e ⊢
    rw [← Category.assoc, hmap_e]

/-- Every minimal invariant `(D, i)` yields a cocone of embeddings from `iterEmbChain F`. -/
@[expose]
noncomputable def minimalInvariantEmbCocone {D : C} (i : F.obj (Opposite.op D, D) ≅ D) :
    EmbCocone (iterEmbChain F) D where
  ep := minimalInvariantEP F i
  comm {m n} h := by
    induction n with
    | zero =>
      have hm : m = 0 := Nat.eq_zero_of_le_zero h
      subst hm
      change (iterEmbTransition F (le_refl 0)).e ≫ _ = _
      rw [iterEmbTransition_refl]
      exact Category.id_comp _
    | succ n ih =>
      by_cases hmn : m ≤ n
      · change (iterEmbTransition F (Nat.le_succ_of_le hmn)).e ≫
          (minimalInvariantEP F i (n + 1)).e = (minimalInvariantEP F i m).e
        rw [iterEmbTransition_succ F hmn]
        change ((iterEmbTransition F hmn).e ≫ (iterEmbStep F n).e) ≫
          (minimalInvariantEP F i (n + 1)).e = (minimalInvariantEP F i m).e
        rw [Category.assoc, iterEmbStep_comp_minimalInvariantEP F i n]
        exact ih hmn
      · have heq : m = n + 1 := le_antisymm h (Nat.succ_le_of_lt (Nat.lt_of_not_ge hmn))
        subst heq
        change (iterEmbTransition F (le_refl (n + 1))).e ≫ _ = _
        rw [iterEmbTransition_refl]
        exact Category.id_comp _

/-- The idempotent chain of `minimalInvariantEmbCocone` equals `projChain F D i`. -/
theorem minimalInvariantEmbCocone_idempotentChain {D : C} (i : F.obj (Opposite.op D, D) ≅ D) :
    (minimalInvariantEmbCocone F i).idempotentChain = projChain F D i := by
  ext n
  induction n with
  | zero =>
    rw [projChain_zero]
    change terminal.from D ≫ (⊥ : ⊤_ C ⟶ D) = ⊥
    exact comp_bot_eq _
  | succ n ih =>
    rw [projChain_succ, projStep_eq]
    change (i.inv ≫ F.map (((minimalInvariantEP F i n).e.op, (minimalInvariantEP F i n).p) :
        (Opposite.op D, D) ⟶ (Opposite.op (iterEmbObj F n).obj, (iterEmbObj F n).obj))) ≫
      (F.map (((minimalInvariantEP F i n).p.op, (minimalInvariantEP F i n).e) :
        (Opposite.op (iterEmbObj F n).obj, (iterEmbObj F n).obj) ⟶ (Opposite.op D, D)) ≫
        i.hom) = _
    simp only [Category.assoc]
    congr 1
    rw [← Category.assoc]
    have hcomp :
        F.map (((minimalInvariantEP F i n).e.op, (minimalInvariantEP F i n).p) :
            (Opposite.op D, D) ⟶ (Opposite.op (iterEmbObj F n).obj, (iterEmbObj F n).obj)) ≫
          F.map (((minimalInvariantEP F i n).p.op, (minimalInvariantEP F i n).e) :
            (Opposite.op (iterEmbObj F n).obj, (iterEmbObj F n).obj) ⟶ (Opposite.op D, D)) =
        F.map ((((minimalInvariantEP F i n).p ≫ (minimalInvariantEP F i n).e).op,
          (minimalInvariantEP F i n).p ≫ (minimalInvariantEP F i n).e) :
            (Opposite.op D, D) ⟶ (Opposite.op D, D)) := by
      rw [← F.map_comp]
      rfl
    rw [hcomp]
    change F.map ((((minimalInvariantEmbCocone F i).idempotentChain n).op,
      (minimalInvariantEmbCocone F i).idempotentChain n) :
        (Opposite.op D, D) ⟶ (Opposite.op D, D)) ≫ i.hom = _
    rw [ih]

/-- If `(D, i)` is a minimal invariant of `F`, then `minimalInvariantEmbCocone F i` is a
bilimit of `iterEmbChain F`. -/
theorem isBilimit_minimalInvariantEmbCocone {D : C} {i : F.obj (Opposite.op D, D) ≅ D}
    (hmin : IsMinimalInvariant F D i) :
    IsBilimit (minimalInvariantEmbCocone F i) := by
  rw [isBilimit_iff, minimalInvariantEmbCocone_idempotentChain]
  exact hmin.ωSup_projChain_eq_id

end InverseLimitConstruction

/-! ### Creation of Bilimits by Admissible Relational Structures -/

section BilimitsInRelCat

variable {C : Type u} [Category.{v} C] [PointedCpoCategory C]
variable (ℛ : RelationalStructure.{u, v, w} C) [IsAdmissible ℛ]

/-- Forgetful functor from embeddings in `RelCat ℛ` to embeddings in `C`. -/
abbrev relEmbForget : CEmb (RelCat ℛ) ⥤ CEmb C where
  obj X := ⟨X.obj.obj⟩
  map f :=
    { e := f.e.hom
      p := f.p.hom
      e_comp_p := congrArg RelHom.hom f.e_comp_p
      p_comp_e := f.p_comp_e }

/-- Given a chain of embeddings `X` in `RelCat ℛ` and a bilimit `b : pX → Δ L` in `C`, the
lifted bilimit relation `R = ⨅ n, (f_n^p)* X_n ∈ ℛ_L` (`lem:bilimits-relational-structures`,
`main.tex:491-494`). -/
def bilimitRel (X : ℕ ⥤ CEmb (RelCat ℛ)) {L : C} (b : EmbCocone (X ⋙ relEmbForget ℛ) L) :
    ℛ.obj (Opposite.op L) :=
  ⨅ n : ℕ, pullbackHom ℛ (b.ep n).p (X.obj n).obj.rel

/-- Each projection `f_n^p : L ⟶ X_n` lifts to a relational morphism `R → X_n`. -/
theorem bilimitRel_proj_isRel (X : ℕ ⥤ CEmb (RelCat ℛ)) {L : C}
    (b : EmbCocone (X ⋙ relEmbForget ℛ) L) (n : ℕ) :
    IsRelHom ℛ (b.ep n).p (bilimitRel ℛ X b) (X.obj n).obj.rel := by
  rw [isRelHom_iff]
  exact iInf_le (fun m ↦ pullbackHom ℛ (b.ep m).p (X.obj m).obj.rel) n

/-- Each embedding `f_n^e : X_n ⟶ L` lifts to a relational morphism `X_n → R`. -/
theorem bilimitRel_emb_isRel (X : ℕ ⥤ CEmb (RelCat ℛ)) {L : C}
    (b : EmbCocone (X ⋙ relEmbForget ℛ) L) (n : ℕ) :
    IsRelHom ℛ (b.ep n).e (X.obj n).obj.rel (bilimitRel ℛ X b) := by
  have heq : bilimitRel ℛ X b = ⨅ m : ℕ, pullbackHom ℛ (b.ep m).p (X.obj m).obj.rel := rfl
  rw [heq, isRelHom_iInf_iff]
  intro m
  rw [← isRelHom_comp_iff]
  rcases le_total n m with hnm | hmn
  · have hcomp : (b.ep n).e ≫ (b.ep m).p = (X.map (homOfLE hnm)).e.hom := by
      have hc := b.comm hnm
      change (X.map (homOfLE hnm)).e.hom ≫ (b.ep m).e = (b.ep n).e at hc
      rw [← hc, Category.assoc, (b.ep m).e_comp_p]
      dsimp only [relEmbForget, Functor.comp_obj]
      exact Category.comp_id _
    rw [hcomp]
    exact (X.map (homOfLE hnm)).e.isRel
  · have hcomp : (b.ep n).e ≫ (b.ep m).p = (X.map (homOfLE hmn)).p.hom := by
      have hc := b.comm_p hmn
      change (b.ep n).p ≫ (X.map (homOfLE hmn)).p.hom = (b.ep m).p at hc
      rw [← hc, ← Category.assoc, (b.ep n).e_comp_p, Category.id_comp]
    rw [hcomp]
    exact (X.map (homOfLE hmn)).p.isRel

/-- The lifted cocone of embeddings `X → Δ (L, R)` in `RelCat ℛ` (`main.tex:489-494`). -/
@[expose]
def bilimitRelCocone (X : ℕ ⥤ CEmb (RelCat ℛ)) {L : C}
    (b : EmbCocone (X ⋙ relEmbForget ℛ) L) :
    EmbCocone X ⟨L, bilimitRel ℛ X b⟩ where
  ep n :=
    { e := ⟨(b.ep n).e, bilimitRel_emb_isRel ℛ X b n⟩
      p := ⟨(b.ep n).p, bilimitRel_proj_isRel ℛ X b n⟩
      e_comp_p := RelHom.ext (b.ep n).e_comp_p
      p_comp_e := (b.ep n).p_comp_e }
  comm h := RelHom.ext (b.comm h)

/-- Lemma `lem:bilimits-relational-structures` (`main.tex:486-514`):
admissible relational structures create bilimits. If `X` is a chain of embeddings in `RelCat ℛ`
and `b : pX → Δ L` is a bilimit in `C`, then `bilimitRelCocone ℛ X b` is a bilimit in
`RelCat ℛ` (and its projection cone is limiting in `RelCat ℛ`). -/
theorem bilimits_relational_structures (X : ℕ ⥤ CEmb (RelCat ℛ)) {L : C}
    {b : EmbCocone (X ⋙ relEmbForget ℛ) L} (hb : IsBilimit b) :
    IsBilimit (bilimitRelCocone ℛ X b) := by
  rw [isBilimit_iff]
  apply RelHom.ext
  exact (isBilimit_iff b).1 hb

/-- Helper projecting a cone of `projDiagram X` in `RelCat ℛ` down to `C`. -/
private def projRelCone (X : ℕ ⥤ CEmb (RelCat ℛ)) (s : Cone (projDiagram X)) :
    Cone (projDiagram (X ⋙ relEmbForget ℛ)) where
  pt := s.pt.obj
  π :=
    { app := fun n ↦ (s.π.app n).hom
      naturality := fun {_ _} f ↦ congrArg RelHom.hom (s.π.naturality f) }

/-- Direct limiting-cone proof of `lem:bilimits-relational-structures` (`main.tex:497-514`):
the projection cone of `bilimitRelCocone ℛ X b` is a limit cone in `RelCat ℛ`. -/
def isLimit_bilimitRelCocone (X : ℕ ⥤ CEmb (RelCat ℛ)) {L : C}
    {b : EmbCocone (X ⋙ relEmbForget ℛ) L} (hb : IsBilimit b) :
    IsLimit (bilimitRelCocone ℛ X b).toCone where
  lift s :=
    let sC := projRelCone ℛ X s
    let g' : s.pt.obj ⟶ L := hb.isLimit.lift sC
    ⟨g', by
      change IsRelHom ℛ g' s.pt.rel (bilimitRel ℛ X b)
      have heq : bilimitRel ℛ X b = ⨅ n : ℕ, pullbackHom ℛ (b.ep n).p (X.obj n).obj.rel := rfl
      rw [heq, isRelHom_iInf_iff]
      intro n
      rw [← isRelHom_comp_iff]
      have hfac : g' ≫ (b.ep n).p = (s.π.app (Opposite.op n)).hom :=
        hb.isLimit.fac sC (Opposite.op n)
      rw [hfac]
      exact (s.π.app (Opposite.op n)).isRel⟩
  fac s n := by
    apply RelHom.ext
    exact hb.isLimit.fac (projRelCone ℛ X s) n
  uniq s m hm := by
    apply RelHom.ext
    exact hb.isLimit.uniq (projRelCone ℛ X s) m.hom (fun n ↦ congrArg RelHom.hom (hm n))

/-- Remark (A dual characterization, `main.tex:516-525`): the bilimit relation `R` also equals
`⨆ n, (f_n^e)_! X_n`. -/
theorem bilimitRel_eq_iSup_directImage (X : ℕ ⥤ CEmb (RelCat ℛ)) {L : C}
    {b : EmbCocone (X ⋙ relEmbForget ℛ) L} (hb : IsBilimit b) :
    bilimitRel ℛ X b = ⨆ n : ℕ, directImage ℛ (b.ep n).e (X.obj n).obj.rel := by
  apply le_antisymm
  · let R' : ℛ.obj (Opposite.op L) := ⨆ n : ℕ, directImage ℛ (b.ep n).e (X.obj n).obj.rel
    have hstep : ∀ n : ℕ, IsRelHom ℛ (b.idempotentChain n) (bilimitRel ℛ X b) R' := fun n ↦ by
      have hp : IsRelHom ℛ (b.ep n).p (bilimitRel ℛ X b) (X.obj n).obj.rel :=
        bilimitRel_proj_isRel ℛ X b n
      have he : IsRelHom ℛ (b.ep n).e (X.obj n).obj.rel R' :=
        (isRelHom_iff_directImage_le ℛ (b.ep n).e).2
          (le_iSup (fun m ↦ directImage ℛ (b.ep m).e (X.obj m).obj.rel) n)
      exact isRelHom_comp ℛ hp he
    have hlim := isRelHom_ωSup ℛ b.idempotentChain hstep
    rw [(isBilimit_iff b).1 hb, isRelHom_id_iff] at hlim
    exact hlim
  · refine iSup_le fun n ↦ ?_
    exact (isRelHom_iff_directImage_le ℛ (b.ep n).e).1 (bilimitRel_emb_isRel ℛ X b n)

/-- Corollary `cor:inverse-limit-lifting` (`main.tex:527-531`):
if `C` has bilimits of chains of embeddings, then so does `RelCat ℛ`. -/
theorem inverse_limit_lifting (hbil : HasEmbChainBilimits C) :
    HasEmbChainBilimits (RelCat ℛ) := fun X ↦ by
  obtain ⟨L, b, hb⟩ := hbil (X ⋙ relEmbForget ℛ)
  exact ⟨⟨L, bilimitRel ℛ X b⟩, bilimitRelCocone ℛ X b, bilimits_relational_structures ℛ X hb⟩

/-- Proof 2 of Theorem `thm:minimal-invariant-relations` via the inverse limit construction
(`main.tex:535-546`): assuming `C` has bilimits of chains of embeddings, lifting `F` to
`RelCat ℛ` and applying `inverse_limit_lifting` and `inverse_limit_construction` yields a
minimal invariant in `RelCat ℛ`, which transports along the unique minimal-invariant
isomorphism to yield `R_D = (i⁻¹)* F(R_D, R_D)`. -/
theorem minimal_invariant_relations_via_inverseLimit
    (F : Cᵒᵖ × C ⥤ C) [CpoFunctor F] (actF : RelationalAction F ℛ)
    (hbil : HasEmbChainBilimits C)
    (D : C) (i : F.obj (Opposite.op D, D) ≅ D) (hmin : IsMinimalInvariant F D i) :
    ∃ R_D : ℛ.obj (Opposite.op D),
      R_D = pullbackHom ℛ i.inv (actF.act R_D R_D) := by
  have hbilR : HasEmbChainBilimits (RelCat ℛ) := inverse_limit_lifting ℛ hbil
  obtain ⟨LR, iR, hminR⟩ := inverse_limit_construction actF.liftedFunctor hbilR
  let L : C := LR.obj
  let R : ℛ.obj (Opposite.op L) := LR.rel
  let iL : F.obj (Opposite.op L, L) ≅ L := (relProj ℛ).mapIso iR
  have hproj_chain : ∀ n : ℕ, (projChain actF.liftedFunctor LR iR n).hom =
      projChain F L iL n := by
    intro n
    induction n with
    | zero =>
      rw [projChain_zero, projChain_zero]
      rfl
    | succ n ih =>
      rw [projChain_succ, projChain_succ, projStep_eq, projStep_eq]
      change iR.inv.hom ≫ F.map (((projChain actF.liftedFunctor LR iR n).hom.op,
        (projChain actF.liftedFunctor LR iR n).hom) :
          (Opposite.op L, L) ⟶ (Opposite.op L, L)) ≫ iR.hom.hom =
        iL.inv ≫ F.map (((projChain F L iL n).op, projChain F L iL n) :
          (Opposite.op L, L) ⟶ (Opposite.op L, L)) ≫ iL.hom
      rw [ih]
      rfl
  have hminL : IsMinimalInvariant F L iL := by
    rw [isMinimalInvariant_iff]
    have hch : projChain F L iL =
        (projChain actF.liftedFunctor LR iR).map ⟨fun f ↦ f.hom, fun _ _ h ↦ h⟩ := by
      ext n
      exact (hproj_chain n).symm
    rw [hch, ← relHom_ωSup_hom, hminR.ωSup_projChain_eq_id]
    rfl
  obtain ⟨e, he⟩ := minimalInvariantIso F i iL hmin hminL
  let R_D : ℛ.obj (Opposite.op D) := pullbackHom ℛ e.hom R
  refine ⟨R_D, ?_⟩
  have he_rel : IsRelHom ℛ e.hom R_D R := isRelHom_pullback ℛ e.hom R
  have he_inv_rel : IsRelHom ℛ e.inv R R_D := by
    rw [← isRelHom_comp_iff, e.inv_hom_id, isRelHom_id_iff]
  have hi_hom_rel : IsRelHom ℛ i.hom (actF.act R_D R_D) R_D := by
    have h1 : IsRelHom ℛ (F.map (e.inv.op, e.hom)) (actF.act R_D R_D) (actF.act R R) :=
      actF.map_rel he_inv_rel he_rel
    have h2 : IsRelHom ℛ iL.hom (actF.act R R) R := iR.hom.isRel
    have hcomp := isRelHom_comp ℛ (isRelHom_comp ℛ h1 h2) he_inv_rel
    have heq : (F.map (e.inv.op, e.hom) ≫ iL.hom) ≫ e.inv = i.hom := by
      rw [← he, Category.assoc, e.hom_inv_id, Category.comp_id]
    rw [heq] at hcomp
    exact hcomp
  have hi_inv_rel : IsRelHom ℛ i.inv R_D (actF.act R_D R_D) := by
    have h1 : IsRelHom ℛ iL.inv R (actF.act R R) := iR.inv.isRel
    have h2 : IsRelHom ℛ (F.map (e.hom.op, e.inv)) (actF.act R R) (actF.act R_D R_D) :=
      actF.map_rel he_rel he_inv_rel
    have hcomp := isRelHom_comp ℛ (isRelHom_comp ℛ he_rel h1) h2
    have heq : (e.hom ≫ iL.inv) ≫ F.map (e.hom.op, e.inv) = i.inv := by
      apply (cancel_mono i.hom).1
      rw [i.inv_hom_id, Category.assoc, Category.assoc]
      have hcomm : F.map (e.hom.op, e.inv) ≫ i.hom = iL.hom ≫ e.inv := by
        apply (cancel_mono e.hom).1
        rw [Category.assoc iL.hom, e.inv_hom_id, Category.comp_id, Category.assoc, he,
          ← Category.assoc]
        have hfc :
            F.map ((e.hom.op, e.inv) : (Opposite.op L, L) ⟶ (Opposite.op D, D)) ≫
              F.map ((e.inv.op, e.hom) : (Opposite.op D, D) ⟶ (Opposite.op L, L)) =
            F.map (((e.inv ≫ e.hom).op, e.inv ≫ e.hom) :
              (Opposite.op L, L) ⟶ (Opposite.op L, L)) := by
          rw [← F.map_comp]
          rfl
        rw [hfc, e.inv_hom_id, op_id]
        change F.map (𝟙 (Opposite.op L, L)) ≫ iL.hom = iL.hom
        rw [F.map_id, Category.id_comp]
      rw [hcomm, ← Category.assoc iL.inv, iL.inv_hom_id, Category.id_comp, e.hom_inv_id]
    rw [heq] at hcomp
    exact hcomp
  apply le_antisymm ((isRelHom_iff ℛ).1 hi_inv_rel)
  have hback : IsRelHom ℛ (i.inv ≫ i.hom) (pullbackHom ℛ i.inv (actF.act R_D R_D)) R_D :=
    isRelHom_comp ℛ (isRelHom_pullback ℛ i.inv _) hi_hom_rel
  rw [i.inv_hom_id, isRelHom_id_iff] at hback
  exact hback

end BilimitsInRelCat

end Papers.arxiv_2207_07053

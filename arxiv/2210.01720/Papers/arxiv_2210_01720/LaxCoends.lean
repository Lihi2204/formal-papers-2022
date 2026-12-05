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

public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import Mathlib.CategoryTheory.Products.Basic
public import Mathlib.CategoryTheory.Sigma.Basic
public import Papers.arxiv_2210_01720.Defs

/-!
# Lax Coends and the Lax Lift `F^#` (`arXiv:2210.01720`)

Formalization of Appendix A (lax and colax cowedges and coends in strict 2-categories) and
Section 4, Proposition 4.2 (concrete construction of the lax lift strict 2-functor `F^#` and
its universal property as a lax coend), under standard Lean axioms.

## Main declarations
- `StrictBifunctor`, `LaxCowedge`, `LaxCowedgeHom`, `IsLaxCoend`, `ColaxCowedge`,
  `ColaxCowedgeHom`, `IsColaxCoend`: Appendix A definitions of lax and colax cowedges and coends.
- `LaxLiftObj`, `LaxLiftPreHom`, `LaxLiftRel`, `LaxLiftHom`, `instCategoryLaxLiftObj`,
  `laxLiftMap`, `laxLiftMap₂`, `laxLiftFunctor`, `strict_map_id_obj`, `strict_map_comp_obj`:
  Proposition 4.2 construction of `F^#` and strict 2-functor coherence helpers.

## Source correspondence
- Ruben Van Belle, *"A categorical proof of the Carathéodory extension theorem"*,
  `arXiv:2210.01720`, Appendix A and Section 4, Proposition 4.2.

## Formalization Notes
- In Proposition 4.2, morphisms of `F^# A` are listed as unquotiented triples `(s, α, u)`
  without quotienting by 2-cells `γ : s ⟶ s'` in `C`. We quotient hom-sets by the 2-cell
  congruence `LaxLiftRel`, which is necessary and sufficient for 2-cell cowedge coherence and
  the left-adjointness property for arbitrary strict 2-categories `C`.
-/

public section

namespace Papers.arxiv_2210_01720

open CategoryTheory Bicategory

attribute [local instance] StrictPosetFunctor.instPartialOrder
universe w v u w' v' u' v₁ u₁ v₂ u₂

section StrictBicatHelpers

variable {B : Type u} [Bicategory.{w, v} B]

lemma strict_whiskerRight_id [Bicategory.Strict B] {a b : B} {f g : a ⟶ b} (η : f ⟶ g) :
    η ▷ 𝟙 b = eqToHom (Strict.comp_id f) ≫ η ≫ eqToHom (Strict.comp_id g).symm := by
  have h := Bicategory.rightUnitor_naturality η
  rw [Strict.rightUnitor_eqToIso, Strict.rightUnitor_eqToIso] at h
  simpa [Category.assoc] using congrArg (· ≫ eqToHom (Strict.comp_id g).symm) h

lemma strict_whiskerLeft_id [Bicategory.Strict B] {a b : B} {f g : a ⟶ b} (η : f ⟶ g) :
    𝟙 a ◁ η = eqToHom (Strict.id_comp f) ≫ η ≫ eqToHom (Strict.id_comp g).symm := by
  have h := Bicategory.leftUnitor_naturality η
  rw [Strict.leftUnitor_eqToIso, Strict.leftUnitor_eqToIso] at h
  simpa [Category.assoc] using congrArg (· ≫ eqToHom (Strict.id_comp g).symm) h

lemma strict_whiskerRight_comp [Bicategory.Strict B] {a b c d : B} {f f' : a ⟶ b}
    (η : f ⟶ f') (g : b ⟶ c) (h : c ⟶ d) :
    η ▷ (g ≫ h) = eqToHom (Strict.assoc f g h).symm ≫ ((η ▷ g) ▷ h) ≫
      eqToHom (Strict.assoc f' g h) := by
  have hn := Bicategory.associator_naturality_left η g h
  rw [Strict.associator_eqToIso, Strict.associator_eqToIso] at hn
  simpa only [eqToIso.hom, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.assoc]
    using congrArg (eqToHom (Strict.assoc f g h).symm ≫ ·) hn.symm

lemma strict_whiskerLeft_comp [Bicategory.Strict B] {a b c d : B} (f : a ⟶ b) (g : b ⟶ c)
    {h h' : c ⟶ d} (η : h ⟶ h') :
    (f ≫ g) ◁ η = eqToHom (Strict.assoc f g h) ≫ (f ◁ (g ◁ η)) ≫
      eqToHom (Strict.assoc f g h').symm := by
  have hn := Bicategory.associator_naturality_right f g η
  rw [Strict.associator_eqToIso, Strict.associator_eqToIso] at hn
  simpa [Category.assoc] using congrArg (· ≫ eqToHom (Strict.assoc f g h').symm) hn

lemma strict_whiskerLeft_whiskerRight [Bicategory.Strict B] {a b c d : B} (f : a ⟶ b)
    {g g' : b ⟶ c} (η : g ⟶ g') (h : c ⟶ d) :
    (f ◁ η) ▷ h = eqToHom (Strict.assoc f g h) ≫ (f ◁ (η ▷ h)) ≫
      eqToHom (Strict.assoc f g' h).symm := by
  have hn := Bicategory.associator_naturality_middle f η h
  rw [Strict.associator_eqToIso, Strict.associator_eqToIso] at hn
  simpa [Category.assoc] using congrArg (· ≫ eqToHom (Strict.assoc f g' h).symm) hn

lemma strict_map_id_obj (F : StrictPseudofunctor B Cat.{v₁, u₁}) (a : B) (x : F.obj a) :
    (F.map (𝟙 a)).toFunctor.obj x = x := by
  rw [F.map_id]; rfl

lemma strict_map_comp_obj (F : StrictPseudofunctor B Cat.{v₁, u₁}) {a b c : B}
    (f : a ⟶ b) (g : b ⟶ c) (x : F.obj a) :
    (F.map (f ≫ g)).toFunctor.obj x = (F.map g).toFunctor.obj ((F.map f).toFunctor.obj x) := by
  rw [F.map_comp]; rfl

lemma strict_map_id_map (F : StrictPseudofunctor B Cat.{v₁, u₁}) (a : B)
    {x y : F.obj a} (u : x ⟶ y) :
    (F.map (𝟙 a)).toFunctor.map u =
      eqToHom (strict_map_id_obj F a x) ≫ u ≫ eqToHom (strict_map_id_obj F a y).symm := by
  have h := F.map_id a
  have h' : (F.map (𝟙 a)).toFunctor = 𝟭 (F.obj a) := congrArg Cat.Hom.toFunctor h
  exact CategoryTheory.Functor.congr_hom h' u

lemma strict_map_comp_map (F : StrictPseudofunctor B Cat.{v₁, u₁}) {a b c : B}
    (f : a ⟶ b) (g : b ⟶ c) {x y : F.obj a} (u : x ⟶ y) :
    (F.map (f ≫ g)).toFunctor.map u =
      eqToHom (strict_map_comp_obj F f g x) ≫
        (F.map g).toFunctor.map ((F.map f).toFunctor.map u) ≫
        eqToHom (strict_map_comp_obj F f g y).symm := by
  have h := F.map_comp f g
  have h' : (F.map (f ≫ g)).toFunctor = (F.map f).toFunctor ⋙ (F.map g).toFunctor :=
    congrArg Cat.Hom.toFunctor h
  exact CategoryTheory.Functor.congr_hom h' u

lemma strict_map₂_whisker_left_app (F : StrictPseudofunctor B Cat.{v₁, u₁}) {a b c : B}
    (f : a ⟶ b) {g g' : b ⟶ c} (η : g ⟶ g') (x : F.obj a) :
    (F.map₂ (f ◁ η)).toNatTrans.app x =
      eqToHom (strict_map_comp_obj F f g x) ≫
        (F.map₂ η).toNatTrans.app ((F.map f).toFunctor.obj x) ≫
        eqToHom (strict_map_comp_obj F f g' x).symm := by
  have h := congrArg (fun θ ↦ θ.toNatTrans.app x) (F.map₂_whisker_left f η)
  simp only [F.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv, Cat.Hom₂.comp_app,
    Cat.whiskerLeft_app, Cat.eqToHom_app] at h
  exact h

lemma strict_map₂_whisker_right_app (F : StrictPseudofunctor B Cat.{v₁, u₁}) {a b c : B}
    {f f' : a ⟶ b} (η : f ⟶ f') (g : b ⟶ c) (x : F.obj a) :
    (F.map₂ (η ▷ g)).toNatTrans.app x =
      eqToHom (strict_map_comp_obj F f g x) ≫
        (F.map g).toFunctor.map ((F.map₂ η).toNatTrans.app x) ≫
        eqToHom (strict_map_comp_obj F f' g x).symm := by
  have h := congrArg (fun θ ↦ θ.toNatTrans.app x) (F.map₂_whisker_right η g)
  simp only [F.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv, Cat.Hom₂.comp_app,
    Cat.whiskerRight_app, Cat.eqToHom_app] at h
  exact h

end StrictBicatHelpers

/-! ## Appendix A: Lax and Colax Cowedges and Coends -/

section AppendixA

/-- A strict 2-bifunctor `S : Aᵒᵖ × A → B` between strict 2-categories (contravariant on
1-morphisms in the first argument, covariant on 1-morphisms in the second argument, and covariant
on 2-morphisms in both arguments). -/
structure StrictBifunctor
    (A : Type u) [Bicategory.{w, v} A] [Bicategory.Strict A]
    (B : Type u') [Bicategory.{w', v'} B] [Bicategory.Strict B] where
  /-- Action on pairs of objects. -/
  obj : A → A → B
  /-- Contravariant action on 1-morphisms in the first variable. -/
  mapL : ∀ {A₁ A₂ : A}, (A₂ ⟶ A₁) → ∀ (X : A), obj A₁ X ⟶ obj A₂ X
  /-- Covariant action on 1-morphisms in the second variable. -/
  mapR : ∀ (X : A) {A₁ A₂ : A}, (A₂ ⟶ A₁) → (obj X A₂ ⟶ obj X A₁)
  /-- Covariant action on 2-morphisms in the first variable. -/
  map₂L : ∀ {A₁ A₂ : A} {s s' : A₂ ⟶ A₁}, (s ⟶ s') → ∀ (X : A), mapL s X ⟶ mapL s' X
  /-- Covariant action on 2-morphisms in the second variable. -/
  map₂R : ∀ (X : A) {A₁ A₂ : A} {s s' : A₂ ⟶ A₁}, (s ⟶ s') → (mapR X s ⟶ mapR X s')
  /-- Preservation of identities in the first variable. -/
  mapL_id : ∀ (A₁ X : A), mapL (𝟙 A₁) X = 𝟙 (obj A₁ X)
  /-- Contravariant preservation of composition in the first variable. -/
  mapL_comp : ∀ {A₁ A₂ A₃ : A} (t : A₃ ⟶ A₂) (s : A₂ ⟶ A₁) (X : A),
    mapL (t ≫ s) X = mapL s X ≫ mapL t X
  /-- Preservation of identities in the second variable. -/
  mapR_id : ∀ (X A₁ : A), mapR X (𝟙 A₁) = 𝟙 (obj X A₁)
  /-- Covariant preservation of composition in the second variable. -/
  mapR_comp : ∀ (X : A) {A₁ A₂ A₃ : A} (t : A₃ ⟶ A₂) (s : A₂ ⟶ A₁),
    mapR X (t ≫ s) = mapR X t ≫ mapR X s
  /-- Commutativity of left and right 1-morphism actions. -/
  mapL_mapR_comm : ∀ {A₁ A₂ B₁ B₂ : A} (s : A₂ ⟶ A₁) (t : B₂ ⟶ B₁),
    mapR A₁ t ≫ mapL s B₁ = mapL s B₂ ≫ mapR A₂ t
  /-- Preservation of identity 2-cells in the first variable. -/
  map₂L_id : ∀ {A₁ A₂ : A} (s : A₂ ⟶ A₁) (X : A), map₂L (𝟙 s) X = 𝟙 (mapL s X)
  /-- Preservation of vertical composition of 2-cells in the first variable. -/
  map₂L_comp : ∀ {A₁ A₂ : A} {s₁ s₂ s₃ : A₂ ⟶ A₁} (γ₁ : s₁ ⟶ s₂) (γ₂ : s₂ ⟶ s₃) (X : A),
    map₂L (γ₁ ≫ γ₂) X = map₂L γ₁ X ≫ map₂L γ₂ X
  /-- Preservation of identity 2-cells in the second variable. -/
  map₂R_id : ∀ (X : A) {A₁ A₂ : A} (s : A₂ ⟶ A₁), map₂R X (𝟙 s) = 𝟙 (mapR X s)
  /-- Preservation of vertical composition of 2-cells in the second variable. -/
  map₂R_comp : ∀ (X : A) {A₁ A₂ : A} {s₁ s₂ s₃ : A₂ ⟶ A₁} (γ₁ : s₁ ⟶ s₂) (γ₂ : s₂ ⟶ s₃),
    map₂R X (γ₁ ≫ γ₂) = map₂R X γ₁ ≫ map₂R X γ₂

variable {A : Type u} [Bicategory.{w, v} A] [Bicategory.Strict A]
variable {B : Type u'} [Bicategory.{w', v'} B] [Bicategory.Strict B]

/-- A lax cowedge for a strict 2-bifunctor `S : Aᵒᵖ × A → B` (Appendix A, Definition A.1). -/
structure LaxCowedge (S : StrictBifunctor A B) where
  /-- Apex object in `B`. -/
  pt : B
  /-- Component 1-morphism `ω_X : S(X, X) ⟶ pt` for each `X : A`. -/
  app : ∀ X : A, S.obj X X ⟶ pt
  /-- Lax dinaturality 2-cell `ω_s : S(1, s) ≫ ω_{A₁} ⟶ S(s, 1) ≫ ω_{A₂}` for `s : A₂ ⟶ A₁`. -/
  cell : ∀ {A₁ A₂ : A} (s : A₂ ⟶ A₁), S.mapR A₁ s ≫ app A₁ ⟶ S.mapL s A₂ ≫ app A₂
  /-- Unit coherence for `cell (𝟙 X)`. -/
  cell_id : ∀ X : A, cell (𝟙 X) = eqToHom (by rw [S.mapR_id, S.mapL_id])
  /-- Composition coherence for `cell (t ≫ s)`. -/
  cell_comp : ∀ {A₁ A₂ A₃ : A} (t : A₃ ⟶ A₂) (s : A₂ ⟶ A₁),
    cell (t ≫ s) =
      eqToHom (by rw [S.mapR_comp, Strict.assoc]) ≫
        (S.mapR A₁ t ◁ cell s) ≫
        eqToHom (by rw [← Strict.assoc, S.mapL_mapR_comm, Strict.assoc]) ≫
        (S.mapL s A₃ ◁ cell t) ≫
        eqToHom (by rw [← Strict.assoc, ← S.mapL_comp])
  /-- 2-cell coherence for `γ : s ⟶ s'`. -/
  cell_map₂ : ∀ {A₁ A₂ : A} {s s' : A₂ ⟶ A₁} (γ : s ⟶ s'),
    (S.map₂R A₁ γ ▷ app A₁) ≫ cell s' = cell s ≫ (S.map₂L γ A₂ ▷ app A₂)

/-- A morphism of lax cowedges `ω₁ ⟶ ω₂` (Appendix A, Definition A.2). -/
structure LaxCowedgeHom {S : StrictBifunctor A B} (ω₁ ω₂ : LaxCowedge S) where
  /-- Underlying 1-morphism between apices. -/
  hom : ω₁.pt ⟶ ω₂.pt
  /-- Compatibility with component 1-morphisms. -/
  comm : ∀ X : A, ω₁.app X ≫ hom = ω₂.app X
  /-- Compatibility with lax dinaturality 2-cells. -/
  comm_cell : ∀ {A₁ A₂ : A} (s : A₂ ⟶ A₁),
    ω₁.cell s ▷ hom =
      eqToHom (show (S.mapR A₁ s ≫ ω₁.app A₁) ≫ hom = S.mapR A₁ s ≫ ω₂.app A₁ by
          rw [Strict.assoc, comm A₁]) ≫
        ω₂.cell s ≫
        eqToHom (show S.mapL s A₂ ≫ ω₂.app A₂ = (S.mapL s A₂ ≫ ω₁.app A₂) ≫ hom by
          rw [Strict.assoc, comm A₂])

@[ext]
lemma LaxCowedgeHom.ext {S : StrictBifunctor A B} {ω₁ ω₂ : LaxCowedge S}
    {h₁ h₂ : LaxCowedgeHom ω₁ ω₂} (h : h₁.hom = h₂.hom) : h₁ = h₂ := by
  cases h₁; cases h₂; simp only [mk.injEq]; exact h

/-- Category `Cowedge_l(S)` of lax cowedges of `S` and their morphisms. -/
instance instCategoryLaxCowedge (S : StrictBifunctor A B) : Category.{v'} (LaxCowedge S) where
  Hom := LaxCowedgeHom
  id ω :=
    { hom := 𝟙 ω.pt
      comm := fun _ ↦ Strict.comp_id _
      comm_cell := fun s ↦ by
        rw [strict_whiskerRight_id] }
  comp h₁ h₂ :=
    { hom := h₁.hom ≫ h₂.hom
      comm := fun X ↦ by rw [← Strict.assoc, h₁.comm, h₂.comm]
      comm_cell := fun s ↦ by
        rw [strict_whiskerRight_comp, h₁.comm_cell]
        simp only [comp_whiskerRight, eqToHom_whiskerRight, h₂.comm_cell,
          Category.assoc, eqToHom_trans_assoc, eqToHom_trans] }
  id_comp _ := LaxCowedgeHom.ext (Strict.id_comp _)
  comp_id _ := LaxCowedgeHom.ext (Strict.comp_id _)
  assoc _ _ _ := LaxCowedgeHom.ext (Strict.assoc _ _ _)

/-- A lax cowedge `ω` of `S` is a lax coend of `S` if it is an initial object in the category
`LaxCowedge S` (Appendix A, Definition A.3). -/
abbrev IsLaxCoend {S : StrictBifunctor A B} (ω : LaxCowedge S) :=
  Limits.IsInitial ω

/-- A colax cowedge for a strict 2-bifunctor `S : Aᵒᵖ × A → B` (dual of Definition A.1). -/
structure ColaxCowedge (S : StrictBifunctor A B) where
  /-- Apex object in `B`. -/
  pt : B
  /-- Component 1-morphism `ω_X : S(X, X) ⟶ pt` for each `X : A`. -/
  app : ∀ X : A, S.obj X X ⟶ pt
  /-- Colax dinaturality 2-cell `ω_s : S(s, 1) ≫ ω_{A₁} ⟶ S(1, s) ≫ ω_{A₂}` for `s : A₁ ⟶ A₂`. -/
  cell : ∀ {A₁ A₂ : A} (s : A₁ ⟶ A₂), S.mapL s A₁ ≫ app A₁ ⟶ S.mapR A₂ s ≫ app A₂
  /-- Unit coherence for `cell (𝟙 X)`. -/
  cell_id : ∀ X : A, cell (𝟙 X) = eqToHom (by rw [S.mapL_id, S.mapR_id])
  /-- Composition coherence for `cell (s ≫ t)`. -/
  cell_comp : ∀ {A₁ A₂ A₃ : A} (s : A₁ ⟶ A₂) (t : A₂ ⟶ A₃),
    cell (s ≫ t) =
      eqToHom (by rw [S.mapL_comp, Strict.assoc]) ≫
        (S.mapL t A₁ ◁ cell s) ≫
        eqToHom (by rw [← Strict.assoc, ← S.mapL_mapR_comm, Strict.assoc]) ≫
        (S.mapR A₃ s ◁ cell t) ≫
        eqToHom (by rw [← Strict.assoc, ← S.mapR_comp])
  /-- 2-cell coherence for `γ : s ⟶ s'`. -/
  cell_map₂ : ∀ {A₁ A₂ : A} {s s' : A₁ ⟶ A₂} (γ : s ⟶ s'),
    (S.map₂L γ A₁ ▷ app A₁) ≫ cell s' = cell s ≫ (S.map₂R A₂ γ ▷ app A₂)

/-- A morphism of colax cowedges `ω₁ ⟶ ω₂`. -/
structure ColaxCowedgeHom {S : StrictBifunctor A B} (ω₁ ω₂ : ColaxCowedge S) where
  /-- Underlying 1-morphism between apices. -/
  hom : ω₁.pt ⟶ ω₂.pt
  /-- Compatibility with component 1-morphisms. -/
  comm : ∀ X : A, ω₁.app X ≫ hom = ω₂.app X
  /-- Compatibility with colax dinaturality 2-cells. -/
  comm_cell : ∀ {A₁ A₂ : A} (s : A₁ ⟶ A₂),
    ω₁.cell s ▷ hom =
      eqToHom (show (S.mapL s A₁ ≫ ω₁.app A₁) ≫ hom = S.mapL s A₁ ≫ ω₂.app A₁ by
          rw [Strict.assoc, comm A₁]) ≫
        ω₂.cell s ≫
        eqToHom (show S.mapR A₂ s ≫ ω₂.app A₂ = (S.mapR A₂ s ≫ ω₁.app A₂) ≫ hom by
          rw [Strict.assoc, comm A₂])

@[ext]
lemma ColaxCowedgeHom.ext {S : StrictBifunctor A B} {ω₁ ω₂ : ColaxCowedge S}
    {h₁ h₂ : ColaxCowedgeHom ω₁ ω₂} (h : h₁.hom = h₂.hom) : h₁ = h₂ := by
  cases h₁; cases h₂; simp only [mk.injEq]; exact h

/-- Category `Cowedge_c(S)` of colax cowedges of `S` and their morphisms. -/
instance instCategoryColaxCowedge (S : StrictBifunctor A B) : Category.{v'} (ColaxCowedge S) where
  Hom := ColaxCowedgeHom
  id ω :=
    { hom := 𝟙 ω.pt
      comm := fun _ ↦ Strict.comp_id _
      comm_cell := fun s ↦ by
        rw [strict_whiskerRight_id] }
  comp h₁ h₂ :=
    { hom := h₁.hom ≫ h₂.hom
      comm := fun X ↦ by rw [← Strict.assoc, h₁.comm, h₂.comm]
      comm_cell := fun s ↦ by
        rw [strict_whiskerRight_comp, h₁.comm_cell]
        simp only [comp_whiskerRight, eqToHom_whiskerRight, h₂.comm_cell,
          Category.assoc, eqToHom_trans_assoc, eqToHom_trans] }
  id_comp _ := ColaxCowedgeHom.ext (Strict.id_comp _)
  comp_id _ := ColaxCowedgeHom.ext (Strict.comp_id _)
  assoc _ _ _ := ColaxCowedgeHom.ext (Strict.assoc _ _ _)

/-- A colax cowedge `ω` of `S` is a colax coend of `S` if it is an initial object in the category
`ColaxCowedge S`. -/
abbrev IsColaxCoend {S : StrictBifunctor A B} (ω : ColaxCowedge S) :=
  Limits.IsInitial ω

end AppendixA

/-! ## Proposition 4.2: Concrete Construction of the Lax Lift `F^#` -/

section Prop42

variable {C : Type u} [Bicategory.{w, v} C] [Bicategory.Strict C]

/-- Objects of the lax lift category `F^# A`: pairs `(g : B ⟶ A, y ∈ F B)`. -/
@[ext]
structure LaxLiftObj (F : StrictPseudofunctor C Cat.{v₁, u₁}) (A : C) :
    Type (max u v u₁) where
  /-- Source object `B` of `g : B ⟶ A`. -/
  base : C
  /-- 1-morphism `g : base ⟶ A` in `C`. -/
  mor : base ⟶ A
  /-- Object `y` of `F.obj base`. -/
  elem : F.obj base

/-- Pre-morphisms in `F^# A` before quotienting by the 2-cell congruence: triples
`(s : B₂ ⟶ B₁, α : s ≫ g₁ ⟶ g₂, u : y₁ ⟶ F s y₂)`. -/
structure LaxLiftPreHom {F : StrictPseudofunctor C Cat.{v₁, u₁}} {A : C}
    (x₁ x₂ : LaxLiftObj F A) : Type (max v w v₁) where
  /-- 1-morphism `s : x₂.base ⟶ x₁.base` in `C`. -/
  s : x₂.base ⟶ x₁.base
  /-- 2-cell `α : s ≫ x₁.mor ⟶ x₂.mor` in `C`. -/
  cell : s ≫ x₁.mor ⟶ x₂.mor
  /-- Morphism `u : x₁.elem ⟶ (F.map s) x₂.elem` in `F.obj x₁.base`. -/
  hom : x₁.elem ⟶ (F.map s).toFunctor.obj x₂.elem

namespace LaxLiftPreHom

variable {F : StrictPseudofunctor C Cat.{v₁, u₁}} {A : C}

/-- Identity pre-morphism on an object of `F^# A`. -/
@[expose] def id (x : LaxLiftObj F A) : LaxLiftPreHom x x where
  s := 𝟙 x.base
  cell := eqToHom (Strict.id_comp x.mor)
  hom := eqToHom (strict_map_id_obj F x.base x.elem).symm

/-- Composition of pre-morphisms in `F^# A`. -/
@[expose] def comp {x₁ x₂ x₃ : LaxLiftObj F A} (φ : LaxLiftPreHom x₁ x₂) (ψ : LaxLiftPreHom x₂ x₃) :
    LaxLiftPreHom x₁ x₃ where
  s := ψ.s ≫ φ.s
  cell := eqToHom (Strict.assoc ψ.s φ.s x₁.mor) ≫ (ψ.s ◁ φ.cell) ≫ ψ.cell
  hom := φ.hom ≫ (F.map φ.s).toFunctor.map ψ.hom ≫
    eqToHom (strict_map_comp_obj F ψ.s φ.s x₃.elem).symm

omit [Bicategory.Strict C] in
lemma ext_mk {x₁ x₂ : LaxLiftObj F A}
    {s₁ s₂ : x₂.base ⟶ x₁.base}
    {c₁ : s₁ ≫ x₁.mor ⟶ x₂.mor} {c₂ : s₂ ≫ x₁.mor ⟶ x₂.mor}
    {u₁ : x₁.elem ⟶ (F.map s₁).toFunctor.obj x₂.elem}
    {u₂ : x₁.elem ⟶ (F.map s₂).toFunctor.obj x₂.elem}
    (hs : s₁ = s₂)
    (hcell : c₁ = eqToHom (by rw [hs]) ≫ c₂)
    (hhom : u₁ = u₂ ≫ eqToHom (by rw [hs])) :
    (⟨s₁, c₁, u₁⟩ : LaxLiftPreHom x₁ x₂) = ⟨s₂, c₂, u₂⟩ := by
  subst hs
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hcell hhom
  subst hcell; subst hhom; rfl

omit [Bicategory.Strict C] in
lemma ext_mk_rfl {x₁ x₂ : LaxLiftObj F A}
    {s : x₂.base ⟶ x₁.base}
    {c₁ c₂ : s ≫ x₁.mor ⟶ x₂.mor}
    {u₁ u₂ : x₁.elem ⟶ (F.map s).toFunctor.obj x₂.elem}
    (hcell : c₁ = c₂) (hhom : u₁ = u₂) :
    (⟨s, c₁, u₁⟩ : LaxLiftPreHom x₁ x₂) = ⟨s, c₂, u₂⟩ := by
  subst hcell; subst hhom; rfl

lemma id_mk {B : C} {g : B ⟶ A} {y : F.obj B} :
    id (⟨B, g, y⟩ : LaxLiftObj F A) =
      ⟨𝟙 B, eqToHom (Strict.id_comp g), eqToHom (strict_map_id_obj F B y).symm⟩ := by rfl

lemma comp_mk {B₁ B₂ B₃ : C} {g₁ : B₁ ⟶ A} {g₂ : B₂ ⟶ A} {g₃ : B₃ ⟶ A}
    {y₁ : F.obj B₁} {y₂ : F.obj B₂} {y₃ : F.obj B₃}
    {s₁ : B₂ ⟶ B₁} {c₁ : s₁ ≫ g₁ ⟶ g₂} {u₁ : y₁ ⟶ (F.map s₁).toFunctor.obj y₂}
    {s₂ : B₃ ⟶ B₂} {c₂ : s₂ ≫ g₂ ⟶ g₃} {u₂ : y₂ ⟶ (F.map s₂).toFunctor.obj y₃} :
    comp (x₁ := (⟨B₁, g₁, y₁⟩ : LaxLiftObj F A)) (x₂ := ⟨B₂, g₂, y₂⟩) (x₃ := ⟨B₃, g₃, y₃⟩)
        ⟨s₁, c₁, u₁⟩ ⟨s₂, c₂, u₂⟩ =
      ⟨s₂ ≫ s₁, eqToHom (Strict.assoc s₂ s₁ g₁) ≫ (s₂ ◁ c₁) ≫ c₂,
        u₁ ≫ (F.map s₁).toFunctor.map u₂ ≫
          eqToHom (strict_map_comp_obj F s₂ s₁ y₃).symm⟩ := by rfl

omit [Bicategory.Strict C] in
lemma ext_mk' {B₁ B₂ : C} {g₁ : B₁ ⟶ A} {g₂ : B₂ ⟶ A}
    {y₁ : F.obj B₁} {y₂ : F.obj B₂}
    {s₁ s₂ : B₂ ⟶ B₁}
    {c₁ : s₁ ≫ g₁ ⟶ g₂} {c₂ : s₂ ≫ g₁ ⟶ g₂}
    {u₁ : y₁ ⟶ (F.map s₁).toFunctor.obj y₂}
    {u₂ : y₁ ⟶ (F.map s₂).toFunctor.obj y₂}
    (hs : s₁ = s₂)
    (hcell : c₁ = eqToHom (by rw [hs]) ≫ c₂)
    (hhom : u₁ = u₂ ≫ eqToHom (by rw [hs])) :
    (⟨s₁, c₁, u₁⟩ : LaxLiftPreHom (⟨B₁, g₁, y₁⟩ : LaxLiftObj F A) ⟨B₂, g₂, y₂⟩) =
      ⟨s₂, c₂, u₂⟩ :=
  ext_mk hs hcell hhom

omit [Bicategory.Strict C] in
lemma ext_mk_rfl' {B₁ B₂ : C} {g₁ : B₁ ⟶ A} {g₂ : B₂ ⟶ A}
    {y₁ : F.obj B₁} {y₂ : F.obj B₂}
    {s : B₂ ⟶ B₁}
    {c₁ c₂ : s ≫ g₁ ⟶ g₂}
    {u₁ u₂ : y₁ ⟶ (F.map s).toFunctor.obj y₂}
    (hcell : c₁ = c₂) (hhom : u₁ = u₂) :
    (⟨s, c₁, u₁⟩ : LaxLiftPreHom (⟨B₁, g₁, y₁⟩ : LaxLiftObj F A) ⟨B₂, g₂, y₂⟩) =
      ⟨s, c₂, u₂⟩ :=
  ext_mk_rfl hcell hhom

lemma id_comp {x₁ x₂ : LaxLiftObj F A} (φ : LaxLiftPreHom x₁ x₂) :
    comp (id x₁) φ = φ := by
  dsimp only [comp, id]
  refine ext_mk (Strict.comp_id φ.s) ?_ ?_
  · simp
  · simp only [strict_map_id_map, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    simp

lemma comp_id {x₁ x₂ : LaxLiftObj F A} (φ : LaxLiftPreHom x₁ x₂) :
    comp φ (id x₂) = φ := by
  dsimp only [comp, id]
  refine ext_mk (Strict.id_comp φ.s) ?_ ?_
  · simp only [strict_whiskerLeft_id, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    simp
  · simp [eqToHom_map]

lemma assoc {x₁ x₂ x₃ x₄ : LaxLiftObj F A}
    (φ : LaxLiftPreHom x₁ x₂) (ψ : LaxLiftPreHom x₂ x₃) (χ : LaxLiftPreHom x₃ x₄) :
    comp (comp φ ψ) χ = comp φ (comp ψ χ) := by
  dsimp only [comp]
  refine ext_mk (Strict.assoc χ.s ψ.s φ.s).symm ?_ ?_
  · simp only [whiskerLeft_comp, whiskerLeft_eqToHom, strict_whiskerLeft_comp,
      Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  · simp only [Functor.map_comp, eqToHom_map, strict_map_comp_map,
      Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

end LaxLiftPreHom

/-- Elementary 2-cell congruence relation on pre-morphisms of `F^# A`: for `γ : s ⟶ s'`,
`(s, (γ ▷ g₁) ≫ α, u) ~ (s', α, u ≫ (F.map₂ γ)_y₂)`. -/
inductive LaxLiftRel (F : StrictPseudofunctor C Cat.{v₁, u₁}) (A : C)
    {x₁ x₂ : LaxLiftObj F A} : LaxLiftPreHom x₁ x₂ → LaxLiftPreHom x₁ x₂ → Prop where
  | mk {s s' : x₂.base ⟶ x₁.base} (γ : s ⟶ s') (α : s' ≫ x₁.mor ⟶ x₂.mor)
      (u : x₁.elem ⟶ (F.map s).toFunctor.obj x₂.elem) :
      LaxLiftRel F A ⟨s, (γ ▷ x₁.mor) ≫ α, u⟩
        ⟨s', α, u ≫ (F.map₂ γ).toNatTrans.app x₂.elem⟩

lemma laxLiftRel_comp_right {F : StrictPseudofunctor C Cat.{v₁, u₁}} {A : C}
    {x₁ x₂ x₃ : LaxLiftObj F A} {φ₁ φ₂ : LaxLiftPreHom x₁ x₂}
    (h : LaxLiftRel F A φ₁ φ₂) (ψ : LaxLiftPreHom x₂ x₃) :
    LaxLiftRel F A (φ₁.comp ψ) (φ₂.comp ψ) := by
  cases h with
  | mk γ α u =>
    have h₁ : LaxLiftPreHom.comp ⟨_, (γ ▷ x₁.mor) ≫ α, u⟩ ψ =
        ⟨ψ.s ≫ _, ((ψ.s ◁ γ) ▷ x₁.mor) ≫
          (eqToHom (Strict.assoc ψ.s _ x₁.mor) ≫ (ψ.s ◁ α) ≫ ψ.cell),
          u ≫ (F.map _).toFunctor.map ψ.hom ≫
            eqToHom (strict_map_comp_obj F ψ.s _ x₃.elem).symm⟩ := by
      dsimp only [LaxLiftPreHom.comp]
      refine LaxLiftPreHom.ext_mk_rfl ?_ rfl
      simp only [whiskerLeft_comp, strict_whiskerLeft_whiskerRight, Category.assoc,
        eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    have h₂ : LaxLiftPreHom.comp ⟨_, α, u ≫ (F.map₂ γ).toNatTrans.app x₂.elem⟩ ψ =
        ⟨ψ.s ≫ _, eqToHom (Strict.assoc ψ.s _ x₁.mor) ≫ (ψ.s ◁ α) ≫ ψ.cell,
          (u ≫ (F.map _).toFunctor.map ψ.hom ≫
            eqToHom (strict_map_comp_obj F ψ.s _ x₃.elem).symm) ≫
            (F.map₂ (ψ.s ◁ γ)).toNatTrans.app x₃.elem⟩ := by
      dsimp only [LaxLiftPreHom.comp]
      refine LaxLiftPreHom.ext_mk_rfl rfl ?_
      simp only [strict_map₂_whisker_left_app, Category.assoc]
      rw [← Category.assoc ((F.map₂ γ).toNatTrans.app x₂.elem),
        ← (F.map₂ γ).toNatTrans.naturality ψ.hom]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [h₁, h₂]
    exact LaxLiftRel.mk (ψ.s ◁ γ) _ _

lemma laxLiftRel_comp_left {F : StrictPseudofunctor C Cat.{v₁, u₁}} {A : C}
    {x₀ x₁ x₂ : LaxLiftObj F A} (φ : LaxLiftPreHom x₀ x₁)
    {ψ₁ ψ₂ : LaxLiftPreHom x₁ x₂} (h : LaxLiftRel F A ψ₁ ψ₂) :
    LaxLiftRel F A (φ.comp ψ₁) (φ.comp ψ₂) := by
  cases h with
  | mk γ α u =>
    have h₁ : LaxLiftPreHom.comp φ ⟨_, (γ ▷ x₁.mor) ≫ α, u⟩ =
        ⟨_ ≫ φ.s, ((γ ▷ φ.s) ▷ x₀.mor) ≫
          (eqToHom (Strict.assoc _ φ.s x₀.mor) ≫ (_ ◁ φ.cell) ≫ α),
          φ.hom ≫ (F.map φ.s).toFunctor.map u ≫
            eqToHom (strict_map_comp_obj F _ φ.s x₂.elem).symm⟩ := by
      dsimp only [LaxLiftPreHom.comp]
      refine LaxLiftPreHom.ext_mk_rfl ?_ rfl
      have hex := Bicategory.whisker_exchange γ φ.cell
      have hassoc := strict_whiskerRight_comp γ φ.s x₀.mor
      calc eqToHom (Strict.assoc _ φ.s x₀.mor) ≫ (_ ◁ φ.cell) ≫ ((γ ▷ x₁.mor) ≫ α)
          = eqToHom (Strict.assoc _ φ.s x₀.mor) ≫ ((_ ◁ φ.cell) ≫ (γ ▷ x₁.mor)) ≫ α := by
            simp only [Category.assoc]
        _ = eqToHom (Strict.assoc _ φ.s x₀.mor) ≫ ((γ ▷ (φ.s ≫ x₀.mor)) ≫ (_ ◁ φ.cell)) ≫ α := by
            rw [hex]
        _ = ((γ ▷ φ.s) ▷ x₀.mor) ≫ eqToHom (Strict.assoc _ φ.s x₀.mor) ≫
              (_ ◁ φ.cell) ≫ α := by
            rw [hassoc]; simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
              Category.id_comp]
    have h₂ : LaxLiftPreHom.comp φ ⟨_, α, u ≫ (F.map₂ γ).toNatTrans.app x₂.elem⟩ =
        ⟨_ ≫ φ.s, eqToHom (Strict.assoc _ φ.s x₀.mor) ≫ (_ ◁ φ.cell) ≫ α,
          (φ.hom ≫ (F.map φ.s).toFunctor.map u ≫
              eqToHom (strict_map_comp_obj F _ φ.s x₂.elem).symm) ≫
            (F.map₂ (γ ▷ φ.s)).toNatTrans.app x₂.elem⟩ := by
      dsimp only [LaxLiftPreHom.comp]
      refine LaxLiftPreHom.ext_mk_rfl rfl ?_
      simp only [Functor.map_comp, strict_map₂_whisker_right_app, Category.assoc,
        eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [h₁, h₂]
    exact LaxLiftRel.mk (γ ▷ φ.s) _ _

/-- Morphisms in `F^# A`: pre-morphisms quotiented by the 2-cell congruence `LaxLiftRel`. -/
abbrev LaxLiftHom (F : StrictPseudofunctor C Cat.{v₁, u₁}) (A : C)
    (x₁ x₂ : LaxLiftObj F A) : Type (max v w v₁) :=
  Quot (LaxLiftRel F A (x₁ := x₁) (x₂ := x₂))

/-- Category structure on `LaxLiftObj F A` (`F^# A`). -/
instance instCategoryLaxLiftObj (F : StrictPseudofunctor C Cat.{v₁, u₁}) (A : C) :
    Category.{max v w v₁} (LaxLiftObj F A) where
  Hom := LaxLiftHom F A
  id x := Quot.mk _ (LaxLiftPreHom.id x)
  comp f g :=
    Quot.liftOn f
      (fun φ ↦ Quot.liftOn g (fun ψ ↦ Quot.mk _ (φ.comp ψ))
        (fun _ _ h ↦ Quot.sound (laxLiftRel_comp_left φ h)))
      (fun _ _ h ↦ Quot.inductionOn g fun ψ ↦ Quot.sound (laxLiftRel_comp_right h ψ))
  id_comp f := Quot.inductionOn f fun φ ↦ congrArg (Quot.mk _) (LaxLiftPreHom.id_comp φ)
  comp_id f := Quot.inductionOn f fun φ ↦ congrArg (Quot.mk _) (LaxLiftPreHom.comp_id φ)
  assoc f g h :=
    Quot.inductionOn f fun φ ↦ Quot.inductionOn g fun ψ ↦ Quot.inductionOn h fun χ ↦
      congrArg (Quot.mk _) (LaxLiftPreHom.assoc φ ψ χ)

/-- Quotient projection from pre-morphisms to morphisms in `F^# A`. -/
@[expose] def LaxLiftHom.mk {F : StrictPseudofunctor C Cat.{v₁, u₁}} {A : C}
    {x₁ x₂ : LaxLiftObj F A} (φ : LaxLiftPreHom x₁ x₂) : x₁ ⟶ x₂ :=
  Quot.mk _ φ

/-- Induction principle on morphisms in `F^# A`. -/
lemma LaxLiftHom.ind {F : StrictPseudofunctor C Cat.{v₁, u₁}} {A : C}
    {x₁ x₂ : LaxLiftObj F A} {motive : (x₁ ⟶ x₂) → Prop}
    (mk : ∀ φ : LaxLiftPreHom x₁ x₂, motive (LaxLiftHom.mk φ)) (f : x₁ ⟶ x₂) :
    motive f :=
  Quot.inductionOn f mk

/-- Universal property for defining functions out of morphisms in `F^# A`. -/
@[expose] def LaxLiftHom.lift {F : StrictPseudofunctor C Cat.{v₁, u₁}} {A : C}
    {x₁ x₂ : LaxLiftObj F A} {β : Sort*}
    (f : LaxLiftPreHom x₁ x₂ → β)
    (hf : ∀ {φ ψ}, LaxLiftRel F A φ ψ → f φ = f ψ) : (x₁ ⟶ x₂) → β :=
  Quot.lift f fun _ _ h ↦ hf h

@[simp]
lemma LaxLiftHom.lift_mk {F : StrictPseudofunctor C Cat.{v₁, u₁}} {A : C}
    {x₁ x₂ : LaxLiftObj F A} {β : Sort*}
    (f : LaxLiftPreHom x₁ x₂ → β)
    (hf : ∀ {φ ψ}, LaxLiftRel F A φ ψ → f φ = f ψ) (φ : LaxLiftPreHom x₁ x₂) :
    LaxLiftHom.lift f hf (LaxLiftHom.mk φ) = f φ := rfl

@[simp]
lemma laxLiftHom_id_eq {F : StrictPseudofunctor C Cat.{v₁, u₁}} {A : C} (x : LaxLiftObj F A) :
    𝟙 x = LaxLiftHom.mk (LaxLiftPreHom.id x) := rfl

@[simp]
lemma laxLiftHom_comp_mk {F : StrictPseudofunctor C Cat.{v₁, u₁}} {A : C}
    {x₁ x₂ x₃ : LaxLiftObj F A} (φ : LaxLiftPreHom x₁ x₂) (ψ : LaxLiftPreHom x₂ x₃) :
    LaxLiftHom.mk φ ≫ LaxLiftHom.mk ψ = LaxLiftHom.mk (φ.comp ψ) := rfl

lemma laxLiftHom_sound {F : StrictPseudofunctor C Cat.{v₁, u₁}} {A : C}
    {x₁ x₂ : LaxLiftObj F A} {φ ψ : LaxLiftPreHom x₁ x₂} (h : LaxLiftRel F A φ ψ) :
    LaxLiftHom.mk φ = LaxLiftHom.mk ψ :=
  Quot.sound h

/-- Existence of a morphism in `F^# A` is equivalent to existence of a pre-morphism triple
`(s, α, u)`. -/
lemma laxLiftHom_nonempty_iff {F : StrictPseudofunctor C Cat.{v₁, u₁}} {A : C}
    {x₁ x₂ : LaxLiftObj F A} :
    Nonempty (x₁ ⟶ x₂) ↔ Nonempty (LaxLiftPreHom x₁ x₂) :=
  ⟨fun ⟨f⟩ ↦ Quot.inductionOn f fun φ ↦ ⟨φ⟩, fun ⟨φ⟩ ↦ ⟨LaxLiftHom.mk φ⟩⟩

lemma laxLiftObj_eqToHom_mor {F : StrictPseudofunctor C Cat.{v₁, u₁}} {A : C}
    {B : C} {g₁ g₂ : B ⟶ A} {y : F.obj B} (hg : g₁ = g₂) :
    (eqToHom (LaxLiftObj.ext rfl (heq_of_eq hg) HEq.rfl) :
      (⟨B, g₁, y⟩ : LaxLiftObj F A) ⟶ ⟨B, g₂, y⟩) =
      LaxLiftHom.mk ⟨𝟙 B, eqToHom (by rw [Strict.id_comp, hg]),
        eqToHom (strict_map_id_obj F B y).symm⟩ := by
  subst hg
  simp [LaxLiftPreHom.id]

lemma laxLiftObj_eqToHom_elem {F : StrictPseudofunctor C Cat.{v₁, u₁}} {A : C}
    {B : C} {g : B ⟶ A} {y₁ y₂ : F.obj B} (hy : y₁ = y₂) :
    (eqToHom (LaxLiftObj.ext rfl HEq.rfl (heq_of_eq hy)) :
      (⟨B, g, y₁⟩ : LaxLiftObj F A) ⟶ ⟨B, g, y₂⟩) =
      LaxLiftHom.mk ⟨𝟙 B, eqToHom (Strict.id_comp g),
        eqToHom hy ≫ eqToHom (strict_map_id_obj F B y₂).symm⟩ := by
  subst hy
  simp [LaxLiftPreHom.id]

lemma laxLiftObj_eqToHom_mor_elem {F : StrictPseudofunctor C Cat.{v₁, u₁}} {A : C}
    {B : C} {g₁ g₂ : B ⟶ A} {y₁ y₂ : F.obj B} (hg : g₁ = g₂) (hy : y₁ = y₂) :
    (eqToHom (LaxLiftObj.ext rfl (heq_of_eq hg) (heq_of_eq hy)) :
      (⟨B, g₁, y₁⟩ : LaxLiftObj F A) ⟶ ⟨B, g₂, y₂⟩) =
      LaxLiftHom.mk ⟨𝟙 B, eqToHom (by rw [Strict.id_comp, hg]),
        eqToHom hy ≫ eqToHom (strict_map_id_obj F B y₂).symm⟩ := by
  subst hg; subst hy
  simp [LaxLiftPreHom.id]

/-- Action of a 1-morphism `f : A ⟶ A'` on `LaxLiftObj F A ⥤ LaxLiftObj F A'`. -/
@[expose] def laxLiftMap (F : StrictPseudofunctor C Cat.{v₁, u₁}) {A A' : C} (f : A ⟶ A') :
    LaxLiftObj F A ⥤ LaxLiftObj F A' where
  obj x := ⟨x.base, x.mor ≫ f, x.elem⟩
  map {x₁ x₂} h := Quot.liftOn h
    (fun φ ↦ LaxLiftHom.mk ⟨φ.s, eqToHom (Strict.assoc φ.s x₁.mor f).symm ≫ (φ.cell ▷ f), φ.hom⟩)
    (fun _ _ hr ↦ by
      cases hr with
      | mk γ α u =>
        apply laxLiftHom_sound
        have h₁ : (⟨_, eqToHom (Strict.assoc _ x₁.mor f).symm ≫ (((γ ▷ x₁.mor) ≫ α) ▷ f), u⟩ :
            LaxLiftPreHom ⟨x₁.base, x₁.mor ≫ f, x₁.elem⟩ ⟨x₂.base, x₂.mor ≫ f, x₂.elem⟩) =
          ⟨_, (γ ▷ (x₁.mor ≫ f)) ≫
            (eqToHom (Strict.assoc _ x₁.mor f).symm ≫ (α ▷ f)), u⟩ := by
          refine LaxLiftPreHom.ext_mk_rfl ?_ rfl
          rw [strict_whiskerRight_comp]
          simp only [comp_whiskerRight, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
            Category.id_comp]
        rw [h₁]
        exact LaxLiftRel.mk
          (x₁ := ⟨x₁.base, x₁.mor ≫ f, x₁.elem⟩) (x₂ := ⟨x₂.base, x₂.mor ≫ f, x₂.elem⟩)
          γ (eqToHom (Strict.assoc _ x₁.mor f).symm ≫ (α ▷ f)) u)
  map_id x := by
    rcases x with ⟨B, g, y⟩
    change LaxLiftHom.mk ⟨𝟙 B, eqToHom (Strict.assoc (𝟙 B) g f).symm ≫
        (eqToHom (Strict.id_comp g) ▷ f), eqToHom (strict_map_id_obj F B y).symm⟩ =
      LaxLiftHom.mk (LaxLiftPreHom.id (⟨B, g ≫ f, y⟩ : LaxLiftObj F A'))
    rw [LaxLiftPreHom.id_mk]
    apply congrArg LaxLiftHom.mk
    refine LaxLiftPreHom.ext_mk_rfl' ?_ rfl
    simp [eqToHom_whiskerRight]
  map_comp {x₁ x₂ x₃} h₁ h₂ := by
    rcases x₁ with ⟨B₁, g₁, y₁⟩; rcases x₂ with ⟨B₂, g₂, y₂⟩; rcases x₃ with ⟨B₃, g₃, y₃⟩
    refine Quot.inductionOn h₁ fun ⟨s₁, c₁, u₁⟩ ↦ Quot.inductionOn h₂ fun ⟨s₂, c₂, u₂⟩ ↦ ?_
    dsimp only at s₁ c₁ u₁ s₂ c₂ u₂
    change LaxLiftHom.mk (x₁ := (⟨B₁, g₁ ≫ f, y₁⟩ : LaxLiftObj F A'))
        (x₂ := ⟨B₃, g₃ ≫ f, y₃⟩) ⟨s₂ ≫ s₁,
        eqToHom (Strict.assoc (s₂ ≫ s₁) g₁ f).symm ≫
          ((eqToHom (Strict.assoc s₂ s₁ g₁) ≫ (s₂ ◁ c₁) ≫ c₂) ▷ f),
        u₁ ≫ (F.map s₁).toFunctor.map u₂ ≫ eqToHom (strict_map_comp_obj F s₂ s₁ y₃).symm⟩ =
      LaxLiftHom.mk (LaxLiftPreHom.comp
        (x₁ := (⟨B₁, g₁ ≫ f, y₁⟩ : LaxLiftObj F A')) (x₂ := ⟨B₂, g₂ ≫ f, y₂⟩)
        (x₃ := ⟨B₃, g₃ ≫ f, y₃⟩)
        ⟨s₁, eqToHom (Strict.assoc s₁ g₁ f).symm ≫ (c₁ ▷ f), u₁⟩
        ⟨s₂, eqToHom (Strict.assoc s₂ g₂ f).symm ≫ (c₂ ▷ f), u₂⟩)
    rw [LaxLiftPreHom.comp_mk]
    apply congrArg LaxLiftHom.mk
    refine LaxLiftPreHom.ext_mk_rfl' ?_ rfl
    simp only [comp_whiskerRight, whiskerLeft_comp, eqToHom_whiskerRight, whiskerLeft_eqToHom,
      strict_whiskerLeft_whiskerRight, Category.assoc, eqToHom_trans_assoc]

/-- Action of a 2-morphism `θ : f ⟶ f'` on `laxLiftMap F f ⟶ laxLiftMap F f'`. -/
@[expose] def laxLiftMap₂ (F : StrictPseudofunctor C Cat.{v₁, u₁}) {A A' : C} {f f' : A ⟶ A'}
    (θ : f ⟶ f') : laxLiftMap F f ⟶ laxLiftMap F f' where
  app x := LaxLiftHom.mk
    ⟨𝟙 x.base, eqToHom (Strict.id_comp (x.mor ≫ f)) ≫ (x.mor ◁ θ),
      eqToHom (congrArg (fun k ↦ k.toFunctor.obj x.elem) (F.map_id x.base)).symm⟩
  naturality {x₁ x₂} h := by
    rcases x₁ with ⟨B₁, g₁, y₁⟩; rcases x₂ with ⟨B₂, g₂, y₂⟩
    refine Quot.inductionOn h fun ⟨s, c, u⟩ ↦ ?_
    dsimp only at s c u
    change LaxLiftHom.mk (LaxLiftPreHom.comp
        (x₁ := (⟨B₁, g₁ ≫ f, y₁⟩ : LaxLiftObj F A')) (x₂ := ⟨B₂, g₂ ≫ f, y₂⟩)
        (x₃ := ⟨B₂, g₂ ≫ f', y₂⟩)
        ⟨s, eqToHom (Strict.assoc s g₁ f).symm ≫ (c ▷ f), u⟩
        ⟨𝟙 B₂, eqToHom (Strict.id_comp (g₂ ≫ f)) ≫ (g₂ ◁ θ),
          eqToHom (strict_map_id_obj F B₂ y₂).symm⟩) =
      LaxLiftHom.mk (LaxLiftPreHom.comp
        (x₁ := (⟨B₁, g₁ ≫ f, y₁⟩ : LaxLiftObj F A')) (x₂ := ⟨B₁, g₁ ≫ f', y₁⟩)
        (x₃ := ⟨B₂, g₂ ≫ f', y₂⟩)
        ⟨𝟙 B₁, eqToHom (Strict.id_comp (g₁ ≫ f)) ≫ (g₁ ◁ θ),
          eqToHom (strict_map_id_obj F B₁ y₁).symm⟩
        ⟨s, eqToHom (Strict.assoc s g₁ f').symm ≫ (c ▷ f'), u⟩)
    rw [LaxLiftPreHom.comp_mk, LaxLiftPreHom.comp_mk]
    apply congrArg LaxLiftHom.mk
    refine LaxLiftPreHom.ext_mk' ((Strict.id_comp s).trans (Strict.comp_id s).symm) ?_ ?_
    · simp only [whiskerLeft_comp, whiskerLeft_eqToHom, strict_whiskerLeft_id, Category.assoc,
        eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      have hex := Bicategory.whisker_exchange c θ
      calc eqToHom _ ≫ (c ▷ f) ≫ (g₂ ◁ θ)
          = eqToHom _ ≫ ((c ▷ f) ≫ (g₂ ◁ θ)) := rfl
        _ = eqToHom _ ≫ (((s ≫ g₁) ◁ θ) ≫ (c ▷ f')) := by rw [← hex]
        _ = eqToHom _ ≫ (s ◁ (g₁ ◁ θ)) ≫ eqToHom _ ≫ (c ▷ f') := by
            rw [strict_whiskerLeft_comp]
            simp only [Category.assoc, eqToHom_trans_assoc]
    · simp only [strict_map_id_map, eqToHom_map, Category.assoc, eqToHom_trans_assoc,
        eqToHom_trans, eqToHom_refl, Category.id_comp]

lemma laxLiftMap_id (F : StrictPseudofunctor C Cat.{v₁, u₁}) (A : C) :
    (laxLiftMap F (𝟙 A)).toCatHom = 𝟙 (Cat.of (LaxLiftObj F A)) := by
  apply Cat.ext
  change laxLiftMap F (𝟙 A) = 𝟭 (LaxLiftObj F A)
  refine CategoryTheory.Functor.ext
    (fun x ↦ LaxLiftObj.ext rfl (heq_of_eq (Strict.comp_id x.mor)) HEq.rfl) ?_
  intro x₁ x₂ h
  rcases x₁ with ⟨B₁, g₁, y₁⟩; rcases x₂ with ⟨B₂, g₂, y₂⟩
  refine Quot.inductionOn h fun ⟨s, c, u⟩ ↦ ?_
  dsimp only at s c u
  change LaxLiftHom.mk (x₁ := (⟨B₁, g₁ ≫ 𝟙 A, y₁⟩ : LaxLiftObj F A))
      (x₂ := ⟨B₂, g₂ ≫ 𝟙 A, y₂⟩)
      ⟨s, eqToHom (Strict.assoc s g₁ (𝟙 A)).symm ≫ (c ▷ 𝟙 A), u⟩ =
    (eqToHom (LaxLiftObj.ext rfl (heq_of_eq (Strict.comp_id g₁)) HEq.rfl) :
      (⟨B₁, g₁ ≫ 𝟙 A, y₁⟩ : LaxLiftObj F A) ⟶ ⟨B₁, g₁, y₁⟩) ≫
    LaxLiftHom.mk (x₁ := (⟨B₁, g₁, y₁⟩ : LaxLiftObj F A)) (x₂ := ⟨B₂, g₂, y₂⟩) ⟨s, c, u⟩ ≫
    (eqToHom (LaxLiftObj.ext rfl (heq_of_eq (Strict.comp_id g₂).symm) HEq.rfl) :
      (⟨B₂, g₂, y₂⟩ : LaxLiftObj F A) ⟶ ⟨B₂, g₂ ≫ 𝟙 A, y₂⟩)
  rw [laxLiftObj_eqToHom_mor (Strict.comp_id g₁),
    laxLiftObj_eqToHom_mor (Strict.comp_id g₂).symm]
  simp only [laxLiftHom_comp_mk, LaxLiftPreHom.comp_mk]
  apply congrArg LaxLiftHom.mk
  refine LaxLiftPreHom.ext_mk' (by simp) ?_ ?_
  · simp only [strict_whiskerRight_id, strict_whiskerLeft_id, whiskerLeft_eqToHom,
      Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  · simp only [strict_map_id_map, eqToHom_map, Category.assoc,
      eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id]

lemma laxLiftMap_comp (F : StrictPseudofunctor C Cat.{v₁, u₁}) {A₁ A₂ A₃ : C}
    (f : A₁ ⟶ A₂) (g : A₂ ⟶ A₃) :
    (laxLiftMap F (f ≫ g)).toCatHom = (laxLiftMap F f).toCatHom ≫ (laxLiftMap F g).toCatHom := by
  apply Cat.ext
  change laxLiftMap F (f ≫ g) = laxLiftMap F f ⋙ laxLiftMap F g
  refine CategoryTheory.Functor.ext
    (fun x ↦ LaxLiftObj.ext rfl (heq_of_eq (Strict.assoc x.mor f g).symm) HEq.rfl) ?_
  intro x₁ x₂ h
  rcases x₁ with ⟨B₁, g₁, y₁⟩; rcases x₂ with ⟨B₂, g₂, y₂⟩
  refine Quot.inductionOn h fun ⟨s, c, u⟩ ↦ ?_
  dsimp only at s c u
  change LaxLiftHom.mk (x₁ := (⟨B₁, g₁ ≫ (f ≫ g), y₁⟩ : LaxLiftObj F A₃))
      (x₂ := ⟨B₂, g₂ ≫ (f ≫ g), y₂⟩)
      ⟨s, eqToHom (Strict.assoc s g₁ (f ≫ g)).symm ≫ (c ▷ (f ≫ g)), u⟩ =
    (eqToHom (LaxLiftObj.ext rfl (heq_of_eq (Strict.assoc g₁ f g).symm) HEq.rfl) :
      (⟨B₁, g₁ ≫ (f ≫ g), y₁⟩ : LaxLiftObj F A₃) ⟶ ⟨B₁, (g₁ ≫ f) ≫ g, y₁⟩) ≫
    LaxLiftHom.mk (x₁ := (⟨B₁, (g₁ ≫ f) ≫ g, y₁⟩ : LaxLiftObj F A₃))
      (x₂ := ⟨B₂, (g₂ ≫ f) ≫ g, y₂⟩)
      ⟨s, eqToHom (Strict.assoc s (g₁ ≫ f) g).symm ≫
        ((eqToHom (Strict.assoc s g₁ f).symm ≫ (c ▷ f)) ▷ g), u⟩ ≫
    (eqToHom (LaxLiftObj.ext rfl (heq_of_eq (Strict.assoc g₂ f g)) HEq.rfl) :
      (⟨B₂, (g₂ ≫ f) ≫ g, y₂⟩ : LaxLiftObj F A₃) ⟶ ⟨B₂, g₂ ≫ (f ≫ g), y₂⟩)
  rw [laxLiftObj_eqToHom_mor (Strict.assoc g₁ f g).symm,
    laxLiftObj_eqToHom_mor (Strict.assoc g₂ f g)]
  simp only [laxLiftHom_comp_mk, LaxLiftPreHom.comp_mk]
  apply congrArg LaxLiftHom.mk
  refine LaxLiftPreHom.ext_mk' (by simp) ?_ ?_
  · simp only [strict_whiskerRight_comp, strict_whiskerLeft_id, comp_whiskerRight,
      whiskerLeft_comp, eqToHom_whiskerRight, whiskerLeft_eqToHom, Category.assoc,
      eqToHom_trans_assoc, eqToHom_trans]
  · simp only [strict_map_id_map, eqToHom_map, Category.assoc,
      eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- The lax lift strict 2-functor `F^# : C → Cat` (Proposition 4.2). -/
@[expose] def laxLiftFunctor (F : StrictPseudofunctor C Cat.{v₁, u₁}) :
    StrictPseudofunctor C Cat.{max v w v₁, max u v u₁} :=
  StrictPseudofunctor.mk''
    { obj := fun A ↦ Cat.of (LaxLiftObj F A)
      map := fun f ↦ (laxLiftMap F f).toCatHom
      map₂ := fun θ ↦ (laxLiftMap₂ F θ).toCatHom₂
      map₂_id := fun f ↦ by
        apply Cat.Hom₂.ext; ext x
        rcases x with ⟨B, g, y⟩
        change LaxLiftHom.mk ⟨𝟙 B, eqToHom (Strict.id_comp (g ≫ f)) ≫ (g ◁ 𝟙 f),
            eqToHom (strict_map_id_obj F B y).symm⟩ =
          LaxLiftHom.mk (LaxLiftPreHom.id (⟨B, g ≫ f, y⟩ : LaxLiftObj F _))
        rw [LaxLiftPreHom.id_mk]
        apply congrArg LaxLiftHom.mk
        refine LaxLiftPreHom.ext_mk_rfl' ?_ rfl
        simp
      map₂_comp := fun θ₁ θ₂ ↦ by
        apply Cat.Hom₂.ext; ext x
        rcases x with ⟨B, g, y⟩
        change LaxLiftHom.mk ⟨𝟙 B, eqToHom (Strict.id_comp (g ≫ _)) ≫ (g ◁ (θ₁ ≫ θ₂)),
            eqToHom (strict_map_id_obj F B y).symm⟩ =
          LaxLiftHom.mk (LaxLiftPreHom.comp
            (x₁ := (⟨B, g ≫ _, y⟩ : LaxLiftObj F _)) (x₂ := ⟨B, g ≫ _, y⟩)
            (x₃ := ⟨B, g ≫ _, y⟩)
            ⟨𝟙 B, eqToHom (Strict.id_comp (g ≫ _)) ≫ (g ◁ θ₁),
              eqToHom (strict_map_id_obj F B y).symm⟩
            ⟨𝟙 B, eqToHom (Strict.id_comp (g ≫ _)) ≫ (g ◁ θ₂),
              eqToHom (strict_map_id_obj F B y).symm⟩)
        rw [LaxLiftPreHom.comp_mk]
        apply congrArg LaxLiftHom.mk
        refine LaxLiftPreHom.ext_mk' (Strict.id_comp (𝟙 B)).symm ?_ ?_
        · simp only [whiskerLeft_comp, whiskerLeft_eqToHom, strict_whiskerLeft_id,
            Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        · simp only [strict_map_id_map, eqToHom_trans]
      map_id := laxLiftMap_id F
      map_comp := laxLiftMap_comp F
      map₂_whisker_left := fun {a b c} f {g g'} θ ↦ by
        apply Cat.Hom₂.ext; ext x
        rcases x with ⟨B, h, y⟩
        simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.eqToHom_app]
        have h1 : (eqToHom (congrArg (fun k ↦ k.toFunctor.obj ⟨B, h, y⟩)
            (laxLiftMap_comp F f g)) :
            (⟨B, h ≫ (f ≫ g), y⟩ : LaxLiftObj F c) ⟶ ⟨B, (h ≫ f) ≫ g, y⟩) =
            LaxLiftHom.mk ⟨𝟙 B, eqToHom (by rw [Strict.id_comp, Strict.assoc]),
              eqToHom (strict_map_id_obj F B y).symm⟩ :=
          laxLiftObj_eqToHom_mor (Strict.assoc h f g).symm
        have h2 : (eqToHom (congrArg (fun k ↦ k.toFunctor.obj ⟨B, h, y⟩)
            (laxLiftMap_comp F f g').symm) :
            (⟨B, (h ≫ f) ≫ g', y⟩ : LaxLiftObj F c) ⟶ ⟨B, h ≫ (f ≫ g'), y⟩) =
            LaxLiftHom.mk ⟨𝟙 B, eqToHom (by rw [Strict.id_comp, Strict.assoc]),
              eqToHom (strict_map_id_obj F B y).symm⟩ :=
          laxLiftObj_eqToHom_mor (Strict.assoc h f g')
        change LaxLiftHom.mk ⟨𝟙 B, eqToHom (Strict.id_comp (h ≫ (f ≫ g))) ≫ (h ◁ (f ◁ θ)),
            eqToHom (strict_map_id_obj F B y).symm⟩ =
          (eqToHom (congrArg (fun k ↦ k.toFunctor.obj ⟨B, h, y⟩) (laxLiftMap_comp F f g)) :
            (⟨B, h ≫ (f ≫ g), y⟩ : LaxLiftObj F c) ⟶ ⟨B, (h ≫ f) ≫ g, y⟩) ≫
          LaxLiftHom.mk ⟨𝟙 B, eqToHom (Strict.id_comp ((h ≫ f) ≫ g)) ≫ ((h ≫ f) ◁ θ),
            eqToHom (strict_map_id_obj F B y).symm⟩ ≫
          (eqToHom (congrArg (fun k ↦ k.toFunctor.obj ⟨B, h, y⟩) (laxLiftMap_comp F f g').symm) :
            (⟨B, (h ≫ f) ≫ g', y⟩ : LaxLiftObj F c) ⟶ ⟨B, h ≫ (f ≫ g'), y⟩)
        rw [h1, h2]
        simp only [laxLiftHom_comp_mk, LaxLiftPreHom.comp_mk]
        apply congrArg LaxLiftHom.mk
        refine LaxLiftPreHom.ext_mk' (by simp) ?_ ?_
        · simp only [strict_whiskerLeft_id, strict_whiskerLeft_comp, whiskerLeft_comp,
            whiskerLeft_eqToHom, Category.assoc, eqToHom_trans_assoc, eqToHom_trans,
            eqToHom_refl, Category.comp_id]
        · simp only [strict_map_id_map, eqToHom_trans]
      map₂_whisker_right := fun {a b c} {f f'} θ g ↦ by
        apply Cat.Hom₂.ext; ext x
        rcases x with ⟨B, h, y⟩
        simp only [Cat.Hom₂.comp_app, Cat.whiskerRight_app, Cat.eqToHom_app]
        have h1 : (eqToHom (congrArg (fun k ↦ k.toFunctor.obj ⟨B, h, y⟩)
            (laxLiftMap_comp F f g)) :
            (⟨B, h ≫ (f ≫ g), y⟩ : LaxLiftObj F c) ⟶ ⟨B, (h ≫ f) ≫ g, y⟩) =
            LaxLiftHom.mk ⟨𝟙 B, eqToHom (by rw [Strict.id_comp, Strict.assoc]),
              eqToHom (strict_map_id_obj F B y).symm⟩ :=
          laxLiftObj_eqToHom_mor (Strict.assoc h f g).symm
        have h2 : (eqToHom (congrArg (fun k ↦ k.toFunctor.obj ⟨B, h, y⟩)
            (laxLiftMap_comp F f' g).symm) :
            (⟨B, (h ≫ f') ≫ g, y⟩ : LaxLiftObj F c) ⟶ ⟨B, h ≫ (f' ≫ g), y⟩) =
            LaxLiftHom.mk ⟨𝟙 B, eqToHom (by rw [Strict.id_comp, Strict.assoc]),
              eqToHom (strict_map_id_obj F B y).symm⟩ :=
          laxLiftObj_eqToHom_mor (Strict.assoc h f' g)
        change LaxLiftHom.mk ⟨𝟙 B, eqToHom (Strict.id_comp (h ≫ (f ≫ g))) ≫ (h ◁ (θ ▷ g)),
            eqToHom (strict_map_id_obj F B y).symm⟩ =
          (eqToHom (congrArg (fun k ↦ k.toFunctor.obj ⟨B, h, y⟩) (laxLiftMap_comp F f g)) :
            (⟨B, h ≫ (f ≫ g), y⟩ : LaxLiftObj F c) ⟶ ⟨B, (h ≫ f) ≫ g, y⟩) ≫
          LaxLiftHom.mk ⟨𝟙 B, eqToHom (Strict.assoc (𝟙 B) (h ≫ f) g).symm ≫
              ((eqToHom (Strict.id_comp (h ≫ f)) ≫ (h ◁ θ)) ▷ g),
            eqToHom (strict_map_id_obj F B y).symm⟩ ≫
          (eqToHom (congrArg (fun k ↦ k.toFunctor.obj ⟨B, h, y⟩) (laxLiftMap_comp F f' g).symm) :
            (⟨B, (h ≫ f') ≫ g, y⟩ : LaxLiftObj F c) ⟶ ⟨B, h ≫ (f' ≫ g), y⟩)
        rw [h1, h2]
        simp only [laxLiftHom_comp_mk, LaxLiftPreHom.comp_mk]
        apply congrArg LaxLiftHom.mk
        refine LaxLiftPreHom.ext_mk' (by simp) ?_ ?_
        · simp only [strict_whiskerLeft_id, strict_whiskerLeft_whiskerRight, whiskerLeft_comp,
            comp_whiskerRight, whiskerLeft_eqToHom, eqToHom_whiskerRight, Category.assoc,
            eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
        · simp only [strict_map_id_map, eqToHom_trans] }

@[simp]
lemma laxLiftFunctor_obj (F : StrictPseudofunctor C Cat.{v₁, u₁}) (A : C) :
    (laxLiftFunctor F).obj A = Cat.of (LaxLiftObj F A) := rfl

@[simp]
lemma laxLiftFunctor_map_obj (F : StrictPseudofunctor C Cat.{v₁, u₁}) {A A' : C}
    (f : A ⟶ A') (x : LaxLiftObj F A) :
    ((laxLiftFunctor F).map f).toFunctor.obj x = ⟨x.base, x.mor ≫ f, x.elem⟩ := rfl


end Prop42

end Papers.arxiv_2210_01720

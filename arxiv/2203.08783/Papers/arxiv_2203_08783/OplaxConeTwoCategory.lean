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

public import Papers.arxiv_2203_08783.TwoCones

/-!
# 2-Category of Oplax Cones and Factoring Sub-2-Category

Formalizes the 2-category `2Cone F` of oplax cones over a 2-functor `F : C ⟶ D`, its factoring
sub-2-category `2Cone^f F`, and the cone-factorization equations from Section 5 of Edward
Morehouse's *"$2$-Categories from a Gray Perspective"* (`arXiv:2203.08783v1`, CC BY 4.0) under
standard Lean axioms.

## Source correspondence

- `content/parts/cones.tex` (Section 5, lines 564–1094):
  bundled oplax cones, oplax cone morphisms (`\eqref{cone morphism}`), arrow-component square
  (lines 650–733), cone morphism transformations and `2Cone F` (lines 807–925), factoring
  sub-2-category `2Cone^f F` (lines 926–929), and 2-cone / projected component factorizations
  (`\eqref{2-cone factorization}`, lines 930–1094).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_08783

open CategoryTheory
open scoped CategoryTheory.Sesquicategory CategoryTheory.TwoCategory CategoryTheory.BoxCategory

universe u

/-! ## 2-Category of Oplax Cones `2Cone F` and Factoring Sub-2-Category `2Cone^f F` -/

section OplaxConeTwoCategory

variable {C D : TwoCat.{u}}

/-- An object of the $2$-category `2Cone F` of oplax cones over `F : C ⟶ D`: a vertex `pt : D`
paired with an oplax cone `cone : OplaxTwoCone F pt` (`cones.tex`, lines 564–566). -/
structure BundledOplaxCone (F : C ⟶ D) : Type u where
  /-- The vertex $0$-cell `A : D`. -/
  pt : D
  /-- The oplax cone `α : constTwoFunctor C pt ⟶ F`. -/
  cone : OplaxTwoCone F pt

/-- A morphism between oplax cones `α` and `β` over `F` (`\eqref{cone morphism}`, `cones.tex`,
lines 564–642): a vertex $1$-cell `hom : α.pt ⟶ β.pt` together with a modification
`cell : α.cone ⟶ constOplaxTwoTrans C hom ≫ β.cone`. -/
structure OplaxConeMorphism {F : C ⟶ D} (α β : BundledOplaxCone F) : Type u where
  /-- The vertex $1$-cell `f : α.pt ⟶ β.pt` in `D`. -/
  hom : α.pt ⟶ β.pt
  /-- The factoring modification `φ : α ⟶ Δ f ≫ β`. -/
  cell : α.cone ⟶ constOplaxTwoTrans C hom ≫ β.cone

theorem OplaxConeMorphism.ext {F : C ⟶ D} {α β : BundledOplaxCone F}
    {m₁ m₂ : OplaxConeMorphism α β} (h_hom : m₁.hom = m₂.hom)
    (h_cell : ∀ X : C,
      (m₁.cell.app X :
          (α.cone.app X : α.pt ⟶ F.obj X) ⟶ m₁.hom ≫ (β.cone.app X : β.pt ⟶ F.obj X)) =
        (m₂.cell.app X :
          (α.cone.app X : α.pt ⟶ F.obj X) ⟶ m₂.hom ≫ (β.cone.app X : β.pt ⟶ F.obj X)) ≫
          eqToHom (congrArg
            (fun f : α.pt ⟶ β.pt => f ≫ (β.cone.app X : β.pt ⟶ F.obj X)) h_hom.symm)) :
    m₁ = m₂ := by
  cases m₁ with | mk f₁ φ₁ => cases m₂ with | mk f₂ φ₂ =>
  dsimp at h_hom h_cell; subst h_hom; congr 1
  apply TwoModification.hom_ext; intro X
  have heq : ((φ₂.app X : (α.cone.app X : α.pt ⟶ F.obj X) ⟶
        f₁ ≫ (β.cone.app X : β.pt ⟶ F.obj X)) ≫
      eqToHom (rfl : f₁ ≫ (β.cone.app X : β.pt ⟶ F.obj X) = _)) = φ₂.app X := by
    change φ₂.app X ≫ eqToHom rfl = φ₂.app X; rw [eqToHom_refl, Category.comp_id]
  exact (h_cell X).trans heq

private lemma const_vcomp_cone_nat {F : C ⟶ D} {A B : D} (f : A ⟶ B)
    (β : OplaxTwoCone F B) {X Y : C} (p : X ⟶ Y) :
    (constOplaxTwoTrans C f ≫ β).nat p =
      eqToHom (by
        change 𝟙 A ≫ f ≫ (β.app Y : B ⟶ F.obj Y) = f ≫ 𝟙 B ≫ (β.app Y : B ⟶ F.obj Y)
        simp) ≫
        (f ◁₂ β.nat p) ≫
        eqToHom (Category.assoc f (β.app X : B ⟶ F.obj X) (F.map p)).symm := by
  have hv := OplaxTwoTrans.vcomp_nat (constOplaxTwoTrans C f) β p
  change (constOplaxTwoTrans C f ≫ β).nat p =
    eqToHom (Category.assoc (𝟙 A) f (β.app Y : B ⟶ F.obj Y)).symm ≫
      (eqToHom ((Category.id_comp f).trans (Category.comp_id f).symm) ▷₂
        (β.app Y : B ⟶ F.obj Y)) ≫
      eqToHom (Category.assoc f (𝟙 B) (β.app Y : B ⟶ F.obj Y)) ≫
      (f ◁₂ β.nat p) ≫
      eqToHom (Category.assoc f (β.app X : B ⟶ F.obj X) (F.map p)).symm at hv
  rw [hv, Sesquicategory.whiskerRight_eqToHom]; simp only [eqToHom_trans_assoc]; rfl

private lemma heq_eqToHom_left {P : Type*} [Category P] {a b c : P}
    (h : a = b) (u : b ⟶ c) : HEq (eqToHom h ≫ u) u := by cases h; simp

private lemma heq_eqToHom_right {P : Type*} [Category P] {a b c : P}
    (u : a ⟶ b) (h : b = c) : HEq (u ≫ eqToHom h) u := by cases h; simp

/-- Arrow-component square for an oplax cone morphism `m : OplaxConeMorphism α β` at any arrow
`p : X ⟶ Y` in `C` (`cones.tex`, lines 650–733), derived directly by precomposing `m.cell` with
`globalHom p` via `OplaxGrayCategory.interchange_natural_right` in `TwoCat`. -/
theorem oplaxConeMorphism_arrow_square {F : C ⟶ D} {α β : BundledOplaxCone F}
    (m : OplaxConeMorphism α β) {X Y : C} (p : X ⟶ Y) :
    (m.cell.app Y : (α.cone.app Y : α.pt ⟶ F.obj Y) ⟶ m.hom ≫ (β.cone.app Y : β.pt ⟶ F.obj Y)) ≫
        (m.hom ◁₂ oplaxConeNat β.cone p) ≫
        eqToHom (Category.assoc m.hom (β.cone.app X : β.pt ⟶ F.obj X) (F.map p)).symm =
      oplaxConeNat α.cone p ≫
        ((m.cell.app X : (α.cone.app X : α.pt ⟶ F.obj X) ⟶
          m.hom ≫ (β.cone.app X : β.pt ⟶ F.obj X)) ▷₂ F.map p) := by
  have hnat := (oplaxCone_mod_naturality m.cell p).2
  have hcomp :
      oplaxConeNat (constOplaxTwoTrans C m.hom ≫ β.cone) p =
        (m.hom ◁₂ oplaxConeNat β.cone p) ≫
          eqToHom (Category.assoc m.hom (β.cone.app X : β.pt ⟶ F.obj X) (F.map p)).symm := by
    have hL :
        HEq (oplaxConeNat (constOplaxTwoTrans C m.hom ≫ β.cone) p)
          (m.hom ◁₂ β.cone.nat p) := by
      rw [oplaxConeNat_def, const_vcomp_cone_nat]
      exact (heq_eqToHom_left _ _).trans ((heq_eqToHom_left _ _).trans (heq_eqToHom_right _ _))
    have hR :
        HEq ((m.hom ◁₂ oplaxConeNat β.cone p) ≫
            eqToHom (Category.assoc m.hom (β.cone.app X : β.pt ⟶ F.obj X) (F.map p)).symm)
          (m.hom ◁₂ β.cone.nat p) := by
      rw [oplaxConeNat_def, Sesquicategory.whiskerLeft_comp, Sesquicategory.whiskerLeft_eqToHom]
      exact (heq_eqToHom_right _ _).trans (heq_eqToHom_left _ _)
    exact eq_of_heq (hL.trans hR.symm)
  let mY : (α.cone.app Y : α.pt ⟶ F.obj Y) ⟶ m.hom ≫ (β.cone.app Y : β.pt ⟶ F.obj Y) :=
    m.cell.app Y
  have hL :
      mY ≫ (m.hom ◁₂ oplaxConeNat β.cone p) ≫
          eqToHom (Category.assoc m.hom (β.cone.app X : β.pt ⟶ F.obj X) (F.map p)).symm =
        mY ≫ oplaxConeNat (constOplaxTwoTrans C m.hom ≫ β.cone) p := by
    change m.cell.app Y ≫ _ = m.cell.app Y ≫ _; exact congrArg (m.cell.app Y ≫ ·) hcomp.symm
  exact hL.trans hnat

/-- A $2$-cell (cone morphism transformation) between parallel oplax cone morphisms `m` and `m'`
(`cones.tex`, lines 867–920): a $2$-cell `cell : m.hom ⟶ m'.hom` in `D` satisfying
`m'.cell = m.cell ≫ (constTwoModification C cell ·₃ 𝟙 β.cone)`. -/
@[ext]
structure OplaxConeCell {F : C ⟶ D} {α β : BundledOplaxCone F}
    (m m' : OplaxConeMorphism α β) : Type u where
  /-- The underlying vertex $2$-cell `μ : m.hom ⟶ m'.hom` in `D`. -/
  cell : m.hom ⟶ m'.hom
  /-- The factorization law `φ' = φ ≫ (Δ μ ·₃ 𝟙 β)`. -/
  fac : m'.cell = m.cell ≫ (constTwoModification C cell ·₃ 𝟙 β.cone)

lemma cone_hComp₃_id_right_app {F : C ⟶ D} {A B : D} {f f' : A ⟶ B}
    (μ : f ⟶ f') (β : OplaxTwoCone F B) (X : C) :
    ((constTwoModification C μ ·₃ 𝟙 β).app X :
      f ≫ (β.app X : B ⟶ F.obj X) ⟶ f' ≫ (β.app X : B ⟶ F.obj X)) =
      μ ▷₂ (β.app X : B ⟶ F.obj X) := by
  let bX : B ⟶ F.obj X := β.app X
  change μ ·₂ 𝟙 bX = μ ▷₂ bX; exact TwoCategory.hComp₂_id μ bX

lemma cone_id_hComp₃_app {F : C ⟶ D} {A B : D} (f : A ⟶ B)
    {β₁ β₂ : OplaxTwoCone F B} (Γ : β₁ ⟶ β₂) (X : C) :
    ((𝟙 (constOplaxTwoTrans C f) ·₃ Γ).app X :
      f ≫ (β₁.app X : B ⟶ F.obj X) ⟶ f ≫ (β₂.app X : B ⟶ F.obj X)) =
      f ◁₂ (Γ.app X : (β₁.app X : B ⟶ F.obj X) ⟶ (β₂.app X : B ⟶ F.obj X)) := by
  let gX : (β₁.app X : B ⟶ F.obj X) ⟶ (β₂.app X : B ⟶ F.obj X) := Γ.app X
  change 𝟙 f ·₂ gX = f ◁₂ gX; exact TwoCategory.id_hComp₂ f gX

/-- Identity $1$-cell on a bundled oplax cone (`cones.tex`, lines 810, 843–865). -/
@[expose] noncomputable def OplaxConeMorphism.id {F : C ⟶ D} (α : BundledOplaxCone F) :
    OplaxConeMorphism α α where
  hom := 𝟙 α.pt
  cell := eqToHom (by rw [constOplaxTwoTrans_id, Category.id_comp])

lemma cone_comp_eq {F : C ⟶ D} {α β γ : BundledOplaxCone F}
    (m : OplaxConeMorphism α β) (n : OplaxConeMorphism β γ) :
    constOplaxTwoTrans C m.hom ≫ constOplaxTwoTrans C n.hom ≫ γ.cone =
      constOplaxTwoTrans C (m.hom ≫ n.hom) ≫ γ.cone := by
  rw [constOplaxTwoTrans_comp, Category.assoc]

/-- Composition of consecutive oplax cone morphisms (`cones.tex`, lines 807–840):
`(f, φ) ≫ (g, ψ) = (f ≫ g, φ ≫ (𝟙 (Δ f) ·₃ ψ))` (modulo strict functoriality of `Δ`). -/
@[expose] noncomputable def OplaxConeMorphism.comp {F : C ⟶ D} {α β γ : BundledOplaxCone F}
    (m : OplaxConeMorphism α β) (n : OplaxConeMorphism β γ) : OplaxConeMorphism α γ where
  hom := m.hom ≫ n.hom
  cell := m.cell ≫ (𝟙 (constOplaxTwoTrans C m.hom) ·₃ n.cell) ≫ eqToHom (cone_comp_eq m n)

@[simp]
theorem OplaxConeMorphism.id_hom {F : C ⟶ D} (α : BundledOplaxCone F) :
    (OplaxConeMorphism.id α).hom = 𝟙 α.pt := rfl

@[simp]
theorem OplaxConeMorphism.comp_hom {F : C ⟶ D} {α β γ : BundledOplaxCone F}
    (m : OplaxConeMorphism α β) (n : OplaxConeMorphism β γ) :
    (OplaxConeMorphism.comp m n).hom = m.hom ≫ n.hom := rfl

private lemma cone_comp_cell_app {F : C ⟶ D} {α β γ : BundledOplaxCone F}
    (m : OplaxConeMorphism α β) (n : OplaxConeMorphism β γ) (X : C) :
    ((OplaxConeMorphism.comp m n).cell.app X :
        (α.cone.app X : α.pt ⟶ F.obj X) ⟶ (m.hom ≫ n.hom) ≫ (γ.cone.app X : γ.pt ⟶ F.obj X)) =
      (m.cell.app X : (α.cone.app X : α.pt ⟶ F.obj X) ⟶
          m.hom ≫ (β.cone.app X : β.pt ⟶ F.obj X)) ≫
        (m.hom ◁₂ (n.cell.app X : (β.cone.app X : β.pt ⟶ F.obj X) ⟶
          n.hom ≫ (γ.cone.app X : γ.pt ⟶ F.obj X))) ≫
        eqToHom (Category.assoc m.hom n.hom (γ.cone.app X : γ.pt ⟶ F.obj X)).symm := by
  have hcomp : (OplaxConeMorphism.comp m n).cell =
      m.cell ≫ (𝟙 (constOplaxTwoTrans C m.hom) ·₃ n.cell) ≫ eqToHom (cone_comp_eq m n) := rfl
  have h := congrArg (fun Γ => Γ.app X) hcomp
  rw [oplax_mod_comp_app, oplax_mod_comp_app, cone_id_hComp₃_app, oplax_mod_eqToHom_app] at h
  exact h

private lemma cone_eqToHom_right_heq {P : Type*} [Category P] {a b b' : P}
    (f : a ⟶ b) (h : b = b' := by simp +zetaDelta [oplax_trans_comp_app, constOplaxTwoTrans_app]) :
    HEq (f ≫ eqToHom h) f := by cases h; simp

private lemma cone_eqToHom_conj_heq {P : Type*} [Category P] {a' a b b' : P}
    (f : a ⟶ b) (ha : a' = a := by simp +zetaDelta [oplax_trans_comp_app, constOplaxTwoTrans_app])
    (hb : b = b' := by simp +zetaDelta [oplax_trans_comp_app, constOplaxTwoTrans_app]) :
    HEq (eqToHom ha ≫ f ≫ eqToHom hb) f := by cases ha; cases hb; simp

private lemma cone_eqToHom_id_heq {P : Type*} [Category P] {a b : P}
    (h : a = b) : HEq (eqToHom h) (𝟙 a) := by cases h; rfl

private lemma cone_comp_heq {P : Type*} [Category P]
    {a₁ b₁ c₁ a₂ b₂ c₂ : P} {f₁ : a₁ ⟶ b₁} {g₁ : b₁ ⟶ c₁} {f₂ : a₂ ⟶ b₂} {g₂ : b₂ ⟶ c₂}
    (hf : HEq f₁ f₂) (hg : HEq g₁ g₂)
    (ha : a₁ = a₂ := by simp +zetaDelta [oplax_trans_comp_app, constOplaxTwoTrans_app])
    (hb : b₁ = b₂ := by simp +zetaDelta [oplax_trans_comp_app, constOplaxTwoTrans_app])
    (hc : c₁ = c₂ := by simp +zetaDelta [oplax_trans_comp_app, constOplaxTwoTrans_app]) :
    HEq (f₁ ≫ g₁) (f₂ ≫ g₂) := by cases ha; cases hb; cases hc; cases hf; cases hg; rfl

private lemma cone_whiskerLeft_heq {P : Type*} [Sesquicategory P]
    {a b d : P} {f₁ f₂ : a ⟶ b} {g₁ g₂ g₁' g₂' : b ⟶ d}
    {β₁ : g₁ ⟶ g₂} {β₂ : g₁' ⟶ g₂'} (hf : f₁ = f₂) (hβ : HEq β₁ β₂)
    (hg₁ : g₁ = g₁' := by simp +zetaDelta [oplax_trans_comp_app, constOplaxTwoTrans_app])
    (hg₂ : g₂ = g₂' := by simp +zetaDelta [oplax_trans_comp_app, constOplaxTwoTrans_app]) :
    HEq (f₁ ◁₂ β₁) (f₂ ◁₂ β₂) := by cases hf; cases hg₁; cases hg₂; cases hβ; rfl

private lemma cone_id_cell_heq {F : C ⟶ D} (α : BundledOplaxCone F) (X : C) :
    HEq ((OplaxConeMorphism.id α).cell.app X :
        (α.cone.app X : α.pt ⟶ F.obj X) ⟶ 𝟙 α.pt ≫ (α.cone.app X : α.pt ⟶ F.obj X))
      (𝟙 (α.cone.app X : α.pt ⟶ F.obj X)) := by
  dsimp only [OplaxConeMorphism.id]; rw [oplax_mod_eqToHom_app]; exact cone_eqToHom_id_heq _

private lemma cone_comp_cell_heq {F : C ⟶ D} {u v w : BundledOplaxCone F}
    (p : OplaxConeMorphism u v) (q : OplaxConeMorphism v w) (X : C) :
    HEq ((OplaxConeMorphism.comp p q).cell.app X :
        (u.cone.app X : u.pt ⟶ F.obj X) ⟶
          (p.hom ≫ q.hom) ≫ (w.cone.app X : w.pt ⟶ F.obj X))
      ((p.cell.app X : (u.cone.app X : u.pt ⟶ F.obj X) ⟶
          p.hom ≫ (v.cone.app X : v.pt ⟶ F.obj X)) ≫
        (p.hom ◁₂ (q.cell.app X : (v.cone.app X : v.pt ⟶ F.obj X) ⟶
          q.hom ≫ (w.cone.app X : w.pt ⟶ F.obj X)))) := by
  rw [cone_comp_cell_app]
  let wX : w.pt ⟶ F.obj X := w.cone.app X
  let qX : (v.cone.app X : v.pt ⟶ F.obj X) ⟶ q.hom ≫ wX := q.cell.app X
  exact cone_comp_heq HEq.rfl (cone_eqToHom_right_heq (p.hom ◁₂ qX))

/-- Category structure on `BundledOplaxCone F` (`cones.tex`, lines 807–867). -/
@[instance_reducible]
noncomputable instance instCategoryBundledOplaxCone (F : C ⟶ D) :
    Category.{u} (BundledOplaxCone F) where
  Hom α β := OplaxConeMorphism α β
  id α := OplaxConeMorphism.id α
  comp m n := OplaxConeMorphism.comp m n
  id_comp {α β} m := by
    refine OplaxConeMorphism.ext (Category.id_comp m.hom) (fun X => eq_of_heq ?_)
    let aX : α.pt ⟶ F.obj X := α.cone.app X
    let bX : β.pt ⟶ F.obj X := β.cone.app X
    let mX : aX ⟶ m.hom ≫ bX := m.cell.app X
    have hwl : HEq ((OplaxConeMorphism.id α).hom ◁₂ mX) mX := by
      refine (cone_whiskerLeft_heq (show (OplaxConeMorphism.id α).hom = 𝟙 α.pt from rfl)
        HEq.rfl).trans ?_
      rw [Sesquicategory.id_whiskerLeft]
      exact cone_eqToHom_conj_heq mX
    have hL : HEq ((OplaxConeMorphism.comp (OplaxConeMorphism.id α) m).cell.app X :
        aX ⟶ (𝟙 α.pt ≫ m.hom) ≫ bX) (𝟙 aX ≫ mX) :=
      (cone_comp_cell_heq (OplaxConeMorphism.id α) m X).trans
        (cone_comp_heq (cone_id_cell_heq α X) hwl)
    rw [Category.id_comp mX] at hL
    exact hL.trans (cone_eqToHom_right_heq mX
      (congrArg (· ≫ bX) (Category.id_comp m.hom).symm)).symm
  comp_id {α β} m := by
    refine OplaxConeMorphism.ext (Category.comp_id m.hom) (fun X => eq_of_heq ?_)
    let aX : α.pt ⟶ F.obj X := α.cone.app X
    let bX : β.pt ⟶ F.obj X := β.cone.app X
    let mX : aX ⟶ m.hom ≫ bX := m.cell.app X
    have hwl : HEq (m.hom ◁₂ ((OplaxConeMorphism.id β).cell.app X : bX ⟶ 𝟙 β.pt ≫ bX))
        (𝟙 (m.hom ≫ bX)) := by
      refine (cone_whiskerLeft_heq rfl (cone_id_cell_heq β X)).trans ?_
      rw [Sesquicategory.whiskerLeft_id]
    have hL : HEq ((OplaxConeMorphism.comp m (OplaxConeMorphism.id β)).cell.app X :
        aX ⟶ (m.hom ≫ 𝟙 β.pt) ≫ bX) (mX ≫ 𝟙 (m.hom ≫ bX)) :=
      (cone_comp_cell_heq m (OplaxConeMorphism.id β) X).trans (cone_comp_heq HEq.rfl hwl)
    rw [Category.comp_id mX] at hL
    exact hL.trans (cone_eqToHom_right_heq mX
      (congrArg (· ≫ bX) (Category.comp_id m.hom).symm)).symm
  assoc {α β γ δ} m n k := by
    refine OplaxConeMorphism.ext (Category.assoc m.hom n.hom k.hom) (fun X => eq_of_heq ?_)
    let aX : α.pt ⟶ F.obj X := α.cone.app X
    let bX : β.pt ⟶ F.obj X := β.cone.app X
    let gX : γ.pt ⟶ F.obj X := γ.cone.app X
    let dX : δ.pt ⟶ F.obj X := δ.cone.app X
    let mX : aX ⟶ m.hom ≫ bX := m.cell.app X
    let nX : bX ⟶ n.hom ≫ gX := n.cell.app X
    let kX : gX ⟶ k.hom ≫ dX := k.cell.app X
    have hL1 : HEq ((OplaxConeMorphism.comp (OplaxConeMorphism.comp m n) k).cell.app X :
        aX ⟶ ((m.hom ≫ n.hom) ≫ k.hom) ≫ dX)
        ((mX ≫ (m.hom ◁₂ nX)) ≫ (m.hom ◁₂ (n.hom ◁₂ kX))) := by
      refine (cone_comp_cell_heq (OplaxConeMorphism.comp m n) k X).trans ?_
      have hw : HEq ((OplaxConeMorphism.comp m n).hom ◁₂ kX) (m.hom ◁₂ (n.hom ◁₂ kX)) := by
        refine (cone_whiskerLeft_heq
          (show (OplaxConeMorphism.comp m n).hom = m.hom ≫ n.hom from rfl) HEq.rfl).trans ?_
        rw [Sesquicategory.comp_whiskerLeft]
        exact cone_eqToHom_conj_heq (m.hom ◁₂ (n.hom ◁₂ kX))
      exact cone_comp_heq (cone_comp_cell_heq m n X) hw
    have hR1 : HEq ((OplaxConeMorphism.comp m (OplaxConeMorphism.comp n k)).cell.app X :
        aX ⟶ (m.hom ≫ n.hom ≫ k.hom) ≫ dX)
        (mX ≫ ((m.hom ◁₂ nX) ≫ (m.hom ◁₂ (n.hom ◁₂ kX)))) := by
      refine (cone_comp_cell_heq m (OplaxConeMorphism.comp n k) X).trans ?_
      have hnk : HEq ((OplaxConeMorphism.comp n k).cell.app X : bX ⟶ (n.hom ≫ k.hom) ≫ dX)
          (nX ≫ (n.hom ◁₂ kX)) := cone_comp_cell_heq n k X
      have hw : HEq (m.hom ◁₂ ((OplaxConeMorphism.comp n k).cell.app X : bX ⟶ (n.hom ≫ k.hom) ≫ dX))
          ((m.hom ◁₂ nX) ≫ (m.hom ◁₂ (n.hom ◁₂ kX))) :=
        (cone_whiskerLeft_heq rfl hnk).trans
          (heq_of_eq (Sesquicategory.whiskerLeft_comp m.hom nX (n.hom ◁₂ kX)))
      exact cone_comp_heq HEq.rfl hw
    have hLR : HEq ((mX ≫ (m.hom ◁₂ nX)) ≫ (m.hom ◁₂ (n.hom ◁₂ kX)))
        (mX ≫ ((m.hom ◁₂ nX) ≫ (m.hom ◁₂ (n.hom ◁₂ kX)))) := by
      rw [Category.assoc]
    have hr := cone_eqToHom_right_heq
      ((OplaxConeMorphism.comp m (OplaxConeMorphism.comp n k)).cell.app X :
        aX ⟶ (m.hom ≫ n.hom ≫ k.hom) ≫ dX)
      (congrArg (· ≫ dX) (Category.assoc m.hom n.hom k.hom).symm)
    exact hL1.trans (hLR.trans (hR1.symm.trans hr.symm))

/-- Vertical hom-category structure on parallel oplax cone morphisms (`cones.tex`, lines
867–922). -/
@[instance_reducible]
instance instHomCategoryBundledOplaxCone (F : C ⟶ D) (α β : BundledOplaxCone F) :
    Category.{u} (α ⟶ β) where
  Hom m m' := OplaxConeCell m m'
  id m := ⟨𝟙 m.hom, by
    apply TwoModification.hom_ext
    intro X
    rw [oplax_mod_comp_app, cone_hComp₃_id_right_app]
    let cX : (α.cone.app X : α.pt ⟶ F.obj X) ⟶ m.hom ≫ (β.cone.app X : β.pt ⟶ F.obj X) :=
      m.cell.app X
    change cX = cX ≫ (𝟙 m.hom ▷₂ (β.cone.app X : β.pt ⟶ F.obj X))
    rw [Sesquicategory.id_whiskerRight, Category.comp_id]⟩
  comp {m₁ m₂ m₃} μ ν := ⟨μ.cell ≫ ν.cell, by
    apply TwoModification.hom_ext
    intro X
    have h1 := congrArg (fun Γ => Γ.app X) μ.fac
    have h2 := congrArg (fun Γ => Γ.app X) ν.fac
    rw [oplax_mod_comp_app, cone_hComp₃_id_right_app] at h1 h2 ⊢
    rw [h2, h1]
    let cX : (α.cone.app X : α.pt ⟶ F.obj X) ⟶ m₁.hom ≫ (β.cone.app X : β.pt ⟶ F.obj X) :=
      m₁.cell.app X
    exact (Category.assoc _ _ _).trans
      (congrArg (cX ≫ ·)
        (Sesquicategory.comp_whiskerRight μ.cell ν.cell (β.cone.app X : β.pt ⟶ F.obj X)).symm)⟩
  id_comp _ := OplaxConeCell.ext (Category.id_comp _)
  comp_id _ := OplaxConeCell.ext (Category.comp_id _)
  assoc _ _ _ := OplaxConeCell.ext (Category.assoc _ _ _)

@[ext]
theorem oplaxConeCell_ext {F : C ⟶ D} {α β : BundledOplaxCone F} {m m' : α ⟶ β}
    {μ ν : m ⟶ m'} (h : μ.cell = ν.cell) : μ = ν :=
  OplaxConeCell.ext h

@[simp]
theorem oplaxConeCell_id_cell {F : C ⟶ D} {α β : BundledOplaxCone F} (m : α ⟶ β) :
    (𝟙 m : m ⟶ m).cell = 𝟙 m.hom := by rfl

@[simp]
theorem oplaxConeCell_comp_cell {F : C ⟶ D} {α β : BundledOplaxCone F}
    {m₁ m₂ m₃ : α ⟶ β} (μ : m₁ ⟶ m₂) (ν : m₂ ⟶ m₃) :
    (μ ≫ ν).cell = μ.cell ≫ ν.cell := by rfl

private lemma oplaxConeCell_eqToHom_cell {F : C ⟶ D} {α β : BundledOplaxCone F}
    {m₁ m₂ : α ⟶ β} (h : m₁ = m₂) :
    (eqToHom h : m₁ ⟶ m₂).cell = eqToHom (congrArg OplaxConeMorphism.hom h) := by
  cases h; rfl

/-- Left whiskering of an oplax cone $2$-cell by a cone morphism. -/
@[expose] def oplaxConeWhiskerLeft {F : C ⟶ D} {α β γ : BundledOplaxCone F}
    (m : α ⟶ β) {n n' : β ⟶ γ} (ν : n ⟶ n') : m ≫ n ⟶ m ≫ n' where
  cell := m.hom ◁₂ ν.cell
  fac := by
    apply TwoModification.hom_ext
    intro X
    have hν := congrArg (fun Γ => Γ.app X) ν.fac
    rw [oplax_mod_comp_app, cone_hComp₃_id_right_app] at hν
    change ((OplaxConeMorphism.comp m n').cell.app X :
        (α.cone.app X : α.pt ⟶ F.obj X) ⟶ (m.hom ≫ n'.hom) ≫ (γ.cone.app X : γ.pt ⟶ F.obj X)) =
      ((OplaxConeMorphism.comp m n).cell.app X :
          (α.cone.app X : α.pt ⟶ F.obj X) ⟶ (m.hom ≫ n.hom) ≫ (γ.cone.app X : γ.pt ⟶ F.obj X)) ≫
        ((constTwoModification C (m.hom ◁₂ ν.cell) ·₃ 𝟙 γ.cone).app X :
          (m.hom ≫ n.hom) ≫ (γ.cone.app X : γ.pt ⟶ F.obj X) ⟶
            (m.hom ≫ n'.hom) ≫ (γ.cone.app X : γ.pt ⟶ F.obj X))
    rw [cone_comp_cell_app, cone_comp_cell_app, cone_hComp₃_id_right_app]
    let mX : (α.cone.app X : α.pt ⟶ F.obj X) ⟶ m.hom ≫ (β.cone.app X : β.pt ⟶ F.obj X) :=
      m.cell.app X
    let nX : (β.cone.app X : β.pt ⟶ F.obj X) ⟶ n.hom ≫ (γ.cone.app X : γ.pt ⟶ F.obj X) :=
      n.cell.app X
    let n'X : (β.cone.app X : β.pt ⟶ F.obj X) ⟶ n'.hom ≫ (γ.cone.app X : γ.pt ⟶ F.obj X) :=
      n'.cell.app X
    let gX : γ.pt ⟶ F.obj X := γ.cone.app X
    have hν' : n'X = nX ≫ (ν.cell ▷₂ gX) := hν
    change mX ≫ (m.hom ◁₂ n'X) ≫ eqToHom (Category.assoc m.hom n'.hom gX).symm =
      (mX ≫ (m.hom ◁₂ nX) ≫ eqToHom (Category.assoc m.hom n.hom gX).symm) ≫
        ((m.hom ◁₂ ν.cell) ▷₂ gX)
    rw [hν', Sesquicategory.whiskerLeft_comp, Sesquicategory.whisker_assoc]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- Right whiskering of an oplax cone $2$-cell by a cone morphism. -/
@[expose] def oplaxConeWhiskerRight {F : C ⟶ D} {α β γ : BundledOplaxCone F}
    {m m' : α ⟶ β} (μ : m ⟶ m') (n : β ⟶ γ) : m ≫ n ⟶ m' ≫ n where
  cell := μ.cell ▷₂ n.hom
  fac := by
    apply TwoModification.hom_ext
    intro X
    have hμ := congrArg (fun Γ => Γ.app X) μ.fac
    rw [oplax_mod_comp_app, cone_hComp₃_id_right_app] at hμ
    change ((OplaxConeMorphism.comp m' n).cell.app X :
        (α.cone.app X : α.pt ⟶ F.obj X) ⟶ (m'.hom ≫ n.hom) ≫ (γ.cone.app X : γ.pt ⟶ F.obj X)) =
      ((OplaxConeMorphism.comp m n).cell.app X :
          (α.cone.app X : α.pt ⟶ F.obj X) ⟶ (m.hom ≫ n.hom) ≫ (γ.cone.app X : γ.pt ⟶ F.obj X)) ≫
        ((constTwoModification C (μ.cell ▷₂ n.hom) ·₃ 𝟙 γ.cone).app X :
          (m.hom ≫ n.hom) ≫ (γ.cone.app X : γ.pt ⟶ F.obj X) ⟶
            (m'.hom ≫ n.hom) ≫ (γ.cone.app X : γ.pt ⟶ F.obj X))
    rw [cone_comp_cell_app, cone_comp_cell_app, cone_hComp₃_id_right_app]
    let mX : (α.cone.app X : α.pt ⟶ F.obj X) ⟶ m.hom ≫ (β.cone.app X : β.pt ⟶ F.obj X) :=
      m.cell.app X
    let m'X : (α.cone.app X : α.pt ⟶ F.obj X) ⟶ m'.hom ≫ (β.cone.app X : β.pt ⟶ F.obj X) :=
      m'.cell.app X
    let nX : (β.cone.app X : β.pt ⟶ F.obj X) ⟶ n.hom ≫ (γ.cone.app X : γ.pt ⟶ F.obj X) :=
      n.cell.app X
    have hμ' : m'X = mX ≫ (μ.cell ▷₂ (β.cone.app X : β.pt ⟶ F.obj X)) := hμ
    change m'X ≫ (m'.hom ◁₂ nX) ≫
        eqToHom (Category.assoc m'.hom n.hom (γ.cone.app X : γ.pt ⟶ F.obj X)).symm =
      (mX ≫ (m.hom ◁₂ nX) ≫
          eqToHom (Category.assoc m.hom n.hom (γ.cone.app X : γ.pt ⟶ F.obj X)).symm) ≫
        ((μ.cell ▷₂ n.hom) ▷₂ (γ.cone.app X : γ.pt ⟶ F.obj X))
    have hmain :
        (μ.cell ▷₂ (β.cone.app X : β.pt ⟶ F.obj X)) ≫ (m'.hom ◁₂ nX) ≫
            eqToHom (Category.assoc m'.hom n.hom (γ.cone.app X : γ.pt ⟶ F.obj X)).symm =
          ((m.hom ◁₂ nX) ≫
              eqToHom (Category.assoc m.hom n.hom (γ.cone.app X : γ.pt ⟶ F.obj X)).symm) ≫
            ((μ.cell ▷₂ n.hom) ▷₂ (γ.cone.app X : γ.pt ⟶ F.obj X)) := by
      have hexch := TwoCategory.whisker_exchange μ.cell nX
      rw [reassoc_of% hexch, Sesquicategory.whiskerRight_comp]
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    rw [hμ', Category.assoc mX, hmain, ← Category.assoc mX, ← Category.assoc mX]

/-- The genuine $2$-category `2Cone F` of oplax cones over `F : C ⟶ D`, oplax cone morphisms, and
cone morphism transformations (`cones.tex`, lines 921–925). -/
noncomputable instance instTwoCategoryBundledOplaxCone (F : C ⟶ D) :
    TwoCategory.{u, u} (BundledOplaxCone F) where
  toCategory := instCategoryBundledOplaxCone F
  homCategory := instHomCategoryBundledOplaxCone F
  whiskerLeft := @fun _ _ _ m _ _ ν => oplaxConeWhiskerLeft m ν
  whiskerRight := @fun _ _ _ _ _ μ n => oplaxConeWhiskerRight μ n
  whiskerLeft_id := @fun _ _ _ m n =>
    oplaxConeCell_ext (Sesquicategory.whiskerLeft_id m.hom n.hom)
  whiskerLeft_comp := @fun _ _ _ m _ _ _ ν₁ ν₂ =>
    oplaxConeCell_ext (Sesquicategory.whiskerLeft_comp m.hom ν₁.cell ν₂.cell)
  id_whiskerRight := @fun _ _ _ m n =>
    oplaxConeCell_ext (Sesquicategory.id_whiskerRight m.hom n.hom)
  comp_whiskerRight := @fun _ _ _ _ _ _ μ₁ μ₂ n =>
    oplaxConeCell_ext (Sesquicategory.comp_whiskerRight μ₁.cell μ₂.cell n.hom)
  id_whiskerLeft := @fun _ _ _ _ μ => oplaxConeCell_ext (by
    rw [oplaxConeCell_comp_cell, oplaxConeCell_comp_cell,
      oplaxConeCell_eqToHom_cell, oplaxConeCell_eqToHom_cell]
    exact Sesquicategory.id_whiskerLeft μ.cell)
  whiskerRight_id := @fun _ _ _ _ μ => oplaxConeCell_ext (by
    rw [oplaxConeCell_comp_cell, oplaxConeCell_comp_cell,
      oplaxConeCell_eqToHom_cell, oplaxConeCell_eqToHom_cell]
    exact Sesquicategory.whiskerRight_id μ.cell)
  comp_whiskerLeft := @fun _ _ _ _ m n _ _ κ => oplaxConeCell_ext (by
    rw [oplaxConeCell_comp_cell, oplaxConeCell_comp_cell,
      oplaxConeCell_eqToHom_cell, oplaxConeCell_eqToHom_cell]
    exact Sesquicategory.comp_whiskerLeft m.hom n.hom κ.cell)
  whiskerRight_comp := @fun _ _ _ _ _ _ μ n k => oplaxConeCell_ext (by
    rw [oplaxConeCell_comp_cell, oplaxConeCell_comp_cell,
      oplaxConeCell_eqToHom_cell, oplaxConeCell_eqToHom_cell]
    exact Sesquicategory.whiskerRight_comp μ.cell n.hom k.hom)
  whisker_assoc := @fun _ _ _ _ m _ _ ν k => oplaxConeCell_ext (by
    rw [oplaxConeCell_comp_cell, oplaxConeCell_comp_cell,
      oplaxConeCell_eqToHom_cell, oplaxConeCell_eqToHom_cell]
    exact Sesquicategory.whisker_assoc m.hom ν.cell k.hom)
  whisker_exchange := @fun _ _ _ _ _ _ _ μ ν =>
    oplaxConeCell_ext (TwoCategory.whisker_exchange μ.cell ν.cell)

/-- A cone morphism `m : OplaxConeMorphism α β` is **factoring** if its modification `m.cell` is
invertible (`cones.tex`, lines 926–927). -/
def IsFactoringConeMorphism {F : C ⟶ D} {α β : BundledOplaxCone F}
    (m : OplaxConeMorphism α β) : Prop :=
  IsIso m.cell

@[simp]
theorem isFactoringConeMorphism_iff {F : C ⟶ D} {α β : BundledOplaxCone F}
    (m : OplaxConeMorphism α β) :
    IsFactoringConeMorphism m ↔ IsIso m.cell := by rfl

/-- Identity oplax cone morphisms are factoring. -/
theorem isFactoring_id {F : C ⟶ D} (α : BundledOplaxCone F) :
    IsFactoringConeMorphism (OplaxConeMorphism.id α) := by
  rw [isFactoringConeMorphism_iff]; unfold OplaxConeMorphism.id; infer_instance

private lemma isIso_id_hComp₃ {F G H : C ⟶ D} (α : F ⟶ G) {β₁ β₂ : G ⟶ H}
    (Γ : β₁ ⟶ β₂) [IsIso Γ] : IsIso (𝟙 α ·₃ Γ) := by
  refine ⟨⟨𝟙 α ·₃ inv Γ, ?_, ?_⟩⟩
  · apply TwoModification.hom_ext; intro X
    change (𝟙 (α.app X) ·₂ Γ.app X) ≫ (𝟙 (α.app X) ·₂ (inv Γ).app X) =
      𝟙 (α.app X ≫ β₁.app X)
    rw [TwoCategory.id_hComp₂, TwoCategory.id_hComp₂, ← Sesquicategory.whiskerLeft_comp,
      ← oplax_mod_comp_app, IsIso.hom_inv_id, oplax_mod_id_app, Sesquicategory.whiskerLeft_id]
  · apply TwoModification.hom_ext; intro X
    change (𝟙 (α.app X) ·₂ (inv Γ).app X) ≫ (𝟙 (α.app X) ·₂ Γ.app X) =
      𝟙 (α.app X ≫ β₂.app X)
    rw [TwoCategory.id_hComp₂, TwoCategory.id_hComp₂, ← Sesquicategory.whiskerLeft_comp,
      ← oplax_mod_comp_app, IsIso.inv_hom_id, oplax_mod_id_app, Sesquicategory.whiskerLeft_id]

/-- Composite of factoring oplax cone morphisms is factoring. -/
theorem isFactoring_comp {F : C ⟶ D} {α β γ : BundledOplaxCone F}
    {m : OplaxConeMorphism α β} {n : OplaxConeMorphism β γ}
    (hm : IsFactoringConeMorphism m) (hn : IsFactoringConeMorphism n) :
    IsFactoringConeMorphism (OplaxConeMorphism.comp m n) := by
  have : IsIso m.cell := hm; have : IsIso n.cell := hn
  have : IsIso (𝟙 (constOplaxTwoTrans C m.hom) ·₃ n.cell) := isIso_id_hComp₃ _ n.cell
  rw [isFactoringConeMorphism_iff]; unfold OplaxConeMorphism.comp; infer_instance

/-- Objects of the factoring sub-$2$-category `2Cone^f F` (`cones.tex`, lines 928–929). -/
structure FactoringBundledOplaxCone (F : C ⟶ D) : Type u where
  /-- Underlying bundled oplax cone. -/
  toCone : BundledOplaxCone F

/-- Factoring $1$-cells in `2Cone^f F`: oplax cone morphisms whose modification is invertible. -/
structure FactoringOplaxConeMorphism {F : C ⟶ D}
    (α β : FactoringBundledOplaxCone F) : Type u where
  /-- Underlying oplax cone morphism. -/
  toMorphism : OplaxConeMorphism α.toCone β.toCone
  /-- Invertibility witness for `toMorphism.cell`. -/
  isFactoring : IsFactoringConeMorphism toMorphism

@[ext]
theorem FactoringOplaxConeMorphism.ext {F : C ⟶ D} {α β : FactoringBundledOplaxCone F}
    {m₁ m₂ : FactoringOplaxConeMorphism α β} (h : m₁.toMorphism = m₂.toMorphism) : m₁ = m₂ := by
  cases m₁; cases m₂; simp only at h; subst h; rfl

/-- Category structure on `FactoringBundledOplaxCone F`. -/
@[instance_reducible]
noncomputable instance instCategoryFactoringBundledOplaxCone (F : C ⟶ D) :
    Category.{u} (FactoringBundledOplaxCone F) where
  Hom α β := FactoringOplaxConeMorphism α β
  id α := ⟨OplaxConeMorphism.id α.toCone, isFactoring_id α.toCone⟩
  comp m n := ⟨OplaxConeMorphism.comp m.toMorphism n.toMorphism,
    isFactoring_comp m.isFactoring n.isFactoring⟩
  id_comp m := FactoringOplaxConeMorphism.ext
    ((instCategoryBundledOplaxCone F).id_comp m.toMorphism)
  comp_id m := FactoringOplaxConeMorphism.ext
    ((instCategoryBundledOplaxCone F).comp_id m.toMorphism)
  assoc m n k := FactoringOplaxConeMorphism.ext
    ((instCategoryBundledOplaxCone F).assoc m.toMorphism n.toMorphism k.toMorphism)

/-- Vertical hom-category on factoring oplax cone morphisms (full on $2$-cells of `2Cone F`). -/
@[instance_reducible]
instance instHomCategoryFactoringBundledOplaxCone (F : C ⟶ D)
    (α β : FactoringBundledOplaxCone F) : Category.{u} (α ⟶ β) where
  Hom m m' := OplaxConeCell m.toMorphism m'.toMorphism
  id m := (instHomCategoryBundledOplaxCone F α.toCone β.toCone).id m.toMorphism
  comp μ ν := (instHomCategoryBundledOplaxCone F α.toCone β.toCone).comp μ ν

private lemma factoringCell_comp_cell {F : C ⟶ D} {α β : FactoringBundledOplaxCone F}
    {m₁ m₂ m₃ : α ⟶ β} (μ : m₁ ⟶ m₂) (ν : m₂ ⟶ m₃) : (μ ≫ ν).cell = μ.cell ≫ ν.cell := rfl

private lemma factoring_eqToHom_cell {F : C ⟶ D} {α β : FactoringBundledOplaxCone F}
    {m₁ m₂ : α ⟶ β} (h : m₁ = m₂) :
    (eqToHom h : m₁ ⟶ m₂).cell =
      eqToHom (congrArg (fun m : α ⟶ β => m.toMorphism.hom) h) := by cases h; rfl

/-- Genuine $2$-category structure on the factoring sub-$2$-category `2Cone^f F` (`cones.tex`,
lines 928–929). -/
noncomputable instance instTwoCategoryFactoringBundledOplaxCone (F : C ⟶ D) :
    TwoCategory.{u, u} (FactoringBundledOplaxCone F) where
  toCategory := instCategoryFactoringBundledOplaxCone F
  homCategory := instHomCategoryFactoringBundledOplaxCone F
  whiskerLeft := @fun _ _ _ m _ _ ν => oplaxConeWhiskerLeft m.toMorphism ν
  whiskerRight := @fun _ _ _ _ _ μ n => oplaxConeWhiskerRight μ n.toMorphism
  whiskerLeft_id := @fun _ _ _ m n =>
    oplaxConeCell_ext (Sesquicategory.whiskerLeft_id m.toMorphism.hom n.toMorphism.hom)
  whiskerLeft_comp := @fun _ _ _ m _ _ _ ν₁ ν₂ =>
    oplaxConeCell_ext (Sesquicategory.whiskerLeft_comp m.toMorphism.hom ν₁.cell ν₂.cell)
  id_whiskerRight := @fun _ _ _ m n =>
    oplaxConeCell_ext (Sesquicategory.id_whiskerRight m.toMorphism.hom n.toMorphism.hom)
  comp_whiskerRight := @fun _ _ _ _ _ _ μ₁ μ₂ n =>
    oplaxConeCell_ext (Sesquicategory.comp_whiskerRight μ₁.cell μ₂.cell n.toMorphism.hom)
  id_whiskerLeft := @fun _ _ _ _ μ => oplaxConeCell_ext (by
    rw [factoringCell_comp_cell, factoringCell_comp_cell,
      factoring_eqToHom_cell, factoring_eqToHom_cell]
    exact Sesquicategory.id_whiskerLeft μ.cell)
  whiskerRight_id := @fun _ _ _ _ μ => oplaxConeCell_ext (by
    rw [factoringCell_comp_cell, factoringCell_comp_cell,
      factoring_eqToHom_cell, factoring_eqToHom_cell]
    exact Sesquicategory.whiskerRight_id μ.cell)
  comp_whiskerLeft := @fun _ _ _ _ m n _ _ κ => oplaxConeCell_ext (by
    rw [factoringCell_comp_cell, factoringCell_comp_cell,
      factoring_eqToHom_cell, factoring_eqToHom_cell]
    exact Sesquicategory.comp_whiskerLeft m.toMorphism.hom n.toMorphism.hom κ.cell)
  whiskerRight_comp := @fun _ _ _ _ _ _ μ n k => oplaxConeCell_ext (by
    rw [factoringCell_comp_cell, factoringCell_comp_cell,
      factoring_eqToHom_cell, factoring_eqToHom_cell]
    exact Sesquicategory.whiskerRight_comp μ.cell n.toMorphism.hom k.toMorphism.hom)
  whisker_assoc := @fun _ _ _ _ m _ _ ν k => oplaxConeCell_ext (by
    rw [factoringCell_comp_cell, factoringCell_comp_cell,
      factoring_eqToHom_cell, factoring_eqToHom_cell]
    exact Sesquicategory.whisker_assoc m.toMorphism.hom ν.cell k.toMorphism.hom)
  whisker_exchange := @fun _ _ _ _ _ _ _ μ ν =>
    oplaxConeCell_ext (TwoCategory.whisker_exchange μ.cell ν.cell)

/-- Strict sub-$2$-category inclusion `2Cone^f F ⟶ 2Cone F`. -/
noncomputable def forgetFactoringTwoFunctor (F : C ⟶ D) :
    TwoFunctor (FactoringBundledOplaxCone F) (BundledOplaxCone F) where
  obj α := α.toCone; map m := m.toMorphism; map₂ μ := μ
  map_id _ := rfl; map_comp _ _ := rfl; map₂_id _ := rfl; map₂_comp _ _ := rfl
  map₂_whiskerLeft := by intros; simp; rfl
  map₂_whiskerRight := by intros; simp; rfl

private lemma inv_mod_app_comp {F G : C ⟶ D} {α β : F ⟶ G} (φ : α ⟶ β) [IsIso φ] (X : C) :
    φ.app X ≫ (inv φ).app X = 𝟙 (α.app X) := by
  rw [← oplax_mod_comp_app, IsIso.hom_inv_id, oplax_mod_id_app]

/-- **2-Cone Factorization** (`\eqref{2-cone factorization}`, `cones.tex`, lines 930–1008):
for a factoring cone morphism `m : OplaxConeMorphism α β` and any arrow `p : X ⟶ Y` in `C`, the
Gray-interchanger `interchange (globalHom p) α.cone` in `TwoCat` factors through `m.cell`,
`interchange (globalHom p) (constOplaxTwoTrans C m.hom ≫ β.cone)`, and `inv m.cell`. -/
theorem factoring_cone_interchange_fac {F : C ⟶ D} {α β : BundledOplaxCone F}
    (m : OplaxConeMorphism α β) [IsIso m.cell] {X Y : C} (p : X ⟶ Y) :
    OplaxGrayCategory.interchange (C := TwoCat.{u}) (globalHom p) α.cone =
      ((𝟙 (globalHom p ▷₂ constTwoFunctor C α.pt)) ·₃ (globalObj Y ◁₃ m.cell)) ≫
        OplaxGrayCategory.interchange (C := TwoCat.{u}) (globalHom p)
          (constOplaxTwoTrans C m.hom ≫ β.cone) ≫
        ((globalObj X ◁₃ inv m.cell) ·₃ 𝟙 (globalHom p ▷₂ F)) := by
  have h := OplaxGrayCategory.interchange_natural_right (C := TwoCat.{u}) (globalHom p) m.cell
  have hinv :
      ((globalObj X ◁₃ m.cell) ·₃ 𝟙 (globalHom p ▷₂ F)) ≫
        ((globalObj X ◁₃ inv m.cell) ·₃ 𝟙 (globalHom p ▷₂ F)) =
      𝟙 ((globalObj X ◁₂ α.cone) ≫ (globalHom p ▷₂ F)) := by
    apply TwoModification.hom_ext; intro x; rw [terminalPt_eq x]
    let mX : (α.cone.app X : α.pt ⟶ F.obj X) ⟶ m.hom ≫ (β.cone.app X : β.pt ⟶ F.obj X) :=
      m.cell.app X
    let iX : m.hom ≫ (β.cone.app X : β.pt ⟶ F.obj X) ⟶ (α.cone.app X : α.pt ⟶ F.obj X) :=
      (inv m.cell).app X
    change (mX ·₂ 𝟙 (F.map p)) ≫ (iX ·₂ 𝟙 (F.map p)) =
      𝟙 ((α.cone.app X : α.pt ⟶ F.obj X) ≫ F.map p)
    rw [TwoCategory.hComp₂_id, TwoCategory.hComp₂_id, ← Sesquicategory.comp_whiskerRight,
      show mX ≫ iX = 𝟙 _ from inv_mod_app_comp m.cell X, Sesquicategory.id_whiskerRight]
  rw [← Category.comp_id (OplaxGrayCategory.interchange (C := TwoCat.{u}) (globalHom p) α.cone),
    ← hinv, ← Category.assoc, ← h, Category.assoc]

/-- **Projected component factorization of a factoring cone morphism** (`cones.tex`, lines
1009–1094): for a factoring cone morphism `(f, φ) : (A, α) ⟶ (B, β)` (`IsIso φ`) and any arrow
`p : X ⟶ Y` in `C`,
`oplaxConeNat α p = φ Y ≫ (f ◁₂ oplaxConeNat β p) ≫ eqToHom _ ≫ ((inv φ) X ▷₂ F p)`. -/
theorem factoring_cone_component_nat {F : C ⟶ D} {α β : BundledOplaxCone F}
    (m : OplaxConeMorphism α β) [IsIso m.cell] {X Y : C} (p : X ⟶ Y) :
    oplaxConeNat α.cone p =
      (m.cell.app Y :
          (α.cone.app Y : α.pt ⟶ F.obj Y) ⟶ m.hom ≫ (β.cone.app Y : β.pt ⟶ F.obj Y)) ≫
        (m.hom ◁₂ oplaxConeNat β.cone p) ≫
        eqToHom (Category.assoc m.hom (β.cone.app X : β.pt ⟶ F.obj X) (F.map p)).symm ≫
        (((inv m.cell).app X :
          m.hom ≫ (β.cone.app X : β.pt ⟶ F.obj X) ⟶ (α.cone.app X : α.pt ⟶ F.obj X)) ▷₂
            F.map p) := by
  let mY : (α.cone.app Y : α.pt ⟶ F.obj Y) ⟶ m.hom ≫ (β.cone.app Y : β.pt ⟶ F.obj Y) :=
    m.cell.app Y
  let mX : (α.cone.app X : α.pt ⟶ F.obj X) ⟶ m.hom ≫ (β.cone.app X : β.pt ⟶ F.obj X) :=
    m.cell.app X
  let iX : m.hom ≫ (β.cone.app X : β.pt ⟶ F.obj X) ⟶ (α.cone.app X : α.pt ⟶ F.obj X) :=
    (inv m.cell).app X
  have hsq :
      mY ≫ (m.hom ◁₂ oplaxConeNat β.cone p) ≫
          eqToHom (Category.assoc m.hom (β.cone.app X : β.pt ⟶ F.obj X) (F.map p)).symm =
        oplaxConeNat α.cone p ≫ (mX ▷₂ F.map p) :=
    oplaxConeMorphism_arrow_square m p
  have hcancel :
      (mX ▷₂ F.map p) ≫ (iX ▷₂ F.map p) = 𝟙 ((α.cone.app X : α.pt ⟶ F.obj X) ≫ F.map p) := by
    rw [← Sesquicategory.comp_whiskerRight, show mX ≫ iX = 𝟙 _ from inv_mod_app_comp m.cell X,
      Sesquicategory.id_whiskerRight]
  have h1 : oplaxConeNat α.cone p =
      (oplaxConeNat α.cone p ≫ (mX ▷₂ F.map p)) ≫ (iX ▷₂ F.map p) := by
    rw [Category.assoc, hcancel, Category.comp_id]
  rw [h1, ← hsq, Category.assoc, Category.assoc]; rfl

/-- Raw `α.cone.nat p` version of the factoring cone morphism component factorization
(`cones.tex`, lines 1009–1094). -/
theorem factoring_cone_nat {F : C ⟶ D} {α β : BundledOplaxCone F}
    (m : OplaxConeMorphism α β) [IsIso m.cell] {X Y : C} (p : X ⟶ Y) :
    α.cone.nat p =
      eqToHom (Category.id_comp (α.cone.app Y : α.pt ⟶ F.obj Y)) ≫
        (m.cell.app Y :
          (α.cone.app Y : α.pt ⟶ F.obj Y) ⟶ m.hom ≫ (β.cone.app Y : β.pt ⟶ F.obj Y)) ≫
        (m.hom ◁₂ oplaxConeNat β.cone p) ≫
        eqToHom (Category.assoc m.hom (β.cone.app X : β.pt ⟶ F.obj X) (F.map p)).symm ≫
        (((inv m.cell).app X :
          m.hom ≫ (β.cone.app X : β.pt ⟶ F.obj X) ⟶ (α.cone.app X : α.pt ⟶ F.obj X)) ▷₂
            F.map p) := by
  rw [← eqToHom_comp_oplaxConeNat α.cone p, factoring_cone_component_nat m p]

end OplaxConeTwoCategory

end Papers.arxiv_2203_08783

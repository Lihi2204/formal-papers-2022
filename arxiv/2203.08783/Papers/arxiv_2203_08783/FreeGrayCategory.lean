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

public import Papers.arxiv_2203_08783.ForgetGray

/-!
# Universal Lift `liftGray` and the Gray-Computad Adjunction `diagGray ⊣ forgetGray`

Formalizes the well-definedness of `liftGrayExpr` under `GrayCellRel`, the universal strict
Gray-functor `liftGray` (`liftGray_spec`, `liftGray_unique`), the free oplax Gray-category
functor `diagGray`, unit `coneGray`, counit `evalGray`, and the adjunction
`diagGrayAdjunction : diagGray ⊣ forgetGray` along with `right_adj_lawGray` and
`left_adj_lawGray` (`* = Gray`, Section 3 of Edward Morehouse's *"$2$-Categories from a Gray
Perspective"*, `arXiv:2203.08783v1`, CC BY 4.0) under standard Lean axioms.

## Source correspondence

Formalizes `liftGray` and `diag_Gray ⊣ forget_Gray` in
`content/parts/diagram_semantics.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_08783

open CategoryTheory
open scoped CategoryTheory.Sesquicategory CategoryTheory.BoxCategory

universe u


private lemma eqToHom_id_conj {X : Type u} [Category.{u} X] {x y : X} (h : x = y) :
    eqToHom h ≫ 𝟙 y ≫ eqToHom h.symm = 𝟙 x := by cases h; simp

private lemma id₃_heq {C : Type u} [BoxCategory.{u, u, u} C]
    {a b : C} {f₁ g₁ f₂ g₂ : a ⟶ b} (hf : f₁ = f₂) (hg : g₁ = g₂)
    {α₁ : f₁ ⟶ g₁} {α₂ : f₂ ⟶ g₂} (hα : HEq α₁ α₂) : HEq (𝟙 α₁) (𝟙 α₂) := by
  cases hf; cases hg; cases hα; rfl

private lemma box_vcomp_heq {C : Type u} [BoxCategory.{u, u, u} C]
    {a b : C} {f₁ g₁ f₂ g₂ : a ⟶ b} (hf : f₁ = f₂) (hg : g₁ = g₂)
    {x₁ y₁ z₁ : f₁ ⟶ g₁} {x₂ y₂ z₂ : f₂ ⟶ g₂} (hx : HEq x₁ x₂) (hy : HEq y₁ y₂) (hz : HEq z₁ z₂)
    {u₁ : x₁ ⟶ y₁} {v₁ : y₁ ⟶ z₁} {u₂ : x₂ ⟶ y₂} {v₂ : y₂ ⟶ z₂}
    (hu : HEq u₁ u₂) (hv : HEq v₁ v₂) : HEq (u₁ ≫ v₁) (u₂ ≫ v₂) := by
  cases hf; cases hg; cases hx; cases hy; cases hz; cases hu; cases hv; rfl

private lemma box_vcomp_mid_heq {C : Type u} [BoxCategory.{u, u, u} C]
    {a b : C} {f₁ g₁ f₂ g₂ : a ⟶ b} (hf : f₁ = f₂) (hg : g₁ = g₂)
    {x₁ y₁ z₁ w₁ : f₁ ⟶ g₁} {x₂ y₂ z₂ w₂ : f₂ ⟶ g₂}
    (hx : HEq x₁ x₂) (hy : HEq y₁ y₂) (hz : HEq z₁ z₂) (hw : HEq w₁ w₂)
    (hm₁ : y₁ = z₁) (hm₂ : y₂ = z₂)
    {u₁ : x₁ ⟶ y₁} {v₁ : z₁ ⟶ w₁} {u₂ : x₂ ⟶ y₂} {v₂ : z₂ ⟶ w₂}
    (hu : HEq u₁ u₂) (hv : HEq v₁ v₂) : HEq (u₁ ≫ eqToHom hm₁ ≫ v₁) (u₂ ≫ eqToHom hm₂ ≫ v₂) := by
  cases hf; cases hg; cases hx; cases hy; cases hz; cases hw; cases hm₁; cases hu; cases hv; rfl

private lemma eqToHom_triple_eqToHom_heq {X : Type u} [Category.{u} X] {a b c d e f : X}
    (h₁ : a = b) (hₘ : c = d) (h₂ : e = f) (u : b ⟶ c) (v : d ⟶ e) :
    HEq (eqToHom h₁ ≫ u ≫ eqToHom hₘ ≫ v ≫ eqToHom h₂) (u ≫ eqToHom hₘ ≫ v) := by
  cases h₁; cases h₂; simp

private lemma box_hComp₃_heq {C : Type u} [BoxCategory.{u, u, u} C]
    {a b : C} {f₁ g₁ h₁ f₂ g₂ h₂ : a ⟶ b} (hf : f₁ = f₂) (hg : g₁ = g₂) (hh : h₁ = h₂)
    {α₁ α₁' : f₁ ⟶ g₁} {β₁ β₁' : g₁ ⟶ h₁} {α₂ α₂' : f₂ ⟶ g₂} {β₂ β₂' : g₂ ⟶ h₂}
    (hα : HEq α₁ α₂) (hα' : HEq α₁' α₂') (hβ : HEq β₁ β₂) (hβ' : HEq β₁' β₂')
    {Γ₁ : α₁ ⟶ α₁'} {Δ₁ : β₁ ⟶ β₁'} {Γ₂ : α₂ ⟶ α₂'} {Δ₂ : β₂ ⟶ β₂'}
    (hΓ : HEq Γ₁ Γ₂) (hΔ : HEq Δ₁ Δ₂) : HEq (Γ₁ ·₃ Δ₁) (Γ₂ ·₃ Δ₂) := by
  cases hf; cases hg; cases hh; cases hα; cases hα'; cases hβ; cases hβ'; cases hΓ; cases hΔ; rfl

private lemma box_wl₃_heq {C : Type u} [BoxCategory.{u, u, u} C]
    {a b c : C} {f₁ f₂ : a ⟶ b} (hf : f₁ = f₂) {g₁ g₁' g₂ g₂' : b ⟶ c} (hg : g₁ = g₂)
    (hg' : g₁' = g₂') {γ₁ δ₁ : g₁ ⟶ g₁'} {γ₂ δ₂ : g₂ ⟶ g₂'} (hγ : HEq γ₁ γ₂) (hδ : HEq δ₁ δ₂)
    {Φ₁ : γ₁ ⟶ δ₁} {Φ₂ : γ₂ ⟶ δ₂} (hΦ : HEq Φ₁ Φ₂) : HEq (f₁ ◁₃ Φ₁) (f₂ ◁₃ Φ₂) := by
  cases hf; cases hg; cases hg'; cases hγ; cases hδ; cases hΦ; rfl

private lemma box_wr₃_heq {C : Type u} [BoxCategory.{u, u, u} C]
    {a b c : C} {f₁ f₁' f₂ f₂' : a ⟶ b} (hf : f₁ = f₂) (hf' : f₁' = f₂') {g₁ g₂ : b ⟶ c}
    (hg : g₁ = g₂) {α₁ β₁ : f₁ ⟶ f₁'} {α₂ β₂ : f₂ ⟶ f₂'} (hα : HEq α₁ α₂) (hβ : HEq β₁ β₂)
    {Γ₁ : α₁ ⟶ β₁} {Γ₂ : α₂ ⟶ β₂} (hΓ : HEq Γ₁ Γ₂) : HEq (Γ₁ ▷₃ g₁) (Γ₂ ▷₃ g₂) := by
  cases hf; cases hf'; cases hg; cases hα; cases hβ; cases hΓ; rfl

private lemma gray_interchange_heq {C : Type u} [OplaxGrayCategory.{u, u, u} C]
    {a b c : C} {f₁ f₁' f₂ f₂' : a ⟶ b} (hf : f₁ = f₂) (hf' : f₁' = f₂')
    {g₁ g₁' g₂ g₂' : b ⟶ c} (hg : g₁ = g₂) (hg' : g₁' = g₂')
    {α₁ : f₁ ⟶ f₁'} {α₂ : f₂ ⟶ f₂'} (hα : HEq α₁ α₂)
    {β₁ : g₁ ⟶ g₁'} {β₂ : g₂ ⟶ g₂'} (hβ : HEq β₁ β₂) :
    HEq (OplaxGrayCategory.interchange α₁ β₁) (OplaxGrayCategory.interchange α₂ β₂) := by
  cases hf; cases hf'; cases hg; cases hg'; cases hα; cases hβ; rfl

private lemma sesqui_comp₂_heq {C : Type u} [Sesquicategory.{u, u} C]
    {a b : C} {f₁ g₁ h₁ f₂ g₂ h₂ : a ⟶ b} (hf : f₁ = f₂) (hg : g₁ = g₂) (hh : h₁ = h₂)
    {α₁ : f₁ ⟶ g₁} {β₁ : g₁ ⟶ h₁} {α₂ : f₂ ⟶ g₂} {β₂ : g₂ ⟶ h₂}
    (hα : HEq α₁ α₂) (hβ : HEq β₁ β₂) : HEq (α₁ ≫ β₁) (α₂ ≫ β₂) := by
  cases hf; cases hg; cases hh; cases hα; cases hβ; rfl

private lemma F_comp₂_heq {C D : SesquiCat.{u}} (F : StrictSesquiFunctor C D) {a b : C}
    {f g h : a ⟶ b} {α : f ⟶ g} {β : g ⟶ h}
    {f' g' h' : F.toFunctor.obj a ⟶ F.toFunctor.obj b}
    (hf : F.toFunctor.map f = f') (hg : F.toFunctor.map g = g') (hh : F.toFunctor.map h = h')
    {α' : f' ⟶ g'} {β' : g' ⟶ h'} (hα : HEq (F.map₂ α) α') (hβ : HEq (F.map₂ β) β') :
    HEq (F.map₂ (α ≫ β)) (α' ≫ β') :=
  (heq_of_eq (F.map₂_comp α β)).trans (sesqui_comp₂_heq hf hg hh hα hβ)

private lemma id_eqToHom_hComp₃_id_eqToHom_heq {C : Type u} [BoxCategory.{u, u, u} C]
    {a b : C} {u₁ u₂ v₁ v₂ : a ⟶ b} (hu : u₁ = u₂) (hv : v₂ = v₁)
    {α β : u₂ ⟶ v₂} (Γ : α ⟶ β) : HEq (𝟙 (eqToHom hu) ·₃ (Γ ·₃ 𝟙 (eqToHom hv))) Γ := by
  cases hu; cases hv; simp

private lemma liftGray_id_eqToHom_conj_heq {G : CtdGray.{u}} {C : CatGray.{u}}
    (φ : G ⟶ forgetGrayObj C) {a b : FreeGray G} {u₁ u₂ v₁ v₂ : a ⟶ b}
    (hu : u₁ = u₂) (hv : v₂ = v₁) {α β : u₂ ⟶ v₂} (e : GrayCellExpr G α β) :
    HEq (liftGrayExpr φ (.hComp₃ (.id (eqToHom hu)) (.hComp₃ e (.id (eqToHom hv)))))
      (liftGrayExpr φ e) := by
  cases hu; cases hv; simp only [liftGrayExpr_hComp₃, liftGrayExpr_id]
  refine (eqToHom_comp_heq _ _ _).trans ?_
  rw [(liftGraySesqui φ).map₂_eqToHom, eqToHom_refl, BoxCategory.hComp₃_id_left]
  refine (eqToHom_comp_heq _ _ _).trans ((eqToHom_comp_heq _ _ _).trans ?_)
  rw [(liftGraySesqui φ).map₂_eqToHom, eqToHom_refl, BoxCategory.hComp₃_id_right]
  exact eqToHom_comp_heq _ _ _

private lemma liftGray_vcomp_eqToHom_heq {G : CtdGray.{u}} {C : CatGray.{u}}
    (φ : G ⟶ forgetGrayObj C) {a b : FreeGray G} {f f' : a ⟶ b}
    {α₁ α₂ β₁ β₂ : f ⟶ f'} (hα : α₁ = α₂) (hβ : β₂ = β₁) (e : GrayCellExpr G α₂ β₂) :
    HEq (liftGrayExpr φ (.vcomp (.eqToHom hα) (.vcomp e (.eqToHom hβ)))) (liftGrayExpr φ e) := by
  cases hα; cases hβ; simp

private lemma F_wl_heq {C D : SesquiCat.{u}} (F : StrictSesquiFunctor C D) {a b c : C} (f : a ⟶ b)
    {g g' : b ⟶ c} (β : g ⟶ g') : HEq (F.map₂ (f ◁₂ β)) (F.toFunctor.map f ◁₂ F.map₂ β) := by
  rw [F.map₂_whiskerLeft]; exact eqToHom_comp_heq _ _ _

private lemma F_wr_heq {C D : SesquiCat.{u}} (F : StrictSesquiFunctor C D) {a b c : C}
    {f f' : a ⟶ b} (α : f ⟶ f') (g : b ⟶ c) :
    HEq (F.map₂ (α ▷₂ g)) (F.map₂ α ▷₂ F.toFunctor.map g) := by
  rw [F.map₂_whiskerRight]; exact eqToHom_comp_heq _ _ _

private lemma F_int_src_heq {C D : SesquiCat.{u}} (F : StrictSesquiFunctor C D) {a b c : C}
    {f f' : a ⟶ b} {g g' : b ⟶ c} (α : f ⟶ f') (β : g ⟶ g') :
    HEq (F.map₂ ((α ▷₂ g) ≫ (f' ◁₂ β)))
      ((F.map₂ α ▷₂ F.toFunctor.map g) ≫ (F.toFunctor.map f' ◁₂ F.map₂ β)) := by
  rw [F.map₂_interchange_src]; exact eqToHom_comp_heq _ _ _

private lemma F_int_tgt_heq {C D : SesquiCat.{u}} (F : StrictSesquiFunctor C D) {a b c : C}
    {f f' : a ⟶ b} {g g' : b ⟶ c} (α : f ⟶ f') (β : g ⟶ g') :
    HEq (F.map₂ ((f ◁₂ β) ≫ (α ▷₂ g')))
      ((F.toFunctor.map f ◁₂ F.map₂ β) ≫ (F.map₂ α ▷₂ F.toFunctor.map g')) := by
  rw [F.map₂_interchange_tgt]; exact eqToHom_comp_heq _ _ _

private lemma E_id_wl_heq {G : CtdGray.{u}} {C : CatGray.{u}} (φ : G ⟶ forgetGrayObj C)
    {a b c : FreeGray G} (f : a ⟶ b) {g g' : b ⟶ c} (β : g ⟶ g') :
    HEq (liftGrayExpr φ (.id (f ◁₂ β)))
      (𝟙 ((liftGraySesqui φ).toFunctor.map f ◁₂ (liftGraySesqui φ).map₂ β)) :=
  id₃_heq ((liftGraySesqui φ).toFunctor.map_comp _ _) ((liftGraySesqui φ).toFunctor.map_comp _ _)
    (F_wl_heq (liftGraySesqui φ) f β)

private lemma E_id_wr_heq {G : CtdGray.{u}} {C : CatGray.{u}} (φ : G ⟶ forgetGrayObj C)
    {a b c : FreeGray G} {f f' : a ⟶ b} (α : f ⟶ f') (g : b ⟶ c) :
    HEq (liftGrayExpr φ (.id (α ▷₂ g)))
      (𝟙 ((liftGraySesqui φ).map₂ α ▷₂ (liftGraySesqui φ).toFunctor.map g)) :=
  id₃_heq ((liftGraySesqui φ).toFunctor.map_comp _ _) ((liftGraySesqui φ).toFunctor.map_comp _ _)
    (F_wr_heq (liftGraySesqui φ) α g)

private lemma liftGrayExpr_rel {G : CtdGray.{u}} {C : CatGray.{u}} (φ : G ⟶ forgetGrayObj C) :
    ∀ {a b : FreeGray G} {f f' : a ⟶ b} {α α' : f ⟶ f'} {e₁ e₂ : GrayCellExpr G α α'},
      GrayCellRel G e₁ e₂ → liftGrayExpr φ e₁ = liftGrayExpr φ e₂ := by
  let F := liftGraySesqui φ
  intro a b f f' α α' e₁ e₂ hr
  induction hr with
  | vcomp_congr_left _ _ ih | vcomp_congr_right _ _ ih | hComp₃_congr_left _ _ ih
  | hComp₃_congr_right _ _ ih | whiskerLeft₃_congr _ _ ih | whiskerRight₃_congr _ _ ih =>
    simp only [liftGrayExpr_vcomp, liftGrayExpr_hComp₃, liftGrayExpr_whiskerLeft₃,
      liftGrayExpr_whiskerRight₃, ih]
  | eqToHom_rfl _ | id_vcomp _ | vcomp_id _ => simp
  | vcomp_assoc _ _ _ => simp only [liftGrayExpr_vcomp, Category.assoc]
  | hComp₃_id α₀ β₀ =>
    simp only [liftGrayExpr_hComp₃, liftGrayExpr_id]; rw [BoxCategory.hComp₃_id]
    exact eqToHom_id_conj ((liftGraySesqui φ).map₂_comp α₀ β₀)
  | hComp₃_id_left Γ =>
    simp only [liftGrayExpr_hComp₃, liftGrayExpr_id]
    refine eq_of_heq ((eqToHom_comp_heq _ _ _).trans ?_)
    rw [(liftGraySesqui φ).map₂_id, BoxCategory.hComp₃_id_left]
    exact (eqToHom_comp_heq _ _ _).trans (eqToHom_comp_heq _ _ _).symm
  | hComp₃_id_right Γ =>
    simp only [liftGrayExpr_hComp₃, liftGrayExpr_id]
    refine eq_of_heq ((eqToHom_comp_heq _ _ _).trans ?_)
    rw [(liftGraySesqui φ).map₂_id, BoxCategory.hComp₃_id_right]
    exact (eqToHom_comp_heq _ _ _).trans (eqToHom_comp_heq _ _ _).symm
  | hComp₃_assoc Γ Δ Λ =>
    refine eq_of_heq (((eqToHom_comp_heq _ _ _).trans (box_hComp₃_heq rfl rfl rfl
      (heq_of_eq (F.map₂_comp _ _)) (heq_of_eq (F.map₂_comp _ _)) HEq.rfl HEq.rfl
      (eqToHom_comp_heq _ _ _) HEq.rfl)).trans ?_)
    rw [BoxCategory.hComp₃_assoc]
    exact (eqToHom_comp_heq _ _ _).trans ((liftGray_vcomp_eqToHom_heq φ _ _ _).trans
      ((eqToHom_comp_heq _ _ _).trans (box_hComp₃_heq rfl rfl rfl HEq.rfl HEq.rfl
        (heq_of_eq (F.map₂_comp _ _)) (heq_of_eq (F.map₂_comp _ _)) HEq.rfl
        (eqToHom_comp_heq _ _ _)))).symm
  | middle_four_exchange₃ _ _ _ _ =>
    simp only [liftGrayExpr_hComp₃, liftGrayExpr_vcomp]; rw [BoxCategory.middle_four_exchange₃]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  | id_whiskerRight₃ α₀ g =>
    refine eq_of_heq ((eqToHom_hComp₃_id_heq _ _
      (F.map₂_whiskerRight α₀ g) (F.map₂_whiskerRight α₀ g) _).trans ?_)
    simp only [liftGrayExpr_id]; rw [BoxCategory.id_whiskerRight₃]; exact (E_id_wr_heq φ α₀ g).symm
  | whiskerLeft₃_id f₀ β₀ =>
    refine eq_of_heq ((eqToHom_hComp₃_id_heq _ _
      (F.map₂_whiskerLeft f₀ β₀) (F.map₂_whiskerLeft f₀ β₀) _).trans ?_)
    simp only [liftGrayExpr_id]; rw [BoxCategory.whiskerLeft₃_id]; exact (E_id_wl_heq φ f₀ β₀).symm
  | comp_whiskerRight₃ Γ Γ' g =>
    refine eq_of_heq ((eqToHom_hComp₃_id_heq _ _
      (F.map₂_whiskerRight _ g) (F.map₂_whiskerRight _ g) _).trans ?_)
    simp only [liftGrayExpr_whiskerRight₃, liftGrayExpr_vcomp]; rw [BoxCategory.comp_whiskerRight₃]
    exact box_vcomp_heq (F.toFunctor.map_comp _ g).symm (F.toFunctor.map_comp _ g).symm
      (F_wr_heq F _ g).symm (F_wr_heq F _ g).symm (F_wr_heq F _ g).symm
      (eqToHom_hComp₃_id_heq _ _ (F.map₂_whiskerRight _ g) (F.map₂_whiskerRight _ g) _).symm
      (eqToHom_hComp₃_id_heq _ _ (F.map₂_whiskerRight _ g) (F.map₂_whiskerRight _ g) _).symm
  | whiskerLeft₃_comp f₀ Φ Φ' =>
    refine eq_of_heq ((eqToHom_hComp₃_id_heq _ _
      (F.map₂_whiskerLeft f₀ _) (F.map₂_whiskerLeft f₀ _) _).trans ?_)
    simp only [liftGrayExpr_whiskerLeft₃, liftGrayExpr_vcomp]; rw [BoxCategory.whiskerLeft₃_comp]
    exact box_vcomp_heq (F.toFunctor.map_comp f₀ _).symm (F.toFunctor.map_comp f₀ _).symm
      (F_wl_heq F f₀ _).symm (F_wl_heq F f₀ _).symm (F_wl_heq F f₀ _).symm
      (eqToHom_hComp₃_id_heq _ _ (F.map₂_whiskerLeft f₀ _) (F.map₂_whiskerLeft f₀ _) _).symm
      (eqToHom_hComp₃_id_heq _ _ (F.map₂_whiskerLeft f₀ _) (F.map₂_whiskerLeft f₀ _) _).symm
  | whiskerRight₃_hComp₃ Γ Δ g =>
    refine eq_of_heq (((eqToHom_hComp₃_id_heq _ _ (F.map₂_whiskerRight _ g)
      (F.map₂_whiskerRight _ g) _).trans
      (box_wr₃_heq rfl rfl rfl (heq_of_eq (F.map₂_comp _ _)) (heq_of_eq (F.map₂_comp _ _))
        (eqToHom_comp_heq _ _ _))).trans ?_)
    rw [BoxCategory.whiskerRight₃_hComp₃]
    exact (eqToHom_comp_heq _ _ _).trans ((liftGray_vcomp_eqToHom_heq φ _ _ _).trans
      ((eqToHom_comp_heq _ _ _).trans (box_hComp₃_heq (F.toFunctor.map_comp _ g)
        (F.toFunctor.map_comp _ g) (F.toFunctor.map_comp _ g) (F_wr_heq F _ g) (F_wr_heq F _ g)
        (F_wr_heq F _ g) (F_wr_heq F _ g)
        (eqToHom_hComp₃_id_heq _ _ (F.map₂_whiskerRight _ g) (F.map₂_whiskerRight _ g) _)
        (eqToHom_hComp₃_id_heq _ _ (F.map₂_whiskerRight _ g) (F.map₂_whiskerRight _ g) _)))).symm
  | whiskerLeft₃_hComp₃ f₀ Φ Ψ =>
    refine eq_of_heq (((eqToHom_hComp₃_id_heq _ _ (F.map₂_whiskerLeft f₀ _)
      (F.map₂_whiskerLeft f₀ _) _).trans
      (box_wl₃_heq rfl rfl rfl (heq_of_eq (F.map₂_comp _ _)) (heq_of_eq (F.map₂_comp _ _))
        (eqToHom_comp_heq _ _ _))).trans ?_)
    rw [BoxCategory.whiskerLeft₃_hComp₃]
    exact (eqToHom_comp_heq _ _ _).trans ((liftGray_vcomp_eqToHom_heq φ _ _ _).trans
      ((eqToHom_comp_heq _ _ _).trans (box_hComp₃_heq (F.toFunctor.map_comp f₀ _)
        (F.toFunctor.map_comp f₀ _) (F.toFunctor.map_comp f₀ _) (F_wl_heq F f₀ _)
        (F_wl_heq F f₀ _) (F_wl_heq F f₀ _) (F_wl_heq F f₀ _)
        (eqToHom_hComp₃_id_heq _ _ (F.map₂_whiskerLeft f₀ _) (F.map₂_whiskerLeft f₀ _) _)
        (eqToHom_hComp₃_id_heq _ _ (F.map₂_whiskerLeft f₀ _)
          (F.map₂_whiskerLeft f₀ _) _)))).symm
  | whiskerRight₃_id Γ =>
    refine eq_of_heq (((eqToHom_hComp₃_id_heq _ _ (F.map₂_whiskerRight _ _)
      (F.map₂_whiskerRight _ _) _).trans
      (box_wr₃_heq rfl rfl (F.toFunctor.map_id _) HEq.rfl HEq.rfl HEq.rfl)).trans ?_)
    rw [BoxCategory.whiskerRight₃_id]
    exact ((eqToHom_comp_heq _ _ _).trans (id_eqToHom_hComp₃_id_eqToHom_heq _ _ _)).trans
      ((liftGray_vcomp_eqToHom_heq φ _ _ _).trans (liftGray_id_eqToHom_conj_heq φ _ _ Γ)).symm
  | id_whiskerLeft₃ Γ =>
    refine eq_of_heq (((eqToHom_hComp₃_id_heq _ _ (F.map₂_whiskerLeft _ _)
      (F.map₂_whiskerLeft _ _) _).trans
      (box_wl₃_heq (F.toFunctor.map_id _) rfl rfl HEq.rfl HEq.rfl HEq.rfl)).trans ?_)
    rw [BoxCategory.id_whiskerLeft₃]
    exact ((eqToHom_comp_heq _ _ _).trans (id_eqToHom_hComp₃_id_eqToHom_heq _ _ _)).trans
      ((liftGray_vcomp_eqToHom_heq φ _ _ _).trans (liftGray_id_eqToHom_conj_heq φ _ _ Γ)).symm
  | whiskerRight₃_comp Γ g h =>
    refine eq_of_heq (((eqToHom_hComp₃_id_heq _ _
      (F.map₂_whiskerRight _ (g ≫ h)) (F.map₂_whiskerRight _ (g ≫ h)) _).trans
      (box_wr₃_heq rfl rfl (F.toFunctor.map_comp g h) HEq.rfl HEq.rfl HEq.rfl)).trans ?_)
    rw [BoxCategory.whiskerRight₃_comp]
    exact ((eqToHom_comp_heq _ _ _).trans (id_eqToHom_hComp₃_id_eqToHom_heq _ _ _)).trans
      ((liftGray_vcomp_eqToHom_heq φ _ _ _).trans ((liftGray_id_eqToHom_conj_heq φ _ _ _).trans
        ((eqToHom_hComp₃_id_heq _ _ (F.map₂_whiskerRight _ h)
          (F.map₂_whiskerRight _ h) _).trans (box_wr₃_heq (F.toFunctor.map_comp _ g)
          (F.toFunctor.map_comp _ g) rfl (F_wr_heq F _ g) (F_wr_heq F _ g)
          (eqToHom_hComp₃_id_heq _ _ (F.map₂_whiskerRight _ g)
            (F.map₂_whiskerRight _ g) _))))).symm
  | comp_whiskerLeft₃ f₀ g Λ =>
    refine eq_of_heq (((eqToHom_hComp₃_id_heq _ _
      (F.map₂_whiskerLeft (f₀ ≫ g) _) (F.map₂_whiskerLeft (f₀ ≫ g) _) _).trans
      (box_wl₃_heq (F.toFunctor.map_comp f₀ g) rfl rfl HEq.rfl HEq.rfl HEq.rfl)).trans ?_)
    rw [BoxCategory.comp_whiskerLeft₃]
    exact ((eqToHom_comp_heq _ _ _).trans (id_eqToHom_hComp₃_id_eqToHom_heq _ _ _)).trans
      ((liftGray_vcomp_eqToHom_heq φ _ _ _).trans ((liftGray_id_eqToHom_conj_heq φ _ _ _).trans
        ((eqToHom_hComp₃_id_heq _ _ (F.map₂_whiskerLeft f₀ _) (F.map₂_whiskerLeft f₀ _) _).trans
          (box_wl₃_heq rfl (F.toFunctor.map_comp g _) (F.toFunctor.map_comp g _)
            (F_wl_heq F g _) (F_wl_heq F g _)
            (eqToHom_hComp₃_id_heq _ _ (F.map₂_whiskerLeft g _)
              (F.map₂_whiskerLeft g _) _))))).symm
  | whisker_assoc₃ f₀ Δ h =>
    refine eq_of_heq (((eqToHom_hComp₃_id_heq _ _
      (F.map₂_whiskerRight _ h) (F.map₂_whiskerRight _ h) _).trans
      (box_wr₃_heq (F.toFunctor.map_comp f₀ _) (F.toFunctor.map_comp f₀ _) rfl
        (F_wl_heq F f₀ _) (F_wl_heq F f₀ _)
        (eqToHom_hComp₃_id_heq _ _ (F.map₂_whiskerLeft f₀ _)
          (F.map₂_whiskerLeft f₀ _) _))).trans ?_)
    rw [BoxCategory.whisker_assoc₃]
    exact ((eqToHom_comp_heq _ _ _).trans (id_eqToHom_hComp₃_id_eqToHom_heq _ _ _)).trans
      ((liftGray_vcomp_eqToHom_heq φ _ _ _).trans ((liftGray_id_eqToHom_conj_heq φ _ _ _).trans
        ((eqToHom_hComp₃_id_heq _ _ (F.map₂_whiskerLeft f₀ _) (F.map₂_whiskerLeft f₀ _) _).trans
          (box_wl₃_heq rfl (F.toFunctor.map_comp _ h)
          (F.toFunctor.map_comp _ h) (F_wr_heq F _ h) (F_wr_heq F _ h)
          (eqToHom_hComp₃_id_heq _ _
            (F.map₂_whiskerRight _ h) (F.map₂_whiskerRight _ h) _))))).symm
  | interchange_id_left f₀ β₀ =>
    refine eq_of_heq (((eqToHom_hComp₃_id_heq _ _
      (F.map₂_interchange_src (𝟙 f₀) β₀) (F.map₂_interchange_tgt (𝟙 f₀) β₀) _).trans
      (gray_interchange_heq rfl rfl rfl rfl (heq_of_eq (F.map₂_id f₀)) HEq.rfl)).trans ?_)
    rw [OplaxGrayCategory.interchange_id_left]
    exact (eqToHom_comp_heq _ _ _).trans ((E_id_wl_heq φ f₀ β₀).symm.trans
      (liftGray_vcomp_eqToHom_heq φ _ _ (.id (f₀ ◁₂ β₀))).symm)
  | interchange_id_right α₀ g₀ =>
    refine eq_of_heq (((eqToHom_hComp₃_id_heq _ _
      (F.map₂_interchange_src α₀ (𝟙 g₀)) (F.map₂_interchange_tgt α₀ (𝟙 g₀)) _).trans
      (gray_interchange_heq rfl rfl rfl rfl HEq.rfl (heq_of_eq (F.map₂_id g₀)))).trans ?_)
    rw [OplaxGrayCategory.interchange_id_right]
    exact (eqToHom_comp_heq _ _ _).trans ((E_id_wr_heq φ α₀ g₀).symm.trans
      (liftGray_vcomp_eqToHom_heq φ _ _ (.id (α₀ ▷₂ g₀))).symm)
  | interchange_comp_left α₀ α₁ β₀ =>
    rename_i a' b' c' f₀ f₁ f₂ g₀ g₁
    refine eq_of_heq (((eqToHom_hComp₃_id_heq _ _
      (F.map₂_interchange_src (α₀ ≫ α₁) β₀) (F.map₂_interchange_tgt (α₀ ≫ α₁) β₀) _).trans
      (gray_interchange_heq rfl rfl rfl rfl (heq_of_eq (F.map₂_comp α₀ α₁)) HEq.rfl)).trans ?_)
    rw [OplaxGrayCategory.interchange_comp_left]
    refine (eqToHom_triple_eqToHom_heq _ _ _ _ _).trans ?_
    have hu₁ := (eqToHom_comp_heq
      (F.map₂_comp (α₀ ▷₂ g₀) ((α₁ ▷₂ g₀) ≫ (f₂ ◁₂ β₀)))
      (F.map₂_comp (α₀ ▷₂ g₀) ((f₁ ◁₂ β₀) ≫ (α₁ ▷₂ g₁))).symm _).trans
      (box_hComp₃_heq (F.toFunctor.map_comp f₀ g₀)
      (F.toFunctor.map_comp f₁ g₀) (F.toFunctor.map_comp f₂ g₁) (F_wr_heq F α₀ g₀)
      (F_wr_heq F α₀ g₀) (F_int_src_heq F α₁ β₀) (F_int_tgt_heq F α₁ β₀) (E_id_wr_heq φ α₀ g₀)
      (eqToHom_hComp₃_id_heq _ _
        (F.map₂_interchange_src α₁ β₀) (F.map₂_interchange_tgt α₁ β₀)
        (OplaxGrayCategory.interchange (F.map₂ α₁) (F.map₂ β₀))))
    have hv₁ := (eqToHom_comp_heq
      (F.map₂_comp ((α₀ ▷₂ g₀) ≫ (f₁ ◁₂ β₀)) (α₁ ▷₂ g₁))
      (F.map₂_comp ((f₀ ◁₂ β₀) ≫ (α₀ ▷₂ g₁)) (α₁ ▷₂ g₁)).symm _).trans
      (box_hComp₃_heq (F.toFunctor.map_comp f₀ g₀)
      (F.toFunctor.map_comp f₁ g₁) (F.toFunctor.map_comp f₂ g₁) (F_int_src_heq F α₀ β₀)
      (F_int_tgt_heq F α₀ β₀) (F_wr_heq F α₁ g₁) (F_wr_heq F α₁ g₁)
      (eqToHom_hComp₃_id_heq _ _
        (F.map₂_interchange_src α₀ β₀) (F.map₂_interchange_tgt α₀ β₀)
        (OplaxGrayCategory.interchange (F.map₂ α₀) (F.map₂ β₀)))
      (E_id_wr_heq φ α₁ g₁))
    have hmid := box_vcomp_mid_heq (F.toFunctor.map_comp f₀ g₀) (F.toFunctor.map_comp f₂ g₁)
      (F_comp₂_heq F (F.toFunctor.map_comp f₀ g₀) (F.toFunctor.map_comp f₁ g₀)
        (F.toFunctor.map_comp f₂ g₁) (F_wr_heq F α₀ g₀) (F_int_src_heq F α₁ β₀))
      (F_comp₂_heq F (F.toFunctor.map_comp f₀ g₀) (F.toFunctor.map_comp f₁ g₀)
        (F.toFunctor.map_comp f₂ g₁) (F_wr_heq F α₀ g₀) (F_int_tgt_heq F α₁ β₀))
      (F_comp₂_heq F (F.toFunctor.map_comp f₀ g₀) (F.toFunctor.map_comp f₁ g₁)
        (F.toFunctor.map_comp f₂ g₁) (F_int_src_heq F α₀ β₀) (F_wr_heq F α₁ g₁))
      (F_comp₂_heq F (F.toFunctor.map_comp f₀ g₀) (F.toFunctor.map_comp f₁ g₁)
        (F.toFunctor.map_comp f₂ g₁) (F_int_tgt_heq F α₀ β₀) (F_wr_heq F α₁ g₁))
      (congrArg F.map₂ (Category.assoc _ _ _).symm) (Category.assoc _ _ _).symm hu₁ hv₁
    refine hmid.symm.trans ?_
    simp only [liftGrayExpr_vcomp, liftGrayExpr_hComp₃, liftGrayExpr_id, liftGrayExpr_interchange,
      liftGrayExpr_eqToHom]
    exact (eqToHom_triple_eqToHom_heq _ _ _ _ _).symm
  | interchange_comp_right α₀ β₀ β₁ =>
    rename_i a' b' c' f₀ f₁ g₀ g₁ g₂
    refine eq_of_heq (((eqToHom_hComp₃_id_heq _ _
      (F.map₂_interchange_src α₀ (β₀ ≫ β₁)) (F.map₂_interchange_tgt α₀ (β₀ ≫ β₁)) _).trans
      (gray_interchange_heq rfl rfl rfl rfl HEq.rfl (heq_of_eq (F.map₂_comp β₀ β₁)))).trans ?_)
    rw [OplaxGrayCategory.interchange_comp_right]
    refine (eqToHom_triple_eqToHom_heq _ _ _ _ _).trans ?_
    have hu₁ := (eqToHom_comp_heq
      (F.map₂_comp ((α₀ ▷₂ g₀) ≫ (f₁ ◁₂ β₀)) (f₁ ◁₂ β₁))
      (F.map₂_comp ((f₀ ◁₂ β₀) ≫ (α₀ ▷₂ g₁)) (f₁ ◁₂ β₁)).symm _).trans
      (box_hComp₃_heq (F.toFunctor.map_comp f₀ g₀)
      (F.toFunctor.map_comp f₁ g₁) (F.toFunctor.map_comp f₁ g₂) (F_int_src_heq F α₀ β₀)
      (F_int_tgt_heq F α₀ β₀) (F_wl_heq F f₁ β₁) (F_wl_heq F f₁ β₁)
      (eqToHom_hComp₃_id_heq _ _
        (F.map₂_interchange_src α₀ β₀) (F.map₂_interchange_tgt α₀ β₀)
        (OplaxGrayCategory.interchange (F.map₂ α₀) (F.map₂ β₀)))
      (E_id_wl_heq φ f₁ β₁))
    have hv₁ := (eqToHom_comp_heq
      (F.map₂_comp (f₀ ◁₂ β₀) ((α₀ ▷₂ g₁) ≫ (f₁ ◁₂ β₁)))
      (F.map₂_comp (f₀ ◁₂ β₀) ((f₀ ◁₂ β₁) ≫ (α₀ ▷₂ g₂))).symm _).trans
      (box_hComp₃_heq (F.toFunctor.map_comp f₀ g₀)
      (F.toFunctor.map_comp f₀ g₁) (F.toFunctor.map_comp f₁ g₂) (F_wl_heq F f₀ β₀)
      (F_wl_heq F f₀ β₀) (F_int_src_heq F α₀ β₁) (F_int_tgt_heq F α₀ β₁) (E_id_wl_heq φ f₀ β₀)
      (eqToHom_hComp₃_id_heq _ _
        (F.map₂_interchange_src α₀ β₁) (F.map₂_interchange_tgt α₀ β₁)
        (OplaxGrayCategory.interchange (F.map₂ α₀) (F.map₂ β₁))))
    have hmid := box_vcomp_mid_heq (F.toFunctor.map_comp f₀ g₀) (F.toFunctor.map_comp f₁ g₂)
      (F_comp₂_heq F (F.toFunctor.map_comp f₀ g₀) (F.toFunctor.map_comp f₁ g₁)
        (F.toFunctor.map_comp f₁ g₂) (F_int_src_heq F α₀ β₀) (F_wl_heq F f₁ β₁))
      (F_comp₂_heq F (F.toFunctor.map_comp f₀ g₀) (F.toFunctor.map_comp f₁ g₁)
        (F.toFunctor.map_comp f₁ g₂) (F_int_tgt_heq F α₀ β₀) (F_wl_heq F f₁ β₁))
      (F_comp₂_heq F (F.toFunctor.map_comp f₀ g₀) (F.toFunctor.map_comp f₀ g₁)
        (F.toFunctor.map_comp f₁ g₂) (F_wl_heq F f₀ β₀) (F_int_src_heq F α₀ β₁))
      (F_comp₂_heq F (F.toFunctor.map_comp f₀ g₀) (F.toFunctor.map_comp f₀ g₁)
        (F.toFunctor.map_comp f₁ g₂) (F_wl_heq F f₀ β₀) (F_int_tgt_heq F α₀ β₁))
      (congrArg F.map₂ (Category.assoc _ _ _)) (Category.assoc _ _ _) hu₁ hv₁
    refine hmid.symm.trans ?_
    simp only [liftGrayExpr_vcomp, liftGrayExpr_hComp₃, liftGrayExpr_id, liftGrayExpr_interchange,
      liftGrayExpr_eqToHom]
    exact (eqToHom_triple_eqToHom_heq _ _ _ _ _).symm
  | interchange_whiskerLeft f₀ β₀ γ₀ =>
    refine eq_of_heq (((eqToHom_hComp₃_id_heq _ _
      (F.map₂_interchange_src (f₀ ◁₂ β₀) γ₀) (F.map₂_interchange_tgt (f₀ ◁₂ β₀) γ₀) _).trans
      (gray_interchange_heq (F.toFunctor.map_comp f₀ _) (F.toFunctor.map_comp f₀ _) rfl rfl
        (F_wl_heq F f₀ β₀) HEq.rfl)).trans ?_)
    rw [OplaxGrayCategory.interchange_whiskerLeft]
    exact ((eqToHom_comp_heq _ _ _).trans (id_eqToHom_hComp₃_id_eqToHom_heq _ _ _)).trans
      ((liftGray_vcomp_eqToHom_heq φ _ _ _).trans ((liftGray_id_eqToHom_conj_heq φ _ _ _).trans
        ((eqToHom_hComp₃_id_heq _ _
          (F.map₂_whiskerLeft f₀ _) (F.map₂_whiskerLeft f₀ _) _).trans
          (box_wl₃_heq rfl (F.toFunctor.map_comp _ _)
          (F.toFunctor.map_comp _ _) (F_int_src_heq F β₀ γ₀) (F_int_tgt_heq F β₀ γ₀)
          (eqToHom_hComp₃_id_heq _ _
            (F.map₂_interchange_src β₀ γ₀) (F.map₂_interchange_tgt β₀ γ₀) _))))).symm
  | interchange_whiskerRight α₀ β₀ h =>
    refine eq_of_heq (((eqToHom_hComp₃_id_heq _ _
      (F.map₂_interchange_src α₀ (β₀ ▷₂ h)) (F.map₂_interchange_tgt α₀ (β₀ ▷₂ h)) _).trans
      (gray_interchange_heq rfl rfl (F.toFunctor.map_comp _ h) (F.toFunctor.map_comp _ h)
        HEq.rfl (F_wr_heq F β₀ h))).trans ?_)
    rw [OplaxGrayCategory.interchange_whiskerRight]
    exact ((eqToHom_comp_heq _ _ _).trans (id_eqToHom_hComp₃_id_eqToHom_heq _ _ _)).trans
      ((liftGray_vcomp_eqToHom_heq φ _ _ _).trans ((liftGray_id_eqToHom_conj_heq φ _ _ _).trans
        ((eqToHom_hComp₃_id_heq _ _
          (F.map₂_whiskerRight _ h) (F.map₂_whiskerRight _ h) _).trans
          (box_wr₃_heq (F.toFunctor.map_comp _ _)
          (F.toFunctor.map_comp _ _) rfl (F_int_src_heq F α₀ β₀) (F_int_tgt_heq F α₀ β₀)
          (eqToHom_hComp₃_id_heq _ _
            (F.map₂_interchange_src α₀ β₀) (F.map₂_interchange_tgt α₀ β₀) _))))).symm
  | interchange_medial α₀ g γ₀ =>
    refine eq_of_heq (((eqToHom_hComp₃_id_heq _ _
      (F.map₂_interchange_src (α₀ ▷₂ g) γ₀) (F.map₂_interchange_tgt (α₀ ▷₂ g) γ₀) _).trans
      (gray_interchange_heq (F.toFunctor.map_comp _ g) (F.toFunctor.map_comp _ g) rfl rfl
        (F_wr_heq F α₀ g) HEq.rfl)).trans ?_)
    rw [OplaxGrayCategory.interchange_medial]
    exact ((eqToHom_comp_heq _ _ _).trans (id_eqToHom_hComp₃_id_eqToHom_heq _ _ _)).trans
      ((liftGray_vcomp_eqToHom_heq φ _ _ _).trans
        ((liftGray_id_eqToHom_conj_heq φ _ _ (.interchange α₀ (g ◁₂ γ₀))).trans
        ((eqToHom_hComp₃_id_heq _ _
          (F.map₂_interchange_src α₀ (g ◁₂ γ₀)) (F.map₂_interchange_tgt α₀ (g ◁₂ γ₀)) _).trans
          (gray_interchange_heq rfl rfl
          (F.toFunctor.map_comp g _) (F.toFunctor.map_comp g _) HEq.rfl
          (F_wl_heq F g γ₀))))).symm
  | interchange_natural_left Γ β₀ =>
    simp only [liftGrayExpr_vcomp, liftGrayExpr_hComp₃, liftGrayExpr_whiskerRight₃,
      liftGrayExpr_id, liftGrayExpr_interchange]
    rename_i a' b' c' f₀ f₁ g₀ g₁ a₀ a₁
    have h1 : HEq (eqToHom (F.map₂_comp (a₀ ▷₂ g₀) (f₁ ◁₂ β₀)) ≫
        (eqToHom (F.map₂_whiskerRight a₀ g₀) ≫ (𝟙 (eqToHom (F.toFunctor.map_comp f₀ g₀)) ·₃
          (liftGrayExpr φ Γ ▷₃ F.toFunctor.map g₀ ·₃
            𝟙 (eqToHom (F.toFunctor.map_comp f₁ g₀).symm))) ≫
          eqToHom (F.map₂_whiskerRight a₁ g₀).symm ·₃ 𝟙 (F.map₂ (f₁ ◁₂ β₀))) ≫
        eqToHom (F.map₂_comp (a₁ ▷₂ g₀) (f₁ ◁₂ β₀)).symm)
        (liftGrayExpr φ Γ ▷₃ F.toFunctor.map g₀ ·₃ 𝟙 (F.toFunctor.map f₁ ◁₂ F.map₂ β₀)) :=
      (eqToHom_comp_heq _ _ _).trans (box_hComp₃_heq (F.toFunctor.map_comp f₀ g₀)
        (F.toFunctor.map_comp f₁ g₀) (F.toFunctor.map_comp f₁ g₁) (F_wr_heq F a₀ g₀)
        (F_wr_heq F a₁ g₀) (F_wl_heq F f₁ β₀) (F_wl_heq F f₁ β₀)
        (eqToHom_hComp₃_id_heq _ _ (F.map₂_whiskerRight a₀ g₀) (F.map₂_whiskerRight a₁ g₀) _)
        (id₃_heq (F.toFunctor.map_comp f₁ g₀) (F.toFunctor.map_comp f₁ g₁) (F_wl_heq F f₁ β₀)))
    have h2 : HEq (eqToHom (F.map₂_interchange_src a₁ β₀) ≫
        (𝟙 (eqToHom (F.toFunctor.map_comp f₀ g₀)) ·₃
          (OplaxGrayCategory.interchange (F.map₂ a₁) (F.map₂ β₀) ·₃
            𝟙 (eqToHom (F.toFunctor.map_comp f₁ g₁).symm))) ≫
        eqToHom (F.map₂_interchange_tgt a₁ β₀).symm)
        (OplaxGrayCategory.interchange (F.map₂ a₁) (F.map₂ β₀)) :=
      eqToHom_hComp₃_id_heq (F.toFunctor.map_comp f₀ g₀) (F.toFunctor.map_comp f₁ g₁).symm
        (F.map₂_interchange_src a₁ β₀) (F.map₂_interchange_tgt a₁ β₀) _
    have hL := box_vcomp_heq (F.toFunctor.map_comp f₀ g₀) (F.toFunctor.map_comp f₁ g₁)
      (F_int_src_heq F a₀ β₀) (F_int_src_heq F a₁ β₀) (F_int_tgt_heq F a₁ β₀) h1 h2
    have h3 : HEq (eqToHom (F.map₂_interchange_src a₀ β₀) ≫
        (𝟙 (eqToHom (F.toFunctor.map_comp f₀ g₀)) ·₃
          (OplaxGrayCategory.interchange (F.map₂ a₀) (F.map₂ β₀) ·₃
            𝟙 (eqToHom (F.toFunctor.map_comp f₁ g₁).symm))) ≫
        eqToHom (F.map₂_interchange_tgt a₀ β₀).symm)
        (OplaxGrayCategory.interchange (F.map₂ a₀) (F.map₂ β₀)) :=
      eqToHom_hComp₃_id_heq (F.toFunctor.map_comp f₀ g₀) (F.toFunctor.map_comp f₁ g₁).symm
        (F.map₂_interchange_src a₀ β₀) (F.map₂_interchange_tgt a₀ β₀) _
    have h4 : HEq (eqToHom (F.map₂_comp (f₀ ◁₂ β₀) (a₀ ▷₂ g₁)) ≫
        (𝟙 (F.map₂ (f₀ ◁₂ β₀)) ·₃ eqToHom (F.map₂_whiskerRight a₀ g₁) ≫
          (𝟙 (eqToHom (F.toFunctor.map_comp f₀ g₁)) ·₃ (liftGrayExpr φ Γ ▷₃ F.toFunctor.map g₁ ·₃
            𝟙 (eqToHom (F.toFunctor.map_comp f₁ g₁).symm))) ≫
          eqToHom (F.map₂_whiskerRight a₁ g₁).symm) ≫
        eqToHom (F.map₂_comp (f₀ ◁₂ β₀) (a₁ ▷₂ g₁)).symm)
        (𝟙 (F.toFunctor.map f₀ ◁₂ F.map₂ β₀) ·₃ (liftGrayExpr φ Γ ▷₃ F.toFunctor.map g₁)) :=
      (eqToHom_comp_heq _ _ _).trans (box_hComp₃_heq (F.toFunctor.map_comp f₀ g₀)
        (F.toFunctor.map_comp f₀ g₁) (F.toFunctor.map_comp f₁ g₁) (F_wl_heq F f₀ β₀)
        (F_wl_heq F f₀ β₀) (F_wr_heq F a₀ g₁) (F_wr_heq F a₁ g₁)
        (id₃_heq (F.toFunctor.map_comp f₀ g₀) (F.toFunctor.map_comp f₀ g₁) (F_wl_heq F f₀ β₀))
        (eqToHom_hComp₃_id_heq _ _ (F.map₂_whiskerRight a₀ g₁) (F.map₂_whiskerRight a₁ g₁) _))
    have hR := box_vcomp_heq (F.toFunctor.map_comp f₀ g₀) (F.toFunctor.map_comp f₁ g₁)
      (F_int_src_heq F a₀ β₀) (F_int_tgt_heq F a₀ β₀) (F_int_tgt_heq F a₁ β₀) h3 h4
    exact eq_of_heq (hL.trans ((heq_of_eq (OplaxGrayCategory.interchange_natural_left _ _)).trans
      hR.symm))
  | interchange_natural_right α₀ Δ =>
    simp only [liftGrayExpr_vcomp, liftGrayExpr_hComp₃, liftGrayExpr_whiskerLeft₃,
      liftGrayExpr_id, liftGrayExpr_interchange]
    rename_i a' b' c' f₀ f₁ g₀ g₁ b₀ b₁
    have h1 : HEq (eqToHom (F.map₂_comp (α₀ ▷₂ g₀) (f₁ ◁₂ b₀)) ≫
        (𝟙 (F.map₂ (α₀ ▷₂ g₀)) ·₃ eqToHom (F.map₂_whiskerLeft f₁ b₀) ≫
          (𝟙 (eqToHom (F.toFunctor.map_comp f₁ g₀)) ·₃ (F.toFunctor.map f₁ ◁₃ liftGrayExpr φ Δ ·₃
            𝟙 (eqToHom (F.toFunctor.map_comp f₁ g₁).symm))) ≫
          eqToHom (F.map₂_whiskerLeft f₁ b₁).symm) ≫
        eqToHom (F.map₂_comp (α₀ ▷₂ g₀) (f₁ ◁₂ b₁)).symm)
        (𝟙 (F.map₂ α₀ ▷₂ F.toFunctor.map g₀) ·₃ (F.toFunctor.map f₁ ◁₃ liftGrayExpr φ Δ)) :=
      (eqToHom_comp_heq _ _ _).trans (box_hComp₃_heq (F.toFunctor.map_comp f₀ g₀)
        (F.toFunctor.map_comp f₁ g₀) (F.toFunctor.map_comp f₁ g₁) (F_wr_heq F α₀ g₀)
        (F_wr_heq F α₀ g₀) (F_wl_heq F f₁ b₀) (F_wl_heq F f₁ b₁)
        (id₃_heq (F.toFunctor.map_comp f₀ g₀) (F.toFunctor.map_comp f₁ g₀) (F_wr_heq F α₀ g₀))
        (eqToHom_hComp₃_id_heq _ _ (F.map₂_whiskerLeft f₁ b₀) (F.map₂_whiskerLeft f₁ b₁) _))
    have h2 : HEq (eqToHom (F.map₂_interchange_src α₀ b₁) ≫
        (𝟙 (eqToHom (F.toFunctor.map_comp f₀ g₀)) ·₃
          (OplaxGrayCategory.interchange (F.map₂ α₀) (F.map₂ b₁) ·₃
            𝟙 (eqToHom (F.toFunctor.map_comp f₁ g₁).symm))) ≫
        eqToHom (F.map₂_interchange_tgt α₀ b₁).symm)
        (OplaxGrayCategory.interchange (F.map₂ α₀) (F.map₂ b₁)) :=
      eqToHom_hComp₃_id_heq (F.toFunctor.map_comp f₀ g₀) (F.toFunctor.map_comp f₁ g₁).symm
        (F.map₂_interchange_src α₀ b₁) (F.map₂_interchange_tgt α₀ b₁) _
    have hL := box_vcomp_heq (F.toFunctor.map_comp f₀ g₀) (F.toFunctor.map_comp f₁ g₁)
      (F_int_src_heq F α₀ b₀) (F_int_src_heq F α₀ b₁) (F_int_tgt_heq F α₀ b₁) h1 h2
    have h3 : HEq (eqToHom (F.map₂_interchange_src α₀ b₀) ≫
        (𝟙 (eqToHom (F.toFunctor.map_comp f₀ g₀)) ·₃
          (OplaxGrayCategory.interchange (F.map₂ α₀) (F.map₂ b₀) ·₃
            𝟙 (eqToHom (F.toFunctor.map_comp f₁ g₁).symm))) ≫
        eqToHom (F.map₂_interchange_tgt α₀ b₀).symm)
        (OplaxGrayCategory.interchange (F.map₂ α₀) (F.map₂ b₀)) :=
      eqToHom_hComp₃_id_heq (F.toFunctor.map_comp f₀ g₀) (F.toFunctor.map_comp f₁ g₁).symm
        (F.map₂_interchange_src α₀ b₀) (F.map₂_interchange_tgt α₀ b₀) _
    have h4 : HEq (eqToHom (F.map₂_comp (f₀ ◁₂ b₀) (α₀ ▷₂ g₁)) ≫
        (eqToHom (F.map₂_whiskerLeft f₀ b₀) ≫ (𝟙 (eqToHom (F.toFunctor.map_comp f₀ g₀)) ·₃
          (F.toFunctor.map f₀ ◁₃ liftGrayExpr φ Δ ·₃
            𝟙 (eqToHom (F.toFunctor.map_comp f₀ g₁).symm))) ≫
          eqToHom (F.map₂_whiskerLeft f₀ b₁).symm ·₃ 𝟙 (F.map₂ (α₀ ▷₂ g₁))) ≫
        eqToHom (F.map₂_comp (f₀ ◁₂ b₁) (α₀ ▷₂ g₁)).symm)
        ((F.toFunctor.map f₀ ◁₃ liftGrayExpr φ Δ) ·₃ 𝟙 (F.map₂ α₀ ▷₂ F.toFunctor.map g₁)) :=
      (eqToHom_comp_heq _ _ _).trans (box_hComp₃_heq (F.toFunctor.map_comp f₀ g₀)
        (F.toFunctor.map_comp f₀ g₁) (F.toFunctor.map_comp f₁ g₁) (F_wl_heq F f₀ b₀)
        (F_wl_heq F f₀ b₁) (F_wr_heq F α₀ g₁) (F_wr_heq F α₀ g₁)
        (eqToHom_hComp₃_id_heq _ _ (F.map₂_whiskerLeft f₀ b₀) (F.map₂_whiskerLeft f₀ b₁) _)
        (id₃_heq (F.toFunctor.map_comp f₀ g₁) (F.toFunctor.map_comp f₁ g₁) (F_wr_heq F α₀ g₁)))
    have hR := box_vcomp_heq (F.toFunctor.map_comp f₀ g₀) (F.toFunctor.map_comp f₁ g₁)
      (F_int_src_heq F α₀ b₀) (F_int_tgt_heq F α₀ b₀) (F_int_tgt_heq F α₀ b₁) h3 h4
    exact eq_of_heq (hL.trans ((heq_of_eq (OplaxGrayCategory.interchange_natural_right _ _)).trans
      hR.symm))

lemma liftGrayExpr_eqvGen {G : CtdGray.{u}} {C : CatGray.{u}} (φ : G ⟶ forgetGrayObj C)
    {a b : FreeGray G} {f f' : a ⟶ b} {α α' : f ⟶ f'}
    (e₁ e₂ : GrayCellExpr G α α') (h : Relation.EqvGen (GrayCellRel G) e₁ e₂) :
    liftGrayExpr φ e₁ = liftGrayExpr φ e₂ := by
  induction h with
  | rel _ _ r => exact liftGrayExpr_rel φ r
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Universal strict Gray-functor `liftGray φ : diagGrayObj G ⟶ C` induced by `φ`. -/
def liftGray {G : CtdGray.{u}} {C : CatGray.{u}} (φ : G ⟶ forgetGrayObj C) :
    diagGrayObj G ⟶ C :=
  StrictGrayFunctor.mk
    (toStrictSesquiFunctor := liftGraySesqui φ)
    (map₃ := Quot.lift (liftGrayExpr φ) (liftGrayExpr_eqvGen φ))
    (map₃_id := fun _ => rfl)
    (map₃_comp := fun Γ Δ => Quot.inductionOn Γ fun _ => Quot.inductionOn Δ fun _ => rfl)
    (map₃_hComp₃ := @fun {_ _ _ _ _ _ _ _ _} Γ Δ =>
      Quot.inductionOn Γ fun _ => Quot.inductionOn Δ fun _ => rfl)
    (map₃_whiskerLeft₃ := @fun {_ _ _ _ _ _ _ _} Φ => Quot.inductionOn Φ fun _ => rfl)
    (map₃_whiskerRight₃ := @fun {_ _ _ _ _ _ _} Γ _ => Quot.inductionOn Γ fun _ => rfl)
    (map₃_interchange := fun _ _ => rfl)

lemma liftGray_gen {G : CtdGray.{u}} {C : CatGray.{u}} (φ : G ⟶ forgetGrayObj C) (Γ : G.Gen₃) :
    (liftGray φ).map₃ (freeGrayGen Γ) = liftGrayExpr φ (.gen Γ) := rfl

private lemma coneGray_map_cell_heq {G : CtdGray.{u}} {C : CatGray.{u}} (Φ : diagGrayObj G ⟶ C)
    (Γ : G.Gen₃) :
    HEq ((coneGrayApp G ≫ forgetGray.map Φ).map₃ Γ).cell (Φ.map₃ (freeGrayGen Γ)) := by
  have h1' : HEq ((coneGrayApp G ≫ forgetGray.map Φ).map₃ Γ).cell
      (Φ.map₃ (coneGrayCellHom Γ)) := by
    change HEq (forgetGrayMap₃ Φ ((coneGrayApp G).map₃ Γ)).cell _
    rw [forgetGrayMap₃_cell]
    exact eqToHom_hComp₃_id_heq (evalPath₁_naturality Φ.toFunctor _)
      (evalPath₁_naturality Φ.toFunctor _).symm
      (evalSes₂_freeMap₂ Φ.toStrictSesquiFunctor _)
      (evalSes₂_freeMap₂ Φ.toStrictSesquiFunctor _) _
  have h2' : HEq (Φ.map₃ (coneGrayCellHom Γ)) (Φ.map₃ (freeGrayGen Γ)) :=
    strictGray_map₃_heq Φ rfl rfl (heq_of_eq (coneGray_evalPath₁ (G.dom₁₃ Γ)))
      (heq_of_eq (coneGray_evalPath₁ (G.cod₁₃ Γ)))
      ((heq_of_eq (coneGray_evalSes₂ (G.dom₃ Γ))).trans (eqToHom_comp_heq _ _ _))
      ((heq_of_eq (coneGray_evalSes₂ (G.cod₃ Γ))).trans (eqToHom_comp_heq _ _ _))
      (by
        rw [coneGrayCellHom_def]
        exact eqToHom_hComp₃_id_heq (coneGray_evalPath₁ (G.dom₁₃ Γ))
          (coneGray_evalPath₁ (G.cod₁₃ Γ)).symm (coneGray_evalSes₂ (G.dom₃ Γ))
          (coneGray_evalSes₂ (G.cod₃ Γ)) (freeGrayGen Γ))
  exact h1'.trans h2'

/-- `liftGray φ` restricts along `coneGrayApp G` back to `φ`. -/
theorem liftGray_spec {G : CtdGray.{u}} {C : CatGray.{u}} (φ : G ⟶ forgetGrayObj C) :
    coneGrayApp G ≫ forgetGray.map (liftGray φ) = φ := by
  have hses : (coneGrayApp G ≫ forgetGray.map (liftGray φ)).toSesquiComputadHom =
      φ.toSesquiComputadHom := by
    change coneSesApp G.toSesquiComputad ≫ forgetSes.map (toFreeGraySesqui G) ≫
        forgetSes.map (fromFreeGraySesqui G ≫ liftSes φ.toSesquiComputadHom) =
      φ.toSesquiComputadHom
    rw [← forgetSes.map_comp, ← Category.assoc (toFreeGraySesqui G),
      toFreeGray_comp_fromFreeGray, Category.id_comp]
    exact liftSes_spec φ.toSesquiComputadHom
  apply GrayComputadHom.ext hses; funext Γ
  have h1 : (coneGrayApp G ≫ forgetGray.map (liftGray φ)).toOneComputadHom =
      φ.toOneComputadHom := congrArg SesquiComputadHom.toOneComputadHom hses
  have hs := congrArg (fun k : G.toOneComputad ⟶ forget₁.obj (Cat.of C) => k.map₀ (G.src₃ Γ)) h1
  have ht := congrArg (fun k : G.toOneComputad ⟶ forget₁.obj (Cat.of C) => k.map₀ (G.tgt₃ Γ)) h1
  refine ForgetCell₃.ext (hs.trans (φ.map_src₃ Γ).symm) (ht.trans (φ.map_tgt₃ Γ).symm)
    ?_ ?_ ?_ ?_ ?_
  · have hL : HEq (freeMap (coneGrayApp G ≫ forgetGray.map (liftGray φ)).toOneComputadHom
          (G.dom₁₃ Γ)) ((coneGrayApp G ≫ forgetGray.map (liftGray φ)).map₃ Γ).dom₁ := by
      rw [freeMap_def]; erw [(coneGrayApp G ≫ forgetGray.map (liftGray φ)).map_dom₁₃ Γ]
      exact eqToHom_comp_heq _ _ _
    have hM : HEq (freeMap (coneGrayApp G ≫ forgetGray.map (liftGray φ)).toOneComputadHom
          (G.dom₁₃ Γ)) (freeMap φ.toOneComputadHom (G.dom₁₃ Γ)) := by rw [h1]
    exact hL.symm.trans
      (hM.trans (by rw [freeMap_def]; erw [φ.map_dom₁₃ Γ]; exact eqToHom_comp_heq _ _ _))
  · have hL : HEq (freeMap (coneGrayApp G ≫ forgetGray.map (liftGray φ)).toOneComputadHom
          (G.cod₁₃ Γ)) ((coneGrayApp G ≫ forgetGray.map (liftGray φ)).map₃ Γ).cod₁ := by
      rw [freeMap_def]; erw [(coneGrayApp G ≫ forgetGray.map (liftGray φ)).map_cod₁₃ Γ]
      exact eqToHom_comp_heq _ _ _
    have hM : HEq (freeMap (coneGrayApp G ≫ forgetGray.map (liftGray φ)).toOneComputadHom
          (G.cod₁₃ Γ)) (freeMap φ.toOneComputadHom (G.cod₁₃ Γ)) := by rw [h1]
    exact hL.symm.trans
      (hM.trans (by rw [freeMap_def]; erw [φ.map_cod₁₃ Γ]; exact eqToHom_comp_heq _ _ _))
  · have hM : HEq
        ((diagSes.map (coneGrayApp G ≫ forgetGray.map (liftGray φ)).toSesquiComputadHom).map₂
          (G.dom₃ Γ)) ((diagSes.map φ.toSesquiComputadHom).map₂ (G.dom₃ Γ)) := by rw [hses]
    exact (heq_of_whisker_eqToHom
      ((coneGrayApp G ≫ forgetGray.map (liftGray φ)).map_dom₃ Γ)).symm.trans
      (hM.trans (heq_of_whisker_eqToHom (φ.map_dom₃ Γ)))
  · have hM : HEq
        ((diagSes.map (coneGrayApp G ≫ forgetGray.map (liftGray φ)).toSesquiComputadHom).map₂
          (G.cod₃ Γ)) ((diagSes.map φ.toSesquiComputadHom).map₂ (G.cod₃ Γ)) := by rw [hses]
    exact (heq_of_whisker_eqToHom
      ((coneGrayApp G ≫ forgetGray.map (liftGray φ)).map_cod₃ Γ)).symm.trans
      (hM.trans (heq_of_whisker_eqToHom (φ.map_cod₃ Γ)))
  · exact (coneGray_map_cell_heq (liftGray φ) Γ).trans
      (by rw [liftGray_gen]; exact transportCell₃_heq _ _ _ _ _ _ _)

private lemma liftGray_expr_unique {G : CtdGray.{u}} {C : CatGray.{u}}
    (Φ₁ Φ₂ : diagGrayObj G ⟶ C)
    (hses : Φ₁.toStrictSesquiFunctor = Φ₂.toStrictSesquiFunctor)
    (hgen : ∀ Γ : G.Gen₃, HEq (Φ₁.map₃ (freeGrayGen Γ)) (Φ₂.map₃ (freeGrayGen Γ))) :
    Φ₁ = Φ₂ := by
  rcases Φ₁ with ⟨S₁, m₁, mid₁, mcomp₁, mh₁, mwl₁, mwr₁, mint₁⟩
  rcases Φ₂ with ⟨S₂, m₂, mid₂, mcomp₂, mh₂, mwl₂, mwr₂, mint₂⟩
  dsimp at hses hgen; subst hses
  have hm : ∀ {a b : FreeGray G} {f f' : a ⟶ b} {α α' : f ⟶ f'} (e : GrayCellExpr G α α'),
      m₁ (Quot.mk _ e) = m₂ (Quot.mk _ e) := by
    intro a b f f' α α' e; induction e with
    | gen Γ => exact eq_of_heq (hgen Γ)
    | id α₀ => exact (mid₁ α₀).trans (mid₂ α₀).symm
    | vcomp Γ Δ ih₁ ih₂ =>
      exact (mcomp₁ (Quot.mk _ Γ) (Quot.mk _ Δ)).trans
        ((congrArg₂ (· ≫ ·) ih₁ ih₂).trans (mcomp₂ (Quot.mk _ Γ) (Quot.mk _ Δ)).symm)
    | hComp₃ Γ Δ ih₁ ih₂ =>
      exact (mh₁ (Quot.mk _ Γ) (Quot.mk _ Δ)).trans
        ((congrArg₂ (fun x y => eqToHom _ ≫ (x ·₃ y) ≫ eqToHom _) ih₁ ih₂).trans
          (mh₂ (Quot.mk _ Γ) (Quot.mk _ Δ)).symm)
    | whiskerLeft₃ f₀ Φ ih =>
      exact (mwl₁ f₀ (Quot.mk _ Φ)).trans
        ((congrArg (fun x => eqToHom _ ≫ (𝟙 (eqToHom _) ·₃ ((S₁.toFunctor.map f₀ ◁₃ x) ·₃
            𝟙 (eqToHom _))) ≫ eqToHom _) ih).trans (mwl₂ f₀ (Quot.mk _ Φ)).symm)
    | whiskerRight₃ Γ g₀ ih =>
      exact (mwr₁ (Quot.mk _ Γ) g₀).trans
        ((congrArg (fun x => eqToHom _ ≫ (𝟙 (eqToHom _) ·₃ ((x ▷₃ S₁.toFunctor.map g₀) ·₃
            𝟙 (eqToHom _))) ≫ eqToHom _) ih).trans (mwr₂ (Quot.mk _ Γ) g₀).symm)
    | interchange α₀ β₀ => exact (mint₁ α₀ β₀).trans (mint₂ α₀ β₀).symm
    | eqToHom h => cases h; rw [freeGray_eqToHom, eqToHom_refl]; exact (mid₁ _).trans (mid₂ _).symm
  exact StrictGrayFunctor.ext rfl (fun Γ => Quot.inductionOn Γ fun e => heq_of_eq (hm e))

/-- Uniqueness of `liftGray φ : diagGrayObj G ⟶ C`. -/
theorem liftGray_unique {G : CtdGray.{u}} {C : CatGray.{u}} (φ : G ⟶ forgetGrayObj C)
    (Φ : diagGrayObj G ⟶ C) (hΦ : coneGrayApp G ≫ forgetGray.map Φ = φ) :
    Φ = liftGray φ := by
  have hses₀ : coneSesApp G.toSesquiComputad ≫
      forgetSes.map (toFreeGraySesqui G ≫ Φ.toStrictSesquiFunctor) = φ.toSesquiComputadHom := by
    have h := congrArg GrayComputadHom.toSesquiComputadHom hΦ
    change coneSesApp G.toSesquiComputad ≫ forgetSes.map (toFreeGraySesqui G) ≫
      forgetSes.map Φ.toStrictSesquiFunctor = φ.toSesquiComputadHom at h
    rwa [← forgetSes.map_comp] at h
  have hlift := liftSes_unique φ.toSesquiComputadHom
    (toFreeGraySesqui G ≫ Φ.toStrictSesquiFunctor) hses₀
  have hses : Φ.toStrictSesquiFunctor = (liftGray φ).toStrictSesquiFunctor :=
    ((@Category.id_comp _ _ (diagGrayObj G).toSesquiCat C.toSesquiCat
        Φ.toStrictSesquiFunctor).symm.trans
      (congrArg (· ≫ Φ.toStrictSesquiFunctor) (fromFreeGray_comp_toFreeGray G).symm)).trans
      ((Category.assoc (fromFreeGraySesqui G) (toFreeGraySesqui G) Φ.toStrictSesquiFunctor).trans
        (congrArg (fromFreeGraySesqui G ≫ ·) hlift))
  apply liftGray_expr_unique Φ (liftGray φ) hses; intro Γ
  have hcell : HEq ((coneGrayApp G ≫ forgetGray.map Φ).map₃ Γ).cell (φ.map₃ Γ).cell :=
    (ForgetCell₃.ext_iff.mp
      (congrArg (fun k : G ⟶ forgetGrayObj C => k.map₃ Γ) hΦ)).2.2.2.2.2.2
  exact (coneGray_map_cell_heq Φ Γ).symm.trans
    (hcell.trans (by rw [liftGray_gen]; exact (transportCell₃_heq _ _ _ _ _ _ _).symm))

/-- The **free oplax Gray-category** functor `diagGray : CtdGray ⥤ CatGray`. -/
@[implicit_reducible]
def diagGray : CtdGray.{u} ⥤ CatGray.{u} where
  obj := diagGrayObj
  map {G H} φ := liftGray (φ ≫ coneGrayApp H)
  map_id G := (liftGray_unique _ _ (by erw [forgetGray.map_id, Category.comp_id])).symm
  map_comp {G H K} φ ψ := (liftGray_unique _ _ (by
    rw [forgetGray.map_comp, ← Category.assoc]
    erw [liftGray_spec (φ ≫ coneGrayApp H)]
    rw [Category.assoc]; erw [liftGray_spec (ψ ≫ coneGrayApp K)]; rw [Category.assoc])).symm

@[simp] lemma diagGray_obj (G : CtdGray.{u}) : diagGray.obj G = diagGrayObj G := rfl

/-- Unit `coneGray` of `diagGray ⊣ forgetGray`. -/
def coneGray : 𝟭 CtdGray.{u} ⟶ diagGray.{u} ⋙ forgetGray.{u} where
  app G := coneGrayApp G
  naturality {_ H} φ := (liftGray_spec (φ ≫ coneGrayApp H)).symm

/-- Counit `evalGray` of `diagGray ⊣ forgetGray`. -/
def evalGray : forgetGray.{u} ⋙ diagGray.{u} ⟶ 𝟭 CatGray.{u} where
  app C := liftGray (𝟙 (forgetGrayObj C))
  naturality {C D} F :=
    (liftGray_unique (φ := forgetGray.map F)
      (Φ := (forgetGray ⋙ diagGray).map F ≫ liftGray (𝟙 (forgetGrayObj D))) (by
        change coneGrayApp (forgetGrayObj C) ≫
            forgetGray.map (liftGray (forgetGray.map F ≫ coneGrayApp (forgetGrayObj D)) ≫
              liftGray (𝟙 (forgetGrayObj D))) = forgetGray.map F
        rw [forgetGray.map_comp, ← Category.assoc]
        erw [liftGray_spec (forgetGray.map F ≫ coneGrayApp (forgetGrayObj D))]
        rw [Category.assoc]; erw [liftGray_spec (𝟙 (forgetGrayObj D))]
        exact Category.comp_id _)).trans
    (liftGray_unique (φ := forgetGray.map F)
      (Φ := liftGray (𝟙 (forgetGrayObj C)) ≫ (𝟭 CatGray).map F) (by
        change coneGrayApp (forgetGrayObj C) ≫
            forgetGray.map (liftGray (𝟙 (forgetGrayObj C)) ≫ F) = forgetGray.map F
        rw [forgetGray.map_comp, ← Category.assoc]; erw [liftGray_spec (𝟙 (forgetGrayObj C))]
        exact Category.id_comp _)).symm

/-- The adjunction `diagGray ⊣ forgetGray` between Gray-computads and small oplax
Gray-categories. -/
def diagGrayAdjunction : diagGray.{u} ⊣ forgetGray.{u} where
  unit := coneGray
  counit := evalGray
  left_triangle_components G :=
    (liftGray_unique (φ := coneGray.app G)
      (Φ := diagGray.map (coneGray.app G) ≫ evalGray.app (diagGray.obj G)) (by
        change coneGrayApp G ≫
            forgetGray.map (liftGray (coneGrayApp G ≫ coneGrayApp (forgetGrayObj (diagGrayObj G))) ≫
              liftGray (𝟙 (forgetGrayObj (diagGrayObj G)))) = coneGrayApp G
        rw [forgetGray.map_comp, ← Category.assoc]
        erw [liftGray_spec (coneGrayApp G ≫ coneGrayApp (forgetGrayObj (diagGrayObj G)))]
        rw [Category.assoc]; erw [liftGray_spec (𝟙 (forgetGrayObj (diagGrayObj G)))]
        exact Category.comp_id _)).trans
    (liftGray_unique (φ := coneGray.app G) (Φ := 𝟙 (diagGray.obj G)) (by
      change coneGrayApp G ≫ forgetGray.map (𝟙 (diagGray.obj G)) = coneGrayApp G
      erw [forgetGray.map_id]; exact Category.comp_id _)).symm
  right_triangle_components C := liftGray_spec (𝟙 (forgetGrayObj C))

/-- Right adjunction law for `diagGray ⊣ forgetGray` on any $3$-generator
`c : (forgetGray.obj C).Gen₃`. -/
theorem right_adj_lawGray (C : CatGray.{u}) (c : (forgetGray.obj C).Gen₃) :
    (forgetGray.map (evalGray.app C)).map₃ ((coneGray.app (forgetGray.obj C)).map₃ c) = c :=
  congrArg (fun k : forgetGray.obj C ⟶ forgetGray.obj C => k.map₃ c)
    (diagGrayAdjunction.right_triangle_components C)

/-- Right adjunction law for `diagGray ⊣ forgetGray` on a singleton $3$-cell `Γ : α ⟶ α'`. -/
theorem right_adj_lawGray_ofCell (C : CatGray.{u}) {a b : C} {f f' : a ⟶ b} {α α' : f ⟶ f'}
    (Γ : α ⟶ α') :
    (forgetGray.map (evalGray.app C)).map₃
        ((coneGray.app (forgetGray.obj C)).map₃ (ForgetCell₃.ofCell Γ)) =
      ForgetCell₃.ofCell Γ :=
  right_adj_lawGray C (ForgetCell₃.ofCell Γ)

private lemma strictGrayFunctor_congr_map₃ {C D : CatGray.{u}} (F G : C ⟶ D)
    (h : F = G) {a b : C} {f f' : a ⟶ b} {α α' : f ⟶ f'} (δ : α ⟶ α') :
    HEq (F.map₃ δ) (G.map₃ δ) := by subst h; rfl

/-- Left adjunction law for `diagGray ⊣ forgetGray` on any separated surface-diagram $3$-cell `δ` in
`diagGray.obj G`. -/
theorem left_adj_lawGray (G : CtdGray.{u}) {a b : diagGray.obj G} {f f' : a ⟶ b}
    {α α' : f ⟶ f'} (δ : α ⟶ α') :
    HEq ((evalGray.app (diagGray.obj G)).map₃ ((diagGray.map (coneGray.app G)).map₃ δ)) δ :=
  strictGrayFunctor_congr_map₃ _ _ (diagGrayAdjunction.left_triangle_components G) δ

end Papers.arxiv_2203_08783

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

public import Papers.arxiv_2203_08783.OplaxConeTwoCategory
public import Mathlib.CategoryTheory.Comma.Basic

/-!
# Oplax Limits, Concrete Limit in `Cat`, and Clingman–Moser Terminality Separation

Formalizes the oplax limit characterization, modification factorization, a concrete non-degenerate
oplax limit in `Cat` (comma categories over the walking arrow), and the Clingman–Moser
terminality separation from the end of Section 5 (*"Cones and Limits"*) of Edward Morehouse's
*"$2$-Categories from a Gray Perspective"* (`arXiv:2203.08783v1`, CC BY 4.0) under standard
Lean axioms.

## Source correspondence

- `content/parts/cones.tex` (Section 5, lines 1096–1323):
  oplax limit definition and vertex naturality (`IsOplaxLimit`, `conePostcompNaturalIso`, lines
  1102–1109); full/faithful and essential surjectivity unpacking (`isOplaxLimit_iff`, lines
  1110–1220); arbitrary modification factorization and componentwise 2-dimensional universal
  property (lines 1222–1310); concrete oplax limit in `Cat` (`commaOplaxCone`,
  `isOplaxLimit_commaOplaxCone`); terminality in `2Cone^f F` vs. oplax limits
  (`isTerminalInFactoringTwoCone_of_isOplaxLimit`, `clingman_moser_terminal_not_oplaxLimit`, lines
  1312–1321).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_08783

open CategoryTheory
open scoped CategoryTheory.Sesquicategory CategoryTheory.TwoCategory CategoryTheory.BoxCategory

universe u

/-! ## Oplax Limits, Equivalence Unpacking, and Modification Factorization -/

section OplaxLimits

variable {C D : TwoCat.{u}}

/-- The postcomposition functor `Δ (–) ≫ ω : (A ⟶ L) ⥤ (constTwoFunctor C A ⟶ F)` induced by an
oplax cone `ω : OplaxTwoCone F L` (`cones.tex`, lines 1102–1106). -/
@[expose] noncomputable def conePostcomp {F : C ⟶ D} {L : D} (ω : OplaxTwoCone F L) (A : D) :
    (A ⟶ L) ⥤ (constTwoFunctor C A ⟶ F) where
  obj f := constOplaxTwoTrans C f ≫ ω
  map μ := constTwoModification C μ ·₃ 𝟙 ω
  map_id f := TwoModification.hom_ext (fun X => by
    change ((constTwoModification C (𝟙 f) ·₃ 𝟙 ω).app X :
      f ≫ (ω.app X : L ⟶ F.obj X) ⟶ _) = 𝟙 _
    rw [cone_hComp₃_id_right_app, Sesquicategory.id_whiskerRight]; rfl)
  map_comp {f₁ f₂ f₃} μ ν := TwoModification.hom_ext (fun X => by
    change ((constTwoModification C (μ ≫ ν) ·₃ 𝟙 ω).app X :
      f₁ ≫ (ω.app X : L ⟶ F.obj X) ⟶ f₃ ≫ (ω.app X : L ⟶ F.obj X)) =
      ((constTwoModification C μ ·₃ 𝟙 ω).app X : f₁ ≫ (ω.app X : L ⟶ F.obj X) ⟶ _) ≫
      ((constTwoModification C ν ·₃ 𝟙 ω).app X : _ ⟶ f₃ ≫ (ω.app X : L ⟶ F.obj X))
    rw [cone_hComp₃_id_right_app, cone_hComp₃_id_right_app, cone_hComp₃_id_right_app]
    exact Sesquicategory.comp_whiskerRight μ ν (ω.app X : L ⟶ F.obj X))

@[simp]
theorem conePostcomp_obj {F : C ⟶ D} {L : D} (ω : OplaxTwoCone F L) (A : D) (f : A ⟶ L) :
    (conePostcomp ω A).obj f = constOplaxTwoTrans C f ≫ ω := by rfl

@[simp]
theorem conePostcomp_map {F : C ⟶ D} {L : D} (ω : OplaxTwoCone F L) (A : D)
    {f f' : A ⟶ L} (μ : f ⟶ f') :
    (conePostcomp ω A).map μ = constTwoModification C μ ·₃ 𝟙 ω := by rfl

/-- Left horizontal $3$-whiskering functor `(Δ h ≫ –) : (Δ A ⟶ F) ⥤ (Δ A' ⟶ F)`. -/
@[expose] noncomputable def coneWhiskerLeftFunctor {F : C ⟶ D} {A' A : D} (h : A' ⟶ A) :
    (constTwoFunctor C A ⟶ F) ⥤ (constTwoFunctor C A' ⟶ F) where
  obj α := constOplaxTwoTrans C h ≫ α
  map Γ := 𝟙 (constOplaxTwoTrans C h) ·₃ Γ
  map_id α := TwoModification.hom_ext (fun X => by
    change ((𝟙 (constOplaxTwoTrans C h) ·₃ 𝟙 α).app X :
      h ≫ (α.app X : A ⟶ F.obj X) ⟶ _) = 𝟙 _
    rw [cone_id_hComp₃_app, oplax_mod_id_app, Sesquicategory.whiskerLeft_id]; rfl)
  map_comp {α₁ α₂ α₃} Γ Δ := TwoModification.hom_ext (fun X => by
    let gX : (α₁.app X : A ⟶ F.obj X) ⟶ (α₂.app X : A ⟶ F.obj X) := Γ.app X
    let dX : (α₂.app X : A ⟶ F.obj X) ⟶ (α₃.app X : A ⟶ F.obj X) := Δ.app X
    change ((𝟙 (constOplaxTwoTrans C h) ·₃ (Γ ≫ Δ)).app X :
      h ≫ (α₁.app X : A ⟶ F.obj X) ⟶ h ≫ (α₃.app X : A ⟶ F.obj X)) =
      ((𝟙 (constOplaxTwoTrans C h) ·₃ Γ).app X : h ≫ (α₁.app X : A ⟶ F.obj X) ⟶ _) ≫
      ((𝟙 (constOplaxTwoTrans C h) ·₃ Δ).app X : _ ≫ _ ⟶ h ≫ (α₃.app X : A ⟶ F.obj X))
    rw [cone_id_hComp₃_app, cone_id_hComp₃_app, cone_id_hComp₃_app, oplax_mod_comp_app]
    exact Sesquicategory.whiskerLeft_comp h gX dX)

private lemma heq_comp {P : Type*} [Category P] {a₁ b₁ c₁ a₂ b₂ c₂ : P}
    {f₁ : a₁ ⟶ b₁} {g₁ : b₁ ⟶ c₁} {f₂ : a₂ ⟶ b₂} {g₂ : b₂ ⟶ c₂}
    (hf : HEq f₁ f₂) (hg : HEq g₁ g₂)
    (ha : a₁ = a₂ := by simp [oplax_trans_comp_app, constOplaxTwoTrans_app, Category.assoc])
    (hb : b₁ = b₂ := by simp [oplax_trans_comp_app, constOplaxTwoTrans_app, Category.assoc])
    (hc : c₁ = c₂ := by simp [oplax_trans_comp_app, constOplaxTwoTrans_app, Category.assoc]) :
    HEq (f₁ ≫ g₁) (f₂ ≫ g₂) := by
  cases ha; cases hb; cases hc; cases hf; cases hg; rfl

private lemma heq_mod_eqToHom_src {C D : TwoCat.{u}} {F G : C ⟶ D} {α β : F ⟶ G}
    (h : α = β) (X : C) : HEq ((eqToHom h).app X) (𝟙 (α.app X)) := by
  cases h; rw [eqToHom_refl, oplax_mod_id_app]

private lemma heq_mod_eqToHom_tgt {C D : TwoCat.{u}} {F G : C ⟶ D} {α β : F ⟶ G}
    (h : α = β) (X : C) : HEq ((eqToHom h).app X) (𝟙 (β.app X)) := by
  cases h; rw [eqToHom_refl, oplax_mod_id_app]

private lemma heq_eqToHom_conj {P : Type*} [Category P] {a' a b b' : P}
    (f : a ⟶ b) (ha : a' = a) (hb : b = b') : HEq (eqToHom ha ≫ f ≫ eqToHom hb) f := by
  cases ha; cases hb; simp

/-- Naturality of `conePostcomp ω` in the vertex `A : D` (`cones.tex`, line 1106): for every
`h : A' ⟶ A`, precomposition by `h` intertwines `conePostcomp ω A` and `conePostcomp ω A'` via a
strict natural isomorphism. -/
noncomputable def conePostcompNaturalIso {F : C ⟶ D} {L : D} (ω : OplaxTwoCone F L)
    {A' A : D} (h : A' ⟶ A) :
    Sesquicategory.whiskerLeftFunctor h ⋙ conePostcomp ω A' ≅
      conePostcomp ω A ⋙ coneWhiskerLeftFunctor h :=
  NatIso.ofComponents
    (fun f => eqToIso (by simp [conePostcomp, coneWhiskerLeftFunctor, Category.assoc]))
    (fun {f f'} μ => TwoModification.hom_ext (fun X => by
      have h1 : constOplaxTwoTrans C (h ≫ f) ≫ ω =
          constOplaxTwoTrans C h ≫ constOplaxTwoTrans C f ≫ ω := by
        rw [constOplaxTwoTrans_comp, Category.assoc]
      have h2 : constOplaxTwoTrans C (h ≫ f') ≫ ω =
          constOplaxTwoTrans C h ≫ constOplaxTwoTrans C f' ≫ ω := by
        rw [constOplaxTwoTrans_comp, Category.assoc]
      rw [oplax_mod_comp_app, oplax_mod_comp_app]
      refine eq_of_heq ?_
      have hL1 : HEq ((constTwoModification C (h ◁₂ μ) ·₃ 𝟙 ω).app X)
          ((h ◁₂ μ) ▷₂ (ω.app X : L ⟶ F.obj X)) :=
        heq_of_eq (cone_hComp₃_id_right_app (h ◁₂ μ) ω X)
      have hL2 : HEq ((eqToHom h2).app X) (𝟙 ((h ≫ f') ≫ (ω.app X : L ⟶ F.obj X))) :=
        (heq_mod_eqToHom_src h2 X).trans (by rw [oplax_trans_comp_app, constOplaxTwoTrans_app])
      have hL := (heq_comp hL1 hL2).trans (by rw [Category.comp_id])
      have hR1 : HEq ((eqToHom h1).app X) (𝟙 (h ≫ f ≫ (ω.app X : L ⟶ F.obj X))) :=
        (heq_mod_eqToHom_tgt h1 X).trans (by
          rw [oplax_trans_comp_app, oplax_trans_comp_app,
            constOplaxTwoTrans_app, constOplaxTwoTrans_app])
      have hR2 : HEq ((𝟙 (constOplaxTwoTrans C h) ·₃ (constTwoModification C μ ·₃ 𝟙 ω)).app X)
          (h ◁₂ (μ ▷₂ (ω.app X : L ⟶ F.obj X))) := by
        rw [cone_id_hComp₃_app, cone_hComp₃_id_right_app]; rfl
      have hR := (heq_comp hR1 hR2).trans (by rw [Category.id_comp])
      have hM : HEq ((h ◁₂ μ) ▷₂ (ω.app X : L ⟶ F.obj X))
          (h ◁₂ (μ ▷₂ (ω.app X : L ⟶ F.obj X))) := by
        rw [Sesquicategory.whisker_assoc]; exact heq_eqToHom_conj _ _ _
      exact hL.trans (hM.trans hR.symm)))

/-- An oplax cone `ω : OplaxTwoCone F L` is an **oplax limit** of `F : C ⟶ D` (`cones.tex`, lines
1102–1106) if for every vertex `A : D`, the postcomposition functor
`conePostcomp ω A : (A ⟶ L) ⥤ (constTwoFunctor C A ⟶ F)` is an equivalence of categories. -/
def IsOplaxLimit {F : C ⟶ D} {L : D} (ω : OplaxTwoCone F L) : Prop :=
  ∀ A : D, (conePostcomp ω A).IsEquivalence

@[simp]
theorem isOplaxLimit_def {F : C ⟶ D} {L : D} (ω : OplaxTwoCone F L) :
    IsOplaxLimit ω ↔ ∀ A : D, (conePostcomp ω A).IsEquivalence := by rfl

/-- Unpacking full-and-faithfulness of `conePostcomp ω A` (`cones.tex`, lines 1113–1165):
`(conePostcomp ω A).Full ∧ (conePostcomp ω A).Faithful` holds iff every modification
`ζ : Δ f ≫ ω ⟶ Δ f' ≫ ω` factors as `constTwoModification C μ ·₃ 𝟙 ω` for a unique `μ : f ⟶ f'`.
-/
theorem conePostcomp_fullyFaithful_iff {F : C ⟶ D} {L : D} (ω : OplaxTwoCone F L) (A : D) :
    ((conePostcomp ω A).Full ∧ (conePostcomp ω A).Faithful) ↔
      ∀ (f f' : A ⟶ L) (ζ : constOplaxTwoTrans C f ≫ ω ⟶ constOplaxTwoTrans C f' ≫ ω),
        ∃! μ : f ⟶ f', ζ = constTwoModification C μ ·₃ 𝟙 ω := by
  constructor
  · rintro ⟨hfull, hfaith⟩ f f' ζ
    obtain ⟨μ, hμ⟩ := hfull.map_surjective ζ
    exact ⟨μ, hμ.symm, fun μ' hμ' => hfaith.map_injective (hμ'.symm.trans hμ.symm)⟩
  · intro h
    refine ⟨⟨fun {f f'} ζ => ?_⟩, ⟨fun {f f' μ₁ μ₂} hEq => ?_⟩⟩
    · obtain ⟨μ, hμ, _⟩ := h f f' ζ; exact ⟨μ, hμ.symm⟩
    · obtain ⟨μ, _, huniq⟩ := h f f' ((conePostcomp ω A).map μ₁)
      exact (huniq μ₁ rfl).trans (huniq μ₂ hEq).symm

/-- Unpacking essential surjectivity of `conePostcomp ω A` (`cones.tex`, lines 1167–1220):
`(conePostcomp ω A).EssSurj` holds iff every oplax cone `(A, α)` admits a factoring cone morphism
`(f, φ) : (A, α) ⟶ (L, ω)` (`IsFactoringConeMorphism`). -/
theorem conePostcomp_essSurj_iff {F : C ⟶ D} {L : D} (ω : OplaxTwoCone F L) (A : D) :
    (conePostcomp ω A).EssSurj ↔
      ∀ (α : OplaxTwoCone F A),
        ∃ (m : OplaxConeMorphism ⟨A, α⟩ ⟨L, ω⟩), IsFactoringConeMorphism m := by
  constructor
  · intro hess α; obtain ⟨f, ⟨e⟩⟩ := hess.mem_essImage α
    exact ⟨⟨f, e.inv⟩, (isFactoringConeMorphism_iff _).mpr (inferInstance : IsIso e.inv)⟩
  · intro h; refine ⟨fun α => ?_⟩
    obtain ⟨m, hm⟩ := h α
    have : IsIso m.cell := (isFactoringConeMorphism_iff m).mp hm
    exact ⟨m.hom, ⟨(asIso m.cell).symm⟩⟩

/-- Complete algebraic unpacking of `IsOplaxLimit ω` (`cones.tex`, lines 1110–1220):
`IsOplaxLimit ω` holds iff for every `A : D`, modifications `Δ f ≫ ω ⟶ Δ f' ≫ ω` lift uniquely to
$2$-cells `f ⟶ f'` and every oplax cone `(A, α)` admits a factoring cone morphism to `(L, ω)`. -/
theorem isOplaxLimit_iff {F : C ⟶ D} {L : D} (ω : OplaxTwoCone F L) :
    IsOplaxLimit ω ↔
      ∀ A : D,
        (∀ (f f' : A ⟶ L) (ζ : constOplaxTwoTrans C f ≫ ω ⟶ constOplaxTwoTrans C f' ≫ ω),
          ∃! μ : f ⟶ f', ζ = constTwoModification C μ ·₃ 𝟙 ω) ∧
        (∀ (α : OplaxTwoCone F A),
          ∃ (m : OplaxConeMorphism ⟨A, α⟩ ⟨L, ω⟩), IsFactoringConeMorphism m) := by
  constructor
  · intro h A; have hEq := h A
    exact ⟨(conePostcomp_fullyFaithful_iff ω A).mp ⟨hEq.full, hEq.faithful⟩,
      (conePostcomp_essSurj_iff ω A).mp hEq.essSurj⟩
  · intro h A; obtain ⟨hff, hess⟩ := h A
    obtain ⟨hfull, hfaith⟩ := (conePostcomp_fullyFaithful_iff ω A).mpr hff
    exact { faithful := hfaith, full := hfull, essSurj := (conePostcomp_essSurj_iff ω A).mpr hess }

/-- **Arbitrary modification factorization theorem** (`cones.tex`, lines 1222–1278):
given an oplax limit `ω : OplaxTwoCone F L`, any two factoring cone morphisms
`m : (A, α) ⟶ (L, ω)` and `m' : (A, α') ⟶ (L, ω)` (`IsIso m.cell`, `IsIso m'.cell`), and any
modification `Γ : α ⟶ α'`, there is a unique $2$-cell `μ : m.hom ⟶ m'.hom` in `D` such that
`Γ = m.cell ≫ (constTwoModification C μ ·₃ 𝟙 ω) ≫ inv m'.cell`. -/
theorem isOplaxLimit_modification_factorization {F : C ⟶ D} {L : D} {ω : OplaxTwoCone F L}
    (hω : IsOplaxLimit ω) {A : D} {α α' : OplaxTwoCone F A}
    (m : OplaxConeMorphism ⟨A, α⟩ ⟨L, ω⟩) [IsIso m.cell]
    (m' : OplaxConeMorphism ⟨A, α'⟩ ⟨L, ω⟩) [IsIso m'.cell]
    (Γ : α ⟶ α') :
    ∃! μ : m.hom ⟶ m'.hom,
      Γ = m.cell ≫ (constTwoModification C μ ·₃ 𝟙 ω) ≫ inv m'.cell := by
  obtain ⟨μ, hμ, huniq⟩ := ((isOplaxLimit_iff ω).mp hω A).1 m.hom m'.hom (inv m.cell ≫ Γ ≫ m'.cell)
  refine ⟨μ, ?_, fun μ' hμ' => huniq μ' (by rw [hμ']; simp [Category.assoc])⟩
  calc Γ = (m.cell ≫ inv m.cell) ≫ Γ ≫ (m'.cell ≫ inv m'.cell) := by simp
    _ = m.cell ≫ (inv m.cell ≫ Γ ≫ m'.cell) ≫ inv m'.cell := by simp only [Category.assoc]
    _ = m.cell ≫ (constTwoModification C μ ·₃ 𝟙 ω) ≫ inv m'.cell := by rw [← hμ]

/-- **Componentwise two-dimensional universal property** (`cones.tex`, lines 1279–1310):
evaluating the unique factorization of `Γ : α ⟶ α'` at any object `X : C` yields
`Γ.app X = m.cell.app X ≫ (μ ·₂ 𝟙 (ω.app X)) ≫ (inv m'.cell).app X`. -/
theorem isOplaxLimit_modification_component_factorization {F : C ⟶ D} {L : D}
    {ω : OplaxTwoCone F L} {A : D} {α α' : OplaxTwoCone F A}
    (m : OplaxConeMorphism ⟨A, α⟩ ⟨L, ω⟩)
    (m' : OplaxConeMorphism ⟨A, α'⟩ ⟨L, ω⟩) [IsIso m'.cell]
    {Γ : α ⟶ α'} {μ : m.hom ⟶ m'.hom}
    (hfac : Γ = m.cell ≫ (constTwoModification C μ ·₃ 𝟙 ω) ≫ inv m'.cell) (X : C) :
    (Γ.app X : (α.app X : A ⟶ F.obj X) ⟶ (α'.app X : A ⟶ F.obj X)) =
      (m.cell.app X : (α.app X : A ⟶ F.obj X) ⟶ m.hom ≫ (ω.app X : L ⟶ F.obj X)) ≫
        (μ ·₂ 𝟙 (ω.app X : L ⟶ F.obj X)) ≫
        ((inv m'.cell).app X : m'.hom ≫ (ω.app X : L ⟶ F.obj X) ⟶ (α'.app X : A ⟶ F.obj X)) := by
  have h := congrArg (fun Δ => Δ.app X) hfac
  rw [oplax_mod_comp_app, oplax_mod_comp_app, TwoCat.hComp₃_twoCat_app,
    constTwoModification_app, oplax_mod_id_app] at h
  exact h

end OplaxLimits

/-! ## Concrete Non-Degenerate Oplax Limit in `Cat` (Comma Category) -/

section CatOplaxLimit

/-- The strict $2$-category `Cat.{0, 0}` as an object of `TwoCat.{1}`. -/
abbrev CatTwoCat : TwoCat.{1} := TwoCat.cat0

/-- The walking-arrow $2$-category in `TwoCat.{1}` (definitionally `TwoCat.walkArrowTwoCat.{1}`).
-/
abbrev walkArrowTwoCat₁ : TwoCat.{1} :=
  @TwoCat.mk TwoCat.WalkArrow.{1} TwoCat.instTwoCategoryWalkArrow.{1}

/-- Lift a small category `X : Type` into `CatTwoCat`. -/
@[expose] def catObj (X : Type) [Category.{0} X] : CatTwoCat :=
  TwoCategory.ULiftHom₂.up.{1, 1, 1} (Cat.of X)

/-- Underlying small category `Cat.{0, 0}` of an object `A : CatTwoCat`. -/
@[expose] def catDown (A : CatTwoCat) : Cat.{0, 0} := TwoCategory.ULiftHom₂.down.{1, 1, 1} A

/-- Underlying functor of a $1$-cell `f : A ⟶ B` in `CatTwoCat`. -/
@[expose] def catFun {A B : CatTwoCat} (f : A ⟶ B) : catDown A ⥤ catDown B := f.down.toFunctor

/-- Underlying natural transformation of a $2$-cell `α : f ⟶ g` in `CatTwoCat`. -/
@[expose] def catNT {A B : CatTwoCat} {f g : A ⟶ B} (α : f ⟶ g) : catFun f ⟶ catFun g :=
  α.down.toNatTrans

/-- Lift a functor `F : X ⥤ Y` into a $1$-cell `catObj X ⟶ catObj Y` in `CatTwoCat`. -/
@[expose] def catHom {X Y : Type} [Category.{0} X] [Category.{0} Y] (F : X ⥤ Y) :
    catObj X ⟶ catObj Y := ⟨F.toCatHom⟩

/-- Lift a natural transformation `η : F ⟶ G` into a $2$-cell `catHom F ⟶ catHom G`. -/
@[expose] def catHom₂ {X Y : Type} [Category.{0} X] [Category.{0} Y] {F G : X ⥤ Y}
    (η : F ⟶ G) : catHom F ⟶ catHom G := ⟨η.toCatHom₂⟩

private def catTwoCell {A B : CatTwoCat} {f g : A ⟶ B} (η : catFun f ⟶ catFun g) : f ⟶ g :=
  ⟨η.toCatHom₂⟩

private lemma cat0_comp_app {A B : CatTwoCat} {f g h : A ⟶ B} (α : f ⟶ g) (β : g ⟶ h)
    (x : catDown A) : (catNT (α ≫ β)).app x = (catNT α).app x ≫ (catNT β).app x := rfl

private lemma cat0_whiskerLeft_app {A B E : CatTwoCat} (f : A ⟶ B) {g g' : B ⟶ E} (β : g ⟶ g')
    (x : catDown A) : (catNT (f ◁₂ β)).app x = (catNT β).app ((catFun f).obj x) := rfl

private lemma cat0_whiskerRight_app {A B E : CatTwoCat} {f f' : A ⟶ B} (α : f ⟶ f') (g : B ⟶ E)
    (x : catDown A) : (catNT (α ▷₂ g)).app x = (catFun g).map ((catNT α).app x) := rfl

private lemma cat0_eqToHom_app {A B : CatTwoCat} {f g : A ⟶ B} (h : f = g) (x : catDown A) :
    (catNT (eqToHom h : f ⟶ g)).app x =
      eqToHom (congrArg (fun k : A ⟶ B => (catFun k).obj x) h) := by cases h; rfl

private lemma cat0_id₂_app {A B : CatTwoCat} (f : A ⟶ B) (x : catDown A) :
    (catNT (𝟙 f : f ⟶ f)).app x = 𝟙 ((catFun f).obj x) := rfl

private lemma cat0_id₁_obj {A : CatTwoCat} (x : catDown A) :
    (catFun (𝟙 A : A ⟶ A)).obj x = x := rfl

private lemma cat0_id₁_map {A : CatTwoCat} {x y : catDown A} (h : x ⟶ y) :
    (catFun (𝟙 A : A ⟶ A)).map h = h := rfl

private lemma cat0_hom₂_ext {A B : CatTwoCat} {f g : A ⟶ B} {α β : f ⟶ g}
    (h : ∀ x : catDown A, (catNT α).app x = (catNT β).app x) : α = β :=
  ULift.ext (Cat.Hom₂.ext (NatTrans.ext (funext h)))

private lemma cat0_isIso_of_natIso {A B : CatTwoCat} {f g : A ⟶ B}
    (e : catFun f ≅ catFun g) : IsIso (catTwoCell e.hom) :=
  ⟨⟨catTwoCell e.inv,
    cat0_hom₂_ext (fun x => e.hom_inv_id_app x),
    cat0_hom₂_ext (fun x => e.inv_hom_id_app x)⟩⟩

private lemma walkArrow1_eq (x : walkArrowTwoCat₁) :
    x = (⟨⟨false⟩⟩ : TwoCat.WalkArrow.{1}) ∨ x = (⟨⟨true⟩⟩ : TwoCat.WalkArrow.{1}) := by
  rcases x with ⟨⟨_ | _⟩⟩ <;> [exact Or.inl rfl; exact Or.inr rfl]

private def walkArrowCatObj (X Y : Type) [Category.{0} X] [Category.{0} Y] : Bool → CatTwoCat
  | false => catObj X
  | true => catObj Y

private def walkArrowCatMap {X Y : Type} [Category.{0} X] [Category.{0} Y] (Φ : X ⥤ Y) :
    {a b : Bool} → TwoCat.WalkArrowHom0 a b → (walkArrowCatObj X Y a ⟶ walkArrowCatObj X Y b)
  | false, false, .id false => 𝟙 (catObj X)
  | true, true, .id true => 𝟙 (catObj Y)
  | false, true, .step => ⟨Φ.toCatHom⟩

private lemma walkArrowCatMap_comp {X Y : Type} [Category.{0} X] [Category.{0} Y] (Φ : X ⥤ Y) :
    ∀ {a b c : Bool} (f : TwoCat.WalkArrowHom0 a b) (g : TwoCat.WalkArrowHom0 b c),
      walkArrowCatMap Φ (TwoCat.walkArrowComp f g) =
        walkArrowCatMap Φ f ≫ walkArrowCatMap Φ g
  | false, false, false, .id false, .id false => (Category.id_comp _).symm
  | false, false, true, .id false, .step => (Category.id_comp _).symm
  | false, true, true, .step, .id true => (Category.comp_id _).symm
  | true, true, true, .id true, .id true => (Category.id_comp _).symm

/-- Strict $2$-functor `walkArrowTwoCat₁ ⟶ CatTwoCat` representing an arrow `Φ : X ⥤ Y`. -/
def walkArrowToCat {X Y : Type} [Category.{0} X] [Category.{0} Y] (Φ : X ⥤ Y) :
    walkArrowTwoCat₁ ⟶ CatTwoCat where
  obj a := walkArrowCatObj X Y a.toBool.down
  map f := walkArrowCatMap Φ f.down
  map₂ η := eqToHom (congrArg (fun p => walkArrowCatMap Φ p.down) η.down.down)
  map_id a := by rcases a with ⟨⟨_ | _⟩⟩ <;> rfl
  map_comp f g := walkArrowCatMap_comp Φ f.down g.down
  map₂_id _ := by simp
  map₂_comp η₁ η₂ := by rcases η₁ with ⟨⟨h₁⟩⟩; rcases η₂ with ⟨⟨h₂⟩⟩; subst h₁ h₂; simp
  map₂_whiskerLeft := @fun _ _ _ f g g' η => by
    rcases η with ⟨⟨h⟩⟩; subst h
    rw [eqToHom_refl, eqToHom_refl, Sesquicategory.whiskerLeft_id, Category.id_comp,
      eqToHom_trans, eqToHom_refl]
  map₂_whiskerRight := @fun _ _ _ f f' η g => by
    rcases η with ⟨⟨h⟩⟩; subst h
    rw [eqToHom_refl, eqToHom_refl, Sesquicategory.id_whiskerRight, Category.id_comp,
      eqToHom_trans, eqToHom_refl]

private def commaConeApp0 {X Y : Type} [Category.{0} X] [Category.{0} Y] (Φ : X ⥤ Y) :
    (b : Bool) → (catObj (Comma (𝟭 Y) Φ) ⟶ walkArrowCatObj X Y b)
  | false => catHom (Comma.snd (𝟭 Y) Φ)
  | true => catHom (Comma.fst (𝟭 Y) Φ)

private def commaConeNat0 {X Y : Type} [Category.{0} X] [Category.{0} Y] (Φ : X ⥤ Y) :
    {a b : Bool} → (p : TwoCat.WalkArrowHom0 a b) →
      (𝟙 (catObj (Comma (𝟭 Y) Φ)) ≫ commaConeApp0 Φ b ⟶
        commaConeApp0 Φ a ≫ walkArrowCatMap Φ p)
  | false, false, .id false => 𝟙 _
  | true, true, .id true => 𝟙 _
  | false, true, .step =>
    ⟨NatTrans.toCatHom₂ { app := fun c => c.hom, naturality := fun _ _ u => u.w }⟩

private lemma oplax_nat_naturality_id {C D : TwoCat.{u}} {F G : C ⟶ D}
    {a b : C} (f : a ⟶ b) (αa : F.obj a ⟶ G.obj a) (αb : F.obj b ⟶ G.obj b)
    (nat : F.map f ≫ αb ⟶ αa ≫ G.map f) :
    F.map₂ (𝟙 f) ▷₂ αb ≫ nat = nat ≫ αa ◁₂ G.map₂ (𝟙 f) := by
  rw [F.map₂_id, G.map₂_id, Sesquicategory.id_whiskerRight, Sesquicategory.whiskerLeft_id,
    Category.id_comp, Category.comp_id]

private lemma heq_comp_of_heq {C : Type*} [Category C] {a b c a' b' c' : C}
    (ha : a = a') (hb : b = b') (hc : c = c')
    {f : a ⟶ b} {g : b ⟶ c} {f' : a' ⟶ b'} {g' : b' ⟶ c'}
    (hf : HEq f f') (hg : HEq g g') : HEq (f ≫ g) (f' ≫ g') := by
  cases ha; cases hb; cases hc; cases hf; cases hg; rfl

private lemma catFun_map_id_heq {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {a b : C} (hab : a = b) {f : a ⟶ b} (hf : HEq f (𝟙 a)) :
    HEq (F.map f) (𝟙 (F.obj a)) := by
  cases hab; cases hf; simp

private lemma cat0_comp5_eq {A B : CatTwoCat}
    {f₁ f₂ f₃ f₄ f₅ f₆ : A ⟶ B}
    (e₁ : f₁ = f₂) (c₂ : f₂ ⟶ f₃) (e₃ : f₃ = f₄) (c₄ : f₄ ⟶ f₅) (e₅ : f₅ = f₆)
    (u : catDown A) {l : (catFun f₁).obj u ⟶ (catFun f₆).obj u}
    {x₁ x₂ x₃ : catDown B} (hx₁ : (catFun f₁).obj u = x₁) (hx₃ : (catFun f₃).obj u = x₂)
    (hx₅ : (catFun f₆).obj u = x₃) {m₂ : x₁ ⟶ x₂} {m₄ : x₂ ⟶ x₃}
    (hl : HEq l (m₂ ≫ m₄)) (hm₂ : HEq ((catNT c₂).app u) m₂) (hm₄ : HEq ((catNT c₄).app u) m₄) :
    l = (catNT (eqToHom e₁ ≫ c₂ ≫ eqToHom e₃ ≫ c₄ ≫ eqToHom e₅)).app u := by
  cases e₁; cases e₃; cases e₅; cases hx₁; cases hx₃; cases hx₅
  have h1 : HEq ((catNT c₂).app u ≫ 𝟙 _ ≫ (catNT c₄).app u ≫ 𝟙 _) (m₂ ≫ m₄) := by
    simp only [Category.id_comp, Category.comp_id]
    exact heq_comp_of_heq rfl rfl rfl hm₂ hm₄
  have h2 : (catNT (eqToHom rfl ≫ c₂ ≫ eqToHom rfl ≫ c₄ ≫ eqToHom rfl)).app u =
      (catNT c₂).app u ≫ 𝟙 _ ≫ (catNT c₄).app u ≫ 𝟙 _ := by
    rw [eqToHom_refl, eqToHom_refl, eqToHom_refl]
    simp only [cat0_comp_app, Category.id_comp, Category.comp_id]
  exact eq_of_heq (hl.trans (h1.symm.trans (heq_of_eq h2.symm)))

/-- The canonical oplax cone over `walkArrowToCat Φ` with vertex `Comma (𝟭 Y) Φ` (`cones.tex`,
Section 5): projections `Comma.fst (𝟭 Y) Φ` (`true`) and `Comma.snd (𝟭 Y) Φ` (`false`), with
arrow $2$-cell `(c ↦ c.hom)` at `step`. -/
def commaOplaxCone {X Y : Type} [Category.{0} X] [Category.{0} Y] (Φ : X ⥤ Y) :
    OplaxTwoCone (walkArrowToCat Φ) (catObj (Comma (𝟭 Y) Φ)) where
  app a := commaConeApp0 Φ a.toBool.down
  nat p := commaConeNat0 Φ p.down
  nat_naturality := @fun a b f _ φ => by
    rcases φ with ⟨⟨h⟩⟩; subst h
    rw [show (⟨⟨rfl⟩⟩ : f ⟶ f) = 𝟙 f from rfl]
    exact oplax_nat_naturality_id (F := constTwoFunctor walkArrowTwoCat₁ (catObj (Comma (𝟭 Y) Φ)))
      (G := walkArrowToCat Φ) f (commaConeApp0 Φ a.toBool.down) (commaConeApp0 Φ b.toBool.down)
      (commaConeNat0 Φ f.down)
  nat_id a := by rcases a with ⟨⟨_ | _⟩⟩ <;> rfl
  nat_comp {a b c} f g := by
    apply cat0_hom₂_ext; intro u
    rcases a with ⟨⟨_ | _⟩⟩ <;> rcases b with ⟨⟨_ | _⟩⟩ <;> rcases c with ⟨⟨_ | _⟩⟩ <;>
      rcases f with ⟨f⟩ <;> rcases g with ⟨g⟩ <;> cases f <;> cases g
    · exact cat0_comp5_eq _ _ _ _ _ u rfl rfl rfl (m₂ := 𝟙 _) (m₄ := 𝟙 _)
        (by exact heq_of_eq (Category.id_comp _).symm)
        (by exact heq_of_eq rfl)
        (by erw [cat0_whiskerRight_app]; exact catFun_map_id_heq _ rfl (by exact heq_of_eq rfl))
    · exact cat0_comp5_eq _ _ _ _ _ u rfl rfl rfl
        (m₂ := (catNT (commaConeNat0 Φ .step)).app u) (m₄ := 𝟙 _)
        (by exact heq_of_eq (Category.comp_id _).symm)
        (by exact heq_of_eq rfl)
        (by erw [cat0_whiskerRight_app]; exact catFun_map_id_heq _ rfl (by exact heq_of_eq rfl))
    · exact cat0_comp5_eq _ _ _ _ _ u rfl rfl rfl
        (m₂ := 𝟙 _) (m₄ := (catNT (commaConeNat0 Φ .step)).app u)
        (by exact heq_of_eq (Category.id_comp _).symm)
        (by exact heq_of_eq rfl)
        (by exact heq_of_eq rfl)
    · exact cat0_comp5_eq _ _ _ _ _ u rfl rfl rfl (m₂ := 𝟙 _) (m₄ := 𝟙 _)
        (by exact heq_of_eq (Category.id_comp _).symm)
        (by exact heq_of_eq rfl)
        (by erw [cat0_whiskerRight_app]; exact catFun_map_id_heq _ rfl (by exact heq_of_eq rfl))

private lemma heq_cat0_comp5 {A B : CatTwoCat}
    {f₁ f₂ f₃ f₄ f₅ f₆ : A ⟶ B}
    (e₁ : f₁ = f₂) (c₂ : f₂ ⟶ f₃) (e₃ : f₃ = f₄) (c₄ : f₄ ⟶ f₅) (e₅ : f₅ = f₆)
    (u : catDown A) {x₁ x₂ x₃ : catDown B}
    (hx₁ : (catFun f₂).obj u = x₁) (hx₃ : (catFun f₃).obj u = x₂) (hx₅ : (catFun f₅).obj u = x₃)
    {m₂ : x₁ ⟶ x₂} {m₄ : x₂ ⟶ x₃}
    (hm₂ : HEq ((catNT c₂).app u) m₂) (hm₄ : HEq ((catNT c₄).app u) m₄) :
    HEq ((catNT (eqToHom e₁ ≫ c₂ ≫ eqToHom e₃ ≫ c₄ ≫ eqToHom e₅)).app u) (m₂ ≫ m₄) := by
  cases e₁; cases e₃; cases e₅; cases hx₁; cases hx₃; cases hx₅
  simp only [eqToHom_refl, cat0_comp_app, Category.id_comp, Category.comp_id]
  exact heq_comp_of_heq rfl rfl rfl hm₂ hm₄

private lemma const_commaCone_nat_step_app {X Y : Type} [Category.{0} X] [Category.{0} Y]
    (Φ : X ⥤ Y) {A : CatTwoCat} (f : A ⟶ catObj (Comma (𝟭 Y) Φ)) (a : catDown A) :
    (catNT ((constOplaxTwoTrans walkArrowTwoCat₁ f ≫ commaOplaxCone Φ).nat
        (⟨.step⟩ : (⟨⟨false⟩⟩ : walkArrowTwoCat₁) ⟶ ⟨⟨true⟩⟩))).app a =
      ((catFun f).obj a).hom := by
  let pt0 : walkArrowTwoCat₁ := ⟨⟨false⟩⟩
  let pt1 : walkArrowTwoCat₁ := ⟨⟨true⟩⟩
  have hv := OplaxTwoTrans.vcomp_nat (constOplaxTwoTrans walkArrowTwoCat₁ f)
    (commaOplaxCone Φ) (⟨.step⟩ : pt0 ⟶ pt1)
  have hv' := congrArg (fun γ => (catNT γ).app a) hv
  have hm2 : HEq ((catNT ((constOplaxTwoTrans walkArrowTwoCat₁ f).nat
      (⟨.step⟩ : pt0 ⟶ pt1) ▷₂ (commaOplaxCone Φ).app pt1)).app a)
      (𝟙 ((catFun (f ≫ (commaOplaxCone Φ).app pt1)).obj a)) := by
    erw [cat0_whiskerRight_app]
    have hn : (catNT ((constOplaxTwoTrans walkArrowTwoCat₁ f).nat
        (⟨.step⟩ : pt0 ⟶ pt1))).app a = 𝟙 ((catFun f).obj a) :=
      (cat0_eqToHom_app ((Category.id_comp f).trans (Category.comp_id f).symm) a).trans
        (eqToHom_refl _ _)
    exact catFun_map_id_heq _ rfl (heq_of_eq hn)
  have hm4 : HEq ((catNT ((constOplaxTwoTrans walkArrowTwoCat₁ f).app pt0 ◁₂
      (commaOplaxCone Φ).nat (⟨.step⟩ : pt0 ⟶ pt1))).app a)
      (((catFun f).obj a).hom) := by
    erw [cat0_whiskerLeft_app]
    have hg : (catFun ((constOplaxTwoTrans walkArrowTwoCat₁ f).app pt0)).obj a =
        (catFun f).obj a :=
      congrArg (fun k => (catFun k).obj a) (constOplaxTwoTrans_app _ _ _)
    change HEq ((catNT (commaConeNat0 Φ .step)).app
      ((catFun ((constOplaxTwoTrans walkArrowTwoCat₁ f).app pt0)).obj a)) _
    rw [hg]; rfl
  refine eq_of_heq ((heq_of_eq hv').trans (HEq.trans
    (b := 𝟙 ((catFun (f ≫ (commaOplaxCone Φ).app pt1)).obj a) ≫ ((catFun f).obj a).hom)
    ?_ (heq_of_eq (Category.id_comp _))))
  apply heq_cat0_comp5 (m₂ := 𝟙 ((catFun (f ≫ (commaOplaxCone Φ).app pt1)).obj a))
    (m₄ := ((catFun f).obj a).hom)
  · change (catFun ((𝟙 A ≫ (constOplaxTwoTrans walkArrowTwoCat₁ f).app pt1) ≫
      (commaOplaxCone Φ).app pt1)).obj a = _
    rw [constOplaxTwoTrans_app]; rfl
  · change (catFun (((constOplaxTwoTrans walkArrowTwoCat₁ f).app pt0 ≫ 𝟙 _) ≫
      (commaOplaxCone Φ).app pt1)).obj a = _
    rw [constOplaxTwoTrans_app]; rfl
  · change (catFun ((constOplaxTwoTrans walkArrowTwoCat₁ f).app pt0 ≫
      ((commaOplaxCone Φ).app pt0 ≫ (walkArrowToCat Φ).map (⟨.step⟩ : pt0 ⟶ pt1)))).obj a = _
    rw [constOplaxTwoTrans_app]; rfl
  · exact hm2
  · exact hm4

private def oplaxConeToCommaFunctor {X Y : Type} [Category.{0} X] [Category.{0} Y] (Φ : X ⥤ Y)
    {A : CatTwoCat} (α : OplaxTwoCone (walkArrowToCat Φ) A) : catDown A ⥤ Comma (𝟭 Y) Φ where
  obj a :=
    ⟨(catFun (α.app (⟨⟨true⟩⟩ : walkArrowTwoCat₁))).obj a,
      (catFun (α.app (⟨⟨false⟩⟩ : walkArrowTwoCat₁))).obj a,
      (catNT (α.nat (⟨.step⟩ : (⟨⟨false⟩⟩ : walkArrowTwoCat₁) ⟶ ⟨⟨true⟩⟩))).app a⟩
  map {_ _} u :=
    ⟨(catFun (α.app (⟨⟨true⟩⟩ : walkArrowTwoCat₁))).map u,
      (catFun (α.app (⟨⟨false⟩⟩ : walkArrowTwoCat₁))).map u,
      (catNT (α.nat (⟨.step⟩ :
        (⟨⟨false⟩⟩ : walkArrowTwoCat₁) ⟶ ⟨⟨true⟩⟩))).naturality u⟩
  map_id a := CommaMorphism.ext (Functor.map_id _ a) (Functor.map_id _ a)
  map_comp u v := CommaMorphism.ext (Functor.map_comp _ u v) (Functor.map_comp _ u v)

private lemma eqToHom_id_heq {C : Type*} [Category C] {a b : C} (h : a = b) :
    HEq (eqToHom h) (𝟙 a) := by cases h; rfl

private lemma id_heq_of_eq {C : Type*} [Category C] {a b : C} (h : a = b) :
    HEq (𝟙 a) (𝟙 b) := by cases h; rfl

private lemma comp_eqToHom_heq_id {C : Type*} [Category C] {x y z : C}
    {u : x ⟶ y} (h : y = z) (hxy : x = y) (hu : HEq u (𝟙 x)) :
    HEq (u ≫ eqToHom h) (𝟙 x) := by
  cases h; cases hxy; cases hu; simp

private lemma eqToHom_comp_map_heq_id {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {x : D} {a b : C} {u : x ⟶ F.obj a} {v : a ⟶ b}
    (hab : a = b) (hx : x = F.obj a) (hu : HEq u (𝟙 x)) (hv : HEq v (𝟙 a)) :
    HEq (u ≫ F.map v) (𝟙 x) := by
  cases hab; cases hx; cases hu; cases hv; simp

private lemma map_id_heq {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {a : C} {f : a ⟶ a} (hf : f = 𝟙 a) :
    HEq (F.map f) (𝟙 (F.obj a)) := by
  rw [hf, Functor.map_id]

private lemma id_comp_eq_comp_id_of_eq {C : Type*} [Category C] {a a' b b' : C}
    {i₁ : a ⟶ a'} {f₁ : a' ⟶ b} {f₂ : a ⟶ b'} {i₂ : b' ⟶ b}
    (ha : a = a') (hb : b' = b) (hi₁ : HEq i₁ (𝟙 a)) (hi₂ : HEq i₂ (𝟙 b)) (hf : HEq f₁ f₂) :
    i₁ ≫ f₁ = f₂ ≫ i₂ := by
  cases ha; cases hb; cases hi₁; cases hi₂; cases hf; simp

/-- **Comma category universal property in `TwoCat.cat0`**: for any functor `Φ : X ⥤ Y`,
`commaOplaxCone Φ` is an oplax limit of `walkArrowToCat Φ` in `CatTwoCat`. -/
theorem isOplaxLimit_commaOplaxCone {X Y : Type} [Category.{0} X] [Category.{0} Y] (Φ : X ⥤ Y) :
    IsOplaxLimit (commaOplaxCone Φ) := by
  classical
  rw [isOplaxLimit_iff]; intro A
  let pt0 : walkArrowTwoCat₁ := ⟨⟨false⟩⟩
  let pt1 : walkArrowTwoCat₁ := ⟨⟨true⟩⟩
  have ptEq : ∀ x : walkArrowTwoCat₁, x = pt0 ∨ x = pt1 := walkArrow1_eq
  refine ⟨fun f f' ζ => ?_, fun α => ?_⟩
  · let F := catFun f; let F' := catFun f'
    let η0 := catNT (ζ.app pt0); let η1 := catNT (ζ.app pt1)
    have hstep := congrArg (fun γ => (catNT γ).app) (ζ.nat (⟨.step⟩ : pt0 ⟶ pt1))
    let μNat : F ⟶ F' :=
      { app := fun a => ⟨η1.app a, η0.app a, by
          have ha := congrFun hstep a
          have hl : (catNT ((constTwoFunctor walkArrowTwoCat₁ A).map (⟨.step⟩ : pt0 ⟶ pt1) ◁₂
              ζ.app pt1)).app a = η1.app a := rfl
          have hr : (catNT (ζ.app pt0 ▷₂ (walkArrowToCat Φ).map (⟨.step⟩ : pt0 ⟶ pt1))).app a =
              Φ.map (η0.app a) := rfl
          have hL := congrArg₂ (· ≫ ·) hl (const_commaCone_nat_step_app Φ f' a)
          have hR := congrArg₂ (· ≫ ·) (const_commaCone_nat_step_app Φ f a) hr
          exact hL.symm.trans (ha.trans hR)⟩
        naturality := fun _ _ u => CommaMorphism.ext (η1.naturality u) (η0.naturality u) }
    let μ : f ⟶ f' := ⟨μNat.toCatHom₂⟩
    refine ⟨μ, ?_, fun μ' hμ' => ?_⟩
    · apply TwoModification.hom_ext; intro x
      rcases ptEq x with rfl | rfl <;>
        · apply cat0_hom₂_ext; intro a
          exact (congrArg (fun γ => (catNT γ).app a)
            (cone_hComp₃_id_right_app μ (commaOplaxCone Φ) _)).symm
    · apply cat0_hom₂_ext; intro a; apply CommaMorphism.ext
      · have h1 := congrArg (fun Γ => (catNT (Γ.app pt1)).app a) hμ'
        have h2 := congrArg (fun γ => (catNT γ).app a)
          (cone_hComp₃_id_right_app μ' (commaOplaxCone Φ) pt1)
        exact (h1.trans h2).symm
      · have h1 := congrArg (fun Γ => (catNT (Γ.app pt0)).app a) hμ'
        have h2 := congrArg (fun γ => (catNT γ).app a)
          (cone_hComp₃_id_right_app μ' (commaOplaxCone Φ) pt0)
        exact (h1.trans h2).symm
  · let f : A ⟶ catObj (Comma (𝟭 Y) Φ) := ⟨(oplaxConeToCommaFunctor Φ α).toCatHom⟩
    let app0 : α.app pt0 ⟶ (constOplaxTwoTrans walkArrowTwoCat₁ f ≫ commaOplaxCone Φ).app pt0 :=
      catTwoCell
        { app := fun a => 𝟙 ((catFun (α.app pt0)).obj a)
          naturality := fun _ _ _ => by
            change (catFun (α.app pt0)).map _ ≫ 𝟙 _ = 𝟙 _ ≫ (catFun (α.app pt0)).map _
            simp }
    let app1 : α.app pt1 ⟶ (constOplaxTwoTrans walkArrowTwoCat₁ f ≫ commaOplaxCone Φ).app pt1 :=
      catTwoCell
        { app := fun a => 𝟙 ((catFun (α.app pt1)).obj a)
          naturality := fun _ _ _ => by
            change (catFun (α.app pt1)).map _ ≫ 𝟙 _ = 𝟙 _ ≫ (catFun (α.app pt1)).map _
            simp }
    let φApp : (x : walkArrowTwoCat₁) →
        α.app x ⟶ (constOplaxTwoTrans walkArrowTwoCat₁ f ≫ commaOplaxCone Φ).app x
      | ⟨⟨false⟩⟩ => app0
      | ⟨⟨true⟩⟩ => app1
    let φ : α ⟶ constOplaxTwoTrans walkArrowTwoCat₁ f ≫ commaOplaxCone Φ :=
      { app := φApp
        nat := fun {x y} p => by
          rcases ptEq x with rfl | rfl <;> rcases ptEq y with rfl | rfl <;>
            rcases p with ⟨p⟩ <;> cases p
          · rw [show (⟨.id false⟩ : pt0 ⟶ pt0) = 𝟙 pt0 from rfl, α.nat_id,
              (constOplaxTwoTrans walkArrowTwoCat₁ f ≫ commaOplaxCone Φ).nat_id]
            apply cat0_hom₂_ext; intro a
            rw [cat0_comp_app, cat0_whiskerLeft_app, cat0_eqToHom_app]
            conv_rhs => rw [cat0_comp_app, cat0_eqToHom_app, cat0_whiskerRight_app]
            exact eq_of_heq
              (((comp_eqToHom_heq_id _ rfl (by exact heq_of_eq rfl)).trans
                (id_heq_of_eq rfl)).trans
                (eqToHom_comp_map_heq_id (catFun ((walkArrowToCat Φ).map (𝟙 pt0)))
                  (a := (catFun (α.app pt0)).obj a) rfl rfl (eqToHom_id_heq _)
                  (by exact heq_of_eq rfl)).symm)
          · apply cat0_hom₂_ext; intro a
            rw [cat0_comp_app, cat0_comp_app, cat0_whiskerLeft_app, cat0_whiskerRight_app,
              const_commaCone_nat_step_app]
            exact id_comp_eq_comp_id_of_eq rfl rfl (by exact heq_of_eq rfl)
              (map_id_heq _ rfl) HEq.rfl
          · rw [show (⟨.id true⟩ : pt1 ⟶ pt1) = 𝟙 pt1 from rfl, α.nat_id,
              (constOplaxTwoTrans walkArrowTwoCat₁ f ≫ commaOplaxCone Φ).nat_id]
            apply cat0_hom₂_ext; intro a
            rw [cat0_comp_app, cat0_whiskerLeft_app, cat0_eqToHom_app]
            conv_rhs => rw [cat0_comp_app, cat0_eqToHom_app, cat0_whiskerRight_app]
            exact eq_of_heq
              (((comp_eqToHom_heq_id _ rfl (by exact heq_of_eq rfl)).trans
                (id_heq_of_eq rfl)).trans
                (eqToHom_comp_map_heq_id (catFun ((walkArrowToCat Φ).map (𝟙 pt1)))
                  (a := (catFun (α.app pt1)).obj a) rfl rfl (eqToHom_id_heq _)
                  (by exact heq_of_eq rfl)).symm) }
    refine ⟨⟨f, φ⟩, ?_⟩
    rw [isFactoringConeMorphism_iff]
    refine TwoModification.isIso_of_isIso_app φ (fun x => ?_)
    rcases ptEq x with rfl | rfl
    · exact cat0_isIso_of_natIso (Iso.refl _)
    · exact cat0_isIso_of_natIso (Iso.refl _)

/-- Non-degeneracy of the concrete oplax limit in `CatTwoCat`: taking `Φ := 𝟭 TwoCat.WalkArrow.{0}`
gives an oplax limit cone whose vertex `Comma (𝟭 _) (𝟭 _)` and hom-category admit distinct
$1$-cells `f₀ ≠ f₁` and a non-identity, non-invertible $2$-cell `μ : f₀ ⟶ f₁` with
`IsEmpty (f₁ ⟶ f₀)`. -/
theorem commaOplaxCone_nondegenerate :
    let X := TwoCat.WalkArrow.{0}
    let Φ := 𝟭 X
    IsOplaxLimit (commaOplaxCone Φ) ∧
      ∃ (A : CatTwoCat) (f₀ f₁ : A ⟶ catObj (Comma (𝟭 X) Φ)),
        f₀ ≠ f₁ ∧ Nonempty (f₀ ⟶ f₁) ∧ IsEmpty (f₁ ⟶ f₀) := by
  let X := TwoCat.WalkArrow.{0}; let Φ := 𝟭 X
  refine ⟨isOplaxLimit_commaOplaxCone Φ, catObj (Discrete PUnit.{1}), ?_⟩
  let c₀ : Comma (𝟭 X) Φ := ⟨⟨⟨false⟩⟩, ⟨⟨false⟩⟩, ⟨.id false⟩⟩
  let c₁ : Comma (𝟭 X) Φ := ⟨⟨⟨false⟩⟩, ⟨⟨true⟩⟩, ⟨.step⟩⟩
  let f₀ : catObj (Discrete PUnit.{1}) ⟶ catObj (Comma (𝟭 X) Φ) :=
    catHom ((Functor.const (Discrete PUnit.{1})).obj c₀)
  let f₁ : catObj (Discrete PUnit.{1}) ⟶ catObj (Comma (𝟭 X) Φ) :=
    catHom ((Functor.const (Discrete PUnit.{1})).obj c₁)
  refine ⟨f₀, f₁, ?_, ?_, ?_⟩
  · intro heq
    have h := congrArg (fun k : catObj (Discrete PUnit.{1}) ⟶ catObj (Comma (𝟭 X) Φ) =>
      (k.down.toFunctor.obj ⟨PUnit.unit⟩).right.toBool.down) heq
    cases h
  · let u : c₀ ⟶ c₁ := ⟨⟨.id false⟩, ⟨.step⟩, rfl⟩
    exact ⟨catHom₂ { app := fun _ => u, naturality := fun _ _ _ => by simp }⟩
  · refine ⟨fun η => ?_⟩
    exact nomatch (η.down.toNatTrans.app ⟨PUnit.unit⟩).right.down

end CatOplaxLimit

/-! ## Clingman–Moser Terminality Separation (`cones.tex`, lines 1312–1321) -/

section ClingmanMoser

/-- A factoring oplax cone `ω : FactoringBundledOplaxCone F` is **terminal in `2Cone^f F`**
(`cones.tex`, lines 1313–1316) if for every factoring oplax cone `α : FactoringBundledOplaxCone F`,
the hom-category `α ⟶ ω` in `2Cone^f F` is equivalent to `Discrete PUnit.{1}`. -/
def IsTerminalInFactoringTwoCone {C D : TwoCat.{u}} {F : C ⟶ D}
    (ω : FactoringBundledOplaxCone F) : Prop :=
  ∀ α : FactoringBundledOplaxCone F, Nonempty ((α ⟶ ω) ≌ Discrete PUnit.{1})

@[simp]
theorem isTerminalInFactoringTwoCone_def {C D : TwoCat.{u}} {F : C ⟶ D}
    (ω : FactoringBundledOplaxCone F) :
    IsTerminalInFactoringTwoCone ω ↔
      ∀ α : FactoringBundledOplaxCone F, Nonempty ((α ⟶ ω) ≌ Discrete PUnit.{1}) := by rfl

private noncomputable def equivDiscretePUnitOfUniqueHom (H : Type*) [Category H] [Nonempty H]
    (hu : ∀ x y : H, Nonempty (x ⟶ y) ∧ Subsingleton (x ⟶ y)) : H ≌ Discrete PUnit.{1} where
  functor := { obj := fun _ => ⟨PUnit.unit⟩, map := fun _ => 𝟙 _ }
  inverse := { obj := fun _ => Classical.arbitrary H, map := fun _ => 𝟙 _ }
  unitIso := NatIso.ofComponents
    (fun x =>
      { hom := Classical.choice (hu x (Classical.arbitrary H)).1
        inv := Classical.choice (hu (Classical.arbitrary H) x).1
        hom_inv_id := (hu x x).2.elim _ _
        inv_hom_id := (hu _ _).2.elim _ _ })
    (fun {x _} _ => (hu x _).2.elim _ _)
  counitIso := NatIso.ofComponents (fun ⟨⟨⟩⟩ => Iso.refl _)
    (fun {x y} _ => by rcases x with ⟨⟨⟩⟩; rcases y with ⟨⟨⟩⟩; simp)
  functor_unitIso_comp _ := rfl

/-- Every oplax limit cone `ω : FactoringBundledOplaxCone F` is terminal in `2Cone^f F`
(`cones.tex`, lines 1312–1316). -/
theorem isTerminalInFactoringTwoCone_of_isOplaxLimit {C D : TwoCat.{u}} {F : C ⟶ D}
    (ω : FactoringBundledOplaxCone F) (hω : IsOplaxLimit ω.toCone.cone) :
    IsTerminalInFactoringTwoCone ω := by
  intro α
  let hA := hω α.toCone.pt
  obtain ⟨f₀, ⟨e₀⟩⟩ := hA.essSurj.mem_essImage α.toCone.cone
  have he₀ : IsIso e₀.inv := inferInstance
  have : Nonempty (α ⟶ ω) := ⟨⟨⟨f₀, e₀.inv⟩, (isFactoringConeMorphism_iff _).mpr he₀⟩⟩
  refine ⟨equivDiscretePUnitOfUniqueHom (α ⟶ ω) (fun m₁ m₂ => ⟨?_, ⟨fun ν₁ ν₂ => ?_⟩⟩)⟩
  · have hm₁ : IsIso m₁.toMorphism.cell := (isFactoringConeMorphism_iff _).mp m₁.isFactoring
    obtain ⟨μ₀, hμ₀⟩ := hA.full.map_surjective
      (@inv _ _ _ _ m₁.toMorphism.cell hm₁ ≫ m₂.toMorphism.cell)
    have hμ0' : constTwoModification C μ₀ ·₃ 𝟙 ω.toCone.cone =
        @inv _ _ _ _ m₁.toMorphism.cell hm₁ ≫ m₂.toMorphism.cell := hμ₀
    exact ⟨⟨μ₀, by
      rw [hμ0', ← Category.assoc, @IsIso.hom_inv_id _ _ _ _ m₁.toMorphism.cell hm₁,
        Category.id_comp]⟩⟩
  · refine oplaxConeCell_ext (hA.faithful.map_injective ?_)
    have hm₁ : IsIso m₁.toMorphism.cell := (isFactoringConeMorphism_iff _).mp m₁.isFactoring
    have h1 : m₂.toMorphism.cell =
        m₁.toMorphism.cell ≫ (constTwoModification C ν₁.cell ·₃ 𝟙 ω.toCone.cone) := ν₁.fac
    have h2 : m₂.toMorphism.cell =
        m₁.toMorphism.cell ≫ (constTwoModification C ν₂.cell ·₃ 𝟙 ω.toCone.cone) := ν₂.fac
    change constTwoModification C ν₁.cell ·₃ 𝟙 ω.toCone.cone =
      constTwoModification C ν₂.cell ·₃ 𝟙 ω.toCone.cone
    rw [← Category.id_comp (constTwoModification C ν₁.cell ·₃ 𝟙 ω.toCone.cone),
      ← Category.id_comp (constTwoModification C ν₂.cell ·₃ 𝟙 ω.toCone.cone),
      ← @IsIso.inv_hom_id _ _ _ _ m₁.toMorphism.cell hm₁, Category.assoc, Category.assoc,
      ← h1, h2]

private structure DiscBool : Type u where
  toBool : ULift.{u} Bool

private instance instTwoCategoryDiscBool : TwoCategory.{u, u} DiscBool.{u} where
  Hom a b := ULift.{u} (PLift (a = b))
  id _ := ⟨⟨rfl⟩⟩
  comp f g := ⟨⟨f.down.down.trans g.down.down⟩⟩
  homCategory _ _ :=
    { Hom := fun f g => ULift.{u} (PLift (f = g))
      id := fun _ => ⟨⟨rfl⟩⟩
      comp := fun η₁ η₂ => ⟨⟨η₁.down.down.trans η₂.down.down⟩⟩ }
  whiskerLeft := @fun a _ c f _ _ β =>
    ⟨⟨congrArg (fun g => (⟨⟨f.down.down.trans g.down.down⟩⟩ : ULift.{u} (PLift (a = c))))
      β.down.down⟩⟩
  whiskerRight := @fun a _ c _ _ α g =>
    ⟨⟨congrArg (fun f => (⟨⟨f.down.down.trans g.down.down⟩⟩ : ULift.{u} (PLift (a = c))))
      α.down.down⟩⟩
  whiskerLeft_id := by intros; rfl
  whiskerLeft_comp := by intros; rfl
  id_whiskerRight := by intros; rfl
  comp_whiskerRight := by intros; rfl
  id_whiskerLeft := by intros; rfl
  whiskerRight_id := by intros; rfl
  comp_whiskerLeft := by intros; rfl
  whiskerRight_comp := by intros; rfl
  whisker_assoc := by intros; rfl
  whisker_exchange := by intros; rfl

private inductive CMObj : Type
  | zero | one | two | three
  deriving DecidableEq

private structure CMCarrier : Type u where
  obj : ULift.{u} CMObj

private inductive CMHom0 : CMObj → CMObj → Type
  | id (x : CMObj) : CMHom0 x x
  | pi0 : CMHom0 .two .zero
  | pi1 : CMHom0 .two .one
  | a0 : CMHom0 .three .zero
  | b0 : CMHom0 .three .zero
  | a1 : CMHom0 .three .one
  | u : CMHom0 .three .two
  | v : CMHom0 .three .two

private def cmComp : {x y z : CMObj} → CMHom0 x y → CMHom0 y z → CMHom0 x z
  | _, _, _, .id _, g => g
  | _, _, _, f, .id _ => f
  | _, _, _, .u, .pi0 => .a0
  | _, _, _, .v, .pi0 => .b0
  | _, _, _, .u, .pi1 => .a1
  | _, _, _, .v, .pi1 => .a1

private lemma cmComp_id_left {x y : CMObj} (f : CMHom0 x y) : cmComp (.id x) f = f := by
  cases f <;> rfl

private lemma cmComp_id_right {x y : CMObj} (f : CMHom0 x y) : cmComp f (.id y) = f := by
  cases f <;> rfl

private lemma cmComp_assoc {w x y z : CMObj} (f : CMHom0 w x) (g : CMHom0 x y)
    (h : CMHom0 y z) : cmComp (cmComp f g) h = cmComp f (cmComp g h) := by
  cases f <;> cases g <;> cases h <;> rfl

private inductive CMLe0 : ∀ {x y : CMObj}, CMHom0 x y → CMHom0 x y → Type
  | refl {x y : CMObj} (f : CMHom0 x y) : CMLe0 f f
  | a0_le_b0 : CMLe0 .a0 .b0

private def cmLeComp : ∀ {x y : CMObj} {f g h : CMHom0 x y},
    CMLe0 f g → CMLe0 g h → CMLe0 f h
  | _, _, _, _, _, .refl _, η => η
  | _, _, _, _, _, .a0_le_b0, .refl _ => .a0_le_b0

private lemma cmLe0_subsingleton : ∀ {x y : CMObj} {f g : CMHom0 x y} (η₁ η₂ : CMLe0 f g), η₁ = η₂
  | _, _, _, _, .refl _, .refl _ => rfl
  | _, _, _, _, .a0_le_b0, .a0_le_b0 => rfl

private def cmWhiskerLeft0 : ∀ {x y z : CMObj} (f : CMHom0 x y) {g g' : CMHom0 y z},
    CMLe0 g g' → CMLe0 (cmComp f g) (cmComp f g')
  | _, _, _, .id _, _, _, η => η
  | _, _, _, .pi0, _, _, .refl _ => .refl _
  | _, _, _, .pi1, _, _, .refl _ => .refl _
  | _, _, _, .a0, _, _, .refl _ => .refl _
  | _, _, _, .b0, _, _, .refl _ => .refl _
  | _, _, _, .a1, _, _, .refl _ => .refl _
  | _, _, _, .u, _, _, .refl _ => .refl _
  | _, _, _, .v, _, _, .refl _ => .refl _

private def cmWhiskerRight0 : ∀ {x y z : CMObj} {f f' : CMHom0 x y},
    CMLe0 f f' → (g : CMHom0 y z) → CMLe0 (cmComp f g) (cmComp f' g)
  | _, _, _, _, _, .refl _, _ => .refl _
  | _, _, _, _, _, .a0_le_b0, .id .zero => .a0_le_b0

private instance instTwoCategoryCM : TwoCategory.{u, u} CMCarrier.{u} where
  Hom x y := ULift.{u} (CMHom0 x.obj.down y.obj.down)
  id x := ⟨.id x.obj.down⟩
  comp f g := ⟨cmComp f.down g.down⟩
  id_comp f := congrArg ULift.up (cmComp_id_left f.down)
  comp_id f := congrArg ULift.up (cmComp_id_right f.down)
  assoc f g h := congrArg ULift.up (cmComp_assoc f.down g.down h.down)
  homCategory _ _ :=
    { Hom := fun f g => ULift.{u} (CMLe0 f.down g.down)
      id := fun f => ⟨.refl f.down⟩
      comp := fun η₁ η₂ => ⟨cmLeComp η₁.down η₂.down⟩
      id_comp := by intros; exact congrArg ULift.up (cmLe0_subsingleton _ _)
      comp_id := by intros; exact congrArg ULift.up (cmLe0_subsingleton _ _)
      assoc := by intros; exact congrArg ULift.up (cmLe0_subsingleton _ _) }
  whiskerLeft := @fun _ _ _ f _ _ η => ⟨cmWhiskerLeft0 f.down η.down⟩
  whiskerRight := @fun _ _ _ _ _ η g => ⟨cmWhiskerRight0 η.down g.down⟩
  whiskerLeft_id := by intros; exact congrArg ULift.up (cmLe0_subsingleton _ _)
  whiskerLeft_comp := by intros; exact congrArg ULift.up (cmLe0_subsingleton _ _)
  id_whiskerRight := by intros; exact congrArg ULift.up (cmLe0_subsingleton _ _)
  comp_whiskerRight := by intros; exact congrArg ULift.up (cmLe0_subsingleton _ _)
  id_whiskerLeft := by intros; exact congrArg ULift.up (cmLe0_subsingleton _ _)
  whiskerRight_id := by intros; exact congrArg ULift.up (cmLe0_subsingleton _ _)
  comp_whiskerLeft := by intros; exact congrArg ULift.up (cmLe0_subsingleton _ _)
  whiskerRight_comp := by intros; exact congrArg ULift.up (cmLe0_subsingleton _ _)
  whisker_assoc := by intros; exact congrArg ULift.up (cmLe0_subsingleton _ _)
  whisker_exchange := by intros; exact congrArg ULift.up (cmLe0_subsingleton _ _)

private abbrev DiscBoolTwoCat : TwoCat.{u} :=
  @TwoCat.mk DiscBool.{u} instTwoCategoryDiscBool

private abbrev CMTwoCat : TwoCat.{u} :=
  @TwoCat.mk CMCarrier.{u} instTwoCategoryCM

private abbrev cmPt (x : CMObj) : CMCarrier.{u} := ⟨⟨x⟩⟩

private def cmHom {x y : CMObj} (f : CMHom0 x y) : cmPt.{u} x ⟶ cmPt.{u} y := ⟨f⟩

private def discBoolMapObj : Bool → CMObj
  | false => .zero
  | true => .one

private noncomputable def discBoolToCMMap :
    {a b : DiscBool.{u}} → (a ⟶ b) →
      (cmPt.{u} (discBoolMapObj a.toBool.down) ⟶ cmPt.{u} (discBoolMapObj b.toBool.down))
  | _, _, ⟨⟨rfl⟩⟩ => ⟨.id _⟩

private noncomputable def cmDiagram : DiscBoolTwoCat.{u} ⟶ CMTwoCat.{u} where
  obj a := cmPt.{u} (discBoolMapObj a.toBool.down)
  map p := discBoolToCMMap p
  map₂ η := eqToHom (congrArg discBoolToCMMap η.down.down)
  map_id _ := rfl
  map_comp {a _ _} f g := by
    rcases f with ⟨⟨rfl⟩⟩; rcases g with ⟨⟨rfl⟩⟩; rcases a with ⟨⟨_ | _⟩⟩ <;> rfl
  map₂_id _ := by simp
  map₂_comp η₁ η₂ := by rcases η₁ with ⟨⟨h₁⟩⟩; rcases η₂ with ⟨⟨h₂⟩⟩; subst h₁ h₂; simp
  map₂_whiskerLeft := @fun _ _ _ f _ _ η => by
    rcases f with ⟨⟨rfl⟩⟩; rcases η with ⟨⟨h⟩⟩; subst h; simp
  map₂_whiskerRight := @fun _ _ _ _ _ η g => by
    rcases g with ⟨⟨rfl⟩⟩; rcases η with ⟨⟨h⟩⟩; subst h; simp

private noncomputable def cmCone : OplaxTwoCone cmDiagram.{u} (cmPt.{u} .two) where
  app a := by
    rcases a with ⟨⟨_ | _⟩⟩
    · exact ⟨.pi0⟩
    · exact ⟨.pi1⟩
  nat {a _} p := by rcases p with ⟨⟨rfl⟩⟩; rcases a with ⟨⟨_ | _⟩⟩ <;> exact ⟨.refl _⟩
  nat_naturality _ := congrArg ULift.up (cmLe0_subsingleton _ _)
  nat_id _ := congrArg ULift.up (cmLe0_subsingleton _ _)
  nat_comp _ _ := congrArg ULift.up (cmLe0_subsingleton _ _)

private lemma cm_hom_eq_of_le_ge {x y : CMObj} {f g : cmPt.{u} x ⟶ cmPt.{u} y}
    (η : f ⟶ g) (ζ : g ⟶ f) : f = g := by
  rcases f with ⟨f⟩; rcases g with ⟨g⟩
  have h1 := η.down; have h2 := ζ.down
  cases h1 with
  | refl _ => rfl
  | a0_le_b0 => cases h2

private noncomputable def cm_factoring_const {A : CMObj}
    {α : OplaxTwoCone cmDiagram.{u} (cmPt.{u} A)} (f : cmPt.{u} A ⟶ cmPt.{u} .two)
    (h0 : α.app (⟨⟨false⟩⟩ : DiscBool.{u}) = f ≫ cmCone.app (⟨⟨false⟩⟩ : DiscBool.{u}))
    (h1 : α.app (⟨⟨true⟩⟩ : DiscBool.{u}) = f ≫ cmCone.app (⟨⟨true⟩⟩ : DiscBool.{u})) :
    @FactoringOplaxConeMorphism DiscBoolTwoCat.{u} CMTwoCat.{u} cmDiagram
      ⟨⟨cmPt.{u} A, α⟩⟩ ⟨⟨cmPt.{u} .two, cmCone⟩⟩ where
  toMorphism :=
    { hom := f
      cell :=
        { app := fun x => match x with
            | ⟨⟨false⟩⟩ => eqToHom h0
            | ⟨⟨true⟩⟩ => eqToHom h1
          nat := fun _ => congrArg ULift.up (cmLe0_subsingleton _ _) } }
  isFactoring := (isFactoringConeMorphism_iff _).mpr <|
    TwoModification.isIso_of_isIso_app _ (fun x => by
      rcases x with ⟨⟨_ | _⟩⟩
      · exact ⟨⟨eqToHom h0.symm, (eqToHom_trans h0 h0.symm).trans (eqToHom_refl _ _),
          (eqToHom_trans h0.symm h0).trans (eqToHom_refl _ _)⟩⟩
      · exact ⟨⟨eqToHom h1.symm, (eqToHom_trans h1 h1.symm).trans (eqToHom_refl _ _),
          (eqToHom_trans h1.symm h1).trans (eqToHom_refl _ _)⟩⟩)

/-- **Clingman–Moser terminality vs. oplax limit separation** (`cones.tex`, lines 1317–1321):
there exist `C, D : TwoCat`, a $2$-functor `F : C ⟶ D`, and a factoring oplax cone
`ω : FactoringBundledOplaxCone F` such that `ω` is terminal in `2Cone^f F`
(`IsTerminalInFactoringTwoCone ω`), yet `ω` is **not** an oplax limit of `F` (`¬ IsOplaxLimit`). -/
theorem clingman_moser_terminal_not_oplaxLimit :
    ∃ (C D : TwoCat.{u}) (F : C ⟶ D) (ω : FactoringBundledOplaxCone F),
      IsTerminalInFactoringTwoCone ω ∧ ¬ IsOplaxLimit ω.toCone.cone := by
  refine ⟨DiscBoolTwoCat.{u}, CMTwoCat.{u}, cmDiagram, ⟨⟨cmPt .two, cmCone⟩⟩, ?_, ?_⟩
  · intro α
    rcases α with ⟨⟨⟨⟨A⟩⟩, α⟩⟩
    let αB : FactoringBundledOplaxCone cmDiagram := ⟨⟨cmPt A, α⟩⟩
    let ωB : FactoringBundledOplaxCone cmDiagram := ⟨⟨cmPt .two, cmCone⟩⟩
    have huniq : ∀ m₀ : αB ⟶ ωB,
        (∀ m : αB ⟶ ωB, m.toMorphism.hom = m₀.toMorphism.hom) →
        Nonempty ((αB ⟶ ωB) ≌ Discrete PUnit.{1}) := by
      intro m₀ hhom
      have : Nonempty (αB ⟶ ωB) := ⟨m₀⟩
      refine ⟨equivDiscretePUnitOfUniqueHom _ (fun m₁ m₂ => ?_)⟩
      have heq : m₁.toMorphism.hom = m₂.toMorphism.hom := (hhom m₁).trans (hhom m₂).symm
      let c₀ : m₁ ⟶ m₂ :=
        ⟨eqToHom heq, TwoModification.hom_ext (fun _ => congrArg ULift.up (cmLe0_subsingleton _ _))⟩
      exact ⟨⟨c₀⟩, ⟨fun _ _ => oplaxConeCell_ext (congrArg ULift.up (cmLe0_subsingleton _ _))⟩⟩
    cases A with
    | zero => exact nomatch (α.app (⟨⟨true⟩⟩ : DiscBool.{u})).down
    | one => exact nomatch (α.app (⟨⟨false⟩⟩ : DiscBool.{u})).down
    | two =>
      have hf0 : α.app (⟨⟨false⟩⟩ : DiscBool.{u}) =
          cmHom (.id .two) ≫ cmCone.app (⟨⟨false⟩⟩ : DiscBool.{u}) := by
        apply ULift.ext; rcases h0 : (α.app (⟨⟨false⟩⟩ : DiscBool.{u})).down with _ | _; rfl
      have hf1 : α.app (⟨⟨true⟩⟩ : DiscBool.{u}) =
          cmHom (.id .two) ≫ cmCone.app (⟨⟨true⟩⟩ : DiscBool.{u}) := by
        apply ULift.ext; rcases h1 : (α.app (⟨⟨true⟩⟩ : DiscBool.{u})).down with _ | _; rfl
      refine huniq (cm_factoring_const (cmHom (.id .two)) hf0 hf1) (fun m => ?_)
      apply ULift.ext; rcases hm : m.toMorphism.hom.down with _ | _; rfl
    | three =>
      have ha1 : α.app (⟨⟨true⟩⟩ : DiscBool.{u}) = cmHom .a1 := by
        apply ULift.ext; rcases h1 : (α.app (⟨⟨true⟩⟩ : DiscBool.{u})).down with _ | _; rfl
      rcases ha0 : (α.app (⟨⟨false⟩⟩ : DiscBool.{u})).down with
          _ | _ | _ | ha0v | ha0v | _ | _ | _
      · have h0' : α.app (⟨⟨false⟩⟩ : DiscBool.{u}) =
            cmHom .u ≫ cmCone.app (⟨⟨false⟩⟩ : DiscBool.{u}) := by
          apply ULift.ext; exact ha0
        refine huniq (cm_factoring_const (cmHom .u) h0' ha1) (fun m => ?_)
        apply ULift.ext; rcases hm : m.toMorphism.hom.down with _ | _ | _ | _ | _ | _ | _ | _
        · rfl
        · have hmIso : IsIso m.toMorphism.cell := (isFactoringConeMorphism_iff _).mp m.isFactoring
          have h01 := congrArg ULift.down
            (cm_hom_eq_of_le_ge (m.toMorphism.cell.app (⟨⟨false⟩⟩ : DiscBool.{u}))
              ((@inv _ _ _ _ m.toMorphism.cell hmIso).app (⟨⟨false⟩⟩ : DiscBool.{u})))
          have hR : ((constOplaxTwoTrans DiscBoolTwoCat m.toMorphism.hom ≫
              cmCone).app (⟨⟨false⟩⟩ : DiscBool.{u})).down = .b0 := by
            change cmComp m.toMorphism.hom.down .pi0 = .b0; rw [hm]; rfl
          rw [ha0, hR] at h01; cases h01
      · have h0' : α.app (⟨⟨false⟩⟩ : DiscBool.{u}) =
            cmHom .v ≫ cmCone.app (⟨⟨false⟩⟩ : DiscBool.{u}) := by
          apply ULift.ext; exact ha0
        refine huniq (cm_factoring_const (cmHom .v) h0' ha1) (fun m => ?_)
        apply ULift.ext; rcases hm : m.toMorphism.hom.down with _ | _ | _ | _ | _ | _ | _ | _
        · have hle := (m.toMorphism.cell.app (⟨⟨false⟩⟩ : DiscBool.{u})).down
          have hR : ((constOplaxTwoTrans DiscBoolTwoCat m.toMorphism.hom ≫
              cmCone).app (⟨⟨false⟩⟩ : DiscBool.{u})).down = .a0 := by
            change cmComp m.toMorphism.hom.down .pi0 = .a0; rw [hm]; rfl
          have h01 : CMLe0 .b0 .a0 := by rw [← ha0, ← hR]; exact hle
          cases h01
        · rfl
  · intro hlim
    have hfull := (hlim (cmPt .three)).full
    let ζ : constOplaxTwoTrans DiscBoolTwoCat (cmHom .u) ≫ cmCone ⟶
        constOplaxTwoTrans DiscBoolTwoCat (cmHom .v) ≫ cmCone :=
      { app := fun x => by
          rcases x with ⟨⟨_ | _⟩⟩
          · exact ⟨.a0_le_b0⟩
          · exact ⟨.refl .a1⟩
        nat := fun _ => congrArg ULift.up (cmLe0_subsingleton _ _) }
    obtain ⟨μ, -⟩ := hfull.map_surjective ζ
    exact nomatch μ.down

end ClingmanMoser

end Papers.arxiv_2203_08783

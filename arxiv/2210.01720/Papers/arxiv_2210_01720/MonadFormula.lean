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

public import Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.SetTheory.Cardinal.Regular
public import Papers.arxiv_2210_01720.LaxCoends
public import Papers.arxiv_2210_01720.Transformations

/-!
# The (Co)monad Formula (`arXiv:2210.01720`, Section 4)

Formalizes Proposition 4.1 (reduction of strictness and `laxBar` from `S` to `∅`), the lax lift
counit `l' : F^# → F` and the slice categories `l'_A ↓ x` and `(l'_A ↓ x)_=`, Proposition 4.7 and
its dual (universal characterization of the join/meet formulas for `L_c`/`laxBar` and
`R_l`/`colaxUnder`), Theorem 4.8 (the monad formula under `(G1)`, `(F1)`, `(F2)`), and Remark 4.9,
under standard Lean axioms.

## Main declarations
- `SigmaTrans.toEmpty`, `LaxSigmaTrans.toEmpty`, `ColaxSigmaTrans.toEmpty`,
  `laxBar_eq_laxBar_empty`, `satisfiesStrictness_of_empty`: Proposition 4.1.
- `laxLiftCounitApp`, `laxLiftCounit`, `LaxLiftSlice`, `LaxLiftEqSlice`, `laxLiftEqSliceIncl`,
  `weaklyFinal_laxLiftEqSliceIncl_iff`: counit `l' : F^# → F` and weak finality of `(l'_A ↓ x)_=`.
- `monadSupFormula`, `colax_eq_leftAdjointColax_of_monadSupFormula`,
  `colax_eq_laxBar_of_monadSupFormula`, `comonadInfFormula`,
  `lax_eq_rightAdjointLax_of_comonadInfFormula`, `lax_eq_colaxUnder_of_comonadInfFormula`:
  Proposition 4.7 and its dual.
- `PreservesKappaWidePullbacks`, `preservesKappaWidePullbacks_of_hasLimits`,
  `monadFormula_isStrictColax`, `monadFormula_app_obj`, `monadFormula_satisfiesStrictness_empty`,
  `monadFormula_satisfiesStrictness`, `monadFormula_app_obj_of_sigma`: Theorem 4.8 and Remark 4.9.

## Source correspondence
- Ruben Van Belle, *"A categorical proof of the Carathéodory extension theorem"*,
  `arXiv:2210.01720`, Section 4 (`\label{4}`: Proposition 4.1 `\label{4.1}`, counit `l'`,
  Proposition 4.7 `\label{4.7}` and its dual, Theorem 4.8 `\label{monadformula}`, Remark 4.9).
-/

public section

namespace Papers.arxiv_2210_01720

open CategoryTheory Bicategory
open scoped CompleteFibers

attribute [local instance] StrictPosetFunctor.instPartialOrder
universe w v u v₁ u₁ v₂ u₂

/-! ## Section 1: Forgetting `S` to `∅` and Proposition 4.1 -/

section Prop41

variable {C : Type u} [Bicategory.{w, v} C] [Bicategory.Strict C]
variable {F : StrictPseudofunctor C Cat.{v₁, u₁}}
variable {G : StrictPosetFunctor.{w, v, u, u₂} C}
variable {S : MorphismSet C}

/-- Forget strictness on `S` to view a general `S`-transformation as an `∅`-transformation. -/
def SigmaTrans.toEmpty (τ : SigmaTrans F G S) : SigmaTrans F G (MorphismSet.empty C) where
  app := τ.app
  strict_mem hf := False.elim hf

/-- Forget strictness on `S` to view a lax `S`-transformation as a lax `∅`-transformation. -/
def LaxSigmaTrans.toEmpty (l : LaxSigmaTrans F G S) :
    LaxSigmaTrans F G (MorphismSet.empty C) where
  toSigmaTrans := l.toSigmaTrans.toEmpty
  lax := l.lax

/-- Forget strictness on `S` to view a colax `S`-transformation as a colax `∅`-transformation. -/
def ColaxSigmaTrans.toEmpty (σ : ColaxSigmaTrans F G S) :
    ColaxSigmaTrans F G (MorphismSet.empty C) where
  toSigmaTrans := σ.toSigmaTrans.toEmpty
  colax := σ.colax

@[simp]
lemma SigmaTrans.toEmpty_app_obj (τ : SigmaTrans F G S) (A : C) (x : F.obj A) :
    (τ.toEmpty.app A).obj x = (τ.app A).obj x := by
  rfl

@[simp]
lemma LaxSigmaTrans.toEmpty_app_obj (l : LaxSigmaTrans F G S) (A : C) (x : F.obj A) :
    (l.toEmpty.app A).obj x = (l.app A).obj x := by
  rfl

@[simp]
lemma ColaxSigmaTrans.toEmpty_app_obj (σ : ColaxSigmaTrans F G S) (A : C) (x : F.obj A) :
    (σ.toEmpty.app A).obj x = (σ.app A).obj x := by
  rfl

@[simp]
lemma SigmaTrans.toEmpty_le_iff {τ₁ τ₂ : SigmaTrans F G S} :
    τ₁.toEmpty ≤ τ₂.toEmpty ↔ τ₁ ≤ τ₂ :=
  Iff.rfl

@[simp]
lemma LaxSigmaTrans.toEmpty_le_iff {l₁ l₂ : LaxSigmaTrans F G S} :
    l₁.toEmpty ≤ l₂.toEmpty ↔ l₁ ≤ l₂ :=
  Iff.rfl

@[simp]
lemma ColaxSigmaTrans.toEmpty_le_iff {σ₁ σ₂ : ColaxSigmaTrans F G S} :
    σ₁.toEmpty ≤ σ₂.toEmpty ↔ σ₁ ≤ σ₂ :=
  Iff.rfl

@[simp]
lemma LaxSigmaTrans.forget_toEmpty (l : LaxSigmaTrans F G S) :
    LaxSigmaTrans.forget l.toEmpty = (LaxSigmaTrans.forget l).toEmpty :=
  SigmaTrans.ext fun _ _ ↦ by simp

@[simp]
lemma ColaxSigmaTrans.forget_toEmpty (σ : ColaxSigmaTrans F G S) :
    ColaxSigmaTrans.forget σ.toEmpty = (ColaxSigmaTrans.forget σ).toEmpty :=
  SigmaTrans.ext fun _ _ ↦ by simp

@[simp]
lemma toEmpty_toLax (τ : StrictPosetTrans F G) :
    (StrictPosetTrans.toLax S τ).toEmpty = StrictPosetTrans.toLax (MorphismSet.empty C) τ :=
  LaxSigmaTrans.ext fun _ _ ↦ by simp

@[simp]
lemma toEmpty_toColax (τ : StrictPosetTrans F G) :
    (StrictPosetTrans.toColax S τ).toEmpty = StrictPosetTrans.toColax (MorphismSet.empty C) τ :=
  ColaxSigmaTrans.ext fun _ _ ↦ by simp

private lemma laxBar_eq_toColax_of_empty [HasCompleteFibers G]
    (hInf : PreservesNonemptyInfOn G S) (hTop : HasColaxTop F G S)
    (hsEmpty : SatisfiesStrictness (F := F) (G := G) (S := MorphismSet.empty C)
      preservesNonemptyInfOn_empty preservesInfOn_empty.hasColaxTop)
    (l : LaxSigmaTrans F G S) :
    laxBar hInf hTop l =
      StrictPosetTrans.toColax S
        ((laxBar preservesNonemptyInfOn_empty preservesInfOn_empty.hasColaxTop
          l.toEmpty).toStrict ((satisfiesStrictness_iff _ _).mp hsEmpty l.toEmpty)) := by
  let σ₀ := laxBar preservesNonemptyInfOn_empty preservesInfOn_empty.hasColaxTop l.toEmpty
  let σ₁ := StrictPosetTrans.toColax S
    (σ₀.toStrict ((satisfiesStrictness_iff _ _).mp hsEmpty l.toEmpty))
  have hσ₁ : σ₁.toEmpty = σ₀ := by
    simp [σ₁, toEmpty_toColax]
  refine le_antisymm ?_ ?_
  · rw [laxBar_le_iff hInf hTop, ← SigmaTrans.toEmpty_le_iff, ← LaxSigmaTrans.forget_toEmpty,
      ← ColaxSigmaTrans.forget_toEmpty, hσ₁,
      ← laxBar_le_iff preservesNonemptyInfOn_empty preservesInfOn_empty.hasColaxTop]
  · rw [← ColaxSigmaTrans.toEmpty_le_iff, hσ₁,
      laxBar_le_iff preservesNonemptyInfOn_empty preservesInfOn_empty.hasColaxTop,
      LaxSigmaTrans.forget_toEmpty, ColaxSigmaTrans.forget_toEmpty, SigmaTrans.toEmpty_le_iff,
      ← laxBar_le_iff hInf hTop]

/-- Proposition 4.1: If `(F, G, ∅)` satisfies the strictness condition, then
`laxBar` for `S` agrees with `laxBar` for `∅` on every lax `S`-transformation. -/
theorem laxBar_eq_laxBar_empty [HasCompleteFibers G]
    (hInf : PreservesNonemptyInfOn G S) (hTop : HasColaxTop F G S)
    (hsEmpty : SatisfiesStrictness (F := F) (G := G) (S := MorphismSet.empty C)
      preservesNonemptyInfOn_empty preservesInfOn_empty.hasColaxTop)
    (l : LaxSigmaTrans F G S) :
    (laxBar hInf hTop l).toEmpty =
      laxBar preservesNonemptyInfOn_empty preservesInfOn_empty.hasColaxTop l.toEmpty := by
  rw [laxBar_eq_toColax_of_empty hInf hTop hsEmpty l, toEmpty_toColax,
    ColaxSigmaTrans.toColax_toStrict]

/-- Pointwise form of Proposition 4.1. -/
theorem laxBar_app_obj_eq_laxBar_empty [HasCompleteFibers G]
    (hInf : PreservesNonemptyInfOn G S) (hTop : HasColaxTop F G S)
    (hsEmpty : SatisfiesStrictness (F := F) (G := G) (S := MorphismSet.empty C)
      preservesNonemptyInfOn_empty preservesInfOn_empty.hasColaxTop)
    (l : LaxSigmaTrans F G S) (A : C) (x : F.obj A) :
    ((laxBar hInf hTop l).app A).obj x =
      ((laxBar preservesNonemptyInfOn_empty preservesInfOn_empty.hasColaxTop
        l.toEmpty).app A).obj x := by
  simpa using congrArg (fun σ ↦ (σ.app A).obj x) (laxBar_eq_laxBar_empty hInf hTop hsEmpty l)

/-- Proposition 4.1: Strictness for `(F, G, ∅)` implies strictness for
`(F, G, S)`. -/
theorem satisfiesStrictness_of_empty [HasCompleteFibers G]
    (hInf : PreservesNonemptyInfOn G S) (hTop : HasColaxTop F G S)
    (hsEmpty : SatisfiesStrictness (F := F) (G := G) (S := MorphismSet.empty C)
      preservesNonemptyInfOn_empty preservesInfOn_empty.hasColaxTop) :
    SatisfiesStrictness (F := F) (G := G) (S := S) hInf hTop := by
  refine (satisfiesStrictness_iff hInf hTop).mpr fun l ↦ ?_
  rw [laxBar_eq_toColax_of_empty hInf hTop hsEmpty l]
  exact (isStrictColax_iff_exists _).mpr ⟨_, rfl⟩

/-- Corollary of Proposition 4.1 under full meet preservation on `S`. -/
theorem satisfiesStrictness_of_empty_of_preservesInfOn [HasCompleteFibers G]
    (hInf : PreservesInfOn G S)
    (hsEmpty : SatisfiesStrictness (F := F) (G := G) (S := MorphismSet.empty C)
      preservesNonemptyInfOn_empty preservesInfOn_empty.hasColaxTop) :
    SatisfiesStrictness (F := F) (G := G) (S := S) hInf.toNonempty hInf.hasColaxTop :=
  satisfiesStrictness_of_empty hInf.toNonempty hInf.hasColaxTop hsEmpty

end Prop41

/-! ## Section 2: Lax Lift Counit `l' : F^# → F` and Slices `l'_A ↓ x`, `(l'_A ↓ x)_=` -/

section LaxLiftCounit

variable {C : Type u} [Bicategory.{w, v} C] [Bicategory.Strict C]

omit [Bicategory.Strict C] in
private lemma strict_map₂_eqToHom_app (F : StrictPseudofunctor C Cat.{v₁, u₁}) {a b : C}
    {f g : a ⟶ b} (h : f = g) (y : F.obj a) :
    (F.map₂ (eqToHom h)).toNatTrans.app y = eqToHom (by rw [h]) := by
  subst h
  simp

/-- Component functor `l'_A : F^# A ⥤ F A` of the counit `l' : F^# → F`, sending
`(B ⟶ A, y)` to `(F.map g) y`. Defined at arbitrary universe levels without universe alignment
constraints on `F`. -/
@[expose] def laxLiftCounitApp (F : StrictPseudofunctor C Cat.{v₁, u₁}) (A : C) :
    LaxLiftObj F A ⥤ F.obj A where
  obj x := (F.map x.mor).toFunctor.obj x.elem
  map {x₁ x₂} h := LaxLiftHom.lift
    (fun φ ↦ (F.map x₁.mor).toFunctor.map φ.hom ≫
      eqToHom (strict_map_comp_obj F φ.s x₁.mor x₂.elem).symm ≫
      (F.map₂ φ.cell).toNatTrans.app x₂.elem)
    (fun {φ₁ φ₂} hr ↦ by
      cases hr with
      | mk γ α u =>
        rw [F.map₂_comp, Cat.Hom₂.comp_app, strict_map₂_whisker_right_app,
          CategoryTheory.Functor.map_comp]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]) h
  map_id x := by
    change (F.map x.mor).toFunctor.map (eqToHom (strict_map_id_obj F x.base x.elem).symm) ≫
      eqToHom (strict_map_comp_obj F (𝟙 x.base) x.mor x.elem).symm ≫
      (F.map₂ (eqToHom (Strict.id_comp x.mor))).toNatTrans.app x.elem = 𝟙 _
    rw [strict_map₂_eqToHom_app]
    simp [eqToHom_map]
  map_comp {x₁ x₂ x₃} h₁ h₂ := by
    induction h₁ using LaxLiftHom.ind with | mk φ =>
    induction h₂ using LaxLiftHom.ind with | mk ψ =>
    change (F.map x₁.mor).toFunctor.map (φ.hom ≫ (F.map φ.s).toFunctor.map ψ.hom ≫
        eqToHom (strict_map_comp_obj F ψ.s φ.s x₃.elem).symm) ≫
      eqToHom (strict_map_comp_obj F (ψ.s ≫ φ.s) x₁.mor x₃.elem).symm ≫
      (F.map₂ (eqToHom (Strict.assoc ψ.s φ.s x₁.mor) ≫ (ψ.s ◁ φ.cell) ≫ ψ.cell)).toNatTrans.app
        x₃.elem =
      ((F.map x₁.mor).toFunctor.map φ.hom ≫
        eqToHom (strict_map_comp_obj F φ.s x₁.mor x₂.elem).symm ≫
        (F.map₂ φ.cell).toNatTrans.app x₂.elem) ≫
      ((F.map x₂.mor).toFunctor.map ψ.hom ≫
        eqToHom (strict_map_comp_obj F ψ.s x₂.mor x₃.elem).symm ≫
        (F.map₂ ψ.cell).toNatTrans.app x₃.elem)
    simp only [F.map₂_comp, Cat.Hom₂.comp_app, strict_map₂_eqToHom_app,
      strict_map₂_whisker_left_app, CategoryTheory.Functor.map_comp, eqToHom_map,
      Category.assoc, eqToHom_trans_assoc]
    have hnat := (F.map₂ φ.cell).toNatTrans.naturality ψ.hom
    rw [strict_map_comp_map] at hnat
    have hnat' :
        (F.map x₁.mor).toFunctor.map ((F.map φ.s).toFunctor.map ψ.hom) ≫
          eqToHom (strict_map_comp_obj F φ.s x₁.mor ((F.map ψ.s).toFunctor.obj x₃.elem)).symm ≫
          (F.map₂ φ.cell).toNatTrans.app ((F.map ψ.s).toFunctor.obj x₃.elem) =
        eqToHom (strict_map_comp_obj F φ.s x₁.mor x₂.elem).symm ≫
          (F.map₂ φ.cell).toNatTrans.app x₂.elem ≫
          (F.map x₂.mor).toFunctor.map ψ.hom := by
      have h' := congrArg (eqToHom (strict_map_comp_obj F φ.s x₁.mor x₂.elem).symm ≫ ·) hnat
      simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] using h'
    rw [← Category.assoc ((F.map x₁.mor).toFunctor.map ((F.map φ.s).toFunctor.map ψ.hom)),
      ← Category.assoc ((F.map x₁.mor).toFunctor.map ((F.map φ.s).toFunctor.map ψ.hom) ≫ _),
      Category.assoc ((F.map x₁.mor).toFunctor.map ((F.map φ.s).toFunctor.map ψ.hom)),
      hnat']
    simp only [Category.assoc]

@[simp]
lemma laxLiftCounitApp_obj (F : StrictPseudofunctor C Cat.{v₁, u₁}) (A : C)
    (x : LaxLiftObj F A) :
    (laxLiftCounitApp F A).obj x = (F.map x.mor).toFunctor.obj x.elem := by
  rfl

lemma laxLiftCounitApp_map_mk (F : StrictPseudofunctor C Cat.{v₁, u₁}) (A : C)
    {x₁ x₂ : LaxLiftObj F A} (φ : LaxLiftPreHom x₁ x₂) :
    (laxLiftCounitApp F A).map (LaxLiftHom.mk φ) =
      (F.map x₁.mor).toFunctor.map φ.hom ≫
        eqToHom (strict_map_comp_obj F φ.s x₁.mor x₂.elem).symm ≫
        (F.map₂ φ.cell).toNatTrans.app x₂.elem := by
  rfl

lemma laxLiftCounitApp_naturality (F : StrictPseudofunctor C Cat.{v₁, u₁}) {A B : C}
    (f : A ⟶ B) :
    laxLiftCounitApp F A ⋙ (F.map f).toFunctor = laxLiftMap F f ⋙ laxLiftCounitApp F B := by
  refine CategoryTheory.Functor.ext (fun x ↦ (strict_map_comp_obj F x.mor f x.elem).symm) ?_
  intro x₁ x₂ h
  induction h using LaxLiftHom.ind with | mk φ =>
  have hlhs : (F.map f).toFunctor.map ((laxLiftCounitApp F A).map (LaxLiftHom.mk φ)) =
      (F.map f).toFunctor.map ((F.map x₁.mor).toFunctor.map φ.hom) ≫
        eqToHom (congrArg (F.map f).toFunctor.obj
          (strict_map_comp_obj F φ.s x₁.mor x₂.elem).symm) ≫
        (F.map f).toFunctor.map ((F.map₂ φ.cell).toNatTrans.app x₂.elem) := by
    rw [laxLiftCounitApp_map_mk]
    exact (CategoryTheory.Functor.map_comp _ _ _).trans <|
      congrArg (_ ≫ ·) ((CategoryTheory.Functor.map_comp _ _ _).trans
        (congrArg (· ≫ _) (eqToHom_map _ _)))
  have hrhs : (laxLiftCounitApp F B).map ((laxLiftMap F f).map (LaxLiftHom.mk φ)) =
      (F.map (x₁.mor ≫ f)).toFunctor.map φ.hom ≫
        eqToHom (strict_map_comp_obj F φ.s (x₁.mor ≫ f) x₂.elem).symm ≫
        (F.map₂ (eqToHom (Strict.assoc φ.s x₁.mor f).symm ≫ (φ.cell ▷ f))).toNatTrans.app
          x₂.elem :=
    laxLiftCounitApp_map_mk F B (x₁ := ⟨x₁.base, x₁.mor ≫ f, x₁.elem⟩)
      (x₂ := ⟨x₂.base, x₂.mor ≫ f, x₂.elem⟩)
      ⟨φ.s, eqToHom (Strict.assoc φ.s x₁.mor f).symm ≫ (φ.cell ▷ f), φ.hom⟩
  dsimp only [CategoryTheory.Functor.comp_map]
  rw [hlhs, hrhs]
  have hgoal :
      (F.map f).toFunctor.map ((F.map x₁.mor).toFunctor.map φ.hom) ≫
          eqToHom (congrArg (F.map f).toFunctor.obj
            (strict_map_comp_obj F φ.s x₁.mor x₂.elem).symm) ≫
          (F.map f).toFunctor.map ((F.map₂ φ.cell).toNatTrans.app x₂.elem) =
        eqToHom (strict_map_comp_obj F x₁.mor f x₁.elem).symm ≫
          ((F.map (x₁.mor ≫ f)).toFunctor.map φ.hom ≫
            eqToHom (strict_map_comp_obj F φ.s (x₁.mor ≫ f) x₂.elem).symm ≫
            (F.map₂ (eqToHom (Strict.assoc φ.s x₁.mor f).symm ≫ (φ.cell ▷ f))).toNatTrans.app
              x₂.elem) ≫
          eqToHom (strict_map_comp_obj F x₂.mor f x₂.elem) := by
    simp only [strict_map_comp_map, F.map₂_comp, Cat.Hom₂.comp_app, strict_map₂_eqToHom_app,
      strict_map₂_whisker_right_app, Category.assoc, eqToHom_trans_assoc, eqToHom_trans,
      eqToHom_refl, Category.id_comp, Category.comp_id]
  exact hgoal

/-- The counit strict transformation `l' : F^# → F` (Section 4, after Proposition 4.3),
packaged as a `StrictTrans` when `F` lands in `Cat.{max v w, max u v}`. -/
def laxLiftCounit (F : StrictPseudofunctor C Cat.{max v w, max u v}) :
    StrictTrans (laxLiftFunctor F) F where
  app A := (laxLiftCounitApp F A).toCatHom
  naturality f := by
    apply Cat.ext
    exact laxLiftCounitApp_naturality F f
  naturality₂ {A B} {f g} θ := by
    apply Cat.Hom₂.ext
    ext x
    let y : LaxLiftObj F A := x
    simp only [Cat.Hom₂.comp_app, Cat.eqToHom_app]
    have hmap : (laxLiftCounitApp F B).map
        (((laxLiftFunctor F).map₂ θ).toNatTrans.app x) =
        (F.map (y.mor ≫ f)).toFunctor.map (eqToHom (strict_map_id_obj F y.base y.elem).symm) ≫
          eqToHom (strict_map_comp_obj F (𝟙 y.base) (y.mor ≫ f) y.elem).symm ≫
          (F.map₂ (eqToHom (Strict.id_comp (y.mor ≫ f)) ≫ (y.mor ◁ θ))).toNatTrans.app
            y.elem :=
      laxLiftCounitApp_map_mk F B
        (x₁ := ⟨y.base, y.mor ≫ f, y.elem⟩) (x₂ := ⟨y.base, y.mor ≫ g, y.elem⟩)
        ⟨𝟙 y.base, eqToHom (Strict.id_comp (y.mor ≫ f)) ≫ (y.mor ◁ θ),
          eqToHom (strict_map_id_obj F y.base y.elem).symm⟩
    have hgoal : (F.map₂ θ).toNatTrans.app ((F.map y.mor).toFunctor.obj y.elem) =
        eqToHom (strict_map_comp_obj F y.mor f y.elem).symm ≫
          ((F.map (y.mor ≫ f)).toFunctor.map (eqToHom (strict_map_id_obj F y.base y.elem).symm) ≫
            eqToHom (strict_map_comp_obj F (𝟙 y.base) (y.mor ≫ f) y.elem).symm ≫
            (F.map₂ (eqToHom (Strict.id_comp (y.mor ≫ f)) ≫ (y.mor ◁ θ))).toNatTrans.app
              y.elem) ≫
          eqToHom (strict_map_comp_obj F y.mor g y.elem) := by
      simp only [F.map₂_comp, Cat.Hom₂.comp_app, strict_map₂_eqToHom_app,
        strict_map₂_whisker_left_app, eqToHom_map, Category.assoc, eqToHom_trans_assoc,
        eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact hgoal.trans (congrArg (fun k ↦ eqToHom _ ≫ k ≫ eqToHom _) hmap.symm)

@[simp]
lemma laxLiftCounit_app_obj (F : StrictPseudofunctor C Cat.{max v w, max u v})
    (A : C) (x : LaxLiftObj F A) :
    ((laxLiftCounit F).app A).toFunctor.obj x = (F.map x.mor).toFunctor.obj x.elem := by
  rfl

/-- The comma (slice) category `l'_A ↓ x` of pairs `(g : B ⟶ A, y ∈ F B)` with `F g y ≤ x`. -/
abbrev LaxLiftSlice (F : StrictPosetFunctor.{w, v, u, u₁} C) (A : C) (x : F.obj A) :=
  CostructuredArrow (laxLiftCounitApp F.toStrictPseudofunctor A)
    (show F.toStrictPseudofunctor.obj A from x)

/-- The full subcategory `(l'_A ↓ x)_=` of `l'_A ↓ x` on objects `(g, y)` with `F g y = x`. -/
abbrev LaxLiftEqSlice (F : StrictPosetFunctor.{w, v, u, u₁} C) (A : C) (x : F.obj A) :=
  ObjectProperty.FullSubcategory
    (fun c : LaxLiftSlice F A x ↦ F.map c.left.mor c.left.elem = x)

/-- Full inclusion `(l'_A ↓ x)_= ↪ l'_A ↓ x`. -/
def laxLiftEqSliceIncl (F : StrictPosetFunctor.{w, v, u, u₁} C) (A : C) (x : F.obj A) :
    LaxLiftEqSlice F A x ⥤ LaxLiftSlice F A x :=
  ObjectProperty.ι _

/-- Explicit characterization of condition `(F1)`: `(l'_A ↓ x)_= ↪ l'_A ↓ x` is weakly final iff
every `(g : B ⟶ A, y)` with `F g y ≤ x` maps to some `(g' : B' ⟶ A, y')` with `F g' y' = x`
via `(s : B' ⟶ B, α : s ≫ g ⟶ g')` and `y ≤ F s y'`. -/
theorem weaklyFinal_laxLiftEqSliceIncl_iff (F : StrictPosetFunctor.{w, v, u, u₁} C)
    (A : C) (x : F.obj A) :
    WeaklyFinal (laxLiftEqSliceIncl F A x) ↔
      ∀ (B : C) (g : B ⟶ A) (y : F.obj B), F.map g y ≤ x →
        ∃ (B' : C) (g' : B' ⟶ A) (y' : F.obj B'),
          F.map g' y' = x ∧ ∃ (s : B' ⟶ B), Nonempty (s ≫ g ⟶ g') ∧ y ≤ F.map s y' := by
  rw [weaklyFinal_iff]
  constructor
  · intro hwf B g y hgy
    let c : LaxLiftSlice F A x :=
      CostructuredArrow.mk (Y := (⟨B, g, y⟩ : LaxLiftObj F.toStrictPseudofunctor A))
        (@homOfLE (F.obj A) _ (F.map g y) x hgy)
    obtain ⟨c', ⟨m⟩⟩ := hwf c
    obtain ⟨φ⟩ := laxLiftHom_nonempty_iff.mp ⟨m.left⟩
    refine ⟨c'.obj.left.base, c'.obj.left.mor, c'.obj.left.elem, c'.property,
      φ.s, ⟨φ.cell⟩, @leOfHom (F.obj B) _ y (F.map φ.s c'.obj.left.elem) φ.hom⟩
  · intro h c
    obtain ⟨B', g', y', hg', s, ⟨α⟩, hy⟩ :=
      h c.left.base c.left.mor c.left.elem
        (@leOfHom (F.obj A) _ (F.map c.left.mor c.left.elem) x c.hom)
    let c' : LaxLiftEqSlice F A x :=
      ⟨CostructuredArrow.mk (Y := (⟨B', g', y'⟩ : LaxLiftObj F.toStrictPseudofunctor A))
          (@homOfLE (F.obj A) _ (F.map g' y') x (le_of_eq hg')), hg'⟩
    refine ⟨c', ⟨CostructuredArrow.homMk
      (LaxLiftHom.mk (x₁ := c.left) (x₂ := c'.obj.left)
        ⟨s, α, @homOfLE (F.obj c.left.base) _ c.left.elem (F.map s y') hy⟩) ?_⟩⟩
    exact StrictPosetFunctor.catOf_hom_eq _ _

end LaxLiftCounit

/-! ## Section 3: Proposition 4.7 and Dual (Join/Meet Formulas) -/

private lemma forget_lax_app_poset {C : Type u} [Bicategory.{w, v} C] [Bicategory.Strict C]
    {F : StrictPosetFunctor.{w, v, u, u₁} C} {G : StrictPosetFunctor.{w, v, u, u₂} C}
    {S : MorphismSet C} (l : LaxSigmaTrans F.toStrictPseudofunctor G S) (B : C) (y : F.obj B) :
    ((LaxSigmaTrans.forget l).app B).obj y = (l.app B).obj y :=
  LaxSigmaTrans.forget_app_obj l B y

private lemma forget_colax_app_poset {C : Type u} [Bicategory.{w, v} C] [Bicategory.Strict C]
    {F : StrictPosetFunctor.{w, v, u, u₁} C} {G : StrictPosetFunctor.{w, v, u, u₂} C}
    {S : MorphismSet C} (σ : ColaxSigmaTrans F.toStrictPseudofunctor G S) (B : C) (y : F.obj B) :
    ((ColaxSigmaTrans.forget σ).app B).obj y = (σ.app B).obj y :=
  ColaxSigmaTrans.forget_app_obj σ B y

private lemma toEmpty_lax_app_poset {C : Type u} [Bicategory.{w, v} C] [Bicategory.Strict C]
    {F : StrictPosetFunctor.{w, v, u, u₁} C} {G : StrictPosetFunctor.{w, v, u, u₂} C}
    {S : MorphismSet C} (l : LaxSigmaTrans F.toStrictPseudofunctor G S) (B : C) (y : F.obj B) :
    (l.toEmpty.app B).obj y = (l.app B).obj y :=
  LaxSigmaTrans.toEmpty_app_obj l B y

section Prop47

variable {C : Type u} [Bicategory.{w, v} C] [Bicategory.Strict C]
variable {F : StrictPosetFunctor.{w, v, u, u₁} C}
variable {G : StrictPosetFunctor.{w, v, u, u₂} C} [HasCompleteFibers G]
variable {S : MorphismSet C}

/-- Explicit join formula candidate for `L_c τ₀` / `laxBar l` (Proposition 4.7):
`⨆ { G g (τ₀_B y) | g : B ⟶ A, y ∈ F B, F g y ≤ x }`. -/
noncomputable def monadSupFormula (τ₀ : SigmaTrans F.toStrictPseudofunctor G S)
    (A : C) (x : F.obj A) : G.obj A :=
  ⨆ (B : C) (g : B ⟶ A) (y : F.obj B) (_ : F.map g y ≤ x), G.map g ((τ₀.app B).obj y)

lemma monadSupFormula_def (τ₀ : SigmaTrans F.toStrictPseudofunctor G S)
    (A : C) (x : F.obj A) :
    monadSupFormula τ₀ A x =
      ⨆ (B : C) (g : B ⟶ A) (y : F.obj B) (_ : F.map g y ≤ x), G.map g ((τ₀.app B).obj y) := by
  rfl

lemma monadSupFormula_mono (τ₀ : SigmaTrans F.toStrictPseudofunctor G S) (A : C) :
    Monotone (monadSupFormula τ₀ A) := by
  intro x₁ x₂ hx
  rw [monadSupFormula_def, monadSupFormula_def]
  exact iSup_le fun B ↦ iSup_le fun g ↦ iSup_le fun y ↦ iSup_le fun h ↦
    le_iSup_of_le B <| le_iSup_of_le g <| le_iSup_of_le y <| le_iSup_of_le (h.trans hx) le_rfl

/-- Proposition 4.7: If the join formula `monadSupFormula τ₀` defines a colax
`S`-transformation `τ`, then `τ = leftAdjointColax hInf hTop τ₀`. -/
theorem colax_eq_leftAdjointColax_of_monadSupFormula
    (hInf : PreservesNonemptyInfOn G S) (hTop : HasColaxTop F.toStrictPseudofunctor G S)
    (τ₀ : SigmaTrans F.toStrictPseudofunctor G S)
    (τ : ColaxSigmaTrans F.toStrictPseudofunctor G S)
    (hτ : ∀ (A : C) (x : F.obj A), (τ.app A).obj x = monadSupFormula τ₀ A x) :
    τ = leftAdjointColax hInf hTop τ₀ := by
  refine le_antisymm ?_ ?_
  · intro A x
    let x' : F.obj A := x
    change (τ.app A).obj x' ≤ ((leftAdjointColax hInf hTop τ₀).app A).obj x'
    rw [hτ A x', monadSupFormula_def]
    let ν := leftAdjointColax hInf hTop τ₀
    have hle : τ₀ ≤ ColaxSigmaTrans.forget ν :=
      (gc_leftAdjointColax_forget hInf hTop).le_u_l τ₀
    refine iSup_le fun B ↦ iSup_le fun g ↦ iSup_le fun y ↦ iSup_le fun hgy ↦ ?_
    have hle' : (τ₀.app B).obj y ≤ (ν.app B).obj y := by
      simpa only [forget_colax_app_poset] using hle B y
    calc G.map g ((τ₀.app B).obj y)
        ≤ G.map g ((ν.app B).obj y) := G.map_mono g hle'
      _ ≤ (ν.app A).obj (F.map g y) := ν.colax g y
      _ ≤ (ν.app A).obj x' := ν.toSigmaTrans.app_mono (@homOfLE (F.obj A) _ (F.map g y) x' hgy)
  · refine (gc_leftAdjointColax_forget hInf hTop τ₀ τ).mpr fun A x ↦ ?_
    rw [ColaxSigmaTrans.forget_app_obj]
    let x' : F.obj A := x
    change (τ₀.app A).obj x' ≤ (τ.app A).obj x'
    rw [hτ A x', monadSupFormula_def]
    have hid : F.map (𝟙 A) x' ≤ x' := by simp
    calc (τ₀.app A).obj x'
        = G.map (𝟙 A) ((τ₀.app A).obj x') := (G.map_id_apply A _).symm
      _ ≤ _ := le_iSup_of_le A <| le_iSup_of_le (𝟙 A) <| le_iSup_of_le x' <|
          le_iSup (fun _ : F.map (𝟙 A) x' ≤ x' ↦ G.map (𝟙 A) ((τ₀.app A).obj x')) hid

/-- Proposition 4.7, lax case: If `monadSupFormula (LaxSigmaTrans.forget l)`
defines a colax `S`-transformation `τ`, then `τ = laxBar hInf hTop l`. -/
theorem colax_eq_laxBar_of_monadSupFormula
    (hInf : PreservesNonemptyInfOn G S) (hTop : HasColaxTop F.toStrictPseudofunctor G S)
    (l : LaxSigmaTrans F.toStrictPseudofunctor G S)
    (τ : ColaxSigmaTrans F.toStrictPseudofunctor G S)
    (hτ : ∀ (A : C) (x : F.obj A),
      (τ.app A).obj x = monadSupFormula (LaxSigmaTrans.forget l) A x) :
    τ = laxBar hInf hTop l := by
  rw [laxBar_apply]
  exact colax_eq_leftAdjointColax_of_monadSupFormula hInf hTop (LaxSigmaTrans.forget l) τ hτ

/-- Explicit meet formula candidate for `R_l σ` / `colaxUnder σ` (dual of Proposition 4.7):
`⨅ { G g (σ_B y) | g : B ⟶ A, y ∈ F B, x ≤ F g y }`. -/
noncomputable def comonadInfFormula (σ : SigmaTrans F.toStrictPseudofunctor G S)
    (A : C) (x : F.obj A) : G.obj A :=
  ⨅ (B : C) (g : B ⟶ A) (y : F.obj B) (_ : x ≤ F.map g y), G.map g ((σ.app B).obj y)

lemma comonadInfFormula_def (σ : SigmaTrans F.toStrictPseudofunctor G S)
    (A : C) (x : F.obj A) :
    comonadInfFormula σ A x =
      ⨅ (B : C) (g : B ⟶ A) (y : F.obj B) (_ : x ≤ F.map g y), G.map g ((σ.app B).obj y) := by
  rfl

lemma comonadInfFormula_mono (σ : SigmaTrans F.toStrictPseudofunctor G S) (A : C) :
    Monotone (comonadInfFormula σ A) := by
  intro x₁ x₂ hx
  rw [comonadInfFormula_def, comonadInfFormula_def]
  exact le_iInf fun B ↦ le_iInf fun g ↦ le_iInf fun y ↦ le_iInf fun h ↦
    iInf_le_of_le B <| iInf_le_of_le g <| iInf_le_of_le y <| iInf_le_of_le (hx.trans h) le_rfl

/-- Dual of Proposition 4.7: If the meet formula `comonadInfFormula σ` defines a lax
`S`-transformation `τ`, then `τ = rightAdjointLax hSup σ`. -/
theorem lax_eq_rightAdjointLax_of_comonadInfFormula
    (hSup : PreservesSupOn G S)
    (σ : SigmaTrans F.toStrictPseudofunctor G S)
    (τ : LaxSigmaTrans F.toStrictPseudofunctor G S)
    (hτ : ∀ (A : C) (x : F.obj A), (τ.app A).obj x = comonadInfFormula σ A x) :
    τ = rightAdjointLax hSup σ := by
  refine le_antisymm ?_ ?_
  · refine (gc_forget_rightAdjointLax hSup τ σ).mp fun A x ↦ ?_
    rw [LaxSigmaTrans.forget_app_obj]
    let x' : F.obj A := x
    change (τ.app A).obj x' ≤ (σ.app A).obj x'
    rw [hτ A x', comonadInfFormula_def]
    have hid : x' ≤ F.map (𝟙 A) x' := by simp
    calc _ ≤ G.map (𝟙 A) ((σ.app A).obj x') :=
          iInf_le_of_le A <| iInf_le_of_le (𝟙 A) <| iInf_le_of_le x' <|
            iInf_le (fun _ : x' ≤ F.map (𝟙 A) x' ↦ G.map (𝟙 A) ((σ.app A).obj x')) hid
      _ = (σ.app A).obj x' := G.map_id_apply A _
  · intro A x
    let x' : F.obj A := x
    change ((rightAdjointLax hSup σ).app A).obj x' ≤ (τ.app A).obj x'
    rw [hτ A x', comonadInfFormula_def]
    let ν := rightAdjointLax hSup σ
    have hle : LaxSigmaTrans.forget ν ≤ σ :=
      (gc_forget_rightAdjointLax hSup).l_u_le σ
    refine le_iInf fun B ↦ le_iInf fun g ↦ le_iInf fun y ↦ le_iInf fun hgy ↦ ?_
    have hle' : (ν.app B).obj y ≤ (σ.app B).obj y := by
      simpa only [forget_lax_app_poset] using hle B y
    calc (ν.app A).obj x'
        ≤ (ν.app A).obj (F.map g y) :=
          ν.toSigmaTrans.app_mono (@homOfLE (F.obj A) _ x' (F.map g y) hgy)
      _ ≤ G.map g ((ν.app B).obj y) := ν.lax g y
      _ ≤ G.map g ((σ.app B).obj y) := G.map_mono g hle'

/-- Dual of Proposition 4.7, colax case: If `comonadInfFormula (ColaxSigmaTrans.forget σ)`
defines a lax `S`-transformation `τ`, then `τ = colaxUnder hSup σ`. -/
theorem lax_eq_colaxUnder_of_comonadInfFormula
    (hSup : PreservesSupOn G S)
    (σ : ColaxSigmaTrans F.toStrictPseudofunctor G S)
    (τ : LaxSigmaTrans F.toStrictPseudofunctor G S)
    (hτ : ∀ (A : C) (x : F.obj A),
      (τ.app A).obj x = comonadInfFormula (ColaxSigmaTrans.forget σ) A x) :
    τ = colaxUnder hSup σ := by
  rw [colaxUnder_apply]
  exact lax_eq_rightAdjointLax_of_comonadInfFormula hSup (ColaxSigmaTrans.forget σ) τ hτ

end Prop47

/-! ## Section 4: Theorem 4.8 (The Monad Formula) and Remark 4.9 -/

section Theorem48

variable {C : Type u} [Bicategory.{w, v} C] [Bicategory.Strict C]

/-- Condition `(F2)` of Theorem 4.8: `C` has all `< κ`-wide pullbacks and `F` preserves them
(every compatible family `(y_i)` over a `< κ`-wide cospan `(f_i : D_i ⟶ A)` lifts uniquely to an
element of `F` over the wide pullback apex). -/
def PreservesKappaWidePullbacks (F : StrictPosetFunctor.{w, v, u, u₁} C)
    (κ : Cardinal.{u₂}) : Prop :=
  ∀ (I : Type u₂), Cardinal.mk I < κ → ∀ {A : C} {D : I → C} (f : ∀ i : I, D i ⟶ A),
    ∃ (c : Limits.WidePullbackCone f), Nonempty (Limits.IsLimit c) ∧
      ∀ (x : F.obj A) (y : ∀ i : I, F.obj (D i)), (∀ i, F.map (f i) (y i) = x) →
        ∃! z : F.obj c.pt, F.map c.base z = x ∧ ∀ i, F.map (c.π i) z = y i

lemma preservesKappaWidePullbacks_iff (F : StrictPosetFunctor.{w, v, u, u₁} C)
    (κ : Cardinal.{u₂}) :
    PreservesKappaWidePullbacks F κ ↔
      ∀ (I : Type u₂), Cardinal.mk I < κ → ∀ {A : C} {D : I → C} (f : ∀ i : I, D i ⟶ A),
        ∃ (c : Limits.WidePullbackCone f), Nonempty (Limits.IsLimit c) ∧
          ∀ (x : F.obj A) (y : ∀ i : I, F.obj (D i)), (∀ i, F.map (f i) (y i) = x) →
            ∃! z : F.obj c.pt, F.map c.base z = x ∧ ∀ i, F.map (c.π i) z = y i :=
  Iff.rfl

/-- Constructor for `PreservesKappaWidePullbacks` from categorical `< κ`-wide pullbacks in `C`
and preservation of wide pullback limit cones by `F`. -/
lemma preservesKappaWidePullbacks_of_hasLimits {F : StrictPosetFunctor.{w, v, u, u₁} C}
    {κ : Cardinal.{u₂}}
    (hHas : ∀ (I : Type u₂), Cardinal.mk I < κ →
      Limits.HasLimitsOfShape (Limits.WidePullbackShape I) C)
    (hPres : ∀ (I : Type u₂), Cardinal.mk I < κ →
      ∀ {A : C} {D : I → C} {f : ∀ i : I, D i ⟶ A} {c : Limits.WidePullbackCone f},
        Limits.IsLimit c →
        ∀ (x : F.obj A) (y : ∀ i : I, F.obj (D i)), (∀ i, F.map (f i) (y i) = x) →
          ∃! z : F.obj c.pt, F.map c.base z = x ∧ ∀ i, F.map (c.π i) z = y i) :
    PreservesKappaWidePullbacks F κ := by
  intro I hI A D f
  have := hHas I hI
  exact ⟨Limits.limit.cone (Limits.WidePullbackShape.wideCospan A D f),
    ⟨Limits.limit.isLimit (Limits.WidePullbackShape.wideCospan A D f)⟩,
    hPres I hI (Limits.limit.isLimit (Limits.WidePullbackShape.wideCospan A D f))⟩

private lemma preservesKappaDirectedSup_of_le_iff {P Q : Type u₂}
    (cP₁ : CompleteLattice P) (cQ₁ : CompleteLattice Q)
    (cP₂ : CompleteLattice P) (cQ₂ : CompleteLattice Q)
    (hP : ∀ x y : P, @LE.le _ cP₂.toLE x y ↔ @LE.le _ cP₁.toLE x y)
    (hQ : ∀ x y : Q, @LE.le _ cQ₂.toLE x y ↔ @LE.le _ cQ₁.toLE x y)
    {κ : Cardinal.{u₂}} {φ : P → Q}
    (h : @PreservesKappaDirectedSup _ _ cP₂ cQ₂ κ φ) :
    @PreservesKappaDirectedSup _ _ cP₁ cQ₁ κ φ := by
  let _ := cP₁
  let _ := cQ₁
  refine preservesKappaDirectedSup_iff.mpr fun T hT ↦ ?_
  have hT' : @IsKappaDirected _ cP₂.toPreorder κ T :=
    (@isKappaDirected_iff _ cP₂.toPreorder κ T).mpr fun I hI g hg ↦ by
      obtain ⟨s, hs, hle⟩ := isKappaDirected_iff.mp hT I hI g hg
      exact ⟨s, hs, fun i ↦ (hP _ _).mpr (hle i)⟩
  have hsupP : @sSup _ cP₂.toSupSet T = sSup T := by
    refine le_antisymm ?_ ?_
    · exact (hP _ _).mp (@sSup_le _ cP₂.toCompleteSemilatticeSup T (sSup T)
        fun a ha ↦ (hP _ _).mpr (le_sSup ha))
    · exact sSup_le fun a ha ↦ (hP _ _).mp (@le_sSup _ cP₂.toCompleteSemilatticeSup T a ha)
  have hsupQ : @sSup _ cQ₂.toSupSet (φ '' T) = sSup (φ '' T) := by
    refine le_antisymm ?_ ?_
    · exact (hQ _ _).mp (@sSup_le _ cQ₂.toCompleteSemilatticeSup (φ '' T) (sSup (φ '' T))
        fun b hb ↦ (hQ _ _).mpr (le_sSup hb))
    · exact sSup_le fun b hb ↦ (hQ _ _).mp (@le_sSup _ cQ₂.toCompleteSemilatticeSup (φ '' T) b hb)
  rw [← hsupP, ← hsupQ]
  exact (@preservesKappaDirectedSup_iff _ _ cP₂ cQ₂ κ φ).mp h T hT'

/-- Transfer `PreservesKappaDirectedSup` from arbitrary order-compatible fiberwise
`CompleteLattice` instances on `G.obj A` and `G.obj B` to the canonical `fiberCompleteLattice`
instances. -/
lemma preservesKappaDirectedSup_toFiber {G : StrictPosetFunctor.{w, v, u, u₂} C}
    [HasCompleteFibers G] {κ : Cardinal.{u₂}} {A B : C} (f : A ⟶ B)
    (cA : CompleteLattice (G.obj A)) (cB : CompleteLattice (G.obj B))
    (hA : ∀ x y : G.obj A, @LE.le _ cA.toLE x y ↔ x ≤ y)
    (hB : ∀ x y : G.obj B, @LE.le _ cB.toLE x y ↔ x ≤ y)
    (h : @PreservesKappaDirectedSup _ _ cA cB κ (G.map f)) :
    @PreservesKappaDirectedSup _ _ (fiberCompleteLattice G A) (fiberCompleteLattice G B)
      κ (G.map f) :=
  preservesKappaDirectedSup_of_le_iff (fiberCompleteLattice G A) (fiberCompleteLattice G B)
    cA cB (fun x y ↦ hA x y) (fun x y ↦ hB x y) h

variable {F : StrictPosetFunctor.{w, v, u, u₁} C}
variable {G : StrictPosetFunctor.{w, v, u, u₂} C} [HasCompleteFibers G]

private def monadSupSet (l : LaxSigmaTrans F.toStrictPseudofunctor G (MorphismSet.empty C))
    (A : C) (x : F.obj A) : Set (G.obj A) :=
  { v | ∃ (B : C) (g : B ⟶ A) (y : F.obj B), F.map g y ≤ x ∧ v = G.map g ((l.app B).obj y) }

private lemma monadSupFormula_eq_sSup
    (l : LaxSigmaTrans F.toStrictPseudofunctor G (MorphismSet.empty C))
    (A : C) (x : F.obj A) :
    monadSupFormula (LaxSigmaTrans.forget l) A x = sSup (monadSupSet l A x) := by
  rw [monadSupFormula_def]
  simp only [forget_lax_app_poset]
  refine le_antisymm
    (iSup_le fun B ↦ iSup_le fun g ↦ iSup_le fun y ↦ iSup_le fun h ↦ le_sSup ⟨B, g, y, h, rfl⟩)
    (sSup_le ?_)
  rintro _ ⟨B, g, y, h, rfl⟩
  exact le_iSup_of_le B <| le_iSup_of_le g <| le_iSup_of_le y <| le_iSup_of_le h le_rfl

omit [HasCompleteFibers G] in
private lemma isKappaDirected_monadSupSet {κ : Cardinal.{u₂}}
    (hF1 : ∀ (A : C) (x : F.obj A), WeaklyFinal (laxLiftEqSliceIncl F A x))
    (hF2 : PreservesKappaWidePullbacks F κ)
    (l : LaxSigmaTrans F.toStrictPseudofunctor G (MorphismSet.empty C))
    (A : C) (x : F.obj A) :
    IsKappaDirected κ (monadSupSet l A x) := by
  refine isKappaDirected_iff.mpr fun I hI v hv ↦ ?_
  have hstep : ∀ i : I, ∃ (B' : C) (g' : B' ⟶ A) (y' : F.obj B'),
      F.map g' y' = x ∧
        ∃ (B : C) (g : B ⟶ A) (y : F.obj B) (s : B' ⟶ B),
          Nonempty (s ≫ g ⟶ g') ∧ y ≤ F.map s y' ∧ v i = G.map g ((l.app B).obj y) := fun i ↦ by
    obtain ⟨B, g, y, hgy, hvi⟩ := hv i
    obtain ⟨B', g', y', hg', s, hα, hy⟩ :=
      (weaklyFinal_laxLiftEqSliceIncl_iff F A x).mp (hF1 A x) B g y hgy
    exact ⟨B', g', y', hg', B, g, y, s, hα, hy, hvi⟩
  let B' : I → C := fun i ↦ Classical.choose (hstep i)
  let g' : ∀ i : I, B' i ⟶ A := fun i ↦ Classical.choose (Classical.choose_spec (hstep i))
  let y' : ∀ i : I, F.obj (B' i) :=
    fun i ↦ Classical.choose (Classical.choose_spec (Classical.choose_spec (hstep i)))
  have hy'spec : ∀ i : I, F.map (g' i) (y' i) = x ∧
      ∃ (B : C) (g : B ⟶ A) (y : F.obj B) (s : B' i ⟶ B),
        Nonempty (s ≫ g ⟶ g' i) ∧ y ≤ F.map s (y' i) ∧ v i = G.map g ((l.app B).obj y) :=
    fun i ↦ Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hstep i)))
  obtain ⟨c, _, hc⟩ := hF2 I hI g'
  obtain ⟨z, ⟨hz_base, hz_π⟩, _⟩ := hc x y' (fun i ↦ (hy'spec i).1)
  refine ⟨G.map c.base ((l.app c.pt).obj z), ⟨c.pt, c.base, z, le_of_eq hz_base, rfl⟩, fun i ↦ ?_⟩
  obtain ⟨B, g, y, s, ⟨α⟩, hy, hvi⟩ := (hy'spec i).2
  calc v i
      = G.map g ((l.app B).obj y) := hvi
    _ ≤ G.map g ((l.app B).obj (F.map s (y' i))) :=
        G.map_mono g (l.toSigmaTrans.app_mono (@homOfLE (F.obj B) _ y (F.map s (y' i)) hy))
    _ = G.map g ((l.app B).obj (F.map s (F.map (c.π i) z))) := by rw [hz_π i]
    _ = G.map g ((l.app B).obj (F.map (c.π i ≫ s) z)) := by rw [F.map_comp_apply]
    _ ≤ G.map g (G.map (c.π i ≫ s) ((l.app c.pt).obj z)) := G.map_mono g (l.lax (c.π i ≫ s) z)
    _ = G.map ((c.π i ≫ s) ≫ g) ((l.app c.pt).obj z) := (G.map_comp_apply _ _ _).symm
    _ = G.map (c.π i ≫ (s ≫ g)) ((l.app c.pt).obj z) := by rw [Strict.assoc]
    _ ≤ G.map (c.π i ≫ g' i) ((l.app c.pt).obj z) := G.map₂_apply (c.π i ◁ α) _
    _ = G.map c.base ((l.app c.pt).obj z) := by rw [c.condition i]

private lemma map_monadSupFormula_eq {κ : Cardinal.{u₂}} (hκ : κ.IsRegular)
    (hG1 : ∀ {A B : C} (f : A ⟶ B), PreservesKappaDirectedSup κ (G.map f))
    (hF1 : ∀ (A : C) (x : F.obj A), WeaklyFinal (laxLiftEqSliceIncl F A x))
    (hF2 : PreservesKappaWidePullbacks F κ)
    (l : LaxSigmaTrans F.toStrictPseudofunctor G (MorphismSet.empty C))
    {A B : C} (f : A ⟶ B) (x : F.obj A) :
    G.map f (monadSupFormula (LaxSigmaTrans.forget l) A x) =
      monadSupFormula (LaxSigmaTrans.forget l) B (F.map f x) := by
  have hdir : IsKappaDirected κ (monadSupSet l A x) :=
    isKappaDirected_monadSupSet hF1 hF2 l A x
  rw [monadSupFormula_eq_sSup l A x, preservesKappaDirectedSup_iff.mp (hG1 f) _ hdir]
  refine le_antisymm ?_ ?_
  · refine sSup_le ?_
    rintro _ ⟨_, ⟨D, g, y, hgy, rfl⟩, rfl⟩
    rw [monadSupFormula_def, ← G.map_comp_apply]
    simp only [forget_lax_app_poset]
    have hgf : F.map (g ≫ f) y ≤ F.map f x := by
      rw [F.map_comp_apply]; exact F.map_mono f hgy
    exact le_iSup_of_le D <| le_iSup_of_le (g ≫ f) <| le_iSup_of_le y <| le_iSup_of_le hgf le_rfl
  · rw [monadSupFormula_def]
    simp only [forget_lax_app_poset]
    refine iSup_le fun D ↦ iSup_le fun g ↦ iSup_le fun y ↦ iSup_le fun hgy ↦ ?_
    obtain ⟨D', g', y', hg', s, ⟨α⟩, hy⟩ :=
      (weaklyFinal_laxLiftEqSliceIncl_iff F B (F.map f x)).mp (hF1 B (F.map f x)) D g y hgy
    have h2 : Cardinal.mk (ULift.{u₂} Bool) < κ := by simpa using hκ.nat_lt 2
    let E : ULift.{u₂} Bool → C := fun b ↦ match b with | ⟨true⟩ => A | ⟨false⟩ => D'
    let φ : ∀ b : ULift.{u₂} Bool, E b ⟶ B :=
      fun b ↦ match b with | ⟨true⟩ => f | ⟨false⟩ => g'
    let w : ∀ b : ULift.{u₂} Bool, F.obj (E b) :=
      fun b ↦ match b with | ⟨true⟩ => x | ⟨false⟩ => y'
    have hw : ∀ b : ULift.{u₂} Bool, F.map (φ b) (w b) = F.map f x := by
      rintro ⟨_ | _⟩
      · exact hg'
      · rfl
    obtain ⟨c, _, hc⟩ := hF2 (ULift.{u₂} Bool) h2 φ
    obtain ⟨z, ⟨_, hz_π⟩, _⟩ := hc (F.map f x) w hw
    let p₁ : c.pt ⟶ A := c.π ⟨true⟩
    let p₂ : c.pt ⟶ D' := c.π ⟨false⟩
    have hp₁ : F.map p₁ z = x := hz_π ⟨true⟩
    have hp₂ : F.map p₂ z = y' := hz_π ⟨false⟩
    have hcomm : p₂ ≫ g' = p₁ ≫ f :=
      (c.condition ⟨false⟩).trans (c.condition ⟨true⟩).symm
    calc G.map g ((l.app D).obj y)
        ≤ G.map g ((l.app D).obj (F.map s y')) :=
          G.map_mono g (l.toSigmaTrans.app_mono (@homOfLE (F.obj D) _ y (F.map s y') hy))
      _ = G.map g ((l.app D).obj (F.map s (F.map p₂ z))) := by rw [hp₂]
      _ = G.map g ((l.app D).obj (F.map (p₂ ≫ s) z)) := by rw [F.map_comp_apply]
      _ ≤ G.map g (G.map (p₂ ≫ s) ((l.app c.pt).obj z)) := G.map_mono g (l.lax (p₂ ≫ s) z)
      _ = G.map ((p₂ ≫ s) ≫ g) ((l.app c.pt).obj z) := (G.map_comp_apply _ _ _).symm
      _ = G.map (p₂ ≫ (s ≫ g)) ((l.app c.pt).obj z) := by rw [Strict.assoc]
      _ ≤ G.map (p₂ ≫ g') ((l.app c.pt).obj z) := G.map₂_apply (p₂ ◁ α) _
      _ = G.map (p₁ ≫ f) ((l.app c.pt).obj z) := by rw [hcomm]
      _ = G.map f (G.map p₁ ((l.app c.pt).obj z)) := G.map_comp_apply p₁ f _
      _ ≤ sSup (G.map f '' monadSupSet l A x) :=
          le_sSup ⟨G.map p₁ ((l.app c.pt).obj z), ⟨c.pt, p₁, z, le_of_eq hp₁, rfl⟩, rfl⟩

/-- Theorem 4.8, explicit join formula: under `(G1)`, `(F1)`, `(F2)`,
`laxBar` on `∅`-transformations is given pointwise by `monadSupFormula`. -/
theorem monadFormula_app_obj {κ : Cardinal.{u₂}} (hκ : κ.IsRegular)
    (hG1 : ∀ {A B : C} (f : A ⟶ B), PreservesKappaDirectedSup κ (G.map f))
    (hF1 : ∀ (A : C) (x : F.obj A), WeaklyFinal (laxLiftEqSliceIncl F A x))
    (hF2 : PreservesKappaWidePullbacks F κ)
    (l : LaxSigmaTrans F.toStrictPseudofunctor G (MorphismSet.empty C))
    (A : C) (x : F.obj A) :
    ((laxBar preservesNonemptyInfOn_empty preservesInfOn_empty.hasColaxTop l).app A).obj x =
      monadSupFormula (LaxSigmaTrans.forget l) A x := by
  let τ : ColaxSigmaTrans F.toStrictPseudofunctor G (MorphismSet.empty C) :=
    { app := fun A ↦
        { obj := monadSupFormula (LaxSigmaTrans.forget l) A
          map := fun {x₁ x₂} h ↦
            homOfLE (monadSupFormula_mono (LaxSigmaTrans.forget l) A
              (@leOfHom (F.obj A) _ x₁ x₂ h))
          map_id := fun _ ↦ Subsingleton.elim _ _
          map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
      strict_mem := fun hf ↦ False.elim hf
      colax := fun f y ↦ (map_monadSupFormula_eq hκ hG1 hF1 hF2 l f y).le }
  have hτ : τ = laxBar preservesNonemptyInfOn_empty preservesInfOn_empty.hasColaxTop l :=
    colax_eq_laxBar_of_monadSupFormula preservesNonemptyInfOn_empty
      preservesInfOn_empty.hasColaxTop l τ (fun _ _ ↦ rfl)
  rw [← hτ]

/-- Theorem 4.8, strictness part: under `(G1)`, `(F1)`, `(F2)`,
`laxBar` of every lax `∅`-transformation is strict. -/
theorem monadFormula_isStrictColax {κ : Cardinal.{u₂}} (hκ : κ.IsRegular)
    (hG1 : ∀ {A B : C} (f : A ⟶ B), PreservesKappaDirectedSup κ (G.map f))
    (hF1 : ∀ (A : C) (x : F.obj A), WeaklyFinal (laxLiftEqSliceIncl F A x))
    (hF2 : PreservesKappaWidePullbacks F κ)
    (l : LaxSigmaTrans F.toStrictPseudofunctor G (MorphismSet.empty C)) :
    IsStrictColax (laxBar preservesNonemptyInfOn_empty preservesInfOn_empty.hasColaxTop l) := by
  refine (isStrictColax_iff _).mpr fun {A B} f x ↦ ?_
  let x' : F.obj A := x
  change G.map f
      (((laxBar preservesNonemptyInfOn_empty preservesInfOn_empty.hasColaxTop l).app A).obj x') =
    ((laxBar preservesNonemptyInfOn_empty preservesInfOn_empty.hasColaxTop l).app B).obj
      (F.map f x')
  rw [monadFormula_app_obj hκ hG1 hF1 hF2 l A x',
    monadFormula_app_obj hκ hG1 hF1 hF2 l B (F.map f x')]
  exact map_monadSupFormula_eq hκ hG1 hF1 hF2 l f x'

/-- Theorem 4.8: `(F, G, ∅)` satisfies the strictness condition under
`(G1)`, `(F1)`, `(F2)`. -/
theorem monadFormula_satisfiesStrictness_empty {κ : Cardinal.{u₂}} (hκ : κ.IsRegular)
    (hG1 : ∀ {A B : C} (f : A ⟶ B), PreservesKappaDirectedSup κ (G.map f))
    (hF1 : ∀ (A : C) (x : F.obj A), WeaklyFinal (laxLiftEqSliceIncl F A x))
    (hF2 : PreservesKappaWidePullbacks F κ) :
    SatisfiesStrictness (F := F.toStrictPseudofunctor) (G := G) (S := MorphismSet.empty C)
      preservesNonemptyInfOn_empty preservesInfOn_empty.hasColaxTop :=
  (satisfiesStrictness_iff _ _).mpr fun l ↦ monadFormula_isStrictColax hκ hG1 hF1 hF2 l

/-- Remark 4.9: Combining Theorem 4.8 with Proposition 4.1, `(F, G, S)` satisfies the strictness
condition for any morphism set `S` admitting nonempty-meet preservation and a colax top. -/
theorem monadFormula_satisfiesStrictness {S : MorphismSet C}
    {κ : Cardinal.{u₂}} (hκ : κ.IsRegular)
    (hG1 : ∀ {A B : C} (f : A ⟶ B), PreservesKappaDirectedSup κ (G.map f))
    (hF1 : ∀ (A : C) (x : F.obj A), WeaklyFinal (laxLiftEqSliceIncl F A x))
    (hF2 : PreservesKappaWidePullbacks F κ)
    (hInf : PreservesNonemptyInfOn G S) (hTop : HasColaxTop F.toStrictPseudofunctor G S) :
    SatisfiesStrictness (F := F.toStrictPseudofunctor) (G := G) (S := S) hInf hTop :=
  satisfiesStrictness_of_empty hInf hTop
    (monadFormula_satisfiesStrictness_empty hκ hG1 hF1 hF2)

/-- Remark 4.9, explicit formula for general `S`: `laxBar` of any lax `S`-transformation is
given pointwise by `monadSupFormula`. -/
theorem monadFormula_app_obj_of_sigma {S : MorphismSet C}
    {κ : Cardinal.{u₂}} (hκ : κ.IsRegular)
    (hG1 : ∀ {A B : C} (f : A ⟶ B), PreservesKappaDirectedSup κ (G.map f))
    (hF1 : ∀ (A : C) (x : F.obj A), WeaklyFinal (laxLiftEqSliceIncl F A x))
    (hF2 : PreservesKappaWidePullbacks F κ)
    (hInf : PreservesNonemptyInfOn G S) (hTop : HasColaxTop F.toStrictPseudofunctor G S)
    (l : LaxSigmaTrans F.toStrictPseudofunctor G S) (A : C) (x : F.obj A) :
    ((laxBar hInf hTop l).app A).obj x = monadSupFormula (LaxSigmaTrans.forget l) A x := by
  rw [laxBar_app_obj_eq_laxBar_empty hInf hTop
    (monadFormula_satisfiesStrictness_empty hκ hG1 hF1 hF2) l A x,
    monadFormula_app_obj hκ hG1 hF1 hF2 l.toEmpty A x,
    monadSupFormula_def, monadSupFormula_def]
  simp only [forget_lax_app_poset, toEmpty_lax_app_poset]

end Theorem48

end Papers.arxiv_2210_01720

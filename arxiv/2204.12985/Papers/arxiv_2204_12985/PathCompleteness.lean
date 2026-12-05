module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni de Felice, Bob Coecke, "Quantum
   Linear Optics via String Diagrams", arXiv:2204.12985, https://arxiv.org/abs/2204.12985, DOI:
   https://doi.org/10.4204/EPTCS.394.6. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Papers.arxiv_2204_12985.LinearOptics
public import Papers.arxiv_2204_12985.PathCalculus

import Mathlib.Tactic.CategoryTheory.Coherence

/-!
# Symmetric Structure and Linear Optics Factoring for `Path` (Section 2.2)

This module equips `Path` with its symmetric monoidal structure (`SymmetricCategory Path`),
verifies that `pathInterp : Path ⥤ MatPlus` is braided, and constructs the strong monoidal functor
$F : \mathbf{LO} \to \mathbf{Path}$ factoring the classical interpretation
$\mathcal{U} = F \circ \mathcal{C}$ (Proposition 2.3,
`main.tex`, lines 317–326).

## Main definitions

* `Papers.arxiv_2204_12985.instSymmetricCategoryPath`: symmetric monoidal structure on `Path`.
* `Papers.arxiv_2204_12985.loToPath`: Proposition 2.3, the strong monoidal functor
  $F : \mathbf{LO} \to \mathbf{Path}$.

## Main results

* `Papers.arxiv_2204_12985.pathBialgebra`: bialgebra law in `Path` phrased via `tensorμ`.
* `Papers.arxiv_2204_12985.loToPath_comp_pathInterp`: Proposition 2.3,
  `loToPath ⋙ pathInterp = classicalInterp`.
-/

public section

open CategoryTheory MonoidalCategory BraidedCategory
open scoped Matrix

namespace Papers.arxiv_2204_12985

/-! ### Symmetric Monoidal Structure on `Path` -/

private abbrev mkPathObj : FreeMonoidalCategory pathSig.Obj → Path
  | .unit => 𝟙_ Path
  | .of _ => pathMode
  | .tensor X Y => mkPathObj X ⊗ mkPathObj Y

private lemma mkPathObj_as_as (X : FreeMonoidalCategory pathSig.Obj) : (mkPathObj X).as.as = X := by
  induction X with
  | unit => rfl
  | of u => cases u; rfl
  | tensor X₁ X₂ ih₁ ih₂ => exact congrArg₂ FreeMonoidalCategory.tensor ih₁ ih₂

private lemma mkPathObj_eq (X : FreeMonoidalCategory pathSig.Obj) :
    mkPathObj X = toPath.obj ⟨X⟩ := by
  induction X with
  | unit => exact CategoryTheory.Quotient.tensorUnit_eq
  | of u => cases u; rfl
  | tensor X₁ X₂ ih₁ ih₂ =>
    change mkPathObj X₁ ⊗ mkPathObj X₂ = toPath.obj (⟨X₁⟩ ⊗ ⟨X₂⟩)
    rw [ih₁, ih₂, CategoryTheory.Quotient.obj_tensorObj_obj]

private lemma mkPathObj_path (X : Path) : mkPathObj X.as.as = X := by
  cases X with | mk Xr =>
  cases Xr with | mk Xf =>
  exact mkPathObj_eq Xf

private def swapModeRightAux : (Y : FreeMonoidalCategory pathSig.Obj) →
    (pathMode ⊗ mkPathObj Y ⟶ mkPathObj Y ⊗ pathMode)
  | .unit => (ρ_ pathMode).hom ≫ (λ_ pathMode).inv
  | .of _ => pathSigma
  | .tensor Y₁ Y₂ =>
      (α_ pathMode (mkPathObj Y₁) (mkPathObj Y₂)).inv ≫
        (swapModeRightAux Y₁ ▷ mkPathObj Y₂) ≫
        (α_ (mkPathObj Y₁) pathMode (mkPathObj Y₂)).hom ≫
        (mkPathObj Y₁ ◁ swapModeRightAux Y₂) ≫
        (α_ (mkPathObj Y₁) (mkPathObj Y₂) pathMode).inv

private def swapRightModeAux : (X : FreeMonoidalCategory pathSig.Obj) →
    (mkPathObj X ⊗ pathMode ⟶ pathMode ⊗ mkPathObj X)
  | .unit => (λ_ pathMode).hom ≫ (ρ_ pathMode).inv
  | .of _ => pathSigma
  | .tensor X₁ X₂ =>
      (α_ (mkPathObj X₁) (mkPathObj X₂) pathMode).hom ≫
        (mkPathObj X₁ ◁ swapRightModeAux X₂) ≫
        (α_ (mkPathObj X₁) pathMode (mkPathObj X₂)).inv ≫
        (swapRightModeAux X₁ ▷ mkPathObj X₂) ≫
        (α_ pathMode (mkPathObj X₁) (mkPathObj X₂)).hom

private lemma swapModeRight_comp_swapRightMode (Y : FreeMonoidalCategory pathSig.Obj) :
    swapModeRightAux Y ≫ swapRightModeAux Y = 𝟙 (pathMode ⊗ mkPathObj Y) := by
  induction Y with
  | unit =>
    dsimp only [swapModeRightAux, swapRightModeAux, mkPathObj]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id]
  | of _ => exact pathSigma_invol
  | tensor Y₁ Y₂ ih₁ ih₂ =>
    simp only [swapModeRightAux, swapRightModeAux, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← whiskerLeft_comp_assoc, ih₂, whiskerLeft_id, Category.id_comp,
      Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, ih₁, id_whiskerRight, Category.id_comp,
      Iso.inv_hom_id]

private lemma swapRightMode_comp_swapModeRight (X : FreeMonoidalCategory pathSig.Obj) :
    swapRightModeAux X ≫ swapModeRightAux X = 𝟙 (mkPathObj X ⊗ pathMode) := by
  induction X with
  | unit =>
    dsimp only [swapModeRightAux, swapRightModeAux, mkPathObj]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id]
  | of _ => exact pathSigma_invol
  | tensor X₁ X₂ ih₁ ih₂ =>
    simp only [swapRightModeAux, swapModeRightAux, Category.assoc, Iso.hom_inv_id_assoc]
    rw [← comp_whiskerRight_assoc, ih₁, id_whiskerRight, Category.id_comp,
      Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, ih₂, whiskerLeft_id, Category.id_comp,
      Iso.hom_inv_id]

private lemma swapRightModeAux_natural_iso {X Y : FreeMonoidalCategory pathSig.Obj}
    (e : mkPathObj X ≅ mkPathObj Y)
    (h : (e.hom ▷ pathMode) ≫ swapRightModeAux Y = swapRightModeAux X ≫ (pathMode ◁ e.hom)) :
    (e.inv ▷ pathMode) ≫ swapRightModeAux X = swapRightModeAux Y ≫ (pathMode ◁ e.inv) := by
  calc (e.inv ▷ pathMode) ≫ swapRightModeAux X
      = (e.inv ▷ pathMode) ≫ swapRightModeAux X ≫ (pathMode ◁ e.hom) ≫ (pathMode ◁ e.inv) := by
        rw [← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id, Category.comp_id]
    _ = (e.inv ▷ pathMode) ≫ (e.hom ▷ pathMode) ≫ swapRightModeAux Y ≫ (pathMode ◁ e.inv) := by
        rw [← Category.assoc (swapRightModeAux X), ← h, Category.assoc]
    _ = swapRightModeAux Y ≫ (pathMode ◁ e.inv) := by
        rw [← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]

private lemma swapRightModeAux_natural_assoc (X Y Z : FreeMonoidalCategory pathSig.Obj) :
    ((α_ (mkPathObj X) (mkPathObj Y) (mkPathObj Z)).hom ▷ pathMode) ≫
        swapRightModeAux (X.tensor (Y.tensor Z)) =
      swapRightModeAux ((X.tensor Y).tensor Z) ≫
        (pathMode ◁ (α_ (mkPathObj X) (mkPathObj Y) (mkPathObj Z)).hom) := by
  simp only [swapRightModeAux, mkPathObj, whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  have h1 : ((α_ (mkPathObj X) (mkPathObj Y) (mkPathObj Z)).hom ▷ pathMode) ≫
      (α_ (mkPathObj X) (mkPathObj Y ⊗ mkPathObj Z) pathMode).hom ≫
      (mkPathObj X ◁ (α_ (mkPathObj Y) (mkPathObj Z) pathMode).hom) =
      (α_ (mkPathObj X ⊗ mkPathObj Y) (mkPathObj Z) pathMode).hom ≫
      (α_ (mkPathObj X) (mkPathObj Y) (mkPathObj Z ⊗ pathMode)).hom := by
    monoidal_coherence
  have h2 : (α_ (mkPathObj X) (mkPathObj Y) (mkPathObj Z ⊗ pathMode)).hom ≫
      (mkPathObj X ◁ (mkPathObj Y ◁ swapRightModeAux Z)) =
      ((mkPathObj X ⊗ mkPathObj Y) ◁ swapRightModeAux Z) ≫
      (α_ (mkPathObj X) (mkPathObj Y) (pathMode ⊗ mkPathObj Z)).hom :=
    (associator_naturality_right (mkPathObj X) (mkPathObj Y) (swapRightModeAux Z)).symm
  have h3 : (α_ (mkPathObj X) (mkPathObj Y) (pathMode ⊗ mkPathObj Z)).hom ≫
      (mkPathObj X ◁ (α_ (mkPathObj Y) pathMode (mkPathObj Z)).inv) =
      (α_ (mkPathObj X ⊗ mkPathObj Y) pathMode (mkPathObj Z)).inv ≫
      ((α_ (mkPathObj X) (mkPathObj Y) pathMode).hom ▷ mkPathObj Z) ≫
      (α_ (mkPathObj X) (mkPathObj Y ⊗ pathMode) (mkPathObj Z)).hom := by
    monoidal_coherence
  have h4 : (α_ (mkPathObj X) (mkPathObj Y ⊗ pathMode) (mkPathObj Z)).hom ≫
      (mkPathObj X ◁ (swapRightModeAux Y ▷ mkPathObj Z)) =
      ((mkPathObj X ◁ swapRightModeAux Y) ▷ mkPathObj Z) ≫
      (α_ (mkPathObj X) (pathMode ⊗ mkPathObj Y) (mkPathObj Z)).hom :=
    (associator_naturality_middle (mkPathObj X) (swapRightModeAux Y) (mkPathObj Z)).symm
  have h5 : (α_ (mkPathObj X) (pathMode ⊗ mkPathObj Y) (mkPathObj Z)).hom ≫
      (mkPathObj X ◁ (α_ pathMode (mkPathObj Y) (mkPathObj Z)).hom) ≫
      (α_ (mkPathObj X) pathMode (mkPathObj Y ⊗ mkPathObj Z)).inv =
      ((α_ (mkPathObj X) pathMode (mkPathObj Y)).inv ▷ mkPathObj Z) ≫
      (α_ (mkPathObj X ⊗ pathMode) (mkPathObj Y) (mkPathObj Z)).hom := by
    monoidal_coherence
  have h6 : (α_ (mkPathObj X ⊗ pathMode) (mkPathObj Y) (mkPathObj Z)).hom ≫
      (swapRightModeAux X ▷ (mkPathObj Y ⊗ mkPathObj Z)) =
      ((swapRightModeAux X ▷ mkPathObj Y) ▷ mkPathObj Z) ≫
      (α_ (pathMode ⊗ mkPathObj X) (mkPathObj Y) (mkPathObj Z)).hom :=
    (associator_naturality_left (swapRightModeAux X) (mkPathObj Y) (mkPathObj Z)).symm
  have h7 : (α_ (pathMode ⊗ mkPathObj X) (mkPathObj Y) (mkPathObj Z)).hom ≫
      (α_ pathMode (mkPathObj X) (mkPathObj Y ⊗ mkPathObj Z)).hom =
      ((α_ pathMode (mkPathObj X) (mkPathObj Y)).hom ▷ mkPathObj Z) ≫
      (α_ pathMode (mkPathObj X ⊗ mkPathObj Y) (mkPathObj Z)).hom ≫
      (pathMode ◁ (α_ (mkPathObj X) (mkPathObj Y) (mkPathObj Z)).hom) := by
    monoidal_coherence
  rw [reassoc_of% h1, reassoc_of% h2, reassoc_of% h3, reassoc_of% h4, reassoc_of% h5,
    reassoc_of% h6, h7]

private lemma swapRightModeAux_natural_leftUnitor (X : FreeMonoidalCategory pathSig.Obj) :
    ((λ_ (mkPathObj X)).hom ▷ pathMode) ≫ swapRightModeAux X =
      swapRightModeAux (.tensor .unit X) ≫ (pathMode ◁ (λ_ (mkPathObj X)).hom) := by
  simp only [swapRightModeAux, mkPathObj, Category.assoc]
  have h1 : (α_ (𝟙_ Path) (mkPathObj X) pathMode).hom ≫ (𝟙_ Path ◁ swapRightModeAux X) =
      ((λ_ (mkPathObj X)).hom ▷ pathMode) ≫ swapRightModeAux X ≫
      (λ_ (pathMode ⊗ mkPathObj X)).inv := by
    have hn : (𝟙_ Path ◁ swapRightModeAux X) ≫ (λ_ (pathMode ⊗ mkPathObj X)).hom =
        (λ_ (mkPathObj X ⊗ pathMode)).hom ≫ swapRightModeAux X :=
      leftUnitor_naturality (swapRightModeAux X)
    have hcoh : (α_ (𝟙_ Path) (mkPathObj X) pathMode).hom ≫ (λ_ (mkPathObj X ⊗ pathMode)).hom =
        (λ_ (mkPathObj X)).hom ▷ pathMode := by
      monoidal_coherence
    rw [← Category.comp_id (𝟙_ Path ◁ swapRightModeAux X),
      ← Iso.hom_inv_id (λ_ (pathMode ⊗ mkPathObj X)),
      ← Category.assoc (𝟙_ Path ◁ swapRightModeAux X), hn, ← Category.assoc, ← Category.assoc,
      hcoh, Category.assoc]
  have h2 : (λ_ (pathMode ⊗ mkPathObj X)).inv ≫ (α_ (𝟙_ Path) pathMode (mkPathObj X)).inv ≫
      (((λ_ pathMode).hom ≫ (ρ_ pathMode).inv) ▷ mkPathObj X) ≫
      (α_ pathMode (𝟙_ Path) (mkPathObj X)).hom ≫
      (pathMode ◁ (λ_ (mkPathObj X)).hom) = 𝟙 (pathMode ⊗ mkPathObj X) := by
    simp only [comp_whiskerRight, Category.assoc]
    monoidal_coherence
  rw [reassoc_of% h1, h2, Category.comp_id]

private lemma swapRightModeAux_natural_rightUnitor (X : FreeMonoidalCategory pathSig.Obj) :
    ((ρ_ (mkPathObj X)).hom ▷ pathMode) ≫ swapRightModeAux X =
      swapRightModeAux (.tensor X .unit) ≫ (pathMode ◁ (ρ_ (mkPathObj X)).hom) := by
  simp only [swapRightModeAux, mkPathObj, Category.assoc]
  have h1 : (α_ (mkPathObj X) (𝟙_ Path) pathMode).hom ≫
      (mkPathObj X ◁ ((λ_ pathMode).hom ≫ (ρ_ pathMode).inv)) ≫
      (α_ (mkPathObj X) pathMode (𝟙_ Path)).inv =
      ((ρ_ (mkPathObj X)).hom ▷ pathMode) ≫ (ρ_ (mkPathObj X ⊗ pathMode)).inv := by
    simp only [whiskerLeft_comp, Category.assoc]
    monoidal_coherence
  have h2 : (ρ_ (mkPathObj X ⊗ pathMode)).inv ≫ (swapRightModeAux X ▷ 𝟙_ Path) ≫
      (α_ pathMode (mkPathObj X) (𝟙_ Path)).hom ≫
      (pathMode ◁ (ρ_ (mkPathObj X)).hom) = swapRightModeAux X := by
    have hn : (swapRightModeAux X ▷ 𝟙_ Path) ≫ (ρ_ (pathMode ⊗ mkPathObj X)).hom =
        (ρ_ (mkPathObj X ⊗ pathMode)).hom ≫ swapRightModeAux X :=
      rightUnitor_naturality (swapRightModeAux X)
    have hcoh : (α_ pathMode (mkPathObj X) (𝟙_ Path)).hom ≫ (pathMode ◁ (ρ_ (mkPathObj X)).hom) =
        (ρ_ (pathMode ⊗ mkPathObj X)).hom := by
      monoidal_coherence
    rw [hcoh, hn, Iso.inv_hom_id_assoc]
  rw [reassoc_of% h1, h2]

private lemma swapRightModeAux_natural_whiskerLeft (X : FreeMonoidalCategory pathSig.Obj)
    {Y₁ Y₂ : FreeMonoidalCategory pathSig.Obj} (f : mkPathObj Y₁ ⟶ mkPathObj Y₂)
    (hf : (f ▷ pathMode) ≫ swapRightModeAux Y₂ = swapRightModeAux Y₁ ≫ (pathMode ◁ f)) :
    ((mkPathObj X ◁ f) ▷ pathMode) ≫ swapRightModeAux (.tensor X Y₂) =
      swapRightModeAux (.tensor X Y₁) ≫ (pathMode ◁ (mkPathObj X ◁ f)) := by
  simp only [swapRightModeAux, Category.assoc]
  rw [associator_naturality_middle_assoc (mkPathObj X) f pathMode, ← whiskerLeft_comp_assoc, hf,
    whiskerLeft_comp_assoc, associator_inv_naturality_right_assoc (mkPathObj X) pathMode f,
    whisker_exchange_assoc, associator_naturality_right]

private lemma swapRightModeAux_natural_whiskerRight {X₁ X₂ : FreeMonoidalCategory pathSig.Obj}
    (f : mkPathObj X₁ ⟶ mkPathObj X₂) (Y : FreeMonoidalCategory pathSig.Obj)
    (hf : (f ▷ pathMode) ≫ swapRightModeAux X₂ = swapRightModeAux X₁ ≫ (pathMode ◁ f)) :
    ((f ▷ mkPathObj Y) ▷ pathMode) ≫ swapRightModeAux (.tensor X₂ Y) =
      swapRightModeAux (.tensor X₁ Y) ≫ (pathMode ◁ (f ▷ mkPathObj Y)) := by
  simp only [swapRightModeAux, Category.assoc]
  rw [associator_naturality_left_assoc f (mkPathObj Y) pathMode, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc f pathMode (mkPathObj Y), ← comp_whiskerRight_assoc, hf,
    comp_whiskerRight_assoc, associator_naturality_middle]

private lemma eqToHom_conj_assoc_hom {a b c x y z : Path}
    (hx : a = x) (hy : b = y) (hz : c = z) :
    eqToHom (by rw [hx, hy, hz]) ≫ (α_ x y z).hom ≫
      eqToHom (by rw [hx, hy, hz]) = (α_ a b c).hom := by
  subst hx hy hz; simp

private lemma eqToHom_conj_assoc_inv {a b c x y z : Path}
    (hx : a = x) (hy : b = y) (hz : c = z) :
    eqToHom (by rw [hx, hy, hz]) ≫ (α_ x y z).inv ≫
      eqToHom (by rw [hx, hy, hz]) = (α_ a b c).inv := by
  subst hx hy hz; simp

private lemma eqToHom_conj_leftUnitor_hom {a x : Path} (hx : a = x) :
    eqToHom (by rw [hx]) ≫ (λ_ x).hom ≫ eqToHom hx.symm = (λ_ a).hom := by
  subst hx; simp

private lemma eqToHom_conj_leftUnitor_inv {a x : Path} (hx : a = x) :
    eqToHom hx ≫ (λ_ x).inv ≫ eqToHom (by rw [hx]) = (λ_ a).inv := by
  subst hx; simp

private lemma eqToHom_conj_rightUnitor_hom {a x : Path} (hx : a = x) :
    eqToHom (by rw [hx]) ≫ (ρ_ x).hom ≫ eqToHom hx.symm = (ρ_ a).hom := by
  subst hx; simp

private lemma eqToHom_conj_rightUnitor_inv {a x : Path} (hx : a = x) :
    eqToHom hx ≫ (ρ_ x).inv ≫ eqToHom (by rw [hx]) = (ρ_ a).inv := by
  subst hx; simp

private lemma eqToHom_conj_whiskerLeft {a b₁ b₂ x y₁ y₂ : Path}
    (hx : a = x) (hy1 : b₁ = y₁) (hy2 : b₂ = y₂) (f : y₁ ⟶ y₂) :
    eqToHom (by rw [hx, hy1]) ≫ (x ◁ f) ≫ eqToHom (by rw [hx, hy2]) =
      a ◁ (eqToHom hy1 ≫ f ≫ eqToHom hy2.symm) := by
  subst hx hy1 hy2; simp

private lemma eqToHom_conj_whiskerRight {a₁ a₂ b x₁ x₂ y : Path}
    (hx1 : a₁ = x₁) (hx2 : a₂ = x₂) (hy : b = y) (f : x₁ ⟶ x₂) :
    eqToHom (by rw [hx1, hy]) ≫ (f ▷ y) ≫ eqToHom (by rw [hx2, hy]) =
      (eqToHom hx1 ≫ f ≫ eqToHom hx2.symm) ▷ b := by
  subst hx1 hx2 hy; simp

private lemma swapRightModeAux_natural_coupon (g : PathGen) :
    ((eqToHom (mkPathObj_eq (pathSig.src g)) ≫
        toPath.map (TauCeti.TensorSignature.FreeMonoidal.coupon (S := pathSig) g) ≫
        eqToHom (mkPathObj_eq (pathSig.tgt g)).symm) ▷ pathMode) ≫
        swapRightModeAux (pathSig.tgt g) =
      swapRightModeAux (pathSig.src g) ≫
        (pathMode ◁ (eqToHom (mkPathObj_eq (pathSig.src g)) ≫
          toPath.map (TauCeti.TensorSignature.FreeMonoidal.coupon (S := pathSig) g) ≫
          eqToHom (mkPathObj_eq (pathSig.tgt g)).symm)) := by
  cases g with
  | delta =>
    have hEq : eqToHom (mkPathObj_eq (pathSig.src PathGen.delta)) ≫
        toPath.map (TauCeti.TensorSignature.FreeMonoidal.coupon (S := pathSig) PathGen.delta) ≫
        eqToHom (mkPathObj_eq (pathSig.tgt PathGen.delta)).symm = pathDelta := by
      change eqToHom rfl ≫ pathDelta ≫ eqToHom rfl = pathDelta
      simp
    change (_ ▷ pathMode) ≫ ((α_ pathMode pathMode pathMode).hom ≫ (pathMode ◁ pathSigma) ≫
        (α_ pathMode pathMode pathMode).inv ≫ (pathSigma ▷ pathMode) ≫
        (α_ pathMode pathMode pathMode).hom) = pathSigma ≫ (pathMode ◁ _)
    rw [hEq]
    have h := congrArg (· ≫ (α_ pathMode pathMode pathMode).hom) pathSigma_nat_delta
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using h
  | epsilon =>
    have hEq : eqToHom (mkPathObj_eq (pathSig.src PathGen.epsilon)) ≫
        toPath.map (TauCeti.TensorSignature.FreeMonoidal.coupon (S := pathSig) PathGen.epsilon) ≫
        eqToHom (mkPathObj_eq (pathSig.tgt PathGen.epsilon)).symm = pathEpsilon := by
      change eqToHom rfl ≫ pathEpsilon ≫ eqToHom rfl = pathEpsilon
      simp
    change (_ ▷ pathMode) ≫ ((λ_ pathMode).hom ≫ (ρ_ pathMode).inv) = pathSigma ≫ (pathMode ◁ _)
    rw [hEq]
    have h := congrArg (pathSigma ≫ · ≫ (ρ_ pathMode).inv) pathSigma_nat_epsilon
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id,
      ← Category.assoc pathSigma pathSigma, pathSigma_invol, Category.id_comp] using h
  | mu =>
    have hEq : eqToHom (mkPathObj_eq (pathSig.src PathGen.mu)) ≫
        toPath.map (TauCeti.TensorSignature.FreeMonoidal.coupon (S := pathSig) PathGen.mu) ≫
        eqToHom (mkPathObj_eq (pathSig.tgt PathGen.mu)).symm = pathMu := by
      change eqToHom rfl ≫ pathMu ≫ eqToHom rfl = pathMu
      simp
    change (_ ▷ pathMode) ≫ pathSigma =
      ((α_ pathMode pathMode pathMode).hom ≫ (pathMode ◁ pathSigma) ≫
        (α_ pathMode pathMode pathMode).inv ≫ (pathSigma ▷ pathMode) ≫
        (α_ pathMode pathMode pathMode).hom) ≫ (pathMode ◁ _)
    rw [hEq]
    have h1 := congrArg (fun k ↦ (α_ pathMode pathMode pathMode).inv ≫ k ≫ pathSigma)
      pathSigma_nat_mu
    simp only [Category.assoc, pathSigma_invol, Category.comp_id, Iso.inv_hom_id_assoc] at h1
    have hinv := swapRightMode_comp_swapModeRight (.tensor (.of PUnit.unit) (.of PUnit.unit))
    dsimp only [swapRightModeAux, swapModeRightAux, mkPathObj] at hinv
    calc (pathMu ▷ pathMode) ≫ pathSigma
        = 𝟙 _ ≫ (pathMu ▷ pathMode) ≫ pathSigma := (Category.id_comp _).symm
      _ = ((α_ pathMode pathMode pathMode).hom ≫ (pathMode ◁ pathSigma) ≫
            (α_ pathMode pathMode pathMode).inv ≫ (pathSigma ▷ pathMode) ≫
            (α_ pathMode pathMode pathMode).hom) ≫
          ((α_ pathMode pathMode pathMode).inv ≫ (pathSigma ▷ pathMode) ≫
            (α_ pathMode pathMode pathMode).hom ≫ (pathMode ◁ pathSigma) ≫
            (α_ pathMode pathMode pathMode).inv ≫ (pathMu ▷ pathMode) ≫ pathSigma) := by
          rw [← hinv]
          simp only [Category.assoc]
      _ = ((α_ pathMode pathMode pathMode).hom ≫ (pathMode ◁ pathSigma) ≫
            (α_ pathMode pathMode pathMode).inv ≫ (pathSigma ▷ pathMode) ≫
            (α_ pathMode pathMode pathMode).hom) ≫ (pathMode ◁ pathMu) := by
          rw [h1]
  | eta =>
    have hEq : eqToHom (mkPathObj_eq (pathSig.src PathGen.eta)) ≫
        toPath.map (TauCeti.TensorSignature.FreeMonoidal.coupon (S := pathSig) PathGen.eta) ≫
        eqToHom (mkPathObj_eq (pathSig.tgt PathGen.eta)).symm = pathEta := by
      change eqToHom rfl ≫ pathEta ≫ eqToHom rfl = pathEta
      simp
    change (_ ▷ pathMode) ≫ pathSigma = ((λ_ pathMode).hom ≫ (ρ_ pathMode).inv) ≫ (pathMode ◁ _)
    rw [hEq]
    have h := congrArg ((λ_ pathMode).hom ≫ ·) pathSigma_nat_eta
    simpa only [Category.assoc, Iso.hom_inv_id_assoc] using h
  | sigma =>
    have hEq : eqToHom (mkPathObj_eq (pathSig.src PathGen.sigma)) ≫
        toPath.map (TauCeti.TensorSignature.FreeMonoidal.coupon (S := pathSig) PathGen.sigma) ≫
        eqToHom (mkPathObj_eq (pathSig.tgt PathGen.sigma)).symm = pathSigma := by
      change eqToHom rfl ≫ pathSigma ≫ eqToHom rfl = pathSigma
      simp
    change (_ ▷ pathMode) ≫ ((α_ pathMode pathMode pathMode).hom ≫ (pathMode ◁ pathSigma) ≫
        (α_ pathMode pathMode pathMode).inv ≫ (pathSigma ▷ pathMode) ≫
        (α_ pathMode pathMode pathMode).hom) =
      ((α_ pathMode pathMode pathMode).hom ≫ (pathMode ◁ pathSigma) ≫
        (α_ pathMode pathMode pathMode).inv ≫ (pathSigma ▷ pathMode) ≫
        (α_ pathMode pathMode pathMode).hom) ≫ (pathMode ◁ _)
    rw [hEq]
    have h := congrArg (· ≫ (α_ pathMode pathMode pathMode).hom) pathSigma_braid
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using h
  | scalar r =>
    have hEq : eqToHom (mkPathObj_eq (pathSig.src (PathGen.scalar r))) ≫
        toPath.map (TauCeti.TensorSignature.FreeMonoidal.coupon (S := pathSig) (PathGen.scalar r)) ≫
        eqToHom (mkPathObj_eq (pathSig.tgt (PathGen.scalar r))).symm = pathScalar r := by
      change eqToHom rfl ≫ pathScalar r ≫ eqToHom rfl = pathScalar r
      simp
    change (_ ▷ pathMode) ≫ pathSigma = pathSigma ≫ (pathMode ◁ _)
    rw [hEq]
    exact pathSigma_nat_scalar r

private lemma swapRightModeAux_natural_raw {X Y : PathRaw} (f : X ⟶ Y) :
    ((eqToHom (mkPathObj_eq X.as) ≫ toPath.map f ≫ eqToHom (mkPathObj_eq Y.as).symm) ▷ pathMode) ≫
        swapRightModeAux Y.as =
      swapRightModeAux X.as ≫
        (pathMode ◁ (eqToHom (mkPathObj_eq X.as) ≫ toPath.map f ≫
          eqToHom (mkPathObj_eq Y.as).symm)) := by
  refine TauCeti.TensorSignature.FreeMonoidal.Hom.inductionOn f
    (motive := fun {X Y} f ↦
      ((eqToHom (mkPathObj_eq X.as) ≫ toPath.map f ≫ eqToHom (mkPathObj_eq Y.as).symm) ▷ pathMode) ≫
          swapRightModeAux Y.as =
        swapRightModeAux X.as ≫
          (pathMode ◁ (eqToHom (mkPathObj_eq X.as) ≫ toPath.map f ≫
            eqToHom (mkPathObj_eq Y.as).symm)))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro X
    simp [toPath.map_id]
  · intro X Y Z
    have hα : eqToHom (mkPathObj_eq ((X ⊗ Y) ⊗ Z).as) ≫ toPath.map (α_ X Y Z).hom ≫
        eqToHom (mkPathObj_eq (X ⊗ (Y ⊗ Z)).as).symm =
        (α_ (mkPathObj X.as) (mkPathObj Y.as) (mkPathObj Z.as)).hom := by
      rw [← CategoryTheory.Quotient.associator_hom_obj]
      exact eqToHom_conj_assoc_hom (mkPathObj_eq X.as) (mkPathObj_eq Y.as) (mkPathObj_eq Z.as)
    rw [hα]
    exact swapRightModeAux_natural_assoc X.as Y.as Z.as
  · intro X Y Z
    have hα : eqToHom (mkPathObj_eq (X ⊗ (Y ⊗ Z)).as) ≫ toPath.map (α_ X Y Z).inv ≫
        eqToHom (mkPathObj_eq ((X ⊗ Y) ⊗ Z).as).symm =
        (α_ (mkPathObj X.as) (mkPathObj Y.as) (mkPathObj Z.as)).inv := by
      rw [← CategoryTheory.Quotient.associator_inv_obj]
      exact eqToHom_conj_assoc_inv (mkPathObj_eq X.as) (mkPathObj_eq Y.as) (mkPathObj_eq Z.as)
    rw [hα]
    exact swapRightModeAux_natural_iso
      (X := (X.as.tensor Y.as).tensor Z.as) (Y := X.as.tensor (Y.as.tensor Z.as))
      (α_ (mkPathObj X.as) (mkPathObj Y.as) (mkPathObj Z.as))
      (swapRightModeAux_natural_assoc X.as Y.as Z.as)
  · intro X
    have hl : eqToHom (mkPathObj_eq (𝟙_ PathRaw ⊗ X).as) ≫ toPath.map (λ_ X).hom ≫
        eqToHom (mkPathObj_eq X.as).symm = (λ_ (mkPathObj X.as)).hom := by
      rw [← CategoryTheory.Quotient.leftUnitor_hom_obj]
      exact eqToHom_conj_leftUnitor_hom (mkPathObj_eq X.as)
    rw [hl]
    exact swapRightModeAux_natural_leftUnitor X.as
  · intro X
    have hl : eqToHom (mkPathObj_eq X.as) ≫ toPath.map (λ_ X).inv ≫
        eqToHom (mkPathObj_eq (𝟙_ PathRaw ⊗ X).as).symm = (λ_ (mkPathObj X.as)).inv := by
      rw [← CategoryTheory.Quotient.leftUnitor_inv_obj]
      exact eqToHom_conj_leftUnitor_inv (mkPathObj_eq X.as)
    rw [hl]
    exact swapRightModeAux_natural_iso (X := .tensor .unit X.as) (Y := X.as)
      (λ_ (mkPathObj X.as)) (swapRightModeAux_natural_leftUnitor X.as)
  · intro X
    have hr : eqToHom (mkPathObj_eq (X ⊗ 𝟙_ PathRaw).as) ≫ toPath.map (ρ_ X).hom ≫
        eqToHom (mkPathObj_eq X.as).symm = (ρ_ (mkPathObj X.as)).hom := by
      rw [← CategoryTheory.Quotient.rightUnitor_hom_obj]
      exact eqToHom_conj_rightUnitor_hom (mkPathObj_eq X.as)
    rw [hr]
    exact swapRightModeAux_natural_rightUnitor X.as
  · intro X
    have hr : eqToHom (mkPathObj_eq X.as) ≫ toPath.map (ρ_ X).inv ≫
        eqToHom (mkPathObj_eq (X ⊗ 𝟙_ PathRaw).as).symm = (ρ_ (mkPathObj X.as)).inv := by
      rw [← CategoryTheory.Quotient.rightUnitor_inv_obj]
      exact eqToHom_conj_rightUnitor_inv (mkPathObj_eq X.as)
    rw [hr]
    exact swapRightModeAux_natural_iso (X := .tensor X.as .unit) (Y := X.as)
      (ρ_ (mkPathObj X.as)) (swapRightModeAux_natural_rightUnitor X.as)
  · intro g
    exact swapRightModeAux_natural_coupon g
  · intro X Y Z f g ihf ihg
    have hcomp : eqToHom (mkPathObj_eq X.as) ≫ toPath.map (f ≫ g) ≫
        eqToHom (mkPathObj_eq Z.as).symm =
        (eqToHom (mkPathObj_eq X.as) ≫ toPath.map f ≫ eqToHom (mkPathObj_eq Y.as).symm) ≫
        (eqToHom (mkPathObj_eq Y.as) ≫ toPath.map g ≫ eqToHom (mkPathObj_eq Z.as).symm) := by
      simp [toPath.map_comp]
    rw [hcomp, comp_whiskerRight_assoc, ihg, ← Category.assoc, ihf, Category.assoc,
      ← whiskerLeft_comp]
  · intro X Y₁ Y₂ f ihf
    have hwl : eqToHom (mkPathObj_eq (X ⊗ Y₁).as) ≫ toPath.map (X ◁ f) ≫
        eqToHom (mkPathObj_eq (X ⊗ Y₂).as).symm =
        mkPathObj X.as ◁
          (eqToHom (mkPathObj_eq Y₁.as) ≫ toPath.map f ≫ eqToHom (mkPathObj_eq Y₂.as).symm) := by
      rw [← CategoryTheory.Quotient.whiskerLeft_map]
      exact eqToHom_conj_whiskerLeft (mkPathObj_eq X.as) (mkPathObj_eq Y₁.as)
        (mkPathObj_eq Y₂.as) (toPath.map f)
    rw [hwl]
    exact swapRightModeAux_natural_whiskerLeft X.as _ ihf
  · intro X₁ X₂ f Y ihf
    have hwr : eqToHom (mkPathObj_eq (X₁ ⊗ Y).as) ≫ toPath.map (f ▷ Y) ≫
        eqToHom (mkPathObj_eq (X₂ ⊗ Y).as).symm =
        (eqToHom (mkPathObj_eq X₁.as) ≫ toPath.map f ≫ eqToHom (mkPathObj_eq X₂.as).symm) ▷
          mkPathObj Y.as := by
      rw [← CategoryTheory.Quotient.map_whiskerRight]
      exact eqToHom_conj_whiskerRight (mkPathObj_eq X₁.as) (mkPathObj_eq X₂.as)
        (mkPathObj_eq Y.as) (toPath.map f)
    rw [hwr]
    exact swapRightModeAux_natural_whiskerRight _ Y.as ihf

private lemma swapRightModeAux_natural {Xf Yf : FreeMonoidalCategory pathSig.Obj}
    (f : mkPathObj Xf ⟶ mkPathObj Yf) :
    (f ▷ pathMode) ≫ swapRightModeAux Yf = swapRightModeAux Xf ≫ (pathMode ◁ f) := by
  let f₀ : toPath.obj ⟨Xf⟩ ⟶ toPath.obj ⟨Yf⟩ :=
    eqToHom (mkPathObj_eq Xf).symm ≫ f ≫ eqToHom (mkPathObj_eq Yf)
  obtain ⟨f', hf'⟩ := toPath.map_surjective f₀
  have hfeq : f = eqToHom (mkPathObj_eq Xf) ≫ toPath.map f' ≫ eqToHom (mkPathObj_eq Yf).symm := by
    rw [hf']
    simp [f₀]
  rw [hfeq]
  exact swapRightModeAux_natural_raw f'

private def swapObjAux (X : FreeMonoidalCategory pathSig.Obj) :
    (Y : FreeMonoidalCategory pathSig.Obj) →
      (mkPathObj X ⊗ mkPathObj Y ⟶ mkPathObj Y ⊗ mkPathObj X)
  | .unit => (ρ_ (mkPathObj X)).hom ≫ (λ_ (mkPathObj X)).inv
  | .of _ => swapRightModeAux X
  | .tensor Y₁ Y₂ =>
      (α_ (mkPathObj X) (mkPathObj Y₁) (mkPathObj Y₂)).inv ≫
        (swapObjAux X Y₁ ▷ mkPathObj Y₂) ≫
        (α_ (mkPathObj Y₁) (mkPathObj X) (mkPathObj Y₂)).hom ≫
        (mkPathObj Y₁ ◁ swapObjAux X Y₂) ≫
        (α_ (mkPathObj Y₁) (mkPathObj Y₂) (mkPathObj X)).inv

private lemma swapObjAux_natural_left {X X' : FreeMonoidalCategory pathSig.Obj}
    (f : mkPathObj X ⟶ mkPathObj X') (Y : FreeMonoidalCategory pathSig.Obj) :
    (f ▷ mkPathObj Y) ≫ swapObjAux X' Y = swapObjAux X Y ≫ (mkPathObj Y ◁ f) := by
  induction Y with
  | unit =>
    simp only [swapObjAux, Category.assoc]
    rw [rightUnitor_naturality_assoc, leftUnitor_inv_naturality]
  | of _ =>
    exact swapRightModeAux_natural f
  | tensor Y₁ Y₂ ih₁ ih₂ =>
    simp only [swapObjAux, Category.assoc]
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, ih₁,
      comp_whiskerRight_assoc, associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, ih₂,
      whiskerLeft_comp_assoc, associator_inv_naturality_right]

private lemma swapObjAux_tensor_left (X₁ X₂ Y : FreeMonoidalCategory pathSig.Obj) :
    swapObjAux (.tensor X₁ X₂) Y =
      (α_ (mkPathObj X₁) (mkPathObj X₂) (mkPathObj Y)).hom ≫
        (mkPathObj X₁ ◁ swapObjAux X₂ Y) ≫
        (α_ (mkPathObj X₁) (mkPathObj Y) (mkPathObj X₂)).inv ≫
        (swapObjAux X₁ Y ▷ mkPathObj X₂) ≫
        (α_ (mkPathObj Y) (mkPathObj X₁) (mkPathObj X₂)).hom := by
  induction Y with
  | unit =>
    simp only [swapObjAux, mkPathObj]
    monoidal_coherence
  | of _ => rfl
  | tensor Y₁ Y₂ ih₁ ih₂ =>
    set x₁ := mkPathObj X₁
    set x₂ := mkPathObj X₂
    set y₁ := mkPathObj Y₁
    set y₂ := mkPathObj Y₂
    set s₁₁ := swapObjAux X₁ Y₁
    set s₁₂ := swapObjAux X₁ Y₂
    set s₂₁ := swapObjAux X₂ Y₁
    set s₂₂ := swapObjAux X₂ Y₂
    change (α_ (x₁ ⊗ x₂) y₁ y₂).inv ≫ (swapObjAux (.tensor X₁ X₂) Y₁ ▷ y₂) ≫
        (α_ y₁ (x₁ ⊗ x₂) y₂).hom ≫ (y₁ ◁ swapObjAux (.tensor X₁ X₂) Y₂) ≫
        (α_ y₁ y₂ (x₁ ⊗ x₂)).inv =
      (α_ x₁ x₂ (y₁ ⊗ y₂)).hom ≫ (x₁ ◁ ((α_ x₂ y₁ y₂).inv ≫ (s₂₁ ▷ y₂) ≫ (α_ y₁ x₂ y₂).hom ≫
        (y₁ ◁ s₂₂) ≫ (α_ y₁ y₂ x₂).inv)) ≫ (α_ x₁ (y₁ ⊗ y₂) x₂).inv ≫
      (((α_ x₁ y₁ y₂).inv ≫ (s₁₁ ▷ y₂) ≫ (α_ y₁ x₁ y₂).hom ≫ (y₁ ◁ s₁₂) ≫
        (α_ y₁ y₂ x₁).inv) ▷ x₂) ≫ (α_ (y₁ ⊗ y₂) x₁ x₂).hom
    rw [ih₁, ih₂]
    simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    have h1 : (α_ (x₁ ⊗ x₂) y₁ y₂).inv ≫ ((α_ x₁ x₂ y₁).hom ▷ y₂) =
        (α_ x₁ x₂ (y₁ ⊗ y₂)).hom ≫ (x₁ ◁ (α_ x₂ y₁ y₂).inv) ≫ (α_ x₁ (x₂ ⊗ y₁) y₂).inv := by
      monoidal_coherence
    have h2 : (α_ x₁ (x₂ ⊗ y₁) y₂).inv ≫ ((x₁ ◁ s₂₁) ▷ y₂) =
        (x₁ ◁ (s₂₁ ▷ y₂)) ≫ (α_ x₁ (y₁ ⊗ x₂) y₂).inv :=
      (associator_inv_naturality_middle x₁ s₂₁ y₂).symm
    have hstep1 : (α_ x₁ (y₁ ⊗ x₂) y₂).inv ≫ ((α_ x₁ y₁ x₂).inv ▷ y₂) ≫
        ((s₁₁ ▷ x₂) ▷ y₂) ≫ ((α_ y₁ x₁ x₂).hom ▷ y₂) ≫ (α_ y₁ (x₁ ⊗ x₂) y₂).hom ≫
        (y₁ ◁ (α_ x₁ x₂ y₂).hom) =
        (x₁ ◁ (α_ y₁ x₂ y₂).hom) ≫ (α_ x₁ y₁ (x₂ ⊗ y₂)).inv ≫ (s₁₁ ▷ (x₂ ⊗ y₂)) ≫
        (α_ y₁ x₁ (x₂ ⊗ y₂)).hom := by
      have ha : (α_ x₁ (y₁ ⊗ x₂) y₂).inv ≫ ((α_ x₁ y₁ x₂).inv ▷ y₂) =
          (x₁ ◁ (α_ y₁ x₂ y₂).hom) ≫ (α_ x₁ y₁ (x₂ ⊗ y₂)).inv ≫
          (α_ (x₁ ⊗ y₁) x₂ y₂).inv := by monoidal_coherence
      have hb : (α_ (x₁ ⊗ y₁) x₂ y₂).inv ≫ ((s₁₁ ▷ x₂) ▷ y₂) =
          (s₁₁ ▷ (x₂ ⊗ y₂)) ≫ (α_ (y₁ ⊗ x₁) x₂ y₂).inv :=
        (associator_inv_naturality_left s₁₁ x₂ y₂).symm
      have hc : (α_ (y₁ ⊗ x₁) x₂ y₂).inv ≫ ((α_ y₁ x₁ x₂).hom ▷ y₂) ≫
          (α_ y₁ (x₁ ⊗ x₂) y₂).hom ≫ (y₁ ◁ (α_ x₁ x₂ y₂).hom) =
          (α_ y₁ x₁ (x₂ ⊗ y₂)).hom := by monoidal_coherence
      rw [reassoc_of% ha, reassoc_of% hb, hc]
    have hstep2 : (α_ y₁ x₁ (x₂ ⊗ y₂)).hom ≫ (y₁ ◁ (x₁ ◁ s₂₂)) =
        ((y₁ ⊗ x₁) ◁ s₂₂) ≫ (α_ y₁ x₁ (y₂ ⊗ x₂)).hom :=
      (associator_naturality_right y₁ x₁ s₂₂).symm
    have hstep3 : (s₁₁ ▷ (x₂ ⊗ y₂)) ≫ ((y₁ ⊗ x₁) ◁ s₂₂) =
        ((x₁ ⊗ y₁) ◁ s₂₂) ≫ (s₁₁ ▷ (y₂ ⊗ x₂)) :=
      (whisker_exchange s₁₁ s₂₂).symm
    have hstep4 : (α_ x₁ y₁ (x₂ ⊗ y₂)).inv ≫ ((x₁ ⊗ y₁) ◁ s₂₂) =
        (x₁ ◁ (y₁ ◁ s₂₂)) ≫ (α_ x₁ y₁ (y₂ ⊗ x₂)).inv :=
      (associator_inv_naturality_right x₁ y₁ s₂₂).symm
    have hstep5 : (α_ x₁ y₁ (y₂ ⊗ x₂)).inv ≫ (s₁₁ ▷ (y₂ ⊗ x₂)) ≫ (α_ y₁ x₁ (y₂ ⊗ x₂)).hom ≫
        (y₁ ◁ (α_ x₁ y₂ x₂).inv) ≫ (y₁ ◁ (s₁₂ ▷ x₂)) ≫ (y₁ ◁ (α_ y₂ x₁ x₂).hom) ≫
        (α_ y₁ y₂ (x₁ ⊗ x₂)).inv =
        (x₁ ◁ (α_ y₁ y₂ x₂).inv) ≫ (α_ x₁ (y₁ ⊗ y₂) x₂).inv ≫ ((α_ x₁ y₁ y₂).inv ▷ x₂) ≫
        ((s₁₁ ▷ y₂) ▷ x₂) ≫ ((α_ y₁ x₁ y₂).hom ▷ x₂) ≫ ((y₁ ◁ s₁₂) ▷ x₂) ≫
        ((α_ y₁ y₂ x₁).inv ▷ x₂) ≫ (α_ (y₁ ⊗ y₂) x₁ x₂).hom := by
      have hd : (α_ x₁ y₁ (y₂ ⊗ x₂)).inv =
          (x₁ ◁ (α_ y₁ y₂ x₂).inv) ≫ (α_ x₁ (y₁ ⊗ y₂) x₂).inv ≫ ((α_ x₁ y₁ y₂).inv ▷ x₂) ≫
          (α_ (x₁ ⊗ y₁) y₂ x₂).hom := by monoidal_coherence
      have he : (α_ (x₁ ⊗ y₁) y₂ x₂).hom ≫ (s₁₁ ▷ (y₂ ⊗ x₂)) =
          ((s₁₁ ▷ y₂) ▷ x₂) ≫ (α_ (y₁ ⊗ x₁) y₂ x₂).hom :=
        (associator_naturality_left s₁₁ y₂ x₂).symm
      have hf : (α_ (y₁ ⊗ x₁) y₂ x₂).hom ≫ (α_ y₁ x₁ (y₂ ⊗ x₂)).hom ≫ (y₁ ◁ (α_ x₁ y₂ x₂).inv) =
          ((α_ y₁ x₁ y₂).hom ▷ x₂) ≫ (α_ y₁ (x₁ ⊗ y₂) x₂).hom := by monoidal_coherence
      have hg : (α_ y₁ (x₁ ⊗ y₂) x₂).hom ≫ (y₁ ◁ (s₁₂ ▷ x₂)) =
          ((y₁ ◁ s₁₂) ▷ x₂) ≫ (α_ y₁ (y₂ ⊗ x₁) x₂).hom :=
        (associator_naturality_middle y₁ s₁₂ x₂).symm
      have hh : (α_ y₁ (y₂ ⊗ x₁) x₂).hom ≫ (y₁ ◁ (α_ y₂ x₁ x₂).hom) ≫
          (α_ y₁ y₂ (x₁ ⊗ x₂)).inv =
          ((α_ y₁ y₂ x₁).inv ▷ x₂) ≫ (α_ (y₁ ⊗ y₂) x₁ x₂).hom := by monoidal_coherence
      rw [hd]
      simp only [Category.assoc]
      rw [reassoc_of% he, reassoc_of% hf, reassoc_of% hg, hh]
    -- Assemble all steps
    rw [← Category.assoc (α_ (x₁ ⊗ x₂) y₁ y₂).inv, h1, Category.assoc, Category.assoc]
    rw [← Category.assoc (α_ x₁ (x₂ ⊗ y₁) y₂).inv, h2, Category.assoc]
    have hlhs : (α_ x₁ (y₁ ⊗ x₂) y₂).inv ≫ ((α_ x₁ y₁ x₂).inv ▷ y₂) ≫ ((s₁₁ ▷ x₂) ▷ y₂) ≫
        ((α_ y₁ x₁ x₂).hom ▷ y₂) ≫ (α_ y₁ (x₁ ⊗ x₂) y₂).hom ≫ (y₁ ◁ (α_ x₁ x₂ y₂).hom) ≫
        (y₁ ◁ (x₁ ◁ s₂₂)) ≫ (y₁ ◁ (α_ x₁ y₂ x₂).inv) ≫ (y₁ ◁ (s₁₂ ▷ x₂)) ≫
        (y₁ ◁ (α_ y₂ x₁ x₂).hom) ≫ (α_ y₁ y₂ (x₁ ⊗ x₂)).inv =
        (x₁ ◁ (α_ y₁ x₂ y₂).hom) ≫ (x₁ ◁ (y₁ ◁ s₂₂)) ≫ (x₁ ◁ (α_ y₁ y₂ x₂).inv) ≫
        (α_ x₁ (y₁ ⊗ y₂) x₂).inv ≫ ((α_ x₁ y₁ y₂).inv ▷ x₂) ≫ ((s₁₁ ▷ y₂) ▷ x₂) ≫
        ((α_ y₁ x₁ y₂).hom ▷ x₂) ≫ ((y₁ ◁ s₁₂) ▷ x₂) ≫ ((α_ y₁ y₂ x₁).inv ▷ x₂) ≫
        (α_ (y₁ ⊗ y₂) x₁ x₂).hom := by
      calc _ = ((α_ x₁ (y₁ ⊗ x₂) y₂).inv ≫ ((α_ x₁ y₁ x₂).inv ▷ y₂) ≫ ((s₁₁ ▷ x₂) ▷ y₂) ≫
              ((α_ y₁ x₁ x₂).hom ▷ y₂) ≫ (α_ y₁ (x₁ ⊗ x₂) y₂).hom ≫ (y₁ ◁ (α_ x₁ x₂ y₂).hom)) ≫
            (y₁ ◁ (x₁ ◁ s₂₂)) ≫ (y₁ ◁ (α_ x₁ y₂ x₂).inv) ≫ (y₁ ◁ (s₁₂ ▷ x₂)) ≫
            (y₁ ◁ (α_ y₂ x₁ x₂).hom) ≫ (α_ y₁ y₂ (x₁ ⊗ x₂)).inv := by simp only [Category.assoc]
        _ = (x₁ ◁ (α_ y₁ x₂ y₂).hom) ≫ (α_ x₁ y₁ (x₂ ⊗ y₂)).inv ≫ (s₁₁ ▷ (x₂ ⊗ y₂)) ≫
            ((α_ y₁ x₁ (x₂ ⊗ y₂)).hom ≫ (y₁ ◁ (x₁ ◁ s₂₂))) ≫ (y₁ ◁ (α_ x₁ y₂ x₂).inv) ≫
            (y₁ ◁ (s₁₂ ▷ x₂)) ≫ (y₁ ◁ (α_ y₂ x₁ x₂).hom) ≫ (α_ y₁ y₂ (x₁ ⊗ x₂)).inv := by
            rw [hstep1]; simp only [Category.assoc]
        _ = (x₁ ◁ (α_ y₁ x₂ y₂).hom) ≫ (α_ x₁ y₁ (x₂ ⊗ y₂)).inv ≫
            ((s₁₁ ▷ (x₂ ⊗ y₂)) ≫ ((y₁ ⊗ x₁) ◁ s₂₂)) ≫ (α_ y₁ x₁ (y₂ ⊗ x₂)).hom ≫
            (y₁ ◁ (α_ x₁ y₂ x₂).inv) ≫ (y₁ ◁ (s₁₂ ▷ x₂)) ≫ (y₁ ◁ (α_ y₂ x₁ x₂).hom) ≫
            (α_ y₁ y₂ (x₁ ⊗ x₂)).inv := by
            rw [hstep2]; simp only [Category.assoc]
        _ = (x₁ ◁ (α_ y₁ x₂ y₂).hom) ≫ ((α_ x₁ y₁ (x₂ ⊗ y₂)).inv ≫ ((x₁ ⊗ y₁) ◁ s₂₂)) ≫
            (s₁₁ ▷ (y₂ ⊗ x₂)) ≫ (α_ y₁ x₁ (y₂ ⊗ x₂)).hom ≫ (y₁ ◁ (α_ x₁ y₂ x₂).inv) ≫
            (y₁ ◁ (s₁₂ ▷ x₂)) ≫ (y₁ ◁ (α_ y₂ x₁ x₂).hom) ≫ (α_ y₁ y₂ (x₁ ⊗ x₂)).inv := by
            rw [hstep3]; simp only [Category.assoc]
        _ = (x₁ ◁ (α_ y₁ x₂ y₂).hom) ≫ (x₁ ◁ (y₁ ◁ s₂₂)) ≫
            ((α_ x₁ y₁ (y₂ ⊗ x₂)).inv ≫ (s₁₁ ▷ (y₂ ⊗ x₂)) ≫ (α_ y₁ x₁ (y₂ ⊗ x₂)).hom ≫
              (y₁ ◁ (α_ x₁ y₂ x₂).inv) ≫ (y₁ ◁ (s₁₂ ▷ x₂)) ≫ (y₁ ◁ (α_ y₂ x₁ x₂).hom) ≫
              (α_ y₁ y₂ (x₁ ⊗ x₂)).inv) := by
            rw [hstep4]; simp only [Category.assoc]
        _ = _ := by rw [hstep5]
    rw [hlhs]

private lemma swapObjAux_unit_left (Y : FreeMonoidalCategory pathSig.Obj) :
    swapObjAux .unit Y = (λ_ (mkPathObj Y)).hom ≫ (ρ_ (mkPathObj Y)).inv := by
  induction Y with
  | unit => simp only [swapObjAux, mkPathObj]; monoidal_coherence
  | of _ => rfl
  | tensor Y₁ Y₂ ih₁ ih₂ =>
    simp only [swapObjAux, ih₁, ih₂, mkPathObj, comp_whiskerRight, whiskerLeft_comp,
      Category.assoc]
    monoidal_coherence

private lemma swapObjAux_of_left (a : pathSig.Obj) (Y : FreeMonoidalCategory pathSig.Obj) :
    swapObjAux (.of a) Y = swapModeRightAux Y := by
  induction Y with
  | unit => rfl
  | of _ => rfl
  | tensor Y₁ Y₂ ih₁ ih₂ =>
    simp only [swapObjAux, swapModeRightAux, ih₁, ih₂]

private lemma swapObjAux_invol (X Y : FreeMonoidalCategory pathSig.Obj) :
    swapObjAux X Y ≫ swapObjAux Y X = 𝟙 (mkPathObj X ⊗ mkPathObj Y) := by
  induction Y generalizing X with
  | unit =>
    rw [swapObjAux_unit_left]
    simp [swapObjAux]
  | of a =>
    rw [swapObjAux_of_left a]
    exact swapRightMode_comp_swapModeRight X
  | tensor Y₁ Y₂ ih₁ ih₂ =>
    rw [swapObjAux_tensor_left]
    simp only [swapObjAux, Category.assoc]
    rw [Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, ih₂, whiskerLeft_id, Category.id_comp,
      Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, ih₁, id_whiskerRight, Category.id_comp,
      Iso.inv_hom_id]

private def swapObj (X Y : Path) : X ⊗ Y ⟶ Y ⊗ X :=
  eqToHom (by rw [mkPathObj_path, mkPathObj_path]) ≫
    swapObjAux X.as.as Y.as.as ≫
    eqToHom (by rw [mkPathObj_path, mkPathObj_path])

private lemma swapObjAux_congr {X₁ X₂ Y₁ Y₂ : FreeMonoidalCategory pathSig.Obj}
    (hx : X₁ = X₂) (hy : Y₁ = Y₂) :
    eqToHom (by rw [hx, hy]) ≫ swapObjAux X₁ Y₁ ≫ eqToHom (by rw [hx, hy]) = swapObjAux X₂ Y₂ := by
  subst hx hy; simp

private lemma swapObj_mkPathObj (Xf Yf : FreeMonoidalCategory pathSig.Obj) :
    swapObj (mkPathObj Xf) (mkPathObj Yf) = swapObjAux Xf Yf := by
  unfold swapObj
  exact swapObjAux_congr (mkPathObj_as_as Xf) (mkPathObj_as_as Yf)

private lemma swapObj_invol (X Y : Path) : swapObj X Y ≫ swapObj Y X = 𝟙 (X ⊗ Y) := by
  have hx := mkPathObj_path X; have hy := mkPathObj_path Y
  generalize X.as.as = Xf at hx; generalize Y.as.as = Yf at hy
  cases hx; cases hy
  rw [swapObj_mkPathObj, swapObj_mkPathObj]
  exact swapObjAux_invol Xf Yf

/-- The canonical symmetry braiding isomorphism on `Path` generated by `pathSigma`. -/
def pathBraiding (X Y : Path) : X ⊗ Y ≅ Y ⊗ X where
  hom := swapObj X Y
  inv := swapObj Y X
  hom_inv_id := swapObj_invol X Y
  inv_hom_id := swapObj_invol Y X

private lemma swapObj_natural_left {X X' : Path} (f : X ⟶ X') (Y : Path) :
    (f ▷ Y) ≫ swapObj X' Y = swapObj X Y ≫ (Y ◁ f) := by
  have hx := mkPathObj_path X; have hx' := mkPathObj_path X'; have hy := mkPathObj_path Y
  generalize X.as.as = Xf at hx; generalize X'.as.as = Xf' at hx'; generalize Y.as.as = Yf at hy
  cases hx; cases hx'; cases hy
  rw [swapObj_mkPathObj, swapObj_mkPathObj]
  exact swapObjAux_natural_left f Yf

private lemma swapObj_natural_right (X : Path) {Y Y' : Path} (g : Y ⟶ Y') :
    (X ◁ g) ≫ swapObj X Y' = swapObj X Y ≫ (g ▷ X) := by
  have hL := swapObj_natural_left g X
  have h1 : swapObj X Y ≫ (g ▷ X) ≫ swapObj Y' X = swapObj X Y ≫ swapObj Y X ≫ (X ◁ g) := by
    rw [hL]
  rw [← Category.assoc (swapObj X Y) (swapObj Y X), swapObj_invol, Category.id_comp] at h1
  calc (X ◁ g) ≫ swapObj X Y'
      = (swapObj X Y ≫ (g ▷ X) ≫ swapObj Y' X) ≫ swapObj X Y' := by rw [h1]
    _ = swapObj X Y ≫ (g ▷ X) ≫ (swapObj Y' X ≫ swapObj X Y') := by simp only [Category.assoc]
    _ = swapObj X Y ≫ (g ▷ X) := by rw [swapObj_invol, Category.comp_id]

instance instBraidedCategoryPath : BraidedCategory Path where
  braiding := pathBraiding
  braiding_naturality_right X _ _ g := by exact swapObj_natural_right X g
  braiding_naturality_left f Z := by exact swapObj_natural_left f Z
  hexagon_forward X Y Z := by
    have hx := mkPathObj_path X; have hy := mkPathObj_path Y; have hz := mkPathObj_path Z
    generalize X.as.as = Xf at hx; generalize Y.as.as = Yf at hy; generalize Z.as.as = Zf at hz
    cases hx; cases hy; cases hz
    change (α_ (mkPathObj Xf) (mkPathObj Yf) (mkPathObj Zf)).hom ≫
        swapObj (mkPathObj Xf) (mkPathObj (Yf.tensor Zf)) ≫
        (α_ (mkPathObj Yf) (mkPathObj Zf) (mkPathObj Xf)).hom =
      (swapObj (mkPathObj Xf) (mkPathObj Yf) ▷ mkPathObj Zf) ≫
        (α_ (mkPathObj Yf) (mkPathObj Xf) (mkPathObj Zf)).hom ≫
        (mkPathObj Yf ◁ swapObj (mkPathObj Xf) (mkPathObj Zf))
    rw [swapObj_mkPathObj, swapObj_mkPathObj, swapObj_mkPathObj]
    simp only [swapObjAux, Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.hom_inv_id_assoc]
  hexagon_reverse X Y Z := by
    have hx := mkPathObj_path X; have hy := mkPathObj_path Y; have hz := mkPathObj_path Z
    generalize X.as.as = Xf at hx; generalize Y.as.as = Yf at hy; generalize Z.as.as = Zf at hz
    cases hx; cases hy; cases hz
    change (α_ (mkPathObj Xf) (mkPathObj Yf) (mkPathObj Zf)).inv ≫
        swapObj (mkPathObj (Xf.tensor Yf)) (mkPathObj Zf) ≫
        (α_ (mkPathObj Zf) (mkPathObj Xf) (mkPathObj Yf)).inv =
      (mkPathObj Xf ◁ swapObj (mkPathObj Yf) (mkPathObj Zf)) ≫
        (α_ (mkPathObj Xf) (mkPathObj Zf) (mkPathObj Yf)).inv ≫
        (swapObj (mkPathObj Xf) (mkPathObj Zf) ▷ mkPathObj Yf)
    rw [swapObj_mkPathObj, swapObj_mkPathObj, swapObj_mkPathObj, swapObjAux_tensor_left]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc]

instance instSymmetricCategoryPath : SymmetricCategory Path where
  symmetry X Y := by exact swapObj_invol X Y

theorem pathBraiding_mode_mode : (β_ pathMode pathMode).hom = pathSigma :=
  swapObj_mkPathObj (.of PUnit.unit) (.of PUnit.unit)

theorem pathInterp_map_braiding (X Y : Path) :
    pathInterp.map (β_ X Y).hom = (β_ (pathInterp.obj X) (pathInterp.obj Y)).hom := by
  have hx := mkPathObj_path X; have hy := mkPathObj_path Y
  generalize X.as.as = Xf at hx; generalize Y.as.as = Yf at hy
  cases hx; cases hy
  change pathInterp.map (swapObj (mkPathObj Xf) (mkPathObj Yf)) =
    (β_ (pathInterp.obj (mkPathObj Xf)) (pathInterp.obj (mkPathObj Yf))).hom
  rw [swapObj_mkPathObj]
  induction Yf generalizing Xf with
  | unit =>
    dsimp only [swapObjAux, mkPathObj]
    simp only [CategoryTheory.Functor.map_comp, pathInterp_map_rightUnitor_hom,
      pathInterp_map_leftUnitor_inv]
    change (ρ_ _).hom ≫ (λ_ _).inv = (β_ _ (𝟙_ MatPlus)).hom
    rw [CategoryTheory.braiding_tensorUnit_right]
  | of b =>
    induction Xf with
    | unit =>
      dsimp only [swapObjAux, swapRightModeAux, mkPathObj]
      simp only [CategoryTheory.Functor.map_comp,
        pathInterp_map_leftUnitor_hom, pathInterp_map_rightUnitor_inv]
      change (λ_ _).hom ≫ (ρ_ _).inv = (β_ (𝟙_ MatPlus) _).hom
      rw [CategoryTheory.braiding_tensorUnit_left]
    | of a =>
      dsimp only [swapObjAux, swapRightModeAux, mkPathObj]
      apply MatPlus.hom_ext
      rw [pathInterp_sigma]
      change swapMatrix = reindexMatrix (finAddCommBlockEquiv 1 1)
      have h0 : finAddCommBlockEquiv 1 1 0 = 1 := by
        simpa using finAddCommBlockEquiv_castAdd 1 1 (0 : Fin 1)
      have h1 : finAddCommBlockEquiv 1 1 1 = 0 := by
        simpa using finAddCommBlockEquiv_natAdd 1 1 (0 : Fin 1)
      ext i j
      fin_cases i <;> fin_cases j <;> simp [swapMatrix_apply, reindexMatrix_apply, h0, h1]
    | tensor X₁ X₂ ih₁ ih₂ =>
      dsimp only [swapObjAux, swapRightModeAux, mkPathObj] at ih₁ ih₂ ⊢
      change pathInterp.map ((α_ (mkPathObj X₁) (mkPathObj X₂) pathMode).hom ≫
          (mkPathObj X₁ ◁ swapRightModeAux X₂) ≫
          (α_ (mkPathObj X₁) pathMode (mkPathObj X₂)).inv ≫
          (swapRightModeAux X₁ ▷ mkPathObj X₂) ≫
          (α_ pathMode (mkPathObj X₁) (mkPathObj X₂)).hom) =
        (β_ (pathInterp.obj (mkPathObj X₁) ⊗ pathInterp.obj (mkPathObj X₂))
          (pathInterp.obj pathMode)).hom
      simp only [CategoryTheory.Functor.map_comp,
        pathInterp_map_associator_hom, pathInterp_map_associator_inv, pathInterp_map_whiskerLeft,
        pathInterp_map_whiskerRight]
      rw [ih₁, ih₂]
      exact (BraidedCategory.braiding_tensor_left_hom _ _ _).symm
  | tensor Y₁ Y₂ ih₁ ih₂ =>
    dsimp only [swapObjAux, mkPathObj] at ih₁ ih₂ ⊢
    change pathInterp.map ((α_ (mkPathObj Xf) (mkPathObj Y₁) (mkPathObj Y₂)).inv ≫
        (swapObjAux Xf Y₁ ▷ mkPathObj Y₂) ≫
        (α_ (mkPathObj Y₁) (mkPathObj Xf) (mkPathObj Y₂)).hom ≫
        (mkPathObj Y₁ ◁ swapObjAux Xf Y₂) ≫
        (α_ (mkPathObj Y₁) (mkPathObj Y₂) (mkPathObj Xf)).inv) =
      (β_ (pathInterp.obj (mkPathObj Xf))
        (pathInterp.obj (mkPathObj Y₁) ⊗ pathInterp.obj (mkPathObj Y₂))).hom
    simp only [CategoryTheory.Functor.map_comp, pathInterp_map_associator_hom,
      pathInterp_map_associator_inv, pathInterp_map_whiskerLeft, pathInterp_map_whiskerRight]
    rw [ih₁, ih₂]
    exact (BraidedCategory.braiding_tensor_right_hom _ _ _).symm

instance instBraidedPathInterp : pathInterp.Braided where
  braided X Y := by
    have h1 : Functor.LaxMonoidal.μ pathInterp X Y ≫ pathInterp.map (β_ X Y).hom =
        pathInterp.map (β_ X Y).hom := by
      cases X; cases Y
      exact Category.id_comp (pathInterp.map (β_ _ _).hom)
    have h2 : (β_ (pathInterp.obj X) (pathInterp.obj Y)).hom ≫
        Functor.LaxMonoidal.μ pathInterp Y X =
        (β_ (pathInterp.obj X) (pathInterp.obj Y)).hom := by
      cases X; cases Y
      exact Category.comp_id (β_ (pathInterp.obj _) (pathInterp.obj _)).hom
    exact h1.trans ((pathInterp_map_braiding X Y).trans h2.symm)

theorem pathBialgebra :
    pathMu ≫ pathDelta =
      (pathDelta ⊗ₘ pathDelta) ≫ tensorμ pathMode pathMode pathMode pathMode ≫
        (pathMu ⊗ₘ pathMu) := by
  have hμ : toPath.map rawMiddleSwap = tensorμ pathMode pathMode pathMode pathMode := by
    change toPath.map ((α_ pathRawMode pathRawMode (pathRawMode ⊗ pathRawMode)).hom ≫
        (pathRawMode ◁ (α_ pathRawMode pathRawMode pathRawMode).inv) ≫
        (pathRawMode ◁ (rawSigma ▷ pathRawMode)) ≫
        (pathRawMode ◁ (α_ pathRawMode pathRawMode pathRawMode).hom) ≫
        (α_ pathRawMode pathRawMode (pathRawMode ⊗ pathRawMode)).inv) = _
    simp only [tensorμ, pathBraiding_mode_mode,
      CategoryTheory.Functor.map_comp, ← CategoryTheory.Quotient.associator_hom_obj,
      ← CategoryTheory.Quotient.associator_inv_obj, ← CategoryTheory.Quotient.whiskerLeft_map,
      ← CategoryTheory.Quotient.map_whiskerRight]
    rfl
  simpa [hμ] using pathBialgebra_raw

/-! ### Proposition 2.3: Factoring Linear Optics Through `Path` -/

/-- The beam splitter gate $\mathtt{BS}$ realized as a bipartite diagram in $\mathbf{Path}$
(`main.tex:320`, `figures/path-optics`). -/
@[expose] noncomputable def pathBS : pathMode ⊗ pathMode ⟶ pathMode ⊗ pathMode :=
  (pathDelta ⊗ₘ pathDelta) ≫ tensorμ pathMode pathMode pathMode pathMode ≫
    ((pathScalar ((Real.sqrt 2 : ℂ)⁻¹ * Complex.I) ⊗ₘ
        pathScalar ((Real.sqrt 2 : ℂ)⁻¹)) ⊗ₘ
      (pathScalar ((Real.sqrt 2 : ℂ)⁻¹) ⊗ₘ
        pathScalar ((Real.sqrt 2 : ℂ)⁻¹ * Complex.I))) ≫
    (pathMu ⊗ₘ pathMu)

/-- The phase shift gate $\mathtt{S}(\alpha)$ realized in $\mathbf{Path}$ (`main.tex:320`). -/
@[expose] noncomputable def pathPhase (α : Set.Icc (0 : ℝ) (2 * Real.pi)) :
    pathMode ⟶ pathMode :=
  pathScalar (Complex.exp (Complex.I * (α.1 : ℂ)))

private lemma finAddAssocEquiv_eq_mk' {a b c : ℕ} (i : Fin ((a + b) + c)) :
    finAddAssocEquiv a b c i = ⟨i.val, by omega⟩ :=
  Fin.ext (finAddAssocEquiv_val a b c i)

private lemma finAddAssocEquiv_symm_eq_mk' {a b c : ℕ} (i : Fin (a + (b + c))) :
    (finAddAssocEquiv a b c).symm i = ⟨i.val, by omega⟩ := by
  apply (finAddAssocEquiv a b c).injective
  rw [Equiv.apply_symm_apply]
  exact Fin.ext (finAddAssocEquiv_val a b c ⟨i.val, by omega⟩).symm

private lemma pathInterp_map_delta_eq :
    pathInterp.map pathDelta = (⟨deltaMatrix⟩ : MatPlus.mk 1 ⟶ MatPlus.mk 1 ⊗ MatPlus.mk 1) :=
  MatPlus.hom_ext pathInterp_delta

private lemma pathInterp_map_mu_eq :
    pathInterp.map pathMu = (⟨muMatrix⟩ : MatPlus.mk 1 ⊗ MatPlus.mk 1 ⟶ MatPlus.mk 1) :=
  MatPlus.hom_ext pathInterp_mu

private lemma pathInterp_map_scalar_eq (r : ℂ) :
    pathInterp.map (pathScalar r) = (⟨scalarMatrix r⟩ : MatPlus.mk 1 ⟶ MatPlus.mk 1) :=
  MatPlus.hom_ext (pathInterp_scalar r)

private lemma pathInterp_map_sigma_eq :
    pathInterp.map pathSigma =
      (⟨swapMatrix⟩ : MatPlus.mk 1 ⊗ MatPlus.mk 1 ⟶ MatPlus.mk 1 ⊗ MatPlus.mk 1) :=
  MatPlus.hom_ext pathInterp_sigma

theorem pathInterp_pathBS : (pathInterp.map pathBS).toMatrix = bsMatrix := by
  have hmap : pathInterp.map pathBS =
      ((⟨deltaMatrix⟩ : MatPlus.mk 1 ⟶ MatPlus.mk 1 ⊗ MatPlus.mk 1) ⊗ₘ
          (⟨deltaMatrix⟩ : MatPlus.mk 1 ⟶ MatPlus.mk 1 ⊗ MatPlus.mk 1)) ≫
        (((α_ (MatPlus.mk 1) (MatPlus.mk 1) (MatPlus.mk 1 ⊗ MatPlus.mk 1)).hom ≫
          (MatPlus.mk 1 ◁ (α_ (MatPlus.mk 1) (MatPlus.mk 1) (MatPlus.mk 1)).inv) ≫
          (MatPlus.mk 1 ◁
            ((⟨swapMatrix⟩ : MatPlus.mk 1 ⊗ MatPlus.mk 1 ⟶ MatPlus.mk 1 ⊗ MatPlus.mk 1) ▷
              MatPlus.mk 1)) ≫
          (MatPlus.mk 1 ◁ (α_ (MatPlus.mk 1) (MatPlus.mk 1) (MatPlus.mk 1)).hom) ≫
          (α_ (MatPlus.mk 1) (MatPlus.mk 1) (MatPlus.mk 1 ⊗ MatPlus.mk 1)).inv) ≫
        (((⟨scalarMatrix ((Real.sqrt 2 : ℂ)⁻¹ * Complex.I)⟩ : MatPlus.mk 1 ⟶ MatPlus.mk 1) ⊗ₘ
            (⟨scalarMatrix ((Real.sqrt 2 : ℂ)⁻¹)⟩ : MatPlus.mk 1 ⟶ MatPlus.mk 1)) ⊗ₘ
          ((⟨scalarMatrix ((Real.sqrt 2 : ℂ)⁻¹)⟩ : MatPlus.mk 1 ⟶ MatPlus.mk 1) ⊗ₘ
            (⟨scalarMatrix ((Real.sqrt 2 : ℂ)⁻¹ * Complex.I)⟩ : MatPlus.mk 1 ⟶ MatPlus.mk 1))) ≫
        ((⟨muMatrix⟩ : MatPlus.mk 1 ⊗ MatPlus.mk 1 ⟶ MatPlus.mk 1) ⊗ₘ
          (⟨muMatrix⟩ : MatPlus.mk 1 ⊗ MatPlus.mk 1 ⟶ MatPlus.mk 1))) := by
    simp only [pathBS, tensorμ, pathBraiding_mode_mode, CategoryTheory.Functor.map_comp,
      pathInterp_map_tensorHom, pathInterp_map_whiskerLeft, pathInterp_map_whiskerRight,
      pathInterp_map_associator_hom, pathInterp_map_associator_inv,
      pathInterp_map_delta_eq, pathInterp_map_mu_eq, pathInterp_map_scalar_eq,
      pathInterp_map_sigma_eq, Category.assoc]
    rfl
  rw [hmap]
  change blockDiag deltaMatrix deltaMatrix *
      ((reindexMatrix (finAddAssocEquiv 1 1 2) *
          (blockDiag (1 : Matrix (Fin 1) (Fin 1) ℂ) (reindexMatrix (finAddAssocEquiv 1 1 1).symm) *
            (blockDiag (1 : Matrix (Fin 1) (Fin 1) ℂ)
              (blockDiag swapMatrix (1 : Matrix (Fin 1) (Fin 1) ℂ)) *
              (blockDiag (1 : Matrix (Fin 1) (Fin 1) ℂ) (reindexMatrix (finAddAssocEquiv 1 1 1)) *
                reindexMatrix (finAddAssocEquiv 1 1 2).symm)))) *
        (blockDiag
          (blockDiag (scalarMatrix ((Real.sqrt 2 : ℂ)⁻¹ * Complex.I))
            (scalarMatrix ((Real.sqrt 2 : ℂ)⁻¹)))
          (blockDiag (scalarMatrix ((Real.sqrt 2 : ℂ)⁻¹))
            (scalarMatrix ((Real.sqrt 2 : ℂ)⁻¹ * Complex.I))) *
        blockDiag muMatrix muMatrix)) = bsMatrix
  have hmid :
      reindexMatrix (finAddAssocEquiv 1 1 2) *
        (blockDiag (1 : Matrix (Fin 1) (Fin 1) ℂ) (reindexMatrix (finAddAssocEquiv 1 1 1).symm) *
          (blockDiag (1 : Matrix (Fin 1) (Fin 1) ℂ)
            (blockDiag swapMatrix (1 : Matrix (Fin 1) (Fin 1) ℂ)) *
            (blockDiag (1 : Matrix (Fin 1) (Fin 1) ℂ) (reindexMatrix (finAddAssocEquiv 1 1 1)) *
              reindexMatrix (finAddAssocEquiv 1 1 2).symm))) =
      (blockDiag (1 : Matrix (Fin 1) (Fin 1) ℂ)
        (Matrix.of fun (x y : Fin (1 + (1 + 1))) ↦
          blockDiag swapMatrix (1 : Matrix (Fin 1) (Fin 1) ℂ)
            ⟨x.val, by omega⟩ ⟨y.val, by omega⟩)).submatrix
        (finAddAssocEquiv 1 1 2) (finAddAssocEquiv 1 1 2) := by
    have h1 :
        blockDiag (1 : Matrix (Fin 1) (Fin 1) ℂ) (reindexMatrix (finAddAssocEquiv 1 1 1).symm) *
          (blockDiag (1 : Matrix (Fin 1) (Fin 1) ℂ)
            (blockDiag swapMatrix (1 : Matrix (Fin 1) (Fin 1) ℂ)) *
            blockDiag (1 : Matrix (Fin 1) (Fin 1) ℂ) (reindexMatrix (finAddAssocEquiv 1 1 1))) =
        blockDiag (1 : Matrix (Fin 1) (Fin 1) ℂ)
          ((blockDiag swapMatrix (1 : Matrix (Fin 1) (Fin 1) ℂ)).submatrix
            (finAddAssocEquiv 1 1 1).symm (finAddAssocEquiv 1 1 1).symm) := by
      rw [blockDiag_mul, Matrix.one_mul, blockDiag_mul, Matrix.one_mul, reindexMatrix_mul_right,
        reindexMatrix_mul_left, Matrix.submatrix_submatrix]
      rfl
    have hswap :
        (blockDiag swapMatrix (1 : Matrix (Fin 1) (Fin 1) ℂ)).submatrix
          (finAddAssocEquiv 1 1 1).symm (finAddAssocEquiv 1 1 1).symm =
        Matrix.of fun (x y : Fin (1 + (1 + 1))) ↦
          blockDiag swapMatrix (1 : Matrix (Fin 1) (Fin 1) ℂ)
            ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ := by
      ext x y
      simp only [Matrix.submatrix_apply, Matrix.of_apply, finAddAssocEquiv_symm_eq_mk']
    calc _ = reindexMatrix (finAddAssocEquiv 1 1 2) *
            ((blockDiag (1 : Matrix (Fin 1) (Fin 1) ℂ)
                (reindexMatrix (finAddAssocEquiv 1 1 1).symm) *
              (blockDiag (1 : Matrix (Fin 1) (Fin 1) ℂ)
                  (blockDiag swapMatrix (1 : Matrix (Fin 1) (Fin 1) ℂ)) *
                blockDiag (1 : Matrix (Fin 1) (Fin 1) ℂ)
                  (reindexMatrix (finAddAssocEquiv 1 1 1)))) *
              reindexMatrix (finAddAssocEquiv 1 1 2).symm) := by
          simp only [Matrix.mul_assoc]
      _ = reindexMatrix (finAddAssocEquiv 1 1 2) *
            (blockDiag (1 : Matrix (Fin 1) (Fin 1) ℂ)
              ((blockDiag swapMatrix (1 : Matrix (Fin 1) (Fin 1) ℂ)).submatrix
                (finAddAssocEquiv 1 1 1).symm (finAddAssocEquiv 1 1 1).symm) *
              reindexMatrix (finAddAssocEquiv 1 1 2).symm) := by rw [h1]
      _ = _ := by
          rw [hswap, reindexMatrix_mul_right, reindexMatrix_mul_left, Matrix.submatrix_submatrix]
          simp
  rw [hmid]
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Fin.sum_univ_add, Fin.sum_univ_two,
    finAddAssocEquiv_eq_mk']
  fin_cases i <;> fin_cases j <;>
    simp [blockDiag_apply, finSumFinEquiv, Fin.addCases, swapMatrix_apply, bsMatrix_apply]

theorem pathInterp_pathPhase (α : Set.Icc (0 : ℝ) (2 * Real.pi)) :
    (pathInterp.map (pathPhase α)).toMatrix = phaseMatrix α.1 := by
  rw [pathPhase, pathInterp_scalar]
  ext i j
  simp [phaseMatrix_apply]

/-- Coupon map translating `LO` generators into `Path`. -/
@[expose] noncomputable def loToPathCoupon : (g : loSig.Coupon) →
    FreeMonoidalCategory.projectObj (fun _ : loSig.Obj ↦ pathMode) (loSig.src g) ⟶
    FreeMonoidalCategory.projectObj (fun _ : loSig.Obj ↦ pathMode) (loSig.tgt g)
  | .bs => pathBS
  | .phase α => pathPhase α

/-- Proposition 2.3 (`main.tex:317-326`): the strong monoidal functor $F : \mathbf{LO} \to
\mathbf{Path}$ mapping beam splitters and phase shifts to their Path diagrams. -/
@[expose] noncomputable def loToPath : LO ⥤ Path :=
  TauCeti.TensorSignature.FreeMonoidal.lift (S := loSig) (D := Path)
    (fun _ ↦ pathMode) loToPathCoupon

noncomputable instance instMonoidalLoToPath : loToPath.Monoidal :=
  inferInstanceAs
    (TauCeti.TensorSignature.FreeMonoidal.lift (S := loSig) (D := Path)
      (fun _ ↦ pathMode) loToPathCoupon).Monoidal

theorem loToPath_bsGate : loToPath.map bsGate = pathBS :=
  TauCeti.TensorSignature.FreeMonoidal.lift_map_coupon (S := loSig) (D := Path)
    (fun _ ↦ pathMode) loToPathCoupon LOGen.bs

theorem loToPath_phaseGate (α : Set.Icc (0 : ℝ) (2 * Real.pi)) :
    loToPath.map (phaseGate α) = pathPhase α :=
  TauCeti.TensorSignature.FreeMonoidal.lift_map_coupon (S := loSig) (D := Path)
    (fun _ ↦ pathMode) loToPathCoupon (LOGen.phase α)

private lemma matPlus_eqToHom_assoc_hom {a b c x y z : MatPlus}
    (hx : a = x) (hy : b = y) (hz : c = z) :
    (α_ a b c).hom = eqToHom (by rw [hx, hy, hz]) ≫ (α_ x y z).hom ≫
      eqToHom (by rw [hx, hy, hz]) := by
  subst hx hy hz; simp

private lemma matPlus_eqToHom_assoc_inv {a b c x y z : MatPlus}
    (hx : a = x) (hy : b = y) (hz : c = z) :
    (α_ a b c).inv = eqToHom (by rw [hx, hy, hz]) ≫ (α_ x y z).inv ≫
      eqToHom (by rw [hx, hy, hz]) := by
  subst hx hy hz; simp

private lemma matPlus_eqToHom_leftUnitor_hom {a x : MatPlus} (hx : a = x) :
    (λ_ a).hom = eqToHom (by rw [hx]) ≫ (λ_ x).hom ≫ eqToHom hx.symm := by
  subst hx; simp

private lemma matPlus_eqToHom_leftUnitor_inv {a x : MatPlus} (hx : a = x) :
    (λ_ a).inv = eqToHom hx ≫ (λ_ x).inv ≫ eqToHom (by rw [hx]) := by
  subst hx; simp

private lemma matPlus_eqToHom_rightUnitor_hom {a x : MatPlus} (hx : a = x) :
    (ρ_ a).hom = eqToHom (by rw [hx]) ≫ (ρ_ x).hom ≫ eqToHom hx.symm := by
  subst hx; simp

private lemma matPlus_eqToHom_rightUnitor_inv {a x : MatPlus} (hx : a = x) :
    (ρ_ a).inv = eqToHom hx ≫ (ρ_ x).inv ≫ eqToHom (by rw [hx]) := by
  subst hx; simp

private lemma matPlus_eqToHom_whiskerLeft {a b₁ b₂ x y₁ y₂ : MatPlus}
    (hx : a = x) (hy1 : b₁ = y₁) (hy2 : b₂ = y₂) (f : y₁ ⟶ y₂) :
    a ◁ (eqToHom hy1 ≫ f ≫ eqToHom hy2.symm) =
      eqToHom (by rw [hx, hy1]) ≫ (x ◁ f) ≫ eqToHom (by rw [hx, hy2]) := by
  subst hx hy1 hy2; simp

private lemma matPlus_eqToHom_whiskerRight {a₁ a₂ b x₁ x₂ y : MatPlus}
    (hx1 : a₁ = x₁) (hx2 : a₂ = x₂) (hy : b = y) (f : x₁ ⟶ x₂) :
    (eqToHom hx1 ≫ f ≫ eqToHom hx2.symm) ▷ b =
      eqToHom (by rw [hx1, hy]) ≫ (f ▷ y) ≫ eqToHom (by rw [hx2, hy]) := by
  subst hx1 hx2 hy; simp

/-- Proposition 2.3 (`main.tex:322-326`): the classical interpretation $\mathcal{U} : \mathbf{LO}
\to \mathbf{Mat}_\oplus$ factors strictly through the Path calculus as
`loToPath ⋙ pathInterp = classicalInterp` ($\mathcal{U} = F \circ \mathcal{C}$). -/
theorem loToPath_comp_pathInterp : loToPath ⋙ pathInterp = classicalInterp := by
  have hobj : ∀ X : LO, (loToPath ⋙ pathInterp).obj X = classicalInterp.obj X := by
    intro X
    cases X with | mk Xf =>
    induction Xf with
    | unit => rfl
    | of _ => rfl
    | tensor X₁ X₂ ih₁ ih₂ =>
      change (loToPath ⋙ pathInterp).obj ⟨X₁⟩ ⊗ (loToPath ⋙ pathInterp).obj ⟨X₂⟩ =
        classicalInterp.obj ⟨X₁⟩ ⊗ classicalInterp.obj ⟨X₂⟩
      rw [ih₁, ih₂]
  refine CategoryTheory.Functor.ext hobj (fun X Y f ↦ ?_)
  refine TauCeti.TensorSignature.FreeMonoidal.Hom.inductionOn f
    (motive := fun {X Y} f ↦
      (loToPath ⋙ pathInterp).map f =
        eqToHom (hobj X) ≫ classicalInterp.map f ≫ eqToHom (hobj Y).symm)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro X; simp [classicalInterp.map_id]
  · intro X Y Z
    have hlhs : (loToPath ⋙ pathInterp).map (α_ X Y Z).hom =
        (α_ ((loToPath ⋙ pathInterp).obj X) ((loToPath ⋙ pathInterp).obj Y)
          ((loToPath ⋙ pathInterp).obj Z)).hom :=
      Eq.trans
        (congrArg pathInterp.map
          (TauCeti.TensorSignature.FreeMonoidal.lift_map_associator_hom
            (S := loSig) (D := Path) (fun _ ↦ pathMode) loToPathCoupon X Y Z))
        (pathInterp_map_associator_hom (loToPath.obj X) (loToPath.obj Y) (loToPath.obj Z))
    have hrhs : classicalInterp.map (α_ X Y Z).hom =
        (α_ (classicalInterp.obj X) (classicalInterp.obj Y) (classicalInterp.obj Z)).hom :=
      TauCeti.TensorSignature.FreeMonoidal.lift_map_associator_hom
        (S := loSig) (D := MatPlus) (fun _ ↦ MatPlus.mk 1) loCouponInterp X Y Z
    rw [hlhs, hrhs]
    exact matPlus_eqToHom_assoc_hom (hobj X) (hobj Y) (hobj Z)
  · intro X Y Z
    have hlhs : (loToPath ⋙ pathInterp).map (α_ X Y Z).inv =
        (α_ ((loToPath ⋙ pathInterp).obj X) ((loToPath ⋙ pathInterp).obj Y)
          ((loToPath ⋙ pathInterp).obj Z)).inv :=
      Eq.trans
        (congrArg pathInterp.map
          (TauCeti.TensorSignature.FreeMonoidal.lift_map_associator_inv
            (S := loSig) (D := Path) (fun _ ↦ pathMode) loToPathCoupon X Y Z))
        (pathInterp_map_associator_inv (loToPath.obj X) (loToPath.obj Y) (loToPath.obj Z))
    have hrhs : classicalInterp.map (α_ X Y Z).inv =
        (α_ (classicalInterp.obj X) (classicalInterp.obj Y) (classicalInterp.obj Z)).inv :=
      TauCeti.TensorSignature.FreeMonoidal.lift_map_associator_inv
        (S := loSig) (D := MatPlus) (fun _ ↦ MatPlus.mk 1) loCouponInterp X Y Z
    rw [hlhs, hrhs]
    exact matPlus_eqToHom_assoc_inv (hobj X) (hobj Y) (hobj Z)
  · intro X
    have hlhs : (loToPath ⋙ pathInterp).map (λ_ X).hom =
        (λ_ ((loToPath ⋙ pathInterp).obj X)).hom :=
      Eq.trans
        (congrArg pathInterp.map
          (TauCeti.TensorSignature.FreeMonoidal.lift_map_leftUnitor_hom
            (S := loSig) (D := Path) (fun _ ↦ pathMode) loToPathCoupon X))
        (pathInterp_map_leftUnitor_hom (loToPath.obj X))
    have hrhs : classicalInterp.map (λ_ X).hom = (λ_ (classicalInterp.obj X)).hom :=
      TauCeti.TensorSignature.FreeMonoidal.lift_map_leftUnitor_hom
        (S := loSig) (D := MatPlus) (fun _ ↦ MatPlus.mk 1) loCouponInterp X
    rw [hlhs, hrhs]
    exact matPlus_eqToHom_leftUnitor_hom (hobj X)
  · intro X
    have hlhs : (loToPath ⋙ pathInterp).map (λ_ X).inv =
        (λ_ ((loToPath ⋙ pathInterp).obj X)).inv :=
      Eq.trans
        (congrArg pathInterp.map
          (TauCeti.TensorSignature.FreeMonoidal.lift_map_leftUnitor_inv
            (S := loSig) (D := Path) (fun _ ↦ pathMode) loToPathCoupon X))
        (pathInterp_map_leftUnitor_inv (loToPath.obj X))
    have hrhs : classicalInterp.map (λ_ X).inv = (λ_ (classicalInterp.obj X)).inv :=
      TauCeti.TensorSignature.FreeMonoidal.lift_map_leftUnitor_inv
        (S := loSig) (D := MatPlus) (fun _ ↦ MatPlus.mk 1) loCouponInterp X
    rw [hlhs, hrhs]
    exact matPlus_eqToHom_leftUnitor_inv (hobj X)
  · intro X
    have hlhs : (loToPath ⋙ pathInterp).map (ρ_ X).hom =
        (ρ_ ((loToPath ⋙ pathInterp).obj X)).hom :=
      Eq.trans
        (congrArg pathInterp.map
          (TauCeti.TensorSignature.FreeMonoidal.lift_map_rightUnitor_hom
            (S := loSig) (D := Path) (fun _ ↦ pathMode) loToPathCoupon X))
        (pathInterp_map_rightUnitor_hom (loToPath.obj X))
    have hrhs : classicalInterp.map (ρ_ X).hom = (ρ_ (classicalInterp.obj X)).hom :=
      TauCeti.TensorSignature.FreeMonoidal.lift_map_rightUnitor_hom
        (S := loSig) (D := MatPlus) (fun _ ↦ MatPlus.mk 1) loCouponInterp X
    rw [hlhs, hrhs]
    exact matPlus_eqToHom_rightUnitor_hom (hobj X)
  · intro X
    have hlhs : (loToPath ⋙ pathInterp).map (ρ_ X).inv =
        (ρ_ ((loToPath ⋙ pathInterp).obj X)).inv :=
      Eq.trans
        (congrArg pathInterp.map
          (TauCeti.TensorSignature.FreeMonoidal.lift_map_rightUnitor_inv
            (S := loSig) (D := Path) (fun _ ↦ pathMode) loToPathCoupon X))
        (pathInterp_map_rightUnitor_inv (loToPath.obj X))
    have hrhs : classicalInterp.map (ρ_ X).inv = (ρ_ (classicalInterp.obj X)).inv :=
      TauCeti.TensorSignature.FreeMonoidal.lift_map_rightUnitor_inv
        (S := loSig) (D := MatPlus) (fun _ ↦ MatPlus.mk 1) loCouponInterp X
    rw [hlhs, hrhs]
    exact matPlus_eqToHom_rightUnitor_inv (hobj X)
  · intro g
    cases g with
    | bs =>
      change pathInterp.map (loToPath.map bsGate) =
        eqToHom rfl ≫ classicalInterp.map bsGate ≫ eqToHom rfl
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      have h1 : pathInterp.map (loToPath.map bsGate) = pathInterp.map pathBS :=
        congrArg pathInterp.map loToPath_bsGate
      have h2 : classicalInterp.map bsGate = (⟨bsMatrix⟩ : MatPlus.mk 1 ⊗ MatPlus.mk 1 ⟶
          MatPlus.mk 1 ⊗ MatPlus.mk 1) :=
        TauCeti.TensorSignature.FreeMonoidal.lift_map_coupon (S := loSig) (D := MatPlus)
          (fun _ ↦ MatPlus.mk 1) loCouponInterp LOGen.bs
      rw [h1, h2]
      exact MatPlus.hom_ext pathInterp_pathBS
    | phase α =>
      change pathInterp.map (loToPath.map (phaseGate α)) =
        eqToHom rfl ≫ classicalInterp.map (phaseGate α) ≫ eqToHom rfl
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      have h1 : pathInterp.map (loToPath.map (phaseGate α)) = pathInterp.map (pathPhase α) :=
        congrArg pathInterp.map (loToPath_phaseGate α)
      have h2 : classicalInterp.map (phaseGate α) =
          (⟨phaseMatrix α.1⟩ : MatPlus.mk 1 ⟶ MatPlus.mk 1) :=
        TauCeti.TensorSignature.FreeMonoidal.lift_map_coupon (S := loSig) (D := MatPlus)
          (fun _ ↦ MatPlus.mk 1) loCouponInterp (LOGen.phase α)
      rw [h1, h2]
      exact MatPlus.hom_ext (pathInterp_pathPhase α)
  · intro X Y Z f g ihf ihg
    rw [(loToPath ⋙ pathInterp).map_comp, ihf, ihg, classicalInterp.map_comp]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  · intro X Y₁ Y₂ f ihf
    have hlhs : (loToPath ⋙ pathInterp).map (X ◁ f) =
        (loToPath ⋙ pathInterp).obj X ◁ (loToPath ⋙ pathInterp).map f :=
      Eq.trans
        (congrArg pathInterp.map
          (TauCeti.TensorSignature.FreeMonoidal.lift_map_whiskerLeft
            (S := loSig) (D := Path) (fun _ ↦ pathMode) loToPathCoupon X f))
        (pathInterp_map_whiskerLeft (loToPath.obj X) (loToPath.map f))
    have hrhs : classicalInterp.map (X ◁ f) = classicalInterp.obj X ◁ classicalInterp.map f :=
      TauCeti.TensorSignature.FreeMonoidal.lift_map_whiskerLeft
        (S := loSig) (D := MatPlus) (fun _ ↦ MatPlus.mk 1) loCouponInterp X f
    rw [hlhs, hrhs, ihf]
    exact matPlus_eqToHom_whiskerLeft (hobj X) (hobj Y₁) (hobj Y₂) (classicalInterp.map f)
  · intro X₁ X₂ f Y ihf
    have hlhs : (loToPath ⋙ pathInterp).map (f ▷ Y) =
        (loToPath ⋙ pathInterp).map f ▷ (loToPath ⋙ pathInterp).obj Y :=
      Eq.trans
        (congrArg pathInterp.map
          (TauCeti.TensorSignature.FreeMonoidal.lift_map_whiskerRight
            (S := loSig) (D := Path) (fun _ ↦ pathMode) loToPathCoupon f Y))
        (pathInterp_map_whiskerRight (loToPath.map f) (loToPath.obj Y))
    have hrhs : classicalInterp.map (f ▷ Y) = classicalInterp.map f ▷ classicalInterp.obj Y :=
      TauCeti.TensorSignature.FreeMonoidal.lift_map_whiskerRight
        (S := loSig) (D := MatPlus) (fun _ ↦ MatPlus.mk 1) loCouponInterp f Y
    rw [hlhs, hrhs, ihf]
    exact matPlus_eqToHom_whiskerRight (hobj X₁) (hobj X₂) (hobj Y) (classicalInterp.map f)

end Papers.arxiv_2204_12985

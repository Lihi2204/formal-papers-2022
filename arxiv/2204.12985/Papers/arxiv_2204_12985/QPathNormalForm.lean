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

public import Papers.arxiv_2204_12985.QPathExamples
public import Papers.arxiv_2204_12985.WeightedBipartite

import Mathlib.Tactic.CategoryTheory.Coherence
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Normal Form for $\mathbf{QPath}$ (Section 4, Proposition 4.1)

This module proves Proposition 4.1 (Normal Form) from Section 4 of de Felice and Coecke
(`main.tex`, lines 570–591): every closed diagram in
$\mathbf{QPathRaw}$ reduces in `QPathNorm` (using only the classical `Path` axioms, symmetry
naturality, and the normalisation laws) to a scalar multiple $N_d$ of a weighted bipartite graph
diagram `bipartiteClosedDiagramNorm p q G.weight`.

## Main definitions

* `Papers.arxiv_2204_12985.qNormObj`, `qNormKetN`, `qNormBraN`: $k$-mode objects and
  $\ket{1}^{\otimes p}$, $\bra{1}^{\otimes q}$ in `QPathNorm`.
* `Papers.arxiv_2204_12985.bipartiteClosedDiagramNorm`: normal-form closed bipartite diagram
  $\ket{1}^{\otimes p} \mathbin{;} \mathrm{matrixDiag}(p, q, M) \mathbin{;} \bra{1}^{\otimes q}$
  in `QPathNorm`.

## Main results

* `Papers.arxiv_2204_12985.qpath_closed_normal_form` (**Proposition 4.1**, `main.tex:583-591`):
  every closed raw diagram reduces in `QPathNorm` to `N • bipartiteClosedDiagramNorm p q G.weight`.

## References

* Giovanni de Felice, Bob Coecke, *Quantum Linear Optics via String Diagrams*, QPL 2022,
  arXiv:2204.12985, DOI:10.4204/EPTCS.394.6.
-/

open CategoryTheory MonoidalCategory BraidedCategory
open scoped Matrix

namespace Papers.arxiv_2204_12985

public section

/-- The $k$-mode object $a^{\otimes k}$ in `QPathNorm`. -/
noncomputable abbrev qNormObj : ℕ → QPathNorm
  | 0 => 𝟙_ QPathNorm
  | k + 1 => qNormObj k ⊗ qpathNormMode

/-- Identification of `qNormObj k` with `pathToQPathNorm.obj (pathObj k)`. -/
theorem qNormObj_eq (k : ℕ) : qNormObj k = pathToQPathNorm.obj (pathObj k) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (· ⊗ qpathNormMode) ih

/-- The $p$-photon single-mode state $\ket{1}^{\otimes p} : I \to a^{\otimes p}$ in
`QPathNorm`. -/
@[expose] noncomputable def qNormKetN : (p : ℕ) → (𝟙_ QPathNorm ⟶ qNormObj p)
  | 0 => 𝟙 (𝟙_ QPathNorm)
  | p + 1 => (λ_ (𝟙_ QPathNorm)).inv ≫ (qNormKetN p ⊗ₘ qNormKet 1)

/-- The $q$-photon single-mode effect $\bra{1}^{\otimes q} : a^{\otimes q} \to I$ in
`QPathNorm`. -/
@[expose] noncomputable def qNormBraN : (q : ℕ) → (qNormObj q ⟶ 𝟙_ QPathNorm)
  | 0 => 𝟙 (𝟙_ QPathNorm)
  | q + 1 => (qNormBraN q ⊗ₘ qNormBra 1) ≫ (λ_ (𝟙_ QPathNorm)).hom

/-- Normal-form closed bipartite diagram $\ket{1}^{\otimes p} \mathbin{;} \mathrm{matrixDiag}(M)
\mathbin{;} \bra{1}^{\otimes q}$ in `QPathNorm` (`main.tex:574-586`). -/
@[expose] noncomputable def bipartiteClosedDiagramNorm (p q : ℕ) (M : Matrix (Fin p) (Fin q) ℂ) :
    𝟙_ QPathNorm ⟶ 𝟙_ QPathNorm :=
  qNormKetN p ≫ eqToHom (qNormObj_eq p) ≫ pathToQPathNorm.map (matrixDiag p q M) ≫
    eqToHom (qNormObj_eq q).symm ≫ qNormBraN q

private lemma eqToHom_tensor {C : Type*} [Category C] [MonoidalCategory C]
    {A A' B B' : C} (hA : A = A') (hB : B = B') :
    eqToHom (by rw [hA, hB] : A ⊗ B = A' ⊗ B') = eqToHom hA ⊗ₘ eqToHom hB := by subst hA hB; simp

private lemma eqToHom_assoc_hom {C : Type*} [Category C] [MonoidalCategory C]
    {A A' B B' D D' : C} (hA : A = A') (hB : B = B') (hD : D = D') :
    eqToHom (by rw [hA, hB, hD]) ≫ (α_ A' B' D').hom ≫ eqToHom (by rw [hA, hB, hD]) =
      (α_ A B D).hom := by subst hA hB hD; simp

private lemma eqToHom_assoc_inv {C : Type*} [Category C] [MonoidalCategory C]
    {A A' B B' D D' : C} (hA : A = A') (hB : B = B') (hD : D = D') :
    eqToHom (by rw [hA, hB, hD]) ≫ (α_ A' B' D').inv ≫ eqToHom (by rw [hA, hB, hD]) =
      (α_ A B D).inv := by subst hA hB hD; simp

private lemma eqToHom_leftUnitor_hom {C : Type*} [Category C] [MonoidalCategory C]
    {A A' : C} (hA : A = A') :
    eqToHom (by rw [hA] : 𝟙_ C ⊗ A = 𝟙_ C ⊗ A') ≫ (λ_ A').hom ≫ eqToHom hA.symm =
      (λ_ A).hom := by subst hA; simp

private lemma eqToHom_leftUnitor_inv {C : Type*} [Category C] [MonoidalCategory C]
    {A A' : C} (hA : A = A') :
    eqToHom hA ≫ (λ_ A').inv ≫ eqToHom (by rw [hA] : 𝟙_ C ⊗ A' = 𝟙_ C ⊗ A) =
      (λ_ A).inv := by subst hA; simp

private lemma eqToHom_rightUnitor_hom {C : Type*} [Category C] [MonoidalCategory C]
    {A A' : C} (hA : A = A') :
    eqToHom (by rw [hA] : A ⊗ 𝟙_ C = A' ⊗ 𝟙_ C) ≫ (ρ_ A').hom ≫ eqToHom hA.symm =
      (ρ_ A).hom := by subst hA; simp

private lemma eqToHom_rightUnitor_inv {C : Type*} [Category C] [MonoidalCategory C]
    {A A' : C} (hA : A = A') :
    eqToHom hA ≫ (ρ_ A').inv ≫ eqToHom (by rw [hA] : A' ⊗ 𝟙_ C = A ⊗ 𝟙_ C) =
      (ρ_ A).inv := by subst hA; simp

private lemma eqToHom_whiskerLeft {C : Type*} [Category C] [MonoidalCategory C]
    {W W' A A' B B' : C} (hW : W = W') (hA : A = A') (hB : B = B') (g : A' ⟶ B') :
    eqToHom (by rw [hW, hA] : W ⊗ A = W' ⊗ A') ≫ (W' ◁ g) ≫
        eqToHom (by rw [hW, hB] : W' ⊗ B' = W ⊗ B) =
      W ◁ (eqToHom hA ≫ g ≫ eqToHom hB.symm) := by subst hW hA hB; simp

private lemma eqToHom_whiskerRight {C : Type*} [Category C] [MonoidalCategory C]
    {A A' B B' W W' : C} (hA : A = A') (hB : B = B') (hW : W = W') (g : A' ⟶ B') :
    eqToHom (by rw [hA, hW] : A ⊗ W = A' ⊗ W') ≫ (g ▷ W') ≫
        eqToHom (by rw [hB, hW] : B' ⊗ W' = B ⊗ W) =
      (eqToHom hA ≫ g ≫ eqToHom hB.symm) ▷ W := by subst hA hB hW; simp

private abbrev ObjTree : Type := FreeMonoidalCategory PUnit.{1}

private abbrev mkPathObjC : ObjTree → Path
  | .unit => 𝟙_ Path
  | .of _ => pathMode
  | .tensor X Y => mkPathObjC X ⊗ mkPathObjC Y

private noncomputable abbrev mkQNormObjC : ObjTree → QPathNorm
  | .unit => 𝟙_ QPathNorm
  | .of _ => qpathNormMode
  | .tensor X Y => mkQNormObjC X ⊗ mkQNormObjC Y

private abbrev pathTree : ℕ → ObjTree
  | 0 => .unit
  | k + 1 => .tensor (pathTree k) (.of PUnit.unit)

private lemma mkPathObjC_pathTree (k : ℕ) : mkPathObjC (pathTree k) = pathObj k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (· ⊗ pathMode) ih

private lemma mkQNormObjC_pathTree (k : ℕ) : mkQNormObjC (pathTree k) = qNormObj k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (· ⊗ qpathNormMode) ih

private lemma mkQNormObjC_eq (t : ObjTree) :
    mkQNormObjC t = pathToQPathNorm.obj (mkPathObjC t) := by
  induction t with
  | unit => rfl
  | of u => cases u; rfl
  | tensor A B ihA ihB =>
    change mkQNormObjC A ⊗ mkQNormObjC B =
      pathToQPathNorm.obj (mkPathObjC A) ⊗ pathToQPathNorm.obj (mkPathObjC B)
    rw [ihA, ihB]

private noncomputable def pNormMap {X Y : ObjTree}
    (P : mkPathObjC X ⟶ mkPathObjC Y) : mkQNormObjC X ⟶ mkQNormObjC Y :=
  eqToHom (mkQNormObjC_eq X) ≫ pathToQPathNorm.map P ≫ eqToHom (mkQNormObjC_eq Y).symm

private lemma pNormMap_id (X : ObjTree) :
    pNormMap (𝟙 (mkPathObjC X)) = 𝟙 (mkQNormObjC X) := by
  unfold pNormMap; simp

private lemma pNormMap_comp {X Y Z : ObjTree}
    (P : mkPathObjC X ⟶ mkPathObjC Y) (Q : mkPathObjC Y ⟶ mkPathObjC Z) :
    pNormMap (X := X) (Y := Z) (P ≫ Q) = pNormMap P ≫ pNormMap Q := by
  unfold pNormMap
  simp only [Functor.map_comp, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

private lemma pNormMap_tensorHom {X₁ Y₁ X₂ Y₂ : ObjTree}
    (f : mkPathObjC X₁ ⟶ mkPathObjC Y₁) (g : mkPathObjC X₂ ⟶ mkPathObjC Y₂) :
    pNormMap (X := .tensor X₁ X₂) (Y := .tensor Y₁ Y₂) (f ⊗ₘ g) = pNormMap f ⊗ₘ pNormMap g := by
  obtain ⟨fr, hf⟩ := toPath.map_surjective f
  obtain ⟨gr, hg⟩ := toPath.map_surjective g
  subst hf hg
  have hmap : pathToQPathNorm.map (toPath.map fr ⊗ₘ toPath.map gr) =
      pathToQPathNorm.map (toPath.map fr) ⊗ₘ pathToQPathNorm.map (toPath.map gr) := by
    rw [CategoryTheory.Quotient.map_tensorHom_map fr gr]
    have h2 : pathRawToQPathRaw.map (fr ⊗ₘ gr) =
        pathRawToQPathRaw.map fr ⊗ₘ pathRawToQPathRaw.map gr :=
      TauCeti.TensorSignature.FreeMonoidal.lift_map_tensorHom (S := pathSig) (D := QPathRaw)
        (fun _ ↦ qpathRawMode) pathRawToQPathRawCoupon fr gr
    exact (congrArg (fun k ↦ toQPathNorm.map (qpathRawToLin.map k)) h2).trans
      ((congrArg toQPathNorm.map (qpathRawToLin_map_tensorHom _ _)).trans
        (toQPathNorm_map_tensorHom _ _))
  unfold pNormMap
  have hconj : ∀ {A B : QPathNorm} (u₁ u₂ : A ⟶ B) (e₁ e₁' : mkQNormObjC (.tensor X₁ X₂) ⟶ A)
      (e₂ e₂' : B ⟶ mkQNormObjC (.tensor Y₁ Y₂)),
      e₁ = e₁' → u₁ = u₂ → e₂ = e₂' → e₁ ≫ u₁ ≫ e₂ = e₁' ≫ u₂ ≫ e₂' := by
    rintro _ _ _ _ _ _ _ _ rfl rfl rfl; rfl
  refine (hconj _ _ _ _ _ _ (eqToHom_tensor (mkQNormObjC_eq X₁) (mkQNormObjC_eq X₂)) hmap
    (eqToHom_tensor (mkQNormObjC_eq Y₁).symm (mkQNormObjC_eq Y₂).symm)).trans ?_
  change (eqToHom (mkQNormObjC_eq X₁) ⊗ₘ eqToHom (mkQNormObjC_eq X₂)) ≫
      (pathToQPathNorm.map (toPath.map fr) ⊗ₘ pathToQPathNorm.map (toPath.map gr)) ≫
      (eqToHom (mkQNormObjC_eq Y₁).symm ⊗ₘ eqToHom (mkQNormObjC_eq Y₂).symm) = _
  rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]

private lemma pNormMap_whiskerLeft (X : ObjTree) {Y₁ Y₂ : ObjTree}
    (f : mkPathObjC Y₁ ⟶ mkPathObjC Y₂) :
    pNormMap (X := .tensor X Y₁) (Y := .tensor X Y₂) (mkPathObjC X ◁ f) =
      mkQNormObjC X ◁ pNormMap f := by
  rw [← id_tensorHom, pNormMap_tensorHom, pNormMap_id, id_tensorHom]

private lemma pNormMap_whiskerRight {X₁ X₂ : ObjTree}
    (f : mkPathObjC X₁ ⟶ mkPathObjC X₂) (Y : ObjTree) :
    pNormMap (X := .tensor X₁ Y) (Y := .tensor X₂ Y) (f ▷ mkPathObjC Y) =
      pNormMap f ▷ mkQNormObjC Y := by
  rw [← tensorHom_id, pNormMap_tensorHom, pNormMap_id, tensorHom_id]

private lemma pNormMap_associator_hom (X Y Z : ObjTree) :
    pNormMap (X := .tensor (.tensor X Y) Z) (Y := .tensor X (.tensor Y Z))
        (α_ (mkPathObjC X) (mkPathObjC Y) (mkPathObjC Z)).hom =
      (α_ (mkQNormObjC X) (mkQNormObjC Y) (mkQNormObjC Z)).hom := by
  unfold pNormMap
  have hmap : pathToQPathNorm.map (α_ (mkPathObjC X) (mkPathObjC Y) (mkPathObjC Z)).hom =
      (α_ (pathToQPathNorm.obj (mkPathObjC X)) (pathToQPathNorm.obj (mkPathObjC Y))
        (pathToQPathNorm.obj (mkPathObjC Z))).hom := by
    cases hX : mkPathObjC X with | mk Xr =>
    cases hY : mkPathObjC Y with | mk Yr =>
    cases hZ : mkPathObjC Z with | mk Zr =>
    change pathToQPathNorm.map (α_ (toPath.obj Xr) (toPath.obj Yr) (toPath.obj Zr)).hom = _
    rw [CategoryTheory.Quotient.associator_hom_obj Xr Yr Zr]
    have h1 : pathRawToQPathRaw.map (α_ Xr Yr Zr).hom =
        (α_ (pathRawToQPathRaw.obj Xr) (pathRawToQPathRaw.obj Yr)
          (pathRawToQPathRaw.obj Zr)).hom :=
      TauCeti.TensorSignature.FreeMonoidal.lift_map_associator_hom (S := pathSig)
        (D := QPathRaw) (fun _ ↦ qpathRawMode) pathRawToQPathRawCoupon Xr Yr Zr
    exact (congrArg (fun k ↦ toQPathNorm.map (qpathRawToLin.map k)) h1).trans
      (CategoryTheory.Quotient.associator_hom_obj (r := qpathNormIdeal.rel) _ _ _).symm
  rw [hmap]; exact eqToHom_assoc_hom (mkQNormObjC_eq X) (mkQNormObjC_eq Y) (mkQNormObjC_eq Z)

private lemma pNormMap_iso_inv {X Y : ObjTree} (e : mkPathObjC X ≅ mkPathObjC Y)
    (e' : mkQNormObjC X ≅ mkQNormObjC Y) (h : pNormMap e.hom = e'.hom) :
    pNormMap (X := Y) (Y := X) e.inv = e'.inv := by
  have h1 : e'.hom ≫ pNormMap (X := Y) (Y := X) e.inv = 𝟙 _ := by
    rw [← h, ← pNormMap_comp, e.hom_inv_id, pNormMap_id]
  simpa only [Iso.inv_hom_id_assoc, Category.comp_id] using congrArg (e'.inv ≫ ·) h1

private lemma pNormMap_associator_inv (X Y Z : ObjTree) :
    pNormMap (X := .tensor X (.tensor Y Z)) (Y := .tensor (.tensor X Y) Z)
        (α_ (mkPathObjC X) (mkPathObjC Y) (mkPathObjC Z)).inv =
      (α_ (mkQNormObjC X) (mkQNormObjC Y) (mkQNormObjC Z)).inv :=
  pNormMap_iso_inv (X := .tensor (.tensor X Y) Z) (Y := .tensor X (.tensor Y Z))
    (α_ _ _ _) (α_ _ _ _) (pNormMap_associator_hom X Y Z)

private lemma pNormMap_leftUnitor_hom (X : ObjTree) :
    pNormMap (X := .tensor .unit X) (Y := X) (λ_ (mkPathObjC X)).hom =
      (λ_ (mkQNormObjC X)).hom := by
  unfold pNormMap
  have hmap : pathToQPathNorm.map (λ_ (mkPathObjC X)).hom =
      (λ_ (pathToQPathNorm.obj (mkPathObjC X))).hom := by
    cases hX : mkPathObjC X with | mk Xr =>
    change pathToQPathNorm.map (λ_ (toPath.obj Xr)).hom = _
    rw [CategoryTheory.Quotient.leftUnitor_hom_obj Xr]
    change toQPathNorm.map (qpathRawToLin.map (pathRawToQPathRaw.map (λ_ Xr).hom)) = _
    have h1 : pathRawToQPathRaw.map (λ_ Xr).hom = (λ_ (pathRawToQPathRaw.obj Xr)).hom :=
      TauCeti.TensorSignature.FreeMonoidal.lift_map_leftUnitor_hom (S := pathSig)
        (D := QPathRaw) (fun _ ↦ qpathRawMode) pathRawToQPathRawCoupon Xr
    exact (congrArg (fun k ↦ toQPathNorm.map (qpathRawToLin.map k)) h1).trans
      (CategoryTheory.Quotient.leftUnitor_hom_obj (r := qpathNormIdeal.rel) _).symm
  rw [hmap]; exact eqToHom_leftUnitor_hom (mkQNormObjC_eq X)

private lemma pNormMap_leftUnitor_inv (X : ObjTree) :
    pNormMap (X := X) (Y := .tensor .unit X) (λ_ (mkPathObjC X)).inv =
      (λ_ (mkQNormObjC X)).inv :=
  pNormMap_iso_inv (X := .tensor .unit X) (Y := X) (λ_ _) (λ_ _) (pNormMap_leftUnitor_hom X)

private lemma pNormMap_rightUnitor_hom (X : ObjTree) :
    pNormMap (X := .tensor X .unit) (Y := X) (ρ_ (mkPathObjC X)).hom =
      (ρ_ (mkQNormObjC X)).hom := by
  unfold pNormMap
  have hmap : pathToQPathNorm.map (ρ_ (mkPathObjC X)).hom =
      (ρ_ (pathToQPathNorm.obj (mkPathObjC X))).hom := by
    cases hX : mkPathObjC X with | mk Xr =>
    change pathToQPathNorm.map (ρ_ (toPath.obj Xr)).hom = _
    rw [CategoryTheory.Quotient.rightUnitor_hom_obj Xr]
    change toQPathNorm.map (qpathRawToLin.map (pathRawToQPathRaw.map (ρ_ Xr).hom)) = _
    have h1 : pathRawToQPathRaw.map (ρ_ Xr).hom = (ρ_ (pathRawToQPathRaw.obj Xr)).hom :=
      TauCeti.TensorSignature.FreeMonoidal.lift_map_rightUnitor_hom (S := pathSig)
        (D := QPathRaw) (fun _ ↦ qpathRawMode) pathRawToQPathRawCoupon Xr
    exact (congrArg (fun k ↦ toQPathNorm.map (qpathRawToLin.map k)) h1).trans
      (CategoryTheory.Quotient.rightUnitor_hom_obj (r := qpathNormIdeal.rel) _).symm
  rw [hmap]; exact eqToHom_rightUnitor_hom (mkQNormObjC_eq X)

private lemma pNormMap_rightUnitor_inv (X : ObjTree) :
    pNormMap (X := X) (Y := .tensor X .unit) (ρ_ (mkPathObjC X)).inv =
      (ρ_ (mkQNormObjC X)).inv :=
  pNormMap_iso_inv (X := .tensor X .unit) (Y := X) (ρ_ _) (ρ_ _) (pNormMap_rightUnitor_hom X)

private lemma eqToHom_id_conj {C : Type*} [Category C] {A B : C} (f : A ⟶ B) :
    eqToHom (rfl : A = A) ≫ f ≫ eqToHom (rfl : B = B) = f := by simp

private lemma pNormMap_sigma :
    pNormMap (X := .tensor (.of PUnit.unit) (.of PUnit.unit))
        (Y := .tensor (.of PUnit.unit) (.of PUnit.unit)) pathSigma =
      toQPathNorm.map qLinSigma :=
  (eqToHom_id_conj (pathToQPathNorm.map pathSigma)).trans <| by
    rw [show pathToQPathNorm.map pathSigma =
      toQPathNorm.map (qpathRawToLin.map (pathRawToQPathRaw.map rawSigma)) from rfl,
      pathRawToQPathRaw_sigma]; rfl

private lemma pNormMap_mu :
    pNormMap (X := .tensor (.of PUnit.unit) (.of PUnit.unit)) (Y := .of PUnit.unit) pathMu =
      toQPathNorm.map qLinMu :=
  (eqToHom_id_conj (pathToQPathNorm.map pathMu)).trans <| by
    rw [show pathToQPathNorm.map pathMu =
      toQPathNorm.map (qpathRawToLin.map (pathRawToQPathRaw.map rawMu)) from rfl,
      pathRawToQPathRaw_mu]; rfl

private lemma pNormMap_delta :
    pNormMap (X := .of PUnit.unit) (Y := .tensor (.of PUnit.unit) (.of PUnit.unit)) pathDelta =
      toQPathNorm.map qLinDelta :=
  (eqToHom_id_conj (pathToQPathNorm.map pathDelta)).trans <| by
    rw [show pathToQPathNorm.map pathDelta =
      toQPathNorm.map (qpathRawToLin.map (pathRawToQPathRaw.map rawDelta)) from rfl,
      pathRawToQPathRaw_delta]; rfl

private lemma pNormMap_epsilon :
    pNormMap (X := .of PUnit.unit) (Y := .unit) pathEpsilon = toQPathNorm.map qLinEpsilon :=
  (eqToHom_id_conj (pathToQPathNorm.map pathEpsilon)).trans <| by
    change toQPathNorm.map (qpathRawToLin.map (pathRawToQPathRaw.map rawEpsilon)) = _
    rw [pathRawToQPathRaw_epsilon]; rfl

private lemma pNormMap_eta :
    pNormMap (X := .unit) (Y := .of PUnit.unit) pathEta = toQPathNorm.map qLinEta :=
  (eqToHom_id_conj (pathToQPathNorm.map pathEta)).trans <| by
    change toQPathNorm.map (qpathRawToLin.map (pathRawToQPathRaw.map rawEta)) = _
    rw [pathRawToQPathRaw_eta]; rfl

private lemma pNormMap_scalar (r : ℂ) :
    pNormMap (X := .of PUnit.unit) (Y := .of PUnit.unit) (pathScalar r) =
      toQPathNorm.map (qLinScalar r) :=
  (eqToHom_id_conj (pathToQPathNorm.map (pathScalar r))).trans <| by
    change toQPathNorm.map (qpathRawToLin.map (pathRawToQPathRaw.map (rawScalar r))) = _
    rw [pathRawToQPathRaw_scalar]; rfl

private noncomputable def pNormBraiding (A B : ObjTree) :
    mkQNormObjC A ⊗ mkQNormObjC B ⟶ mkQNormObjC B ⊗ mkQNormObjC A :=
  pNormMap (X := .tensor A B) (Y := .tensor B A) (β_ (mkPathObjC A) (mkPathObjC B)).hom

private lemma pNormBraiding_unit_left (B : ObjTree) :
    pNormBraiding .unit B = (λ_ (mkQNormObjC B)).hom ≫ (ρ_ (mkQNormObjC B)).inv := by
  unfold pNormBraiding
  change pNormMap (X := .tensor .unit B) (Y := .tensor B .unit)
      (β_ (𝟙_ Path) (mkPathObjC B)).hom = _
  rw [CategoryTheory.braiding_tensorUnit_left, pNormMap_comp (Y := B),
    pNormMap_leftUnitor_hom, pNormMap_rightUnitor_inv]

private lemma pNormBraiding_unit_right (A : ObjTree) :
    pNormBraiding A .unit = (ρ_ (mkQNormObjC A)).hom ≫ (λ_ (mkQNormObjC A)).inv := by
  unfold pNormBraiding
  change pNormMap (X := .tensor A .unit) (Y := .tensor .unit A)
      (β_ (mkPathObjC A) (𝟙_ Path)).hom = _
  rw [CategoryTheory.braiding_tensorUnit_right, pNormMap_comp (Y := A),
    pNormMap_rightUnitor_hom, pNormMap_leftUnitor_inv]

private lemma pNormMap_whiskerLeft_braiding (A B C : ObjTree) :
    pNormMap (X := .tensor A (.tensor B C)) (Y := .tensor A (.tensor C B))
        (mkPathObjC A ◁ (β_ (mkPathObjC B) (mkPathObjC C)).hom) =
      mkQNormObjC A ◁ pNormBraiding B C :=
  pNormMap_whiskerLeft A (Y₁ := .tensor B C) (Y₂ := .tensor C B) _

private lemma pNormMap_whiskerRight_braiding (A B C : ObjTree) :
    pNormMap (X := .tensor (.tensor A B) C) (Y := .tensor (.tensor B A) C)
        ((β_ (mkPathObjC A) (mkPathObjC B)).hom ▷ mkPathObjC C) =
      pNormBraiding A B ▷ mkQNormObjC C :=
  pNormMap_whiskerRight (X₁ := .tensor A B) (X₂ := .tensor B A) _ C

private lemma pNormBraiding_tensor_left (A B C : ObjTree) :
    pNormBraiding (.tensor A B) C =
      (α_ (mkQNormObjC A) (mkQNormObjC B) (mkQNormObjC C)).hom ≫
        (mkQNormObjC A ◁ pNormBraiding B C) ≫
        (α_ (mkQNormObjC A) (mkQNormObjC C) (mkQNormObjC B)).inv ≫
        (pNormBraiding A C ▷ mkQNormObjC B) ≫
        (α_ (mkQNormObjC C) (mkQNormObjC A) (mkQNormObjC B)).hom := by
  unfold pNormBraiding
  change pNormMap (X := .tensor (.tensor A B) C) (Y := .tensor C (.tensor A B))
      (β_ (mkPathObjC A ⊗ mkPathObjC B) (mkPathObjC C)).hom = _
  rw [BraidedCategory.braiding_tensor_left_hom,
    pNormMap_comp (Y := .tensor A (.tensor B C)),
    pNormMap_comp (Y := .tensor A (.tensor C B)),
    pNormMap_comp (Y := .tensor (.tensor A C) B),
    pNormMap_comp (Y := .tensor (.tensor C A) B),
    pNormMap_associator_hom, pNormMap_whiskerLeft_braiding, pNormMap_associator_inv,
    pNormMap_whiskerRight_braiding, pNormMap_associator_hom]
  rfl

private lemma pNormBraiding_tensor_right (A B C : ObjTree) :
    pNormBraiding A (.tensor B C) =
      (α_ (mkQNormObjC A) (mkQNormObjC B) (mkQNormObjC C)).inv ≫
        (pNormBraiding A B ▷ mkQNormObjC C) ≫
        (α_ (mkQNormObjC B) (mkQNormObjC A) (mkQNormObjC C)).hom ≫
        (mkQNormObjC B ◁ pNormBraiding A C) ≫
        (α_ (mkQNormObjC B) (mkQNormObjC C) (mkQNormObjC A)).inv := by
  unfold pNormBraiding
  change pNormMap (X := .tensor A (.tensor B C)) (Y := .tensor (.tensor B C) A)
      (β_ (mkPathObjC A) (mkPathObjC B ⊗ mkPathObjC C)).hom = _
  rw [BraidedCategory.braiding_tensor_right_hom,
    pNormMap_comp (Y := .tensor (.tensor A B) C),
    pNormMap_comp (Y := .tensor (.tensor B A) C),
    pNormMap_comp (Y := .tensor B (.tensor A C)),
    pNormMap_comp (Y := .tensor B (.tensor C A)),
    pNormMap_associator_inv, pNormMap_whiskerRight_braiding, pNormMap_associator_hom,
    pNormMap_whiskerLeft_braiding, pNormMap_associator_inv]
  rfl

private noncomputable def qNormKetTree : (p : ℕ) → (𝟙_ QPathNorm ⟶ mkQNormObjC (pathTree p))
  | 0 => 𝟙 (𝟙_ QPathNorm)
  | p + 1 => (λ_ (𝟙_ QPathNorm)).inv ≫ (qNormKetTree p ⊗ₘ qNormKet 1)

private noncomputable def qNormBraTree : (q : ℕ) → (mkQNormObjC (pathTree q) ⟶ 𝟙_ QPathNorm)
  | 0 => 𝟙 (𝟙_ QPathNorm)
  | q + 1 => (qNormBraTree q ⊗ₘ qNormBra 1) ≫ (λ_ (𝟙_ QPathNorm)).hom

private lemma qNormKetTree_eq (p : ℕ) :
    qNormKetTree p ≫ eqToHom (mkQNormObjC_pathTree p) = qNormKetN p := by
  induction p with
  | zero => simp [qNormKetTree, qNormKetN]
  | succ p ih =>
    dsimp only [qNormKetTree, qNormKetN]
    have hsplit : eqToHom (mkQNormObjC_pathTree (p + 1)) =
        eqToHom (mkQNormObjC_pathTree p) ⊗ₘ 𝟙 qpathNormMode := by
      simpa only [eqToHom_refl] using eqToHom_tensor (mkQNormObjC_pathTree p) rfl
    rw [Category.assoc, hsplit, tensorHom_comp_tensorHom, ih, Category.comp_id]

private lemma qNormBraTree_eq (q : ℕ) :
    eqToHom (mkQNormObjC_pathTree q).symm ≫ qNormBraTree q = qNormBraN q := by
  induction q with
  | zero => simp [qNormBraTree, qNormBraN]
  | succ q ih =>
    dsimp only [qNormBraTree, qNormBraN]
    have hsplit : eqToHom (mkQNormObjC_pathTree (q + 1)).symm =
        eqToHom (mkQNormObjC_pathTree q).symm ⊗ₘ 𝟙 qpathNormMode := by
      simpa only [eqToHom_refl] using eqToHom_tensor (mkQNormObjC_pathTree q).symm rfl
    rw [hsplit, tensorHom_comp_tensorHom_assoc, ih, Category.id_comp]

private def pathTreeAddIso (m : ℕ) :
    (n : ℕ) → (mkPathObjC (.tensor (pathTree m) (pathTree n)) ≅ mkPathObjC (pathTree (m + n)))
  | 0 => ρ_ (mkPathObjC (pathTree m))
  | n + 1 => (α_ (mkPathObjC (pathTree m)) (mkPathObjC (pathTree n)) pathMode).symm ≪≫
      whiskerRightIso (pathTreeAddIso m n) pathMode

private noncomputable def pNormAddHom (m n : ℕ) :
    mkQNormObjC (pathTree m) ⊗ mkQNormObjC (pathTree n) ⟶ mkQNormObjC (pathTree (m + n)) :=
  pNormMap (X := .tensor (pathTree m) (pathTree n)) (Y := pathTree (m + n)) (pathTreeAddIso m n).hom

private noncomputable def pNormAddInv (m n : ℕ) :
    mkQNormObjC (pathTree (m + n)) ⟶ mkQNormObjC (pathTree m) ⊗ mkQNormObjC (pathTree n) :=
  pNormMap (X := pathTree (m + n)) (Y := .tensor (pathTree m) (pathTree n)) (pathTreeAddIso m n).inv

private lemma pNormAddHom_inv (m n : ℕ) : pNormAddHom m n ≫ pNormAddInv m n = 𝟙 _ := by
  unfold pNormAddHom pNormAddInv; rw [← pNormMap_comp, Iso.hom_inv_id, pNormMap_id]

private lemma qNorm_braiding_nat_ket1 (X : ObjTree) :
    (𝟙 (mkQNormObjC X) ⊗ₘ qNormKet 1) ≫ pNormBraiding X (.of PUnit.unit) =
      (ρ_ (mkQNormObjC X)).hom ≫ (λ_ (mkQNormObjC X)).inv ≫
        (qNormKet 1 ⊗ₘ 𝟙 (mkQNormObjC X)) := by
  induction X with
  | unit =>
    rw [pNormBraiding_unit_left]
    change (𝟙 (𝟙_ QPathNorm) ⊗ₘ qNormKet 1) ≫ (λ_ qpathNormMode).hom ≫ (ρ_ qpathNormMode).inv =
      (ρ_ (𝟙_ QPathNorm)).hom ≫ (λ_ (𝟙_ QPathNorm)).inv ≫ (qNormKet 1 ⊗ₘ 𝟙 (𝟙_ QPathNorm))
    rw [id_tensorHom, leftUnitor_naturality_assoc, tensorHom_id, rightUnitor_inv_naturality]
    have hcoh : (λ_ (𝟙_ QPathNorm)).hom ≫ (ρ_ (𝟙_ QPathNorm)).inv =
        (ρ_ (𝟙_ QPathNorm)).hom ≫ (λ_ (𝟙_ QPathNorm)).inv := by monoidal_coherence
    rw [← Category.assoc, ← Category.assoc, hcoh, Category.assoc]
  | of u =>
    cases u
    unfold pNormBraiding
    change (𝟙 qpathNormMode ⊗ₘ qNormKet 1) ≫
        pNormMap (X := .tensor (.of PUnit.unit) (.of PUnit.unit))
          (Y := .tensor (.of PUnit.unit) (.of PUnit.unit)) (β_ pathMode pathMode).hom = _
    rw [pathBraiding_mode_mode, pNormMap_sigma]
    exact qNorm_sigma_nat_ket 1
  | tensor A B ihA ihB =>
    set QA := mkQNormObjC A; set QB := mkQNormObjC B
    change (𝟙 (QA ⊗ QB) ⊗ₘ qNormKet 1) ≫ pNormBraiding (.tensor A B) (.of PUnit.unit) =
      (ρ_ (QA ⊗ QB)).hom ≫ (λ_ (QA ⊗ QB)).inv ≫ (qNormKet 1 ⊗ₘ 𝟙 (QA ⊗ QB))
    rw [pNormBraiding_tensor_left]
    have h1 : (𝟙 (QA ⊗ QB) ⊗ₘ qNormKet 1) ≫ (α_ QA QB qpathNormMode).hom =
        (α_ QA QB (𝟙_ QPathNorm)).hom ≫ (QA ◁ (𝟙 QB ⊗ₘ qNormKet 1)) := by
      rw [← id_tensorHom_id, associator_naturality, id_tensorHom]
    have h2 : (QA ◁ (𝟙 QB ⊗ₘ qNormKet 1)) ≫ (QA ◁ pNormBraiding B (.of PUnit.unit)) =
        (QA ◁ ((ρ_ QB).hom ≫ (λ_ QB).inv)) ≫ (QA ◁ (qNormKet 1 ⊗ₘ 𝟙 QB)) := by
      rw [← whiskerLeft_comp, ihB, ← Category.assoc (ρ_ QB).hom, whiskerLeft_comp]
    have h3 : (QA ◁ (qNormKet 1 ⊗ₘ 𝟙 QB)) ≫ (α_ QA qpathNormMode QB).inv =
        (α_ QA (𝟙_ QPathNorm) QB).inv ≫ ((𝟙 QA ⊗ₘ qNormKet 1) ▷ QB) := by
      rw [← id_tensorHom, associator_inv_naturality, tensorHom_id]
    have h4 : ((𝟙 QA ⊗ₘ qNormKet 1) ▷ QB) ≫ (pNormBraiding A (.of PUnit.unit) ▷ QB) =
        (((ρ_ QA).hom ≫ (λ_ QA).inv) ▷ QB) ≫ ((qNormKet 1 ⊗ₘ 𝟙 QA) ▷ QB) := by
      rw [← comp_whiskerRight, ihA, ← Category.assoc (ρ_ QA).hom, comp_whiskerRight]
    have h5 : ((qNormKet 1 ⊗ₘ 𝟙 QA) ▷ QB) ≫ (α_ qpathNormMode QA QB).hom =
        (α_ (𝟙_ QPathNorm) QA QB).hom ≫ (qNormKet 1 ⊗ₘ 𝟙 (QA ⊗ QB)) := by
      rw [← tensorHom_id, associator_naturality, id_tensorHom_id]
    rw [← Category.assoc _ (α_ QA QB qpathNormMode).hom, h1, Category.assoc,
      ← Category.assoc (QA ◁ _) (QA ◁ _), h2, Category.assoc,
      ← Category.assoc (QA ◁ _) (α_ QA qpathNormMode QB).inv, h3, Category.assoc,
      ← Category.assoc (_ ▷ QB) (_ ▷ QB), h4, Category.assoc, h5]
    simp only [← Category.assoc]
    congr 1
    monoidal_coherence

private lemma qNorm_braiding_nat_ketTree (X : ObjTree) (p : ℕ) :
    (𝟙 (mkQNormObjC X) ⊗ₘ qNormKetTree p) ≫ pNormBraiding X (pathTree p) =
      (ρ_ (mkQNormObjC X)).hom ≫ (λ_ (mkQNormObjC X)).inv ≫
        (qNormKetTree p ⊗ₘ 𝟙 (mkQNormObjC X)) := by
  set QX := mkQNormObjC X
  induction p with
  | zero =>
    dsimp only [qNormKetTree, pathTree]
    rw [pNormBraiding_unit_right, id_tensorHom_id, id_tensorHom_id, Category.id_comp,
      Category.comp_id]
  | succ p ih =>
    dsimp only [qNormKetTree]
    set QP := mkQNormObjC (pathTree p)
    rw [pNormBraiding_tensor_right]
    have hmid : (𝟙 QX ⊗ₘ (qNormKetTree p ⊗ₘ qNormKet 1)) ≫ (α_ QX QP qpathNormMode).inv ≫
          (pNormBraiding X (pathTree p) ▷ qpathNormMode) ≫
          (α_ QP QX qpathNormMode).hom ≫ (QP ◁ pNormBraiding X (.of PUnit.unit)) ≫
          (α_ QP qpathNormMode QX).inv =
        (α_ QX (𝟙_ QPathNorm) (𝟙_ QPathNorm)).inv ≫
          (((ρ_ QX).hom ≫ (λ_ QX).inv) ▷ 𝟙_ QPathNorm) ≫
          (α_ (𝟙_ QPathNorm) QX (𝟙_ QPathNorm)).hom ≫
          (𝟙_ QPathNorm ◁ ((ρ_ QX).hom ≫ (λ_ QX).inv)) ≫
          (α_ (𝟙_ QPathNorm) (𝟙_ QPathNorm) QX).inv ≫
          ((qNormKetTree p ⊗ₘ qNormKet 1) ⊗ₘ 𝟙 QX) := by
      have s1 := associator_inv_naturality (𝟙 QX) (qNormKetTree p) (qNormKet 1)
      have s2 : ((𝟙 QX ⊗ₘ qNormKetTree p) ⊗ₘ qNormKet 1) ≫
            (pNormBraiding X (pathTree p) ▷ qpathNormMode) =
          (((ρ_ QX).hom ≫ (λ_ QX).inv) ▷ 𝟙_ QPathNorm) ≫
            ((qNormKetTree p ⊗ₘ 𝟙 QX) ⊗ₘ qNormKet 1) := by
        rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id, ih,
          ← Category.assoc (ρ_ QX).hom, ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
      have s3 := associator_naturality (qNormKetTree p) (𝟙 QX) (qNormKet 1)
      have s4 : (qNormKetTree p ⊗ₘ (𝟙 QX ⊗ₘ qNormKet 1)) ≫ (QP ◁ pNormBraiding X (.of PUnit.unit)) =
          (𝟙_ QPathNorm ◁ ((ρ_ QX).hom ≫ (λ_ QX).inv)) ≫
            (qNormKetTree p ⊗ₘ (qNormKet 1 ⊗ₘ 𝟙 QX)) := by
        rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id,
          qNorm_braiding_nat_ket1 X, ← Category.assoc (ρ_ QX).hom, ← id_tensorHom,
          tensorHom_comp_tensorHom, Category.id_comp]
      have s5 := associator_inv_naturality (qNormKetTree p) (qNormKet 1) (𝟙 QX)
      rw [← Category.assoc _ (α_ QX QP qpathNormMode).inv, s1, Category.assoc,
        ← Category.assoc _ (_ ▷ qpathNormMode), s2, Category.assoc,
        ← Category.assoc _ (α_ QP QX qpathNormMode).hom, s3, Category.assoc,
        ← Category.assoc _ (QP ◁ _), s4, Category.assoc, s5]
    rw [id_tensorHom, whiskerLeft_comp_assoc, ← id_tensorHom (f := qNormKetTree p ⊗ₘ qNormKet 1),
      hmid]
    have hlast : (((λ_ (𝟙_ QPathNorm)).inv ≫ (qNormKetTree p ⊗ₘ qNormKet 1)) ⊗ₘ 𝟙 QX) =
        ((λ_ (𝟙_ QPathNorm)).inv ▷ QX) ≫ ((qNormKetTree p ⊗ₘ qNormKet 1) ⊗ₘ 𝟙 QX) := by
      rw [tensorHom_id, comp_whiskerRight, tensorHom_id]
    rw [hlast]
    simp only [← Category.assoc]
    congr 1
    simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    monoidal_coherence

private lemma qNorm_braiding_nat_bra1 (X : ObjTree) :
    pNormBraiding X (.of PUnit.unit) ≫ (qNormBra 1 ⊗ₘ 𝟙 (mkQNormObjC X)) =
      (𝟙 (mkQNormObjC X) ⊗ₘ qNormBra 1) ≫
        (ρ_ (mkQNormObjC X)).hom ≫ (λ_ (mkQNormObjC X)).inv := by
  induction X with
  | unit =>
    rw [pNormBraiding_unit_left]
    change ((λ_ qpathNormMode).hom ≫ (ρ_ qpathNormMode).inv) ≫ (qNormBra 1 ⊗ₘ 𝟙 (𝟙_ QPathNorm)) =
      (𝟙 (𝟙_ QPathNorm) ⊗ₘ qNormBra 1) ≫ (ρ_ (𝟙_ QPathNorm)).hom ≫ (λ_ (𝟙_ QPathNorm)).inv
    rw [tensorHom_id, id_tensorHom, Category.assoc, ← rightUnitor_inv_naturality,
      ← Category.assoc (λ_ qpathNormMode).hom, ← leftUnitor_naturality, Category.assoc]
    congr 1
    monoidal_coherence
  | of u =>
    cases u
    unfold pNormBraiding
    change pNormMap (X := .tensor (.of PUnit.unit) (.of PUnit.unit))
        (Y := .tensor (.of PUnit.unit) (.of PUnit.unit))
        (β_ pathMode pathMode).hom ≫ (qNormBra 1 ⊗ₘ 𝟙 qpathNormMode) = _
    rw [pathBraiding_mode_mode, pNormMap_sigma]
    exact qNorm_sigma_nat_bra 1
  | tensor A B ihA ihB =>
    set QA := mkQNormObjC A; set QB := mkQNormObjC B
    change pNormBraiding (.tensor A B) (.of PUnit.unit) ≫ (qNormBra 1 ⊗ₘ 𝟙 (QA ⊗ QB)) =
      (𝟙 (QA ⊗ QB) ⊗ₘ qNormBra 1) ≫ (ρ_ (QA ⊗ QB)).hom ≫ (λ_ (QA ⊗ QB)).inv
    rw [pNormBraiding_tensor_left]
    simp only [Category.assoc]
    have h5 : (α_ qpathNormMode QA QB).hom ≫ (qNormBra 1 ⊗ₘ 𝟙 (QA ⊗ QB)) =
        ((qNormBra 1 ⊗ₘ 𝟙 QA) ▷ QB) ≫ (α_ (𝟙_ QPathNorm) QA QB).hom := by
      rw [← tensorHom_id, ← id_tensorHom_id, associator_naturality]
    have h4 : (pNormBraiding A (.of PUnit.unit) ▷ QB) ≫ ((qNormBra 1 ⊗ₘ 𝟙 QA) ▷ QB) =
        ((𝟙 QA ⊗ₘ qNormBra 1) ▷ QB) ≫ (((ρ_ QA).hom ≫ (λ_ QA).inv) ▷ QB) := by
      rw [← comp_whiskerRight, ihA, comp_whiskerRight]
    have h3 : (α_ QA qpathNormMode QB).inv ≫ ((𝟙 QA ⊗ₘ qNormBra 1) ▷ QB) =
        (QA ◁ (qNormBra 1 ⊗ₘ 𝟙 QB)) ≫ (α_ QA (𝟙_ QPathNorm) QB).inv := by
      rw [← id_tensorHom, ← tensorHom_id, associator_inv_naturality]
    have h2 : (QA ◁ pNormBraiding B (.of PUnit.unit)) ≫ (QA ◁ (qNormBra 1 ⊗ₘ 𝟙 QB)) =
        (QA ◁ (𝟙 QB ⊗ₘ qNormBra 1)) ≫ (QA ◁ ((ρ_ QB).hom ≫ (λ_ QB).inv)) := by
      rw [← whiskerLeft_comp, ihB, whiskerLeft_comp]
    have h1 : (α_ QA QB qpathNormMode).hom ≫ (QA ◁ (𝟙 QB ⊗ₘ qNormBra 1)) =
        (𝟙 (QA ⊗ QB) ⊗ₘ qNormBra 1) ≫ (α_ QA QB (𝟙_ QPathNorm)).hom := by
      rw [← id_tensorHom, ← id_tensorHom_id, associator_naturality]
    rw [h5, ← Category.assoc (_ ▷ QB) (_ ▷ QB), h4, Category.assoc,
      ← Category.assoc (α_ QA qpathNormMode QB).inv, h3, Category.assoc,
      ← Category.assoc (QA ◁ _) (QA ◁ _), h2, Category.assoc,
      ← Category.assoc (α_ QA QB qpathNormMode).hom, h1, Category.assoc]
    congr 1
    simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    monoidal_coherence

private lemma qNorm_braiding_nat_braTree (X : ObjTree) (q : ℕ) :
    pNormBraiding X (pathTree q) ≫ (qNormBraTree q ⊗ₘ 𝟙 (mkQNormObjC X)) =
      (𝟙 (mkQNormObjC X) ⊗ₘ qNormBraTree q) ≫
        (ρ_ (mkQNormObjC X)).hom ≫ (λ_ (mkQNormObjC X)).inv := by
  set QX := mkQNormObjC X
  induction q with
  | zero =>
    dsimp only [qNormBraTree, pathTree]
    rw [pNormBraiding_unit_right, id_tensorHom_id, id_tensorHom_id, Category.id_comp,
      Category.comp_id]
  | succ q ih =>
    dsimp only [qNormBraTree]
    set QQ := mkQNormObjC (pathTree q)
    rw [pNormBraiding_tensor_right]
    have hsplit : ((qNormBraTree q ⊗ₘ qNormBra 1) ≫ (λ_ (𝟙_ QPathNorm)).hom) ⊗ₘ 𝟙 QX =
        ((qNormBraTree q ⊗ₘ qNormBra 1) ⊗ₘ 𝟙 QX) ≫ ((λ_ (𝟙_ QPathNorm)).hom ▷ QX) := by
      rw [tensorHom_id, comp_whiskerRight, ← tensorHom_id]
    have hmid : (α_ QX QQ qpathNormMode).inv ≫ (pNormBraiding X (pathTree q) ▷ qpathNormMode) ≫
          (α_ QQ QX qpathNormMode).hom ≫ (QQ ◁ pNormBraiding X (.of PUnit.unit)) ≫
          (α_ QQ qpathNormMode QX).inv ≫ ((qNormBraTree q ⊗ₘ qNormBra 1) ⊗ₘ 𝟙 QX) =
        (𝟙 QX ⊗ₘ (qNormBraTree q ⊗ₘ qNormBra 1)) ≫
          (α_ QX (𝟙_ QPathNorm) (𝟙_ QPathNorm)).inv ≫
          (((ρ_ QX).hom ≫ (λ_ QX).inv) ▷ 𝟙_ QPathNorm) ≫
          (α_ (𝟙_ QPathNorm) QX (𝟙_ QPathNorm)).hom ≫
          (𝟙_ QPathNorm ◁ ((ρ_ QX).hom ≫ (λ_ QX).inv)) ≫
          (α_ (𝟙_ QPathNorm) (𝟙_ QPathNorm) QX).inv := by
      have s5 : (α_ QQ qpathNormMode QX).inv ≫ ((qNormBraTree q ⊗ₘ qNormBra 1) ⊗ₘ 𝟙 QX) =
          (qNormBraTree q ⊗ₘ (qNormBra 1 ⊗ₘ 𝟙 QX)) ≫
            (α_ (𝟙_ QPathNorm) (𝟙_ QPathNorm) QX).inv :=
        (associator_inv_naturality (qNormBraTree q) (qNormBra 1) (𝟙 QX)).symm
      have s4 : (QQ ◁ pNormBraiding X (.of PUnit.unit)) ≫ (qNormBraTree q ⊗ₘ (qNormBra 1 ⊗ₘ 𝟙 QX)) =
          (qNormBraTree q ⊗ₘ (𝟙 QX ⊗ₘ qNormBra 1)) ≫
            (𝟙_ QPathNorm ◁ ((ρ_ QX).hom ≫ (λ_ QX).inv)) := by
        rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp,
          qNorm_braiding_nat_bra1 X, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
      have s3 : (α_ QQ QX qpathNormMode).hom ≫ (qNormBraTree q ⊗ₘ (𝟙 QX ⊗ₘ qNormBra 1)) =
          ((qNormBraTree q ⊗ₘ 𝟙 QX) ⊗ₘ qNormBra 1) ≫
            (α_ (𝟙_ QPathNorm) QX (𝟙_ QPathNorm)).hom :=
        (associator_naturality (qNormBraTree q) (𝟙 QX) (qNormBra 1)).symm
      have s2 : (pNormBraiding X (pathTree q) ▷ qpathNormMode) ≫
            ((qNormBraTree q ⊗ₘ 𝟙 QX) ⊗ₘ qNormBra 1) =
          ((𝟙 QX ⊗ₘ qNormBraTree q) ⊗ₘ qNormBra 1) ≫
            (((ρ_ QX).hom ≫ (λ_ QX).inv) ▷ 𝟙_ QPathNorm) := by
        rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, ih,
          ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
      have s1 : (α_ QX QQ qpathNormMode).inv ≫ ((𝟙 QX ⊗ₘ qNormBraTree q) ⊗ₘ qNormBra 1) =
          (𝟙 QX ⊗ₘ (qNormBraTree q ⊗ₘ qNormBra 1)) ≫
            (α_ QX (𝟙_ QPathNorm) (𝟙_ QPathNorm)).inv :=
        (associator_inv_naturality (𝟙 QX) (qNormBraTree q) (qNormBra 1)).symm
      rw [s5, ← Category.assoc (QQ ◁ _), s4, Category.assoc,
        ← Category.assoc (α_ QQ QX qpathNormMode).hom, s3, Category.assoc,
        ← Category.assoc (_ ▷ qpathNormMode), s2, Category.assoc,
        ← Category.assoc (α_ QX QQ qpathNormMode).inv, s1, Category.assoc]
    rw [hsplit]
    have hmid' := congrArg (· ≫ ((λ_ (𝟙_ QPathNorm)).hom ▷ QX)) hmid
    simp only [Category.assoc] at hmid' ⊢
    rw [hmid', id_tensorHom, id_tensorHom]
    change QX ◁ (qNormBraTree q ⊗ₘ qNormBra 1) ≫ _ =
      QX ◁ ((qNormBraTree q ⊗ₘ qNormBra 1) ≫ (λ_ (𝟙_ QPathNorm)).hom) ≫ (ρ_ QX).hom ≫ (λ_ QX).inv
    rw [whiskerLeft_comp_assoc QX (qNormBraTree q ⊗ₘ qNormBra 1)]
    refine congrArg (QX ◁ (qNormBraTree q ⊗ₘ qNormBra 1) ≫ ·) ?_
    simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    monoidal_coherence

private lemma qNorm_braiding_nat_braTree_rev (X : ObjTree) (q : ℕ) :
    pNormBraiding (pathTree q) X ≫ (𝟙 (mkQNormObjC X) ⊗ₘ qNormBraTree q) =
      (qNormBraTree q ⊗ₘ 𝟙 (mkQNormObjC X)) ≫
        (λ_ (mkQNormObjC X)).hom ≫ (ρ_ (mkQNormObjC X)).inv := by
  have h := qNorm_braiding_nat_braTree X q
  have hsymm : pNormBraiding (pathTree q) X ≫ pNormBraiding X (pathTree q) = 𝟙 _ := by
    unfold pNormBraiding
    rw [← pNormMap_comp, SymmetricCategory.symmetry, pNormMap_id]
  have h' := congrArg (fun f ↦
    pNormBraiding (pathTree q) X ≫ f ≫
      (λ_ (mkQNormObjC X)).hom ≫ (ρ_ (mkQNormObjC X)).inv) h
  simp only [← Category.assoc] at h'
  rw [hsymm, Category.id_comp] at h'
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id] at h'
  exact h'.symm

private lemma qNormKetTree_add (p₁ p₂ : ℕ) :
    (λ_ (𝟙_ QPathNorm)).inv ≫ (qNormKetTree p₁ ⊗ₘ qNormKetTree p₂) ≫ pNormAddHom p₁ p₂ =
      qNormKetTree (p₁ + p₂) := by
  induction p₂ with
  | zero =>
    unfold pNormAddHom
    dsimp only [pathTreeAddIso, qNormKetTree, pathTree, Nat.add_zero]
    rw [pNormMap_rightUnitor_hom, tensorHom_id, rightUnitor_naturality, ← Category.assoc]
    have hcoh : (λ_ (𝟙_ QPathNorm)).inv ≫ (ρ_ (𝟙_ QPathNorm)).hom = 𝟙 (𝟙_ QPathNorm) := by
      monoidal_coherence
    rw [hcoh, Category.id_comp]
  | succ p₂ ih =>
    have hadd : pNormAddHom p₁ (p₂ + 1) =
        (α_ (mkQNormObjC (pathTree p₁)) (mkQNormObjC (pathTree p₂)) qpathNormMode).inv ≫
          (pNormAddHom p₁ p₂ ▷ qpathNormMode) := by
      unfold pNormAddHom
      dsimp only [pathTreeAddIso, Iso.trans_hom, Iso.symm_hom, pathTree]
      rw [pNormMap_comp (Y := .tensor (.tensor (pathTree p₁) (pathTree p₂)) (.of PUnit.unit)),
        pNormMap_associator_inv (pathTree p₁) (pathTree p₂) (.of PUnit.unit),
        whiskerRightIso_hom, pNormMap_whiskerRight (pathTreeAddIso p₁ p₂).hom (.of PUnit.unit)]
    dsimp only [qNormKetTree]
    rw [hadd]
    have h1 : (qNormKetTree p₁ ⊗ₘ ((λ_ (𝟙_ QPathNorm)).inv ≫ (qNormKetTree p₂ ⊗ₘ qNormKet 1))) ≫
          (α_ (mkQNormObjC (pathTree p₁)) (mkQNormObjC (pathTree p₂)) qpathNormMode).inv =
        (𝟙_ QPathNorm ◁ (λ_ (𝟙_ QPathNorm)).inv) ≫
          (α_ (𝟙_ QPathNorm) (𝟙_ QPathNorm) (𝟙_ QPathNorm)).inv ≫
          ((qNormKetTree p₁ ⊗ₘ qNormKetTree p₂) ⊗ₘ qNormKet 1) := by
      have ha := associator_inv_naturality (qNormKetTree p₁) (qNormKetTree p₂) (qNormKet 1)
      have hs : qNormKetTree p₁ ⊗ₘ ((λ_ (𝟙_ QPathNorm)).inv ≫ (qNormKetTree p₂ ⊗ₘ qNormKet 1)) =
          (𝟙_ QPathNorm ◁ (λ_ (𝟙_ QPathNorm)).inv) ≫
            (qNormKetTree p₁ ⊗ₘ (qNormKetTree p₂ ⊗ₘ qNormKet 1)) := by
        rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
      rw [hs, Category.assoc, ha]
    rw [← Category.assoc _ (α_ _ _ _).inv, h1, Category.assoc, Category.assoc,
      ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
    have h2 : (λ_ (𝟙_ QPathNorm)).inv ≫ (𝟙_ QPathNorm ◁ (λ_ (𝟙_ QPathNorm)).inv) ≫
          (α_ (𝟙_ QPathNorm) (𝟙_ QPathNorm) (𝟙_ QPathNorm)).inv =
        (λ_ (𝟙_ QPathNorm)).inv ≫ ((λ_ (𝟙_ QPathNorm)).inv ▷ 𝟙_ QPathNorm) := by
      monoidal_coherence
    simp only [← Category.assoc] at h2 ⊢
    rw [h2]
    simp only [Category.assoc]
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, ih]; rfl

private lemma qNormBraTree_add (q₁ q₂ : ℕ) :
    pNormAddInv q₁ q₂ ≫ (qNormBraTree q₁ ⊗ₘ qNormBraTree q₂) ≫ (λ_ (𝟙_ QPathNorm)).hom =
      qNormBraTree (q₁ + q₂) := by
  induction q₂ with
  | zero =>
    unfold pNormAddInv
    dsimp only [pathTreeAddIso, qNormBraTree, pathTree, Nat.add_zero]
    rw [pNormMap_rightUnitor_inv, tensorHom_id, ← Category.assoc,
      ← rightUnitor_inv_naturality, Category.assoc]
    have hcoh : (ρ_ (𝟙_ QPathNorm)).inv ≫ (λ_ (𝟙_ QPathNorm)).hom = 𝟙 (𝟙_ QPathNorm) := by
      monoidal_coherence
    rw [hcoh, Category.comp_id]
  | succ q₂ ih =>
    have hadd : pNormAddInv q₁ (q₂ + 1) =
        (pNormAddInv q₁ q₂ ▷ qpathNormMode) ≫
          (α_ (mkQNormObjC (pathTree q₁)) (mkQNormObjC (pathTree q₂)) qpathNormMode).hom := by
      unfold pNormAddInv
      dsimp only [pathTreeAddIso, Iso.trans_inv, Iso.symm_inv, pathTree]
      rw [pNormMap_comp (Y := .tensor (.tensor (pathTree q₁) (pathTree q₂)) (.of PUnit.unit)),
        whiskerRightIso_inv, pNormMap_whiskerRight (pathTreeAddIso q₁ q₂).inv (.of PUnit.unit),
        pNormMap_associator_hom (pathTree q₁) (pathTree q₂) (.of PUnit.unit)]
    dsimp only [qNormBraTree]
    rw [hadd]
    have h1 : (α_ (mkQNormObjC (pathTree q₁)) (mkQNormObjC (pathTree q₂)) qpathNormMode).hom ≫
          (qNormBraTree q₁ ⊗ₘ ((qNormBraTree q₂ ⊗ₘ qNormBra 1) ≫ (λ_ (𝟙_ QPathNorm)).hom)) =
        ((qNormBraTree q₁ ⊗ₘ qNormBraTree q₂) ⊗ₘ qNormBra 1) ≫
          (α_ (𝟙_ QPathNorm) (𝟙_ QPathNorm) (𝟙_ QPathNorm)).hom ≫
          (𝟙_ QPathNorm ◁ (λ_ (𝟙_ QPathNorm)).hom) := by
      have ha := (associator_naturality (qNormBraTree q₁) (qNormBraTree q₂) (qNormBra 1)).symm
      have hs : qNormBraTree q₁ ⊗ₘ ((qNormBraTree q₂ ⊗ₘ qNormBra 1) ≫ (λ_ (𝟙_ QPathNorm)).hom) =
          (qNormBraTree q₁ ⊗ₘ (qNormBraTree q₂ ⊗ₘ qNormBra 1)) ≫
            (𝟙_ QPathNorm ◁ (λ_ (𝟙_ QPathNorm)).hom) := by
        rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
      rw [hs, ← Category.assoc, ha, Category.assoc]
    rw [Category.assoc, ← Category.assoc (α_ _ _ _).hom, h1, ← Category.assoc (_ ▷ qpathNormMode),
      ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp]
    have h2 : (α_ (𝟙_ QPathNorm) (𝟙_ QPathNorm) (𝟙_ QPathNorm)).hom ≫
          (𝟙_ QPathNorm ◁ (λ_ (𝟙_ QPathNorm)).hom) ≫ (λ_ (𝟙_ QPathNorm)).hom =
        ((λ_ (𝟙_ QPathNorm)).hom ▷ 𝟙_ QPathNorm) ≫ (λ_ (𝟙_ QPathNorm)).hom := by
      monoidal_coherence
    simp only [Category.assoc] at h2 ⊢
    rw [h2, ← Category.assoc _ ((λ_ _).hom ▷ _), ← tensorHom_id, tensorHom_comp_tensorHom,
      Category.comp_id, Category.assoc, ih]; rfl

private def HasNormForm {X Y : ObjTree} (f : mkQNormObjC X ⟶ mkQNormObjC Y) : Prop :=
  ∃ (p q : ℕ) (c : ℂ)
    (P : mkPathObjC (.tensor X (pathTree p)) ⟶ mkPathObjC (.tensor Y (pathTree q))),
    f = c • ((ρ_ (mkQNormObjC X)).inv ≫
        (𝟙 (mkQNormObjC X) ⊗ₘ qNormKetTree p) ≫
        pNormMap P ≫
        (𝟙 (mkQNormObjC Y) ⊗ₘ qNormBraTree q) ≫
        (ρ_ (mkQNormObjC Y)).hom)

private lemma hasNormForm_ofPath {X Y : ObjTree}
    (P₀ : mkPathObjC X ⟶ mkPathObjC Y) : HasNormForm (pNormMap P₀) := by
  refine ⟨0, 0, 1, P₀ ▷ mkPathObjC .unit, ?_⟩
  dsimp only [qNormKetTree, qNormBraTree, pathTree]
  rw [one_smul, id_tensorHom_id, id_tensorHom_id, Category.id_comp, Category.id_comp,
    pNormMap_whiskerRight, rightUnitor_naturality, Iso.inv_hom_id_assoc]

private lemma hasNormForm_smul {X Y : ObjTree}
    {f : mkQNormObjC X ⟶ mkQNormObjC Y} (r : ℂ) (hf : HasNormForm f) : HasNormForm (r • f) := by
  obtain ⟨p, q, c, P, rfl⟩ := hf
  exact ⟨p, q, r * c, P, by rw [smul_smul]⟩

private lemma hasNormForm_ket1 :
    HasNormForm (X := .unit) (Y := .of PUnit.unit) (qNormKet 1) := by
  refine ⟨1, 0, 1,
    (λ_ (mkPathObjC (pathTree 1))).hom ≫ (λ_ pathMode).hom ≫ (ρ_ pathMode).inv, ?_⟩
  dsimp only [qNormKetTree, qNormBraTree, pathTree]
  rw [one_smul, id_tensorHom_id, Category.id_comp,
    pNormMap_comp (Y := .tensor .unit (.of PUnit.unit)), pNormMap_comp (Y := .of PUnit.unit),
    pNormMap_leftUnitor_hom, pNormMap_leftUnitor_hom, pNormMap_rightUnitor_inv]
  dsimp only [mkQNormObjC]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← Category.assoc (𝟙 _ ⊗ₘ _), id_tensorHom, leftUnitor_naturality, Category.assoc]
  have h1 : ((λ_ (𝟙_ QPathNorm)).inv ≫ (𝟙 (𝟙_ QPathNorm) ⊗ₘ qNormKet 1)) ≫
        (λ_ qpathNormMode).hom = qNormKet 1 := by
    rw [Category.assoc, id_tensorHom, leftUnitor_naturality, Iso.inv_hom_id_assoc]
  rw [h1]
  have hcoh : (ρ_ (𝟙_ QPathNorm)).inv ≫ (λ_ (𝟙_ QPathNorm)).hom = 𝟙 (𝟙_ QPathNorm) := by
    monoidal_coherence
  rw [← Category.assoc, hcoh, Category.id_comp]

private lemma hasNormForm_bra1 :
    HasNormForm (X := .of PUnit.unit) (Y := .unit) (qNormBra 1) := by
  refine ⟨0, 1, 1,
    (ρ_ pathMode).hom ≫ (λ_ pathMode).inv ≫ (λ_ (mkPathObjC (pathTree 1))).inv, ?_⟩
  dsimp only [qNormKetTree, qNormBraTree, pathTree]
  rw [one_smul, id_tensorHom_id, Category.id_comp,
    pNormMap_comp (Y := .of PUnit.unit), pNormMap_comp (Y := .tensor .unit (.of PUnit.unit)),
    pNormMap_rightUnitor_hom, pNormMap_leftUnitor_inv, pNormMap_leftUnitor_inv]
  dsimp only [mkQNormObjC]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [id_tensorHom, ← Category.assoc (λ_ (𝟙_ QPathNorm ⊗ qpathNormMode)).inv,
    ← leftUnitor_inv_naturality, Category.assoc]
  have h1 : (λ_ qpathNormMode).inv ≫ ((𝟙 (𝟙_ QPathNorm) ⊗ₘ qNormBra 1) ≫ (λ_ (𝟙_ QPathNorm)).hom) =
      qNormBra 1 := by
    rw [id_tensorHom, leftUnitor_naturality, Iso.inv_hom_id_assoc]
  rw [← Category.assoc (λ_ qpathNormMode).inv, h1]
  have hcoh : (λ_ (𝟙_ QPathNorm)).inv ≫ (ρ_ (𝟙_ QPathNorm)).hom = 𝟙 (𝟙_ QPathNorm) := by
    monoidal_coherence
  rw [hcoh, Category.comp_id]

private lemma qNorm_bra_comp_ket_eq_swap (q₁ p₂ : ℕ) :
    qNormBraTree q₁ ≫ qNormKetTree p₂ =
      (ρ_ (mkQNormObjC (pathTree q₁))).inv ≫
        (𝟙 (mkQNormObjC (pathTree q₁)) ⊗ₘ qNormKetTree p₂) ≫
        pNormBraiding (pathTree q₁) (pathTree p₂) ≫
        (𝟙 (mkQNormObjC (pathTree p₂)) ⊗ₘ qNormBraTree q₁) ≫
        (ρ_ (mkQNormObjC (pathTree p₂))).hom := by
  rw [← Category.assoc (𝟙 _ ⊗ₘ qNormKetTree p₂), qNorm_braiding_nat_ketTree (pathTree q₁) p₂,
    Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
  calc qNormBraTree q₁ ≫ qNormKetTree p₂
      = (λ_ _).inv ≫ ((𝟙_ QPathNorm ◁ qNormBraTree q₁) ≫ (λ_ (𝟙_ QPathNorm)).hom) ≫
          qNormKetTree p₂ := by rw [leftUnitor_naturality, ← Category.assoc, Iso.inv_hom_id_assoc]
    _ = (λ_ _).inv ≫ (𝟙_ QPathNorm ◁ qNormBraTree q₁) ≫ (ρ_ (𝟙_ QPathNorm)).hom ≫
          qNormKetTree p₂ := by
          have hu : (λ_ (𝟙_ QPathNorm)).hom = (ρ_ (𝟙_ QPathNorm)).hom := by monoidal_coherence
          rw [Category.assoc, hu]
    _ = (λ_ _).inv ≫ (𝟙_ QPathNorm ◁ qNormBraTree q₁) ≫
          (qNormKetTree p₂ ▷ 𝟙_ QPathNorm) ≫ (ρ_ _).hom := by rw [rightUnitor_naturality]
    _ = (λ_ _).inv ≫ (qNormKetTree p₂ ⊗ₘ 𝟙 _) ≫ (𝟙 _ ⊗ₘ qNormBraTree q₁) ≫ (ρ_ _).hom := by
          rw [← Category.assoc (qNormKetTree p₂ ⊗ₘ _), tensorHom_comp_tensorHom,
            Category.comp_id, Category.id_comp, tensorHom_def', Category.assoc]

private lemma hasNormForm_comp {X Y Z : ObjTree}
    {f : mkQNormObjC X ⟶ mkQNormObjC Y} {g : mkQNormObjC Y ⟶ mkQNormObjC Z}
    (hf : HasNormForm f) (hg : HasNormForm g) : HasNormForm (f ≫ g) := by
  obtain ⟨p₁, q₁, c₁, P₁, rfl⟩ := hf
  obtain ⟨p₂, q₂, c₂, P₂, rfl⟩ := hg
  let P : mkPathObjC (.tensor X (pathTree (p₁ + p₂))) ⟶
      mkPathObjC (.tensor Z (pathTree (q₂ + q₁))) :=
    (mkPathObjC X ◁ (pathTreeAddIso p₁ p₂).inv) ≫
      (α_ (mkPathObjC X) (mkPathObjC (pathTree p₁)) (mkPathObjC (pathTree p₂))).inv ≫
      (P₁ ▷ mkPathObjC (pathTree p₂)) ≫
      (α_ (mkPathObjC Y) (mkPathObjC (pathTree q₁)) (mkPathObjC (pathTree p₂))).hom ≫
      (mkPathObjC Y ◁ (β_ (mkPathObjC (pathTree q₁)) (mkPathObjC (pathTree p₂))).hom) ≫
      (α_ (mkPathObjC Y) (mkPathObjC (pathTree p₂)) (mkPathObjC (pathTree q₁))).inv ≫
      (P₂ ▷ mkPathObjC (pathTree q₁)) ≫
      (α_ (mkPathObjC Z) (mkPathObjC (pathTree q₂)) (mkPathObjC (pathTree q₁))).hom ≫
      (mkPathObjC Z ◁ (pathTreeAddIso q₂ q₁).hom)
  refine ⟨p₁ + p₂, q₂ + q₁, c₁ * c₂, P, ?_⟩
  set QX := mkQNormObjC X; set QY := mkQNormObjC Y; set QZ := mkQNormObjC Z
  set QP₁ := mkQNormObjC (pathTree p₁); set QQ₁ := mkQNormObjC (pathTree q₁)
  set QP₂ := mkQNormObjC (pathTree p₂); set QQ₂ := mkQNormObjC (pathTree q₂)
  rw [Linear.smul_comp, Linear.comp_smul, smul_smul]
  congr 1
  have hPmap : pNormMap P =
      (QX ◁ pNormAddInv p₁ p₂) ≫ (α_ QX QP₁ QP₂).inv ≫ (pNormMap P₁ ▷ QP₂) ≫
        (α_ QY QQ₁ QP₂).hom ≫ (QY ◁ pNormBraiding (pathTree q₁) (pathTree p₂)) ≫
        (α_ QY QP₂ QQ₁).inv ≫ (pNormMap P₂ ▷ QQ₁) ≫ (α_ QZ QQ₂ QQ₁).hom ≫
        (QZ ◁ pNormAddHom q₂ q₁) := by
    dsimp only [P]
    rw [pNormMap_comp (Y := .tensor X (.tensor (pathTree p₁) (pathTree p₂))),
      pNormMap_comp (Y := .tensor (.tensor X (pathTree p₁)) (pathTree p₂)),
      pNormMap_comp (Y := .tensor (.tensor Y (pathTree q₁)) (pathTree p₂)),
      pNormMap_comp (Y := .tensor Y (.tensor (pathTree q₁) (pathTree p₂))),
      pNormMap_comp (Y := .tensor Y (.tensor (pathTree p₂) (pathTree q₁))),
      pNormMap_comp (Y := .tensor (.tensor Y (pathTree p₂)) (pathTree q₁)),
      pNormMap_comp (Y := .tensor (.tensor Z (pathTree q₂)) (pathTree q₁)),
      pNormMap_comp (Y := .tensor Z (.tensor (pathTree q₂) (pathTree q₁))),
      pNormMap_whiskerLeft, pNormMap_associator_inv, pNormMap_whiskerRight,
      pNormMap_associator_hom, pNormMap_whiskerLeft_braiding, pNormMap_associator_inv,
      pNormMap_whiskerRight, pNormMap_associator_hom, pNormMap_whiskerLeft]
    rfl
  rw [hPmap]
  have htop : (ρ_ QX).inv ≫ (𝟙 QX ⊗ₘ qNormKetTree (p₁ + p₂)) ≫
        (QX ◁ pNormAddInv p₁ p₂) ≫ (α_ QX QP₁ QP₂).inv =
      (ρ_ QX).inv ≫ (𝟙 QX ⊗ₘ qNormKetTree p₁) ≫ (ρ_ (QX ⊗ QP₁)).inv ≫
        (𝟙 (QX ⊗ QP₁) ⊗ₘ qNormKetTree p₂) := by
    rw [← qNormKetTree_add p₁ p₂, id_tensorHom, whiskerLeft_comp_assoc, whiskerLeft_comp_assoc,
      ← whiskerLeft_comp_assoc QX (pNormAddHom p₁ p₂), pNormAddHom_inv, whiskerLeft_id,
      Category.id_comp, ← id_tensorHom (f := qNormKetTree p₁ ⊗ₘ qNormKetTree p₂),
      associator_inv_naturality]
    have hsplit : (𝟙 QX ⊗ₘ qNormKetTree p₁) ⊗ₘ qNormKetTree p₂ =
        ((𝟙 QX ⊗ₘ qNormKetTree p₁) ▷ 𝟙_ QPathNorm) ≫ (𝟙 (QX ⊗ QP₁) ⊗ₘ qNormKetTree p₂) := by
      rw [tensorHom_def, id_tensorHom, id_tensorHom]
    rw [hsplit]
    have hslide : (ρ_ QX).inv ≫ (QX ◁ (λ_ (𝟙_ QPathNorm)).inv) ≫
          (α_ QX (𝟙_ QPathNorm) (𝟙_ QPathNorm)).inv ≫ ((𝟙 QX ⊗ₘ qNormKetTree p₁) ▷ 𝟙_ QPathNorm) =
        (ρ_ QX).inv ≫ (𝟙 QX ⊗ₘ qNormKetTree p₁) ≫ (ρ_ (QX ⊗ QP₁)).inv := by
      have hcoh : ((ρ_ QX).inv ≫ (QX ◁ (λ_ (𝟙_ QPathNorm)).inv) ≫
            (α_ QX (𝟙_ QPathNorm) (𝟙_ QPathNorm)).inv) =
          (ρ_ QX).inv ≫ (ρ_ (QX ⊗ 𝟙_ QPathNorm)).inv := by monoidal_coherence
      simp only [← Category.assoc] at hcoh ⊢
      rw [hcoh, Category.assoc, Category.assoc, rightUnitor_inv_naturality]
    simpa only [Category.assoc] using congrArg (· ≫ (𝟙 (QX ⊗ QP₁) ⊗ₘ qNormKetTree p₂)) hslide
  have hbot : (α_ QZ QQ₂ QQ₁).hom ≫ (QZ ◁ pNormAddHom q₂ q₁) ≫
        (𝟙 QZ ⊗ₘ qNormBraTree (q₂ + q₁)) ≫ (ρ_ QZ).hom =
      (𝟙 (QZ ⊗ QQ₂) ⊗ₘ qNormBraTree q₁) ≫ (ρ_ (QZ ⊗ QQ₂)).hom ≫
        (𝟙 QZ ⊗ₘ qNormBraTree q₂) ≫ (ρ_ QZ).hom := by
    rw [← qNormBraTree_add q₂ q₁, id_tensorHom, whiskerLeft_comp_assoc,
      ← whiskerLeft_comp_assoc QZ (pNormAddHom q₂ q₁), pNormAddHom_inv, whiskerLeft_id,
      Category.id_comp, whiskerLeft_comp_assoc,
      ← id_tensorHom (f := qNormBraTree q₂ ⊗ₘ qNormBraTree q₁),
      ← Category.assoc (α_ QZ QQ₂ QQ₁).hom, ← associator_naturality, Category.assoc]
    have hsplit : (𝟙 QZ ⊗ₘ qNormBraTree q₂) ⊗ₘ qNormBraTree q₁ =
        (𝟙 (QZ ⊗ QQ₂) ⊗ₘ qNormBraTree q₁) ≫ ((𝟙 QZ ⊗ₘ qNormBraTree q₂) ▷ 𝟙_ QPathNorm) := by
      rw [tensorHom_def', id_tensorHom, id_tensorHom]
    rw [hsplit, Category.assoc]
    have hslide : ((𝟙 QZ ⊗ₘ qNormBraTree q₂) ▷ 𝟙_ QPathNorm) ≫
          (α_ QZ (𝟙_ QPathNorm) (𝟙_ QPathNorm)).hom ≫
          (QZ ◁ (λ_ (𝟙_ QPathNorm)).hom) ≫ (ρ_ QZ).hom =
        (ρ_ (QZ ⊗ QQ₂)).hom ≫ (𝟙 QZ ⊗ₘ qNormBraTree q₂) ≫ (ρ_ QZ).hom := by
      have hcoh : (α_ QZ (𝟙_ QPathNorm) (𝟙_ QPathNorm)).hom ≫
            (QZ ◁ (λ_ (𝟙_ QPathNorm)).hom) ≫ (ρ_ QZ).hom =
          (ρ_ (QZ ⊗ 𝟙_ QPathNorm)).hom ≫ (ρ_ QZ).hom := by monoidal_coherence
      rw [hcoh, ← Category.assoc _ (ρ_ _).hom, rightUnitor_naturality, Category.assoc]
    rw [hslide]
  have hP1 : (ρ_ (QX ⊗ QP₁)).inv ≫ (𝟙 (QX ⊗ QP₁) ⊗ₘ qNormKetTree p₂) ≫ (pNormMap P₁ ▷ QP₂) =
      pNormMap P₁ ≫ (ρ_ (QY ⊗ QQ₁)).inv ≫ (𝟙 (QY ⊗ QQ₁) ⊗ₘ qNormKetTree p₂) := by
    calc (ρ_ (QX ⊗ QP₁)).inv ≫ (𝟙 (QX ⊗ QP₁) ⊗ₘ qNormKetTree p₂) ≫ (pNormMap P₁ ▷ QP₂)
        = (ρ_ (QX ⊗ QP₁)).inv ≫ ((𝟙 (QX ⊗ QP₁) ⊗ₘ qNormKetTree p₂) ≫ (pNormMap P₁ ⊗ₘ 𝟙 QP₂)) := by
          rw [tensorHom_id]
      _ = (ρ_ (QX ⊗ QP₁)).inv ≫ ((pNormMap P₁ ⊗ₘ 𝟙 (𝟙_ QPathNorm)) ≫
            (𝟙 (QY ⊗ QQ₁) ⊗ₘ qNormKetTree p₂)) := by
          rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.id_comp,
            Category.comp_id, Category.comp_id, Category.id_comp]
      _ = pNormMap P₁ ≫ (ρ_ (QY ⊗ QQ₁)).inv ≫ (𝟙 (QY ⊗ QQ₁) ⊗ₘ qNormKetTree p₂) := by
          rw [← Category.assoc, tensorHom_id, ← rightUnitor_inv_naturality, Category.assoc]
  have hP2 : (pNormMap P₂ ▷ QQ₁) ≫ (𝟙 (QZ ⊗ QQ₂) ⊗ₘ qNormBraTree q₁) ≫ (ρ_ (QZ ⊗ QQ₂)).hom =
      (𝟙 (QY ⊗ QP₂) ⊗ₘ qNormBraTree q₁) ≫ (ρ_ (QY ⊗ QP₂)).hom ≫ pNormMap P₂ := by
    calc (pNormMap P₂ ▷ QQ₁) ≫ (𝟙 (QZ ⊗ QQ₂) ⊗ₘ qNormBraTree q₁) ≫ (ρ_ (QZ ⊗ QQ₂)).hom
        = ((pNormMap P₂ ⊗ₘ 𝟙 QQ₁) ≫ (𝟙 (QZ ⊗ QQ₂) ⊗ₘ qNormBraTree q₁)) ≫ (ρ_ (QZ ⊗ QQ₂)).hom := by
          rw [tensorHom_id, Category.assoc]
      _ = ((𝟙 (QY ⊗ QP₂) ⊗ₘ qNormBraTree q₁) ≫ (pNormMap P₂ ⊗ₘ 𝟙 (𝟙_ QPathNorm))) ≫
            (ρ_ (QZ ⊗ QQ₂)).hom := by
          rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.comp_id,
            Category.id_comp, Category.id_comp, Category.comp_id]
      _ = (𝟙 (QY ⊗ QP₂) ⊗ₘ qNormBraTree q₁) ≫ (ρ_ (QY ⊗ QP₂)).hom ≫ pNormMap P₂ := by
          rw [Category.assoc, tensorHom_id, rightUnitor_naturality]
  have hmid : (ρ_ (QY ⊗ QQ₁)).inv ≫ (𝟙 (QY ⊗ QQ₁) ⊗ₘ qNormKetTree p₂) ≫
        (α_ QY QQ₁ QP₂).hom ≫ (QY ◁ pNormBraiding (pathTree q₁) (pathTree p₂)) ≫
        (α_ QY QP₂ QQ₁).inv ≫ (𝟙 (QY ⊗ QP₂) ⊗ₘ qNormBraTree q₁) ≫ (ρ_ (QY ⊗ QP₂)).hom =
      (𝟙 QY ⊗ₘ qNormBraTree q₁) ≫ (ρ_ QY).hom ≫ (ρ_ QY).inv ≫ (𝟙 QY ⊗ₘ qNormKetTree p₂) := by
    rw [Iso.hom_inv_id_assoc, tensorHom_comp_tensorHom, Category.id_comp,
      qNorm_bra_comp_ket_eq_swap q₁ p₂]
    have h1 : (𝟙 (QY ⊗ QQ₁) ⊗ₘ qNormKetTree p₂) ≫ (α_ QY QQ₁ QP₂).hom =
        (α_ QY QQ₁ (𝟙_ QPathNorm)).hom ≫ (QY ◁ (𝟙 QQ₁ ⊗ₘ qNormKetTree p₂)) := by
      rw [← id_tensorHom_id, associator_naturality, id_tensorHom]
    have h2 : (α_ QY QP₂ QQ₁).inv ≫ (𝟙 (QY ⊗ QP₂) ⊗ₘ qNormBraTree q₁) =
        (QY ◁ (𝟙 QP₂ ⊗ₘ qNormBraTree q₁)) ≫ (α_ QY QP₂ (𝟙_ QPathNorm)).inv := by
      rw [← id_tensorHom_id, ← associator_inv_naturality, id_tensorHom]
    have h3 : (ρ_ (QY ⊗ QQ₁)).inv ≫ (α_ QY QQ₁ (𝟙_ QPathNorm)).hom = QY ◁ (ρ_ QQ₁).inv := by
      monoidal_coherence
    have h4 : (α_ QY QP₂ (𝟙_ QPathNorm)).inv ≫ (ρ_ (QY ⊗ QP₂)).hom = QY ◁ (ρ_ QP₂).hom := by
      monoidal_coherence
    rw [← Category.assoc (𝟙 (QY ⊗ QQ₁) ⊗ₘ _), h1, ← Category.assoc (ρ_ _).inv,
      ← Category.assoc (ρ_ _).inv, h3, Category.assoc,
      ← Category.assoc (α_ QY QP₂ QQ₁).inv, h2, Category.assoc, h4,
      ← whiskerLeft_comp, ← whiskerLeft_comp, ← whiskerLeft_comp, ← whiskerLeft_comp,
      ← id_tensorHom]
  symm
  calc (ρ_ QX).inv ≫ (𝟙 QX ⊗ₘ qNormKetTree (p₁ + p₂)) ≫
        ((QX ◁ pNormAddInv p₁ p₂) ≫ (α_ QX QP₁ QP₂).inv ≫ (pNormMap P₁ ▷ QP₂) ≫
          (α_ QY QQ₁ QP₂).hom ≫ (QY ◁ pNormBraiding (pathTree q₁) (pathTree p₂)) ≫
          (α_ QY QP₂ QQ₁).inv ≫ (pNormMap P₂ ▷ QQ₁) ≫ (α_ QZ QQ₂ QQ₁).hom ≫
          (QZ ◁ pNormAddHom q₂ q₁)) ≫ (𝟙 QZ ⊗ₘ qNormBraTree (q₂ + q₁)) ≫ (ρ_ QZ).hom
      = ((ρ_ QX).inv ≫ (𝟙 QX ⊗ₘ qNormKetTree (p₁ + p₂)) ≫
          (QX ◁ pNormAddInv p₁ p₂) ≫ (α_ QX QP₁ QP₂).inv) ≫
        (pNormMap P₁ ▷ QP₂) ≫ (α_ QY QQ₁ QP₂).hom ≫
        (QY ◁ pNormBraiding (pathTree q₁) (pathTree p₂)) ≫ (α_ QY QP₂ QQ₁).inv ≫
        (pNormMap P₂ ▷ QQ₁) ≫
        ((α_ QZ QQ₂ QQ₁).hom ≫ (QZ ◁ pNormAddHom q₂ q₁) ≫
          (𝟙 QZ ⊗ₘ qNormBraTree (q₂ + q₁)) ≫ (ρ_ QZ).hom) := by simp only [Category.assoc]
    _ = ((ρ_ QX).inv ≫ (𝟙 QX ⊗ₘ qNormKetTree p₁)) ≫
        ((ρ_ (QX ⊗ QP₁)).inv ≫ (𝟙 (QX ⊗ QP₁) ⊗ₘ qNormKetTree p₂) ≫ (pNormMap P₁ ▷ QP₂)) ≫
        (α_ QY QQ₁ QP₂).hom ≫ (QY ◁ pNormBraiding (pathTree q₁) (pathTree p₂)) ≫
        (α_ QY QP₂ QQ₁).inv ≫
        ((pNormMap P₂ ▷ QQ₁) ≫ (𝟙 (QZ ⊗ QQ₂) ⊗ₘ qNormBraTree q₁) ≫ (ρ_ (QZ ⊗ QQ₂)).hom) ≫
        (𝟙 QZ ⊗ₘ qNormBraTree q₂) ≫ (ρ_ QZ).hom := by
        rw [htop, hbot]; simp only [Category.assoc]
    _ = ((ρ_ QX).inv ≫ (𝟙 QX ⊗ₘ qNormKetTree p₁) ≫ pNormMap P₁) ≫
        ((ρ_ (QY ⊗ QQ₁)).inv ≫ (𝟙 (QY ⊗ QQ₁) ⊗ₘ qNormKetTree p₂) ≫
          (α_ QY QQ₁ QP₂).hom ≫ (QY ◁ pNormBraiding (pathTree q₁) (pathTree p₂)) ≫
          (α_ QY QP₂ QQ₁).inv ≫ (𝟙 (QY ⊗ QP₂) ⊗ₘ qNormBraTree q₁) ≫ (ρ_ (QY ⊗ QP₂)).hom) ≫
        (pNormMap P₂ ≫ (𝟙 QZ ⊗ₘ qNormBraTree q₂) ≫ (ρ_ QZ).hom) := by
        rw [hP1, hP2]; simp only [Category.assoc]
    _ = _ := by rw [hmid]; simp only [Category.assoc]; rfl

private lemma hasNormForm_whiskerLeft (W : ObjTree) {X Y : ObjTree}
    {f : mkQNormObjC X ⟶ mkQNormObjC Y} (hf : HasNormForm f) :
    HasNormForm (X := .tensor W X) (Y := .tensor W Y) (mkQNormObjC W ◁ f) := by
  obtain ⟨p, q, c, P, rfl⟩ := hf
  let P' : mkPathObjC (.tensor (.tensor W X) (pathTree p)) ⟶
      mkPathObjC (.tensor (.tensor W Y) (pathTree q)) :=
    (α_ (mkPathObjC W) (mkPathObjC X) (mkPathObjC (pathTree p))).hom ≫
      (mkPathObjC W ◁ P) ≫
      (α_ (mkPathObjC W) (mkPathObjC Y) (mkPathObjC (pathTree q))).inv
  refine ⟨p, q, c, P', ?_⟩
  set QW := mkQNormObjC W; set QX := mkQNormObjC X; set QY := mkQNormObjC Y
  rw [MonoidalLinear.whiskerLeft_smul]
  congr 1
  change QW ◁ ((ρ_ QX).inv ≫ (𝟙 QX ⊗ₘ qNormKetTree p) ≫ pNormMap P ≫
      (𝟙 QY ⊗ₘ qNormBraTree q) ≫ (ρ_ QY).hom) =
    (ρ_ (QW ⊗ QX)).inv ≫ (𝟙 (QW ⊗ QX) ⊗ₘ qNormKetTree p) ≫ pNormMap P' ≫
      (𝟙 (QW ⊗ QY) ⊗ₘ qNormBraTree q) ≫ (ρ_ (QW ⊗ QY)).hom
  have hP' : pNormMap P' =
      (α_ QW QX (mkQNormObjC (pathTree p))).hom ≫ (QW ◁ pNormMap P) ≫
        (α_ QW QY (mkQNormObjC (pathTree q))).inv := by
    dsimp only [P']
    rw [pNormMap_comp (Y := .tensor W (.tensor X (pathTree p))),
      pNormMap_comp (Y := .tensor W (.tensor Y (pathTree q))),
      pNormMap_associator_hom, pNormMap_whiskerLeft, pNormMap_associator_inv]
  rw [hP']
  have h1 : (𝟙 (QW ⊗ QX) ⊗ₘ qNormKetTree p) ≫ (α_ QW QX (mkQNormObjC (pathTree p))).hom =
      (α_ QW QX (𝟙_ QPathNorm)).hom ≫ (QW ◁ (𝟙 QX ⊗ₘ qNormKetTree p)) := by
    rw [← id_tensorHom_id, associator_naturality, id_tensorHom]
  have h2 : (α_ QW QY (mkQNormObjC (pathTree q))).inv ≫ (𝟙 (QW ⊗ QY) ⊗ₘ qNormBraTree q) =
      (QW ◁ (𝟙 QY ⊗ₘ qNormBraTree q)) ≫ (α_ QW QY (𝟙_ QPathNorm)).inv := by
    rw [← id_tensorHom_id, ← associator_inv_naturality, id_tensorHom]
  have h3 : (ρ_ (QW ⊗ QX)).inv ≫ (α_ QW QX (𝟙_ QPathNorm)).hom = QW ◁ (ρ_ QX).inv := by
    monoidal_coherence
  have h4 : (α_ QW QY (𝟙_ QPathNorm)).inv ≫ (ρ_ (QW ⊗ QY)).hom = QW ◁ (ρ_ QY).hom := by
    monoidal_coherence
  simp only [Category.assoc]
  rw [← Category.assoc (𝟙 (QW ⊗ QX) ⊗ₘ _), h1, ← Category.assoc (ρ_ (QW ⊗ QX)).inv,
    ← Category.assoc (ρ_ (QW ⊗ QX)).inv (α_ QW QX _).hom, h3, Category.assoc,
    ← Category.assoc (α_ QW QY _).inv, h2, Category.assoc, h4,
    ← whiskerLeft_comp, ← whiskerLeft_comp, ← whiskerLeft_comp, ← whiskerLeft_comp]

private lemma hasNormForm_whiskerRight {X Y : ObjTree}
    {f : mkQNormObjC X ⟶ mkQNormObjC Y} (hf : HasNormForm f) (W : ObjTree) :
    HasNormForm (X := .tensor X W) (Y := .tensor Y W) (f ▷ mkQNormObjC W) := by
  obtain ⟨p, q, c, P, rfl⟩ := hf
  let P' : mkPathObjC (.tensor (.tensor X W) (pathTree p)) ⟶
      mkPathObjC (.tensor (.tensor Y W) (pathTree q)) :=
    (α_ (mkPathObjC X) (mkPathObjC W) (mkPathObjC (pathTree p))).hom ≫
      (mkPathObjC X ◁ (β_ (mkPathObjC W) (mkPathObjC (pathTree p))).hom) ≫
      (α_ (mkPathObjC X) (mkPathObjC (pathTree p)) (mkPathObjC W)).inv ≫ (P ▷ mkPathObjC W) ≫
      (α_ (mkPathObjC Y) (mkPathObjC (pathTree q)) (mkPathObjC W)).hom ≫
      (mkPathObjC Y ◁ (β_ (mkPathObjC (pathTree q)) (mkPathObjC W)).hom) ≫
      (α_ (mkPathObjC Y) (mkPathObjC W) (mkPathObjC (pathTree q))).inv
  refine ⟨p, q, c, P', ?_⟩
  set QW := mkQNormObjC W; set QX := mkQNormObjC X; set QY := mkQNormObjC Y
  rw [MonoidalLinear.smul_whiskerRight]; congr 1
  have hP'map : pNormMap P' =
      (α_ QX QW (mkQNormObjC (pathTree p))).hom ≫ (QX ◁ pNormBraiding W (pathTree p)) ≫
        (α_ QX (mkQNormObjC (pathTree p)) QW).inv ≫ (pNormMap P ▷ QW) ≫
        (α_ QY (mkQNormObjC (pathTree q)) QW).hom ≫ (QY ◁ pNormBraiding (pathTree q) W) ≫
        (α_ QY QW (mkQNormObjC (pathTree q))).inv := by
    dsimp only [P']
    rw [pNormMap_comp (Y := .tensor X (.tensor W (pathTree p))),
      pNormMap_comp (Y := .tensor X (.tensor (pathTree p) W)),
      pNormMap_comp (Y := .tensor (.tensor X (pathTree p)) W),
      pNormMap_comp (Y := .tensor (.tensor Y (pathTree q)) W),
      pNormMap_comp (Y := .tensor Y (.tensor (pathTree q) W)),
      pNormMap_comp (Y := .tensor Y (.tensor W (pathTree q))),
      pNormMap_associator_hom, pNormMap_whiskerLeft_braiding, pNormMap_associator_inv,
      pNormMap_whiskerRight, pNormMap_associator_hom, pNormMap_whiskerLeft_braiding,
      pNormMap_associator_inv]
  rw [hP'map]
  have htop : (ρ_ (QX ⊗ QW)).inv ≫ (𝟙 (QX ⊗ QW) ⊗ₘ qNormKetTree p) ≫
        (α_ QX QW (mkQNormObjC (pathTree p))).hom ≫ (QX ◁ pNormBraiding W (pathTree p)) ≫
        (α_ QX (mkQNormObjC (pathTree p)) QW).inv =
      ((ρ_ QX).inv ▷ QW) ≫ ((𝟙 QX ⊗ₘ qNormKetTree p) ▷ QW) := by
    have s1 : (𝟙 (QX ⊗ QW) ⊗ₘ qNormKetTree p) ≫ (α_ QX QW (mkQNormObjC (pathTree p))).hom =
        (α_ QX QW (𝟙_ QPathNorm)).hom ≫ (QX ◁ (𝟙 QW ⊗ₘ qNormKetTree p)) := by
      rw [← id_tensorHom_id, associator_naturality, id_tensorHom]
    have s2 : (QX ◁ (𝟙 QW ⊗ₘ qNormKetTree p)) ≫ (QX ◁ pNormBraiding W (pathTree p)) =
        (QX ◁ ((ρ_ QW).hom ≫ (λ_ QW).inv)) ≫ (QX ◁ (qNormKetTree p ⊗ₘ 𝟙 QW)) := by
      rw [← whiskerLeft_comp, qNorm_braiding_nat_ketTree W p, ← Category.assoc (ρ_ QW).hom,
        whiskerLeft_comp]
    have s3 : (QX ◁ (qNormKetTree p ⊗ₘ 𝟙 QW)) ≫ (α_ QX (mkQNormObjC (pathTree p)) QW).inv =
        (α_ QX (𝟙_ QPathNorm) QW).inv ≫ ((𝟙 QX ⊗ₘ qNormKetTree p) ▷ QW) := by
      rw [← id_tensorHom, associator_inv_naturality, tensorHom_id]
    rw [← Category.assoc (𝟙 (QX ⊗ QW) ⊗ₘ _), s1, Category.assoc,
      ← Category.assoc (QX ◁ _) (QX ◁ _), s2, Category.assoc, s3]
    simp only [← Category.assoc]; congr 1
    simp only [whiskerLeft_comp, Category.assoc]; monoidal_coherence
  have hbot : (α_ QY (mkQNormObjC (pathTree q)) QW).hom ≫ (QY ◁ pNormBraiding (pathTree q) W) ≫
        (α_ QY QW (mkQNormObjC (pathTree q))).inv ≫
        (𝟙 (QY ⊗ QW) ⊗ₘ qNormBraTree q) ≫ (ρ_ (QY ⊗ QW)).hom =
      ((𝟙 QY ⊗ₘ qNormBraTree q) ▷ QW) ≫ ((ρ_ QY).hom ▷ QW) := by
    have s1 : (α_ QY QW (mkQNormObjC (pathTree q))).inv ≫ (𝟙 (QY ⊗ QW) ⊗ₘ qNormBraTree q) =
        (QY ◁ (𝟙 QW ⊗ₘ qNormBraTree q)) ≫ (α_ QY QW (𝟙_ QPathNorm)).inv := by
      rw [← id_tensorHom_id, ← associator_inv_naturality, id_tensorHom]
    have s2 : (QY ◁ pNormBraiding (pathTree q) W) ≫ (QY ◁ (𝟙 QW ⊗ₘ qNormBraTree q)) =
        (QY ◁ (qNormBraTree q ⊗ₘ 𝟙 QW)) ≫ (QY ◁ ((λ_ QW).hom ≫ (ρ_ QW).inv)) := by
      rw [← whiskerLeft_comp, qNorm_braiding_nat_braTree_rev W q, whiskerLeft_comp]
    have s3 : (α_ QY (mkQNormObjC (pathTree q)) QW).hom ≫ (QY ◁ (qNormBraTree q ⊗ₘ 𝟙 QW)) =
        ((𝟙 QY ⊗ₘ qNormBraTree q) ▷ QW) ≫ (α_ QY (𝟙_ QPathNorm) QW).hom := by
      rw [← id_tensorHom, ← tensorHom_id, ← associator_naturality]
    rw [← Category.assoc (α_ QY QW _).inv, s1, Category.assoc,
      ← Category.assoc (QY ◁ _) (QY ◁ _), s2, Category.assoc,
      ← Category.assoc (α_ QY _ QW).hom, s3, Category.assoc]
    congr 1; simp only [whiskerLeft_comp, Category.assoc]; monoidal_coherence
  symm
  calc (ρ_ (QX ⊗ QW)).inv ≫ (𝟙 (QX ⊗ QW) ⊗ₘ qNormKetTree p) ≫
        ((α_ QX QW (mkQNormObjC (pathTree p))).hom ≫ (QX ◁ pNormBraiding W (pathTree p)) ≫
          (α_ QX (mkQNormObjC (pathTree p)) QW).inv ≫ (pNormMap P ▷ QW) ≫
          (α_ QY (mkQNormObjC (pathTree q)) QW).hom ≫ (QY ◁ pNormBraiding (pathTree q) W) ≫
          (α_ QY QW (mkQNormObjC (pathTree q))).inv) ≫
        (𝟙 (QY ⊗ QW) ⊗ₘ qNormBraTree q) ≫ (ρ_ (QY ⊗ QW)).hom
      = ((ρ_ (QX ⊗ QW)).inv ≫ (𝟙 (QX ⊗ QW) ⊗ₘ qNormKetTree p) ≫
          (α_ QX QW (mkQNormObjC (pathTree p))).hom ≫ (QX ◁ pNormBraiding W (pathTree p)) ≫
          (α_ QX (mkQNormObjC (pathTree p)) QW).inv) ≫ (pNormMap P ▷ QW) ≫
        ((α_ QY (mkQNormObjC (pathTree q)) QW).hom ≫ (QY ◁ pNormBraiding (pathTree q) W) ≫
          (α_ QY QW (mkQNormObjC (pathTree q))).inv ≫
          (𝟙 (QY ⊗ QW) ⊗ₘ qNormBraTree q) ≫ (ρ_ (QY ⊗ QW)).hom) := by simp only [Category.assoc]
    _ = ((ρ_ QX).inv ▷ QW) ≫ ((𝟙 QX ⊗ₘ qNormKetTree p) ▷ QW) ≫ (pNormMap P ▷ QW) ≫
        ((𝟙 QY ⊗ₘ qNormBraTree q) ▷ QW) ≫ ((ρ_ QY).hom ▷ QW) := by
        rw [htop, hbot]; simp only [Category.assoc]
    _ = _ := by simp only [comp_whiskerRight]; rfl

private lemma hasNormForm_tensorHom {X₁ Y₁ X₂ Y₂ : ObjTree}
    {f : mkQNormObjC X₁ ⟶ mkQNormObjC Y₁} {g : mkQNormObjC X₂ ⟶ mkQNormObjC Y₂}
    (hf : HasNormForm f) (hg : HasNormForm g) :
    HasNormForm (X := .tensor X₁ X₂) (Y := .tensor Y₁ Y₂) (f ⊗ₘ g) := by
  rw [tensorHom_def]
  exact hasNormForm_comp (hasNormForm_whiskerRight hf X₂) (hasNormForm_whiskerLeft Y₁ hg)

private lemma hasNormForm_ket (n : ℕ+) :
    HasNormForm (X := .unit) (Y := .of PUnit.unit) (qNormKet n) := by
  rcases n with ⟨k, hk⟩
  induction k with
  | zero => exact False.elim (Nat.lt_irrefl 0 hk)
  | succ m ih =>
    cases m with
    | zero => exact hasNormForm_ket1
    | succ m' =>
      rw [qNormKet_succ ⟨m' + 1, Nat.succ_pos _⟩, ← pNormMap_mu]
      refine hasNormForm_smul _ (hasNormForm_comp (X := .unit) (Y := .tensor .unit .unit)
        (Z := .of PUnit.unit) ?_ (hasNormForm_comp (X := .tensor .unit .unit)
          (Y := .tensor (.of PUnit.unit) (.of PUnit.unit)) (Z := .of PUnit.unit) ?_
          (hasNormForm_ofPath (X := .tensor (.of PUnit.unit) (.of PUnit.unit))
            (Y := .of PUnit.unit) pathMu)))
      · rw [← pNormMap_leftUnitor_inv .unit]; exact hasNormForm_ofPath _
      · exact hasNormForm_tensorHom hasNormForm_ket1 (ih (Nat.succ_pos _))

private lemma hasNormForm_bra (n : ℕ+) :
    HasNormForm (X := .of PUnit.unit) (Y := .unit) (qNormBra n) := by
  rcases n with ⟨k, hk⟩
  induction k with
  | zero => exact False.elim (Nat.lt_irrefl 0 hk)
  | succ m ih =>
    cases m with
    | zero => exact hasNormForm_bra1
    | succ m' =>
      rw [qNormBra_succ ⟨m' + 1, Nat.succ_pos _⟩, ← pNormMap_delta]
      refine hasNormForm_smul _ (hasNormForm_comp (X := .of PUnit.unit)
        (Y := .tensor (.of PUnit.unit) (.of PUnit.unit)) (Z := .unit)
        (hasNormForm_ofPath (X := .of PUnit.unit)
          (Y := .tensor (.of PUnit.unit) (.of PUnit.unit)) pathDelta)
        (hasNormForm_comp (X := .tensor (.of PUnit.unit) (.of PUnit.unit))
          (Y := .tensor .unit .unit) (Z := .unit) ?_ ?_))
      · exact hasNormForm_tensorHom hasNormForm_bra1 (ih (Nat.succ_pos _))
      · rw [← pNormMap_leftUnitor_hom .unit]; exact hasNormForm_ofPath _

private def eraseSigObj : FreeMonoidalCategory qpathSig.Obj → ObjTree
  | .unit => .unit
  | .of _ => .of PUnit.unit
  | .tensor a b => .tensor (eraseSigObj a) (eraseSigObj b)

private lemma mkQNormObjC_eq_raw (X : QPathRaw) :
    mkQNormObjC (eraseSigObj X.as) = toQPathNorm.obj (qpathRawToLin.obj X) := by
  cases X with | mk x =>
  induction x with
  | unit => rfl
  | of u => cases u; rfl
  | tensor a b iha ihb =>
    change mkQNormObjC (eraseSigObj a) ⊗ mkQNormObjC (eraseSigObj b) =
      toQPathNorm.obj (qpathRawToLin.obj ⟨a⟩) ⊗ toQPathNorm.obj (qpathRawToLin.obj ⟨b⟩)
    rw [iha, ihb]

private lemma toQPathNorm_map_raw_whiskerLeft (W : QPathRaw) {A B : QPathRaw} (f : A ⟶ B) :
    toQPathNorm.map (qpathRawToLin.map (W ◁ f)) =
      toQPathNorm.obj (qpathRawToLin.obj W) ◁ toQPathNorm.map (qpathRawToLin.map f) := by
  have h1 : qpathRawToLin.map (W ◁ f) = qpathRawToLin.map (𝟙 W) ⊗ₘ qpathRawToLin.map f := by
    rw [← id_tensorHom]; exact qpathRawToLin_map_tensorHom (𝟙 W) f
  have h2 : toQPathNorm.map (qpathRawToLin.map (W ◁ f)) =
      toQPathNorm.map (qpathRawToLin.map (𝟙 W)) ⊗ₘ toQPathNorm.map (qpathRawToLin.map f) :=
    (congrArg toQPathNorm.map h1).trans (toQPathNorm_map_tensorHom _ _)
  have hid : toQPathNorm.map (qpathRawToLin.map (𝟙 W)) =
      𝟙 (toQPathNorm.obj (qpathRawToLin.obj W)) := by
    rw [qpathRawToLin.map_id, toQPathNorm.map_id]
  rw [h2, hid, id_tensorHom]

private lemma toQPathNorm_map_raw_whiskerRight {A B : QPathRaw} (f : A ⟶ B) (W : QPathRaw) :
    toQPathNorm.map (qpathRawToLin.map (f ▷ W)) =
      toQPathNorm.map (qpathRawToLin.map f) ▷ toQPathNorm.obj (qpathRawToLin.obj W) := by
  have h1 : qpathRawToLin.map (f ▷ W) = qpathRawToLin.map f ⊗ₘ qpathRawToLin.map (𝟙 W) := by
    rw [← tensorHom_id]; exact qpathRawToLin_map_tensorHom f (𝟙 W)
  have h2 : toQPathNorm.map (qpathRawToLin.map (f ▷ W)) =
      toQPathNorm.map (qpathRawToLin.map f) ⊗ₘ toQPathNorm.map (qpathRawToLin.map (𝟙 W)) :=
    (congrArg toQPathNorm.map h1).trans (toQPathNorm_map_tensorHom _ _)
  have hid : toQPathNorm.map (qpathRawToLin.map (𝟙 W)) =
      𝟙 (toQPathNorm.obj (qpathRawToLin.obj W)) := by
    rw [qpathRawToLin.map_id, toQPathNorm.map_id]
  rw [h2, hid, tensorHom_id]

private lemma hasNormForm_raw_coupon_path {X Y : ObjTree} {A B : QPathRaw} (c : A ⟶ B)
    (P : mkPathObjC X ⟶ mkPathObjC Y)
    (hX : mkQNormObjC X = toQPathNorm.obj (qpathRawToLin.obj A))
    (hY : mkQNormObjC Y = toQPathNorm.obj (qpathRawToLin.obj B))
    (h : eqToHom hX ≫ toQPathNorm.map (qpathRawToLin.map c) ≫ eqToHom hY.symm = pNormMap P) :
    HasNormForm (eqToHom hX ≫ toQPathNorm.map (qpathRawToLin.map c) ≫ eqToHom hY.symm) :=
  h ▸ hasNormForm_ofPath P

private lemma qpathRaw_hasNormForm {X Y : QPathRaw} (f : X ⟶ Y) :
    HasNormForm (X := eraseSigObj X.as) (Y := eraseSigObj Y.as)
      (eqToHom (mkQNormObjC_eq_raw X) ≫ toQPathNorm.map (qpathRawToLin.map f) ≫
        eqToHom (mkQNormObjC_eq_raw Y).symm) := by
  refine TauCeti.TensorSignature.FreeMonoidal.Hom.inductionOn f
    (motive := fun {A B} g ↦ HasNormForm (X := eraseSigObj A.as) (Y := eraseSigObj B.as)
      (eqToHom (mkQNormObjC_eq_raw A) ≫ toQPathNorm.map (qpathRawToLin.map g) ≫
        eqToHom (mkQNormObjC_eq_raw B).symm))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro A
    simp only [CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]
    rw [← pNormMap_id]; exact hasNormForm_ofPath _
  · intro A B C
    have h1 : toQPathNorm.map (qpathRawToLin.map (α_ A B C).hom) =
        (α_ (toQPathNorm.obj (qpathRawToLin.obj A)) (toQPathNorm.obj (qpathRawToLin.obj B))
          (toQPathNorm.obj (qpathRawToLin.obj C))).hom :=
      (CategoryTheory.Quotient.associator_hom_obj (r := qpathNormIdeal.rel) _ _ _).symm
    exact hasNormForm_raw_coupon_path _ (α_ _ _ _).hom
      (mkQNormObjC_eq_raw ((A ⊗ B) ⊗ C)) (mkQNormObjC_eq_raw (A ⊗ (B ⊗ C))) (by
        rw [h1]
        exact (eqToHom_assoc_hom (mkQNormObjC_eq_raw A) (mkQNormObjC_eq_raw B)
          (mkQNormObjC_eq_raw C)).trans (pNormMap_associator_hom _ _ _).symm)
  · intro A B C
    have h1 : toQPathNorm.map (qpathRawToLin.map (α_ A B C).inv) =
        (α_ (toQPathNorm.obj (qpathRawToLin.obj A)) (toQPathNorm.obj (qpathRawToLin.obj B))
          (toQPathNorm.obj (qpathRawToLin.obj C))).inv :=
      (CategoryTheory.Quotient.associator_inv_obj (r := qpathNormIdeal.rel) _ _ _).symm
    exact hasNormForm_raw_coupon_path _ (α_ _ _ _).inv
      (mkQNormObjC_eq_raw (A ⊗ (B ⊗ C))) (mkQNormObjC_eq_raw ((A ⊗ B) ⊗ C)) (by
        rw [h1]
        exact (eqToHom_assoc_inv (mkQNormObjC_eq_raw A) (mkQNormObjC_eq_raw B)
          (mkQNormObjC_eq_raw C)).trans (pNormMap_associator_inv _ _ _).symm)
  · intro A
    have h1 : toQPathNorm.map (qpathRawToLin.map (λ_ A).hom) =
        (λ_ (toQPathNorm.obj (qpathRawToLin.obj A))).hom :=
      (CategoryTheory.Quotient.leftUnitor_hom_obj (r := qpathNormIdeal.rel) _).symm
    exact hasNormForm_raw_coupon_path _ (λ_ _).hom
      (mkQNormObjC_eq_raw (𝟙_ QPathRaw ⊗ A)) (mkQNormObjC_eq_raw A) (by
        rw [h1]
        exact (eqToHom_leftUnitor_hom (mkQNormObjC_eq_raw A)).trans
          (pNormMap_leftUnitor_hom _).symm)
  · intro A
    have h1 : toQPathNorm.map (qpathRawToLin.map (λ_ A).inv) =
        (λ_ (toQPathNorm.obj (qpathRawToLin.obj A))).inv :=
      (CategoryTheory.Quotient.leftUnitor_inv_obj (r := qpathNormIdeal.rel) _).symm
    exact hasNormForm_raw_coupon_path _ (λ_ _).inv
      (mkQNormObjC_eq_raw A) (mkQNormObjC_eq_raw (𝟙_ QPathRaw ⊗ A)) (by
        rw [h1]
        exact (eqToHom_leftUnitor_inv (mkQNormObjC_eq_raw A)).trans
          (pNormMap_leftUnitor_inv _).symm)
  · intro A
    have h1 : toQPathNorm.map (qpathRawToLin.map (ρ_ A).hom) =
        (ρ_ (toQPathNorm.obj (qpathRawToLin.obj A))).hom :=
      (CategoryTheory.Quotient.rightUnitor_hom_obj (r := qpathNormIdeal.rel) _).symm
    exact hasNormForm_raw_coupon_path _ (ρ_ _).hom
      (mkQNormObjC_eq_raw (A ⊗ 𝟙_ QPathRaw)) (mkQNormObjC_eq_raw A) (by
        rw [h1]
        exact (eqToHom_rightUnitor_hom (mkQNormObjC_eq_raw A)).trans
          (pNormMap_rightUnitor_hom _).symm)
  · intro A
    have h1 : toQPathNorm.map (qpathRawToLin.map (ρ_ A).inv) =
        (ρ_ (toQPathNorm.obj (qpathRawToLin.obj A))).inv :=
      (CategoryTheory.Quotient.rightUnitor_inv_obj (r := qpathNormIdeal.rel) _).symm
    exact hasNormForm_raw_coupon_path _ (ρ_ _).inv
      (mkQNormObjC_eq_raw A) (mkQNormObjC_eq_raw (A ⊗ 𝟙_ QPathRaw)) (by
        rw [h1]
        exact (eqToHom_rightUnitor_inv (mkQNormObjC_eq_raw A)).trans
          (pNormMap_rightUnitor_inv _).symm)
  · intro g
    cases g with
    | path pg =>
      cases pg with
      | delta =>
        exact hasNormForm_raw_coupon_path _ (X := .of PUnit.unit)
          (Y := .tensor (.of PUnit.unit) (.of PUnit.unit)) pathDelta rfl rfl
          ((eqToHom_id_conj _).trans pNormMap_delta.symm)
      | epsilon =>
        exact hasNormForm_raw_coupon_path _ (X := .of PUnit.unit) (Y := .unit) pathEpsilon rfl rfl
          ((eqToHom_id_conj _).trans pNormMap_epsilon.symm)
      | mu =>
        exact hasNormForm_raw_coupon_path _ (X := .tensor (.of PUnit.unit) (.of PUnit.unit))
          (Y := .of PUnit.unit) pathMu rfl rfl ((eqToHom_id_conj _).trans pNormMap_mu.symm)
      | eta =>
        exact hasNormForm_raw_coupon_path _ (X := .unit) (Y := .of PUnit.unit) pathEta rfl rfl
          ((eqToHom_id_conj _).trans pNormMap_eta.symm)
      | sigma =>
        exact hasNormForm_raw_coupon_path _ (X := .tensor (.of PUnit.unit) (.of PUnit.unit))
          (Y := .tensor (.of PUnit.unit) (.of PUnit.unit)) pathSigma rfl rfl
          ((eqToHom_id_conj _).trans pNormMap_sigma.symm)
      | scalar r =>
        exact hasNormForm_raw_coupon_path _ (X := .of PUnit.unit) (Y := .of PUnit.unit)
          (pathScalar r) rfl rfl ((eqToHom_id_conj _).trans (pNormMap_scalar r).symm)
    | ket n =>
      exact (eqToHom_id_conj (qNormKet n)).symm ▸ hasNormForm_ket n
    | bra n =>
      exact (eqToHom_id_conj (qNormBra n)).symm ▸ hasNormForm_bra n
  · intro A B C f₁ f₂ ih₁ ih₂
    have heq : eqToHom (mkQNormObjC_eq_raw A) ≫
          toQPathNorm.map (qpathRawToLin.map (f₁ ≫ f₂)) ≫ eqToHom (mkQNormObjC_eq_raw C).symm =
        (eqToHom (mkQNormObjC_eq_raw A) ≫ toQPathNorm.map (qpathRawToLin.map f₁) ≫
          eqToHom (mkQNormObjC_eq_raw B).symm) ≫
        (eqToHom (mkQNormObjC_eq_raw B) ≫ toQPathNorm.map (qpathRawToLin.map f₂) ≫
          eqToHom (mkQNormObjC_eq_raw C).symm) := by
      simp only [Functor.map_comp, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp]
    rw [heq]; exact hasNormForm_comp ih₁ ih₂
  · intro W A B f₁ ih₁
    have heq : eqToHom (mkQNormObjC_eq_raw (W ⊗ A)) ≫
          toQPathNorm.map (qpathRawToLin.map (W ◁ f₁)) ≫
          eqToHom (mkQNormObjC_eq_raw (W ⊗ B)).symm =
        mkQNormObjC (eraseSigObj W.as) ◁
          (eqToHom (mkQNormObjC_eq_raw A) ≫ toQPathNorm.map (qpathRawToLin.map f₁) ≫
            eqToHom (mkQNormObjC_eq_raw B).symm) := by
      rw [toQPathNorm_map_raw_whiskerLeft]
      exact eqToHom_whiskerLeft (mkQNormObjC_eq_raw W) (mkQNormObjC_eq_raw A)
        (mkQNormObjC_eq_raw B) _
    change HasNormForm (X := .tensor (eraseSigObj W.as) (eraseSigObj A.as))
      (Y := .tensor (eraseSigObj W.as) (eraseSigObj B.as)) _
    rw [heq]; exact hasNormForm_whiskerLeft (eraseSigObj W.as) ih₁
  · intro A B f₁ W ih₁
    have heq : eqToHom (mkQNormObjC_eq_raw (A ⊗ W)) ≫
          toQPathNorm.map (qpathRawToLin.map (f₁ ▷ W)) ≫
          eqToHom (mkQNormObjC_eq_raw (B ⊗ W)).symm =
        (eqToHom (mkQNormObjC_eq_raw A) ≫ toQPathNorm.map (qpathRawToLin.map f₁) ≫
          eqToHom (mkQNormObjC_eq_raw B).symm) ▷ mkQNormObjC (eraseSigObj W.as) := by
      rw [toQPathNorm_map_raw_whiskerRight]
      exact eqToHom_whiskerRight (mkQNormObjC_eq_raw A) (mkQNormObjC_eq_raw B)
        (mkQNormObjC_eq_raw W) _
    change HasNormForm (X := .tensor (eraseSigObj A.as) (eraseSigObj W.as))
      (Y := .tensor (eraseSigObj B.as) (eraseSigObj W.as)) _
    rw [heq]; exact hasNormForm_whiskerRight ih₁ (eraseSigObj W.as)

/-- **Proposition 4.1 (Normal Form, `main.tex:583-591`)**: every closed diagram
$d : I \to I$ in $\mathbf{QPathRaw}$ reduces in `QPathNorm` (using only the classical `Path`
axioms, symmetry naturality, and the normalisation laws) to a scalar multiple $N_d$ of a weighted
bipartite graph normal form `bipartiteClosedDiagramNorm p q G.weight`. -/
theorem qpath_closed_normal_form (d : 𝟙_ QPathRaw ⟶ 𝟙_ QPathRaw) :
    ∃ (p q : ℕ) (N : ℂ) (G : WeightedBipartiteGraph p q),
      toQPathNorm.map (qpathRawToLin.map d) = N • bipartiteClosedDiagramNorm p q G.weight := by
  have h := qpathRaw_hasNormForm d
  have hsimp : eqToHom (mkQNormObjC_eq_raw (𝟙_ QPathRaw)) ≫
        toQPathNorm.map (qpathRawToLin.map d) ≫
        eqToHom (mkQNormObjC_eq_raw (𝟙_ QPathRaw)).symm =
      toQPathNorm.map (qpathRawToLin.map d) :=
    (Category.id_comp _).trans (Category.comp_id _)
  change HasNormForm (X := .unit) (Y := .unit) _ at h
  rw [hsimp] at h
  obtain ⟨p, q, N, P, hd⟩ := h
  let P' : pathObj p ⟶ pathObj q :=
    eqToHom (mkPathObjC_pathTree p).symm ≫ (λ_ (mkPathObjC (pathTree p))).inv ≫ P ≫
      (λ_ (mkPathObjC (pathTree q))).hom ≫ eqToHom (mkPathObjC_pathTree q)
  let M : Matrix (Fin p) (Fin q) ℂ :=
    (eqToHom (pathInterp_obj_pathObj p).symm ≫ pathInterp.map P' ≫
      eqToHom (pathInterp_obj_pathObj q)).toMatrix
  have hP' : P' = matrixDiag p q M := by
    apply pathInterp_faithful.map_injective
    have hm := pathInterp_matrixDiag p q M
    have h1 : pathInterp.map (matrixDiag p q M) =
        eqToHom (pathInterp_obj_pathObj p) ≫
          (⟨M⟩ : MatPlus.mk p ⟶ MatPlus.mk q) ≫
          eqToHom (pathInterp_obj_pathObj q).symm := by
      simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp, Category.comp_id] using
        congrArg (fun f ↦ eqToHom (pathInterp_obj_pathObj p) ≫ f ≫
          eqToHom (pathInterp_obj_pathObj q).symm) hm
    rw [h1, (MatPlus.hom_ext rfl : (⟨M⟩ : MatPlus.mk p ⟶ MatPlus.mk q) =
      eqToHom (pathInterp_obj_pathObj p).symm ≫ pathInterp.map P' ≫
        eqToHom (pathInterp_obj_pathObj q))]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id]
  have hP : P = (λ_ (mkPathObjC (pathTree p))).hom ≫ eqToHom (mkPathObjC_pathTree p) ≫
      matrixDiag p q M ≫ eqToHom (mkPathObjC_pathTree q).symm ≫
      (λ_ (mkPathObjC (pathTree q))).inv := by
    rw [← hP']
    simp only [P', Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
  refine ⟨p, q, N, ⟨M⟩, ?_⟩
  rw [hd, hP]
  congr 1
  unfold bipartiteClosedDiagramNorm
  have hPmap : pNormMap (X := .tensor .unit (pathTree p)) (Y := .tensor .unit (pathTree q))
        ((λ_ (mkPathObjC (pathTree p))).hom ≫
          (eqToHom (mkPathObjC_pathTree p) ≫ matrixDiag p q M ≫
            eqToHom (mkPathObjC_pathTree q).symm) ≫
          (λ_ (mkPathObjC (pathTree q))).inv) =
      (λ_ (mkQNormObjC (pathTree p))).hom ≫
        pNormMap (X := pathTree p) (Y := pathTree q)
          (eqToHom (mkPathObjC_pathTree p) ≫ matrixDiag p q M ≫
            eqToHom (mkPathObjC_pathTree q).symm) ≫
        (λ_ (mkQNormObjC (pathTree q))).inv := by
    rw [pNormMap_comp (Y := pathTree p), pNormMap_comp (Y := pathTree q),
      pNormMap_leftUnitor_hom, pNormMap_leftUnitor_inv]
  have hPassoc : ((λ_ (mkPathObjC (pathTree p))).hom ≫ eqToHom (mkPathObjC_pathTree p) ≫
        matrixDiag p q M ≫ eqToHom (mkPathObjC_pathTree q).symm ≫
        (λ_ (mkPathObjC (pathTree q))).inv) =
      (λ_ (mkPathObjC (pathTree p))).hom ≫
        (eqToHom (mkPathObjC_pathTree p) ≫ matrixDiag p q M ≫
          eqToHom (mkPathObjC_pathTree q).symm) ≫
        (λ_ (mkPathObjC (pathTree q))).inv := by simp only [Category.assoc]
  rw [hPassoc, hPmap]
  have hL : (ρ_ (𝟙_ QPathNorm)).inv ≫ (𝟙 (𝟙_ QPathNorm) ⊗ₘ qNormKetTree p) ≫
        (λ_ (mkQNormObjC (pathTree p))).hom = qNormKetTree p := by
    rw [id_tensorHom, leftUnitor_naturality, ← Category.assoc]
    have hcoh : (ρ_ (𝟙_ QPathNorm)).inv ≫ (λ_ (𝟙_ QPathNorm)).hom = 𝟙 (𝟙_ QPathNorm) := by
      monoidal_coherence
    rw [hcoh, Category.id_comp]
  have hR : (λ_ (mkQNormObjC (pathTree q))).inv ≫ (𝟙 (𝟙_ QPathNorm) ⊗ₘ qNormBraTree q) ≫
        (ρ_ (𝟙_ QPathNorm)).hom = qNormBraTree q := by
    rw [id_tensorHom, ← Category.assoc, ← leftUnitor_inv_naturality, Category.assoc]
    have hcoh : (λ_ (𝟙_ QPathNorm)).inv ≫ (ρ_ (𝟙_ QPathNorm)).hom = 𝟙 (𝟙_ QPathNorm) := by
      monoidal_coherence
    rw [hcoh, Category.comp_id]
  have hMmap : pNormMap (X := pathTree p) (Y := pathTree q)
        (eqToHom (mkPathObjC_pathTree p) ≫ matrixDiag p q M ≫
          eqToHom (mkPathObjC_pathTree q).symm) =
      eqToHom (mkQNormObjC_pathTree p) ≫ eqToHom (qNormObj_eq p) ≫
        pathToQPathNorm.map (matrixDiag p q M) ≫ eqToHom (qNormObj_eq q).symm ≫
        eqToHom (mkQNormObjC_pathTree q).symm := by
    unfold pNormMap
    simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  dsimp only [mkQNormObjC]
  calc (ρ_ (𝟙_ QPathNorm)).inv ≫ (𝟙 (𝟙_ QPathNorm) ⊗ₘ qNormKetTree p) ≫
        ((λ_ (mkQNormObjC (pathTree p))).hom ≫
          pNormMap (X := pathTree p) (Y := pathTree q)
            (eqToHom (mkPathObjC_pathTree p) ≫ matrixDiag p q M ≫
              eqToHom (mkPathObjC_pathTree q).symm) ≫
          (λ_ (mkQNormObjC (pathTree q))).inv) ≫
        (𝟙 (𝟙_ QPathNorm) ⊗ₘ qNormBraTree q) ≫ (ρ_ (𝟙_ QPathNorm)).hom
      = ((ρ_ (𝟙_ QPathNorm)).inv ≫ (𝟙 (𝟙_ QPathNorm) ⊗ₘ qNormKetTree p) ≫
          (λ_ (mkQNormObjC (pathTree p))).hom) ≫
        pNormMap (X := pathTree p) (Y := pathTree q)
          (eqToHom (mkPathObjC_pathTree p) ≫ matrixDiag p q M ≫
            eqToHom (mkPathObjC_pathTree q).symm) ≫
        ((λ_ (mkQNormObjC (pathTree q))).inv ≫ (𝟙 (𝟙_ QPathNorm) ⊗ₘ qNormBraTree q) ≫
          (ρ_ (𝟙_ QPathNorm)).hom) := by simp only [Category.assoc]
    _ = qNormKetTree p ≫ pNormMap (X := pathTree p) (Y := pathTree q)
          (eqToHom (mkPathObjC_pathTree p) ≫ matrixDiag p q M ≫
            eqToHom (mkPathObjC_pathTree q).symm) ≫ qNormBraTree q := by rw [hL, hR]
    _ = _ := by
        rw [hMmap]
        simp only [Category.assoc]
        rw [← Category.assoc (qNormKetTree p), qNormKetTree_eq, qNormBraTree_eq]

end

end Papers.arxiv_2204_12985

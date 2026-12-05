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

public import Papers.arxiv_2204_12985.QPathNormalForm

import Mathlib.Tactic.CategoryTheory.Coherence
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import PaperLib.LinearAlgebra.Matrix.PermanentInequality
import TauCeti.LinearAlgebra.Matrix.Permanent

/-!
# Completeness of $\mathbf{QPath}$ for Closed Diagrams (Section 4, Theorem 4.1 & Example 4.3)

This module proves Theorem 4.1 (Completeness of $\mathbf{QPath}$ for Closed Diagrams) and
Example 4.3 from Section 4 of de Felice and Coecke
(`main.tex`, lines 601–643):

1. Every normal-form closed bipartite diagram `bipartiteClosedDiagram p q M` evaluates
   algebraically inside $\mathbf{QPath}$ (by diagrammatic Laplace expansion along the last input
   mode) to `perfectMatchingWeightSum ⟨M⟩ • 𝟙 (𝟙_ QPath)` (`bipartiteClosedDiagram_eq`), proving
   Equation `\ref{eq-perfect-matchings}` (`qpath_bipartiteClosed_eq_perfectMatchingWeightSum`,
   `qpath_closed_perfect_matching_formula`).
2. Combining Proposition 4.1 (`qpath_closed_normal_form`) with `bipartiteClosedDiagram_eq`, every
   closed diagram $d : I \to I$ in $\mathbf{QPath}$ reduces inside $\mathbf{QPath}$ to
   `qpathBosonicScalar d • 𝟙 (𝟙_ QPath)` (`qpath_closed_eq_scalar`), establishing **Theorem 4.1**
   (`qpath_closed_complete`).
3. **Example 4.3** (`qpath_three_photon_example`, `qpath_three_photon_example_scalar`,
   `qpath_three_photon_witness`): explicit evaluation of a 3-photon closed diagram via
   `PaperLib.Matrix.permanent_fin_three`.

## Main definitions

* `Papers.arxiv_2204_12985.qObj`, `qKetN`, `qBraN`: $k$-mode objects and
  $\ket{1}^{\otimes p}$, $\bra{1}^{\otimes q}$ in $\mathbf{QPath}$.
* `Papers.arxiv_2204_12985.bipartiteClosedDiagram`: normal-form closed bipartite diagram
  $\ket{1}^{\otimes p} \mathbin{;} \mathrm{matrixDiag}(p, q, M) \mathbin{;} \bra{1}^{\otimes q}$
  in $\mathbf{QPath}$.

## Main results

* `Papers.arxiv_2204_12985.bipartiteClosedDiagram_eq`: diagrammatic permanent evaluation in
  $\mathbf{QPath}$.
* `Papers.arxiv_2204_12985.qpath_bipartiteClosed_eq_perfectMatchingWeightSum`,
  `Papers.arxiv_2204_12985.qpath_closed_perfect_matching_formula` (`main.tex:603-610`):
  perfect-matching evaluation formula `\ref{eq-perfect-matchings}`.
* `Papers.arxiv_2204_12985.qpath_closed_eq_scalar`: scalar normal form for closed diagrams in
  $\mathbf{QPath}$.
* `Papers.arxiv_2204_12985.qpath_closed_complete` (**Theorem 4.1**, `main.tex:603-611`):
  completeness of $\mathbf{QPath}$ for closed diagrams.
* `Papers.arxiv_2204_12985.qpath_three_photon_example` (**Example 4.3**, `main.tex:632-643`):
  explicit 3-photon diagram evaluation and witness.

## References

* Giovanni de Felice, Bob Coecke, *Quantum Linear Optics via String Diagrams*, QPL 2022,
  arXiv:2204.12985, DOI:10.4204/EPTCS.394.6.
-/

open CategoryTheory MonoidalCategory BraidedCategory
open scoped Matrix

namespace Papers.arxiv_2204_12985

public section

/-- The $k$-mode object $a^{\otimes k}$ in $\mathbf{QPath}$. -/
noncomputable abbrev qObj : ℕ → QPath
  | 0 => 𝟙_ QPath
  | k + 1 => qObj k ⊗ qpathMode

/-- Identification of `qObj k` with `pathToQPath.obj (pathObj k)`. -/
theorem qObj_eq (k : ℕ) : qObj k = pathToQPath.obj (pathObj k) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (· ⊗ qpathMode) ih

/-- The $p$-photon single-mode state $\ket{1}^{\otimes p} : I \to a^{\otimes p}$ in
$\mathbf{QPath}$. -/
@[expose] noncomputable def qKetN : (p : ℕ) → (𝟙_ QPath ⟶ qObj p)
  | 0 => 𝟙 (𝟙_ QPath)
  | p + 1 => (λ_ (𝟙_ QPath)).inv ≫ (qKetN p ⊗ₘ qKet 1)

/-- The $q$-photon single-mode effect $\bra{1}^{\otimes q} : a^{\otimes q} \to I$ in
$\mathbf{QPath}$. -/
@[expose] noncomputable def qBraN : (q : ℕ) → (qObj q ⟶ 𝟙_ QPath)
  | 0 => 𝟙 (𝟙_ QPath)
  | q + 1 => (qBraN q ⊗ₘ qBra 1) ≫ (λ_ (𝟙_ QPath)).hom

/-- Normal-form closed bipartite diagram $\ket{1}^{\otimes p} \mathbin{;} \mathrm{matrixDiag}(M)
\mathbin{;} \bra{1}^{\otimes q}$ in $\mathbf{QPath}$ (`main.tex:574-610`). -/
@[expose] noncomputable def bipartiteClosedDiagram (p q : ℕ) (M : Matrix (Fin p) (Fin q) ℂ) :
    𝟙_ QPath ⟶ 𝟙_ QPath :=
  qKetN p ≫ eqToHom (qObj_eq p) ≫ pathToQPath.map (matrixDiag p q M) ≫
    eqToHom (qObj_eq q).symm ≫ qBraN q

private lemma eqToHom_tensor_id {C : Type*} [Category C] [MonoidalCategory C]
    {A A' B : C} (hA : A = A') :
    eqToHom (congrArg (· ⊗ B) hA) = eqToHom hA ⊗ₘ 𝟙 B := by subst hA; simp

private lemma eqToHom_rightUnitor_hom {C : Type*} [Category C] [MonoidalCategory C]
    {A A' : C} (hA : A = A') :
    eqToHom (congrArg (· ⊗ 𝟙_ C) hA) ≫ (ρ_ A').hom ≫ eqToHom hA.symm =
      (ρ_ A).hom := by subst hA; simp

private lemma eqToHom_id_conj {C : Type*} [Category C] {A B : C} (f : A ⟶ B) :
    eqToHom (rfl : A = A) ≫ f ≫ eqToHom (rfl : B = B) = f := by simp

private lemma qpathNormToQPath_qNormObj (k : ℕ) : qpathNormToQPath.obj (qNormObj k) = qObj k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (· ⊗ qpathMode) ih

private lemma eqToHom_qNormObj_succ (k : ℕ) :
    eqToHom (qpathNormToQPath_qNormObj (k + 1)) =
      (eqToHom (qpathNormToQPath_qNormObj k) ⊗ₘ 𝟙 qpathMode :
        qpathNormToQPath.obj (qNormObj (k + 1)) ⟶ qObj (k + 1)) :=
  eqToHom_tensor_id (qpathNormToQPath_qNormObj k)

private lemma eqToHom_qNormObj_succ_symm (k : ℕ) :
    eqToHom (qpathNormToQPath_qNormObj (k + 1)).symm =
      (eqToHom (qpathNormToQPath_qNormObj k).symm ⊗ₘ 𝟙 qpathMode :
        qObj (k + 1) ⟶ qpathNormToQPath.obj (qNormObj (k + 1))) :=
  eqToHom_tensor_id (qpathNormToQPath_qNormObj k).symm

private lemma eqToHom_qObj_succ (k : ℕ) :
    eqToHom (qObj_eq (k + 1)) =
      (eqToHom (qObj_eq k) ⊗ₘ 𝟙 qpathMode :
        qObj (k + 1) ⟶ pathToQPath.obj (pathObj (k + 1))) :=
  eqToHom_tensor_id (qObj_eq k)

private lemma eqToHom_qObj_succ_symm (k : ℕ) :
    eqToHom (qObj_eq (k + 1)).symm =
      (eqToHom (qObj_eq k).symm ⊗ₘ 𝟙 qpathMode :
        pathToQPath.obj (pathObj (k + 1)) ⟶ qObj (k + 1)) :=
  eqToHom_tensor_id (qObj_eq k).symm

private lemma qpathNormToQPath_map_smul {X Y : QPathNorm} (c : ℂ) (f : X ⟶ Y) :
    qpathNormToQPath.map (c • f) = c • qpathNormToQPath.map f := by
  obtain ⟨fl, rfl⟩ := toQPathNorm.map_surjective f
  have h1 : c • toQPathNorm.map fl = toQPathNorm.map (c • fl) := (Functor.map_smul _ _ _).symm
  rw [h1]
  exact Functor.map_smul toQPath c fl

private lemma qpathNormToQPath_map_tensorHom {X₁ Y₁ X₂ Y₂ : QPathNorm}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    qpathNormToQPath.map (f ⊗ₘ g) = qpathNormToQPath.map f ⊗ₘ qpathNormToQPath.map g := by
  obtain ⟨fl, rfl⟩ := toQPathNorm.map_surjective f
  obtain ⟨gl, rfl⟩ := toQPathNorm.map_surjective g
  have h1 : toQPathNorm.map fl ⊗ₘ toQPathNorm.map gl = toQPathNorm.map (fl ⊗ₘ gl) :=
    CategoryTheory.Quotient.map_tensorHom_map (r := qpathNormIdeal.rel) fl gl
  rw [h1]
  exact (CategoryTheory.Quotient.map_tensorHom_map (r := qpathIdeal.rel) fl gl).symm

private lemma qpathNormToQPath_map_leftUnitor_hom (X : QPathNorm) :
    qpathNormToQPath.map (λ_ X).hom = (λ_ (qpathNormToQPath.obj X)).hom := by
  cases X with | mk Xl =>
  change qpathNormToQPath.map (λ_ (toQPathNorm.obj Xl)).hom = _
  rw [CategoryTheory.Quotient.leftUnitor_hom_obj (r := qpathNormIdeal.rel) Xl]
  exact (CategoryTheory.Quotient.leftUnitor_hom_obj (r := qpathIdeal.rel) Xl).symm

private lemma qpathNormToQPath_map_leftUnitor_inv (X : QPathNorm) :
    qpathNormToQPath.map (λ_ X).inv = (λ_ (qpathNormToQPath.obj X)).inv := by
  cases X with | mk Xl =>
  change qpathNormToQPath.map (λ_ (toQPathNorm.obj Xl)).inv = _
  rw [CategoryTheory.Quotient.leftUnitor_inv_obj (r := qpathNormIdeal.rel) Xl]
  exact (CategoryTheory.Quotient.leftUnitor_inv_obj (r := qpathIdeal.rel) Xl).symm

private lemma qpathNormToQPath_qNormKet1 : qpathNormToQPath.map (qNormKet 1) = qKet 1 := rfl
private lemma qpathNormToQPath_qNormBra1 : qpathNormToQPath.map (qNormBra 1) = qBra 1 := rfl

private lemma qpathNormToQPath_qNormKetN (p : ℕ) :
    qpathNormToQPath.map (qNormKetN p) ≫ eqToHom (qpathNormToQPath_qNormObj p) = qKetN p := by
  induction p with
  | zero =>
    change qpathNormToQPath.map (𝟙 (𝟙_ QPathNorm)) ≫ eqToHom rfl = 𝟙 (𝟙_ QPath)
    rw [CategoryTheory.Functor.map_id, Category.id_comp]; rfl
  | succ p ih =>
    change qpathNormToQPath.map ((λ_ (𝟙_ QPathNorm)).inv ≫ (qNormKetN p ⊗ₘ qNormKet 1)) ≫
        eqToHom (qpathNormToQPath_qNormObj (p + 1)) =
      (λ_ (𝟙_ QPath)).inv ≫ (qKetN p ⊗ₘ qKet 1)
    rw [Functor.map_comp, qpathNormToQPath_map_tensorHom, qpathNormToQPath_map_leftUnitor_inv,
      Category.assoc, eqToHom_qNormObj_succ, tensorHom_comp_tensorHom, ih,
      qpathNormToQPath_qNormKet1]
    change (λ_ (𝟙_ QPath)).inv ≫ (qKetN p ⊗ₘ qKet 1 ≫ 𝟙 qpathMode) = _
    rw [Category.comp_id]

private lemma qpathNormToQPath_qNormBraN (q : ℕ) :
    eqToHom (qpathNormToQPath_qNormObj q).symm ≫ qpathNormToQPath.map (qNormBraN q) = qBraN q := by
  induction q with
  | zero =>
    change eqToHom rfl ≫ qpathNormToQPath.map (𝟙 (𝟙_ QPathNorm)) = 𝟙 (𝟙_ QPath)
    rw [CategoryTheory.Functor.map_id, Category.comp_id]; rfl
  | succ q ih =>
    change eqToHom (qpathNormToQPath_qNormObj (q + 1)).symm ≫
        qpathNormToQPath.map ((qNormBraN q ⊗ₘ qNormBra 1) ≫ (λ_ (𝟙_ QPathNorm)).hom) =
      (qBraN q ⊗ₘ qBra 1) ≫ (λ_ (𝟙_ QPath)).hom
    rw [Functor.map_comp, qpathNormToQPath_map_tensorHom, qpathNormToQPath_map_leftUnitor_hom,
      eqToHom_qNormObj_succ_symm, tensorHom_comp_tensorHom_assoc, ih,
      qpathNormToQPath_qNormBra1]
    change (qBraN q ⊗ₘ 𝟙 qpathMode ≫ qBra 1) ≫ (λ_ (𝟙_ QPath)).hom = _
    rw [Category.id_comp]

private lemma qpathNormToQPath_bipartiteClosedDiagramNorm (p q : ℕ) (M : Matrix (Fin p) (Fin q) ℂ) :
    qpathNormToQPath.map (bipartiteClosedDiagramNorm p q M) = bipartiteClosedDiagram p q M := by
  unfold bipartiteClosedDiagram
  change qpathNormToQPath.map (qNormKetN p ≫ eqToHom (qNormObj_eq p) ≫
      pathToQPathNorm.map (matrixDiag p q M) ≫ eqToHom (qNormObj_eq q).symm ≫ qNormBraN q) = _
  simp only [Functor.map_comp, eqToHom_map]
  rw [← qpathNormToQPath_qNormKetN p, ← qpathNormToQPath_qNormBraN q]
  simp only [Category.assoc, eqToHom_trans_assoc]; rfl

private lemma qpathRawToLin_map_tensorHom' {X₁ Y₁ X₂ Y₂ : QPathRaw}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    qpathRawToLin.map (f ⊗ₘ g) = qpathRawToLin.map f ⊗ₘ qpathRawToLin.map g :=
  qpathRawToLin_map_tensorHom f g

private lemma pathToQPath_map_tensorHom {X₁ Y₁ X₂ Y₂ : Path} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    pathToQPath.map (f ⊗ₘ g) = pathToQPath.map f ⊗ₘ pathToQPath.map g := by
  obtain ⟨fr, rfl⟩ := toPath.map_surjective f
  obtain ⟨gr, rfl⟩ := toPath.map_surjective g
  rw [CategoryTheory.Quotient.map_tensorHom_map fr gr]
  have h2 : pathRawToQPathRaw.map (fr ⊗ₘ gr) =
      pathRawToQPathRaw.map fr ⊗ₘ pathRawToQPathRaw.map gr :=
    TauCeti.TensorSignature.FreeMonoidal.lift_map_tensorHom (S := pathSig) (D := QPathRaw)
      (fun _ ↦ qpathRawMode) pathRawToQPathRawCoupon fr gr
  exact (congrArg (fun k ↦ toQPath.map (qpathRawToLin.map k)) h2).trans
    ((congrArg toQPath.map (qpathRawToLin_map_tensorHom' _ _)).trans
      (CategoryTheory.Quotient.map_tensorHom_map (r := qpathIdeal.rel) _ _).symm)

private lemma pathToQPath_map_whiskerLeft (X : Path) {Y₁ Y₂ : Path} (f : Y₁ ⟶ Y₂) :
    pathToQPath.map (X ◁ f) = pathToQPath.obj X ◁ pathToQPath.map f := by
  have h : pathToQPath.map (X ◁ f) = pathToQPath.map (𝟙 X) ⊗ₘ pathToQPath.map f := by
    rw [← id_tensorHom]; exact pathToQPath_map_tensorHom (𝟙 X) f
  exact h.trans (by rw [pathToQPath.map_id, id_tensorHom])

private lemma pathToQPath_map_whiskerRight {X₁ X₂ : Path} (f : X₁ ⟶ X₂) (Y : Path) :
    pathToQPath.map (f ▷ Y) = pathToQPath.map f ▷ pathToQPath.obj Y := by
  have h : pathToQPath.map (f ▷ Y) = pathToQPath.map f ⊗ₘ pathToQPath.map (𝟙 Y) := by
    rw [← tensorHom_id]; exact pathToQPath_map_tensorHom f (𝟙 Y)
  exact h.trans (by rw [pathToQPath.map_id, tensorHom_id])

private lemma pathToQPath_map_associator_hom (X Y Z : Path) :
    pathToQPath.map (α_ X Y Z).hom =
      (α_ (pathToQPath.obj X) (pathToQPath.obj Y) (pathToQPath.obj Z)).hom := by
  cases X with | mk Xr => cases Y with | mk Yr => cases Z with | mk Zr =>
  change pathToQPath.map (α_ (toPath.obj Xr) (toPath.obj Yr) (toPath.obj Zr)).hom = _
  rw [CategoryTheory.Quotient.associator_hom_obj Xr Yr Zr]
  have h1 : pathRawToQPathRaw.map (α_ Xr Yr Zr).hom =
      (α_ (pathRawToQPathRaw.obj Xr) (pathRawToQPathRaw.obj Yr)
        (pathRawToQPathRaw.obj Zr)).hom :=
    TauCeti.TensorSignature.FreeMonoidal.lift_map_associator_hom (S := pathSig) (D := QPathRaw)
      (fun _ ↦ qpathRawMode) pathRawToQPathRawCoupon Xr Yr Zr
  exact (congrArg (fun k ↦ toQPath.map (qpathRawToLin.map k)) h1).trans
    (CategoryTheory.Quotient.associator_hom_obj (r := qpathIdeal.rel) _ _ _).symm

private lemma pathToQPath_map_associator_inv (X Y Z : Path) :
    pathToQPath.map (α_ X Y Z).inv =
      (α_ (pathToQPath.obj X) (pathToQPath.obj Y) (pathToQPath.obj Z)).inv := by
  cases X with | mk Xr => cases Y with | mk Yr => cases Z with | mk Zr =>
  change pathToQPath.map (α_ (toPath.obj Xr) (toPath.obj Yr) (toPath.obj Zr)).inv = _
  rw [CategoryTheory.Quotient.associator_inv_obj Xr Yr Zr]
  have h1 : pathRawToQPathRaw.map (α_ Xr Yr Zr).inv =
      (α_ (pathRawToQPathRaw.obj Xr) (pathRawToQPathRaw.obj Yr)
        (pathRawToQPathRaw.obj Zr)).inv :=
    TauCeti.TensorSignature.FreeMonoidal.lift_map_associator_inv (S := pathSig) (D := QPathRaw)
      (fun _ ↦ qpathRawMode) pathRawToQPathRawCoupon Xr Yr Zr
  exact (congrArg (fun k ↦ toQPath.map (qpathRawToLin.map k)) h1).trans
    (CategoryTheory.Quotient.associator_inv_obj (r := qpathIdeal.rel) _ _ _).symm

private lemma pathToQPath_map_leftUnitor_hom (X : Path) :
    pathToQPath.map (λ_ X).hom = (λ_ (pathToQPath.obj X)).hom := by
  cases X with | mk Xr =>
  change pathToQPath.map (λ_ (toPath.obj Xr)).hom = _
  rw [CategoryTheory.Quotient.leftUnitor_hom_obj Xr]
  have h1 : pathRawToQPathRaw.map (λ_ Xr).hom = (λ_ (pathRawToQPathRaw.obj Xr)).hom :=
    TauCeti.TensorSignature.FreeMonoidal.lift_map_leftUnitor_hom (S := pathSig) (D := QPathRaw)
      (fun _ ↦ qpathRawMode) pathRawToQPathRawCoupon Xr
  exact (congrArg (fun k ↦ toQPath.map (qpathRawToLin.map k)) h1).trans
    (CategoryTheory.Quotient.leftUnitor_hom_obj (r := qpathIdeal.rel) _).symm

private lemma pathToQPath_map_leftUnitor_inv (X : Path) :
    pathToQPath.map (λ_ X).inv = (λ_ (pathToQPath.obj X)).inv := by
  cases X with | mk Xr =>
  change pathToQPath.map (λ_ (toPath.obj Xr)).inv = _
  rw [CategoryTheory.Quotient.leftUnitor_inv_obj Xr]
  have h1 : pathRawToQPathRaw.map (λ_ Xr).inv = (λ_ (pathRawToQPathRaw.obj Xr)).inv :=
    TauCeti.TensorSignature.FreeMonoidal.lift_map_leftUnitor_inv (S := pathSig) (D := QPathRaw)
      (fun _ ↦ qpathRawMode) pathRawToQPathRawCoupon Xr
  exact (congrArg (fun k ↦ toQPath.map (qpathRawToLin.map k)) h1).trans
    (CategoryTheory.Quotient.leftUnitor_inv_obj (r := qpathIdeal.rel) _).symm

private lemma pathToQPath_map_rightUnitor_hom (X : Path) :
    pathToQPath.map (ρ_ X).hom = (ρ_ (pathToQPath.obj X)).hom := by
  cases X with | mk Xr =>
  change pathToQPath.map (ρ_ (toPath.obj Xr)).hom = _
  rw [CategoryTheory.Quotient.rightUnitor_hom_obj Xr]
  have h1 : pathRawToQPathRaw.map (ρ_ Xr).hom = (ρ_ (pathRawToQPathRaw.obj Xr)).hom :=
    TauCeti.TensorSignature.FreeMonoidal.lift_map_rightUnitor_hom (S := pathSig) (D := QPathRaw)
      (fun _ ↦ qpathRawMode) pathRawToQPathRawCoupon Xr
  exact (congrArg (fun k ↦ toQPath.map (qpathRawToLin.map k)) h1).trans
    (CategoryTheory.Quotient.rightUnitor_hom_obj (r := qpathIdeal.rel) _).symm

private noncomputable def qPathMap {m n : ℕ} (P : pathObj m ⟶ pathObj n) : qObj m ⟶ qObj n :=
  eqToHom (qObj_eq m) ≫ pathToQPath.map P ≫ eqToHom (qObj_eq n).symm

private lemma qPathMap_comp {m n k : ℕ} (P : pathObj m ⟶ pathObj n) (Q : pathObj n ⟶ pathObj k) :
    qPathMap (P ≫ Q) = qPathMap P ≫ qPathMap Q := by
  unfold qPathMap
  simp only [Functor.map_comp, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

private lemma bipartiteClosedDiagram_eq_qPathMap (p q : ℕ) (M : Matrix (Fin p) (Fin q) ℂ) :
    bipartiteClosedDiagram p q M = qKetN p ≫ qPathMap (matrixDiag p q M) ≫ qBraN q := by
  unfold bipartiteClosedDiagram qPathMap; simp only [Category.assoc]

private noncomputable def qEtaN (k : ℕ) : 𝟙_ QPath ⟶ qObj k :=
  (pathToQPath.map (pathEtaN k) : 𝟙_ QPath ⟶ pathToQPath.obj (pathObj k)) ≫
    eqToHom (qObj_eq k).symm

private lemma qEtaN_eq_qPathMap (k : ℕ) :
    qPathMap (m := 0) (n := k) (pathEtaN k) = qEtaN k := by
  unfold qPathMap qEtaN
  exact (Category.id_comp (f := (pathToQPath.map (pathEtaN k) :
    𝟙_ QPath ⟶ pathToQPath.obj (pathObj k)) ≫ eqToHom (qObj_eq k).symm))

private lemma qEtaN_zero : qEtaN 0 = 𝟙 (𝟙_ QPath) := by
  unfold qEtaN
  let f : 𝟙_ QPath ⟶ 𝟙_ QPath := pathToQPath.map (pathEtaN 0)
  have hf : f = 𝟙 (𝟙_ QPath) := pathToQPath.map_id (𝟙_ Path)
  change f ≫ 𝟙 (𝟙_ QPath) = 𝟙 (𝟙_ QPath)
  rw [hf, Category.comp_id]

private lemma qEtaN_succ (k : ℕ) :
    qEtaN (k + 1) = (λ_ (𝟙_ QPath)).inv ≫ (qEtaN k ⊗ₘ qEta) := by
  unfold qEtaN
  let eK : 𝟙_ QPath ⟶ pathToQPath.obj (pathObj k) := pathToQPath.map (pathEtaN k)
  let f : 𝟙_ QPath ⟶ pathToQPath.obj (pathObj k) ⊗ qpathMode :=
    pathToQPath.map (pathEtaN (k + 1))
  have hmap : f = (λ_ (𝟙_ QPath)).inv ≫ (eK ⊗ₘ qEta) := by
    change pathToQPath.map ((λ_ (𝟙_ Path)).inv ≫ (pathEtaN k ⊗ₘ pathEta)) = _
    rw [Functor.map_comp, pathToQPath_map_leftUnitor_inv, pathToQPath_map_tensorHom,
      pathToQPath_eta]; rfl
  have hstep : f ≫ (eqToHom (qObj_eq k).symm ⊗ₘ 𝟙 qpathMode) =
      (λ_ (𝟙_ QPath)).inv ≫ ((eK ≫ eqToHom (qObj_eq k).symm) ⊗ₘ qEta) := by
    rw [hmap, Category.assoc, tensorHom_comp_tensorHom, Category.comp_id]
  rw [eqToHom_qObj_succ_symm k]
  exact hstep

private lemma qEtaN_comp_qBraN_succ (q : ℕ) : qEtaN (q + 1) ≫ qBraN (q + 1) = 0 := by
  rw [qEtaN_succ]
  dsimp only [qBraN]
  rw [Category.assoc, tensorHom_comp_tensorHom_assoc, qEta_bra_one, qpath_tensor_zero,
    Limits.zero_comp, Limits.comp_zero]

private noncomputable def qBasisKet : (k : ℕ) → Fin k → (𝟙_ QPath ⟶ qObj k)
  | 0, j => Fin.elim0 j
  | k + 1, j => Fin.lastCases
      ((λ_ (𝟙_ QPath)).inv ≫ (qEtaN k ⊗ₘ qKet 1))
      (fun i ↦ (λ_ (𝟙_ QPath)).inv ≫ (qBasisKet k i ⊗ₘ qEta)) j

private lemma qBasisKet_succ_last (k : ℕ) :
    qBasisKet (k + 1) (Fin.last k) = (λ_ (𝟙_ QPath)).inv ≫ (qEtaN k ⊗ₘ qKet 1) := by
  dsimp only [qBasisKet]; simp only [Fin.lastCases_last]

private lemma qBasisKet_succ_castSucc (k : ℕ) (i : Fin k) :
    qBasisKet (k + 1) i.castSucc = (λ_ (𝟙_ QPath)).inv ≫ (qBasisKet k i ⊗ₘ qEta) := by
  dsimp only [qBasisKet]; simp only [Fin.lastCases_castSucc]

private lemma qpath_sum_tensor {ι : Type*} (s : Finset ι) {X₁ Y₁ X₂ Y₂ : QPath}
    (f : ι → (X₁ ⟶ Y₁)) (g : X₂ ⟶ Y₂) :
    (∑ i ∈ s, f i) ⊗ₘ g = ∑ i ∈ s, (f i ⊗ₘ g) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, qpath_zero_tensor]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, qpath_add_tensor, ih]

private lemma qpath_tensor_sum {ι : Type*} (s : Finset ι) {X₁ Y₁ X₂ Y₂ : QPath}
    (f : X₁ ⟶ Y₁) (g : ι → (X₂ ⟶ Y₂)) :
    f ⊗ₘ (∑ i ∈ s, g i) = ∑ i ∈ s, (f ⊗ₘ g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, qpath_tensor_zero]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, qpath_tensor_add, ih]

private lemma pathEta_comp_rowDiag_eq (k : ℕ) (v : Fin k → ℂ) :
    pathEta ≫ rowDiag k v = pathEtaN k := by
  apply pathInterp_faithful.map_injective
  have : Subsingleton (pathInterp.obj (𝟙_ Path) ⟶ pathInterp.obj (pathObj k)) :=
    matPlus_zero_hom_subsingleton (pathInterp.obj (pathObj k))
  exact Subsingleton.elim _ _

private noncomputable def qRowDiag (k : ℕ) (v : Fin k → ℂ) : qpathMode ⟶ qObj k :=
  (pathToQPath.map (rowDiag k v) : qpathMode ⟶ pathToQPath.obj (pathObj k)) ≫
    eqToHom (qObj_eq k).symm

private lemma qKet_one_comp_qRowDiag (k : ℕ) (v : Fin k → ℂ) :
    qKet 1 ≫ qRowDiag k v = ∑ j : Fin k, v j • qBasisKet k j := by
  induction k with
  | zero =>
    have h0 : qRowDiag 0 v = qEpsilon := by
      unfold qRowDiag
      have hr : (pathToQPath.map (rowDiag 0 v) : qpathMode ⟶ 𝟙_ QPath) = qEpsilon :=
        pathToQPath_epsilon
      rw [hr]; exact Category.comp_id _
    rw [h0, qKet_one_epsilon, Finset.univ_eq_empty, Finset.sum_empty]
  | succ k ih =>
    have hrow : qRowDiag (k + 1) v =
        qDelta ≫ (qRowDiag k (fun i ↦ v i.castSucc) ⊗ₘ qScalar (v (Fin.last k))) := by
      unfold qRowDiag
      let rK : qpathMode ⟶ pathToQPath.obj (pathObj k) :=
        pathToQPath.map (rowDiag k (fun i ↦ v i.castSucc))
      let f : qpathMode ⟶ pathToQPath.obj (pathObj k) ⊗ qpathMode :=
        pathToQPath.map (rowDiag (k + 1) v)
      have hmap : f = qDelta ≫ (rK ⊗ₘ qScalar (v (Fin.last k))) := by
        change pathToQPath.map
          (pathDelta ≫ (rowDiag k (fun i ↦ v i.castSucc) ⊗ₘ pathScalar (v (Fin.last k)))) = _
        rw [Functor.map_comp, pathToQPath_delta, pathToQPath_map_tensorHom, pathToQPath_scalar]
        rfl
      have hstep : f ≫ (eqToHom (qObj_eq k).symm ⊗ₘ 𝟙 qpathMode) =
          qDelta ≫ ((rK ≫ eqToHom (qObj_eq k).symm) ⊗ₘ qScalar (v (Fin.last k))) := by
        rw [hmap, Category.assoc, tensorHom_comp_tensorHom, Category.comp_id]
      rw [eqToHom_qObj_succ_symm k]
      exact hstep
    have heta : qEta ≫ qRowDiag k (fun i ↦ v i.castSucc) = qEtaN k := by
      unfold qRowDiag qEtaN
      let rK : qpathMode ⟶ pathToQPath.obj (pathObj k) :=
        pathToQPath.map (rowDiag k (fun i ↦ v i.castSucc))
      let eK : 𝟙_ QPath ⟶ pathToQPath.obj (pathObj k) := pathToQPath.map (pathEtaN k)
      have hcomp : qEta ≫ rK = eK := by
        have h1 : pathToQPath.map pathEta ≫ pathToQPath.map (rowDiag k (fun i ↦ v i.castSucc)) =
            pathToQPath.map (pathEtaN k) := by
          rw [← Functor.map_comp, pathEta_comp_rowDiag_eq]
        exact (congrArg (· ≫ pathToQPath.map (rowDiag k _)) pathToQPath_eta.symm).trans h1
      have hstep : qEta ≫ (rK ≫ eqToHom (qObj_eq k).symm) = eK ≫ eqToHom (qObj_eq k).symm := by
        rw [← Category.assoc, hcomp]
      exact hstep
    rw [hrow, ← Category.assoc, qKet_one_delta, Category.assoc, Preadditive.add_comp,
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, ih (fun i ↦ v i.castSucc),
      qpath_eta_scalar, qKet_one_scalar, heta, Preadditive.comp_add, qpath_sum_tensor,
      Preadditive.comp_sum, qpath_tensor_smul, Linear.comp_smul, Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [qpath_smul_tensor, Linear.comp_smul, qBasisKet_succ_castSucc]
    · rw [qBasisKet_succ_last]

private def pathDropWire : (q : ℕ) → Fin (q + 1) → (pathObj (q + 1) ⟶ pathObj q)
  | 0, _ => (𝟙 (𝟙_ Path) ⊗ₘ pathEpsilon) ≫ (ρ_ (𝟙_ Path)).hom
  | q + 1, j => Fin.lastCases
      ((𝟙 (pathObj (q + 1)) ⊗ₘ pathEpsilon) ≫ (ρ_ (pathObj (q + 1))).hom)
      (fun i ↦ pathDropWire q i ⊗ₘ 𝟙 pathMode) j

private lemma pathDropWire_succ_last (q : ℕ) :
    (pathDropWire (q + 1) (Fin.last (q + 1)) : pathObj (q + 1) ⊗ pathMode ⟶ pathObj (q + 1)) =
      (𝟙 (pathObj (q + 1)) ⊗ₘ pathEpsilon) ≫ (ρ_ (pathObj (q + 1))).hom :=
  Fin.lastCases_last

private lemma pathDropWire_succ_castSucc (q : ℕ) (i : Fin (q + 1)) :
    (pathDropWire (q + 1) i.castSucc : pathObj (q + 1) ⊗ pathMode ⟶ pathObj q ⊗ pathMode) =
      pathDropWire q i ⊗ₘ 𝟙 pathMode :=
  Fin.lastCases_castSucc i

private def dropMatrix (q : ℕ) (j : Fin (q + 1)) : Matrix (Fin (q + 1)) (Fin q) ℂ :=
  Matrix.of fun r c ↦ if r = j.succAbove c then 1 else 0

private lemma eqToHom_pathInterp_succ_symm (k : ℕ) :
    eqToHom (pathInterp_obj_pathObj (k + 1)).symm =
      (eqToHom (pathInterp_obj_pathObj k).symm ⊗ₘ 𝟙 (MatPlus.mk 1) :
        MatPlus.mk (k + 1) ⟶ pathInterp.obj (pathObj (k + 1))) :=
  eqToHom_tensor_id (pathInterp_obj_pathObj k).symm

private lemma eqToHom_pathInterp_succ (k : ℕ) :
    eqToHom (pathInterp_obj_pathObj (k + 1)) =
      (eqToHom (pathInterp_obj_pathObj k) ⊗ₘ 𝟙 (MatPlus.mk 1) :
        pathInterp.obj (pathObj (k + 1)) ⟶ MatPlus.mk (k + 1)) :=
  eqToHom_tensor_id (pathInterp_obj_pathObj k)

private lemma pathInterp_pathDropWire (q : ℕ) (j : Fin (q + 1)) :
    eqToHom (pathInterp_obj_pathObj (q + 1)).symm ≫ pathInterp.map (pathDropWire q j) ≫
        eqToHom (pathInterp_obj_pathObj q) =
      (⟨dropMatrix q j⟩ : MatPlus.mk (q + 1) ⟶ MatPlus.mk q) := by
  induction q with
  | zero =>
    apply MatPlus.hom_ext; ext _ c; exact Fin.elim0 c
  | succ q ih =>
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · let eps : MatPlus.mk 1 ⟶ 𝟙_ MatPlus := pathInterp.map pathEpsilon
      let f : pathInterp.obj (pathObj (q + 1)) ⊗ MatPlus.mk 1 ⟶
          pathInterp.obj (pathObj (q + 1)) :=
        pathInterp.map (pathDropWire (q + 1) (Fin.last (q + 1)))
      have hmap : f = (𝟙 (pathInterp.obj (pathObj (q + 1))) ⊗ₘ eps) ≫
            (ρ_ (pathInterp.obj (pathObj (q + 1)))).hom := by
        have h1 := congrArg
          (pathInterp.map (X := pathObj (q + 1) ⊗ pathMode) (Y := pathObj (q + 1)))
          (pathDropWire_succ_last q)
        refine h1.trans ?_
        rw [Functor.map_comp, pathInterp_map_tensorHom, CategoryTheory.Functor.map_id,
          pathInterp_map_rightUnitor_hom]; rfl
      have hobj := pathInterp_obj_pathObj (q + 1)
      have heps : eps = ⟨epsilonMatrix⟩ := MatPlus.hom_ext pathInterp_epsilon
      apply MatPlus.hom_ext
      have hmat : eqToHom (pathInterp_obj_pathObj (q + 2)).symm ≫
            pathInterp.map (pathDropWire (q + 1) (Fin.last (q + 1))) ≫ eqToHom hobj =
          (𝟙 (MatPlus.mk (q + 1)) ⊗ₘ (⟨epsilonMatrix⟩ : MatPlus.mk 1 ⟶ 𝟙_ MatPlus)) ≫
            (ρ_ (MatPlus.mk (q + 1))).hom := by
        have hstep : (eqToHom hobj.symm ⊗ₘ 𝟙 (MatPlus.mk 1)) ≫ f ≫ eqToHom hobj =
            (𝟙 (MatPlus.mk (q + 1)) ⊗ₘ eps) ≫ (ρ_ (MatPlus.mk (q + 1))).hom := by
          rw [hmap, ← Category.assoc, tensorHom_comp_tensorHom_assoc, Category.comp_id,
            Category.id_comp]
          have hsplit : (eqToHom hobj.symm ⊗ₘ eps) =
              (𝟙 (MatPlus.mk (q + 1)) ⊗ₘ eps) ≫ (eqToHom hobj.symm ⊗ₘ 𝟙 (𝟙_ MatPlus)) := by
            rw [tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
          rw [hsplit, Category.assoc, Category.assoc]
          have hrho := eqToHom_rightUnitor_hom hobj.symm
          rw [eqToHom_tensor_id hobj.symm] at hrho
          exact congrArg ((𝟙 (MatPlus.mk (q + 1)) ⊗ₘ eps) ≫ ·) hrho
        rw [eqToHom_pathInterp_succ_symm (q + 1), ← heps]
        exact hstep
      rw [congrArg MatPlusHom.toMatrix hmat]
      ext r c
      change (blockDiag (1 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ) epsilonMatrix *
          (1 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ)) r c =
        if r = (Fin.last (q + 1)).succAbove c then 1 else 0
      rw [Matrix.mul_one, Fin.succAbove_last]
      refine Fin.lastCases ?_ (fun r' ↦ ?_) r
      · simp only [(Fin.castSucc_lt_last c).ne', ↓reduceIte]
        exact blockDiag_natAdd_castAdd _ _ 0 c
      · change blockDiag (1 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ) epsilonMatrix
          (Fin.castAdd 1 r') (Fin.castAdd 0 c) = if r'.castSucc = c.castSucc then 1 else 0
        rw [blockDiag_castAdd_castAdd, Matrix.one_apply]
        simp only [Fin.castSucc_inj]
    · let f : pathInterp.obj (pathObj (q + 1)) ⊗ MatPlus.mk 1 ⟶
          pathInterp.obj (pathObj q) ⊗ MatPlus.mk 1 :=
        pathInterp.map (pathDropWire (q + 1) i.castSucc)
      have hmap : f = pathInterp.map (pathDropWire q i) ⊗ₘ 𝟙 (MatPlus.mk 1) := by
        have h1 := congrArg
          (pathInterp.map (X := pathObj (q + 1) ⊗ pathMode) (Y := pathObj q ⊗ pathMode))
          (pathDropWire_succ_castSucc q i)
        refine h1.trans ?_
        rw [pathInterp_map_tensorHom, CategoryTheory.Functor.map_id]; rfl
      have h1 : eqToHom (pathInterp_obj_pathObj (q + 2)).symm ≫
            pathInterp.map (pathDropWire (q + 1) i.castSucc) ≫
            eqToHom (pathInterp_obj_pathObj (q + 1)) =
          (eqToHom (pathInterp_obj_pathObj (q + 1)).symm ≫
            pathInterp.map (pathDropWire q i) ≫ eqToHom (pathInterp_obj_pathObj q)) ⊗ₘ
            𝟙 (MatPlus.mk 1) := by
        have hstep : (eqToHom (pathInterp_obj_pathObj (q + 1)).symm ⊗ₘ 𝟙 (MatPlus.mk 1)) ≫ f ≫
              (eqToHom (pathInterp_obj_pathObj q) ⊗ₘ 𝟙 (MatPlus.mk 1)) =
            (eqToHom (pathInterp_obj_pathObj (q + 1)).symm ≫
              pathInterp.map (pathDropWire q i) ≫ eqToHom (pathInterp_obj_pathObj q)) ⊗ₘ
              𝟙 (MatPlus.mk 1) := by
          rw [hmap, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
            Category.id_comp, Category.comp_id]
        rw [eqToHom_pathInterp_succ_symm (q + 1), eqToHom_pathInterp_succ q]
        exact hstep
      rw [h1, ih i]
      apply MatPlus.hom_ext; ext r c
      change blockDiag (dropMatrix q i) (1 : Matrix (Fin 1) (Fin 1) ℂ) r c =
        if r = i.castSucc.succAbove c then 1 else 0
      have hlast : i.castSucc.succAbove (Fin.last q) = Fin.last (q + 1) := by
        apply Fin.ext
        simp only [Fin.succAbove]
        split_ifs with h <;> simp [Fin.lt_def] at h ⊢
        omega
      have hcast : ∀ c' : Fin q, i.castSucc.succAbove c'.castSucc = (i.succAbove c').castSucc := by
        intro c'; apply Fin.ext
        simp only [Fin.succAbove]
        split_ifs <;> simp [Fin.lt_def] at * <;> omega
      refine Fin.lastCases ?_ (fun r' ↦ ?_) r <;> refine Fin.lastCases ?_ (fun c' ↦ ?_) c
      · change blockDiag (dropMatrix q i) (1 : Matrix (Fin 1) (Fin 1) ℂ)
            (Fin.natAdd (q + 1) 0) (Fin.natAdd q 0) =
          if Fin.last (q + 1) = i.castSucc.succAbove (Fin.last q) then 1 else 0
        rw [blockDiag_natAdd_natAdd, Matrix.one_apply_eq, hlast]; simp
      · change blockDiag (dropMatrix q i) (1 : Matrix (Fin 1) (Fin 1) ℂ)
            (Fin.natAdd (q + 1) 0) (Fin.castAdd 1 c') =
          if Fin.last (q + 1) = i.castSucc.succAbove c'.castSucc then 1 else 0
        rw [blockDiag_natAdd_castAdd, hcast c']
        simp [(Fin.castSucc_lt_last _).ne']
      · change blockDiag (dropMatrix q i) (1 : Matrix (Fin 1) (Fin 1) ℂ)
            (Fin.castAdd 1 r') (Fin.natAdd q 0) =
          if r'.castSucc = i.castSucc.succAbove (Fin.last q) then 1 else 0
        rw [blockDiag_castAdd_natAdd, hlast]
        simp [(Fin.castSucc_lt_last r').ne]
      · change blockDiag (dropMatrix q i) (1 : Matrix (Fin 1) (Fin 1) ℂ)
            (Fin.castAdd 1 r') (Fin.castAdd 1 c') =
          if r'.castSucc = i.castSucc.succAbove c'.castSucc then 1 else 0
        rw [blockDiag_castAdd_castAdd, hcast c']
        simp only [dropMatrix, Matrix.of_apply, Fin.castSucc_inj]

private lemma matrixDiag_comp_pathDropWire (p q : ℕ) (M : Matrix (Fin p) (Fin (q + 1)) ℂ)
    (j : Fin (q + 1)) :
    matrixDiag p (q + 1) M ≫ pathDropWire q j =
      matrixDiag p q (M.submatrix id j.succAbove) := by
  apply pathInterp_faithful.map_injective
  have h1 : eqToHom (pathInterp_obj_pathObj p).symm ≫
        pathInterp.map (matrixDiag p (q + 1) M ≫ pathDropWire q j) ≫
        eqToHom (pathInterp_obj_pathObj q) =
      (eqToHom (pathInterp_obj_pathObj p).symm ≫ pathInterp.map (matrixDiag p (q + 1) M) ≫
          eqToHom (pathInterp_obj_pathObj (q + 1))) ≫
        (eqToHom (pathInterp_obj_pathObj (q + 1)).symm ≫ pathInterp.map (pathDropWire q j) ≫
          eqToHom (pathInterp_obj_pathObj q)) := by
    simp only [Functor.map_comp, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
  have h2 : eqToHom (pathInterp_obj_pathObj p).symm ≫
        pathInterp.map (matrixDiag p (q + 1) M ≫ pathDropWire q j) ≫
        eqToHom (pathInterp_obj_pathObj q) =
      eqToHom (pathInterp_obj_pathObj p).symm ≫
        pathInterp.map (matrixDiag p q (M.submatrix id j.succAbove)) ≫
        eqToHom (pathInterp_obj_pathObj q) := by
    rw [h1, pathInterp_matrixDiag, pathInterp_pathDropWire, pathInterp_matrixDiag]
    apply MatPlus.hom_ext; ext a c
    change (M * dropMatrix q j) a c = M a (j.succAbove c)
    simp only [Matrix.mul_apply, dropMatrix, Matrix.of_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have h3 := congrArg (fun f ↦ eqToHom (pathInterp_obj_pathObj p) ≫ f ≫
    eqToHom (pathInterp_obj_pathObj q).symm) h2
  simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp, Category.comp_id] using h3

private noncomputable def qBraidingModeObj (k : ℕ) : qpathMode ⊗ qObj k ⟶ qObj k ⊗ qpathMode :=
  (𝟙 qpathMode ⊗ₘ eqToHom (qObj_eq k)) ≫
    (pathToQPath.map (β_ pathMode (pathObj k)).hom :
      qpathMode ⊗ pathToQPath.obj (pathObj k) ⟶ pathToQPath.obj (pathObj k) ⊗ qpathMode) ≫
    (eqToHom (qObj_eq k).symm ⊗ₘ 𝟙 qpathMode)

private noncomputable def qMuN (k : ℕ) : qObj k ⊗ qObj k ⟶ qObj k :=
  (eqToHom (qObj_eq k) ⊗ₘ eqToHom (qObj_eq k)) ≫
    (pathToQPath.map (pathMuN k) :
      pathToQPath.obj (pathObj k) ⊗ pathToQPath.obj (pathObj k) ⟶ pathToQPath.obj (pathObj k)) ≫
    eqToHom (qObj_eq k).symm

private noncomputable def qTensorMu (k : ℕ) :
    (qObj k ⊗ qpathMode) ⊗ (qObj k ⊗ qpathMode) ⟶ (qObj k ⊗ qObj k) ⊗ (qpathMode ⊗ qpathMode) :=
  (α_ (qObj k) qpathMode (qObj k ⊗ qpathMode)).hom ≫
    (qObj k ◁ (α_ qpathMode (qObj k) qpathMode).inv) ≫
    (qObj k ◁ (qBraidingModeObj k ▷ qpathMode)) ≫
    (qObj k ◁ (α_ (qObj k) qpathMode qpathMode).hom) ≫
    (α_ (qObj k) (qObj k) (qpathMode ⊗ qpathMode)).inv

private lemma qMuN_zero : qMuN 0 = (λ_ (𝟙_ QPath)).hom := by
  unfold qMuN
  let f : 𝟙_ QPath ⊗ 𝟙_ QPath ⟶ 𝟙_ QPath := pathToQPath.map (pathMuN 0)
  have hf : f = (λ_ (𝟙_ QPath)).hom := pathToQPath_map_leftUnitor_hom (𝟙_ Path)
  change (𝟙 (𝟙_ QPath) ⊗ₘ 𝟙 (𝟙_ QPath)) ≫ f ≫ 𝟙 (𝟙_ QPath) = (λ_ (𝟙_ QPath)).hom
  rw [id_tensorHom_id, Category.id_comp, Category.comp_id, hf]

private lemma qMuN_succ (k : ℕ) : qMuN (k + 1) = qTensorMu k ≫ (qMuN k ⊗ₘ qMu) := by
  unfold qMuN qTensorMu qBraidingModeObj
  set P := pathToQPath.obj (pathObj k)
  let bP : qpathMode ⊗ P ⟶ P ⊗ qpathMode := pathToQPath.map (β_ pathMode (pathObj k)).hom
  let mP : P ⊗ P ⟶ P := pathToQPath.map (pathMuN k)
  have hmap : (pathToQPath.map (pathMuN (k + 1)) :
        (P ⊗ qpathMode) ⊗ (P ⊗ qpathMode) ⟶ P ⊗ qpathMode) =
      ((α_ P qpathMode (P ⊗ qpathMode)).hom ≫ (P ◁ (α_ qpathMode P qpathMode).inv) ≫
        (P ◁ (bP ▷ qpathMode)) ≫ (P ◁ (α_ P qpathMode qpathMode).hom) ≫
        (α_ P P (qpathMode ⊗ qpathMode)).inv) ≫ (mP ⊗ₘ qMu) := by
    change pathToQPath.map
      (tensorμ (pathObj k) pathMode (pathObj k) pathMode ≫ (pathMuN k ⊗ₘ pathMu)) = _
    rw [Functor.map_comp, pathToQPath_map_tensorHom, pathToQPath_mu]
    congr 1
    unfold tensorμ
    simp only [Functor.map_comp, pathToQPath_map_associator_hom, pathToQPath_map_associator_inv,
      pathToQPath_map_whiskerLeft, pathToQPath_map_whiskerRight]; rfl
  have hk : qObj k = P := qObj_eq k
  have hten : ((eqToHom hk ⊗ₘ 𝟙 qpathMode) ⊗ₘ (eqToHom hk ⊗ₘ 𝟙 qpathMode)) ≫
        ((α_ P qpathMode (P ⊗ qpathMode)).hom ≫ (P ◁ (α_ qpathMode P qpathMode).inv) ≫
          (P ◁ (bP ▷ qpathMode)) ≫ (P ◁ (α_ P qpathMode qpathMode).hom) ≫
          (α_ P P (qpathMode ⊗ qpathMode)).inv) ≫
        ((eqToHom hk.symm ⊗ₘ eqToHom hk.symm) ⊗ₘ 𝟙 (qpathMode ⊗ qpathMode)) =
      (α_ (qObj k) qpathMode (qObj k ⊗ qpathMode)).hom ≫
        (qObj k ◁ (α_ qpathMode (qObj k) qpathMode).inv) ≫
        (qObj k ◁ (((𝟙 qpathMode ⊗ₘ eqToHom hk) ≫ bP ≫ (eqToHom hk.symm ⊗ₘ 𝟙 qpathMode)) ▷
          qpathMode)) ≫
        (qObj k ◁ (α_ (qObj k) qpathMode qpathMode).hom) ≫
        (α_ (qObj k) (qObj k) (qpathMode ⊗ qpathMode)).inv := by
    have hA : ((eqToHom hk ⊗ₘ 𝟙 qpathMode) ⊗ₘ (eqToHom hk ⊗ₘ 𝟙 qpathMode)) ≫
          (α_ P qpathMode (P ⊗ qpathMode)).hom =
        (α_ (qObj k) qpathMode (qObj k ⊗ qpathMode)).hom ≫
          (eqToHom hk ⊗ₘ (𝟙 qpathMode ⊗ₘ (eqToHom hk ⊗ₘ 𝟙 qpathMode))) :=
      associator_naturality (eqToHom hk) (𝟙 qpathMode) (eqToHom hk ⊗ₘ 𝟙 qpathMode)
    have hB : (eqToHom hk ⊗ₘ (𝟙 qpathMode ⊗ₘ (eqToHom hk ⊗ₘ 𝟙 qpathMode))) ≫
          (P ◁ (α_ qpathMode P qpathMode).inv) =
        (qObj k ◁ (α_ qpathMode (qObj k) qpathMode).inv) ≫
          (eqToHom hk ⊗ₘ ((𝟙 qpathMode ⊗ₘ eqToHom hk) ⊗ₘ 𝟙 qpathMode)) := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id,
        associator_inv_naturality (𝟙 qpathMode) (eqToHom hk) (𝟙 qpathMode),
        ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
    have hC : (eqToHom hk ⊗ₘ ((𝟙 qpathMode ⊗ₘ eqToHom hk) ⊗ₘ 𝟙 qpathMode)) ≫
          (P ◁ (bP ▷ qpathMode)) =
        (qObj k ◁ (((𝟙 qpathMode ⊗ₘ eqToHom hk) ≫ bP ≫ (eqToHom hk.symm ⊗ₘ 𝟙 qpathMode)) ▷
          qpathMode)) ≫ (eqToHom hk ⊗ₘ ((eqToHom hk ⊗ₘ 𝟙 qpathMode) ⊗ₘ 𝟙 qpathMode)) := by
      rw [← id_tensorHom, ← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom,
        Category.comp_id, tensorHom_comp_tensorHom, Category.id_comp, ← id_tensorHom,
        tensorHom_comp_tensorHom, Category.id_comp, tensorHom_comp_tensorHom, Category.comp_id,
        Category.assoc, Category.assoc, tensorHom_comp_tensorHom, eqToHom_trans, eqToHom_refl,
        Category.id_comp, id_tensorHom_id, Category.comp_id]
    have hD : (eqToHom hk ⊗ₘ ((eqToHom hk ⊗ₘ 𝟙 qpathMode) ⊗ₘ 𝟙 qpathMode)) ≫
          (P ◁ (α_ P qpathMode qpathMode).hom) =
        (qObj k ◁ (α_ (qObj k) qpathMode qpathMode).hom) ≫
          (eqToHom hk ⊗ₘ (eqToHom hk ⊗ₘ 𝟙 (qpathMode ⊗ qpathMode))) := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id,
        ← id_tensorHom_id qpathMode qpathMode,
        associator_naturality (eqToHom hk) (𝟙 qpathMode) (𝟙 qpathMode),
        ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
    have hE : (eqToHom hk ⊗ₘ (eqToHom hk ⊗ₘ 𝟙 (qpathMode ⊗ qpathMode))) ≫
          (α_ P P (qpathMode ⊗ qpathMode)).inv ≫
          ((eqToHom hk.symm ⊗ₘ eqToHom hk.symm) ⊗ₘ 𝟙 (qpathMode ⊗ qpathMode)) =
        (α_ (qObj k) (qObj k) (qpathMode ⊗ qpathMode)).inv := by
      rw [← Category.assoc, associator_inv_naturality (eqToHom hk) (eqToHom hk) (𝟙 _),
        Category.assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, eqToHom_trans,
        eqToHom_refl, id_tensorHom_id, Category.id_comp, id_tensorHom_id, Category.comp_id]
    simp only [Category.assoc]
    rw [← Category.assoc _ (α_ P qpathMode _).hom, hA, Category.assoc,
      ← Category.assoc _ (P ◁ (α_ qpathMode P qpathMode).inv), hB, Category.assoc,
      ← Category.assoc _ (P ◁ (bP ▷ qpathMode)), hC, Category.assoc,
      ← Category.assoc _ (P ◁ (α_ P qpathMode qpathMode).hom), hD, Category.assoc, hE]
  have htail : (mP ⊗ₘ qMu) ≫ (eqToHom hk.symm ⊗ₘ 𝟙 qpathMode) =
      ((eqToHom hk.symm ⊗ₘ eqToHom hk.symm) ⊗ₘ 𝟙 (qpathMode ⊗ qpathMode)) ≫
        (((eqToHom hk ⊗ₘ eqToHom hk) ≫ mP ≫ eqToHom hk.symm) ⊗ₘ qMu) := by
    symm
    rw [tensorHom_comp_tensorHom, Category.id_comp, ← Category.assoc (eqToHom hk.symm ⊗ₘ _),
      tensorHom_comp_tensorHom, eqToHom_trans, eqToHom_refl, id_tensorHom_id, Category.id_comp,
      tensorHom_comp_tensorHom, Category.comp_id]
  rw [eqToHom_qObj_succ k, eqToHom_qObj_succ_symm k]
  change ((eqToHom hk ⊗ₘ 𝟙 qpathMode) ⊗ₘ (eqToHom hk ⊗ₘ 𝟙 qpathMode)) ≫
      (pathToQPath.map (pathMuN (k + 1)) :
        (P ⊗ qpathMode) ⊗ (P ⊗ qpathMode) ⟶ P ⊗ qpathMode) ≫
      (eqToHom hk.symm ⊗ₘ 𝟙 qpathMode) = _
  rw [hmap]
  calc ((eqToHom hk ⊗ₘ 𝟙 qpathMode) ⊗ₘ (eqToHom hk ⊗ₘ 𝟙 qpathMode)) ≫
        (((α_ P qpathMode (P ⊗ qpathMode)).hom ≫ (P ◁ (α_ qpathMode P qpathMode).inv) ≫
          (P ◁ (bP ▷ qpathMode)) ≫ (P ◁ (α_ P qpathMode qpathMode).hom) ≫
          (α_ P P (qpathMode ⊗ qpathMode)).inv) ≫ (mP ⊗ₘ qMu)) ≫
        (eqToHom hk.symm ⊗ₘ 𝟙 qpathMode)
      = (((eqToHom hk ⊗ₘ 𝟙 qpathMode) ⊗ₘ (eqToHom hk ⊗ₘ 𝟙 qpathMode)) ≫
          ((α_ P qpathMode (P ⊗ qpathMode)).hom ≫ (P ◁ (α_ qpathMode P qpathMode).inv) ≫
            (P ◁ (bP ▷ qpathMode)) ≫ (P ◁ (α_ P qpathMode qpathMode).hom) ≫
            (α_ P P (qpathMode ⊗ qpathMode)).inv) ≫
          ((eqToHom hk.symm ⊗ₘ eqToHom hk.symm) ⊗ₘ 𝟙 (qpathMode ⊗ qpathMode))) ≫
        (((eqToHom hk ⊗ₘ eqToHom hk) ≫ mP ≫ eqToHom hk.symm) ⊗ₘ qMu) := by
        rw [Category.assoc, htail]; simp only [Category.assoc]
    _ = _ := by rw [hten]; rfl

private lemma q_braiding_nat_etaN (k : ℕ) :
    (𝟙 qpathMode ⊗ₘ qEtaN k) ≫ qBraidingModeObj k =
      (ρ_ qpathMode).hom ≫ (λ_ qpathMode).inv ≫ (qEtaN k ⊗ₘ 𝟙 qpathMode) := by
  unfold qEtaN qBraidingModeObj
  let eK : 𝟙_ QPath ⟶ pathToQPath.obj (pathObj k) := pathToQPath.map (pathEtaN k)
  let bK : qpathMode ⊗ pathToQPath.obj (pathObj k) ⟶ pathToQPath.obj (pathObj k) ⊗ qpathMode :=
    pathToQPath.map (β_ pathMode (pathObj k)).hom
  have h' : (𝟙 pathMode ⊗ₘ pathEtaN k) ≫ (β_ pathMode (pathObj k)).hom =
      (ρ_ pathMode).hom ≫ (λ_ pathMode).inv ≫ (pathEtaN k ⊗ₘ 𝟙 pathMode) := by
    rw [id_tensorHom, braiding_naturality_right, CategoryTheory.braiding_tensorUnit_right,
      Category.assoc, tensorHom_id]
  have hmap : (𝟙 qpathMode ⊗ₘ eK) ≫ bK =
      (ρ_ qpathMode).hom ≫ (λ_ qpathMode).inv ≫ (eK ⊗ₘ 𝟙 qpathMode) := by
    have hm := congrArg pathToQPath.map h'
    simp only [Functor.map_comp, pathToQPath_map_tensorHom, CategoryTheory.Functor.map_id,
      pathToQPath_map_rightUnitor_hom, pathToQPath_map_leftUnitor_inv] at hm
    exact hm
  change (𝟙 qpathMode ⊗ₘ (eK ≫ eqToHom (qObj_eq k).symm)) ≫
      (𝟙 qpathMode ⊗ₘ eqToHom (qObj_eq k)) ≫ bK ≫ (eqToHom (qObj_eq k).symm ⊗ₘ 𝟙 qpathMode) =
    (ρ_ qpathMode).hom ≫ (λ_ qpathMode).inv ≫ ((eK ≫ eqToHom (qObj_eq k).symm) ⊗ₘ 𝟙 qpathMode)
  rw [← Category.assoc (𝟙 qpathMode ⊗ₘ _), tensorHom_comp_tensorHom, Category.id_comp,
    Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, ← Category.assoc, hmap,
    Category.assoc, Category.assoc, tensorHom_comp_tensorHom, Category.comp_id]

private lemma qBraidingModeObj_succ (k : ℕ) :
    qBraidingModeObj (k + 1) =
      (α_ qpathMode (qObj k) qpathMode).inv ≫ (qBraidingModeObj k ▷ qpathMode) ≫
        (α_ (qObj k) qpathMode qpathMode).hom ≫ (qObj k ◁ qSigma) ≫
        (α_ (qObj k) qpathMode qpathMode).inv := by
  unfold qBraidingModeObj
  set P := pathToQPath.obj (pathObj k)
  let bP : qpathMode ⊗ P ⟶ P ⊗ qpathMode := pathToQPath.map (β_ pathMode (pathObj k)).hom
  let f : qpathMode ⊗ (P ⊗ qpathMode) ⟶ (P ⊗ qpathMode) ⊗ qpathMode :=
    pathToQPath.map (β_ pathMode (pathObj (k + 1))).hom
  have hmap : f = (α_ qpathMode P qpathMode).inv ≫ (bP ▷ qpathMode) ≫
        (α_ P qpathMode qpathMode).hom ≫ (P ◁ qSigma) ≫ (α_ P qpathMode qpathMode).inv := by
    change pathToQPath.map (β_ pathMode (pathObj k ⊗ pathMode)).hom = _
    rw [BraidedCategory.braiding_tensor_right_hom, Functor.map_comp, Functor.map_comp,
      Functor.map_comp, Functor.map_comp, pathToQPath_map_associator_inv,
      pathToQPath_map_whiskerRight, pathToQPath_map_associator_hom,
      pathToQPath_map_whiskerLeft, pathToQPath_map_associator_inv,
      pathBraiding_mode_mode, pathToQPath_sigma]; rfl
  have hk : qObj k = P := qObj_eq k
  have hstep : (𝟙 qpathMode ⊗ₘ (eqToHom hk ⊗ₘ 𝟙 qpathMode)) ≫
        (f ≫ ((eqToHom hk.symm ⊗ₘ 𝟙 qpathMode) ⊗ₘ 𝟙 qpathMode)) =
      (α_ qpathMode (qObj k) qpathMode).inv ≫
        (((𝟙 qpathMode ⊗ₘ eqToHom hk) ≫ bP ≫ (eqToHom hk.symm ⊗ₘ 𝟙 qpathMode)) ▷ qpathMode) ≫
        (α_ (qObj k) qpathMode qpathMode).hom ≫ (qObj k ◁ qSigma) ≫
        (α_ (qObj k) qpathMode qpathMode).inv := by
    rw [hmap]
    have h1 : (𝟙 qpathMode ⊗ₘ (eqToHom hk ⊗ₘ 𝟙 qpathMode)) ≫ (α_ qpathMode P qpathMode).inv =
        (α_ qpathMode (qObj k) qpathMode).inv ≫ ((𝟙 qpathMode ⊗ₘ eqToHom hk) ⊗ₘ 𝟙 qpathMode) :=
      associator_inv_naturality (𝟙 qpathMode) (eqToHom hk) (𝟙 qpathMode)
    have h2 : ((𝟙 qpathMode ⊗ₘ eqToHom hk) ⊗ₘ 𝟙 qpathMode) ≫ (bP ▷ qpathMode) =
        (((𝟙 qpathMode ⊗ₘ eqToHom hk) ≫ bP ≫ (eqToHom hk.symm ⊗ₘ 𝟙 qpathMode)) ▷ qpathMode) ≫
          ((eqToHom hk ⊗ₘ 𝟙 qpathMode) ⊗ₘ 𝟙 qpathMode) := by
      rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp,
        tensorHom_comp_tensorHom, Category.comp_id, Category.assoc, Category.assoc,
        tensorHom_comp_tensorHom, eqToHom_trans, eqToHom_refl, Category.id_comp,
        id_tensorHom_id, Category.comp_id]
    have h3 : ((eqToHom hk ⊗ₘ 𝟙 qpathMode) ⊗ₘ 𝟙 qpathMode) ≫ (α_ P qpathMode qpathMode).hom =
        (α_ (qObj k) qpathMode qpathMode).hom ≫ (eqToHom hk ⊗ₘ 𝟙 (qpathMode ⊗ qpathMode)) := by
      rw [← id_tensorHom_id qpathMode qpathMode]
      exact associator_naturality (eqToHom hk) (𝟙 qpathMode) (𝟙 qpathMode)
    have h4 : (eqToHom hk ⊗ₘ 𝟙 (qpathMode ⊗ qpathMode)) ≫ (P ◁ qSigma) =
        (qObj k ◁ qSigma) ≫ (eqToHom hk ⊗ₘ 𝟙 (qpathMode ⊗ qpathMode)) := by
      rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
        Category.comp_id, Category.id_comp, Category.id_comp, Category.comp_id]
    have h5 : (eqToHom hk ⊗ₘ 𝟙 (qpathMode ⊗ qpathMode)) ≫ (α_ P qpathMode qpathMode).inv ≫
          ((eqToHom hk.symm ⊗ₘ 𝟙 qpathMode) ⊗ₘ 𝟙 qpathMode) =
        (α_ (qObj k) qpathMode qpathMode).inv := by
      rw [← Category.assoc, ← id_tensorHom_id qpathMode qpathMode,
        associator_inv_naturality (eqToHom hk) (𝟙 qpathMode) (𝟙 qpathMode), Category.assoc,
        tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, eqToHom_trans, eqToHom_refl,
        Category.id_comp, id_tensorHom_id, id_tensorHom_id, Category.comp_id]
    simp only [Category.assoc]
    rw [← Category.assoc _ (α_ qpathMode P qpathMode).inv, h1, Category.assoc,
      ← Category.assoc _ (bP ▷ qpathMode), h2, Category.assoc,
      ← Category.assoc _ (α_ P qpathMode qpathMode).hom, h3, Category.assoc,
      ← Category.assoc _ (P ◁ qSigma), h4, Category.assoc, h5]
  rw [eqToHom_qObj_succ k, eqToHom_qObj_succ_symm k]
  exact hstep

private lemma q_braiding_nat_basisKet (k : ℕ) (j : Fin k) :
    (𝟙 qpathMode ⊗ₘ qBasisKet k j) ≫ qBraidingModeObj k =
      (ρ_ qpathMode).hom ≫ (λ_ qpathMode).inv ≫ (qBasisKet k j ⊗ₘ 𝟙 qpathMode) := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    have hstep (s₁ : 𝟙_ QPath ⟶ qObj k) (s₂ : 𝟙_ QPath ⟶ qpathMode)
        (hs₁ : (𝟙 qpathMode ⊗ₘ s₁) ≫ qBraidingModeObj k =
          (ρ_ qpathMode).hom ≫ (λ_ qpathMode).inv ≫ (s₁ ⊗ₘ 𝟙 qpathMode))
        (hs₂ : (𝟙 qpathMode ⊗ₘ s₂) ≫ qSigma =
          (ρ_ qpathMode).hom ≫ (λ_ qpathMode).inv ≫ (s₂ ⊗ₘ 𝟙 qpathMode)) :
        (𝟙 qpathMode ⊗ₘ ((λ_ (𝟙_ QPath)).inv ≫ (s₁ ⊗ₘ s₂))) ≫ qBraidingModeObj (k + 1) =
          (ρ_ qpathMode).hom ≫ (λ_ qpathMode).inv ≫
            (((λ_ (𝟙_ QPath)).inv ≫ (s₁ ⊗ₘ s₂)) ⊗ₘ 𝟙 qpathMode) := by
      rw [qBraidingModeObj_succ]
      have hmid : (𝟙 qpathMode ⊗ₘ (s₁ ⊗ₘ s₂)) ≫ (α_ qpathMode (qObj k) qpathMode).inv ≫
            (qBraidingModeObj k ▷ qpathMode) ≫ (α_ (qObj k) qpathMode qpathMode).hom ≫
            (qObj k ◁ qSigma) ≫ (α_ (qObj k) qpathMode qpathMode).inv =
          (α_ qpathMode (𝟙_ QPath) (𝟙_ QPath)).inv ≫
            (((ρ_ qpathMode).hom ≫ (λ_ qpathMode).inv) ▷ 𝟙_ QPath) ≫
            (α_ (𝟙_ QPath) qpathMode (𝟙_ QPath)).hom ≫
            (𝟙_ QPath ◁ ((ρ_ qpathMode).hom ≫ (λ_ qpathMode).inv)) ≫
            (α_ (𝟙_ QPath) (𝟙_ QPath) qpathMode).inv ≫ ((s₁ ⊗ₘ s₂) ⊗ₘ 𝟙 qpathMode) := by
        have p1 := associator_inv_naturality (𝟙 qpathMode) s₁ s₂
        have p2 : ((𝟙 qpathMode ⊗ₘ s₁) ⊗ₘ s₂) ≫ (qBraidingModeObj k ▷ qpathMode) =
            (((ρ_ qpathMode).hom ≫ (λ_ qpathMode).inv) ▷ 𝟙_ QPath) ≫
              ((s₁ ⊗ₘ 𝟙 qpathMode) ⊗ₘ s₂) := by
          rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id, hs₁,
            ← Category.assoc (ρ_ qpathMode).hom, ← tensorHom_id, tensorHom_comp_tensorHom,
            Category.id_comp]
        have p3 := associator_naturality s₁ (𝟙 qpathMode) s₂
        have p4 : (s₁ ⊗ₘ (𝟙 qpathMode ⊗ₘ s₂)) ≫ (qObj k ◁ qSigma) =
            (𝟙_ QPath ◁ ((ρ_ qpathMode).hom ≫ (λ_ qpathMode).inv)) ≫
              (s₁ ⊗ₘ (s₂ ⊗ₘ 𝟙 qpathMode)) := by
          rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, hs₂,
            ← Category.assoc (ρ_ qpathMode).hom, ← id_tensorHom, tensorHom_comp_tensorHom,
            Category.id_comp]
        have p5 := associator_inv_naturality s₁ s₂ (𝟙 qpathMode)
        rw [← Category.assoc _ (α_ qpathMode (qObj k) qpathMode).inv, p1, Category.assoc,
          ← Category.assoc _ (_ ▷ qpathMode), p2, Category.assoc,
          ← Category.assoc _ (α_ (qObj k) qpathMode qpathMode).hom, p3, Category.assoc,
          ← Category.assoc _ (qObj k ◁ _), p4, Category.assoc, p5]
      rw [id_tensorHom, whiskerLeft_comp_assoc, ← id_tensorHom (f := s₁ ⊗ₘ s₂), hmid]
      have hlast : (((λ_ (𝟙_ QPath)).inv ≫ (s₁ ⊗ₘ s₂)) ⊗ₘ 𝟙 qpathMode) =
          ((λ_ (𝟙_ QPath)).inv ▷ qpathMode) ≫ ((s₁ ⊗ₘ s₂) ⊗ₘ 𝟙 qpathMode) := by
        rw [tensorHom_id, comp_whiskerRight, tensorHom_id]
      rw [hlast]
      simp only [← Category.assoc]
      congr 1
      simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
      monoidal_coherence
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · rw [qBasisKet_succ_last]
      exact hstep (qEtaN k) (qKet 1) (q_braiding_nat_etaN k) (qSigma_nat_ket 1)
    · rw [qBasisKet_succ_castSucc]
      exact hstep (qBasisKet k i) qEta (ih i) qSigma_nat_eta

private lemma q_tensorMu_states_right (k : ℕ) (s₁ : 𝟙_ QPath ⟶ qObj k) (s₂ : 𝟙_ QPath ⟶ qpathMode)
    (hs₁ : (𝟙 qpathMode ⊗ₘ s₁) ≫ qBraidingModeObj k =
      (ρ_ qpathMode).hom ≫ (λ_ qpathMode).inv ≫ (s₁ ⊗ₘ 𝟙 qpathMode)) :
    (𝟙 (qObj k ⊗ qpathMode) ⊗ₘ ((λ_ (𝟙_ QPath)).inv ≫ (s₁ ⊗ₘ s₂))) ≫ qTensorMu k =
      (ρ_ (qObj k ⊗ qpathMode)).hom ≫
        ((ρ_ (qObj k)).inv ⊗ₘ (ρ_ qpathMode).inv) ≫
        ((𝟙 (qObj k) ⊗ₘ s₁) ⊗ₘ (𝟙 qpathMode ⊗ₘ s₂)) := by
  unfold qTensorMu
  have h1 : (𝟙 (qObj k ⊗ qpathMode) ⊗ₘ (s₁ ⊗ₘ s₂)) ≫
        (α_ (qObj k) qpathMode (qObj k ⊗ qpathMode)).hom =
      (α_ (qObj k) qpathMode (𝟙_ QPath ⊗ 𝟙_ QPath)).hom ≫
        (𝟙 (qObj k) ⊗ₘ (𝟙 qpathMode ⊗ₘ (s₁ ⊗ₘ s₂))) := by
    rw [← id_tensorHom_id, associator_naturality]
  have h2 : (𝟙 (qObj k) ⊗ₘ (𝟙 qpathMode ⊗ₘ (s₁ ⊗ₘ s₂))) ≫
        (qObj k ◁ (α_ qpathMode (qObj k) qpathMode).inv) =
      (qObj k ◁ (α_ qpathMode (𝟙_ QPath) (𝟙_ QPath)).inv) ≫
        (𝟙 (qObj k) ⊗ₘ ((𝟙 qpathMode ⊗ₘ s₁) ⊗ₘ s₂)) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id,
      associator_inv_naturality (𝟙 qpathMode) s₁ s₂, ← id_tensorHom,
      tensorHom_comp_tensorHom, Category.id_comp]
  have h3 : (𝟙 (qObj k) ⊗ₘ ((𝟙 qpathMode ⊗ₘ s₁) ⊗ₘ s₂)) ≫
        (qObj k ◁ (qBraidingModeObj k ▷ qpathMode)) =
      (qObj k ◁ (((ρ_ qpathMode).hom ≫ (λ_ qpathMode).inv) ▷ 𝟙_ QPath)) ≫
        (𝟙 (qObj k) ⊗ₘ ((s₁ ⊗ₘ 𝟙 qpathMode) ⊗ₘ s₂)) := by
    rw [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id,
      tensorHom_comp_tensorHom, Category.comp_id, hs₁, ← Category.assoc (ρ_ qpathMode).hom,
      ← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp,
      tensorHom_comp_tensorHom, Category.id_comp]
  have h4 : (𝟙 (qObj k) ⊗ₘ ((s₁ ⊗ₘ 𝟙 qpathMode) ⊗ₘ s₂)) ≫
        (qObj k ◁ (α_ (qObj k) qpathMode qpathMode).hom) =
      (qObj k ◁ (α_ (𝟙_ QPath) qpathMode (𝟙_ QPath)).hom) ≫
        (𝟙 (qObj k) ⊗ₘ (s₁ ⊗ₘ (𝟙 qpathMode ⊗ₘ s₂))) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id,
      associator_naturality s₁ (𝟙 qpathMode) s₂, ← id_tensorHom,
      tensorHom_comp_tensorHom, Category.id_comp]
  have h5 := associator_inv_naturality (𝟙 (qObj k)) s₁ (𝟙 qpathMode ⊗ₘ s₂)
  rw [id_tensorHom, whiskerLeft_comp_assoc, ← id_tensorHom (f := s₁ ⊗ₘ s₂),
    ← Category.assoc _ (α_ (qObj k) qpathMode (qObj k ⊗ qpathMode)).hom, h1, Category.assoc,
    ← Category.assoc _ (qObj k ◁ (α_ qpathMode (qObj k) qpathMode).inv), h2, Category.assoc,
    ← Category.assoc _ (qObj k ◁ (qBraidingModeObj k ▷ qpathMode)), h3, Category.assoc,
    ← Category.assoc _ (qObj k ◁ (α_ (qObj k) qpathMode qpathMode).hom), h4, Category.assoc, h5]
  simp only [← Category.assoc]
  congr 1
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  monoidal_coherence

private lemma qMuN_unit_right (k : ℕ) :
    (ρ_ (qObj k)).inv ≫ (𝟙 (qObj k) ⊗ₘ qEtaN k) ≫ qMuN k = 𝟙 (qObj k) := by
  induction k with
  | zero =>
    rw [qEtaN_zero, qMuN_zero, id_tensorHom_id, Category.id_comp]
    monoidal_coherence
  | succ k ih =>
    change (ρ_ (qObj k ⊗ qpathMode)).inv ≫ (𝟙 (qObj k ⊗ qpathMode) ⊗ₘ qEtaN (k + 1)) ≫
      qMuN (k + 1) = 𝟙 (qObj k ⊗ qpathMode)
    rw [qEtaN_succ, qMuN_succ, ← Category.assoc (𝟙 _ ⊗ₘ _),
      q_tensorMu_states_right k (qEtaN k) qEta (q_braiding_nat_etaN k)]
    simp only [Category.assoc]
    rw [Iso.inv_hom_id_assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      ← Category.assoc (ρ_ (qObj k)).inv, ← Category.assoc (ρ_ qpathMode).inv]
    have hL : (ρ_ (qObj k)).inv ≫ (𝟙 (qObj k) ⊗ₘ qEtaN k) ≫ qMuN k = 𝟙 (qObj k) := ih
    rw [Category.assoc, hL, Category.assoc, qpath_right_unit_mu, id_tensorHom_id]

private noncomputable def qDropWire (q : ℕ) (j : Fin (q + 1)) : qObj (q + 1) ⟶ qObj q :=
  qPathMap (pathDropWire q j)

private lemma qDropWire_zero (j : Fin 1) :
    qDropWire 0 j = (𝟙 (𝟙_ QPath) ⊗ₘ qEpsilon) ≫ (ρ_ (𝟙_ QPath)).hom := by
  unfold qDropWire qPathMap
  refine (eqToHom_id_conj (A := 𝟙_ QPath ⊗ qpathMode) (B := 𝟙_ QPath)
    (pathToQPath.map (pathDropWire 0 j))).trans ?_
  change pathToQPath.map ((𝟙 (𝟙_ Path) ⊗ₘ pathEpsilon) ≫ (ρ_ (𝟙_ Path)).hom) = _
  rw [Functor.map_comp, pathToQPath_map_tensorHom, CategoryTheory.Functor.map_id,
    pathToQPath_epsilon, pathToQPath_map_rightUnitor_hom]; rfl

private lemma qDropWire_succ_last (q : ℕ) :
    qDropWire (q + 1) (Fin.last (q + 1)) =
      (𝟙 (qObj (q + 1)) ⊗ₘ qEpsilon) ≫ (ρ_ (qObj (q + 1))).hom := by
  unfold qDropWire qPathMap
  set P := pathToQPath.obj (pathObj (q + 1))
  let f : P ⊗ qpathMode ⟶ P := pathToQPath.map (pathDropWire (q + 1) (Fin.last (q + 1)))
  have hmap : f = (𝟙 P ⊗ₘ qEpsilon) ≫ (ρ_ P).hom := by
    have h1 := congrArg
      (pathToQPath.map (X := pathObj (q + 1) ⊗ pathMode) (Y := pathObj (q + 1)))
      (pathDropWire_succ_last q)
    refine h1.trans ?_
    rw [Functor.map_comp, pathToQPath_map_tensorHom, CategoryTheory.Functor.map_id,
      pathToQPath_epsilon, pathToQPath_map_rightUnitor_hom]; rfl
  have hq : qObj (q + 1) = P := qObj_eq (q + 1)
  have hstep : (eqToHom hq ⊗ₘ 𝟙 qpathMode) ≫ f ≫ eqToHom hq.symm =
      (𝟙 (qObj (q + 1)) ⊗ₘ qEpsilon) ≫ (ρ_ (qObj (q + 1))).hom := by
    rw [hmap, ← Category.assoc, tensorHom_comp_tensorHom_assoc, Category.comp_id, Category.id_comp]
    have hfac : eqToHom hq ⊗ₘ qEpsilon =
        (𝟙 (qObj (q + 1)) ⊗ₘ qEpsilon) ≫ (eqToHom hq ⊗ₘ 𝟙 (𝟙_ QPath)) := by
      rw [tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
    rw [hfac, Category.assoc, Category.assoc]
    have hrho := eqToHom_rightUnitor_hom hq
    rw [eqToHom_tensor_id hq] at hrho
    exact congrArg ((𝟙 (qObj (q + 1)) ⊗ₘ qEpsilon) ≫ ·) hrho
  rw [eqToHom_qObj_succ (q + 1)]
  exact hstep

private lemma qDropWire_succ_castSucc (q : ℕ) (i : Fin (q + 1)) :
    qDropWire (q + 1) i.castSucc = qDropWire q i ⊗ₘ 𝟙 qpathMode := by
  unfold qDropWire qPathMap
  let dP : pathToQPath.obj (pathObj (q + 1)) ⟶ pathToQPath.obj (pathObj q) :=
    pathToQPath.map (pathDropWire q i)
  let f : pathToQPath.obj (pathObj (q + 1)) ⊗ qpathMode ⟶
      pathToQPath.obj (pathObj q) ⊗ qpathMode :=
    pathToQPath.map (pathDropWire (q + 1) i.castSucc)
  have hmap : f = dP ⊗ₘ 𝟙 qpathMode := by
    have h1 := congrArg
      (pathToQPath.map (X := pathObj (q + 1) ⊗ pathMode) (Y := pathObj q ⊗ pathMode))
      (pathDropWire_succ_castSucc q i)
    refine h1.trans ?_
    rw [pathToQPath_map_tensorHom, CategoryTheory.Functor.map_id]; rfl
  have hstep : (eqToHom (qObj_eq (q + 1)) ⊗ₘ 𝟙 qpathMode) ≫ f ≫
        (eqToHom (qObj_eq q).symm ⊗ₘ 𝟙 qpathMode) =
      (eqToHom (qObj_eq (q + 1)) ≫ dP ≫ eqToHom (qObj_eq q).symm) ⊗ₘ 𝟙 qpathMode := by
    rw [hmap, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      Category.id_comp, Category.comp_id]
  rw [eqToHom_qObj_succ (q + 1), eqToHom_qObj_succ_symm q]
  exact hstep

private lemma qBraN_succ (q : ℕ) :
    qBraN (q + 1) = (qBraN q ⊗ₘ qBra 1) ≫ (λ_ (𝟙_ QPath)).hom := rfl

private lemma qBasisKet_muN_braN (q : ℕ) (j : Fin (q + 1)) :
    (𝟙 (qObj (q + 1)) ⊗ₘ qBasisKet (q + 1) j) ≫ qMuN (q + 1) ≫ qBraN (q + 1) =
      (ρ_ (qObj (q + 1))).hom ≫ qDropWire q j ≫ qBraN q := by
  induction q with
  | zero =>
    have hj : j = Fin.last 0 := Fin.ext (by omega)
    subst hj
    rw [qBasisKet_succ_last, qMuN_succ, qMuN_zero, qDropWire_zero, qBraN_succ]
    change (𝟙 (qObj 0 ⊗ qpathMode) ⊗ₘ (λ_ (𝟙_ QPath)).inv ≫ (qEtaN 0 ⊗ₘ qKet 1)) ≫
        (qTensorMu 0 ≫ ((λ_ (𝟙_ QPath)).hom ⊗ₘ qMu)) ≫
        (qBraN 0 ⊗ₘ qBra 1) ≫ (λ_ (𝟙_ QPath)).hom =
      (ρ_ (qObj 0 ⊗ qpathMode)).hom ≫
        ((𝟙 (𝟙_ QPath) ⊗ₘ qEpsilon) ≫ (ρ_ (𝟙_ QPath)).hom) ≫ 𝟙 (𝟙_ QPath)
    have hts := q_tensorMu_states_right 0 (qEtaN 0) (qKet 1) (q_braiding_nat_etaN 0)
    rw [← Category.assoc (𝟙 _ ⊗ₘ _), ← Category.assoc _ (qTensorMu 0), hts]
    simp only [Category.assoc, Category.comp_id]
    rw [tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom_assoc]
    simp only [Category.assoc]
    rw [qEtaN_zero, id_tensorHom_id, Category.id_comp, qpath_id_ket_mu_bra, Iso.inv_hom_id_assoc]
    congr 1
    have hcoh : (ρ_ (𝟙_ QPath)).inv ≫ (λ_ (𝟙_ QPath)).hom ≫ qBraN 0 = 𝟙 (𝟙_ QPath) := by
      dsimp only [qBraN]; rw [Category.comp_id]; monoidal_coherence
    have hcoh2 : (λ_ (𝟙_ QPath)).hom = (ρ_ (𝟙_ QPath)).hom := by monoidal_coherence
    rw [hcoh, hcoh2]
  | succ q ih =>
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · rw [qBasisKet_succ_last, qMuN_succ, qDropWire_succ_last, qBraN_succ (q + 1)]
      change (𝟙 (qObj (q + 1) ⊗ qpathMode) ⊗ₘ (λ_ (𝟙_ QPath)).inv ≫ (qEtaN (q + 1) ⊗ₘ qKet 1)) ≫
          (qTensorMu (q + 1) ≫ (qMuN (q + 1) ⊗ₘ qMu)) ≫
          (qBraN (q + 1) ⊗ₘ qBra 1) ≫ (λ_ (𝟙_ QPath)).hom =
        (ρ_ (qObj (q + 1) ⊗ qpathMode)).hom ≫
          ((𝟙 (qObj (q + 1)) ⊗ₘ qEpsilon) ≫ (ρ_ (qObj (q + 1))).hom) ≫ qBraN (q + 1)
      have hts := q_tensorMu_states_right (q + 1) (qEtaN (q + 1)) (qKet 1)
        (q_braiding_nat_etaN (q + 1))
      rw [← Category.assoc (𝟙 _ ⊗ₘ _), ← Category.assoc _ (qTensorMu (q + 1)), hts]
      simp only [Category.assoc]
      rw [tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
        tensorHom_comp_tensorHom_assoc]
      simp only [Category.assoc]
      rw [qpath_id_ket_mu_bra, Iso.inv_hom_id_assoc]
      have hL : (ρ_ (qObj (q + 1))).inv ≫
            (𝟙 (qObj (q + 1)) ⊗ₘ qEtaN (q + 1)) ≫ qMuN (q + 1) ≫ qBraN (q + 1) =
          qBraN (q + 1) := by
        rw [← Category.assoc (𝟙 _ ⊗ₘ _), ← Category.assoc (ρ_ _).inv, qMuN_unit_right,
          Category.id_comp]
      rw [hL]
      congr 1
      calc (qBraN (q + 1) ⊗ₘ qEpsilon) ≫ (λ_ (𝟙_ QPath)).hom
          = (𝟙 (qObj (q + 1)) ⊗ₘ qEpsilon) ≫ (qBraN (q + 1) ⊗ₘ 𝟙 (𝟙_ QPath)) ≫
              (ρ_ (𝟙_ QPath)).hom := by
              have hu : (λ_ (𝟙_ QPath)).hom = (ρ_ (𝟙_ QPath)).hom := by monoidal_coherence
              rw [hu, tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id]
        _ = (𝟙 (qObj (q + 1)) ⊗ₘ qEpsilon) ≫ (ρ_ (qObj (q + 1))).hom ≫ qBraN (q + 1) := by
              rw [tensorHom_id, rightUnitor_naturality]
    · rw [qBasisKet_succ_castSucc, qMuN_succ, qDropWire_succ_castSucc, qBraN_succ (q + 1),
        qBraN_succ q]
      change (𝟙 (qObj (q + 1) ⊗ qpathMode) ⊗ₘ
            (λ_ (𝟙_ QPath)).inv ≫ (qBasisKet (q + 1) i ⊗ₘ qEta)) ≫
          (qTensorMu (q + 1) ≫ (qMuN (q + 1) ⊗ₘ qMu)) ≫
          (qBraN (q + 1) ⊗ₘ qBra 1) ≫ (λ_ (𝟙_ QPath)).hom =
        (ρ_ (qObj (q + 1) ⊗ qpathMode)).hom ≫
          (qDropWire q i ⊗ₘ 𝟙 qpathMode) ≫ (qBraN q ⊗ₘ qBra 1) ≫ (λ_ (𝟙_ QPath)).hom
      have hts := q_tensorMu_states_right (q + 1) (qBasisKet (q + 1) i) qEta
        (q_braiding_nat_basisKet (q + 1) i)
      rw [← Category.assoc (𝟙 _ ⊗ₘ _), ← Category.assoc _ (qTensorMu (q + 1)), hts]
      simp only [Category.assoc]
      rw [tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
        tensorHom_comp_tensorHom_assoc]
      simp only [Category.assoc]
      have hL : (ρ_ (qObj (q + 1))).inv ≫
            (𝟙 (qObj (q + 1)) ⊗ₘ qBasisKet (q + 1) i) ≫ qMuN (q + 1) ≫ qBraN (q + 1) =
          qDropWire q i ≫ qBraN q := by
        rw [ih i, Iso.inv_hom_id_assoc]
      have hR : (ρ_ qpathMode).inv ≫ (𝟙 qpathMode ⊗ₘ qEta) ≫ qMu ≫ qBra 1 = qBra 1 := by
        rw [← Category.assoc (𝟙 qpathMode ⊗ₘ qEta), ← Category.assoc (ρ_ qpathMode).inv,
          qpath_right_unit_mu, Category.id_comp]
      rw [hL, hR]
      congr 1
      rw [← Category.id_comp (qBra 1), ← tensorHom_comp_tensorHom_assoc, Category.id_comp]

private lemma qPathMap_matrixDiag_succ (p q : ℕ) (M : Matrix (Fin (p + 1)) (Fin q) ℂ) :
    qPathMap (matrixDiag (p + 1) q M) =
      (qPathMap (matrixDiag p q (Matrix.of fun i j ↦ M i.castSucc j)) ⊗ₘ
        qRowDiag q (fun j ↦ M (Fin.last p) j)) ≫ qMuN q := by
  unfold qPathMap qRowDiag qMuN
  let M' : Matrix (Fin p) (Fin q) ℂ := Matrix.of fun i j ↦ M i.castSucc j
  let r : Fin q → ℂ := fun j ↦ M (Fin.last p) j
  let dM : pathToQPath.obj (pathObj p) ⟶ pathToQPath.obj (pathObj q) :=
    pathToQPath.map (matrixDiag p q M')
  let rM : qpathMode ⟶ pathToQPath.obj (pathObj q) := pathToQPath.map (rowDiag q r)
  let mQ : pathToQPath.obj (pathObj q) ⊗ pathToQPath.obj (pathObj q) ⟶
      pathToQPath.obj (pathObj q) := pathToQPath.map (pathMuN q)
  let f : pathToQPath.obj (pathObj p) ⊗ qpathMode ⟶ pathToQPath.obj (pathObj q) :=
    pathToQPath.map (matrixDiag (p + 1) q M)
  have hmap : f = (dM ⊗ₘ rM) ≫ mQ := by
    change pathToQPath.map ((matrixDiag p q M' ⊗ₘ rowDiag q r) ≫ pathMuN q) = _
    rw [Functor.map_comp, pathToQPath_map_tensorHom]; rfl
  have hstep : (eqToHom (qObj_eq p) ⊗ₘ 𝟙 qpathMode) ≫ f ≫ eqToHom (qObj_eq q).symm =
      ((eqToHom (qObj_eq p) ≫ dM ≫ eqToHom (qObj_eq q).symm) ⊗ₘ (rM ≫ eqToHom (qObj_eq q).symm)) ≫
        (eqToHom (qObj_eq q) ⊗ₘ eqToHom (qObj_eq q)) ≫ mQ ≫ eqToHom (qObj_eq q).symm := by
    have hL : (eqToHom (qObj_eq p) ⊗ₘ 𝟙 qpathMode) ≫ f ≫ eqToHom (qObj_eq q).symm =
        ((eqToHom (qObj_eq p) ≫ dM) ⊗ₘ rM) ≫ mQ ≫ eqToHom (qObj_eq q).symm := by
      rw [hmap, ← Category.assoc, tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.assoc]
    have hR : ((eqToHom (qObj_eq p) ≫ dM ≫ eqToHom (qObj_eq q).symm) ⊗ₘ
          (rM ≫ eqToHom (qObj_eq q).symm)) ≫
          (eqToHom (qObj_eq q) ⊗ₘ eqToHom (qObj_eq q)) ≫ mQ ≫ eqToHom (qObj_eq q).symm =
        ((eqToHom (qObj_eq p) ≫ dM) ⊗ₘ rM) ≫ mQ ≫ eqToHom (qObj_eq q).symm := by
      rw [tensorHom_comp_tensorHom_assoc, Category.assoc, Category.assoc, eqToHom_trans,
        eqToHom_refl, Category.comp_id, Category.assoc, eqToHom_trans, eqToHom_refl,
        Category.comp_id]
    exact hL.trans hR.symm
  rw [eqToHom_qObj_succ p]
  exact hstep

/-- **Diagrammatic permanent evaluation in `QPath` (`main.tex:615-626`)**: every normal-form
bipartite closed diagram `bipartiteClosedDiagram p q M` evaluates algebraically inside `QPath` to
the perfect-matching weight sum of the weighted bipartite graph `⟨M⟩` times `𝟙 (𝟙_ QPath)`. -/
theorem bipartiteClosedDiagram_eq (p q : ℕ) (M : Matrix (Fin p) (Fin q) ℂ) :
    bipartiteClosedDiagram p q M = perfectMatchingWeightSum ⟨M⟩ • 𝟙 (𝟙_ QPath) := by
  induction p generalizing q with
  | zero =>
    cases q with
    | zero =>
      rw [bipartiteClosedDiagram_eq_qPathMap]
      change 𝟙 (𝟙_ QPath) ≫ qPathMap (m := 0) (n := 0) (pathEtaN 0) ≫ 𝟙 (𝟙_ QPath) = _
      rw [qEtaN_eq_qPathMap 0, qEtaN_zero, Category.id_comp, Category.comp_id]
      have hp : perfectMatchingWeightSum (⟨M⟩ : WeightedBipartiteGraph 0 0) = 1 := by
        rw [perfectMatchingWeightSum_eq_permanent]
        simp [Matrix.permanent]
      rw [hp, one_smul]
    | succ q' =>
      rw [bipartiteClosedDiagram_eq_qPathMap]
      change 𝟙 (𝟙_ QPath) ≫ qPathMap (m := 0) (n := q' + 1) (pathEtaN (q' + 1)) ≫ qBraN (q' + 1) = _
      rw [qEtaN_eq_qPathMap (q' + 1), Category.id_comp, qEtaN_comp_qBraN_succ,
        perfectMatchingWeightSum_eq_zero_of_ne ⟨M⟩ (Nat.zero_ne_add_one q'), zero_smul]
  | succ p ih =>
    cases q with
    | zero =>
      rw [bipartiteClosedDiagram_eq_qPathMap, qPathMap_matrixDiag_succ]
      dsimp only [qKetN, qBraN]
      rw [Category.comp_id, Category.assoc, tensorHom_comp_tensorHom_assoc]
      have hrow0 : qKet 1 ≫ qRowDiag 0 (fun j ↦ M (Fin.last p) j) = 0 := by
        rw [qKet_one_comp_qRowDiag, Finset.univ_eq_empty, Finset.sum_empty]
      rw [hrow0, qpath_tensor_zero, Limits.zero_comp, Limits.comp_zero,
        perfectMatchingWeightSum_eq_zero_of_ne ⟨M⟩ (Nat.succ_ne_zero p), zero_smul]
    | succ q' =>
      rw [bipartiteClosedDiagram_eq_qPathMap, qPathMap_matrixDiag_succ]
      dsimp only [qKetN]
      set M' : Matrix (Fin p) (Fin (q' + 1)) ℂ := Matrix.of fun i j ↦ M i.castSucc j
      set r : Fin (q' + 1) → ℂ := fun j ↦ M (Fin.last p) j
      rw [Category.assoc, Category.assoc, tensorHom_comp_tensorHom_assoc, qKet_one_comp_qRowDiag,
        qpath_tensor_sum, Preadditive.sum_comp, Preadditive.comp_sum]
      have hterm : ∀ j : Fin (q' + 1),
          (λ_ (𝟙_ QPath)).inv ≫
              ((qKetN p ≫ qPathMap (matrixDiag p (q' + 1) M')) ⊗ₘ
                (r j • qBasisKet (q' + 1) j)) ≫
              qMuN (q' + 1) ≫ qBraN (q' + 1) =
            (M (Fin.last p) j *
              perfectMatchingWeightSum ⟨M.submatrix Fin.castSucc j.succAbove⟩) • 𝟙 (𝟙_ QPath) := by
        intro j
        rw [qpath_tensor_smul, Linear.smul_comp, Linear.comp_smul]
        have hfactor : (qKetN p ≫ qPathMap (matrixDiag p (q' + 1) M')) ⊗ₘ
              qBasisKet (q' + 1) j =
            ((qKetN p ≫ qPathMap (matrixDiag p (q' + 1) M')) ⊗ₘ 𝟙 (𝟙_ QPath)) ≫
              (𝟙 (qObj (q' + 1)) ⊗ₘ qBasisKet (q' + 1) j) := by
          rw [tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
        rw [hfactor, Category.assoc, qBasisKet_muN_braN q' j,
          ← Category.assoc _ (ρ_ (qObj (q' + 1))).hom, tensorHom_id, rightUnitor_naturality,
          ← Category.assoc (λ_ (𝟙_ QPath)).inv]
        have hcoh : (λ_ (𝟙_ QPath)).inv ≫ (ρ_ (𝟙_ QPath)).hom = 𝟙 (𝟙_ QPath) := by
          monoidal_coherence
        rw [← Category.assoc (λ_ (𝟙_ QPath)).inv (ρ_ (𝟙_ QPath)).hom, hcoh, Category.id_comp,
          Category.assoc]
        have hdrop : qPathMap (matrixDiag p (q' + 1) M') ≫ qDropWire q' j =
            qPathMap (matrixDiag p q' (M.submatrix Fin.castSucc j.succAbove)) := by
          unfold qDropWire
          rw [← qPathMap_comp, matrixDiag_comp_pathDropWire]; rfl
        rw [← Category.assoc (qPathMap _), hdrop, ← bipartiteClosedDiagram_eq_qPathMap,
          ih q' (M.submatrix Fin.castSucc j.succAbove), smul_smul]
      rw [Finset.sum_congr rfl (fun j _ ↦ hterm j), ← Finset.sum_smul]
      by_cases hpq : p = q'
      · subst hpq
        rw [perfectMatchingWeightSum_eq_permanent ⟨M⟩]
        congr 1
        have hperm : ∀ j : Fin (p + 1),
            perfectMatchingWeightSum ⟨M.submatrix Fin.castSucc j.succAbove⟩ =
              (M.submatrix (Fin.last p).succAbove j.succAbove).permanent := by
          intro j
          rw [perfectMatchingWeightSum_eq_permanent]
          congr 2; ext i c; simp [Fin.succAbove_last]
        simp_rw [hperm]
        rw [← Matrix.permanent_transpose, Matrix.permanent_succ_column Mᵀ (Fin.last p)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Matrix.transpose_apply, ← Matrix.permanent_transpose]
        rfl
      · have hne : p + 1 ≠ q' + 1 := fun h ↦ hpq (Nat.succ.inj h)
        rw [perfectMatchingWeightSum_eq_zero_of_ne ⟨M⟩ hne]
        congr 1
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [perfectMatchingWeightSum_eq_zero_of_ne _ hpq, mul_zero]

/-- **Perfect-matching formula (`main.tex:607-610`, `\ref{eq-perfect-matchings}`)**: for any normal
form `(G, N)`, the bosonic scalar $\mathcal{B}(N \cdot d_G)$ equals
$N \sum_M \prod_{e \in M} w_e$. -/
theorem qpath_bipartiteClosed_eq_perfectMatchingWeightSum {p q : ℕ} (N : ℂ)
    (G : WeightedBipartiteGraph p q) :
    qpathBosonicScalar (N • bipartiteClosedDiagram p q G.weight) =
      N * perfectMatchingWeightSum G := by
  rw [bipartiteClosedDiagram_eq, smul_smul, qpathBosonicScalar_smul, qpathBosonicScalar_id,
    mul_one]

/-- **Equation `\ref{eq-perfect-matchings}` for any closed raw diagram (`main.tex:603-610`)**:
if a closed diagram $d : I \to I$ reduces in `QPathNorm` to $(G, N)$, then in $\mathbf{QPath}$ it
reduces to $(N \sum_M \prod_{e \in M} w_e) \cdot \mathrm{id}_I$ and its bosonic amplitude satisfies
$\mathcal{B}(d) = N \sum_M \prod_{e \in M} w_e$. -/
theorem qpath_closed_perfect_matching_formula (d : 𝟙_ QPathRaw ⟶ 𝟙_ QPathRaw)
    {p q : ℕ} {N : ℂ} {G : WeightedBipartiteGraph p q}
    (hnorm : toQPathNorm.map (qpathRawToLin.map d) = N • bipartiteClosedDiagramNorm p q G.weight) :
    toQPath.map (qpathRawToLin.map d) = (N * perfectMatchingWeightSum G) • 𝟙 (𝟙_ QPath) ∧
      qpathBosonicScalar (toQPath.map (qpathRawToLin.map d)) = N * perfectMatchingWeightSum G := by
  have hd : toQPath.map (qpathRawToLin.map d) = N • bipartiteClosedDiagram p q G.weight := by
    have h1 : qpathNormToQPath.map (toQPathNorm.map (qpathRawToLin.map d)) =
        qpathNormToQPath.map (N • bipartiteClosedDiagramNorm p q G.weight) :=
      congrArg qpathNormToQPath.map hnorm
    exact h1.trans ((qpathNormToQPath_map_smul N (bipartiteClosedDiagramNorm p q G.weight)).trans
      (congrArg (N • ·) (qpathNormToQPath_bipartiteClosedDiagramNorm p q G.weight)))
  refine ⟨hd.trans (by rw [bipartiteClosedDiagram_eq, smul_smul]),
    (congrArg qpathBosonicScalar hd).trans (qpath_bipartiteClosed_eq_perfectMatchingWeightSum N G)⟩

/-- Every closed morphism $d : I \to I$ in $\mathbf{QPath}$ is provably equal inside
$\mathbf{QPath}$ to its bosonic scalar $\mathcal{B}(d)(1)$ times $\mathrm{id}_I$. -/
theorem qpath_closed_eq_scalar (d : 𝟙_ QPath ⟶ 𝟙_ QPath) :
    d = qpathBosonicScalar d • 𝟙 (𝟙_ QPath) := by
  obtain ⟨f, rfl⟩ := toQPath.map_surjective d
  have hex : ∃ c : ℂ, toQPath.map f = c • 𝟙 (𝟙_ QPath) := by
    let f' : (𝟙_ QPathRaw ⟶ 𝟙_ QPathRaw) →₀ ℂ := f
    change ∃ c : ℂ, toQPath.map f' = c • 𝟙 (𝟙_ QPath)
    induction f' using Finsupp.induction_linear with
    | zero => exact ⟨0, by rw [Functor.map_zero, zero_smul]⟩
    | add f₁ f₂ ih₁ ih₂ =>
      obtain ⟨c₁, hc₁⟩ := ih₁
      obtain ⟨c₂, hc₂⟩ := ih₂
      exact ⟨c₁ + c₂, by rw [Functor.map_add, hc₁, hc₂, add_smul]⟩
    | single r a =>
      obtain ⟨p, q, N, G, hnorm⟩ := qpath_closed_normal_form r
      let gr : 𝟙_ QPathLin ⟶ 𝟙_ QPathLin := qpathRawToLin.map r
      have hsmul : (Finsupp.single r a : 𝟙_ QPathLin ⟶ 𝟙_ QPathLin) = a • gr := by
        ext x
        change Finsupp.single r a x = a * Finsupp.single r 1 x
        by_cases hx : x = r <;> simp [hx]
      refine ⟨a * (N * perfectMatchingWeightSum G), ?_⟩
      change toQPath.map (Finsupp.single r a : 𝟙_ QPathLin ⟶ 𝟙_ QPathLin) = _
      rw [hsmul, Functor.map_smul]
      exact (congrArg (a • ·) (qpath_closed_perfect_matching_formula r hnorm).1).trans
        (smul_smul _ _ _)
  obtain ⟨c, hc⟩ := hex
  have hsc : qpathBosonicScalar (toQPath.map f) = c := by
    rw [hc, qpathBosonicScalar_smul, qpathBosonicScalar_id, mul_one]
  rw [hsc]
  exact hc

/-- **Theorem 4.1 (Completeness of $\mathbf{QPath}$ for Closed Diagrams, `main.tex:603-611`)**:
for any two closed diagrams $d, d' : I \to I$ in $\mathbf{QPath}$, their bosonic Fock
interpretations agree if and only if $d$ and $d'$ are equal under the $\mathbf{QPath}$ rewrite
rules. -/
theorem qpath_closed_complete (d d' : 𝟙_ QPath ⟶ 𝟙_ QPath) :
    qpathBosonicInterp.map d = qpathBosonicInterp.map d' ↔ d = d' := by
  constructor
  · intro h
    rw [qpathBosonicInterp_map_closed_eq_iff] at h
    rw [qpath_closed_eq_scalar d, qpath_closed_eq_scalar d', h]
  · intro h
    rw [h]

/-- **Example 4.3 (`main.tex:632-643`)**: for a generic 3-photon event described by a $3 \times 3$
weight matrix $M$, the normal-form closed diagram `bipartiteClosedDiagram 3 3 M` reduces inside
$\mathbf{QPath}$ to the sum of the $3! = 6$ perfect-matching weight products, i.e., the permanent
of $M$. -/
theorem qpath_three_photon_example (M : Matrix (Fin 3) (Fin 3) ℂ) :
    bipartiteClosedDiagram 3 3 M =
      (M 0 0 * (M 1 1 * M 2 2 + M 2 1 * M 1 2) +
       M 1 0 * (M 0 1 * M 2 2 + M 2 1 * M 0 2) +
       M 2 0 * (M 0 1 * M 1 2 + M 1 1 * M 0 2)) • 𝟙 (𝟙_ QPath) := by
  rw [bipartiteClosedDiagram_eq, perfectMatchingWeightSum_eq_permanent,
    PaperLib.Matrix.permanent_fin_three]

/-- Scalar bosonic amplitude of Example 4.3 (`main.tex:632-643`). -/
theorem qpath_three_photon_example_scalar (M : Matrix (Fin 3) (Fin 3) ℂ) :
    qpathBosonicScalar (bipartiteClosedDiagram 3 3 M) =
      M 0 0 * (M 1 1 * M 2 2 + M 2 1 * M 1 2) +
      M 1 0 * (M 0 1 * M 2 2 + M 2 1 * M 0 2) +
      M 2 0 * (M 0 1 * M 1 2 + M 1 1 * M 0 2) := by
  rw [qpath_three_photon_example, qpathBosonicScalar_smul, qpathBosonicScalar_id, mul_one]

/-- Non-degenerate concrete witness for `WeightedBipartiteGraph`, `perfectMatchingWeightSum`, and
`qpath_three_photon_example` on a $3 \times 3$ matrix with nonzero permanent. -/
theorem qpath_three_photon_witness :
    let M : Matrix (Fin 3) (Fin 3) ℂ := !![1, 2, 0; 0, 3, 4; 5, 0, 6]
    perfectMatchingWeightSum ⟨M⟩ = 58 ∧
      qpathBosonicScalar (bipartiteClosedDiagram 3 3 M) = 58 := by
  refine ⟨?_, ?_⟩
  · rw [perfectMatchingWeightSum_eq_permanent, PaperLib.Matrix.permanent_fin_three]
    norm_num
  · rw [qpath_three_photon_example_scalar]
    norm_num

end

end Papers.arxiv_2204_12985

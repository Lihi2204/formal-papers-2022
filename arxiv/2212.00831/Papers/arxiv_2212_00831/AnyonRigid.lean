module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Willie Aboumrad, "Quantum computing with
   anyons: an $F$-matrix and braid calculator", arXiv:2212.00831,
   https://arxiv.org/abs/2212.00831. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_00831.AnyonCategory
public import TauCeti.CategoryTheory.Monoidal.Rigid.DualFunctor

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Positive

/-!
# Duality and Rigidity Structure on `AnyonCat A`

This module equips the semisimple $\mathbb{C}$-linear monoidal category `AnyonCat A` of a
multiplicity-free anyon system `A` with right duality `anyonDualObj`, evaluation/coevaluation maps
`anyonEval` and `anyonCoeval`, unconditional nonvanishing of vacuum diagonal $6j$-entries
(`vacuum_diag_ne_zero`), exact pairings `anyonExactPairing`, `RightRigidCategory`, and full
`RigidCategory`.

## Main declarations

* `Papers.arxiv_2212_00831.idxCast` and unitor/whisker matrix helpers
  (`anyonLeftUnitor_hom_mat_simple`, `anyonRightUnitor_hom_mat_simple`,
  `anyonLeftUnitor_inv_mat_simple`, `anyonRightUnitor_inv_mat_simple`,
  `anyon_whiskerLeft_mul_apply`, `anyon_whiskerRight_mul_apply`).
* `Papers.arxiv_2212_00831.anyonDualObj`, `Papers.arxiv_2212_00831.anyonDualSimpleIso`,
  `Papers.arxiv_2212_00831.anyonDoubleDualObjIso`: dual objects, simple dual identification, and
  double-dual isomorphism scaled by `A.pivotal`.
* `Papers.arxiv_2212_00831.anyonCoeval`, `Papers.arxiv_2212_00831.anyonEval`,
  `Papers.arxiv_2212_00831.vacuum_diag_ne_zero`, `Papers.arxiv_2212_00831.anyonExactPairing`,
  `Papers.arxiv_2212_00831.anyonRightRigidCategory`, and
  `Papers.arxiv_2212_00831.anyonRigidCategory`: birth/death duality morphisms and rigidity.
* `Papers.arxiv_2212_00831.anyon_rightAdjointMate_mat_apply`: matrix entries of the right
  adjoint mate `fᘁ`.

## Source correspondence

* `source/anyon_systems.tex` (Subsection 2.1, lines 455–471): `anyonDualObj`, `anyonCoeval`,
  `anyonEval`, `anyonRightRigidCategory`, and `anyonRigidCategory`.
-/

public section

namespace Papers.arxiv_2212_00831

noncomputable section

open CategoryTheory MonoidalCategory ExactPairing
open scoped Matrix

universe u

section DualityAndRigidity

variable {I : Type u} [Fintype I] [DecidableEq I]

/-- Equivalence casting sector multiplicity indices along an equality of labels `c₁ = c₂`. -/
@[expose]
def idxCast {A : AnyonSystem I} (X : AnyonCat A) {c₁ c₂ : I} (h : c₁ = c₂) :
    X.Idx c₁ ≃ X.Idx c₂ where
  toFun x := h ▸ x
  invFun y := h.symm ▸ y
  left_inv x := by subst h; rfl
  right_inv y := by subst h; rfl

@[simp]
theorem idxCast_rfl {A : AnyonSystem I} (X : AnyonCat A) {c : I} (x : X.Idx c) :
    idxCast X rfl x = x := (rfl)

private def basisIncl {A : AnyonSystem I} (X : AnyonCat A) {c : I} (x : X.Idx c) :
    simpleObj A c ⟶ X where
  mat d := Matrix.of fun q _ ↦ if h : d = c then if h ▸ q = x then 1 else 0 else 0

@[simp]
private lemma basisIncl_mat_apply {A : AnyonSystem I} (X : AnyonCat A) {c : I} (x : X.Idx c)
    (q : X.Idx c) (u : (simpleObj A c).Idx c) :
    (basisIncl X x).mat c q u = if q = x then 1 else 0 := by
  simp [basisIncl]

/-- Matrix entries of `(anyonLeftUnitor X).hom` on the canonical simple vacuum index. -/
lemma anyonLeftUnitor_hom_mat_simple {A : AnyonSystem I} (X : AnyonCat A) {c : I}
    (hadm : A.AdmissibleTriple A.one c c) (y x : X.Idx c) :
    (anyonLeftUnitor X).hom.mat c y ⟨A.one, c, hadm, simpleIdx A A.one, x⟩ =
      if x = y then 1 else 0 := by
  have hnat := leftUnitor_naturality (basisIncl X x)
  have hmat := congrArg (fun f ↦ f.mat c y ⟨A.one, c, hadm, simpleIdx A A.one, simpleIdx A c⟩)
    hnat
  simp only [comp_mat, leftUnitor_hom_eq, whiskerLeft_eq_anyonTensorHom,
    Matrix.mul_apply] at hmat
  have hlhs : (∑ p : TensorIdx A (simpleObj A A.one) X c,
      (anyonLeftUnitor X).hom.mat c y p *
        (anyonTensorHom (𝟙 (simpleObj A A.one)) (basisIncl X x)).mat c p
          ⟨A.one, c, hadm, simpleIdx A A.one, simpleIdx A c⟩) =
      (anyonLeftUnitor X).hom.mat c y ⟨A.one, c, hadm, simpleIdx A A.one, x⟩ := by
    rw [Finset.sum_eq_single ⟨A.one, c, hadm, simpleIdx A A.one, x⟩]
    · simp [anyonTensorHom_mat_apply]
    · intro p _ hp
      simp only [anyonTensorHom_mat_apply]
      split_ifs with hL hR
      · rcases p with ⟨pa, pb, padm, pu, py⟩
        dsimp only at hL hR; cases hL; cases hR
        by_cases hy : py = x
        · subst hy
          have : pu = simpleIdx A A.one := Subsingleton.elim _ _
          subst this; exact absurd rfl hp
        · simp [hy]
      all_goals simp
    · intro h; exact absurd (Finset.mem_univ _) h
  have hrhs : (∑ z : (simpleObj A c).Idx c,
      (basisIncl X x).mat c y z * (anyonLeftUnitor (simpleObj A c)).hom.mat c z
        ⟨A.one, c, hadm, simpleIdx A A.one, simpleIdx A c⟩) =
      if x = y then 1 else 0 := by
    rw [Finset.sum_eq_single (simpleIdx A c)]
    · have hsub : leftUnitIdxEquiv A (simpleObj A c) c
          ⟨A.one, c, hadm, simpleIdx A A.one, simpleIdx A c⟩ = simpleIdx A c :=
        Subsingleton.elim _ _
      simp [anyonLeftUnitor_hom_mat_apply, hsub, eq_comm]
    · intro z _ hz; exact absurd (Subsingleton.elim z (simpleIdx A c)) hz
    · intro h; exact absurd (Finset.mem_univ _) h
  change (∑ p : TensorIdx A (simpleObj A A.one) X c,
      (anyonLeftUnitor X).hom.mat c y p *
        (anyonTensorHom (𝟙 (simpleObj A A.one)) (basisIncl X x)).mat c p
          ⟨A.one, c, hadm, simpleIdx A A.one, simpleIdx A c⟩) =
    ∑ z : (simpleObj A c).Idx c,
      (basisIncl X x).mat c y z * (anyonLeftUnitor (simpleObj A c)).hom.mat c z
        ⟨A.one, c, hadm, simpleIdx A A.one, simpleIdx A c⟩ at hmat
  rw [hlhs, hrhs] at hmat
  exact hmat

/-- Matrix entries of `(anyonRightUnitor X).hom` on the canonical simple vacuum index. -/
lemma anyonRightUnitor_hom_mat_simple {A : AnyonSystem I} (X : AnyonCat A) {c : I}
    (hadm : A.AdmissibleTriple c A.one c) (y x : X.Idx c) :
    (anyonRightUnitor X).hom.mat c y ⟨c, A.one, hadm, x, simpleIdx A A.one⟩ =
      if x = y then 1 else 0 := by
  have hnat := rightUnitor_naturality (basisIncl X x)
  have hmat := congrArg (fun f ↦ f.mat c y ⟨c, A.one, hadm, simpleIdx A c, simpleIdx A A.one⟩)
    hnat
  simp only [comp_mat, rightUnitor_hom_eq, whiskerRight_eq_anyonTensorHom,
    Matrix.mul_apply] at hmat
  have hlhs : (∑ p : TensorIdx A X (simpleObj A A.one) c,
      (anyonRightUnitor X).hom.mat c y p *
        (anyonTensorHom (basisIncl X x) (𝟙 (simpleObj A A.one))).mat c p
          ⟨c, A.one, hadm, simpleIdx A c, simpleIdx A A.one⟩) =
      (anyonRightUnitor X).hom.mat c y ⟨c, A.one, hadm, x, simpleIdx A A.one⟩ := by
    rw [Finset.sum_eq_single ⟨c, A.one, hadm, x, simpleIdx A A.one⟩]
    · simp [anyonTensorHom_mat_apply]
    · intro p _ hp
      simp only [anyonTensorHom_mat_apply]
      split_ifs with hL hR
      · rcases p with ⟨pa, pb, padm, px, pu⟩
        dsimp only at hL hR; cases hL; cases hR
        by_cases hx : px = x
        · subst hx
          have : pu = simpleIdx A A.one := Subsingleton.elim _ _
          subst this; exact absurd rfl hp
        · simp [hx]
      all_goals simp
    · intro h; exact absurd (Finset.mem_univ _) h
  have hrhs : (∑ z : (simpleObj A c).Idx c,
      (basisIncl X x).mat c y z * (anyonRightUnitor (simpleObj A c)).hom.mat c z
        ⟨c, A.one, hadm, simpleIdx A c, simpleIdx A A.one⟩) =
      if x = y then 1 else 0 := by
    rw [Finset.sum_eq_single (simpleIdx A c)]
    · have hsub : rightUnitIdxEquiv A (simpleObj A c) c
          ⟨c, A.one, hadm, simpleIdx A c, simpleIdx A A.one⟩ = simpleIdx A c :=
        Subsingleton.elim _ _
      simp [anyonRightUnitor_hom_mat_apply, hsub, eq_comm]
    · intro z _ hz; exact absurd (Subsingleton.elim z (simpleIdx A c)) hz
    · intro h; exact absurd (Finset.mem_univ _) h
  change (∑ p : TensorIdx A X (simpleObj A A.one) c,
      (anyonRightUnitor X).hom.mat c y p *
        (anyonTensorHom (basisIncl X x) (𝟙 (simpleObj A A.one))).mat c p
          ⟨c, A.one, hadm, simpleIdx A c, simpleIdx A A.one⟩) =
    ∑ z : (simpleObj A c).Idx c,
      (basisIncl X x).mat c y z * (anyonRightUnitor (simpleObj A c)).hom.mat c z
        ⟨c, A.one, hadm, simpleIdx A c, simpleIdx A A.one⟩ at hmat
  rw [hlhs, hrhs] at hmat
  exact hmat

/-- Matrix entries of `(anyonLeftUnitor X).inv` on the canonical simple vacuum index. -/
lemma anyonLeftUnitor_inv_mat_simple {A : AnyonSystem I} (X : AnyonCat A) {c : I}
    (hadm : A.AdmissibleTriple A.one c c) (y x : X.Idx c) :
    (anyonLeftUnitor X).inv.mat c ⟨A.one, c, hadm, simpleIdx A A.one, y⟩ x =
      if x = y then 1 else 0 := by
  have hhom := anyonLeftUnitor_hom_mat_simple X hadm y y
  simp only [↓reduceIte, anyonLeftUnitor_hom_mat_apply] at hhom
  have heq : leftUnitIdxEquiv A X c ⟨A.one, c, hadm, simpleIdx A A.one, y⟩ = y := by
    by_contra hne
    simp [hne] at hhom
  simp only [anyonLeftUnitor_inv_mat_apply]
  have : (leftUnitIdxEquiv A X c).symm x = ⟨A.one, c, hadm, simpleIdx A A.one, y⟩ ↔ x = y := by
    rw [Equiv.symm_apply_eq, heq]
  simp [this]

/-- Matrix entries of `(anyonRightUnitor X).inv` on the canonical simple vacuum index. -/
lemma anyonRightUnitor_inv_mat_simple {A : AnyonSystem I} (X : AnyonCat A) {c : I}
    (hadm : A.AdmissibleTriple c A.one c) (y x : X.Idx c) :
    (anyonRightUnitor X).inv.mat c ⟨c, A.one, hadm, y, simpleIdx A A.one⟩ x =
      if x = y then 1 else 0 := by
  have hhom := anyonRightUnitor_hom_mat_simple X hadm y y
  simp only [↓reduceIte, anyonRightUnitor_hom_mat_apply] at hhom
  have heq : rightUnitIdxEquiv A X c ⟨c, A.one, hadm, y, simpleIdx A A.one⟩ = y := by
    by_contra hne
    simp [hne] at hhom
  simp only [anyonRightUnitor_inv_mat_apply]
  have : (rightUnitIdxEquiv A X c).symm x = ⟨c, A.one, hadm, y, simpleIdx A A.one⟩ ↔ x = y := by
    rw [Equiv.symm_apply_eq, heq]
  simp [this]

/-- Right (and left) dual object `X*` in `AnyonCat A`, with `Idx c := X.Idx (A.dual c)`. -/
abbrev anyonDualObj {A : AnyonSystem I} (X : AnyonCat A) : AnyonCat A where
  Idx c := X.Idx (A.dual c)

/-- Canonical isomorphism `(simpleObj A a)* ≅ simpleObj A (A.dual a)`. -/
def anyonDualSimpleIso (A : AnyonSystem I) (a : I) :
    anyonDualObj (simpleObj A a) ≅ simpleObj A (A.dual a) where
  hom := ⟨fun _ ↦ Matrix.of fun _ _ ↦ 1⟩
  inv := ⟨fun _ ↦ Matrix.of fun _ _ ↦ 1⟩
  hom_inv_id := by
    ext c p' p
    rcases p' with ⟨⟨h'⟩⟩; rcases p with ⟨⟨h⟩⟩
    have hc : c = A.dual a := A.dual_eq_iff.mp h
    subst hc
    rw [comp_mat, id_mat, Matrix.mul_apply, Finset.sum_eq_single (simpleIdx A (A.dual a))]
    · simp [Subsingleton.elim (⟨⟨h'⟩⟩ : (simpleObj A a).Idx (A.dual (A.dual a))) ⟨⟨h⟩⟩]
    · intro q _ hq; exact absurd (Subsingleton.elim q _) hq
    · intro hq; exact absurd (Finset.mem_univ _) hq
  inv_hom_id := by
    ext c q' q
    rcases q' with ⟨⟨rfl⟩⟩; rcases q with ⟨⟨hq⟩⟩; cases hq
    rw [comp_mat, id_mat, Matrix.mul_apply,
      Finset.sum_eq_single (ULift.up (PLift.up (A.dual_dual a)))]
    · simp
    · intro p _ hp; exact absurd (Subsingleton.elim p _) hp
    · intro hp; exact absurd (Finset.mem_univ _) hp

@[simp]
theorem anyonDualSimpleIso_hom_mat_apply (A : AnyonSystem I) (a c : I)
    (q : (simpleObj A (A.dual a)).Idx c) (p : (anyonDualObj (simpleObj A a)).Idx c) :
    (anyonDualSimpleIso A a).hom.mat c q p = 1 := (rfl)

@[simp]
theorem anyonDualSimpleIso_inv_mat_apply (A : AnyonSystem I) (a c : I)
    (p : (anyonDualObj (simpleObj A a)).Idx c) (q : (simpleObj A (A.dual a)).Idx c) :
    (anyonDualSimpleIso A a).inv.mat c p q = 1 := (rfl)

/-- Canonical isomorphism `X ≅ X**` scaled by the pivotal sign `A.pivotal c` on sector `c`. -/
def anyonDoubleDualObjIso {A : AnyonSystem I} (X : AnyonCat A) :
    X ≅ anyonDualObj (anyonDualObj X) where
  hom := ⟨fun c ↦ Matrix.of fun q p ↦ if A.dual_dual c ▸ q = p then A.pivotal c else 0⟩
  inv := ⟨fun c ↦ Matrix.of fun p q ↦ if A.dual_dual c ▸ q = p then A.pivotal c else 0⟩
  hom_inv_id := by
    ext c p' p
    rw [comp_mat, id_mat, Matrix.mul_apply, Matrix.one_apply,
      Finset.sum_eq_single ((idxCast X (A.dual_dual c)).symm p)]
    · simp only [Matrix.of_apply]
      have hcast : A.dual_dual c ▸ (idxCast X (A.dual_dual c)).symm p = p :=
        (idxCast X (A.dual_dual c)).apply_symm_apply p
      rw [hcast, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      by_cases hp : p' = p
      · subst hp; simp [A.pivotal_mul_self]
      · simp [hp, Ne.symm hp]
    · intro q _ hq
      simp only [Matrix.of_apply]
      split_ifs with h1 h2
      · change idxCast X (A.dual_dual c) q = p at h2
        rw [← Equiv.eq_symm_apply] at h2
        exact absurd h2 hq
      all_goals simp
    · intro h; exact absurd (Finset.mem_univ _) h
  inv_hom_id := by
    ext c q' q
    rw [comp_mat, id_mat, Matrix.mul_apply, Matrix.one_apply,
      Finset.sum_eq_single (idxCast X (A.dual_dual c) q)]
    · simp only [Matrix.of_apply]
      change (if idxCast X (A.dual_dual c) q' = idxCast X (A.dual_dual c) q then A.pivotal c
          else 0) *
          (if idxCast X (A.dual_dual c) q = idxCast X (A.dual_dual c) q then A.pivotal c
          else 0) = if q' = q then 1 else 0
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      by_cases hq : q' = q
      · subst hq; simp [A.pivotal_mul_self]
      · have hne : idxCast X (A.dual_dual c) q' ≠ idxCast X (A.dual_dual c) q :=
          fun heq ↦ hq ((idxCast X (A.dual_dual c)).injective heq)
        simp [hq, hne]
    · intro p _ hp
      simp only [Matrix.of_apply]
      split_ifs with h1 h2
      · exact absurd h2.symm hp
      all_goals simp
    · intro h; exact absurd (Finset.mem_univ _) h

@[simp]
theorem anyonDoubleDualObjIso_hom_mat_apply {A : AnyonSystem I} (X : AnyonCat A) (c : I)
    (q : (anyonDualObj (anyonDualObj X)).Idx c) (p : X.Idx c) :
    (anyonDoubleDualObjIso X).hom.mat c q p =
      if A.dual_dual c ▸ q = p then A.pivotal c else 0 := (rfl)

@[simp]
theorem anyonDoubleDualObjIso_inv_mat_apply {A : AnyonSystem I} (X : AnyonCat A) (c : I)
    (p : X.Idx c) (q : (anyonDualObj (anyonDualObj X)).Idx c) :
    (anyonDoubleDualObjIso X).inv.mat c p q =
      if A.dual_dual c ▸ q = p then A.pivotal c else 0 := (rfl)

/-- Coevaluation (birth) morphism `𝟙_ (AnyonCat A) ⟶ X ⊗ anyonDualObj X`. -/
def anyonCoeval {A : AnyonSystem I} (X : AnyonCat A) :
    𝟙_ (AnyonCat A) ⟶ X ⊗ anyonDualObj X where
  mat _ := Matrix.of fun p _ ↦
    if h : A.dual p.right = p.left then if h ▸ p.y = p.x then 1 else 0 else 0

/-- Evaluation (death) morphism `anyonDualObj X ⊗ X ⟶ 𝟙_ (AnyonCat A)`. -/
def anyonEval {A : AnyonSystem I} (X : AnyonCat A) :
    anyonDualObj X ⊗ X ⟶ 𝟙_ (AnyonCat A) where
  mat _ := Matrix.of fun _ q ↦
    if h : q.right = A.dual q.left then
      if (h ▸ q.y : X.Idx (A.dual q.left)) = q.x then
        (A.F q.left (A.dual q.left) q.left q.left A.one A.one)⁻¹
      else 0
    else 0

@[simp]
theorem anyonCoeval_mat_apply {A : AnyonSystem I} (X : AnyonCat A) (c : I)
    (p : TensorIdx A X (anyonDualObj X) c) (u : (simpleObj A A.one).Idx c) :
    (anyonCoeval X).mat c p u =
      if h : A.dual p.right = p.left then if h ▸ p.y = p.x then 1 else 0 else 0 := (rfl)

@[simp]
theorem anyonEval_mat_apply {A : AnyonSystem I} (X : AnyonCat A) (c : I)
    (u : (simpleObj A A.one).Idx c) (q : TensorIdx A (anyonDualObj X) X c) :
    (anyonEval X).mat c u q =
      if h : q.right = A.dual q.left then
        if (h ▸ q.y : X.Idx (A.dual q.left)) = q.x then
          (A.F q.left (A.dual q.left) q.left q.left A.one A.one)⁻¹
        else 0
      else 0 := (rfl)

/-- Matrix evaluation of left-multiplying by `(anyonTensorHom (𝟙 X) f).mat d`. -/
theorem anyon_whiskerLeft_mul_apply {A : AnyonSystem I} {X Y Z : AnyonCat A}
    {S : Type*} {d : I} (f : Y ⟶ Z) (M : Matrix (TensorIdx A X Y d) S ℂ)
    {a b : I} (habd : A.AdmissibleTriple a b d) (x : X.Idx a) (z : Z.Idx b) (s : S) :
    ((anyonTensorHom (𝟙 X) f).mat d * M) ⟨a, b, habd, x, z⟩ s =
      ∑ y' : Y.Idx b, f.mat b z y' * M ⟨a, b, habd, x, y'⟩ s := by
  rw [Matrix.mul_apply, sum_tensorIdx A X Y d, Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp only [habd, ↓reduceDIte]
      rw [Finset.sum_eq_single x]
      · simp [anyonTensorHom_mat_apply]
      · intro x' _ hx'
        exact Finset.sum_eq_zero fun _ _ ↦ by simp [anyonTensorHom_mat_apply, id_mat, hx'.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro b' _ hb'
      split_ifs with h
      · exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
          simp [anyonTensorHom_mat_apply, hb']
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a' _ ha'
    refine Finset.sum_eq_zero fun b' _ ↦ ?_
    split_ifs with h
    · exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp [anyonTensorHom_mat_apply, ha']
    · rfl
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Matrix evaluation of left-multiplying by `(anyonTensorHom f (𝟙 Y)).mat d`. -/
theorem anyon_whiskerRight_mul_apply {A : AnyonSystem I} {X Z Y : AnyonCat A}
    {S : Type*} {d : I} (f : X ⟶ Z) (M : Matrix (TensorIdx A X Y d) S ℂ)
    {e b : I} (hebd : A.AdmissibleTriple e b d) (z : Z.Idx e) (y : Y.Idx b) (s : S) :
    ((anyonTensorHom f (𝟙 Y)).mat d * M) ⟨e, b, hebd, z, y⟩ s =
      ∑ x' : X.Idx e, f.mat e z x' * M ⟨e, b, hebd, x', y⟩ s := by
  rw [Matrix.mul_apply, sum_tensorIdx A X Y d, Finset.sum_eq_single e]
  · rw [Finset.sum_eq_single b]
    · simp only [hebd, ↓reduceDIte]
      refine Finset.sum_congr rfl fun x' _ ↦ ?_
      rw [Finset.sum_eq_single y]
      · simp [anyonTensorHom_mat_apply]
      · intro y' _ hy'; simp [anyonTensorHom_mat_apply, id_mat, hy'.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro b' _ hb'
      split_ifs with h
      · exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
          simp [anyonTensorHom_mat_apply, hb']
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro e' _ he'
    refine Finset.sum_eq_zero fun b' _ ↦ ?_
    split_ifs with h
    · exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp [anyonTensorHom_mat_apply, he']
    · rfl
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Unconditional nonvanishing of vacuum diagonal $6j$-entries -/

private noncomputable def pfMatrix (R : MultiplicityFreeFusionRing I) : Matrix I I ℝ :=
  Matrix.of fun b c ↦ ∑ x : I, (R.N x b c : ℝ)

private lemma pfMatrix_pos (R : MultiplicityFreeFusionRing I) (b c : I) :
    0 < pfMatrix R b c := by
  have hassoc := R.assoc c (R.dual b) b c
  have hge : 1 ≤ ∑ x : I, R.N c (R.dual b) x * R.N x b c := by
    rw [hassoc]
    have hle : R.N (R.dual b) b R.one * R.N c R.one c ≤
        ∑ e : I, R.N (R.dual b) b e * R.N c e c :=
      Finset.single_le_sum (f := fun e ↦ R.N (R.dual b) b e * R.N c e c)
        (fun e _ ↦ Nat.zero_le _) (Finset.mem_univ R.one)
    have h1 : R.N (R.dual b) b R.one = 1 := by simp [R.N_one_out, R.dual_dual]
    have h2 : R.N c R.one c = 1 := R.N_eq_one_iff.mpr (by simp)
    rw [h1, h2, one_mul] at hle
    exact hle
  by_contra hle0
  push Not at hle0
  have hsum0 : (∑ x : I, (R.N x b c : ℝ)) = 0 :=
    le_antisymm hle0 (Finset.sum_nonneg fun x _ ↦ Nat.cast_nonneg _)
  have hx0 : ∀ x : I, (R.N x b c : ℝ) = 0 := fun x ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ Nat.cast_nonneg _).mp hsum0 x (Finset.mem_univ x)
  have hzero : ∑ x : I, R.N c (R.dual b) x * R.N x b c = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by
      have hx : R.N x b c = 0 := Nat.cast_eq_zero.mp (hx0 x)
      simp [hx]
  omega

private lemma pfMatrix_mul_fusion (R : MultiplicityFreeFusionRing I) (x : I) :
    pfMatrix R * (Matrix.of fun b c ↦ (R.N x b c : ℝ)) =
      (Matrix.of fun b c ↦ (R.N x b c : ℝ)) * pfMatrix R := by
  ext b c
  simp only [Matrix.mul_apply, pfMatrix, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
  calc (∑ e : I, ∑ y : I, (R.N y b e : ℝ) * (R.N x e c : ℝ))
      = ∑ y : I, ∑ e : I, (R.N y b e : ℝ) * (R.N x e c : ℝ) := Finset.sum_comm
    _ = ∑ y : I, ∑ e : I, (R.N x b e : ℝ) * (R.N y e c : ℝ) := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          calc (∑ e : I, (R.N y b e : ℝ) * (R.N x e c : ℝ))
              = ∑ e : I, (R.N y b e : ℝ) * (R.N e x c : ℝ) :=
                  Finset.sum_congr rfl fun e _ ↦ by rw [R.comm x e c]
            _ = ∑ e : I, (R.N b x e : ℝ) * (R.N y e c : ℝ) := by
                  exact_mod_cast R.assoc y b x c
            _ = ∑ e : I, (R.N x b e : ℝ) * (R.N y e c : ℝ) :=
                  Finset.sum_congr rfl fun e _ ↦ by rw [R.comm b x e]
    _ = ∑ e : I, ∑ y : I, (R.N x b e : ℝ) * (R.N y e c : ℝ) := Finset.sum_comm

private lemma exists_pfDim (R : MultiplicityFreeFusionRing I) :
    ∃ d : I → ℝ, (∀ x : I, 0 < d x) ∧
      (∀ x : I, d (R.dual x) = d x) ∧
      (∀ x y : I, d x * d y = ∑ z : I, (R.N x y z : ℝ) * d z) := by
  obtain ⟨r, _, v, hv_pos, hMv⟩ := Matrix.exists_mulVec_eq_smul_of_pos (pfMatrix_pos R)
  let NMat : I → Matrix I I ℝ := fun x ↦ Matrix.of fun b c ↦ (R.N x b c : ℝ)
  have hcomm : ∀ x : I, pfMatrix R *ᵥ (NMat x *ᵥ v) = r • (NMat x *ᵥ v) := fun x ↦ by
    rw [Matrix.mulVec_mulVec, pfMatrix_mul_fusion, ← Matrix.mulVec_mulVec, hMv, Matrix.mulVec_smul]
  choose d hd using
    fun x ↦ Matrix.exists_eq_smul_of_mulVec_eq_smul (pfMatrix_pos R) hv_pos hMv (hcomm x)
  refine ⟨d, fun x ↦ ?_, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hrow := congrArg (fun u : I → ℝ ↦ u (R.dual x)) (hd x)
    simp only [Matrix.mulVec, dotProduct, NMat, Matrix.of_apply, Pi.smul_apply, smul_eq_mul] at hrow
    have hge : v R.one ≤ ∑ c : I, (R.N x (R.dual x) c : ℝ) * v c := by
      have h1 : (R.N x (R.dual x) R.one : ℝ) * v R.one = v R.one := by simp [R.N_one_out]
      rw [← h1]
      exact Finset.single_le_sum (fun c _ ↦ mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hv_pos c)))
        (Finset.mem_univ R.one)
    have hpos_prod : 0 < d x * v (R.dual x) := by linarith [hv_pos R.one]
    exact (mul_pos_iff_of_pos_right (hv_pos (R.dual x))).mp hpos_prod
  · have hT : (NMat x)ᵀ = NMat (R.dual x) := by
      ext b c
      simp only [Matrix.transpose_apply, NMat, Matrix.of_apply]
      exact_mod_cast R.N_frobenius_left x c b
    have hvv : 0 < v ⬝ᵥ v := by
      have h1 : 0 < v R.one * v R.one := mul_pos (hv_pos R.one) (hv_pos R.one)
      have hle : v R.one * v R.one ≤ v ⬝ᵥ v :=
        Finset.single_le_sum (fun b _ ↦ mul_self_nonneg (v b)) (Finset.mem_univ R.one)
      linarith
    have hdot : d x * (v ⬝ᵥ v) = d (R.dual x) * (v ⬝ᵥ v) := by
      calc d x * (v ⬝ᵥ v)
          = v ⬝ᵥ (d x • v) := by rw [dotProduct_smul, smul_eq_mul, mul_comm]
        _ = v ⬝ᵥ (NMat x *ᵥ v) := by rw [← hd x]
        _ = (v ᵥ* NMat x) ⬝ᵥ v := Matrix.dotProduct_mulVec v (NMat x) v
        _ = ((NMat x)ᵀ *ᵥ v) ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
        _ = (NMat (R.dual x) *ᵥ v) ⬝ᵥ v := by rw [hT]
        _ = (d (R.dual x) • v) ⬝ᵥ v := by rw [hd (R.dual x)]
        _ = d (R.dual x) * (v ⬝ᵥ v) := by rw [smul_dotProduct, smul_eq_mul]
    exact (mul_right_cancel₀ (ne_of_gt hvv) hdot).symm
  · have hmat : NMat x * NMat y = ∑ z : I, (R.N x y z : ℝ) • NMat z := by
      ext b c
      simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, NMat, Matrix.of_apply,
        smul_eq_mul]
      calc (∑ j : I, (R.N x b j : ℝ) * (R.N y j c : ℝ))
          = ∑ j : I, (R.N b x j : ℝ) * (R.N j y c : ℝ) :=
              Finset.sum_congr rfl fun j _ ↦ by rw [R.comm x b j, R.comm y j c]
        _ = ∑ z : I, (R.N x y z : ℝ) * (R.N b z c : ℝ) := by
              exact_mod_cast R.assoc b x y c
        _ = ∑ z : I, (R.N x y z : ℝ) * (R.N z b c : ℝ) :=
              Finset.sum_congr rfl fun z _ ↦ by rw [R.comm b z c]
    have hvec : (d x * d y) • v = (∑ z : I, (R.N x y z : ℝ) * d z) • v := by
      calc (d x * d y) • v
          = d y • (d x • v) := by rw [smul_smul, mul_comm]
        _ = d y • (NMat x *ᵥ v) := by rw [← hd x]
        _ = NMat x *ᵥ (d y • v) := by rw [Matrix.mulVec_smul]
        _ = NMat x *ᵥ (NMat y *ᵥ v) := by rw [← hd y]
        _ = (NMat x * NMat y) *ᵥ v := by rw [Matrix.mulVec_mulVec]
        _ = (∑ z : I, (R.N x y z : ℝ) • NMat z) *ᵥ v := by rw [hmat]
        _ = ∑ z : I, (R.N x y z : ℝ) • (NMat z *ᵥ v) := by
              simp [Matrix.sum_mulVec, Matrix.smul_mulVec]
        _ = ∑ z : I, (R.N x y z : ℝ) • (d z • v) :=
              Finset.sum_congr rfl fun z _ ↦ by rw [hd z]
        _ = (∑ z : I, (R.N x y z : ℝ) * d z) • v := by
              simp [Finset.sum_smul, smul_smul]
    have hone := congrArg (fun u : I → ℝ ↦ u R.one) hvec
    simp only [Pi.smul_apply, smul_eq_mul] at hone
    exact mul_right_cancel₀ (ne_of_gt (hv_pos R.one)) hone

private noncomputable def basisTri {A : AnyonSystem I} (x y z : I) :
    simpleObj A x ⊗ simpleObj A y ⟶ simpleObj A z where
  mat _ := Matrix.of fun _ s ↦
    if s.left = x ∧ s.right = y then 1 else 0

@[simp]
private lemma basisTri_mat_apply {A : AnyonSystem I} (x y z c : I)
    (r : (simpleObj A z).Idx c) (s : TensorIdx A (simpleObj A x) (simpleObj A y) c) :
    (basisTri x y z).mat c r s = if s.left = x ∧ s.right = y then 1 else 0 :=
  (rfl)

private noncomputable def dualSimpleIdx (A : AnyonSystem I) (a : I) :
    (anyonDualObj (simpleObj A a)).Idx (A.dual a) :=
  ⟨⟨A.dual_dual a⟩⟩

private noncomputable def psiAux {A : AnyonSystem I} (a : I) {Z M : AnyonCat A}
    (f : Z ⊗ simpleObj A a ⟶ M) :
    Z ⟶ M ⊗ anyonDualObj (simpleObj A a) :=
  (ρ_ Z).inv ≫ Z ◁ anyonCoeval (simpleObj A a) ≫
    (α_ Z (simpleObj A a) (anyonDualObj (simpleObj A a))).inv ≫
    f ▷ anyonDualObj (simpleObj A a)

private lemma psiAux_comp {A : AnyonSystem I} (a : I) {Z M N : AnyonCat A}
    (f : Z ⊗ simpleObj A a ⟶ M) (g : M ⟶ N) :
    psiAux a (f ≫ g) = psiAux a f ≫ g ▷ anyonDualObj (simpleObj A a) := by
  simp only [psiAux, MonoidalCategory.comp_whiskerRight, Category.assoc]

private lemma psiAux_tensor {A : AnyonSystem I} (a : I) {Z W M : AnyonCat A}
    (f : W ⊗ simpleObj A a ⟶ M) :
    psiAux a ((α_ Z W (simpleObj A a)).hom ≫ Z ◁ f) =
      Z ◁ psiAux a f ≫ (α_ Z M (anyonDualObj (simpleObj A a))).inv := by
  let Y := simpleObj A a
  let Ys := anyonDualObj Y
  calc (ρ_ (Z ⊗ W)).inv ≫ (Z ⊗ W) ◁ anyonCoeval Y ≫ (α_ (Z ⊗ W) Y Ys).inv ≫
        ((α_ Z W Y).hom ≫ Z ◁ f) ▷ Ys
      = Z ◁ (ρ_ W).inv ≫ ((α_ Z W (𝟙_ (AnyonCat A))).inv ≫ (Z ⊗ W) ◁ anyonCoeval Y) ≫
          (α_ (Z ⊗ W) Y Ys).inv ≫ (α_ Z W Y).hom ▷ Ys ≫ (Z ◁ f) ▷ Ys := by
          rw [MonoidalCategory.rightUnitor_tensor_inv]
          simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
    _ = Z ◁ (ρ_ W).inv ≫ Z ◁ (W ◁ anyonCoeval Y) ≫
          ((α_ Z W (Y ⊗ Ys)).inv ≫ (α_ (Z ⊗ W) Y Ys).inv) ≫
          (α_ Z W Y).hom ▷ Ys ≫ (Z ◁ f) ▷ Ys := by
          simp only [Category.assoc]
          rw [← MonoidalCategory.associator_inv_naturality_right_assoc]
    _ = Z ◁ (ρ_ W).inv ≫ Z ◁ (W ◁ anyonCoeval Y) ≫
          (Z ◁ (α_ W Y Ys).inv ≫ (α_ Z (W ⊗ Y) Ys).inv ≫ (α_ Z W Y).inv ▷ Ys) ≫
          (α_ Z W Y).hom ▷ Ys ≫ (Z ◁ f) ▷ Ys := by
          rw [MonoidalCategory.pentagon_inv]
    _ = Z ◁ (ρ_ W).inv ≫ Z ◁ (W ◁ anyonCoeval Y) ≫
          Z ◁ (α_ W Y Ys).inv ≫ (α_ Z (W ⊗ Y) Ys).inv ≫ (Z ◁ f) ▷ Ys := by
          simp only [Category.assoc]
          congr 5
          rw [← MonoidalCategory.comp_whiskerRight_assoc, Iso.inv_hom_id,
            MonoidalCategory.id_whiskerRight, Category.id_comp]
    _ = Z ◁ ((ρ_ W).inv ≫ W ◁ anyonCoeval Y ≫ (α_ W Y Ys).inv ≫ f ▷ Ys) ≫
          (α_ Z M Ys).inv := by
          simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
          rw [MonoidalCategory.associator_inv_naturality_middle]

private lemma psiAux_mat_apply {A : AnyonSystem I} (a : I) {Z : AnyonCat A} {e g : I}
    (f : Z ⊗ simpleObj A a ⟶ simpleObj A g)
    (hega : A.AdmissibleTriple g (A.dual a) e) (z : Z.Idx e) :
    (psiAux a f).mat e ⟨g, A.dual a, hega, simpleIdx A g, dualSimpleIdx A a⟩ z =
      f.mat g (simpleIdx A g)
        ⟨e, a, (A.admissibleTriple_frobenius_right (a := e) (b := a) (c := g)).mpr hega,
          z, simpleIdx A a⟩ *
        A.F e a (A.dual a) e g A.one := by
  let Y := simpleObj A a
  let Ys := anyonDualObj Y
  have hadm_e1 : A.AdmissibleTriple e A.one e := by simp
  have hadm_aa1 : A.AdmissibleTriple a (A.dual a) A.one := by simp
  have heag : A.AdmissibleTriple e a g :=
    (A.admissibleTriple_frobenius_right (a := e) (b := a) (c := g)).mpr hega
  let q₀ : TensorIdx A Z (𝟙_ (AnyonCat A)) e := ⟨e, A.one, hadm_e1, z, simpleIdx A A.one⟩
  let w₀ : TensorIdx A Y Ys A.one := ⟨a, A.dual a, hadm_aa1, simpleIdx A a, dualSimpleIdx A a⟩
  simp only [psiAux, comp_mat, associator_inv_eq, whiskerLeft_eq_anyonTensorHom,
    whiskerRight_eq_anyonTensorHom, rightUnitor_inv_eq]
  change ((((anyonTensorHom f (𝟙 Ys)).mat e * (anyonAssociatorInv Z Y Ys).mat e) *
      (anyonTensorHom (𝟙 Z) (anyonCoeval Y)).mat e) * (anyonRightUnitor Z).inv.mat e)
      ⟨g, A.dual a, hega, simpleIdx A g, dualSimpleIdx A a⟩ z =
    f.mat g (simpleIdx A g) ⟨e, a, heag, z, simpleIdx A a⟩ * A.F e a (A.dual a) e g A.one
  rw [Matrix.mul_apply, Finset.sum_eq_single q₀]
  · rw [anyonRightUnitor_inv_mat_simple, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one]
    rw [mul_whiskerLeft_id_apply (X := Z) (Y := 𝟙_ (AnyonCat A)) (Z := anyonTensorObj Y Ys)
      _ (anyonCoeval Y) _ hadm_e1 z (simpleIdx A A.one)]
    rw [Finset.sum_eq_single w₀]
    · have hcoev : (anyonCoeval Y).mat A.one w₀ (simpleIdx A A.one) = 1 := by
        simp only [w₀, anyonCoeval_mat_apply]
        split_ifs with h1 h2
        · rfl
        · exact absurd (Subsingleton.elim _ _) h2
        · exact absurd (A.dual_dual a) h1
      rw [hcoev, mul_one, mul_anyonAssociatorInv_apply]
      rw [Finset.sum_eq_single g]
      · split_ifs with hex
        · congr 1
          simp [anyonTensorHom_mat_apply]
        · exact absurd ⟨heag, hega⟩ hex
      · intro c' _ hc'
        split_ifs with hc
        · rw [anyonTensorHom_mat_apply, dite_eq_right_iff.mpr (fun hL ↦ absurd hL hc'), zero_mul]
        · rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro w _ hw
      rcases w with ⟨wl, wr, wadm, ⟨⟨hwl⟩⟩, ⟨⟨hwr⟩⟩⟩
      have hwr' : wr = A.dual a := A.dual_eq_iff.mp hwr
      subst wl wr
      exact absurd rfl hw
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro q _ hq
    rcases q with ⟨ql, qr, qadm, qx, ⟨⟨rfl⟩⟩⟩
    cases A.admissibleTriple_one_right.mp qadm
    rw [anyonRightUnitor_inv_mat_simple]
    split_ifs with hqx
    · subst hqx
      exact absurd rfl hq
    · rw [mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma psiAux_basisTri_eq_zero {A : AnyonSystem I} (a b c : I)
    (hF : A.F b a (A.dual a) b c A.one = 0) :
    psiAux (A := A) a (basisTri b a c) = 0 := by
  ext e q p
  rcases p with ⟨⟨hp⟩⟩
  rcases q with ⟨b', a', qadm, ⟨⟨hb'⟩⟩, ⟨⟨ha'⟩⟩⟩
  have ha'' : a' = A.dual a := A.dual_eq_iff.mp ha'
  subst e b' a'
  change (psiAux (A := A) a (basisTri b a c)).mat b
    ⟨c, A.dual a, qadm, simpleIdx A c, dualSimpleIdx A a⟩ (simpleIdx A b) = 0
  rw [psiAux_mat_apply a (basisTri b a c) qadm (simpleIdx A b), hF, mul_zero]

private noncomputable def tripleBasisHom {A : AnyonSystem I} (d b a g c : I) :
    (simpleObj A d ⊗ simpleObj A b) ⊗ simpleObj A a ⟶ simpleObj A g :=
  (α_ (simpleObj A d) (simpleObj A b) (simpleObj A a)).hom ≫
    simpleObj A d ◁ basisTri (A := A) b a c ≫
    basisTri (A := A) d c g

private lemma tripleBasisHom_mat_apply {A : AnyonSystem I} (d b a g c e : I)
    (hdbe : A.AdmissibleTriple d b e) (heag : A.AdmissibleTriple e a g)
    (hbac : A.AdmissibleTriple b a c) (hdcg : A.AdmissibleTriple d c g) :
    (tripleBasisHom d b a g c).mat g (simpleIdx A g)
      ⟨e, a, heag, ⟨d, b, hdbe, simpleIdx A d, simpleIdx A b⟩, simpleIdx A a⟩ =
      A.fInv d b a g c e := by
  simp only [tripleBasisHom, comp_mat, associator_hom_eq, whiskerLeft_eq_anyonTensorHom]
  change (((basisTri (A := A) d c g).mat g *
      (anyonTensorHom (𝟙 (simpleObj A d)) (basisTri (A := A) b a c)).mat g) *
      (anyonAssociatorHom (simpleObj A d) (simpleObj A b) (simpleObj A a)).mat g)
      (simpleIdx A g) ⟨e, a, heag, ⟨d, b, hdbe, simpleIdx A d, simpleIdx A b⟩, simpleIdx A a⟩ =
    A.fInv d b a g c e
  rw [mul_anyonAssociatorHom_apply, Finset.sum_eq_single c]
  · split_ifs with hadm
    · rw [Matrix.mul_apply, Finset.sum_eq_single ⟨d, c, hdcg, simpleIdx A d, simpleIdx A c⟩]
      · simp [anyonTensorHom_mat_apply]
      · intro q _ hq
        rcases q with ⟨d', c', qadm, ⟨⟨hd'⟩⟩, ⟨⟨hc'⟩⟩⟩
        subst d' c'
        exact absurd rfl hq
      · intro h; exact absurd (Finset.mem_univ _) h
    · exact absurd ⟨hbac, hdcg⟩ hadm
  · intro c' _ hc'
    split_ifs with hc
    · rw [Matrix.mul_apply, Finset.sum_eq_zero, zero_mul]
      intro q _
      rcases q with ⟨d', c'', qadm, xd, xc⟩
      have hc'' : c'' = c := xc.down.down
      subst c''
      rw [anyonTensorHom_mat_apply]
      split_ifs <;> simp
    · rfl
  · intro h; exact absurd (Finset.mem_univ _) h

private noncomputable def zeroInd (A : AnyonSystem I) (a b c : I) : ℕ :=
  if A.AdmissibleTriple b a c ∧ A.F b a (A.dual a) b c A.one = 0 then 1 else 0

private lemma zeroInd_one (A : AnyonSystem I) (a c : I) :
    zeroInd A a A.one c = 0 := by
  simp only [zeroInd]
  split_ifs with h
  · have hac : a = c := A.admissibleTriple_one_left.mp h.1
    subst hac
    have h1 : A.F A.one a (A.dual a) A.one a A.one = 1 := by
      change A.sixJ.F A.one a (A.dual a) A.one a A.one = 1
      rw [A.sixJ.triangle_left]
      simp
    exact absurd (h1.symm.trans h.2) one_ne_zero
  · rfl

private lemma sum_mul_zeroInd_le (A : AnyonSystem I) (a d b g : I) :
    ∑ c : I, A.N d c g * zeroInd A a b c ≤ ∑ e : I, A.N d b e * zeroInd A a e g := by
  let Dom : Type u :=
    { c : I // A.AdmissibleTriple d c g ∧ A.AdmissibleTriple b a c ∧
      A.F b a (A.dual a) b c A.one = 0 }
  let Cod : Type u :=
    { e : I // A.AdmissibleTriple d b e ∧ A.AdmissibleTriple e a g ∧
      A.F e a (A.dual a) e g A.one = 0 }
  have hcardDom : Fintype.card Dom = ∑ c : I, A.N d c g * zeroInd A a b c := by
    rw [Fintype.card_subtype, Finset.card_filter]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rcases A.N_eq_zero_or_one d c g with h1 | h1
    · have hadm : ¬ A.AdmissibleTriple d c g := A.admissibleTriple_iff.not.mpr (not_not.mpr h1)
      rw [h1, zero_mul, ite_eq_right_iff]
      intro h; exact absurd h.1 hadm
    · have hadm : A.AdmissibleTriple d c g := A.admissibleTriple_iff.mpr (h1 ▸ one_ne_zero)
      rw [h1, one_mul]
      simp only [zeroInd]
      split_ifs <;> simp_all
  have hcardCod : Fintype.card Cod = ∑ e : I, A.N d b e * zeroInd A a e g := by
    rw [Fintype.card_subtype, Finset.card_filter]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rcases A.N_eq_zero_or_one d b e with h1 | h1
    · have hadm : ¬ A.AdmissibleTriple d b e := A.admissibleTriple_iff.not.mpr (not_not.mpr h1)
      rw [h1, zero_mul, ite_eq_right_iff]
      intro h; exact absurd h.1 hadm
    · have hadm : A.AdmissibleTriple d b e := A.admissibleTriple_iff.mpr (h1 ▸ one_ne_zero)
      rw [h1, one_mul]
      simp only [zeroInd]
      split_ifs <;> simp_all
  let T : (Dom → ℂ) →ₗ[ℂ] (Cod → ℂ) :=
    { toFun := fun u e ↦ ∑ c : Dom, A.fInv d b a g c.1 e.1 * u c
      map_add' := fun u v ↦ by
        ext e; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r u ↦ by
        ext e; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ by ring }
  have hT_inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    let f : (simpleObj A d ⊗ simpleObj A b) ⊗ simpleObj A a ⟶ simpleObj A g :=
      ∑ c : Dom, u c • tripleBasisHom d b a g c.1
    have hpsi0 : psiAux a f = 0 := by
      have hadd : ∀ (g₁ g₂ : (simpleObj A d ⊗ simpleObj A b) ⊗ simpleObj A a ⟶
          simpleObj A g), psiAux a (g₁ + g₂) = psiAux a g₁ + psiAux a g₂ := fun g₁ g₂ ↦ by
        have hwr : (g₁ + g₂) ▷ anyonDualObj (simpleObj A a) =
            g₁ ▷ anyonDualObj (simpleObj A a) + g₂ ▷ anyonDualObj (simpleObj A a) := by
          ext e q p
          change (anyonTensorHom (g₁ + g₂) (𝟙 (anyonDualObj (simpleObj A a)))).mat e q p =
            (anyonTensorHom g₁ (𝟙 (anyonDualObj (simpleObj A a)))).mat e q p +
              (anyonTensorHom g₂ (𝟙 (anyonDualObj (simpleObj A a)))).mat e q p
          simp only [anyonTensorHom_mat_apply]
          split_ifs <;> simp [hom_add_mat, add_mul]
        simp only [psiAux, hwr, Preadditive.comp_add]
      have hsmul : ∀ (r : ℂ) (g' : (simpleObj A d ⊗ simpleObj A b) ⊗ simpleObj A a ⟶
          simpleObj A g), psiAux a (r • g') = r • psiAux a g' := fun r g' ↦ by
        have hwr : (r • g') ▷ anyonDualObj (simpleObj A a) =
            r • (g' ▷ anyonDualObj (simpleObj A a)) := by
          ext e q p
          change (anyonTensorHom (r • g') (𝟙 (anyonDualObj (simpleObj A a)))).mat e q p =
            r * (anyonTensorHom g' (𝟙 (anyonDualObj (simpleObj A a)))).mat e q p
          simp only [anyonTensorHom_mat_apply]
          split_ifs <;> simp [hom_smul_mat, mul_assoc]
        simp only [psiAux, hwr, Linear.comp_smul]
      have hsum : psiAux a f =
          ∑ c : Dom, u c • psiAux a (tripleBasisHom d b a g c.1) := by
        dsimp only [f]
        induction (Finset.univ : Finset Dom) using Finset.induction with
        | empty => simp [psiAux]
        | insert c s hcs ih =>
          rw [Finset.sum_insert hcs, Finset.sum_insert hcs, hadd, ih, hsmul]
      rw [hsum, Finset.sum_eq_zero]
      intro c _
      have htri0 : psiAux (A := A) a (tripleBasisHom d b a g c.1) = 0 := by
        simp only [tripleBasisHom]
        rw [← Category.assoc, psiAux_comp, psiAux_tensor, psiAux_basisTri_eq_zero a b c.1 c.2.2.2]
        simp
      rw [htri0, smul_zero]
    have hf_entry : ∀ (e : I) (hdbe : A.AdmissibleTriple d b e) (heag : A.AdmissibleTriple e a g),
        f.mat g (simpleIdx A g)
          ⟨e, a, heag, ⟨d, b, hdbe, simpleIdx A d, simpleIdx A b⟩, simpleIdx A a⟩ =
          ∑ c : Dom, A.fInv d b a g c.1 e * u c := by
      intro e hdbe heag
      have hsum : f.mat g =
          ∑ c : Dom, u c • (tripleBasisHom d b a g c.1).mat g := by
        dsimp only [f]
        induction (Finset.univ : Finset Dom) using Finset.induction with
        | empty => rfl
        | insert c s hcs ih =>
          rw [Finset.sum_insert hcs, Finset.sum_insert hcs]
          change u c • (tripleBasisHom d b a g c.1).mat g +
              (∑ x ∈ s, u x • tripleBasisHom d b a g x.1).mat g = _
          rw [ih]
      rw [hsum, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      change u c * (tripleBasisHom d b a g c.1).mat g _ _ = _
      rw [tripleBasisHom_mat_apply d b a g c.1 e hdbe heag c.2.2.1 c.2.1, mul_comm]
    have hf0 : ∀ (e : I) (hdbe : A.AdmissibleTriple d b e) (heag : A.AdmissibleTriple e a g),
        f.mat g (simpleIdx A g)
          ⟨e, a, heag, ⟨d, b, hdbe, simpleIdx A d, simpleIdx A b⟩, simpleIdx A a⟩ = 0 := by
      intro e hdbe heag
      by_cases hF0 : A.F e a (A.dual a) e g A.one = 0
      · have hTu : (∑ c : Dom, A.fInv d b a g c.1 e * u c) = 0 :=
          congrArg (fun v : Cod → ℂ ↦ v ⟨e, hdbe, heag, hF0⟩) hu
        rw [hf_entry e hdbe heag]
        exact hTu
      · have hega : A.AdmissibleTriple g (A.dual a) e :=
          (A.admissibleTriple_frobenius_right (a := e) (b := a) (c := g)).mp heag
        have hmat := congrArg (fun m : simpleObj A d ⊗ simpleObj A b ⟶
            simpleObj A g ⊗ anyonDualObj (simpleObj A a) ↦
          m.mat e ⟨g, A.dual a, hega, simpleIdx A g, dualSimpleIdx A a⟩
            ⟨d, b, hdbe, simpleIdx A d, simpleIdx A b⟩) hpsi0
        change (psiAux a f).mat e ⟨g, A.dual a, hega, simpleIdx A g, dualSimpleIdx A a⟩
          ⟨d, b, hdbe, simpleIdx A d, simpleIdx A b⟩ = 0 at hmat
        rw [psiAux_mat_apply a f hega] at hmat
        exact (mul_eq_zero.mp hmat).resolve_right hF0
    ext c₀
    have hmul1 : ∑ e : I, A.fInv d b a g c₀.1 e * A.F d b a g e c₀.1 = 1 := by
      rw [A.sixJ.fInv_mul c₀.2.2.1 c₀.2.1 c₀.2.2.1 c₀.2.1, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hzero_sum : (∑ e : I, (if he : A.AdmissibleTriple d b e ∧ A.AdmissibleTriple e a g then
        f.mat g (simpleIdx A g)
          ⟨e, a, he.2, ⟨d, b, he.1, simpleIdx A d, simpleIdx A b⟩, simpleIdx A a⟩ else 0) *
        A.F d b a g e c₀.1) = 0 :=
      Finset.sum_eq_zero fun e _ ↦ by
        split_ifs with he
        · rw [hf0 e he.1 he.2, zero_mul]
        · rw [zero_mul]
    have hcalc : (∑ e : I, (if he : A.AdmissibleTriple d b e ∧ A.AdmissibleTriple e a g then
        f.mat g (simpleIdx A g)
          ⟨e, a, he.2, ⟨d, b, he.1, simpleIdx A d, simpleIdx A b⟩, simpleIdx A a⟩ else 0) *
        A.F d b a g e c₀.1) = u c₀ := by
      have hrew : (∑ e : I, (if he : A.AdmissibleTriple d b e ∧ A.AdmissibleTriple e a g then
          f.mat g (simpleIdx A g)
            ⟨e, a, he.2, ⟨d, b, he.1, simpleIdx A d, simpleIdx A b⟩, simpleIdx A a⟩ else 0) *
          A.F d b a g e c₀.1) =
          ∑ e : I, ∑ c : Dom, (u c * A.fInv d b a g c.1 e) * A.F d b a g e c₀.1 := by
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        split_ifs with he
        · rw [hf_entry e he.1 he.2, Finset.sum_mul]
          refine Finset.sum_congr rfl fun c _ ↦ by ring
        · rw [zero_mul, Finset.sum_eq_zero]
          intro c _
          have hinv0 : A.fInv d b a g c.1 e = 0 :=
            A.sixJ.fInv_admissible_zero d b a g c.1 e fun hs ↦
              he ⟨(admissibleSextuple_iff.mp hs).1, (admissibleSextuple_iff.mp hs).2.1⟩
          rw [hinv0, mul_zero, zero_mul]
      rw [hrew, Finset.sum_comm]
      rw [Finset.sum_eq_single c₀]
      · simp_rw [mul_assoc, ← Finset.mul_sum, hmul1, mul_one]
      · intro c _ hc
        simp_rw [mul_assoc, ← Finset.mul_sum]
        have hmul0 : ∑ e : I, A.fInv d b a g c.1 e * A.F d b a g e c₀.1 = 0 := by
          rw [A.sixJ.fInv_mul c.2.2.1 c.2.1 c₀.2.2.1 c₀.2.1,
            ite_eq_right_iff.mpr fun heq ↦ absurd (Subtype.ext heq) hc]
        rw [hmul0, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    exact hcalc.symm.trans hzero_sum
  have hfin := LinearMap.finrank_le_finrank_of_injective hT_inj
  simp only [Module.finrank_fintype_fun_eq_card, hcardDom, hcardCod] at hfin
  exact hfin

/-- Unconditional nonvanishing of the vacuum diagonal $6j$-entries
`A.F (A.dual a) a (A.dual a) (A.dual a) A.one A.one ≠ 0` for every anyon system `A`. -/
theorem vacuum_diag_ne_zero (A : AnyonSystem I) (a : I) :
    A.F (A.dual a) a (A.dual a) (A.dual a) A.one A.one ≠ 0 := by
  obtain ⟨d, hd_pos, hd_dual, hd_mul⟩ := exists_pfDim A.toMultiplicityFreeFusionRing
  let K : I → ℝ := fun b ↦ ∑ c : I, (zeroInd A a b c : ℝ) * d c
  have hK_one : K A.one = 0 := by
    simp [K, zeroInd_one]
  have hK_step : ∀ x b : I, d x * K b ≤ ∑ e : I, (A.N x b e : ℝ) * K e := by
    intro x b
    calc d x * K b
        = ∑ c : I, (zeroInd A a b c : ℝ) * (d x * d c) := by
          simp only [K, Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ by ring
      _ = ∑ c : I, (zeroInd A a b c : ℝ) * (∑ g : I, (A.N x c g : ℝ) * d g) :=
          Finset.sum_congr rfl fun c _ ↦ by rw [hd_mul x c]
      _ = ∑ g : I, d g * (∑ c : I, (A.N x c g : ℝ) * (zeroInd A a b c : ℝ)) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
      _ ≤ ∑ g : I, d g * (∑ e : I, (A.N x b e : ℝ) * (zeroInd A a e g : ℝ)) := by
          refine Finset.sum_le_sum fun g _ ↦ mul_le_mul_of_nonneg_left ?_ (le_of_lt (hd_pos g))
          exact_mod_cast sum_mul_zeroInd_le A a x b g
      _ = ∑ e : I, (A.N x b e : ℝ) * K e := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          simp only [K, Finset.mul_sum]
          refine Finset.sum_congr rfl fun g _ ↦ by ring
  have hsum_eq :
      (∑ b : I, d b * (d (A.dual a) * K b)) =
        ∑ b : I, d b * (∑ e : I, (A.N (A.dual a) b e : ℝ) * K e) := by
    calc (∑ b : I, d b * (d (A.dual a) * K b))
        = ∑ e : I, (d a * d e) * K e := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [hd_dual a]
          ring
      _ = ∑ e : I, (∑ b : I, (A.N a e b : ℝ) * d b) * K e :=
          Finset.sum_congr rfl fun e _ ↦ by rw [hd_mul a e]
      _ = ∑ b : I, d b * (∑ e : I, (A.N (A.dual a) b e : ℝ) * K e) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
          rw [A.N_frobenius_left a e b]
          ring
  have hdiff_zero :
      (∑ b : I, d b * ((∑ e : I, (A.N (A.dual a) b e : ℝ) * K e) - d (A.dual a) * K b)) = 0 := by
    have hsub : (∑ b : I, d b * ((∑ e : I, (A.N (A.dual a) b e : ℝ) * K e) -
        d (A.dual a) * K b)) =
        (∑ b : I, d b * (∑ e : I, (A.N (A.dual a) b e : ℝ) * K e)) -
        (∑ b : I, d b * (d (A.dual a) * K b)) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hsub, hsum_eq, sub_self]
  have hterm_zero :
      d A.one * ((∑ e : I, (A.N (A.dual a) A.one e : ℝ) * K e) - d (A.dual a) * K A.one) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
      mul_nonneg (le_of_lt (hd_pos b)) (sub_nonneg.mpr (hK_step (A.dual a) b))).mp
      hdiff_zero A.one (Finset.mem_univ A.one)
  have hK_da : K (A.dual a) = 0 := by
    have hmul0 := mul_eq_zero.mp hterm_zero
    have hsub0 : (∑ e : I, (A.N (A.dual a) A.one e : ℝ) * K e) - d (A.dual a) * K A.one = 0 :=
      hmul0.resolve_left (ne_of_gt (hd_pos A.one))
    rw [hK_one, mul_zero, sub_zero] at hsub0
    have hsum_da : (∑ e : I, (A.N (A.dual a) A.one e : ℝ) * K e) = K (A.dual a) := by
      rw [Finset.sum_eq_single (A.dual a)]
      · have h1 : A.N (A.dual a) A.one (A.dual a) = 1 := A.N_eq_one_iff.mpr (by simp)
        simp [h1]
      · intro e _ hea
        have h0 : A.N (A.dual a) A.one e = 0 :=
          A.N_eq_zero_of_not_admissible (by simpa using hea.symm)
        simp [h0]
      · intro ha; exact absurd (Finset.mem_univ (A.dual a)) ha
    exact hsum_da.symm.trans hsub0
  have hz_zero : (zeroInd A a (A.dual a) A.one : ℝ) * d A.one = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun c _ ↦
      mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hd_pos c))).mp hK_da A.one (Finset.mem_univ A.one)
  have hz_nat : zeroInd A a (A.dual a) A.one = 0 := by
    have hmul0 := (mul_eq_zero.mp hz_zero).resolve_right (ne_of_gt (hd_pos A.one))
    exact Nat.cast_eq_zero.mp hmul0
  intro hF0
  have hadm_da : A.AdmissibleTriple (A.dual a) a A.one := by simp
  simp [zeroInd, hadm_da, hF0] at hz_nat

private lemma coeval_eval_aux {A : AnyonSystem I} (X : AnyonCat A) :
    (anyonDualObj X ◁ anyonCoeval X ≫ (α_ (anyonDualObj X) X (anyonDualObj X)).inv ≫
        anyonEval X ▷ anyonDualObj X) =
      (ρ_ (anyonDualObj X)).hom ≫ (λ_ (anyonDualObj X)).inv := by
  ext c p q
  rcases p with ⟨u, c₂, hadm₂, ⟨⟨rfl⟩⟩, y₂⟩
  rcases q with ⟨c₁, u', hadm₁, y₁, ⟨⟨rfl⟩⟩⟩
  cases A.admissibleTriple_one_left.mp hadm₂
  cases A.admissibleTriple_one_right.mp hadm₁
  simp only [comp_mat, associator_inv_eq, whiskerLeft_eq_anyonTensorHom,
    whiskerRight_eq_anyonTensorHom, rightUnitor_hom_eq, leftUnitor_inv_eq]
  have hrhs : ((anyonLeftUnitor (anyonDualObj X)).inv.mat c *
      (anyonRightUnitor (anyonDualObj X)).hom.mat c)
      ⟨A.one, c, hadm₂, simpleIdx A A.one, y₂⟩
      ⟨c, A.one, hadm₁, y₁, simpleIdx A A.one⟩ = if y₁ = y₂ then 1 else 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single y₁]
    · rw [anyonLeftUnitor_inv_mat_simple, anyonRightUnitor_hom_mat_simple,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one]
    · intro y' _ hy'
      rw [anyonRightUnitor_hom_mat_simple, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hy',
        mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hrhs]
  change (((anyonTensorHom (anyonEval X) (𝟙 (anyonDualObj X))).mat c *
        (anyonAssociatorInv (anyonDualObj X) X (anyonDualObj X)).mat c) *
      (anyonTensorHom (𝟙 (anyonDualObj X)) (anyonCoeval X)).mat c)
      ⟨A.one, c, hadm₂, simpleIdx A A.one, y₂⟩
      ⟨c, A.one, hadm₁, y₁, simpleIdx A A.one⟩ = if y₁ = y₂ then 1 else 0
  rw [mul_whiskerLeft_id_apply (X := anyonDualObj X) (Y := 𝟙_ (AnyonCat A))
    (Z := anyonTensorObj X (anyonDualObj X)) _ (anyonCoeval X) _ hadm₁ y₁ (simpleIdx A A.one)]
  let w₀ : TensorIdx A X (anyonDualObj X) A.one := ⟨A.dual c, c, by simp, y₂, y₂⟩
  rw [show (∑ w : TensorIdx A X (anyonDualObj X) A.one,
      ((anyonTensorHom (anyonEval X) (𝟙 (anyonDualObj X))).mat c *
        (anyonAssociatorInv (anyonDualObj X) X (anyonDualObj X)).mat c)
        ⟨A.one, c, hadm₂, simpleIdx A A.one, y₂⟩ ⟨c, A.one, hadm₁, y₁, w⟩ *
      (anyonCoeval X).mat A.one w (simpleIdx A A.one)) =
      ((anyonTensorHom (anyonEval X) (𝟙 (anyonDualObj X))).mat c *
        (anyonAssociatorInv (anyonDualObj X) X (anyonDualObj X)).mat c)
        ⟨A.one, c, hadm₂, simpleIdx A A.one, y₂⟩ ⟨c, A.one, hadm₁, y₁, w₀⟩ *
      (anyonCoeval X).mat A.one w₀ (simpleIdx A A.one) from by
    refine Finset.sum_eq_single w₀ ?_ (fun h ↦ absurd (Finset.mem_univ _) h)
    intro w _ hw
    by_cases hcw : (anyonCoeval X).mat A.one w (simpleIdx A A.one) = 0
    · rw [hcw, mul_zero]
    · rcases w with ⟨wl, wr, wadm, wx, wy⟩
      simp only [anyonCoeval_mat_apply] at hcw
      split_ifs at hcw with hdual hxy <;> try exact absurd rfl hcw
      rw [anyon_whiskerRight_mul_apply (anyonEval X) _ hadm₂ (simpleIdx A A.one) y₂,
        Finset.sum_eq_zero, zero_mul]
      intro t _
      rcases t with ⟨tl, tr, tadm, tx, ty⟩
      simp only [anyonAssociatorInv_mat_apply]
      split_ifs with h1 h2 h3 h4
      · cases h1; cases h2; cases h3
        rcases h4 with ⟨_, _, hwy⟩
        cases hdual
        have hwy' : wy = y₂ := hwy
        cases hwy'
        have hwx : wx = y₂ := hxy.symm
        cases hwx
        exact absurd rfl hw
      all_goals simp]
  rw [anyon_whiskerRight_mul_apply (anyonEval X) _ hadm₂ (simpleIdx A A.one) y₂]
  let t₀ : TensorIdx A (anyonDualObj X) X A.one := ⟨c, A.dual c, by simp, y₁, y₂⟩
  trans ((anyonEval X).mat A.one (simpleIdx A A.one) t₀ *
      (anyonAssociatorInv (anyonDualObj X) X (anyonDualObj X)).mat c
        ⟨A.one, c, hadm₂, t₀, y₂⟩ ⟨c, A.one, hadm₁, y₁, w₀⟩) *
      (anyonCoeval X).mat A.one w₀ (simpleIdx A A.one)
  · congr 1
    refine Finset.sum_eq_single t₀ ?_ (fun h ↦ absurd (Finset.mem_univ _) h)
    intro t _ ht
    rcases t with ⟨tl, tr, tadm, tx, ty⟩
    by_cases htl : c = tl
    · by_cases htr : A.dual c = tr
      · subst htl htr
        simp only [w₀, anyonAssociatorInv_mat_apply, ↓reduceDIte]
        split_ifs with h4
        · rcases h4 with ⟨rfl, rfl, _⟩; exact absurd rfl ht
        · simp
      · simp [w₀, anyonAssociatorInv_mat_apply, htr]
    · simp [w₀, anyonAssociatorInv_mat_apply, htl]
  · by_cases hy : y₁ = y₂
    · subst hy
      simp only [t₀, w₀, anyonCoeval_mat_apply, anyonEval_mat_apply, anyonAssociatorInv_mat_apply,
        ↓reduceDIte, ↓reduceIte, and_self, mul_one]
      exact inv_mul_cancel₀ (by simpa using vacuum_diag_ne_zero A (A.dual c))
    · simp [t₀, w₀, anyonEval_mat_apply, hy, Ne.symm hy]

private lemma eval_coeval_aux {A : AnyonSystem I} (X : AnyonCat A) :
    (anyonCoeval X ▷ X ≫ (α_ X (anyonDualObj X) X).hom ≫ X ◁ anyonEval X) =
      (λ_ X).hom ≫ (ρ_ X).inv := by
  ext c p q
  rcases p with ⟨c₂, u', hadm₂, x₂, ⟨⟨rfl⟩⟩⟩
  rcases q with ⟨u, c₁, hadm₁, ⟨⟨rfl⟩⟩, x₁⟩
  cases A.admissibleTriple_one_right.mp hadm₂
  cases A.admissibleTriple_one_left.mp hadm₁
  simp only [comp_mat, associator_hom_eq, whiskerLeft_eq_anyonTensorHom,
    whiskerRight_eq_anyonTensorHom, leftUnitor_hom_eq, rightUnitor_inv_eq]
  have hrhs : ((anyonRightUnitor X).inv.mat c * (anyonLeftUnitor X).hom.mat c)
      ⟨c, A.one, hadm₂, x₂, simpleIdx A A.one⟩
      ⟨A.one, c, hadm₁, simpleIdx A A.one, x₁⟩ = if x₁ = x₂ then 1 else 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single x₁]
    · rw [anyonRightUnitor_inv_mat_simple, anyonLeftUnitor_hom_mat_simple,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one]
    · intro x' _ hx'
      rw [anyonLeftUnitor_hom_mat_simple, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hx',
        mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hrhs]
  change (((anyonTensorHom (𝟙 X) (anyonEval X)).mat c *
        (anyonAssociatorHom X (anyonDualObj X) X).mat c) *
      (anyonTensorHom (anyonCoeval X) (𝟙 X)).mat c)
      ⟨c, A.one, hadm₂, x₂, simpleIdx A A.one⟩
      ⟨A.one, c, hadm₁, simpleIdx A A.one, x₁⟩ = if x₁ = x₂ then 1 else 0
  rw [mul_whiskerRight_id_apply (X := 𝟙_ (AnyonCat A)) (Y := X)
    (Z := anyonTensorObj X (anyonDualObj X)) _ (anyonCoeval X) _ hadm₁ (simpleIdx A A.one) x₁]
  let w₀ : TensorIdx A X (anyonDualObj X) A.one :=
    ⟨c, A.dual c, by simp, x₂, idxCast X (A.dual_dual c).symm x₂⟩
  rw [show (∑ w : TensorIdx A X (anyonDualObj X) A.one,
      ((anyonTensorHom (𝟙 X) (anyonEval X)).mat c *
        (anyonAssociatorHom X (anyonDualObj X) X).mat c)
        ⟨c, A.one, hadm₂, x₂, simpleIdx A A.one⟩ ⟨A.one, c, hadm₁, w, x₁⟩ *
      (anyonCoeval X).mat A.one w (simpleIdx A A.one)) =
      ((anyonTensorHom (𝟙 X) (anyonEval X)).mat c *
        (anyonAssociatorHom X (anyonDualObj X) X).mat c)
        ⟨c, A.one, hadm₂, x₂, simpleIdx A A.one⟩ ⟨A.one, c, hadm₁, w₀, x₁⟩ *
      (anyonCoeval X).mat A.one w₀ (simpleIdx A A.one) from by
    refine Finset.sum_eq_single w₀ ?_ (fun h ↦ absurd (Finset.mem_univ _) h)
    intro w _ hw
    by_cases hcw : (anyonCoeval X).mat A.one w (simpleIdx A A.one) = 0
    · rw [hcw, mul_zero]
    · rcases w with ⟨wl, wr, wadm, wx, wy⟩
      simp only [anyonCoeval_mat_apply] at hcw
      split_ifs at hcw with hdual hxy <;> try exact absurd rfl hcw
      rw [anyon_whiskerLeft_mul_apply (anyonEval X) _ hadm₂ x₂ (simpleIdx A A.one),
        Finset.sum_eq_zero, zero_mul]
      intro t _
      rcases t with ⟨tl, tr, tadm, tx, ty⟩
      simp only [anyonAssociatorHom_mat_apply]
      split_ifs with h1 h2 h3 h4
      · cases h1; cases h2; cases h3
        rcases h4 with ⟨hwx, _, _⟩
        have hwr : wr = A.dual c := A.dual_eq_iff.mp hdual
        cases hwr
        have hwx' : wx = x₂ := hwx
        cases hwx'
        have hwy : wy = idxCast X (A.dual_dual c).symm x₂ := by
          have : ∀ {d : I} (h : d = c) (wy : X.Idx d) (y : X.Idx c),
              h ▸ wy = y → wy = h.symm ▸ y := fun h wy y hh ↦ by subst h; exact hh
          exact this (A.dual_dual c) wy x₂ hxy
        cases hwy; exact absurd rfl hw
      all_goals simp]
  rw [anyon_whiskerLeft_mul_apply (anyonEval X) _ hadm₂ x₂ (simpleIdx A A.one)]
  let t₀ : TensorIdx A (anyonDualObj X) X A.one :=
    ⟨A.dual c, c, by simp, idxCast X (A.dual_dual c).symm x₂, x₁⟩
  trans ((anyonEval X).mat A.one (simpleIdx A A.one) t₀ *
      (anyonAssociatorHom X (anyonDualObj X) X).mat c
        ⟨c, A.one, hadm₂, x₂, t₀⟩ ⟨A.one, c, hadm₁, w₀, x₁⟩) *
      (anyonCoeval X).mat A.one w₀ (simpleIdx A A.one)
  · congr 1
    refine Finset.sum_eq_single t₀ ?_ (fun h ↦ absurd (Finset.mem_univ _) h)
    intro t _ ht
    rcases t with ⟨tl, tr, tadm, tx, ty⟩
    by_cases htl : A.dual c = tl
    · by_cases htr : c = tr
      · subst htl htr
        simp only [w₀, anyonAssociatorHom_mat_apply, ↓reduceDIte]
        split_ifs with h4
        · rcases h4 with ⟨_, htx, hty⟩
          have htx' : idxCast X (A.dual_dual c).symm x₂ = tx := htx
          have hty' : x₁ = ty := hty
          cases htx'; cases hty'; exact absurd rfl ht
        · simp
      · simp [w₀, anyonAssociatorHom_mat_apply, htr]
    · simp [w₀, anyonAssociatorHom_mat_apply, htl]
  · have hcw : A.dual_dual c ▸ idxCast X (A.dual_dual c).symm x₂ = x₂ :=
      (idxCast X (A.dual_dual c)).apply_symm_apply x₂
    by_cases hx : x₁ = x₂
    · subst hx
      have hrig := A.sixJ.rigidity (A.dual c)
      rw [A.dual_dual] at hrig
      have hev : (anyonEval X).mat A.one (simpleIdx A A.one) t₀ =
          (A.F (A.dual c) c (A.dual c) (A.dual c) A.one A.one)⁻¹ := by
        simp only [t₀, anyonEval_mat_apply]
        split_ifs with h1 h2
        · rw [A.dual_dual]
        · exact absurd rfl h2
        · exact absurd (A.dual_dual c).symm h1
      have hcoev : (anyonCoeval X).mat A.one w₀ (simpleIdx A A.one) = 1 := by
        simp only [w₀, anyonCoeval_mat_apply]
        split_ifs with h1
        · rfl
        · exact absurd (A.dual_dual c) h1
      rw [hev, hcoev, mul_one]
      simp only [t₀, w₀, anyonAssociatorHom_mat_apply, ↓reduceDIte, ↓reduceIte, and_self]
      rw [show A.fInv c (A.dual c) c c A.one A.one =
          A.F (A.dual c) c (A.dual c) (A.dual c) A.one A.one from hrig.symm,
        inv_mul_cancel₀ (vacuum_diag_ne_zero A c)]
    · have hev : (anyonEval X).mat A.one (simpleIdx A A.one) t₀ = 0 := by
        simp only [t₀, anyonEval_mat_apply]
        split_ifs with h1 h2
        · exact absurd ((idxCast X (A.dual_dual c).symm).injective h2) hx
        all_goals rfl
      rw [hev, zero_mul, zero_mul, ite_eq_right_iff.mpr fun h ↦ absurd h hx]

/-- Exact pairing `(X, anyonDualObj X)` in `AnyonCat A`. -/
@[instance_reducible]
def anyonExactPairing {A : AnyonSystem I} (X : AnyonCat A) :
    ExactPairing X (anyonDualObj X) where
  coevaluation' := anyonCoeval X
  evaluation' := anyonEval X
  coevaluation_evaluation' := coeval_eval_aux X
  evaluation_coevaluation' := eval_coeval_aux X

/-- Right rigid category structure on `AnyonCat A`. -/
@[expose, instance_reducible]
def anyonRightRigidCategory (A : AnyonSystem I) :
    RightRigidCategory (AnyonCat A) where
  rightDual X := { rightDual := anyonDualObj X, exact := anyonExactPairing X }

/-- Right coevaluation in `anyonRightRigidCategory A` is `anyonCoeval X`. -/
theorem anyonRightRigid_coevaluation (A : AnyonSystem I) (X : AnyonCat A) :
    let := anyonRightRigidCategory A
    η_ X (Xᘁ : AnyonCat A) = anyonCoeval X := (rfl)

/-- Right evaluation in `anyonRightRigidCategory A` is `anyonEval X`. -/
theorem anyonRightRigid_evaluation (A : AnyonSystem I) (X : AnyonCat A) :
    let := anyonRightRigidCategory A
    ε_ X (Xᘁ : AnyonCat A) = anyonEval X := (rfl)

/-- Matrix entries of the right adjoint mate `fᘁ` are given by transpose in the dual sector:
`(fᘁ).mat c q p = f.mat (A.dual c) p q`. -/
theorem anyon_rightAdjointMate_mat_apply {A : AnyonSystem I}
    {X Y : AnyonCat A} (f : X ⟶ Y) (c : I)
    (q : (anyonDualObj X).Idx c) (p : (anyonDualObj Y).Idx c) :
    let := anyonRightRigidCategory A
    (fᘁ).mat c q p = f.mat (A.dual c) p q := by
  let := anyonRightRigidCategory A
  have hcoev := CategoryTheory.coevaluation_comp_rightAdjointMate f
  have hmat := congrArg (fun g ↦ g.mat A.one ⟨A.dual c, c, by simp, p, q⟩ (simpleIdx A A.one))
    hcoev
  simp only [comp_mat, whiskerLeft_eq_anyonTensorHom, whiskerRight_eq_anyonTensorHom] at hmat
  have hlhs : ((anyonTensorHom (𝟙 Y) (fᘁ)).mat A.one * (η_ Y (Yᘁ : AnyonCat A)).mat A.one)
      ⟨A.dual c, c, by simp, p, q⟩ (simpleIdx A A.one) = (fᘁ).mat c q p := by
    rw [anyon_whiskerLeft_mul_apply (X := Y) (Y := Yᘁ) (Z := Xᘁ) (fᘁ) _ (by simp) p q]
    trans (fᘁ).mat c q p * (η_ Y (Yᘁ : AnyonCat A)).mat A.one
        ⟨A.dual c, c, by simp, p, p⟩ (simpleIdx A A.one)
    · refine Finset.sum_eq_single p ?_ (fun h ↦ absurd (Finset.mem_univ _) h)
      intro r _ hr
      have h0 : (η_ Y (Yᘁ : AnyonCat A)).mat A.one ⟨A.dual c, c, by simp, p, r⟩
          (simpleIdx A A.one) = 0 := by
        change (anyonCoeval Y).mat A.one ⟨A.dual c, c, by simp, p, r⟩ (simpleIdx A A.one) = 0
        simp [hr]
      rw [h0, mul_zero]
    · change (fᘁ).mat c q p * (anyonCoeval Y).mat A.one ⟨A.dual c, c, by simp, p, p⟩
          (simpleIdx A A.one) = (fᘁ).mat c q p
      simp
  have hrhs : ((anyonTensorHom f (𝟙 (Xᘁ : AnyonCat A))).mat A.one *
      (η_ X (Xᘁ : AnyonCat A)).mat A.one)
      ⟨A.dual c, c, by simp, p, q⟩ (simpleIdx A A.one) = f.mat (A.dual c) p q := by
    rw [anyon_whiskerRight_mul_apply (X := X) (Z := Y) (Y := Xᘁ) f _ (by simp) p q]
    trans f.mat (A.dual c) p q * (η_ X (Xᘁ : AnyonCat A)).mat A.one
        ⟨A.dual c, c, by simp, q, q⟩ (simpleIdx A A.one)
    · refine Finset.sum_eq_single q ?_ (fun h ↦ absurd (Finset.mem_univ _) h)
      intro s _ hs
      have h0 : (η_ X (Xᘁ : AnyonCat A)).mat A.one ⟨A.dual c, c, by simp, s, q⟩
          (simpleIdx A A.one) = 0 := by
        change (anyonCoeval X).mat A.one ⟨A.dual c, c, by simp, s, q⟩ (simpleIdx A A.one) = 0
        simp [hs.symm]
      rw [h0, mul_zero]
    · change f.mat (A.dual c) p q * (anyonCoeval X).mat A.one ⟨A.dual c, c, by simp, q, q⟩
          (simpleIdx A A.one) = f.mat (A.dual c) p q
      simp
  rw [hlhs, hrhs] at hmat
  exact hmat

/-- Full two-sided rigid category structure on `AnyonCat A` built from `anyonRightRigidCategory`
and the double-dual isomorphism `anyonDoubleDualObjIso`. -/
@[expose, instance_reducible]
def anyonRigidCategory (A : AnyonSystem I) :
    RigidCategory (AnyonCat A) :=
  let := anyonRightRigidCategory A
  TauCeti.rigidCategoryOfIsoDoubleRightDual (fun X ↦ anyonDoubleDualObjIso X)

/-- Right coevaluation in `anyonRigidCategory A` is `anyonCoeval X`. -/
@[simp]
theorem anyonRigid_rightCoevaluation (A : AnyonSystem I) (X : AnyonCat A) :
    let := anyonRigidCategory A
    η_ X (Xᘁ : AnyonCat A) = anyonCoeval X := (rfl)

/-- Right evaluation in `anyonRigidCategory A` is `anyonEval X`. -/
@[simp]
theorem anyonRigid_rightEvaluation (A : AnyonSystem I) (X : AnyonCat A) :
    let := anyonRigidCategory A
    ε_ X (Xᘁ : AnyonCat A) = anyonEval X := (rfl)

/-- Left evaluation `ε_ (ᘁX) X` in `anyonRigidCategory A`. -/
@[simp]
theorem anyonRigid_leftEvaluation (A : AnyonSystem I) (X : AnyonCat A) :
    let := anyonRigidCategory A
    ε_ (ᘁX) X =
      (anyonDoubleDualObjIso X).hom ▷ anyonDualObj X ≫ anyonEval (anyonDualObj X) :=
  @TauCeti.rigidCategoryOfIsoDoubleRightDual_evaluation _ _ _ (anyonRightRigidCategory A)
    (fun Y ↦ anyonDoubleDualObjIso Y) X

/-- Left coevaluation `η_ (ᘁX) X` in `anyonRigidCategory A`. -/
@[simp]
theorem anyonRigid_leftCoevaluation (A : AnyonSystem I) (X : AnyonCat A) :
    let := anyonRigidCategory A
    η_ (ᘁX) X =
      anyonCoeval (anyonDualObj X) ≫ anyonDualObj X ◁ (anyonDoubleDualObjIso X).inv :=
  @TauCeti.rigidCategoryOfIsoDoubleRightDual_coevaluation _ _ _ (anyonRightRigidCategory A)
    (fun Y ↦ anyonDoubleDualObjIso Y) X

end DualityAndRigidity

end

end Papers.arxiv_2212_00831

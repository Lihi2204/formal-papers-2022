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

public import PaperLib.Algebra.QuantumGroup.YangBaxterTower
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Papers.arxiv_2212_00831.AnyonCategory
public import Papers.arxiv_2212_00831.ComputationalBasis

import Mathlib.Tactic.Ring

/-!
# Braided Structure, Fusion-Space Decompositions, and Braid Representations on `AnyonCat A`

This module equips `AnyonCat A` with its braided monoidal category structure `BraidedCategory`
induced by the $R$-symbols `A.rSym` (`\eqref{anyonic braiding op}`), establishes the two-anyon
and left-associated $m$-anyon fusion-space decompositions `\eqref{m anyon decomp}`, the
three-anyon decomposition `\eqref{three anyon decomp}` and $F$-move change of basis, the braid-group
representation `anyonBraidRep` on `TauCeti.tensorPow (simpleObj A a) m` (`\eqref{braid repn}`),
and the equivariant semisimple decomposition `\eqref{end a^m hom decomp}` of endomorphism spaces
into fusion spaces `Hom(a^⊗m, b)`.

## Main declarations

* `Papers.arxiv_2212_00831.anyonBraiding` and
  `Papers.arxiv_2212_00831.instBraidedCategoryAnyonCat`: braided monoidal structure on
  `AnyonCat A`, with `braiding_simpleObj_eq_sum` formalizing `\eqref{anyonic braiding op}`.
* `Papers.arxiv_2212_00831.finrank_hom_tensor_simpleObj`,
  `Papers.arxiv_2212_00831.leftTensorPow`, `Papers.arxiv_2212_00831.StdFusionTree`, and
  `Papers.arxiv_2212_00831.stdFusionBasis`: `\eqref{m anyon decomp}`.
* `Papers.arxiv_2212_00831.threeLeftBasis`, `Papers.arxiv_2212_00831.threeRightBasis`, and
  `Papers.arxiv_2212_00831.three_fMove_eq_sum`: `\eqref{three anyon decomp}` and $F$-move.
* `Papers.arxiv_2212_00831.anyonBraidRep`, `Papers.arxiv_2212_00831.braidHomRep`, and
  `Papers.arxiv_2212_00831.endDecompEquiv`: `\eqref{braid repn}` and
  `\eqref{end a^m hom decomp}`.

## Source correspondence

* `source/anyon_systems.tex` (Subsections 2.1–2.2, lines 82–147, 272–453, 526–597):
  `instBraidedCategoryAnyonCat`, `braiding_simpleObj_eq_sum`, `stdFusionBasis`,
  `three_fMove_eq_sum`, `anyonBraidRep`, `braidHomRep`, and `endDecompEquiv`.
-/

public section

namespace Papers.arxiv_2212_00831

noncomputable section

open CategoryTheory MonoidalCategory BraidedCategory
open scoped Matrix

universe u

/-! ### 1. Braided monoidal category structure on `AnyonCat A` -/

section Braiding

variable {I : Type u} [Fintype I] [DecidableEq I]

/-- Braiding morphism `X ⊗ Y ⟶ Y ⊗ X` in `AnyonCat A` acting by `A.rSym a b c` on each
admissible fusion channel `(a, b) → c`. -/
def anyonBraidingHom {A : AnyonSystem I} (X Y : AnyonCat A) : X ⊗ Y ⟶ Y ⊗ X where
  mat c := Matrix.of fun q p ↦
    if hL : p.left = q.right then
      if hR : p.right = q.left then
        if hL ▸ p.x = q.y ∧ hR ▸ p.y = q.x then A.rSym p.left p.right c else 0
      else 0
    else 0

/-- Inverse braiding morphism `Y ⊗ X ⟶ X ⊗ Y` in `AnyonCat A` acting by `(A.rSym a b c)⁻¹`. -/
def anyonBraidingInv {A : AnyonSystem I} (X Y : AnyonCat A) : Y ⊗ X ⟶ X ⊗ Y where
  mat c := Matrix.of fun p q ↦
    if hL : q.left = p.right then
      if hR : q.right = p.left then
        if hL ▸ q.x = p.y ∧ hR ▸ q.y = p.x then (A.rSym p.left p.right c)⁻¹ else 0
      else 0
    else 0

@[simp]
theorem anyonBraidingHom_mat_apply {A : AnyonSystem I} (X Y : AnyonCat A) (c : I)
    (q : TensorIdx A Y X c) (p : TensorIdx A X Y c) :
    (anyonBraidingHom X Y).mat c q p =
      if hL : p.left = q.right then
        if hR : p.right = q.left then
          if hL ▸ p.x = q.y ∧ hR ▸ p.y = q.x then A.rSym p.left p.right c else 0
        else 0
      else 0 := (rfl)

@[simp]
theorem anyonBraidingInv_mat_apply {A : AnyonSystem I} (X Y : AnyonCat A) (c : I)
    (p : TensorIdx A X Y c) (q : TensorIdx A Y X c) :
    (anyonBraidingInv X Y).mat c p q =
      if hL : q.left = p.right then
        if hR : q.right = p.left then
          if hL ▸ q.x = p.y ∧ hR ▸ q.y = p.x then (A.rSym p.left p.right c)⁻¹ else 0
        else 0
      else 0 := (rfl)

/-- Braiding isomorphism `X ⊗ Y ≅ Y ⊗ X` in `AnyonCat A`. -/
def anyonBraiding {A : AnyonSystem I} (X Y : AnyonCat A) : X ⊗ Y ≅ Y ⊗ X where
  hom := anyonBraidingHom X Y
  inv := anyonBraidingInv X Y
  hom_inv_id := by
    ext c p' p
    rcases p' with ⟨a', b', hadm', x', y'⟩
    rcases p with ⟨a, b, hadm, x, y⟩
    simp only [comp_mat, id_mat, Matrix.one_apply]
    change (∑ q : TensorIdx A Y X c,
        (anyonBraidingInv X Y).mat c ⟨a', b', hadm', x', y'⟩ q *
          (anyonBraidingHom X Y).mat c q ⟨a, b, hadm, x, y⟩) =
      if (⟨a', b', hadm', x', y'⟩ : TensorIdx A X Y c) = ⟨a, b, hadm, x, y⟩ then 1 else 0
    let q₀ : TensorIdx A Y X c := ⟨b, a, A.admissibleTriple_comm.mp hadm, y, x⟩
    rw [Finset.sum_eq_single q₀]
    · by_cases h : a = a' ∧ b = b'
      · rcases h with ⟨rfl, rfl⟩
        by_cases hxy : x = x' ∧ y = y'
        · rcases hxy with ⟨rfl, rfl⟩
          simp [q₀, inv_mul_cancel₀ (A.rSym_ne_zero hadm)]
        · have hne : (⟨a, b, hadm', x', y'⟩ : TensorIdx A X Y c) ≠ ⟨a, b, hadm, x, y⟩ :=
            fun heq ↦ hxy (by cases heq; exact ⟨rfl, rfl⟩)
          have hne_yx : ¬(y = y' ∧ x = x') := fun ⟨hy, hx⟩ ↦ hxy ⟨hx, hy⟩
          simp [q₀, hne, hne_yx]
      · have hne : (⟨a', b', hadm', x', y'⟩ : TensorIdx A X Y c) ≠ ⟨a, b, hadm, x, y⟩ :=
          fun heq ↦ h (by cases heq; exact ⟨rfl, rfl⟩)
        simp only [hne, ↓reduceIte, anyonBraidingInv_mat_apply]
        split_ifs with hL hR
        · dsimp only [q₀] at hL hR; exact absurd ⟨hR, hL⟩ h
        all_goals simp
    · intro q _ hq
      simp only [anyonBraidingHom_mat_apply]
      split_ifs with hL hR hxy
      · rcases q with ⟨qb, qa, qadm, qy, qx⟩
        dsimp only at hL hR; cases hL; cases hR
        dsimp only at hxy; rcases hxy with ⟨rfl, rfl⟩
        exact absurd rfl hq
      all_goals simp
    · intro h; exact absurd (Finset.mem_univ _) h
  inv_hom_id := by
    ext c q' q
    rcases q' with ⟨b', a', hadm', y', x'⟩
    rcases q with ⟨b, a, hadm, y, x⟩
    simp only [comp_mat, id_mat, Matrix.one_apply]
    change (∑ p : TensorIdx A X Y c,
        (anyonBraidingHom X Y).mat c ⟨b', a', hadm', y', x'⟩ p *
          (anyonBraidingInv X Y).mat c p ⟨b, a, hadm, y, x⟩) =
      if (⟨b', a', hadm', y', x'⟩ : TensorIdx A Y X c) = ⟨b, a, hadm, y, x⟩ then 1 else 0
    let p₀ : TensorIdx A X Y c := ⟨a, b, A.admissibleTriple_comm.mp hadm, x, y⟩
    rw [Finset.sum_eq_single p₀]
    · by_cases h : b = b' ∧ a = a'
      · rcases h with ⟨rfl, rfl⟩
        by_cases hxy : y = y' ∧ x = x'
        · rcases hxy with ⟨rfl, rfl⟩
          simp [p₀, mul_inv_cancel₀ (A.rSym_ne_zero (A.admissibleTriple_comm.mp hadm))]
        · have hne : (⟨b, a, hadm', y', x'⟩ : TensorIdx A Y X c) ≠ ⟨b, a, hadm, y, x⟩ :=
            fun heq ↦ hxy (by cases heq; exact ⟨rfl, rfl⟩)
          have hne_xy : ¬(x = x' ∧ y = y') := fun ⟨hx, hy⟩ ↦ hxy ⟨hy, hx⟩
          simp [p₀, hne, hne_xy]
      · have hne : (⟨b', a', hadm', y', x'⟩ : TensorIdx A Y X c) ≠ ⟨b, a, hadm, y, x⟩ :=
          fun heq ↦ h (by cases heq; exact ⟨rfl, rfl⟩)
        simp only [hne, ↓reduceIte, anyonBraidingHom_mat_apply]
        split_ifs with hL hR
        · dsimp only [p₀] at hL hR; exact absurd ⟨hR, hL⟩ h
        all_goals simp
    · intro p _ hp
      simp only [anyonBraidingInv_mat_apply]
      split_ifs with hL hR hxy
      · rcases p with ⟨pa, pb, padm, px, py⟩
        dsimp only at hL hR; cases hL; cases hR
        dsimp only at hxy; rcases hxy with ⟨rfl, rfl⟩
        exact absurd rfl hp
      all_goals simp
    · intro h; exact absurd (Finset.mem_univ _) h

@[simp]
theorem anyonBraiding_hom {A : AnyonSystem I} (X Y : AnyonCat A) :
    (anyonBraiding X Y).hom = anyonBraidingHom X Y := (rfl)

@[simp]
theorem anyonBraiding_inv {A : AnyonSystem I} (X Y : AnyonCat A) :
    (anyonBraiding X Y).inv = anyonBraidingInv X Y := (rfl)

/-- Matrix evaluation of right-multiplying by `(anyonBraidingHom X Y).mat c`. -/
theorem mul_anyonBraidingHom_apply {A : AnyonSystem I} {X Y : AnyonCat A}
    {R : Type*} {c : I} (M : Matrix R (TensorIdx A Y X c) ℂ) (r : R)
    {a b : I} (hab : A.AdmissibleTriple a b c) (x : X.Idx a) (y : Y.Idx b) :
    (M * (anyonBraidingHom X Y).mat c) r ⟨a, b, hab, x, y⟩ =
      M r ⟨b, a, A.admissibleTriple_comm.mp hab, y, x⟩ * A.rSym a b c := by
  rw [Matrix.mul_apply,
    Finset.sum_eq_single ⟨b, a, A.admissibleTriple_comm.mp hab, y, x⟩]
  · simp
  · intro q _ hq
    simp only [anyonBraidingHom_mat_apply]
    split_ifs with hL hR hxy
    · rcases q with ⟨qb, qa, qadm, qy, qx⟩
      dsimp only at hL hR; cases hL; cases hR
      dsimp only at hxy; rcases hxy with ⟨rfl, rfl⟩
      exact absurd rfl hq
    all_goals simp
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Matrix evaluation of right-multiplying by `(anyonBraidingInv X Y).mat c`. -/
theorem mul_anyonBraidingInv_apply {A : AnyonSystem I} {X Y : AnyonCat A}
    {R : Type*} {c : I} (M : Matrix R (TensorIdx A X Y c) ℂ) (r : R)
    {a b : I} (hba : A.AdmissibleTriple b a c) (y : Y.Idx b) (x : X.Idx a) :
    (M * (anyonBraidingInv X Y).mat c) r ⟨b, a, hba, y, x⟩ =
      M r ⟨a, b, A.admissibleTriple_comm.mp hba, x, y⟩ * (A.rSym a b c)⁻¹ := by
  rw [Matrix.mul_apply,
    Finset.sum_eq_single ⟨a, b, A.admissibleTriple_comm.mp hba, x, y⟩]
  · simp
  · intro p _ hp
    simp only [anyonBraidingInv_mat_apply]
    split_ifs with hL hR hxy
    · rcases p with ⟨pa, pb, padm, px, py⟩
      dsimp only at hL hR; cases hL; cases hR
      dsimp only at hxy; rcases hxy with ⟨rfl, rfl⟩
      exact absurd rfl hp
    all_goals simp
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Matrix evaluation of left-multiplying by `(anyonBraidingHom X Y).mat c`. -/
theorem anyonBraidingHom_mul_apply {A : AnyonSystem I} {X Y : AnyonCat A}
    {S : Type*} {c : I} (M : Matrix (TensorIdx A X Y c) S ℂ)
    {a b : I} (hba : A.AdmissibleTriple b a c) (y : Y.Idx b) (x : X.Idx a) (s : S) :
    ((anyonBraidingHom X Y).mat c * M) ⟨b, a, hba, y, x⟩ s =
      A.rSym a b c * M ⟨a, b, A.admissibleTriple_comm.mp hba, x, y⟩ s := by
  rw [Matrix.mul_apply,
    Finset.sum_eq_single ⟨a, b, A.admissibleTriple_comm.mp hba, x, y⟩]
  · simp
  · intro p _ hp
    simp only [anyonBraidingHom_mat_apply]
    split_ifs with hL hR hxy
    · rcases p with ⟨pa, pb, padm, px, py⟩
      dsimp only at hL hR; cases hL; cases hR
      dsimp only at hxy; rcases hxy with ⟨rfl, rfl⟩
      exact absurd rfl hp
    all_goals simp
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Matrix evaluation of left-multiplying by `(anyonTensorHom (𝟙 X) f).mat d`. -/
theorem whiskerLeft_id_mul_apply {A : AnyonSystem I} {X Y Z : AnyonCat A}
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
theorem whiskerRight_id_mul_apply {A : AnyonSystem I} {X Z Y : AnyonCat A}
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

private theorem anyon_braiding_naturality_right {A : AnyonSystem I}
    (X : AnyonCat A) {Y Z : AnyonCat A} (f : Y ⟶ Z) :
    X ◁ f ≫ anyonBraidingHom X Z = anyonBraidingHom X Y ≫ f ▷ X := by
  ext c q p
  rcases q with ⟨b₂, a₂, hba₂, z₂, x₂⟩
  rcases p with ⟨a₁, b₁, hab₁, x₁, y₁⟩
  simp only [comp_mat, whiskerLeft_eq_anyonTensorHom, whiskerRight_eq_anyonTensorHom]
  rw [mul_anyonBraidingHom_apply _ _ hab₁ x₁ y₁,
    anyonBraidingHom_mul_apply _ hba₂ z₂ x₂]
  rcases eq_or_ne a₁ a₂ with rfl | ha <;> rcases eq_or_ne b₁ b₂ with rfl | hb
  · simp [anyonTensorHom_mat_apply, Matrix.one_apply, eq_comm]
    split_ifs <;> ring
  all_goals simp_all [anyonTensorHom_mat_apply, Ne.symm]

private theorem anyon_braiding_naturality_left {A : AnyonSystem I}
    {X Y : AnyonCat A} (f : X ⟶ Y) (Z : AnyonCat A) :
    f ▷ Z ≫ anyonBraidingHom Y Z = anyonBraidingHom X Z ≫ Z ◁ f := by
  ext c q p
  rcases q with ⟨b₂, a₂, hba₂, z₂, y₂⟩
  rcases p with ⟨a₁, b₁, hab₁, x₁, z₁⟩
  simp only [comp_mat, whiskerLeft_eq_anyonTensorHom, whiskerRight_eq_anyonTensorHom]
  rw [mul_anyonBraidingHom_apply _ _ hab₁ x₁ z₁,
    anyonBraidingHom_mul_apply _ hba₂ z₂ y₂]
  rcases eq_or_ne a₁ a₂ with rfl | ha <;> rcases eq_or_ne b₁ b₂ with rfl | hb
  · simp [anyonTensorHom_mat_apply, Matrix.one_apply, eq_comm]
    split_ifs <;> ring
  all_goals simp_all [anyonTensorHom_mat_apply, Ne.symm]

private theorem anyon_hexagon_reverse {A : AnyonSystem I} (X Y Z : AnyonCat A) :
    (α_ X Y Z).inv ≫ anyonBraidingHom (X ⊗ Y) Z ≫ (α_ Z X Y).inv =
      X ◁ anyonBraidingHom Y Z ≫ (α_ X Z Y).inv ≫ anyonBraidingHom X Z ▷ Y := by
  ext d p q
  rcases p with ⟨e, b₂, hebd, ⟨c₂, a₂, hcae, z₂, x₂⟩, y₂⟩
  rcases q with ⟨a₁, g, hagd, x₁, ⟨b₁, c₁, hbcg, y₁, z₁⟩⟩
  simp only [comp_mat, associator_inv_eq, whiskerLeft_eq_anyonTensorHom,
    whiskerRight_eq_anyonTensorHom]
  let brYZ : anyonTensorObj Y Z ⟶ anyonTensorObj Z Y := anyonBraidingHom Y Z
  let brXZ : anyonTensorObj X Z ⟶ anyonTensorObj Z X := anyonBraidingHom X Z
  let brXYZ : anyonTensorObj (anyonTensorObj X Y) Z ⟶ anyonTensorObj Z (anyonTensorObj X Y) :=
    anyonBraidingHom (anyonTensorObj X Y) Z
  change (((anyonAssociatorInv Z X Y).mat d * brXYZ.mat d) *
      (anyonAssociatorInv X Y Z).mat d)
      ⟨e, b₂, hebd, ⟨c₂, a₂, hcae, z₂, x₂⟩, y₂⟩
      ⟨a₁, g, hagd, x₁, ⟨b₁, c₁, hbcg, y₁, z₁⟩⟩ =
    (((anyonTensorHom brXZ (𝟙 Y)).mat d * (anyonAssociatorInv X Z Y).mat d) *
      (anyonTensorHom (𝟙 X) brYZ).mat d)
      ⟨e, b₂, hebd, ⟨c₂, a₂, hcae, z₂, x₂⟩, y₂⟩
      ⟨a₁, g, hagd, x₁, ⟨b₁, c₁, hbcg, y₁, z₁⟩⟩
  rw [mul_anyonAssociatorInv_apply (X := X) (Y := Y) (Z := Z) _ _ hbcg hagd x₁ y₁ z₁]
  have hrhs1 : (((anyonTensorHom brXZ (𝟙 Y)).mat d * (anyonAssociatorInv X Z Y).mat d) *
      (anyonTensorHom (𝟙 X) brYZ).mat d)
      ⟨e, b₂, hebd, ⟨c₂, a₂, hcae, z₂, x₂⟩, y₂⟩
      ⟨a₁, g, hagd, x₁, ⟨b₁, c₁, hbcg, y₁, z₁⟩⟩ =
      ((anyonTensorHom brXZ (𝟙 Y)).mat d * (anyonAssociatorInv X Z Y).mat d)
        ⟨e, b₂, hebd, ⟨c₂, a₂, hcae, z₂, x₂⟩, y₂⟩
        ⟨a₁, g, hagd, x₁, ⟨c₁, b₁, A.admissibleTriple_comm.mp hbcg, z₁, y₁⟩⟩ *
        A.rSym b₁ c₁ g := by
    rw [mul_whiskerLeft_id_apply (X := X) (Y := anyonTensorObj Y Z) (Z := anyonTensorObj Z Y)
      _ brYZ _ hagd x₁ ⟨b₁, c₁, hbcg, y₁, z₁⟩]
    rw [Finset.sum_eq_single ⟨c₁, b₁, A.admissibleTriple_comm.mp hbcg, z₁, y₁⟩]
    · simp [brYZ]
    · intro q' _ hq'
      simp only [brYZ, anyonBraidingHom_mat_apply]
      split_ifs with hL hR hxy
      · rcases q' with ⟨qc, qb, qadm, qz, qy⟩
        dsimp only at hL hR; cases hL; cases hR
        dsimp only at hxy; rcases hxy with ⟨rfl, rfl⟩
        exact absurd rfl hq'
      all_goals simp
    · intro h; exact absurd (Finset.mem_univ _) h
  have hrhs2 : ((anyonTensorHom brXZ (𝟙 Y)).mat d * (anyonAssociatorInv X Z Y).mat d)
      ⟨e, b₂, hebd, ⟨c₂, a₂, hcae, z₂, x₂⟩, y₂⟩
      ⟨a₁, g, hagd, x₁, ⟨c₁, b₁, A.admissibleTriple_comm.mp hbcg, z₁, y₁⟩⟩ =
      A.rSym a₂ c₂ e * (anyonAssociatorInv X Z Y).mat d
        ⟨e, b₂, hebd, ⟨a₂, c₂, A.admissibleTriple_comm.mp hcae, x₂, z₂⟩, y₂⟩
        ⟨a₁, g, hagd, x₁, ⟨c₁, b₁, A.admissibleTriple_comm.mp hbcg, z₁, y₁⟩⟩ := by
    rw [whiskerRight_id_mul_apply brXZ _ hebd ⟨c₂, a₂, hcae, z₂, x₂⟩ y₂]
    rw [Finset.sum_eq_single (⟨a₂, c₂, A.admissibleTriple_comm.mp hcae, x₂, z₂⟩ :
        TensorIdx A X Z e)]
    · simp [brXZ]
    · intro t _ ht
      simp only [brXZ, anyonBraidingHom_mat_apply]
      split_ifs with hL hR hxy
      · rcases t with ⟨ta, tc, tadm, tx, tz⟩
        dsimp only at hL hR; cases hL; cases hR
        dsimp only at hxy; rcases hxy with ⟨rfl, rfl⟩
        exact absurd rfl ht
      all_goals simp
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hrhs1, hrhs2]
  by_cases hmatch : a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂
  · rcases hmatch with ⟨rfl, rfl, rfl⟩
    by_cases hxyz : x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂
    · rcases hxyz with ⟨rfl, rfl, rfl⟩
      have hlhs : (∑ f : I,
          if hf : A.AdmissibleTriple a₁ b₁ f ∧ A.AdmissibleTriple f c₁ d then
            ((anyonAssociatorInv Z X Y).mat d * brXYZ.mat d)
              ⟨e, b₁, hebd, ⟨c₁, a₁, hcae, z₁, x₁⟩, y₁⟩
              ⟨f, c₁, hf.2, ⟨a₁, b₁, hf.1, x₁, y₁⟩, z₁⟩ * A.F a₁ b₁ c₁ d f g
          else 0) =
          ∑ f : I, A.F c₁ a₁ b₁ d e f * A.rSym f c₁ d * A.F a₁ b₁ c₁ d f g := by
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        by_cases hf : A.AdmissibleTriple a₁ b₁ f ∧ A.AdmissibleTriple f c₁ d
        · simp only [hf, and_self, ↓reduceDIte]
          rw [mul_anyonBraidingHom_apply (X := anyonTensorObj X Y) (Y := Z) _ _ hf.2
            ⟨a₁, b₁, hf.1, x₁, y₁⟩ z₁]
          simp [anyonAssociatorInv_mat_apply]
        · simp [hf, A.sixJ.admissible_zero a₁ b₁ c₁ d f g fun hs ↦
            hf ⟨(admissibleSextuple_iff.mp hs).1, (admissibleSextuple_iff.mp hs).2.1⟩]
      rw [hlhs]
      simp only [anyonAssociatorInv_mat_apply, ↓reduceDIte, ↓reduceIte, and_self]
      exact (A.hexagon_pos a₁ b₁ c₁ d e g).symm
    · have hlhs0 : (∑ f : I,
          if hf : A.AdmissibleTriple a₁ b₁ f ∧ A.AdmissibleTriple f c₁ d then
            ((anyonAssociatorInv Z X Y).mat d * brXYZ.mat d)
              ⟨e, b₁, hebd, ⟨c₁, a₁, hcae, z₂, x₂⟩, y₂⟩
              ⟨f, c₁, hf.2, ⟨a₁, b₁, hf.1, x₁, y₁⟩, z₁⟩ * A.F a₁ b₁ c₁ d f g
          else 0) = 0 := Finset.sum_eq_zero fun f _ ↦ by
        split_ifs with hf
        · rw [mul_anyonBraidingHom_apply (X := anyonTensorObj X Y) (Y := Z) _ _ hf.2
            ⟨a₁, b₁, hf.1, x₁, y₁⟩ z₁]
          simp only [anyonAssociatorInv_mat_apply, ↓reduceDIte]
          split_ifs with h
          · exact absurd ⟨h.2.1, h.2.2, h.1⟩ hxyz
          · simp
        · rfl
      simp only [anyonAssociatorInv_mat_apply, ↓reduceDIte]
      split_ifs with h
      · exact absurd ⟨h.1, h.2.2, h.2.1⟩ hxyz
      · simp [hlhs0]
  · have hlhs0 : (∑ f : I,
        if hf : A.AdmissibleTriple a₁ b₁ f ∧ A.AdmissibleTriple f c₁ d then
          ((anyonAssociatorInv Z X Y).mat d * brXYZ.mat d)
            ⟨e, b₂, hebd, ⟨c₂, a₂, hcae, z₂, x₂⟩, y₂⟩
            ⟨f, c₁, hf.2, ⟨a₁, b₁, hf.1, x₁, y₁⟩, z₁⟩ * A.F a₁ b₁ c₁ d f g
        else 0) = 0 := Finset.sum_eq_zero fun f _ ↦ by
      split_ifs with hf
      · rw [mul_anyonBraidingHom_apply (X := anyonTensorObj X Y) (Y := Z) _ _ hf.2
          ⟨a₁, b₁, hf.1, x₁, y₁⟩ z₁]
        simp only [anyonAssociatorInv_mat_apply]
        split_ifs with h1 h2 h3
        · exact absurd ⟨h2, h3, h1⟩ hmatch
        all_goals simp
      · rfl
    simp only [anyonAssociatorInv_mat_apply]
    split_ifs with h1 h2 h3
    · exact absurd ⟨h1, h3, h2⟩ hmatch
    all_goals simp [hlhs0]

private theorem anyon_hexagon_forward_inv {A : AnyonSystem I} (X Y Z : AnyonCat A) :
    (α_ Y Z X).inv ≫ anyonBraidingInv X (Y ⊗ Z) ≫ (α_ X Y Z).inv =
      Y ◁ anyonBraidingInv X Z ≫ (α_ Y X Z).inv ≫ anyonBraidingInv X Y ▷ Z := by
  ext d p q
  rcases p with ⟨e, b₂, hebd, ⟨c₂, a₂, hcae, x₂, y₂⟩, z₂⟩
  rcases q with ⟨a₁, g, hagd, y₁, ⟨b₁, c₁, hbcg, z₁, x₁⟩⟩
  simp only [comp_mat, associator_inv_eq, whiskerLeft_eq_anyonTensorHom,
    whiskerRight_eq_anyonTensorHom]
  let brXZ : anyonTensorObj Z X ⟶ anyonTensorObj X Z := anyonBraidingInv X Z
  let brXY : anyonTensorObj Y X ⟶ anyonTensorObj X Y := anyonBraidingInv X Y
  let brXYZ : anyonTensorObj (anyonTensorObj Y Z) X ⟶ anyonTensorObj X (anyonTensorObj Y Z) :=
    anyonBraidingInv X (anyonTensorObj Y Z)
  change (((anyonAssociatorInv X Y Z).mat d * brXYZ.mat d) *
      (anyonAssociatorInv Y Z X).mat d)
      ⟨e, b₂, hebd, ⟨c₂, a₂, hcae, x₂, y₂⟩, z₂⟩
      ⟨a₁, g, hagd, y₁, ⟨b₁, c₁, hbcg, z₁, x₁⟩⟩ =
    (((anyonTensorHom brXY (𝟙 Z)).mat d * (anyonAssociatorInv Y X Z).mat d) *
      (anyonTensorHom (𝟙 Y) brXZ).mat d)
      ⟨e, b₂, hebd, ⟨c₂, a₂, hcae, x₂, y₂⟩, z₂⟩
      ⟨a₁, g, hagd, y₁, ⟨b₁, c₁, hbcg, z₁, x₁⟩⟩
  rw [mul_anyonAssociatorInv_apply (X := Y) (Y := Z) (Z := X) _ _ hbcg hagd y₁ z₁ x₁]
  have hrhs1 : (((anyonTensorHom brXY (𝟙 Z)).mat d * (anyonAssociatorInv Y X Z).mat d) *
      (anyonTensorHom (𝟙 Y) brXZ).mat d)
      ⟨e, b₂, hebd, ⟨c₂, a₂, hcae, x₂, y₂⟩, z₂⟩
      ⟨a₁, g, hagd, y₁, ⟨b₁, c₁, hbcg, z₁, x₁⟩⟩ =
      ((anyonTensorHom brXY (𝟙 Z)).mat d * (anyonAssociatorInv Y X Z).mat d)
        ⟨e, b₂, hebd, ⟨c₂, a₂, hcae, x₂, y₂⟩, z₂⟩
        ⟨a₁, g, hagd, y₁, ⟨c₁, b₁, A.admissibleTriple_comm.mp hbcg, x₁, z₁⟩⟩ *
        (A.rSym c₁ b₁ g)⁻¹ := by
    rw [mul_whiskerLeft_id_apply (X := Y) (Y := anyonTensorObj Z X) (Z := anyonTensorObj X Z)
      _ brXZ _ hagd y₁ ⟨b₁, c₁, hbcg, z₁, x₁⟩]
    rw [Finset.sum_eq_single ⟨c₁, b₁, A.admissibleTriple_comm.mp hbcg, x₁, z₁⟩]
    · simp [brXZ]
    · intro q' _ hq'
      simp only [brXZ, anyonBraidingInv_mat_apply]
      split_ifs with hL hR hxy
      · rcases q' with ⟨qc, qb, qadm, qx, qz⟩
        dsimp only at hL hR; cases hL; cases hR
        dsimp only at hxy; rcases hxy with ⟨rfl, rfl⟩
        exact absurd rfl hq'
      all_goals simp
    · intro h; exact absurd (Finset.mem_univ _) h
  have hrhs2 : ((anyonTensorHom brXY (𝟙 Z)).mat d * (anyonAssociatorInv Y X Z).mat d)
      ⟨e, b₂, hebd, ⟨c₂, a₂, hcae, x₂, y₂⟩, z₂⟩
      ⟨a₁, g, hagd, y₁, ⟨c₁, b₁, A.admissibleTriple_comm.mp hbcg, x₁, z₁⟩⟩ =
      (A.rSym c₂ a₂ e)⁻¹ * (anyonAssociatorInv Y X Z).mat d
        ⟨e, b₂, hebd, ⟨a₂, c₂, A.admissibleTriple_comm.mp hcae, y₂, x₂⟩, z₂⟩
        ⟨a₁, g, hagd, y₁, ⟨c₁, b₁, A.admissibleTriple_comm.mp hbcg, x₁, z₁⟩⟩ := by
    rw [whiskerRight_id_mul_apply brXY _ hebd ⟨c₂, a₂, hcae, x₂, y₂⟩ z₂]
    rw [Finset.sum_eq_single (⟨a₂, c₂, A.admissibleTriple_comm.mp hcae, y₂, x₂⟩ :
        TensorIdx A Y X e)]
    · simp [brXY]
    · intro t _ ht
      simp only [brXY, anyonBraidingInv_mat_apply]
      split_ifs with hL hR hxy
      · rcases t with ⟨ta, tc, tadm, ty, tx⟩
        dsimp only at hL hR; cases hL; cases hR
        dsimp only at hxy; rcases hxy with ⟨rfl, rfl⟩
        exact absurd rfl ht
      all_goals simp
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hrhs1, hrhs2]
  by_cases hmatch : a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂
  · rcases hmatch with ⟨rfl, rfl, rfl⟩
    by_cases hxyz : y₁ = y₂ ∧ z₁ = z₂ ∧ x₁ = x₂
    · rcases hxyz with ⟨rfl, rfl, rfl⟩
      have hlhs : (∑ f : I,
          if hf : A.AdmissibleTriple a₁ b₁ f ∧ A.AdmissibleTriple f c₁ d then
            ((anyonAssociatorInv X Y Z).mat d * brXYZ.mat d)
              ⟨e, b₁, hebd, ⟨c₁, a₁, hcae, x₁, y₁⟩, z₁⟩
              ⟨f, c₁, hf.2, ⟨a₁, b₁, hf.1, y₁, z₁⟩, x₁⟩ * A.F a₁ b₁ c₁ d f g
          else 0) =
          ∑ f : I, A.F c₁ a₁ b₁ d e f * (A.rSym c₁ f d)⁻¹ * A.F a₁ b₁ c₁ d f g := by
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        by_cases hf : A.AdmissibleTriple a₁ b₁ f ∧ A.AdmissibleTriple f c₁ d
        · simp only [hf, and_self, ↓reduceDIte]
          rw [mul_anyonBraidingInv_apply (X := X) (Y := anyonTensorObj Y Z) _ _ hf.2
            ⟨a₁, b₁, hf.1, y₁, z₁⟩ x₁]
          simp [anyonAssociatorInv_mat_apply]
        · simp [hf, A.sixJ.admissible_zero a₁ b₁ c₁ d f g fun hs ↦
            hf ⟨(admissibleSextuple_iff.mp hs).1, (admissibleSextuple_iff.mp hs).2.1⟩]
      rw [hlhs]
      simp only [anyonAssociatorInv_mat_apply, ↓reduceDIte, ↓reduceIte, and_self]
      exact (A.hexagon_neg a₁ b₁ c₁ d e g).symm
    · have hlhs0 : (∑ f : I,
          if hf : A.AdmissibleTriple a₁ b₁ f ∧ A.AdmissibleTriple f c₁ d then
            ((anyonAssociatorInv X Y Z).mat d * brXYZ.mat d)
              ⟨e, b₁, hebd, ⟨c₁, a₁, hcae, x₂, y₂⟩, z₂⟩
              ⟨f, c₁, hf.2, ⟨a₁, b₁, hf.1, y₁, z₁⟩, x₁⟩ * A.F a₁ b₁ c₁ d f g
          else 0) = 0 := Finset.sum_eq_zero fun f _ ↦ by
        split_ifs with hf
        · rw [mul_anyonBraidingInv_apply (X := X) (Y := anyonTensorObj Y Z) _ _ hf.2
            ⟨a₁, b₁, hf.1, y₁, z₁⟩ x₁]
          simp only [anyonAssociatorInv_mat_apply, ↓reduceDIte]
          split_ifs with h
          · exact absurd ⟨h.2.1, h.2.2, h.1⟩ hxyz
          · simp
        · rfl
      simp only [anyonAssociatorInv_mat_apply, ↓reduceDIte]
      split_ifs with h
      · exact absurd ⟨h.1, h.2.2, h.2.1⟩ hxyz
      · simp [hlhs0]
  · have hlhs0 : (∑ f : I,
        if hf : A.AdmissibleTriple a₁ b₁ f ∧ A.AdmissibleTriple f c₁ d then
          ((anyonAssociatorInv X Y Z).mat d * brXYZ.mat d)
            ⟨e, b₂, hebd, ⟨c₂, a₂, hcae, x₂, y₂⟩, z₂⟩
            ⟨f, c₁, hf.2, ⟨a₁, b₁, hf.1, y₁, z₁⟩, x₁⟩ * A.F a₁ b₁ c₁ d f g
        else 0) = 0 := Finset.sum_eq_zero fun f _ ↦ by
      split_ifs with hf
      · rw [mul_anyonBraidingInv_apply (X := X) (Y := anyonTensorObj Y Z) _ _ hf.2
          ⟨a₁, b₁, hf.1, y₁, z₁⟩ x₁]
        simp only [anyonAssociatorInv_mat_apply]
        split_ifs with h1 h2 h3
        · exact absurd ⟨h2, h3, h1⟩ hmatch
        all_goals simp
      · rfl
    simp only [anyonAssociatorInv_mat_apply]
    split_ifs with h1 h2 h3
    · exact absurd ⟨h1, h3, h2⟩ hmatch
    all_goals simp [hlhs0]

private theorem anyon_hexagon_forward {A : AnyonSystem I} (X Y Z : AnyonCat A) :
    (α_ X Y Z).hom ≫ anyonBraidingHom X (Y ⊗ Z) ≫ (α_ Y Z X).hom =
      anyonBraidingHom X Y ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ anyonBraidingHom X Z := by
  let lhsIso : (X ⊗ Y) ⊗ Z ≅ Y ⊗ (Z ⊗ X) :=
    (α_ X Y Z) ≪≫ anyonBraiding X (Y ⊗ Z) ≪≫ (α_ Y Z X)
  let rhsIso : (X ⊗ Y) ⊗ Z ≅ Y ⊗ (Z ⊗ X) :=
    whiskerRightIso (anyonBraiding X Y) Z ≪≫ (α_ Y X Z) ≪≫
      whiskerLeftIso Y (anyonBraiding X Z)
  have hinv : lhsIso.symm.hom = rhsIso.symm.hom := by
    simpa [lhsIso, rhsIso, Category.assoc] using (anyon_hexagon_forward_inv X Y Z)
  exact congrArg Iso.inv (Iso.ext hinv)

/-- Braided monoidal category structure on `AnyonCat A` induced by the $R$-symbols of `A`. -/
instance instBraidedCategoryAnyonCat (A : AnyonSystem I) : BraidedCategory (AnyonCat A) where
  braiding := anyonBraiding
  braiding_naturality_right := by exact anyon_braiding_naturality_right
  braiding_naturality_left := by exact anyon_braiding_naturality_left
  hexagon_forward := by exact anyon_hexagon_forward
  hexagon_reverse := by exact anyon_hexagon_reverse

@[simp]
theorem braiding_hom_eq {A : AnyonSystem I} (X Y : AnyonCat A) :
    (β_ X Y).hom = anyonBraidingHom X Y := (rfl)

@[simp]
theorem braiding_inv_eq {A : AnyonSystem I} (X Y : AnyonCat A) :
    (β_ X Y).inv = anyonBraidingInv X Y := (rfl)

/-- Matrix entry of the braiding `simpleObj A a ⊗ simpleObj A b ⟶ simpleObj A b ⊗ simpleObj A a`
in sector `c` is the $R$-symbol `A.rSym a b c`. -/
theorem braiding_simpleObj_mat_apply {A : AnyonSystem I} (a b c : I)
    (q : TensorIdx A (simpleObj A b) (simpleObj A a) c)
    (p : TensorIdx A (simpleObj A a) (simpleObj A b) c) :
    (β_ (simpleObj A a) (simpleObj A b)).hom.mat c q p = A.rSym a b c := by
  rcases q with ⟨qb, qa, _, ⟨⟨rfl⟩⟩, ⟨⟨rfl⟩⟩⟩
  rcases p with ⟨pa, pb, _, ⟨⟨rfl⟩⟩, ⟨⟨rfl⟩⟩⟩
  simp [Subsingleton.elim _ (simpleIdx A _)]

/-- Basis projection onto the unique channel `(a, b) → c` in `simpleObj A a ⊗ simpleObj A b`
followed by inclusion into `simpleObj A b ⊗ simpleObj A a` (`|ab; c⟩` in
`\eqref{anyonic braiding op}`). -/
def simpleBraidingSector {A : AnyonSystem I} (a b c : I) :
    simpleObj A a ⊗ simpleObj A b ⟶ simpleObj A b ⊗ simpleObj A a where
  mat d := Matrix.of fun _ _ ↦ if d = c then 1 else 0

@[simp]
theorem simpleBraidingSector_mat_apply {A : AnyonSystem I} (a b c d : I)
    (q : TensorIdx A (simpleObj A b) (simpleObj A a) d)
    (p : TensorIdx A (simpleObj A a) (simpleObj A b) d) :
    (simpleBraidingSector a b c).mat d q p = if d = c then 1 else 0 := (rfl)

/-- Explicit $R$-move decomposition `\eqref{anyonic braiding op}` on simple objects:
`R_{ab} = ∑ c, N^{ab}_c R^{ab}_c |ab; c⟩`. -/
theorem braiding_simpleObj_eq_sum {A : AnyonSystem I} (a b : I) :
    (β_ (simpleObj A a) (simpleObj A b)).hom =
      ∑ c : I, (A.N a b c : ℂ) • (A.rSym a b c • simpleBraidingSector a b c) := by
  ext d q p
  have hadm : A.AdmissibleTriple a b d := by
    rcases p with ⟨pa, pb, padm, ⟨⟨rfl⟩⟩, ⟨⟨rfl⟩⟩⟩; exact padm
  have hN : (A.N a b d : ℂ) = 1 := by
    rw [A.N_eq_one_iff.mpr hadm]; norm_num
  simp only [braiding_simpleObj_mat_apply, hom_sum_mat, hom_smul_mat,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single d]
  · simp [hN]
  · intro c _ hcd; simp [Ne.symm hcd]
  · intro hd; exact absurd (Finset.mem_univ d) hd

end Braiding

/-! ### 2. Fusion-space decompositions, $F$-moves, braid representation, and `End(a^⊗m)` -/

section FusionDecompAndBraidRep

variable {I : Type u} [Fintype I] [DecidableEq I]

private def simplePairIdxEquiv (A : AnyonSystem I) (a b c : I) :
    (simpleObj A a ⊗ simpleObj A b).Idx c ≃ ULift.{u} (PLift (A.AdmissibleTriple a b c)) where
  toFun p := by rcases p with ⟨_, _, adm, ⟨⟨rfl⟩⟩, ⟨⟨rfl⟩⟩⟩; exact ULift.up (PLift.up adm)
  invFun h := ⟨a, b, h.down.down, simpleIdx A a, simpleIdx A b⟩
  left_inv p := by rcases p with ⟨_, _, _, ⟨⟨rfl⟩⟩, ⟨⟨rfl⟩⟩⟩; rfl
  right_inv h := by rcases h with ⟨⟨_⟩⟩; rfl

/-- Fusion space dimension `dim Hom(a ⊗ b, c) = N^{ab}_c` (`V^{ab}_c`, `anyon_systems.tex` L82). -/
theorem finrank_hom_tensor_simpleObj (A : AnyonSystem I) (a b c : I) :
    Module.finrank ℂ (simpleObj A a ⊗ simpleObj A b ⟶ simpleObj A c) = A.N a b c := by
  rw [(pairedPowHomEquiv A (simpleObj A a ⊗ simpleObj A b) c).finrank_eq,
    Module.finrank_fintype_fun_eq_card, Fintype.card_congr (simplePairIdxEquiv A a b c)]
  by_cases h : A.AdmissibleTriple a b c
  · have : Unique (ULift.{u} (PLift (A.AdmissibleTriple a b c))) :=
      ⟨⟨ULift.up (PLift.up h)⟩, fun ⟨⟨_⟩⟩ ↦ rfl⟩
    rw [Fintype.card_unique, A.N_eq_one_iff.mpr h]
  · have : IsEmpty (ULift.{u} (PLift (A.AdmissibleTriple a b c))) :=
      ⟨fun ⟨⟨hp⟩⟩ ↦ h hp⟩
    rw [Fintype.card_eq_zero, A.N_eq_zero_of_not_admissible h]

/-- Left-associated $m$-fold tensor product `((a_1 ⊗ a_2) ⊗ ⋯) ⊗ a_m` in `AnyonCat A`. -/
def leftTensorPow (A : AnyonSystem I) : ∀ {m : ℕ}, (Fin m → I) → AnyonCat A
  | 0, _ => simpleObj A A.one
  | 1, as => simpleObj A (as 0)
  | k + 2, as =>
      leftTensorPow A (Fin.init (n := k + 1) as) ⊗ simpleObj A (as (Fin.last (k + 1)))

@[simp]
theorem leftTensorPow_zero (A : AnyonSystem I) (as : Fin 0 → I) :
    leftTensorPow A as = simpleObj A A.one := (rfl)

@[simp]
theorem leftTensorPow_one (A : AnyonSystem I) (as : Fin 1 → I) :
    leftTensorPow A as = simpleObj A (as 0) := (rfl)

@[simp]
theorem leftTensorPow_succ_succ (A : AnyonSystem I) {k : ℕ} (as : Fin (k + 2) → I) :
    leftTensorPow A as =
      leftTensorPow A (Fin.init (n := k + 1) as) ⊗ simpleObj A (as (Fin.last (k + 1))) :=
  (rfl)

/-- Standard left-associated admissible fusion tree labeling a basis element of
`V^{a_1, \dots, a_m}_c` (`\eqref{m anyon decomp}`). -/
structure StdFusionTree (A : AnyonSystem I) {m : ℕ} (as : Fin m → I) (c : I) : Type u where
  /-- Internal spine labels `e_1, \dots, e_{m-2}` (`0`-indexed). -/
  e : Fin (m - 2) → I
  /-- Head vertex admissibility `e_0 ∈ a_0 × a_1` (or `c ∈ a_0 × a_1` when `m = 2`). -/
  head_adm : ∀ _hm : 2 ≤ m,
    A.AdmissibleTriple (as ⟨0, by omega⟩) (as ⟨1, by omega⟩)
      (if hs : 0 < m - 2 then e ⟨0, hs⟩ else c)
  /-- Step vertex admissibility `e_{j+1} ∈ e_j × a_{j+2}` for `0 ≤ j < m - 3`. -/
  step_adm : ∀ j : Fin (m - 3),
    A.AdmissibleTriple (e ⟨j.1, by have := j.isLt; omega⟩)
      (as ⟨j.1 + 2, by have := j.isLt; omega⟩)
      (e ⟨j.1 + 1, by have := j.isLt; omega⟩)
  /-- Root vertex admissibility `c ∈ e_{m-3} × a_{m-1}` for `m ≥ 3`. -/
  last_adm : ∀ _hm : 3 ≤ m,
    A.AdmissibleTriple (e ⟨m - 3, by omega⟩) (as ⟨m - 1, by omega⟩) c
  /-- At `m = 1`, the input label `a_0` equals `c`. -/
  one_eq : ∀ _hm : m = 1, as ⟨0, by omega⟩ = c
  /-- At `m = 0`, the root label `c` equals the vacuum `A.one`. -/
  zero_eq : m = 0 → c = A.one

@[ext]
theorem StdFusionTree.ext {A : AnyonSystem I} {m : ℕ} {as : Fin m → I} {c : I}
    {T₁ T₂ : StdFusionTree A as c} (he : ∀ j, T₁.e j = T₂.e j) : T₁ = T₂ := by
  cases T₁; cases T₂; simp only [StdFusionTree.mk.injEq]; exact funext he

/-- Subtype equivalence for `StdFusionTree A as c` used for `DecidableEq` and `Fintype`. -/
def stdFusionTreeSigmaEquiv (A : AnyonSystem I) {m : ℕ} (as : Fin m → I) (c : I) :
    StdFusionTree A as c ≃
      { e : Fin (m - 2) → I //
        (∀ _hm : 2 ≤ m,
          A.AdmissibleTriple (as ⟨0, by omega⟩) (as ⟨1, by omega⟩)
            (if hs : 0 < m - 2 then e ⟨0, hs⟩ else c)) ∧
        (∀ j : Fin (m - 3),
          A.AdmissibleTriple (e ⟨j.1, by have := j.isLt; omega⟩)
            (as ⟨j.1 + 2, by have := j.isLt; omega⟩)
            (e ⟨j.1 + 1, by have := j.isLt; omega⟩)) ∧
        (∀ _hm : 3 ≤ m,
          A.AdmissibleTriple (e ⟨m - 3, by omega⟩) (as ⟨m - 1, by omega⟩) c) ∧
        (∀ _hm : m = 1, as ⟨0, by omega⟩ = c) ∧ (m = 0 → c = A.one) } where
  toFun T := ⟨T.e, T.head_adm, T.step_adm, T.last_adm, T.one_eq, T.zero_eq⟩
  invFun s := ⟨s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2⟩
  left_inv T := by cases T; rfl
  right_inv s := by rcases s with ⟨_, _⟩; rfl

instance instDecidableEqStdFusionTree (A : AnyonSystem I) {m : ℕ} (as : Fin m → I) (c : I) :
    DecidableEq (StdFusionTree A as c) :=
  Equiv.decidableEq (stdFusionTreeSigmaEquiv A as c)

instance instFintypeStdFusionTree (A : AnyonSystem I) {m : ℕ} (as : Fin m → I) (c : I) :
    Fintype (StdFusionTree A as c) :=
  Fintype.ofEquiv _ (stdFusionTreeSigmaEquiv A as c).symm

private theorem StdFusionTree.heq_of_eq
    {A : AnyonSystem I} {m : ℕ} {as : Fin m → I} {c₁ c₂ : I} (hc : c₁ = c₂)
    {T₁ : StdFusionTree A as c₁} {T₂ : StdFusionTree A as c₂}
    (he : ∀ j, T₁.e j = T₂.e j) : HEq T₁ T₂ := by
  subst hc; exact _root_.heq_of_eq (StdFusionTree.ext he)

private def stdFusionTreeStepEquiv (A : AnyonSystem I) {k : ℕ} (as : Fin (k + 3) → I) (c : I) :
    StdFusionTree A as c ≃
      Σ ℓ : { ℓ : I // A.AdmissibleTriple ℓ (as (Fin.last (k + 2))) c },
        StdFusionTree A (Fin.init as) ℓ.1 where
  toFun T :=
    ⟨⟨T.e ⟨k, by omega⟩, T.last_adm (by omega)⟩,
     { e j := T.e ⟨j.1, by omega⟩
       head_adm hm := by
         by_cases hk : 0 < k
         · simpa [hk, Fin.init] using T.head_adm (by omega)
         · have hk0 : k = 0 := by omega
           subst hk0
           simpa [Fin.init] using T.head_adm (by omega)
       step_adm j := by simpa [Fin.init] using T.step_adm ⟨j.1, by omega⟩
       last_adm hm := by
         have hk : 1 ≤ k := by omega
         have hj : k - 1 < (k + 3) - 3 := by omega
         simpa [Fin.init, show k - 1 + 2 = k + 1 by omega,
           show k - 1 + 1 = k by omega] using T.step_adm ⟨k - 1, hj⟩
       one_eq h := absurd h (by omega)
       zero_eq h := absurd h (by omega) }⟩
  invFun s :=
    { e j := if hj : j.1 < k then s.2.e ⟨j.1, by omega⟩ else s.1.1
      head_adm _ := by
        by_cases hk : k = 0
        · subst hk
          simpa [Fin.init] using s.2.head_adm (by omega)
        · have hs2 : 0 < k := by omega
          simpa [hk, hs2, Fin.init] using s.2.head_adm (by omega)
      step_adm j := by
        by_cases hj : j.1 + 1 < k
        · have hj0 : j.1 < k := by omega
          simpa [hj0, hj, Fin.init] using s.2.step_adm ⟨j.1, by omega⟩
        · have hjk : j.1 = k - 1 := by have := j.isLt; omega
          have hk0 : 1 ≤ k := by have := j.isLt; omega
          have hjlt : j.1 < k := by omega
          have hstep := s.2.last_adm (by omega)
          dsimp [Fin.init] at hstep
          have hidx1 : (⟨k + 2 - 3, by omega⟩ : Fin (k + 2 - 2)) = ⟨j.1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have hidx2 : (⟨k + 1, by omega⟩ : Fin (k + 3)) = ⟨j.1 + 2, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx1, hidx2] at hstep
          simpa [hjlt, hj] using hstep
      last_adm _ := by simpa [Fin.last] using s.1.2
      one_eq h := absurd h (by omega)
      zero_eq h := absurd h (by omega) }
  left_inv T := by
    ext j
    by_cases hj : j.1 < k
    · simp [hj]
    · have hjk : j.1 = k := by have := j.isLt; omega
      simp [show j = ⟨k, by omega⟩ from Fin.ext hjk]
  right_inv s := by
    rcases s with ⟨⟨ℓ, hadm⟩, prev⟩
    exact Sigma.ext (Subtype.ext (by simp))
      (StdFusionTree.heq_of_eq (by simp) fun j ↦ by
        have hjk : j.1 < k := by have := j.isLt; omega
        simp [hjk])

private def leftTensorPowIdxEquivStd (A : AnyonSystem I) :
    ∀ {m : ℕ} (as : Fin m → I) (c : I), (leftTensorPow A as).Idx c ≃ StdFusionTree A as c
  | 0, as, c =>
    { toFun p :=
        { e j := j.elim0
          head_adm h := absurd h (by decide)
          step_adm j := j.elim0
          last_adm h := absurd h (by decide)
          one_eq h := absurd h (by decide)
          zero_eq _ := p.down.down }
      invFun T := ULift.up (PLift.up (T.zero_eq rfl))
      left_inv p := by rcases p with ⟨⟨_⟩⟩; rfl
      right_inv T := by ext j; exact j.elim0 }
  | 1, as, c =>
    { toFun p :=
        { e j := j.elim0
          head_adm h := absurd h (by decide)
          step_adm j := j.elim0
          last_adm h := absurd h (by decide)
          one_eq _ := p.down.down.symm
          zero_eq h := absurd h (by decide) }
      invFun T := ULift.up (PLift.up (T.one_eq rfl).symm)
      left_inv p := by rcases p with ⟨⟨_⟩⟩; rfl
      right_inv T := by ext j; exact j.elim0 }
  | 2, as, c =>
    { toFun p := by
        rcases p with ⟨_, _, adm, ⟨⟨rfl⟩⟩, ⟨⟨rfl⟩⟩⟩
        exact
          { e j := j.elim0
            head_adm _ := by simpa [Fin.init] using adm
            step_adm j := j.elim0
            last_adm h := absurd h (by decide)
            one_eq h := absurd h (by decide)
            zero_eq h := absurd h (by decide) }
      invFun T := ⟨as 0, as 1, by simpa using T.head_adm (by decide),
        simpleIdx A (as 0), simpleIdx A (as 1)⟩
      left_inv p := by rcases p with ⟨_, _, _, ⟨⟨rfl⟩⟩, ⟨⟨rfl⟩⟩⟩; rfl
      right_inv T := by ext j; exact j.elim0 }
  | k + 3, as, c =>
    let step : (leftTensorPow A as).Idx c ≃
        Σ ℓ : { ℓ : I // A.AdmissibleTriple ℓ (as (Fin.last (k + 2))) c },
          (leftTensorPow A (Fin.init as)).Idx ℓ.1 :=
      { toFun q := ⟨⟨q.left, match q with | ⟨_, _, adm, _, ⟨⟨rfl⟩⟩⟩ => adm⟩, q.x⟩
        invFun s := ⟨s.1.1, as (Fin.last (k + 2)), s.1.2, s.2, simpleIdx A _⟩
        left_inv q := by rcases q with ⟨_, _, _, _, ⟨⟨rfl⟩⟩⟩; rfl
        right_inv s := by rcases s with ⟨⟨_, _⟩, _⟩; rfl }
    step.trans ((Equiv.sigmaCongrRight fun
        (ℓ : { ℓ : I // A.AdmissibleTriple ℓ (as (Fin.last (k + 2))) c }) ↦
      leftTensorPowIdxEquivStd A (Fin.init as) ℓ.1).trans (stdFusionTreeStepEquiv A as c).symm)

/-- Standard left-associated fusion-tree basis of `\mathrm{Hom}(a_1 \otimes \cdots \otimes a_m, c)`
formalizing `\eqref{m anyon decomp}`. -/
def stdFusionBasis (A : AnyonSystem I) {m : ℕ} (as : Fin m → I) (c : I) :
    Module.Basis (StdFusionTree A as c) ℂ (leftTensorPow A as ⟶ simpleObj A c) :=
  Module.Basis.ofEquivFun ((pairedPowHomEquiv A (leftTensorPow A as) c).trans
    (LinearEquiv.funCongrLeft ℂ ℂ (leftTensorPowIdxEquivStd A as c).symm))

/-- Dimension identity `\dim V^{a_1, \dots, a_m}_c = |\mathrm{StdFusionTree}|`
(`\eqref{m anyon decomp}`). -/
theorem finrank_hom_leftTensorPow (A : AnyonSystem I) {m : ℕ} (as : Fin m → I) (c : I) :
    Module.finrank ℂ (leftTensorPow A as ⟶ simpleObj A c) =
      Fintype.card (StdFusionTree A as c) :=
  Module.finrank_eq_card_basis (stdFusionBasis A as c)

/-- Sector index equivalence identifying `((a ⊗ b) ⊗ c).Idx d` with `LeftChannel R a b c d`. -/
def leftChannelTensorIdxEquiv (A : AnyonSystem I) (a b c d : I) :
    ((simpleObj A a ⊗ simpleObj A b) ⊗ simpleObj A c).Idx d ≃
      LeftChannel A.toMultiplicityFreeFusionRing a b c d where
  toFun p := by
    rcases p with ⟨e, c', hecd, ⟨a', b', habe, ⟨⟨rfl⟩⟩, ⟨⟨rfl⟩⟩⟩, ⟨⟨rfl⟩⟩⟩
    exact ⟨e, habe, hecd⟩
  invFun s := ⟨s.1, c, s.2.2, ⟨a, b, s.2.1, simpleIdx A a, simpleIdx A b⟩, simpleIdx A c⟩
  left_inv p := by rcases p with ⟨_, _, _, ⟨_, _, _, ⟨⟨rfl⟩⟩, ⟨⟨rfl⟩⟩⟩, ⟨⟨rfl⟩⟩⟩; rfl
  right_inv s := by rcases s with ⟨_, _⟩; rfl

/-- Sector index equivalence identifying `(a ⊗ (b ⊗ c)).Idx d` with `RightChannel R a b c d`. -/
def rightChannelTensorIdxEquiv (A : AnyonSystem I) (a b c d : I) :
    (simpleObj A a ⊗ (simpleObj A b ⊗ simpleObj A c)).Idx d ≃
      RightChannel A.toMultiplicityFreeFusionRing a b c d where
  toFun q := by
    rcases q with ⟨a', f, hafd, ⟨⟨rfl⟩⟩, ⟨b', c', hbcf, ⟨⟨rfl⟩⟩, ⟨⟨rfl⟩⟩⟩⟩
    exact ⟨f, hbcf, hafd⟩
  invFun s := ⟨a, s.1, s.2.2, simpleIdx A a, ⟨b, c, s.2.1, simpleIdx A b, simpleIdx A c⟩⟩
  left_inv q := by rcases q with ⟨_, _, _, ⟨⟨rfl⟩⟩, ⟨_, _, _, ⟨⟨rfl⟩⟩, ⟨⟨rfl⟩⟩⟩⟩; rfl
  right_inv s := by rcases s with ⟨_, _⟩; rfl

/-- Left-associated three-anyon fusion basis `|a, b; e⟩ |e, c; d⟩` (`\eqref{three anyon decomp}`).
-/
def threeLeftBasis (A : AnyonSystem I) (a b c d : I) :
    Module.Basis (LeftChannel A.toMultiplicityFreeFusionRing a b c d) ℂ
      ((simpleObj A a ⊗ simpleObj A b) ⊗ simpleObj A c ⟶ simpleObj A d) :=
  Module.Basis.ofEquivFun
    ((pairedPowHomEquiv A ((simpleObj A a ⊗ simpleObj A b) ⊗ simpleObj A c) d).trans
      (LinearEquiv.funCongrLeft ℂ ℂ (leftChannelTensorIdxEquiv A a b c d).symm))

/-- Right-associated three-anyon fusion basis `|a, f; d⟩ |b, c; f⟩` (`\eqref{three anyon decomp}`).
-/
def threeRightBasis (A : AnyonSystem I) (a b c d : I) :
    Module.Basis (RightChannel A.toMultiplicityFreeFusionRing a b c d) ℂ
      (simpleObj A a ⊗ (simpleObj A b ⊗ simpleObj A c) ⟶ simpleObj A d) :=
  Module.Basis.ofEquivFun
    ((pairedPowHomEquiv A (simpleObj A a ⊗ (simpleObj A b ⊗ simpleObj A c)) d).trans
      (LinearEquiv.funCongrLeft ℂ ℂ (rightChannelTensorIdxEquiv A a b c d).symm))

@[simp]
theorem threeLeftBasis_apply (A : AnyonSystem I) (a b c d : I)
    (e : LeftChannel A.toMultiplicityFreeFusionRing a b c d) :
    threeLeftBasis A a b c d e = deltaVector ((leftChannelTensorIdxEquiv A a b c d).symm e) := by
  rw [threeLeftBasis, Module.Basis.coe_ofEquivFun]
  dsimp only [LinearEquiv.trans_symm, LinearEquiv.trans_apply]
  have hpi : (LinearEquiv.funCongrLeft ℂ ℂ
      (leftChannelTensorIdxEquiv A a b c d).symm).symm (Pi.single e 1) =
      Pi.single ((leftChannelTensorIdxEquiv A a b c d).symm e) 1 := by
    funext i; simp [LinearEquiv.funCongrLeft_symm, Pi.single_apply, Equiv.eq_symm_apply, eq_comm]
  rw [hpi]
  exact (pairedPowHomEquiv A ((simpleObj A a ⊗ simpleObj A b) ⊗ simpleObj A c) d).injective
    (by simp [pairedPowHomEquiv_deltaVector])

@[simp]
theorem threeRightBasis_apply (A : AnyonSystem I) (a b c d : I)
    (f : RightChannel A.toMultiplicityFreeFusionRing a b c d) :
    threeRightBasis A a b c d f = deltaVector ((rightChannelTensorIdxEquiv A a b c d).symm f) := by
  rw [threeRightBasis, Module.Basis.coe_ofEquivFun]
  dsimp only [LinearEquiv.trans_symm, LinearEquiv.trans_apply]
  have hpi : (LinearEquiv.funCongrLeft ℂ ℂ
      (rightChannelTensorIdxEquiv A a b c d).symm).symm (Pi.single f 1) =
      Pi.single ((rightChannelTensorIdxEquiv A a b c d).symm f) 1 := by
    funext i; simp [LinearEquiv.funCongrLeft_symm, Pi.single_apply, Equiv.eq_symm_apply, eq_comm]
  rw [hpi]
  exact (pairedPowHomEquiv A (simpleObj A a ⊗ (simpleObj A b ⊗ simpleObj A c)) d).injective
    (by simp [pairedPowHomEquiv_deltaVector])

/-- Three-anyon $F$-move identity (Section 2.1, Figure `f move`):
`|a, b; e⟩ |e, c; d⟩ = ∑_f F^{abc}_{d; ef} |a, f; d⟩ |b, c; f⟩`. -/
theorem three_fMove_eq_sum (A : AnyonSystem I) (a b c d : I)
    (e : LeftChannel A.toMultiplicityFreeFusionRing a b c d) :
    (α_ (simpleObj A a) (simpleObj A b) (simpleObj A c)).inv ≫ threeLeftBasis A a b c d e =
      ∑ f : RightChannel A.toMultiplicityFreeFusionRing a b c d,
        A.F a b c d e.1 f.1 • threeRightBasis A a b c d f := by
  ext d' r q
  rcases r with ⟨⟨hd'⟩⟩; cases hd'
  rcases q with ⟨a', qf, hqafd, ⟨⟨ha'⟩⟩, ⟨b', c', hqbcf, ⟨⟨hb'⟩⟩, ⟨⟨hc'⟩⟩⟩⟩
  cases ha'; cases hb'; cases hc'
  simp only [comp_mat, associator_inv_eq, threeLeftBasis_apply, threeRightBasis_apply,
    hom_sum_mat, hom_smul_mat, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply]
  let p₀ := (leftChannelTensorIdxEquiv A a b c d).symm e
  let f₀ : RightChannel A.toMultiplicityFreeFusionRing a b c d := ⟨qf, hqbcf, hqafd⟩
  have hlhs : (∑ p : TensorIdx A ((simpleObj A a ⊗ simpleObj A b)) (simpleObj A c) d,
      (deltaVector p₀).mat d (simpleIdx A d) p *
        (anyonAssociatorInv (simpleObj A a) (simpleObj A b) (simpleObj A c)).mat d p
          ⟨a, qf, hqafd, simpleIdx A a, ⟨b, c, hqbcf, simpleIdx A b, simpleIdx A c⟩⟩) =
      A.F a b c d e.1 qf := by
    trans (deltaVector p₀).mat d (simpleIdx A d) p₀ *
        (anyonAssociatorInv (simpleObj A a) (simpleObj A b) (simpleObj A c)).mat d p₀
          ⟨a, qf, hqafd, simpleIdx A a, ⟨b, c, hqbcf, simpleIdx A b, simpleIdx A c⟩⟩
    · refine Finset.sum_eq_single p₀ ?_ (fun h ↦ absurd (Finset.mem_univ _) h)
      intro p _ hp
      simp [hp]
    · simp only [p₀, deltaVector_mat_self, ↓reduceIte, one_mul, leftChannelTensorIdxEquiv,
        Equiv.coe_fn_symm_mk, anyonAssociatorInv_mat_apply, ↓reduceDIte, ↓reduceIte, and_self]
  have hrhs : (∑ f : RightChannel A.toMultiplicityFreeFusionRing a b c d,
      A.F a b c d e.1 f.1 *
        (deltaVector ((rightChannelTensorIdxEquiv A a b c d).symm f)).mat d (simpleIdx A d)
          ⟨a, qf, hqafd, simpleIdx A a, ⟨b, c, hqbcf, simpleIdx A b, simpleIdx A c⟩⟩) =
      A.F a b c d e.1 qf := by
    trans A.F a b c d e.1 f₀.1 *
        (deltaVector ((rightChannelTensorIdxEquiv A a b c d).symm f₀)).mat d (simpleIdx A d)
          ⟨a, qf, hqafd, simpleIdx A a, ⟨b, c, hqbcf, simpleIdx A b, simpleIdx A c⟩⟩
    · refine Finset.sum_eq_single f₀ ?_ (fun h ↦ absurd (Finset.mem_univ _) h)
      intro f _ hf
      have hm : ¬ f.1 = qf := fun h ↦ hf (Subtype.ext h)
      have hne : (⟨a, qf, hqafd, simpleIdx A a, ⟨b, c, hqbcf, simpleIdx A b, simpleIdx A c⟩⟩ :
          (simpleObj A a ⊗ (simpleObj A b ⊗ simpleObj A c)).Idx d) ≠
          (rightChannelTensorIdxEquiv A a b c d).symm f := by
        intro heq; apply hm
        simpa [rightChannelTensorIdxEquiv] using
          congrArg (fun x ↦ (rightChannelTensorIdxEquiv A a b c d x).1) heq.symm
      simp [hne]
    · rw [deltaVector_mat_self]
      have hsub : (⟨a, qf, hqafd, simpleIdx A a, ⟨b, c, hqbcf, simpleIdx A b, simpleIdx A c⟩⟩ :
          (simpleObj A a ⊗ (simpleObj A b ⊗ simpleObj A c)).Idx d) =
          (rightChannelTensorIdxEquiv A a b c d).symm f₀ := rfl
      simp [f₀, hsub]
  change (∑ p : TensorIdx A (simpleObj A a ⊗ simpleObj A b) (simpleObj A c) d,
      (deltaVector p₀).mat d (simpleIdx A d) p *
        (anyonAssociatorInv (simpleObj A a) (simpleObj A b) (simpleObj A c)).mat d p
          ⟨a, qf, hqafd, simpleIdx A a, ⟨b, c, hqbcf, simpleIdx A b, simpleIdx A c⟩⟩) =
    ∑ f : RightChannel A.toMultiplicityFreeFusionRing a b c d,
      A.F a b c d e.1 f.1 *
        (deltaVector ((rightChannelTensorIdxEquiv A a b c d).symm f)).mat d (simpleIdx A d)
          ⟨a, qf, hqafd, simpleIdx A a, ⟨b, c, hqbcf, simpleIdx A b, simpleIdx A c⟩⟩
  rw [hlhs, hrhs]

/-- Inverse three-anyon $F$-move identity:
`(α_{a, b, c}).hom ≫ |a, f; d⟩ |b, c; f⟩ = ∑_e [F^{abc}_d]⁻¹_{fe} |a, b; e⟩ |e, c; d⟩`. -/
theorem three_fMove_inv_eq_sum (A : AnyonSystem I) (a b c d : I)
    (f : RightChannel A.toMultiplicityFreeFusionRing a b c d) :
    (α_ (simpleObj A a) (simpleObj A b) (simpleObj A c)).hom ≫ threeRightBasis A a b c d f =
      ∑ e : LeftChannel A.toMultiplicityFreeFusionRing a b c d,
        A.fInv a b c d f.1 e.1 • threeLeftBasis A a b c d e := by
  ext d' r p
  rcases r with ⟨⟨hd'⟩⟩; cases hd'
  rcases p with ⟨pe, c', hpecd, ⟨a', b', hpabe, ⟨⟨ha'⟩⟩, ⟨⟨hb'⟩⟩⟩, ⟨⟨hc'⟩⟩⟩
  cases ha'; cases hb'; cases hc'
  simp only [comp_mat, associator_hom_eq, threeLeftBasis_apply, threeRightBasis_apply,
    hom_sum_mat, hom_smul_mat, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply]
  let q₀ := (rightChannelTensorIdxEquiv A a b c d).symm f
  let e₀ : LeftChannel A.toMultiplicityFreeFusionRing a b c d := ⟨pe, hpabe, hpecd⟩
  have hlhs : (∑ q : TensorIdx A (simpleObj A a) (simpleObj A b ⊗ simpleObj A c) d,
      (deltaVector q₀).mat d (simpleIdx A d) q *
        (anyonAssociatorHom (simpleObj A a) (simpleObj A b) (simpleObj A c)).mat d q
          ⟨pe, c, hpecd, ⟨a, b, hpabe, simpleIdx A a, simpleIdx A b⟩, simpleIdx A c⟩) =
      A.fInv a b c d f.1 pe := by
    trans (deltaVector q₀).mat d (simpleIdx A d) q₀ *
        (anyonAssociatorHom (simpleObj A a) (simpleObj A b) (simpleObj A c)).mat d q₀
          ⟨pe, c, hpecd, ⟨a, b, hpabe, simpleIdx A a, simpleIdx A b⟩, simpleIdx A c⟩
    · refine Finset.sum_eq_single q₀ ?_ (fun h ↦ absurd (Finset.mem_univ _) h)
      intro q _ hq
      simp [hq]
    · simp only [q₀, deltaVector_mat_self, ↓reduceIte, one_mul, rightChannelTensorIdxEquiv,
        Equiv.coe_fn_symm_mk, anyonAssociatorHom_mat_apply, ↓reduceDIte, ↓reduceIte, and_self]
  have hrhs : (∑ e : LeftChannel A.toMultiplicityFreeFusionRing a b c d,
      A.fInv a b c d f.1 e.1 *
        (deltaVector ((leftChannelTensorIdxEquiv A a b c d).symm e)).mat d (simpleIdx A d)
          ⟨pe, c, hpecd, ⟨a, b, hpabe, simpleIdx A a, simpleIdx A b⟩, simpleIdx A c⟩) =
      A.fInv a b c d f.1 pe := by
    trans A.fInv a b c d f.1 e₀.1 *
        (deltaVector ((leftChannelTensorIdxEquiv A a b c d).symm e₀)).mat d (simpleIdx A d)
          ⟨pe, c, hpecd, ⟨a, b, hpabe, simpleIdx A a, simpleIdx A b⟩, simpleIdx A c⟩
    · refine Finset.sum_eq_single e₀ ?_ (fun h ↦ absurd (Finset.mem_univ _) h)
      intro e _ he
      have hm : ¬ e.1 = pe := fun h ↦ he (Subtype.ext h)
      have hne : (⟨pe, c, hpecd, ⟨a, b, hpabe, simpleIdx A a, simpleIdx A b⟩, simpleIdx A c⟩ :
          ((simpleObj A a ⊗ simpleObj A b) ⊗ simpleObj A c).Idx d) ≠
          (leftChannelTensorIdxEquiv A a b c d).symm e := by
        intro heq; apply hm
        simpa [leftChannelTensorIdxEquiv] using
          congrArg (fun x ↦ (leftChannelTensorIdxEquiv A a b c d x).1) heq.symm
      simp [hne]
    · rw [deltaVector_mat_self]
      have hsub : (⟨pe, c, hpecd, ⟨a, b, hpabe, simpleIdx A a, simpleIdx A b⟩, simpleIdx A c⟩ :
          ((simpleObj A a ⊗ simpleObj A b) ⊗ simpleObj A c).Idx d) =
          (leftChannelTensorIdxEquiv A a b c d).symm e₀ := rfl
      simp [e₀, hsub]
  change (∑ q : TensorIdx A (simpleObj A a) (simpleObj A b ⊗ simpleObj A c) d,
      (deltaVector q₀).mat d (simpleIdx A d) q *
        (anyonAssociatorHom (simpleObj A a) (simpleObj A b) (simpleObj A c)).mat d q
          ⟨pe, c, hpecd, ⟨a, b, hpabe, simpleIdx A a, simpleIdx A b⟩, simpleIdx A c⟩) =
    ∑ e : LeftChannel A.toMultiplicityFreeFusionRing a b c d,
      A.fInv a b c d f.1 e.1 *
        (deltaVector ((leftChannelTensorIdxEquiv A a b c d).symm e)).mat d (simpleIdx A d)
          ⟨pe, c, hpecd, ⟨a, b, hpabe, simpleIdx A a, simpleIdx A b⟩, simpleIdx A c⟩
  rw [hlhs, hrhs]

/-- Braid-group representation `B_m →* (Aut (a^⊗m))ᵐᵒᵖ` induced by `AnyonCat A`
(`\eqref{braid repn}` via `CategoryTheory.MonoidalCategory.braidedTensorPowDiagramRep`). -/
def anyonBraidRep (A : AnyonSystem I) (a : I) (m : ℕ) :
    TauCeti.BraidGroup m →* (Aut (TauCeti.tensorPow (simpleObj A a) m))ᵐᵒᵖ :=
  CategoryTheory.MonoidalCategory.braidedTensorPowDiagramRep (simpleObj A a) m

@[simp]
theorem anyonBraidRep_sigma_hom (A : AnyonSystem I) (a : I) {m : ℕ} (j : Fin (m - 1)) :
    (((anyonBraidRep A a m (TauCeti.BraidGroup.sigma j)).unop).asIso).hom =
      (CategoryTheory.MonoidalCategory.tensorPowCrossingIso
        (β_ (simpleObj A a) (simpleObj A a)) j).hom := by
  simp [anyonBraidRep, CategoryTheory.MonoidalCategory.braidedTensorPowDiagramRep_sigma]

/-- Recursive generator presentation `\eqref{braid repn}`: shifting `σ_j` into `B_{m+1}`
tensors `𝟙_a` on the left (`a ◁ -`), while `σ_0` braids the first two factors. -/
theorem anyonBraidRep_shiftHom_hom (A : AnyonSystem I) (a : I) (m : ℕ) (b : TauCeti.BraidGroup m) :
    (((anyonBraidRep A a (m + 1) (TauCeti.BraidGroup.shiftHom m b)).unop).asIso).hom =
      simpleObj A a ◁ (((anyonBraidRep A a m b).unop).asIso).hom := by
  simp only [anyonBraidRep, CategoryTheory.MonoidalCategory.braidedTensorPowDiagramRep_def]
  exact CategoryTheory.MonoidalCategory.yangBaxterDiagramRep_shiftHom_hom
    (β_ (simpleObj A a) (simpleObj A a))
    (CategoryTheory.MonoidalCategory.isYangBaxterIso_braiding (simpleObj A a)) m b

/-- Linear braid representation `ρ^a_m : B_m →* End_ℂ Hom(a^⊗m, b)` on fusion spaces
(`\eqref{braid repn}` acting by precomposition on `Hom(a^⊗m, b)`). -/
def braidHomRep (A : AnyonSystem I) (a b : I) (m : ℕ) :
    TauCeti.BraidGroup m →*
      Module.End ℂ (TauCeti.tensorPow (simpleObj A a) m ⟶ simpleObj A b) where
  toFun g :=
    { toFun v := (((anyonBraidRep A a m g).unop).asIso).hom ≫ v
      map_add' _ _ := Preadditive.comp_add _ _ _ _ _ _
      map_smul' _ _ := Linear.comp_smul _ _ _ _ _ _ }
  map_one' := LinearMap.ext fun v ↦ by
    change (((anyonBraidRep A a m 1).unop).asIso).hom ≫ v = v
    rw [map_one]; simp
  map_mul' g₁ g₂ := LinearMap.ext fun v ↦ by
    change (((anyonBraidRep A a m (g₁ * g₂)).unop).asIso).hom ≫ v =
      (((anyonBraidRep A a m g₁).unop).asIso).hom ≫
        (((anyonBraidRep A a m g₂).unop).asIso).hom ≫ v
    rw [anyonBraidRep, CategoryTheory.MonoidalCategory.braidedTensorPowDiagramRep_def,
      CategoryTheory.MonoidalCategory.yangBaxterDiagramRep_mul_hom, Category.assoc]

@[simp]
theorem braidHomRep_apply (A : AnyonSystem I) (a b : I) (m : ℕ)
    (g : TauCeti.BraidGroup m) (v : TauCeti.tensorPow (simpleObj A a) m ⟶ simpleObj A b) :
    braidHomRep A a b m g v = (((anyonBraidRep A a m g).unop).asIso).hom ≫ v := (rfl)

theorem braidHomRep_sigma_apply (A : AnyonSystem I) (a b : I) {m : ℕ}
    (j : Fin (m - 1)) (v : TauCeti.tensorPow (simpleObj A a) m ⟶ simpleObj A b) :
    braidHomRep A a b m (TauCeti.BraidGroup.sigma j) v =
      (CategoryTheory.MonoidalCategory.tensorPowCrossingIso
        (β_ (simpleObj A a) (simpleObj A a)) j).hom ≫ v := by
  simp

/-- Equivariant semisimple decomposition `\End(X) ≃ₗ[ℂ] Π b : I, (X.Idx b → Hom(X, b))`
(`\eqref{end a^m hom decomp}`). -/
def endDecompEquiv {A : AnyonSystem I} (X : AnyonCat A) :
    (X ⟶ X) ≃ₗ[ℂ] ∀ b : I, X.Idx b → (X ⟶ simpleObj A b) where
  toFun f b i := f ≫ deltaVector i
  invFun g := ⟨fun b ↦ Matrix.of fun i j ↦ (g b i).mat b (simpleIdx A b) j⟩
  left_inv f := by
    ext b i j
    simp only [comp_mat, Matrix.of_apply, Matrix.mul_apply, deltaVector_mat_self]
    simp
  right_inv g := by
    funext b i
    ext c r j
    rcases r with ⟨⟨rfl⟩⟩
    rw [Subsingleton.elim (α := (simpleObj A c).Idx c) ⟨⟨rfl⟩⟩ (simpleIdx A c)]
    simp only [comp_mat, Matrix.mul_apply, deltaVector_mat_self, Matrix.of_apply]
    simp
  map_add' _ _ := by funext b i; simp [Preadditive.add_comp]
  map_smul' _ _ := by funext b i; simp [Linear.smul_comp]

@[simp]
theorem endDecompEquiv_apply {A : AnyonSystem I} (X : AnyonCat A) (f : X ⟶ X) (b : I)
    (i : X.Idx b) : endDecompEquiv X f b i = f ≫ deltaVector i := (rfl)

/-- Equivariance of `\eqref{end a^m hom decomp}` under precomposition `φ ≫ -`, reducing the
braid action on `End(a^⊗m)` to the representations on `Hom(a^⊗m, b)`. -/
theorem endDecompEquiv_comp {A : AnyonSystem I} {X : AnyonCat A} (φ f : X ⟶ X)
    (b : I) (i : X.Idx b) :
    endDecompEquiv X (φ ≫ f) b i = φ ≫ endDecompEquiv X f b i := by
  simp [Category.assoc]

/-- Semisimple dimension formula `dim End(X) = ∑ b, (dim Hom(X, b))²` for any object `X` in
`AnyonCat A` (`\eqref{end a^m hom decomp}`). -/
theorem finrank_end_eq_sum_sq {A : AnyonSystem I} (X : AnyonCat A) :
    Module.finrank ℂ (X ⟶ X) =
      ∑ b : I, Module.finrank ℂ (X ⟶ simpleObj A b) ^ 2 := by
  have : ∀ b : I, Module.Finite ℂ (X ⟶ simpleObj A b) :=
    fun b ↦ (pairedPowHomEquiv A X b).symm.finiteDimensional
  have : ∀ b : I, Module.Finite ℂ (X.Idx b → (X ⟶ simpleObj A b)) := fun b ↦ Module.Finite.pi
  rw [(endDecompEquiv X).finrank_eq, Module.finrank_pi_fintype]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul, sq]
  have hcard : Fintype.card (X.Idx b) = Module.finrank ℂ (X ⟶ simpleObj A b) := by
    rw [(pairedPowHomEquiv A X b).finrank_eq, Module.finrank_fintype_fun_eq_card]
  rw [hcard]

/-- Semisimple dimension formula `dim End(a^⊗m) = ∑ b, (dim Hom(a^⊗m, b))²`
(`\eqref{end a^m hom decomp}`). -/
theorem finrank_end_tensorPow (A : AnyonSystem I) (a : I) (m : ℕ) :
    Module.finrank ℂ (TauCeti.tensorPow (simpleObj A a) m ⟶
        TauCeti.tensorPow (simpleObj A a) m) =
      ∑ b : I, Module.finrank ℂ (TauCeti.tensorPow (simpleObj A a) m ⟶ simpleObj A b) ^ 2 :=
  finrank_end_eq_sum_sq (TauCeti.tensorPow (simpleObj A a) m)

end FusionDecompAndBraidRep

end

end Papers.arxiv_2212_00831

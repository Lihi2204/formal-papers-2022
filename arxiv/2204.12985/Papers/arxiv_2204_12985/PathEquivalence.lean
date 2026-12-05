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

public import Mathlib.CategoryTheory.Monoidal.Functor
public import Papers.arxiv_2204_12985.PathNormalForm

import Mathlib.Tactic.CategoryTheory.Coherence
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Normal Form and Completeness of the `Path` Calculus (Section 2.2, Proposition 2.4)

This module constructs the bipartite normal form for morphisms in `Path` and proves Proposition 2.4
(Completeness, `main.tex`, lines 328–356): the classical
interpretation $\mathcal{C} : \mathbf{Path} \to \mathbf{Mat}_\oplus$ is a monoidal equivalence
$\mathbf{Path} \simeq \mathbf{Mat}_\oplus$.

## Main definitions

* `Papers.arxiv_2204_12985.rowDiag`: single-mode-to-$k$-mode normal-form diagram in `Path`.
* `Papers.arxiv_2204_12985.matrixDiag`: $m$-to-$k$ bipartite normal-form diagram in `Path`
  representing an arbitrary complex $m \times k$ matrix.
* `Papers.arxiv_2204_12985.matPlusToPath`: the quasi-inverse functor
  $\mathbf{Mat}_\oplus \to \mathbf{Path}$ sending $M$ to `matrixDiag m k M`.
* `Papers.arxiv_2204_12985.pathEquivMatPlus`: Proposition 2.4 (Completeness), the equivalence
  `Path ≌ MatPlus` whose forward functor is `pathInterp`.

## Main results

* `Papers.arxiv_2204_12985.matrixDiag_comp`: composition of bipartite normal forms corresponds to
  matrix multiplication.
* `Papers.arxiv_2204_12985.path_normal_form`: every morphism in `Path` equals its bipartite
  matrix normal form conjugated by `pathObjIso`.
* `Papers.arxiv_2204_12985.pathInterp_full` and `Papers.arxiv_2204_12985.pathInterp_faithful`:
  completeness and soundness of `pathInterp : Path ⥤ MatPlus`.
* `Papers.arxiv_2204_12985.path_normal_form_parallel_example`: concrete normal-form rewrite
  from `main.tex:338-341` contracting parallel paths to weight $2$.
-/

public section

open CategoryTheory MonoidalCategory BraidedCategory
open scoped Matrix

namespace Papers.arxiv_2204_12985

/-! ### Classical Interpretation of `rowDiag` and `matrixDiag` -/

private lemma monoidal_eqToHom_tensor {C : Type*} [Category C] [MonoidalCategory C]
    {A A' B B' : C} (hA : A = A') (hB : B = B') :
    eqToHom (by rw [hA, hB] : A ⊗ B = A' ⊗ B') = eqToHom hA ⊗ₘ eqToHom hB := by subst hA hB; simp

private lemma monoidal_eqToHom_assoc_hom {C : Type*} [Category C] [MonoidalCategory C]
    {A A' B B' D D' : C} (hA : A = A') (hB : B = B') (hD : D = D') :
    eqToHom (by rw [hA, hB, hD]) ≫ (α_ A' B' D').hom ≫ eqToHom (by rw [hA, hB, hD]) =
      (α_ A B D).hom := by subst hA hB hD; simp

private lemma monoidal_eqToHom_assoc_inv {C : Type*} [Category C] [MonoidalCategory C]
    {A A' B B' D D' : C} (hA : A = A') (hB : B = B') (hD : D = D') :
    eqToHom (by rw [hA, hB, hD]) ≫ (α_ A' B' D').inv ≫ eqToHom (by rw [hA, hB, hD]) =
      (α_ A B D).inv := by subst hA hB hD; simp

private lemma monoidal_eqToHom_leftUnitor_hom {C : Type*} [Category C] [MonoidalCategory C]
    {A A' : C} (hA : A = A') :
    eqToHom (by rw [hA] : 𝟙_ C ⊗ A = 𝟙_ C ⊗ A') ≫ (λ_ A').hom ≫ eqToHom hA.symm =
      (λ_ A).hom := by subst hA; simp

private lemma monoidal_eqToHom_leftUnitor_inv {C : Type*} [Category C] [MonoidalCategory C]
    {A A' : C} (hA : A = A') :
    eqToHom hA ≫ (λ_ A').inv ≫ eqToHom (by rw [hA] : 𝟙_ C ⊗ A' = 𝟙_ C ⊗ A) =
      (λ_ A).inv := by subst hA; simp

private lemma monoidal_eqToHom_rightUnitor_hom {C : Type*} [Category C] [MonoidalCategory C]
    {A A' : C} (hA : A = A') :
    eqToHom (by rw [hA] : A ⊗ 𝟙_ C = A' ⊗ 𝟙_ C) ≫ (ρ_ A').hom ≫ eqToHom hA.symm =
      (ρ_ A).hom := by subst hA; simp

private lemma monoidal_eqToHom_rightUnitor_inv {C : Type*} [Category C] [MonoidalCategory C]
    {A A' : C} (hA : A = A') :
    eqToHom hA ≫ (ρ_ A').inv ≫ eqToHom (by rw [hA] : A' ⊗ 𝟙_ C = A ⊗ 𝟙_ C) =
      (ρ_ A).inv := by subst hA; simp

private lemma monoidal_eqToHom_whiskerLeft {C : Type*} [Category C] [MonoidalCategory C]
    {A A' B B' D D' : C} (hA : A = A') (hB : B = B') (hD : D = D') (g : B' ⟶ D') :
    eqToHom (by rw [hA, hB] : A ⊗ B = A' ⊗ B') ≫ (A' ◁ g) ≫
        eqToHom (by rw [hA, hD] : A' ⊗ D' = A ⊗ D) =
      A ◁ (eqToHom hB ≫ g ≫ eqToHom hD.symm) := by subst hA hB hD; simp

private lemma monoidal_eqToHom_whiskerRight {C : Type*} [Category C] [MonoidalCategory C]
    {A A' B B' D D' : C} (hA : A = A') (hB : B = B') (hD : D = D') (g : A' ⟶ B') :
    eqToHom (by rw [hA, hD] : A ⊗ D = A' ⊗ D') ≫ (g ▷ D') ≫
        eqToHom (by rw [hB, hD] : B' ⊗ D' = B ⊗ D) =
      (eqToHom hA ≫ g ≫ eqToHom hB.symm) ▷ D := by subst hA hB hD; simp

private lemma blockDiag_reindexMatrix {m₁ k₁ m₂ k₂ : ℕ}
    (e₁ : Fin m₁ ≃ Fin k₁) (e₂ : Fin m₂ ≃ Fin k₂) :
    blockDiag (reindexMatrix e₁) (reindexMatrix e₂) =
      reindexMatrix (finSumFinEquiv.symm.trans ((Equiv.sumCongr e₁ e₂).trans finSumFinEquiv)) := by
  ext i j
  refine Fin.addCases (fun i' ↦ ?_) (fun i' ↦ ?_) i <;>
    refine Fin.addCases (fun j' ↦ ?_) (fun j' ↦ ?_) j
  · simp only [blockDiag_castAdd_castAdd, reindexMatrix_apply, Equiv.trans_apply,
      finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Sum.map_inl,
      finSumFinEquiv_apply_left]
    by_cases h : e₁ i' = j'
    · simp [h]
    · have h' : Fin.castAdd k₂ (e₁ i') ≠ Fin.castAdd k₂ j' := fun heq ↦
        h (Fin.ext (by simpa using congrArg Fin.val heq))
      simp [h, h']
  · simp only [blockDiag_castAdd_natAdd, reindexMatrix_apply, Equiv.trans_apply,
      finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Sum.map_inl,
      finSumFinEquiv_apply_left]
    have h' : Fin.castAdd k₂ (e₁ i') ≠ Fin.natAdd k₁ j' := fun heq ↦ by
      have := congrArg Fin.val heq; simp at this; omega
    simp [h']
  · simp only [blockDiag_natAdd_castAdd, reindexMatrix_apply, Equiv.trans_apply,
      finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inr,
      finSumFinEquiv_apply_right]
    have h' : Fin.natAdd k₁ (e₂ i') ≠ Fin.castAdd k₂ j' := fun heq ↦ by
      have := congrArg Fin.val heq; simp at this; omega
    simp [h']
  · simp only [blockDiag_natAdd_natAdd, reindexMatrix_apply, Equiv.trans_apply,
      finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inr,
      finSumFinEquiv_apply_right]
    by_cases h : e₂ i' = j'
    · simp [h]
    · have h' : Fin.natAdd k₁ (e₂ i') ≠ Fin.natAdd k₁ j' := fun heq ↦
        h (Fin.ext (by have := congrArg Fin.val heq; simp at this; omega))
      simp [h, h']

private lemma blockDiag_apply_lt_lt {m₁ k₁ m₂ k₂ : ℕ} (A : Matrix (Fin m₁) (Fin k₁) ℂ)
    (B : Matrix (Fin m₂) (Fin k₂) ℂ) (i : Fin (m₁ + m₂)) (j : Fin (k₁ + k₂))
    (hi : i.val < m₁) (hj : j.val < k₁) :
    blockDiag A B i j = A ⟨i.val, hi⟩ ⟨j.val, hj⟩ := by
  convert blockDiag_castAdd_castAdd A B ⟨i.val, hi⟩ ⟨j.val, hj⟩ <;> ext <;> rfl

private lemma blockDiag_apply_lt_ge {m₁ k₁ m₂ k₂ : ℕ} (A : Matrix (Fin m₁) (Fin k₁) ℂ)
    (B : Matrix (Fin m₂) (Fin k₂) ℂ) (i : Fin (m₁ + m₂)) (j : Fin (k₁ + k₂))
    (hi : i.val < m₁) (hj : ¬ j.val < k₁) :
    blockDiag A B i j = 0 := by
  convert blockDiag_castAdd_natAdd A B ⟨i.val, hi⟩ ⟨j.val - k₁, by omega⟩
  · ext; rfl
  · ext; simp; omega

private lemma blockDiag_apply_ge_lt {m₁ k₁ m₂ k₂ : ℕ} (A : Matrix (Fin m₁) (Fin k₁) ℂ)
    (B : Matrix (Fin m₂) (Fin k₂) ℂ) (i : Fin (m₁ + m₂)) (j : Fin (k₁ + k₂))
    (hi : ¬ i.val < m₁) (hj : j.val < k₁) :
    blockDiag A B i j = 0 := by
  convert blockDiag_natAdd_castAdd A B ⟨i.val - m₁, by omega⟩ ⟨j.val, hj⟩
  · ext; simp; omega
  · ext; rfl

private lemma blockDiag_apply_ge_ge {m₁ k₁ m₂ k₂ : ℕ} (A : Matrix (Fin m₁) (Fin k₁) ℂ)
    (B : Matrix (Fin m₂) (Fin k₂) ℂ) (i : Fin (m₁ + m₂)) (j : Fin (k₁ + k₂))
    (hi : ¬ i.val < m₁) (hj : ¬ j.val < k₁) :
    blockDiag A B i j = B ⟨i.val - m₁, by omega⟩ ⟨j.val - k₁, by omega⟩ := by
  convert blockDiag_natAdd_natAdd A B ⟨i.val - m₁, by omega⟩ ⟨j.val - k₁, by omega⟩
  · ext; simp; omega
  · ext; simp; omega

private lemma pathInterp_rowDiag (k : ℕ) (v : Fin k → ℂ) :
    pathInterp.map (rowDiag k v) ≫ eqToHom (pathInterp_obj_pathObj k) =
      (⟨Matrix.of (fun (_ : Fin 1) (j : Fin k) ↦ v j)⟩ : MatPlus.mk 1 ⟶ MatPlus.mk k) := by
  induction k with
  | zero =>
    apply MatPlus.hom_ext
    ext i j; exact Fin.elim0 j
  | succ k ih =>
    have hk := pathInterp_obj_pathObj k
    let d : MatPlus.mk 1 ⟶ pathInterp.obj (pathObj k) :=
      pathInterp.map (rowDiag k (fun j ↦ v j.castSucc))
    let f : MatPlus.mk 1 ⟶ pathInterp.obj (pathObj k) ⊗ MatPlus.mk 1 :=
      pathInterp.map (rowDiag (k + 1) v)
    let e : pathInterp.obj (pathObj k) ⊗ MatPlus.mk 1 ⟶ MatPlus.mk k ⊗ MatPlus.mk 1 :=
      eqToHom (pathInterp_obj_pathObj (k + 1))
    have hδ : (pathInterp.map pathDelta : MatPlus.mk 1 ⟶ MatPlus.mk 1 ⊗ MatPlus.mk 1) =
        ⟨deltaMatrix⟩ := MatPlus.hom_ext pathInterp_delta
    have hs : (pathInterp.map (pathScalar (v (Fin.last k))) : MatPlus.mk 1 ⟶ MatPlus.mk 1) =
        ⟨scalarMatrix (v (Fin.last k))⟩ := MatPlus.hom_ext (pathInterp_scalar _)
    have hcomp : f = (⟨deltaMatrix⟩ : MatPlus.mk 1 ⟶ MatPlus.mk 1 ⊗ MatPlus.mk 1) ≫
        (d ⊗ₘ (⟨scalarMatrix (v (Fin.last k))⟩ : MatPlus.mk 1 ⟶ MatPlus.mk 1)) :=
      (CategoryTheory.Functor.map_comp pathInterp _ _).trans
        ((congrArg (_ ≫ ·) (pathInterp_map_tensorHom _ _)).trans
          (congrArg₂ (· ≫ ·) hδ (congrArg (d ⊗ₘ ·) hs)))
    have heq : e = (eqToHom hk ⊗ₘ 𝟙 (MatPlus.mk 1)) :=
      (monoidal_eqToHom_tensor hk (rfl : MatPlus.mk 1 = MatPlus.mk 1)).trans (by simp)
    have ih' : d ≫ eqToHom hk =
        (⟨Matrix.of (fun (_ : Fin 1) (j : Fin k) ↦ v j.castSucc)⟩ :
          MatPlus.mk 1 ⟶ MatPlus.mk k) := ih (fun j ↦ v j.castSucc)
    have hstep : f ≫ e =
        (⟨deltaMatrix⟩ : MatPlus.mk 1 ⟶ MatPlus.mk 1 ⊗ MatPlus.mk 1) ≫
          ((⟨Matrix.of (fun (_ : Fin 1) (j : Fin k) ↦ v j.castSucc)⟩ :
              MatPlus.mk 1 ⟶ MatPlus.mk k) ⊗ₘ
            (⟨scalarMatrix (v (Fin.last k))⟩ : MatPlus.mk 1 ⟶ MatPlus.mk 1)) := by
      rw [hcomp, heq, Category.assoc, tensorHom_comp_tensorHom, ih', Category.comp_id]
    have hstep' : pathInterp.map (rowDiag (k + 1) v) ≫ eqToHom (pathInterp_obj_pathObj (k + 1)) =
        (⟨deltaMatrix⟩ : MatPlus.mk 1 ⟶ MatPlus.mk 1 ⊗ MatPlus.mk 1) ≫
          ((⟨Matrix.of (fun (_ : Fin 1) (j : Fin k) ↦ v j.castSucc)⟩ :
              MatPlus.mk 1 ⟶ MatPlus.mk k) ⊗ₘ
            (⟨scalarMatrix (v (Fin.last k))⟩ : MatPlus.mk 1 ⟶ MatPlus.mk 1)) := hstep
    rw [hstep']
    apply MatPlus.hom_ext
    ext i j
    fin_cases i
    change ((deltaMatrix * blockDiag (Matrix.of fun (_ : Fin 1) (j : Fin k) ↦ v j.castSucc)
        (scalarMatrix (v (Fin.last k)))) : Matrix (Fin 1) (Fin (k + 1)) ℂ) 0 j = v j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, deltaMatrix_apply, one_mul]
    refine Fin.lastCases ?_ ?_ j
    · have h0 : (Fin.last k : Fin (k + 1)) = Fin.natAdd k (0 : Fin 1) := by ext; simp [Fin.last]
      rw [h0]
      change blockDiag _ _ (Fin.castAdd 1 0) (Fin.natAdd k 0) +
          blockDiag _ _ (Fin.natAdd 1 0) (Fin.natAdd k 0) = v (Fin.natAdd k 0)
      rw [blockDiag_castAdd_natAdd, blockDiag_natAdd_natAdd, zero_add, scalarMatrix_apply]
    · intro j'
      have h0 : j'.castSucc = Fin.castAdd 1 j' := rfl
      rw [h0]
      change blockDiag _ _ (Fin.castAdd 1 0) (Fin.castAdd 1 j') +
          blockDiag _ _ (Fin.natAdd 1 0) (Fin.castAdd 1 j') = v (Fin.castAdd 1 j')
      rw [blockDiag_castAdd_castAdd, blockDiag_natAdd_castAdd, add_zero, Matrix.of_apply, h0]

private lemma pathInterp_pathMuN (k : ℕ) :
    (eqToHom (pathInterp_obj_pathObj k).symm ⊗ₘ eqToHom (pathInterp_obj_pathObj k).symm) ≫
        pathInterp.map (pathMuN k) ≫ eqToHom (pathInterp_obj_pathObj k) =
      (⟨Matrix.of (fun (i : Fin (k + k)) (j : Fin k) ↦
        if i.val = j.val ∨ i.val = k + j.val then 1 else 0)⟩ :
        MatPlus.mk k ⊗ MatPlus.mk k ⟶ MatPlus.mk k) := by
  induction k with
  | zero =>
    apply MatPlus.hom_ext; ext i j; exact Fin.elim0 j
  | succ k ih =>
    have hk := pathInterp_obj_pathObj k
    let μk : pathInterp.obj (pathObj k) ⊗ pathInterp.obj (pathObj k) ⟶
        pathInterp.obj (pathObj k) := pathInterp.map (pathMuN k)
    let f : (pathInterp.obj (pathObj k) ⊗ MatPlus.mk 1) ⊗
        (pathInterp.obj (pathObj k) ⊗ MatPlus.mk 1) ⟶
        pathInterp.obj (pathObj k) ⊗ MatPlus.mk 1 := pathInterp.map (pathMuN (k + 1))
    let eL : MatPlus.mk k ⊗ MatPlus.mk 1 ⟶ pathInterp.obj (pathObj k) ⊗ MatPlus.mk 1 :=
      eqToHom (pathInterp_obj_pathObj (k + 1)).symm
    let eR : pathInterp.obj (pathObj k) ⊗ MatPlus.mk 1 ⟶ MatPlus.mk k ⊗ MatPlus.mk 1 :=
      eqToHom (pathInterp_obj_pathObj (k + 1))
    have hmap : (eqToHom (pathInterp_obj_pathObj (k + 1)).symm ⊗ₘ
          eqToHom (pathInterp_obj_pathObj (k + 1)).symm) ≫
        pathInterp.map (pathMuN (k + 1)) ≫ eqToHom (pathInterp_obj_pathObj (k + 1)) =
        tensorμ (MatPlus.mk k) (MatPlus.mk 1) (MatPlus.mk k) (MatPlus.mk 1) ≫
          ((⟨Matrix.of (fun (i : Fin (k + k)) (j : Fin k) ↦
              if i.val = j.val ∨ i.val = k + j.val then 1 else 0)⟩ :
              MatPlus.mk k ⊗ MatPlus.mk k ⟶ MatPlus.mk k) ⊗ₘ
            (⟨muMatrix⟩ : MatPlus.mk 1 ⊗ MatPlus.mk 1 ⟶ MatPlus.mk 1)) := by
      have hμ : (pathInterp.map (tensorμ (pathObj k) pathMode (pathObj k) pathMode) :
            (pathInterp.obj (pathObj k) ⊗ MatPlus.mk 1) ⊗
              (pathInterp.obj (pathObj k) ⊗ MatPlus.mk 1) ⟶
            (pathInterp.obj (pathObj k) ⊗ pathInterp.obj (pathObj k)) ⊗
              (MatPlus.mk 1 ⊗ MatPlus.mk 1)) =
          tensorμ (pathInterp.obj (pathObj k)) (MatPlus.mk 1)
            (pathInterp.obj (pathObj k)) (MatPlus.mk 1) := by
        simp only [tensorμ, CategoryTheory.Functor.map_comp, pathInterp_map_associator_hom,
          pathInterp_map_associator_inv, pathInterp_map_whiskerLeft, pathInterp_map_whiskerRight,
          pathInterp_map_braiding]
        rfl
      have hmu1 : (pathInterp.map pathMu : MatPlus.mk 1 ⊗ MatPlus.mk 1 ⟶ MatPlus.mk 1) =
          ⟨muMatrix⟩ := MatPlus.hom_ext pathInterp_mu
      have hcomp : f =
          tensorμ (pathInterp.obj (pathObj k)) (MatPlus.mk 1)
              (pathInterp.obj (pathObj k)) (MatPlus.mk 1) ≫
            (μk ⊗ₘ (⟨muMatrix⟩ : MatPlus.mk 1 ⊗ MatPlus.mk 1 ⟶ MatPlus.mk 1)) :=
        (CategoryTheory.Functor.map_comp pathInterp _ _).trans
          ((congrArg (_ ≫ ·) (pathInterp_map_tensorHom _ _)).trans
            (congrArg₂ (· ≫ ·) hμ (congrArg (μk ⊗ₘ ·) hmu1)))
      have hleft : eL = (eqToHom hk.symm ⊗ₘ 𝟙 (MatPlus.mk 1)) :=
        (monoidal_eqToHom_tensor hk.symm (rfl : MatPlus.mk 1 = MatPlus.mk 1)).trans (by simp)
      have hright : eR = (eqToHom hk ⊗ₘ 𝟙 (MatPlus.mk 1)) :=
        (monoidal_eqToHom_tensor hk (rfl : MatPlus.mk 1 = MatPlus.mk 1)).trans (by simp)
      have hcalc : (eL ⊗ₘ eL) ≫ f ≫ eR =
          tensorμ (MatPlus.mk k) (MatPlus.mk 1) (MatPlus.mk k) (MatPlus.mk 1) ≫
            ((⟨Matrix.of (fun (i : Fin (k + k)) (j : Fin k) ↦
                if i.val = j.val ∨ i.val = k + j.val then 1 else 0)⟩ :
                MatPlus.mk k ⊗ MatPlus.mk k ⟶ MatPlus.mk k) ⊗ₘ
              (⟨muMatrix⟩ : MatPlus.mk 1 ⊗ MatPlus.mk 1 ⟶ MatPlus.mk 1)) := by
        rw [hcomp, hleft, hright, ← Category.assoc, tensorμ_natural_assoc, Category.assoc,
          tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, id_tensorHom_id, Category.id_comp,
          Category.comp_id]
        have ih' : (eqToHom hk.symm ⊗ₘ eqToHom hk.symm) ≫ μk ≫ eqToHom hk =
            (⟨Matrix.of (fun (i : Fin (k + k)) (j : Fin k) ↦
              if i.val = j.val ∨ i.val = k + j.val then 1 else 0)⟩ :
              MatPlus.mk k ⊗ MatPlus.mk k ⟶ MatPlus.mk k) := ih
        rw [Category.assoc (eqToHom hk.symm ⊗ₘ eqToHom hk.symm), ih']
      exact hcalc
    rw [hmap]
    apply MatPlus.hom_ext
    let eMid : Fin (1 + (k + 1)) ≃ Fin ((k + 1) + 1) :=
      (finAddAssocEquiv 1 k 1).symm.trans
        ((finSumFinEquiv.symm.trans
          ((Equiv.sumCongr (finAddCommBlockEquiv 1 k) (Equiv.refl (Fin 1))).trans finSumFinEquiv)))
    let eAll : Fin ((k + 1) + (k + 1)) ≃ Fin ((k + k) + (1 + 1)) :=
      (finAddAssocEquiv k 1 (k + 1)).trans
        ((finSumFinEquiv.symm.trans
          ((Equiv.sumCongr (Equiv.refl (Fin k))
            (eMid.trans (finAddAssocEquiv k 1 1))).trans finSumFinEquiv)).trans
          (finAddAssocEquiv k k (1 + 1)).symm)
    have htm : (tensorμ (MatPlus.mk k) (MatPlus.mk 1) (MatPlus.mk k) (MatPlus.mk 1)).toMatrix =
        reindexMatrix eAll := by
      change (reindexMatrix (finAddAssocEquiv k 1 (k + 1)) *
        (blockDiag (1 : Matrix (Fin k) (Fin k) ℂ) (reindexMatrix (finAddAssocEquiv 1 k 1).symm) *
        (blockDiag (1 : Matrix (Fin k) (Fin k) ℂ)
          (blockDiag (reindexMatrix (finAddCommBlockEquiv 1 k)) (1 : Matrix (Fin 1) (Fin 1) ℂ)) *
        (blockDiag (1 : Matrix (Fin k) (Fin k) ℂ) (reindexMatrix (finAddAssocEquiv k 1 1)) *
          reindexMatrix (finAddAssocEquiv k k (1 + 1)).symm)))) = _
      rw [← reindexMatrix_refl 1, blockDiag_reindexMatrix, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (reindexMatrix _),
        Matrix.mul_assoc (reindexMatrix _), blockDiag_mul, Matrix.one_mul, reindexMatrix_comp,
        blockDiag_mul, Matrix.one_mul, reindexMatrix_comp,
        ← reindexMatrix_refl k, blockDiag_reindexMatrix, reindexMatrix_comp, reindexMatrix_comp]
      exact congrArg reindexMatrix (Equiv.trans_assoc _ _ _)
    change (tensorμ (MatPlus.mk k) (MatPlus.mk 1) (MatPlus.mk k) (MatPlus.mk 1)).toMatrix *
        blockDiag (Matrix.of fun (i : Fin (k + k)) (j : Fin k) ↦
          if i.val = j.val ∨ i.val = k + j.val then 1 else 0) muMatrix = _
    rw [htm, reindexMatrix_mul_left]
    ext i j
    simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply]
    have heVal : ∀ x : Fin ((k + 1) + (k + 1)),
        (x.val < k → (eAll x).val = x.val) ∧
        (x.val = k → (eAll x).val = k + k) ∧
        (k + 1 ≤ x.val → x.val < k + 1 + k → (eAll x).val = x.val - 1) ∧
        (x.val = k + 1 + k → (eAll x).val = k + k + 1) := by
      intro x
      have hx1 : (finAddAssocEquiv k 1 (k + 1) x).val = x.val := finAddAssocEquiv_val k 1 (k + 1) x
      have hsymm : ∀ y : Fin (k + (k + (1 + 1))),
          ((finAddAssocEquiv k k (1 + 1)).symm y).val = y.val := fun y ↦ by
        have h := finAddAssocEquiv_val k k (1 + 1) ((finAddAssocEquiv k k (1 + 1)).symm y)
        simpa using h.symm
      have heAll_val : (eAll x).val =
          (finSumFinEquiv (Equiv.sumCongr (Equiv.refl (Fin k))
            (eMid.trans (finAddAssocEquiv k 1 1))
            (finSumFinEquiv.symm (finAddAssocEquiv k 1 (k + 1) x)))).val := hsymm _
      refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_, fun h3 h4 ↦ ?_, fun h5 ↦ ?_⟩
      · have hx : finAddAssocEquiv k 1 (k + 1) x = Fin.castAdd (1 + (k + 1)) ⟨x.val, h1⟩ := by
          ext; exact hx1
        rw [heAll_val, hx]
        simp only [finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Sum.map_inl,
          Equiv.refl_apply, finSumFinEquiv_apply_left, Fin.val_castAdd]
      · have hx : finAddAssocEquiv k 1 (k + 1) x = Fin.natAdd k (0 : Fin (1 + (k + 1))) := by
          ext; simp [hx1, h2]
        have hz : (finAddAssocEquiv 1 k 1).symm (0 : Fin (1 + (k + 1))) =
            Fin.castAdd 1 (Fin.castAdd k (0 : Fin 1)) := by
          apply (finAddAssocEquiv 1 k 1).injective
          ext; simp
        rw [heAll_val, hx]
        simp only [finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inr,
          Equiv.trans_apply, finSumFinEquiv_apply_right, Fin.val_natAdd, eMid, hz,
          finSumFinEquiv_symm_apply_castAdd, Sum.map_inl, finAddCommBlockEquiv_castAdd,
          finSumFinEquiv_apply_left, finAddAssocEquiv_val, Fin.val_castAdd, Fin.val_zero, add_zero]
      · have hx : finAddAssocEquiv k 1 (k + 1) x =
            Fin.natAdd k ⟨x.val - k, by omega⟩ := by ext; simp [hx1]; omega
        have hz : (finAddAssocEquiv 1 k 1).symm ⟨x.val - k, by omega⟩ =
            Fin.castAdd 1 (Fin.natAdd 1 ⟨x.val - (k + 1), by omega⟩) := by
          apply (finAddAssocEquiv 1 k 1).injective
          ext; simp; omega
        rw [heAll_val, hx]
        simp only [finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inr,
          Equiv.trans_apply, finSumFinEquiv_apply_right, Fin.val_natAdd, eMid, hz,
          finSumFinEquiv_symm_apply_castAdd, Sum.map_inl, finAddCommBlockEquiv_natAdd,
          finSumFinEquiv_apply_left, finAddAssocEquiv_val, Fin.val_castAdd]
        omega
      · have hx : finAddAssocEquiv k 1 (k + 1) x =
            Fin.natAdd k ⟨k + 1, by omega⟩ := by ext; simp [hx1, h5]; omega
        have hz : (finAddAssocEquiv 1 k 1).symm ⟨k + 1, by omega⟩ =
            Fin.natAdd (1 + k) (0 : Fin 1) := by
          apply (finAddAssocEquiv 1 k 1).injective
          ext; simp; omega
        rw [heAll_val, hx]
        simp only [finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inr,
          Equiv.trans_apply, finSumFinEquiv_apply_right, Fin.val_natAdd, eMid, hz,
          Equiv.refl_apply, finAddAssocEquiv_val, Fin.val_zero, add_zero]
        omega
    obtain ⟨h1, h2, h3, h4⟩ := heVal i
    by_cases hi1 : i.val < k
    · have he := h1 hi1
      by_cases hj1 : j.val < k
      · rw [blockDiag_apply_lt_lt _ _ _ _ (by omega) hj1, Matrix.of_apply]
        simp only [he]
        by_cases heq : i.val = j.val
        · have c1 : i.val = j.val ∨ i.val = k + j.val := Or.inl heq
          have c2 : i.val = j.val ∨ i.val = k + 1 + j.val := Or.inl heq
          simp [c1, c2]
        · have c1 : ¬ (i.val = j.val ∨ i.val = k + j.val) := by omega
          have c2 : ¬ (i.val = j.val ∨ i.val = k + 1 + j.val) := by omega
          simp [c1, c2]
      · rw [blockDiag_apply_lt_ge _ _ _ _ (by omega) hj1]
        have c2 : ¬ (i.val = j.val ∨ i.val = k + 1 + j.val) := by omega
        simp [c2]
    · by_cases hi2 : i.val = k
      · have he := h2 hi2
        by_cases hj1 : j.val < k
        · rw [blockDiag_apply_ge_lt _ _ _ _ (by omega) hj1]
          have c2 : ¬ (i.val = j.val ∨ i.val = k + 1 + j.val) := by omega
          simp [c2]
        · rw [blockDiag_apply_ge_ge _ _ _ _ (by omega) hj1, muMatrix_apply]
          have c2 : i.val = j.val ∨ i.val = k + 1 + j.val := by omega
          simp [c2]
      · by_cases hi3 : i.val < k + 1 + k
        · have he := h3 (by omega) hi3
          by_cases hj1 : j.val < k
          · rw [blockDiag_apply_lt_lt _ _ _ _ (by omega) hj1, Matrix.of_apply]
            simp only [he]
            by_cases heq : i.val = k + 1 + j.val
            · have c1 : i.val - 1 = j.val ∨ i.val - 1 = k + j.val := by omega
              have c2 : i.val = j.val ∨ i.val = k + 1 + j.val := Or.inr heq
              simp [c1, c2]
            · have c1 : ¬ (i.val - 1 = j.val ∨ i.val - 1 = k + j.val) := by omega
              have c2 : ¬ (i.val = j.val ∨ i.val = k + 1 + j.val) := by omega
              simp [c1, c2]
          · rw [blockDiag_apply_lt_ge _ _ _ _ (by omega) hj1]
            have c2 : ¬ (i.val = j.val ∨ i.val = k + 1 + j.val) := by omega
            simp [c2]
        · have he := h4 (by omega)
          by_cases hj1 : j.val < k
          · rw [blockDiag_apply_ge_lt _ _ _ _ (by omega) hj1]
            have c2 : ¬ (i.val = j.val ∨ i.val = k + 1 + j.val) := by omega
            simp [c2]
          · rw [blockDiag_apply_ge_ge _ _ _ _ (by omega) hj1, muMatrix_apply]
            have c2 : i.val = j.val ∨ i.val = k + 1 + j.val := by omega
            simp [c2]

/-- Interpreting the bipartite normal form `matrixDiag m k M` under $\mathcal{C}$ recovers the
exact matrix $M$. -/
theorem pathInterp_matrixDiag (m k : ℕ) (M : Matrix (Fin m) (Fin k) ℂ) :
    eqToHom (pathInterp_obj_pathObj m).symm ≫ pathInterp.map (matrixDiag m k M) ≫
        eqToHom (pathInterp_obj_pathObj k) =
      (⟨M⟩ : MatPlus.mk m ⟶ MatPlus.mk k) := by
  induction m with
  | zero =>
    apply MatPlus.hom_ext
    ext i j; exact Fin.elim0 i
  | succ m ih =>
    have hm := pathInterp_obj_pathObj m
    have hk := pathInterp_obj_pathObj k
    let Mtop : Matrix (Fin m) (Fin k) ℂ := Matrix.of fun i j ↦ M i.castSucc j
    let rbot : Fin k → ℂ := fun j ↦ M (Fin.last m) j
    let ftop : pathInterp.obj (pathObj m) ⟶ pathInterp.obj (pathObj k) :=
      pathInterp.map (matrixDiag m k Mtop)
    let fbot : MatPlus.mk 1 ⟶ pathInterp.obj (pathObj k) :=
      pathInterp.map (rowDiag k rbot)
    let μk : pathInterp.obj (pathObj k) ⊗ pathInterp.obj (pathObj k) ⟶
        pathInterp.obj (pathObj k) := pathInterp.map (pathMuN k)
    have hcomp : (pathInterp.map (matrixDiag (m + 1) k M) :
          pathInterp.obj (pathObj m) ⊗ MatPlus.mk 1 ⟶ pathInterp.obj (pathObj k)) =
        (ftop ⊗ₘ fbot) ≫ μk := by
      have h1 : pathInterp.map (matrixDiag (m + 1) k M) =
          pathInterp.map (matrixDiag m k Mtop ⊗ₘ rowDiag k rbot) ≫ pathInterp.map (pathMuN k) :=
        CategoryTheory.Functor.map_comp pathInterp _ _
      have h2 : pathInterp.map (matrixDiag m k Mtop ⊗ₘ rowDiag k rbot) =
          pathInterp.map (matrixDiag m k Mtop) ⊗ₘ pathInterp.map (rowDiag k rbot) :=
        pathInterp_map_tensorHom _ _
      apply MatPlus.hom_ext
      have hm' := congrArg MatPlusHom.toMatrix h1
      rw [hm', matPlus_comp_toMatrix, h2]
      rfl
    have hleft : (eqToHom (pathInterp_obj_pathObj (m + 1)).symm :
          MatPlus.mk m ⊗ MatPlus.mk 1 ⟶ pathInterp.obj (pathObj m) ⊗ MatPlus.mk 1) =
        (eqToHom hm.symm ⊗ₘ 𝟙 (MatPlus.mk 1)) :=
      (monoidal_eqToHom_tensor hm.symm (rfl : MatPlus.mk 1 = MatPlus.mk 1)).trans (by simp)
    have ih' : eqToHom hm.symm ≫ ftop ≫ eqToHom hk = (⟨Mtop⟩ : MatPlus.mk m ⟶ MatPlus.mk k) :=
      ih Mtop
    have hrow' : fbot ≫ eqToHom hk =
        (⟨Matrix.of fun (_ : Fin 1) j ↦ rbot j⟩ : MatPlus.mk 1 ⟶ MatPlus.mk k) :=
      pathInterp_rowDiag k rbot
    have hmu' : (eqToHom hk.symm ⊗ₘ eqToHom hk.symm) ≫ μk ≫ eqToHom hk =
        (⟨Matrix.of (fun (i : Fin (k + k)) (j : Fin k) ↦
          if i.val = j.val ∨ i.val = k + j.val then 1 else 0)⟩ :
          MatPlus.mk k ⊗ MatPlus.mk k ⟶ MatPlus.mk k) := pathInterp_pathMuN k
    change (eqToHom (pathInterp_obj_pathObj (m + 1)).symm :
          MatPlus.mk m ⊗ MatPlus.mk 1 ⟶ pathInterp.obj (pathObj m) ⊗ MatPlus.mk 1) ≫
        (pathInterp.map (matrixDiag (m + 1) k M) :
          pathInterp.obj (pathObj m) ⊗ MatPlus.mk 1 ⟶ pathInterp.obj (pathObj k)) ≫
        eqToHom hk = (⟨M⟩ : MatPlus.mk m ⊗ MatPlus.mk 1 ⟶ MatPlus.mk k)
    rw [hcomp, hleft]
    calc (eqToHom hm.symm ⊗ₘ 𝟙 (MatPlus.mk 1)) ≫ ((ftop ⊗ₘ fbot) ≫ μk) ≫ eqToHom hk
        = ((eqToHom hm.symm ≫ ftop ≫ eqToHom hk) ⊗ₘ (fbot ≫ eqToHom hk)) ≫
          ((eqToHom hk.symm ⊗ₘ eqToHom hk.symm) ≫ μk ≫ eqToHom hk) := by
          symm
          rw [← Category.assoc ((eqToHom hm.symm ≫ _) ⊗ₘ _), tensorHom_comp_tensorHom]
          simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
          rw [← Category.assoc (eqToHom hm.symm ⊗ₘ 𝟙 (MatPlus.mk 1)), tensorHom_comp_tensorHom,
            Category.id_comp]
      _ = ((⟨Mtop⟩ : MatPlus.mk m ⟶ MatPlus.mk k) ⊗ₘ
            (⟨Matrix.of fun (_ : Fin 1) j ↦ rbot j⟩ : MatPlus.mk 1 ⟶ MatPlus.mk k)) ≫
          (⟨Matrix.of (fun (i : Fin (k + k)) (j : Fin k) ↦
            if i.val = j.val ∨ i.val = k + j.val then 1 else 0)⟩ :
            MatPlus.mk k ⊗ MatPlus.mk k ⟶ MatPlus.mk k) := by
          rw [ih', hrow', hmu']
      _ = (⟨M⟩ : MatPlus.mk m ⊗ MatPlus.mk 1 ⟶ MatPlus.mk k) := by
          apply MatPlus.hom_ext
          ext i j
          have hjlt : j.val < k := j.isLt
          change (blockDiag Mtop (Matrix.of fun (_ : Fin 1) j ↦ rbot j) *
            Matrix.of (fun (x : Fin (k + k)) (y : Fin k) ↦
              if x.val = y.val ∨ x.val = k + y.val then (1 : ℂ) else 0)) i j = M i j
          simp only [Matrix.mul_apply, Matrix.of_apply]
          refine Fin.lastCases ?_ ?_ i
          · rw [Finset.sum_eq_single ⟨k + j.val, by omega⟩]
            · rw [blockDiag_apply_ge_ge _ _ _ _ (by simp [Fin.last]) (by simp), Matrix.of_apply]
              simp [rbot]
            · intro x _ hx
              by_cases hx1 : x.val < k
              · rw [blockDiag_apply_ge_lt _ _ _ _ (by simp [Fin.last]) hx1, zero_mul]
              · have : x.val ≠ k + j.val := fun h ↦ hx (Fin.ext h)
                have hcond : ¬ (x.val = j.val ∨ x.val = k + j.val) := by omega
                simp [hcond]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro i'
            rw [Finset.sum_eq_single ⟨j.val, by omega⟩]
            · rw [blockDiag_apply_lt_lt _ _ _ _ (by simp [Fin.castSucc, i'.isLt]) (by omega)]
              simp [Mtop]
            · intro x _ hx
              by_cases hx1 : x.val < k
              · have : x.val ≠ j.val := fun h ↦ hx (Fin.ext h)
                have hcond : ¬ (x.val = j.val ∨ x.val = k + j.val) := by omega
                simp [hcond]
              · rw [blockDiag_apply_lt_ge _ _ _ _ (by simp [Fin.castSucc, i'.isLt]) hx1, zero_mul]
            · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Canonical Object Isomorphism `pathObjIso` and Normal-Form Reduction -/

private abbrev mkPathObj' : FreeMonoidalCategory pathSig.Obj → Path
  | .unit => 𝟙_ Path
  | .of _ => pathMode
  | .tensor X Y => mkPathObj' X ⊗ mkPathObj' Y

private lemma mkPathObj'_eq (X : FreeMonoidalCategory pathSig.Obj) :
    mkPathObj' X = toPath.obj ⟨X⟩ := by
  induction X with
  | unit => exact CategoryTheory.Quotient.tensorUnit_eq
  | of u => cases u; rfl
  | tensor X₁ X₂ ih₁ ih₂ =>
    change mkPathObj' X₁ ⊗ mkPathObj' X₂ = toPath.obj (⟨X₁⟩ ⊗ ⟨X₂⟩)
    rw [ih₁, ih₂, CategoryTheory.Quotient.obj_tensorObj_obj]

private lemma mkPathObj'_as_as (X : FreeMonoidalCategory pathSig.Obj) :
    (mkPathObj' X).as.as = X := by
  induction X with
  | unit => rfl
  | of u => cases u; rfl
  | tensor X₁ X₂ ih₁ ih₂ => exact congrArg₂ FreeMonoidalCategory.tensor ih₁ ih₂

private lemma mkPathObj'_path (X : Path) : mkPathObj' X.as.as = X := by
  cases X with | mk Xr =>
  cases Xr with | mk Xf =>
  exact mkPathObj'_eq Xf

private def pathObjSize : FreeMonoidalCategory pathSig.Obj → ℕ
  | .unit => 0
  | .of _ => 1
  | .tensor X Y => pathObjSize X + pathObjSize Y

private lemma pathInterp_obj_mkPathObj' (X : FreeMonoidalCategory pathSig.Obj) :
    pathInterp.obj (mkPathObj' X) = MatPlus.mk (pathObjSize X) := by
  induction X with
  | unit => rfl
  | of _ => rfl
  | tensor X₁ X₂ ih₁ ih₂ =>
    change pathInterp.obj (mkPathObj' X₁) ⊗ pathInterp.obj (mkPathObj' X₂) =
      MatPlus.mk (pathObjSize X₁ + pathObjSize X₂)
    rw [ih₁, ih₂]
    rfl

private def pathObjIsoAux : (X : FreeMonoidalCategory pathSig.Obj) →
    (mkPathObj' X ≅ pathObj (pathObjSize X))
  | .unit => Iso.refl (𝟙_ Path)
  | .of _ => (λ_ pathMode).symm
  | .tensor X Y => tensorIso (pathObjIsoAux X) (pathObjIsoAux Y) ≪≫
      pathObjAddIso (pathObjSize X) (pathObjSize Y)

/-- Canonical isomorphism from any object $X \in \mathbf{Path}$ to the left-associated standard
object `pathObj (pathInterp.obj X).size`. -/
def pathObjIso (X : Path) : X ≅ pathObj (pathInterp.obj X).size :=
  eqToIso (mkPathObj'_path X).symm ≪≫
    pathObjIsoAux X.as.as ≪≫
    eqToIso (congrArg pathObj (by
      have h := pathInterp_obj_mkPathObj' X.as.as
      rw [mkPathObj'_path] at h
      exact congrArg MatPlus.size h.symm))

private lemma pathObjIsoAux_natural_iso {X Y : FreeMonoidalCategory pathSig.Obj}
    (e : mkPathObj' X ≅ mkPathObj' Y)
    (h : (pathObjIsoAux X).inv ≫ e.hom ≫ (pathObjIsoAux Y).hom =
      matrixDiag (pathObjSize X) (pathObjSize Y)
        (eqToHom (pathInterp_obj_mkPathObj' X).symm ≫ pathInterp.map e.hom ≫
          eqToHom (pathInterp_obj_mkPathObj' Y)).toMatrix) :
    (pathObjIsoAux Y).inv ≫ e.inv ≫ (pathObjIsoAux X).hom =
      matrixDiag (pathObjSize Y) (pathObjSize X)
        (eqToHom (pathInterp_obj_mkPathObj' Y).symm ≫ pathInterp.map e.inv ≫
          eqToHom (pathInterp_obj_mkPathObj' X)).toMatrix := by
  set A := (eqToHom (pathInterp_obj_mkPathObj' X).symm ≫ pathInterp.map e.hom ≫
      eqToHom (pathInterp_obj_mkPathObj' Y)).toMatrix
  set B := (eqToHom (pathInterp_obj_mkPathObj' Y).symm ≫ pathInterp.map e.inv ≫
      eqToHom (pathInterp_obj_mkPathObj' X)).toMatrix
  have hBA : B * A = 1 := by
    have hcomp : (⟨B⟩ : MatPlus.mk (pathObjSize Y) ⟶ MatPlus.mk (pathObjSize X)) ≫
        (⟨A⟩ : MatPlus.mk (pathObjSize X) ⟶ MatPlus.mk (pathObjSize Y)) =
        𝟙 (MatPlus.mk (pathObjSize Y)) := by
      change (eqToHom (pathInterp_obj_mkPathObj' Y).symm ≫ pathInterp.map e.inv ≫
          eqToHom (pathInterp_obj_mkPathObj' X)) ≫
        (eqToHom (pathInterp_obj_mkPathObj' X).symm ≫ pathInterp.map e.hom ≫
          eqToHom (pathInterp_obj_mkPathObj' Y)) = 𝟙 (MatPlus.mk (pathObjSize Y))
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
        ← CategoryTheory.Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
        eqToHom_trans]
    exact congrArg MatPlusHom.toMatrix hcomp
  calc (pathObjIsoAux Y).inv ≫ e.inv ≫ (pathObjIsoAux X).hom
      = 𝟙 _ ≫ (pathObjIsoAux Y).inv ≫ e.inv ≫ (pathObjIsoAux X).hom := (Category.id_comp _).symm
    _ = (matrixDiag (pathObjSize Y) (pathObjSize X) B ≫
          matrixDiag (pathObjSize X) (pathObjSize Y) A) ≫
          (pathObjIsoAux Y).inv ≫ e.inv ≫ (pathObjIsoAux X).hom := by
        rw [matrixDiag_comp, hBA, matrixDiag_one]
    _ = matrixDiag (pathObjSize Y) (pathObjSize X) B ≫
          ((pathObjIsoAux X).inv ≫ e.hom ≫ (pathObjIsoAux Y).hom) ≫
          (pathObjIsoAux Y).inv ≫ e.inv ≫ (pathObjIsoAux X).hom := by
        rw [← h, Category.assoc]
    _ = matrixDiag (pathObjSize Y) (pathObjSize X) B := by
        simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]

private lemma pathObjIsoAux_natural_coupon (g : PathGen) :
    (pathObjIsoAux (pathSig.src g)).inv ≫
        (eqToHom (mkPathObj'_eq (pathSig.src g)) ≫
          toPath.map (TauCeti.TensorSignature.FreeMonoidal.coupon (S := pathSig) g) ≫
          eqToHom (mkPathObj'_eq (pathSig.tgt g)).symm) ≫
        (pathObjIsoAux (pathSig.tgt g)).hom =
      matrixDiag (pathObjSize (pathSig.src g)) (pathObjSize (pathSig.tgt g))
        (eqToHom (pathInterp_obj_mkPathObj' (pathSig.src g)).symm ≫
          pathInterp.map (eqToHom (mkPathObj'_eq (pathSig.src g)) ≫
            toPath.map (TauCeti.TensorSignature.FreeMonoidal.coupon (S := pathSig) g) ≫
            eqToHom (mkPathObj'_eq (pathSig.tgt g)).symm) ≫
          eqToHom (pathInterp_obj_mkPathObj' (pathSig.tgt g))).toMatrix := by
  cases g with
  | delta =>
    have hEq : eqToHom (mkPathObj'_eq (pathSig.src PathGen.delta)) ≫
        toPath.map (TauCeti.TensorSignature.FreeMonoidal.coupon (S := pathSig) PathGen.delta) ≫
        eqToHom (mkPathObj'_eq (pathSig.tgt PathGen.delta)).symm = pathDelta := by
      change eqToHom rfl ≫ pathDelta ≫ eqToHom rfl = pathDelta; simp
    have hM : (eqToHom (pathInterp_obj_mkPathObj' (pathSig.src PathGen.delta)).symm ≫
        pathInterp.map (eqToHom (mkPathObj'_eq (pathSig.src PathGen.delta)) ≫
          toPath.map (TauCeti.TensorSignature.FreeMonoidal.coupon (S := pathSig) PathGen.delta) ≫
          eqToHom (mkPathObj'_eq (pathSig.tgt PathGen.delta)).symm) ≫
        eqToHom (pathInterp_obj_mkPathObj' (pathSig.tgt PathGen.delta))).toMatrix =
        deltaMatrix := by
      rw [hEq]
      change (eqToHom rfl ≫ pathInterp.map pathDelta ≫ eqToHom rfl).toMatrix = deltaMatrix
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      exact pathInterp_delta
    rw [hM, hEq]
    change (λ_ pathMode).hom ≫ pathDelta ≫
        (((λ_ pathMode).inv ⊗ₘ (λ_ pathMode).inv) ≫ (pathObjAddIso 1 1).hom) =
      (pathEtaN 2 ⊗ₘ (pathDelta ≫
        ((pathDelta ≫ (pathEpsilon ⊗ₘ pathScalar (deltaMatrix (Fin.last 0)
            (Fin.castSucc (Fin.last 0))))) ⊗ₘ
          pathScalar (deltaMatrix (Fin.last 0) (Fin.last 1))))) ≫ pathMuN 2
    have hd0 : deltaMatrix (Fin.last 0) (Fin.castSucc (Fin.last 0)) = 1 := by
      simp [deltaMatrix_apply]
    have hd1 : deltaMatrix (Fin.last 0) (Fin.last 1) = 1 := by simp [deltaMatrix_apply]
    rw [hd0, hd1, pathScalar_one]
    have hrow : pathDelta ≫ (pathDelta ≫ (pathEpsilon ⊗ₘ 𝟙 pathMode) ⊗ₘ 𝟙 pathMode) =
        pathDelta ≫ ((λ_ pathMode).inv ▷ pathMode) := by
      have hc : pathDelta ≫ (pathEpsilon ⊗ₘ 𝟙 pathMode) = (λ_ pathMode).inv := by
        rw [tensorHom_id]
        have h := congrArg (· ≫ (λ_ pathMode).inv) pathDelta_counit_left
        simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp] using h
      rw [hc, tensorHom_id]
    rw [hrow]
    let g : pathMode ⟶ pathObj 2 := pathDelta ≫ ((λ_ pathMode).inv ▷ pathMode)
    have hunit : (λ_ (pathObj 2)).inv ≫ (pathEtaN 2 ▷ pathObj 2) ≫ pathMuN 2 = 𝟙 (pathObj 2) :=
      pathMuN_unit_left 2
    have h1 : (pathEtaN 2 ⊗ₘ g) ≫ pathMuN 2 = (λ_ pathMode).hom ≫ g := by
      have hn : g ≫ (λ_ (pathObj 2)).inv = (λ_ pathMode).inv ≫ (𝟙_ Path ◁ g) :=
        leftUnitor_inv_naturality g
      have h2 : (𝟙_ Path ◁ g) ≫ (pathEtaN 2 ▷ pathObj 2) ≫ pathMuN 2 = (λ_ pathMode).hom ≫ g := by
        have h3 := congrArg ((λ_ pathMode).hom ≫ · ≫ (pathEtaN 2 ▷ pathObj 2) ≫ pathMuN 2) hn
        simpa only [Category.assoc, Iso.hom_inv_id_assoc, hunit, Category.comp_id] using h3.symm
      rw [tensorHom_def', Category.assoc, h2]
    have hcoh : ((λ_ pathMode).inv ▷ pathMode) =
        ((λ_ pathMode).inv ⊗ₘ (λ_ pathMode).inv) ≫ (pathObjAddIso 1 1).hom := by
      change ((λ_ pathMode).inv ▷ pathMode) =
        ((λ_ pathMode).inv ⊗ₘ (λ_ pathMode).inv) ≫
          (α_ (𝟙_ Path ⊗ pathMode) (𝟙_ Path) pathMode).inv ≫
          ((ρ_ (𝟙_ Path ⊗ pathMode)).hom ▷ pathMode)
      rw [tensorHom_def]
      monoidal
    change (λ_ pathMode).hom ≫ pathDelta ≫
        (((λ_ pathMode).inv ⊗ₘ (λ_ pathMode).inv) ≫ (pathObjAddIso 1 1).hom) =
      (pathEtaN 2 ⊗ₘ g) ≫ pathMuN 2
    rw [h1, ← hcoh]
  | epsilon =>
    have hEq : eqToHom (mkPathObj'_eq (pathSig.src PathGen.epsilon)) ≫
        toPath.map (TauCeti.TensorSignature.FreeMonoidal.coupon (S := pathSig) PathGen.epsilon) ≫
        eqToHom (mkPathObj'_eq (pathSig.tgt PathGen.epsilon)).symm = pathEpsilon := by
      change eqToHom rfl ≫ pathEpsilon ≫ eqToHom rfl = pathEpsilon; simp
    rw [hEq]
    change (λ_ pathMode).hom ≫ pathEpsilon ≫ 𝟙 (𝟙_ Path) =
      (𝟙 (𝟙_ Path) ⊗ₘ pathEpsilon) ≫ (λ_ (𝟙_ Path)).hom
    rw [Category.comp_id, id_tensorHom]
    exact (leftUnitor_naturality pathEpsilon).symm
  | mu =>
    have hEq : eqToHom (mkPathObj'_eq (pathSig.src PathGen.mu)) ≫
        toPath.map (TauCeti.TensorSignature.FreeMonoidal.coupon (S := pathSig) PathGen.mu) ≫
        eqToHom (mkPathObj'_eq (pathSig.tgt PathGen.mu)).symm = pathMu := by
      change eqToHom rfl ≫ pathMu ≫ eqToHom rfl = pathMu; simp
    have hM : (eqToHom (pathInterp_obj_mkPathObj' (pathSig.src PathGen.mu)).symm ≫
        pathInterp.map (eqToHom (mkPathObj'_eq (pathSig.src PathGen.mu)) ≫
          toPath.map (TauCeti.TensorSignature.FreeMonoidal.coupon (S := pathSig) PathGen.mu) ≫
          eqToHom (mkPathObj'_eq (pathSig.tgt PathGen.mu)).symm) ≫
        eqToHom (pathInterp_obj_mkPathObj' (pathSig.tgt PathGen.mu))).toMatrix = muMatrix := by
      rw [hEq]
      change (eqToHom rfl ≫ pathInterp.map pathMu ≫ eqToHom rfl).toMatrix = muMatrix
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      exact pathInterp_mu
    rw [hM, hEq]
    change (pathObjIsoAux (.tensor (.of (PUnit.unit : pathSig.Obj))
        (.of (PUnit.unit : pathSig.Obj)))).inv ≫ pathMu ≫
        (pathObjIsoAux (.of (PUnit.unit : pathSig.Obj))).hom =
      matrixDiag 2 1 muMatrix
    have h1 : matrixDiag 2 1 muMatrix =
        (pathObjAddIso 1 1).inv ≫ (matrixDiag 1 1 1 ⊗ₘ matrixDiag 1 1 1) ≫ pathMuN 1 := by
      have hv := matrixDiag_vcat 1 1 1 (1 : Matrix (Fin 1) (Fin 1) ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ)
      have hm : Matrix.of (Fin.append (1 : Matrix (Fin 1) (Fin 1) ℂ)
          (1 : Matrix (Fin 1) (Fin 1) ℂ)) = muMatrix := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply, muMatrix_apply]
        · exact (congrFun (Fin.append_left (1 : Matrix (Fin 1) (Fin 1) ℂ)
            (1 : Matrix (Fin 1) (Fin 1) ℂ) 0) 0).trans
            (by simp : (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 = 1)
        · exact (congrFun (Fin.append_right (1 : Matrix (Fin 1) (Fin 1) ℂ)
            (1 : Matrix (Fin 1) (Fin 1) ℂ) 0) 0).trans
            (by simp : (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 = 1)
      rw [hm] at hv
      exact hv.symm
    rw [h1, matrixDiag_one 1, id_tensorHom_id, Category.id_comp]
    have hmu : ((λ_ pathMode).hom ⊗ₘ (λ_ pathMode).hom) ≫ pathMu ≫ (λ_ pathMode).inv =
        tensorμ (𝟙_ Path) pathMode (𝟙_ Path) pathMode ≫ ((λ_ (𝟙_ Path)).hom ⊗ₘ pathMu) := by
      calc ((λ_ pathMode).hom ⊗ₘ (λ_ pathMode).hom) ≫ pathMu ≫ (λ_ pathMode).inv
          = tensorμ (𝟙_ Path) pathMode (𝟙_ Path) pathMode ≫
              ((λ_ (𝟙_ Path)).hom ▷ (pathMode ⊗ pathMode)) ≫
              (λ_ (pathMode ⊗ pathMode)).hom ≫ pathMu ≫ (λ_ pathMode).inv := by
            rw [leftUnitor_monoidal_assoc]
        _ = tensorμ (𝟙_ Path) pathMode (𝟙_ Path) pathMode ≫
              ((λ_ (𝟙_ Path)).hom ▷ (pathMode ⊗ pathMode)) ≫ (𝟙_ Path ◁ pathMu) := by
            rw [← leftUnitor_naturality_assoc pathMu, Iso.hom_inv_id, Category.comp_id]
        _ = tensorμ (𝟙_ Path) pathMode (𝟙_ Path) pathMode ≫ ((λ_ (𝟙_ Path)).hom ⊗ₘ pathMu) := by
            rw [← tensorHom_def]
    have hmu' : ((pathObjAddIso 1 1).inv ≫ ((λ_ pathMode).hom ⊗ₘ (λ_ pathMode).hom)) ≫
        pathMu ≫ (λ_ pathMode).inv =
        (pathObjAddIso 1 1).inv ≫
        (tensorμ (𝟙_ Path) pathMode (𝟙_ Path) pathMode ≫ ((λ_ (𝟙_ Path)).hom ⊗ₘ pathMu)) := by
      rw [Category.assoc]
      exact congrArg
        (((pathObjAddIso 1 1).inv : pathObj 2 ⟶ (𝟙_ Path ⊗ pathMode) ⊗ (𝟙_ Path ⊗ pathMode)) ≫ ·)
        hmu
    exact hmu'
  | eta =>
    have hEq : eqToHom (mkPathObj'_eq (pathSig.src PathGen.eta)) ≫
        toPath.map (TauCeti.TensorSignature.FreeMonoidal.coupon (S := pathSig) PathGen.eta) ≫
        eqToHom (mkPathObj'_eq (pathSig.tgt PathGen.eta)).symm = pathEta := by
      change eqToHom rfl ≫ pathEta ≫ eqToHom rfl = pathEta; simp
    rw [hEq]
    change 𝟙 (𝟙_ Path) ≫ pathEta ≫ (λ_ pathMode).inv =
      (λ_ (𝟙_ Path)).inv ≫ (𝟙 (𝟙_ Path) ⊗ₘ pathEta)
    rw [Category.id_comp, id_tensorHom, leftUnitor_inv_naturality]
  | sigma =>
    have hEq : eqToHom (mkPathObj'_eq (pathSig.src PathGen.sigma)) ≫
        toPath.map (TauCeti.TensorSignature.FreeMonoidal.coupon (S := pathSig) PathGen.sigma) ≫
        eqToHom (mkPathObj'_eq (pathSig.tgt PathGen.sigma)).symm = pathSigma := by
      change eqToHom rfl ≫ pathSigma ≫ eqToHom rfl = pathSigma; simp
    have hM : (eqToHom (pathInterp_obj_mkPathObj' (pathSig.src PathGen.sigma)).symm ≫
        pathInterp.map (eqToHom (mkPathObj'_eq (pathSig.src PathGen.sigma)) ≫
          toPath.map (TauCeti.TensorSignature.FreeMonoidal.coupon (S := pathSig) PathGen.sigma) ≫
          eqToHom (mkPathObj'_eq (pathSig.tgt PathGen.sigma)).symm) ≫
        eqToHom (pathInterp_obj_mkPathObj' (pathSig.tgt PathGen.sigma))).toMatrix = swapMatrix := by
      rw [hEq]
      change (eqToHom rfl ≫ pathInterp.map pathSigma ≫ eqToHom rfl).toMatrix = swapMatrix
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      exact pathInterp_sigma
    rw [hM, hEq]
    change (pathObjIsoAux (.tensor (.of (PUnit.unit : pathSig.Obj))
        (.of (PUnit.unit : pathSig.Obj)))).inv ≫ pathSigma ≫
        (pathObjIsoAux (.tensor (.of (PUnit.unit : pathSig.Obj))
          (.of (PUnit.unit : pathSig.Obj)))).hom =
      matrixDiag 2 2 swapMatrix
    let I₁ : Matrix (Fin 1) (Fin 1) ℂ := 1
    let A := Matrix.of fun (i : Fin 1) ↦ Fin.append (0 : Fin 1 → ℂ) (I₁ i)
    let B := Matrix.of fun (i : Fin 1) ↦ Fin.append (I₁ i) (0 : Fin 1 → ℂ)
    have hsw : swapMatrix = Matrix.of (Fin.append A B) := by
      have hL : Fin.append A B (0 : Fin 2) = Fin.append (0 : Fin 1 → ℂ) (I₁ 0) :=
        Fin.append_left A B (0 : Fin 1)
      have hR : Fin.append A B (1 : Fin 2) = Fin.append (I₁ 0) (0 : Fin 1 → ℂ) :=
        Fin.append_right A B (0 : Fin 1)
      have h00 : Fin.append (0 : Fin 1 → ℂ) (I₁ 0) (0 : Fin 2) = 0 :=
        Fin.append_left _ _ (0 : Fin 1)
      have h01 : Fin.append (0 : Fin 1 → ℂ) (I₁ 0) (1 : Fin 2) = 1 :=
        (Fin.append_right _ _ (0 : Fin 1)).trans (by simp [I₁])
      have h10 : Fin.append (I₁ 0) (0 : Fin 1 → ℂ) (0 : Fin 2) = 1 :=
        (Fin.append_left _ _ (0 : Fin 1)).trans (by simp [I₁])
      have h11 : Fin.append (I₁ 0) (0 : Fin 1 → ℂ) (1 : Fin 2) = 0 :=
        Fin.append_right _ _ (0 : Fin 1)
      ext i j
      fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply, swapMatrix_apply]
      · exact (by simp : (if (0 : Fin 2) ≠ 0 then (1 : ℂ) else 0) = 0).trans
          ((congrFun hL 0).trans h00).symm
      · exact (by simp : (if (0 : Fin 2) ≠ 1 then (1 : ℂ) else 0) = 1).trans
          ((congrFun hL 1).trans h01).symm
      · exact (by simp : (if (1 : Fin 2) ≠ 0 then (1 : ℂ) else 0) = 1).trans
          ((congrFun hR 0).trans h10).symm
      · exact (by simp : (if (1 : Fin 2) ≠ 1 then (1 : ℂ) else 0) = 0).trans
          ((congrFun hR 1).trans h11).symm
    rw [hsw, ← matrixDiag_vcat 1 1 2, matrixDiag_zero_left 1 1 1 1, matrixDiag_zero_right 1 1 1 1,
      matrixDiag_one 1, Category.id_comp, Category.id_comp]
    set X := pathObj 1
    have hbraid : (((λ_ X).inv ≫ (pathEtaN 1 ▷ X) ≫ (pathObjAddIso 1 1).hom) ⊗ₘ
        ((ρ_ X).inv ≫ (X ◁ pathEtaN 1) ≫ (pathObjAddIso 1 1).hom)) ≫ pathMuN 2 =
        (β_ X X).hom ≫ (pathObjAddIso 1 1).hom := by
      calc (((λ_ X).inv ≫ (pathEtaN 1 ▷ X) ≫ (pathObjAddIso 1 1).hom) ⊗ₘ
            ((ρ_ X).inv ≫ (X ◁ pathEtaN 1) ≫ (pathObjAddIso 1 1).hom)) ≫ pathMuN 2
          = (((λ_ X).inv ≫ (pathEtaN 1 ▷ X)) ⊗ₘ ((ρ_ X).inv ≫ (X ◁ pathEtaN 1))) ≫
            ((pathObjAddIso 1 1).hom ⊗ₘ (pathObjAddIso 1 1).hom) ≫ pathMuN 2 := by
            simp only [← tensorHom_comp_tensorHom, Category.assoc]
        _ = (((λ_ X).inv ≫ (pathEtaN 1 ▷ X)) ⊗ₘ ((ρ_ X).inv ≫ (X ◁ pathEtaN 1))) ≫
            tensorμ X X X X ≫ (pathMuN 1 ⊗ₘ pathMuN 1) ≫ (pathObjAddIso 1 1).hom := by
            rw [← pathMuN_add 1 1]
        _ = ((λ_ X).inv ⊗ₘ (ρ_ X).inv) ≫ tensorμ (𝟙_ Path) X X (𝟙_ Path) ≫
            (((pathEtaN 1 ▷ X) ≫ pathMuN 1) ⊗ₘ ((X ◁ pathEtaN 1) ≫ pathMuN 1)) ≫
            (pathObjAddIso 1 1).hom := by
            rw [← tensorHom_comp_tensorHom (λ_ X).inv (ρ_ X).inv (pathEtaN 1 ▷ X) (X ◁ pathEtaN 1),
              Category.assoc, ← tensorHom_id, ← id_tensorHom, tensorμ_natural_assoc,
              ← Category.assoc ((pathEtaN 1 ⊗ₘ 𝟙 X) ⊗ₘ _), tensorHom_comp_tensorHom]
        _ = (β_ X X).hom ≫ (((λ_ X).inv ≫ (pathEtaN 1 ▷ X) ≫ pathMuN 1) ⊗ₘ
              ((ρ_ X).inv ≫ (X ◁ pathEtaN 1) ≫ pathMuN 1)) ≫ (pathObjAddIso 1 1).hom := by
            have hsw' : ((λ_ X).inv ⊗ₘ (ρ_ X).inv) ≫ tensorμ (𝟙_ Path) X X (𝟙_ Path) =
                (β_ X X).hom ≫ ((λ_ X).inv ⊗ₘ (ρ_ X).inv) := by
              dsimp only [tensorμ]
              have hL : ((λ_ X).inv ⊗ₘ (ρ_ X).inv) ≫ (α_ (𝟙_ Path) X (X ⊗ 𝟙_ Path)).hom ≫
                  (𝟙_ Path ◁ (α_ X X (𝟙_ Path)).inv) =
                  (λ_ (X ⊗ X)).inv ≫ (𝟙_ Path ◁ (ρ_ (X ⊗ X)).inv) := by
                rw [tensorHom_def]
                monoidal
              have hR : (λ_ (X ⊗ X)).inv ≫ (𝟙_ Path ◁ (ρ_ (X ⊗ X)).inv) ≫
                  (𝟙_ Path ◁ (α_ X X (𝟙_ Path)).hom) ≫ (α_ (𝟙_ Path) X (X ⊗ 𝟙_ Path)).inv =
                  ((λ_ X).inv ⊗ₘ (ρ_ X).inv) := by
                rw [tensorHom_def]
                monoidal
              calc ((λ_ X).inv ⊗ₘ (ρ_ X).inv) ≫ (α_ (𝟙_ Path) X (X ⊗ 𝟙_ Path)).hom ≫
                    (𝟙_ Path ◁ (α_ X X (𝟙_ Path)).inv) ≫ (𝟙_ Path ◁ ((β_ X X).hom ▷ 𝟙_ Path)) ≫
                    (𝟙_ Path ◁ (α_ X X (𝟙_ Path)).hom) ≫ (α_ (𝟙_ Path) X (X ⊗ 𝟙_ Path)).inv
                  = (λ_ (X ⊗ X)).inv ≫ (𝟙_ Path ◁ (ρ_ (X ⊗ X)).inv) ≫
                    (𝟙_ Path ◁ ((β_ X X).hom ▷ 𝟙_ Path)) ≫
                    (𝟙_ Path ◁ (α_ X X (𝟙_ Path)).hom) ≫ (α_ (𝟙_ Path) X (X ⊗ 𝟙_ Path)).inv := by
                    rw [reassoc_of% hL]
                _ = (λ_ (X ⊗ X)).inv ≫ (𝟙_ Path ◁ (β_ X X).hom) ≫ (𝟙_ Path ◁ (ρ_ (X ⊗ X)).inv) ≫
                    (𝟙_ Path ◁ (α_ X X (𝟙_ Path)).hom) ≫ (α_ (𝟙_ Path) X (X ⊗ 𝟙_ Path)).inv := by
                    simp only [← whiskerLeft_comp_assoc]
                    rw [← rightUnitor_inv_naturality_assoc (β_ X X).hom]
                _ = (β_ X X).hom ≫ (λ_ (X ⊗ X)).inv ≫ (𝟙_ Path ◁ (ρ_ (X ⊗ X)).inv) ≫
                    (𝟙_ Path ◁ (α_ X X (𝟙_ Path)).hom) ≫ (α_ (𝟙_ Path) X (X ⊗ 𝟙_ Path)).inv := by
                    rw [← leftUnitor_inv_naturality_assoc (β_ X X).hom]
                _ = (β_ X X).hom ≫ ((λ_ X).inv ⊗ₘ (ρ_ X).inv) := by
                    rw [← hR]
            rw [← Category.assoc ((λ_ X).inv ⊗ₘ _), hsw', Category.assoc,
              ← Category.assoc ((λ_ X).inv ⊗ₘ _), tensorHom_comp_tensorHom]
        _ = (β_ X X).hom ≫ (pathObjAddIso 1 1).hom := by
            rw [pathMuN_unit_left 1, pathMuN_unit_right 1, id_tensorHom_id, Category.id_comp]
    rw [hbraid]
    have hmid : ((λ_ pathMode).hom ⊗ₘ (λ_ pathMode).hom) ≫ pathSigma ≫
        ((λ_ pathMode).inv ⊗ₘ (λ_ pathMode).inv) =
        (β_ (𝟙_ Path ⊗ pathMode) (𝟙_ Path ⊗ pathMode)).hom := by
      rw [← Category.assoc, ← pathBraiding_mode_mode, braiding_naturality, Category.assoc,
        tensorHom_comp_tensorHom, Iso.hom_inv_id, id_tensorHom_id, Category.comp_id]
    let p : pathObj 2 ⟶ (𝟙_ Path ⊗ pathMode) ⊗ (𝟙_ Path ⊗ pathMode) := (pathObjAddIso 1 1).inv
    let q : (𝟙_ Path ⊗ pathMode) ⊗ (𝟙_ Path ⊗ pathMode) ⟶ pathObj 2 := (pathObjAddIso 1 1).hom
    have hfull : (p ≫ ((λ_ pathMode).hom ⊗ₘ (λ_ pathMode).hom)) ≫ pathSigma ≫
        (((λ_ pathMode).inv ⊗ₘ (λ_ pathMode).inv) ≫ q) =
        p ≫ (β_ (𝟙_ Path ⊗ pathMode) (𝟙_ Path ⊗ pathMode)).hom ≫ q := by
      rw [← hmid]
      simp only [Category.assoc]
    exact hfull
  | scalar r =>
    have hEq : eqToHom (mkPathObj'_eq (pathSig.src (PathGen.scalar r))) ≫
        toPath.map (TauCeti.TensorSignature.FreeMonoidal.coupon (S := pathSig) (PathGen.scalar r)) ≫
        eqToHom (mkPathObj'_eq (pathSig.tgt (PathGen.scalar r))).symm = pathScalar r := by
      change eqToHom rfl ≫ pathScalar r ≫ eqToHom rfl = pathScalar r; simp
    have hM : (eqToHom (pathInterp_obj_mkPathObj' (pathSig.src (PathGen.scalar r))).symm ≫
        pathInterp.map (eqToHom (mkPathObj'_eq (pathSig.src (PathGen.scalar r))) ≫
          toPath.map
            (TauCeti.TensorSignature.FreeMonoidal.coupon (S := pathSig) (PathGen.scalar r)) ≫
          eqToHom (mkPathObj'_eq (pathSig.tgt (PathGen.scalar r))).symm) ≫
        eqToHom (pathInterp_obj_mkPathObj' (pathSig.tgt (PathGen.scalar r)))).toMatrix =
        scalarMatrix r := by
      rw [hEq]
      change (eqToHom rfl ≫ pathInterp.map (pathScalar r) ≫ eqToHom rfl).toMatrix = scalarMatrix r
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      exact pathInterp_scalar r
    rw [hM, hEq]
    change (λ_ pathMode).hom ≫ pathScalar r ≫ (λ_ pathMode).inv =
      (pathEtaN 1 ⊗ₘ (pathDelta ≫ (pathEpsilon ⊗ₘ
        pathScalar (scalarMatrix r (Fin.last 0) (Fin.last 0))))) ≫ pathMuN 1
    have hr : scalarMatrix r (Fin.last 0) (Fin.last 0) = r := by simp [scalarMatrix_apply]
    rw [hr]
    let f : pathMode ⟶ pathObj 1 := pathDelta ≫ (pathEpsilon ⊗ₘ pathScalar r)
    have hc : f = (λ_ pathMode).inv ≫ (𝟙_ Path ◁ pathScalar r) := by
      change pathDelta ≫ (pathEpsilon ⊗ₘ pathScalar r) = _
      calc pathDelta ≫ (pathEpsilon ⊗ₘ pathScalar r)
          = pathDelta ≫ (pathEpsilon ▷ pathMode) ≫ (𝟙_ Path ◁ pathScalar r) := by rw [tensorHom_def]
        _ = (λ_ pathMode).inv ≫ (𝟙_ Path ◁ pathScalar r) := by
            have h := congrArg (· ≫ (λ_ pathMode).inv ≫ (𝟙_ Path ◁ pathScalar r))
              pathDelta_counit_left
            simpa only [Category.assoc, Iso.hom_inv_id_assoc, Category.id_comp] using h
    have hunit : (λ_ (pathObj 1)).inv ≫ (pathEtaN 1 ▷ pathObj 1) ≫ pathMuN 1 = 𝟙 (pathObj 1) :=
      pathMuN_unit_left 1
    have hn : f ≫ (λ_ (pathObj 1)).inv = (λ_ pathMode).inv ≫ (𝟙_ Path ◁ f) :=
      leftUnitor_inv_naturality f
    have h2 : (𝟙_ Path ◁ f) ≫ (pathEtaN 1 ▷ pathObj 1) ≫ pathMuN 1 = (λ_ pathMode).hom ≫ f := by
      have h3 := congrArg ((λ_ pathMode).hom ≫ · ≫ (pathEtaN 1 ▷ pathObj 1) ≫ pathMuN 1) hn
      simpa only [Category.assoc, Iso.hom_inv_id_assoc, hunit, Category.comp_id] using h3.symm
    have hfinal : (λ_ pathMode).hom ≫ pathScalar r ≫ (λ_ pathMode).inv =
        (λ_ pathMode).hom ≫ ((λ_ pathMode).inv ≫ (𝟙_ Path ◁ pathScalar r)) := by
      rw [← leftUnitor_inv_naturality]
    change (λ_ pathMode).hom ≫ pathScalar r ≫ (λ_ pathMode).inv = (pathEtaN 1 ⊗ₘ f) ≫ pathMuN 1
    rw [tensorHom_def', Category.assoc, h2, hc]
    exact hfinal

private lemma toPath_conj_assoc_hom (X Y Z : PathRaw) :
    eqToHom (mkPathObj'_eq ((X ⊗ Y) ⊗ Z).as) ≫ toPath.map (α_ X Y Z).hom ≫
        eqToHom (mkPathObj'_eq (X ⊗ (Y ⊗ Z)).as).symm =
      (α_ (mkPathObj' X.as) (mkPathObj' Y.as) (mkPathObj' Z.as)).hom := by
  exact monoidal_eqToHom_assoc_hom (mkPathObj'_eq X.as) (mkPathObj'_eq Y.as) (mkPathObj'_eq Z.as)

private lemma toPath_conj_assoc_inv (X Y Z : PathRaw) :
    eqToHom (mkPathObj'_eq (X ⊗ (Y ⊗ Z)).as) ≫ toPath.map (α_ X Y Z).inv ≫
        eqToHom (mkPathObj'_eq ((X ⊗ Y) ⊗ Z).as).symm =
      (α_ (mkPathObj' X.as) (mkPathObj' Y.as) (mkPathObj' Z.as)).inv := by
  exact monoidal_eqToHom_assoc_inv (mkPathObj'_eq X.as) (mkPathObj'_eq Y.as) (mkPathObj'_eq Z.as)

private lemma toPath_conj_leftUnitor_hom (X : PathRaw) :
    eqToHom (mkPathObj'_eq (𝟙_ PathRaw ⊗ X).as) ≫ toPath.map (λ_ X).hom ≫
        eqToHom (mkPathObj'_eq X.as).symm =
      (λ_ (mkPathObj' X.as)).hom := by
  exact monoidal_eqToHom_leftUnitor_hom (mkPathObj'_eq X.as)

private lemma toPath_conj_leftUnitor_inv (X : PathRaw) :
    eqToHom (mkPathObj'_eq X.as) ≫ toPath.map (λ_ X).inv ≫
        eqToHom (mkPathObj'_eq (𝟙_ PathRaw ⊗ X).as).symm =
      (λ_ (mkPathObj' X.as)).inv := by
  exact monoidal_eqToHom_leftUnitor_inv (mkPathObj'_eq X.as)

private lemma toPath_conj_rightUnitor_hom (X : PathRaw) :
    eqToHom (mkPathObj'_eq (X ⊗ 𝟙_ PathRaw).as) ≫ toPath.map (ρ_ X).hom ≫
        eqToHom (mkPathObj'_eq X.as).symm =
      (ρ_ (mkPathObj' X.as)).hom := by
  exact monoidal_eqToHom_rightUnitor_hom (mkPathObj'_eq X.as)

private lemma toPath_conj_rightUnitor_inv (X : PathRaw) :
    eqToHom (mkPathObj'_eq X.as) ≫ toPath.map (ρ_ X).inv ≫
        eqToHom (mkPathObj'_eq (X ⊗ 𝟙_ PathRaw).as).symm =
      (ρ_ (mkPathObj' X.as)).inv := by
  exact monoidal_eqToHom_rightUnitor_inv (mkPathObj'_eq X.as)

private lemma toPath_conj_whiskerLeft (X : PathRaw) {Y₁ Y₂ : PathRaw} (f : Y₁ ⟶ Y₂) :
    eqToHom (mkPathObj'_eq (X ⊗ Y₁).as) ≫ toPath.map (X ◁ f) ≫
        eqToHom (mkPathObj'_eq (X ⊗ Y₂).as).symm =
      mkPathObj' X.as ◁ (eqToHom (mkPathObj'_eq Y₁.as) ≫ toPath.map f ≫
        eqToHom (mkPathObj'_eq Y₂.as).symm) := by
  exact monoidal_eqToHom_whiskerLeft (mkPathObj'_eq X.as) (mkPathObj'_eq Y₁.as)
    (mkPathObj'_eq Y₂.as) (toPath.map f)

private lemma toPath_conj_whiskerRight {X₁ X₂ : PathRaw} (f : X₁ ⟶ X₂) (Y : PathRaw) :
    eqToHom (mkPathObj'_eq (X₁ ⊗ Y).as) ≫ toPath.map (f ▷ Y) ≫
        eqToHom (mkPathObj'_eq (X₂ ⊗ Y).as).symm =
      (eqToHom (mkPathObj'_eq X₁.as) ≫ toPath.map f ≫
        eqToHom (mkPathObj'_eq X₂.as).symm) ▷ mkPathObj' Y.as := by
  exact monoidal_eqToHom_whiskerRight (mkPathObj'_eq X₁.as) (mkPathObj'_eq X₂.as)
    (mkPathObj'_eq Y.as) (toPath.map f)

private lemma pathObjIsoAux_natural_assoc_hom (Xf Yf Zf : FreeMonoidalCategory pathSig.Obj) :
    (pathObjIsoAux (.tensor (.tensor Xf Yf) Zf)).inv ≫
        (α_ (mkPathObj' Xf) (mkPathObj' Yf) (mkPathObj' Zf)).hom ≫
        (pathObjIsoAux (.tensor Xf (.tensor Yf Zf))).hom =
      matrixDiag (pathObjSize (.tensor (.tensor Xf Yf) Zf))
        (pathObjSize (.tensor Xf (.tensor Yf Zf)))
        (eqToHom (pathInterp_obj_mkPathObj' (.tensor (.tensor Xf Yf) Zf)).symm ≫
          pathInterp.map (α_ (mkPathObj' Xf) (mkPathObj' Yf) (mkPathObj' Zf)).hom ≫
          eqToHom (pathInterp_obj_mkPathObj' (.tensor Xf (.tensor Yf Zf)))).toMatrix := by
  set a := pathObjSize Xf
  set b := pathObjSize Yf
  set c := pathObjSize Zf
  have hM : (eqToHom (pathInterp_obj_mkPathObj' (.tensor (.tensor Xf Yf) Zf)).symm ≫
      pathInterp.map (α_ (mkPathObj' Xf) (mkPathObj' Yf) (mkPathObj' Zf)).hom ≫
      eqToHom (pathInterp_obj_mkPathObj' (.tensor Xf (.tensor Yf Zf)))).toMatrix =
      reindexMatrix (finAddAssocEquiv a b c) := by
    have h1 : eqToHom (pathInterp_obj_mkPathObj' (.tensor (.tensor Xf Yf) Zf)).symm ≫
        pathInterp.map (α_ (mkPathObj' Xf) (mkPathObj' Yf) (mkPathObj' Zf)).hom ≫
        eqToHom (pathInterp_obj_mkPathObj' (.tensor Xf (.tensor Yf Zf))) =
        (α_ (MatPlus.mk a) (MatPlus.mk b) (MatPlus.mk c)).hom := by
      rw [pathInterp_map_associator_hom]
      exact monoidal_eqToHom_assoc_hom (pathInterp_obj_mkPathObj' Xf).symm
        (pathInterp_obj_mkPathObj' Yf).symm (pathInterp_obj_mkPathObj' Zf).symm
    rw [h1]; rfl
  change _ = matrixDiag ((a + b) + c) (a + (b + c)) _
  rw [hM, matrixDiag_reindex_val (Nat.add_assoc a b c) _ (finAddAssocEquiv_val a b c)]
  set iX := pathObjIsoAux Xf
  set iY := pathObjIsoAux Yf
  set iZ := pathObjIsoAux Zf
  have hinvL : (pathObjIsoAux (.tensor (.tensor Xf Yf) Zf)).inv =
      (pathObjAddIso (a + b) c).inv ≫ ((pathObjAddIso a b).inv ▷ pathObj c) ≫
        ((iX.inv ⊗ₘ iY.inv) ⊗ₘ iZ.inv) := by
    change (pathObjAddIso (a + b) c).inv ≫
        (((pathObjAddIso a b).inv ≫ (iX.inv ⊗ₘ iY.inv)) ⊗ₘ iZ.inv) = _
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  have hhomR : (pathObjIsoAux (.tensor Xf (.tensor Yf Zf))).hom =
      (iX.hom ⊗ₘ (iY.hom ⊗ₘ iZ.hom)) ≫ (pathObj a ◁ (pathObjAddIso b c).hom) ≫
        (pathObjAddIso a (b + c)).hom := by
    change (iX.hom ⊗ₘ ((iY.hom ⊗ₘ iZ.hom) ≫ (pathObjAddIso b c).hom)) ≫
        (pathObjAddIso a (b + c)).hom = _
    rw [← id_tensorHom, ← Category.assoc (iX.hom ⊗ₘ (iY.hom ⊗ₘ iZ.hom)),
      tensorHom_comp_tensorHom, Category.comp_id]
  have hmid : ((iX.inv ⊗ₘ iY.inv) ⊗ₘ iZ.inv) ≫
      (α_ (mkPathObj' Xf) (mkPathObj' Yf) (mkPathObj' Zf)).hom ≫
      (iX.hom ⊗ₘ (iY.hom ⊗ₘ iZ.hom)) = (α_ (pathObj a) (pathObj b) (pathObj c)).hom := by
    rw [← Category.assoc ((iX.inv ⊗ₘ iY.inv) ⊗ₘ iZ.inv), associator_naturality,
      Category.assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      Iso.inv_hom_id, Iso.inv_hom_id, Iso.inv_hom_id, id_tensorHom_id, id_tensorHom_id,
      Category.comp_id]
  have hgoal : ((pathObjAddIso (a + b) c).inv ≫ ((pathObjAddIso a b).inv ▷ pathObj c) ≫
        ((iX.inv ⊗ₘ iY.inv) ⊗ₘ iZ.inv)) ≫
      (α_ (mkPathObj' Xf) (mkPathObj' Yf) (mkPathObj' Zf)).hom ≫
      ((iX.hom ⊗ₘ (iY.hom ⊗ₘ iZ.hom)) ≫ (pathObj a ◁ (pathObjAddIso b c).hom) ≫
        (pathObjAddIso a (b + c)).hom) = eqToHom (congrArg pathObj (Nat.add_assoc a b c)) := by
    simp only [Category.assoc]
    rw [← Category.assoc (α_ (mkPathObj' Xf) _ _).hom,
      ← Category.assoc ((iX.inv ⊗ₘ iY.inv) ⊗ₘ iZ.inv), hmid,
      pathObjAddIso_assoc a b c, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight,
      Category.id_comp, Iso.inv_hom_id_assoc]
  rw [hinvL, hhomR]
  exact hgoal

private lemma pathObjIsoAux_natural_leftUnitor_hom (Xf : FreeMonoidalCategory pathSig.Obj) :
    (pathObjIsoAux (.tensor .unit Xf)).inv ≫ (λ_ (mkPathObj' Xf)).hom ≫
        (pathObjIsoAux Xf).hom =
      matrixDiag (pathObjSize (.tensor .unit Xf)) (pathObjSize Xf)
        (eqToHom (pathInterp_obj_mkPathObj' (.tensor .unit Xf)).symm ≫
          pathInterp.map (λ_ (mkPathObj' Xf)).hom ≫
          eqToHom (pathInterp_obj_mkPathObj' Xf)).toMatrix := by
  set a := pathObjSize Xf
  have hM : (eqToHom (pathInterp_obj_mkPathObj' (.tensor .unit Xf)).symm ≫
      pathInterp.map (λ_ (mkPathObj' Xf)).hom ≫
      eqToHom (pathInterp_obj_mkPathObj' Xf)).toMatrix =
      reindexMatrix (finZeroAddEquiv a) := by
    have h1 : eqToHom (pathInterp_obj_mkPathObj' (.tensor .unit Xf)).symm ≫
        pathInterp.map (λ_ (mkPathObj' Xf)).hom ≫
        eqToHom (pathInterp_obj_mkPathObj' Xf) = (λ_ (MatPlus.mk a)).hom := by
      rw [pathInterp_map_leftUnitor_hom]
      exact monoidal_eqToHom_leftUnitor_hom (pathInterp_obj_mkPathObj' Xf).symm
    rw [h1]; rfl
  change _ = matrixDiag (0 + a) a _
  rw [hM, matrixDiag_reindex_val (Nat.zero_add a) _ (finZeroAddEquiv_val a)]
  set iX := pathObjIsoAux Xf
  have hmid : (𝟙 (𝟙_ Path) ⊗ₘ iX.inv) ≫ (λ_ (mkPathObj' Xf)).hom ≫ iX.hom =
      (λ_ (pathObj a)).hom := by
    rw [id_tensorHom, leftUnitor_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
  have hsplit : (pathObjIsoAux (.tensor .unit Xf)).inv ≫ (λ_ (mkPathObj' Xf)).hom ≫ iX.hom =
      (pathObjAddIso 0 a).inv ≫ (λ_ (pathObj a)).hom := by
    change ((pathObjAddIso 0 a).inv ≫ (𝟙 (𝟙_ Path) ⊗ₘ iX.inv)) ≫
        (λ_ (mkPathObj' Xf)).hom ≫ iX.hom = _
    rw [Category.assoc]
    exact congrArg ((pathObjAddIso 0 a).inv ≫ ·) hmid
  rw [hsplit]
  let gi : pathObj (0 + a) ⟶ 𝟙_ Path ⊗ pathObj a := (pathObjAddIso 0 a).inv
  let g : 𝟙_ Path ⊗ pathObj a ⟶ pathObj (0 + a) := (pathObjAddIso 0 a).hom
  have hgi : gi ≫ g = 𝟙 (pathObj (0 + a)) := (pathObjAddIso 0 a).inv_hom_id
  have hl : g = (λ_ (pathObj a)).hom ≫ eqToHom (congrArg pathObj (Nat.zero_add a).symm) :=
    pathObjAddIso_zero_left a
  have h1 : (λ_ (pathObj a)).hom = g ≫ eqToHom (congrArg pathObj (Nat.zero_add a)) := by
    rw [hl, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  exact (congrArg (gi ≫ ·) h1).trans (by rw [← Category.assoc, hgi, Category.id_comp])

private lemma pathObjIsoAux_natural_rightUnitor_hom (Xf : FreeMonoidalCategory pathSig.Obj) :
    (pathObjIsoAux (.tensor Xf .unit)).inv ≫ (ρ_ (mkPathObj' Xf)).hom ≫
        (pathObjIsoAux Xf).hom =
      matrixDiag (pathObjSize (.tensor Xf .unit)) (pathObjSize Xf)
        (eqToHom (pathInterp_obj_mkPathObj' (.tensor Xf .unit)).symm ≫
          pathInterp.map (ρ_ (mkPathObj' Xf)).hom ≫
          eqToHom (pathInterp_obj_mkPathObj' Xf)).toMatrix := by
  set a := pathObjSize Xf
  have hM : (eqToHom (pathInterp_obj_mkPathObj' (.tensor Xf .unit)).symm ≫
      pathInterp.map (ρ_ (mkPathObj' Xf)).hom ≫
      eqToHom (pathInterp_obj_mkPathObj' Xf)).toMatrix = (1 : Matrix (Fin a) (Fin a) ℂ) := by
    have h1 : eqToHom (pathInterp_obj_mkPathObj' (.tensor Xf .unit)).symm ≫
        pathInterp.map (ρ_ (mkPathObj' Xf)).hom ≫
        eqToHom (pathInterp_obj_mkPathObj' Xf) = (ρ_ (MatPlus.mk a)).hom := by
      rw [pathInterp_map_rightUnitor_hom]
      exact monoidal_eqToHom_rightUnitor_hom (pathInterp_obj_mkPathObj' Xf).symm
    rw [h1]; rfl
  change _ = matrixDiag a a _
  rw [hM, matrixDiag_one]
  set iX := pathObjIsoAux Xf
  change ((ρ_ (pathObj a)).inv ≫ (iX.inv ⊗ₘ 𝟙 (𝟙_ Path))) ≫
      (ρ_ (mkPathObj' Xf)).hom ≫ iX.hom = 𝟙 (pathObj a)
  rw [Category.assoc, tensorHom_id, rightUnitor_naturality_assoc, Iso.inv_hom_id,
    Category.comp_id, Iso.inv_hom_id]

private lemma pathObjIsoAux_natural_raw {X Y : PathRaw} (f : X ⟶ Y) :
    (pathObjIsoAux X.as).inv ≫
        (eqToHom (mkPathObj'_eq X.as) ≫ toPath.map f ≫ eqToHom (mkPathObj'_eq Y.as).symm) ≫
        (pathObjIsoAux Y.as).hom =
      matrixDiag (pathObjSize X.as) (pathObjSize Y.as)
        (eqToHom (pathInterp_obj_mkPathObj' X.as).symm ≫
          pathInterp.map (eqToHom (mkPathObj'_eq X.as) ≫ toPath.map f ≫
            eqToHom (mkPathObj'_eq Y.as).symm) ≫
          eqToHom (pathInterp_obj_mkPathObj' Y.as)).toMatrix := by
  refine TauCeti.TensorSignature.FreeMonoidal.Hom.inductionOn f
    (motive := fun {X Y} f ↦
      (pathObjIsoAux X.as).inv ≫
          (eqToHom (mkPathObj'_eq X.as) ≫ toPath.map f ≫ eqToHom (mkPathObj'_eq Y.as).symm) ≫
          (pathObjIsoAux Y.as).hom =
        matrixDiag (pathObjSize X.as) (pathObjSize Y.as)
          (eqToHom (pathInterp_obj_mkPathObj' X.as).symm ≫
            pathInterp.map (eqToHom (mkPathObj'_eq X.as) ≫ toPath.map f ≫
              eqToHom (mkPathObj'_eq Y.as).symm) ≫
            eqToHom (pathInterp_obj_mkPathObj' Y.as)).toMatrix)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro X
    simp only [CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl,
      Iso.inv_hom_id]
    exact (matrixDiag_one (pathObjSize X.as)).symm
  · intro X Y Z
    rw [toPath_conj_assoc_hom]
    exact pathObjIsoAux_natural_assoc_hom X.as Y.as Z.as
  · intro X Y Z
    rw [toPath_conj_assoc_inv]
    exact @pathObjIsoAux_natural_iso (.tensor (.tensor X.as Y.as) Z.as)
      (.tensor X.as (.tensor Y.as Z.as))
      (α_ (mkPathObj' X.as) (mkPathObj' Y.as) (mkPathObj' Z.as))
      (pathObjIsoAux_natural_assoc_hom X.as Y.as Z.as)
  · intro X
    rw [toPath_conj_leftUnitor_hom]
    exact pathObjIsoAux_natural_leftUnitor_hom X.as
  · intro X
    rw [toPath_conj_leftUnitor_inv]
    exact @pathObjIsoAux_natural_iso (.tensor .unit X.as) X.as (λ_ (mkPathObj' X.as))
      (pathObjIsoAux_natural_leftUnitor_hom X.as)
  · intro X
    rw [toPath_conj_rightUnitor_hom]
    exact pathObjIsoAux_natural_rightUnitor_hom X.as
  · intro X
    rw [toPath_conj_rightUnitor_inv]
    exact @pathObjIsoAux_natural_iso (.tensor X.as .unit) X.as (ρ_ (mkPathObj' X.as))
      (pathObjIsoAux_natural_rightUnitor_hom X.as)
  · intro g
    exact pathObjIsoAux_natural_coupon g
  · intro X Y Z f g ihf ihg
    set f' := eqToHom (mkPathObj'_eq X.as) ≫ toPath.map f ≫ eqToHom (mkPathObj'_eq Y.as).symm
    set g' := eqToHom (mkPathObj'_eq Y.as) ≫ toPath.map g ≫ eqToHom (mkPathObj'_eq Z.as).symm
    have hfg : eqToHom (mkPathObj'_eq X.as) ≫ toPath.map (f ≫ g) ≫
        eqToHom (mkPathObj'_eq Z.as).symm = f' ≫ g' := by
      dsimp only [f', g']
      simp only [CategoryTheory.Functor.map_comp, Category.assoc, eqToHom_trans_assoc,
        eqToHom_refl, Category.id_comp]
    rw [hfg]
    have hM : (eqToHom (pathInterp_obj_mkPathObj' X.as).symm ≫ pathInterp.map (f' ≫ g') ≫
        eqToHom (pathInterp_obj_mkPathObj' Z.as)).toMatrix =
        (eqToHom (pathInterp_obj_mkPathObj' X.as).symm ≫ pathInterp.map f' ≫
          eqToHom (pathInterp_obj_mkPathObj' Y.as)).toMatrix *
        (eqToHom (pathInterp_obj_mkPathObj' Y.as).symm ≫ pathInterp.map g' ≫
          eqToHom (pathInterp_obj_mkPathObj' Z.as)).toMatrix := by
      have hcomp : eqToHom (pathInterp_obj_mkPathObj' X.as).symm ≫ pathInterp.map (f' ≫ g') ≫
          eqToHom (pathInterp_obj_mkPathObj' Z.as) =
          (eqToHom (pathInterp_obj_mkPathObj' X.as).symm ≫ pathInterp.map f' ≫
            eqToHom (pathInterp_obj_mkPathObj' Y.as)) ≫
          (eqToHom (pathInterp_obj_mkPathObj' Y.as).symm ≫ pathInterp.map g' ≫
            eqToHom (pathInterp_obj_mkPathObj' Z.as)) := by
        simp only [CategoryTheory.Functor.map_comp, Category.assoc, eqToHom_trans_assoc,
          eqToHom_refl, Category.id_comp]
      exact congrArg MatPlusHom.toMatrix hcomp
    rw [hM, ← matrixDiag_comp, ← ihf, ← ihg]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  · intro X Y₁ Y₂ f ihf
    rw [toPath_conj_whiskerLeft]
    set f' := eqToHom (mkPathObj'_eq Y₁.as) ≫ toPath.map f ≫ eqToHom (mkPathObj'_eq Y₂.as).symm
    set M := (eqToHom (pathInterp_obj_mkPathObj' Y₁.as).symm ≫ pathInterp.map f' ≫
        eqToHom (pathInterp_obj_mkPathObj' Y₂.as)).toMatrix
    have hM : (eqToHom (pathInterp_obj_mkPathObj' (.tensor X.as Y₁.as)).symm ≫
        pathInterp.map (mkPathObj' X.as ◁ f') ≫
        eqToHom (pathInterp_obj_mkPathObj' (.tensor X.as Y₂.as))).toMatrix =
        blockDiag (1 : Matrix (Fin (pathObjSize X.as)) (Fin (pathObjSize X.as)) ℂ) M := by
      have h1 : eqToHom (pathInterp_obj_mkPathObj' (.tensor X.as Y₁.as)).symm ≫
          pathInterp.map (mkPathObj' X.as ◁ f') ≫
          eqToHom (pathInterp_obj_mkPathObj' (.tensor X.as Y₂.as)) =
          MatPlus.mk (pathObjSize X.as) ◁
            (eqToHom (pathInterp_obj_mkPathObj' Y₁.as).symm ≫ pathInterp.map f' ≫
              eqToHom (pathInterp_obj_mkPathObj' Y₂.as)) := by
        rw [pathInterp_map_whiskerLeft]
        exact monoidal_eqToHom_whiskerLeft (pathInterp_obj_mkPathObj' X.as).symm
          (pathInterp_obj_mkPathObj' Y₁.as).symm (pathInterp_obj_mkPathObj' Y₂.as).symm
          (pathInterp.map f')
      exact congrArg MatPlusHom.toMatrix h1
    set a := pathObjSize X.as
    set b := pathObjSize Y₁.as
    set c := pathObjSize Y₂.as
    change _ = matrixDiag (a + b) (a + c) _
    rw [hM, ← matrixDiag_blockDiag, matrixDiag_one, ← ihf]
    set iX := pathObjIsoAux X.as
    set iY₁ := pathObjIsoAux Y₁.as
    set iY₂ := pathObjIsoAux Y₂.as
    change ((pathObjAddIso a b).inv ≫ (iX.inv ⊗ₘ iY₁.inv)) ≫ (mkPathObj' X.as ◁ f') ≫
        ((iX.hom ⊗ₘ iY₂.hom) ≫ (pathObjAddIso a c).hom) =
      (pathObjAddIso a b).inv ≫ (𝟙 (pathObj a) ⊗ₘ (iY₁.inv ≫ f' ≫ iY₂.hom)) ≫
        (pathObjAddIso a c).hom
    simp only [Category.assoc, ← id_tensorHom]
    rw [← Category.assoc (iX.inv ⊗ₘ iY₁.inv), tensorHom_comp_tensorHom,
      ← Category.assoc _ (iX.hom ⊗ₘ iY₂.hom), tensorHom_comp_tensorHom,
      Category.comp_id, Iso.inv_hom_id, Category.assoc]
  · intro X₁ X₂ f Y ihf
    rw [toPath_conj_whiskerRight]
    set f' := eqToHom (mkPathObj'_eq X₁.as) ≫ toPath.map f ≫ eqToHom (mkPathObj'_eq X₂.as).symm
    set M := (eqToHom (pathInterp_obj_mkPathObj' X₁.as).symm ≫ pathInterp.map f' ≫
        eqToHom (pathInterp_obj_mkPathObj' X₂.as)).toMatrix
    have hM : (eqToHom (pathInterp_obj_mkPathObj' (.tensor X₁.as Y.as)).symm ≫
        pathInterp.map (f' ▷ mkPathObj' Y.as) ≫
        eqToHom (pathInterp_obj_mkPathObj' (.tensor X₂.as Y.as))).toMatrix =
        blockDiag M (1 : Matrix (Fin (pathObjSize Y.as)) (Fin (pathObjSize Y.as)) ℂ) := by
      have h1 : eqToHom (pathInterp_obj_mkPathObj' (.tensor X₁.as Y.as)).symm ≫
          pathInterp.map (f' ▷ mkPathObj' Y.as) ≫
          eqToHom (pathInterp_obj_mkPathObj' (.tensor X₂.as Y.as)) =
          (eqToHom (pathInterp_obj_mkPathObj' X₁.as).symm ≫ pathInterp.map f' ≫
              eqToHom (pathInterp_obj_mkPathObj' X₂.as)) ▷ MatPlus.mk (pathObjSize Y.as) := by
        rw [pathInterp_map_whiskerRight]
        exact monoidal_eqToHom_whiskerRight (pathInterp_obj_mkPathObj' X₁.as).symm
          (pathInterp_obj_mkPathObj' X₂.as).symm (pathInterp_obj_mkPathObj' Y.as).symm
          (pathInterp.map f')
      exact congrArg MatPlusHom.toMatrix h1
    set a := pathObjSize X₁.as
    set b := pathObjSize X₂.as
    set c := pathObjSize Y.as
    change _ = matrixDiag (a + c) (b + c) _
    rw [hM, ← matrixDiag_blockDiag, matrixDiag_one, ← ihf]
    set iX₁ := pathObjIsoAux X₁.as
    set iX₂ := pathObjIsoAux X₂.as
    set iY := pathObjIsoAux Y.as
    change ((pathObjAddIso a c).inv ≫ (iX₁.inv ⊗ₘ iY.inv)) ≫ (f' ▷ mkPathObj' Y.as) ≫
        ((iX₂.hom ⊗ₘ iY.hom) ≫ (pathObjAddIso b c).hom) =
      (pathObjAddIso a c).inv ≫ ((iX₁.inv ≫ f' ≫ iX₂.hom) ⊗ₘ 𝟙 (pathObj c)) ≫
        (pathObjAddIso b c).hom
    simp only [Category.assoc, ← tensorHom_id]
    rw [← Category.assoc (iX₁.inv ⊗ₘ iY.inv), tensorHom_comp_tensorHom,
      ← Category.assoc _ (iX₂.hom ⊗ₘ iY.hom), tensorHom_comp_tensorHom,
      Category.comp_id, Iso.inv_hom_id, Category.assoc]

private lemma matPlus_eqToHom_conj_toMatrix {A A' B B' : MatPlus} (hA : A = A') (hB : B = B')
    (f : A ⟶ B) :
    (eqToHom hA.symm ≫ f ≫ eqToHom hB).toMatrix =
      f.toMatrix.submatrix (Fin.cast (congrArg MatPlus.size hA).symm)
        (Fin.cast (congrArg MatPlus.size hB).symm) := by
  subst hA hB; simp

private lemma matrixDiag_submatrix_cast {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    (M : Matrix (Fin m₂) (Fin n₂) ℂ) :
    eqToHom (congrArg pathObj hm).symm ≫
        matrixDiag m₁ n₁ (M.submatrix (Fin.cast hm) (Fin.cast hn)) ≫
        eqToHom (congrArg pathObj hn) =
      matrixDiag m₂ n₂ M := by
  subst hm hn; simp

/-- Normal-form theorem for `Path` (`main.tex:330-356`): every morphism `f : X ⟶ Y` in `Path`,
conjugated by `pathObjIso`, equals the bipartite normal form `matrixDiag` of its matrix
interpretation `(pathInterp.map f).toMatrix`. -/
theorem path_normal_form {X Y : Path} (f : X ⟶ Y) :
    (pathObjIso X).inv ≫ f ≫ (pathObjIso Y).hom =
      matrixDiag (pathInterp.obj X).size (pathInterp.obj Y).size (pathInterp.map f).toMatrix := by
  induction f using Quot.inductionOn with
  | h fraw =>
    change (pathObjIso X).inv ≫ toPath.map fraw ≫ (pathObjIso Y).hom =
      matrixDiag (pathInterp.obj X).size (pathInterp.obj Y).size
        (pathInterp.map (toPath.map fraw)).toMatrix
    have hraw := pathObjIsoAux_natural_raw fraw
    have hX : mkPathObj' X.as.as = X := mkPathObj'_path X
    have hY : mkPathObj' Y.as.as = Y := mkPathObj'_path Y
    have hsX : pathObjSize X.as.as = (pathInterp.obj X).size := by
      have h := pathInterp_obj_mkPathObj' X.as.as
      rw [hX] at h
      exact congrArg MatPlus.size h.symm
    have hsY : pathObjSize Y.as.as = (pathInterp.obj Y).size := by
      have h := pathInterp_obj_mkPathObj' Y.as.as
      rw [hY] at h
      exact congrArg MatPlus.size h.symm
    unfold pathObjIso
    dsimp only [Iso.trans_inv, Iso.trans_hom]
    simp only [Category.assoc]
    have h1 : eqToHom (congrArg pathObj hsX).symm ≫
        matrixDiag (pathObjSize X.as.as) (pathObjSize Y.as.as)
          (eqToHom (pathInterp_obj_mkPathObj' X.as.as).symm ≫
            pathInterp.map (eqToHom (mkPathObj'_eq X.as.as) ≫ toPath.map fraw ≫
              eqToHom (mkPathObj'_eq Y.as.as).symm) ≫
            eqToHom (pathInterp_obj_mkPathObj' Y.as.as)).toMatrix ≫
        eqToHom (congrArg pathObj hsY) =
        matrixDiag (pathInterp.obj X).size (pathInterp.obj Y).size
          (pathInterp.map (toPath.map fraw)).toMatrix := by
      have hEqX : eqToHom (mkPathObj'_eq X.as.as) = eqToHom hX := rfl
      have hEqY : eqToHom (mkPathObj'_eq Y.as.as).symm = eqToHom hY.symm := rfl
      rw [hEqX, hEqY]
      have hPX : pathInterp.obj X = MatPlus.mk (pathObjSize X.as.as) := by
        nth_rw 1 [← hX]; exact pathInterp_obj_mkPathObj' X.as.as
      have hPY : pathInterp.obj Y = MatPlus.mk (pathObjSize Y.as.as) := by
        nth_rw 1 [← hY]; exact pathInterp_obj_mkPathObj' Y.as.as
      have hm : eqToHom (pathInterp_obj_mkPathObj' X.as.as).symm ≫
          pathInterp.map (eqToHom hX ≫ toPath.map fraw ≫ eqToHom hY.symm) ≫
          eqToHom (pathInterp_obj_mkPathObj' Y.as.as) =
          eqToHom hPX.symm ≫ pathInterp.map (toPath.map fraw) ≫ eqToHom hPY := by
        simp only [CategoryTheory.Functor.map_comp, eqToHom_map, Category.assoc,
          eqToHom_trans_assoc, eqToHom_trans]
      have hmat : (eqToHom (pathInterp_obj_mkPathObj' X.as.as).symm ≫
          pathInterp.map (eqToHom hX ≫ toPath.map fraw ≫ eqToHom hY.symm) ≫
          eqToHom (pathInterp_obj_mkPathObj' Y.as.as)).toMatrix =
          (pathInterp.map (toPath.map fraw)).toMatrix.submatrix
            (Fin.cast hsX) (Fin.cast hsY) := by
        rw [hm, matPlus_eqToHom_conj_toMatrix hPX hPY]
      rw [hmat]
      exact matrixDiag_submatrix_cast hsX hsY (pathInterp.map (toPath.map fraw)).toMatrix
    calc eqToHom (congrArg pathObj hsX).symm ≫ (pathObjIsoAux X.as.as).inv ≫
            eqToHom hX ≫ toPath.map fraw ≫ eqToHom hY.symm ≫
            (pathObjIsoAux Y.as.as).hom ≫ eqToHom (congrArg pathObj hsY)
        = eqToHom (congrArg pathObj hsX).symm ≫
            ((pathObjIsoAux X.as.as).inv ≫
              (eqToHom (mkPathObj'_eq X.as.as) ≫ toPath.map fraw ≫
                eqToHom (mkPathObj'_eq Y.as.as).symm) ≫
              (pathObjIsoAux Y.as.as).hom) ≫
            eqToHom (congrArg pathObj hsY) := by
          simp only [Category.assoc]
      _ = eqToHom (congrArg pathObj hsX).symm ≫
            matrixDiag (pathObjSize X.as.as) (pathObjSize Y.as.as)
              (eqToHom (pathInterp_obj_mkPathObj' X.as.as).symm ≫
                pathInterp.map (eqToHom (mkPathObj'_eq X.as.as) ≫ toPath.map fraw ≫
                  eqToHom (mkPathObj'_eq Y.as.as).symm) ≫
                eqToHom (pathInterp_obj_mkPathObj' Y.as.as)).toMatrix ≫
            eqToHom (congrArg pathObj hsY) := by
          rw [hraw]
      _ = matrixDiag (pathInterp.obj X).size (pathInterp.obj Y).size
            (pathInterp.map (toPath.map fraw)).toMatrix := h1

/-! ### Proposition 2.4: Monoidal Equivalence $\mathbf{Path} \simeq \mathbf{Mat}_\oplus$ -/

/-- Quasi-inverse functor $\mathbf{Mat}_\oplus \to \mathbf{Path}$ sending an $m \times k$ matrix
$M$ to its bipartite normal form `matrixDiag m k M`. -/
@[expose] def matPlusToPath : MatPlus ⥤ Path where
  obj X := pathObj X.size
  map {X Y} f := matrixDiag X.size Y.size f.toMatrix
  map_id X := matrixDiag_one X.size
  map_comp {X Y Z} f g := (matrixDiag_comp X.size Y.size Z.size f.toMatrix g.toMatrix).symm

/-- Monoidal structure on `matPlusToPath : MatPlus ⥤ Path`, witnessed by `pathObjAddIso`. -/
instance instMonoidalMatPlusToPath : matPlusToPath.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl (𝟙_ Path)
      μIso := fun X Y ↦ pathObjAddIso X.size Y.size
      μIso_hom_natural_left := fun {X₁ X₂} f Y ↦ by
        change (matrixDiag X₁.size X₂.size f.toMatrix ▷ pathObj Y.size) ≫
            (pathObjAddIso X₂.size Y.size).hom =
          (pathObjAddIso X₁.size Y.size).hom ≫
            matrixDiag (X₁.size + Y.size) (X₂.size + Y.size) (blockDiag f.toMatrix 1)
        rw [← tensorHom_id, ← matrixDiag_one Y.size]
        have h := matrixDiag_blockDiag X₁.size X₂.size Y.size Y.size f.toMatrix 1
        have h' := congrArg ((pathObjAddIso X₁.size Y.size).hom ≫ ·) h
        simpa only [Category.assoc, Iso.hom_inv_id_assoc] using h'
      μIso_hom_natural_right := fun {Y₁ Y₂} X g ↦ by
        change (pathObj X.size ◁ matrixDiag Y₁.size Y₂.size g.toMatrix) ≫
            (pathObjAddIso X.size Y₂.size).hom =
          (pathObjAddIso X.size Y₁.size).hom ≫
            matrixDiag (X.size + Y₁.size) (X.size + Y₂.size) (blockDiag 1 g.toMatrix)
        rw [← id_tensorHom, ← matrixDiag_one X.size]
        have h := matrixDiag_blockDiag X.size X.size Y₁.size Y₂.size 1 g.toMatrix
        have h' := congrArg ((pathObjAddIso X.size Y₁.size).hom ≫ ·) h
        simpa only [Category.assoc, Iso.hom_inv_id_assoc] using h'
      associativity := fun X Y Z ↦ by
        change (pathObjAddIso X.size Y.size).hom ▷ pathObj Z.size ≫
            (pathObjAddIso (X.size + Y.size) Z.size).hom ≫
            matrixDiag ((X.size + Y.size) + Z.size) (X.size + (Y.size + Z.size))
              (reindexMatrix (finAddAssocEquiv X.size Y.size Z.size)) =
          (α_ (pathObj X.size) (pathObj Y.size) (pathObj Z.size)).hom ≫
            pathObj X.size ◁ (pathObjAddIso Y.size Z.size).hom ≫
            (pathObjAddIso X.size (Y.size + Z.size)).hom
        rw [matrixDiag_reindex_val (Nat.add_assoc X.size Y.size Z.size) _
          (finAddAssocEquiv_val _ _ _), pathObjAddIso_assoc]
      left_unitality := fun X ↦ by
        change (λ_ (pathObj X.size)).hom =
          (𝟙 (𝟙_ Path) ▷ pathObj X.size) ≫ (pathObjAddIso 0 X.size).hom ≫
            matrixDiag (0 + X.size) X.size (reindexMatrix (finZeroAddEquiv X.size))
        rw [id_whiskerRight, Category.id_comp,
          matrixDiag_reindex_val (Nat.zero_add X.size) _ (finZeroAddEquiv_val X.size),
          pathObjAddIso_zero_left, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      right_unitality := fun X ↦ by
        change (ρ_ (pathObj X.size)).hom =
          (pathObj X.size ◁ 𝟙 (𝟙_ Path)) ≫ (ρ_ (pathObj X.size)).hom ≫
            matrixDiag X.size X.size 1
        rw [whiskerLeft_id, Category.id_comp, matrixDiag_one, Category.comp_id] }

/-- Proposition 2.4 (Completeness, `main.tex:328-356`): the classical interpretation
$\mathcal{C} : \mathbf{Path} \to \mathbf{Mat}_\oplus$ is an equivalence of categories
$\mathbf{Path} \simeq \mathbf{Mat}_\oplus$ (together with the strong monoidal structures
`instMonoidalPathInterp` and `instMonoidalMatPlusToPath`). -/
@[expose] def pathEquivMatPlus : Path ≌ MatPlus :=
  CategoryTheory.Equivalence.mk pathInterp matPlusToPath
    (NatIso.ofComponents (fun X ↦ pathObjIso X) (fun {X Y} f ↦ by
      change f ≫ (pathObjIso Y).hom =
        (pathObjIso X).hom ≫ matrixDiag (pathInterp.obj X).size (pathInterp.obj Y).size
          (pathInterp.map f).toMatrix
      have h := congrArg ((pathObjIso X).hom ≫ ·) (path_normal_form f)
      simpa only [Category.assoc, Iso.hom_inv_id_assoc] using h))
    (NatIso.ofComponents (fun X ↦ eqToIso (pathInterp_obj_pathObj X.size)) (fun {X Y} f ↦ by
      cases f with | mk M =>
      change pathInterp.map (matrixDiag X.size Y.size M) ≫
          eqToHom (pathInterp_obj_pathObj Y.size) =
        eqToHom (pathInterp_obj_pathObj X.size) ≫ (⟨M⟩ : MatPlus.mk X.size ⟶ MatPlus.mk Y.size)
      have h := congrArg (eqToHom (pathInterp_obj_pathObj X.size) ≫ ·)
        (pathInterp_matrixDiag X.size Y.size M)
      simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] using h))

/-- `pathInterp : Path ⥤ MatPlus` is full (every matrix is realized by a `Path` diagram). -/
instance pathInterp_full : pathInterp.Full :=
  pathEquivMatPlus.isEquivalence_functor.full

/-- `pathInterp : Path ⥤ MatPlus` is faithful (completeness of the `Path` axioms: two diagrams with
equal matrix semantics are provably equal in `Path`). -/
instance pathInterp_faithful : pathInterp.Faithful :=
  pathEquivMatPlus.isEquivalence_functor.faithful

/-- `pathInterp : Path ⥤ MatPlus` is essentially surjective. -/
instance pathInterp_essSurj : pathInterp.EssSurj :=
  pathEquivMatPlus.isEquivalence_functor.essSurj

/-- Concrete normal-form example from `main.tex:338-341`: splitting a mode along two parallel
unit-weight paths and merging them yields scalar multiplication by $2$. -/
theorem path_normal_form_parallel_example :
    pathDelta ≫ (pathScalar 1 ⊗ₘ pathScalar 1) ≫ pathMu = pathScalar 2 := by
  apply pathInterp_faithful.map_injective
  apply MatPlus.hom_ext
  have hδ : (pathInterp.map pathDelta : MatPlus.mk 1 ⟶ MatPlus.mk 1 ⊗ MatPlus.mk 1) =
      ⟨deltaMatrix⟩ := MatPlus.hom_ext pathInterp_delta
  have hs : (pathInterp.map (pathScalar 1) : MatPlus.mk 1 ⟶ MatPlus.mk 1) =
      ⟨scalarMatrix 1⟩ := MatPlus.hom_ext (pathInterp_scalar 1)
  have hμ : (pathInterp.map pathMu : MatPlus.mk 1 ⊗ MatPlus.mk 1 ⟶ MatPlus.mk 1) =
      ⟨muMatrix⟩ := MatPlus.hom_ext pathInterp_mu
  have hfull : (pathInterp.map (pathDelta ≫ (pathScalar 1 ⊗ₘ pathScalar 1) ≫ pathMu) :
        MatPlus.mk 1 ⟶ MatPlus.mk 1) =
      (⟨deltaMatrix⟩ : MatPlus.mk 1 ⟶ MatPlus.mk 1 ⊗ MatPlus.mk 1) ≫
        (((⟨scalarMatrix 1⟩ : MatPlus.mk 1 ⟶ MatPlus.mk 1) ⊗ₘ
          (⟨scalarMatrix 1⟩ : MatPlus.mk 1 ⟶ MatPlus.mk 1)) ≫
        (⟨muMatrix⟩ : MatPlus.mk 1 ⊗ MatPlus.mk 1 ⟶ MatPlus.mk 1)) :=
    (CategoryTheory.Functor.map_comp pathInterp _ _).trans
      ((congrArg (_ ≫ ·) ((CategoryTheory.Functor.map_comp pathInterp _ _).trans
        (congrArg (· ≫ _) (pathInterp_map_tensorHom _ _)))).trans
      (congrArg₂ (· ≫ ·) hδ (congrArg₂ (· ≫ ·) (congrArg₂ (· ⊗ₘ ·) hs hs) hμ)))
  rw [congrArg MatPlusHom.toMatrix hfull, pathInterp_scalar]
  ext i j; fin_cases i; fin_cases j
  change (deltaMatrix * (blockDiag (scalarMatrix 1) (scalarMatrix 1) * muMatrix)) 0 0 =
    scalarMatrix 2 0 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, deltaMatrix_apply, one_mul, muMatrix_apply,
    mul_one, scalarMatrix_apply]
  have hsum (x : Fin 2) :
      ∑ y : Fin 2, blockDiag (scalarMatrix 1) (scalarMatrix 1) x y =
        blockDiag (scalarMatrix 1) (scalarMatrix 1) x 0 +
          blockDiag (scalarMatrix 1) (scalarMatrix 1) x 1 := Fin.sum_univ_two _
  rw [hsum 0, hsum 1]
  change (blockDiag (scalarMatrix 1) (scalarMatrix 1) (Fin.castAdd 1 0) (Fin.castAdd 1 0) +
      blockDiag (scalarMatrix 1) (scalarMatrix 1) (Fin.castAdd 1 0) (Fin.natAdd 1 0)) +
    (blockDiag (scalarMatrix 1) (scalarMatrix 1) (Fin.natAdd 1 0) (Fin.castAdd 1 0) +
      blockDiag (scalarMatrix 1) (scalarMatrix 1) (Fin.natAdd 1 0) (Fin.natAdd 1 0)) = 2
  rw [blockDiag_castAdd_castAdd, blockDiag_castAdd_natAdd, blockDiag_natAdd_castAdd,
    blockDiag_natAdd_natAdd]
  simp only [scalarMatrix_apply]; norm_num

end Papers.arxiv_2204_12985



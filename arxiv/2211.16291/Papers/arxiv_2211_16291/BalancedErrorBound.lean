module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaolin Ren, Yang Zheng, Maryam Fazel, Na
   Li, "On Controller Reduction in Linear Quadratic Gaussian Control with Performance Bounds",
   arXiv:2211.16291 (v1), https://arxiv.org/abs/2211.16291. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16291.BalancedBlockReduction

import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Enns–Glover `H_∞` Error Bound for Balanced Truncation (`arxiv.tex` Lemma 4)

This module proves the Enns–Glover `H_∞` error bound
`‖P - P_r‖_{H_∞} ≤ 2 * trace(Σ₂)` for balanced truncation of an asymptotically stable
minimal realization when the retained and truncated Hankel singular values `Σ₁` and `Σ₂` share
no eigenvalues (`arxiv.tex` Section 4.1, Lemma 4, equation (19)).

## Main declarations

- `balanced_truncation_hInfNorm_le`: `‖P - P_r‖_{H_∞} ≤ 2 * trace(Σ₂)` for strictly proper `P`.
- `lemma_truncated_distinct_evals_assumption`: full `arxiv.tex` Lemma 4 with feedthrough `D`,
  giving Hurwitz stability of both `A₁₁` and `A₂₂` together with `‖P - P_r‖_{H_∞} ≤ 2 * trace(Σ₂)`.
-/

@[expose] public section

noncomputable section

open Complex Matrix Polynomial
open scoped Matrix

namespace Papers.arxiv_2211_16291

/-! ### Induction on Distinct Truncated Singular Values and Lemma 4 -/

section BalancedErrorInduction

private lemma fromBlocks_transpose_add'' {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (A₁₁ : Matrix n₁ n₁ ℝ) (A₁₂ : Matrix n₁ n₂ ℝ)
    (A₂₁ : Matrix n₂ n₁ ℝ) (A₂₂ : Matrix n₂ n₂ ℝ) (σ₁ : n₁ → ℝ) (σ₂ : n₂ → ℝ) :
    Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ *
        Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0 (Matrix.diagonal σ₂) +
        Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0 (Matrix.diagonal σ₂) *
          (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)ᵀ =
      Matrix.fromBlocks (A₁₁ * Matrix.diagonal σ₁ + Matrix.diagonal σ₁ * A₁₁ᵀ)
        (A₁₂ * Matrix.diagonal σ₂ + Matrix.diagonal σ₁ * A₂₁ᵀ)
        (A₂₁ * Matrix.diagonal σ₁ + Matrix.diagonal σ₂ * A₁₂ᵀ)
        (A₂₂ * Matrix.diagonal σ₂ + Matrix.diagonal σ₂ * A₂₂ᵀ) := by
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_add]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

private lemma fromBlocks_left_lyap'' {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (A₁₁ : Matrix n₁ n₁ ℝ) (A₁₂ : Matrix n₁ n₂ ℝ)
    (A₂₁ : Matrix n₂ n₁ ℝ) (A₂₂ : Matrix n₂ n₂ ℝ) (σ₁ : n₁ → ℝ) (σ₂ : n₂ → ℝ) :
    Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0 (Matrix.diagonal σ₂) *
        Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ +
        (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)ᵀ *
          Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0 (Matrix.diagonal σ₂) =
      Matrix.fromBlocks (Matrix.diagonal σ₁ * A₁₁ + A₁₁ᵀ * Matrix.diagonal σ₁)
        (Matrix.diagonal σ₁ * A₁₂ + A₂₁ᵀ * Matrix.diagonal σ₂)
        (Matrix.diagonal σ₂ * A₂₁ + A₁₂ᵀ * Matrix.diagonal σ₁)
        (Matrix.diagonal σ₂ * A₂₂ + A₂₂ᵀ * Matrix.diagonal σ₂) := by
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_add]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

private lemma neg_fromRows_mul_transpose'' {n₁ n₂ m : Type*} [Fintype m]
    (B₁ : Matrix n₁ m ℝ) (B₂ : Matrix n₂ m ℝ) :
    -(Matrix.fromRows B₁ B₂ * (Matrix.fromRows B₁ B₂)ᵀ) =
      Matrix.fromBlocks (-(B₁ * B₁ᵀ)) (-(B₁ * B₂ᵀ)) (-(B₂ * B₁ᵀ)) (-(B₂ * B₂ᵀ)) := by
  ext (i | i) (j | j) <;> simp [Matrix.mul_apply]

private lemma neg_transpose_fromCols_mul'' {n₁ n₂ p : Type*} [Fintype p]
    (C₁ : Matrix p n₁ ℝ) (C₂ : Matrix p n₂ ℝ) :
    -((Matrix.fromCols C₁ C₂)ᵀ * Matrix.fromCols C₁ C₂) =
      Matrix.fromBlocks (-(C₁ᵀ * C₁)) (-(C₁ᵀ * C₂)) (-(C₂ᵀ * C₁)) (-(C₂ᵀ * C₂)) := by
  ext (i | i) (j | j) <;> simp [Matrix.mul_apply]

private lemma reindex_add' {α β α' β' R : Type*} [Add R]
    (e₁ : α' ≃ α) (e₂ : β' ≃ β) (M N : Matrix α β R) :
    (M + N).reindex e₁.symm e₂.symm =
      M.reindex e₁.symm e₂.symm + N.reindex e₁.symm e₂.symm := rfl

private lemma reindex_neg' {α β α' β' R : Type*} [Neg R]
    (e₁ : α' ≃ α) (e₂ : β' ≃ β) (M : Matrix α β R) :
    (-M).reindex e₁.symm e₂.symm = -(M.reindex e₁.symm e₂.symm) := rfl

private lemma reindex_transpose' {α β α' β' R : Type*}
    (e₁ : α' ≃ α) (e₂ : β' ≃ β) (M : Matrix α β R) :
    Mᵀ.reindex e₂.symm e₁.symm = (M.reindex e₁.symm e₂.symm)ᵀ := rfl

private lemma reindex_mul {α β γ α' β' γ' R : Type*} [Fintype β] [Fintype β']
    [NonUnitalNonAssocSemiring R]
    (e₁ : α' ≃ α) (e₂ : β' ≃ β) (e₃ : γ' ≃ γ) (M : Matrix α β R) (N : Matrix β γ R) :
    (M * N).reindex e₁.symm e₃.symm =
      M.reindex e₁.symm e₂.symm * N.reindex e₂.symm e₃.symm := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.mul_apply, Equiv.symm_symm]
  exact (Equiv.sum_comp e₂ (fun k ↦ M (e₁ i) k * N k (e₃ j))).symm

private lemma fromBlocks_diagonal_eq_diagonal {n₁ n₂ : Type*}
    [DecidableEq n₁] [DecidableEq n₂] (σ₁ : n₁ → ℝ) (σ₂ : n₂ → ℝ) :
    Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0 (Matrix.diagonal σ₂) =
      Matrix.diagonal (Sum.elim σ₁ σ₂) := by
  ext (i | i) (j | j) <;> simp [Matrix.diagonal_apply]

private lemma balanced_truncation_hInfNorm_le_aux :
    ∀ k : ℕ, ∀ {n₁ n₂ m p : Type*}
      [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
      [Fintype m] [DecidableEq m] [Fintype p]
      {A₁₁ : Matrix n₁ n₁ ℝ} {A₁₂ : Matrix n₁ n₂ ℝ}
      {A₂₁ : Matrix n₂ n₁ ℝ} {A₂₂ : Matrix n₂ n₂ ℝ}
      {B₁ : Matrix n₁ m ℝ} {B₂ : Matrix n₂ m ℝ}
      {C₁ : Matrix p n₁ ℝ} {C₂ : Matrix p n₂ ℝ}
      {σ₁ : n₁ → ℝ} {σ₂ : n₂ → ℝ},
      (Finset.image σ₂ Finset.univ).card ≤ k →
      (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂).IsHurwitzStable →
      (∀ i, 0 < σ₁ i) → (∀ j, 0 < σ₂ j) → (∀ i j, σ₁ i ≠ σ₂ j) →
      Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ *
          Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0 (Matrix.diagonal σ₂) +
          Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0 (Matrix.diagonal σ₂) *
            (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)ᵀ =
        -(Matrix.fromRows B₁ B₂ * (Matrix.fromRows B₁ B₂)ᵀ) →
      Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0 (Matrix.diagonal σ₂) *
          Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ +
          (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)ᵀ *
            Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0 (Matrix.diagonal σ₂) =
        -((Matrix.fromCols C₁ C₂)ᵀ * Matrix.fromCols C₁ C₂) →
      hInfNorm (transferMatrix (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)
          (Matrix.fromRows B₁ B₂) (Matrix.fromCols C₁ C₂) -
        transferMatrix A₁₁ B₁ C₁) ≤ 2 * ∑ j : n₂, σ₂ j := by
  intro k
  induction k with
  | zero =>
    intro n₁ n₂ m p _ _ _ _ _ _ _ A₁₁ A₁₂ A₂₁ A₂₂ B₁ B₂ C₁ C₂ σ₁ σ₂
      hk hA _ _ _ _ _
    have hcard0 : (Finset.image σ₂ Finset.univ).card = 0 := Nat.le_zero.mp hk
    rw [Finset.card_eq_zero, Finset.image_eq_empty, Finset.univ_eq_empty_iff] at hcard0
    have hn2 : ∀ j : n₂, False := hcard0.false
    let e : n₁ ≃ n₁ ⊕ n₂ :=
      { toFun := Sum.inl
        invFun := Sum.elim id (fun j ↦ False.elim (hn2 j))
        left_inv := fun _ ↦ rfl
        right_inv := fun x ↦ by
          rcases x with i | j
          · exact rfl
          · exact False.elim (hn2 j) }
    have hA_eq : (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂).reindex e.symm e.symm = A₁₁ := by
      ext i j; rfl
    have hB_eq : (Matrix.fromRows B₁ B₂).reindex e.symm (Equiv.refl m) = B₁ := by
      ext i j; rfl
    have hC_eq : (Matrix.fromCols C₁ C₂).reindex (Equiv.refl p) e.symm = C₁ := by
      ext i j; rfl
    have htr : transferMatrix (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)
        (Matrix.fromRows B₁ B₂) (Matrix.fromCols C₁ C₂) = transferMatrix A₁₁ B₁ C₁ := by
      calc transferMatrix (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)
            (Matrix.fromRows B₁ B₂) (Matrix.fromCols C₁ C₂)
          = transferMatrix ((Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂).reindex e.symm e.symm)
              ((Matrix.fromRows B₁ B₂).reindex e.symm (Equiv.refl m))
              ((Matrix.fromCols C₁ C₂).reindex (Equiv.refl p) e.symm) :=
            (transferMatrix_reindex_eq e _ _ _).symm
        _ = transferMatrix A₁₁ B₁ C₁ := by rw [hA_eq, hB_eq, hC_eq]
    have h0 : hInfNorm (0 : Matrix p m (RatFunc ℝ)) = 0 := lInfNorm_zero
    rw [htr, sub_self, h0, Finset.sum_eq_zero (fun j _ ↦ False.elim (hn2 j)), mul_zero]
  | succ k ih =>
    intro n₁ n₂ m p _ _ _ _ _ _ _ A₁₁ A₁₂ A₂₁ A₂₂ B₁ B₂ C₁ C₂ σ₁ σ₂
      hk hA hσ₁ hσ₂ hdisj hLyapC hLyapO
    by_cases hS_empty : (Finset.image σ₂ Finset.univ).Nonempty
    · obtain ⟨g, hg_mem⟩ := hS_empty
      obtain ⟨j₀, _, rfl⟩ := Finset.mem_image.mp hg_mem
      set g := σ₂ j₀
      let n_rest := {j : n₂ // σ₂ j ≠ g}
      let n_g := {j : n₂ // σ₂ j = g}
      let e₂ : n_rest ⊕ n_g ≃ n₂ :=
        { toFun := Sum.elim Subtype.val Subtype.val
          invFun := fun j ↦ if h : σ₂ j = g then Sum.inr ⟨j, h⟩ else Sum.inl ⟨j, h⟩
          left_inv := fun x ↦ by
            rcases x with ⟨j, hj⟩ | ⟨j, hj⟩ <;> simp [hj]
          right_inv := fun j ↦ by
            by_cases h : σ₂ j = g <;> simp [h] }
      let e : (n₁ ⊕ n_rest) ⊕ n_g ≃ n₁ ⊕ n₂ :=
        (Equiv.sumAssoc n₁ n_rest n_g).trans (Equiv.sumCongr (Equiv.refl n₁) e₂)
      let A := Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂
      let B := Matrix.fromRows B₁ B₂
      let C := Matrix.fromCols C₁ C₂
      let A' := A.reindex e.symm e.symm
      let B' := B.reindex e.symm (Equiv.refl m)
      let C' := C.reindex (Equiv.refl p) e.symm
      let A'_11 : Matrix (n₁ ⊕ n_rest) (n₁ ⊕ n_rest) ℝ :=
        Matrix.of fun x y ↦ A' (Sum.inl x) (Sum.inl y)
      let A'_12 : Matrix (n₁ ⊕ n_rest) n_g ℝ := Matrix.of fun x y ↦ A' (Sum.inl x) (Sum.inr y)
      let A'_21 : Matrix n_g (n₁ ⊕ n_rest) ℝ := Matrix.of fun x y ↦ A' (Sum.inr x) (Sum.inl y)
      let A'_22 : Matrix n_g n_g ℝ := Matrix.of fun x y ↦ A' (Sum.inr x) (Sum.inr y)
      let B'_1 : Matrix (n₁ ⊕ n_rest) m ℝ := Matrix.of fun x j ↦ B' (Sum.inl x) j
      let B'_2 : Matrix n_g m ℝ := Matrix.of fun x j ↦ B' (Sum.inr x) j
      let C'_1 : Matrix p (n₁ ⊕ n_rest) ℝ := Matrix.of fun i y ↦ C' i (Sum.inl y)
      let C'_2 : Matrix p n_g ℝ := Matrix.of fun i y ↦ C' i (Sum.inr y)
      have hA'_eq : A' = Matrix.fromBlocks A'_11 A'_12 A'_21 A'_22 := by
        ext (x | x) (y | y) <;> rfl
      have hB'_eq : B' = Matrix.fromRows B'_1 B'_2 := by
        ext (x | x) j <;> rfl
      have hC'_eq : C' = Matrix.fromCols C'_1 C'_2 := by
        ext i (y | y) <;> rfl
      have hA'_hurw : (Matrix.fromBlocks A'_11 A'_12 A'_21 A'_22).IsHurwitzStable := by
        rw [← hA'_eq]
        exact (Matrix.isHurwitzStable_reindex_iff e.symm A).mpr hA
      let σ'_1 : n₁ ⊕ n_rest → ℝ := Sum.elim σ₁ fun j : n_rest ↦ σ₂ j.1
      let σ'_2 : n_g → ℝ := fun _ ↦ g
      have hσ'_1_pos : ∀ x, 0 < σ'_1 x := by
        rintro (i | ⟨j, _⟩)
        · exact hσ₁ i
        · exact hσ₂ j
      have hσ'_2_pos : ∀ y, 0 < σ'_2 y := fun _ ↦ hσ₂ j₀
      have hdisj' : ∀ x y, σ'_1 x ≠ σ'_2 y := by
        rintro (i | ⟨j, hj⟩) _
        · exact hdisj i j₀
        · exact hj
      have hS_reidx : (Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0
            (Matrix.diagonal σ₂)).reindex e.symm e.symm =
          Matrix.fromBlocks (Matrix.diagonal σ'_1) 0 0 (Matrix.diagonal σ'_2) := by
        rw [fromBlocks_diagonal_eq_diagonal, fromBlocks_diagonal_eq_diagonal]
        ext x y
        simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.diagonal_apply]
        by_cases hxy : x = y
        · subst hxy
          rcases x with (i | ⟨j, hj⟩) | ⟨k, hk⟩ <;> simp [σ'_1, σ'_2, e, e₂, hk]
        · simp [hxy]
      have hLyapC' : Matrix.fromBlocks A'_11 A'_12 A'_21 A'_22 *
            Matrix.fromBlocks (Matrix.diagonal σ'_1) 0 0 (Matrix.diagonal σ'_2) +
            Matrix.fromBlocks (Matrix.diagonal σ'_1) 0 0 (Matrix.diagonal σ'_2) *
              (Matrix.fromBlocks A'_11 A'_12 A'_21 A'_22)ᵀ =
          -(Matrix.fromRows B'_1 B'_2 * (Matrix.fromRows B'_1 B'_2)ᵀ) := by
        rw [← hA'_eq, ← hB'_eq, ← hS_reidx]
        have hm := congrArg (Matrix.reindex e.symm e.symm) hLyapC
        rw [reindex_add', reindex_neg', reindex_mul e e e, reindex_mul e e e,
          reindex_mul e (Equiv.refl m) e, reindex_transpose' e e,
          reindex_transpose' e (Equiv.refl m)] at hm
        exact hm
      have hLyapO' : Matrix.fromBlocks (Matrix.diagonal σ'_1) 0 0 (Matrix.diagonal σ'_2) *
            Matrix.fromBlocks A'_11 A'_12 A'_21 A'_22 +
            (Matrix.fromBlocks A'_11 A'_12 A'_21 A'_22)ᵀ *
              Matrix.fromBlocks (Matrix.diagonal σ'_1) 0 0 (Matrix.diagonal σ'_2) =
          -((Matrix.fromCols C'_1 C'_2)ᵀ * Matrix.fromCols C'_1 C'_2) := by
        rw [← hA'_eq, ← hC'_eq, ← hS_reidx]
        have hm := congrArg (Matrix.reindex e.symm e.symm) hLyapO
        rw [reindex_add', reindex_neg', reindex_mul e e e, reindex_mul e e e,
          reindex_mul e (Equiv.refl p) e, reindex_transpose' e e,
          reindex_transpose' (Equiv.refl p) e] at hm
        exact hm
      have hA'_11_hurw : A'_11.IsHurwitzStable :=
        (isHurwitzStable_blocks_of_balanced hA'_hurw hσ'_1_pos hσ'_2_pos hdisj'
          hLyapC' hLyapO').1
      have hstep1 : hInfNorm (transferMatrix A B C - transferMatrix A'_11 B'_1 C'_1) ≤ 2 * g := by
        have hre : transferMatrix A B C =
            transferMatrix (Matrix.fromBlocks A'_11 A'_12 A'_21 A'_22)
              (Matrix.fromRows B'_1 B'_2) (Matrix.fromCols C'_1 C'_2) := by
          rw [← hA'_eq, ← hB'_eq, ← hC'_eq]
          exact (transferMatrix_reindex_eq e A B C).symm
        rw [hre]
        exact balanced_single_block_hInfNorm_le hA'_hurw hA'_11_hurw (hσ₂ j₀).le hLyapC' hLyapO'
      let A_m12 : Matrix n₁ n_rest ℝ := Matrix.of fun i j ↦ A'_11 (Sum.inl i) (Sum.inr j)
      let A_m21 : Matrix n_rest n₁ ℝ := Matrix.of fun i j ↦ A'_11 (Sum.inr i) (Sum.inl j)
      let A_m22 : Matrix n_rest n_rest ℝ := Matrix.of fun i j ↦ A'_11 (Sum.inr i) (Sum.inr j)
      let B_m2 : Matrix n_rest m ℝ := Matrix.of fun i j ↦ B'_1 (Sum.inr i) j
      let C_m2 : Matrix p n_rest ℝ := Matrix.of fun i j ↦ C'_1 i (Sum.inr j)
      have hAm_eq : A'_11 = Matrix.fromBlocks A₁₁ A_m12 A_m21 A_m22 := by
        ext (i | i) (j | j)
        · simp [A'_11, A', A, e]
        · rfl
        · rfl
        · rfl
      have hBm_eq : B'_1 = Matrix.fromRows B₁ B_m2 := by
        ext (i | i) j
        · simp [B'_1, B', B, e]
        · rfl
      have hCm_eq : C'_1 = Matrix.fromCols C₁ C_m2 := by
        ext i (j | j)
        · simp [C'_1, C', C, e]
        · rfl
      have hdiag_m : Matrix.diagonal σ'_1 =
          Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0
            (Matrix.diagonal fun j : n_rest ↦ σ₂ j.1) := by
        rw [fromBlocks_diagonal_eq_diagonal]
      have hLyapC_m : Matrix.fromBlocks A₁₁ A_m12 A_m21 A_m22 *
            Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0
              (Matrix.diagonal fun j : n_rest ↦ σ₂ j.1) +
            Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0
              (Matrix.diagonal fun j : n_rest ↦ σ₂ j.1) *
              (Matrix.fromBlocks A₁₁ A_m12 A_m21 A_m22)ᵀ =
          -(Matrix.fromRows B₁ B_m2 * (Matrix.fromRows B₁ B_m2)ᵀ) := by
        rw [fromBlocks_transpose_add'', neg_fromRows_mul_transpose'', Matrix.fromBlocks_inj]
          at hLyapC'
        have h1 := hLyapC'.1
        rw [hAm_eq, hBm_eq, hdiag_m] at h1
        exact h1
      have hLyapO_m : Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0
            (Matrix.diagonal fun j : n_rest ↦ σ₂ j.1) *
            Matrix.fromBlocks A₁₁ A_m12 A_m21 A_m22 +
            (Matrix.fromBlocks A₁₁ A_m12 A_m21 A_m22)ᵀ *
              Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0
                (Matrix.diagonal fun j : n_rest ↦ σ₂ j.1) =
          -((Matrix.fromCols C₁ C_m2)ᵀ * Matrix.fromCols C₁ C_m2) := by
        rw [fromBlocks_left_lyap'', neg_transpose_fromCols_mul'', Matrix.fromBlocks_inj] at hLyapO'
        have h1 := hLyapO'.1
        rw [hAm_eq, hCm_eq, hdiag_m] at h1
        exact h1
      have himg_sub : (Finset.image (fun j : n_rest ↦ σ₂ j.1) Finset.univ).card ≤ k := by
        have hsub : Finset.image (fun j : n_rest ↦ σ₂ j.1) Finset.univ ⊆
            (Finset.image σ₂ Finset.univ).erase g := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
          exact Finset.mem_erase.mpr ⟨j.2, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
        have hcard_er := Finset.card_erase_lt_of_mem hg_mem
        have h1 : (Finset.image (fun j : n_rest ↦ σ₂ j.1) Finset.univ).card ≤
            ((Finset.image σ₂ Finset.univ).erase g).card := Finset.card_le_card hsub
        omega
      have hA_m_hurw : (Matrix.fromBlocks A₁₁ A_m12 A_m21 A_m22).IsHurwitzStable := by
        rwa [← hAm_eq]
      have hstep2 := ih himg_sub hA_m_hurw hσ₁ (fun j ↦ hσ₂ j.1) (fun i j ↦ hdisj i j.1)
        hLyapC_m hLyapO_m
      rw [← hAm_eq, ← hBm_eq, ← hCm_eq] at hstep2
      have hA₁₁_hurw : A₁₁.IsHurwitzStable :=
        (isHurwitzStable_blocks_of_balanced hA hσ₁ hσ₂ hdisj hLyapC hLyapO).1
      have h1_rl : MemRLInf (transferMatrix A B C - transferMatrix A'_11 B'_1 C'_1) :=
        (memRH2_sub (memRH2_transferMatrix_of_isHurwitzStable _ _ _ hA)
          (memRH2_transferMatrix_of_isHurwitzStable _ _ _ hA'_11_hurw)).memRHInf.memRLInf
      have h2_rl : MemRLInf (transferMatrix A'_11 B'_1 C'_1 - transferMatrix A₁₁ B₁ C₁) :=
        (memRH2_sub (memRH2_transferMatrix_of_isHurwitzStable _ _ _ hA'_11_hurw)
          (memRH2_transferMatrix_of_isHurwitzStable _ _ _ hA₁₁_hurw)).memRHInf.memRLInf
      have htri : hInfNorm (transferMatrix A B C - transferMatrix A₁₁ B₁ C₁) ≤
          hInfNorm (transferMatrix A B C - transferMatrix A'_11 B'_1 C'_1) +
            hInfNorm (transferMatrix A'_11 B'_1 C'_1 - transferMatrix A₁₁ B₁ C₁) := by
        have hsub : transferMatrix A B C - transferMatrix A₁₁ B₁ C₁ =
            (transferMatrix A B C - transferMatrix A'_11 B'_1 C'_1) +
              (transferMatrix A'_11 B'_1 C'_1 - transferMatrix A₁₁ B₁ C₁) := by abel
        rw [hsub]
        exact lInfNorm_add_le h1_rl h2_rl
      have hg_le_sum : g ≤ ∑ y : n_g, σ₂ y.1 := by
        have hy0 : (⟨j₀, rfl⟩ : n_g) ∈ (Finset.univ : Finset n_g) := Finset.mem_univ _
        exact Finset.single_le_sum (fun y _ ↦ (hσ₂ y.1).le) hy0
      have hsum_split : ∑ j : n₂, σ₂ j = (∑ y : n_g, σ₂ y.1) + ∑ j : n_rest, σ₂ j.1 := by
        rw [← Equiv.sum_comp e₂, Fintype.sum_sum_type, add_comm]
        rfl
      calc hInfNorm (transferMatrix A B C - transferMatrix A₁₁ B₁ C₁)
          ≤ hInfNorm (transferMatrix A B C - transferMatrix A'_11 B'_1 C'_1) +
              hInfNorm (transferMatrix A'_11 B'_1 C'_1 - transferMatrix A₁₁ B₁ C₁) := htri
        _ ≤ 2 * g + 2 * ∑ j : n_rest, σ₂ j.1 := add_le_add hstep1 hstep2
        _ ≤ 2 * ∑ y : n_g, σ₂ y.1 + 2 * ∑ j : n_rest, σ₂ j.1 := by linarith
        _ = 2 * ∑ j : n₂, σ₂ j := by rw [hsum_split, mul_add]
    · rw [Finset.not_nonempty_iff_eq_empty] at hS_empty
      have h0 : (Finset.image σ₂ Finset.univ).card ≤ k := by rw [hS_empty]; simp
      exact ih h0 hA hσ₁ hσ₂ hdisj hLyapC hLyapO

/-- **Enns–Glover `H_∞` error bound for balanced truncation**:
if `(A, B, C)` is a Hurwitz-stable partitioned balanced realization with positive diagonal Gramians
`Σ₁ = diagonal σ₁` and `Σ₂ = diagonal σ₂` sharing no eigenvalues (`σ₁ i ≠ σ₂ j`), then
`‖P - P_r‖_{H_∞} ≤ 2 * trace(Σ₂)`. -/
theorem balanced_truncation_hInfNorm_le {n₁ n₂ m p : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    [Fintype m] [DecidableEq m] [Fintype p]
    {A₁₁ : Matrix n₁ n₁ ℝ} {A₁₂ : Matrix n₁ n₂ ℝ}
    {A₂₁ : Matrix n₂ n₁ ℝ} {A₂₂ : Matrix n₂ n₂ ℝ}
    {B₁ : Matrix n₁ m ℝ} {B₂ : Matrix n₂ m ℝ}
    {C₁ : Matrix p n₁ ℝ} {C₂ : Matrix p n₂ ℝ}
    {σ₁ : n₁ → ℝ} {σ₂ : n₂ → ℝ}
    (hA : (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂).IsHurwitzStable)
    (hσ₁ : ∀ i, 0 < σ₁ i) (hσ₂ : ∀ j, 0 < σ₂ j) (hdisj : ∀ i j, σ₁ i ≠ σ₂ j)
    (hLyapC : Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ *
        Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0 (Matrix.diagonal σ₂) +
        Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0 (Matrix.diagonal σ₂) *
          (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)ᵀ =
      -(Matrix.fromRows B₁ B₂ * (Matrix.fromRows B₁ B₂)ᵀ))
    (hLyapO : Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0 (Matrix.diagonal σ₂) *
        Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ +
        (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)ᵀ *
          Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0 (Matrix.diagonal σ₂) =
      -((Matrix.fromCols C₁ C₂)ᵀ * Matrix.fromCols C₁ C₂)) :
    hInfNorm (transferMatrix (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)
        (Matrix.fromRows B₁ B₂) (Matrix.fromCols C₁ C₂) -
      transferMatrix A₁₁ B₁ C₁) ≤ 2 * (Matrix.diagonal σ₂).trace := by
  simpa [Matrix.trace, Matrix.diag_apply] using
    balanced_truncation_hInfNorm_le_aux (Finset.image σ₂ Finset.univ).card le_rfl
      hA hσ₁ hσ₂ hdisj hLyapC hLyapO

/-- **`arxiv.tex` Lemma 4** (`lemma:truncated_distinct_evals_assumption`, eq. (19)):
in a Hurwitz-stable balanced realization partitioned into positive diagonal blocks
`Σ₁ = diagonal σ₁` and `Σ₂ = diagonal σ₂` sharing no eigenvalues, both sub-blocks `A₁₁` and
`A₂₂` are Hurwitz stable and `‖P - P_r‖_{H_∞} ≤ 2 * trace(Σ₂)`. -/
theorem lemma_truncated_distinct_evals_assumption {n₁ n₂ m p : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    [Fintype m] [DecidableEq m] [Fintype p]
    {A₁₁ : Matrix n₁ n₁ ℝ} {A₁₂ : Matrix n₁ n₂ ℝ}
    {A₂₁ : Matrix n₂ n₁ ℝ} {A₂₂ : Matrix n₂ n₂ ℝ}
    {B₁ : Matrix n₁ m ℝ} {B₂ : Matrix n₂ m ℝ}
    {C₁ : Matrix p n₁ ℝ} {C₂ : Matrix p n₂ ℝ} (D : Matrix p m ℝ)
    {σ₁ : n₁ → ℝ} {σ₂ : n₂ → ℝ}
    (hA : (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂).IsHurwitzStable)
    (hσ₁ : ∀ i, 0 < σ₁ i) (hσ₂ : ∀ j, 0 < σ₂ j) (hdisj : ∀ i j, σ₁ i ≠ σ₂ j)
    (hLyapC : Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ *
        Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0 (Matrix.diagonal σ₂) +
        Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0 (Matrix.diagonal σ₂) *
          (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)ᵀ =
      -(Matrix.fromRows B₁ B₂ * (Matrix.fromRows B₁ B₂)ᵀ))
    (hLyapO : Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0 (Matrix.diagonal σ₂) *
        Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ +
        (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)ᵀ *
          Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0 (Matrix.diagonal σ₂) =
      -((Matrix.fromCols C₁ C₂)ᵀ * Matrix.fromCols C₁ C₂)) :
    let P := transferMatrixWithFeedthrough (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)
      (Matrix.fromRows B₁ B₂) (Matrix.fromCols C₁ C₂) D
    let P_r := transferMatrixWithFeedthrough A₁₁ B₁ C₁ D
    A₁₁.IsHurwitzStable ∧ A₂₂.IsHurwitzStable ∧
      hInfNorm (P - P_r) ≤ 2 * (Matrix.diagonal σ₂).trace := by
  refine ⟨(isHurwitzStable_blocks_of_balanced hA hσ₁ hσ₂ hdisj hLyapC hLyapO).1,
    (isHurwitzStable_blocks_of_balanced hA hσ₁ hσ₂ hdisj hLyapC hLyapO).2, ?_⟩
  change hInfNorm ((transferMatrix (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)
      (Matrix.fromRows B₁ B₂) (Matrix.fromCols C₁ C₂) + D.map (algebraMap ℝ (RatFunc ℝ))) -
    (transferMatrix A₁₁ B₁ C₁ + D.map (algebraMap ℝ (RatFunc ℝ)))) ≤
    2 * (Matrix.diagonal σ₂).trace
  rw [add_sub_add_right_eq_sub]
  exact balanced_truncation_hInfNorm_le hA hσ₁ hσ₂ hdisj hLyapC hLyapO

end BalancedErrorInduction

end Papers.arxiv_2211_16291

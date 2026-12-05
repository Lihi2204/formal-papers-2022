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

public import Papers.arxiv_2211_16291.BalancedErrorBound

import PaperLib.Optimization.Control.Controllability.Hautus
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Block-Diagonal State-Space Realizations and Reindexing Invariance

This module provides negation lemmas for `lInfNorm`/`hInfNorm` together with block-diagonal and
reindex invariance results for `transferMatrix`, observability, controllability, continuous
stabilizability, and continuous detectability used in `arxiv.tex` Sections 4–5.

## Main declarations

- `lInfNorm_neg`, `hInfNorm_neg`: negation invariance of `L_∞` and `H_∞` norms.
- `transferMatrix_fromBlocks_diag`: additive transfer decomposition for block-diagonal realizations.
- `isObservable_blocks_of_fromBlocks_diag`, `isControllable_blocks_of_fromBlocks_diag`:
  minimality inheritance for block-diagonal realizations.
- `isContinuousStabilizable_fromBlocks_diag_of_hurwitz_left`,
  `isContinuousDetectable_fromBlocks_diag_of_hurwitz_left`: stabilizability and detectability of
  block-diagonal realizations with a Hurwitz-stable first block.
- `isObservable_reindex_iff`, `isControllable_reindex_iff`: state-reindexing invariance.
-/

@[expose] public section

noncomputable section

open Complex Matrix
open scoped Matrix

namespace Papers.arxiv_2211_16291

/-! ### 1. Frequency-Norm Negation and Block-Diagonal Realization Algebra -/

section BlockDiagRealizations

/-- Negation invariance of `lInfNorm`. -/
theorem lInfNorm_neg {p m : Type*} [Fintype p] [Fintype m] [DecidableEq m]
    (F : Matrix p m (RatFunc ℝ)) :
    lInfNorm (-F) = lInfNorm F := by
  have hev : (fun ω : ℝ ↦ matrixOpNorm (evalTransfer (-F) (Complex.I * ω))) =
      fun ω : ℝ ↦ matrixOpNorm (evalTransfer F (Complex.I * ω)) := by
    ext ω
    rw [evalTransfer_neg, matrixOpNorm_neg]
  rw [lInfNorm_def, lInfNorm_def, hev]

/-- Negation invariance of `hInfNorm`. -/
theorem hInfNorm_neg {p m : Type*} [Fintype p] [Fintype m] [DecidableEq m]
    (F : Matrix p m (RatFunc ℝ)) :
    hInfNorm (-F) = hInfNorm F :=
  lInfNorm_neg F

private lemma map_fromRows_rat {α γ δ : Type*} (A : Matrix α δ ℝ) (B : Matrix γ δ ℝ) :
    (Matrix.fromRows A B).map (algebraMap ℝ (RatFunc ℝ)) =
      Matrix.fromRows (A.map (algebraMap ℝ (RatFunc ℝ)))
        (B.map (algebraMap ℝ (RatFunc ℝ))) := by
  ext (i | i) j <;> simp

private lemma map_fromCols_rat {α γ δ : Type*} (A : Matrix α γ ℝ) (B : Matrix α δ ℝ) :
    (Matrix.fromCols A B).map (algebraMap ℝ (RatFunc ℝ)) =
      Matrix.fromCols (A.map (algebraMap ℝ (RatFunc ℝ)))
        (B.map (algebraMap ℝ (RatFunc ℝ))) := by
  ext i (j | j) <;> simp

private lemma fromRows_transpose_eq {α γ δ R : Type*} (A : Matrix α δ R) (B : Matrix γ δ R) :
    (Matrix.fromRows A B)ᵀ = Matrix.fromCols Aᵀ Bᵀ := by
  ext i (j | j) <;> rfl

/-- A block-diagonal state-space realization `(fromBlocks A₁ 0 0 A₂, fromRows B₁ B₂,
fromCols C₁ C₂)` realizes the additive sum `transferMatrix A₁ B₁ C₁ + transferMatrix A₂ B₂ C₂`. -/
theorem transferMatrix_fromBlocks_diag {n₁ n₂ m p : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (A₁ : Matrix n₁ n₁ ℝ) (A₂ : Matrix n₂ n₂ ℝ)
    (B₁ : Matrix n₁ m ℝ) (B₂ : Matrix n₂ m ℝ)
    (C₁ : Matrix p n₁ ℝ) (C₂ : Matrix p n₂ ℝ) :
    transferMatrix (Matrix.fromBlocks A₁ 0 0 A₂) (Matrix.fromRows B₁ B₂)
        (Matrix.fromCols C₁ C₂) =
      transferMatrix A₁ B₁ C₁ + transferMatrix A₂ B₂ C₂ := by
  classical
  set φ : ℝ →+* RatFunc ℝ := algebraMap ℝ (RatFunc ℝ)
  set s : RatFunc ℝ := RatFunc.X
  set M₁ : Matrix n₁ n₁ (RatFunc ℝ) := s • (1 : Matrix n₁ n₁ (RatFunc ℝ)) - A₁.map φ
  set M₂ : Matrix n₂ n₂ (RatFunc ℝ) := s • (1 : Matrix n₂ n₂ (RatFunc ℝ)) - A₂.map φ
  set M : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) (RatFunc ℝ) :=
    s • (1 : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) (RatFunc ℝ)) - (Matrix.fromBlocks A₁ 0 0 A₂).map φ
  have hM₁_u : IsUnit M₁ := (Matrix.isUnit_iff_isUnit_det M₁).mpr (isUnit_X_smul_one_sub_det A₁)
  have hM₂_u : IsUnit M₂ := (Matrix.isUnit_iff_isUnit_det M₂).mpr (isUnit_X_smul_one_sub_det A₂)
  have hM_u : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr
    (isUnit_X_smul_one_sub_det (Matrix.fromBlocks A₁ 0 0 A₂))
  have hM_blk : M = Matrix.fromBlocks M₁ 0 0 M₂ := by
    ext (i | i) (j | j)
    · simp only [M, M₁, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply,
        Matrix.fromBlocks_apply₁₁, smul_eq_mul, mul_ite, mul_one, mul_zero, Sum.inl.injEq]
    · simp [M, Matrix.sub_apply, Matrix.smul_apply, φ]
    · simp [M, Matrix.sub_apply, Matrix.smul_apply, φ]
    · simp only [M, M₂, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply,
        Matrix.fromBlocks_apply₂₂, smul_eq_mul, mul_ite, mul_one, mul_zero, Sum.inr.injEq]
  have hM₁_inv : M₁ * M₁⁻¹ = 1 :=
    Matrix.mul_nonsing_inv M₁ ((Matrix.isUnit_iff_isUnit_det M₁).mp hM₁_u)
  have hM₂_inv : M₂ * M₂⁻¹ = 1 :=
    Matrix.mul_nonsing_inv M₂ ((Matrix.isUnit_iff_isUnit_det M₂).mp hM₂_u)
  have hM_inv_l : M⁻¹ * M = 1 :=
    Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM_u)
  have hM_inv_blk : M⁻¹ = Matrix.fromBlocks M₁⁻¹ 0 0 M₂⁻¹ := by
    have hprod : M * Matrix.fromBlocks M₁⁻¹ 0 0 M₂⁻¹ = 1 := by
      rw [hM_blk, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
      simp [hM₁_inv, hM₂_inv]
    calc M⁻¹ = M⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = M⁻¹ * (M * Matrix.fromBlocks M₁⁻¹ 0 0 M₂⁻¹) := by rw [hprod]
      _ = (M⁻¹ * M) * Matrix.fromBlocks M₁⁻¹ 0 0 M₂⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = Matrix.fromBlocks M₁⁻¹ 0 0 M₂⁻¹ := by rw [hM_inv_l, Matrix.one_mul]
  rw [transferMatrix_def, transferMatrix_def, transferMatrix_def, map_fromCols_rat,
    map_fromRows_rat]
  change (Matrix.fromCols (C₁.map φ) (C₂.map φ)) * M⁻¹ *
      (Matrix.fromRows (B₁.map φ) (B₂.map φ)) =
    C₁.map φ * M₁⁻¹ * B₁.map φ + C₂.map φ * M₂⁻¹ * B₂.map φ
  rw [hM_inv_blk, Matrix.fromCols_mul_fromBlocks]
  simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.fromCols_mul_fromRows, Matrix.mul_assoc]

private lemma pow_fromBlocks_diag {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂]
    (A₁ : Matrix n₁ n₁ ℝ) (A₂ : Matrix n₂ n₂ ℝ) (k : ℕ) :
    (Matrix.fromBlocks A₁ 0 0 A₂) ^ k = Matrix.fromBlocks (A₁ ^ k) 0 0 (A₂ ^ k) := by
  induction k with
  | zero => simp [← Matrix.fromBlocks_one]
  | succ k ih =>
    rw [pow_succ, ih, Matrix.fromBlocks_multiply, pow_succ, pow_succ]
    simp

/-- Observability of a block-diagonal realization `(fromBlocks A₁ 0 0 A₂, fromCols C₁ C₂)`
implies observability of both blocks `(A₁, C₁)` and `(A₂, C₂)`. -/
theorem isObservable_blocks_of_fromBlocks_diag {n₁ n₂ p : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {A₁ : Matrix n₁ n₁ ℝ} {A₂ : Matrix n₂ n₂ ℝ}
    {C₁ : Matrix p n₁ ℝ} {C₂ : Matrix p n₂ ℝ}
    (hobs : (Matrix.fromBlocks A₁ 0 0 A₂).IsObservable (Matrix.fromCols C₁ C₂)) :
    A₁.IsObservable C₁ ∧ A₂.IsObservable C₂ := by
  rw [Matrix.isObservable_iff_forall_eq_zero] at hobs
  constructor <;> rw [Matrix.isObservable_iff_forall_eq_zero]
  · intro x hx
    have hmul : ∀ k : ℕ, (Matrix.fromCols C₁ C₂ * (Matrix.fromBlocks A₁ 0 0 A₂) ^ k) *ᵥ
        (Sum.elim x 0) = 0 := fun k ↦ by
      rw [pow_fromBlocks_diag, Matrix.fromCols_mul_fromBlocks]
      simp only [Matrix.mul_zero, add_zero, zero_add]
      ext i
      simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using congrFun (hx k) i
    have hy := hobs (Sum.elim x 0) hmul
    ext i
    exact congrFun hy (Sum.inl i)
  · intro x hx
    have hmul : ∀ k : ℕ, (Matrix.fromCols C₁ C₂ * (Matrix.fromBlocks A₁ 0 0 A₂) ^ k) *ᵥ
        (Sum.elim 0 x) = 0 := fun k ↦ by
      rw [pow_fromBlocks_diag, Matrix.fromCols_mul_fromBlocks]
      simp only [Matrix.mul_zero, add_zero, zero_add]
      ext i
      simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using congrFun (hx k) i
    have hy := hobs (Sum.elim 0 x) hmul
    ext i
    exact congrFun hy (Sum.inr i)

/-- Controllability of a block-diagonal realization `(fromBlocks A₁ 0 0 A₂, fromRows B₁ B₂)`
implies controllability of both blocks `(A₁, B₁)` and `(A₂, B₂)`. -/
theorem isControllable_blocks_of_fromBlocks_diag {n₁ n₂ m : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] [Fintype m]
    {A₁ : Matrix n₁ n₁ ℝ} {A₂ : Matrix n₂ n₂ ℝ}
    {B₁ : Matrix n₁ m ℝ} {B₂ : Matrix n₂ m ℝ}
    (hctrl : (Matrix.fromBlocks A₁ 0 0 A₂).IsControllable (Matrix.fromRows B₁ B₂)) :
    A₁.IsControllable B₁ ∧ A₂.IsControllable B₂ := by
  rw [Matrix.isControllable_iff_isObservable_transpose_field] at hctrl
  rw [Matrix.fromBlocks_transpose, Matrix.transpose_zero, fromRows_transpose_eq] at hctrl
  have hblocks := isObservable_blocks_of_fromBlocks_diag hctrl
  exact ⟨Matrix.isControllable_iff_isObservable_transpose_field.mpr hblocks.1,
    Matrix.isControllable_iff_isObservable_transpose_field.mpr hblocks.2⟩

private lemma fromBlocks_zero₂₁_hurwitz {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {M₁ : Matrix n₁ n₁ ℝ} (M₂ : Matrix n₁ n₂ ℝ) {M₃ : Matrix n₂ n₂ ℝ}
    (h₁ : M₁.IsHurwitzStable) (h₃ : M₃.IsHurwitzStable) :
    (Matrix.fromBlocks M₁ M₂ 0 M₃).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff] at h₁ h₃ ⊢
  intro s hs
  rw [Matrix.charpoly_fromBlocks_zero₂₁, map_mul, mul_eq_zero] at hs
  rcases hs with hs₁ | hs₃
  · exact h₁ s hs₁
  · exact h₃ s hs₃

private lemma fromBlocks_zero₁₂_hurwitz {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {M₁ : Matrix n₁ n₁ ℝ} (M₂ : Matrix n₂ n₁ ℝ) {M₃ : Matrix n₂ n₂ ℝ}
    (h₁ : M₁.IsHurwitzStable) (h₃ : M₃.IsHurwitzStable) :
    (Matrix.fromBlocks M₁ 0 M₂ M₃).IsHurwitzStable := by
  have ht : (Matrix.fromBlocks M₁ 0 M₂ M₃)ᵀ = Matrix.fromBlocks M₁ᵀ M₂ᵀ 0 M₃ᵀ := by
    rw [Matrix.fromBlocks_transpose, Matrix.transpose_zero]
  have htr : (Matrix.fromBlocks M₁ 0 M₂ M₃)ᵀ.IsHurwitzStable := by
    rw [ht]
    exact fromBlocks_zero₂₁_hurwitz M₂ᵀ h₁.transpose h₃.transpose
  rw [Matrix.isHurwitzStable_iff, ← Matrix.charpoly_transpose]
  exact Matrix.isHurwitzStable_iff.mp htr

/-- A block-diagonal pair `(fromBlocks A₁ 0 0 A₂, fromRows B₁ B₂)` is continuously stabilizable
whenever `A₁` is Hurwitz stable and `(A₂, B₂)` is continuously stabilizable. -/
theorem isContinuousStabilizable_fromBlocks_diag_of_hurwitz_left {n₁ n₂ m : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] [Fintype m]
    {A₁ : Matrix n₁ n₁ ℝ} (B₁ : Matrix n₁ m ℝ) {A₂ : Matrix n₂ n₂ ℝ} {B₂ : Matrix n₂ m ℝ}
    (h₁ : A₁.IsHurwitzStable) (h₂ : A₂.IsContinuousStabilizable B₂) :
    (Matrix.fromBlocks A₁ 0 0 A₂).IsContinuousStabilizable (Matrix.fromRows B₁ B₂) := by
  obtain ⟨K₂, hK₂⟩ := Matrix.isContinuousStabilizable_iff.mp h₂
  refine Matrix.isContinuousStabilizable_iff.mpr ⟨Matrix.fromCols 0 K₂, ?_⟩
  have heq : Matrix.fromBlocks A₁ 0 0 A₂ + Matrix.fromRows B₁ B₂ * Matrix.fromCols 0 K₂ =
      Matrix.fromBlocks A₁ (B₁ * K₂) 0 (A₂ + B₂ * K₂) := by
    rw [Matrix.fromRows_mul_fromCols, Matrix.mul_zero, Matrix.mul_zero, Matrix.fromBlocks_add]
    simp
  rw [heq]
  exact fromBlocks_zero₂₁_hurwitz (B₁ * K₂) h₁ hK₂

/-- A block-diagonal pair `(fromBlocks A₁ 0 0 A₂, fromCols C₁ C₂)` is continuously detectable
whenever `A₁` is Hurwitz stable and `(A₂, C₂)` is continuously detectable. -/
theorem isContinuousDetectable_fromBlocks_diag_of_hurwitz_left {n₁ n₂ p : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] [Fintype p]
    {A₁ : Matrix n₁ n₁ ℝ} (C₁ : Matrix p n₁ ℝ) {A₂ : Matrix n₂ n₂ ℝ} {C₂ : Matrix p n₂ ℝ}
    (h₁ : A₁.IsHurwitzStable) (h₂ : A₂.IsContinuousDetectable C₂) :
    (Matrix.fromBlocks A₁ 0 0 A₂).IsContinuousDetectable (Matrix.fromCols C₁ C₂) := by
  obtain ⟨L₂, hL₂⟩ := Matrix.isContinuousDetectable_iff.mp h₂
  refine Matrix.isContinuousDetectable_iff.mpr ⟨Matrix.fromRows 0 L₂, ?_⟩
  have heq : Matrix.fromBlocks A₁ 0 0 A₂ + Matrix.fromRows 0 L₂ * Matrix.fromCols C₁ C₂ =
      Matrix.fromBlocks A₁ 0 (L₂ * C₁) (A₂ + L₂ * C₂) := by
    rw [Matrix.fromRows_mul_fromCols, Matrix.zero_mul, Matrix.zero_mul, Matrix.fromBlocks_add]
    simp
  rw [heq]
  exact fromBlocks_zero₁₂_hurwitz (L₂ * C₁) h₁ hL₂

/-- Reindexing states along an equivalence `e : n' ≃ n` preserves `Matrix.IsObservable`. -/
theorem isObservable_reindex_iff {n n' p : Type*}
    [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    (e : n' ≃ n) (A : Matrix n n ℝ) (C : Matrix p n ℝ) :
    (A.reindex e.symm e.symm).IsObservable (C.reindex (Equiv.refl p) e.symm) ↔
      A.IsObservable C := by
  rw [Matrix.isObservable_iff_forall_eq_zero, Matrix.isObservable_iff_forall_eq_zero]
  have hpow : ∀ k : ℕ, (A.reindex e.symm e.symm) ^ k = (A ^ k).reindex e.symm e.symm := by
    intro k
    induction k with
    | zero => ext i j; simp [Matrix.one_apply]
    | succ k ih =>
      rw [pow_succ, pow_succ, ih]
      ext i j
      simp only [Matrix.mul_apply, Matrix.reindex_apply, Equiv.symm_symm]
      exact Equiv.sum_comp e (fun x ↦ (A ^ k) (e i) x * A x (e j))
  have hCA : ∀ k : ℕ, C.reindex (Equiv.refl p) e.symm * (A.reindex e.symm e.symm) ^ k =
      (C * A ^ k).reindex (Equiv.refl p) e.symm := fun k ↦ by
    rw [hpow k]
    ext i j
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Equiv.symm_symm]
    exact Equiv.sum_comp e (fun x ↦ C i x * (A ^ k) x (e j))
  constructor
  · intro hobs x hx
    have hmul : ∀ k : ℕ, (C.reindex (Equiv.refl p) e.symm * (A.reindex e.symm e.symm) ^ k) *ᵥ
        (fun i ↦ x (e i)) = 0 := fun k ↦ by
      rw [hCA k]
      ext l
      simpa [Matrix.mulVec, dotProduct] using
        (Equiv.sum_comp e (fun a ↦ (C * A ^ k) l a * x a)).trans (congrFun (hx k) l)
    have hxe := hobs (fun i ↦ x (e i)) hmul
    ext a
    have ha := congrFun hxe (e.symm a)
    simpa using ha
  · intro hobs y hy
    have hmul : ∀ k : ℕ, (C * A ^ k) *ᵥ (fun a ↦ y (e.symm a)) = 0 := fun k ↦ by
      ext l
      have hyl := congrFun (hy k) l
      rw [hCA k] at hyl
      change ((C * A ^ k).reindex (Equiv.refl p) e.symm *ᵥ y) l = 0 at hyl
      rw [Matrix.mulVec, dotProduct] at hyl
      have hsum : (∑ i : n', (C * A ^ k) l (e i) * y i) =
          ∑ a : n, (C * A ^ k) l a * y (e.symm a) := by
        simpa using Equiv.sum_comp e (fun a ↦ (C * A ^ k) l a * y (e.symm a))
      change ∑ a : n, (C * A ^ k) l a * y (e.symm a) = 0
      exact hsum.symm.trans (by simpa [Matrix.reindex_apply] using hyl)
    have hy0 := hobs (fun a ↦ y (e.symm a)) hmul
    ext i
    have hi := congrFun hy0 (e i)
    simpa using hi

/-- Reindexing states along an equivalence `e : n' ≃ n` preserves `Matrix.IsControllable`. -/
theorem isControllable_reindex_iff {n n' m : Type*}
    [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype m]
    (e : n' ≃ n) (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    (A.reindex e.symm e.symm).IsControllable (B.reindex e.symm (Equiv.refl m)) ↔
      A.IsControllable B := by
  rw [Matrix.isControllable_iff_isObservable_transpose_field,
    Matrix.isControllable_iff_isObservable_transpose_field]
  have hAt : (A.reindex e.symm e.symm)ᵀ = Aᵀ.reindex e.symm e.symm := rfl
  have hBt : (B.reindex e.symm (Equiv.refl m))ᵀ = Bᵀ.reindex (Equiv.refl m) e.symm := rfl
  rw [hAt, hBt]
  exact isObservable_reindex_iff e Aᵀ Bᵀ

end BlockDiagRealizations

end Papers.arxiv_2211_16291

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

public import Papers.arxiv_2211_16291.RobustStabilityAndCost
public import PaperLib.Analysis.Matrix.HurwitzLyapunov

import PaperLib.Optimization.Control.Controllability.Hautus

/-!
# Similarity Invariance for Linear State-Space Realizations

This module establishes that invertible state-space coordinate transformations
`(A, B, C, D) ↦ (T A T⁻¹, T B, C T⁻¹, D)` preserve:

1. Transfer matrices `transferMatrix` and `transferMatrixWithFeedthrough`.
2. Characteristic polynomials (`charpoly_conj_eq`) and Hurwitz stability
   (`isHurwitzStable_conj_iff`).
3. Kalman observability, controllability, continuous stabilizability, and detectability.
4. Infinite-horizon controllability Gramians (`infiniteControllabilityGramian_conj`,
   `arxiv.tex` Appendix A).
-/

@[expose] public section

noncomputable section

open Complex Matrix Polynomial
open scoped Matrix

namespace Papers.arxiv_2211_16291

section SimilarityInvariance

private lemma map_mul_real_rat {α β γ : Type*} [Fintype β]
    (A : Matrix α β ℝ) (B : Matrix β γ ℝ) :
    (A * B).map (algebraMap ℝ (RatFunc ℝ)) =
      A.map (algebraMap ℝ (RatFunc ℝ)) * B.map (algebraMap ℝ (RatFunc ℝ)) := by
  ext i j; simp [Matrix.mul_apply]

/-- Mapping a real matrix product entrywise into `ℂ` commutes with matrix multiplication. -/
theorem map_mul_real_complex {α β γ : Type*} [Fintype β]
    (A : Matrix α β ℝ) (B : Matrix β γ ℝ) :
    (A * B).map (algebraMap ℝ ℂ) =
      A.map (algebraMap ℝ ℂ) * B.map (algebraMap ℝ ℂ) := by
  ext i j; simp [Matrix.mul_apply]

private lemma map_one_real_rat {n : Type*} [DecidableEq n] :
    (1 : Matrix n n ℝ).map (algebraMap ℝ (RatFunc ℝ)) = 1 := by
  ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

/-- If `T` is a matrix unit, then `(T⁻¹)ᵀ` is also a unit. -/
theorem isUnit_transpose_inv_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {T : Matrix n n ℝ} (hT : IsUnit T) : IsUnit (T⁻¹)ᵀ := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
  exact isUnit_det_of_left_inverse
    (Matrix.mul_nonsing_inv T ((Matrix.isUnit_iff_isUnit_det T).mp hT))

/-- For an invertible matrix `T`, `((T⁻¹)ᵀ)⁻¹ = Tᵀ`. -/
theorem transpose_inv_inv_eq_transpose {n : Type*} [Fintype n] [DecidableEq n]
    {T : Matrix n n ℝ} (hT : IsUnit T) : ((T⁻¹)ᵀ)⁻¹ = Tᵀ := by
  rw [← Matrix.transpose_nonsing_inv,
    Matrix.nonsing_inv_nonsing_inv T ((Matrix.isUnit_iff_isUnit_det T).mp hT)]

/-- State-space similarity `(T * A * T⁻¹, T * B, C * T⁻¹)` leaves `transferMatrix` invariant. -/
theorem transferMatrix_conj_eq {n m p : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    {T : Matrix n n ℝ} (hT : IsUnit T) :
    transferMatrix (T * A * T⁻¹) (T * B) (C * T⁻¹) = transferMatrix A B C := by
  classical
  set φ : ℝ →+* RatFunc ℝ := algebraMap ℝ (RatFunc ℝ)
  set s : RatFunc ℝ := RatFunc.X
  set Tr : Matrix n n (RatFunc ℝ) := T.map φ
  set Tinv : Matrix n n (RatFunc ℝ) := T⁻¹.map φ
  have hTTinv : Tr * Tinv = 1 := by
    rw [← map_mul_real_rat, Matrix.mul_nonsing_inv T ((Matrix.isUnit_iff_isUnit_det T).mp hT),
      map_one_real_rat]
  have hTinvT : Tinv * Tr = 1 := by
    rw [← map_mul_real_rat, Matrix.nonsing_inv_mul T ((Matrix.isUnit_iff_isUnit_det T).mp hT),
      map_one_real_rat]
  set M_A : Matrix n n (RatFunc ℝ) := s • (1 : Matrix n n (RatFunc ℝ)) - A.map φ
  set M_B : Matrix n n (RatFunc ℝ) :=
    s • (1 : Matrix n n (RatFunc ℝ)) - (T * A * T⁻¹).map φ
  have hMA_u : IsUnit M_A := (Matrix.isUnit_iff_isUnit_det M_A).mpr (isUnit_X_smul_one_sub_det A)
  have hMB_u : IsUnit M_B :=
    (Matrix.isUnit_iff_isUnit_det M_B).mpr (isUnit_X_smul_one_sub_det (T * A * T⁻¹))
  have hTconj : (T * A * T⁻¹).map φ = Tr * A.map φ * Tinv := by
    rw [map_mul_real_rat, map_mul_real_rat]
  have hMB_eq : M_B = Tr * M_A * Tinv := by
    calc M_B
        = s • (Tr * Tinv) - Tr * A.map φ * Tinv := by
          dsimp only [M_B]; rw [hTTinv, hTconj]
      _ = Tr * (s • (1 : Matrix n n (RatFunc ℝ))) * Tinv - Tr * A.map φ * Tinv := by
          rw [Matrix.mul_smul, Matrix.mul_one, smul_mul_assoc]
      _ = Tr * M_A * Tinv := by
          simp only [M_A, Matrix.mul_sub, Matrix.sub_mul]
  have hMB_inv : M_B⁻¹ = Tr * M_A⁻¹ * Tinv := by
    have hprod : M_B * (Tr * M_A⁻¹ * Tinv) = 1 := by
      calc M_B * (Tr * M_A⁻¹ * Tinv)
          = Tr * M_A * (Tinv * Tr) * M_A⁻¹ * Tinv := by
            rw [hMB_eq]; simp only [Matrix.mul_assoc]
        _ = Tr * (M_A * M_A⁻¹) * Tinv := by
            rw [hTinvT, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Tr * 1 * Tinv := by
            rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hMA_u)]
        _ = 1 := by rw [Matrix.mul_one, hTTinv]
    calc M_B⁻¹ = M_B⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = M_B⁻¹ * (M_B * (Tr * M_A⁻¹ * Tinv)) := by rw [hprod]
      _ = (M_B⁻¹ * M_B) * (Tr * M_A⁻¹ * Tinv) := (Matrix.mul_assoc _ _ _).symm
      _ = Tr * M_A⁻¹ * Tinv := by
          rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hMB_u), Matrix.one_mul]
  rw [transferMatrix_def, transferMatrix_def, map_mul_real_rat C T⁻¹, map_mul_real_rat T B]
  change C.map φ * Tinv * M_B⁻¹ * (Tr * B.map φ) = C.map φ * M_A⁻¹ * B.map φ
  rw [hMB_inv]
  calc C.map φ * Tinv * (Tr * M_A⁻¹ * Tinv) * (Tr * B.map φ)
      = C.map φ * (Tinv * Tr) * M_A⁻¹ * (Tinv * Tr) * B.map φ := by
        simp only [Matrix.mul_assoc]
    _ = C.map φ * M_A⁻¹ * B.map φ := by rw [hTinvT, Matrix.mul_one, Matrix.mul_one]

/-- Similarity leaves `transferMatrixWithFeedthrough` invariant. -/
theorem transferMatrixWithFeedthrough_conj_eq {n m p : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ)
    {T : Matrix n n ℝ} (hT : IsUnit T) :
    transferMatrixWithFeedthrough (T * A * T⁻¹) (T * B) (C * T⁻¹) D =
      transferMatrixWithFeedthrough A B C D := by
  change transferMatrix (T * A * T⁻¹) (T * B) (C * T⁻¹) +
      D.map (algebraMap ℝ (RatFunc ℝ)) =
    transferMatrix A B C + D.map (algebraMap ℝ (RatFunc ℝ))
  rw [transferMatrix_conj_eq A B C hT]

/-- Invertible conjugation preserves `Matrix.charpoly`. -/
theorem charpoly_conj_eq {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) {T : Matrix n n ℝ} (hT : IsUnit T) :
    (T * A * T⁻¹).charpoly = A.charpoly := by
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul T ((Matrix.isUnit_iff_isUnit_det T).mp hT), Matrix.one_mul]

/-- Invertible conjugation preserves `Matrix.IsHurwitzStable`. -/
theorem isHurwitzStable_conj_iff {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) {T : Matrix n n ℝ} (hT : IsUnit T) :
    (T * A * T⁻¹).IsHurwitzStable ↔ A.IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff, Matrix.isHurwitzStable_iff, charpoly_conj_eq A hT]

/-- Invertible state transformation preserves `Matrix.IsObservable`. -/
theorem isObservable_conj_iff {n p : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (C : Matrix p n ℝ) {T : Matrix n n ℝ} (hT : IsUnit T) :
    (T * A * T⁻¹).IsObservable (C * T⁻¹) ↔ A.IsObservable C := by
  rw [Matrix.isObservable_iff_forall_eq_zero, Matrix.isObservable_iff_forall_eq_zero]
  have hT_r : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv T ((Matrix.isUnit_iff_isUnit_det T).mp hT)
  have hT_l : T⁻¹ * T = 1 := Matrix.nonsing_inv_mul T ((Matrix.isUnit_iff_isUnit_det T).mp hT)
  have hpow : ∀ k : ℕ, (T * A * T⁻¹) ^ k = T * A ^ k * T⁻¹ := fun k ↦ by
    induction k with
    | zero => simpa using hT_r.symm
    | succ k ih =>
      calc (T * A * T⁻¹) ^ (k + 1)
          = (T * A * T⁻¹) ^ k * (T * A * T⁻¹) := pow_succ _ k
        _ = (T * A ^ k * T⁻¹) * (T * A * T⁻¹) := by rw [ih]
        _ = T * (A ^ k * (T⁻¹ * T) * A) * T⁻¹ := by simp only [Matrix.mul_assoc]
        _ = T * A ^ (k + 1) * T⁻¹ := by
            rw [hT_l, Matrix.mul_one, ← pow_succ]
  have hC : ∀ k : ℕ, C * T⁻¹ * (T * A * T⁻¹) ^ k = C * A ^ k * T⁻¹ := fun k ↦ by
    rw [hpow k]
    calc C * T⁻¹ * (T * A ^ k * T⁻¹)
        = C * (T⁻¹ * T) * A ^ k * T⁻¹ := by simp only [Matrix.mul_assoc]
      _ = C * A ^ k * T⁻¹ := by rw [hT_l, Matrix.mul_one]
  constructor
  · intro hobs x hx
    have hmul : ∀ k : ℕ, (C * T⁻¹ * (T * A * T⁻¹) ^ k) *ᵥ (T *ᵥ x) = 0 := fun k ↦ by
      rw [hC k, Matrix.mulVec_mulVec x (C * A ^ k * T⁻¹) T, Matrix.mul_assoc (C * A ^ k), hT_l,
        Matrix.mul_one, hx k]
    have hTx0 := hobs (T *ᵥ x) hmul
    calc x = (T⁻¹ * T) *ᵥ x := by rw [hT_l, Matrix.one_mulVec]
      _ = T⁻¹ *ᵥ (T *ᵥ x) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hTx0, Matrix.mulVec_zero]
  · intro hobs y hy
    have hmul : ∀ k : ℕ, (C * A ^ k) *ᵥ (T⁻¹ *ᵥ y) = 0 := fun k ↦ by
      have hk := hy k
      rw [hC k, ← Matrix.mulVec_mulVec] at hk
      exact hk
    have hTinvy0 := hobs (T⁻¹ *ᵥ y) hmul
    calc y = (T * T⁻¹) *ᵥ y := by rw [hT_r, Matrix.one_mulVec]
      _ = T *ᵥ (T⁻¹ *ᵥ y) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hTinvy0, Matrix.mulVec_zero]

/-- Invertible state transformation preserves `Matrix.IsControllable`. -/
theorem isControllable_conj_iff {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {T : Matrix n n ℝ} (hT : IsUnit T) :
    (T * A * T⁻¹).IsControllable (T * B) ↔ A.IsControllable B := by
  rw [Matrix.isControllable_iff_isObservable_transpose_field,
    Matrix.isControllable_iff_isObservable_transpose_field, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_mul, ← Matrix.mul_assoc (T⁻¹)ᵀ]
  have hT_inv := isUnit_transpose_inv_of_isUnit hT
  have hTT_inv := transpose_inv_inv_eq_transpose hT
  simpa [hTT_inv] using isObservable_conj_iff Aᵀ Bᵀ hT_inv

/-- Invertible state transformation preserves continuous stabilizability. -/
theorem isContinuousStabilizable_conj_iff {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {T : Matrix n n ℝ} (hT : IsUnit T) :
    (T * A * T⁻¹).IsContinuousStabilizable (T * B) ↔ A.IsContinuousStabilizable B := by
  rw [Matrix.isContinuousStabilizable_iff, Matrix.isContinuousStabilizable_iff]
  constructor
  · rintro ⟨K, hK⟩
    refine ⟨K * T, ?_⟩
    have heq : T * (A + B * (K * T)) * T⁻¹ = T * A * T⁻¹ + T * B * K := by
      have h1 : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv T ((Matrix.isUnit_iff_isUnit_det T).mp hT)
      rw [Matrix.mul_add, Matrix.add_mul]
      congr 1
      calc T * (B * (K * T)) * T⁻¹
          = T * B * K * (T * T⁻¹) := by simp only [Matrix.mul_assoc]
        _ = T * B * K := by rw [h1, Matrix.mul_one]
    rwa [← heq, isHurwitzStable_conj_iff _ hT] at hK
  · rintro ⟨K, hK⟩
    refine ⟨K * T⁻¹, ?_⟩
    have heq : T * (A + B * K) * T⁻¹ = T * A * T⁻¹ + T * B * (K * T⁻¹) := by
      rw [Matrix.mul_add, Matrix.add_mul]
      simp only [Matrix.mul_assoc]
    rwa [← heq, isHurwitzStable_conj_iff _ hT]

/-- Invertible state transformation preserves continuous detectability. -/
theorem isContinuousDetectable_conj_iff {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (A : Matrix n n ℝ) (C : Matrix p n ℝ) {T : Matrix n n ℝ} (hT : IsUnit T) :
    (T * A * T⁻¹).IsContinuousDetectable (C * T⁻¹) ↔ A.IsContinuousDetectable C := by
  rw [Matrix.isContinuousDetectable_iff, Matrix.isContinuousDetectable_iff]
  constructor
  · rintro ⟨L, hL⟩
    refine ⟨T⁻¹ * L, ?_⟩
    have heq : T * (A + (T⁻¹ * L) * C) * T⁻¹ = T * A * T⁻¹ + L * (C * T⁻¹) := by
      have h1 : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv T ((Matrix.isUnit_iff_isUnit_det T).mp hT)
      rw [Matrix.mul_add, Matrix.add_mul]
      congr 1
      calc T * (T⁻¹ * L * C) * T⁻¹
          = (T * T⁻¹) * L * (C * T⁻¹) := by simp only [Matrix.mul_assoc]
        _ = L * (C * T⁻¹) := by rw [h1, Matrix.one_mul]
    rwa [← heq, isHurwitzStable_conj_iff _ hT] at hL
  · rintro ⟨L, hL⟩
    refine ⟨T * L, ?_⟩
    have heq : T * (A + L * C) * T⁻¹ = T * A * T⁻¹ + (T * L) * (C * T⁻¹) := by
      rw [Matrix.mul_add, Matrix.add_mul]
      simp only [Matrix.mul_assoc]
    rwa [← heq, isHurwitzStable_conj_iff _ hT]

/-- Under Hurwitz stability and invertible state transformation `T`, the infinite-horizon
controllability Gramian transforms as `W̃_c = T * W_c * Tᵀ`. -/
theorem infiniteControllabilityGramian_conj {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (B : Matrix n m ℝ)
    {T : Matrix n n ℝ} (hT : IsUnit T) :
    Matrix.infiniteControllabilityGramian (T * A * T⁻¹) (T * B) =
      T * Matrix.infiniteControllabilityGramian A B * Tᵀ := by
  set W := Matrix.infiniteControllabilityGramian A B
  have hW : A * W + W * Aᵀ = -(B * Bᵀ) :=
    hA.mul_infiniteControllabilityGramian_add_mul_transpose B
  have hlyap : (T * A * T⁻¹) * (T * W * Tᵀ) + (T * W * Tᵀ) * (T * A * T⁻¹)ᵀ =
      -((T * B) * (T * B)ᵀ) := by
    have hL : (T * A * T⁻¹) * (T * W * Tᵀ) = T * (A * W) * Tᵀ := by
      calc (T * A * T⁻¹) * (T * W * Tᵀ)
          = T * A * (T⁻¹ * T) * W * Tᵀ := by simp only [Matrix.mul_assoc]
        _ = T * (A * W) * Tᵀ := by
            rw [Matrix.nonsing_inv_mul T ((Matrix.isUnit_iff_isUnit_det T).mp hT), Matrix.mul_one]
            simp only [Matrix.mul_assoc]
    have hR : (T * W * Tᵀ) * (T * A * T⁻¹)ᵀ = T * (W * Aᵀ) * Tᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul]
      calc (T * W * Tᵀ) * ((T⁻¹)ᵀ * (Aᵀ * Tᵀ))
          = T * W * (Tᵀ * (T⁻¹)ᵀ) * Aᵀ * Tᵀ := by simp only [Matrix.mul_assoc]
        _ = T * (W * Aᵀ) * Tᵀ := by
            rw [← Matrix.transpose_mul,
              Matrix.nonsing_inv_mul T ((Matrix.isUnit_iff_isUnit_det T).mp hT),
              Matrix.transpose_one, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
    rw [hL, hR, ← Matrix.add_mul, ← Matrix.mul_add, hW]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.transpose_mul, Matrix.mul_assoc]
  have hconj := (isHurwitzStable_conj_iff A hT).mpr hA
  exact (hconj.eq_infiniteControllabilityGramian_of_mul_add_mul_transpose_eq hlyap).symm

end SimilarityInvariance

end Papers.arxiv_2211_16291

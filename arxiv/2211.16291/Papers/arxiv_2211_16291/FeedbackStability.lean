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

public import PaperLib.Optimization.Control.Riccati.ContinuousExistence
public import Papers.arxiv_2211_16291.MixedNormsAndSmallGain

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Closed-Loop Feedback Realizations, Characteristic Polynomials, and Internal Stability

This module formalizes the closed-loop state-space interconnection, transfer-matrix identity,
characteristic-polynomial factorization, decoupling stabilizability/detectability preservation,
and the frequency-domain equivalence of internal stability (`arxiv.tex` Section 2, equations
(4) and (6), Lemma 1).
-/

@[expose] public section

noncomputable section

open Complex Filter Polynomial Topology
open scoped Matrix

namespace Papers.arxiv_2211_16291

/-! ### 1. Closed-Loop State Space and Transfer Matrix -/

section ClosedLoopDefinitions

variable {n m p q : Type*}

/-- Closed-loop state matrix `A_cl` of plant `(A, B, C)` with dynamic controller
`(A_K, B_K, C_K)` (`arxiv.tex` (4)). -/
def closedLoopA [Fintype m] [Fintype p] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) (A_K : Matrix q q ℝ) (B_K : Matrix q p ℝ) (C_K : Matrix m q ℝ) :
    Matrix (n ⊕ q) (n ⊕ q) ℝ :=
  Matrix.fromBlocks A (B * C_K) (B_K * C) A_K

theorem closedLoopA_def [Fintype m] [Fintype p] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) (A_K : Matrix q q ℝ) (B_K : Matrix q p ℝ) (C_K : Matrix m q ℝ) :
    closedLoopA A B C A_K B_K C_K = Matrix.fromBlocks A (B * C_K) (B_K * C) A_K :=
  rfl

/-- Closed-loop noise input matrix `B_cl = diag(B, B_K)` mapping `(w, v)` to `(x, ξ)`. -/
def closedLoopB (B : Matrix n m ℝ) (B_K : Matrix q p ℝ) : Matrix (n ⊕ q) (m ⊕ p) ℝ :=
  Matrix.fromBlocks B 0 0 B_K

theorem closedLoopB_def (B : Matrix n m ℝ) (B_K : Matrix q p ℝ) :
    closedLoopB B B_K = Matrix.fromBlocks B 0 0 B_K :=
  rfl

/-- Closed-loop performance output matrix `C_cl = diag(C, C_K)` mapping `(x, ξ)` to `(Cx, u)`. -/
def closedLoopC (C : Matrix p n ℝ) (C_K : Matrix m q ℝ) : Matrix (p ⊕ m) (n ⊕ q) ℝ :=
  Matrix.fromBlocks C 0 0 C_K

theorem closedLoopC_def (C : Matrix p n ℝ) (C_K : Matrix m q ℝ) :
    closedLoopC C C_K = Matrix.fromBlocks C 0 0 C_K :=
  rfl

/-- A dynamic controller `(A_K, B_K, C_K)` internally stabilizes `(A, B, C)` iff `closedLoopA` is
Hurwitz stable (`arxiv.tex` (5)). -/
def IsInternallyStabilizing [Fintype n] [Fintype q] [DecidableEq n] [DecidableEq q]
    [Fintype m] [Fintype p] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (A_K : Matrix q q ℝ) (B_K : Matrix q p ℝ) (C_K : Matrix m q ℝ) : Prop :=
  (closedLoopA A B C A_K B_K C_K).IsHurwitzStable

theorem isInternallyStabilizing_def [Fintype n] [Fintype q] [DecidableEq n] [DecidableEq q]
    [Fintype m] [Fintype p] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (A_K : Matrix q q ℝ) (B_K : Matrix q p ℝ) (C_K : Matrix m q ℝ) :
    IsInternallyStabilizing A B C A_K B_K C_K =
      (closedLoopA A B C A_K B_K C_K).IsHurwitzStable :=
  rfl

/-- Closed-loop transfer matrix `T(G, K)` from `(w, v)` to `(ỹ, u)` (`arxiv.tex` (6)). -/
def closedLoopTransfer [Fintype m] [Fintype p] [DecidableEq p]
    (G : Matrix p m (RatFunc ℝ)) (K : Matrix m p (RatFunc ℝ)) :
    Matrix (p ⊕ m) (m ⊕ p) (RatFunc ℝ) :=
  Matrix.fromBlocks
    ((1 - G * K)⁻¹ * G) ((1 - G * K)⁻¹ * G * K)
    (K * (1 - G * K)⁻¹ * G) (K * (1 - G * K)⁻¹)

theorem closedLoopTransfer_def [Fintype m] [Fintype p] [DecidableEq p]
    (G : Matrix p m (RatFunc ℝ)) (K : Matrix m p (RatFunc ℝ)) :
    closedLoopTransfer G K = Matrix.fromBlocks
      ((1 - G * K)⁻¹ * G) ((1 - G * K)⁻¹ * G * K)
      (K * (1 - G * K)⁻¹ * G) (K * (1 - G * K)⁻¹) :=
  rfl

end ClosedLoopDefinitions

/-! ### 2. Closed-Loop Transfer Identity and Characteristic Polynomial -/

section ClosedLoopAlgebra

private lemma map_fromBlocks {α β γ δ R S : Type*} [NonAssocSemiring R] [NonAssocSemiring S]
    (f : R →+* S) (A : Matrix α γ R) (B : Matrix α δ R) (C : Matrix β γ R) (D : Matrix β δ R) :
    (Matrix.fromBlocks A B C D).map f =
      Matrix.fromBlocks (A.map f) (B.map f) (C.map f) (D.map f) := by
  ext (i | i) (j | j) <;> simp

private lemma map_mul_rat {α β γ : Type*} [Fintype β]
    (A : Matrix α β ℝ) (B : Matrix β γ ℝ) :
    (A * B).map (algebraMap ℝ (RatFunc ℝ)) =
      A.map (algebraMap ℝ (RatFunc ℝ)) * B.map (algebraMap ℝ (RatFunc ℝ)) := by
  ext i j
  simp [Matrix.mul_apply, map_sum, map_mul]

/-- If `G : Matrix p m (RatFunc ℝ)` is strictly proper and `K : Matrix m p (RatFunc ℝ)` is
proper, then `1 - G * K` and `1 - K * G` are invertible with proper inverses. -/
theorem isUnit_one_sub_feedback {p m : Type*} [Fintype p] [DecidableEq p] [Fintype m]
    [DecidableEq m] {G : Matrix p m (RatFunc ℝ)} {K : Matrix m p (RatFunc ℝ)}
    (hG : IsStrictlyProper G) (hK : IsProper K) :
    IsUnit (1 - G * K) ∧ IsProper (1 - G * K)⁻¹ ∧ IsUnit (1 - K * G) ∧ IsProper (1 - K * G)⁻¹ := by
  have h1 :=
    isUnit_one_sub_and_isProper_inv_of_isStrictlyProper (isStrictlyProper_mul_isProper hG hK)
  have h2 :=
    isUnit_one_sub_and_isProper_inv_of_isStrictlyProper (isProper_mul_isStrictlyProper hK hG)
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

/-- Sylvester's determinant identity `det (1 - A * B) = det (1 - B * A)` over a commutative ring.
-/
theorem det_one_sub_mul_comm {p q R : Type*} [Fintype p] [DecidableEq p] [Fintype q]
    [DecidableEq q] [CommRing R] (A : Matrix p q R) (B : Matrix q p R) :
    (1 - A * B).det = (1 - B * A).det := by
  let : Invertible (1 : Matrix p p R) := invertibleOne
  let : Invertible (1 : Matrix q q R) := invertibleOne
  have h1 := Matrix.det_fromBlocks₁₁ (1 : Matrix p p R) A B (1 : Matrix q q R)
  have h2 := Matrix.det_fromBlocks₂₂ (1 : Matrix p p R) A B (1 : Matrix q q R)
  simp only [Matrix.det_one, invOf_one, Matrix.mul_one, one_mul] at h1 h2
  exact h2.symm.trans h1

/-- The closed-loop state-space transfer matrix `transferMatrix A_cl B_cl C_cl` equals
`closedLoopTransfer G K` algebraically over `RatFunc ℝ`. -/
theorem transferMatrix_closedLoop_eq {n q m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype q] [DecidableEq q] [Fintype m] [Fintype p] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (A_K : Matrix q q ℝ) (B_K : Matrix q p ℝ) (C_K : Matrix m q ℝ) :
    transferMatrix (closedLoopA A B C A_K B_K C_K) (closedLoopB B B_K) (closedLoopC C C_K) =
      closedLoopTransfer (transferMatrix A B C) (transferMatrix A_K B_K C_K) := by
  classical
  set φ : ℝ →+* RatFunc ℝ := algebraMap ℝ (RatFunc ℝ)
  set s : RatFunc ℝ := RatFunc.X
  set M_G : Matrix n n (RatFunc ℝ) := s • (1 : Matrix n n (RatFunc ℝ)) - A.map φ
  set M_K : Matrix q q (RatFunc ℝ) := s • (1 : Matrix q q (RatFunc ℝ)) - A_K.map φ
  set M_cl : Matrix (n ⊕ q) (n ⊕ q) (RatFunc ℝ) :=
    s • (1 : Matrix (n ⊕ q) (n ⊕ q) (RatFunc ℝ)) - (closedLoopA A B C A_K B_K C_K).map φ
  set Br := B.map φ
  set Cr := C.map φ
  set BKr := B_K.map φ
  set CKr := C_K.map φ
  set G := transferMatrix A B C
  set K := transferMatrix A_K B_K C_K
  have hMG_u : IsUnit M_G := (Matrix.isUnit_iff_isUnit_det M_G).mpr (isUnit_X_smul_one_sub_det A)
  have hMK_u : IsUnit M_K := (Matrix.isUnit_iff_isUnit_det M_K).mpr (isUnit_X_smul_one_sub_det A_K)
  have hMcl_u : IsUnit M_cl :=
    (Matrix.isUnit_iff_isUnit_det M_cl).mpr
      (isUnit_X_smul_one_sub_det (closedLoopA A B C A_K B_K C_K))
  have h1GK_u : IsUnit (1 - G * K) :=
    (isUnit_one_sub_feedback (isStrictlyProper_transferMatrix A B C)
      (isStrictlyProper_transferMatrix A_K B_K C_K).isProper).1
  set Y : Matrix p p (RatFunc ℝ) := (1 - G * K)⁻¹
  set X : Matrix p m (RatFunc ℝ) := Y * G
  have hY_left : (1 - G * K) * Y = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h1GK_u)
  have hY_right : Y * (1 - G * K) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp h1GK_u)
  have hMG_mul : M_G * M_G⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hMG_u)
  have hMK_mul : M_K * M_K⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hMK_u)
  have hY_id : 1 + G * K * Y = Y := by
    calc 1 + G * K * Y = (1 - G * K) * Y + G * K * Y := by rw [hY_left]
      _ = ((1 - G * K) + G * K) * Y := by rw [← Matrix.add_mul]
      _ = Y := by simp
  have hGKY : G * K * Y = Y * G * K := by
    calc G * K * Y = (1 - (1 - G * K)) * Y := by simp
      _ = Y - (1 - G * K) * Y := by rw [Matrix.sub_mul, Matrix.one_mul]
      _ = Y - 1 := by rw [hY_left]
      _ = Y - Y * (1 - G * K) := by rw [hY_right]
      _ = Y - (Y - Y * (G * K)) := by rw [Matrix.mul_sub, Matrix.mul_one]
      _ = Y * (G * K) := sub_sub_cancel _ _
      _ = Y * G * K := by rw [Matrix.mul_assoc]
  have hGX : G + G * K * X = X := by
    calc G + G * K * X = G + G * K * (Y * G) := rfl
      _ = G + G * K * Y * G := by rw [← Matrix.mul_assoc]
      _ = (1 + G * K * Y) * G := by rw [Matrix.add_mul, Matrix.one_mul]
      _ = Y * G := by rw [hY_id]
  have hMcl_blocks : M_cl = Matrix.fromBlocks M_G (-(Br * CKr)) (-(BKr * Cr)) M_K := by
    dsimp only [M_cl, M_G, M_K, Br, Cr, BKr, CKr, φ]
    rw [closedLoopA_def, map_fromBlocks, map_mul_rat, map_mul_rat]
    ext (i | i) (j | j) <;>
      simp [Matrix.one_apply, RatFunc.algebraMap_eq_C]
  have hB_blocks : (closedLoopB B B_K).map φ = Matrix.fromBlocks Br 0 0 BKr := by
    rw [closedLoopB_def, map_fromBlocks]
    simp [Br, BKr]
  have hC_blocks : (closedLoopC C C_K).map φ = Matrix.fromBlocks Cr 0 0 CKr := by
    rw [closedLoopC_def, map_fromBlocks]
    simp [Cr, CKr]
  set Z₁₁ := M_G⁻¹ * Br * (1 + K * X)
  set Z₁₂ := M_G⁻¹ * Br * (K * Y)
  set Z₂₁ := M_K⁻¹ * BKr * X
  set Z₂₂ := M_K⁻¹ * BKr * Y
  set Z : Matrix (n ⊕ q) (m ⊕ p) (RatFunc ℝ) := Matrix.fromBlocks Z₁₁ Z₁₂ Z₂₁ Z₂₂
  have hG_eq : Cr * M_G⁻¹ * Br = G := rfl
  have hK_eq : CKr * M_K⁻¹ * BKr = K := rfl
  have hMZ : M_cl * Z = (closedLoopB B B_K).map φ := by
    rw [hMcl_blocks, hB_blocks, Matrix.fromBlocks_multiply]
    congr 1
    · calc M_G * Z₁₁ + -(Br * CKr) * Z₂₁
          = (M_G * M_G⁻¹) * Br * (1 + K * X) - Br * (CKr * M_K⁻¹ * BKr) * X := by
            simp only [Z₁₁, Z₂₁, Matrix.neg_mul, ← Matrix.mul_assoc]
            abel
        _ = Br * (1 + K * X) - Br * K * X := by rw [hMG_mul, Matrix.one_mul, hK_eq]
        _ = Br := by rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc]; abel
    · calc M_G * Z₁₂ + -(Br * CKr) * Z₂₂
          = (M_G * M_G⁻¹) * Br * (K * Y) - Br * (CKr * M_K⁻¹ * BKr) * Y := by
            simp only [Z₁₂, Z₂₂, Matrix.neg_mul, ← Matrix.mul_assoc]
            abel
        _ = Br * (K * Y) - Br * K * Y := by rw [hMG_mul, Matrix.one_mul, hK_eq]
        _ = 0 := by rw [Matrix.mul_assoc, sub_self]
    · calc -(BKr * Cr) * Z₁₁ + M_K * Z₂₁
          = -(BKr * (Cr * M_G⁻¹ * Br) * (1 + K * X)) + (M_K * M_K⁻¹) * BKr * X := by
            simp only [Z₁₁, Z₂₁, Matrix.neg_mul, ← Matrix.mul_assoc]
        _ = -(BKr * G * (1 + K * X)) + BKr * X := by rw [hG_eq, hMK_mul, Matrix.one_mul]
        _ = -(BKr * (G + G * K * X)) + BKr * X := by
            rw [Matrix.mul_assoc BKr G (1 + K * X), Matrix.mul_add, Matrix.mul_one,
              ← Matrix.mul_assoc G K X]
        _ = -(BKr * X) + BKr * X := by rw [hGX]
        _ = 0 := neg_add_cancel _
    · calc -(BKr * Cr) * Z₁₂ + M_K * Z₂₂
          = -(BKr * (Cr * M_G⁻¹ * Br) * (K * Y)) + (M_K * M_K⁻¹) * BKr * Y := by
            simp only [Z₁₂, Z₂₂, Matrix.neg_mul, ← Matrix.mul_assoc]
        _ = -(BKr * (G * K * Y)) + BKr * Y := by
            rw [hG_eq, hMK_mul, Matrix.one_mul, Matrix.mul_assoc BKr G (K * Y),
              ← Matrix.mul_assoc G K Y]
        _ = BKr * Y - BKr * (G * K * Y) := neg_add_eq_sub _ _
        _ = BKr * (Y - G * K * Y) := (Matrix.mul_sub _ _ _).symm
        _ = BKr * ((1 - G * K) * Y) := by rw [Matrix.sub_mul, Matrix.one_mul]
        _ = BKr := by rw [hY_left, Matrix.mul_one]
  have hZ_eq : M_cl⁻¹ * (closedLoopB B B_K).map φ = Z := by
    calc M_cl⁻¹ * (closedLoopB B B_K).map φ
        = M_cl⁻¹ * (M_cl * Z) := by rw [hMZ]
      _ = (M_cl⁻¹ * M_cl) * Z := by rw [Matrix.mul_assoc]
      _ = Z := by
          rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hMcl_u), Matrix.one_mul]
  rw [transferMatrix_def]
  change (closedLoopC C C_K).map φ * M_cl⁻¹ * (closedLoopB B B_K).map φ = closedLoopTransfer G K
  rw [Matrix.mul_assoc, hZ_eq, hC_blocks, closedLoopTransfer_def, Matrix.fromBlocks_multiply]
  congr 1
  · rw [Matrix.zero_mul, add_zero]
    calc Cr * Z₁₁
        = (Cr * M_G⁻¹ * Br) * (1 + K * X) := by simp [Z₁₁, ← Matrix.mul_assoc]
      _ = G + G * K * X := by rw [hG_eq, Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc]
      _ = X := hGX
  · rw [Matrix.zero_mul, add_zero]
    calc Cr * Z₁₂
        = (Cr * M_G⁻¹ * Br) * (K * Y) := by simp [Z₁₂, ← Matrix.mul_assoc]
      _ = G * K * Y := by rw [hG_eq, ← Matrix.mul_assoc]
      _ = Y * G * K := hGKY
  · rw [Matrix.zero_mul, zero_add]
    simp only [Z₂₁, ← Matrix.mul_assoc, hK_eq, X, Y]
  · rw [Matrix.zero_mul, zero_add]
    simp only [Z₂₂, ← Matrix.mul_assoc, hK_eq, Y]

private lemma det_fromBlocks_feedback_aux {n q m p F : Type*}
    [Fintype n] [DecidableEq n] [Fintype q] [DecidableEq q] [Fintype m]
    [Fintype p] [DecidableEq p] [Field F]
    (M_G : Matrix n n F) (M_K : Matrix q q F) (Br : Matrix n m F) (Cr : Matrix p n F)
    (BKr : Matrix q p F) (CKr : Matrix m q F) (hMG : IsUnit M_G) (hMK : IsUnit M_K) :
    (Matrix.fromBlocks M_G (-(Br * CKr)) (-(BKr * Cr)) M_K).det =
      M_G.det * M_K.det * (1 - (Cr * M_G⁻¹ * Br) * (CKr * M_K⁻¹ * BKr)).det := by
  classical
  let : Invertible M_G := Matrix.invertibleOfIsUnitDet M_G ((Matrix.isUnit_iff_isUnit_det _).mp hMG)
  have hMG_invOf : ⅟M_G = M_G⁻¹ := Matrix.invOf_eq_nonsing_inv M_G
  have hMK_mul : M_K * M_K⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hMK)
  have hschur := Matrix.det_fromBlocks₁₁ M_G (-(Br * CKr)) (-(BKr * Cr)) M_K
  rw [hMG_invOf] at hschur
  have hinner : M_K - (-(BKr * Cr)) * M_G⁻¹ * (-(Br * CKr)) =
      M_K * (1 - M_K⁻¹ * BKr * (Cr * M_G⁻¹ * Br) * CKr) := by
    calc M_K - -(BKr * Cr) * M_G⁻¹ * -(Br * CKr)
        = M_K - (M_K * M_K⁻¹) * (BKr * (Cr * M_G⁻¹ * Br) * CKr) := by
          rw [hMK_mul, Matrix.one_mul]
          simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
      _ = M_K * (1 - M_K⁻¹ * BKr * (Cr * M_G⁻¹ * Br) * CKr) := by
          rw [Matrix.mul_sub, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
  rw [hschur, hinner, Matrix.det_mul, mul_assoc]
  congr 2
  have hsyl1 := det_one_sub_mul_comm (M_K⁻¹ * BKr * (Cr * M_G⁻¹ * Br)) CKr
  have hrew1 : CKr * (M_K⁻¹ * BKr * (Cr * M_G⁻¹ * Br)) =
      (CKr * M_K⁻¹ * BKr) * (Cr * M_G⁻¹ * Br) := by
    simp only [Matrix.mul_assoc]
  rw [show M_K⁻¹ * BKr * (Cr * M_G⁻¹ * Br) * CKr =
      (M_K⁻¹ * BKr * (Cr * M_G⁻¹ * Br)) * CKr from rfl,
    hsyl1, hrew1, det_one_sub_mul_comm]

/-- Factorization of `(closedLoopA A B C A_K B_K C_K).charpoly` over `RatFunc ℝ`:
`charpoly(A_cl) = charpoly(A) * charpoly(A_K) * det(1 - G * K)`. -/
theorem charpoly_closedLoopA_eq {n q m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype q] [DecidableEq q] [Fintype m]
    [Fintype p] [DecidableEq p] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (A_K : Matrix q q ℝ) (B_K : Matrix q p ℝ) (C_K : Matrix m q ℝ) :
    algebraMap ℝ[X] (RatFunc ℝ) (closedLoopA A B C A_K B_K C_K).charpoly =
      algebraMap ℝ[X] (RatFunc ℝ) A.charpoly *
        algebraMap ℝ[X] (RatFunc ℝ) A_K.charpoly *
        (1 - transferMatrix A B C * transferMatrix A_K B_K C_K).det := by
  classical
  set φ : ℝ →+* RatFunc ℝ := algebraMap ℝ (RatFunc ℝ)
  set s : RatFunc ℝ := RatFunc.X
  set M_G : Matrix n n (RatFunc ℝ) := s • (1 : Matrix n n (RatFunc ℝ)) - A.map φ
  set M_K : Matrix q q (RatFunc ℝ) := s • (1 : Matrix q q (RatFunc ℝ)) - A_K.map φ
  set M_cl : Matrix (n ⊕ q) (n ⊕ q) (RatFunc ℝ) :=
    s • (1 : Matrix (n ⊕ q) (n ⊕ q) (RatFunc ℝ)) - (closedLoopA A B C A_K B_K C_K).map φ
  have hMG_det : M_G.det = algebraMap ℝ[X] (RatFunc ℝ) A.charpoly :=
    det_X_smul_one_sub_eq_charpoly A
  have hMK_det : M_K.det = algebraMap ℝ[X] (RatFunc ℝ) A_K.charpoly :=
    det_X_smul_one_sub_eq_charpoly A_K
  have hMcl_det : M_cl.det = algebraMap ℝ[X] (RatFunc ℝ) (closedLoopA A B C A_K B_K C_K).charpoly :=
    det_X_smul_one_sub_eq_charpoly (closedLoopA A B C A_K B_K C_K)
  have hMcl_blocks : M_cl =
      Matrix.fromBlocks M_G (-(B.map φ * C_K.map φ)) (-(B_K.map φ * C.map φ)) M_K := by
    dsimp only [M_cl, M_G, M_K, φ]
    rw [closedLoopA_def, map_fromBlocks, map_mul_rat, map_mul_rat]
    ext (i | i) (j | j) <;>
      simp [Matrix.one_apply, RatFunc.algebraMap_eq_C]
  have hMG_u : IsUnit M_G := (Matrix.isUnit_iff_isUnit_det M_G).mpr (isUnit_X_smul_one_sub_det A)
  have hMK_u : IsUnit M_K := (Matrix.isUnit_iff_isUnit_det M_K).mpr (isUnit_X_smul_one_sub_det A_K)
  rw [← hMcl_det, hMcl_blocks,
    det_fromBlocks_feedback_aux M_G M_K (B.map φ) (C.map φ) (B_K.map φ) (C_K.map φ) hMG_u hMK_u,
    hMG_det, hMK_det]
  rfl

end ClosedLoopAlgebra

/-! ### 3. Stabilizability, Detectability, and Woodbury Resolvent Criterion -/

section StabilizabilityAndResolvent

private lemma isHurwitzStable_fromBlocks_diag {n q : Type*}
    [Fintype n] [DecidableEq n] [Fintype q] [DecidableEq q]
    {A₁ : Matrix n n ℝ} {A₂ : Matrix q q ℝ}
    (h₁ : A₁.IsHurwitzStable) (h₂ : A₂.IsHurwitzStable) :
    (Matrix.fromBlocks A₁ 0 0 A₂).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff]
  intro s hs
  have hchar : (Matrix.fromBlocks A₁ (0 : Matrix n q ℝ) (0 : Matrix q n ℝ) A₂).charpoly =
      A₁.charpoly * A₂.charpoly := by
    simp only [Matrix.charpoly]
    have hmap : (Matrix.fromBlocks A₁ (0 : Matrix n q ℝ) (0 : Matrix q n ℝ) A₂).charmatrix =
        Matrix.fromBlocks A₁.charmatrix 0 0 A₂.charmatrix := by
      ext (i | i) (j | j) <;>
        simp [Matrix.charmatrix, Matrix.diagonal_apply]
    rw [hmap, Matrix.det_fromBlocks_zero₂₁]
  rw [hchar, map_mul, mul_eq_zero] at hs
  rcases hs with hs₁ | hs₂
  · exact (Matrix.isHurwitzStable_iff.mp h₁) s hs₁
  · exact (Matrix.isHurwitzStable_iff.mp h₂) s hs₂

/-- Decoupling state feedback shows `(closedLoopA, closedLoopB)` is continuously stabilizable
whenever `(A, B)` and `(A_K, B_K)` are. -/
theorem isContinuousStabilizable_closedLoop {n q m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype q] [DecidableEq q] [Fintype m] [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} (C : Matrix p n ℝ)
    {A_K : Matrix q q ℝ} {B_K : Matrix q p ℝ} (C_K : Matrix m q ℝ)
    (hG : A.IsContinuousStabilizable B) (hK : A_K.IsContinuousStabilizable B_K) :
    (closedLoopA A B C A_K B_K C_K).IsContinuousStabilizable (closedLoopB B B_K) := by
  obtain ⟨F_G, hFG⟩ := Matrix.isContinuousStabilizable_iff.mp hG
  obtain ⟨F_K, hFK⟩ := Matrix.isContinuousStabilizable_iff.mp hK
  refine Matrix.isContinuousStabilizable_iff.mpr ⟨Matrix.fromBlocks F_G (-C_K) (-C) F_K, ?_⟩
  have heq : closedLoopA A B C A_K B_K C_K +
      closedLoopB B B_K * Matrix.fromBlocks F_G (-C_K) (-C) F_K =
      Matrix.fromBlocks (A + B * F_G) 0 0 (A_K + B_K * F_K) := by
    rw [closedLoopA_def, closedLoopB_def, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
    simp [Matrix.mul_neg]
  rw [heq]
  exact isHurwitzStable_fromBlocks_diag hFG hFK

/-- Decoupling output injection shows `(closedLoopA, closedLoopC)` is continuously detectable
whenever `(A, C)` and `(A_K, C_K)` are. -/
theorem isContinuousDetectable_closedLoop {n q m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype q] [DecidableEq q] [Fintype m] [Fintype p]
    {A : Matrix n n ℝ} (B : Matrix n m ℝ) {C : Matrix p n ℝ}
    {A_K : Matrix q q ℝ} (B_K : Matrix q p ℝ) {C_K : Matrix m q ℝ}
    (hG : A.IsContinuousDetectable C) (hK : A_K.IsContinuousDetectable C_K) :
    (closedLoopA A B C A_K B_K C_K).IsContinuousDetectable (closedLoopC C C_K) := by
  obtain ⟨L_G, hLG⟩ := Matrix.isContinuousDetectable_iff.mp hG
  obtain ⟨L_K, hLK⟩ := Matrix.isContinuousDetectable_iff.mp hK
  refine Matrix.isContinuousDetectable_iff.mpr ⟨Matrix.fromBlocks L_G (-B) (-B_K) L_K, ?_⟩
  have heq : closedLoopA A B C A_K B_K C_K +
      Matrix.fromBlocks L_G (-B) (-B_K) L_K * closedLoopC C C_K =
      Matrix.fromBlocks (A + L_G * C) 0 0 (A_K + L_K * C_K) := by
    rw [closedLoopA_def, closedLoopC_def, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
    simp [Matrix.neg_mul]
  rw [heq]
  exact isHurwitzStable_fromBlocks_diag hLG hLK

private lemma hasNoClosedRHPPole_map_real {a b : Type*} (M : Matrix a b ℝ) :
    HasNoClosedRHPPole (M.map (algebraMap ℝ (RatFunc ℝ))) := by
  intro i j s _
  simp [RatFunc.algebraMap_eq_C]

private lemma hasNoClosedRHPPole_X_smul_one_sub {n : Type*} [DecidableEq n]
    (A : Matrix n n ℝ) :
    HasNoClosedRHPPole ((RatFunc.X : RatFunc ℝ) • (1 : Matrix n n (RatFunc ℝ)) -
      A.map (algebraMap ℝ (RatFunc ℝ))) := by
  intro i j s _
  by_cases hij : i = j
  · subst hij
    have heq : ((RatFunc.X : RatFunc ℝ) • (1 : Matrix n n (RatFunc ℝ)) -
        A.map (algebraMap ℝ (RatFunc ℝ))) i i =
        algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.X - Polynomial.C (A i i)) := by
      rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        Matrix.map_apply, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_eq_C]
      rfl
    rw [heq]
    exact evalEntry_denom_dvd
      ((RatFunc.denom_dvd one_ne_zero).2 ⟨Polynomial.X - Polynomial.C (A i i), by simp⟩)
      (by simp)
  · have heq : ((RatFunc.X : RatFunc ℝ) • (1 : Matrix n n (RatFunc ℝ)) -
        A.map (algebraMap ℝ (RatFunc ℝ))) i j = RatFunc.C (-A i j) := by
      simp [hij, RatFunc.algebraMap_eq_C]
    rw [heq]
    simp

/-- **Stabilizable + Detectable + Closed-RHP Pole-Free Transfer Criterion**: if `(A, B)` is
continuously stabilizable, `(A, C)` is continuously detectable, and `transferMatrix A B C` has no
closed right-half-plane poles, then `A` is Hurwitz stable. -/
theorem isHurwitzStable_of_hasNoClosedRHPPole_of_stabilizable_detectable {n m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    (hstab : A.IsContinuousStabilizable B) (hdet : A.IsContinuousDetectable C)
    (hpole : HasNoClosedRHPPole (transferMatrix A B C)) :
    A.IsHurwitzStable := by
  classical
  obtain ⟨K_f, hKf⟩ := Matrix.isContinuousStabilizable_iff.mp hstab
  obtain ⟨L_o, hLo⟩ := Matrix.isContinuousDetectable_iff.mp hdet
  set φ : ℝ →+* RatFunc ℝ := algebraMap ℝ (RatFunc ℝ)
  set s : RatFunc ℝ := RatFunc.X
  set M_A : Matrix n n (RatFunc ℝ) := s • (1 : Matrix n n (RatFunc ℝ)) - A.map φ
  set M_F : Matrix n n (RatFunc ℝ) := s • (1 : Matrix n n (RatFunc ℝ)) - (A + B * K_f).map φ
  set M_L : Matrix n n (RatFunc ℝ) := s • (1 : Matrix n n (RatFunc ℝ)) - (A + L_o * C).map φ
  have hMA_u : IsUnit M_A := (Matrix.isUnit_iff_isUnit_det M_A).mpr (isUnit_X_smul_one_sub_det A)
  have hMF_u : IsUnit M_F :=
    (Matrix.isUnit_iff_isUnit_det M_F).mpr (isUnit_X_smul_one_sub_det (A + B * K_f))
  have hML_u : IsUnit M_L :=
    (Matrix.isUnit_iff_isUnit_det M_L).mpr (isUnit_X_smul_one_sub_det (A + L_o * C))
  have hMA_mul_left : M_A⁻¹ * M_A = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hMA_u)
  have hMA_mul_right : M_A * M_A⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hMA_u)
  have hML_mul_left : M_L⁻¹ * M_L = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hML_u)
  have hMF_mul_right : M_F * M_F⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hMF_u)
  have hadd_rat (X Y : Matrix n n ℝ) : (X + Y).map φ = X.map φ + Y.map φ := by
    ext i j; simp [map_add]
  have hMF_diff : M_F = M_A - B.map φ * K_f.map φ := by
    dsimp only [M_F, M_A]
    rw [hadd_rat, map_mul_rat]
    abel
  have hML_diff : M_L = M_A - L_o.map φ * C.map φ := by
    dsimp only [M_L, M_A]
    rw [hadd_rat, map_mul_rat]
    abel
  have hAB : M_A⁻¹ * B.map φ =
      M_L⁻¹ * B.map φ - M_L⁻¹ * L_o.map φ * transferMatrix A B C := by
    have h1 : M_L * (M_A⁻¹ * B.map φ) =
        B.map φ - L_o.map φ * transferMatrix A B C := by
      calc M_L * (M_A⁻¹ * B.map φ)
          = (M_A - L_o.map φ * C.map φ) * (M_A⁻¹ * B.map φ) := by rw [hML_diff]
        _ = (M_A * M_A⁻¹) * B.map φ - L_o.map φ * (C.map φ * M_A⁻¹ * B.map φ) := by
            rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
        _ = B.map φ - L_o.map φ * transferMatrix A B C := by
            rw [hMA_mul_right, Matrix.one_mul]; rfl
    calc M_A⁻¹ * B.map φ = (M_L⁻¹ * M_L) * (M_A⁻¹ * B.map φ) := by rw [hML_mul_left, Matrix.one_mul]
      _ = M_L⁻¹ * (M_L * (M_A⁻¹ * B.map φ)) := by rw [Matrix.mul_assoc]
      _ = M_L⁻¹ * (B.map φ - L_o.map φ * transferMatrix A B C) := by rw [h1]
      _ = M_L⁻¹ * B.map φ - M_L⁻¹ * L_o.map φ * transferMatrix A B C := by
          rw [Matrix.mul_sub, Matrix.mul_assoc]
  have hres : M_A⁻¹ = M_F⁻¹ -
      (M_L⁻¹ * B.map φ - M_L⁻¹ * L_o.map φ * transferMatrix A B C) * K_f.map φ * M_F⁻¹ := by
    have h1 : M_A⁻¹ * M_F = 1 - M_A⁻¹ * B.map φ * K_f.map φ := by
      calc M_A⁻¹ * M_F = M_A⁻¹ * (M_A - B.map φ * K_f.map φ) := by rw [hMF_diff]
        _ = M_A⁻¹ * M_A - M_A⁻¹ * (B.map φ * K_f.map φ) := by rw [Matrix.mul_sub]
        _ = 1 - M_A⁻¹ * B.map φ * K_f.map φ := by rw [hMA_mul_left, Matrix.mul_assoc]
    have h2 : M_A⁻¹ = M_F⁻¹ - M_A⁻¹ * B.map φ * K_f.map φ * M_F⁻¹ := by
      have hmul : (M_A⁻¹ * M_F) * M_F⁻¹ = (1 - M_A⁻¹ * B.map φ * K_f.map φ) * M_F⁻¹ :=
        congrArg (· * M_F⁻¹) h1
      rw [Matrix.mul_assoc, hMF_mul_right, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul] at hmul
      exact hmul
    rw [h2, hAB]
  have h1_map : (1 : Matrix n n ℝ).map φ = 1 := by
    ext i j
    simp [Matrix.one_apply, apply_ite φ]
  have hMF_eq : transferMatrix (A + B * K_f) 1 1 = M_F⁻¹ := by
    rw [transferMatrix_def, h1_map, Matrix.one_mul, Matrix.mul_one]
  have hML_eq : transferMatrix (A + L_o * C) 1 1 = M_L⁻¹ := by
    rw [transferMatrix_def, h1_map, Matrix.one_mul, Matrix.mul_one]
  have hMF_inv_pole : HasNoClosedRHPPole M_F⁻¹ := by
    rw [← hMF_eq]
    exact (memRH2_transferMatrix_of_isHurwitzStable (A + B * K_f) 1 1 hKf).2
  have hML_inv_pole : HasNoClosedRHPPole M_L⁻¹ := by
    rw [← hML_eq]
    exact (memRH2_transferMatrix_of_isHurwitzStable (A + L_o * C) 1 1 hLo).2
  have hMA_inv_pole : HasNoClosedRHPPole M_A⁻¹ := by
    rw [hres]
    refine hasNoClosedRHPPole_sub hMF_inv_pole
      (hasNoClosedRHPPole_mul (hasNoClosedRHPPole_mul
        (hasNoClosedRHPPole_sub
          (hasNoClosedRHPPole_mul hML_inv_pole (hasNoClosedRHPPole_map_real B))
          (hasNoClosedRHPPole_mul (hasNoClosedRHPPole_mul hML_inv_pole
            (hasNoClosedRHPPole_map_real L_o)) hpole))
        (hasNoClosedRHPPole_map_real K_f)) hMF_inv_pole)
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro lam v hv hAv
  by_contra hre
  push Not at hre
  have hunit_lam := (evalTransfer_inv_eq hMA_u
    (fun i j ↦ hasNoClosedRHPPole_X_smul_one_sub A i j lam hre)
    (fun i j ↦ hMA_inv_pole i j lam hre)).1
  have heval_MA : evalTransfer M_A lam =
      lam • (1 : Matrix n n ℂ) - A.map (algebraMap ℝ ℂ) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      have heq : M_A i i = algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.X - Polynomial.C (A i i)) := by
        dsimp only [M_A, φ, s]
        rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
          Matrix.map_apply, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_eq_C]
        rfl
      rw [evalTransfer_apply, heq, evalEntry_algebraMap_poly]
      simp
    · have heq : M_A i j = RatFunc.C (-A i j) := by
        simp [M_A, φ, hij, RatFunc.algebraMap_eq_C]
      rw [evalTransfer_apply, heq, evalEntry_C]
      simp [hij]
  rw [heval_MA] at hunit_lam
  have hker : (lam • (1 : Matrix n n ℂ) - A.map (algebraMap ℝ ℂ)) *ᵥ v = 0 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hAv, sub_self]
  exact hv (Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr hunit_lam)
    (hker.trans (Matrix.mulVec_zero _).symm))

end StabilizabilityAndResolvent

/-! ### 4. Frequency-Domain Equivalence of Internal Stability (`arxiv.tex` Lemma 1) -/

section FrequencyStability

/-- Forward direction of `arxiv.tex` Lemma 1: if `(A_K, B_K, C_K)` internally stabilizes
`(A, B, C)`, then `closedLoopTransfer (transferMatrix A B C) (transferMatrix A_K B_K C_K)`
belongs to `RH_2` (and hence `RH_∞`). -/
theorem lemma_stability_frequency_forward {n q m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype q] [DecidableEq q] [Fintype m] [Fintype p] [DecidableEq p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    {A_K : Matrix q q ℝ} {B_K : Matrix q p ℝ} {C_K : Matrix m q ℝ}
    (hstab : IsInternallyStabilizing A B C A_K B_K C_K) :
    MemRH2 (closedLoopTransfer (transferMatrix A B C) (transferMatrix A_K B_K C_K)) ∧
      MemRHInf (closedLoopTransfer (transferMatrix A B C) (transferMatrix A_K B_K C_K)) := by
  have hrh2 : MemRH2
      (closedLoopTransfer (transferMatrix A B C) (transferMatrix A_K B_K C_K)) := by
    rw [← transferMatrix_closedLoop_eq]
    exact memRH2_transferMatrix_of_isHurwitzStable _ _ _ hstab
  exact ⟨hrh2, hrh2.memRHInf⟩

/-- **`arxiv.tex` Lemma 1** (`lemma:stability-frequency`): under continuous stabilizability and
detectability of `(A, B, C)` and `(A_K, B_K, C_K)`, the controller internally stabilizes the plant
if and only if `closedLoopTransfer G K ∈ RH_∞`. -/
theorem lemma_stability_frequency {n q m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype q] [DecidableEq q] [Fintype m] [Fintype p] [DecidableEq p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    {A_K : Matrix q q ℝ} {B_K : Matrix q p ℝ} {C_K : Matrix m q ℝ}
    (hAB : A.IsContinuousStabilizable B) (hAC : A.IsContinuousDetectable C)
    (hAKBK : A_K.IsContinuousStabilizable B_K) (hAKCK : A_K.IsContinuousDetectable C_K) :
    IsInternallyStabilizing A B C A_K B_K C_K ↔
      MemRHInf (closedLoopTransfer (transferMatrix A B C) (transferMatrix A_K B_K C_K)) := by
  refine ⟨fun h ↦ (lemma_stability_frequency_forward h).2, fun hrh ↦ ?_⟩
  rw [isInternallyStabilizing_def]
  refine isHurwitzStable_of_hasNoClosedRHPPole_of_stabilizable_detectable
    (isContinuousStabilizable_closedLoop C C_K hAB hAKBK)
    (isContinuousDetectable_closedLoop B B_K hAC hAKCK) ?_
  rw [transferMatrix_closedLoop_eq]
  exact hrh.2

/-- Corollary of `arxiv.tex` Lemma 1 under Assumption 1 (`IsControllable` / `IsObservable`
plant) and a minimal controller `(A_K, B_K, C_K)`. -/
theorem lemma_stability_frequency_of_controllable_observable {n q m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype q] [DecidableEq q] [Fintype m] [Fintype p] [DecidableEq p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    {A_K : Matrix q q ℝ} {B_K : Matrix q p ℝ} {C_K : Matrix m q ℝ}
    (hAB : A.IsControllable B) (hAC : A.IsObservable C)
    (hAKBK : A_K.IsControllable B_K) (hAKCK : A_K.IsObservable C_K) :
    IsInternallyStabilizing A B C A_K B_K C_K ↔
      MemRHInf (closedLoopTransfer (transferMatrix A B C) (transferMatrix A_K B_K C_K)) :=
  lemma_stability_frequency
    hAB.isContinuousStabilizable hAC.isContinuousDetectable
    hAKBK.isContinuousStabilizable hAKCK.isContinuousDetectable

/-- Algebraic feedback identities for `Y = (1 - G K)⁻¹` and `X = (1 - G K)⁻¹ G`
(`arxiv.tex` (10)–(11)). -/
theorem closedLoop_transfer_identities {p m : Type*}
    [Fintype p] [DecidableEq p] [Fintype m] [DecidableEq m]
    {G : Matrix p m (RatFunc ℝ)} {K : Matrix m p (RatFunc ℝ)}
    (h1GK : IsUnit (1 - G * K)) :
    (1 - G * K)⁻¹ = (1 - G * K)⁻¹ * G * K + 1 ∧
      G * (1 - K * G)⁻¹ = (1 - G * K)⁻¹ * G ∧
      G * K * (1 - G * K)⁻¹ = (1 - G * K)⁻¹ * G * K := by
  have hY_right : (1 - G * K)⁻¹ * (1 - G * K) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp h1GK)
  have hY_left : (1 - G * K) * (1 - G * K)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h1GK)
  have h1 : (1 - G * K)⁻¹ = (1 - G * K)⁻¹ * G * K + 1 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc] at hY_right
    exact (eq_add_of_sub_eq hY_right).trans (add_comm _ _)
  have h3 : G * K * (1 - G * K)⁻¹ = (1 - G * K)⁻¹ * G * K := by
    calc G * K * (1 - G * K)⁻¹ = (1 - (1 - G * K)) * (1 - G * K)⁻¹ := by simp
      _ = (1 - G * K)⁻¹ - (1 - G * K) * (1 - G * K)⁻¹ := by rw [Matrix.sub_mul, Matrix.one_mul]
      _ = (1 - G * K)⁻¹ - 1 := by rw [hY_left]
      _ = (1 - G * K)⁻¹ * G * K := by conv_lhs => rw [h1, add_sub_cancel_right]
  have hdetKG : IsUnit (1 - K * G) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← det_one_sub_mul_comm]
    exact (Matrix.isUnit_iff_isUnit_det _).mp h1GK
  have hKG_left : (1 - K * G) * (1 - K * G)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hdetKG)
  have h2 : G * (1 - K * G)⁻¹ = (1 - G * K)⁻¹ * G := by
    have hcomm : (1 - G * K) * G = G * (1 - K * G) := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
    calc G * (1 - K * G)⁻¹ = 1 * (G * (1 - K * G)⁻¹) := (Matrix.one_mul _).symm
      _ = ((1 - G * K)⁻¹ * (1 - G * K)) * (G * (1 - K * G)⁻¹) := by rw [hY_right]
      _ = (1 - G * K)⁻¹ * ((1 - G * K) * G * (1 - K * G)⁻¹) := by simp only [Matrix.mul_assoc]
      _ = (1 - G * K)⁻¹ * (G * ((1 - K * G) * (1 - K * G)⁻¹)) := by
            rw [hcomm, Matrix.mul_assoc G]
      _ = (1 - G * K)⁻¹ * G := by rw [hKG_left, Matrix.mul_one]
  exact ⟨h1, h2, h3⟩

/-- Closed-loop transfer stability `MemRHInf (closedLoopTransfer G K)` (with strictly proper `G`
and strictly proper `K`, e.g. `transferMatrix`) ensures `X = (1 - G K)⁻¹ G ∈ RH_2`, `X K ∈ RH_2`,
`Y = (1 - G K)⁻¹ = X K + 1 ∈ RH_∞`, `K X ∈ RH_2`, and `K Y ∈ RH_2` (`arxiv.tex` (10)–(11)). -/
theorem closedLoop_blocks_memRH_of_memRHInf {p m : Type*}
    [Fintype p] [DecidableEq p] [Fintype m]
    {G : Matrix p m (RatFunc ℝ)} {K : Matrix m p (RatFunc ℝ)}
    (hG : IsStrictlyProper G) (hK : IsStrictlyProper K)
    (hT : MemRHInf (closedLoopTransfer G K)) :
    MemRH2 ((1 - G * K)⁻¹ * G) ∧
      MemRH2 ((1 - G * K)⁻¹ * G * K) ∧
      MemRHInf (1 - G * K)⁻¹ ∧
      MemRH2 (K * (1 - G * K)⁻¹ * G) ∧
      MemRH2 (K * (1 - G * K)⁻¹) := by
  classical
  have h1GK := isUnit_one_sub_feedback hG hK.isProper
  obtain ⟨hY_eq, _, _⟩ := closedLoop_transfer_identities h1GK.1
  have hX_sp : IsStrictlyProper ((1 - G * K)⁻¹ * G) := isProper_mul_isStrictlyProper h1GK.2.1 hG
  have hXK_sp : IsStrictlyProper ((1 - G * K)⁻¹ * G * K) :=
    isProper_mul_isStrictlyProper hX_sp.isProper hK
  have hKX_sp : IsStrictlyProper (K * (1 - G * K)⁻¹ * G) := by
    rw [Matrix.mul_assoc]
    exact isProper_mul_isStrictlyProper hK.isProper hX_sp
  have hKY_sp : IsStrictlyProper (K * (1 - G * K)⁻¹) :=
    isStrictlyProper_mul_isProper hK h1GK.2.1
  have hX_pole : HasNoClosedRHPPole ((1 - G * K)⁻¹ * G) := fun i j s hs ↦
    hT.2 (Sum.inl i) (Sum.inl j) s hs
  have hXK_pole : HasNoClosedRHPPole ((1 - G * K)⁻¹ * G * K) := fun i j s hs ↦
    hT.2 (Sum.inl i) (Sum.inr j) s hs
  have hKX_pole : HasNoClosedRHPPole (K * (1 - G * K)⁻¹ * G) := fun i j s hs ↦
    hT.2 (Sum.inr i) (Sum.inl j) s hs
  have hKY_pole : HasNoClosedRHPPole (K * (1 - G * K)⁻¹) := fun i j s hs ↦
    hT.2 (Sum.inr i) (Sum.inr j) s hs
  have hY_pole : HasNoClosedRHPPole (1 - G * K)⁻¹ := by
    rw [hY_eq]
    exact hasNoClosedRHPPole_add hXK_pole hasNoClosedRHPPole_one
  exact ⟨⟨hX_sp, hX_pole⟩, ⟨hXK_sp, hXK_pole⟩, ⟨h1GK.2.1, hY_pole⟩,
    ⟨hKX_sp, hKX_pole⟩, ⟨hKY_sp, hKY_pole⟩⟩

end FrequencyStability

end Papers.arxiv_2211_16291

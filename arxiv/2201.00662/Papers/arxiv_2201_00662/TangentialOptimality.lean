/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kasturi Das, Srinivasan Krishnaswamy,
   Somanath Majhi, "H$_2$ Optimal Model Order Reduction over a Finite Time Interval",
   arXiv:2201.00662 (v1), https://arxiv.org/abs/2201.00662. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_00662.Interpolation

/-!
# Tangential Interpolation Error Identities and Optimality Equivalence

This module completes the formalization of the Appendix ( and lines 617–618) and
Remark 1 of Das, Krishnaswamy, and Majhi (`arXiv:2201.00662v1`):

1. **Dual time-limited transfer function identity**:
   `conjTranspose_timeLimitedTransferFun` and `conjTranspose_deriv_timeLimitedTransferFun` relate
   the conjugate transpose `H_τ(-λ^*)ᴴ` and its complex derivative at `-λ^*` to the dual
   realization `sys.dual = (Aᵀ, Cᵀ, Bᵀ)` evaluated at `-λ`.
2. **Appendix Theorem 2 (`\ref{Theorem 2}`)**:
   - `rightTangentialError` (`\ref{RightTangnetialError}`):
     `1/2 (∇_{B_r} J)ᵀ v_i = [H_{r,τ}^T(-λ_i^*) - H_τ^T(-λ_i^*)] c_i`,
   - `leftTangentialError_mulVec` and `leftTangentialError` (`\ref{LeftTangentialError}`):
     `1/2 (∇_{C_r} J) w_i = [H_{r,τ}(-λ_i^*) - H_τ(-λ_i^*)] b_i^T` and
     `1/2 w_i^T (∇_{C_r} J)^T = b_i [H_{r,τ}^T(-λ_i^*) - H_τ^T(-λ_i^*)]`,
   - `biTangentialError` (`\ref{BiTangentialError}`):
     `1/2 w_i^T (∇_{A_r} J)^T v_i = b_i (d/ds [H_τ^T(s) - H_{r,τ}^T(s)]|_{s=-λ_i^*}) c_i`,
   - `overParametrizationError` (repaired `\ref{OverParametrizationError}`):
     for `λ_i ≠ λ_j`,
     `1/2 w_i^T (∇_{A_r} J)^T v_j = -1/(2(λ_i - λ_j)) [b_i (∇_{B_r} J)^T v_j -`
     `w_i^T (∇_{C_r} J)^T c_j]`,
     together with canonical Hurwitz-stable specializations `*_of_isHurwitzStable`.
3. **Equivalence of Lyapunov and tangential interpolation optimality conditions (Remark 1 &
   Appendix)**:
   `gradCost_eq_zero_iff_tangentialInterpolation`,
   `gradCost_eq_zero_iff_tangentialInterpolation_of_isHurwitzStable`, and
   `gradCost_eq_zero_iff_diagonalLyapunov`.

## Main declarations

- `Papers.arxiv_2201_00662.conjTranspose_timeLimitedTransferFun`,
  `Papers.arxiv_2201_00662.conjTranspose_deriv_timeLimitedTransferFun`.
- `Papers.arxiv_2201_00662.rightTangentialError`,
  `Papers.arxiv_2201_00662.rightTangentialError_of_isHurwitzStable`,
  `Papers.arxiv_2201_00662.leftTangentialError_mulVec`,
  `Papers.arxiv_2201_00662.leftTangentialError`,
  `Papers.arxiv_2201_00662.leftTangentialError_of_isHurwitzStable`,
  `Papers.arxiv_2201_00662.biTangentialError`,
  `Papers.arxiv_2201_00662.biTangentialError_of_isHurwitzStable`,
  `Papers.arxiv_2201_00662.overParametrizationError`,
  `Papers.arxiv_2201_00662.overParametrizationError_of_isHurwitzStable`.
- `Papers.arxiv_2201_00662.gradCost_eq_zero_iff_tangentialInterpolation`,
  `Papers.arxiv_2201_00662.gradCost_eq_zero_iff_tangentialInterpolation_of_isHurwitzStable`,
  `Papers.arxiv_2201_00662.gradCost_eq_zero_iff_diagonalLyapunov`.
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2201_00662

/-! ### 1. Conjugate Transpose of Time-Limited Transfer Functions and Derivatives -/

section DualTransfer

private lemma conjTranspose_resolvent_neg_star {k : Type*} [DecidableEq k]
    (A : Matrix k k ℝ) (μ : ℂ) :
    ((-star μ) • (1 : Matrix k k ℂ) - ofRealMat A)ᴴ =
      (-μ) • (1 : Matrix k k ℂ) - (ofRealMat A)ᵀ := by
  ext i j
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    conjTranspose_ofRealMat, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp

private lemma star_cexp_star_mul {μ : ℂ} {τ : ℝ} :
    star (Complex.exp (-(-star μ) * (τ : ℂ))) = Complex.exp (μ * (τ : ℂ)) := by
  have h1 : -(-star μ) * (τ : ℂ) = starRingEnd ℂ (μ * (τ : ℂ)) := by
    simp [mul_comm]
  rw [h1, Complex.exp_conj]
  exact star_star (Complex.exp (μ * (τ : ℂ)))

private lemma conjTranspose_timeLimitedTransferFun_factor {k m p : Type*}
    [Fintype k] [DecidableEq k] (sys : LtiRealization k m p) (τ : ℝ) {μ : ℂ}
    (hSys : IsUnit ((-star μ) • (1 : Matrix k k ℂ) - ofRealMat sys.A)) :
    (timeLimitedTransferFun sys τ (-star μ))ᴴ =
      (ofRealMat sys.B)ᵀ *
        (((-star μ) • (1 : Matrix k k ℂ) - ofRealMat sys.A)⁻¹)ᴴ *
        ((1 : Matrix k k ℂ) -
          Complex.exp (μ * (τ : ℂ)) • NormedSpace.exp ((τ : ℂ) • (ofRealMat sys.A)ᵀ)) *
        (ofRealMat sys.C)ᵀ := by
  rw [timeLimitedTransferFun_def]
  set R : Matrix k k ℂ := (-star μ) • (1 : Matrix k k ℂ) - ofRealMat sys.A
  set E : Matrix k k ℂ :=
    (1 : Matrix k k ℂ) -
      Complex.exp (-(-star μ) * (τ : ℂ)) • NormedSpace.exp ((τ : ℂ) • ofRealMat sys.A)
  have hcomm_exp : Commute (NormedSpace.exp ((τ : ℂ) • ofRealMat sys.A)) R :=
    commute_exp_smul_sub (ofRealMat sys.A) (-star μ) (τ : ℂ)
  have hcomm_E : Commute E R := by
    rw [Commute, SemiconjBy]
    simp only [E, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, hcomm_exp.eq]
  have hcomm_inv : Commute E R⁻¹ := commute_inv_of_commute hcomm_E hSys
  have hcomm_conj : Commute (R⁻¹)ᴴ Eᴴ := by
    rw [Commute, SemiconjBy, ← Matrix.conjTranspose_mul, ← Matrix.conjTranspose_mul, hcomm_inv.eq]
  have hE_conj : Eᴴ =
      (1 : Matrix k k ℂ) -
        Complex.exp (μ * (τ : ℂ)) • NormedSpace.exp ((τ : ℂ) • (ofRealMat sys.A)ᵀ) := by
    simp only [E, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
      star_cexp_star_mul, conjTranspose_exp_ofRealMat]
  calc (ofRealMat sys.C * R⁻¹ * E * ofRealMat sys.B)ᴴ
      = (ofRealMat sys.B)ᴴ * (Eᴴ * ((R⁻¹)ᴴ * (ofRealMat sys.C)ᴴ)) := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = (ofRealMat sys.B)ᴴ * ((R⁻¹)ᴴ * Eᴴ * (ofRealMat sys.C)ᴴ) := by
          rw [hcomm_conj.eq, Matrix.mul_assoc]
    _ = (ofRealMat sys.B)ᵀ * (R⁻¹)ᴴ *
          ((1 : Matrix k k ℂ) -
            Complex.exp (μ * (τ : ℂ)) • NormedSpace.exp ((τ : ℂ) • (ofRealMat sys.A)ᵀ)) *
          (ofRealMat sys.C)ᵀ := by
          rw [conjTranspose_ofRealMat, conjTranspose_ofRealMat, hE_conj]
          simp only [Matrix.mul_assoc]

/-- Conjugate transpose of `timeLimitedTransferFun sys τ (-star μ)` equals
`timeLimitedTransferFun sys.dual τ (-μ)`. -/
theorem conjTranspose_timeLimitedTransferFun {k m p : Type*}
    [Fintype k] [DecidableEq k] (sys : LtiRealization k m p) (τ : ℝ) {μ : ℂ}
    (hSys : IsUnit ((-star μ) • (1 : Matrix k k ℂ) - ofRealMat sys.A)) :
    (timeLimitedTransferFun sys τ (-star μ))ᴴ = timeLimitedTransferFun sys.dual τ (-μ) := by
  rw [conjTranspose_timeLimitedTransferFun_factor sys τ hSys, timeLimitedTransferFun_def]
  have hRinv : (((-star μ) • (1 : Matrix k k ℂ) - ofRealMat sys.A)⁻¹)ᴴ =
      ((-μ) • (1 : Matrix k k ℂ) - ofRealMat sys.dual.A)⁻¹ := by
    have hinv := (conjTranspose_inv_of_isUnit hSys).2
    rw [hinv, conjTranspose_resolvent_neg_star, LtiRealization.dual_A, ofRealMat_transpose_complex]
  have hexp : Complex.exp (-(-μ) * (τ : ℂ)) = Complex.exp (μ * (τ : ℂ)) := by
    simp
  rw [hRinv, hexp, LtiRealization.dual_A, LtiRealization.dual_B, LtiRealization.dual_C,
    ← ofRealMat_transpose_complex, ← ofRealMat_transpose_complex, ← ofRealMat_transpose_complex]

/-- Conjugate transpose of `deriv (timeLimitedTransferFun sys τ) (-star μ)` equals
`deriv (timeLimitedTransferFun sys.dual τ) (-μ)`. -/
theorem conjTranspose_deriv_timeLimitedTransferFun {k m p : Type*}
    [Fintype k] [DecidableEq k] (sys : LtiRealization k m p) (τ : ℝ) {μ : ℂ}
    (hSys : IsUnit ((-star μ) • (1 : Matrix k k ℂ) - ofRealMat sys.A)) :
    (deriv (timeLimitedTransferFun sys τ) (-star μ))ᴴ =
      deriv (timeLimitedTransferFun sys.dual τ) (-μ) := by
  have hDual : IsUnit ((-μ) • (1 : Matrix k k ℂ) - ofRealMat sys.dual.A) := by
    have hu := (conjTranspose_inv_of_isUnit hSys).1
    rwa [conjTranspose_resolvent_neg_star, ← ofRealMat_transpose_complex,
      ← LtiRealization.dual_A] at hu
  rw [deriv_timeLimitedTransferFun sys τ hSys, deriv_timeLimitedTransferFun sys.dual τ hDual,
    timeLimitedTransferFunDeriv_def, timeLimitedTransferFunDeriv_def]
  set R : Matrix k k ℂ := (-star μ) • (1 : Matrix k k ℂ) - ofRealMat sys.A
  set Rd : Matrix k k ℂ := (-μ) • (1 : Matrix k k ℂ) - (ofRealMat sys.A)ᵀ
  have hRinv : (R⁻¹)ᴴ = Rd⁻¹ := by
    rw [(conjTranspose_inv_of_isUnit hSys).2, conjTranspose_resolvent_neg_star]
  have hcomm_exp : Commute (NormedSpace.exp ((τ : ℂ) • ofRealMat sys.A)) R :=
    commute_exp_smul_sub (ofRealMat sys.A) (-star μ) (τ : ℂ)
  have hcomm_inv : Commute (NormedSpace.exp ((τ : ℂ) • ofRealMat sys.A)) R⁻¹ :=
    commute_inv_of_commute hcomm_exp hSys
  have hcomm_expT : Commute Rd⁻¹ (NormedSpace.exp ((τ : ℂ) • (ofRealMat sys.A)ᵀ)) := by
    rw [Commute, SemiconjBy, ← hRinv, ← conjTranspose_exp_ofRealMat,
      ← Matrix.conjTranspose_mul, ← Matrix.conjTranspose_mul, hcomm_inv.eq]
  have hcomm_ET :
      Commute (Rd⁻¹ ^ 2)
        ((1 : Matrix k k ℂ) -
          Complex.exp (μ * (τ : ℂ)) • NormedSpace.exp ((τ : ℂ) • (ofRealMat sys.A)ᵀ)) := by
    rw [Commute, SemiconjBy]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_smul, Matrix.smul_mul, (hcomm_expT.pow_left 2).eq]
  have hstar_tau :
      star ((τ : ℂ) * Complex.exp (-(-star μ) * (τ : ℂ))) =
        (τ : ℂ) * Complex.exp (-(-μ) * (τ : ℂ)) := by
    rw [star_mul, star_cexp_star_mul]
    simp [mul_comm]
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_neg,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_pow, hRinv, star_cexp_star_mul, conjTranspose_exp_ofRealMat,
    conjTranspose_ofRealMat, hstar_tau, LtiRealization.dual_A, LtiRealization.dual_B,
    LtiRealization.dual_C, ofRealMat_transpose_complex]
  have h1 :
      (ofRealMat sys.B)ᵀ *
          ((1 : Matrix k k ℂ) -
            Complex.exp (μ * (τ : ℂ)) • NormedSpace.exp ((τ : ℂ) • (ofRealMat sys.A)ᵀ)) *
          (Rd⁻¹ ^ 2) * -(ofRealMat sys.C)ᵀ =
        -(ofRealMat sys.B)ᵀ * (Rd⁻¹ ^ 2) *
          ((1 : Matrix k k ℂ) -
            Complex.exp (-(-μ) * (τ : ℂ)) • NormedSpace.exp ((τ : ℂ) • (ofRealMat sys.A)ᵀ)) *
          (ofRealMat sys.C)ᵀ := by
    have hexp : Complex.exp (-(-μ) * (τ : ℂ)) = Complex.exp (μ * (τ : ℂ)) := by simp
    rw [hexp, Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_mul]
    congr 1
    rw [Matrix.mul_assoc (ofRealMat sys.B)ᵀ _ (Rd⁻¹ ^ 2), ← hcomm_ET.eq,
      ← Matrix.mul_assoc (ofRealMat sys.B)ᵀ (Rd⁻¹ ^ 2)]
  have h2 :
      ((τ : ℂ) * Complex.exp (-(-μ) * (τ : ℂ))) •
          ((ofRealMat sys.B)ᵀ * NormedSpace.exp ((τ : ℂ) • (ofRealMat sys.A)ᵀ) *
            Rd⁻¹ * (ofRealMat sys.C)ᵀ) =
        ((τ : ℂ) * Complex.exp (-(-μ) * (τ : ℂ))) •
          ((ofRealMat sys.B)ᵀ * Rd⁻¹ *
            NormedSpace.exp ((τ : ℂ) • (ofRealMat sys.A)ᵀ) * (ofRealMat sys.C)ᵀ) := by
    congr 1
    rw [Matrix.mul_assoc (ofRealMat sys.B)ᵀ _ Rd⁻¹, ← hcomm_expT.eq,
      ← Matrix.mul_assoc (ofRealMat sys.B)ᵀ Rd⁻¹]
  rw [← h1, ← h2]
  simp only [Matrix.mul_assoc]

end DualTransfer

/-! ### 2. Appendix Theorem 2: Tangential and Overparametrization Error Identities -/

section Theorem2

private lemma conjTranspose_timeLimitedTransferFun_mulVec {k m p : Type*}
    [Fintype k] [DecidableEq k] [Fintype p] (sys : LtiRealization k m p) (τ : ℝ) {μ : ℂ}
    (hSys : IsUnit ((-star μ) • (1 : Matrix k k ℂ) - ofRealMat sys.A)) (c : p → ℂ) :
    (timeLimitedTransferFun sys τ (-star μ))ᴴ *ᵥ c =
      (ofRealMat sys.B)ᵀ *ᵥ
        ((((-star μ) • (1 : Matrix k k ℂ) - ofRealMat sys.A)⁻¹)ᴴ *ᵥ
          (((1 : Matrix k k ℂ) -
            Complex.exp (μ * (τ : ℂ)) • NormedSpace.exp ((τ : ℂ) • (ofRealMat sys.A)ᵀ)) *ᵥ
            ((ofRealMat sys.C)ᵀ *ᵥ c))) := by
  rw [conjTranspose_timeLimitedTransferFun_factor sys τ hSys]
  simp only [← Matrix.mulVec_mulVec]

/-- **Appendix Theorem 2, Right-Tangential Error Identity** (`\ref{RightTangnetialError}`):
for any right eigenpair `(λ_i, v_i)` of `red.A` with `c_i = C_r v_i`,
`1/2 (∇_{B_r} J)ᵀ v_i = [H_{r,τ}^T(-λ_i^*) - H_τ^T(-λ_i^*)] c_i`. -/
theorem rightTangentialError {n r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype p]
    (full : LtiRealization n m p) (red : LtiRealization r m p) (τ : ℝ)
    {v : r → ℂ} {lam : ℂ}
    (hv : (ofRealMat red.A) *ᵥ v = lam • v)
    (hFull : IsUnit ((-star lam) • (1 : Matrix n n ℂ) - ofRealMat full.A))
    (hRed : IsUnit ((-star lam) • (1 : Matrix r r ℂ) - ofRealMat red.A)) :
    (1 / 2 : ℂ) • ((ofRealMat (gradCostB full red τ))ᵀ *ᵥ v) =
      ((timeLimitedTransferFun red τ (-star lam))ᴴ -
        (timeLimitedTransferFun full τ (-star lam))ᴴ) *ᵥ
        ((ofRealMat red.C) *ᵥ v) := by
  have hGB :
      (ofRealMat (gradCostB full red τ))ᵀ =
        (2 : ℂ) •
          ((ofRealMat red.B)ᵀ * ofRealMat (observabilityGramianTau red τ) +
            (ofRealMat full.B)ᵀ * ofRealMat (crossObservabilityGramianTau full red τ)) := by
    rw [gradCostB_def, ofRealMat_smul_complex, Matrix.transpose_smul, ofRealMat_add_complex,
      Matrix.transpose_add, ofRealMat_mul_complex, ofRealMat_mul_complex, Matrix.transpose_mul,
      Matrix.transpose_mul, ← ofRealMat_transpose_complex (observabilityGramianTau red τ),
      isSymm_observabilityGramianTau red τ,
      ← ofRealMat_transpose_complex (crossObservabilityGramianTau full red τ)ᵀ,
      Matrix.transpose_transpose]
    simp
  rw [hGB, Matrix.smul_mulVec, smul_smul]
  have hhalf : (1 / 2 : ℂ) * (2 : ℂ) = 1 := by norm_num
  rw [hhalf, one_smul, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [observabilityGramianTau_mulVec_eigenvector red τ hv hRed,
    crossObservabilityGramianTau_mulVec_eigenvector full red τ hv hFull,
    Matrix.neg_mulVec, Matrix.mulVec_neg]
  rw [← conjTranspose_timeLimitedTransferFun_mulVec red τ hRed ((ofRealMat red.C) *ᵥ v),
    ← conjTranspose_timeLimitedTransferFun_mulVec full τ hFull ((ofRealMat red.C) *ᵥ v),
    Matrix.sub_mulVec, sub_eq_add_neg]

/-- Canonical Hurwitz specialization of `rightTangentialError`. -/
theorem rightTangentialError_of_isHurwitzStable {n r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype p]
    {full : LtiRealization n m p} (hA : full.A.IsHurwitzStable)
    {red : LtiRealization r m p} (hAr : red.A.IsHurwitzStable) (τ : ℝ)
    {v : r → ℂ} (hv_ne : v ≠ 0) {lam : ℂ}
    (hv : (ofRealMat red.A) *ᵥ v = lam • v) :
    (1 / 2 : ℂ) • ((ofRealMat (gradCostB full red τ))ᵀ *ᵥ v) =
      ((timeLimitedTransferFun red τ (-star lam))ᴴ -
        (timeLimitedTransferFun full τ (-star lam))ᴴ) *ᵥ
        ((ofRealMat red.C) *ᵥ v) :=
  rightTangentialError full red τ hv
    (isUnit_neg_star_eig_sub_ofRealMat hA hAr hv_ne hv)
    (isUnit_neg_star_eig_sub_ofRealMat hAr hAr hv_ne hv)

/-- **Appendix Theorem 2, Left-Tangential Error Identity (column form)**:
for any left eigenpair `(λ_i, w_i)` of `red.A` with `b_i = w_i^H B_r`,
`1/2 (∇_{C_r} J) w_i = [H_{r,τ}(-λ_i^*) - H_τ(-λ_i^*)] b_i^H`. -/
theorem leftTangentialError_mulVec {n r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype m]
    (full : LtiRealization n m p) (red : LtiRealization r m p) (τ : ℝ)
    {w : r → ℂ} {lam : ℂ}
    (hw : Matrix.vecMul (star w) (ofRealMat red.A) = lam • star w)
    (hFull : IsUnit ((-star lam) • (1 : Matrix n n ℂ) - ofRealMat full.A))
    (hRed : IsUnit ((-star lam) • (1 : Matrix r r ℂ) - ofRealMat red.A)) :
    (1 / 2 : ℂ) • (ofRealMat (gradCostC full red τ) *ᵥ w) =
      (timeLimitedTransferFun red τ (-star lam) -
        timeLimitedTransferFun full τ (-star lam)) *ᵥ
        star (Matrix.vecMul (star w) (ofRealMat red.B)) := by
  have hGC :
      ofRealMat (gradCostC full red τ) =
        (2 : ℂ) •
          (ofRealMat red.C * ofRealMat (controllabilityGramianTau red τ) -
            ofRealMat full.C * ofRealMat (crossControllabilityGramianTau full red τ)) := by
    rw [gradCostC_def, ofRealMat_smul_complex, ofRealMat_sub_complex,
      ofRealMat_mul_complex, ofRealMat_mul_complex]
    simp
  rw [hGC, Matrix.smul_mulVec, smul_smul]
  have hhalf : (1 / 2 : ℂ) * (2 : ℂ) = 1 := by norm_num
  rw [hhalf, one_smul, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [controllabilityGramianTau_mulVec_eigenvector red τ hw hRed,
    crossControllabilityGramianTau_mulVec_eigenvector full red τ hw hFull]
  simp only [timeLimitedTransferFun_def, neg_neg, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec]

/-- **Appendix Theorem 2, Left-Tangential Error Identity** (`\ref{LeftTangentialError}`):
for any left eigenpair `(λ_i, w_i)` of `red.A` with `b_i = w_i^H B_r`,
`1/2 w_i^T (∇_{C_r} J)^T = b_i [H_{r,τ}^T(-λ_i^*) - H_τ^T(-λ_i^*)]`. -/
theorem leftTangentialError {n r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype m]
    (full : LtiRealization n m p) (red : LtiRealization r m p) (τ : ℝ)
    {w : r → ℂ} {lam : ℂ}
    (hw : Matrix.vecMul (star w) (ofRealMat red.A) = lam • star w)
    (hFull : IsUnit ((-star lam) • (1 : Matrix n n ℂ) - ofRealMat full.A))
    (hRed : IsUnit ((-star lam) • (1 : Matrix r r ℂ) - ofRealMat red.A)) :
    (1 / 2 : ℂ) • Matrix.vecMul (star w) (ofRealMat (gradCostC full red τ)ᵀ) =
      Matrix.vecMul (Matrix.vecMul (star w) (ofRealMat red.B))
        ((timeLimitedTransferFun red τ (-star lam))ᴴ -
          (timeLimitedTransferFun full τ (-star lam))ᴴ) := by
  have hmul := congrArg star (leftTangentialError_mulVec full red τ hw hFull hRed)
  have hstar_half : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp
  rw [star_smul, hstar_half, star_mulVec_complex, conjTranspose_ofRealMat] at hmul
  rw [star_mulVec_complex, star_star, Matrix.conjTranspose_sub] at hmul
  exact hmul

/-- Canonical Hurwitz specialization of `leftTangentialError`. -/
theorem leftTangentialError_of_isHurwitzStable {n r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype m]
    {full : LtiRealization n m p} (hA : full.A.IsHurwitzStable)
    {red : LtiRealization r m p} (hAr : red.A.IsHurwitzStable) (τ : ℝ)
    {w : r → ℂ} (hw_ne : w ≠ 0) {lam : ℂ}
    (hw : Matrix.vecMul (star w) (ofRealMat red.A) = lam • star w) :
    (1 / 2 : ℂ) • Matrix.vecMul (star w) (ofRealMat (gradCostC full red τ)ᵀ) =
      Matrix.vecMul (Matrix.vecMul (star w) (ofRealMat red.B))
        ((timeLimitedTransferFun red τ (-star lam))ᴴ -
          (timeLimitedTransferFun full τ (-star lam))ᴴ) :=
  leftTangentialError full red τ hw
    (isUnit_neg_star_eig_sub_ofRealMat_left hA hAr hw_ne hw)
    (isUnit_neg_star_eig_sub_ofRealMat_left hAr hAr hw_ne hw)

private lemma deriv_conjTranspose_bilinear_form {k m p : Type*}
    [Fintype k] [DecidableEq k] [Fintype m] [Fintype p]
    (sys : LtiRealization k m p) (τ : ℝ) {lam : ℂ}
    (hSys : IsUnit ((-star lam) • (1 : Matrix k k ℂ) - ofRealMat sys.A))
    (b : m → ℂ) (c : p → ℂ) :
    b ⬝ᵥ ((deriv (timeLimitedTransferFun sys τ) (-star lam))ᴴ *ᵥ c) =
      -(b ⬝ᵥ (((ofRealMat sys.B)ᵀ *
          ((((-star lam) • (1 : Matrix k k ℂ) - ofRealMat sys.A)⁻¹)ᴴ ^ 2) *
          ((1 : Matrix k k ℂ) -
            Complex.exp (lam * (τ : ℂ)) • NormedSpace.exp ((τ : ℂ) • (ofRealMat sys.A)ᵀ)) *
          (ofRealMat sys.C)ᵀ) *ᵥ c)) +
        ((τ : ℂ) * Complex.exp ((τ : ℂ) * lam)) *
          (b ⬝ᵥ (((ofRealMat sys.B)ᵀ *
            (((-star lam) • (1 : Matrix k k ℂ) - ofRealMat sys.A)⁻¹)ᴴ *
            NormedSpace.exp ((τ : ℂ) • (ofRealMat sys.A)ᵀ) *
            (ofRealMat sys.C)ᵀ) *ᵥ c)) := by
  rw [deriv_timeLimitedTransferFun sys τ hSys, timeLimitedTransferFunDeriv_def]
  set R : Matrix k k ℂ := (-star lam) • (1 : Matrix k k ℂ) - ofRealMat sys.A
  set E : Matrix k k ℂ :=
    (1 : Matrix k k ℂ) -
      Complex.exp (lam * (τ : ℂ)) • NormedSpace.exp ((τ : ℂ) • (ofRealMat sys.A)ᵀ)
  have hcomm_exp : Commute (NormedSpace.exp ((τ : ℂ) • ofRealMat sys.A)) R :=
    commute_exp_smul_sub (ofRealMat sys.A) (-star lam) (τ : ℂ)
  have hcomm_inv : Commute (NormedSpace.exp ((τ : ℂ) • ofRealMat sys.A)) R⁻¹ :=
    commute_inv_of_commute hcomm_exp hSys
  have hcomm_expT : Commute (R⁻¹)ᴴ (NormedSpace.exp ((τ : ℂ) • (ofRealMat sys.A)ᵀ)) := by
    rw [Commute, SemiconjBy, ← conjTranspose_exp_ofRealMat,
      ← Matrix.conjTranspose_mul, ← Matrix.conjTranspose_mul, hcomm_inv.eq]
  have hcomm_ET : Commute ((R⁻¹)ᴴ ^ 2) E := by
    rw [Commute, SemiconjBy]
    simp only [E, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_smul, Matrix.smul_mul, (hcomm_expT.pow_left 2).eq]
  have hstar_tau :
      star ((τ : ℂ) * Complex.exp (-(-star lam) * (τ : ℂ))) =
        (τ : ℂ) * Complex.exp ((τ : ℂ) * lam) := by
    rw [star_mul, star_cexp_star_mul]
    simp [mul_comm]
  have hE_conj :
      ((1 : Matrix k k ℂ) -
        Complex.exp (-(-star lam) * (τ : ℂ)) •
          NormedSpace.exp ((τ : ℂ) • ofRealMat sys.A))ᴴ = E := by
    simp only [E, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
      star_cexp_star_mul, conjTranspose_exp_ofRealMat]
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_neg,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_pow, hE_conj, conjTranspose_exp_ofRealMat,
    conjTranspose_ofRealMat, hstar_tau]
  have hterm1 :
      (ofRealMat sys.B)ᵀ * E * ((R⁻¹)ᴴ ^ 2) * -(ofRealMat sys.C)ᵀ =
        -((ofRealMat sys.B)ᵀ * ((R⁻¹)ᴴ ^ 2) * E * (ofRealMat sys.C)ᵀ) := by
    rw [Matrix.mul_neg]
    congr 1
    rw [Matrix.mul_assoc (ofRealMat sys.B)ᵀ E ((R⁻¹)ᴴ ^ 2), ← hcomm_ET.eq,
      ← Matrix.mul_assoc (ofRealMat sys.B)ᵀ ((R⁻¹)ᴴ ^ 2) E]
  have hterm2 :
      (ofRealMat sys.B)ᵀ * NormedSpace.exp ((τ : ℂ) • (ofRealMat sys.A)ᵀ) *
          (R⁻¹)ᴴ * (ofRealMat sys.C)ᵀ =
        (ofRealMat sys.B)ᵀ * (R⁻¹)ᴴ *
          NormedSpace.exp ((τ : ℂ) • (ofRealMat sys.A)ᵀ) * (ofRealMat sys.C)ᵀ := by
    rw [Matrix.mul_assoc (ofRealMat sys.B)ᵀ _ (R⁻¹)ᴴ, ← hcomm_expT.eq,
      ← Matrix.mul_assoc (ofRealMat sys.B)ᵀ (R⁻¹)ᴴ]
  simp only [← Matrix.mul_assoc]
  rw [hterm1, hterm2, Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_neg, dotProduct_smul, smul_eq_mul]

/-- **Appendix Theorem 2, Bi-Tangential Error Identity** (`\ref{BiTangentialError}`):
for any matching left and right eigenpairs `(λ_i, w_i)` and `(λ_i, v_i)` of `red.A` with
`b_i = w_i^H B_r` and `c_i = C_r v_i`,
`1/2 w_i^T (∇_{A_r} J)^T v_i = b_i (d/ds [H_τ^T(s) - H_{r,τ}^T(s)]|_{s = -λ_i^*}) c_i`. -/
theorem biTangentialError {n r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype p] [Fintype m]
    (full : LtiRealization n m p) (red : LtiRealization r m p) (τ : ℝ)
    {Pr : Matrix r r ℝ} {X : Matrix n r ℝ}
    (hPr : Pr * red.Aᵀ + red.A * Pr + red.B * red.Bᵀ = 0) (hPr_symm : Pr.IsSymm)
    (hX : Xᵀ * full.Aᵀ + red.A * Xᵀ + red.B * full.Bᵀ = 0)
    {w v : r → ℂ} {lam : ℂ}
    (hw : Matrix.vecMul (star w) (ofRealMat red.A) = lam • star w)
    (hv : (ofRealMat red.A) *ᵥ v = lam • v)
    (hFull : IsUnit ((-star lam) • (1 : Matrix n n ℂ) - ofRealMat full.A))
    (hRed : IsUnit ((-star lam) • (1 : Matrix r r ℂ) - ofRealMat red.A)) :
    let b := Matrix.vecMul (star w) (ofRealMat red.B)
    let c := (ofRealMat red.C) *ᵥ v
    (1 / 2 : ℂ) *
        ((Matrix.vecMul (star w) (ofRealMat (gradCostA full red τ Pr X)ᵀ)) ⬝ᵥ v) =
      b ⬝ᵥ (((deriv (timeLimitedTransferFun full τ) (-star lam))ᴴ -
        (deriv (timeLimitedTransferFun red τ) (-star lam))ᴴ) *ᵥ c) := by
  dsimp only
  set Qr := observabilityGramianTau red τ
  set Y := crossObservabilityGramianTau full red τ
  set S := matrixS_tau full red τ Pr X
  set b : m → ℂ := Matrix.vecMul (star w) (ofRealMat red.B)
  set c : p → ℂ := (ofRealMat red.C) *ᵥ v
  set Rfull : Matrix n n ℂ := (-star lam) • (1 : Matrix n n ℂ) - ofRealMat full.A
  set Rred : Matrix r r ℂ := (-star lam) • (1 : Matrix r r ℂ) - ofRealMat red.A
  set Efull : Matrix n n ℂ :=
    (1 : Matrix n n ℂ) -
      Complex.exp (lam * (τ : ℂ)) • NormedSpace.exp ((τ : ℂ) • (ofRealMat full.A)ᵀ)
  set Ered : Matrix r r ℂ :=
    (1 : Matrix r r ℂ) -
      Complex.exp (lam * (τ : ℂ)) • NormedSpace.exp ((τ : ℂ) • (ofRealMat red.A)ᵀ)
  have hPr_star : Matrix.vecMul (star w) (ofRealMat Pr) = star (ofRealMat Pr *ᵥ w) := by
    rw [star_mulVec_complex, conjTranspose_ofRealMat, ← ofRealMat_transpose_complex, hPr_symm.eq]
  have hPr_vec :
      star (ofRealMat Pr *ᵥ w) =
        Matrix.vecMul (Matrix.vecMul b (ofRealMat red.B)ᵀ) (Rred⁻¹)ᴴ := by
    rw [lyapunov_mulVec_eigenvector red hPr hw hRed, star_mulVec_complex, star_mulVec_complex,
      conjTranspose_ofRealMat, star_star]
  have hX_star : Matrix.vecMul (star w) (ofRealMat Xᵀ) = star (ofRealMat X *ᵥ w) := by
    rw [star_mulVec_complex, conjTranspose_ofRealMat, ofRealMat_transpose_complex]
  have hX_vec :
      star (ofRealMat X *ᵥ w) =
        Matrix.vecMul (Matrix.vecMul b (ofRealMat full.B)ᵀ) (Rfull⁻¹)ᴴ := by
    rw [sylvester_mulVec_eigenvector full red hX hw hFull, star_mulVec_complex, star_mulVec_complex,
      conjTranspose_ofRealMat, star_star]
  have hterm1 :
      (Matrix.vecMul (star w) (ofRealMat Pr * ofRealMat Qr)) ⬝ᵥ v =
        b ⬝ᵥ (((ofRealMat red.B)ᵀ * ((Rred⁻¹)ᴴ ^ 2) * Ered * (ofRealMat red.C)ᵀ) *ᵥ c) := by
    rw [← Matrix.vecMul_vecMul, hPr_star, hPr_vec, vecMul_dotProduct_eq_dotProduct_mulVec,
      observabilityGramianTau_mulVec_eigenvector red τ hv hRed]
    change Matrix.vecMul (Matrix.vecMul b (ofRealMat red.B)ᵀ) (Rred⁻¹)ᴴ ⬝ᵥ
        ((Rred⁻¹)ᴴ *ᵥ (Ered *ᵥ ((ofRealMat red.C)ᵀ *ᵥ c))) = _
    rw [sq]
    simp only [← vecMul_dotProduct_eq_dotProduct_mulVec, Matrix.vecMul_vecMul,
      ← Matrix.mul_assoc]
  have hterm2 :
      (Matrix.vecMul (star w) (ofRealMat Xᵀ * ofRealMat Y)) ⬝ᵥ v =
        -(b ⬝ᵥ (((ofRealMat full.B)ᵀ * ((Rfull⁻¹)ᴴ ^ 2) * Efull *
          (ofRealMat full.C)ᵀ) *ᵥ c)) := by
    rw [← Matrix.vecMul_vecMul, hX_star, hX_vec, vecMul_dotProduct_eq_dotProduct_mulVec,
      crossObservabilityGramianTau_mulVec_eigenvector full red τ hv hFull]
    change Matrix.vecMul (Matrix.vecMul b (ofRealMat full.B)ᵀ) (Rfull⁻¹)ᴴ ⬝ᵥ
        ((-(Rfull⁻¹)ᴴ) *ᵥ (Efull *ᵥ ((ofRealMat full.C)ᵀ *ᵥ c))) = _
    rw [Matrix.neg_mulVec, dotProduct_neg, sq]
    simp only [← vecMul_dotProduct_eq_dotProduct_mulVec, Matrix.vecMul_vecMul,
      ← Matrix.mul_assoc]
  have hS_split :
      (Matrix.vecMul (star w) (ofRealMat S)) ⬝ᵥ v =
        b ⬝ᵥ (((ofRealMat full.B)ᵀ * (Rfull⁻¹)ᴴ *
          NormedSpace.exp ((τ : ℂ) • (ofRealMat full.A)ᵀ) * (ofRealMat full.C)ᵀ) *ᵥ c) -
        b ⬝ᵥ (((ofRealMat red.B)ᵀ * (Rred⁻¹)ᴴ *
          NormedSpace.exp ((τ : ℂ) • (ofRealMat red.A)ᵀ) * (ofRealMat red.C)ᵀ) *ᵥ c) := by
    have hSc :
        ofRealMat S =
          ofRealMat Xᵀ * NormedSpace.exp ((τ : ℂ) • (ofRealMat full.A)ᵀ) *
            (ofRealMat full.C)ᵀ * ofRealMat red.C -
          ofRealMat Pr * NormedSpace.exp ((τ : ℂ) • (ofRealMat red.A)ᵀ) *
            (ofRealMat red.C)ᵀ * ofRealMat red.C := by
      simp only [S, matrixS_tau_def, ofRealMat_sub_complex, ofRealMat_mul_complex,
        ofRealMat_exp_smul, ofRealMat_transpose_complex]
    rw [hSc, Matrix.vecMul_sub, sub_dotProduct]
    congr 1
    · rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul,
        hX_star, hX_vec]
      simp only [← vecMul_dotProduct_eq_dotProduct_mulVec, Matrix.vecMul_vecMul, c]
    · rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul,
        hPr_star, hPr_vec]
      simp only [← vecMul_dotProduct_eq_dotProduct_mulVec, Matrix.vecMul_vecMul, c]
  have hterm3 :
      (τ : ℂ) *
          ((Matrix.vecMul (star w) (ofRealMat (matrixExpFrechetDeriv (τ • red.A) S))) ⬝ᵥ v) =
        ((τ : ℂ) * Complex.exp ((τ : ℂ) * lam)) *
          (b ⬝ᵥ (((ofRealMat full.B)ᵀ * (Rfull⁻¹)ᴴ *
            NormedSpace.exp ((τ : ℂ) • (ofRealMat full.A)ᵀ) * (ofRealMat full.C)ᵀ) *ᵥ c)) -
        ((τ : ℂ) * Complex.exp ((τ : ℂ) * lam)) *
          (b ⬝ᵥ (((ofRealMat red.B)ᵀ * (Rred⁻¹)ᴴ *
            NormedSpace.exp ((τ : ℂ) • (ofRealMat red.A)ᵀ) * (ofRealMat red.C)ᵀ) *ᵥ c)) := by
    rw [vecMul_matrixExpFrechetDeriv_dotProduct_eq red.A S τ hw hv, ← mul_assoc, hS_split,
      mul_sub]
  have hGA :
      ofRealMat (gradCostA full red τ Pr X)ᵀ =
        (2 : ℂ) •
          (ofRealMat Pr * ofRealMat Qr + ofRealMat Xᵀ * ofRealMat Y +
            (τ : ℂ) • ofRealMat (matrixExpFrechetDeriv (τ • red.A) S)) := by
    rw [gradCostA_def, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_add,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_smul,
      Matrix.transpose_transpose, Matrix.transpose_transpose,
      isSymm_observabilityGramianTau red τ, hPr_symm.eq, ofRealMat_smul_complex,
      ofRealMat_add_complex, ofRealMat_add_complex, ofRealMat_mul_complex,
      ofRealMat_mul_complex, ofRealMat_smul_complex]
    simp [Qr, Y, S]
  rw [hGA, Matrix.vecMul_smul, smul_dotProduct, smul_eq_mul, ← mul_assoc]
  have hhalf : (1 / 2 : ℂ) * (2 : ℂ) = 1 := by norm_num
  rw [hhalf, one_mul, Matrix.vecMul_add, Matrix.vecMul_add, add_dotProduct, add_dotProduct,
    Matrix.vecMul_smul, smul_dotProduct, smul_eq_mul, hterm1, hterm2, hterm3]
  rw [Matrix.sub_mulVec, dotProduct_sub,
    deriv_conjTranspose_bilinear_form full τ hFull b c,
    deriv_conjTranspose_bilinear_form red τ hRed b c]
  ring

/-- Canonical Hurwitz specialization of `biTangentialError`. -/
theorem biTangentialError_of_isHurwitzStable {n r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype p] [Fintype m]
    {full : LtiRealization n m p} (hA : full.A.IsHurwitzStable)
    {red : LtiRealization r m p} (hAr : red.A.IsHurwitzStable) (τ : ℝ)
    {w v : r → ℂ} (hw_ne : w ≠ 0) (hv_ne : v ≠ 0) {lam : ℂ}
    (hw : Matrix.vecMul (star w) (ofRealMat red.A) = lam • star w)
    (hv : (ofRealMat red.A) *ᵥ v = lam • v) :
    let Pr := lyapunovGramian red.A red.B
    let X := sylvesterCrossGramian full.A red.A full.B red.B
    let b := Matrix.vecMul (star w) (ofRealMat red.B)
    let c := (ofRealMat red.C) *ᵥ v
    (1 / 2 : ℂ) *
        ((Matrix.vecMul (star w) (ofRealMat (gradCostA full red τ Pr X)ᵀ)) ⬝ᵥ v) =
      b ⬝ᵥ (((deriv (timeLimitedTransferFun full τ) (-star lam))ᴴ -
        (deriv (timeLimitedTransferFun red τ) (-star lam))ᴴ) *ᵥ c) :=
  biTangentialError full red τ
    (lyapunovGramian_eq_zero hAr red.B)
    (isSymm_lyapunovGramian red.A red.B)
    (sylvesterCrossGramian_eq_zero hA hAr full.B red.B)
    hw hv
    (isUnit_neg_star_eig_sub_ofRealMat hA hAr hv_ne hv)
    (isUnit_neg_star_eig_sub_ofRealMat_left hAr hAr hw_ne hw)

/-- **Appendix Theorem 2, Overparametrization / Off-Diagonal Error Identity** (repaired
`\ref{OverParametrizationError}`): for distinct eigenvalues `λ_i ≠ λ_j` with left eigenvector
`w_i` (`w_i^H A_r = λ_i w_i^H`) and right eigenvector `v_j` (`A_r v_j = λ_j v_j`),
`1/2 w_i^T (∇_{A_r} J)^T v_j = -1/(2(λ_i - λ_j)) [b_i (∇_{B_r} J)^T v_j - w_i^T (∇_{C_r} J)^T c_j]`.
-/
theorem overParametrizationError {n r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype p] [Fintype m]
    (full : LtiRealization n m p) (red : LtiRealization r m p) (τ : ℝ)
    {Pr : Matrix r r ℝ} {X : Matrix n r ℝ}
    (hPr : Pr * red.Aᵀ + red.A * Pr + red.B * red.Bᵀ = 0) (hPr_symm : Pr.IsSymm)
    (hX : Xᵀ * full.Aᵀ + red.A * Xᵀ + red.B * full.Bᵀ = 0)
    {w v : r → ℂ} {lam₁ lam₂ : ℂ}
    (hw : Matrix.vecMul (star w) (ofRealMat red.A) = lam₁ • star w)
    (hv : (ofRealMat red.A) *ᵥ v = lam₂ • v)
    (hne : lam₁ ≠ lam₂) :
    let GA := gradCostA full red τ Pr X
    let GB := gradCostB full red τ
    let GC := gradCostC full red τ
    let b := Matrix.vecMul (star w) (ofRealMat red.B)
    let c := (ofRealMat red.C) *ᵥ v
    (1 / 2 : ℂ) * ((Matrix.vecMul (star w) (ofRealMat GAᵀ)) ⬝ᵥ v) =
      -(1 / (2 * (lam₁ - lam₂))) *
        ((b ⬝ᵥ ((ofRealMat GBᵀ) *ᵥ v)) -
          ((Matrix.vecMul (star w) (ofRealMat GCᵀ)) ⬝ᵥ c)) := by
  dsimp only
  set GA := gradCostA full red τ Pr X
  set GB := gradCostB full red τ
  set GC := gradCostC full red τ
  have hgauge := congrArg ofRealMat (gradCost_commutator_gauge full red τ hPr hPr_symm hX)
  rw [ofRealMat_zero_complex, ofRealMat_sub_complex, ofRealMat_add_complex,
    ofRealMat_sub_complex, ofRealMat_mul_complex, ofRealMat_mul_complex,
    ofRealMat_mul_complex, ofRealMat_mul_complex] at hgauge
  have hpair := congrArg (fun M : Matrix r r ℂ ↦ (Matrix.vecMul (star w) M) ⬝ᵥ v) hgauge
  simp only [Matrix.vecMul_zero, zero_dotProduct, Matrix.vecMul_sub, sub_dotProduct,
    Matrix.vecMul_add, add_dotProduct] at hpair
  have h1 :
      (Matrix.vecMul (star w) (ofRealMat red.A * ofRealMat GAᵀ)) ⬝ᵥ v =
        lam₁ * ((Matrix.vecMul (star w) (ofRealMat GAᵀ)) ⬝ᵥ v) := by
    rw [← Matrix.vecMul_vecMul, hw, Matrix.smul_vecMul, smul_dotProduct, smul_eq_mul]
  have h2 :
      (Matrix.vecMul (star w) (ofRealMat GAᵀ * ofRealMat red.A)) ⬝ᵥ v =
        lam₂ * ((Matrix.vecMul (star w) (ofRealMat GAᵀ)) ⬝ᵥ v) := by
    rw [vecMul_dotProduct_eq_dotProduct_mulVec, ← Matrix.mulVec_mulVec, hv,
      Matrix.mulVec_smul, dotProduct_smul, vecMul_dotProduct_eq_dotProduct_mulVec, smul_eq_mul]
  have h3 :
      (Matrix.vecMul (star w) (ofRealMat red.B * ofRealMat GBᵀ)) ⬝ᵥ v =
        (Matrix.vecMul (star w) (ofRealMat red.B)) ⬝ᵥ ((ofRealMat GBᵀ) *ᵥ v) := by
    rw [vecMul_dotProduct_eq_dotProduct_mulVec, ← Matrix.mulVec_mulVec,
      ← vecMul_dotProduct_eq_dotProduct_mulVec]
  have h4 :
      (Matrix.vecMul (star w) (ofRealMat GCᵀ * ofRealMat red.C)) ⬝ᵥ v =
        (Matrix.vecMul (star w) (ofRealMat GCᵀ)) ⬝ᵥ ((ofRealMat red.C) *ᵥ v) := by
    rw [vecMul_dotProduct_eq_dotProduct_mulVec, ← Matrix.mulVec_mulVec,
      ← vecMul_dotProduct_eq_dotProduct_mulVec]
  rw [h1, h2, h3, h4] at hpair
  have hA : (lam₁ - lam₂) * ((Matrix.vecMul (star w) (ofRealMat GAᵀ)) ⬝ᵥ v) =
      -(((Matrix.vecMul (star w) (ofRealMat red.B)) ⬝ᵥ ((ofRealMat GBᵀ) *ᵥ v)) -
        ((Matrix.vecMul (star w) (ofRealMat GCᵀ)) ⬝ᵥ ((ofRealMat red.C) *ᵥ v))) := by
    linear_combination hpair
  have hsub_ne : lam₁ - lam₂ ≠ 0 := sub_ne_zero.mpr hne
  calc (1 / 2 : ℂ) * ((Matrix.vecMul (star w) (ofRealMat GAᵀ)) ⬝ᵥ v)
      = (1 / (2 * (lam₁ - lam₂))) *
          ((lam₁ - lam₂) * ((Matrix.vecMul (star w) (ofRealMat GAᵀ)) ⬝ᵥ v)) := by
        field_simp [hsub_ne]
    _ = -(1 / (2 * (lam₁ - lam₂))) *
          (((Matrix.vecMul (star w) (ofRealMat red.B)) ⬝ᵥ ((ofRealMat GBᵀ) *ᵥ v)) -
            ((Matrix.vecMul (star w) (ofRealMat GCᵀ)) ⬝ᵥ ((ofRealMat red.C) *ᵥ v))) := by
        rw [hA]
        ring

/-- Canonical Hurwitz specialization of `overParametrizationError`. -/
theorem overParametrizationError_of_isHurwitzStable {n r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype p] [Fintype m]
    {full : LtiRealization n m p} (hA : full.A.IsHurwitzStable)
    {red : LtiRealization r m p} (hAr : red.A.IsHurwitzStable) (τ : ℝ)
    {w v : r → ℂ} {lam₁ lam₂ : ℂ}
    (hw : Matrix.vecMul (star w) (ofRealMat red.A) = lam₁ • star w)
    (hv : (ofRealMat red.A) *ᵥ v = lam₂ • v)
    (hne : lam₁ ≠ lam₂) :
    let GA := gradCostA full red τ (lyapunovGramian red.A red.B)
      (sylvesterCrossGramian full.A red.A full.B red.B)
    let GB := gradCostB full red τ
    let GC := gradCostC full red τ
    let b := Matrix.vecMul (star w) (ofRealMat red.B)
    let c := (ofRealMat red.C) *ᵥ v
    (1 / 2 : ℂ) * ((Matrix.vecMul (star w) (ofRealMat GAᵀ)) ⬝ᵥ v) =
      -(1 / (2 * (lam₁ - lam₂))) *
        ((b ⬝ᵥ ((ofRealMat GBᵀ) *ᵥ v)) -
          ((Matrix.vecMul (star w) (ofRealMat GCᵀ)) ⬝ᵥ c)) :=
  overParametrizationError full red τ
    (lyapunovGramian_eq_zero hAr red.B)
    (isSymm_lyapunovGramian red.A red.B)
    (sylvesterCrossGramian_eq_zero hA hAr full.B red.B)
    hw hv hne

end Theorem2

/-! ### 3. Equivalence of Lyapunov and Tangential Interpolation Optimality Conditions -/

section OptimalityEquivalence

private lemma eq_zero_of_ofRealMat_eq_zero {a b : Type*} {M : Matrix a b ℝ}
    (hM : ofRealMat M = 0) : M = 0 := by
  ext i j
  exact Complex.ofReal_injective (congrArg (fun N : Matrix a b ℂ ↦ N i j) hM)

private lemma matrix_eq_zero_of_mulVec_biorthogonal {m r : Type*}
    [Fintype r] [DecidableEq r]
    {v w : r → (r → ℂ)}
    (hsum : (∑ i : r, Matrix.vecMulVec (v i) (star (w i))) = (1 : Matrix r r ℂ))
    {M : Matrix m r ℝ} (hMv : ∀ i : r, (ofRealMat M) *ᵥ v i = 0) :
    M = 0 := by
  refine eq_zero_of_ofRealMat_eq_zero ?_
  calc ofRealMat M
      = ofRealMat M * (1 : Matrix r r ℂ) := (Matrix.mul_one _).symm
    _ = ofRealMat M * ∑ i : r, Matrix.vecMulVec (v i) (star (w i)) := by rw [← hsum]
    _ = ∑ i : r, ofRealMat M * Matrix.vecMulVec (v i) (star (w i)) := Matrix.mul_sum _ _ _
    _ = ∑ i : r, Matrix.vecMulVec ((ofRealMat M) *ᵥ v i) (star (w i)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ext a b
          simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
            Finset.sum_mul, mul_assoc]
    _ = 0 := by simp [hMv]

private lemma matrix_eq_zero_of_vecMul_biorthogonal {r p : Type*}
    [Fintype r] [DecidableEq r]
    {v w : r → (r → ℂ)}
    (hsum : (∑ i : r, Matrix.vecMulVec (v i) (star (w i))) = (1 : Matrix r r ℂ))
    {M : Matrix r p ℝ} (hMw : ∀ i : r, Matrix.vecMul (star (w i)) (ofRealMat M) = 0) :
    M = 0 := by
  refine eq_zero_of_ofRealMat_eq_zero ?_
  calc ofRealMat M
      = (1 : Matrix r r ℂ) * ofRealMat M := (Matrix.one_mul _).symm
    _ = (∑ i : r, Matrix.vecMulVec (v i) (star (w i))) * ofRealMat M := by rw [← hsum]
    _ = ∑ i : r, Matrix.vecMulVec (v i) (star (w i)) * ofRealMat M := Matrix.sum_mul _ _ _
    _ = ∑ i : r, Matrix.vecMulVec (v i) (Matrix.vecMul (star (w i)) (ofRealMat M)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ext a b
          simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.vecMul, dotProduct,
            Finset.mul_sum, mul_assoc]
    _ = 0 := by
          ext a b
          simp [hMw, Matrix.vecMulVec]

private lemma matrix_eq_zero_of_bilinear_biorthogonal {r : Type*}
    [Fintype r] [DecidableEq r]
    {v w : r → (r → ℂ)}
    (hsum : (∑ i : r, Matrix.vecMulVec (v i) (star (w i))) = (1 : Matrix r r ℂ))
    {M : Matrix r r ℝ}
    (hM : ∀ i j : r, (Matrix.vecMul (star (w i)) (ofRealMat M)) ⬝ᵥ v j = 0) :
    M = 0 := by
  refine matrix_eq_zero_of_mulVec_biorthogonal hsum fun j ↦ ?_
  calc (ofRealMat M) *ᵥ v j
      = (1 : Matrix r r ℂ) *ᵥ ((ofRealMat M) *ᵥ v j) := (Matrix.one_mulVec _).symm
    _ = (∑ i : r, Matrix.vecMulVec (v i) (star (w i))) *ᵥ ((ofRealMat M) *ᵥ v j) := by
          rw [← hsum]
    _ = ∑ i : r, Matrix.vecMulVec (v i) (star (w i)) *ᵥ ((ofRealMat M) *ᵥ v j) :=
          Matrix.sum_mulVec _ _ _
    _ = ∑ i : r, (star (w i) ⬝ᵥ ((ofRealMat M) *ᵥ v j)) • v i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ext a
          simp [Matrix.vecMulVec, Matrix.mulVec, dotProduct, Finset.mul_sum,
            mul_comm, mul_left_comm]
    _ = 0 := by
          simp_rw [← vecMul_dotProduct_eq_dotProduct_mulVec, hM, zero_smul, Finset.sum_const_zero]

private lemma eig_ne_zero_of_biorthogonal {r : Type*} [Fintype r] [DecidableEq r]
    {v w : r → (r → ℂ)}
    (hvw : (Matrix.of fun i j ↦ w j i)ᴴ * (Matrix.of fun i j ↦ v j i) = 1) (i : r) :
    v i ≠ 0 ∧ w i ≠ 0 := by
  have hii := congrArg (fun M : Matrix r r ℂ ↦ M i i) hvw
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.one_apply_eq] at hii
  refine ⟨?_, ?_⟩
  · intro hv0
    have hsum : (∑ x : r, star (w i x) * v i x) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by simp [hv0]
    rw [hsum] at hii
    exact zero_ne_one hii
  · intro hw0
    have hsum : (∑ x : r, star (w i x) * v i x) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by simp [hw0]
    rw [hsum] at hii
    exact zero_ne_one hii

/-- **Equivalence of Gradient Stationarity and Tangential Interpolation Optimality**
(Remark 1 and Appendix lines 617–618): when `red.A` has `r` distinct eigenvalues `λ_1, ..., λ_r`
with biorthogonal right and left eigenvectors `(v_i, w_i)` (`Wᴴ V = I_r`), vanishing of the three
closed-form gradients `(∇_{A_r} J, ∇_{B_r} J, ∇_{C_r} J)` is equivalent to the right-, left-, and
bi-tangential interpolation conditions at `-λ_1^*, ..., -λ_r^*`. -/
theorem gradCost_eq_zero_iff_tangentialInterpolation {n r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype p] [Fintype m]
    (full : LtiRealization n m p) (red : LtiRealization r m p) (τ : ℝ)
    {Pr : Matrix r r ℝ} {X : Matrix n r ℝ}
    (hPr : Pr * red.Aᵀ + red.A * Pr + red.B * red.Bᵀ = 0) (hPr_symm : Pr.IsSymm)
    (hX : Xᵀ * full.Aᵀ + red.A * Xᵀ + red.B * full.Bᵀ = 0)
    (v w : r → (r → ℂ)) (lam : r → ℂ)
    (hv : ∀ i : r, (ofRealMat red.A) *ᵥ v i = lam i • v i)
    (hw : ∀ i : r, Matrix.vecMul (star (w i)) (ofRealMat red.A) = lam i • star (w i))
    (hvw : (Matrix.of fun i j ↦ w j i)ᴴ * (Matrix.of fun i j ↦ v j i) = 1)
    (hlam : Pairwise fun i j : r ↦ lam i ≠ lam j)
    (hFull : ∀ i : r, IsUnit ((-star (lam i)) • (1 : Matrix n n ℂ) - ofRealMat full.A))
    (hRed : ∀ i : r, IsUnit ((-star (lam i)) • (1 : Matrix r r ℂ) - ofRealMat red.A)) :
    (gradCostA full red τ Pr X = 0 ∧
        gradCostB full red τ = 0 ∧
        gradCostC full red τ = 0) ↔
      ((∀ i : r,
          (timeLimitedTransferFun full τ (-star (lam i)))ᴴ *ᵥ (ofRealMat red.C *ᵥ v i) =
            (timeLimitedTransferFun red τ (-star (lam i)))ᴴ *ᵥ (ofRealMat red.C *ᵥ v i)) ∧
        (∀ i : r,
          Matrix.vecMul (Matrix.vecMul (star (w i)) (ofRealMat red.B))
              (timeLimitedTransferFun full τ (-star (lam i)))ᴴ =
            Matrix.vecMul (Matrix.vecMul (star (w i)) (ofRealMat red.B))
              (timeLimitedTransferFun red τ (-star (lam i)))ᴴ) ∧
        (∀ i : r,
          (Matrix.vecMul (star (w i)) (ofRealMat red.B)) ⬝ᵥ
              ((deriv (timeLimitedTransferFun full τ) (-star (lam i)))ᴴ *ᵥ
                (ofRealMat red.C *ᵥ v i)) =
            (Matrix.vecMul (star (w i)) (ofRealMat red.B)) ⬝ᵥ
              ((deriv (timeLimitedTransferFun red τ) (-star (lam i)))ᴴ *ᵥ
                (ofRealMat red.C *ᵥ v i)))) := by
  have hsum : (∑ i : r, Matrix.vecMulVec (v i) (star (w i))) = (1 : Matrix r r ℂ) :=
    sum_vecMulVec_eq_one_of_biorthogonal v w hvw
  constructor
  · rintro ⟨hGA, hGB, hGC⟩
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · have hrt := rightTangentialError full red τ (hv i) (hFull i) (hRed i)
      rw [hGB, ofRealMat_zero_complex, Matrix.transpose_zero, Matrix.zero_mulVec, smul_zero,
        Matrix.sub_mulVec] at hrt
      exact (sub_eq_zero.mp hrt.symm).symm
    · have hlt := leftTangentialError full red τ (hw i) (hFull i) (hRed i)
      rw [hGC, Matrix.transpose_zero, ofRealMat_zero_complex, Matrix.vecMul_zero, smul_zero,
        Matrix.vecMul_sub] at hlt
      exact (sub_eq_zero.mp hlt.symm).symm
    · have hbt := biTangentialError full red τ hPr hPr_symm hX (hw i) (hv i) (hFull i) (hRed i)
      dsimp only at hbt
      rw [hGA, Matrix.transpose_zero, ofRealMat_zero_complex, Matrix.vecMul_zero,
        zero_dotProduct, mul_zero, Matrix.sub_mulVec, dotProduct_sub] at hbt
      exact sub_eq_zero.mp hbt.symm
  · rintro ⟨hRight, hLeft, hBi⟩
    have hGB : gradCostB full red τ = 0 := by
      rw [← Matrix.transpose_eq_zero]
      refine matrix_eq_zero_of_mulVec_biorthogonal hsum fun i ↦ ?_
      have hrt := rightTangentialError full red τ (hv i) (hFull i) (hRed i)
      rw [Matrix.sub_mulVec, hRight i, sub_self, smul_eq_zero] at hrt
      exact hrt.resolve_left (by norm_num)
    have hGC : gradCostC full red τ = 0 := by
      rw [← Matrix.transpose_eq_zero]
      refine matrix_eq_zero_of_vecMul_biorthogonal hsum fun i ↦ ?_
      have hlt := leftTangentialError full red τ (hw i) (hFull i) (hRed i)
      rw [Matrix.vecMul_sub, hLeft i, sub_self, smul_eq_zero] at hlt
      exact hlt.resolve_left (by norm_num)
    have hGA : gradCostA full red τ Pr X = 0 := by
      rw [← Matrix.transpose_eq_zero]
      refine matrix_eq_zero_of_bilinear_biorthogonal hsum fun i j ↦ ?_
      by_cases hij : i = j
      · subst hij
        have hbt := biTangentialError full red τ hPr hPr_symm hX (hw i) (hv i) (hFull i) (hRed i)
        dsimp only at hbt
        rw [Matrix.sub_mulVec, dotProduct_sub, hBi i, sub_self, mul_eq_zero] at hbt
        exact hbt.resolve_left (by norm_num)
      · have hop := overParametrizationError full red τ hPr hPr_symm hX
          (hw i) (hv j) (hlam hij)
        dsimp only at hop
        rw [hGB, hGC, Matrix.transpose_zero, Matrix.transpose_zero, ofRealMat_zero_complex,
          ofRealMat_zero_complex, Matrix.zero_mulVec, Matrix.vecMul_zero, zero_dotProduct,
          dotProduct_zero, sub_self, mul_zero, mul_eq_zero] at hop
        exact hop.resolve_left (by norm_num)
    exact ⟨hGA, hGB, hGC⟩

/-- Canonical Hurwitz specialization of `gradCost_eq_zero_iff_tangentialInterpolation` using
`lyapunovGramian` and `sylvesterCrossGramian`. -/
theorem gradCost_eq_zero_iff_tangentialInterpolation_of_isHurwitzStable {n r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype p] [Fintype m]
    {full : LtiRealization n m p} (hA : full.A.IsHurwitzStable)
    {red : LtiRealization r m p} (hAr : red.A.IsHurwitzStable) (τ : ℝ)
    (v w : r → (r → ℂ)) (lam : r → ℂ)
    (hv : ∀ i : r, (ofRealMat red.A) *ᵥ v i = lam i • v i)
    (hw : ∀ i : r, Matrix.vecMul (star (w i)) (ofRealMat red.A) = lam i • star (w i))
    (hvw : (Matrix.of fun i j ↦ w j i)ᴴ * (Matrix.of fun i j ↦ v j i) = 1)
    (hlam : Pairwise fun i j : r ↦ lam i ≠ lam j) :
    let Pr := lyapunovGramian red.A red.B
    let X := sylvesterCrossGramian full.A red.A full.B red.B
    (gradCostA full red τ Pr X = 0 ∧
        gradCostB full red τ = 0 ∧
        gradCostC full red τ = 0) ↔
      ((∀ i : r,
          (timeLimitedTransferFun full τ (-star (lam i)))ᴴ *ᵥ (ofRealMat red.C *ᵥ v i) =
            (timeLimitedTransferFun red τ (-star (lam i)))ᴴ *ᵥ (ofRealMat red.C *ᵥ v i)) ∧
        (∀ i : r,
          Matrix.vecMul (Matrix.vecMul (star (w i)) (ofRealMat red.B))
              (timeLimitedTransferFun full τ (-star (lam i)))ᴴ =
            Matrix.vecMul (Matrix.vecMul (star (w i)) (ofRealMat red.B))
              (timeLimitedTransferFun red τ (-star (lam i)))ᴴ) ∧
        (∀ i : r,
          (Matrix.vecMul (star (w i)) (ofRealMat red.B)) ⬝ᵥ
              ((deriv (timeLimitedTransferFun full τ) (-star (lam i)))ᴴ *ᵥ
                (ofRealMat red.C *ᵥ v i)) =
            (Matrix.vecMul (star (w i)) (ofRealMat red.B)) ⬝ᵥ
              ((deriv (timeLimitedTransferFun red τ) (-star (lam i)))ᴴ *ᵥ
                (ofRealMat red.C *ᵥ v i)))) := by
  have heig : ∀ i : r, v i ≠ 0 ∧ w i ≠ 0 := eig_ne_zero_of_biorthogonal hvw
  exact gradCost_eq_zero_iff_tangentialInterpolation full red τ
    (lyapunovGramian_eq_zero hAr red.B)
    (isSymm_lyapunovGramian red.A red.B)
    (sylvesterCrossGramian_eq_zero hA hAr full.B red.B)
    v w lam hv hw hvw hlam
    (fun i ↦ isUnit_neg_star_eig_sub_ofRealMat hA hAr (heig i).1 (hv i))
    (fun i ↦ isUnit_neg_star_eig_sub_ofRealMat hAr hAr (heig i).1 (hv i))

/-- **Equivalence with Diagonalized Lyapunov Stationarity Conditions** (Remark 1): when `red.A`
possesses a biorthogonal eigenbasis `(v_i, w_i)` (`Wᴴ V = I_r`), vanishing of `(∇_{A_r} J,
∇_{B_r} J, ∇_{C_r} J)` is equivalent to vanishing of their modal projections
`w_i^H (∇_{A_r} J)^T v_j = 0`, `(∇_{B_r} J)^T v_i = 0`, and `(∇_{C_r} J) w_i = 0`. -/
theorem gradCost_eq_zero_iff_diagonalLyapunov {n r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype p] [Fintype m]
    (full : LtiRealization n m p) (red : LtiRealization r m p) (τ : ℝ)
    (Pr : Matrix r r ℝ) (X : Matrix n r ℝ)
    (v w : r → (r → ℂ))
    (hvw : (Matrix.of fun i j ↦ w j i)ᴴ * (Matrix.of fun i j ↦ v j i) = 1) :
    (gradCostA full red τ Pr X = 0 ∧
        gradCostB full red τ = 0 ∧
        gradCostC full red τ = 0) ↔
      ((∀ i j : r,
          (Matrix.vecMul (star (w i)) (ofRealMat (gradCostA full red τ Pr X)ᵀ)) ⬝ᵥ
            v j = 0) ∧
        (∀ i : r, (ofRealMat (gradCostB full red τ))ᵀ *ᵥ v i = 0) ∧
        (∀ i : r, ofRealMat (gradCostC full red τ) *ᵥ w i = 0)) := by
  have hsum : (∑ i : r, Matrix.vecMulVec (v i) (star (w i))) = (1 : Matrix r r ℂ) :=
    sum_vecMulVec_eq_one_of_biorthogonal v w hvw
  constructor
  · rintro ⟨hGA, hGB, hGC⟩
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · simp [hGA, ofRealMat_zero_complex]
    · simp [hGB, ofRealMat_zero_complex]
    · simp [hGC, ofRealMat_zero_complex]
  · rintro ⟨hGA, hGB, hGC⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [← Matrix.transpose_eq_zero]
      exact matrix_eq_zero_of_bilinear_biorthogonal hsum hGA
    · rw [← Matrix.transpose_eq_zero]
      exact matrix_eq_zero_of_mulVec_biorthogonal hsum hGB
    · rw [← Matrix.transpose_eq_zero]
      refine matrix_eq_zero_of_vecMul_biorthogonal hsum fun i ↦ ?_
      have h := congrArg star (hGC i)
      rwa [star_mulVec_complex, conjTranspose_ofRealMat, star_zero] at h

end OptimalityEquivalence

end Papers.arxiv_2201_00662

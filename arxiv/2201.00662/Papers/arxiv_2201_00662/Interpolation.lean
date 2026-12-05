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

public import Papers.arxiv_2201_00662.Gradients

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Transfer Functions, Resolvent Differentiation, and Eigenvector Gramians

This module develops the complex-analytic and spectral machinery for the Appendix of Das,
Krishnaswamy, and Majhi (`arXiv:2201.00662v1`):

1. **Continuous-time transfer function and partial fraction expansion**:
   `transferFun sys s = C (s I_n - A)⁻¹ B` (`\ref{PartialFrac}`) and its dyadic sum expansion
   `transferFun_eq_sum_outer` over biorthogonal left and right eigenvectors.
2. **Complex differentiation of the time-limited transfer function**:
   `hasDerivAt_resolvent`, `hasDerivAt_timeLimitedTransferFun`, and
   `deriv_timeLimitedTransferFun` (`\ref{time-limited transfer function}`).
3. **Hurwitz resolvent invertibility**:
   `isUnit_sub_ofRealMat_of_isHurwitzStable`, `isUnit_neg_star_eig_sub_ofRealMat`, and
   `isUnit_neg_star_eig_sub_ofRealMat_left`.
4. **Eigenvector-projected Gramians and matrix exponential Fréchet derivatives**:
   `crossControllabilityGramianTau_mulVec_eigenvector`, `sylvester_mulVec_eigenvector`,
   `controllabilityGramianTau_mulVec_eigenvector`, `lyapunov_mulVec_eigenvector`,
   `crossObservabilityGramianTau_mulVec_eigenvector`,
   `observabilityGramianTau_mulVec_eigenvector`, `vecMul_matrixExpFrechetDeriv_dotProduct_eq`,
   and `vecMul_matrixExpFrechetDeriv_dotProduct_ne` (`\ref{xitau}`–`\ref{qitau}`).

## Main declarations

- `Papers.arxiv_2201_00662.ofRealMat_zero_complex`,
  `Papers.arxiv_2201_00662.ofRealMat_add_complex`,
  `Papers.arxiv_2201_00662.ofRealMat_sub_complex`,
  `Papers.arxiv_2201_00662.ofRealMat_neg_complex`,
  `Papers.arxiv_2201_00662.ofRealMat_smul_complex`,
  `Papers.arxiv_2201_00662.ofRealMat_mul_complex`,
  `Papers.arxiv_2201_00662.ofRealMat_one_complex`,
  `Papers.arxiv_2201_00662.ofRealMat_transpose_complex`,
  `Papers.arxiv_2201_00662.ofRealMat_exp_smul`,
  `Papers.arxiv_2201_00662.conjTranspose_ofRealMat`,
  `Papers.arxiv_2201_00662.conjTranspose_exp`,
  `Papers.arxiv_2201_00662.conjTranspose_exp_ofRealMat`,
  `Papers.arxiv_2201_00662.conjTranspose_inv_of_isUnit`,
  `Papers.arxiv_2201_00662.star_mulVec_complex`,
  `Papers.arxiv_2201_00662.star_vecMul_complex`,
  `Papers.arxiv_2201_00662.vecMul_dotProduct_eq_dotProduct_mulVec`,
  `Papers.arxiv_2201_00662.commute_exp_smul_sub`,
  `Papers.arxiv_2201_00662.commute_inv_of_commute`,
  `Papers.arxiv_2201_00662.sum_vecMulVec_eq_one_of_biorthogonal`,
  `Papers.arxiv_2201_00662.transferFun`, `Papers.arxiv_2201_00662.transferFun_def`,
  `Papers.arxiv_2201_00662.transferFun_eq_sum_outer`.
- `Papers.arxiv_2201_00662.hasDerivAt_resolvent`,
  `Papers.arxiv_2201_00662.hasDerivAt_timeLimitedTransferFun`,
  `Papers.arxiv_2201_00662.deriv_timeLimitedTransferFun`.
- `Papers.arxiv_2201_00662.isUnit_sub_ofRealMat_of_isHurwitzStable`,
  `Papers.arxiv_2201_00662.isUnit_neg_star_eig_sub_ofRealMat`,
  `Papers.arxiv_2201_00662.isUnit_neg_star_eig_sub_ofRealMat_left`.
- `Papers.arxiv_2201_00662.crossControllabilityGramianTau_mulVec_eigenvector`,
  `Papers.arxiv_2201_00662.sylvester_mulVec_eigenvector`,
  `Papers.arxiv_2201_00662.controllabilityGramianTau_mulVec_eigenvector`,
  `Papers.arxiv_2201_00662.lyapunov_mulVec_eigenvector`,
  `Papers.arxiv_2201_00662.crossObservabilityGramianTau_mulVec_eigenvector`,
  `Papers.arxiv_2201_00662.observabilityGramianTau_mulVec_eigenvector`,
  `Papers.arxiv_2201_00662.vecMul_matrixExpFrechetDeriv_dotProduct_eq`,
  `Papers.arxiv_2201_00662.vecMul_matrixExpFrechetDeriv_dotProduct_ne`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Topology
open scoped Matrix

namespace Papers.arxiv_2201_00662

/-! ### 1. Complex Matrix Helpers, Transfer Function, and Partial Fraction Expansion -/

section TransferFunction

/-- Complexification preserves matrix multiplication. -/
theorem ofRealMat_mul_complex {a b c : Type*} [Fintype b]
    (M : Matrix a b ℝ) (N : Matrix b c ℝ) :
    ofRealMat (M * N) = ofRealMat M * ofRealMat N := by
  ext i j
  simp [Matrix.mul_apply]

/-- Complexification of the identity matrix is the complex identity matrix. -/
theorem ofRealMat_one_complex {n : Type*} [DecidableEq n] :
    ofRealMat (1 : Matrix n n ℝ) = (1 : Matrix n n ℂ) := by
  ext i j
  simp [Matrix.one_apply]
  split_ifs <;> simp

/-- Complexification commutes with matrix transposition. -/
theorem ofRealMat_transpose_complex {a b : Type*} (M : Matrix a b ℝ) :
    ofRealMat Mᵀ = (ofRealMat M)ᵀ := by
  ext i j
  rfl

/-- Conjugate transpose of a complexified real matrix equals its transpose. -/
theorem conjTranspose_ofRealMat {a b : Type*} (M : Matrix a b ℝ) :
    (ofRealMat M)ᴴ = (ofRealMat M)ᵀ := by
  ext i j
  simp

/-- Conjugate transpose of a complex matrix-vector product `M *ᵥ u`. -/
theorem star_mulVec_complex {a b : Type*} [Fintype b]
    (M : Matrix a b ℂ) (u : b → ℂ) :
    star (M *ᵥ u) = Matrix.vecMul (star u) Mᴴ := by
  ext i
  simp [Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]

/-- Conjugate transpose of a complex vector-matrix product `vecMul u M`. -/
theorem star_vecMul_complex {a b : Type*} [Fintype a]
    (u : a → ℂ) (M : Matrix a b ℂ) :
    star (Matrix.vecMul u M) = Mᴴ *ᵥ star u := by
  ext j
  simp [Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]

/-- Associativity of vector-matrix multiplication and dot product over `ℂ`. -/
theorem vecMul_dotProduct_eq_dotProduct_mulVec {a b : Type*} [Fintype a] [Fintype b]
    (u : a → ℂ) (M : Matrix a b ℂ) (v : b → ℂ) :
    (Matrix.vecMul u M) ⬝ᵥ v = u ⬝ᵥ (M *ᵥ v) := by
  simp only [dotProduct, Matrix.vecMul, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Continuous-time transfer function `H(s) = C (s I_n - A)⁻¹ B` of an LTI realization. -/
def transferFun {n m p : Type*} [Fintype n] [DecidableEq n]
    (sys : LtiRealization n m p) (s : ℂ) : Matrix p m ℂ :=
  ofRealMat sys.C * (s • (1 : Matrix n n ℂ) - ofRealMat sys.A)⁻¹ * ofRealMat sys.B

/-- Definitional expansion of `transferFun`. -/
theorem transferFun_def {n m p : Type*} [Fintype n] [DecidableEq n]
    (sys : LtiRealization n m p) (s : ℂ) :
    transferFun sys s =
      ofRealMat sys.C * (s • (1 : Matrix n n ℂ) - ofRealMat sys.A)⁻¹ * ofRealMat sys.B :=
  rfl

private lemma mul_vecMulVec_eq_vecMulVec_mulVec {a b c : Type*} [Fintype b]
    (M : Matrix a b ℂ) (u : b → ℂ) (v : c → ℂ) :
    M * Matrix.vecMulVec u v = Matrix.vecMulVec (M *ᵥ u) v := by
  ext i j
  simp [Matrix.mul_apply, Matrix.vecMulVec, Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]

private lemma vecMulVec_mul_eq_vecMulVec_vecMul {a b c : Type*} [Fintype b]
    (u : a → ℂ) (v : b → ℂ) (M : Matrix b c ℂ) :
    Matrix.vecMulVec u v * M = Matrix.vecMulVec u (Matrix.vecMul v M) := by
  ext i j
  simp [Matrix.mul_apply, Matrix.vecMulVec, Matrix.vecMul, dotProduct, Finset.mul_sum, mul_assoc]

private lemma mul_eq_one_of_left_inv_complex {r : Type*} [Fintype r] [DecidableEq r]
    {A B : Matrix r r ℂ} (h : A * B = 1) : B * A = 1 := by
  have hdet : A.det * B.det = 1 := by
    rw [← Matrix.det_mul, h, Matrix.det_one]
  have hB_det : IsUnit B.det := isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul_eq_one hdet)
  have hinv : B⁻¹ = A := Matrix.inv_eq_left_inv h
  rw [← hinv]
  exact Matrix.mul_nonsing_inv B hB_det

/-- Biorthogonality `Wᴴ * V = 1` implies the rank-one spectral projector resolution of the identity
`∑ i, vecMulVec (v i) (star (w i)) = 1`. -/
theorem sum_vecMulVec_eq_one_of_biorthogonal {r : Type*} [Fintype r] [DecidableEq r]
    (v w : r → (r → ℂ))
    (hvw : (Matrix.of fun i j ↦ w j i)ᴴ * (Matrix.of fun i j ↦ v j i) = 1) :
    (∑ i : r, Matrix.vecMulVec (v i) (star (w i))) = (1 : Matrix r r ℂ) := by
  let V : Matrix r r ℂ := Matrix.of fun i j ↦ v j i
  let W : Matrix r r ℂ := Matrix.of fun i j ↦ w j i
  have hVW : V * Wᴴ = 1 := mul_eq_one_of_left_inv_complex hvw
  ext a b
  have hab := congrArg (fun M : Matrix r r ℂ ↦ M a b) hVW
  simp only [Matrix.sum_apply, Matrix.vecMulVec_apply]
  simpa [V, W, Matrix.mul_apply, Matrix.conjTranspose_apply] using hab

/-- Partial fraction expansion of `transferFun` over a biorthogonal eigenbasis of `red.A`. -/
theorem transferFun_eq_sum_outer {r m p : Type*} [Fintype r] [DecidableEq r]
    (red : LtiRealization r m p) (v w : r → (r → ℂ)) (lam : r → ℂ)
    (hv : ∀ i : r, (ofRealMat red.A) *ᵥ v i = lam i • v i)
    (hw : ∀ i : r, Matrix.vecMul (star (w i)) (ofRealMat red.A) = lam i • star (w i))
    (hvw : (Matrix.of fun i j ↦ w j i)ᴴ * (Matrix.of fun i j ↦ v j i) = 1)
    {s : ℂ} (hs : ∀ i : r, s ≠ lam i) :
    IsUnit (s • (1 : Matrix r r ℂ) - ofRealMat red.A) ∧
      transferFun red s =
        ∑ i : r, (s - lam i)⁻¹ •
          Matrix.vecMulVec (ofRealMat red.C *ᵥ v i)
            (Matrix.vecMul (star (w i)) (ofRealMat red.B)) := by
  have hsum_proj : (∑ i : r, Matrix.vecMulVec (v i) (star (w i))) = (1 : Matrix r r ℂ) :=
    sum_vecMulVec_eq_one_of_biorthogonal v w hvw
  let R : Matrix r r ℂ := ∑ i : r, (s - lam i)⁻¹ • Matrix.vecMulVec (v i) (star (w i))
  have hSR : (s • (1 : Matrix r r ℂ) - ofRealMat red.A) * R = 1 := by
    rw [Matrix.mul_sum]
    calc ∑ i : r, (s • (1 : Matrix r r ℂ) - ofRealMat red.A) *
            ((s - lam i)⁻¹ • Matrix.vecMulVec (v i) (star (w i)))
        = ∑ i : r, (s - lam i)⁻¹ •
            ((s • (1 : Matrix r r ℂ) - ofRealMat red.A) *
              Matrix.vecMulVec (v i) (star (w i))) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Matrix.mul_smul]
      _ = ∑ i : r, (s - lam i)⁻¹ •
            Matrix.vecMulVec ((s • (1 : Matrix r r ℂ) - ofRealMat red.A) *ᵥ v i)
              (star (w i)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [mul_vecMulVec_eq_vecMulVec_mulVec]
      _ = ∑ i : r, (s - lam i)⁻¹ •
            Matrix.vecMulVec ((s - lam i) • v i) (star (w i)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hv i, sub_smul]
      _ = ∑ i : r, Matrix.vecMulVec (v i) (star (w i)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ext a b
            have hne : s - lam i ≠ 0 := sub_ne_zero.mpr (hs i)
            simp [Matrix.vecMulVec, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hne]
      _ = 1 := hsum_proj
  have hRS : R * (s • (1 : Matrix r r ℂ) - ofRealMat red.A) = 1 := by
    rw [Matrix.sum_mul]
    calc ∑ i : r, ((s - lam i)⁻¹ • Matrix.vecMulVec (v i) (star (w i))) *
            (s • (1 : Matrix r r ℂ) - ofRealMat red.A)
        = ∑ i : r, (s - lam i)⁻¹ •
            (Matrix.vecMulVec (v i) (star (w i)) *
              (s • (1 : Matrix r r ℂ) - ofRealMat red.A)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Matrix.smul_mul]
      _ = ∑ i : r, (s - lam i)⁻¹ •
            Matrix.vecMulVec (v i)
              (Matrix.vecMul (star (w i)) (s • (1 : Matrix r r ℂ) - ofRealMat red.A)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [vecMulVec_mul_eq_vecMulVec_vecMul]
      _ = ∑ i : r, (s - lam i)⁻¹ •
            Matrix.vecMulVec (v i) ((s - lam i) • star (w i)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMul_one, hw i, sub_smul]
      _ = ∑ i : r, Matrix.vecMulVec (v i) (star (w i)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ext a b
            have hne : s - lam i ≠ 0 := sub_ne_zero.mpr (hs i)
            simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
            rw [mul_left_comm (s - lam i)⁻¹, ← mul_assoc (s - lam i)⁻¹,
              inv_mul_cancel₀ hne, one_mul]
      _ = 1 := hsum_proj
  have hunit : IsUnit (s • (1 : Matrix r r ℂ) - ofRealMat red.A) :=
    ⟨⟨s • (1 : Matrix r r ℂ) - ofRealMat red.A, R, hSR, hRS⟩, rfl⟩
  have hinv : (s • (1 : Matrix r r ℂ) - ofRealMat red.A)⁻¹ = R :=
    Matrix.inv_eq_right_inv hSR
  refine ⟨hunit, ?_⟩
  rw [transferFun_def, hinv]
  dsimp only [R]
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  rw [mul_vecMulVec_eq_vecMulVec_mulVec, vecMulVec_mul_eq_vecMulVec_vecMul]

end TransferFunction

/-! ### 2. Complex Differentiation of the Time-Limited Transfer Function -/

section TransferDerivative

private def mkMatrixCLM (a b : Type*) : (a → b → ℂ) →L[ℂ] Matrix a b ℂ where
  toFun := Matrix.of
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by
    apply continuous_matrix
    intro i j
    exact (continuous_apply j).comp (continuous_apply i)

private def entryMatrixCLM {a b : Type*} (i : a) (j : b) : Matrix a b ℂ →L[ℂ] ℂ where
  toFun M := M i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_apply_apply i j

@[simp]
private lemma mkMatrixCLM_apply (a b : Type*) (f : a → b → ℂ) :
    mkMatrixCLM a b f = Matrix.of f := rfl

@[simp]
private lemma entryMatrixCLM_apply {a b : Type*} (i : a) (j : b) (M : Matrix a b ℂ) :
    entryMatrixCLM i j M = M i j := rfl

private lemma hasDerivAt_matrix_of_entries {a b : Type*}
    {f : ℂ → Matrix a b ℂ} {f' : Matrix a b ℂ} {s : ℂ}
    (h : ∀ i j, HasDerivAt (fun z ↦ f z i j) (f' i j) s) :
    HasDerivAt f f' s := by
  have hpi : (fun p : ℂ × ℂ ↦ (fun i j ↦ f p.1 i j - f p.2 i j - (p.1 - p.2) * f' i j))
      =o[ℂ; 𝓝 s ×ˢ pure s] (fun p : ℂ × ℂ ↦ p.1 - p.2) := by
    rw [Asymptotics.isLittleOTVS_pi]
    intro i
    rw [Asymptotics.isLittleOTVS_pi]
    intro j
    simpa [smul_eq_mul, mul_comm] using (h i j).isLittleOTVS
  refine HasFDerivAtFilter.of_isLittleOTVS ?_
  have hcomp := (mkMatrixCLM a b).isBigOTVS_comp.trans_isLittleOTVS hpi
  refine hcomp.congr_left fun p ↦ ?_
  ext i j
  simp [mul_comm]

private lemma hasDerivAt_matrix_entry {a b : Type*}
    {f : ℂ → Matrix a b ℂ} {f' : Matrix a b ℂ} {s : ℂ}
    (hf : HasDerivAt f f' s) (i : a) (j : b) :
    HasDerivAt (fun z ↦ f z i j) (f' i j) s := by
  refine HasFDerivAtFilter.of_isLittleOTVS ?_
  have hcomp := (entryMatrixCLM i j).isBigOTVS_comp.trans_isLittleOTVS hf.isLittleOTVS
  refine hcomp.congr_left fun p ↦ ?_
  simp [mul_comm]

private lemma hasDerivAt_matrix_mul_complex {a b c : Type*} [Fintype b]
    {f : ℂ → Matrix a b ℂ} {g : ℂ → Matrix b c ℂ}
    {f' : Matrix a b ℂ} {g' : Matrix b c ℂ} {s : ℂ}
    (hf : HasDerivAt f f' s) (hg : HasDerivAt g g' s) :
    HasDerivAt (fun z ↦ f z * g z) (f' * g s + f s * g') s := by
  refine hasDerivAt_matrix_of_entries fun i j ↦ ?_
  simp only [Matrix.mul_apply, Matrix.add_apply]
  have hsum : HasDerivAt (fun z ↦ ∑ k : b, f z i k * g z k j)
      (∑ k : b, (f' i k * g s k j + f s i k * g' k j)) s :=
    HasDerivAt.fun_sum fun k _ ↦
      (hasDerivAt_matrix_entry hf i k).mul (hasDerivAt_matrix_entry hg k j)
  refine hsum.congr_deriv ?_
  rw [Finset.sum_add_distrib]

private lemma hasDerivAt_const_mul_matrix_complex {a b c : Type*} [Fintype b]
    (C : Matrix a b ℂ) {g : ℂ → Matrix b c ℂ} {g' : Matrix b c ℂ} {s : ℂ}
    (hg : HasDerivAt g g' s) :
    HasDerivAt (fun z ↦ C * g z) (C * g') s := by
  refine hasDerivAt_matrix_of_entries fun i j ↦ ?_
  simp only [Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun k _ ↦ (hasDerivAt_matrix_entry hg k j).const_mul (C i k)

private lemma hasDerivAt_matrix_mul_const_complex {a b c : Type*} [Fintype b]
    {f : ℂ → Matrix a b ℂ} {f' : Matrix a b ℂ} {s : ℂ}
    (hf : HasDerivAt f f' s) (B : Matrix b c ℂ) :
    HasDerivAt (fun z ↦ f z * B) (f' * B) s := by
  refine hasDerivAt_matrix_of_entries fun i j ↦ ?_
  simp only [Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun k _ ↦ (hasDerivAt_matrix_entry hf i k).mul_const (B k j)

private lemma hasDerivAt_const_sub_smul_matrix_complex {a b : Type*}
    (C E : Matrix a b ℂ) {φ : ℂ → ℂ} {φ' s : ℂ}
    (hφ : HasDerivAt φ φ' s) :
    HasDerivAt (fun z ↦ C - φ z • E) (-(φ' • E)) s := by
  refine hasDerivAt_matrix_of_entries fun i j ↦ ?_
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
  have h : HasDerivAt (fun z ↦ C i j - φ z * E i j) (0 - φ' * E i j) s :=
    (hasDerivAt_const s (C i j)).sub (hφ.mul_const (E i j))
  rwa [zero_sub] at h

/-- Complex derivative of the resolvent `z ↦ (z I_n - M)⁻¹` at any `s` where `s I_n - M` is a
unit. -/
theorem hasDerivAt_resolvent {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) {s : ℂ} (hs : IsUnit (s • (1 : Matrix n n ℂ) - M)) :
    HasDerivAt (fun z : ℂ ↦ (z • (1 : Matrix n n ℂ) - M)⁻¹)
      (-((s • (1 : Matrix n n ℂ) - M)⁻¹ ^ 2)) s := by
  let R : ℂ → Matrix n n ℂ := fun z ↦ z • (1 : Matrix n n ℂ) - M
  have hR_cont : Continuous R :=
    (continuous_id.smul continuous_const).sub continuous_const
  have hdet_ne : (R s).det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).1 hs)
  have hdet_cont : Continuous fun z : ℂ ↦ (R z).det := hR_cont.matrix_det
  have hinv_cont : ContinuousAt (fun z : ℂ ↦ (R z)⁻¹) s :=
    hR_cont.continuousAt.matrix_inv hdet_ne
  have hev_ne : ∀ᶠ z in 𝓝 s, (R z).det ≠ 0 :=
    hdet_cont.continuousAt.eventually_ne hdet_ne
  have hlim : Tendsto (fun z : ℂ ↦ -((R z)⁻¹ * (R s)⁻¹)) (𝓝[≠] s) (𝓝 (-((R s)⁻¹ ^ 2))) := by
    have h1 : Tendsto (fun z : ℂ ↦ -((R z)⁻¹ * (R s)⁻¹)) (𝓝 s) (𝓝 (-((R s)⁻¹ * (R s)⁻¹))) :=
      (hinv_cont.mul tendsto_const_nhds).neg.tendsto
    rw [← sq] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  refine hasDerivAt_matrix_of_entries fun i j ↦ ?_
  rw [hasDerivAt_iff_tendsto_slope]
  have hlim_ij : Tendsto (fun z : ℂ ↦ (-((R z)⁻¹ * (R s)⁻¹)) i j)
      (𝓝[≠] s) (𝓝 ((-((R s)⁻¹ ^ 2)) i j)) :=
    ((continuous_apply_apply i j).continuousAt.tendsto).comp hlim
  refine hlim_ij.congr' ?_
  filter_upwards [nhdsWithin_le_nhds hev_ne, self_mem_nhdsWithin] with z hz_det hzs
  have hzs' : z ≠ s := hzs
  have hz_det_unit : IsUnit (R z).det := isUnit_iff_ne_zero.mpr hz_det
  have hs_det_unit : IsUnit (R s).det := (Matrix.isUnit_iff_isUnit_det _).1 hs
  have hsub : R s - R z = -(z - s) • (1 : Matrix n n ℂ) := by
    ext a b
    simp only [R, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hab : a = b <;> simp [hab]
  have hres : (R z)⁻¹ - (R s)⁻¹ = -(z - s) • ((R z)⁻¹ * (R s)⁻¹) := by
    calc (R z)⁻¹ - (R s)⁻¹
        = (R z)⁻¹ * 1 - 1 * (R s)⁻¹ := by rw [Matrix.mul_one, Matrix.one_mul]
      _ = (R z)⁻¹ * (R s * (R s)⁻¹) - ((R z)⁻¹ * R z) * (R s)⁻¹ := by
          rw [Matrix.mul_nonsing_inv (R s) hs_det_unit, Matrix.nonsing_inv_mul (R z) hz_det_unit]
      _ = (R z)⁻¹ * (R s - R z) * (R s)⁻¹ := by noncomm_ring
      _ = (R z)⁻¹ * (-(z - s) • (1 : Matrix n n ℂ)) * (R s)⁻¹ := by rw [hsub]
      _ = -(z - s) • ((R z)⁻¹ * (R s)⁻¹) := by
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  have hslope : slope (fun w : ℂ ↦ (R w)⁻¹) s z = -((R z)⁻¹ * (R s)⁻¹) := by
    rw [slope_def_module, hres, smul_smul]
    have hinv_cancel : (z - s)⁻¹ * -(z - s) = (-1 : ℂ) := by
      have hne : z - s ≠ 0 := sub_ne_zero.mpr hzs'
      field_simp [hne]
    rw [hinv_cancel, neg_one_smul]
  have hslope_ij : slope (fun w : ℂ ↦ (R w)⁻¹ i j) s z = slope (fun w : ℂ ↦ (R w)⁻¹) s z i j := by
    simp [slope_def_module]
  rw [hslope_ij, hslope]

/-- Complex derivative of `timeLimitedTransferFun sys τ` at any `s` where
`s I_n - A` is invertible. -/
theorem hasDerivAt_timeLimitedTransferFun {n m p : Type*} [Fintype n] [DecidableEq n]
    (sys : LtiRealization n m p) (τ : ℝ) {s : ℂ}
    (hs : IsUnit (s • (1 : Matrix n n ℂ) - ofRealMat sys.A)) :
    HasDerivAt (timeLimitedTransferFun sys τ) (timeLimitedTransferFunDeriv sys τ s) s := by
  let E : Matrix n n ℂ := NormedSpace.exp ((τ : ℂ) • ofRealMat sys.A)
  let f₁ : ℂ → Matrix n n ℂ := fun z ↦ (z • (1 : Matrix n n ℂ) - ofRealMat sys.A)⁻¹
  let f₂ : ℂ → Matrix n n ℂ := fun z ↦ (1 : Matrix n n ℂ) - Complex.exp (-z * (τ : ℂ)) • E
  have hf₁ : HasDerivAt f₁ (-((s • (1 : Matrix n n ℂ) - ofRealMat sys.A)⁻¹ ^ 2)) s :=
    hasDerivAt_resolvent (ofRealMat sys.A) hs
  have hexp_arg : HasDerivAt (fun z : ℂ ↦ -z * (τ : ℂ)) (-(τ : ℂ)) s := by
    have h := (hasDerivAt_id s).neg.mul_const (τ : ℂ)
    refine h.congr_deriv ?_
    simp
  have hexp : HasDerivAt (fun z : ℂ ↦ Complex.exp (-z * (τ : ℂ)))
      (Complex.exp (-s * (τ : ℂ)) * (-(τ : ℂ))) s :=
    hexp_arg.cexp
  have hf₂ : HasDerivAt f₂ (((τ : ℂ) * Complex.exp (-s * (τ : ℂ))) • E) s := by
    have h := hasDerivAt_const_sub_smul_matrix_complex (1 : Matrix n n ℂ) E hexp
    have heq : -((Complex.exp (-s * (τ : ℂ)) * -(τ : ℂ)) • E) =
        ((τ : ℂ) * Complex.exp (-s * (τ : ℂ))) • E := by
      rw [← neg_smul]
      congr 1
      ring
    rwa [heq] at h
  have hprod : HasDerivAt (fun z : ℂ ↦ f₁ z * f₂ z)
      (-((s • (1 : Matrix n n ℂ) - ofRealMat sys.A)⁻¹ ^ 2) * f₂ s +
        f₁ s * (((τ : ℂ) * Complex.exp (-s * (τ : ℂ))) • E)) s :=
    hasDerivAt_matrix_mul_complex hf₁ hf₂
  have hfull := hasDerivAt_matrix_mul_const_complex
    (hasDerivAt_const_mul_matrix_complex (ofRealMat sys.C) hprod) (ofRealMat sys.B)
  have hfun : (fun z : ℂ ↦ ofRealMat sys.C * (f₁ z * f₂ z) * ofRealMat sys.B) =
      timeLimitedTransferFun sys τ := by
    funext z
    simp only [timeLimitedTransferFun_def, f₁, f₂, E, Matrix.mul_assoc]
  have hderiv_eq :
      ofRealMat sys.C *
          (-((s • (1 : Matrix n n ℂ) - ofRealMat sys.A)⁻¹ ^ 2) * f₂ s +
            f₁ s * (((τ : ℂ) * Complex.exp (-s * (τ : ℂ))) • E)) *
          ofRealMat sys.B =
        timeLimitedTransferFunDeriv sys τ s := by
    rw [timeLimitedTransferFunDeriv_def, Matrix.mul_add, Matrix.add_mul]
    simp only [f₁, f₂, E, Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.mul_smul, Matrix.smul_mul]
  rw [hfun, hderiv_eq] at hfull
  exact hfull

/-- Complex derivative `deriv (timeLimitedTransferFun sys τ) s` at any `s` where `s I_n - A` is
invertible. -/
theorem deriv_timeLimitedTransferFun {n m p : Type*} [Fintype n] [DecidableEq n]
    (sys : LtiRealization n m p) (τ : ℝ) {s : ℂ}
    (hs : IsUnit (s • (1 : Matrix n n ℂ) - ofRealMat sys.A)) :
    deriv (timeLimitedTransferFun sys τ) s = timeLimitedTransferFunDeriv sys τ s := by
  have h := (hasDerivAt_timeLimitedTransferFun sys τ hs).hasFDerivAt.fderiv
  rw [deriv, h]
  simp

end TransferDerivative

/-! ### 3. Hurwitz Resolvent Invertibility -/

section HurwitzResolvents

private lemma ofRealMat_eq_map_algebraMap {a b : Type*} (M : Matrix a b ℝ) :
    ofRealMat M = M.map (algebraMap ℝ ℂ) := by
  ext i j
  rfl

/-- For any Hurwitz-stable real matrix `M` and any `s : ℂ` with `0 ≤ s.re`, the resolvent
matrix `s I_n - M` is invertible. -/
theorem isUnit_sub_ofRealMat_of_isHurwitzStable {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsHurwitzStable) {s : ℂ} (hs : 0 ≤ s.re) :
    IsUnit (s • (1 : Matrix n n ℂ) - ofRealMat M) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hMv : (M.map (algebraMap ℝ ℂ)) *ᵥ v = s • v := by
    rw [← ofRealMat_eq_map_algebraMap]
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv_eq
    exact hv_eq.symm
  have hs_neg : s.re < 0 := (Matrix.isHurwitzStable_iff_forall_eigenvector M).mp hM s v hv_ne hMv
  linarith

/-- If `M` and `Ar` are Hurwitz-stable real matrices and `(μ, u)` is a complex eigenpair of `Ar`,
then `(-star μ) I_n - M` is invertible. -/
theorem isUnit_neg_star_eig_sub_ofRealMat {n r : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    {M : Matrix n n ℝ} (hM : M.IsHurwitzStable)
    {Ar : Matrix r r ℝ} (hAr : Ar.IsHurwitzStable)
    {u : r → ℂ} (hu_ne : u ≠ 0) {μ : ℂ}
    (hu : (ofRealMat Ar) *ᵥ u = μ • u) :
    IsUnit ((-star μ) • (1 : Matrix n n ℂ) - ofRealMat M) := by
  have hu' : (Ar.map (algebraMap ℝ ℂ)) *ᵥ u = μ • u := by
    rwa [← ofRealMat_eq_map_algebraMap]
  have hμ : μ.re < 0 := (Matrix.isHurwitzStable_iff_forall_eigenvector Ar).mp hAr μ u hu_ne hu'
  have hre : 0 ≤ (-star μ).re := by
    simp only [Complex.neg_re, Complex.star_def, Complex.conj_re]
    linarith
  exact isUnit_sub_ofRealMat_of_isHurwitzStable hM hre

end HurwitzResolvents

/-! ### 4. Eigenvector-Projected Gramians and Fréchet Derivatives -/

section EigenvectorGramians

open scoped Matrix.Norms.Operator

/-- Complexification maps `0` to `0`. -/
theorem ofRealMat_zero_complex {a b : Type*} :
    ofRealMat (0 : Matrix a b ℝ) = (0 : Matrix a b ℂ) := by
  ext i j
  simp

/-- Complexification preserves matrix addition. -/
theorem ofRealMat_add_complex {a b : Type*} (M N : Matrix a b ℝ) :
    ofRealMat (M + N) = ofRealMat M + ofRealMat N := by
  ext i j
  simp

/-- Complexification preserves matrix subtraction. -/
theorem ofRealMat_sub_complex {a b : Type*} (M N : Matrix a b ℝ) :
    ofRealMat (M - N) = ofRealMat M - ofRealMat N := by
  ext i j
  simp

/-- Complexification preserves matrix negation. -/
theorem ofRealMat_neg_complex {a b : Type*} (M : Matrix a b ℝ) :
    ofRealMat (-M) = -ofRealMat M := by
  ext i j
  simp

/-- Complexification intertwines real and complex scalar multiplication. -/
theorem ofRealMat_smul_complex {a b : Type*} (t : ℝ) (M : Matrix a b ℝ) :
    ofRealMat (t • M) = (t : ℂ) • ofRealMat M := by
  ext i j
  simp

/-- Complexification commutes with `NormedSpace.exp (t • X)`. -/
theorem ofRealMat_exp_smul {r : Type*} [Fintype r] [DecidableEq r]
    (X : Matrix r r ℝ) (t : ℝ) :
    ofRealMat (NormedSpace.exp (t • X)) = NormedSpace.exp ((t : ℂ) • ofRealMat X) := by
  let L : Matrix r r ℝ →L[ℝ] Matrix r r ℂ :=
    { toFun := ofRealMat
      map_add' := fun M N ↦ by ext i j; simp
      map_smul' := fun c M ↦ by ext i j; simp
      cont := continuous_matrix fun i j ↦
        Complex.continuous_ofReal.comp (continuous_apply_apply i j) }
  have hpow : ∀ (M : Matrix r r ℝ) (k : ℕ), ofRealMat (M ^ k) = (ofRealMat M) ^ k := fun M k ↦ by
    induction k with
    | zero => exact ofRealMat_one_complex
    | succ k ih => rw [pow_succ, pow_succ, ofRealMat_mul_complex, ih]
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ) (𝔸 := Matrix r r ℝ),
    NormedSpace.exp_eq_tsum (𝕂 := ℝ) (𝔸 := Matrix r r ℂ)]
  have hLsum := L.map_tsum (NormedSpace.expSeries_summable' (𝕂 := ℝ) (t • X))
  change L (∑' k : ℕ, ((Nat.factorial k : ℝ)⁻¹) • ((t • X) ^ k)) = _
  rw [hLsum]
  refine tsum_congr fun k ↦ ?_
  change ofRealMat (((Nat.factorial k : ℝ)⁻¹) • ((t • X) ^ k)) = _
  rw [ofRealMat_smul_complex, hpow, ofRealMat_smul_complex]
  ext i j
  simp

/-- Conjugate transpose commutes with complex matrix exponential. -/
theorem conjTranspose_exp {k : Type*} [Fintype k] [DecidableEq k] (X : Matrix k k ℂ) :
    (NormedSpace.exp X)ᴴ = NormedSpace.exp Xᴴ := by
  let L : Matrix k k ℂ →L[ℝ] Matrix k k ℂ :=
    { toFun := Matrix.conjTranspose
      map_add' := fun M N ↦ Matrix.conjTranspose_add M N
      map_smul' := fun c M ↦ by ext i j; simp
      cont := continuous_matrix fun i j ↦ continuous_star.comp (continuous_apply_apply j i) }
  have hpow : ∀ m : ℕ, (X ^ m)ᴴ = Xᴴ ^ m := fun m ↦ by
    induction m with
    | zero => exact Matrix.conjTranspose_one
    | succ m ih => rw [pow_succ, pow_succ, Matrix.conjTranspose_mul, ih, ← pow_succ, ← pow_succ']
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ) (𝔸 := Matrix k k ℂ)]
  dsimp only
  have hLsum := L.map_tsum (NormedSpace.expSeries_summable' (𝕂 := ℂ) X)
  change L (∑' m : ℕ, ((Nat.factorial m : ℂ)⁻¹) • (X ^ m)) = _
  rw [hLsum]
  refine tsum_congr fun m ↦ ?_
  change (((Nat.factorial m : ℂ)⁻¹) • (X ^ m))ᴴ = _
  rw [Matrix.conjTranspose_smul, hpow]
  simp

private lemma transpose_exp {k : Type*} [Fintype k] [DecidableEq k] (X : Matrix k k ℂ) :
    (NormedSpace.exp X)ᵀ = NormedSpace.exp Xᵀ := by
  let L : Matrix k k ℂ →L[ℂ] Matrix k k ℂ :=
    { toFun := Matrix.transpose
      map_add' := fun M N ↦ Matrix.transpose_add M N
      map_smul' := fun c M ↦ Matrix.transpose_smul c M
      cont := continuous_matrix fun i j ↦ continuous_apply_apply j i }
  have hpow : ∀ m : ℕ, (X ^ m)ᵀ = Xᵀ ^ m := fun m ↦ by
    induction m with
    | zero => exact Matrix.transpose_one
    | succ m ih => rw [pow_succ, pow_succ, Matrix.transpose_mul, ih, ← pow_succ, ← pow_succ']
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ) (𝔸 := Matrix k k ℂ)]
  dsimp only
  have hLsum := L.map_tsum (NormedSpace.expSeries_summable' (𝕂 := ℂ) X)
  change L (∑' m : ℕ, ((Nat.factorial m : ℂ)⁻¹) • (X ^ m)) = _
  rw [hLsum]
  refine tsum_congr fun m ↦ ?_
  change (((Nat.factorial m : ℂ)⁻¹) • (X ^ m))ᵀ = _
  rw [Matrix.transpose_smul, hpow]

/-- Conjugate transpose of `exp ((t : ℂ) • ofRealMat M)` equals `exp ((t : ℂ) • (ofRealMat M)ᵀ)`. -/
theorem conjTranspose_exp_ofRealMat {k : Type*} [Fintype k] [DecidableEq k]
    (t : ℝ) (M : Matrix k k ℝ) :
    (NormedSpace.exp ((t : ℂ) • ofRealMat M))ᴴ =
      NormedSpace.exp ((t : ℂ) • (ofRealMat M)ᵀ) := by
  rw [conjTranspose_exp]
  congr 1
  ext i j
  simp

/-- Conjugate transpose of an invertible complex matrix is invertible with `(A⁻¹)ᴴ = (Aᴴ)⁻¹`. -/
theorem conjTranspose_inv_of_isUnit {k : Type*} [Fintype k] [DecidableEq k]
    {A : Matrix k k ℂ} (hA : IsUnit A) :
    IsUnit Aᴴ ∧ (A⁻¹)ᴴ = (Aᴴ)⁻¹ := by
  have hA_det : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).1 hA
  have h1 : (A⁻¹)ᴴ * Aᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, Matrix.mul_nonsing_inv A hA_det, Matrix.conjTranspose_one]
  have h2 : Aᴴ * (A⁻¹)ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, Matrix.nonsing_inv_mul A hA_det, Matrix.conjTranspose_one]
  exact ⟨⟨⟨Aᴴ, (A⁻¹)ᴴ, h2, h1⟩, rfl⟩, (Matrix.inv_eq_left_inv h1).symm⟩

/-- `exp (z • A)` commutes with `s • 1 - A`. -/
theorem commute_exp_smul_sub {k : Type*} [Fintype k] [DecidableEq k]
    (A : Matrix k k ℂ) (s z : ℂ) :
    Commute (NormedSpace.exp (z • A)) (s • (1 : Matrix k k ℂ) - A) := by
  let Y : Matrix k k ℂ := s • (1 : Matrix k k ℂ) - A
  have hcomm : Commute (z • A) Y := by
    rw [Commute, SemiconjBy]
    simp only [Y, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul]
    rw [smul_sub, smul_comm s z A]
  let L₁ : Matrix k k ℂ →L[ℂ] Matrix k k ℂ :=
    { toFun := fun M ↦ M * Y
      map_add' := fun M₁ M₂ ↦ Matrix.add_mul M₁ M₂ Y
      map_smul' := fun c M ↦ Matrix.smul_mul c M Y
      cont := continuous_id.matrix_mul continuous_const }
  let L₂ : Matrix k k ℂ →L[ℂ] Matrix k k ℂ :=
    { toFun := fun M ↦ Y * M
      map_add' := fun M₁ M₂ ↦ Matrix.mul_add Y M₁ M₂
      map_smul' := fun c M ↦ Matrix.mul_smul Y c M
      cont := continuous_const.matrix_mul continuous_id }
  rw [Commute, SemiconjBy, NormedSpace.exp_eq_tsum (𝕂 := ℂ) (𝔸 := Matrix k k ℂ)]
  dsimp only
  have h1 := L₁.map_tsum (NormedSpace.expSeries_summable' (𝕂 := ℂ) (z • A))
  have h2 := L₂.map_tsum (NormedSpace.expSeries_summable' (𝕂 := ℂ) (z • A))
  change L₁ (∑' m : ℕ, ((Nat.factorial m : ℂ)⁻¹) • ((z • A) ^ m)) =
    L₂ (∑' m : ℕ, ((Nat.factorial m : ℂ)⁻¹) • ((z • A) ^ m))
  rw [h1, h2]
  refine tsum_congr fun m ↦ ?_
  change (((Nat.factorial m : ℂ)⁻¹) • ((z • A) ^ m)) * Y =
    Y * (((Nat.factorial m : ℂ)⁻¹) • ((z • A) ^ m))
  rw [Matrix.smul_mul, Matrix.mul_smul, (hcomm.pow_left m).eq]

/-- If `X` commutes with a unit `Y`, then `X` commutes with `Y⁻¹`. -/
theorem commute_inv_of_commute {k : Type*} [Fintype k] [DecidableEq k]
    {X Y : Matrix k k ℂ} (hXY : Commute X Y) (hY : IsUnit Y) :
    Commute X Y⁻¹ := by
  have hY_det : IsUnit Y.det := (Matrix.isUnit_iff_isUnit_det Y).1 hY
  rw [Commute, SemiconjBy]
  calc X * Y⁻¹
      = (Y⁻¹ * Y) * X * Y⁻¹ := by rw [Matrix.nonsing_inv_mul Y hY_det, Matrix.one_mul]
    _ = Y⁻¹ * (Y * X) * Y⁻¹ := by rw [Matrix.mul_assoc Y⁻¹ Y X]
    _ = Y⁻¹ * (X * Y) * Y⁻¹ := by rw [hXY.eq]
    _ = (Y⁻¹ * X) * (Y * Y⁻¹) := by simp only [Matrix.mul_assoc]
    _ = Y⁻¹ * X := by rw [Matrix.mul_nonsing_inv Y hY_det, Matrix.mul_one]

private lemma exp_smul_mulVec {k : Type*} [Fintype k] [DecidableEq k]
    (A : Matrix k k ℂ) {v : k → ℂ} {μ : ℂ} (hv : A *ᵥ v = μ • v) (z : ℂ) :
    NormedSpace.exp (z • A) *ᵥ v = Complex.exp (z * μ) • v := by
  let L : Matrix k k ℂ →L[ℂ] (k → ℂ) :=
    { toFun := fun M ↦ M *ᵥ v
      map_add' := fun M₁ M₂ ↦ Matrix.add_mulVec M₁ M₂ v
      map_smul' := fun c M ↦ Matrix.smul_mulVec c M v
      cont := continuous_id.matrix_mulVec continuous_const }
  have hpow : ∀ m : ℕ, (z • A) ^ m *ᵥ v = (z * μ) ^ m • v := fun m ↦ by
    induction m with
    | zero => simp [Matrix.one_mulVec]
    | succ m ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, hv, smul_smul,
        Matrix.mulVec_smul, ih, smul_smul, pow_succ']
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ) (𝔸 := Matrix k k ℂ)]
  dsimp only
  have hL := L.map_tsum (NormedSpace.expSeries_summable' (𝕂 := ℂ) (z • A))
  change L (∑' m : ℕ, ((Nat.factorial m : ℂ)⁻¹) • ((z • A) ^ m)) = _
  rw [hL]
  have hterm : (fun m : ℕ ↦ L (((Nat.factorial m : ℂ)⁻¹) • ((z • A) ^ m))) =
      fun m : ℕ ↦ (((Nat.factorial m : ℂ)⁻¹) • ((z * μ) ^ m)) • v := by
    funext m
    change (((Nat.factorial m : ℂ)⁻¹) • ((z • A) ^ m)) *ᵥ v = _
    rw [Matrix.smul_mulVec, hpow m, smul_assoc]
  rw [hterm]
  let S : ℂ →L[ℂ] (k → ℂ) :=
    { toFun := fun c ↦ c • v
      map_add' := fun c₁ c₂ ↦ add_smul c₁ c₂ v
      map_smul' := fun r c ↦ smul_assoc r c v
      cont := continuous_id.smul continuous_const }
  have hS := S.map_tsum (NormedSpace.expSeries_summable' (𝕂 := ℂ) (z * μ))
  have hexp : Complex.exp (z * μ) = ∑' m : ℕ, ((Nat.factorial m : ℂ)⁻¹) • ((z * μ) ^ m) := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum (𝕂 := ℂ) (𝔸 := ℂ)]
  rw [hexp]
  simpa [S] using hS.symm

private lemma vecMul_exp_smul {k : Type*} [Fintype k] [DecidableEq k]
    (A : Matrix k k ℂ) {u : k → ℂ} {μ : ℂ} (hu : Matrix.vecMul u A = μ • u) (z : ℂ) :
    Matrix.vecMul u (NormedSpace.exp (z • A)) = Complex.exp (z * μ) • u := by
  have huT : Aᵀ *ᵥ u = μ • u := by
    rw [Matrix.mulVec_transpose]
    exact hu
  have hexpT : NormedSpace.exp (z • Aᵀ) *ᵥ u = Complex.exp (z * μ) • u :=
    exp_smul_mulVec Aᵀ huT z
  have hT : (NormedSpace.exp (z • A))ᵀ = NormedSpace.exp (z • Aᵀ) := by
    rw [transpose_exp (z • A), Matrix.transpose_smul]
  rw [← Matrix.mulVec_transpose, hT]
  exact hexpT

private lemma sub_inv_mulVec {k : Type*} [Fintype k] [DecidableEq k]
    (A : Matrix k k ℂ) {v : k → ℂ} {s μ : ℂ}
    (hs : IsUnit (s • (1 : Matrix k k ℂ) - A)) (hv : A *ᵥ v = μ • v) :
    (s • (1 : Matrix k k ℂ) - A)⁻¹ *ᵥ v = (s - μ)⁻¹ • v := by
  have hs_det : IsUnit (s • (1 : Matrix k k ℂ) - A).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 hs
  by_cases hsm : s = μ
  · subst hsm
    have hzero : (s • (1 : Matrix k k ℂ) - A) *ᵥ v = 0 := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hv, sub_self]
    have hv0 : v = 0 := by
      calc v = (1 : Matrix k k ℂ) *ᵥ v := (Matrix.one_mulVec v).symm
        _ = ((s • (1 : Matrix k k ℂ) - A)⁻¹ * (s • (1 : Matrix k k ℂ) - A)) *ᵥ v := by
            rw [Matrix.nonsing_inv_mul _ hs_det]
        _ = (s • (1 : Matrix k k ℂ) - A)⁻¹ *ᵥ ((s • (1 : Matrix k k ℂ) - A) *ᵥ v) :=
            (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hzero, Matrix.mulVec_zero]
    simp [hv0]
  · have hne : s - μ ≠ 0 := sub_ne_zero.mpr hsm
    have heig : (s • (1 : Matrix k k ℂ) - A) *ᵥ v = (s - μ) • v := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hv, sub_smul]
    calc (s • (1 : Matrix k k ℂ) - A)⁻¹ *ᵥ v
        = (s • (1 : Matrix k k ℂ) - A)⁻¹ *ᵥ (((s - μ)⁻¹ * (s - μ)) • v) := by
          rw [inv_mul_cancel₀ hne, one_smul]
      _ = (s - μ)⁻¹ • ((s • (1 : Matrix k k ℂ) - A)⁻¹ *ᵥ ((s - μ) • v)) := by
          rw [← smul_smul, Matrix.mulVec_smul]
      _ = (s - μ)⁻¹ • ((s • (1 : Matrix k k ℂ) - A)⁻¹ *ᵥ
            ((s • (1 : Matrix k k ℂ) - A) *ᵥ v)) := by rw [heig]
      _ = (s - μ)⁻¹ • (((s • (1 : Matrix k k ℂ) - A)⁻¹ *
            (s • (1 : Matrix k k ℂ) - A)) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
      _ = (s - μ)⁻¹ • v := by rw [Matrix.nonsing_inv_mul _ hs_det, Matrix.one_mulVec]

private lemma transpose_mulVec_of_vecMul_star {k : Type*} [Fintype k]
    {M : Matrix k k ℝ} {w : k → ℂ} {μ : ℂ}
    (hw : Matrix.vecMul (star w) (ofRealMat M) = μ • star w) :
    (ofRealMat M)ᵀ *ᵥ w = star μ • w := by
  have h := congrArg star hw
  rw [star_vecMul_complex, conjTranspose_ofRealMat, star_star, star_smul, star_star] at h
  exact h

private lemma transpose_mulVec_star_vecMul {a b : Type*} [Fintype a]
    (B : Matrix a b ℝ) (w : a → ℂ) :
    (ofRealMat B)ᵀ *ᵥ w = star (Matrix.vecMul (star w) (ofRealMat B)) := by
  rw [star_vecMul_complex, conjTranspose_ofRealMat, star_star]

private lemma isHurwitzStable_transpose {k : Type*} [Fintype k] [DecidableEq k]
    {M : Matrix k k ℝ} (hM : M.IsHurwitzStable) : Mᵀ.IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_def] at hM ⊢
  simpa [Matrix.charpoly_transpose] using hM

/-- If `M` and `Ar` are Hurwitz-stable real matrices and `(μ, w)` is a left complex eigenpair of
`Ar`, then `(-star μ) I_n - M` is invertible. -/
theorem isUnit_neg_star_eig_sub_ofRealMat_left {n r : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    {M : Matrix n n ℝ} (hM : M.IsHurwitzStable)
    {Ar : Matrix r r ℝ} (hAr : Ar.IsHurwitzStable)
    {w : r → ℂ} (hw_ne : w ≠ 0) {μ : ℂ}
    (hw : Matrix.vecMul (star w) (ofRealMat Ar) = μ • star w) :
    IsUnit ((-star μ) • (1 : Matrix n n ℂ) - ofRealMat M) := by
  have hMT : Mᵀ.IsHurwitzStable := isHurwitzStable_transpose hM
  have hArT : Arᵀ.IsHurwitzStable := isHurwitzStable_transpose hAr
  have hwT : (ofRealMat Arᵀ) *ᵥ w = star μ • w := by
    rw [ofRealMat_transpose_complex]
    exact transpose_mulVec_of_vecMul_star hw
  have hunitT := isUnit_neg_star_eig_sub_ofRealMat hMT hArT hw_ne hwT
  have hconj : ((-star μ) • (1 : Matrix n n ℂ) - ofRealMat M)ᴴ =
      (-star (star μ)) • (1 : Matrix n n ℂ) - ofRealMat Mᵀ := by
    ext i j
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      conjTranspose_ofRealMat, ← ofRealMat_transpose_complex, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    by_cases hij : i = j <;> simp [hij]
  rw [← hconj] at hunitT
  simpa using (conjTranspose_inv_of_isUnit hunitT).1

private lemma isUnit_sub_ofRealMat_transpose {k : Type*} [Fintype k] [DecidableEq k]
    {M : Matrix k k ℝ} {s : ℂ} (hs : IsUnit (s • (1 : Matrix k k ℂ) - ofRealMat M)) :
    IsUnit ((star s) • (1 : Matrix k k ℂ) - (ofRealMat M)ᵀ) ∧
      ((star s) • (1 : Matrix k k ℂ) - (ofRealMat M)ᵀ)⁻¹ =
        ((s • (1 : Matrix k k ℂ) - ofRealMat M)⁻¹)ᴴ := by
  have hconj : (s • (1 : Matrix k k ℂ) - ofRealMat M)ᴴ =
      (star s) • (1 : Matrix k k ℂ) - (ofRealMat M)ᵀ := by
    ext i j
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      conjTranspose_ofRealMat, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  obtain ⟨hu, hinv⟩ := conjTranspose_inv_of_isUnit hs
  rw [hconj] at hu hinv
  exact ⟨hu, hinv.symm⟩

private lemma solve_sylvester_mulVec {k : Type*} [Fintype k] [DecidableEq k]
    {A : Matrix k k ℝ} {s : ℂ} (hs : IsUnit (s • (1 : Matrix k k ℂ) - ofRealMat A))
    {x rhs : k → ℂ}
    (heq : ofRealMat A *ᵥ x - s • x + rhs = 0) :
    x = (s • (1 : Matrix k k ℂ) - ofRealMat A)⁻¹ *ᵥ rhs := by
  have hs_det : IsUnit (s • (1 : Matrix k k ℂ) - ofRealMat A).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 hs
  have hlin : (s • (1 : Matrix k k ℂ) - ofRealMat A) *ᵥ x = rhs := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    calc s • x - ofRealMat A *ᵥ x
        = (ofRealMat A *ᵥ x - s • x + rhs) + (s • x - ofRealMat A *ᵥ x) := by
          rw [heq, zero_add]
      _ = rhs := by abel
  calc x = (1 : Matrix k k ℂ) *ᵥ x := (Matrix.one_mulVec x).symm
    _ = ((s • (1 : Matrix k k ℂ) - ofRealMat A)⁻¹ *
          (s • (1 : Matrix k k ℂ) - ofRealMat A)) *ᵥ x := by
        rw [Matrix.nonsing_inv_mul _ hs_det]
    _ = (s • (1 : Matrix k k ℂ) - ofRealMat A)⁻¹ *ᵥ
          ((s • (1 : Matrix k k ℂ) - ofRealMat A) *ᵥ x) :=
        (Matrix.mulVec_mulVec _ _ _).symm
    _ = (s • (1 : Matrix k k ℂ) - ofRealMat A)⁻¹ *ᵥ rhs := by rw [hlin]

/-- Eigenvector-projected finite-horizon cross-controllability Gramian vector
`x_{i,τ} = X_τ w_i`. -/
theorem crossControllabilityGramianTau_mulVec_eigenvector {n r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype m]
    (full : LtiRealization n m p) (red : LtiRealization r m p) (τ : ℝ)
    {w : r → ℂ} {μ : ℂ}
    (hw : Matrix.vecMul (star w) (ofRealMat red.A) = μ • star w)
    (hFull : IsUnit ((-star μ) • (1 : Matrix n n ℂ) - ofRealMat full.A)) :
    ofRealMat (crossControllabilityGramianTau full red τ) *ᵥ w =
      ((-star μ) • (1 : Matrix n n ℂ) - ofRealMat full.A)⁻¹ *ᵥ
        (((1 : Matrix n n ℂ) -
          Complex.exp (star μ * (τ : ℂ)) • NormedSpace.exp ((τ : ℂ) • ofRealMat full.A)) *ᵥ
          (ofRealMat full.B *ᵥ star (Matrix.vecMul (star w) (ofRealMat red.B)))) := by
  have hsylv := congrArg ofRealMat (cross_controllability_sylvester full red τ)
  simp only [ofRealMat_zero_complex, ofRealMat_sub_complex, ofRealMat_add_complex,
    ofRealMat_mul_complex, ofRealMat_transpose_complex, ofRealMat_exp_smul] at hsylv
  have hvec := congrArg (fun M : Matrix n r ℂ ↦ M *ᵥ w) hsylv
  rw [Matrix.zero_mulVec] at hvec
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec] at hvec
  have hArTw : (ofRealMat red.A)ᵀ *ᵥ w = star μ • w := transpose_mulVec_of_vecMul_star hw
  have hexpArTw : NormedSpace.exp ((τ : ℂ) • (ofRealMat red.A)ᵀ) *ᵥ w =
      Complex.exp ((τ : ℂ) * star μ) • w :=
    exp_smul_mulVec (ofRealMat red.A)ᵀ hArTw (τ : ℂ)
  have hBrTw : (ofRealMat red.B)ᵀ *ᵥ w = star (Matrix.vecMul (star w) (ofRealMat red.B)) :=
    transpose_mulVec_star_vecMul red.B w
  rw [hArTw, Matrix.mulVec_smul, hexpArTw, Matrix.mulVec_smul, hBrTw, Matrix.mulVec_smul,
    Matrix.mulVec_smul] at hvec
  refine solve_sylvester_mulVec hFull ?_
  have hneg : -star μ • (ofRealMat (crossControllabilityGramianTau full red τ) *ᵥ w) =
      -(star μ • (ofRealMat (crossControllabilityGramianTau full red τ) *ᵥ w)) :=
    neg_smul (star μ) _
  rw [hneg, sub_neg_eq_add, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    mul_comm (star μ) (τ : ℂ)]
  rw [← hvec]
  abel

/-- Eigenvector-projected infinite-horizon Sylvester cross-Gramian vector `x_i = X w_i`. -/
theorem sylvester_mulVec_eigenvector {n r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [Fintype m]
    (full : LtiRealization n m p) (red : LtiRealization r m p)
    {X : Matrix n r ℝ} (hX : Xᵀ * full.Aᵀ + red.A * Xᵀ + red.B * full.Bᵀ = 0)
    {w : r → ℂ} {μ : ℂ}
    (hw : Matrix.vecMul (star w) (ofRealMat red.A) = μ • star w)
    (hFull : IsUnit ((-star μ) • (1 : Matrix n n ℂ) - ofRealMat full.A)) :
    ofRealMat X *ᵥ w =
      ((-star μ) • (1 : Matrix n n ℂ) - ofRealMat full.A)⁻¹ *ᵥ
        (ofRealMat full.B *ᵥ star (Matrix.vecMul (star w) (ofRealMat red.B))) := by
  have hXT : full.A * X + X * red.Aᵀ + full.B * red.Bᵀ = 0 := by
    have hT := congrArg Matrix.transpose hX
    simpa [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
      add_assoc] using hT
  have hsylv := congrArg ofRealMat hXT
  simp only [ofRealMat_zero_complex, ofRealMat_add_complex, ofRealMat_mul_complex,
    ofRealMat_transpose_complex] at hsylv
  have hvec := congrArg (fun M : Matrix n r ℂ ↦ M *ᵥ w) hsylv
  rw [Matrix.zero_mulVec] at hvec
  simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec] at hvec
  have hArTw : (ofRealMat red.A)ᵀ *ᵥ w = star μ • w := transpose_mulVec_of_vecMul_star hw
  have hBrTw : (ofRealMat red.B)ᵀ *ᵥ w = star (Matrix.vecMul (star w) (ofRealMat red.B)) :=
    transpose_mulVec_star_vecMul red.B w
  rw [hArTw, Matrix.mulVec_smul, hBrTw] at hvec
  refine solve_sylvester_mulVec hFull ?_
  have hneg : -star μ • (ofRealMat X *ᵥ w) = -(star μ • (ofRealMat X *ᵥ w)) :=
    neg_smul (star μ) _
  rw [hneg, sub_neg_eq_add]
  exact hvec

/-- Eigenvector-projected finite-horizon reduced controllability Gramian vector
`p_{i,τ} = P_{r,τ} w_i`. -/
theorem controllabilityGramianTau_mulVec_eigenvector {r m p : Type*}
    [Fintype r] [DecidableEq r] [Fintype m]
    (red : LtiRealization r m p) (τ : ℝ)
    {w : r → ℂ} {μ : ℂ}
    (hw : Matrix.vecMul (star w) (ofRealMat red.A) = μ • star w)
    (hRed : IsUnit ((-star μ) • (1 : Matrix r r ℂ) - ofRealMat red.A)) :
    ofRealMat (controllabilityGramianTau red τ) *ᵥ w =
      ((-star μ) • (1 : Matrix r r ℂ) - ofRealMat red.A)⁻¹ *ᵥ
        (((1 : Matrix r r ℂ) -
          Complex.exp (star μ * (τ : ℂ)) • NormedSpace.exp ((τ : ℂ) • ofRealMat red.A)) *ᵥ
          (ofRealMat red.B *ᵥ star (Matrix.vecMul (star w) (ofRealMat red.B)))) := by
  have hlyap := congrArg ofRealMat (reduced_controllability_lyapunov red τ)
  simp only [ofRealMat_zero_complex, ofRealMat_sub_complex, ofRealMat_add_complex,
    ofRealMat_mul_complex, ofRealMat_transpose_complex, ofRealMat_exp_smul] at hlyap
  have hvec := congrArg (fun M : Matrix r r ℂ ↦ M *ᵥ w) hlyap
  rw [Matrix.zero_mulVec] at hvec
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec] at hvec
  have hArTw : (ofRealMat red.A)ᵀ *ᵥ w = star μ • w := transpose_mulVec_of_vecMul_star hw
  have hexpArTw : NormedSpace.exp ((τ : ℂ) • (ofRealMat red.A)ᵀ) *ᵥ w =
      Complex.exp ((τ : ℂ) * star μ) • w :=
    exp_smul_mulVec (ofRealMat red.A)ᵀ hArTw (τ : ℂ)
  have hBrTw : (ofRealMat red.B)ᵀ *ᵥ w = star (Matrix.vecMul (star w) (ofRealMat red.B)) :=
    transpose_mulVec_star_vecMul red.B w
  rw [hArTw, Matrix.mulVec_smul, hexpArTw, Matrix.mulVec_smul, hBrTw, Matrix.mulVec_smul,
    Matrix.mulVec_smul] at hvec
  refine solve_sylvester_mulVec hRed ?_
  have hneg : -star μ • (ofRealMat (controllabilityGramianTau red τ) *ᵥ w) =
      -(star μ • (ofRealMat (controllabilityGramianTau red τ) *ᵥ w)) :=
    neg_smul (star μ) _
  rw [hneg, sub_neg_eq_add, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    mul_comm (star μ) (τ : ℂ)]
  rw [← hvec]
  abel

/-- Eigenvector-projected infinite-horizon reduced Lyapunov Gramian vector `p_i = P_r w_i`. -/
theorem lyapunov_mulVec_eigenvector {r m p : Type*}
    [Fintype r] [DecidableEq r] [Fintype m]
    (red : LtiRealization r m p)
    {Pr : Matrix r r ℝ} (hPr : Pr * red.Aᵀ + red.A * Pr + red.B * red.Bᵀ = 0)
    {w : r → ℂ} {μ : ℂ}
    (hw : Matrix.vecMul (star w) (ofRealMat red.A) = μ • star w)
    (hRed : IsUnit ((-star μ) • (1 : Matrix r r ℂ) - ofRealMat red.A)) :
    ofRealMat Pr *ᵥ w =
      ((-star μ) • (1 : Matrix r r ℂ) - ofRealMat red.A)⁻¹ *ᵥ
        (ofRealMat red.B *ᵥ star (Matrix.vecMul (star w) (ofRealMat red.B))) := by
  have hPr' : red.A * Pr + Pr * red.Aᵀ + red.B * red.Bᵀ = 0 := by
    rw [add_comm (Pr * red.Aᵀ) (red.A * Pr)] at hPr
    exact hPr
  have hlyap := congrArg ofRealMat hPr'
  simp only [ofRealMat_zero_complex, ofRealMat_add_complex, ofRealMat_mul_complex,
    ofRealMat_transpose_complex] at hlyap
  have hvec := congrArg (fun M : Matrix r r ℂ ↦ M *ᵥ w) hlyap
  rw [Matrix.zero_mulVec] at hvec
  simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec] at hvec
  have hArTw : (ofRealMat red.A)ᵀ *ᵥ w = star μ • w := transpose_mulVec_of_vecMul_star hw
  have hBrTw : (ofRealMat red.B)ᵀ *ᵥ w = star (Matrix.vecMul (star w) (ofRealMat red.B)) :=
    transpose_mulVec_star_vecMul red.B w
  rw [hArTw, Matrix.mulVec_smul, hBrTw] at hvec
  refine solve_sylvester_mulVec hRed ?_
  have hneg : -star μ • (ofRealMat Pr *ᵥ w) = -(star μ • (ofRealMat Pr *ᵥ w)) :=
    neg_smul (star μ) _
  rw [hneg, sub_neg_eq_add]
  exact hvec

/-- Eigenvector-projected finite-horizon cross-observability Gramian vector
`y_{i,τ} = Y_τ v_i`. -/
theorem crossObservabilityGramianTau_mulVec_eigenvector {n r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype p]
    (full : LtiRealization n m p) (red : LtiRealization r m p) (τ : ℝ)
    {v : r → ℂ} {μ : ℂ}
    (hv : (ofRealMat red.A) *ᵥ v = μ • v)
    (hFull : IsUnit ((-star μ) • (1 : Matrix n n ℂ) - ofRealMat full.A)) :
    ofRealMat (crossObservabilityGramianTau full red τ) *ᵥ v =
      -(((-star μ) • (1 : Matrix n n ℂ) - ofRealMat full.A)⁻¹)ᴴ *ᵥ
        (((1 : Matrix n n ℂ) -
          Complex.exp (μ * (τ : ℂ)) • NormedSpace.exp ((τ : ℂ) • (ofRealMat full.A)ᵀ)) *ᵥ
          ((ofRealMat full.C)ᵀ *ᵥ (ofRealMat red.C *ᵥ v))) := by
  have hsylv := congrArg ofRealMat (cross_observability_sylvester full red τ)
  simp only [ofRealMat_zero_complex, ofRealMat_sub_complex, ofRealMat_add_complex,
    ofRealMat_mul_complex, ofRealMat_transpose_complex, ofRealMat_exp_smul] at hsylv
  have hvec := congrArg (fun M : Matrix n r ℂ ↦ M *ᵥ v) hsylv
  rw [Matrix.zero_mulVec] at hvec
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec] at hvec
  have hexpArv : NormedSpace.exp ((τ : ℂ) • ofRealMat red.A) *ᵥ v =
      Complex.exp ((τ : ℂ) * μ) • v :=
    exp_smul_mulVec (ofRealMat red.A) hv (τ : ℂ)
  rw [hv, Matrix.mulVec_smul, hexpArv, Matrix.mulVec_smul, Matrix.mulVec_smul,
    Matrix.mulVec_smul] at hvec
  obtain ⟨hFullT, hFullT_inv⟩ := isUnit_sub_ofRealMat_transpose hFull
  have hstar : star (-star μ) = -μ := by simp
  rw [hstar] at hFullT hFullT_inv
  have hsolve : -ofRealMat (crossObservabilityGramianTau full red τ) *ᵥ v =
      ((-μ) • (1 : Matrix n n ℂ) - (ofRealMat full.A)ᵀ)⁻¹ *ᵥ
        (((1 : Matrix n n ℂ) -
          Complex.exp (μ * (τ : ℂ)) • NormedSpace.exp ((τ : ℂ) • (ofRealMat full.A)ᵀ)) *ᵥ
          ((ofRealMat full.C)ᵀ *ᵥ (ofRealMat red.C *ᵥ v))) := by
    refine solve_sylvester_mulVec (A := full.Aᵀ) (s := -μ) ?_ ?_
    · simpa [ofRealMat_transpose_complex] using hFullT
    · rw [ofRealMat_transpose_complex]
      simp only [Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.sub_mulVec, Matrix.one_mulVec,
        Matrix.smul_mulVec, smul_neg, neg_smul, neg_neg]
      rw [mul_comm μ (τ : ℂ), ← neg_zero, ← hvec]
      abel
  rw [Matrix.neg_mulVec, neg_eq_iff_eq_neg] at hsolve
  rw [hsolve, hFullT_inv, Matrix.neg_mulVec]

/-- Eigenvector-projected finite-horizon reduced observability Gramian vector
`q_{i,τ} = Q_{r,τ} v_i`. -/
theorem observabilityGramianTau_mulVec_eigenvector {r m p : Type*}
    [Fintype r] [DecidableEq r] [Fintype p]
    (red : LtiRealization r m p) (τ : ℝ)
    {v : r → ℂ} {μ : ℂ}
    (hv : (ofRealMat red.A) *ᵥ v = μ • v)
    (hRed : IsUnit ((-star μ) • (1 : Matrix r r ℂ) - ofRealMat red.A)) :
    ofRealMat (observabilityGramianTau red τ) *ᵥ v =
      (((-star μ) • (1 : Matrix r r ℂ) - ofRealMat red.A)⁻¹)ᴴ *ᵥ
        (((1 : Matrix r r ℂ) -
          Complex.exp (μ * (τ : ℂ)) • NormedSpace.exp ((τ : ℂ) • (ofRealMat red.A)ᵀ)) *ᵥ
          ((ofRealMat red.C)ᵀ *ᵥ (ofRealMat red.C *ᵥ v))) := by
  have hlyap := congrArg ofRealMat (reduced_observability_lyapunov red τ)
  simp only [ofRealMat_zero_complex, ofRealMat_sub_complex, ofRealMat_add_complex,
    ofRealMat_mul_complex, ofRealMat_transpose_complex, ofRealMat_exp_smul] at hlyap
  have hvec := congrArg (fun M : Matrix r r ℂ ↦ M *ᵥ v) hlyap
  rw [Matrix.zero_mulVec] at hvec
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec] at hvec
  have hexpArv : NormedSpace.exp ((τ : ℂ) • ofRealMat red.A) *ᵥ v =
      Complex.exp ((τ : ℂ) * μ) • v :=
    exp_smul_mulVec (ofRealMat red.A) hv (τ : ℂ)
  rw [hv, Matrix.mulVec_smul, hexpArv, Matrix.mulVec_smul, Matrix.mulVec_smul,
    Matrix.mulVec_smul] at hvec
  obtain ⟨hRedT, hRedT_inv⟩ := isUnit_sub_ofRealMat_transpose hRed
  have hstar : star (-star μ) = -μ := by simp
  rw [hstar] at hRedT hRedT_inv
  rw [← hRedT_inv]
  refine solve_sylvester_mulVec (A := red.Aᵀ) (s := -μ) ?_ ?_
  · simpa [ofRealMat_transpose_complex] using hRedT
  · rw [ofRealMat_transpose_complex]
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    have hneg : -μ • (ofRealMat (observabilityGramianTau red τ) *ᵥ v) =
        -(μ • (ofRealMat (observabilityGramianTau red τ) *ᵥ v)) :=
      neg_smul μ _
    rw [hneg, sub_neg_eq_add, mul_comm μ (τ : ℂ), ← hvec]
    abel

private abbrev MatCLM (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  E →L[ℝ] F

private def vecMulDotCLM {r : Type*} [Fintype r] (w v : r → ℂ) :
    MatCLM (Matrix r r ℝ) ℂ where
  toFun M := (Matrix.vecMul (star w) (ofRealMat M)) ⬝ᵥ v
  map_add' M₁ M₂ := by rw [ofRealMat_add_complex, Matrix.vecMul_add, add_dotProduct]
  map_smul' c M := by
    rw [ofRealMat_smul_complex, Matrix.vecMul_smul, smul_dotProduct, Algebra.smul_def]
    rfl
  cont := by
    have h : (fun M : Matrix r r ℝ ↦ (Matrix.vecMul (star w) (ofRealMat M)) ⬝ᵥ v) =
        fun M : Matrix r r ℝ ↦ ∑ j : r, (∑ i : r, star w i * (M i j : ℂ)) * v j := by
      ext M
      simp [dotProduct, Matrix.vecMul]
    rw [h]
    fun_prop

private lemma vecMul_matrixExpFrechetDeriv_dotProduct_integral {r : Type*}
    [Fintype r] [DecidableEq r] (Ar S : Matrix r r ℝ) (τ : ℝ)
    {w v : r → ℂ} {μ₁ μ₂ : ℂ}
    (hw : Matrix.vecMul (star w) (ofRealMat Ar) = μ₁ • star w)
    (hv : (ofRealMat Ar) *ᵥ v = μ₂ • v) :
    (Matrix.vecMul (star w) (ofRealMat (matrixExpFrechetDeriv (τ • Ar) S))) ⬝ᵥ v =
      (∫ s in (0 : ℝ)..1,
        Complex.exp ((τ : ℂ) * ((1 - (s : ℂ)) * μ₁ + (s : ℂ) * μ₂))) *
        ((Matrix.vecMul (star w) (ofRealMat S)) ⬝ᵥ v) := by
  let φ := vecMulDotCLM w v
  have hc : Continuous fun s : ℝ ↦
      NormedSpace.exp ((1 - s) • (τ • Ar)) * S * NormedSpace.exp (s • (τ • Ar)) :=
    ((NormedSpace.exp_continuous.comp
      ((continuous_const.sub continuous_id).smul continuous_const)).mul continuous_const).mul
      (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const))
  rw [matrixExpFrechetDeriv_real]
  have hcomm := (φ.intervalIntegral_comp_comm (hc.intervalIntegrable (μ := volume) 0 1)).symm
  change φ (∫ x in (0 : ℝ)..1,
      NormedSpace.exp ((1 - x) • (τ • Ar)) * S * NormedSpace.exp (x • (τ • Ar))) = _
  rw [hcomm]
  have hint :
      (fun s : ℝ ↦ φ (NormedSpace.exp ((1 - s) • (τ • Ar)) * S * NormedSpace.exp (s • (τ • Ar)))) =
        fun s : ℝ ↦
          Complex.exp ((τ : ℂ) * ((1 - (s : ℂ)) * μ₁ + (s : ℂ) * μ₂)) *
            ((Matrix.vecMul (star w) (ofRealMat S)) ⬝ᵥ v) := by
    funext s
    change (Matrix.vecMul (star w)
        (ofRealMat (NormedSpace.exp ((1 - s) • (τ • Ar)) * S * NormedSpace.exp (s • (τ • Ar))))) ⬝ᵥ
        v = _
    rw [ofRealMat_mul_complex, ofRealMat_mul_complex, smul_smul, smul_smul,
      ofRealMat_exp_smul, ofRealMat_exp_smul]
    rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul,
      vecMul_dotProduct_eq_dotProduct_mulVec]
    have hleft := vecMul_exp_smul (ofRealMat Ar) hw (((1 - s) * τ : ℝ) : ℂ)
    have hright := exp_smul_mulVec (ofRealMat Ar) hv ((s * τ : ℝ) : ℂ)
    rw [hleft, hright, Matrix.smul_vecMul, smul_dotProduct, dotProduct_smul,
      vecMul_dotProduct_eq_dotProduct_mulVec, smul_eq_mul, smul_eq_mul]
    have hexp :
        Complex.exp ((((1 - s) * τ : ℝ) : ℂ) * μ₁) * Complex.exp (((s * τ : ℝ) : ℂ) * μ₂) =
          Complex.exp ((τ : ℂ) * ((1 - (s : ℂ)) * μ₁ + (s : ℂ) * μ₂)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [← mul_assoc, hexp]
  rw [hint, intervalIntegral.integral_mul_const]

/-- Evaluation of `wᴴ L(τ A_r, S) v` on matching left and right eigenvectors. -/
theorem vecMul_matrixExpFrechetDeriv_dotProduct_eq {r : Type*}
    [Fintype r] [DecidableEq r] (Ar S : Matrix r r ℝ) (τ : ℝ)
    {w v : r → ℂ} {μ : ℂ}
    (hw : Matrix.vecMul (star w) (ofRealMat Ar) = μ • star w)
    (hv : (ofRealMat Ar) *ᵥ v = μ • v) :
    (Matrix.vecMul (star w) (ofRealMat (matrixExpFrechetDeriv (τ • Ar) S))) ⬝ᵥ v =
      Complex.exp ((τ : ℂ) * μ) * ((Matrix.vecMul (star w) (ofRealMat S)) ⬝ᵥ v) := by
  rw [vecMul_matrixExpFrechetDeriv_dotProduct_integral Ar S τ hw hv]
  have hconst :
      (fun s : ℝ ↦ Complex.exp ((τ : ℂ) * ((1 - (s : ℂ)) * μ + (s : ℂ) * μ))) =
        fun _ : ℝ ↦ Complex.exp ((τ : ℂ) * μ) := by
    funext s
    congr 1
    ring
  rw [hconst, intervalIntegral.integral_const, sub_zero, one_smul]

/-- Evaluation of `τ wᴴ L(τ A_r, S) v` on distinct-eigenvalue left and right eigenvectors. -/
theorem vecMul_matrixExpFrechetDeriv_dotProduct_ne {r : Type*}
    [Fintype r] [DecidableEq r] (Ar S : Matrix r r ℝ) (τ : ℝ)
    {w v : r → ℂ} {μ₁ μ₂ : ℂ}
    (hw : Matrix.vecMul (star w) (ofRealMat Ar) = μ₁ • star w)
    (hv : (ofRealMat Ar) *ᵥ v = μ₂ • v) (hne : μ₁ ≠ μ₂) :
    (τ : ℂ) * ((Matrix.vecMul (star w) (ofRealMat (matrixExpFrechetDeriv (τ • Ar) S))) ⬝ᵥ v) =
      ((Complex.exp ((τ : ℂ) * μ₁) - Complex.exp ((τ : ℂ) * μ₂)) / (μ₁ - μ₂)) *
        ((Matrix.vecMul (star w) (ofRealMat S)) ⬝ᵥ v) := by
  rw [vecMul_matrixExpFrechetDeriv_dotProduct_integral Ar S τ hw hv, ← mul_assoc]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  let F : ℝ → ℂ := fun s ↦ Complex.exp ((τ : ℂ) * ((1 - (s : ℂ)) * μ₁ + (s : ℂ) * μ₂)) / (μ₂ - μ₁)
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F ((τ : ℂ) * Complex.exp ((τ : ℂ) * ((1 - (s : ℂ)) * μ₁ + (s : ℂ) * μ₂))) s := by
    intro s _
    let Fℂ : ℂ → ℂ := fun z ↦ Complex.exp ((τ : ℂ) * ((1 - z) * μ₁ + z * μ₂)) / (μ₂ - μ₁)
    have harg : HasDerivAt (fun z : ℂ ↦ (τ : ℂ) * ((1 - z) * μ₁ + z * μ₂))
        ((τ : ℂ) * (μ₂ - μ₁)) (s : ℂ) := by
      have ha : HasDerivAt (fun z : ℂ ↦ (1 - z) * μ₁) (((0 : ℂ) - 1) * μ₁) (s : ℂ) :=
        ((hasDerivAt_const (s : ℂ) (1 : ℂ)).sub (hasDerivAt_id (s : ℂ))).mul_const μ₁
      have hb : HasDerivAt (fun z : ℂ ↦ z * μ₂) ((1 : ℂ) * μ₂) (s : ℂ) :=
        (hasDerivAt_id (s : ℂ)).mul_const μ₂
      have h2 := (ha.add hb).const_mul (τ : ℂ)
      refine h2.congr_deriv ?_
      ring
    have hexp : HasDerivAt Fℂ
        ((Complex.exp ((τ : ℂ) * ((1 - (s : ℂ)) * μ₁ + (s : ℂ) * μ₂)) *
          ((τ : ℂ) * (μ₂ - μ₁))) / (μ₂ - μ₁)) (s : ℂ) :=
      harg.cexp.div_const (μ₂ - μ₁)
    have hne21 : μ₂ - μ₁ ≠ 0 := sub_ne_zero.mpr hne.symm
    have hexp' : HasDerivAt Fℂ
        ((τ : ℂ) * Complex.exp ((τ : ℂ) * ((1 - (s : ℂ)) * μ₁ + (s : ℂ) * μ₂))) (s : ℂ) := by
      refine hexp.congr_deriv ?_
      field_simp [hne21]
    exact hexp'.comp_ofReal
  have hcont : Continuous fun s : ℝ ↦
      (τ : ℂ) * Complex.exp ((τ : ℂ) * ((1 - (s : ℂ)) * μ₁ + (s : ℂ) * μ₂)) := by
    refine continuous_const.mul (Complex.continuous_exp.comp ?_)
    exact continuous_const.mul (((continuous_const.sub Complex.continuous_ofReal).mul
      continuous_const).add (Complex.continuous_ofReal.mul continuous_const))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
  simp only [F, Complex.ofReal_one, Complex.ofReal_zero, sub_self, zero_mul, zero_add,
    sub_zero, one_mul, add_zero]
  rw [div_sub_div_same, ← neg_sub (Complex.exp ((τ : ℂ) * μ₁)), ← neg_sub μ₁ μ₂,
    neg_div_neg_eq]

end EigenvectorGramians

end Papers.arxiv_2201_00662

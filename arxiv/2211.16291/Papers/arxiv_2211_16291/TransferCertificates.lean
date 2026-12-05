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

public import Papers.arxiv_2211_16291.IntegerCheckers

import PaperLib.Optimization.Control.Controllability.Hautus
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Integer Minimality, Gramian `H₂`, Rational Transfer, and `L_∞`/`H_∞` Certificates

This module lifts computable `ℤ` checkers from `IntegerCheckers` to exact algebraic certificates
for instantiating the numerical examples and errata counterexamples in `arxiv.tex`:

1. **`isControllable_of_int_det1/2/3`** and **`isObservable_of_int_det1/2/3`**:
   controllability and observability determinant certificates for `N ≤ 3`.
2. **`h2Norm_sq_eq_trace_of_int_lyapunov`** and **`closedLoop_blocks_eq_transferMatrix`**:
   exact algebraic evaluation of `h2Norm (...) ^ 2` via `Matrix.infiniteControllabilityGramian`.
3. **`intPoly`**, **`transferMatrix_siso_eq_div_of_intPoly`**, **`memRLInf_siso_of_rat_div`**,
   **`memRHInf_siso_of_rat_div_isHurwitz`**, **`lInfNorm_siso_le_of_intPoly`**, and
   **`le_lInfNorm_siso_eval_imag`**:
   polynomial transfer realizations, stability-space membership, and `L_∞`/`H_∞` bounds.
-/

@[expose] public section

noncomputable section

open Complex Filter Matrix Metric Polynomial Topology
open scoped Matrix

namespace Papers.arxiv_2211_16291

/-! ### 1. Integer Minimality (`IsControllable` / `IsObservable`) and Gramian `H₂` Certificates -/

section MinimalityAndH2Certificates

private lemma matrix_smul_pow {n : Type*} [Fintype n] [DecidableEq n]
    (c : ℝ) (A : Matrix n n ℝ) (k : ℕ) : (c • A) ^ k = c ^ k • A ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ A, ih, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_succ]

private lemma isObservable_smul_iff {n p : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {C : Matrix p n ℝ} {c d : ℝ} (hc : c ≠ 0) (hd : d ≠ 0) :
    (c • A).IsObservable (d • C) ↔ A.IsObservable C := by
  rw [Matrix.isObservable_iff_forall_eq_zero, Matrix.isObservable_iff_forall_eq_zero]
  constructor <;> intro h x hx
  · refine h x fun k ↦ ?_
    rw [matrix_smul_pow, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mulVec,
      Matrix.smul_mulVec, smul_smul, hx k, smul_zero]
  · refine h x fun k ↦ ?_
    have hk := hx k
    rw [matrix_smul_pow, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mulVec,
      Matrix.smul_mulVec, smul_smul, smul_eq_zero] at hk
    rcases hk with h0 | hvec
    · exact absurd h0 (mul_ne_zero (pow_ne_zero k hc) hd)
    · exact hvec

private lemma isControllable_smul_iff {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {c d : ℝ} (hc : c ≠ 0) (hd : d ≠ 0) :
    (c • A).IsControllable (d • B) ↔ A.IsControllable B := by
  rw [Matrix.isControllable_iff_isObservable_transpose_field,
    Matrix.isControllable_iff_isObservable_transpose_field,
    Matrix.transpose_smul, Matrix.transpose_smul]
  exact isObservable_smul_iff hc hd

private lemma sisoObsMat_map {N : ℕ} (M : Matrix (Fin N) (Fin N) ℤ)
    (G : Matrix (Fin 1) (Fin N) ℤ) :
    sisoObsMat (M.map (algebraMap ℤ ℝ)) (G.map (algebraMap ℤ ℝ)) =
      (sisoObsMatZ M G).map (algebraMap ℤ ℝ) := by
  ext i j
  simp only [sisoObsMat_def, sisoObsMatZ_def, Matrix.of_apply, Matrix.map_apply, ← map_matPowZ,
    ← map_matMulZ]

private lemma sisoCtrlMat_map {N : ℕ} (A : Matrix (Fin N) (Fin N) ℤ)
    (B : Matrix (Fin N) (Fin 1) ℤ) :
    sisoCtrlMat (A.map (algebraMap ℤ ℝ)) (B.map (algebraMap ℤ ℝ)) =
      (sisoCtrlMatZ A B).map (algebraMap ℤ ℝ) := by
  ext i j
  simp only [sisoCtrlMat_def, sisoCtrlMatZ_def, Matrix.of_apply, Matrix.map_apply, ← map_matPowZ,
    ← map_matMulZ]

private lemma det_map_int_1 (M : Matrix (Fin 1) (Fin 1) ℤ) :
    (M.map (algebraMap ℤ ℝ)).det = (intDet1 M : ℝ) := by
  rw [Matrix.det_unique]; simp [intDet1]

private lemma det_map_int_2 (M : Matrix (Fin 2) (Fin 2) ℤ) :
    (M.map (algebraMap ℤ ℝ)).det = (intDet2 M : ℝ) := by
  rw [Matrix.det_fin_two]; simp [intDet2]

private lemma det_map_int_3 (M : Matrix (Fin 3) (Fin 3) ℤ) :
    (M.map (algebraMap ℤ ℝ)).det = (intDet3 M : ℝ) := by
  rw [Matrix.det_fin_three]; simp [intDet3]; ring

private lemma isObservable_of_int_det_aux {N : ℕ} {kA kC : ℤ} (hkA : kA ≠ 0) (hkC : kC ≠ 0)
    (A : Matrix (Fin N) (Fin N) ℤ) (C : Matrix (Fin 1) (Fin N) ℤ)
    (hdet : ((sisoObsMatZ A C).map (algebraMap ℤ ℝ)).det ≠ 0) :
    (matScaled kA A).IsObservable (matScaled kC C) := by
  rw [matScaled_def, matScaled_def, isObservable_smul_iff
    (inv_ne_zero (Int.cast_ne_zero.mpr hkA)) (inv_ne_zero (Int.cast_ne_zero.mpr hkC))]
  refine isObservable_of_sisoObsMat_det_ne_zero ?_
  rwa [sisoObsMat_map]

private lemma isControllable_of_int_det_aux {N : ℕ} {kA kB : ℤ} (hkA : kA ≠ 0) (hkB : kB ≠ 0)
    (A : Matrix (Fin N) (Fin N) ℤ) (B : Matrix (Fin N) (Fin 1) ℤ)
    (hdet : ((sisoCtrlMatZ A B).map (algebraMap ℤ ℝ)).det ≠ 0) :
    (matScaled kA A).IsControllable (matScaled kB B) := by
  rw [matScaled_def, matScaled_def, isControllable_smul_iff
    (inv_ne_zero (Int.cast_ne_zero.mpr hkA)) (inv_ne_zero (Int.cast_ne_zero.mpr hkB))]
  refine isControllable_of_sisoCtrlMat_det_ne_zero ?_
  rwa [sisoCtrlMat_map]

theorem isObservable_of_int_det1 {kA kC : ℤ} (hkA : kA ≠ 0) (hkC : kC ≠ 0)
    (A : Matrix (Fin 1) (Fin 1) ℤ) (C : Matrix (Fin 1) (Fin 1) ℤ)
    (hdet : intDet1 (sisoObsMatZ A C) ≠ 0) :
    (matScaled kA A).IsObservable (matScaled kC C) :=
  isObservable_of_int_det_aux hkA hkC A C (by rw [det_map_int_1]; exact Int.cast_ne_zero.mpr hdet)

theorem isControllable_of_int_det1 {kA kB : ℤ} (hkA : kA ≠ 0) (hkB : kB ≠ 0)
    (A : Matrix (Fin 1) (Fin 1) ℤ) (B : Matrix (Fin 1) (Fin 1) ℤ)
    (hdet : intDet1 (sisoCtrlMatZ A B) ≠ 0) :
    (matScaled kA A).IsControllable (matScaled kB B) :=
  isControllable_of_int_det_aux hkA hkB A B
    (by rw [det_map_int_1]; exact Int.cast_ne_zero.mpr hdet)

theorem isObservable_of_int_det2 {kA kC : ℤ} (hkA : kA ≠ 0) (hkC : kC ≠ 0)
    (A : Matrix (Fin 2) (Fin 2) ℤ) (C : Matrix (Fin 1) (Fin 2) ℤ)
    (hdet : intDet2 (sisoObsMatZ A C) ≠ 0) :
    (matScaled kA A).IsObservable (matScaled kC C) :=
  isObservable_of_int_det_aux hkA hkC A C (by rw [det_map_int_2]; exact Int.cast_ne_zero.mpr hdet)

theorem isControllable_of_int_det2 {kA kB : ℤ} (hkA : kA ≠ 0) (hkB : kB ≠ 0)
    (A : Matrix (Fin 2) (Fin 2) ℤ) (B : Matrix (Fin 2) (Fin 1) ℤ)
    (hdet : intDet2 (sisoCtrlMatZ A B) ≠ 0) :
    (matScaled kA A).IsControllable (matScaled kB B) :=
  isControllable_of_int_det_aux hkA hkB A B
    (by rw [det_map_int_2]; exact Int.cast_ne_zero.mpr hdet)

theorem isObservable_of_int_det3 {kA kC : ℤ} (hkA : kA ≠ 0) (hkC : kC ≠ 0)
    (A : Matrix (Fin 3) (Fin 3) ℤ) (C : Matrix (Fin 1) (Fin 3) ℤ)
    (hdet : intDet3 (sisoObsMatZ A C) ≠ 0) :
    (matScaled kA A).IsObservable (matScaled kC C) :=
  isObservable_of_int_det_aux hkA hkC A C (by rw [det_map_int_3]; exact Int.cast_ne_zero.mpr hdet)

theorem isControllable_of_int_det3 {kA kB : ℤ} (hkA : kA ≠ 0) (hkB : kB ≠ 0)
    (A : Matrix (Fin 3) (Fin 3) ℤ) (B : Matrix (Fin 3) (Fin 1) ℤ)
    (hdet : intDet3 (sisoCtrlMatZ A B) ≠ 0) :
    (matScaled kA A).IsControllable (matScaled kB B) :=
  isControllable_of_int_det_aux hkA hkB A B
    (by rw [det_map_int_3]; exact Int.cast_ne_zero.mpr hdet)

/-- Exact `h2Norm ^ 2` evaluation via an integer-scaled Lyapunov Gramian solution
`P = matScaled kP P_z` satisfying `checkLyapEqZ kM kB kP M_z B_z P_z = true`. -/
theorem h2Norm_sq_eq_trace_of_int_lyapunov {N m p : ℕ} {kM kB kC kP : ℤ}
    (hkM : kM ≠ 0) (hkB : kB ≠ 0) (hkC : kC ≠ 0) (hkP : kP ≠ 0)
    (M_z : Matrix (Fin N) (Fin N) ℤ) (B_z : Matrix (Fin N) (Fin m) ℤ)
    (C_z : Matrix (Fin p) (Fin N) ℤ) (P_z : Matrix (Fin N) (Fin N) ℤ)
    (hM : (matScaled kM M_z).IsHurwitzStable)
    (hlyap : checkLyapEqZ kM kB kP M_z B_z P_z = true) :
    h2Norm (transferMatrix (matScaled kM M_z) (matScaled kB B_z) (matScaled kC C_z)) ^ 2 =
      (intTraceProdZ C_z P_z : ℝ) / ((kC : ℝ) ^ 2 * (kP : ℝ)) := by
  rw [checkLyapEqZ_def] at hlyap
  have hlyap_r : matScaled kM M_z * matScaled kP P_z + matScaled kP P_z * (matScaled kM M_z)ᵀ =
      -(matScaled kB B_z * (matScaled kB B_z)ᵀ) := by
    have hMP : matScaled kM M_z * matScaled kP P_z =
        ((kM : ℝ)⁻¹ * (kP : ℝ)⁻¹) • (matMulZ M_z P_z).map (algebraMap ℤ ℝ) := by
      rw [matScaled_def, matScaled_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul, map_matMulZ]
    have hPM : matScaled kP P_z * (matScaled kM M_z)ᵀ =
        ((kM : ℝ)⁻¹ * (kP : ℝ)⁻¹) • (matMulZ P_z M_zᵀ).map (algebraMap ℤ ℝ) := by
      have hMt : (M_z.map (algebraMap ℤ ℝ))ᵀ = M_zᵀ.map (algebraMap ℤ ℝ) := rfl
      rw [matScaled_def, matScaled_def, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, hMt, map_matMulZ, mul_comm (kP : ℝ)⁻¹ (kM : ℝ)⁻¹]
    have hBB : matScaled kB B_z * (matScaled kB B_z)ᵀ =
        ((kB : ℝ)⁻¹ * (kB : ℝ)⁻¹) • (matMulZ B_z B_zᵀ).map (algebraMap ℤ ℝ) := by
      have hBt : (B_z.map (algebraMap ℤ ℝ))ᵀ = B_zᵀ.map (algebraMap ℤ ℝ) := rfl
      rw [matScaled_def, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hBt,
        map_matMulZ]
    rw [hMP, hPM, hBB]
    ext i j
    have hij := ((foldl_and_eq_true _).mp ((foldl_and_eq_true _).mp hlyap i)) j
    rw [beq_iff_eq] at hij
    have hij_r : (kB : ℝ) * (kB : ℝ) *
        ((matMulZ M_z P_z i j : ℝ) + (matMulZ P_z M_zᵀ i j : ℝ)) =
        -((kM : ℝ) * (kP : ℝ) * (matMulZ B_z B_zᵀ i j : ℝ)) := by exact_mod_cast hij
    have hkMr : (kM : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hkM
    have hkBr : (kB : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hkB
    have hkPr : (kP : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hkP
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.map_apply,
      eq_intCast, smul_eq_mul]
    field_simp [hkMr, hkBr, hkPr]
    linear_combination hij_r
  have hgram : Matrix.infiniteControllabilityGramian (matScaled kM M_z) (matScaled kB B_z) =
      matScaled kP P_z :=
    (hM.eq_infiniteControllabilityGramian_of_mul_add_mul_transpose_eq hlyap_r).symm
  rw [h2Norm_transferMatrix_sq_eq_trace_gramian hM, hgram]
  have hkCr : (kC : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hkC
  have hkPr : (kP : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hkP
  simp only [matScaled_def, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, intTraceProdZ_def]
  have htr : ((C_z.map (algebraMap ℤ ℝ))ᵀ * C_z.map (algebraMap ℤ ℝ) *
      P_z.map (algebraMap ℤ ℝ)).trace =
      ((matMulZ (matMulZ C_zᵀ C_z) P_z).trace : ℝ) := by
    have h1 : (C_z.map (algebraMap ℤ ℝ))ᵀ = C_zᵀ.map (algebraMap ℤ ℝ) := rfl
    rw [h1, ← map_matMulZ, ← map_matMulZ]
    simp [Matrix.trace]
  rw [htr, show ((matMulZ (matMulZ C_zᵀ C_z) P_z).trace : ℝ) =
      ((foldSum fun i ↦ matMulZ (matMulZ C_zᵀ C_z) P_z i i : ℤ) : ℝ) by
    simp only [Matrix.trace, Matrix.diag_apply, sum_univ_eq_foldSum]]
  field_simp [hkCr, hkPr]

private lemma transferMatrix_subblocks {n m₁ m₂ p₁ p₂ : Type*}
    [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (B₁ : Matrix n m₁ ℝ) (B₂ : Matrix n m₂ ℝ)
    (C₁ : Matrix p₁ n ℝ) (C₂ : Matrix p₂ n ℝ) :
    (∀ i : p₁, ∀ j : m₁,
      transferMatrix A (Matrix.fromCols B₁ B₂) (Matrix.fromRows C₁ C₂)
          (Sum.inl i) (Sum.inl j) =
        transferMatrix A B₁ C₁ i j) ∧
    (∀ i : p₁, ∀ j : m₂,
      transferMatrix A (Matrix.fromCols B₁ B₂) (Matrix.fromRows C₁ C₂)
          (Sum.inl i) (Sum.inr j) =
        transferMatrix A B₂ C₁ i j) ∧
    (∀ i : p₂, ∀ j : m₁,
      transferMatrix A (Matrix.fromCols B₁ B₂) (Matrix.fromRows C₁ C₂)
          (Sum.inr i) (Sum.inl j) =
        transferMatrix A B₁ C₂ i j) ∧
    (∀ i : p₂, ∀ j : m₂,
      transferMatrix A (Matrix.fromCols B₁ B₂) (Matrix.fromRows C₁ C₂)
          (Sum.inr i) (Sum.inr j) =
        transferMatrix A B₂ C₂ i j) := by
  simp only [transferMatrix_def, Matrix.mul_assoc]
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩ <;>
    simp [Matrix.mul_apply]

/-- State-space realizations of the four closed-loop blocks `X`, `X K`, `K X`, `K Y` via
`closedLoopA A B C A_K B_K C_K`. -/
theorem closedLoop_blocks_eq_transferMatrix {n q m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype q] [DecidableEq q]
    [Fintype m] [Fintype p] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (A_K : Matrix q q ℝ) (B_K : Matrix q p ℝ) (C_K : Matrix m q ℝ) :
    let A_cl := closedLoopA A B C A_K B_K C_K
    let G := transferMatrix A B C
    let K := transferMatrix A_K B_K C_K
    (1 - G * K)⁻¹ * G = transferMatrix A_cl (Matrix.fromRows B 0) (Matrix.fromCols C 0) ∧
    (1 - G * K)⁻¹ * G * K =
      transferMatrix A_cl (Matrix.fromRows 0 B_K) (Matrix.fromCols C 0) ∧
    K * (1 - G * K)⁻¹ * G =
      transferMatrix A_cl (Matrix.fromRows B 0) (Matrix.fromCols 0 C_K) ∧
    K * (1 - G * K)⁻¹ =
      transferMatrix A_cl (Matrix.fromRows 0 B_K) (Matrix.fromCols 0 C_K) := by
  intro A_cl G K
  have hcl := transferMatrix_closedLoop_eq A B C A_K B_K C_K
  change transferMatrix A_cl (Matrix.fromBlocks B 0 0 B_K) (Matrix.fromBlocks C 0 0 C_K) =
      closedLoopTransfer G K at hcl
  have hB : Matrix.fromBlocks B (0 : Matrix n p ℝ) (0 : Matrix q m ℝ) B_K =
      Matrix.fromCols (Matrix.fromRows B 0) (Matrix.fromRows 0 B_K) := by
    ext (i | i) (j | j) <;> simp
  have hC : Matrix.fromBlocks C (0 : Matrix p q ℝ) (0 : Matrix m n ℝ) C_K =
      Matrix.fromRows (Matrix.fromCols C 0) (Matrix.fromCols 0 C_K) := by
    ext (i | i) (j | j) <;> simp
  rw [hB, hC] at hcl
  obtain ⟨h11, h12, h21, h22⟩ := transferMatrix_subblocks A_cl
    (Matrix.fromRows B 0) (Matrix.fromRows 0 B_K)
    (Matrix.fromCols C 0) (Matrix.fromCols 0 C_K)
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; exact (congrFun (congrFun hcl (Sum.inl i)) (Sum.inl j)).symm.trans (h11 i j)
  · ext i j; exact (congrFun (congrFun hcl (Sum.inl i)) (Sum.inr j)).symm.trans (h12 i j)
  · ext i j; exact (congrFun (congrFun hcl (Sum.inr i)) (Sum.inl j)).symm.trans (h21 i j)
  · ext i j; exact (congrFun (congrFun hcl (Sum.inr i)) (Sum.inr j)).symm.trans (h22 i j)

end MinimalityAndH2Certificates

/-! ### 2. Integer Polynomial Evaluation, `MemRLInf`/`MemRHInf`, and `lInfNorm` Certificates -/

section PolynomialCertificates

/-- Real polynomial `∑ i : Fin d, C (c i : ℝ) * X ^ i.1` from an integer coefficient vector. -/
def intPoly {d : ℕ} (c : Fin d → ℤ) : ℝ[X] :=
  ∑ i : Fin d, Polynomial.C (c i : ℝ) * Polynomial.X ^ (i : ℕ)

theorem intPoly_def {d : ℕ} (c : Fin d → ℤ) :
    intPoly c = ∑ i : Fin d, Polynomial.C (c i : ℝ) * Polynomial.X ^ (i : ℕ) :=
  rfl

theorem coeff_intPoly {d : ℕ} (c : Fin d → ℤ) (k : ℕ) :
    (intPoly c).coeff k = if h : k < d then (c ⟨k, h⟩ : ℝ) else 0 := by
  have hsum : (intPoly c).coeff k =
      ∑ i : Fin d, (Polynomial.C (c i : ℝ) * Polynomial.X ^ (i : ℕ)).coeff k := by
    change (Polynomial.lcoeff ℝ k)
        (∑ i : Fin d, Polynomial.C (c i : ℝ) * Polynomial.X ^ (i : ℕ)) = _
    rw [map_sum]
    rfl
  rw [hsum]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k < d
  · simp only [hk, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro i _ hi
      have hne : k ≠ i.1 := fun h ↦ hi (Fin.ext h.symm)
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · simp only [hk, ↓reduceDIte]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : k ≠ i.1 := fun h ↦ hk (h ▸ i.2)
    simp [hne]

theorem natDegree_intPoly_lt {d : ℕ} (hd : 0 < d) (c : Fin d → ℤ) :
    (intPoly c).natDegree < d := by
  have hle : (intPoly c).natDegree ≤ Finset.fold max 0
      (Polynomial.natDegree ∘ fun i : Fin d ↦ Polynomial.C (c i : ℝ) * Polynomial.X ^ (i : ℕ))
      Finset.univ :=
    Polynomial.natDegree_sum_le Finset.univ _
  have hfold : Finset.fold max 0
      (Polynomial.natDegree ∘ fun i : Fin d ↦ Polynomial.C (c i : ℝ) * Polynomial.X ^ (i : ℕ))
      Finset.univ ≤ d - 1 := by
    refine (Finset.fold_max_le (d - 1)).mpr ⟨Nat.zero_le _, fun i _ ↦ ?_⟩
    exact (Polynomial.natDegree_C_mul_X_pow_le (c i : ℝ) i.1).trans (Nat.le_pred_of_lt i.2)
  omega

theorem intPoly_ne_zero_of_exists {d : ℕ} {c : Fin d → ℤ} (i : Fin d) (hi : c i ≠ 0) :
    intPoly c ≠ 0 := fun h0 ↦ by
  have hc := congrArg (fun p : ℝ[X] ↦ p.coeff i.1) h0
  rw [coeff_intPoly, Polynomial.coeff_zero] at hc
  simp only [i.2, ↓reduceDIte] at hc
  exact hi (Int.cast_eq_zero.mp hc)

theorem C_mul_intPoly {d : ℕ} (s : ℤ) (c : Fin d → ℤ) :
    Polynomial.C (s : ℝ) * intPoly c = intPoly (fun i ↦ s * c i) := by
  simp only [intPoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_assoc, ← Polynomial.C_mul, ← Int.cast_mul]

private lemma evenReProdCoeff_intPoly {d₁ d₂ : ℕ} (c : Fin d₁ → ℤ) (d : Fin d₂ → ℤ) (m : ℕ) :
    evenReProdCoeff (intPoly c) (intPoly d) m = (intEvenReProdCoeff c d m : ℝ) := by
  rw [evenReProdCoeff_def, intEvenReProdCoeff, ← sum_univ_eq_foldSum, Int.cast_sum]
  rw [← Fin.sum_univ_eq_sum_range _ (2 * m + 1)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coeff_intPoly, coeff_intPoly]
  have hsgn : ((-1 : ℝ) ^ (m + i.1)) =
      (((if (m + i.1) % 2 == 0 then (1 : ℤ) else -1) : ℤ) : ℝ) := by
    rcases Nat.mod_two_eq_zero_or_one (m + i.1) with h0 | h1
    · rcases (⟨(m + i.1) / 2, by omega⟩ : ∃ q, m + i.1 = 2 * q) with ⟨q, hq⟩
      simp [hq, pow_mul]
    · rcases (⟨(m + i.1) / 2, by omega⟩ : ∃ q, m + i.1 = 2 * q + 1) with ⟨q, hq⟩
      simp [hq, pow_add, pow_mul]
  rw [hsgn]
  split_ifs with h1 h2 <;> push_cast <;> ring

private lemma coeff_intPoly_mul {d₁ d₂ : ℕ} (c : Fin d₁ → ℤ) (d : Fin d₂ → ℤ) (k : ℕ) :
    (intPoly c * intPoly d).coeff k = (polyMulCoeffZ c d k : ℝ) := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← Fin.sum_univ_eq_sum_range _ (k + 1), polyMulCoeffZ_def, ← sum_univ_eq_foldSum,
    Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coeff_intPoly, coeff_intPoly]
  split_ifs with h1 h2 <;> push_cast <;> ring

private lemma polyMulCoeffZ_eq_zero_of_le {d₁ d₂ : ℕ} (u : Fin d₁ → ℤ) (v : Fin d₂ → ℤ)
    {k : ℕ} (hle : d₁ + d₂ ≤ k) : polyMulCoeffZ u v k = 0 := by
  rw [polyMulCoeffZ_def, ← sum_univ_eq_foldSum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases h1 : i.1 < d₁
  · have h2 : ¬ k - i.1 < d₂ := by omega
    simp [h1, h2]
  · simp [h1]

theorem intPoly_mul_sub_mul_eq {dA dB dC dD dR : ℕ}
    (cA : Fin dA → ℤ) (cB : Fin dB → ℤ) (cC : Fin dC → ℤ) (cD : Fin dD → ℤ)
    (cR : Fin dR → ℤ) (h : checkPolyEqMulSubMulZ cA cB cC cD cR = true) :
    intPoly cA * intPoly cB - intPoly cC * intPoly cD = intPoly cR := by
  rw [checkPolyEqMulSubMulZ_def] at h
  ext k
  rw [Polynomial.coeff_sub, coeff_intPoly_mul, coeff_intPoly_mul, coeff_intPoly]
  by_cases hk : k < max (dA + dB) (max (dC + dD) dR) + 1
  · have hchk := ((foldl_and_eq_true _).mp h) ⟨k, hk⟩
    rw [beq_iff_eq] at hchk
    by_cases hkr : k < dR <;> simp only [hkr, ↓reduceDIte] at hchk ⊢ <;> exact_mod_cast hchk
  · have hnotr : ¬ k < dR := by omega
    have h1 : dA + dB ≤ k := by omega
    have h2 : dC + dD ≤ k := by omega
    rw [polyMulCoeffZ_eq_zero_of_le cA cB h1, polyMulCoeffZ_eq_zero_of_le cC cD h2]
    simp [hnotr]

theorem intPoly_mul_eq {dA dB dR : ℕ}
    (cA : Fin dA → ℤ) (cB : Fin dB → ℤ) (cR : Fin dR → ℤ)
    (h : checkPolyEqMulZ cA cB cR = true) :
    intPoly cA * intPoly cB = intPoly cR := by
  rw [checkPolyEqMulZ_def] at h
  ext k
  rw [coeff_intPoly_mul, coeff_intPoly]
  by_cases hk : k < max (dA + dB) dR + 1
  · have hchk := ((foldl_and_eq_true _).mp h) ⟨k, hk⟩
    rw [beq_iff_eq] at hchk
    by_cases hkr : k < dR <;> simp only [hkr, ↓reduceDIte] at hchk ⊢ <;> exact_mod_cast hchk
  · have hnotr : ¬ k < dR := by omega
    have h1 : dA + dB ≤ k := by omega
    rw [polyMulCoeffZ_eq_zero_of_le cA cB h1]
    simp [hnotr]

/-- Positivity of `Re(p(jω) * conj(q(jω)))` for all `ω : ℝ` from `checkEvenRePosZ c d = true`. -/
theorem re_intPoly_mul_conj_eval_imag_pos {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (c : Fin d₁ → ℤ) (d : Fin d₂ → ℤ)
    (h : checkEvenRePosZ c d = true) (ω : ℝ) :
    0 < (((intPoly c).map Complex.ofRealHom).eval (Complex.I * ω) *
      star (((intPoly d).map Complex.ofRealHom).eval (Complex.I * ω))).re := by
  rw [checkEvenRePosZ_def, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨h0, hnn⟩
  rw [re_poly_mul_conj_eval_imag_eq (intPoly c) (intPoly d) ω]
  set M : ℕ := ((intPoly c).natDegree + (intPoly d).natDegree) / 2
  have hM_le : M + 1 ≤ (d₁ + d₂) / 2 + 1 := by
    have hc := natDegree_intPoly_lt hd₁ c
    have hd := natDegree_intPoly_lt hd₂ d
    omega
  have hterm_nn : ∀ m ∈ Finset.range (M + 1),
      0 ≤ evenReProdCoeff (intPoly c) (intPoly d) m * ω ^ (2 * m) := fun m hm ↦ by
    have hm_lt : m < (d₁ + d₂) / 2 + 1 := lt_of_lt_of_le (Finset.mem_range.mp hm) hM_le
    have hz : 0 ≤ intEvenReProdCoeff c d m :=
      decide_eq_true_eq.mp (((foldl_and_eq_true _).mp hnn) ⟨m, hm_lt⟩)
    rw [evenReProdCoeff_intPoly]
    exact mul_nonneg (by exact_mod_cast hz) (by rw [pow_mul]; exact pow_nonneg (sq_nonneg ω) m)
  have h0_pos : 0 < evenReProdCoeff (intPoly c) (intPoly d) 0 * ω ^ (2 * 0) := by
    rw [evenReProdCoeff_intPoly, mul_zero, pow_zero, mul_one]
    exact Int.cast_pos.mpr h0
  exact lt_of_lt_of_le h0_pos
    (Finset.single_le_sum hterm_nn (Finset.mem_range.mpr (Nat.zero_lt_succ M)))

/-- Nonvanishing of `(intPoly c).map Complex.ofRealHom` on the imaginary axis `I * ω` from
`checkEvenRePosZ c c = true`. -/
theorem eval_imag_intPoly_ne_zero {d : ℕ} (hd : 0 < d) (c : Fin d → ℤ)
    (h : checkEvenRePosZ c c = true) (ω : ℝ) :
    ((intPoly c).map Complex.ofRealHom).eval (Complex.I * ω) ≠ 0 := by
  intro h0
  have hpos := re_intPoly_mul_conj_eval_imag_pos hd hd c c h ω
  rw [h0, zero_mul, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- SISO transfer-matrix rational factorization `transferMatrix (matScaled kM M_z) ... 0 0 =
(C kM * intPoly cN) / (C (kB * kC) * intPoly cD)` checked purely over `ℤ`. -/
theorem transferMatrix_siso_eq_div_of_intPoly {N dD dN dQ : ℕ}
    {kM kB kC : ℤ} (hkM : kM ≠ 0) (hkB : kB ≠ 0) (hkC : kC ≠ 0)
    (M_z : Matrix (Fin N) (Fin N) ℤ) (B_z : Matrix (Fin N) (Fin 1) ℤ)
    (C_z : Matrix (Fin 1) (Fin N) ℤ) (cD : Fin dD → ℤ) (cN : Fin dN → ℤ)
    (Q_z : Matrix (Fin N) (Fin 1) (Fin dQ → ℤ))
    (hD0 : intPoly cD ≠ 0)
    (hcert : checkCharmatrixQZ kM M_z B_z C_z cD cN Q_z = true) :
    transferMatrix (matScaled kM M_z) (matScaled kB B_z) (matScaled kC C_z) 0 0 =
      algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.C (kM : ℝ) * intPoly cN) /
        algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.C ((kB * kC : ℤ) : ℝ) * intPoly cD) := by
  rw [checkCharmatrixQZ_def, Bool.and_eq_true] at hcert
  rcases hcert with ⟨hQ_b, hN_b⟩
  let L_poly : Matrix (Fin N) (Fin N) ℝ[X] :=
    (Polynomial.C (kM : ℝ) * Polynomial.X) • 1 - M_z.map (Polynomial.C ∘ (algebraMap ℤ ℝ))
  let Q_poly : Matrix (Fin N) (Fin 1) ℝ[X] := Matrix.of fun i j ↦ intPoly (Q_z i j)
  have hQ_poly : L_poly * Q_poly =
      (B_z.map (Polynomial.C ∘ (algebraMap ℤ ℝ))) *
        Matrix.of (fun _ _ : Fin 1 ↦ intPoly cD) := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Fin.eq_zero j]
    ext k
    have hcoeff_lhs : ((L_poly * Q_poly : Matrix (Fin N) (Fin 1) ℝ[X]) i 0).coeff k =
        (if hk : 0 < k ∧ k - 1 < dQ then ((kM * Q_z i 0 ⟨k - 1, hk.2⟩ : ℤ) : ℝ) else 0) -
          ∑ u : Fin N, (M_z i u : ℝ) *
            (if hu : k < dQ then (Q_z u 0 ⟨k, hu⟩ : ℝ) else 0) := by
      have hsub : ((L_poly * Q_poly : Matrix (Fin N) (Fin 1) ℝ[X]) i 0) =
          Polynomial.C (kM : ℝ) * (Polynomial.X * intPoly (Q_z i 0)) -
            ∑ u : Fin N, Polynomial.C (M_z i u : ℝ) * intPoly (Q_z u 0) := by
        dsimp only [L_poly]
        rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.smul_apply,
          smul_eq_mul, mul_assoc, Matrix.mul_apply]
        simp [Q_poly]
      rw [hsub, Polynomial.coeff_sub]
      congr 1
      · rw [Polynomial.coeff_C_mul]
        rcases k with _ | k'
        · simp
        · rw [Polynomial.coeff_X_mul, coeff_intPoly]
          simp only [Nat.zero_lt_succ, Nat.succ_sub_one, true_and]
          split_ifs with hk' <;> push_cast <;> ring
      · change (Polynomial.lcoeff ℝ k) (∑ u : Fin N, _) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        change (Polynomial.C (M_z i u : ℝ) * intPoly (Q_z u 0)).coeff k = _
        rw [Polynomial.coeff_C_mul, coeff_intPoly]
    have hcoeff_rhs : (((B_z.map (Polynomial.C ∘ (algebraMap ℤ ℝ)) *
          Matrix.of (fun _ _ : Fin 1 ↦ intPoly cD)) :
            Matrix (Fin N) (Fin 1) ℝ[X]) i 0).coeff k =
        (B_z i 0 : ℝ) * (if hk : k < dD then (cD ⟨k, hk⟩ : ℝ) else 0) := by
      rw [Matrix.mul_apply, Fintype.sum_unique]
      simp only [Matrix.map_apply, Function.comp_apply, eq_intCast, Matrix.of_apply,
        Fin.default_eq_zero, Polynomial.coeff_C_mul, coeff_intPoly]
    rw [hcoeff_lhs, hcoeff_rhs]
    by_cases hk : k < max (dQ + 1) dD
    · have hik_b := ((foldl_and_eq_true _).mp (((foldl_and_eq_true _).mp hQ_b) i)) ⟨k, hk⟩
      rw [beq_iff_eq] at hik_b
      have hcast : (((if hk' : 0 < k ∧ k - 1 < dQ then kM * Q_z i 0 ⟨k - 1, hk'.2⟩ else 0) -
            foldSum fun j ↦ M_z i j *
              (if hkq : k < dQ then Q_z j 0 ⟨k, hkq⟩ else 0) : ℤ) : ℝ) =
          ((B_z i 0 * (if hkd : k < dD then cD ⟨k, hkd⟩ else 0) : ℤ) : ℝ) := by
        exact_mod_cast hik_b
      rw [← sum_univ_eq_foldSum, Int.cast_sub, Int.cast_sum] at hcast
      push_cast at hcast
      convert hcast using 2 <;> split_ifs <;> simp_all
    · have hk1 : ¬ (0 < k ∧ k - 1 < dQ) := fun h ↦ hk (by omega)
      have hk2 : ¬ k < dQ := fun h ↦ hk (by omega)
      have hk3 : ¬ k < dD := fun h ↦ hk (by omega)
      simp [hk1, hk2, hk3]
  have hN_poly : ((C_z.map (Polynomial.C ∘ (algebraMap ℤ ℝ))) * Q_poly) 0 0 = intPoly cN := by
    ext k
    have hcoeff_lhs : ((C_z.map (Polynomial.C ∘ (algebraMap ℤ ℝ)) * Q_poly) 0 0).coeff k =
        ∑ u : Fin N, (C_z 0 u : ℝ) *
          (if hu : k < dQ then (Q_z u 0 ⟨k, hu⟩ : ℝ) else 0) := by
      rw [Matrix.mul_apply]
      change (Polynomial.lcoeff ℝ k) (∑ u : Fin N, _) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      change (Polynomial.C (C_z 0 u : ℝ) * intPoly (Q_z u 0)).coeff k = _
      simp [coeff_intPoly]
    rw [hcoeff_lhs, coeff_intPoly]
    by_cases hk : k < max dN dQ
    · have hk_b := ((foldl_and_eq_true _).mp hN_b) ⟨k, hk⟩
      rw [beq_iff_eq] at hk_b
      have hcast : ((foldSum fun j ↦
            C_z 0 j * (if hkq : k < dQ then Q_z j 0 ⟨k, hkq⟩ else 0) : ℤ) : ℝ) =
          ((if hkn : k < dN then cN ⟨k, hkn⟩ else 0 : ℤ) : ℝ) := by exact_mod_cast hk_b
      rw [← sum_univ_eq_foldSum, Int.cast_sum] at hcast
      push_cast at hcast
      convert hcast using 1 <;> split_ifs <;> simp_all
    · have hk2 : ¬ k < dQ := fun h ↦ hk (by omega)
      have hk3 : ¬ k < dN := fun h ↦ hk (by omega)
      simp [hk2, hk3]
  set φ : ℝ[X] →+* RatFunc ℝ := algebraMap ℝ[X] (RatFunc ℝ)
  set M_r : Matrix (Fin N) (Fin N) ℝ := matScaled kM M_z
  set B_r : Matrix (Fin N) (Fin 1) ℝ := matScaled kB B_z
  set C_r : Matrix (Fin 1) (Fin N) ℝ := matScaled kC C_z
  set P_rf : Matrix (Fin N) (Fin N) (RatFunc ℝ) :=
    (RatFunc.X : RatFunc ℝ) • (1 : Matrix (Fin N) (Fin N) (RatFunc ℝ)) -
      M_r.map (algebraMap ℝ (RatFunc ℝ))
  have hP_u : IsUnit P_rf :=
    (Matrix.isUnit_iff_isUnit_det P_rf).mpr (isUnit_X_smul_one_sub_det M_r)
  have hP_inv : P_rf⁻¹ * P_rf = 1 :=
    Matrix.nonsing_inv_mul P_rf ((Matrix.isUnit_iff_isUnit_det P_rf).mp hP_u)
  have hkMr_rf : (kM : RatFunc ℝ) ≠ 0 := by exact_mod_cast hkM
  have hkBr_rf : (kB : RatFunc ℝ) ≠ 0 := by exact_mod_cast hkB
  have hkCr_rf : (kC : RatFunc ℝ) ≠ 0 := by exact_mod_cast hkC
  have hC_int (z : ℤ) : φ (Polynomial.C (z : ℝ)) = (z : RatFunc ℝ) := by
    rw [map_intCast (Polynomial.C : ℝ →+* ℝ[X]), map_intCast]
  have hφ_X : φ Polynomial.X = RatFunc.X := by simp [φ]
  have hQ_rf : P_rf * Q_poly.map φ =
      ((kM : RatFunc ℝ)⁻¹ • (B_z.map (algebraMap ℤ (RatFunc ℝ)))) *
        Matrix.of (fun _ _ : Fin 1 ↦ φ (intPoly cD)) := by
    have hm := congrArg (Matrix.map · φ) hQ_poly
    have hmap_mul {a b c : ℕ} (U : Matrix (Fin a) (Fin b) ℝ[X])
        (V : Matrix (Fin b) (Fin c) ℝ[X]) :
        (U * V).map φ = U.map φ * V.map φ := by
      ext x y; simp [Matrix.mul_apply, map_sum, map_mul]
    rw [hmap_mul, hmap_mul] at hm
    have hscale_P : P_rf = (kM : RatFunc ℝ)⁻¹ • (L_poly.map φ) := by
      refine Matrix.ext fun i j ↦ ?_
      by_cases hij : i = j
      · subst hij
        simp [P_rf, M_r, matScaled_def, L_poly, hφ_X]
        field_simp [hkMr_rf]
      · simp [P_rf, M_r, matScaled_def, L_poly, hij]
    have hB_eq : (B_z.map (Polynomial.C ∘ (algebraMap ℤ ℝ))).map φ =
        B_z.map (algebraMap ℤ (RatFunc ℝ)) := by
      ext i j; simp
    have hD_eq : (Matrix.of (fun _ _ : Fin 1 ↦ intPoly cD)).map φ =
        Matrix.of (fun _ _ : Fin 1 ↦ φ (intPoly cD)) := rfl
    rw [hscale_P, Matrix.smul_mul, hm, hB_eq, hD_eq, Matrix.smul_mul]
  have hQ_sol : Q_poly.map φ =
      P_rf⁻¹ * ((kM : RatFunc ℝ)⁻¹ • (B_z.map (algebraMap ℤ (RatFunc ℝ)))) *
        Matrix.of (fun _ _ : Fin 1 ↦ φ (intPoly cD)) := by
    calc Q_poly.map φ = (P_rf⁻¹ * P_rf) * Q_poly.map φ := by rw [hP_inv, Matrix.one_mul]
      _ = P_rf⁻¹ * (P_rf * Q_poly.map φ) := Matrix.mul_assoc _ _ _
      _ = _ := by rw [hQ_rf, ← Matrix.mul_assoc]
  have hN_rf : (C_z.map (algebraMap ℤ (RatFunc ℝ)) * Q_poly.map φ) 0 0 = φ (intPoly cN) := by
    have hm := congrArg φ hN_poly
    have hC_eq : (C_z.map (Polynomial.C ∘ (algebraMap ℤ ℝ))).map φ =
        C_z.map (algebraMap ℤ (RatFunc ℝ)) := by
      ext i j; simp
    rw [← hC_eq]
    have hmul : ((C_z.map (Polynomial.C ∘ (algebraMap ℤ ℝ))).map φ * Q_poly.map φ) 0 0 =
        φ (((C_z.map (Polynomial.C ∘ (algebraMap ℤ ℝ))) * Q_poly) 0 0) := by
      simp [Matrix.mul_apply, map_sum, map_mul]
    rw [hmul, hm]
  rw [hQ_sol] at hN_rf
  have htr_scale : transferMatrix M_r B_r C_r 0 0 =
      ((kC : RatFunc ℝ)⁻¹ * (kB : RatFunc ℝ)⁻¹) *
        ((C_z.map (algebraMap ℤ (RatFunc ℝ)) *
          (P_rf⁻¹ * B_z.map (algebraMap ℤ (RatFunc ℝ)))) 0 0) := by
    have hB_map : B_r.map (algebraMap ℝ (RatFunc ℝ)) =
        (kB : RatFunc ℝ)⁻¹ • B_z.map (algebraMap ℤ (RatFunc ℝ)) := by
      refine Matrix.ext fun i j ↦ ?_
      simp [B_r, matScaled_def]
    have hC_map : C_r.map (algebraMap ℝ (RatFunc ℝ)) =
        (kC : RatFunc ℝ)⁻¹ • C_z.map (algebraMap ℤ (RatFunc ℝ)) := by
      refine Matrix.ext fun i j ↦ ?_
      simp [C_r, matScaled_def]
    rw [transferMatrix_def, hB_map, hC_map, Matrix.mul_assoc, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, mul_comm (kB : RatFunc ℝ)⁻¹]
  have hD_rf : φ (intPoly cD) ≠ 0 := RatFunc.algebraMap_ne_zero hD0
  have hN_simp : ((C_z.map (algebraMap ℤ (RatFunc ℝ)) *
      (P_rf⁻¹ * B_z.map (algebraMap ℤ (RatFunc ℝ)))) 0 0) * φ (intPoly cD) =
      (kM : RatFunc ℝ) * φ (intPoly cN) := by
    have hD_mul (X : Matrix (Fin 1) (Fin 1) (RatFunc ℝ)) :
        (X * Matrix.of (fun _ _ : Fin 1 ↦ φ (intPoly cD))) 0 0 = X 0 0 * φ (intPoly cD) := by
      rw [Matrix.mul_apply, Fintype.sum_unique, Fin.default_eq_zero, Matrix.of_apply]
    have h1 : (kM : RatFunc ℝ)⁻¹ *
        (((C_z.map (algebraMap ℤ (RatFunc ℝ)) *
          (P_rf⁻¹ * B_z.map (algebraMap ℤ (RatFunc ℝ)))) 0 0) * φ (intPoly cD)) =
        φ (intPoly cN) := by
      rw [← hD_mul, Matrix.mul_assoc, ← smul_eq_mul, ← Matrix.smul_apply,
        ← Matrix.mul_smul, ← Matrix.smul_mul, ← Matrix.mul_smul]
      exact hN_rf
    calc _ = (kM : RatFunc ℝ) * ((kM : RatFunc ℝ)⁻¹ * _) := by
            rw [← mul_assoc, mul_inv_cancel₀ hkMr_rf, one_mul]
      _ = (kM : RatFunc ℝ) * φ (intPoly cN) := by rw [h1]
  have hnum_eq : φ (Polynomial.C (kM : ℝ) * intPoly cN) =
      (kM : RatFunc ℝ) * φ (intPoly cN) := by
    rw [map_mul, hC_int kM]
  have hden_eq : φ (Polynomial.C ((kB * kC : ℤ) : ℝ) * intPoly cD) =
      ((kB : RatFunc ℝ) * (kC : RatFunc ℝ)) * φ (intPoly cD) := by
    rw [map_mul, hC_int (kB * kC), Int.cast_mul]
  rw [htr_scale, hnum_eq, hden_eq]
  have hden_ne : ((kB : RatFunc ℝ) * (kC : RatFunc ℝ)) * φ (intPoly cD) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hkBr_rf hkCr_rf) hD_rf
  rw [eq_div_iff hden_ne]
  calc (((kC : RatFunc ℝ)⁻¹ * (kB : RatFunc ℝ)⁻¹) *
        (C_z.map (algebraMap ℤ (RatFunc ℝ)) *
          (P_rf⁻¹ * B_z.map (algebraMap ℤ (RatFunc ℝ)))) 0 0) *
        (((kB : RatFunc ℝ) * (kC : RatFunc ℝ)) * φ (intPoly cD))
      = ((kC : RatFunc ℝ)⁻¹ * (kC : RatFunc ℝ)) * ((kB : RatFunc ℝ)⁻¹ * (kB : RatFunc ℝ)) *
          (((C_z.map (algebraMap ℤ (RatFunc ℝ)) *
            (P_rf⁻¹ * B_z.map (algebraMap ℤ (RatFunc ℝ)))) 0 0) * φ (intPoly cD)) := by ring
    _ = (kM : RatFunc ℝ) * φ (intPoly cN) := by
        rw [inv_mul_cancel₀ hkCr_rf, inv_mul_cancel₀ hkBr_rf, one_mul, one_mul, hN_simp]

private lemma isProperEntry_algebraMap_div {N D : ℝ[X]} (hD0 : D ≠ 0)
    (hdeg : N.degree ≤ D.degree) :
    IsProperEntry (algebraMap ℝ[X] (RatFunc ℝ) N / algebraMap ℝ[X] (RatFunc ℝ) D) := by
  set f := algebraMap ℝ[X] (RatFunc ℝ) N / algebraMap ℝ[X] (RatFunc ℝ) D
  rw [isProperEntry_iff_degree_le]
  by_cases hN0 : N = 0
  · simp [f, hN0]
  · have hm : f.num * D = N * f.denom := (RatFunc.num_mul_eq_mul_denom_iff hD0).mpr rfl
    have hf0 : f ≠ 0 :=
      div_ne_zero (RatFunc.algebraMap_ne_zero hN0) (RatFunc.algebraMap_ne_zero hD0)
    have hfnum0 : f.num ≠ 0 := RatFunc.num_ne_zero hf0
    have hdm := congrArg Polynomial.degree hm
    rw [Polynomial.degree_mul, Polynomial.degree_mul, Polynomial.degree_eq_natDegree hfnum0,
      Polynomial.degree_eq_natDegree hD0, Polynomial.degree_eq_natDegree hN0,
      Polynomial.degree_eq_natDegree f.denom_ne_zero] at hdm
    rw [Polynomial.degree_eq_natDegree hN0, Polynomial.degree_eq_natDegree hD0] at hdeg
    rw [Polynomial.degree_eq_natDegree hfnum0, Polynomial.degree_eq_natDegree f.denom_ne_zero]
    norm_cast at hdm hdeg ⊢
    omega

theorem hasNoImagPole_siso_of_rat_div {p m : Type*} [Unique p] [Unique m]
    {F : Matrix p m (RatFunc ℝ)} {N D : ℝ[X]} (hD0 : D ≠ 0)
    (hF : F default default = algebraMap ℝ[X] (RatFunc ℝ) N / algebraMap ℝ[X] (RatFunc ℝ) D)
    (hD_im : ∀ ω : ℝ, (D.map Complex.ofRealHom).eval (Complex.I * ω) ≠ 0) :
    HasNoImagPole F := fun i j ω ↦ by
  rw [Unique.eq_default i, Unique.eq_default j]
  have hdvd : (F default default).denom ∣ D := by
    rw [hF]; exact (RatFunc.denom_dvd hD0).2 ⟨N, rfl⟩
  exact evalEntry_denom_dvd hdvd (hD_im ω)

theorem memRLInf_siso_of_rat_div {p m : Type*} [Unique p] [Unique m]
    {F : Matrix p m (RatFunc ℝ)} {N D : ℝ[X]} (hD0 : D ≠ 0)
    (hF : F default default = algebraMap ℝ[X] (RatFunc ℝ) N / algebraMap ℝ[X] (RatFunc ℝ) D)
    (hdeg : N.degree ≤ D.degree)
    (hD_im : ∀ ω : ℝ, (D.map Complex.ofRealHom).eval (Complex.I * ω) ≠ 0) :
    MemRLInf F := by
  refine ⟨fun i j ↦ ?_, hasNoImagPole_siso_of_rat_div hD0 hF hD_im⟩
  rw [Unique.eq_default i, Unique.eq_default j, hF]
  exact isProperEntry_algebraMap_div hD0 hdeg

theorem memRHInf_siso_of_rat_div_isHurwitz {p m : Type*} [Unique p] [Unique m]
    {F : Matrix p m (RatFunc ℝ)} {N D : ℝ[X]} {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsHurwitzStable)
    (hF : F default default = algebraMap ℝ[X] (RatFunc ℝ) N / algebraMap ℝ[X] (RatFunc ℝ) D)
    (hdeg : N.degree ≤ D.degree) (hdvd : D ∣ M.charpoly) :
    MemRHInf F := by
  have hD0 : D ≠ 0 := fun h0 ↦ M.charpoly_monic.ne_zero (zero_dvd_iff.mp (h0 ▸ hdvd))
  refine ⟨fun i j ↦ ?_, fun i j s hs ↦ ?_⟩
  · rw [Unique.eq_default i, Unique.eq_default j, hF]
    exact isProperEntry_algebraMap_div hD0 hdeg
  · rw [Unique.eq_default i, Unique.eq_default j]
    have hFd : (F default default).denom ∣ M.charpoly :=
      ((RatFunc.denom_dvd hD0).2 ⟨N, hF⟩).trans hdvd
    exact evalEntry_denom_dvd hFd fun hev ↦ by
      have haev : Polynomial.aeval s M.charpoly = 0 := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]; exact hev
      linarith [Matrix.isHurwitzStable_iff.mp hM s haev]

private lemma evenReProdCoeff_eq_zero_of_gt {p q : ℝ[X]} {m : ℕ}
    (hm : (p.natDegree + q.natDegree) / 2 < m) :
    evenReProdCoeff p q m = 0 := by
  rw [evenReProdCoeff_def]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  by_cases ha : p.natDegree < a
  · simp [Polynomial.coeff_eq_zero_of_natDegree_lt ha]
  · have hb : q.natDegree < 2 * m - a := by omega
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt hb]

private lemma sum_range_evenReProdCoeff_eq (p q : ℝ[X]) {M : ℕ}
    (hM : (p.natDegree + q.natDegree) / 2 ≤ M) (ω : ℝ) :
    (∑ k ∈ Finset.range ((p.natDegree + q.natDegree) / 2 + 1),
        evenReProdCoeff p q k * ω ^ (2 * k)) =
      ∑ k ∈ Finset.range (M + 1), evenReProdCoeff p q k * ω ^ (2 * k) := by
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hM)) fun k _ hkn ↦ ?_
  simp only [Finset.mem_range, not_lt] at hkn
  rw [evenReProdCoeff_eq_zero_of_gt hkn, zero_mul]

/-- Computable `L_∞` norm upper bound `lInfNorm F ≤ C` on a SISO transfer matrix
`F = intPoly cN / intPoly cD` via `checkEvenReBoundZ`. -/
theorem lInfNorm_siso_le_of_intPoly {p m : Type*} [Fintype p] [Unique p]
    [Fintype m] [DecidableEq m] [Unique m]
    {F : Matrix p m (RatFunc ℝ)} {dD dN : ℕ} (hdD : 0 < dD) (hdN : 0 < dN)
    (cD : Fin dD → ℤ) (cN : Fin dN → ℤ)
    (hF : F default default =
      algebraMap ℝ[X] (RatFunc ℝ) (intPoly cN) / algebraMap ℝ[X] (RatFunc ℝ) (intPoly cD))
    (hD_im : ∀ ω : ℝ, ((intPoly cD).map Complex.ofRealHom).eval (Complex.I * ω) ≠ 0)
    {K_num K_den : ℤ} (hKden : 0 < K_den) {C : ℝ} (hC : 0 ≤ C)
    (hC_sq : (K_num : ℝ) ≤ (K_den : ℝ) * C ^ 2)
    (hcert : checkEvenReBoundZ K_num K_den cD cN = true) :
    lInfNorm F ≤ C := by
  rw [lInfNorm_def]
  refine ciSup_le fun ω ↦ ?_
  rw [siso_matrixOpNorm_eq_norm, evalTransfer_apply, Unique.eq_default (default : p),
    Unique.eq_default (default : m), hF, evalEntry_algebraMap_div (hD_im ω)]
  set zD : ℂ := ((intPoly cD).map Complex.ofRealHom).eval (Complex.I * ω)
  set zN : ℂ := ((intPoly cN).map Complex.ofRealHom).eval (Complex.I * ω)
  have hzD_ne : zD ≠ 0 := hD_im ω
  have hzD_sq : (zD * star zD).re = ‖zD‖ ^ 2 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hzN_sq : (zN * star zN).re = ‖zN‖ ^ 2 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hdiff_nn : 0 ≤ (K_num : ℝ) * ‖zD‖ ^ 2 - (K_den : ℝ) * ‖zN‖ ^ 2 := by
    rw [← hzD_sq, ← hzN_sq, re_poly_mul_conj_eval_imag_eq (intPoly cD) (intPoly cD) ω,
      re_poly_mul_conj_eval_imag_eq (intPoly cN) (intPoly cN) ω]
    set M := max dD dN
    have hMD : ((intPoly cD).natDegree + (intPoly cD).natDegree) / 2 ≤ M := by
      have h1 := natDegree_intPoly_lt hdD cD
      omega
    have hMN : ((intPoly cN).natDegree + (intPoly cN).natDegree) / 2 ≤ M := by
      have h2 := natDegree_intPoly_lt hdN cN
      omega
    rw [sum_range_evenReProdCoeff_eq (intPoly cD) (intPoly cD) hMD ω,
      sum_range_evenReProdCoeff_eq (intPoly cN) (intPoly cN) hMN ω,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun m hm ↦ ?_
    have hm_lt : m < max dD dN + 1 := Finset.mem_range.mp hm
    have hchk : 0 ≤ K_num * intEvenReProdCoeff cD cD m - K_den * intEvenReProdCoeff cN cN m := by
      rw [checkEvenReBoundZ_def] at hcert
      exact decide_eq_true_eq.mp (((foldl_and_eq_true _).mp hcert) ⟨m, hm_lt⟩)
    rw [evenReProdCoeff_intPoly, evenReProdCoeff_intPoly]
    have hpow : 0 ≤ ω ^ (2 * m) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg ω) m
    have hr : 0 ≤ ((K_num : ℝ) * (intEvenReProdCoeff cD cD m : ℝ) -
        (K_den : ℝ) * (intEvenReProdCoeff cN cN m : ℝ)) * ω ^ (2 * m) :=
      mul_nonneg (by exact_mod_cast hchk) hpow
    linarith
  have hKden_pos : (0 : ℝ) < (K_den : ℝ) := Int.cast_pos.mpr hKden
  have hnorm_sq : ‖zN / zD‖ ^ 2 ≤ C ^ 2 := by
    rw [norm_div, div_pow, div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hzD_ne))]
    have h1 : (K_den : ℝ) * ‖zN‖ ^ 2 ≤ (K_num : ℝ) * ‖zD‖ ^ 2 := sub_nonneg.mp hdiff_nn
    have h2 : (K_num : ℝ) * ‖zD‖ ^ 2 ≤ ((K_den : ℝ) * C ^ 2) * ‖zD‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hC_sq (sq_nonneg ‖zD‖)
    exact le_of_mul_le_mul_left (by linarith) hKden_pos
  calc ‖zN / zD‖ = Real.sqrt (‖zN / zD‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (C ^ 2) := Real.sqrt_le_sqrt hnorm_sq
    _ = C := Real.sqrt_sq hC

/-- Lower bound on `lInfNorm F` for SISO `F ∈ RL_∞` by evaluating `F(j ω₀)` at any `ω₀ : ℝ`. -/
theorem le_lInfNorm_siso_eval_imag {p m : Type*} [Fintype p] [Unique p]
    [Fintype m] [DecidableEq m] [Unique m]
    {F : Matrix p m (RatFunc ℝ)} (hF : MemRLInf F) (ω₀ : ℝ) :
    ‖evalEntry (F default default) (Complex.I * ω₀)‖ ≤ lInfNorm F := by
  rw [← evalTransfer_apply F (Complex.I * ω₀) default default, ← siso_matrixOpNorm_eq_norm,
    lInfNorm_def]
  exact le_ciSup (bddAbove_lInfNorm_of_memRLInf hF) ω₀

end PolynomialCertificates

end Papers.arxiv_2211_16291

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bharat Kumar, Deepmala, A. Dutta, A. K.
   Das, "Error Bound for the Linear Complementarity Problem using Plus Function",
   arXiv:2209.00377, https://arxiv.org/abs/2209.00377. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_00377.PlusResidual
public import Papers.arxiv_2209_00377.SpectralBounds

/-!
# Diagonal P-Matrix Error Bounds and Section 4 Numerical Example

This module formalizes the specialized absolute and relative error bounds for diagonal P-matrices
(Theorems 3.4 and 3.5) and the `3 × 3` P-matrix numerical example from Section 4 of Kumar,
Deepmala, Dutta, and Das (`arXiv:2209.00377`).

## Main declarations

- `Papers.arxiv_2209_00377.pMatrixConstant_eq_inf_diag_of_isDiag`: `β(A) = min_i A_{ii}` for a
  diagonal P-matrix `A`.
- `Papers.arxiv_2209_00377.minPrincipalEigenvalue_eq_inf_diag_of_isDiag`: `σ(A) = min_i A_{ii}`
  for a diagonal P-matrix `A`.
- `Papers.arxiv_2209_00377.pMatrixConstant_inv_eq_inv_sup_diag_of_isDiag`:
  `β(A⁻¹) = (max_i A_{ii})⁻¹` for a diagonal P-matrix `A`.
- `Papers.arxiv_2209_00377.diagonal_plus_residual_error_bound`: Theorem 3.4 (Section 3,
  `main.tex:472-513`), two-sided absolute error bound for a diagonal P-matrix.
- `Papers.arxiv_2209_00377.diagonal_plus_residual_relative_error_bound`: Theorem 3.5
  (Section 3, `main.tex:514-533`), two-sided relative error bound for a diagonal P-matrix when
  `(-q)_+ ≠ 0`.
- `Papers.arxiv_2209_00377.exampleMatrixA`: the `3 × 3` P-matrix from Section 4
  (`main.tex:535-539`), together with `exampleMatrixA_isPMatrix`, `exampleMatrixA_linftyOpNorm`,
  `exampleMatrixA_nondiagonalOffDiagMax`, `exampleMatrixA_minPrincipalEigenvalue_bounds`, and
  `exampleMatrixA_plus_residual_error_bound`.
-/

public section

open Matrix Complementarity Polynomial
open scoped NNReal

namespace Papers.arxiv_2209_00377

/-! ### 1. Diagonal P-matrix constants and Theorems 3.4 & 3.5 -/

section DiagonalPMatrix

private lemma eq_diagonal_of_isDiag {ι : Type*} [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hdiag : ∀ i j : ι, i ≠ j → A i j = 0) :
    A = diagonal (fun i ↦ A i i) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, hdiag i j hij]

/-- For a diagonal P-matrix `A`, `β(A) = min_i A_{ii}` (`main.tex:486-503`). -/
theorem pMatrixConstant_eq_inf_diag_of_isDiag {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hdiag : ∀ i j : ι, i ≠ j → A i j = 0) (hA : A.IsPMatrix) :
    A.pMatrixConstant = Finset.univ.inf' Finset.univ_nonempty (fun i ↦ A i i) := by
  rw [eq_diagonal_of_isDiag hdiag]
  exact (pMatrixConstant_diagonal fun i ↦ hA.diag_pos i).trans (by simp)

/-- For a diagonal P-matrix `A`, `σ(A) = min_i A_{ii}` (`main.tex:492-495`). -/
theorem minPrincipalEigenvalue_eq_inf_diag_of_isDiag {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} (hdiag : ∀ i j : ι, i ≠ j → A i j = 0) (hA : A.IsPMatrix) :
    minPrincipalEigenvalue A = Finset.univ.inf' Finset.univ_nonempty (fun i ↦ A i i) := by
  apply le_antisymm
  · rw [minPrincipalEigenvalue_def, Finset.inf'_le_iff]
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i ↦ A i i)
    exact ⟨A i₀ i₀, diag_mem_principalSubmatrixRealEigenvalues A i₀, hi₀.ge⟩
  · exact (pMatrixConstant_eq_inf_diag_of_isDiag hdiag hA) ▸
      pMatrixConstant_le_minPrincipalEigenvalue hA

/-- For a diagonal P-matrix `A`, `β(A⁻¹) = (max_i A_{ii})⁻¹` (`main.tex:525`). -/
theorem pMatrixConstant_inv_eq_inv_sup_diag_of_isDiag {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} (hdiag : ∀ i j : ι, i ≠ j → A i j = 0) (hA : A.IsPMatrix) :
    A⁻¹.pMatrixConstant = (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ A i i))⁻¹ := by
  rw [eq_diagonal_of_isDiag hdiag]
  exact (pMatrixConstant_inv_diagonal fun i ↦ hA.diag_pos i).trans (by simp)

/-- Two-sided plus-residual absolute error bound for a diagonal P-matrix `A` (`main.tex:472-513`):
`(1 + ‖A‖_∞)⁻¹ * ‖p(w)‖ ≤ ‖z - w‖ ≤ ((1 + ‖A‖_∞) / min_i A_{ii}) * ‖p(w)‖`. -/
theorem diagonal_plus_residual_error_bound {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hdiag : ∀ i j : ι, i ≠ j → A i j = 0) (hA : A.IsPMatrix)
    {q z : ι → ℝ} (hz : IsLCPSolution A q z) (w : ι → ℝ) :
    (1 + A.linftyOpNorm)⁻¹ * ‖lcpPlusResidual A q w‖ ≤ ‖z - w‖ ∧
      ‖z - w‖ ≤ ((1 + A.linftyOpNorm) /
        Finset.univ.inf' Finset.univ_nonempty (fun i ↦ A i i)) * ‖lcpPlusResidual A q w‖ := by
  have h := plus_residual_error_bound hA hz w
  rw [pMatrixConstant_eq_inf_diag_of_isDiag hdiag hA] at h
  simpa only [one_div] using h

/-- Two-sided plus-residual relative error bound for a diagonal P-matrix `A` when `(-q)_+ ≠ 0`
(`main.tex:514-533`):
`(min_i A_{ii} / (1 + ‖A‖_∞)) * (‖p(w)‖ / ‖(-q)_+‖) ≤ ‖z - w‖ / ‖z‖ ≤
 ((1 + ‖A‖_∞) / ((max_i A_{ii})⁻¹ * min_i A_{ii})) * (‖p(w)‖ / ‖(-q)_+‖)`. -/
theorem diagonal_plus_residual_relative_error_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} (hdiag : ∀ i j : ι, i ≠ j → A i j = 0) (hA : A.IsPMatrix)
    {q z : ι → ℝ} (hz : IsLCPSolution A q z) (hq : plusVec (-q) ≠ 0) (w : ι → ℝ) :
    (Finset.univ.inf' Finset.univ_nonempty (fun i ↦ A i i) / (1 + A.linftyOpNorm)) *
        (‖lcpPlusResidual A q w‖ / ‖plusVec (-q)‖) ≤ ‖z - w‖ / ‖z‖ ∧
      ‖z - w‖ / ‖z‖ ≤ ((1 + A.linftyOpNorm) /
        ((Finset.univ.sup' Finset.univ_nonempty (fun i ↦ A i i))⁻¹ *
          Finset.univ.inf' Finset.univ_nonempty (fun i ↦ A i i))) *
        (‖lcpPlusResidual A q w‖ / ‖plusVec (-q)‖) := by
  have h := plus_residual_relative_error_bound hA hz hq w
  rwa [pMatrixConstant_eq_inf_diag_of_isDiag hdiag hA,
    pMatrixConstant_inv_eq_inv_sup_diag_of_isDiag hdiag hA] at h

end DiagonalPMatrix

/-! ### 2. Section 4 Numerical Example -/

section NumericalExample

/-- The `3 × 3` P-matrix from Section 4 (`main.tex:535-539`). -/
@[expose] def exampleMatrixA : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![4, 1, 2], ![3, 5, -1], ![-1, -2, 7]]

/-- Entry evaluation lemmas for `exampleMatrixA`. -/
@[simp] theorem exampleMatrixA_00 : exampleMatrixA 0 0 = 4 := rfl
@[simp] theorem exampleMatrixA_01 : exampleMatrixA 0 1 = 1 := rfl
@[simp] theorem exampleMatrixA_02 : exampleMatrixA 0 2 = 2 := rfl
@[simp] theorem exampleMatrixA_10 : exampleMatrixA 1 0 = 3 := rfl
@[simp] theorem exampleMatrixA_11 : exampleMatrixA 1 1 = 5 := rfl
@[simp] theorem exampleMatrixA_12 : exampleMatrixA 1 2 = -1 := rfl
@[simp] theorem exampleMatrixA_20 : exampleMatrixA 2 0 = -1 := rfl
@[simp] theorem exampleMatrixA_21 : exampleMatrixA 2 1 = -2 := rfl
@[simp] theorem exampleMatrixA_22 : exampleMatrixA 2 2 = 7 := rfl

private lemma finset_fin3_cases (α : Finset (Fin 3)) :
    α = ∅ ∨ α = {0} ∨ α = {1} ∨ α = {2} ∨
      α = {0, 1} ∨ α = {1, 2} ∨ α = {0, 2} ∨ α = {0, 1, 2} := by
  by_cases h0 : (0 : Fin 3) ∈ α <;> by_cases h1 : (1 : Fin 3) ∈ α <;> by_cases h2 : (2 : Fin 3) ∈ α
  · right; right; right; right; right; right; right
    ext x; fin_cases x <;> simp [h0, h1, h2]
  · right; right; right; right; left
    ext x; fin_cases x <;> simp [h0, h1, h2]
  · right; right; right; right; right; right; left
    ext x; fin_cases x <;> simp [h0, h1, h2]
  · right; left
    ext x; fin_cases x <;> simp [h0, h1, h2]
  · right; right; right; right; right; left
    ext x; fin_cases x <;> simp [h0, h1, h2]
  · right; right; left
    ext x; fin_cases x <;> simp [h0, h1, h2]
  · right; right; right; left
    ext x; fin_cases x <;> simp [h0, h1, h2]
  · left
    ext x; fin_cases x <;> simp [h0, h1, h2]

private lemma exampleMatrixA_det_eq : exampleMatrixA.det = 110 := by
  rw [Matrix.det_fin_three]
  norm_num

/-- `exampleMatrixA` is a P-matrix (`main.tex:539`), with positive principal minors `4, 5, 7`,
`17, 33, 30`, and `110`. -/
theorem exampleMatrixA_isPMatrix : exampleMatrixA.IsPMatrix := by
  rw [isPMatrix_iff]
  intro α hα
  rcases finset_fin3_cases α with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp at hα
  · -- {0}: det = 4
    rw [principalMinor_def, Matrix.det_unique]
    norm_num
  · -- {1}: det = 5
    rw [principalMinor_def, Matrix.det_unique]
    norm_num
  · -- {2}: det = 7
    rw [principalMinor_def, Matrix.det_unique]
    norm_num
  · -- {0, 1}: det = 17
    rw [principalMinor_def]
    let e : ({0, 1} : Finset (Fin 3)) ≃ Fin 2 :=
      { toFun := fun x ↦ if x.1 = 0 then 0 else 1
        invFun := fun i ↦ if i = 0 then ⟨0, by simp⟩ else ⟨1, by simp⟩
        left_inv := by rintro ⟨x, hx⟩; fin_cases x <;> simp at hx ⊢
        right_inv := by intro i; fin_cases i <;> rfl }
    rw [← Matrix.det_reindex_self e, Matrix.det_fin_two]
    norm_num [e]
  · -- {1, 2}: det = 33
    rw [principalMinor_def]
    let e : ({1, 2} : Finset (Fin 3)) ≃ Fin 2 :=
      { toFun := fun x ↦ if x.1 = 1 then 0 else 1
        invFun := fun i ↦ if i = 0 then ⟨1, by simp⟩ else ⟨2, by simp⟩
        left_inv := by rintro ⟨x, hx⟩; fin_cases x <;> simp at hx ⊢
        right_inv := by intro i; fin_cases i <;> rfl }
    rw [← Matrix.det_reindex_self e, Matrix.det_fin_two]
    norm_num [e]
  · -- {0, 2}: det = 30
    rw [principalMinor_def]
    let e : ({0, 2} : Finset (Fin 3)) ≃ Fin 2 :=
      { toFun := fun x ↦ if x.1 = 0 then 0 else 1
        invFun := fun i ↦ if i = 0 then ⟨0, by simp⟩ else ⟨2, by simp⟩
        left_inv := by rintro ⟨x, hx⟩; fin_cases x <;> simp at hx ⊢
        right_inv := by intro i; fin_cases i <;> rfl }
    rw [← Matrix.det_reindex_self e, Matrix.det_fin_two]
    norm_num [e]
  · -- {0, 1, 2}: det = 110
    rw [principalMinor_def]
    let e : ({0, 1, 2} : Finset (Fin 3)) ≃ Fin 3 :=
      { toFun := fun x ↦ x.1
        invFun := fun i ↦ ⟨i, by fin_cases i <;> simp⟩
        left_inv := by rintro ⟨x, hx⟩; rfl
        right_inv := by intro i; rfl }
    rw [← Matrix.det_reindex_self e]
    have hmat :
        (exampleMatrixA.submatrix Subtype.val Subtype.val).reindex e e = exampleMatrixA := by
      ext i j; rfl
    rw [hmat, exampleMatrixA_det_eq]
    norm_num

/-- The induced `ℓ∞` operator norm of `exampleMatrixA` is `10` (row sums `7, 9, 10`), whereas its
entrywise maximum norm is `7` (`main.tex:559`). -/
theorem exampleMatrixA_linftyOpNorm :
    exampleMatrixA.linftyOpNorm = 10 ∧ entrywiseMaxNorm exampleMatrixA = 7 := by
  constructor
  · rw [linftyOpNorm_def]
    apply le_antisymm
    · rw [← NNReal.coe_ofNat, NNReal.coe_le_coe, Finset.sup_le_iff]
      intro i _
      rw [← NNReal.coe_le_coe, NNReal.coe_sum, NNReal.coe_ofNat]
      fin_cases i <;> simp [Fin.sum_univ_three, Real.norm_eq_abs] <;> norm_num
    · have hrow2 := Finset.le_sup
        (f := fun i : Fin 3 ↦ ∑ j : Fin 3, ‖exampleMatrixA i j‖₊)
        (Finset.mem_univ (2 : Fin 3))
      have hcoe := NNReal.coe_le_coe.mpr hrow2
      rw [NNReal.coe_sum] at hcoe
      refine le_trans ?_ hcoe
      simp [Fin.sum_univ_three, Real.norm_eq_abs]
      norm_num
  · rw [entrywiseMaxNorm_def]
    apply le_antisymm
    · rw [Finset.sup'_le_iff]; intro i _; rw [Finset.sup'_le_iff]; intro j _
      fin_cases i <;> fin_cases j <;> norm_num
    · exact le_trans (by norm_num)
        (le_trans (Finset.le_sup' (fun j : Fin 3 ↦ |exampleMatrixA 2 j|)
            (Finset.mem_univ (2 : Fin 3)))
          (Finset.le_sup' (fun i : Fin 3 ↦
              Finset.univ.sup' Finset.univ_nonempty fun j ↦ |exampleMatrixA i j|)
            (Finset.mem_univ (2 : Fin 3))))

/-- The largest off-diagonal entry magnitude of `exampleMatrixA` is `m = 3` (`main.tex:554`). -/
theorem exampleMatrixA_nondiagonalOffDiagMax :
    nondiagonalOffDiagMax exampleMatrixA = 3 := by
  apply le_antisymm
  · rw [nondiagonalOffDiagMax_def, ← NNReal.coe_ofNat, NNReal.coe_le_coe, Finset.sup_le_iff]
    intro p _
    rw [← NNReal.coe_le_coe, NNReal.coe_ofNat]
    rcases p with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · exact le_trans (by norm_num)
      (abs_apply_le_nondiagonalOffDiagMax exampleMatrixA (by decide : (1 : Fin 3) ≠ 0))

/-- Characteristic polynomial evaluation on the `2 × 2` principal submatrices of
`exampleMatrixA`:
- `{0, 1}` has characteristic polynomial `μ^2 - 9 μ + 17` (smallest root `(9 - √13)/2`);
- `{1, 2}` has characteristic polynomial `μ^2 - 12 μ + 33` (smallest root `(12 - √12)/2`);
- `{0, 2}` has characteristic polynomial `μ^2 - 11 μ + 30` (smallest root `5`, correcting `4.5`
  at `main.tex:552`). -/
theorem exampleMatrixA_twoByTwo_charpoly_eval (μ : ℝ) :
    (principalSubmatrix exampleMatrixA {0, 1}).charpoly.eval μ = μ ^ 2 - 9 * μ + 17 ∧
      (principalSubmatrix exampleMatrixA {1, 2}).charpoly.eval μ = μ ^ 2 - 12 * μ + 33 ∧
      (principalSubmatrix exampleMatrixA {0, 2}).charpoly.eval μ = μ ^ 2 - 11 * μ + 30 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.eval_charpoly]
    let e : ({0, 1} : Finset (Fin 3)) ≃ Fin 2 :=
      { toFun := fun x ↦ if x.1 = 0 then 0 else 1
        invFun := fun i ↦ if i = 0 then ⟨0, by simp⟩ else ⟨1, by simp⟩
        left_inv := by rintro ⟨x, hx⟩; fin_cases x <;> simp at hx ⊢
        right_inv := by intro i; fin_cases i <;> rfl }
    rw [← Matrix.det_reindex_self e, Matrix.det_fin_two]
    simp only [Matrix.reindex_apply, Matrix.sub_apply, Matrix.scalar_apply,
      principalSubmatrix_def, Matrix.submatrix_apply, Matrix.diagonal_apply, e]
    norm_num
    ring
  · rw [Matrix.eval_charpoly]
    let e : ({1, 2} : Finset (Fin 3)) ≃ Fin 2 :=
      { toFun := fun x ↦ if x.1 = 1 then 0 else 1
        invFun := fun i ↦ if i = 0 then ⟨1, by simp⟩ else ⟨2, by simp⟩
        left_inv := by rintro ⟨x, hx⟩; fin_cases x <;> simp at hx ⊢
        right_inv := by intro i; fin_cases i <;> rfl }
    rw [← Matrix.det_reindex_self e, Matrix.det_fin_two]
    simp only [Matrix.reindex_apply, Matrix.sub_apply, Matrix.scalar_apply,
      principalSubmatrix_def, Matrix.submatrix_apply, Matrix.diagonal_apply, e]
    norm_num
    ring
  · rw [Matrix.eval_charpoly]
    let e : ({0, 2} : Finset (Fin 3)) ≃ Fin 2 :=
      { toFun := fun x ↦ if x.1 = 0 then 0 else 1
        invFun := fun i ↦ if i = 0 then ⟨0, by simp⟩ else ⟨2, by simp⟩
        left_inv := by rintro ⟨x, hx⟩; fin_cases x <;> simp at hx ⊢
        right_inv := by intro i; fin_cases i <;> rfl }
    rw [← Matrix.det_reindex_self e, Matrix.det_fin_two]
    simp only [Matrix.reindex_apply, Matrix.sub_apply, Matrix.scalar_apply,
      principalSubmatrix_def, Matrix.submatrix_apply, Matrix.diagonal_apply, e]
    norm_num
    ring

/-- Characteristic polynomial evaluation on the full `3 × 3` principal submatrix `{0, 1, 2}`:
`det(μ I - A) = μ^3 - 16 μ^2 + 80 μ - 110`. -/
theorem exampleMatrixA_full_charpoly_eval (μ : ℝ) :
    (principalSubmatrix exampleMatrixA ({0, 1, 2} : Finset (Fin 3))).charpoly.eval μ =
      μ ^ 3 - 16 * μ ^ 2 + 80 * μ - 110 := by
  rw [Matrix.eval_charpoly]
  let e : ({0, 1, 2} : Finset (Fin 3)) ≃ Fin 3 :=
    { toFun := fun x ↦ x.1
      invFun := fun i ↦ ⟨i, by fin_cases i <;> simp⟩
      left_inv := by rintro ⟨x, hx⟩; rfl
      right_inv := by intro i; rfl }
  rw [← Matrix.det_reindex_self e, Matrix.det_fin_three]
  simp only [Matrix.reindex_apply, Matrix.sub_apply, Matrix.scalar_apply,
    principalSubmatrix_def, Matrix.submatrix_apply, Matrix.diagonal_apply, e]
  norm_num
  ring

/-- The smallest real principal eigenvalue `σ(exampleMatrixA)` lies strictly in
`(2, (9 - √13)/2)`: all proper principal submatrices have real eigenvalues `≥ (9 - √13)/2`,
while the full `3 × 3` submatrix has characteristic polynomial `μ^3 - 16 μ^2 + 80 μ - 110`,
which changes sign between `2` (value `-6`) and `(9 - √13)/2` (value `9`). -/
theorem exampleMatrixA_minPrincipalEigenvalue_bounds :
    2 < minPrincipalEigenvalue exampleMatrixA ∧
      minPrincipalEigenvalue exampleMatrixA < (9 - Real.sqrt 13) / 2 := by
  have hsqrt13_lo : (3.6 : ℝ) < Real.sqrt 13 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3.6)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt13_hi : Real.sqrt 13 < (3.7 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3.7)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt13_sq : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hr_bounds : 2 < (9 - Real.sqrt 13) / 2 ∧ (9 - Real.sqrt 13) / 2 < 2.7 := by
    constructor <;> linarith
  constructor
  · rw [minPrincipalEigenvalue_def, Finset.lt_inf'_iff]
    intro μ hμ
    rw [principalSubmatrixRealEigenvalues_def, Finset.mem_biUnion] at hμ
    obtain ⟨⟨α, hα⟩, _, hroot⟩ := hμ
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero,
      Polynomial.IsRoot] at hroot
    dsimp only [id]
    rcases finset_fin3_cases α with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp at hα
    · -- {0}: μ - 4 = 0
      have hev : (principalSubmatrix exampleMatrixA {0}).charpoly.eval μ = μ - 4 := by
        rw [Matrix.eval_charpoly, Matrix.det_unique]
        simp [principalSubmatrix_def, Matrix.scalar_apply]
      linarith
    · -- {1}: μ - 5 = 0
      have hev : (principalSubmatrix exampleMatrixA {1}).charpoly.eval μ = μ - 5 := by
        rw [Matrix.eval_charpoly, Matrix.det_unique]
        simp [principalSubmatrix_def, Matrix.scalar_apply]
      linarith
    · -- {2}: μ - 7 = 0
      have hev : (principalSubmatrix exampleMatrixA {2}).charpoly.eval μ = μ - 7 := by
        rw [Matrix.eval_charpoly, Matrix.det_unique]
        simp [principalSubmatrix_def, Matrix.scalar_apply]
      linarith
    · -- {0, 1}: μ^2 - 9 μ + 17 = 0
      rw [(exampleMatrixA_twoByTwo_charpoly_eval μ).1] at hroot
      nlinarith
    · -- {1, 2}: μ^2 - 12 μ + 33 = 0
      rw [(exampleMatrixA_twoByTwo_charpoly_eval μ).2.1] at hroot
      nlinarith
    · -- {0, 2}: μ^2 - 11 μ + 30 = 0
      rw [(exampleMatrixA_twoByTwo_charpoly_eval μ).2.2] at hroot
      nlinarith
    · -- {0, 1, 2}: μ^3 - 16 μ^2 + 80 μ - 110 = 0
      rw [exampleMatrixA_full_charpoly_eval μ] at hroot
      by_contra hle
      push Not at hle
      have hfactor : μ ^ 3 - 16 * μ ^ 2 + 80 * μ - 110 =
          (μ - 2) * ((μ - 7) ^ 2 + 3) - 6 := by ring
      have hsq_pos : 0 < (μ - 7) ^ 2 + 3 := by positivity
      have hprod_le : (μ - 2) * ((μ - 7) ^ 2 + 3) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hsq_pos.le
      linarith
  · -- Full `3 × 3` submatrix has a real eigenvalue in `(2, (9 - √13)/2)` by IVT
    let r : ℝ := (9 - Real.sqrt 13) / 2
    let P := (principalSubmatrix exampleMatrixA ({0, 1, 2} : Finset (Fin 3))).charpoly
    have hP2 : P.eval 2 < 0 := by
      dsimp only [P]; rw [exampleMatrixA_full_charpoly_eval]; norm_num
    have hPr : 0 < P.eval r := by
      dsimp only [P]; rw [exampleMatrixA_full_charpoly_eval]
      have hid : r ^ 3 - 16 * r ^ 2 + 80 * r - 110 =
          (r - 7) * (r ^ 2 - 9 * r + 17) + 9 := by ring
      have hr_quad : r ^ 2 - 9 * r + 17 = 0 := by
        dsimp only [r]; linear_combination (1 / 4 : ℝ) * hsqrt13_sq
      rw [hid, hr_quad]
      norm_num
    have hcont : Continuous fun x : ℝ ↦ P.eval x := by
      have heq : (fun x : ℝ ↦ P.eval x) = fun x ↦ x ^ 3 - 16 * x ^ 2 + 80 * x - 110 :=
        funext fun x ↦ exampleMatrixA_full_charpoly_eval x
      rw [heq]
      fun_prop
    obtain ⟨μ₀, hμ₀_mem, hμ₀_root⟩ := intermediate_value_Icc hr_bounds.1.le hcont.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (P.eval 2) (P.eval r) from ⟨hP2.le, hPr.le⟩)
    have hμ₀_lt : μ₀ < r := lt_of_le_of_ne hμ₀_mem.2 fun h ↦ by
      rw [h] at hμ₀_root
      linarith
    have hmem : μ₀ ∈ principalSubmatrixRealEigenvalues exampleMatrixA := by
      rw [principalSubmatrixRealEigenvalues_def, Finset.mem_biUnion]
      refine ⟨⟨{0, 1, 2}, by simp⟩, Finset.mem_univ _, ?_⟩
      rwa [Multiset.mem_toFinset, Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero]
    exact (Finset.inf'_le id hmem).trans_lt hμ₀_lt

/-- Explicit computable positive lower bound `0 < t_3 ≤ β(exampleMatrixA)` via the recursive
nondiagonal P-matrix sequence (`λ = 1 / 2`) and global two-sided plus-residual error bound for
`LCP(exampleMatrixA, q)` (`main.tex:555-571`). -/
theorem exampleMatrixA_plus_residual_error_bound {q z : Fin 3 → ℝ}
    (hz : IsLCPSolution exampleMatrixA q z) (w : Fin 3 → ℝ) :
    0 < mathiasPangSeq exampleMatrixA (1 / 2) 2 ∧
      mathiasPangSeq exampleMatrixA (1 / 2) 2 ≤ exampleMatrixA.pMatrixConstant ∧
      (11 : ℝ)⁻¹ * ‖lcpPlusResidual exampleMatrixA q w‖ ≤ ‖z - w‖ ∧
      ‖z - w‖ ≤ (11 / exampleMatrixA.pMatrixConstant) * ‖lcpPlusResidual exampleMatrixA q w‖ ∧
      ‖z - w‖ ≤ (11 / mathiasPangSeq exampleMatrixA (1 / 2) 2) *
        ‖lcpPlusResidual exampleMatrixA q w‖ := by
  have hnondiag : ∃ i j : Fin 3, i ≠ j ∧ exampleMatrixA i j ≠ 0 :=
    ⟨0, 1, by decide, by norm_num⟩
  have hlam : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨ht3_pos, _⟩ := mathiasPangSeq_pos_and_le exampleMatrixA_isPMatrix hnondiag hlam 2
  have ht3_le_β : mathiasPangSeq exampleMatrixA (1 / 2) 2 ≤ exampleMatrixA.pMatrixConstant := by
    have hcard : Fintype.card (Fin 3) = 2 + 1 := by decide
    simpa [hcard] using pMatrixConstant_ge_mathiasPangSeq exampleMatrixA_isPMatrix hnondiag hlam
  have hbound := plus_residual_error_bound exampleMatrixA_isPMatrix hz w
  have hnorm10 : (1 : ℝ) + exampleMatrixA.linftyOpNorm = 11 := by
    rw [exampleMatrixA_linftyOpNorm.1]; norm_num
  rw [hnorm10] at hbound
  refine ⟨ht3_pos, ht3_le_β, ?_, hbound.2, ?_⟩
  · simpa only [one_div] using hbound.1
  · refine hbound.2.trans ?_
    gcongr

end NumericalExample

end Papers.arxiv_2209_00377

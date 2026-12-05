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

public import PaperLib.Optimization.Complementarity.ErrorBoundExt

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Spectral Upper Bound and Nondiagonal / H-Matrix Lower Bounds for `β(A)`

This module formalizes the upper and lower bounds on the P-matrix coercivity constant `β(A)` from
Section 3 of Kumar, Deepmala, Dutta, and Das (`arXiv:2209.00377`):

1. **Minimal principal-submatrix eigenvalue `σ(A)` and upper bound (Theorem 3.3)**:
   `minPrincipalEigenvalue A` (`σ(A)`), positivity of real eigenvalues of principal submatrices
   of a P-matrix, and `pMatrixConstant_le_minPrincipalEigenvalue` (`β(A) ≤ σ(A)`).
2. **Nondiagonal P-matrix recursive lower bound (Corollary 3.1)**:
   `nondiagonalOffDiagMax` (`m`), `nondiagonalScaleRatio` (`h = m^2 / σ(A)`), `mathiasPangSeq`
   (`t_k`), and `pMatrixConstant_ge_mathiasPangSeq` (`t_n ≤ β(A)` for every nondiagonal P-matrix
   `A` and `λ ∈ (0, 1)`).
3. **H-matrix lower bound (Corollary 3.2)**:
   `hMatrix_comparison_inv_pos_and_pMatrixConstant_ge` establishing `e_1 = Ā⁻¹ e > 0` and
   `β(A) ≥ (min_i e_i)(min_i (e_1)_i) / (max_j (e_1)_j)^2`, together with
   `counterexample_hmatrix_min_denom` showing why the denominator must be `(max_j (e_1)_j)^2`
   rather than `(min_j (e_1)_j)^2`.

## Main declarations

- `Papers.arxiv_2209_00377.principalSubmatrix`: principal submatrix `A_{μ,μ}`.
- `Papers.arxiv_2209_00377.principalSubmatrixRealEigenvalues`,
  `Papers.arxiv_2209_00377.minPrincipalEigenvalue`: the spectral quantity `σ(A)`.
- `Papers.arxiv_2209_00377.pMatrixConstant_le_minPrincipalEigenvalue`: Theorem 3.3.
- `Papers.arxiv_2209_00377.nondiagonalOffDiagMax`,
  `Papers.arxiv_2209_00377.nondiagonalScaleRatio`, `Papers.arxiv_2209_00377.mathiasPangSeq`,
  `Papers.arxiv_2209_00377.pMatrixConstant_ge_mathiasPangSeq`: Corollary 3.1.
- `Papers.arxiv_2209_00377.hMatrix_comparison_inv_pos_and_pMatrixConstant_ge`: Corollary 3.2.
- `Papers.arxiv_2209_00377.counterexample_hmatrix_min_denom`: `2 × 2` counterexample to the
  denominator typo `(min_j (e_1)_j)^2` in `main.tex:468`.

## Source correspondence

- `main.tex` (`arXiv:2209.00377`):
  - Section 3, Theorem 3.3 (`\label{cor1}`, `main.tex:413-440`):
    `minPrincipalEigenvalue`, `pMatrixConstant_le_minPrincipalEigenvalue`.
  - Section 3, Corollary 3.1 (`\label{cor2}`, `main.tex:441-454`):
    `nondiagonalOffDiagMax`, `nondiagonalScaleRatio`, `mathiasPangSeq`,
    `pMatrixConstant_ge_mathiasPangSeq`.
  - Section 3, Corollary 3.2 (`\label{cor3,18,eq18}`, `main.tex:456-470`):
    `hMatrix_comparison_inv_pos_and_pMatrixConstant_ge`.

## Formalization Notes

- In `main.tex:418`, `σ(A)` is written as the minimum of the smallest eigenvalue over all
  subsets `μ ⊆ {1, …, n}`; non-symmetric P-matrices can have principal submatrices with complex
  conjugate eigenvalues (while `1 × 1` submatrices always provide real diagonal eigenvalues), so
  `σ(A)` is taken over all real eigenvalues of nonempty principal submatrices.
- In `main.tex:468` (Corollary 3.2), the denominator is printed as `(min_j (e_1)_j)^2` instead of
  `(max_j (e_1)_j)^2`; `counterexample_hmatrix_min_denom` exhibits `A = diag(1, 2)` and
  `e = (2, 2)`, where `(min_i e_i)(min_i (e_1)_i) / (min_j (e_1)_j)^2 = 2 > 1 = β(A)`.
-/

public section

open Matrix Polynomial
open scoped NNReal

namespace Papers.arxiv_2209_00377

/-! ### 1. Principal submatrices, `σ(A)`, and Theorem 3.3 (`β(A) ≤ σ(A)`) -/

section SpectralUpperBound

/-- Principal submatrix `A_{μ,μ}` indexed by `s : Finset ι`. -/
@[expose] def principalSubmatrix {ι : Type*} (A : Matrix ι ι ℝ) (s : Finset ι) : Matrix s s ℝ :=
  A.submatrix Subtype.val Subtype.val

/-- Definitional expansion of `principalSubmatrix`. -/
theorem principalSubmatrix_def {ι : Type*} (A : Matrix ι ι ℝ) (s : Finset ι) :
    principalSubmatrix A s = A.submatrix Subtype.val Subtype.val := rfl

private lemma isRoot_charpoly_iff_exists_mulVec_eq_smul {κ : Type*} [Fintype κ] [DecidableEq κ]
    (B : Matrix κ κ ℝ) (μ : ℝ) :
    B.charpoly.IsRoot μ ↔ ∃ v : κ → ℝ, v ≠ 0 ∧ B *ᵥ v = μ • v := by
  rw [Polynomial.IsRoot, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun ⟨v, hv, h0⟩ ↦ ⟨v, hv, ?_⟩, fun ⟨v, hv, heig⟩ ↦ ⟨v, hv, ?_⟩⟩
  · have h1 : μ • v - B *ᵥ v = 0 := by
      simpa [sub_mulVec, smul_mulVec, one_mulVec] using h0
    exact (sub_eq_zero.mp h1).symm
  · simp [sub_mulVec, heig]

/-- Finite set of all real eigenvalues of all nonempty principal submatrices of `A`. -/
@[expose] noncomputable def principalSubmatrixRealEigenvalues {ι : Type*}
    [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) : Finset ℝ :=
  Finset.univ.biUnion fun s : {s : Finset ι // s.Nonempty} ↦
    ((principalSubmatrix A s.1).charpoly.roots).toFinset

/-- Definitional expansion of `principalSubmatrixRealEigenvalues`. -/
theorem principalSubmatrixRealEigenvalues_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) :
    principalSubmatrixRealEigenvalues A =
      Finset.univ.biUnion fun s : {s : Finset ι // s.Nonempty} ↦
        ((principalSubmatrix A s.1).charpoly.roots).toFinset := rfl

/-- Every diagonal entry `A i i` is a real eigenvalue of the `1 × 1` principal submatrix
`A_{i,i}`. -/
theorem diag_mem_principalSubmatrixRealEigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (i : ι) :
    A i i ∈ principalSubmatrixRealEigenvalues A := by
  unfold principalSubmatrixRealEigenvalues
  rw [Finset.mem_biUnion]
  refine ⟨⟨{i}, Finset.singleton_nonempty i⟩, Finset.mem_univ _, ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero,
    isRoot_charpoly_iff_exists_mulVec_eq_smul]
  refine ⟨fun _ ↦ (1 : ℝ), ?_, ?_⟩
  · intro h0
    have h1 := congrFun h0 ⟨i, Finset.mem_singleton_self i⟩
    norm_num at h1
  · ext ⟨x, hx⟩
    have hxi : x = i := Finset.mem_singleton.mp hx
    subst hxi
    simp [mulVec, dotProduct, principalSubmatrix_def]

/-- When `ι` is nonempty, `principalSubmatrixRealEigenvalues A` is nonempty. -/
theorem principalSubmatrixRealEigenvalues_nonempty {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (A : Matrix ι ι ℝ) :
    (principalSubmatrixRealEigenvalues A).Nonempty := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact ⟨A i₀ i₀, diag_mem_principalSubmatrixRealEigenvalues A i₀⟩

/-- `σ(A)` (`main.tex:418`): the minimum real eigenvalue over all nonempty principal submatrices
of `A`. -/
@[expose] noncomputable def minPrincipalEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (A : Matrix ι ι ℝ) : ℝ :=
  (principalSubmatrixRealEigenvalues A).inf' (principalSubmatrixRealEigenvalues_nonempty A) id

/-- Definitional expansion of `minPrincipalEigenvalue`. -/
theorem minPrincipalEigenvalue_def {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) :
    minPrincipalEigenvalue A =
      (principalSubmatrixRealEigenvalues A).inf'
        (principalSubmatrixRealEigenvalues_nonempty A) id :=
  rfl

/-- Every real eigenvalue `μ` of a nonempty principal submatrix `A_{s,s}` of a P-matrix `A`
satisfies `0 < μ` and `β(A) ≤ μ`. -/
theorem isRoot_charpoly_principalSubmatrix_pos_and_pMatrixConstant_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsPMatrix)
    {s : Finset ι} {μ : ℝ}
    (hμ : (principalSubmatrix A s).charpoly.IsRoot μ) :
    0 < μ ∧ A.pMatrixConstant ≤ μ := by
  obtain ⟨v, hv_ne, hv_eig⟩ := (isRoot_charpoly_iff_exists_mulVec_eq_smul _ μ).mp hμ
  let y : ι → ℝ := fun i ↦ if hi : i ∈ s then v ⟨i, hi⟩ else 0
  have hy_ne : y ≠ 0 := by
    intro hy0
    apply hv_ne
    ext ⟨i, hi⟩
    have := congrFun hy0 i
    simpa [y, hi] using this
  have hAy_on : ∀ (i : ι) (hi : i ∈ s), (A *ᵥ y) i = μ * y i := by
    intro i hi
    have hrow := congrFun hv_eig ⟨i, hi⟩
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, principalSubmatrix_def,
      Matrix.submatrix_apply] at hrow
    have hsum : ∑ j : ι, A i j * y j = ∑ j : s, A i j.1 * v j := by
      rw [← Finset.sum_subset (Finset.subset_univ s) (fun j _ hj ↦ by simp [y, hj])]
      rw [← Finset.sum_coe_sort s (fun j ↦ A i j * y j)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [y, j.2]
    simp only [mulVec, dotProduct, hsum, y, hi]
    exact hrow
  have hquad_pos : 0 < A.quadMax y := A.quadMax_pos_of_isPMatrix hA hy_ne
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ y i * (A *ᵥ y) i)
  rw [quadMax_def, hi₀] at hquad_pos
  have hi₀_mem : i₀ ∈ s := by
    by_contra hnot
    simp [y, hnot] at hquad_pos
  have hprod_i₀ : y i₀ * (A *ᵥ y) i₀ = μ * y i₀ ^ 2 := by
    rw [hAy_on i₀ hi₀_mem]; ring
  rw [hprod_i₀] at hquad_pos
  have hμ_pos : 0 < μ := pos_of_mul_pos_left hquad_pos (sq_nonneg _)
  refine ⟨hμ_pos, ?_⟩
  have hquad_le : A.quadMax y ≤ μ * ‖y‖ ^ 2 := by
    rw [quadMax_le_iff]
    intro i
    by_cases hi : i ∈ s
    · rw [hAy_on i hi]
      have hsq : y i ^ 2 ≤ ‖y‖ ^ 2 := by
        have h1 : |y i| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm y i
        nlinarith [sq_abs (y i), abs_nonneg (y i)]
      calc
        y i * (μ * y i) = μ * y i ^ 2 := by ring
        _ ≤ μ * ‖y‖ ^ 2 := mul_le_mul_of_nonneg_left hsq hμ_pos.le
    · simp only [y, hi, ↓reduceDIte, zero_mul]
      exact mul_nonneg hμ_pos.le (sq_nonneg _)
  have hnorm_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
  have hmain : A.pMatrixConstant * ‖y‖ ^ 2 ≤ μ * ‖y‖ ^ 2 :=
    (A.pMatrixConstant_mul_norm_sq_le_quadMax y).trans hquad_le
  exact le_of_mul_le_mul_right hmain (sq_pos_of_pos hnorm_pos)

/-- For every P-matrix `A` on a nonempty finite index set, `0 < σ(A)`. -/
theorem minPrincipalEigenvalue_pos_of_isPMatrix
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsPMatrix) :
    0 < minPrincipalEigenvalue A := by
  unfold minPrincipalEigenvalue
  rw [Finset.lt_inf'_iff]
  intro μ hμ
  unfold principalSubmatrixRealEigenvalues at hμ
  rw [Finset.mem_biUnion] at hμ
  obtain ⟨s, _, hroot⟩ := hμ
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero] at hroot
  exact (isRoot_charpoly_principalSubmatrix_pos_and_pMatrixConstant_le hA hroot).1

/-- Spectral upper bound (`main.tex:413-440`): for every P-matrix `A` on a nonempty
finite index set, `β(A) ≤ σ(A)`. -/
theorem pMatrixConstant_le_minPrincipalEigenvalue
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsPMatrix) :
    A.pMatrixConstant ≤ minPrincipalEigenvalue A := by
  unfold minPrincipalEigenvalue
  rw [Finset.le_inf'_iff]
  intro μ hμ
  unfold principalSubmatrixRealEigenvalues at hμ
  rw [Finset.mem_biUnion] at hμ
  obtain ⟨s, _, hroot⟩ := hμ
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero] at hroot
  exact (isRoot_charpoly_principalSubmatrix_pos_and_pMatrixConstant_le hA hroot).2

end SpectralUpperBound

/-! ### 2. Nondiagonal P-matrix recursive lower bound (Corollary 3.1) -/

section NondiagonalLowerBound

/-- Maximum off-diagonal entry magnitude `m = max_{i ≠ j} |A_{ij}|` (`main.tex:444`). -/
@[expose] noncomputable def nondiagonalOffDiagMax {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : ℝ :=
  ((Finset.univ : Finset (ι × ι)).sup fun p ↦ if p.1 = p.2 then (0 : ℝ≥0) else ‖A p.1 p.2‖₊ : ℝ≥0)

/-- Definitional expansion of `nondiagonalOffDiagMax`. -/
theorem nondiagonalOffDiagMax_def {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    nondiagonalOffDiagMax A =
      ((Finset.univ : Finset (ι × ι)).sup fun p ↦
        if p.1 = p.2 then (0 : ℝ≥0) else ‖A p.1 p.2‖₊ : ℝ≥0) := rfl

/-- `nondiagonalOffDiagMax A` is nonnegative. -/
theorem nondiagonalOffDiagMax_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    0 ≤ nondiagonalOffDiagMax A :=
  NNReal.coe_nonneg _

/-- Every off-diagonal entry `|A i j|` (`i ≠ j`) is bounded by `nondiagonalOffDiagMax A`. -/
theorem abs_apply_le_nondiagonalOffDiagMax {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {i j : ι} (hij : i ≠ j) :
    |A i j| ≤ nondiagonalOffDiagMax A := by
  unfold nondiagonalOffDiagMax
  have h1 : ‖A i j‖₊ ≤ (Finset.univ : Finset (ι × ι)).sup
      fun p ↦ if p.1 = p.2 then (0 : ℝ≥0) else ‖A p.1 p.2‖₊ := by
    have hmem := Finset.le_sup (f := fun p : ι × ι ↦ if p.1 = p.2 then (0 : ℝ≥0) else ‖A p.1 p.2‖₊)
      (Finset.mem_univ (i, j))
    simpa [hij] using hmem
  simpa [Real.norm_eq_abs] using (NNReal.coe_le_coe.mpr h1)

/-- If `A` has a nonzero off-diagonal entry, then `0 < nondiagonalOffDiagMax A`. -/
theorem nondiagonalOffDiagMax_pos {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hnondiag : ∃ i j : ι, i ≠ j ∧ A i j ≠ 0) :
    0 < nondiagonalOffDiagMax A := by
  obtain ⟨i, j, hij, hne⟩ := hnondiag
  exact (abs_pos.mpr hne).trans_le (abs_apply_le_nondiagonalOffDiagMax A hij)

/-- Scale ratio `h = m ^ 2 / σ(A)` (`main.tex:444`). -/
noncomputable def nondiagonalScaleRatio {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) : ℝ :=
  (nondiagonalOffDiagMax A) ^ 2 / minPrincipalEigenvalue A

/-- Recursive sequence `t_k` from Corollary 3.1 (`main.tex:448-452`), 0-indexed so
`mathiasPangSeq A lam 0` is `t_1` and `mathiasPangSeq A lam (n - 1)` is `t_n`. -/
noncomputable def mathiasPangSeq {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) (lam : ℝ) : ℕ → ℝ
  | 0 => min (minPrincipalEigenvalue A) (lam * nondiagonalScaleRatio A)
  | k + 1 => ((1 - lam) ^ 2 * (mathiasPangSeq A lam k) ^ 2) / nondiagonalScaleRatio A

/-- Positivity and upper bound `0 < t_k ≤ min(σ(A), λ h)` for `λ ∈ (0, 1)`. -/
theorem mathiasPangSeq_pos_and_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsPMatrix) (hnondiag : ∃ i j : ι, i ≠ j ∧ A i j ≠ 0)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    0 < mathiasPangSeq A lam k ∧
      mathiasPangSeq A lam k ≤ min (minPrincipalEigenvalue A) (lam * nondiagonalScaleRatio A) := by
  have hσ_pos : 0 < minPrincipalEigenvalue A := minPrincipalEigenvalue_pos_of_isPMatrix hA
  have hm_pos : 0 < nondiagonalOffDiagMax A := nondiagonalOffDiagMax_pos hnondiag
  have hh_pos : 0 < nondiagonalScaleRatio A := div_pos (sq_pos_of_pos hm_pos) hσ_pos
  have h1lam_pos : 0 < 1 - lam := sub_pos.mpr hlam.2
  induction k with
  | zero =>
    simp only [mathiasPangSeq]
    exact ⟨lt_min hσ_pos (mul_pos hlam.1 hh_pos), le_rfl⟩
  | succ k ih =>
    simp only [mathiasPangSeq]
    refine ⟨div_pos (mul_pos (sq_pos_of_pos h1lam_pos) (sq_pos_of_pos ih.1)) hh_pos, ?_⟩
    have hle_lh : mathiasPangSeq A lam k ≤ lam * nondiagonalScaleRatio A :=
      ih.2.trans (min_le_right _ _)
    have hle_h : mathiasPangSeq A lam k ≤ nondiagonalScaleRatio A :=
      hle_lh.trans (mul_le_of_le_one_left hh_pos.le hlam.2.le)
    have h1lam_lt1 : (1 - lam) ^ 2 ≤ 1 := by nlinarith [hlam.1, hlam.2]
    have hstep : ((1 - lam) ^ 2 * (mathiasPangSeq A lam k) ^ 2) / nondiagonalScaleRatio A ≤
        mathiasPangSeq A lam k := by
      rw [div_le_iff₀ hh_pos]
      calc
        (1 - lam) ^ 2 * (mathiasPangSeq A lam k) ^ 2 ≤ 1 * (mathiasPangSeq A lam k) ^ 2 :=
          mul_le_mul_of_nonneg_right h1lam_lt1 (sq_nonneg _)
        _ = mathiasPangSeq A lam k * mathiasPangSeq A lam k := by ring
        _ ≤ mathiasPangSeq A lam k * nondiagonalScaleRatio A :=
          mul_le_mul_of_nonneg_left hle_h ih.1.le
    exact hstep.trans ih.2

private lemma mathiasPangSeq_succ_le_one_sub_max {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsPMatrix)
    (hnondiag : ∃ i j : ι, i ≠ j ∧ A i j ≠ 0)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    mathiasPangSeq A lam (k + 1) ≤ (1 - max lam (1 - lam)) * mathiasPangSeq A lam k := by
  have hσ_pos : 0 < minPrincipalEigenvalue A := minPrincipalEigenvalue_pos_of_isPMatrix hA
  have hm_pos : 0 < nondiagonalOffDiagMax A := nondiagonalOffDiagMax_pos hnondiag
  have hh_pos : 0 < nondiagonalScaleRatio A := div_pos (sq_pos_of_pos hm_pos) hσ_pos
  obtain ⟨htk_pos, htk_le⟩ := mathiasPangSeq_pos_and_le hA hnondiag hlam k
  have htk_lh : mathiasPangSeq A lam k ≤ lam * nondiagonalScaleRatio A :=
    htk_le.trans (min_le_right _ _)
  simp only [mathiasPangSeq]
  rw [div_le_iff₀ hh_pos]
  rcases le_total lam (1 - lam) with hhalf | hhalf
  · rw [max_eq_right hhalf, sub_sub_cancel]
    have h1lam_le1 : (1 - lam) ^ 2 ≤ 1 := by nlinarith [hlam.1, hlam.2]
    calc
      (1 - lam) ^ 2 * (mathiasPangSeq A lam k) ^ 2 =
          (1 - lam) ^ 2 * mathiasPangSeq A lam k * mathiasPangSeq A lam k := by ring
      _ ≤ (1 * (lam * nondiagonalScaleRatio A)) * mathiasPangSeq A lam k :=
        mul_le_mul_of_nonneg_right (mul_le_mul h1lam_le1 htk_lh htk_pos.le zero_le_one) htk_pos.le
      _ = lam * mathiasPangSeq A lam k * nondiagonalScaleRatio A := by ring
  · rw [max_eq_left hhalf]
    have h1lam_pos : 0 < 1 - lam := sub_pos.mpr hlam.2
    have h1lam_le1 : 1 - lam ≤ 1 := by linarith [hlam.1]
    have htk_h : mathiasPangSeq A lam k ≤ nondiagonalScaleRatio A :=
      htk_lh.trans (mul_le_of_le_one_left hh_pos.le hlam.2.le)
    calc
      (1 - lam) ^ 2 * (mathiasPangSeq A lam k) ^ 2 =
          (1 - lam) * mathiasPangSeq A lam k * ((1 - lam) * mathiasPangSeq A lam k) := by ring
      _ ≤ (1 - lam) * mathiasPangSeq A lam k * (1 * nondiagonalScaleRatio A) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul h1lam_le1 htk_h htk_pos.le zero_le_one) (mul_nonneg h1lam_pos.le htk_pos.le)
      _ = (1 - lam) * mathiasPangSeq A lam k * nondiagonalScaleRatio A := by ring

private lemma sign_diag_conj_isPMatrix_and_roots {κ : Type*} [Fintype κ] [DecidableEq κ]
    {B : Matrix κ κ ℝ} (hB : B.IsPMatrix) {s : κ → ℝ} (hs : ∀ i, s i = 1 ∨ s i = -1) :
    (diagonal s * B * diagonal s).IsPMatrix ∧
      ∀ (α : Finset κ) (μ : ℝ),
        (principalSubmatrix (diagonal s * B * diagonal s) α).charpoly.IsRoot μ →
          (principalSubmatrix B α).charpoly.IsRoot μ := by
  classical
  have hs_sq : ∀ i, s i * s i = 1 := fun i ↦ by rcases hs i with h | h <;> simp [h]
  have hsub_eq : ∀ (α : Finset κ),
      principalSubmatrix (diagonal s * B * diagonal s) α =
        diagonal (fun a : α ↦ s a.1) * principalSubmatrix B α * diagonal (fun a : α ↦ s a.1) := by
    intro α
    ext a b
    simp [principalSubmatrix_def, Matrix.mul_apply, diagonal]
  have hsub_det_sq : ∀ (α : Finset κ), (diagonal (fun a : α ↦ s a.1)).det ^ 2 = 1 := by
    intro α
    rw [det_diagonal, ← Finset.prod_pow]
    exact Finset.prod_eq_one fun a _ ↦ by
      have := hs_sq a.1; linarith [show s a.1 ^ 2 = s a.1 * s a.1 by ring]
  refine ⟨?_, ?_⟩
  · rw [isPMatrix_iff]
    intro α hα
    rw [principalMinor_def]
    change 0 < (principalSubmatrix (diagonal s * B * diagonal s) α).det
    rw [hsub_eq α, det_mul, det_mul]
    have hmul : (diagonal (fun a : α ↦ s a.1)).det * (principalSubmatrix B α).det *
        (diagonal (fun a : α ↦ s a.1)).det =
        (diagonal (fun a : α ↦ s a.1)).det ^ 2 * (principalSubmatrix B α).det := by ring
    rw [hmul, hsub_det_sq α, one_mul]
    have hpos := hB.principalMinor_pos hα
    rwa [principalMinor_def] at hpos
  · intro α μ hroot
    rw [isRoot_charpoly_iff_exists_mulVec_eq_smul] at hroot ⊢
    obtain ⟨v, hv_ne, hv_eig⟩ := hroot
    rw [hsub_eq α] at hv_eig
    let dα : α → ℝ := fun a ↦ s a.1
    have hdα_mul : diagonal dα * diagonal dα = 1 := by
      rw [diagonal_mul_diagonal]
      ext a b; by_cases hab : a = b
      · subst hab; simp [dα, hs_sq a.1]
      · simp [hab]
    set w : α → ℝ := diagonal dα *ᵥ v
    have hw_ne : w ≠ 0 := by
      intro hw0
      apply hv_ne
      have h1 : diagonal dα *ᵥ w = v := by
        dsimp only [w]
        rw [Matrix.mulVec_mulVec, hdα_mul, Matrix.one_mulVec]
      rw [← h1, hw0, mulVec_zero]
    refine ⟨w, hw_ne, ?_⟩
    have h1 : diagonal dα *ᵥ ((diagonal dα * principalSubmatrix B α * diagonal dα) *ᵥ v) =
        diagonal dα *ᵥ (μ • v) := congrArg (diagonal dα *ᵥ ·) hv_eig
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hdα_mul,
      Matrix.one_mulVec, mulVec_smul] at h1
    exact h1

private lemma sub_smul_one_isPMatrix_of_lt_roots {κ : Type*} [DecidableEq κ]
    {B : Matrix κ κ ℝ} (hB : B.IsPMatrix) {σ : ℝ} (hσ_pos : 0 < σ)
    (hroots : ∀ (α : Finset κ) (μ : ℝ), α.Nonempty →
      (principalSubmatrix B α).charpoly.IsRoot μ → σ ≤ μ)
    {r : ℝ} (hr : r < σ) :
    (B - r • (1 : Matrix κ κ ℝ)).IsPMatrix := by
  classical
  rw [isPMatrix_iff]
  intro α hα
  rw [principalMinor_def]
  let Bα : Matrix α α ℝ := principalSubmatrix B α
  have hsub : (B - r • (1 : Matrix κ κ ℝ)).submatrix Subtype.val Subtype.val =
      Bα - r • (1 : Matrix α α ℝ) := by
    ext a b
    by_cases hab : a = b
    · subst hab; simp [Bα, principalSubmatrix_def]
    · simp [Bα, principalSubmatrix_def, hab, Subtype.coe_ne_coe.mpr hab]
  rw [hsub]
  let f : ℝ → ℝ := fun t ↦ (Bα - t • (1 : Matrix α α ℝ)).det
  have hf_cont : Continuous f := by
    unfold f
    refine Continuous.matrix_det (continuous_matrix fun a b ↦ ?_)
    exact continuous_const.sub (continuous_id.mul continuous_const)
  have hf0 : 0 < f 0 := by
    change 0 < (principalSubmatrix B α - (0 : ℝ) • (1 : Matrix α α ℝ)).det
    simp only [zero_smul, sub_zero]
    have hpos := hB.principalMinor_pos hα
    rwa [principalMinor_def] at hpos
  have hno_zero : ∀ t < σ, f t ≠ 0 := by
    intro t ht hft0
    have hroot : Bα.charpoly.IsRoot t := by
      rw [Polynomial.IsRoot, Matrix.eval_charpoly]
      have hscal : Matrix.scalar α t = t • (1 : Matrix α α ℝ) := by
        ext a b
        simp [Matrix.scalar_apply, Matrix.one_apply, diagonal_apply]
      have hneg : t • (1 : Matrix α α ℝ) - Bα = -(Bα - t • (1 : Matrix α α ℝ)) := by abel
      rw [hscal, hneg, det_neg]
      change (-1) ^ Fintype.card α * f t = 0
      rw [hft0, mul_zero]
    linarith [hroots α t hα hroot]
  by_contra hle
  push Not at hle
  change f r ≤ 0 at hle
  rcases le_total r 0 with hr0 | hr0
  · obtain ⟨t, ht, hft0⟩ := intermediate_value_Icc hr0 hf_cont.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (f r) (f 0) from ⟨hle, hf0.le⟩)
    exact hno_zero t (ht.2.trans_lt hσ_pos) hft0
  · obtain ⟨t, ht, hft0⟩ := intermediate_value_Icc' hr0 hf_cont.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (f r) (f 0) from ⟨hle, hf0.le⟩)
    exact hno_zero t (ht.2.trans_lt hr) hft0

private lemma induction_mathiasPangSeq {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsPMatrix) (hnondiag : ∃ i j : ι, i ≠ j ∧ A i j ≠ 0)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ (k : ℕ) (κ : Type) [Fintype κ] [Nonempty κ] (f : κ ↪ ι),
      Fintype.card κ = k + 1 →
        mathiasPangSeq A lam k ≤ (A.submatrix f f).pMatrixConstant := by
  classical
  have hσ_pos : 0 < minPrincipalEigenvalue A := minPrincipalEigenvalue_pos_of_isPMatrix hA
  have hm_pos : 0 < nondiagonalOffDiagMax A := nondiagonalOffDiagMax_pos hnondiag
  have hh_pos : 0 < nondiagonalScaleRatio A := div_pos (sq_pos_of_pos hm_pos) hσ_pos
  have hroots_A : ∀ (κ : Type) [Fintype κ] (f : κ ↪ ι)
      (α : Finset κ) (μ : ℝ), α.Nonempty →
        (principalSubmatrix (A.submatrix f f) α).charpoly.IsRoot μ →
          minPrincipalEigenvalue A ≤ μ := by
    intro κ _ f α μ hα hroot
    let s : Finset ι := α.map f
    have hs : s.Nonempty := hα.map
    let e : α ≃ s := Equiv.ofBijective
      (fun a : α ↦ (⟨f a.1, Finset.mem_map_of_mem f a.2⟩ : s))
      ⟨fun a b hab ↦ Subtype.ext (f.injective (Subtype.mk.inj hab)),
       fun ⟨y, hy⟩ ↦ let ⟨a, ha, hfa⟩ := Finset.mem_map.mp hy; ⟨⟨a, ha⟩, Subtype.ext hfa⟩⟩
    have hsub_eq : principalSubmatrix (A.submatrix f f) α =
        (principalSubmatrix A s).submatrix e e := by
      ext a b; rfl
    have hroot_s : (principalSubmatrix A s).charpoly.IsRoot μ := by
      rw [hsub_eq, isRoot_charpoly_iff_exists_mulVec_eq_smul] at hroot
      rw [isRoot_charpoly_iff_exists_mulVec_eq_smul]
      obtain ⟨v, hv_ne, hv_eig⟩ := hroot
      refine ⟨v ∘ e.symm, fun h0 ↦ hv_ne (funext fun a ↦ by
        simpa using congrFun h0 (e a)), ?_⟩
      ext s₀
      obtain ⟨a, rfl⟩ := e.surjective s₀
      have hrow := congrFun hv_eig a
      simp only [mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply,
        Pi.smul_apply, smul_eq_mul] at hrow ⊢
      have hsum : ∑ j : s, (principalSubmatrix A s) (e a) j * v (e.symm j) =
          ∑ b : α, (principalSubmatrix A s) (e a) (e b) * v b := by
        simpa using (e.sum_comp fun j : s ↦ (principalSubmatrix A s) (e a) j * v (e.symm j)).symm
      rw [hsum]
      simpa only [Equiv.symm_apply_apply] using hrow
    have hmem : μ ∈ principalSubmatrixRealEigenvalues A := by
      unfold principalSubmatrixRealEigenvalues
      rw [Finset.mem_biUnion]
      refine ⟨⟨s, hs⟩, Finset.mem_univ _, ?_⟩
      rwa [Multiset.mem_toFinset, Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero]
    exact Finset.inf'_le id hmem
  intro k
  induction k with
  | zero =>
    intro κ _ _ f hcard
    obtain ⟨a₀⟩ := ‹Nonempty κ›
    have huniq : ∀ a : κ, a = a₀ := by
      intro a
      by_contra hne
      have h2 : 2 ≤ Fintype.card κ := Fintype.one_lt_card_iff.mpr ⟨a, a₀, hne⟩
      omega
    refine le_pMatrixConstant_of_forall_sphere (A.submatrix f f) fun z hz ↦ ?_
    have hz_abs : |z a₀| = 1 := by
      have hle : |z a₀| ≤ 1 := by simpa [Real.norm_eq_abs, hz] using norm_le_pi_norm z a₀
      have hge : 1 ≤ |z a₀| := by
        rw [← hz, pi_norm_le_iff_of_nonneg (abs_nonneg _)]
        intro a; rw [huniq a, Real.norm_eq_abs]
      linarith
    have hz_sq : z a₀ ^ 2 = 1 := by nlinarith [sq_abs (z a₀)]
    have hdiag_mem : A (f a₀) (f a₀) ∈ principalSubmatrixRealEigenvalues A :=
      diag_mem_principalSubmatrixRealEigenvalues A (f a₀)
    have hσ_le : minPrincipalEigenvalue A ≤ A (f a₀) (f a₀) :=
      Finset.inf'_le id hdiag_mem
    have ht0_le : mathiasPangSeq A lam 0 ≤ minPrincipalEigenvalue A := min_le_left _ _
    have hterm : A (f a₀) (f a₀) ≤ z a₀ * ((A.submatrix f f) *ᵥ z) a₀ := by
      have hmv : ((A.submatrix f f) *ᵥ z) a₀ = A (f a₀) (f a₀) * z a₀ := by
        simp only [mulVec, dotProduct, Matrix.submatrix_apply]
        rw [Finset.sum_eq_single a₀]
        · intro a _ ha; exact absurd (huniq a) ha
        · intro h; exact absurd (Finset.mem_univ a₀) h
      rw [hmv]
      nlinarith [hA.diag_pos (f a₀)]
    exact ht0_le.trans (hσ_le.trans (hterm.trans (le_quadMax (A.submatrix f f) z a₀)))
  | succ k ih =>
    intro κ _ _ f hcard
    set B : Matrix κ κ ℝ := A.submatrix f f
    have hB : B.IsPMatrix := hA.submatrix_injective f.injective
    refine le_pMatrixConstant_of_forall_sphere B fun z hz ↦ ?_
    by_contra hlt
    push Not at hlt
    have hlt_all : ∀ i : κ, z i * (B *ᵥ z) i < mathiasPangSeq A lam (k + 1) := by
      intro i; exact (le_quadMax B z i).trans_lt hlt
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i ↦ |z i|)
    have hj₀_min : ∀ i : κ, |z j₀| ≤ |z i| := fun i ↦ hj₀ ▸ Finset.inf'_le _ (Finset.mem_univ i)
    let μ : Finset κ := Finset.univ.erase j₀
    have hμ_card : Fintype.card μ = k + 1 := by
      simp [μ, hcard]
    have hμ_nonempty : Nonempty μ := Fintype.card_pos_iff.mp (by omega)
    let fμ : μ ↪ ι := ⟨fun a ↦ f a.1, fun a b hab ↦ Subtype.ext (f.injective hab)⟩
    have hIH : mathiasPangSeq A lam k ≤
        (B.submatrix (Subtype.val : μ → κ) (Subtype.val : μ → κ)).pMatrixConstant := by
      have heq : B.submatrix (Subtype.val : μ → κ) (Subtype.val : μ → κ) =
          A.submatrix fμ fμ := by ext a b; rfl
      rw [heq]
      exact ih μ fμ hμ_card
    let zμ : μ → ℝ := fun a ↦ z a.1
    have hzμ_norm : ‖zμ‖ = 1 := by
      apply le_antisymm
      · rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro a; simpa [zμ, Real.norm_eq_abs, hz] using norm_le_pi_norm z a.1
      · obtain ⟨i₁, _, hi₁⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ |z i|)
        have hi₁_abs : |z i₁| = 1 := by
          have h1 : ‖z‖ ≤ |z i₁| := by
            rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
            intro i
            rw [Real.norm_eq_abs, ← hi₁]
            exact Finset.le_sup' (fun j : κ ↦ |z j|) (Finset.mem_univ i)
          have h2 : |z i₁| ≤ 1 := by simpa [Real.norm_eq_abs, hz] using norm_le_pi_norm z i₁
          linarith [hz]
        by_cases hi₁_j₀ : i₁ = j₀
        · subst hi₁_j₀
          obtain ⟨a₁⟩ := hμ_nonempty
          have ha₁_le : |z a₁.1| ≤ 1 := by
            simpa [Real.norm_eq_abs, hz] using norm_le_pi_norm z a₁.1
          have ha₁_ge : 1 ≤ |z a₁.1| := hi₁_abs ▸ hj₀_min a₁.1
          exact le_trans (by simp [zμ, Real.norm_eq_abs]; linarith) (norm_le_pi_norm zμ a₁)
        · have ha₁_mem : i₁ ∈ μ := Finset.mem_erase.mpr ⟨hi₁_j₀, Finset.mem_univ i₁⟩
          exact le_trans (by simp [zμ, Real.norm_eq_abs, hi₁_abs])
            (norm_le_pi_norm zμ ⟨i₁, ha₁_mem⟩)
    obtain ⟨r, _, hr⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun a : μ ↦ zμ a * ((B.submatrix Subtype.val Subtype.val) *ᵥ zμ) a)
    have hr_ge_tk : mathiasPangSeq A lam k ≤
        zμ r * ((B.submatrix Subtype.val Subtype.val) *ᵥ zμ) r := by
      rw [← hr, ← quadMax_def]
      exact hIH.trans (by simpa [hzμ_norm] using
        (B.submatrix Subtype.val Subtype.val).pMatrixConstant_mul_norm_sq_le_quadMax zμ)
    have hsplit_r : z r.1 * (B *ᵥ z) r.1 =
        zμ r * ((B.submatrix Subtype.val Subtype.val) *ᵥ zμ) r + z r.1 * B r.1 j₀ * z j₀ := by
      have hrow : (B *ᵥ z) r.1 =
          ((B.submatrix Subtype.val Subtype.val) *ᵥ zμ) r + B r.1 j₀ * z j₀ := by
        simp only [mulVec, dotProduct, Matrix.submatrix_apply, zμ]
        rw [← Finset.add_sum_erase Finset.univ (fun j ↦ B r.1 j * z j) (Finset.mem_univ j₀),
          add_comm]
        congr 1
        exact (Finset.sum_coe_sort μ (fun j ↦ B r.1 j * z j)).symm
      rw [hrow]; simp only [zμ]; ring
    have hr_ne_j₀ : r.1 ≠ j₀ := (Finset.mem_erase.mp r.2).1
    have hBrj_le : |B r.1 j₀| ≤ nondiagonalOffDiagMax A :=
      abs_apply_le_nondiagonalOffDiagMax A (f.injective.ne hr_ne_j₀)
    have hzr_le1 : |z r.1| ≤ 1 := by
      simpa [Real.norm_eq_abs, hz] using norm_le_pi_norm z r.1
    have hrem_abs : |z r.1 * B r.1 j₀ * z j₀| ≤ nondiagonalOffDiagMax A * |z j₀| := by
      rw [abs_mul, abs_mul]
      calc
        |z r.1| * |B r.1 j₀| * |z j₀| ≤ 1 * nondiagonalOffDiagMax A * |z j₀| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hzr_le1 hBrj_le (abs_nonneg _) zero_le_one) (abs_nonneg _)
        _ = nondiagonalOffDiagMax A * |z j₀| := by ring
    set θ : ℝ := max lam (1 - lam)
    have hθ_ge : 1 - lam ≤ θ := le_max_right _ _
    have htk1_le : mathiasPangSeq A lam (k + 1) ≤ (1 - θ) * mathiasPangSeq A lam k :=
      mathiasPangSeq_succ_le_one_sub_max hA hnondiag hlam k
    have hmj_gt : θ * mathiasPangSeq A lam k < nondiagonalOffDiagMax A * |z j₀| := by
      have h1 : z r.1 * (B *ᵥ z) r.1 < mathiasPangSeq A lam (k + 1) := hlt_all r.1
      have h2 : -(nondiagonalOffDiagMax A * |z j₀|) ≤ z r.1 * B r.1 j₀ * z j₀ :=
        (abs_le.mp hrem_abs).1
      linarith
    obtain ⟨htk_pos, _⟩ := mathiasPangSeq_pos_and_le hA hnondiag hlam k
    obtain ⟨htk1_pos, _⟩ := mathiasPangSeq_pos_and_le hA hnondiag hlam (k + 1)
    have hxj_gt : ((1 - lam) * mathiasPangSeq A lam k) / nondiagonalOffDiagMax A < |z j₀| := by
      rw [div_lt_iff₀ hm_pos, mul_comm]
      have h1 : (1 - lam) * mathiasPangSeq A lam k ≤ θ * mathiasPangSeq A lam k :=
        mul_le_mul_of_nonneg_right hθ_ge htk_pos.le
      linarith
    have hx_gt_all : ∀ i : κ,
        ((1 - lam) * mathiasPangSeq A lam k) / nondiagonalOffDiagMax A < |z i| :=
      fun i ↦ hxj_gt.trans_le (hj₀_min i)
    -- Sign-conjugate `B` by `s_i = sign(z_i)` and evaluate on `x_i = |z_i| > 0`
    let s : κ → ℝ := fun i ↦ if 0 ≤ z i then 1 else -1
    have hs : ∀ i, s i = 1 ∨ s i = -1 := fun i ↦ by
      dsimp only [s]; split_ifs <;> simp
    have hs_mul_abs : ∀ i, s i * |z i| = z i := fun i ↦ by
      dsimp only [s]; split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · push Not at h; rw [abs_of_neg h]; ring
    let B' : Matrix κ κ ℝ := diagonal s * B * diagonal s
    let x : κ → ℝ := fun i ↦ |z i|
    have hx_pos : ∀ i, 0 < x i := fun i ↦
      lt_trans (div_pos (mul_pos (sub_pos.mpr hlam.2) htk_pos) hm_pos) (hx_gt_all i)
    have hB'x_lt : ∀ i, (B' *ᵥ x) i < minPrincipalEigenvalue A * x i := by
      intro i
      have hdiag_x : diagonal s *ᵥ x = z := by
        ext j; rw [mulVec_diagonal]; exact hs_mul_abs j
      have hrow_eq : x i * (B' *ᵥ x) i = z i * (B *ᵥ z) i := by
        have hmv : (B' *ᵥ x) i = s i * (B *ᵥ z) i := by
          simp only [B', ← Matrix.mulVec_mulVec, hdiag_x, mulVec_diagonal]
        rw [hmv]
        calc
          x i * (s i * (B *ᵥ z) i) = (s i * x i) * (B *ᵥ z) i := by ring
          _ = z i * (B *ᵥ z) i := by rw [hs_mul_abs i]
      have h1 : x i * (B' *ᵥ x) i < mathiasPangSeq A lam (k + 1) := by
        rw [hrow_eq]; exact hlt_all i
      have h2 : mathiasPangSeq A lam (k + 1) ≤ minPrincipalEigenvalue A * x i ^ 2 := by
        have hxi_ge : ((1 - lam) * mathiasPangSeq A lam k) / nondiagonalOffDiagMax A ≤ x i :=
          (hx_gt_all i).le
        have hsq : (((1 - lam) * mathiasPangSeq A lam k) / nondiagonalOffDiagMax A) ^ 2 ≤ x i ^ 2 :=
          sq_le_sq.mpr (by
            rw [abs_of_nonneg (div_nonneg (mul_nonneg (sub_pos.mpr hlam.2).le htk_pos.le)
              hm_pos.le), abs_of_pos (hx_pos i)]
            exact hxi_ge)
        have hident : mathiasPangSeq A lam (k + 1) =
            minPrincipalEigenvalue A *
              (((1 - lam) * mathiasPangSeq A lam k) / nondiagonalOffDiagMax A) ^ 2 := by
          simp only [mathiasPangSeq, nondiagonalScaleRatio]
          field_simp
        rw [hident]
        exact mul_le_mul_of_nonneg_left hsq hσ_pos.le
      nlinarith [hx_pos i]
    -- Choose `ε > 0` small enough so `(B' - (σ(A) - ε) I) *ᵥ x < 0` while `B' - (σ(A) - ε) I` is P
    let gaps : Finset ℝ := Finset.univ.image fun i : κ ↦
      minPrincipalEigenvalue A - (B' *ᵥ x) i / x i
    have hgaps_ne : gaps.Nonempty := Finset.univ_nonempty.image _
    set ε : ℝ := min 1 ((gaps.inf' hgaps_ne id) / 2)
    have hinf_pos : 0 < gaps.inf' hgaps_ne id := by
      rw [Finset.lt_inf'_iff]
      intro g hg
      rw [Finset.mem_image] at hg
      obtain ⟨i, _, rfl⟩ := hg
      have hdiv : (B' *ᵥ x) i / x i < minPrincipalEigenvalue A :=
        (div_lt_iff₀ (hx_pos i)).mpr (hB'x_lt i)
      dsimp only [id]
      linarith
    have hε_pos : 0 < ε := lt_min zero_lt_one (half_pos hinf_pos)
    obtain ⟨hB'_isP, hB'_roots⟩ := sign_diag_conj_isPMatrix_and_roots hB hs
    have hshift_isP : (B' - (minPrincipalEigenvalue A - ε) • (1 : Matrix κ κ ℝ)).IsPMatrix := by
      refine sub_smul_one_isPMatrix_of_lt_roots hB'_isP hσ_pos ?_ (by linarith)
      intro α μ hα hroot
      exact hroots_A κ f α μ hα (hB'_roots α μ hroot)
    have hx_ne : x ≠ 0 := fun hx0 ↦ (hx_pos (Classical.arbitrary κ)).ne' (congrFun hx0 _)
    obtain ⟨i₀, hi₀_pos⟩ := hshift_isP.exists_mul_mulVec_pos hx_ne
    have hmv_neg : ((B' - (minPrincipalEigenvalue A - ε) • (1 : Matrix κ κ ℝ)) *ᵥ x) i₀ < 0 := by
      simp only [sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have hε_lt : ε < minPrincipalEigenvalue A - (B' *ᵥ x) i₀ / x i₀ := by
        have h1 : ε ≤ (gaps.inf' hgaps_ne id) / 2 := min_le_right _ _
        have h2 : gaps.inf' hgaps_ne id ≤ minPrincipalEigenvalue A - (B' *ᵥ x) i₀ / x i₀ :=
          Finset.inf'_le id (Finset.mem_image_of_mem _ (Finset.mem_univ i₀))
        linarith [half_lt_self hinf_pos]
      have h3 : ε * x i₀ < minPrincipalEigenvalue A * x i₀ - (B' *ᵥ x) i₀ := by
        have hε' : ε < (minPrincipalEigenvalue A * x i₀ - (B' *ᵥ x) i₀) / x i₀ := by
          rw [sub_div, mul_div_cancel_right₀ _ (hx_pos i₀).ne']
          exact hε_lt
        exact (lt_div_iff₀ (hx_pos i₀)).mp hε'
      rw [sub_mul]
      linarith
    have hprod_neg : x i₀ *
        ((B' - (minPrincipalEigenvalue A - ε) • (1 : Matrix κ κ ℝ)) *ᵥ x) i₀ < 0 :=
      mul_neg_of_pos_of_neg (hx_pos i₀) hmv_neg
    linarith

private lemma pMatrixConstant_submatrix_equiv {κ ι : Type*} [Fintype κ] [Fintype ι]
    [Nonempty κ] [Nonempty ι] (A : Matrix ι ι ℝ) (e : κ ≃ ι) :
    (A.submatrix e e).pMatrixConstant = A.pMatrixConstant := by
  apply le_antisymm
  · refine le_pMatrixConstant_of_forall_sphere A fun z hz ↦ ?_
    have hze : ‖z ∘ e‖ = 1 := by
      apply le_antisymm
      · rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro a; simpa [Real.norm_eq_abs, hz] using norm_le_pi_norm z (e a)
      · rw [← hz, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
        intro i; simpa using norm_le_pi_norm (z ∘ e) (e.symm i)
    refine (pMatrixConstant_le_quadMax_of_norm_eq_one (A.submatrix e e) hze).trans ?_
    rw [quadMax_le_iff]
    intro a
    have hmv : ((A.submatrix e e) *ᵥ (z ∘ e)) a = (A *ᵥ z) (e a) := by
      simp only [mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply]
      exact e.sum_comp fun j : ι ↦ A (e a) j * z j
    rw [hmv]
    exact le_quadMax A z (e a)
  · refine le_pMatrixConstant_of_forall_sphere (A.submatrix e e) fun z hz ↦ ?_
    have hze : ‖z ∘ e.symm‖ = 1 := by
      apply le_antisymm
      · rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro i; simpa [Real.norm_eq_abs, hz] using norm_le_pi_norm z (e.symm i)
      · rw [← hz, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
        intro a; simpa using norm_le_pi_norm (z ∘ e.symm) (e a)
    refine (pMatrixConstant_le_quadMax_of_norm_eq_one A hze).trans ?_
    rw [quadMax_le_iff]
    intro i
    have hmv : (A *ᵥ (z ∘ e.symm)) i = ((A.submatrix e e) *ᵥ z) (e.symm i) := by
      simp only [mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply]
      simpa using (e.sum_comp fun j : ι ↦ A i j * z (e.symm j)).symm
    rw [hmv]
    have hval : (z ∘ e.symm) i * ((A.submatrix e e) *ᵥ z) (e.symm i) =
        z (e.symm i) * ((A.submatrix e e) *ᵥ z) (e.symm i) := rfl
    rw [hval]
    exact le_quadMax (A.submatrix e e) z (e.symm i)

/-- Recursive lower bound `β(A) ≥ t_n` (`main.tex:441-454`) for every nondiagonal P-matrix `A`
and `λ ∈ (0, 1)`, where `n = Fintype.card ι`. -/
theorem pMatrixConstant_ge_mathiasPangSeq {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsPMatrix) (hnondiag : ∃ i j : ι, i ≠ j ∧ A i j ≠ 0)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    mathiasPangSeq A lam (Fintype.card ι - 1) ≤ A.pMatrixConstant := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hcard : Fintype.card (Fin (Fintype.card ι)) = (Fintype.card ι - 1) + 1 := by
    have hpos : 0 < Fintype.card ι := Fintype.card_pos
    simp; omega
  have hsub := induction_mathiasPangSeq hA hnondiag hlam (Fintype.card ι - 1)
    (Fin (Fintype.card ι)) e.toEmbedding hcard
  have heq : (A.submatrix e.toEmbedding e.toEmbedding).pMatrixConstant = A.pMatrixConstant :=
    pMatrixConstant_submatrix_equiv A e
  rwa [heq] at hsub

end NondiagonalLowerBound

/-! ### 3. Corollary 3.2 (H-matrix lower bound on `β(A)`) and errata counterexample -/

section HMatrixCorollary

/-- H-matrix lower bound (`main.tex:456-470`): for an H-matrix `A` with positive diagonal entries
and any vector `e > 0`, `e_1 = Ā⁻¹ e > 0` and
`β(A) ≥ (min_i e_i)(min_i (e_1)_i) / (max_j (e_1)_j)^2`. -/
theorem hMatrix_comparison_inv_pos_and_pMatrixConstant_ge
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHMatrix) (hdiag : ∀ i, 0 < A i i)
    {e : ι → ℝ} (he : ∀ i, 0 < e i) :
    let e₁ : ι → ℝ := A.comparisonMatrix⁻¹ *ᵥ e
    (∀ i, 0 < e₁ i) ∧
      (Finset.univ.inf' Finset.univ_nonempty e * Finset.univ.inf' Finset.univ_nonempty e₁) /
        (Finset.univ.sup' Finset.univ_nonempty e₁) ^ 2 ≤ A.pMatrixConstant :=
  ⟨fun i ↦ hA.comparisonMatrix_inv_mulVec_pos he i,
    hA.pMatrixConstant_ge_of_diag_pos hdiag he⟩

/-- **Errata counterexample (`main.tex:468`)**: for `A = diagonal ![1, 2]` (an H-matrix with
positive diagonals and `β(A) = 1`) and `e = ![2, 2] > 0`, we have `e₁ = Ā⁻¹ e = ![2, 1]`, so
`(min_i e_i)(min_i (e_1)_i) / (min_j (e_1)_j)^2 = 2 > 1 = β(A)`, refuting the printed
`(min_j (e_1)_j)^2` denominator in `main.tex:468`. -/
theorem counterexample_hmatrix_min_denom :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (e : Fin 2 → ℝ),
      A.IsHMatrix ∧ (∀ i, 0 < A i i) ∧ (∀ i, 0 < e i) ∧
        let e₁ : Fin 2 → ℝ := A.comparisonMatrix⁻¹ *ᵥ e
        A.pMatrixConstant <
          (Finset.univ.inf' Finset.univ_nonempty e * Finset.univ.inf' Finset.univ_nonempty e₁) /
            (Finset.univ.inf' Finset.univ_nonempty e₁) ^ 2 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 2]
  let e : Fin 2 → ℝ := ![2, 2]
  have hH : A.IsHMatrix := by
    rw [isHMatrix_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hdiag : ∀ i, 0 < A i i := by
    intro i; fin_cases i <;> norm_num [A]
  have he : ∀ i, 0 < e i := by
    intro i; fin_cases i <;> norm_num [e]
  have hβ : A.pMatrixConstant = 1 := by
    rw [pMatrixConstant_diagonal (fun i ↦ by fin_cases i <;> norm_num)]
    apply le_antisymm
    · exact (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 2))).trans_eq (by simp)
    · rw [Finset.le_inf'_iff]; intro i _; fin_cases i <;> norm_num
  have hcomp_inv : A.comparisonMatrix⁻¹ = diagonal ![1, (1 / 2 : ℝ)] := by
    have hcomp : A.comparisonMatrix = diagonal ![1, 2] := by
      rw [comparisonMatrix_diagonal]
      ext i j; by_cases hij : i = j
      · subst hij; fin_cases i <;> norm_num
      · simp [hij]
    rw [hcomp]
    refine Matrix.inv_eq_right_inv ?_
    rw [diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij; fin_cases i <;> norm_num
    · simp [hij]
  refine ⟨A, e, hH, hdiag, he, ?_⟩
  dsimp only
  have he₁_val : A.comparisonMatrix⁻¹ *ᵥ e = ![2, 1] := by
    rw [hcomp_inv]
    ext i; fin_cases i <;> simp [e, mulVec_diagonal]
  rw [he₁_val, hβ]
  have hmin_e : Finset.univ.inf' Finset.univ_nonempty e = 2 := by
    apply le_antisymm
    · exact (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 2))).trans_eq (by simp [e])
    · rw [Finset.le_inf'_iff]; intro i _; fin_cases i <;> norm_num [e]
  have hmin_e₁ : Finset.univ.inf' Finset.univ_nonempty (![(2 : ℝ), 1]) = 1 := by
    apply le_antisymm
    · exact (Finset.inf'_le _ (Finset.mem_univ (1 : Fin 2))).trans_eq (by simp)
    · rw [Finset.le_inf'_iff]; intro i _; fin_cases i <;> norm_num
  rw [hmin_e, hmin_e₁]
  norm_num

end HMatrixCorollary

end Papers.arxiv_2209_00377

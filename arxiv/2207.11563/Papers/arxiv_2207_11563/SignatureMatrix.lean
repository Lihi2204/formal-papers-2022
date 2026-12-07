/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sona Pavlikova, Daniel Sevcovic, "On the
   Moore-Penrose pseudo-inversion of block symmetric matrices and its application in the graph
   theory", arXiv:2207.11563 (v2), https://arxiv.org/abs/2207.11563. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SpectralPseudoinverse
public import PaperLib.Combinatorics.Discrepancy.Basic
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import PaperLib.Combinatorics.SpectralGraph.BipartiteSpectrum
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Signature Matrices, Moore–Penrose Algebra, and Pseudo-Invertible Real Symmetric Matrices

This module establishes the real Moore–Penrose pseudoinverse calculus, entrywise `ℓ¹` matrix norm,
and positive/negative pseudo-invertibility via `±1` diagonal signature matrices for symmetric
matrices from `arXiv:2207.11563v2`. All declarations are exported in
`namespace Papers.«arxiv-2207.11563»`.

## Main declarations

* Real Moore–Penrose identities: `isSymm_pinv`, `pinv_transpose`, `commute_pinv_of_isSymm`,
  `pinv_mul_mul_self_of_isSymm`, `mul_self_mul_pinv_of_isSymm`,
  `pinv_eq_hermitianPseudoInverse`, `pinv_neg`, `pinv_smul`, `diagonal_sign_mul_self`,
  `pinv_diagonal_sign_mul`, `pinv_diagonal_sign_conj`, `pinv_submatrix_equiv`, `pinv_kronecker`,
  `pinv_const_ones`, `pinv_fromBlocks_diag`, `pinv_fromBlocks_offDiag`,
  `mem_spectrum_real_pinv_iff_of_isSymm`.
* `entrywiseL1Norm`: entrywise `ℓ¹` norm `∑ i, ∑ j, |B i j|` with sign-conjugation invariance
  (`entrywiseL1Norm_diagonal_sign_mul`, `norm_mulVec_le_entrywiseL1Norm_mul`).
* `IsPosPseudoInvertible`, `IsNegPseudoInvertible`: positive and negative pseudo-invertibility
  of real symmetric matrices via `±1` diagonal signature conjugation.
* `norm_pinv_mulVec_mulVec_le`, `IsPosPseudoInvertible.norm_pinv_mulVec_mulVec_le`,
  `IsNegPseudoInvertible.norm_pinv_mulVec_mulVec_le`, `norm_le_entrywiseL1Norm_inv_mul`:
  monotone-type `ℓ∞` estimate for positively/negatively pseudo-invertible matrices and its
  invertible case.
* `diagonal_conj_pinv_eq_neg`, `eigenvalues₀_rev_eq_neg_of_diagonal_sign`,
  `diagonal_mul_conj_eq_neg_of_pos_neg`, `isSymm_eigenvalues₀_rev_of_pos_neg`,
  `mem_spectrum_neg_iff_of_pos_neg`: cancellation identity and spectral symmetry for
  simultaneously positively and negatively pseudo-invertible matrices.
* `involution_of_nonneg_pos_pseudoInvertible`, `involution_of_nonneg_neg_pseudoInvertible`:
  matrix-level involution for nonnegative pseudo-invertible matrices.
* `exists_fin_two_pos_neg_pseudoInvertible_witness`: non-degenerate `Fin 2` non-vacuity witness
  jointly exhibiting positive/negative pseudo-invertibility, the `ℓ∞` estimate, and spectral
  symmetry.

## Source correspondence

Corresponds to `arXiv:2207.11563v2` (`paper-bw.tex`), with all
declarations in `Papers.«arxiv-2207.11563»`:
* `ll. 113–129` (`\ref{MP}`, `\ref{MPmn}`): `isSymm_pinv`, `commute_pinv_of_isSymm`,
  `pinv_mul_mul_self_of_isSymm`, `mul_self_mul_pinv_of_isSymm`, `pinv_eq_hermitianPseudoInverse`.
* `\label{def:pseudoinv-matrix}` (`ll. 280–282`): `IsPosPseudoInvertible`,
  `IsNegPseudoInvertible`, and their `@[simp, grind =]` / `@[grind =]` / `_def` APIs.
* `\label{monotone}` (`ll. 290–302`): `norm_pinv_mulVec_mulVec_le`,
  `IsPosPseudoInvertible.norm_pinv_mulVec_mulVec_le`,
  `IsNegPseudoInvertible.norm_pinv_mulVec_mulVec_le`, `norm_le_entrywiseL1Norm_inv_mul`.
* `\label{symmetric}` (`ll. 321–329`): `diagonal_conj_pinv_eq_neg`,
  `eigenvalues₀_rev_eq_neg_of_diagonal_sign`, `isSymm_eigenvalues₀_rev_of_pos_neg`,
  `mem_spectrum_neg_iff_of_pos_neg`.
* Eq. `(\ref{bipartite-matrix})` (`ll. 393–408`): `pinv_fromBlocks_offDiag`.
-/

public section

namespace Papers.arxiv_2207_11563

open Matrix
open scoped Kronecker Matrix

/-! ### 1. Real Moore–Penrose Algebra and Signature Conjugation -/

section RealMoorePenrose

variable {m n p q m' n' : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q]
  [Fintype m'] [Fintype n']

/-- On `ℝ`, the transpose of the Moore–Penrose pseudoinverse equals the pseudoinverse of the
transpose. -/
@[scoped simp]
theorem pinv_transpose (A : Matrix m n ℝ) : Aᵀ.pinv = A.pinvᵀ := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using pinv_conjTranspose A

/-- The Moore–Penrose pseudoinverse of a real symmetric matrix is symmetric. -/
theorem isSymm_pinv {A : Matrix n n ℝ} (hA : A.IsSymm) : A.pinv.IsSymm := by
  rw [IsSymm, ← pinv_transpose, hA.eq]

/-- Every real symmetric matrix commutes with its Moore–Penrose pseudoinverse. -/
theorem commute_pinv_of_isSymm {A : Matrix n n ℝ} (hA : A.IsSymm) : Commute A A.pinv := by
  have h1 : (A * A.pinv)ᵀ = A * A.pinv := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using (isHermitian_mul_pinv A).eq
  have h2 : (A * A.pinv)ᵀ = A.pinv * A := by
    rw [transpose_mul, (isSymm_pinv hA).eq, hA.eq]
  rw [Commute, SemiconjBy]
  exact h1.symm.trans h2

/-- For a real symmetric matrix `A`, `A.pinv * A * A = A`. -/
theorem pinv_mul_mul_self_of_isSymm {A : Matrix n n ℝ} (hA : A.IsSymm) :
    A.pinv * A * A = A := by
  rw [← (commute_pinv_of_isSymm hA).eq, mul_pinv_mul_self]

/-- For a real symmetric matrix `A`, `A * A * A.pinv = A`. -/
theorem mul_self_mul_pinv_of_isSymm {A : Matrix n n ℝ} (hA : A.IsSymm) :
    A * A * A.pinv = A := by
  rw [Matrix.mul_assoc, (commute_pinv_of_isSymm hA).eq, ← Matrix.mul_assoc, mul_pinv_mul_self]

/-- For a real Hermitian (equivalently, symmetric) matrix, the algebraic Moore–Penrose
pseudoinverse `Matrix.pinv` coincides with `Matrix.hermitianPseudoInverse`. -/
theorem pinv_eq_hermitianPseudoInverse [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.IsHermitian) : A.pinv = A.hermitianPseudoInverse :=
  eq_hermitianPseudoInverse_of_penrose hA (mul_pinv_mul_self A) (pinv_mul_self_mul_pinv A)
    (isHermitian_mul_pinv A) (isHermitian_pinv_mul A)

/-- Negation commutes with the Moore–Penrose pseudoinverse: `(-A).pinv = -A.pinv`. -/
@[scoped simp]
theorem pinv_neg (A : Matrix m n ℝ) : (-A).pinv = -A.pinv := by
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  have h3 : (A * A.pinv).IsHermitian := isHermitian_mul_pinv A
  have h4 : (A.pinv * A).IsHermitian := isHermitian_pinv_mul A
  rw [isMoorePenroseInverse_iff]
  exact ⟨by simp, by simp, by simpa using h3, by simpa using h4⟩

/-- Scalar multiplication transforms under Moore–Penrose pseudoinversion by
`(c • A).pinv = c⁻¹ • A.pinv`. -/
theorem pinv_smul (c : ℝ) (A : Matrix m n ℝ) : (c • A).pinv = c⁻¹ • A.pinv := by
  by_cases hc : c = 0
  · subst hc; simp
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  have hL : (c • A) * (c⁻¹ • A.pinv) = A * A.pinv := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]
  have hR : (c⁻¹ • A.pinv) * (c • A) = A.pinv * A := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hL, Matrix.mul_smul, mul_pinv_mul_self]
  · rw [hR, Matrix.mul_smul, pinv_mul_self_mul_pinv]
  · rw [hL]; exact isHermitian_mul_pinv A
  · rw [hR]; exact isHermitian_pinv_mul A

/-- A `±1` diagonal signature matrix is self-inverse: `diagonal s * diagonal s = 1`. -/
theorem diagonal_sign_mul_self [DecidableEq n] {s : n → ℝ} (hs : Discrepancy.IsSignVector s) :
    diagonal s * diagonal s = 1 := by
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  ext i
  rcases hs i with h | h <;> simp [h]

/-- Rectangular signature transformation rule for `Matrix.pinv`: if `s₁` and `s₂` are `±1` sign
vectors, then `(diagonal s₁ * A * diagonal s₂).pinv = diagonal s₂ * A.pinv * diagonal s₁`. -/
theorem pinv_diagonal_sign_mul [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ)
    {s₁ : m → ℝ} {s₂ : n → ℝ} (hs₁ : Discrepancy.IsSignVector s₁)
    (hs₂ : Discrepancy.IsSignVector s₂) :
    (diagonal s₁ * A * diagonal s₂).pinv = diagonal s₂ * A.pinv * diagonal s₁ := by
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  set D₁ : Matrix m m ℝ := diagonal s₁
  set D₂ : Matrix n n ℝ := diagonal s₂
  have hD₁ : D₁ * D₁ = 1 := diagonal_sign_mul_self hs₁
  have hD₂ : D₂ * D₂ = 1 := diagonal_sign_mul_self hs₂
  have h1 : (D₁ * A * D₂) * (D₂ * A.pinv * D₁) = D₁ * (A * A.pinv) * D₁ := by
    calc (D₁ * A * D₂) * (D₂ * A.pinv * D₁)
        = D₁ * A * (D₂ * D₂) * A.pinv * D₁ := by simp only [Matrix.mul_assoc]
      _ = D₁ * (A * A.pinv) * D₁ := by rw [hD₂, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have h2 : (D₂ * A.pinv * D₁) * (D₁ * A * D₂) = D₂ * (A.pinv * A) * D₂ := by
    calc (D₂ * A.pinv * D₁) * (D₁ * A * D₂)
        = D₂ * A.pinv * (D₁ * D₁) * A * D₂ := by simp only [Matrix.mul_assoc]
      _ = D₂ * (A.pinv * A) * D₂ := by rw [hD₁, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc (D₁ * A * D₂) * (D₂ * A.pinv * D₁) * (D₁ * A * D₂)
        = (D₁ * (A * A.pinv) * D₁) * (D₁ * A * D₂) := by rw [h1]
      _ = D₁ * (A * A.pinv) * (D₁ * D₁) * A * D₂ := by simp only [Matrix.mul_assoc]
      _ = D₁ * (A * A.pinv * A) * D₂ := by rw [hD₁, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = D₁ * A * D₂ := by rw [mul_pinv_mul_self]
  · calc (D₂ * A.pinv * D₁) * (D₁ * A * D₂) * (D₂ * A.pinv * D₁)
        = (D₂ * (A.pinv * A) * D₂) * (D₂ * A.pinv * D₁) := by rw [h2]
      _ = D₂ * (A.pinv * A) * (D₂ * D₂) * A.pinv * D₁ := by simp only [Matrix.mul_assoc]
      _ = D₂ * (A.pinv * A * A.pinv) * D₁ := by
          rw [hD₂, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = D₂ * A.pinv * D₁ := by rw [pinv_mul_self_mul_pinv]
  · rw [h1, IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul,
      diagonal_transpose, ← conjTranspose_eq_transpose_of_trivial (A := A * A.pinv),
      (isHermitian_mul_pinv A).eq, ← Matrix.mul_assoc]
  · rw [h2, IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul,
      diagonal_transpose, ← conjTranspose_eq_transpose_of_trivial (A := A.pinv * A),
      (isHermitian_pinv_mul A).eq, ← Matrix.mul_assoc]

/-- Square signature-conjugation rule for `Matrix.pinv`:
`(diagonal s * A * diagonal s).pinv = diagonal s * A.pinv * diagonal s`. -/
theorem pinv_diagonal_sign_conj [DecidableEq n] (A : Matrix n n ℝ) {s : n → ℝ}
    (hs : Discrepancy.IsSignVector s) :
    (diagonal s * A * diagonal s).pinv = diagonal s * A.pinv * diagonal s :=
  pinv_diagonal_sign_mul A hs hs

/-- Reindexing rows and columns along equivalences commutes with `Matrix.pinv`. -/
theorem pinv_submatrix_equiv (A : Matrix m n ℝ) (e : m' ≃ m) (f : n' ≃ n) :
    (A.submatrix e f).pinv = A.pinv.submatrix f e := by
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  rw [isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [submatrix_mul_equiv, submatrix_mul_equiv, mul_pinv_mul_self]
  · rw [submatrix_mul_equiv, submatrix_mul_equiv, pinv_mul_self_mul_pinv]
  · rw [submatrix_mul_equiv, IsHermitian, conjTranspose_eq_transpose_of_trivial,
      transpose_submatrix, ← conjTranspose_eq_transpose_of_trivial (A := A * A.pinv),
      (isHermitian_mul_pinv A).eq]
  · rw [submatrix_mul_equiv, IsHermitian, conjTranspose_eq_transpose_of_trivial,
      transpose_submatrix, ← conjTranspose_eq_transpose_of_trivial (A := A.pinv * A),
      (isHermitian_pinv_mul A).eq]

/-- Moore–Penrose pseudoinversion distributes over Kronecker products:
`(A ⊗ₖ B).pinv = A.pinv ⊗ₖ B.pinv`. -/
theorem pinv_kronecker (A : Matrix m n ℝ) (B : Matrix p q ℝ) :
    (A ⊗ₖ B).pinv = A.pinv ⊗ₖ B.pinv := by
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  rw [isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← mul_kronecker_mul, ← mul_kronecker_mul, mul_pinv_mul_self, mul_pinv_mul_self]
  · rw [← mul_kronecker_mul, ← mul_kronecker_mul, pinv_mul_self_mul_pinv, pinv_mul_self_mul_pinv]
  · rw [← mul_kronecker_mul, IsHermitian, conjTranspose_kronecker, (isHermitian_mul_pinv A).eq,
      (isHermitian_mul_pinv B).eq]
  · rw [← mul_kronecker_mul, IsHermitian, conjTranspose_kronecker, (isHermitian_pinv_mul A).eq,
      (isHermitian_pinv_mul B).eq]

/-- Moore–Penrose pseudoinverse of the `k × k` all-ones matrix is `(k ^ 2 : ℝ)⁻¹ • allOnes`. -/
theorem pinv_const_ones (k : ℕ) :
    (Matrix.of fun _ _ : Fin k ↦ (1 : ℝ)).pinv =
      ((k : ℝ) ^ 2)⁻¹ • Matrix.of fun _ _ : Fin k ↦ (1 : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · ext i; exact Fin.elim0 i
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  let J : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  have hJJ : J * J = (k : ℝ) • J := by
    ext i j
    simp [J, Matrix.mul_apply, Finset.sum_const, nsmul_eq_mul]
  have hL : J * (((k : ℝ) ^ 2)⁻¹ • J) = (k : ℝ)⁻¹ • J := by
    rw [Matrix.mul_smul, hJJ, smul_smul]
    congr 1; field_simp
  have hR : (((k : ℝ) ^ 2)⁻¹ • J) * J = (k : ℝ)⁻¹ • J := by
    rw [Matrix.smul_mul, hJJ, smul_smul]
    congr 1; field_simp
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  rw [isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hL, Matrix.smul_mul, hJJ, smul_smul, inv_mul_cancel₀ hk0, one_smul]
  · rw [hR, Matrix.smul_mul, Matrix.mul_smul, hJJ, smul_smul, smul_smul]
    congr 1; field_simp
  · rw [hL, IsHermitian]
    ext i j; simp [J]
  · rw [hR, IsHermitian]
    ext i j; simp [J]

/-- Block-diagonal Moore–Penrose pseudoinverse:
`(fromBlocks A 0 0 B).pinv = fromBlocks A.pinv 0 0 B.pinv`. -/
@[scoped simp]
theorem pinv_fromBlocks_diag (A : Matrix m n ℝ) (B : Matrix p q ℝ) :
    (fromBlocks A (0 : Matrix m q ℝ) (0 : Matrix p n ℝ) B).pinv =
      fromBlocks A.pinv (0 : Matrix n p ℝ) (0 : Matrix q m ℝ) B.pinv := by
  classical
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  rw [isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [fromBlocks_multiply]
  · simp [fromBlocks_multiply]
  · rw [fromBlocks_multiply]
    simp only [Matrix.mul_zero, add_zero, Matrix.zero_mul, zero_add]
    exact IsHermitian.fromBlocks (isHermitian_mul_pinv A) conjTranspose_zero
      (isHermitian_mul_pinv B)
  · rw [fromBlocks_multiply]
    simp only [Matrix.mul_zero, add_zero, Matrix.zero_mul, zero_add]
    exact IsHermitian.fromBlocks (isHermitian_pinv_mul A) conjTranspose_zero
      (isHermitian_pinv_mul B)

/-- Off-diagonal block-symmetric Moore–Penrose pseudoinverse (bipartite block formula):
`(fromBlocks 0 K Kᵀ 0).pinv = fromBlocks 0 K.pinvᵀ K.pinv 0`. -/
@[scoped simp]
theorem pinv_fromBlocks_offDiag (K : Matrix m n ℝ) :
    (fromBlocks (0 : Matrix m m ℝ) K Kᵀ (0 : Matrix n n ℝ)).pinv =
      fromBlocks (0 : Matrix m m ℝ) K.pinvᵀ K.pinv (0 : Matrix n n ℝ) := by
  classical
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  rw [isMoorePenroseInverse_iff]
  have hKT : (Kᵀ * K.pinvᵀ).IsHermitian := by
    rw [← transpose_mul, IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_transpose]
    simpa only [conjTranspose_eq_transpose_of_trivial] using (isHermitian_pinv_mul K).eq.symm
  have hKT' : (K.pinvᵀ * Kᵀ).IsHermitian := by
    rw [← transpose_mul, IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_transpose]
    simpa only [conjTranspose_eq_transpose_of_trivial] using (isHermitian_mul_pinv K).eq.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero]
    rw [mul_pinv_mul_self, ← transpose_mul, ← transpose_mul, ← Matrix.mul_assoc,
      mul_pinv_mul_self]
  · rw [fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero]
    rw [pinv_mul_self_mul_pinv, ← transpose_mul, ← transpose_mul, ← Matrix.mul_assoc,
      pinv_mul_self_mul_pinv]
  · rw [fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero]
    exact IsHermitian.fromBlocks (isHermitian_mul_pinv K) conjTranspose_zero hKT
  · rw [fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero]
    exact IsHermitian.fromBlocks hKT' conjTranspose_zero (isHermitian_pinv_mul K)

end RealMoorePenrose

/-! ### 2. Nonzero Spectrum Correspondence for Real Symmetric Matrices -/

section SpectrumPinv

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma mem_spectrum_real_of_eigenvector {A : Matrix n n ℝ} {lam : ℝ} {v : n → ℝ}
    (hv : v ≠ 0) (heig : A *ᵥ v = lam • v) : lam ∈ spectrum ℝ A := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det]
  intro hunit
  have hker : (lam • (1 : Matrix n n ℝ) - A) *ᵥ v = 0 := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, heig, sub_self]
  exact hv (Matrix.eq_zero_of_mulVec_eq_zero hunit.ne_zero hker)

/-- For a real symmetric matrix `A` and any nonzero real `lam`, `lam⁻¹ ∈ spectrum ℝ A.pinv` if and
only if `lam ∈ spectrum ℝ A`. -/
theorem mem_spectrum_real_pinv_iff_of_isSymm {A : Matrix n n ℝ} (hA : A.IsSymm)
    {lam : ℝ} (hlam : lam ≠ 0) :
    lam⁻¹ ∈ spectrum ℝ A.pinv ↔ lam ∈ spectrum ℝ A := by
  have forward : ∀ {M : Matrix n n ℝ}, M.IsSymm → ∀ {μ : ℝ}, μ ≠ 0 →
      μ ∈ spectrum ℝ M → μ⁻¹ ∈ spectrum ℝ M.pinv := by
    intro M hM μ hμ hmem
    have hMH : M.IsHermitian := isHermitian_iff_isSymm.mpr hM
    rw [hMH.spectrum_real_eq_range_eigenvalues] at hmem
    obtain ⟨i, rfl⟩ := hmem
    set v : n → ℝ := ⇑(hMH.eigenvectorBasis i)
    have hv : v ≠ 0 :=
      (WithLp.ofLp_eq_zero 2).ne.2 (hMH.eigenvectorBasis.orthonormal.ne_zero i)
    have heig : M *ᵥ v = hMH.eigenvalues i • v := hMH.mulVec_eigenvectorBasis i
    have h1 : (hMH.eigenvalues i)⁻¹ • (M *ᵥ v) = v := by
      rw [heig, smul_smul, inv_mul_cancel₀ hμ, one_smul]
    have hpinv_eig : M.pinv *ᵥ v = (hMH.eigenvalues i)⁻¹ • v := by
      calc M.pinv *ᵥ v
          = M.pinv *ᵥ ((hMH.eigenvalues i)⁻¹ • (M *ᵥ v)) := by rw [h1]
        _ = (hMH.eigenvalues i)⁻¹ • ((M.pinv * M) *ᵥ v) := by
            rw [mulVec_smul, mulVec_mulVec]
        _ = (hMH.eigenvalues i)⁻¹ • ((M.pinv * M) *ᵥ ((hMH.eigenvalues i)⁻¹ • (M *ᵥ v))) := by
            rw [h1]
        _ = ((hMH.eigenvalues i)⁻¹ * (hMH.eigenvalues i)⁻¹) • ((M.pinv * M * M) *ᵥ v) := by
            rw [mulVec_smul, smul_smul, mulVec_mulVec, Matrix.mul_assoc]
        _ = ((hMH.eigenvalues i)⁻¹ * (hMH.eigenvalues i)⁻¹) • (M *ᵥ v) := by
            rw [pinv_mul_mul_self_of_isSymm hM]
        _ = (hMH.eigenvalues i)⁻¹ • v := by
            rw [heig, smul_smul, mul_assoc, inv_mul_cancel₀ hμ, mul_one]
    exact mem_spectrum_real_of_eigenvector hv hpinv_eig
  refine ⟨fun h ↦ ?_, forward hA hlam⟩
  have hinv := forward (isSymm_pinv hA) (inv_ne_zero hlam) h
  simpa only [inv_inv, pinv_pinv] using hinv

end SpectrumPinv

/-! ### 3. Entrywise `ℓ¹` Matrix Norm and Positive / Negative Pseudo-Invertibility -/

section EntrywiseL1Norm

variable {m n : Type*}

/-- Entrywise `ℓ¹` norm `∑ i, ∑ j, |B i j|` of a finite real matrix `B`. -/
def entrywiseL1Norm [Fintype m] [Fintype n] (B : Matrix m n ℝ) : ℝ :=
  ∑ i : m, ∑ j : n, |B i j|

/-- Definitional formula for `entrywiseL1Norm`. -/
theorem entrywiseL1Norm_def [Fintype m] [Fintype n] (B : Matrix m n ℝ) :
    entrywiseL1Norm B = ∑ i : m, ∑ j : n, |B i j| := by rw [entrywiseL1Norm]

/-- The entrywise `ℓ¹` matrix norm is always nonnegative. -/
theorem entrywiseL1Norm_nonneg [Fintype m] [Fintype n] (B : Matrix m n ℝ) :
    0 ≤ entrywiseL1Norm B :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Negating a matrix preserves its entrywise `ℓ¹` norm. -/
@[simp, grind =]
theorem entrywiseL1Norm_neg [Fintype m] [Fintype n] (B : Matrix m n ℝ) :
    entrywiseL1Norm (-B) = entrywiseL1Norm B := by
  simp [entrywiseL1Norm_def]

/-- Transposing a matrix preserves its entrywise `ℓ¹` norm. -/
@[simp, grind =]
theorem entrywiseL1Norm_transpose [Fintype m] [Fintype n] (B : Matrix m n ℝ) :
    entrywiseL1Norm Bᵀ = entrywiseL1Norm B := by
  rw [entrywiseL1Norm_def, entrywiseL1Norm_def, Finset.sum_comm]
  rfl

/-- Multiplying on the left and right by `±1` diagonal signature matrices preserves
`entrywiseL1Norm`. -/
theorem entrywiseL1Norm_diagonal_sign_mul [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (B : Matrix m n ℝ) {s₁ : m → ℝ} {s₂ : n → ℝ}
    (hs₁ : Discrepancy.IsSignVector s₁) (hs₂ : Discrepancy.IsSignVector s₂) :
    entrywiseL1Norm (diagonal s₁ * B * diagonal s₂) = entrywiseL1Norm B := by
  simp only [entrywiseL1Norm_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_diagonal, diagonal_mul, abs_mul, abs_mul, hs₁.abs_eq_one i,
    hs₂.abs_eq_one j, one_mul, mul_one]

/-- Every entrywise `ℓ∞` norm of `M *ᵥ y` is bounded by `entrywiseL1Norm M * ‖y‖`. -/
theorem norm_mulVec_le_entrywiseL1Norm_mul [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (y : n → ℝ) :
    ‖M *ᵥ y‖ ≤ entrywiseL1Norm M * ‖y‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (entrywiseL1Norm_nonneg M) (norm_nonneg y))).mpr ?_
  intro i
  rw [Real.norm_eq_abs, mulVec_apply, dotProduct]
  calc |∑ j : n, M i j * y j|
      ≤ ∑ j : n, |M i j * y j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : n, |M i j| * |y j| := by simp_rw [abs_mul]
    _ ≤ ∑ j : n, |M i j| * ‖y‖ := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (norm_le_pi_norm y j) (abs_nonneg _)
    _ = (∑ j : n, |M i j|) * ‖y‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ entrywiseL1Norm M * ‖y‖ := by
        rw [entrywiseL1Norm_def]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg y)
        exact Finset.single_le_sum
          (fun k _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg (M k j)) (Finset.mem_univ i)

end EntrywiseL1Norm

section PseudoInvertibility

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- A real symmetric matrix `A` is *positively pseudo-invertible* if there exists a `±1` diagonal
signature matrix `diagonal s` such that `diagonal s * A.pinv * diagonal s` has nonnegative
entries everywhere. -/
def IsPosPseudoInvertible (A : Matrix n n ℝ) : Prop :=
  A.IsSymm ∧ ∃ s : n → ℝ, Discrepancy.IsSignVector s ∧
    ∀ i j, 0 ≤ (diagonal s * A.pinv * diagonal s) i j

/-- Explicit definitional equivalence for `IsPosPseudoInvertible`. -/
theorem isPosPseudoInvertible_def (A : Matrix n n ℝ) :
    IsPosPseudoInvertible A ↔
      A.IsSymm ∧ ∃ s : n → ℝ, Discrepancy.IsSignVector s ∧
        ∀ i j, 0 ≤ (diagonal s * A.pinv * diagonal s) i j := Iff.rfl

/-- Characterization of `IsPosPseudoInvertible`. -/
@[grind =]
theorem isPosPseudoInvertible_iff {A : Matrix n n ℝ} :
    IsPosPseudoInvertible A ↔
      A.IsSymm ∧ ∃ s : n → ℝ, Discrepancy.IsSignVector s ∧
        ∀ i j, 0 ≤ (diagonal s * A.pinv * diagonal s) i j := Iff.rfl

/-- Unpacks symmetry from `IsPosPseudoInvertible`. -/
theorem IsPosPseudoInvertible.isSymm {A : Matrix n n ℝ} (hA : IsPosPseudoInvertible A) :
    A.IsSymm := hA.1

/-- A real symmetric matrix `A` is *negatively pseudo-invertible* if there exists a `±1` diagonal
signature matrix `diagonal s` such that `diagonal s * A.pinv * diagonal s` has nonpositive
entries everywhere. -/
def IsNegPseudoInvertible (A : Matrix n n ℝ) : Prop :=
  A.IsSymm ∧ ∃ s : n → ℝ, Discrepancy.IsSignVector s ∧
    ∀ i j, (diagonal s * A.pinv * diagonal s) i j ≤ 0

/-- Explicit definitional equivalence for `IsNegPseudoInvertible`. -/
theorem isNegPseudoInvertible_def (A : Matrix n n ℝ) :
    IsNegPseudoInvertible A ↔
      A.IsSymm ∧ ∃ s : n → ℝ, Discrepancy.IsSignVector s ∧
        ∀ i j, (diagonal s * A.pinv * diagonal s) i j ≤ 0 := Iff.rfl

/-- Characterization of `IsNegPseudoInvertible`. -/
@[grind =]
theorem isNegPseudoInvertible_iff {A : Matrix n n ℝ} :
    IsNegPseudoInvertible A ↔
      A.IsSymm ∧ ∃ s : n → ℝ, Discrepancy.IsSignVector s ∧
        ∀ i j, (diagonal s * A.pinv * diagonal s) i j ≤ 0 := Iff.rfl

/-- Unpacks symmetry from `IsNegPseudoInvertible`. -/
theorem IsNegPseudoInvertible.isSymm {A : Matrix n n ℝ} (hA : IsNegPseudoInvertible A) :
    A.IsSymm := hA.1

/-- Negating a matrix swaps positive and negative pseudo-invertibility. -/
@[simp, grind =]
theorem isNegPseudoInvertible_neg_iff {A : Matrix n n ℝ} :
    IsNegPseudoInvertible (-A) ↔ IsPosPseudoInvertible A := by
  simp only [isNegPseudoInvertible_iff, isPosPseudoInvertible_iff, isSymm_neg_iff, pinv_neg,
    Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_apply, neg_nonpos]

/-- Negating a matrix swaps negative and positive pseudo-invertibility. -/
@[simp, grind =]
theorem isPosPseudoInvertible_neg_iff {A : Matrix n n ℝ} :
    IsPosPseudoInvertible (-A) ↔ IsNegPseudoInvertible A := by
  simpa only [neg_neg] using isNegPseudoInvertible_neg_iff (A := -A) |>.symm

/-- Reindexing along an equivalence `m ≃ n` preserves `IsPosPseudoInvertible`. -/
theorem isPosPseudoInvertible_submatrix_equiv_iff {A : Matrix n n ℝ} (e : m ≃ n) :
    IsPosPseudoInvertible (A.submatrix e e) ↔ IsPosPseudoInvertible A := by
  constructor
  · rintro ⟨hsym, s, hs, hnn⟩
    have hA : A.IsSymm := by
      ext i j
      simpa using hsym.apply (e.symm i) (e.symm j)
    refine ⟨hA, s ∘ e.symm, hs.comp e.symm, fun i j ↦ ?_⟩
    simpa [pinv_submatrix_equiv, mul_diagonal, diagonal_mul] using hnn (e.symm i) (e.symm j)
  · rintro ⟨hsym, s, hs, hnn⟩
    have hAe : (A.submatrix e e).IsSymm := by
      ext i j; exact hsym.apply (e i) (e j)
    refine ⟨hAe, s ∘ e, hs.comp e, fun i j ↦ ?_⟩
    simpa [pinv_submatrix_equiv, mul_diagonal, diagonal_mul] using hnn (e i) (e j)

/-- Reindexing along an equivalence `m ≃ n` preserves `IsNegPseudoInvertible`. -/
theorem isNegPseudoInvertible_submatrix_equiv_iff {A : Matrix n n ℝ} (e : m ≃ n) :
    IsNegPseudoInvertible (A.submatrix e e) ↔ IsNegPseudoInvertible A := by
  have h := isPosPseudoInvertible_submatrix_equiv_iff (A := -A) e
  have hsub : (-A).submatrix e e = -(A.submatrix e e) := by ext i j; rfl
  rwa [hsub, isPosPseudoInvertible_neg_iff, isPosPseudoInvertible_neg_iff] at h

/-- Pointwise sign vector closure under multiplication: if `s₁` and `s₂` take values in `{±1}`,
so does `fun i ↦ s₁ i * s₂ i`. -/
theorem isSignVector_mul {α : Type*} {s₁ s₂ : α → ℝ}
    (hs₁ : Discrepancy.IsSignVector s₁) (hs₂ : Discrepancy.IsSignVector s₂) :
    Discrepancy.IsSignVector fun i ↦ s₁ i * s₂ i := by
  intro i
  rcases hs₁ i with h1 | h1 <;> rcases hs₂ i with h2 | h2 <;> simp [h1, h2]

private lemma neg_mulVec_le_and_le_mulVec_of_sign_nonneg {A : Matrix n n ℝ}
    {s : n → ℝ} (hs : Discrepancy.IsSignVector s) {σ : ℝ}
    (hsign : ∀ i j, 0 ≤ σ * (diagonal s * A.pinv * diagonal s) i j)
    {x b : n → ℝ} (hb : ∀ i, -b i ≤ (A *ᵥ x) i ∧ (A *ᵥ x) i ≤ b i) :
    let P := σ • (diagonal s * A.pinv * diagonal s)
    ∀ i, -(P *ᵥ b) i ≤ σ * s i * (A.pinv *ᵥ (A *ᵥ x)) i ∧
      σ * s i * (A.pinv *ᵥ (A *ᵥ x)) i ≤ (P *ᵥ b) i := by
  intro P i
  have hPnn : ∀ j, 0 ≤ P i j := fun j ↦ hsign i j
  have hDb : ∀ j, -b j ≤ s j * (A *ᵥ x) j ∧ s j * (A *ᵥ x) j ≤ b j := by
    intro j
    rcases hs j with hj | hj
    · simpa [hj] using hb j
    · rw [hj, neg_one_mul]
      exact ⟨by linarith [(hb j).2], by linarith [(hb j).1]⟩
  have hmid : (P *ᵥ (fun j ↦ s j * (A *ᵥ x) j)) i = σ * s i * (A.pinv *ᵥ (A *ᵥ x)) i := by
    rw [mulVec_apply, dotProduct]
    change ∑ j : n, σ * (diagonal s * A.pinv * diagonal s) i j * (s j * (A *ᵥ x) j) =
      σ * s i * (A.pinv *ᵥ (A *ᵥ x)) i
    simp_rw [mul_diagonal, diagonal_mul]
    calc ∑ j : n, σ * (s i * A.pinv i j * s j) * (s j * (A *ᵥ x) j)
        = ∑ j : n, (σ * s i) * (A.pinv i j * ((s j * s j) * (A *ᵥ x) j)) := by
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ j : n, (σ * s i) * (A.pinv i j * (A *ᵥ x) j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hsq : s j * s j = 1 := by rcases hs j with h | h <;> simp [h]
          rw [hsq, one_mul]
      _ = σ * s i * ∑ j : n, A.pinv i j * (A *ᵥ x) j := (Finset.mul_sum _ _ _).symm
  rw [← hmid, mulVec_apply, dotProduct, mulVec_apply, dotProduct, ← Finset.sum_neg_distrib]
  refine ⟨Finset.sum_le_sum fun j _ ↦ ?_, Finset.sum_le_sum fun j _ ↦ ?_⟩
  · calc -(P i j * b j) = P i j * (-b j) := by ring
      _ ≤ P i j * (s j * (A *ᵥ x) j) := mul_le_mul_of_nonneg_left (hDb j).1 (hPnn j)
  · exact mul_le_mul_of_nonneg_left (hDb j).2 (hPnn j)

private lemma norm_pinv_mulVec_mulVec_le_of_sign_nonneg {A : Matrix n n ℝ}
    {s : n → ℝ} (hs : Discrepancy.IsSignVector s) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hsign : ∀ i j, 0 ≤ σ * (diagonal s * A.pinv * diagonal s) i j)
    {x b : n → ℝ} (hb : ∀ i, -b i ≤ (A *ᵥ x) i ∧ (A *ᵥ x) i ≤ b i) :
    ‖A.pinv *ᵥ (A *ᵥ x)‖ ≤ entrywiseL1Norm A.pinv * ‖b‖ := by
  have hsand := neg_mulVec_le_and_le_mulVec_of_sign_nonneg hs hsign hb
  have hb_nn : ∀ j, 0 ≤ b j := fun j ↦ by linarith [(hb j).1, (hb j).2]
  have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  refine (pi_norm_le_iff_of_nonneg
    (mul_nonneg (entrywiseL1Norm_nonneg A.pinv) (norm_nonneg b))).mpr ?_
  intro i
  rw [Real.norm_eq_abs]
  have hsi : |σ * s i| = 1 := by rw [abs_mul, hσ_abs, hs.abs_eq_one i, mul_one]
  have habs : |(A.pinv *ᵥ (A *ᵥ x)) i| ≤ ((σ • (diagonal s * A.pinv * diagonal s)) *ᵥ b) i := by
    have h12 : |σ * s i * (A.pinv *ᵥ (A *ᵥ x)) i| ≤
        ((σ • (diagonal s * A.pinv * diagonal s)) *ᵥ b) i := abs_le.mpr (hsand i)
    rwa [abs_mul, hsi, one_mul] at h12
  refine habs.trans ?_
  rw [mulVec_apply, dotProduct]
  calc ∑ j : n, (σ • (diagonal s * A.pinv * diagonal s)) i j * b j
      = ∑ j : n, |A.pinv i j| * |b j| := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hPnn : 0 ≤ σ * (diagonal s * A.pinv * diagonal s) i j := hsign i j
        have habs_entry : σ * (diagonal s * A.pinv * diagonal s) i j = |A.pinv i j| := by
          rw [← abs_of_nonneg hPnn, mul_diagonal, diagonal_mul, abs_mul, abs_mul, abs_mul,
            hσ_abs, hs.abs_eq_one i, hs.abs_eq_one j, one_mul, one_mul, mul_one]
        change σ * (diagonal s * A.pinv * diagonal s) i j * b j = |A.pinv i j| * |b j|
        rw [habs_entry, abs_of_nonneg (hb_nn j)]
    _ ≤ ∑ j : n, |A.pinv i j| * ‖b‖ := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (norm_le_pi_norm b j) (abs_nonneg _)
    _ = (∑ j : n, |A.pinv i j|) * ‖b‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑ i' : n, ∑ j : n, |A.pinv i' j|) * ‖b‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg b)
        exact Finset.single_le_sum
          (fun k _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg (A.pinv k j)) (Finset.mem_univ i)
    _ = entrywiseL1Norm A.pinv * ‖b‖ := by rw [entrywiseL1Norm_def]

/-- Pointwise monotone comparison for a positively signed pseudoinverse: if
`diagonal s * A.pinv * diagonal s ≥ 0` and `-b ≤ᵥ A *ᵥ x ≤ᵥ b`, then
`-(diagonal s * A.pinv * diagonal s *ᵥ b) ≤ᵥ diagonal s *ᵥ (A.pinv *ᵥ (A *ᵥ x))`
and `diagonal s *ᵥ (A.pinv *ᵥ (A *ᵥ x)) ≤ᵥ diagonal s * A.pinv * diagonal s *ᵥ b`. -/
theorem neg_mulVec_le_and_le_mulVec_of_pos_sign {A : Matrix n n ℝ}
    {s : n → ℝ} (hs : Discrepancy.IsSignVector s)
    (hnn : ∀ i j, 0 ≤ (diagonal s * A.pinv * diagonal s) i j) {x b : n → ℝ}
    (hb : ∀ i, -b i ≤ (A *ᵥ x) i ∧ (A *ᵥ x) i ≤ b i) :
    ∀ i, -((diagonal s * A.pinv * diagonal s) *ᵥ b) i ≤ s i * (A.pinv *ᵥ (A *ᵥ x)) i ∧
      s i * (A.pinv *ᵥ (A *ᵥ x)) i ≤ ((diagonal s * A.pinv * diagonal s) *ᵥ b) i := by
  have h := neg_mulVec_le_and_le_mulVec_of_sign_nonneg hs (σ := 1)
    (fun i j ↦ by simpa using hnn i j) hb
  simpa using h

/-- **Monotone `ℓ∞` estimate (positively or negatively pseudo-invertible case)**: if `A` is
positively or negatively pseudo-invertible and `-b ≤ᵥ A *ᵥ x ≤ᵥ b`, then
`‖A.pinv *ᵥ (A *ᵥ x)‖ ≤ entrywiseL1Norm A.pinv * ‖b‖`. -/
theorem norm_pinv_mulVec_mulVec_le {A : Matrix n n ℝ}
    (hA : IsPosPseudoInvertible A ∨ IsNegPseudoInvertible A) {x b : n → ℝ}
    (hb : ∀ i, -b i ≤ (A *ᵥ x) i ∧ (A *ᵥ x) i ≤ b i) :
    ‖A.pinv *ᵥ (A *ᵥ x)‖ ≤ entrywiseL1Norm A.pinv * ‖b‖ := by
  rcases hA with ⟨_, s, hs, hnn⟩ | ⟨_, s, hs, hnp⟩
  · exact norm_pinv_mulVec_mulVec_le_of_sign_nonneg hs (σ := 1) (Or.inl rfl)
      (fun i j ↦ by simpa using hnn i j) hb
  · exact norm_pinv_mulVec_mulVec_le_of_sign_nonneg hs (σ := -1) (Or.inr rfl)
      (fun i j ↦ by simpa using hnp i j) hb

/-- Monotone `ℓ∞` estimate for positively pseudo-invertible matrices. -/
theorem IsPosPseudoInvertible.norm_pinv_mulVec_mulVec_le {A : Matrix n n ℝ}
    (hA : IsPosPseudoInvertible A) {x b : n → ℝ}
    (hb : ∀ i, -b i ≤ (A *ᵥ x) i ∧ (A *ᵥ x) i ≤ b i) :
    ‖A.pinv *ᵥ (A *ᵥ x)‖ ≤ entrywiseL1Norm A.pinv * ‖b‖ :=
  Papers.arxiv_2207_11563.norm_pinv_mulVec_mulVec_le (Or.inl hA) hb

/-- Monotone `ℓ∞` estimate for negatively pseudo-invertible matrices. -/
theorem IsNegPseudoInvertible.norm_pinv_mulVec_mulVec_le {A : Matrix n n ℝ}
    (hA : IsNegPseudoInvertible A) {x b : n → ℝ}
    (hb : ∀ i, -b i ≤ (A *ᵥ x) i ∧ (A *ᵥ x) i ≤ b i) :
    ‖A.pinv *ᵥ (A *ᵥ x)‖ ≤ entrywiseL1Norm A.pinv * ‖b‖ :=
  Papers.arxiv_2207_11563.norm_pinv_mulVec_mulVec_le (Or.inr hA) hb

/-- Invertible specialization of `norm_pinv_mulVec_mulVec_le`: if `A` is invertible and
positively or negatively pseudo-invertible and `-b ≤ᵥ A *ᵥ x ≤ᵥ b`, then
`‖x‖ ≤ entrywiseL1Norm A⁻¹ * ‖b‖`. -/
theorem norm_le_entrywiseL1Norm_inv_mul {A : Matrix n n ℝ} (hu : IsUnit A)
    (hA : IsPosPseudoInvertible A ∨ IsNegPseudoInvertible A) {x b : n → ℝ}
    (hb : ∀ i, -b i ≤ (A *ᵥ x) i ∧ (A *ᵥ x) i ≤ b i) :
    ‖x‖ ≤ entrywiseL1Norm A⁻¹ * ‖b‖ := by
  have hle := norm_pinv_mulVec_mulVec_le hA hb
  have hdet : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hu
  rwa [IsUnit.pinv_eq_inv hu, mulVec_mulVec, nonsing_inv_mul A hdet, one_mulVec] at hle

/-- If `D₊ * A.pinv * D₊ ≥ 0` and `D₋ * A.pinv * D₋ ≤ 0` for `±1` diagonal signature matrices
`D₊ = diagonal s₊` and `D₋ = diagonal s₋`, then `D₊ * A.pinv * D₊ = -(D₋ * A.pinv * D₋)`. -/
theorem diagonal_conj_pinv_eq_neg {A : Matrix n n ℝ}
    {s₁ s₂ : n → ℝ} (hs₁ : Discrepancy.IsSignVector s₁) (hs₂ : Discrepancy.IsSignVector s₂)
    (hpos : ∀ i j, 0 ≤ (diagonal s₁ * A.pinv * diagonal s₁) i j)
    (hneg : ∀ i j, (diagonal s₂ * A.pinv * diagonal s₂) i j ≤ 0) :
    diagonal s₁ * A.pinv * diagonal s₁ = -(diagonal s₂ * A.pinv * diagonal s₂) := by
  ext i j
  have h1 : 0 ≤ (diagonal s₁ * A.pinv * diagonal s₁) i j := hpos i j
  have h2 : 0 ≤ (-(diagonal s₂ * A.pinv * diagonal s₂)) i j := by
    rw [Matrix.neg_apply, neg_nonneg]; exact hneg i j
  have hL : |(diagonal s₁ * A.pinv * diagonal s₁) i j| = |A.pinv i j| := by
    simp [mul_diagonal, diagonal_mul, hs₁.abs_eq_one]
  have hR : |(-(diagonal s₂ * A.pinv * diagonal s₂)) i j| = |A.pinv i j| := by
    simp [Matrix.neg_apply, mul_diagonal, diagonal_mul, hs₂.abs_eq_one]
  rw [← abs_of_nonneg h1, ← abs_of_nonneg h2, hL, hR]

/-- If a real Hermitian matrix `M` satisfies `diagonal s * M * diagonal s = -M` for some `±1` sign
vector `s`, then its ordered eigenvalues are symmetric about zero:
`hM.eigenvalues₀ (Fin.rev i) = -hM.eigenvalues₀ i`. -/
theorem eigenvalues₀_rev_eq_neg_of_diagonal_sign {M : Matrix n n ℝ}
    (hM : M.IsHermitian) {s : n → ℝ} (hs : Discrepancy.IsSignVector s)
    (hsign : diagonal s * M * diagonal s = -M) (i : Fin (Fintype.card n)) :
    hM.eigenvalues₀ (Fin.rev i) = -hM.eigenvalues₀ i := by
  have hneg := hM.eigenvalues₀_neg_conj_diagonal_sign hs (Fin.rev i)
  have hmat : -(diagonal s * M * diagonal s) = M := by rw [hsign, neg_neg]
  have heq : (hM.conj_diagonal s).neg.eigenvalues₀ (Fin.rev i) = hM.eigenvalues₀ (Fin.rev i) := by
    congr 1
  rw [← heq, hneg, Fin.rev_rev]

/-- If a real symmetric matrix `A` is both positively and negatively pseudo-invertible, then
`diagonal (s₁ * s₂) * A * diagonal (s₁ * s₂) = -A` for any positive/negative certifying sign
vectors `s₁` and `s₂`. -/
theorem diagonal_mul_conj_eq_neg_of_pos_neg {A : Matrix n n ℝ}
    {s₁ s₂ : n → ℝ} (hs₁ : Discrepancy.IsSignVector s₁) (hs₂ : Discrepancy.IsSignVector s₂)
    (hpos : ∀ i j, 0 ≤ (diagonal s₁ * A.pinv * diagonal s₁) i j)
    (hneg : ∀ i j, (diagonal s₂ * A.pinv * diagonal s₂) i j ≤ 0) :
    diagonal (fun i ↦ s₁ i * s₂ i) * A * diagonal (fun i ↦ s₁ i * s₂ i) = -A := by
  have heq := diagonal_conj_pinv_eq_neg hs₁ hs₂ hpos hneg
  set D₁ : Matrix n n ℝ := diagonal s₁
  set D₂ : Matrix n n ℝ := diagonal s₂
  have hD₁ : D₁ * D₁ = 1 := diagonal_sign_mul_self hs₁
  have hD : D₁ * (D₁ * A.pinv * D₁) * D₁ = -(D₁ * (D₂ * A.pinv * D₂) * D₁) := by
    simpa only [Matrix.mul_neg, Matrix.neg_mul] using congrArg (fun M ↦ D₁ * M * D₁) heq
  have hD' : D₁ * (D₂ * A.pinv * D₂) * D₁ = -(D₁ * (D₁ * A.pinv * D₁) * D₁) :=
    neg_eq_iff_eq_neg.mp hD.symm
  have hpinv_sign : diagonal (fun i ↦ s₁ i * s₂ i) * A.pinv * diagonal (fun i ↦ s₁ i * s₂ i) =
      -A.pinv := by
    have hdiag : diagonal (fun i ↦ s₁ i * s₂ i) = D₁ * D₂ := by
      rw [diagonal_mul_diagonal]
    have hD_comm : D₁ * D₂ = D₂ * D₁ := by
      rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
      congr 1; ext i; ring
    calc diagonal (fun i ↦ s₁ i * s₂ i) * A.pinv * diagonal (fun i ↦ s₁ i * s₂ i)
        = (D₁ * D₂) * A.pinv * (D₂ * D₁) := by rw [hdiag, hD_comm]
      _ = D₁ * (D₂ * A.pinv * D₂) * D₁ := by simp only [Matrix.mul_assoc]
      _ = -(D₁ * (D₁ * A.pinv * D₁) * D₁) := hD'
      _ = -((D₁ * D₁) * A.pinv * (D₁ * D₁)) := by simp only [Matrix.mul_assoc]
      _ = -A.pinv := by rw [hD₁, Matrix.one_mul, Matrix.mul_one]
  have hpp := congrArg Matrix.pinv hpinv_sign
  rwa [pinv_diagonal_sign_conj A.pinv (isSignVector_mul hs₁ hs₂), pinv_neg, pinv_pinv] at hpp

/-- Spectral eigenvalue symmetry for a simultaneously positively and negatively pseudo-invertible
real symmetric matrix: `hA.eigenvalues₀ (Fin.rev i) = -hA.eigenvalues₀ i`. -/
theorem isSymm_eigenvalues₀_rev_of_pos_neg {A : Matrix n n ℝ}
    (hpos : IsPosPseudoInvertible A) (hneg : IsNegPseudoInvertible A)
    (i : Fin (Fintype.card n)) :
    (isHermitian_iff_isSymm.mpr hpos.isSymm).eigenvalues₀ (Fin.rev i) =
      -(isHermitian_iff_isSymm.mpr hpos.isSymm).eigenvalues₀ i := by
  obtain ⟨hsym, s₁, hs₁, hp⟩ := hpos
  obtain ⟨_, s₂, hs₂, hn⟩ := hneg
  exact eigenvalues₀_rev_eq_neg_of_diagonal_sign (isHermitian_iff_isSymm.mpr hsym)
    (isSignVector_mul hs₁ hs₂) (diagonal_mul_conj_eq_neg_of_pos_neg hs₁ hs₂ hp hn) i

/-- **Spectral symmetry**: if a real symmetric matrix `A` is both positively and negatively
pseudo-invertible, then `lam ∈ spectrum ℝ A ↔ -lam ∈ spectrum ℝ A` for every `lam : ℝ`. -/
theorem mem_spectrum_neg_iff_of_pos_neg {A : Matrix n n ℝ}
    (hpos : IsPosPseudoInvertible A) (hneg : IsNegPseudoInvertible A) (lam : ℝ) :
    lam ∈ spectrum ℝ A ↔ -lam ∈ spectrum ℝ A := by
  have hAH : A.IsHermitian := isHermitian_iff_isSymm.mpr hpos.isSymm
  have step : ∀ {μ : ℝ}, μ ∈ spectrum ℝ A → -μ ∈ spectrum ℝ A := by
    intro μ hμ
    rw [IsHermitian.spectrum_real_eq_range_eigenvalues hAH] at hμ ⊢
    obtain ⟨v, rfl⟩ := hμ
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
    refine ⟨e (Fin.rev (e.symm v)), ?_⟩
    rw [IsHermitian.eigenvalues_apply_equivOfCardEq hAH,
      ← Equiv.apply_symm_apply e v, IsHermitian.eigenvalues_apply_equivOfCardEq hAH,
      e.symm_apply_apply, isSymm_eigenvalues₀_rev_of_pos_neg hpos hneg]
  exact ⟨step, fun h ↦ by simpa only [neg_neg] using step h⟩

/-- Matrix-level involution for nonnegative positively pseudo-invertible matrices: if `A` has
nonnegative entries and `D * A.pinv * D ≥ 0`, then `H = D * A.pinv * D` is itself positively
pseudo-invertible with `D * H.pinv * D = A`. -/
theorem involution_of_nonneg_pos_pseudoInvertible {A : Matrix n n ℝ} (hA : A.IsSymm)
    (hAnn : ∀ i j, 0 ≤ A i j) {s : n → ℝ} (hs : Discrepancy.IsSignVector s) :
    let H := diagonal s * A.pinv * diagonal s
    IsPosPseudoInvertible H ∧ diagonal s * H.pinv * diagonal s = A := by
  intro H
  have hHpinv : H.pinv = diagonal s * A * diagonal s := by
    dsimp [H]
    rw [pinv_diagonal_sign_conj A.pinv hs, pinv_pinv]
  have hconj : diagonal s * H.pinv * diagonal s = A := by
    rw [hHpinv]
    calc diagonal s * (diagonal s * A * diagonal s) * diagonal s
        = (diagonal s * diagonal s) * A * (diagonal s * diagonal s) := by
          simp only [Matrix.mul_assoc]
      _ = A := by rw [diagonal_sign_mul_self hs, Matrix.one_mul, Matrix.mul_one]
  refine ⟨⟨?_, s, hs, fun i j ↦ ?_⟩, hconj⟩
  · rw [IsSymm, transpose_mul, transpose_mul, diagonal_transpose, (isSymm_pinv hA).eq,
      ← Matrix.mul_assoc]
  · rw [hconj]; exact hAnn i j

/-- Matrix-level involution for nonnegative negatively pseudo-invertible matrices: if `A` has
nonnegative entries and `D * A.pinv * D ≤ 0`, then `H = -(D * A.pinv * D)` is negatively
pseudo-invertible with `-(diagonal s * H.pinv * diagonal s) = A`. -/
theorem involution_of_nonneg_neg_pseudoInvertible {A : Matrix n n ℝ} (hA : A.IsSymm)
    (hAnn : ∀ i j, 0 ≤ A i j) {s : n → ℝ} (hs : Discrepancy.IsSignVector s) :
    let H := -(diagonal s * A.pinv * diagonal s)
    IsNegPseudoInvertible H ∧ -(diagonal s * H.pinv * diagonal s) = A := by
  intro H
  have hHpinv : H.pinv = -(diagonal s * A * diagonal s) := by
    dsimp [H]
    rw [pinv_neg, pinv_diagonal_sign_conj A.pinv hs, pinv_pinv]
  have hconj : -(diagonal s * H.pinv * diagonal s) = A := by
    rw [hHpinv, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
    calc diagonal s * (diagonal s * A * diagonal s) * diagonal s
        = (diagonal s * diagonal s) * A * (diagonal s * diagonal s) := by
          simp only [Matrix.mul_assoc]
      _ = A := by rw [diagonal_sign_mul_self hs, Matrix.one_mul, Matrix.mul_one]
  refine ⟨⟨?_, s, hs, fun i j ↦ ?_⟩, hconj⟩
  · rw [IsSymm, transpose_neg, transpose_mul, transpose_mul, diagonal_transpose,
      (isSymm_pinv hA).eq, ← Matrix.mul_assoc]
  · have hpos : (diagonal s * H.pinv * diagonal s) i j = -A i j := by
      rw [← neg_eq_iff_eq_neg, ← Matrix.neg_apply, hconj]
    rw [hpos, neg_nonpos]
    exact hAnn i j

/-- Non-degenerate `Fin 2` witness jointly exhibiting positive and negative
pseudo-invertibility, the monotone `ℓ∞` estimate `norm_pinv_mulVec_mulVec_le`, and spectral
symmetry `mem_spectrum_neg_iff_of_pos_neg` on the symmetric matrix `!![0, 1; 1, 0]`. -/
theorem exists_fin_two_pos_neg_pseudoInvertible_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (x b : Fin 2 → ℝ),
      A ≠ 0 ∧ x ≠ 0 ∧
      IsPosPseudoInvertible A ∧ IsNegPseudoInvertible A ∧
      (∀ i, -b i ≤ (A *ᵥ x) i ∧ (A *ᵥ x) i ≤ b i) ∧
      ‖A.pinv *ᵥ (A *ᵥ x)‖ ≤ entrywiseL1Norm A.pinv * ‖b‖ ∧
      1 ∈ spectrum ℝ A ∧ -1 ∈ spectrum ℝ A ∧
      (∀ lam : ℝ, lam ∈ spectrum ℝ A ↔ -lam ∈ spectrum ℝ A) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
  let x : Fin 2 → ℝ := ![1, 2]
  let b : Fin 2 → ℝ := ![2, 1]
  have hAA : A * A = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hpinv : A.pinv = A := by
    refine pinv_eq_iff_isMoorePenroseInverse.mpr ?_
    have hHerm : (A * A).IsHermitian := by
      rw [hAA]
      exact isHermitian_one
    rw [isMoorePenroseInverse_iff]
    refine ⟨?_, ?_, hHerm, hHerm⟩ <;> rw [hAA, Matrix.one_mul]
  have hsym : A.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hpos : IsPosPseudoInvertible A := by
    refine ⟨hsym, ![1, 1], fun i ↦ by fin_cases i <;> simp, fun i j ↦ ?_⟩
    rw [hpinv]
    fin_cases i <;> fin_cases j <;> norm_num [A]
  have hneg : IsNegPseudoInvertible A := by
    refine ⟨hsym, ![1, -1], fun i ↦ by fin_cases i <;> simp, fun i j ↦ ?_⟩
    rw [hpinv]
    fin_cases i <;> fin_cases j <;> norm_num [A]
  have hb : ∀ i, -b i ≤ (A *ᵥ x) i ∧ (A *ᵥ x) i ≤ b i := by
    intro i
    fin_cases i <;> simp [A, x, b]
  have hA0 : A ≠ 0 := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [A] at h01
  have hx0 : x ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp [x] at h0
  have hv0 : (![1, 1] : Fin 2 → ℝ) ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp at h0
  have h1 : (1 : ℝ) ∈ spectrum ℝ A := by
    refine mem_spectrum_real_of_eigenvector hv0 ?_
    ext i
    fin_cases i <;> simp [A]
  have hsymm_spec : ∀ lam : ℝ, lam ∈ spectrum ℝ A ↔ -lam ∈ spectrum ℝ A :=
    mem_spectrum_neg_iff_of_pos_neg hpos hneg
  exact ⟨A, x, b, hA0, hx0, hpos, hneg, hb, norm_pinv_mulVec_mulVec_le (Or.inl hpos) hb,
    h1, (hsymm_spec 1).mp h1, hsymm_spec⟩

end PseudoInvertibility

end Papers.arxiv_2207_11563

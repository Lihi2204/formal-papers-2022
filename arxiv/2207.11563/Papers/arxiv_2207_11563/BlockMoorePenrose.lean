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

public import PaperLib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Data.Matrix.PEquiv
public import Papers.arxiv_2207_11563.SignatureMatrix

/-!
# Block Moore–Penrose Pseudoinverses, Compatibility, and Pseudo-Invertibility

This module formalizes the Banachiewicz–Schur formula for the Moore–Penrose pseudoinverse of a
real symmetric `2 × 2` block matrix `fromBlocks A K Kᵀ B`, compatibility conditions, Schur
complement unit characterizations, permutational similarity to off-diagonal block form for
simultaneously positively and negatively pseudo-invertible matrices, and sufficient block
criteria for positive and negative pseudo-invertibility from `arXiv:2207.11563v2`. All
declarations are exported in `namespace Papers.«arxiv-2207.11563»`.

## Main declarations

* `isSymm_genSchurComplement₂₂`, `isSymm_genSchurComplement₁₁`: symmetry of generalized Schur
  complements of real symmetric blocks.
* `IsBlockCompatible`: `(A, B)`-compatibility of `K`, with `_def`, `_iff`, projection API,
  negation invariance, and `isBlockCompatible_swap_iff`.
* `blockUpperShear_mul_fromBlocks_mul_transpose`: Schur congruence diagonalizing
  `fromBlocks A K Kᵀ B` to `fromBlocks S_A 0 0 B`.
* `pinv_fromBlocks_of_isBlockCompatible`,
  `pinv_fromBlocks_of_isBlockCompatible_factored`,
  `pinv_fromBlocks_of_isBlockCompatible_swap`: Banachiewicz–Schur Moore–Penrose
  pseudoinverse formulas.
* `schur_identities_of_isBlockCompatible`,
  `exists_fin_two_blockCompatibility_independence`: equality of Schur-complement blocks from
  uniqueness of the Moore–Penrose pseudoinverse and concrete `Fin 2` independence witness.
* `isUnit_genSchurComplement₂₂_of_isUnit_fromBlocks`,
  `isUnit_fromBlocks_iff_isUnit_schur_of_isUnit`,
  `exists_fin_one_isUnit_schur_not_isUnit_fromBlocks`: invertibility of `S_A` from
  invertibility of `fromBlocks A K Kᵀ B`, invertible-block equivalence, and sharpness witness.
* `IsPermOffDiagBlock`: permutational similarity to off-diagonal block form, with
  permutation-matrix bridge `submatrix_eq_transpose_mul_pequiv` and equivalence
  characterization `isNegPseudoInvertible_of_pos_of_isPermOffDiagBlock`,
  `isPosPseudoInvertible_of_neg_of_isPermOffDiagBlock`,
  `isPermOffDiagBlock_of_pos_of_neg`,
  `isPos_and_isNeg_pseudoInvertible_fromBlocks_offDiag_iff`.
* `IsPosPseudoInvertible.fromBlocks_of_isBlockCompatible`,
  `IsNegPseudoInvertible.fromBlocks_of_isBlockCompatible`: block sufficient criteria for
  positive and negative pseudo-invertibility.
* `exists_fin_two_fromBlocks_singular_witness`,
  `exists_fin_two_fromBlocks_isUnit_witness`,
  `exists_fin_two_offDiag_simul_witness`: concrete `Fin 2 ⊕ Fin 2` non-vacuity witnesses.

## Source correspondence

Corresponds to `arXiv:2207.11563v2` (`paper-bw.tex`), with all
declarations in `Papers.«arxiv-2207.11563»`:
* `ll. 161–226`, `\label{KABcompatible}`, `(\ref{MA})`, `(\ref{MB})`:
  `IsBlockCompatible`, `blockUpperShear_mul_fromBlocks_mul_transpose`,
  `pinv_fromBlocks_of_isBlockCompatible`,
  `pinv_fromBlocks_of_isBlockCompatible_factored`,
  `pinv_fromBlocks_of_isBlockCompatible_swap`.
* `\label{theo1}` and Independence Remark (`ll. 227–260`):
  `schur_identities_of_isBlockCompatible`,
  `exists_fin_two_blockCompatibility_independence`.
* `\label{prop-1}` and Remark (`ll. 263–275`):
  `isUnit_genSchurComplement₂₂_of_isUnit_fromBlocks`,
  `exists_fin_one_isUnit_schur_not_isUnit_fromBlocks`,
  `isUnit_fromBlocks_iff_isUnit_schur_of_isUnit`.
* `(\ref{blockmatrix})` and `\label{theo-simul}` (`ll. 362–591`):
  `IsPermOffDiagBlock`, `submatrix_eq_transpose_mul_pequiv`,
  `isNegPseudoInvertible_of_pos_of_isPermOffDiagBlock`,
  `isPosPseudoInvertible_of_neg_of_isPermOffDiagBlock`,
  `isPermOffDiagBlock_of_pos_of_neg`,
  `isPos_and_isNeg_pseudoInvertible_fromBlocks_offDiag_iff`.
* `\label{theo-si}` (`ll. 595–618`):
  `IsPosPseudoInvertible.fromBlocks_of_isBlockCompatible`,
  `IsNegPseudoInvertible.fromBlocks_of_isBlockCompatible`.
-/

public section

namespace Papers.arxiv_2207_11563

open Matrix
open scoped Matrix Papers.arxiv_2207_11563

/-! ### 1. Block Compatibility and Banachiewicz–Schur Form -/

section BlockCompatibility

section Helpers

variable {m n : Type*}

/-- Symmetry of the generalized `(2,2)` Schur complement `A - K * B.pinv * Kᵀ`. -/
theorem isSymm_genSchurComplement₂₂ [Fintype n] {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (K : Matrix m n ℝ) (hA : A.IsSymm) (hB : B.IsSymm) :
    (genSchurComplement₂₂ A K Kᵀ B.pinv).IsSymm := by
  rw [IsSymm, transpose_genSchurComplement₂₂, hA.eq, (isSymm_pinv hB).eq, transpose_transpose]

/-- Symmetry of the generalized `(1,1)` Schur complement `B - Kᵀ * A.pinv * K`. -/
theorem isSymm_genSchurComplement₁₁ [Fintype m] {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (K : Matrix m n ℝ) (hA : A.IsSymm) (hB : B.IsSymm) :
    (genSchurComplement₁₁ K Kᵀ B A.pinv).IsSymm := by
  rw [IsSymm, transpose_genSchurComplement₁₁, hB.eq, (isSymm_pinv hA).eq, transpose_transpose]

private lemma genSchurComplement₂₂_transpose_eq_genSchurComplement₁₁ [Fintype m]
    (B : Matrix n n ℝ) (K : Matrix m n ℝ) (G : Matrix m m ℝ) :
    genSchurComplement₂₂ B Kᵀ Kᵀᵀ G = genSchurComplement₁₁ K Kᵀ B G := by
  rw [genSchurComplement₂₂_def, genSchurComplement₁₁_def, transpose_transpose]

private lemma genSchurComplement₂₂_neg [Fintype n] (A : Matrix m m ℝ) (B : Matrix n n ℝ)
    (K : Matrix m n ℝ) :
    genSchurComplement₂₂ (-A) (-K) (-K)ᵀ (-B).pinv =
      -(genSchurComplement₂₂ A K Kᵀ B.pinv) := by
  simp only [genSchurComplement₂₂_def, transpose_neg, pinv_neg, Matrix.neg_mul, Matrix.mul_neg,
    neg_neg]
  abel

private lemma mul_pinv_mul_eq_of_mul_one_sub [Fintype n] [DecidableEq n]
    {B : Matrix n n ℝ} {K : Matrix m n ℝ}
    (hK : K * (1 - B.pinv * B) = 0) : K * B.pinv * B = K := by
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero, ← Matrix.mul_assoc] at hK
  exact hK.symm

private lemma mul_pinv_transpose_eq_of_mul_one_sub [Fintype n] [DecidableEq n]
    {B : Matrix n n ℝ} {K : Matrix m n ℝ}
    (hB : B.IsSymm) (hK : K * (1 - B.pinv * B) = 0) : B * B.pinv * Kᵀ = Kᵀ := by
  have ht := congrArg Matrix.transpose (mul_pinv_mul_eq_of_mul_one_sub hK)
  simpa only [transpose_mul, hB.eq, (isSymm_pinv hB).eq, Matrix.mul_assoc] using ht

end Helpers

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- A matrix `K : Matrix m n ℝ` is `(A, B)`-compatible if `K * (1 - B.pinv * B) = 0` and
`(1 - S_A * S_A.pinv) * K = 0`, where `S_A = genSchurComplement₂₂ A K Kᵀ B.pinv`. -/
def IsBlockCompatible (A : Matrix m m ℝ) (B : Matrix n n ℝ) (K : Matrix m n ℝ) : Prop :=
  K * (1 - B.pinv * B) = 0 ∧
    (1 - genSchurComplement₂₂ A K Kᵀ B.pinv *
      (genSchurComplement₂₂ A K Kᵀ B.pinv).pinv) * K = 0

/-- Definitional characterization of `IsBlockCompatible`. -/
theorem isBlockCompatible_def (A : Matrix m m ℝ) (B : Matrix n n ℝ) (K : Matrix m n ℝ) :
    IsBlockCompatible A B K ↔
      K * (1 - B.pinv * B) = 0 ∧
        (1 - genSchurComplement₂₂ A K Kᵀ B.pinv *
          (genSchurComplement₂₂ A K Kᵀ B.pinv).pinv) * K = 0 :=
  Iff.rfl

/-- Characterization of `IsBlockCompatible`. -/
@[grind =]
theorem isBlockCompatible_iff {A : Matrix m m ℝ} {B : Matrix n n ℝ} {K : Matrix m n ℝ} :
    IsBlockCompatible A B K ↔
      K * (1 - B.pinv * B) = 0 ∧
        (1 - genSchurComplement₂₂ A K Kᵀ B.pinv *
          (genSchurComplement₂₂ A K Kᵀ B.pinv).pinv) * K = 0 :=
  Iff.rfl

/-- First compatibility equation `K * (1 - B.pinv * B) = 0`. -/
theorem IsBlockCompatible.mul_one_sub_pinv_mul {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    {K : Matrix m n ℝ} (h : IsBlockCompatible A B K) :
    K * (1 - B.pinv * B) = 0 :=
  h.1

/-- Second compatibility equation `(1 - S_A * S_A.pinv) * K = 0`. -/
theorem IsBlockCompatible.one_sub_schur_mul_pinv_mul {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    {K : Matrix m n ℝ} (h : IsBlockCompatible A B K) :
    (1 - genSchurComplement₂₂ A K Kᵀ B.pinv *
      (genSchurComplement₂₂ A K Kᵀ B.pinv).pinv) * K = 0 :=
  h.2

/-- Absorption identity `K * B.pinv * B = K` from `(A, B)`-compatibility. -/
theorem IsBlockCompatible.mul_pinv_mul_eq {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    {K : Matrix m n ℝ} (h : IsBlockCompatible A B K) : K * B.pinv * B = K :=
  mul_pinv_mul_eq_of_mul_one_sub h.mul_one_sub_pinv_mul

/-- Left absorption identity `S_A * S_A.pinv * K = K` from `(A, B)`-compatibility. -/
theorem IsBlockCompatible.schur_mul_pinv_mul_eq {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    {K : Matrix m n ℝ} (h : IsBlockCompatible A B K) :
    genSchurComplement₂₂ A K Kᵀ B.pinv *
      (genSchurComplement₂₂ A K Kᵀ B.pinv).pinv * K = K := by
  have h2 := h.one_sub_schur_mul_pinv_mul
  rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h2
  exact h2.symm

/-- Transposed absorption identity `B * B.pinv * Kᵀ = Kᵀ` when `B` is symmetric. -/
theorem IsBlockCompatible.mul_mul_pinv_transpose_eq {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    {K : Matrix m n ℝ} (h : IsBlockCompatible A B K) (hB : B.IsSymm) :
    B * B.pinv * Kᵀ = Kᵀ :=
  mul_pinv_transpose_eq_of_mul_one_sub hB h.mul_one_sub_pinv_mul

/-- Transposed first compatibility equation `(1 - B * B.pinv) * Kᵀ = 0` when `B` is symmetric. -/
theorem IsBlockCompatible.one_sub_mul_pinv_transpose {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    {K : Matrix m n ℝ} (h : IsBlockCompatible A B K) (hB : B.IsSymm) :
    (1 - B * B.pinv) * Kᵀ = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, h.mul_mul_pinv_transpose_eq hB, sub_self]

/-- Transposed Schur absorption identity `Kᵀ * S_A.pinv * S_A = Kᵀ` when `A` and `B` are
symmetric. -/
theorem IsBlockCompatible.transpose_mul_schur_pinv_mul_eq {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    {K : Matrix m n ℝ} (h : IsBlockCompatible A B K) (hA : A.IsSymm) (hB : B.IsSymm) :
    Kᵀ * (genSchurComplement₂₂ A K Kᵀ B.pinv).pinv *
      genSchurComplement₂₂ A K Kᵀ B.pinv = Kᵀ := by
  have hS := isSymm_genSchurComplement₂₂ K hA hB
  have ht := congrArg Matrix.transpose h.schur_mul_pinv_mul_eq
  simpa only [transpose_mul, hS.eq, (isSymm_pinv hS).eq, Matrix.mul_assoc] using ht

/-- Transposed second compatibility equation `Kᵀ * (1 - S_A.pinv * S_A) = 0` when `A` and `B` are
symmetric. -/
theorem IsBlockCompatible.transpose_mul_one_sub_schur_pinv_mul {A : Matrix m m ℝ}
    {B : Matrix n n ℝ} {K : Matrix m n ℝ} (h : IsBlockCompatible A B K)
    (hA : A.IsSymm) (hB : B.IsSymm) :
    Kᵀ * (1 - (genSchurComplement₂₂ A K Kᵀ B.pinv).pinv *
      genSchurComplement₂₂ A K Kᵀ B.pinv) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
    h.transpose_mul_schur_pinv_mul_eq hA hB, sub_self]

/-- Simultaneous sign negation preserves block compatibility. -/
@[simp, grind =]
theorem isBlockCompatible_neg_iff (A : Matrix m m ℝ) (B : Matrix n n ℝ) (K : Matrix m n ℝ) :
    IsBlockCompatible (-A) (-B) (-K) ↔ IsBlockCompatible A B K := by
  rw [isBlockCompatible_iff, isBlockCompatible_iff, genSchurComplement₂₂_neg]
  simp only [pinv_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, neg_eq_zero]

/-- Characterization of swapped compatibility `IsBlockCompatible B A Kᵀ` in terms of `K` and
`S_B = genSchurComplement₁₁ K Kᵀ B A.pinv` for symmetric `A` and `B`. -/
theorem isBlockCompatible_swap_iff {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    {K : Matrix m n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) :
    IsBlockCompatible B A Kᵀ ↔
      (1 - A * A.pinv) * K = 0 ∧
        K * (1 - (genSchurComplement₁₁ K Kᵀ B A.pinv).pinv *
          genSchurComplement₁₁ K Kᵀ B A.pinv) = 0 := by
  rw [isBlockCompatible_iff, genSchurComplement₂₂_transpose_eq_genSchurComplement₁₁]
  set S_B := genSchurComplement₁₁ K Kᵀ B A.pinv
  have hS : S_B.IsSymm := isSymm_genSchurComplement₁₁ K hA hB
  have h1 : Kᵀ * (1 - A.pinv * A) = 0 ↔ (1 - A * A.pinv) * K = 0 := by
    rw [← transpose_eq_zero, transpose_mul, transpose_sub, transpose_one, transpose_mul,
      transpose_transpose, hA.eq, (isSymm_pinv hA).eq]
  have h2 : (1 - S_B * S_B.pinv) * Kᵀ = 0 ↔ K * (1 - S_B.pinv * S_B) = 0 := by
    rw [← transpose_eq_zero, transpose_mul, transpose_sub, transpose_one, transpose_mul,
      transpose_transpose, hS.eq, (isSymm_pinv hS).eq]
  exact and_congr h1 h2

/-- **Schur congruence diagonalization**: when `B` is symmetric and `K * (1 - B.pinv * B) = 0`,
conjugating `fromBlocks A K Kᵀ B` by `Q = blockUpperShear (-(K * B.pinv))` produces the block
diagonal matrix `fromBlocks (genSchurComplement₂₂ A K Kᵀ B.pinv) 0 0 B`. -/
theorem blockUpperShear_mul_fromBlocks_mul_transpose
    (A : Matrix m m ℝ) {B : Matrix n n ℝ} {K : Matrix m n ℝ}
    (hB : B.IsSymm) (hK : K * (1 - B.pinv * B) = 0) :
    blockUpperShear (-(K * B.pinv)) * fromBlocks A K Kᵀ B *
      (blockUpperShear (-(K * B.pinv)))ᵀ =
      fromBlocks (genSchurComplement₂₂ A K Kᵀ B.pinv) 0 0 B := by
  have hKB : K * B.pinv * B = K := mul_pinv_mul_eq_of_mul_one_sub hK
  have hBK : B * B.pinv * Kᵀ = Kᵀ := mul_pinv_transpose_eq_of_mul_one_sub hB hK
  rw [transpose_blockUpperShear, transpose_neg, transpose_mul, (isSymm_pinv hB).eq]
  exact blockUpperShear_mul_fromBlocks_mul_blockLowerShear A hKB hBK

/-- Expanded block form of the conjugated block-diagonal product
`Qᵀ * fromBlocks S 0 0 B.pinv * Q` for `Q = blockUpperShear (-(K * B.pinv))`. -/
theorem transpose_blockUpperShear_mul_fromBlocks_mul_blockUpperShear
    {B : Matrix n n ℝ} {K : Matrix m n ℝ} (S : Matrix m m ℝ) (hB : B.IsSymm) :
    (blockUpperShear (-(K * B.pinv)))ᵀ * fromBlocks S 0 0 B.pinv *
      blockUpperShear (-(K * B.pinv)) =
      fromBlocks S (-(S * K * B.pinv)) (-(B.pinv * Kᵀ * S))
        (B.pinv + B.pinv * Kᵀ * S * K * B.pinv) := by
  rw [transpose_blockUpperShear, transpose_neg, transpose_mul, (isSymm_pinv hB).eq,
    blockLowerShear_def, blockUpperShear_def, fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
    add_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
  congr 1
  rw [add_comm]

/-- **Banachiewicz–Schur Moore–Penrose formula (expanded form)**: for symmetric `A`, `B` and
`(A, B)`-compatible `K`, the Moore–Penrose pseudoinverse of `fromBlocks A K Kᵀ B` equals
`fromBlocks S_A.pinv (-(S_A.pinv * K * B.pinv)) (-(B.pinv * Kᵀ * S_A.pinv))
(B.pinv + B.pinv * Kᵀ * S_A.pinv * K * B.pinv)`. -/
theorem pinv_fromBlocks_of_isBlockCompatible
    {A : Matrix m m ℝ} {B : Matrix n n ℝ} {K : Matrix m n ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (hcomp : IsBlockCompatible A B K) :
    (fromBlocks A K Kᵀ B).pinv =
      fromBlocks
        (genSchurComplement₂₂ A K Kᵀ B.pinv).pinv
        (-((genSchurComplement₂₂ A K Kᵀ B.pinv).pinv * K * B.pinv))
        (-(B.pinv * Kᵀ * (genSchurComplement₂₂ A K Kᵀ B.pinv).pinv))
        (B.pinv + B.pinv * Kᵀ * (genSchurComplement₂₂ A K Kᵀ B.pinv).pinv * K * B.pinv) := by
  set S_A := genSchurComplement₂₂ A K Kᵀ B.pinv
  set M := fromBlocks A K Kᵀ B
  set G := fromBlocks S_A.pinv (-(S_A.pinv * K * B.pinv)) (-(B.pinv * Kᵀ * S_A.pinv))
    (B.pinv + B.pinv * Kᵀ * S_A.pinv * K * B.pinv)
  have hS : S_A.IsSymm := isSymm_genSchurComplement₂₂ K hA hB
  have hS_def : S_A = A - K * B.pinv * Kᵀ := genSchurComplement₂₂_def A K Kᵀ B.pinv
  have hM : M.IsSymm := by
    rw [IsSymm, fromBlocks_transpose, hA.eq, hB.eq, transpose_transpose]
  have hG : G.IsSymm := by
    dsimp only [G]
    rw [← transpose_blockUpperShear_mul_fromBlocks_mul_blockUpperShear S_A.pinv hB, IsSymm,
      transpose_mul, transpose_mul, transpose_transpose, fromBlocks_transpose]
    simp only [transpose_zero, (isSymm_pinv hS).eq, (isSymm_pinv hB).eq, Matrix.mul_assoc]
  have hBK : B * B.pinv * Kᵀ = Kᵀ := hcomp.mul_mul_pinv_transpose_eq hB
  have hSK : S_A * S_A.pinv * K = K := hcomp.schur_mul_pinv_mul_eq
  have hMG : M * G = fromBlocks (S_A * S_A.pinv) 0 0 (B * B.pinv) := by
    dsimp only [M, G]
    rw [fromBlocks_multiply]
    have h11 : A * S_A.pinv + K * -(B.pinv * Kᵀ * S_A.pinv) = S_A * S_A.pinv := by
      rw [hS_def, Matrix.sub_mul]
      simp only [Matrix.mul_neg, ← Matrix.mul_assoc, sub_eq_add_neg]
    have h12 : A * -(S_A.pinv * K * B.pinv) +
        K * (B.pinv + B.pinv * Kᵀ * S_A.pinv * K * B.pinv) = 0 := by
      calc A * -(S_A.pinv * K * B.pinv) +
            K * (B.pinv + B.pinv * Kᵀ * S_A.pinv * K * B.pinv)
          = -(S_A * S_A.pinv * K * B.pinv) + K * B.pinv := by
            rw [hS_def, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_neg, Matrix.sub_mul,
              Matrix.sub_mul]
            simp only [Matrix.mul_assoc]
            abel
        _ = -(K * B.pinv) + K * B.pinv := by rw [hSK]
        _ = 0 := neg_add_cancel _
    have h21 : Kᵀ * S_A.pinv + B * -(B.pinv * Kᵀ * S_A.pinv) = 0 := by
      calc Kᵀ * S_A.pinv + B * -(B.pinv * Kᵀ * S_A.pinv)
          = Kᵀ * S_A.pinv - (B * B.pinv * Kᵀ) * S_A.pinv := by
            simp only [Matrix.mul_neg, sub_eq_add_neg, Matrix.mul_assoc]
        _ = Kᵀ * S_A.pinv - Kᵀ * S_A.pinv := by rw [hBK]
        _ = 0 := sub_self _
    have h22 : Kᵀ * -(S_A.pinv * K * B.pinv) +
        B * (B.pinv + B.pinv * Kᵀ * S_A.pinv * K * B.pinv) = B * B.pinv := by
      calc Kᵀ * -(S_A.pinv * K * B.pinv) +
            B * (B.pinv + B.pinv * Kᵀ * S_A.pinv * K * B.pinv)
          = B * B.pinv + ((B * B.pinv * Kᵀ) - Kᵀ) * S_A.pinv * K * B.pinv := by
            rw [Matrix.mul_add, Matrix.sub_mul, Matrix.sub_mul, Matrix.sub_mul]
            simp only [Matrix.mul_neg, Matrix.mul_assoc]
            abel
        _ = B * B.pinv := by
            rw [hBK, sub_self, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul, add_zero]
    rw [h11, h12, h21, h22]
  have hGM : G * M = M * G := by
    calc G * M = Gᵀ * Mᵀ := by rw [hG.eq, hM.eq]
      _ = (M * G)ᵀ := (transpose_mul M G).symm
      _ = M * G := by
        rw [hMG, fromBlocks_transpose]
        simp only [transpose_zero]
        have h1 : (S_A * S_A.pinv)ᵀ = S_A * S_A.pinv := by
          simpa only [conjTranspose_eq_transpose_of_trivial] using (isHermitian_mul_pinv S_A).eq
        have h2 : (B * B.pinv)ᵀ = B * B.pinv := by
          simpa only [conjTranspose_eq_transpose_of_trivial] using (isHermitian_mul_pinv B).eq
        rw [h1, h2]
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  rw [isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hMG]
    dsimp only [M]
    rw [fromBlocks_multiply]
    simp only [Matrix.zero_mul, zero_add, add_zero]
    have h11 : S_A * S_A.pinv * A = A := by
      calc S_A * S_A.pinv * A
          = S_A * S_A.pinv * (S_A + K * B.pinv * Kᵀ) := by rw [hS_def, sub_add_cancel]
        _ = S_A * S_A.pinv * S_A + (S_A * S_A.pinv * K) * B.pinv * Kᵀ := by
            rw [Matrix.mul_add]
            simp only [Matrix.mul_assoc]
        _ = S_A + K * B.pinv * Kᵀ := by rw [mul_pinv_mul_self, hSK]
        _ = A := by rw [hS_def, sub_add_cancel]
    rw [h11, hSK, hBK, mul_pinv_mul_self]
  · rw [Matrix.mul_assoc, hMG]
    dsimp only [G]
    rw [fromBlocks_multiply]
    simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.neg_mul]
    have h11 : S_A.pinv * (S_A * S_A.pinv) = S_A.pinv := by
      rw [← Matrix.mul_assoc, pinv_mul_self_mul_pinv]
    have h12 : -(S_A.pinv * K * B.pinv * (B * B.pinv)) = -(S_A.pinv * K * B.pinv) := by
      calc -(S_A.pinv * K * B.pinv * (B * B.pinv))
          = -(S_A.pinv * K * (B.pinv * B * B.pinv)) := by simp only [Matrix.mul_assoc]
        _ = -(S_A.pinv * K * B.pinv) := by rw [pinv_mul_self_mul_pinv]
    have h21 : -(B.pinv * Kᵀ * S_A.pinv * (S_A * S_A.pinv)) = -(B.pinv * Kᵀ * S_A.pinv) := by
      calc -(B.pinv * Kᵀ * S_A.pinv * (S_A * S_A.pinv))
          = -(B.pinv * Kᵀ * (S_A.pinv * S_A * S_A.pinv)) := by simp only [Matrix.mul_assoc]
        _ = -(B.pinv * Kᵀ * S_A.pinv) := by rw [pinv_mul_self_mul_pinv]
    have h22 : (B.pinv + B.pinv * Kᵀ * S_A.pinv * K * B.pinv) * (B * B.pinv) =
        B.pinv + B.pinv * Kᵀ * S_A.pinv * K * B.pinv := by
      rw [Matrix.add_mul, ← Matrix.mul_assoc B.pinv B B.pinv, pinv_mul_self_mul_pinv]
      congr 1
      calc B.pinv * Kᵀ * S_A.pinv * K * B.pinv * (B * B.pinv)
          = B.pinv * Kᵀ * S_A.pinv * K * (B.pinv * B * B.pinv) := by simp only [Matrix.mul_assoc]
        _ = B.pinv * Kᵀ * S_A.pinv * K * B.pinv := by rw [pinv_mul_self_mul_pinv]
    rw [h11, h12, h21, h22]
  · rw [hMG]
    exact IsHermitian.fromBlocks (isHermitian_mul_pinv S_A) conjTranspose_zero
      (isHermitian_mul_pinv B)
  · rw [hGM, hMG]
    exact IsHermitian.fromBlocks (isHermitian_mul_pinv S_A) conjTranspose_zero
      (isHermitian_mul_pinv B)

/-- **Banachiewicz–Schur Moore–Penrose formula (factored shear form)**: for symmetric `A`, `B` and
`(A, B)`-compatible `K`,
`(fromBlocks A K Kᵀ B).pinv = Qᵀ * fromBlocks S_A.pinv 0 0 B.pinv * Q` where
`Q = blockUpperShear (-(K * B.pinv))`. -/
theorem pinv_fromBlocks_of_isBlockCompatible_factored
    {A : Matrix m m ℝ} {B : Matrix n n ℝ} {K : Matrix m n ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (hcomp : IsBlockCompatible A B K) :
    (fromBlocks A K Kᵀ B).pinv =
      (blockUpperShear (-(K * B.pinv)))ᵀ *
        fromBlocks (genSchurComplement₂₂ A K Kᵀ B.pinv).pinv 0 0 B.pinv *
        blockUpperShear (-(K * B.pinv)) := by
  rw [transpose_blockUpperShear_mul_fromBlocks_mul_blockUpperShear _ hB]
  exact pinv_fromBlocks_of_isBlockCompatible hA hB hcomp

/-- **Dual Banachiewicz–Schur Moore–Penrose formula**: for symmetric `A`, `B` and
`(B, A)`-compatible `Kᵀ`, the Moore–Penrose pseudoinverse of `fromBlocks A K Kᵀ B` equals
`fromBlocks (A.pinv + A.pinv * K * S_B.pinv * Kᵀ * A.pinv) (-(A.pinv * K * S_B.pinv))
(-(S_B.pinv * Kᵀ * A.pinv)) S_B.pinv`, where `S_B = genSchurComplement₁₁ K Kᵀ B A.pinv`. -/
theorem pinv_fromBlocks_of_isBlockCompatible_swap
    {A : Matrix m m ℝ} {B : Matrix n n ℝ} {K : Matrix m n ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (hcomp : IsBlockCompatible B A Kᵀ) :
    (fromBlocks A K Kᵀ B).pinv =
      fromBlocks
        (A.pinv + A.pinv * K * (genSchurComplement₁₁ K Kᵀ B A.pinv).pinv * Kᵀ * A.pinv)
        (-(A.pinv * K * (genSchurComplement₁₁ K Kᵀ B A.pinv).pinv))
        (-((genSchurComplement₁₁ K Kᵀ B A.pinv).pinv * Kᵀ * A.pinv))
        (genSchurComplement₁₁ K Kᵀ B A.pinv).pinv := by
  have hre : (fromBlocks B Kᵀ K A).submatrix (Equiv.sumComm m n) (Equiv.sumComm m n) =
      fromBlocks A K Kᵀ B := by
    rw [Equiv.sumComm_apply, fromBlocks_submatrix_sum_swap_sum_swap]
  have hswap := pinv_fromBlocks_of_isBlockCompatible hB hA hcomp
  rw [genSchurComplement₂₂_transpose_eq_genSchurComplement₁₁, transpose_transpose] at hswap
  rw [← hre, pinv_submatrix_equiv, hswap, Equiv.sumComm_apply,
    fromBlocks_submatrix_sum_swap_sum_swap]

end BlockCompatibility

/-! ### 2. Schur-Complement Identities, Compatibility Independence, and Invertibility -/

section SchurIdentitiesAndInvertibility

section

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **Banachiewicz–Schur uniqueness identities**: when `A` and `B` are symmetric, `K` is
`(A, B)`-compatible, and `Kᵀ` is `(B, A)`-compatible, comparing the two Banachiewicz–Schur
forms of `(fromBlocks A K Kᵀ B).pinv` yields
1. `S_A.pinv * K * B.pinv = A.pinv * K * S_B.pinv`,
2. `S_A.pinv = A.pinv + A.pinv * K * S_B.pinv * Kᵀ * A.pinv`,
3. `S_B.pinv = B.pinv + B.pinv * Kᵀ * S_A.pinv * K * B.pinv`. -/
theorem schur_identities_of_isBlockCompatible
    {A : Matrix m m ℝ} {B : Matrix n n ℝ} {K : Matrix m n ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm)
    (hAB : IsBlockCompatible A B K) (hBA : IsBlockCompatible B A Kᵀ) :
    (genSchurComplement₂₂ A K Kᵀ B.pinv).pinv * K * B.pinv =
        A.pinv * K * (genSchurComplement₁₁ K Kᵀ B A.pinv).pinv ∧
      (genSchurComplement₂₂ A K Kᵀ B.pinv).pinv =
        A.pinv + A.pinv * K * (genSchurComplement₁₁ K Kᵀ B A.pinv).pinv * Kᵀ * A.pinv ∧
      (genSchurComplement₁₁ K Kᵀ B A.pinv).pinv =
        B.pinv + B.pinv * Kᵀ * (genSchurComplement₂₂ A K Kᵀ B.pinv).pinv * K * B.pinv := by
  have heq := (pinv_fromBlocks_of_isBlockCompatible hA hB hAB).symm.trans
    (pinv_fromBlocks_of_isBlockCompatible_swap hA hB hBA)
  have h12 := congrArg Matrix.toBlocks₁₂ heq
  have h11 := congrArg Matrix.toBlocks₁₁ heq
  have h22 := congrArg Matrix.toBlocks₂₂ heq
  simp only [toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₂₂] at h12 h11 h22
  exact ⟨neg_inj.mp h12, h11, h22.symm⟩

/-- Invertibility of the generalized Schur complement `S_A = genSchurComplement₂₂ A K Kᵀ B.pinv`
when `fromBlocks A K Kᵀ B` is a unit, `B` is symmetric, and `K * (1 - B.pinv * B) = 0`. -/
theorem isUnit_genSchurComplement₂₂_of_isUnit_fromBlocks
    {A : Matrix m m ℝ} {B : Matrix n n ℝ} {K : Matrix m n ℝ}
    (hB : B.IsSymm) (hu : IsUnit (fromBlocks A K Kᵀ B))
    (hK : K * (1 - B.pinv * B) = 0) :
    IsUnit (genSchurComplement₂₂ A K Kᵀ B.pinv) := by
  have hcongr := congrArg Matrix.det (blockUpperShear_mul_fromBlocks_mul_transpose A hB hK)
  rw [det_mul, det_mul, det_transpose, det_blockUpperShear, one_mul, mul_one,
    det_fromBlocks_zero₁₂] at hcongr
  have hdet : IsUnit (fromBlocks A K Kᵀ B).det := (isUnit_iff_isUnit_det _).mp hu
  rw [hcongr] at hdet
  exact (isUnit_iff_isUnit_det _).mpr (isUnit_of_mul_isUnit_left hdet)

/-- When `B` is invertible, `fromBlocks A K Kᵀ B` is invertible if and only if its Schur
complement `genSchurComplement₂₂ A K Kᵀ B⁻¹` is invertible. -/
theorem isUnit_fromBlocks_iff_isUnit_schur_of_isUnit
    {A : Matrix m m ℝ} {B : Matrix n n ℝ} {K : Matrix m n ℝ} (hB : IsUnit B) :
    IsUnit (fromBlocks A K Kᵀ B) ↔ IsUnit (genSchurComplement₂₂ A K Kᵀ B⁻¹) := by
  have hBdet : IsUnit B.det := (isUnit_iff_isUnit_det B).mp hB
  have hKB : K * B⁻¹ * B = K := by
    rw [Matrix.mul_assoc, nonsing_inv_mul B hBdet, Matrix.mul_one]
  have hdet := det_fromBlocks_of_mul_eq_left₂₂ A Kᵀ hKB
  rw [isUnit_iff_isUnit_det, isUnit_iff_isUnit_det, hdet, ← genSchurComplement₂₂_def]
  exact ⟨isUnit_of_mul_isUnit_right, hBdet.mul⟩

end

private lemma fin_two_diag_pinv_eq_self (d : Fin 2 → ℝ) (hd : ∀ i, d i = 0 ∨ d i = 1) :
    (diagonal d).pinv = diagonal d := by
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  have hdd : diagonal d * diagonal d = diagonal d := by
    rw [diagonal_mul_diagonal]
    congr 1
    ext i
    rcases hd i with h | h <;> simp [h]
  rw [isMoorePenroseInverse_iff, hdd, hdd]
  exact ⟨rfl, rfl, isHermitian_iff_isSymm.mpr (isSymm_diagonal _),
    isHermitian_iff_isSymm.mpr (isSymm_diagonal _)⟩

/-- **Independence of compatibility conditions**: concrete `Fin 2` witness showing that
`K * (1 - B.pinv * B) = 0` does not imply `(1 - S_A * S_A.pinv) * K = 0`, and symmetrically
`(1 - A * A.pinv) * K = 0` does not imply `K * (1 - S_B.pinv * S_B) = 0`. -/
theorem exists_fin_two_blockCompatibility_independence :
    ∃ (A B K : Matrix (Fin 2) (Fin 2) ℝ),
      A.IsSymm ∧ B.IsSymm ∧
        K * (1 - B.pinv * B) = 0 ∧
        (1 - genSchurComplement₂₂ A K Kᵀ B.pinv *
          (genSchurComplement₂₂ A K Kᵀ B.pinv).pinv) * K ≠ 0 ∧
        ¬ IsBlockCompatible A B K ∧
        (1 - A * A.pinv) * K = 0 ∧
        K * (1 - (genSchurComplement₁₁ K Kᵀ B A.pinv).pinv *
          genSchurComplement₁₁ K Kᵀ B A.pinv) ≠ 0 ∧
        ¬ IsBlockCompatible B A Kᵀ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal (fun i : Fin 2 ↦ if i = 0 then 1 else 0)
  let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal (fun i : Fin 2 ↦ if i = 1 then 1 else 0)
  let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 1 else 0
  have hA : A.IsSymm := isSymm_diagonal _
  have hB : B.IsSymm := isSymm_diagonal _
  have hApinv : A.pinv = A := fin_two_diag_pinv_eq_self _ fun i ↦ by fin_cases i <;> simp
  have hBpinv : B.pinv = B := fin_two_diag_pinv_eq_self _ fun i ↦ by fin_cases i <;> simp
  have hKB : K * (1 - B.pinv * B) = 0 := by
    rw [hBpinv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, K, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply]
  have hAK : (1 - A * A.pinv) * K = 0 := by
    rw [hApinv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, K, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply]
  have hSA0 : genSchurComplement₂₂ A K Kᵀ B.pinv = 0 := by
    rw [genSchurComplement₂₂_def, hBpinv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, B, K, Matrix.mul_apply]
  have hSB0 : genSchurComplement₁₁ K Kᵀ B A.pinv = 0 := by
    rw [genSchurComplement₁₁_def, hApinv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, B, K, Matrix.mul_apply]
  have hK_ne : K ≠ 0 := by
    intro h
    have h01 : K 0 1 = 0 := congrFun₂ h 0 1
    simp [K] at h01
  have hSA_ne : (1 - genSchurComplement₂₂ A K Kᵀ B.pinv *
      (genSchurComplement₂₂ A K Kᵀ B.pinv).pinv) * K ≠ 0 := by
    simpa [hSA0] using hK_ne
  have hSB_ne : K * (1 - (genSchurComplement₁₁ K Kᵀ B A.pinv).pinv *
      genSchurComplement₁₁ K Kᵀ B A.pinv) ≠ 0 := by
    simpa [hSB0] using hK_ne
  refine ⟨A, B, K, hA, hB, hKB, hSA_ne, fun h ↦ hSA_ne h.one_sub_schur_mul_pinv_mul,
    hAK, hSB_ne, fun h ↦ ?_⟩
  rw [isBlockCompatible_swap_iff hA hB] at h
  exact hSB_ne h.2

/-- **Sharpness witness on `Fin 1 ⊕ Fin 1`**: taking `A = 1`, `B = 0`, `K = 0` yields symmetric
blocks with `K * (1 - B.pinv * B) = 0` and invertible Schur complement `S_A = 1`, yet
`fromBlocks A K Kᵀ B` is singular. -/
theorem exists_fin_one_isUnit_schur_not_isUnit_fromBlocks :
    ∃ (A B K : Matrix (Fin 1) (Fin 1) ℝ),
      A.IsSymm ∧ B.IsSymm ∧ K * (1 - B.pinv * B) = 0 ∧
        IsUnit (genSchurComplement₂₂ A K Kᵀ B.pinv) ∧
        ¬ IsUnit (fromBlocks A K Kᵀ B) := by
  refine ⟨1, 0, 0, isSymm_one, isSymm_zero, by simp, ?_, ?_⟩
  · simp [genSchurComplement₂₂_def]
  · intro hu
    have hdet : IsUnit (fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 0).det :=
      (isUnit_iff_isUnit_det _).mp hu
    simp at hdet

end SchurIdentitiesAndInvertibility

/-! ### 3. Permutational Block Off-Diagonal Similarity and Simultaneous Pseudo-Invertibility -/

section PermOffDiagBlock

/-- A square matrix `M : Matrix N N ℝ` is permutationally similar to an off-diagonal block
matrix if there exist `n₁, n₂ : ℕ`, a bijection `e : Fin n₁ ⊕ Fin n₂ ≃ N`, and
`K : Matrix (Fin n₁) (Fin n₂) ℝ` such that `M.submatrix e e = fromBlocks 0 K Kᵀ 0`. -/
def IsPermOffDiagBlock {N : Type*} (M : Matrix N N ℝ) : Prop :=
  ∃ (n₁ n₂ : ℕ) (e : Fin n₁ ⊕ Fin n₂ ≃ N) (K : Matrix (Fin n₁) (Fin n₂) ℝ),
    M.submatrix e e = fromBlocks 0 K Kᵀ 0

/-- Definitional characterization of `IsPermOffDiagBlock`. -/
theorem isPermOffDiagBlock_def {N : Type*} (M : Matrix N N ℝ) :
    IsPermOffDiagBlock M ↔
      ∃ (n₁ n₂ : ℕ) (e : Fin n₁ ⊕ Fin n₂ ≃ N) (K : Matrix (Fin n₁) (Fin n₂) ℝ),
        M.submatrix e e = fromBlocks 0 K Kᵀ 0 :=
  Iff.rfl

/-- Characterization of `IsPermOffDiagBlock`. -/
@[grind =]
theorem isPermOffDiagBlock_iff {N : Type*} {M : Matrix N N ℝ} :
    IsPermOffDiagBlock M ↔
      ∃ (n₁ n₂ : ℕ) (e : Fin n₁ ⊕ Fin n₂ ≃ N) (K : Matrix (Fin n₁) (Fin n₂) ℝ),
        M.submatrix e e = fromBlocks 0 K Kᵀ 0 :=
  Iff.rfl

/-- Equivalence reindexing preserves `IsPermOffDiagBlock`. -/
theorem isPermOffDiagBlock_submatrix_equiv_iff {N N' : Type*} {M : Matrix N N ℝ}
    (f : N' ≃ N) :
    IsPermOffDiagBlock (M.submatrix f f) ↔ IsPermOffDiagBlock M := by
  constructor
  · rintro ⟨n₁, n₂, e, K, he⟩
    refine ⟨n₁, n₂, e.trans f, K, ?_⟩
    simpa only [submatrix_submatrix, Equiv.coe_trans] using he
  · rintro ⟨n₁, n₂, e, K, he⟩
    refine ⟨n₁, n₂, e.trans f.symm, K, ?_⟩
    ext i j
    simpa only [submatrix_apply, Equiv.trans_apply, f.apply_symm_apply] using
      congrFun₂ he i j

/-- Any equivalence `m ⊕ n ≃ N` putting `M` into off-diagonal block form witnesses
`IsPermOffDiagBlock M`. -/
theorem isPermOffDiagBlock_of_submatrix_equiv {m n N : Type*} [Finite m] [Finite n]
    {M : Matrix N N ℝ} (e : m ⊕ n ≃ N) (K : Matrix m n ℝ)
    (he : M.submatrix e e = fromBlocks 0 K Kᵀ 0) :
    IsPermOffDiagBlock M := by
  cases nonempty_fintype m
  cases nonempty_fintype n
  let em := (Fintype.equivFin m).symm
  let en := (Fintype.equivFin n).symm
  refine ⟨Fintype.card m, Fintype.card n, (Equiv.sumCongr em en).trans e, K.submatrix em en, ?_⟩
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · exact congrFun₂ he (Sum.inl (em i)) (Sum.inl (em j))
  · exact congrFun₂ he (Sum.inl (em i)) (Sum.inr (en j))
  · exact congrFun₂ he (Sum.inr (en i)) (Sum.inl (em j))
  · exact congrFun₂ he (Sum.inr (en i)) (Sum.inr (en j))

/-- Permutation-matrix conjugation bridge: for `e : m ≃ N` and permutation matrix
`P = e.symm.toPEquiv.toMatrix : Matrix N m ℝ`, `Pᵀ * M * P = M.submatrix e e`, `Pᵀ * P = 1`, and
`P * Pᵀ = 1`. -/
theorem submatrix_eq_transpose_mul_pequiv {m N : Type*} [Fintype m] [Fintype N]
    [DecidableEq m] [DecidableEq N] (M : Matrix N N ℝ) (e : m ≃ N) :
    (e.symm.toPEquiv.toMatrix : Matrix N m ℝ)ᵀ * M * e.symm.toPEquiv.toMatrix =
        M.submatrix e e ∧
      (e.symm.toPEquiv.toMatrix : Matrix N m ℝ)ᵀ * e.symm.toPEquiv.toMatrix =
        (1 : Matrix m m ℝ) ∧
      (e.symm.toPEquiv.toMatrix : Matrix N m ℝ) * (e.symm.toPEquiv.toMatrix : Matrix N m ℝ)ᵀ =
        (1 : Matrix N N ℝ) := by
  set P : Matrix N m ℝ := e.symm.toPEquiv.toMatrix
  have hP : ∀ (x : N) (i : m), P x i = if x = e i then 1 else 0 := fun x i ↦ by
    simp only [P, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
    split_ifs with h1 h2 h2
    · rfl
    · exact False.elim (h2 (e.symm_apply_eq.mp h1))
    · exact False.elim (h1 (e.symm_apply_eq.mpr h2))
    · rfl
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    simp only [Matrix.mul_apply, transpose_apply, hP, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_ite, mul_one, mul_zero,
      submatrix_apply]
  · ext i j
    simp only [Matrix.mul_apply, transpose_apply, hP, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.one_apply, e.injective.eq_iff]
  · ext x y
    simp only [Matrix.mul_apply, transpose_apply, hP, mul_ite, mul_one, mul_zero,
      Matrix.one_apply]
    rw [Finset.sum_eq_single (e.symm y)]
    · simp [e.apply_symm_apply]
    · intro k _ hk
      have hne : y ≠ e k := fun h ↦ hk (e.symm_apply_eq.mpr h).symm
      simp [hne]
    · intro hk; exact False.elim (hk (Finset.mem_univ _))

section Simul

/-- If `M` is positively pseudo-invertible and reindexes via `e : m ⊕ n ≃ N` to
`fromBlocks 0 K Kᵀ 0`, then `M` is negatively pseudo-invertible. -/
theorem isNegPseudoInvertible_of_pos_of_submatrix_offDiag
    {m n N : Type*} [Fintype N] [DecidableEq N]
    {M : Matrix N N ℝ} (e : m ⊕ n ≃ N) (K : Matrix m n ℝ)
    (he : M.submatrix e e = fromBlocks 0 K Kᵀ 0) (hpos : IsPosPseudoInvertible M) :
    IsNegPseudoInvertible M := by
  classical
  have : Finite m := Finite.of_injective (e ∘ Sum.inl) (e.injective.comp Sum.inl_injective)
  have : Finite n := Finite.of_injective (e ∘ Sum.inr) (e.injective.comp Sum.inr_injective)
  cases nonempty_fintype m
  cases nonempty_fintype n
  have hpos_blk :
      IsPosPseudoInvertible (fromBlocks (0 : Matrix m m ℝ) K Kᵀ (0 : Matrix n n ℝ)) := by
    rwa [← he, isPosPseudoInvertible_submatrix_equiv_iff e]
  obtain ⟨hsym, s, hs, hnn⟩ := isPosPseudoInvertible_iff.mp hpos_blk
  let s' : m ⊕ n → ℝ := Sum.elim (s ∘ Sum.inl) (-(s ∘ Sum.inr))
  have hs' : Discrepancy.IsSignVector s' := fun x ↦ by
    rcases x with i | j
    · exact hs (Sum.inl i)
    · exact (hs.comp Sum.inr).neg j
  have hneg_blk :
      IsNegPseudoInvertible (fromBlocks (0 : Matrix m m ℝ) K Kᵀ (0 : Matrix n n ℝ)) := by
    refine isNegPseudoInvertible_iff.mpr ⟨hsym, s', hs', fun u v ↦ ?_⟩
    have hinv := pinv_fromBlocks_offDiag K
    have hdiag : ∀ i j,
        (diagonal s' * (fromBlocks (0 : Matrix m m ℝ) K Kᵀ 0).pinv * diagonal s') i j =
        -(diagonal s * (fromBlocks (0 : Matrix m m ℝ) K Kᵀ 0).pinv * diagonal s) i j := by
      intro i j
      rw [hinv]
      rcases i with i | i <;> rcases j with j | j <;>
        simp [s', mul_diagonal, diagonal_mul]
    rw [hdiag u v, neg_nonpos]
    exact hnn u v
  rw [← he, isNegPseudoInvertible_submatrix_equiv_iff e] at hneg_blk
  exact hneg_blk

/-- If `M` is negatively pseudo-invertible and reindexes via `e : m ⊕ n ≃ N` to
`fromBlocks 0 K Kᵀ 0`, then `M` is positively pseudo-invertible. -/
theorem isPosPseudoInvertible_of_neg_of_submatrix_offDiag
    {m n N : Type*} [Fintype N] [DecidableEq N]
    {M : Matrix N N ℝ} (e : m ⊕ n ≃ N) (K : Matrix m n ℝ)
    (he : M.submatrix e e = fromBlocks 0 K Kᵀ 0) (hneg : IsNegPseudoInvertible M) :
    IsPosPseudoInvertible M := by
  have hnege : (-M).submatrix e e = fromBlocks 0 (-K) (-K)ᵀ 0 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simpa [submatrix_apply] using congrArg Neg.neg (congrFun₂ he (Sum.inl i) (Sum.inl j))
    · exact congrArg Neg.neg (congrFun₂ he (Sum.inl i) (Sum.inr j))
    · exact congrArg Neg.neg (congrFun₂ he (Sum.inr i) (Sum.inl j))
    · simpa [submatrix_apply] using congrArg Neg.neg (congrFun₂ he (Sum.inr i) (Sum.inr j))
  rw [← isPosPseudoInvertible_neg_iff] at hneg
  rw [← isNegPseudoInvertible_neg_iff]
  exact isNegPseudoInvertible_of_pos_of_submatrix_offDiag e (-K) hnege hneg

variable {m n N : Type*} [Fintype m] [Fintype n] [Fintype N]
  [DecidableEq m] [DecidableEq n] [DecidableEq N]

/-- If `M` is positively pseudo-invertible and permutationally similar to an off-diagonal block
matrix, then `M` is negatively pseudo-invertible. -/
theorem isNegPseudoInvertible_of_pos_of_isPermOffDiagBlock {M : Matrix N N ℝ}
    (hpos : IsPosPseudoInvertible M) (hoff : IsPermOffDiagBlock M) :
    IsNegPseudoInvertible M := by
  obtain ⟨n₁, n₂, e, K, he⟩ := hoff
  exact isNegPseudoInvertible_of_pos_of_submatrix_offDiag e K he hpos

/-- If `M` is negatively pseudo-invertible and permutationally similar to an off-diagonal block
matrix, then `M` is positively pseudo-invertible. -/
theorem isPosPseudoInvertible_of_neg_of_isPermOffDiagBlock {M : Matrix N N ℝ}
    (hneg : IsNegPseudoInvertible M) (hoff : IsPermOffDiagBlock M) :
    IsPosPseudoInvertible M := by
  obtain ⟨n₁, n₂, e, K, he⟩ := hoff
  exact isPosPseudoInvertible_of_neg_of_submatrix_offDiag e K he hneg

/-- Equivalence of positive and negative pseudo-invertibility for matrices permutationally similar
to an off-diagonal block matrix. -/
theorem isPosPseudoInvertible_iff_isNegPseudoInvertible_of_isPermOffDiagBlock {M : Matrix N N ℝ}
    (hoff : IsPermOffDiagBlock M) :
    IsPosPseudoInvertible M ↔ IsNegPseudoInvertible M :=
  ⟨fun h ↦ isNegPseudoInvertible_of_pos_of_isPermOffDiagBlock h hoff,
    fun h ↦ isPosPseudoInvertible_of_neg_of_isPermOffDiagBlock h hoff⟩

/-- If a real symmetric matrix `M` is both positively and negatively pseudo-invertible, then `M` is
permutationally similar to an off-diagonal block matrix `fromBlocks 0 K Kᵀ 0`. -/
theorem isPermOffDiagBlock_of_pos_of_neg {M : Matrix N N ℝ}
    (hpos : IsPosPseudoInvertible M) (hneg : IsNegPseudoInvertible M) :
    IsPermOffDiagBlock M := by
  classical
  obtain ⟨hsym, s₁, hs₁, hp⟩ := isPosPseudoInvertible_iff.mp hpos
  obtain ⟨_, s₂, hs₂, hn⟩ := isNegPseudoInvertible_iff.mp hneg
  let s : N → ℝ := fun i ↦ s₁ i * s₂ i
  have hs : Discrepancy.IsSignVector s := isSignVector_mul hs₁ hs₂
  have hconj := diagonal_mul_conj_eq_neg_of_pos_neg hs₁ hs₂ hp hn
  have hpair : ∀ i j : N, s i * M i j * s j = -M i j := fun i j ↦ by
    have h := congrFun₂ hconj i j
    simpa only [s, mul_diagonal, diagonal_mul, Matrix.neg_apply] using h
  let P₁ := {i : N // s i = 1}
  let P₂ := {i : N // s i = -1}
  let eSum : P₁ ⊕ P₂ ≃ N :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun i ↦ if h : s i = 1 then Sum.inl ⟨i, h⟩
        else Sum.inr ⟨i, (hs i).resolve_left h⟩
      left_inv := fun x ↦ by
        rcases x with ⟨i, hi⟩ | ⟨i, hi⟩
        · simp [hi]
        · have hne : s i ≠ 1 := by linarith
          simp [hne]
      right_inv := fun i ↦ by
        by_cases h : s i = 1 <;> simp [h] }
  let e : Fin (Fintype.card P₁) ⊕ Fin (Fintype.card P₂) ≃ N :=
    (Equiv.sumCongr (Fintype.equivFin P₁).symm (Fintype.equivFin P₂).symm).trans eSum
  have he_inl : ∀ i : Fin (Fintype.card P₁), s (e (Sum.inl i)) = 1 := fun i ↦
    ((Fintype.equivFin P₁).symm i).2
  have he_inr : ∀ j : Fin (Fintype.card P₂), s (e (Sum.inr j)) = -1 := fun j ↦
    ((Fintype.equivFin P₂).symm j).2
  let K : Matrix (Fin (Fintype.card P₁)) (Fin (Fintype.card P₂)) ℝ :=
    Matrix.of fun i j ↦ M (e (Sum.inl i)) (e (Sum.inr j))
  refine ⟨Fintype.card P₁, Fintype.card P₂, e, K, ?_⟩
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · have h0 := hpair (e (Sum.inl i)) (e (Sum.inl j))
    rw [he_inl i, he_inl j, one_mul, mul_one] at h0
    change M (e (Sum.inl i)) (e (Sum.inl j)) = 0
    linarith
  · rfl
  · simp only [submatrix_apply, fromBlocks_apply₂₁, transpose_apply, K, Matrix.of_apply]
    exact (hsym.apply (e (Sum.inr i)) (e (Sum.inl j))).symm
  · have h0 := hpair (e (Sum.inr i)) (e (Sum.inr j))
    rw [he_inr i, he_inr j] at h0
    change M (e (Sum.inr i)) (e (Sum.inr j)) = 0
    linarith

/-- Characterization of simultaneous positive and negative pseudo-invertibility for an off-diagonal
block matrix `fromBlocks 0 K Kᵀ 0` via same-sign signature conjugation of `K.pinv`. -/
theorem isPos_and_isNeg_pseudoInvertible_fromBlocks_offDiag_iff (K : Matrix m n ℝ) :
    (IsPosPseudoInvertible (fromBlocks (0 : Matrix m m ℝ) K Kᵀ (0 : Matrix n n ℝ)) ∧
        IsNegPseudoInvertible (fromBlocks (0 : Matrix m m ℝ) K Kᵀ (0 : Matrix n n ℝ))) ↔
      ∃ (sA : m → ℝ) (sB : n → ℝ),
        Discrepancy.IsSignVector sA ∧ Discrepancy.IsSignVector sB ∧
          ((∀ i j, 0 ≤ (diagonal sB * K.pinv * diagonal sA) i j) ∨
            (∀ i j, (diagonal sB * K.pinv * diagonal sA) i j ≤ 0)) := by
  set M := fromBlocks (0 : Matrix m m ℝ) K Kᵀ (0 : Matrix n n ℝ)
  have hMsym : M.IsSymm := by
    simp only [M, IsSymm, fromBlocks_transpose, transpose_zero, transpose_transpose]
  constructor
  · rintro ⟨hpos, _⟩
    obtain ⟨_, s, hs, hnn⟩ := isPosPseudoInvertible_iff.mp hpos
    refine ⟨s ∘ Sum.inl, s ∘ Sum.inr, hs.comp Sum.inl, hs.comp Sum.inr, Or.inl fun i j ↦ ?_⟩
    have h := hnn (Sum.inr i) (Sum.inl j)
    simpa only [M, pinv_fromBlocks_offDiag, mul_diagonal, diagonal_mul, fromBlocks_apply₂₁,
      Function.comp_apply] using h
  · rintro ⟨sA, sB, hsA, hsB, hK⟩
    have hMpos_of : ∀ (sB' : n → ℝ), Discrepancy.IsSignVector sB' →
        (∀ i j, 0 ≤ (diagonal sB' * K.pinv * diagonal sA) i j) →
        IsPosPseudoInvertible M := by
      intro sB' hsB' hnn'
      refine isPosPseudoInvertible_iff.mpr
        ⟨hMsym, Sum.elim sA sB',
          (fun x ↦ match x with | Sum.inl i => hsA i | Sum.inr j => hsB' j),
          fun u v ↦ ?_⟩
      rw [show M.pinv = fromBlocks 0 K.pinvᵀ K.pinv 0 from pinv_fromBlocks_offDiag K]
      rcases u with i | i <;> rcases v with j | j
      · simp [mul_diagonal, diagonal_mul]
      · simpa [mul_diagonal, diagonal_mul, mul_comm, mul_left_comm, mul_assoc] using hnn' j i
      · simpa [mul_diagonal, diagonal_mul] using hnn' i j
      · simp [mul_diagonal, diagonal_mul]
    have hMpos : IsPosPseudoInvertible M := by
      rcases hK with hpos | hneg
      · exact hMpos_of sB hsB hpos
      · refine hMpos_of (-sB) hsB.neg fun i j ↦ ?_
        have hij := hneg i j
        simp only [mul_diagonal, diagonal_mul, Pi.neg_apply, neg_mul] at hij ⊢
        linarith
    exact ⟨hMpos, isNegPseudoInvertible_of_pos_of_submatrix_offDiag (Equiv.refl _) K
      (by simp [M]) hMpos⟩

end Simul

end PermOffDiagBlock

/-! ### 4. Sufficient Conditions for Block Pseudo-Invertibility and Non-Vacuity Witnesses -/

section BlockPseudoInvertible

private lemma diagonal_sumElim {m n : Type*} [DecidableEq m] [DecidableEq n]
    (u : m → ℝ) (v : n → ℝ) :
    diagonal (Sum.elim u v) = fromBlocks (diagonal u) 0 0 (diagonal v) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [diagonal_apply, Sum.elim_inl, Sum.elim_inr]

private lemma mul_nonneg_entry {p q r : Type*} [Fintype q]
    {X : Matrix p q ℝ} {Y : Matrix q r ℝ}
    (hX : ∀ i k, 0 ≤ X i k) (hY : ∀ k j, 0 ≤ Y k j) :
    ∀ i j, 0 ≤ (X * Y) i j := fun i j ↦
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (hX i k) (hY k j)

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- **Block sufficient criterion for positive pseudo-invertibility**: if `A` and `B` are symmetric,
`K` is `(A, B)`-compatible, `diagonal sA * S_A.pinv * diagonal sA ≥ 0`,
`diagonal sB * B.pinv * diagonal sB ≥ 0`, and `diagonal sA * K * diagonal sB` has entries of a
single sign, then `fromBlocks A K Kᵀ B` is positively pseudo-invertible. -/
theorem IsPosPseudoInvertible.fromBlocks_of_isBlockCompatible
    {A : Matrix m m ℝ} {B : Matrix n n ℝ} {K : Matrix m n ℝ}
    {sA : m → ℝ} {sB : n → ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (hcomp : IsBlockCompatible A B K)
    (hsA : Discrepancy.IsSignVector sA) (hsB : Discrepancy.IsSignVector sB)
    (hSA : ∀ i j,
      0 ≤ (diagonal sA * (genSchurComplement₂₂ A K Kᵀ B.pinv).pinv * diagonal sA) i j)
    (hBpos : ∀ i j, 0 ≤ (diagonal sB * B.pinv * diagonal sB) i j)
    (hK : (∀ i j, 0 ≤ (diagonal sA * K * diagonal sB) i j) ∨
      (∀ i j, (diagonal sA * K * diagonal sB) i j ≤ 0)) :
    IsPosPseudoInvertible (fromBlocks A K Kᵀ B) := by
  have hMsym : (fromBlocks A K Kᵀ B).IsSymm := by
    rw [IsSymm, fromBlocks_transpose, hA.eq, hB.eq, transpose_transpose]
  set S_A := genSchurComplement₂₂ A K Kᵀ B.pinv
  have hpinv := pinv_fromBlocks_of_isBlockCompatible hA hB hcomp
  have pos_of_nonneg : ∀ (sB' : n → ℝ), Discrepancy.IsSignVector sB' →
      (∀ i j, 0 ≤ (diagonal sB' * B.pinv * diagonal sB') i j) →
      (∀ i j, 0 ≤ (diagonal sA * K * diagonal sB') i j) →
      IsPosPseudoInvertible (fromBlocks A K Kᵀ B) := by
    intro sB' hsB' hBnn hKnn
    refine isPosPseudoInvertible_iff.mpr ⟨hMsym, Sum.elim sA (-sB'), fun x ↦ ?_, fun u v ↦ ?_⟩
    · rcases x with i | j
      · exact hsA i
      · exact hsB'.neg j
    · set DA : Matrix m m ℝ := diagonal sA
      set DB : Matrix n n ℝ := diagonal sB'
      have hDA : DA * DA = 1 := diagonal_sign_mul_self hsA
      have hDB : DB * DB = 1 := diagonal_sign_mul_self hsB'
      have hconj :
          diagonal (Sum.elim sA (-sB')) * (fromBlocks A K Kᵀ B).pinv *
              diagonal (Sum.elim sA (-sB')) =
            fromBlocks (DA * S_A.pinv * DA)
              ((DA * S_A.pinv * DA) * (DA * K * DB) * (DB * B.pinv * DB))
              ((DB * B.pinv * DB) * (DA * K * DB)ᵀ * (DA * S_A.pinv * DA))
              (DB * B.pinv * DB +
                (DB * B.pinv * DB) * (DA * K * DB)ᵀ * (DA * S_A.pinv * DA) *
                  (DA * K * DB) * (DB * B.pinv * DB)) := by
        have hdiag_neg : diagonal (-sB') = -DB := (diagonal_neg sB').symm
        rw [diagonal_sumElim, hdiag_neg, hpinv, fromBlocks_multiply, fromBlocks_multiply]
        simp only [Matrix.zero_mul, Matrix.mul_zero, neg_zero, zero_add, add_zero, Matrix.neg_mul,
          Matrix.mul_neg, neg_neg]
        have h12 : DA * (S_A.pinv * K * B.pinv) * DB =
            (DA * S_A.pinv * DA) * (DA * K * DB) * (DB * B.pinv * DB) := by
          calc DA * (S_A.pinv * K * B.pinv) * DB
              = DA * S_A.pinv * (DA * DA) * K * (DB * DB) * B.pinv * DB := by
                simp only [hDA, hDB, Matrix.mul_one, Matrix.mul_assoc]
            _ = (DA * S_A.pinv * DA) * (DA * K * DB) * (DB * B.pinv * DB) := by
                simp only [Matrix.mul_assoc]
        have h21 : DB * (B.pinv * Kᵀ * S_A.pinv) * DA =
            (DB * B.pinv * DB) * (DA * K * DB)ᵀ * (DA * S_A.pinv * DA) := by
          rw [transpose_mul, transpose_mul, diagonal_transpose, diagonal_transpose]
          calc DB * (B.pinv * Kᵀ * S_A.pinv) * DA
              = DB * B.pinv * (DB * DB) * Kᵀ * (DA * DA) * S_A.pinv * DA := by
                simp only [hDA, hDB, Matrix.mul_one, Matrix.mul_assoc]
            _ = (DB * B.pinv * DB) * (DB * Kᵀ * DA) * (DA * S_A.pinv * DA) := by
                simp only [Matrix.mul_assoc]
            _ = (DB * B.pinv * DB) * (diagonal sB' * (Kᵀ * diagonal sA)) *
                  (DA * S_A.pinv * DA) := by dsimp only [DA, DB]; simp only [Matrix.mul_assoc]
        have h22 : DB * (B.pinv + B.pinv * Kᵀ * S_A.pinv * K * B.pinv) * DB =
            DB * B.pinv * DB + (DB * B.pinv * DB) * (DA * K * DB)ᵀ *
              (DA * S_A.pinv * DA) * (DA * K * DB) * (DB * B.pinv * DB) := by
          rw [Matrix.mul_add, Matrix.add_mul, transpose_mul, transpose_mul, diagonal_transpose,
            diagonal_transpose]
          congr 1
          calc DB * (B.pinv * Kᵀ * S_A.pinv * K * B.pinv) * DB
              = DB * B.pinv * (DB * DB) * Kᵀ * (DA * DA) * S_A.pinv * (DA * DA) *
                  K * (DB * DB) * B.pinv * DB := by
                simp only [hDA, hDB, Matrix.mul_one, Matrix.mul_assoc]
            _ = (DB * B.pinv * DB) * (DB * Kᵀ * DA) * (DA * S_A.pinv * DA) *
                  (DA * K * DB) * (DB * B.pinv * DB) := by
                simp only [Matrix.mul_assoc]
            _ = (DB * B.pinv * DB) * (diagonal sB' * (Kᵀ * diagonal sA)) *
                  (DA * S_A.pinv * DA) * (DA * K * DB) * (DB * B.pinv * DB) := by
                dsimp only [DA, DB]; simp only [Matrix.mul_assoc]
        rw [h12, h21, h22]
      rw [hconj]
      have hKTnn : ∀ i j, 0 ≤ (DA * K * DB)ᵀ i j := fun i j ↦ hKnn j i
      have h12nn : ∀ i j,
          0 ≤ ((DA * S_A.pinv * DA) * (DA * K * DB) * (DB * B.pinv * DB)) i j :=
        mul_nonneg_entry (mul_nonneg_entry hSA hKnn) hBnn
      have h21nn : ∀ i j,
          0 ≤ ((DB * B.pinv * DB) * (DA * K * DB)ᵀ * (DA * S_A.pinv * DA)) i j :=
        mul_nonneg_entry (mul_nonneg_entry hBnn hKTnn) hSA
      have h22nn : ∀ i j, 0 ≤ (DB * B.pinv * DB +
          (DB * B.pinv * DB) * (DA * K * DB)ᵀ * (DA * S_A.pinv * DA) *
            (DA * K * DB) * (DB * B.pinv * DB)) i j := fun i j ↦
        add_nonneg (hBnn i j) (mul_nonneg_entry (mul_nonneg_entry h21nn hKnn) hBnn i j)
      rcases u with i | i <;> rcases v with j | j
      · exact hSA i j
      · exact h12nn i j
      · exact h21nn i j
      · exact h22nn i j
  rcases hK with hKpos | hKneg
  · exact pos_of_nonneg sB hsB hBpos hKpos
  · refine pos_of_nonneg (-sB) hsB.neg (fun i j ↦ ?_) (fun i j ↦ ?_)
    · simpa [diagonal_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg] using hBpos i j
    · simpa [diagonal_neg, Matrix.mul_neg] using hKneg i j

/-- **Block sufficient criterion for negative pseudo-invertibility**: if `A` and `B` are symmetric,
`K` is `(A, B)`-compatible, `diagonal sA * S_A.pinv * diagonal sA ≤ 0`,
`diagonal sB * B.pinv * diagonal sB ≤ 0`, and `diagonal sA * K * diagonal sB` has entries of a
single sign, then `fromBlocks A K Kᵀ B` is negatively pseudo-invertible. (Equivalently, signing
with `Sum.elim sA sB` when `diagonal sA * K * diagonal sB ≥ 0` and `Sum.elim sA (-sB)` when
`diagonal sA * K * diagonal sB ≤ 0` renders `(fromBlocks A K Kᵀ B).pinv` entrywise
nonpositive.) -/
theorem IsNegPseudoInvertible.fromBlocks_of_isBlockCompatible
    {A : Matrix m m ℝ} {B : Matrix n n ℝ} {K : Matrix m n ℝ}
    {sA : m → ℝ} {sB : n → ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (hcomp : IsBlockCompatible A B K)
    (hsA : Discrepancy.IsSignVector sA) (hsB : Discrepancy.IsSignVector sB)
    (hSA : ∀ i j,
      (diagonal sA * (genSchurComplement₂₂ A K Kᵀ B.pinv).pinv * diagonal sA) i j ≤ 0)
    (hBneg : ∀ i j, (diagonal sB * B.pinv * diagonal sB) i j ≤ 0)
    (hK : (∀ i j, 0 ≤ (diagonal sA * K * diagonal sB) i j) ∨
      (∀ i j, (diagonal sA * K * diagonal sB) i j ≤ 0)) :
    IsNegPseudoInvertible (fromBlocks A K Kᵀ B) := by
  have hS_neg := genSchurComplement₂₂_neg A B K
  have hcomp_neg : IsBlockCompatible (-A) (-B) (-K) :=
    (isBlockCompatible_neg_iff A B K).mpr hcomp
  have hSA_pos : ∀ i j, 0 ≤ (diagonal sA *
      (genSchurComplement₂₂ (-A) (-K) (-K)ᵀ (-B).pinv).pinv * diagonal sA) i j := by
    intro i j
    rw [hS_neg, pinv_neg, Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_apply, neg_nonneg]
    exact hSA i j
  have hBpos : ∀ i j, 0 ≤ (diagonal sB * (-B).pinv * diagonal sB) i j := by
    intro i j
    rw [pinv_neg, Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_apply, neg_nonneg]
    exact hBneg i j
  have hK_neg : (∀ i j, 0 ≤ (diagonal sA * (-K) * diagonal sB) i j) ∨
      (∀ i j, (diagonal sA * (-K) * diagonal sB) i j ≤ 0) := by
    rcases hK with h | h
    · exact Or.inr fun i j ↦ by
        simpa only [Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_apply, neg_nonpos] using h i j
    · exact Or.inl fun i j ↦ by
        simpa only [Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_apply, neg_nonneg] using h i j
  have hpos := IsPosPseudoInvertible.fromBlocks_of_isBlockCompatible hA.neg hB.neg hcomp_neg
    hsA hsB hSA_pos hBpos hK_neg
  have hblk_neg : -(fromBlocks A K Kᵀ B) = fromBlocks (-A) (-K) (-K)ᵀ (-B) := by
    rw [fromBlocks_neg, transpose_neg]
  rw [← isPosPseudoInvertible_neg_iff, hblk_neg]
  exact hpos

end BlockPseudoInvertible

/-! ### 5. Concrete `Fin 2 ⊕ Fin 2` Non-Vacuity Witnesses -/

section Witnesses

private lemma fin_two_antiDiag_mul_self :
    (Matrix.of fun i j : Fin 2 ↦ if i ≠ j then (1 : ℝ) else 0) *
      (Matrix.of fun i j : Fin 2 ↦ if i ≠ j then (1 : ℝ) else 0) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma fin_two_antiDiag_pinv :
    (Matrix.of fun i j : Fin 2 ↦ if i ≠ j then (1 : ℝ) else 0).pinv =
      Matrix.of fun i j : Fin 2 ↦ if i ≠ j then (1 : ℝ) else 0 := by
  have hsq := fin_two_antiDiag_mul_self
  have hu : IsUnit (Matrix.of fun i j : Fin 2 ↦ if i ≠ j then (1 : ℝ) else 0) :=
    isUnit_iff_exists_inv.mpr ⟨_, hsq⟩
  rw [IsUnit.pinv_eq_inv hu]
  exact inv_eq_left_inv hsq

/-- **Singular bridged `Fin 2 ⊕ Fin 2` witness**: with `A = diag(2, 1)`, singular rank-1
`B = ones 2`, and `K = [[1, 1], [0, 0]]`, both `K` is `(A, B)`-compatible and `Kᵀ` is
`(B, A)`-compatible with nontrivial Schur complements `S_A = 1 ≠ A` and `S_B = (2⁻¹) • B ≠ B`,
satisfying the uniqueness identities and positive pseudo-invertibility of
`fromBlocks A K Kᵀ B`, while negating `(A, B)` yields negative pseudo-invertibility. -/
theorem exists_fin_two_fromBlocks_singular_witness :
    ∃ (A B K : Matrix (Fin 2) (Fin 2) ℝ),
      A.IsSymm ∧ B.IsSymm ∧ ¬ IsUnit B ∧
        genSchurComplement₂₂ A K Kᵀ B.pinv ≠ A ∧
        genSchurComplement₁₁ K Kᵀ B A.pinv ≠ B ∧
        IsBlockCompatible A B K ∧ IsBlockCompatible B A Kᵀ ∧
        (genSchurComplement₂₂ A K Kᵀ B.pinv).pinv * K * B.pinv =
          A.pinv * K * (genSchurComplement₁₁ K Kᵀ B A.pinv).pinv ∧
        IsPosPseudoInvertible (fromBlocks A K Kᵀ B) ∧
        IsNegPseudoInvertible (fromBlocks (-A) K Kᵀ (-B)) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal (fun i : Fin 2 ↦ if i = 0 then 2 else 1)
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ)
  let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i _ : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0
  have hA : A.IsSymm := isSymm_diagonal _
  have hB : B.IsSymm := by ext i j; simp [B]
  have hB_not_unit : ¬ IsUnit B := by
    intro hu
    have hdet := ((isUnit_iff_isUnit_det B).mp hu).ne_zero
    simp [B, Matrix.det_fin_two] at hdet
  have hBpinv : B.pinv = (1 / 4 : ℝ) • B := by
    have h := pinv_const_ones 2
    norm_num at h
    simpa [B] using h
  have hApinv : A.pinv = diagonal (fun i : Fin 2 ↦ if i = 0 then (2⁻¹ : ℝ) else 1) := by
    let Ainv : Matrix (Fin 2) (Fin 2) ℝ :=
      diagonal (fun i : Fin 2 ↦ if i = 0 then (2⁻¹ : ℝ) else 1)
    refine (IsUnit.pinv_eq_inv (isUnit_iff_exists_inv.mpr ⟨Ainv, ?_⟩)).trans
      (inv_eq_right_inv ?_)
    · rw [diagonal_mul_diagonal]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    · rw [diagonal_mul_diagonal]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
  have hSA : genSchurComplement₂₂ A K Kᵀ B.pinv = 1 := by
    rw [genSchurComplement₂₂_def, hBpinv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, B, K, Matrix.mul_apply]; norm_num
  have hSB : genSchurComplement₁₁ K Kᵀ B A.pinv = (2⁻¹ : ℝ) • B := by
    rw [genSchurComplement₁₁_def, hApinv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, K, Matrix.mul_apply] <;> norm_num
  have hSA_ne : genSchurComplement₂₂ A K Kᵀ B.pinv ≠ A := by
    intro h
    have h00 : (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = A 0 0 := congrFun₂ (hSA ▸ h) 0 0
    simp [A] at h00
  have hSB_ne : genSchurComplement₁₁ K Kᵀ B A.pinv ≠ B := by
    intro h
    have h00 : ((2⁻¹ : ℝ) • B) 0 0 = B 0 0 := congrFun₂ (hSB ▸ h) 0 0
    simp [B] at h00
  have hKB : K * (1 - B.pinv * B) = 0 := by
    rw [hBpinv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, K, Matrix.mul_apply, Matrix.one_apply] <;> norm_num
  have hcompAB : IsBlockCompatible A B K := by
    rw [isBlockCompatible_iff, hSA, pinv_one, Matrix.mul_one, sub_self, Matrix.zero_mul]
    exact ⟨hKB, rfl⟩
  have hcompBA : IsBlockCompatible B A Kᵀ := by
    rw [isBlockCompatible_swap_iff hA hB]
    refine ⟨?_, ?_⟩
    · rw [hApinv]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [A, K, Matrix.mul_apply, Matrix.one_apply]
    · rw [hSB, pinv_smul, hBpinv]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [B, K, Matrix.mul_apply, Matrix.one_apply] <;> norm_num
  have hs1 : Discrepancy.IsSignVector (fun _ : Fin 2 ↦ (1 : ℝ)) :=
    Discrepancy.isSignVector_const_one (Fin 2)
  have hpos : IsPosPseudoInvertible (fromBlocks A K Kᵀ B) := by
    refine IsPosPseudoInvertible.fromBlocks_of_isBlockCompatible hA hB hcompAB hs1 hs1
      (fun i j ↦ ?_) (fun i j ↦ ?_) (Or.inl fun i j ↦ ?_)
    · rw [hSA, pinv_one, diagonal_one, Matrix.one_mul, Matrix.mul_one]
      simp only [Matrix.one_apply]
      split_ifs <;> norm_num
    · rw [hBpinv, diagonal_one, Matrix.one_mul, Matrix.mul_one]
      simp [B]
    · rw [diagonal_one, Matrix.one_mul, Matrix.mul_one]
      fin_cases i <;> simp [K]
  have hneg : IsNegPseudoInvertible (fromBlocks (-A) K Kᵀ (-B)) := by
    have hSA' : genSchurComplement₂₂ (-A) K Kᵀ (-B).pinv = -1 := by
      rw [genSchurComplement₂₂_def, pinv_neg, Matrix.mul_neg, Matrix.neg_mul, sub_neg_eq_add]
      calc -A + K * B.pinv * Kᵀ = -(A - K * B.pinv * Kᵀ) := by abel
        _ = -1 := by rw [← genSchurComplement₂₂_def, hSA]
    have hcomp' : IsBlockCompatible (-A) (-B) K := by
      rw [isBlockCompatible_iff, hSA']
      simp only [pinv_neg, pinv_one, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_one,
        sub_self, Matrix.zero_mul]
      exact ⟨hKB, trivial⟩
    refine IsNegPseudoInvertible.fromBlocks_of_isBlockCompatible hA.neg hB.neg hcomp' hs1 hs1
      (fun i j ↦ ?_) (fun i j ↦ ?_) (Or.inl fun i j ↦ ?_)
    · rw [hSA', pinv_neg, pinv_one, diagonal_one, Matrix.one_mul, Matrix.mul_one]
      simp only [Matrix.neg_apply, Matrix.one_apply]
      split_ifs <;> norm_num
    · rw [pinv_neg, hBpinv, diagonal_one, Matrix.one_mul, Matrix.mul_one]
      simp [B]
    · rw [diagonal_one, Matrix.one_mul, Matrix.mul_one]
      fin_cases i <;> simp [K]
  have htheo1 := (schur_identities_of_isBlockCompatible hA hB hcompAB hcompBA).1
  exact ⟨A, B, K, hA, hB, hB_not_unit, hSA_ne, hSB_ne, hcompAB, hcompBA, htheo1, hpos, hneg⟩

/-- **Invertible bridged `Fin 2 ⊕ Fin 2` witness**: with `A = B = [[0, 1], [1, 0]]` and
`K = [[1, 1], [0, 0]]`, `fromBlocks A K Kᵀ B` is invertible with nontrivial Schur complement
`S_A = [[-2, 1], [1, 0]]` (`S_A⁻¹ = [[0, 1], [1, 2]]`), jointly satisfying compatibility, the
uniqueness identities, Schur unit characterization, and positive pseudo-invertibility. -/
theorem exists_fin_two_fromBlocks_isUnit_witness :
    ∃ (A B K : Matrix (Fin 2) (Fin 2) ℝ),
      A.IsSymm ∧ B.IsSymm ∧ IsUnit (fromBlocks A K Kᵀ B) ∧
        IsUnit (genSchurComplement₂₂ A K Kᵀ B.pinv) ∧
        IsBlockCompatible A B K ∧ IsBlockCompatible B A Kᵀ ∧
        IsPosPseudoInvertible (fromBlocks A K Kᵀ B) := by
  let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦ if i ≠ j then 1 else 0
  let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i _ : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0
  have hJsym : J.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J]
  have hJsq : J * J = 1 := fin_two_antiDiag_mul_self
  have hJunit : IsUnit J := isUnit_iff_exists_inv.mpr ⟨J, hJsq⟩
  have hJinv : J⁻¹ = J := inv_eq_left_inv hJsq
  have hJpinv : J.pinv = J := fin_two_antiDiag_pinv
  let Sinv : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then 0 else if i = 1 ∧ j = 1 then 2 else 1
  have hSA : genSchurComplement₂₂ J K Kᵀ J.pinv =
      Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then -2 else if i ≠ j then 1 else 0 := by
    rw [genSchurComplement₂₂_def, hJpinv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [J, K, Matrix.mul_apply, Fin.sum_univ_two] ; norm_num
  have hSASinv : genSchurComplement₂₂ J K Kᵀ J.pinv * Sinv = 1 := by
    rw [hSA]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Sinv, Matrix.mul_apply, Fin.sum_univ_two]
  have hSAunit : IsUnit (genSchurComplement₂₂ J K Kᵀ J.pinv) :=
    isUnit_iff_exists_inv.mpr ⟨Sinv, hSASinv⟩
  have hSApinv : (genSchurComplement₂₂ J K Kᵀ J.pinv).pinv = Sinv := by
    rw [IsUnit.pinv_eq_inv hSAunit]
    exact inv_eq_right_inv hSASinv
  have hMunit : IsUnit (fromBlocks J K Kᵀ J) := by
    rw [isUnit_fromBlocks_iff_isUnit_schur_of_isUnit hJunit, hJinv]
    simpa only [hJpinv] using hSAunit
  have hSB : genSchurComplement₁₁ K Kᵀ J J.pinv = J := by
    rw [genSchurComplement₁₁_def, hJpinv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [J, K, Matrix.mul_apply, Fin.sum_univ_two]
  have hcompAB : IsBlockCompatible J J K := by
    rw [isBlockCompatible_iff]
    refine ⟨?_, ?_⟩
    · rw [hJpinv, hJsq, sub_self, Matrix.mul_zero]
    · rw [hSApinv, hSASinv, sub_self, Matrix.zero_mul]
  have hcompBA : IsBlockCompatible J J Kᵀ := by
    rw [isBlockCompatible_swap_iff hJsym hJsym]
    refine ⟨?_, ?_⟩
    · rw [hJpinv, hJsq, sub_self, Matrix.zero_mul]
    · rw [hSB, hJpinv, hJsq, sub_self, Matrix.mul_zero]
  have hs1 : Discrepancy.IsSignVector (fun _ : Fin 2 ↦ (1 : ℝ)) :=
    Discrepancy.isSignVector_const_one (Fin 2)
  have hpos : IsPosPseudoInvertible (fromBlocks J K Kᵀ J) := by
    refine IsPosPseudoInvertible.fromBlocks_of_isBlockCompatible hJsym hJsym hcompAB hs1 hs1
      (fun i j ↦ ?_) (fun i j ↦ ?_) (Or.inl fun i j ↦ ?_)
    · rw [hSApinv, diagonal_one, Matrix.one_mul, Matrix.mul_one]
      fin_cases i <;> fin_cases j <;> simp [Sinv]
    · rw [hJpinv, diagonal_one, Matrix.one_mul, Matrix.mul_one]
      fin_cases i <;> fin_cases j <;> simp [J]
    · rw [diagonal_one, Matrix.one_mul, Matrix.mul_one]
      fin_cases i <;> simp [K]
  exact ⟨J, J, K, hJsym, hJsym, hMunit, hSAunit, hcompAB, hcompBA, hpos⟩

/-- **Simultaneous pseudo-invertibility `Fin 2 ⊕ Fin 2` witness**: for the off-diagonal block
matrix `M = fromBlocks 0 K Kᵀ 0` with lower-triangular `K = [[1, 0], [1, 1]]` (`K.pinv` has a
negative off-diagonal entry), `M` is simultaneously positively and negatively pseudo-invertible and
permutationally similar to off-diagonal block form. -/
theorem exists_fin_two_offDiag_simul_witness :
    ∃ (K : Matrix (Fin 2) (Fin 2) ℝ),
      IsPosPseudoInvertible (fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℝ) K Kᵀ 0) ∧
        IsNegPseudoInvertible (fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℝ) K Kᵀ 0) ∧
        IsPermOffDiagBlock (fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℝ) K Kᵀ 0) := by
  let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦ if j ≤ i then 1 else 0
  let Kinv : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else if i = 1 ∧ j = 0 then -1 else 0
  have hKKinv : K * Kinv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [K, Kinv, Matrix.mul_apply, Fin.sum_univ_two]
  have hKunit : IsUnit K := isUnit_iff_exists_inv.mpr ⟨Kinv, hKKinv⟩
  have hKpinv : K.pinv = Kinv := by
    rw [IsUnit.pinv_eq_inv hKunit]
    exact inv_eq_right_inv hKKinv
  let s : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
  have hs : Discrepancy.IsSignVector s := fun i ↦ by fin_cases i <;> simp [s]
  have hsim : IsPosPseudoInvertible (fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℝ) K Kᵀ 0) ∧
      IsNegPseudoInvertible (fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℝ) K Kᵀ 0) := by
    rw [isPos_and_isNeg_pseudoInvertible_fromBlocks_offDiag_iff]
    refine ⟨s, s, hs, hs, Or.inl fun i j ↦ ?_⟩
    rw [hKpinv]
    fin_cases i <;> fin_cases j <;> simp [s, Kinv, mul_diagonal, diagonal_mul]
  exact ⟨K, hsim.1, hsim.2, isPermOffDiagBlock_of_pos_of_neg hsim.1 hsim.2⟩

end Witnesses

end Papers.arxiv_2207_11563

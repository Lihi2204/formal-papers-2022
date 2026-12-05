/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Dirckx, D. Huybrechs, R. Ongenae, "On
   the Computation of the SVD of Fourier Submatrices", arXiv:2208.12583,
   https://arxiv.org/abs/2208.12583, DOI: https://doi.org/10.1007/s10915-023-02171-z. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianSpectralCount
public import Papers.arxiv_2208_12583.FourierSubmatrix

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Centered Fourier Window and Periodic Prolate Matrix

Formalization of Section 2.2 (`\label{ss:sinc}`, lines 110–144) of Simon Dirckx, Daan Huybrechs,
and Robbe Ongenae, *On the computation of the SVD of Fourier submatrices*
(`fouriersub.tex`), including the centered Fourier submatrix `C`,
the periodic prolate (Dirichlet kernel) matrix `S(p, q)`, its Gram factorization `Cᴴ * C = S(p, q)`
and spectral equivalence with the SVD of `A`, the repaired `q = N` orthogonal projection theorem,
and Erratum 1 disproofs.

## Main declarations

- **Centered Fourier window `C` (Eqs. (3)–(4), Footnote 1)**:
  - `centeredFourierWindow`, `centeredFourierWindow_def`,
    `centeredFourierWindow_apply`,
    `centeredFourierWindow_eq_shift_mul_fourierWindow_mul_shift`,
    `fourierWindow_eq_shift_mul_centeredFourierWindow_mul_shift`,
    `transpose_centeredFourierWindow`.
  - Unitary Gram relations and singular-value/rank invariance:
    `conjTranspose_fourierWindow_mul_self_eq`,
    `fourierWindow_mul_conjTranspose_eq`,
    `conjTranspose_centeredFourierWindow_mul_self_eq_shift`,
    `centeredFourierWindow_mul_conjTranspose_eq_shift`,
    `singularValues_centeredFourierWindow_eq`,
    `singularValues_centeredFourierWindow_pos`,
    `singularValues_centeredFourierWindow_le_sqrt`,
    `rank_centeredFourierWindow`.
- **Periodic prolate matrix `S(p, q)` (Eqs. (5)–(6), Footnote 2)**:
  - `periodicProlateMatrix`, `periodicProlateMatrix_def`,
    `periodicProlateMatrix_apply`, `periodicProlateMatrix_apply_self`,
    `periodicProlateMatrix_apply_ne`, `isSymm_periodicProlateMatrix`,
    `isHermitian_periodicProlateMatrix`, `trace_periodicProlateMatrix`.
  - Cosine/Dirichlet sum and Gram factorizations:
    `conjTranspose_centeredFourierWindow_mul_self_apply`,
    `sum_cos_mul_sin_eq_sin`,
    `conjTranspose_centeredFourierWindow_mul_self`,
    `centeredFourierWindow_mul_conjTranspose`.
  - Positivity, eigenvalue bounds, rank, SVD correspondence, and eigenvector transfer:
    `posSemidef_periodicProlateMatrix`,
    `eigenvalues₀_periodicProlateMatrix_eq_sq_singularValues`,
    `eigenvalues₀_periodicProlateMatrix_nonneg`,
    `eigenvalues_periodicProlateMatrix_nonneg`,
    `eigenvalues₀_periodicProlateMatrix_le`,
    `eigenvalues_periodicProlateMatrix_le`,
    `l2_opNorm_periodicProlateMatrix_le`,
    `rank_periodicProlateMatrix`,
    `eigenvalues₀_periodicProlateMatrix_pos_iff`,
    `conjTranspose_fourierWindow_mul_self_mulVec_of_periodicProlateMatrix`,
    `fourierWindow_mul_conjTranspose_mulVec_of_periodicProlateMatrix`,
    `periodicProlateMatrix_mulVec_centeredFourierWindow_mulVec`.
- **Special case `q = N`, repaired orthogonal projection, Erratum 1 disproofs, and witnesses**:
  - `periodicProlateMatrix_full_first`, `sq_periodicProlateMatrix_right_full`,
    `isStarProjection_inv_smul_periodicProlateMatrix`,
    `isStarProjection_inv_smul_map_periodicProlateMatrix`,
    `trace_inv_smul_periodicProlateMatrix`,
    `rank_inv_smul_periodicProlateMatrix`,
    `range_mulVecLin_map_periodicProlateMatrix_right_full`,
    `range_mulVecLin_map_periodicProlateMatrix_right_full_even`.
  - `not_isStarProjection_periodicProlateMatrix`,
    `erratum_periodicProlateMatrix_not_isStarProjection_two_one`,
    `erratum_periodicProlateMatrix_range_odd_one`,
    `erratum_periodicProlateMatrix_range_odd_three`,
    `periodicProlateMatrix_three_two_two_witness`.

## Source correspondence

- `fouriersub.tex`, Section 2.2 (`\label{ss:sinc}`, lines 110–144):
  - Eq. `\label{eq:C}` and Footnote 1 (explicit real-exponent branch cuts for `D_p^{-(q-1)/2}`,
    `D_q^{-(p-1)/2}`, and `C`):
    `centeredFourierWindow`,
    `centeredFourierWindow_eq_shift_mul_fourierWindow_mul_shift`,
    `transpose_centeredFourierWindow`.
  - Eq. `\label{eq:C_to_A}` (inverse recovery of `A` from `C` and unitary Gram/SVD equivalence):
    `fourierWindow_eq_shift_mul_centeredFourierWindow_mul_shift`,
    `conjTranspose_fourierWindow_mul_self_eq`,
    `fourierWindow_mul_conjTranspose_eq`,
    `singularValues_centeredFourierWindow_eq`,
    `singularValues_centeredFourierWindow_pos`,
    `singularValues_centeredFourierWindow_le_sqrt`,
    `rank_centeredFourierWindow`.
  - Eq. `\label{eq:sinc}` and Footnote 2 (periodic prolate / Dirichlet kernel matrix `S(p, q)`):
    `periodicProlateMatrix`, `isSymm_periodicProlateMatrix`,
    `isHermitian_periodicProlateMatrix`, `trace_periodicProlateMatrix`,
    `conjTranspose_centeredFourierWindow_mul_self_apply`,
    `sum_cos_mul_sin_eq_sin`.
  - Eq. `\label{eq:C_sinc}` and `fouriersub.tex:141` (`C^* C = S(p, q)`, `C C^* = S(q, p)`, and
    eigenvalue/singular-vector identification):
    `conjTranspose_centeredFourierWindow_mul_self`,
    `centeredFourierWindow_mul_conjTranspose`,
    `posSemidef_periodicProlateMatrix`,
    `eigenvalues₀_periodicProlateMatrix_eq_sq_singularValues`,
    `eigenvalues₀_periodicProlateMatrix_le`,
    `eigenvalues_periodicProlateMatrix_le`,
    `l2_opNorm_periodicProlateMatrix_le`,
    `rank_periodicProlateMatrix`,
    `eigenvalues₀_periodicProlateMatrix_pos_iff`,
    `conjTranspose_fourierWindow_mul_self_mulVec_of_periodicProlateMatrix`,
    `fourierWindow_mul_conjTranspose_mulVec_of_periodicProlateMatrix`,
    `periodicProlateMatrix_mulVec_centeredFourierWindow_mulVec`.
  - `fouriersub.tex:143` (special case `q = N`, repaired `N⁻¹ • S(p, N)` orthogonal projection and
    range formula, and non-projection for general `q`):
    `periodicProlateMatrix_full_first`, `sq_periodicProlateMatrix_right_full`,
    `isStarProjection_inv_smul_periodicProlateMatrix`,
    `isStarProjection_inv_smul_map_periodicProlateMatrix`,
    `trace_inv_smul_periodicProlateMatrix`,
    `rank_inv_smul_periodicProlateMatrix`,
    `range_mulVecLin_map_periodicProlateMatrix_right_full`,
    `range_mulVecLin_map_periodicProlateMatrix_right_full_even`,
    `periodicProlateMatrix_three_two_two_witness`.

## Formalization Notes

- **Erratum 1** (`fouriersub.tex`, Section 2.2, line 143):
  The source sentence asserts that for `q = N`, `S(p, N)` is an orthogonal projection onto
  `span{(ω^{-(j-1)((k-1)/2)})_{j=1}^N | k ∈ {2, 4, ..., p} ∪ {2N - p + 2, ..., 2N}}`.
  This contains two mathematical errors:
  1. *Missing `1 / N` normalization*: since `S(p, N) * S(p, N) = N • S(p, N)`
     (`sq_periodicProlateMatrix_right_full`), `S(p, N)` has nonzero eigenvalue `N` (not `1`)
     and fails idempotence whenever `N ≥ 2` and `1 ≤ p ≤ N`
     (`not_isStarProjection_periodicProlateMatrix`), disproved at `(N, p) = (2, 1)` by
     `erratum_periodicProlateMatrix_not_isStarProjection_two_one`. The true orthogonal
     projection is `(N : ℝ)⁻¹ • S(p, N)` (`isStarProjection_inv_smul_periodicProlateMatrix`).
  2. *Missing `Even p` hypothesis on the range index set*: the explicit index set
     `{2, 4, ..., p} ∪ {2N - p + 2, ..., 2N}` gives the true range when `Even p`
     (`range_mulVecLin_map_periodicProlateMatrix_right_full_even`), but is false when `p`
     is odd: at `(N, p) = (3, 1)` the source index set is empty, giving span dimension `0 ≠ 1 =
     rank S(1, 3)` (`erratum_periodicProlateMatrix_range_odd_one`); at `(N, p) = (4, 3)`
     the source index set `{2, 7}` has span dimension at most `2 < 3 = rank S(3, 4)` and its
     `k = 2` generator `j ↦ exp (-2πi j (1/2) / 4)` is not even in `range S(3, 4)`
     (`erratum_periodicProlateMatrix_range_odd_three`). For arbitrary `p ≤ N`, the true
     range is spanned by `j ↦ exp (2πi j (m - (p - 1) / 2) / N)` for `m : Fin p`
     (`range_mulVecLin_map_periodicProlateMatrix_right_full`).
-/

@[expose] public section

open scoped ComplexConjugate Matrix

namespace Papers.arxiv_2208_12583

open Matrix

/-! ### 1. Centered Fourier Window `C` -/

section CenteredFourierWindow

/-- The centered `p × q` Fourier submatrix `C` from Section 2.2 (Eq. (3)), with `(j, k)` entry
`exp (-2πi (j - (p - 1) / 2) (k - (q - 1) / 2) / N)` in `0`-based indexing. -/
noncomputable def centeredFourierWindow (N p q : ℕ) : Matrix (Fin p) (Fin q) ℂ :=
  Matrix.of fun (j : Fin p) (k : Fin q) ↦
    Complex.exp
      (-2 * Real.pi * Complex.I * ((j : ℂ) - ((p : ℂ) - 1) / 2) *
        ((k : ℂ) - ((q : ℂ) - 1) / 2) / (N : ℂ))

/-- Definitional expansion of `Papers.arxiv_2208_12583.centeredFourierWindow`. -/
theorem centeredFourierWindow_def (N p q : ℕ) :
    centeredFourierWindow N p q =
      Matrix.of fun (j : Fin p) (k : Fin q) ↦
        Complex.exp
          (-2 * Real.pi * Complex.I * ((j : ℂ) - ((p : ℂ) - 1) / 2) *
            ((k : ℂ) - ((q : ℂ) - 1) / 2) / (N : ℂ)) :=
  rfl

/-- Entrywise evaluation of `Papers.arxiv_2208_12583.centeredFourierWindow`. -/
@[simp, grind =]
theorem centeredFourierWindow_apply (N p q : ℕ) (j : Fin p) (k : Fin q) :
    centeredFourierWindow N p q j k =
      Complex.exp
        (-2 * Real.pi * Complex.I * ((j : ℂ) - ((p : ℂ) - 1) / 2) *
          ((k : ℂ) - ((q : ℂ) - 1) / 2) / (N : ℂ)) :=
  rfl

/-- Symmetric phase-shift factorization of `centeredFourierWindow` (Eq. (3), with explicit real
shift parameters fixing the Footnote 1 branch cuts for all `N, p, q : ℕ`). -/
theorem centeredFourierWindow_eq_shift_mul_fourierWindow_mul_shift (N p q : ℕ) :
    centeredFourierWindow N p q =
      Complex.exp
          (-2 * Real.pi * Complex.I * ((((p : ℂ) - 1) / 2) * (((q : ℂ) - 1) / 2)) / (N : ℂ)) •
        (fourierDiagShift N p (-(((q : ℝ) - 1) / 2)) * fourierWindow N p q *
          fourierDiagShift N q (-(((p : ℝ) - 1) / 2))) := by
  ext j k
  rw [centeredFourierWindow_apply, Matrix.smul_apply, smul_eq_mul, fourierDiagShift_def,
    fourierDiagShift_def, Matrix.mul_diagonal, Matrix.diagonal_mul, fourierWindow_apply,
    ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Inverse recovery of the leading Fourier submatrix `A` from `centeredFourierWindow` (Eq. (4)),
holding for all `N, p, q : ℕ`. -/
theorem fourierWindow_eq_shift_mul_centeredFourierWindow_mul_shift (N p q : ℕ) :
    fourierWindow N p q =
      Complex.exp
          (2 * Real.pi * Complex.I * ((((p : ℂ) - 1) / 2) * (((q : ℂ) - 1) / 2)) / (N : ℂ)) •
        (fourierDiagShift N p (((q : ℝ) - 1) / 2) * centeredFourierWindow N p q *
          fourierDiagShift N q (((p : ℝ) - 1) / 2)) := by
  rw [centeredFourierWindow_eq_shift_mul_fourierWindow_mul_shift, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul, ← Complex.exp_add,
    show 2 * Real.pi * Complex.I * ((((p : ℂ) - 1) / 2) * (((q : ℂ) - 1) / 2)) / (N : ℂ) +
        -2 * Real.pi * Complex.I * ((((p : ℂ) - 1) / 2) * (((q : ℂ) - 1) / 2)) / (N : ℂ) = 0 by
      ring,
    Complex.exp_zero, one_smul]
  simp only [← Matrix.mul_assoc, fourierDiagShift_mul_neg, Matrix.one_mul]
  rw [Matrix.mul_assoc, fourierDiagShift_neg_mul, Matrix.mul_one]

/-- Transposing `centeredFourierWindow N p q` swaps `p` and `q`. -/
theorem transpose_centeredFourierWindow (N p q : ℕ) :
    (centeredFourierWindow N p q)ᵀ = centeredFourierWindow N q p := by
  ext j k
  rw [Matrix.transpose_apply, centeredFourierWindow_apply, centeredFourierWindow_apply]
  congr 1
  ring

private lemma norm_exp_two_pi_I_mul_real_div (N : ℕ) (r : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / (N : ℂ))‖ = 1 := by
  rw [show 2 * Real.pi * Complex.I * (r : ℂ) / (N : ℂ) =
    ((2 * Real.pi * r / (N : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma star_mul_exp_two_pi_I_mul_real_div (N : ℕ) (r : ℝ) :
    star (Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / (N : ℂ))) *
      Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / (N : ℂ)) = 1 := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    norm_exp_two_pi_I_mul_real_div]
  simp

private lemma exp_two_pi_I_mul_real_div_mul_star (N : ℕ) (r : ℝ) :
    Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / (N : ℂ)) *
      star (Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / (N : ℂ))) = 1 := by
  rw [mul_comm]
  exact star_mul_exp_two_pi_I_mul_real_div N r

/-- Source Gram relation between `fourierWindow N p q` and `centeredFourierWindow N p q`:
`Aᴴ * A = D_q ^ (-((p - 1) / 2)) * (Cᴴ * C) * D_q ^ ((p - 1) / 2)`. -/
theorem conjTranspose_fourierWindow_mul_self_eq (N p q : ℕ) :
    (fourierWindow N p q)ᴴ * fourierWindow N p q =
      fourierDiagShift N q (-(((p : ℝ) - 1) / 2)) *
        ((centeredFourierWindow N p q)ᴴ * centeredFourierWindow N p q) *
        fourierDiagShift N q (((p : ℝ) - 1) / 2) := by
  conv_lhs => rw [fourierWindow_eq_shift_mul_centeredFourierWindow_mul_shift]
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hunit :
      star (Complex.exp (2 * Real.pi * Complex.I *
          ((((p : ℂ) - 1) / 2) * (((q : ℂ) - 1) / 2)) / (N : ℂ))) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((((p : ℂ) - 1) / 2) * (((q : ℂ) - 1) / 2)) / (N : ℂ)) = 1 := by
    have hr := star_mul_exp_two_pi_I_mul_real_div N ((((p : ℝ) - 1) / 2) * (((q : ℝ) - 1) / 2))
    push_cast at hr
    exact hr
  rw [hunit, one_smul, conjTranspose_mul, conjTranspose_mul, fourierDiagShift_conjTranspose,
    fourierDiagShift_conjTranspose]
  simp only [Matrix.mul_assoc]
  congr 2
  rw [← Matrix.mul_assoc, fourierDiagShift_neg_mul, Matrix.one_mul]

/-- Target Gram relation between `fourierWindow N p q` and `centeredFourierWindow N p q`:
`A * Aᴴ = D_p ^ ((q - 1) / 2) * (C * Cᴴ) * D_p ^ (-((q - 1) / 2))`. -/
theorem fourierWindow_mul_conjTranspose_eq (N p q : ℕ) :
    fourierWindow N p q * (fourierWindow N p q)ᴴ =
      fourierDiagShift N p (((q : ℝ) - 1) / 2) *
        (centeredFourierWindow N p q * (centeredFourierWindow N p q)ᴴ) *
        fourierDiagShift N p (-(((q : ℝ) - 1) / 2)) := by
  conv_lhs => rw [fourierWindow_eq_shift_mul_centeredFourierWindow_mul_shift]
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hunit :
      Complex.exp (2 * Real.pi * Complex.I *
          ((((p : ℂ) - 1) / 2) * (((q : ℂ) - 1) / 2)) / (N : ℂ)) *
        star (Complex.exp (2 * Real.pi * Complex.I *
          ((((p : ℂ) - 1) / 2) * (((q : ℂ) - 1) / 2)) / (N : ℂ))) = 1 := by
    have hr := exp_two_pi_I_mul_real_div_mul_star N ((((p : ℝ) - 1) / 2) * (((q : ℝ) - 1) / 2))
    push_cast at hr
    exact hr
  rw [hunit, one_smul, conjTranspose_mul, conjTranspose_mul, fourierDiagShift_conjTranspose,
    fourierDiagShift_conjTranspose]
  simp only [Matrix.mul_assoc]
  congr 2
  rw [← Matrix.mul_assoc (fourierDiagShift N q (((p : ℝ) - 1) / 2)), fourierDiagShift_mul_neg,
    Matrix.one_mul]

/-- Unitary conjugation expressing `Cᴴ * C` in terms of `Aᴴ * A`:
`Cᴴ * C = D_q ^ ((p - 1) / 2) * (Aᴴ * A) * D_q ^ (-((p - 1) / 2))`. -/
theorem conjTranspose_centeredFourierWindow_mul_self_eq_shift (N p q : ℕ) :
    (centeredFourierWindow N p q)ᴴ * centeredFourierWindow N p q =
      fourierDiagShift N q (((p : ℝ) - 1) / 2) *
        ((fourierWindow N p q)ᴴ * fourierWindow N p q) *
        fourierDiagShift N q (-(((p : ℝ) - 1) / 2)) := by
  rw [conjTranspose_fourierWindow_mul_self_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    fourierDiagShift_mul_neg, Matrix.one_mul, Matrix.mul_assoc, fourierDiagShift_mul_neg,
    Matrix.mul_one]

/-- Unitary conjugation expressing `C * Cᴴ` in terms of `A * Aᴴ`:
`C * Cᴴ = D_p ^ (-((q - 1) / 2)) * (A * Aᴴ) * D_p ^ ((q - 1) / 2)`. -/
theorem centeredFourierWindow_mul_conjTranspose_eq_shift (N p q : ℕ) :
    centeredFourierWindow N p q * (centeredFourierWindow N p q)ᴴ =
      fourierDiagShift N p (-(((q : ℝ) - 1) / 2)) *
        (fourierWindow N p q * (fourierWindow N p q)ᴴ) *
        fourierDiagShift N p (((q : ℝ) - 1) / 2) := by
  rw [fourierWindow_mul_conjTranspose_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    fourierDiagShift_neg_mul, Matrix.one_mul, Matrix.mul_assoc, fourierDiagShift_neg_mul,
    Matrix.mul_one]

/-- `centeredFourierWindow N p q` has the exact same singular values as `fourierWindow N p q`. -/
theorem singularValues_centeredFourierWindow_eq (N p q : ℕ) :
    (toEuclideanLin (centeredFourierWindow N p q)).singularValues =
      (toEuclideanLin (fourierWindow N p q)).singularValues := by
  rw [centeredFourierWindow_eq_shift_mul_fourierWindow_mul_shift]
  let U : unitaryGroup (Fin p) ℂ :=
    ⟨fourierDiagShift N p (-(((q : ℝ) - 1) / 2)),
      fourierDiagShift_mem_unitaryGroup N p (-(((q : ℝ) - 1) / 2))⟩
  let V : unitaryGroup (Fin q) ℂ :=
    ⟨fourierDiagShift N q (-(((p : ℝ) - 1) / 2)),
      fourierDiagShift_mem_unitaryGroup N q (-(((p : ℝ) - 1) / 2))⟩
  have hnorm :
      ‖Complex.exp (-2 * Real.pi * Complex.I * ((((p : ℂ) - 1) / 2) * (((q : ℂ) - 1) / 2)) /
          (N : ℂ))‖ = 1 := by
    have hr := norm_exp_two_pi_I_mul_real_div N (-((((p : ℝ) - 1) / 2) * (((q : ℝ) - 1) / 2)))
    push_cast at hr
    simpa [neg_mul] using hr
  rw [LinearEquiv.map_smul, LinearMap.singularValues_smul, hnorm, one_smul]
  change (toEuclideanLin ((U : Matrix (Fin p) (Fin p) ℂ) * fourierWindow N p q *
      (V : Matrix (Fin q) (Fin q) ℂ))).singularValues =
    (toEuclideanLin (fourierWindow N p q)).singularValues
  rw [singularValues_toEuclideanLin_mul_unitary, singularValues_toEuclideanLin_unitary_mul]

/-- For `N ≠ 0`, `p ≤ N`, and `q ≤ N`, the first `min p q` singular values of
`centeredFourierWindow N p q` are strictly positive. -/
theorem singularValues_centeredFourierWindow_pos {N p q : ℕ} [NeZero N] (hp : p ≤ N)
    (hq : q ≤ N) :
    ∀ k < min p q, 0 < (toEuclideanLin (centeredFourierWindow N p q)).singularValues k := by
  rw [singularValues_centeredFourierWindow_eq]
  exact singularValues_fourierWindow_pos hp hq

/-- For `N ≠ 0`, `p ≤ N`, and `q ≤ N`, every singular value of `centeredFourierWindow N p q` is at
most `√N`. -/
theorem singularValues_centeredFourierWindow_le_sqrt {N p q : ℕ} [NeZero N] (hp : p ≤ N)
    (hq : q ≤ N) :
    ∀ k : ℕ, (toEuclideanLin (centeredFourierWindow N p q)).singularValues k ≤ Real.sqrt N := by
  rw [singularValues_centeredFourierWindow_eq]
  exact singularValues_fourierWindow_le_sqrt hp hq

/-- For `N ≠ 0`, `p ≤ N`, and `q ≤ N`, `centeredFourierWindow N p q` has full rank `min p q`. -/
theorem rank_centeredFourierWindow {N p q : ℕ} [NeZero N] (hp : p ≤ N) (hq : q ≤ N) :
    (centeredFourierWindow N p q).rank = min p q := by
  rw [rank_eq_finrank_range_toEuclideanLin, ← LinearMap.card_support_singularValues,
    singularValues_centeredFourierWindow_eq, LinearMap.card_support_singularValues,
    ← rank_eq_finrank_range_toEuclideanLin, rank_fourierWindow hp hq]

end CenteredFourierWindow

/-! ### 2. Periodic Prolate Matrix `S(p, q)` -/

section PeriodicProlate

/-- The `q × q` real periodic prolate (Dirichlet kernel) matrix `S(p, q)` from Section 2.2
(Eq. (5)), with diagonal entries `p` and off-diagonal `(j, k)` entries
`sin (p (j - k) π / N) / sin ((j - k) π / N)`. -/
noncomputable def periodicProlateMatrix (N p q : ℕ) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.of fun j k ↦
    if j = k then (p : ℝ)
    else
      Real.sin ((p : ℝ) * (((j : ℝ) - (k : ℝ)) * Real.pi / (N : ℝ))) /
        Real.sin (((j : ℝ) - (k : ℝ)) * Real.pi / (N : ℝ))

/-- Definitional expansion of `Papers.arxiv_2208_12583.periodicProlateMatrix`. -/
theorem periodicProlateMatrix_def (N p q : ℕ) :
    periodicProlateMatrix N p q =
      Matrix.of fun (j k : Fin q) ↦
        if j = k then (p : ℝ)
        else
          Real.sin ((p : ℝ) * (((j : ℝ) - (k : ℝ)) * Real.pi / (N : ℝ))) /
            Real.sin (((j : ℝ) - (k : ℝ)) * Real.pi / (N : ℝ)) :=
  rfl

/-- Entrywise evaluation of `Papers.arxiv_2208_12583.periodicProlateMatrix`. -/
@[simp, grind =]
theorem periodicProlateMatrix_apply (N p q : ℕ) (j k : Fin q) :
    periodicProlateMatrix N p q j k =
      if j = k then (p : ℝ)
      else
        Real.sin ((p : ℝ) * (((j : ℝ) - (k : ℝ)) * Real.pi / (N : ℝ))) /
          Real.sin (((j : ℝ) - (k : ℝ)) * Real.pi / (N : ℝ)) :=
  rfl

/-- Diagonal entries of `Papers.arxiv_2208_12583.periodicProlateMatrix` equal `(p : ℝ)`. -/
theorem periodicProlateMatrix_apply_self (N p q : ℕ) (j : Fin q) :
    periodicProlateMatrix N p q j j = (p : ℝ) := by
  simp

/-- Off-diagonal entries of `Papers.arxiv_2208_12583.periodicProlateMatrix`. -/
theorem periodicProlateMatrix_apply_ne (N p q : ℕ) {j k : Fin q} (hjk : j ≠ k) :
    periodicProlateMatrix N p q j k =
      Real.sin ((p : ℝ) * (((j : ℝ) - (k : ℝ)) * Real.pi / (N : ℝ))) /
        Real.sin (((j : ℝ) - (k : ℝ)) * Real.pi / (N : ℝ)) := by
  simp [hjk]

/-- `periodicProlateMatrix N p q` is symmetric for all `N, p, q : ℕ`. -/
theorem isSymm_periodicProlateMatrix (N p q : ℕ) : (periodicProlateMatrix N p q).IsSymm := by
  ext j k
  rw [Matrix.transpose_apply]
  by_cases hjk : j = k
  · subst hjk
    simp
  · rw [periodicProlateMatrix_apply_ne N p q hjk,
      periodicProlateMatrix_apply_ne N p q (Ne.symm hjk)]
    have hneg : ((k : ℝ) - (j : ℝ)) * Real.pi / (N : ℝ) =
        -(((j : ℝ) - (k : ℝ)) * Real.pi / (N : ℝ)) := by ring
    rw [hneg, mul_neg, Real.sin_neg, Real.sin_neg, neg_div_neg_eq]

/-- `periodicProlateMatrix N p q` is Hermitian over `ℝ` for all `N, p, q : ℕ`. -/
theorem isHermitian_periodicProlateMatrix (N p q : ℕ) :
    (periodicProlateMatrix N p q).IsHermitian := by
  ext j k
  simpa [Matrix.conjTranspose_apply] using
    congrFun (congrFun (isSymm_periodicProlateMatrix N p q).eq j) k

/-- The trace of `periodicProlateMatrix N p q` equals `q * p`. -/
theorem trace_periodicProlateMatrix (N p q : ℕ) :
    (periodicProlateMatrix N p q).trace = (q : ℝ) * (p : ℝ) := by
  simp [Matrix.trace]

/-- Unconditional cosine/Dirichlet-kernel expansion of `(Cᴴ * C) j k`, valid for all
`N, p, q : ℕ` without `[NeZero N]`. -/
theorem conjTranspose_centeredFourierWindow_mul_self_apply (N p q : ℕ) (j k : Fin q) :
    ((centeredFourierWindow N p q)ᴴ * centeredFourierWindow N p q) j k =
      ((∑ m : Fin p,
        Real.cos ((2 * (m : ℝ) + 1 - (p : ℝ)) * (((j : ℝ) - (k : ℝ)) * Real.pi / (N : ℝ))) :
        ℝ) : ℂ) := by
  let θ : ℝ := ((j : ℝ) - (k : ℝ)) * Real.pi / (N : ℝ)
  let α : Fin p → ℝ := fun m ↦ (2 * (m : ℝ) + 1 - (p : ℝ)) * θ
  have hterm (m : Fin p) :
      star (centeredFourierWindow N p q m j) * centeredFourierWindow N p q m k =
        Complex.exp ((α m : ℂ) * Complex.I) := by
    rw [centeredFourierWindow_apply, centeredFourierWindow_apply, Complex.star_def,
      ← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_div₀, map_mul, map_sub, map_neg, map_ofNat, map_one, Complex.conj_ofReal,
      Complex.conj_I, Complex.conj_natCast]
    have hα :
        (α m : ℂ) = (2 * (m : ℂ) + 1 - (p : ℂ)) * (((j : ℂ) - (k : ℂ)) * Real.pi / (N : ℂ)) := by
      simp [α, θ]
    rw [hα]
    ring
  have hrev (m : Fin p) : α (Fin.rev m) = -α m := by
    dsimp [α]
    rw [Nat.cast_sub m.2, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
    ring
  have hsum_rev :
      ∑ m : Fin p, Complex.exp ((α (Fin.rev m) : ℂ) * Complex.I) =
        ∑ m : Fin p, Complex.exp ((α m : ℂ) * Complex.I) :=
    Fintype.sum_equiv (Fin.revPerm) _ _ fun m ↦ rfl
  have hpair :
      (2 : ℂ) * ∑ m : Fin p, Complex.exp ((α m : ℂ) * Complex.I) =
        ∑ m : Fin p, (2 : ℂ) * ((Real.cos (α m) : ℝ) : ℂ) := by
    calc (2 : ℂ) * ∑ m : Fin p, Complex.exp ((α m : ℂ) * Complex.I)
        = (∑ m : Fin p, Complex.exp ((α m : ℂ) * Complex.I)) +
            ∑ m : Fin p, Complex.exp ((α (Fin.rev m) : ℂ) * Complex.I) := by
          rw [hsum_rev, two_mul]
      _ = ∑ m : Fin p,
            (Complex.exp ((α m : ℂ) * Complex.I) + Complex.exp (-(α m : ℂ) * Complex.I)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [hrev m, Complex.ofReal_neg, neg_mul]
      _ = ∑ m : Fin p, (2 : ℂ) * ((Real.cos (α m) : ℝ) : ℂ) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Complex.exp_mul_I,
            show -(α m : ℂ) * Complex.I = ((-α m : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
            Complex.ofReal_cos]
          ring
  rw [Matrix.mul_apply]
  simp_rw [Matrix.conjTranspose_apply, hterm]
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
  rw [hpair, ← Finset.mul_sum, Complex.ofReal_sum]

/-- Trigonometric telescoping identity for the symmetric Dirichlet-kernel cosine sum:
`∑ m : Fin p, cos ((2 * m + 1 - p) * θ) * sin θ = sin (p * θ)`. -/
theorem sum_cos_mul_sin_eq_sin (p : ℕ) (θ : ℝ) :
    ∑ m : Fin p, Real.cos ((2 * (m : ℝ) + 1 - (p : ℝ)) * θ) * Real.sin θ =
      Real.sin ((p : ℝ) * θ) := by
  let f : ℕ → ℝ := fun m ↦ Real.sin ((2 * (m : ℝ) - (p : ℝ)) * θ)
  have hstep (m : ℕ) :
      2 * (Real.cos ((2 * (m : ℝ) + 1 - (p : ℝ)) * θ) * Real.sin θ) = f (m + 1) - f m := by
    dsimp [f]
    have ha : (2 * ((m + 1 : ℕ) : ℝ) - (p : ℝ)) * θ =
        (2 * (m : ℝ) + 1 - (p : ℝ)) * θ + θ := by
      push_cast
      ring
    have hb : (2 * (m : ℝ) - (p : ℝ)) * θ = (2 * (m : ℝ) + 1 - (p : ℝ)) * θ - θ := by ring
    rw [ha, hb, Real.sin_add, Real.sin_sub]
    ring
  have h2 :
      2 * (∑ m : Fin p, Real.cos ((2 * (m : ℝ) + 1 - (p : ℝ)) * θ) * Real.sin θ) =
        2 * Real.sin ((p : ℝ) * θ) := by
    rw [Finset.mul_sum, Fin.sum_univ_eq_sum_range
      (fun m : ℕ ↦ 2 * (Real.cos ((2 * (m : ℝ) + 1 - (p : ℝ)) * θ) * Real.sin θ)) p]
    simp_rw [hstep]
    rw [Finset.sum_range_sub f p]
    dsimp [f]
    rw [Nat.cast_zero, mul_zero, zero_sub, neg_mul, Real.sin_neg]
    have hp : (2 * (p : ℝ) - (p : ℝ)) * θ = (p : ℝ) * θ := by ring
    rw [hp]
    ring
  linarith

private lemma sin_sub_mul_pi_div_ne_zero {N q : ℕ} [NeZero N] (hq : q ≤ N)
    {j k : Fin q} (hjk : j ≠ k) :
    Real.sin (((j : ℝ) - (k : ℝ)) * Real.pi / (N : ℝ)) ≠ 0 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hj_lt : (j : ℝ) < N := by exact_mod_cast j.2.trans_le hq
  have hk_lt : (k : ℝ) < N := by exact_mod_cast k.2.trans_le hq
  have hj_nn : (0 : ℝ) ≤ j := Nat.cast_nonneg j.1
  have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k.1
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hgt
  · have hltR : (j : ℝ) < k := by exact_mod_cast hlt
    have hneg : -Real.pi < ((j : ℝ) - (k : ℝ)) * Real.pi / (N : ℝ) := by
      rw [lt_div_iff₀ hN]
      nlinarith [Real.pi_pos]
    have hpos : 0 < -(((j : ℝ) - (k : ℝ)) * Real.pi / (N : ℝ)) := by
      have : ((j : ℝ) - (k : ℝ)) * Real.pi / (N : ℝ) < 0 :=
        div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) Real.pi_pos) hN
      linarith
    have hsin : 0 < Real.sin (-(((j : ℝ) - (k : ℝ)) * Real.pi / (N : ℝ))) :=
      Real.sin_pos_of_pos_of_lt_pi hpos (by linarith)
    rw [Real.sin_neg] at hsin
    linarith
  · have hgtR : (k : ℝ) < j := by exact_mod_cast hgt
    have hpos : 0 < ((j : ℝ) - (k : ℝ)) * Real.pi / (N : ℝ) :=
      div_pos (mul_pos (by linarith) Real.pi_pos) hN
    have hlt_pi : ((j : ℝ) - (k : ℝ)) * Real.pi / (N : ℝ) < Real.pi := by
      rw [div_lt_iff₀ hN]
      nlinarith [Real.pi_pos]
    exact (Real.sin_pos_of_pos_of_lt_pi hpos hlt_pi).ne'

/-- **Centered Gram factorization (`\label{eq:C_sinc}`, first identity)**: for `N ≠ 0` and
`q ≤ N`, `(centeredFourierWindow N p q)ᴴ * centeredFourierWindow N p q` equals the real periodic
prolate matrix `periodicProlateMatrix N p q` embedded into `ℂ`. -/
theorem conjTranspose_centeredFourierWindow_mul_self {N q : ℕ} (p : ℕ) [NeZero N] (hq : q ≤ N) :
    (centeredFourierWindow N p q)ᴴ * centeredFourierWindow N p q =
      (periodicProlateMatrix N p q).map Complex.ofReal := by
  ext j k
  rw [conjTranspose_centeredFourierWindow_mul_self_apply, Matrix.map_apply]
  congr 1
  by_cases hjk : j = k
  · subst hjk
    simp
  · rw [periodicProlateMatrix_apply_ne N p q hjk]
    have hsin := sin_sub_mul_pi_div_ne_zero hq hjk
    apply eq_div_of_mul_eq hsin
    rw [Finset.sum_mul]
    exact sum_cos_mul_sin_eq_sin p (((j : ℝ) - (k : ℝ)) * Real.pi / (N : ℝ))

/-- **Centered Gram factorization (`\label{eq:C_sinc}`, second identity)**: for `N ≠ 0` and
`p ≤ N`, `centeredFourierWindow N p q * (centeredFourierWindow N p q)ᴴ` equals
`periodicProlateMatrix N q p` embedded into `ℂ`. -/
theorem centeredFourierWindow_mul_conjTranspose {N p : ℕ} (q : ℕ) [NeZero N] (hp : p ≤ N) :
    centeredFourierWindow N p q * (centeredFourierWindow N p q)ᴴ =
      (periodicProlateMatrix N q p).map Complex.ofReal := by
  have hT := conjTranspose_centeredFourierWindow_mul_self (N := N) (p := q) (q := p) hp
  rw [← transpose_centeredFourierWindow] at hT
  have hcongr := congrArg Matrix.transpose hT
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.conjTranspose_transpose,
    ← Matrix.transpose_map, (isSymm_periodicProlateMatrix N q p).eq] at hcongr
  exact hcongr

open scoped ComplexOrder in
/-- For `N ≠ 0` and `q ≤ N`, `periodicProlateMatrix N p q` is positive semidefinite. -/
theorem posSemidef_periodicProlateMatrix {N q : ℕ} (p : ℕ) [NeZero N] (hq : q ≤ N) :
    (periodicProlateMatrix N p q).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_periodicProlateMatrix N p q) fun x ↦ ?_
  let C := centeredFourierWindow N p q
  have hpsd : (Cᴴ * C).PosSemidef := posSemidef_conjTranspose_mul_self C
  have hre := hpsd.re_dotProduct_nonneg (Complex.ofReal ∘ x)
  have heq :
      RCLike.re (star (Complex.ofReal ∘ x) ⬝ᵥ ((Cᴴ * C) *ᵥ (Complex.ofReal ∘ x))) =
        star x ⬝ᵥ (periodicProlateMatrix N p q *ᵥ x) := by
    rw [conjTranspose_centeredFourierWindow_mul_self p hq]
    have hmul :
        star (Complex.ofReal ∘ x) ⬝ᵥ
            (((periodicProlateMatrix N p q).map Complex.ofReal) *ᵥ (Complex.ofReal ∘ x)) =
          ((star x ⬝ᵥ (periodicProlateMatrix N p q *ᵥ x) : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply, Function.comp_apply,
        Complex.star_def, Complex.conj_ofReal, star_trivial, Complex.ofReal_sum,
        Complex.ofReal_mul]
    rw [hmul]
    exact RCLike.ofReal_re _
  simpa only [heq] using hre

/-- **Exact spectral-SVD correspondence (`fouriersub.tex:141`)**: for `N ≠ 0` and `q ≤ N`, the
sorted decreasing eigenvalues of `periodicProlateMatrix N p q` are the squares of the singular
values of `fourierWindow N p q`. -/
theorem eigenvalues₀_periodicProlateMatrix_eq_sq_singularValues {N q : ℕ} (p : ℕ) [NeZero N]
    (hq : q ≤ N) (k : Fin (Fintype.card (Fin q))) :
    (isHermitian_periodicProlateMatrix N p q).eigenvalues₀ k =
      (toEuclideanLin (fourierWindow N p q)).singularValues k ^ 2 := by
  rw [← singularValues_centeredFourierWindow_eq N p q]
  let C := centeredFourierWindow N p q
  have hsq :
      (toEuclideanLin C).singularValues k ^ 2 =
        (toEuclideanLin C).isSymmetric_adjoint_comp_self.eigenvalues finrank_euclideanSpace k :=
    (toEuclideanLin C).sq_singularValues_fin finrank_euclideanSpace k
  have hop :
      LinearMap.adjoint (toEuclideanLin C) ∘ₗ toEuclideanLin C =
        toEuclideanLin ((periodicProlateMatrix N p q).map (algebraMap ℝ ℂ)) := by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint, ← toLpLin_mul_same,
      conjTranspose_centeredFourierWindow_mul_self p hq]
    rfl
  have hS_ℂ : ((periodicProlateMatrix N p q).map (algebraMap ℝ ℂ)).IsHermitian :=
    (isHermitian_periodicProlateMatrix N p q).map_algebraMap_real
  have hcongr :
      (toEuclideanLin C).isSymmetric_adjoint_comp_self.eigenvalues finrank_euclideanSpace k =
        (isSymmetric_toEuclideanLin_iff.mpr hS_ℂ).eigenvalues finrank_euclideanSpace k :=
    congrFun (LinearMap.IsSymmetric.eigenvalues_congr hop _ _ finrank_euclideanSpace) k
  have heig :
      (isSymmetric_toEuclideanLin_iff.mpr hS_ℂ).eigenvalues finrank_euclideanSpace k =
        hS_ℂ.eigenvalues₀ k :=
    rfl
  rw [hsq, hcongr, heig, (isHermitian_periodicProlateMatrix N p q).eigenvalues₀_map_algebraMap_real]

/-- Every sorted eigenvalue of `periodicProlateMatrix N p q` is nonnegative when `N ≠ 0` and
`q ≤ N`. -/
theorem eigenvalues₀_periodicProlateMatrix_nonneg {N q : ℕ} (p : ℕ) [NeZero N] (hq : q ≤ N)
    (k : Fin (Fintype.card (Fin q))) :
    0 ≤ (isHermitian_periodicProlateMatrix N p q).eigenvalues₀ k :=
  (posSemidef_periodicProlateMatrix p hq).eigenvalues₀_nonneg k

/-- Every matrix-indexed eigenvalue of `periodicProlateMatrix N p q` is nonnegative when `N ≠ 0`
and `q ≤ N`. -/
theorem eigenvalues_periodicProlateMatrix_nonneg {N q : ℕ} (p : ℕ) [NeZero N] (hq : q ≤ N)
    (i : Fin q) :
    0 ≤ (isHermitian_periodicProlateMatrix N p q).eigenvalues i :=
  (posSemidef_periodicProlateMatrix p hq).eigenvalues_nonneg i

/-- For `N ≠ 0`, `p ≤ N`, and `q ≤ N`, every sorted eigenvalue of `periodicProlateMatrix N p q` is
at most `N`. -/
theorem eigenvalues₀_periodicProlateMatrix_le {N p q : ℕ} [NeZero N] (hp : p ≤ N) (hq : q ≤ N)
    (k : Fin (Fintype.card (Fin q))) :
    (isHermitian_periodicProlateMatrix N p q).eigenvalues₀ k ≤ (N : ℝ) := by
  rw [eigenvalues₀_periodicProlateMatrix_eq_sq_singularValues p hq k]
  have hle := singularValues_fourierWindow_le_sqrt hp hq k
  have hnn := (toEuclideanLin (fourierWindow N p q)).singularValues_nonneg k
  calc (toEuclideanLin (fourierWindow N p q)).singularValues k ^ 2
      ≤ Real.sqrt N ^ 2 := pow_le_pow_left₀ hnn hle 2
    _ = (N : ℝ) := Real.sq_sqrt (Nat.cast_nonneg N)

/-- For `N ≠ 0`, `p ≤ N`, and `q ≤ N`, every matrix-indexed eigenvalue of
`periodicProlateMatrix N p q` is at most `N`. -/
theorem eigenvalues_periodicProlateMatrix_le {N p q : ℕ} [NeZero N] (hp : p ≤ N) (hq : q ≤ N)
    (i : Fin q) :
    (isHermitian_periodicProlateMatrix N p q).eigenvalues i ≤ (N : ℝ) := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin q)))
  have hi :
      (isHermitian_periodicProlateMatrix N p q).eigenvalues i =
        (isHermitian_periodicProlateMatrix N p q).eigenvalues₀ (e.symm i) := by
    conv_lhs => rw [← e.apply_symm_apply i]
    exact (isHermitian_periodicProlateMatrix N p q).eigenvalues_apply_equivOfCardEq (e.symm i)
  rw [hi]
  exact eigenvalues₀_periodicProlateMatrix_le hp hq (e.symm i)

open scoped Matrix.Norms.L2Operator in
/-- For `N ≠ 0`, `p ≤ N`, and `q ≤ N`, the Euclidean operator norm of
`periodicProlateMatrix N p q` is at most `N`. -/
theorem l2_opNorm_periodicProlateMatrix_le {N p q : ℕ} [NeZero N] (hp : p ≤ N) (hq : q ≤ N) :
    ‖periodicProlateMatrix N p q‖ ≤ (N : ℝ) := by
  rw [(isHermitian_periodicProlateMatrix N p q).l2_opNorm_eq_norm_eigenvalues,
    pi_norm_le_iff_of_nonneg (Nat.cast_nonneg N)]
  intro i
  rw [Real.norm_of_nonneg (eigenvalues_periodicProlateMatrix_nonneg p hq i)]
  exact eigenvalues_periodicProlateMatrix_le hp hq i

open scoped ComplexOrder in
/-- For `N ≠ 0`, `p ≤ N`, and `q ≤ N`, `periodicProlateMatrix N p q` has rank `min p q`. -/
theorem rank_periodicProlateMatrix {N p q : ℕ} [NeZero N] (hp : p ≤ N) (hq : q ≤ N) :
    (periodicProlateMatrix N p q).rank = min p q := by
  have hmap :
      ((periodicProlateMatrix N p q).map Complex.ofReal).rank =
        (periodicProlateMatrix N p q).rank := by
    change ((periodicProlateMatrix N p q).map ⇑Complex.ofRealHom).rank =
      (periodicProlateMatrix N p q).rank
    exact Matrix.rank_map (periodicProlateMatrix N p q) Complex.ofRealHom
  rw [← hmap, ← conjTranspose_centeredFourierWindow_mul_self p hq, rank_conjTranspose_mul_self,
    rank_centeredFourierWindow hp hq]

/-- For `N ≠ 0`, `p ≤ N`, and `q ≤ N`, the `i`-th sorted eigenvalue of
`periodicProlateMatrix N p q` is strictly positive if and only if `i < min p q`. -/
theorem eigenvalues₀_periodicProlateMatrix_pos_iff {N p q : ℕ} [NeZero N] (hp : p ≤ N)
    (hq : q ≤ N) (i : Fin (Fintype.card (Fin q))) :
    0 < (isHermitian_periodicProlateMatrix N p q).eigenvalues₀ i ↔ i.1 < min p q := by
  rw [eigenvalues₀_periodicProlateMatrix_eq_sq_singularValues p hq i]
  have hnn := (toEuclideanLin (fourierWindow N p q)).singularValues_nonneg i
  have hsq_pos :
      0 < (toEuclideanLin (fourierWindow N p q)).singularValues i ^ 2 ↔
        0 < (toEuclideanLin (fourierWindow N p q)).singularValues i :=
    ⟨fun h ↦ lt_of_le_of_ne hnn fun h0 ↦ by simp [← h0] at h, fun h ↦ pow_pos h 2⟩
  rw [hsq_pos, LinearMap.singularValues_pos_iff_lt_finrank_range,
    ← rank_eq_finrank_range_toEuclideanLin, rank_fourierWindow hp hq]

/-- Eigenvector correspondence between `S(p, q)` and `Aᴴ * A`: if `S(p, q)` has complex
eigenvector `v` with eigenvalue `μ`, then `D_q ^ (-((p - 1) / 2)) *ᵥ v` is an eigenvector of
`Aᴴ * A` with eigenvalue `μ`. -/
theorem conjTranspose_fourierWindow_mul_self_mulVec_of_periodicProlateMatrix {N q : ℕ} (p : ℕ)
    [NeZero N] (hq : q ≤ N) {μ : ℂ} {v : Fin q → ℂ}
    (hv : ((periodicProlateMatrix N p q).map Complex.ofReal) *ᵥ v = μ • v) :
    ((fourierWindow N p q)ᴴ * fourierWindow N p q) *ᵥ
        (fourierDiagShift N q (-(((p : ℝ) - 1) / 2)) *ᵥ v) =
      μ • (fourierDiagShift N q (-(((p : ℝ) - 1) / 2)) *ᵥ v) := by
  rw [conjTranspose_fourierWindow_mul_self_eq, conjTranspose_centeredFourierWindow_mul_self p hq,
    mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, fourierDiagShift_mul_neg,
    Matrix.mul_one, ← mulVec_mulVec, hv, mulVec_smul]

/-- Left-eigenvector correspondence between `S(q, p)` and `A * Aᴴ`: if `S(q, p)` has complex
eigenvector `u` with eigenvalue `μ`, then `D_p ^ ((q - 1) / 2) *ᵥ u` is an eigenvector of
`A * Aᴴ` with eigenvalue `μ`. -/
theorem fourierWindow_mul_conjTranspose_mulVec_of_periodicProlateMatrix {N p : ℕ} (q : ℕ)
    [NeZero N] (hp : p ≤ N) {μ : ℂ} {u : Fin p → ℂ}
    (hu : ((periodicProlateMatrix N q p).map Complex.ofReal) *ᵥ u = μ • u) :
    (fourierWindow N p q * (fourierWindow N p q)ᴴ) *ᵥ
        (fourierDiagShift N p (((q : ℝ) - 1) / 2) *ᵥ u) =
      μ • (fourierDiagShift N p (((q : ℝ) - 1) / 2) *ᵥ u) := by
  rw [fourierWindow_mul_conjTranspose_eq, centeredFourierWindow_mul_conjTranspose q hp,
    mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, fourierDiagShift_neg_mul,
    Matrix.mul_one, ← mulVec_mulVec, hu, mulVec_smul]

/-- Left/right singular-vector transfer between `S(p, q)` and `S(q, p)` (`fouriersub.tex:141`):
if `S(p, q) *ᵥ v = μ • v`, then `S(q, p) *ᵥ (C *ᵥ v) = μ • (C *ᵥ v)`. -/
theorem periodicProlateMatrix_mulVec_centeredFourierWindow_mulVec {N p q : ℕ} [NeZero N]
    (hp : p ≤ N) (hq : q ≤ N) {μ : ℂ} {v : Fin q → ℂ}
    (hv : ((periodicProlateMatrix N p q).map Complex.ofReal) *ᵥ v = μ • v) :
    ((periodicProlateMatrix N q p).map Complex.ofReal) *ᵥ (centeredFourierWindow N p q *ᵥ v) =
      μ • (centeredFourierWindow N p q *ᵥ v) := by
  rw [← centeredFourierWindow_mul_conjTranspose q hp, mulVec_mulVec, Matrix.mul_assoc,
    ← mulVec_mulVec, conjTranspose_centeredFourierWindow_mul_self p hq, hv, mulVec_smul]

end PeriodicProlate

/-! ### 3. Special Case `q = N`, Repaired Orthogonal Projection, and Erratum 1 -/

section RightFullAndErratum

/-- When the first parameter equals `N`, `periodicProlateMatrix N N q` equals `N • 1` for all
`N, q : ℕ`. -/
theorem periodicProlateMatrix_full_first (N q : ℕ) :
    periodicProlateMatrix N N q = (N : ℝ) • (1 : Matrix (Fin q) (Fin q) ℝ) := by
  ext j k
  by_cases hjk : j = k
  · subst hjk
    simp
  · rw [periodicProlateMatrix_apply_ne N N q hjk, Matrix.smul_apply, Matrix.one_apply_ne hjk,
      smul_eq_mul, mul_zero]
    by_cases hN : N = 0
    · subst hN
      simp
    · have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
      have harg : (N : ℝ) * (((j : ℝ) - (k : ℝ)) * Real.pi / (N : ℝ)) =
          (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * Real.pi := by
        push_cast
        field_simp [hN0]
      rw [harg, Real.sin_int_mul_pi, zero_div]

/-- When `q = N`, `N ≠ 0`, and `p ≤ N`, `S(p, N) * S(p, N) = N • S(p, N)`. -/
theorem sq_periodicProlateMatrix_right_full {N p : ℕ} [NeZero N] (hp : p ≤ N) :
    periodicProlateMatrix N p N * periodicProlateMatrix N p N =
      (N : ℝ) • periodicProlateMatrix N p N := by
  let C := centeredFourierWindow N p N
  have hCC : C * Cᴴ = (N : ℂ) • (1 : Matrix (Fin p) (Fin p) ℂ) := by
    rw [centeredFourierWindow_mul_conjTranspose N hp, periodicProlateMatrix_full_first]
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hCC_sq : (Cᴴ * C) * (Cᴴ * C) = (N : ℂ) • (Cᴴ * C) := by
    calc (Cᴴ * C) * (Cᴴ * C)
        = Cᴴ * (C * Cᴴ) * C := by simp only [Matrix.mul_assoc]
      _ = Cᴴ * ((N : ℂ) • (1 : Matrix (Fin p) (Fin p) ℂ)) * C := by rw [hCC]
      _ = (N : ℂ) • (Cᴴ * C) := by rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  rw [conjTranspose_centeredFourierWindow_mul_self p le_rfl] at hCC_sq
  ext j k
  have hentry := congrFun (congrFun hCC_sq j) k
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
    ← Complex.ofReal_mul, ← Complex.ofReal_sum, ← Complex.ofReal_natCast] at hentry
  exact Complex.ofReal_injective hentry

/-- **Repaired orthogonal projection theorem (`fouriersub.tex:143`)**: for `N ≠ 0` and `p ≤ N`,
`(N : ℝ)⁻¹ • periodicProlateMatrix N p N` is an orthogonal projection (`IsStarProjection`). -/
theorem isStarProjection_inv_smul_periodicProlateMatrix {N p : ℕ} [NeZero N] (hp : p ≤ N) :
    IsStarProjection ((N : ℝ)⁻¹ • periodicProlateMatrix N p N) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  refine ⟨?_, ?_⟩
  · change ((N : ℝ)⁻¹ • periodicProlateMatrix N p N) *
        ((N : ℝ)⁻¹ • periodicProlateMatrix N p N) =
      (N : ℝ)⁻¹ • periodicProlateMatrix N p N
    rw [Matrix.smul_mul, Matrix.mul_smul, sq_periodicProlateMatrix_right_full hp, smul_smul,
      smul_smul, mul_assoc, inv_mul_cancel₀ hN, mul_one]
  · change ((N : ℝ)⁻¹ • periodicProlateMatrix N p N)ᴴ =
      (N : ℝ)⁻¹ • periodicProlateMatrix N p N
    rw [conjTranspose_smul, star_trivial, (isHermitian_periodicProlateMatrix N p N).eq]

/-- Complex version of the repaired orthogonal projection theorem (`fouriersub.tex:143`):
for `N ≠ 0` and `p ≤ N`, `(N : ℂ)⁻¹ • (periodicProlateMatrix N p N).map Complex.ofReal` is an
orthogonal projection (`IsStarProjection`). -/
theorem isStarProjection_inv_smul_map_periodicProlateMatrix {N p : ℕ} [NeZero N] (hp : p ≤ N) :
    IsStarProjection ((N : ℂ)⁻¹ • (periodicProlateMatrix N p N).map Complex.ofReal) := by
  let P := ((N : ℝ)⁻¹ • periodicProlateMatrix N p N)
  have hP := isStarProjection_inv_smul_periodicProlateMatrix hp
  have hmap :
      (N : ℂ)⁻¹ • (periodicProlateMatrix N p N).map Complex.ofReal =
        P.map Complex.ofReal := by
    ext j k
    simp only [P, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Complex.ofReal_mul,
      Complex.ofReal_inv, Complex.ofReal_natCast]
  rw [hmap]
  refine ⟨?_, ?_⟩
  · change P.map Complex.ofReal * P.map Complex.ofReal = P.map Complex.ofReal
    have hmul : P.map Complex.ofReal * P.map Complex.ofReal = (P * P).map Complex.ofReal := by
      ext j k
      simp [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
    rw [hmul, hP.isIdempotentElem.eq]
  · change (P.map Complex.ofReal)ᴴ = P.map Complex.ofReal
    exact ((isHermitian_periodicProlateMatrix N p N).smul
      (IsSelfAdjoint.all (N : ℝ)⁻¹)).map_algebraMap_real.eq

/-- Trace of the normalized projection `(N : ℝ)⁻¹ • periodicProlateMatrix N p N` equals `p`. -/
theorem trace_inv_smul_periodicProlateMatrix {N p : ℕ} [NeZero N] :
    ((N : ℝ)⁻¹ • periodicProlateMatrix N p N).trace = (p : ℝ) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [Matrix.trace_smul, trace_periodicProlateMatrix, smul_eq_mul, inv_mul_cancel_left₀ hN]

/-- Rank of the normalized projection `(N : ℝ)⁻¹ • periodicProlateMatrix N p N` equals `p` when
`N ≠ 0` and `p ≤ N`. -/
theorem rank_inv_smul_periodicProlateMatrix {N p : ℕ} [NeZero N] (hp : p ≤ N) :
    ((N : ℝ)⁻¹ • periodicProlateMatrix N p N).rank = p := by
  have htr := isStarProjection_trace_eq_rank (isStarProjection_inv_smul_periodicProlateMatrix hp)
  rw [trace_inv_smul_periodicProlateMatrix] at htr
  exact Nat.cast_injective htr.symm

/-- **Repaired exact range characterization for all `p ≤ N` (`fouriersub.tex:143`)**: when `N ≠ 0`
and `p ≤ N`, the column range of `(periodicProlateMatrix N p N).map Complex.ofReal` equals the
`ℂ`-span of `j ↦ exp (2πi j (m - (p - 1) / 2) / N)` for `m : Fin p`. -/
theorem range_mulVecLin_map_periodicProlateMatrix_right_full {N p : ℕ} [NeZero N] (hp : p ≤ N) :
    LinearMap.range ((periodicProlateMatrix N p N).map Complex.ofReal).mulVecLin =
      Submodule.span ℂ
        (Set.range fun m : Fin p ↦ fun j : Fin N ↦
          Complex.exp
            (2 * Real.pi * Complex.I * (j : ℂ) * ((m : ℂ) - ((p : ℂ) - 1) / 2) / (N : ℂ))) := by
  let C := centeredFourierWindow N p N
  let v : Fin p → (Fin N → ℂ) := fun m j ↦
    Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * ((m : ℂ) - ((p : ℂ) - 1) / 2) / (N : ℂ))
  let c : Fin p → ℂ := fun m ↦
    Complex.exp
      (-2 * Real.pi * Complex.I * ((m : ℂ) - ((p : ℂ) - 1) / 2) * (((N : ℂ) - 1) / 2) / (N : ℂ))
  have hCC : C * Cᴴ = (N : ℂ) • (1 : Matrix (Fin p) (Fin p) ℂ) := by
    rw [centeredFourierWindow_mul_conjTranspose N hp, periodicProlateMatrix_full_first]
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hrange_gram :
      LinearMap.range ((periodicProlateMatrix N p N).map Complex.ofReal).mulVecLin =
        LinearMap.range Cᴴ.mulVecLin := by
    rw [← conjTranspose_centeredFourierWindow_mul_self p le_rfl]
    refine le_antisymm ?_ ?_
    · rw [Matrix.mulVecLin_mul]
      exact LinearMap.range_comp_le_range _ _
    · rintro y ⟨w, rfl⟩
      refine ⟨(N : ℂ)⁻¹ • (Cᴴ *ᵥ w), ?_⟩
      have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_assoc,
        hCC, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mulVec, smul_smul,
        inv_mul_cancel₀ hN, one_smul]
      rfl
  have hcol (m : Fin p) : Cᴴ.col m = c m • v m := by
    ext j
    rw [Matrix.col_apply, Matrix.conjTranspose_apply,
      show C m j = centeredFourierWindow N p N m j from rfl, centeredFourierWindow_apply,
      Pi.smul_apply, smul_eq_mul, Complex.star_def, ← Complex.exp_conj]
    simp only [map_div₀, map_mul, map_sub, map_neg, map_ofNat, map_one, Complex.conj_ofReal,
      Complex.conj_I, Complex.conj_natCast]
    dsimp [c, v]
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [hrange_gram]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    have hsum_col : Cᴴ *ᵥ x = ∑ m : Fin p, x m • Cᴴ.col m := by
      ext j
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [Matrix.mulVecLin_apply, hsum_col]
    refine Submodule.sum_mem _ fun m _ ↦ ?_
    rw [hcol m, smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨m, rfl⟩
    refine ⟨(c m)⁻¹ • Pi.single m 1, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_smul, Matrix.mulVec_single_one, hcol m, smul_smul,
      inv_mul_cancel₀ (Complex.exp_ne_zero _), one_smul]

/-- **Repaired even-`p` range formula (`fouriersub.tex:143`)**: when `N ≠ 0`, `p ≤ N`, and
`Even p`, the range of `(periodicProlateMatrix N p N).map Complex.ofReal` equals the `ℂ`-span of
`j ↦ exp (-2πi j ((k - 1) / 2) / N)` over `k ∈ {2, 4, ..., p} ∪ {2N - p + 2, ..., 2N}`. -/
theorem range_mulVecLin_map_periodicProlateMatrix_right_full_even {N p : ℕ} [NeZero N]
    (hp : p ≤ N) (heven : Even p) :
    LinearMap.range ((periodicProlateMatrix N p N).map Complex.ofReal).mulVecLin =
      Submodule.span ℂ
        {fun j : Fin N ↦
          Complex.exp
            (-2 * Real.pi * Complex.I * (j : ℂ) * (((k : ℂ) - 1) / 2) / (N : ℂ)) |
          k ∈ (Finset.image (fun t : ℕ ↦ 2 * t) (Finset.Icc 1 (p / 2)) ∪
            Finset.image (fun t : ℕ ↦ 2 * N - p + 2 * t) (Finset.Icc 1 (p / 2)) : Finset ℕ)} := by
  rw [range_mulVecLin_map_periodicProlateMatrix_right_full hp]
  obtain ⟨r, rfl⟩ := heven
  have hr2 : (r + r) / 2 = r := by omega
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  let v : Fin (r + r) → (Fin N → ℂ) := fun m j ↦
    Complex.exp
      (2 * Real.pi * Complex.I * (j : ℂ) * ((m : ℂ) - (((r + r : ℕ) : ℂ) - 1) / 2) / (N : ℂ))
  let w : ℕ → (Fin N → ℂ) := fun k j ↦
    Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (((k : ℂ) - 1) / 2) / (N : ℂ))
  have hw_low (t : ℕ) (ht1 : 1 ≤ t) (htr : t ≤ r) :
      w (2 * t) = v ⟨r - t, by omega⟩ := by
    ext j
    dsimp [w, v]
    congr 1
    have hsub : ((r - t : ℕ) : ℂ) = (r : ℂ) - (t : ℂ) := by
      rw [Nat.cast_sub htr]
    rw [hsub]
    push_cast
    ring
  have hw_high (t : ℕ) (ht1 : 1 ≤ t) (htr : t ≤ r) :
      w (2 * N - (r + r) + 2 * t) = v ⟨r + r - t, by omega⟩ := by
    ext j
    dsimp [w, v]
    have hleN : r + r ≤ 2 * N := by omega
    have hsub1 : ((2 * N - (r + r) : ℕ) : ℂ) = 2 * (N : ℂ) - ((r : ℂ) + (r : ℂ)) := by
      rw [Nat.cast_sub hleN]
      push_cast
      ring
    have hsub2 : ((r + r - t : ℕ) : ℂ) = (r : ℂ) + (r : ℂ) - (t : ℂ) := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    have hexp :
        -2 * Real.pi * Complex.I * (j : ℂ) *
            ((((2 * N - (r + r) + 2 * t : ℕ) : ℂ) - 1) / 2) / (N : ℂ) =
          2 * Real.pi * Complex.I * (j : ℂ) *
              (((r + r - t : ℕ) : ℂ) - (((r + r : ℕ) : ℂ) - 1) / 2) / (N : ℂ) +
            ((-(j.1 : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [Nat.cast_add, hsub1, hsub2]
      push_cast
      field_simp [hN]
      ring
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  dsimp only [v, w] at hw_low hw_high
  refine congrArg (Submodule.span ℂ) (Set.ext fun y ↦ ?_)
  simp only [Set.mem_range, Set.mem_ofPred_eq, Finset.mem_union, Finset.mem_image, Finset.mem_Icc,
    hr2]
  constructor
  · rintro ⟨m, rfl⟩
    have hm_lt : m.1 < r + r := m.2
    by_cases hm : m.1 < r
    · refine ⟨2 * (r - m.1), Or.inl ⟨r - m.1, ⟨by omega, by omega⟩, rfl⟩, ?_⟩
      rw [hw_low (r - m.1) (by omega) (by omega), Nat.sub_sub_self hm.le]
    · refine ⟨2 * N - (r + r) + 2 * (r + r - m.1),
        Or.inr ⟨r + r - m.1, ⟨by omega, by omega⟩, rfl⟩, ?_⟩
      rw [hw_high (r + r - m.1) (by omega) (by omega), Nat.sub_sub_self hm_lt.le]
  · rintro ⟨k, hk, rfl⟩
    rcases hk with ⟨t, ⟨ht1, htr⟩, rfl⟩ | ⟨t, ⟨ht1, htr⟩, rfl⟩
    · exact ⟨⟨r - t, by omega⟩, (hw_low t ht1 htr).symm⟩
    · exact ⟨⟨r + r - t, by omega⟩, (hw_high t ht1 htr).symm⟩

/-- General negation for Erratum 1 (projection claim): whenever `N ≥ 2` and `1 ≤ p ≤ N`,
`periodicProlateMatrix N p N` is NOT an orthogonal projection (`IsStarProjection`), because its
square is `N • S(p, N)` while its trace `N * p` is nonzero. -/
theorem not_isStarProjection_periodicProlateMatrix {N p : ℕ} (hN : 2 ≤ N) (hp1 : 1 ≤ p)
    (hpN : p ≤ N) :
    ¬ IsStarProjection (periodicProlateMatrix N p N) := by
  intro hP
  have : NeZero N := ⟨by omega⟩
  have hsq : periodicProlateMatrix N p N * periodicProlateMatrix N p N =
      periodicProlateMatrix N p N := hP.isIdempotentElem.eq
  rw [sq_periodicProlateMatrix_right_full hpN] at hsq
  have htr := congrArg Matrix.trace hsq
  rw [Matrix.trace_smul, trace_periodicProlateMatrix, smul_eq_mul] at htr
  have hN_gt : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hNp_pos : 0 < (N : ℝ) * (p : ℝ) := mul_pos (by linarith) hp_pos
  nlinarith

/-- **Erratum 1 Disproof 1** (`fouriersub.tex:143`): at `(N, p) = (2, 1)` (satisfying `N ≠ 0` and
`p ≤ N`), `periodicProlateMatrix 2 1 2` is not an orthogonal projection. -/
theorem erratum_periodicProlateMatrix_not_isStarProjection_two_one :
    ¬ IsStarProjection (periodicProlateMatrix 2 1 2) :=
  not_isStarProjection_periodicProlateMatrix (by decide) (by decide) (by decide)

/-- **Erratum 1 Disproof 2** (`fouriersub.tex:143`, odd `p = 1`): at `(N, p) = (3, 1)`
(satisfying `N ≠ 0` and `p ≤ N`), the source index set `{2, 4, ..., p} ∪ {2N - p + 2, ..., 2N}`
is empty, so its span has dimension `0`, whereas `S(1, 3)` has rank `1`. -/
theorem erratum_periodicProlateMatrix_range_odd_one :
    let sourceSpan : Submodule ℂ (Fin 3 → ℂ) :=
      Submodule.span ℂ
        {fun j : Fin 3 ↦
          Complex.exp
            (-2 * Real.pi * Complex.I * (j : ℂ) * (((k : ℂ) - 1) / 2) / (3 : ℂ)) |
          k ∈ (Finset.image (fun t : ℕ ↦ 2 * t) (Finset.Icc 1 (1 / 2)) ∪
            Finset.image (fun t : ℕ ↦ 2 * 3 - 1 + 2 * t) (Finset.Icc 1 (1 / 2)) : Finset ℕ)}
    LinearMap.range ((periodicProlateMatrix 3 1 3).map Complex.ofReal).mulVecLin ≠ sourceSpan ∧
      Module.finrank ℂ
        (LinearMap.range ((periodicProlateMatrix 3 1 3).map Complex.ofReal).mulVecLin) = 1 ∧
      Module.finrank ℂ sourceSpan = 0 := by
  dsimp only
  have hempty :
      (Finset.image (fun t : ℕ ↦ 2 * t) (Finset.Icc 1 (1 / 2)) ∪
        Finset.image (fun t : ℕ ↦ 2 * 3 - 1 + 2 * t) (Finset.Icc 1 (1 / 2)) : Finset ℕ) = ∅ := by
    decide
  have hspan_bot :
      Submodule.span ℂ
        {fun j : Fin 3 ↦
          Complex.exp
            (-2 * Real.pi * Complex.I * (j : ℂ) * (((k : ℂ) - 1) / 2) / (3 : ℂ)) |
          k ∈ (Finset.image (fun t : ℕ ↦ 2 * t) (Finset.Icc 1 (1 / 2)) ∪
            Finset.image (fun t : ℕ ↦ 2 * 3 - 1 + 2 * t) (Finset.Icc 1 (1 / 2)) : Finset ℕ)} =
        ⊥ := by
    rw [hempty]
    simp
  have hfin_src :
      Module.finrank ℂ
        (Submodule.span ℂ
          {fun j : Fin 3 ↦
            Complex.exp
              (-2 * Real.pi * Complex.I * (j : ℂ) * (((k : ℂ) - 1) / 2) / (3 : ℂ)) |
            k ∈ (Finset.image (fun t : ℕ ↦ 2 * t) (Finset.Icc 1 (1 / 2)) ∪
              Finset.image (fun t : ℕ ↦ 2 * 3 - 1 + 2 * t) (Finset.Icc 1 (1 / 2)) :
              Finset ℕ)}) = 0 := by
    rw [hspan_bot, finrank_bot]
  have hfin_rng :
      Module.finrank ℂ
        (LinearMap.range ((periodicProlateMatrix 3 1 3).map Complex.ofReal).mulVecLin) = 1 := by
    change ((periodicProlateMatrix 3 1 3).map Complex.ofReal).rank = 1
    have hmap :
        ((periodicProlateMatrix 3 1 3).map Complex.ofReal).rank =
          (periodicProlateMatrix 3 1 3).rank := by
      change ((periodicProlateMatrix 3 1 3).map ⇑Complex.ofRealHom).rank =
        (periodicProlateMatrix 3 1 3).rank
      exact Matrix.rank_map (periodicProlateMatrix 3 1 3) Complex.ofRealHom
    rw [hmap, rank_periodicProlateMatrix (by decide : 1 ≤ 3) (by decide : 3 ≤ 3)]
    decide
  refine ⟨fun hEq ↦ ?_, hfin_rng, hfin_src⟩
  have hdim := congrArg (fun S : Submodule ℂ (Fin 3 → ℂ) ↦ Module.finrank ℂ S) hEq
  rw [hfin_rng, hfin_src] at hdim
  exact one_ne_zero hdim

/-- **Erratum 1 Disproof 3** (`fouriersub.tex:143`, odd `p = 3`): at `(N, p) = (4, 3)`
(satisfying `N ≠ 0` and `p ≤ N`), the `k = 2` source generator `j ↦ exp (-2πi j (1/2) / 4)` lies
in the source span, is NOT in `range S(3, 4)` (tested against `![1, -1, 1, -1]`), and the
source span has dimension at most `2 < 3 = rank S(3, 4)`. -/
theorem erratum_periodicProlateMatrix_range_odd_three :
    let sourceSet : Set (Fin 4 → ℂ) :=
      {fun j : Fin 4 ↦
        Complex.exp
          (-2 * Real.pi * Complex.I * (j : ℂ) * (((k : ℂ) - 1) / 2) / (4 : ℂ)) |
        k ∈ (Finset.image (fun t : ℕ ↦ 2 * t) (Finset.Icc 1 (3 / 2)) ∪
          Finset.image (fun t : ℕ ↦ 2 * 4 - 3 + 2 * t) (Finset.Icc 1 (3 / 2)) : Finset ℕ)}
    let sourceSpan : Submodule ℂ (Fin 4 → ℂ) := Submodule.span ℂ sourceSet
    let u : Fin 4 → ℂ := fun j ↦
      Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (((2 : ℂ) - 1) / 2) / (4 : ℂ))
    u ∈ sourceSpan ∧
      u ∉ LinearMap.range ((periodicProlateMatrix 4 3 4).map Complex.ofReal).mulVecLin ∧
      LinearMap.range ((periodicProlateMatrix 4 3 4).map Complex.ofReal).mulVecLin ≠ sourceSpan ∧
      Module.finrank ℂ
        (LinearMap.range ((periodicProlateMatrix 4 3 4).map Complex.ofReal).mulVecLin) = 3 ∧
      Module.finrank ℂ sourceSpan ≤ 2 := by
  dsimp only
  let idx : Finset ℕ :=
    Finset.image (fun t : ℕ ↦ 2 * t) (Finset.Icc 1 (3 / 2)) ∪
      Finset.image (fun t : ℕ ↦ 2 * 4 - 3 + 2 * t) (Finset.Icc 1 (3 / 2))
  let g : ℕ → (Fin 4 → ℂ) := fun k j ↦
    Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (((k : ℂ) - 1) / 2) / (4 : ℂ))
  let sourceSet : Set (Fin 4 → ℂ) :=
    {fun j : Fin 4 ↦
      Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (((k : ℂ) - 1) / 2) / (4 : ℂ)) |
      k ∈ idx}
  let u : Fin 4 → ℂ := g 2
  have hu_mem : u ∈ Submodule.span ℂ sourceSet := by
    apply Submodule.subset_span
    refine ⟨2, ?_, rfl⟩
    decide
  let w : Fin 4 → ℂ := fun j ↦ (-1 : ℂ) ^ j.1
  have hw0 : w 0 = 1 := by simp [w]
  have hw1 : w 1 = -1 := by simp [w]
  have hw2 : w 2 = 1 := by simp [w]
  have hw3 : w 3 = -1 := by norm_num [w]
  have h3val : ((3 : Fin 4) : ℕ) = 3 := rfl
  have hw_orth :
      ∀ y ∈ LinearMap.range ((periodicProlateMatrix 4 3 4).map Complex.ofReal).mulVecLin,
        w ⬝ᵥ y = 0 := by
    rw [range_mulVecLin_map_periodicProlateMatrix_right_full (by decide : 3 ≤ 4)]
    intro y hy
    refine Submodule.span_induction (fun z hz ↦ ?_) (by simp)
      (fun a b _ _ ha hb ↦ by rw [dotProduct_add, ha, hb, add_zero])
      (fun c a _ ha ↦ by rw [dotProduct_smul, ha, smul_zero]) hy
    obtain ⟨m, rfl⟩ := hz
    fin_cases m
    · have h0 : Complex.exp (2 * Real.pi * Complex.I * 0 * (0 - (3 - 1) / 2) / 4) = 1 := by
        simp
      have h1 : Complex.exp (2 * Real.pi * Complex.I * 1 * (0 - (3 - 1) / 2) / 4) =
          -Complex.I := by
        rw [show (2 * Real.pi * Complex.I * 1 * (0 - (3 - 1) / 2) / 4 : ℂ) =
            -(Real.pi : ℂ) / 2 * Complex.I by ring]
        exact Complex.exp_neg_pi_div_two_mul_I
      have h2 : Complex.exp (2 * Real.pi * Complex.I * 2 * (0 - (3 - 1) / 2) / 4) = -1 := by
        rw [show (2 * Real.pi * Complex.I * 2 * (0 - (3 - 1) / 2) / 4 : ℂ) =
            -(Real.pi * Complex.I) by ring,
          Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
      have h3 : Complex.exp (2 * Real.pi * Complex.I * 3 * (0 - (3 - 1) / 2) / 4) =
          Complex.I := by
        rw [show (2 * Real.pi * Complex.I * 3 * (0 - (3 - 1) / 2) / 4 : ℂ) =
            (Real.pi : ℂ) / 2 * Complex.I + ((-1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
            push_cast; ring,
          Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
        exact Complex.exp_pi_div_two_mul_I
      simp only [dotProduct, Fin.sum_univ_four, hw0, hw1, hw2, hw3, Fin.val_zero, Fin.val_one,
        Fin.val_two, h3val, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
      rw [h0, h1, h2, h3]
      ring
    · simp only [dotProduct, Fin.sum_univ_four, hw0, hw1, hw2, hw3, Fin.val_zero, Fin.val_one,
        Fin.val_two, h3val, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
      rw [show (1 - (3 - 1) / 2 : ℂ) = 0 by norm_num]
      simp
    · have h0 : Complex.exp (2 * Real.pi * Complex.I * 0 * (2 - (3 - 1) / 2) / 4) = 1 := by
        simp
      have h1 : Complex.exp (2 * Real.pi * Complex.I * 1 * (2 - (3 - 1) / 2) / 4) =
          Complex.I := by
        rw [show (2 * Real.pi * Complex.I * 1 * (2 - (3 - 1) / 2) / 4 : ℂ) =
            (Real.pi : ℂ) / 2 * Complex.I by ring]
        exact Complex.exp_pi_div_two_mul_I
      have h2 : Complex.exp (2 * Real.pi * Complex.I * 2 * (2 - (3 - 1) / 2) / 4) = -1 := by
        rw [show (2 * Real.pi * Complex.I * 2 * (2 - (3 - 1) / 2) / 4 : ℂ) =
            Real.pi * Complex.I by ring,
          Complex.exp_pi_mul_I]
      have h3 : Complex.exp (2 * Real.pi * Complex.I * 3 * (2 - (3 - 1) / 2) / 4) =
          -Complex.I := by
        rw [show (2 * Real.pi * Complex.I * 3 * (2 - (3 - 1) / 2) / 4 : ℂ) =
            -(Real.pi : ℂ) / 2 * Complex.I + ((1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
            push_cast; ring,
          Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
        exact Complex.exp_neg_pi_div_two_mul_I
      simp only [dotProduct, Fin.sum_univ_four, hw0, hw1, hw2, hw3, Fin.val_zero, Fin.val_one,
        Fin.val_two, h3val, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
      rw [h0, h1, h2, h3]
      ring
  have hu_not_mem :
      u ∉ LinearMap.range ((periodicProlateMatrix 4 3 4).map Complex.ofReal).mulVecLin := by
    intro hu
    have hzero : w ⬝ᵥ u = 0 := hw_orth u hu
    let ζ : ℂ := Complex.exp (-(Real.pi : ℂ) * Complex.I / 4)
    have hpow (j : Fin 4) : u j = ζ ^ j.1 := by
      dsimp [u, g, ζ]
      rw [← Complex.exp_nat_mul]
      congr 1
      ring
    have hζ4 : ζ ^ 4 = -1 := by
      dsimp [ζ]
      rw [← Complex.exp_nat_mul,
        show ((4 : ℕ) : ℂ) * (-(Real.pi : ℂ) * Complex.I / 4) = -(Real.pi * Complex.I) by
          push_cast; ring,
        Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    have hdot : w ⬝ᵥ u = 1 - ζ + ζ ^ 2 - ζ ^ 3 := by
      simp only [dotProduct, Fin.sum_univ_four, hw0, hw1, hw2, hw3, hpow, Fin.val_zero,
        Fin.val_one, Fin.val_two, h3val]
      ring
    have hprod : (1 + ζ) * (w ⬝ᵥ u) = 2 := by
      rw [hdot]
      linear_combination -hζ4
    rw [hzero, mul_zero] at hprod
    exact two_ne_zero hprod.symm
  have hne :
      LinearMap.range ((periodicProlateMatrix 4 3 4).map Complex.ofReal).mulVecLin ≠
        Submodule.span ℂ sourceSet := by
    intro hEq
    exact hu_not_mem (hEq ▸ hu_mem)
  have hfin_rng :
      Module.finrank ℂ
        (LinearMap.range ((periodicProlateMatrix 4 3 4).map Complex.ofReal).mulVecLin) = 3 := by
    change ((periodicProlateMatrix 4 3 4).map Complex.ofReal).rank = 3
    have hmap :
        ((periodicProlateMatrix 4 3 4).map Complex.ofReal).rank =
          (periodicProlateMatrix 4 3 4).rank := by
      change ((periodicProlateMatrix 4 3 4).map ⇑Complex.ofRealHom).rank =
        (periodicProlateMatrix 4 3 4).rank
      exact Matrix.rank_map (periodicProlateMatrix 4 3 4) Complex.ofRealHom
    rw [hmap, rank_periodicProlateMatrix (by decide : 3 ≤ 4) (by decide : 4 ≤ 4)]
    decide
  have hfin_src : Module.finrank ℂ (Submodule.span ℂ sourceSet) ≤ 2 := by
    have hset_eq : sourceSet = (idx.image g : Finset (Fin 4 → ℂ)) := by
      ext y
      simp only [sourceSet, g, idx, Finset.mem_coe, Finset.mem_image, Finset.mem_union,
        Finset.mem_Icc, Set.mem_ofPred_eq, eq_comm]
    rw [hset_eq]
    exact (finrank_span_finset_le_card (idx.image g)).trans
      ((Finset.card_image_le).trans (by decide : idx.card ≤ 2))
  exact ⟨hu_mem, hu_not_mem, hne, hfin_rng, hfin_src⟩

end RightFullAndErratum

/-! ### 4. Concrete `(N, p, q) = (3, 2, 2)` Witness -/

section Witness

private lemma periodicProlateMatrix_three_two_two_eq :
    periodicProlateMatrix 3 2 2 = Matrix.of ![![2, 1], ![1, 2]] := by
  ext j k
  fin_cases j <;> fin_cases k
  · simp
  · rw [periodicProlateMatrix_apply_ne 3 2 2 (by decide)]
    have h1 : ((2 : ℕ) : ℝ) * ((((0 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) * Real.pi / ((3 : ℕ) : ℝ)) =
        -(2 * Real.pi / 3) := by push_cast; ring
    have h2 : ((((0 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) * Real.pi / ((3 : ℕ) : ℝ)) =
        -(Real.pi / 3) := by push_cast; ring
    rw [h1, h2, Real.sin_neg, Real.sin_neg, neg_div_neg_eq,
      show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      div_self (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne']
    norm_num
  · rw [periodicProlateMatrix_apply_ne 3 2 2 (by decide)]
    have h1 : ((2 : ℕ) : ℝ) * ((((1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) * Real.pi / ((3 : ℕ) : ℝ)) =
        2 * Real.pi / 3 := by push_cast; ring
    have h2 : ((((1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) * Real.pi / ((3 : ℕ) : ℝ)) =
        Real.pi / 3 := by push_cast; ring
    rw [h1, h2, show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      div_self (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne']
    norm_num
  · simp

/-- **Concrete `(N, p, q) = (3, 2, 2)` witness**: computes `S(2, 2) = Matrix.of ![![2, 1], ![1, 2]]`
along with its explicit `C` entries, `Cᴴ * C = C * Cᴴ = S(2, 2)_ℂ`, its eigenvectors `![1, 1]` and
`![1, -1]` with eigenvalues `3` and `1`, the exact singular values `√3` and `1` of both
`fourierWindow 3 2 2` and `centeredFourierWindow 3 2 2`, and demonstrates that neither `S(2, 2)`
nor `3⁻¹ • S(2, 2)` is an orthogonal projection. -/
theorem periodicProlateMatrix_three_two_two_witness :
    let C := centeredFourierWindow 3 2 2
    let S := periodicProlateMatrix 3 2 2
    let hS := isHermitian_periodicProlateMatrix 3 2 2
    S = Matrix.of ![![2, 1], ![1, 2]] ∧
      C 0 0 = Complex.exp (-(Real.pi : ℂ) * Complex.I / 6) ∧
      C 0 1 = Complex.exp ((Real.pi : ℂ) * Complex.I / 6) ∧
      C 1 0 = Complex.exp ((Real.pi : ℂ) * Complex.I / 6) ∧
      C 1 1 = Complex.exp (-(Real.pi : ℂ) * Complex.I / 6) ∧
      Cᴴ * C = (Matrix.of ![![2, 1], ![1, 2]] : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal ∧
      C * Cᴴ = (Matrix.of ![![2, 1], ![1, 2]] : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal ∧
      S *ᵥ ![1, 1] = (3 : ℝ) • ![1, 1] ∧
      S *ᵥ ![1, -1] = (1 : ℝ) • ![1, -1] ∧
      hS.eigenvalues₀ 0 = 3 ∧
      hS.eigenvalues₀ 1 = 1 ∧
      (toEuclideanLin (fourierWindow 3 2 2)).singularValues 0 = Real.sqrt 3 ∧
      (toEuclideanLin (fourierWindow 3 2 2)).singularValues 1 = 1 ∧
      (toEuclideanLin C).singularValues 0 = Real.sqrt 3 ∧
      (toEuclideanLin C).singularValues 1 = 1 ∧
      ¬ IsStarProjection S ∧
      ¬ IsStarProjection ((3 : ℝ)⁻¹ • S) := by
  dsimp only
  have hS_eq := periodicProlateMatrix_three_two_two_eq
  have hC00 :
      centeredFourierWindow 3 2 2 0 0 = Complex.exp (-(Real.pi : ℂ) * Complex.I / 6) := by
    rw [centeredFourierWindow_apply]
    simp only [Fin.val_zero]
    congr 1
    push_cast
    ring
  have hC01 :
      centeredFourierWindow 3 2 2 0 1 = Complex.exp ((Real.pi : ℂ) * Complex.I / 6) := by
    rw [centeredFourierWindow_apply]
    simp only [Fin.val_zero, Fin.val_one]
    congr 1
    push_cast
    ring
  have hC10 :
      centeredFourierWindow 3 2 2 1 0 = Complex.exp ((Real.pi : ℂ) * Complex.I / 6) := by
    rw [centeredFourierWindow_apply]
    simp only [Fin.val_zero, Fin.val_one]
    congr 1
    push_cast
    ring
  have hC11 :
      centeredFourierWindow 3 2 2 1 1 = Complex.exp (-(Real.pi : ℂ) * Complex.I / 6) := by
    rw [centeredFourierWindow_apply]
    simp only [Fin.val_one]
    congr 1
    push_cast
    ring
  have hCC1 :
      (centeredFourierWindow 3 2 2)ᴴ * centeredFourierWindow 3 2 2 =
        (Matrix.of ![![2, 1], ![1, 2]] : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal := by
    rw [conjTranspose_centeredFourierWindow_mul_self 2 (by decide : 2 ≤ 3), hS_eq]
  have hCC2 :
      centeredFourierWindow 3 2 2 * (centeredFourierWindow 3 2 2)ᴴ =
        (Matrix.of ![![2, 1], ![1, 2]] : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal := by
    rw [centeredFourierWindow_mul_conjTranspose 2 (by decide : 2 ≤ 3), hS_eq]
  have hv1 : periodicProlateMatrix 3 2 2 *ᵥ ![1, 1] = (3 : ℝ) • ![1, 1] := by
    rw [hS_eq]
    ext i
    fin_cases i <;>
      · simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
        norm_num
  have hv2 : periodicProlateMatrix 3 2 2 *ᵥ ![1, -1] = (1 : ℝ) • ![1, -1] := by
    rw [hS_eq]
    ext i
    fin_cases i <;>
      · simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
        norm_num
  have hchar :
      (periodicProlateMatrix 3 2 2).charpoly =
        (Polynomial.X - Polynomial.C 3) * (Polynomial.X - Polynomial.C 1) := by
    rw [Matrix.charpoly_fin_two, hS_eq]
    have htr : (Matrix.of ![![2, 1], ![1, 2]] : Matrix (Fin 2) (Fin 2) ℝ).trace = 4 := by
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    have hdet : (Matrix.of ![![2, 1], ![1, 2]] : Matrix (Fin 2) (Fin 2) ℝ).det = 3 := by
      rw [Matrix.det_fin_two]
      norm_num
    have htrC :
        Polynomial.C ((Matrix.of ![![2, 1], ![1, 2]] : Matrix (Fin 2) (Fin 2) ℝ).trace) =
          Polynomial.C 3 + Polynomial.C 1 := by
      rw [htr, ← Polynomial.C_add]
      norm_num
    have hdetC :
        Polynomial.C ((Matrix.of ![![2, 1], ![1, 2]] : Matrix (Fin 2) (Fin 2) ℝ).det) =
          Polynomial.C 3 * Polynomial.C 1 := by
      rw [hdet, ← Polynomial.C_mul]
      norm_num
    rw [htrC, hdetC]
    ring
  have hsort :
      List.ofFn (isHermitian_periodicProlateMatrix 3 2 2).eigenvalues₀ = [3, 1] := by
    rw [← (isHermitian_periodicProlateMatrix 3 2 2).sort_roots_charpoly_eq_eigenvalues₀, hchar,
      Polynomial.roots_mul
        (mul_ne_zero (Polynomial.X_sub_C_ne_zero 3) (Polynomial.X_sub_C_ne_zero 1)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    have hcoe : (Multiset.map (RCLike.re (K := ℝ)) ({3} + {1} : Multiset ℝ)) =
        (([3, 1] : List ℝ) : Multiset ℝ) := by
      simp only [Multiset.map_add, Multiset.map_singleton, RCLike.re_to_real]
      rfl
    rw [hcoe, Multiset.coe_sort]
    exact List.mergeSort_of_pairwise (by simp only [List.pairwise_cons, List.mem_singleton,
      forall_eq, decide_eq_true_eq, List.Pairwise.nil, and_true]; norm_num)
  have heig0 : (isHermitian_periodicProlateMatrix 3 2 2).eigenvalues₀ 0 = 3 := by
    have hidx : (List.ofFn (isHermitian_periodicProlateMatrix 3 2 2).eigenvalues₀)[0]? =
        some 3 := by
      rw [hsort]
      rfl
    have h0 :
        (isHermitian_periodicProlateMatrix 3 2 2).eigenvalues₀
          (Fin.cast (Fintype.card_fin 2).symm 0) = 3 := by
      simpa using hidx
    exact (congrArg _ (Fin.ext (by simp))).trans h0
  have heig1 : (isHermitian_periodicProlateMatrix 3 2 2).eigenvalues₀ 1 = 1 := by
    have hidx : (List.ofFn (isHermitian_periodicProlateMatrix 3 2 2).eigenvalues₀)[1]? =
        some 1 := by
      rw [hsort]
      rfl
    have h1 :
        (isHermitian_periodicProlateMatrix 3 2 2).eigenvalues₀
          (Fin.cast (Fintype.card_fin 2).symm 1) = 1 := by
      simpa using hidx
    exact (congrArg _ (Fin.ext (by simp))).trans h1
  have hsv0 : (toEuclideanLin (fourierWindow 3 2 2)).singularValues 0 = Real.sqrt 3 := by
    have hsq := eigenvalues₀_periodicProlateMatrix_eq_sq_singularValues (N := 3) (q := 2) 2
      (by decide) 0
    have h0 : ((0 : Fin (Fintype.card (Fin 2))) : ℕ) = 0 := by simp
    rw [heig0, h0] at hsq
    have hnn := (toEuclideanLin (fourierWindow 3 2 2)).singularValues_nonneg 0
    rw [← Real.sqrt_sq hnn, ← hsq]
  have hsv1 : (toEuclideanLin (fourierWindow 3 2 2)).singularValues 1 = 1 := by
    have hsq := eigenvalues₀_periodicProlateMatrix_eq_sq_singularValues (N := 3) (q := 2) 2
      (by decide) 1
    have h1 : ((1 : Fin (Fintype.card (Fin 2))) : ℕ) = 1 := by simp
    rw [heig1, h1] at hsq
    have hnn := (toEuclideanLin (fourierWindow 3 2 2)).singularValues_nonneg 1
    nlinarith
  have hcsv0 :
      (toEuclideanLin (centeredFourierWindow 3 2 2)).singularValues 0 = Real.sqrt 3 := by
    rw [singularValues_centeredFourierWindow_eq, hsv0]
  have hcsv1 :
      (toEuclideanLin (centeredFourierWindow 3 2 2)).singularValues 1 = 1 := by
    rw [singularValues_centeredFourierWindow_eq, hsv1]
  have hnot1 : ¬ IsStarProjection (periodicProlateMatrix 3 2 2) := by
    intro hP
    have hidem := congrFun (congrFun hP.isIdempotentElem.eq 0) 0
    change (periodicProlateMatrix 3 2 2 * periodicProlateMatrix 3 2 2) 0 0 =
      periodicProlateMatrix 3 2 2 0 0 at hidem
    rw [hS_eq, Matrix.mul_apply, Fin.sum_univ_two] at hidem
    norm_num at hidem
  have hnot2 : ¬ IsStarProjection ((3 : ℝ)⁻¹ • periodicProlateMatrix 3 2 2) := by
    intro hP
    have hidem := congrFun (congrFun hP.isIdempotentElem.eq 0) 0
    change (((3 : ℝ)⁻¹ • periodicProlateMatrix 3 2 2) *
        ((3 : ℝ)⁻¹ • periodicProlateMatrix 3 2 2)) 0 0 =
      ((3 : ℝ)⁻¹ • periodicProlateMatrix 3 2 2) 0 0 at hidem
    rw [hS_eq, Matrix.mul_apply, Fin.sum_univ_two] at hidem
    norm_num at hidem
  exact ⟨hS_eq, hC00, hC01, hC10, hC11, hCC1, hCC2, hv1, hv2, heig0, heig1, hsv0, hsv1,
    hcsv0, hcsv1, hnot1, hnot2⟩

end Witness

end Papers.arxiv_2208_12583

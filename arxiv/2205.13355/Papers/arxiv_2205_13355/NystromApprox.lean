module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erin Carson, Ieva Daužickaitė, "Single-Pass
   Nyström Approximation in Mixed Precision", arXiv:2205.13355 (v3),
   https://arxiv.org/abs/2205.13355, DOI: https://doi.org/10.1137/22m154079x. Original paper
   copyright (c) 2022–2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LowRankPreconditioning
public import PaperLib.NumericalAnalysis.LinearAlgebra.NumericalRank

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Exact Single-Pass PSD Nyström Approximation and Shifted Cholesky-SVD Algebra

Formalization of the exact-arithmetic single-pass Nyström low-rank approximation for symmetric
positive semidefinite matrices, its orthogonal range-projector representation, Loewner and rank
properties, right-factor / QR invariance, Mirsky–Eckart–Young spectral lower bounds, and the
shifted Cholesky-SVD stabilization algebra from Sections 1–2 and Algorithm 2.1 of Erin Carson and
Ieva Daužickaitė, *Single-Pass Nyström Approximation in Mixed Precision* (`arXiv:2205.13355v3`,
`main_arxiv.tex`).

## Main declarations

- **Nyström approximation & projector representation**: `psdNystromApprox`, `psdNystromError`,
  `psdNystromApprox_eq_sketchNystromApprox`, `transpose_mul_psdNystromApprox_mul`,
  `psdNystromApprox_conj_transpose`, `psdNystromError_conj_transpose`, `rangeProjector_sqrt_mul`,
  `psdNystromApprox_eq_sqrt_mul_rangeProjector`,
  `psdNystromError_eq_sqrt_mul_complRangeProjector`.
- **Structural, Loewner, rank, QR-invariance & spectral lower bounds**:
  `isSymm_psdNystromApprox`, `isSymm_psdNystromError`, `posSemidef_psdNystromApprox`,
  `posSemidef_psdNystromError`, `psdNystromApprox_nonneg`, `psdNystromApprox_le_self`,
  `psdNystromError_nonneg`, `psdNystromError_le_self`, `l2_opNorm_psdNystromApprox_le`,
  `l2_opNorm_psdNystromError_le`, `rank_psdNystromApprox_le_card`,
  `rank_psdNystromApprox_le_right`, `rank_psdNystromApprox_le_left`, `psdNystromApprox_mul_le`,
  `psdNystromApprox_mul_of_vecMul_injective`, `psdNystromApprox_mul_of_isUnit`,
  `psdNystromError_mul_of_vecMul_injective`, `psdNystromError_mul_of_isUnit`,
  `psdNystromApprox_eq_self_of_rangeProjector`, `psdNystromApprox_eq_self_of_vecMul_injective`,
  `psdNystromError_eq_zero_of_vecMul_injective`, `singularValues_eq_eigenvalues₀`,
  `l2_opNorm_eq_singularValues_zero`, `singularValues_le_l2_opNorm_psdNystromError`,
  `eigenvalues₀_le_l2_opNorm_psdNystromError`.
- **Shifted Nyström Cholesky-SVD algebra**: `shiftedNystromSketch`,
  `shiftedNystromSketch_eq_add_smul_mul`, `transpose_mul_shiftedNystromSketch`,
  `isSymm_transpose_mul_shiftedNystromSketch`, `posDef_transpose_mul_shiftedNystromSketch`,
  `shiftedNystromSketch_mul_inv_gram`, `shiftedNystromSketch_zero_mul_inv_gram`,
  `svd_factor_mul_transpose_eq_diagonal_sq`, `shiftedNystromEigenvalues`,
  `unshifted_nystrom_svd_approx_and_eigvecs`.
- **Non-vacuity & sharpness witness**: `exists_psdNystromApprox_witness_fin_two`.

## Source correspondence

- `main_arxiv.tex` (`arXiv:2205.13355v3`), Sections 1–2:
  - Single-pass Nyström approximation eq. (1.1), error eq. (2.1), range projector `P_{A^{1/2} X}`,
    QR invariance, rank bound, and `λ_{k+1} ≤ ‖E‖₂`: `psdNystromApprox`, `psdNystromError`,
    `psdNystromApprox_eq_sqrt_mul_rangeProjector`,
    `psdNystromError_eq_sqrt_mul_complRangeProjector`, `psdNystromApprox_mul_of_vecMul_injective`,
    `singularValues_le_l2_opNorm_psdNystromError`, `eigenvalues₀_le_l2_opNorm_psdNystromError`.
  - Algorithm 2.1 (shifted Cholesky-SVD stabilization): `shiftedNystromSketch`,
    `posDef_transpose_mul_shiftedNystromSketch`, `shiftedNystromSketch_mul_inv_gram`,
    `shiftedNystromEigenvalues`, `unshifted_nystrom_svd_approx_and_eigvecs`.
-/

public section

namespace Papers.arxiv_2205_13355

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

/-! ### 1. Exact Single-Pass PSD Nyström Approximation and Projector Representation -/

section Defs

variable {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]

/-- The **single-pass Nyström low-rank approximation** `(A * X) * (Xᵀ * A * X).pinv * (A * X)ᵀ`
of `A : Matrix n n ℝ` with respect to sketch `X : Matrix n k ℝ`. -/
noncomputable def psdNystromApprox (A : Matrix n n ℝ) (X : Matrix n k ℝ) : Matrix n n ℝ :=
  (A * X) * (Xᵀ * A * X).pinv * (A * X)ᵀ

/-- Definitional expansion of `psdNystromApprox`. -/
theorem psdNystromApprox_def (A : Matrix n n ℝ) (X : Matrix n k ℝ) :
    psdNystromApprox A X = (A * X) * (Xᵀ * A * X).pinv * (A * X)ᵀ := by rfl

@[simp, grind =] theorem psdNystromApprox_zero_left (X : Matrix n k ℝ) :
    psdNystromApprox (0 : Matrix n n ℝ) X = 0 := by simp [psdNystromApprox_def]

@[simp, grind =] theorem psdNystromApprox_zero_right (A : Matrix n n ℝ) :
    psdNystromApprox A (0 : Matrix n k ℝ) = 0 := by simp [psdNystromApprox_def]

@[simp, grind =] theorem psdNystromApprox_one [DecidableEq n] (X : Matrix n k ℝ) :
    psdNystromApprox (1 : Matrix n n ℝ) X = X.rangeProjector := by
  rw [psdNystromApprox_def, rangeProjector_def, Matrix.one_mul, Matrix.mul_one,
    ← conjTranspose_eq_transpose_of_trivial, mul_pinv_conjTranspose_mul_self_mul_conjTranspose]

/-- Bridge identifying `psdNystromApprox` with `sketchNystromApprox X (A * X)`. -/
theorem psdNystromApprox_eq_sketchNystromApprox (A : Matrix n n ℝ) (X : Matrix n k ℝ) :
    psdNystromApprox A X = sketchNystromApprox X (A * X) := by
  rw [psdNystromApprox_def, sketchNystromApprox_def, conjTranspose_eq_transpose_of_trivial,
    conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc Xᵀ A X]

/-- Exact sketch interpolation `Xᵀ * psdNystromApprox A X * X = Xᵀ * A * X` for symmetric `A`. -/
theorem transpose_mul_psdNystromApprox_mul {A : Matrix n n ℝ} (hA : A.IsSymm)
    (X : Matrix n k ℝ) : Xᵀ * psdNystromApprox A X * X = Xᵀ * A * X := by
  have hAh : A.IsHermitian := by rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  rw [psdNystromApprox_eq_sketchNystromApprox, ← conjTranspose_eq_transpose_of_trivial]
  simpa only [conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
    conjTranspose_mul_sketchNystromApprox_mul (W := X) (Z := A * X) hAh rfl

/-- Congruence equivariance of `psdNystromApprox` under `A ↦ U * A * Uᵀ`. -/
theorem psdNystromApprox_conj_transpose (U : Matrix m n ℝ) (A : Matrix n n ℝ)
    (X : Matrix m k ℝ) :
    psdNystromApprox (U * A * Uᵀ) X = U * psdNystromApprox A (Uᵀ * X) * Uᵀ := by
  rw [psdNystromApprox_def, psdNystromApprox_def]
  have h1 : (U * A * Uᵀ) * X = U * (A * (Uᵀ * X)) := by simp only [Matrix.mul_assoc]
  have h1t : ((U * A * Uᵀ) * X)ᵀ = (A * (Uᵀ * X))ᵀ * Uᵀ := by rw [h1, transpose_mul]
  have h2 : Xᵀ * (U * A * Uᵀ) * X = (Uᵀ * X)ᵀ * A * (Uᵀ * X) := by
    rw [transpose_mul, transpose_transpose]; simp only [Matrix.mul_assoc]
  rw [h1t, h1, h2]; simp only [Matrix.mul_assoc]

/-- The **exact Nyström approximation error** `E = A - psdNystromApprox A X`. -/
noncomputable def psdNystromError (A : Matrix n n ℝ) (X : Matrix n k ℝ) : Matrix n n ℝ :=
  A - psdNystromApprox A X

/-- Definitional expansion of `psdNystromError`. -/
theorem psdNystromError_def (A : Matrix n n ℝ) (X : Matrix n k ℝ) :
    psdNystromError A X = A - psdNystromApprox A X := by rfl

@[simp, grind =] theorem psdNystromError_zero_left (X : Matrix n k ℝ) :
    psdNystromError (0 : Matrix n n ℝ) X = 0 := by simp [psdNystromError_def]

@[simp, grind =] theorem psdNystromError_zero_right (A : Matrix n n ℝ) :
    psdNystromError A (0 : Matrix n k ℝ) = A := by simp [psdNystromError_def]

@[simp, grind =] theorem psdNystromError_one [DecidableEq n] (X : Matrix n k ℝ) :
    psdNystromError (1 : Matrix n n ℝ) X = X.complRangeProjector := by
  rw [psdNystromError_def, psdNystromApprox_one, complRangeProjector_eq_one_sub]

@[simp, grind =] theorem psdNystromApprox_add_psdNystromError (A : Matrix n n ℝ)
    (X : Matrix n k ℝ) : psdNystromApprox A X + psdNystromError A X = A := by
  rw [psdNystromError_def, add_sub_cancel]

/-- Congruence equivariance of `psdNystromError` under `A ↦ U * A * Uᵀ`. -/
theorem psdNystromError_conj_transpose (U : Matrix m n ℝ) (A : Matrix n n ℝ)
    (X : Matrix m k ℝ) :
    psdNystromError (U * A * Uᵀ) X = U * psdNystromError A (Uᵀ * X) * Uᵀ := by
  rw [psdNystromError_def, psdNystromError_def, psdNystromApprox_conj_transpose,
    Matrix.mul_sub, Matrix.sub_mul]

end Defs

section ProjectorRepresentation

variable {n k : Type*} [Fintype n] [Fintype k]

private lemma transpose_cfcSqrt_real (A : Matrix n n ℝ)
    [NonUnitalContinuousFunctionalCalculus ℝ (Matrix n n ℝ) IsSelfAdjoint] :
    (CFC.sqrt A)ᵀ = CFC.sqrt A := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq

/-- For positive semidefinite `A`, `(CFC.sqrt A * X).rangeProjector` equals
`(CFC.sqrt A * X) * (Xᵀ * A * X).pinv * (CFC.sqrt A * X)ᵀ`. -/
theorem rangeProjector_sqrt_mul {A : Matrix n n ℝ} (hA : A.PosSemidef)
    (X : Matrix n k ℝ) [NonUnitalContinuousFunctionalCalculus ℝ (Matrix n n ℝ) IsSelfAdjoint] :
    (CFC.sqrt A * X).rangeProjector =
      (CFC.sqrt A * X) * (Xᵀ * A * X).pinv * (CFC.sqrt A * X)ᵀ := by
  have hgram : Xᵀ * A * X = (CFC.sqrt A * X)ᴴ * (CFC.sqrt A * X) := by
    calc Xᵀ * A * X
        = Xᵀ * (CFC.sqrt A * CFC.sqrt A) * X := by rw [CFC.sqrt_mul_sqrt_self A hA.nonneg]
      _ = (Xᵀ * (CFC.sqrt A)ᵀ) * (CFC.sqrt A * X) := by
          rw [transpose_cfcSqrt_real]; simp only [Matrix.mul_assoc]
      _ = (CFC.sqrt A * X)ᴴ * (CFC.sqrt A * X) := by
          rw [conjTranspose_eq_transpose_of_trivial, transpose_mul]
  rw [hgram, ← conjTranspose_eq_transpose_of_trivial (CFC.sqrt A * X),
    mul_pinv_conjTranspose_mul_self_mul_conjTranspose, rangeProjector_def]

/-- **Orthogonal range projector representation**: `psdNystromApprox A X` equals
`CFC.sqrt A * (CFC.sqrt A * X).rangeProjector * CFC.sqrt A` for positive semidefinite `A`. -/
theorem psdNystromApprox_eq_sqrt_mul_rangeProjector {A : Matrix n n ℝ}
    (hA : A.PosSemidef) (X : Matrix n k ℝ)
    [NonUnitalContinuousFunctionalCalculus ℝ (Matrix n n ℝ) IsSelfAdjoint] :
    psdNystromApprox A X = CFC.sqrt A * (CFC.sqrt A * X).rangeProjector * CFC.sqrt A := by
  have hAX : A * X = CFC.sqrt A * (CFC.sqrt A * X) := by
    rw [← Matrix.mul_assoc, CFC.sqrt_mul_sqrt_self A hA.nonneg]
  have hAX_tr : (A * X)ᵀ = (CFC.sqrt A * X)ᵀ * CFC.sqrt A := by
    rw [hAX, transpose_mul, transpose_cfcSqrt_real]
  rw [psdNystromApprox_def, rangeProjector_sqrt_mul hA X, hAX_tr, hAX]
  simp only [Matrix.mul_assoc]

/-- **Complementary range projector representation**: `psdNystromError A X` equals
`CFC.sqrt A * (CFC.sqrt A * X).complRangeProjector * CFC.sqrt A` for positive semidefinite `A`. -/
theorem psdNystromError_eq_sqrt_mul_complRangeProjector [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) (X : Matrix n k ℝ) :
    psdNystromError A X = CFC.sqrt A * (CFC.sqrt A * X).complRangeProjector * CFC.sqrt A := by
  rw [psdNystromError_def, psdNystromApprox_eq_sqrt_mul_rangeProjector hA X,
    complRangeProjector_eq_one_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    CFC.sqrt_mul_sqrt_self A hA.nonneg]

end ProjectorRepresentation

section StructuralProperties

variable {n k l : Type*} [Fintype n] [Fintype k]

/-- Symmetry of `psdNystromApprox` for symmetric `A`. -/
theorem isSymm_psdNystromApprox {A : Matrix n n ℝ} (hA : A.IsSymm) (X : Matrix n k ℝ) :
    (psdNystromApprox A X).IsSymm := by
  have hW : (Xᴴ * (A * X)).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, conjTranspose_eq_transpose_of_trivial,
      transpose_mul, transpose_mul, transpose_transpose, hA.eq, Matrix.mul_assoc]
  exact psdNystromApprox_eq_sketchNystromApprox A X ▸ (isHermitian_sketchNystromApprox hW).isSymm

/-- Symmetry of `psdNystromError` for symmetric `A`. -/
theorem isSymm_psdNystromError {A : Matrix n n ℝ} (hA : A.IsSymm) (X : Matrix n k ℝ) :
    (psdNystromError A X).IsSymm :=
  psdNystromError_def A X ▸ hA.sub (isSymm_psdNystromApprox hA X)

/-- Positive semidefiniteness of `psdNystromApprox` for positive semidefinite `A`. -/
theorem posSemidef_psdNystromApprox {A : Matrix n n ℝ} (hA : A.PosSemidef)
    (X : Matrix n k ℝ) : (psdNystromApprox A X).PosSemidef := by
  classical
  rw [psdNystromApprox_eq_sqrt_mul_rangeProjector hA X]
  have hS : (CFC.sqrt A)ᴴ = CFC.sqrt A := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_cfcSqrt_real]
  nth_rw 3 [← hS]
  exact (posSemidef_rangeProjector (CFC.sqrt A * X)).mul_mul_conjTranspose_same (CFC.sqrt A)

/-- Positive semidefiniteness of `psdNystromError` for positive semidefinite `A`. -/
theorem posSemidef_psdNystromError {A : Matrix n n ℝ} (hA : A.PosSemidef)
    (X : Matrix n k ℝ) : (psdNystromError A X).PosSemidef := by
  classical
  rw [psdNystromError_eq_sqrt_mul_complRangeProjector hA X]
  have hS : (CFC.sqrt A)ᴴ = CFC.sqrt A := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_cfcSqrt_real]
  nth_rw 3 [← hS]
  exact (posSemidef_complRangeProjector (CFC.sqrt A * X)).mul_mul_conjTranspose_same (CFC.sqrt A)

/-- Loewner nonnegativity `0 ≤ psdNystromApprox A X` for positive semidefinite `A`. -/
theorem psdNystromApprox_nonneg {A : Matrix n n ℝ} (hA : A.PosSemidef)
    (X : Matrix n k ℝ) : 0 ≤ psdNystromApprox A X := (posSemidef_psdNystromApprox hA X).nonneg

/-- Loewner upper bound `psdNystromApprox A X ≤ A` for positive semidefinite `A`. -/
theorem psdNystromApprox_le_self {A : Matrix n n ℝ} (hA : A.PosSemidef) (X : Matrix n k ℝ) :
    psdNystromApprox A X ≤ A :=
  Matrix.le_iff.mpr (psdNystromError_def A X ▸ posSemidef_psdNystromError hA X)

/-- Loewner nonnegativity `0 ≤ psdNystromError A X` for positive semidefinite `A`. -/
theorem psdNystromError_nonneg {A : Matrix n n ℝ} (hA : A.PosSemidef)
    (X : Matrix n k ℝ) : 0 ≤ psdNystromError A X := (posSemidef_psdNystromError hA X).nonneg

/-- Loewner upper bound `psdNystromError A X ≤ A` for positive semidefinite `A`. -/
theorem psdNystromError_le_self {A : Matrix n n ℝ} (hA : A.PosSemidef) (X : Matrix n k ℝ) :
    psdNystromError A X ≤ A := by
  rw [Matrix.le_iff, psdNystromError_def, sub_sub_cancel]; exact posSemidef_psdNystromApprox hA X

private lemma norm_toCLM_toEuclideanLin [DecidableEq n] (M : Matrix n n ℝ) :
    ‖LinearMap.toContinuousLinearMap (toEuclideanLin M)‖ = ‖M‖ := by
  rw [← l2_opNorm_toEuclideanCLM (𝕜 := ℝ) M]; congr 1

private lemma maxEigenvalue_eq_norm [DecidableEq n] {M : Matrix n n ℝ}
    (hM : M.PosSemidef) : hM.isHermitian.isSymm.maxEigenvalue = ‖M‖ :=
  hM.maxEigenvalue_eq_l2_opNorm.trans (norm_toCLM_toEuclideanLin M)

private lemma posSemidef_l2_opNorm_le_of_le [DecidableEq n] {B A : Matrix n n ℝ}
    (hB : B.PosSemidef) (hA : A.PosSemidef) (hBA : B ≤ A) : ‖B‖ ≤ ‖A‖ := by
  rw [← maxEigenvalue_eq_norm hB, ← maxEigenvalue_eq_norm hA]
  exact IsSymm.maxEigenvalue_le_of_le _ _ hBA

/-- Spectral operator-norm bound `‖psdNystromApprox A X‖ ≤ ‖A‖` for positive semidefinite `A`. -/
theorem l2_opNorm_psdNystromApprox_le [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.PosSemidef) (X : Matrix n k ℝ) : ‖psdNystromApprox A X‖ ≤ ‖A‖ :=
  posSemidef_l2_opNorm_le_of_le (posSemidef_psdNystromApprox hA X) hA
    (psdNystromApprox_le_self hA X)

/-- Spectral operator-norm bound `‖psdNystromError A X‖ ≤ ‖A‖` for positive semidefinite `A`. -/
theorem l2_opNorm_psdNystromError_le [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.PosSemidef) (X : Matrix n k ℝ) : ‖psdNystromError A X‖ ≤ ‖A‖ :=
  posSemidef_l2_opNorm_le_of_le (posSemidef_psdNystromError hA X) hA (psdNystromError_le_self hA X)

/-- The rank of `psdNystromApprox A X` is bounded by `rank X`. -/
theorem rank_psdNystromApprox_le_right (A : Matrix n n ℝ) (X : Matrix n k ℝ) :
    (psdNystromApprox A X).rank ≤ X.rank := by
  rw [psdNystromApprox_def, Matrix.mul_assoc]
  exact (rank_mul_le_left (A * X) _).trans (rank_mul_le_right A X)

/-- The rank of `psdNystromApprox A X` is bounded by `Fintype.card k`. -/
theorem rank_psdNystromApprox_le_card (A : Matrix n n ℝ) (X : Matrix n k ℝ) :
    (psdNystromApprox A X).rank ≤ Fintype.card k :=
  (rank_psdNystromApprox_le_right A X).trans X.rank_le_card_width

/-- The rank of `psdNystromApprox A X` is bounded by `rank A`. -/
theorem rank_psdNystromApprox_le_left (A : Matrix n n ℝ) (X : Matrix n k ℝ) :
    (psdNystromApprox A X).rank ≤ A.rank := by
  rw [psdNystromApprox_def, Matrix.mul_assoc]
  exact (rank_mul_le_left (A * X) _).trans (rank_mul_le_left A X)

/-- Loewner monotonicity `psdNystromApprox A (X * M) ≤ psdNystromApprox A X`. -/
theorem psdNystromApprox_mul_le [Fintype l] {A : Matrix n n ℝ} (hA : A.PosSemidef)
    (X : Matrix n k ℝ) (M : Matrix k l ℝ) :
    psdNystromApprox A (X * M) ≤ psdNystromApprox A X := by
  classical
  rw [psdNystromApprox_eq_sqrt_mul_rangeProjector hA,
    psdNystromApprox_eq_sqrt_mul_rangeProjector hA, ← Matrix.mul_assoc (CFC.sqrt A) X M,
    Matrix.le_iff]
  have hS : (CFC.sqrt A)ᴴ = CFC.sqrt A := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_cfcSqrt_real]
  rw [show CFC.sqrt A * (CFC.sqrt A * X).rangeProjector * CFC.sqrt A -
      CFC.sqrt A * (CFC.sqrt A * X * M).rangeProjector * CFC.sqrt A =
      CFC.sqrt A * ((CFC.sqrt A * X).rangeProjector - (CFC.sqrt A * X * M).rangeProjector) *
        (CFC.sqrt A)ᴴ by rw [hS, Matrix.mul_sub, Matrix.sub_mul]]
  exact (Matrix.le_iff.mp (rangeProjector_mul_le (CFC.sqrt A * X) M)).mul_mul_conjTranspose_same
    (CFC.sqrt A)

/-- **Right-factor / QR invariance**: post-multiplying `X` by any full-row-rank `R`
(`Function.Injective R.vecMul`) preserves `psdNystromApprox`. -/
theorem psdNystromApprox_mul_of_vecMul_injective [Fintype l] {A : Matrix n n ℝ}
    (hA : A.PosSemidef) (X : Matrix n k ℝ) {R : Matrix k l ℝ} (hR : Function.Injective R.vecMul) :
    psdNystromApprox A (X * R) = psdNystromApprox A X := by
  classical
  rw [psdNystromApprox_eq_sqrt_mul_rangeProjector hA,
    psdNystromApprox_eq_sqrt_mul_rangeProjector hA, ← Matrix.mul_assoc (CFC.sqrt A) X R,
    rangeProjector_mul_eq_of_vecMul_injective (CFC.sqrt A * X) hR]

/-- Square invertible right-factor invariance of `psdNystromApprox` when `IsUnit R`. -/
theorem psdNystromApprox_mul_of_isUnit [DecidableEq k] {A : Matrix n n ℝ} (hA : A.PosSemidef)
    (X : Matrix n k ℝ) {R : Matrix k k ℝ} (hR : IsUnit R) :
    psdNystromApprox A (X * R) = psdNystromApprox A X :=
  psdNystromApprox_mul_of_vecMul_injective hA X (vecMul_injective_iff_isUnit.mpr hR)

/-- Right-factor invariance of `psdNystromError` when `Function.Injective R.vecMul`. -/
theorem psdNystromError_mul_of_vecMul_injective [Fintype l] {A : Matrix n n ℝ}
    (hA : A.PosSemidef) (X : Matrix n k ℝ) {R : Matrix k l ℝ} (hR : Function.Injective R.vecMul) :
    psdNystromError A (X * R) = psdNystromError A X := by
  rw [psdNystromError_def, psdNystromError_def, psdNystromApprox_mul_of_vecMul_injective hA X hR]

/-- Square invertible right-factor invariance of `psdNystromError` when `IsUnit R`. -/
theorem psdNystromError_mul_of_isUnit [DecidableEq k] {A : Matrix n n ℝ} (hA : A.PosSemidef)
    (X : Matrix n k ℝ) {R : Matrix k k ℝ} (hR : IsUnit R) :
    psdNystromError A (X * R) = psdNystromError A X := by
  rw [psdNystromError_def, psdNystromError_def, psdNystromApprox_mul_of_isUnit hA X hR]

/-- Exact Nyström recovery when `(CFC.sqrt A * X).rangeProjector * CFC.sqrt A = CFC.sqrt A`. -/
theorem psdNystromApprox_eq_self_of_rangeProjector {A : Matrix n n ℝ} (hA : A.PosSemidef)
    {X : Matrix n k ℝ} [NonUnitalContinuousFunctionalCalculus ℝ (Matrix n n ℝ) IsSelfAdjoint]
    (hproj : (CFC.sqrt A * X).rangeProjector * CFC.sqrt A = CFC.sqrt A) :
    psdNystromApprox A X = A := by
  rw [psdNystromApprox_eq_sqrt_mul_rangeProjector hA X, Matrix.mul_assoc, hproj,
    CFC.sqrt_mul_sqrt_self A hA.nonneg]

/-- Exact Nyström recovery `psdNystromApprox A X = A` whenever `Function.Injective X.vecMul`. -/
theorem psdNystromApprox_eq_self_of_vecMul_injective {A : Matrix n n ℝ} (hA : A.PosSemidef)
    {X : Matrix n k ℝ} (hX : Function.Injective X.vecMul) : psdNystromApprox A X = A := by
  classical
  refine psdNystromApprox_eq_self_of_rangeProjector hA ?_
  rw [rangeProjector_mul_eq_of_vecMul_injective (CFC.sqrt A) hX, rangeProjector_mul_eq_self]

/-- Exact Nyström zero error `psdNystromError A X = 0` whenever `Function.Injective X.vecMul`. -/
theorem psdNystromError_eq_zero_of_vecMul_injective {A : Matrix n n ℝ} (hA : A.PosSemidef)
    {X : Matrix n k ℝ} (hX : Function.Injective X.vecMul) : psdNystromError A X = 0 := by
  rw [psdNystromError_def, psdNystromApprox_eq_self_of_vecMul_injective hA hX, sub_self]

end StructuralProperties

section SingularValuesAndLowerBound

variable {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]

/-- For positive semidefinite `A : Matrix n n ℝ`, its decreasing singular values coincide with its
decreasing eigenvalues `hA.isHermitian.eigenvalues₀` across all `j < Fintype.card n`. -/
theorem singularValues_eq_eigenvalues₀ {A : Matrix n n ℝ} (hA : A.PosSemidef)
    (j : ℕ) (hj : j < Fintype.card n) :
    (toEuclideanLin A).singularValues j = hA.isHermitian.eigenvalues₀ ⟨j, hj⟩ := by
  have hT := isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  have hb (i : Fin (Fintype.card n)) :
      (LinearMap.adjoint (toEuclideanLin A) ∘ₗ toEuclideanLin A) (b i) =
        ((hA.isHermitian.eigenvalues₀ i ^ 2 : ℝ) : ℝ) • b i := by
    have h1 : toEuclideanLin A (b i) = hA.isHermitian.eigenvalues₀ i • b i :=
      hT.apply_eigenvectorBasis finrank_euclideanSpace i
    rw [LinearMap.comp_apply, h1, map_smul, ← toEuclideanLin_conjTranspose_eq_adjoint,
      hA.isHermitian.eq, h1, smul_smul, sq]
  have hanti : Antitone fun i : Fin (Fintype.card n) ↦ hA.isHermitian.eigenvalues₀ i ^ 2 :=
    fun _ _ hij ↦ pow_le_pow_left₀ (hA.eigenvalues₀_nonneg _)
      (hA.isHermitian.eigenvalues₀_antitone hij) 2
  exact (sq_eq_sq₀ ((toEuclideanLin A).singularValues_nonneg _)
    (hA.eigenvalues₀_nonneg ⟨j, hj⟩)).mp
    ((toEuclideanLin A).sq_singularValues_eq_of_adjoint_comp_self_eigenbasis b hanti hb ⟨j, hj⟩)

/-- On a nonempty index type, positive semidefinite `A` satisfies
`‖A‖ = (toEuclideanLin A).singularValues 0`. -/
theorem l2_opNorm_eq_singularValues_zero [Nonempty n] {A : Matrix n n ℝ}
    (hA : A.PosSemidef) : ‖A‖ = (toEuclideanLin A).singularValues 0 := by
  rw [hA.l2_opNorm_eq_eigenvalues₀_zero, ← singularValues_eq_eigenvalues₀ hA 0 Fintype.card_pos]

/-- **Mirsky–Eckart–Young spectral lower bound**:
`(toEuclideanLin A).singularValues (Fintype.card k) ≤ ‖psdNystromError A X‖`. -/
theorem singularValues_le_l2_opNorm_psdNystromError (A : Matrix n n ℝ) (X : Matrix n k ℝ) :
    (toEuclideanLin A).singularValues (Fintype.card k) ≤ ‖psdNystromError A X‖ :=
  psdNystromError_def A X ▸
    singularValues_le_l2_opNorm_sub_of_rank_le A (rank_psdNystromApprox_le_card A X)

/-- Eigenvalue form of the exact Nyström spectral error lower bound for positive semidefinite
`A`. -/
theorem eigenvalues₀_le_l2_opNorm_psdNystromError {A : Matrix n n ℝ}
    (hA : A.PosSemidef) (X : Matrix n k ℝ) (hk : Fintype.card k < Fintype.card n) :
    hA.isHermitian.eigenvalues₀ ⟨Fintype.card k, hk⟩ ≤ ‖psdNystromError A X‖ := by
  rw [← singularValues_eq_eigenvalues₀ hA (Fintype.card k) hk]
  exact singularValues_le_l2_opNorm_psdNystromError A X

end SingularValuesAndLowerBound

/-! ### 2. Stabilized Shifted Nyström Cholesky-SVD Algebra -/

section ShiftedNystromSketch

variable {n k : Type*} [Fintype n]

/-- The **shifted Nyström sample matrix** `Y_ν = A * Q + ν • Q`. -/
noncomputable def shiftedNystromSketch (A : Matrix n n ℝ) (Q : Matrix n k ℝ) (ν : ℝ) :
    Matrix n k ℝ := A * Q + ν • Q

/-- Definitional expansion of `shiftedNystromSketch`. -/
theorem shiftedNystromSketch_def (A : Matrix n n ℝ) (Q : Matrix n k ℝ) (ν : ℝ) :
    shiftedNystromSketch A Q ν = A * Q + ν • Q := by rfl

@[simp, grind =] theorem shiftedNystromSketch_zero_shift (A : Matrix n n ℝ) (Q : Matrix n k ℝ) :
    shiftedNystromSketch A Q 0 = A * Q := by simp [shiftedNystromSketch_def]

@[simp, grind =] theorem shiftedNystromSketch_zero_right (A : Matrix n n ℝ) (ν : ℝ) :
    shiftedNystromSketch A (0 : Matrix n k ℝ) ν = 0 := by simp [shiftedNystromSketch_def]

/-- Factorization `shiftedNystromSketch A Q ν = (A + ν • 1) * Q`. -/
theorem shiftedNystromSketch_eq_add_smul_mul [DecidableEq n] (A : Matrix n n ℝ)
    (Q : Matrix n k ℝ) (ν : ℝ) : shiftedNystromSketch A Q ν = (A + ν • 1) * Q := by
  rw [shiftedNystromSketch_def, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul]

/-- For `Qᵀ * Q = 1`, `Qᵀ * shiftedNystromSketch A Q ν = Qᵀ * A * Q + ν • 1`. -/
theorem transpose_mul_shiftedNystromSketch [DecidableEq k] (A : Matrix n n ℝ)
    {Q : Matrix n k ℝ} (hQ : Qᵀ * Q = 1) (ν : ℝ) :
    Qᵀ * shiftedNystromSketch A Q ν = Qᵀ * A * Q + ν • 1 := by
  rw [shiftedNystromSketch_def, Matrix.mul_add, Matrix.mul_smul, hQ, ← Matrix.mul_assoc]

/-- Symmetry of `B = Qᵀ * shiftedNystromSketch A Q ν` when `A` is symmetric and `Qᵀ * Q = 1`. -/
theorem isSymm_transpose_mul_shiftedNystromSketch [DecidableEq k] {A : Matrix n n ℝ}
    (hA : A.IsSymm) {Q : Matrix n k ℝ} (hQ : Qᵀ * Q = 1) (ν : ℝ) :
    (Qᵀ * shiftedNystromSketch A Q ν).IsSymm := by
  rw [transpose_mul_shiftedNystromSketch A hQ ν]
  have hQAQ : (Qᵀ * A * Q).IsSymm := by
    rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hA.eq, Matrix.mul_assoc]
  exact hQAQ.add (isSymm_one.smul ν)

/-- Strict positive definiteness of `Qᵀ * shiftedNystromSketch A Q ν` for PSD `A` and `0 < ν`. -/
theorem posDef_transpose_mul_shiftedNystromSketch [Finite k] [DecidableEq k] {A : Matrix n n ℝ}
    (hA : A.PosSemidef) {Q : Matrix n k ℝ} (hQ : Qᵀ * Q = 1) {ν : ℝ} (hν : 0 < ν) :
    (Qᵀ * shiftedNystromSketch A Q ν).PosDef := by
  cases nonempty_fintype k
  rw [transpose_mul_shiftedNystromSketch A hQ ν, add_comm]
  have hν1 : (ν • (1 : Matrix k k ℝ)).PosDef := by
    rw [show ν • (1 : Matrix k k ℝ) = diagonal (fun _ ↦ ν) by
      ext i j; by_cases h : i = j <;> simp [h]]
    exact PosDef.diagonal fun _ ↦ hν
  exact hν1.add_posSemidef (by
    simpa only [conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
      hA.conjTranspose_mul_mul_same Q)

end ShiftedNystromSketch

section ShiftedNystromCholeskySVD

/-- **Cholesky / triangular-solve Nyström identity**: for invertible `C` with
`Cᵀ * C = Qᵀ * shiftedNystromSketch A Q ν`, `F = shiftedNystromSketch A Q ν * C⁻¹` satisfies
`F * Fᵀ = psdNystromApprox (A + ν • 1) Q`. -/
theorem shiftedNystromSketch_mul_inv_gram {n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] (A : Matrix n n ℝ) (Q : Matrix n k ℝ) (ν : ℝ) {C : Matrix k k ℝ}
    (hC : IsUnit C) (hCC : Cᵀ * C = Qᵀ * shiftedNystromSketch A Q ν) :
    (shiftedNystromSketch A Q ν * C⁻¹) * (shiftedNystromSketch A Q ν * C⁻¹)ᵀ =
      psdNystromApprox (A + ν • 1) Q := by
  have hgram_unit : IsUnit (Cᵀ * C) := ((isUnit_transpose (A := C)).mpr hC).mul hC
  have hpinv : (Qᵀ * (A + ν • 1) * Q).pinv = C⁻¹ * (C⁻¹)ᵀ := by
    rw [show Qᵀ * (A + ν • 1) * Q = Cᵀ * C by
        rw [Matrix.mul_assoc, ← shiftedNystromSketch_eq_add_smul_mul, hCC],
      IsUnit.pinv_eq_inv hgram_unit, Matrix.mul_inv_rev, transpose_nonsing_inv]
  rw [psdNystromApprox_def, ← shiftedNystromSketch_eq_add_smul_mul, hpinv, transpose_mul]
  simp only [Matrix.mul_assoc]

/-- Unshifted (`ν = 0`) specialization `(A * Q * C⁻¹) * (A * Q * C⁻¹)ᵀ = psdNystromApprox A Q`. -/
theorem shiftedNystromSketch_zero_mul_inv_gram {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq k] (A : Matrix n n ℝ) (Q : Matrix n k ℝ) {C : Matrix k k ℝ}
    (hC : IsUnit C) (hCC : Cᵀ * C = Qᵀ * A * Q) :
    (A * Q * C⁻¹) * (A * Q * C⁻¹)ᵀ = psdNystromApprox A Q := by
  classical
  simpa only [shiftedNystromSketch_zero_shift, zero_smul, add_zero] using
    shiftedNystromSketch_mul_inv_gram A Q 0 hC
      (by simpa only [shiftedNystromSketch_zero_shift, Matrix.mul_assoc] using hCC)

/-- For thin SVD `F = U * diagonal σ * Vᵀ` with `Vᵀ * V = 1`,
`F * Fᵀ = U * diagonal (fun i ↦ σ i ^ 2) * Uᵀ`. -/
theorem svd_factor_mul_transpose_eq_diagonal_sq {n k r : Type*} [Fintype k] [Fintype r]
    [DecidableEq r] {F : Matrix n k ℝ} {U : Matrix n r ℝ} {σ : r → ℝ} {V : Matrix k r ℝ}
    (hF : F = U * diagonal σ * Vᵀ) (hV : Vᵀ * V = 1) :
    F * Fᵀ = U * diagonal (fun i ↦ σ i ^ 2) * Uᵀ := by
  rw [hF, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose]
  calc (U * diagonal σ * Vᵀ) * (V * (diagonal σ * Uᵀ))
      = U * diagonal σ * (Vᵀ * V) * diagonal σ * Uᵀ := by simp only [Matrix.mul_assoc]
    _ = U * (diagonal σ * diagonal σ) * Uᵀ := by
        rw [hV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = U * diagonal (fun i ↦ σ i ^ 2) * Uᵀ := by simp only [diagonal_mul_diagonal, sq]

/-- The **shift-removed Nyström eigenvalue vector** `θ_i = max 0 (σ_i ^ 2 - ν)`. -/
noncomputable def shiftedNystromEigenvalues {r : Type*} (σ : r → ℝ) (ν : ℝ) : r → ℝ :=
  fun i ↦ max 0 (σ i ^ 2 - ν)

/-- Definitional expansion of `shiftedNystromEigenvalues`. -/
theorem shiftedNystromEigenvalues_def {r : Type*} (σ : r → ℝ) (ν : ℝ) :
    shiftedNystromEigenvalues σ ν = fun i ↦ max 0 (σ i ^ 2 - ν) := by rfl

@[simp, grind =] theorem shiftedNystromEigenvalues_apply {r : Type*} (σ : r → ℝ) (ν : ℝ) (i : r) :
    shiftedNystromEigenvalues σ ν i = max 0 (σ i ^ 2 - ν) := by rfl

@[simp, grind =] theorem shiftedNystromEigenvalues_zero_shift {r : Type*} (σ : r → ℝ) :
    shiftedNystromEigenvalues σ 0 = fun i ↦ σ i ^ 2 :=
  funext fun _ ↦ by simp [sq_nonneg]

/-- Nonnegativity `0 ≤ shiftedNystromEigenvalues σ ν i`. -/
theorem shiftedNystromEigenvalues_nonneg {r : Type*} (σ : r → ℝ) (ν : ℝ) (i : r) :
    0 ≤ shiftedNystromEigenvalues σ ν i := le_max_left 0 _

/-- **Exact unshifted (`ν = 0`) Nyström SVD and eigenpair recovery**: when `IsUnit C`,
`Cᵀ * C = Qᵀ * A * Q`, and `A * Q * C⁻¹ = U * diagonal σ * Vᵀ` with `Uᵀ * U = 1` and `Vᵀ * V = 1`,
`U * diagonal (shiftedNystromEigenvalues σ 0) * Uᵀ = psdNystromApprox A Q` and
`psdNystromApprox A Q * U = U * diagonal (shiftedNystromEigenvalues σ 0)`. -/
theorem unshifted_nystrom_svd_approx_and_eigvecs {n k r : Type*} [Fintype n] [Fintype k]
    [DecidableEq k] [Fintype r] [DecidableEq r]
    (A : Matrix n n ℝ) (Q : Matrix n k ℝ) {C : Matrix k k ℝ}
    (hC : IsUnit C) (hCC : Cᵀ * C = Qᵀ * A * Q)
    {U : Matrix n r ℝ} {σ : r → ℝ} {V : Matrix k r ℝ}
    (hSVD : A * Q * C⁻¹ = U * diagonal σ * Vᵀ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) :
    U * diagonal (shiftedNystromEigenvalues σ 0) * Uᵀ = psdNystromApprox A Q ∧
      psdNystromApprox A Q * U = U * diagonal (shiftedNystromEigenvalues σ 0) := by
  have hrec : U * diagonal (shiftedNystromEigenvalues σ 0) * Uᵀ = psdNystromApprox A Q := by
    rw [shiftedNystromEigenvalues_zero_shift, ← svd_factor_mul_transpose_eq_diagonal_sq hSVD hV,
      shiftedNystromSketch_zero_mul_inv_gram A Q hC hCC]
  exact ⟨hrec, by rw [← hrec, Matrix.mul_assoc, hU, Matrix.mul_one]⟩

end ShiftedNystromCholeskySVD

/-! ### 3. Non-Vacuity and Sharpness Witness -/

section Witnesses

/-- **Concrete `2 × 2` SPD witness for `psdNystromApprox` and `psdNystromError`**:
with `A = diagonal ![4, 1]` and rank-`1` coordinate sketch `X = !![1; 0]`,
`psdNystromApprox A X = diagonal ![4, 0]`, `psdNystromError A X = diagonal ![0, 1]`,
`‖psdNystromError A X‖ = 1 = (toEuclideanLin A).singularValues 1`, and full-rank
`1 : Matrix (Fin 2) (Fin 2) ℝ` recovers `A` with zero error. -/
theorem exists_psdNystromApprox_witness_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (X : Matrix (Fin 2) (Fin 1) ℝ),
      A.PosDef ∧ psdNystromApprox A X = diagonal ![(4 : ℝ), 0] ∧
      psdNystromError A X = diagonal ![(0 : ℝ), 1] ∧ ‖psdNystromError A X‖ = 1 ∧
      (toEuclideanLin A).singularValues 1 = 1 ∧
      psdNystromApprox A (1 : Matrix (Fin 2) (Fin 2) ℝ) = A ∧
      psdNystromError A (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(4 : ℝ), 1]
  let X : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)], ![0]]
  have hApd : A.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hXAX : Xᵀ * A * X = Matrix.of ![![(4 : ℝ)]] := by
    ext i j; fin_cases i; fin_cases j; simp [A, X, Matrix.mul_apply, Fin.sum_univ_two]
  have h4_unit : IsUnit (Matrix.of ![![(4 : ℝ)]]) := by rw [isUnit_iff_isUnit_det]; simp
  have h4_inv : (Matrix.of ![![(4 : ℝ)]])⁻¹ = Matrix.of ![![(1 / 4 : ℝ)]] := by
    refine inv_eq_right_inv ?_; ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
  have happrox : psdNystromApprox A X = diagonal ![(4 : ℝ), 0] := by
    rw [psdNystromApprox_def, hXAX, IsUnit.pinv_eq_inv h4_unit, h4_inv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, X, Matrix.mul_apply, Fin.sum_univ_two]
  have herr : psdNystromError A X = diagonal ![(0 : ℝ), 1] := by
    rw [psdNystromError_def, happrox]; ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have herr_norm : ‖psdNystromError A X‖ = 1 := by
    rw [herr, l2_opNorm_diagonal]
    refine le_antisymm
      ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by fin_cases i <;> norm_num) ?_
    simpa using norm_le_pi_norm (![(0 : ℝ), 1] : Fin 2 → ℝ) 1
  have hA_sv : ∀ i : Fin 2, (toEuclideanLin A).singularValues i = (![(4 : ℝ), 1] : Fin 2 → ℝ) i :=
    singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary A _
      (fun i ↦ by fin_cases i <;> norm_num)
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢) 1 1 (by simp [A])
  have hσ1 : (toEuclideanLin A).singularValues 1 = 1 := by simpa using hA_sv ⟨1, by decide⟩
  have hinj1 : Function.Injective ((1 : Matrix (Fin 2) (Fin 2) ℝ).vecMul) :=
    vecMul_injective_iff_isUnit.mpr isUnit_one
  exact ⟨A, X, hApd, happrox, herr, herr_norm, hσ1,
    psdNystromApprox_eq_self_of_vecMul_injective hApd.posSemidef hinj1,
    psdNystromError_eq_zero_of_vecMul_injective hApd.posSemidef hinj1⟩

end Witnesses

end Papers.arxiv_2205_13355

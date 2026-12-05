module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenbin Li, Kangzhi Wang, Tingting Fan, "A
   stochastic gradient descent approach with partitioned-truncated singular value decomposition
   for large-scale inverse problems of magnetic modulus data", arXiv:2201.03964,
   https://arxiv.org/abs/2201.03964, DOI: https://doi.org/10.1088/1361-6420/ac6a03. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.TruncatedSVD
public import Papers.arxiv_2201_03964.ForwardModel

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Partitioned-Truncated Singular Value Decomposition for Mini-Batch Magnetic Gradient Evaluation

This module formalizes the partitioned-truncated singular value decomposition (PT-SVD)
preconditioning and mini-batch matrix-vector evaluation scheme for three-dimensional magnetic
modulus inversion:

1. **Discrete forward and gradient matrix operators** (`fullKernelMatrix`, `batchKernelMatrix`,
   `sensitivityWeight`, `tubeMaskMatrix`, `discreteForward`, `discreteGradientVec`): dipolar kernel
   discretization, mini-batch row submatrices, normalized modulus-residual weights, narrow-band
   diagonal masks, and equivalence between `d * K * D` and transposed matrix-vector products.
2. **Depth-layer column partitioning and depth-grid repair** (`layerIndexEquiv`, `layerGridPoint`,
   `layerKernelBlock`, `batchKernelLayerBlock`, `layerVec`, `layerMaskBlock`, `zLayerNaive`,
   `zLayerAscending`): `Fin nz × Fin mTilde ≃ Fin (nz * mTilde)` blocking, Euclidean norm
   Pythagoras across layers, disproof of `zLayerNaive` relative to `[-Z, 0]`, and monotonicity of
   `zLayerAscending` inside `[-Z, 0]`.
3. **Full rectangular SVD and bridge to `Matrix.truncSvdTol`** (`rectDiag`, `exists_matrix_svd`,
   `svdTruncCount`, `truncLeftFactors`, `truncDiag`, `truncRightFactors`, `truncQMatrix`):
   orthogonal SVD `A = U * rectDiag σ * Vᵀ`, orthonormal truncated factors, exact agreement
   `truncLeftFactors A εSvd * truncQMatrix A εSvd = A.truncSvdTol εSvd`, and spectral error bound
   `‖A - truncLeftFactors A εSvd * truncQMatrix A εSvd‖ ≤ max εSvd 0`.
4. **Mini-batch PT-SVD error bounds and binary column masking** (`ptSvdForward`,
   `ptSvdLayerGradientVec`, `ptSvdGradientVec`, `mul_indicatorDiagonal_eq_colMask`,
   `mul_indicatorDiagonal_mulVec_eq_sum_filter`): exact untruncated layer decompositions,
   row-sampled spectral norm bounds (`≤ ‖A‖` injective, `≤ √b * ‖A‖` general), `O(ε_svd √nz)`
   Euclidean forward and gradient bounds, exact column masking, and a 3D shallow-survey witness.

## Main declarations

* `fullKernelMatrix`, `batchKernelMatrix`, `sensitivityWeight`, `tubeMaskMatrix`,
  `discreteForward`, `discreteGradientVec`, `row_mul_mul_apply_eq_discreteGradientVec`.
* `layerIndexEquiv`, `layerGridPoint`, `layerKernelBlock`, `batchKernelLayerBlock`, `layerVec`,
  `layerMaskBlock`, `zLayerNaive`, `zLayerAscending`, `zLayerNaive_not_mem_depthInterval`,
  `exists_zLayerNaive_not_mem_depthInterval`, `zLayerAscending_mem_depthInterval`,
  `strictMono_zLayerAscending`.
* `rectDiag`, `exists_matrix_svd`, `svdTruncCount`, `truncLeftFactors`, `truncDiag`,
  `truncRightFactors`, `truncQMatrix`, `truncLeftFactors_transpose_mul_self`,
  `truncRightFactors_transpose_mul_self`, `truncLeftFactors_mul_truncQMatrix_eq_truncSvdTol`,
  `l2_opNorm_sub_truncLeftFactors_mul_truncQMatrix_le`.
* `discreteForward_eq_sum_layers`, `discreteGradientVec_eq_layers`,
  `l2_opNorm_batchKernelMatrix_le_of_injective`, `l2_opNorm_batchKernelMatrix_le`, `ptSvdForward`,
  `ptSvdLayerGradientVec`, `ptSvdGradientVec`, `l2_opNorm_batchKernelMatrix_sub_ptSvd_le`,
  `norm_discreteForward_sub_ptSvdForward_le_of_injective`,
  `norm_discreteForward_sub_ptSvdForward_le`,
  `norm_discreteGradientVec_sub_ptSvdGradientVec_le_of_injective`,
  `norm_discreteGradientVec_sub_ptSvdGradientVec_le`, `mul_indicatorDiagonal_eq_colMask`,
  `mul_indicatorDiagonal_mulVec_eq_sum_filter`.

## Source correspondence

* `\label{eqn31}`–`\label{eqn34}` (`paper.tex`, lines 258–276):
  `fullKernelMatrix`, `batchKernelMatrix`, `sensitivityWeight`, `tubeMaskMatrix`,
  `discreteForward`, `discreteGradientVec`, `row_mul_mul_apply_eq_discreteGradientVec`,
  `discreteGradientVec_fullKernelMatrix_apply`.
* `\label{eqn35}`–`\label{eqn36}` and depth ordering (`paper.tex`, lines 265, 281–288):
  `layerIndexEquiv`, `layerGridPoint`, `range_eq_iUnion_range_layerGridPoint`, `layerKernelBlock`,
  `layerKernelBlock_fullKernelMatrix`, `zLayerNaive`, `zLayerAscending`,
  `zLayerNaive_not_mem_depthInterval`, `exists_zLayerNaive_not_mem_depthInterval`,
  `zLayerAscending_mem_depthInterval`, `strictMono_zLayerAscending`.
* `\label{eqn37}`–`\label{eqn42}` (`paper.tex`, lines 290–321): `rectDiag`, `exists_matrix_svd`,
  `svdTruncCount`, `truncSingularValue`, `truncLeftFactors`, `truncDiag`, `truncRightFactors`,
  `truncQMatrix`, `truncLeftFactors_transpose_mul_self`, `truncRightFactors_transpose_mul_self`,
  `truncLeftFactors_mul_truncQMatrix_eq_svd`, `truncLeftFactors_mul_truncQMatrix_eq_truncSvdTol`,
  `l2_opNorm_sub_truncLeftFactors_mul_truncQMatrix_le`.
* `\label{eqn43}`–`\label{eqn48}` and column masking (`paper.tex`, lines 325–341):
  `batchKernelLayerBlock`, `layerVec`, `layerMaskBlock`, `discreteForward_eq_sum_layers`,
  `discreteGradientVec_eq_layers`, `l2_opNorm_batchKernelMatrix_le_of_injective`,
  `l2_opNorm_batchKernelMatrix_le`, `ptSvdForward`, `ptSvdLayerGradientVec`, `ptSvdGradientVec`,
  `l2_opNorm_batchKernelMatrix_sub_ptSvd_le_of_injective`,
  `l2_opNorm_batchKernelMatrix_sub_ptSvd_le`,
  `norm_discreteForward_sub_ptSvdForward_le_of_injective`,
  `norm_discreteForward_sub_ptSvdForward_le`,
  `norm_discreteGradientVec_sub_ptSvdGradientVec_le_of_injective`,
  `norm_discreteGradientVec_sub_ptSvdGradientVec_le`, `mul_indicatorDiagonal_eq_colMask`,
  `mul_indicatorDiagonal_mulVec_eq_sum_filter`.
-/

@[expose] public section

open Matrix Set
open scoped BigOperators Matrix RealInnerProductSpace

namespace Papers.arxiv_2201_03964

/-! ### 1. Discrete forward and stochastic gradient matrix operators -/

section DiscreteOperators

variable {M N P b : ℕ}

/-- Full `M × N` discrete dipolar magnetic kernel matrix for Cartesian component `s : Fin 3`. -/
noncomputable def fullKernelMatrix (b0Hat : EuclideanSpace ℝ (Fin 3))
    (r : Fin M → EuclideanSpace ℝ (Fin 3)) (rTilde : Fin N → EuclideanSpace ℝ (Fin 3))
    (s : Fin 3) : Matrix (Fin M) (Fin N) ℝ :=
  Matrix.of fun i j ↦ magneticKernel b0Hat (r i) (rTilde j) s

lemma fullKernelMatrix_def (b0Hat : EuclideanSpace ℝ (Fin 3))
    (r : Fin M → EuclideanSpace ℝ (Fin 3)) (rTilde : Fin N → EuclideanSpace ℝ (Fin 3))
    (s : Fin 3) : fullKernelMatrix b0Hat r rTilde s =
      Matrix.of fun i j ↦ magneticKernel b0Hat (r i) (rTilde j) s := rfl

@[simp, grind =] lemma fullKernelMatrix_apply (b0Hat : EuclideanSpace ℝ (Fin 3))
    (r : Fin M → EuclideanSpace ℝ (Fin 3)) (rTilde : Fin N → EuclideanSpace ℝ (Fin 3))
    (s : Fin 3) (i : Fin M) (j : Fin N) :
    fullKernelMatrix b0Hat r rTilde s i j = magneticKernel b0Hat (r i) (rTilde j) s := rfl

@[simp, grind =] lemma fullKernelMatrix_zero_left (r : Fin M → EuclideanSpace ℝ (Fin 3))
    (rTilde : Fin N → EuclideanSpace ℝ (Fin 3)) (s : Fin 3) : fullKernelMatrix 0 r rTilde s = 0 :=
  by ext i j; simp

/-- Entrywise cubic inverse-distance decay bound for `fullKernelMatrix`. -/
theorem abs_fullKernelMatrix_apply_le (b0Hat : EuclideanSpace ℝ (Fin 3))
    (r : Fin M → EuclideanSpace ℝ (Fin 3)) (rTilde : Fin N → EuclideanSpace ℝ (Fin 3))
    (s : Fin 3) (i : Fin M) (j : Fin N) :
    |fullKernelMatrix b0Hat r rTilde s i j| ≤ 2 * ‖b0Hat‖ * ‖r i - rTilde j‖⁻¹ ^ 3 := by
  rw [fullKernelMatrix_apply, ← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le (magneticKernel b0Hat (r i) (rTilde j)) s).trans
    (norm_magneticKernel_le b0Hat (r i) (rTilde j))

/-- Mini-batch row submatrix `K.submatrix batch id : Matrix (Fin b) (Fin N) ℝ`. -/
def batchKernelMatrix (K : Matrix (Fin M) (Fin N) ℝ) (batch : Fin b → Fin M) :
    Matrix (Fin b) (Fin N) ℝ := K.submatrix batch id

lemma batchKernelMatrix_def (K : Matrix (Fin M) (Fin N) ℝ) (batch : Fin b → Fin M) :
    batchKernelMatrix K batch = K.submatrix batch id := rfl

@[simp, grind =] lemma batchKernelMatrix_apply (K : Matrix (Fin M) (Fin N) ℝ)
    (batch : Fin b → Fin M) (i : Fin b) (j : Fin N) :
    batchKernelMatrix K batch i j = K (batch i) j := rfl

@[simp, grind =] lemma batchKernelMatrix_zero (batch : Fin b → Fin M) :
    batchKernelMatrix (0 : Matrix (Fin M) (Fin N) ℝ) batch = 0 := rfl

/-- Mini-batch row extraction `batchKernelMatrix` distributes over matrix subtraction. -/
lemma batchKernelMatrix_sub (A B : Matrix (Fin M) (Fin N) ℝ) (batch : Fin b → Fin M) :
    batchKernelMatrix (A - B) batch = batchKernelMatrix A batch - batchKernelMatrix B batch := rfl

/-- Right matrix multiplication commutes with mini-batch row extraction `batchKernelMatrix`. -/
theorem batchKernelMatrix_mul (A : Matrix (Fin M) (Fin P) ℝ) (B : Matrix (Fin P) (Fin N) ℝ)
    (batch : Fin b → Fin M) : batchKernelMatrix (A * B) batch = batchKernelMatrix A batch * B := by
  ext i j; simp [Matrix.mul_apply]

/-- Extracting mini-batch rows of `fullKernelMatrix` evaluates at `r ∘ batch`. -/
theorem batchKernelMatrix_fullKernelMatrix (b0Hat : EuclideanSpace ℝ (Fin 3))
    (r : Fin M → EuclideanSpace ℝ (Fin 3)) (rTilde : Fin N → EuclideanSpace ℝ (Fin 3))
    (s : Fin 3) (batch : Fin b → Fin M) :
    batchKernelMatrix (fullKernelMatrix b0Hat r rTilde s) batch =
      fullKernelMatrix b0Hat (r ∘ batch) rTilde s := rfl

/-- Sensitivity weight `(B i s / ‖B i‖) * (‖B i‖ - dStar i)` for component `s : Fin 3` and sensor
`i : Fin M` (vanishing when `B i = 0` by totalized real division). -/
noncomputable def sensitivityWeight (B : Fin M → EuclideanSpace ℝ (Fin 3)) (dStar : Fin M → ℝ)
    (s : Fin 3) (i : Fin M) : ℝ := (B i s / ‖B i‖) * (‖B i‖ - dStar i)

lemma sensitivityWeight_def (B : Fin M → EuclideanSpace ℝ (Fin 3)) (dStar : Fin M → ℝ)
    (s : Fin 3) (i : Fin M) : sensitivityWeight B dStar s i = (B i s / ‖B i‖) * (‖B i‖ - dStar i) :=
  rfl

/-- Expression of `sensitivityWeight` in terms of `magneticModulus (B i)`. -/
theorem sensitivityWeight_eq_magneticModulus (B : Fin M → EuclideanSpace ℝ (Fin 3))
    (dStar : Fin M → ℝ) (s : Fin 3) (i : Fin M) :
    sensitivityWeight B dStar s i =
      (B i s / magneticModulus (B i)) * (magneticModulus (B i) - dStar i) := by
  rw [sensitivityWeight_def, magneticModulus_def]

@[simp, grind =] lemma sensitivityWeight_of_eq_zero {B : Fin M → EuclideanSpace ℝ (Fin 3)}
    (dStar : Fin M → ℝ) (s : Fin 3) {i : Fin M} (hB : B i = 0) :
    sensitivityWeight B dStar s i = 0 := by simp [sensitivityWeight_def, hB]

@[simp, grind =] lemma sensitivityWeight_self_modulus (B : Fin M → EuclideanSpace ℝ (Fin 3))
    (s : Fin 3) (i : Fin M) : sensitivityWeight B (fun k ↦ ‖B k‖) s i = 0 := by
  simp [sensitivityWeight_def]

/-- Each component `sensitivityWeight B dStar s i` has magnitude at most `|‖B i‖ - dStar i|`. -/
theorem abs_sensitivityWeight_le (B : Fin M → EuclideanSpace ℝ (Fin 3)) (dStar : Fin M → ℝ)
    (s : Fin 3) (i : Fin M) : |sensitivityWeight B dStar s i| ≤ |‖B i‖ - dStar i| := by
  by_cases hB : B i = 0
  · simp [hB]
  · have hpos : 0 < ‖B i‖ := norm_pos_iff.mpr hB
    have hcoord : |B i s| ≤ ‖B i‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (B i) s
    rw [sensitivityWeight_def, abs_mul, abs_div, abs_of_pos hpos]
    exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hpos).mpr hcoord)

/-- Whenever `B i ≠ 0`, the sum of squared sensitivity weights across `s : Fin 3` equals
`(‖B i‖ - dStar i) ^ 2`. -/
theorem sum_sq_sensitivityWeight {B : Fin M → EuclideanSpace ℝ (Fin 3)} (dStar : Fin M → ℝ)
    {i : Fin M} (hB : B i ≠ 0) :
    ∑ s : Fin 3, (sensitivityWeight B dStar s i) ^ 2 = (‖B i‖ - dStar i) ^ 2 := by
  have hpos : 0 < ‖B i‖ := norm_pos_iff.mpr hB
  have hsq : ∑ s : Fin 3, (B i s) ^ 2 = ‖B i‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun s _ ↦ (sq_abs (B i s)).symm
  have hterm : ∀ s : Fin 3, (sensitivityWeight B dStar s i) ^ 2 =
      (B i s) ^ 2 * ((‖B i‖ - dStar i) ^ 2 / ‖B i‖ ^ 2) := fun s ↦ by
    rw [sensitivityWeight_def]; ring
  simp_rw [hterm, ← Finset.sum_mul, hsq]; field_simp [hpos.ne']

/-- Narrow-band indicator diagonal matrix `diag(χ_{{|φ| < ε}}(rTilde j))` on `Fin N`. -/
noncomputable def tubeMaskMatrix (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (ε : ℝ)
    (rTilde : Fin N → EuclideanSpace ℝ (Fin 3)) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun j ↦ if |φ (rTilde j)| < ε then 1 else 0

lemma tubeMaskMatrix_def (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (ε : ℝ)
    (rTilde : Fin N → EuclideanSpace ℝ (Fin 3)) :
    tubeMaskMatrix φ ε rTilde = Matrix.diagonal fun j ↦ if |φ (rTilde j)| < ε then 1 else 0 := rfl

lemma tubeMaskMatrix_apply_ne (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (ε : ℝ)
    (rTilde : Fin N → EuclideanSpace ℝ (Fin 3)) {i j : Fin N} (hij : i ≠ j) :
    tubeMaskMatrix φ ε rTilde i j = 0 := diagonal_apply_ne _ hij

@[simp, grind =] lemma tubeMaskMatrix_transpose (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (ε : ℝ)
    (rTilde : Fin N → EuclideanSpace ℝ (Fin 3)) :
    (tubeMaskMatrix φ ε rTilde)ᵀ = tubeMaskMatrix φ ε rTilde := by
  rw [tubeMaskMatrix_def, diagonal_transpose]

@[simp, grind =] lemma tubeMaskMatrix_mul_self (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (ε : ℝ)
    (rTilde : Fin N → EuclideanSpace ℝ (Fin 3)) :
    tubeMaskMatrix φ ε rTilde * tubeMaskMatrix φ ε rTilde = tubeMaskMatrix φ ε rTilde := by
  rw [tubeMaskMatrix_def, diagonal_mul_diagonal]; congr 1; funext j; split_ifs <;> ring

/-- For nonpositive bandwidth `ε ≤ 0`, `tubeMaskMatrix φ ε rTilde = 0`. -/
theorem tubeMaskMatrix_of_nonpos (φ : EuclideanSpace ℝ (Fin 3) → ℝ) {ε : ℝ} (hε : ε ≤ 0)
    (rTilde : Fin N → EuclideanSpace ℝ (Fin 3)) : tubeMaskMatrix φ ε rTilde = 0 := by
  ext i j; rw [tubeMaskMatrix_def, diagonal_apply]
  split_ifs with hij hlt
  · exact absurd (lt_of_lt_of_le hlt hε) (not_lt_of_ge (abs_nonneg _))
  · rfl
  · rfl

open scoped Matrix.Norms.L2Operator in
/-- `tubeMaskMatrix` is a spectral contraction: `‖tubeMaskMatrix φ ε rTilde‖ ≤ 1`. -/
theorem l2_opNorm_tubeMaskMatrix_le (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (ε : ℝ)
    (rTilde : Fin N → EuclideanSpace ℝ (Fin 3)) : ‖tubeMaskMatrix φ ε rTilde‖ ≤ 1 := by
  rw [tubeMaskMatrix_def, l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ ?_
  split_ifs <;> simp

/-- Discrete mini-batch magnetic forward evaluation `KBatch *ᵥ κVec : Fin b → ℝ`. -/
def discreteForward (KBatch : Matrix (Fin b) (Fin N) ℝ) (κVec : Fin N → ℝ) : Fin b → ℝ :=
  KBatch *ᵥ κVec

lemma discreteForward_def (KBatch : Matrix (Fin b) (Fin N) ℝ) (κVec : Fin N → ℝ) :
    discreteForward KBatch κVec = KBatch *ᵥ κVec := rfl

@[simp, grind =] lemma discreteForward_zero_left (κVec : Fin N → ℝ) :
    discreteForward (0 : Matrix (Fin b) (Fin N) ℝ) κVec = 0 := by simp [discreteForward_def]

@[simp, grind =] lemma discreteForward_zero_right (KBatch : Matrix (Fin b) (Fin N) ℝ) :
    discreteForward KBatch 0 = 0 := by simp [discreteForward_def]

/-- Discrete mini-batch stochastic gradient vector `Dᵀ *ᵥ (KBatchᵀ *ᵥ dBatch) : Fin N → ℝ`. -/
def discreteGradientVec (dBatch : Fin b → ℝ) (KBatch : Matrix (Fin b) (Fin N) ℝ)
    (D : Matrix (Fin N) (Fin N) ℝ) : Fin N → ℝ := Dᵀ *ᵥ (KBatchᵀ *ᵥ dBatch)

lemma discreteGradientVec_def (dBatch : Fin b → ℝ) (KBatch : Matrix (Fin b) (Fin N) ℝ)
    (D : Matrix (Fin N) (Fin N) ℝ) :
    discreteGradientVec dBatch KBatch D = Dᵀ *ᵥ (KBatchᵀ *ᵥ dBatch) := rfl

@[simp, grind =] lemma discreteGradientVec_zero_left (KBatch : Matrix (Fin b) (Fin N) ℝ)
    (D : Matrix (Fin N) (Fin N) ℝ) : discreteGradientVec 0 KBatch D = 0 := by
  simp [discreteGradientVec_def]

private lemma row_mul_mul_apply_eq_transpose_mulVec (dBatch : Fin b → ℝ)
    (A : Matrix (Fin b) (Fin P) ℝ) (B : Matrix (Fin P) (Fin N) ℝ) (j : Fin N) :
    (Matrix.of (fun _ : Fin 1 ↦ dBatch) * A * B) 0 j = (Bᵀ *ᵥ (Aᵀ *ᵥ dBatch)) j := by
  simp only [Matrix.mul_apply, Matrix.of_apply, mulVec, dotProduct, transpose_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_comm (B k j)]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Exact entrywise agreement between the `1 × N` row-matrix product
`Matrix.of (fun _ : Fin 1 ↦ dBatch) * KBatch * D` and `discreteGradientVec dBatch KBatch D`. -/
theorem row_mul_mul_apply_eq_discreteGradientVec (dBatch : Fin b → ℝ)
    (KBatch : Matrix (Fin b) (Fin N) ℝ) (D : Matrix (Fin N) (Fin N) ℝ) (j : Fin N) :
    (Matrix.of (fun _ : Fin 1 ↦ dBatch) * KBatch * D) 0 j =
      discreteGradientVec dBatch KBatch D j :=
  row_mul_mul_apply_eq_transpose_mulVec dBatch KBatch D j

/-- Coordinate expansion of `discreteGradientVec` for `batchKernelMatrix (fullKernelMatrix ...)`
and `tubeMaskMatrix`, recovering the masked mini-batch sum over `i : Fin b`. -/
theorem discreteGradientVec_fullKernelMatrix_apply
    (B : Fin M → EuclideanSpace ℝ (Fin 3)) (dStar : Fin M → ℝ)
    (b0Hat : EuclideanSpace ℝ (Fin 3)) (r : Fin M → EuclideanSpace ℝ (Fin 3))
    (rTilde : Fin N → EuclideanSpace ℝ (Fin 3)) (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (ε : ℝ)
    (batch : Fin b → Fin M) (s : Fin 3) (j : Fin N) :
    discreteGradientVec (fun i ↦ sensitivityWeight B dStar s (batch i))
        (batchKernelMatrix (fullKernelMatrix b0Hat r rTilde s) batch)
        (tubeMaskMatrix φ ε rTilde) j =
      (if |φ (rTilde j)| < ε then 1 else 0) *
        ∑ i : Fin b, sensitivityWeight B dStar s (batch i) *
          magneticKernel b0Hat (r (batch i)) (rTilde j) s := by
  rw [discreteGradientVec_def, tubeMaskMatrix_transpose, tubeMaskMatrix_def, mulVec_diagonal]
  congr 1; simp only [mulVec, dotProduct, transpose_apply, batchKernelMatrix_apply,
    fullKernelMatrix_apply]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

end DiscreteOperators

/-! ### 2. Depth-layer column partitioning and ascending depth-grid repair -/

section DepthLayerPartition

variable {M nz mTilde b : ℕ}

/-- Canonical depth-layer index bijection `Fin nz × Fin mTilde ≃ Fin (nz * mTilde)`. -/
def layerIndexEquiv (nz mTilde : ℕ) : Fin nz × Fin mTilde ≃ Fin (nz * mTilde) := finProdFinEquiv

lemma layerIndexEquiv_def (nz mTilde : ℕ) : layerIndexEquiv nz mTilde = finProdFinEquiv := rfl

@[simp, grind =] lemma val_layerIndexEquiv_apply (nz mTilde : ℕ) (h : Fin nz) (j : Fin mTilde) :
    (layerIndexEquiv nz mTilde (h, j) : ℕ) = j + mTilde * h := rfl

/-- Horizontal grid-point slice `rTilde (layerIndexEquiv nz mTilde (h, j))` in depth layer `h`. -/
def layerGridPoint (rTilde : Fin (nz * mTilde) → EuclideanSpace ℝ (Fin 3))
    (h : Fin nz) (j : Fin mTilde) : EuclideanSpace ℝ (Fin 3) :=
  rTilde (layerIndexEquiv nz mTilde (h, j))

lemma layerGridPoint_def (rTilde : Fin (nz * mTilde) → EuclideanSpace ℝ (Fin 3))
    (h : Fin nz) (j : Fin mTilde) :
    layerGridPoint rTilde h j = rTilde (layerIndexEquiv nz mTilde (h, j)) := rfl

/-- Set-theoretic partition of the `nz * mTilde` grid points into `nz` depth-layer slices. -/
theorem range_eq_iUnion_range_layerGridPoint
    (rTilde : Fin (nz * mTilde) → EuclideanSpace ℝ (Fin 3)) :
    Set.range rTilde = ⋃ h : Fin nz, Set.range (layerGridPoint rTilde h) := by
  ext x; simp only [Set.mem_range, Set.mem_iUnion, layerGridPoint_def]
  exact ⟨fun ⟨idx, hidx⟩ ↦ let ⟨⟨h, j⟩, hp⟩ := (layerIndexEquiv nz mTilde).surjective idx
    ⟨h, j, hp ▸ hidx⟩, fun ⟨h, j, hxj⟩ ↦ ⟨layerIndexEquiv nz mTilde (h, j), hxj⟩⟩

/-- Column block `K_s^h : Matrix (Fin M) (Fin mTilde) ℝ` of `K` on depth layer `h : Fin nz`. -/
def layerKernelBlock (K : Matrix (Fin M) (Fin (nz * mTilde)) ℝ) (h : Fin nz) :
    Matrix (Fin M) (Fin mTilde) ℝ := K.submatrix id fun j ↦ layerIndexEquiv nz mTilde (h, j)

lemma layerKernelBlock_def (K : Matrix (Fin M) (Fin (nz * mTilde)) ℝ) (h : Fin nz) :
    layerKernelBlock K h = K.submatrix id fun j ↦ layerIndexEquiv nz mTilde (h, j) := rfl

@[simp, grind =] lemma layerKernelBlock_apply (K : Matrix (Fin M) (Fin (nz * mTilde)) ℝ)
    (h : Fin nz) (i : Fin M) (j : Fin mTilde) :
    layerKernelBlock K h i j = K i (layerIndexEquiv nz mTilde (h, j)) := rfl

/-- The `h`-th depth-layer column block of `fullKernelMatrix` evaluates at `layerGridPoint`. -/
theorem layerKernelBlock_fullKernelMatrix (b0Hat : EuclideanSpace ℝ (Fin 3))
    (r : Fin M → EuclideanSpace ℝ (Fin 3))
    (rTilde : Fin (nz * mTilde) → EuclideanSpace ℝ (Fin 3)) (s : Fin 3) (h : Fin nz) :
    layerKernelBlock (fullKernelMatrix b0Hat r rTilde s) h =
      fullKernelMatrix b0Hat r (layerGridPoint rTilde h) s := rfl

/-- Mini-batch depth-layer submatrix `K_s^{h, S_k} : Matrix (Fin b) (Fin mTilde) ℝ`. -/
def batchKernelLayerBlock (K : Matrix (Fin M) (Fin (nz * mTilde)) ℝ) (batch : Fin b → Fin M)
    (h : Fin nz) : Matrix (Fin b) (Fin mTilde) ℝ := batchKernelMatrix (layerKernelBlock K h) batch

lemma batchKernelLayerBlock_def (K : Matrix (Fin M) (Fin (nz * mTilde)) ℝ) (batch : Fin b → Fin M)
    (h : Fin nz) :
    batchKernelLayerBlock K batch h = batchKernelMatrix (layerKernelBlock K h) batch := rfl

@[simp, grind =] lemma batchKernelLayerBlock_apply (K : Matrix (Fin M) (Fin (nz * mTilde)) ℝ)
    (batch : Fin b → Fin M) (h : Fin nz) (i : Fin b) (j : Fin mTilde) :
    batchKernelLayerBlock K batch h i j = K (batch i) (layerIndexEquiv nz mTilde (h, j)) := rfl

/-- Mini-batch row sampling commutes with depth-layer column partitioning. -/
theorem batchKernelLayerBlock_eq_layerKernelBlock_batch (K : Matrix (Fin M) (Fin (nz * mTilde)) ℝ)
    (batch : Fin b → Fin M) (h : Fin nz) :
    batchKernelLayerBlock K batch h = layerKernelBlock (batchKernelMatrix K batch) h := rfl

/-- Restriction `κ_h : Fin mTilde → ℝ` of a grid vector `κVec` to depth layer `h : Fin nz`. -/
def layerVec (κVec : Fin (nz * mTilde) → ℝ) (h : Fin nz) : Fin mTilde → ℝ :=
  fun j ↦ κVec (layerIndexEquiv nz mTilde (h, j))

lemma layerVec_def (κVec : Fin (nz * mTilde) → ℝ) (h : Fin nz) :
    layerVec κVec h = fun j ↦ κVec (layerIndexEquiv nz mTilde (h, j)) := rfl

@[simp, grind =] lemma layerVec_apply (κVec : Fin (nz * mTilde) → ℝ) (h : Fin nz) (j : Fin mTilde) :
    layerVec κVec h j = κVec (layerIndexEquiv nz mTilde (h, j)) := rfl

@[simp, grind =] lemma layerVec_zero (h : Fin nz) :
    layerVec (0 : Fin (nz * mTilde) → ℝ) h = 0 := rfl

/-- Pythagorean decomposition of the squared Euclidean norm across the `nz` depth layers. -/
theorem norm_toLp_sq_eq_sum_layerVec (v : Fin (nz * mTilde) → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = ∑ h : Fin nz, ‖WithLp.toLp 2 (layerVec v h)‖ ^ 2 := by
  simp_rw [EuclideanSpace.norm_sq_eq]
  rw [← (layerIndexEquiv nz mTilde).sum_comp (fun idx ↦ ‖(WithLp.toLp 2 v) idx‖ ^ 2),
    Fintype.sum_prod_type]
  rfl

/-- Principal diagonal block `D_h : Matrix (Fin mTilde) (Fin mTilde) ℝ` on depth layer `h`. -/
def layerMaskBlock (D : Matrix (Fin (nz * mTilde)) (Fin (nz * mTilde)) ℝ) (h : Fin nz) :
    Matrix (Fin mTilde) (Fin mTilde) ℝ :=
  D.submatrix (fun j ↦ layerIndexEquiv nz mTilde (h, j))
    (fun j ↦ layerIndexEquiv nz mTilde (h, j))

lemma layerMaskBlock_def (D : Matrix (Fin (nz * mTilde)) (Fin (nz * mTilde)) ℝ) (h : Fin nz) :
    layerMaskBlock D h = D.submatrix (fun j ↦ layerIndexEquiv nz mTilde (h, j))
      (fun j ↦ layerIndexEquiv nz mTilde (h, j)) := rfl

@[simp, grind =] lemma layerMaskBlock_apply (D : Matrix (Fin (nz * mTilde)) (Fin (nz * mTilde)) ℝ)
    (h : Fin nz) (i j : Fin mTilde) : layerMaskBlock D h i j =
      D (layerIndexEquiv nz mTilde (h, i)) (layerIndexEquiv nz mTilde (h, j)) := rfl

/-- On `Matrix.diagonal w`, `layerMaskBlock` extracts `Matrix.diagonal (layerVec w h)`. -/
theorem layerMaskBlock_diagonal (w : Fin (nz * mTilde) → ℝ) (h : Fin nz) :
    layerMaskBlock (Matrix.diagonal w) h = Matrix.diagonal (layerVec w h) := by
  ext i j; rw [layerMaskBlock_apply, diagonal_apply, diagonal_apply, layerVec_apply]
  have hinj : layerIndexEquiv nz mTilde (h, i) = layerIndexEquiv nz mTilde (h, j) ↔ i = j := by
    simp [(layerIndexEquiv nz mTilde).apply_eq_iff_eq]
  by_cases hij : i = j <;> simp [hij, hinj]

/-- The `h`-th diagonal block of `tubeMaskMatrix` restricts to `layerGridPoint rTilde h`. -/
theorem layerMaskBlock_tubeMaskMatrix (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (ε : ℝ)
    (rTilde : Fin (nz * mTilde) → EuclideanSpace ℝ (Fin 3)) (h : Fin nz) :
    layerMaskBlock (tubeMaskMatrix φ ε rTilde) h =
      tubeMaskMatrix φ ε (layerGridPoint rTilde h) := by
  rw [tubeMaskMatrix_def, layerMaskBlock_diagonal]; rfl

open scoped Matrix.Norms.L2Operator in
/-- Every depth-layer block of `tubeMaskMatrix` has `L²` operator norm at most `1`. -/
theorem l2_opNorm_layerMaskBlock_tubeMaskMatrix_le (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (ε : ℝ)
    (rTilde : Fin (nz * mTilde) → EuclideanSpace ℝ (Fin 3)) (h : Fin nz) :
    ‖layerMaskBlock (tubeMaskMatrix φ ε rTilde) h‖ ≤ 1 := by
  rw [layerMaskBlock_tubeMaskMatrix]; exact l2_opNorm_tubeMaskMatrix_le φ ε _

/-- Unshifted depth-layer coordinate `(h : ℝ) * (Z / ((nz : ℝ) - 1))` starting at `0`. -/
noncomputable def zLayerNaive (Z : ℝ) (nz : ℕ) (h : Fin nz) : ℝ :=
  (h : ℝ) * (Z / ((nz : ℝ) - 1))

lemma zLayerNaive_def (Z : ℝ) (nz : ℕ) (h : Fin nz) :
    zLayerNaive Z nz h = (h : ℝ) * (Z / ((nz : ℝ) - 1)) := rfl

/-- Repaired ascending subsurface depth coordinate `-Z + (h : ℝ) * (Z / (nz - 1))` in `[-Z, 0]`. -/
noncomputable def zLayerAscending (Z : ℝ) (nz : ℕ) (h : Fin nz) : ℝ :=
  -Z + (h : ℝ) * (Z / ((nz : ℝ) - 1))

lemma zLayerAscending_def (Z : ℝ) (nz : ℕ) (h : Fin nz) :
    zLayerAscending Z nz h = -Z + (h : ℝ) * (Z / ((nz : ℝ) - 1)) := rfl

/-- Whenever `0 < Z`, `2 ≤ nz`, and `1 ≤ h.1`, the unshifted coordinate `zLayerNaive Z nz h` is
strictly positive and hence lies outside `Set.Icc (-Z) 0`. -/
theorem zLayerNaive_not_mem_depthInterval {Z : ℝ} {h : Fin nz}
    (hZ : 0 < Z) (hnz : 2 ≤ nz) (hh : 1 ≤ h.1) : zLayerNaive Z nz h ∉ Set.Icc (-Z) 0 := by
  have h2 : (2 : ℝ) ≤ (nz : ℝ) := by exact_mod_cast hnz
  have h1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hpos : 0 < zLayerNaive Z nz h := mul_pos (by linarith) (div_pos hZ (by linarith))
  exact fun hmem ↦ by linarith [hmem.2]

/-- Existential counterexample refuting `∀ h : Fin nz, zLayerNaive Z nz h ∈ Set.Icc (-Z) 0` for
every `0 < Z` and `2 ≤ nz`. -/
theorem exists_zLayerNaive_not_mem_depthInterval {Z : ℝ} (hZ : 0 < Z) (hnz : 2 ≤ nz) :
    ∃ h : Fin nz, 1 ≤ h.1 ∧ zLayerNaive Z nz h ∉ Set.Icc (-Z) 0 :=
  ⟨⟨1, by omega⟩, le_rfl, zLayerNaive_not_mem_depthInterval hZ hnz le_rfl⟩

/-- For `0 ≤ Z` and `2 ≤ nz`, `zLayerAscending Z nz h` lies in `Set.Icc (-Z) 0`. -/
theorem zLayerAscending_mem_depthInterval {Z : ℝ} (hZ : 0 ≤ Z) (hnz : 2 ≤ nz) (h : Fin nz) :
    zLayerAscending Z nz h ∈ Set.Icc (-Z) 0 := by
  have h2 : (2 : ℝ) ≤ (nz : ℝ) := by exact_mod_cast hnz
  have hden : 0 < (nz : ℝ) - 1 := by linarith
  have hh_le : (h : ℝ) ≤ (nz : ℝ) - 1 := by
    have hcast : ((h : ℕ) : ℝ) + 1 ≤ (nz : ℝ) := by exact_mod_cast h.isLt
    linarith
  rw [zLayerAscending_def, Set.mem_Icc]
  refine ⟨by linarith [mul_nonneg (Nat.cast_nonneg h.1) (div_nonneg hZ hden.le)], ?_⟩
  linarith [(mul_le_mul_of_nonneg_right hh_le (div_nonneg hZ hden.le)).trans_eq
    (mul_div_cancel₀ Z hden.ne')]

/-- For `0 < Z` and `2 ≤ nz`, `zLayerAscending Z nz : Fin nz → ℝ` is strictly increasing. -/
theorem strictMono_zLayerAscending {Z : ℝ} (hZ : 0 < Z) (hnz : 2 ≤ nz) :
    StrictMono (zLayerAscending Z nz) := by
  have h2 : (2 : ℝ) ≤ (nz : ℝ) := by exact_mod_cast hnz
  have hden : 0 < (nz : ℝ) - 1 := by linarith
  intro h₁ h₂ hlt; rw [zLayerAscending_def, zLayerAscending_def]
  linarith [mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hlt) (div_pos hZ hden)]

end DepthLayerPartition

/-! ### 3. Full rectangular SVD and intrinsic bridge to `Matrix.truncSvdTol` -/

section RectangularSVD

variable {M mTilde : ℕ}

/-- Rectangular `m × n` diagonal matrix placing `σ : Fin (min m n) → ℝ` on `i.1 = j.1`. -/
def rectDiag (m n : ℕ) (σ : Fin (min m n) → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun (i : Fin m) (j : Fin n) ↦ if h : i.1 = j.1 then σ ⟨i.1, lt_min i.2 (h ▸ j.2)⟩ else 0

lemma rectDiag_def (m n : ℕ) (σ : Fin (min m n) → ℝ) :
    rectDiag m n σ = Matrix.of fun (i : Fin m) (j : Fin n) ↦
      if h : i.1 = j.1 then σ ⟨i.1, lt_min i.2 (h ▸ j.2)⟩ else 0 := rfl

@[simp, grind =] lemma rectDiag_apply (m n : ℕ) (σ : Fin (min m n) → ℝ) (i : Fin m) (j : Fin n) :
    rectDiag m n σ i j = if h : i.1 = j.1 then σ ⟨i.1, lt_min i.2 (h ▸ j.2)⟩ else 0 := rfl

@[simp, grind =] lemma rectDiag_zero (m n : ℕ) : rectDiag m n 0 = 0 := by ext i j; simp

lemma rectDiag_apply_of_eq {m n : ℕ} (σ : Fin (min m n) → ℝ) {i : Fin m} {j : Fin n}
    (h : i.1 = j.1) : rectDiag m n σ i j = σ ⟨i.1, lt_min i.2 (h ▸ j.2)⟩ := by simp [h]

lemma rectDiag_apply_of_ne {m n : ℕ} (σ : Fin (min m n) → ℝ) {i : Fin m} {j : Fin n}
    (h : i.1 ≠ j.1) : rectDiag m n σ i j = 0 := by simp [h]

private lemma mul_rectDiag_mul_transpose_eq_compact {m n : ℕ} (U : Matrix (Fin m) (Fin m) ℝ)
    (V : Matrix (Fin n) (Fin n) ℝ) (σ : Fin (min m n) → ℝ) :
    U * rectDiag m n σ * Vᵀ =
      U.submatrix id (Fin.castLE (min_le_left m n)) * Matrix.diagonal σ *
        (V.submatrix id (Fin.castLE (min_le_right m n)))ᵀ := by
  have hlhs_step : U * rectDiag m n σ = Matrix.of fun (r : Fin m) (j : Fin n) ↦
      if hj : j.1 < m then U r ⟨j.1, hj⟩ * σ ⟨j.1, lt_min hj j.2⟩ else 0 := by
    ext r j; rw [Matrix.mul_apply, Matrix.of_apply]
    split_ifs with hj
    · rw [Finset.sum_eq_single ⟨j.1, hj⟩
        (fun i _ hi ↦ by rw [rectDiag_apply_of_ne σ (fun h ↦ hi (Fin.ext h)), mul_zero]) (by simp),
        rectDiag_apply_of_eq σ (i := ⟨j.1, hj⟩) (j := j) rfl]
    · exact Finset.sum_eq_zero fun i _ ↦ by
        rw [rectDiag_apply_of_ne σ (fun h ↦ hj (h ▸ i.2)), mul_zero]
  have hrhs_step : U.submatrix id (Fin.castLE (min_le_left m n)) * Matrix.diagonal σ =
      Matrix.of fun (r : Fin m) (k : Fin (min m n)) ↦
        U r (Fin.castLE (min_le_left m n) k) * σ k := by ext r k; simp [Matrix.mul_diagonal]
  rw [hlhs_step, hrhs_step]; ext r c
  simp only [Matrix.mul_apply, Matrix.of_apply, transpose_apply, submatrix_apply, id_eq,
    dite_mul, zero_mul]
  let emb : Fin (min m n) ↪ Fin n := ⟨Fin.castLE (min_le_right m n), Fin.castLE_injective _⟩
  have hsub : ∑ k : Fin (min m n),
      U r (Fin.castLE (min_le_left m n) k) * σ k * V c (Fin.castLE (min_le_right m n) k) =
      ∑ j ∈ Finset.univ.map emb,
        (if hj : j.1 < m then U r ⟨j.1, hj⟩ * σ ⟨j.1, lt_min hj j.2⟩ * V c j else 0) := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [emb]
    split_ifs with hk
    · rfl
    · exact False.elim (hk (k.2.trans_le (min_le_left m n)))
  rw [hsub]; symm
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not ↦ ?_
  by_cases hj : j.1 < m
  · exact False.elim (hj_not (Finset.mem_map.mpr ⟨⟨j.1, lt_min hj j.2⟩, Finset.mem_univ _,
      Fin.ext rfl⟩))
  · simp [hj]

/-- **Full rectangular singular value decomposition.** Every `A : Matrix (Fin M) (Fin mTilde) ℝ`
admits orthogonal `U`, `V` and nonnegative antitone `σ` matching
`(Matrix.toEuclideanLin A).singularValues` such that `A = U * rectDiag M mTilde σ * Vᵀ`. -/
theorem exists_matrix_svd (A : Matrix (Fin M) (Fin mTilde) ℝ) :
    ∃ (U : Matrix (Fin M) (Fin M) ℝ) (V : Matrix (Fin mTilde) (Fin mTilde) ℝ)
      (σ : Fin (min M mTilde) → ℝ),
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ Vᵀ * V = 1 ∧ V * Vᵀ = 1 ∧
      (∀ i, 0 ≤ σ i) ∧ Antitone σ ∧
      (∀ i, σ i = (Matrix.toEuclideanLin A).singularValues i) ∧
      A = U * rectDiag M mTilde σ * Vᵀ := by
  let L := Matrix.toEuclideanLin A
  have hmTilde : Module.finrank ℝ (EuclideanSpace ℝ (Fin mTilde)) = mTilde :=
    finrank_euclideanSpace_fin
  have hM : Module.finrank ℝ (EuclideanSpace ℝ (Fin M)) = M := finrank_euclideanSpace_fin
  obtain ⟨w₀, hw₀⟩ := L.exists_orthonormalBasis_apply_eq_leftSingularVector
  let v := L.rightSingularBasis.reindex (finCongr hmTilde)
  let w := w₀.reindex (finCongr hM)
  let U : Matrix (Fin M) (Fin M) ℝ := Matrix.of fun r i ↦ (w i) r
  let V : Matrix (Fin mTilde) (Fin mTilde) ℝ := Matrix.of fun c j ↦ (v j) c
  let σ : Fin (min M mTilde) → ℝ := fun k ↦ L.singularValues k
  have horth_mat : ∀ {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))),
      (Matrix.of fun r i ↦ (b i) r)ᵀ * (Matrix.of fun r i ↦ (b i) r) = 1 := fun b ↦ by
    ext i₁ i₂
    rw [Matrix.mul_apply, Matrix.one_apply, ← orthonormal_iff_ite.mp b.orthonormal i₁ i₂,
      PiLp.inner_apply]
    exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
  have hUtU : Uᵀ * U = 1 := horth_mat w
  have hVtV : Vᵀ * V = 1 := horth_mat v
  have hAV : A * V = U * rectDiag M mTilde σ := by
    ext r j
    have hv_eq : (A * V) r j = (L (v j)) r := by
      simp [V, L, Matrix.toEuclideanLin, Matrix.mul_apply, mulVec, dotProduct]
    have hLv : L (v j) = L.singularValues j.1 • L.leftSingularVector ((finCongr hmTilde).symm j) :=
      by simpa [v] using L.apply_rightSingularBasis ((finCongr hmTilde).symm j)
    rw [hv_eq, hLv, Matrix.mul_apply]
    by_cases hj : j.1 < M
    · rw [Finset.sum_eq_single ⟨j.1, hj⟩
        (fun i _ hi ↦ by rw [rectDiag_apply_of_ne σ (fun h ↦ hi (Fin.ext h)), mul_zero]) (by simp),
        rectDiag_apply_of_eq σ (i := ⟨j.1, hj⟩) (j := j) rfl]
      rcases eq_or_ne (L.singularValues j.1) 0 with hσ0 | hσ0
      · simp [σ, hσ0]
      · have hw_eq : w ⟨j.1, hj⟩ = L.leftSingularVector ((finCongr hmTilde).symm j) := by
          simpa [w] using hw₀ ((finCongr hmTilde).symm j) ((finCongr hM).symm ⟨j.1, hj⟩) rfl hσ0
        rw [← hw_eq]; dsimp [U, σ]; exact mul_comm _ _
    · rw [L.singularValues_of_finrank_le_right (hM.symm ▸ not_lt.mp hj), zero_smul, PiLp.zero_apply]
      exact (Finset.sum_eq_zero fun i _ ↦ by
        rw [rectDiag_apply_of_ne σ (fun h ↦ hj (h ▸ i.2)), mul_zero]).symm
  refine ⟨U, V, σ, hUtU, mul_eq_one_comm.mp hUtU, hVtV, mul_eq_one_comm.mp hVtV,
    fun i ↦ L.singularValues_nonneg i, fun i j hij ↦ L.singularValues_antitone hij,
    fun _ ↦ rfl, ?_⟩
  rw [← hAV, Matrix.mul_assoc, mul_eq_one_comm.mp hVtV, Matrix.mul_one]

/-- Ordered singular-value tuple `i ↦ (Matrix.toEuclideanLin A).singularValues i`. -/
noncomputable def svdSigma (A : Matrix (Fin M) (Fin mTilde) ℝ) (i : Fin (min M mTilde)) : ℝ :=
  (Matrix.toEuclideanLin A).singularValues i

lemma svdSigma_def (A : Matrix (Fin M) (Fin mTilde) ℝ) (i : Fin (min M mTilde)) :
    svdSigma A i = (Matrix.toEuclideanLin A).singularValues i := rfl

@[simp, grind =] lemma svdSigma_zero (i : Fin (min M mTilde)) :
    svdSigma (0 : Matrix (Fin M) (Fin mTilde) ℝ) i = 0 := by simp [svdSigma_def]

/-- Every singular value `svdSigma A i` of `A` is nonnegative. -/
lemma svdSigma_nonneg (A : Matrix (Fin M) (Fin mTilde) ℝ) (i : Fin (min M mTilde)) :
    0 ≤ svdSigma A i := (Matrix.toEuclideanLin A).singularValues_nonneg i

/-- The singular-value tuple `svdSigma A` is antitone on `Fin (min M mTilde)`. -/
lemma antitone_svdSigma (A : Matrix (Fin M) (Fin mTilde) ℝ) : Antitone (svdSigma A) :=
  fun _ _ hij ↦ (Matrix.toEuclideanLin A).singularValues_antitone hij

/-- Canonical orthogonal left singular matrix `U` chosen from `exists_matrix_svd A`. -/
noncomputable def svdU (A : Matrix (Fin M) (Fin mTilde) ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  (exists_matrix_svd A).choose

/-- Canonical orthogonal right singular matrix `V` chosen from `exists_matrix_svd A`. -/
noncomputable def svdV (A : Matrix (Fin M) (Fin mTilde) ℝ) :
    Matrix (Fin mTilde) (Fin mTilde) ℝ := (exists_matrix_svd A).choose_spec.choose

private lemma svdUV_spec (A : Matrix (Fin M) (Fin mTilde) ℝ) :
    (svdU A)ᵀ * svdU A = 1 ∧ (svdV A)ᵀ * svdV A = 1 ∧
      A = svdU A * rectDiag M mTilde (svdSigma A) * (svdV A)ᵀ := by
  obtain ⟨σ, hUtU, -, hVtV, -, -, -, hσ, hA⟩ := (exists_matrix_svd A).choose_spec.choose_spec
  have hσ_eq : σ = svdSigma A := funext hσ; subst hσ_eq; exact ⟨hUtU, hVtV, hA⟩

/-- Thresholded singular values `if εSvd ≤ svdSigma A i then svdSigma A i else 0`. -/
noncomputable def truncSingularValue (A : Matrix (Fin M) (Fin mTilde) ℝ) (εSvd : ℝ)
    (i : Fin (min M mTilde)) : ℝ := if εSvd ≤ svdSigma A i then svdSigma A i else 0

lemma truncSingularValue_def (A : Matrix (Fin M) (Fin mTilde) ℝ) (εSvd : ℝ)
    (i : Fin (min M mTilde)) :
    truncSingularValue A εSvd i = if εSvd ≤ svdSigma A i then svdSigma A i else 0 := rfl

/-- Number `τ` of nonzero thresholded singular values of `A` (`0 < σ_i` and `εSvd ≤ σ_i`). -/
noncomputable def svdTruncCount (A : Matrix (Fin M) (Fin mTilde) ℝ) (εSvd : ℝ) : ℕ :=
  (Finset.univ.filter fun i : Fin (min M mTilde) ↦ 0 < svdSigma A i ∧ εSvd ≤ svdSigma A i).card

lemma svdTruncCount_def (A : Matrix (Fin M) (Fin mTilde) ℝ) (εSvd : ℝ) :
    svdTruncCount A εSvd =
      (Finset.univ.filter fun i : Fin (min M mTilde) ↦
        0 < svdSigma A i ∧ εSvd ≤ svdSigma A i).card := rfl

@[simp, grind =] lemma svdTruncCount_zero (εSvd : ℝ) :
    svdTruncCount (0 : Matrix (Fin M) (Fin mTilde) ℝ) εSvd = 0 := by simp [svdTruncCount_def]

/-- For `0 < εSvd`, `svdTruncCount A εSvd` equals `#{i | εSvd ≤ svdSigma A i}`. -/
theorem svdTruncCount_eq_card_ge_of_pos (A : Matrix (Fin M) (Fin mTilde) ℝ) {εSvd : ℝ}
    (hε : 0 < εSvd) : svdTruncCount A εSvd =
      (Finset.univ.filter fun i : Fin (min M mTilde) ↦ εSvd ≤ svdSigma A i).card := by
  rw [svdTruncCount_def]; refine congrArg Finset.card (Finset.ext fun i ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
  exact lt_of_lt_of_le hε

/-- The truncated singular-value count `svdTruncCount A εSvd` is at most `min M mTilde`. -/
theorem svdTruncCount_le_min (A : Matrix (Fin M) (Fin mTilde) ℝ) (εSvd : ℝ) :
    svdTruncCount A εSvd ≤ min M mTilde :=
  (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin _)

/-- The truncated singular-value count `svdTruncCount A εSvd` is at most the row count `M`. -/
theorem svdTruncCount_le_left (A : Matrix (Fin M) (Fin mTilde) ℝ) (εSvd : ℝ) :
    svdTruncCount A εSvd ≤ M := (svdTruncCount_le_min A εSvd).trans (min_le_left M mTilde)

/-- The truncated singular-value count `svdTruncCount A εSvd` is at most the column count
`mTilde`. -/
theorem svdTruncCount_le_right (A : Matrix (Fin M) (Fin mTilde) ℝ) (εSvd : ℝ) :
    svdTruncCount A εSvd ≤ mTilde := (svdTruncCount_le_min A εSvd).trans (min_le_right M mTilde)

/-- Because `svdSigma A` is antitone, `{i | 0 < σ_i ∧ εSvd ≤ σ_i}` is the exact prefix
`(i : ℕ) < svdTruncCount A εSvd`. -/
theorem pos_and_ge_iff_lt_svdTruncCount (A : Matrix (Fin M) (Fin mTilde) ℝ) (εSvd : ℝ)
    (i : Fin (min M mTilde)) :
    (0 < svdSigma A i ∧ εSvd ≤ svdSigma A i) ↔ (i : ℕ) < svdTruncCount A εSvd := by
  let S := Finset.univ.filter fun j : Fin (min M mTilde) ↦ 0 < svdSigma A j ∧ εSvd ≤ svdSigma A j
  rw [svdTruncCount_def]; constructor
  · intro hi
    have hsub : (Finset.univ.filter fun j : Fin (min M mTilde) ↦ (j : ℕ) < (i : ℕ) + 1) ⊆ S :=
      fun j hj ↦ by
        have hanti := antitone_svdSigma A (Nat.lt_succ_iff.mp (Finset.mem_filter.mp hj).2)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le hi.1 hanti, hi.2.trans hanti⟩
    have hle := Finset.card_le_card hsub
    rw [Fin.card_filter_val_lt, min_eq_right (Nat.succ_le_of_lt i.isLt)] at hle
    exact Nat.lt_of_succ_le hle
  · intro hlt; by_contra hnot
    have hsub : S ⊆ Finset.univ.filter fun j : Fin (min M mTilde) ↦ (j : ℕ) < (i : ℕ) :=
      fun j hj ↦ by
        have hj' := (Finset.mem_filter.mp hj).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge fun hij ↦ hnot ?_⟩
        have hanti := antitone_svdSigma A (Fin.le_def.mpr hij)
        exact ⟨lt_of_lt_of_le hj'.1 hanti, hj'.2.trans hanti⟩
    have hle := Finset.card_le_card hsub
    rw [Fin.card_filter_val_lt, min_eq_right i.isLt.le] at hle
    exact (not_le_of_gt hlt) hle

/-- Truncated `M × τ` left singular factor matrix `truncLeftFactors A εSvd`. -/
noncomputable def truncLeftFactors (A : Matrix (Fin M) (Fin mTilde) ℝ) (εSvd : ℝ) :
    Matrix (Fin M) (Fin (svdTruncCount A εSvd)) ℝ :=
  (svdU A).submatrix id (Fin.castLE (svdTruncCount_le_left A εSvd))

lemma truncLeftFactors_def (A : Matrix (Fin M) (Fin mTilde) ℝ) (εSvd : ℝ) :
    truncLeftFactors A εSvd =
      (svdU A).submatrix id (Fin.castLE (svdTruncCount_le_left A εSvd)) := rfl

/-- Truncated `τ × τ` singular-value diagonal matrix `truncDiag A εSvd`. -/
noncomputable def truncDiag (A : Matrix (Fin M) (Fin mTilde) ℝ) (εSvd : ℝ) :
    Matrix (Fin (svdTruncCount A εSvd)) (Fin (svdTruncCount A εSvd)) ℝ :=
  Matrix.diagonal fun k ↦ svdSigma A (Fin.castLE (svdTruncCount_le_min A εSvd) k)

lemma truncDiag_def (A : Matrix (Fin M) (Fin mTilde) ℝ) (εSvd : ℝ) :
    truncDiag A εSvd =
      Matrix.diagonal fun k ↦ svdSigma A (Fin.castLE (svdTruncCount_le_min A εSvd) k) := rfl

/-- Truncated `mTilde × τ` right singular factor matrix `truncRightFactors A εSvd`. -/
noncomputable def truncRightFactors (A : Matrix (Fin M) (Fin mTilde) ℝ) (εSvd : ℝ) :
    Matrix (Fin mTilde) (Fin (svdTruncCount A εSvd)) ℝ :=
  (svdV A).submatrix id (Fin.castLE (svdTruncCount_le_right A εSvd))

lemma truncRightFactors_def (A : Matrix (Fin M) (Fin mTilde) ℝ) (εSvd : ℝ) :
    truncRightFactors A εSvd =
      (svdV A).submatrix id (Fin.castLE (svdTruncCount_le_right A εSvd)) := rfl

/-- Preconditioned `τ × mTilde` right factor `truncQMatrix A εSvd = truncDiag A εSvd *
(truncRightFactors A εSvd)ᵀ`. -/
noncomputable def truncQMatrix (A : Matrix (Fin M) (Fin mTilde) ℝ) (εSvd : ℝ) :
    Matrix (Fin (svdTruncCount A εSvd)) (Fin mTilde) ℝ :=
  truncDiag A εSvd * (truncRightFactors A εSvd)ᵀ

lemma truncQMatrix_def (A : Matrix (Fin M) (Fin mTilde) ℝ) (εSvd : ℝ) :
    truncQMatrix A εSvd = truncDiag A εSvd * (truncRightFactors A εSvd)ᵀ := rfl

private lemma submatrix_castLE_transpose_mul_self {d τ : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Qᵀ * Q = 1) (hτ : τ ≤ d) :
    (Q.submatrix id (Fin.castLE hτ))ᵀ * Q.submatrix id (Fin.castLE hτ) = 1 := by
  ext i j; simpa [Matrix.mul_apply, Matrix.one_apply, Fin.castLE_inj] using
    congr_fun₂ hQ (Fin.castLE hτ i) (Fin.castLE hτ j)

/-- The truncated left singular factor `truncLeftFactors A εSvd` has orthonormal columns. -/
@[simp, grind =] theorem truncLeftFactors_transpose_mul_self (A : Matrix (Fin M) (Fin mTilde) ℝ)
    (εSvd : ℝ) : (truncLeftFactors A εSvd)ᵀ * truncLeftFactors A εSvd = 1 :=
  submatrix_castLE_transpose_mul_self (svdUV_spec A).1 (svdTruncCount_le_left A εSvd)

/-- The truncated right singular factor `truncRightFactors A εSvd` has orthonormal columns. -/
@[simp, grind =] theorem truncRightFactors_transpose_mul_self (A : Matrix (Fin M) (Fin mTilde) ℝ)
    (εSvd : ℝ) : (truncRightFactors A εSvd)ᵀ * truncRightFactors A εSvd = 1 :=
  submatrix_castLE_transpose_mul_self (svdUV_spec A).2.1 (svdTruncCount_le_right A εSvd)

/-- Associative factorization `truncLeftFactors A εSvd * truncQMatrix A εSvd =
truncLeftFactors A εSvd * truncDiag A εSvd * (truncRightFactors A εSvd)ᵀ`. -/
theorem truncLeftFactors_mul_truncQMatrix_eq_svd (A : Matrix (Fin M) (Fin mTilde) ℝ) (εSvd : ℝ) :
    truncLeftFactors A εSvd * truncQMatrix A εSvd =
      truncLeftFactors A εSvd * truncDiag A εSvd * (truncRightFactors A εSvd)ᵀ := by
  rw [truncQMatrix_def, Matrix.mul_assoc]

/-- **Exact operator agreement with `Matrix.truncSvdTol`.** For every `A` and `εSvd : ℝ`,
`truncLeftFactors A εSvd * truncQMatrix A εSvd = A.truncSvdTol εSvd`. -/
theorem truncLeftFactors_mul_truncQMatrix_eq_truncSvdTol (A : Matrix (Fin M) (Fin mTilde) ℝ)
    (εSvd : ℝ) : truncLeftFactors A εSvd * truncQMatrix A εSvd = A.truncSvdTol εSvd := by
  obtain ⟨hUtU, hVtV, hA_svd⟩ := svdUV_spec A
  let Uc := (svdU A).submatrix id (Fin.castLE (min_le_left M mTilde))
  let Vc := (svdV A).submatrix id (Fin.castLE (min_le_right M mTilde))
  have hUc : Ucᴴ * Uc = 1 := by
    rw [conjTranspose_eq_transpose_of_trivial]
    exact submatrix_castLE_transpose_mul_self hUtU (min_le_left M mTilde)
  have hVc : Vcᴴ * Vc = 1 := by
    rw [conjTranspose_eq_transpose_of_trivial]
    exact submatrix_castLE_transpose_mul_self hVtV (min_le_right M mTilde)
  have hA_comp : A = Uc * Matrix.diagonal (svdSigma A) * Vcᴴ := by
    rw [conjTranspose_eq_transpose_of_trivial, ← mul_rectDiag_mul_transpose_eq_compact]
    exact hA_svd
  rw [A.truncSvdTol_eq_of_svd hA_comp hUc hVc (svdSigma_nonneg A) εSvd,
    conjTranspose_eq_transpose_of_trivial, truncLeftFactors_mul_truncQMatrix_eq_svd]
  ext r c
  rw [Matrix.mul_apply, Matrix.mul_apply]
  calc ∑ k : Fin (svdTruncCount A εSvd),
        (truncLeftFactors A εSvd * truncDiag A εSvd) r k * (truncRightFactors A εSvd)ᵀ k c
      = ∑ k : Fin (svdTruncCount A εSvd),
          svdU A r (Fin.castLE (svdTruncCount_le_left A εSvd) k) *
            svdSigma A (Fin.castLE (svdTruncCount_le_min A εSvd) k) *
            svdV A c (Fin.castLE (svdTruncCount_le_right A εSvd) k) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [truncDiag_def, Matrix.mul_diagonal]; rfl
    _ = ∑ i ∈ Finset.univ.filter (fun i : Fin (min M mTilde) ↦ (i : ℕ) < svdTruncCount A εSvd),
          svdU A r (Fin.castLE (min_le_left M mTilde) i) * svdSigma A i *
            svdV A c (Fin.castLE (min_le_right M mTilde) i) :=
        Finset.sum_bij (fun k _ ↦ Fin.castLE (svdTruncCount_le_min A εSvd) k)
          (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩)
          (fun _ _ _ _ h ↦ Fin.castLE_injective _ h)
          (fun i hi ↦ ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun _ _ ↦ rfl)
    _ = ∑ i : Fin (min M mTilde),
          if (i : ℕ) < svdTruncCount A εSvd then
            svdU A r (Fin.castLE (min_le_left M mTilde) i) * svdSigma A i *
              svdV A c (Fin.castLE (min_le_right M mTilde) i)
          else 0 := by rw [Finset.sum_filter]
    _ = _ := Finset.sum_congr rfl fun i _ ↦ by
        rw [Matrix.mul_diagonal]
        change (if (i : ℕ) < svdTruncCount A εSvd then
            svdU A r (Fin.castLE (min_le_left M mTilde) i) * svdSigma A i *
              svdV A c (Fin.castLE (min_le_right M mTilde) i) else 0) =
          Uc r i * (if 0 < svdSigma A i ∧ εSvd ≤ svdSigma A i then svdSigma A i else 0) * Vc c i
        split_ifs with hlt hcond₁ hcond₂
        · rfl
        · exact False.elim (hcond₁ ((pos_and_ge_iff_lt_svdTruncCount A εSvd i).mpr hlt))
        · exact False.elim (hlt ((pos_and_ge_iff_lt_svdTruncCount A εSvd i).mp hcond₂))
        · ring

open scoped Matrix.Norms.L2Operator in
/-- **Spectral truncation error bound for PT-SVD factors.** -/
theorem l2_opNorm_sub_truncLeftFactors_mul_truncQMatrix_le (A : Matrix (Fin M) (Fin mTilde) ℝ)
    (εSvd : ℝ) : ‖A - truncLeftFactors A εSvd * truncQMatrix A εSvd‖ ≤ max εSvd 0 := by
  rw [truncLeftFactors_mul_truncQMatrix_eq_truncSvdTol]; exact A.l2_opNorm_sub_truncSvdTol_le εSvd

open scoped Matrix.Norms.L2Operator in
/-- For nonnegative SVD threshold `0 ≤ εSvd`,
`‖A - truncLeftFactors A εSvd * truncQMatrix A εSvd‖ ≤ εSvd`. -/
theorem l2_opNorm_sub_truncLeftFactors_mul_truncQMatrix_le_of_nonneg
    (A : Matrix (Fin M) (Fin mTilde) ℝ) {εSvd : ℝ} (hε : 0 ≤ εSvd) :
    ‖A - truncLeftFactors A εSvd * truncQMatrix A εSvd‖ ≤ εSvd :=
  (l2_opNorm_sub_truncLeftFactors_mul_truncQMatrix_le A εSvd).trans_eq (max_eq_left hε)

end RectangularSVD

/-! ### 4. Mini-batch block evaluation, PT-SVD error bounds, and exact column masking -/

section MiniBatchPTSVD

variable {M N nz mTilde b τ : ℕ}

/-- **Exact untruncated layerwise forward decomposition.** -/
theorem discreteForward_eq_sum_layers (K : Matrix (Fin M) (Fin (nz * mTilde)) ℝ)
    (batch : Fin b → Fin M) (κVec : Fin (nz * mTilde) → ℝ) :
    discreteForward (batchKernelMatrix K batch) κVec =
      ∑ h : Fin nz, discreteForward (batchKernelLayerBlock K batch h) (layerVec κVec h) := by
  ext i; simp only [discreteForward_def, mulVec, dotProduct, Finset.sum_apply,
    batchKernelMatrix_apply, batchKernelLayerBlock_apply, layerVec_apply]
  rw [← (layerIndexEquiv nz mTilde).sum_comp (fun idx ↦ K (batch i) idx * κVec idx),
    Fintype.sum_prod_type]

/-- **Exact untruncated layerwise gradient decomposition** when off-diagonal entries of `D`
vanish. -/
theorem discreteGradientVec_eq_layers (dBatch : Fin b → ℝ)
    (K : Matrix (Fin M) (Fin (nz * mTilde)) ℝ) (batch : Fin b → Fin M)
    {D : Matrix (Fin (nz * mTilde)) (Fin (nz * mTilde)) ℝ}
    (hD : ∀ k₁ k₂, k₁ ≠ k₂ → D k₁ k₂ = 0) (h : Fin nz) (j : Fin mTilde) :
    discreteGradientVec dBatch (batchKernelMatrix K batch) D
        (layerIndexEquiv nz mTilde (h, j)) =
      discreteGradientVec dBatch (batchKernelLayerBlock K batch h) (layerMaskBlock D h) j := by
  let idx := layerIndexEquiv nz mTilde (h, j)
  simp only [discreteGradientVec_def, mulVec, dotProduct, transpose_apply,
    batchKernelMatrix_apply, batchKernelLayerBlock_apply, layerMaskBlock_apply]
  rw [Finset.sum_eq_single idx (fun k _ hk ↦ by rw [hD k idx hk, zero_mul]) (by simp),
    Finset.sum_eq_single j (fun j' _ hj' ↦ by
      have hne : layerIndexEquiv nz mTilde (h, j') ≠ idx := fun heq ↦
        hj' (Prod.mk.inj ((layerIndexEquiv nz mTilde).injective heq)).2
      rw [hD _ _ hne, zero_mul]) (by simp)]

/-- Layerwise decomposition of `discreteGradientVec` with diagonal narrow-band mask
`tubeMaskMatrix φ ε rTilde`. -/
@[simp, grind =] theorem discreteGradientVec_tubeMaskMatrix_eq_layers (dBatch : Fin b → ℝ)
    (K : Matrix (Fin M) (Fin (nz * mTilde)) ℝ) (batch : Fin b → Fin M)
    (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (ε : ℝ)
    (rTilde : Fin (nz * mTilde) → EuclideanSpace ℝ (Fin 3)) (h : Fin nz) (j : Fin mTilde) :
    discreteGradientVec dBatch (batchKernelMatrix K batch) (tubeMaskMatrix φ ε rTilde)
        (layerIndexEquiv nz mTilde (h, j)) =
      discreteGradientVec dBatch (batchKernelLayerBlock K batch h)
        (layerMaskBlock (tubeMaskMatrix φ ε rTilde) h) j :=
  discreteGradientVec_eq_layers dBatch K batch
    (fun _ _ hne ↦ tubeMaskMatrix_apply_ne φ ε rTilde hne) h j

/-- PT-SVD approximate mini-batch forward evaluation across depth layers `h : Fin nz`. -/
noncomputable def ptSvdForward (K : Matrix (Fin M) (Fin (nz * mTilde)) ℝ) (batch : Fin b → Fin M)
    (εSvd : ℝ) (κVec : Fin (nz * mTilde) → ℝ) : Fin b → ℝ :=
  ∑ h : Fin nz, batchKernelMatrix (truncLeftFactors (layerKernelBlock K h) εSvd) batch *ᵥ
    (truncQMatrix (layerKernelBlock K h) εSvd *ᵥ layerVec κVec h)

lemma ptSvdForward_def (K : Matrix (Fin M) (Fin (nz * mTilde)) ℝ) (batch : Fin b → Fin M)
    (εSvd : ℝ) (κVec : Fin (nz * mTilde) → ℝ) : ptSvdForward K batch εSvd κVec =
      ∑ h : Fin nz, batchKernelMatrix (truncLeftFactors (layerKernelBlock K h) εSvd) batch *ᵥ
        (truncQMatrix (layerKernelBlock K h) εSvd *ᵥ layerVec κVec h) := rfl

@[simp, grind =] lemma ptSvdForward_zero_right (K : Matrix (Fin M) (Fin (nz * mTilde)) ℝ)
    (batch : Fin b → Fin M) (εSvd : ℝ) : ptSvdForward K batch εSvd 0 = 0 := by
  simp [ptSvdForward_def]

/-- PT-SVD approximate stochastic gradient block on depth layer `h : Fin nz`. -/
noncomputable def ptSvdLayerGradientVec (dBatch : Fin b → ℝ)
    (K : Matrix (Fin M) (Fin (nz * mTilde)) ℝ) (batch : Fin b → Fin M)
    (D : Matrix (Fin (nz * mTilde)) (Fin (nz * mTilde)) ℝ) (εSvd : ℝ) (h : Fin nz) :
    Fin mTilde → ℝ :=
  (truncQMatrix (layerKernelBlock K h) εSvd * layerMaskBlock D h)ᵀ *ᵥ
    ((batchKernelMatrix (truncLeftFactors (layerKernelBlock K h) εSvd) batch)ᵀ *ᵥ dBatch)

lemma ptSvdLayerGradientVec_def (dBatch : Fin b → ℝ) (K : Matrix (Fin M) (Fin (nz * mTilde)) ℝ)
    (batch : Fin b → Fin M) (D : Matrix (Fin (nz * mTilde)) (Fin (nz * mTilde)) ℝ) (εSvd : ℝ)
    (h : Fin nz) : ptSvdLayerGradientVec dBatch K batch D εSvd h =
      (truncQMatrix (layerKernelBlock K h) εSvd * layerMaskBlock D h)ᵀ *ᵥ
        ((batchKernelMatrix (truncLeftFactors (layerKernelBlock K h) εSvd) batch)ᵀ *ᵥ dBatch) :=
  rfl

/-- Row-matrix parenthesization `(dBatch * \tilde U_s^{h, S_k}) * (\tilde Q_s^h * D_h)` matches
`ptSvdLayerGradientVec`. -/
theorem row_mul_ptSvdLayerGradientVec (dBatch : Fin b → ℝ)
    (K : Matrix (Fin M) (Fin (nz * mTilde)) ℝ) (batch : Fin b → Fin M)
    (D : Matrix (Fin (nz * mTilde)) (Fin (nz * mTilde)) ℝ) (εSvd : ℝ) (h : Fin nz)
    (j : Fin mTilde) :
    ((Matrix.of (fun _ : Fin 1 ↦ dBatch) *
        batchKernelMatrix (truncLeftFactors (layerKernelBlock K h) εSvd) batch) *
      (truncQMatrix (layerKernelBlock K h) εSvd * layerMaskBlock D h)) 0 j =
      ptSvdLayerGradientVec dBatch K batch D εSvd h j :=
  row_mul_mul_apply_eq_transpose_mulVec dBatch _ _ j

/-- Concatenated `Fin (nz * mTilde) → ℝ` PT-SVD stochastic gradient vector across depth layers. -/
noncomputable def ptSvdGradientVec (dBatch : Fin b → ℝ) (K : Matrix (Fin M) (Fin (nz * mTilde)) ℝ)
    (batch : Fin b → Fin M) (D : Matrix (Fin (nz * mTilde)) (Fin (nz * mTilde)) ℝ) (εSvd : ℝ) :
    Fin (nz * mTilde) → ℝ :=
  fun idx ↦ let p := (layerIndexEquiv nz mTilde).symm idx
    ptSvdLayerGradientVec dBatch K batch D εSvd p.1 p.2

lemma ptSvdGradientVec_def (dBatch : Fin b → ℝ) (K : Matrix (Fin M) (Fin (nz * mTilde)) ℝ)
    (batch : Fin b → Fin M) (D : Matrix (Fin (nz * mTilde)) (Fin (nz * mTilde)) ℝ) (εSvd : ℝ) :
    ptSvdGradientVec dBatch K batch D εSvd = fun idx ↦
      let p := (layerIndexEquiv nz mTilde).symm idx
      ptSvdLayerGradientVec dBatch K batch D εSvd p.1 p.2 := rfl

@[simp, grind =] lemma ptSvdGradientVec_layerIndexEquiv (dBatch : Fin b → ℝ)
    (K : Matrix (Fin M) (Fin (nz * mTilde)) ℝ) (batch : Fin b → Fin M)
    (D : Matrix (Fin (nz * mTilde)) (Fin (nz * mTilde)) ℝ) (εSvd : ℝ) (h : Fin nz)
    (j : Fin mTilde) :
    ptSvdGradientVec dBatch K batch D εSvd (layerIndexEquiv nz mTilde (h, j)) =
      ptSvdLayerGradientVec dBatch K batch D εSvd h j := by simp [ptSvdGradientVec_def]

section SpectralBounds

open scoped Matrix.Norms.L2Operator

/-- **Without-replacement row-submatrix spectral norm bound.** -/
theorem l2_opNorm_batchKernelMatrix_le_of_injective (A : Matrix (Fin M) (Fin N) ℝ)
    {batch : Fin b → Fin M} (hbatch : Function.Injective batch) :
    ‖batchKernelMatrix A batch‖ ≤ ‖A‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ ?_
  have hsq : ‖WithLp.toLp 2 (batchKernelMatrix A batch *ᵥ x.ofLp)‖ ^ 2 ≤
      ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    let emb : Fin b ↪ Fin M := ⟨batch, hbatch⟩
    have hmap : ∑ i : Fin b, ‖(WithLp.toLp 2 (batchKernelMatrix A batch *ᵥ x.ofLp)) i‖ ^ 2 =
        ∑ m ∈ Finset.univ.map emb, ‖(WithLp.toLp 2 (A *ᵥ x.ofLp)) m‖ ^ 2 := by
      rw [Finset.sum_map]; rfl
    rw [hmap]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
  exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq).trans (A.l2_opNorm_mulVec x)

/-- **General row-submatrix spectral norm bound.** -/
theorem l2_opNorm_batchKernelMatrix_le (A : Matrix (Fin M) (Fin N) ℝ) (batch : Fin b → Fin M) :
    ‖batchKernelMatrix A batch‖ ≤ √(b : ℝ) * ‖A‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have hrow : ∀ i : Fin b, ‖(WithLp.toLp 2 (batchKernelMatrix A batch *ᵥ x.ofLp)) i‖ ≤
      ‖A‖ * ‖x‖ := fun i ↦
    (PiLp.norm_apply_le (WithLp.toLp 2 (A *ᵥ x.ofLp)) (batch i)).trans (A.l2_opNorm_mulVec x)
  have hsq : ‖WithLp.toLp 2 (batchKernelMatrix A batch *ᵥ x.ofLp)‖ ^ 2 ≤
      (√(b : ℝ) * ‖A‖ * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hb : √(b : ℝ) ^ 2 = (b : ℝ) := Real.sq_sqrt (Nat.cast_nonneg b)
    calc ∑ i : Fin b, ‖(WithLp.toLp 2 (batchKernelMatrix A batch *ᵥ x.ofLp)) i‖ ^ 2
        ≤ ∑ _ : Fin b, (‖A‖ * ‖x‖) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hrow i) 2
      _ = (b : ℝ) * (‖A‖ * ‖x‖) ^ 2 := by simp
      _ = (√(b : ℝ) * ‖A‖ * ‖x‖) ^ 2 := by linear_combination -‖A‖ ^ 2 * ‖x‖ ^ 2 * hb
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- **Layerwise mini-batch kernel approximation bound (injective batch).** -/
theorem l2_opNorm_batchKernelMatrix_sub_ptSvd_le_of_injective (A : Matrix (Fin M) (Fin mTilde) ℝ)
    {batch : Fin b → Fin M} (hbatch : Function.Injective batch) (εSvd : ℝ) :
    ‖batchKernelMatrix A batch -
        batchKernelMatrix (truncLeftFactors A εSvd) batch * truncQMatrix A εSvd‖ ≤ max εSvd 0 := by
  rw [← batchKernelMatrix_mul, ← batchKernelMatrix_sub]
  exact (l2_opNorm_batchKernelMatrix_le_of_injective _ hbatch).trans
    (l2_opNorm_sub_truncLeftFactors_mul_truncQMatrix_le A εSvd)

/-- **Layerwise mini-batch kernel approximation bound (general batch).** -/
theorem l2_opNorm_batchKernelMatrix_sub_ptSvd_le (A : Matrix (Fin M) (Fin mTilde) ℝ)
    (batch : Fin b → Fin M) (εSvd : ℝ) :
    ‖batchKernelMatrix A batch -
        batchKernelMatrix (truncLeftFactors A εSvd) batch * truncQMatrix A εSvd‖ ≤
      √(b : ℝ) * max εSvd 0 := by
  rw [← batchKernelMatrix_mul, ← batchKernelMatrix_sub]
  exact (l2_opNorm_batchKernelMatrix_le _ batch).trans
    (mul_le_mul_of_nonneg_left (l2_opNorm_sub_truncLeftFactors_mul_truncQMatrix_le A εSvd)
      (Real.sqrt_nonneg _))

private lemma sum_norm_layerVec_le (v : Fin (nz * mTilde) → ℝ) :
    ∑ h : Fin nz, ‖WithLp.toLp 2 (layerVec v h)‖ ≤ √(nz : ℝ) * ‖WithLp.toLp 2 v‖ := by
  have hcs : (∑ h : Fin nz, (1 : ℝ) * ‖WithLp.toLp 2 (layerVec v h)‖) ^ 2 ≤
      (∑ _ : Fin nz, (1 : ℝ) ^ 2) * ∑ h : Fin nz, ‖WithLp.toLp 2 (layerVec v h)‖ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← norm_toLp_sq_eq_sum_layerVec] at hcs
  rw [show (nz : ℝ) * ‖WithLp.toLp 2 v‖ ^ 2 = (√(nz : ℝ) * ‖WithLp.toLp 2 v‖) ^ 2 by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg nz)]] at hcs
  exact (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)).mp hcs

private lemma norm_forward_sub_ptSvd_le_of_bound (K : Matrix (Fin M) (Fin (nz * mTilde)) ℝ)
    (batch : Fin b → Fin M) (εSvd : ℝ) (κVec : Fin (nz * mTilde) → ℝ) {cb : ℝ} (hcb : 0 ≤ cb)
    (herr : ∀ h : Fin nz,
      ‖batchKernelLayerBlock K batch h -
          batchKernelMatrix (truncLeftFactors (layerKernelBlock K h) εSvd) batch *
            truncQMatrix (layerKernelBlock K h) εSvd‖ ≤ cb * max εSvd 0) :
    ‖WithLp.toLp 2 (discreteForward (batchKernelMatrix K batch) κVec -
        ptSvdForward K batch εSvd κVec)‖ ≤
      cb * max εSvd 0 * √(nz : ℝ) * ‖WithLp.toLp 2 κVec‖ := by
  let E : Fin nz → Matrix (Fin b) (Fin mTilde) ℝ := fun h ↦ batchKernelLayerBlock K batch h -
    batchKernelMatrix (truncLeftFactors (layerKernelBlock K h) εSvd) batch *
      truncQMatrix (layerKernelBlock K h) εSvd
  have hvec : discreteForward (batchKernelMatrix K batch) κVec - ptSvdForward K batch εSvd κVec =
      ∑ h : Fin nz, E h *ᵥ layerVec κVec h := by
    rw [discreteForward_eq_sum_layers, ptSvdForward_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun h _ ↦ by rw [discreteForward_def, mulVec_mulVec, ← sub_mulVec]
  have hdiff : WithLp.toLp 2 (discreteForward (batchKernelMatrix K batch) κVec -
      ptSvdForward K batch εSvd κVec) = ∑ h : Fin nz, WithLp.toLp 2 (E h *ᵥ layerVec κVec h) := by
    rw [hvec]; ext i; simp
  rw [hdiff]
  calc ‖∑ h : Fin nz, WithLp.toLp 2 (E h *ᵥ layerVec κVec h)‖
      ≤ ∑ h : Fin nz, ‖WithLp.toLp 2 (E h *ᵥ layerVec κVec h)‖ := norm_sum_le _ _
    _ ≤ ∑ h : Fin nz, (cb * max εSvd 0) * ‖WithLp.toLp 2 (layerVec κVec h)‖ :=
        Finset.sum_le_sum fun h _ ↦
          ((E h).l2_opNorm_mulVec (WithLp.toLp 2 (layerVec κVec h))).trans
            (mul_le_mul_of_nonneg_right (herr h) (norm_nonneg _))
    _ = (cb * max εSvd 0) * ∑ h : Fin nz, ‖WithLp.toLp 2 (layerVec κVec h)‖ := by
        rw [← Finset.mul_sum]
    _ ≤ cb * max εSvd 0 * √(nz : ℝ) * ‖WithLp.toLp 2 κVec‖ := by
        rw [mul_assoc (cb * max εSvd 0)]
        exact mul_le_mul_of_nonneg_left (sum_norm_layerVec_le κVec)
          (mul_nonneg hcb (le_max_right εSvd 0))

/-- **Quantitative PT-SVD forward error bound (injective batch).** -/
theorem norm_discreteForward_sub_ptSvdForward_le_of_injective
    (K : Matrix (Fin M) (Fin (nz * mTilde)) ℝ) {batch : Fin b → Fin M}
    (hbatch : Function.Injective batch) (εSvd : ℝ) (κVec : Fin (nz * mTilde) → ℝ) :
    ‖WithLp.toLp 2 (discreteForward (batchKernelMatrix K batch) κVec -
        ptSvdForward K batch εSvd κVec)‖ ≤ max εSvd 0 * √(nz : ℝ) * ‖WithLp.toLp 2 κVec‖ := by
  simpa only [one_mul] using norm_forward_sub_ptSvd_le_of_bound K batch εSvd κVec zero_le_one
    fun h ↦ by
      simpa only [one_mul, batchKernelLayerBlock_def] using
        l2_opNorm_batchKernelMatrix_sub_ptSvd_le_of_injective (layerKernelBlock K h) hbatch εSvd

/-- **Quantitative PT-SVD forward error bound (general batch).** -/
theorem norm_discreteForward_sub_ptSvdForward_le (K : Matrix (Fin M) (Fin (nz * mTilde)) ℝ)
    (batch : Fin b → Fin M) (εSvd : ℝ) (κVec : Fin (nz * mTilde) → ℝ) :
    ‖WithLp.toLp 2 (discreteForward (batchKernelMatrix K batch) κVec -
        ptSvdForward K batch εSvd κVec)‖ ≤
      √(b : ℝ) * max εSvd 0 * √(nz : ℝ) * ‖WithLp.toLp 2 κVec‖ :=
  norm_forward_sub_ptSvd_le_of_bound K batch εSvd κVec (Real.sqrt_nonneg _) fun h ↦ by
    simpa only [batchKernelLayerBlock_def] using
      l2_opNorm_batchKernelMatrix_sub_ptSvd_le (layerKernelBlock K h) batch εSvd

private lemma norm_layerGradient_sub_ptSvd_le_of_bound (dBatch : Fin b → ℝ)
    (K : Matrix (Fin M) (Fin (nz * mTilde)) ℝ) (batch : Fin b → Fin M)
    (D : Matrix (Fin (nz * mTilde)) (Fin (nz * mTilde)) ℝ) (εSvd : ℝ) (h : Fin nz) {cb : ℝ}
    (hD : ‖layerMaskBlock D h‖ ≤ 1)
    (herr : ‖batchKernelLayerBlock K batch h -
        batchKernelMatrix (truncLeftFactors (layerKernelBlock K h) εSvd) batch *
          truncQMatrix (layerKernelBlock K h) εSvd‖ ≤ cb * max εSvd 0) :
    ‖WithLp.toLp 2 (discreteGradientVec dBatch (batchKernelLayerBlock K batch h)
          (layerMaskBlock D h) - ptSvdLayerGradientVec dBatch K batch D εSvd h)‖ ≤
      cb * max εSvd 0 * ‖WithLp.toLp 2 dBatch‖ := by
  let E : Matrix (Fin b) (Fin mTilde) ℝ := batchKernelLayerBlock K batch h -
    batchKernelMatrix (truncLeftFactors (layerKernelBlock K h) εSvd) batch *
      truncQMatrix (layerKernelBlock K h) εSvd
  have hpt : ptSvdLayerGradientVec dBatch K batch D εSvd h =
      (layerMaskBlock D h)ᵀ *ᵥ ((batchKernelMatrix (truncLeftFactors (layerKernelBlock K h) εSvd)
        batch * truncQMatrix (layerKernelBlock K h) εSvd)ᵀ *ᵥ dBatch) := by
    rw [ptSvdLayerGradientVec_def, transpose_mul, ← mulVec_mulVec]
    congr 1
    rw [mulVec_mulVec, ← transpose_mul]
  have hdiff : discreteGradientVec dBatch (batchKernelLayerBlock K batch h) (layerMaskBlock D h) -
      ptSvdLayerGradientVec dBatch K batch D εSvd h =
      (layerMaskBlock D h)ᵀ *ᵥ (Eᵀ *ᵥ dBatch) := by
    rw [discreteGradientVec_def, hpt, ← mulVec_sub, ← sub_mulVec, ← transpose_sub]
  have hDh_t : ‖(layerMaskBlock D h)ᵀ‖ ≤ 1 := by
    rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]; exact hD
  have hE_t : ‖Eᵀ‖ ≤ cb * max εSvd 0 := by
    rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]; exact herr
  rw [hdiff]
  calc ‖WithLp.toLp 2 ((layerMaskBlock D h)ᵀ *ᵥ (Eᵀ *ᵥ dBatch))‖
      ≤ ‖(layerMaskBlock D h)ᵀ‖ * ‖WithLp.toLp 2 (Eᵀ *ᵥ dBatch)‖ :=
        (layerMaskBlock D h)ᵀ.l2_opNorm_mulVec (WithLp.toLp 2 (Eᵀ *ᵥ dBatch))
    _ ≤ 1 * ‖WithLp.toLp 2 (Eᵀ *ᵥ dBatch)‖ :=
        mul_le_mul_of_nonneg_right hDh_t (norm_nonneg _)
    _ ≤ cb * max εSvd 0 * ‖WithLp.toLp 2 dBatch‖ := by
        rw [one_mul]
        exact (Eᵀ.l2_opNorm_mulVec (WithLp.toLp 2 dBatch)).trans
          (mul_le_mul_of_nonneg_right hE_t (norm_nonneg _))

/-- **Layerwise PT-SVD gradient error bound (injective batch).** -/
theorem norm_layerGradientVec_sub_ptSvdLayerGradientVec_le_of_injective (dBatch : Fin b → ℝ)
    (K : Matrix (Fin M) (Fin (nz * mTilde)) ℝ) {batch : Fin b → Fin M}
    (hbatch : Function.Injective batch) (D : Matrix (Fin (nz * mTilde)) (Fin (nz * mTilde)) ℝ)
    (εSvd : ℝ) (h : Fin nz) (hD : ‖layerMaskBlock D h‖ ≤ 1) :
    ‖WithLp.toLp 2 (discreteGradientVec dBatch (batchKernelLayerBlock K batch h)
          (layerMaskBlock D h) - ptSvdLayerGradientVec dBatch K batch D εSvd h)‖ ≤
      max εSvd 0 * ‖WithLp.toLp 2 dBatch‖ := by
  simpa only [one_mul] using
    norm_layerGradient_sub_ptSvd_le_of_bound dBatch K batch D εSvd h (cb := 1) hD <| by
      simpa only [one_mul, batchKernelLayerBlock_def] using
        l2_opNorm_batchKernelMatrix_sub_ptSvd_le_of_injective (layerKernelBlock K h) hbatch εSvd

/-- **Layerwise PT-SVD gradient error bound (general batch).** -/
theorem norm_layerGradientVec_sub_ptSvdLayerGradientVec_le (dBatch : Fin b → ℝ)
    (K : Matrix (Fin M) (Fin (nz * mTilde)) ℝ) (batch : Fin b → Fin M)
    (D : Matrix (Fin (nz * mTilde)) (Fin (nz * mTilde)) ℝ) (εSvd : ℝ) (h : Fin nz)
    (hD : ‖layerMaskBlock D h‖ ≤ 1) :
    ‖WithLp.toLp 2 (discreteGradientVec dBatch (batchKernelLayerBlock K batch h)
          (layerMaskBlock D h) - ptSvdLayerGradientVec dBatch K batch D εSvd h)‖ ≤
      √(b : ℝ) * max εSvd 0 * ‖WithLp.toLp 2 dBatch‖ :=
  norm_layerGradient_sub_ptSvd_le_of_bound dBatch K batch D εSvd h hD <| by
    simpa only [batchKernelLayerBlock_def] using
      l2_opNorm_batchKernelMatrix_sub_ptSvd_le (layerKernelBlock K h) batch εSvd

private lemma norm_globalGradient_sub_ptSvd_le_of_bound (dBatch : Fin b → ℝ)
    (K : Matrix (Fin M) (Fin (nz * mTilde)) ℝ) (batch : Fin b → Fin M)
    {D : Matrix (Fin (nz * mTilde)) (Fin (nz * mTilde)) ℝ}
    (hDiag : ∀ k₁ k₂, k₁ ≠ k₂ → D k₁ k₂ = 0)
    (hDnorm : ∀ h : Fin nz, ‖layerMaskBlock D h‖ ≤ 1) (εSvd : ℝ) {cb : ℝ} (hcb : 0 ≤ cb)
    (herr : ∀ h : Fin nz,
      ‖batchKernelLayerBlock K batch h -
          batchKernelMatrix (truncLeftFactors (layerKernelBlock K h) εSvd) batch *
            truncQMatrix (layerKernelBlock K h) εSvd‖ ≤ cb * max εSvd 0) :
    ‖WithLp.toLp 2 (discreteGradientVec dBatch (batchKernelMatrix K batch) D -
        ptSvdGradientVec dBatch K batch D εSvd)‖ ≤
      cb * max εSvd 0 * √(nz : ℝ) * ‖WithLp.toLp 2 dBatch‖ := by
  have hlayer_eq : ∀ h : Fin nz,
      layerVec (discreteGradientVec dBatch (batchKernelMatrix K batch) D -
        ptSvdGradientVec dBatch K batch D εSvd) h =
        discreteGradientVec dBatch (batchKernelLayerBlock K batch h) (layerMaskBlock D h) -
          ptSvdLayerGradientVec dBatch K batch D εSvd h := fun h ↦ by
    ext j; simp [layerVec_apply, discreteGradientVec_eq_layers dBatch K batch hDiag h j]
  have hsq : ‖WithLp.toLp 2 (discreteGradientVec dBatch (batchKernelMatrix K batch) D -
        ptSvdGradientVec dBatch K batch D εSvd)‖ ^ 2 ≤
      (cb * max εSvd 0 * √(nz : ℝ) * ‖WithLp.toLp 2 dBatch‖) ^ 2 := by
    have hnz : √(nz : ℝ) ^ 2 = (nz : ℝ) := Real.sq_sqrt (Nat.cast_nonneg nz)
    rw [norm_toLp_sq_eq_sum_layerVec]
    calc ∑ h : Fin nz, ‖WithLp.toLp 2 (layerVec (discreteGradientVec dBatch
            (batchKernelMatrix K batch) D - ptSvdGradientVec dBatch K batch D εSvd) h)‖ ^ 2
        ≤ ∑ _ : Fin nz, (cb * max εSvd 0 * ‖WithLp.toLp 2 dBatch‖) ^ 2 :=
          Finset.sum_le_sum fun h _ ↦ by
            rw [hlayer_eq h]
            exact pow_le_pow_left₀ (norm_nonneg _)
              (norm_layerGradient_sub_ptSvd_le_of_bound dBatch K batch D εSvd h
                (hDnorm h) (herr h)) 2
      _ = (nz : ℝ) * (cb * max εSvd 0 * ‖WithLp.toLp 2 dBatch‖) ^ 2 := by simp
      _ = (cb * max εSvd 0 * √(nz : ℝ) * ‖WithLp.toLp 2 dBatch‖) ^ 2 := by
          linear_combination -(cb * max εSvd 0 * ‖WithLp.toLp 2 dBatch‖) ^ 2 * hnz
  exact (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (mul_nonneg (mul_nonneg hcb (le_max_right εSvd 0)) (Real.sqrt_nonneg _))
      (norm_nonneg _))).mp hsq

/-- **Global PT-SVD stochastic gradient error bound (injective batch).** -/
theorem norm_discreteGradientVec_sub_ptSvdGradientVec_le_of_injective (dBatch : Fin b → ℝ)
    (K : Matrix (Fin M) (Fin (nz * mTilde)) ℝ) {batch : Fin b → Fin M}
    (hbatch : Function.Injective batch) (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (ε : ℝ)
    (rTilde : Fin (nz * mTilde) → EuclideanSpace ℝ (Fin 3)) (εSvd : ℝ) :
    ‖WithLp.toLp 2
        (discreteGradientVec dBatch (batchKernelMatrix K batch) (tubeMaskMatrix φ ε rTilde) -
          ptSvdGradientVec dBatch K batch (tubeMaskMatrix φ ε rTilde) εSvd)‖ ≤
      max εSvd 0 * √(nz : ℝ) * ‖WithLp.toLp 2 dBatch‖ := by
  simpa only [one_mul] using norm_globalGradient_sub_ptSvd_le_of_bound dBatch K batch
    (fun _ _ hne ↦ tubeMaskMatrix_apply_ne φ ε rTilde hne)
    (l2_opNorm_layerMaskBlock_tubeMaskMatrix_le φ ε rTilde) εSvd zero_le_one fun h ↦ by
      simpa only [one_mul, batchKernelLayerBlock_def] using
        l2_opNorm_batchKernelMatrix_sub_ptSvd_le_of_injective (layerKernelBlock K h) hbatch εSvd

/-- **Global PT-SVD stochastic gradient error bound (general batch).** -/
theorem norm_discreteGradientVec_sub_ptSvdGradientVec_le (dBatch : Fin b → ℝ)
    (K : Matrix (Fin M) (Fin (nz * mTilde)) ℝ) (batch : Fin b → Fin M)
    (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (ε : ℝ)
    (rTilde : Fin (nz * mTilde) → EuclideanSpace ℝ (Fin 3)) (εSvd : ℝ) :
    ‖WithLp.toLp 2
        (discreteGradientVec dBatch (batchKernelMatrix K batch) (tubeMaskMatrix φ ε rTilde) -
          ptSvdGradientVec dBatch K batch (tubeMaskMatrix φ ε rTilde) εSvd)‖ ≤
      √(b : ℝ) * max εSvd 0 * √(nz : ℝ) * ‖WithLp.toLp 2 dBatch‖ :=
  norm_globalGradient_sub_ptSvd_le_of_bound dBatch K batch
    (fun _ _ hne ↦ tubeMaskMatrix_apply_ne φ ε rTilde hne)
    (l2_opNorm_layerMaskBlock_tubeMaskMatrix_le φ ε rTilde) εSvd (Real.sqrt_nonneg _) fun h ↦ by
      simpa only [batchKernelLayerBlock_def] using
        l2_opNorm_batchKernelMatrix_sub_ptSvd_le (layerKernelBlock K h) batch εSvd

end SpectralBounds

/-- Right-multiplying `Q` by a `{0, 1}` indicator diagonal matrix retains column `j` when `m j`
holds and zeroes it otherwise. -/
theorem mul_indicatorDiagonal_eq_colMask (Q : Matrix (Fin τ) (Fin mTilde) ℝ)
    (m : Fin mTilde → Prop) [DecidablePred m] (i : Fin τ) (j : Fin mTilde) :
    (Q * Matrix.diagonal (fun k ↦ if m k then (1 : ℝ) else 0)) i j =
      if m j then Q i j else 0 := by rw [Matrix.mul_diagonal]; split_ifs <;> simp

/-- Matrix-vector action of a binary column-masked matrix sums over `Finset.univ.filter m`. -/
theorem mul_indicatorDiagonal_mulVec_eq_sum_filter (Q : Matrix (Fin τ) (Fin mTilde) ℝ)
    (m : Fin mTilde → Prop) [DecidablePred m] (v : Fin mTilde → ℝ) :
    (Q * Matrix.diagonal (fun k ↦ if m k then (1 : ℝ) else 0)) *ᵥ v =
      fun i ↦ ∑ j ∈ Finset.univ.filter m, Q i j * v j := by
  ext i; simp only [mulVec, dotProduct, mul_indicatorDiagonal_eq_colMask, ite_mul, zero_mul,
    Finset.sum_filter]

/-- Direct specialization of `mul_indicatorDiagonal_eq_colMask` to `\tilde Q_s^h * D_h` for
`tubeMaskMatrix φ ε rTilde`. -/
theorem truncQMatrix_mul_layerMaskBlock_tubeMaskMatrix_apply
    (K : Matrix (Fin M) (Fin (nz * mTilde)) ℝ) (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (ε εSvd : ℝ)
    (rTilde : Fin (nz * mTilde) → EuclideanSpace ℝ (Fin 3)) (h : Fin nz)
    (i : Fin (svdTruncCount (layerKernelBlock K h) εSvd)) (j : Fin mTilde) :
    (truncQMatrix (layerKernelBlock K h) εSvd *
        layerMaskBlock (tubeMaskMatrix φ ε rTilde) h) i j =
      if |φ (layerGridPoint rTilde h j)| < ε then
        truncQMatrix (layerKernelBlock K h) εSvd i j
      else 0 := by
  rw [layerMaskBlock_tubeMaskMatrix, tubeMaskMatrix_def, mul_indicatorDiagonal_eq_colMask]

end MiniBatchPTSVD

/-! ### 5. Non-degenerate three-dimensional shallow-survey PT-SVD witness -/

section ShallowSurveyWitness

/-- Concrete two-layer grid in `shallowSurveyDomain` placing layer `0` at `(1 / 2, 1 / 2, -1 / 2)`
and layer `1` at `shallowAnomalyCenter = (1 / 2, 1 / 2, -1 / 4)`. -/
noncomputable def shallowTwoLayerGrid : Fin (2 * 1) → EuclideanSpace ℝ (Fin 3) :=
  fun idx ↦ if idx.1 = 0 then WithLp.toLp 2 ![1 / 2, 1 / 2, -1 / 2] else shallowAnomalyCenter

/-- Every point of `shallowTwoLayerGrid` belongs to `shallowSurveyDomain`, and the vertical kernel
matrix at `shallowSensorPoint` is nonzero and satisfies the injective-batch PT-SVD forward and
gradient bounds simultaneously. -/
theorem shallowTwoLayerGrid_ptSvd_witness (εSvd : ℝ) (κVec : Fin (2 * 1) → ℝ)
    (dBatch : Fin 1 → ℝ) :
    let K := fullKernelMatrix (inducingDir (Real.pi / 2) 0)
      (fun _ : Fin 1 ↦ shallowSensorPoint) shallowTwoLayerGrid 2
    let D := tubeMaskMatrix (signedDistAnomaly shallowAnomalyBall) (1 / 5) shallowTwoLayerGrid
    (∀ idx, shallowTwoLayerGrid idx ∈ shallowSurveyDomain) ∧
      layerKernelBlock K ⟨1, by omega⟩ ≠ 0 ∧
      Function.Injective (id : Fin 1 → Fin 1) ∧
      ‖WithLp.toLp 2 (discreteForward (batchKernelMatrix K id) κVec -
          ptSvdForward K id εSvd κVec)‖ ≤
        max εSvd 0 * √(2 : ℝ) * ‖WithLp.toLp 2 κVec‖ ∧
      ‖WithLp.toLp 2 (discreteGradientVec dBatch (batchKernelMatrix K id) D -
          ptSvdGradientVec dBatch K id D εSvd)‖ ≤
        max εSvd 0 * √(2 : ℝ) * ‖WithLp.toLp 2 dBatch‖ := by
  refine ⟨?_, ?_, Function.injective_id,
    norm_discreteForward_sub_ptSvdForward_le_of_injective _ Function.injective_id εSvd κVec,
    norm_discreteGradientVec_sub_ptSvdGradientVec_le_of_injective dBatch _ Function.injective_id
      _ (1 / 5) shallowTwoLayerGrid εSvd⟩
  · intro idx; fin_cases idx
    · simp only [shallowTwoLayerGrid, ↓reduceIte, shallowSurveyDomain_def, Set.mem_ofPred_eq]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> norm_num
    · simp only [shallowTwoLayerGrid, one_ne_zero, ↓reduceIte]
      exact shallowAnomalyBall_subset_shallowSurveyDomain
        (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 10))
  · intro hzero
    have hentry := congr_fun₂ hzero 0 0
    simp only [layerKernelBlock_apply, fullKernelMatrix_apply, Matrix.zero_apply] at hentry
    have hgrid : shallowTwoLayerGrid (layerIndexEquiv 2 1 (⟨1, by omega⟩, 0)) =
        shallowAnomalyCenter := by
      rw [shallowTwoLayerGrid]
      split_ifs with h
      · exact False.elim ((by decide : (layerIndexEquiv 2 1 (⟨1, by omega⟩, 0)).1 ≠ 0) h)
      · rfl
    rw [hgrid] at hentry
    exact (magneticKernel_shallowAnomalyBall_two_neg shallowAnomalyCenter
      (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 10))).ne hentry

end ShallowSurveyWitness

end Papers.arxiv_2201_03964

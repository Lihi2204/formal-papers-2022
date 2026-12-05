module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanne Bradley and Chen Greif, "Eigenvalue
   Bounds for Saddle-Point Systems with Singular Leading Blocks", arXiv:2205.15430 (v1),
   https://arxiv.org/abs/2205.15430. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import PaperLib.NumericalAnalysis.SaddlePoint.Stabilized
public import TauCeti.Analysis.InnerProductSpace.Projection.PrincipalAngle

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Saddle-Point Block Matrices, Singular-Value Bridges, and Minimum Principal Angles

Foundational spectral and subspace definitions for $2 \times 2$ saddle-point matrices with
singular positive-semidefinite leading blocks, formalizing the notation, invertibility criteria,
extremal singular-value and eigenvalue bridges, and minimum principal angle preliminaries of
Susanne Bradley and Chen Greif, *Eigenvalue Bounds for Saddle-Point Systems with Singular Leading
Blocks* (`arXiv:2205.15430v1`):

1. **Saddle-point and augmented saddle-point block matrices** (`Matrix.saddleBlockMatrix`,
   `Matrix.augSaddleBlockMatrix`): $2 \times 2$ block definitions, block entry evaluations,
   specialization of `Matrix.stabilizedSaddleMatrix` at zero stabilization, symmetry and
   Hermiticity, and block matrix-vector multiplication.
2. **Singular-value, spectral-norm, and smallest-positive-eigenvalue bridges**: identification of
   `Bᵀ.minSingularValue` with the $(|m| - 1)$-th singular value of `B` and the square root of the
   minimum eigenvalue of $B B^T$, strict positivity under `Matrix.HasFullRowRank`, spectral-norm
   formulas for `‖B‖` and `‖Bᵀ‖`, the smallest positive eigenvalue
   `Matrix.PosSemidef.minPosEigenvalue` of a nonzero positive-semidefinite matrix with its
   `IsLeast` spectral characterization, and real symmetric spectrum and inverse-spectrum
   characterizations.
3. **Euclidean range/kernel subspaces and saddle-point invertibility** (`Matrix.rangeSubspace`,
   `Matrix.kerSubspace`): orthogonal-complement duality between ranges and kernels, dimension
   formulas, complementary-rank disjointness equivalence, the exact nonsingularity criterion
   `IsUnit (saddleBlockMatrix A B) ↔ Disjoint (kerSubspace A) (kerSubspace B)` for positive
   semidefinite `A` and full-row-rank `B`, and nonemptiness/nonzero-weight consequences when `A`
   is singular.
4. **Minimum principal angle between subspaces** (`Submodule.minPrincipalAngle`): defined via
   `Real.arccos ‖V.starProjection ∘L U.starProjection‖ ∈ [0, π / 2]`, symmetry, connection to
   `Submodule.principalCosines`, strict acute cosine bound `Real.cos (U.minPrincipalAngle V) < 1`
   for disjoint finite-dimensional subspaces, orthogonal-complement invariance under complementary
   dimensions or double disjointness, and the orthonormal-column matrix bridge
   `Real.cos ((rangeSubspace U).minPrincipalAngle (rangeSubspace V)) = ‖Uᵀ * V‖`.
5. **Non-vacuity and sharpness witnesses**: concrete non-diagonal `Fin 3` / `Fin 2` singular-block
   saddle-point system verifying `PosSemidef.minPosEigenvalue`, `Submodule.minPrincipalAngle`,
   `Bᵀ.minSingularValue`, and `PosSemidef.isUnit_saddleBlockMatrix_iff_disjoint_ker`, paired with
   a singular non-disjoint kernel sharpness counterexample.

## Main declarations

- Saddle-point block matrices: `Matrix.saddleBlockMatrix`, `Matrix.saddleBlockMatrix_def`,
  `Matrix.saddleBlockMatrix_apply₁₁`, `Matrix.saddleBlockMatrix_apply₁₂`,
  `Matrix.saddleBlockMatrix_apply₂₁`, `Matrix.saddleBlockMatrix_apply₂₂`,
  `Matrix.saddleBlockMatrix_eq_stabilizedSaddleMatrix`, `Matrix.isSymm_saddleBlockMatrix`,
  `Matrix.isHermitian_saddleBlockMatrix`, `Matrix.saddleBlockMatrix_mulVec_sumElim`,
  `Matrix.augSaddleBlockMatrix`, `Matrix.augSaddleBlockMatrix_def`,
  `Matrix.augSaddleBlockMatrix_apply₁₁`, `Matrix.augSaddleBlockMatrix_apply₁₂`,
  `Matrix.augSaddleBlockMatrix_apply₂₁`, `Matrix.augSaddleBlockMatrix_apply₂₂`,
  `Matrix.augSaddleBlockMatrix_zero`, `Matrix.isSymm_augSaddleBlockMatrix`,
  `Matrix.isHermitian_augSaddleBlockMatrix`.
- Singular-value and extremal-eigenvalue bridges: `Matrix.transpose_minSingularValue_eq`,
  `Matrix.transpose_minSingularValue_pos_of_hasFullRowRank`,
  `Matrix.sq_transpose_minSingularValue_eq_minEigenvalue`,
  `Matrix.l2OpNorm_eq_singularValues_zero`, `Matrix.l2OpNorm_transpose`,
  `Matrix.sq_l2OpNorm_eq_maxEigenvalue`, `Matrix.l2OpNorm_pos_of_hasFullRowRank`,
  `Matrix.PosSemidef.rank_le_card`, `Matrix.PosSemidef.minPosEigenvalue`,
  `Matrix.PosSemidef.minPosEigenvalue_def`, `Matrix.PosSemidef.minPosEigenvalue_pos`,
  `Matrix.PosSemidef.isLeast_pos_spectrum_minPosEigenvalue`,
  `Matrix.PosSemidef.minPosEigenvalue_le_of_mem_spectrum_pos`,
  `Matrix.PosSemidef.minPosEigenvalue_eq_minEigenvalue_of_rank_eq_card`,
  `Matrix.PosSemidef.minPosEigenvalue_congr`,
  `Matrix.IsHermitian.mem_spectrum_real_iff_exists_eigenvalues₀`,
  `Matrix.IsHermitian.mem_spectrum_real_iff_exists_mulVec_eq_smul`,
  `Matrix.IsHermitian.minEigenvalue_le_of_mem_spectrum`,
  `Matrix.IsHermitian.le_maxEigenvalue_of_mem_spectrum`,
  `Matrix.IsHermitian.inv_mem_spectrum_of_isUnit`.
- Range/kernel subspaces and saddle-point invertibility: `Matrix.rangeSubspace`,
  `Matrix.kerSubspace`, `Matrix.rangeSubspace_def`, `Matrix.kerSubspace_def`,
  `Matrix.mem_rangeSubspace_iff`, `Matrix.mem_kerSubspace_iff`,
  `Matrix.mem_rangeSubspace_iff_exists_mulVec`, `Matrix.mem_kerSubspace_iff_mulVec`,
  `Matrix.rangeSubspace_transpose_orthogonal_eq_kerSubspace`,
  `Matrix.kerSubspace_orthogonal_eq_rangeSubspace_transpose`,
  `Matrix.IsSymm.rangeSubspace_eq_kerSubspace_orthogonal`, `Matrix.finrank_rangeSubspace`,
  `Matrix.finrank_kerSubspace`, `Matrix.HasFullRowRank.rank_eq_card`,
  `Matrix.HasFullRowRank.card_le`, `Matrix.disjoint_rangeSubspace_iff_disjoint_kerSubspace`,
  `Matrix.PosSemidef.isUnit_saddleBlockMatrix_iff_disjoint_ker`,
  `Matrix.nonempty_of_not_isUnit_of_isUnit_saddleBlockMatrix`,
  `Matrix.ne_zero_of_not_isUnit_of_posDef_add_transpose_mul`.
- Minimum principal angle: `Submodule.minPrincipalAngle`, `Submodule.minPrincipalAngle_def`,
  `Submodule.minPrincipalAngle_comm`, `Submodule.minPrincipalAngle_nonneg`,
  `Submodule.minPrincipalAngle_le_pi_div_two`, `Submodule.cos_minPrincipalAngle_eq_opNorm`,
  `Submodule.cos_minPrincipalAngle_nonneg`, `Submodule.cos_minPrincipalAngle_le_one`,
  `Submodule.cos_minPrincipalAngle_eq_principalCosines_zero`,
  `Submodule.cos_minPrincipalAngle_lt_one_of_disjoint`,
  `Submodule.one_sub_cos_minPrincipalAngle_pos_of_disjoint`,
  `Submodule.minPrincipalAngle_orthogonal_eq_of_finrank_add_eq`,
  `Submodule.cos_minPrincipalAngle_orthogonal_eq`,
  `Matrix.IsSymm.minPrincipalAngle_kerSubspace_eq_rangeSubspace`,
  `Matrix.cos_minPrincipalAngle_rangeSubspace_eq_l2OpNorm_transpose_mul`.
- Non-vacuity and sharpness witnesses: `Matrix.saddleBlockMatrix_finThree_finTwo_witness`,
  `Matrix.not_isUnit_saddleBlockMatrix_finThree_finTwo_witness`.

## Source correspondence

Corresponds to `eig22-arxiv.tex` (`arXiv:2205.15430v1`):
- `\label{sec:intro}`, `\label{eq:sp-system}`, `\label{eq:defK}`: `Matrix.saddleBlockMatrix`,
  extremal eigenvalue and singular-value notation (`Matrix.transpose_minSingularValue_eq`,
  `Matrix.PosSemidef.minPosEigenvalue`), and standing saddle-point nonsingularity
  (`Matrix.PosSemidef.isUnit_saddleBlockMatrix_iff_disjoint_ker`,
  `Matrix.nonempty_of_not_isUnit_of_isUnit_saddleBlockMatrix`).
- `\label{sec:bnd_general}`, `\label{eq:def_kw}`: `Matrix.augSaddleBlockMatrix`,
  `Matrix.ne_zero_of_not_isUnit_of_posDef_add_transpose_mul`, and
  `Matrix.IsHermitian.inv_mem_spectrum_of_isUnit`.
- `\label{sec:bnd_gamma}`, `\label{sec:bnd_mrd}`, `\label{lem:rho_val}`,
  `\label{cor:mrd_kernels_bnd}`: `Matrix.rangeSubspace`, `Matrix.kerSubspace`,
  `Submodule.minPrincipalAngle`, `Submodule.cos_minPrincipalAngle_lt_one_of_disjoint`,
  `Submodule.minPrincipalAngle_orthogonal_eq_of_finrank_add_eq`,
  `Submodule.cos_minPrincipalAngle_orthogonal_eq`, and
  `Matrix.cos_minPrincipalAngle_rangeSubspace_eq_l2OpNorm_transpose_mul`.
-/

public section

namespace Papers.arxiv_2205_15430

open Matrix Submodule
open scoped InnerProductSpace Matrix.Norms.L2Operator

/-! ### 1. Saddle-Point and Augmented Saddle-Point Block Matrices -/

section SaddleBlockMatrices

variable {n m : Type*}

/-- Unstabilized symmetric $2 \times 2$ saddle-point block matrix
$\mathcal{K} = \begin{bmatrix} A & B^T \\ B & 0 \end{bmatrix}$. -/
def saddleBlockMatrix (A : Matrix n n ℝ) (B : Matrix m n ℝ) : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  fromBlocks A Bᵀ B 0

/-- Definitional unfolding of `Matrix.saddleBlockMatrix`. -/
theorem saddleBlockMatrix_def (A : Matrix n n ℝ) (B : Matrix m n ℝ) :
    saddleBlockMatrix A B = fromBlocks A Bᵀ B 0 := by rfl

@[simp, grind =]
theorem saddleBlockMatrix_apply₁₁ (A : Matrix n n ℝ) (B : Matrix m n ℝ) (i j : n) :
    saddleBlockMatrix A B (Sum.inl i) (Sum.inl j) = A i j := by rfl

@[simp, grind =]
theorem saddleBlockMatrix_apply₁₂ (A : Matrix n n ℝ) (B : Matrix m n ℝ) (i : n) (j : m) :
    saddleBlockMatrix A B (Sum.inl i) (Sum.inr j) = B j i := by rfl

@[simp, grind =]
theorem saddleBlockMatrix_apply₂₁ (A : Matrix n n ℝ) (B : Matrix m n ℝ) (i : m) (j : n) :
    saddleBlockMatrix A B (Sum.inr i) (Sum.inl j) = B i j := by rfl

@[simp, grind =]
theorem saddleBlockMatrix_apply₂₂ (A : Matrix n n ℝ) (B : Matrix m n ℝ) (i j : m) :
    saddleBlockMatrix A B (Sum.inr i) (Sum.inr j) = 0 := by rfl

/-- `Matrix.saddleBlockMatrix A B` agrees with `Matrix.stabilizedSaddleMatrix A B 0`. -/
theorem saddleBlockMatrix_eq_stabilizedSaddleMatrix (A : Matrix n n ℝ) (B : Matrix m n ℝ) :
    saddleBlockMatrix A B = stabilizedSaddleMatrix A B 0 := by
  rw [saddleBlockMatrix_def, stabilizedSaddleMatrix_def, neg_zero]

/-- If `A` is symmetric, then `saddleBlockMatrix A B` is symmetric. -/
theorem isSymm_saddleBlockMatrix {A : Matrix n n ℝ} (hA : A.IsSymm) (B : Matrix m n ℝ) :
    (saddleBlockMatrix A B).IsSymm := by
  rw [saddleBlockMatrix_eq_stabilizedSaddleMatrix]
  exact isSymm_stabilizedSaddleMatrix hA isSymm_zero B

/-- If `A` is Hermitian (symmetric over `ℝ`), then `saddleBlockMatrix A B` is Hermitian. -/
theorem isHermitian_saddleBlockMatrix {A : Matrix n n ℝ} (hA : A.IsHermitian)
    (B : Matrix m n ℝ) : (saddleBlockMatrix A B).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_saddleBlockMatrix (isHermitian_iff_isSymm.mp hA) B)

/-- Block matrix-vector multiplication for `saddleBlockMatrix A B`. -/
theorem saddleBlockMatrix_mulVec_sumElim [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix m n ℝ) (x : n → ℝ) (y : m → ℝ) :
    saddleBlockMatrix A B *ᵥ Sum.elim x y = Sum.elim (A *ᵥ x + Bᵀ *ᵥ y) (B *ᵥ x) := by
  rw [saddleBlockMatrix_eq_stabilizedSaddleMatrix, stabilizedSaddleMatrix_mulVec_sumElim,
    zero_mulVec, sub_zero]

section AugmentedSaddleBlock

variable [Fintype m]

/-- Augmented $2 \times 2$ saddle-point block matrix
$\mathcal{K}(W) = \begin{bmatrix} A + B^T W B & B^T \\ B & 0 \end{bmatrix}$. -/
def augSaddleBlockMatrix (A : Matrix n n ℝ) (B : Matrix m n ℝ) (W : Matrix m m ℝ) :
    Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  saddleBlockMatrix (A + Bᵀ * W * B) B

/-- Definitional unfolding of `Matrix.augSaddleBlockMatrix`. -/
theorem augSaddleBlockMatrix_def (A : Matrix n n ℝ) (B : Matrix m n ℝ) (W : Matrix m m ℝ) :
    augSaddleBlockMatrix A B W = saddleBlockMatrix (A + Bᵀ * W * B) B := by rfl

@[simp, grind =]
theorem augSaddleBlockMatrix_apply₁₁ (A : Matrix n n ℝ) (B : Matrix m n ℝ) (W : Matrix m m ℝ)
    (i j : n) :
    augSaddleBlockMatrix A B W (Sum.inl i) (Sum.inl j) = (A + Bᵀ * W * B) i j := by rfl

@[simp, grind =]
theorem augSaddleBlockMatrix_apply₁₂ (A : Matrix n n ℝ) (B : Matrix m n ℝ) (W : Matrix m m ℝ)
    (i : n) (j : m) :
    augSaddleBlockMatrix A B W (Sum.inl i) (Sum.inr j) = B j i := by rfl

@[simp, grind =]
theorem augSaddleBlockMatrix_apply₂₁ (A : Matrix n n ℝ) (B : Matrix m n ℝ) (W : Matrix m m ℝ)
    (i : m) (j : n) :
    augSaddleBlockMatrix A B W (Sum.inr i) (Sum.inl j) = B i j := by rfl

@[simp, grind =]
theorem augSaddleBlockMatrix_apply₂₂ (A : Matrix n n ℝ) (B : Matrix m n ℝ) (W : Matrix m m ℝ)
    (i j : m) :
    augSaddleBlockMatrix A B W (Sum.inr i) (Sum.inr j) = 0 := by rfl

/-- At zero weight matrix `W = 0`, `augSaddleBlockMatrix A B 0` reduces to
`saddleBlockMatrix A B`. -/
@[simp, grind =]
theorem augSaddleBlockMatrix_zero (A : Matrix n n ℝ) (B : Matrix m n ℝ) :
    augSaddleBlockMatrix A B 0 = saddleBlockMatrix A B := by
  rw [augSaddleBlockMatrix_def, Matrix.mul_zero, Matrix.zero_mul, add_zero]

/-- If `A` and `W` are symmetric, then `augSaddleBlockMatrix A B W` is symmetric. -/
theorem isSymm_augSaddleBlockMatrix {A : Matrix n n ℝ} {W : Matrix m m ℝ}
    (hA : A.IsSymm) (hW : W.IsSymm) (B : Matrix m n ℝ) :
    (augSaddleBlockMatrix A B W).IsSymm := by
  refine isSymm_saddleBlockMatrix ?_ B
  rw [Matrix.IsSymm, transpose_add, transpose_mul, transpose_mul, transpose_transpose,
    hA.eq, hW.eq, Matrix.mul_assoc]

/-- If `A` and `W` are Hermitian, then `augSaddleBlockMatrix A B W` is Hermitian. -/
theorem isHermitian_augSaddleBlockMatrix {A : Matrix n n ℝ} {W : Matrix m m ℝ}
    (hA : A.IsHermitian) (hW : W.IsHermitian) (B : Matrix m n ℝ) :
    (augSaddleBlockMatrix A B W).IsHermitian :=
  isHermitian_iff_isSymm.mpr
    (isSymm_augSaddleBlockMatrix (isHermitian_iff_isSymm.mp hA) (isHermitian_iff_isSymm.mp hW) B)

end AugmentedSaddleBlock

end SaddleBlockMatrices

/-! ### 2. Singular-Value, Spectral-Norm, and Extremal-Eigenvalue Bridges -/

section SingularValuesAndNorms

private lemma maxEigenvalue_congr {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {A₁ A₂ : Matrix m m ℝ} (h : A₁ = A₂) (h₁ : A₁.IsHermitian) (h₂ : A₂.IsHermitian) :
    h₁.maxEigenvalue = h₂.maxEigenvalue := by
  subst h; rfl

variable {m n : Type*} [Fintype m] [Fintype n]

/-- For a real rectangular matrix `B : Matrix m n ℝ`, the domain-minimum singular value
`Bᵀ.minSingularValue` equals `B.toEuclideanLin.singularValues (Fintype.card m - 1)`. -/
theorem transpose_minSingularValue_eq [DecidableEq m] [DecidableEq n] (B : Matrix m n ℝ) :
    Bᵀ.minSingularValue = B.toEuclideanLin.singularValues (Fintype.card m - 1) := by
  have hadj : Bᵀ.toEuclideanLin = LinearMap.adjoint B.toEuclideanLin := by
    rw [← conjTranspose_eq_transpose_of_trivial, toEuclideanLin_conjTranspose_eq_adjoint]
  rw [minSingularValue_def, hadj, LinearMap.singularValues_adjoint]

/-- On a nonempty row index type `m`, if `B : Matrix m n ℝ` has full row rank then
`0 < Bᵀ.minSingularValue`. -/
theorem transpose_minSingularValue_pos_of_hasFullRowRank [DecidableEq m] [Nonempty m]
    {B : Matrix m n ℝ} (hB : B.HasFullRowRank) : 0 < Bᵀ.minSingularValue := by
  rw [minSingularValue_pos_iff]
  refine ⟨‹Nonempty m›, fun x y hxy ↦ ?_⟩
  apply WithLp.ofLp_injective 2
  exact hB.transpose_mulVec_injective (congrArg (WithLp.ofLp (p := 2)) hxy)

/-- On a nonempty row index type `m`, the square of `Bᵀ.minSingularValue` equals the minimum
eigenvalue of the row Gram matrix `B * Bᴴ` (`= B * Bᵀ`). -/
theorem sq_transpose_minSingularValue_eq_minEigenvalue [DecidableEq m] [Nonempty m]
    (B : Matrix m n ℝ) :
    Bᵀ.minSingularValue ^ 2 = (isHermitian_mul_conjTranspose_self B).minEigenvalue := by
  classical
  let k : Fin (Fintype.card m) := ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hgram : B * Bᴴ = (Bᵀ)ᴴ * Bᵀ := by
    simp [conjTranspose_eq_transpose_of_trivial]
  have hcongr : (isHermitian_mul_conjTranspose_self B).minEigenvalue =
      (isHermitian_conjTranspose_mul_self Bᵀ).minEigenvalue :=
    IsHermitian.minEigenvalue_congr hgram _ _
  rw [hcongr, IsHermitian.minEigenvalue_eq_eigenvalues₀_last, minSingularValue_def]
  have hcomp : ((Bᵀ)ᴴ * Bᵀ).toEuclideanLin =
      LinearMap.adjoint Bᵀ.toEuclideanLin ∘ₗ Bᵀ.toEuclideanLin := by
    ext x
    have hmul : ((Bᵀ)ᴴ * Bᵀ).toEuclideanLin x = ((Bᵀ)ᴴ).toEuclideanLin (Bᵀ.toEuclideanLin x) := by
      apply WithLp.ofLp_injective 2
      change ((Bᵀ)ᴴ * Bᵀ) *ᵥ x.ofLp = (Bᵀ)ᴴ *ᵥ (Bᵀ *ᵥ x.ofLp)
      rw [Matrix.mulVec_mulVec]
    rw [hmul, toEuclideanLin_conjTranspose_eq_adjoint]
    rfl
  have hsq := Bᵀ.toEuclideanLin.sq_singularValues_fin
    (finrank_euclideanSpace (𝕜 := ℝ) (ι := m)) k
  rw [show k.val = Fintype.card m - 1 from rfl] at hsq
  rw [hsq]
  have heig := LinearMap.IsSymmetric.eigenvalues_congr hcomp.symm
    Bᵀ.toEuclideanLin.isSymmetric_adjoint_comp_self
    (isSymmetric_toEuclideanLin_iff.mpr (isHermitian_conjTranspose_mul_self Bᵀ))
    (finrank_euclideanSpace (𝕜 := ℝ) (ι := m))
  simpa only [Matrix.IsHermitian.eigenvalues₀] using congrFun heig k

/-- Under `Matrix.Norms.L2Operator`, the Euclidean operator norm `‖B‖` of `B : Matrix m n ℝ`
equals its largest singular value `B.toEuclideanLin.singularValues 0`. -/
theorem l2OpNorm_eq_singularValues_zero [DecidableEq n] (B : Matrix m n ℝ) :
    ‖B‖ = B.toEuclideanLin.singularValues 0 :=
  l2_opNorm_eq_singularValues_zero B

/-- Under `Matrix.Norms.L2Operator`, transposing a real rectangular matrix preserves its Euclidean
operator norm: `‖Bᵀ‖ = ‖B‖`. -/
@[simp, grind =]
theorem l2OpNorm_transpose [DecidableEq m] [DecidableEq n] (B : Matrix m n ℝ) :
    ‖Bᵀ‖ = ‖B‖ := by
  have hadj : Bᵀ.toEuclideanLin = LinearMap.adjoint B.toEuclideanLin := by
    rw [← conjTranspose_eq_transpose_of_trivial, toEuclideanLin_conjTranspose_eq_adjoint]
  rw [l2_opNorm_eq_singularValues_zero, l2_opNorm_eq_singularValues_zero, hadj,
    LinearMap.singularValues_adjoint]

/-- On a nonempty row index type `m`, `‖B‖ ^ 2` equals the maximum eigenvalue of `B * Bᴴ`
(`= B * Bᵀ`). -/
theorem sq_l2OpNorm_eq_maxEigenvalue [DecidableEq m] [DecidableEq n] [Nonempty m]
    (B : Matrix m n ℝ) :
    ‖B‖ ^ 2 = (isHermitian_mul_conjTranspose_self B).maxEigenvalue := by
  have hgram : B * Bᴴ = (Bᵀ)ᴴ * Bᵀ := by
    simp [conjTranspose_eq_transpose_of_trivial]
  have hcongr : (isHermitian_mul_conjTranspose_self B).maxEigenvalue =
      (isHermitian_conjTranspose_mul_self Bᵀ).maxEigenvalue :=
    maxEigenvalue_congr hgram _ _
  rw [← l2OpNorm_transpose B, l2_opNorm_sq_eq_eigenvalues₀_conjTranspose_mul_self Bᵀ, hcongr,
    IsHermitian.maxEigenvalue_def]

/-- On a nonempty row index type `m`, if `B : Matrix m n ℝ` has full row rank then `0 < ‖B‖`. -/
theorem l2OpNorm_pos_of_hasFullRowRank [DecidableEq n] [Nonempty m] {B : Matrix m n ℝ}
    (hB : B.HasFullRowRank) : 0 < ‖B‖ := by
  classical
  calc 0 < Bᵀ.minSingularValue := transpose_minSingularValue_pos_of_hasFullRowRank hB
    _ ≤ ‖Bᵀ‖ := Bᵀ.minSingularValue_le_opNorm
    _ = ‖B‖ := l2OpNorm_transpose B

end SingularValuesAndNorms

/-- The rank of a positive-semidefinite matrix `A : Matrix n n ℝ` is at most `Fintype.card n`. -/
theorem PosSemidef.rank_le_card {n : Type*} [Fintype n] {A : Matrix n n ℝ} (hA : A.PosSemidef) :
    A.rank ≤ Fintype.card n := by
  classical
  rw [hA.isHermitian.rank_eq_card_non_zero_eigenvalues₀]
  exact (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin _)

section MinPosEigenvalue

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Smallest strictly positive eigenvalue $\mu_{\min}^+(A)$ of a nonzero positive-semidefinite
real matrix `A : Matrix n n ℝ`, defined as `hA.isHermitian.eigenvalues₀ ⟨A.rank - 1, _⟩`. -/
noncomputable def PosSemidef.minPosEigenvalue {A : Matrix n n ℝ} (hA : A.PosSemidef)
    (hAr : 0 < A.rank) : ℝ :=
  hA.isHermitian.eigenvalues₀
    ⟨A.rank - 1, (Nat.sub_lt hAr Nat.one_pos).trans_le (PosSemidef.rank_le_card hA)⟩

/-- Definitional unfolding of `PosSemidef.minPosEigenvalue`. -/
theorem PosSemidef.minPosEigenvalue_def {A : Matrix n n ℝ} (hA : A.PosSemidef)
    (hAr : 0 < A.rank) :
    PosSemidef.minPosEigenvalue hA hAr =
      hA.isHermitian.eigenvalues₀
        ⟨A.rank - 1, (Nat.sub_lt hAr Nat.one_pos).trans_le (PosSemidef.rank_le_card hA)⟩ := by
  rfl

/-- For any positive-semidefinite matrix `A` with `0 < A.rank`,
`0 < PosSemidef.minPosEigenvalue hA hAr`. -/
theorem PosSemidef.minPosEigenvalue_pos {A : Matrix n n ℝ} (hA : A.PosSemidef)
    (hAr : 0 < A.rank) : 0 < PosSemidef.minPosEigenvalue hA hAr := by
  let k : Fin (Fintype.card n) :=
    ⟨A.rank - 1, (Nat.sub_lt hAr Nat.one_pos).trans_le (PosSemidef.rank_le_card hA)⟩
  rw [PosSemidef.minPosEigenvalue_def]
  refine lt_of_le_of_ne (hA.eigenvalues₀_nonneg k) (fun hzero ↦ ?_)
  have hall : ∀ i : Fin (Fintype.card n), A.rank - 1 ≤ (i : ℕ) →
      hA.isHermitian.eigenvalues₀ i = 0 := fun i hi ↦
    le_antisymm
      ((hA.isHermitian.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hi)).trans_eq hzero.symm)
      (hA.eigenvalues₀_nonneg i)
  have hle : A.rank ≤ A.rank - 1 := (hA.rank_le_iff_eigenvalues₀_eq_zero (A.rank - 1)).mpr hall
  omega

/-- `PosSemidef.minPosEigenvalue hA hAr` is the least strictly positive element of
`spectrum ℝ A`. -/
theorem PosSemidef.isLeast_pos_spectrum_minPosEigenvalue {A : Matrix n n ℝ} (hA : A.PosSemidef)
    (hAr : 0 < A.rank) :
    IsLeast {lam ∈ spectrum ℝ A | 0 < lam} (PosSemidef.minPosEigenvalue hA hAr) := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  let k : Fin (Fintype.card n) :=
    ⟨A.rank - 1, (Nat.sub_lt hAr Nat.one_pos).trans_le (PosSemidef.rank_le_card hA)⟩
  refine ⟨⟨?_, PosSemidef.minPosEigenvalue_pos hA hAr⟩, ?_⟩
  · rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues]
    exact ⟨e k, by rw [hA.isHermitian.eigenvalues_apply_equivOfCardEq, minPosEigenvalue_def]⟩
  · rintro lam ⟨hmem, hpos⟩
    rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hmem
    obtain ⟨j, rfl⟩ := hmem
    have hj_eq : hA.isHermitian.eigenvalues j = hA.isHermitian.eigenvalues₀ (e.symm j) := by
      have h := hA.isHermitian.eigenvalues_apply_equivOfCardEq (e.symm j)
      rwa [Equiv.apply_symm_apply] at h
    rw [hj_eq] at hpos ⊢
    have hlt : ((e.symm j : Fin (Fintype.card n)) : ℕ) < A.rank := by
      by_contra hge
      have h0 := hA.eigenvalues₀_eq_zero_of_rank_le le_rfl (e.symm j) (Nat.le_of_not_lt hge)
      exact hpos.ne' h0
    have hkle : e.symm j ≤ k := Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt hlt)
    exact hA.isHermitian.eigenvalues₀_antitone hkle

/-- Every strictly positive element of `spectrum ℝ A` is bounded below by
`PosSemidef.minPosEigenvalue hA hAr`. -/
theorem PosSemidef.minPosEigenvalue_le_of_mem_spectrum_pos {A : Matrix n n ℝ} (hA : A.PosSemidef)
    (hAr : 0 < A.rank) {lam : ℝ} (hmem : lam ∈ spectrum ℝ A) (hpos : 0 < lam) :
    PosSemidef.minPosEigenvalue hA hAr ≤ lam :=
  (PosSemidef.isLeast_pos_spectrum_minPosEigenvalue hA hAr).2 ⟨hmem, hpos⟩

/-- When `A` has full rank `A.rank = Fintype.card n` on `[Nonempty n]`,
`PosSemidef.minPosEigenvalue hA hAr` coincides with `hA.isHermitian.minEigenvalue`. -/
theorem PosSemidef.minPosEigenvalue_eq_minEigenvalue_of_rank_eq_card [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) (hAr : 0 < A.rank) (hrank : A.rank = Fintype.card n) :
    PosSemidef.minPosEigenvalue hA hAr = hA.isHermitian.minEigenvalue := by
  rw [PosSemidef.minPosEigenvalue_def, IsHermitian.minEigenvalue_eq_eigenvalues₀_last]
  exact congrArg hA.isHermitian.eigenvalues₀ (Fin.ext (by simp [hrank]))

/-- Congruence invariance of `PosSemidef.minPosEigenvalue` under matrix equality. -/
theorem PosSemidef.minPosEigenvalue_congr {A₁ A₂ : Matrix n n ℝ} (h : A₁ = A₂)
    (hA₁ : A₁.PosSemidef) (hA₂ : A₂.PosSemidef) (hAr₁ : 0 < A₁.rank) (hAr₂ : 0 < A₂.rank) :
    PosSemidef.minPosEigenvalue hA₁ hAr₁ = PosSemidef.minPosEigenvalue hA₂ hAr₂ := by
  subst h; rfl

end MinPosEigenvalue

section RealHermitianSpectrum

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A real scalar `lam` belongs to `spectrum ℝ A` of a real symmetric (`IsHermitian`) matrix `A`
if and only if `lam` appears in the sorted eigenvalue list `hA.eigenvalues₀`. -/
theorem IsHermitian.mem_spectrum_real_iff_exists_eigenvalues₀ {A : Matrix n n ℝ}
    (hA : A.IsHermitian) {lam : ℝ} :
    lam ∈ spectrum ℝ A ↔ ∃ i : Fin (Fintype.card n), hA.eigenvalues₀ i = lam := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  rw [hA.spectrum_real_eq_range_eigenvalues, Set.mem_range]
  refine ⟨fun ⟨j, hj⟩ ↦ ⟨e.symm j, ?_⟩, fun ⟨i, hi⟩ ↦ ⟨e i, ?_⟩⟩
  · rw [← hA.eigenvalues_apply_equivOfCardEq, Equiv.apply_symm_apply, hj]
  · rw [hA.eigenvalues_apply_equivOfCardEq, hi]

/-- A real scalar `lam` belongs to `spectrum ℝ A` of a real symmetric (`IsHermitian`) matrix `A`
if and only if `A` admits a nonzero real eigenvector `v : n → ℝ` with `A *ᵥ v = lam • v`. -/
theorem IsHermitian.mem_spectrum_real_iff_exists_mulVec_eq_smul {A : Matrix n n ℝ}
    (hA : A.IsHermitian) {lam : ℝ} :
    lam ∈ spectrum ℝ A ↔ ∃ v : n → ℝ, v ≠ 0 ∧ A *ᵥ v = lam • v := by
  constructor
  · intro hmem
    rw [hA.spectrum_real_eq_range_eigenvalues] at hmem
    obtain ⟨i, rfl⟩ := hmem
    refine ⟨(hA.eigenvectorBasis i).ofLp, ?_, ?_⟩
    · intro h0
      have hnorm := hA.eigenvectorBasis.norm_eq_one i
      rw [show hA.eigenvectorBasis i = 0 from WithLp.ofLp_injective 2 h0, norm_zero] at hnorm
      exact zero_ne_one hnorm
    · simpa using hA.mulVec_eigenvectorBasis i
  · rintro ⟨v, hv_ne, hv_eig⟩
    rw [spectrum.mem_iff]
    intro hu
    obtain ⟨M, hM⟩ := hu
    have hzero : (algebraMap ℝ (Matrix n n ℝ) lam - A) *ᵥ v = 0 := by
      rw [Algebra.algebraMap_eq_smul_one, sub_mulVec, smul_mulVec, one_mulVec, hv_eig, sub_self]
    have hv0 : v = 0 := by
      calc v = (1 : Matrix n n ℝ) *ᵥ v := (one_mulVec v).symm
        _ = ((↑M⁻¹ : Matrix n n ℝ) * ↑M) *ᵥ v := by rw [Units.inv_mul]
        _ = (↑M⁻¹ : Matrix n n ℝ) *ᵥ ((algebraMap ℝ (Matrix n n ℝ) lam - A) *ᵥ v) := by
          rw [hM, mulVec_mulVec]
        _ = 0 := by rw [hzero, mulVec_zero]
    exact hv_ne hv0

/-- Every element of `spectrum ℝ A` is at least `hA.minEigenvalue`. -/
theorem IsHermitian.minEigenvalue_le_of_mem_spectrum [Nonempty n] {A : Matrix n n ℝ}
    (hA : A.IsHermitian) {lam : ℝ} (hmem : lam ∈ spectrum ℝ A) :
    hA.minEigenvalue ≤ lam := by
  obtain ⟨i, rfl⟩ := (IsHermitian.mem_spectrum_real_iff_exists_eigenvalues₀ hA).mp hmem
  exact hA.minEigenvalue_le_eigenvalues₀ i

/-- Every element of `spectrum ℝ A` is at most `hA.maxEigenvalue`. -/
theorem IsHermitian.le_maxEigenvalue_of_mem_spectrum [Nonempty n] {A : Matrix n n ℝ}
    (hA : A.IsHermitian) {lam : ℝ} (hmem : lam ∈ spectrum ℝ A) :
    lam ≤ hA.maxEigenvalue := by
  obtain ⟨i, rfl⟩ := (IsHermitian.mem_spectrum_real_iff_exists_eigenvalues₀ hA).mp hmem
  exact hA.eigenvalues₀_le_maxEigenvalue i

/-- If `K : Matrix n n ℝ` is Hermitian and invertible and `lam ∈ spectrum ℝ K`, then `lam ≠ 0`
and `lam⁻¹ ∈ spectrum ℝ K⁻¹`. -/
theorem IsHermitian.inv_mem_spectrum_of_isUnit {K : Matrix n n ℝ} (hK : K.IsHermitian)
    (hu : IsUnit K) {lam : ℝ} (hlam : lam ∈ spectrum ℝ K) :
    lam ≠ 0 ∧ lam⁻¹ ∈ spectrum ℝ K⁻¹ := by
  obtain ⟨v, hv_ne, hv_eig⟩ := (IsHermitian.mem_spectrum_real_iff_exists_mulVec_eq_smul hK).mp hlam
  have hdet : IsUnit K.det := (K.isUnit_iff_isUnit_det).mp hu
  have hK_inv : K⁻¹.IsHermitian := by
    rw [isHermitian_iff_isSymm, Matrix.IsSymm, transpose_nonsing_inv,
      (isHermitian_iff_isSymm.mp hK).eq]
  have hlam_ne : lam ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hv_eig
    have hv0 : v = 0 := by
      calc v = (K⁻¹ * K) *ᵥ v := by rw [nonsing_inv_mul K hdet, one_mulVec]
        _ = K⁻¹ *ᵥ (K *ᵥ v) := (mulVec_mulVec v K⁻¹ K).symm
        _ = 0 := by rw [hv_eig, mulVec_zero]
    exact hv_ne hv0
  refine ⟨hlam_ne,
    (IsHermitian.mem_spectrum_real_iff_exists_mulVec_eq_smul hK_inv).mpr ⟨v, hv_ne, ?_⟩⟩
  have hmul : lam • (K⁻¹ *ᵥ v) = v := by
    calc lam • (K⁻¹ *ᵥ v) = K⁻¹ *ᵥ (lam • v) := (mulVec_smul K⁻¹ lam v).symm
      _ = K⁻¹ *ᵥ (K *ᵥ v) := by rw [hv_eig]
      _ = (K⁻¹ * K) *ᵥ v := mulVec_mulVec v K⁻¹ K
      _ = v := by rw [nonsing_inv_mul K hdet, one_mulVec]
  calc K⁻¹ *ᵥ v = lam⁻¹ • (lam • (K⁻¹ *ᵥ v)) := by rw [smul_smul, inv_mul_cancel₀ hlam_ne, one_smul]
    _ = lam⁻¹ • v := by rw [hmul]

end RealHermitianSpectrum

/-! ### 3. Range/Kernel Subspaces and Saddle-Point Invertibility -/

/-- In a finite-dimensional real inner product space, two subspaces `U` and `V` of complementary
dimensions (`finrank U + finrank V = finrank E`) are disjoint if and only if their orthogonal
complements `Uᗮ` and `Vᗮ` are disjoint. -/
private lemma disjoint_iff_disjoint_orthogonal_of_finrank_add_eq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (U V : Submodule ℝ E) (hdim : Module.finrank ℝ U + Module.finrank ℝ V = Module.finrank ℝ E) :
    Disjoint U V ↔ Disjoint Uᗮ Vᗮ := by
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq U V
  have hsup_orth : Uᗮ ⊓ Vᗮ = (U ⊔ V)ᗮ := by
    ext x
    rw [Submodule.mem_inf, Submodule.mem_orthogonal, Submodule.mem_orthogonal,
      Submodule.mem_orthogonal]
    refine ⟨fun ⟨hU, hV⟩ z hz ↦ ?_, fun h ↦ ⟨fun u hu ↦ h u (Submodule.mem_sup_left hu),
      fun v hv ↦ h v (Submodule.mem_sup_right hv)⟩⟩
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hz
    rw [inner_add_left, hU u hu, hV v hv, add_zero]
  have hadd_orth := (U ⊔ V).finrank_add_finrank_orthogonal
  rw [disjoint_iff, disjoint_iff, hsup_orth, ← Submodule.finrank_eq_zero,
    ← Submodule.finrank_eq_zero]
  omega

section RangeSubspaceBasic

variable {n m : Type*} [Fintype m] [DecidableEq m]

/-- Euclidean column space $\mathrm{range}(M) \subseteq \mathbb{R}^n$ of a real matrix
`M : Matrix n m ℝ`. -/
noncomputable def rangeSubspace (M : Matrix n m ℝ) : Submodule ℝ (EuclideanSpace ℝ n) :=
  LinearMap.range M.toEuclideanLin

/-- Definitional unfolding of `Matrix.rangeSubspace`. -/
theorem rangeSubspace_def (M : Matrix n m ℝ) :
    rangeSubspace M = LinearMap.range M.toEuclideanLin := by rfl

@[simp, grind =]
theorem mem_rangeSubspace_iff {M : Matrix n m ℝ} {x : EuclideanSpace ℝ n} :
    x ∈ rangeSubspace M ↔ ∃ y : EuclideanSpace ℝ m, M.toEuclideanLin y = x :=
  LinearMap.mem_range

/-- Coordinate `mulVec` characterization of membership in `Matrix.rangeSubspace`. -/
theorem mem_rangeSubspace_iff_exists_mulVec {M : Matrix n m ℝ} {x : EuclideanSpace ℝ n} :
    x ∈ rangeSubspace M ↔ ∃ y : m → ℝ, M *ᵥ y = x.ofLp := by
  rw [mem_rangeSubspace_iff]
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨y.ofLp, congrArg (WithLp.ofLp (p := 2)) hy⟩,
    fun ⟨y, hy⟩ ↦ ⟨WithLp.toLp 2 y, WithLp.ofLp_injective 2 hy⟩⟩

/-- The dimension of `rangeSubspace M` equals `M.rank`. -/
@[simp]
theorem finrank_rangeSubspace (M : Matrix n m ℝ) :
    Module.finrank ℝ (rangeSubspace M) = M.rank := by
  rw [rangeSubspace_def, ← M.rank_eq_finrank_range_toEuclideanLin]

end RangeSubspaceBasic

section KerSubspaceBasic

variable {n m : Type*} [Fintype n] [DecidableEq n]

/-- Euclidean null space $\ker(M) \subseteq \mathbb{R}^n$ of a real matrix `M : Matrix m n ℝ`. -/
noncomputable def kerSubspace (M : Matrix m n ℝ) : Submodule ℝ (EuclideanSpace ℝ n) :=
  LinearMap.ker M.toEuclideanLin

/-- Definitional unfolding of `Matrix.kerSubspace`. -/
theorem kerSubspace_def (M : Matrix m n ℝ) :
    kerSubspace M = LinearMap.ker M.toEuclideanLin := by rfl

@[simp, grind =]
theorem mem_kerSubspace_iff {M : Matrix m n ℝ} {x : EuclideanSpace ℝ n} :
    x ∈ kerSubspace M ↔ M.toEuclideanLin x = 0 :=
  LinearMap.mem_ker

/-- Coordinate `mulVec` characterization of membership in `Matrix.kerSubspace`. -/
theorem mem_kerSubspace_iff_mulVec {M : Matrix m n ℝ} {x : EuclideanSpace ℝ n} :
    x ∈ kerSubspace M ↔ M *ᵥ x.ofLp = 0 := by
  rw [mem_kerSubspace_iff]
  exact ⟨fun h ↦ congrArg (WithLp.ofLp (p := 2)) h, fun h ↦ WithLp.ofLp_injective 2 h⟩

/-- Rank-nullity dimension formula for `kerSubspace M`:
`Module.finrank ℝ (kerSubspace M) = Fintype.card n - M.rank`. -/
theorem finrank_kerSubspace (M : Matrix m n ℝ) :
    Module.finrank ℝ (kerSubspace M) = Fintype.card n - M.rank := by
  have h := LinearMap.finrank_range_add_finrank_ker M.toEuclideanLin
  rw [finrank_euclideanSpace, ← rangeSubspace_def, ← kerSubspace_def, finrank_rangeSubspace] at h
  omega

end KerSubspaceBasic

section RangeAndKerDuality

/-- Fundamental subspace duality `(rangeSubspace Mᵀ)ᗮ = kerSubspace M` in `EuclideanSpace ℝ n`. -/
theorem rangeSubspace_transpose_orthogonal_eq_kerSubspace {n m : Type*} [Fintype n]
    [DecidableEq n] [Fintype m] [DecidableEq m] (M : Matrix m n ℝ) :
    (rangeSubspace Mᵀ)ᗮ = kerSubspace M := by
  have hadj : Mᵀ.toEuclideanLin = LinearMap.adjoint M.toEuclideanLin := by
    rw [← conjTranspose_eq_transpose_of_trivial, toEuclideanLin_conjTranspose_eq_adjoint]
  ext x
  rw [Submodule.mem_orthogonal, mem_kerSubspace_iff]
  constructor
  · intro hx
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    have hmem : LinearMap.adjoint M.toEuclideanLin (M.toEuclideanLin x) ∈ rangeSubspace Mᵀ := by
      rw [mem_rangeSubspace_iff, hadj]
      exact ⟨M.toEuclideanLin x, rfl⟩
    have h0 := hx _ hmem
    rwa [LinearMap.adjoint_inner_left] at h0
  · intro hx z hz
    rw [mem_rangeSubspace_iff, hadj] at hz
    obtain ⟨y, rfl⟩ := hz
    rw [LinearMap.adjoint_inner_left, hx, inner_zero_right]

/-- Orthogonal complement of `kerSubspace M` equals `rangeSubspace Mᵀ`. -/
theorem kerSubspace_orthogonal_eq_rangeSubspace_transpose {n m : Type*} [Fintype n]
    [DecidableEq n] [Fintype m] [DecidableEq m] (M : Matrix m n ℝ) :
    (kerSubspace M)ᗮ = rangeSubspace Mᵀ := by
  rw [← rangeSubspace_transpose_orthogonal_eq_kerSubspace M, Submodule.orthogonal_orthogonal]

/-- For a symmetric matrix `A : Matrix n n ℝ`, `rangeSubspace A = (kerSubspace A)ᗮ`. -/
theorem IsSymm.rangeSubspace_eq_kerSubspace_orthogonal {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) :
    rangeSubspace A = (kerSubspace A)ᗮ := by
  rw [kerSubspace_orthogonal_eq_rangeSubspace_transpose, hA.eq]

/-- If `B : Matrix m n ℝ` has full row rank, then `B.rank = Fintype.card m`. -/
theorem HasFullRowRank.rank_eq_card {n m : Type*} [Fintype n] [Fintype m] {B : Matrix m n ℝ}
    (hB : B.HasFullRowRank) : B.rank = Fintype.card m := by
  classical
  have hsurj : Function.Surjective B.toEuclideanLin := fun y : EuclideanSpace ℝ m ↦ by
    obtain ⟨x, hx⟩ := hB.surjective_mulVec y.ofLp
    exact ⟨WithLp.toLp 2 x, WithLp.ofLp_injective 2 hx⟩
  rw [← finrank_rangeSubspace, rangeSubspace_def, LinearMap.range_eq_top.mpr hsurj, finrank_top,
    finrank_euclideanSpace]

/-- If `B : Matrix m n ℝ` has full row rank, then `Fintype.card m ≤ Fintype.card n`. -/
theorem HasFullRowRank.card_le {n m : Type*} [Fintype n] [Fintype m] {B : Matrix m n ℝ}
    (hB : B.HasFullRowRank) : Fintype.card m ≤ Fintype.card n := by
  classical
  have h := LinearMap.finrank_range_add_finrank_ker B.toEuclideanLin
  rw [finrank_euclideanSpace, ← rangeSubspace_def, finrank_rangeSubspace,
    HasFullRowRank.rank_eq_card hB] at h
  omega

/-- For symmetric `A : Matrix n n ℝ` and `B : Matrix m n ℝ` satisfying the complementary-rank
identity `A.rank + B.rank = Fintype.card n`, `rangeSubspace A` and `rangeSubspace Bᵀ` are disjoint
if and only if `kerSubspace A` and `kerSubspace B` are disjoint. -/
theorem disjoint_rangeSubspace_iff_disjoint_kerSubspace {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix m n ℝ} (hA : A.IsSymm)
    (hrank : A.rank + B.rank = Fintype.card n) :
    Disjoint (rangeSubspace A) (rangeSubspace Bᵀ) ↔ Disjoint (kerSubspace A) (kerSubspace B) := by
  have hBt : Bᵀ.rank = B.rank := rank_transpose B
  have hdim : Module.finrank ℝ (rangeSubspace A) + Module.finrank ℝ (rangeSubspace Bᵀ) =
      Module.finrank ℝ (EuclideanSpace ℝ n) := by
    rw [finrank_rangeSubspace, finrank_rangeSubspace, hBt, finrank_euclideanSpace, hrank]
  have hA_orth : (rangeSubspace A)ᗮ = kerSubspace A := by
    rw [IsSymm.rangeSubspace_eq_kerSubspace_orthogonal hA, Submodule.orthogonal_orthogonal]
  rw [disjoint_iff_disjoint_orthogonal_of_finrank_add_eq _ _ hdim, hA_orth,
    rangeSubspace_transpose_orthogonal_eq_kerSubspace]

end RangeAndKerDuality

section SaddleInvertibility

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

private lemma isUnit_matrix_iff_mulVec_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℝ) : IsUnit K ↔ ∀ z : ι → ℝ, K *ᵥ z = 0 → z = 0 := by
  let e := toEuclideanCLM (n := ι) (𝕜 := ℝ)
  have he : IsUnit K ↔ IsUnit (e K) :=
    ⟨fun h ↦ h.map e.toMonoidHom, fun h ↦ by simpa using h.map e.symm.toMonoidHom⟩
  rw [he, ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap, LinearMap.isUnit_iff_ker_eq_bot,
    coe_toEuclideanCLM_eq_toEuclideanLin, Submodule.eq_bot_iff]
  refine ⟨fun h z hz ↦ ?_, fun h x hx ↦ ?_⟩
  · have hlp : K.toEuclideanLin (WithLp.toLp 2 z) = 0 := WithLp.ofLp_injective 2 hz
    exact congrArg (WithLp.ofLp (p := 2)) (h (WithLp.toLp 2 z) hlp)
  · apply WithLp.ofLp_injective 2
    exact h x.ofLp (congrArg (WithLp.ofLp (p := 2)) hx)

/-- **Nonsingularity criterion for unstabilized saddle-point matrices**: when `A : Matrix n n ℝ`
is positive semidefinite and `B : Matrix m n ℝ` has full row rank, `saddleBlockMatrix A B` is
invertible if and only if `kerSubspace A` and `kerSubspace B` are disjoint. -/
theorem PosSemidef.isUnit_saddleBlockMatrix_iff_disjoint_ker
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} (hA : A.PosSemidef) (hB : B.HasFullRowRank) :
    IsUnit (saddleBlockMatrix A B) ↔ Disjoint (kerSubspace A) (kerSubspace B) := by
  rw [isUnit_matrix_iff_mulVec_eq_zero, disjoint_iff, Submodule.eq_bot_iff]
  constructor
  · intro hinj u hu
    rw [Submodule.mem_inf, mem_kerSubspace_iff_mulVec, mem_kerSubspace_iff_mulVec] at hu
    have hK : saddleBlockMatrix A B *ᵥ Sum.elim u.ofLp (0 : m → ℝ) = 0 := by
      rw [saddleBlockMatrix_mulVec_sumElim, hu.1, hu.2, mulVec_zero, add_zero]
      ext (_ | _) <;> rfl
    have hz := hinj _ hK
    apply WithLp.ofLp_injective 2
    ext i
    exact congrFun hz (Sum.inl i)
  · intro hdisj z hz
    let x : n → ℝ := z ∘ Sum.inl
    let y : m → ℝ := z ∘ Sum.inr
    have hz_eq : Sum.elim x y = z := Sum.elim_comp_inl_inr z
    rw [← hz_eq, saddleBlockMatrix_mulVec_sumElim] at hz
    have h1 : A *ᵥ x + Bᵀ *ᵥ y = 0 := by
      ext i; exact congrFun hz (Sum.inl i)
    have h2 : B *ᵥ x = 0 := by
      ext j; exact congrFun hz (Sum.inr j)
    have hBxy : x ⬝ᵥ (Bᵀ *ᵥ y) = 0 := by
      rw [dotProduct_mulVec, vecMul_transpose, h2, zero_dotProduct]
    have hAxx : star x ⬝ᵥ (A *ᵥ x) = 0 := by
      have h0 : x ⬝ᵥ (A *ᵥ x + Bᵀ *ᵥ y) = 0 := by rw [h1, dotProduct_zero]
      rw [dotProduct_add, hBxy, add_zero] at h0
      simpa only [star_trivial] using h0
    have hAx : A *ᵥ x = 0 := hA.dotProduct_mulVec_zero_iff.mp hAxx
    have hx_zero : WithLp.toLp 2 x = 0 := hdisj (WithLp.toLp 2 x)
      (Submodule.mem_inf.mpr ⟨mem_kerSubspace_iff_mulVec.mpr hAx,
        mem_kerSubspace_iff_mulVec.mpr h2⟩)
    have hx0 : x = 0 := congrArg (WithLp.ofLp (p := 2)) hx_zero
    rw [hx0, mulVec_zero, zero_add] at h1
    have hy0 : y = 0 := hB.transpose_mulVec_eq_zero_iff.mp h1
    rw [← hz_eq, hx0, hy0]
    ext (_ | _) <;> rfl

/-- If `A` is singular (`¬ IsUnit A`) while `saddleBlockMatrix A B` is invertible, then the
constraint row index type `m` is nonempty. -/
theorem nonempty_of_not_isUnit_of_isUnit_saddleBlockMatrix {A : Matrix n n ℝ}
    {B : Matrix m n ℝ} (hA : ¬ IsUnit A) (hK : IsUnit (saddleBlockMatrix A B)) :
    Nonempty m := by
  by_contra hm
  have : IsEmpty m := not_nonempty_iff.mp hm
  rw [isUnit_matrix_iff_mulVec_eq_zero] at hA hK
  push Not at hA
  obtain ⟨x, hx0, hx_ne⟩ := hA
  have hBx : B *ᵥ x = 0 := Subsingleton.elim _ _
  have hKz : saddleBlockMatrix A B *ᵥ Sum.elim x (0 : m → ℝ) = 0 := by
    rw [saddleBlockMatrix_mulVec_sumElim, hx0, hBx, mulVec_zero, add_zero]
    ext (_ | j)
    · rfl
    · exact IsEmpty.elim ‹IsEmpty m› j
  have hz := hK _ hKz
  exact hx_ne (funext fun i ↦ congrFun hz (Sum.inl i))

end SaddleInvertibility

/-- If `A` is singular (`¬ IsUnit A`) and the augmented leading block `A + Bᵀ * W * B` is positive
definite, then `W ≠ 0` and `Nonempty m`. -/
theorem ne_zero_of_not_isUnit_of_posDef_add_transpose_mul {n m : Type*} [Fintype n]
    [DecidableEq n] [Fintype m] {A : Matrix n n ℝ} {B : Matrix m n ℝ} {W : Matrix m m ℝ}
    (hA : ¬ IsUnit A) (hAW : (A + Bᵀ * W * B).PosDef) :
    W ≠ 0 ∧ Nonempty m := by
  have hW : W ≠ 0 := by
    rintro rfl
    rw [Matrix.mul_zero, Matrix.zero_mul, add_zero] at hAW
    exact hA hAW.isUnit
  refine ⟨hW, ?_⟩
  by_contra hm
  have : IsEmpty m := not_nonempty_iff.mp hm
  exact hW (Subsingleton.elim _ _)

/-! ### 4. Minimum Principal Angle Between Subspaces -/

section MinPrincipalAngle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (U V : Submodule ℝ E) [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]

/-- The minimum principal angle `Real.arccos ‖V.starProjection ∘L U.starProjection‖ ∈ [0, π / 2]`
between two real subspaces admitting orthogonal projections. -/
noncomputable def minPrincipalAngle : ℝ :=
  Real.arccos ‖V.starProjection ∘L U.starProjection‖

/-- Definitional unfolding of `minPrincipalAngle`. -/
theorem minPrincipalAngle_def :
    minPrincipalAngle U V = Real.arccos ‖V.starProjection ∘L U.starProjection‖ := by rfl

/-- Symmetry of the minimum principal angle. -/
theorem minPrincipalAngle_comm : minPrincipalAngle U V = minPrincipalAngle V U := by
  rw [minPrincipalAngle_def, minPrincipalAngle_def, norm_starProjection_comp_starProjection_comm]

/-- The minimum principal angle is nonnegative. -/
theorem minPrincipalAngle_nonneg : 0 ≤ minPrincipalAngle U V :=
  Real.arccos_nonneg _

/-- The minimum principal angle is at most `π / 2`. -/
theorem minPrincipalAngle_le_pi_div_two : minPrincipalAngle U V ≤ Real.pi / 2 :=
  Real.arccos_le_pi_div_two.mpr (norm_nonneg _)

/-- The cosine of `minPrincipalAngle U V` equals `‖V.starProjection ∘L U.starProjection‖`. -/
theorem cos_minPrincipalAngle_eq_opNorm :
    Real.cos (minPrincipalAngle U V) = ‖V.starProjection ∘L U.starProjection‖ := by
  have hle : ‖V.starProjection ∘L U.starProjection‖ ≤ 1 :=
    cosThetaMap_def U V ▸ norm_cosThetaMap_le_one U V
  exact Real.cos_arccos (by linarith [norm_nonneg (V.starProjection ∘L U.starProjection)]) hle

/-- The cosine of `minPrincipalAngle U V` is nonnegative. -/
theorem cos_minPrincipalAngle_nonneg : 0 ≤ Real.cos (minPrincipalAngle U V) := by
  rw [cos_minPrincipalAngle_eq_opNorm]
  exact norm_nonneg _

/-- The cosine of `minPrincipalAngle U V` is at most `1`. -/
theorem cos_minPrincipalAngle_le_one : Real.cos (minPrincipalAngle U V) ≤ 1 :=
  Real.cos_le_one _

end MinPrincipalAngle

section MinPrincipalAngleFiniteDim

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (U V : Submodule ℝ E)

/-- In finite dimension, `Real.cos (minPrincipalAngle U V)` equals the largest principal cosine
`U.principalCosines V 0`. -/
theorem cos_minPrincipalAngle_eq_principalCosines_zero :
    Real.cos (minPrincipalAngle U V) = U.principalCosines V 0 := by
  rw [principalCosines_def, ← ContinuousLinearMap.singularValue_eq_linearMap_singularValues,
    ContinuousLinearMap.singularValue_zero, coe_nnNorm, cosThetaMap_def,
    cos_minPrincipalAngle_eq_opNorm]

/-- In a finite-dimensional real inner product space, disjoint subspaces `U` and `V` satisfy
`Real.cos (minPrincipalAngle U V) < 1`. -/
theorem cos_minPrincipalAngle_lt_one_of_disjoint (h : Disjoint U V) :
    Real.cos (minPrincipalAngle U V) < 1 := by
  refine lt_of_le_of_ne (cos_minPrincipalAngle_le_one U V) (fun heq ↦ ?_)
  rw [cos_minPrincipalAngle_eq_principalCosines_zero, principalCosines_def] at heq
  let T : E →ₗ[ℝ] E := (U.cosThetaMap V : E →ₗ[ℝ] E)
  have hfin_pos : 0 < Module.finrank ℝ E := by
    by_contra hle
    have h0 := T.singularValues_of_finrank_le (Nat.eq_zero_of_not_pos hle).le
    exact zero_ne_one (h0.symm.trans heq)
  let v : E := T.rightSingularBasis ⟨0, hfin_pos⟩
  have hv_norm : ‖v‖ = 1 := T.rightSingularBasis.norm_eq_one ⟨0, hfin_pos⟩
  have hTv_norm : ‖V.starProjection (U.starProjection v)‖ = 1 := by
    simpa only [T, cosThetaMap_apply, ContinuousLinearMap.coe_coe, Fin.val_zero] using
      (T.norm_apply_rightSingularBasis ⟨0, hfin_pos⟩).trans heq
  have hvU_eq : v = U.starProjection v := by
    refine U.eq_starProjection_of_norm_le ?_
    calc ‖v‖ = 1 := hv_norm
      _ = ‖V.starProjection (U.starProjection v)‖ := hTv_norm.symm
      _ ≤ ‖U.starProjection v‖ := V.norm_starProjection_apply_le _
  have hvU : v ∈ U := hvU_eq ▸ U.starProjection_apply_mem v
  have hvV_eq : v = V.starProjection v := by
    refine V.eq_starProjection_of_norm_le ?_
    rw [← hvU_eq] at hTv_norm
    rw [hv_norm, hTv_norm]
  have hvV : v ∈ V := hvV_eq ▸ V.starProjection_apply_mem v
  have hv0 : v = 0 := disjoint_def.mp h v hvU hvV
  rw [hv0, norm_zero] at hv_norm
  exact zero_ne_one hv_norm

/-- In a finite-dimensional real inner product space, disjoint subspaces `U` and `V` satisfy
`0 < 1 - Real.cos (minPrincipalAngle U V)`. -/
theorem one_sub_cos_minPrincipalAngle_pos_of_disjoint (h : Disjoint U V) :
    0 < 1 - Real.cos (minPrincipalAngle U V) :=
  sub_pos.mpr (cos_minPrincipalAngle_lt_one_of_disjoint U V h)

/-- When `Module.finrank ℝ U + Module.finrank ℝ V = Module.finrank ℝ E`, passing to orthogonal
complements preserves the minimum principal angle:
`minPrincipalAngle Uᗮ Vᗮ = minPrincipalAngle U V`. -/
theorem minPrincipalAngle_orthogonal_eq_of_finrank_add_eq
    (hdim : Module.finrank ℝ U + Module.finrank ℝ V = Module.finrank ℝ E) :
    minPrincipalAngle Uᗮ Vᗮ = minPrincipalAngle U V := by
  have hU_dim : Module.finrank ℝ Uᗮ = Module.finrank ℝ V := by
    have hadd := U.finrank_add_finrank_orthogonal
    omega
  have hproj : Uᗮᗮ.starProjection = U.starProjection := by
    rw [starProjection_orthogonal' Uᗮ, starProjection_orthogonal' U, sub_sub_cancel]
  have hnorm : ‖Vᗮ.starProjection ∘L Uᗮ.starProjection‖ =
      ‖V.starProjection ∘L U.starProjection‖ :=
    calc ‖Vᗮ.starProjection ∘L Uᗮ.starProjection‖
        = Uᗮ.directedProjectionGap V := (directedProjectionGap_def Uᗮ V).symm
      _ = V.directedProjectionGap Uᗮ := directedProjectionGap_comm_of_finrank_eq Uᗮ V hU_dim
      _ = ‖Uᗮᗮ.starProjection ∘L V.starProjection‖ := directedProjectionGap_def V Uᗮ
      _ = ‖U.starProjection ∘L V.starProjection‖ := by rw [hproj]
      _ = ‖V.starProjection ∘L U.starProjection‖ :=
          norm_starProjection_comp_starProjection_comm U V
  rw [minPrincipalAngle_def, minPrincipalAngle_def, hnorm]

/-- In a finite-dimensional real inner product space, if both `Disjoint U V` and `Disjoint Uᗮ Vᗮ`
hold, then `Real.cos (minPrincipalAngle Uᗮ Vᗮ) = Real.cos (minPrincipalAngle U V)`. -/
theorem cos_minPrincipalAngle_orthogonal_eq (hUV : Disjoint U V) (hperp : Disjoint Uᗮ Vᗮ) :
    Real.cos (minPrincipalAngle Uᗮ Vᗮ) = Real.cos (minPrincipalAngle U V) := by
  have hinf1 : Module.finrank ℝ ↥(U ⊓ V) = 0 := Submodule.finrank_eq_zero.mpr (disjoint_iff.mp hUV)
  have hinf2 : Module.finrank ℝ ↥(Uᗮ ⊓ Vᗮ) = 0 :=
    Submodule.finrank_eq_zero.mpr (disjoint_iff.mp hperp)
  have hle1 : Module.finrank ℝ U + Module.finrank ℝ V ≤ Module.finrank ℝ E := by
    have hg := Submodule.finrank_sup_add_finrank_inf_eq U V
    have hsup := Submodule.finrank_le (U ⊔ V)
    omega
  have hle2 : Module.finrank ℝ Uᗮ + Module.finrank ℝ Vᗮ ≤ Module.finrank ℝ E := by
    have hg := Submodule.finrank_sup_add_finrank_inf_eq Uᗮ Vᗮ
    have hsup := Submodule.finrank_le (Uᗮ ⊔ Vᗮ)
    omega
  have hU_orth := U.finrank_add_finrank_orthogonal
  have hV_orth := V.finrank_add_finrank_orthogonal
  have hdim : Module.finrank ℝ U + Module.finrank ℝ V = Module.finrank ℝ E := by omega
  rw [minPrincipalAngle_orthogonal_eq_of_finrank_add_eq U V hdim]

end MinPrincipalAngleFiniteDim

section MatrixPrincipalAngleBridges

private lemma minPrincipalAngle_congr_finiteDim {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {U₁ U₂ V₁ V₂ : Submodule ℝ E}
    (hU : U₁ = U₂) (hV : V₁ = V₂) :
    minPrincipalAngle U₁ V₁ = minPrincipalAngle U₂ V₂ := by
  subst hU; subst hV; rfl

/-- When `A : Matrix n n ℝ` is symmetric and `A.rank + B.rank = Fintype.card n`, the minimum
principal angle between `kerSubspace A` and `kerSubspace B` equals the minimum principal angle
between `rangeSubspace A` and `rangeSubspace Bᵀ`. -/
theorem IsSymm.minPrincipalAngle_kerSubspace_eq_rangeSubspace {n m : Type*} [Fintype n]
    [DecidableEq n] [Fintype m] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix m n ℝ}
    (hA : A.IsSymm) (hrank : A.rank + B.rank = Fintype.card n) :
    minPrincipalAngle (kerSubspace A) (kerSubspace B) =
      minPrincipalAngle (rangeSubspace A) (rangeSubspace Bᵀ) := by
  have hdim : Module.finrank ℝ (rangeSubspace A) + Module.finrank ℝ (rangeSubspace Bᵀ) =
      Module.finrank ℝ (EuclideanSpace ℝ n) := by
    rw [finrank_rangeSubspace, finrank_rangeSubspace, rank_transpose, finrank_euclideanSpace, hrank]
  have hA_orth : (rangeSubspace A)ᗮ = kerSubspace A := by
    rw [IsSymm.rangeSubspace_eq_kerSubspace_orthogonal hA, Submodule.orthogonal_orthogonal]
  have hB_orth : (rangeSubspace Bᵀ)ᗮ = kerSubspace B :=
    rangeSubspace_transpose_orthogonal_eq_kerSubspace B
  rw [← minPrincipalAngle_congr_finiteDim hA_orth hB_orth]
  exact minPrincipalAngle_orthogonal_eq_of_finrank_add_eq _ _ hdim

private lemma isometry_toContinuousLinearMap_of_transpose_mul_self_eq_one
    {n p : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    {U : Matrix n p ℝ} (hU : Uᵀ * U = 1) :
    Isometry U.toEuclideanLin.toContinuousLinearMap := by
  classical
  refine AddMonoidHomClass.isometry_iff_norm _ |>.mpr fun x ↦ ?_
  have hsq : ‖U.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    have hq := U.inner_toEuclideanLin_toEuclideanLin 1 x
    have h1 : Uᴴ * (1 : Matrix n n ℝ) * U = 1 := by
      rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_one, hU]
    simpa only [toEuclideanLin, toLpLin_one, LinearMap.id_apply, h1] using hq
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- **Orthonormal-column matrix formula for the minimum principal angle**: for `U : Matrix n p ℝ`
with `Uᵀ * U = 1` and `V : Matrix n q ℝ` with `Vᵀ * V = 1`,
`Real.cos (minPrincipalAngle (rangeSubspace U) (rangeSubspace V)) = ‖Uᵀ * V‖`. -/
theorem cos_minPrincipalAngle_rangeSubspace_eq_l2OpNorm_transpose_mul
    {n p q : Type*} [Fintype n] [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    {U : Matrix n p ℝ} {V : Matrix n q ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) :
    Real.cos (minPrincipalAngle (rangeSubspace U) (rangeSubspace V)) = ‖Uᵀ * V‖ := by
  let TU : EuclideanSpace ℝ p →L[ℝ] EuclideanSpace ℝ n := U.toEuclideanLin.toContinuousLinearMap
  let TV : EuclideanSpace ℝ q →L[ℝ] EuclideanSpace ℝ n := V.toEuclideanLin.toContinuousLinearMap
  have hIU : Isometry TU := isometry_toContinuousLinearMap_of_transpose_mul_self_eq_one hU
  have hIV : Isometry TV := isometry_toContinuousLinearMap_of_transpose_mul_self_eq_one hV
  have hTU_range : LinearMap.range (TU : EuclideanSpace ℝ p →ₗ[ℝ] EuclideanSpace ℝ n) =
      rangeSubspace U := by
    ext x; simp [TU, rangeSubspace_def]
  have hTV_range : LinearMap.range (TV : EuclideanSpace ℝ q →ₗ[ℝ] EuclideanSpace ℝ n) =
      rangeSubspace V := by
    ext x; simp [TV, rangeSubspace_def]
  rw [← minPrincipalAngle_congr_finiteDim hTU_range hTV_range]
  have hPU : (LinearMap.range (TU : EuclideanSpace ℝ p →ₗ[ℝ] EuclideanSpace ℝ n)).starProjection =
      TU ∘L ContinuousLinearMap.adjoint TU :=
    (ContinuousLinearMap.comp_adjoint_eq_starProjection_range hIU).symm
  have hPV : (LinearMap.range (TV : EuclideanSpace ℝ q →ₗ[ℝ] EuclideanSpace ℝ n)).starProjection =
      TV ∘L ContinuousLinearMap.adjoint TV :=
    (ContinuousLinearMap.comp_adjoint_eq_starProjection_range hIV).symm
  let M : EuclideanSpace ℝ p →L[ℝ] EuclideanSpace ℝ q := ContinuousLinearMap.adjoint TV ∘L TU
  have hcomp :
      (LinearMap.range (TV : EuclideanSpace ℝ q →ₗ[ℝ] EuclideanSpace ℝ n)).starProjection ∘L
        (LinearMap.range (TU : EuclideanSpace ℝ p →ₗ[ℝ] EuclideanSpace ℝ n)).starProjection =
        TV ∘L M ∘L ContinuousLinearMap.adjoint TU := by
    rw [hPV, hPU]
    ext x
    simp [M]
  have hTU_le : ‖TU‖ ≤ 1 := TU.opNorm_le_bound zero_le_one fun x ↦ by
    rw [hIU.norm_map_of_map_zero (map_zero TU), one_mul]
  have hadj_le : ‖ContinuousLinearMap.adjoint TU‖ ≤ 1 := by
    rwa [LinearIsometryEquiv.norm_map]
  have hnorm_eq : ‖TV ∘L M ∘L ContinuousLinearMap.adjoint TU‖ = ‖M‖ := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun x ↦ ?_
      rw [ContinuousLinearMap.comp_apply, hIV.norm_map_of_map_zero (map_zero TV),
        ContinuousLinearMap.comp_apply]
      calc ‖M (ContinuousLinearMap.adjoint TU x)‖
          ≤ ‖M‖ * ‖ContinuousLinearMap.adjoint TU x‖ := M.le_opNorm _
        _ ≤ ‖M‖ * (‖ContinuousLinearMap.adjoint TU‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left ((ContinuousLinearMap.adjoint TU).le_opNorm x) (norm_nonneg M)
        _ ≤ ‖M‖ * (1 * ‖x‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hadj_le (norm_nonneg x))
            (norm_nonneg M)
        _ = ‖M‖ * ‖x‖ := by ring
    · have hadj_self : ContinuousLinearMap.adjoint TU ∘L TU = 1 :=
        (ContinuousLinearMap.isometry_iff_adjoint_comp_self TU).mp hIU
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
      have hid : (TV ∘L M ∘L ContinuousLinearMap.adjoint TU) (TU y) = TV (M y) := by
        change TV (M ((ContinuousLinearMap.adjoint TU ∘L TU) y)) = TV (M y)
        rw [hadj_self]
        rfl
      calc ‖M y‖ = ‖TV (M y)‖ := (hIV.norm_map_of_map_zero (map_zero TV) (M y)).symm
        _ = ‖(TV ∘L M ∘L ContinuousLinearMap.adjoint TU) (TU y)‖ := by rw [hid]
        _ ≤ ‖TV ∘L M ∘L ContinuousLinearMap.adjoint TU‖ * ‖TU y‖ :=
          (TV ∘L M ∘L ContinuousLinearMap.adjoint TU).le_opNorm (TU y)
        _ = ‖TV ∘L M ∘L ContinuousLinearMap.adjoint TU‖ * ‖y‖ := by
          rw [hIU.norm_map_of_map_zero (map_zero TU)]
  have hM_eq : M = (Vᵀ * U).toEuclideanLin.toContinuousLinearMap := by
    classical
    refine ContinuousLinearMap.ext fun x ↦ ext_inner_left ℝ fun z ↦ ?_
    have hmul : Vᵀ.toEuclideanLin (U.toEuclideanLin x) = (Vᵀ * U).toEuclideanLin x := by
      apply WithLp.ofLp_injective 2
      change Vᵀ *ᵥ (U *ᵥ x.ofLp) = (Vᵀ * U) *ᵥ x.ofLp
      rw [Matrix.mulVec_mulVec]
    calc ⟪z, M x⟫_ℝ
        = ⟪TV z, TU x⟫_ℝ := by
          rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
      _ = ⟪z, LinearMap.adjoint V.toEuclideanLin (U.toEuclideanLin x)⟫_ℝ :=
          (LinearMap.adjoint_inner_right V.toEuclideanLin z (U.toEuclideanLin x)).symm
      _ = ⟪z, Vᵀ.toEuclideanLin (U.toEuclideanLin x)⟫_ℝ := by
          rw [← toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial]
      _ = ⟪z, (Vᵀ * U).toEuclideanLin.toContinuousLinearMap x⟫_ℝ := by
          rw [hmul, LinearMap.coe_toContinuousLinearMap']
  have hM_norm : ‖M‖ = ‖Uᵀ * V‖ := by
    have hop : ‖(Vᵀ * U).toEuclideanLin.toContinuousLinearMap‖ = ‖Vᵀ * U‖ := by
      rw [Matrix.l2_opNorm_def]; rfl
    rw [hM_eq, hop, ← l2OpNorm_transpose (Vᵀ * U), transpose_mul, transpose_transpose]
  rw [cos_minPrincipalAngle_eq_opNorm, hcomp, hnorm_eq, hM_norm]

end MatrixPrincipalAngleBridges

/-! ### 5. Non-Vacuity and Sharpness Witnesses on `Fin 3` / `Fin 2` -/

section FinThreeFinTwoWitnesses

/-- Non-diagonal singular positive-semidefinite $3 \times 3$ leading block
$A = \begin{bmatrix} 1 & 1 & 0 \\ 1 & 1 & 0 \\ 0 & 0 & 0 \end{bmatrix}$. -/
private def witnessA : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i.val < 2 ∧ j.val < 2 then 1 else 0

/-- Non-diagonal full-row-rank $2 \times 3$ constraint block
$B = \begin{bmatrix} 3/5 & 0 & 4/5 \\ -4/5 & 0 & 3/5 \end{bmatrix}$ with orthonormal rows. -/
private noncomputable def witnessB : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 3 / 5
    | 0, 2 => 4 / 5
    | 1, 0 => -4 / 5
    | 1, 2 => 3 / 5
    | _, _ => 0

/-- Non-diagonal full-row-rank $2 \times 3$ constraint block sharing the null vector $e_2$ with
`witnessA`. -/
private noncomputable def witnessBBad : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 3 / 5
    | 0, 1 => 4 / 5
    | 1, 0 => -4 / 5
    | 1, 1 => 3 / 5
    | _, _ => 0

private lemma witnessA_posSemidef : witnessA.PosSemidef := by
  have hsymm : witnessA.IsHermitian := by
    rw [isHermitian_iff_isSymm, Matrix.IsSymm]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [witnessA]
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨hsymm, fun x ↦ ?_⟩
  have hquad : star x ⬝ᵥ witnessA *ᵥ x = (x 0 + x 1) ^ 2 := by
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_three, witnessA, of_apply]
    norm_num
    ring
  rw [hquad]
  exact sq_nonneg _

private lemma witnessA_not_isUnit : ¬ IsUnit witnessA := by
  rw [isUnit_iff_isUnit_det]
  have hdet : witnessA.det = 0 := by
    rw [det_fin_three]
    simp [witnessA]
  rw [hdet]
  exact not_isUnit_zero

private lemma witnessA_rank_eq_one : witnessA.rank = 1 := by
  rw [← finrank_rangeSubspace]
  let v₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 0]
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0
    have h1 : v₀.ofLp 0 = 0 := congrFun (congrArg (WithLp.ofLp (p := 2)) h0) 0
    simp [v₀] at h1
  have hspan : rangeSubspace witnessA = Submodule.span ℝ {v₀} := by
    ext x
    rw [mem_rangeSubspace_iff_exists_mulVec, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨y 0 + y 1, ?_⟩
      apply WithLp.ofLp_injective 2
      ext i
      have hi := congrFun hy i
      fin_cases i <;>
        simp [mulVec, dotProduct, Fin.sum_univ_three, witnessA, v₀] at hi ⊢ <;>
        linarith
    · rintro ⟨c, rfl⟩
      refine ⟨![c, 0, 0], ?_⟩
      ext i
      fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three, witnessA, v₀]
  rw [hspan, finrank_span_singleton hv₀_ne]

private lemma witnessB_mul_transpose : witnessB * witnessBᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, witnessB, Function.swap] <;>
    norm_num

private lemma witnessB_hasFullRowRank : witnessB.HasFullRowRank := by
  rw [hasFullRowRank_iff_surjective_mulVec]
  intro y
  refine ⟨witnessBᵀ *ᵥ y, ?_⟩
  rw [mulVec_mulVec, witnessB_mul_transpose, one_mulVec]

private lemma witnessA_minPosEigenvalue :
    PosSemidef.minPosEigenvalue witnessA_posSemidef
      (by rw [witnessA_rank_eq_one]; exact Nat.one_pos) = 2 := by
  let hA := witnessA_posSemidef
  have hc3 : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
  have hr1 : witnessA.rank = 1 := witnessA_rank_eq_one
  have hAr : 0 < witnessA.rank := by rw [hr1]; exact Nat.one_pos
  have htr : witnessA.trace = 2 := by
    simp only [Matrix.trace, Fin.sum_univ_three, diag_apply, witnessA, of_apply]
    norm_num
  have hsum : witnessA.trace = ∑ i : Fin (Fintype.card (Fin 3)),
      hA.isHermitian.eigenvalues₀ i := by
    rw [hA.isHermitian.trace_eq_sum_eigenvalues,
      ← Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 3))))]
    simp only [RCLike.ofReal_real_eq_id, id_eq, hA.isHermitian.eigenvalues_apply_equivOfCardEq]
  have h10 : hA.isHermitian.eigenvalues₀ ⟨1, by omega⟩ = 0 :=
    hA.eigenvalues₀_eq_zero_of_rank_le hr1.le ⟨1, by omega⟩ le_rfl
  have h20 : hA.isHermitian.eigenvalues₀ ⟨2, by omega⟩ = 0 :=
    hA.eigenvalues₀_eq_zero_of_rank_le hr1.le ⟨2, by omega⟩ (show 1 ≤ 2 by decide)
  have h0_eq : PosSemidef.minPosEigenvalue hA hAr = hA.isHermitian.eigenvalues₀ ⟨0, by omega⟩ := by
    rw [PosSemidef.minPosEigenvalue_def]
    exact congrArg hA.isHermitian.eigenvalues₀ (Fin.ext (by simp [hr1]))
  have hsum3 : ∑ i : Fin (Fintype.card (Fin 3)), hA.isHermitian.eigenvalues₀ i =
      hA.isHermitian.eigenvalues₀ ⟨0, by omega⟩ +
        hA.isHermitian.eigenvalues₀ ⟨1, by omega⟩ +
        hA.isHermitian.eigenvalues₀ ⟨2, by omega⟩ := by
    rw [← Equiv.sum_comp (finCongr hc3).symm, Fin.sum_univ_three]
    rfl
  linarith

/-- **Concrete `Fin 3` / `Fin 2` non-vacuity witness**: for the non-diagonal singular
positive-semidefinite matrix `witnessA` (`rank = 1`, `¬ IsUnit`) and non-diagonal full-row-rank
matrix `witnessB`, `PosSemidef.minPosEigenvalue` equals `2`, `Bᵀ.minSingularValue = 1`,
`IsUnit (saddleBlockMatrix witnessA witnessB)` holds via disjoint kernels, and both the range-pair
and kernel-pair minimum principal angles equal `π / 4`. -/
theorem saddleBlockMatrix_finThree_finTwo_witness :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (B : Matrix (Fin 2) (Fin 3) ℝ)
      (hA : A.PosSemidef) (hAr : 0 < A.rank),
      A 0 1 ≠ 0 ∧ B 0 2 ≠ 0 ∧ ¬ IsUnit A ∧ B.HasFullRowRank ∧
      A.rank = 1 ∧
      PosSemidef.minPosEigenvalue hA hAr = 2 ∧
      Bᵀ.minSingularValue = 1 ∧
      Disjoint (kerSubspace A) (kerSubspace B) ∧
      IsUnit (saddleBlockMatrix A B) ∧
      minPrincipalAngle (rangeSubspace A) (rangeSubspace Bᵀ) = Real.pi / 4 ∧
      minPrincipalAngle (kerSubspace A) (kerSubspace B) = Real.pi / 4 := by
  have hA : witnessA.PosSemidef := witnessA_posSemidef
  have hAr : 0 < witnessA.rank := by rw [witnessA_rank_eq_one]; exact Nat.one_pos
  have hB : witnessB.HasFullRowRank := witnessB_hasFullRowRank
  refine ⟨witnessA, witnessB, hA, hAr, ?_, ?_, witnessA_not_isUnit, hB, witnessA_rank_eq_one,
    witnessA_minPosEigenvalue, ?_, ?_⟩
  · simp [witnessA]
  · simp [witnessB]
  · -- `witnessBᵀ.minSingularValue = 1`
    have hsq := sq_transpose_minSingularValue_eq_minEigenvalue witnessB
    have hBB : witnessB * witnessBᴴ = 1 := by
      rw [conjTranspose_eq_transpose_of_trivial, witnessB_mul_transpose]
    rw [IsHermitian.minEigenvalue_congr hBB _ isHermitian_one, IsHermitian.minEigenvalue_one] at hsq
    nlinarith [witnessBᵀ.minSingularValue_nonneg]
  · -- Disjoint kernels, saddle-point invertibility, and `minPrincipalAngle = π / 4`
    have hdisj : Disjoint (kerSubspace witnessA) (kerSubspace witnessB) := by
      rw [disjoint_iff, Submodule.eq_bot_iff]
      intro x hx
      rw [Submodule.mem_inf, mem_kerSubspace_iff_mulVec, mem_kerSubspace_iff_mulVec] at hx
      have ha0 := congrFun hx.1 0
      have hb0 := congrFun hx.2 0
      have hb1 := congrFun hx.2 1
      simp only [mulVec, dotProduct, Fin.sum_univ_three, witnessA, witnessB, of_apply,
        Pi.zero_apply] at ha0 hb0 hb1
      norm_num at ha0 hb0 hb1
      apply WithLp.ofLp_injective 2
      ext i
      fin_cases i <;> simp <;> linarith
    have hunit : IsUnit (saddleBlockMatrix witnessA witnessB) :=
      (PosSemidef.isUnit_saddleBlockMatrix_iff_disjoint_ker hA hB).mpr hdisj
    let s : ℝ := (Real.sqrt 2)⁻¹
    let U : Matrix (Fin 3) (Fin 1) ℝ :=
      Matrix.of fun i _ ↦ if i.val < 2 then s else 0
    have hs_sq : s ^ 2 = 1 / 2 := by
      dsimp only [s]
      rw [inv_pow, Real.sq_sqrt (by positivity), one_div]
    have hs_ne : s ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr two_pos)
    have hU_orth : Uᵀ * U = 1 := by
      ext i j
      fin_cases i; fin_cases j
      simp only [Matrix.mul_apply, Fin.sum_univ_three, transpose_apply, U, of_apply,
        Matrix.one_apply]
      norm_num
      linarith [hs_sq]
    have hV_orth : (witnessBᵀ)ᵀ * witnessBᵀ = 1 := by
      rw [transpose_transpose, witnessB_mul_transpose]
    have hrange_eq : rangeSubspace witnessA = rangeSubspace U := by
      ext x
      rw [mem_rangeSubspace_iff_exists_mulVec, mem_rangeSubspace_iff_exists_mulVec]
      constructor
      · rintro ⟨y, hy⟩
        refine ⟨fun _ ↦ (y 0 + y 1) / s, ?_⟩
        ext i
        rw [← congrFun hy i]
        fin_cases i <;>
          simp [mulVec, dotProduct, Fin.sum_univ_three, witnessA, U, mul_div_cancel₀ _ hs_ne]
      · rintro ⟨c, hc⟩
        refine ⟨![c 0 * s, 0, 0], ?_⟩
        ext i
        have hi := congrFun hc i
        fin_cases i <;>
          simp [mulVec, dotProduct, Fin.sum_univ_three, witnessA, U] at hi ⊢ <;>
          linarith
    have hcos : Real.cos (minPrincipalAngle (rangeSubspace witnessA) (rangeSubspace witnessBᵀ)) =
        Real.sqrt 2 / 2 := by
      rw [hrange_eq, cos_minPrincipalAngle_rangeSubspace_eq_l2OpNorm_transpose_mul hU_orth hV_orth]
      have hsq_norm := sq_l2OpNorm_eq_maxEigenvalue (Uᵀ * witnessBᵀ)
      have hgram : (Uᵀ * witnessBᵀ) * (Uᵀ * witnessBᵀ)ᴴ =
          (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        ext i j
        fin_cases i; fin_cases j
        simp only [conjTranspose_eq_transpose_of_trivial, Matrix.mul_apply, Fin.sum_univ_two,
          Fin.sum_univ_three, transpose_apply, U, witnessB, of_apply, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul]
        norm_num
        nlinarith [hs_sq]
      have hmax : (isHermitian_mul_conjTranspose_self (Uᵀ * witnessBᵀ)).maxEigenvalue = 1 / 2 := by
        let hH := isHermitian_mul_conjTranspose_self (Uᵀ * witnessBᵀ)
        have htr : ((Uᵀ * witnessBᵀ) * (Uᵀ * witnessBᵀ)ᴴ).trace = 1 / 2 := by
          rw [hgram]; simp
        have hsum : ((Uᵀ * witnessBᵀ) * (Uᵀ * witnessBᵀ)ᴴ).trace = hH.maxEigenvalue := by
          rw [hH.trace_eq_sum_eigenvalues,
            ← Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 1))))]
          simp only [RCLike.ofReal_real_eq_id, id_eq, hH.eigenvalues_apply_equivOfCardEq]
          rw [← Equiv.sum_comp (finCongr (Fintype.card_fin 1)).symm, Fin.sum_univ_one,
            IsHermitian.maxEigenvalue_def]
          exact congrArg hH.eigenvalues₀ (Fin.ext rfl)
        linarith
      rw [hmax] at hsq_norm
      have htarget_sq : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
        ring_nf
        rw [Real.sq_sqrt (by positivity)]
        norm_num
      have h0 : 0 ≤ Real.sqrt 2 / 2 := by positivity
      exact (sq_eq_sq₀ (norm_nonneg _) h0).mp (hsq_norm.trans htarget_sq.symm)
    have hangle_range :
        minPrincipalAngle (rangeSubspace witnessA) (rangeSubspace witnessBᵀ) = Real.pi / 4 := by
      have hmem1 : minPrincipalAngle (rangeSubspace witnessA) (rangeSubspace witnessBᵀ) ∈
          Set.Icc (0 : ℝ) Real.pi :=
        ⟨minPrincipalAngle_nonneg _ _,
          (minPrincipalAngle_le_pi_div_two _ _).trans (by linarith [Real.pi_pos])⟩
      have hmem2 : Real.pi / 4 ∈ Set.Icc (0 : ℝ) Real.pi :=
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      exact Real.injOn_cos hmem1 hmem2 (hcos.trans Real.cos_pi_div_four.symm)
    have hAsymm : witnessA.IsSymm := isHermitian_iff_isSymm.mp hA.isHermitian
    have hrank_add : witnessA.rank + witnessB.rank = Fintype.card (Fin 3) := by
      rw [witnessA_rank_eq_one, HasFullRowRank.rank_eq_card hB, Fintype.card_fin, Fintype.card_fin]
    have hangle_ker :
        minPrincipalAngle (kerSubspace witnessA) (kerSubspace witnessB) = Real.pi / 4 := by
      rw [IsSymm.minPrincipalAngle_kerSubspace_eq_rangeSubspace hAsymm hrank_add, hangle_range]
    exact ⟨hdisj, hunit, hangle_range, hangle_ker⟩

/-- **Sharpness counterexample on `Fin 3` / `Fin 2`**: `witnessA` is positive semidefinite and
`witnessBBad` has full row rank, yet `kerSubspace witnessA` and `kerSubspace witnessBBad` share
`e_2`, so `saddleBlockMatrix witnessA witnessBBad` is not invertible. -/
theorem not_isUnit_saddleBlockMatrix_finThree_finTwo_witness :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (B : Matrix (Fin 2) (Fin 3) ℝ),
      A.PosSemidef ∧ B.HasFullRowRank ∧
      ¬ Disjoint (kerSubspace A) (kerSubspace B) ∧
      ¬ IsUnit (saddleBlockMatrix A B) := by
  have hBBad_mul : witnessBBad * witnessBBadᵀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, witnessBBad, Function.swap] <;>
      norm_num
  have hBBad : witnessBBad.HasFullRowRank := by
    rw [hasFullRowRank_iff_surjective_mulVec]
    intro y
    refine ⟨witnessBBadᵀ *ᵥ y, ?_⟩
    rw [mulVec_mulVec, hBBad_mul, one_mulVec]
  have hnot_disj : ¬ Disjoint (kerSubspace witnessA) (kerSubspace witnessBBad) := by
    rw [disjoint_iff, Submodule.eq_bot_iff]
    push Not
    let e₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
    refine ⟨e₂, Submodule.mem_inf.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [mem_kerSubspace_iff_mulVec]
      ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three, witnessA, e₂]
    · rw [mem_kerSubspace_iff_mulVec]
      ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three, witnessBBad, e₂]
    · intro h0
      have h1 : e₂.ofLp 2 = 0 := congrFun (congrArg (WithLp.ofLp (p := 2)) h0) 2
      simp [e₂] at h1
  refine ⟨witnessA, witnessBBad, witnessA_posSemidef, hBBad, hnot_disj, ?_⟩
  rwa [PosSemidef.isUnit_saddleBlockMatrix_iff_disjoint_ker witnessA_posSemidef hBBad]

end FinThreeFinTwoWitnesses

end Papers.arxiv_2205_15430

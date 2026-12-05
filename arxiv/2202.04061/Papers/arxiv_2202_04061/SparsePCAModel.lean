module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Agterberg, Jeremias Sulam,
   "Entrywise Recovery Guarantees for Sparse PCA via Sparsistent Algorithms",
   arXiv:2202.04061v1 (v1), https://arxiv.org/abs/2202.04061. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_04061.SubspacePerturbation
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.InnerProductSpace.Projection.Gap
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Sparse PCA Model, Deterministic Expansions, and Off-Diagonal Square-Root Structure

Row-sparse leading-eigenframe model, debiased two-stage sparse PCA estimator, principal submatrix
spectral decompositions, deterministic four-block covariance and finite Sylvester telescoping
expansions, noncommutative binomial bounds, and off-diagonal matrix square-root properties (plus
a Johnstone spiked-covariance counterexample to the converse subspace inclusion) for Joshua
Agterberg and Jeremias Sulam, *Entrywise Recovery Guarantees for Sparse PCA via Sparsistent
Algorithms* (`arXiv:2202.04061v1`), formalized in Lean under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2202_04061.restrictRows`, `Papers.arxiv_2202_04061.embedRows`,
  `Papers.arxiv_2202_04061.empiricalCov`, `Papers.arxiv_2202_04061.spcaEstimator`,
  `Papers.arxiv_2202_04061.IsSparseLeadingEigenframe`: row-sparse PCA model and estimator.
* `Papers.arxiv_2202_04061.eigenval_submatrix_eq_of_lt`,
  `Papers.arxiv_2202_04061.exists_submatrix_compl_spectral_decomp`,
  `Papers.arxiv_2202_04061.restrictRows_mul_sqrt_eigenval_maxRowEuclideanNorm_le`:
  principal submatrix spectral decomposition and row-norm bound for $U_J \Lambda^{1/2}$.
* `Papers.arxiv_2202_04061.sigmaSqrtOffDiag`,
  `Papers.arxiv_2202_04061.empiricalCov_sub_submatrix_blocks`,
  `Papers.arxiv_2202_04061.sylvester_telescoping_expansion`,
  `Papers.arxiv_2202_04061.perp_binomial_maxRowEuclideanNorm_le`: deterministic block,
  Sylvester, and binomial perturbation expansions.
* `Papers.arxiv_2202_04061.prop_sigma_props_norm`,
  `Papers.arxiv_2202_04061.prop_sigma_props_leftSingularSubspace`,
  `Papers.arxiv_2202_04061.not_compl_le_range_sigmaSqrtOffDiag_spiked`: spectral norm and range
  containment for $(\Sigma^{1/2})_{J J^c}$, plus the spiked-covariance erratum witness.

## Source correspondence

* `main.tex`, lines 128--184, 373--413, 1352--1396, 1553--1752,
  2090--2122, 2260--2271.

## Formalization Notes

* Proposition 2 (, lines 2097 and 2113--2116): the text asserts that the
  left singular subspace of $(\Sigma^{1/2})_{J J^c}$ contains the columns of $U_\perp$, whereas
  the proof establishes $(\Sigma^{1/2})_{J J^c}^\top U_J = 0$, which yields the reverse inclusion
  $\mathrm{range}((\Sigma^{1/2})_{J J^c}) \subseteq \mathrm{range}(U_\perp)$ (matching
  downstream uses in lines 2138--2212). In the block-diagonal Johnstone spiked covariance model
  $\Sigma = \mathrm{diag}(4, 1, 1)$ with $J = \{0, 1\}$ and $k = 1$,
  $(\Sigma^{1/2})_{J J^c} = 0$ while $\dim \mathrm{range}(U_\perp) = 1$; see
  `not_compl_le_range_sigmaSqrtOffDiag_spiked`.
-/

@[expose] public section

open scoped InnerProductSpace Matrix MatrixOrder NNReal

namespace Papers.arxiv_2202_04061

/-! ### 1. Sparse PCA Model, Debiased Estimator, and Principal Submatrix Decompositions -/

section SparsePCAModel

/-- Row restriction $U_J \in \mathbb{R}^{J \times n}$ of $U \in \mathbb{R}^{p \times n}$. -/
def restrictRows {p : ℕ} (J : Finset (Fin p)) {n : Type*} (U : Matrix (Fin p) n ℝ) : Matrix J n ℝ :=
  U.submatrix Subtype.val id

/-- Definitional expansion of `restrictRows`. -/
theorem restrictRows_def {p : ℕ} (J : Finset (Fin p)) {n : Type*} (U : Matrix (Fin p) n ℝ) :
    restrictRows J U = U.submatrix Subtype.val id := rfl

@[simp, grind =]
theorem restrictRows_apply {p : ℕ} (J : Finset (Fin p)) {n : Type*} (U : Matrix (Fin p) n ℝ)
    (i : J) (j : n) : restrictRows J U i j = U i.1 j := rfl

/-- Zero-padded row embedding $\mathbb{R}^{J \times n} \to \mathbb{R}^{p \times n}$. -/
def embedRows {p : ℕ} (J : Finset (Fin p)) {n : Type*} (V : Matrix J n ℝ) : Matrix (Fin p) n ℝ :=
  Matrix.of fun i j ↦ if hi : i ∈ J then V ⟨i, hi⟩ j else 0

/-- Definitional expansion of `embedRows`. -/
theorem embedRows_def {p : ℕ} (J : Finset (Fin p)) {n : Type*} (V : Matrix J n ℝ) :
    embedRows J V = Matrix.of fun i j ↦ if hi : i ∈ J then V ⟨i, hi⟩ j else 0 := rfl

@[simp, grind =]
theorem embedRows_apply_of_mem {p : ℕ} (J : Finset (Fin p)) {n : Type*} (V : Matrix J n ℝ)
    {i : Fin p} (hi : i ∈ J) (j : n) : embedRows J V i j = V ⟨i, hi⟩ j := by
  simp [embedRows_def, hi]

@[simp, grind =]
theorem embedRows_apply_of_notMem {p : ℕ} (J : Finset (Fin p)) {n : Type*} (V : Matrix J n ℝ)
    {i : Fin p} (hi : i ∉ J) (j : n) : embedRows J V i j = 0 := by
  simp [embedRows_def, hi]

@[simp]
theorem restrictRows_embedRows {p : ℕ} (J : Finset (Fin p)) {n : Type*} (V : Matrix J n ℝ) :
    restrictRows J (embedRows J V) = V := by ext i j; simp [embedRows_def, i.2]

/-- Empirical covariance matrix $\hat\Sigma = \frac{1}{n} X^\top X$ of an $n \times p$ observation
matrix $X$. -/
noncomputable def empiricalCov {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin p) (Fin p) ℝ := (n : ℝ)⁻¹ • (Xᵀ * X)

/-- Definitional expansion of `empiricalCov`. -/
theorem empiricalCov_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    empiricalCov X = (n : ℝ)⁻¹ • (Xᵀ * X) := rfl

/-- The empirical covariance matrix is always positive semidefinite. -/
theorem empiricalCov_posSemidef {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    (empiricalCov X).PosSemidef := by
  rw [empiricalCov_def]
  have hXX : (Xᵀ * X).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self X
  exact hXX.smul (inv_nonneg.mpr (Nat.cast_nonneg n))

/-- Debiased two-stage sparse PCA estimator: run `sparsePCA` on `hatSigma` to select $\hat J$,
compute `leadingEigenframe` of $\hat\Sigma_{\hat J \hat J}$, and zero-pad to $\mathbb{R}^{p \times
k}$. -/
noncomputable def spcaEstimator {p : ℕ} (sparsePCA : Matrix (Fin p) (Fin p) ℝ → Finset (Fin p))
    (hatSigma : Matrix (Fin p) (Fin p) ℝ) (k : ℕ) : Matrix (Fin p) (Fin k) ℝ :=
  embedRows (sparsePCA hatSigma)
    (leadingEigenframe (hatSigma.submatrix Subtype.val Subtype.val) k)

/-- Definitional expansion of `spcaEstimator`. -/
theorem spcaEstimator_def {p : ℕ} (sparsePCA : Matrix (Fin p) (Fin p) ℝ → Finset (Fin p))
    (hatSigma : Matrix (Fin p) (Fin p) ℝ) (k : ℕ) :
    spcaEstimator sparsePCA hatSigma k =
      embedRows (sparsePCA hatSigma)
        (leadingEigenframe (hatSigma.submatrix Subtype.val Subtype.val) k) := rfl

@[simp]
theorem spcaEstimator_apply_of_mem {p : ℕ} (sparsePCA : Matrix (Fin p) (Fin p) ℝ → Finset (Fin p))
    (hatSigma : Matrix (Fin p) (Fin p) ℝ) (k : ℕ) {i : Fin p} (hi : i ∈ sparsePCA hatSigma)
    (j : Fin k) :
    spcaEstimator sparsePCA hatSigma k i j =
      leadingEigenframe (hatSigma.submatrix (Subtype.val : sparsePCA hatSigma → Fin p)
        Subtype.val) k ⟨i, hi⟩ j := by
  simp [spcaEstimator_def, hi]

@[simp]
theorem spcaEstimator_apply_of_notMem {p : ℕ}
    (sparsePCA : Matrix (Fin p) (Fin p) ℝ → Finset (Fin p))
    (hatSigma : Matrix (Fin p) (Fin p) ℝ) (k : ℕ) {i : Fin p} (hi : i ∉ sparsePCA hatSigma)
    (j : Fin k) :
    spcaEstimator sparsePCA hatSigma k i j = 0 := by
  simp [spcaEstimator_def, hi]

/-- Row-sparse leading-eigenframe model: $\Sigma \in \mathbb{R}^{p \times p}$ is positive
semidefinite, $U \in \mathbb{R}^{p \times k}$ is a leading $k$-frame of $\Sigma$, and every row of
$U$ outside $J$ vanishes. -/
def IsSparseLeadingEigenframe {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) (J : Finset (Fin p))
    (k : ℕ) (U : Matrix (Fin p) (Fin k) ℝ) : Prop :=
  S.PosSemidef ∧ IsLeadingEigenframe S k U ∧ ∀ i ∉ J, ∀ j : Fin k, U i j = 0

/-- Definitional expansion of `IsSparseLeadingEigenframe`. -/
theorem isSparseLeadingEigenframe_def {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) (J : Finset (Fin p))
    (k : ℕ) (U : Matrix (Fin p) (Fin k) ℝ) :
    IsSparseLeadingEigenframe S J k U ↔
      S.PosSemidef ∧ IsLeadingEigenframe S k U ∧ ∀ i ∉ J, ∀ j : Fin k, U i j = 0 := Iff.rfl

variable {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} {J : Finset (Fin p)} {k : ℕ}
  {U : Matrix (Fin p) (Fin k) ℝ}

/-- Under `IsSparseLeadingEigenframe S J k U`, `restrictRows J U` has orthonormal columns. -/
theorem restrictRows_isOrthonormalCols (hU : IsSparseLeadingEigenframe S J k U) :
    (restrictRows J U).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]
  have hUU : Uᵀ * U = 1 := Matrix.isOrthonormalCols_iff.mp hU.2.1.2.1
  ext j₁ j₂; rw [← hUU, Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.transpose_apply, restrictRows_apply]
  rw [Finset.sum_coe_sort J (fun i ↦ U i j₁ * U i j₂)]
  exact Finset.sum_subset (Finset.subset_univ J) fun i _ hiJ ↦ by rw [hU.2.2 i hiJ j₁, zero_mul]

/-- Under `IsSparseLeadingEigenframe S J k U`, `k ≤ J.card`. -/
theorem IsSparseLeadingEigenframe.le_card_support (hU : IsSparseLeadingEigenframe S J k U) :
    k ≤ J.card := by
  calc k = Fintype.card (Fin k) := (Fintype.card_fin k).symm
    _ = (restrictRows J U).rank := (restrictRows_isOrthonormalCols hU).rank_eq_card.symm
    _ ≤ Fintype.card J := by
      rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
      exact (Submodule.finrank_le _).trans_eq finrank_euclideanSpace
    _ = J.card := Fintype.card_coe J

/-- Row restriction to the support `J` preserves `maxRowEuclideanNorm`. -/
theorem restrictRows_maxRowEuclideanNorm_eq (hU : IsSparseLeadingEigenframe S J k U) :
    (restrictRows J U).maxRowEuclideanNorm = U.maxRowEuclideanNorm := by
  refine le_antisymm
    (((restrictRows J U).maxRowEuclideanNorm_le_iff_rowL2Norm U.maxRowEuclideanNorm_nonneg).mpr
      fun i ↦ ?_) ?_
  · exact (U.rowL2Norm_le_maxRowEuclideanNorm i.1).trans_eq' (by simp [Matrix.rowL2Norm_def])
  · refine (U.maxRowEuclideanNorm_le_iff_rowL2Norm
      (restrictRows J U).maxRowEuclideanNorm_nonneg).mpr fun i ↦ ?_
    by_cases hi : i ∈ J
    · exact ((restrictRows J U).rowL2Norm_le_maxRowEuclideanNorm ⟨i, hi⟩).trans_eq'
        (by simp [Matrix.rowL2Norm_def])
    · rw [(U.rowL2Norm_eq_zero_iff i).mpr (funext fun j ↦ hU.2.2 i hi j)]
      exact (restrictRows J U).maxRowEuclideanNorm_nonneg

/-- Embedding a support-indexed frame `V` and aligning `U * W` preserves `maxRowEuclideanNorm`. -/
theorem embedRows_sub_mul_maxRowEuclideanNorm (hU : IsSparseLeadingEigenframe S J k U)
    (V : Matrix J (Fin k) ℝ) (W : Matrix (Fin k) (Fin k) ℝ) :
    (embedRows J V - U * W).maxRowEuclideanNorm =
      (V - restrictRows J U * W).maxRowEuclideanNorm := by
  have hrow_in : ∀ (i : Fin p) (hi : i ∈ J),
      (embedRows J V - U * W) i = (V - restrictRows J U * W) ⟨i, hi⟩ := fun i hi ↦ by
    ext j; simp [embedRows_def, hi, Matrix.mul_apply]
  refine le_antisymm ?_ ?_
  · refine ((embedRows J V - U * W).maxRowEuclideanNorm_le_iff_rowL2Norm
      (V - restrictRows J U * W).maxRowEuclideanNorm_nonneg).mpr fun i ↦ ?_
    by_cases hi : i ∈ J
    · rw [Matrix.rowL2Norm_def, hrow_in i hi, ← Matrix.rowL2Norm_def]
      exact (V - restrictRows J U * W).rowL2Norm_le_maxRowEuclideanNorm ⟨i, hi⟩
    · have hzero : (embedRows J V - U * W) i = 0 := by
        ext j; simp [embedRows_def, hi, Matrix.mul_apply, hU.2.2 i hi]
      rw [((embedRows J V - U * W).rowL2Norm_eq_zero_iff i).mpr hzero]
      exact (V - restrictRows J U * W).maxRowEuclideanNorm_nonneg
  · refine ((V - restrictRows J U * W).maxRowEuclideanNorm_le_iff_rowL2Norm
      (embedRows J V - U * W).maxRowEuclideanNorm_nonneg).mpr fun i ↦ ?_
    rw [Matrix.rowL2Norm_def, ← hrow_in i.1 i.2, ← Matrix.rowL2Norm_def]
    exact (embedRows J V - U * W).rowL2Norm_le_maxRowEuclideanNorm i.1

/-- Cauchy interlacing upper bound for principal submatrices of positive-semidefinite matrices. -/
theorem eigenval_submatrix_le (hS : S.PosSemidef) (J : Finset (Fin p)) (j : ℕ) :
    eigenval (S.submatrix (Subtype.val : J → Fin p) Subtype.val) j ≤ eigenval S j := by
  let f : J ↪ Fin p := ⟨Subtype.val, Subtype.val_injective⟩
  have hsub : (S.submatrix (Subtype.val : J → Fin p) Subtype.val).IsHermitian :=
    hS.isHermitian.submatrix Subtype.val
  by_cases hj : j < Fintype.card J
  · have hjp : j < Fintype.card (Fin p) := lt_of_lt_of_le hj (Fintype.card_le_of_embedding f)
    rw [eigenval_eq_eigenvalues₀ hsub hj, eigenval_eq_eigenvalues₀ hS.isHermitian hjp]
    exact hS.isHermitian.eigenvalues₀_submatrix_le f ⟨j, hj⟩
  · rw [eigenval_of_card_le _ (not_lt.mp hj)]; exact eigenval_nonneg_of_posSemidef hS j

/-- Block eigenvector equation $S_{JJ} U_J = U_J \Lambda_k(S)$. -/
theorem submatrix_mul_restrictRows_eq (hU : IsSparseLeadingEigenframe S J k U) :
    S.submatrix (Subtype.val : J → Fin p) Subtype.val * restrictRows J U =
      restrictRows J U * topEigenDiag S k := by
  ext i l; have heq := congrFun (congrFun hU.2.1.2.2 i.1) l
  simp only [Matrix.mul_apply, topEigenDiag_def, Matrix.submatrix_apply, restrictRows_apply]
    at heq ⊢
  rw [← heq]
  have hsub : ∑ j : J, S i.1 j.1 * U j.1 l = ∑ j ∈ J, S i.1 j * U j l :=
    Finset.sum_coe_sort J (fun r ↦ S i.1 r * U r l)
  rw [hsub]
  exact Finset.sum_subset (Finset.subset_univ J) fun r _ hrJ ↦ by rw [hU.2.2 r hrJ l, mul_zero]

/-- Top `k` eigenvalues of $S_{JJ}$ coincide with those of $S$. -/
theorem eigenval_submatrix_eq_of_lt (hU : IsSparseLeadingEigenframe S J k U) {j : ℕ} (hj : j < k) :
    eigenval (S.submatrix (Subtype.val : J → Fin p) Subtype.val) j = eigenval S j := by
  let S_JJ : Matrix J J ℝ := S.submatrix (Subtype.val : J → Fin p) Subtype.val
  have hjJ : j < Fintype.card J :=
    lt_of_lt_of_le hj ((Fintype.card_coe J).symm ▸ hU.le_card_support)
  have hjp : j < Fintype.card (Fin p) := lt_of_lt_of_le hj hU.2.1.le_card
  have hsub_herm : S_JJ.IsHermitian := hU.1.isHermitian.submatrix Subtype.val
  have hUJ_eig := submatrix_mul_restrictRows_eq hU
  refine le_antisymm (eigenval_submatrix_le hU.1 J j) ?_
  let U_j : Matrix J (Fin (j + 1)) ℝ := (restrictRows J U).submatrix id (Fin.castLE hj)
  have hUj_orth : U_j.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext r₁ r₂
    simpa [U_j, Matrix.mul_apply, Matrix.one_apply, (Fin.castLE_injective hj).eq_iff] using
      congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp (restrictRows_isOrthonormalCols hU))
        (Fin.castLE hj r₁)) (Fin.castLE hj r₂)
  have hUj_eig : S_JJ * U_j = U_j * Matrix.diagonal (fun r : Fin (j + 1) ↦ eigenval S r.val) := by
    ext i r; have he := congrFun (congrFun hUJ_eig i) (Fin.castLE hj r)
    simp only [Matrix.mul_apply, topEigenDiag_def] at he
    rw [Finset.sum_eq_single (Fin.castLE hj r)
      (fun l _ hlr ↦ by simp [Matrix.diagonal_apply_ne _ hlr])
      (fun h ↦ absurd (Finset.mem_univ _) h), Matrix.diagonal_apply_eq] at he
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single r]
    · simpa [S_JJ, U_j] using he
    · intro l _ hlr; simp [Matrix.diagonal_apply_ne _ hlr]
    · exact fun h ↦ absurd (Finset.mem_univ r) h
  let V : Submodule ℝ (EuclideanSpace ℝ J) := LinearMap.range U_j.toEuclideanLin
  have hVdim : Module.finrank ℝ V = j + 1 := by
    rw [← Matrix.rank_eq_finrank_range_toEuclideanLin, hUj_orth.rank_eq_card, Fintype.card_fin]
  have hsymm : S_JJ.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hsub_herm
  obtain ⟨_, ⟨y, rfl⟩, hnx, hup⟩ := hsymm.exists_unit_vector_re_inner_le_eigenvalue
    finrank_euclideanSpace ⟨j, hjJ⟩ V hVdim
  have hy_norm : ‖y‖ = 1 := by rwa [hUj_orth.norm_toEuclideanLin] at hnx
  rw [eigenval_eq_eigenvalues₀ hsub_herm hjJ]
  refine le_trans ?_ hup
  rw [RCLike.re_to_real, inner_toEuclideanLin_of_mul_diagonal hUj_orth hUj_eig y,
    show eigenval S j = eigenval S j * ‖y‖ ^ 2 by rw [hy_norm]; ring,
    EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]
  exact mul_le_mul_of_nonneg_right
    (eigenval_le_eigenval_of_lt S (Nat.le_of_lt_succ r.2) hjp) (sq_nonneg _)

/-- `restrictRows J U` is a leading `k`-frame of $S_{JJ}$. -/
theorem isLeadingEigenframe_restrictRows (hU : IsSparseLeadingEigenframe S J k U) :
    IsLeadingEigenframe (S.submatrix (Subtype.val : J → Fin p) Subtype.val) k
      (restrictRows J U) := by
  refine ⟨hU.1.isHermitian.submatrix Subtype.val, restrictRows_isOrthonormalCols hU, ?_⟩
  have htop : topEigenDiag (S.submatrix (Subtype.val : J → Fin p) Subtype.val) k =
      topEigenDiag S k := by
    rw [topEigenDiag_def, topEigenDiag_def]; congr 1; ext j
    exact eigenval_submatrix_eq_of_lt hU j.2
  rw [htop]; exact submatrix_mul_restrictRows_eq hU

/-- Principal submatrix spectral decomposition into top eigenframe `restrictRows J U` and an
orthonormal bottom eigenspace completion `Uperp` with PSD diagonal bounded by `eigenval S k`. -/
theorem exists_submatrix_compl_spectral_decomp (hU : IsSparseLeadingEigenframe S J k U) :
    ∃ (Uperp : Matrix J (Fin (J.card - k)) ℝ) (d : Fin (J.card - k) → ℝ),
      Uperp.IsOrthonormalCols ∧ (restrictRows J U)ᵀ * Uperp = 0 ∧
      restrictRows J U * (restrictRows J U)ᵀ + Uperp * Uperpᵀ = 1 ∧
      S.submatrix (Subtype.val : J → Fin p) Subtype.val =
        restrictRows J U * topEigenDiag S k * (restrictRows J U)ᵀ +
          Uperp * Matrix.diagonal d * Uperpᵀ ∧
      (∀ r, 0 ≤ d r) ∧ Matrix.spectralNorm (Matrix.diagonal d) ≤ eigenval S k := by
  let S_JJ : Matrix J J ℝ := S.submatrix (Subtype.val : J → Fin p) Subtype.val
  have hsub_psd : S_JJ.PosSemidef := hU.1.submatrix Subtype.val
  obtain ⟨Uperp, hUp, horth, hsum, hdec⟩ :=
    (isLeadingEigenframe_restrictRows hU).exists_compl_spectral_decomp
      (by rw [Fintype.card_coe])
  have htop : topEigenDiag S_JJ k = topEigenDiag S k := by
    rw [topEigenDiag_def, topEigenDiag_def]; congr 1; ext j
    exact eigenval_submatrix_eq_of_lt hU j.2
  refine ⟨Uperp, fun r ↦ eigenval S_JJ (k + r.val), hUp, horth, hsum, htop ▸ hdec,
    fun r ↦ eigenval_nonneg_of_posSemidef hsub_psd (k + r.val),
    spectralNorm_diagonal_le (eigenval_nonneg_of_posSemidef hU.1 k) fun r ↦ ?_⟩
  rw [abs_of_nonneg (eigenval_nonneg_of_posSemidef hsub_psd _)]
  exact (eigenval_antitone hsub_psd (Nat.le_add_right k r.val)).trans
    (eigenval_submatrix_le hU.1 J k)

/-- Maximum Euclidean row norm bound for $U_J \Lambda^{1/2}$:
$\|U_J \Lambda^{1/2}\|_{2 \to \infty} \le \min(\|S\|_{\max}^{1/2},
\sqrt{\lambda_1(S)}\,\|U\|_{2 \to \infty})$. -/
theorem restrictRows_mul_sqrt_eigenval_maxRowEuclideanNorm_le
    (hU : IsSparseLeadingEigenframe S J k U) :
    Matrix.maxRowEuclideanNorm
        (restrictRows J U * Matrix.diagonal (fun j : Fin k ↦ Real.sqrt (eigenval S j.val))) ≤
      min (Real.sqrt (maxEntryNorm S)) (Real.sqrt (eigenval S 0) * U.maxRowEuclideanNorm) := by
  refine le_min ?_ ?_
  · obtain ⟨Uperp, d, _, _, _, hdec, hd_nn, _⟩ := exists_submatrix_compl_spectral_decomp hU
    let M : Matrix J (Fin k) ℝ :=
      restrictRows J U * Matrix.diagonal (fun j : Fin k ↦ Real.sqrt (eigenval S j.val))
    have hM_le : ∀ i : J, M.rowL2Norm i ≤ Real.sqrt (maxEntryNorm S) := fun i ↦ by
      refine (sq_le_sq₀ (M.rowL2Norm_nonneg i) (Real.sqrt_nonneg _)).mp ?_
      rw [M.rowL2Norm_sq i, Real.sq_sqrt (maxEntryNorm_nonneg S)]
      have hdiag := congrFun (congrFun hdec i) i
      have hrow_sq : ∑ j : Fin k, M i j ^ 2 =
          (restrictRows J U * topEigenDiag S k * (restrictRows J U)ᵀ) i i := by
        simp only [M, topEigenDiag_def, Matrix.mul_apply, Matrix.transpose_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_eq_single j (fun l _ hlj ↦ by simp [Matrix.diagonal_apply_ne _ hlj])
          (fun h ↦ absurd (Finset.mem_univ j) h), Matrix.diagonal_apply_eq,
          Finset.sum_eq_single j (fun l _ hlj ↦ by simp [Matrix.diagonal_apply_ne _ hlj])
          (fun h ↦ absurd (Finset.mem_univ j) h), Matrix.diagonal_apply_eq,
          mul_pow, Real.sq_sqrt (eigenval_nonneg_of_posSemidef hU.1 j.val)]
        ring
      have hrem_nn : 0 ≤ (Uperp * Matrix.diagonal d * Uperpᵀ) i i := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        exact Finset.sum_nonneg fun r _ ↦ by
          rw [Finset.sum_eq_single r (fun l _ hlr ↦ by simp [Matrix.diagonal_apply_ne _ hlr])
            (fun h ↦ absurd (Finset.mem_univ r) h), Matrix.diagonal_apply_eq,
            show Uperp i r * d r * Uperp i r = d r * (Uperp i r) ^ 2 by ring]
          exact mul_nonneg (hd_nn r) (sq_nonneg _)
      have hle_entry :
          (restrictRows J U * topEigenDiag S k * (restrictRows J U)ᵀ) i i ≤ S i.1 i.1 := by
        have h1 : S i.1 i.1 = (restrictRows J U * topEigenDiag S k * (restrictRows J U)ᵀ) i i +
            (Uperp * Matrix.diagonal d * Uperpᵀ) i i := hdiag
        linarith
      exact hrow_sq.trans_le (hle_entry.trans ((le_abs_self _).trans
        (abs_entry_le_maxEntryNorm S i.1 i.1)))
    exact (Matrix.maxRowEuclideanNorm_le_iff_rowL2Norm M (Real.sqrt_nonneg _)).mpr hM_le
  · calc Matrix.maxRowEuclideanNorm
          (restrictRows J U * Matrix.diagonal (fun j : Fin k ↦ Real.sqrt (eigenval S j.val)))
        ≤ U.maxRowEuclideanNorm *
            Matrix.spectralNorm (Matrix.diagonal fun j : Fin k ↦ Real.sqrt (eigenval S j.val)) := by
          rw [← restrictRows_maxRowEuclideanNorm_eq hU]; exact maxRowEuclideanNorm_mul_le _ _
      _ ≤ U.maxRowEuclideanNorm * Real.sqrt (eigenval S 0) := by
          refine mul_le_mul_of_nonneg_left
            (spectralNorm_diagonal_le (Real.sqrt_nonneg _) fun j ↦ ?_) U.maxRowEuclideanNorm_nonneg
          rw [abs_of_nonneg (Real.sqrt_nonneg _)]
          exact Real.sqrt_le_sqrt (eigenval_antitone hU.1 (Nat.zero_le j.val))
      _ = Real.sqrt (eigenval S 0) * U.maxRowEuclideanNorm := mul_comm _ _

end SparsePCAModel

/-! ### 2. Deterministic Block Expansion and Finite Sylvester / Binomial Bounds -/

section DeterministicDecompositions

private theorem cfc_sqrt_transpose_eq {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) :
    (CFC.sqrt S)ᵀ = CFC.sqrt S := by
  have hh : (CFC.sqrt S).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hh.eq

/-- Off-diagonal block $(S^{1/2})_{J J^c} \in \mathbb{R}^{J \times J^c}$ of `CFC.sqrt S`. -/
noncomputable def sigmaSqrtOffDiag {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ)
    (J : Finset (Fin p)) : Matrix J (Jᶜ : Finset (Fin p)) ℝ :=
  (CFC.sqrt S).submatrix Subtype.val Subtype.val

theorem sigmaSqrtOffDiag_def {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) (J : Finset (Fin p)) :
    sigmaSqrtOffDiag S J = (CFC.sqrt S).submatrix Subtype.val Subtype.val := rfl

/-- Four-block expansion of $(S^{1/2} D S^{1/2})_{JJ}$ along $J \sqcup J^c$. -/
theorem sqrt_mul_mul_sqrt_submatrix_blocks {p : ℕ} (S D : Matrix (Fin p) (Fin p) ℝ)
    (J : Finset (Fin p)) :
    (CFC.sqrt S * D * CFC.sqrt S).submatrix (Subtype.val : J → Fin p) Subtype.val =
      let S_JJ : Matrix J J ℝ := (CFC.sqrt S).submatrix Subtype.val Subtype.val
      let S_JJc := sigmaSqrtOffDiag S J
      let D_JJ : Matrix J J ℝ := D.submatrix Subtype.val Subtype.val
      let D_JJc : Matrix J (Jᶜ : Finset (Fin p)) ℝ := D.submatrix Subtype.val Subtype.val
      let D_JcJ : Matrix (Jᶜ : Finset (Fin p)) J ℝ := D.submatrix Subtype.val Subtype.val
      let D_JcJc : Matrix (Jᶜ : Finset (Fin p)) (Jᶜ : Finset (Fin p)) ℝ :=
        D.submatrix Subtype.val Subtype.val
      S_JJ * D_JJ * S_JJ + S_JJc * D_JcJ * S_JJ + S_JJ * D_JJc * S_JJcᵀ +
        S_JJc * D_JcJc * S_JJcᵀ := by
  have hS_entry : ∀ a b : Fin p, CFC.sqrt S b a = CFC.sqrt S a b :=
    fun a b ↦ congrFun (congrFun (cfc_sqrt_transpose_eq S) a) b
  ext i₁ i₂
  simp only [sigmaSqrtOffDiag_def, Matrix.submatrix_apply, Matrix.add_apply, Matrix.mul_apply,
    Matrix.transpose_apply]
  have hsplit : ∀ f : Fin p → ℝ, (∑ l : Fin p, f l) =
      (∑ l : J, f l.1) + ∑ l : (Jᶜ : Finset (Fin p)), f l.1 := fun f ↦ by
    rw [Finset.sum_coe_sort J, Finset.sum_coe_sort Jᶜ, Finset.sum_add_sum_compl]
  rw [hsplit]
  have hinner : ∀ l : Fin p, (∑ m : Fin p, CFC.sqrt S i₁.1 m * D m l) =
      (∑ m : J, CFC.sqrt S i₁.1 m.1 * D m.1 l) +
        ∑ m : (Jᶜ : Finset (Fin p)), CFC.sqrt S i₁.1 m.1 * D m.1 l := fun l ↦ hsplit _
  simp_rw [hinner, add_mul, Finset.sum_add_distrib]
  have h1 : ∀ l₂ : (Jᶜ : Finset (Fin p)),
      CFC.sqrt S l₂.1 i₂.1 = CFC.sqrt S i₂.1 l₂.1 := fun l₂ ↦ hS_entry i₂.1 l₂.1
  simp_rw [h1]; abel

/-- Empirical-covariance four-block identity for observations $X = Y S^{1/2}$:
$(\hat\Sigma - S)_{JJ}$ decomposes into the four blocks of $\frac{1}{n} Y^\top Y - I_p$. -/
theorem empiricalCov_sub_submatrix_blocks {n p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosSemidef) (Y : Matrix (Fin n) (Fin p) ℝ) (J : Finset (Fin p)) :
    (empiricalCov (Y * CFC.sqrt S) - S).submatrix (Subtype.val : J → Fin p) Subtype.val =
      let S_JJ : Matrix J J ℝ := (CFC.sqrt S).submatrix Subtype.val Subtype.val
      let S_JJc := sigmaSqrtOffDiag S J
      let D := empiricalCov Y - 1
      let D_JJ : Matrix J J ℝ := D.submatrix Subtype.val Subtype.val
      let D_JJc : Matrix J (Jᶜ : Finset (Fin p)) ℝ := D.submatrix Subtype.val Subtype.val
      let D_JcJ : Matrix (Jᶜ : Finset (Fin p)) J ℝ := D.submatrix Subtype.val Subtype.val
      let D_JcJc : Matrix (Jᶜ : Finset (Fin p)) (Jᶜ : Finset (Fin p)) ℝ :=
        D.submatrix Subtype.val Subtype.val
      S_JJ * D_JJ * S_JJ + S_JJc * D_JcJ * S_JJ + S_JJ * D_JJc * S_JJcᵀ +
        S_JJc * D_JcJc * S_JJcᵀ := by
  have hcov : empiricalCov (Y * CFC.sqrt S) - S =
      CFC.sqrt S * (empiricalCov Y - 1) * CFC.sqrt S := by
    rw [empiricalCov_def, empiricalCov_def, Matrix.transpose_mul, cfc_sqrt_transpose_eq S,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, CFC.sqrt_mul_sqrt_self S hS.nonneg]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  rw [hcov]; exact sqrt_mul_mul_sqrt_submatrix_blocks S (empiricalCov Y - 1) J

/-- Finite **Sylvester telescoping expansion** of order `M`: if
$E = \hat\Sigma_{JJ} - U_J \Lambda U_J^\top$,
$\hat\Sigma_{JJ} \tilde U_J = \tilde U_J \tilde\Lambda$, and `IsUnit tildeLam.det`, then
$\tilde U_J = \sum_{m=0}^{M-1} E^m (U_J \Lambda U_J^\top) \tilde U_J \tilde\Lambda^{-(m+1)} +
E^M \tilde U_J \tilde\Lambda^{-M}$. -/
theorem sylvester_telescoping_expansion {s : Type*} [Fintype s] [DecidableEq s] {k : ℕ}
    {hatSigma_JJ E : Matrix s s ℝ} {U_J Utilde_J : Matrix s (Fin k) ℝ}
    {Lam tildeLam : Matrix (Fin k) (Fin k) ℝ} (hE : E = hatSigma_JJ - U_J * Lam * U_Jᵀ)
    (heig : hatSigma_JJ * Utilde_J = Utilde_J * tildeLam) (hinv : IsUnit tildeLam.det) (M : ℕ) :
    Utilde_J =
      (∑ m ∈ Finset.range M, E ^ m * (U_J * Lam * U_Jᵀ) * Utilde_J * (tildeLam⁻¹) ^ (m + 1)) +
        E ^ M * Utilde_J * (tildeLam⁻¹) ^ M := by
  have hstep1 : Utilde_J =
      (U_J * Lam * U_Jᵀ) * Utilde_J * tildeLam⁻¹ + E * Utilde_J * tildeLam⁻¹ := by
    have hsum : (U_J * Lam * U_Jᵀ) * Utilde_J + E * Utilde_J = Utilde_J * tildeLam := by
      rw [hE, Matrix.sub_mul, add_sub_cancel, heig]
    rw [← Matrix.add_mul, hsum, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hinv, Matrix.mul_one]
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, add_assoc]
    have hstep : E ^ M * Utilde_J * (tildeLam⁻¹) ^ M =
        E ^ M * (U_J * Lam * U_Jᵀ) * Utilde_J * (tildeLam⁻¹) ^ (M + 1) +
          E ^ (M + 1) * Utilde_J * (tildeLam⁻¹) ^ (M + 1) := by
      calc E ^ M * Utilde_J * (tildeLam⁻¹) ^ M
          = E ^ M * ((U_J * Lam * U_Jᵀ) * Utilde_J * tildeLam⁻¹ +
              E * Utilde_J * tildeLam⁻¹) * (tildeLam⁻¹) ^ M := by nth_rw 1 [hstep1]
        _ = E ^ M * (U_J * Lam * U_Jᵀ) * Utilde_J * (tildeLam⁻¹) ^ (M + 1) +
              E ^ (M + 1) * Utilde_J * (tildeLam⁻¹) ^ (M + 1) := by
            simp only [Matrix.mul_add, Matrix.add_mul, _root_.pow_succ, Matrix.mul_assoc]
            rw [show tildeLam⁻¹ * (tildeLam⁻¹) ^ M = (tildeLam⁻¹) ^ M * tildeLam⁻¹ from
              (Commute.refl tildeLam⁻¹).pow_right M]
    conv_lhs => rw [ih, hstep]

/-- Noncommutative binomial decomposition bound for $S_\perp E^m U_J$ ($E = \Delta + S_\perp$,
$S_\perp U_J = 0$, $U_J$ with orthonormal columns, $m \ge 1$). -/
theorem perp_binomial_maxRowEuclideanNorm_le {s : Type*} [Fintype s] [DecidableEq s] {k : ℕ}
    {E Δ S_perp : Matrix s s ℝ} {U_J : Matrix s (Fin k) ℝ}
    (hE : E = Δ + S_perp) (horth : S_perp * U_J = 0) (hUJ : U_J.IsOrthonormalCols)
    {m : ℕ} (hm : 1 ≤ m) :
    (S_perp * E ^ m * U_J).maxRowEuclideanNorm ≤
      (S_perp ^ m * Δ * U_J).maxRowEuclideanNorm +
        (if 2 ≤ m then
          Matrix.spectralNorm S_perp * ((m * (m - 1) : ℝ) / 2) * Matrix.spectralNorm Δ ^ 2 *
            (Matrix.spectralNorm Δ + Matrix.spectralNorm S_perp) ^ (m - 2)
        else 0) := by
  let a := Matrix.spectralNorm Δ
  let b := Matrix.spectralNorm S_perp
  have ha : 0 ≤ a := Matrix.spectralNorm_nonneg Δ
  have hb : 0 ≤ b := Matrix.spectralNorm_nonneg S_perp
  have hEnorm : Matrix.spectralNorm E ≤ a + b := hE ▸ Matrix.spectralNorm_add_le Δ S_perp
  have hS_pow_norm : ∀ r : ℕ, Matrix.spectralNorm (S_perp ^ r) ≤ b ^ r := fun r ↦ by
    induction r with
    | zero =>
      open scoped Matrix.Norms.L2Operator in
      simpa [Matrix.spectralNorm_eq_l2OpNorm] using (Matrix.l2_opNorm_one_le (n := s) (𝕜 := ℝ))
    | succ r ihr =>
      rw [pow_succ, pow_succ]
      exact (Matrix.spectralNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ihr hb)
  have hrec : ∀ n : ℕ, ∃ R : Matrix s (Fin k) ℝ,
      E ^ (n + 1) * U_J = S_perp ^ n * Δ * U_J + R ∧
        (if n = 0 then R = 0 else
          Matrix.spectralNorm R ≤ ((n + 1 : ℝ) * n / 2) * a ^ 2 * (a + b) ^ (n - 1)) := by
    intro n; induction n with
    | zero =>
      refine ⟨0, ?_, by simp⟩
      rw [pow_one, pow_zero, Matrix.one_mul, add_zero, hE, Matrix.add_mul, horth, add_zero]
    | succ n ihn =>
      obtain ⟨R, hR_eq, hR_bd⟩ := ihn
      let R' : Matrix s (Fin k) ℝ := Δ * (S_perp ^ n * Δ * U_J) + E * R
      have hEq' : E ^ (n + 2) * U_J = S_perp ^ (n + 1) * Δ * U_J + R' := by
        calc E ^ (n + 2) * U_J = E * (E ^ (n + 1) * U_J) := by
              rw [pow_succ' E (n + 1), Matrix.mul_assoc]
          _ = (Δ + S_perp) * (S_perp ^ n * Δ * U_J) + E * R := by rw [hR_eq, Matrix.mul_add, ← hE]
          _ = S_perp ^ (n + 1) * Δ * U_J + R' := by
              simp only [R', Matrix.add_mul, pow_succ' S_perp n, Matrix.mul_assoc]; abel
      refine ⟨R', hEq', ?_⟩
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have hterm1 : Matrix.spectralNorm (Δ * (S_perp ^ n * Δ * U_J)) ≤ a ^ 2 * (a + b) ^ n := by
        have h1 : Matrix.spectralNorm (S_perp ^ n * Δ * U_J) ≤ b ^ n * a :=
          (Matrix.spectralNorm_mul_le _ _).trans <|
            (mul_le_mul_of_nonneg_left hUJ.spectralNorm_le_one (Matrix.spectralNorm_nonneg _)).trans
              ((mul_one _).trans_le ((Matrix.spectralNorm_mul_le _ _).trans
                (mul_le_mul_of_nonneg_right (hS_pow_norm n) ha)))
        exact (Matrix.spectralNorm_mul_le _ _).trans <|
          (mul_le_mul_of_nonneg_left h1 ha).trans <|
            (by ring_nf : a * (b ^ n * a) = a ^ 2 * b ^ n).trans_le
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb (le_add_of_nonneg_left ha) n)
                (sq_nonneg a))
      rcases eq_or_ne n 0 with rfl | hn0
      · simp only [↓reduceIte] at hR_bd; subst hR_bd; simpa [R'] using hterm1
      · simp only [hn0, ↓reduceIte] at hR_bd
        have hterm2 :
            Matrix.spectralNorm (E * R) ≤ ((n + 1 : ℝ) * n / 2) * a ^ 2 * (a + b) ^ n := by
          have hpow : (a + b) * (a + b) ^ (n - 1) = (a + b) ^ n := by
            conv_rhs => rw [← Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0), pow_succ']
          exact (Matrix.spectralNorm_mul_le _ _).trans <|
            (mul_le_mul hEnorm hR_bd (Matrix.spectralNorm_nonneg R) (add_nonneg ha hb)).trans_eq
              (by rw [show (a + b) * (((n + 1 : ℝ) * n / 2) * a ^ 2 * (a + b) ^ (n - 1)) =
                ((n + 1 : ℝ) * n / 2) * a ^ 2 * ((a + b) * (a + b) ^ (n - 1)) by ring, hpow])
        have hcomb : 1 + (n + 1 : ℝ) * n / 2 ≤ ((n + 1 : ℕ) + 1 : ℝ) * (n + 1 : ℕ) / 2 := by
          push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
        calc Matrix.spectralNorm R'
            ≤ a ^ 2 * (a + b) ^ n + ((n + 1 : ℝ) * n / 2) * a ^ 2 * (a + b) ^ n :=
              (Matrix.spectralNorm_add_le _ _).trans (add_le_add hterm1 hterm2)
          _ = (1 + (n + 1 : ℝ) * n / 2) * (a ^ 2 * (a + b) ^ n) := by ring
          _ ≤ (((n + 1 : ℕ) + 1 : ℝ) * (n + 1 : ℕ) / 2) * a ^ 2 * (a + b) ^ ((n + 1) - 1) := by
              simpa [mul_assoc] using mul_le_mul_of_nonneg_right hcomb
                (mul_nonneg (sq_nonneg a) (pow_nonneg (add_nonneg ha hb) n))
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  obtain ⟨R, hR_eq, hR_bd⟩ := hrec n
  have hmul_S : S_perp * E ^ (n + 1) * U_J = S_perp ^ (n + 1) * Δ * U_J + S_perp * R := by
    rw [Matrix.mul_assoc S_perp, hR_eq, Matrix.mul_add, pow_succ' S_perp n]
    simp only [Matrix.mul_assoc]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [↓reduceIte] at hR_bd; subst hR_bd
    rw [hmul_S, Matrix.mul_zero, add_zero, ite_eq_right_iff.mpr (by omega), add_zero]
  · have hm2 : 2 ≤ n + 1 := by omega
    simp only [hn0, ↓reduceIte] at hR_bd; simp only [hm2, ↓reduceIte]
    have htri : (S_perp ^ (n + 1) * Δ * U_J + S_perp * R).maxRowEuclideanNorm ≤
        (S_perp ^ (n + 1) * Δ * U_J).maxRowEuclideanNorm + (S_perp * R).maxRowEuclideanNorm :=
      ((S_perp ^ (n + 1) * Δ * U_J + S_perp * R).maxRowEuclideanNorm_le_iff_rowL2Norm
        (add_nonneg (Matrix.maxRowEuclideanNorm_nonneg _)
          (Matrix.maxRowEuclideanNorm_nonneg _))).mpr fun i ↦
        (Matrix.rowL2Norm_add_le _ _ i).trans
          (add_le_add (Matrix.rowL2Norm_le_maxRowEuclideanNorm _ i)
            (Matrix.rowL2Norm_le_maxRowEuclideanNorm _ i))
    rw [hmul_S]
    have hSR : (S_perp * R).maxRowEuclideanNorm ≤
        b * (((n + 1 : ℝ) * n / 2) * a ^ 2 * (a + b) ^ (n - 1)) :=
      (maxRowEuclideanNorm_le_spectralNorm _).trans <|
        (Matrix.spectralNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hR_bd hb)
    have hrw : b * (((n + 1 : ℝ) * n / 2) * a ^ 2 * (a + b) ^ (n - 1)) =
        Matrix.spectralNorm S_perp * ((((n.succ : ℝ) * (n.succ - 1 : ℝ)) : ℝ) / 2) *
          Matrix.spectralNorm Δ ^ 2 *
          (Matrix.spectralNorm Δ + Matrix.spectralNorm S_perp) ^ (n.succ - 2) := by
      rw [show (n.succ - 2) = n - 1 by omega]; push_cast; simp only [a, b]; ring
    exact htri.trans (add_le_add (le_refl _) (hSR.trans_eq hrw))

end DeterministicDecompositions

/-! ### 3. Off-Diagonal Matrix Square Root Properties and Spiked Counterexample -/

section SigmaSqrtOffDiag

private theorem cfc_sqrt_mulVec_of_mulVec_eq {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosSemidef) {u : Fin p → ℝ} {μ : ℝ} (heig : S *ᵥ u = μ • u) :
    CFC.sqrt S *ᵥ u = Real.sqrt μ • u := by
  let R := CFC.sqrt S
  have hR_psd : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)
  have hR_herm : R.IsHermitian := hR_psd.isHermitian
  have hR_sq : R * R = S := CFC.sqrt_mul_sqrt_self S hS.nonneg
  let b := hR_herm.eigenvectorBasis
  let x : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 u
  have hRb : ∀ i : Fin p, R.toEuclideanLin (b i) = hR_herm.eigenvalues i • b i := fun i ↦ by
    ext r; exact congrFun (hR_herm.mulVec_eigenvectorBasis i) r
  have hR2b : ∀ i : Fin p,
      (R * R - μ • (1 : Matrix (Fin p) (Fin p) ℝ)).toEuclideanLin (b i) =
        (hR_herm.eigenvalues i ^ 2 - μ) • b i := fun i ↦ by
    rw [map_sub, LinearMap.sub_apply, toEuclideanLin_mul_apply, hRb, map_smul, hRb, smul_smul,
      ← sq, map_smul, LinearMap.smul_apply, toEuclideanLin_one_apply, sub_smul]
  have hR2x : (R * R - μ • (1 : Matrix (Fin p) (Fin p) ℝ)).toEuclideanLin x = 0 := by
    ext r; simp [x, hR_sq, heig]
  have h0 := LinearMap.sq_norm_apply_eq_sum_of_eigenbasis
    (R * R - μ • (1 : Matrix (Fin p) (Fin p) ℝ)).toEuclideanLin b hR2b x
  rw [hR2x, norm_zero, zero_pow two_ne_zero] at h0
  have hterm0 : ∀ i : Fin p,
      ‖hR_herm.eigenvalues i ^ 2 - μ‖ ^ 2 * ‖b.repr x i‖ ^ 2 = 0 := fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ by positivity)).mp h0.symm i (Finset.mem_univ i)
  have hR1b : ∀ i : Fin p,
      (R - Real.sqrt μ • (1 : Matrix (Fin p) (Fin p) ℝ)).toEuclideanLin (b i) =
        (hR_herm.eigenvalues i - Real.sqrt μ) • b i := fun i ↦ by
    rw [map_sub, LinearMap.sub_apply, hRb, map_smul, LinearMap.smul_apply,
      toEuclideanLin_one_apply, sub_smul]
  have h1 := LinearMap.sq_norm_apply_eq_sum_of_eigenbasis
    (R - Real.sqrt μ • (1 : Matrix (Fin p) (Fin p) ℝ)).toEuclideanLin b hR1b x
  have hsum1 : ∑ i : Fin p, ‖hR_herm.eigenvalues i - Real.sqrt μ‖ ^ 2 * ‖b.repr x i‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rcases mul_eq_zero.mp (hterm0 i) with hsq | hrepr
      · have hev_sq : hR_herm.eigenvalues i ^ 2 = μ :=
          sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
        rw [show hR_herm.eigenvalues i = Real.sqrt μ by
          rw [← hev_sq, Real.sqrt_sq (hR_psd.eigenvalues_nonneg i)]]; simp
      · rw [sq_eq_zero_iff, norm_eq_zero] at hrepr; simp [hrepr]
  have hdiff0 : (R - Real.sqrt μ • (1 : Matrix (Fin p) (Fin p) ℝ)).toEuclideanLin x = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (h1.trans hsum1))
  ext r; have hr := congrArg (fun v : EuclideanSpace ℝ (Fin p) ↦ v.ofLp r) hdiff0
  simp only [x, Matrix.toLpLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.sub_apply, Pi.smul_apply, WithLp.ofLp_zero, Pi.zero_apply] at hr
  exact sub_eq_zero.mp hr

/-- Sharp spectral norm bound $\|(\Sigma^{1/2})_{J J^c}\| \le \sqrt{\lambda_1(\Sigma)}$. -/
theorem sigmaSqrtOffDiag_spectralNorm_le {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosSemidef) (J : Finset (Fin p)) :
    Matrix.spectralNorm (sigmaSqrtOffDiag S J) ≤ Real.sqrt (eigenval S 0) := by
  let R := CFC.sqrt S
  have hR_norm_sq : Matrix.spectralNorm R ^ 2 = eigenval S 0 := by
    rw [← Matrix.spectralNorm_transpose_mul_self R, cfc_sqrt_transpose_eq S,
      CFC.sqrt_mul_sqrt_self S hS.nonneg, eigenval_zero_eq_spectralNorm_of_posSemidef hS]
  have hR_norm : Matrix.spectralNorm R = Real.sqrt (eigenval S 0) := by
    rw [← hR_norm_sq, Real.sqrt_sq (Matrix.spectralNorm_nonneg R)]
  let PJ : Matrix (Fin p) J ℝ := (1 : Matrix (Fin p) (Fin p) ℝ).submatrix id Subtype.val
  let PJc : Matrix (Fin p) (Jᶜ : Finset (Fin p)) ℝ :=
    (1 : Matrix (Fin p) (Fin p) ℝ).submatrix id Subtype.val
  have hPJ : PJ.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext i₁ i₂
    simp only [PJ, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply]
    rw [Finset.sum_eq_single i₁.1 (fun l _ hl ↦ by simp [hl])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    by_cases h : i₁ = i₂ <;> simp [h]
  have hPJc : PJc.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext c₁ c₂
    simp only [PJc, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply]
    rw [Finset.sum_eq_single c₁.1 (fun l _ hl ↦ by simp [hl])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    by_cases h : c₁ = c₂ <;> simp [h]
  have hcomp : sigmaSqrtOffDiag S J = PJᵀ * R * PJc := by
    ext i c
    simp only [sigmaSqrtOffDiag_def, PJ, PJc, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.submatrix_apply, id_eq, Matrix.one_apply]
    rw [Finset.sum_eq_single c.1 (fun l _ hl ↦ by simp [hl])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    rw [Finset.sum_eq_single i.1 (fun l _ hl ↦ by simp [hl])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [R]
  rw [hcomp]
  calc Matrix.spectralNorm (PJᵀ * R * PJc)
      ≤ Matrix.spectralNorm (PJᵀ * R) * Matrix.spectralNorm PJc := Matrix.spectralNorm_mul_le _ _
    _ ≤ (Matrix.spectralNorm PJᵀ * Matrix.spectralNorm R) * 1 :=
        mul_le_mul (Matrix.spectralNorm_mul_le _ _) hPJc.spectralNorm_le_one
          (Matrix.spectralNorm_nonneg _) (mul_nonneg (Matrix.spectralNorm_nonneg _)
            (Matrix.spectralNorm_nonneg _))
    _ ≤ (1 * Real.sqrt (eigenval S 0)) * 1 := by
        rw [Matrix.spectralNorm_transpose, hR_norm]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hPJ.spectralNorm_le_one (Real.sqrt_nonneg _)) zero_le_one
    _ = Real.sqrt (eigenval S 0) := by ring

/-- Spectral norm bound $\|(\Sigma^{1/2})_{J J^c}\| \le 2\sqrt{\lambda_1(\Sigma)}$. -/
theorem prop_sigma_props_norm {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    {J : Finset (Fin p)} {k : ℕ} {U : Matrix (Fin p) (Fin k) ℝ}
    (hU : IsSparseLeadingEigenframe S J k U) :
    Matrix.spectralNorm (sigmaSqrtOffDiag S J) ≤ 2 * Real.sqrt (eigenval S 0) :=
  (sigmaSqrtOffDiag_spectralNorm_le hU.1 J).trans (by linarith [Real.sqrt_nonneg (eigenval S 0)])

/-- Under `IsSparseLeadingEigenframe S J k U`, $(S^{1/2})_{J J^c}^\top U_J = 0$. -/
theorem sigmaSqrtOffDiag_transpose_mul_eq_zero {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    {J : Finset (Fin p)} {k : ℕ} {U : Matrix (Fin p) (Fin k) ℝ}
    (hU : IsSparseLeadingEigenframe S J k U) :
    (sigmaSqrtOffDiag S J)ᵀ * restrictRows J U = 0 := by
  let R := CFC.sqrt S
  ext c j
  have heig_col : S *ᵥ (fun r ↦ U r j) = eigenval S j.val • (fun r ↦ U r j) := by
    ext r; have hr := congrFun (congrFun hU.2.1.2.2 r) j
    simp only [Matrix.mul_apply, topEigenDiag_def] at hr
    rw [Finset.sum_eq_single j (fun l _ hlj ↦ by simp [Matrix.diagonal_apply_ne _ hlj])
      (fun h ↦ absurd (Finset.mem_univ j) h), Matrix.diagonal_apply_eq] at hr
    simpa [Matrix.mulVec, dotProduct, mul_comm] using hr
  have hsqrt_col := congrFun (cfc_sqrt_mulVec_of_mulVec_eq hU.1 heig_col) c.1
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
    hU.2.2 c.1 (Finset.mem_compl.mp c.2) j, mul_zero] at hsqrt_col
  rw [Matrix.mul_apply, Matrix.zero_apply]
  calc ∑ i : J, (sigmaSqrtOffDiag S J)ᵀ c i * restrictRows J U i j
      = ∑ i : J, R c.1 i.1 * U i.1 j := Finset.sum_congr rfl fun i _ ↦ by
          simp only [sigmaSqrtOffDiag_def, Matrix.transpose_apply, Matrix.submatrix_apply,
            restrictRows_apply]
          exact congrArg (· * U i.1 j) (congrFun (congrFun (cfc_sqrt_transpose_eq S) c.1) i.1)
    _ = ∑ r : Fin p, R c.1 r * U r j := by
        rw [Finset.sum_coe_sort J (fun r ↦ R c.1 r * U r j)]
        exact Finset.sum_subset (Finset.subset_univ J) fun r _ hrJ ↦ by
          rw [hU.2.2 r hrJ j, mul_zero]
    _ = 0 := hsqrt_col

/-- Repaired left-singular-subspace containment for $(S^{1/2})_{J J^c}$. -/
theorem prop_sigma_props_leftSingularSubspace {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    {J : Finset (Fin p)} {k : ℕ} {U : Matrix (Fin p) (Fin k) ℝ}
    (hU : IsSparseLeadingEigenframe S J k U) {r : Type*} [Fintype r] [DecidableEq r]
    {Uperp : Matrix J r ℝ} (hsum : restrictRows J U * (restrictRows J U)ᵀ + Uperp * Uperpᵀ = 1) :
    Uperp * Uperpᵀ * sigmaSqrtOffDiag S J = sigmaSqrtOffDiag S J ∧
      LinearMap.range (sigmaSqrtOffDiag S J).toEuclideanLin ≤
        LinearMap.range Uperp.toEuclideanLin := by
  have hzero : (restrictRows J U)ᵀ * sigmaSqrtOffDiag S J = 0 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using
      congrArg Matrix.transpose (sigmaSqrtOffDiag_transpose_mul_eq_zero hU)
  have hproj : Uperp * Uperpᵀ * sigmaSqrtOffDiag S J = sigmaSqrtOffDiag S J := by
    have h1 : restrictRows J U * (restrictRows J U)ᵀ * sigmaSqrtOffDiag S J +
        Uperp * Uperpᵀ * sigmaSqrtOffDiag S J = sigmaSqrtOffDiag S J := by
      rw [← Matrix.add_mul, hsum, Matrix.one_mul]
    have h2 : restrictRows J U * (restrictRows J U)ᵀ * sigmaSqrtOffDiag S J = 0 := by
      rw [Matrix.mul_assoc, hzero, Matrix.mul_zero]
    rwa [h2, zero_add] at h1
  refine ⟨hproj, ?_⟩; rintro _ ⟨x, rfl⟩
  refine ⟨(Uperpᵀ * sigmaSqrtOffDiag S J).toEuclideanLin x, ?_⟩
  rw [← toEuclideanLin_mul_apply, ← Matrix.mul_assoc, hproj]

/-- Concrete 3-dimensional Johnstone spiked covariance matrix $S = \mathrm{diag}(4, 1, 1)$. -/
def spikedCovExample : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![4, 1, 1]

/-- Support set $J = \{0, 1\} \subseteq \mathrm{Fin}\,3$ of cardinality $s = 2$. -/
def spikedSupportExample : Finset (Fin 3) := {0, 1}

/-- Unit leading eigenvector $e_0 \in \mathbb{R}^{3 \times 1}$ supported on `{0, 1}`. -/
def spikedFrameExample : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0

/-- Spiked-covariance counterexample: `spikedCovExample`, `spikedSupportExample`, and
`spikedFrameExample` satisfy `IsSparseLeadingEigenframe`,
$2 \lambda_2(S) < (1 - 1/32)\lambda_1(S)$, and $(S^{1/2})_{J J^c} = 0$, so no
orthonormal complement $U_\perp \in \mathbb{R}^{J \times 1}$ satisfies
$\mathrm{range}(U_\perp) \subseteq \mathrm{range}((S^{1/2})_{J J^c})$. -/
theorem not_compl_le_range_sigmaSqrtOffDiag_spiked :
    IsSparseLeadingEigenframe spikedCovExample spikedSupportExample 1 spikedFrameExample ∧
      2 * eigenval spikedCovExample 1 < (1 - 1 / 32 : ℝ) * eigenval spikedCovExample 0 ∧
      sigmaSqrtOffDiag spikedCovExample spikedSupportExample = 0 ∧
      ∀ Uperp : Matrix spikedSupportExample (Fin 1) ℝ, Uperp.IsOrthonormalCols →
        ¬ LinearMap.range Uperp.toEuclideanLin ≤
            LinearMap.range
              (sigmaSqrtOffDiag spikedCovExample spikedSupportExample).toEuclideanLin := by
  have hpsd : spikedCovExample.PosSemidef :=
    Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hdiag_char : spikedCovExample.charpoly = (Matrix.diagonal ![4, 1, 1]).charpoly := rfl
  have hev_fn : hpsd.isHermitian.eigenvalues₀ = ![4, 1, 1] ∘ finCongr (Fintype.card_fin 3) := by
    have hroots : spikedCovExample.charpoly.roots =
        Multiset.map (![4, 1, 1] : Fin 3 → ℝ) Finset.univ.val := by
      rw [hdiag_char, Matrix.charpoly_diagonal, Polynomial.roots_prod]
      · simp
      · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
    have hsort : (spikedCovExample.charpoly.roots.map RCLike.re).sort (· ≥ ·) =
        List.ofFn (![4, 1, 1] : Fin 3 → ℝ) := by
      have hanti : Antitone (![4, 1, 1] : Fin 3 → ℝ) := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp at hij ⊢
      rw [hroots, Multiset.map_map, Function.comp_def]
      simp only [RCLike.re_to_real]
      have hmeq : Multiset.map (![4, 1, 1] : Fin 3 → ℝ) Finset.univ.val =
          ((List.ofFn (![4, 1, 1] : Fin 3 → ℝ) : List ℝ) : Multiset ℝ) := by
        simp [Fin.univ_val_map]
      rw [hmeq, Multiset.coe_sort]
      apply List.mergeSort_of_pairwise
      simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]; exact hanti.sortedGE_ofFn
    have hleft := hpsd.isHermitian.sort_roots_charpoly_eq_eigenvalues₀
    rw [hsort] at hleft
    have hfn : List.ofFn (![4, 1, 1] : Fin 3 → ℝ) =
        List.ofFn (hpsd.isHermitian.eigenvalues₀ ∘ (finCongr (Fintype.card_fin 3)).symm) := by
      rw [hleft]; exact (List.ofFn_inj.mpr (by ext i; rfl))
    have hcomp := List.ofFn_inj.mp hfn
    ext i; exact (congrFun hcomp (finCongr (Fintype.card_fin 3) i)).symm.trans (by simp)
  have hev0 : eigenval spikedCovExample 0 = 4 := by
    rw [eigenval_eq_eigenvalues₀ hpsd.isHermitian (by decide), hev_fn]; rfl
  have hev1 : eigenval spikedCovExample 1 = 1 := by
    rw [eigenval_eq_eigenvalues₀ hpsd.isHermitian (by decide), hev_fn]; rfl
  have hsparse : IsSparseLeadingEigenframe spikedCovExample spikedSupportExample 1
      spikedFrameExample := by
    refine ⟨hpsd, ⟨hpsd.isHermitian, ?_, ?_⟩, ?_⟩
    · rw [Matrix.isOrthonormalCols_iff]; ext j₁ j₂; fin_cases j₁; fin_cases j₂
      simp [spikedFrameExample, Matrix.mul_apply]
    · ext i j; fin_cases j
      change (spikedCovExample * spikedFrameExample) i 0 =
        (spikedFrameExample * topEigenDiag spikedCovExample 1) i 0
      rw [topEigenDiag_def]
      have htop : (fun j : Fin 1 ↦ eigenval spikedCovExample j.val) = fun _ ↦ 4 := by
        ext j; fin_cases j; exact hev0
      rw [htop]
      fin_cases i <;> simp [spikedCovExample, spikedFrameExample, Matrix.mul_apply]
    · intro i hi j; fin_cases j; fin_cases i <;>
        simp [spikedSupportExample, spikedFrameExample] at hi ⊢
  have hoff0 : sigmaSqrtOffDiag spikedCovExample spikedSupportExample = 0 := by
    ext i c
    have heig_c : spikedCovExample *ᵥ Pi.single c.1 1 = (1 : ℝ) • Pi.single c.1 1 := by
      have hc2 : c.1 = 2 := by
        rcases c with ⟨cval, hcval⟩; fin_cases cval <;> simp [spikedSupportExample] at hcval ⊢
      ext r; rw [hc2]; fin_cases r <;> simp [spikedCovExample, Matrix.mulVec_diagonal]
    have hsqrt_c := congrFun (cfc_sqrt_mulVec_of_mulVec_eq hpsd heig_c) i.1
    have hne : i.1 ≠ c.1 := fun h ↦ Finset.mem_compl.mp c.2 (h ▸ i.2)
    simp only [Real.sqrt_one, one_smul, Pi.single_eq_of_ne hne, Matrix.mulVec, dotProduct,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at hsqrt_c
    simpa [sigmaSqrtOffDiag_def] using hsqrt_c
  refine ⟨hsparse, by rw [hev0, hev1]; norm_num, hoff0, fun Uperp hUp hle ↦ ?_⟩
  rw [hoff0, map_zero, LinearMap.range_zero] at hle
  have hrank : Module.finrank ℝ (LinearMap.range Uperp.toEuclideanLin) = 1 := by
    rw [← Matrix.rank_eq_finrank_range_toEuclideanLin, hUp.rank_eq_card, Fintype.card_fin]
  have hle0 := Submodule.finrank_mono hle
  rw [hrank, finrank_bot] at hle0; exact Nat.not_succ_le_zero 0 hle0

end SigmaSqrtOffDiag

end Papers.arxiv_2202_04061

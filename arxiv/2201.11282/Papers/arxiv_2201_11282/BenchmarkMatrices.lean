module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamed Aslani, Davod Khojasteh Salkuyeh, "A
   block triangular preconditioner for a class of three-by-three block saddle point problems",
   arXiv:2201.11282 (v1), https://arxiv.org/abs/2201.11282. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import Papers.arxiv_2201_11282.SaddleSystem

import TauCeti.LinearAlgebra.Matrix.PosDef.Kronecker

/-!
# Finite-Difference and Weighted Kronecker Saddle-Point Benchmark Families

Formalizes under standard Lean axioms the parameterized three-by-three block saddle-point
benchmark families in Section 3 (Examples 1 and 2) of Hamed Aslani and Davod Khojasteh Salkuyeh, *A
block triangular preconditioner for a class of three-by-three block saddle point problems*
(`arXiv:2201.11282v1`):

1. **2D finite-difference Kronecker saddle-point family**:
   `Papers.arxiv_2201_11282.example1MeshSize`, `Papers.arxiv_2201_11282.example1MatrixT`,
   `Papers.arxiv_2201_11282.example1MatrixF`, `Papers.arxiv_2201_11282.example1MatrixE`,
   `Papers.arxiv_2201_11282.example1Laplacian2D`, `Papers.arxiv_2201_11282.example1MatrixA`,
   `Papers.arxiv_2201_11282.example1MatrixB`, and `Papers.arxiv_2201_11282.example1MatrixC`,
   establishing the bridge from `T` to `Matrix.dirichletLaplacian1D`, upper triangularity and exact
   determinant `(1 / h) ^ p` of `F`, positive definiteness of `T`, `E`, the 2D Kronecker Laplacian
   `I ⊗ T + T ⊗ I`, and `A`, full row rank of `B` and `C`, exact block dimensions (`2 * p ^ 2`, `p ^
   2`, `p ^ 2`) and matrix ranks, and unconditional nonsingularity and unique solvability of both
   $\mathcal{A}$ and $\mathcal{B}$ for all $p \in \mathbb{N}$.
2. **Weighted block-diagonal Kronecker saddle-point family**:
   `Papers.arxiv_2201_11282.example2MatrixW`, `Papers.arxiv_2201_11282.example2MatrixD1`,
   `Papers.arxiv_2201_11282.example2MatrixD2`, `Papers.arxiv_2201_11282.example2MatrixD3`,
   `Papers.arxiv_2201_11282.example2MatrixA`, `Papers.arxiv_2201_11282.example2MatrixEHat`,
   `Papers.arxiv_2201_11282.example2MatrixE`, `Papers.arxiv_2201_11282.example2MatrixB`, and
   `Papers.arxiv_2201_11282.example2MatrixC`, establishing exact block dimensions (`p * (p + 1) +
   4 * p ^ 2`, `2 * p ^ 2`, `p * (p + 1)`), unconditional positive definiteness of `A` and full row
   rank of `B` for all $p \in \mathbb{N}$, the $p = 1$ rank-deficiency counterexample (`E *ᵥ ![1, 2]
   = 0`, so `C = Eᵀ` lacks full row rank and $\mathcal{A}$, $\mathcal{B}$, $\mathcal{P}_{D2}$, and
   $\mathcal{P}_1$ are singular), and sharp full row rank of `C = Eᵀ` together with nonsingularity
   and unique solvability of $\mathcal{A}$ and $\mathcal{B}$ for all $p \ge 2$.

## Main declarations

- **2D finite-difference Kronecker family**: `Papers.arxiv_2201_11282.example1MeshSize`,
  `Papers.arxiv_2201_11282.example1MeshSize_def`,
  `Papers.arxiv_2201_11282.example1MeshSize_pos`,
  `Papers.arxiv_2201_11282.example1MeshSize_ne_zero`,
  `Papers.arxiv_2201_11282.one_div_example1MeshSize`, `Papers.arxiv_2201_11282.example1MatrixT`,
  `Papers.arxiv_2201_11282.example1MatrixT_def`,
  `Papers.arxiv_2201_11282.example1MatrixT_apply`,
  `Papers.arxiv_2201_11282.example1MatrixT_eq_dirichletLaplacian1D`,
  `Papers.arxiv_2201_11282.isSymm_example1MatrixT`,
  `Papers.arxiv_2201_11282.posDef_example1MatrixT`,
  `Papers.arxiv_2201_11282.isUnit_example1MatrixT`, `Papers.arxiv_2201_11282.example1MatrixF`,
  `Papers.arxiv_2201_11282.example1MatrixF_def`,
  `Papers.arxiv_2201_11282.example1MatrixF_apply`,
  `Papers.arxiv_2201_11282.blockTriangular_example1MatrixF`,
  `Papers.arxiv_2201_11282.det_example1MatrixF`,
  `Papers.arxiv_2201_11282.isUnit_example1MatrixF`, `Papers.arxiv_2201_11282.example1MatrixE`,
  `Papers.arxiv_2201_11282.example1MatrixE_def`,
  `Papers.arxiv_2201_11282.example1MatrixE_apply`,
  `Papers.arxiv_2201_11282.posDef_example1MatrixE`,
  `Papers.arxiv_2201_11282.isUnit_example1MatrixE`,
  `Papers.arxiv_2201_11282.example1Laplacian2D`,
  `Papers.arxiv_2201_11282.example1Laplacian2D_def`,
  `Papers.arxiv_2201_11282.example1Laplacian2D_eq_kroneckerSum`,
  `Papers.arxiv_2201_11282.posDef_example1Laplacian2D`,
  `Papers.arxiv_2201_11282.example1MatrixA`, `Papers.arxiv_2201_11282.example1MatrixA_def`,
  `Papers.arxiv_2201_11282.posDef_example1MatrixA`, `Papers.arxiv_2201_11282.example1MatrixB`,
  `Papers.arxiv_2201_11282.example1MatrixB_def`,
  `Papers.arxiv_2201_11282.hasFullRowRank_example1MatrixB`,
  `Papers.arxiv_2201_11282.example1MatrixC`, `Papers.arxiv_2201_11282.example1MatrixC_def`,
  `Papers.arxiv_2201_11282.isUnit_example1MatrixC`,
  `Papers.arxiv_2201_11282.hasFullRowRank_example1MatrixC`,
  `Papers.arxiv_2201_11282.card_example1PrimalIndex`,
  `Papers.arxiv_2201_11282.card_example1ConstraintIndex`,
  `Papers.arxiv_2201_11282.rank_example1MatrixA`,
  `Papers.arxiv_2201_11282.rank_example1MatrixB`,
  `Papers.arxiv_2201_11282.rank_example1MatrixC`,
  `Papers.arxiv_2201_11282.isUnit_threeBlockSaddleMatrix_example1`,
  `Papers.arxiv_2201_11282.isUnit_unsymmThreeBlockSaddleMatrix_example1`,
  `Papers.arxiv_2201_11282.existsUnique_threeBlockSaddleMatrix_example1_mulVec`,
  `Papers.arxiv_2201_11282.existsUnique_unsymmThreeBlockSaddleMatrix_example1_mulVec`,
  `Papers.arxiv_2201_11282.posDef_blockDiagPrecond1_example1`,
  `Papers.arxiv_2201_11282.posDef_blockDiagPrecond2_example1`,
  `Papers.arxiv_2201_11282.isUnit_xieLiPrecond1_example1`,
  `Papers.arxiv_2201_11282.isUnit_xieLiPrecond2_example1`,
  `Papers.arxiv_2201_11282.isUnit_xieLiPrecond3_example1`.
- **Weighted block-diagonal Kronecker family**: `Papers.arxiv_2201_11282.example2MatrixW`,
  `Papers.arxiv_2201_11282.example2MatrixW_def`,
  `Papers.arxiv_2201_11282.example2MatrixW_apply`,
  `Papers.arxiv_2201_11282.isSymm_example2MatrixW`, `Papers.arxiv_2201_11282.example2MatrixD1`,
  `Papers.arxiv_2201_11282.example2MatrixD1_def`,
  `Papers.arxiv_2201_11282.posDef_example2MatrixD1`, `Papers.arxiv_2201_11282.example2MatrixD2`,
  `Papers.arxiv_2201_11282.example2MatrixD2_def`,
  `Papers.arxiv_2201_11282.example2MatrixD2_apply`,
  `Papers.arxiv_2201_11282.posDef_example2MatrixD2`, `Papers.arxiv_2201_11282.example2MatrixD3`,
  `Papers.arxiv_2201_11282.example2MatrixD3_def`,
  `Papers.arxiv_2201_11282.example2MatrixD3_apply`,
  `Papers.arxiv_2201_11282.posDef_example2MatrixD3`, `Papers.arxiv_2201_11282.example2MatrixA`,
  `Papers.arxiv_2201_11282.example2MatrixA_def`,
  `Papers.arxiv_2201_11282.posDef_example2MatrixA`,
  `Papers.arxiv_2201_11282.example2MatrixEHat`,
  `Papers.arxiv_2201_11282.example2MatrixEHat_def`,
  `Papers.arxiv_2201_11282.example2MatrixEHat_apply`, `Papers.arxiv_2201_11282.example2MatrixE`,
  `Papers.arxiv_2201_11282.example2MatrixE_def`, `Papers.arxiv_2201_11282.example2MatrixB`,
  `Papers.arxiv_2201_11282.example2MatrixB_def`,
  `Papers.arxiv_2201_11282.hasFullRowRank_example2MatrixB`,
  `Papers.arxiv_2201_11282.example2MatrixC`, `Papers.arxiv_2201_11282.example2MatrixC_def`,
  `Papers.arxiv_2201_11282.card_example2PrimalIndex`,
  `Papers.arxiv_2201_11282.card_example2MiddleIndex`,
  `Papers.arxiv_2201_11282.card_example2BottomIndex`,
  `Papers.arxiv_2201_11282.rank_example2MatrixA`,
  `Papers.arxiv_2201_11282.rank_example2MatrixB`,
  `Papers.arxiv_2201_11282.example2MatrixE_one_mulVec_one_two`,
  `Papers.arxiv_2201_11282.not_hasFullRowRank_example2MatrixC_one`,
  `Papers.arxiv_2201_11282.not_isUnit_threeBlockSaddleMatrix_example2_one`,
  `Papers.arxiv_2201_11282.not_isUnit_unsymmThreeBlockSaddleMatrix_example2_one`,
  `Papers.arxiv_2201_11282.example2_one_counterexample`,
  `Papers.arxiv_2201_11282.hasFullRowRank_example2MatrixC`,
  `Papers.arxiv_2201_11282.rank_example2MatrixC`,
  `Papers.arxiv_2201_11282.isUnit_threeBlockSaddleMatrix_example2`,
  `Papers.arxiv_2201_11282.isUnit_unsymmThreeBlockSaddleMatrix_example2`,
  `Papers.arxiv_2201_11282.existsUnique_threeBlockSaddleMatrix_example2_mulVec`,
  `Papers.arxiv_2201_11282.existsUnique_unsymmThreeBlockSaddleMatrix_example2_mulVec`,
  `Papers.arxiv_2201_11282.posDef_blockDiagPrecond1_example2`,
  `Papers.arxiv_2201_11282.posDef_blockDiagPrecond2_example2`,
  `Papers.arxiv_2201_11282.isUnit_xieLiPrecond1_example2`,
  `Papers.arxiv_2201_11282.isUnit_xieLiPrecond2_example2`,
  `Papers.arxiv_2201_11282.isUnit_xieLiPrecond3_example2`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2201.11282v1`), Section 3:
- Example 1 (, lines 341–425): `Papers.arxiv_2201_11282.example1MeshSize`,
  `Papers.arxiv_2201_11282.example1MatrixT`,
  `Papers.arxiv_2201_11282.example1MatrixT_eq_dirichletLaplacian1D`,
  `Papers.arxiv_2201_11282.posDef_example1MatrixT`, `Papers.arxiv_2201_11282.example1MatrixF`,
  `Papers.arxiv_2201_11282.blockTriangular_example1MatrixF`,
  `Papers.arxiv_2201_11282.det_example1MatrixF`,
  `Papers.arxiv_2201_11282.isUnit_example1MatrixF`, `Papers.arxiv_2201_11282.example1MatrixE`,
  `Papers.arxiv_2201_11282.posDef_example1MatrixE`,
  `Papers.arxiv_2201_11282.isUnit_example1MatrixE`,
  `Papers.arxiv_2201_11282.example1Laplacian2D`,
  `Papers.arxiv_2201_11282.posDef_example1Laplacian2D`,
  `Papers.arxiv_2201_11282.example1MatrixA`, `Papers.arxiv_2201_11282.posDef_example1MatrixA`,
  `Papers.arxiv_2201_11282.example1MatrixB`,
  `Papers.arxiv_2201_11282.hasFullRowRank_example1MatrixB`,
  `Papers.arxiv_2201_11282.example1MatrixC`,
  `Papers.arxiv_2201_11282.hasFullRowRank_example1MatrixC`,
  `Papers.arxiv_2201_11282.card_example1PrimalIndex`,
  `Papers.arxiv_2201_11282.card_example1ConstraintIndex`,
  `Papers.arxiv_2201_11282.isUnit_threeBlockSaddleMatrix_example1`,
  `Papers.arxiv_2201_11282.isUnit_unsymmThreeBlockSaddleMatrix_example1`.
- Example 2 (, lines 426–516): `Papers.arxiv_2201_11282.example2MatrixW`,
  `Papers.arxiv_2201_11282.example2MatrixD1`, `Papers.arxiv_2201_11282.example2MatrixD2`,
  `Papers.arxiv_2201_11282.example2MatrixD3`, `Papers.arxiv_2201_11282.example2MatrixA`,
  `Papers.arxiv_2201_11282.posDef_example2MatrixA`,
  `Papers.arxiv_2201_11282.example2MatrixEHat`, `Papers.arxiv_2201_11282.example2MatrixE`,
  `Papers.arxiv_2201_11282.example2MatrixB`,
  `Papers.arxiv_2201_11282.hasFullRowRank_example2MatrixB`,
  `Papers.arxiv_2201_11282.example2MatrixC`, `Papers.arxiv_2201_11282.card_example2PrimalIndex`,
  `Papers.arxiv_2201_11282.card_example2MiddleIndex`,
  `Papers.arxiv_2201_11282.card_example2BottomIndex`,
  `Papers.arxiv_2201_11282.not_hasFullRowRank_example2MatrixC_one`,
  `Papers.arxiv_2201_11282.example2_one_counterexample`,
  `Papers.arxiv_2201_11282.hasFullRowRank_example2MatrixC`,
  `Papers.arxiv_2201_11282.isUnit_threeBlockSaddleMatrix_example2`,
  `Papers.arxiv_2201_11282.isUnit_unsymmThreeBlockSaddleMatrix_example2`.

## Formalization Notes

One statement discrepancy in Section 3, Example 2 (, lines 433–435) of
`arXiv:2201.11282v1` is recorded and repaired:

- **Threshold $p \ge 2$ for full row rank of $C = E^T$ in Example 2**: Lines 433–435 assert without
  a lower bound on the grid parameter $p$ that $B = [E, -I_{2\tilde{p}}, I_{2\tilde{p}}]$ and $C =
  E^T$ are both full row-rank matrices. At $p = 1$ ($\tilde{p} = 1$, $\hat{p} = 2$), both stacked
  Kronecker blocks $\widehat{E} \otimes I_1$ and $I_1 \otimes \widehat{E}$ equal $[2, -1]$, so $E
  \cdot [1, 2]^T = 0$ and $C = E^T \in \mathbb{R}^{2 \times 2}$ fails to have full row rank
  (`Papers.arxiv_2201_11282.not_hasFullRowRank_example2MatrixC_one`), rendering $\mathcal{A}$,
  $\mathcal{B}$, $\mathcal{P}_{D2}$, and $\mathcal{P}_1$ singular even though $A$ is symmetric
  positive definite, $B$ has full row rank, and $n = 6 \ge m = 2 \ge l = 2$
  (`Papers.arxiv_2201_11282.example2_one_counterexample`). For all $p \ge 2$,
  `Papers.arxiv_2201_11282.hasFullRowRank_example2MatrixC` proves that $C = E^T$ has full row rank
  and hence both $\mathcal{A}$ and $\mathcal{B}$ are nonsingular (consistent with the numerical
  experiments in Tables 3–4 at $p \in \{16, 32, 64, 128, 256, 512\}$).
-/

public section

open scoped Kronecker

namespace Papers.arxiv_2201_11282

open Matrix

/-! ### Shared Algebraic and Positive-Definiteness Helpers -/

section Helpers

private lemma posDef_fromBlocks_zero {I J : Type*} [Finite I] [Finite J]
    {D₁ : Matrix I I ℝ} {D₂ : Matrix J J ℝ} (h₁ : D₁.PosDef) (h₂ : D₂.PosDef) :
    (fromBlocks D₁ 0 0 D₂).PosDef := by
  have := Fintype.ofFinite I; have := Fintype.ofFinite J
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, fromBlocks_transpose]
    simp only [h₁.isHermitian.isSymm.eq, h₂.isHermitian.isSymm.eq, transpose_zero]
  · let x : I → ℝ := v ∘ Sum.inl; let y : J → ℝ := v ∘ Sum.inr
    have hv_eq : Sum.elim x y = v := Sum.elim_comp_inl_inr v
    rw [← hv_eq, star_trivial, fromBlocks_mulVec]
    simp only [zero_mulVec, add_zero, zero_add, dotProduct, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr]
    have hx_nn : 0 ≤ x ⬝ᵥ (D₁ *ᵥ x) := by
      simpa [star_trivial] using h₁.posSemidef.dotProduct_mulVec_nonneg x
    have hy_nn : 0 ≤ y ⬝ᵥ (D₂ *ᵥ y) := by
      simpa [star_trivial] using h₂.posSemidef.dotProduct_mulVec_nonneg y
    rcases eq_or_ne x 0 with hx | hx
    · have hy : y ≠ 0 := fun hy ↦ hv (by rw [← hv_eq, hx, hy, Sum.elim_zero_zero])
      have hy_pos : 0 < y ⬝ᵥ (D₂ *ᵥ y) := by simpa [star_trivial] using h₂.dotProduct_mulVec_pos hy
      exact add_pos_of_nonneg_of_pos hx_nn hy_pos
    · have hx_pos : 0 < x ⬝ᵥ (D₁ *ᵥ x) := by simpa [star_trivial] using h₁.dotProduct_mulVec_pos hx
      exact add_pos_of_pos_of_nonneg hx_pos hy_nn

private lemma posDef_fromBlocks3_diagonal {n m l : Type*} [Finite n] [Finite m] [Finite l]
    {D₁ : Matrix n n ℝ} {D₂ : Matrix m m ℝ} {D₃ : Matrix l l ℝ}
    (h₁ : D₁.PosDef) (h₂ : D₂.PosDef) (h₃ : D₃.PosDef) :
    (fromBlocks3 D₁ 0 0 0 D₂ 0 0 0 D₃).PosDef := by
  rw [fromBlocks3_def, fromRows_zero, fromCols_zero]
  exact posDef_fromBlocks_zero (posDef_fromBlocks_zero h₁ h₂) h₃

private lemma isUnit_kronecker {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {P : Matrix m m ℝ} {Q : Matrix n n ℝ}
    (hP : IsUnit P) (hQ : IsUnit Q) : IsUnit (P ⊗ₖ Q) := by
  obtain ⟨uP, rfl⟩ := hP; obtain ⟨uQ, rfl⟩ := hQ
  refine ⟨⟨(↑uP : Matrix m m ℝ) ⊗ₖ (↑uQ : Matrix n n ℝ),
    (↑uP⁻¹ : Matrix m m ℝ) ⊗ₖ (↑uQ⁻¹ : Matrix n n ℝ), ?_, ?_⟩, rfl⟩
  · rw [← mul_kronecker_mul, Units.mul_inv, Units.mul_inv, one_kronecker_one]
  · rw [← mul_kronecker_mul, Units.inv_mul, Units.inv_mul, one_kronecker_one]

private lemma hasFullRowRank_of_isUnit {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℝ} (hM : IsUnit M) : M.HasFullRowRank := by
  obtain ⟨u, rfl⟩ := hM
  rw [hasFullRowRank_iff_surjective_mulVec]; intro y
  exact ⟨(↑u⁻¹ : Matrix m m ℝ) *ᵥ y, by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]⟩

private lemma hasFullRowRank_fromCols_right {m n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (B₁ : Matrix m n₁ ℝ) {B₂ : Matrix m n₂ ℝ} (hB₂ : B₂.HasFullRowRank) :
    (fromCols B₁ B₂).HasFullRowRank := by
  rw [hasFullRowRank_iff_surjective_mulVec]; intro y
  obtain ⟨x, hx⟩ := hB₂.surjective_mulVec y
  exact ⟨Sum.elim 0 x, by rw [fromCols_mulVec_sumElim, mulVec_zero, zero_add, hx]⟩

private lemma rank_eq_card_of_hasFullRowRank {m n : Type*} [Fintype m] [Fintype n]
    {B : Matrix m n ℝ} (hB : B.HasFullRowRank) : B.rank = Fintype.card m := by
  rw [Matrix.rank, LinearMap.range_eq_top.mpr (hasFullRowRank_def B |>.mp hB), finrank_top,
    Module.finrank_fintype_fun_eq_card]

private lemma reindex_mulVec_apply {I I' J J' : Type*} [Fintype J] [Fintype J']
    (e₁ : I ≃ I') (e₂ : J ≃ J') (M : Matrix I J ℝ) (v : J' → ℝ) (i : I) :
    ((M.reindex e₁ e₂) *ᵥ v) (e₁ i) = (M *ᵥ (v ∘ e₂)) i := by
  simp only [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, mulVec, dotProduct,
    Function.comp_apply]
  rw [← Equiv.sum_comp e₂ fun x ↦ M i (e₂.symm x) * v x]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Equiv.symm_apply_apply]

end Helpers

/-! ### 1. 2D Finite-Difference Kronecker Saddle-Point Family -/

section Example1

/-- Uniform 1D discretization mesh size `h = 1 / (p + 1)` on `[0, 1]` with `p` interior nodes. -/
noncomputable def example1MeshSize (p : ℕ) : ℝ := 1 / ((p : ℝ) + 1)

/-- Definitional unfolding of `Papers.arxiv_2201_11282.example1MeshSize`. -/
theorem example1MeshSize_def (p : ℕ) : example1MeshSize p = 1 / ((p : ℝ) + 1) := by rfl

/-- Strict positivity of the discretization mesh size `example1MeshSize p` for every `p : ℕ`. -/
theorem example1MeshSize_pos (p : ℕ) : 0 < example1MeshSize p := by
  rw [example1MeshSize_def]; positivity

/-- The discretization mesh size `example1MeshSize p` is nonzero for every `p : ℕ`. -/
theorem example1MeshSize_ne_zero (p : ℕ) : example1MeshSize p ≠ 0 :=
  (example1MeshSize_pos p).ne'

/-- Reciprocal formula `1 / example1MeshSize p = p + 1`. -/
theorem one_div_example1MeshSize (p : ℕ) : 1 / example1MeshSize p = (p : ℝ) + 1 := by
  rw [example1MeshSize_def, one_div_one_div]

/-- Scaled 1D finite-difference tridiagonal matrix `(1 / h²) • tridiag(-1, 2, -1)` of order `p`
with `h = example1MeshSize p`. -/
noncomputable def example1MatrixT (p : ℕ) : Matrix (Fin p) (Fin p) ℝ :=
  (1 / (example1MeshSize p) ^ 2) •
    Matrix.of fun i j ↦
      if i.1 = j.1 then 2 else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1 else 0

/-- Definitional unfolding of `Papers.arxiv_2201_11282.example1MatrixT`. -/
theorem example1MatrixT_def (p : ℕ) :
    example1MatrixT p =
      (1 / (example1MeshSize p) ^ 2) •
        Matrix.of fun i j ↦
          if i.1 = j.1 then 2 else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1 else 0 := by rfl

/-- Entry formula for `Papers.arxiv_2201_11282.example1MatrixT`. -/
@[simp, grind =]
theorem example1MatrixT_apply (p : ℕ) (i j : Fin p) :
    example1MatrixT p i j =
      (1 / (example1MeshSize p) ^ 2) *
        if i.1 = j.1 then 2 else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1 else 0 := by rfl

/-- `example1MatrixT p` coincides with `Matrix.dirichletLaplacian1D p (example1MeshSize p)`. -/
theorem example1MatrixT_eq_dirichletLaplacian1D (p : ℕ) :
    example1MatrixT p = dirichletLaplacian1D p (example1MeshSize p) := by
  rw [example1MatrixT_def, dirichletLaplacian1D_def, poissonTridiag_def]

/-- `Papers.arxiv_2201_11282.example1MatrixT p` is symmetric for every `p : ℕ`. -/
theorem isSymm_example1MatrixT (p : ℕ) : (example1MatrixT p).IsSymm := by
  rw [example1MatrixT_eq_dirichletLaplacian1D]
  exact isSymm_dirichletLaplacian1D p (example1MeshSize p)

/-- `Papers.arxiv_2201_11282.example1MatrixT p` is symmetric positive definite for every `p : ℕ`.
-/
theorem posDef_example1MatrixT (p : ℕ) : (example1MatrixT p).PosDef := by
  rw [example1MatrixT_eq_dirichletLaplacian1D]
  exact posDef_dirichletLaplacian1D p (example1MeshSize_ne_zero p)

/-- `Papers.arxiv_2201_11282.example1MatrixT p` is invertible (`IsUnit`) for every `p : ℕ`. -/
theorem isUnit_example1MatrixT (p : ℕ) : IsUnit (example1MatrixT p) :=
  (posDef_example1MatrixT p).isUnit

/-- Scaled 1D bidiagonal finite-difference matrix `(1 / h) • tridiag(0, 1, -1)` of order `p`. -/
noncomputable def example1MatrixF (p : ℕ) : Matrix (Fin p) (Fin p) ℝ :=
  (1 / example1MeshSize p) •
    Matrix.of fun i j ↦ if i.1 = j.1 then 1 else if i.1 + 1 = j.1 then -1 else 0

/-- Definitional unfolding of `Papers.arxiv_2201_11282.example1MatrixF`. -/
theorem example1MatrixF_def (p : ℕ) :
    example1MatrixF p =
      (1 / example1MeshSize p) •
        Matrix.of fun i j ↦ if i.1 = j.1 then 1 else if i.1 + 1 = j.1 then -1 else 0 := by rfl

/-- Entry formula for `Papers.arxiv_2201_11282.example1MatrixF`. -/
@[simp, grind =]
theorem example1MatrixF_apply (p : ℕ) (i j : Fin p) :
    example1MatrixF p i j =
      (1 / example1MeshSize p) *
        if i.1 = j.1 then 1 else if i.1 + 1 = j.1 then -1 else 0 := by rfl

/-- `Papers.arxiv_2201_11282.example1MatrixF p` is upper triangular (`BlockTriangular id`). -/
theorem blockTriangular_example1MatrixF (p : ℕ) : (example1MatrixF p).BlockTriangular id := by
  intro i j hij; change j < i at hij
  simp [show i.1 ≠ j.1 by omega, show i.1 + 1 ≠ j.1 by omega]

/-- Exact determinant `(example1MatrixF p).det = (1 / example1MeshSize p) ^ p`. -/
theorem det_example1MatrixF (p : ℕ) :
    (example1MatrixF p).det = (1 / example1MeshSize p) ^ p := by
  rw [det_of_isUpperTriangular (blockTriangular_example1MatrixF p)]
  have hdiag : ∀ i : Fin p, example1MatrixF p i i = 1 / example1MeshSize p := fun i ↦ by
    simp only [example1MatrixF_apply, ↓reduceIte, mul_one]
  simp_rw [hdiag, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- `Papers.arxiv_2201_11282.example1MatrixF p` is invertible (`IsUnit`) for every `p : ℕ`. -/
theorem isUnit_example1MatrixF (p : ℕ) : IsUnit (example1MatrixF p) := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_example1MatrixF]
  exact pow_ne_zero p (one_div_ne_zero (example1MeshSize_ne_zero p))

/-- Diagonal scaling matrix `diag(1, p + 1, 2p + 1, …, p² - p + 1)` of order `p`. -/
def example1MatrixE (p : ℕ) : Matrix (Fin p) (Fin p) ℝ :=
  diagonal fun i : Fin p ↦ ((i.1 * p + 1 : ℕ) : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2201_11282.example1MatrixE`. -/
theorem example1MatrixE_def (p : ℕ) :
    example1MatrixE p = diagonal fun i : Fin p ↦ ((i.1 * p + 1 : ℕ) : ℝ) := by rfl

/-- Entry formula for `Papers.arxiv_2201_11282.example1MatrixE`. -/
@[simp, grind =]
theorem example1MatrixE_apply (p : ℕ) (i j : Fin p) :
    example1MatrixE p i j = if i = j then ((i.1 * p + 1 : ℕ) : ℝ) else 0 := by
  rw [example1MatrixE_def, diagonal_apply]

/-- `Papers.arxiv_2201_11282.example1MatrixE p` is symmetric positive definite for every `p : ℕ`.
-/
theorem posDef_example1MatrixE (p : ℕ) : (example1MatrixE p).PosDef := by
  rw [example1MatrixE_def]; exact PosDef.diagonal fun _ ↦ by positivity

/-- `Papers.arxiv_2201_11282.example1MatrixE p` is invertible (`IsUnit`) for every `p : ℕ`. -/
theorem isUnit_example1MatrixE (p : ℕ) : IsUnit (example1MatrixE p) :=
  (posDef_example1MatrixE p).isUnit

/-- 2D finite-difference Dirichlet Laplacian Kronecker sum `I ⊗ T + T ⊗ I` on `Fin p × Fin p`. -/
noncomputable def example1Laplacian2D (p : ℕ) : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ :=
  (1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ example1MatrixT p +
    example1MatrixT p ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)

/-- Definitional unfolding of `Papers.arxiv_2201_11282.example1Laplacian2D`. -/
theorem example1Laplacian2D_def (p : ℕ) :
    example1Laplacian2D p =
      (1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ example1MatrixT p +
        example1MatrixT p ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ) := by rfl

/-- `Papers.arxiv_2201_11282.example1Laplacian2D p` equals `Matrix.kroneckerSum (example1MatrixT
p) (example1MatrixT p)`. -/
theorem example1Laplacian2D_eq_kroneckerSum (p : ℕ) :
    example1Laplacian2D p = kroneckerSum (example1MatrixT p) (example1MatrixT p) := by
  rw [example1Laplacian2D_def, kroneckerSum_def, add_comm]

/-- `Papers.arxiv_2201_11282.example1Laplacian2D p` is symmetric positive definite for every `p :
ℕ`. -/
theorem posDef_example1Laplacian2D (p : ℕ) : (example1Laplacian2D p).PosDef := by
  rw [example1Laplacian2D_def]
  have h1 : ((1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ example1MatrixT p).PosDef :=
    (posDef_example1MatrixT p).one_kronecker
  have h2 : (example1MatrixT p ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)).PosDef := by
    rw [← submatrix_swap_kronecker (1 : Matrix (Fin p) (Fin p) ℝ) (example1MatrixT p)]
    exact h1.submatrix Prod.swap_injective
  exact h1.add h2

/-- Leading `2p² × 2p²` block-diagonal matrix `diag(I ⊗ T + T ⊗ I, I ⊗ T + T ⊗ I)`. -/
noncomputable def example1MatrixA (p : ℕ) :
    Matrix ((Fin p × Fin p) ⊕ (Fin p × Fin p)) ((Fin p × Fin p) ⊕ (Fin p × Fin p)) ℝ :=
  fromBlocks (example1Laplacian2D p) 0 0 (example1Laplacian2D p)

/-- Definitional unfolding of `Papers.arxiv_2201_11282.example1MatrixA`. -/
theorem example1MatrixA_def (p : ℕ) :
    example1MatrixA p = fromBlocks (example1Laplacian2D p) 0 0 (example1Laplacian2D p) := by rfl

/-- `Papers.arxiv_2201_11282.example1MatrixA p` is symmetric positive definite for every `p : ℕ`.
-/
theorem posDef_example1MatrixA (p : ℕ) : (example1MatrixA p).PosDef := by
  rw [example1MatrixA_def]
  exact posDef_fromBlocks_zero (posDef_example1Laplacian2D p) (posDef_example1Laplacian2D p)

/-- First constraint block `B = [I ⊗ F, F ⊗ I]` of size `p² × 2p²`. -/
noncomputable def example1MatrixB (p : ℕ) :
    Matrix (Fin p × Fin p) ((Fin p × Fin p) ⊕ (Fin p × Fin p)) ℝ :=
  fromCols ((1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ example1MatrixF p)
    (example1MatrixF p ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ))

/-- Definitional unfolding of `Papers.arxiv_2201_11282.example1MatrixB`. -/
theorem example1MatrixB_def (p : ℕ) :
    example1MatrixB p =
      fromCols ((1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ example1MatrixF p)
        (example1MatrixF p ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) := by rfl

/-- `Papers.arxiv_2201_11282.example1MatrixB p` has full row rank for every `p : ℕ`. -/
theorem hasFullRowRank_example1MatrixB (p : ℕ) : (example1MatrixB p).HasFullRowRank := by
  rw [example1MatrixB_def]
  exact (hasFullRowRank_of_isUnit (isUnit_kronecker isUnit_one (isUnit_example1MatrixF p)))
    |>.fromCols_left _

/-- Second constraint block `C = E ⊗ F` of size `p² × p²`. -/
noncomputable def example1MatrixC (p : ℕ) : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ :=
  example1MatrixE p ⊗ₖ example1MatrixF p

/-- Definitional unfolding of `Papers.arxiv_2201_11282.example1MatrixC`. -/
theorem example1MatrixC_def (p : ℕ) :
    example1MatrixC p = example1MatrixE p ⊗ₖ example1MatrixF p := by rfl

/-- `Papers.arxiv_2201_11282.example1MatrixC p` is invertible (`IsUnit`) for every `p : ℕ`. -/
theorem isUnit_example1MatrixC (p : ℕ) : IsUnit (example1MatrixC p) := by
  rw [example1MatrixC_def]
  exact isUnit_kronecker (isUnit_example1MatrixE p) (isUnit_example1MatrixF p)

/-- `Papers.arxiv_2201_11282.example1MatrixC p` has full row rank for every `p : ℕ`. -/
theorem hasFullRowRank_example1MatrixC (p : ℕ) : (example1MatrixC p).HasFullRowRank :=
  hasFullRowRank_of_isUnit (isUnit_example1MatrixC p)

/-- Exact primal index cardinality `2 * p ^ 2` for `example1MatrixA p`. -/
theorem card_example1PrimalIndex (p : ℕ) :
    Fintype.card ((Fin p × Fin p) ⊕ (Fin p × Fin p)) = 2 * p ^ 2 := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring

/-- Exact constraint index cardinality `p ^ 2` for `example1MatrixB p` and `example1MatrixC p`. -/
theorem card_example1ConstraintIndex (p : ℕ) : Fintype.card (Fin p × Fin p) = p ^ 2 := by
  simp only [Fintype.card_prod, Fintype.card_fin, sq]

/-- Exact rank `2 * p ^ 2` of `Papers.arxiv_2201_11282.example1MatrixA p` for every `p : ℕ`. -/
theorem rank_example1MatrixA (p : ℕ) : (example1MatrixA p).rank = 2 * p ^ 2 := by
  rw [rank_eq_card_of_hasFullRowRank (hasFullRowRank_of_isUnit (posDef_example1MatrixA p).isUnit),
    card_example1PrimalIndex]

/-- Exact rank `p ^ 2` of `Papers.arxiv_2201_11282.example1MatrixB p` for every `p : ℕ`. -/
theorem rank_example1MatrixB (p : ℕ) : (example1MatrixB p).rank = p ^ 2 := by
  rw [rank_eq_card_of_hasFullRowRank (hasFullRowRank_example1MatrixB p),
    card_example1ConstraintIndex]

/-- Exact rank `p ^ 2` of `Papers.arxiv_2201_11282.example1MatrixC p` for every `p : ℕ`. -/
theorem rank_example1MatrixC (p : ℕ) : (example1MatrixC p).rank = p ^ 2 := by
  rw [rank_eq_card_of_hasFullRowRank (hasFullRowRank_example1MatrixC p),
    card_example1ConstraintIndex]

/-- Invertibility of `threeBlockSaddleMatrix` on the 2D Kronecker family for all `p : ℕ`. -/
theorem isUnit_threeBlockSaddleMatrix_example1 (p : ℕ) :
    IsUnit (threeBlockSaddleMatrix (example1MatrixA p) (example1MatrixB p) (example1MatrixC p)) :=
  isUnit_threeBlockSaddleMatrix (posDef_example1MatrixA p) (hasFullRowRank_example1MatrixB p)
    (hasFullRowRank_example1MatrixC p)

/-- Invertibility of `unsymmThreeBlockSaddleMatrix` on the 2D Kronecker family for all `p : ℕ`. -/
theorem isUnit_unsymmThreeBlockSaddleMatrix_example1 (p : ℕ) :
    IsUnit (unsymmThreeBlockSaddleMatrix (example1MatrixA p) (example1MatrixB p)
      (example1MatrixC p)) :=
  isUnit_unsymmThreeBlockSaddleMatrix (posDef_example1MatrixA p) (hasFullRowRank_example1MatrixB p)
    (hasFullRowRank_example1MatrixC p)

/-- Unique solvability of `threeBlockSaddleMatrix` on the 2D Kronecker family for all `p : ℕ`. -/
theorem existsUnique_threeBlockSaddleMatrix_example1_mulVec (p : ℕ)
    (rhs : (((Fin p × Fin p) ⊕ (Fin p × Fin p)) ⊕ (Fin p × Fin p)) ⊕ (Fin p × Fin p) → ℝ) :
    ∃! u, threeBlockSaddleMatrix (example1MatrixA p) (example1MatrixB p) (example1MatrixC p) *ᵥ u =
      rhs :=
  existsUnique_threeBlockSaddleMatrix_mulVec (posDef_example1MatrixA p)
    (hasFullRowRank_example1MatrixB p) (hasFullRowRank_example1MatrixC p) rhs

/-- Unique solvability of `unsymmThreeBlockSaddleMatrix` on the 2D Kronecker family for all `p`. -/
theorem existsUnique_unsymmThreeBlockSaddleMatrix_example1_mulVec (p : ℕ)
    (rhs : (((Fin p × Fin p) ⊕ (Fin p × Fin p)) ⊕ (Fin p × Fin p)) ⊕ (Fin p × Fin p) → ℝ) :
    ∃! u, unsymmThreeBlockSaddleMatrix (example1MatrixA p) (example1MatrixB p)
      (example1MatrixC p) *ᵥ u = rhs :=
  existsUnique_unsymmThreeBlockSaddleMatrix_mulVec (posDef_example1MatrixA p)
    (hasFullRowRank_example1MatrixB p) (hasFullRowRank_example1MatrixC p) rhs

/-- Positive definiteness of `blockDiagPrecond1` on the 2D Kronecker family (`0 < α`, `0 ≤ β`). -/
theorem posDef_blockDiagPrecond1_example1 (p : ℕ) {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) :
    (blockDiagPrecond1 (example1MatrixA p) (example1MatrixB p) (example1MatrixC p) α β).PosDef :=
  posDef_blockDiagPrecond1 (posDef_example1MatrixA p) (example1MatrixB p) (example1MatrixC p) hα hβ

/-- Positive definiteness of `blockDiagPrecond2` on the 2D Kronecker family for all `p : ℕ`. -/
theorem posDef_blockDiagPrecond2_example1 (p : ℕ) :
    (blockDiagPrecond2 (example1MatrixA p) (example1MatrixB p) (example1MatrixC p)).PosDef :=
  posDef_blockDiagPrecond2 (posDef_example1MatrixA p) (hasFullRowRank_example1MatrixB p)
    (hasFullRowRank_example1MatrixC p)

/-- Invertibility of `xieLiPrecond1` on the 2D Kronecker family for all `p : ℕ`. -/
theorem isUnit_xieLiPrecond1_example1 (p : ℕ) :
    IsUnit (xieLiPrecond1 (example1MatrixA p) (example1MatrixB p) (example1MatrixC p)) :=
  isUnit_xieLiPrecond1 (posDef_example1MatrixA p) (hasFullRowRank_example1MatrixB p)
    (hasFullRowRank_example1MatrixC p)

/-- Invertibility of `xieLiPrecond2` on the 2D Kronecker family for all `p : ℕ`. -/
theorem isUnit_xieLiPrecond2_example1 (p : ℕ) :
    IsUnit (xieLiPrecond2 (example1MatrixA p) (example1MatrixB p) (example1MatrixC p)) :=
  isUnit_xieLiPrecond2 (posDef_example1MatrixA p) (hasFullRowRank_example1MatrixB p)
    (hasFullRowRank_example1MatrixC p)

/-- Invertibility of `xieLiPrecond3` on the 2D Kronecker family for all `p : ℕ`. -/
theorem isUnit_xieLiPrecond3_example1 (p : ℕ) :
    IsUnit (xieLiPrecond3 (example1MatrixA p) (example1MatrixB p) (example1MatrixC p)) :=
  isUnit_xieLiPrecond3 (posDef_example1MatrixA p) (hasFullRowRank_example1MatrixB p)
    (hasFullRowRank_example1MatrixC p)

end Example1

/-! ### 2. Weighted Block-Diagonal Kronecker Saddle-Point Family -/

section Example2

/-- Dense Gaussian-type weight matrix `W` of size `p(p + 1) × p(p + 1)` with entries
`exp(-2 * (((i + 1) / 3)² + ((j + 1) / 3)²))` in 0-based `Fin` indexing. -/
noncomputable def example2MatrixW (p : ℕ) : Matrix (Fin (p * (p + 1))) (Fin (p * (p + 1))) ℝ :=
  Matrix.of fun i j ↦
    Real.exp (-2 * ((((i.1 + 1 : ℕ) : ℝ) / 3) ^ 2 + (((j.1 + 1 : ℕ) : ℝ) / 3) ^ 2))

/-- Definitional unfolding of `Papers.arxiv_2201_11282.example2MatrixW`. -/
theorem example2MatrixW_def (p : ℕ) :
    example2MatrixW p =
      Matrix.of fun i j ↦
        Real.exp (-2 * ((((i.1 + 1 : ℕ) : ℝ) / 3) ^ 2 + (((j.1 + 1 : ℕ) : ℝ) / 3) ^ 2)) := by rfl

/-- Entry formula for `Papers.arxiv_2201_11282.example2MatrixW`. -/
@[simp, grind =]
theorem example2MatrixW_apply (p : ℕ) (i j : Fin (p * (p + 1))) :
    example2MatrixW p i j =
      Real.exp (-2 * ((((i.1 + 1 : ℕ) : ℝ) / 3) ^ 2 + (((j.1 + 1 : ℕ) : ℝ) / 3) ^ 2)) := by rfl

/-- `Papers.arxiv_2201_11282.example2MatrixW p` is symmetric for every `p : ℕ`. -/
theorem isSymm_example2MatrixW (p : ℕ) : (example2MatrixW p).IsSymm := by
  refine IsSymm.ext fun i j ↦ ?_
  simp only [example2MatrixW_apply]; congr 1; ring

/-- First diagonal weight matrix `D₁ = I_{p(p + 1)}`. -/
def example2MatrixD1 (p : ℕ) : Matrix (Fin (p * (p + 1))) (Fin (p * (p + 1))) ℝ := 1

/-- Definitional unfolding of `Papers.arxiv_2201_11282.example2MatrixD1`. -/
theorem example2MatrixD1_def (p : ℕ) : example2MatrixD1 p = 1 := by rfl

/-- `Papers.arxiv_2201_11282.example2MatrixD1 p` is symmetric positive definite for every `p : ℕ`.
-/
theorem posDef_example2MatrixD1 (p : ℕ) : (example2MatrixD1 p).PosDef := by
  rw [example2MatrixD1_def]; exact PosDef.one

/-- Second diagonal weight matrix `D₂` of size `2p² × 2p²` (`1` for `j < p²`, scaled `(j+1-p²)²`).
-/
noncomputable def example2MatrixD2 (p : ℕ) : Matrix (Fin (2 * p ^ 2)) (Fin (2 * p ^ 2)) ℝ :=
  diagonal fun j ↦
    if j.1 < p ^ 2 then 1 else (10 : ℝ) ^ (-5 : ℤ) * (((j.1 + 1 - p ^ 2 : ℕ) : ℝ) ^ 2)

/-- Definitional unfolding of `Papers.arxiv_2201_11282.example2MatrixD2`. -/
theorem example2MatrixD2_def (p : ℕ) :
    example2MatrixD2 p = diagonal fun j ↦
      if j.1 < p ^ 2 then 1 else (10 : ℝ) ^ (-5 : ℤ) * (((j.1 + 1 - p ^ 2 : ℕ) : ℝ) ^ 2) := by rfl

/-- Entry formula for `Papers.arxiv_2201_11282.example2MatrixD2`. -/
@[simp, grind =]
theorem example2MatrixD2_apply (p : ℕ) (i j : Fin (2 * p ^ 2)) :
    example2MatrixD2 p i j = if i = j then
      if i.1 < p ^ 2 then 1 else (10 : ℝ) ^ (-5 : ℤ) * (((i.1 + 1 - p ^ 2 : ℕ) : ℝ) ^ 2)
    else 0 := by rw [example2MatrixD2_def, diagonal_apply]

/-- `Papers.arxiv_2201_11282.example2MatrixD2 p` is symmetric positive definite for every `p : ℕ`.
-/
theorem posDef_example2MatrixD2 (p : ℕ) : (example2MatrixD2 p).PosDef := by
  rw [example2MatrixD2_def]; refine PosDef.diagonal fun j ↦ ?_
  split_ifs with hj
  · exact one_pos
  · have hcast_pos : (0 : ℝ) < ((j.1 + 1 - p ^ 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < _)
    positivity

/-- Third diagonal weight matrix `D₃` of size `2p² × 2p²` with entry `10⁻⁵ * (j + 1 + p²)²`. -/
noncomputable def example2MatrixD3 (p : ℕ) : Matrix (Fin (2 * p ^ 2)) (Fin (2 * p ^ 2)) ℝ :=
  diagonal fun j ↦ (10 : ℝ) ^ (-5 : ℤ) * (((j.1 + 1 + p ^ 2 : ℕ) : ℝ) ^ 2)

/-- Definitional unfolding of `Papers.arxiv_2201_11282.example2MatrixD3`. -/
theorem example2MatrixD3_def (p : ℕ) :
    example2MatrixD3 p =
      diagonal fun j ↦ (10 : ℝ) ^ (-5 : ℤ) * (((j.1 + 1 + p ^ 2 : ℕ) : ℝ) ^ 2) := by rfl

/-- Entry formula for `Papers.arxiv_2201_11282.example2MatrixD3`. -/
@[simp, grind =]
theorem example2MatrixD3_apply (p : ℕ) (i j : Fin (2 * p ^ 2)) :
    example2MatrixD3 p i j =
      if i = j then (10 : ℝ) ^ (-5 : ℤ) * (((i.1 + 1 + p ^ 2 : ℕ) : ℝ) ^ 2) else 0 := by
  rw [example2MatrixD3_def, diagonal_apply]

/-- `Papers.arxiv_2201_11282.example2MatrixD3 p` is symmetric positive definite for every `p : ℕ`.
-/
theorem posDef_example2MatrixD3 (p : ℕ) : (example2MatrixD3 p).PosDef := by
  rw [example2MatrixD3_def]; refine PosDef.diagonal fun j ↦ ?_
  have hcast_pos : (0 : ℝ) < ((j.1 + 1 + p ^ 2 : ℕ) : ℝ) := by positivity
  positivity

/-- Block-diagonal primal matrix `A = blkdiag(2 Wᵀ W + D₁, D₂, D₃)` of order `p(p + 1) + 4p²`. -/
noncomputable def example2MatrixA (p : ℕ) :
    Matrix ((Fin (p * (p + 1)) ⊕ Fin (2 * p ^ 2)) ⊕ Fin (2 * p ^ 2))
      ((Fin (p * (p + 1)) ⊕ Fin (2 * p ^ 2)) ⊕ Fin (2 * p ^ 2)) ℝ :=
  fromBlocks3 ((2 : ℝ) • ((example2MatrixW p)ᵀ * example2MatrixW p) + example2MatrixD1 p) 0 0
    0 (example2MatrixD2 p) 0 0 0 (example2MatrixD3 p)

/-- Definitional unfolding of `Papers.arxiv_2201_11282.example2MatrixA`. -/
theorem example2MatrixA_def (p : ℕ) :
    example2MatrixA p = fromBlocks3
      ((2 : ℝ) • ((example2MatrixW p)ᵀ * example2MatrixW p) + example2MatrixD1 p) 0 0
      0 (example2MatrixD2 p) 0 0 0 (example2MatrixD3 p) := by rfl

/-- `Papers.arxiv_2201_11282.example2MatrixA p` is symmetric positive definite for every `p : ℕ`.
-/
theorem posDef_example2MatrixA (p : ℕ) : (example2MatrixA p).PosDef := by
  rw [example2MatrixA_def]
  have hWW : ((example2MatrixW p)ᵀ * example2MatrixW p).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      posSemidef_conjTranspose_mul_self (example2MatrixW p)
  have h1 : ((2 : ℝ) • ((example2MatrixW p)ᵀ * example2MatrixW p) + example2MatrixD1 p).PosDef := by
    rw [add_comm _ (example2MatrixD1 p)]
    exact (posDef_example2MatrixD1 p).add_posSemidef (hWW.smul (by norm_num : (0 : ℝ) ≤ 2))
  exact posDef_fromBlocks3_diagonal h1 (posDef_example2MatrixD2 p) (posDef_example2MatrixD3 p)

/-- Rectangular `p × (p + 1)` bidiagonal matrix `Ê` (`2` on `j = i`, `-1` on `j = i + 1`). -/
def example2MatrixEHat (p : ℕ) : Matrix (Fin p) (Fin (p + 1)) ℝ :=
  Matrix.of fun i j ↦ if j.1 = i.1 then 2 else if j.1 = i.1 + 1 then -1 else 0

/-- Definitional unfolding of `Papers.arxiv_2201_11282.example2MatrixEHat`. -/
theorem example2MatrixEHat_def (p : ℕ) :
    example2MatrixEHat p =
      Matrix.of fun i j ↦ if j.1 = i.1 then 2 else if j.1 = i.1 + 1 then -1 else 0 := by rfl

/-- Entry formula for `Papers.arxiv_2201_11282.example2MatrixEHat`. -/
@[simp, grind =]
theorem example2MatrixEHat_apply (p : ℕ) (i : Fin p) (j : Fin (p + 1)) :
    example2MatrixEHat p i j =
      if j.1 = i.1 then 2 else if j.1 = i.1 + 1 then -1 else 0 := by rfl

/-- Stacked `2p² × p(p + 1)` Kronecker matrix `E = [Ê ⊗ I_p; I_p ⊗ Ê]` via `finProdFinEquiv`
and `finSumFinEquiv`. -/
def example2MatrixE (p : ℕ) : Matrix (Fin (2 * p ^ 2)) (Fin (p * (p + 1))) ℝ :=
  (fromRows
    ((example2MatrixEHat p ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)).reindex
      finProdFinEquiv (finProdFinEquiv.trans (finCongr (Nat.mul_comm (p + 1) p))))
    (((1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ example2MatrixEHat p).reindex
      finProdFinEquiv finProdFinEquiv)).reindex
    (finSumFinEquiv.trans (finCongr (by ring : p * p + p * p = 2 * p ^ 2)))
    (Equiv.refl (Fin (p * (p + 1))))

/-- Definitional unfolding of `Papers.arxiv_2201_11282.example2MatrixE`. -/
theorem example2MatrixE_def (p : ℕ) :
    example2MatrixE p =
      (fromRows
        ((example2MatrixEHat p ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)).reindex
          finProdFinEquiv (finProdFinEquiv.trans (finCongr (Nat.mul_comm (p + 1) p))))
        (((1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ example2MatrixEHat p).reindex
          finProdFinEquiv finProdFinEquiv)).reindex
        (finSumFinEquiv.trans (finCongr (by ring : p * p + p * p = 2 * p ^ 2)))
        (Equiv.refl (Fin (p * (p + 1)))) := by rfl

/-- First constraint block `B = [E, -I_{2p²}, I_{2p²}]` of size `2p² × (p(p + 1) + 4p²)`. -/
def example2MatrixB (p : ℕ) :
    Matrix (Fin (2 * p ^ 2)) ((Fin (p * (p + 1)) ⊕ Fin (2 * p ^ 2)) ⊕ Fin (2 * p ^ 2)) ℝ :=
  fromCols (fromCols (example2MatrixE p) (-1)) 1

/-- Definitional unfolding of `Papers.arxiv_2201_11282.example2MatrixB`. -/
theorem example2MatrixB_def (p : ℕ) :
    example2MatrixB p = fromCols (fromCols (example2MatrixE p) (-1)) 1 := by rfl

/-- `Papers.arxiv_2201_11282.example2MatrixB p` has full row rank for every `p : ℕ`. -/
theorem hasFullRowRank_example2MatrixB (p : ℕ) : (example2MatrixB p).HasFullRowRank := by
  rw [example2MatrixB_def]
  exact hasFullRowRank_fromCols_right _ (hasFullRowRank_of_isUnit isUnit_one)

/-- Second constraint block `C = Eᵀ` of size `p(p + 1) × 2p²`. -/
def example2MatrixC (p : ℕ) : Matrix (Fin (p * (p + 1))) (Fin (2 * p ^ 2)) ℝ := (example2MatrixE p)ᵀ

/-- Definitional unfolding of `Papers.arxiv_2201_11282.example2MatrixC`. -/
theorem example2MatrixC_def (p : ℕ) : example2MatrixC p = (example2MatrixE p)ᵀ := by rfl

/-- Exact primal index cardinality `n = p * (p + 1) + 4 * p ^ 2` for `example2MatrixA p`. -/
theorem card_example2PrimalIndex (p : ℕ) :
    Fintype.card ((Fin (p * (p + 1)) ⊕ Fin (2 * p ^ 2)) ⊕ Fin (2 * p ^ 2)) =
      p * (p + 1) + 4 * p ^ 2 := by
  simp only [Fintype.card_sum, Fintype.card_fin]; ring

/-- Exact middle constraint index cardinality `m = 2 * p ^ 2` for `example2MatrixB p`. -/
theorem card_example2MiddleIndex (p : ℕ) : Fintype.card (Fin (2 * p ^ 2)) = 2 * p ^ 2 :=
  Fintype.card_fin (2 * p ^ 2)

/-- Exact bottom constraint index cardinality `l = p * (p + 1)` for `example2MatrixC p`. -/
theorem card_example2BottomIndex (p : ℕ) : Fintype.card (Fin (p * (p + 1))) = p * (p + 1) :=
  Fintype.card_fin (p * (p + 1))

/-- Exact rank `p * (p + 1) + 4 * p ^ 2` of `Papers.arxiv_2201_11282.example2MatrixA p` for every
`p : ℕ`. -/
theorem rank_example2MatrixA (p : ℕ) : (example2MatrixA p).rank = p * (p + 1) + 4 * p ^ 2 := by
  rw [rank_eq_card_of_hasFullRowRank (hasFullRowRank_of_isUnit (posDef_example2MatrixA p).isUnit),
    card_example2PrimalIndex]

/-- Exact rank `2 * p ^ 2` of `Papers.arxiv_2201_11282.example2MatrixB p` for every `p : ℕ`. -/
theorem rank_example2MatrixB (p : ℕ) : (example2MatrixB p).rank = 2 * p ^ 2 := by
  rw [rank_eq_card_of_hasFullRowRank (hasFullRowRank_example2MatrixB p),
    card_example2MiddleIndex]

/-! #### Matrix-Vector Calculus for `example2MatrixE` -/

private lemma example2MatrixEHat_mulVec_apply (p : ℕ) (w : Fin (p + 1) → ℝ) (i : Fin p) :
    (example2MatrixEHat p *ᵥ w) i = 2 * w i.castSucc - w i.succ := by
  have hpt : ∀ j : Fin (p + 1), example2MatrixEHat p i j * w j =
      (if j = i.castSucc then 2 * w j else 0) + (if j = i.succ then -w j else 0) := fun j ↦ by
    simp only [example2MatrixEHat_apply]
    by_cases h1 : j.1 = i.1
    · have hj1 : j = i.castSucc := Fin.ext h1
      have hj2 : j ≠ i.succ := fun h ↦ by
        have hv := congr_arg Fin.val h; simp only [Fin.val_succ] at hv; omega
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true hj1),
        ite_eq_right_of_eq_false _ _ (eq_false hj2), add_zero]
    · by_cases h2 : j.1 = i.1 + 1
      · have hj1 : j ≠ i.castSucc := fun h ↦ h1 (congr_arg Fin.val h)
        have hj2 : j = i.succ := Fin.ext h2
        rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_left_of_eq_true _ _ (eq_true h2),
          ite_eq_right_of_eq_false _ _ (eq_false hj1), ite_eq_left_of_eq_true _ _ (eq_true hj2)]
        ring
      · have hj1 : j ≠ i.castSucc := fun h ↦ h1 (congr_arg Fin.val h)
        have hj2 : j ≠ i.succ := fun h ↦ h2 (congr_arg Fin.val h)
        rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2),
          ite_eq_right_of_eq_false _ _ (eq_false hj1), ite_eq_right_of_eq_false _ _ (eq_false hj2),
          zero_mul, add_zero]
  rw [mulVec, dotProduct]; simp_rw [hpt, Finset.sum_add_distrib]; simp [sub_eq_add_neg]

private lemma kronecker_one_example2MatrixEHat_mulVec (p : ℕ)
    (u : Fin (p + 1) × Fin p → ℝ) (a b : Fin p) :
    ((example2MatrixEHat p ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ u) (a, b) =
      2 * u (a.castSucc, b) - u (a.succ, b) := by
  rw [mulVec, dotProduct, Fintype.sum_prod_type]
  have hrow : ∀ j : Fin (p + 1),
      (∑ b' : Fin p, ((example2MatrixEHat p ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) (a, b) (j, b')) *
        u (j, b')) = example2MatrixEHat p a j * u (j, b) := fun j ↦ by
    have hpt : ∀ b' : Fin p,
        ((example2MatrixEHat p ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) (a, b) (j, b')) * u (j, b') =
          if b' = b then example2MatrixEHat p a j * u (j, b) else 0 := fun b' ↦ by
      rw [kronecker_apply, Matrix.one_apply]
      by_cases hb : b' = b; · subst hb; simp
      · simp [hb, Ne.symm hb]
    simp_rw [hpt]; simp
  simp_rw [hrow]; exact example2MatrixEHat_mulVec_apply p (fun j ↦ u (j, b)) a

private lemma one_kronecker_example2MatrixEHat_mulVec (p : ℕ)
    (u : Fin p × Fin (p + 1) → ℝ) (c d : Fin p) :
    (((1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ example2MatrixEHat p) *ᵥ u) (c, d) =
      2 * u (c, d.castSucc) - u (c, d.succ) := by
  rw [mulVec, dotProduct, Fintype.sum_prod_type]
  have hcol : ∀ c' : Fin p,
      (∑ j : Fin (p + 1),
        (((1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ example2MatrixEHat p) (c, d) (c', j)) * u (c', j)) =
        if c' = c then (example2MatrixEHat p *ᵥ (fun j ↦ u (c, j))) d else 0 := fun c' ↦ by
    by_cases hc : c' = c
    · subst hc; simp only [kronecker_apply, Matrix.one_apply_eq, one_mul, ↓reduceIte]; rfl
    · simp [Matrix.one_apply_ne (Ne.symm hc), hc]
  simp_rw [hcol]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact example2MatrixEHat_mulVec_apply p (fun j ↦ u (c, j)) d

private lemma example2MatrixE_mulVec_eq_zero_iff (p : ℕ) (v : Fin (p * (p + 1)) → ℝ) :
    example2MatrixE p *ᵥ v = 0 ↔
      (∀ a b : Fin p,
        2 * v ⟨b.1 + p * a.1, by nlinarith [a.isLt, b.isLt]⟩ -
          v ⟨b.1 + p * (a.1 + 1), by nlinarith [a.isLt, b.isLt]⟩ = 0) ∧
      (∀ c d : Fin p,
        2 * v ⟨d.1 + (p + 1) * c.1, by nlinarith [c.isLt, d.isLt]⟩ -
          v ⟨(d.1 + 1) + (p + 1) * c.1, by nlinarith [c.isLt, d.isLt]⟩ = 0) := by
  let eRow := finSumFinEquiv.trans (finCongr (by ring : p * p + p * p = 2 * p ^ 2))
  let eColTop := finProdFinEquiv.trans (finCongr (Nat.mul_comm (p + 1) p))
  let M₁ := (example2MatrixEHat p ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)).reindex finProdFinEquiv eColTop
  let M₂ := ((1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ example2MatrixEHat p).reindex
    finProdFinEquiv finProdFinEquiv
  have hOuter : example2MatrixE p *ᵥ v = 0 ↔ fromRows M₁ M₂ *ᵥ v = 0 := by
    rw [example2MatrixE_def]
    refine ⟨fun h ↦ funext fun r ↦ ?_, fun h ↦ funext fun r' ↦ ?_⟩
    · have hr := congrFun h (eRow r)
      rwa [reindex_mulVec_apply eRow (Equiv.refl _) _ v r] at hr
    · obtain ⟨r, rfl⟩ := eRow.surjective r'
      rw [Pi.zero_apply, reindex_mulVec_apply eRow (Equiv.refl _) _ v r]; exact congrFun h r
  have hSum : (Sum.elim (M₁ *ᵥ v) (M₂ *ᵥ v) = 0) ↔ M₁ *ᵥ v = 0 ∧ M₂ *ᵥ v = 0 :=
    ⟨fun h ↦ ⟨funext fun i ↦ congrFun h (Sum.inl i), funext fun i ↦ congrFun h (Sum.inr i)⟩,
      fun ⟨h1, h2⟩ ↦ by rw [h1, h2, Sum.elim_zero_zero]⟩
  rw [hOuter, fromRows_mulVec, hSum]
  refine and_congr ?_ ?_
  · refine ⟨fun h a b ↦ ?_, fun h ↦ funext fun idx ↦ ?_⟩
    · have hab := congrFun h (finProdFinEquiv (a, b))
      rwa [Pi.zero_apply, reindex_mulVec_apply finProdFinEquiv eColTop _ v (a, b),
        kronecker_one_example2MatrixEHat_mulVec] at hab
    · obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective idx
      rw [Pi.zero_apply, reindex_mulVec_apply finProdFinEquiv eColTop _ v (a, b),
        kronecker_one_example2MatrixEHat_mulVec]
      exact h a b
  · refine ⟨fun h c d ↦ ?_, fun h ↦ funext fun idx ↦ ?_⟩
    · have hcd := congrFun h (finProdFinEquiv (c, d))
      rwa [Pi.zero_apply, reindex_mulVec_apply finProdFinEquiv finProdFinEquiv _ v (c, d),
        one_kronecker_example2MatrixEHat_mulVec] at hcd
    · obtain ⟨⟨c, d⟩, rfl⟩ := finProdFinEquiv.surjective idx
      rw [Pi.zero_apply, reindex_mulVec_apply finProdFinEquiv finProdFinEquiv _ v (c, d),
        one_kronecker_example2MatrixEHat_mulVec]
      exact h c d

/-! #### Rank-Deficiency Counterexample at `p = 1` -/

/-- At `p = 1`, the vector `![1, 2]` lies in the right kernel of `example2MatrixE 1`. -/
theorem example2MatrixE_one_mulVec_one_two : example2MatrixE 1 *ᵥ ![(1 : ℝ), 2] = 0 := by
  rw [example2MatrixE_mulVec_eq_zero_iff]
  refine ⟨fun a b ↦ ?_, fun c d ↦ ?_⟩
  · fin_cases a; fin_cases b; norm_num
  · fin_cases c; fin_cases d; norm_num

/-- At `p = 1`, `example2MatrixC 1 = (example2MatrixE 1)ᵀ` fails to have full row rank. -/
theorem not_hasFullRowRank_example2MatrixC_one : ¬ (example2MatrixC 1).HasFullRowRank := by
  rw [hasFullRowRank_iff_transpose_mulVec_injective, example2MatrixC_def, transpose_transpose]
  intro hinj
  have hker : example2MatrixE 1 *ᵥ ![(1 : ℝ), 2] = example2MatrixE 1 *ᵥ 0 := by
    rw [example2MatrixE_one_mulVec_one_two, mulVec_zero]
  have heq := congrFun (hinj hker) (0 : Fin (1 * (1 + 1)))
  norm_num at heq

/-- At `p = 1`, the symmetric 3×3 block saddle-point matrix `threeBlockSaddleMatrix` for the
weighted Kronecker benchmark family is singular. -/
theorem not_isUnit_threeBlockSaddleMatrix_example2_one :
    ¬ IsUnit (threeBlockSaddleMatrix (example2MatrixA 1) (example2MatrixB 1)
      (example2MatrixC 1)) := by
  rintro ⟨u, hu⟩
  let v := vec3 (0 : (Fin (1 * (1 + 1)) ⊕ Fin (2 * 1 ^ 2)) ⊕ Fin (2 * 1 ^ 2) → ℝ)
    (0 : Fin (2 * 1 ^ 2) → ℝ) (![(1 : ℝ), 2] : Fin (1 * (1 + 1)) → ℝ)
  have hmul : threeBlockSaddleMatrix (example2MatrixA 1) (example2MatrixB 1)
      (example2MatrixC 1) *ᵥ v = 0 := by
    dsimp only [v]
    rw [threeBlockSaddleMatrix_mulVec_vec3, example2MatrixC_def, transpose_transpose,
      example2MatrixE_one_mulVec_one_two]
    simp only [mulVec_zero, add_zero, vec3_zero]
  have hv0 : v = 0 := by
    calc v = (↑u⁻¹ * ↑u) *ᵥ v := by rw [Units.inv_mul, one_mulVec]
      _ = ↑u⁻¹ *ᵥ (threeBlockSaddleMatrix (example2MatrixA 1) (example2MatrixB 1)
          (example2MatrixC 1) *ᵥ v) := by rw [hu, mulVec_mulVec]
      _ = 0 := by rw [hmul, mulVec_zero]
  have h10 : (1 : ℝ) = 0 := by
    simpa [v] using congrFun hv0 (Sum.inr (0 : Fin (1 * (1 + 1))))
  exact one_ne_zero h10

/-- At `p = 1`, the unsymmetric 3×3 block saddle-point matrix `unsymmThreeBlockSaddleMatrix` for
the weighted Kronecker benchmark family is singular. -/
theorem not_isUnit_unsymmThreeBlockSaddleMatrix_example2_one :
    ¬ IsUnit (unsymmThreeBlockSaddleMatrix (example2MatrixA 1) (example2MatrixB 1)
      (example2MatrixC 1)) := by
  intro hB_unit
  apply not_isUnit_threeBlockSaddleMatrix_example2_one
  rw [threeBlockSaddleMatrix_eq_saddleSignFlip_mul]
  exact isUnit_saddleSignFlip.mul hB_unit

/-- Complete `p = 1` sharpness witness: `example2MatrixA 1` is positive definite,
`example2MatrixB 1` has full row rank, and the block dimensions satisfy `n = 6 ≥ m = 2 ≥ l = 2`,
yet `example2MatrixE 1 *ᵥ ![1, 2] = 0` with `![1, 2] ≠ 0`, so `example2MatrixC 1` lacks full row
rank and `threeBlockSaddleMatrix`, `unsymmThreeBlockSaddleMatrix`, `blockDiagPrecond2`, and
`xieLiPrecond1` are all singular. -/
theorem example2_one_counterexample :
    (example2MatrixA 1).PosDef ∧
      (example2MatrixB 1).HasFullRowRank ∧
      Fintype.card ((Fin (1 * (1 + 1)) ⊕ Fin (2 * 1 ^ 2)) ⊕ Fin (2 * 1 ^ 2)) = 6 ∧
      Fintype.card (Fin (2 * 1 ^ 2)) = 2 ∧
      Fintype.card (Fin (1 * (1 + 1))) = 2 ∧
      example2MatrixE 1 *ᵥ ![(1 : ℝ), 2] = 0 ∧
      (![(1 : ℝ), 2] : Fin (1 * (1 + 1)) → ℝ) ≠ 0 ∧
      ¬ (example2MatrixC 1).HasFullRowRank ∧
      ¬ IsUnit (threeBlockSaddleMatrix (example2MatrixA 1) (example2MatrixB 1)
        (example2MatrixC 1)) ∧
      ¬ IsUnit (unsymmThreeBlockSaddleMatrix (example2MatrixA 1) (example2MatrixB 1)
        (example2MatrixC 1)) ∧
      ¬ IsUnit (blockDiagPrecond2 (example2MatrixA 1) (example2MatrixB 1) (example2MatrixC 1)) ∧
      ¬ IsUnit (xieLiPrecond1 (example2MatrixA 1) (example2MatrixB 1) (example2MatrixC 1)) := by
  have hne : (![(1 : ℝ), 2] : Fin (1 * (1 + 1)) → ℝ) ≠ 0 := fun h ↦ by
    have h0 := congrFun h (0 : Fin (1 * (1 + 1)))
    norm_num at h0
  refine ⟨posDef_example2MatrixA 1, hasFullRowRank_example2MatrixB 1,
    by rw [card_example2PrimalIndex]; norm_num,
    by rw [card_example2MiddleIndex]; norm_num,
    by rw [card_example2BottomIndex],
    example2MatrixE_one_mulVec_one_two, hne,
    not_hasFullRowRank_example2MatrixC_one,
    not_isUnit_threeBlockSaddleMatrix_example2_one,
    not_isUnit_unsymmThreeBlockSaddleMatrix_example2_one,
    not_isUnit_blockDiagPrecond2_of_not_hasFullRowRank _ _ not_hasFullRowRank_example2MatrixC_one,
    not_isUnit_xieLiPrecond1_of_not_hasFullRowRank _ _ not_hasFullRowRank_example2MatrixC_one⟩

/-! #### Sharp Full Row Rank and Nonsingularity for All `p ≥ 2` -/

/-- **Sharp full row rank of `example2MatrixC p` for `p ≥ 2`**: for every `p ≥ 2`, the stacked
Kronecker transpose `example2MatrixC p = (example2MatrixE p)ᵀ` has full row rank. -/
theorem hasFullRowRank_example2MatrixC {p : ℕ} (hp : 2 ≤ p) :
    (example2MatrixC p).HasFullRowRank := by
  rw [hasFullRowRank_iff_transpose_mulVec_injective, example2MatrixC_def, transpose_transpose]
  intro v₁ v₂ hv
  have h0 : example2MatrixE p *ᵥ (v₁ - v₂) = 0 := by rw [mulVec_sub, hv, sub_self]
  suffices hdiff : v₁ - v₂ = 0 from sub_eq_zero.mp hdiff
  set v := v₁ - v₂
  obtain ⟨htop, hbot⟩ := (example2MatrixE_mulVec_eq_zero_iff p v).mp h0
  have hp_pos : 0 < p := by omega
  have hp2_pos : 0 < p * (p + 1) := by nlinarith
  have hstep_top : ∀ (a : ℕ) (ha : a ≤ p) (b : Fin p),
      v ⟨b.1 + p * a, by nlinarith [b.isLt]⟩ =
        (2 : ℝ) ^ a * v ⟨b.1, by nlinarith [b.isLt]⟩ := by
    intro a; induction a with
    | zero => intro _ b; simp
    | succ a ih =>
      intro ha b
      have ha_lt : a < p := by omega
      have hrel := htop ⟨a, ha_lt⟩ b
      have heq : v ⟨b.1 + p * (a + 1), by nlinarith [b.isLt]⟩ =
          2 * v ⟨b.1 + p * a, by nlinarith [b.isLt]⟩ := by linarith
      rw [heq, ih (Nat.le_of_lt ha_lt) b, pow_succ']; ring
  have hstep_bot : ∀ (d : ℕ) (hd : d ≤ p),
      v ⟨d, by nlinarith⟩ = (2 : ℝ) ^ d * v ⟨0, hp2_pos⟩ := by
    intro d; induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have hd_lt : d < p := by omega
      have hrel := hbot ⟨0, hp_pos⟩ ⟨d, hd_lt⟩
      have heq : v ⟨d + 1, by nlinarith⟩ = 2 * v ⟨d, by nlinarith⟩ := by
        simpa using sub_eq_zero.mp hrel |>.symm
      rw [heq, ih (Nat.le_of_lt hd_lt), pow_succ']; ring
  have hv_p_bot : v ⟨p, by nlinarith⟩ = (2 : ℝ) ^ p * v ⟨0, hp2_pos⟩ := hstep_bot p le_rfl
  have hv_p_top : v ⟨p, by nlinarith⟩ = 2 * v ⟨0, hp2_pos⟩ := by
    simpa using hstep_top 1 (by omega) ⟨0, hp_pos⟩
  have hpow_ge : (4 : ℝ) ≤ (2 : ℝ) ^ p := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ p := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hp
  have hv0 : v ⟨0, hp2_pos⟩ = 0 := by
    have hdiff_p : ((2 : ℝ) ^ p - 2) * v ⟨0, hp2_pos⟩ = 0 := by linarith [hv_p_bot, hv_p_top]
    rcases mul_eq_zero.mp hdiff_p with hpow | hv0
    · linarith
    · exact hv0
  ext k
  let a : ℕ := k.1 / p
  let b : Fin p := ⟨k.1 % p, Nat.mod_lt k.1 hp_pos⟩
  have ha_le : a ≤ p := by
    have hdiv : k.1 / p < p + 1 := Nat.div_lt_of_lt_mul (by linarith [k.isLt])
    omega
  have hk_eq : (⟨b.1 + p * a, by nlinarith [b.isLt]⟩ : Fin (p * (p + 1))) = k :=
    Fin.ext (Nat.mod_add_div k.1 p)
  rw [← hk_eq, hstep_top a ha_le b, hstep_bot b.1 (Nat.le_of_lt b.isLt), hv0, mul_zero, mul_zero,
    Pi.zero_apply]

/-- Exact rank `p * (p + 1)` of `Papers.arxiv_2201_11282.example2MatrixC p` for every `p ≥ 2`. -/
theorem rank_example2MatrixC {p : ℕ} (hp : 2 ≤ p) : (example2MatrixC p).rank = p * (p + 1) := by
  rw [rank_eq_card_of_hasFullRowRank (hasFullRowRank_example2MatrixC hp),
    card_example2BottomIndex]

/-- Invertibility of `threeBlockSaddleMatrix` on the weighted Kronecker family for `p ≥ 2`. -/
theorem isUnit_threeBlockSaddleMatrix_example2 {p : ℕ} (hp : 2 ≤ p) :
    IsUnit (threeBlockSaddleMatrix (example2MatrixA p) (example2MatrixB p) (example2MatrixC p)) :=
  isUnit_threeBlockSaddleMatrix (posDef_example2MatrixA p) (hasFullRowRank_example2MatrixB p)
    (hasFullRowRank_example2MatrixC hp)

/-- Invertibility of `unsymmThreeBlockSaddleMatrix` on the weighted Kronecker family (`p ≥ 2`). -/
theorem isUnit_unsymmThreeBlockSaddleMatrix_example2 {p : ℕ} (hp : 2 ≤ p) :
    IsUnit (unsymmThreeBlockSaddleMatrix (example2MatrixA p) (example2MatrixB p)
      (example2MatrixC p)) :=
  isUnit_unsymmThreeBlockSaddleMatrix (posDef_example2MatrixA p) (hasFullRowRank_example2MatrixB p)
    (hasFullRowRank_example2MatrixC hp)

/-- Unique solvability of `threeBlockSaddleMatrix` on the weighted Kronecker family (`p ≥ 2`). -/
theorem existsUnique_threeBlockSaddleMatrix_example2_mulVec {p : ℕ} (hp : 2 ≤ p)
    (rhs : ((((Fin (p * (p + 1)) ⊕ Fin (2 * p ^ 2)) ⊕ Fin (2 * p ^ 2)) ⊕ Fin (2 * p ^ 2)) ⊕
      Fin (p * (p + 1))) → ℝ) :
    ∃! u, threeBlockSaddleMatrix (example2MatrixA p) (example2MatrixB p) (example2MatrixC p) *ᵥ u =
      rhs :=
  existsUnique_threeBlockSaddleMatrix_mulVec (posDef_example2MatrixA p)
    (hasFullRowRank_example2MatrixB p) (hasFullRowRank_example2MatrixC hp) rhs

/-- Unique solvability of `unsymmThreeBlockSaddleMatrix` on the weighted Kronecker family (`p ≥ 2`).
-/
theorem existsUnique_unsymmThreeBlockSaddleMatrix_example2_mulVec {p : ℕ} (hp : 2 ≤ p)
    (rhs : ((((Fin (p * (p + 1)) ⊕ Fin (2 * p ^ 2)) ⊕ Fin (2 * p ^ 2)) ⊕ Fin (2 * p ^ 2)) ⊕
      Fin (p * (p + 1))) → ℝ) :
    ∃! u, unsymmThreeBlockSaddleMatrix (example2MatrixA p) (example2MatrixB p)
      (example2MatrixC p) *ᵥ u = rhs :=
  existsUnique_unsymmThreeBlockSaddleMatrix_mulVec (posDef_example2MatrixA p)
    (hasFullRowRank_example2MatrixB p) (hasFullRowRank_example2MatrixC hp) rhs

/-- Positive definiteness of `blockDiagPrecond1` on the weighted Kronecker family for all `p : ℕ`.
-/
theorem posDef_blockDiagPrecond1_example2 (p : ℕ) {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) :
    (blockDiagPrecond1 (example2MatrixA p) (example2MatrixB p) (example2MatrixC p) α β).PosDef :=
  posDef_blockDiagPrecond1 (posDef_example2MatrixA p) (example2MatrixB p) (example2MatrixC p) hα hβ

/-- Positive definiteness of `blockDiagPrecond2` on the weighted Kronecker family for `p ≥ 2`. -/
theorem posDef_blockDiagPrecond2_example2 {p : ℕ} (hp : 2 ≤ p) :
    (blockDiagPrecond2 (example2MatrixA p) (example2MatrixB p) (example2MatrixC p)).PosDef :=
  posDef_blockDiagPrecond2 (posDef_example2MatrixA p) (hasFullRowRank_example2MatrixB p)
    (hasFullRowRank_example2MatrixC hp)

/-- Invertibility of `xieLiPrecond1` on the weighted Kronecker family for `p ≥ 2`. -/
theorem isUnit_xieLiPrecond1_example2 {p : ℕ} (hp : 2 ≤ p) :
    IsUnit (xieLiPrecond1 (example2MatrixA p) (example2MatrixB p) (example2MatrixC p)) :=
  isUnit_xieLiPrecond1 (posDef_example2MatrixA p) (hasFullRowRank_example2MatrixB p)
    (hasFullRowRank_example2MatrixC hp)

/-- Invertibility of `xieLiPrecond2` on the weighted Kronecker family for `p ≥ 2`. -/
theorem isUnit_xieLiPrecond2_example2 {p : ℕ} (hp : 2 ≤ p) :
    IsUnit (xieLiPrecond2 (example2MatrixA p) (example2MatrixB p) (example2MatrixC p)) :=
  isUnit_xieLiPrecond2 (posDef_example2MatrixA p) (hasFullRowRank_example2MatrixB p)
    (hasFullRowRank_example2MatrixC hp)

/-- Invertibility of `xieLiPrecond3` on the weighted Kronecker family for `p ≥ 2`. -/
theorem isUnit_xieLiPrecond3_example2 {p : ℕ} (hp : 2 ≤ p) :
    IsUnit (xieLiPrecond3 (example2MatrixA p) (example2MatrixB p) (example2MatrixC p)) :=
  isUnit_xieLiPrecond3 (posDef_example2MatrixA p) (hasFullRowRank_example2MatrixB p)
    (hasFullRowRank_example2MatrixC hp)

end Example2

end Papers.arxiv_2201_11282

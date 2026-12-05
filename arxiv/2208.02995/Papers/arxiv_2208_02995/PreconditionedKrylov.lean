module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlo Janna, Andrea Franceschini,
   Jacob B. Schroder, and Luke Olson, "Parallel Energy-Minimization Prolongation for Algebraic
   Multigrid", arXiv:2208.02995, https://arxiv.org/abs/2208.02995 (SIAM J. Sci. Comput.,
   2023-09-26, DOI: https://doi.org/10.1137/22m1513794). Original paper copyright (c) 2022-2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LocalMultigrid
public import Papers.arxiv_2208_02995.KrylovProjection

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Rowwise `(B, Q, Z)` Block Bases, Schur Complements, and Jacobi / Block-SGS Preconditioners

Formalization of Section 3.4 (`EMIN.tex:583-909`) and Section 4 block-SGS (`Implement.tex:64-73`)
from `arXiv:2208.02995`: rowwise `(B, Q, Z)` orthonormal bases, diagonal projection identities
`\ref{thr:diagZKZ}` and `\ref{thr:nullZKQ}`, nonzero spectral equivalence, Schur complement inverse
`\eqref{eq:invSch}`, Jacobi preconditioner `M₁⁻¹`, block-diagonal symmetric Gauss–Seidel
preconditioner `M₂⁻¹`, and Erratum 4 counterexample.

## Main declarations

- **Rowwise block structure**: `rowEnergyMatrix`, `diagEnergyMatrixRow`,
  `rowEnergyMatrix_blockDiag'_eq`, `diagEnergyMatrixRow_eq_blockDiagonal'`, `rowConstraintMatrix`,
  `blockQ`, `blockZ`, `rowBlock_sparsity_pattern`, `transpose_blockQ_mul_blockQ`,
  `transpose_blockZ_mul_blockZ`, `transpose_blockZ_mul_blockQ_of_add`,
  `blockQ_mul_transpose_add_blockZ_mul_transpose`, `fromCols_blockQ_blockZ_orth`,
  `block_orth_bases_orthoProjB`, `exists_localConstraintBlock_orthBases`.
- **Diagonal projection identities**: `transpose_blockZ_mul_diagEnergy_mul_blockZ`,
  `blockDiag'_transpose_blockZ_mul_rowEnergy_mul_blockZ`,
  `diag_transpose_blockZ_mul_rowEnergy_mul_blockZ`, `transpose_blockZ_mul_diagEnergy_mul_blockQ`.
- **Spectral equivalence, Schur complement, Jacobi & block-SGS**: `proj_mul_proj_eq_reduced`,
  `mem_spectrum_proj_iff_mem_spectrum_reduced`, `mem_spectrum_projEnergyOp_iff`,
  `reducedEnergyOp_quad_and_posDef`, `transpose_fromCols_mul_mul_fromCols`,
  `inv_transpose_orth_mul_mul_orth`, `inv_reducedEnergyOp_eq_schurComplement`,
  `posDef_diagEnergyMatrixRow`, `diagEnergyMatrixRow_inv_eq`, `jacobiPrecond_reduced_inv_eq`,
  `orthoProjB_mul_inv_diagEnergyMatrixRow_comm`, `orthoProjB_mul_inv_diagEnergyMatrixCol_comm`,
  `localSGSPrecond`, `colSGSPrecond`, `rowSGSPrecond`, `colSGSPrecond_mulVec_apply`,
  `posDef_colSGSPrecond`, `posDef_rowSGSPrecond`, `sgs_exact_schur_eq`, `posDef_projectedSGS`,
  `orthoProjB_mul_sgs_mul_orthoProjB`.
- **Erratum 4 witness**: `erratum_Z_ker_B_vs_ker_BT`.

## Source correspondence

- `EMIN.tex`:
  - `EMIN.tex:596-631`: `rowConstraintMatrix`, `blockQ`, `blockZ`, `rowBlock_sparsity_pattern`,
    `fromCols_blockQ_blockZ_orth`, `block_orth_bases_orthoProjB`,
    `exists_localConstraintBlock_orthBases`.
  - `\ref{thr:diagZKZ}`, `\eqref{eq:diagZKZ}` (`EMIN.tex:645-679`):
    `transpose_blockZ_mul_diagEnergy_mul_blockZ`,
    `blockDiag'_transpose_blockZ_mul_rowEnergy_mul_blockZ`,
    `diag_transpose_blockZ_mul_rowEnergy_mul_blockZ`.
  - `\ref{thr:nullZKQ}`, `\eqref{eq:nullZKQ}` (`EMIN.tex:681-697`):
    `transpose_blockZ_mul_diagEnergy_mul_blockQ`.
  - `\eqref{eq:invSch}`, Jacobi `M₁⁻¹`, block-SGS `\eqref{eq:SGS_prec}` & `M₂⁻¹`
    (`EMIN.tex:829-908`, `Implement.tex:64-73`): `mem_spectrum_projEnergyOp_iff`,
    `inv_reducedEnergyOp_eq_schurComplement`, `jacobiPrecond_reduced_inv_eq`,
    `orthoProjB_mul_inv_diagEnergyMatrixRow_comm`, `colSGSPrecond_mulVec_apply`,
    `sgs_exact_schur_eq`, `posDef_projectedSGS`, `orthoProjB_mul_sgs_mul_orthoProjB`.

## Formalization notes

- **Orthogonal complement basis `Z` (`EMIN.tex:599`)**: `Z` spans `ker(Bᵀ)` rather than `ker(B)`,
  witnessed by `Papers.arxiv_2208_02995.erratum_Z_ker_B_vs_ker_BT`.
-/

@[expose] public section

namespace Papers.arxiv_2208_02995

open Matrix
open scoped InnerProductSpace MatrixOrder

private lemma mulVec_dotProduct_eq {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℝ) (x : n → ℝ) (y : m → ℝ) : (B *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Bᵀ *ᵥ y) := by
  rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec]
private lemma isUnitaryCols_iff_transpose_mul_self {m k : Type*} [Fintype m] [DecidableEq k]
    (Z : Matrix m k ℝ) : Z.IsUnitaryCols ↔ Zᵀ * Z = 1 := by
  rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial]
private lemma matrix_eq_of_mulVec_eq {m k : Type*} [Fintype k] (M₁ M₂ : Matrix m k ℝ)
    (h : ∀ x : k → ℝ, M₁ *ᵥ x = M₂ *ᵥ x) : M₁ = M₂ := by
  classical
  ext i j
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using congrFun (h (Pi.single j 1)) i
private lemma posDef_submatrix_equiv {m n : Type*} {M : Matrix n n ℝ} (e : m ≃ n) :
    (M.submatrix e e).PosDef ↔ M.PosDef :=
  ⟨fun h ↦ by simpa using h.submatrix e.symm.injective, fun h ↦ h.submatrix e.injective⟩
private lemma transpose_blockDiagonal'_mul_eq_one_iff {ι : Type*}
    {m r : ι → Type*} [DecidableEq ι] [Fintype ι] [∀ i, Fintype (m i)] [∀ i, DecidableEq (r i)]
    (u : ∀ i, Matrix (m i) (r i) ℝ) :
    (Matrix.blockDiagonal' u)ᵀ * Matrix.blockDiagonal' u = 1 ↔ ∀ i, (u i)ᵀ * u i = 1 := by
  rw [Matrix.blockDiagonal'_transpose, ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_one,
    Matrix.blockDiagonal'_inj, funext_iff]; simp only [Pi.one_apply]
private lemma injective_mulVec_of_transpose_mul_eq_one {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {U : Matrix m n ℝ} (hU : Uᵀ * U = 1) : Function.Injective U.mulVec :=
  fun _ _ h ↦ by simpa only [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec] using congrArg (Uᵀ *ᵥ ·) h
private lemma submatrix_mul_transpose_submatrix {α β γ : Type*} [Fintype γ]
    (M : Matrix β γ ℝ) (e : α → β) :
    M.submatrix e id * (M.submatrix e id)ᵀ = (M * Mᵀ).submatrix e e := by
  ext a₁ a₂; simp [Matrix.mul_apply]

private lemma blockDiagonal'_smul_one_eq_diagonal {ι : Type*} [DecidableEq ι] {m : ι → Type*}
    [∀ i, DecidableEq (m i)] (d : ι → ℝ) :
    Matrix.blockDiagonal' (fun i : ι ↦ d i • (1 : Matrix (m i) (m i) ℝ)) =
      Matrix.diagonal (fun x : Σ i : ι, m i ↦ d x.1) := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; rw [Matrix.diagonal_apply]; by_cases hi : i₁ = i₂
  · subst hi; rw [Matrix.blockDiagonal'_apply_eq, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hj : j₁ = j₂
    · subst hj; simp
    · simp [hj, show (⟨i₁, j₁⟩ : Σ i, m i) ≠ ⟨i₁, j₂⟩ from fun h ↦ by cases h; exact hj rfl]
  · simp [Matrix.blockDiagonal'_apply_ne _ _ _ hi,
      show (⟨i₁, j₁⟩ : Σ i, m i) ≠ ⟨i₂, j₂⟩ from fun h ↦ by cases h; exact hi rfl]

private lemma blockDiagonal'_mulVec_apply {ι : Type*} [DecidableEq ι] [Fintype ι]
    {m n : ι → Type*} [∀ i, Fintype (n i)] (M : ∀ i, Matrix (m i) (n i) ℝ)
    (v : (Σ i, n i) → ℝ) (i : ι) (j : m i) :
    (Matrix.blockDiagonal' M *ᵥ v) ⟨i, j⟩ = (M i *ᵥ fun k ↦ v ⟨i, k⟩) j := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Fintype.sum_eq_single i]
  · simp [Matrix.blockDiagonal'_apply_eq, Matrix.mulVec, dotProduct]
  · intro i' hi'; exact Finset.sum_eq_zero fun k _ ↦ by
      simp [Matrix.blockDiagonal'_apply_ne _ _ _ hi'.symm]

private lemma blockDiagonal'_isSymm {ι : Type*} [DecidableEq ι] {m : ι → Type*}
    {M : ∀ i, Matrix (m i) (m i) ℝ} (hM : ∀ i, (M i).IsSymm) :
    (Matrix.blockDiagonal' M).IsSymm := by
  rw [Matrix.IsSymm, Matrix.blockDiagonal'_transpose]
  congr 1; funext i; exact (hM i).eq

private lemma blockDiagonal'_posDef {ι : Type*} [DecidableEq ι] [Finite ι] {m : ι → Type*}
    [∀ i, Finite (m i)] {M : ∀ i, Matrix (m i) (m i) ℝ} (hM : ∀ i, (M i).PosDef) :
    (Matrix.blockDiagonal' M).PosDef := by
  classical
  have _ := Fintype.ofFinite ι
  have _ : ∀ i, Fintype (m i) := fun i ↦ Fintype.ofFinite (m i)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (blockDiagonal'_isSymm fun i ↦ (hM i).isHermitian.isSymm) fun x hx ↦ ?_
  have hsum : star x ⬝ᵥ (Matrix.blockDiagonal' M *ᵥ x) =
      ∑ i : ι, star (fun j ↦ x ⟨i, j⟩) ⬝ᵥ (M i *ᵥ fun j ↦ x ⟨i, j⟩) := by
    rw [dotProduct, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [blockDiagonal'_mulVec_apply]; rfl
  rw [hsum]
  obtain ⟨⟨i₀, j₀⟩, hij₀⟩ := Function.ne_iff.mp hx
  have hne₀ : (fun j ↦ x ⟨i₀, j⟩) ≠ 0 := fun h0 ↦ hij₀ (congrFun h0 j₀)
  refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ _, (hM i₀).dotProduct_mulVec_pos hne₀⟩
  exact (hM i).posSemidef.dotProduct_mulVec_nonneg (fun j ↦ x ⟨i, j⟩)

/-! ### 1. Rowwise Block Structure of $B$, $Q$, $Z$ -/
section RowwiseBlockStructure
section EnergyBlocks
variable {F C : Type*}

/-- Row-partitioned energy matrix `K_row` reindexing `energyMatrix A_ff pat`. -/
def rowEnergyMatrix [DecidableEq C] (A_ff : Matrix F F ℝ) (pat : Finset (F × C)) :
    Matrix (Σ i : F, {c : C // (i, c) ∈ pat}) (Σ i : F, {c : C // (i, c) ∈ pat}) ℝ :=
  (energyMatrix A_ff pat).submatrix (rowPartitionEquiv pat).symm (rowPartitionEquiv pat).symm
/-- Definitional expansion of `Papers.«arxiv-2208.02995».rowEnergyMatrix`. -/
theorem rowEnergyMatrix_def [DecidableEq C] (A_ff : Matrix F F ℝ) (pat : Finset (F × C)) :
    rowEnergyMatrix A_ff pat = (energyMatrix A_ff pat).submatrix
      (rowPartitionEquiv pat).symm (rowPartitionEquiv pat).symm := rfl
@[simp, grind =] theorem rowEnergyMatrix_apply [DecidableEq C] (A_ff : Matrix F F ℝ)
    (pat : Finset (F × C)) (x y : Σ i : F, {c : C // (i, c) ∈ pat}) :
    rowEnergyMatrix A_ff pat x y = if x.2.1 = y.2.1 then A_ff x.1 y.1 else 0 := by
  rw [rowEnergyMatrix_def, Matrix.submatrix_apply, rowPartitionEquiv_symm_apply,
    rowPartitionEquiv_symm_apply, energyMatrix_apply]
/-- Positive definiteness of `rowEnergyMatrix A_ff pat` when `A_ff.PosDef`. -/
theorem posDef_rowEnergyMatrix [Finite C] [DecidableEq C] {A_ff : Matrix F F ℝ}
    (hff : A_ff.PosDef) (pat : Finset (F × C)) : (rowEnergyMatrix A_ff pat).PosDef :=
  (posDef_energyMatrix hff pat).submatrix (rowPartitionEquiv pat).symm.injective
/-- Diagonal matrix `D_K` collecting the diagonal entries of `rowEnergyMatrix A_ff pat`. -/
def diagEnergyMatrixRow [DecidableEq F] [DecidableEq C] (A_ff : Matrix F F ℝ)
    (pat : Finset (F × C)) :
    Matrix (Σ i : F, {c : C // (i, c) ∈ pat}) (Σ i : F, {c : C // (i, c) ∈ pat}) ℝ :=
  Matrix.diagonal (rowEnergyMatrix A_ff pat).diag
/-- Definitional expansion of `Papers.«arxiv-2208.02995».diagEnergyMatrixRow`. -/
theorem diagEnergyMatrixRow_def [DecidableEq F] [DecidableEq C] (A_ff : Matrix F F ℝ)
    (pat : Finset (F × C)) :
    diagEnergyMatrixRow A_ff pat = Matrix.diagonal (rowEnergyMatrix A_ff pat).diag := rfl
@[simp, grind =] theorem diagEnergyMatrixRow_apply [DecidableEq F] [DecidableEq C]
    (A_ff : Matrix F F ℝ) (pat : Finset (F × C)) (x y : Σ i : F, {c : C // (i, c) ∈ pat}) :
    diagEnergyMatrixRow A_ff pat x y = if x = y then A_ff x.1 x.1 else 0 := by
  rw [diagEnergyMatrixRow_def, Matrix.diagonal_apply]; split_ifs with h
  · subst h; simp [Matrix.diag_apply]
  · rfl
/-- Each `(i, i)` diagonal block of `rowEnergyMatrix A_ff pat` is `A_ff i i • 1`. -/
theorem rowEnergyMatrix_blockDiag'_eq [DecidableEq C] (A_ff : Matrix F F ℝ)
    (pat : Finset (F × C)) (i : F) :
    Matrix.blockDiag' (rowEnergyMatrix A_ff pat) i =
      A_ff i i • (1 : Matrix {c : C // (i, c) ∈ pat} {c : C // (i, c) ∈ pat} ℝ) := by
  ext c₁ c₂; rw [Matrix.blockDiag'_apply, rowEnergyMatrix_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  by_cases h : c₁ = c₂
  · subst h; simp
  · simp [h, show c₁.1 ≠ c₂.1 from fun heq ↦ h (Subtype.ext heq)]
/-- `diagEnergyMatrixRow A_ff pat` equals `Matrix.blockDiagonal' (fun i ↦ A_ff i i • 1)`. -/
theorem diagEnergyMatrixRow_eq_blockDiagonal' [DecidableEq F] [DecidableEq C]
    (A_ff : Matrix F F ℝ) (pat : Finset (F × C)) :
    diagEnergyMatrixRow A_ff pat = Matrix.blockDiagonal' fun i : F ↦
      A_ff i i • (1 : Matrix {c : C // (i, c) ∈ pat} {c : C // (i, c) ∈ pat} ℝ) := by
  rw [blockDiagonal'_smul_one_eq_diagonal]; ext x y; exact diagEnergyMatrixRow_apply A_ff pat x y
end EnergyBlocks
section BlockBasesAndConstraint
variable {F C K : Type*}
/-- Row-partitioned near-kernel constraint matrix `B_row` reindexing `constraintMatrix V_c pat`. -/
def rowConstraintMatrix [DecidableEq F] (V_c : Matrix C K ℝ) (pat : Finset (F × C)) :
    Matrix (Σ i : F, {c : C // (i, c) ∈ pat}) (Σ _ : F, K) ℝ :=
  (constraintMatrix V_c pat).submatrix (rowPartitionEquiv pat).symm (Equiv.sigmaEquivProd F K)
/-- Definitional expansion of `Papers.«arxiv-2208.02995».rowConstraintMatrix`. -/
theorem rowConstraintMatrix_def [DecidableEq F] (V_c : Matrix C K ℝ) (pat : Finset (F × C)) :
    rowConstraintMatrix V_c pat = (constraintMatrix V_c pat).submatrix
      (rowPartitionEquiv pat).symm (Equiv.sigmaEquivProd F K) := rfl
/-- `rowConstraintMatrix V_c pat` is block-diagonal with blocks `localConstraintBlock V_c pat i`. -/
theorem rowConstraintMatrix_eq_blockDiagonal' [DecidableEq F] (V_c : Matrix C K ℝ)
    (pat : Finset (F × C)) :
    rowConstraintMatrix V_c pat =
      Matrix.blockDiagonal' fun i : F ↦ localConstraintBlock V_c pat i := by
  ext x y; rcases x with ⟨i₁, c₁⟩; rcases y with ⟨i₂, k₂⟩
  rw [rowConstraintMatrix_def, Matrix.submatrix_apply, rowPartitionEquiv_symm_apply,
    Equiv.sigmaEquivProd_apply, constraintMatrix_apply, Matrix.blockDiagonal'_apply]
  dsimp only; split_ifs with h
  · subst h; rfl
  · rfl
/-- Block-diagonal matrix `Q = Matrix.blockDiagonal' Q_i` of rowwise orthonormal range bases. -/
def blockQ [DecidableEq F] {pat : Finset (F × C)} {qIdx : F → Type*}
    (Q_i : ∀ i : F, Matrix {c : C // (i, c) ∈ pat} (qIdx i) ℝ) :
    Matrix (Σ i : F, {c : C // (i, c) ∈ pat}) (Σ i : F, qIdx i) ℝ := Matrix.blockDiagonal' Q_i
/-- Definitional expansion of `Papers.«arxiv-2208.02995».blockQ`. -/
theorem blockQ_def [DecidableEq F] {pat : Finset (F × C)} {qIdx : F → Type*}
    (Q_i : ∀ i : F, Matrix {c : C // (i, c) ∈ pat} (qIdx i) ℝ) :
    blockQ Q_i = Matrix.blockDiagonal' Q_i := rfl
@[simp, grind =] theorem blockQ_apply [DecidableEq F] {pat : Finset (F × C)} {qIdx : F → Type*}
    (Q_i : ∀ i : F, Matrix {c : C // (i, c) ∈ pat} (qIdx i) ℝ)
    (x : Σ i : F, {c : C // (i, c) ∈ pat}) (y : Σ i : F, qIdx i) :
    blockQ Q_i x y = Matrix.blockDiagonal' Q_i x y := rfl
/-- Block-diagonal matrix `Z = Matrix.blockDiagonal' Z_i` of rowwise orthonormal nullspace bases. -/
def blockZ [DecidableEq F] {pat : Finset (F × C)} {zIdx : F → Type*}
    (Z_i : ∀ i : F, Matrix {c : C // (i, c) ∈ pat} (zIdx i) ℝ) :
    Matrix (Σ i : F, {c : C // (i, c) ∈ pat}) (Σ i : F, zIdx i) ℝ := Matrix.blockDiagonal' Z_i
/-- Definitional expansion of `Papers.«arxiv-2208.02995».blockZ`. -/
theorem blockZ_def [DecidableEq F] {pat : Finset (F × C)} {zIdx : F → Type*}
    (Z_i : ∀ i : F, Matrix {c : C // (i, c) ∈ pat} (zIdx i) ℝ) :
    blockZ Z_i = Matrix.blockDiagonal' Z_i := rfl
@[simp, grind =] theorem blockZ_apply [DecidableEq F] {pat : Finset (F × C)} {zIdx : F → Type*}
    (Z_i : ∀ i : F, Matrix {c : C // (i, c) ∈ pat} (zIdx i) ℝ)
    (x : Σ i : F, {c : C // (i, c) ∈ pat}) (y : Σ i : F, zIdx i) :
    blockZ Z_i x y = Matrix.blockDiagonal' Z_i x y := rfl
/-- Block-sparsity pattern: off-block entries vanish in `rowConstraintMatrix`, `blockQ`, `blockZ`,
`constraintMatrix`, and the column-ordered basis matrices `colQ` and `colZ`. -/
theorem rowBlock_sparsity_pattern [DecidableEq F] (V_c : Matrix C K ℝ) (pat : Finset (F × C))
    {qIdx zIdx : F → Type*} (Q_i : ∀ i : F, Matrix {c : C // (i, c) ∈ pat} (qIdx i) ℝ)
    (Z_i : ∀ i : F, Matrix {c : C // (i, c) ∈ pat} (zIdx i) ℝ) {k i : F} (hki : k ≠ i) :
    (∀ (c : {c : C // (k, c) ∈ pat}) (k' : K), rowConstraintMatrix V_c pat ⟨k, c⟩ ⟨i, k'⟩ = 0) ∧
      (∀ (c : {c : C // (k, c) ∈ pat}) (j : qIdx i), blockQ Q_i ⟨k, c⟩ ⟨i, j⟩ = 0) ∧
      (∀ (c : {c : C // (k, c) ∈ pat}) (j : zIdx i), blockZ Z_i ⟨k, c⟩ ⟨i, j⟩ = 0) ∧
      (∀ (e : PatternIdx pat), e ∉ rowFiber pat i →
        (∀ k' : K, constraintMatrix V_c pat e (i, k') = 0) ∧
        (∀ j : qIdx i, (blockQ Q_i).submatrix (rowPartitionEquiv pat) id e ⟨i, j⟩ = 0) ∧
        (∀ j : zIdx i, (blockZ Z_i).submatrix (rowPartitionEquiv pat) id e ⟨i, j⟩ = 0)) := by
  refine ⟨fun _ _ ↦ ?_, fun _ _ ↦ ?_, fun _ _ ↦ ?_,
    fun _ he ↦ ⟨fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩⟩
  · rw [rowConstraintMatrix_eq_blockDiagonal', Matrix.blockDiagonal'_apply_ne _ _ _ hki]
  · rw [blockQ_apply, Matrix.blockDiagonal'_apply_ne _ _ _ hki]
  · rw [blockZ_apply, Matrix.blockDiagonal'_apply_ne _ _ _ hki]
  · rw [mem_rowFiber_iff] at he; simp [constraintMatrix_apply, he]
  · rw [mem_rowFiber_iff] at he; rw [Matrix.submatrix_apply, blockQ_apply, rowPartitionEquiv_apply,
      id_eq, Matrix.blockDiagonal'_apply_ne _ _ _ he]
  · rw [mem_rowFiber_iff] at he; rw [Matrix.submatrix_apply, blockZ_apply, rowPartitionEquiv_apply,
      id_eq, Matrix.blockDiagonal'_apply_ne _ _ _ he]
variable [Fintype F] [DecidableEq F] [DecidableEq C]
/-- `blockQᵀ * blockQ = 1` when every row block satisfies `Q_iᵀ * Q_i = 1`. -/
theorem transpose_blockQ_mul_blockQ [Fintype C] {pat : Finset (F × C)} {qIdx : F → Type*}
    [∀ i, DecidableEq (qIdx i)] {Q_i : ∀ i : F, Matrix {c : C // (i, c) ∈ pat} (qIdx i) ℝ}
    (hQ : ∀ i, (Q_i i)ᵀ * Q_i i = 1) : (blockQ Q_i)ᵀ * blockQ Q_i = 1 :=
  (transpose_blockDiagonal'_mul_eq_one_iff Q_i).mpr hQ

/-- `blockZᵀ * blockZ = 1` when every row block satisfies `Z_iᵀ * Z_i = 1`. -/
theorem transpose_blockZ_mul_blockZ [Fintype C] {pat : Finset (F × C)} {zIdx : F → Type*}
    [∀ i, DecidableEq (zIdx i)] {Z_i : ∀ i : F, Matrix {c : C // (i, c) ∈ pat} (zIdx i) ℝ}
    (hZ : ∀ i, (Z_i i)ᵀ * Z_i i = 1) : (blockZ Z_i)ᵀ * blockZ Z_i = 1 :=
  (transpose_blockDiagonal'_mul_eq_one_iff Z_i).mpr hZ

private lemma transpose_mul_eq_zero_of_orth {m q z : Type*} [Fintype m] [Fintype q] [Fintype z]
    [DecidableEq m] [DecidableEq q] [DecidableEq z] {Q : Matrix m q ℝ} {Z : Matrix m z ℝ}
    (hQ : Qᵀ * Q = 1) (hZ : Zᵀ * Z = 1) (hadd : Q * Qᵀ + Z * Zᵀ = 1) :
    Zᵀ * Q = 0 ∧ Qᵀ * Z = 0 := by
  have h1 : Q + Z * (Zᵀ * Q) = Q := calc
    Q + Z * (Zᵀ * Q) = (Q * Qᵀ) * Q + (Z * Zᵀ) * Q := by
      rw [Matrix.mul_assoc, hQ, Matrix.mul_one, Matrix.mul_assoc]
    _ = Q := by rw [← Matrix.add_mul, hadd, Matrix.one_mul]
  have hZQ : Zᵀ * Q = 0 := by
    simpa only [← Matrix.mul_assoc, hZ, Matrix.one_mul, Matrix.mul_zero] using
      congrArg (Zᵀ * ·) (add_eq_left.mp h1)
  exact ⟨hZQ, by simpa only [Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_zero] using congrArg Matrix.transpose hZQ⟩

/-- Mutual orthogonality `blockZᵀ * blockQ = 0` and `blockQᵀ * blockZ = 0`. -/
theorem transpose_blockZ_mul_blockQ_of_add [Fintype C] {pat : Finset (F × C)}
    {qIdx zIdx : F → Type*} [∀ i, Fintype (qIdx i)] [∀ i, Fintype (zIdx i)]
    [∀ i, DecidableEq (qIdx i)] [∀ i, DecidableEq (zIdx i)]
    {Q_i : ∀ i : F, Matrix {c : C // (i, c) ∈ pat} (qIdx i) ℝ}
    {Z_i : ∀ i : F, Matrix {c : C // (i, c) ∈ pat} (zIdx i) ℝ}
    (hQ : ∀ i, (Q_i i)ᵀ * Q_i i = 1) (hZ : ∀ i, (Z_i i)ᵀ * Z_i i = 1)
    (hadd : ∀ i, Q_i i * (Q_i i)ᵀ + Z_i i * (Z_i i)ᵀ = 1) :
    (blockZ Z_i)ᵀ * blockQ Q_i = 0 ∧ (blockQ Q_i)ᵀ * blockZ Z_i = 0 := by
  have hblock := fun i ↦ transpose_mul_eq_zero_of_orth (hQ i) (hZ i) (hadd i)
  refine ⟨?_, ?_⟩
  · rw [blockZ_def, blockQ_def, Matrix.blockDiagonal'_transpose, ← Matrix.blockDiagonal'_mul,
      ← Matrix.blockDiagonal'_zero]
    exact congrArg Matrix.blockDiagonal' (funext fun i ↦ (hblock i).1)
  · rw [blockQ_def, blockZ_def, Matrix.blockDiagonal'_transpose, ← Matrix.blockDiagonal'_mul,
      ← Matrix.blockDiagonal'_zero]
    exact congrArg Matrix.blockDiagonal' (funext fun i ↦ (hblock i).2)
/-- Completeness identity `blockQ * blockQᵀ + blockZ * blockZᵀ = 1`. -/
theorem blockQ_mul_transpose_add_blockZ_mul_transpose {pat : Finset (F × C)}
    {qIdx zIdx : F → Type*} [∀ i, Fintype (qIdx i)] [∀ i, Fintype (zIdx i)]
    {Q_i : ∀ i : F, Matrix {c : C // (i, c) ∈ pat} (qIdx i) ℝ}
    {Z_i : ∀ i : F, Matrix {c : C // (i, c) ∈ pat} (zIdx i) ℝ}
    (hadd : ∀ i, Q_i i * (Q_i i)ᵀ + Z_i i * (Z_i i)ᵀ = 1) :
    blockQ Q_i * (blockQ Q_i)ᵀ + blockZ Z_i * (blockZ Z_i)ᵀ = 1 := by
  rw [blockQ_def, blockZ_def, Matrix.blockDiagonal'_transpose, Matrix.blockDiagonal'_transpose,
    ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_add,
    ← Matrix.blockDiagonal'_one]
  exact congrArg Matrix.blockDiagonal' (funext hadd)
/-- Square orthogonality (`Uᵀ * U = 1` and `U * Uᵀ = 1`) of
`U = Matrix.fromCols (blockQ Q_i) (blockZ Z_i)`. -/
theorem fromCols_blockQ_blockZ_orth [Fintype C] {pat : Finset (F × C)} {qIdx zIdx : F → Type*}
    [∀ i, Fintype (qIdx i)] [∀ i, Fintype (zIdx i)]
    [∀ i, DecidableEq (qIdx i)] [∀ i, DecidableEq (zIdx i)]
    {Q_i : ∀ i : F, Matrix {c : C // (i, c) ∈ pat} (qIdx i) ℝ}
    {Z_i : ∀ i : F, Matrix {c : C // (i, c) ∈ pat} (zIdx i) ℝ}
    (hQ : ∀ i, (Q_i i)ᵀ * Q_i i = 1) (hZ : ∀ i, (Z_i i)ᵀ * Z_i i = 1)
    (hadd : ∀ i, Q_i i * (Q_i i)ᵀ + Z_i i * (Z_i i)ᵀ = 1) :
    let U := Matrix.fromCols (blockQ Q_i) (blockZ Z_i)
    Uᵀ * U = 1 ∧ U * Uᵀ = 1 := by
  intro U; obtain ⟨hZQ, hQZ⟩ := transpose_blockZ_mul_blockQ_of_add hQ hZ hadd
  refine ⟨?_, ?_⟩ <;> dsimp only [U]
  · rw [Matrix.transpose_fromCols, Matrix.fromRows_mul_fromCols, transpose_blockQ_mul_blockQ hQ,
      hQZ, hZQ, transpose_blockZ_mul_blockZ hZ, Matrix.fromBlocks_one]
  · rw [Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows,
      blockQ_mul_transpose_add_blockZ_mul_transpose hadd]
private lemma range_blockDiagonal'_eq_of_forall {ι : Type*} {m n₁ n₂ : ι → Type*}
    [DecidableEq ι] [Fintype ι] [∀ i, Fintype (n₁ i)] [∀ i, Fintype (n₂ i)]
    (A : ∀ i, Matrix (m i) (n₁ i) ℝ) (B : ∀ i, Matrix (m i) (n₂ i) ℝ)
    (h : ∀ i, LinearMap.range (A i).mulVecLin = LinearMap.range (B i).mulVecLin) :
    LinearMap.range (Matrix.blockDiagonal' A).mulVecLin =
      LinearMap.range (Matrix.blockDiagonal' B).mulVecLin := by
  ext y; simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]; constructor
  · rintro ⟨x, rfl⟩
    choose u hu using fun i ↦ show ∃ u, B i *ᵥ u = A i *ᵥ (fun j ↦ x ⟨i, j⟩) by
      have hm := LinearMap.mem_range_self (A i).mulVecLin (fun j ↦ x ⟨i, j⟩); rwa [h i] at hm
    refine ⟨fun p ↦ u p.1 p.2, funext fun ⟨i, k⟩ ↦ ?_⟩
    rw [blockDiagonal'_mulVec_apply, blockDiagonal'_mulVec_apply, congrFun (hu i) k]
  · rintro ⟨x, rfl⟩
    choose u hu using fun i ↦ show ∃ u, A i *ᵥ u = B i *ᵥ (fun j ↦ x ⟨i, j⟩) by
      have hm := LinearMap.mem_range_self (B i).mulVecLin (fun j ↦ x ⟨i, j⟩); rwa [← h i] at hm
    refine ⟨fun p ↦ u p.1 p.2, funext fun ⟨i, k⟩ ↦ ?_⟩
    rw [blockDiagonal'_mulVec_apply, blockDiagonal'_mulVec_apply, congrFun (hu i) k]
private lemma range_eq_ker_transpose_of_range_eq {m n q z : Type*} [Fintype m] [Fintype n]
    [Fintype q] [Fintype z] [DecidableEq m] [DecidableEq q] [DecidableEq z]
    {B : Matrix m n ℝ} {Q : Matrix m q ℝ} {Z : Matrix m z ℝ}
    (hQ : Qᵀ * Q = 1) (hZ : Zᵀ * Z = 1) (hadd : Q * Qᵀ + Z * Zᵀ = 1)
    (hQR : LinearMap.range Q.mulVecLin = LinearMap.range B.mulVecLin) :
    LinearMap.range Z.mulVecLin = LinearMap.ker Bᵀ.mulVecLin := by
  classical
  obtain ⟨_, hQZ⟩ := transpose_mul_eq_zero_of_orth hQ hZ hadd
  have hZK : LinearMap.range Z.mulVecLin = LinearMap.ker Qᵀ.mulVecLin := by
    ext x; simp only [LinearMap.mem_range, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    refine ⟨fun ⟨u, hu⟩ ↦ by rw [← hu, Matrix.mulVec_mulVec, hQZ, Matrix.zero_mulVec],
      fun hx ↦ ⟨Zᵀ *ᵥ x, by rw [Matrix.mulVec_mulVec,
        show Z * Zᵀ = 1 - Q * Qᵀ from eq_sub_of_add_eq' hadd, Matrix.sub_mulVec,
        Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero, sub_zero]⟩⟩
  rw [hZK]; ext x; simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff]; constructor
  · intro hQx j; obtain ⟨u, hu⟩ := hQR ▸ LinearMap.mem_range_self B.mulVecLin (Pi.single j 1)
    have h1 : (Bᵀ *ᵥ x) j = (B *ᵥ Pi.single j 1) ⬝ᵥ x := by
      rw [mulVec_dotProduct_eq, dotProduct_comm, dotProduct_single, mul_one]
    have h2 : B *ᵥ Pi.single j 1 = Q *ᵥ u := hu.symm
    rw [h1, h2, mulVec_dotProduct_eq, funext_iff.mpr hQx, dotProduct_zero, Pi.zero_apply]
  · intro hBx j; obtain ⟨v, hv⟩ := hQR ▸ LinearMap.mem_range_self Q.mulVecLin (Pi.single j 1)
    have h1 : (Qᵀ *ᵥ x) j = (Q *ᵥ Pi.single j 1) ⬝ᵥ x := by
      rw [mulVec_dotProduct_eq, dotProduct_comm, dotProduct_single, mul_one]
    have h2 : Q *ᵥ Pi.single j 1 = B *ᵥ v := hv.symm
    rw [h1, h2, mulVec_dotProduct_eq, funext_iff.mpr hBx, dotProduct_zero, Pi.zero_apply]
/-- Connecting local orthonormal bases `(Q_i, Z_i)` of `localConstraintBlock V_c pat i` to the
global rowwise and columnwise orthogonal projectors `orthoProjB`. -/
theorem block_orth_bases_orthoProjB [Fintype C] [Fintype K] (V_c : Matrix C K ℝ)
    (pat : Finset (F × C)) {qIdx zIdx : F → Type*}
    [∀ i, Fintype (qIdx i)] [∀ i, Fintype (zIdx i)]
    [∀ i, DecidableEq (qIdx i)] [∀ i, DecidableEq (zIdx i)]
    {Q_i : ∀ i : F, Matrix {c : C // (i, c) ∈ pat} (qIdx i) ℝ}
    {Z_i : ∀ i : F, Matrix {c : C // (i, c) ∈ pat} (zIdx i) ℝ}
    (hQ : ∀ i, (Q_i i)ᵀ * Q_i i = 1) (hZ : ∀ i, (Z_i i)ᵀ * Z_i i = 1)
    (hadd : ∀ i, Q_i i * (Q_i i)ᵀ + Z_i i * (Z_i i)ᵀ = 1)
    (hQR : ∀ i, LinearMap.range (Q_i i).mulVecLin =
      LinearMap.range (localConstraintBlock V_c pat i).mulVecLin) :
    let B_row := rowConstraintMatrix V_c pat; let Q := blockQ Q_i; let Z := blockZ Z_i
    let colQ := Q.submatrix (rowPartitionEquiv pat) id
    let colZ := Z.submatrix (rowPartitionEquiv pat) id
    LinearMap.range Q.mulVecLin = LinearMap.range B_row.mulVecLin ∧
      LinearMap.range Z.mulVecLin = LinearMap.ker B_rowᵀ.mulVecLin ∧
      1 - Q * Qᵀ = Z * Zᵀ ∧ Z * Zᵀ = orthoProjB B_row ∧
      colQᵀ * colQ = 1 ∧ colZᵀ * colZ = 1 ∧ colQ * colQᵀ + colZ * colZᵀ = 1 ∧
      colZ * colZᵀ = orthoProjB (constraintMatrix V_c pat) := by
  classical
  intro B_row Q Z colQ colZ
  have hQ_range : LinearMap.range Q.mulVecLin = LinearMap.range B_row.mulVecLin := by
    dsimp only [B_row, Q]; rw [rowConstraintMatrix_eq_blockDiagonal', blockQ_def]
    exact range_blockDiagonal'_eq_of_forall Q_i (localConstraintBlock V_c pat) hQR
  have hQQ := transpose_blockQ_mul_blockQ hQ; have hZZ := transpose_blockZ_mul_blockZ hZ
  have hsum := blockQ_mul_transpose_add_blockZ_mul_transpose hadd
  have hZ_ker := range_eq_ker_transpose_of_range_eq hQQ hZZ hsum hQ_range
  have hproj : Z * Zᵀ = orthoProjB B_row :=
    (orthoProjB_eq_Z_mul_transpose_of_add ((isUnitaryCols_iff_transpose_mul_self Q).mpr hQQ)
      hQ_range hsum).symm
  have hcolQ_orth : colQᵀ * colQ = 1 := by
    dsimp only [colQ]; rw [Matrix.transpose_submatrix,
      Matrix.submatrix_mul_equiv _ _ _ (rowPartitionEquiv pat) _, Matrix.submatrix_id_id, hQQ]
  have hcolZ_orth : colZᵀ * colZ = 1 := by
    dsimp only [colZ]; rw [Matrix.transpose_submatrix,
      Matrix.submatrix_mul_equiv _ _ _ (rowPartitionEquiv pat) _, Matrix.submatrix_id_id, hZZ]
  have hcol_sum : colQ * colQᵀ + colZ * colZᵀ = 1 := by
    dsimp only [colQ, colZ]
    rw [submatrix_mul_transpose_submatrix, submatrix_mul_transpose_submatrix]
    ext e₁ e₂; rw [Matrix.add_apply, Matrix.submatrix_apply, Matrix.submatrix_apply,
      ← Matrix.add_apply, hsum, Matrix.one_apply, Matrix.one_apply]
    by_cases h : e₁ = e₂
    · subst h; simp
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h,
        ite_eq_right_iff.mpr fun hc ↦ absurd hc ((rowPartitionEquiv pat).injective.ne h)]
  have hcolQ_range : LinearMap.range colQ.mulVecLin =
      LinearMap.range (constraintMatrix V_c pat).mulVecLin := by
    ext y; simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]; constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨u, hu⟩ := hQ_range ▸ LinearMap.mem_range_self Q.mulVecLin x
      refine ⟨fun jk ↦ u ((Equiv.sigmaEquivProd F K).symm jk), funext fun e ↦ ?_⟩
      have hB_eq : (constraintMatrix V_c pat *ᵥ fun jk ↦ u ((Equiv.sigmaEquivProd F K).symm jk)) e =
          (B_row *ᵥ u) (rowPartitionEquiv pat e) := by
        rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
        exact Fintype.sum_equiv (Equiv.sigmaEquivProd F K).symm _ _ fun _ ↦ by
          simp [B_row, rowConstraintMatrix_def]
      exact hB_eq.trans (congrFun hu (rowPartitionEquiv pat e))
    · rintro ⟨x, rfl⟩
      have hy : B_row *ᵥ (fun s ↦ x (Equiv.sigmaEquivProd F K s)) ∈
          LinearMap.range B_row.mulVecLin := LinearMap.mem_range_self B_row.mulVecLin _
      rw [← hQ_range] at hy; rcases hy with ⟨u, hu⟩
      refine ⟨u, funext fun e ↦ (congrFun hu (rowPartitionEquiv pat e)).trans ?_⟩
      rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
      exact Fintype.sum_equiv (Equiv.sigmaEquivProd F K) _ _ fun _ ↦ by
        simp [B_row, rowConstraintMatrix_def]
  have hcol_proj : colZ * colZᵀ = orthoProjB (constraintMatrix V_c pat) :=
    (orthoProjB_eq_Z_mul_transpose_of_add
      ((isUnitaryCols_iff_transpose_mul_self colQ).mpr hcolQ_orth) hcolQ_range hcol_sum).symm
  exact ⟨hQ_range, hZ_ker, (eq_sub_of_add_eq' hsum).symm, hproj, hcolQ_orth, hcolZ_orth, hcol_sum,
    hcol_proj⟩
private lemma orthonormalBasis_matrix_props {m : Type*} [Fintype m]
    (S : Submodule ℝ (EuclideanSpace ℝ m)) :
    let M : Matrix m (Fin (Module.finrank ℝ S)) ℝ :=
      Matrix.of fun r j ↦ (stdOrthonormalBasis ℝ S j : EuclideanSpace ℝ m) r
    Mᵀ * M = 1 ∧
      (∀ x : EuclideanSpace ℝ m,
        WithLp.toLp 2 ((M * Mᵀ) *ᵥ x.ofLp) = (S.starProjection x : EuclideanSpace ℝ m)) ∧
      (∀ y : m → ℝ, y ∈ LinearMap.range M.mulVecLin ↔ WithLp.toLp 2 y ∈ S) := by
  intro M; let b := stdOrthonormalBasis ℝ S
  have hM : Mᵀ * M = 1 := by
    ext j₁ j₂; rw [Matrix.mul_apply, Matrix.one_apply]
    have hin : ∑ r, (b j₁ : EuclideanSpace ℝ m) r * (b j₂ : EuclideanSpace ℝ m) r =
        ⟪b j₁, b j₂⟫_ℝ := by
      rw [Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      simp [dotProduct]
    simpa [M, b, hin] using orthonormal_iff_ite.mp b.orthonormal j₁ j₂
  have hMV : ∀ u, WithLp.toLp 2 (M *ᵥ u) = ∑ j, u j • (b j : EuclideanSpace ℝ m) := fun u ↦
    WithLp.ofLp_injective 2 <| funext fun r ↦ by
      rw [WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, WithLp.ofLp_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_comm]; rfl
  have hMT : ∀ x : EuclideanSpace ℝ m, Mᵀ *ᵥ x.ofLp = fun j ↦ ⟪(b j : EuclideanSpace ℝ m), x⟫_ℝ :=
    fun x ↦ funext fun j ↦ by
      rw [Matrix.mulVec, dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      exact Finset.sum_congr rfl fun r _ ↦ by simp [M, b, star_trivial, mul_comm]
  have hproj : ∀ x : EuclideanSpace ℝ m,
      WithLp.toLp 2 ((M * Mᵀ) *ᵥ x.ofLp) = (S.starProjection x : EuclideanSpace ℝ m) := fun x ↦ by
    rw [← Matrix.mulVec_mulVec, hMV, hMT]
    let px : S := ⟨S.starProjection x, S.starProjection_apply_mem x⟩
    have hrepr := congrArg (fun s : S ↦ (s : EuclideanSpace ℝ m)) (b.sum_repr px)
    simp only [Submodule.coe_sum, Submodule.coe_smul, px] at hrepr; rw [← hrepr]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1; rw [b.repr_apply_apply, Submodule.coe_inner]
    have hij := Submodule.starProjection_inner_eq_zero x (b j : EuclideanSpace ℝ m) (b j).2
    rw [inner_sub_left, sub_eq_zero] at hij
    exact (real_inner_comm x (b j : EuclideanSpace ℝ m)).trans
      (hij.trans (real_inner_comm (S.starProjection x) (b j : EuclideanSpace ℝ m)).symm)
  have hrange : ∀ y : m → ℝ, y ∈ LinearMap.range M.mulVecLin ↔ WithLp.toLp 2 y ∈ S := fun y ↦ by
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]; constructor
    · rintro ⟨u, rfl⟩; rw [hMV]; exact Submodule.sum_mem S fun j _ ↦ Submodule.smul_mem S _ (b j).2
    · intro hyS; refine ⟨fun j ↦ b.repr ⟨WithLp.toLp 2 y, hyS⟩ j, ?_⟩
      have hrepr := congrArg (fun s : S ↦ (s : EuclideanSpace ℝ m))
        (b.sum_repr ⟨WithLp.toLp 2 y, hyS⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at hrepr
      exact congrArg WithLp.ofLp ((hMV _).trans hrepr)
  exact ⟨hM, hproj, hrange⟩
omit [Fintype F] in
/-- Existence of rowwise orthonormal bases `(Q_i, Z_i)` spanning
`range (localConstraintBlock V_c pat i)` and `ker (localConstraintBlock V_c pat i)ᵀ`. -/
theorem exists_localConstraintBlock_orthBases [Fintype C] [Fintype K]
    (V_c : Matrix C K ℝ) (pat : Finset (F × C)) :
    ∃ (qIdx zIdx : F → ℕ)
      (Q_i : ∀ i : F, Matrix {c : C // (i, c) ∈ pat} (Fin (qIdx i)) ℝ)
      (Z_i : ∀ i : F, Matrix {c : C // (i, c) ∈ pat} (Fin (zIdx i)) ℝ),
      (∀ i, (Q_i i)ᵀ * Q_i i = 1) ∧ (∀ i, (Z_i i)ᵀ * Z_i i = 1) ∧
      (∀ i, Q_i i * (Q_i i)ᵀ + Z_i i * (Z_i i)ᵀ = 1) ∧
      (∀ i, LinearMap.range (Q_i i).mulVecLin =
        LinearMap.range (localConstraintBlock V_c pat i).mulVecLin) ∧
      (∀ i, LinearMap.range (Z_i i).mulVecLin =
        LinearMap.ker (localConstraintBlock V_c pat i)ᵀ.mulVecLin) := by
  classical
  choose nq nz Qi Zi h1 h2 h3 h4 h5 using fun i : F ↦ show ∃ (nq nz : ℕ)
      (Qi : Matrix {c : C // (i, c) ∈ pat} (Fin nq) ℝ)
      (Zi : Matrix {c : C // (i, c) ∈ pat} (Fin nz) ℝ),
      Qiᵀ * Qi = 1 ∧ Ziᵀ * Zi = 1 ∧ Qi * Qiᵀ + Zi * Ziᵀ = 1 ∧
      LinearMap.range Qi.mulVecLin = LinearMap.range (localConstraintBlock V_c pat i).mulVecLin ∧
      LinearMap.range Zi.mulVecLin = LinearMap.ker (localConstraintBlock V_c pat i)ᵀ.mulVecLin by
    let Bi := localConstraintBlock V_c pat i
    let E := EuclideanSpace ℝ {c : C // (i, c) ∈ pat}
    let S : Submodule ℝ E := LinearMap.range Bi.toEuclideanLin
    obtain ⟨hQ_orth, hQ_proj, hQ_rng⟩ := orthonormalBasis_matrix_props S
    obtain ⟨hZ_orth, hZ_proj, _⟩ := orthonormalBasis_matrix_props Sᗮ
    let Qi := Matrix.of fun r j ↦ (stdOrthonormalBasis ℝ S j : E) r
    let Zi := Matrix.of fun r j ↦ (stdOrthonormalBasis ℝ Sᗮ j : E) r
    have hadd : Qi * Qiᵀ + Zi * Ziᵀ = 1 := matrix_eq_of_mulVec_eq _ _ fun x ↦ by
      have hlp : WithLp.toLp 2 ((Qi * Qiᵀ + Zi * Ziᵀ) *ᵥ x) = WithLp.toLp 2 x := by
        have hsum : WithLp.toLp 2 ((Qi * Qiᵀ + Zi * Ziᵀ) *ᵥ x) =
            WithLp.toLp 2 ((Qi * Qiᵀ) *ᵥ x) + WithLp.toLp 2 ((Zi * Ziᵀ) *ᵥ x) := by
          rw [Matrix.add_mulVec]; rfl
        rw [hsum, hQ_proj (WithLp.toLp 2 x), hZ_proj (WithLp.toLp 2 x),
          S.starProjection_orthogonal_val, add_sub_cancel]
      rw [Matrix.one_mulVec]; exact congrArg WithLp.ofLp hlp
    have hQR : LinearMap.range Qi.mulVecLin = LinearMap.range Bi.mulVecLin := by
      ext y; rw [hQ_rng y]; simp only [S, LinearMap.mem_range, Matrix.toLpLin_apply,
        Matrix.mulVecLin_apply]
      exact ⟨fun ⟨v, hv⟩ ↦ ⟨v.ofLp, congrArg WithLp.ofLp hv⟩,
        fun ⟨v, hv⟩ ↦ ⟨WithLp.toLp 2 v, congrArg (WithLp.toLp 2) hv⟩⟩
    exact ⟨_, _, Qi, Zi, hQ_orth, hZ_orth, hadd, hQR,
      range_eq_ker_transpose_of_range_eq hQ_orth hZ_orth hadd hQR⟩
  exact ⟨nq, nz, Qi, Zi, h1, h2, h3, h4, h5⟩
end BlockBasesAndConstraint
end RowwiseBlockStructure

/-! ### 2. Diagonal Projection Identities for `Zᵀ * K * Z` and `Zᵀ * D_K * Q` -/
section DiagZKZAndNullZKQ
variable {F C : Type*} [Fintype F] [Fintype C] [DecidableEq F] [DecidableEq C]
private lemma blockDiag'_transpose_blockDiagonal'_mul_blockDiagonal' {ι : Type*}
    {m n₁ n₂ : ι → Type*} [DecidableEq ι] [Fintype ι] [∀ i, Fintype (m i)]
    (u : ∀ i, Matrix (m i) (n₁ i) ℝ) (M : Matrix (Σ i, m i) (Σ i, m i) ℝ)
    (v : ∀ i, Matrix (m i) (n₂ i) ℝ) (i : ι) :
    Matrix.blockDiag' ((Matrix.blockDiagonal' u)ᵀ * M * Matrix.blockDiagonal' v) i =
      (u i)ᵀ * Matrix.blockDiag' M i * v i := by
  ext j k
  rw [Matrix.blockDiag'_apply, Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_eq_single i]
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sigma]
    have hinner : ∀ x : m i,
        (∑ x_1 : ι, ∑ y : m x_1,
          (Matrix.blockDiagonal' u) ⟨x_1, y⟩ ⟨i, j⟩ * M ⟨x_1, y⟩ ⟨i, x⟩) =
        ∑ r : m i, u i r j * Matrix.blockDiag' M i r x := fun x ↦ by
      rw [Fintype.sum_eq_single i]
      · simp [Matrix.blockDiagonal'_apply_eq, Matrix.blockDiag'_apply]
      · intro i' hi'; exact Finset.sum_eq_zero fun r _ ↦ by
          rw [Matrix.blockDiagonal'_apply_ne _ r j hi', zero_mul]
    simp only [Matrix.blockDiagonal'_apply_eq, hinner, Finset.sum_mul]
  · intro i' hi'; exact Finset.sum_eq_zero fun s _ ↦ by
      rw [Matrix.blockDiagonal'_apply_ne _ s k hi', mul_zero]
/-- **Diagonal projection of `D_K`**: `blockZᵀ * diagEnergyMatrixRow A_ff pat * blockZ` is
block-diagonal with blocks `A_ff i i • 1`, hence diagonal with entries `A_ff i i`. -/
theorem transpose_blockZ_mul_diagEnergy_mul_blockZ (A_ff : Matrix F F ℝ)
    (pat : Finset (F × C)) {zIdx : F → Type*} [∀ i, DecidableEq (zIdx i)]
    {Z_i : ∀ i : F, Matrix {c : C // (i, c) ∈ pat} (zIdx i) ℝ}
    (hZ : ∀ i, (Z_i i)ᵀ * Z_i i = 1) :
    let D_K := diagEnergyMatrixRow A_ff pat; let Z := blockZ Z_i
    Zᵀ * D_K * Z = Matrix.blockDiagonal' (fun i : F ↦ A_ff i i • (1 : Matrix (zIdx i) (zIdx i) ℝ)) ∧
      Zᵀ * D_K * Z = Matrix.diagonal (fun x : Σ i : F, zIdx i ↦ A_ff x.1 x.1) ∧
      (Zᵀ * D_K * Z).IsDiag := by
  intro D_K Z
  have h1 : Zᵀ * D_K * Z =
      Matrix.blockDiagonal' (fun i : F ↦ A_ff i i • (1 : Matrix (zIdx i) (zIdx i) ℝ)) := by
    dsimp only [Z, D_K]
    rw [blockZ_def, diagEnergyMatrixRow_eq_blockDiagonal', Matrix.blockDiagonal'_transpose,
      ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul]
    congr 1; funext i; rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hZ i]
  have h2 := blockDiagonal'_smul_one_eq_diagonal (m := zIdx) fun i ↦ A_ff i i
  exact ⟨h1, h1.trans h2, (h1.trans h2).symm ▸ Matrix.isDiag_diagonal _⟩
/-- Each `(i, i)` diagonal block of `Zᵀ * rowEnergyMatrix A_ff pat * Z` is `A_ff i i • 1`. -/
theorem blockDiag'_transpose_blockZ_mul_rowEnergy_mul_blockZ (A_ff : Matrix F F ℝ)
    (pat : Finset (F × C)) {zIdx : F → Type*} [∀ i, DecidableEq (zIdx i)]
    {Z_i : ∀ i : F, Matrix {c : C // (i, c) ∈ pat} (zIdx i) ℝ}
    (hZ : ∀ i, (Z_i i)ᵀ * Z_i i = 1) (i : F) :
    Matrix.blockDiag' ((blockZ Z_i)ᵀ * rowEnergyMatrix A_ff pat * blockZ Z_i) i =
      A_ff i i • (1 : Matrix (zIdx i) (zIdx i) ℝ) := by
  rw [blockZ_def, blockDiag'_transpose_blockDiagonal'_mul_blockDiagonal',
    rowEnergyMatrix_blockDiag'_eq, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hZ i]
/-- **Diagonal equality under nullspace projection**: `Matrix.diag (Zᵀ * K_row * Z) =
Matrix.diag (Zᵀ * D_K * Z)`, with entry `A_ff x.1 x.1` at every index `x`. -/
theorem diag_transpose_blockZ_mul_rowEnergy_mul_blockZ (A_ff : Matrix F F ℝ)
    (pat : Finset (F × C)) {zIdx : F → Type*} [∀ i, DecidableEq (zIdx i)]
    {Z_i : ∀ i : F, Matrix {c : C // (i, c) ∈ pat} (zIdx i) ℝ}
    (hZ : ∀ i, (Z_i i)ᵀ * Z_i i = 1) :
    Matrix.diag ((blockZ Z_i)ᵀ * rowEnergyMatrix A_ff pat * blockZ Z_i) =
        Matrix.diag ((blockZ Z_i)ᵀ * diagEnergyMatrixRow A_ff pat * blockZ Z_i) ∧
      ∀ x : Σ i : F, zIdx i,
        Matrix.diag ((blockZ Z_i)ᵀ * rowEnergyMatrix A_ff pat * blockZ Z_i) x = A_ff x.1 x.1 := by
  have hdiag_entry : ∀ x : Σ i : F, zIdx i,
      Matrix.diag ((blockZ Z_i)ᵀ * rowEnergyMatrix A_ff pat * blockZ Z_i) x = A_ff x.1 x.1 :=
    fun ⟨i, j⟩ ↦ by
      simpa only [Matrix.diag_apply, Matrix.blockDiag'_apply, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one] using
        congrFun (congrFun (blockDiag'_transpose_blockZ_mul_rowEnergy_mul_blockZ A_ff pat hZ i) j) j
  have hD := (transpose_blockZ_mul_diagEnergy_mul_blockZ A_ff pat hZ).2.1
  exact ⟨funext fun x ↦ by rw [hdiag_entry x, hD, Matrix.diag_diagonal], hdiag_entry⟩
private lemma diagEnergyMatrixRow_inv_aux {A_ff : Matrix F F ℝ} (hdiag : ∀ i : F, A_ff i i ≠ 0)
    (pat : Finset (F × C)) :
    (diagEnergyMatrixRow A_ff pat)⁻¹ =
      Matrix.blockDiagonal' fun i : F ↦
        (A_ff i i)⁻¹ • (1 : Matrix {c : C // (i, c) ∈ pat} {c : C // (i, c) ∈ pat} ℝ) := by
  rw [diagEnergyMatrixRow_eq_blockDiagonal']
  refine Matrix.inv_eq_right_inv ?_
  rw [← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_one]
  congr 1; funext i
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ (hdiag i),
    one_smul, Pi.one_apply]
/-- **Off-diagonal block vanishing**: `(blockZ Z_i)ᵀ * D_K * blockQ Q_i = 0`, and when
`∀ i, A_ff i i ≠ 0`, `(blockZ Z_i)ᵀ * D_K⁻¹ * blockQ Q_i = 0`. -/
theorem transpose_blockZ_mul_diagEnergy_mul_blockQ (A_ff : Matrix F F ℝ)
    (pat : Finset (F × C)) {qIdx zIdx : F → Type*}
    [∀ i, Fintype (qIdx i)] [∀ i, Fintype (zIdx i)]
    [∀ i, DecidableEq (qIdx i)] [∀ i, DecidableEq (zIdx i)]
    {Q_i : ∀ i : F, Matrix {c : C // (i, c) ∈ pat} (qIdx i) ℝ}
    {Z_i : ∀ i : F, Matrix {c : C // (i, c) ∈ pat} (zIdx i) ℝ}
    (hQ : ∀ i, (Q_i i)ᵀ * Q_i i = 1) (hZ : ∀ i, (Z_i i)ᵀ * Z_i i = 1)
    (hadd : ∀ i, Q_i i * (Q_i i)ᵀ + Z_i i * (Z_i i)ᵀ = 1) :
    let D_K := diagEnergyMatrixRow A_ff pat
    (blockZ Z_i)ᵀ * D_K * blockQ Q_i = 0 ∧
      ((∀ i : F, A_ff i i ≠ 0) → (blockZ Z_i)ᵀ * D_K⁻¹ * blockQ Q_i = 0) := by
  intro D_K
  have hprod : ∀ d : F → ℝ,
      (blockZ Z_i)ᵀ * Matrix.blockDiagonal' (fun i : F ↦
        d i • (1 : Matrix {c : C // (i, c) ∈ pat} {c : C // (i, c) ∈ pat} ℝ)) *
        blockQ Q_i = 0 := fun d ↦ by
    rw [blockZ_def, blockQ_def, Matrix.blockDiagonal'_transpose,
      ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul]
    have hzero : (fun i : F ↦
        (Z_i i)ᵀ * (d i • (1 : Matrix {c : C // (i, c) ∈ pat} _ ℝ)) * Q_i i) = 0 :=
      funext fun i ↦ by
        rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
          (transpose_mul_eq_zero_of_orth (hQ i) (hZ i) (hadd i)).1, smul_zero]; rfl
    rw [hzero, Matrix.blockDiagonal'_zero]
  exact ⟨by dsimp only [D_K]; rw [diagEnergyMatrixRow_eq_blockDiagonal']; exact hprod _,
    fun hdiag ↦ by dsimp only [D_K]; rw [diagEnergyMatrixRow_inv_aux hdiag pat]; exact hprod _⟩
end DiagZKZAndNullZKQ

/-! ### 3. Spectral Equivalence, Schur Complement Inverse, Jacobi & Block-SGS Preconditioners -/
section PreconditionersAndSchur
section SpectralAndSchur
variable {m k₁ k₂ : Type*} [Fintype m]
/-- Operator factorization `piB * K * piB = Z * (Zᵀ * K * Z) * Zᵀ` when `piB = Z * Zᵀ`. -/
theorem proj_mul_proj_eq_reduced [Fintype k₁] (K piB : Matrix m m ℝ) (Z : Matrix m k₁ ℝ)
    (hpi : piB = Z * Zᵀ) : piB * K * piB = Z * (Zᵀ * K * Z) * Zᵀ := by
  rw [hpi]; simp only [Matrix.mul_assoc]
/-- Nonzero spectrum equivalence: when `piB = Z * Zᵀ` and `Zᵀ * Z = 1`, `piB * K * piB` and
`Zᵀ * K * Z` share the exact same nonzero real spectrum. -/
theorem mem_spectrum_proj_iff_mem_spectrum_reduced [Fintype k₁] [DecidableEq m] [DecidableEq k₁]
    (K piB : Matrix m m ℝ) (Z : Matrix m k₁ ℝ)
    (hpi : piB = Z * Zᵀ) (hZ : Zᵀ * Z = 1) {μ : ℝ} (hμ : μ ≠ 0) :
    μ ∈ spectrum ℝ (piB * K * piB) ↔ μ ∈ spectrum ℝ (Zᵀ * K * Z) := by
  let A : Matrix m k₁ ℝ := Z * (Zᵀ * K * Z); let B : Matrix k₁ m ℝ := Zᵀ
  have hAB : A * B = piB * K * piB := (proj_mul_proj_eq_reduced K piB Z hpi).symm
  have hBA : B * A = Zᵀ * K * Z := by dsimp only [A, B]; rw [← Matrix.mul_assoc, hZ, Matrix.one_mul]
  have hev := congrArg (Polynomial.eval μ) (Matrix.charpoly_mul_comm' A B)
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, hAB, hBA] at hev
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.mem_spectrum_iff_isRoot_charpoly,
    Polynomial.IsRoot, Polynomial.IsRoot]
  exact ⟨fun h ↦ (mul_eq_zero.mp (by rw [h, mul_zero] at hev; exact hev.symm)).resolve_left
      (pow_ne_zero _ hμ),
    fun h ↦ (mul_eq_zero.mp (by rw [h, mul_zero] at hev; exact hev)).resolve_left
      (pow_ne_zero _ hμ)⟩
/-- `projEnergyOp K B` and `Zᵀ * K * Z` share the same nonzero real spectrum. -/
theorem mem_spectrum_projEnergyOp_iff {n : Type*} [Fintype n] [Fintype k₁] [DecidableEq m]
    [DecidableEq k₁] (K : Matrix m m ℝ) (B : Matrix m n ℝ) {Z : Matrix m k₁ ℝ} (hZ : Zᵀ * Z = 1)
    (hZZ : Z * Zᵀ = orthoProjB B) {μ : ℝ} (hμ : μ ≠ 0) :
    μ ∈ spectrum ℝ (projEnergyOp K B) ↔ μ ∈ spectrum ℝ (Zᵀ * K * Z) := by
  rw [projEnergyOp_def]; exact mem_spectrum_proj_iff_mem_spectrum_reduced K _ Z hZZ.symm hZ hμ
/-- Quadratic-form preservation and SPD inheritance `(Zᵀ * K * Z).PosDef`. -/
theorem reducedEnergyOp_quad_and_posDef [Fintype k₁] [DecidableEq k₁] {K : Matrix m m ℝ}
    (hK : K.PosDef) {Z : Matrix m k₁ ℝ} (hZ : Zᵀ * Z = 1) :
    (∀ u : k₁ → ℝ, (Z *ᵥ u) ⬝ᵥ (K *ᵥ (Z *ᵥ u)) = u ⬝ᵥ ((Zᵀ * K * Z) *ᵥ u)) ∧
      (Zᵀ * K * Z).PosDef :=
  ⟨fun u ↦ by rw [mulVec_dotProduct_eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_assoc],
    posDef_reducedEnergyOp hK ((isUnitaryCols_iff_transpose_mul_self Z).mpr hZ)⟩
/-- `2 × 2` block congruence expansion of `[Z, Q]ᵀ * K * [Z, Q]`. -/
theorem transpose_fromCols_mul_mul_fromCols (K : Matrix m m ℝ) (Z : Matrix m k₁ ℝ)
    (Q : Matrix m k₂ ℝ) :
    let U := Matrix.fromCols Z Q
    Uᵀ * K * U = Matrix.fromBlocks (Zᵀ * K * Z) (Zᵀ * K * Q) (Qᵀ * K * Z) (Qᵀ * K * Q) := by
  intro U; dsimp only [U]
  rw [Matrix.transpose_fromCols, Matrix.fromRows_mul, Matrix.fromRows_mul_fromCols]
variable [Fintype k₁] [Fintype k₂] [DecidableEq m] [DecidableEq k₁] [DecidableEq k₂]
/-- Inverse of orthogonal congruence `([Z, Q]ᵀ * K * [Z, Q])⁻¹ = [Z, Q]ᵀ * K⁻¹ * [Z, Q]`. -/
theorem inv_transpose_orth_mul_mul_orth {K : Matrix m m ℝ} (hK : K.PosDef)
    {Z : Matrix m k₁ ℝ} {Q : Matrix m k₂ ℝ}
    (hU_left : (Matrix.fromCols Z Q)ᵀ * Matrix.fromCols Z Q = 1)
    (hU_right : Matrix.fromCols Z Q * (Matrix.fromCols Z Q)ᵀ = 1) :
    let U := Matrix.fromCols Z Q
    (Uᵀ * K * U)⁻¹ = Uᵀ * K⁻¹ * U ∧
      (Uᵀ * K * U)⁻¹ =
        Matrix.fromBlocks (Zᵀ * K⁻¹ * Z) (Zᵀ * K⁻¹ * Q) (Qᵀ * K⁻¹ * Z) (Qᵀ * K⁻¹ * Q) := by
  intro U
  have hKdet : IsUnit K.det := (Matrix.isUnit_iff_isUnit_det K).mp hK.isUnit
  have hinv : (Uᵀ * K * U)⁻¹ = Uᵀ * K⁻¹ * U := Matrix.inv_eq_right_inv <| calc
    (Uᵀ * K * U) * (Uᵀ * K⁻¹ * U) = Uᵀ * (K * (U * Uᵀ) * K⁻¹) * U := by simp only [Matrix.mul_assoc]
    _ = 1 := by
      rw [hU_right, Matrix.mul_one, Matrix.mul_nonsing_inv K hKdet, Matrix.mul_one, hU_left]
  exact ⟨hinv, hinv.trans (transpose_fromCols_mul_mul_fromCols K⁻¹ Z Q)⟩
/-- **Schur complement inverse formula for `(Zᵀ * K * Z)⁻¹`**:
`(Zᵀ * K * Z)⁻¹ = Zᵀ * K⁻¹ * Z - (Zᵀ * K⁻¹ * Q) * (Qᵀ * K⁻¹ * Q)⁻¹ * (Qᵀ * K⁻¹ * Z)`. -/
theorem inv_reducedEnergyOp_eq_schurComplement {K : Matrix m m ℝ} (hK : K.PosDef)
    {Z : Matrix m k₁ ℝ} {Q : Matrix m k₂ ℝ}
    (hU_left : (Matrix.fromCols Z Q)ᵀ * Matrix.fromCols Z Q = 1)
    (hU_right : Matrix.fromCols Z Q * (Matrix.fromCols Z Q)ᵀ = 1) :
    (Qᵀ * K⁻¹ * Q).PosDef ∧
      (Zᵀ * K * Z)⁻¹ =
        Matrix.genSchurComplement₂₂ (Zᵀ * K⁻¹ * Z) (Zᵀ * K⁻¹ * Q) (Qᵀ * K⁻¹ * Z)
          (Qᵀ * K⁻¹ * Q)⁻¹ ∧
      (Zᵀ * K * Z)⁻¹ =
        Zᵀ * K⁻¹ * Z - (Zᵀ * K⁻¹ * Q) * (Qᵀ * K⁻¹ * Q)⁻¹ * (Qᵀ * K⁻¹ * Z) := by
  let U := Matrix.fromCols Z Q
  have hQQ : Qᵀ * Q = 1 := by
    have h := congrArg Matrix.toBlocks₂₂ (hU_left.trans (Matrix.fromBlocks_one :
      Matrix.fromBlocks (1 : Matrix k₁ k₁ ℝ) 0 0 (1 : Matrix k₂ k₂ ℝ) = 1).symm)
    rw [Matrix.transpose_fromCols, Matrix.fromRows_mul_fromCols] at h
    simpa only [Matrix.toBlocks_fromBlocks₂₂] using h
  have hD_pd : (Qᵀ * K⁻¹ * Q).PosDef := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial]
    using hK.inv.conjTranspose_mul_mul_same (injective_mulVec_of_transpose_mul_eq_one hQQ)
  have hU_inj := injective_mulVec_of_transpose_mul_eq_one hU_left
  have hM_pd : (Uᵀ * K⁻¹ * U).PosDef := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial]
    using hK.inv.conjTranspose_mul_mul_same hU_inj
  have hM_blocks : Uᵀ * K⁻¹ * U =
      Matrix.fromBlocks (Zᵀ * K⁻¹ * Z) (Zᵀ * K⁻¹ * Q) (Qᵀ * K⁻¹ * Z) (Qᵀ * K⁻¹ * Q) :=
    transpose_fromCols_mul_mul_fromCols K⁻¹ Z Q
  have hM_blocks_pd :
      (Matrix.fromBlocks (Zᵀ * K⁻¹ * Z) (Zᵀ * K⁻¹ * Q) (Qᵀ * K⁻¹ * Z) (Qᵀ * K⁻¹ * Q)).PosDef :=
    hM_blocks ▸ hM_pd
  have hS_pd : (Matrix.genSchurComplement₂₂ (Zᵀ * K⁻¹ * Z) (Zᵀ * K⁻¹ * Q)
      (Qᵀ * K⁻¹ * Z) (Qᵀ * K⁻¹ * Q)⁻¹).PosDef := Matrix.PosDef.schurComplement₂₂_posDef hM_blocks_pd
  have hS_unit : IsUnit (Zᵀ * K⁻¹ * Z - (Zᵀ * K⁻¹ * Q) * (Qᵀ * K⁻¹ * Q)⁻¹ * (Qᵀ * K⁻¹ * Z)) := by
    rw [← Matrix.genSchurComplement₂₂_def]; exact hS_pd.isUnit
  have hM_inv : (Matrix.fromBlocks (Zᵀ * K⁻¹ * Z) (Zᵀ * K⁻¹ * Q) (Qᵀ * K⁻¹ * Z)
      (Qᵀ * K⁻¹ * Q))⁻¹ = Uᵀ * K * U := by
    rw [← hM_blocks, ← (inv_transpose_orth_mul_mul_orth hK hU_left hU_right).1]
    have hUKU_pd : (Uᵀ * K * U).PosDef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hK.conjTranspose_mul_mul_same hU_inj
    exact Matrix.inv_eq_right_inv
      (Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hUKU_pd.isUnit))
  let _ : Invertible (Qᵀ * K⁻¹ * Q) := hD_pd.isUnit.invertible
  let _ : Invertible (Zᵀ * K⁻¹ * Z - (Zᵀ * K⁻¹ * Q) * ⅟(Qᵀ * K⁻¹ * Q) * (Qᵀ * K⁻¹ * Z)) := by
    simpa only [invOf_eq_nonsing_inv] using hS_unit.invertible
  let _ : Invertible (Matrix.fromBlocks (Zᵀ * K⁻¹ * Z) (Zᵀ * K⁻¹ * Q)
      (Qᵀ * K⁻¹ * Z) (Qᵀ * K⁻¹ * Q)) := hM_blocks_pd.isUnit.invertible
  have hblk_inv := Matrix.invOf_fromBlocks₂₂_eq
    (Zᵀ * K⁻¹ * Z) (Zᵀ * K⁻¹ * Q) (Qᵀ * K⁻¹ * Z) (Qᵀ * K⁻¹ * Q)
  simp only [invOf_eq_nonsing_inv] at hblk_inv
  rw [hM_inv, transpose_fromCols_mul_mul_fromCols] at hblk_inv
  have h11 := congrArg Matrix.toBlocks₁₁ hblk_inv; simp only [Matrix.toBlocks_fromBlocks₁₁] at h11
  have hinv_eq : (Zᵀ * K * Z)⁻¹ =
      Zᵀ * K⁻¹ * Z - (Zᵀ * K⁻¹ * Q) * (Qᵀ * K⁻¹ * Q)⁻¹ * (Qᵀ * K⁻¹ * Z) := by
    rw [h11]; exact Matrix.inv_eq_right_inv
      (Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hS_unit))
  exact ⟨hD_pd, hinv_eq.trans (Matrix.genSchurComplement₂₂_def _ _ _ _).symm, hinv_eq⟩
end SpectralAndSchur

section JacobiPreconditioner
variable {F C K : Type*} [DecidableEq F] [DecidableEq C]

/-- When `A_ff.PosDef`, `diagEnergyMatrixRow A_ff pat` is symmetric positive definite. -/
theorem posDef_diagEnergyMatrixRow [Finite F] [Finite C] {A_ff : Matrix F F ℝ} (hff : A_ff.PosDef)
    (pat : Finset (F × C)) : (diagEnergyMatrixRow A_ff pat).PosDef := by
  classical
  have _ := Fintype.ofFinite F; have _ := Fintype.ofFinite C
  rw [diagEnergyMatrixRow_eq_blockDiagonal']
  refine blockDiagonal'_posDef fun i ↦ ?_
  have hdi : 0 < A_ff i i := by
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using
      hff.dotProduct_mulVec_pos (x := Pi.single i (1 : ℝ)) fun h0 ↦ by simpa using congrFun h0 i
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_one]
  · rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, star_trivial]
    obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp hx
    exact mul_pos hdi (Finset.sum_pos' (fun c _ ↦ mul_self_nonneg (x c))
      ⟨c₀, Finset.mem_univ c₀, mul_self_pos.mpr hc₀⟩)
variable [Fintype F] [Fintype C]
/-- Blockwise inverse of `diagEnergyMatrixRow A_ff pat` when `∀ i, A_ff i i ≠ 0`. -/
theorem diagEnergyMatrixRow_inv_eq {A_ff : Matrix F F ℝ} (hdiag : ∀ i : F, A_ff i i ≠ 0)
    (pat : Finset (F × C)) :
    (diagEnergyMatrixRow A_ff pat)⁻¹ =
      Matrix.blockDiagonal' fun i : F ↦
        (A_ff i i)⁻¹ • (1 : Matrix {c : C // (i, c) ∈ pat} {c : C // (i, c) ∈ pat} ℝ) :=
  diagEnergyMatrixRow_inv_aux hdiag pat
/-- **Projected Jacobi preconditioner `M₁⁻¹`**: when `A_ff.PosDef` and `Zᵀ * Z = 1`,
`(Zᵀ * M_J * Z)⁻¹ = Zᵀ * M_J⁻¹ * Z = diag((A_ff i i)⁻¹)`. -/
theorem jacobiPrecond_reduced_inv_eq {A_ff : Matrix F F ℝ} (hff : A_ff.PosDef)
    (pat : Finset (F × C)) {zIdx : F → Type*} [∀ i, Fintype (zIdx i)] [∀ i, DecidableEq (zIdx i)]
    {Z_i : ∀ i : F, Matrix {c : C // (i, c) ∈ pat} (zIdx i) ℝ}
    (hZ : ∀ i, (Z_i i)ᵀ * Z_i i = 1) :
    let M_J := diagEnergyMatrixRow A_ff pat; let Z := blockZ Z_i
    (Zᵀ * M_J * Z).PosDef ∧ (Zᵀ * M_J * Z)⁻¹ = Zᵀ * M_J⁻¹ * Z ∧
      Zᵀ * M_J⁻¹ * Z = Matrix.diagonal (fun x : Σ i : F, zIdx i ↦ (A_ff x.1 x.1)⁻¹) := by
  intro M_J Z
  have hdiag : ∀ i : F, A_ff i i ≠ 0 := fun i ↦ (show 0 < A_ff i i by
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using
      hff.dotProduct_mulVec_pos (x := Pi.single i (1 : ℝ)) fun h0 ↦
        by simpa using congrFun h0 i).ne'
  have hZMZ_pd : (Zᵀ * M_J * Z).PosDef := (reducedEnergyOp_quad_and_posDef
    (posDef_diagEnergyMatrixRow hff pat) (transpose_blockZ_mul_blockZ hZ)).2
  have hinv_diag : (Zᵀ * M_J * Z)⁻¹ =
      Matrix.diagonal (fun x : Σ i : F, zIdx i ↦ (A_ff x.1 x.1)⁻¹) := by
    rw [(transpose_blockZ_mul_diagEnergy_mul_blockZ A_ff pat hZ).2.1]
    refine Matrix.inv_eq_right_inv ?_; rw [Matrix.diagonal_mul_diagonal]
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; rw [Matrix.diagonal_apply, Matrix.one_apply]; split_ifs with h
    · rw [mul_inv_cancel₀ (hdiag _)]
    · rfl
  have hZMinvZ : Zᵀ * M_J⁻¹ * Z =
      Matrix.diagonal (fun x : Σ i : F, zIdx i ↦ (A_ff x.1 x.1)⁻¹) := by
    dsimp only [Z, M_J]
    rw [diagEnergyMatrixRow_inv_eq hdiag pat, blockZ_def, Matrix.blockDiagonal'_transpose,
      ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul]
    have hblk : (fun i : F ↦
        (Z_i i)ᵀ * ((A_ff i i)⁻¹ • (1 : Matrix {c : C // (i, c) ∈ pat} _ ℝ)) * Z_i i) =
        fun i : F ↦ (A_ff i i)⁻¹ • (1 : Matrix (zIdx i) (zIdx i) ℝ) := funext fun i ↦ by
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hZ i]
    rw [hblk, blockDiagonal'_smul_one_eq_diagonal (m := zIdx) fun i ↦ (A_ff i i)⁻¹]
  exact ⟨hZMZ_pd, hinv_diag.trans hZMinvZ.symm, hZMinvZ⟩
/-- **Jacobi `Π_B`-commutation**: `(diagEnergyMatrixRow A_ff pat)⁻¹` commutes with
`orthoProjB (rowConstraintMatrix V_c pat)`. -/
theorem orthoProjB_mul_inv_diagEnergyMatrixRow_comm [Fintype K] {A_ff : Matrix F F ℝ}
    (hdiag : ∀ i : F, A_ff i i ≠ 0) (V_c : Matrix C K ℝ) (pat : Finset (F × C)) :
    let M_J := diagEnergyMatrixRow A_ff pat; let piB := orthoProjB (rowConstraintMatrix V_c pat)
    piB * M_J⁻¹ = M_J⁻¹ * piB ∧
      ∀ r : (Σ i : F, {c : C // (i, c) ∈ pat}) → ℝ,
        piB *ᵥ r = r → piB *ᵥ (M_J⁻¹ *ᵥ r) = M_J⁻¹ *ᵥ r := by
  intro M_J piB
  obtain ⟨_, _, Q_i, Z_i, hQ, hZ, hadd, hQR, _⟩ := exists_localConstraintBlock_orthBases V_c pat
  have hcomm : piB * M_J⁻¹ = M_J⁻¹ * piB := by
    dsimp only [piB, M_J]
    rw [← (block_orth_bases_orthoProjB V_c pat hQ hZ hadd hQR).2.2.2.1, blockZ_def,
      Matrix.blockDiagonal'_transpose, ← Matrix.blockDiagonal'_mul,
      diagEnergyMatrixRow_inv_eq hdiag pat, ← Matrix.blockDiagonal'_mul,
      ← Matrix.blockDiagonal'_mul]
    congr 1; funext i; rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul]
  exact ⟨hcomm, fun r hr ↦ by rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec, hr]⟩
omit [Fintype C] in
/-- Column-ordered diagonal of `energyMatrix A_ff pat` commutes with `orthoProjB B`. -/
theorem orthoProjB_mul_inv_diagEnergyMatrixCol_comm [Finite C] [Fintype K] {A_ff : Matrix F F ℝ}
    (hdiag : ∀ i : F, A_ff i i ≠ 0) (V_c : Matrix C K ℝ) (pat : Finset (F × C)) :
    let D_col := Matrix.diagonal (energyMatrix A_ff pat).diag
    let piB := orthoProjB (constraintMatrix V_c pat)
    piB * D_col⁻¹ = D_col⁻¹ * piB ∧
      ∀ r : PatternIdx pat → ℝ, piB *ᵥ r = r → piB *ᵥ (D_col⁻¹ *ᵥ r) = D_col⁻¹ *ᵥ r := by
  have _ := Fintype.ofFinite C
  intro D_col piB
  obtain ⟨_, _, Q_i, Z_i, hQ, hZ, hadd, hQR, _⟩ := exists_localConstraintBlock_orthBases V_c pat
  have hD_col_eq : D_col = (diagEnergyMatrixRow A_ff pat).submatrix
      (rowPartitionEquiv pat) (rowPartitionEquiv pat) := by
    dsimp only [D_col]; ext e₁ e₂
    rw [Matrix.submatrix_apply, diagEnergyMatrixRow_apply, Matrix.diagonal_apply]
    by_cases h : e₁ = e₂
    · subst h; simp [Matrix.diag_apply, energyMatrix_apply]
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h,
        ite_eq_right_iff.mpr fun hc ↦ absurd hc ((rowPartitionEquiv pat).injective.ne h)]
  have hD_col_inv : D_col⁻¹ = (diagEnergyMatrixRow A_ff pat)⁻¹.submatrix
      (rowPartitionEquiv pat) (rowPartitionEquiv pat) := by
    rw [hD_col_eq]; refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.submatrix_mul_equiv _ _ _ (rowPartitionEquiv pat) _,
      Matrix.mul_nonsing_inv _ (by
        rw [isUnit_iff_ne_zero, diagEnergyMatrixRow_eq_blockDiagonal',
          blockDiagonal'_smul_one_eq_diagonal, Matrix.det_diagonal]
        exact Finset.prod_ne_zero_iff.mpr fun x _ ↦ hdiag x.1)]
    ext e₁ e₂; rw [Matrix.submatrix_apply, Matrix.one_apply, Matrix.one_apply]
    by_cases h : e₁ = e₂
    · subst h; simp
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h,
        ite_eq_right_iff.mpr fun hc ↦ absurd hc ((rowPartitionEquiv pat).injective.ne h)]
  have hpi_eq : piB = (orthoProjB (rowConstraintMatrix V_c pat)).submatrix
      (rowPartitionEquiv pat) (rowPartitionEquiv pat) := by
    dsimp only [piB]; rw [← (block_orth_bases_orthoProjB V_c pat hQ hZ hadd hQR).2.2.2.2.2.2.2,
      ← (block_orth_bases_orthoProjB V_c pat hQ hZ hadd hQR).2.2.2.1,
      submatrix_mul_transpose_submatrix]
  have hcomm : piB * D_col⁻¹ = D_col⁻¹ * piB := by
    rw [hpi_eq, hD_col_inv, Matrix.submatrix_mul_equiv _ _ _ (rowPartitionEquiv pat) _,
      Matrix.submatrix_mul_equiv _ _ _ (rowPartitionEquiv pat) _,
      (orthoProjB_mul_inv_diagEnergyMatrixRow_comm hdiag V_c pat).1]
  exact ⟨hcomm, fun r hr ↦ by rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec, hr]⟩
end JacobiPreconditioner

section BlockSGSPreconditioner
variable {F C : Type*} [Fintype F] [DecidableEq F] [DecidableEq C]

/-- Local symmetric Gauss–Seidel preconditioner on column block `c : C`. -/
noncomputable def localSGSPrecond (A_ff : Matrix F F ℝ) (pat : Finset (F × C)) (c : C) :
    Matrix {i : F // (i, c) ∈ pat} {i : F // (i, c) ∈ pat} ℝ :=
  let e := Fintype.equivFin {i : F // (i, c) ∈ pat}
  ((localEnergyBlock A_ff pat c).submatrix e.symm e.symm).symmGaussSeidelPrecond.submatrix e e
/-- Definitional expansion of `Papers.«arxiv-2208.02995».localSGSPrecond`. -/
theorem localSGSPrecond_def (A_ff : Matrix F F ℝ) (pat : Finset (F × C)) (c : C) :
    localSGSPrecond A_ff pat c =
      let e := Fintype.equivFin {i : F // (i, c) ∈ pat}
      ((localEnergyBlock A_ff pat c).submatrix e.symm e.symm).symmGaussSeidelPrecond.submatrix
        e e := rfl
/-- Columnwise block-diagonal symmetric Gauss–Seidel preconditioner `M_SGS⁻¹`. -/
noncomputable def colSGSPrecond (A_ff : Matrix F F ℝ) (pat : Finset (F × C)) :
    Matrix (PatternIdx pat) (PatternIdx pat) ℝ :=
  (Matrix.blockDiagonal' (localSGSPrecond A_ff pat)).submatrix
    (colPartitionEquiv pat) (colPartitionEquiv pat)
/-- Definitional expansion of `Papers.«arxiv-2208.02995».colSGSPrecond`. -/
theorem colSGSPrecond_def (A_ff : Matrix F F ℝ) (pat : Finset (F × C)) :
    colSGSPrecond A_ff pat = (Matrix.blockDiagonal' (localSGSPrecond A_ff pat)).submatrix
      (colPartitionEquiv pat) (colPartitionEquiv pat) := rfl
/-- Under `colPartitionEquiv pat`, `colSGSPrecond` is block-diagonal. -/
theorem colSGSPrecond_submatrix_colPartitionEquiv (A_ff : Matrix F F ℝ) (pat : Finset (F × C)) :
    (colSGSPrecond A_ff pat).submatrix (colPartitionEquiv pat).symm (colPartitionEquiv pat).symm =
      Matrix.blockDiagonal' (localSGSPrecond A_ff pat) := by
  rw [colSGSPrecond_def, Matrix.submatrix_submatrix]; ext ⟨c₁, i₁⟩ ⟨c₂, i₂⟩; simp
/-- Rowwise reindexed symmetric Gauss–Seidel preconditioner `rowSGSPrecond A_ff pat`. -/
noncomputable def rowSGSPrecond (A_ff : Matrix F F ℝ) (pat : Finset (F × C)) :
    Matrix (Σ i : F, {c : C // (i, c) ∈ pat}) (Σ i : F, {c : C // (i, c) ∈ pat}) ℝ :=
  (colSGSPrecond A_ff pat).submatrix (rowPartitionEquiv pat).symm (rowPartitionEquiv pat).symm
/-- Definitional expansion of `Papers.«arxiv-2208.02995».rowSGSPrecond`. -/
theorem rowSGSPrecond_def (A_ff : Matrix F F ℝ) (pat : Finset (F × C)) :
    rowSGSPrecond A_ff pat = (colSGSPrecond A_ff pat).submatrix
      (rowPartitionEquiv pat).symm (rowPartitionEquiv pat).symm := rfl
/-- **Block-diagonal SGS decoupling**: `colSGSPrecond A_ff pat *ᵥ w` acts independently on each
coarse column block `c : C`. -/
theorem colSGSPrecond_mulVec_apply (A_ff : Matrix F F ℝ) (pat : Finset (F × C))
    (w : PatternIdx pat → ℝ) (i : F) (c : C) (hic : (i, c) ∈ pat) :
    (colSGSPrecond A_ff pat *ᵥ w) ⟨(i, c), hic⟩ =
      (localSGSPrecond A_ff pat c *ᵥ fun j : {j : F // (j, c) ∈ pat} ↦ w ⟨(j.1, c), j.2⟩)
        ⟨i, hic⟩ := by
  rw [colSGSPrecond_def, Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
  have hzero : ∀ e ∈ (Finset.univ : Finset (PatternIdx pat)), e ∉ colFiber pat c →
      (Matrix.blockDiagonal' (localSGSPrecond A_ff pat)).submatrix
        (colPartitionEquiv pat) (colPartitionEquiv pat) ⟨(i, c), hic⟩ e * w e = 0 := fun e _ he ↦ by
    rw [mem_colFiber_iff] at he
    rw [Matrix.submatrix_apply, colPartitionEquiv_apply, colPartitionEquiv_apply,
      Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm he), zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ (colFiber pat c)) hzero]
  refine Finset.sum_bij (fun e he ↦ ⟨e.1.1, (mem_colFiber_iff.mp he) ▸ e.2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun e₁ he₁ e₂ he₂ h ↦ ?_) (fun j _ ↦ ?_) (fun e he ↦ ?_)
  · rw [mem_colFiber_iff] at he₁ he₂
    exact Subtype.ext (Prod.ext (congrArg Subtype.val h) (he₁.trans he₂.symm))
  · exact ⟨⟨(j.1, c), j.2⟩, mem_colFiber_iff.mpr rfl, rfl⟩
  · rw [mem_colFiber_iff] at he; have hc : e.1.2 = c := he
    rcases e with ⟨⟨a, b⟩, hab⟩; dsimp only at hc; subst hc
    simp [Matrix.submatrix_apply, Matrix.blockDiagonal'_apply_eq]
/-- Symmetry of `localSGSPrecond A_ff pat c` when `A_ff.IsSymm`. -/
theorem isSymm_localSGSPrecond {A_ff : Matrix F F ℝ} (hff : A_ff.IsSymm)
    (pat : Finset (F × C)) (c : C) : (localSGSPrecond A_ff pat c).IsSymm := by
  rw [localSGSPrecond_def]
  have hsgs := Matrix.isSymm_symmGaussSeidelPrecond
    (A := (localEnergyBlock A_ff pat c).submatrix
      (Fintype.equivFin {i : F // (i, c) ∈ pat}).symm
      (Fintype.equivFin {i : F // (i, c) ∈ pat}).symm)
    (by ext i j; exact congrFun (congrFun hff.eq _) _)
  ext i j; exact congrFun (congrFun hsgs.eq _) _
/-- Symmetry of `colSGSPrecond A_ff pat` and `rowSGSPrecond A_ff pat` when `A_ff.IsSymm`. -/
theorem isSymm_colSGSPrecond_and_rowSGSPrecond {A_ff : Matrix F F ℝ} (hff : A_ff.IsSymm)
    (pat : Finset (F × C)) :
    (colSGSPrecond A_ff pat).IsSymm ∧ (rowSGSPrecond A_ff pat).IsSymm := by
  have hblk := blockDiagonal'_isSymm (isSymm_localSGSPrecond hff pat)
  have hcol : (colSGSPrecond A_ff pat).IsSymm := by
    ext e₁ e₂; exact congrFun (congrFun hblk.eq _) _
  exact ⟨hcol, by ext x y; exact congrFun (congrFun hcol.eq _) _⟩
/-- Positive definiteness of `colSGSPrecond A_ff pat` when `A_ff.PosDef`. -/
theorem posDef_colSGSPrecond [Finite C] {A_ff : Matrix F F ℝ} (hff : A_ff.PosDef)
    (pat : Finset (F × C)) : (colSGSPrecond A_ff pat).PosDef := by
  classical
  have _ := Fintype.ofFinite C
  rw [← posDef_submatrix_equiv (colPartitionEquiv pat).symm,
    colSGSPrecond_submatrix_colPartitionEquiv]
  refine blockDiagonal'_posDef fun c ↦ ?_
  rw [localSGSPrecond_def, posDef_submatrix_equiv]
  exact Matrix.posDef_symmGaussSeidelPrecond
    ((hff.submatrix Subtype.val_injective).submatrix (Fintype.equivFin _).symm.injective)
/-- Positive definiteness of `rowSGSPrecond A_ff pat` when `A_ff.PosDef`. -/
theorem posDef_rowSGSPrecond [Finite C] {A_ff : Matrix F F ℝ} (hff : A_ff.PosDef)
    (pat : Finset (F × C)) : (rowSGSPrecond A_ff pat).PosDef :=
  (posDef_colSGSPrecond hff pat).submatrix (rowPartitionEquiv pat).symm.injective
/-- **Exact Schur complement formula for `(Zᵀ * M_SGS * Z)⁻¹`** in terms of `M_SGS_inv`. -/
theorem sgs_exact_schur_eq {m k₁ k₂ : Type*} [Fintype m] [Fintype k₁] [Fintype k₂]
    [DecidableEq m] [DecidableEq k₁] [DecidableEq k₂] {M_SGS_inv : Matrix m m ℝ}
    (hM : M_SGS_inv.PosDef) {Z : Matrix m k₁ ℝ} {Q : Matrix m k₂ ℝ}
    (hU_left : (Matrix.fromCols Z Q)ᵀ * Matrix.fromCols Z Q = 1)
    (hU_right : Matrix.fromCols Z Q * (Matrix.fromCols Z Q)ᵀ = 1) :
    let M_SGS := M_SGS_inv⁻¹
    (Zᵀ * M_SGS * Z)⁻¹ =
      Zᵀ * M_SGS_inv * Z -
        (Zᵀ * M_SGS_inv * Q) * (Qᵀ * M_SGS_inv * Q)⁻¹ * (Qᵀ * M_SGS_inv * Z) := by
  intro M_SGS
  have hMinv_inv : M_SGS_inv⁻¹⁻¹ = M_SGS_inv := Matrix.inv_eq_right_inv
    (Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit))
  have hsch := (inv_reducedEnergyOp_eq_schurComplement hM.inv hU_left hU_right).2.2
  dsimp only [M_SGS]; rwa [hMinv_inv] at hsch
/-- **Simplified projected SGS preconditioner**: `M₂⁻¹ := Zᵀ * M_SGS_inv * Z` is symmetric and
positive definite whenever `M_SGS_inv.PosDef` and `Zᵀ * Z = 1`. -/
theorem posDef_projectedSGS {m k₁ : Type*} [Fintype m] [Finite k₁] [DecidableEq k₁]
    {M_SGS_inv : Matrix m m ℝ} (hM : M_SGS_inv.PosDef) {Z : Matrix m k₁ ℝ} (hZ : Zᵀ * Z = 1) :
    (Zᵀ * M_SGS_inv * Z).IsSymm ∧ (Zᵀ * M_SGS_inv * Z).PosDef := by
  have _ := Fintype.ofFinite k₁; have hpd := (reducedEnergyOp_quad_and_posDef hM hZ).2
  exact ⟨hpd.isHermitian.isSymm, hpd⟩
/-- Full-space operator relation `piB * M_SGS_inv * piB = Z * (Zᵀ * M_SGS_inv * Z) * Zᵀ`. -/
theorem orthoProjB_mul_sgs_mul_orthoProjB {m k₁ : Type*} [Fintype m] [Fintype k₁]
    (M_SGS_inv piB : Matrix m m ℝ) (Z : Matrix m k₁ ℝ) (hpi : piB = Z * Zᵀ) :
    piB * M_SGS_inv * piB = Z * (Zᵀ * M_SGS_inv * Z) * Zᵀ :=
  proj_mul_proj_eq_reduced M_SGS_inv piB Z hpi
end BlockSGSPreconditioner
end PreconditionersAndSchur

/-! ### 4. Counterexample for Erratum 4 -/
section ErratumFourWitness
/-- **Counterexample to `\ker(B)` vs `\ker(Bᵀ)` for `Z`**: exhibits a full-column-rank `2 × 1`
matrix `B` with `ker B = ⊥` and nontrivial orthogonal complement `ker Bᵀ`, and a `2 × 2` nilpotent
matrix `B` with a nonzero vector in `range B ∩ ker B`. -/
theorem erratum_Z_ker_B_vs_ker_BT :
    (∃ (B : Matrix (Fin 2) (Fin 1) ℝ) (z : Fin 2 → ℝ),
      LinearMap.ker B.mulVecLin = ⊥ ∧ z ≠ 0 ∧ z ∈ LinearMap.ker Bᵀ.mulVecLin ∧
        ∀ u : Fin 1 → ℝ, (B *ᵥ u) ⬝ᵥ z = 0) ∧
    (∃ (B : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ),
      v ∈ LinearMap.range B.mulVecLin ∧ v ∈ LinearMap.ker B.mulVecLin ∧ v ⬝ᵥ v ≠ 0) := by
  refine ⟨⟨Matrix.of ![![1], ![0]], ![0, 1], ?_, ?_, ?_, ?_⟩,
    ⟨Matrix.of ![![0, 1], ![0, 0]], ![1, 0], ?_, ?_, ?_⟩⟩
  · ext x; simp only [LinearMap.mem_ker, Submodule.mem_bot, Matrix.mulVecLin_apply]
    refine ⟨fun hx ↦ funext fun j ↦ ?_, fun hx ↦ by rw [hx, Matrix.mulVec_zero]⟩
    fin_cases j; simpa [Matrix.mulVec, dotProduct] using congrFun hx 0
  · intro h0; have h1 := congrFun h0 1; norm_num at h1
  · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    ext j; fin_cases j; simp [Matrix.mulVec, dotProduct]
  · intro u; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · refine ⟨![0, 1], ?_⟩; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [dotProduct, Fin.sum_univ_two]
end ErratumFourWitness
end Papers.arxiv_2208_02995

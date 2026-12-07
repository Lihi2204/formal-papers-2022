module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlo Janna, Andrea Franceschini,
   Jacob B. Schroder, and Luke Olson, "Parallel Energy-Minimization Prolongation for Algebraic
   Multigrid", arXiv:2208.02995v1, https://arxiv.org/abs/2208.02995v1 (SIAM J. Sci. Comput.,
   2023-09-26, DOI: https://doi.org/10.1137/22m1513794). Original paper copyright (c) 2022-2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.SchurMultigrid
public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix

import TauCeti.Analysis.InnerProductSpace.CourantFischer

/-!
# Introduction to Classical, Ideal, and Optimal Algebraic Multigrid Interpolation

Formalization of Section 2 of Carlo Janna, Andrea Franceschini, Jacob B.
Schroder, and Luke Olson, *Parallel Energy-Minimization Prolongation for Algebraic Multigrid*
(`arXiv:2208.02995v1`):

1. **C-F partition and block matrix**: F-first, C-second block matrices `cfBlockMatrix`, symmetry
   and positive-definiteness of the principal blocks, and direct equivalence bridging via
   `Equiv.sumComm F C` to `PaperLib.NumericalAnalysis.LinearAlgebra.SchurMultigrid`.
2. **Classical and ideal prolongation**: block-row prolongation `prolongation W = fromRows W 1`,
   ideal weight `idealWeight A_ff A_fc = -(A_ff⁻¹ * A_fc)`, ideal prolongation
   `idealProlongationFC`, coarse Schur complement `coarseSchur`, annihilation of F-rows in
   `A * P_id`, Galerkin coarse Schur-complement identity and SPD preservation, exact block
   completion of the square for `(prolongation W)ᵀ * A * prolongation W` yielding unconstrained
   trace `IsLeast` attainment and strict uniqueness of `idealWeight A_ff A_fc`, and the two-grid
   F-relaxation / A-harmonic extension identities with `S_F = [I, 0]` and `R_C = [0, I]`.
3. **Optimal interpolation via generalized eigenmodes**: via `M_tilde^{-1/2}`, ascending
   generalized eigenvalues `genEigenvalue` and `M_tilde`-orthonormal generalized eigenvectors
   `genEigenvector` of `A x = λ M_tilde x` for real SPD `A, M_tilde`, together with the Courant–
   Fischer minimax optimal subspace theorem in both the `M_tilde`-orthogonal and `A`-orthogonal
   settings (and the two-grid approximation constant `1 / μ_{n_c}`).
4. **Non-vacuity witness**: concrete 4-node 1D Dirichlet Laplacian SPD matrix on `Fin 2 ⊕ Fin 2`
   verifying `PosDef`, `A ≠ 1`, `A_fc ≠ 0`, explicit ideal prolongation, zero F-row energy, Schur
   complement `[4/3, -1/3; -1/3, 4/3]`, and strict trace optimality against `W = 0`.

## Main declarations

- **C-F partition & bridge**: `Papers.«arxiv-2208.02995».cfBlockMatrix` (with `_def`, `_apply*`,
  `_toBlocks*`), `Papers.«arxiv-2208.02995».isSymm_cfBlockMatrix`,
  `Papers.«arxiv-2208.02995».isSymm_cfBlockMatrix_iff`,
  `Papers.«arxiv-2208.02995».eq_cfBlockMatrix_of_isSymm`,
  `Papers.«arxiv-2208.02995».cfBlockMatrix_submatrix_sumComm`,
  `Papers.«arxiv-2208.02995».fromBlocks_submatrix_sumComm`,
  `Papers.«arxiv-2208.02995».cfBlockMatrix_posDef_iff_swap`,
  `Papers.«arxiv-2208.02995».posDef_toBlocks₁₁_fc`,
  `Papers.«arxiv-2208.02995».posDef_toBlocks₂₂_fc`,
  `Papers.«arxiv-2208.02995».eq_cfBlockMatrix_of_posDef`,
  `Papers.«arxiv-2208.02995».posDef_ff_of_cfBlockMatrix`,
  `Papers.«arxiv-2208.02995».posDef_cc_of_cfBlockMatrix`.
- **Classical & ideal prolongation**: `Papers.«arxiv-2208.02995».prolongation` (with `_def`,
  `_apply_*`, `_mulVec*`), `Papers.«arxiv-2208.02995».prolongation_mulVec_injective`,
  `Papers.«arxiv-2208.02995».prolongation_submatrix_sumComm`,
  `Papers.«arxiv-2208.02995».idealWeight`, `Papers.«arxiv-2208.02995».idealProlongationFC`,
  `Papers.«arxiv-2208.02995».idealProlongationFC_submatrix_sumComm`,
  `Papers.«arxiv-2208.02995».idealProlongation_submatrix_sumComm`,
  `Papers.«arxiv-2208.02995».coarseSchur` (with `_def`, `_eq_sub`),
  `Papers.«arxiv-2208.02995».mul_idealProlongationFC`,
  `Papers.«arxiv-2208.02995».mul_idealProlongationFC_apply_inl`,
  `Papers.«arxiv-2208.02995».idealProlongationFC_transpose_mul`,
  `Papers.«arxiv-2208.02995».coarseSchur_posDef`.
- **Galerkin SPD, trace optimality, and F-relaxation**:
  `Papers.«arxiv-2208.02995».galerkinCoarse_prolongation_posDef`,
  `Papers.«arxiv-2208.02995».galerkinCoarse_prolongation_eq_coarseSchur_add`,
  `Papers.«arxiv-2208.02995».trace_galerkinCoarse_prolongation_eq`,
  `Papers.«arxiv-2208.02995».trace_transpose_mul_mul_nonneg`,
  `Papers.«arxiv-2208.02995».trace_transpose_mul_mul_eq_zero_iff`,
  `Papers.«arxiv-2208.02995».trace_coarseSchur_le_trace_galerkinCoarse`,
  `Papers.«arxiv-2208.02995».trace_galerkinCoarse_eq_trace_coarseSchur_iff`,
  `Papers.«arxiv-2208.02995».isLeast_trace_galerkinCoarse`,
  `Papers.«arxiv-2208.02995».isLeast_trace_galerkinCoarse_coarseSchur`,
  `Papers.«arxiv-2208.02995».fineRestriction`, `Papers.«arxiv-2208.02995».coarseRestriction`,
  `Papers.«arxiv-2208.02995».one_sub_fRelaxation_eq`,
  `Papers.«arxiv-2208.02995».amgErrorPropagation_ideal_mul_one_sub_fRelaxation`,
  `Papers.«arxiv-2208.02995».twoGrid_ideal_fRelaxation_eq_zero`,
  `Papers.«arxiv-2208.02995».falgoutVassilevski_twoGrid_ideal_optimal`,
  `Papers.«arxiv-2208.02995».falgoutVassilevski_twoGrid_ideal_optimal_scalar`.
- **Optimal generalized-eigenmode interpolation**: `Papers.«arxiv-2208.02995».symmTransformed`,
  `Papers.«arxiv-2208.02995».symmTransformed_isSymm`,
  `Papers.«arxiv-2208.02995».symmTransformed_posDef`, `Papers.«arxiv-2208.02995».genEigenvalue`,
  `Papers.«arxiv-2208.02995».genEigenvalue_monotone`, `Papers.«arxiv-2208.02995».genEigenvalue_pos`,
  `Papers.«arxiv-2208.02995».genEigenvector`, `Papers.«arxiv-2208.02995».mulVec_genEigenvector`,
  `Papers.«arxiv-2208.02995».genEigenvector_orthonormal`,
  `Papers.«arxiv-2208.02995».genEigenvector_aOrthogonal`,
  `Papers.«arxiv-2208.02995».genEigenvector_ne_zero`,
  `Papers.«arxiv-2208.02995».optimalProlongation`,
  `Papers.«arxiv-2208.02995».range_optimalProlongation_mulVecLin`,
  `Papers.«arxiv-2208.02995».optimalProlongation_mulVec_injective`,
  `Papers.«arxiv-2208.02995».exists_mOrthogonal_rayleigh_le`,
  `Papers.«arxiv-2208.02995».exists_aOrthogonal_rayleigh_le`,
  `Papers.«arxiv-2208.02995».optimalProlongation_mOrthogonal_rayleigh_ge`,
  `Papers.«arxiv-2208.02995».optimalProlongation_aOrthogonal_rayleigh_ge`,
  `Papers.«arxiv-2208.02995».twoGrid_approx_le_of_range_eq`,
  `Papers.«arxiv-2208.02995».optimalProlongation_twoGrid_approx_le`,
  `Papers.«arxiv-2208.02995».exists_twoGrid_approx_ge`.
- **Witness**: `Papers.«arxiv-2208.02995».exists_classicalAMG_dirichletLaplacian_witness`.

## Source correspondence

- `AMG_General.tex`, Section 2:
  - Eq. (2.1): `Papers.«arxiv-2208.02995».cfBlockMatrix`,
    `Papers.«arxiv-2208.02995».isSymm_cfBlockMatrix`,
    `Papers.«arxiv-2208.02995».eq_cfBlockMatrix_of_posDef`,
    `Papers.«arxiv-2208.02995».posDef_ff_of_cfBlockMatrix`,
    `Papers.«arxiv-2208.02995».posDef_cc_of_cfBlockMatrix`.
  - Eq. (2.2) and `P_id`: `Papers.«arxiv-2208.02995».prolongation`,
    `Papers.«arxiv-2208.02995».idealWeight`, `Papers.«arxiv-2208.02995».idealProlongationFC`,
    `Papers.«arxiv-2208.02995».coarseSchur`, `Papers.«arxiv-2208.02995».mul_idealProlongationFC`,
    `Papers.«arxiv-2208.02995».idealProlongationFC_transpose_mul`,
    `Papers.«arxiv-2208.02995».isLeast_trace_galerkinCoarse`,
    `Papers.«arxiv-2208.02995».one_sub_fRelaxation_eq`,
    `Papers.«arxiv-2208.02995».twoGrid_ideal_fRelaxation_eq_zero`,
    `Papers.«arxiv-2208.02995».falgoutVassilevski_twoGrid_ideal_optimal`,
    `Papers.«arxiv-2208.02995».falgoutVassilevski_twoGrid_ideal_optimal_scalar`.
  - Eq. (2.4): `Papers.«arxiv-2208.02995».genEigenvalue`,
    `Papers.«arxiv-2208.02995».genEigenvector`, `Papers.«arxiv-2208.02995».optimalProlongation`,
    `Papers.«arxiv-2208.02995».exists_mOrthogonal_rayleigh_le`,
    `Papers.«arxiv-2208.02995».exists_aOrthogonal_rayleigh_le`,
    `Papers.«arxiv-2208.02995».optimalProlongation_mOrthogonal_rayleigh_ge`,
    `Papers.«arxiv-2208.02995».optimalProlongation_aOrthogonal_rayleigh_ge`,
    `Papers.«arxiv-2208.02995».twoGrid_approx_le_of_range_eq`,
    `Papers.«arxiv-2208.02995».optimalProlongation_twoGrid_approx_le`,
    `Papers.«arxiv-2208.02995».exists_twoGrid_approx_ge`.
-/

public section

namespace Papers.arxiv_2208_02995

open Matrix
open scoped InnerProductSpace

private lemma mulVec_dotProduct_eq {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℝ) (x : n → ℝ) (y : m → ℝ) :
    (B *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Bᵀ *ᵥ y) := by
  rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec]

/-! ### 1. C-F Partition and Block Matrix -/

section CFPartition

variable {F C R : Type*}

/-- C-F partitioned block matrix `fromBlocks A_ff A_fc A_fcᵀ A_cc` on `(F ⊕ C) × (F ⊕ C)`,
ordering fine unknowns `F` before coarse unknowns `C`. -/
@[expose] def cfBlockMatrix (A_ff : Matrix F F R) (A_fc : Matrix F C R) (A_cc : Matrix C C R) :
    Matrix (F ⊕ C) (F ⊕ C) R :=
  Matrix.fromBlocks A_ff A_fc A_fcᵀ A_cc

/-- Definitional formula for `Papers.«arxiv-2208.02995».cfBlockMatrix`. -/
theorem cfBlockMatrix_def (A_ff : Matrix F F R) (A_fc : Matrix F C R) (A_cc : Matrix C C R) :
    cfBlockMatrix A_ff A_fc A_cc = Matrix.fromBlocks A_ff A_fc A_fcᵀ A_cc := by rfl

section CFBlockSimp

variable (A_ff : Matrix F F R) (A_fc : Matrix F C R) (A_cc : Matrix C C R)

@[simp, grind =]
theorem cfBlockMatrix_apply₁₁ (i j : F) :
    cfBlockMatrix A_ff A_fc A_cc (Sum.inl i) (Sum.inl j) = A_ff i j := by rfl

@[simp, grind =]
theorem cfBlockMatrix_apply₁₂ (i : F) (j : C) :
    cfBlockMatrix A_ff A_fc A_cc (Sum.inl i) (Sum.inr j) = A_fc i j := by rfl

@[simp, grind =]
theorem cfBlockMatrix_apply₂₁ (i : C) (j : F) :
    cfBlockMatrix A_ff A_fc A_cc (Sum.inr i) (Sum.inl j) = A_fc j i := by rfl

@[simp, grind =]
theorem cfBlockMatrix_apply₂₂ (i j : C) :
    cfBlockMatrix A_ff A_fc A_cc (Sum.inr i) (Sum.inr j) = A_cc i j := by rfl

@[simp, grind =]
theorem cfBlockMatrix_toBlocks₁₁ : (cfBlockMatrix A_ff A_fc A_cc).toBlocks₁₁ = A_ff := by rfl

@[simp, grind =]
theorem cfBlockMatrix_toBlocks₁₂ : (cfBlockMatrix A_ff A_fc A_cc).toBlocks₁₂ = A_fc := by rfl

@[simp, grind =]
theorem cfBlockMatrix_toBlocks₂₁ : (cfBlockMatrix A_ff A_fc A_cc).toBlocks₂₁ = A_fcᵀ := by rfl

@[simp, grind =]
theorem cfBlockMatrix_toBlocks₂₂ : (cfBlockMatrix A_ff A_fc A_cc).toBlocks₂₂ = A_cc := by rfl

end CFBlockSimp

/-- If `A_ff` and `A_cc` are symmetric, then `cfBlockMatrix A_ff A_fc A_cc` is symmetric. -/
theorem isSymm_cfBlockMatrix {A_ff : Matrix F F R} (A_fc : Matrix F C R) {A_cc : Matrix C C R}
    (hff : A_ff.IsSymm) (hcc : A_cc.IsSymm) : (cfBlockMatrix A_ff A_fc A_cc).IsSymm := by
  rw [cfBlockMatrix_def, Matrix.IsSymm, Matrix.fromBlocks_transpose, hff.eq, hcc.eq,
    Matrix.transpose_transpose]

/-- `cfBlockMatrix A_ff A_fc A_cc` is symmetric if and only if both `A_ff` and `A_cc` are
symmetric. -/
theorem isSymm_cfBlockMatrix_iff (A_ff : Matrix F F R) (A_fc : Matrix F C R)
    (A_cc : Matrix C C R) :
    (cfBlockMatrix A_ff A_fc A_cc).IsSymm ↔ A_ff.IsSymm ∧ A_cc.IsSymm := by
  refine ⟨fun h ↦ ?_, fun ⟨hff, hcc⟩ ↦ isSymm_cfBlockMatrix A_fc hff hcc⟩
  have htr := (Matrix.fromBlocks_transpose A_ff A_fc A_fcᵀ A_cc).symm.trans h.eq
  exact ⟨congrArg Matrix.toBlocks₁₁ htr, congrArg Matrix.toBlocks₂₂ htr⟩

/-- Any symmetric block matrix on `F ⊕ C` coincides with `cfBlockMatrix` of its blocks. -/
theorem eq_cfBlockMatrix_of_isSymm {A : Matrix (F ⊕ C) (F ⊕ C) R} (hA : A.IsSymm) :
    A = cfBlockMatrix A.toBlocks₁₁ A.toBlocks₁₂ A.toBlocks₂₂ := by
  have h21 : A.toBlocks₂₁ = A.toBlocks₁₂ᵀ := by
    have htr := (Matrix.fromBlocks_transpose A.toBlocks₁₁ A.toBlocks₁₂ A.toBlocks₂₁
      A.toBlocks₂₂).symm.trans (by simpa only [Matrix.fromBlocks_toBlocks] using hA.eq)
    exact (congrArg Matrix.toBlocks₂₁ htr).symm
  rw [cfBlockMatrix_def, ← h21, Matrix.fromBlocks_toBlocks]

/-- Reindexing `cfBlockMatrix A_ff A_fc A_cc` by `Equiv.sumComm C F` produces the `C ⊕ F`-ordered
block matrix `fromBlocks A_cc A_fcᵀ A_fc A_ff`. -/
theorem cfBlockMatrix_submatrix_sumComm (A_ff : Matrix F F R) (A_fc : Matrix F C R)
    (A_cc : Matrix C C R) :
    (cfBlockMatrix A_ff A_fc A_cc).submatrix (Equiv.sumComm C F) (Equiv.sumComm C F) =
      Matrix.fromBlocks A_cc A_fcᵀ A_fc A_ff := by
  rw [cfBlockMatrix_def, Equiv.sumComm_apply, Matrix.fromBlocks_submatrix_sum_swap_sum_swap]

/-- Reindexing `fromBlocks A_cc A_fcᵀ A_fc A_ff` by `Equiv.sumComm F C` recovers
`cfBlockMatrix A_ff A_fc A_cc`. -/
theorem fromBlocks_submatrix_sumComm (A_ff : Matrix F F R) (A_fc : Matrix F C R)
    (A_cc : Matrix C C R) :
    (Matrix.fromBlocks A_cc A_fcᵀ A_fc A_ff).submatrix (Equiv.sumComm F C) (Equiv.sumComm F C) =
      cfBlockMatrix A_ff A_fc A_cc := by
  rw [cfBlockMatrix_def, Equiv.sumComm_apply, Matrix.fromBlocks_submatrix_sum_swap_sum_swap]

end CFPartition

section CFPartitionPosDef

variable {F C : Type*}

/-- Positive definiteness of `cfBlockMatrix A_ff A_fc A_cc` is equivalent to positive definiteness
of the `C ⊕ F`-ordered block matrix `fromBlocks A_cc A_fcᵀ A_fc A_ff`. -/
theorem cfBlockMatrix_posDef_iff_swap {A_ff : Matrix F F ℝ} {A_fc : Matrix F C ℝ}
    {A_cc : Matrix C C ℝ} :
    (cfBlockMatrix A_ff A_fc A_cc).PosDef ↔ (Matrix.fromBlocks A_cc A_fcᵀ A_fc A_ff).PosDef :=
  ⟨fun h ↦ cfBlockMatrix_submatrix_sumComm A_ff A_fc A_cc ▸
      h.submatrix (Equiv.sumComm C F).injective,
    fun h ↦ fromBlocks_submatrix_sumComm A_ff A_fc A_cc ▸
      h.submatrix (Equiv.sumComm F C).injective⟩

/-- Top-left fine block of a positive-definite matrix on `F ⊕ C` is positive definite. -/
theorem posDef_toBlocks₁₁_fc {A : Matrix (F ⊕ C) (F ⊕ C) ℝ} (hA : A.PosDef) :
    A.toBlocks₁₁.PosDef := Matrix.PosDef.toBlocks₁₁ hA

/-- Bottom-right coarse block of a positive-definite matrix on `F ⊕ C` is positive definite. -/
theorem posDef_toBlocks₂₂_fc {A : Matrix (F ⊕ C) (F ⊕ C) ℝ} (hA : A.PosDef) :
    A.toBlocks₂₂.PosDef := Matrix.PosDef.toBlocks₂₂ hA

/-- Any real positive-definite matrix on `F ⊕ C` equals `cfBlockMatrix` of its blocks. -/
theorem eq_cfBlockMatrix_of_posDef {A : Matrix (F ⊕ C) (F ⊕ C) ℝ} (hA : A.PosDef) :
    A = cfBlockMatrix A.toBlocks₁₁ A.toBlocks₁₂ A.toBlocks₂₂ :=
  eq_cfBlockMatrix_of_isSymm hA.isHermitian.isSymm

/-- If `cfBlockMatrix A_ff A_fc A_cc` is positive definite, then `A_ff` is positive definite. -/
theorem posDef_ff_of_cfBlockMatrix {A_ff : Matrix F F ℝ} {A_fc : Matrix F C ℝ}
    {A_cc : Matrix C C ℝ} (hA : (cfBlockMatrix A_ff A_fc A_cc).PosDef) : A_ff.PosDef :=
  Matrix.PosDef.toBlocks₁₁ hA

/-- If `cfBlockMatrix A_ff A_fc A_cc` is positive definite, then `A_cc` is positive definite. -/
theorem posDef_cc_of_cfBlockMatrix {A_ff : Matrix F F ℝ} {A_fc : Matrix F C ℝ}
    {A_cc : Matrix C C ℝ} (hA : (cfBlockMatrix A_ff A_fc A_cc).PosDef) : A_cc.PosDef :=
  Matrix.PosDef.toBlocks₂₂ hA

end CFPartitionPosDef

/-! ### 2. Classical and Ideal Prolongation -/

section ClassicalAndIdealProlongation

variable {F C R : Type*}

section ProlongationDef

variable [DecidableEq C] [Zero R] [One R] (W : Matrix F C R)

/-- Classical AMG prolongation matrix `fromRows W 1 : Matrix (F ⊕ C) C R` with interpolation
weights `W` on fine nodes `F` and identity injection on coarse nodes `C`. -/
def prolongation : Matrix (F ⊕ C) C R := Matrix.fromRows W (1 : Matrix C C R)

/-- Definitional formula for `Papers.«arxiv-2208.02995».prolongation`. -/
theorem prolongation_def : prolongation W = Matrix.fromRows W (1 : Matrix C C R) := by rfl

@[simp, grind =]
theorem prolongation_apply_inl (f : F) (c : C) : prolongation W (Sum.inl f) c = W f c := by rfl

@[simp, grind =]
theorem prolongation_apply_inr (c c' : C) :
    prolongation W (Sum.inr c) c' = (1 : Matrix C C R) c c' := by rfl

/-- Reindexing `prolongation W` by `Equiv.sumComm C F` produces `fromRows 1 W` in `C ⊕ F`
ordering. -/
theorem prolongation_submatrix_sumComm :
    (prolongation W).submatrix (Equiv.sumComm C F) id =
      Matrix.fromRows (1 : Matrix C C R) W := by
  ext (c | f) c' <;> simp

end ProlongationDef

/-- Vector action of `prolongation W` on coarse vectors. -/
theorem prolongation_mulVec [Fintype C] [DecidableEq C] [Semiring R] (W : Matrix F C R)
    (v : C → R) : prolongation W *ᵥ v = Sum.elim (W *ᵥ v) v := by
  rw [prolongation_def, Matrix.fromRows_mulVec, Matrix.one_mulVec]

@[simp, grind =]
theorem prolongation_mulVec_inl [Fintype C] [DecidableEq C] [Semiring R] (W : Matrix F C R)
    (v : C → R) (f : F) : (prolongation W *ᵥ v) (Sum.inl f) = (W *ᵥ v) f := by
  rw [prolongation_mulVec, Sum.elim_inl]

@[simp, grind =]
theorem prolongation_mulVec_inr [Fintype C] [DecidableEq C] [Semiring R] (W : Matrix F C R)
    (v : C → R) (c : C) : (prolongation W *ᵥ v) (Sum.inr c) = v c := by
  rw [prolongation_mulVec, Sum.elim_inr]

/-- Every classical AMG prolongation matrix `prolongation W` has injective `mulVec`. -/
theorem prolongation_mulVec_injective [Fintype C] [DecidableEq C] [Semiring R]
    (W : Matrix F C R) : Function.Injective (prolongation W).mulVec := fun u v huv ↦ by
  ext c; simpa only [prolongation_mulVec_inr] using congrFun huv (Sum.inr c)

variable [Fintype F] [DecidableEq F] [CommRing R]

/-- Ideal AMG interpolation weight block `-(A_ff⁻¹ * A_fc)`. -/
noncomputable def idealWeight (A_ff : Matrix F F R) (A_fc : Matrix F C R) : Matrix F C R :=
  -(A_ff⁻¹ * A_fc)

/-- Definitional formula for `Papers.«arxiv-2208.02995».idealWeight`. -/
theorem idealWeight_def (A_ff : Matrix F F R) (A_fc : Matrix F C R) :
    idealWeight A_ff A_fc = -(A_ff⁻¹ * A_fc) := by rfl

/-- Ideal AMG prolongation matrix `fromRows (-(A_ff⁻¹ * A_fc)) 1` in `F ⊕ C` ordering. -/
noncomputable def idealProlongationFC [DecidableEq C] (A_ff : Matrix F F R)
    (A_fc : Matrix F C R) : Matrix (F ⊕ C) C R :=
  prolongation (idealWeight A_ff A_fc)

/-- Definitional formula for `Papers.«arxiv-2208.02995».idealProlongationFC`. -/
theorem idealProlongationFC_def [DecidableEq C] (A_ff : Matrix F F R) (A_fc : Matrix F C R) :
    idealProlongationFC A_ff A_fc = prolongation (idealWeight A_ff A_fc) := by rfl

/-- Reindexing `idealProlongationFC A_ff A_fc` by `Equiv.sumComm C F` recovers
`Matrix.idealProlongation A_fc A_ff`. -/
theorem idealProlongationFC_submatrix_sumComm [DecidableEq C] (A_ff : Matrix F F R)
    (A_fc : Matrix F C R) :
    (idealProlongationFC A_ff A_fc).submatrix (Equiv.sumComm C F) id =
      Matrix.idealProlongation A_fc A_ff := by
  rw [idealProlongationFC_def, prolongation_submatrix_sumComm, idealWeight_def,
    Matrix.idealProlongation_def]

/-- Reindexing `Matrix.idealProlongation A_fc A_ff` by `Equiv.sumComm F C` recovers
`idealProlongationFC A_ff A_fc`. -/
theorem idealProlongation_submatrix_sumComm [DecidableEq C] (A_ff : Matrix F F R)
    (A_fc : Matrix F C R) :
    (Matrix.idealProlongation A_fc A_ff).submatrix (Equiv.sumComm F C) id =
      idealProlongationFC A_ff A_fc := by
  rw [← idealProlongationFC_submatrix_sumComm, Matrix.submatrix_submatrix]
  ext (f | c) c' <;> rfl

/-- Coarse-grid Schur complement `A_cc - A_fcᵀ * A_ff⁻¹ * A_fc`. -/
noncomputable def coarseSchur (A_ff : Matrix F F R) (A_fc : Matrix F C R)
    (A_cc : Matrix C C R) : Matrix C C R :=
  Matrix.genSchurComplement₂₂ A_cc A_fcᵀ A_fc A_ff⁻¹

/-- Definitional formula for `Papers.«arxiv-2208.02995».coarseSchur`. -/
theorem coarseSchur_def (A_ff : Matrix F F R) (A_fc : Matrix F C R) (A_cc : Matrix C C R) :
    coarseSchur A_ff A_fc A_cc = Matrix.genSchurComplement₂₂ A_cc A_fcᵀ A_fc A_ff⁻¹ := by rfl

/-- Explicit difference formula `A_cc - A_fcᵀ * A_ff⁻¹ * A_fc` for
`Papers.«arxiv-2208.02995».coarseSchur`. -/
theorem coarseSchur_eq_sub (A_ff : Matrix F F R) (A_fc : Matrix F C R) (A_cc : Matrix C C R) :
    coarseSchur A_ff A_fc A_cc = A_cc - A_fcᵀ * A_ff⁻¹ * A_fc := by
  rw [coarseSchur_def, Matrix.genSchurComplement₂₂_def]

/-- Applying `cfBlockMatrix A_ff A_fc A_cc` to `idealProlongationFC A_ff A_fc` annihilates all
F-rows and yields `coarseSchur A_ff A_fc A_cc` on the C-rows when `IsUnit A_ff`. -/
theorem mul_idealProlongationFC [Fintype C] [DecidableEq C] {A_ff : Matrix F F R}
    (A_fc : Matrix F C R) (A_cc : Matrix C C R) (hff : IsUnit A_ff) :
    cfBlockMatrix A_ff A_fc A_cc * idealProlongationFC A_ff A_fc =
      Matrix.fromRows (0 : Matrix F C R) (coarseSchur A_ff A_fc A_cc) := by
  have hmul := Matrix.fromBlocks_mul_idealProlongation A_cc A_fcᵀ (A_FC := A_fc) hff
  have hsub := congrArg (fun M : Matrix (C ⊕ F) C R ↦ M.submatrix (Equiv.sumComm F C) id) hmul
  rw [← Matrix.submatrix_mul_equiv _ _ (Equiv.sumComm F C) (Equiv.sumComm F C) id,
    fromBlocks_submatrix_sumComm, idealProlongation_submatrix_sumComm] at hsub
  refine hsub.trans ?_
  ext (f | c) c'
  · simp [Matrix.submatrix_apply]
  · simp [Matrix.submatrix_apply, coarseSchur_def]

/-- Zero F-row energy property of ideal prolongation: `(A * P_id) (Sum.inl f) c = 0`. -/
theorem mul_idealProlongationFC_apply_inl [Fintype C] [DecidableEq C] {A_ff : Matrix F F R}
    (A_fc : Matrix F C R) (A_cc : Matrix C C R) (hff : IsUnit A_ff) (f : F) (c : C) :
    (cfBlockMatrix A_ff A_fc A_cc * idealProlongationFC A_ff A_fc) (Sum.inl f) c = 0 := by
  rw [mul_idealProlongationFC A_fc A_cc hff, Matrix.fromRows_apply_inl, Matrix.zero_apply]

/-- Galerkin coarse operator of ideal prolongation equals the coarse Schur complement when
`IsUnit A_ff`. -/
theorem idealProlongationFC_transpose_mul [Fintype C] [DecidableEq C] {A_ff : Matrix F F R}
    (A_fc : Matrix F C R) (A_cc : Matrix C C R) (hff : IsUnit A_ff) :
    (idealProlongationFC A_ff A_fc)ᵀ * cfBlockMatrix A_ff A_fc A_cc *
        idealProlongationFC A_ff A_fc =
      coarseSchur A_ff A_fc A_cc := by
  have hgal :=
    Matrix.idealProlongation_transpose_mul_idealProlongation A_cc A_fcᵀ (A_FC := A_fc) hff
  rw [← idealProlongationFC_submatrix_sumComm A_ff A_fc, ← cfBlockMatrix_submatrix_sumComm,
    Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_id_id] at hgal
  exact hgal.trans (coarseSchur_def A_ff A_fc A_cc).symm

end ClassicalAndIdealProlongation

/-! ### 3. Galerkin Coarse SPD, Unconstrained Trace Optimality, and Two-Grid F-Relaxation -/

section CoarseSchurAndGalerkinPosDef

/-- Positive definiteness of the coarse Schur complement of a real SPD block matrix
`cfBlockMatrix A_ff A_fc A_cc`. -/
theorem coarseSchur_posDef {F C : Type*} [Fintype F] [DecidableEq F] {A_ff : Matrix F F ℝ}
    {A_fc : Matrix F C ℝ} {A_cc : Matrix C C ℝ} (hA : (cfBlockMatrix A_ff A_fc A_cc).PosDef) :
    (coarseSchur A_ff A_fc A_cc).PosDef :=
  coarseSchur_def A_ff A_fc A_cc ▸
    Matrix.PosDef.schurComplement₂₂_posDef (cfBlockMatrix_posDef_iff_swap.mp hA)

/-- Positive definiteness of the Galerkin coarse operator `(prolongation W)ᵀ * A * prolongation W`
for any real SPD matrix `A : Matrix (F ⊕ C) (F ⊕ C) ℝ` and weight matrix `W`. -/
theorem galerkinCoarse_prolongation_posDef {F C : Type*} [Fintype F] [Fintype C] [DecidableEq C]
    {A : Matrix (F ⊕ C) (F ⊕ C) ℝ} (hA : A.PosDef) (W : Matrix F C ℝ) :
    ((prolongation W)ᵀ * A * prolongation W).PosDef := by
  have hgal := Matrix.PosDef.galerkinCoarse_fromRows_one
    (hA.submatrix (Equiv.sumComm C F).injective) W
  rwa [Matrix.amgCoarseMatrix_def, ← prolongation_submatrix_sumComm W, Matrix.transpose_submatrix,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id] at hgal

/-- Nonnegativity of `tr(Xᵀ * B * X)` for positive-definite `B`. -/
theorem trace_transpose_mul_mul_nonneg {F C : Type*} [Fintype F] [Fintype C] {B : Matrix F F ℝ}
    (hB : B.PosDef) (X : Matrix F C ℝ) : 0 ≤ (Xᵀ * B * X).trace :=
  (Matrix.conjTranspose_eq_transpose_of_trivial X ▸
    hB.posSemidef.conjTranspose_mul_mul_same X).trace_nonneg

private lemma trace_transpose_mul_mul_eq_sum_col {F C : Type*} [Fintype F] [Fintype C]
    {B : Matrix F F ℝ} (X : Matrix F C ℝ) :
    (Xᵀ * B * X).trace = ∑ c : C, (fun f ↦ X f c) ⬝ᵥ (B *ᵥ fun f ↦ X f c) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, dotProduct, mulVec,
    Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- When `B` is positive definite, `tr(Xᵀ * B * X) = 0` if and only if `X = 0`. -/
theorem trace_transpose_mul_mul_eq_zero_iff {F C : Type*} [Fintype F] [Fintype C]
    {B : Matrix F F ℝ} (hB : B.PosDef) (X : Matrix F C ℝ) : (Xᵀ * B * X).trace = 0 ↔ X = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  rw [trace_transpose_mul_mul_eq_sum_col] at h
  have hcol : ∀ c : C, (fun f ↦ X f c) ⬝ᵥ (B *ᵥ fun f ↦ X f c) = 0 := fun c ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun c' _ ↦ by
      simpa only [star_trivial] using hB.posSemidef.dotProduct_mulVec_nonneg _).mp h c
      (Finset.mem_univ c)
  ext f c
  have hc0 : (fun f' ↦ X f' c) = 0 := by_contra fun hne ↦ by
    have hpos := hB.dotProduct_mulVec_pos hne
    simp only [star_trivial, hcol c, lt_self_iff_false] at hpos
  exact congrFun hc0 f

end CoarseSchurAndGalerkinPosDef

section TraceOptimalityAndFRelaxation

variable {F C : Type*} [Fintype F] [Fintype C] [DecidableEq F] [DecidableEq C]

/-- Exact matrix completion-of-the-square identity for the Galerkin coarse operator of any
classical prolongation `prolongation W` around `idealWeight A_ff A_fc`. -/
theorem galerkinCoarse_prolongation_eq_coarseSchur_add {R : Type*} [CommRing R]
    {A_ff : Matrix F F R} (A_fc : Matrix F C R) (A_cc : Matrix C C R)
    (hff_symm : A_ff.IsSymm) (hff_unit : IsUnit A_ff) (W : Matrix F C R) :
    (prolongation W)ᵀ * cfBlockMatrix A_ff A_fc A_cc * prolongation W =
      coarseSchur A_ff A_fc A_cc +
        (W - idealWeight A_ff A_fc)ᵀ * A_ff * (W - idealWeight A_ff A_fc) := by
  let Δ : Matrix F C R := W - idealWeight A_ff A_fc
  let P_id := idealProlongationFC A_ff A_fc
  let E : Matrix (F ⊕ C) C R := Matrix.fromRows Δ (0 : Matrix C C R)
  have hW_eq : prolongation W = P_id + E := by
    ext (f | c) c' <;> simp [P_id, E, Δ, idealProlongationFC_def]
  have hE_AP : Eᵀ * (cfBlockMatrix A_ff A_fc A_cc * P_id) = 0 := by
    rw [mul_idealProlongationFC A_fc A_cc hff_unit]
    simp only [E, Matrix.transpose_fromRows, Matrix.transpose_zero, Matrix.fromCols_mul_fromRows,
      Matrix.mul_zero, Matrix.zero_mul, add_zero]
  have hP_AE : P_idᵀ * (cfBlockMatrix A_ff A_fc A_cc * E) = 0 := by
    have hinv : A_ff⁻¹ * A_ff = 1 :=
      Matrix.nonsing_inv_mul A_ff (A_ff.isUnit_iff_isUnit_det.mp hff_unit)
    rw [cfBlockMatrix_def, show P_id = idealProlongationFC A_ff A_fc from rfl,
      idealProlongationFC_def, prolongation_def, idealWeight_def]
    simp only [E, Matrix.transpose_fromRows, Matrix.transpose_one, Matrix.transpose_neg,
      Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hff_symm.eq,
      Matrix.fromBlocks_mul_fromRows, Matrix.mul_zero, add_zero, Matrix.fromCols_mul_fromRows,
      Matrix.neg_mul, Matrix.one_mul]
    rw [Matrix.mul_assoc A_fcᵀ A_ff⁻¹, ← Matrix.mul_assoc A_ff⁻¹, hinv, Matrix.one_mul,
      neg_add_cancel]
  have hE_AE : Eᵀ * (cfBlockMatrix A_ff A_fc A_cc * E) = Δᵀ * A_ff * Δ := by
    rw [cfBlockMatrix_def]
    simp only [E, Matrix.transpose_fromRows, Matrix.transpose_zero, Matrix.fromBlocks_mul_fromRows,
      Matrix.mul_zero, add_zero, Matrix.fromCols_mul_fromRows, Matrix.zero_mul, Matrix.mul_assoc]
  rw [hW_eq, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
    Matrix.mul_assoc Eᵀ _ P_id, Matrix.mul_assoc P_idᵀ _ E, Matrix.mul_assoc Eᵀ _ E,
    hE_AP, hP_AE, hE_AE, idealProlongationFC_transpose_mul A_fc A_cc hff_unit]
  simp only [add_zero, zero_add]; rfl

/-- Exact unconstrained energy trace decomposition for classical AMG prolongation:
`tr(Pᵀ A P) = tr(S_c) + tr((W - W_id)ᵀ A_ff (W - W_id))`. -/
theorem trace_galerkinCoarse_prolongation_eq {A_ff : Matrix F F ℝ} {A_fc : Matrix F C ℝ}
    {A_cc : Matrix C C ℝ} (hA : (cfBlockMatrix A_ff A_fc A_cc).PosDef) (W : Matrix F C ℝ) :
    ((prolongation W)ᵀ * cfBlockMatrix A_ff A_fc A_cc * prolongation W).trace =
      (coarseSchur A_ff A_fc A_cc).trace +
        ((W - idealWeight A_ff A_fc)ᵀ * A_ff * (W - idealWeight A_ff A_fc)).trace := by
  have hff := posDef_ff_of_cfBlockMatrix hA
  rw [galerkinCoarse_prolongation_eq_coarseSchur_add A_fc A_cc hff.isHermitian.isSymm
    hff.isUnit W, Matrix.trace_add]

/-- Trace lower bound: the trace of the coarse Schur complement bounds from below the energy trace
`tr(Pᵀ A P)` of every classical prolongation `P = prolongation W`. -/
theorem trace_coarseSchur_le_trace_galerkinCoarse {A_ff : Matrix F F ℝ} {A_fc : Matrix F C ℝ}
    {A_cc : Matrix C C ℝ} (hA : (cfBlockMatrix A_ff A_fc A_cc).PosDef) (W : Matrix F C ℝ) :
    (coarseSchur A_ff A_fc A_cc).trace ≤
      ((prolongation W)ᵀ * cfBlockMatrix A_ff A_fc A_cc * prolongation W).trace :=
  (trace_galerkinCoarse_prolongation_eq hA W).symm ▸
    le_add_of_nonneg_right (trace_transpose_mul_mul_nonneg (posDef_ff_of_cfBlockMatrix hA) _)

/-- Uniqueness of the unconstrained trace minimizer: `tr(Pᵀ A P) = tr(S_c)` holds if and only
if `W = idealWeight A_ff A_fc`. -/
theorem trace_galerkinCoarse_eq_trace_coarseSchur_iff {A_ff : Matrix F F ℝ} {A_fc : Matrix F C ℝ}
    {A_cc : Matrix C C ℝ} (hA : (cfBlockMatrix A_ff A_fc A_cc).PosDef) (W : Matrix F C ℝ) :
    ((prolongation W)ᵀ * cfBlockMatrix A_ff A_fc A_cc * prolongation W).trace =
        (coarseSchur A_ff A_fc A_cc).trace ↔
      W = idealWeight A_ff A_fc := by
  rw [trace_galerkinCoarse_prolongation_eq hA W, add_eq_left,
    trace_transpose_mul_mul_eq_zero_iff (posDef_ff_of_cfBlockMatrix hA), sub_eq_zero]

/-- `IsLeast` attainment of the unconstrained Galerkin energy trace minimization problem by
`idealWeight A_ff A_fc`. -/
theorem isLeast_trace_galerkinCoarse {A_ff : Matrix F F ℝ} {A_fc : Matrix F C ℝ}
    {A_cc : Matrix C C ℝ} (hA : (cfBlockMatrix A_ff A_fc A_cc).PosDef) :
    IsLeast
      (Set.range fun W : Matrix F C ℝ ↦
        ((prolongation W)ᵀ * cfBlockMatrix A_ff A_fc A_cc * prolongation W).trace)
      ((prolongation (idealWeight A_ff A_fc))ᵀ * cfBlockMatrix A_ff A_fc A_cc *
        prolongation (idealWeight A_ff A_fc)).trace := by
  refine ⟨⟨idealWeight A_ff A_fc, rfl⟩, ?_⟩
  rintro _ ⟨W, rfl⟩
  rw [← idealProlongationFC_def,
    idealProlongationFC_transpose_mul A_fc A_cc (posDef_ff_of_cfBlockMatrix hA).isUnit]
  exact trace_coarseSchur_le_trace_galerkinCoarse hA W

/-- `IsLeast` formulation equating the global minimum energy trace to
`(coarseSchur A_ff A_fc A_cc).trace`. -/
theorem isLeast_trace_galerkinCoarse_coarseSchur {A_ff : Matrix F F ℝ} {A_fc : Matrix F C ℝ}
    {A_cc : Matrix C C ℝ} (hA : (cfBlockMatrix A_ff A_fc A_cc).PosDef) :
    IsLeast
      (Set.range fun W : Matrix F C ℝ ↦
        ((prolongation W)ᵀ * cfBlockMatrix A_ff A_fc A_cc * prolongation W).trace)
      (coarseSchur A_ff A_fc A_cc).trace := by
  simpa only [← idealProlongationFC_def,
    idealProlongationFC_transpose_mul A_fc A_cc (posDef_ff_of_cfBlockMatrix hA).isUnit] using
    isLeast_trace_galerkinCoarse hA

end TraceOptimalityAndFRelaxation

section TwoGridFRelaxation

section RestrictionDefs

variable (F C R : Type*) [Zero R] [One R]

/-- Canonical restriction / projection map `S_F = [I, 0] : Matrix F (F ⊕ C) R` onto fine points. -/
def fineRestriction [DecidableEq F] : Matrix F (F ⊕ C) R :=
  Matrix.fromCols (1 : Matrix F F R) (0 : Matrix F C R)

/-- Definitional formula for `Papers.«arxiv-2208.02995».fineRestriction`. -/
theorem fineRestriction_def [DecidableEq F] :
    fineRestriction F C R = Matrix.fromCols (1 : Matrix F F R) (0 : Matrix F C R) := by rfl

@[simp, grind =]
theorem fineRestriction_apply_inl [DecidableEq F] (f f' : F) :
    fineRestriction F C R f (Sum.inl f') = (1 : Matrix F F R) f f' := by rfl

@[simp, grind =]
theorem fineRestriction_apply_inr [DecidableEq F] (f : F) (c : C) :
    fineRestriction F C R f (Sum.inr c) = 0 := by rfl

/-- Canonical restriction / injection map `R_C = [0, I] : Matrix C (F ⊕ C) R` onto coarse
points. -/
def coarseRestriction [DecidableEq C] : Matrix C (F ⊕ C) R :=
  Matrix.fromCols (0 : Matrix C F R) (1 : Matrix C C R)

/-- Definitional formula for `Papers.«arxiv-2208.02995».coarseRestriction`. -/
theorem coarseRestriction_def [DecidableEq C] :
    coarseRestriction F C R = Matrix.fromCols (0 : Matrix C F R) (1 : Matrix C C R) := by rfl

@[simp, grind =]
theorem coarseRestriction_apply_inl [DecidableEq C] (c : C) (f : F) :
    coarseRestriction F C R c (Sum.inl f) = 0 := by rfl

@[simp, grind =]
theorem coarseRestriction_apply_inr [DecidableEq C] (c c' : C) :
    coarseRestriction F C R c (Sum.inr c') = (1 : Matrix C C R) c c' := by rfl

end RestrictionDefs

/-- Action of `coarseRestriction F C R` on partitioned vectors. -/
@[simp, grind =]
theorem coarseRestriction_mulVec {F C R : Type*} [Fintype F] [Fintype C] [DecidableEq C]
    [Semiring R] (v : F ⊕ C → R) : coarseRestriction F C R *ᵥ v = v ∘ Sum.inr := by
  rw [coarseRestriction_def, Matrix.fromCols_mulVec, Matrix.zero_mulVec, Matrix.one_mulVec,
    zero_add]

section FRelaxationIdentities

variable {F C : Type*} [Fintype F] [Fintype C] [DecidableEq F] [DecidableEq C]

/-- Exact A-harmonic extension identity: exact F-relaxation `1 - S_Fᵀ * A_ff⁻¹ * S_F * A`
coincides with `idealProlongationFC A_ff A_fc * R_C` whenever `IsUnit A_ff`. -/
theorem one_sub_fRelaxation_eq {R : Type*} [CommRing R] {A_ff : Matrix F F R}
    (A_fc : Matrix F C R) (A_cc : Matrix C C R) (hff : IsUnit A_ff) :
    1 - (fineRestriction F C R)ᵀ * A_ff⁻¹ * fineRestriction F C R *
        cfBlockMatrix A_ff A_fc A_cc =
      idealProlongationFC A_ff A_fc * coarseRestriction F C R := by
  have hinv : A_ff⁻¹ * A_ff = 1 :=
    Matrix.nonsing_inv_mul A_ff (A_ff.isUnit_iff_isUnit_det.mp hff)
  have hSA : fineRestriction F C R * cfBlockMatrix A_ff A_fc A_cc =
      Matrix.fromCols A_ff A_fc := by
    rw [fineRestriction_def, cfBlockMatrix_def, Matrix.fromCols_mul_fromBlocks]
    simp only [Matrix.one_mul, Matrix.zero_mul, add_zero]
  have hprod : (fineRestriction F C R)ᵀ * A_ff⁻¹ * fineRestriction F C R *
      cfBlockMatrix A_ff A_fc A_cc =
      Matrix.fromBlocks (1 : Matrix F F R) (A_ff⁻¹ * A_fc) 0 0 := by
    rw [Matrix.mul_assoc ((fineRestriction F C R)ᵀ * A_ff⁻¹), hSA,
      Matrix.mul_assoc (fineRestriction F C R)ᵀ, Matrix.mul_fromCols, hinv,
      fineRestriction_def, Matrix.transpose_fromCols, Matrix.transpose_one, Matrix.transpose_zero,
      Matrix.fromRows_mul_fromCols]
    simp only [Matrix.one_mul, Matrix.zero_mul]
  rw [hprod, ← Matrix.fromBlocks_one, idealProlongationFC_def, prolongation_def, idealWeight_def,
    coarseRestriction_def, Matrix.fromRows_mul_fromCols]
  ext (f | c) (f' | c') <;> simp [Matrix.one_apply]

/-- Two-grid solver exact annihilation: combining ideal coarse-grid correction
`1 - P_id * S_c⁻¹ * P_idᵀ * A` with exact F-relaxation `1 - S_Fᵀ * A_ff⁻¹ * S_F * A` produces
zero error propagation. -/
theorem amgErrorPropagation_ideal_mul_one_sub_fRelaxation {R : Type*} [CommRing R]
    {A_ff : Matrix F F R} (A_fc : Matrix F C R) (A_cc : Matrix C C R) (hff : IsUnit A_ff)
    (hSc : IsUnit (coarseSchur A_ff A_fc A_cc)) :
    Matrix.amgErrorPropagation (idealProlongationFC A_ff A_fc)ᵀ
        (cfBlockMatrix A_ff A_fc A_cc) (idealProlongationFC A_ff A_fc) *
        (1 - (fineRestriction F C R)ᵀ * A_ff⁻¹ * fineRestriction F C R *
          cfBlockMatrix A_ff A_fc A_cc) = 0 := by
  rw [one_sub_fRelaxation_eq A_fc A_cc hff, ← Matrix.mul_assoc,
    Matrix.amgErrorPropagation_mul_prolongation (by
      rwa [Matrix.amgCoarseMatrix_def, idealProlongationFC_transpose_mul A_fc A_cc hff]),
    Matrix.zero_mul]

/-- Expanded two-grid product identity
`(1 - P_id * S_c⁻¹ * P_idᵀ * A) * (1 - S_Fᵀ * A_ff⁻¹ * S_F * A) = 0` for an SPD block matrix
`A = cfBlockMatrix A_ff A_fc A_cc`. -/
theorem twoGrid_ideal_fRelaxation_eq_zero {A_ff : Matrix F F ℝ} {A_fc : Matrix F C ℝ}
    {A_cc : Matrix C C ℝ} (hA : (cfBlockMatrix A_ff A_fc A_cc).PosDef) :
    (1 - idealProlongationFC A_ff A_fc * (coarseSchur A_ff A_fc A_cc)⁻¹ *
        (idealProlongationFC A_ff A_fc)ᵀ * cfBlockMatrix A_ff A_fc A_cc) *
        (1 - (fineRestriction F C ℝ)ᵀ * A_ff⁻¹ * fineRestriction F C ℝ *
          cfBlockMatrix A_ff A_fc A_cc) = 0 := by
  have hff := posDef_ff_of_cfBlockMatrix hA
  have hE := amgErrorPropagation_ideal_mul_one_sub_fRelaxation A_fc A_cc hff.isUnit
    (coarseSchur_posDef hA).isUnit
  rwa [Matrix.amgErrorPropagation_def, Matrix.amgCoarseCorrection_def, Matrix.amgCoarseMatrix_def,
    idealProlongationFC_transpose_mul A_fc A_cc hff.isUnit] at hE

/-- Falgout–Vassilevski two-grid approximation-constant optimality for `P_id`: for any fine-block
SPD metric `X_ff` and coarse-block SPD metric `X_cc` (e.g. `X = ‖A‖ • 1`), any constant `κ`
bounding the `X`-norm of `(1 - P * R_C) v` by `κ * (vᵀ A v)` for some `P = prolongation W` is
already a valid bound for `P_id`, and `P_id` achieves the sharp F-block constant
`∀ δ, δᵀ X_ff δ ≤ κ * (δᵀ A_ff δ)`. -/
theorem falgoutVassilevski_twoGrid_ideal_optimal {A_ff : Matrix F F ℝ} {A_fc : Matrix F C ℝ}
    {A_cc : Matrix C C ℝ} (hA : (cfBlockMatrix A_ff A_fc A_cc).PosDef)
    {X_ff : Matrix F F ℝ} (X_cc : Matrix C C ℝ) {κ : ℝ} (hκ : 0 ≤ κ) :
    ((∀ v : F ⊕ C → ℝ,
        ((1 - idealProlongationFC A_ff A_fc * coarseRestriction F C ℝ) *ᵥ v) ⬝ᵥ
          (Matrix.fromBlocks X_ff 0 0 X_cc *ᵥ
            ((1 - idealProlongationFC A_ff A_fc * coarseRestriction F C ℝ) *ᵥ v)) ≤
          κ * (v ⬝ᵥ (cfBlockMatrix A_ff A_fc A_cc *ᵥ v))) ↔
      ∀ δ : F → ℝ, δ ⬝ᵥ (X_ff *ᵥ δ) ≤ κ * (δ ⬝ᵥ (A_ff *ᵥ δ))) ∧
    (∀ W : Matrix F C ℝ,
      (∀ v : F ⊕ C → ℝ,
        ((1 - prolongation W * coarseRestriction F C ℝ) *ᵥ v) ⬝ᵥ
          (Matrix.fromBlocks X_ff 0 0 X_cc *ᵥ
            ((1 - prolongation W * coarseRestriction F C ℝ) *ᵥ v)) ≤
          κ * (v ⬝ᵥ (cfBlockMatrix A_ff A_fc A_cc *ᵥ v))) →
      ∀ v : F ⊕ C → ℝ,
        ((1 - idealProlongationFC A_ff A_fc * coarseRestriction F C ℝ) *ᵥ v) ⬝ᵥ
          (Matrix.fromBlocks X_ff 0 0 X_cc *ᵥ
            ((1 - idealProlongationFC A_ff A_fc * coarseRestriction F C ℝ) *ᵥ v)) ≤
          κ * (v ⬝ᵥ (cfBlockMatrix A_ff A_fc A_cc *ᵥ v))) := by
  have hSc : (coarseSchur A_ff A_fc A_cc).PosDef := coarseSchur_posDef hA
  have hff : A_ff.PosDef := posDef_ff_of_cfBlockMatrix hA
  have hproj : ∀ (W : Matrix F C ℝ) (v : F ⊕ C → ℝ),
      (1 - prolongation W * coarseRestriction F C ℝ) *ᵥ v =
        Sum.elim (v ∘ Sum.inl - W *ᵥ (v ∘ Sum.inr)) 0 := by
    intro W v
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, coarseRestriction_mulVec,
      prolongation_mulVec]
    ext (f | c) <;> simp
  have hsplit : ∀ v : F ⊕ C → ℝ,
      let δ := v ∘ Sum.inl - idealWeight A_ff A_fc *ᵥ (v ∘ Sum.inr)
      v ⬝ᵥ (cfBlockMatrix A_ff A_fc A_cc *ᵥ v) =
        δ ⬝ᵥ (A_ff *ᵥ δ) +
          (v ∘ Sum.inr) ⬝ᵥ (coarseSchur A_ff A_fc A_cc *ᵥ (v ∘ Sum.inr)) := by
    intro v δ
    have hv : v = Sum.elim δ 0 + idealProlongationFC A_ff A_fc *ᵥ (v ∘ Sum.inr) := by
      rw [idealProlongationFC_def, prolongation_mulVec]; ext (f | c) <;> simp [δ]
    have horth1 : Sum.elim δ (0 : C → ℝ) ⬝ᵥ
        (cfBlockMatrix A_ff A_fc A_cc *ᵥ (idealProlongationFC A_ff A_fc *ᵥ (v ∘ Sum.inr))) = 0 := by
      rw [Matrix.mulVec_mulVec, mul_idealProlongationFC A_fc A_cc hff.isUnit,
        Matrix.fromRows_mulVec, Matrix.dotProduct_block, Sum.elim_comp_inl, Sum.elim_comp_inr]
      simp [Matrix.zero_mulVec]
    have horth2 : (idealProlongationFC A_ff A_fc *ᵥ (v ∘ Sum.inr)) ⬝ᵥ
        (cfBlockMatrix A_ff A_fc A_cc *ᵥ Sum.elim δ (0 : C → ℝ)) = 0 := by
      simpa only [star_trivial, star_zero, horth1] using
        (hA.isHermitian.star_dotProduct_mulVec_comm
          (Sum.elim δ (0 : C → ℝ)) (idealProlongationFC A_ff A_fc *ᵥ (v ∘ Sum.inr))).symm
    have hFpart : Sum.elim δ (0 : C → ℝ) ⬝ᵥ
        (cfBlockMatrix A_ff A_fc A_cc *ᵥ Sum.elim δ (0 : C → ℝ)) = δ ⬝ᵥ (A_ff *ᵥ δ) := by
      rw [cfBlockMatrix_def, Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]; simp
    have hCpart : (idealProlongationFC A_ff A_fc *ᵥ (v ∘ Sum.inr)) ⬝ᵥ
        (cfBlockMatrix A_ff A_fc A_cc *ᵥ (idealProlongationFC A_ff A_fc *ᵥ (v ∘ Sum.inr))) =
        (v ∘ Sum.inr) ⬝ᵥ (coarseSchur A_ff A_fc A_cc *ᵥ (v ∘ Sum.inr)) := by
      rw [mulVec_dotProduct_eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        idealProlongationFC_transpose_mul A_fc A_cc hff.isUnit]
    conv_lhs => rw [hv]
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
      horth1, horth2, hFpart, hCpart, add_zero, zero_add]
  have h0_eval : ∀ (W : Matrix F C ℝ) (δ : F → ℝ),
      ((1 - prolongation W * coarseRestriction F C ℝ) *ᵥ Sum.elim δ 0) ⬝ᵥ
        (Matrix.fromBlocks X_ff 0 0 X_cc *ᵥ
          ((1 - prolongation W * coarseRestriction F C ℝ) *ᵥ Sum.elim δ 0)) =
        δ ⬝ᵥ (X_ff *ᵥ δ) ∧
      κ * (Sum.elim δ (0 : C → ℝ) ⬝ᵥ
        (cfBlockMatrix A_ff A_fc A_cc *ᵥ Sum.elim δ 0)) = κ * (δ ⬝ᵥ (A_ff *ᵥ δ)) := by
    intro W δ
    rw [hproj]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.mulVec_zero, sub_zero,
      cfBlockMatrix_def, Matrix.fromBlocks_mulVec, Matrix.dotProduct_block, Matrix.zero_mulVec,
      add_zero, dotProduct_zero, zero_dotProduct, and_self]
  have hiff : (∀ v : F ⊕ C → ℝ,
        ((1 - idealProlongationFC A_ff A_fc * coarseRestriction F C ℝ) *ᵥ v) ⬝ᵥ
          (Matrix.fromBlocks X_ff 0 0 X_cc *ᵥ
            ((1 - idealProlongationFC A_ff A_fc * coarseRestriction F C ℝ) *ᵥ v)) ≤
          κ * (v ⬝ᵥ (cfBlockMatrix A_ff A_fc A_cc *ᵥ v))) ↔
      ∀ δ : F → ℝ, δ ⬝ᵥ (X_ff *ᵥ δ) ≤ κ * (δ ⬝ᵥ (A_ff *ᵥ δ)) := by
    refine ⟨fun h δ ↦ ?_, fun hδ v ↦ ?_⟩
    · have h0 := h (Sum.elim δ 0)
      rw [idealProlongationFC_def, (h0_eval (idealWeight A_ff A_fc) δ).1,
        (h0_eval (idealWeight A_ff A_fc) δ).2] at h0
      exact h0
    · rw [idealProlongationFC_def, hproj, hsplit v]
      set δ := v ∘ Sum.inl - idealWeight A_ff A_fc *ᵥ (v ∘ Sum.inr)
      have hX_eq : Sum.elim δ (0 : C → ℝ) ⬝ᵥ
          (Matrix.fromBlocks X_ff 0 0 X_cc *ᵥ Sum.elim δ 0) = δ ⬝ᵥ (X_ff *ᵥ δ) := by
        rw [Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
        simp [Matrix.zero_mulVec]
      rw [hX_eq]
      have hC_nonneg : 0 ≤ (v ∘ Sum.inr) ⬝ᵥ (coarseSchur A_ff A_fc A_cc *ᵥ (v ∘ Sum.inr)) := by
        simpa only [star_trivial] using hSc.posSemidef.dotProduct_mulVec_nonneg (v ∘ Sum.inr)
      exact (hδ δ).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hC_nonneg) hκ)
  refine ⟨hiff, fun W hW ↦ hiff.mpr fun δ ↦ ?_⟩
  have h0 := hW (Sum.elim δ 0)
  rwa [(h0_eval W δ).1, (h0_eval W δ).2] at h0

/-- Scalar-metric specialization of `falgoutVassilevski_twoGrid_ideal_optimal` to
`X = c • 1` with `0 ≤ c` (matching Footnote 1 `X = ‖A‖ I` of `AMG_General.tex`). -/
theorem falgoutVassilevski_twoGrid_ideal_optimal_scalar {A_ff : Matrix F F ℝ} {A_fc : Matrix F C ℝ}
    {A_cc : Matrix C C ℝ} (hA : (cfBlockMatrix A_ff A_fc A_cc).PosDef)
    {c : ℝ} (hc : 0 ≤ c) {κ : ℝ} (hκ : 0 ≤ κ) :
    let X : Matrix (F ⊕ C) (F ⊕ C) ℝ := c • 1
    X.PosSemidef ∧
    ((∀ v : F ⊕ C → ℝ,
        ((1 - idealProlongationFC A_ff A_fc * coarseRestriction F C ℝ) *ᵥ v) ⬝ᵥ
          (X *ᵥ ((1 - idealProlongationFC A_ff A_fc * coarseRestriction F C ℝ) *ᵥ v)) ≤
          κ * (v ⬝ᵥ (cfBlockMatrix A_ff A_fc A_cc *ᵥ v))) ↔
      ∀ δ : F → ℝ, c * (δ ⬝ᵥ δ) ≤ κ * (δ ⬝ᵥ (A_ff *ᵥ δ))) ∧
    (∀ W : Matrix F C ℝ,
      (∀ v : F ⊕ C → ℝ,
        ((1 - prolongation W * coarseRestriction F C ℝ) *ᵥ v) ⬝ᵥ
          (X *ᵥ ((1 - prolongation W * coarseRestriction F C ℝ) *ᵥ v)) ≤
          κ * (v ⬝ᵥ (cfBlockMatrix A_ff A_fc A_cc *ᵥ v))) →
      ∀ v : F ⊕ C → ℝ,
        ((1 - idealProlongationFC A_ff A_fc * coarseRestriction F C ℝ) *ᵥ v) ⬝ᵥ
          (X *ᵥ ((1 - idealProlongationFC A_ff A_fc * coarseRestriction F C ℝ) *ᵥ v)) ≤
          κ * (v ⬝ᵥ (cfBlockMatrix A_ff A_fc A_cc *ᵥ v))) := by
  intro X
  have hX : Matrix.fromBlocks (c • (1 : Matrix F F ℝ)) 0 0 (c • (1 : Matrix C C ℝ)) = X := by
    ext (f | c') (f' | c'') <;> simp [X, Matrix.one_apply]
  have hmain := falgoutVassilevski_twoGrid_ideal_optimal hA (c • (1 : Matrix C C ℝ))
    (X_ff := c • (1 : Matrix F F ℝ)) hκ
  rw [hX] at hmain
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] at hmain
  exact ⟨Matrix.PosSemidef.one.smul hc, hmain⟩

end FRelaxationIdentities

end TwoGridFRelaxation

/-! ### 4. Optimal Interpolation via Generalized Eigenmodes -/

section GeneralizedEigenmodes

open scoped MatrixOrder

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Symmetrically preconditioned matrix `M_tilde^{-1/2} * A * M_tilde^{-1/2}` reducing the
generalized eigenproblem `A x = λ M_tilde x` to a standard symmetric eigenvalue problem. -/
noncomputable def symmTransformed (A : Matrix I I ℝ) {M_tilde : Matrix I I ℝ}
    (hM : M_tilde.PosDef) : Matrix I I ℝ :=
  hM.invSqrt * A * hM.invSqrt

/-- Definitional formula for `Papers.«arxiv-2208.02995».symmTransformed`. -/
theorem symmTransformed_def (A : Matrix I I ℝ) {M_tilde : Matrix I I ℝ} (hM : M_tilde.PosDef) :
    symmTransformed A hM = hM.invSqrt * A * hM.invSqrt := by rfl

/-- When `A` is symmetric and `M_tilde` is positive definite, `symmTransformed A hM` is
symmetric. -/
theorem symmTransformed_isSymm {A M_tilde : Matrix I I ℝ} (hM : M_tilde.PosDef)
    (hA : A.IsSymm) : (symmTransformed A hM).IsSymm :=
  hM.isSymm_invSqrt_mul_mul_invSqrt hA

/-- When both `A` and `M_tilde` are positive definite, `symmTransformed A hM` is positive
definite. -/
theorem symmTransformed_posDef {A M_tilde : Matrix I I ℝ} (hM : M_tilde.PosDef)
    (hA : A.PosDef) : (symmTransformed A hM).PosDef :=
  hM.posDef_invSqrt_mul_mul_invSqrt hA

private lemma inner_toEuclideanLin_real (B : Matrix I I ℝ) (x y : EuclideanSpace ℝ I) :
    ⟪x, B.toEuclideanLin y⟫_ℝ = x.ofLp ⬝ᵥ (B *ᵥ y.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  simp [Matrix.toLpLin_apply]

private lemma dotProduct_ofLp_self_eq_sq_norm {J : Type*} [Fintype J]
    (u : EuclideanSpace ℝ J) : u.ofLp ⬝ᵥ u.ofLp = ‖u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp

private lemma invSqrt_mulVec_self_mulVec_invSqrt {M : Matrix I I ℝ} (hM : M.PosDef)
    (x : I → ℝ) : hM.invSqrt *ᵥ (M *ᵥ (hM.invSqrt *ᵥ x)) = x := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hM.invSqrt_mul_self_mul_invSqrt,
    Matrix.one_mulVec]

private lemma self_mulVec_invSqrt {M : Matrix I I ℝ} (hM : M.PosDef) (x : I → ℝ) :
    M *ᵥ (hM.invSqrt *ᵥ x) = CFC.sqrt M *ᵥ x := by
  conv_lhs => arg 1; rw [← CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg]
  rw [← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec x, hM.sqrt_mul_invSqrt, Matrix.one_mulVec]

private lemma invSqrt_mulVec_self {M : Matrix I I ℝ} (hM : M.PosDef) (x : I → ℝ) :
    hM.invSqrt *ᵥ (M *ᵥ x) = CFC.sqrt M *ᵥ x := by
  conv_lhs => arg 2; rw [← CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg, ← Matrix.mulVec_mulVec]
  rw [Matrix.mulVec_mulVec (CFC.sqrt M *ᵥ x), hM.invSqrt_mul_sqrt, Matrix.one_mulVec]

/-- Ascending generalized eigenvalues `μ_0 ≤ μ_1 ≤ ... ≤ μ_{n-1}` of `A x = λ M_tilde x` for
real SPD matrices `A, M_tilde`, defined via `Fin.rev` on the decreasingly sorted eigenvalues of
`symmTransformed A hM`. -/
noncomputable def genEigenvalue {M_tilde A : Matrix I I ℝ} (hM : M_tilde.PosDef)
    (hA : A.PosDef) (k : Fin (Fintype.card I)) : ℝ :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (symmTransformed_posDef hM hA).isHermitian).eigenvalues finrank_euclideanSpace k.rev

/-- Definitional formula for `Papers.«arxiv-2208.02995».genEigenvalue`. -/
theorem genEigenvalue_def {M_tilde A : Matrix I I ℝ} (hM : M_tilde.PosDef) (hA : A.PosDef)
    (k : Fin (Fintype.card I)) :
    genEigenvalue hM hA k =
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (symmTransformed_posDef hM hA).isHermitian).eigenvalues finrank_euclideanSpace k.rev := by
  rfl

/-- Generalized eigenvalues `genEigenvalue hM hA` are ordered monotonically nondecreasingly. -/
theorem genEigenvalue_monotone {M_tilde A : Matrix I I ℝ} (hM : M_tilde.PosDef)
    (hA : A.PosDef) : Monotone (genEigenvalue hM hA) := by
  intro i j hij
  exact (Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (symmTransformed_posDef hM hA).isHermitian).eigenvalues_antitone
      finrank_euclideanSpace (Fin.rev_le_rev.mpr hij)

/-- `M_tilde`-orthonormal generalized eigenvectors `v_0, ..., v_{n-1}` corresponding to
`genEigenvalue hM hA`. -/
noncomputable def genEigenvector {M_tilde A : Matrix I I ℝ} (hM : M_tilde.PosDef)
    (hA : A.PosDef) (k : Fin (Fintype.card I)) : I → ℝ :=
  hM.invSqrt *ᵥ
    ((Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (symmTransformed_posDef hM hA).isHermitian).eigenvectorBasis
        finrank_euclideanSpace k.rev).ofLp

/-- Definitional formula for `Papers.«arxiv-2208.02995».genEigenvector`. -/
theorem genEigenvector_def {M_tilde A : Matrix I I ℝ} (hM : M_tilde.PosDef) (hA : A.PosDef)
    (k : Fin (Fintype.card I)) :
    genEigenvector hM hA k =
      hM.invSqrt *ᵥ
        ((Matrix.isSymmetric_toEuclideanLin_iff.mpr
          (symmTransformed_posDef hM hA).isHermitian).eigenvectorBasis
            finrank_euclideanSpace k.rev).ofLp := by
  rfl

/-- Every generalized eigenvalue of real SPD matrices `(A, M_tilde)` is strictly positive. -/
theorem genEigenvalue_pos {M_tilde A : Matrix I I ℝ} (hM : M_tilde.PosDef) (hA : A.PosDef)
    (k : Fin (Fintype.card I)) : 0 < genEigenvalue hM hA k := by
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr (symmTransformed_posDef hM hA).isHermitian
  let u := hT.eigenvectorBasis finrank_euclideanSpace k.rev
  have hu_ne : u.ofLp ≠ 0 := by
    intro h0
    have hnorm := (hT.eigenvectorBasis finrank_euclideanSpace).orthonormal.1 k.rev
    have hu0 : u = 0 := WithLp.ofLp_injective 2 h0
    simp [u, hu0] at hnorm
  have hval : genEigenvalue hM hA k = u.ofLp ⬝ᵥ (symmTransformed A hM *ᵥ u.ofLp) := by
    have heig := hT.apply_eigenvectorBasis finrank_euclideanSpace k.rev
    have h1 := congrArg (⟪u, ·⟫_ℝ) heig
    rw [inner_smul_right, real_inner_self_eq_norm_sq,
      (hT.eigenvectorBasis finrank_euclideanSpace).orthonormal.1 k.rev, one_pow, mul_one] at h1
    rw [genEigenvalue_def, ← inner_toEuclideanLin_real]
    exact h1.symm
  rw [hval]
  simpa only [star_trivial] using (symmTransformed_posDef hM hA).dotProduct_mulVec_pos hu_ne

/-- Generalized eigenvector equation `A *ᵥ v_k = μ_k • (M_tilde *ᵥ v_k)`. -/
theorem mulVec_genEigenvector {M_tilde A : Matrix I I ℝ} (hM : M_tilde.PosDef)
    (hA : A.PosDef) (k : Fin (Fintype.card I)) :
    A *ᵥ genEigenvector hM hA k = genEigenvalue hM hA k • (M_tilde *ᵥ genEigenvector hM hA k) := by
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr (symmTransformed_posDef hM hA).isHermitian
  let u := (hT.eigenvectorBasis finrank_euclideanSpace k.rev).ofLp
  have heig : symmTransformed A hM *ᵥ u = genEigenvalue hM hA k • u := by
    have h1 := congrArg WithLp.ofLp (hT.apply_eigenvectorBasis finrank_euclideanSpace k.rev)
    rw [genEigenvalue_def]
    simpa only [Matrix.toLpLin_apply, WithLp.ofLp_smul, RCLike.ofReal_real_eq_id, id_eq] using h1
  have hleft := congrArg (CFC.sqrt M_tilde *ᵥ ·) heig
  rw [symmTransformed_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    hM.sqrt_mul_invSqrt, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_smul,
    ← self_mulVec_invSqrt hM u] at hleft
  simpa only [genEigenvector_def, u] using hleft

/-- `M_tilde`-orthonormality of the generalized eigenvectors:
`v_j ⬝ᵥ (M_tilde *ᵥ v_k) = if j = k then 1 else 0`. -/
theorem genEigenvector_orthonormal {M_tilde A : Matrix I I ℝ} (hM : M_tilde.PosDef)
    (hA : A.PosDef) (j k : Fin (Fintype.card I)) :
    genEigenvector hM hA j ⬝ᵥ (M_tilde *ᵥ genEigenvector hM hA k) = if j = k then 1 else 0 := by
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr (symmTransformed_posDef hM hA).isHermitian
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  rw [genEigenvector_def, genEigenvector_def, mulVec_dotProduct_eq, hM.isSymm_invSqrt.eq,
    invSqrt_mulVec_self_mulVec_invSqrt]
  have hinner : (b j.rev).ofLp ⬝ᵥ (b k.rev).ofLp = ⟪b j.rev, b k.rev⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; simp
  rw [hinner]
  by_cases hjk : j = k
  · subst hjk; simp [b.orthonormal.1]
  · simp [hjk, b.orthonormal.2 (Fin.rev_inj.ne.mpr hjk)]

/-- `A`-orthogonality of the generalized eigenvectors:
`v_j ⬝ᵥ (A *ᵥ v_k) = if j = k then μ_k else 0`. -/
theorem genEigenvector_aOrthogonal {M_tilde A : Matrix I I ℝ} (hM : M_tilde.PosDef)
    (hA : A.PosDef) (j k : Fin (Fintype.card I)) :
    genEigenvector hM hA j ⬝ᵥ (A *ᵥ genEigenvector hM hA k) =
      if j = k then genEigenvalue hM hA k else 0 := by
  rw [mulVec_genEigenvector, dotProduct_smul, smul_eq_mul, genEigenvector_orthonormal]
  split_ifs <;> simp

/-- Every generalized eigenvector is nonzero. -/
theorem genEigenvector_ne_zero {M_tilde A : Matrix I I ℝ} (hM : M_tilde.PosDef)
    (hA : A.PosDef) (k : Fin (Fintype.card I)) : genEigenvector hM hA k ≠ 0 := fun h0 ↦ by
  have h1 := genEigenvector_orthonormal hM hA k k; simp [h0] at h1

/-- Optimal prolongation matrix `P_opt : Matrix I C ℝ` whose columns are the `n_c` lowest
generalized eigenmodes `v_0, ..., v_{n_c - 1}`. -/
noncomputable def optimalProlongation {C : Type*} [Fintype C] {M_tilde A : Matrix I I ℝ}
    (hM : M_tilde.PosDef) (hA : A.PosDef) (hcard : Fintype.card C ≤ Fintype.card I) :
    Matrix I C ℝ :=
  Matrix.of fun i c ↦ genEigenvector hM hA (Fin.castLE hcard (Fintype.equivFin C c)) i

/-- Definitional formula for `Papers.«arxiv-2208.02995».optimalProlongation`. -/
theorem optimalProlongation_def {C : Type*} [Fintype C] {M_tilde A : Matrix I I ℝ}
    (hM : M_tilde.PosDef) (hA : A.PosDef) (hcard : Fintype.card C ≤ Fintype.card I) :
    optimalProlongation hM hA hcard =
      Matrix.of fun i c ↦ genEigenvector hM hA (Fin.castLE hcard (Fintype.equivFin C c)) i := by rfl

/-- The range of `optimalProlongation` equals `span {v_k | k < Fintype.card C}`. -/
theorem range_optimalProlongation_mulVecLin {C : Type*} [Fintype C] {M_tilde A : Matrix I I ℝ}
    (hM : M_tilde.PosDef) (hA : A.PosDef) (hcard : Fintype.card C ≤ Fintype.card I) :
    LinearMap.range (optimalProlongation hM hA hcard).mulVecLin =
      Submodule.span ℝ {v : I → ℝ | ∃ k : Fin (Fintype.card I),
        (k : ℕ) < Fintype.card C ∧ v = genEigenvector hM hA k} := by
  classical
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro _ ⟨u, rfl⟩
    have hu : (optimalProlongation hM hA hcard).mulVecLin u =
        ∑ c : C, u c • genEigenvector hM hA (Fin.castLE hcard (Fintype.equivFin C c)) := by
      ext i; simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, optimalProlongation_def,
        Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [hu]
    exact Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨Fin.castLE hcard (Fintype.equivFin C c), (Fintype.equivFin C c).isLt, rfl⟩)
  · rintro _ ⟨k, hk, rfl⟩
    refine ⟨Pi.single ((Fintype.equivFin C).symm ⟨k.val, hk⟩) 1, ?_⟩
    ext i; simp only [Matrix.mulVecLin_apply, Matrix.mulVec_single_one, optimalProlongation_def,
      Matrix.col_apply, Matrix.of_apply, Equiv.apply_symm_apply]; rfl

/-- `optimalProlongation` has injective `mulVec`. -/
theorem optimalProlongation_mulVec_injective {C : Type*} [Fintype C] {M_tilde A : Matrix I I ℝ}
    (hM : M_tilde.PosDef) (hA : A.PosDef) (hcard : Fintype.card C ≤ Fintype.card I) :
    Function.Injective (optimalProlongation hM hA hcard).mulVec := by
  classical
  have hgram : (optimalProlongation hM hA hcard)ᵀ * M_tilde * optimalProlongation hM hA hcard =
      (1 : Matrix C C ℝ) := by
    ext c c'
    have hent : ((optimalProlongation hM hA hcard)ᵀ * M_tilde *
        optimalProlongation hM hA hcard) c c' =
        (optimalProlongation hM hA hcard).col c ⬝ᵥ
          (M_tilde *ᵥ (optimalProlongation hM hA hcard).col c') := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, mulVec, Matrix.col_apply,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hcol : ∀ d : C, (optimalProlongation hM hA hcard).col d =
        genEigenvector hM hA (Fin.castLE hcard (Fintype.equivFin C d)) := fun _ ↦ rfl
    rw [hent, hcol c, hcol c', genEigenvector_orthonormal]
    simp only [Fin.castLE_inj, EmbeddingLike.apply_eq_iff_eq, Matrix.one_apply]
  intro u v huv
  have hleft := congrArg (fun x ↦ (optimalProlongation hM hA hcard)ᵀ *ᵥ (M_tilde *ᵥ x))
    (show optimalProlongation hM hA hcard *ᵥ (u - v) = 0 by rw [Matrix.mulVec_sub, huv, sub_self])
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hgram, Matrix.one_mulVec, Matrix.mulVec_zero,
    Matrix.mulVec_zero] at hleft
  exact sub_eq_zero.mp hleft

private lemma dotProduct_a_invSqrt_m_eq_inner (A : Matrix I I ℝ) {M_tilde : Matrix I I ℝ}
    (hM : M_tilde.PosDef) (u : EuclideanSpace ℝ I) :
    (hM.invSqrt *ᵥ u.ofLp) ⬝ᵥ (A *ᵥ (hM.invSqrt *ᵥ u.ofLp)) =
      RCLike.re ⟪(symmTransformed A hM).toEuclideanLin u, u⟫_ℝ := by
  rw [RCLike.re_to_real, real_inner_comm, inner_toEuclideanLin_real, symmTransformed_def,
    mulVec_dotProduct_eq, hM.isSymm_invSqrt.eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_assoc]

private lemma dotProduct_m_invSqrt_m_eq_sq_norm {M_tilde : Matrix I I ℝ} (hM : M_tilde.PosDef)
    (u : EuclideanSpace ℝ I) :
    (hM.invSqrt *ᵥ u.ofLp) ⬝ᵥ (M_tilde *ᵥ (hM.invSqrt *ᵥ u.ofLp)) = ‖u‖ ^ 2 := by
  rw [mulVec_dotProduct_eq, hM.isSymm_invSqrt.eq, invSqrt_mulVec_self_mulVec_invSqrt,
    dotProduct_ofLp_self_eq_sq_norm]

private noncomputable def mSqrtEquiv {M_tilde : Matrix I I ℝ} (hM : M_tilde.PosDef) :
    EuclideanSpace ℝ I ≃ₗ[ℝ] (I → ℝ) where
  toFun u := hM.invSqrt *ᵥ u.ofLp
  invFun e := WithLp.toLp 2 (CFC.sqrt M_tilde *ᵥ e)
  map_add' _ _ := by simp [Matrix.mulVec_add]
  map_smul' _ _ := by simp [Matrix.mulVec_smul]
  left_inv u := WithLp.ofLp_injective 2 (by simp [Matrix.mulVec_mulVec, hM.sqrt_mul_invSqrt])
  right_inv e := by simp [Matrix.mulVec_mulVec, hM.invSqrt_mul_sqrt]

private noncomputable def aSqrtEquiv {A : Matrix I I ℝ} (hA : A.PosDef) :
    EuclideanSpace ℝ I ≃ₗ[ℝ] (I → ℝ) where
  toFun w := hA.invSqrt *ᵥ w.ofLp
  invFun e := WithLp.toLp 2 (CFC.sqrt A *ᵥ e)
  map_add' _ _ := by simp [Matrix.mulVec_add]
  map_smul' _ _ := by simp [Matrix.mulVec_smul]
  left_inv w := WithLp.ofLp_injective 2 (by simp [Matrix.mulVec_mulVec, hA.sqrt_mul_invSqrt])
  right_inv e := by simp [Matrix.mulVec_mulVec, hA.invSqrt_mul_sqrt]

/-- **Optimal subspace lower bound (`M_tilde`-orthogonal form)**: for any prolongation
`P : Matrix I C ℝ` with `Fintype.card C < Fintype.card I`, there exists a nonzero vector `e`
`M_tilde`-orthogonal to `range P.mulVecLin` whose Rayleigh quotient is at most `μ_{n_c}`. -/
theorem exists_mOrthogonal_rayleigh_le {C : Type*} [Fintype C] {M_tilde A : Matrix I I ℝ}
    (hM : M_tilde.PosDef) (hA : A.PosDef) (hlt : Fintype.card C < Fintype.card I)
    (P : Matrix I C ℝ) :
    ∃ e : I → ℝ, e ≠ 0 ∧ (∀ y ∈ LinearMap.range P.mulVecLin, y ⬝ᵥ (M_tilde *ᵥ e) = 0) ∧
      e ⬝ᵥ (A *ᵥ e) ≤
        genEigenvalue hM hA ⟨Fintype.card C, hlt⟩ * (e ⬝ᵥ (M_tilde *ᵥ e)) := by
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr (symmTransformed_posDef hM hA).isHermitian
  let U : Submodule ℝ (EuclideanSpace ℝ I) :=
    (LinearMap.range P.mulVecLin).map (mSqrtEquiv hM).symm.toLinearMap
  have hU_le : Module.finrank ℝ U ≤ Fintype.card C := by
    dsimp only [U]
    rw [LinearEquiv.finrank_map_eq]
    exact (LinearMap.finrank_range_le P.mulVecLin).trans (by simp)
  have hUorth_ge : Fintype.card I - Fintype.card C ≤ Module.finrank ℝ (Uᗮ : Submodule ℝ _) := by
    have hsum := Submodule.finrank_add_finrank_orthogonal U
    rw [finrank_euclideanSpace] at hsum
    omega
  let k : Fin (Fintype.card I) := ⟨Fintype.card C, hlt⟩
  have hk_dim : (k.rev : ℕ) + 1 ≤ Module.finrank ℝ (Uᗮ : Submodule ℝ _) := by
    simp only [k, Fin.val_rev]
    omega
  obtain ⟨u, hu_mem, hu_norm, hu_le⟩ :=
    hT.exists_unit_vector_re_inner_le_eigenvalue_of_le_finrank finrank_euclideanSpace
      k.rev Uᗮ hk_dim
  refine ⟨mSqrtEquiv hM u, ?_, ?_, ?_⟩
  · intro h0
    have h0' : u = 0 := (mSqrtEquiv hM).injective (by simpa using h0)
    simp [h0'] at hu_norm
  · intro y hy
    rw [Submodule.mem_orthogonal] at hu_mem
    have hu_y := hu_mem ((mSqrtEquiv hM).symm y) (Submodule.mem_map_of_mem hy)
    have hinner : ⟪(mSqrtEquiv hM).symm y, u⟫_ℝ = y ⬝ᵥ (M_tilde *ᵥ mSqrtEquiv hM u) := by
      have hsqrt_eq : (CFC.sqrt M_tilde)ᵀ = CFC.sqrt M_tilde :=
        Matrix.conjTranspose_eq_transpose_of_trivial (CFC.sqrt M_tilde) ▸
          (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M_tilde)).isHermitian.eq
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      change (CFC.sqrt M_tilde *ᵥ y) ⬝ᵥ u.ofLp = y ⬝ᵥ (M_tilde *ᵥ (hM.invSqrt *ᵥ u.ofLp))
      rw [mulVec_dotProduct_eq, hsqrt_eq, self_mulVec_invSqrt hM u.ofLp]
    exact hinner ▸ hu_y
  · change (hM.invSqrt *ᵥ u.ofLp) ⬝ᵥ (A *ᵥ (hM.invSqrt *ᵥ u.ofLp)) ≤
      genEigenvalue hM hA k * ((hM.invSqrt *ᵥ u.ofLp) ⬝ᵥ (M_tilde *ᵥ (hM.invSqrt *ᵥ u.ofLp)))
    rw [dotProduct_a_invSqrt_m_eq_inner A hM u, dotProduct_m_invSqrt_m_eq_sq_norm hM u, hu_norm,
      one_pow, mul_one]
    exact hu_le

/-- **Optimal subspace lower bound (`A`-orthogonal form)**: for any prolongation
`P : Matrix I C ℝ` with `Fintype.card C < Fintype.card I`, there exists a nonzero vector `e`
`A`-orthogonal to `range P.mulVecLin` whose Rayleigh quotient is at most `μ_{n_c}`. -/
theorem exists_aOrthogonal_rayleigh_le {C : Type*} [Fintype C] {M_tilde A : Matrix I I ℝ}
    (hM : M_tilde.PosDef) (hA : A.PosDef) (hlt : Fintype.card C < Fintype.card I)
    (P : Matrix I C ℝ) :
    ∃ e : I → ℝ, e ≠ 0 ∧ (∀ y ∈ LinearMap.range P.mulVecLin, y ⬝ᵥ (A *ᵥ e) = 0) ∧
      e ⬝ᵥ (A *ᵥ e) ≤
        genEigenvalue hM hA ⟨Fintype.card C, hlt⟩ * (e ⬝ᵥ (M_tilde *ᵥ e)) := by
  let B_tilde : Matrix I I ℝ := hA.invSqrt * M_tilde * hA.invSqrt
  have hsqrt_eq : (CFC.sqrt A)ᵀ = CFC.sqrt A :=
    Matrix.conjTranspose_eq_transpose_of_trivial (CFC.sqrt A) ▸
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  let wVec : Fin (Fintype.card I) → EuclideanSpace ℝ I := fun j ↦
    (Real.sqrt (genEigenvalue hM hA j))⁻¹ •
      WithLp.toLp 2 (CFC.sqrt A *ᵥ genEigenvector hM hA j)
  have hw_ortho : Orthonormal ℝ wVec := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi_pos : 0 < genEigenvalue hM hA i := genEigenvalue_pos hM hA i
    have hdot : (CFC.sqrt A *ᵥ genEigenvector hM hA j) ⬝ᵥ
        (CFC.sqrt A *ᵥ genEigenvector hM hA i) =
        if i = j then genEigenvalue hM hA i else 0 := by
      rw [mulVec_dotProduct_eq, hsqrt_eq, Matrix.mulVec_mulVec,
        CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg, genEigenvector_aOrthogonal]
      by_cases hij : i = j <;> simp [hij, eq_comm]
    rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
      EuclideanSpace.inner_eq_star_dotProduct]
    change (Real.sqrt (genEigenvalue hM hA i))⁻¹ * ((Real.sqrt (genEigenvalue hM hA j))⁻¹ *
        ((CFC.sqrt A *ᵥ genEigenvector hM hA j) ⬝ᵥ (CFC.sqrt A *ᵥ genEigenvector hM hA i))) = _
    rw [hdot]
    split_ifs with hij
    · subst hij
      rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hi_pos.le, inv_mul_cancel₀ hi_pos.ne']
    · simp
  let bA : OrthonormalBasis (Fin (Fintype.card I)) ℝ (EuclideanSpace ℝ I) :=
    OrthonormalBasis.mk hw_ortho (hw_ortho.linearIndependent.span_eq_top_of_card_eq_finrank'
      (by simp [finrank_euclideanSpace])).ge
  have hbA_eig : ∀ j, B_tilde.toEuclideanLin (bA j) = (genEigenvalue hM hA j)⁻¹ • bA j := by
    intro j
    apply WithLp.ofLp_injective 2
    have hbj : (bA j).ofLp = (Real.sqrt (genEigenvalue hM hA j))⁻¹ •
        (CFC.sqrt A *ᵥ genEigenvector hM hA j) := by rw [OrthonormalBasis.coe_mk]; rfl
    change B_tilde *ᵥ (bA j).ofLp = (genEigenvalue hM hA j)⁻¹ • (bA j).ofLp
    rw [hbj, Matrix.mulVec_smul, smul_comm]
    congr 1
    have hM_ge : M_tilde *ᵥ genEigenvector hM hA j =
        (genEigenvalue hM hA j)⁻¹ • (A *ᵥ genEigenvector hM hA j) := by
      rw [mulVec_genEigenvector, smul_smul, inv_mul_cancel₀ (genEigenvalue_pos hM hA j).ne',
        one_smul]
    dsimp only [B_tilde]
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec (genEigenvector hM hA j),
      hA.invSqrt_mul_sqrt, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hM_ge, Matrix.mulVec_smul,
      invSqrt_mulVec_self]
  let W : Submodule ℝ (EuclideanSpace ℝ I) :=
    (LinearMap.range P.mulVecLin).map (aSqrtEquiv hA).symm.toLinearMap
  have hW_le : Module.finrank ℝ W ≤ Fintype.card C := by
    dsimp only [W]; rw [LinearEquiv.finrank_map_eq]
    exact (LinearMap.finrank_range_le P.mulVecLin).trans (by simp)
  have hWorth_ge : Fintype.card I - Fintype.card C ≤ Module.finrank ℝ (Wᗮ : Submodule ℝ _) := by
    have hsum := Submodule.finrank_add_finrank_orthogonal W
    rw [finrank_euclideanSpace] at hsum; omega
  let k : Fin (Fintype.card I) := ⟨Fintype.card C, hlt⟩
  let U : Submodule ℝ (EuclideanSpace ℝ I) := bA.spanIndices ↑(Finset.Iic k)
  have hU_dim : Module.finrank ℝ U = Fintype.card C + 1 := by
    dsimp only [U]; rw [bA.finrank_spanIndices, Fin.card_Iic]
  have hinf : U ⊓ Wᗮ ≠ ⊥ :=
    Submodule.inf_ne_bot_of_finrank_lt (by rw [finrank_euclideanSpace]; omega)
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf
  obtain ⟨hzU, hzW⟩ := Submodule.mem_inf.mp hz
  let w : EuclideanSpace ℝ I := ‖z‖⁻¹ • z
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz0)]
  have hlow : (genEigenvalue hM hA k)⁻¹ ≤ ⟪B_tilde.toEuclideanLin w, w⟫_ℝ := by
    have hle := LinearMap.le_re_inner_of_eigenbasis B_tilde.toEuclideanLin bA hbA_eig
      (s := ↑(Finset.Iic k)) (c := (genEigenvalue hM hA k)⁻¹) (fun i hi ↦
        inv_anti₀ (genEigenvalue_pos hM hA i)
          (genEigenvalue_monotone hM hA (by simpa using hi))) (x := w) (U.smul_mem _ hzU)
    simpa only [hw_norm, one_pow, mul_one, RCLike.re_to_real] using hle
  refine ⟨aSqrtEquiv hA w, fun h0 ↦ by
      have hw0 : w = 0 := (aSqrtEquiv hA).injective (by simpa using h0)
      simp [hw0] at hw_norm,
    fun y hy ↦ ?_, ?_⟩
  · have hwW' := Wᗮ.smul_mem (‖z‖⁻¹) hzW
    rw [Submodule.mem_orthogonal] at hwW'
    have hw_y := hwW' ((aSqrtEquiv hA).symm y) (Submodule.mem_map_of_mem hy)
    have hinner : ⟪(aSqrtEquiv hA).symm y, w⟫_ℝ = y ⬝ᵥ (A *ᵥ aSqrtEquiv hA w) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      change (CFC.sqrt A *ᵥ y) ⬝ᵥ w.ofLp = y ⬝ᵥ (A *ᵥ (hA.invSqrt *ᵥ w.ofLp))
      rw [mulVec_dotProduct_eq, hsqrt_eq, self_mulVec_invSqrt hA w.ofLp]
    exact hinner ▸ hw_y
  · have hA_eq : aSqrtEquiv hA w ⬝ᵥ (A *ᵥ aSqrtEquiv hA w) = 1 := by
      change (hA.invSqrt *ᵥ w.ofLp) ⬝ᵥ (A *ᵥ (hA.invSqrt *ᵥ w.ofLp)) = 1
      rw [mulVec_dotProduct_eq, hA.isSymm_invSqrt.eq, invSqrt_mulVec_self_mulVec_invSqrt,
        dotProduct_ofLp_self_eq_sq_norm, hw_norm, one_pow]
    have hM_eq : aSqrtEquiv hA w ⬝ᵥ (M_tilde *ᵥ aSqrtEquiv hA w) =
        ⟪B_tilde.toEuclideanLin w, w⟫_ℝ := by
      change (hA.invSqrt *ᵥ w.ofLp) ⬝ᵥ (M_tilde *ᵥ (hA.invSqrt *ᵥ w.ofLp)) = _
      rw [real_inner_comm, inner_toEuclideanLin_real]
      simp only [B_tilde, mulVec_dotProduct_eq, hA.isSymm_invSqrt.eq, Matrix.mulVec_mulVec,
        Matrix.mul_assoc]
    rw [hA_eq, hM_eq]
    have hμ_pos := genEigenvalue_pos hM hA k
    exact (mul_inv_cancel₀ hμ_pos.ne').symm.trans_le (mul_le_mul_of_nonneg_left hlow hμ_pos.le)

/-- **Optimal subspace achievability (`M_tilde`-orthogonal form)**: for `P_opt` spanning
`{v_0, ..., v_{n_c - 1}}`, every `e` `M_tilde`-orthogonal to `range P_opt.mulVecLin` satisfies
`μ_{n_c} * (e ⬝ᵥ (M_tilde *ᵥ e)) ≤ e ⬝ᵥ (A *ᵥ e)`. -/
theorem optimalProlongation_mOrthogonal_rayleigh_ge {C : Type*} [Fintype C]
    {M_tilde A : Matrix I I ℝ} (hM : M_tilde.PosDef) (hA : A.PosDef)
    (hlt : Fintype.card C < Fintype.card I) (e : I → ℝ)
    (he : ∀ y ∈ LinearMap.range (optimalProlongation hM hA hlt.le).mulVecLin,
      y ⬝ᵥ (M_tilde *ᵥ e) = 0) :
    genEigenvalue hM hA ⟨Fintype.card C, hlt⟩ * (e ⬝ᵥ (M_tilde *ᵥ e)) ≤ e ⬝ᵥ (A *ᵥ e) := by
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr (symmTransformed_posDef hM hA).isHermitian
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  let u : EuclideanSpace ℝ I := (mSqrtEquiv hM).symm e
  have he_eq : e = hM.invSqrt *ᵥ u.ofLp := ((mSqrtEquiv hM).apply_symm_apply e).symm
  let k : Fin (Fintype.card I) := ⟨Fintype.card C, hlt⟩
  let s : Set (Fin (Fintype.card I)) := {j | (j.rev : ℕ) < Fintype.card C}
  have hu_orth : u ∈ (b.spanIndices s)ᗮ := by
    rw [b.spanIndices_eq_span, Submodule.mem_orthogonal]
    refine fun x hx ↦ Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
      (fun _ _ _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hx
    rintro _ ⟨j, hj, rfl⟩
    have hy_mem : genEigenvector hM hA j.rev ∈
        LinearMap.range (optimalProlongation hM hA hlt.le).mulVecLin := by
      rw [range_optimalProlongation_mulVecLin]; exact Submodule.subset_span ⟨j.rev, hj, rfl⟩
    have horth := he _ hy_mem
    have hinner : ⟪b j, u⟫_ℝ = genEigenvector hM hA j.rev ⬝ᵥ (M_tilde *ᵥ e) := by
      rw [he_eq, genEigenvector_def, mulVec_dotProduct_eq, hM.isSymm_invSqrt.eq,
        invSqrt_mulVec_self_mulVec_invSqrt, Fin.rev_rev, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct_comm]
      simp [b]
    exact hinner ▸ horth
  have hu_mem : u ∈ b.spanIndices (Set.Iic k.rev) := by
    rw [b.orthogonal_spanIndices s] at hu_orth
    refine b.spanIndices_mono (fun j hj ↦ ?_) hu_orth
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, Fin.val_rev, s] at hj
    simp only [Set.mem_Iic, Fin.le_def, Fin.val_rev, k]; have hj_lt := j.isLt; omega
  have hge := hT.le_re_inner_apply_self_of_mem_spanIndices finrank_euclideanSpace
    (s := Set.Iic k.rev) (c := genEigenvalue hM hA k)
    (fun _ hj ↦ hT.eigenvalues_antitone finrank_euclideanSpace hj) hu_mem
  rwa [he_eq, dotProduct_a_invSqrt_m_eq_inner A hM u, dotProduct_m_invSqrt_m_eq_sq_norm hM u]

/-- **Optimal subspace achievability (`A`-orthogonal form)**: for `P_opt` spanning
`{v_0, ..., v_{n_c - 1}}`, every `e` `A`-orthogonal to `range P_opt.mulVecLin` satisfies
`μ_{n_c} * (e ⬝ᵥ (M_tilde *ᵥ e)) ≤ e ⬝ᵥ (A *ᵥ e)`. -/
theorem optimalProlongation_aOrthogonal_rayleigh_ge {C : Type*} [Fintype C]
    {M_tilde A : Matrix I I ℝ} (hM : M_tilde.PosDef) (hA : A.PosDef)
    (hlt : Fintype.card C < Fintype.card I) (e : I → ℝ)
    (he : ∀ y ∈ LinearMap.range (optimalProlongation hM hA hlt.le).mulVecLin,
      y ⬝ᵥ (A *ᵥ e) = 0) :
    genEigenvalue hM hA ⟨Fintype.card C, hlt⟩ * (e ⬝ᵥ (M_tilde *ᵥ e)) ≤ e ⬝ᵥ (A *ᵥ e) := by
  refine optimalProlongation_mOrthogonal_rayleigh_ge hM hA hlt e fun y hy ↦ ?_
  rw [range_optimalProlongation_mulVecLin] at hy
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [add_dotProduct, ha, hb, add_zero])
    (fun _ _ _ ha ↦ by rw [smul_dotProduct, ha, smul_zero]) hy
  rintro _ ⟨j, hj, rfl⟩
  have hyA : genEigenvector hM hA j ∈
      LinearMap.range (optimalProlongation hM hA hlt.le).mulVecLin := by
    rw [range_optimalProlongation_mulVecLin]; exact Submodule.subset_span ⟨j, hj, rfl⟩
  have hAe := he _ hyA
  rw [dotProduct_comm, mulVec_dotProduct_eq, hA.isHermitian.isSymm.eq, dotProduct_comm,
    mulVec_genEigenvector, smul_dotProduct, smul_eq_mul] at hAe
  have hMe := (mul_eq_zero.mp hAe).resolve_left (genEigenvalue_pos hM hA j).ne'
  rwa [mulVec_dotProduct_eq, hM.isHermitian.isSymm.eq] at hMe

/-- **Optimal two-grid approximation constant `1 / μ_{n_c}` for any `P` spanning the lowest `n_c`
generalized eigenmodes (Eq. (2.4))**: for any `P : Matrix I C ℝ` with
`range P.mulVecLin = span {v_0, ..., v_{n_c - 1}}`, `P.mulVec` is injective and every fine vector
`x` satisfies `‖(1 - P (Pᵀ A P)⁻¹ Pᵀ A) x‖_{M_tilde}^2 ≤ (1 / μ_{n_c}) * ‖x‖_A^2`. -/
theorem twoGrid_approx_le_of_range_eq {C : Type*} [Fintype C] [DecidableEq C]
    {M_tilde A : Matrix I I ℝ} (hM : M_tilde.PosDef) (hA : A.PosDef)
    (hlt : Fintype.card C < Fintype.card I) (P : Matrix I C ℝ)
    (hrange : LinearMap.range P.mulVecLin =
      Submodule.span ℝ {v : I → ℝ | ∃ k : Fin (Fintype.card I),
        (k : ℕ) < Fintype.card C ∧ v = genEigenvector hM hA k}) :
    Function.Injective P.mulVec ∧
      ∀ x : I → ℝ,
        let e := Matrix.amgErrorPropagation Pᵀ A P *ᵥ x
        e ⬝ᵥ (M_tilde *ᵥ e) ≤
          (genEigenvalue hM hA ⟨Fintype.card C, hlt⟩)⁻¹ * (x ⬝ᵥ (A *ᵥ x)) := by
  have hrange_opt : LinearMap.range P.mulVecLin =
      LinearMap.range (optimalProlongation hM hA hlt.le).mulVecLin :=
    hrange.trans (range_optimalProlongation_mulVecLin hM hA hlt.le).symm
  have hP_inj : Function.Injective P.mulVec := by
    have hopt_rk := LinearMap.finrank_range_add_finrank_ker
      (optimalProlongation hM hA hlt.le).mulVecLin
    rw [LinearMap.ker_eq_bot.mpr (optimalProlongation_mulVec_injective hM hA hlt.le),
      finrank_bot, add_zero] at hopt_rk
    have hP_rk := LinearMap.finrank_range_add_finrank_ker P.mulVecLin
    rw [hrange_opt, hopt_rk, Nat.add_eq_left] at hP_rk
    exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hP_rk)
  refine ⟨hP_inj, fun x ↦ ?_⟩
  dsimp only
  set e := Matrix.amgErrorPropagation Pᵀ A P *ᵥ x
  have hAc : IsUnit (Matrix.amgCoarseMatrix Pᵀ A P) := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.posDef_amgCoarseMatrix hA hP_inj).isUnit
  have he_aOrth : ∀ y ∈ LinearMap.range (optimalProlongation hM hA hlt.le).mulVecLin,
      y ⬝ᵥ (A *ᵥ e) = 0 := by
    intro y hy; rcases hrange_opt ▸ hy with ⟨u, rfl⟩
    rw [Matrix.mulVecLin_apply, mulVec_dotProduct_eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.restriction_mul_mul_amgErrorPropagation hAc, Matrix.zero_mulVec, dotProduct_zero]
  have hray := optimalProlongation_aOrthogonal_rayleigh_ge hM hA hlt e he_aOrth
  have he_A_le : e ⬝ᵥ (A *ᵥ e) ≤ x ⬝ᵥ (A *ᵥ x) := by
    simpa only [e, Matrix.conjTranspose_eq_transpose_of_trivial, star_trivial] using
      Matrix.amgErrorPropagation_energy_le hA hP_inj x
  have hμ_pos := genEigenvalue_pos hM hA ⟨Fintype.card C, hlt⟩
  exact ((le_inv_mul_iff₀ hμ_pos).mpr hray).trans
    (mul_le_mul_of_nonneg_left he_A_le (inv_nonneg.mpr hμ_pos.le))

/-- **Optimal two-grid approximation constant `1 / μ_{n_c}` for `P_opt`**: for any fine vector
`x`, the `A`-orthogonal error propagation `E_c x = (1 - P_opt (P_optᵀ A P_opt)⁻¹ P_optᵀ A) x`
satisfies `‖E_c x‖_{M_tilde}^2 ≤ (1 / μ_{n_c}) * ‖x‖_A^2`. -/
theorem optimalProlongation_twoGrid_approx_le {C : Type*} [Fintype C] [DecidableEq C]
    {M_tilde A : Matrix I I ℝ} (hM : M_tilde.PosDef) (hA : A.PosDef)
    (hlt : Fintype.card C < Fintype.card I) (x : I → ℝ) :
    let P_opt := optimalProlongation hM hA hlt.le
    let e := Matrix.amgErrorPropagation P_optᵀ A P_opt *ᵥ x
    e ⬝ᵥ (M_tilde *ᵥ e) ≤ (genEigenvalue hM hA ⟨Fintype.card C, hlt⟩)⁻¹ * (x ⬝ᵥ (A *ᵥ x)) :=
  (twoGrid_approx_le_of_range_eq hM hA hlt (optimalProlongation hM hA hlt.le)
    (range_optimalProlongation_mulVecLin hM hA hlt.le)).2 x

/-- **Minimax optimality converse**: for ANY prolongation `P : Matrix I C ℝ` (with
`Fintype.card C < Fintype.card I`), there exists `e ≠ 0` such that the best `M_tilde`-norm
approximation error from `range P` is at least `(1 / μ_{n_c}) * (e ⬝ᵥ (A *ᵥ e))`, and if
`P.mulVec` is injective, the Galerkin error propagator `E_c` also has `‖E_c e‖_{M_tilde}^2 ≥
(1 / μ_{n_c}) * ‖e‖_A^2`. -/
theorem exists_twoGrid_approx_ge {C : Type*} [Fintype C] [DecidableEq C]
    {M_tilde A : Matrix I I ℝ} (hM : M_tilde.PosDef) (hA : A.PosDef)
    (hlt : Fintype.card C < Fintype.card I) (P : Matrix I C ℝ) :
    (∃ e : I → ℝ, e ≠ 0 ∧ ∀ u : C → ℝ,
      (genEigenvalue hM hA ⟨Fintype.card C, hlt⟩)⁻¹ * (e ⬝ᵥ (A *ᵥ e)) ≤
        (e - P *ᵥ u) ⬝ᵥ (M_tilde *ᵥ (e - P *ᵥ u))) ∧
    (Function.Injective P.mulVec →
      ∃ e : I → ℝ, e ≠ 0 ∧
        (genEigenvalue hM hA ⟨Fintype.card C, hlt⟩)⁻¹ * (e ⬝ᵥ (A *ᵥ e)) ≤
          (Matrix.amgErrorPropagation Pᵀ A P *ᵥ e) ⬝ᵥ
            (M_tilde *ᵥ (Matrix.amgErrorPropagation Pᵀ A P *ᵥ e))) := by
  have hμ_pos := genEigenvalue_pos hM hA ⟨Fintype.card C, hlt⟩
  refine ⟨?_, fun hP_inj ↦ ?_⟩
  · obtain ⟨e, he0, he_orth, hle⟩ := exists_mOrthogonal_rayleigh_le hM hA hlt P
    refine ⟨e, he0, fun u ↦ ?_⟩
    have hPu_orth : (P *ᵥ u) ⬝ᵥ (M_tilde *ᵥ e) = 0 := he_orth (P *ᵥ u) ⟨u, rfl⟩
    have hPu_orth' : e ⬝ᵥ (M_tilde *ᵥ (P *ᵥ u)) = 0 := by
      simpa only [star_trivial] using
        (hM.isHermitian.star_dotProduct_mulVec_comm (P *ᵥ u) e).symm.trans (by simp [hPu_orth])
    have hexp : (e - P *ᵥ u) ⬝ᵥ (M_tilde *ᵥ (e - P *ᵥ u)) =
        e ⬝ᵥ (M_tilde *ᵥ e) + (P *ᵥ u) ⬝ᵥ (M_tilde *ᵥ (P *ᵥ u)) := by
      rw [sub_dotProduct, Matrix.mulVec_sub, dotProduct_sub, dotProduct_sub, hPu_orth,
        hPu_orth']; ring
    have hPu_nonneg : 0 ≤ (P *ᵥ u) ⬝ᵥ (M_tilde *ᵥ (P *ᵥ u)) := by
      simpa only [star_trivial] using hM.posSemidef.dotProduct_mulVec_nonneg (P *ᵥ u)
    exact ((inv_mul_le_iff₀ hμ_pos).mpr hle).trans (hexp.symm ▸ le_add_of_nonneg_right hPu_nonneg)
  · obtain ⟨e, he0, he_orth, hle⟩ := exists_aOrthogonal_rayleigh_le hM hA hlt P
    have hP_Ae : Pᵀ *ᵥ (A *ᵥ e) = 0 := by
      ext c; have hc := he_orth (P *ᵥ Pi.single c 1) ⟨Pi.single c 1, rfl⟩
      rwa [mulVec_dotProduct_eq, dotProduct_comm, dotProduct_single, mul_one] at hc
    have hEe : Matrix.amgErrorPropagation Pᵀ A P *ᵥ e = e := by
      rw [Matrix.amgErrorPropagation_def, Matrix.sub_mulVec, Matrix.one_mulVec,
        Matrix.amgCoarseCorrection_def]
      simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hP_Ae, Matrix.mulVec_zero, sub_zero]
    refine ⟨e, he0, ?_⟩; rw [hEe]
    exact (inv_mul_le_iff₀ hμ_pos).mpr hle

/-- Specialized `F ⊕ C` version of `exists_mOrthogonal_rayleigh_le` when `[Nonempty F]`. -/
theorem exists_mOrthogonal_rayleigh_le_cf {F C : Type*} [Fintype F] [Fintype C]
    [DecidableEq F] [DecidableEq C] [Nonempty F] {M_tilde A : Matrix (F ⊕ C) (F ⊕ C) ℝ}
    (hM : M_tilde.PosDef) (hA : A.PosDef) (P : Matrix (F ⊕ C) C ℝ) :
    ∃ e : F ⊕ C → ℝ, e ≠ 0 ∧ (∀ y ∈ LinearMap.range P.mulVecLin, y ⬝ᵥ (M_tilde *ᵥ e) = 0) ∧
      e ⬝ᵥ (A *ᵥ e) ≤ genEigenvalue hM hA ⟨Fintype.card C,
        by simp [Fintype.card_sum, Fintype.card_pos]⟩ * (e ⬝ᵥ (M_tilde *ᵥ e)) :=
  exists_mOrthogonal_rayleigh_le hM hA (by simp [Fintype.card_sum, Fintype.card_pos]) P

/-- Specialized `F ⊕ C` version of `optimalProlongation_mOrthogonal_rayleigh_ge` when
`[Nonempty F]`. -/
theorem optimalProlongation_mOrthogonal_rayleigh_ge_cf {F C : Type*} [Fintype F] [Fintype C]
    [DecidableEq F] [DecidableEq C] [Nonempty F] {M_tilde A : Matrix (F ⊕ C) (F ⊕ C) ℝ}
    (hM : M_tilde.PosDef) (hA : A.PosDef) (e : F ⊕ C → ℝ)
    (he : ∀ y ∈ LinearMap.range (optimalProlongation hM hA (by simp [Fintype.card_sum,
        Fintype.card_pos] : Fintype.card C < Fintype.card (F ⊕ C)).le).mulVecLin,
      y ⬝ᵥ (M_tilde *ᵥ e) = 0) :
    genEigenvalue hM hA ⟨Fintype.card C, by simp [Fintype.card_sum, Fintype.card_pos]⟩ *
      (e ⬝ᵥ (M_tilde *ᵥ e)) ≤ e ⬝ᵥ (A *ᵥ e) :=
  optimalProlongation_mOrthogonal_rayleigh_ge hM hA (by simp [Fintype.card_sum,
    Fintype.card_pos]) e he

end GeneralizedEigenmodes

/-! ### 5. Non-Vacuity Witness (1D Dirichlet Laplacian on `Fin 2 ⊕ Fin 2`) -/

section Witness

/-- Concrete `Fin 2 ⊕ Fin 2` 1D Dirichlet Laplacian witness with `F = {1, 2}` and `C = {0, 3}`:
verifies `A.PosDef`, `A ≠ 1`, `A_fc ≠ 0`, explicit ideal prolongation, zero F-row energy,
explicit coarse Schur complement, and strict trace optimality against `W = 0`. -/
theorem exists_classicalAMG_dirichletLaplacian_witness :
    let A_ff : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else -1
    let A_fc : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then -1 else 0
    let A_cc : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 0
    let A := cfBlockMatrix A_ff A_fc A_cc
    let W_id : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 / 3 else 1 / 3
    let S_c : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 4 / 3 else -1 / 3
    A.PosDef ∧ A ≠ 1 ∧ A_fc ≠ 0 ∧
      idealProlongationFC A_ff A_fc = prolongation W_id ∧
      (∀ f c : Fin 2, (A * idealProlongationFC A_ff A_fc) (Sum.inl f) c = 0) ∧
      coarseSchur A_ff A_fc A_cc = S_c ∧
      ((prolongation (idealWeight A_ff A_fc))ᵀ * A * prolongation (idealWeight A_ff A_fc)).trace <
        ((prolongation (0 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ * A * prolongation 0).trace ∧
      ((prolongation (idealWeight A_ff A_fc))ᵀ * A * prolongation (idealWeight A_ff A_fc)).trace =
        (8 : ℝ) / 3 ∧
      ((prolongation (0 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ * A * prolongation 0).trace = 4 := by
  intro A_ff A_fc A_cc A W_id S_c
  have hSymm : A.IsSymm := isSymm_cfBlockMatrix A_fc
    (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
    (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
  have hA : A.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hSymm fun x hx ↦ ?_
    have hquad : star x ⬝ᵥ (A *ᵥ x) = x (Sum.inr 0) ^ 2 + (x (Sum.inr 0) - x (Sum.inl 0)) ^ 2 +
        (x (Sum.inl 0) - x (Sum.inl 1)) ^ 2 + (x (Sum.inl 1) - x (Sum.inr 1)) ^ 2 +
        x (Sum.inr 1) ^ 2 := by
      simp only [dotProduct, mulVec, Fintype.sum_sum_type, Fin.sum_univ_two, star_trivial, A,
        cfBlockMatrix_apply₁₁, cfBlockMatrix_apply₁₂, cfBlockMatrix_apply₂₁,
        cfBlockMatrix_apply₂₂, A_ff, A_fc, A_cc, Matrix.of_apply]; norm_num; ring
    rw [hquad]
    refine lt_of_le_of_ne (by positivity) fun h0 ↦ hx ?_
    have hc1 : x (Sum.inr 1) = 0 := by nlinarith [sq_nonneg (x (Sum.inr 1))]
    have hf1 : x (Sum.inl 1) = 0 := by nlinarith [sq_nonneg (x (Sum.inl 1) - x (Sum.inr 1))]
    have hf0 : x (Sum.inl 0) = 0 := by nlinarith [sq_nonneg (x (Sum.inl 0) - x (Sum.inl 1))]
    have hc0 : x (Sum.inr 0) = 0 := by nlinarith [sq_nonneg (x (Sum.inr 0) - x (Sum.inl 0))]
    exact funext fun | Sum.inl i => by fin_cases i <;> assumption
                     | Sum.inr j => by fin_cases j <;> assumption
  have hAff_inv : A_ff⁻¹ = W_id := Matrix.inv_eq_right_inv (by ext i j; fin_cases i <;>
    fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, A_ff, W_id] <;> norm_num)
  have hWid : idealWeight A_ff A_fc = W_id := by
    rw [idealWeight_def, hAff_inv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, W_id, A_fc]
  have hSc : coarseSchur A_ff A_fc A_cc = S_c := by
    rw [coarseSchur_eq_sub, hAff_inv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, A_cc, A_fc, W_id, S_c] <;> norm_num
  have htr_id : ((prolongation (idealWeight A_ff A_fc))ᵀ * A *
      prolongation (idealWeight A_ff A_fc)).trace = (8 : ℝ) / 3 := by
    rw [← idealProlongationFC_def,
      idealProlongationFC_transpose_mul A_fc A_cc (posDef_ff_of_cfBlockMatrix hA).isUnit, hSc]
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, S_c, Matrix.of_apply]; norm_num
  have htr_zero : ((prolongation (0 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ * A *
      prolongation 0).trace = 4 := by
    rw [trace_galerkinCoarse_prolongation_eq hA 0, hSc, hWid]
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.transpose_apply, zero_sub, S_c, W_id, A_ff, Matrix.of_apply]; norm_num
  exact ⟨hA,
    fun h1 ↦ by have h00 := congrFun (congrFun h1 (Sum.inl 0)) (Sum.inl 0); simp [A, A_ff] at h00,
    fun h0 ↦ by have h00 := congrFun (congrFun h0 0) 0; simp [A_fc] at h00,
    by rw [idealProlongationFC_def, hWid],
    fun f c ↦ mul_idealProlongationFC_apply_inl A_fc A_cc
      (posDef_ff_of_cfBlockMatrix hA).isUnit f c,
    hSc, by rw [htr_id, htr_zero]; norm_num, htr_id, htr_zero⟩

end Witness

end Papers.arxiv_2208_02995

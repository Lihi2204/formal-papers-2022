module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Chen, Per-Gunnar Martinsson, "Solving
   Linear Systems on a GPU with Hierarchically Off-Diagonal Low-Rank Approximations",
   arXiv:2208.06290 (v1), https://arxiv.org/abs/2208.06290. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06290.NonrecursiveAlgorithm
import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Recursive HODLR Solver, Woodbury Inversion Step, and Three-Level Unrolling

Formalization of the recursive Hierarchically Off-Diagonal Low-Rank (HODLR) solver, block Woodbury
inversion formula, parent-node coupling system, multi-level recursion, and three-level leaf
unrolling for Chao Chen and Per-Gunnar Martinsson, *Solving Linear Systems on a GPU with
Hierarchically Off-Diagonal Low-Rank Approximations* (`arXiv:2208.06290v1`), Sections III.A–III.B.
All declarations are proved under standard Lean axioms.

## Main declarations
- Woodbury step: `fromBlocks_one_offDiag_eq_one_add_mul`,
  `one_add_blockDiag_conjTranspose_mul_offDiag`, `isUnit_fromBlocks_one_offDiag_iff`,
  `det_fromBlocks_one_offDiag`, `inv_one_add_offDiag_woodbury`.
- Coupling matrix: `couplingMatrix_eq_submatrix_woodburyCore`, `twoBlockCoupleSolve_spec`,
  `isUnit_woodburyCore_iff_isUnit_coupling`, `det_woodburyCore_eq_sign_mul_det_coupling`,
  `det_woodburyCore_eq_neg_one_pow_mul_det_coupling`, `det_woodburyCore_sq_eq_det_coupling_sq`,
  `twoBlockCoupleSolve_eq_inv_coupling_mulVec`.
- Two-block recursion: `twoBlockMatrix_eq_diag_mul_factor`, `det_twoBlockMatrix`,
  `isUnit_twoBlockMatrix_iff`, `isUnit_twoBlockMatrix_iff_coupling`, `twoBlockSolve_spec`,
  `recursion_correctness`, `twoBlockSolve_eq_inv_mulVec`, `eq_twoBlockSolve_of_mulVec_eq`,
  `twoBlockMatrixSolve`, `twoBlockMatrixSolve_spec`, `twoBlockMatrixSolve_eq_inv_mul`.
- Multi-level solver & unrolling: `nodeSubmatrix_toMatrix_childrenEquiv_eq_twoBlockMatrix`,
  `recursiveSolveNode`, `recursiveSolve`, `recursiveSolveNode_spec`, `recursiveSolve_spec`,
  `example1_leaf_rhs_colSlices`, `example1_leaf_subproblems_iff`.

## Source correspondence
- `main.tex` (`arXiv:2208.06290v1`):
  - Equations `\label{e:axb_blk}`–`\label{e:node}`, `\label{e:k}` (lines 397–595):
    `twoBlockCoupleSolve_spec`, `twoBlockCoupleSolve_eq_inv_coupling_mulVec`, `twoBlockMatrixSolve`,
    `twoBlockMatrixSolve_spec`, `recursiveSolveNode`, `recursiveSolve`, `recursiveSolve_spec`.
  - Theorem 1 (`\label{t:recursion}`, lines 477–582) and `\label{e:wood}` (lines 515–580):
    `fromBlocks_one_offDiag_eq_one_add_mul`, `inv_one_add_offDiag_woodbury`,
    `twoBlockMatrix_eq_diag_mul_factor`, `twoBlockSolve_spec`, `recursion_correctness`,
    `twoBlockSolve_eq_inv_mulVec`, `eq_twoBlockSolve_of_mulVec_eq`.
  - Example 1 (lines 614–748): `example1_leaf_rhs_colSlices`, `example1_leaf_subproblems_iff`.

## Formalization Notes
None in this module (see `README.md#formalization-notes` for Section III.D complexity notes).
-/

public section

namespace Papers.arxiv_2208_06290

open Matrix

/-! ### 1. Block Woodbury identity -/

/-- Factor `fromBlocks 1 (Y₁ * V₂ᴴ) (Y₂ * V₁ᴴ) 1` as a low-rank perturbation `1 + U * V`. -/
theorem fromBlocks_one_offDiag_eq_one_add_mul {n₁ n₂ k₁ k₂ R : Type*}
    [Fintype k₁] [Fintype k₂] [DecidableEq n₁] [DecidableEq n₂] [Semiring R] [Star R]
    (V₁ : Matrix n₁ k₂ R) (Y₁ : Matrix n₁ k₁ R) (V₂ : Matrix n₂ k₁ R) (Y₂ : Matrix n₂ k₂ R) :
    fromBlocks (1 : Matrix n₁ n₁ R) (Y₁ * V₂ᴴ) (Y₂ * V₁ᴴ) (1 : Matrix n₂ n₂ R) =
      1 + fromBlocks 0 Y₁ Y₂ 0 * fromBlocks V₁ᴴ 0 0 V₂ᴴ := by
  rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_add]; simp

/-- `1 + fromBlocks V₁ᴴ 0 0 V₂ᴴ * fromBlocks 0 Y₁ Y₂ 0 = woodburyCore V₁ Y₁ V₂ Y₂`. -/
theorem one_add_blockDiag_conjTranspose_mul_offDiag {n₁ n₂ k₁ k₂ R : Type*}
    [Fintype n₁] [Fintype n₂] [DecidableEq k₁] [DecidableEq k₂] [Semiring R] [StarRing R]
    (V₁ : Matrix n₁ k₂ R) (Y₁ : Matrix n₁ k₁ R) (V₂ : Matrix n₂ k₁ R) (Y₂ : Matrix n₂ k₂ R) :
    (1 : Matrix (k₂ ⊕ k₁) (k₂ ⊕ k₁) R) + fromBlocks V₁ᴴ 0 0 V₂ᴴ * fromBlocks 0 Y₁ Y₂ 0 =
      woodburyCore V₁ Y₁ V₂ Y₂ := by
  rw [woodburyCore_def, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_add]; simp

section WoodburyCommRing
variable {n₁ n₂ k₁ k₂ R : Type*} [Fintype n₁] [Fintype n₂] [Fintype k₁] [Fintype k₂]
  [DecidableEq n₁] [DecidableEq n₂] [DecidableEq k₁] [DecidableEq k₂] [CommRing R] [StarRing R]

/-- Invertibility equivalence between `fromBlocks 1 (Y₁ * V₂ᴴ) (Y₂ * V₁ᴴ) 1` and `woodburyCore`. -/
theorem isUnit_fromBlocks_one_offDiag_iff
    (V₁ : Matrix n₁ k₂ R) (Y₁ : Matrix n₁ k₁ R) (V₂ : Matrix n₂ k₁ R) (Y₂ : Matrix n₂ k₂ R) :
    IsUnit (fromBlocks (1 : Matrix n₁ n₁ R) (Y₁ * V₂ᴴ) (Y₂ * V₁ᴴ) (1 : Matrix n₂ n₂ R)) ↔
      IsUnit (woodburyCore V₁ Y₁ V₂ Y₂) := by
  rw [fromBlocks_one_offDiag_eq_one_add_mul, Matrix.isUnit_one_add_mul_iff,
    one_add_blockDiag_conjTranspose_mul_offDiag]

/-- Determinant identity between `fromBlocks 1 (Y₁ * V₂ᴴ) (Y₂ * V₁ᴴ) 1` and `woodburyCore`. -/
theorem det_fromBlocks_one_offDiag
    (V₁ : Matrix n₁ k₂ R) (Y₁ : Matrix n₁ k₁ R) (V₂ : Matrix n₂ k₁ R) (Y₂ : Matrix n₂ k₂ R) :
    (fromBlocks (1 : Matrix n₁ n₁ R) (Y₁ * V₂ᴴ) (Y₂ * V₁ᴴ) (1 : Matrix n₂ n₂ R)).det =
      (woodburyCore V₁ Y₁ V₂ Y₂).det := by
  have hmul : fromBlocks 0 Y₁ Y₂ 0 * fromBlocks V₁ᴴ 0 0 V₂ᴴ =
      fromBlocks 0 Y₁ Y₂ 0 * (1 : Matrix (k₂ ⊕ k₁) (k₂ ⊕ k₁) R) * fromBlocks V₁ᴴ 0 0 V₂ᴴ := by
    rw [Matrix.mul_one]
  rw [fromBlocks_one_offDiag_eq_one_add_mul, hmul,
    Matrix.det_add_mul_mul_eq_mul_det _ _ isUnit_one isUnit_one]
  simp [one_add_blockDiag_conjTranspose_mul_offDiag]

/-- Block Woodbury inverse formula when `woodburyCore V₁ Y₁ V₂ Y₂` is a unit. -/
theorem inv_one_add_offDiag_woodbury {V₁ : Matrix n₁ k₂ R} {Y₁ : Matrix n₁ k₁ R}
    {V₂ : Matrix n₂ k₁ R} {Y₂ : Matrix n₂ k₂ R} (hW : IsUnit (woodburyCore V₁ Y₁ V₂ Y₂)) :
    (fromBlocks (1 : Matrix n₁ n₁ R) (Y₁ * V₂ᴴ) (Y₂ * V₁ᴴ) (1 : Matrix n₂ n₂ R))⁻¹ =
      1 - fromBlocks 0 Y₁ Y₂ 0 * (woodburyCore V₁ Y₁ V₂ Y₂)⁻¹ * fromBlocks V₁ᴴ 0 0 V₂ᴴ := by
  rw [fromBlocks_one_offDiag_eq_one_add_mul]
  have hC : IsUnit ((1 : Matrix (k₂ ⊕ k₁) (k₂ ⊕ k₁) R) +
      fromBlocks V₁ᴴ 0 0 V₂ᴴ * (1 : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) R)⁻¹ * fromBlocks 0 Y₁ Y₂ 0) := by
    simpa [one_add_blockDiag_conjTranspose_mul_offDiag] using hW
  simpa [one_add_blockDiag_conjTranspose_mul_offDiag, Matrix.mul_assoc] using
    Matrix.woodbury_inv_add_mul isUnit_one hC
end WoodburyCommRing

/-! ### 2. Parent-node coupling matrix vs. Woodbury core -/

/-- `couplingMatrix` swaps the column blocks of `woodburyCore` along `Equiv.sumComm k₁ k₂`. -/
theorem couplingMatrix_eq_submatrix_woodburyCore {n₁ n₂ k₁ k₂ R : Type*}
    [Fintype n₁] [Fintype n₂] [DecidableEq k₁] [DecidableEq k₂] [Semiring R] [StarRing R]
    (V₁ : Matrix n₁ k₂ R) (Y₁ : Matrix n₁ k₁ R) (V₂ : Matrix n₂ k₁ R) (Y₂ : Matrix n₂ k₂ R) :
    couplingMatrix V₁ Y₁ V₂ Y₂ =
      (woodburyCore V₁ Y₁ V₂ Y₂).submatrix id (Equiv.sumComm k₁ k₂) := by
  ext (i | i) (j | j) <;> simp [couplingMatrix_def, woodburyCore_def]

private lemma submatrix_id_equiv_mulVec {m α β R : Type*} [Fintype α] [Fintype β] [Semiring R]
    (M : Matrix m β R) (e : α ≃ β) (v : β → R) : M.submatrix id e *ᵥ (v ∘ e) = M *ᵥ v := by
  ext i; simp only [mulVec, dotProduct, submatrix_apply, id_eq, Function.comp_apply]
  exact Equiv.sum_comp e (fun b ↦ M i b * v b)

/-- `twoBlockCoupleSolve` solves the parent coupling system when `woodburyCore` is a unit. -/
theorem twoBlockCoupleSolve_spec {n₁ n₂ k₁ k₂ R : Type*} [Fintype n₁] [Fintype n₂] [Fintype k₁]
    [Fintype k₂] [DecidableEq k₁] [DecidableEq k₂] [CommRing R] [StarRing R]
    {V₁ : Matrix n₁ k₂ R} {Y₁ : Matrix n₁ k₁ R} {V₂ : Matrix n₂ k₁ R} {Y₂ : Matrix n₂ k₂ R}
    (hW : IsUnit (woodburyCore V₁ Y₁ V₂ Y₂)) (z₁ : n₁ → R) (z₂ : n₂ → R) :
    couplingMatrix V₁ Y₁ V₂ Y₂ *ᵥ twoBlockCoupleSolve V₁ Y₁ V₂ Y₂ z₁ z₂ =
      Sum.elim (V₁ᴴ *ᵥ z₁) (V₂ᴴ *ᵥ z₂) := by
  rw [couplingMatrix_eq_submatrix_woodburyCore, twoBlockCoupleSolve_def]
  change (woodburyCore V₁ Y₁ V₂ Y₂).submatrix id (Equiv.sumComm k₁ k₂) *ᵥ
    (((woodburyCore V₁ Y₁ V₂ Y₂)⁻¹ *ᵥ Sum.elim (V₁ᴴ *ᵥ z₁) (V₂ᴴ *ᵥ z₂)) ∘ Equiv.sumComm k₁ k₂) = _
  rw [submatrix_id_equiv_mulVec, mulVec_mulVec,
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hW), one_mulVec]

private def swapBlockPerm (k R : Type*) [DecidableEq k] [Zero R] [One R] :
    Matrix (k ⊕ k) (k ⊕ k) R := fromBlocks 0 1 1 0

private lemma isUnit_swapBlockPerm (k R : Type*) [Fintype k] [DecidableEq k] [Semiring R] :
    IsUnit (swapBlockPerm k R) := by
  have hsq : swapBlockPerm k R * swapBlockPerm k R = 1 := by
    rw [swapBlockPerm, fromBlocks_multiply, ← fromBlocks_one]; simp
  exact ⟨⟨swapBlockPerm k R, swapBlockPerm k R, hsq, hsq⟩, rfl⟩

private lemma swapBlockPerm_mulVec {k R : Type*} [Fintype k] [DecidableEq k] [Semiring R]
    (u : k ⊕ k → R) : swapBlockPerm k R *ᵥ u = u ∘ Equiv.sumComm k k := by
  nth_rw 1 [(Sum.elim_comp_inl_inr u).symm]; rw [swapBlockPerm, fromBlocks_mulVec]
  ext (i | i) <;> simp

section CouplingEqualRankSemiring
variable {n₁ n₂ k R : Type*} [Fintype n₁] [Fintype n₂] [Fintype k] [DecidableEq k]
  [Semiring R] [StarRing R]

private lemma woodburyCore_mul_swapBlockPerm (V₁ Y₁ : Matrix n₁ k R) (V₂ Y₂ : Matrix n₂ k R) :
    woodburyCore V₁ Y₁ V₂ Y₂ * swapBlockPerm k R = couplingMatrix V₁ Y₁ V₂ Y₂ := by
  rw [woodburyCore_def, couplingMatrix_def, swapBlockPerm, fromBlocks_multiply]; simp

private lemma couplingMatrix_mul_swapBlockPerm (V₁ Y₁ : Matrix n₁ k R) (V₂ Y₂ : Matrix n₂ k R) :
    couplingMatrix V₁ Y₁ V₂ Y₂ * swapBlockPerm k R = woodburyCore V₁ Y₁ V₂ Y₂ := by
  rw [woodburyCore_def, couplingMatrix_def, swapBlockPerm, fromBlocks_multiply]; simp

/-- For equal rank types `k₁ = k₂ = k`, `woodburyCore` is a unit iff `couplingMatrix` is a unit. -/
theorem isUnit_woodburyCore_iff_isUnit_coupling (V₁ Y₁ : Matrix n₁ k R) (V₂ Y₂ : Matrix n₂ k R) :
    IsUnit (woodburyCore V₁ Y₁ V₂ Y₂) ↔ IsUnit (couplingMatrix V₁ Y₁ V₂ Y₂) := by
  exact ⟨fun hW ↦ woodburyCore_mul_swapBlockPerm V₁ Y₁ V₂ Y₂ ▸ hW.mul (isUnit_swapBlockPerm k R),
    fun hK ↦ couplingMatrix_mul_swapBlockPerm V₁ Y₁ V₂ Y₂ ▸ hK.mul (isUnit_swapBlockPerm k R)⟩
end CouplingEqualRankSemiring

section CouplingEqualRank
variable {n₁ n₂ k R : Type*} [Fintype n₁] [Fintype n₂] [Fintype k] [DecidableEq k]
  [CommRing R] [StarRing R]

/-- Determinant sign relation between `woodburyCore` and `couplingMatrix` for `k₁ = k₂ = k`. -/
theorem det_woodburyCore_eq_sign_mul_det_coupling (V₁ Y₁ : Matrix n₁ k R) (V₂ Y₂ : Matrix n₂ k R) :
    (woodburyCore V₁ Y₁ V₂ Y₂).det =
      (Equiv.Perm.sign (Equiv.sumComm k k) : R) * (couplingMatrix V₁ Y₁ V₂ Y₂).det := by
  have hsq : (Equiv.Perm.sign (Equiv.sumComm k k) : R) *
      (Equiv.Perm.sign (Equiv.sumComm k k) : R) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  rw [couplingMatrix_eq_submatrix_woodburyCore, Matrix.det_permute', ← mul_assoc, hsq, one_mul]

/-- Explicit `(-1) ^ Fintype.card k` sign form of `det_woodburyCore_eq_sign_mul_det_coupling`. -/
theorem det_woodburyCore_eq_neg_one_pow_mul_det_coupling
    (V₁ Y₁ : Matrix n₁ k R) (V₂ Y₂ : Matrix n₂ k R) :
    (woodburyCore V₁ Y₁ V₂ Y₂).det =
      (-1 : R) ^ Fintype.card k * (couplingMatrix V₁ Y₁ V₂ Y₂).det := by
  have hdet := congrArg Matrix.det (show fromBlocks (1 : Matrix k k R) 1 0 1 * swapBlockPerm k R =
      fromBlocks (1 : Matrix k k R) 1 1 0 by rw [swapBlockPerm, fromBlocks_multiply]; simp)
  rw [det_mul, det_fromBlocks_zero₂₁, det_one, one_mul, one_mul, det_fromBlocks_one₁₁] at hdet
  have hP : (swapBlockPerm k R).det = (-1 : R) ^ Fintype.card k := by simpa [det_neg] using hdet
  rw [← couplingMatrix_mul_swapBlockPerm V₁ Y₁ V₂ Y₂, det_mul, hP, mul_comm]

/-- Equal squared determinants of `woodburyCore` and `couplingMatrix` for `k₁ = k₂ = k`. -/
theorem det_woodburyCore_sq_eq_det_coupling_sq (V₁ Y₁ : Matrix n₁ k R) (V₂ Y₂ : Matrix n₂ k R) :
    (woodburyCore V₁ Y₁ V₂ Y₂).det ^ 2 = (couplingMatrix V₁ Y₁ V₂ Y₂).det ^ 2 := by
  rw [det_woodburyCore_eq_sign_mul_det_coupling, mul_pow, sq, ← Int.cast_mul, ← Units.val_mul,
    Int.units_mul_self, Units.val_one, Int.cast_one, one_mul]

/-- Unconditional matrix-inverse identity for `twoBlockCoupleSolve` when `k₁ = k₂ = k`. -/
theorem twoBlockCoupleSolve_eq_inv_coupling_mulVec
    (V₁ Y₁ : Matrix n₁ k R) (V₂ Y₂ : Matrix n₂ k R) (z₁ : n₁ → R) (z₂ : n₂ → R) :
    twoBlockCoupleSolve V₁ Y₁ V₂ Y₂ z₁ z₂ =
      (couplingMatrix V₁ Y₁ V₂ Y₂)⁻¹ *ᵥ Sum.elim (V₁ᴴ *ᵥ z₁) (V₂ᴴ *ᵥ z₂) := by
  have hinv : (couplingMatrix V₁ Y₁ V₂ Y₂)⁻¹ =
      swapBlockPerm k R * (woodburyCore V₁ Y₁ V₂ Y₂)⁻¹ := by
    by_cases hW : IsUnit (woodburyCore V₁ Y₁ V₂ Y₂)
    · exact Matrix.inv_eq_right_inv (by rw [← Matrix.mul_assoc, couplingMatrix_mul_swapBlockPerm,
        mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hW)])
    · have hK := mt (isUnit_woodburyCore_iff_isUnit_coupling V₁ Y₁ V₂ Y₂).mpr hW
      rw [nonsing_inv_apply_not_isUnit _ (mt (isUnit_iff_isUnit_det _).mpr hK),
        nonsing_inv_apply_not_isUnit _ (mt (isUnit_iff_isUnit_det _).mpr hW), Matrix.mul_zero]
  rw [twoBlockCoupleSolve_def, hinv, ← mulVec_mulVec, swapBlockPerm_mulVec]; rfl
end CouplingEqualRank

/-! ### 3. Two-block factorization, correctness of recursion, and multi-RHS solver -/

/-- Block diagonal factorization of `twoBlockMatrix A₁ A₂ U₁ V₂ U₂ V₁` when `A₁, A₂` are units. -/
theorem twoBlockMatrix_eq_diag_mul_factor {n₁ n₂ k₁ k₂ R : Type*} [Fintype n₁] [Fintype n₂]
    [Fintype k₁] [Fintype k₂] [DecidableEq n₁] [DecidableEq n₂] [CommRing R] [Star R]
    {A₁ : Matrix n₁ n₁ R} {A₂ : Matrix n₂ n₂ R} (hA₁ : IsUnit A₁) (hA₂ : IsUnit A₂)
    (U₁ : Matrix n₁ k₁ R) (V₂ : Matrix n₂ k₁ R) (U₂ : Matrix n₂ k₂ R) (V₁ : Matrix n₁ k₂ R) :
    twoBlockMatrix A₁ A₂ U₁ V₂ U₂ V₁ =
      fromBlocks A₁ 0 0 A₂ * fromBlocks 1 ((A₁⁻¹ * U₁) * V₂ᴴ) ((A₂⁻¹ * U₂) * V₁ᴴ) 1 := by
  rw [twoBlockMatrix_def, fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.zero_mul, add_zero, zero_add, ← Matrix.mul_assoc,
    mul_nonsing_inv A₁ ((isUnit_iff_isUnit_det A₁).mp hA₁),
    mul_nonsing_inv A₂ ((isUnit_iff_isUnit_det A₂).mp hA₂), Matrix.one_mul]

section TwoBlockGeneral
variable {n₁ n₂ k₁ k₂ R : Type*} [Fintype n₁] [Fintype n₂] [Fintype k₁] [Fintype k₂]
  [DecidableEq n₁] [DecidableEq n₂] [DecidableEq k₁] [DecidableEq k₂] [CommRing R] [StarRing R]

/-- Determinant factorization of `twoBlockMatrix A₁ A₂ U₁ V₂ U₂ V₁` when `A₁` and `A₂` are units. -/
theorem det_twoBlockMatrix {A₁ : Matrix n₁ n₁ R} {A₂ : Matrix n₂ n₂ R}
    (hA₁ : IsUnit A₁) (hA₂ : IsUnit A₂)
    (U₁ : Matrix n₁ k₁ R) (V₂ : Matrix n₂ k₁ R) (U₂ : Matrix n₂ k₂ R) (V₁ : Matrix n₁ k₂ R) :
    (twoBlockMatrix A₁ A₂ U₁ V₂ U₂ V₁).det =
      A₁.det * A₂.det * (woodburyCore V₁ (A₁⁻¹ * U₁) V₂ (A₂⁻¹ * U₂)).det := by
  rw [twoBlockMatrix_eq_diag_mul_factor hA₁ hA₂, det_mul, det_fromBlocks_zero₁₂,
    det_fromBlocks_one_offDiag]

/-- Assuming `A₁` and `A₂` are units, `twoBlockMatrix` is a unit iff `woodburyCore` is a unit. -/
theorem isUnit_twoBlockMatrix_iff {A₁ : Matrix n₁ n₁ R} {A₂ : Matrix n₂ n₂ R}
    (hA₁ : IsUnit A₁) (hA₂ : IsUnit A₂)
    (U₁ : Matrix n₁ k₁ R) (V₂ : Matrix n₂ k₁ R) (U₂ : Matrix n₂ k₂ R) (V₁ : Matrix n₁ k₂ R) :
    IsUnit (twoBlockMatrix A₁ A₂ U₁ V₂ U₂ V₁) ↔
      IsUnit (woodburyCore V₁ (A₁⁻¹ * U₁) V₂ (A₂⁻¹ * U₂)) := by
  have hu := ((isUnit_iff_isUnit_det A₁).mp hA₁).mul ((isUnit_iff_isUnit_det A₂).mp hA₂)
  rw [isUnit_iff_isUnit_det, det_twoBlockMatrix hA₁ hA₂, IsUnit.mul_iff, and_iff_right hu,
    ← isUnit_iff_isUnit_det]

private lemma twoBlockSolve_eq_woodbury_rhs (A₁ : Matrix n₁ n₁ R) (A₂ : Matrix n₂ n₂ R)
    (U₁ : Matrix n₁ k₁ R) (V₂ : Matrix n₂ k₁ R) (U₂ : Matrix n₂ k₂ R) (V₁ : Matrix n₁ k₂ R)
    (b₁ : n₁ → R) (b₂ : n₂ → R) :
    twoBlockSolve A₁ A₂ U₁ V₂ U₂ V₁ b₁ b₂ =
      (1 - fromBlocks 0 (A₁⁻¹ * U₁) (A₂⁻¹ * U₂) 0 *
          (woodburyCore V₁ (A₁⁻¹ * U₁) V₂ (A₂⁻¹ * U₂))⁻¹ * fromBlocks V₁ᴴ 0 0 V₂ᴴ) *ᵥ
        Sum.elim (A₁⁻¹ *ᵥ b₁) (A₂⁻¹ *ᵥ b₂) := by
  set z₁ := A₁⁻¹ *ᵥ b₁; set z₂ := A₂⁻¹ *ᵥ b₂; set Y₁ := A₁⁻¹ * U₁; set Y₂ := A₂⁻¹ * U₂
  set u := (woodburyCore V₁ Y₁ V₂ Y₂)⁻¹ *ᵥ Sum.elim (V₁ᴴ *ᵥ z₁) (V₂ᴴ *ᵥ z₂)
  have hV : fromBlocks V₁ᴴ (0 : Matrix k₂ n₂ R) (0 : Matrix k₁ n₁ R) V₂ᴴ *ᵥ Sum.elim z₁ z₂ =
      Sum.elim (V₁ᴴ *ᵥ z₁) (V₂ᴴ *ᵥ z₂) := by rw [fromBlocks_mulVec]; simp
  have hY : fromBlocks (0 : Matrix n₁ k₂ R) Y₁ Y₂ (0 : Matrix n₂ k₁ R) *ᵥ u =
      Sum.elim (Y₁ *ᵥ (u ∘ Sum.inr)) (Y₂ *ᵥ (u ∘ Sum.inl)) := by
    nth_rw 1 [(Sum.elim_comp_inl_inr u).symm]; rw [fromBlocks_mulVec]; simp
  rw [twoBlockSolve_def, sub_mulVec, one_mulVec, Matrix.mul_assoc, ← mulVec_mulVec,
    ← mulVec_mulVec, hV]
  change Sum.elim (z₁ - Y₁ *ᵥ (twoBlockCoupleSolve V₁ Y₁ V₂ Y₂ z₁ z₂ ∘ Sum.inl))
      (z₂ - Y₂ *ᵥ (twoBlockCoupleSolve V₁ Y₁ V₂ Y₂ z₁ z₂ ∘ Sum.inr)) =
    Sum.elim z₁ z₂ - fromBlocks 0 Y₁ Y₂ 0 *ᵥ u
  have hw₁ : twoBlockCoupleSolve V₁ Y₁ V₂ Y₂ z₁ z₂ ∘ Sum.inl = u ∘ Sum.inr := by
    ext j; simp [twoBlockCoupleSolve_def, u]
  have hw₂ : twoBlockCoupleSolve V₁ Y₁ V₂ Y₂ z₁ z₂ ∘ Sum.inr = u ∘ Sum.inl := by
    ext j; simp [twoBlockCoupleSolve_def, u]
  rw [hw₁, hw₂, hY]; ext (i | j) <;> rfl

/-- General-rank specification of `twoBlockSolve` when `A₁`, `A₂`, and `woodburyCore` are units. -/
theorem twoBlockSolve_spec {A₁ : Matrix n₁ n₁ R} {A₂ : Matrix n₂ n₂ R}
    {U₁ : Matrix n₁ k₁ R} {V₂ : Matrix n₂ k₁ R} {U₂ : Matrix n₂ k₂ R} {V₁ : Matrix n₁ k₂ R}
    (hA₁ : IsUnit A₁) (hA₂ : IsUnit A₂)
    (hW : IsUnit (woodburyCore V₁ (A₁⁻¹ * U₁) V₂ (A₂⁻¹ * U₂))) (b₁ : n₁ → R) (b₂ : n₂ → R) :
    twoBlockMatrix A₁ A₂ U₁ V₂ U₂ V₁ *ᵥ twoBlockSolve A₁ A₂ U₁ V₂ U₂ V₁ b₁ b₂ =
      Sum.elim b₁ b₂ := by
  set F := fromBlocks (1 : Matrix n₁ n₁ R) ((A₁⁻¹ * U₁) * V₂ᴴ) ((A₂⁻¹ * U₂) * V₁ᴴ) 1
  have hF : IsUnit F := (isUnit_fromBlocks_one_offDiag_iff V₁ (A₁⁻¹ * U₁) V₂ (A₂⁻¹ * U₂)).mpr hW
  rw [twoBlockMatrix_eq_diag_mul_factor hA₁ hA₂, twoBlockSolve_eq_woodbury_rhs,
    ← inv_one_add_offDiag_woodbury hW]
  change (fromBlocks A₁ 0 0 A₂ * F) *ᵥ (F⁻¹ *ᵥ Sum.elim (A₁⁻¹ *ᵥ b₁) (A₂⁻¹ *ᵥ b₂)) = _
  rw [← mulVec_mulVec, mulVec_mulVec _ F F⁻¹,
    mul_nonsing_inv F ((isUnit_iff_isUnit_det F).mp hF), one_mulVec, fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_mulVec, Matrix.zero_mul, zero_mulVec,
    add_zero, zero_add, mul_nonsing_inv A₁ ((isUnit_iff_isUnit_det A₁).mp hA₁),
    mul_nonsing_inv A₂ ((isUnit_iff_isUnit_det A₂).mp hA₂), one_mulVec]
end TwoBlockGeneral

section TwoBlockEqualRank
variable {n₁ n₂ k R : Type*} [Fintype n₁] [Fintype n₂] [Fintype k]
  [DecidableEq n₁] [DecidableEq n₂] [DecidableEq k] [CommRing R] [StarRing R]

/-- For `k₁ = k₂ = k` and unit `A₁, A₂`, `twoBlockMatrix` is a unit iff `couplingMatrix` is. -/
theorem isUnit_twoBlockMatrix_iff_coupling {A₁ : Matrix n₁ n₁ R} {A₂ : Matrix n₂ n₂ R}
    (hA₁ : IsUnit A₁) (hA₂ : IsUnit A₂)
    (U₁ : Matrix n₁ k R) (V₂ : Matrix n₂ k R) (U₂ : Matrix n₂ k R) (V₁ : Matrix n₁ k R) :
    IsUnit (twoBlockMatrix A₁ A₂ U₁ V₂ U₂ V₁) ↔
      IsUnit (couplingMatrix V₁ (A₁⁻¹ * U₁) V₂ (A₂⁻¹ * U₂)) := by
  rw [isUnit_twoBlockMatrix_iff hA₁ hA₂, isUnit_woodburyCore_iff_isUnit_coupling]

/-- Correctness of the two-block HODLR recursion when `A₁`, `A₂`, and `couplingMatrix` are units. -/
theorem recursion_correctness {A₁ : Matrix n₁ n₁ R} {A₂ : Matrix n₂ n₂ R}
    {U₁ : Matrix n₁ k R} {V₂ : Matrix n₂ k R} {U₂ : Matrix n₂ k R} {V₁ : Matrix n₁ k R}
    (hA₁ : IsUnit A₁) (hA₂ : IsUnit A₂)
    (hK : IsUnit (couplingMatrix V₁ (A₁⁻¹ * U₁) V₂ (A₂⁻¹ * U₂))) (b₁ : n₁ → R) (b₂ : n₂ → R) :
    twoBlockMatrix A₁ A₂ U₁ V₂ U₂ V₁ *ᵥ twoBlockSolve A₁ A₂ U₁ V₂ U₂ V₁ b₁ b₂ =
      Sum.elim b₁ b₂ := by
  exact twoBlockSolve_spec hA₁ hA₂
    ((isUnit_woodburyCore_iff_isUnit_coupling V₁ (A₁⁻¹ * U₁) V₂ (A₂⁻¹ * U₂)).mpr hK) b₁ b₂

/-- Explicit inverse-vector characterization of `twoBlockSolve` under unit `A₁, A₂`, `K_γ`. -/
theorem twoBlockSolve_eq_inv_mulVec {A₁ : Matrix n₁ n₁ R} {A₂ : Matrix n₂ n₂ R}
    {U₁ : Matrix n₁ k R} {V₂ : Matrix n₂ k R} {U₂ : Matrix n₂ k R} {V₁ : Matrix n₁ k R}
    (hA₁ : IsUnit A₁) (hA₂ : IsUnit A₂)
    (hK : IsUnit (couplingMatrix V₁ (A₁⁻¹ * U₁) V₂ (A₂⁻¹ * U₂))) (b₁ : n₁ → R) (b₂ : n₂ → R) :
    twoBlockSolve A₁ A₂ U₁ V₂ U₂ V₁ b₁ b₂ =
      (twoBlockMatrix A₁ A₂ U₁ V₂ U₂ V₁)⁻¹ *ᵥ Sum.elim b₁ b₂ := by
  have hM := (isUnit_twoBlockMatrix_iff_coupling hA₁ hA₂ U₁ V₂ U₂ V₁).mpr hK
  have hspec := congrArg ((twoBlockMatrix A₁ A₂ U₁ V₂ U₂ V₁)⁻¹ *ᵥ ·)
    (recursion_correctness hA₁ hA₂ hK b₁ b₂)
  rwa [mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hM), one_mulVec] at hspec

/-- Uniqueness of the solution to `twoBlockMatrix A₁ A₂ U₁ V₂ U₂ V₁ *ᵥ x = Sum.elim b₁ b₂`. -/
theorem eq_twoBlockSolve_of_mulVec_eq {A₁ : Matrix n₁ n₁ R} {A₂ : Matrix n₂ n₂ R}
    {U₁ : Matrix n₁ k R} {V₂ : Matrix n₂ k R} {U₂ : Matrix n₂ k R} {V₁ : Matrix n₁ k R}
    (hA₁ : IsUnit A₁) (hA₂ : IsUnit A₂)
    (hK : IsUnit (couplingMatrix V₁ (A₁⁻¹ * U₁) V₂ (A₂⁻¹ * U₂)))
    {x : n₁ ⊕ n₂ → R} {b₁ : n₁ → R} {b₂ : n₂ → R}
    (hx : twoBlockMatrix A₁ A₂ U₁ V₂ U₂ V₁ *ᵥ x = Sum.elim b₁ b₂) :
    x = twoBlockSolve A₁ A₂ U₁ V₂ U₂ V₁ b₁ b₂ := by
  have hM := (isUnit_twoBlockMatrix_iff_coupling hA₁ hA₂ U₁ V₂ U₂ V₁).mpr hK
  have hx' := congrArg ((twoBlockMatrix A₁ A₂ U₁ V₂ U₂ V₁)⁻¹ *ᵥ ·) hx
  rw [mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hM), one_mulVec] at hx'
  rw [hx', twoBlockSolve_eq_inv_mulVec hA₁ hA₂ hK]

/-- Multi-right-hand-side matrix version of `twoBlockSolve` for any column index type `m`. -/
noncomputable def twoBlockMatrixSolve {m : Type*} (A₁ : Matrix n₁ n₁ R) (A₂ : Matrix n₂ n₂ R)
    (U₁ : Matrix n₁ k R) (V₂ : Matrix n₂ k R) (U₂ : Matrix n₂ k R) (V₁ : Matrix n₁ k R)
    (B₁ : Matrix n₁ m R) (B₂ : Matrix n₂ m R) : Matrix (n₁ ⊕ n₂) m R :=
  let Z₁ := A₁⁻¹ * B₁; let Z₂ := A₂⁻¹ * B₂; let Y₁ := A₁⁻¹ * U₁; let Y₂ := A₂⁻¹ * U₂
  let W := (couplingMatrix V₁ Y₁ V₂ Y₂)⁻¹ * stackRows (V₁ᴴ * Z₁) (V₂ᴴ * Z₂)
  stackRows (Z₁ - Y₁ * W.submatrix Sum.inl id) (Z₂ - Y₂ * W.submatrix Sum.inr id)

theorem twoBlockMatrixSolve_def {m : Type*} (A₁ : Matrix n₁ n₁ R) (A₂ : Matrix n₂ n₂ R)
    (U₁ : Matrix n₁ k R) (V₂ : Matrix n₂ k R) (U₂ : Matrix n₂ k R) (V₁ : Matrix n₁ k R)
    (B₁ : Matrix n₁ m R) (B₂ : Matrix n₂ m R) :
    twoBlockMatrixSolve A₁ A₂ U₁ V₂ U₂ V₁ B₁ B₂ =
      let Z₁ := A₁⁻¹ * B₁; let Z₂ := A₂⁻¹ * B₂; let Y₁ := A₁⁻¹ * U₁; let Y₂ := A₂⁻¹ * U₂
      let W := (couplingMatrix V₁ Y₁ V₂ Y₂)⁻¹ * stackRows (V₁ᴴ * Z₁) (V₂ᴴ * Z₂)
      stackRows (Z₁ - Y₁ * W.submatrix Sum.inl id) (Z₂ - Y₂ * W.submatrix Sum.inr id) := by rfl

private lemma mul_col_eq_mulVec {α β γ S : Type*} [Fintype β] [Semiring S]
    (M : Matrix α β S) (N : Matrix β γ S) (c : γ) :
    (fun i ↦ (M * N) i c) = M *ᵥ (fun j ↦ N j c) := by
  ext i; simp [Matrix.mul_apply, mulVec, dotProduct]

/-- Column `c` of `twoBlockMatrixSolve` equals `twoBlockSolve` on column `c` of `B₁, B₂`. -/
theorem twoBlockMatrixSolve_col {m : Type*} (A₁ : Matrix n₁ n₁ R) (A₂ : Matrix n₂ n₂ R)
    (U₁ : Matrix n₁ k R) (V₂ : Matrix n₂ k R) (U₂ : Matrix n₂ k R) (V₁ : Matrix n₁ k R)
    (B₁ : Matrix n₁ m R) (B₂ : Matrix n₂ m R) (c : m) :
    (fun i ↦ twoBlockMatrixSolve A₁ A₂ U₁ V₂ U₂ V₁ B₁ B₂ i c) =
      twoBlockSolve A₁ A₂ U₁ V₂ U₂ V₁ (fun i ↦ B₁ i c) (fun j ↦ B₂ j c) := by
  set b₁ : n₁ → R := fun i ↦ B₁ i c; set b₂ : n₂ → R := fun j ↦ B₂ j c
  have hZ₁ := mul_col_eq_mulVec A₁⁻¹ B₁ c; have hZ₂ := mul_col_eq_mulVec A₂⁻¹ B₂ c
  have hRHS : (fun q ↦ stackRows (V₁ᴴ * (A₁⁻¹ * B₁)) (V₂ᴴ * (A₂⁻¹ * B₂)) q c) =
      Sum.elim (V₁ᴴ *ᵥ (A₁⁻¹ *ᵥ b₁)) (V₂ᴴ *ᵥ (A₂⁻¹ *ᵥ b₂)) := by
    ext (q | q)
    · simpa [stackRows_inl, hZ₁] using congrFun (mul_col_eq_mulVec V₁ᴴ (A₁⁻¹ * B₁) c) q
    · simpa [stackRows_inr, hZ₂] using congrFun (mul_col_eq_mulVec V₂ᴴ (A₂⁻¹ * B₂) c) q
  have hW : (fun p ↦ ((couplingMatrix V₁ (A₁⁻¹ * U₁) V₂ (A₂⁻¹ * U₂))⁻¹ *
        stackRows (V₁ᴴ * (A₁⁻¹ * B₁)) (V₂ᴴ * (A₂⁻¹ * B₂))) p c) =
      twoBlockCoupleSolve V₁ (A₁⁻¹ * U₁) V₂ (A₂⁻¹ * U₂) (A₁⁻¹ *ᵥ b₁) (A₂⁻¹ *ᵥ b₂) := by
    rw [mul_col_eq_mulVec, hRHS, twoBlockCoupleSolve_eq_inv_coupling_mulVec]
  rw [twoBlockMatrixSolve_def, twoBlockSolve_def]; ext (i | j)
  · simp only [stackRows_inl, Matrix.sub_apply, Sum.elim_inl, Pi.sub_apply]
    refine congrArg₂ (· - ·) (congrFun hZ₁ i) ?_
    rw [congrFun (mul_col_eq_mulVec (A₁⁻¹ * U₁) _ c) i]; congr 1; ext p; exact congrFun hW _
  · simp only [stackRows_inr, Matrix.sub_apply, Sum.elim_inr, Pi.sub_apply]
    refine congrArg₂ (· - ·) (congrFun hZ₂ j) ?_
    rw [congrFun (mul_col_eq_mulVec (A₂⁻¹ * U₂) _ c) j]; congr 1; ext p; exact congrFun hW _

/-- Correctness of `twoBlockMatrixSolve` when `A₁`, `A₂`, and `couplingMatrix` are units. -/
theorem twoBlockMatrixSolve_spec {m : Type*} {A₁ : Matrix n₁ n₁ R} {A₂ : Matrix n₂ n₂ R}
    {U₁ : Matrix n₁ k R} {V₂ : Matrix n₂ k R} {U₂ : Matrix n₂ k R} {V₁ : Matrix n₁ k R}
    (hA₁ : IsUnit A₁) (hA₂ : IsUnit A₂)
    (hK : IsUnit (couplingMatrix V₁ (A₁⁻¹ * U₁) V₂ (A₂⁻¹ * U₂)))
    (B₁ : Matrix n₁ m R) (B₂ : Matrix n₂ m R) :
    twoBlockMatrix A₁ A₂ U₁ V₂ U₂ V₁ * twoBlockMatrixSolve A₁ A₂ U₁ V₂ U₂ V₁ B₁ B₂ =
      stackRows B₁ B₂ := by
  ext p c; rw [congrFun (mul_col_eq_mulVec _ _ c) p, twoBlockMatrixSolve_col,
    recursion_correctness hA₁ hA₂ hK]; rcases p with i | j <;> simp

/-- Explicit inverse-product characterization of `twoBlockMatrixSolve`. -/
theorem twoBlockMatrixSolve_eq_inv_mul {m : Type*} {A₁ : Matrix n₁ n₁ R} {A₂ : Matrix n₂ n₂ R}
    {U₁ : Matrix n₁ k R} {V₂ : Matrix n₂ k R} {U₂ : Matrix n₂ k R} {V₁ : Matrix n₁ k R}
    (hA₁ : IsUnit A₁) (hA₂ : IsUnit A₂)
    (hK : IsUnit (couplingMatrix V₁ (A₁⁻¹ * U₁) V₂ (A₂⁻¹ * U₂)))
    (B₁ : Matrix n₁ m R) (B₂ : Matrix n₂ m R) :
    twoBlockMatrixSolve A₁ A₂ U₁ V₂ U₂ V₁ B₁ B₂ =
      (twoBlockMatrix A₁ A₂ U₁ V₂ U₂ V₁)⁻¹ * stackRows B₁ B₂ := by
  have hM := (isUnit_twoBlockMatrix_iff_coupling hA₁ hA₂ U₁ V₂ U₂ V₁).mpr hK
  have hspec := congrArg ((twoBlockMatrix A₁ A₂ U₁ V₂ U₂ V₁)⁻¹ * ·)
    (twoBlockMatrixSolve_spec hA₁ hA₂ hK B₁ B₂)
  rwa [← Matrix.mul_assoc, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hM),
    Matrix.one_mul] at hspec
end TwoBlockEqualRank

/-! ### 4. Full multi-level recursive HODLR solver and three-level unrolling -/

/-- Reindexing `T.nodeSubmatrix F.toMatrix ℓ γ` along `T.childrenEquiv` gives `twoBlockMatrix`. -/
theorem nodeSubmatrix_toMatrix_childrenEquiv_eq_twoBlockMatrix {N L r : ℕ} {T : ClusterTree N L}
    {R : Type*} [Semiring R] [Star R] (F : HODLRFactors T (fun _ _ ↦ r) R) (ℓ : Fin L)
    (γ : Fin (2 ^ ℓ.val)) :
    (T.nodeSubmatrix F.toMatrix ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩ γ).submatrix
        (T.childrenEquiv ℓ.isLt γ) (T.childrenEquiv ℓ.isLt γ) =
      twoBlockMatrix (T.nodeSubmatrix F.toMatrix ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (leftChild γ))
        (T.nodeSubmatrix F.toMatrix ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ (rightChild γ))
        (F.leftBasis ℓ (leftChild γ)) (nodeRightBasis F ℓ (rightChild γ))
        (F.leftBasis ℓ (rightChild γ)) (nodeRightBasis F ℓ (leftChild γ)) := by
  rw [T.nodeSubmatrix_submatrix_childrenEquiv F.toMatrix ℓ.isLt γ,
    offDiagBlock_toMatrix_eq_mul_nodeRightBasis F ℓ (siblingNode_leftChild γ),
    offDiagBlock_toMatrix_eq_mul_nodeRightBasis F ℓ (siblingNode_rightChild γ), twoBlockMatrix_def]

private lemma submatrix_equiv_mulVec {α β R : Type*} [Fintype α] [Fintype β] [Semiring R]
    (M : Matrix β β R) (e : α ≃ β) (v : α → R) :
    M.submatrix e e *ᵥ v = (M *ᵥ (v ∘ e.symm)) ∘ e := by
  ext i; simp only [mulVec, dotProduct, submatrix_apply, Function.comp_apply]
  simpa only [Equiv.symm_apply_apply] using Equiv.sum_comp e (fun b ↦ M (e i) b * v (e.symm b))

section MultiLevelSolver
variable {N L r : ℕ} {T : ClusterTree N L} {R : Type*} [CommRing R] [StarRing R]

private noncomputable def recursiveSolveNodeAux (F : HODLRFactors T (fun _ _ ↦ r) R) :
    ∀ (d : ℕ) (ℓ : Fin (L + 1)), L - ℓ.val = d → ∀ (γ : Fin (2 ^ ℓ.val)),
      (T.nodes ℓ γ → R) → (T.nodes ℓ γ → R)
  | 0, ℓ, hd, γ, b =>
      have hL : ℓ = ⟨L, Nat.lt_succ_self L⟩ := Fin.ext (by dsimp only; have := ℓ.isLt; omega)
      let α' := Fin.cast (congrArg (fun t ↦ 2 ^ t.val) hL) γ
      let e : T.nodes ℓ γ ≃ T.nodes ⟨L, Nat.lt_succ_self L⟩ α' := Equiv.cast (by subst hL; rfl)
      ((F.leafDiag α')⁻¹ *ᵥ (b ∘ e.symm)) ∘ e
  | d + 1, ℓ, hd, γ, b =>
      have hlt : ℓ.val < L := by omega
      have hd1 : L - (ℓ.val + 1) = d := by omega
      let ℓ' : Fin (L + 1) := ⟨ℓ.val + 1, Nat.succ_lt_succ hlt⟩
      let α := leftChild γ; let β := rightChild γ; let e := T.childrenEquiv hlt γ
      let U₁ := F.leftBasis ⟨ℓ.val, hlt⟩ α; let U₂ := F.leftBasis ⟨ℓ.val, hlt⟩ β
      let V₁ := nodeRightBasis F ⟨ℓ.val, hlt⟩ α; let V₂ := nodeRightBasis F ⟨ℓ.val, hlt⟩ β
      let z₁ := recursiveSolveNodeAux F d ℓ' hd1 α (b ∘ e ∘ Sum.inl)
      let z₂ := recursiveSolveNodeAux F d ℓ' hd1 β (b ∘ e ∘ Sum.inr)
      let Y₁ : Matrix (T.nodes ℓ' α) (Fin r) R :=
        fun x k ↦ recursiveSolveNodeAux F d ℓ' hd1 α (fun u ↦ U₁ u k) x
      let Y₂ : Matrix (T.nodes ℓ' β) (Fin r) R :=
        fun y k ↦ recursiveSolveNodeAux F d ℓ' hd1 β (fun v ↦ U₂ v k) y
      let w := twoBlockCoupleSolve V₁ Y₁ V₂ Y₂ z₁ z₂
      Sum.elim (z₁ - Y₁ *ᵥ (w ∘ Sum.inl)) (z₂ - Y₂ *ᵥ (w ∘ Sum.inr)) ∘ e.symm

/-- Multi-level recursive HODLR solver restricted to node `(ℓ, γ)` (`ℓ : Fin (L + 1)`). -/
noncomputable def recursiveSolveNode (F : HODLRFactors T (fun _ _ ↦ r) R)
    (ℓ : Fin (L + 1)) (γ : Fin (2 ^ ℓ.val)) (b : T.nodes ℓ γ → R) : T.nodes ℓ γ → R :=
  recursiveSolveNodeAux F (L - ℓ.val) ℓ rfl γ b

/-- At leaf level `L`, `recursiveSolveNode` applies `(F.leafDiag α)⁻¹` directly. -/
@[simp, grind =]
theorem recursiveSolveNode_eq_leaf (F : HODLRFactors T (fun _ _ ↦ r) R) (α : Fin (2 ^ L))
    (b : T.nodes ⟨L, Nat.lt_succ_self L⟩ α → R) :
    recursiveSolveNode F ⟨L, Nat.lt_succ_self L⟩ α b = (F.leafDiag α)⁻¹ *ᵥ b := by
  suffices ∀ (d : ℕ) (hd : L - L = d),
      recursiveSolveNodeAux F d ⟨L, Nat.lt_succ_self L⟩ hd α b = (F.leafDiag α)⁻¹ *ᵥ b from
    this (L - L) rfl
  intro d hd; obtain rfl : d = 0 := by omega
  ext x; simp [recursiveSolveNodeAux]

/-- Full multi-level recursive HODLR solver on `Fin N → R` via the root `(0, 0)` of `T`. -/
noncomputable def recursiveSolve (F : HODLRFactors T (fun _ _ ↦ r) R) (b : Fin N → R) : Fin N → R :=
  recursiveSolveNode F 0 0 (b ∘ T.rootEquiv) ∘ T.rootEquiv.symm

theorem recursiveSolve_def (F : HODLRFactors T (fun _ _ ↦ r) R) (b : Fin N → R) :
    recursiveSolve F b = recursiveSolveNode F 0 0 (b ∘ T.rootEquiv) ∘ T.rootEquiv.symm := by rfl

/-- Correctness of `recursiveSolveNode` at every node `(ℓ, γ)` under `IsAllNodesInvertible F`. -/
theorem recursiveSolveNode_spec {F : HODLRFactors T (fun _ _ ↦ r) R} (hInv : IsAllNodesInvertible F)
    (ℓ : Fin (L + 1)) (γ : Fin (2 ^ ℓ.val)) (b : T.nodes ℓ γ → R) :
    T.nodeSubmatrix F.toMatrix ℓ γ *ᵥ recursiveSolveNode F ℓ γ b = b ∧
      recursiveSolveNode F ℓ γ b = (T.nodeSubmatrix F.toMatrix ℓ γ)⁻¹ *ᵥ b := by
  rw [isAllNodesInvertible_def] at hInv
  suffices ∀ (d : ℕ) (ℓ : Fin (L + 1)) (hd : L - ℓ.val = d) (γ : Fin (2 ^ ℓ.val))
      (b : T.nodes ℓ γ → R),
      T.nodeSubmatrix F.toMatrix ℓ γ *ᵥ recursiveSolveNodeAux F d ℓ hd γ b = b ∧
        recursiveSolveNodeAux F d ℓ hd γ b = (T.nodeSubmatrix F.toMatrix ℓ γ)⁻¹ *ᵥ b from
    this (L - ℓ.val) ℓ rfl γ b
  intro d; induction d with
  | zero =>
      intro ℓ hd γ b; have hL : ℓ.val = L := by have := ℓ.isLt; omega
      rcases ℓ with ⟨ℓv, hℓv⟩; dsimp only at hL; subst hL
      have hleaf : T.nodeSubmatrix F.toMatrix ⟨ℓv, hℓv⟩ γ = F.leafDiag γ := by
        simpa [ClusterTree.leafBlock_def] using F.leafBlock_toMatrix γ
      have hU : IsUnit (F.leafDiag γ) := by simpa [hleaf] using hInv ⟨ℓv, hℓv⟩ γ
      have hval : recursiveSolveNodeAux F 0 ⟨ℓv, hℓv⟩ hd γ b = (F.leafDiag γ)⁻¹ *ᵥ b := by
        ext x; simp [recursiveSolveNodeAux]
      rw [hval, hleaf, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hU),
        one_mulVec]
      exact ⟨rfl, rfl⟩
  | succ d ih =>
      intro ℓ hd γ b; have hlt : ℓ.val < L := (by omega); have hd1 : L - (ℓ.val + 1) = d := by omega
      set ℓ' : Fin (L + 1) := ⟨ℓ.val + 1, Nat.succ_lt_succ hlt⟩; set α := leftChild γ
      set β := rightChild γ; set e := T.childrenEquiv hlt γ
      set Aγ := T.nodeSubmatrix F.toMatrix ℓ γ
      set A₁ := T.nodeSubmatrix F.toMatrix ℓ' α; set A₂ := T.nodeSubmatrix F.toMatrix ℓ' β
      set U₁ := F.leftBasis ⟨ℓ.val, hlt⟩ α; set U₂ := F.leftBasis ⟨ℓ.val, hlt⟩ β
      set V₁ := nodeRightBasis F ⟨ℓ.val, hlt⟩ α; set V₂ := nodeRightBasis F ⟨ℓ.val, hlt⟩ β
      have hsub : Aγ.submatrix e e = twoBlockMatrix A₁ A₂ U₁ V₂ U₂ V₁ :=
        nodeSubmatrix_toMatrix_childrenEquiv_eq_twoBlockMatrix F ⟨ℓ.val, hlt⟩ γ
      have hK : IsUnit (couplingMatrix V₁ (A₁⁻¹ * U₁) V₂ (A₂⁻¹ * U₂)) := by
        apply (isUnit_twoBlockMatrix_iff_coupling (hInv ℓ' α) (hInv ℓ' β) U₁ V₂ U₂ V₁).mp
        rw [← hsub, isUnit_iff_isUnit_det, Matrix.det_submatrix_equiv_self]
        exact (isUnit_iff_isUnit_det Aγ).mp (hInv ℓ γ)
      have hz₁ : recursiveSolveNodeAux F d ℓ' hd1 α (b ∘ e ∘ Sum.inl) =
          A₁⁻¹ *ᵥ (b ∘ e ∘ Sum.inl) := (ih ℓ' hd1 α _).2
      have hz₂ : recursiveSolveNodeAux F d ℓ' hd1 β (b ∘ e ∘ Sum.inr) =
          A₂⁻¹ *ᵥ (b ∘ e ∘ Sum.inr) := (ih ℓ' hd1 β _).2
      have hY₁ : (fun x k ↦ recursiveSolveNodeAux F d ℓ' hd1 α (fun u ↦ U₁ u k) x :
          Matrix (T.nodes ℓ' α) (Fin r) R) = A₁⁻¹ * U₁ := by
        ext x k; exact (congrFun (ih ℓ' hd1 α _).2 x).trans
          (congrFun (mul_col_eq_mulVec A₁⁻¹ U₁ k) x).symm
      have hY₂ : (fun y k ↦ recursiveSolveNodeAux F d ℓ' hd1 β (fun v ↦ U₂ v k) y :
          Matrix (T.nodes ℓ' β) (Fin r) R) = A₂⁻¹ * U₂ := by
        ext y k; exact (congrFun (ih ℓ' hd1 β _).2 y).trans
          (congrFun (mul_col_eq_mulVec A₂⁻¹ U₂ k) y).symm
      have hstep : recursiveSolveNodeAux F (d + 1) ℓ hd γ b =
          twoBlockSolve A₁ A₂ U₁ V₂ U₂ V₁ (b ∘ e ∘ Sum.inl) (b ∘ e ∘ Sum.inr) ∘ e.symm := by
        rw [twoBlockSolve_def]; dsimp only; rw [← hz₁, ← hz₂, ← hY₁, ← hY₂]; rfl
      have hmul : Aγ *ᵥ recursiveSolveNodeAux F (d + 1) ℓ hd γ b = b := by
        have hblk := recursion_correctness (hInv ℓ' α) (hInv ℓ' β) hK
          (b ∘ e ∘ Sum.inl) (b ∘ e ∘ Sum.inr)
        rw [← hsub, submatrix_equiv_mulVec] at hblk; ext z; rw [hstep]
        have hz := congrFun hblk (e.symm z)
        dsimp only [Function.comp_apply] at hz; rw [Equiv.apply_symm_apply] at hz
        refine hz.trans ?_; rcases h : e.symm z with u | v <;>
          (dsimp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply]; rw [← h]
           exact congrArg b (e.apply_symm_apply z))
      refine ⟨hmul, ?_⟩; have hinv := congrArg (Aγ⁻¹ *ᵥ ·) hmul
      rwa [mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (hInv ℓ γ)),
        one_mulVec] at hinv

/-- Full multi-level recursive HODLR solver specification under `IsAllNodesInvertible F`. -/
theorem recursiveSolve_spec {F : HODLRFactors T (fun _ _ ↦ r) R} (hInv : IsAllNodesInvertible F)
    (b : Fin N → R) : F.toMatrix *ᵥ recursiveSolve F b = b ∧
      recursiveSolve F b = F.toMatrix⁻¹ *ᵥ b := by
  have hroot := (recursiveSolveNode_spec hInv 0 0 (b ∘ T.rootEquiv)).1
  have hF_eq := T.nodeSubmatrix_root_submatrix_rootEquiv F.toMatrix
  have hF : IsUnit F.toMatrix := by
    rw [← hF_eq, isUnit_iff_isUnit_det, Matrix.det_submatrix_equiv_self]
    exact (isUnit_iff_isUnit_det _).mp (by rw [isAllNodesInvertible_def] at hInv; exact hInv 0 0)
  have hcomp : (recursiveSolveNode F 0 0 (b ∘ T.rootEquiv) ∘ T.rootEquiv.symm) ∘ T.rootEquiv =
      recursiveSolveNode F 0 0 (b ∘ T.rootEquiv) := by
    ext x; dsimp only [Function.comp_apply]; rw [Equiv.symm_apply_apply]
  have hmul : F.toMatrix *ᵥ recursiveSolve F b = b := by
    rw [← hF_eq, recursiveSolve_def, submatrix_equiv_mulVec]; ext i
    exact (congrFun (congrArg (T.nodeSubmatrix F.toMatrix 0 0 *ᵥ ·) hcomp)
      (T.rootEquiv.symm i)).trans ((congrFun hroot _).trans
      (congrArg b (T.rootEquiv.apply_symm_apply i)))
  refine ⟨hmul, ?_⟩; have hinv := congrArg (F.toMatrix⁻¹ *ᵥ ·) hmul
  rwa [mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hF), one_mulVec] at hinv
end MultiLevelSolver

/-- Three-level (`L = 2`) concatenated left-basis column slices `0` and `1` at any leaf `α`. -/
theorem example1_leaf_rhs_colSlices {N r : ℕ} {T : ClusterTree N 2} {R : Type*}
    (F : HODLRFactors T (fun _ _ ↦ r) R) (α : Fin (2 ^ 2)) :
    (Matrix.of fun x k ↦
        nodeRows T ⟨2, by decide⟩ α (concatLeftBases F) x (finProdFinEquiv (0, k))) =
      (F.leftBasis 0 (parentNode α)).submatrix
        (fun x : T.nodes ⟨2, by decide⟩ α ↦
          ⟨x.val, T.subset_parent (by decide : 1 < 2) α x.property⟩) id ∧
    (Matrix.of fun x k ↦
        nodeRows T ⟨2, by decide⟩ α (concatLeftBases F) x (finProdFinEquiv (1, k))) =
      F.leftBasis 1 α := by
  refine ⟨?_, ?_⟩
  · ext x k; simpa [nodeRows_apply, colSlice_apply] using congrFun (congrFun
      (nodeRows_colSlice_concatLeftBases F 0 (parentNode α))
      ⟨x.val, T.subset_parent (by decide : 1 < 2) α x.property⟩) k
  · ext x k; simpa [nodeRows_apply, colSlice_apply] using
      congrFun (congrFun (nodeRows_colSlice_concatLeftBases F 1 α) x) k

/-- Three-level (`L = 2`) leaf-subproblem equivalence under invertible leaf blocks `F.leafDiag`. -/
theorem example1_leaf_subproblems_iff {N r : ℕ} {T : ClusterTree N 2} {R : Type*} [CommRing R]
    {F : HODLRFactors T (fun _ _ ↦ r) R} (hD : ∀ α : Fin (2 ^ 2), IsUnit (F.leafDiag α))
    (b : Fin N → R) (α : Fin (2 ^ 2)) (zα : T.nodes ⟨2, by decide⟩ α → R)
    (Yα : Matrix (T.nodes ⟨2, by decide⟩ α) (Fin (2 * r)) R) :
    (F.leafDiag α *ᵥ zα = nodeVec T ⟨2, by decide⟩ α b ∧
      F.leafDiag α * Yα = nodeRows T ⟨2, by decide⟩ α (concatLeftBases F)) ↔
      (zα = nodeVec T ⟨2, by decide⟩ α (nonrecSolveLeaf F b) ∧
        Yα = nodeRows T ⟨2, by decide⟩ α (nonrecFactorizeLeaf F)) := by
  have hU : IsUnit (F.leafDiag α).det := (isUnit_iff_isUnit_det _).mp (hD α)
  rw [nodeVec_nonrecSolveLeaf, nodeRows_nonrecFactorizeLeaf]; constructor
  · rintro ⟨hz, hY⟩
    exact ⟨by simpa [mulVec_mulVec, nonsing_inv_mul _ hU] using congrArg ((F.leafDiag α)⁻¹ *ᵥ ·) hz,
      by simpa [← Matrix.mul_assoc, nonsing_inv_mul _ hU] using congrArg ((F.leafDiag α)⁻¹ * ·) hY⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨by rw [mulVec_mulVec, mul_nonsing_inv _ hU, one_mulVec],
      by rw [← Matrix.mul_assoc, mul_nonsing_inv _ hU, Matrix.one_mul]⟩

end Papers.arxiv_2208_06290

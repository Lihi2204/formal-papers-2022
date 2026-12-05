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

public import Papers.arxiv_2201_11282.SaddleSystem
public import Papers.arxiv_2201_11282.SpectralBounds

import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Block Upper-Triangular Preconditioner, Global Convergence, and Three-Step SPD Solver

Formalizes under standard Lean axioms the block upper-triangular preconditioner, stationary
splitting iteration, global convergence theorem, parameter-selection corollaries, preconditioned
spectrum enclosure, and three-step symmetric positive definite (SPD) back-substitution solver from
Section 2 of Hamed Aslani and Davod Khojasteh Salkuyeh, *A block triangular preconditioner for a
class of three-by-three block saddle point problems* (`arXiv:2201.11282v1`):

1. **Block upper-triangular preconditioner $\mathcal{P}$, splitting remainder $\mathcal{R}$, and
   stationary iteration $\mathcal{G}_{\alpha,\beta}$**:
   `Papers.arxiv_2201_11282.blockTriangularPrecond`,
   `Papers.arxiv_2201_11282.blockTriangularRem`,
   `Papers.arxiv_2201_11282.blockTriangularIterMatrix`, and
   `Papers.arxiv_2201_11282.blockTriangularIterStep`, proving invertibility of $\mathcal{P}$
   without rank assumptions on $B$ or $C$, the nonsingular splitting $\mathcal{B} = \mathcal{P} -
   \mathcal{R}$, fixed-point equivalence, residual operator identity $I - \mathcal{G}_{\alpha,\beta}
   = \mathcal{P}^{-1} \mathcal{B}$, and a `Fin 1` discrepancy witness for the displayed remainder
   matrix `Papers.arxiv_2201_11282.printedBlockTriangularRem`.
2. **Global convergence of the stationary iteration**:
   `Papers.arxiv_2201_11282.spectralRadius_blockTriangularIterMatrix_lt_one` and
   `Papers.arxiv_2201_11282.tendsto_blockTriangularIterStep_iterate`, establishing
   $\rho(\mathcal{G}_{\alpha,\beta}) < 1$ and trajectory convergence to the unique solution of
   $\mathcal{B} u = b$ for every right-hand side $b$ and initial guess $x_0$ under the
   singular-value / eigenvalue condition.
3. **Parameter-selection corollaries and preconditioned spectrum disk enclosure**: explicit
   convergence for $\alpha > \tilde{\alpha}$ and $\beta \ge \alpha$, asymptotic convergence for
   sufficiently large $\alpha$ or $\beta$, containment of $\sigma(\mathcal{P}^{-1} \mathcal{B})$ in
   the open disk $\{z \in \mathbb{C} : |z - 1| < 1\}$ (hence $\mathrm{Re}(\mu) > 0$), and a
   rectangular `Fin 2` / `Fin 1` / `Fin 1` non-vacuity witness.
4. **Three-step SPD back-substitution solver (Algorithm 1)**:
   `Papers.arxiv_2201_11282.blockTriangularSolve`, positive definiteness of all three subsystem
   coefficient matrices, exact inverse identity $\mathcal{P}^{-1} w = (v_1; v_2; v_3)$, and the
   three-equation triangular characterization.

## Main declarations

- Preconditioner, splitting & discrepancy witness:
  `Papers.arxiv_2201_11282.blockTriangularPrecond`,
  `Papers.arxiv_2201_11282.blockTriangularPrecond_def`,
  `Papers.arxiv_2201_11282.blockTriangularPrecond_mulVec_vec3`,
  `Papers.arxiv_2201_11282.isUnit_blockTriangularPrecond`,
  `Papers.arxiv_2201_11282.blockTriangularRem`,
  `Papers.arxiv_2201_11282.blockTriangularRem_def`,
  `Papers.arxiv_2201_11282.blockTriangularRem_mulVec_vec3`,
  `Papers.arxiv_2201_11282.blockTriangularRem_eq_sub`,
  `Papers.arxiv_2201_11282.unsymmThreeBlockSaddleMatrix_eq_sub_blockTriangular`,
  `Papers.arxiv_2201_11282.isMatrixSplitting_unsymmThreeBlockSaddleMatrix`,
  `Papers.arxiv_2201_11282.blockTriangularIterMatrix`,
  `Papers.arxiv_2201_11282.blockTriangularIterMatrix_def`,
  `Papers.arxiv_2201_11282.one_sub_blockTriangularIterMatrix`,
  `Papers.arxiv_2201_11282.blockTriangularIterStep`,
  `Papers.arxiv_2201_11282.blockTriangularIterStep_def`,
  `Papers.arxiv_2201_11282.blockTriangularIterStep_zero`,
  `Papers.arxiv_2201_11282.blockTriangularIterStep_eq`,
  `Papers.arxiv_2201_11282.blockTriangularIterStep_fixed_iff`,
  `Papers.arxiv_2201_11282.printedBlockTriangularRem`,
  `Papers.arxiv_2201_11282.printedBlockTriangularRem_def`,
  `Papers.arxiv_2201_11282.printedBlockTriangularRem_mulVec_vec3`,
  `Papers.arxiv_2201_11282.exists_printedBlockTriangularRem_discrepancy`.
- Global convergence: `Papers.arxiv_2201_11282.spectralRadius_blockTriangularIterMatrix_lt_one`,
  `Papers.arxiv_2201_11282.tendsto_blockTriangularIterStep_iterate`.
- Parameter corollaries & spectrum enclosure:
  `Papers.arxiv_2201_11282.spectralRadius_lt_one_of_alphaTilde_lt`,
  `Papers.arxiv_2201_11282.tendsto_blockTriangularIterStep_of_alphaTilde_lt`,
  `Papers.arxiv_2201_11282.exists_alpha_tendsto_blockTriangularIterStep`,
  `Papers.arxiv_2201_11282.exists_beta_tendsto_blockTriangularIterStep`,
  `Papers.arxiv_2201_11282.norm_sub_one_lt_one_of_mem_spectrum_preconditioned`,
  `Papers.arxiv_2201_11282.norm_sub_one_lt_one_of_mem_spectrum_preconditioned_of_alphaTilde_lt`,
  `Papers.arxiv_2201_11282.exists_blockTriangularIter_convergent_witness`.
- Three-step SPD solver: `Papers.arxiv_2201_11282.blockTriangularSolve`,
  `Papers.arxiv_2201_11282.blockTriangularSolve_def`,
  `Papers.arxiv_2201_11282.blockTriangularSolve_zero`,
  `Papers.arxiv_2201_11282.posDef_blockTriangularSolve_subsystems`,
  `Papers.arxiv_2201_11282.blockTriangularPrecond_mulVec_blockTriangularSolve`,
  `Papers.arxiv_2201_11282.blockTriangularSolve_eq_inv_mulVec`,
  `Papers.arxiv_2201_11282.eq_blockTriangularSolve_iff`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2201.11282v1`), Section 2:
- Splitting $\mathcal{B} = \mathcal{P} - \mathcal{R}$ and iteration  (lines 172–187):
  `Papers.arxiv_2201_11282.blockTriangularPrecond`,
  `Papers.arxiv_2201_11282.isUnit_blockTriangularPrecond`,
  `Papers.arxiv_2201_11282.blockTriangularRem`,
  `Papers.arxiv_2201_11282.blockTriangularRem_eq_sub`,
  `Papers.arxiv_2201_11282.unsymmThreeBlockSaddleMatrix_eq_sub_blockTriangular`,
  `Papers.arxiv_2201_11282.isMatrixSplitting_unsymmThreeBlockSaddleMatrix`,
  `Papers.arxiv_2201_11282.blockTriangularIterMatrix`,
  `Papers.arxiv_2201_11282.blockTriangularIterStep`,
  `Papers.arxiv_2201_11282.blockTriangularIterStep_eq`,
  `Papers.arxiv_2201_11282.blockTriangularIterStep_fixed_iff`,
  `Papers.arxiv_2201_11282.printedBlockTriangularRem`,
  `Papers.arxiv_2201_11282.exists_printedBlockTriangularRem_discrepancy`.
- Convergence theorem  and  (–, lines
  193–257): `Papers.arxiv_2201_11282.spectralRadius_blockTriangularIterMatrix_lt_one`,
  `Papers.arxiv_2201_11282.tendsto_blockTriangularIterStep_iterate`.
- Asymptotic feasibility and $\tilde{\alpha}$ parameter selection (lines 260, 283–287):
  `Papers.arxiv_2201_11282.exists_alpha_tendsto_blockTriangularIterStep`,
  `Papers.arxiv_2201_11282.exists_beta_tendsto_blockTriangularIterStep`,
  `Papers.arxiv_2201_11282.spectralRadius_lt_one_of_alphaTilde_lt`,
  `Papers.arxiv_2201_11282.tendsto_blockTriangularIterStep_of_alphaTilde_lt`.
- Preconditioned spectrum disk enclosure $\mathcal{P}^{-1} \mathcal{B} = I -
  \mathcal{G}_{\alpha,\beta}$ (lines 288–291):
  `Papers.arxiv_2201_11282.one_sub_blockTriangularIterMatrix`,
  `Papers.arxiv_2201_11282.norm_sub_one_lt_one_of_mem_spectrum_preconditioned`,
  `Papers.arxiv_2201_11282.norm_sub_one_lt_one_of_mem_spectrum_preconditioned_of_alphaTilde_lt`.
- Algorithm 1 three-step SPD back-substitution solver (lines 292–305):
  `Papers.arxiv_2201_11282.blockTriangularSolve`,
  `Papers.arxiv_2201_11282.posDef_blockTriangularSolve_subsystems`,
  `Papers.arxiv_2201_11282.blockTriangularPrecond_mulVec_blockTriangularSolve`,
  `Papers.arxiv_2201_11282.blockTriangularSolve_eq_inv_mulVec`,
  `Papers.arxiv_2201_11282.eq_blockTriangularSolve_iff`.

## Formalization Notes

Two statement discrepancies in Section 2 of `arXiv:2201.11282v1` are recorded and repaired:

1. **Displayed remainder matrix $\mathcal{R}$ in Section 2 (lines 177–181)**: The displayed formula
   $\mathcal{R} = [[0, 0, 0], [B, 0, -C^T], [0, -C, 0]]$
   (`Papers.arxiv_2201_11282.printedBlockTriangularRem`) omits the diagonal blocks $\alpha I +
   \beta B B^T$ and $\alpha I + \beta C C^T$ while retaining $-C^T$ in the $(2, 3)$ block, so
   $\mathcal{P} - \mathcal{R} \ne \mathcal{B}$ and the exact solution of $\mathcal{B} u = b$ is not
   a fixed point of the induced iteration (witnessed on `Fin 1` in
   `Papers.arxiv_2201_11282.exists_printedBlockTriangularRem_discrepancy`). The remainder
   satisfying $\mathcal{B} = \mathcal{P} - \mathcal{R}$ and matching the eigenvalue equations
   – (lines 204–207) is `Papers.arxiv_2201_11282.blockTriangularRem`
   ($[[0, 0, 0], [B, \alpha I + \beta B B^T, 0], [0, -C, \alpha I + \beta C C^T]]$).
2. **Transposed dimension of $C$ in Section 2 (, line 194)**: The theorem header writes
   "$C \in \mathbb{R}^{m \times l}$", whereas Section 1 (line 82) and the block products $C y$, $C^T
   z$, and $\alpha I + \beta C C^T$ require $C \in \mathbb{R}^{l \times m}$ (`C : Matrix l m ℝ`).
-/

public section

open Filter
open scoped Topology

namespace Papers.arxiv_2201_11282

open Matrix

/-! ### 1. Block Upper-Triangular Preconditioner, Splitting Remainder, and Discrepancy Witness -/

section PreconditionerAndSplitting

variable {n m l : Type*}

section BlockDefinitions

variable [Fintype n] [Fintype m] [DecidableEq m] [DecidableEq l]

/-- Block upper-triangular preconditioner
`[[A, Bᵀ, 0], [0, α • 1 + β • (B * Bᵀ), -Cᵀ], [0, 0, α • 1 + β • (C * Cᵀ)]]` ($\mathcal{P}$). -/
def blockTriangularPrecond (A : Matrix n n ℝ) (B : Matrix m n ℝ) (C : Matrix l m ℝ)
    (α β : ℝ) : Matrix ((n ⊕ m) ⊕ l) ((n ⊕ m) ⊕ l) ℝ :=
  fromBlocks3 A Bᵀ 0 0 (α • 1 + β • (B * Bᵀ)) (-Cᵀ) 0 0 (α • 1 + β • (C * Cᵀ))

/-- Definitional unfolding of `Papers.arxiv_2201_11282.blockTriangularPrecond`. -/
theorem blockTriangularPrecond_def (A : Matrix n n ℝ) (B : Matrix m n ℝ) (C : Matrix l m ℝ)
    (α β : ℝ) :
    blockTriangularPrecond A B C α β =
      fromBlocks3 A Bᵀ 0 0 (α • 1 + β • (B * Bᵀ)) (-Cᵀ) 0 0 (α • 1 + β • (C * Cᵀ)) := by
  rfl

/-- True splitting remainder
`[[0, 0, 0], [B, α • 1 + β • (B * Bᵀ), 0], [0, -C, α • 1 + β • (C * Cᵀ)]]` ($\mathcal{R}$)
satisfying $\mathcal{B} = \mathcal{P} - \mathcal{R}$. -/
def blockTriangularRem (B : Matrix m n ℝ) (C : Matrix l m ℝ) (α β : ℝ) :
    Matrix ((n ⊕ m) ⊕ l) ((n ⊕ m) ⊕ l) ℝ :=
  fromBlocks3 0 0 0 B (α • 1 + β • (B * Bᵀ)) 0 0 (-C) (α • 1 + β • (C * Cᵀ))

/-- Definitional unfolding of `Papers.arxiv_2201_11282.blockTriangularRem`. -/
theorem blockTriangularRem_def (B : Matrix m n ℝ) (C : Matrix l m ℝ) (α β : ℝ) :
    blockTriangularRem B C α β =
      fromBlocks3 0 0 0 B (α • 1 + β • (B * Bᵀ)) 0 0 (-C) (α • 1 + β • (C * Cᵀ)) := by
  rfl

/-- `Papers.arxiv_2201_11282.blockTriangularRem B C α β` equals
`Papers.arxiv_2201_11282.blockTriangularPrecond A B C α β -
Papers.arxiv_2201_11282.unsymmThreeBlockSaddleMatrix A B C`. -/
theorem blockTriangularRem_eq_sub (A : Matrix n n ℝ) (B : Matrix m n ℝ) (C : Matrix l m ℝ)
    (α β : ℝ) :
    blockTriangularRem B C α β =
      blockTriangularPrecond A B C α β - unsymmThreeBlockSaddleMatrix A B C := by
  rw [blockTriangularRem_def, blockTriangularPrecond_def, unsymmThreeBlockSaddleMatrix_def,
    fromBlocks3_sub]
  simp only [sub_self, sub_zero, zero_sub, sub_neg_eq_add, zero_add]

/-- Block splitting identity
`Papers.arxiv_2201_11282.unsymmThreeBlockSaddleMatrix A B C =
Papers.arxiv_2201_11282.blockTriangularPrecond A B C α β -
Papers.arxiv_2201_11282.blockTriangularRem B C α β`. -/
theorem unsymmThreeBlockSaddleMatrix_eq_sub_blockTriangular (A : Matrix n n ℝ)
    (B : Matrix m n ℝ) (C : Matrix l m ℝ) (α β : ℝ) :
    unsymmThreeBlockSaddleMatrix A B C =
      blockTriangularPrecond A B C α β - blockTriangularRem B C α β := by
  rw [blockTriangularRem_eq_sub A B C α β, sub_sub_cancel]

end BlockDefinitions

/-- Displayed matrix `[[0, 0, 0], [B, 0, -Cᵀ], [0, -C, 0]]` written for $\mathcal{R}$ in Section 2
of `arXiv:2201.11282v1` (lines 177–181). -/
def printedBlockTriangularRem (B : Matrix m n ℝ) (C : Matrix l m ℝ) :
    Matrix ((n ⊕ m) ⊕ l) ((n ⊕ m) ⊕ l) ℝ :=
  fromBlocks3 0 0 0 B 0 (-Cᵀ) 0 (-C) 0

/-- Definitional unfolding of `Papers.arxiv_2201_11282.printedBlockTriangularRem`. -/
theorem printedBlockTriangularRem_def (B : Matrix m n ℝ) (C : Matrix l m ℝ) :
    printedBlockTriangularRem B C = fromBlocks3 0 0 0 B 0 (-Cᵀ) 0 (-C) 0 := by
  rfl

section MulVecVec3

variable [Fintype n] [Fintype m] [Fintype l]

/-- Block matrix-vector product of `Papers.arxiv_2201_11282.printedBlockTriangularRem` with
`Matrix.vec3 x y z`. -/
@[simp, grind =]
theorem printedBlockTriangularRem_mulVec_vec3 (B : Matrix m n ℝ) (C : Matrix l m ℝ)
    (x : n → ℝ) (y : m → ℝ) (z : l → ℝ) :
    printedBlockTriangularRem B C *ᵥ vec3 x y z =
      vec3 0 (B *ᵥ x - Cᵀ *ᵥ z) (-(C *ᵥ y)) := by
  rw [printedBlockTriangularRem_def, fromBlocks3_mulVec_vec3]
  simp only [zero_mulVec, neg_mulVec, add_zero, zero_add]
  rw [← sub_eq_add_neg]

section WithDecidableML

variable [DecidableEq m] [DecidableEq l]

/-- Block matrix-vector product of `Papers.arxiv_2201_11282.blockTriangularPrecond` with
`Matrix.vec3 x y z`. -/
@[simp, grind =]
theorem blockTriangularPrecond_mulVec_vec3 (A : Matrix n n ℝ) (B : Matrix m n ℝ)
    (C : Matrix l m ℝ) (α β : ℝ) (x : n → ℝ) (y : m → ℝ) (z : l → ℝ) :
    blockTriangularPrecond A B C α β *ᵥ vec3 x y z =
      vec3 (A *ᵥ x + Bᵀ *ᵥ y) ((α • 1 + β • (B * Bᵀ)) *ᵥ y - Cᵀ *ᵥ z)
        ((α • 1 + β • (C * Cᵀ)) *ᵥ z) := by
  rw [blockTriangularPrecond_def, fromBlocks3_mulVec_vec3]
  simp only [zero_mulVec, neg_mulVec, add_zero, zero_add, ← sub_eq_add_neg]

/-- Block matrix-vector product of `Papers.arxiv_2201_11282.blockTriangularRem` with
`Matrix.vec3 x y z`. -/
@[simp, grind =]
theorem blockTriangularRem_mulVec_vec3 (B : Matrix m n ℝ) (C : Matrix l m ℝ) (α β : ℝ)
    (x : n → ℝ) (y : m → ℝ) (z : l → ℝ) :
    blockTriangularRem B C α β *ᵥ vec3 x y z =
      vec3 0 (B *ᵥ x + (α • 1 + β • (B * Bᵀ)) *ᵥ y)
        (-(C *ᵥ y) + (α • 1 + β • (C * Cᵀ)) *ᵥ z) := by
  rw [blockTriangularRem_def, fromBlocks3_mulVec_vec3]
  simp only [zero_mulVec, neg_mulVec, add_zero, zero_add]

end WithDecidableML

end MulVecVec3

section IterationScheme

variable [Fintype n] [Fintype m] [Fintype l] [DecidableEq n] [DecidableEq m] [DecidableEq l]

/-- `Papers.arxiv_2201_11282.blockTriangularPrecond A B C α β` is invertible whenever `A` is
positive definite, `0 < α`, and `0 ≤ β`, without any rank assumption on `B` or `C`. -/
theorem isUnit_blockTriangularPrecond {A : Matrix n n ℝ} (hA : A.PosDef)
    (B : Matrix m n ℝ) (C : Matrix l m ℝ) {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) :
    IsUnit (blockTriangularPrecond A B C α β) := by
  rw [blockTriangularPrecond_def, isUnit_fromBlocks3_upperTriangular_iff]
  exact ⟨hA.isUnit, (posDef_shiftedOuterGram hα hβ B).isUnit,
    (posDef_shiftedOuterGram hα hβ C).isUnit⟩

/-- `(blockTriangularPrecond A B C α β, blockTriangularRem B C α β)` is a nonsingular matrix
splitting of `Papers.arxiv_2201_11282.unsymmThreeBlockSaddleMatrix A B C` whenever `A` is positive
definite, `0 < α`, and `0 ≤ β`. -/
theorem isMatrixSplitting_unsymmThreeBlockSaddleMatrix {A : Matrix n n ℝ} (hA : A.PosDef)
    (B : Matrix m n ℝ) (C : Matrix l m ℝ) {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) :
    (unsymmThreeBlockSaddleMatrix A B C).IsMatrixSplitting
      (blockTriangularPrecond A B C α β) (blockTriangularRem B C α β) :=
  isMatrixSplitting_iff.mpr
    ⟨isUnit_blockTriangularPrecond hA B C hα hβ,
      unsymmThreeBlockSaddleMatrix_eq_sub_blockTriangular A B C α β⟩

/-- Iteration matrix $\mathcal{G}_{\alpha,\beta} = \mathcal{P}^{-1} \mathcal{R}$ associated with
the block upper-triangular splitting of `Papers.arxiv_2201_11282.unsymmThreeBlockSaddleMatrix`. -/
noncomputable def blockTriangularIterMatrix (A : Matrix n n ℝ) (B : Matrix m n ℝ)
    (C : Matrix l m ℝ) (α β : ℝ) : Matrix ((n ⊕ m) ⊕ l) ((n ⊕ m) ⊕ l) ℝ :=
  splittingIterMatrix (blockTriangularPrecond A B C α β) (blockTriangularRem B C α β)

/-- Definitional unfolding of `Papers.arxiv_2201_11282.blockTriangularIterMatrix`. -/
theorem blockTriangularIterMatrix_def (A : Matrix n n ℝ) (B : Matrix m n ℝ)
    (C : Matrix l m ℝ) (α β : ℝ) :
    blockTriangularIterMatrix A B C α β =
      splittingIterMatrix (blockTriangularPrecond A B C α β) (blockTriangularRem B C α β) := by
  rfl

/-- Preconditioned operator identity
`1 - blockTriangularIterMatrix A B C α β =
(blockTriangularPrecond A B C α β)⁻¹ * unsymmThreeBlockSaddleMatrix A B C` whenever `A` is
positive definite, `0 < α`, and `0 ≤ β`. -/
theorem one_sub_blockTriangularIterMatrix {A : Matrix n n ℝ} (hA : A.PosDef)
    (B : Matrix m n ℝ) (C : Matrix l m ℝ) {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) :
    1 - blockTriangularIterMatrix A B C α β =
      (blockTriangularPrecond A B C α β)⁻¹ * unsymmThreeBlockSaddleMatrix A B C := by
  rw [blockTriangularIterMatrix_def]
  exact one_sub_splittingIterMatrix (isMatrixSplitting_unsymmThreeBlockSaddleMatrix hA B C hα hβ)

/-- One step `x ↦ P⁻¹ *ᵥ (R *ᵥ x + b)` of the stationary iteration associated with the block
upper-triangular splitting of `Papers.arxiv_2201_11282.unsymmThreeBlockSaddleMatrix`. -/
noncomputable def blockTriangularIterStep (A : Matrix n n ℝ) (B : Matrix m n ℝ)
    (C : Matrix l m ℝ) (α β : ℝ) (b x : (n ⊕ m) ⊕ l → ℝ) : (n ⊕ m) ⊕ l → ℝ :=
  splittingStep (blockTriangularPrecond A B C α β) (blockTriangularRem B C α β) b x

/-- Definitional unfolding of `Papers.arxiv_2201_11282.blockTriangularIterStep`. -/
theorem blockTriangularIterStep_def (A : Matrix n n ℝ) (B : Matrix m n ℝ)
    (C : Matrix l m ℝ) (α β : ℝ) (b x : (n ⊕ m) ⊕ l → ℝ) :
    blockTriangularIterStep A B C α β b x =
      splittingStep (blockTriangularPrecond A B C α β) (blockTriangularRem B C α β) b x := by
  rfl

/-- Evaluating `Papers.arxiv_2201_11282.blockTriangularIterStep` at `x = 0` yields
`(blockTriangularPrecond A B C α β)⁻¹ *ᵥ b`. -/
@[simp, grind =]
theorem blockTriangularIterStep_zero (A : Matrix n n ℝ) (B : Matrix m n ℝ)
    (C : Matrix l m ℝ) (α β : ℝ) (b : (n ⊕ m) ⊕ l → ℝ) :
    blockTriangularIterStep A B C α β b 0 = (blockTriangularPrecond A B C α β)⁻¹ *ᵥ b := by
  rw [blockTriangularIterStep_def, splittingStep_zero_vec]

/-- Affine form `blockTriangularIterStep A B C α β b x =
blockTriangularIterMatrix A B C α β *ᵥ x + (blockTriangularPrecond A B C α β)⁻¹ *ᵥ b`. -/
theorem blockTriangularIterStep_eq (A : Matrix n n ℝ) (B : Matrix m n ℝ)
    (C : Matrix l m ℝ) (α β : ℝ) (b x : (n ⊕ m) ⊕ l → ℝ) :
    blockTriangularIterStep A B C α β b x =
      blockTriangularIterMatrix A B C α β *ᵥ x + (blockTriangularPrecond A B C α β)⁻¹ *ᵥ b := by
  rw [blockTriangularIterStep_def, blockTriangularIterMatrix_def,
    splittingStep_eq_splittingIterMatrix_mulVec_add]

/-- Fixed points of `Papers.arxiv_2201_11282.blockTriangularIterStep A B C α β b` coincide with
solutions of `unsymmThreeBlockSaddleMatrix A B C *ᵥ x = b` whenever `A` is positive definite, `0 <
α`, and `0 ≤ β`. -/
theorem blockTriangularIterStep_fixed_iff {A : Matrix n n ℝ} (hA : A.PosDef)
    (B : Matrix m n ℝ) (C : Matrix l m ℝ) {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (b x : (n ⊕ m) ⊕ l → ℝ) :
    blockTriangularIterStep A B C α β b x = x ↔
      unsymmThreeBlockSaddleMatrix A B C *ᵥ x = b := by
  rw [blockTriangularIterStep_def]
  exact splittingStep_fixed_iff (isMatrixSplitting_unsymmThreeBlockSaddleMatrix hA B C hα hβ) b x

end IterationScheme

end PreconditionerAndSplitting

section DiscrepancyWitness

private lemma minEigenvalue_and_maxEigenvalue_one {I : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I] (hS : (1 : Matrix I I ℝ).IsSymm) :
    hS.minEigenvalue = 1 ∧ hS.maxEigenvalue = 1 := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have hv : (fun _ : I ↦ (1 : ℝ)) ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 i₀)
  have heig : (1 : Matrix I I ℝ) *ᵥ (fun _ : I ↦ (1 : ℝ)) = (1 : ℝ) • (fun _ : I ↦ (1 : ℝ)) := by
    rw [one_mulVec, one_smul]
  obtain ⟨hmin_le, hle_max⟩ := hS.eigenvalue_mem_Icc_of_mulVec_eq_smul hv heig
  refine ⟨le_antisymm hmin_le (hS.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ by
      rw [one_mulVec, one_mul]),
    le_antisymm (hS.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ by
      rw [one_mulVec, one_mul]) hle_max⟩

private lemma minEigenvalue_and_maxEigenvalue_of_eq_one {I : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I] {M : Matrix I I ℝ}
    (hS : M.IsSymm) (hM : M = 1) :
    hS.minEigenvalue = 1 ∧ hS.maxEigenvalue = 1 := by
  subst hM
  exact minEigenvalue_and_maxEigenvalue_one hS

/-- Concrete `Fin 1` witness demonstrating the discrepancy in
`Papers.arxiv_2201_11282.printedBlockTriangularRem`: for `A = B = C = 1` and `α = β = 1`, `A` is
positive definite, `B` and `C` have full row rank, `0 < α`, `0 < β`, and the singular-value
convergence inequality holds, yet `blockTriangularPrecond A B C α β - printedBlockTriangularRem B C
≠ unsymmThreeBlockSaddleMatrix A B C` and the unique solution `u` of `unsymmThreeBlockSaddleMatrix A
B C *ᵥ u = vec3 0 0 1` is not a fixed point of `splittingStep (blockTriangularPrecond A B C α β)
(printedBlockTriangularRem B C) (vec3 0 0 1)`. -/
theorem exists_printedBlockTriangularRem_discrepancy :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let C : Matrix (Fin 1) (Fin 1) ℝ := 1
    let α : ℝ := 1
    let β : ℝ := 1
    let b : (Fin 1 ⊕ Fin 1) ⊕ Fin 1 → ℝ := vec3 0 0 1
    let u : (Fin 1 ⊕ Fin 1) ⊕ Fin 1 → ℝ := (unsymmThreeBlockSaddleMatrix A B C)⁻¹ *ᵥ b
    ∃ (hA : A.PosDef),
      B.HasFullRowRank ∧ C.HasFullRowRank ∧ 0 < α ∧ 0 < β ∧
        C.maxSingularValue ^ 2 / (α + β * (Cᵀ).minSingularValue ^ 2) +
          2 * (Bᵀ).maxSingularValue ^ 2 / hA.isHermitian.isSymm.minEigenvalue <
            4 * (α + β * (Bᵀ).minSingularValue ^ 2) ∧
        blockTriangularPrecond A B C α β - printedBlockTriangularRem B C ≠
          unsymmThreeBlockSaddleMatrix A B C ∧
        unsymmThreeBlockSaddleMatrix A B C *ᵥ u = b ∧
        splittingStep (blockTriangularPrecond A B C α β) (printedBlockTriangularRem B C) b u ≠
          u := by
  dsimp only
  set A : Matrix (Fin 1) (Fin 1) ℝ := 1
  set B : Matrix (Fin 1) (Fin 1) ℝ := 1
  set C : Matrix (Fin 1) (Fin 1) ℝ := 1
  set b : (Fin 1 ⊕ Fin 1) ⊕ Fin 1 → ℝ := vec3 0 0 1
  set u : (Fin 1 ⊕ Fin 1) ⊕ Fin 1 → ℝ := (unsymmThreeBlockSaddleMatrix A B C)⁻¹ *ᵥ b
  have hA : A.PosDef := PosDef.one
  have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).HasFullRowRank :=
    hasFullRowRank_iff_surjective_mulVec.mpr fun y ↦ ⟨y, one_mulVec y⟩
  have hminA : hA.isHermitian.isSymm.minEigenvalue = 1 :=
    (minEigenvalue_and_maxEigenvalue_one hA.isHermitian.isSymm).1
  have hmaxC : C.maxSingularValue ^ 2 = 1 := by
    rw [sq_maxSingularValue_eq_maxEigenvalue_innerGram]
    exact (minEigenvalue_and_maxEigenvalue_of_eq_one (isSymm_innerGram C)
      (by dsimp only [C]; rw [transpose_one, Matrix.mul_one])).2
  have hminC : (Cᵀ).minSingularValue ^ 2 = 1 := by
    rw [sq_minSingularValue_transpose_eq_outerGram]
    exact (minEigenvalue_and_maxEigenvalue_of_eq_one (isSymm_outerGram C)
      (by dsimp only [C]; rw [transpose_one, Matrix.mul_one])).1
  have hassump :
      C.maxSingularValue ^ 2 / (1 + 1 * (Cᵀ).minSingularValue ^ 2) +
        2 * (Bᵀ).maxSingularValue ^ 2 / hA.isHermitian.isSymm.minEigenvalue <
          4 * (1 + 1 * (Bᵀ).minSingularValue ^ 2) := by
    dsimp only [B, C] at hmaxC hminC ⊢
    rw [transpose_one] at hminC ⊢
    rw [hmaxC, hminC, hminA]
    norm_num
  have hsub_ne :
      blockTriangularPrecond A B C 1 1 - printedBlockTriangularRem B C ≠
        unsymmThreeBlockSaddleMatrix A B C := fun heq ↦ by
    have hmul := congrFun (congrArg (· *ᵥ vec3 (0 : Fin 1 → ℝ) 1 0) heq) (Sum.inl (Sum.inr 0))
    rw [sub_mulVec, blockTriangularPrecond_mulVec_vec3, printedBlockTriangularRem_mulVec_vec3,
      unsymmThreeBlockSaddleMatrix_mulVec_vec3] at hmul
    simp only [Pi.sub_apply, vec3_inl_inr, B, C, one_smul, transpose_one, Matrix.mul_one,
      add_mulVec, one_mulVec, mulVec_zero, sub_zero, neg_zero, Pi.add_apply,
      Pi.one_apply, Pi.zero_apply] at hmul
    norm_num at hmul
  have hBu_cand :
      unsymmThreeBlockSaddleMatrix A B C *ᵥ vec3 (-1 : Fin 1 → ℝ) 1 1 = b := by
    rw [unsymmThreeBlockSaddleMatrix_mulVec_vec3]
    simp only [A, B, C, b, transpose_one, one_mulVec, neg_add_cancel, neg_neg, vec3_ext_iff,
      true_and]
    exact ⟨by ext i; simp only [Pi.sub_apply, Pi.one_apply, Pi.zero_apply, sub_self], trivial⟩
  have hB_unit : IsUnit (unsymmThreeBlockSaddleMatrix A B C) :=
    isUnit_unsymmThreeBlockSaddleMatrix hA h1 h1
  have hB_det : IsUnit (unsymmThreeBlockSaddleMatrix A B C).det :=
    (unsymmThreeBlockSaddleMatrix A B C).isUnit_iff_isUnit_det.mp hB_unit
  have hBu : unsymmThreeBlockSaddleMatrix A B C *ᵥ u = b := by
    dsimp only [u]
    rw [mulVec_mulVec, mul_nonsing_inv _ hB_det, one_mulVec]
  have hu_eq : u = vec3 (-1 : Fin 1 → ℝ) 1 1 := by
    dsimp only [u]
    rw [← hBu_cand, mulVec_mulVec, nonsing_inv_mul _ hB_det, one_mulVec]
  have hstep_ne :
      splittingStep (blockTriangularPrecond A B C 1 1) (printedBlockTriangularRem B C) b u ≠
        u := fun hfix ↦ by
    have hP_unit : IsUnit (blockTriangularPrecond A B C 1 1) :=
      isUnit_blockTriangularPrecond hA B C zero_lt_one zero_le_one
    have hP_det : IsUnit (blockTriangularPrecond A B C 1 1).det :=
      (blockTriangularPrecond A B C 1 1).isUnit_iff_isUnit_det.mp hP_unit
    have hmul := congrArg (blockTriangularPrecond A B C 1 1 *ᵥ ·) hfix
    rw [splittingStep_def, mulVec_mulVec, mul_nonsing_inv _ hP_det, one_mulVec, hu_eq] at hmul
    rw [printedBlockTriangularRem_mulVec_vec3, blockTriangularPrecond_mulVec_vec3,
      show b = vec3 0 0 1 from rfl, vec3_add_vec3, vec3_ext_iff] at hmul
    have h3 := congrFun hmul.2.2 0
    simp only [C, one_smul, transpose_one, Matrix.mul_one, add_mulVec, one_mulVec,
      Pi.add_apply, Pi.neg_apply, Pi.one_apply] at h3
    norm_num at h3
  exact ⟨hA, h1, h1, zero_lt_one, zero_lt_one, hassump, hsub_ne, hBu, hstep_ne⟩

end DiscrepancyWitness

/-! ### 2. Global Convergence of the Block Upper-Triangular Splitting Iteration -/

section ConvergenceAnalysis

variable {n m l : Type*}

private lemma map_ofReal_transpose {I J : Type*} (M : Matrix I J ℝ) :
    Mᵀ.map Complex.ofReal = (M.map Complex.ofReal)ᵀ := by
  ext i j; rfl

private lemma map_ofReal_neg {I J : Type*} (M : Matrix I J ℝ) :
    (-M).map Complex.ofReal = -(M.map Complex.ofReal) := by
  ext i j; simp only [Matrix.neg_apply, map_apply, Complex.ofReal_neg]

private lemma map_ofReal_mul {I J K : Type*} [Fintype J] (M : Matrix I J ℝ) (N : Matrix J K ℝ) :
    (M * N).map Complex.ofReal = M.map Complex.ofReal * N.map Complex.ofReal := by
  ext i k; simp only [map_apply, Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]

private lemma inv_mulVec_mulVec_complex {I : Type*} [Fintype I] [DecidableEq I]
    {Q : Matrix I I ℂ} (hQ : IsUnit Q) (w : I → ℂ) : Q⁻¹ *ᵥ (Q *ᵥ w) = w := by
  rw [mulVec_mulVec, nonsing_inv_mul Q (Q.isUnit_iff_isUnit_det.mp hQ), one_mulVec]

private lemma isUnit_mulVec_eq_zero_complex {I : Type*} [Fintype I] [DecidableEq I]
    {Q : Matrix I I ℂ} (hQ : IsUnit Q) {w : I → ℂ} (hw : Q *ᵥ w = 0) : w = 0 := by
  rw [← inv_mulVec_mulVec_complex hQ w, hw, mulVec_zero]

private lemma hasFullRowRank_transpose_map_ofReal_mulVec_eq_zero {I J : Type*}
    [Fintype I] [Fintype J] {M : Matrix I J ℝ} (hM : M.HasFullRowRank) {w : I → ℂ}
    (hw : (M.map Complex.ofReal)ᵀ *ᵥ w = 0) : w = 0 := by
  have hre : Mᵀ *ᵥ (fun i ↦ (w i).re) = 0 := by
    ext j
    simpa only [mulVec, dotProduct, transpose_apply, map_apply, Complex.re_sum,
      Complex.re_ofReal_mul, Pi.zero_apply, Complex.zero_re] using
      congrArg Complex.re (congrFun hw j)
  have him : Mᵀ *ᵥ (fun i ↦ (w i).im) = 0 := by
    ext j
    simpa only [mulVec, dotProduct, transpose_apply, map_apply, Complex.im_sum,
      Complex.im_ofReal_mul, Pi.zero_apply, Complex.zero_im] using
      congrArg Complex.im (congrFun hw j)
  have hre0 := hM.transpose_mulVec_eq_zero_iff.mp hre
  have him0 := hM.transpose_mulVec_eq_zero_iff.mp him
  exact funext fun i ↦ Complex.ext (congrFun hre0 i) (congrFun him0 i)

private lemma map_ofReal_precond_mulVec_vec3
    [Fintype n] [Fintype m] [Fintype l] [DecidableEq m] [DecidableEq l]
    (A : Matrix n n ℝ) (B : Matrix m n ℝ) (C : Matrix l m ℝ) (α β : ℝ)
    (x : n → ℂ) (y : m → ℂ) (z : l → ℂ) :
    ((blockTriangularPrecond A B C α β).map Complex.ofReal) *ᵥ vec3 x y z =
      vec3 ((A.map Complex.ofReal) *ᵥ x + (B.map Complex.ofReal)ᵀ *ᵥ y)
        (((α • (1 : Matrix m m ℝ) + β • (B * Bᵀ)).map Complex.ofReal) *ᵥ y -
          (C.map Complex.ofReal)ᵀ *ᵥ z)
        (((α • (1 : Matrix l l ℝ) + β • (C * Cᵀ)).map Complex.ofReal) *ᵥ z) := by
  rw [blockTriangularPrecond_def, fromBlocks3_map, map_ofReal_transpose, map_ofReal_neg,
    map_ofReal_transpose, fromBlocks3_mulVec_vec3]
  simp only [Matrix.map_zero _ Complex.ofReal_zero, zero_mulVec, neg_mulVec, add_zero, zero_add,
    ← sub_eq_add_neg]

private lemma map_ofReal_rem_mulVec_vec3
    [Fintype n] [Fintype m] [Fintype l] [DecidableEq m] [DecidableEq l]
    (B : Matrix m n ℝ) (C : Matrix l m ℝ) (α β : ℝ)
    (x : n → ℂ) (y : m → ℂ) (z : l → ℂ) :
    ((blockTriangularRem B C α β).map Complex.ofReal) *ᵥ vec3 x y z =
      vec3 0 ((B.map Complex.ofReal) *ᵥ x +
          ((α • (1 : Matrix m m ℝ) + β • (B * Bᵀ)).map Complex.ofReal) *ᵥ y)
        (-((C.map Complex.ofReal) *ᵥ y) +
          ((α • (1 : Matrix l l ℝ) + β • (C * Cᵀ)).map Complex.ofReal) *ᵥ z) := by
  rw [blockTriangularRem_def, fromBlocks3_map, map_ofReal_neg, fromBlocks3_mulVec_vec3]
  simp only [Matrix.map_zero _ Complex.ofReal_zero, zero_mulVec, neg_mulVec, add_zero, zero_add]

section GenEigenvalue

variable [Fintype n] [Fintype m] [Fintype l]
  [DecidableEq m] [DecidableEq l]
  [Nonempty n] [Nonempty m] [Nonempty l]

private lemma genEigenvalue_norm_lt_one_blockTriangular
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {C : Matrix l m ℝ} {α β : ℝ}
    (hA : A.PosDef) (hB : B.HasFullRowRank) (hC : C.HasFullRowRank)
    (hα : 0 < α) (hβ : 0 < β)
    (hassump :
      C.maxSingularValue ^ 2 / (α + β * (Cᵀ).minSingularValue ^ 2) +
        2 * (Bᵀ).maxSingularValue ^ 2 / hA.isHermitian.isSymm.minEigenvalue <
          4 * (α + β * (Bᵀ).minSingularValue ^ 2))
    (lam : ℂ) (v : (n ⊕ m) ⊕ l → ℂ) (hv : v ≠ 0)
    (heig : ((blockTriangularRem B C α β).map Complex.ofReal) *ᵥ v =
      lam • (((blockTriangularPrecond A B C α β).map Complex.ofReal) *ᵥ v)) :
    ‖lam‖ < 1 := by
  classical
  by_cases hlam0 : lam = 0
  · rw [hlam0, norm_zero]; exact zero_lt_one
  have hlam1 : lam ≠ 1 := fun h1 ↦ by
    subst h1
    rw [one_smul] at heig
    have hsub :
        (((blockTriangularPrecond A B C α β - blockTriangularRem B C α β).map
          Complex.ofReal)) *ᵥ v = 0 := by
      change (Complex.ofRealHom.mapMatrix
        (blockTriangularPrecond A B C α β - blockTriangularRem B C α β)) *ᵥ v = 0
      rw [map_sub, sub_mulVec]
      exact sub_eq_zero.mpr heig.symm
    rw [← unsymmThreeBlockSaddleMatrix_eq_sub_blockTriangular A B C α β] at hsub
    have hBC_unit : IsUnit ((unsymmThreeBlockSaddleMatrix A B C).map Complex.ofReal) :=
      isUnit_map_ofReal_iff.mpr (isUnit_unsymmThreeBlockSaddleMatrix hA hB hC)
    exact hv (isUnit_mulVec_eq_zero_complex hBC_unit hsub)
  let x : n → ℂ := fun i ↦ v (Sum.inl (Sum.inl i))
  let y : m → ℂ := fun j ↦ v (Sum.inl (Sum.inr j))
  let z : l → ℂ := fun k ↦ v (Sum.inr k)
  have hv_eq : vec3 x y z = v := vec3_surjective v
  rw [← hv_eq, map_ofReal_rem_mulVec_vec3, map_ofReal_precond_mulVec_vec3, vec3_smul,
    vec3_ext_iff] at heig
  obtain ⟨heq21, heq22, heq23⟩ := heig
  have hx_eq : (A.map Complex.ofReal) *ᵥ x + (B.map Complex.ofReal)ᵀ *ᵥ y = 0 :=
    (smul_eq_zero.mp heq21.symm).resolve_left hlam0
  have hAC_unit : IsUnit (A.map Complex.ofReal) := isUnit_map_ofReal_iff.mpr hA.isUnit
  have hy_ne : y ≠ 0 := fun hy0 ↦ by
    have hx0 : x = 0 := by
      rw [hy0, mulVec_zero, add_zero] at hx_eq
      exact isUnit_mulVec_eq_zero_complex hAC_unit hx_eq
    rw [hx0, hy0, mulVec_zero, mulVec_zero, add_zero, zero_sub, smul_neg, eq_comm,
      neg_eq_zero] at heq22
    have hCz : (C.map Complex.ofReal)ᵀ *ᵥ z = 0 := (smul_eq_zero.mp heq22).resolve_left hlam0
    have hz0 : z = 0 := hasFullRowRank_transpose_map_ofReal_mulVec_eq_zero hC hCz
    exact hv (by rw [← hv_eq, hx0, hy0, hz0, vec3_zero])
  set MB : Matrix m m ℝ := α • 1 + β • (B * Bᵀ)
  set MC : Matrix l l ℝ := α • 1 + β • (C * Cᵀ)
  have hMB_pd : MB.PosDef := posDef_shiftedOuterGram hα hβ.le B
  have hMC_pd : MC.PosDef := posDef_shiftedOuterGram hα hβ.le C
  have hMC_unit : IsUnit (MC.map Complex.ofReal) := isUnit_map_ofReal_iff.mpr hMC_pd.isUnit
  set SB : Matrix m m ℝ := B * A⁻¹ * Bᵀ
  set KC : Matrix m m ℝ := Cᵀ * MC⁻¹ * C
  have hSB_pd : SB.PosDef := hB.posDef_mul_inv_mul_transpose hA
  have hKC_psd : KC.PosSemidef := by
    dsimp only [KC]
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hMC_pd.inv.posSemidef.conjTranspose_mul_mul_same C
  have hBx : (B.map Complex.ofReal) *ᵥ x = -((SB.map Complex.ofReal) *ᵥ y) := by
    have hx_inv : x = -((A.map Complex.ofReal)⁻¹ *ᵥ ((B.map Complex.ofReal)ᵀ *ᵥ y)) := by
      have h1 : (A.map Complex.ofReal) *ᵥ x = -((B.map Complex.ofReal)ᵀ *ᵥ y) :=
        eq_neg_of_add_eq_zero_left hx_eq
      have h2 := congrArg ((A.map Complex.ofReal)⁻¹ *ᵥ ·) h1
      rwa [inv_mulVec_mulVec_complex hAC_unit, mulVec_neg] at h2
    rw [hx_inv, mulVec_neg]
    congr 1
    dsimp only [SB]
    rw [map_ofReal_mul, map_ofReal_mul, ← inv_map_ofReal hA.isUnit, map_ofReal_transpose,
      mulVec_mulVec, mulVec_mulVec]
  have hCz_rel : (lam - 1) • ((C.map Complex.ofReal)ᵀ *ᵥ z) = -((KC.map Complex.ofReal) *ᵥ y) := by
    have hMCz : (lam - 1) • ((MC.map Complex.ofReal) *ᵥ z) = -((C.map Complex.ofReal) *ᵥ y) := by
      rw [sub_smul, one_smul, ← heq23]
      abel
    have hz_rel : (lam - 1) • z =
        -((MC.map Complex.ofReal)⁻¹ *ᵥ ((C.map Complex.ofReal) *ᵥ y)) := by
      have h1 := congrArg ((MC.map Complex.ofReal)⁻¹ *ᵥ ·) hMCz
      rwa [mulVec_smul, inv_mulVec_mulVec_complex hMC_unit, mulVec_neg] at h1
    have h2 := congrArg ((C.map Complex.ofReal)ᵀ *ᵥ ·) hz_rel
    rw [mulVec_smul, mulVec_neg] at h2
    rw [h2]
    congr 1
    dsimp only [KC]
    rw [map_ofReal_mul, map_ofReal_mul, map_ofReal_transpose, ← inv_map_ofReal hMC_pd.isUnit,
      mulVec_mulVec, mulVec_mulVec]
  have hvec_rel :
      (lam - 1) • (-((SB.map Complex.ofReal) *ᵥ y) + (MB.map Complex.ofReal) *ᵥ y) =
        lam • ((lam - 1) • ((MB.map Complex.ofReal) *ᵥ y) + (KC.map Complex.ofReal) *ᵥ y) := by
    have hmul := congrArg ((lam - 1) • ·) heq22
    rw [hBx] at hmul
    calc (lam - 1) • (-((SB.map Complex.ofReal) *ᵥ y) + (MB.map Complex.ofReal) *ᵥ y)
        = (lam - 1) • (lam • ((MB.map Complex.ofReal) *ᵥ y - (C.map Complex.ofReal)ᵀ *ᵥ z)) := hmul
      _ = lam • ((lam - 1) • ((MB.map Complex.ofReal) *ᵥ y) -
            (lam - 1) • ((C.map Complex.ofReal)ᵀ *ᵥ z)) := by
          rw [smul_comm (lam - 1) lam, smul_sub]
      _ = lam • ((lam - 1) • ((MB.map Complex.ofReal) *ᵥ y) + (KC.map Complex.ofReal) *ᵥ y) := by
          rw [hCz_rel, sub_neg_eq_add]
  set a : ℝ := complexQuadForm MB y
  set pS : ℝ := complexQuadForm SB y
  set pC : ℝ := complexQuadForm KC y
  have ha_pos : 0 < a := hMB_pd.complexQuadForm_pos hy_ne
  have hpS_pos : 0 < pS := hSB_pd.complexQuadForm_pos hy_ne
  have hpC_nn : 0 ≤ pC := hKC_psd.complexQuadForm_nonneg y
  have hsum : pC + 2 * pS < 4 * a :=
    complexQuadForm_saddle_lt_four_mul hA B C hα hβ.le hassump hy_ne
  have hdot := congrArg (star y ⬝ᵥ ·) hvec_rel
  rw [dotProduct_smul, dotProduct_add, dotProduct_neg, dotProduct_smul, dotProduct_add,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    hMB_pd.isHermitian.isSymm.star_dotProduct_map_ofReal_mulVec_eq_ofReal y,
    hSB_pd.isHermitian.isSymm.star_dotProduct_map_ofReal_mulVec_eq_ofReal y,
    hKC_psd.isHermitian.isSymm.star_dotProduct_map_ofReal_mulVec_eq_ofReal y] at hdot
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
  have hquad :
      let c := a - pS
      let b := 2 * a - pC - pS
      lam ^ 2 - ((b / a : ℝ) : ℂ) * lam + ((c / a : ℝ) : ℂ) = 0 := by
    dsimp only
    push_cast
    have hpoly : (a : ℂ) * lam ^ 2 - ((2 * a - pC - pS : ℝ) : ℂ) * lam +
        ((a - pS : ℝ) : ℂ) = 0 := by
      push_cast
      linear_combination hdot.symm
    field_simp [ha_ne]
    push_cast at hpoly ⊢
    linear_combination hpoly
  exact norm_lt_one_of_saddle_quadratic ha_pos hpS_pos hpC_nn hsum hlam1 hquad

end GenEigenvalue

section MainTheorem

variable [Fintype n] [Fintype m] [Fintype l]
  [DecidableEq n] [DecidableEq m] [DecidableEq l]
  [Nonempty n] [Nonempty m] [Nonempty l]

/-- **Spectral-radius convergence bound**: if `A` is symmetric positive definite, `B` and `C` have
full row rank on nonempty finite index types, `0 < α`, `0 < β`, and
`σ_max(C)^2 / (α + β σ_min(Cᵀ)^2) + 2 σ_max(Bᵀ)^2 / λ_min(A) < 4 (α + β σ_min(Bᵀ)^2)`, then
`spectralRadius ℂ ((blockTriangularIterMatrix A B C α β).map Complex.ofReal) < 1`. -/
theorem spectralRadius_blockTriangularIterMatrix_lt_one
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {C : Matrix l m ℝ} {α β : ℝ}
    (hA : A.PosDef) (hB : B.HasFullRowRank) (hC : C.HasFullRowRank)
    (hα : 0 < α) (hβ : 0 < β)
    (hassump :
      C.maxSingularValue ^ 2 / (α + β * (Cᵀ).minSingularValue ^ 2) +
        2 * (Bᵀ).maxSingularValue ^ 2 / hA.isHermitian.isSymm.minEigenvalue <
          4 * (α + β * (Bᵀ).minSingularValue ^ 2)) :
    spectralRadius ℂ ((blockTriangularIterMatrix A B C α β).map Complex.ofReal) < 1 := by
  have hsplit := isMatrixSplitting_unsymmThreeBlockSaddleMatrix hA B C hα hβ.le
  have hB_unit := isUnit_unsymmThreeBlockSaddleMatrix hA hB hC
  rw [blockTriangularIterMatrix_def,
    ← forall_tendsto_splittingStep_iterate_real_iff_spectralRadius_lt_one hsplit hB_unit,
    forall_tendsto_splittingStep_iterate_real_iff_forall_genEigenvalue_norm_lt_one hsplit hB_unit]
  exact genEigenvalue_norm_lt_one_blockTriangular hA hB hC hα hβ hassump

/-- **Global convergence of the block upper-triangular splitting iteration**: if `A` is symmetric
positive definite, `B` and `C` have full row rank on nonempty finite index types, `0 < α`, `0 < β`,
and `σ_max(C)^2 / (α + β σ_min(Cᵀ)^2) + 2 σ_max(Bᵀ)^2 / λ_min(A) < 4 (α + β σ_min(Bᵀ)^2)`, then for
every right-hand side `b` the unsymmetric 3×3 saddle-point system has a unique solution and the
iterates `(blockTriangularIterStep A B C α β b)^[k] x₀` converge to
`(unsymmThreeBlockSaddleMatrix A B C)⁻¹ *ᵥ b` for every initial guess `x₀`. -/
theorem tendsto_blockTriangularIterStep_iterate
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {C : Matrix l m ℝ} {α β : ℝ}
    (hA : A.PosDef) (hB : B.HasFullRowRank) (hC : C.HasFullRowRank)
    (hα : 0 < α) (hβ : 0 < β)
    (hassump :
      C.maxSingularValue ^ 2 / (α + β * (Cᵀ).minSingularValue ^ 2) +
        2 * (Bᵀ).maxSingularValue ^ 2 / hA.isHermitian.isSymm.minEigenvalue <
          4 * (α + β * (Bᵀ).minSingularValue ^ 2))
    (b x₀ : (n ⊕ m) ⊕ l → ℝ) :
    (∃! u : (n ⊕ m) ⊕ l → ℝ, unsymmThreeBlockSaddleMatrix A B C *ᵥ u = b) ∧
      Tendsto (fun k : ℕ ↦ (blockTriangularIterStep A B C α β b)^[k] x₀)
        atTop (nhds ((unsymmThreeBlockSaddleMatrix A B C)⁻¹ *ᵥ b)) := by
  refine ⟨existsUnique_unsymmThreeBlockSaddleMatrix_mulVec hA hB hC b, ?_⟩
  have hsplit := isMatrixSplitting_unsymmThreeBlockSaddleMatrix hA B C hα hβ.le
  have hB_unit := isUnit_unsymmThreeBlockSaddleMatrix hA hB hC
  have hrho := spectralRadius_blockTriangularIterMatrix_lt_one hA hB hC hα hβ hassump
  rw [blockTriangularIterMatrix_def] at hrho
  have hconv :=
    (forall_tendsto_splittingStep_iterate_real_iff_spectralRadius_lt_one hsplit hB_unit).mpr hrho
  have hfun : blockTriangularIterStep A B C α β b =
      splittingStep (blockTriangularPrecond A B C α β) (blockTriangularRem B C α β) b :=
    funext (blockTriangularIterStep_def A B C α β b)
  rw [hfun]
  exact hconv b x₀

/-! ### 3. Parameter-Selection Corollaries and Preconditioned Spectrum Disk Enclosure -/

/-- **Spectral-radius bound under quadratic parameter selection**: if `A` is positive definite, `B`
and `C` have full row rank on nonempty finite index types, `saddleParamAlphaTilde hA B C < α`, and
`α ≤ β`, then `spectralRadius ℂ ((blockTriangularIterMatrix A B C α β).map Complex.ofReal) < 1`. -/
theorem spectralRadius_lt_one_of_alphaTilde_lt
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {C : Matrix l m ℝ} {α β : ℝ}
    (hA : A.PosDef) (hB : B.HasFullRowRank) (hC : C.HasFullRowRank)
    (hα : saddleParamAlphaTilde hA B C < α) (hβ : α ≤ β) :
    spectralRadius ℂ ((blockTriangularIterMatrix A B C α β).map Complex.ofReal) < 1 := by
  obtain ⟨hα_pos, hβ_pos, _, _, hassump⟩ := saddle_convergence_bound_of_alphaTilde_lt hA B hC hα hβ
  exact spectralRadius_blockTriangularIterMatrix_lt_one hA hB hC hα_pos hβ_pos hassump

/-- **Global iterate convergence under quadratic parameter selection**: if `A` is positive
definite, `B` and `C` have full row rank on nonempty finite index types,
`saddleParamAlphaTilde hA B C < α`, and `α ≤ β`, then `saddleParamPoly hA B C α < 0` and
`(blockTriangularIterStep A B C α β b)^[k] x₀` converges to
`(unsymmThreeBlockSaddleMatrix A B C)⁻¹ *ᵥ b` for every `b` and `x₀`. -/
theorem tendsto_blockTriangularIterStep_of_alphaTilde_lt
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {C : Matrix l m ℝ} {α β : ℝ}
    (hA : A.PosDef) (hB : B.HasFullRowRank) (hC : C.HasFullRowRank)
    (hα : saddleParamAlphaTilde hA B C < α) (hβ : α ≤ β)
    (b x₀ : (n ⊕ m) ⊕ l → ℝ) :
    saddleParamPoly hA B C α < 0 ∧
      Tendsto (fun k : ℕ ↦ (blockTriangularIterStep A B C α β b)^[k] x₀)
        atTop (nhds ((unsymmThreeBlockSaddleMatrix A B C)⁻¹ *ᵥ b)) := by
  obtain ⟨hα_pos, hβ_pos, hpoly, _, hassump⟩ :=
    saddle_convergence_bound_of_alphaTilde_lt hA B hC hα hβ
  exact ⟨hpoly, (tendsto_blockTriangularIterStep_iterate hA hB hC hα_pos hβ_pos hassump b x₀).2⟩

/-- **Asymptotic convergence for large `α`**: for any fixed `β > 0`, there exists `α₀ > 0` such
that for all `α ≥ α₀`, `blockTriangularIterMatrix A B C α β` has spectral radius strictly less
than `1` and `blockTriangularIterStep A B C α β b` converges globally for every `b` and `x₀`. -/
theorem exists_alpha_tendsto_blockTriangularIterStep
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {C : Matrix l m ℝ}
    (hA : A.PosDef) (hB : B.HasFullRowRank) (hC : C.HasFullRowRank)
    {β : ℝ} (hβ : 0 < β) :
    ∃ α₀ > 0, ∀ α ≥ α₀,
      spectralRadius ℂ ((blockTriangularIterMatrix A B C α β).map Complex.ofReal) < 1 ∧
        ∀ b x₀ : (n ⊕ m) ⊕ l → ℝ,
          Tendsto (fun k : ℕ ↦ (blockTriangularIterStep A B C α β b)^[k] x₀)
            atTop (nhds ((unsymmThreeBlockSaddleMatrix A B C)⁻¹ *ᵥ b)) := by
  obtain ⟨α₀, hα₀_pos, hbound⟩ := exists_alpha_saddle_convergence_bound hA B C hβ
  refine ⟨α₀, hα₀_pos, fun α hα ↦ ?_⟩
  have hα_pos : 0 < α := hα₀_pos.trans_le hα
  have hassump := hbound α hα
  exact ⟨spectralRadius_blockTriangularIterMatrix_lt_one hA hB hC hα_pos hβ hassump,
    fun b x₀ ↦ (tendsto_blockTriangularIterStep_iterate hA hB hC hα_pos hβ hassump b x₀).2⟩

/-- **Asymptotic convergence for large `β`**: for any fixed `α > 0`, there exists `β₀ > 0` such
that for all `β ≥ β₀`, `blockTriangularIterMatrix A B C α β` has spectral radius strictly less
than `1` and `blockTriangularIterStep A B C α β b` converges globally for every `b` and `x₀`. -/
theorem exists_beta_tendsto_blockTriangularIterStep
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {C : Matrix l m ℝ}
    (hA : A.PosDef) (hB : B.HasFullRowRank) (hC : C.HasFullRowRank)
    {α : ℝ} (hα : 0 < α) :
    ∃ β₀ > 0, ∀ β ≥ β₀,
      spectralRadius ℂ ((blockTriangularIterMatrix A B C α β).map Complex.ofReal) < 1 ∧
        ∀ b x₀ : (n ⊕ m) ⊕ l → ℝ,
          Tendsto (fun k : ℕ ↦ (blockTriangularIterStep A B C α β b)^[k] x₀)
            atTop (nhds ((unsymmThreeBlockSaddleMatrix A B C)⁻¹ *ᵥ b)) := by
  obtain ⟨β₀, hβ₀_pos, hbound⟩ := exists_beta_saddle_convergence_bound hA hB C hα
  refine ⟨β₀, hβ₀_pos, fun β hβ ↦ ?_⟩
  have hβ_pos : 0 < β := hβ₀_pos.trans_le hβ
  have hassump := hbound β hβ
  exact ⟨spectralRadius_blockTriangularIterMatrix_lt_one hA hB hC hα hβ_pos hassump,
    fun b x₀ ↦ (tendsto_blockTriangularIterStep_iterate hA hB hC hα hβ_pos hassump b x₀).2⟩

/-- **Preconditioned spectrum disk `(1, 1)` enclosure**: under the hypotheses of the convergence
theorem, every complex eigenvalue `μ` of
`(blockTriangularPrecond A B C α β)⁻¹ * unsymmThreeBlockSaddleMatrix A B C` lies strictly inside
the open disk centered at `1` of radius `1`, i.e., `‖μ - 1‖ < 1`, and hence satisfies `0 < μ.re`. -/
theorem norm_sub_one_lt_one_of_mem_spectrum_preconditioned
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {C : Matrix l m ℝ} {α β : ℝ}
    (hA : A.PosDef) (hB : B.HasFullRowRank) (hC : C.HasFullRowRank)
    (hα : 0 < α) (hβ : 0 < β)
    (hassump :
      C.maxSingularValue ^ 2 / (α + β * (Cᵀ).minSingularValue ^ 2) +
        2 * (Bᵀ).maxSingularValue ^ 2 / hA.isHermitian.isSymm.minEigenvalue <
          4 * (α + β * (Bᵀ).minSingularValue ^ 2))
    {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ
      (((blockTriangularPrecond A B C α β)⁻¹ * unsymmThreeBlockSaddleMatrix A B C).map
        Complex.ofReal)) :
    ‖μ - 1‖ < 1 ∧ 0 < μ.re := by
  rw [← one_sub_blockTriangularIterMatrix hA B C hα hβ.le] at hμ
  obtain ⟨v, hv, hMv⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  have hmap :
      ((1 - blockTriangularIterMatrix A B C α β).map Complex.ofReal) =
        1 - (blockTriangularIterMatrix A B C α β).map Complex.ofReal := by
    change Complex.ofRealHom.mapMatrix (1 - blockTriangularIterMatrix A B C α β) = _
    rw [map_sub, map_one]
    rfl
  rw [hmap, sub_mulVec, one_mulVec] at hMv
  have hGv :
      ((blockTriangularIterMatrix A B C α β).map Complex.ofReal) *ᵥ v = (1 - μ) • v := by
    rw [sub_smul, one_smul, ← hMv, sub_sub_cancel]
  have hrho := spectralRadius_blockTriangularIterMatrix_lt_one hA hB hC hα hβ hassump
  have hnorm1 : ‖1 - μ‖ < 1 :=
    spectralRadius_lt_one_iff_forall_eigenvalue_norm_lt_one.mp hrho (1 - μ) v hv hGv
  have hnorm : ‖μ - 1‖ < 1 := by rwa [norm_sub_rev]
  have hre_abs : |(μ - 1).re| < 1 := (Complex.abs_re_le_norm (μ - 1)).trans_lt hnorm
  have hre_pos : 0 < μ.re := by
    have hlo := (abs_lt.mp hre_abs).1
    simp only [Complex.sub_re, Complex.one_re] at hlo
    linarith
  exact ⟨hnorm, hre_pos⟩

/-- Specialization of `Papers.arxiv_2201_11282.norm_sub_one_lt_one_of_mem_spectrum_preconditioned`
under the explicit quadratic parameter rule `saddleParamAlphaTilde hA B C < α` and `α ≤ β`. -/
theorem norm_sub_one_lt_one_of_mem_spectrum_preconditioned_of_alphaTilde_lt
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {C : Matrix l m ℝ} {α β : ℝ}
    (hA : A.PosDef) (hB : B.HasFullRowRank) (hC : C.HasFullRowRank)
    (hα : saddleParamAlphaTilde hA B C < α) (hβ : α ≤ β)
    {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ
      (((blockTriangularPrecond A B C α β)⁻¹ * unsymmThreeBlockSaddleMatrix A B C).map
        Complex.ofReal)) :
    ‖μ - 1‖ < 1 ∧ 0 < μ.re := by
  obtain ⟨hα_pos, hβ_pos, _, _, hassump⟩ := saddle_convergence_bound_of_alphaTilde_lt hA B hC hα hβ
  exact norm_sub_one_lt_one_of_mem_spectrum_preconditioned hA hB hC hα_pos hβ_pos hassump hμ

end MainTheorem

end ConvergenceAnalysis

/-! ### 4. Algorithm 1: Three-Step SPD Back-Substitution Solver -/

section ThreeStepSolver

variable {n m l : Type*}

/-- All three linear subsystem coefficient matrices in
`Papers.arxiv_2201_11282.blockTriangularSolve` — `α • 1 + β • (C * Cᵀ)`, `α • 1 + β • (B * Bᵀ)`,
and `A` — are symmetric positive definite whenever `A` is positive definite, `0 < α`, and `0 ≤ β`.
-/
theorem posDef_blockTriangularSolve_subsystems
    [Fintype n] [Fintype m] [Finite l] [DecidableEq m] [DecidableEq l]
    {A : Matrix n n ℝ} (hA : A.PosDef) (B : Matrix m n ℝ) (C : Matrix l m ℝ)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) :
    (α • (1 : Matrix l l ℝ) + β • (C * Cᵀ)).PosDef ∧
      (α • (1 : Matrix m m ℝ) + β • (B * Bᵀ)).PosDef ∧
      A.PosDef :=
  ⟨posDef_shiftedOuterGram hα hβ C, posDef_shiftedOuterGram hα hβ B, hA⟩

section SolverDefinitionsAndEquiv

variable [Fintype n] [Fintype m] [Fintype l]
  [DecidableEq n] [DecidableEq m] [DecidableEq l]

/-- Three-step SPD back-substitution solver computing `(v₁; v₂; v₃) = P⁻¹ (w₁; w₂; w₃)` via
1. `v₃ = (α I + β C Cᵀ)⁻¹ w₃`,
2. `v₂ = (α I + β B Bᵀ)⁻¹ (w₂ + Cᵀ v₃)`,
3. `v₁ = A⁻¹ (w₁ - Bᵀ v₂)`. -/
noncomputable def blockTriangularSolve (A : Matrix n n ℝ) (B : Matrix m n ℝ) (C : Matrix l m ℝ)
    (α β : ℝ) (w₁ : n → ℝ) (w₂ : m → ℝ) (w₃ : l → ℝ) : (n ⊕ m) ⊕ l → ℝ :=
  let v₃ := (α • (1 : Matrix l l ℝ) + β • (C * Cᵀ))⁻¹ *ᵥ w₃
  let v₂ := (α • (1 : Matrix m m ℝ) + β • (B * Bᵀ))⁻¹ *ᵥ (w₂ + Cᵀ *ᵥ v₃)
  let v₁ := A⁻¹ *ᵥ (w₁ - Bᵀ *ᵥ v₂)
  vec3 v₁ v₂ v₃

/-- Definitional unfolding of `Papers.arxiv_2201_11282.blockTriangularSolve`. -/
theorem blockTriangularSolve_def (A : Matrix n n ℝ) (B : Matrix m n ℝ) (C : Matrix l m ℝ)
    (α β : ℝ) (w₁ : n → ℝ) (w₂ : m → ℝ) (w₃ : l → ℝ) :
    blockTriangularSolve A B C α β w₁ w₂ w₃ =
      let v₃ := (α • (1 : Matrix l l ℝ) + β • (C * Cᵀ))⁻¹ *ᵥ w₃
      let v₂ := (α • (1 : Matrix m m ℝ) + β • (B * Bᵀ))⁻¹ *ᵥ (w₂ + Cᵀ *ᵥ v₃)
      let v₁ := A⁻¹ *ᵥ (w₁ - Bᵀ *ᵥ v₂)
      vec3 v₁ v₂ v₃ := by
  rfl

/-- Evaluating `Papers.arxiv_2201_11282.blockTriangularSolve` on zero right-hand side blocks
yields `0`. -/
@[simp, grind =]
theorem blockTriangularSolve_zero (A : Matrix n n ℝ) (B : Matrix m n ℝ) (C : Matrix l m ℝ)
    (α β : ℝ) :
    blockTriangularSolve A B C α β 0 0 0 = 0 := by
  rw [blockTriangularSolve_def]
  simp only [mulVec_zero, add_zero, sub_zero, vec3_zero]

/-- Applying `Papers.arxiv_2201_11282.blockTriangularPrecond A B C α β` to
`Papers.arxiv_2201_11282.blockTriangularSolve A B C α β w₁ w₂ w₃` recovers `vec3 w₁ w₂ w₃`
whenever `A` is positive definite, `0 < α`, and `0 ≤ β`. -/
theorem blockTriangularPrecond_mulVec_blockTriangularSolve
    {A : Matrix n n ℝ} (hA : A.PosDef) (B : Matrix m n ℝ) (C : Matrix l m ℝ)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (w₁ : n → ℝ) (w₂ : m → ℝ) (w₃ : l → ℝ) :
    blockTriangularPrecond A B C α β *ᵥ blockTriangularSolve A B C α β w₁ w₂ w₃ =
      vec3 w₁ w₂ w₃ := by
  have hA_det : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA.isUnit
  have hMB_det : IsUnit (α • (1 : Matrix m m ℝ) + β • (B * Bᵀ)).det :=
    (α • (1 : Matrix m m ℝ) + β • (B * Bᵀ)).isUnit_iff_isUnit_det.mp
      (posDef_shiftedOuterGram hα hβ B).isUnit
  have hMC_det : IsUnit (α • (1 : Matrix l l ℝ) + β • (C * Cᵀ)).det :=
    (α • (1 : Matrix l l ℝ) + β • (C * Cᵀ)).isUnit_iff_isUnit_det.mp
      (posDef_shiftedOuterGram hα hβ C).isUnit
  rw [blockTriangularSolve_def]
  dsimp only
  rw [blockTriangularPrecond_mulVec_vec3, mulVec_mulVec, mul_nonsing_inv A hA_det, one_mulVec,
    sub_add_cancel, mulVec_mulVec, mul_nonsing_inv _ hMB_det, one_mulVec, add_sub_cancel_right,
    mulVec_mulVec, mul_nonsing_inv _ hMC_det, one_mulVec]

/-- `Papers.arxiv_2201_11282.blockTriangularSolve A B C α β w₁ w₂ w₃` equals
`(blockTriangularPrecond A B C α β)⁻¹ *ᵥ vec3 w₁ w₂ w₃` whenever `A` is positive definite, `0 < α`,
and `0 ≤ β`. -/
theorem blockTriangularSolve_eq_inv_mulVec
    {A : Matrix n n ℝ} (hA : A.PosDef) (B : Matrix m n ℝ) (C : Matrix l m ℝ)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (w₁ : n → ℝ) (w₂ : m → ℝ) (w₃ : l → ℝ) :
    blockTriangularSolve A B C α β w₁ w₂ w₃ =
      (blockTriangularPrecond A B C α β)⁻¹ *ᵥ vec3 w₁ w₂ w₃ := by
  have hP_det : IsUnit (blockTriangularPrecond A B C α β).det :=
    (blockTriangularPrecond A B C α β).isUnit_iff_isUnit_det.mp
      (isUnit_blockTriangularPrecond hA B C hα hβ)
  rw [← blockTriangularPrecond_mulVec_blockTriangularSolve hA B C hα hβ w₁ w₂ w₃,
    mulVec_mulVec, nonsing_inv_mul _ hP_det, one_mulVec]

/-- Three-equation back-substitution characterization of
`Papers.arxiv_2201_11282.blockTriangularSolve`: `vec3 v₁ v₂ v₃ = blockTriangularSolve A B C α β w₁
w₂ w₃` holds if and only if `(α • 1 + β • (C * Cᵀ)) *ᵥ v₃ = w₃`, `(α • 1 + β • (B * Bᵀ)) *ᵥ v₂ = w₂
+ Cᵀ *ᵥ v₃`, and `A *ᵥ v₁ = w₁ - Bᵀ *ᵥ v₂`. -/
theorem eq_blockTriangularSolve_iff
    {A : Matrix n n ℝ} (hA : A.PosDef) (B : Matrix m n ℝ) (C : Matrix l m ℝ)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    {v₁ w₁ : n → ℝ} {v₂ w₂ : m → ℝ} {v₃ w₃ : l → ℝ} :
    vec3 v₁ v₂ v₃ = blockTriangularSolve A B C α β w₁ w₂ w₃ ↔
      (α • 1 + β • (C * Cᵀ)) *ᵥ v₃ = w₃ ∧
        (α • 1 + β • (B * Bᵀ)) *ᵥ v₂ = w₂ + Cᵀ *ᵥ v₃ ∧
        A *ᵥ v₁ = w₁ - Bᵀ *ᵥ v₂ := by
  have hP_det : IsUnit (blockTriangularPrecond A B C α β).det :=
    (blockTriangularPrecond A B C α β).isUnit_iff_isUnit_det.mp
      (isUnit_blockTriangularPrecond hA B C hα hβ)
  have heq :
      vec3 v₁ v₂ v₃ = blockTriangularSolve A B C α β w₁ w₂ w₃ ↔
        blockTriangularPrecond A B C α β *ᵥ vec3 v₁ v₂ v₃ = vec3 w₁ w₂ w₃ := by
    refine ⟨fun h ↦ by rw [h, blockTriangularPrecond_mulVec_blockTriangularSolve hA B C hα hβ],
      fun h ↦ ?_⟩
    rw [blockTriangularSolve_eq_inv_mulVec hA B C hα hβ, ← h, mulVec_mulVec,
      nonsing_inv_mul _ hP_det, one_mulVec]
  rw [heq, blockTriangularPrecond_mulVec_vec3, vec3_ext_iff, sub_eq_iff_eq_add,
    ← eq_sub_iff_add_eq]
  tauto

end SolverDefinitionsAndEquiv

end ThreeStepSolver

/-! ### 5. Rectangular Non-Vacuity Witness -/

section ConvergentWitness

/-- Non-degenerate rectangular `Fin 2` / `Fin 1` / `Fin 1` witness (`n = 2 > m = l = 1`)
instantiating `Papers.arxiv_2201_11282.spectralRadius_lt_one_of_alphaTilde_lt`,
`Papers.arxiv_2201_11282.tendsto_blockTriangularIterStep_of_alphaTilde_lt`,
`Papers.arxiv_2201_11282.norm_sub_one_lt_one_of_mem_spectrum_preconditioned_of_alphaTilde_lt`, and
`Papers.arxiv_2201_11282.blockTriangularSolve_eq_inv_mulVec`. -/
theorem exists_blockTriangularIter_convergent_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 1) (Fin 2) ℝ)
      (C : Matrix (Fin 1) (Fin 1) ℝ) (α β : ℝ),
      A.PosDef ∧ B.HasFullRowRank ∧ C.HasFullRowRank ∧ 0 < α ∧ 0 < β ∧
        spectralRadius ℂ ((blockTriangularIterMatrix A B C α β).map Complex.ofReal) < 1 ∧
        (∀ b x₀ : (Fin 2 ⊕ Fin 1) ⊕ Fin 1 → ℝ,
          Tendsto (fun k : ℕ ↦ (blockTriangularIterStep A B C α β b)^[k] x₀)
            atTop (nhds ((unsymmThreeBlockSaddleMatrix A B C)⁻¹ *ᵥ b))) ∧
        (∀ μ ∈ spectrum ℂ
          (((blockTriangularPrecond A B C α β)⁻¹ * unsymmThreeBlockSaddleMatrix A B C).map
            Complex.ofReal),
          ‖μ - 1‖ < 1 ∧ 0 < μ.re) ∧
        (∀ (w₁ : Fin 2 → ℝ) (w₂ : Fin 1 → ℝ) (w₃ : Fin 1 → ℝ),
          blockTriangularSolve A B C α β w₁ w₂ w₃ =
            (blockTriangularPrecond A B C α β)⁻¹ *ᵥ vec3 w₁ w₂ w₃) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let B : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  let C : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hA : A.PosDef := PosDef.one
  have hB : B.HasFullRowRank := hasFullRowRank_iff_surjective_mulVec.mpr fun y ↦ ⟨![y 0, 0], by
    ext i; fin_cases i
    simp only [B, mulVec, dotProduct, Fin.sum_univ_two, of_apply, Fin.isValue, ↓reduceIte,
      one_ne_zero, cons_val_zero, cons_val_one, one_mul, mul_zero, add_zero]
    rfl⟩
  have hC : C.HasFullRowRank := hasFullRowRank_iff_surjective_mulVec.mpr fun z ↦ ⟨z, one_mulVec z⟩
  let α : ℝ := saddleParamAlphaTilde hA B C + 1
  have hα_gt : saddleParamAlphaTilde hA B C < α := by dsimp only [α]; linarith
  obtain ⟨hα_pos, _, _, _, _⟩ := saddle_convergence_bound_of_alphaTilde_lt hA B hC hα_gt le_rfl
  exact ⟨A, B, C, α, α, hA, hB, hC, hα_pos, hα_pos,
    spectralRadius_lt_one_of_alphaTilde_lt hA hB hC hα_gt le_rfl,
    fun b x₀ ↦ (tendsto_blockTriangularIterStep_of_alphaTilde_lt hA hB hC hα_gt le_rfl b x₀).2,
    fun _ hμ ↦
      norm_sub_one_lt_one_of_mem_spectrum_preconditioned_of_alphaTilde_lt hA hB hC hα_gt le_rfl hμ,
    blockTriangularSolve_eq_inv_mulVec hA B C hα_pos hα_pos.le⟩

end ConvergentWitness

end Papers.arxiv_2201_11282

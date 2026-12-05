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

public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix

import PaperLib.NumericalAnalysis.SaddlePoint.Spectral
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Three-by-Three Block Saddle-Point Systems, Sign Equivalence, and Comparison Preconditioners

Formalizes under standard Lean axioms Section 1 (and the rank-deficiency remark in Section 3,
Example 3) of Hamed Aslani and Davod Khojasteh Salkuyeh, *A block triangular preconditioner for a
class of three-by-three block saddle point problems* (`arXiv:2201.11282v1`):

1. **3×3 block saddle-point systems**: `Papers.arxiv_2201_11282.threeBlockSaddleMatrix`
   ($\mathcal{A}$ in `(1)`), `Papers.arxiv_2201_11282.unsymmThreeBlockSaddleMatrix` ($\mathcal{B}$
   in `(2)`), and `Papers.arxiv_2201_11282.saddleSignFlip` ($\mathrm{diag}(I, -I, I)$),
   establishing linear-system equivalence, the two $2 \times 2$ block saddle partitionings `(3)` and
   `(4)`, row-rank dimension bound $n \ge m \ge l$, nonsingularity, and unique solvability.
2. **Semipositive-real quadratic form and spectral stability of $\mathcal{B}$**: block cancellation
   $v^T \mathcal{B} v = x^T A x$ for $v = (x; y; z)$, nonnegativity for positive-semidefinite $A$,
   strict positivity $v^T \mathcal{B} v > 0 \iff x \ne 0$ for positive-definite $A$, positive
   semistability ($\mathrm{Re}(\mu) \ge 0$), and strict positive stability ($\mathrm{Re}(\mu) > 0$).
3. **Comparison preconditioners and spectra**: `Papers.arxiv_2201_11282.blockDiagPrecond1`
   ($\mathcal{P}_{D1}$), `Papers.arxiv_2201_11282.blockDiagPrecond2` ($\mathcal{P}_{D2}$), and
   Xie–Li preconditioners `Papers.arxiv_2201_11282.xieLiPrecond1`,
   `Papers.arxiv_2201_11282.xieLiPrecond2`, `Papers.arxiv_2201_11282.xieLiPrecond3`
   ($\mathcal{P}_1, \mathcal{P}_2, \mathcal{P}_3$), their invertibility, exact complex spectra of
   $\mathcal{P}_k^{-1} \mathcal{A}$, and singularity when $C$ lacks full row rank.

## Main declarations

- Saddle-point systems: `Papers.arxiv_2201_11282.threeBlockSaddleMatrix`,
  `Papers.arxiv_2201_11282.threeBlockSaddleMatrix_def`,
  `Papers.arxiv_2201_11282.threeBlockSaddleMatrix_mulVec_vec3`,
  `Papers.arxiv_2201_11282.isSymm_threeBlockSaddleMatrix`,
  `Papers.arxiv_2201_11282.threeBlockSaddleMatrix_eq_part1`,
  `Papers.arxiv_2201_11282.threeBlockSaddleMatrix_reindex_part2`,
  `Papers.arxiv_2201_11282.threeBlockSaddleMatrix_eq_symmDoubleSaddleMatrix`,
  `Papers.arxiv_2201_11282.unsymmThreeBlockSaddleMatrix`,
  `Papers.arxiv_2201_11282.unsymmThreeBlockSaddleMatrix_def`,
  `Papers.arxiv_2201_11282.unsymmThreeBlockSaddleMatrix_mulVec_vec3`,
  `Papers.arxiv_2201_11282.unsymmThreeBlockSaddleMatrix_eq_doubleSaddleMatrix`,
  `Papers.arxiv_2201_11282.saddleSignFlip`, `Papers.arxiv_2201_11282.saddleSignFlip_def`,
  `Papers.arxiv_2201_11282.saddleSignFlip_mul_self`,
  `Papers.arxiv_2201_11282.isUnit_saddleSignFlip`,
  `Papers.arxiv_2201_11282.saddleSignFlip_mulVec_vec3`,
  `Papers.arxiv_2201_11282.unsymmThreeBlockSaddleMatrix_eq_saddleSignFlip_mul`,
  `Papers.arxiv_2201_11282.threeBlockSaddleMatrix_eq_saddleSignFlip_mul`,
  `Papers.arxiv_2201_11282.threeBlockSaddleMatrix_mulVec_eq_iff`,
  `Papers.arxiv_2201_11282.card_le_of_hasFullRowRank`,
  `Papers.arxiv_2201_11282.isUnit_unsymmThreeBlockSaddleMatrix`,
  `Papers.arxiv_2201_11282.existsUnique_unsymmThreeBlockSaddleMatrix_mulVec`,
  `Papers.arxiv_2201_11282.isUnit_threeBlockSaddleMatrix`,
  `Papers.arxiv_2201_11282.existsUnique_threeBlockSaddleMatrix_mulVec`.
- Quadratic form & stability:
  `Papers.arxiv_2201_11282.vec3_dotProduct_unsymmThreeBlockSaddleMatrix_mulVec`,
  `Papers.arxiv_2201_11282.dotProduct_unsymmThreeBlockSaddleMatrix_mulVec_nonneg`,
  `Papers.arxiv_2201_11282.dotProduct_unsymmThreeBlockSaddleMatrix_mulVec_nonneg_of_posDef`,
  `Papers.arxiv_2201_11282.vec3_dotProduct_unsymmThreeBlockSaddleMatrix_mulVec_pos_iff`,
  `Papers.arxiv_2201_11282.exists_unsymmThreeBlockSaddleMatrix_quadForm_eq_zero`,
  `Papers.arxiv_2201_11282.re_nonneg_of_mem_spectrum_unsymmThreeBlockSaddleMatrix`,
  `Papers.arxiv_2201_11282.re_pos_of_mem_spectrum_unsymmThreeBlockSaddleMatrix`.
- Preconditioners, spectra & rank deficiency: `Papers.arxiv_2201_11282.posDef_saddleShiftedGram`,
  `Papers.arxiv_2201_11282.blockDiagPrecond1`, `Papers.arxiv_2201_11282.blockDiagPrecond1_def`,
  `Papers.arxiv_2201_11282.posDef_blockDiagPrecond1`,
  `Papers.arxiv_2201_11282.isUnit_blockDiagPrecond1`,
  `Papers.arxiv_2201_11282.blockDiagPrecond2`, `Papers.arxiv_2201_11282.blockDiagPrecond2_def`,
  `Papers.arxiv_2201_11282.posDef_blockDiagPrecond2`,
  `Papers.arxiv_2201_11282.isUnit_blockDiagPrecond2`, `Papers.arxiv_2201_11282.xieLiPrecond1`,
  `Papers.arxiv_2201_11282.xieLiPrecond1_def`, `Papers.arxiv_2201_11282.isUnit_xieLiPrecond1`,
  `Papers.arxiv_2201_11282.xieLiPrecond2`, `Papers.arxiv_2201_11282.xieLiPrecond2_def`,
  `Papers.arxiv_2201_11282.isUnit_xieLiPrecond2`, `Papers.arxiv_2201_11282.xieLiPrecond3`,
  `Papers.arxiv_2201_11282.xieLiPrecond3_def`, `Papers.arxiv_2201_11282.isUnit_xieLiPrecond3`,
  `Papers.arxiv_2201_11282.spectrum_xieLiPrecond1_inv_mul`,
  `Papers.arxiv_2201_11282.spectrum_xieLiPrecond2_inv_mul`,
  `Papers.arxiv_2201_11282.spectrum_xieLiPrecond3_inv_mul_subset`,
  `Papers.arxiv_2201_11282.one_mem_spectrum_xieLiPrecond3_inv_mul`,
  `Papers.arxiv_2201_11282.neg_half_mem_spectrum_xieLiPrecond3_inv_mul`,
  `Papers.arxiv_2201_11282.half_mem_spectrum_xieLiPrecond3_inv_mul_iff`,
  `Papers.arxiv_2201_11282.spectrum_xieLiPrecond3_inv_mul_eq_of_card_eq`,
  `Papers.arxiv_2201_11282.spectrum_xieLiPrecond3_inv_mul_eq_of_card_lt`,
  `Papers.arxiv_2201_11282.exists_xieLiPrecond2_xieLiPrecond3_swapped_eigenvalues`,
  `Papers.arxiv_2201_11282.posSemidef_schurComplement2`,
  `Papers.arxiv_2201_11282.not_isUnit_schurComplement2_of_not_hasFullRowRank`,
  `Papers.arxiv_2201_11282.not_isUnit_blockDiagPrecond2_of_not_hasFullRowRank`,
  `Papers.arxiv_2201_11282.not_isUnit_xieLiPrecond1_of_not_hasFullRowRank`,
  `Papers.arxiv_2201_11282.schurComplement2_posSemidef_and_singular_of_not_hasFullRowRank`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2201.11282v1`):
- Section 1, –, – (lines 67–130):
  `Papers.arxiv_2201_11282.threeBlockSaddleMatrix`,
  `Papers.arxiv_2201_11282.threeBlockSaddleMatrix_eq_part1`,
  `Papers.arxiv_2201_11282.threeBlockSaddleMatrix_reindex_part2`,
  `Papers.arxiv_2201_11282.unsymmThreeBlockSaddleMatrix`,
  `Papers.arxiv_2201_11282.saddleSignFlip`,
  `Papers.arxiv_2201_11282.threeBlockSaddleMatrix_mulVec_eq_iff`,
  `Papers.arxiv_2201_11282.card_le_of_hasFullRowRank`,
  `Papers.arxiv_2201_11282.isUnit_threeBlockSaddleMatrix`,
  `Papers.arxiv_2201_11282.existsUnique_threeBlockSaddleMatrix_mulVec`,
  `Papers.arxiv_2201_11282.isUnit_unsymmThreeBlockSaddleMatrix`,
  `Papers.arxiv_2201_11282.existsUnique_unsymmThreeBlockSaddleMatrix_mulVec`.
- Section 1, Properties 1–2 (lines 102–106):
  `Papers.arxiv_2201_11282.vec3_dotProduct_unsymmThreeBlockSaddleMatrix_mulVec`,
  `Papers.arxiv_2201_11282.dotProduct_unsymmThreeBlockSaddleMatrix_mulVec_nonneg`,
  `Papers.arxiv_2201_11282.vec3_dotProduct_unsymmThreeBlockSaddleMatrix_mulVec_pos_iff`,
  `Papers.arxiv_2201_11282.exists_unsymmThreeBlockSaddleMatrix_quadForm_eq_zero`,
  `Papers.arxiv_2201_11282.re_nonneg_of_mem_spectrum_unsymmThreeBlockSaddleMatrix`,
  `Papers.arxiv_2201_11282.re_pos_of_mem_spectrum_unsymmThreeBlockSaddleMatrix`.
- Section 1, , , Xie–Li preconditioners (lines 132–165):
  `Papers.arxiv_2201_11282.blockDiagPrecond1`, `Papers.arxiv_2201_11282.blockDiagPrecond2`,
  `Papers.arxiv_2201_11282.xieLiPrecond1`, `Papers.arxiv_2201_11282.xieLiPrecond2`,
  `Papers.arxiv_2201_11282.xieLiPrecond3`,
  `Papers.arxiv_2201_11282.spectrum_xieLiPrecond1_inv_mul`,
  `Papers.arxiv_2201_11282.spectrum_xieLiPrecond2_inv_mul`,
  `Papers.arxiv_2201_11282.spectrum_xieLiPrecond3_inv_mul_subset`,
  `Papers.arxiv_2201_11282.half_mem_spectrum_xieLiPrecond3_inv_mul_iff`,
  `Papers.arxiv_2201_11282.exists_xieLiPrecond2_xieLiPrecond3_swapped_eigenvalues`.
- Section 3,  (line 532): `Papers.arxiv_2201_11282.posSemidef_schurComplement2`,
  `Papers.arxiv_2201_11282.not_isUnit_schurComplement2_of_not_hasFullRowRank`,
  `Papers.arxiv_2201_11282.not_isUnit_blockDiagPrecond2_of_not_hasFullRowRank`,
  `Papers.arxiv_2201_11282.not_isUnit_xieLiPrecond1_of_not_hasFullRowRank`,
  `Papers.arxiv_2201_11282.schurComplement2_posSemidef_and_singular_of_not_hasFullRowRank`.

## Formalization Notes

Two statement discrepancies in Section 1 of `arXiv:2201.11282v1` are recorded and repaired:

1. **Semipositive-real inequality in Section 1, Property 1 (line 103)**: The text glosses
   "$\mathcal{B}$ is semipositive real" as "$v^T \mathcal{B} v > 0$, for all $v \in \mathbb{R}^n$".
   Since $v^T \mathcal{B} v = x^T A x$ for $v = (x; y; z)$, any nonzero vector with $x = 0$
   (witnessed on `Fin 1` in
   `Papers.arxiv_2201_11282.exists_unsymmThreeBlockSaddleMatrix_quadForm_eq_zero`) yields $v^T
   \mathcal{B} v = 0$; the repaired theorems prove $v^T \mathcal{B} v \ge 0$ for all $v$ and $v^T
   \mathcal{B} v > 0 \iff x \ne 0$ when $A$ is positive definite.
2. **Transposed eigenvalue sets for $\mathcal{P}_2^{-1} \mathcal{A}$ and $\mathcal{P}_3^{-1}
   \mathcal{A}$ in Section 1 (line 165)**: The text states that $\mathcal{P}_1^{-1} \mathcal{A}$,
   $\mathcal{P}_2^{-1} \mathcal{A}$, and $\mathcal{P}_3^{-1} \mathcal{A}$ have eigenvalues $\{1\}$,
   $\{\pm \tfrac{1}{2}, 1\}$, and $\{\pm 1\}$. The spectra of $\mathcal{P}_2^{-1} \mathcal{A}$ and
   $\mathcal{P}_3^{-1} \mathcal{A}$ are transposed: $\sigma(\mathcal{P}_2^{-1} \mathcal{A}) = \{1,
   -1\}$ (`Papers.arxiv_2201_11282.spectrum_xieLiPrecond2_inv_mul`), while
   $\sigma(\mathcal{P}_3^{-1} \mathcal{A}) \subseteq \{1, \tfrac{1}{2}, -\tfrac{1}{2}\}$ with $1$
   and $-\tfrac{1}{2}$ always present and $\tfrac{1}{2}$ present iff $l < m$ (witnessed on `Fin 1`
   in `Papers.arxiv_2201_11282.exists_xieLiPrecond2_xieLiPrecond3_swapped_eigenvalues`).
-/

public section

namespace Papers.arxiv_2201_11282

open Matrix

/-! ### 1. 3×3 Block Saddle-Point Matrices and Sign Equivalence -/

section SaddleDefinitions
variable {n m l R : Type*}

/-- Symmetric 3×3 block saddle-point matrix `[[A, Bᵀ, 0], [B, 0, Cᵀ], [0, C, 0]]`
($\mathcal{A}$). -/
def threeBlockSaddleMatrix [Zero R] (A : Matrix n n R) (B : Matrix m n R) (C : Matrix l m R) :
    Matrix ((n ⊕ m) ⊕ l) ((n ⊕ m) ⊕ l) R := fromBlocks3 A Bᵀ 0 B 0 Cᵀ 0 C 0

/-- Definitional unfolding of `Papers.arxiv_2201_11282.threeBlockSaddleMatrix`. -/
theorem threeBlockSaddleMatrix_def [Zero R] (A : Matrix n n R) (B : Matrix m n R)
    (C : Matrix l m R) : threeBlockSaddleMatrix A B C = fromBlocks3 A Bᵀ 0 B 0 Cᵀ 0 C 0 := by rfl

/-- Block matrix-vector product of `Papers.arxiv_2201_11282.threeBlockSaddleMatrix` with
`Matrix.vec3 x y z`. -/
@[simp, grind =]
theorem threeBlockSaddleMatrix_mulVec_vec3 [Fintype n] [Fintype m] [Fintype l]
    [NonUnitalNonAssocSemiring R] (A : Matrix n n R) (B : Matrix m n R) (C : Matrix l m R)
    (x : n → R) (y : m → R) (z : l → R) :
    threeBlockSaddleMatrix A B C *ᵥ vec3 x y z =
      vec3 (A *ᵥ x + Bᵀ *ᵥ y) (B *ᵥ x + Cᵀ *ᵥ z) (C *ᵥ y) := by
  rw [threeBlockSaddleMatrix_def, fromBlocks3_mulVec_vec3]
  simp only [zero_mulVec, add_zero, zero_add]

/-- If `A` is symmetric, then `Papers.arxiv_2201_11282.threeBlockSaddleMatrix A B C` is symmetric.
-/
theorem isSymm_threeBlockSaddleMatrix [Zero R] {A : Matrix n n R} (hA : A.IsSymm)
    (B : Matrix m n R) (C : Matrix l m R) : (threeBlockSaddleMatrix A B C).IsSymm := by
  simp only [IsSymm, threeBlockSaddleMatrix_def, fromBlocks3_transpose, hA.eq,
    transpose_zero, transpose_transpose]

/-- First `2 × 2` block saddle-point partitioning of
`Papers.arxiv_2201_11282.threeBlockSaddleMatrix`, grouping the leading `(n ⊕ m) × (n ⊕ m)`
submatrix `[[A, Bᵀ], [B, 0]]` against `l`. -/
theorem threeBlockSaddleMatrix_eq_part1 [Zero R] (A : Matrix n n R) (B : Matrix m n R)
    (C : Matrix l m R) :
    threeBlockSaddleMatrix A B C =
      fromBlocks (fromBlocks A Bᵀ B 0) (fromRows 0 Cᵀ) (fromCols 0 C) 0 := by
  rw [threeBlockSaddleMatrix_def, fromBlocks3_def]

/-- Second `2 × 2` block saddle-point partitioning of
`Papers.arxiv_2201_11282.threeBlockSaddleMatrix` along `Equiv.sumAssoc n m l`, grouping `A`
against the trailing `(m ⊕ l) × (m ⊕ l)` submatrix `[[0, Cᵀ], [C, 0]]`. -/
theorem threeBlockSaddleMatrix_reindex_part2 [Zero R] (A : Matrix n n R) (B : Matrix m n R)
    (C : Matrix l m R) :
    (threeBlockSaddleMatrix A B C).reindex (Equiv.sumAssoc n m l) (Equiv.sumAssoc n m l) =
      fromBlocks A (fromCols Bᵀ 0) (fromRows B 0) (fromBlocks 0 Cᵀ C 0) := by
  rw [threeBlockSaddleMatrix_def, fromBlocks3_def]
  ext (i | (j | k)) (i' | (j' | k')) <;> rfl

/-- `Papers.arxiv_2201_11282.threeBlockSaddleMatrix A B C` equals
`Matrix.symmDoubleSaddleMatrix A B (-C)`. -/
theorem threeBlockSaddleMatrix_eq_symmDoubleSaddleMatrix [Zero R] [InvolutiveNeg R]
    (A : Matrix n n R) (B : Matrix m n R) (C : Matrix l m R) :
    threeBlockSaddleMatrix A B C = symmDoubleSaddleMatrix A B (-C) := by
  rw [threeBlockSaddleMatrix_def, symmDoubleSaddleMatrix_def, transpose_neg, neg_neg, neg_neg]

/-- Unsymmetric 3×3 block saddle-point matrix `[[A, Bᵀ, 0], [-B, 0, -Cᵀ], [0, C, 0]]`
($\mathcal{B}$). -/
def unsymmThreeBlockSaddleMatrix [Zero R] [Neg R] (A : Matrix n n R) (B : Matrix m n R)
    (C : Matrix l m R) : Matrix ((n ⊕ m) ⊕ l) ((n ⊕ m) ⊕ l) R :=
  fromBlocks3 A Bᵀ 0 (-B) 0 (-Cᵀ) 0 C 0

/-- Definitional unfolding of `Papers.arxiv_2201_11282.unsymmThreeBlockSaddleMatrix`. -/
theorem unsymmThreeBlockSaddleMatrix_def [Zero R] [Neg R] (A : Matrix n n R) (B : Matrix m n R)
    (C : Matrix l m R) :
    unsymmThreeBlockSaddleMatrix A B C = fromBlocks3 A Bᵀ 0 (-B) 0 (-Cᵀ) 0 C 0 := by rfl

/-- Block matrix-vector product of `Papers.arxiv_2201_11282.unsymmThreeBlockSaddleMatrix` with
`Matrix.vec3`. -/
@[simp, grind =]
theorem unsymmThreeBlockSaddleMatrix_mulVec_vec3 [Fintype n] [Fintype m] [Fintype l]
    [NonUnitalNonAssocRing R] (A : Matrix n n R) (B : Matrix m n R) (C : Matrix l m R)
    (x : n → R) (y : m → R) (z : l → R) :
    unsymmThreeBlockSaddleMatrix A B C *ᵥ vec3 x y z =
      vec3 (A *ᵥ x + Bᵀ *ᵥ y) (-(B *ᵥ x) - Cᵀ *ᵥ z) (C *ᵥ y) := by
  rw [unsymmThreeBlockSaddleMatrix_def, fromBlocks3_mulVec_vec3]
  simp only [zero_mulVec, neg_mulVec, add_zero, zero_add, ← sub_eq_add_neg]

/-- `Papers.arxiv_2201_11282.unsymmThreeBlockSaddleMatrix A B C` equals
`Matrix.doubleSaddleMatrix A B (-C)`. -/
theorem unsymmThreeBlockSaddleMatrix_eq_doubleSaddleMatrix [Zero R] [InvolutiveNeg R]
    (A : Matrix n n R) (B : Matrix m n R) (C : Matrix l m R) :
    unsymmThreeBlockSaddleMatrix A B C = doubleSaddleMatrix A B (-C) := by
  rw [unsymmThreeBlockSaddleMatrix_def, doubleSaddleMatrix_eq_fromBlocks3, transpose_neg, neg_neg]

/-- Block sign-flip involution `diag(I, -I, I)` relating $\mathcal{A}$ and $\mathcal{B}$. -/
def saddleSignFlip (n m l : Type*) [DecidableEq n] [DecidableEq m] [DecidableEq l]
    [Zero R] [One R] [Neg R] : Matrix ((n ⊕ m) ⊕ l) ((n ⊕ m) ⊕ l) R :=
  fromBlocks3 1 0 0 0 (-1) 0 0 0 1

/-- Definitional unfolding of `Papers.arxiv_2201_11282.saddleSignFlip`. -/
theorem saddleSignFlip_def (n m l : Type*) [DecidableEq n] [DecidableEq m] [DecidableEq l]
    [Zero R] [One R] [Neg R] :
    (saddleSignFlip n m l : Matrix ((n ⊕ m) ⊕ l) ((n ⊕ m) ⊕ l) R) =
      fromBlocks3 1 0 0 0 (-1) 0 0 0 1 := by rfl

/-- `Papers.arxiv_2201_11282.saddleSignFlip` is an involution: its square equals `1`. -/
@[simp, grind =]
theorem saddleSignFlip_mul_self [Fintype n] [Fintype m] [Fintype l]
    [DecidableEq n] [DecidableEq m] [DecidableEq l] [NonAssocRing R] :
    (saddleSignFlip n m l : Matrix ((n ⊕ m) ⊕ l) ((n ⊕ m) ⊕ l) R) * saddleSignFlip n m l = 1 := by
  rw [saddleSignFlip_def, fromBlocks3_mul]
  simp only [Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, neg_mul_neg, add_zero, zero_add,
    fromBlocks3_one]

/-- `Papers.arxiv_2201_11282.saddleSignFlip` is invertible over any ring. -/
theorem isUnit_saddleSignFlip [Fintype n] [Fintype m] [Fintype l]
    [DecidableEq n] [DecidableEq m] [DecidableEq l] [Ring R] :
    IsUnit (saddleSignFlip n m l : Matrix ((n ⊕ m) ⊕ l) ((n ⊕ m) ⊕ l) R) :=
  ⟨⟨saddleSignFlip n m l, saddleSignFlip n m l, saddleSignFlip_mul_self, saddleSignFlip_mul_self⟩,
    rfl⟩

/-- `Papers.arxiv_2201_11282.saddleSignFlip` negates the middle component of `Matrix.vec3 x y z`.
-/
@[simp, grind =]
theorem saddleSignFlip_mulVec_vec3 [Fintype n] [Fintype m] [Fintype l]
    [DecidableEq n] [DecidableEq m] [DecidableEq l] [NonAssocRing R]
    (x : n → R) (y : m → R) (z : l → R) :
    saddleSignFlip n m l *ᵥ vec3 x y z = vec3 x (-y) z := by
  rw [saddleSignFlip_def, fromBlocks3_mulVec_vec3]
  simp only [one_mulVec, zero_mulVec, neg_mulVec, add_zero, zero_add]

/-- Left-multiplying `Papers.arxiv_2201_11282.threeBlockSaddleMatrix` by
`Papers.arxiv_2201_11282.saddleSignFlip` yields
`Papers.arxiv_2201_11282.unsymmThreeBlockSaddleMatrix`. -/
theorem unsymmThreeBlockSaddleMatrix_eq_saddleSignFlip_mul [Fintype n] [Fintype m] [Fintype l]
    [DecidableEq n] [DecidableEq m] [DecidableEq l] [NonAssocRing R]
    (A : Matrix n n R) (B : Matrix m n R) (C : Matrix l m R) :
    unsymmThreeBlockSaddleMatrix A B C = saddleSignFlip n m l * threeBlockSaddleMatrix A B C := by
  rw [unsymmThreeBlockSaddleMatrix_def, saddleSignFlip_def, threeBlockSaddleMatrix_def,
    fromBlocks3_mul]
  simp only [Matrix.one_mul, Matrix.neg_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]

/-- Left-multiplying `Papers.arxiv_2201_11282.unsymmThreeBlockSaddleMatrix` by
`Papers.arxiv_2201_11282.saddleSignFlip` recovers
`Papers.arxiv_2201_11282.threeBlockSaddleMatrix`. -/
theorem threeBlockSaddleMatrix_eq_saddleSignFlip_mul [Fintype n] [Fintype m] [Fintype l]
    [DecidableEq n] [DecidableEq m] [DecidableEq l] [NonAssocRing R]
    (A : Matrix n n R) (B : Matrix m n R) (C : Matrix l m R) :
    threeBlockSaddleMatrix A B C = saddleSignFlip n m l * unsymmThreeBlockSaddleMatrix A B C := by
  rw [unsymmThreeBlockSaddleMatrix_def, saddleSignFlip_def, threeBlockSaddleMatrix_def,
    fromBlocks3_mul]
  simp only [Matrix.one_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg, neg_zero, Matrix.zero_mul,
    Matrix.mul_zero, add_zero, zero_add]

/-- Exact equivalence between the symmetric saddle-point system with right-hand side `(f; g; h)`
and the unsymmetric saddle-point system with right-hand side `(f; -g; h)`. -/
theorem threeBlockSaddleMatrix_mulVec_eq_iff [Fintype n] [Fintype m] [Fintype l]
    [NonUnitalNonAssocRing R] {A : Matrix n n R} {B : Matrix m n R} {C : Matrix l m R}
    {x f : n → R} {y g : m → R} {z h : l → R} :
    threeBlockSaddleMatrix A B C *ᵥ vec3 x y z = vec3 f g h ↔
      unsymmThreeBlockSaddleMatrix A B C *ᵥ vec3 x y z = vec3 f (-g) h := by
  rw [threeBlockSaddleMatrix_mulVec_vec3, unsymmThreeBlockSaddleMatrix_mulVec_vec3,
    vec3_ext_iff, vec3_ext_iff]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  rw [show -(B *ᵥ x) - Cᵀ *ᵥ z = -(B *ᵥ x + Cᵀ *ᵥ z) by rw [neg_add, ← sub_eq_add_neg], neg_inj]

private lemma hasFullRowRank_neg_saddle_iff [Fintype m] [CommRing R] {C : Matrix l m R} :
    (-C).HasFullRowRank ↔ C.HasFullRowRank := by
  rw [hasFullRowRank_iff_surjective_mulVec, hasFullRowRank_iff_surjective_mulVec]
  exact ⟨fun h z ↦ let ⟨y, hy⟩ := h z; ⟨-y, by rw [mulVec_neg, ← neg_mulVec, hy]⟩,
    fun h z ↦ let ⟨y, hy⟩ := h (-z); ⟨y, by rw [neg_mulVec, hy, neg_neg]⟩⟩

end SaddleDefinitions

section SaddleSolvability
variable {n m l : Type*} [Fintype n] [Fintype m]

/-- Over `ℝ`, if `B : Matrix m n ℝ` has full row rank then `Fintype.card m ≤ Fintype.card n`. -/
theorem card_le_of_hasFullRowRank {B : Matrix m n ℝ} (hB : B.HasFullRowRank) :
    Fintype.card m ≤ Fintype.card n := by
  have hle := LinearMap.finrank_range_le B.mulVecLin
  rwa [LinearMap.range_eq_top.mpr (hasFullRowRank_def B |>.mp hB), finrank_top,
    Module.finrank_pi, Module.finrank_pi] at hle

/-- Over `ℝ`, `Papers.arxiv_2201_11282.unsymmThreeBlockSaddleMatrix A B C` is invertible whenever
`A` is positive definite and `B`, `C` have full row rank. -/
theorem isUnit_unsymmThreeBlockSaddleMatrix [Fintype l]
    [DecidableEq n] [DecidableEq m] [DecidableEq l]
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {C : Matrix l m ℝ}
    (hA : A.PosDef) (hB : B.HasFullRowRank) (hC : C.HasFullRowRank) :
    IsUnit (unsymmThreeBlockSaddleMatrix A B C) := by
  rw [unsymmThreeBlockSaddleMatrix_eq_doubleSaddleMatrix]
  exact isUnit_doubleSaddleMatrix_of_posDef hA hB (hasFullRowRank_neg_saddle_iff.mpr hC)

/-- Over `ℝ`, the unsymmetric saddle-point system has a unique solution for every right-hand side
whenever `A` is positive definite and `B`, `C` have full row rank. -/
theorem existsUnique_unsymmThreeBlockSaddleMatrix_mulVec [Fintype l]
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {C : Matrix l m ℝ}
    (hA : A.PosDef) (hB : B.HasFullRowRank) (hC : C.HasFullRowRank) (rhs : (n ⊕ m) ⊕ l → ℝ) :
    ∃! u : (n ⊕ m) ⊕ l → ℝ, unsymmThreeBlockSaddleMatrix A B C *ᵥ u = rhs := by
  rw [unsymmThreeBlockSaddleMatrix_eq_doubleSaddleMatrix]
  exact existsUnique_doubleSaddleMatrix_mulVec_of_posDef hA hB
    (hasFullRowRank_neg_saddle_iff.mpr hC) rhs

/-- Over `ℝ`, `Papers.arxiv_2201_11282.threeBlockSaddleMatrix A B C` is invertible whenever `A` is
positive definite and `B`, `C` have full row rank. -/
theorem isUnit_threeBlockSaddleMatrix [Fintype l]
    [DecidableEq n] [DecidableEq m] [DecidableEq l]
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {C : Matrix l m ℝ}
    (hA : A.PosDef) (hB : B.HasFullRowRank) (hC : C.HasFullRowRank) :
    IsUnit (threeBlockSaddleMatrix A B C) := by
  rw [threeBlockSaddleMatrix_eq_saddleSignFlip_mul]
  exact isUnit_saddleSignFlip.mul (isUnit_unsymmThreeBlockSaddleMatrix hA hB hC)

/-- Over `ℝ`, the symmetric saddle-point system has a unique solution for every right-hand side
whenever `A` is positive definite and `B`, `C` have full row rank. -/
theorem existsUnique_threeBlockSaddleMatrix_mulVec [Fintype l]
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {C : Matrix l m ℝ}
    (hA : A.PosDef) (hB : B.HasFullRowRank) (hC : C.HasFullRowRank) (rhs : (n ⊕ m) ⊕ l → ℝ) :
    ∃! u : (n ⊕ m) ⊕ l → ℝ, threeBlockSaddleMatrix A B C *ᵥ u = rhs := by
  classical
  obtain ⟨M, hM⟩ := isUnit_threeBlockSaddleMatrix hA hB hC
  refine ⟨(↑M⁻¹ : Matrix ((n ⊕ m) ⊕ l) ((n ⊕ m) ⊕ l) ℝ) *ᵥ rhs, ?_, fun u hu ↦ ?_⟩
  · dsimp only; rw [← hM, mulVec_mulVec, Units.mul_inv, one_mulVec]
  · rw [← hu, ← hM, mulVec_mulVec, Units.inv_mul, one_mulVec]

end SaddleSolvability

/-! ### 2. Semipositive-Real Quadratic Form and Spectral Stability of $\mathcal{B}$ -/

section ComplexMapHelpers
variable {n m l : Type*}

private lemma map_ofReal_transpose {I J : Type*} (M : Matrix I J ℝ) :
    Mᵀ.map Complex.ofReal = (M.map Complex.ofReal)ᵀ := by ext i j; rfl

private lemma map_ofReal_neg {I J : Type*} (M : Matrix I J ℝ) :
    (-M).map Complex.ofReal = -(M.map Complex.ofReal) := by
  ext i j; simp only [Matrix.neg_apply, map_apply, Complex.ofReal_neg]

private lemma conjTranspose_map_ofReal {I J : Type*} (M : Matrix I J ℝ) :
    (M.map Complex.ofReal)ᴴ = (M.map Complex.ofReal)ᵀ := by
  ext i j
  simp only [conjTranspose_apply, transpose_apply, map_apply, Complex.star_def, Complex.conj_ofReal]

private lemma map_ofReal_threeBlockSaddleMatrix
    (A : Matrix n n ℝ) (B : Matrix m n ℝ) (C : Matrix l m ℝ) :
    (threeBlockSaddleMatrix A B C).map Complex.ofReal =
      threeBlockSaddleMatrix (A.map Complex.ofReal) (B.map Complex.ofReal)
        (C.map Complex.ofReal) := by
  rw [threeBlockSaddleMatrix_def, threeBlockSaddleMatrix_def, fromBlocks3_map,
    map_ofReal_transpose, map_ofReal_transpose]
  simp only [Matrix.map_zero _ Complex.ofReal_zero]

private lemma map_ofReal_unsymmThreeBlockSaddleMatrix
    (A : Matrix n n ℝ) (B : Matrix m n ℝ) (C : Matrix l m ℝ) :
    (unsymmThreeBlockSaddleMatrix A B C).map Complex.ofReal =
      unsymmThreeBlockSaddleMatrix (A.map Complex.ofReal) (B.map Complex.ofReal)
        (C.map Complex.ofReal) := by
  rw [unsymmThreeBlockSaddleMatrix_def, unsymmThreeBlockSaddleMatrix_def, fromBlocks3_map,
    map_ofReal_transpose, map_ofReal_neg, map_ofReal_neg, map_ofReal_transpose]
  simp only [Matrix.map_zero _ Complex.ofReal_zero]

private lemma star_vec3 {α : Type*} [Star α] (x : n → α) (y : m → α) (z : l → α) :
    star (vec3 x y z) = vec3 (star x) (star y) (star z) := by
  ext ((i | j) | k) <;> simp only [Pi.star_apply, vec3_inl_inl, vec3_inl_inr, vec3_inr]

end ComplexMapHelpers

section StabilityProperties
variable {n m l : Type*} [Fintype n] [Fintype m] [Fintype l]

/-- Exact cancellation of coupling blocks in the real quadratic form of
`Papers.arxiv_2201_11282.unsymmThreeBlockSaddleMatrix`: for `v = vec3 x y z`,
`v ⬝ᵥ (unsymmThreeBlockSaddleMatrix A B C *ᵥ v) = x ⬝ᵥ (A *ᵥ x)`. -/
theorem vec3_dotProduct_unsymmThreeBlockSaddleMatrix_mulVec
    (A : Matrix n n ℝ) (B : Matrix m n ℝ) (C : Matrix l m ℝ)
    (x : n → ℝ) (y : m → ℝ) (z : l → ℝ) :
    vec3 x y z ⬝ᵥ (unsymmThreeBlockSaddleMatrix A B C *ᵥ vec3 x y z) = x ⬝ᵥ (A *ᵥ x) := by
  rw [unsymmThreeBlockSaddleMatrix_mulVec_vec3, dotProduct_vec3, dotProduct_add, dotProduct_sub,
    dotProduct_neg]
  have hBxy : x ⬝ᵥ (Bᵀ *ᵥ y) = y ⬝ᵥ (B *ᵥ x) := by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  have hCyz : y ⬝ᵥ (Cᵀ *ᵥ z) = z ⬝ᵥ (C *ᵥ y) := by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  linarith

/-- Semipositive-real property of `Papers.arxiv_2201_11282.unsymmThreeBlockSaddleMatrix`: if `A`
is positive semidefinite, then `0 ≤ v ⬝ᵥ (unsymmThreeBlockSaddleMatrix A B C *ᵥ v)` for every `v`.
-/
theorem dotProduct_unsymmThreeBlockSaddleMatrix_mulVec_nonneg
    {A : Matrix n n ℝ} (hA : A.PosSemidef) (B : Matrix m n ℝ) (C : Matrix l m ℝ)
    (v : (n ⊕ m) ⊕ l → ℝ) : 0 ≤ v ⬝ᵥ (unsymmThreeBlockSaddleMatrix A B C *ᵥ v) := by
  rw [← vec3_surjective v, vec3_dotProduct_unsymmThreeBlockSaddleMatrix_mulVec]
  simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg _

/-- Specialization of
`Papers.arxiv_2201_11282.dotProduct_unsymmThreeBlockSaddleMatrix_mulVec_nonneg` when `A` is
positive definite. -/
theorem dotProduct_unsymmThreeBlockSaddleMatrix_mulVec_nonneg_of_posDef
    {A : Matrix n n ℝ} (hA : A.PosDef) (B : Matrix m n ℝ) (C : Matrix l m ℝ)
    (v : (n ⊕ m) ⊕ l → ℝ) : 0 ≤ v ⬝ᵥ (unsymmThreeBlockSaddleMatrix A B C *ᵥ v) :=
  dotProduct_unsymmThreeBlockSaddleMatrix_mulVec_nonneg hA.posSemidef B C v

/-- When `A` is positive definite, the quadratic form of
`Papers.arxiv_2201_11282.unsymmThreeBlockSaddleMatrix` at `vec3 x y z` is strictly positive if and
only if `x ≠ 0`. -/
theorem vec3_dotProduct_unsymmThreeBlockSaddleMatrix_mulVec_pos_iff
    {A : Matrix n n ℝ} (hA : A.PosDef) (B : Matrix m n ℝ) (C : Matrix l m ℝ)
    (x : n → ℝ) (y : m → ℝ) (z : l → ℝ) :
    0 < vec3 x y z ⬝ᵥ (unsymmThreeBlockSaddleMatrix A B C *ᵥ vec3 x y z) ↔ x ≠ 0 := by
  rw [vec3_dotProduct_unsymmThreeBlockSaddleMatrix_mulVec]
  refine ⟨fun hpos hx ↦ ?_, fun hx ↦ by simpa only [star_trivial] using hA.dotProduct_mulVec_pos hx⟩
  rw [hx, mulVec_zero, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos

/-- Concrete `Fin 1` counterexample to `$v^T \mathcal{B} v > 0$ for all $v$` in Section 1,
Property 1: for `A = B = C = 1` and `v = vec3 0 1 0 ≠ 0`, `A` is positive definite, `B` and `C`
have full row rank, yet `v ⬝ᵥ (unsymmThreeBlockSaddleMatrix A B C *ᵥ v) = 0`. -/
theorem exists_unsymmThreeBlockSaddleMatrix_quadForm_eq_zero :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let C : Matrix (Fin 1) (Fin 1) ℝ := 1
    let v : (Fin 1 ⊕ Fin 1) ⊕ Fin 1 → ℝ := vec3 0 1 0
    A.PosDef ∧ B.HasFullRowRank ∧ C.HasFullRowRank ∧ v ≠ 0 ∧
      v ⬝ᵥ (unsymmThreeBlockSaddleMatrix A B C *ᵥ v) = 0 ∧
      ¬ 0 < v ⬝ᵥ (unsymmThreeBlockSaddleMatrix A B C *ᵥ v) := by
  dsimp only
  have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).HasFullRowRank :=
    hasFullRowRank_iff_surjective_mulVec.mpr fun y ↦ ⟨y, one_mulVec y⟩
  have hv : (vec3 (0 : Fin 1 → ℝ) (1 : Fin 1 → ℝ) (0 : Fin 1 → ℝ)) ≠ 0 := by
    rw [ne_eq, vec3_eq_zero_iff]; rintro ⟨_, h01, _⟩; exact one_ne_zero (congrFun h01 0)
  have hq : vec3 (0 : Fin 1 → ℝ) (1 : Fin 1 → ℝ) (0 : Fin 1 → ℝ) ⬝ᵥ
      (unsymmThreeBlockSaddleMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 *ᵥ vec3 0 1 0) = 0 := by
    rw [vec3_dotProduct_unsymmThreeBlockSaddleMatrix_mulVec, mulVec_zero, dotProduct_zero]
  exact ⟨PosDef.one, h1, h1, hv, hq, by rw [hq]; exact lt_irrefl 0⟩

private lemma star_cross_conj {I J : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J ℝ) (u : J → ℂ) (w : I → ℂ) :
    star w ⬝ᵥ ((M.map Complex.ofReal) *ᵥ u) =
      star (star u ⬝ᵥ ((M.map Complex.ofReal)ᵀ *ᵥ w)) := by
  rw [star_dotProduct]; congr 1
  rw [star_mulVec, conjTranspose_map_ofReal, dotProduct_mulVec]

private lemma complexQuadForm_unsymmThreeBlockSaddleMatrix_vec3
    (A : Matrix n n ℝ) (B : Matrix m n ℝ) (C : Matrix l m ℝ)
    (x : n → ℂ) (y : m → ℂ) (z : l → ℂ) :
    complexQuadForm (unsymmThreeBlockSaddleMatrix A B C) (vec3 x y z) = complexQuadForm A x := by
  rw [complexQuadForm_def, complexQuadForm_def, map_ofReal_unsymmThreeBlockSaddleMatrix,
    unsymmThreeBlockSaddleMatrix_mulVec_vec3, star_vec3, dotProduct_vec3,
    dotProduct_add, dotProduct_sub, dotProduct_neg, star_cross_conj B x y, star_cross_conj C y z]
  simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.star_def, Complex.conj_re]
  ring

private lemma complexQuadForm_eq_re_mul_complexNormSq {I : Type*} [Fintype I]
    {M : Matrix I I ℝ} {μ : ℂ} {v : I → ℂ} (hMv : (M.map Complex.ofReal) *ᵥ v = μ • v) :
    complexQuadForm M v = μ.re * complexNormSq v := by
  rw [complexQuadForm_def, hMv, dotProduct_smul, smul_eq_mul,
    star_dotProduct_self_eq_ofReal_complexNormSq, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]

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

/-- **Positive semistability of $\mathcal{B}$**: if `A` is positive semidefinite, then every
complex eigenvalue `μ` of `unsymmThreeBlockSaddleMatrix A B C` satisfies `0 ≤ μ.re`. -/
theorem re_nonneg_of_mem_spectrum_unsymmThreeBlockSaddleMatrix
    [DecidableEq n] [DecidableEq m] [DecidableEq l]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) (B : Matrix m n ℝ) (C : Matrix l m ℝ)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ ((unsymmThreeBlockSaddleMatrix A B C).map Complex.ofReal)) :
    0 ≤ μ.re := by
  obtain ⟨v, hv, hBv⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  have hnn : 0 ≤ μ.re * complexNormSq v := by
    rw [← complexQuadForm_eq_re_mul_complexNormSq hBv, ← vec3_surjective v,
      complexQuadForm_unsymmThreeBlockSaddleMatrix_vec3]
    exact hA.complexQuadForm_nonneg _
  exact nonneg_of_mul_nonneg_left hnn (complexNormSq_pos_iff.mpr hv)

/-- **Strict positive stability of $\mathcal{B}$**: if `A` is positive definite and `B`, `C` have
full row rank, then every complex eigenvalue `μ` of `unsymmThreeBlockSaddleMatrix A B C` satisfies
`0 < μ.re`. -/
theorem re_pos_of_mem_spectrum_unsymmThreeBlockSaddleMatrix
    [DecidableEq n] [DecidableEq m] [DecidableEq l]
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {C : Matrix l m ℝ}
    (hA : A.PosDef) (hB : B.HasFullRowRank) (hC : C.HasFullRowRank)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ ((unsymmThreeBlockSaddleMatrix A B C).map Complex.ofReal)) :
    0 < μ.re := by
  obtain ⟨v, hv, hBv⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  let x : n → ℂ := fun i ↦ v (Sum.inl (Sum.inl i))
  let y : m → ℂ := fun j ↦ v (Sum.inl (Sum.inr j))
  let z : l → ℂ := fun k ↦ v (Sum.inr k)
  have hv_eq : vec3 x y z = v := vec3_surjective v
  have hx_ne : x ≠ 0 := fun hx0 ↦ by
    have hBv' : unsymmThreeBlockSaddleMatrix (A.map Complex.ofReal) (B.map Complex.ofReal)
        (C.map Complex.ofReal) *ᵥ vec3 x y z = μ • vec3 x y z := by
      rwa [← map_ofReal_unsymmThreeBlockSaddleMatrix, hv_eq]
    rw [unsymmThreeBlockSaddleMatrix_mulVec_vec3, vec3_smul, vec3_ext_iff] at hBv'
    obtain ⟨h1, h2, _⟩ := hBv'
    rw [hx0, mulVec_zero, zero_add, smul_zero] at h1
    have hy0 : y = 0 := hasFullRowRank_transpose_map_ofReal_mulVec_eq_zero hB h1
    rw [hx0, hy0, mulVec_zero, neg_zero, zero_sub, smul_zero, neg_eq_zero] at h2
    have hz0 : z = 0 := hasFullRowRank_transpose_map_ofReal_mulVec_eq_zero hC h2
    exact hv (by rw [← hv_eq, hx0, hy0, hz0, vec3_zero])
  have hpos : 0 < μ.re * complexNormSq v := by
    rw [← complexQuadForm_eq_re_mul_complexNormSq hBv, ← hv_eq,
      complexQuadForm_unsymmThreeBlockSaddleMatrix_vec3]
    exact hA.complexQuadForm_pos hx_ne
  exact pos_of_mul_pos_left hpos (complexNormSq_nonneg v)

end StabilityProperties

/-! ### 3. Comparison Preconditioners, Exact Spectra, and Rank-Deficiency Singularity -/

section PreconditionerDefinitions
variable {n m l R : Type*}

/-- For any real matrix `B : Matrix m n ℝ`, `0 < α`, and `0 ≤ β`, the shifted Gram matrix
`α • 1 + β • (B * Bᵀ)` is symmetric positive definite without any rank assumption on `B`. -/
theorem posDef_saddleShiftedGram [Finite m] [DecidableEq m] [Fintype n]
    (B : Matrix m n ℝ) {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) :
    (α • (1 : Matrix m m ℝ) + β • (B * Bᵀ)).PosDef := by
  have := Fintype.ofFinite m
  have hBB : (B * Bᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
      posSemidef_conjTranspose_mul_self Bᵀ
  exact (PosDef.smul PosDef.one hα).add_posSemidef (hBB.smul hβ)

/-- Block-diagonal preconditioner `diag(A, α I + β B Bᵀ, α I + β C Cᵀ)` ($\mathcal{P}_{D1}$). -/
def blockDiagPrecond1 [Fintype n] [Fintype m] [DecidableEq m] [DecidableEq l] [CommRing R]
    (A : Matrix n n R) (B : Matrix m n R) (C : Matrix l m R) (α β : R) :
    Matrix ((n ⊕ m) ⊕ l) ((n ⊕ m) ⊕ l) R :=
  fromBlocks3 A 0 0 0 (α • 1 + β • (B * Bᵀ)) 0 0 0 (α • 1 + β • (C * Cᵀ))

/-- Definitional unfolding of `Papers.arxiv_2201_11282.blockDiagPrecond1`. -/
theorem blockDiagPrecond1_def [Fintype n] [Fintype m] [DecidableEq m] [DecidableEq l] [CommRing R]
    (A : Matrix n n R) (B : Matrix m n R) (C : Matrix l m R) (α β : R) :
    blockDiagPrecond1 A B C α β =
      fromBlocks3 A 0 0 0 (α • 1 + β • (B * Bᵀ)) 0 0 0 (α • 1 + β • (C * Cᵀ)) := by rfl

section SchurPrecondDefs
variable [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] [CommRing R]

/-- Exact Schur-complement block-diagonal preconditioner `diag(A, S₁, S₂)` ($\mathcal{P}_{D2}$). -/
noncomputable def blockDiagPrecond2 (A : Matrix n n R) (B : Matrix m n R) (C : Matrix l m R) :
    Matrix ((n ⊕ m) ⊕ l) ((n ⊕ m) ⊕ l) R :=
  fromBlocks3 A 0 0 0 (schurComplement1 A B) 0 0 0 (schurComplement2 A B C)

/-- Definitional unfolding of `Papers.arxiv_2201_11282.blockDiagPrecond2`. -/
theorem blockDiagPrecond2_def (A : Matrix n n R) (B : Matrix m n R) (C : Matrix l m R) :
    blockDiagPrecond2 A B C =
      fromBlocks3 A 0 0 0 (schurComplement1 A B) 0 0 0 (schurComplement2 A B C) := by rfl

/-- First Xie–Li block preconditioner `[[A, 0, 0], [B, -S₁, Cᵀ], [0, 0, S₂]]` ($\mathcal{P}_1$). -/
noncomputable def xieLiPrecond1 (A : Matrix n n R) (B : Matrix m n R) (C : Matrix l m R) :
    Matrix ((n ⊕ m) ⊕ l) ((n ⊕ m) ⊕ l) R :=
  fromBlocks3 A 0 0 B (-schurComplement1 A B) Cᵀ 0 0 (schurComplement2 A B C)

/-- Definitional unfolding of `Papers.arxiv_2201_11282.xieLiPrecond1`. -/
theorem xieLiPrecond1_def (A : Matrix n n R) (B : Matrix m n R) (C : Matrix l m R) :
    xieLiPrecond1 A B C =
      fromBlocks3 A 0 0 B (-schurComplement1 A B) Cᵀ 0 0 (schurComplement2 A B C) := by rfl

/-- Second Xie–Li block preconditioner `[[A, 0, 0], [B, -S₁, Cᵀ], [0, 0, -S₂]]`
($\mathcal{P}_2$). -/
noncomputable def xieLiPrecond2 (A : Matrix n n R) (B : Matrix m n R) (C : Matrix l m R) :
    Matrix ((n ⊕ m) ⊕ l) ((n ⊕ m) ⊕ l) R :=
  fromBlocks3 A 0 0 B (-schurComplement1 A B) Cᵀ 0 0 (-schurComplement2 A B C)

/-- Definitional unfolding of `Papers.arxiv_2201_11282.xieLiPrecond2`. -/
theorem xieLiPrecond2_def (A : Matrix n n R) (B : Matrix m n R) (C : Matrix l m R) :
    xieLiPrecond2 A B C =
      fromBlocks3 A 0 0 B (-schurComplement1 A B) Cᵀ 0 0 (-schurComplement2 A B C) := by rfl

/-- Third Xie–Li block preconditioner `[[A, Bᵀ, 0], [B, -S₁, 0], [0, 0, -S₂]]` ($\mathcal{P}_3$). -/
noncomputable def xieLiPrecond3 (A : Matrix n n R) (B : Matrix m n R) (C : Matrix l m R) :
    Matrix ((n ⊕ m) ⊕ l) ((n ⊕ m) ⊕ l) R :=
  fromBlocks3 A Bᵀ 0 B (-schurComplement1 A B) 0 0 0 (-schurComplement2 A B C)

/-- Definitional unfolding of `Papers.arxiv_2201_11282.xieLiPrecond3`. -/
theorem xieLiPrecond3_def (A : Matrix n n R) (B : Matrix m n R) (C : Matrix l m R) :
    xieLiPrecond3 A B C =
      fromBlocks3 A Bᵀ 0 B (-schurComplement1 A B) 0 0 0 (-schurComplement2 A B C) := by rfl

end SchurPrecondDefs
end PreconditionerDefinitions

section PreconditionerPosDef
variable {n m l : Type*}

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
      simpa only [star_trivial] using h₁.posSemidef.dotProduct_mulVec_nonneg x
    have hy_nn : 0 ≤ y ⬝ᵥ (D₂ *ᵥ y) := by
      simpa only [star_trivial] using h₂.posSemidef.dotProduct_mulVec_nonneg y
    rcases eq_or_ne x 0 with hx | hx
    · have hy : y ≠ 0 := fun hy ↦ hv (by rw [← hv_eq, hx, hy, Sum.elim_zero_zero])
      have hy_pos : 0 < y ⬝ᵥ (D₂ *ᵥ y) := by
        simpa only [star_trivial] using h₂.dotProduct_mulVec_pos hy
      exact add_pos_of_nonneg_of_pos hx_nn hy_pos
    · have hx_pos : 0 < x ⬝ᵥ (D₁ *ᵥ x) := by
        simpa only [star_trivial] using h₁.dotProduct_mulVec_pos hx
      exact add_pos_of_pos_of_nonneg hx_pos hy_nn

private lemma posDef_fromBlocks3_diagonal [Finite n] [Finite m] [Finite l]
    {D₁ : Matrix n n ℝ} {D₂ : Matrix m m ℝ} {D₃ : Matrix l l ℝ}
    (h₁ : D₁.PosDef) (h₂ : D₂.PosDef) (h₃ : D₃.PosDef) :
    (fromBlocks3 D₁ 0 0 0 D₂ 0 0 0 D₃).PosDef := by
  rw [fromBlocks3_def, fromRows_zero, fromCols_zero]
  exact posDef_fromBlocks_zero (posDef_fromBlocks_zero h₁ h₂) h₃

/-- `Papers.arxiv_2201_11282.blockDiagPrecond1 A B C α β` is symmetric positive definite whenever
`A` is positive definite, `0 < α`, and `0 ≤ β`. -/
theorem posDef_blockDiagPrecond1 [Fintype n] [Fintype m] [Finite l] [DecidableEq m] [DecidableEq l]
    {A : Matrix n n ℝ} (hA : A.PosDef) (B : Matrix m n ℝ) (C : Matrix l m ℝ)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) : (blockDiagPrecond1 A B C α β).PosDef := by
  rw [blockDiagPrecond1_def]
  exact posDef_fromBlocks3_diagonal hA (posDef_saddleShiftedGram B hα hβ)
    (posDef_saddleShiftedGram C hα hβ)

/-- `Papers.arxiv_2201_11282.blockDiagPrecond2 A B C` is symmetric positive definite whenever `A`
is positive definite and `B`, `C` have full row rank. -/
theorem posDef_blockDiagPrecond2 [Fintype n] [Fintype m] [Finite l] [DecidableEq n] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {C : Matrix l m ℝ}
    (hA : A.PosDef) (hB : B.HasFullRowRank) (hC : C.HasFullRowRank) :
    (blockDiagPrecond2 A B C).PosDef := by
  rw [blockDiagPrecond2_def]
  exact posDef_fromBlocks3_diagonal hA
    (hA.posDef_schurComplement1 hB) (hA.posDef_schurComplement2 hB hC)

end PreconditionerPosDef

section PreconditionerUnits
variable {n m l : Type*} [Fintype n] [Fintype m] [Fintype l]
variable [DecidableEq n] [DecidableEq m] [DecidableEq l]

/-- `Papers.arxiv_2201_11282.blockDiagPrecond1 A B C α β` is invertible whenever `A` is positive
definite, `0 < α`, and `0 ≤ β`. -/
theorem isUnit_blockDiagPrecond1 {A : Matrix n n ℝ} (hA : A.PosDef) (B : Matrix m n ℝ)
    (C : Matrix l m ℝ) {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) :
    IsUnit (blockDiagPrecond1 A B C α β) := (posDef_blockDiagPrecond1 hA B C hα hβ).isUnit

/-- `Papers.arxiv_2201_11282.blockDiagPrecond2 A B C` is invertible whenever `A` is positive
definite and `B`, `C` have full row rank. -/
theorem isUnit_blockDiagPrecond2 {A : Matrix n n ℝ} {B : Matrix m n ℝ} {C : Matrix l m ℝ}
    (hA : A.PosDef) (hB : B.HasFullRowRank) (hC : C.HasFullRowRank) :
    IsUnit (blockDiagPrecond2 A B C) := (posDef_blockDiagPrecond2 hA hB hC).isUnit

private lemma isUnit_fromBlocks3_middleRow_iff {R : Type*} [CommRing R]
    {A₁₁ : Matrix n n R} {A₂₁ : Matrix m n R} {A₂₂ : Matrix m m R}
    {A₂₃ : Matrix m l R} {A₃₃ : Matrix l l R} :
    IsUnit (fromBlocks3 A₁₁ 0 0 A₂₁ A₂₂ A₂₃ 0 0 A₃₃) ↔
      IsUnit A₁₁ ∧ IsUnit A₂₂ ∧ IsUnit A₃₃ := by
  rw [fromBlocks3_def, fromCols_zero, isUnit_fromBlocks_zero₂₁, isUnit_fromBlocks_zero₁₂,
    and_assoc]

/-- `Papers.arxiv_2201_11282.xieLiPrecond1 A B C` is invertible whenever `A` is positive definite
and `B`, `C` have full row rank. -/
theorem isUnit_xieLiPrecond1 {A : Matrix n n ℝ} {B : Matrix m n ℝ} {C : Matrix l m ℝ}
    (hA : A.PosDef) (hB : B.HasFullRowRank) (hC : C.HasFullRowRank) :
    IsUnit (xieLiPrecond1 A B C) := by
  rw [xieLiPrecond1_def, isUnit_fromBlocks3_middleRow_iff]
  exact ⟨hA.isUnit, (hA.isUnit_schurComplement1 hB).neg, hA.isUnit_schurComplement2 hB hC⟩

/-- `Papers.arxiv_2201_11282.xieLiPrecond2 A B C` is invertible whenever `A` is positive definite
and `B`, `C` have full row rank. -/
theorem isUnit_xieLiPrecond2 {A : Matrix n n ℝ} {B : Matrix m n ℝ} {C : Matrix l m ℝ}
    (hA : A.PosDef) (hB : B.HasFullRowRank) (hC : C.HasFullRowRank) :
    IsUnit (xieLiPrecond2 A B C) := by
  rw [xieLiPrecond2_def, isUnit_fromBlocks3_middleRow_iff]
  exact ⟨hA.isUnit, (hA.isUnit_schurComplement1 hB).neg, (hA.isUnit_schurComplement2 hB hC).neg⟩

/-- `Papers.arxiv_2201_11282.xieLiPrecond3 A B C` is invertible whenever `A` is positive definite
and `B`, `C` have full row rank. -/
theorem isUnit_xieLiPrecond3 {A : Matrix n n ℝ} {B : Matrix m n ℝ} {C : Matrix l m ℝ}
    (hA : A.PosDef) (hB : B.HasFullRowRank) (hC : C.HasFullRowRank) :
    IsUnit (xieLiPrecond3 A B C) := by
  have hA_mul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA.isUnit)
  have hA_inv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hA.isUnit)
  have hfac : xieLiPrecond3 A B C =
      fromBlocks3 1 0 0 (B * A⁻¹) 1 0 0 0 1 *
      fromBlocks3 A 0 0 0 (-((2 : ℝ) • schurComplement1 A B)) 0 0 0 (-schurComplement2 A B C) *
      fromBlocks3 1 (A⁻¹ * Bᵀ) 0 0 1 0 0 0 1 := by
    rw [xieLiPrecond3_def, fromBlocks3_mul, fromBlocks3_mul]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, Matrix.mul_assoc, hA_inv]
    rw [fromBlocks3_ext_iff]
    refine ⟨rfl, ?_, rfl, rfl, ?_, rfl, rfl, rfl, rfl⟩
    · rw [← Matrix.mul_assoc, hA_mul, Matrix.one_mul]
    · rw [← Matrix.mul_assoc, ← schurComplement1_def]
      ext i j; simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hfac]
  exact (isUnit_fromBlocks3_lowerTriangular_iff.mpr ⟨isUnit_one, isUnit_one, isUnit_one⟩).mul
    (isUnit_fromBlocks3_diagonal_iff.mpr
      ⟨hA.isUnit, ((hA.posDef_schurComplement1 hB).smul (by norm_num : (0 : ℝ) < 2)).isUnit.neg,
        (hA.isUnit_schurComplement2 hB hC).neg⟩) |>.mul
    (isUnit_fromBlocks3_upperTriangular_iff.mpr ⟨isUnit_one, isUnit_one, isUnit_one⟩)

end PreconditionerUnits

section XieLiAlgebraicHelpers

private lemma map_ofReal_mul {I J K : Type*} [Fintype J] (M : Matrix I J ℝ) (N : Matrix J K ℝ) :
    (M * N).map Complex.ofReal = M.map Complex.ofReal * N.map Complex.ofReal := by
  ext i k; simp only [map_apply, Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]

private lemma mulVec_inv_mulVec {I : Type*} [Fintype I] [DecidableEq I]
    {Q : Matrix I I ℂ} (hQ : IsUnit Q) (w : I → ℂ) : Q *ᵥ (Q⁻¹ *ᵥ w) = w := by
  rw [mulVec_mulVec, Matrix.mul_nonsing_inv Q (Q.isUnit_iff_isUnit_det.mp hQ), one_mulVec]

private lemma inv_mulVec_mulVec {I : Type*} [Fintype I] [DecidableEq I]
    {Q : Matrix I I ℂ} (hQ : IsUnit Q) (w : I → ℂ) : Q⁻¹ *ᵥ (Q *ᵥ w) = w := by
  rw [mulVec_mulVec, Matrix.nonsing_inv_mul Q (Q.isUnit_iff_isUnit_det.mp hQ), one_mulVec]

private lemma isUnit_mulVec_eq_zero {I : Type*} [Fintype I] [DecidableEq I]
    {Q : Matrix I I ℂ} (hQ : IsUnit Q) {w : I → ℂ} (hw : Q *ᵥ w = 0) : w = 0 := by
  rw [← inv_mulVec_mulVec hQ w, hw, mulVec_zero]

private lemma const_one_ne_zero {I : Type*} [Nonempty I] : (fun _ : I ↦ (1 : ℂ)) ≠ 0 :=
  let ⟨i₀⟩ := ‹Nonempty I›; fun h0 ↦ one_ne_zero (congrFun h0 i₀)

private lemma map_ofReal_schurComplement1 {n m : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : IsUnit A) (B : Matrix m n ℝ) :
    (schurComplement1 A B).map Complex.ofReal =
      schurComplement1 (A.map Complex.ofReal) (B.map Complex.ofReal) := by
  rw [schurComplement1_def, schurComplement1_def, map_ofReal_mul, map_ofReal_mul,
    inv_map_ofReal hA, map_ofReal_transpose]

private lemma mulVec_inv_transpose_mulVec {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    (A : Matrix n n ℂ) (B : Matrix m n ℂ) (y : m → ℂ) :
    B *ᵥ (A⁻¹ *ᵥ (Bᵀ *ᵥ y)) = schurComplement1 A B *ᵥ y := by
  rw [schurComplement1_def, mulVec_mulVec, mulVec_mulVec]

section ComplexBlockAlgebra
variable {n m l : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

private lemma map_ofReal_schurComplement2 {A : Matrix n n ℝ} {B : Matrix m n ℝ}
    (hA : IsUnit A) (hS₁ : IsUnit (schurComplement1 A B)) (C : Matrix l m ℝ) :
    (schurComplement2 A B C).map Complex.ofReal =
      schurComplement2 (A.map Complex.ofReal) (B.map Complex.ofReal) (C.map Complex.ofReal) := by
  rw [schurComplement2_def, schurComplement2_def, map_ofReal_mul, map_ofReal_mul,
    ← map_ofReal_schurComplement1 hA, inv_map_ofReal hS₁, map_ofReal_transpose]

private lemma map_ofReal_xieLiPrecond1 {A : Matrix n n ℝ} {B : Matrix m n ℝ}
    (hA : A.PosDef) (hB : B.HasFullRowRank) (C : Matrix l m ℝ) :
    (xieLiPrecond1 A B C).map Complex.ofReal =
      xieLiPrecond1 (A.map Complex.ofReal) (B.map Complex.ofReal) (C.map Complex.ofReal) := by
  rw [xieLiPrecond1_def, xieLiPrecond1_def, fromBlocks3_map, map_ofReal_neg,
    map_ofReal_schurComplement1 hA.isUnit,
    map_ofReal_schurComplement2 hA.isUnit (hA.isUnit_schurComplement1 hB), map_ofReal_transpose]
  simp only [Matrix.map_zero _ Complex.ofReal_zero]

private lemma map_ofReal_xieLiPrecond2 {A : Matrix n n ℝ} {B : Matrix m n ℝ}
    (hA : A.PosDef) (hB : B.HasFullRowRank) (C : Matrix l m ℝ) :
    (xieLiPrecond2 A B C).map Complex.ofReal =
      xieLiPrecond2 (A.map Complex.ofReal) (B.map Complex.ofReal) (C.map Complex.ofReal) := by
  rw [xieLiPrecond2_def, xieLiPrecond2_def, fromBlocks3_map, map_ofReal_neg, map_ofReal_neg,
    map_ofReal_schurComplement1 hA.isUnit,
    map_ofReal_schurComplement2 hA.isUnit (hA.isUnit_schurComplement1 hB), map_ofReal_transpose]
  simp only [Matrix.map_zero _ Complex.ofReal_zero]

private lemma map_ofReal_xieLiPrecond3 {A : Matrix n n ℝ} {B : Matrix m n ℝ}
    (hA : A.PosDef) (hB : B.HasFullRowRank) (C : Matrix l m ℝ) :
    (xieLiPrecond3 A B C).map Complex.ofReal =
      xieLiPrecond3 (A.map Complex.ofReal) (B.map Complex.ofReal) (C.map Complex.ofReal) := by
  rw [xieLiPrecond3_def, xieLiPrecond3_def, fromBlocks3_map, map_ofReal_transpose, map_ofReal_neg,
    map_ofReal_neg, map_ofReal_schurComplement1 hA.isUnit,
    map_ofReal_schurComplement2 hA.isUnit (hA.isUnit_schurComplement1 hB)]
  simp only [Matrix.map_zero _ Complex.ofReal_zero]

private lemma schurComplement1_schurComplement1 (A : Matrix n n ℂ)
    (B : Matrix m n ℂ) (C : Matrix l m ℂ) :
    schurComplement1 (schurComplement1 A B) C = schurComplement2 A B C := by
  rw [schurComplement1_def, schurComplement2_def]

section WithFintypeL
variable [Fintype l]

private lemma mulVec_schur1_inv_transpose_mulVec (A : Matrix n n ℂ)
    (B : Matrix m n ℂ) (C : Matrix l m ℂ) (z : l → ℂ) :
    C *ᵥ ((schurComplement1 A B)⁻¹ *ᵥ (Cᵀ *ᵥ z)) = schurComplement2 A B C *ᵥ z := by
  rw [schurComplement2_def, mulVec_mulVec, mulVec_mulVec]

private lemma xieLi12_vec3_eq_zero [DecidableEq l] {A : Matrix n n ℂ} {B : Matrix m n ℂ}
    {C : Matrix l m ℂ}
    (hA : IsUnit A) (hS₁ : IsUnit (schurComplement1 A B)) (hS₂ : IsUnit (schurComplement2 A B C))
    {μ s : ℂ} (hμ1 : μ ≠ 1) (hμs : μ - s ≠ 0) (hs2 : s * s = 1)
    {x : n → ℂ} {y : m → ℂ} {z : l → ℂ}
    (h1 : A *ᵥ x + Bᵀ *ᵥ y = μ • (A *ᵥ x))
    (h2 : B *ᵥ x + Cᵀ *ᵥ z = μ • (B *ᵥ x - schurComplement1 A B *ᵥ y + Cᵀ *ᵥ z))
    (h3 : C *ᵥ y = (s * μ) • (schurComplement2 A B C *ᵥ z)) : vec3 x y z = 0 := by
  classical
  have h1' : (μ - 1) • (A *ᵥ x) = Bᵀ *ᵥ y := by
    ext i; have hi := congrFun h1 i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢; linear_combination -hi
  have hx_rel : (μ - 1) • x = A⁻¹ *ᵥ (Bᵀ *ᵥ y) := by
    have hmul := congrArg (A⁻¹ *ᵥ ·) h1'; rwa [mulVec_smul, inv_mulVec_mulVec hA] at hmul
  have hBx : (μ - 1) • (B *ᵥ x) = schurComplement1 A B *ᵥ y := by
    have hmul := congrArg (B *ᵥ ·) hx_rel
    rwa [mulVec_smul, mulVec_inv_transpose_mulVec] at hmul
  have hS₁y : (μ - 1) • (schurComplement1 A B *ᵥ y - Cᵀ *ᵥ z) = 0 := by
    ext j; have hj := congrFun h2 j; have hBxj := congrFun hBx j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hj hBxj ⊢
    linear_combination hj + hBxj
  have hS₁y_eq := sub_eq_zero.mp ((smul_eq_zero.mp hS₁y).resolve_left (sub_ne_zero.mpr hμ1))
  have hy_rel : y = (schurComplement1 A B)⁻¹ *ᵥ (Cᵀ *ᵥ z) := by
    rw [← inv_mulVec_mulVec hS₁ y, hS₁y_eq]
  have hCy : C *ᵥ y = schurComplement2 A B C *ᵥ z := by
    rw [hy_rel, mulVec_schur1_inv_transpose_mulVec]
  have hS₂z : (s * (μ - s)) • (schurComplement2 A B C *ᵥ z) = 0 := by
    ext k; have hk := congrFun (hCy.symm.trans h3) k
    simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hk ⊢
    linear_combination -hk - (schurComplement2 A B C *ᵥ z) k * hs2
  have hs_ne : s ≠ 0 := fun hs0 ↦ zero_ne_one (by rwa [hs0, mul_zero] at hs2)
  have hz0 : z = 0 := isUnit_mulVec_eq_zero hS₂
    ((smul_eq_zero.mp hS₂z).resolve_left (mul_ne_zero hs_ne hμs))
  have hy0 : y = 0 := by rw [hy_rel, hz0, mulVec_zero, mulVec_zero]
  have hx0 : x = 0 := by
    rw [hy0, mulVec_zero, mulVec_zero] at hx_rel
    exact (smul_eq_zero.mp hx_rel).resolve_left (sub_ne_zero.mpr hμ1)
  rw [hx0, hy0, hz0, vec3_zero]

private lemma xieLi3_reduce {A : Matrix n n ℂ} {B : Matrix m n ℂ} {C : Matrix l m ℂ}
    (hA : IsUnit A) {μ : ℂ} (hμ1 : μ ≠ 1) {x : n → ℂ} {y : m → ℂ} {z : l → ℂ}
    (hAv : threeBlockSaddleMatrix A B C *ᵥ vec3 x y z =
      μ • (xieLiPrecond3 A B C *ᵥ vec3 x y z)) :
    x = -(A⁻¹ *ᵥ (Bᵀ *ᵥ y)) ∧ (2 * μ - 1) • (schurComplement1 A B *ᵥ y) = -(Cᵀ *ᵥ z) ∧
      C *ᵥ y = -(μ • (schurComplement2 A B C *ᵥ z)) := by
  rw [threeBlockSaddleMatrix_mulVec_vec3, xieLiPrecond3_def, fromBlocks3_mulVec_vec3,
    vec3_smul, vec3_ext_iff] at hAv
  simp only [zero_mulVec, neg_mulVec, add_zero, zero_add, smul_neg] at hAv
  obtain ⟨h1, h2, h3⟩ := hAv
  have h1' : (μ - 1) • (A *ᵥ x + Bᵀ *ᵥ y) = 0 := by rw [sub_smul, one_smul, ← h1, sub_self]
  have hAx_eq :=
    eq_neg_of_add_eq_zero_left ((smul_eq_zero.mp h1').resolve_left (sub_ne_zero.mpr hμ1))
  have hx_eq : x = -(A⁻¹ *ᵥ (Bᵀ *ᵥ y)) := by rw [← inv_mulVec_mulVec hA x, hAx_eq, mulVec_neg]
  have hBx_eq : B *ᵥ x = -(schurComplement1 A B *ᵥ y) := by
    rw [hx_eq, mulVec_neg, mulVec_inv_transpose_mulVec]
  refine ⟨hx_eq, ?_, h3⟩
  ext j; have hj := congrFun h2 j; have hBxj := congrFun hBx_eq j
  simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hj hBxj ⊢
  linear_combination hj - (1 - μ) * hBxj

end WithFintypeL
end ComplexBlockAlgebra
end XieLiAlgebraicHelpers

section XieLiSpectra
variable {n m l : Type*} [Fintype n] [Fintype m] [Fintype l]
variable [DecidableEq n] [DecidableEq m] [DecidableEq l]

private lemma isUnit_schur12_map_ofReal
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {C : Matrix l m ℝ}
    (hA : A.PosDef) (hB : B.HasFullRowRank) (hC : C.HasFullRowRank) :
    IsUnit (A.map Complex.ofReal) ∧
      IsUnit (schurComplement1 (A.map Complex.ofReal) (B.map Complex.ofReal)) ∧
      IsUnit (schurComplement2 (A.map Complex.ofReal) (B.map Complex.ofReal)
        (C.map Complex.ofReal)) := by
  refine ⟨isUnit_map_ofReal_iff.mpr hA.isUnit, ?_, ?_⟩
  · rw [← map_ofReal_schurComplement1 hA.isUnit]
    exact isUnit_map_ofReal_iff.mpr (hA.isUnit_schurComplement1 hB)
  · rw [← map_ofReal_schurComplement2 hA.isUnit (hA.isUnit_schurComplement1 hB)]
    exact isUnit_map_ofReal_iff.mpr (hA.isUnit_schurComplement2 hB hC)

private lemma mem_spectrum_inv_mul_map_ofReal_vec3_iff
    {P M : Matrix ((n ⊕ m) ⊕ l) ((n ⊕ m) ⊕ l) ℝ} (hP : IsUnit P) {μ : ℂ} :
    μ ∈ spectrum ℂ ((P⁻¹ * M).map Complex.ofReal) ↔
      ∃ (x : n → ℂ) (y : m → ℂ) (z : l → ℂ), vec3 x y z ≠ 0 ∧
        (M.map Complex.ofReal) *ᵥ vec3 x y z = μ • ((P.map Complex.ofReal) *ᵥ vec3 x y z) := by
  rw [map_ofReal_mul, ← inv_map_ofReal hP, mem_spectrum_iff_exists_mulVec_eq_smul]
  have hPC : IsUnit (P.map Complex.ofReal) := isUnit_map_ofReal_iff.mpr hP
  refine ⟨fun ⟨v, hv, h⟩ ↦ ⟨_, _, _, by rwa [vec3_surjective v], ?_⟩,
    fun ⟨x, y, z, hv, h⟩ ↦ ⟨vec3 x y z, hv, ?_⟩⟩
  · rw [vec3_surjective v]; have hmul := congrArg ((P.map Complex.ofReal) *ᵥ ·) h
    rwa [← mulVec_mulVec, mulVec_inv_mulVec hPC, mulVec_smul] at hmul
  · have hmul := congrArg ((P.map Complex.ofReal)⁻¹ *ᵥ ·) h
    rwa [mulVec_mulVec, mulVec_smul, inv_mulVec_mulVec hPC] at hmul

private lemma one_mem_spectrum_of_first_col [Nonempty n]
    {P : Matrix ((n ⊕ m) ⊕ l) ((n ⊕ m) ⊕ l) ℝ} (hP : IsUnit P)
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {C : Matrix l m ℝ}
    (hcol : ∀ x : n → ℂ, (P.map Complex.ofReal) *ᵥ vec3 x 0 0 =
      vec3 ((A.map Complex.ofReal) *ᵥ x) ((B.map Complex.ofReal) *ᵥ x) 0) :
    (1 : ℂ) ∈ spectrum ℂ ((P⁻¹ * threeBlockSaddleMatrix A B C).map Complex.ofReal) := by
  rw [mem_spectrum_inv_mul_map_ofReal_vec3_iff hP]
  refine ⟨fun _ ↦ 1, 0, 0, by simp only [ne_eq, vec3_eq_zero_iff, const_one_ne_zero, false_and,
    not_false_eq_true], ?_⟩
  rw [one_smul, hcol, map_ofReal_threeBlockSaddleMatrix, threeBlockSaddleMatrix_mulVec_vec3]
  simp only [mulVec_zero, add_zero]

/-- **Exact spectrum of $\mathcal{P}_1^{-1} \mathcal{A}$**: when `n` is nonempty, `A` is positive
definite, and `B`, `C` have full row rank, `(xieLiPrecond1 A B C)⁻¹ * threeBlockSaddleMatrix A B C`
has complex spectrum `{1}`. -/
theorem spectrum_xieLiPrecond1_inv_mul [Nonempty n]
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {C : Matrix l m ℝ}
    (hA : A.PosDef) (hB : B.HasFullRowRank) (hC : C.HasFullRowRank) :
    spectrum ℂ (((xieLiPrecond1 A B C)⁻¹ * threeBlockSaddleMatrix A B C).map Complex.ofReal) =
      {1} := by
  have hP₁ : IsUnit (xieLiPrecond1 A B C) := isUnit_xieLiPrecond1 hA hB hC
  obtain ⟨hAC, hS₁C, hS₂C⟩ := isUnit_schur12_map_ofReal hA hB hC
  refine Set.Subset.antisymm (fun μ hμ ↦ ?_) (Set.singleton_subset_iff.mpr ?_)
  · rw [Set.mem_singleton_iff]; by_contra hμ1
    obtain ⟨x, y, z, hv, hAv⟩ := (mem_spectrum_inv_mul_map_ofReal_vec3_iff hP₁).mp hμ
    rw [map_ofReal_threeBlockSaddleMatrix, map_ofReal_xieLiPrecond1 hA hB C, xieLiPrecond1_def,
      threeBlockSaddleMatrix_mulVec_vec3, fromBlocks3_mulVec_vec3, vec3_smul, vec3_ext_iff] at hAv
    simp only [zero_mulVec, neg_mulVec, add_zero, zero_add, ← sub_eq_add_neg] at hAv
    exact hv (xieLi12_vec3_eq_zero hAC hS₁C hS₂C hμ1 (sub_ne_zero.mpr hμ1) (mul_one 1)
      hAv.1 hAv.2.1 (by simpa only [one_mul] using hAv.2.2))
  · refine one_mem_spectrum_of_first_col hP₁ fun x ↦ ?_
    rw [map_ofReal_xieLiPrecond1 hA hB C, xieLiPrecond1_def, fromBlocks3_mulVec_vec3]
    simp only [mulVec_zero, zero_mulVec, add_zero]

/-- **Exact spectrum of $\mathcal{P}_2^{-1} \mathcal{A}$**: when `n` and `l` are nonempty, `A` is
positive definite, and `B`, `C` have full row rank, `(xieLiPrecond2 A B C)⁻¹ *
threeBlockSaddleMatrix A B C` has complex spectrum `{1, -1}`. -/
theorem spectrum_xieLiPrecond2_inv_mul [Nonempty n] [Nonempty l]
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {C : Matrix l m ℝ}
    (hA : A.PosDef) (hB : B.HasFullRowRank) (hC : C.HasFullRowRank) :
    spectrum ℂ (((xieLiPrecond2 A B C)⁻¹ * threeBlockSaddleMatrix A B C).map Complex.ofReal) =
      {1, -1} := by
  have hP₂ : IsUnit (xieLiPrecond2 A B C) := isUnit_xieLiPrecond2 hA hB hC
  obtain ⟨hAC, hS₁C, hS₂C⟩ := isUnit_schur12_map_ofReal hA hB hC
  refine Set.Subset.antisymm (fun μ hμ ↦ ?_) fun μ hμ ↦ ?_
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    by_contra hnot; push Not at hnot; obtain ⟨hμ1, hμ_neg1⟩ := hnot
    obtain ⟨x, y, z, hv, hAv⟩ := (mem_spectrum_inv_mul_map_ofReal_vec3_iff hP₂).mp hμ
    rw [map_ofReal_threeBlockSaddleMatrix, map_ofReal_xieLiPrecond2 hA hB C, xieLiPrecond2_def,
      threeBlockSaddleMatrix_mulVec_vec3, fromBlocks3_mulVec_vec3, vec3_smul, vec3_ext_iff] at hAv
    simp only [zero_mulVec, neg_mulVec, add_zero, zero_add] at hAv
    exact hv (xieLi12_vec3_eq_zero hAC hS₁C hS₂C hμ1 (sub_ne_zero.mpr hμ_neg1) (by norm_num)
      hAv.1 (by simpa only [sub_eq_add_neg] using hAv.2.1)
      (by simpa only [neg_one_mul, neg_smul, smul_neg] using hAv.2.2))
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hμ
    rcases hμ with rfl | rfl
    · refine one_mem_spectrum_of_first_col hP₂ fun x ↦ ?_
      rw [map_ofReal_xieLiPrecond2 hA hB C, xieLiPrecond2_def, fromBlocks3_mulVec_vec3]
      simp only [mulVec_zero, zero_mulVec, add_zero]
    · rw [mem_spectrum_inv_mul_map_ofReal_vec3_iff hP₂]
      let z₀ : l → ℂ := fun _ ↦ 1
      let y₀ : m → ℂ := (schurComplement1 (A.map Complex.ofReal) (B.map Complex.ofReal))⁻¹ *ᵥ
        ((C.map Complex.ofReal)ᵀ *ᵥ z₀)
      let x₀ : n → ℂ := (-(1 : ℂ) / 2) • ((A.map Complex.ofReal)⁻¹ *ᵥ
        ((B.map Complex.ofReal)ᵀ *ᵥ y₀))
      refine ⟨x₀, y₀, z₀, by simp only [z₀, ne_eq, vec3_eq_zero_iff, const_one_ne_zero, and_false,
        not_false_eq_true], ?_⟩
      rw [map_ofReal_threeBlockSaddleMatrix, map_ofReal_xieLiPrecond2 hA hB C, xieLiPrecond2_def,
        threeBlockSaddleMatrix_mulVec_vec3, fromBlocks3_mulVec_vec3, vec3_smul, vec3_ext_iff]
      simp only [x₀, y₀, zero_mulVec, neg_mulVec, add_zero, mulVec_smul,
        mulVec_inv_mulVec hAC, mulVec_inv_transpose_mulVec, mulVec_inv_mulVec hS₁C,
        schurComplement1_schurComplement1]
      exact ⟨by ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring,
        by ext j; simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring,
        by rw [smul_zero, zero_add, neg_one_smul, neg_neg]⟩

/-- **Spectral inclusion for $\mathcal{P}_3^{-1} \mathcal{A}$**: when `A` is positive definite and
`B`, `C` have full row rank, every complex eigenvalue of
`(xieLiPrecond3 A B C)⁻¹ * threeBlockSaddleMatrix A B C` lies in `{1, 1 / 2, -1 / 2}`. -/
theorem spectrum_xieLiPrecond3_inv_mul_subset
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {C : Matrix l m ℝ}
    (hA : A.PosDef) (hB : B.HasFullRowRank) (hC : C.HasFullRowRank) :
    spectrum ℂ (((xieLiPrecond3 A B C)⁻¹ * threeBlockSaddleMatrix A B C).map Complex.ofReal) ⊆
      {1, (1 : ℂ) / 2, -(1 : ℂ) / 2} := by
  intro μ hμ; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  by_contra hnot; push Not at hnot; obtain ⟨hμ1, hμ_half, hμ_nhalf⟩ := hnot
  obtain ⟨hAC, hS₁C, hS₂C⟩ := isUnit_schur12_map_ofReal hA hB hC
  obtain ⟨x, y, z, hv, hAv⟩ :=
    (mem_spectrum_inv_mul_map_ofReal_vec3_iff (isUnit_xieLiPrecond3 hA hB hC)).mp hμ
  rw [map_ofReal_threeBlockSaddleMatrix, map_ofReal_xieLiPrecond3 hA hB C] at hAv
  obtain ⟨hx_eq, hS₁y, h3⟩ := xieLi3_reduce hAC hμ1 hAv
  have hy_rel : (2 * μ - 1) • y =
      -((schurComplement1 (A.map Complex.ofReal) (B.map Complex.ofReal))⁻¹ *ᵥ
        ((C.map Complex.ofReal)ᵀ *ᵥ z)) := by
    have hmul := congrArg
      ((schurComplement1 (A.map Complex.ofReal) (B.map Complex.ofReal))⁻¹ *ᵥ ·) hS₁y
    rwa [mulVec_smul, inv_mulVec_mulVec hS₁C, mulVec_neg] at hmul
  have hCy_rel : (2 * μ - 1) • ((C.map Complex.ofReal) *ᵥ y) =
      -(schurComplement2 (A.map Complex.ofReal) (B.map Complex.ofReal)
        (C.map Complex.ofReal) *ᵥ z) := by
    have hmul := congrArg ((C.map Complex.ofReal) *ᵥ ·) hy_rel
    rwa [mulVec_smul, mulVec_neg, mulVec_schur1_inv_transpose_mulVec] at hmul
  have hS₂z : ((μ - 1) * (2 * μ + 1)) • (schurComplement2 (A.map Complex.ofReal)
      (B.map Complex.ofReal) (C.map Complex.ofReal) *ᵥ z) = 0 := by
    ext k; have hk := congrFun hCy_rel k; have h3k := congrFun h3 k
    simp only [Pi.neg_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hk h3k ⊢
    linear_combination -hk + (2 * μ - 1) * h3k
  have h2mu_add : 2 * μ + 1 ≠ 0 := fun h0 ↦ hμ_nhalf (by linear_combination (1 / 2 : ℂ) * h0)
  have hz0 : z = 0 := isUnit_mulVec_eq_zero hS₂C
    ((smul_eq_zero.mp hS₂z).resolve_left (mul_ne_zero (sub_ne_zero.mpr hμ1) h2mu_add))
  have h2mu_sub : 2 * μ - 1 ≠ 0 := fun h0 ↦ hμ_half (by linear_combination (1 / 2 : ℂ) * h0)
  have hy0 : y = 0 := by
    rw [hz0, mulVec_zero, mulVec_zero, neg_zero] at hy_rel
    exact (smul_eq_zero.mp hy_rel).resolve_left h2mu_sub
  have hx0 : x = 0 := by rw [hx_eq, hy0, mulVec_zero, mulVec_zero, neg_zero]
  exact hv (by rw [hx0, hy0, hz0, vec3_zero])

/-- `1` belongs to the complex spectrum of
`(xieLiPrecond3 A B C)⁻¹ * threeBlockSaddleMatrix A B C` when `n` is nonempty. -/
theorem one_mem_spectrum_xieLiPrecond3_inv_mul [Nonempty n]
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {C : Matrix l m ℝ}
    (hA : A.PosDef) (hB : B.HasFullRowRank) (hC : C.HasFullRowRank) :
    (1 : ℂ) ∈ spectrum ℂ (((xieLiPrecond3 A B C)⁻¹ * threeBlockSaddleMatrix A B C).map
      Complex.ofReal) := by
  refine one_mem_spectrum_of_first_col (isUnit_xieLiPrecond3 hA hB hC) fun x ↦ ?_
  rw [map_ofReal_xieLiPrecond3 hA hB C, xieLiPrecond3_def, fromBlocks3_mulVec_vec3]
  simp only [mulVec_zero, zero_mulVec, add_zero]

/-- `-1 / 2` belongs to the complex spectrum of
`(xieLiPrecond3 A B C)⁻¹ * threeBlockSaddleMatrix A B C` when `l` is nonempty. -/
theorem neg_half_mem_spectrum_xieLiPrecond3_inv_mul [Nonempty l]
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {C : Matrix l m ℝ}
    (hA : A.PosDef) (hB : B.HasFullRowRank) (hC : C.HasFullRowRank) :
    -(1 : ℂ) / 2 ∈ spectrum ℂ (((xieLiPrecond3 A B C)⁻¹ * threeBlockSaddleMatrix A B C).map
      Complex.ofReal) := by
  rw [mem_spectrum_inv_mul_map_ofReal_vec3_iff (isUnit_xieLiPrecond3 hA hB hC)]
  obtain ⟨hAC, hS₁C, _⟩ := isUnit_schur12_map_ofReal hA hB hC
  let z₀ : l → ℂ := fun _ ↦ 1
  let y₀ : m → ℂ := ((1 : ℂ) / 2) •
    ((schurComplement1 (A.map Complex.ofReal) (B.map Complex.ofReal))⁻¹ *ᵥ
      ((C.map Complex.ofReal)ᵀ *ᵥ z₀))
  let x₀ : n → ℂ := -((A.map Complex.ofReal)⁻¹ *ᵥ ((B.map Complex.ofReal)ᵀ *ᵥ y₀))
  refine ⟨x₀, y₀, z₀, by simp only [z₀, ne_eq, vec3_eq_zero_iff, const_one_ne_zero, and_false,
    not_false_eq_true], ?_⟩
  rw [map_ofReal_threeBlockSaddleMatrix, map_ofReal_xieLiPrecond3 hA hB C, xieLiPrecond3_def,
    threeBlockSaddleMatrix_mulVec_vec3, fromBlocks3_mulVec_vec3, vec3_smul, vec3_ext_iff]
  simp only [x₀, y₀, zero_mulVec, neg_mulVec, add_zero, mulVec_neg, mulVec_smul,
    mulVec_inv_mulVec hAC, mulVec_inv_transpose_mulVec, mulVec_inv_mulVec hS₁C,
    schurComplement1_schurComplement1]
  exact ⟨by ext i; simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring,
    by ext j; simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring,
    by module⟩

/-- `1 / 2` belongs to the complex spectrum of
`(xieLiPrecond3 A B C)⁻¹ * threeBlockSaddleMatrix A B C` iff `Fintype.card l < Fintype.card m`. -/
theorem half_mem_spectrum_xieLiPrecond3_inv_mul_iff
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {C : Matrix l m ℝ}
    (hA : A.PosDef) (hB : B.HasFullRowRank) (hC : C.HasFullRowRank) :
    (1 : ℂ) / 2 ∈ spectrum ℂ (((xieLiPrecond3 A B C)⁻¹ * threeBlockSaddleMatrix A B C).map
      Complex.ofReal) ↔ Fintype.card l < Fintype.card m := by
  rw [mem_spectrum_inv_mul_map_ofReal_vec3_iff (isUnit_xieLiPrecond3 hA hB hC)]
  obtain ⟨hAC, _, hS₂C⟩ := isUnit_schur12_map_ofReal hA hB hC
  have hrn : Fintype.card l + Module.finrank ℝ (LinearMap.ker C.mulVecLin) = Fintype.card m := by
    have h := LinearMap.finrank_range_add_finrank_ker C.mulVecLin
    rwa [LinearMap.range_eq_top.mpr (hasFullRowRank_def C |>.mp hC), finrank_top,
      Module.finrank_pi, Module.finrank_pi] at h
  refine ⟨fun ⟨x, y, z, hv, hAv⟩ ↦ ?_, fun hlt ↦ ?_⟩
  · rw [map_ofReal_threeBlockSaddleMatrix, map_ofReal_xieLiPrecond3 hA hB C] at hAv
    obtain ⟨hx_eq, hS₁y, h3⟩ := xieLi3_reduce hAC (by norm_num : ((1 : ℂ) / 2) ≠ 1) hAv
    have hCz0 : (C.map Complex.ofReal)ᵀ *ᵥ z = 0 := by
      have h21 : (2 * ((1 : ℂ) / 2) - 1) = 0 := by norm_num
      rw [h21, zero_smul] at hS₁y; exact neg_eq_zero.mp hS₁y.symm
    have hS₂z0 : schurComplement2 (A.map Complex.ofReal) (B.map Complex.ofReal)
        (C.map Complex.ofReal) *ᵥ z = 0 := by
      rw [← mulVec_schur1_inv_transpose_mulVec, hCz0, mulVec_zero, mulVec_zero]
    have hz0 : z = 0 := isUnit_mulVec_eq_zero hS₂C hS₂z0
    have hCy0 : (C.map Complex.ofReal) *ᵥ y = 0 := by rw [h3, hz0, mulVec_zero, smul_zero, neg_zero]
    have hy_ne : y ≠ 0 := fun hy0 ↦ hv (by
      have hx0 : x = 0 := by rw [hx_eq, hy0, mulVec_zero, mulVec_zero, neg_zero]
      rw [hx0, hy0, hz0, vec3_zero])
    let yre : m → ℝ := fun j ↦ (y j).re; let yim : m → ℝ := fun j ↦ (y j).im
    have hre_ker : yre ∈ LinearMap.ker C.mulVecLin := LinearMap.mem_ker.mpr (by
      ext k
      simpa only [mulVecLin_apply, mulVec, dotProduct, map_apply, Complex.re_sum,
        Complex.re_ofReal_mul, Pi.zero_apply, Complex.zero_re, yre] using
        congrArg Complex.re (congrFun hCy0 k))
    have him_ker : yim ∈ LinearMap.ker C.mulVecLin := LinearMap.mem_ker.mpr (by
      ext k
      simpa only [mulVecLin_apply, mulVec, dotProduct, map_apply, Complex.im_sum,
        Complex.im_ofReal_mul, Pi.zero_apply, Complex.zero_im, yim] using
        congrArg Complex.im (congrFun hCy0 k))
    have hker_nt : Nontrivial (LinearMap.ker C.mulVecLin) := by
      rcases eq_or_ne yre 0 with hre0 | hre0
      · have him0 : yim ≠ 0 := fun him0 ↦
          hy_ne (funext fun j ↦ Complex.ext (congrFun hre0 j) (congrFun him0 j))
        exact ⟨⟨⟨yim, him_ker⟩, 0, Subtype.coe_ne_coe.mp him0⟩⟩
      · exact ⟨⟨⟨yre, hre_ker⟩, 0, Subtype.coe_ne_coe.mp hre0⟩⟩
    have hpos_ker : 0 < Module.finrank ℝ (LinearMap.ker C.mulVecLin) := Module.finrank_pos
    omega
  · have hpos_ker : 0 < Module.finrank ℝ (LinearMap.ker C.mulVecLin) := by omega
    obtain ⟨⟨y₀, hy₀_ker⟩, hy₀_ne⟩ :=
      (Module.finrank_pos_iff_exists_ne_zero (R := ℝ)).mp hpos_ker
    have hy₀ : y₀ ≠ 0 := Subtype.coe_ne_coe.mpr hy₀_ne
    have hCy₀_real : C *ᵥ y₀ = 0 := LinearMap.mem_ker.mp hy₀_ker
    let y : m → ℂ := Complex.ofReal ∘ y₀
    have hy : y ≠ 0 := let ⟨j, hj⟩ := Function.ne_iff.mp hy₀
      fun hy0 ↦ hj (Complex.ofReal_eq_zero.mp (congrFun hy0 j))
    have hCy : (C.map Complex.ofReal) *ᵥ y = 0 := by
      ext k
      simpa only [y, Function.comp_apply, mulVec, dotProduct, map_apply, Complex.ofReal_sum,
        Complex.ofReal_mul, Pi.zero_apply, Complex.ofReal_zero] using
        congrArg Complex.ofReal (congrFun hCy₀_real k)
    let x : n → ℂ := -((A.map Complex.ofReal)⁻¹ *ᵥ ((B.map Complex.ofReal)ᵀ *ᵥ y))
    refine ⟨x, y, 0, by simp only [ne_eq, vec3_eq_zero_iff, hy, false_and, and_false,
      not_false_eq_true], ?_⟩
    rw [map_ofReal_threeBlockSaddleMatrix, map_ofReal_xieLiPrecond3 hA hB C, xieLiPrecond3_def,
      threeBlockSaddleMatrix_mulVec_vec3, fromBlocks3_mulVec_vec3, vec3_smul, vec3_ext_iff]
    simp only [x, zero_mulVec, mulVec_zero, neg_mulVec, add_zero, neg_zero, smul_zero, mulVec_neg,
      mulVec_inv_mulVec hAC, mulVec_inv_transpose_mulVec, hCy]
    exact ⟨by ext i; simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring,
      by ext j; simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring, trivial⟩

/-- When `Fintype.card l = Fintype.card m` and `n`, `l` are nonempty, the complex spectrum of
`(xieLiPrecond3 A B C)⁻¹ * threeBlockSaddleMatrix A B C` equals `{1, -1 / 2}`. -/
theorem spectrum_xieLiPrecond3_inv_mul_eq_of_card_eq [Nonempty n] [Nonempty l]
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {C : Matrix l m ℝ}
    (hA : A.PosDef) (hB : B.HasFullRowRank) (hC : C.HasFullRowRank)
    (hcard : Fintype.card l = Fintype.card m) :
    spectrum ℂ (((xieLiPrecond3 A B C)⁻¹ * threeBlockSaddleMatrix A B C).map Complex.ofReal) =
      {1, -(1 : ℂ) / 2} := by
  refine Set.Subset.antisymm (fun μ hμ ↦ ?_) fun μ hμ ↦ ?_
  · have hmem := spectrum_xieLiPrecond3_inv_mul_subset hA hB hC hμ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem ⊢
    rcases hmem with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact False.elim
        ((Nat.ne_of_lt ((half_mem_spectrum_xieLiPrecond3_inv_mul_iff hA hB hC).mp hμ)) hcard)
    · exact Or.inr rfl
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hμ
    exact hμ.elim (fun h ↦ h ▸ one_mem_spectrum_xieLiPrecond3_inv_mul hA hB hC)
      (fun h ↦ h ▸ neg_half_mem_spectrum_xieLiPrecond3_inv_mul hA hB hC)

/-- When `Fintype.card l < Fintype.card m` and `n`, `l` are nonempty, the complex spectrum of
`(xieLiPrecond3 A B C)⁻¹ * threeBlockSaddleMatrix A B C` equals `{1, 1 / 2, -1 / 2}`. -/
theorem spectrum_xieLiPrecond3_inv_mul_eq_of_card_lt [Nonempty n] [Nonempty l]
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {C : Matrix l m ℝ}
    (hA : A.PosDef) (hB : B.HasFullRowRank) (hC : C.HasFullRowRank)
    (hlt : Fintype.card l < Fintype.card m) :
    spectrum ℂ (((xieLiPrecond3 A B C)⁻¹ * threeBlockSaddleMatrix A B C).map Complex.ofReal) =
      {1, (1 : ℂ) / 2, -(1 : ℂ) / 2} := by
  refine Set.Subset.antisymm (spectrum_xieLiPrecond3_inv_mul_subset hA hB hC) fun μ hμ ↦ ?_
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hμ
  rcases hμ with rfl | rfl | rfl
  · exact one_mem_spectrum_xieLiPrecond3_inv_mul hA hB hC
  · exact (half_mem_spectrum_xieLiPrecond3_inv_mul_iff hA hB hC).mpr hlt
  · exact neg_half_mem_spectrum_xieLiPrecond3_inv_mul hA hB hC

/-- Concrete `Fin 1` witness demonstrating that the eigenvalue sets of $\mathcal{P}_2^{-1}
\mathcal{A}$ and $\mathcal{P}_3^{-1} \mathcal{A}$ are transposed in Section 1 (line 165). -/
theorem exists_xieLiPrecond2_xieLiPrecond3_swapped_eigenvalues :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let C : Matrix (Fin 1) (Fin 1) ℝ := 1
    A.PosDef ∧ B.HasFullRowRank ∧ C.HasFullRowRank ∧
      (-1 : ℂ) ∈ spectrum ℂ (((xieLiPrecond2 A B C)⁻¹ * threeBlockSaddleMatrix A B C).map
        Complex.ofReal) ∧
      (-1 : ℂ) ∉ ({(1 : ℂ) / 2, -(1 : ℂ) / 2, 1} : Set ℂ) ∧
      -(1 : ℂ) / 2 ∈ spectrum ℂ (((xieLiPrecond3 A B C)⁻¹ * threeBlockSaddleMatrix A B C).map
        Complex.ofReal) ∧
      -(1 : ℂ) / 2 ∉ ({(1 : ℂ), -1} : Set ℂ) := by
  dsimp only
  set A : Matrix (Fin 1) (Fin 1) ℝ := 1
  set B : Matrix (Fin 1) (Fin 1) ℝ := 1
  set C : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hA : A.PosDef := PosDef.one
  have hB : B.HasFullRowRank := hasFullRowRank_iff_surjective_mulVec.mpr fun y ↦ ⟨y, one_mulVec y⟩
  have hC : C.HasFullRowRank := hasFullRowRank_iff_surjective_mulVec.mpr fun y ↦ ⟨y, one_mulVec y⟩
  have hmem2 : (-1 : ℂ) ∈ spectrum ℂ (((xieLiPrecond2 A B C)⁻¹ *
      threeBlockSaddleMatrix A B C).map Complex.ofReal) := by
    rw [spectrum_xieLiPrecond2_inv_mul hA hB hC]; exact Set.mem_insert_of_mem 1 rfl
  have hmem3 : -(1 : ℂ) / 2 ∈ spectrum ℂ (((xieLiPrecond3 A B C)⁻¹ *
      threeBlockSaddleMatrix A B C).map Complex.ofReal) :=
    neg_half_mem_spectrum_xieLiPrecond3_inv_mul hA hB hC
  refine ⟨hA, hB, hC, hmem2, ?_, hmem3, ?_⟩ <;> norm_num

end XieLiSpectra

section RankDeficiencySingularity
variable {n m l : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- Over `ℝ`, if `A` is positive definite and `B` has full row rank, then `schurComplement2 A B C`
is symmetric positive semidefinite for any matrix `C`. -/
theorem posSemidef_schurComplement2 [Finite l] {A : Matrix n n ℝ} {B : Matrix m n ℝ}
    (hA : A.PosDef) (hB : B.HasFullRowRank) (C : Matrix l m ℝ) :
    (schurComplement2 A B C).PosSemidef := by
  rw [schurComplement2_def]
  have hS₁ : (schurComplement1 A B)⁻¹.PosSemidef := (hA.posDef_schurComplement1 hB).inv.posSemidef
  simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
    hS₁.conjTranspose_mul_mul_same Cᵀ

/-- If `C` does not have full row rank, then `schurComplement2 A B C` is not a unit. -/
theorem not_isUnit_schurComplement2_of_not_hasFullRowRank [Fintype l] [DecidableEq l]
    {R : Type*} [CommRing R] (A : Matrix n n R) (B : Matrix m n R) {C : Matrix l m R}
    (hC : ¬ C.HasFullRowRank) : ¬ IsUnit (schurComplement2 A B C) := by
  intro ⟨u, hu⟩
  apply hC; rw [hasFullRowRank_iff_surjective_mulVec]; intro z
  refine ⟨((schurComplement1 A B)⁻¹ * Cᵀ) *ᵥ ((↑u⁻¹ : Matrix l l R) *ᵥ z), ?_⟩
  rw [mulVec_mulVec, ← Matrix.mul_assoc, ← schurComplement2_def, ← hu, mulVec_mulVec,
    Units.mul_inv, one_mulVec]

/-- If `C` does not have full row rank, then `Papers.arxiv_2201_11282.blockDiagPrecond2 A B C` is
singular. -/
theorem not_isUnit_blockDiagPrecond2_of_not_hasFullRowRank [Fintype l] [DecidableEq l]
    {R : Type*} [CommRing R] (A : Matrix n n R) (B : Matrix m n R) {C : Matrix l m R}
    (hC : ¬ C.HasFullRowRank) : ¬ IsUnit (blockDiagPrecond2 A B C) := by
  rw [blockDiagPrecond2_def, isUnit_fromBlocks3_diagonal_iff]
  exact fun ⟨_, _, hS₂⟩ ↦ not_isUnit_schurComplement2_of_not_hasFullRowRank A B hC hS₂

/-- If `C` does not have full row rank, then `Papers.arxiv_2201_11282.xieLiPrecond1 A B C` is
singular. -/
theorem not_isUnit_xieLiPrecond1_of_not_hasFullRowRank [Fintype l] [DecidableEq l]
    {R : Type*} [CommRing R] (A : Matrix n n R) (B : Matrix m n R) {C : Matrix l m R}
    (hC : ¬ C.HasFullRowRank) : ¬ IsUnit (xieLiPrecond1 A B C) := by
  rw [xieLiPrecond1_def, fromBlocks3_def, fromCols_zero, isUnit_fromBlocks_zero₂₁]
  exact fun ⟨_, hS₂⟩ ↦ not_isUnit_schurComplement2_of_not_hasFullRowRank A B hC hS₂

/-- Rank-deficiency singularity of $\mathcal{P}_{D2}$ and $\mathcal{P}_1$ (Section 3, Example 3):
when `A` is positive definite, `B` has full row rank, and `C` fails to have full row rank,
`schurComplement2 A B C` is positive semidefinite and singular, and both `blockDiagPrecond2 A B C`
and `xieLiPrecond1 A B C` are singular. -/
theorem schurComplement2_posSemidef_and_singular_of_not_hasFullRowRank [Fintype l] [DecidableEq l]
    {A : Matrix n n ℝ} {B : Matrix m n ℝ} {C : Matrix l m ℝ}
    (hA : A.PosDef) (hB : B.HasFullRowRank) (hC : ¬ C.HasFullRowRank) :
    (schurComplement2 A B C).PosSemidef ∧
      ¬ IsUnit (schurComplement2 A B C) ∧
      ¬ IsUnit (blockDiagPrecond2 A B C) ∧
      ¬ IsUnit (xieLiPrecond1 A B C) :=
  ⟨posSemidef_schurComplement2 hA hB C,
    not_isUnit_schurComplement2_of_not_hasFullRowRank A B hC,
    not_isUnit_blockDiagPrecond2_of_not_hasFullRowRank A B hC,
    not_isUnit_xieLiPrecond1_of_not_hasFullRowRank A B hC⟩

end RankDeficiencySingularity

end Papers.arxiv_2201_11282

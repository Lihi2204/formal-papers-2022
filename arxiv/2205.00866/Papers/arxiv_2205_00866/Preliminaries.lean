module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jia-Bao Liu, Lu-Lu Fang, Qian Zheng,
   Xin-Bei Peng, "The Laplacians, Kirchhoff index and complexity of linear M\"obius and cylinder
   octagonal-quadrilateral networks", arXiv:2205.00866 (v1), https://arxiv.org/abs/2205.00866.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ElectricalNetwork.MatrixResistance
public import PaperLib.Combinatorics.SpectralGraph.LaplacianEnergyLike.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2205_00866.Defs

import PaperLib.Combinatorics.MatrixTree.Laplacian
import PaperLib.LinearAlgebra.Matrix.SymmetricEigenPoly
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Preliminaries: Block Decomposition, Spectral Formulas, and Cycle Graph Invariants

Spectral decomposition formulas, Kirchhoff index and spanning-tree complexity identities, and
cycle-graph formulas under standard Lean axioms for finite simple graphs with involutive
automorphisms.

## Main declarations

- **Involutive automorphism block decomposition**:
  - `Papers.arxiv_2205_00866.involutionDecompP`, `transpose_involutionDecompP`,
    `transpose_mul_involutionDecompP`, `involutionDecompP_mul_transpose`
  - `Papers.arxiv_2205_00866.involutionBlockMatrix`, `involutionBlockLA`, `involutionBlockLS`,
    `transpose_involutionDecompP_mul_involutionBlockMatrix_mul`, `charpoly_involutionBlockMatrix`,
    `charpoly_lapMatrix_of_involutive_aut`
  - `Papers.arxiv_2205_00866.charpoly_fromBlocks_symm_pair`, `symmPairDecompP`,
    `transpose_symmPairDecompP_mul_fromBlocks_mul`, `posSemidef_of_posSemidef_fromBlocks_symm_pair`
- **Ascending Laplacian eigenvalues and Gutman–Mohar formula**:
  - `Papers.arxiv_2205_00866.lapEigenvaluesAsc`, `monotone_lapEigenvaluesAsc`,
    `lapEigenvaluesAsc_nonneg`, `lapEigenvaluesAsc_zero_eq_zero`,
    `lapEigenvaluesAsc_pos_of_connected`
  - `Papers.arxiv_2205_00866.kirchhoffIndex_eq_card_mul_sum_inv_lapEigenvaluesAsc`
  - `Papers.arxiv_2205_00866.hermitianPseudoInverse_fromBlocks_zero`,
    `trace_hermitianPseudoInverse_fromBlocks_symm_pair`,
    `kirchhoffIndex_of_lapMatrix_eq_fromBlocks_symm_pair`
- **Spanning-tree complexity eigenvalue product and lower-index witness**:
  - `Papers.arxiv_2205_00866.complexity_eq_inv_card_mul_prod_lapEigenvaluesAsc`,
    `prod_univ_lapEigenvaluesAsc_eq_zero`, `lemma2_3_literal_product_counterexample`
- **Cycle graph Laplacian spectrum, Kirchhoff index, and complexity**:
  - `Papers.arxiv_2205_00866.roots_charpoly_lapMatrix_cycleGraph`,
    `spectrum_lapMatrix_cycleGraph`
  - `Papers.arxiv_2205_00866.kirchhoffIndex_cycleGraph`,
    `trace_hermitianPseudoInverse_lapMatrix_cycleGraph`
  - `Papers.arxiv_2205_00866.complexity_cycleGraph`, `prod_pos_lapEigenvaluesAsc_cycleGraph`

## Source correspondence

- `arXiv:2205.00866v1`, Section 2, Equations (2.2)–(2.4) and Lemma 2.1: orthogonal block
  diagonalization and characteristic-polynomial factorization under an involutive graph
  automorphism (`involutionDecompP`, `charpoly_involutionBlockMatrix`,
  `charpoly_lapMatrix_of_involutive_aut`, `charpoly_fromBlocks_symm_pair`).
- `arXiv:2205.00866v1`, Section 2, Lemma 2.2: Gutman–Mohar Kirchhoff index formula in terms of
  nonzero Laplacian eigenvalues (`kirchhoffIndex_eq_card_mul_sum_inv_lapEigenvaluesAsc`).
- `arXiv:2205.00866v1`, Section 2, Lemma 2.3: spanning-tree complexity formula via the product of
  nonzero Laplacian eigenvalues (`complexity_eq_inv_card_mul_prod_lapEigenvaluesAsc`).
- `arXiv:2205.00866v1`, Section 2, Lemma 2.4: Laplacian spectrum and Kirchhoff index of the cycle
  graph $C_n$ (`spectrum_lapMatrix_cycleGraph`, `roots_charpoly_lapMatrix_cycleGraph`,
  `kirchhoffIndex_cycleGraph`).

## Formalization Notes

- In `arXiv:2205.00866v1`, Section 2, Lemma 2.3 writes the spanning-tree product with lower index
  $i = 1$ ($\frac{1}{n}\prod_{i=1}^{n} \mu_i$). Under the paper's convention $0 = \mu_1 < \mu_2
  \le \cdots \le \mu_n$, the $i = 1$ factor vanishes identically
  (`prod_univ_lapEigenvaluesAsc_eq_zero` and `lemma2_3_literal_product_counterexample` on $C_3$),
  whereas Section 3 applies the standard product over $i = 2, \dots, n$, formalized in
  `complexity_eq_inv_card_mul_prod_lapEigenvaluesAsc`.
-/

@[expose] public section

open Polynomial
open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2205_00866

/-! ### 1. Involutive Automorphism Block Decomposition and Characteristic Polynomials -/

private def block3 {V₀ K R : Type*}
    (M00 : Matrix V₀ V₀ R) (M01 M02 : Matrix V₀ K R)
    (M10 M20 : Matrix K V₀ R) (M11 M12 M21 M22 : Matrix K K R) :
    Matrix ((V₀ ⊕ K) ⊕ K) ((V₀ ⊕ K) ⊕ K) R :=
  Matrix.of fun i j ↦
    match i, j with
    | .inl (.inl x), .inl (.inl y) => M00 x y
    | .inl (.inl x), .inl (.inr y) => M01 x y
    | .inl (.inl x), .inr y => M02 x y
    | .inl (.inr x), .inl (.inl y) => M10 x y
    | .inl (.inr x), .inl (.inr y) => M11 x y
    | .inl (.inr x), .inr y => M12 x y
    | .inr x, .inl (.inl y) => M20 x y
    | .inr x, .inl (.inr y) => M21 x y
    | .inr x, .inr y => M22 x y

private lemma block3_mul {V₀ K R : Type*} [Fintype V₀] [Fintype K] [NonUnitalNonAssocSemiring R]
    (A00 : Matrix V₀ V₀ R) (A01 A02 : Matrix V₀ K R)
    (A10 A20 : Matrix K V₀ R) (A11 A12 A21 A22 : Matrix K K R)
    (B00 : Matrix V₀ V₀ R) (B01 B02 : Matrix V₀ K R)
    (B10 B20 : Matrix K V₀ R) (B11 B12 B21 B22 : Matrix K K R) :
    block3 A00 A01 A02 A10 A20 A11 A12 A21 A22 *
        block3 B00 B01 B02 B10 B20 B11 B12 B21 B22 =
      block3
        (A00 * B00 + A01 * B10 + A02 * B20)
        (A00 * B01 + A01 * B11 + A02 * B21)
        (A00 * B02 + A01 * B12 + A02 * B22)
        (A10 * B00 + A11 * B10 + A12 * B20)
        (A20 * B00 + A21 * B10 + A22 * B20)
        (A10 * B01 + A11 * B11 + A12 * B21)
        (A10 * B02 + A11 * B12 + A12 * B22)
        (A20 * B01 + A21 * B11 + A22 * B21)
        (A20 * B02 + A21 * B12 + A22 * B22) := by
  ext ((i | i) | i) ((j | j) | j) <;>
    simp [block3, Matrix.mul_apply, Fintype.sum_sum_type, add_assoc]

private lemma block3_one (V₀ K R : Type*) [DecidableEq V₀] [DecidableEq K] [Zero R] [One R] :
    block3 (1 : Matrix V₀ V₀ R) 0 0 0 0 (1 : Matrix K K R) 0 0 (1 : Matrix K K R) = 1 := by
  ext ((i | i) | i) ((j | j) | j) <;> simp [block3, Matrix.one_apply]

/-- Orthogonal block-transformation matrix on `(V₀ ⊕ K) ⊕ K` fixing `V₀` and forming normalized
sums and differences across the two `K` blocks. -/
noncomputable def involutionDecompP (V₀ K : Type*) [DecidableEq V₀] [DecidableEq K] :
    Matrix ((V₀ ⊕ K) ⊕ K) ((V₀ ⊕ K) ⊕ K) ℝ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks (1 : Matrix V₀ V₀ ℝ) 0 0 ((1 / Real.sqrt 2) • (1 : Matrix K K ℝ)))
    (Matrix.of (Sum.elim (0 : Matrix V₀ K ℝ) ((1 / Real.sqrt 2) • (1 : Matrix K K ℝ))))
    (Matrix.of fun i ↦
      Sum.elim ((0 : Matrix K V₀ ℝ) i) (((1 / Real.sqrt 2) • (1 : Matrix K K ℝ)) i))
    (-(1 / Real.sqrt 2) • (1 : Matrix K K ℝ))

/-- Definitional expansion of `involutionDecompP`. -/
theorem involutionDecompP_def (V₀ K : Type*) [DecidableEq V₀] [DecidableEq K] :
    involutionDecompP V₀ K =
      Matrix.fromBlocks
        (Matrix.fromBlocks (1 : Matrix V₀ V₀ ℝ) 0 0 ((1 / Real.sqrt 2) • (1 : Matrix K K ℝ)))
        (Matrix.of (Sum.elim (0 : Matrix V₀ K ℝ) ((1 / Real.sqrt 2) • (1 : Matrix K K ℝ))))
        (Matrix.of fun i ↦
          Sum.elim ((0 : Matrix K V₀ ℝ) i) (((1 / Real.sqrt 2) • (1 : Matrix K K ℝ)) i))
        (-(1 / Real.sqrt 2) • (1 : Matrix K K ℝ)) := rfl

private lemma involutionDecompP_eq_block3 (V₀ K : Type*) [DecidableEq V₀] [DecidableEq K] :
    involutionDecompP V₀ K =
      block3 (1 : Matrix V₀ V₀ ℝ) 0 0 0 0
        ((1 / Real.sqrt 2) • (1 : Matrix K K ℝ)) ((1 / Real.sqrt 2) • (1 : Matrix K K ℝ))
        ((1 / Real.sqrt 2) • (1 : Matrix K K ℝ)) (-(1 / Real.sqrt 2) • (1 : Matrix K K ℝ)) := by
  ext ((i | i) | i) ((j | j) | j) <;> rfl

private lemma inv_sqrt_two_sq : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
  rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private lemma two_mul_inv_sqrt_two :
    (1 / Real.sqrt 2 : ℝ) + (1 / Real.sqrt 2 : ℝ) = Real.sqrt 2 := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  apply mul_right_cancel₀ h2
  rw [add_mul, div_mul_cancel₀ _ h2, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- The block transformation matrix `involutionDecompP V₀ K` is symmetric. -/
theorem transpose_involutionDecompP (V₀ K : Type*) [DecidableEq V₀] [DecidableEq K] :
    (involutionDecompP V₀ K)ᵀ = involutionDecompP V₀ K := by
  rw [involutionDecompP_eq_block3]
  ext ((i | i) | i) ((j | j) | j) <;>
    simp [block3, Matrix.transpose_apply, Matrix.one_apply, eq_comm]

private lemma block3_congr {V₀ K R : Type*}
    {A00 B00 : Matrix V₀ V₀ R} {A01 B01 A02 B02 : Matrix V₀ K R}
    {A10 B10 A20 B20 : Matrix K V₀ R} {A11 B11 A12 B12 A21 B21 A22 B22 : Matrix K K R}
    (h00 : A00 = B00) (h01 : A01 = B01) (h02 : A02 = B02)
    (h10 : A10 = B10) (h20 : A20 = B20) (h11 : A11 = B11)
    (h12 : A12 = B12) (h21 : A21 = B21) (h22 : A22 = B22) :
    block3 A00 A01 A02 A10 A20 A11 A12 A21 A22 =
      block3 B00 B01 B02 B10 B20 B11 B12 B21 B22 := by
  subst h00 h01 h02 h10 h20 h11 h12 h21 h22; rfl

/-- Left orthogonality `(involutionDecompP V₀ K)ᵀ * involutionDecompP V₀ K = 1`. -/
theorem transpose_mul_involutionDecompP (V₀ K : Type*) [Fintype V₀] [DecidableEq V₀]
    [Fintype K] [DecidableEq K] :
    (involutionDecompP V₀ K)ᵀ * involutionDecompP V₀ K = 1 := by
  rw [transpose_involutionDecompP, involutionDecompP_eq_block3, block3_mul, ← block3_one V₀ K ℝ]
  set s : ℝ := 1 / Real.sqrt 2
  have hsq : s ^ 2 = (1 / 2 : ℝ) := by rw [sq, inv_sqrt_two_sq]
  refine block3_congr (by simp) (by simp) (by simp) (by simp) (by simp) ?_ (by ext; simp)
    (by ext; simp) ?_
  · ext i j
    simp only [Matrix.mul_zero, Algebra.mul_smul_comm, mul_one, zero_add, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs
    · ring_nf; rw [hsq]; ring
    · ring
  · ext i j
    simp only [Matrix.mul_zero, Algebra.mul_smul_comm, mul_one, zero_add, neg_smul, mul_neg,
      smul_neg, neg_neg, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs
    · ring_nf; rw [hsq]; ring
    · ring

/-- Right orthogonality `involutionDecompP V₀ K * (involutionDecompP V₀ K)ᵀ = 1`. -/
theorem involutionDecompP_mul_transpose (V₀ K : Type*) [Fintype V₀] [DecidableEq V₀]
    [Fintype K] [DecidableEq K] :
    involutionDecompP V₀ K * (involutionDecompP V₀ K)ᵀ = 1 := by
  rw [transpose_involutionDecompP]
  have h := transpose_mul_involutionDecompP V₀ K
  rwa [transpose_involutionDecompP] at h

/-- Symmetric-orbit 3-by-3 block matrix on `(V₀ ⊕ K) ⊕ K` invariant under swapping the two `K`
summands while fixing `V₀`. -/
def involutionBlockMatrix {V₀ K : Type*}
    (L00 : Matrix V₀ V₀ ℝ) (L01 : Matrix V₀ K ℝ) (L10 : Matrix K V₀ ℝ)
    (L11 L12 : Matrix K K ℝ) : Matrix ((V₀ ⊕ K) ⊕ K) ((V₀ ⊕ K) ⊕ K) ℝ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks L00 L01 L10 L11)
    (Matrix.of (Sum.elim L01 L12))
    (Matrix.of fun i ↦ Sum.elim (L10 i) (L12 i))
    L11

/-- Definitional expansion of `involutionBlockMatrix`. -/
theorem involutionBlockMatrix_def {V₀ K : Type*}
    (L00 : Matrix V₀ V₀ ℝ) (L01 : Matrix V₀ K ℝ) (L10 : Matrix K V₀ ℝ)
    (L11 L12 : Matrix K K ℝ) :
    involutionBlockMatrix L00 L01 L10 L11 L12 =
      Matrix.fromBlocks
        (Matrix.fromBlocks L00 L01 L10 L11)
        (Matrix.of (Sum.elim L01 L12))
        (Matrix.of fun i ↦ Sum.elim (L10 i) (L12 i))
        L11 := rfl

/-- Symmetric-subspace `(V₀ ⊕ K) × (V₀ ⊕ K)` block matrix `L_A` arising from the involutive block
decomposition. -/
noncomputable def involutionBlockLA {V₀ K : Type*}
    (L00 : Matrix V₀ V₀ ℝ) (L01 : Matrix V₀ K ℝ) (L10 : Matrix K V₀ ℝ)
    (L11 L12 : Matrix K K ℝ) : Matrix (V₀ ⊕ K) (V₀ ⊕ K) ℝ :=
  Matrix.fromBlocks L00 (Real.sqrt 2 • L01) (Real.sqrt 2 • L10) (L11 + L12)

/-- Definitional expansion of `involutionBlockLA`. -/
theorem involutionBlockLA_def {V₀ K : Type*}
    (L00 : Matrix V₀ V₀ ℝ) (L01 : Matrix V₀ K ℝ) (L10 : Matrix K V₀ ℝ)
    (L11 L12 : Matrix K K ℝ) :
    involutionBlockLA L00 L01 L10 L11 L12 =
      Matrix.fromBlocks L00 (Real.sqrt 2 • L01) (Real.sqrt 2 • L10) (L11 + L12) := rfl

/-- Antisymmetric-subspace `K × K` block matrix `L_S = L_{11} - L_{12}` arising from the
involutive block decomposition. -/
def involutionBlockLS {K : Type*} (L11 L12 : Matrix K K ℝ) : Matrix K K ℝ :=
  L11 - L12

/-- Definitional expansion of `involutionBlockLS`. -/
theorem involutionBlockLS_def {K : Type*} (L11 L12 : Matrix K K ℝ) :
    involutionBlockLS L11 L12 = L11 - L12 := rfl

private lemma involutionBlockMatrix_eq_block3 {V₀ K : Type*}
    (L00 : Matrix V₀ V₀ ℝ) (L01 : Matrix V₀ K ℝ) (L10 : Matrix K V₀ ℝ)
    (L11 L12 : Matrix K K ℝ) :
    involutionBlockMatrix L00 L01 L10 L11 L12 =
      block3 L00 L01 L01 L10 L10 L11 L12 L12 L11 := by
  ext ((i | i) | i) ((j | j) | j) <;> rfl

private lemma fromBlocks_involutionBlockLA_LS_eq_block3 {V₀ K : Type*}
    (L00 : Matrix V₀ V₀ ℝ) (L01 : Matrix V₀ K ℝ) (L10 : Matrix K V₀ ℝ)
    (L11 L12 : Matrix K K ℝ) :
    Matrix.fromBlocks (involutionBlockLA L00 L01 L10 L11 L12) 0 0
        (involutionBlockLS L11 L12) =
      block3 L00 (Real.sqrt 2 • L01) 0 (Real.sqrt 2 • L10) 0 (L11 + L12) 0 0 (L11 - L12) := by
  ext ((i | i) | i) ((j | j) | j) <;> rfl

/-- Orthogonal block diagonalization of `involutionBlockMatrix` by `involutionDecompP`. -/
theorem transpose_involutionDecompP_mul_involutionBlockMatrix_mul
    {V₀ K : Type*} [Fintype V₀] [DecidableEq V₀] [Fintype K] [DecidableEq K]
    (L00 : Matrix V₀ V₀ ℝ) (L01 : Matrix V₀ K ℝ) (L10 : Matrix K V₀ ℝ)
    (L11 L12 : Matrix K K ℝ) :
    (involutionDecompP V₀ K)ᵀ * involutionBlockMatrix L00 L01 L10 L11 L12 *
        involutionDecompP V₀ K =
      Matrix.fromBlocks (involutionBlockLA L00 L01 L10 L11 L12) 0 0
        (involutionBlockLS L11 L12) := by
  rw [transpose_involutionDecompP, involutionDecompP_eq_block3, involutionBlockMatrix_eq_block3,
    fromBlocks_involutionBlockLA_LS_eq_block3]
  set s : ℝ := 1 / Real.sqrt 2
  have hs : s * s = (1 / 2 : ℝ) := inv_sqrt_two_sq
  have hsq : s ^ 2 = (1 / 2 : ℝ) := by rw [sq, hs]
  have h2s : s + s = Real.sqrt 2 := two_mul_inv_sqrt_two
  rw [block3_mul, block3_mul]
  refine block3_congr (by simp) ?_ (by ext; simp) ?_ (by ext; simp) ?_ ?_ ?_ ?_
  · ext i j; simp [← h2s, add_mul]
  · ext i j; simp [← h2s, add_mul]
  · ext i j
    simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, Matrix.smul_mul, Matrix.mul_smul,
      one_mul, mul_one, smul_add, smul_smul, hs, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  · ext i j
    simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, Matrix.smul_mul, Matrix.mul_smul,
      one_mul, mul_one, smul_add, smul_smul, Matrix.add_apply, Matrix.smul_apply,
      Matrix.zero_apply, smul_eq_mul]
    ring
  · ext i j
    simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, Matrix.smul_mul, Matrix.mul_smul,
      one_mul, mul_one, smul_add, smul_smul, Matrix.add_apply, Matrix.smul_apply,
      Matrix.zero_apply, smul_eq_mul]
    ring
  · ext i j
    simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, Matrix.smul_mul, Matrix.mul_smul,
      one_mul, mul_one, smul_add, smul_smul, hs, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul]
    ring_nf
    rw [hsq]
    ring

/-- Characteristic-polynomial factorization of `involutionBlockMatrix` into the product of the
characteristic polynomials of `involutionBlockLA` and `involutionBlockLS`. -/
theorem charpoly_involutionBlockMatrix
    {V₀ K : Type*} [Fintype V₀] [DecidableEq V₀] [Fintype K] [DecidableEq K]
    (L00 : Matrix V₀ V₀ ℝ) (L01 : Matrix V₀ K ℝ) (L10 : Matrix K V₀ ℝ)
    (L11 L12 : Matrix K K ℝ) :
    (involutionBlockMatrix L00 L01 L10 L11 L12).charpoly =
      (involutionBlockLA L00 L01 L10 L11 L12).charpoly *
        (involutionBlockLS L11 L12).charpoly := by
  have hconj := transpose_involutionDecompP_mul_involutionBlockMatrix_mul L00 L01 L10 L11 L12
  have hchar :
      ((involutionDecompP V₀ K)ᵀ * involutionBlockMatrix L00 L01 L10 L11 L12 *
        involutionDecompP V₀ K).charpoly =
      (involutionBlockMatrix L00 L01 L10 L11 L12).charpoly := by
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, involutionDecompP_mul_transpose, one_mul]
  rw [← hchar, hconj, Matrix.charpoly_fromBlocks_zero₁₂]

private lemma lapMatrix_apply_aut_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ϖ : G ≃g G) (u v : V) :
    G.lapMatrix ℝ (ϖ u) (ϖ v) = G.lapMatrix ℝ u v := by
  simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply,
    Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply, ϖ.injective.eq_iff, ϖ.map_rel_iff]
  by_cases huv : u = v
  · subst huv; simp [ϖ.degree_eq]
  · simp [huv]

/-- Graph-level Laplacian characteristic-polynomial factorization for a finite simple graph `G`
equipped with an automorphism `ϖ` and vertex decomposition `e : V ≃ (V₀ ⊕ K) ⊕ K` fixing `V₀`
and swapping the two copies of `K`. -/
theorem charpoly_lapMatrix_of_involutive_aut
    {V V₀ K : Type*} [Fintype V] [DecidableEq V] [Fintype V₀] [DecidableEq V₀]
    [Fintype K] [DecidableEq K] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ϖ : G ≃g G) (e : V ≃ (V₀ ⊕ K) ⊕ K)
    (hfix : ∀ x : V₀, e (ϖ (e.symm (.inl (.inl x)))) = .inl (.inl x))
    (hswap₁ : ∀ k : K, e (ϖ (e.symm (.inl (.inr k)))) = .inr k)
    (hswap₂ : ∀ k : K, e (ϖ (e.symm (.inr k))) = .inl (.inr k)) :
    let L := Matrix.reindex e e (G.lapMatrix ℝ)
    let L00 := L.submatrix (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inl)
    let L01 := L.submatrix (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inr)
    let L10 := L.submatrix (Sum.inl ∘ Sum.inr) (Sum.inl ∘ Sum.inl)
    let L11 := L.submatrix (Sum.inl ∘ Sum.inr) (Sum.inl ∘ Sum.inr)
    let L12 := L.submatrix (Sum.inl ∘ Sum.inr) Sum.inr
    (G.lapMatrix ℝ).charpoly =
      (involutionBlockLA L00 L01 L10 L11 L12).charpoly *
        (involutionBlockLS L11 L12).charpoly := by
  intro L L00 L01 L10 L11 L12
  have hfix' : ∀ x : V₀, ϖ (e.symm (.inl (.inl x))) = e.symm (.inl (.inl x)) :=
    fun x ↦ e.injective (by simp [hfix x])
  have hswap₁' : ∀ k : K, ϖ (e.symm (.inl (.inr k))) = e.symm (.inr k) :=
    fun k ↦ e.injective (by simp [hswap₁ k])
  have hswap₂' : ∀ k : K, ϖ (e.symm (.inr k)) = e.symm (.inl (.inr k)) :=
    fun k ↦ e.injective (by simp [hswap₂ k])
  have hL : L = involutionBlockMatrix L00 L01 L10 L11 L12 := by
    ext ((i | i) | i) ((j | j) | j)
    · rfl
    · rfl
    · change G.lapMatrix ℝ (e.symm (.inl (.inl i))) (e.symm (.inr j)) =
        G.lapMatrix ℝ (e.symm (.inl (.inl i))) (e.symm (.inl (.inr j)))
      rw [← lapMatrix_apply_aut_eq G ϖ, hfix', hswap₂']
    · rfl
    · rfl
    · rfl
    · change G.lapMatrix ℝ (e.symm (.inr i)) (e.symm (.inl (.inl j))) =
        G.lapMatrix ℝ (e.symm (.inl (.inr i))) (e.symm (.inl (.inl j)))
      rw [← lapMatrix_apply_aut_eq G ϖ, hswap₂', hfix']
    · change G.lapMatrix ℝ (e.symm (.inr i)) (e.symm (.inl (.inr j))) =
        G.lapMatrix ℝ (e.symm (.inl (.inr i))) (e.symm (.inr j))
      rw [← lapMatrix_apply_aut_eq G ϖ, hswap₂', hswap₁']
    · change G.lapMatrix ℝ (e.symm (.inr i)) (e.symm (.inr j)) =
        G.lapMatrix ℝ (e.symm (.inl (.inr i))) (e.symm (.inl (.inr j)))
      rw [← lapMatrix_apply_aut_eq G ϖ, hswap₂', hswap₂']
  rw [← Matrix.charpoly_reindex e (G.lapMatrix ℝ)]
  change L.charpoly = _
  rw [hL, charpoly_involutionBlockMatrix]

/-- Fixed-point-free 2-by-2 symmetric-pair block characteristic polynomial identity over any
commutative ring: `charpoly [[A, B], [B, A]] = charpoly (A + B) * charpoly (A - B)`. -/
theorem charpoly_fromBlocks_symm_pair {K R : Type*} [Fintype K] [DecidableEq K] [CommRing R]
    (A B : Matrix K K R) :
    (Matrix.fromBlocks A B B A).charpoly = (A + B).charpoly * (A - B).charpoly := by
  let S : Matrix (K ⊕ K) (K ⊕ K) R := Matrix.fromBlocks 1 0 1 1
  let Sinv : Matrix (K ⊕ K) (K ⊕ K) R := Matrix.fromBlocks 1 0 (-1) 1
  have hSS : S * Sinv = 1 := by simp [S, Sinv, Matrix.fromBlocks_multiply]
  have htri : Sinv * Matrix.fromBlocks A B B A * S = Matrix.fromBlocks (A + B) B 0 (A - B) := by
    simp [S, Sinv, Matrix.fromBlocks_multiply, sub_eq_add_neg, add_comm]
  have hchar : (Sinv * Matrix.fromBlocks A B B A * S).charpoly =
      (Matrix.fromBlocks A B B A).charpoly := by
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hSS, one_mul]
  rw [← hchar, htri, Matrix.charpoly_fromBlocks_zero₂₁]

/-- Orthogonal 2-by-2 block matrix on `K ⊕ K` diagonalizing `Matrix.fromBlocks A B B A`. -/
noncomputable def symmPairDecompP (K : Type*) [DecidableEq K] : Matrix (K ⊕ K) (K ⊕ K) ℝ :=
  Matrix.fromBlocks
    ((1 / Real.sqrt 2) • (1 : Matrix K K ℝ)) ((1 / Real.sqrt 2) • (1 : Matrix K K ℝ))
    ((1 / Real.sqrt 2) • (1 : Matrix K K ℝ)) (-(1 / Real.sqrt 2) • (1 : Matrix K K ℝ))

/-- Definitional expansion of `symmPairDecompP`. -/
theorem symmPairDecompP_def (K : Type*) [DecidableEq K] :
    symmPairDecompP K =
      Matrix.fromBlocks
        ((1 / Real.sqrt 2) • (1 : Matrix K K ℝ)) ((1 / Real.sqrt 2) • (1 : Matrix K K ℝ))
        ((1 / Real.sqrt 2) • (1 : Matrix K K ℝ)) (-(1 / Real.sqrt 2) • (1 : Matrix K K ℝ)) := rfl

/-- `symmPairDecompP K` is symmetric. -/
theorem transpose_symmPairDecompP (K : Type*) [DecidableEq K] :
    (symmPairDecompP K)ᵀ = symmPairDecompP K := by
  ext (i | i) (j | j) <;>
    simp [symmPairDecompP_def, Matrix.transpose_apply, Matrix.one_apply, eq_comm]

/-- Left orthogonality `(symmPairDecompP K)ᵀ * symmPairDecompP K = 1`. -/
theorem transpose_mul_symmPairDecompP (K : Type*) [Fintype K] [DecidableEq K] :
    (symmPairDecompP K)ᵀ * symmPairDecompP K = 1 := by
  rw [transpose_symmPairDecompP, symmPairDecompP_def, Matrix.fromBlocks_multiply,
    ← Matrix.fromBlocks_one]
  set s : ℝ := 1 / Real.sqrt 2
  have hsq : s ^ 2 = (1 / 2 : ℝ) := by rw [sq, inv_sqrt_two_sq]
  congr 1
  · ext i j
    simp only [Algebra.mul_smul_comm, mul_one, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    split_ifs
    · ring_nf; rw [hsq]; ring
    · ring
  · ext i j; simp
  · ext i j; simp
  · ext i j
    simp only [Algebra.mul_smul_comm, mul_one, neg_smul, mul_neg, smul_neg, neg_neg,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs
    · ring_nf; rw [hsq]; ring
    · ring

/-- Right orthogonality `symmPairDecompP K * (symmPairDecompP K)ᵀ = 1`. -/
theorem symmPairDecompP_mul_transpose (K : Type*) [Fintype K] [DecidableEq K] :
    symmPairDecompP K * (symmPairDecompP K)ᵀ = 1 := by
  rw [transpose_symmPairDecompP]
  have h := transpose_mul_symmPairDecompP K
  rwa [transpose_symmPairDecompP] at h

/-- Orthogonal block diagonalization on `K ⊕ K`:
`(symmPairDecompP K)ᵀ * fromBlocks A B B A * symmPairDecompP K = fromBlocks (A + B) 0 0 (A - B)`. -/
theorem transpose_symmPairDecompP_mul_fromBlocks_mul {K : Type*} [Fintype K] [DecidableEq K]
    (A B : Matrix K K ℝ) :
    (symmPairDecompP K)ᵀ * Matrix.fromBlocks A B B A * symmPairDecompP K =
      Matrix.fromBlocks (A + B) 0 0 (A - B) := by
  rw [transpose_symmPairDecompP, symmPairDecompP_def]
  set s : ℝ := 1 / Real.sqrt 2
  have hs : s * s = (1 / 2 : ℝ) := inv_sqrt_two_sq
  have hsq : s ^ 2 = (1 / 2 : ℝ) := by rw [sq, hs]
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  congr 1
  · ext i j
    simp only [Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, smul_add, smul_smul, hs,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  · ext i j
    simp only [Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, smul_add, smul_smul,
      Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
    ring
  · ext i j
    simp only [Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, smul_add, smul_smul,
      Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
    ring
  · ext i j
    simp only [Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, smul_add, smul_smul, hs,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring_nf
    rw [hsq]
    ring

/-- If `Matrix.fromBlocks A B B A` is positive semidefinite over `ℝ`, then both `A + B` and
`A - B` are positive semidefinite. -/
theorem posSemidef_of_posSemidef_fromBlocks_symm_pair {K : Type*} [Finite K]
    {A B : Matrix K K ℝ} (h : (Matrix.fromBlocks A B B A).PosSemidef) :
    (A + B).PosSemidef ∧ (A - B).PosSemidef := by
  have := Fintype.ofFinite K
  have hA : A.IsHermitian := by
    ext i j
    have hij := congrFun (congrFun h.isHermitian.eq (.inl i)) (.inl j)
    simpa [Matrix.conjTranspose_apply] using hij
  have hB : B.IsHermitian := by
    ext i j
    have hij := congrFun (congrFun h.isHermitian.eq (.inr i)) (.inl j)
    simpa [Matrix.conjTranspose_apply] using hij
  refine ⟨Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hA.add hB) fun x ↦ ?_,
    Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hA.sub hB) fun x ↦ ?_⟩
  · rw [star_trivial]
    have hpos := h.dotProduct_mulVec_nonneg (Sum.elim x x)
    simp only [star_trivial, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      Matrix.dotProduct_block, ← Matrix.add_mulVec] at hpos
    rw [show (B + A) *ᵥ x = (A + B) *ᵥ x by rw [add_comm]] at hpos
    linarith
  · rw [star_trivial]
    have hpos := h.dotProduct_mulVec_nonneg (Sum.elim x (-x))
    simp only [star_trivial, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      Matrix.dotProduct_block, Matrix.mulVec_neg, dotProduct_add, dotProduct_neg,
      neg_dotProduct] at hpos
    simp only [Matrix.sub_mulVec, dotProduct_sub]
    linarith

/-! ### 2. Ascending Laplacian Eigenvalues and Gutman–Mohar Kirchhoff Formula -/

/-- Ascending real combinatorial Laplacian eigenvalues $\mu_0(G) \le \mu_1(G) \le \dots \le
\mu_{|V|-1}(G)$ of a finite simple graph `G`. -/
noncomputable def lapEigenvaluesAsc {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : Fin (Fintype.card V)) : ℝ :=
  PaperLib.SimpleGraph.lapMatrixEigenvalues G k.rev

/-- Definitional expansion of `lapEigenvaluesAsc`. -/
theorem lapEigenvaluesAsc_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : Fin (Fintype.card V)) :
    lapEigenvaluesAsc G k = PaperLib.SimpleGraph.lapMatrixEigenvalues G k.rev := rfl

/-- `lapEigenvaluesAsc G` is monotone nondecreasing. -/
theorem monotone_lapEigenvaluesAsc {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Monotone (lapEigenvaluesAsc G) :=
  fun _ _ hab ↦ PaperLib.SimpleGraph.lapMatrixEigenvalues_antitone G (Fin.rev_le_rev.mpr hab)

/-- Every ascending Laplacian eigenvalue is nonnegative. -/
theorem lapEigenvaluesAsc_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : Fin (Fintype.card V)) :
    0 ≤ lapEigenvaluesAsc G k :=
  PaperLib.SimpleGraph.lapMatrixEigenvalues_nonneg G k.rev

/-- On any nonempty finite vertex type, the smallest Laplacian eigenvalue vanishes. -/
theorem lapEigenvaluesAsc_zero_eq_zero {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    lapEigenvaluesAsc G ⟨0, Fintype.card_pos⟩ = 0 := by
  rw [lapEigenvaluesAsc_def]
  have hrev : (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card V)).rev =
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩ := by
    ext; simp [Fin.rev]
  rw [hrev]
  exact PaperLib.SimpleGraph.last_lapEigenvalue_eq_zero G

/-- For a connected finite simple graph `G`, every ascending Laplacian eigenvalue of index `0 < k`
is strictly positive. -/
theorem lapEigenvaluesAsc_pos_of_connected {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    (k : Fin (Fintype.card V)) (hk : 0 < k.val) :
    0 < lapEigenvaluesAsc G k := by
  classical
  have : Nonempty V := hG.nonempty
  have hker : Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (G.lapMatrix ℝ))) = 1 := by
    rw [← G.card_connectedComponent_eq_finrank_ker_toLin'_lapMatrix]
    refine Fintype.card_eq_one_iff.mpr ⟨G.connectedComponentMk (Classical.arbitrary V), fun c ↦ ?_⟩
    induction c using SimpleGraph.ConnectedComponent.ind with
    | h v => exact SimpleGraph.ConnectedComponent.eq.mpr (hG.preconnected _ _)
  have hrn := (Matrix.toLin' (G.lapMatrix ℝ)).finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card ℝ, hker] at hrn
  have hrank : (G.lapMatrix ℝ).rank = Fintype.card V - 1 := by
    change Module.finrank ℝ (LinearMap.range (Matrix.toLin' (G.lapMatrix ℝ))) = Fintype.card V - 1
    omega
  let hH := G.isHermitian_lapMatrix (R := ℝ)
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  have hcard_nz :
      (Finset.univ.filter fun j : Fin (Fintype.card V) ↦
        PaperLib.SimpleGraph.lapMatrixEigenvalues G j ≠ 0).card =
        Fintype.card V - 1 := by
    have hr := hH.rank_eq_card_non_zero_eigs
    rw [hrank, Fintype.card_subtype] at hr
    rw [hr]
    refine Finset.card_bij (fun j _ ↦ e j) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      simpa [PaperLib.SimpleGraph.lapMatrixEigenvalues_def, Matrix.IsHermitian.eigenvalues, e]
        using hj
    · intro v hv
      refine ⟨e.symm v, ?_, e.apply_symm_apply v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      simpa [PaperLib.SimpleGraph.lapMatrixEigenvalues_def, Matrix.IsHermitian.eigenvalues, e]
        using hv
  by_contra hnpos
  have hk0 : lapEigenvaluesAsc G k = 0 :=
    le_antisymm (le_of_not_gt hnpos) (lapEigenvaluesAsc_nonneg G k)
  let lastIdx : Fin (Fintype.card V) :=
    ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩
  have hrev_ne : k.rev ≠ lastIdx := by
    intro heq
    have hval := congrArg Fin.val heq
    simp only [Fin.val_rev, lastIdx] at hval
    omega
  have hsub_compl :
      Finset.univ.filter (fun j : Fin (Fintype.card V) ↦
        PaperLib.SimpleGraph.lapMatrixEigenvalues G j ≠ 0) ⊆
        (Finset.univ.erase lastIdx).erase k.rev := by
    intro j hj
    have hj_nz : PaperLib.SimpleGraph.lapMatrixEigenvalues G j ≠ 0 := (Finset.mem_filter.mp hj).2
    refine Finset.mem_erase.mpr ⟨fun hjk ↦ hj_nz (hjk ▸ hk0), Finset.mem_erase.mpr ⟨?_, ?_⟩⟩
    · exact fun hjl ↦ hj_nz (hjl ▸ PaperLib.SimpleGraph.last_lapEigenvalue_eq_zero G)
    · exact Finset.mem_univ j
  have hcard_le := Finset.card_le_card hsub_compl
  have hmem_rev : k.rev ∈ Finset.univ.erase lastIdx :=
    Finset.mem_erase.mpr ⟨hrev_ne, Finset.mem_univ _⟩
  rw [Finset.card_erase_of_mem hmem_rev, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin, hcard_nz] at hcard_le
  have hklt := k.isLt
  omega

/-- Gutman–Mohar eigenvalue formula: for a connected finite simple graph `G`, the Kirchhoff index
equals `|V|` times the sum of reciprocals of the nonzero Laplacian eigenvalues `μ_k` (`0 < k`). -/
theorem kirchhoffIndex_eq_card_mul_sum_inv_lapEigenvaluesAsc {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    G.kirchhoffIndex =
      (Fintype.card V : ℝ) *
        ∑ k ∈ Finset.univ.filter (fun k : Fin (Fintype.card V) ↦ 0 < k.val),
          (lapEigenvaluesAsc G k)⁻¹ := by
  have : Nonempty V := hG.nonempty
  rw [SimpleGraph.kirchhoffIndex_eq_card_mul_trace_hermitianPseudoInverse hG]
  congr 1
  let hH := G.isHermitian_lapMatrix (R := ℝ)
  rw [Matrix.hermitianPseudoInverse_def, hH.trace_cfc]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  have hsum1 : ∑ v : V, (hH.eigenvalues v)⁻¹ =
      ∑ j : Fin (Fintype.card V), (PaperLib.SimpleGraph.lapMatrixEigenvalues G j)⁻¹ := by
    refine (Fintype.sum_equiv e _ _ fun j ↦ ?_).symm
    simp [PaperLib.SimpleGraph.lapMatrixEigenvalues_def, Matrix.IsHermitian.eigenvalues, e]
  have hsum2 : ∑ j : Fin (Fintype.card V),
      (PaperLib.SimpleGraph.lapMatrixEigenvalues G j)⁻¹ =
      ∑ k : Fin (Fintype.card V), (lapEigenvaluesAsc G k)⁻¹ := by
    refine (Fintype.sum_equiv Fin.revPerm _ _ fun k ↦ ?_).symm
    simp [lapEigenvaluesAsc_def]
  rw [hsum1, hsum2]
  let k0 : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  have hfilt : Finset.univ.filter (fun k : Fin (Fintype.card V) ↦ 0 < k.val) =
      Finset.univ.erase k0 := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
    exact ⟨fun hk h ↦ by subst h; simp [k0] at hk,
      fun hk ↦ Nat.pos_of_ne_zero fun h0 ↦ hk (Fin.ext h0)⟩
  rw [hfilt, ← Finset.add_sum_erase _ _ (Finset.mem_univ k0),
    lapEigenvaluesAsc_zero_eq_zero G, inv_zero, zero_add]

/-- The Hermitian pseudoinverse of a block-diagonal Hermitian matrix `fromBlocks A 0 0 B` is the
block-diagonal matrix of Hermitian pseudoinverses. -/
theorem hermitianPseudoInverse_fromBlocks_zero {K₁ K₂ : Type*} [Fintype K₁] [DecidableEq K₁]
    [Fintype K₂] [DecidableEq K₂] {A : Matrix K₁ K₁ ℝ} {B : Matrix K₂ K₂ ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (Matrix.fromBlocks A 0 0 B).hermitianPseudoInverse =
      Matrix.fromBlocks A.hermitianPseudoInverse 0 0 B.hermitianPseudoInverse := by
  have hD : (Matrix.fromBlocks A 0 0 B).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, hA.eq, hB.eq,
      Matrix.conjTranspose_zero, Matrix.conjTranspose_zero]
  symm
  refine Matrix.eq_hermitianPseudoInverse_of_penrose hD ?_ ?_ ?_ ?_
  · simp [Matrix.fromBlocks_multiply, Matrix.mul_hermitianPseudoInverse_mul hA,
      Matrix.mul_hermitianPseudoInverse_mul hB]
  · simp [Matrix.fromBlocks_multiply, Matrix.hermitianPseudoInverse_mul_self_mul]
  · have hmul : Matrix.fromBlocks A 0 0 B *
        Matrix.fromBlocks A.hermitianPseudoInverse 0 0 B.hermitianPseudoInverse =
        Matrix.fromBlocks (A * A.hermitianPseudoInverse) 0 0
          (B * B.hermitianPseudoInverse) := by simp [Matrix.fromBlocks_multiply]
    rw [hmul, Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
      Matrix.conjTranspose_zero, (Matrix.isHermitian_mul_hermitianPseudoInverse A).eq,
      (Matrix.isHermitian_mul_hermitianPseudoInverse B).eq]
  · have hmul : Matrix.fromBlocks A.hermitianPseudoInverse 0 0 B.hermitianPseudoInverse *
        Matrix.fromBlocks A 0 0 B =
        Matrix.fromBlocks (A.hermitianPseudoInverse * A) 0 0
          (B.hermitianPseudoInverse * B) := by simp [Matrix.fromBlocks_multiply]
    rw [hmul, Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
      Matrix.conjTranspose_zero, (Matrix.isHermitian_hermitianPseudoInverse_mul A).eq,
      (Matrix.isHermitian_hermitianPseudoInverse_mul B).eq]

/-- For symmetric (Hermitian) blocks `A, B : Matrix K K ℝ`, the trace of the Hermitian
pseudoinverse of `Matrix.fromBlocks A B B A` equals the sum of the pseudoinverse traces of `A + B`
and `A - B`. -/
theorem trace_hermitianPseudoInverse_fromBlocks_symm_pair {K : Type*} [Fintype K] [DecidableEq K]
    {A B : Matrix K K ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (Matrix.fromBlocks A B B A).hermitianPseudoInverse.trace =
      (A + B).hermitianPseudoInverse.trace + (A - B).hermitianPseudoInverse.trace := by
  set M := Matrix.fromBlocks A B B A
  set D := Matrix.fromBlocks (A + B) 0 0 (A - B)
  set P := symmPairDecompP K
  have hM : M.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, hA.eq, hB.eq]
  have hD : D.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, (hA.add hB).eq, (hA.sub hB).eq,
      Matrix.conjTranspose_zero]
  have hPP : P * P = 1 := by
    have h := symmPairDecompP_mul_transpose K
    rwa [transpose_symmPairDecompP] at h
  have hinter : M * P = P * D := by
    have hconj := transpose_symmPairDecompP_mul_fromBlocks_mul A B
    rw [transpose_symmPairDecompP] at hconj
    calc M * P = 1 * (M * P) := (one_mul _).symm
      _ = (P * P) * (M * P) := by rw [hPP]
      _ = P * (P * M * P) := by simp only [Matrix.mul_assoc]
      _ = P * D := by rw [hconj]
  have hcfc : M.hermitianPseudoInverse * P = P * D.hermitianPseudoInverse := by
    simpa only [Matrix.hermitianPseudoInverse_def] using hM.cfc_mul_eq_mul_cfc hD hinter (·⁻¹)
  have hconj_pinv : M.hermitianPseudoInverse = P * D.hermitianPseudoInverse * P := by
    calc M.hermitianPseudoInverse = M.hermitianPseudoInverse * (P * P) := by rw [hPP, mul_one]
      _ = (M.hermitianPseudoInverse * P) * P := (Matrix.mul_assoc _ _ _).symm
      _ = P * D.hermitianPseudoInverse * P := by rw [hcfc]
  have htr_eq : M.hermitianPseudoInverse.trace = D.hermitianPseudoInverse.trace := by
    rw [hconj_pinv, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hPP, one_mul]
  rw [htr_eq, hermitianPseudoInverse_fromBlocks_zero (hA.add hB) (hB := hA.sub hB)]
  simp [Matrix.trace, Fintype.sum_sum_type]

/-- Trace of the Hermitian pseudoinverse of any real symmetric matrix as the sum of reciprocals of
its descending eigenvalues `eigenvalues₀`. -/
theorem trace_hermitianPseudoInverse_eq_sum_inv_eigenvalues₀ {K : Type*} [Fintype K]
    [DecidableEq K] {M : Matrix K K ℝ} (hM : M.IsHermitian) :
    M.hermitianPseudoInverse.trace = ∑ k : Fin (Fintype.card K), (hM.eigenvalues₀ k)⁻¹ := by
  rw [Matrix.hermitianPseudoInverse_def, hM.trace_cfc]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card K))
  refine (Fintype.sum_equiv e _ _ fun k ↦ ?_).symm
  simp [Matrix.IsHermitian.eigenvalues, e]

/-- Block-decomposed Kirchhoff index formula for a connected graph on `K ⊕ K` whose Laplacian has
symmetric-pair block form `Matrix.fromBlocks A B B A`. -/
theorem kirchhoffIndex_of_lapMatrix_eq_fromBlocks_symm_pair {K : Type*} [Fintype K]
    [DecidableEq K] {G : SimpleGraph (K ⊕ K)} [DecidableRel G.Adj] (hG : G.Connected)
    {A B : Matrix K K ℝ} (hlap : G.lapMatrix ℝ = Matrix.fromBlocks A B B A) :
    G.kirchhoffIndex =
      (Fintype.card (K ⊕ K) : ℝ) *
        ((A + B).hermitianPseudoInverse.trace + (A - B).hermitianPseudoInverse.trace) := by
  have hH : (Matrix.fromBlocks A B B A).IsHermitian := hlap ▸ G.isHermitian_lapMatrix (R := ℝ)
  have hA : A.IsHermitian := by
    ext i j
    have hij := congrFun (congrFun hH.eq (.inl i)) (.inl j)
    simpa [Matrix.conjTranspose_apply] using hij
  have hB : B.IsHermitian := by
    ext i j
    have hij := congrFun (congrFun hH.eq (.inr i)) (.inl j)
    simpa [Matrix.conjTranspose_apply] using hij
  rw [SimpleGraph.kirchhoffIndex_eq_card_mul_trace_hermitianPseudoInverse hG, hlap,
    trace_hermitianPseudoInverse_fromBlocks_symm_pair hA hB]

/-! ### 3. Spanning-Tree Complexity Eigenvalue Product and Lower-Index Counterexample -/

/-- Spanning-tree complexity in terms of nonzero Laplacian eigenvalues: for any finite nonempty
simple graph `G`, `G.spanningTreeCount = (1 / |V|) * ∏_{k > 0} μ_k`. -/
theorem complexity_eq_inv_card_mul_prod_lapEigenvaluesAsc {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.spanningTreeCount : ℝ) =
      (1 / (Fintype.card V : ℝ)) *
        ∏ k ∈ Finset.univ.filter (fun k : Fin (Fintype.card V) ↦ 0 < k.val),
          lapEigenvaluesAsc G k := by
  set N := Fintype.card V
  have hN_pos : 0 < N := Fintype.card_pos
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  let e : Fin N ≃ V := (Fintype.equivFin V).symm
  let A : Matrix (Fin N) (Fin N) ℝ := (G.lapMatrix ℝ).submatrix e e
  have hA : A.IsHermitian := by
    ext i j
    have hij := congrFun (congrFun (G.isHermitian_lapMatrix (R := ℝ)).eq (e i)) (e j)
    simpa [A, Matrix.conjTranspose_apply] using hij
  -- Step 1: Sum of `(N - 1) × (N - 1)` principal minors of `A` equals `N * G.spanningTreeCount`.
  have hminors : Matrix.eigenEsymm A hA (N - 1) = (N : ℝ) * (G.spanningTreeCount : ℝ) := by
    rw [Matrix.eigenEsymm_eq_sum_principal_minors A hA (Nat.sub_le N 1)]
    have hbij : (∑ s ∈ (Finset.univ : Finset (Fin N)).powersetCard (N - 1),
          (A.submatrix (Subtype.val : s → Fin N) (Subtype.val : s → Fin N)).det) =
        ∑ i : Fin N,
          (A.submatrix (SimpleGraph.eraseOrderEmb i) (SimpleGraph.eraseOrderEmb i)).det := by
      symm
      refine Finset.sum_bij (fun i _ ↦ Finset.univ.erase i) ?_ ?_ ?_ ?_
      · intro i _
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, by simp⟩
      · intro i _ j _ heq
        by_contra hij
        have hj : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
        rw [← heq] at hj
        exact (Finset.notMem_erase i Finset.univ) hj
      · intro s hs
        obtain ⟨_, hscard⟩ := Finset.mem_powersetCard.mp hs
        have hcompl_card : sᶜ.card = 1 := by
          rw [Finset.card_compl, Fintype.card_fin, hscard]
          omega
        obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcompl_card
        refine ⟨i, Finset.mem_univ i, ?_⟩
        ext x
        have hx : x ∈ sᶜ ↔ x = i := by rw [hi, Finset.mem_singleton]
        rw [Finset.mem_compl] at hx
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        tauto
      · intro i _
        set s : Finset (Fin N) := Finset.univ.erase i
        let φ_fun : Fin (Fintype.card (Fin N) - 1) → s := fun k ↦
          ⟨SimpleGraph.eraseOrderEmb i k,
            Finset.mem_erase.mpr ⟨SimpleGraph.eraseOrderEmb_ne i k, Finset.mem_univ _⟩⟩
        have hφ_inj : Function.Injective φ_fun := fun k₁ k₂ hk ↦
          (SimpleGraph.eraseOrderEmb i).injective (congrArg Subtype.val hk)
        have hcard_eq : Fintype.card (Fin (Fintype.card (Fin N) - 1)) = Fintype.card s := by
          simp [s]
        let φ : Fin (Fintype.card (Fin N) - 1) ≃ s :=
          Equiv.ofBijective φ_fun ((Fintype.bijective_iff_injective_and_card φ_fun).mpr
            ⟨hφ_inj, hcard_eq⟩)
        have hsub : A.submatrix (SimpleGraph.eraseOrderEmb i) (SimpleGraph.eraseOrderEmb i) =
            Matrix.reindex φ.symm φ.symm (A.submatrix (Subtype.val : s → Fin N) Subtype.val) := by
          ext k₁ k₂; rfl
        rw [hsub, Matrix.det_reindex_self]
    rw [hbij]
    have hterm : ∀ i : Fin N,
        (A.submatrix (SimpleGraph.eraseOrderEmb i) (SimpleGraph.eraseOrderEmb i)).det =
          (G.spanningTreeCount : ℝ) := fun i ↦ by
      rw [SimpleGraph.det_submatrix_eraseOrderEmb_eq_sign_mul_adjugate, ← two_mul, pow_mul]
      simp only [neg_one_sq, one_pow, one_mul]
      have hadj : A.adjugate i i = (G.lapMatrix ℝ).adjugate (e i) (e i) :=
        congrFun (congrFun (Matrix.adjugate_submatrix_equiv_self e (G.lapMatrix ℝ)) i) i
      rw [hadj, SimpleGraph.adjugate_lapMatrix_eq_spanningTreeCount]
    simp [hterm, N]
  -- Step 2: Coefficient of `X` in `charpoly` gives the product of `lapEigenvaluesAsc` (`k > 0`).
  have hcharA : A.charpoly = (G.lapMatrix ℝ).charpoly := by
    have hre : A = Matrix.reindex e.symm e.symm (G.lapMatrix ℝ) := rfl
    rw [hre, Matrix.charpoly_reindex]
  let hH := G.isHermitian_lapMatrix (R := ℝ)
  let e' := Fintype.equivOfCardEq (Fintype.card_fin N)
  have hcharL : (G.lapMatrix ℝ).charpoly =
      ∏ k : Fin N, (X - C (lapEigenvaluesAsc G k)) := by
    rw [hH.charpoly_eq]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    have h1 : (∏ v : V, (X - C (hH.eigenvalues v))) =
        ∏ j : Fin N, (X - C (PaperLib.SimpleGraph.lapMatrixEigenvalues G j)) := by
      refine (Fintype.prod_equiv e' _ _ fun j ↦ ?_).symm
      simp [PaperLib.SimpleGraph.lapMatrixEigenvalues_def, Matrix.IsHermitian.eigenvalues, e', N]
    rw [h1]
    refine (Fintype.prod_equiv Fin.revPerm _ _ fun k ↦ ?_).symm
    simp [lapEigenvaluesAsc_def]
  let k0 : Fin N := ⟨0, hN_pos⟩
  let S : Finset (Fin N) := Finset.univ.filter (fun k : Fin N ↦ 0 < k.val)
  have hS_eq : S = Finset.univ.erase k0 := by
    ext k
    simp only [S, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
    exact ⟨fun hk h ↦ by subst h; simp [k0] at hk,
      fun hk ↦ Nat.pos_of_ne_zero fun h0 ↦ hk (Fin.ext h0)⟩
  have hS_card : S.card = N - 1 := by
    rw [hS_eq, Finset.card_erase_of_mem (Finset.mem_univ k0), Finset.card_univ, Fintype.card_fin]
  have hchar_split : (G.lapMatrix ℝ).charpoly =
      X * ∏ k ∈ S, (X - C (lapEigenvaluesAsc G k)) := by
    rw [hcharL, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k0), ← hS_eq,
      lapEigenvaluesAsc_zero_eq_zero G, map_zero, sub_zero]
  have hcoeff : A.charpoly.coeff 1 =
      (-1 : ℝ) ^ (N - 1) * ∏ k ∈ S, lapEigenvaluesAsc G k := by
    rw [hcharA, hchar_split, show (1 : ℕ) = 0 + 1 from rfl, Polynomial.coeff_X_mul,
      Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub]
    have hneg : (∏ k ∈ S, -lapEigenvaluesAsc G k) =
        (-1 : ℝ) ^ S.card * ∏ k ∈ S, lapEigenvaluesAsc G k := by
      conv_lhs =>
        arg 2; ext k
        rw [show -lapEigenvaluesAsc G k = (-1 : ℝ) * lapEigenvaluesAsc G k by ring]
      rw [Finset.prod_mul_distrib, Finset.prod_const]
    rw [hneg, hS_card]
  have hesymm : Matrix.eigenEsymm A hA (N - 1) = ∏ k ∈ S, lapEigenvaluesAsc G k := by
    rw [Matrix.eigenEsymm_eq_neg_one_pow_mul_coeff_charpoly A hA (Nat.sub_le N 1),
      show N - (N - 1) = 1 by omega, hcoeff, ← mul_assoc, ← mul_pow]
    simp
  rw [hminors] at hesymm
  calc (G.spanningTreeCount : ℝ) = (1 / (N : ℝ)) * ((N : ℝ) * (G.spanningTreeCount : ℝ)) := by
        field_simp [hN_ne]
    _ = (1 / (N : ℝ)) * ∏ k ∈ S, lapEigenvaluesAsc G k := by rw [hesymm]

/-- On any nonempty finite graph, the full product over all indices `k : Fin |V|` of
`lapEigenvaluesAsc G k` vanishes because `μ_0 = 0`. -/
theorem prod_univ_lapEigenvaluesAsc_eq_zero {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∏ k : Fin (Fintype.card V), lapEigenvaluesAsc G k) = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ ⟨0, Fintype.card_pos⟩) (lapEigenvaluesAsc_zero_eq_zero G)

/-- Concrete counterexample on the connected 3-cycle `cycleGraph 3` showing that including the
zero eigenvalue index in the product yields `0`, whereas the spanning-tree complexity is `3`. -/
theorem lemma2_3_literal_product_counterexample :
    (SimpleGraph.cycleGraph 3).Connected ∧
      2 ≤ Fintype.card (Fin 3) ∧
      (SimpleGraph.cycleGraph 3).spanningTreeCount = 3 ∧
      (1 / (Fintype.card (Fin 3) : ℝ)) *
        (∏ k : Fin (Fintype.card (Fin 3)),
          lapEigenvaluesAsc (SimpleGraph.cycleGraph 3) k) = 0 ∧
      ((SimpleGraph.cycleGraph 3).spanningTreeCount : ℝ) ≠
        (1 / (Fintype.card (Fin 3) : ℝ)) *
          (∏ k : Fin (Fintype.card (Fin 3)),
            lapEigenvaluesAsc (SimpleGraph.cycleGraph 3) k) := by
  have hconn : (SimpleGraph.cycleGraph 3).Connected := SimpleGraph.connected_cycleGraph_add_one
  have hcomp_real : ((SimpleGraph.cycleGraph 3).spanningTreeCount : ℝ) = 3 := by
    rw [← SimpleGraph.adjugate_lapMatrix_eq_spanningTreeCount (SimpleGraph.cycleGraph 3) 0 0,
      Matrix.adjugate_apply, Matrix.det_fin_three]
    simp [Matrix.updateRow_apply, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
      SimpleGraph.cycleGraph_degree_three_le, SimpleGraph.adjMatrix_apply,
      SimpleGraph.cycleGraph_adj]
    norm_num
  have hcomp : (SimpleGraph.cycleGraph 3).spanningTreeCount = 3 := by exact_mod_cast hcomp_real
  have hprod0 : (1 / (Fintype.card (Fin 3) : ℝ)) *
      (∏ k : Fin (Fintype.card (Fin 3)), lapEigenvaluesAsc (SimpleGraph.cycleGraph 3) k) = 0 := by
    rw [prod_univ_lapEigenvaluesAsc_eq_zero, mul_zero]
  exact ⟨hconn, by decide, hcomp, hprod0, by rw [hcomp_real, hprod0]; norm_num⟩

/-! ### 4. Cycle Graph Spectrum, Kirchhoff Index, and Complexity -/

private lemma charpoly_lapMatrix_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    ((SimpleGraph.cycleGraph n).lapMatrix ℝ).charpoly =
      ∏ k : Fin n,
        (X - C (2 - 2 * Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ)))) := by
  have hn_pos : 0 < n := by omega
  have : NeZero n := ⟨hn_pos.ne'⟩
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  let ζ : ℂ := Complex.exp (2 * ↑Real.pi * Complex.I / (n : ℂ))
  have hζ0 : ζ ≠ 0 := Complex.exp_ne_zero _
  have hζn : ζ ^ n = 1 := by
    rw [← Complex.exp_nat_mul]; exact Complex.exp_eq_one_iff.mpr ⟨1, by field_simp [hnC]; ring⟩
  let μ : Fin n → ℝ := fun k ↦ 2 - 2 * Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ))
  let LC : Matrix (Fin n) (Fin n) ℂ :=
    ((SimpleGraph.cycleGraph n).lapMatrix ℝ).map (algebraMap ℝ ℂ)
  let F : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun v k ↦ (ζ ^ k.val) ^ v.val
  let G : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of fun j v ↦ (n : ℂ)⁻¹ * (ζ ^ (-(j.val : ℤ))) ^ v.val
  have hGF : G * F = 1 := by
    ext j k; rw [Matrix.mul_apply, Matrix.one_apply]
    set d : ℤ := (k.val : ℤ) - (j.val : ℤ)
    have hterm : ∀ v : Fin n, G j v * F v k = (n : ℂ)⁻¹ * (ζ ^ d) ^ v.val := fun v ↦ by
      simp only [G, F, Matrix.of_apply, mul_assoc]; congr 1
      rw [← mul_pow, ← zpow_natCast ζ k.val, ← zpow_add₀ hζ0,
        show -(j.val : ℤ) + k.val = d by ring]
    simp_rw [hterm, ← Finset.mul_sum]
    by_cases hjk : j = k
    · subst hjk; simp [d, inv_mul_cancel₀ hnC]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjk,
        Fin.sum_univ_eq_sum_range (fun t ↦ (ζ ^ d) ^ t)]
      have hpow : (ζ ^ d) ^ n = 1 := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm d, zpow_mul, zpow_natCast, hζn, one_zpow]
      have hne1 : ζ ^ d - 1 ≠ 0 := by
        rw [sub_ne_zero, ← Complex.exp_int_mul, ne_eq, Complex.exp_eq_one_iff]; rintro ⟨q, hq⟩
        have hI : ((2 * Real.pi * (d : ℝ) / (n : ℝ) : ℝ) : ℂ) = ((q : ℝ) * (2 * Real.pi) : ℝ) :=
          mul_right_cancel₀ Complex.I_ne_zero (by push_cast; linear_combination hq)
        have hdR : (d : ℝ) = (q : ℝ) * (n : ℝ) :=
          mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero)
            (by linear_combination (div_eq_iff hnR).mp (Complex.ofReal_injective hI))
        have hdZ : d = q * (n : ℤ) := by exact_mod_cast hdR
        rcases lt_trichotomy q 0 with hq0 | rfl | hq0
        · have hle := Int.mul_le_mul_of_nonneg_right (by omega : q ≤ -1) (by omega : (0 : ℤ) ≤ n)
          omega
        · exact hjk (Fin.ext (by omega)).symm
        · have hge := Int.mul_le_mul_of_nonneg_right (by omega : 1 ≤ q) (by omega : (0 : ℤ) ≤ n)
          omega
      have h0 : ∑ t ∈ Finset.range n, (ζ ^ d) ^ t = 0 :=
        mul_right_cancel₀ hne1 (by rw [geom_sum_mul, hpow, sub_self, zero_mul])
      rw [h0, mul_zero]
  have hLF : LC * F = F * Matrix.diagonal (fun k ↦ algebraMap ℝ ℂ (μ k)) := by
    ext v k; rw [Matrix.mul_apply, Matrix.mul_diagonal]
    have hsum : (∑ w : Fin n, LC v w * F w k) = 2 * F v k - F (v - 1) k - F (v + 1) k := by
      revert v k; obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩; intro v k
      have hsplit : ∀ w : Fin (m + 3), LC v w * F w k = (if w = v then 2 * F v k else 0) -
          (if w ∈ (SimpleGraph.cycleGraph (m + 3)).neighborFinset v then F w k else 0) :=
        fun w ↦ by
          by_cases hwv : w = v
          · subst hwv; simp [LC, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
              SimpleGraph.cycleGraph_degree_three_le]
          · by_cases hadj : (SimpleGraph.cycleGraph (m + 3)).Adj v w <;>
              simp [LC, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
                Matrix.diagonal_apply_ne _ (Ne.symm hwv), SimpleGraph.mem_neighborFinset, hwv, hadj]
      have hne : (v - 1 : Fin (m + 3)) ≠ v + 1 := by
        simp only [ne_eq, sub_eq_iff_eq_add, add_assoc v, left_eq_add]; exact ne_of_beq_false rfl
      simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        SimpleGraph.cycleGraph_neighborFinset, Finset.sum_pair hne]
      ring
    set r : ℂ := ζ ^ k.val
    have hr0 : r ≠ 0 := pow_ne_zero _ hζ0
    have hrn : r ^ n = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζn, one_pow]
    have hstep : ∀ x : Fin n, r ^ (x + 1).val = r ^ x.val * r := fun x ↦ by
      rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n)]
      conv_rhs => rw [← pow_succ, ← Nat.div_add_mod (x.val + 1) n, pow_add, pow_mul, hrn,
        one_pow, one_mul]
    have hvm1 : F (v - 1) k = F v k * r⁻¹ := by
      change r ^ (v - 1).val = r ^ v.val * r⁻¹
      rw [show r ^ v.val = r ^ (v - 1 + 1).val by rw [sub_add_cancel], hstep,
        mul_inv_cancel_right₀ hr0]
    let θ : ℝ := 2 * Real.pi * (k.val : ℝ) / (n : ℝ)
    have hcos : r⁻¹ + r = ((2 * Real.cos θ : ℝ) : ℂ) := by
      have hrp : r = Complex.exp ((θ : ℂ) * Complex.I) := by
        rw [show r = ζ ^ (k.val : ℤ) by simp [r], ← Complex.exp_int_mul]
        congr 1; dsimp only [θ]; push_cast; ring
      have hrn' : r⁻¹ = Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
        rw [show r⁻¹ = ζ ^ (-(k.val : ℤ)) by simp [r], ← Complex.exp_int_mul]
        congr 1; dsimp only [θ]; push_cast; ring
      rw [hrn', hrp, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
        Real.sin_neg]
      push_cast; ring
    rw [hsum, hvm1, show F (v + 1) k = F v k * r from hstep v,
      show 2 * F v k - F v k * r⁻¹ - F v k * r = F v k * (2 - (r⁻¹ + r)) by ring, hcos]
    simp [F, μ, θ]
  have hconj : G * LC * F = Matrix.diagonal (fun k ↦ algebraMap ℝ ℂ (μ k)) := by
    rw [Matrix.mul_assoc, hLF, ← Matrix.mul_assoc, hGF, one_mul]
  have hchar : LC.charpoly = ∏ k : Fin n, (X - C (algebraMap ℝ ℂ (μ k))) := by
    have hc : (G * LC * F).charpoly = LC.charpoly := by
      rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, mul_eq_one_comm.mp hGF, one_mul]
    rw [← hc, hconj, Matrix.charpoly_diagonal]
  apply Polynomial.map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective
  rw [← Matrix.charpoly_map, hchar, Polynomial.map_prod]
  exact Finset.prod_congr rfl fun k _ ↦ by
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]; rfl

/-- Multiset of characteristic-polynomial roots (eigenvalues with multiplicity) of the Laplacian
matrix of `SimpleGraph.cycleGraph n` for `3 ≤ n`. -/
theorem roots_charpoly_lapMatrix_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    ((SimpleGraph.cycleGraph n).lapMatrix ℝ).charpoly.roots =
      (Finset.Icc 1 n).val.map
        (fun i : ℕ ↦ 2 - 2 * Real.cos (2 * Real.pi * (i : ℝ) / (n : ℝ))) := by
  rw [charpoly_lapMatrix_cycleGraph hn, Polynomial.roots_prod]
  · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
    have hmap_fin : Multiset.map
          (fun k : Fin n ↦ 2 - 2 * Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ)))
          Finset.univ.val =
        (Finset.range n).val.map
          (fun i : ℕ ↦ 2 - 2 * Real.cos (2 * Real.pi * (i : ℝ) / (n : ℝ))) := by
      have himg : Finset.univ.val.map (Fin.val : Fin n → ℕ) = (Finset.range n).val :=
        congrArg Finset.val (by
          ext x; simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and,
            Finset.mem_range]
          exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.isLt, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩ :
          Finset.univ.map ⟨Fin.val, Fin.val_injective⟩ = Finset.range n)
      have hcomp : (fun k : Fin n ↦ 2 - 2 * Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ))) =
          (fun i : ℕ ↦ 2 - 2 * Real.cos (2 * Real.pi * (i : ℝ) / (n : ℝ))) ∘ Fin.val := rfl
      rw [hcomp, ← Multiset.map_map, himg]
    rw [hmap_fin]
    have hrange : Finset.range n = insert 0 (Finset.Icc 1 (n - 1)) := by
      ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have hIcc : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hn0 : (0 : ℕ) ∉ Finset.Icc 1 (n - 1) := by simp
    have hnn : n ∉ Finset.Icc 1 (n - 1) := by simp; omega
    rw [hrange, hIcc, Finset.insert_val_of_notMem hn0, Finset.insert_val_of_notMem hnn,
      Multiset.map_cons, Multiset.map_cons]
    congr 1
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_zero, mul_zero, zero_div, Real.cos_zero,
      mul_div_cancel_right₀ (2 * Real.pi) hn_ne, Real.cos_two_pi]
  · exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _

/-- Real spectrum of the Laplacian matrix of `SimpleGraph.cycleGraph n` for `3 ≤ n`. -/
theorem spectrum_lapMatrix_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    spectrum ℝ ((SimpleGraph.cycleGraph n).lapMatrix ℝ) =
      (fun i : ℕ ↦ 2 - 2 * Real.cos (2 * Real.pi * (i : ℝ) / (n : ℝ))) '' Set.Icc 1 n := by
  let hH := (SimpleGraph.cycleGraph n).isHermitian_lapMatrix (R := ℝ)
  have hroots := roots_charpoly_lapMatrix_cycleGraph hn
  rw [hH.roots_charpoly_eq_eigenvalues] at hroots
  simp only [RCLike.ofReal_real_eq_id, Function.id_comp] at hroots
  rw [hH.spectrum_real_eq_range_eigenvalues]
  ext x
  have hmem1 : x ∈ Set.range hH.eigenvalues ↔
      x ∈ Multiset.map hH.eigenvalues Finset.univ.val := by simp
  rw [hmem1, hroots]; simp [Set.mem_image]

/-- Kirchhoff index of `SimpleGraph.cycleGraph n` for `3 ≤ n`: `Kf(C_n) = (n^3 - n) / 12`. -/
theorem kirchhoffIndex_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (SimpleGraph.cycleGraph n).kirchhoffIndex = ((n : ℝ) ^ 3 - (n : ℝ)) / 12 := by
  rw [SimpleGraph.kirchhoffIndex_cycleGraph hn]
  ring

/-- Trace of the Moore–Penrose pseudoinverse of `(SimpleGraph.cycleGraph n).lapMatrix ℝ` for
`3 ≤ n`: `tr(L(C_n)⁺) = (n^2 - 1) / 12`. -/
theorem trace_hermitianPseudoInverse_lapMatrix_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    ((SimpleGraph.cycleGraph n).lapMatrix ℝ).hermitianPseudoInverse.trace =
      ((n : ℝ) ^ 2 - 1) / 12 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hconn : (SimpleGraph.cycleGraph (m + 3)).Connected :=
    SimpleGraph.connected_cycleGraph_add_one
  have hk := SimpleGraph.kirchhoffIndex_eq_card_mul_trace_hermitianPseudoInverse hconn
  rw [kirchhoffIndex_cycleGraph hn, Fintype.card_fin] at hk
  have hn_ne : ((m + 3 : ℕ) : ℝ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hn_ne
  rw [← hk]; ring

private lemma card_edgeFinset_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (SimpleGraph.cycleGraph n).edgeFinset.card = n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hsum := (SimpleGraph.cycleGraph (m + 3)).sum_degrees_eq_twice_card_edges
  simp only [SimpleGraph.cycleGraph_degree_three_le, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at hsum
  omega

private lemma reachable_deleteEdges_adj_cycleGraph {m : ℕ} (u : Fin (m + 3)) :
    ((SimpleGraph.cycleGraph (m + 3)).deleteEdges {s(u, u + 1)}).Reachable (u + 1) u := by
  let H := (SimpleGraph.cycleGraph (m + 3)).deleteEdges {s(u, u + 1)}
  have hval_nsmul : ∀ k : ℕ, k < m + 3 → (k • (1 : Fin (m + 3))).val = k := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [succ_nsmul, Fin.val_add, ih (by omega)]
      have h1 : (1 : Fin (m + 3)).val = 1 := rfl
      rw [h1, Nat.mod_eq_of_lt hk]
  have hstep : ∀ k : ℕ, k ≤ m + 1 →
      H.Adj (u + (k + 1) • (1 : Fin (m + 3))) (u + (k + 2) • (1 : Fin (m + 3))) := by
    intro k hk
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rw [SimpleGraph.cycleGraph_adj]
      right
      rw [show (k + 2) • (1 : Fin (m + 3)) = (k + 1) • (1 : Fin (m + 3)) + 1 from
        succ_nsmul _ (k + 1)]
      abel
    · intro heq
      have h1 : (k + 1) • (1 : Fin (m + 3)) ≠ 0 := fun h0 ↦
        Nat.succ_ne_zero k ((hval_nsmul (k + 1) (by omega)).symm.trans (congrArg Fin.val h0))
      rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨ha, hb⟩
      · exact h1 (add_left_cancel (ha.trans (add_zero u).symm))
      · have hk0 : k • (1 : Fin (m + 3)) = 0 :=
          add_left_cancel (add_right_cancel (by simpa [succ_nsmul, add_assoc] using ha :
            u + k • (1 : Fin (m + 3)) + 1 = u + 0 + 1))
        have hk_val0 : k = 0 := by
          have hv := congrArg Fin.val hk0; rwa [hval_nsmul k (by omega)] at hv
        subst hk_val0
        have h20 : (2 : ℕ) • (1 : Fin (m + 3)) = 0 :=
          add_left_cancel (by simpa using hb : u + (2 : ℕ) • (1 : Fin (m + 3)) = u + 0)
        have hv2 : ((2 : ℕ) • (1 : Fin (m + 3))).val = 0 := congrArg Fin.val h20
        rw [hval_nsmul 2 (by omega)] at hv2
        omega
  have hreach_k : ∀ k : ℕ, k ≤ m + 2 → H.Reachable (u + 1) (u + (k + 1) • (1 : Fin (m + 3))) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih => exact (ih (by omega)).trans (hstep k (by omega)).reachable
  have hend : u + (m + 2 + 1) • (1 : Fin (m + 3)) = u := by
    have hz : ((m + 2) + 1) • (1 : Fin (m + 3)) = 0 := by
      ext
      rw [succ_nsmul, Fin.val_add, hval_nsmul (m + 2) (by omega)]
      have h1 : (1 : Fin (m + 3)).val = 1 := rfl
      rw [h1, Nat.mod_self]; rfl
    simpa [Nat.add_assoc] using congrArg (u + ·) hz
  simpa [hend] using hreach_k (m + 2) le_rfl

private lemma isTree_deleteEdges_cycleGraph {m : ℕ} {e : Sym2 (Fin (m + 3))}
    (he : e ∈ (SimpleGraph.cycleGraph (m + 3)).edgeSet) :
    ((SimpleGraph.cycleGraph (m + 3)).deleteEdges {e}).IsTree := by
  let G := SimpleGraph.cycleGraph (m + 3)
  let H := G.deleteEdges {e}
  have hedge_form : ∃ u : Fin (m + 3), e = s(u, u + 1) := by
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.cycleGraph_adj] at he
      rcases he with hab | hba
      · exact ⟨b, by rw [← sub_eq_iff_eq_add'.mp hab, Sym2.eq_swap]⟩
      · exact ⟨a, by rw [← sub_eq_iff_eq_add'.mp hba]⟩
  obtain ⟨u, rfl⟩ := hedge_form
  have hreach_u : H.Reachable u (u + 1) := (reachable_deleteEdges_adj_cycleGraph u).symm
  have hconn : H.Connected := ⟨fun x y ↦ by
    have hwalk : ∀ {a b : Fin (m + 3)}, G.Walk a b → H.Reachable a b := by
      intro a b p
      induction p with
      | nil => exact SimpleGraph.Reachable.rfl
      | @cons a b c hab _ ih =>
        by_cases heq : s(a, b) = s(u, u + 1)
        · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hreach_u.trans ih
          · exact hreach_u.symm.trans ih
        · exact ((SimpleGraph.deleteEdges_adj.mpr
            ⟨hab, Set.notMem_singleton_iff.mpr heq⟩ : H.Adj a b).reachable).trans ih
    exact hwalk (SimpleGraph.connected_cycleGraph_add_one.preconnected x y).some⟩
  rw [SimpleGraph.isTree_iff_connected_and_card]
  have hcardG : G.edgeSet.ncard = m + 3 := by
    rw [← Set.fintypeCard_eq_ncard, G.card_edgeSet]; exact card_edgeFinset_cycleGraph (by omega)
  refine ⟨hconn, ?_⟩
  rw [SimpleGraph.edgeSet_deleteEdges, Nat.card_coe_set_eq,
    Set.ncard_sdiff (Set.singleton_subset_iff.mpr he) (Set.toFinite _), hcardG,
    Set.ncard_singleton, Nat.card_eq_fintype_card, Fintype.card_fin]
  omega

/-- Spanning-tree complexity of `SimpleGraph.cycleGraph n` for `3 ≤ n`:
`(SimpleGraph.cycleGraph n).spanningTreeCount = n`. -/
theorem complexity_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (SimpleGraph.cycleGraph n).spanningTreeCount = n := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  let G := SimpleGraph.cycleGraph (m + 3)
  rw [SimpleGraph.spanningTreeCount_eq_fintype_card, ← Finset.card_univ]
  have hcardE : G.edgeFinset.card = m + 3 := card_edgeFinset_cycleGraph hn
  have hcard1 : ∀ T : G.SpanningTree, (G.edgeFinset \ T.toSimpleGraph.edgeFinset).card = 1 :=
    fun T ↦ by
      have hsub : T.toSimpleGraph.edgeFinset ⊆ G.edgeFinset := SimpleGraph.edgeFinset_mono T.le
      have hTcard : T.toSimpleGraph.edgeFinset.card + 1 = m + 3 := by
        simpa using SimpleGraph.card_edgeFinset_spanningTree T
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hcardE]; omega
  suffices hbij : (Finset.univ : Finset G.SpanningTree).card = G.edgeFinset.card by omega
  refine Finset.card_bij
    (fun (T : G.SpanningTree) _ ↦ (Finset.card_eq_one.mp (hcard1 T)).choose) ?_ ?_ ?_
  · intro T _
    have hspec := (Finset.card_eq_one.mp (hcard1 T)).choose_spec
    exact (Finset.mem_sdiff.mp (hspec ▸ Finset.mem_singleton_self _)).1
  · intro T₁ _ T₂ _ heq
    have hspec₁ := (Finset.card_eq_one.mp (hcard1 T₁)).choose_spec
    have hspec₂ := (Finset.card_eq_one.mp (hcard1 T₂)).choose_spec
    have hsdiff_eq : G.edgeFinset \ T₁.toSimpleGraph.edgeFinset =
        G.edgeFinset \ T₂.toSimpleGraph.edgeFinset := by rw [hspec₁, hspec₂, heq]
    have hE_eq : T₁.toSimpleGraph.edgeFinset = T₂.toSimpleGraph.edgeFinset := by
      rw [← Finset.sdiff_sdiff_eq_self (SimpleGraph.edgeFinset_mono T₁.le), hsdiff_eq,
        Finset.sdiff_sdiff_eq_self (SimpleGraph.edgeFinset_mono T₂.le)]
    exact SimpleGraph.SpanningTree.ext (SimpleGraph.edgeFinset_inj.mp hE_eq)
  · intro e he
    have he' : e ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp he
    let T : G.SpanningTree :=
      ⟨G.deleteEdges {e}, SimpleGraph.deleteEdges_le {e}, isTree_deleteEdges_cycleGraph he'⟩
    refine ⟨T, Finset.mem_univ T, ?_⟩
    have hspec : G.edgeFinset \ T.toSimpleGraph.edgeFinset =
        {(Finset.card_eq_one.mp (hcard1 T)).choose} := by
      convert (Finset.card_eq_one.mp (hcard1 T)).choose_spec
    have hTedge : T.toSimpleGraph.edgeSet = G.edgeSet \ {e} :=
      SimpleGraph.edgeSet_deleteEdges {e}
    have hsdiff_T : G.edgeFinset \ T.toSimpleGraph.edgeFinset = {e} := by
      ext x
      rw [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset, hTedge,
        Finset.mem_singleton]
      exact ⟨fun ⟨hxG, hxnot⟩ ↦ by_contra fun hne ↦ hxnot ⟨hxG, hne⟩,
        fun hxe ↦ ⟨hxe ▸ he', fun ⟨_, hne⟩ ↦ hne hxe⟩⟩
    exact Finset.singleton_injective (hspec.symm.trans hsdiff_T)

/-- Product of the nonzero ascending Laplacian eigenvalues of `SimpleGraph.cycleGraph n` for
`3 ≤ n`: `∏_{k > 0} μ_k(C_n) = n^2`. -/
theorem prod_pos_lapEigenvaluesAsc_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (∏ k ∈ Finset.univ.filter (fun k : Fin (Fintype.card (Fin n)) ↦ 0 < k.val),
        lapEigenvaluesAsc (SimpleGraph.cycleGraph n) k) =
      (n : ℝ) ^ 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hcomp := complexity_eq_inv_card_mul_prod_lapEigenvaluesAsc (SimpleGraph.cycleGraph n)
  have hcard : (Fintype.card (Fin n) : ℝ) = (n : ℝ) := by simp
  rw [complexity_cycleGraph hn, hcard] at hcomp
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  calc (∏ k ∈ Finset.univ.filter (fun k : Fin (Fintype.card (Fin n)) ↦ 0 < k.val),
          lapEigenvaluesAsc (SimpleGraph.cycleGraph n) k)
      = (n : ℝ) * ((1 / (n : ℝ)) *
          ∏ k ∈ Finset.univ.filter (fun k : Fin (Fintype.card (Fin n)) ↦ 0 < k.val),
            lapEigenvaluesAsc (SimpleGraph.cycleGraph n) k) := by field_simp [hn_ne]
    _ = (n : ℝ) * (n : ℝ) := by rw [← hcomp]
    _ = (n : ℝ) ^ 2 := by ring

end Papers.arxiv_2205_00866

end

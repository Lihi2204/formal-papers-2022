module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filippo Zanetti, Jacek Gondzio, "An
   Interior-Point-Inspired algorithm for Linear Programs arising in Discrete Optimal Transport",
   arXiv:2206.11009 (v2), https://arxiv.org/abs/2206.11009, DOI:
   https://doi.org/10.1287/ijoc.2022.0184. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_11009.BipartiteTransport
public import Papers.arxiv_2206_11009.SchurComplement

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Schur-Complement Sparsity, Diagonal Perturbation, Zero-Fill-In Cholesky, and Solver Switching

This module formalizes under standard Lean axioms the sparsity-graph identification, diagonal
regularization, chordal Cholesky zero-fill-in guarantees, and 5-step support-drop solver switching
criterion for the discrete optimal transport Schur complements from Sections 4.1–4.3 of Zanetti and
Gondzio (`arXiv:2206.11009v2`):

1. **Off-diagonal sparsity graphs of the Schur complements**:
   `matrixSparsityGraph_add_diagonal`, `matrixSparsityGraph_otNormalSchurM`, and
   `matrixSparsityGraph_otNormalSchurN` prove that `otNormalSchurM V` and `otNormalSchurN V` share
   the exact undirected off-diagonal sparsity graphs of $V^T V$ and $V V^T$ whenever `V ≥ 0` has
   strictly positive row or column sums.
2. **Diagonal regularization, strict diagonal dominance, and zero-fill-in Cholesky**:
   For `0 < δ`, `shiftedSchurM V δ = otNormalSchurM V + δ • 1` and
   `shiftedSchurN V δ = otNormalSchurN V + δ • 1` achieve exact strict diagonal dominance margin `δ`
   (`abs_diag_sub_sum_offDiag_shiftedSchurM`, `abs_diag_sub_sum_offDiag_shiftedSchurN`), strict
   positive definiteness (`posDef_shiftedSchurM`, `posDef_shiftedSchurN`), preserved chordal
   sparsity (`hasChordalSparsity_shiftedSchurM`, `hasChordalSparsity_shiftedSchurN`), and the
   end-to-end Kantorovich optimal transport zero-fill-in Cholesky theorem
   `exists_optimalCoupling_zeroFillIn_shiftedSchur`.
3. **5-step support-drop switching criterion and `Fin 3 × Fin 3` spanning-tree witness**:
   `supportRelDrop5`, `isDirectSwitchTriggered`, and `card_edgeFinset_primaryBipartiteGraph_eq_nnz`
   formalize the relative support-cardinality reduction rule for switching from preconditioned
   conjugate gradient to direct Cholesky factorization, and
   `spanning_tree_optimal_schur_witness_fin_three` verifies all properties simultaneously on a
   non-diagonal spanning-tree optimal coupling over `Fin 3 × Fin 3`.

## Main declarations

- **Sparsity graphs & diagonal perturbation**:
  `Papers.arxiv_2206_11009.matrixSparsityGraph_add_diagonal`,
  `Papers.arxiv_2206_11009.matrixSparsityGraph_neg`,
  `Papers.arxiv_2206_11009.matrixSparsityGraph_otNormalSchurM`,
  `Papers.arxiv_2206_11009.matrixSparsityGraph_otNormalSchurN`,
  `Papers.arxiv_2206_11009.shiftedSchurM`, `Papers.arxiv_2206_11009.shiftedSchurN`,
  `Papers.arxiv_2206_11009.abs_diag_sub_sum_offDiag_shiftedSchurM`,
  `Papers.arxiv_2206_11009.abs_diag_sub_sum_offDiag_shiftedSchurN`,
  `Papers.arxiv_2206_11009.posDef_shiftedSchurM`,
  `Papers.arxiv_2206_11009.posDef_shiftedSchurN`,
  `Papers.arxiv_2206_11009.matrixSparsityGraph_shiftedSchurM`,
  `Papers.arxiv_2206_11009.matrixSparsityGraph_shiftedSchurN`.
- **Chordal sparsity & zero-fill-in Cholesky**:
  `Papers.arxiv_2206_11009.exists_hasZeroFillInCholesky_of_hasChordalSparsity`,
  `Papers.arxiv_2206_11009.hasChordalSparsity_otNormalSchurM`,
  `Papers.arxiv_2206_11009.hasChordalSparsity_otNormalSchurN`,
  `Papers.arxiv_2206_11009.hasChordalSparsity_shiftedSchurM`,
  `Papers.arxiv_2206_11009.hasChordalSparsity_shiftedSchurN`,
  `Papers.arxiv_2206_11009.exists_hasZeroFillInCholesky_shiftedSchurM`,
  `Papers.arxiv_2206_11009.exists_hasZeroFillInCholesky_shiftedSchurN`,
  `Papers.arxiv_2206_11009.exists_optimalCoupling_zeroFillIn_shiftedSchur`.
- **Solver switching & intended-domain witness**:
  `Papers.arxiv_2206_11009.supportRelDrop5`,
  `Papers.arxiv_2206_11009.isDirectSwitchTriggered`,
  `Papers.arxiv_2206_11009.supportCard_add_five_le_of_isDirectSwitchTriggered`,
  `Papers.arxiv_2206_11009.supportCard_add_five_lt_of_isDirectSwitchTriggered`,
  `Papers.arxiv_2206_11009.card_edgeFinset_primaryBipartiteGraph_eq_nnz`,
  `Papers.arxiv_2206_11009.isTree_primaryBipartiteGraph_iff`,
  `Papers.arxiv_2206_11009.spanning_tree_optimal_schur_witness_fin_three`.

## Source correspondence

`main.tex` (`arXiv:2206.11009v2`):
- Section 4.1 (`Sparsity pattern of the Schur complement`, line 471 and Corollary 1
  `\label{corollarychordal}`): `matrixSparsityGraph_otNormalSchurN`,
  `matrixSparsityGraph_otNormalSchurM`, `hasChordalSparsity_otNormalSchurN`, and
  `hasChordalSparsity_otNormalSchurM`.
- Section 4.2 (`Mixing direct and iterative solvers`, lines 486–502): diagonal perturbation
  `shiftedSchurM`, `shiftedSchurN`, strict diagonal dominance margin, positive definiteness, and
  `exists_optimalCoupling_zeroFillIn_shiftedSchur`.
- Section 4.3 (`Switching strategy`, lines 505–515): edge-count identity
  `card_edgeFinset_primaryBipartiteGraph_eq_nnz`, `supportRelDrop5`, and `isDirectSwitchTriggered`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2206_11009

/-! ### 1. Sparsity Graphs, Diagonal Perturbation, Cholesky Fill-In, and Solver Switching -/

section SparsityShiftAndCholesky

/-- Adding any diagonal matrix leaves the undirected off-diagonal sparsity graph unchanged. -/
theorem matrixSparsityGraph_add_diagonal {n : Type*} [DecidableEq n]
    (A : Matrix n n ℝ) (d : n → ℝ) :
    matrixSparsityGraph (A + Matrix.diagonal d) = matrixSparsityGraph A := by
  ext u v
  rw [matrixSparsityGraph_adj, matrixSparsityGraph_adj]
  refine and_congr_right fun hne ↦ ?_
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.diagonal_apply_ne _ hne,
    Matrix.diagonal_apply_ne _ hne.symm, add_zero, add_zero]

/-- Negating a matrix leaves its undirected off-diagonal sparsity graph unchanged. -/
theorem matrixSparsityGraph_neg {n : Type*} (A : Matrix n n ℝ) :
    matrixSparsityGraph (-A) = matrixSparsityGraph A := by
  ext u v
  simp [matrixSparsityGraph_adj]

/-- **Off-Diagonal Sparsity Graph of `otNormalSchurM`**: when `V ≥ 0` and all row sums of `V` are
strictly positive, `matrixSparsityGraph (otNormalSchurM V) = matrixSparsityGraph (Vᵀ * V)`. -/
theorem matrixSparsityGraph_otNormalSchurM {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {V : Matrix ι κ ℝ}
    (hV : ∀ i j, 0 ≤ V i j) (hM : ∀ i, 0 < ∑ j, V i j) :
    matrixSparsityGraph (otNormalSchurM V) = matrixSparsityGraph (Vᵀ * V) := by
  have hSymmGram : (Vᵀ * V).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  ext j₁ j₂
  rw [matrixSparsityGraph_adj_of_isSymm (isSymm_otNormalSchurM V),
    matrixSparsityGraph_adj_of_isSymm hSymmGram]
  refine and_congr_right fun hne ↦ ?_
  rw [otNormalSchurM_def, otSchurM_def, Matrix.sub_apply, otDiagN_apply_of_ne V hne, zero_sub,
    neg_ne_zero, transpose_mul_otDiagM_inv_mul_apply (fun i ↦ (hM i).ne'), Matrix.mul_apply]
  have h1 : (∑ i : ι, V i j₁ * (∑ k : κ, V i k)⁻¹ * V i j₂ ≠ 0) ↔
      ∃ i : ι, V i j₁ ≠ 0 ∧ V i j₂ ≠ 0 := by
    rw [ne_eq, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (mul_nonneg (hV i j₁) (inv_nonneg.mpr (hM i).le)) (hV i j₂)]
    push Not
    refine exists_congr fun i ↦ ?_
    simp [(hM i).ne']
  have h2 : (∑ i : ι, Vᵀ j₁ i * V i j₂ ≠ 0) ↔ ∃ i : ι, V i j₁ ≠ 0 ∧ V i j₂ ≠ 0 := by
    simp only [Matrix.transpose_apply]
    rw [ne_eq, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_nonneg (hV i j₁) (hV i j₂)]
    push Not
    simp
  exact h1.trans h2.symm

/-- **Off-Diagonal Sparsity Graph of `otNormalSchurN`**: when `V ≥ 0` and all column sums of `V` are
strictly positive, `matrixSparsityGraph (otNormalSchurN V) = matrixSparsityGraph (V * Vᵀ)`. -/
theorem matrixSparsityGraph_otNormalSchurN {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {V : Matrix ι κ ℝ}
    (hV : ∀ i j, 0 ≤ V i j) (hN : ∀ j, 0 < ∑ i, V i j) :
    matrixSparsityGraph (otNormalSchurN V) = matrixSparsityGraph (V * Vᵀ) := by
  rw [← otNormalSchurM_transpose]
  simpa only [Matrix.transpose_transpose] using
    matrixSparsityGraph_otNormalSchurM (V := Vᵀ) (fun j i ↦ hV i j) hN

/-- Diagonally shifted Schur complement `otNormalSchurM V + δ • 1` on sink nodes `κ`. -/
noncomputable def shiftedSchurM {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (V : Matrix ι κ ℝ) (δ : ℝ) :
    Matrix κ κ ℝ :=
  otNormalSchurM V + δ • 1

/-- Definitional expansion of `shiftedSchurM`. -/
theorem shiftedSchurM_def {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (V : Matrix ι κ ℝ) (δ : ℝ) :
    shiftedSchurM V δ = otNormalSchurM V + δ • 1 := rfl

/-- Diagonally shifted Schur complement `otNormalSchurN V + δ • 1` on source nodes `ι`. -/
noncomputable def shiftedSchurN {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (V : Matrix ι κ ℝ) (δ : ℝ) :
    Matrix ι ι ℝ :=
  otNormalSchurN V + δ • 1

/-- Definitional expansion of `shiftedSchurN`. -/
theorem shiftedSchurN_def {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (V : Matrix ι κ ℝ) (δ : ℝ) :
    shiftedSchurN V δ = otNormalSchurN V + δ • 1 := rfl

/-- Transpose duality `shiftedSchurN Vᵀ δ = shiftedSchurM V δ`. -/
theorem shiftedSchurN_transpose {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (V : Matrix ι κ ℝ) (δ : ℝ) :
    shiftedSchurN Vᵀ δ = shiftedSchurM V δ := by
  rw [shiftedSchurN_def, otNormalSchurN_transpose, ← shiftedSchurM_def]

/-- Transpose duality `shiftedSchurM Vᵀ δ = shiftedSchurN V δ`. -/
theorem shiftedSchurM_transpose {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (V : Matrix ι κ ℝ) (δ : ℝ) :
    shiftedSchurM Vᵀ δ = shiftedSchurN V δ := by
  rw [shiftedSchurM_def, otNormalSchurM_transpose, ← shiftedSchurN_def]

/-- Symmetry of `shiftedSchurM V δ`. -/
theorem isSymm_shiftedSchurM {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (V : Matrix ι κ ℝ) (δ : ℝ) :
    (shiftedSchurM V δ).IsSymm :=
  (isSymm_otNormalSchurM V).add (Matrix.isSymm_one.smul δ)

/-- Symmetry of `shiftedSchurN V δ`. -/
theorem isSymm_shiftedSchurN {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (V : Matrix ι κ ℝ) (δ : ℝ) :
    (shiftedSchurN V δ).IsSymm :=
  (isSymm_otNormalSchurN V).add (Matrix.isSymm_one.smul δ)

/-- **Exact Strict Diagonal Dominance Margin of `shiftedSchurM`**: when `V ≥ 0`, all row sums of `V`
are strictly positive, and `0 < δ`, every row `k` satisfies
`|shiftedSchurM V δ k k| - ∑ i ∈ Finset.univ.erase k, |shiftedSchurM V δ k i| = δ`. -/
theorem abs_diag_sub_sum_offDiag_shiftedSchurM {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {V : Matrix ι κ ℝ}
    (hV : ∀ i j, 0 ≤ V i j) (hM : ∀ i, 0 < ∑ j, V i j) {δ : ℝ} (hδ : 0 < δ) (k : κ) :
    |shiftedSchurM V δ k k| - ∑ i ∈ Finset.univ.erase k, |shiftedSchurM V δ k i| = δ := by
  have hdiag_nonneg := otNormalSchurM_apply_self_nonneg hV hM k
  have hdiag : |shiftedSchurM V δ k k| = |otNormalSchurM V k k| + δ := by
    rw [shiftedSchurM_def, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one, abs_of_nonneg (add_nonneg hdiag_nonneg hδ.le), abs_of_nonneg hdiag_nonneg]
  have hoff : ∑ i ∈ Finset.univ.erase k, |shiftedSchurM V δ k i| =
      ∑ i ∈ Finset.univ.erase k, |otNormalSchurM V k i| := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : k ≠ i := (Finset.ne_of_mem_erase hi).symm
    rw [shiftedSchurM_def, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hne,
      smul_eq_mul, mul_zero, add_zero]
  rw [hdiag, hoff]
  linarith [abs_diag_sub_sum_offDiag_otNormalSchurM hV hM k]

/-- Strict row diagonal dominance of `shiftedSchurM V δ` for `0 < δ`. -/
theorem sum_offDiag_lt_abs_diag_shiftedSchurM {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {V : Matrix ι κ ℝ}
    (hV : ∀ i j, 0 ≤ V i j) (hM : ∀ i, 0 < ∑ j, V i j) {δ : ℝ} (hδ : 0 < δ) (k : κ) :
    ∑ i ∈ Finset.univ.erase k, |shiftedSchurM V δ k i| < |shiftedSchurM V δ k k| := by
  linarith [abs_diag_sub_sum_offDiag_shiftedSchurM hV hM hδ k]

/-- **Exact Strict Diagonal Dominance Margin of `shiftedSchurN`**: when `V ≥ 0`, all column sums of
`V` are strictly positive, and `0 < δ`, every row `k` satisfies
`|shiftedSchurN V δ k k| - ∑ i ∈ Finset.univ.erase k, |shiftedSchurN V δ k i| = δ`. -/
theorem abs_diag_sub_sum_offDiag_shiftedSchurN {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {V : Matrix ι κ ℝ}
    (hV : ∀ i j, 0 ≤ V i j) (hN : ∀ j, 0 < ∑ i, V i j) {δ : ℝ} (hδ : 0 < δ) (k : ι) :
    |shiftedSchurN V δ k k| - ∑ i ∈ Finset.univ.erase k, |shiftedSchurN V δ k i| = δ := by
  rw [← shiftedSchurM_transpose]
  exact abs_diag_sub_sum_offDiag_shiftedSchurM (fun j i ↦ hV i j) hN hδ k

/-- Strict row diagonal dominance of `shiftedSchurN V δ` for `0 < δ`. -/
theorem sum_offDiag_lt_abs_diag_shiftedSchurN {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {V : Matrix ι κ ℝ}
    (hV : ∀ i j, 0 ≤ V i j) (hN : ∀ j, 0 < ∑ i, V i j) {δ : ℝ} (hδ : 0 < δ) (k : ι) :
    ∑ i ∈ Finset.univ.erase k, |shiftedSchurN V δ k i| < |shiftedSchurN V δ k k| := by
  linarith [abs_diag_sub_sum_offDiag_shiftedSchurN hV hN hδ k]

/-- **Positive Definiteness of `shiftedSchurM`**: when `V ≥ 0`, all row sums of `V` are strictly
positive, and `0 < δ`, `shiftedSchurM V δ` is strictly positive definite. -/
theorem posDef_shiftedSchurM {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {V : Matrix ι κ ℝ}
    (hV : ∀ i j, 0 ≤ V i j) (hM : ∀ i, 0 < ∑ j, V i j) {δ : ℝ} (hδ : 0 < δ) :
    (shiftedSchurM V δ).PosDef := by
  rw [shiftedSchurM_def]
  exact Matrix.PosDef.posSemidef_add (posSemidef_otNormalSchurM hV hM)
    (Matrix.PosDef.one.smul hδ)

/-- **Positive Definiteness of `shiftedSchurN`**: when `V ≥ 0`, all column sums of `V` are strictly
positive, and `0 < δ`, `shiftedSchurN V δ` is strictly positive definite. -/
theorem posDef_shiftedSchurN {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {V : Matrix ι κ ℝ}
    (hV : ∀ i j, 0 ≤ V i j) (hN : ∀ j, 0 < ∑ i, V i j) {δ : ℝ} (hδ : 0 < δ) :
    (shiftedSchurN V δ).PosDef := by
  rw [← shiftedSchurM_transpose]
  exact posDef_shiftedSchurM (fun j i ↦ hV i j) hN hδ

/-- Invertibility of `shiftedSchurM V δ` when `V ≥ 0`, all row sums are positive, and `0 < δ`. -/
theorem isUnit_shiftedSchurM {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {V : Matrix ι κ ℝ}
    (hV : ∀ i j, 0 ≤ V i j) (hM : ∀ i, 0 < ∑ j, V i j) {δ : ℝ} (hδ : 0 < δ) :
    IsUnit (shiftedSchurM V δ) :=
  (posDef_shiftedSchurM hV hM hδ).isUnit

/-- Invertibility of `shiftedSchurN V δ` when `V ≥ 0`, all column sums are positive, and `0 < δ`. -/
theorem isUnit_shiftedSchurN {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {V : Matrix ι κ ℝ}
    (hV : ∀ i j, 0 ≤ V i j) (hN : ∀ j, 0 < ∑ i, V i j) {δ : ℝ} (hδ : 0 < δ) :
    IsUnit (shiftedSchurN V δ) :=
  (posDef_shiftedSchurN hV hN hδ).isUnit

/-- Shifting the diagonal by `δ • 1` preserves the off-diagonal sparsity graph of
`otNormalSchurM`. -/
theorem matrixSparsityGraph_shiftedSchurM_eq {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (V : Matrix ι κ ℝ) (δ : ℝ) :
    matrixSparsityGraph (shiftedSchurM V δ) = matrixSparsityGraph (otNormalSchurM V) := by
  have hdiag : (δ • (1 : Matrix κ κ ℝ)) = Matrix.diagonal (fun _ ↦ δ) := by
    ext j₁ j₂; by_cases h : j₁ = j₂ <;> simp [h]
  rw [shiftedSchurM_def, hdiag, matrixSparsityGraph_add_diagonal]

/-- Shifting the diagonal by `δ • 1` preserves the off-diagonal sparsity graph of
`otNormalSchurN`. -/
theorem matrixSparsityGraph_shiftedSchurN_eq {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (V : Matrix ι κ ℝ) (δ : ℝ) :
    matrixSparsityGraph (shiftedSchurN V δ) = matrixSparsityGraph (otNormalSchurN V) := by
  rw [← shiftedSchurM_transpose, matrixSparsityGraph_shiftedSchurM_eq, otNormalSchurM_transpose]

/-- When `V ≥ 0` and all row sums of `V` are strictly positive, `shiftedSchurM V δ` has the exact
same undirected sparsity graph as `Vᵀ * V`. -/
theorem matrixSparsityGraph_shiftedSchurM {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {V : Matrix ι κ ℝ}
    (hV : ∀ i j, 0 ≤ V i j) (hM : ∀ i, 0 < ∑ j, V i j) (δ : ℝ) :
    matrixSparsityGraph (shiftedSchurM V δ) = matrixSparsityGraph (Vᵀ * V) := by
  rw [matrixSparsityGraph_shiftedSchurM_eq, matrixSparsityGraph_otNormalSchurM hV hM]

/-- When `V ≥ 0` and all column sums of `V` are strictly positive, `shiftedSchurN V δ` has the exact
same undirected sparsity graph as `V * Vᵀ`. -/
theorem matrixSparsityGraph_shiftedSchurN {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {V : Matrix ι κ ℝ}
    (hV : ∀ i j, 0 ≤ V i j) (hN : ∀ j, 0 < ∑ i, V i j) (δ : ℝ) :
    matrixSparsityGraph (shiftedSchurN V δ) = matrixSparsityGraph (V * Vᵀ) := by
  rw [matrixSparsityGraph_shiftedSchurN_eq, matrixSparsityGraph_otNormalSchurN hV hN]

/-- Every positive definite real matrix `A` with chordal sparsity pattern admits a symmetric
permutation `σ` producing a Cholesky factor with zero fill-in relative to `A.supportPattern`. -/
theorem exists_hasZeroFillInCholesky_of_hasChordalSparsity {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} (hA : A.PosDef) (hCh : HasChordalSparsity A) :
    ∃ σ : Fin (Fintype.card n) ≃ n, HasZeroFillInCholesky A.supportPattern hA σ := by
  have hSymmMat : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
  have hSymm : ∀ u v, (u, v) ∈ A.supportPattern → (v, u) ∈ A.supportPattern := by
    intro u v h
    rw [Matrix.mem_supportPattern_iff] at h ⊢
    rwa [hSymmMat.apply u v]
  have hDiag : ∀ u, (u, u) ∈ A.supportPattern :=
    fun u ↦ Matrix.mem_supportPattern_iff.mpr (hA.diag_pos (i := u)).ne'
  have hPat : IsChordalPattern A.supportPattern :=
    hasChordalSparsity_iff_isChordalPattern.mp hCh
  exact (isChordalPattern_iff_forall_posDef_subset_zeroFillIn hSymm hDiag).mp
    hPat A hA Set.Subset.rfl

/-- **Chordal Sparsity of `otNormalSchurM` under Acyclic Primary Graph**: if `V ≥ 0`, all row sums
of `V` are strictly positive, and `primaryBipartiteGraph V` is acyclic, then `otNormalSchurM V` has
chordal sparsity pattern. -/
theorem hasChordalSparsity_otNormalSchurM {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {V : Matrix ι κ ℝ}
    (hV : ∀ i j, 0 ≤ V i j) (hM : ∀ i, 0 < ∑ j, V i j)
    (hAc : (primaryBipartiteGraph V).IsAcyclic) :
    HasChordalSparsity (otNormalSchurM V) := by
  rw [hasChordalSparsity_iff, matrixSparsityGraph_otNormalSchurM hV hM, ← hasChordalSparsity_iff]
  exact hasChordalSparsity_transpose_mul_of_isAcyclic hAc

/-- **Chordal Sparsity of `otNormalSchurN` under Acyclic Primary Graph**: if `V ≥ 0`, all column
sums of `V` are strictly positive, and `primaryBipartiteGraph V` is acyclic, then `otNormalSchurN V`
has chordal sparsity pattern. -/
theorem hasChordalSparsity_otNormalSchurN {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {V : Matrix ι κ ℝ}
    (hV : ∀ i j, 0 ≤ V i j) (hN : ∀ j, 0 < ∑ i, V i j)
    (hAc : (primaryBipartiteGraph V).IsAcyclic) :
    HasChordalSparsity (otNormalSchurN V) := by
  rw [hasChordalSparsity_iff, matrixSparsityGraph_otNormalSchurN hV hN, ← hasChordalSparsity_iff]
  exact hasChordalSparsity_mul_transpose_of_isAcyclic hAc

/-- **Chordal Sparsity of `shiftedSchurM` under Acyclic Primary Graph**: if `V ≥ 0`, all row sums of
`V` are strictly positive, and `primaryBipartiteGraph V` is acyclic, then `shiftedSchurM V δ` has
chordal sparsity pattern for every real shift `δ`. -/
theorem hasChordalSparsity_shiftedSchurM {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {V : Matrix ι κ ℝ}
    (hV : ∀ i j, 0 ≤ V i j) (hM : ∀ i, 0 < ∑ j, V i j)
    (hAc : (primaryBipartiteGraph V).IsAcyclic) (δ : ℝ) :
    HasChordalSparsity (shiftedSchurM V δ) := by
  rw [hasChordalSparsity_iff, matrixSparsityGraph_shiftedSchurM_eq, ← hasChordalSparsity_iff]
  exact hasChordalSparsity_otNormalSchurM hV hM hAc

/-- **Chordal Sparsity of `shiftedSchurN` under Acyclic Primary Graph**: if `V ≥ 0`, all column sums
of `V` are strictly positive, and `primaryBipartiteGraph V` is acyclic, then `shiftedSchurN V δ` has
chordal sparsity pattern for every real shift `δ`. -/
theorem hasChordalSparsity_shiftedSchurN {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {V : Matrix ι κ ℝ}
    (hV : ∀ i j, 0 ≤ V i j) (hN : ∀ j, 0 < ∑ i, V i j)
    (hAc : (primaryBipartiteGraph V).IsAcyclic) (δ : ℝ) :
    HasChordalSparsity (shiftedSchurN V δ) := by
  rw [hasChordalSparsity_iff, matrixSparsityGraph_shiftedSchurN_eq, ← hasChordalSparsity_iff]
  exact hasChordalSparsity_otNormalSchurN hV hN hAc

/-- **Zero-Fill-In Cholesky Factorization of `shiftedSchurM`**: when `V ≥ 0`, all row sums of `V`
are strictly positive, `primaryBipartiteGraph V` is acyclic, and `0 < δ`, `shiftedSchurM V δ` admits
a symmetric permutation `σ` producing a Cholesky factor with zero fill-in. -/
theorem exists_hasZeroFillInCholesky_shiftedSchurM {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {V : Matrix ι κ ℝ}
    (hV : ∀ i j, 0 ≤ V i j) (hM : ∀ i, 0 < ∑ j, V i j)
    (hAc : (primaryBipartiteGraph V).IsAcyclic) {δ : ℝ} (hδ : 0 < δ) :
    ∃ σ : Fin (Fintype.card κ) ≃ κ,
      HasZeroFillInCholesky (shiftedSchurM V δ).supportPattern (posDef_shiftedSchurM hV hM hδ) σ :=
  exists_hasZeroFillInCholesky_of_hasChordalSparsity
    (posDef_shiftedSchurM hV hM hδ) (hasChordalSparsity_shiftedSchurM hV hM hAc δ)

/-- **Zero-Fill-In Cholesky Factorization of `shiftedSchurN`**: when `V ≥ 0`, all column sums of `V`
are strictly positive, `primaryBipartiteGraph V` is acyclic, and `0 < δ`, `shiftedSchurN V δ` admits
a symmetric permutation `σ` producing a Cholesky factor with zero fill-in. -/
theorem exists_hasZeroFillInCholesky_shiftedSchurN {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {V : Matrix ι κ ℝ}
    (hV : ∀ i j, 0 ≤ V i j) (hN : ∀ j, 0 < ∑ i, V i j)
    (hAc : (primaryBipartiteGraph V).IsAcyclic) {δ : ℝ} (hδ : 0 < δ) :
    ∃ σ : Fin (Fintype.card ι) ≃ ι,
      HasZeroFillInCholesky (shiftedSchurN V δ).supportPattern (posDef_shiftedSchurN hV hN hδ) σ :=
  exists_hasZeroFillInCholesky_of_hasChordalSparsity
    (posDef_shiftedSchurN hV hN hδ) (hasChordalSparsity_shiftedSchurN hV hN hAc δ)

/-- **End-to-End Kantorovich Optimal Transport Zero-Fill-In Cholesky Theorem**: for any strictly
positive balanced marginals `a : ι → ℝ`, `b : κ → ℝ` (`∀ i, 0 < a i`, `∀ j, 0 < b j`,
`∑ i, a i = ∑ j, b j`), any cost matrix `C : Matrix ι κ ℝ`, and any positive diagonal shift
`0 < δ`, there exists an optimal vertex coupling `P` with acyclic primary bipartite graph and at
most `Fintype.card ι + Fintype.card κ - 1` nonzeros such that both unshifted Schur complements
`otNormalSchurN P` and `otNormalSchurM P` have chordal sparsity patterns and both diagonally lifted
Schur complements `shiftedSchurN P δ` and `shiftedSchurM P δ` are positive definite and admit
symmetric permutations with zero Cholesky fill-in. -/
theorem exists_optimalCoupling_zeroFillIn_shiftedSchur {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    (hsum : ∑ i, a i = ∑ j, b j) (C : Matrix ι κ ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : Matrix ι κ ℝ,
      IsOptimalCoupling a b C P ∧
      P ∈ (couplingRegion a b).extremePoints ℝ ∧
      (primaryBipartiteGraph P).IsAcyclic ∧
      P.nnz ≤ Fintype.card ι + Fintype.card κ - 1 ∧
      HasChordalSparsity (otNormalSchurN P) ∧
      HasChordalSparsity (otNormalSchurM P) ∧
      ∃ (hPosN : (shiftedSchurN P δ).PosDef) (hPosM : (shiftedSchurM P δ).PosDef)
        (σN : Fin (Fintype.card ι) ≃ ι) (σM : Fin (Fintype.card κ) ≃ κ),
        HasZeroFillInCholesky (shiftedSchurN P δ).supportPattern hPosN σN ∧
        HasZeroFillInCholesky (shiftedSchurM P δ).supportPattern hPosM σM := by
  have hne : (couplingRegion a b).Nonempty :=
    couplingRegion_nonempty_iff.mpr ⟨fun i ↦ (ha i).le, fun j ↦ (hb j).le, hsum⟩
  obtain ⟨P, hOpt, hExt, hAc, hNnz⟩ := exists_isOptimalCoupling_isAcyclic_and_nnz_le C hne
  have hPmem : P ∈ couplingRegion a b := hOpt.mem_couplingRegion
  have hP_nonneg : ∀ i j, 0 ≤ P i j := nonneg_of_mem_couplingRegion hPmem
  have hPM : ∀ i, 0 < ∑ j, P i j := fun i ↦ by
    rw [row_sum_of_mem_couplingRegion hPmem i]; exact ha i
  have hPN : ∀ j, 0 < ∑ i, P i j := fun j ↦ by
    rw [col_sum_of_mem_couplingRegion hPmem j]; exact hb j
  obtain ⟨σN, hZFN⟩ := exists_hasZeroFillInCholesky_shiftedSchurN hP_nonneg hPN hAc hδ
  obtain ⟨σM, hZFM⟩ := exists_hasZeroFillInCholesky_shiftedSchurM hP_nonneg hPM hAc hδ
  exact ⟨P, hOpt, hExt, hAc, hNnz,
    hasChordalSparsity_otNormalSchurN hP_nonneg hPN hAc,
    hasChordalSparsity_otNormalSchurM hP_nonneg hPM hAc,
    posDef_shiftedSchurN hP_nonneg hPN hδ,
    posDef_shiftedSchurM hP_nonneg hPM hδ,
    σN, σM, hZFN, hZFM⟩

/-- Relative support-cardinality drop `((supportCard k : ℝ) - (supportCard (k + 5) : ℝ)) /
(supportCard k : ℝ)` over five interior-point iterations. -/
noncomputable def supportRelDrop5 (supportCard : ℕ → ℕ) (k : ℕ) : ℝ :=
  ((supportCard k : ℝ) - (supportCard (k + 5) : ℝ)) / (supportCard k : ℝ)

/-- Definitional expansion of `supportRelDrop5`. -/
theorem supportRelDrop5_def (supportCard : ℕ → ℕ) (k : ℕ) :
    supportRelDrop5 supportCard k =
      ((supportCard k : ℝ) - (supportCard (k + 5) : ℝ)) / (supportCard k : ℝ) := rfl

/-- Switching predicate from preconditioned conjugate gradient to direct Cholesky factorization when
the active support at step `k` is nonempty and the 5-step relative drop reaches threshold `τ`. -/
def isDirectSwitchTriggered (τ : ℝ) (supportCard : ℕ → ℕ) (k : ℕ) : Prop :=
  0 < supportCard k ∧ τ ≤ supportRelDrop5 supportCard k

/-- Definitional expansion of `isDirectSwitchTriggered`. -/
theorem isDirectSwitchTriggered_def (τ : ℝ) (supportCard : ℕ → ℕ) (k : ℕ) :
    isDirectSwitchTriggered τ supportCard k =
      (0 < supportCard k ∧ τ ≤ supportRelDrop5 supportCard k) := rfl

@[simp, grind =]
theorem isDirectSwitchTriggered_iff {τ : ℝ} {supportCard : ℕ → ℕ} {k : ℕ} :
    isDirectSwitchTriggered τ supportCard k ↔
      0 < supportCard k ∧ τ ≤ supportRelDrop5 supportCard k := Iff.rfl

/-- Triggering the direct-solver switch bounds the support size five iterations later by
`(supportCard (k + 5) : ℝ) ≤ (1 - τ) * (supportCard k : ℝ)`. -/
theorem supportCard_add_five_le_of_isDirectSwitchTriggered {τ : ℝ} {supportCard : ℕ → ℕ} {k : ℕ}
    (h : isDirectSwitchTriggered τ supportCard k) :
    (supportCard (k + 5) : ℝ) ≤ (1 - τ) * (supportCard k : ℝ) := by
  obtain ⟨hk, hdrop⟩ := isDirectSwitchTriggered_iff.mp h
  have hk_pos : (0 : ℝ) < (supportCard k : ℝ) := Nat.cast_pos.mpr hk
  rw [supportRelDrop5_def, le_div_iff₀ hk_pos] at hdrop
  linarith

/-- For any positive threshold `0 < τ`, triggering `isDirectSwitchTriggered τ supportCard k` implies
a strict decrease `supportCard (k + 5) < supportCard k` in active support cardinality. -/
theorem supportCard_add_five_lt_of_isDirectSwitchTriggered {τ : ℝ} (hτ : 0 < τ)
    {supportCard : ℕ → ℕ} {k : ℕ} (h : isDirectSwitchTriggered τ supportCard k) :
    supportCard (k + 5) < supportCard k := by
  have hle := supportCard_add_five_le_of_isDirectSwitchTriggered h
  have hk_pos : (0 : ℝ) < (supportCard k : ℝ) := Nat.cast_pos.mpr h.1
  have hlt_real : (supportCard (k + 5) : ℝ) < (supportCard k : ℝ) := by
    nlinarith
  exact Nat.cast_lt.mp hlt_real

/-- Connecting the solver-switching support count to the bipartite graph formulation: the edge count
of `primaryBipartiteGraph V` equals the number `V.nnz` of nonzero entries in `V`. -/
theorem card_edgeFinset_primaryBipartiteGraph_eq_nnz {ι κ : Type*} [Fintype ι] [Fintype κ]
    (V : Matrix ι κ ℝ) [DecidableRel (primaryBipartiteGraph V).Adj] :
    (primaryBipartiteGraph V).edgeFinset.card = V.nnz :=
  card_edgeFinset_primaryBipartiteGraph V

end SparsityShiftAndCholesky

/-! ### 2. Spanning-Tree Couplings and Non-Degenerate `Fin 3 × Fin 3` Optimal Witness -/

section SpanningTreeWitness

/-- Exact spanning-tree characterization for `primaryBipartiteGraph V`: it is a tree if and only if
it is connected and `V.nnz + 1 = Fintype.card ι + Fintype.card κ`. -/
theorem isTree_primaryBipartiteGraph_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    (V : Matrix ι κ ℝ) :
    (primaryBipartiteGraph V).IsTree ↔
      (primaryBipartiteGraph V).Connected ∧ V.nnz + 1 = Fintype.card ι + Fintype.card κ := by
  rw [SimpleGraph.isTree_iff_connected_and_card, Nat.card_coe_set_eq,
    ncard_edgeSet_primaryBipartiteGraph, Nat.card_eq_fintype_card, Fintype.card_sum]

/-- **Concrete Non-Degenerate `Fin 3 × Fin 3` Intended-Domain Witness**: for uneven positive
marginals `a = ![1, 2, 3]` and `b = ![2, 2, 2]` with `gridCostL1` pixel distances, the non-diagonal
coupling `P = ![![1, 0, 0], ![1, 1, 0], ![0, 1, 2]]` simultaneously satisfies:
1. `IsOptimalCoupling a b C P` and `P ∈ (couplingRegion a b).extremePoints ℝ`,
2. `P.nnz = 5`, `(primaryBipartiteGraph P).IsAcyclic`, and `(primaryBipartiteGraph P).Connected`,
3. `(otNormalSchurM P).rank = 2` and `(otNormalSchurN P).rank = 2`,
4. `HasChordalSparsity (otNormalSchurM P)` and `HasChordalSparsity (otNormalSchurN P)`,
5. `(shiftedSchurM P 1).PosDef` and existence of a zero-fill-in Cholesky permutation
   `σ : Fin 3 ≃ Fin 3`. -/
theorem spanning_tree_optimal_schur_witness_fin_three :
    let a : Fin 3 → ℝ := ![1, 2, 3]
    let b : Fin 3 → ℝ := ![2, 2, 2]
    let C : Matrix (Fin 3) (Fin 3) ℝ := gridCostL1 (fun i : Fin 3 ↦ ((i : ℝ), 0))
    let P : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 0, 0], ![1, 1, 0], ![0, 1, 2]]
    IsOptimalCoupling a b C P ∧
      P ∈ (couplingRegion a b).extremePoints ℝ ∧
      P.nnz = 5 ∧
      (primaryBipartiteGraph P).IsAcyclic ∧
      (primaryBipartiteGraph P).Connected ∧
      (otNormalSchurM P).rank = 2 ∧
      (otNormalSchurN P).rank = 2 ∧
      HasChordalSparsity (otNormalSchurM P) ∧
      HasChordalSparsity (otNormalSchurN P) ∧
      ∃ (hPos : (shiftedSchurM P 1).PosDef) (σ : Fin 3 ≃ Fin 3),
        HasZeroFillInCholesky (shiftedSchurM P 1).supportPattern hPos σ := by
  intro a b C P
  have hP_nonneg : ∀ i j : Fin 3, 0 ≤ P i j := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [P]
  have hP_mem : P ∈ couplingRegion a b := by
    rw [mem_couplingRegion_iff_sum]
    refine ⟨hP_nonneg, fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> norm_num [Fin.sum_univ_three, P, a]
    · fin_cases j <;> norm_num [Fin.sum_univ_three, P, b]
  let y : Fin 3 ⊕ Fin 3 → ℝ := Sum.elim ![0, 1, 2] ![0, -1, -2]
  have hy_dual : LinearProgramming.IsDualFeasible (otConstraintMatrix (Fin 3) (Fin 3)) C.vec y := by
    rw [isDualFeasible_otConstraintMatrix_iff]
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [y, C, gridCostL1_apply]
  have hcs : ∀ ji : Fin 3 × Fin 3,
      LinearProgramming.dualSlack (otConstraintMatrix (Fin 3) (Fin 3)) C.vec y ji * P.vec ji =
        0 := by
    rintro ⟨j, i⟩
    rw [dualSlack_otConstraintMatrix_apply]
    fin_cases i <;> fin_cases j <;> norm_num [y, C, P, Matrix.vec, gridCostL1_apply]
  have hP_opt : IsOptimalCoupling a b C P :=
    isOptimalCoupling_iff_isPrimalOptimal.mpr
      (LinearProgramming.isPrimalOptimal_of_complementary_slackness
        (mem_couplingRegion_iff_isPrimalFeasible.mp hP_mem) hy_dual hcs)
  have hP_nnz : P.nnz = 5 := by
    have heq : P.supportPattern =
        (({(0, 0), (1, 0), (1, 1), (2, 1), (2, 2)} : Finset (Fin 3 × Fin 3)) :
          Set (Fin 3 × Fin 3)) := by
      ext ⟨i, j⟩
      rw [Matrix.mem_supportPattern_iff]
      fin_cases i <;> fin_cases j <;> simp [P]
    rw [Matrix.nnz_def, heq, Set.ncard_coe_finset]
    decide
  have hConn : (primaryBipartiteGraph P).Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    have e00 : (primaryBipartiteGraph P).Adj (.inl 0) (.inr 0) := by
      rw [primaryBipartiteGraph_adj_inl_inr]; norm_num [P]
    have e01 : (primaryBipartiteGraph P).Adj (.inr 0) (.inl 1) := by
      rw [primaryBipartiteGraph_adj_inr_inl]; norm_num [P]
    have e11 : (primaryBipartiteGraph P).Adj (.inl 1) (.inr 1) := by
      rw [primaryBipartiteGraph_adj_inl_inr]; norm_num [P]
    have e12 : (primaryBipartiteGraph P).Adj (.inr 1) (.inl 2) := by
      rw [primaryBipartiteGraph_adj_inr_inl]; norm_num [P]
    have e22 : (primaryBipartiteGraph P).Adj (.inl 2) (.inr 2) := by
      rw [primaryBipartiteGraph_adj_inl_inr]; norm_num [P]
    refine ⟨.inl 0, fun w ↦ ?_⟩
    cases w with
    | inl i =>
      fin_cases i
      · exact .rfl
      · exact ⟨.cons e00 (.cons e01 .nil)⟩
      · exact ⟨.cons e00 (.cons e01 (.cons e11 (.cons e12 .nil)))⟩
    | inr j =>
      fin_cases j
      · exact ⟨.cons e00 .nil⟩
      · exact ⟨.cons e00 (.cons e01 (.cons e11 .nil))⟩
      · exact ⟨.cons e00 (.cons e01 (.cons e11 (.cons e12 (.cons e22 .nil))))⟩
  have hTree : (primaryBipartiteGraph P).IsTree :=
    (isTree_primaryBipartiteGraph_iff P).mpr ⟨hConn, by rw [hP_nnz, Fintype.card_fin]⟩
  have hAc : (primaryBipartiteGraph P).IsAcyclic := hTree.isAcyclic
  have hExt : P ∈ (couplingRegion a b).extremePoints ℝ :=
    mem_extremePoints_couplingRegion_iff.mpr ⟨hP_mem, hAc⟩
  have hPM : ∀ i : Fin 3, 0 < ∑ j : Fin 3, P i j :=
    row_sum_pos_of_connected_primaryBipartiteGraph hP_nonneg hConn
  have hPN : ∀ j : Fin 3, 0 < ∑ i : Fin 3, P i j :=
    col_sum_pos_of_connected_primaryBipartiteGraph hP_nonneg hConn
  have hRankM : (otNormalSchurM P).rank = 2 := by
    simpa using rank_otNormalSchurM_of_connected hP_nonneg hConn
  have hRankN : (otNormalSchurN P).rank = 2 := by
    simpa using rank_otNormalSchurN_of_connected hP_nonneg hConn
  have hChM : HasChordalSparsity (otNormalSchurM P) :=
    hasChordalSparsity_otNormalSchurM hP_nonneg hPM hAc
  have hChN : HasChordalSparsity (otNormalSchurN P) :=
    hasChordalSparsity_otNormalSchurN hP_nonneg hPN hAc
  obtain ⟨σ, hZF⟩ := exists_hasZeroFillInCholesky_shiftedSchurM hP_nonneg hPM hAc zero_lt_one
  exact ⟨hP_opt, hExt, hP_nnz, hAc, hConn, hRankM, hRankN, hChM, hChN,
    posDef_shiftedSchurM hP_nonneg hPM zero_lt_one, σ, hZF⟩

end SpanningTreeWitness

end Papers.arxiv_2206_11009

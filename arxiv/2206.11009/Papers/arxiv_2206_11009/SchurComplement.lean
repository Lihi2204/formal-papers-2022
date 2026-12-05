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

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2206_11009.ChordalMatrix
public import Papers.arxiv_2206_11009.SparseIPM

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Schur Complements, Weak Diagonal Dominance, Positive Semidefiniteness, and Rank Deficiency

This module formalizes under standard Lean axioms the Schur-complement block linear elimination,
row-sum identities, exact weak diagonal dominance, positive semidefiniteness, and rank deficiency
by one of the discrete optimal transport normal equations from Section 4 of Zanetti and Gondzio
(`arXiv:2206.11009v2`):

1. **General and optimal-transport Schur complements and block linear elimination**:
   `otSchurN`, `otSchurM`, `otNormalSchurN`, and `otNormalSchurM` formalize the two Schur
   complements $S_N = M - V N^{-1} V^T$ and $S_M = N - V^T M^{-1} V$, their symmetry and transpose
   duality, explicit inverses of the diagonal blocks `otDiagM` and `otDiagN`, bidirectional block
   elimination equivalences for both singular (`fromBlocks_mulVec_eq_iff_otSchurM`,
   `fromBlocks_mulVec_eq_iff_otSchurN`) and invertible (`fromBlocks_mulVec_eq_iff_otSchurM_inv`,
   `fromBlocks_mulVec_eq_iff_otSchurN_inv`) Schur complements, and the `Fin 2 × Fin 2`
   counterexample `otSchurN_printed_formula_counterexample` for the printed line-368 formula.
2. **Row-sum identities and exact weak diagonal dominance**:
   `transpose_mul_otDiagM_inv_mul_mulVec_onesVec`, `otNormalSchurM_mulVec_onesVec`,
   `otNormalSchurM_apply_nonpos_of_ne`, `otNormalSchurM_apply_self_nonneg`,
   `abs_diag_sub_sum_offDiag_otNormalSchurM`, and `sum_offDiag_le_abs_diag_otNormalSchurM` (together
   with their transpose counterparts for `otNormalSchurN`) establish $V^T M^{-1} V \mathbf{e}_n =
   N \mathbf{e}_n$, $S_M \mathbf{e}_n = \mathbf{0}$, Z-matrix sign structure, and the exact
   weak-diagonal-dominance balance $|(S_M)_{kk}| - \sum_{i \neq k} |(S_M)_{ki}| = 0$.
3. **Positive semidefiniteness and exact rank deficiency by one**:
   `dotProduct_otNormalSchurM_mulVec` expresses $\mathbf{x}^T S_M \mathbf{x}$ as a weighted sum of
   squares over the edges of the bipartite transport graph, yielding `posSemidef_otNormalSchurM`,
   `posSemidef_otNormalSchurN`, rank upper bounds `rank_otNormalSchurM_le` and
   `rank_otNormalSchurN_le`, and—whenever `primaryBipartiteGraph V` is connected (including every
   strictly positive dense IPM iterate)—exact kernel characterization
   `ker_otNormalSchurM_of_connected` and rank formulas `rank_otNormalSchurM_of_connected`
   ($\mathrm{rank}(S_M) = n - 1$) and `rank_otNormalSchurN_of_connected`
   ($\mathrm{rank}(S_N) = m - 1$).

## Main declarations

- **Schur complements & block elimination**: `Papers.arxiv_2206_11009.otSchurN`,
  `Papers.arxiv_2206_11009.otSchurM`, `Papers.arxiv_2206_11009.otNormalSchurN`,
  `Papers.arxiv_2206_11009.otNormalSchurM`, `Papers.arxiv_2206_11009.isUnit_otDiagM`,
  `Papers.arxiv_2206_11009.otDiagM_inv`, `Papers.arxiv_2206_11009.isUnit_otDiagN`,
  `Papers.arxiv_2206_11009.otDiagN_inv`,
  `Papers.arxiv_2206_11009.fromBlocks_mulVec_eq_iff_otSchurM`,
  `Papers.arxiv_2206_11009.fromBlocks_mulVec_eq_iff_otSchurN`,
  `Papers.arxiv_2206_11009.fromBlocks_mulVec_eq_iff_otSchurM_inv`,
  `Papers.arxiv_2206_11009.fromBlocks_mulVec_eq_iff_otSchurN_inv`,
  `Papers.arxiv_2206_11009.otSchurN_printed_formula_counterexample`.
- **Row sums & weak diagonal dominance**:
  `Papers.arxiv_2206_11009.transpose_mul_otDiagM_inv_mul_mulVec_onesVec`,
  `Papers.arxiv_2206_11009.otNormalSchurM_mulVec_onesVec`,
  `Papers.arxiv_2206_11009.otNormalSchurM_apply_nonpos_of_ne`,
  `Papers.arxiv_2206_11009.otNormalSchurM_apply_self_nonneg`,
  `Papers.arxiv_2206_11009.abs_diag_sub_sum_offDiag_otNormalSchurM`,
  `Papers.arxiv_2206_11009.sum_offDiag_le_abs_diag_otNormalSchurM`,
  `Papers.arxiv_2206_11009.mul_otDiagN_inv_mul_transpose_mulVec_onesVec`,
  `Papers.arxiv_2206_11009.otNormalSchurN_mulVec_onesVec`,
  `Papers.arxiv_2206_11009.otNormalSchurN_apply_nonpos_of_ne`,
  `Papers.arxiv_2206_11009.otNormalSchurN_apply_self_nonneg`,
  `Papers.arxiv_2206_11009.abs_diag_sub_sum_offDiag_otNormalSchurN`,
  `Papers.arxiv_2206_11009.sum_offDiag_le_abs_diag_otNormalSchurN`.
- **Positive semidefiniteness & rank deficiency**:
  `Papers.arxiv_2206_11009.dotProduct_otNormalSchurM_mulVec`,
  `Papers.arxiv_2206_11009.posSemidef_otNormalSchurM`,
  `Papers.arxiv_2206_11009.posSemidef_otNormalSchurN`,
  `Papers.arxiv_2206_11009.rank_otNormalSchurM_le`,
  `Papers.arxiv_2206_11009.rank_otNormalSchurN_le`,
  `Papers.arxiv_2206_11009.ker_otNormalSchurM_of_connected`,
  `Papers.arxiv_2206_11009.finrank_ker_otNormalSchurM_of_connected`,
  `Papers.arxiv_2206_11009.rank_otNormalSchurM_add_one_of_connected`,
  `Papers.arxiv_2206_11009.rank_otNormalSchurM_of_connected`,
  `Papers.arxiv_2206_11009.ker_otNormalSchurN_of_connected`,
  `Papers.arxiv_2206_11009.rank_otNormalSchurN_of_connected`,
  `Papers.arxiv_2206_11009.rank_otNormalSchurM_of_pos`,
  `Papers.arxiv_2206_11009.rank_otNormalSchurN_of_pos`.

## Source correspondence

`main.tex` (`arXiv:2206.11009v2`):
- Section 4 (`Solution of the normal equations`, lines 363–384):
  `otSchurN`, `otSchurM`, `otNormalSchurN`, `otNormalSchurM`, block linear elimination
  equivalences (lines 366–371), rank deficiency by one of $S_M$ and $S_N$ (line 371), row-sum
  identity $V^T M^{-1} V \mathbf{e}_n = N \mathbf{e}_n$ (line 374), and Equation (13)
  (`\label{diagdom}`, lines 378–384).

## Formalization Notes

- **Section 4, line 368 (`arXiv:2206.11009v2`)**: In the first Schur-complement elimination display
  for $\begin{bmatrix} M & V \\ V^T & N \end{bmatrix} \begin{bmatrix} \alpha_1 \\ \alpha_2
  \end{bmatrix} = \begin{bmatrix} \beta_1 \\ \beta_2 \end{bmatrix}$, the paper writes
  $\alpha_1 = S_N^{-1} (\beta_1 - V M^T \beta_2)$, $\alpha_2 = N^{-1} (\beta_2 - V^T \alpha_1)$,
  whereas eliminating $\alpha_2 = N^{-1}(\beta_2 - V^T \alpha_1)$ from $M \alpha_1 + V \alpha_2 =
  \beta_1$ yields $S_N \alpha_1 = \beta_1 - V N^{-1} \beta_2$ (moreover, when $m \neq n$, the
  product $V M^T \beta_2$ for $V \in \mathbb{R}^{m \times n}$, $M \in \mathbb{R}^{m \times m}$, and
  $\beta_2 \in \mathbb{R}^n$ is not dimensionally conformable). Even on $m = n = 2$,
  `otSchurN_printed_formula_counterexample` shows on the strictly positive scaling matrix
  $V = \begin{bmatrix} 2 & 1 \\ 1 & 2 \end{bmatrix}$ that both (1) for the exact normal-equations
  solution $\alpha_1 = (1, -1)^T$, $\alpha_2 = (0, 0)^T$ ($\beta_1 = (3, -3)^T$,
  $\beta_2 = (1, -1)^T$), $S_N \alpha_1 = \beta_1 - V N^{-1} \beta_2 = (8/3, -8/3)^T$ holds while
  $\beta_1 - V M^T \beta_2 = (0, 0)^T \neq S_N \alpha_1$, and (2) on the nonsingular positive
  definite shifted block matrix $M' = M + I$ (where $M'$, $N$, and $S'_N = M' - V N^{-1} V^T$ are
  all positive definite and invertible) with $\beta_1 = (4, -4)^T$ and $\beta_2 = (1, -1)^T$, the
  printed formula produces $\alpha_{1,\mathrm{bad}} = (0, 0)^T$ and
  $\alpha_{2,\mathrm{bad}} = (1/3, -1/3)^T$, which fails to solve the block linear system. Replacing
  $M^T$ with $N^{-1}$ yields the exact equivalences `fromBlocks_mulVec_eq_iff_otSchurN` and
  `fromBlocks_mulVec_eq_iff_otSchurN_inv`.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2206_11009

/-! ### 1. General & Optimal-Transport Schur Complements and Block Linear Elimination -/

section SchurAndElimination

/-- Upper-left Schur complement `M - V * N⁻¹ * Vᵀ` obtained by eliminating the second block of a
symmetric `2 × 2` block matrix `[M, V; Vᵀ, N]`. -/
noncomputable def otSchurN {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix ι ι ℝ) (N : Matrix κ κ ℝ) (V : Matrix ι κ ℝ) : Matrix ι ι ℝ :=
  M - V * N⁻¹ * Vᵀ

/-- Definitional expansion of `otSchurN`. -/
theorem otSchurN_def {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix ι ι ℝ) (N : Matrix κ κ ℝ) (V : Matrix ι κ ℝ) :
    otSchurN M N V = M - V * N⁻¹ * Vᵀ := rfl

/-- Lower-right Schur complement `N - Vᵀ * M⁻¹ * V` obtained by eliminating the first block of a
symmetric `2 × 2` block matrix `[M, V; Vᵀ, N]`. -/
noncomputable def otSchurM {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (N : Matrix κ κ ℝ) (V : Matrix ι κ ℝ) : Matrix κ κ ℝ :=
  N - Vᵀ * M⁻¹ * V

/-- Definitional expansion of `otSchurM`. -/
theorem otSchurM_def {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (N : Matrix κ κ ℝ) (V : Matrix ι κ ℝ) :
    otSchurM M N V = N - Vᵀ * M⁻¹ * V := rfl

/-- Symmetry of `otSchurN M N V` whenever `M` and `N` are symmetric. -/
theorem isSymm_otSchurN {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    {M : Matrix ι ι ℝ} {N : Matrix κ κ ℝ} (hM : M.IsSymm) (hN : N.IsSymm) (V : Matrix ι κ ℝ) :
    (otSchurN M N V).IsSymm := by
  rw [Matrix.IsSymm, otSchurN_def, Matrix.transpose_sub, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_nonsing_inv,
    hM.eq, hN.eq, Matrix.mul_assoc]

/-- Symmetry of `otSchurM M N V` whenever `M` and `N` are symmetric. -/
theorem isSymm_otSchurM {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {N : Matrix κ κ ℝ} (hM : M.IsSymm) (hN : N.IsSymm) (V : Matrix ι κ ℝ) :
    (otSchurM M N V).IsSymm := by
  rw [Matrix.IsSymm, otSchurM_def, Matrix.transpose_sub, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_nonsing_inv,
    hM.eq, hN.eq, Matrix.mul_assoc]

/-- Transpose duality swapping `otSchurN` and `otSchurM`: `otSchurN N M Vᵀ = otSchurM M N V`. -/
theorem otSchurN_transpose {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (N : Matrix κ κ ℝ) (V : Matrix ι κ ℝ) :
    otSchurN N M Vᵀ = otSchurM M N V := by
  rw [otSchurN_def, Matrix.transpose_transpose, otSchurM_def]

/-- Transpose duality swapping `otSchurM` and `otSchurN`: `otSchurM N M Vᵀ = otSchurN M N V`. -/
theorem otSchurM_transpose {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix ι ι ℝ) (N : Matrix κ κ ℝ) (V : Matrix ι κ ℝ) :
    otSchurM N M Vᵀ = otSchurN M N V := by
  rw [otSchurM_def, Matrix.transpose_transpose, otSchurN_def]

/-- Optimal-transport normal-equations Schur complement `otDiagM V - V * (otDiagN V)⁻¹ * Vᵀ` on the
source nodes `ι`. -/
noncomputable def otNormalSchurN {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [DecidableEq ι] (V : Matrix ι κ ℝ) : Matrix ι ι ℝ :=
  otSchurN (otDiagM V) (otDiagN V) V

/-- Definitional expansion of `otNormalSchurN`. -/
theorem otNormalSchurN_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [DecidableEq ι]
    (V : Matrix ι κ ℝ) :
    otNormalSchurN V = otSchurN (otDiagM V) (otDiagN V) V := rfl

/-- Optimal-transport normal-equations Schur complement `otDiagN V - Vᵀ * (otDiagM V)⁻¹ * V` on the
sink nodes `κ`. -/
noncomputable def otNormalSchurM {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (V : Matrix ι κ ℝ) : Matrix κ κ ℝ :=
  otSchurM (otDiagM V) (otDiagN V) V

/-- Definitional expansion of `otNormalSchurM`. -/
theorem otNormalSchurM_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (V : Matrix ι κ ℝ) :
    otNormalSchurM V = otSchurM (otDiagM V) (otDiagN V) V := rfl

/-- Symmetry of `otNormalSchurN V`. -/
theorem isSymm_otNormalSchurN {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (V : Matrix ι κ ℝ) : (otNormalSchurN V).IsSymm :=
  isSymm_otSchurN (transpose_otDiagM V) (transpose_otDiagN V) V

/-- Symmetry of `otNormalSchurM V`. -/
theorem isSymm_otNormalSchurM {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (V : Matrix ι κ ℝ) : (otNormalSchurM V).IsSymm :=
  isSymm_otSchurM (transpose_otDiagM V) (transpose_otDiagN V) V

/-- Transpose duality `otNormalSchurN Vᵀ = otNormalSchurM V`. -/
theorem otNormalSchurN_transpose {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (V : Matrix ι κ ℝ) :
    otNormalSchurN Vᵀ = otNormalSchurM V := by
  rw [otNormalSchurN_def, otDiagM_transpose, otDiagN_transpose, otSchurN_transpose,
    ← otNormalSchurM_def]

/-- Transpose duality `otNormalSchurM Vᵀ = otNormalSchurN V`. -/
theorem otNormalSchurM_transpose {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (V : Matrix ι κ ℝ) :
    otNormalSchurM Vᵀ = otNormalSchurN V := by
  rw [otNormalSchurM_def, otDiagM_transpose, otDiagN_transpose, otSchurM_transpose,
    ← otNormalSchurN_def]

/-- Exact characterization of invertibility of `otDiagM V` via nonvanishing row sums of `V`. -/
theorem isUnit_otDiagM_iff {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {V : Matrix ι κ ℝ} :
    IsUnit (otDiagM V) ↔ ∀ i, ∑ j, V i j ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, otDiagM_def, Matrix.det_diagonal, isUnit_iff_ne_zero,
    Finset.prod_ne_zero_iff]
  exact ⟨fun h i ↦ by simpa [mulVec_onesVec] using h i (Finset.mem_univ i),
    fun h i _ ↦ by simpa [mulVec_onesVec] using h i⟩

/-- Exact characterization of invertibility of `otDiagN V` via nonvanishing column sums of `V`. -/
theorem isUnit_otDiagN_iff {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {V : Matrix ι κ ℝ} :
    IsUnit (otDiagN V) ↔ ∀ j, ∑ i, V i j ≠ 0 := by
  rw [← otDiagM_transpose, isUnit_otDiagM_iff]
  rfl

/-- Positive definiteness of `otDiagM V` whenever every row sum of `V` is strictly positive. -/
theorem posDef_otDiagM {ι κ : Type*} [Fintype κ] [DecidableEq ι] {V : Matrix ι κ ℝ}
    (hM : ∀ i, 0 < ∑ j, V i j) : (otDiagM V).PosDef := by
  rw [otDiagM_def]
  exact Matrix.PosDef.diagonal fun i ↦ by rw [mulVec_onesVec]; exact hM i

/-- Positive definiteness of `otDiagN V` whenever every column sum of `V` is strictly positive. -/
theorem posDef_otDiagN {ι κ : Type*} [Fintype ι] [DecidableEq κ] {V : Matrix ι κ ℝ}
    (hN : ∀ j, 0 < ∑ i, V i j) : (otDiagN V).PosDef := by
  rw [← otDiagM_transpose]
  exact posDef_otDiagM hN

/-- Invertibility of `otDiagM V` whenever every row sum of `V` is strictly positive. -/
theorem isUnit_otDiagM {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] {V : Matrix ι κ ℝ}
    (hM : ∀ i, 0 < ∑ j, V i j) : IsUnit (otDiagM V) :=
  (posDef_otDiagM hM).isUnit

/-- Invertibility of `otDiagN V` whenever every column sum of `V` is strictly positive. -/
theorem isUnit_otDiagN {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] {V : Matrix ι κ ℝ}
    (hN : ∀ j, 0 < ∑ i, V i j) : IsUnit (otDiagN V) :=
  (posDef_otDiagN hN).isUnit

/-- Explicit diagonal inverse of `otDiagM V` when all row sums of `V` are nonzero. -/
theorem otDiagM_inv_of_ne_zero {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {V : Matrix ι κ ℝ} (hM : ∀ i, ∑ j, V i j ≠ 0) :
    (otDiagM V)⁻¹ = Matrix.diagonal (fun i ↦ (∑ j, V i j)⁻¹) :=
  Matrix.inv_eq_right_inv <| by
    rw [otDiagM_def, Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one using 2
    ext i
    rw [mulVec_onesVec]
    exact mul_inv_cancel₀ (hM i)

/-- Explicit diagonal inverse of `otDiagM V` when all row sums of `V` are strictly positive. -/
theorem otDiagM_inv {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {V : Matrix ι κ ℝ} (hM : ∀ i, 0 < ∑ j, V i j) :
    (otDiagM V)⁻¹ = Matrix.diagonal (fun i ↦ (∑ j, V i j)⁻¹) :=
  otDiagM_inv_of_ne_zero fun i ↦ (hM i).ne'

/-- Explicit diagonal inverse of `otDiagN V` when all column sums of `V` are nonzero. -/
theorem otDiagN_inv_of_ne_zero {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {V : Matrix ι κ ℝ} (hN : ∀ j, ∑ i, V i j ≠ 0) :
    (otDiagN V)⁻¹ = Matrix.diagonal (fun j ↦ (∑ i, V i j)⁻¹) := by
  rw [← otDiagM_transpose]
  exact otDiagM_inv_of_ne_zero hN

/-- Explicit diagonal inverse of `otDiagN V` when all column sums of `V` are strictly positive. -/
theorem otDiagN_inv {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {V : Matrix ι κ ℝ} (hN : ∀ j, 0 < ∑ i, V i j) :
    (otDiagN V)⁻¹ = Matrix.diagonal (fun j ↦ (∑ i, V i j)⁻¹) :=
  otDiagN_inv_of_ne_zero fun j ↦ (hN j).ne'

private lemma mulVec_eq_iff_eq_inv_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : IsUnit A) (x y : n → ℝ) :
    A *ᵥ x = y ↔ x = A⁻¹ *ᵥ y := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  constructor
  · intro h
    rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec]
  · intro h
    rw [h, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]

/-- **Block linear elimination via `otSchurM` (singular-compatible form)**: whenever `IsUnit M`,
`[M, V; Vᵀ, N] *ᵥ (α₁, α₂) = (β₁, β₂)` holds if and only if `α₂` solves the reduced Schur system
`otSchurM M N V *ᵥ α₂ = β₂ - (Vᵀ * M⁻¹) *ᵥ β₁` and `α₁ = M⁻¹ *ᵥ (β₁ - V *ᵥ α₂)`. -/
theorem fromBlocks_mulVec_eq_iff_otSchurM {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {N : Matrix κ κ ℝ} (V : Matrix ι κ ℝ) (hM : IsUnit M)
    (α₁ β₁ : ι → ℝ) (α₂ β₂ : κ → ℝ) :
    Matrix.fromBlocks M V Vᵀ N *ᵥ Sum.elim α₁ α₂ = Sum.elim β₁ β₂ ↔
      otSchurM M N V *ᵥ α₂ = β₂ - (Vᵀ * M⁻¹) *ᵥ β₁ ∧ α₁ = M⁻¹ *ᵥ (β₁ - V *ᵥ α₂) := by
  rw [Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
  have hsum : (Sum.elim (M *ᵥ α₁ + V *ᵥ α₂) (Vᵀ *ᵥ α₁ + N *ᵥ α₂) = Sum.elim β₁ β₂) ↔
      (M *ᵥ α₁ + V *ᵥ α₂ = β₁ ∧ Vᵀ *ᵥ α₁ + N *ᵥ α₂ = β₂) := by
    simp [funext_iff, Sum.forall]
  rw [hsum]
  have h1 : M *ᵥ α₁ + V *ᵥ α₂ = β₁ ↔ α₁ = M⁻¹ *ᵥ (β₁ - V *ᵥ α₂) := by
    rw [← eq_sub_iff_add_eq, mulVec_eq_iff_eq_inv_mulVec hM]
  rw [h1, and_comm]
  refine and_congr_left fun hα₁ ↦ ?_
  rw [hα₁, otSchurM_def, Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_sub,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  constructor <;> intro h <;> ext j
  · have hj := congrFun h j
    simp only [Pi.add_apply, Pi.sub_apply] at hj ⊢
    linarith
  · have hj := congrFun h j
    simp only [Pi.add_apply, Pi.sub_apply] at hj ⊢
    linarith

/-- **Block linear elimination via `otSchurN` (singular-compatible form)**: whenever `IsUnit N`,
`[M, V; Vᵀ, N] *ᵥ (α₁, α₂) = (β₁, β₂)` holds if and only if `α₁` solves the reduced Schur system
`otSchurN M N V *ᵥ α₁ = β₁ - (V * N⁻¹) *ᵥ β₂` and `α₂ = N⁻¹ *ᵥ (β₂ - Vᵀ *ᵥ α₁)`. -/
theorem fromBlocks_mulVec_eq_iff_otSchurN {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {M : Matrix ι ι ℝ} {N : Matrix κ κ ℝ} (V : Matrix ι κ ℝ) (hN : IsUnit N)
    (α₁ β₁ : ι → ℝ) (α₂ β₂ : κ → ℝ) :
    Matrix.fromBlocks M V Vᵀ N *ᵥ Sum.elim α₁ α₂ = Sum.elim β₁ β₂ ↔
      otSchurN M N V *ᵥ α₁ = β₁ - (V * N⁻¹) *ᵥ β₂ ∧ α₂ = N⁻¹ *ᵥ (β₂ - Vᵀ *ᵥ α₁) := by
  rw [Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
  have hsum : (Sum.elim (M *ᵥ α₁ + V *ᵥ α₂) (Vᵀ *ᵥ α₁ + N *ᵥ α₂) = Sum.elim β₁ β₂) ↔
      (M *ᵥ α₁ + V *ᵥ α₂ = β₁ ∧ Vᵀ *ᵥ α₁ + N *ᵥ α₂ = β₂) := by
    simp [funext_iff, Sum.forall]
  rw [hsum]
  have h2 : Vᵀ *ᵥ α₁ + N *ᵥ α₂ = β₂ ↔ α₂ = N⁻¹ *ᵥ (β₂ - Vᵀ *ᵥ α₁) := by
    rw [add_comm, ← eq_sub_iff_add_eq, mulVec_eq_iff_eq_inv_mulVec hN]
  rw [h2]
  refine and_congr_left fun hα₂ ↦ ?_
  rw [hα₂, otSchurN_def, Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_sub,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  constructor <;> intro h <;> ext i
  · have hi := congrFun h i
    simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢
    linarith
  · have hi := congrFun h i
    simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢
    linarith

/-- **Explicit inverse Schur-complement elimination via `otSchurM`**: when both `M` and
`otSchurM M N V` are invertible, `[M, V; Vᵀ, N] *ᵥ (α₁, α₂) = (β₁, β₂)` holds if and only if
`α₂ = (otSchurM M N V)⁻¹ *ᵥ (β₂ - (Vᵀ * M⁻¹) *ᵥ β₁)` and `α₁ = M⁻¹ *ᵥ (β₁ - V *ᵥ α₂)`. -/
theorem fromBlocks_mulVec_eq_iff_otSchurM_inv {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {M : Matrix ι ι ℝ} {N : Matrix κ κ ℝ} (V : Matrix ι κ ℝ)
    (hM : IsUnit M) (hS : IsUnit (otSchurM M N V)) (α₁ β₁ : ι → ℝ) (α₂ β₂ : κ → ℝ) :
    Matrix.fromBlocks M V Vᵀ N *ᵥ Sum.elim α₁ α₂ = Sum.elim β₁ β₂ ↔
      α₂ = (otSchurM M N V)⁻¹ *ᵥ (β₂ - (Vᵀ * M⁻¹) *ᵥ β₁) ∧ α₁ = M⁻¹ *ᵥ (β₁ - V *ᵥ α₂) := by
  rw [fromBlocks_mulVec_eq_iff_otSchurM V hM, mulVec_eq_iff_eq_inv_mulVec hS]

/-- **Explicit inverse Schur-complement elimination via `otSchurN`**: when both `N` and
`otSchurN M N V` are invertible, `[M, V; Vᵀ, N] *ᵥ (α₁, α₂) = (β₁, β₂)` holds if and only if
`α₁ = (otSchurN M N V)⁻¹ *ᵥ (β₁ - (V * N⁻¹) *ᵥ β₂)` and `α₂ = N⁻¹ *ᵥ (β₂ - Vᵀ *ᵥ α₁)`. -/
theorem fromBlocks_mulVec_eq_iff_otSchurN_inv {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {M : Matrix ι ι ℝ} {N : Matrix κ κ ℝ} (V : Matrix ι κ ℝ)
    (hN : IsUnit N) (hS : IsUnit (otSchurN M N V)) (α₁ β₁ : ι → ℝ) (α₂ β₂ : κ → ℝ) :
    Matrix.fromBlocks M V Vᵀ N *ᵥ Sum.elim α₁ α₂ = Sum.elim β₁ β₂ ↔
      α₁ = (otSchurN M N V)⁻¹ *ᵥ (β₁ - (V * N⁻¹) *ᵥ β₂) ∧ α₂ = N⁻¹ *ᵥ (β₂ - Vᵀ *ᵥ α₁) := by
  rw [fromBlocks_mulVec_eq_iff_otSchurN V hN, mulVec_eq_iff_eq_inv_mulVec hS]

/-- Specialization of `fromBlocks_mulVec_eq_iff_otSchurM` to `otNormalBlockMatrix V` when every row
sum of `V` is strictly positive. -/
theorem otNormalBlockMatrix_mulVec_eq_iff_otNormalSchurM {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V : Matrix ι κ ℝ} (hM : ∀ i, 0 < ∑ j, V i j)
    (α₁ β₁ : ι → ℝ) (α₂ β₂ : κ → ℝ) :
    otNormalBlockMatrix V *ᵥ Sum.elim α₁ α₂ = Sum.elim β₁ β₂ ↔
      otNormalSchurM V *ᵥ α₂ = β₂ - (Vᵀ * (otDiagM V)⁻¹) *ᵥ β₁ ∧
        α₁ = (otDiagM V)⁻¹ *ᵥ (β₁ - V *ᵥ α₂) := by
  rw [otNormalBlockMatrix_def, otNormalSchurM_def]
  exact fromBlocks_mulVec_eq_iff_otSchurM V (isUnit_otDiagM hM) α₁ β₁ α₂ β₂

/-- Specialization of `fromBlocks_mulVec_eq_iff_otSchurN` to `otNormalBlockMatrix V` when every
column sum of `V` is strictly positive. -/
theorem otNormalBlockMatrix_mulVec_eq_iff_otNormalSchurN {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V : Matrix ι κ ℝ} (hN : ∀ j, 0 < ∑ i, V i j)
    (α₁ β₁ : ι → ℝ) (α₂ β₂ : κ → ℝ) :
    otNormalBlockMatrix V *ᵥ Sum.elim α₁ α₂ = Sum.elim β₁ β₂ ↔
      otNormalSchurN V *ᵥ α₁ = β₁ - (V * (otDiagN V)⁻¹) *ᵥ β₂ ∧
        α₂ = (otDiagN V)⁻¹ *ᵥ (β₂ - Vᵀ *ᵥ α₁) := by
  rw [otNormalBlockMatrix_def, otNormalSchurN_def]
  exact fromBlocks_mulVec_eq_iff_otSchurN V (isUnit_otDiagN hN) α₁ β₁ α₂ β₂

/-- **Counterexample to the uninverted `Mᵀ` factor in the first Schur elimination formula**: on
`Fin 2 × Fin 2` with the strictly positive scaling matrix `V = ![![2, 1], ![1, 2]]`:
1. For the exact normal-equations solution `α₁ = ![1, -1]`, `α₂ = ![0, 0]` (`β₁ = ![3, -3]`,
   `β₂ = ![1, -1]`), the repaired equation `otNormalSchurN V *ᵥ α₁ = β₁ - (V * (otDiagN V)⁻¹) *ᵥ β₂`
   holds whereas `otNormalSchurN V *ᵥ α₁ ≠ β₁ - (V * (otDiagM V)ᵀ) *ᵥ β₂`.
2. On the strictly positive-definite invertible block system `M' = otDiagM V + 1`, `N = otDiagN V`
   (where `M'`, `N`, and `otSchurN M' N V` are all positive definite and invertible) with
   `β₁' = ![4, -4]` and `β₂' = ![1, -1]`, the printed vector pair
   `α₁_bad = (otSchurN M' N V)⁻¹ *ᵥ (β₁' - (V * M'ᵀ) *ᵥ β₂')`,
   `α₂_bad = N⁻¹ *ᵥ (β₂' - Vᵀ *ᵥ α₁_bad)` fails to solve
   `Matrix.fromBlocks M' V Vᵀ N *ᵥ Sum.elim α₁_bad α₂_bad = Sum.elim β₁' β₂'`. -/
theorem otSchurN_printed_formula_counterexample :
    let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
    let α₁ : Fin 2 → ℝ := ![1, -1]
    let α₂ : Fin 2 → ℝ := ![0, 0]
    let β₁ : Fin 2 → ℝ := otDiagM V *ᵥ α₁ + V *ᵥ α₂
    let β₂ : Fin 2 → ℝ := Vᵀ *ᵥ α₁ + otDiagN V *ᵥ α₂
    let M' : Matrix (Fin 2) (Fin 2) ℝ := otDiagM V + 1
    let N : Matrix (Fin 2) (Fin 2) ℝ := otDiagN V
    let β₁' : Fin 2 → ℝ := ![4, -4]
    let β₂' : Fin 2 → ℝ := ![1, -1]
    let α₁_bad : Fin 2 → ℝ := (otSchurN M' N V)⁻¹ *ᵥ (β₁' - (V * M'ᵀ) *ᵥ β₂')
    let α₂_bad : Fin 2 → ℝ := N⁻¹ *ᵥ (β₂' - Vᵀ *ᵥ α₁_bad)
    (∀ i j, 0 < V i j) ∧
      otNormalBlockMatrix V *ᵥ Sum.elim α₁ α₂ = Sum.elim β₁ β₂ ∧
      otNormalSchurN V *ᵥ α₁ = β₁ - (V * (otDiagN V)⁻¹) *ᵥ β₂ ∧
      otNormalSchurN V *ᵥ α₁ ≠ β₁ - (V * (otDiagM V)ᵀ) *ᵥ β₂ ∧
      M'.PosDef ∧ N.PosDef ∧ (otSchurN M' N V).PosDef ∧
      IsUnit M' ∧ IsUnit N ∧ IsUnit (otSchurN M' N V) ∧
      Matrix.fromBlocks M' V Vᵀ N *ᵥ Sum.elim α₁_bad α₂_bad ≠ Sum.elim β₁' β₂' := by
  intro V α₁ α₂ β₁ β₂ M' N β₁' β₂' α₁_bad α₂_bad
  have hVpos : ∀ i j, 0 < V i j := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [V]
  have hMsum : ∀ i : Fin 2, ∑ j : Fin 2, V i j = 3 := by
    intro i; fin_cases i <;> norm_num [Fin.sum_univ_two, V]
  have hNsum : ∀ j : Fin 2, ∑ i : Fin 2, V i j = 3 := by
    intro j; fin_cases j <;> norm_num [Fin.sum_univ_two, V]
  have hMpos : ∀ i : Fin 2, 0 < ∑ j : Fin 2, V i j := fun i ↦ by rw [hMsum i]; norm_num
  have hNpos : ∀ j : Fin 2, 0 < ∑ i : Fin 2, V i j := fun j ↦ by rw [hNsum j]; norm_num
  have hBlock : otNormalBlockMatrix V *ᵥ Sum.elim α₁ α₂ = Sum.elim β₁ β₂ := by
    rw [otNormalBlockMatrix_def, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
  have hGood : otNormalSchurN V *ᵥ α₁ = β₁ - (V * (otDiagN V)⁻¹) *ᵥ β₂ :=
    ((otNormalBlockMatrix_mulVec_eq_iff_otNormalSchurN hNpos α₁ β₁ α₂ β₂).mp hBlock).1
  have hNinv : N⁻¹ = Matrix.diagonal (fun _ : Fin 2 ↦ (3⁻¹ : ℝ)) := by
    dsimp only [N]
    rw [otDiagN_inv hNpos]
    congr 1; ext j; rw [hNsum j]
  have hBad1 : otNormalSchurN V *ᵥ α₁ ≠ β₁ - (V * (otDiagM V)ᵀ) *ᵥ β₂ := by
    intro hEq
    have h0 := congrFun (hGood.symm.trans hEq) 0
    have hβ₁0 : β₁ 0 = 3 := by
      simp only [β₁, Pi.add_apply, otDiagM_def, Matrix.mulVec_diagonal, mulVec_onesVec, hMsum 0]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      norm_num [V, α₁, α₂]
    have hβ₂0 : β₂ 0 = 1 := by
      simp only [β₂, Pi.add_apply, otDiagN_def, Matrix.mulVec_diagonal, transpose_mulVec_onesVec,
        hNsum 0]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply]
      norm_num [V, α₁, α₂]
    have hβ₂1 : β₂ 1 = -1 := by
      simp only [β₂, Pi.add_apply, otDiagN_def, Matrix.mulVec_diagonal, transpose_mulVec_onesVec,
        hNsum 1]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply]
      norm_num [V, α₁, α₂]
    have hlhs : (β₁ - (V * N⁻¹) *ᵥ β₂) 0 = 8 / 3 := by
      rw [Pi.sub_apply, hβ₁0, hNinv, ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Matrix.mulVec_diagonal, Matrix.mulVec_diagonal, hβ₂0, hβ₂1]
      norm_num [V]
    have hrhs : (β₁ - (V * (otDiagM V)ᵀ) *ᵥ β₂) 0 = 0 := by
      rw [Pi.sub_apply, hβ₁0, transpose_otDiagM, otDiagM_def, ← Matrix.mulVec_mulVec, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two, Matrix.mulVec_diagonal, Matrix.mulVec_diagonal,
        mulVec_onesVec, mulVec_onesVec, hMsum 0, hMsum 1, hβ₂0, hβ₂1]
      norm_num [V]
    change (β₁ - (V * N⁻¹) *ᵥ β₂) 0 = (β₁ - (V * (otDiagM V)ᵀ) *ᵥ β₂) 0 at h0
    linarith
  have hM'_posDef : M'.PosDef := (posDef_otDiagM hMpos).add Matrix.PosDef.one
  have hN_posDef : N.PosDef := posDef_otDiagN hNpos
  have hS'_eq : otSchurN M' N V = Matrix.of ![![7 / 3, -4 / 3], ![-4 / 3, 7 / 3]] := by
    ext i j
    rw [otSchurN_def]
    dsimp only [M']
    rw [hNinv, Matrix.sub_apply, Matrix.add_apply, otDiagM_apply, hMsum i, Matrix.one_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_diagonal, Matrix.mul_diagonal]
    fin_cases i <;> fin_cases j <;> simp [Matrix.transpose_apply, V] <;> norm_num
  have hS'_symm : (otSchurN M' N V).IsSymm :=
    isSymm_otSchurN (Matrix.IsSymm.add (transpose_otDiagM V) Matrix.isSymm_one)
      (transpose_otDiagN V) V
  have hS'_posDef : (otSchurN M' N V).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr hS'_symm) fun x hx ↦ ?_
    obtain ⟨k, hxk⟩ := Function.ne_iff.mp hx
    simp only [Pi.zero_apply] at hxk
    have hquad : star x ⬝ᵥ (otSchurN M' N V *ᵥ x) =
        x 0 ^ 2 + x 1 ^ 2 + (4 / 3) * (x 0 - x 1) ^ 2 := by
      rw [hS'_eq]
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    rw [hquad]
    have hsq_pos : 0 < x 0 ^ 2 + x 1 ^ 2 := by
      fin_cases k
      · dsimp at hxk; nlinarith [sq_pos_of_ne_zero hxk, sq_nonneg (x 1)]
      · dsimp at hxk; nlinarith [sq_pos_of_ne_zero hxk, sq_nonneg (x 0)]
    nlinarith [sq_nonneg (x 0 - x 1)]
  have hBad2 : Matrix.fromBlocks M' V Vᵀ N *ᵥ Sum.elim α₁_bad α₂_bad ≠ Sum.elim β₁' β₂' := by
    intro hSol
    have hDiff0 : β₁' - (V * M'ᵀ) *ᵥ β₂' = 0 := by
      ext i
      have hM'T : M'ᵀ = Matrix.diagonal (fun _ : Fin 2 ↦ (4 : ℝ)) := by
        ext r c
        dsimp only [M']
        rw [Matrix.transpose_apply, Matrix.add_apply, otDiagM_apply, Matrix.one_apply,
          Matrix.diagonal_apply]
        fin_cases r <;> fin_cases c <;> simp [hMsum] <;> norm_num
      rw [Pi.sub_apply, Pi.zero_apply, hM'T, ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Matrix.mulVec_diagonal, Matrix.mulVec_diagonal]
      fin_cases i <;> norm_num [β₁', β₂', V]
    have hα₁_zero : α₁_bad = 0 := by
      dsimp only [α₁_bad]
      rw [hDiff0, Matrix.mulVec_zero]
    have hα₂_val : α₂_bad = ![(3⁻¹ : ℝ), -(3⁻¹ : ℝ)] := by
      dsimp only [α₂_bad]
      rw [hα₁_zero, Matrix.mulVec_zero, sub_zero, hNinv]
      ext j
      rw [Matrix.mulVec_diagonal]
      fin_cases j <;> norm_num [β₂']
    have hInl0 := congrFun hSol (Sum.inl 0)
    rw [Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_inl, Sum.elim_inl,
      hα₁_zero, Matrix.mulVec_zero, zero_add, hα₂_val] at hInl0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, V, β₁', Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hInl0
    linarith
  exact ⟨hVpos, hBlock, hGood, hBad1, hM'_posDef, hN_posDef, hS'_posDef,
    hM'_posDef.isUnit, hN_posDef.isUnit, hS'_posDef.isUnit, hBad2⟩

end SchurAndElimination

/-! ### 2. Row-Sum Identities and Exact Weak Diagonal Dominance -/

section WeakDiagonalDominance

/-- General row-sum identity `(Vᵀ * (otDiagM V)⁻¹ * V) *ᵥ onesVec κ = otDiagN V *ᵥ onesVec κ`
whenever `otDiagM V` is invertible. -/
theorem transpose_mul_otDiagM_inv_mul_mulVec_onesVec_of_isUnit {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {V : Matrix ι κ ℝ}
    (hM : IsUnit (otDiagM V)) :
    (Vᵀ * (otDiagM V)⁻¹ * V) *ᵥ onesVec κ = otDiagN V *ᵥ onesVec κ := by
  have hdet : IsUnit (otDiagM V).det := (Matrix.isUnit_iff_isUnit_det _).mp hM
  calc
    (Vᵀ * (otDiagM V)⁻¹ * V) *ᵥ onesVec κ
      = (Vᵀ * (otDiagM V)⁻¹) *ᵥ (V *ᵥ onesVec κ) := by rw [← Matrix.mulVec_mulVec]
    _ = (Vᵀ * (otDiagM V)⁻¹) *ᵥ (otDiagM V *ᵥ onesVec ι) := by
          rw [mulVec_onesVec_eq_otDiagM_mulVec_onesVec]
    _ = Vᵀ *ᵥ (((otDiagM V)⁻¹ * otDiagM V) *ᵥ onesVec ι) := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    _ = Vᵀ *ᵥ onesVec ι := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    _ = otDiagN V *ᵥ onesVec κ := transpose_mulVec_onesVec_eq_otDiagN_mulVec_onesVec V

/-- Row-sum identity `(Vᵀ * (otDiagM V)⁻¹ * V) *ᵥ onesVec κ = otDiagN V *ᵥ onesVec κ` when every row
sum of `V` is strictly positive. -/
theorem transpose_mul_otDiagM_inv_mul_mulVec_onesVec {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {V : Matrix ι κ ℝ}
    (hM : ∀ i, 0 < ∑ j, V i j) :
    (Vᵀ * (otDiagM V)⁻¹ * V) *ᵥ onesVec κ = otDiagN V *ᵥ onesVec κ :=
  transpose_mul_otDiagM_inv_mul_mulVec_onesVec_of_isUnit (isUnit_otDiagM hM)

/-- General kernel property `otNormalSchurM V *ᵥ onesVec κ = 0` whenever `otDiagM V` is
invertible. -/
theorem otNormalSchurM_mulVec_onesVec_of_isUnit {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {V : Matrix ι κ ℝ}
    (hM : IsUnit (otDiagM V)) :
    otNormalSchurM V *ᵥ onesVec κ = 0 := by
  rw [otNormalSchurM_def, otSchurM_def, Matrix.sub_mulVec,
    transpose_mul_otDiagM_inv_mul_mulVec_onesVec_of_isUnit hM, sub_self]

/-- The all-ones vector lies in the nullspace of `otNormalSchurM V` when every row sum of `V` is
strictly positive. -/
theorem otNormalSchurM_mulVec_onesVec {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {V : Matrix ι κ ℝ}
    (hM : ∀ i, 0 < ∑ j, V i j) :
    otNormalSchurM V *ᵥ onesVec κ = 0 :=
  otNormalSchurM_mulVec_onesVec_of_isUnit (isUnit_otDiagM hM)

/-- Explicit entrywise formula for `(Vᵀ * (otDiagM V)⁻¹ * V) j₁ j₂` when all row sums are
nonzero. -/
theorem transpose_mul_otDiagM_inv_mul_apply {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] {V : Matrix ι κ ℝ}
    (hM : ∀ i, ∑ j, V i j ≠ 0) (j₁ j₂ : κ) :
    (Vᵀ * (otDiagM V)⁻¹ * V) j₁ j₂ = ∑ i : ι, V i j₁ * (∑ k : κ, V i k)⁻¹ * V i j₂ := by
  rw [otDiagM_inv_of_ne_zero hM, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply]

/-- Off-diagonal entries of `otNormalSchurM V` are nonpositive when `V ≥ 0` and all row sums of `V`
are strictly positive. -/
theorem otNormalSchurM_apply_nonpos_of_ne {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {V : Matrix ι κ ℝ}
    (hV : ∀ i j, 0 ≤ V i j) (hM : ∀ i, 0 < ∑ j, V i j) {j₁ j₂ : κ} (hne : j₁ ≠ j₂) :
    otNormalSchurM V j₁ j₂ ≤ 0 := by
  rw [otNormalSchurM_def, otSchurM_def, Matrix.sub_apply, otDiagN_apply_of_ne V hne, zero_sub,
    transpose_mul_otDiagM_inv_mul_apply (fun i ↦ (hM i).ne'), neg_nonpos]
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (mul_nonneg (hV i j₁) (inv_nonneg.mpr (hM i).le)) (hV i j₂)

/-- Each diagonal entry of `otNormalSchurM V` equals the sum of the absolute values of the
off-diagonal entries in the same row when `V ≥ 0` and all row sums of `V` are strictly positive. -/
theorem otNormalSchurM_apply_self_eq_sum_offDiag_abs {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {V : Matrix ι κ ℝ}
    (hV : ∀ i j, 0 ≤ V i j) (hM : ∀ i, 0 < ∑ j, V i j) (k : κ) :
    otNormalSchurM V k k = ∑ i ∈ Finset.univ.erase k, |otNormalSchurM V k i| := by
  have hrow : ∑ i : κ, otNormalSchurM V k i = 0 := by
    rw [← mulVec_onesVec, otNormalSchurM_mulVec_onesVec hM, Pi.zero_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hrow
  have hdiag : otNormalSchurM V k k = ∑ i ∈ Finset.univ.erase k, (-otNormalSchurM V k i) := by
    rw [Finset.sum_neg_distrib]
    linarith
  rw [hdiag]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hne : k ≠ i := (Finset.ne_of_mem_erase hi).symm
  exact (abs_of_nonpos (otNormalSchurM_apply_nonpos_of_ne hV hM hne)).symm

/-- Diagonal entries of `otNormalSchurM V` are nonnegative when `V ≥ 0` and all row sums of `V` are
strictly positive. -/
theorem otNormalSchurM_apply_self_nonneg {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {V : Matrix ι κ ℝ}
    (hV : ∀ i j, 0 ≤ V i j) (hM : ∀ i, 0 < ∑ j, V i j) (k : κ) :
    0 ≤ otNormalSchurM V k k := by
  rw [otNormalSchurM_apply_self_eq_sum_offDiag_abs hV hM k]
  exact Finset.sum_nonneg fun i _ ↦ abs_nonneg _

/-- **Exact Weak Diagonal Dominance Balance for `otNormalSchurM`**: when `V ≥ 0` and all row sums of
`V` are strictly positive, every row `k` satisfies
`|otNormalSchurM V k k| - ∑ i ∈ Finset.univ.erase k, |otNormalSchurM V k i| = 0`. -/
theorem abs_diag_sub_sum_offDiag_otNormalSchurM {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {V : Matrix ι κ ℝ}
    (hV : ∀ i j, 0 ≤ V i j) (hM : ∀ i, 0 < ∑ j, V i j) (k : κ) :
    |otNormalSchurM V k k| - ∑ i ∈ Finset.univ.erase k, |otNormalSchurM V k i| = 0 := by
  rw [abs_of_nonneg (otNormalSchurM_apply_self_nonneg hV hM k),
    otNormalSchurM_apply_self_eq_sum_offDiag_abs hV hM k, sub_self]

/-- **Weak Diagonal Dominance of `otNormalSchurM`**: when `V ≥ 0` and all row sums of `V` are
strictly positive, `∑ i ∈ Finset.univ.erase k, |otNormalSchurM V k i| ≤ |otNormalSchurM V k k|`. -/
theorem sum_offDiag_le_abs_diag_otNormalSchurM {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {V : Matrix ι κ ℝ}
    (hV : ∀ i j, 0 ≤ V i j) (hM : ∀ i, 0 < ∑ j, V i j) (k : κ) :
    ∑ i ∈ Finset.univ.erase k, |otNormalSchurM V k i| ≤ |otNormalSchurM V k k| := by
  linarith [abs_diag_sub_sum_offDiag_otNormalSchurM hV hM k]

/-- General row-sum identity `(V * (otDiagN V)⁻¹ * Vᵀ) *ᵥ onesVec ι = otDiagM V *ᵥ onesVec ι`
whenever `otDiagN V` is invertible. -/
theorem mul_otDiagN_inv_mul_transpose_mulVec_onesVec_of_isUnit {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {V : Matrix ι κ ℝ}
    (hN : IsUnit (otDiagN V)) :
    (V * (otDiagN V)⁻¹ * Vᵀ) *ᵥ onesVec ι = otDiagM V *ᵥ onesVec ι := by
  have hMT : IsUnit (otDiagM Vᵀ) := by rwa [otDiagM_transpose]
  simpa only [Matrix.transpose_transpose, otDiagM_transpose, otDiagN_transpose] using
    transpose_mul_otDiagM_inv_mul_mulVec_onesVec_of_isUnit (V := Vᵀ) hMT

/-- Row-sum identity `(V * (otDiagN V)⁻¹ * Vᵀ) *ᵥ onesVec ι = otDiagM V *ᵥ onesVec ι` when every
column sum of `V` is strictly positive. -/
theorem mul_otDiagN_inv_mul_transpose_mulVec_onesVec {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {V : Matrix ι κ ℝ}
    (hN : ∀ j, 0 < ∑ i, V i j) :
    (V * (otDiagN V)⁻¹ * Vᵀ) *ᵥ onesVec ι = otDiagM V *ᵥ onesVec ι :=
  mul_otDiagN_inv_mul_transpose_mulVec_onesVec_of_isUnit (isUnit_otDiagN hN)

/-- General kernel property `otNormalSchurN V *ᵥ onesVec ι = 0` whenever `otDiagN V` is
invertible. -/
theorem otNormalSchurN_mulVec_onesVec_of_isUnit {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {V : Matrix ι κ ℝ}
    (hN : IsUnit (otDiagN V)) :
    otNormalSchurN V *ᵥ onesVec ι = 0 := by
  rw [← otNormalSchurM_transpose]
  exact otNormalSchurM_mulVec_onesVec_of_isUnit (by rwa [otDiagM_transpose])

/-- The all-ones vector lies in the nullspace of `otNormalSchurN V` when every column sum of `V` is
strictly positive. -/
theorem otNormalSchurN_mulVec_onesVec {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {V : Matrix ι κ ℝ}
    (hN : ∀ j, 0 < ∑ i, V i j) :
    otNormalSchurN V *ᵥ onesVec ι = 0 :=
  otNormalSchurN_mulVec_onesVec_of_isUnit (isUnit_otDiagN hN)

/-- Off-diagonal entries of `otNormalSchurN V` are nonpositive when `V ≥ 0` and all column sums of
`V` are strictly positive. -/
theorem otNormalSchurN_apply_nonpos_of_ne {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {V : Matrix ι κ ℝ}
    (hV : ∀ i j, 0 ≤ V i j) (hN : ∀ j, 0 < ∑ i, V i j) {i₁ i₂ : ι} (hne : i₁ ≠ i₂) :
    otNormalSchurN V i₁ i₂ ≤ 0 := by
  rw [← otNormalSchurM_transpose]
  exact otNormalSchurM_apply_nonpos_of_ne (fun j i ↦ hV i j) hN hne

/-- Diagonal entries of `otNormalSchurN V` are nonnegative when `V ≥ 0` and all column sums of `V`
are strictly positive. -/
theorem otNormalSchurN_apply_self_nonneg {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {V : Matrix ι κ ℝ}
    (hV : ∀ i j, 0 ≤ V i j) (hN : ∀ j, 0 < ∑ i, V i j) (k : ι) :
    0 ≤ otNormalSchurN V k k := by
  rw [← otNormalSchurM_transpose]
  exact otNormalSchurM_apply_self_nonneg (fun j i ↦ hV i j) hN k

/-- **Exact Weak Diagonal Dominance Balance for `otNormalSchurN`**: when `V ≥ 0` and all column sums
of `V` are strictly positive, every row `k` satisfies
`|otNormalSchurN V k k| - ∑ i ∈ Finset.univ.erase k, |otNormalSchurN V k i| = 0`. -/
theorem abs_diag_sub_sum_offDiag_otNormalSchurN {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {V : Matrix ι κ ℝ}
    (hV : ∀ i j, 0 ≤ V i j) (hN : ∀ j, 0 < ∑ i, V i j) (k : ι) :
    |otNormalSchurN V k k| - ∑ i ∈ Finset.univ.erase k, |otNormalSchurN V k i| = 0 := by
  rw [← otNormalSchurM_transpose]
  exact abs_diag_sub_sum_offDiag_otNormalSchurM (fun j i ↦ hV i j) hN k

/-- **Weak Diagonal Dominance of `otNormalSchurN`**: when `V ≥ 0` and all column sums of `V` are
strictly positive, `∑ i ∈ Finset.univ.erase k, |otNormalSchurN V k i| ≤ |otNormalSchurN V k k|`. -/
theorem sum_offDiag_le_abs_diag_otNormalSchurN {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {V : Matrix ι κ ℝ}
    (hV : ∀ i j, 0 ≤ V i j) (hN : ∀ j, 0 < ∑ i, V i j) (k : ι) :
    ∑ i ∈ Finset.univ.erase k, |otNormalSchurN V k i| ≤ |otNormalSchurN V k k| := by
  linarith [abs_diag_sub_sum_offDiag_otNormalSchurN hV hN k]

end WeakDiagonalDominance

/-! ### 3. Positive Semidefiniteness and Exact Rank Deficiency by One -/

section PosSemidefAndRank

/-- Exact quadratic-form sum-of-squares identity for `otNormalSchurM V` whenever `otDiagM V` is
invertible:
`x ⬝ᵥ (otNormalSchurM V *ᵥ x) = ∑ i, ∑ j, V i j * (x j - ((otDiagM V)⁻¹ *ᵥ (V *ᵥ x)) i) ^ 2`. -/
theorem dotProduct_otNormalSchurM_mulVec_of_isUnit {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {V : Matrix ι κ ℝ}
    (hM : IsUnit (otDiagM V)) (x : κ → ℝ) :
    x ⬝ᵥ (otNormalSchurM V *ᵥ x) =
      ∑ i : ι, ∑ j : κ, V i j * (x j - ((otDiagM V)⁻¹ *ᵥ (V *ᵥ x)) i) ^ 2 := by
  have hdet : IsUnit (otDiagM V).det := (Matrix.isUnit_iff_isUnit_det _).mp hM
  let y : ι → ℝ := (otDiagM V)⁻¹ *ᵥ (V *ᵥ x)
  let u : ι ⊕ κ → ℝ := Sum.elim (-y) x
  have hblock : otNormalBlockMatrix V *ᵥ u = Sum.elim (0 : ι → ℝ) (otNormalSchurM V *ᵥ x) := by
    rw [otNormalBlockMatrix_def, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
    congr 1
    · dsimp only [y]
      rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
        Matrix.one_mulVec, neg_add_cancel]
    · dsimp only [y]
      rw [otNormalSchurM_def, otSchurM_def, Matrix.sub_mulVec, Matrix.mulVec_neg,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, sub_eq_add_neg, add_comm]
  have hlhs : u ⬝ᵥ (otNormalBlockMatrix V *ᵥ u) = x ⬝ᵥ (otNormalSchurM V *ᵥ x) := by
    rw [hblock]
    simp [u, dotProduct, Fintype.sum_sum_type]
  have hrhs : u ⬝ᵥ (otNormalBlockMatrix V *ᵥ u) =
      ∑ i : ι, ∑ j : κ, V i j * (x j - y i) ^ 2 := by
    rw [← ipmNormalMatrix_otConstraintMatrix V, dotProduct_ipmNormalMatrix_mulVec,
      Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [transpose_otConstraintMatrix_mulVec_apply]
    dsimp only [u, Matrix.vec]
    simp only [Sum.elim_inl, Sum.elim_inr, Pi.neg_apply]
    ring
  exact hlhs.symm.trans hrhs

/-- Exact quadratic-form sum-of-squares identity for `otNormalSchurM V` when all row sums of `V` are
strictly positive. -/
theorem dotProduct_otNormalSchurM_mulVec {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {V : Matrix ι κ ℝ}
    (hM : ∀ i, 0 < ∑ j, V i j) (x : κ → ℝ) :
    x ⬝ᵥ (otNormalSchurM V *ᵥ x) =
      ∑ i : ι, ∑ j : κ, V i j * (x j - ((otDiagM V)⁻¹ *ᵥ (V *ᵥ x)) i) ^ 2 :=
  dotProduct_otNormalSchurM_mulVec_of_isUnit (isUnit_otDiagM hM) x

/-- Exact quadratic-form sum-of-squares identity for `otNormalSchurN V` when all column sums of `V`
are strictly positive. -/
theorem dotProduct_otNormalSchurN_mulVec {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {V : Matrix ι κ ℝ}
    (hN : ∀ j, 0 < ∑ i, V i j) (x : ι → ℝ) :
    x ⬝ᵥ (otNormalSchurN V *ᵥ x) =
      ∑ j : κ, ∑ i : ι, V i j * (x i - ((otDiagN V)⁻¹ *ᵥ (Vᵀ *ᵥ x)) j) ^ 2 := by
  rw [← otNormalSchurM_transpose, ← otDiagM_transpose]
  exact dotProduct_otNormalSchurM_mulVec (V := Vᵀ) hN x

/-- **Positive Semidefiniteness of `otNormalSchurM`**: when `V ≥ 0` and all row sums of `V` are
strictly positive, `otNormalSchurM V` is positive semidefinite. -/
theorem posSemidef_otNormalSchurM {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {V : Matrix ι κ ℝ}
    (hV : ∀ i j, 0 ≤ V i j) (hM : ∀ i, 0 < ∑ j, V i j) :
    (otNormalSchurM V).PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_otNormalSchurM V)) fun x ↦ by
      rw [star_trivial, dotProduct_otNormalSchurM_mulVec hM]
      exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
        mul_nonneg (hV i j) (sq_nonneg _)

/-- **Positive Semidefiniteness of `otNormalSchurN`**: when `V ≥ 0` and all column sums of `V` are
strictly positive, `otNormalSchurN V` is positive semidefinite. -/
theorem posSemidef_otNormalSchurN {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {V : Matrix ι κ ℝ}
    (hV : ∀ i j, 0 ≤ V i j) (hN : ∀ j, 0 < ∑ i, V i j) :
    (otNormalSchurN V).PosSemidef := by
  rw [← otNormalSchurM_transpose]
  exact posSemidef_otNormalSchurM (fun j i ↦ hV i j) hN

/-- Rank upper bound `(otNormalSchurM V).rank ≤ Fintype.card κ - 1` on any nonempty `κ` whenever
`otDiagM V` is invertible (without requiring entrywise nonnegativity or connectedness). -/
theorem rank_otNormalSchurM_le_of_isUnit {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Nonempty κ]
    {V : Matrix ι κ ℝ} (hM : IsUnit (otDiagM V)) :
    (otNormalSchurM V).rank ≤ Fintype.card κ - 1 := by
  obtain ⟨j₀⟩ := ‹Nonempty κ›
  have hmem : onesVec κ ∈ LinearMap.ker (otNormalSchurM V).mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact otNormalSchurM_mulVec_onesVec_of_isUnit hM
  have hne : onesVec κ ≠ 0 := fun h ↦ by
    have hj₀ := congrFun h j₀
    rw [onesVec_apply, Pi.zero_apply] at hj₀
    norm_num at hj₀
  have hle : Submodule.span ℝ {onesVec κ} ≤ LinearMap.ker (otNormalSchurM V).mulVecLin :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem)
  have hker : 1 ≤ Module.finrank ℝ (LinearMap.ker (otNormalSchurM V).mulVecLin) := by
    have h1 : Module.finrank ℝ (Submodule.span ℝ {onesVec κ}) = 1 := finrank_span_singleton hne
    exact h1 ▸ Submodule.finrank_mono hle
  have hrn := LinearMap.finrank_range_add_finrank_ker (otNormalSchurM V).mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at hrn
  have hrank : Module.finrank ℝ (LinearMap.range (otNormalSchurM V).mulVecLin) =
      (otNormalSchurM V).rank := rfl
  rw [hrank] at hrn
  omega

/-- Rank upper bound `(otNormalSchurM V).rank ≤ Fintype.card κ - 1` on any nonempty `κ` when all row
sums of `V` are strictly positive. -/
theorem rank_otNormalSchurM_le {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Nonempty κ]
    {V : Matrix ι κ ℝ} (hM : ∀ i, 0 < ∑ j, V i j) :
    (otNormalSchurM V).rank ≤ Fintype.card κ - 1 :=
  rank_otNormalSchurM_le_of_isUnit (isUnit_otDiagM hM)

/-- Rank upper bound `(otNormalSchurN V).rank ≤ Fintype.card ι - 1` on any nonempty `ι` whenever
`otDiagN V` is invertible (without requiring entrywise nonnegativity or connectedness). -/
theorem rank_otNormalSchurN_le_of_isUnit {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Nonempty ι]
    {V : Matrix ι κ ℝ} (hN : IsUnit (otDiagN V)) :
    (otNormalSchurN V).rank ≤ Fintype.card ι - 1 := by
  rw [← otNormalSchurM_transpose]
  exact rank_otNormalSchurM_le_of_isUnit (by rwa [otDiagM_transpose])

/-- Rank upper bound `(otNormalSchurN V).rank ≤ Fintype.card ι - 1` on any nonempty `ι` when all
column sums of `V` are strictly positive. -/
theorem rank_otNormalSchurN_le {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Nonempty ι]
    {V : Matrix ι κ ℝ} (hN : ∀ j, 0 < ∑ i, V i j) :
    (otNormalSchurN V).rank ≤ Fintype.card ι - 1 :=
  rank_otNormalSchurN_le_of_isUnit (isUnit_otDiagN hN)

/-- Connectedness of `primaryBipartiteGraph V` on nonempty `ι` and `κ` with `V ≥ 0` forces every row
sum of `V` to be strictly positive. -/
theorem row_sum_pos_of_connected_primaryBipartiteGraph {ι κ : Type*}
    [Fintype κ] [Nonempty κ] {V : Matrix ι κ ℝ} (hV : ∀ i j, 0 ≤ V i j)
    (hConn : (primaryBipartiteGraph V).Connected) (i : ι) :
    0 < ∑ j : κ, V i j := by
  obtain ⟨j₀⟩ := ‹Nonempty κ›
  have hreach : (primaryBipartiteGraph V).Reachable (.inl i) (.inr j₀) :=
    hConn.preconnected (.inl i) (.inr j₀)
  obtain ⟨w, hadj⟩ := hreach.nonempty_neighborSet_left (by simp)
  rw [SimpleGraph.mem_neighborSet] at hadj
  cases w with
  | inl _ => exact (primaryBipartiteGraph_not_adj_inl_inl hadj).elim
  | inr j =>
    have hne : V i j ≠ 0 := primaryBipartiteGraph_adj_inl_inr.mp hadj
    have hpos : 0 < V i j := lt_of_le_of_ne (hV i j) (Ne.symm hne)
    exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun k _ ↦ hV i k) (Finset.mem_univ j))

/-- Connectedness of `primaryBipartiteGraph V` on nonempty `ι` and `κ` with `V ≥ 0` forces every
column sum of `V` to be strictly positive. -/
theorem col_sum_pos_of_connected_primaryBipartiteGraph {ι κ : Type*}
    [Fintype ι] [Nonempty ι] {V : Matrix ι κ ℝ} (hV : ∀ i j, 0 ≤ V i j)
    (hConn : (primaryBipartiteGraph V).Connected) (j : κ) :
    0 < ∑ i : ι, V i j := by
  have hConnT : (primaryBipartiteGraph Vᵀ).Connected :=
    (primaryBipartiteGraph_transpose_iso V).connected_iff.mpr hConn
  exact row_sum_pos_of_connected_primaryBipartiteGraph (fun j' i' ↦ hV i' j') hConnT j

private lemma const_along_walk {W : Type*} {G : SimpleGraph W} {f : W → ℝ}
    (hedges : ∀ ⦃u v : W⦄, G.Adj u v → f u = f v) :
    ∀ {u v : W}, G.Walk u v → f u = f v
  | _, _, .nil => rfl
  | _, _, .cons hadj q => (hedges hadj).trans (const_along_walk hedges q)

/-- **Exact Nullspace of `otNormalSchurM` under Connected Bipartite Support**: if `V ≥ 0` on
`ι × κ` (`Nonempty κ`) and `primaryBipartiteGraph V` is connected, then the kernel of
`(otNormalSchurM V).mulVecLin` is the one-dimensional subspace spanned by `onesVec κ`. -/
theorem ker_otNormalSchurM_of_connected {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Nonempty κ]
    {V : Matrix ι κ ℝ} (hV : ∀ i j, 0 ≤ V i j) (hConn : (primaryBipartiteGraph V).Connected) :
    LinearMap.ker (otNormalSchurM V).mulVecLin = Submodule.span ℝ {onesVec κ} := by
  have hM : ∀ i : ι, 0 < ∑ j : κ, V i j :=
    row_sum_pos_of_connected_primaryBipartiteGraph hV hConn
  obtain ⟨j₀⟩ := ‹Nonempty κ›
  ext x
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · let y : ι → ℝ := (otDiagM V)⁻¹ *ᵥ (V *ᵥ x)
    have hquad0 : ∑ i : ι, ∑ j : κ, V i j * (x j - y i) ^ 2 = 0 := by
      rw [← dotProduct_otNormalSchurM_mulVec hM x, hx, dotProduct_zero]
    have hrow0 : ∀ i : ι, ∑ j : κ, V i j * (x j - y i) ^ 2 = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦
        Finset.sum_nonneg fun j' _ ↦ mul_nonneg (hV i' j') (sq_nonneg _)).mp
        hquad0 i (Finset.mem_univ i)
    have hterm0 : ∀ (i : ι) (j : κ), V i j * (x j - y i) ^ 2 = 0 := fun i j ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ mul_nonneg (hV i j') (sq_nonneg _)).mp
        (hrow0 i) j (Finset.mem_univ j)
    let f : ι ⊕ κ → ℝ := Sum.elim y x
    have hedges : ∀ ⦃u v : ι ⊕ κ⦄, (primaryBipartiteGraph V).Adj u v → f u = f v := by
      intro u v hadj
      cases u with
      | inl i =>
        cases v with
        | inl _ => exact (primaryBipartiteGraph_not_adj_inl_inl hadj).elim
        | inr j =>
          have hne : V i j ≠ 0 := primaryBipartiteGraph_adj_inl_inr.mp hadj
          have hsq0 : (x j - y i) ^ 2 = 0 := (mul_eq_zero.mp (hterm0 i j)).resolve_left hne
          have hsub0 : x j - y i = 0 := sq_eq_zero_iff.mp hsq0
          dsimp only [f]; simp only [Sum.elim_inl, Sum.elim_inr]; linarith
      | inr j =>
        cases v with
        | inl i =>
          have hne : V i j ≠ 0 := primaryBipartiteGraph_adj_inr_inl.mp hadj
          have hsq0 : (x j - y i) ^ 2 = 0 := (mul_eq_zero.mp (hterm0 i j)).resolve_left hne
          have hsub0 : x j - y i = 0 := sq_eq_zero_iff.mp hsq0
          dsimp only [f]; simp only [Sum.elim_inl, Sum.elim_inr]; linarith
        | inr _ => exact (primaryBipartiteGraph_not_adj_inr_inr hadj).elim
    refine ⟨x j₀, ?_⟩
    ext j
    obtain ⟨p⟩ := hConn.preconnected (.inr j₀) (.inr j)
    have heq := const_along_walk hedges p
    simpa [f, onesVec_apply] using heq
  · rintro ⟨c, rfl⟩
    rw [Matrix.mulVec_smul, otNormalSchurM_mulVec_onesVec hM, smul_zero]

/-- Nullity of `otNormalSchurM V` equals `1` when `V ≥ 0` and `primaryBipartiteGraph V` is
connected. -/
theorem finrank_ker_otNormalSchurM_of_connected {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Nonempty κ]
    {V : Matrix ι κ ℝ} (hV : ∀ i j, 0 ≤ V i j) (hConn : (primaryBipartiteGraph V).Connected) :
    Module.finrank ℝ (LinearMap.ker (otNormalSchurM V).mulVecLin) = 1 := by
  obtain ⟨j₀⟩ := ‹Nonempty κ›
  rw [ker_otNormalSchurM_of_connected hV hConn]
  refine finrank_span_singleton fun h ↦ ?_
  have hj₀ := congrFun h j₀
  rw [onesVec_apply, Pi.zero_apply] at hj₀
  norm_num at hj₀

/-- Additive rank-deficiency-by-one formula `(otNormalSchurM V).rank + 1 = Fintype.card κ` when
`V ≥ 0` and `primaryBipartiteGraph V` is connected. -/
theorem rank_otNormalSchurM_add_one_of_connected {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Nonempty κ]
    {V : Matrix ι κ ℝ} (hV : ∀ i j, 0 ≤ V i j) (hConn : (primaryBipartiteGraph V).Connected) :
    (otNormalSchurM V).rank + 1 = Fintype.card κ := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (otNormalSchurM V).mulVecLin
  rw [Module.finrank_fintype_fun_eq_card,
    finrank_ker_otNormalSchurM_of_connected hV hConn] at hrn
  exact hrn

/-- **Exact Rank Deficiency by One of `otNormalSchurM`**: when `V ≥ 0` on `ι × κ` (`Nonempty κ`)
and `primaryBipartiteGraph V` is connected, `(otNormalSchurM V).rank = Fintype.card κ - 1`. -/
theorem rank_otNormalSchurM_of_connected {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Nonempty κ]
    {V : Matrix ι κ ℝ} (hV : ∀ i j, 0 ≤ V i j) (hConn : (primaryBipartiteGraph V).Connected) :
    (otNormalSchurM V).rank = Fintype.card κ - 1 := by
  have h := rank_otNormalSchurM_add_one_of_connected hV hConn
  omega

/-- **Exact Nullspace of `otNormalSchurN` under Connected Bipartite Support**: if `V ≥ 0` on
`ι × κ` (`Nonempty ι`) and `primaryBipartiteGraph V` is connected, then the kernel of
`(otNormalSchurN V).mulVecLin` is the one-dimensional subspace spanned by `onesVec ι`. -/
theorem ker_otNormalSchurN_of_connected {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Nonempty ι]
    {V : Matrix ι κ ℝ} (hV : ∀ i j, 0 ≤ V i j) (hConn : (primaryBipartiteGraph V).Connected) :
    LinearMap.ker (otNormalSchurN V).mulVecLin = Submodule.span ℝ {onesVec ι} := by
  rw [← otNormalSchurM_transpose]
  exact ker_otNormalSchurM_of_connected (fun j i ↦ hV i j)
    ((primaryBipartiteGraph_transpose_iso V).connected_iff.mpr hConn)

/-- Nullity of `otNormalSchurN V` equals `1` when `V ≥ 0` and `primaryBipartiteGraph V` is
connected. -/
theorem finrank_ker_otNormalSchurN_of_connected {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Nonempty ι]
    {V : Matrix ι κ ℝ} (hV : ∀ i j, 0 ≤ V i j) (hConn : (primaryBipartiteGraph V).Connected) :
    Module.finrank ℝ (LinearMap.ker (otNormalSchurN V).mulVecLin) = 1 := by
  rw [← otNormalSchurM_transpose]
  exact finrank_ker_otNormalSchurM_of_connected (fun j i ↦ hV i j)
    ((primaryBipartiteGraph_transpose_iso V).connected_iff.mpr hConn)

/-- Additive rank-deficiency-by-one formula `(otNormalSchurN V).rank + 1 = Fintype.card ι` when
`V ≥ 0` and `primaryBipartiteGraph V` is connected. -/
theorem rank_otNormalSchurN_add_one_of_connected {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Nonempty ι]
    {V : Matrix ι κ ℝ} (hV : ∀ i j, 0 ≤ V i j) (hConn : (primaryBipartiteGraph V).Connected) :
    (otNormalSchurN V).rank + 1 = Fintype.card ι := by
  rw [← otNormalSchurM_transpose]
  exact rank_otNormalSchurM_add_one_of_connected (fun j i ↦ hV i j)
    ((primaryBipartiteGraph_transpose_iso V).connected_iff.mpr hConn)

/-- **Exact Rank Deficiency by One of `otNormalSchurN`**: when `V ≥ 0` on `ι × κ` (`Nonempty ι`)
and `primaryBipartiteGraph V` is connected, `(otNormalSchurN V).rank = Fintype.card ι - 1`. -/
theorem rank_otNormalSchurN_of_connected {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Nonempty ι]
    {V : Matrix ι κ ℝ} (hV : ∀ i j, 0 ≤ V i j) (hConn : (primaryBipartiteGraph V).Connected) :
    (otNormalSchurN V).rank = Fintype.card ι - 1 := by
  have h := rank_otNormalSchurN_add_one_of_connected hV hConn
  omega

/-- Every strictly positive matrix `V` (`∀ i j, 0 < V i j`) on nonempty `ι` and `κ` induces a
connected primary bipartite graph. -/
theorem connected_primaryBipartiteGraph_of_pos {ι κ : Type*}
    [Nonempty ι] [Nonempty κ] {V : Matrix ι κ ℝ} (hV : ∀ i j, 0 < V i j) :
    (primaryBipartiteGraph V).Connected := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨j₀⟩ := ‹Nonempty κ›
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨.inl i₀, fun w ↦ ?_⟩
  cases w with
  | inl i =>
    have h1 : (primaryBipartiteGraph V).Adj (.inl i₀) (.inr j₀) := (hV i₀ j₀).ne'
    have h2 : (primaryBipartiteGraph V).Adj (.inr j₀) (.inl i) := (hV i j₀).ne'
    exact ⟨.cons h1 (.cons h2 .nil)⟩
  | inr j =>
    have h1 : (primaryBipartiteGraph V).Adj (.inl i₀) (.inr j) := (hV i₀ j).ne'
    exact ⟨.cons h1 .nil⟩

/-- On any strictly positive dense IPM iterate `V > 0`, `ker (otNormalSchurM V).mulVecLin` is
spanned by `onesVec κ`. -/
theorem ker_otNormalSchurM_of_pos {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ]
    {V : Matrix ι κ ℝ} (hV : ∀ i j, 0 < V i j) :
    LinearMap.ker (otNormalSchurM V).mulVecLin = Submodule.span ℝ {onesVec κ} :=
  ker_otNormalSchurM_of_connected (fun i j ↦ (hV i j).le)
    (connected_primaryBipartiteGraph_of_pos hV)

/-- On any strictly positive dense IPM iterate `V > 0`,
`(otNormalSchurM V).rank = Fintype.card κ - 1`. -/
theorem rank_otNormalSchurM_of_pos {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ]
    {V : Matrix ι κ ℝ} (hV : ∀ i j, 0 < V i j) :
    (otNormalSchurM V).rank = Fintype.card κ - 1 :=
  rank_otNormalSchurM_of_connected (fun i j ↦ (hV i j).le)
    (connected_primaryBipartiteGraph_of_pos hV)

/-- On any strictly positive dense IPM iterate `V > 0`, `ker (otNormalSchurN V).mulVecLin` is
spanned by `onesVec ι`. -/
theorem ker_otNormalSchurN_of_pos {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ]
    {V : Matrix ι κ ℝ} (hV : ∀ i j, 0 < V i j) :
    LinearMap.ker (otNormalSchurN V).mulVecLin = Submodule.span ℝ {onesVec ι} :=
  ker_otNormalSchurN_of_connected (fun i j ↦ (hV i j).le)
    (connected_primaryBipartiteGraph_of_pos hV)

/-- On any strictly positive dense IPM iterate `V > 0`,
`(otNormalSchurN V).rank = Fintype.card ι - 1`. -/
theorem rank_otNormalSchurN_of_pos {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ]
    {V : Matrix ι κ ℝ} (hV : ∀ i j, 0 < V i j) :
    (otNormalSchurN V).rank = Fintype.card ι - 1 :=
  rank_otNormalSchurN_of_connected (fun i j ↦ (hV i j).le)
    (connected_primaryBipartiteGraph_of_pos hV)

end PosSemidefAndRank

end Papers.arxiv_2206_11009

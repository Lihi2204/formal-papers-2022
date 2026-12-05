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

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
public import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Subspaces
public import TauCeti.LinearAlgebra.Matrix.Cholesky.Equiv

import Mathlib.Algebra.Order.Star.Real
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Chordal Matrix Sparsity, Zero-Fill-In Cholesky Factorization, and Bipartite Gram Graphs

This module formalizes under standard Lean axioms the graph-theoretic sparsity results for
positive definite Cholesky factorizations and bipartite Gram matrices from Section 2.2 and
Section 4.1 of Zanetti and Gondzio (`arXiv:2206.11009v2`).

1. **Undirected sparsity graphs and chordal sparsity patterns**:
   `patternGraph`, `IsChordalPattern`, `matrixSparsityGraph`, and `HasChordalSparsity` associate
   undirected loopless simple graphs and chordality predicates to coordinate sparsity patterns
   `S : Set (V × V)` and real square matrices `A : Matrix V V ℝ`.
2. **Rose's chordal Cholesky zero-fill-in characterization**:
   `permutedCholeskyFactor` and `HasZeroFillInCholesky` package the Cholesky factor `L` of a
   symmetrically permuted positive definite matrix `A.submatrix σ σ = L * Lᵀ`. Both standard forms
   (`isChordalPattern_iff_forall_posDef_subset_zeroFillIn` and
   `isChordalPattern_iff_forall_posDef_exact_zeroFillIn`) are proved for symmetric reflexive
   patterns `S`.
3. **Primary bipartite graphs, block adjacency squares, forest edge bounds, and secondary graphs**:
   `primaryBipartiteGraph`, `bipartiteAdjMatrix`, `bipartiteAdjMatrix_sq`,
   `card_edgeFinset_primaryBipartiteGraph`, `nnz_add_one_le_of_isAcyclic_primaryBipartiteGraph`,
   `nnz_le_of_isAcyclic_primaryBipartiteGraph`, and `secondaryGraph` formalize the bipartite
   graph `PG`, block adjacency square, forest support bound `M.nnz ≤ m + n - 1`, and two-step
   secondary graph `SG`, identifying `matrixSparsityGraph (M * Mᵀ)` with `secondaryGraph M` under
   `M ≥ 0` and unconditionally when `primaryBipartiteGraph M` is acyclic.
4. **Bipartite eight-cycle chord condition and signed cancellation counterexample**:
   `isChordal_secondaryGraph_of_eight_cycle_chord` proves that if every simple cycle of length at
   least `8` in `primaryBipartiteGraph M` has a chord, then `secondaryGraph M` is chordal, yielding
   `hasChordalSparsity_mul_transpose_of_nonneg`, `hasChordalSparsity_transpose_mul_of_nonneg`,
   `hasChordalSparsity_mul_transpose_of_isAcyclic`, and
   `hasChordalSparsity_transpose_mul_of_isAcyclic`, paired with the signed `4 × 2` cancellation
   counterexample `signedCounterexampleMatrix`.

## Main declarations

- **Sparsity graphs**: `Papers.arxiv_2206_11009.patternGraph`,
  `Papers.arxiv_2206_11009.IsChordalPattern`,
  `Papers.arxiv_2206_11009.matrixSparsityGraph`,
  `Papers.arxiv_2206_11009.matrixSparsityGraph_adj_of_isSymm`,
  `Papers.arxiv_2206_11009.matrixSparsityGraph_transpose`,
  `Papers.arxiv_2206_11009.HasChordalSparsity`.
- **Chordal Cholesky zero-fill-in**: `Papers.arxiv_2206_11009.posDef_submatrix_equiv`,
  `Papers.arxiv_2206_11009.isSelfAdjoint_submatrix_equiv`,
  `Papers.arxiv_2206_11009.permutedCholeskyFactor`,
  `Papers.arxiv_2206_11009.HasZeroFillInCholesky`,
  `Papers.arxiv_2206_11009.isChordalPattern_iff_forall_posDef_subset_zeroFillIn`,
  `Papers.arxiv_2206_11009.isChordalPattern_iff_forall_posDef_exact_zeroFillIn`.
- **Bipartite & secondary graphs**: `Papers.arxiv_2206_11009.primaryBipartiteGraph`,
  `Papers.arxiv_2206_11009.bipartiteAdjMatrix`,
  `Papers.arxiv_2206_11009.bipartiteAdjMatrix_sq`,
  `Papers.arxiv_2206_11009.primaryBipartiteGraph_transpose_iso`,
  `Papers.arxiv_2206_11009.card_edgeFinset_primaryBipartiteGraph`,
  `Papers.arxiv_2206_11009.nnz_add_one_le_of_isAcyclic_primaryBipartiteGraph`,
  `Papers.arxiv_2206_11009.nnz_le_of_isAcyclic_primaryBipartiteGraph`,
  `Papers.arxiv_2206_11009.secondaryGraph`,
  `Papers.arxiv_2206_11009.isClique_secondaryGraph_of_col`,
  `Papers.arxiv_2206_11009.matrixSparsityGraph_mul_transpose_eq_secondaryGraph_of_nonneg`,
  `Papers.arxiv_2206_11009.matrixSparsityGraph_mul_transpose_eq_secondaryGraph_of_isAcyclic`.
- **Eight-cycle chord theorem & counterexample**:
  `Papers.arxiv_2206_11009.isChordal_secondaryGraph_of_eight_cycle_chord`,
  `Papers.arxiv_2206_11009.isChordal_secondaryGraph_of_exists_isChord`,
  `Papers.arxiv_2206_11009.hasChordalSparsity_mul_transpose_of_nonneg`,
  `Papers.arxiv_2206_11009.hasChordalSparsity_transpose_mul_of_nonneg`,
  `Papers.arxiv_2206_11009.hasChordalSparsity_mul_transpose_of_nonneg_not_isChordless`,
  `Papers.arxiv_2206_11009.hasChordalSparsity_transpose_mul_of_nonneg_not_isChordless`,
  `Papers.arxiv_2206_11009.hasChordalSparsity_mul_transpose_of_isAcyclic`,
  `Papers.arxiv_2206_11009.hasChordalSparsity_transpose_mul_of_isAcyclic`,
  `Papers.arxiv_2206_11009.signedCounterexampleMatrix`,
  `Papers.arxiv_2206_11009.signedCounterexample_eight_cycle_chord_not_hasChordalSparsity`,
  `Papers.arxiv_2206_11009.absSignedCounterexampleMatrix`,
  `Papers.arxiv_2206_11009.absSignedCounterexample_nonneg_not_isAcyclic_hasChordalSparsity`.

## Source correspondence

- `arXiv:2206.11009v2` (`main.tex`):
  - Section 2.2 (`\label{graph_formulation}`, line 191):
    `nnz_le_of_isAcyclic_primaryBipartiteGraph`.
  - Section 4.1 (lines 395–403), Theorem 1 (Rose's chordal Cholesky theorem):
    `isChordalPattern_iff_forall_posDef_subset_zeroFillIn`,
    `isChordalPattern_iff_forall_posDef_exact_zeroFillIn`.
  - Section 4.1, Equation (14) (`\label{bipartite_adjacency}`, lines 405–425):
    `primaryBipartiteGraph`, `bipartiteAdjMatrix`, `bipartiteAdjMatrix_sq`, `secondaryGraph`.
  - Section 4.1, Theorem 2 (`\label{theorem_graph}`, lines 413–461) and Corollary 1
    (`\label{corollarychordal}`, lines 473–482):
    `isChordal_secondaryGraph_of_eight_cycle_chord`,
    `hasChordalSparsity_mul_transpose_of_nonneg`, `hasChordalSparsity_transpose_mul_of_nonneg`,
    `hasChordalSparsity_mul_transpose_of_isAcyclic`,
    `hasChordalSparsity_transpose_mul_of_isAcyclic`.

## Formalization Notes

In `arXiv:2206.11009v2`, Theorem 2 (`\label{theorem_graph}`, Section 4.1, line 415) states for an
arbitrary matrix `M ∈ ℝ^{m × n}` that if every cycle of length `≥ 8` in its bipartite graph has a
chord, then `M * Mᵀ` has chordal sparsity pattern, asserting in the proof (line 425) that `M * Mᵀ`
has the same off-diagonal sparsity pattern as the secondary graph `SG`. For general signed real
matrices, distinct rows sharing two common nonzero columns can have orthogonal inner product,
deleting edges of `SG` from `matrixSparsityGraph (M * Mᵀ)`: `signedCounterexampleMatrix` (`4 × 2`)
satisfies the primary cycle hypothesis vacuously (every simple cycle in its bipartite graph has
length `≤ 4`), yet `matrixSparsityGraph (M * Mᵀ)` is an induced `4`-cycle. The graph-level theorem
for `SG` holds unconditionally (`isChordal_secondaryGraph_of_eight_cycle_chord`), and the matrix
conclusion holds both for entrywise nonnegative matrices
(`hasChordalSparsity_mul_transpose_of_nonneg`, covering all Optimal Transport scaling matrices `V`
and `V̂` in the paper) and unconditionally when the primary bipartite graph is acyclic
(`hasChordalSparsity_mul_transpose_of_isAcyclic`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2206_11009

/-! ### 1. Undirected Sparsity Graphs and Chordal Sparsity Patterns -/

section SparsityGraphs

variable {V : Type*}

/-- The undirected loopless simple graph associated with a coordinate sparsity pattern
`S : Set (V × V)`, joining distinct vertices `u ≠ v` whenever `(u, v) ∈ S` or `(v, u) ∈ S`. -/
def patternGraph (S : Set (V × V)) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ((u, v) ∈ S ∨ (v, u) ∈ S)
  symm := ⟨by intro _ _ h; exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by intro _ h; exact h.1 rfl⟩

/-- Definitional expansion of adjacency in `patternGraph`. -/
theorem patternGraph_def (S : Set (V × V)) (u v : V) :
    (patternGraph S).Adj u v = (u ≠ v ∧ ((u, v) ∈ S ∨ (v, u) ∈ S)) := rfl

@[simp, grind =]
theorem patternGraph_adj {S : Set (V × V)} {u v : V} :
    (patternGraph S).Adj u v ↔ u ≠ v ∧ ((u, v) ∈ S ∨ (v, u) ∈ S) := Iff.rfl

/-- For a symmetric coordinate pattern `S`, adjacency in `patternGraph S` between `u` and `v` is
equivalent to `u ≠ v ∧ (u, v) ∈ S`. -/
theorem patternGraph_adj_of_symm {S : Set (V × V)}
    (hSymm : ∀ u v, (u, v) ∈ S → (v, u) ∈ S) {u v : V} :
    (patternGraph S).Adj u v ↔ u ≠ v ∧ (u, v) ∈ S :=
  ⟨fun ⟨hne, h⟩ ↦ ⟨hne, h.elim id (hSymm v u)⟩, fun ⟨hne, h⟩ ↦ ⟨hne, .inl h⟩⟩

/-- Coordinate reflection `Prod.swap` leaves `patternGraph` unchanged. -/
@[simp, grind =]
theorem patternGraph_swap (S : Set (V × V)) :
    patternGraph (Prod.swap '' S) = patternGraph S := by
  ext u v
  simp only [patternGraph_adj, Set.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
  exact ⟨fun ⟨hne, h⟩ ↦ ⟨hne, h.elim (fun ⟨_, _, hab, h1, h2⟩ ↦ .inr (h2 ▸ h1 ▸ hab))
      (fun ⟨_, _, hab, h1, h2⟩ ↦ .inl (h1 ▸ h2 ▸ hab))⟩,
    fun ⟨hne, h⟩ ↦ ⟨hne, h.elim (fun h1 ↦ .inr ⟨u, v, h1, rfl, rfl⟩)
      (fun h2 ↦ .inl ⟨v, u, h2, rfl, rfl⟩)⟩⟩

/-- A coordinate sparsity pattern `S : Set (V × V)` is chordal if its undirected off-diagonal
graph `patternGraph S` is chordal. -/
def IsChordalPattern (S : Set (V × V)) : Prop :=
  (patternGraph S).IsChordal

/-- Definitional expansion of `IsChordalPattern`. -/
theorem isChordalPattern_def (S : Set (V × V)) :
    IsChordalPattern S = (patternGraph S).IsChordal := rfl

@[simp, grind =]
theorem isChordalPattern_iff {S : Set (V × V)} :
    IsChordalPattern S ↔ (patternGraph S).IsChordal := Iff.rfl

/-- The undirected off-diagonal sparsity graph of a real square matrix `A : Matrix V V ℝ`, defined
as `patternGraph A.supportPattern`. -/
def matrixSparsityGraph (A : Matrix V V ℝ) : SimpleGraph V :=
  patternGraph A.supportPattern

/-- Definitional expansion of `matrixSparsityGraph`. -/
theorem matrixSparsityGraph_def (A : Matrix V V ℝ) :
    matrixSparsityGraph A = patternGraph A.supportPattern := rfl

/-- Adjacency characterization in `matrixSparsityGraph A` for an arbitrary square matrix `A`. -/
theorem matrixSparsityGraph_adj {A : Matrix V V ℝ} {u v : V} :
    (matrixSparsityGraph A).Adj u v ↔ u ≠ v ∧ (A u v ≠ 0 ∨ A v u ≠ 0) := by
  simp [matrixSparsityGraph_def]

/-- For a symmetric matrix `A`, distinct vertices `u ≠ v` are adjacent in `matrixSparsityGraph A`
if and only if `A u v ≠ 0`. -/
@[simp, grind =]
theorem matrixSparsityGraph_adj_of_isSymm {A : Matrix V V ℝ} (hA : A.IsSymm) {u v : V} :
    (matrixSparsityGraph A).Adj u v ↔ u ≠ v ∧ A u v ≠ 0 := by
  rw [matrixSparsityGraph_adj, hA.apply v u, or_self]

/-- Transposing a matrix leaves its undirected sparsity graph unchanged. -/
@[simp, grind =]
theorem matrixSparsityGraph_transpose (A : Matrix V V ℝ) :
    matrixSparsityGraph Aᵀ = matrixSparsityGraph A := by
  rw [matrixSparsityGraph_def, Matrix.supportPattern_transpose, patternGraph_swap,
    ← matrixSparsityGraph_def]

/-- A real square matrix `A : Matrix V V ℝ` has chordal sparsity pattern if its undirected
off-diagonal sparsity graph `matrixSparsityGraph A` is chordal. -/
def HasChordalSparsity (A : Matrix V V ℝ) : Prop :=
  (matrixSparsityGraph A).IsChordal

/-- Definitional expansion of `HasChordalSparsity`. -/
theorem hasChordalSparsity_def (A : Matrix V V ℝ) :
    HasChordalSparsity A = (matrixSparsityGraph A).IsChordal := rfl

@[simp, grind =]
theorem hasChordalSparsity_iff {A : Matrix V V ℝ} :
    HasChordalSparsity A ↔ (matrixSparsityGraph A).IsChordal := Iff.rfl

/-- `HasChordalSparsity A` agrees with `IsChordalPattern A.supportPattern`. -/
theorem hasChordalSparsity_iff_isChordalPattern {A : Matrix V V ℝ} :
    HasChordalSparsity A ↔ IsChordalPattern A.supportPattern := Iff.rfl

/-- Chordal matrix sparsity is invariant under matrix transposition. -/
theorem hasChordalSparsity_transpose_iff {A : Matrix V V ℝ} :
    HasChordalSparsity Aᵀ ↔ HasChordalSparsity A := by simp

end SparsityGraphs

/-! ### 2. Rose's Chordal Cholesky Zero-Fill-In Characterization -/

section ChordalCholesky

variable {V : Type*} [Fintype V]

/-- Symmetric row-and-column permutation by `σ : Fin (Fintype.card V) ≃ V` preserves positive
definiteness of a real matrix `A : Matrix V V ℝ`. -/
theorem posDef_submatrix_equiv {A : Matrix V V ℝ} (hA : A.PosDef)
    (σ : Fin (Fintype.card V) ≃ V) : (A.submatrix σ σ).PosDef :=
  hA.submatrix σ.injective

/-- Symmetric row-and-column permutation by `σ : Fin (Fintype.card V) ≃ V` of a positive definite
real matrix produces a self-adjoint matrix. -/
theorem isSelfAdjoint_submatrix_equiv {A : Matrix V V ℝ} (hA : A.PosDef)
    (σ : Fin (Fintype.card V) ≃ V) : IsSelfAdjoint (A.submatrix σ σ) :=
  Matrix.isHermitian_iff_isSelfAdjoint.mp (posDef_submatrix_equiv hA σ).isHermitian

/-- The lower-triangular Cholesky factor `L` of the symmetrically permuted positive definite matrix
`A.submatrix σ σ`, satisfying `L * Lᵀ = A.submatrix σ σ` and `0 < L i i`. -/
noncomputable def permutedCholeskyFactor {A : Matrix V V ℝ} (hA : A.PosDef)
    (σ : Fin (Fintype.card V) ≃ V) :
    Matrix (Fin (Fintype.card V)) (Fin (Fintype.card V)) ℝ :=
  (TauCeti.cholesky
    ⟨⟨A.submatrix σ σ, isSelfAdjoint_submatrix_equiv hA σ⟩, posDef_submatrix_equiv hA σ⟩).1

/-- Definitional expansion of `permutedCholeskyFactor`. -/
theorem permutedCholeskyFactor_def {A : Matrix V V ℝ} (hA : A.PosDef)
    (σ : Fin (Fintype.card V) ≃ V) :
    permutedCholeskyFactor hA σ =
      (TauCeti.cholesky
        ⟨⟨A.submatrix σ σ, isSelfAdjoint_submatrix_equiv hA σ⟩,
          posDef_submatrix_equiv hA σ⟩).1 := rfl

/-- The permuted Cholesky factor is lower triangular. -/
theorem permutedCholeskyFactor_isLowerTriangular {A : Matrix V V ℝ} (hA : A.PosDef)
    (σ : Fin (Fintype.card V) ≃ V) : (permutedCholeskyFactor hA σ).IsLowerTriangular :=
  (TauCeti.cholesky
    ⟨⟨A.submatrix σ σ, isSelfAdjoint_submatrix_equiv hA σ⟩, posDef_submatrix_equiv hA σ⟩).2.1

/-- Every diagonal entry of the permuted Cholesky factor is strictly positive. -/
theorem permutedCholeskyFactor_diag_pos {A : Matrix V V ℝ} (hA : A.PosDef)
    (σ : Fin (Fintype.card V) ≃ V) (i : Fin (Fintype.card V)) :
    0 < permutedCholeskyFactor hA σ i i :=
  (TauCeti.cholesky
    ⟨⟨A.submatrix σ σ, isSelfAdjoint_submatrix_equiv hA σ⟩, posDef_submatrix_equiv hA σ⟩).2.2 i

/-- Reconstruction identity `L * Lᵀ = A.submatrix σ σ` for `permutedCholeskyFactor`. -/
@[simp, grind =]
theorem permutedCholeskyFactor_mul_transpose {A : Matrix V V ℝ} (hA : A.PosDef)
    (σ : Fin (Fintype.card V) ≃ V) :
    permutedCholeskyFactor hA σ * (permutedCholeskyFactor hA σ)ᵀ = A.submatrix σ σ :=
  TauCeti.cholesky_mul_transpose
    ⟨⟨A.submatrix σ σ, isSelfAdjoint_submatrix_equiv hA σ⟩, posDef_submatrix_equiv hA σ⟩

/-- A permutation `σ : Fin (Fintype.card V) ≃ V` produces a Cholesky factor of `A` with zero
fill-in relative to `S : Set (V × V)` if every nonzero entry `(i, j)` of
`permutedCholeskyFactor hA σ` maps via `σ` into `S`. -/
def HasZeroFillInCholesky (S : Set (V × V)) {A : Matrix V V ℝ} (hA : A.PosDef)
    (σ : Fin (Fintype.card V) ≃ V) : Prop :=
  ∀ i j, permutedCholeskyFactor hA σ i j ≠ 0 → (σ i, σ j) ∈ S

/-- Definitional expansion of `HasZeroFillInCholesky`. -/
theorem hasZeroFillInCholesky_def (S : Set (V × V)) {A : Matrix V V ℝ} (hA : A.PosDef)
    (σ : Fin (Fintype.card V) ≃ V) :
    HasZeroFillInCholesky S hA σ =
      ∀ i j, permutedCholeskyFactor hA σ i j ≠ 0 → (σ i, σ j) ∈ S := rfl

@[simp, grind =]
theorem hasZeroFillInCholesky_iff {S : Set (V × V)} {A : Matrix V V ℝ} {hA : A.PosDef}
    {σ : Fin (Fintype.card V) ≃ V} :
    HasZeroFillInCholesky S hA σ ↔
      ∀ i j, permutedCholeskyFactor hA σ i j ≠ 0 → (σ i, σ j) ∈ S := Iff.rfl

/-- When `A.supportPattern = S`, `HasZeroFillInCholesky S hA σ` is equivalent to inclusion of the
Cholesky support pattern inside `(A.submatrix σ σ).supportPattern`. -/
theorem hasZeroFillInCholesky_iff_supportPattern_subset_of_eq {S : Set (V × V)}
    {A : Matrix V V ℝ} (hA : A.PosDef) (hAS : A.supportPattern = S)
    (σ : Fin (Fintype.card V) ≃ V) :
    HasZeroFillInCholesky S hA σ ↔
      (permutedCholeskyFactor hA σ).supportPattern ⊆ (A.submatrix σ σ).supportPattern := by
  rw [← hAS, hasZeroFillInCholesky_iff]
  simp only [Set.subset_def, Prod.forall, Matrix.mem_supportPattern_iff, Matrix.submatrix_apply]

private lemma lowerTriangular_mul_transpose_apply {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hLow : L.IsLowerTriangular) (i j : Fin n) :
    (L * Lᵀ) i j = L i j * L j j + ∑ k ∈ Finset.univ.filter (· < j), L i k * L j k := by
  have hj_notMem : j ∉ Finset.univ.filter (· < j) := by simp
  rw [Matrix.mul_apply,
    ← Finset.sum_subset (Finset.subset_univ (insert j (Finset.univ.filter (· < j)))),
    Finset.sum_insert hj_notMem]
  · simp only [Matrix.transpose_apply]
  · intro k _ hk_notMem
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hk_notMem
    have hjk : j < k := lt_of_le_of_ne (not_lt.mp hk_notMem.2) (Ne.symm hk_notMem.1)
    rw [Matrix.transpose_apply, hLow (OrderDual.toDual_lt_toDual.mpr hjk), mul_zero]

private lemma hasZeroFillInCholesky_of_isPerfectElimination {S : Set (V × V)}
    (hSymm : ∀ u v, (u, v) ∈ S → (v, u) ∈ S) (hDiag : ∀ u, (u, u) ∈ S)
    {A : Matrix V V ℝ} (hA : A.PosDef) (hSub : A.supportPattern ⊆ S)
    {σ : Fin (Fintype.card V) ≃ V} (hPEO : (patternGraph S).IsPerfectElimination σ) :
    HasZeroFillInCholesky S hA σ := by
  set L := permutedCholeskyFactor hA σ
  have hLow : L.IsLowerTriangular := permutedCholeskyFactor_isLowerTriangular hA σ
  have hPos : ∀ r, 0 < L r r := permutedCholeskyFactor_diag_pos hA σ
  have hMul : L * Lᵀ = A.submatrix σ σ := permutedCholeskyFactor_mul_transpose hA σ
  have hBelow : ∀ m : ℕ, ∀ i j : Fin (Fintype.card V),
      j.val = m → j < i → L i j ≠ 0 → (patternGraph S).Adj (σ i) (σ j) := by
    intro m; induction m using Nat.strongRecOn with
    | ind m ih =>
      intro i j hjm hji hLij
      by_contra hnadj
      have hne : σ i ≠ σ j := σ.injective.ne (ne_of_gt hji)
      have hnotS : (σ i, σ j) ∉ S := fun hmem ↦
        hnadj ((patternGraph_adj_of_symm hSymm).mpr ⟨hne, hmem⟩)
      have hAij : A (σ i) (σ j) = 0 := by_contra fun hne0 ↦ hnotS (hSub hne0)
      have hBij : (L * Lᵀ) i j = 0 := by simpa [hMul] using hAij
      rw [lowerTriangular_mul_transpose_apply hLow] at hBij
      have hsum0 : ∑ k ∈ Finset.univ.filter (· < j), L i k * L j k = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hkj : k < j := (Finset.mem_filter.mp hk).2
        by_contra hprod
        have hadj_ik := ih k.val (hjm ▸ hkj) i k rfl (hkj.trans hji) (left_ne_zero_of_mul hprod)
        have hadj_jk := ih k.val (hjm ▸ hkj) j k rfl hkj (right_ne_zero_of_mul hprod)
        exact hnadj (SimpleGraph.isPerfectElimination_iff.mp hPEO hkj (hkj.trans hji)
          (ne_of_lt hji) hadj_jk.symm hadj_ik.symm).symm
      rw [hsum0, add_zero] at hBij
      exact hLij ((mul_eq_zero.mp hBij).resolve_right (hPos j).ne')
  rw [hasZeroFillInCholesky_iff]
  intro i j hLij
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact (hLij (hLow (OrderDual.toDual_lt_toDual.mpr hij))).elim
  · exact hDiag (σ i)
  · exact ((patternGraph_adj_of_symm hSymm).mp (hBelow j.val i j rfl hji hLij)).2

private def stieltjesMatrix [DecidableEq V] (S : Set (V × V)) [DecidablePred (· ∈ S)] :
    Matrix V V ℝ :=
  Matrix.of fun u v ↦
    if u = v then (Fintype.card V : ℝ) + 1 else if (u, v) ∈ S then -1 else 0

private lemma stieltjesMatrix_apply [DecidableEq V] (S : Set (V × V)) [DecidablePred (· ∈ S)]
    (u v : V) :
    stieltjesMatrix S u v =
      if u = v then (Fintype.card V : ℝ) + 1 else if (u, v) ∈ S then -1 else 0 := rfl

private lemma stieltjesMatrix_isSymm [DecidableEq V] {S : Set (V × V)} [DecidablePred (· ∈ S)]
    (hSymm : ∀ u v, (u, v) ∈ S → (v, u) ∈ S) : (stieltjesMatrix S).IsSymm := by
  refine Matrix.IsSymm.ext_iff.mpr fun u v ↦ ?_
  by_cases huv : u = v
  · subst huv; simp [stieltjesMatrix_apply]
  · have hiff : (u, v) ∈ S ↔ (v, u) ∈ S := ⟨hSymm u v, hSymm v u⟩
    simp [stieltjesMatrix_apply, huv, Ne.symm huv, hiff]

private lemma stieltjesMatrix_supportPattern [DecidableEq V] {S : Set (V × V)}
    [DecidablePred (· ∈ S)] (hDiag : ∀ u, (u, u) ∈ S) :
    (stieltjesMatrix S).supportPattern = S := by
  ext ⟨u, v⟩
  rw [Matrix.mem_supportPattern_iff, stieltjesMatrix_apply]
  by_cases huv : u = v
  · subst huv
    have hpos : ((Fintype.card V : ℝ) + 1) ≠ 0 := by positivity
    simp [hpos, hDiag u]
  · by_cases hmem : (u, v) ∈ S <;> simp [huv, hmem]

private lemma stieltjesMatrix_posDef [DecidableEq V] {S : Set (V × V)} [DecidablePred (· ∈ S)]
    (hSymm : ∀ u v, (u, v) ∈ S → (v, u) ∈ S) : (stieltjesMatrix S).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (stieltjesMatrix_isSymm hSymm)) fun x hx ↦ ?_
  obtain ⟨u₀, hu₀⟩ := Function.ne_iff.mp hx
  let N : ℝ := (Fintype.card V : ℝ)
  have hpoint (u v : V) :
      -(x u ^ 2 + x v ^ 2) + (if u = v then (2 * N + 4) * x u ^ 2 else 0) ≤
        2 * (stieltjesMatrix S u v * (x u * x v)) := by
    rw [stieltjesMatrix_apply]
    by_cases huv : u = v
    · subst huv; simp only [↓reduceIte]; change -(x u ^ 2 + x u ^ 2) + (2 * N + 4) * x u ^ 2 ≤
        2 * ((N + 1) * (x u * x u)); linarith
    · simp only [huv, ↓reduceIte, add_zero]
      by_cases hmem : (u, v) ∈ S
      · simp only [hmem, ↓reduceIte]; nlinarith [sq_nonneg (x u - x v)]
      · simp only [hmem, ↓reduceIte, zero_mul, mul_zero]
        nlinarith [sq_nonneg (x u), sq_nonneg (x v)]
  have hquad : 2 * (star x ⬝ᵥ (stieltjesMatrix S *ᵥ x)) =
      ∑ u : V, ∑ v : V, 2 * (stieltjesMatrix S u v * (x u * x v)) := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
  have hsum_le :
      ∑ u : V, ∑ v : V, (-(x u ^ 2 + x v ^ 2) + (if u = v then (2 * N + 4) * x u ^ 2 else 0)) ≤
        2 * (star x ⬝ᵥ (stieltjesMatrix S *ᵥ x)) :=
    hquad ▸ Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hpoint u v
  have hlhs :
      ∑ u : V, ∑ v : V, (-(x u ^ 2 + x v ^ 2) + (if u = v then (2 * N + 4) * x u ^ 2 else 0)) =
        4 * ∑ u : V, x u ^ 2 := by
    have h1 (u : V) :
        ∑ v : V, (-(x u ^ 2 + x v ^ 2) + (if u = v then (2 * N + 4) * x u ^ 2 else 0)) =
          (N + 4) * x u ^ 2 - ∑ v : V, x v ^ 2 := by
      rw [Finset.sum_add_distrib]
      have hite : ∑ v : V, (if u = v then (2 * N + 4) * x u ^ 2 else 0) =
          (2 * N + 4) * x u ^ 2 := by simp
      have hneg : ∑ v : V, -(x u ^ 2 + x v ^ 2) = -(N * x u ^ 2 + ∑ v : V, x v ^ 2) := by
        simp [N, neg_add_rev, Finset.sum_add_distrib, add_comm]
      rw [hneg, hite]; ring
    simp_rw [h1]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change (N + 4) * (∑ u : V, x u ^ 2) - N * (∑ v : V, x v ^ 2) = 4 * ∑ u : V, x u ^ 2
    ring
  have hsq_pos : 0 < ∑ u : V, x u ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_ne_zero hu₀)
      (Finset.single_le_sum (fun u _ ↦ sq_nonneg (x u)) (Finset.mem_univ u₀))
  linarith

private lemma isPerfectElimination_of_stieltjes_zeroFillIn [DecidableEq V] {S : Set (V × V)}
    [DecidablePred (· ∈ S)] (hSymm : ∀ u v, (u, v) ∈ S → (v, u) ∈ S)
    (hA : (stieltjesMatrix S).PosDef) {σ : Fin (Fintype.card V) ≃ V}
    (hZF : HasZeroFillInCholesky S hA σ) :
    (patternGraph S).IsPerfectElimination σ := by
  set L := permutedCholeskyFactor hA σ
  have hLow : L.IsLowerTriangular := permutedCholeskyFactor_isLowerTriangular hA σ
  have hPos : ∀ r, 0 < L r r := permutedCholeskyFactor_diag_pos hA σ
  have hMul : L * Lᵀ = (stieltjesMatrix S).submatrix σ σ :=
    permutedCholeskyFactor_mul_transpose hA σ
  have hNonpos : ∀ m : ℕ, ∀ i j : Fin (Fintype.card V), j.val = m → j < i → L i j ≤ 0 := by
    intro m; induction m using Nat.strongRecOn with
    | ind m ih =>
      intro i j hjm hji
      have hne : σ i ≠ σ j := σ.injective.ne (ne_of_gt hji)
      have hBij_nonpos : stieltjesMatrix S (σ i) (σ j) ≤ 0 := by
        rw [stieltjesMatrix_apply, ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
        split_ifs <;> linarith
      have hId : L i j * L j j + ∑ r ∈ Finset.univ.filter (· < j), L i r * L j r =
          stieltjesMatrix S (σ i) (σ j) := by
        rw [← lowerTriangular_mul_transpose_apply hLow, hMul]; rfl
      have hsum_nonneg : 0 ≤ ∑ r ∈ Finset.univ.filter (· < j), L i r * L j r :=
        Finset.sum_nonneg fun r hr ↦ by
          have hrj : r < j := (Finset.mem_filter.mp hr).2
          exact mul_nonneg_of_nonpos_of_nonpos
            (ih r.val (hjm ▸ hrj) i r rfl (hrj.trans hji)) (ih r.val (hjm ▸ hrj) j r rfl hrj)
      exact nonpos_of_mul_nonpos_left (by linarith) (hPos j)
  have hNeg_of_adj {i k : Fin (Fintype.card V)}
      (hki : k < i) (hadj : (patternGraph S).Adj (σ i) (σ k)) : L i k < 0 := by
    obtain ⟨hne, hmemS⟩ := (patternGraph_adj_of_symm hSymm).mp hadj
    have hBik : stieltjesMatrix S (σ i) (σ k) = -1 := by simp [stieltjesMatrix_apply, hne, hmemS]
    have hId : L i k * L k k + ∑ r ∈ Finset.univ.filter (· < k), L i r * L k r = -1 := by
      rw [← lowerTriangular_mul_transpose_apply hLow, hMul, ← hBik]; rfl
    have hsum_nonneg : 0 ≤ ∑ r ∈ Finset.univ.filter (· < k), L i r * L k r :=
      Finset.sum_nonneg fun r hr ↦ by
        have hrk : r < k := (Finset.mem_filter.mp hr).2
        exact mul_nonneg_of_nonpos_of_nonpos
          (hNonpos r.val i r rfl (hrk.trans hki)) (hNonpos r.val k r rfl hrk)
    exact neg_of_mul_neg_left (by linarith) (hPos k).le
  rw [SimpleGraph.isPerfectElimination_iff]
  intro k j i hkj hki hji hadj_kj hadj_ki
  wlog hji_lt : j < i generalizing j i
  · exact (this hki hkj hji.symm hadj_ki hadj_kj
      (lt_of_le_of_ne (not_lt.mp hji_lt) hji.symm)).symm
  by_contra hnadj_ji
  have hne_ij : σ i ≠ σ j := σ.injective.ne (ne_of_gt hji_lt)
  have hnotS : (σ i, σ j) ∉ S := fun hmem ↦
    hnadj_ji ((patternGraph_adj_of_symm hSymm).mpr ⟨hne_ij, hmem⟩).symm
  have hBij : stieltjesMatrix S (σ i) (σ j) = 0 := by simp [stieltjesMatrix_apply, hne_ij, hnotS]
  have hLij : L i j = 0 := by_contra fun hne0 ↦ hnotS (hasZeroFillInCholesky_iff.mp hZF i j hne0)
  have hId : L i j * L j j + ∑ r ∈ Finset.univ.filter (· < j), L i r * L j r = 0 := by
    rw [← lowerTriangular_mul_transpose_apply hLow, hMul]; exact hBij
  have hterm_pos : 0 < L i k * L j k :=
    mul_pos_of_neg_of_neg (hNeg_of_adj hki hadj_ki.symm) (hNeg_of_adj hkj hadj_kj.symm)
  have hsum_pos : 0 < ∑ r ∈ Finset.univ.filter (· < j), L i r * L j r :=
    lt_of_lt_of_le hterm_pos <| Finset.single_le_sum
      (fun r hr ↦ by
        have hrj : r < j := (Finset.mem_filter.mp hr).2
        exact mul_nonneg_of_nonpos_of_nonpos
          (hNonpos r.val i r rfl (hrj.trans hji_lt)) (hNonpos r.val j r rfl hrj))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkj⟩)
  rw [hLij, zero_mul, zero_add] at hId
  linarith

/-- **Rose's Chordal Cholesky Characterization (exact-pattern form)**: a symmetric reflexive
sparsity pattern `S : Set (V × V)` is chordal if and only if every positive definite matrix `A`
with `A.supportPattern = S` admits a symmetric permutation `σ : Fin (Fintype.card V) ≃ V` whose
Cholesky factor has support pattern contained in `(A.submatrix σ σ).supportPattern`. -/
theorem isChordalPattern_iff_forall_posDef_exact_zeroFillIn {S : Set (V × V)}
    (hSymm : ∀ u v, (u, v) ∈ S → (v, u) ∈ S) (hDiag : ∀ u, (u, u) ∈ S) :
    IsChordalPattern S ↔
      ∀ (A : Matrix V V ℝ) (hA : A.PosDef), A.supportPattern = S →
        ∃ σ : Fin (Fintype.card V) ≃ V,
          (permutedCholeskyFactor hA σ).supportPattern ⊆ (A.submatrix σ σ).supportPattern := by
  rw [isChordalPattern_iff, SimpleGraph.isChordal_iff_exists_isPerfectElimination]
  constructor
  · rintro ⟨σ, hPEO⟩ A hA hAS
    refine ⟨σ, (hasZeroFillInCholesky_iff_supportPattern_subset_of_eq hA hAS σ).mp ?_⟩
    exact hasZeroFillInCholesky_of_isPerfectElimination hSymm hDiag hA hAS.le hPEO
  · intro h
    classical
    have hA : (stieltjesMatrix S).PosDef := stieltjesMatrix_posDef hSymm
    have hAS : (stieltjesMatrix S).supportPattern = S := stieltjesMatrix_supportPattern hDiag
    obtain ⟨σ, hsub⟩ := h (stieltjesMatrix S) hA hAS
    have hZF : HasZeroFillInCholesky S hA σ :=
      (hasZeroFillInCholesky_iff_supportPattern_subset_of_eq hA hAS σ).mpr hsub
    exact ⟨σ, isPerfectElimination_of_stieltjes_zeroFillIn hSymm hA hZF⟩

/-- **Rose's Chordal Cholesky Characterization (subset-pattern form)**: a symmetric reflexive
sparsity pattern `S : Set (V × V)` is chordal if and only if every positive definite matrix `A`
with `A.supportPattern ⊆ S` admits a symmetric permutation `σ : Fin (Fintype.card V) ≃ V`
satisfying `HasZeroFillInCholesky S hA σ`. -/
theorem isChordalPattern_iff_forall_posDef_subset_zeroFillIn {S : Set (V × V)}
    (hSymm : ∀ u v, (u, v) ∈ S → (v, u) ∈ S) (hDiag : ∀ u, (u, u) ∈ S) :
    IsChordalPattern S ↔
      ∀ (A : Matrix V V ℝ) (hA : A.PosDef), A.supportPattern ⊆ S →
        ∃ σ : Fin (Fintype.card V) ≃ V, HasZeroFillInCholesky S hA σ := by
  constructor
  · intro hS A hA hSub
    obtain ⟨σ, hPEO⟩ :=
      SimpleGraph.isChordal_iff_exists_isPerfectElimination.mp (isChordalPattern_iff.mp hS)
    exact ⟨σ, hasZeroFillInCholesky_of_isPerfectElimination hSymm hDiag hA hSub hPEO⟩
  · intro h
    rw [isChordalPattern_iff_forall_posDef_exact_zeroFillIn hSymm hDiag]
    intro A hA hAS
    obtain ⟨σ, hZF⟩ := h A hA hAS.le
    exact ⟨σ, (hasZeroFillInCholesky_iff_supportPattern_subset_of_eq hA hAS σ).mp hZF⟩

end ChordalCholesky

/-! ### 3. Primary Bipartite Graph, Block Adjacency Square, Forest Sparsity, and Secondary Graph -/

section BipartiteAndSecondary

variable {ι κ : Type*}

/-- The primary undirected bipartite graph `PG` on `ι ⊕ κ` with biadjacency matrix
`M : Matrix ι κ ℝ`, joining `Sum.inl i` and `Sum.inr j` whenever `M i j ≠ 0`. -/
def primaryBipartiteGraph (M : Matrix ι κ ℝ) : SimpleGraph (ι ⊕ κ) where
  Adj
    | .inl i, .inr j => M i j ≠ 0
    | .inr j, .inl i => M i j ≠ 0
    | .inl _, .inl _ => False
    | .inr _, .inr _ => False
  symm := ⟨by intro u v h; cases u <;> cases v <;> exact h⟩
  loopless := ⟨by intro u h; cases u <;> exact h⟩

/-- Definitional expansion of `primaryBipartiteGraph` on left-to-right pairs. -/
theorem primaryBipartiteGraph_def (M : Matrix ι κ ℝ) (i : ι) (j : κ) :
    (primaryBipartiteGraph M).Adj (.inl i) (.inr j) = (M i j ≠ 0) := rfl

@[simp, grind =]
theorem primaryBipartiteGraph_adj_inl_inr {M : Matrix ι κ ℝ} {i : ι} {j : κ} :
    (primaryBipartiteGraph M).Adj (.inl i) (.inr j) ↔ M i j ≠ 0 := Iff.rfl

@[simp, grind =]
theorem primaryBipartiteGraph_adj_inr_inl {M : Matrix ι κ ℝ} {j : κ} {i : ι} :
    (primaryBipartiteGraph M).Adj (.inr j) (.inl i) ↔ M i j ≠ 0 := Iff.rfl

@[simp]
theorem primaryBipartiteGraph_not_adj_inl_inl {M : Matrix ι κ ℝ} {i₁ i₂ : ι} :
    ¬ (primaryBipartiteGraph M).Adj (.inl i₁) (.inl i₂) := id

@[simp]
theorem primaryBipartiteGraph_not_adj_inr_inr {M : Matrix ι κ ℝ} {j₁ j₂ : κ} :
    ¬ (primaryBipartiteGraph M).Adj (.inr j₁) (.inr j₂) := id

/-- Matrices with the same support pattern induce the same primary bipartite graph. -/
theorem primaryBipartiteGraph_congr_supportPattern {M₁ M₂ : Matrix ι κ ℝ}
    (h : M₁.supportPattern = M₂.supportPattern) :
    primaryBipartiteGraph M₁ = primaryBipartiteGraph M₂ := by
  ext u v
  have hentry (i : ι) (j : κ) : M₁ i j ≠ 0 ↔ M₂ i j ≠ 0 := by
    simpa [Matrix.mem_supportPattern_iff] using Set.ext_iff.mp h (i, j)
  cases u <;> cases v <;> simp [hentry]

/-- The symmetric block adjacency matrix `[0, M; Mᵀ, 0]` on `ι ⊕ κ` associated with a biadjacency
matrix `M : Matrix ι κ ℝ`. -/
def bipartiteAdjMatrix (M : Matrix ι κ ℝ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
  Matrix.fromBlocks 0 M Mᵀ 0

/-- Definitional expansion of `bipartiteAdjMatrix`. -/
theorem bipartiteAdjMatrix_def (M : Matrix ι κ ℝ) :
    bipartiteAdjMatrix M = Matrix.fromBlocks 0 M Mᵀ 0 := rfl

@[simp, grind =]
theorem bipartiteAdjMatrix_inl_inl (M : Matrix ι κ ℝ) (i₁ i₂ : ι) :
    bipartiteAdjMatrix M (.inl i₁) (.inl i₂) = 0 := rfl

@[simp, grind =]
theorem bipartiteAdjMatrix_inl_inr (M : Matrix ι κ ℝ) (i : ι) (j : κ) :
    bipartiteAdjMatrix M (.inl i) (.inr j) = M i j := rfl

@[simp, grind =]
theorem bipartiteAdjMatrix_inr_inl (M : Matrix ι κ ℝ) (j : κ) (i : ι) :
    bipartiteAdjMatrix M (.inr j) (.inl i) = M i j := rfl

@[simp, grind =]
theorem bipartiteAdjMatrix_inr_inr (M : Matrix ι κ ℝ) (j₁ j₂ : κ) :
    bipartiteAdjMatrix M (.inr j₁) (.inr j₂) = 0 := rfl

/-- The block adjacency matrix `bipartiteAdjMatrix M` is symmetric. -/
theorem bipartiteAdjMatrix_isSymm (M : Matrix ι κ ℝ) :
    (bipartiteAdjMatrix M).IsSymm := by
  refine Matrix.IsSymm.ext_iff.mpr fun u v ↦ ?_
  cases u <;> cases v <;> simp

/-- Adjacency in `primaryBipartiteGraph M` coincides with nonvanishing of `bipartiteAdjMatrix M`. -/
theorem primaryBipartiteGraph_adj_iff_bipartiteAdjMatrix {M : Matrix ι κ ℝ} {u v : ι ⊕ κ} :
    (primaryBipartiteGraph M).Adj u v ↔ bipartiteAdjMatrix M u v ≠ 0 := by
  cases u <;> cases v <;> simp

/-- The undirected sparsity graph of `bipartiteAdjMatrix M` is `primaryBipartiteGraph M`. -/
@[simp, grind =]
theorem matrixSparsityGraph_bipartiteAdjMatrix (M : Matrix ι κ ℝ) :
    matrixSparsityGraph (bipartiteAdjMatrix M) = primaryBipartiteGraph M := by
  ext u v
  rw [matrixSparsityGraph_adj_of_isSymm (bipartiteAdjMatrix_isSymm M),
    ← primaryBipartiteGraph_adj_iff_bipartiteAdjMatrix]
  exact ⟨And.right, fun h ↦ ⟨h.ne, h⟩⟩

/-- Multiplying `bipartiteAdjMatrix M` by itself produces the block-diagonal Gram matrix
`fromBlocks (M * Mᵀ) 0 0 (Mᵀ * M)`. -/
theorem bipartiteAdjMatrix_mul_self [Fintype ι] [Fintype κ] (M : Matrix ι κ ℝ) :
    bipartiteAdjMatrix M * bipartiteAdjMatrix M = Matrix.fromBlocks (M * Mᵀ) 0 0 (Mᵀ * M) := by
  rw [bipartiteAdjMatrix_def, Matrix.fromBlocks_multiply]; simp

/-- Squaring the block bipartite adjacency matrix produces the block-diagonal Gram matrix
`fromBlocks (M * Mᵀ) 0 0 (Mᵀ * M)`. -/
theorem bipartiteAdjMatrix_sq [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (M : Matrix ι κ ℝ) :
    bipartiteAdjMatrix M ^ 2 = Matrix.fromBlocks (M * Mᵀ) 0 0 (Mᵀ * M) := by
  rw [sq, bipartiteAdjMatrix_mul_self]

/-- Graph isomorphism between `primaryBipartiteGraph Mᵀ` and `primaryBipartiteGraph M` induced by
swapping the two bipartition summands via `Equiv.sumComm κ ι`. -/
def primaryBipartiteGraph_transpose_iso (M : Matrix ι κ ℝ) :
    primaryBipartiteGraph Mᵀ ≃g primaryBipartiteGraph M where
  toEquiv := Equiv.sumComm κ ι
  map_rel_iff' := by intro u v; cases u <;> cases v <;> simp

@[simp, grind =]
theorem primaryBipartiteGraph_transpose_iso_apply (M : Matrix ι κ ℝ) (u : κ ⊕ ι) :
    primaryBipartiteGraph_transpose_iso M u = Equiv.sumComm κ ι u := rfl

private lemma edgeSet_primaryBipartiteGraph (M : Matrix ι κ ℝ) :
    (primaryBipartiteGraph M).edgeSet =
      (fun p : ι × κ ↦ s(Sum.inl p.1, Sum.inr p.2)) '' M.supportPattern := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [SimpleGraph.mem_edgeSet, Set.mem_image, Matrix.mem_supportPattern_iff, Prod.exists]
    cases u with
    | inl i =>
      cases v with
      | inl _ => simp
      | inr j =>
        simp only [primaryBipartiteGraph_adj_inl_inr, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq,
          reduceCtorEq, and_false, or_false]
        exact ⟨fun h ↦ ⟨i, j, h, rfl, rfl⟩, fun ⟨a, b, hab, ha, hb⟩ ↦ ha ▸ hb ▸ hab⟩
    | inr j =>
      cases v with
      | inl i =>
        simp only [primaryBipartiteGraph_adj_inr_inl, Sym2.eq_iff, reduceCtorEq, Sum.inl.injEq,
          Sum.inr.injEq, false_and, false_or]
        exact ⟨fun h ↦ ⟨i, j, h, rfl, rfl⟩, fun ⟨a, b, hab, hb, ha⟩ ↦ ha ▸ hb ▸ hab⟩
      | inr _ => simp

/-- The edge set cardinality `ncard` of `primaryBipartiteGraph M` equals `M.nnz`. -/
theorem ncard_edgeSet_primaryBipartiteGraph (M : Matrix ι κ ℝ) :
    (primaryBipartiteGraph M).edgeSet.ncard = M.nnz := by
  rw [edgeSet_primaryBipartiteGraph, Matrix.nnz_def]
  refine Set.ncard_image_of_injective _ fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h ↦ ?_
  rcases Sym2.eq_iff.mp h with ⟨hi, hj⟩ | ⟨hij, _⟩
  · exact Prod.ext (Sum.inl.inj hi) (Sum.inr.inj hj)
  · cases hij

/-- On finite index types, the number of edges in `primaryBipartiteGraph M` equals `M.nnz`. -/
theorem card_edgeFinset_primaryBipartiteGraph [Fintype ι] [Fintype κ] (M : Matrix ι κ ℝ)
    [DecidableRel (primaryBipartiteGraph M).Adj] :
    (primaryBipartiteGraph M).edgeFinset.card = M.nnz := by
  rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset, ncard_edgeSet_primaryBipartiteGraph]

/-- If `primaryBipartiteGraph M` is acyclic on a nonempty finite vertex set `ι ⊕ κ`, then
`M.nnz + 1 ≤ Fintype.card ι + Fintype.card κ`. -/
theorem nnz_add_one_le_of_isAcyclic_primaryBipartiteGraph [Fintype ι] [Fintype κ]
    [Nonempty (ι ⊕ κ)] {M : Matrix ι κ ℝ} (hAc : (primaryBipartiteGraph M).IsAcyclic) :
    M.nnz + 1 ≤ Fintype.card ι + Fintype.card κ := by
  have hle := hAc.ncard_edgeSet_add_one_le_card
  rwa [ncard_edgeSet_primaryBipartiteGraph, Nat.card_eq_fintype_card, Fintype.card_sum] at hle

/-- If `primaryBipartiteGraph M` is acyclic on finite index types `ι` and `κ`, then `M` has at
most `Fintype.card ι + Fintype.card κ - 1` nonzero entries. -/
theorem nnz_le_of_isAcyclic_primaryBipartiteGraph [Fintype ι] [Fintype κ] {M : Matrix ι κ ℝ}
    (hAc : (primaryBipartiteGraph M).IsAcyclic) :
    M.nnz ≤ Fintype.card ι + Fintype.card κ - 1 := by
  by_cases hne : Nonempty (ι ⊕ κ)
  · have := nnz_add_one_le_of_isAcyclic_primaryBipartiteGraph hAc; omega
  · rw [not_nonempty_iff] at hne
    have hEmpty : M.supportPattern = ∅ := by ext ⟨i, _⟩; exact (hne.false (.inl i)).elim
    rw [Matrix.nnz_def, hEmpty, Set.ncard_empty]; exact Nat.zero_le _

/-- The secondary graph `SG` on row indices `ι` associated with `M : Matrix ι κ ℝ`, joining
distinct rows `i₁ ≠ i₂` whenever they share a column `j : κ` with `M i₁ j ≠ 0` and `M i₂ j ≠ 0`
(equivalently, a length-two path in `primaryBipartiteGraph M`). -/
def secondaryGraph (M : Matrix ι κ ℝ) : SimpleGraph ι where
  Adj i₁ i₂ := i₁ ≠ i₂ ∧ ∃ j : κ, M i₁ j ≠ 0 ∧ M i₂ j ≠ 0
  symm := ⟨by rintro _ _ ⟨hne, j, h₁, h₂⟩; exact ⟨hne.symm, j, h₂, h₁⟩⟩
  loopless := ⟨by intro _ h; exact h.1 rfl⟩

/-- Definitional expansion of adjacency in `secondaryGraph`. -/
theorem secondaryGraph_def (M : Matrix ι κ ℝ) (i₁ i₂ : ι) :
    (secondaryGraph M).Adj i₁ i₂ = (i₁ ≠ i₂ ∧ ∃ j : κ, M i₁ j ≠ 0 ∧ M i₂ j ≠ 0) := rfl

@[simp, grind =]
theorem secondaryGraph_adj {M : Matrix ι κ ℝ} {i₁ i₂ : ι} :
    (secondaryGraph M).Adj i₁ i₂ ↔ i₁ ≠ i₂ ∧ ∃ j : κ, M i₁ j ≠ 0 ∧ M i₂ j ≠ 0 := Iff.rfl

/-- Distinct rows `i₁ ≠ i₂` are adjacent in `secondaryGraph M` if and only if they are joined by a
walk of length `2` in `primaryBipartiteGraph M`. -/
theorem secondaryGraph_adj_iff_exists_walk_length_two {M : Matrix ι κ ℝ} {i₁ i₂ : ι} :
    (secondaryGraph M).Adj i₁ i₂ ↔
      i₁ ≠ i₂ ∧ ∃ p : (primaryBipartiteGraph M).Walk (.inl i₁) (.inl i₂), p.length = 2 := by
  rw [secondaryGraph_adj]
  refine and_congr_right fun _ ↦ ⟨fun ⟨j, h₁, h₂⟩ ↦ ?_, ?_⟩
  · have hadj₁ : (primaryBipartiteGraph M).Adj (.inl i₁) (.inr j) := h₁
    have hadj₂ : (primaryBipartiteGraph M).Adj (.inr j) (.inl i₂) := h₂
    exact ⟨.cons hadj₁ (.cons hadj₂ .nil), rfl⟩
  · rintro ⟨p, hlen⟩
    cases p with
    | nil => simp at hlen
    | @cons _ v _ h₁ q =>
      cases q with
      | nil => simp at hlen
      | @cons _ _ _ h₂ r =>
        cases r with
        | nil =>
          cases v with
          | inl _ => exact h₁.elim
          | inr j => exact ⟨j, h₁, h₂⟩
        | cons _ _ => simp at hlen

/-- All row indices having a nonzero entry in a fixed column `j : κ` form a clique in
`secondaryGraph M`. -/
theorem isClique_secondaryGraph_of_col (M : Matrix ι κ ℝ) (j : κ) :
    (secondaryGraph M).IsClique {i : ι | M i j ≠ 0} :=
  fun _ hi₁ _ hi₂ hne ↦ ⟨hne, j, hi₁, hi₂⟩

/-- For an entrywise nonnegative matrix `M ≥ 0`, no cancellation occurs in `M * Mᵀ`, so
`matrixSparsityGraph (M * Mᵀ)` coincides with `secondaryGraph M`. -/
theorem matrixSparsityGraph_mul_transpose_eq_secondaryGraph_of_nonneg [Fintype κ]
    {M : Matrix ι κ ℝ} (hM : ∀ i j, 0 ≤ M i j) :
    matrixSparsityGraph (M * Mᵀ) = secondaryGraph M := by
  have hSymm : (M * Mᵀ).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  ext i₁ i₂
  rw [matrixSparsityGraph_adj_of_isSymm hSymm, secondaryGraph_adj]
  refine and_congr_right fun _ ↦ ?_
  rw [Matrix.mul_apply, ne_eq,
    Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ by
      rw [Matrix.transpose_apply]; exact mul_nonneg (hM i₁ j) (hM i₂ j)]
  push Not
  simp [Matrix.transpose_apply]

/-- When `primaryBipartiteGraph M` is acyclic, any two distinct rows share at most one common
nonzero column, so `matrixSparsityGraph (M * Mᵀ) = secondaryGraph M` holds even without sign
restrictions on `M`. -/
theorem matrixSparsityGraph_mul_transpose_eq_secondaryGraph_of_isAcyclic [Fintype κ]
    {M : Matrix ι κ ℝ} (hAc : (primaryBipartiteGraph M).IsAcyclic) :
    matrixSparsityGraph (M * Mᵀ) = secondaryGraph M := by
  have hSymm : (M * Mᵀ).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  ext i₁ i₂
  rw [matrixSparsityGraph_adj_of_isSymm hSymm, secondaryGraph_adj]
  refine and_congr_right fun hne ↦ ⟨fun hsum ↦ ?_, fun ⟨j₀, hj₀₁, hj₀₂⟩ ↦ ?_⟩
  · rw [Matrix.mul_apply] at hsum
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
    rw [Matrix.transpose_apply, mul_ne_zero_iff] at hj
    exact ⟨j, hj.1, hj.2⟩
  · rw [Matrix.mul_apply, Finset.sum_eq_single j₀]
    · rw [Matrix.transpose_apply]; exact mul_ne_zero hj₀₁ hj₀₂
    · intro j _ hjj₀
      rw [Matrix.transpose_apply]
      by_contra hprod
      have hadj₀₁ : (primaryBipartiteGraph M).Adj (.inl i₁) (.inr j₀) := hj₀₁
      have hadj₀₂ : (primaryBipartiteGraph M).Adj (.inr j₀) (.inl i₂) := hj₀₂
      have hadj₁₁ : (primaryBipartiteGraph M).Adj (.inl i₁) (.inr j) := left_ne_zero_of_mul hprod
      have hadj₁₂ : (primaryBipartiteGraph M).Adj (.inr j) (.inl i₂) := right_ne_zero_of_mul hprod
      let p₀ : (primaryBipartiteGraph M).Walk (.inl i₁) (.inl i₂) :=
        .cons hadj₀₁ (.cons hadj₀₂ .nil)
      let p₁ : (primaryBipartiteGraph M).Walk (.inl i₁) (.inl i₂) :=
        .cons hadj₁₁ (.cons hadj₁₂ .nil)
      have hp₀ : p₀.IsPath := by rw [SimpleGraph.Walk.isPath_def]; simp [p₀, hne]
      have hp₁ : p₁.IsPath := by rw [SimpleGraph.Walk.isPath_def]; simp [p₁, hne]
      have heq : p₀ = p₁ :=
        Subtype.mk.inj ((hAc.subsingleton_path (.inl i₁) (.inl i₂)).elim ⟨p₀, hp₀⟩ ⟨p₁, hp₁⟩)
      exact hjj₀ (Sum.inr.inj (congrArg SimpleGraph.Walk.snd heq)).symm
    · simp

end BipartiteAndSecondary

/-! ### 4. Bipartite Eight-Cycle Chord Theorem and Signed-Matrix Counterexample -/

section EightCycleAndCounterexample

private lemma fin_add_one_val {k : ℕ} [NeZero k] (hk : 2 ≤ k) (x : Fin k) :
    (x + 1).val = (x.val + 1) % k := by
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < k)]

private lemma fin_mod_add_ne_self {k d : ℕ} (hd1 : 0 < d) (hd2 : d < k) (x : Fin k) :
    (x.val + d) % k ≠ x.val := by
  have := x.isLt
  by_cases hlt : x.val + d < k
  · rw [Nat.mod_eq_of_lt hlt]; omega
  · rw [show x.val + d = k + (x.val + d - k) by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)]; omega

private lemma fin_add_two_ne_self {k : ℕ} [NeZero k] (hk : 3 ≤ k) (x : Fin k) :
    (x + 1) + 1 ≠ x := by
  intro h
  have hval := congrArg Fin.val h
  rw [fin_add_one_val (by omega), fin_add_one_val (by omega), Nat.mod_add_mod] at hval
  exact fin_mod_add_ne_self (d := 2) (by omega) (by omega) x hval

private lemma fin_add_three_ne_self {k : ℕ} [NeZero k] (hk : 4 ≤ k) (x : Fin k) :
    ((x + 1) + 1) + 1 ≠ x := by
  intro h
  have hval := congrArg Fin.val h
  rw [fin_add_one_val (by omega), fin_add_one_val (by omega), fin_add_one_val (by omega),
    Nat.mod_add_mod, Nat.add_assoc ((x.val + 1) % k), Nat.mod_add_mod] at hval
  exact fin_mod_add_ne_self (d := 3) (by omega) (by omega) x
    (by simpa [Nat.add_assoc] using hval)

private lemma cycleGraph_cycle_mem_edges_add_one (n : ℕ) (x : Fin (n + 3)) :
    s(x, x + 1) ∈ (SimpleGraph.cycleGraph.cycle n).edges := by
  rw [SimpleGraph.Walk.mk_mem_edges_iff_exists]
  have hget (r : ℕ) (hr : r ≤ n + 3) :
      ((SimpleGraph.cycleGraph.cycle n).getVert r).val = (n + 3 - r) % (n + 3) := by
    rw [SimpleGraph.cycleGraph.getVert_cycle hr]
  have h1 : (1 : Fin (n + 3)).val = 1 := by simp
  by_cases hxlast : x.val = n + 2
  · refine ⟨0, by simp, Sym2.eq_iff.2 (.inr ⟨?_, ?_⟩)⟩ <;> apply Fin.ext
    · rw [hget 0 (by omega), Fin.val_add, hxlast, h1, show n + 2 + 1 = n + 3 by omega]; rfl
    · rw [hget 1 (by omega), hxlast, show n + 3 - 1 = n + 2 by omega, Nat.mod_eq_of_lt (by omega)]
  · refine ⟨n + 2 - x.val, by simp; omega, Sym2.eq_iff.2 (.inr ⟨?_, ?_⟩)⟩ <;> apply Fin.ext
    · rw [hget _ (by omega), Fin.val_add, h1, show n + 3 - (n + 2 - x.val) = x.val + 1 by omega]
    · rw [hget _ (by omega), show n + 3 - (n + 2 - x.val + 1) = x.val by omega,
        Nat.mod_eq_of_lt x.isLt]

private lemma isChordless_map_cycleGraph_cycle {V : Type*} {G : SimpleGraph V} (n : ℕ)
    (F : SimpleGraph.cycleGraph (n + 3) ↪g G) :
    ((SimpleGraph.cycleGraph.cycle n).map F.toHom).IsChordless := by
  rw [SimpleGraph.Walk.isChordless_iff_forall_mem_edges]
  intro a b ha hb hadj
  rw [SimpleGraph.Walk.support_map, List.mem_map] at ha hb
  obtain ⟨x, _, rfl⟩ := ha; obtain ⟨y, _, rfl⟩ := hb
  rw [SimpleGraph.Walk.edges_map, List.mem_map]
  refine ⟨s(x, y), ?_, rfl⟩
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj (F.map_adj_iff.mp hadj) with rfl | rfl
  · exact cycleGraph_cycle_mem_edges_add_one n x
  · rw [Sym2.eq_swap]; exact cycleGraph_cycle_mem_edges_add_one n y

/-- **Secondary-Graph Chordality Theorem**: for any matrix `M : Matrix ι κ ℝ`, if no simple cycle
of length at least `8` in `primaryBipartiteGraph M` is chordless, then `secondaryGraph M` is
chordal. -/
theorem isChordal_secondaryGraph_of_eight_cycle_chord {ι κ : Type*} (M : Matrix ι κ ℝ)
    (hPG : ∀ ⦃u : ι ⊕ κ⦄ ⦃c : (primaryBipartiteGraph M).Walk u u⦄,
      c.IsCycle → 8 ≤ c.length → ¬ c.IsChordless) :
    (secondaryGraph M).IsChordal := by
  rw [SimpleGraph.isChordal_iff_forall_isEmpty_cycleGraph_embedding]
  intro k hk; refine ⟨fun f ↦ ?_⟩
  have : NeZero k := ⟨by omega⟩
  have : NeZero (2 * k) := ⟨by omega⟩
  have hex (r : Fin k) : ∃ j : κ, M (f r) j ≠ 0 ∧ M (f (r + 1)) j ≠ 0 :=
    (secondaryGraph_adj.mp (f.map_adj_iff.mpr (TauCeti.cycleGraph_adj_add_one (by omega) r))).2
  choose g hg_curr hg_next using hex
  have hadj_iff (a b : Fin k) : M (f a) (g b) ≠ 0 ↔ (a = b ∨ a = b + 1) := by
    refine ⟨fun hM ↦ ?_, fun h ↦ h.elim (fun ha ↦ ha ▸ hg_curr b) (fun ha ↦ ha ▸ hg_next b)⟩
    by_contra! hne
    obtain ⟨hab, hab1⟩ := hne
    have hcg1 : (SimpleGraph.cycleGraph k).Adj a b :=
      f.map_adj_iff.mp (secondaryGraph_adj.mpr ⟨f.injective.ne hab, g b, hM, hg_curr b⟩)
    have hb_eq : b = a + 1 :=
      (TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hcg1).resolve_right hab1
    have hcg2 : (SimpleGraph.cycleGraph k).Adj a (b + 1) :=
      f.map_adj_iff.mp (secondaryGraph_adj.mpr ⟨f.injective.ne hab1, g b, hM, hg_next b⟩)
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hcg2 with h1 | h2
    · exact hab (add_right_cancel h1).symm
    · rw [hb_eq] at h2; exact fin_add_three_ne_self hk a h2.symm
  have hg_inj : Function.Injective g := by
    intro b₁ b₂ hgb
    rcases (hadj_iff b₁ b₂).mp (hgb ▸ hg_curr b₁) with h | hb₁
    · exact h
    · rcases (hadj_iff (b₁ + 1) b₂).mp (hgb ▸ hg_next b₁) with hb₂ | h11
      · exact (fin_add_two_ne_self (by omega) b₂ (hb₁ ▸ hb₂)).elim
      · exact add_right_cancel h11
  let half (t : Fin (2 * k)) : Fin k := ⟨t.val / 2, by omega⟩
  let F_fun (t : Fin (2 * k)) : ι ⊕ κ :=
    if t.val % 2 = 0 then .inl (f (half t)) else .inr (g (half t))
  have hEven_odd {u v : Fin (2 * k)} (hu : u.val % 2 = 0) (hv : v.val % 2 ≠ 0) :
      (primaryBipartiteGraph M).Adj (F_fun u) (F_fun v) ↔
        (SimpleGraph.cycleGraph (2 * k)).Adj u v := by
    have hu_eq : u.val = 2 * (half u).val := by simp [half]; omega
    have hv_eq : v.val = 2 * (half v).val + 1 := by simp [half]; omega
    have hu_succ : (u + 1).val = 2 * (half u).val + 1 := by
      rw [fin_add_one_val (by omega), hu_eq, Nat.mod_eq_of_lt (by have := (half u).isLt; omega)]
    have hv_succ : (v + 1).val = 2 * (half v + 1).val := by
      rw [fin_add_one_val (by omega), fin_add_one_val (by omega), hv_eq]
      have := (half v).isLt
      by_cases hlast : (half v).val + 1 < k
      · rw [Nat.mod_eq_of_lt hlast, Nat.mod_eq_of_lt (by omega)]; omega
      · rw [show (half v).val + 1 = k by omega, Nat.mod_self,
          show 2 * (half v).val + 1 + 1 = 2 * k by omega, Nat.mod_self, mul_zero]
    have hlhs : (primaryBipartiteGraph M).Adj (F_fun u) (F_fun v) ↔
        (half u = half v ∨ half u = half v + 1) := by simp [F_fun, hu, hv, hadj_iff]
    have hrhs : (SimpleGraph.cycleGraph (2 * k)).Adj u v ↔ (v = u + 1 ∨ u = v + 1) :=
      ⟨TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj,
        fun h ↦ h.elim (fun hv' ↦ hv' ▸ TauCeti.cycleGraph_adj_add_one (by omega) u)
          (fun hu' ↦ (hu' ▸ TauCeti.cycleGraph_adj_add_one (by omega) v).symm)⟩
    rw [hlhs, hrhs]
    refine or_congr ?_ ?_
    · refine ⟨fun h ↦ Fin.ext (by rw [hv_eq, hu_succ, h]), fun h ↦ Fin.ext ?_⟩
      have hval := congrArg Fin.val h; rw [hv_eq, hu_succ] at hval; omega
    · refine ⟨fun h ↦ Fin.ext (by rw [hu_eq, hv_succ, h]), fun h ↦ Fin.ext ?_⟩
      have hval := congrArg Fin.val h; rw [hu_eq, hv_succ] at hval; omega
  have hParity_flip (x : Fin (2 * k)) : (x + 1).val % 2 ≠ x.val % 2 := by
    rw [fin_add_one_val (by omega)]
    have := x.isLt
    by_cases hlt : x.val + 1 < 2 * k
    · rw [Nat.mod_eq_of_lt hlt]; omega
    · rw [show x.val + 1 = 2 * k by omega, Nat.mod_self]; omega
  let F : SimpleGraph.cycleGraph (2 * k) ↪g primaryBipartiteGraph M :=
    { toFun := F_fun
      inj' := by
        intro t₁ t₂ hF
        dsimp only [F_fun] at hF
        by_cases h1 : t₁.val % 2 = 0 <;> by_cases h2 : t₂.val % 2 = 0 <;>
          simp only [h1, h2, ↓reduceIte, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq] at hF
        · have hh : (half t₁).val = (half t₂).val := congrArg Fin.val (f.injective hF)
          simp only [half] at hh; exact Fin.ext (by omega)
        · have hh : (half t₁).val = (half t₂).val := congrArg Fin.val (hg_inj hF)
          simp only [half] at hh; exact Fin.ext (by omega)
      map_rel_iff' := by
        intro u v
        change (primaryBipartiteGraph M).Adj (F_fun u) (F_fun v) ↔
          (SimpleGraph.cycleGraph (2 * k)).Adj u v
        by_cases hu : u.val % 2 = 0 <;> by_cases hv : v.val % 2 = 0
        · refine ⟨fun h ↦ ?_, fun hcg ↦ ?_⟩
          · simp only [F_fun, hu, hv, ↓reduceIte, primaryBipartiteGraph_not_adj_inl_inl] at h
          · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hcg with rfl | rfl
            · exact (hParity_flip u (hv.trans hu.symm)).elim
            · exact (hParity_flip v (hu.trans hv.symm)).elim
        · exact hEven_odd hu hv
        · rw [SimpleGraph.adj_comm, SimpleGraph.adj_comm (SimpleGraph.cycleGraph (2 * k))]
          exact hEven_odd hv hu
        · refine ⟨fun h ↦ ?_, fun hcg ↦ ?_⟩
          · simp only [F_fun, hu, hv, ↓reduceIte, primaryBipartiteGraph_not_adj_inr_inr] at h
          · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hcg with rfl | rfl
            · exact (hParity_flip u (by omega)).elim
            · exact (hParity_flip v (by omega)).elim }
  obtain ⟨m, hm⟩ : ∃ m, 2 * k = m + 3 := ⟨2 * k - 3, by omega⟩
  let F' : SimpleGraph.cycleGraph (m + 3) ↪g primaryBipartiteGraph M := hm ▸ F
  let c := (SimpleGraph.cycleGraph.cycle m).map F'.toHom
  have hc : c.IsCycle := SimpleGraph.cycleGraph.isCycle_cycle.map F'.injective
  have hlen : 8 ≤ c.length := by
    simp only [c, SimpleGraph.Walk.length_map, SimpleGraph.cycleGraph.length_cycle]; omega
  exact hPG hc hlen (isChordless_map_cycleGraph_cycle m F')

/-- Existential-chord formulation of `isChordal_secondaryGraph_of_eight_cycle_chord`: if every
simple cycle of length at least `8` in `primaryBipartiteGraph M` possesses a chord, then
`secondaryGraph M` is chordal. -/
theorem isChordal_secondaryGraph_of_exists_isChord {ι κ : Type*} (M : Matrix ι κ ℝ)
    (hPG : ∀ ⦃u : ι ⊕ κ⦄ ⦃c : (primaryBipartiteGraph M).Walk u u⦄,
      c.IsCycle → 8 ≤ c.length → ∃ e, c.IsChord e) :
    (secondaryGraph M).IsChordal :=
  isChordal_secondaryGraph_of_eight_cycle_chord M fun _ _ hc hlen hcl ↦
    let ⟨_, he⟩ := hPG hc hlen; hcl he

/-- **Bipartite Gram Chordality Theorem (`M * Mᵀ`, chord-existence form)**: for any entrywise
nonnegative matrix `M : Matrix ι κ ℝ` on a finite column index type `κ`, if every simple cycle of
length at least `8` in `primaryBipartiteGraph M` has a chord, then `M * Mᵀ` has chordal sparsity
pattern. -/
theorem hasChordalSparsity_mul_transpose_of_nonneg {ι κ : Type*} [Fintype κ]
    {M : Matrix ι κ ℝ} (hM : ∀ i j, 0 ≤ M i j)
    (hPG : ∀ ⦃u : ι ⊕ κ⦄ ⦃c : (primaryBipartiteGraph M).Walk u u⦄,
      c.IsCycle → 8 ≤ c.length → ∃ e, c.IsChord e) :
    HasChordalSparsity (M * Mᵀ) := by
  rw [hasChordalSparsity_iff, matrixSparsityGraph_mul_transpose_eq_secondaryGraph_of_nonneg hM]
  exact isChordal_secondaryGraph_of_exists_isChord M hPG

/-- **Bipartite Gram Chordality Theorem (`M * Mᵀ`, `¬ IsChordless` form)**: for any entrywise
nonnegative matrix `M : Matrix ι κ ℝ` on a finite column index type `κ`, if no simple cycle of
length at least `8` in `primaryBipartiteGraph M` is chordless, then `M * Mᵀ` has chordal sparsity
pattern. -/
theorem hasChordalSparsity_mul_transpose_of_nonneg_not_isChordless {ι κ : Type*} [Fintype κ]
    {M : Matrix ι κ ℝ} (hM : ∀ i j, 0 ≤ M i j)
    (hPG : ∀ ⦃u : ι ⊕ κ⦄ ⦃c : (primaryBipartiteGraph M).Walk u u⦄,
      c.IsCycle → 8 ≤ c.length → ¬ c.IsChordless) :
    HasChordalSparsity (M * Mᵀ) := by
  rw [hasChordalSparsity_iff, matrixSparsityGraph_mul_transpose_eq_secondaryGraph_of_nonneg hM]
  exact isChordal_secondaryGraph_of_eight_cycle_chord M hPG

private lemma isChordless_map_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {u v : V} {p : G.Walk u v} (hp : p.IsChordless) :
    (p.map e.toHom).IsChordless := by
  rw [SimpleGraph.Walk.isChordless_iff_forall_mem_edges]
  intro a b ha hb hadj
  rw [SimpleGraph.Walk.support_map, List.mem_map] at ha hb
  obtain ⟨x, hx, rfl⟩ := ha; obtain ⟨y, hy, rfl⟩ := hb
  rw [SimpleGraph.Walk.edges_map, List.mem_map]
  exact ⟨s(x, y), hp.mem_edges hx hy (e.map_adj_iff.mp hadj), rfl⟩

/-- **Bipartite Gram Chordality Theorem (`Mᵀ * M`, `¬ IsChordless` form)**: for any entrywise
nonnegative matrix `M : Matrix ι κ ℝ` on a finite row index type `ι`, if no simple cycle of length
at least `8` in `primaryBipartiteGraph M` is chordless, then `Mᵀ * M` has chordal sparsity
pattern. -/
theorem hasChordalSparsity_transpose_mul_of_nonneg_not_isChordless {ι κ : Type*} [Fintype ι]
    {M : Matrix ι κ ℝ} (hM : ∀ i j, 0 ≤ M i j)
    (hPG : ∀ ⦃u : ι ⊕ κ⦄ ⦃c : (primaryBipartiteGraph M).Walk u u⦄,
      c.IsCycle → 8 ≤ c.length → ¬ c.IsChordless) :
    HasChordalSparsity (Mᵀ * M) := by
  have hMT : ∀ j i, 0 ≤ Mᵀ j i := fun j i ↦ hM i j
  let iso := primaryBipartiteGraph_transpose_iso M
  have hPGT : ∀ ⦃w : κ ⊕ ι⦄ ⦃c : (primaryBipartiteGraph Mᵀ).Walk w w⦄,
      c.IsCycle → 8 ≤ c.length → ¬ c.IsChordless :=
    fun _ c hc hlen hcl ↦ hPG (hc.map iso.injective) (by simpa using hlen)
      (isChordless_map_iso iso hcl)
  simpa using hasChordalSparsity_mul_transpose_of_nonneg_not_isChordless hMT hPGT

/-- **Bipartite Gram Chordality Theorem (`Mᵀ * M`, chord-existence form)**: for any entrywise
nonnegative matrix `M : Matrix ι κ ℝ` on a finite row index type `ι`, if every simple cycle of
length at least `8` in `primaryBipartiteGraph M` has a chord, then `Mᵀ * M` has chordal sparsity
pattern. -/
theorem hasChordalSparsity_transpose_mul_of_nonneg {ι κ : Type*} [Fintype ι]
    {M : Matrix ι κ ℝ} (hM : ∀ i j, 0 ≤ M i j)
    (hPG : ∀ ⦃u : ι ⊕ κ⦄ ⦃c : (primaryBipartiteGraph M).Walk u u⦄,
      c.IsCycle → 8 ≤ c.length → ∃ e, c.IsChord e) :
    HasChordalSparsity (Mᵀ * M) :=
  hasChordalSparsity_transpose_mul_of_nonneg_not_isChordless hM fun _ _ hc hlen hcl ↦
    let ⟨_, he⟩ := hPG hc hlen; hcl he

/-- **Acyclic Bipartite Gram Chordality (`M * Mᵀ`)**: for any (possibly signed) matrix
`M : Matrix ι κ ℝ` on a finite column index type `κ`, if `primaryBipartiteGraph M` is acyclic,
then `M * Mᵀ` has chordal sparsity pattern. -/
theorem hasChordalSparsity_mul_transpose_of_isAcyclic {ι κ : Type*} [Fintype κ]
    {M : Matrix ι κ ℝ} (hAc : (primaryBipartiteGraph M).IsAcyclic) :
    HasChordalSparsity (M * Mᵀ) := by
  rw [hasChordalSparsity_iff, matrixSparsityGraph_mul_transpose_eq_secondaryGraph_of_isAcyclic hAc]
  exact isChordal_secondaryGraph_of_eight_cycle_chord M fun _ _ hc _ _ ↦ hAc _ hc

/-- **Acyclic Bipartite Gram Chordality (`Mᵀ * M`)**: for any (possibly signed) matrix
`M : Matrix ι κ ℝ` on a finite row index type `ι`, if `primaryBipartiteGraph M` is acyclic,
then `Mᵀ * M` has chordal sparsity pattern. -/
theorem hasChordalSparsity_transpose_mul_of_isAcyclic {ι κ : Type*} [Fintype ι]
    {M : Matrix ι κ ℝ} (hAc : (primaryBipartiteGraph M).IsAcyclic) :
    HasChordalSparsity (Mᵀ * M) := by
  have hAcT : (primaryBipartiteGraph Mᵀ).IsAcyclic :=
    (primaryBipartiteGraph_transpose_iso M).isAcyclic_iff.mpr hAc
  simpa using hasChordalSparsity_mul_transpose_of_isAcyclic hAcT

/-! #### Signed-Matrix Counterexample to Unrepaired Bipartite Gram Chordality -/

private lemma getVert_isLeft_iff_even_of_walk {ι κ : Type*} {M : Matrix ι κ ℝ} :
    ∀ {u v : ι ⊕ κ} (p : (primaryBipartiteGraph M).Walk u v) (r : ℕ),
      r ≤ p.length → ((p.getVert r).isLeft = true ↔ (u.isLeft = true ↔ r % 2 = 0))
  | _, _, .nil, r, hr => by
    obtain rfl : r = 0 := by simpa using hr
    simp
  | _, _, @SimpleGraph.Walk.cons _ _ _ _ _ _ _, 0, _ => by simp
  | u, _, @SimpleGraph.Walk.cons _ _ _ w _ hadj q, r + 1, hr => by
    simp only [SimpleGraph.Walk.length_cons] at hr
    rw [SimpleGraph.Walk.getVert_cons_succ,
      getVert_isLeft_iff_even_of_walk q r (Nat.le_of_succ_le_succ hr)]
    cases u <;> cases w <;> simp_all <;> omega

private lemma length_le_two_mul_card_right_of_isCycle_primaryBipartiteGraph {ι κ : Type*}
    [Fintype κ] {M : Matrix ι κ ℝ} {u : ι ⊕ κ} {c : (primaryBipartiteGraph M).Walk u u}
    (hc : c.IsCycle) : c.length ≤ 2 * Fintype.card κ := by
  have heven : c.length % 2 = 0 := by
    have h := getVert_isLeft_iff_even_of_walk c c.length le_rfl
    rw [SimpleGraph.Walk.getVert_length] at h
    by_cases hu : u.isLeft = true <;> simp [hu] at h <;> omega
  set m : ℕ := c.length / 2
  let idx (t : Fin m) : ℕ := if u.isLeft = true then 2 * t.val + 1 else 2 * t.val
  have hidx_lt (t : Fin m) : idx t < c.length := by
    have := t.isLt
    by_cases hu : u.isLeft = true <;> simp [idx, hu] <;> omega
  have hidx_right (t : Fin m) : ∃ j : κ, c.getVert (idx t) = .inr j := by
    have hpar := getVert_isLeft_iff_even_of_walk c (idx t) (hidx_lt t).le
    have hnot : (c.getVert (idx t)).isLeft = false := Bool.eq_false_iff.mpr fun h ↦ by
      by_cases hu : u.isLeft = true
      · have hodd : ¬ (idx t % 2 = 0) := by simp [idx, hu]
        exact hodd ((hpar.mp h).mp hu)
      · have hev : idx t % 2 = 0 := by simp [idx, hu]
        exact hu ((hpar.mp h).mpr hev)
    cases hv : c.getVert (idx t) with
    | inl _ => rw [hv] at hnot; simp at hnot
    | inr j => exact ⟨j, rfl⟩
  choose g hg using hidx_right
  have hg_inj : Function.Injective g := by
    intro t₁ t₂ hgt
    have hv : c.getVert (idx t₁) = c.getVert (idx t₂) := by rw [hg t₁, hg t₂, hgt]
    have hi : idx t₁ = idx t₂ :=
      hc.getVert_injOn' (Set.mem_Iic.mpr (by have := hidx_lt t₁; omega))
        (Set.mem_Iic.mpr (by have := hidx_lt t₂; omega)) hv
    apply Fin.ext
    by_cases hu : u.isLeft = true
    · have hi' : 2 * t₁.val + 1 = 2 * t₂.val + 1 := by simpa [idx, hu] using hi
      omega
    · simpa [idx, hu] using hi
  have hm_le : m ≤ Fintype.card κ := Fintype.card_fin m ▸ Fintype.card_le_of_injective g hg_inj
  omega

/-- Explicit `4 × 2` signed real matrix with rows `(1, 1)`, `(1, 2)`, `(1, -1)`, and `(2, -1)`,
exhibiting inner-product cancellation in `M * Mᵀ` at entries `(0, 2)` and `(1, 3)`. -/
def signedCounterexampleMatrix : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 1
    | 0, _ => 1
    | 1, 0 => 1
    | 1, _ => 2
    | 2, 0 => 1
    | 2, _ => -1
    | _, 0 => 2
    | _, _ => -1

/-- Definitional expansion of `signedCounterexampleMatrix`. -/
theorem signedCounterexampleMatrix_def (i : Fin 4) (j : Fin 2) :
    signedCounterexampleMatrix i j =
      match i.val, j.val with
      | 0, 0 => 1
      | 0, _ => 1
      | 1, 0 => 1
      | 1, _ => 2
      | 2, 0 => 1
      | 2, _ => -1
      | _, 0 => 2
      | _, _ => -1 := rfl

/-- Every entry of `signedCounterexampleMatrix` is nonzero, so its primary bipartite graph is the
complete bipartite graph `K_{4, 2}`. -/
theorem signedCounterexampleMatrix_apply_ne_zero (i : Fin 4) (j : Fin 2) :
    signedCounterexampleMatrix i j ≠ 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [signedCounterexampleMatrix_def]

/-- Every simple cycle in `primaryBipartiteGraph signedCounterexampleMatrix` has length at most
`4`. -/
theorem signedCounterexampleMatrix_cycle_length_le_four {u : Fin 4 ⊕ Fin 2}
    {c : (primaryBipartiteGraph signedCounterexampleMatrix).Walk u u} (hc : c.IsCycle) :
    c.length ≤ 4 := by
  simpa using length_le_two_mul_card_right_of_isCycle_primaryBipartiteGraph hc

/-- Because `primaryBipartiteGraph signedCounterexampleMatrix` contains no simple cycles of length
at least `8`, the eight-cycle chord condition holds vacuously. -/
theorem signedCounterexampleMatrix_eight_cycle_has_chord {u : Fin 4 ⊕ Fin 2}
    {c : (primaryBipartiteGraph signedCounterexampleMatrix).Walk u u} (hc : c.IsCycle)
    (hlen : 8 ≤ c.length) : ∃ e, c.IsChord e := by
  have := signedCounterexampleMatrix_cycle_length_le_four hc
  omega

/-- Exact orthogonal cancellation at `(0, 2)` and `(1, 3)` makes
`matrixSparsityGraph (signedCounterexampleMatrix * signedCounterexampleMatrixᵀ)` isomorphic to
`cycleGraph 4`, so `signedCounterexampleMatrix * signedCounterexampleMatrixᵀ` does not have
chordal sparsity pattern. -/
theorem not_hasChordalSparsity_signedCounterexampleMatrix_mul_transpose :
    ¬ HasChordalSparsity (signedCounterexampleMatrix * signedCounterexampleMatrixᵀ) := by
  rw [hasChordalSparsity_iff, SimpleGraph.isChordal_iff_forall_isEmpty_cycleGraph_embedding]
  push Not
  refine ⟨4, le_rfl, ⟨⟨Equiv.refl (Fin 4), ?_⟩⟩⟩
  intro i j
  change (matrixSparsityGraph (signedCounterexampleMatrix * signedCounterexampleMatrixᵀ)).Adj i j ↔
    (SimpleGraph.cycleGraph 4).Adj i j
  have hSymm : (signedCounterexampleMatrix * signedCounterexampleMatrixᵀ).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [matrixSparsityGraph_adj_of_isSymm hSymm]
  have hcg (a b : Fin 4) :
      (SimpleGraph.cycleGraph 4).Adj a b ↔ (b = a + 1 ∨ a = b + 1) :=
    ⟨TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj,
      fun h ↦ h.elim (fun hb ↦ hb ▸ TauCeti.cycleGraph_adj_add_one (by omega) a)
        (fun ha ↦ (ha ▸ TauCeti.cycleGraph_adj_add_one (by omega) b).symm)⟩
  rw [hcg]
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, signedCounterexampleMatrix_def]

/-- Combined counterexample showing that without entrywise nonnegativity (or acyclicity), the
bipartite eight-cycle chord hypothesis does not imply `HasChordalSparsity (M * Mᵀ)`. -/
theorem signedCounterexample_eight_cycle_chord_not_hasChordalSparsity :
    (∀ i j, signedCounterexampleMatrix i j ≠ 0) ∧
    (∀ ⦃u : Fin 4 ⊕ Fin 2⦄
      ⦃c : (primaryBipartiteGraph signedCounterexampleMatrix).Walk u u⦄,
      c.IsCycle → 8 ≤ c.length → ∃ e, c.IsChord e) ∧
    ¬ HasChordalSparsity (signedCounterexampleMatrix * signedCounterexampleMatrixᵀ) :=
  ⟨signedCounterexampleMatrix_apply_ne_zero,
    fun _ _ hc hlen ↦ signedCounterexampleMatrix_eight_cycle_has_chord hc hlen,
    not_hasChordalSparsity_signedCounterexampleMatrix_mul_transpose⟩

/-- Entrywise absolute-value companion `|signedCounterexampleMatrix|` on `Fin 4 × Fin 2`: shares
the same non-acyclic `K_{4, 2}` primary bipartite graph as `signedCounterexampleMatrix`, satisfies
all hypotheses of `hasChordalSparsity_mul_transpose_of_nonneg`, and yields chordal sparsity for
both Gram products. -/
def absSignedCounterexampleMatrix : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ |signedCounterexampleMatrix i j|

/-- Definitional expansion of `absSignedCounterexampleMatrix`. -/
theorem absSignedCounterexampleMatrix_def :
    absSignedCounterexampleMatrix = Matrix.of fun i j ↦ |signedCounterexampleMatrix i j| := rfl

@[simp, grind =]
theorem absSignedCounterexampleMatrix_apply (i : Fin 4) (j : Fin 2) :
    absSignedCounterexampleMatrix i j = |signedCounterexampleMatrix i j| := rfl

/-- Non-acyclic intended-domain witness for `hasChordalSparsity_mul_transpose_of_nonneg`:
`absSignedCounterexampleMatrix` is entrywise nonnegative, has the same non-acyclic primary
bipartite graph as `signedCounterexampleMatrix`, satisfies the eight-cycle chord condition, and
has chordal sparsity for `M * Mᵀ` and `Mᵀ * M`. -/
theorem absSignedCounterexample_nonneg_not_isAcyclic_hasChordalSparsity :
    (∀ i j, 0 ≤ absSignedCounterexampleMatrix i j) ∧
    primaryBipartiteGraph absSignedCounterexampleMatrix =
      primaryBipartiteGraph signedCounterexampleMatrix ∧
    ¬ (primaryBipartiteGraph absSignedCounterexampleMatrix).IsAcyclic ∧
    HasChordalSparsity (absSignedCounterexampleMatrix * absSignedCounterexampleMatrixᵀ) ∧
    HasChordalSparsity (absSignedCounterexampleMatrixᵀ * absSignedCounterexampleMatrix) := by
  have hNonneg : ∀ i j, 0 ≤ absSignedCounterexampleMatrix i j := fun i j ↦ abs_nonneg _
  have hSupp : absSignedCounterexampleMatrix.supportPattern =
      signedCounterexampleMatrix.supportPattern := by
    ext ⟨i, j⟩
    simp [Matrix.mem_supportPattern_iff]
  have hPG_eq : primaryBipartiteGraph absSignedCounterexampleMatrix =
      primaryBipartiteGraph signedCounterexampleMatrix :=
    primaryBipartiteGraph_congr_supportPattern hSupp
  have hNotAc : ¬ (primaryBipartiteGraph absSignedCounterexampleMatrix).IsAcyclic := by
    intro hAc
    have hle := nnz_le_of_isAcyclic_primaryBipartiteGraph hAc
    have hUniv : absSignedCounterexampleMatrix.supportPattern = Set.univ := by
      rw [hSupp]
      ext ⟨i, j⟩
      simp [Matrix.mem_supportPattern_iff, signedCounterexampleMatrix_apply_ne_zero i j]
    rw [Matrix.nnz_def, hUniv, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod] at hle
    norm_num at hle
  have hChord : ∀ ⦃u : Fin 4 ⊕ Fin 2⦄
      ⦃c : (primaryBipartiteGraph absSignedCounterexampleMatrix).Walk u u⦄,
      c.IsCycle → 8 ≤ c.length → ∃ e, c.IsChord e := by
    intro u c hc hlen
    have := length_le_two_mul_card_right_of_isCycle_primaryBipartiteGraph hc
    simp only [Fintype.card_fin] at this
    omega
  exact ⟨hNonneg, hPG_eq, hNotAc,
    hasChordalSparsity_mul_transpose_of_nonneg hNonneg hChord,
    hasChordalSparsity_transpose_mul_of_nonneg hNonneg hChord⟩

end EightCycleAndCounterexample

end Papers.arxiv_2206_11009

end

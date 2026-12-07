module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lanhao Zhao, "Estimation of Strong
   Structural Controllable Subspace of Network: Equitable Partition Method", arXiv:2204.11483v2,
   https://arxiv.org/abs/2204.11483. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.KalmanObservability.Decomposition
public import Mathlib.Basic.Real.Basic

/-!
# Matrix-Weighted Networks, Partitions, and Controllable Subspaces

This module defines the foundational objects for equitable-partition estimation of strong
structural controllable subspaces of matrix-weighted multi-agent networks:

1. **Matrix-weighted graphs and Laplacians**: `MatrixWeightedGraph V d R` with $d \times d$
   edge weight blocks $\mathcal{A}_{ij}$, neighbor sets $N_i$, degree matrices
   $d_i = \sum_{j \in N_i} \mathcal{A}_{ij}$, block adjacency/degree matrices, and the block
   Laplacian $L = D - \mathcal{A}$.
2. **Graph partitions and characteristic matrices**: `GraphPartition V k` as a surjective
   cell-assignment map $\pi : V \to \mathrm{Fin}\,k$ and its block characteristic matrix
   $P(\pi) \in R^{(V \times \mathrm{Fin}\,d) \times (\mathrm{Fin}\,k \times \mathrm{Fin}\,d)}$,
   illustrated on the five-node two-cell example.
3. **Leader input matrices, controllable subspaces, and strong structural controllability**:
   the leader selection matrix $M$, the Kalman controllable subspace
   $\mathcal{W} = \langle L \mid M \rangle$ via `Matrix.controllabilitySubspace`, admissible
   weight families `WeightFamily`, and the strong structural controllable subspace
   $\mathcal{W}' = \bigcap_{w} \mathcal{W}_w$.
4. **Equitable partitions and quotient networks**: `IsEquitablePartition` (Definition 1), the
   quotient matrix-weighted graph `quotientGraph` (Definition 2), the quotient Laplacian $L_\pi$,
   and the literal diagonal-inclusive expression `paperQuotientLaplacianLiteral` from the source.

## Main declarations

- `MatrixWeightedGraph`, `MatrixWeightedGraph.neighbors`, `MatrixWeightedGraph.vertexDegree`,
  `MatrixWeightedGraph.adjBlockMatrix`, `MatrixWeightedGraph.degBlockMatrix`,
  `MatrixWeightedGraph.laplacianMatrix`.
- `GraphPartition`, `GraphPartition.charMatrix`, `GraphPartition.exampleFivePartition`,
  `GraphPartition.exampleFiveCharMatrix`.
- `leaderInputMatrix`, `controllableSubspace`, `WeightFamily`,
  `strongStructuralControllableSubspace`, `IsStronglyStructurallyControllable`.
- `IsEquitablePartition`, `quotientGraph`, `quotientLaplacian`,
  `paperQuotientLaplacianLiteral`.

## Source correspondence

Formalizes Section II, Section III, Definition 1, Definition 2, and Example 1 of Lanhao Zhao,
*Estimation of Strong Structural Controllable Subspace of Network: Equitable Partition Method*,
`arXiv:2204.11483v2` (`conference_101719.tex`, lines 56--157).

## Quotient Laplacian convention

In `conference_101719.tex` (line 154), the diagonal block of the
quotient Laplacian $L_\pi$ is written as $\sum_{v_j \in V(G/\pi)} d(V_i, V_j)$, which includes
the self-cell term $d(V_i, V_i)$. In `quotientLaplacian` we use the loopless quotient degree
$\sum_{j \neq i} d(V_i, V_j)$ matching the loopless Laplacian convention $d_i = \sum_{j \in N_i}
\mathcal{A}_{ij}$ (line 57), while preserving `paperQuotientLaplacianLiteral` for comparison.
-/

namespace Papers.arxiv_2204_11483

open Matrix Finset

public section

/-- A loopless matrix-weighted graph $G = (V, E, \mathcal{A})$ with $d \times d$ edge weight
blocks $\mathcal{A}_{ij} \in R^{d \times d}$ over a ring $R$. Edges correspond to nonzero weight
blocks $\mathcal{A}_{ij} \neq 0$, and diagonal blocks vanish ($\mathcal{A}_{ii} = 0$). -/
@[ext]
structure MatrixWeightedGraph (V : Type*) (d : ℕ) (R : Type*) [Zero R] where
  /-- Matrix weight block $\mathcal{A}_{ij} \in R^{d \times d}$ from vertex $i$ to vertex $j$. -/
  weight : V → V → Matrix (Fin d) (Fin d) R
  /-- Absence of self-loops ($\mathcal{A}_{ii} = 0$). -/
  weight_diag : ∀ i : V, weight i i = 0

attribute [nolint defsWithUnderscore] MatrixWeightedGraph.weight

namespace MatrixWeightedGraph

section Ring

variable {V : Type*} {d : ℕ} {R : Type*} [Ring R]

/-- A directed edge $(i, j)$ is present in $G$ iff its matrix weight block is nonzero. -/
@[expose, nolint defsWithUnderscore]
def HasEdge (G : MatrixWeightedGraph V d R) (i j : V) : Prop :=
  G.weight i j ≠ 0

theorem hasEdge_def (G : MatrixWeightedGraph V d R) (i j : V) :
    G.HasEdge i j = (G.weight i j ≠ 0) :=
  rfl

@[simp]
theorem hasEdge_iff (G : MatrixWeightedGraph V d R) (i j : V) :
    G.HasEdge i j ↔ G.weight i j ≠ 0 := by
  rw [G.hasEdge_def]

/-- The neighbor set $N_i = \{j \in V \mid \mathcal{A}_{ij} \neq 0\}$ of vertex $i$. -/
@[expose, nolint defsWithUnderscore]
def neighbors [Fintype V] [DecidableEq R] (G : MatrixWeightedGraph V d R) (i : V) :
    Finset V :=
  Finset.univ.filter fun j ↦ G.weight i j ≠ 0

theorem neighbors_def [Fintype V] [DecidableEq R] (G : MatrixWeightedGraph V d R) (i : V) :
    G.neighbors i = Finset.univ.filter fun j ↦ G.weight i j ≠ 0 :=
  rfl

@[simp]
theorem mem_neighbors_iff [Fintype V] [DecidableEq R] (G : MatrixWeightedGraph V d R) (i j : V) :
    j ∈ G.neighbors i ↔ G.weight i j ≠ 0 := by
  simp [G.neighbors_def]

/-- The matrix-weighted degree $d_i = \sum_{j \in N_i} \mathcal{A}_{ij}$ of vertex $i$. -/
@[expose, nolint defsWithUnderscore]
def vertexDegree [Fintype V] [DecidableEq R] (G : MatrixWeightedGraph V d R) (i : V) :
    Matrix (Fin d) (Fin d) R :=
  ∑ j ∈ G.neighbors i, G.weight i j

theorem vertexDegree_def [Fintype V] [DecidableEq R] (G : MatrixWeightedGraph V d R) (i : V) :
    G.vertexDegree i = ∑ j ∈ G.neighbors i, G.weight i j :=
  rfl

@[simp]
theorem vertexDegree_eq_sum [Fintype V] [DecidableEq R] (G : MatrixWeightedGraph V d R) (i : V) :
    G.vertexDegree i = ∑ j : V, G.weight i j := by
  rw [G.vertexDegree_def, G.neighbors_def]
  exact Finset.sum_filter_ne_zero _

/-- The aggregate weighted adjacency matrix $\mathcal{A} = [\mathcal{A}_{ij}] \in
R^{(V \times \mathrm{Fin}\,d) \times (V \times \mathrm{Fin}\,d)}$. -/
@[expose, nolint defsWithUnderscore]
def adjBlockMatrix (G : MatrixWeightedGraph V d R) :
    Matrix (V × Fin d) (V × Fin d) R :=
  Matrix.of fun p q ↦ G.weight p.1 q.1 p.2 q.2

theorem adjBlockMatrix_def (G : MatrixWeightedGraph V d R) :
    G.adjBlockMatrix = Matrix.of fun p q ↦ G.weight p.1 q.1 p.2 q.2 :=
  rfl

@[simp]
theorem adjBlockMatrix_apply (G : MatrixWeightedGraph V d R) (i j : V) (a b : Fin d) :
    G.adjBlockMatrix (i, a) (j, b) = G.weight i j a b :=
  rfl

/-- The block diagonal degree matrix $D = \mathrm{diag}(d_1, \dots, d_n)$. -/
@[expose, nolint defsWithUnderscore]
def degBlockMatrix [Fintype V] [DecidableEq V] [DecidableEq R]
    (G : MatrixWeightedGraph V d R) :
    Matrix (V × Fin d) (V × Fin d) R :=
  Matrix.of fun p q ↦ if p.1 = q.1 then G.vertexDegree p.1 p.2 q.2 else 0

theorem degBlockMatrix_def [Fintype V] [DecidableEq V] [DecidableEq R]
    (G : MatrixWeightedGraph V d R) :
    G.degBlockMatrix =
      Matrix.of fun p q ↦ if p.1 = q.1 then G.vertexDegree p.1 p.2 q.2 else 0 :=
  rfl

@[simp]
theorem degBlockMatrix_apply_same [Fintype V] [DecidableEq V] [DecidableEq R]
    (G : MatrixWeightedGraph V d R) (i : V) (a b : Fin d) :
    G.degBlockMatrix (i, a) (i, b) = G.vertexDegree i a b := by
  simp [G.degBlockMatrix_def]

@[simp]
theorem degBlockMatrix_apply_ne [Fintype V] [DecidableEq V] [DecidableEq R]
    (G : MatrixWeightedGraph V d R) {i j : V} (hij : i ≠ j) (a b : Fin d) :
    G.degBlockMatrix (i, a) (j, b) = 0 := by
  simp [G.degBlockMatrix_def, hij]

/-- The block Laplacian matrix $L = D - \mathcal{A}$ of the matrix-weighted graph $G$. -/
@[expose, nolint defsWithUnderscore]
def laplacianMatrix [Fintype V] [DecidableEq V] [DecidableEq R]
    (G : MatrixWeightedGraph V d R) :
    Matrix (V × Fin d) (V × Fin d) R :=
  G.degBlockMatrix - G.adjBlockMatrix

theorem laplacianMatrix_def [Fintype V] [DecidableEq V] [DecidableEq R]
    (G : MatrixWeightedGraph V d R) :
    G.laplacianMatrix = G.degBlockMatrix - G.adjBlockMatrix :=
  rfl

@[simp]
theorem laplacianMatrix_apply_same [Fintype V] [DecidableEq V] [DecidableEq R]
    (G : MatrixWeightedGraph V d R) (i : V) (a b : Fin d) :
    G.laplacianMatrix (i, a) (i, b) = G.vertexDegree i a b := by
  simp [laplacianMatrix, G.weight_diag i]

@[simp]
theorem laplacianMatrix_apply_ne [Fintype V] [DecidableEq V] [DecidableEq R]
    (G : MatrixWeightedGraph V d R) {i j : V} (hij : i ≠ j) (a b : Fin d) :
    G.laplacianMatrix (i, a) (j, b) = -G.weight i j a b := by
  simp [G.laplacianMatrix_def, hij]

/-- Transpose of a matrix-weighted graph obtained by reversing edge directions and transposing
each edge weight matrix block. -/
@[expose, nolint defsWithUnderscore]
def transpose (G : MatrixWeightedGraph V d R) : MatrixWeightedGraph V d R where
  weight i j := (G.weight j i)ᵀ
  weight_diag i := by simp [G.weight_diag i]

@[simp]
theorem transpose_weight (G : MatrixWeightedGraph V d R) (i j : V) :
    G.transpose.weight i j = (G.weight j i)ᵀ :=
  rfl

/-- A matrix-weighted graph is symmetric undirected if $\mathcal{A}_{ij} = \mathcal{A}_{ji}$
and each block $\mathcal{A}_{ij}$ is symmetric ($\mathcal{A}_{ij}^T = \mathcal{A}_{ij}$). -/
@[expose, nolint defsWithUnderscore]
def IsSymmetricUndirected (G : MatrixWeightedGraph V d R) : Prop :=
  ∀ i j : V, G.weight j i = G.weight i j ∧ (G.weight i j)ᵀ = G.weight i j

theorem isSymmetricUndirected_def (G : MatrixWeightedGraph V d R) :
    G.IsSymmetricUndirected =
      ∀ i j : V, G.weight j i = G.weight i j ∧ (G.weight i j)ᵀ = G.weight i j :=
  rfl

@[simp]
theorem isSymmetricUndirected_iff (G : MatrixWeightedGraph V d R) :
    G.IsSymmetricUndirected ↔
      ∀ i j : V, G.weight j i = G.weight i j ∧ (G.weight i j)ᵀ = G.weight i j := by
  rw [G.isSymmetricUndirected_def]

end Ring

end MatrixWeightedGraph

/-- A partition $\pi = \{V_1, \dots, V_k\}$ of the vertex set $V$ into $k$ nonempty pairwise
disjoint cells, represented by a surjective cell-index map $\pi : V \to \mathrm{Fin}\,k$. -/
@[ext]
structure GraphPartition (V : Type*) (k : ℕ) where
  /-- Cell assignment $\pi(v) \in \mathrm{Fin}\,k$ for each vertex $v \in V$. -/
  cell : V → Fin k
  /-- Every cell $V_c = \{v \in V \mid \pi(v) = c\}$ is nonempty. -/
  surjective : Function.Surjective cell

attribute [nolint defsWithUnderscore] GraphPartition.cell

namespace GraphPartition

section Characteristic

variable {V : Type*} {k : ℕ}

/-- The block characteristic matrix $P(\pi) \in R^{(V \times \mathrm{Fin}\,d) \times
(\mathrm{Fin}\,k \times \mathrm{Fin}\,d)}$, with $(i, c)$-block $I_{d \times d}$ if $\pi(i) = c$
and $0_{d \times d}$ otherwise. -/
@[expose, nolint defsWithUnderscore]
def charMatrix (π : GraphPartition V k) (d : ℕ) (R : Type*) [Zero R] [One R] :
    Matrix (V × Fin d) (Fin k × Fin d) R :=
  Matrix.of fun p q ↦ if π.cell p.1 = q.1 ∧ p.2 = q.2 then 1 else 0

theorem charMatrix_def (π : GraphPartition V k) (d : ℕ) (R : Type*) [Zero R] [One R] :
    π.charMatrix d R = Matrix.of fun p q ↦ if π.cell p.1 = q.1 ∧ p.2 = q.2 then 1 else 0 :=
  rfl

@[simp]
theorem charMatrix_apply_eq (π : GraphPartition V k) {d : ℕ} {R : Type*} [Zero R] [One R]
    (i : V) (a b : Fin d) :
    π.charMatrix d R (i, a) (π.cell i, b) = if a = b then 1 else 0 := by
  simp [charMatrix]

@[simp]
theorem charMatrix_apply_ne (π : GraphPartition V k) {d : ℕ} {R : Type*} [Zero R] [One R]
    {i : V} {c : Fin k} (hc : π.cell i ≠ c) (a b : Fin d) :
    π.charMatrix d R (i, a) (c, b) = 0 := by
  simp [charMatrix, hc]

/-- A vertex $v \in V$ is a singleton cell of $\pi$ if $\pi^{-1}(\{\pi(v)\}) = \{v\}$. -/
@[expose, nolint defsWithUnderscore]
def IsSingletonCell (π : GraphPartition V k) (v : V) : Prop :=
  ∀ u : V, π.cell u = π.cell v → u = v

theorem isSingletonCell_def (π : GraphPartition V k) (v : V) :
    π.IsSingletonCell v = ∀ u : V, π.cell u = π.cell v → u = v :=
  rfl

@[simp]
theorem isSingletonCell_iff (π : GraphPartition V k) (v : V) :
    π.IsSingletonCell v ↔ ∀ u : V, π.cell u = π.cell v → u = v :=
  Iff.rfl

/-- Example 1 from the source: the two-cell partition $\pi = \{\{1, 2\}, \{3, 4, 5\}\}$ of a
five-vertex network (`Fin 5 → Fin 2`). -/
@[expose, nolint defsWithUnderscore]
def exampleFivePartition : GraphPartition (Fin 5) 2 where
  cell i := if i.1 < 2 then 0 else 1
  surjective c := by
    fin_cases c
    · exact ⟨0, by decide⟩
    · exact ⟨2, by decide⟩

@[simp]
theorem exampleFivePartition_cell_zero : exampleFivePartition.cell 0 = 0 := by decide

@[simp]
theorem exampleFivePartition_cell_one : exampleFivePartition.cell 1 = 0 := by decide

@[simp]
theorem exampleFivePartition_cell_two : exampleFivePartition.cell 2 = 1 := by decide

@[simp]
theorem exampleFivePartition_cell_three : exampleFivePartition.cell 3 = 1 := by decide

@[simp]
theorem exampleFivePartition_cell_four : exampleFivePartition.cell 4 = 1 := by decide

/-- Characteristic matrix $P(\pi)$ for Example 1 ($\pi = \{\{1, 2\}, \{3, 4, 5\}\}$). -/
@[expose, nolint defsWithUnderscore]
def exampleFiveCharMatrix (d : ℕ) (R : Type*) [Zero R] [One R] :
    Matrix (Fin 5 × Fin d) (Fin 2 × Fin d) R :=
  exampleFivePartition.charMatrix d R

theorem exampleFiveCharMatrix_block_rows (d : ℕ) (R : Type*) [Zero R] [One R] (a b : Fin d) :
    exampleFiveCharMatrix d R (0, a) (0, b) = (if a = b then 1 else 0) ∧
    exampleFiveCharMatrix d R (0, a) (1, b) = 0 ∧
    exampleFiveCharMatrix d R (1, a) (0, b) = (if a = b then 1 else 0) ∧
    exampleFiveCharMatrix d R (1, a) (1, b) = 0 ∧
    exampleFiveCharMatrix d R (2, a) (0, b) = 0 ∧
    exampleFiveCharMatrix d R (2, a) (1, b) = (if a = b then 1 else 0) ∧
    exampleFiveCharMatrix d R (3, a) (0, b) = 0 ∧
    exampleFiveCharMatrix d R (3, a) (1, b) = (if a = b then 1 else 0) ∧
    exampleFiveCharMatrix d R (4, a) (0, b) = 0 ∧
    exampleFiveCharMatrix d R (4, a) (1, b) = (if a = b then 1 else 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [exampleFiveCharMatrix] using exampleFivePartition.charMatrix_apply_eq 0 a b
  · exact exampleFivePartition.charMatrix_apply_ne (by decide) a b
  · simpa [exampleFiveCharMatrix] using exampleFivePartition.charMatrix_apply_eq 1 a b
  · exact exampleFivePartition.charMatrix_apply_ne (by decide) a b
  · exact exampleFivePartition.charMatrix_apply_ne (by decide) a b
  · simpa [exampleFiveCharMatrix] using exampleFivePartition.charMatrix_apply_eq 2 a b
  · exact exampleFivePartition.charMatrix_apply_ne (by decide) a b
  · simpa [exampleFiveCharMatrix] using exampleFivePartition.charMatrix_apply_eq 3 a b
  · exact exampleFivePartition.charMatrix_apply_ne (by decide) a b
  · simpa [exampleFiveCharMatrix] using exampleFivePartition.charMatrix_apply_eq 4 a b

end Characteristic

end GraphPartition

section LeaderInput

variable {V : Type*} [DecidableEq V] {d m : ℕ}

/-- The leader input matrix $M \in R^{(V \times \mathrm{Fin}\,d) \times (\mathrm{Fin}\,m \times
\mathrm{Fin}\,d)}$ selecting the $m$ leader nodes `leaders : Fin m → V`, with block
$(i, l)$ equal to $I_{d \times d}$ if $i = \mathrm{leaders}(l)$ and $0_{d \times d}$ otherwise. -/
@[expose, nolint defsWithUnderscore]
def leaderInputMatrix (leaders : Fin m → V) (d : ℕ) (R : Type*) [Zero R] [One R] :
    Matrix (V × Fin d) (Fin m × Fin d) R :=
  Matrix.of fun p q ↦ if p.1 = leaders q.1 ∧ p.2 = q.2 then 1 else 0

theorem leaderInputMatrix_def (leaders : Fin m → V) (d : ℕ) (R : Type*) [Zero R] [One R] :
    leaderInputMatrix leaders d R =
      Matrix.of fun p q ↦ if p.1 = leaders q.1 ∧ p.2 = q.2 then 1 else 0 :=
  rfl

@[simp]
theorem leaderInputMatrix_apply_eq (leaders : Fin m → V) {R : Type*} [Zero R] [One R]
    (l : Fin m) (a b : Fin d) :
    leaderInputMatrix leaders d R (leaders l, a) (l, b) = if a = b then 1 else 0 := by
  simp [leaderInputMatrix]

@[simp]
theorem leaderInputMatrix_apply_ne (leaders : Fin m → V) {R : Type*} [Zero R] [One R]
    {i : V} {l : Fin m} (hil : i ≠ leaders l) (a b : Fin d) :
    leaderInputMatrix leaders d R (i, a) (l, b) = 0 := by
  simp [leaderInputMatrix, hil]

/-- When every leader node is a singleton cell of $\pi$, each column $(l, b)$ of the leader
input matrix $M$ coincides with column $(\pi(\mathrm{leaders}(l)), b)$ of the characteristic
matrix $P(\pi)$. -/
theorem leaderInputMatrix_col_eq_charMatrix_col {k : ℕ} {R : Type*} [Zero R] [One R]
    (π : GraphPartition V k) (leaders : Fin m → V)
    (hsingle : ∀ l : Fin m, π.IsSingletonCell (leaders l))
    (l : Fin m) (b : Fin d) (p : V × Fin d) :
    leaderInputMatrix leaders d R p (l, b) = π.charMatrix d R p (π.cell (leaders l), b) := by
  rcases p with ⟨i, a⟩
  by_cases hi : i = leaders l
  · subst hi
    simp
  · have hcell : π.cell i ≠ π.cell (leaders l) := fun h ↦ hi (hsingle l i h)
    simp [hi, hcell]

/-- Consequently, when every leader is a singleton cell of $\pi$, the column space of $M$ is
contained in the column space of $P(\pi)$ ($\mathrm{im}(M) \subseteq \mathrm{im}(P(\pi))$). -/
theorem range_leaderInputMatrix_le_range_charMatrix {k : ℕ} {R : Type*} [CommRing R]
    (π : GraphPartition V k) (leaders : Fin m → V)
    (hsingle : ∀ l : Fin m, π.IsSingletonCell (leaders l)) :
    LinearMap.range (leaderInputMatrix leaders d R).mulVecLin ≤
      LinearMap.range (π.charMatrix d R).mulVecLin := by
  rintro _ ⟨u, rfl⟩
  refine ⟨fun q ↦ ∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ π.cell (leaders l) = q.1),
    u (l, q.2), ?_⟩
  ext ⟨i, a⟩
  simp only [mulVecLin_apply, mulVec, dotProduct]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp_rw [leaderInputMatrix_col_eq_charMatrix_col π leaders hsingle]
  have hinner : ∀ b : Fin d,
      (∑ c : Fin k, π.charMatrix d R (i, a) (c, b) *
        ∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ π.cell (leaders l) = c), u (l, b)) =
      ∑ l : Fin m, π.charMatrix d R (i, a) (π.cell (leaders l), b) * u (l, b) := by
    intro b
    simp_rw [Finset.mul_sum]
    have hrew : ∀ c : Fin k,
        (∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ π.cell (leaders l) = c),
          π.charMatrix d R (i, a) (c, b) * u (l, b)) =
        ∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ π.cell (leaders l) = c),
          π.charMatrix d R (i, a) (π.cell (leaders l), b) * u (l, b) := by
      intro c
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [(Finset.mem_filter.mp hl).2]
    simp_rw [hrew]
    exact Finset.sum_fiberwise Finset.univ (fun l : Fin m ↦ π.cell (leaders l))
      (fun l ↦ π.charMatrix d R (i, a) (π.cell (leaders l), b) * u (l, b))
  rw [Finset.sum_comm]
  simp_rw [hinner]
  rw [Finset.sum_comm]

end LeaderInput

section ControlSubspaces

variable {V : Type*} [Fintype V] [DecidableEq V] {d m : ℕ}

/-- The Kalman controllable subspace $\mathcal{W} = \langle L \mid M \rangle$ of the
matrix-weighted network $(G, \mathrm{leaders})$ over $\mathbb{R}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def controllableSubspace
    (G : MatrixWeightedGraph V d ℝ) (leaders : Fin m → V) :
    Submodule ℝ (V × Fin d → ℝ) :=
  Matrix.controllabilitySubspace G.laplacianMatrix (leaderInputMatrix leaders d ℝ)

theorem controllableSubspace_def (G : MatrixWeightedGraph V d ℝ) (leaders : Fin m → V) :
    controllableSubspace G leaders =
      Matrix.controllabilitySubspace G.laplacianMatrix (leaderInputMatrix leaders d ℝ) :=
  rfl

theorem controllableSubspace_eq_reachableSubmodule
    (G : MatrixWeightedGraph V d ℝ) (leaders : Fin m → V) :
    controllableSubspace G leaders =
      Matrix.reachableSubmodule G.laplacianMatrix (leaderInputMatrix leaders d ℝ) :=
  Matrix.controllabilitySubspace_eq_reachableSubmodule
    G.laplacianMatrix (leaderInputMatrix leaders d ℝ)

theorem range_leaderInputMatrix_le_controllableSubspace
    (G : MatrixWeightedGraph V d ℝ) (leaders : Fin m → V) :
    LinearMap.range (leaderInputMatrix leaders d ℝ).mulVecLin ≤
      controllableSubspace G leaders := by
  rw [controllableSubspace_eq_reachableSubmodule]
  rintro _ ⟨u, rfl⟩
  exact Matrix.mulVec_mem_reachableSubmodule _ _ u

theorem map_laplacian_controllableSubspace_le
    (G : MatrixWeightedGraph V d ℝ) (leaders : Fin m → V) :
    Submodule.map G.laplacianMatrix.mulVecLin (controllableSubspace G leaders) ≤
      controllableSubspace G leaders := by
  rw [controllableSubspace_eq_reachableSubmodule G leaders]
  exact Matrix.map_mulVecLin_reachableSubmodule_le _ _

/-- A nonempty family of admissible matrix-weighted networks $\Omega = \{G_w\}_{w \in \iota}$ on
the same vertex set $V$ and state dimension $d$, representing all admissible weight selections
for a given network topology. -/
structure WeightFamily (V : Type*) (d : ℕ) where
  /-- Index type of admissible weight selections. -/
  Index : Type*
  /-- At least one admissible weight selection exists. -/
  nonempty_index : Nonempty Index
  /-- The matrix-weighted graph corresponding to each weight selection $w$. -/
  graphs : Index → MatrixWeightedGraph V d ℝ

attribute [nolint defsWithUnderscore] WeightFamily.Index WeightFamily.graphs

/-- The strong structural controllable subspace (SSCS) $\mathcal{W}' = \bigcap_{w \in \Omega}
\mathcal{W}_w$, consisting of all states controllable under every admissible weight selection. -/
@[expose, nolint defsWithUnderscore]
noncomputable def strongStructuralControllableSubspace
    (W : WeightFamily V d) (leaders : Fin m → V) :
    Submodule ℝ (V × Fin d → ℝ) :=
  ⨅ w : W.Index, controllableSubspace (W.graphs w) leaders

theorem strongStructuralControllableSubspace_def
    (W : WeightFamily V d) (leaders : Fin m → V) :
    strongStructuralControllableSubspace W leaders =
      ⨅ w : W.Index, controllableSubspace (W.graphs w) leaders :=
  rfl

/-- A network weight family $W$ with leaders `leaders` is strongly structurally controllable if
$(L_w, M)$ is controllable for every admissible weight selection $w$. -/
@[expose, nolint defsWithUnderscore]
def IsStronglyStructurallyControllable
    (W : WeightFamily V d) (leaders : Fin m → V) : Prop :=
  ∀ w : W.Index, Matrix.IsControllable (W.graphs w).laplacianMatrix (leaderInputMatrix leaders d ℝ)

theorem isStronglyStructurallyControllable_def (W : WeightFamily V d) (leaders : Fin m → V) :
    IsStronglyStructurallyControllable W leaders =
      ∀ w : W.Index,
        Matrix.IsControllable (W.graphs w).laplacianMatrix (leaderInputMatrix leaders d ℝ) :=
  rfl

@[simp]
theorem isStronglyStructurallyControllable_iff (W : WeightFamily V d) (leaders : Fin m → V) :
    IsStronglyStructurallyControllable W leaders ↔
      ∀ w : W.Index,
        Matrix.IsControllable (W.graphs w).laplacianMatrix (leaderInputMatrix leaders d ℝ) := by
  rw [isStronglyStructurallyControllable_def W leaders]

end ControlSubspaces

section EquitableDefinitions

variable {V : Type*} [Fintype V] {d k : ℕ} {R : Type*} [Ring R] [DecidableEq R]

/-- Definition 1 (Equitable Partition): A partition $\pi = \{V_1, \dots, V_k\}$ of a
matrix-weighted graph $G$ is equitable if for all cells $c_1, c_2 \in \mathrm{Fin}\,k$ and all
vertices $r, s \in V$ in cell $c_1$, the summed edge weights into cell $c_2$ coincide:
$$\sum_{t \in N_r \cap V_{c_2}} \mathcal{A}_{rt} = \sum_{t \in N_s \cap V_{c_2}} \mathcal{A}_{st}.$$
-/
@[expose, nolint defsWithUnderscore]
def IsEquitablePartition
    (G : MatrixWeightedGraph V d R) (π : GraphPartition V k) : Prop :=
  ∀ (c₁ c₂ : Fin k) (r s : V), π.cell r = c₁ → π.cell s = c₁ →
    (∑ t ∈ (G.neighbors r).filter (fun t ↦ π.cell t = c₂), G.weight r t) =
      ∑ t ∈ (G.neighbors s).filter (fun t ↦ π.cell t = c₂), G.weight s t

theorem isEquitablePartition_def (G : MatrixWeightedGraph V d R) (π : GraphPartition V k) :
    IsEquitablePartition G π =
      ∀ (c₁ c₂ : Fin k) (r s : V), π.cell r = c₁ → π.cell s = c₁ →
        (∑ t ∈ (G.neighbors r).filter (fun t ↦ π.cell t = c₂), G.weight r t) =
          ∑ t ∈ (G.neighbors s).filter (fun t ↦ π.cell t = c₂), G.weight s t :=
  rfl

/-- Since non-edges carry zero weight ($\mathcal{A}_{rt} = 0$ for $t \notin N_r$),
`IsEquitablePartition` is equivalent to equality of full cell sums $\sum_{t : \pi(t) = c_2}
\mathcal{A}_{rt} = \sum_{t : \pi(t) = c_2} \mathcal{A}_{st}$. -/
theorem isEquitablePartition_iff_sum_cell
    (G : MatrixWeightedGraph V d R) (π : GraphPartition V k) :
    IsEquitablePartition G π ↔
      ∀ (c₁ c₂ : Fin k) (r s : V), π.cell r = c₁ → π.cell s = c₁ →
        (∑ t ∈ Finset.univ.filter (fun t ↦ π.cell t = c₂), G.weight r t) =
          ∑ t ∈ Finset.univ.filter (fun t ↦ π.cell t = c₂), G.weight s t := by
  have hsum : ∀ (u : V) (c₂ : Fin k),
      (∑ t ∈ (G.neighbors u).filter (fun t ↦ π.cell t = c₂), G.weight u t) =
        ∑ t ∈ Finset.univ.filter (fun t ↦ π.cell t = c₂), G.weight u t := by
    intro u c₂
    rw [MatrixWeightedGraph.neighbors, Finset.filter_filter]
    have hcomm : (Finset.univ.filter fun t ↦ G.weight u t ≠ 0 ∧ π.cell t = c₂) =
        (Finset.univ.filter (fun t ↦ π.cell t = c₂)).filter (fun t ↦ G.weight u t ≠ 0) := by
      ext t
      simp [and_comm]
    rw [hcomm]
    exact Finset.sum_filter_ne_zero _
  simp only [IsEquitablePartition, hsum]

/-- The common cell-to-cell weight block $d(V_{c_1}, V_{c_2}) = \sum_{t \in V_{c_2}}
\mathcal{A}_{v t}$ for any representative $v \in V_{c_1}$ of an equitable partition $\pi$. -/
@[nolint defsWithUnderscore]
noncomputable def cellWeight (G : MatrixWeightedGraph V d R) (π : GraphPartition V k)
    (c₁ c₂ : Fin k) : Matrix (Fin d) (Fin d) R :=
  ∑ t ∈ Finset.univ.filter (fun t ↦ π.cell t = c₂), G.weight (π.surjective c₁).choose t

theorem cellWeight_eq_sum_of_mem {G : MatrixWeightedGraph V d R} {π : GraphPartition V k}
    (hπ : IsEquitablePartition G π) {c₁ : Fin k} (c₂ : Fin k) {r : V} (hr : π.cell r = c₁) :
    cellWeight G π c₁ c₂ = ∑ t ∈ Finset.univ.filter (fun t ↦ π.cell t = c₂), G.weight r t := by
  rw [cellWeight]
  exact (isEquitablePartition_iff_sum_cell G π).mp hπ c₁ c₂ _ r
    (π.surjective c₁).choose_spec hr

/-- Definition 2 (Quotient Graph $G / \pi$): For an equitable partition $\pi$ of $G$, the
quotient matrix-weighted graph $G/\pi$ has $k$ super-vertices `Fin k` and off-diagonal edge
weight $d(V_{c_1}, V_{c_2})$ for $c_1 \neq c_2$ (and zero self-loop weight $0$ on $c_1 = c_2$). -/
@[expose, nolint defsWithUnderscore]
noncomputable def quotientGraph (G : MatrixWeightedGraph V d R) (π : GraphPartition V k) :
    MatrixWeightedGraph (Fin k) d R where
  weight c₁ c₂ := if c₁ = c₂ then 0 else cellWeight G π c₁ c₂
  weight_diag c := by simp

omit [DecidableEq R] in
@[simp]
theorem quotientGraph_weight_ne (G : MatrixWeightedGraph V d R) (π : GraphPartition V k)
    {c₁ c₂ : Fin k} (hc : c₁ ≠ c₂) :
    (quotientGraph G π).weight c₁ c₂ = cellWeight G π c₁ c₂ :=
  show (if c₁ = c₂ then 0 else cellWeight G π c₁ c₂) = cellWeight G π c₁ c₂ from
    ite_eq_right_iff.mpr fun h ↦ (hc h).elim

/-- The quotient Laplacian matrix $L_\pi$ of the quotient graph $G/\pi$, with diagonal block
$(L_\pi)_{c_1, c_1} = \sum_{c_2 \neq c_1} d(V_{c_1}, V_{c_2})$ and off-diagonal block
$(L_\pi)_{c_1, c_2} = -d(V_{c_1}, V_{c_2})$ ($c_1 \neq c_2$). -/
@[expose, nolint defsWithUnderscore]
noncomputable def quotientLaplacian
    (G : MatrixWeightedGraph V d R) (π : GraphPartition V k) :
    Matrix (Fin k × Fin d) (Fin k × Fin d) R :=
  (quotientGraph G π).laplacianMatrix

theorem quotientLaplacian_def (G : MatrixWeightedGraph V d R) (π : GraphPartition V k) :
    quotientLaplacian G π = (quotientGraph G π).laplacianMatrix :=
  rfl

/-- The literal expression for $(L_\pi)_{ij}$ written in line 154 of `conference_101719.tex`,
where the diagonal block sums over all $c_2 \in \mathrm{Fin}\,k$ including $c_2 = c_1$
(introducing an extra self-cell term $d(V_{c_1}, V_{c_1})$). -/
@[expose, nolint defsWithUnderscore]
noncomputable def paperQuotientLaplacianLiteral
    (G : MatrixWeightedGraph V d R) (π : GraphPartition V k) :
    Matrix (Fin k × Fin d) (Fin k × Fin d) R :=
  Matrix.of fun p q ↦
    if p.1 = q.1 then (∑ c₂ : Fin k, cellWeight G π p.1 c₂) p.2 q.2
    else -cellWeight G π p.1 q.1 p.2 q.2

omit [DecidableEq R] in
theorem paperQuotientLaplacianLiteral_def
    (G : MatrixWeightedGraph V d R) (π : GraphPartition V k) :
    paperQuotientLaplacianLiteral G π =
      Matrix.of fun p q ↦
        if p.1 = q.1 then (∑ c₂ : Fin k, cellWeight G π p.1 c₂) p.2 q.2
        else -cellWeight G π p.1 q.1 p.2 q.2 :=
  rfl

end EquitableDefinitions

end

end Papers.arxiv_2204_11483

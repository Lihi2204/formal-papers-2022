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

public import Papers.arxiv_2204_11483.Defs
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Controllability--Observability Duality and Strong Structural Observability

This module formalizes Section IV.C of Lanhao Zhao, *Estimation of Strong Structural Controllable
Subspace of Network: Equitable Partition Method*, establishing controllability--observability
duality for multi-agent networks, graph-transpose Laplacian identities, and equitable-partition
bounds for strong structural observability:

1. **Kalman controllability--observability duality**: equality of the observability subspace
   of $(A, B^T)$ and the controllability subspace of $(A^T, B)$, equivalence of observability
   of system (2) ($\dot{x} = Lx + My, \dot{y} = M^T x$) and controllability of the dual system
   (3) ($\dot{x} = L^T x + My, \dot{y} = M^T x$), and the unobservable nullity identity.
2. **Graph-transpose Laplacian identities**: weight-balancedness `IsWeightBalanced` (equality of
   row and column block weight sums $\sum_j \mathcal{A}_{ij} = \sum_j \mathcal{A}_{ji}$), the
   exact equivalence $L(G)^T = L(G^T) \leftrightarrow G.\mathrm{IsWeightBalanced}$, and
   $L(G)^T = L(G)$ for symmetric undirected matrix-weighted networks, together with a directed
   non-weight-balanced counterexample `exists_directed_non_weightBalanced_duality_counterexample`.
3. **Strong structural observability and equitable-partition bounds**: `WeightFamily.transpose`,
   `IsStronglyStructurallyObservable`, `dualStrongStructuralControllableSubspace`,
   `strongStructuralUnobservableSubspace`, equivalence with strong structural controllability
   of the original or transposed weight family, and the equitable-partition upper bound on
   the dual strong structural controllable subspace (yielding a lower bound $(|V| - k) d$ on
   the unobservable subspace dimension).

## Main declarations

- `observabilitySubspace_transpose_eq_controllabilitySubspace`,
  `observabilityRank_transpose_eq_controllabilityRank`,
  `isObservable_transpose_iff_isControllable`,
  `finrank_unobservableSubmodule_transpose_add_controllabilityRank`.
- `MatrixWeightedGraph.IsWeightBalanced`,
  `MatrixWeightedGraph.isWeightBalanced_of_isSymmetricUndirected`,
  `MatrixWeightedGraph.laplacianMatrix_transpose_eq_transpose_laplacianMatrix`,
  `MatrixWeightedGraph.laplacianMatrix_transpose_eq_transpose_laplacianMatrix_iff`,
  `MatrixWeightedGraph.laplacianMatrix_transpose_eq_of_isSymmetricUndirected`.
- `WeightFamily.transpose`, `IsStronglyStructurallyObservable`,
  `dualStrongStructuralControllableSubspace`, `strongStructuralUnobservableSubspace`,
  `isStronglyStructurallyObservable_iff_forall_dual_isControllable`,
  `isStronglyStructurallyObservable_iff_isStronglyStructurallyControllable`,
  `isStronglyStructurallyObservable_iff_transpose`,
  `dualStrongStructuralControllableSubspace_le_range_charMatrix`,
  `finrank_unobservableSubmodule_ge_of_ep`,
  `finrank_strongStructuralUnobservableSubspace_ge_of_ep`,
  `exists_weightBalanced_transpose_ep_unobservable_bound`,
  `exists_directed_non_weightBalanced_duality_counterexample`.

## Source correspondence

Formalizes Section IV.C ("Strongly structural observability") of Lanhao Zhao, *Estimation of
Strong Structural Controllable Subspace of Network: Equitable Partition Method*,
`arXiv:2204.11483v2` (`conference_101719.tex`, lines 206--228).
-/

namespace Papers.arxiv_2204_11483

open Matrix Finset

public section

section KalmanDuality

variable {n m : Type*} [Fintype n] [DecidableEq n]

/-- The transpose of the observability matrix of $(A, B^T)$ coincides with the controllability
matrix of $(A^T, B)$. -/
theorem observabilityMatrix_transpose_eq_controllabilityMatrix
    {R : Type*} [CommRing R] (A : Matrix n n R) (B : Matrix n m R) :
    (Matrix.observabilityMatrix A Bᵀ)ᵀ = Matrix.controllabilityMatrix Aᵀ B := by
  ext i p
  simp only [transpose_apply, Matrix.observabilityMatrix_apply,
    Matrix.controllabilityMatrix_apply]
  have hmul : (Bᵀ * A ^ (p.1 : ℕ))ᵀ = Aᵀ ^ (p.1 : ℕ) * B := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_pow]
  exact congrFun (congrFun hmul i) p.2

/-- The observability subspace of $(A, B^T)$ equals the controllability subspace of $(A^T, B)$. -/
theorem observabilitySubspace_transpose_eq_controllabilitySubspace
    [Fintype m] {R : Type*} [CommRing R] (A : Matrix n n R) (B : Matrix n m R) :
    Matrix.observabilitySubspace A Bᵀ = Matrix.controllabilitySubspace Aᵀ B := by
  rw [Matrix.observabilitySubspace_def, Matrix.controllabilitySubspace_def,
    observabilityMatrix_transpose_eq_controllabilityMatrix]

/-- Over a field $K$, the observability rank of $(A, B^T)$ equals the controllability rank of
$(A^T, B)$. -/
theorem observabilityRank_transpose_eq_controllabilityRank
    [Fintype m] {K : Type*} [Field K] (A : Matrix n n K) (B : Matrix n m K) :
    Matrix.observabilityRank A Bᵀ = Matrix.controllabilityRank Aᵀ B := by
  rw [Matrix.observabilityRank_def, Matrix.controllabilityRank_def,
    observabilitySubspace_transpose_eq_controllabilitySubspace]

/-- Over a field $K$, observability of system (2) ($\dot{x} = Lx + My, \dot{y} = M^T x$) is
equivalent to controllability of the dual system (3) ($\dot{x} = L^T x + My, \dot{y} = M^T x$). -/
theorem isObservable_transpose_iff_isControllable
    [Fintype m] {K : Type*} [Field K] (A : Matrix n n K) (B : Matrix n m K) :
    Matrix.IsObservable A Bᵀ ↔ Matrix.IsControllable Aᵀ B := by
  rw [← Matrix.observabilityRank_eq_card_iff_isObservable,
    ← Matrix.controllabilityRank_eq_card_iff_isControllable,
    observabilityRank_transpose_eq_controllabilityRank]

/-- Over a field $K$, the unobservable dimension of $(A, B^T)$ plus the controllability rank of
$(A^T, B)$ equals the state space dimension $|n|$. -/
theorem finrank_unobservableSubmodule_transpose_add_controllabilityRank
    [Fintype m] {K : Type*} [Field K] (A : Matrix n n K) (B : Matrix n m K) :
    Module.finrank K (Matrix.unobservableSubmodule A Bᵀ) + Matrix.controllabilityRank Aᵀ B =
      Fintype.card n := by
  rw [← observabilityRank_transpose_eq_controllabilityRank]
  exact Matrix.finrank_unobservableSubmodule_add_observabilityRank A Bᵀ

end KalmanDuality

namespace MatrixWeightedGraph

section GraphTranspose

variable {V : Type*} {d : ℕ} {R : Type*}

/-- A matrix-weighted graph $G$ is weight-balanced if at every vertex $i \in V$, the outgoing
and incoming matrix weight block sums coincide:
$\sum_{j \in V} \mathcal{A}_{ij} = \sum_{j \in V} \mathcal{A}_{ji}$. -/
@[expose, nolint defsWithUnderscore]
def IsWeightBalanced [Fintype V] [AddCommMonoid R]
    (G : MatrixWeightedGraph V d R) : Prop :=
  ∀ i : V, (∑ j : V, G.weight i j) = ∑ j : V, G.weight j i

theorem isWeightBalanced_def [Fintype V] [AddCommMonoid R] (G : MatrixWeightedGraph V d R) :
    G.IsWeightBalanced = ∀ i : V, (∑ j : V, G.weight i j) = ∑ j : V, G.weight j i :=
  rfl

@[simp]
theorem isWeightBalanced_iff [Fintype V] [AddCommMonoid R] (G : MatrixWeightedGraph V d R) :
    G.IsWeightBalanced ↔ ∀ i : V, (∑ j : V, G.weight i j) = ∑ j : V, G.weight j i := by
  rw [G.isWeightBalanced_def]

/-- Every symmetric undirected matrix-weighted graph is weight-balanced. -/
theorem isWeightBalanced_of_isSymmetricUndirected [Fintype V] [Ring R]
    {G : MatrixWeightedGraph V d R} (hsym : G.IsSymmetricUndirected) :
    G.IsWeightBalanced := by
  intro i
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact (hsym i j).1.symm

/-- A symmetric undirected matrix-weighted graph equals its own graph transpose ($G^T = G$). -/
theorem transpose_eq_self_of_isSymmetricUndirected [Ring R]
    {G : MatrixWeightedGraph V d R} (hsym : G.IsSymmetricUndirected) :
    G.transpose = G := by
  ext i j a b
  have h1 := (hsym i j).1
  have h2 := (hsym i j).2
  calc
    G.transpose.weight i j a b = (G.weight j i)ᵀ a b := rfl
    _ = (G.weight i j)ᵀ a b := by rw [h1]
    _ = G.weight i j a b := by rw [h2]

/-- When a matrix-weighted graph $G$ is weight-balanced (in particular, for any weight-balanced
scalar-weighted directed graph or symmetric undirected matrix-weighted graph), the transposed
Laplacian $L(G)^T$ equals the Laplacian $L(G^T)$ of the reversed-edge transposed-block graph. -/
theorem laplacianMatrix_transpose_eq_transpose_laplacianMatrix
    [Fintype V] [DecidableEq V] [Ring R] [DecidableEq R]
    {G : MatrixWeightedGraph V d R} (hbal : G.IsWeightBalanced) :
    (G.laplacianMatrix)ᵀ = G.transpose.laplacianMatrix := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [transpose_apply]
  by_cases hij : i = j
  · subst hij
    rw [laplacianMatrix_apply_same, laplacianMatrix_apply_same,
      vertexDegree_eq_sum, vertexDegree_eq_sum]
    have hsum : (∑ k : V, G.transpose.weight i k) = (∑ k : V, G.weight k i)ᵀ := by
      simp [transpose_weight, Matrix.transpose_sum]
    rw [hsum, transpose_apply, hbal i]
  · have hji : j ≠ i := Ne.symm hij
    rw [laplacianMatrix_apply_ne G hji, laplacianMatrix_apply_ne G.transpose hij,
      transpose_weight, transpose_apply]

/-- Exact characterization of graph-transpose Laplacian equality (`conference_101719.tex`,
line 223): $L(G)^T = L(G^T)$ holds if and only if $G$ is weight-balanced. -/
theorem laplacianMatrix_transpose_eq_transpose_laplacianMatrix_iff
    [Fintype V] [DecidableEq V] [Ring R] [DecidableEq R]
    (G : MatrixWeightedGraph V d R) :
    (G.laplacianMatrix)ᵀ = G.transpose.laplacianMatrix ↔ G.IsWeightBalanced := by
  constructor
  · intro heq i
    have hT : (∑ k : V, G.weight i k)ᵀ = (∑ k : V, G.weight k i)ᵀ := by
      ext a b
      have hdiag := congrFun (congrFun heq (i, a)) (i, b)
      simp only [transpose_apply, laplacianMatrix_apply_same, vertexDegree_eq_sum] at hdiag
      have hsum : (∑ k : V, G.transpose.weight i k) = (∑ k : V, G.weight k i)ᵀ := by
        simp [transpose_weight, Matrix.transpose_sum]
      rw [hsum] at hdiag
      simpa [Matrix.transpose_apply] using hdiag
    exact Matrix.transpose_inj.mp hT
  · exact laplacianMatrix_transpose_eq_transpose_laplacianMatrix

/-- For a symmetric undirected matrix-weighted graph $G$, the Laplacian matrix is symmetric
($L(G)^T = L(G)$), so system (1) and dual system (3) share the same system matrix. -/
theorem laplacianMatrix_transpose_eq_of_isSymmetricUndirected
    [Fintype V] [DecidableEq V] [Ring R] [DecidableEq R]
    {G : MatrixWeightedGraph V d R} (hsym : G.IsSymmetricUndirected) :
    (G.laplacianMatrix)ᵀ = G.laplacianMatrix := by
  rw [laplacianMatrix_transpose_eq_transpose_laplacianMatrix
    (isWeightBalanced_of_isSymmetricUndirected hsym),
    transpose_eq_self_of_isSymmetricUndirected hsym]

end GraphTranspose

end MatrixWeightedGraph

section EquitableInvariance

variable {V : Type*} [Fintype V] [DecidableEq V] {d k : ℕ}
  {R : Type*} [CommRing R] [DecidableEq R]

/-- Fundamental intertwining relation $L P(\pi) = P(\pi) L_\pi$ for any equitable partition $\pi$
of a matrix-weighted graph $G$. -/
theorem laplacianMatrix_mul_charMatrix_eq_charMatrix_mul_quotientLaplacian
    {G : MatrixWeightedGraph V d R} {π : GraphPartition V k}
    (hπ : IsEquitablePartition G π) :
    G.laplacianMatrix * π.charMatrix d R = π.charMatrix d R * quotientLaplacian G π := by
  ext ⟨i, a⟩ ⟨c, b⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type]
  have hlhs :
      (∑ j : V, ∑ e : Fin d, G.laplacianMatrix (i, a) (j, e) * π.charMatrix d R (j, e) (c, b)) =
      ∑ j ∈ Finset.univ.filter (fun j ↦ π.cell j = c), G.laplacianMatrix (i, a) (j, b) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hjc : π.cell j = c
    · subst hjc
      simp [GraphPartition.charMatrix_apply_eq]
    · simp [GraphPartition.charMatrix_apply_ne π hjc, hjc]
  have hrhs :
      (∑ c' : Fin k, ∑ e : Fin d,
        π.charMatrix d R (i, a) (c', e) * quotientLaplacian G π (c', e) (c, b)) =
      quotientLaplacian G π (π.cell i, a) (c, b) := by
    rw [Finset.sum_eq_single (π.cell i)]
    · rw [Finset.sum_eq_single a]
      · simp [GraphPartition.charMatrix_apply_eq]
      · intro e _ hea
        simp [GraphPartition.charMatrix_apply_eq, hea.symm]
      · intro ha
        exact absurd (Finset.mem_univ a) ha
    · intro c' _ hc'
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      simp [GraphPartition.charMatrix_apply_ne π hc'.symm]
    · intro hi
      exact absurd (Finset.mem_univ (π.cell i)) hi
  rw [hlhs, hrhs]
  by_cases hic : π.cell i = c
  · subst hic
    have hsplit :
        (∑ j ∈ Finset.univ.filter (fun j ↦ π.cell j = π.cell i),
          G.laplacianMatrix (i, a) (j, b)) =
        G.laplacianMatrix (i, a) (i, b) -
          ∑ j ∈ Finset.univ.filter (fun j ↦ π.cell j = π.cell i), G.weight i j a b := by
      have himem : i ∈ Finset.univ.filter (fun j ↦ π.cell j = π.cell i) := by simp
      rw [← Finset.add_sum_erase _ _ himem, ← Finset.add_sum_erase _ _ himem]
      have herase :
          (∑ j ∈ (Finset.univ.filter (fun j ↦ π.cell j = π.cell i)).erase i,
            G.laplacianMatrix (i, a) (j, b)) =
          -(∑ j ∈ (Finset.univ.filter (fun j ↦ π.cell j = π.cell i)).erase i,
            G.weight i j a b) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
        exact MatrixWeightedGraph.laplacianMatrix_apply_ne G hij a b
      rw [herase, G.weight_diag i]
      simp [sub_eq_add_neg]
    rw [hsplit, MatrixWeightedGraph.laplacianMatrix_apply_same,
      MatrixWeightedGraph.vertexDegree_eq_sum, quotientLaplacian_def,
      MatrixWeightedGraph.laplacianMatrix_apply_same, MatrixWeightedGraph.vertexDegree_eq_sum]
    have hfib :
        (∑ t : V, G.weight i t) =
        ∑ c' : Fin k, ∑ t ∈ Finset.univ.filter (fun t ↦ π.cell t = c'), G.weight i t :=
      (Finset.sum_fiberwise Finset.univ π.cell (fun t ↦ G.weight i t)).symm
    have hcell :
        (∑ j ∈ Finset.univ.filter (fun j ↦ π.cell j = π.cell i), G.weight i j a b) =
        cellWeight G π (π.cell i) (π.cell i) a b := by
      rw [cellWeight_eq_sum_of_mem hπ (π.cell i) rfl, Matrix.sum_apply]
    rw [hfib, hcell, Matrix.sum_apply, Matrix.sum_apply]
    have hqsum :
        (∑ c' : Fin k, (quotientGraph G π).weight (π.cell i) c' a b) =
        (∑ c' : Fin k, cellWeight G π (π.cell i) c' a b) -
          cellWeight G π (π.cell i) (π.cell i) a b := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (π.cell i)),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (π.cell i))]
      have hdiag : (quotientGraph G π).weight (π.cell i) (π.cell i) = 0 :=
        (quotientGraph G π).weight_diag (π.cell i)
      rw [hdiag, Matrix.zero_apply, zero_add, add_sub_cancel_left]
      refine Finset.sum_congr rfl fun c' hc' ↦ ?_
      rw [quotientGraph_weight_ne G π (Finset.ne_of_mem_erase hc').symm]
    rw [hqsum]
    congr 1
    refine Finset.sum_congr rfl fun c' _ ↦ ?_
    rw [cellWeight_eq_sum_of_mem hπ c' rfl, Matrix.sum_apply]
  · have hneg :
        (∑ j ∈ Finset.univ.filter (fun j ↦ π.cell j = c), G.laplacianMatrix (i, a) (j, b)) =
        -(∑ j ∈ Finset.univ.filter (fun j ↦ π.cell j = c), G.weight i j a b) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hij : i ≠ j := by
        intro h
        subst h
        exact hic (Finset.mem_filter.mp hj).2
      exact MatrixWeightedGraph.laplacianMatrix_apply_ne G hij a b
    rw [hneg, quotientLaplacian_def, MatrixWeightedGraph.laplacianMatrix_apply_ne _ hic,
      quotientGraph_weight_ne G π hic, cellWeight_eq_sum_of_mem hπ c rfl, Matrix.sum_apply]

/-- For any equitable partition $\pi$ of $G$, the column space $\mathrm{im}(P(\pi))$ is
$L(G)$-invariant. -/
theorem map_laplacianMatrix_range_charMatrix_le
    {G : MatrixWeightedGraph V d R} {π : GraphPartition V k}
    (hπ : IsEquitablePartition G π) :
    Submodule.map G.laplacianMatrix.mulVecLin (LinearMap.range (π.charMatrix d R).mulVecLin) ≤
      LinearMap.range (π.charMatrix d R).mulVecLin := by
  rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
  refine ⟨quotientLaplacian G π *ᵥ u, ?_⟩
  simp only [mulVecLin_apply, mulVec_mulVec]
  rw [laplacianMatrix_mul_charMatrix_eq_charMatrix_mul_quotientLaplacian hπ]

/-- If $\pi$ is an equitable partition of a real matrix-weighted graph $H$ and every leader is a
singleton cell of $\pi$, then the controllable subspace of $(H, \mathrm{leaders})$ is contained in
$\mathrm{im}(P(\pi))$. -/
theorem controllableSubspace_le_range_charMatrix_of_ep
    {m : ℕ} (H : MatrixWeightedGraph V d ℝ) (leaders : Fin m → V)
    (π : GraphPartition V k) (hπ : IsEquitablePartition H π)
    (hsingle : ∀ l : Fin m, π.IsSingletonCell (leaders l)) :
    controllableSubspace H leaders ≤ LinearMap.range (π.charMatrix d ℝ).mulVecLin := by
  rw [controllableSubspace_eq_reachableSubmodule, Matrix.reachableSubmodule_def]
  refine iSup_le fun t ↦ ?_
  induction t with
  | zero =>
    simpa using range_leaderInputMatrix_le_range_charMatrix π leaders hsingle
  | succ t ih =>
    rintro _ ⟨u, rfl⟩
    have hpow : H.laplacianMatrix ^ (t + 1) * leaderInputMatrix leaders d ℝ =
        H.laplacianMatrix * (H.laplacianMatrix ^ t * leaderInputMatrix leaders d ℝ) := by
      rw [pow_succ', Matrix.mul_assoc]
    simp only [mulVecLin_apply] at ih ⊢
    rw [hpow, ← mulVec_mulVec]
    exact map_laplacianMatrix_range_charMatrix_le hπ ⟨_, ih ⟨u, rfl⟩, rfl⟩

end EquitableInvariance

section WeightFamilyTranspose

variable {V : Type*} {d : ℕ}

/-- The transposed weight family $\Omega^T = \{G_w^T\}_{w \in \iota}$ obtained by reversing edge
directions and transposing edge weight blocks for every admissible weight selection $w$. -/
@[expose, nolint defsWithUnderscore]
def WeightFamily.transpose (W : WeightFamily V d) : WeightFamily V d where
  Index := W.Index
  nonempty_index := W.nonempty_index
  graphs w := (W.graphs w).transpose

theorem WeightFamily.transpose_def (W : WeightFamily V d) :
    W.transpose = {
      Index := W.Index
      nonempty_index := W.nonempty_index
      graphs := fun w ↦ (W.graphs w).transpose
    } :=
  rfl

@[simp]
theorem WeightFamily.transpose_graphs (W : WeightFamily V d) (w : W.Index) :
    W.transpose.graphs w = (W.graphs w).transpose :=
  rfl

end WeightFamilyTranspose

section StrongStructuralObservability

variable {V : Type*} [Fintype V] [DecidableEq V] {d k m : ℕ}

/-- A network weight family $W$ with output-observed leaders `leaders` is strongly structurally
observable if $(L_w, M^T)$ is observable for every admissible weight selection $w$. -/
@[expose, nolint defsWithUnderscore]
def IsStronglyStructurallyObservable
    (W : WeightFamily V d) (leaders : Fin m → V) : Prop :=
  ∀ w : W.Index, Matrix.IsObservable (W.graphs w).laplacianMatrix (leaderInputMatrix leaders d ℝ)ᵀ

theorem isStronglyStructurallyObservable_def (W : WeightFamily V d) (leaders : Fin m → V) :
    IsStronglyStructurallyObservable W leaders =
      ∀ w : W.Index,
        Matrix.IsObservable (W.graphs w).laplacianMatrix (leaderInputMatrix leaders d ℝ)ᵀ :=
  rfl

@[simp]
theorem isStronglyStructurallyObservable_iff (W : WeightFamily V d) (leaders : Fin m → V) :
    IsStronglyStructurallyObservable W leaders ↔
      ∀ w : W.Index,
        Matrix.IsObservable (W.graphs w).laplacianMatrix (leaderInputMatrix leaders d ℝ)ᵀ := by
  rw [isStronglyStructurallyObservable_def W leaders]

/-- The strong structural controllable subspace of the dual systems $(L_w^T, M)$, defined as the
intersection $\bigcap_{w \in \Omega} \langle L_w^T \mid M \rangle$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def dualStrongStructuralControllableSubspace
    (W : WeightFamily V d) (leaders : Fin m → V) :
    Submodule ℝ (V × Fin d → ℝ) :=
  ⨅ w : W.Index,
    Matrix.controllabilitySubspace (W.graphs w).laplacianMatrixᵀ (leaderInputMatrix leaders d ℝ)

theorem dualStrongStructuralControllableSubspace_def
    (W : WeightFamily V d) (leaders : Fin m → V) :
    dualStrongStructuralControllableSubspace W leaders =
      ⨅ w : W.Index,
        Matrix.controllabilitySubspace (W.graphs w).laplacianMatrixᵀ
          (leaderInputMatrix leaders d ℝ) :=
  rfl

/-- The strong structural unobservable subspace $\sum_{w \in \Omega} \mathcal{N}_O(L_w, M^T)$,
consisting of states unobservable under at least one admissible weight selection. -/
@[expose, nolint defsWithUnderscore]
noncomputable def strongStructuralUnobservableSubspace
    (W : WeightFamily V d) (leaders : Fin m → V) :
    Submodule ℝ (V × Fin d → ℝ) :=
  ⨆ w : W.Index,
    Matrix.unobservableSubmodule (W.graphs w).laplacianMatrix (leaderInputMatrix leaders d ℝ)ᵀ

theorem strongStructuralUnobservableSubspace_def
    (W : WeightFamily V d) (leaders : Fin m → V) :
    strongStructuralUnobservableSubspace W leaders =
      ⨆ w : W.Index,
        Matrix.unobservableSubmodule (W.graphs w).laplacianMatrix
          (leaderInputMatrix leaders d ℝ)ᵀ :=
  rfl

/-- Strong structural observability holds iff the strong structural unobservable subspace is
trivial ($\{0\}$). -/
theorem isStronglyStructurallyObservable_iff_strongStructuralUnobservableSubspace_eq_bot
    (W : WeightFamily V d) (leaders : Fin m → V) :
    IsStronglyStructurallyObservable W leaders ↔
      strongStructuralUnobservableSubspace W leaders = ⊥ := by
  rw [isStronglyStructurallyObservable_iff W leaders,
    strongStructuralUnobservableSubspace_def W leaders, iSup_eq_bot]
  simp only [Matrix.isObservable_iff]

/-- Strong structural observability of $(W, \mathrm{leaders})$ is equivalent to controllability
of the dual pair $(L_w^T, M)$ for every admissible weight selection $w$. -/
theorem isStronglyStructurallyObservable_iff_forall_dual_isControllable
    (W : WeightFamily V d) (leaders : Fin m → V) :
    IsStronglyStructurallyObservable W leaders ↔
      ∀ w : W.Index,
        Matrix.IsControllable (W.graphs w).laplacianMatrixᵀ (leaderInputMatrix leaders d ℝ) := by
  simp only [isStronglyStructurallyObservable_iff W leaders,
    isObservable_transpose_iff_isControllable]

/-- When every admissible graph in $W$ is symmetric undirected, strong structural observability
coincides with strong structural controllability of $W$. -/
theorem isStronglyStructurallyObservable_iff_isStronglyStructurallyControllable
    (W : WeightFamily V d) (leaders : Fin m → V)
    (hsym : ∀ w : W.Index, (W.graphs w).IsSymmetricUndirected) :
    IsStronglyStructurallyObservable W leaders ↔
      IsStronglyStructurallyControllable W leaders := by
  rw [isStronglyStructurallyObservable_iff_forall_dual_isControllable W leaders,
    isStronglyStructurallyControllable_iff W leaders]
  refine forall_congr' fun w ↦ ?_
  rw [MatrixWeightedGraph.laplacianMatrix_transpose_eq_of_isSymmetricUndirected (hsym w)]

/-- When every admissible graph in $W$ is weight-balanced, strong structural observability of $W$
is equivalent to strong structural controllability of the transposed weight family $W^T$. -/
theorem isStronglyStructurallyObservable_iff_transpose
    (W : WeightFamily V d) (leaders : Fin m → V)
    (hbal : ∀ w : W.Index, (W.graphs w).IsWeightBalanced) :
    IsStronglyStructurallyObservable W leaders ↔
      IsStronglyStructurallyControllable W.transpose leaders := by
  rw [isStronglyStructurallyObservable_iff_forall_dual_isControllable W leaders,
    isStronglyStructurallyControllable_iff W.transpose leaders]
  refine forall_congr' fun w ↦ ?_
  rw [MatrixWeightedGraph.laplacianMatrix_transpose_eq_transpose_laplacianMatrix (hbal w)]
  rfl

/-- If an admissible weight selection $w_0$ is weight-balanced and admits an equitable partition
$\pi$ of $G_{w_0}^T$ in which every leader is a singleton cell, then the dual strong structural
controllable subspace is contained in $\mathrm{im}(P(\pi))$. -/
theorem dualStrongStructuralControllableSubspace_le_range_charMatrix
    (W : WeightFamily V d) (leaders : Fin m → V)
    (w₀ : W.Index) (hbal : (W.graphs w₀).IsWeightBalanced)
    (π : GraphPartition V k) (hπ : IsEquitablePartition (W.graphs w₀).transpose π)
    (hsingle : ∀ l : Fin m, π.IsSingletonCell (leaders l)) :
    dualStrongStructuralControllableSubspace W leaders ≤
      LinearMap.range (π.charMatrix d ℝ).mulVecLin := by
  refine le_trans (iInf_le _ w₀) ?_
  rw [MatrixWeightedGraph.laplacianMatrix_transpose_eq_transpose_laplacianMatrix hbal]
  exact controllableSubspace_le_range_charMatrix_of_ep
    (W.graphs w₀).transpose leaders π hπ hsingle

/-- Under the hypotheses of `dualStrongStructuralControllableSubspace_le_range_charMatrix`, the
unobservable subspace of $(L_{w_0}, M^T)$ has dimension at least $(|V| - k) d$ (and hence so does
the strong structural unobservable subspace). -/
theorem finrank_unobservableSubmodule_ge_of_ep
    (W : WeightFamily V d) (leaders : Fin m → V)
    (w₀ : W.Index) (hbal : (W.graphs w₀).IsWeightBalanced)
    (π : GraphPartition V k) (hπ : IsEquitablePartition (W.graphs w₀).transpose π)
    (hsingle : ∀ l : Fin m, π.IsSingletonCell (leaders l)) :
    Module.finrank ℝ
      (Matrix.unobservableSubmodule (W.graphs w₀).laplacianMatrix
        (leaderInputMatrix leaders d ℝ)ᵀ) ≥ (Fintype.card V - k) * d := by
  have hsum := finrank_unobservableSubmodule_transpose_add_controllabilityRank
    (W.graphs w₀).laplacianMatrix (leaderInputMatrix leaders d ℝ)
  rw [Fintype.card_prod, Fintype.card_fin] at hsum
  have hle_sub :
      Matrix.controllabilitySubspace (W.graphs w₀).laplacianMatrixᵀ
        (leaderInputMatrix leaders d ℝ) ≤
      LinearMap.range (π.charMatrix d ℝ).mulVecLin := by
    rw [MatrixWeightedGraph.laplacianMatrix_transpose_eq_transpose_laplacianMatrix hbal]
    exact controllableSubspace_le_range_charMatrix_of_ep
      (W.graphs w₀).transpose leaders π hπ hsingle
  have hrank_le :
      Matrix.controllabilityRank (W.graphs w₀).laplacianMatrixᵀ
        (leaderInputMatrix leaders d ℝ) ≤ k * d := by
    rw [Matrix.controllabilityRank_def]
    calc
      Module.finrank ℝ
          (Matrix.controllabilitySubspace (W.graphs w₀).laplacianMatrixᵀ
            (leaderInputMatrix leaders d ℝ))
        ≤ Module.finrank ℝ (LinearMap.range (π.charMatrix d ℝ).mulVecLin) :=
          Submodule.finrank_mono hle_sub
      _ ≤ Module.finrank ℝ (Fin k × Fin d → ℝ) :=
          LinearMap.finrank_range_le _
      _ = k * d := by
          simp [Fintype.card_prod]
  rw [ge_iff_le, Nat.sub_mul]
  omega

/-- Under the hypotheses of `dualStrongStructuralControllableSubspace_le_range_charMatrix`, the
strong structural unobservable subspace also has dimension at least $(|V| - k) d$. -/
theorem finrank_strongStructuralUnobservableSubspace_ge_of_ep
    (W : WeightFamily V d) (leaders : Fin m → V)
    (w₀ : W.Index) (hbal : (W.graphs w₀).IsWeightBalanced)
    (π : GraphPartition V k) (hπ : IsEquitablePartition (W.graphs w₀).transpose π)
    (hsingle : ∀ l : Fin m, π.IsSingletonCell (leaders l)) :
    Module.finrank ℝ (strongStructuralUnobservableSubspace W leaders) ≥
      (Fintype.card V - k) * d := by
  have hle :
      Matrix.unobservableSubmodule (W.graphs w₀).laplacianMatrix
          (leaderInputMatrix leaders d ℝ)ᵀ ≤
        strongStructuralUnobservableSubspace W leaders :=
    le_iSup (fun w : W.Index ↦
      Matrix.unobservableSubmodule (W.graphs w).laplacianMatrix
        (leaderInputMatrix leaders d ℝ)ᵀ) w₀
  exact le_trans
    (finrank_unobservableSubmodule_ge_of_ep W leaders w₀ hbal π hπ hsingle)
    (Submodule.finrank_mono hle)

/-- Concrete non-vacuity witness on a 3-vertex, 2-dimensional matrix-weighted star network
($K_{1,2}$ with $2 \times 2$ identity edge blocks and leader at vertex $0$): the network is
weight-balanced, admits the nontrivial equitable partition $\{\{0\}, \{1, 2\}\}$ on $G^T$
isolating the leader as a singleton cell, and has unobservable dimension at least $(3 - 2) \cdot 2
= 2$. -/
theorem exists_weightBalanced_transpose_ep_unobservable_bound :
    ∃ (W : WeightFamily.{0, 0} (Fin 3) 2) (leaders : Fin 1 → Fin 3) (w₀ : W.Index)
      (π : GraphPartition (Fin 3) 2),
      (W.graphs w₀).IsWeightBalanced ∧
      IsEquitablePartition (W.graphs w₀).transpose π ∧
      (∀ l : Fin 1, π.IsSingletonCell (leaders l)) ∧
      Module.finrank ℝ
        (Matrix.unobservableSubmodule (W.graphs w₀).laplacianMatrix
          (leaderInputMatrix leaders 2 ℝ)ᵀ) ≥ 2 := by
  let G : MatrixWeightedGraph (Fin 3) 2 ℝ := {
    weight := fun i j ↦ if (i = 0 ∧ j ≠ 0) ∨ (i ≠ 0 ∧ j = 0) then 1 else 0
    weight_diag := fun i ↦ by simp
  }
  have hsym : G.IsSymmetricUndirected := by
    intro i j
    constructor
    · fin_cases i <;> fin_cases j <;> simp [G]
    · dsimp [G]
      split_ifs <;> simp
  have hbal : G.IsWeightBalanced := G.isWeightBalanced_of_isSymmetricUndirected hsym
  let π : GraphPartition (Fin 3) 2 := {
    cell := fun i ↦ if i = 0 then 0 else 1
    surjective := fun c ↦ by
      fin_cases c
      · exact ⟨0, by decide⟩
      · exact ⟨1, by decide⟩
  }
  have hπ : IsEquitablePartition G.transpose π := by
    rw [isEquitablePartition_iff_sum_cell]
    intro c₁ c₂ r s hr hs
    fin_cases c₁ <;> fin_cases c₂ <;> fin_cases r <;> fin_cases s <;>
      simp_all [π, G]
  let leaders : Fin 1 → Fin 3 := fun _ ↦ 0
  have hsingle : ∀ l : Fin 1, π.IsSingletonCell (leaders l) := by
    intro l u hu
    fin_cases u <;> simp_all [π, leaders]
  let W : WeightFamily.{0, 0} (Fin 3) 2 := ⟨Unit, ⟨()⟩, fun _ ↦ G⟩
  refine ⟨W, leaders, (), π, hbal, hπ, hsingle, ?_⟩
  simpa using finrank_unobservableSubmodule_ge_of_ep W leaders () hbal π hπ hsingle

/-- Counterexample showing that weight-balancedness is necessary for directed graph-transpose
duality (`conference_101719.tex`, line 223): on the three-vertex scalar-weighted directed graph
$0 \to 1, 0 \to 2, 1 \to 2$ with unit weights and leader `0`, $G$ is not weight-balanced,
$L(G)^T \neq L(G^T)$, system $(L(G), M^T)$ is observable, yet the edge-reversed system
$(L(G^T), M)$ is not controllable. -/
theorem exists_directed_non_weightBalanced_duality_counterexample :
    ∃ (G : MatrixWeightedGraph (Fin 3) 1 ℝ) (leaders : Fin 1 → Fin 3),
      ¬ G.IsWeightBalanced ∧
      (G.laplacianMatrix)ᵀ ≠ G.transpose.laplacianMatrix ∧
      Matrix.IsObservable G.laplacianMatrix (leaderInputMatrix leaders 1 ℝ)ᵀ ∧
      ¬ Matrix.IsControllable G.transpose.laplacianMatrix (leaderInputMatrix leaders 1 ℝ) := by
  let G : MatrixWeightedGraph (Fin 3) 1 ℝ :=
    { weight := fun i j ↦
        if (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) then 1 else 0
      weight_diag := fun i ↦ by fin_cases i <;> simp }
  let leaders : Fin 1 → Fin 3 := fun _ ↦ 0
  have hnot_bal : ¬ G.IsWeightBalanced := by
    intro hbal
    have h0 := congrFun (congrFun (hbal 0) 0) 0
    simp [G, Matrix.sum_apply, Fin.sum_univ_three] at h0
  have hne_lap : (G.laplacianMatrix)ᵀ ≠ G.transpose.laplacianMatrix :=
    mt (MatrixWeightedGraph.laplacianMatrix_transpose_eq_transpose_laplacianMatrix_iff G).mp
      hnot_bal
  have hobs : Matrix.IsObservable G.laplacianMatrix (leaderInputMatrix leaders 1 ℝ)ᵀ := by
    rw [isObservable_transpose_iff_isControllable,
      ← Matrix.controllabilityRank_eq_card_iff_isControllable,
      Matrix.controllabilityRank_eq_card_iff_subspace_eq_top,
      Matrix.controllabilitySubspace_eq_reachableSubmodule, eq_top_iff]
    intro v _
    let M := leaderInputMatrix leaders 1 ℝ
    let L := G.laplacianMatrix
    let c₀ : Fin 1 × Fin 1 → ℝ := fun _ ↦ v (0, 0) + v (1, 0) + v (2, 0)
    let c₁ : Fin 1 × Fin 1 → ℝ := fun _ ↦ (v (1, 0) - 3 * v (2, 0)) / 2
    let c₂ : Fin 1 × Fin 1 → ℝ := fun _ ↦ (v (2, 0) - v (1, 0)) / 2
    have hmem :
        (Lᵀ ^ 0 * M) *ᵥ c₀ + (Lᵀ ^ 1 * M) *ᵥ c₁ + (Lᵀ ^ 2 * M) *ᵥ c₂ ∈
          Matrix.reachableSubmodule Lᵀ M :=
      Submodule.add_mem _
        (Submodule.add_mem _
          (Matrix.pow_mul_mulVec_mem_reachableSubmodule Lᵀ M 0 c₀)
          (Matrix.pow_mul_mulVec_mem_reachableSubmodule Lᵀ M 1 c₁))
        (Matrix.pow_mul_mulVec_mem_reachableSubmodule Lᵀ M 2 c₂)
    have hv :
        (Lᵀ ^ 0 * M) *ᵥ c₀ + (Lᵀ ^ 1 * M) *ᵥ c₁ + (Lᵀ ^ 2 * M) *ᵥ c₂ = v := by
      rw [pow_zero, Matrix.one_mul, pow_one, pow_two, Matrix.mul_assoc]
      ext ⟨i, a⟩
      fin_cases a
      fin_cases i <;>
        simp [L, M, G, leaders, leaderInputMatrix_def,
          MatrixWeightedGraph.laplacianMatrix_def, MatrixWeightedGraph.degBlockMatrix_def,
          MatrixWeightedGraph.adjBlockMatrix_def, MatrixWeightedGraph.vertexDegree_eq_sum,
          Matrix.mulVec, dotProduct, Matrix.mul_apply, Function.swap, Fintype.sum_prod_type,
          Fin.sum_univ_three, c₀, c₁, c₂] <;>
        ring
    rwa [hv] at hmem
  have hnot_ctrl :
      ¬ Matrix.IsControllable G.transpose.laplacianMatrix (leaderInputMatrix leaders 1 ℝ) := by
    let S : Submodule ℝ (Fin 3 × Fin 1 → ℝ) :=
      { carrier := {x | x (1, 0) = x (2, 0)}
        add_mem' := fun hx hy ↦ by simp_all
        zero_mem' := rfl
        smul_mem' := fun c _ hx ↦ by simp_all }
    have hm : LinearMap.range (leaderInputMatrix leaders 1 ℝ).mulVecLin ≤ S := by
      rintro _ ⟨u, rfl⟩
      simp [S, Matrix.mulVec, dotProduct, leaderInputMatrix_def, leaders]
    have hinv : Submodule.map G.transpose.laplacianMatrix.mulVecLin S ≤ S := by
      rintro _ ⟨x, hx, rfl⟩
      change (G.transpose.laplacianMatrix *ᵥ x) (1, 0) =
        (G.transpose.laplacianMatrix *ᵥ x) (2, 0)
      have hx' : x (1, 0) = x (2, 0) := hx
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      simp [G, MatrixWeightedGraph.laplacianMatrix_def,
        MatrixWeightedGraph.degBlockMatrix_def, MatrixWeightedGraph.adjBlockMatrix_def,
        MatrixWeightedGraph.vertexDegree_eq_sum, Fin.sum_univ_three]
      linarith
    have hsub :
        Matrix.controllabilitySubspace G.transpose.laplacianMatrix
          (leaderInputMatrix leaders 1 ℝ) ≤ S := by
      rw [Matrix.controllabilitySubspace_eq_reachableSubmodule, Matrix.reachableSubmodule_def]
      refine iSup_le fun t ↦ ?_
      induction t with
      | zero => simpa using hm
      | succ t ih =>
        rintro _ ⟨u, rfl⟩
        have hpow :
            G.transpose.laplacianMatrix ^ (t + 1) * leaderInputMatrix leaders 1 ℝ =
              G.transpose.laplacianMatrix *
                (G.transpose.laplacianMatrix ^ t * leaderInputMatrix leaders 1 ℝ) := by
          rw [pow_succ', Matrix.mul_assoc]
        simp only [mulVecLin_apply] at ih ⊢
        rw [hpow, ← Matrix.mulVec_mulVec]
        exact hinv ⟨_, ih ⟨u, rfl⟩, rfl⟩
    intro hctrl
    rw [← Matrix.controllabilityRank_eq_card_iff_isControllable,
      Matrix.controllabilityRank_eq_card_iff_subspace_eq_top] at hctrl
    have hmem : Pi.single (1, 0) (1 : ℝ) ∈ S := by
      rw [hctrl] at hsub
      exact hsub trivial
    have h12 : (Pi.single (1, 0) (1 : ℝ) : Fin 3 × Fin 1 → ℝ) (1, 0) =
        (Pi.single (1, 0) (1 : ℝ) : Fin 3 × Fin 1 → ℝ) (2, 0) := hmem
    simp at h12
  exact ⟨G, leaders, hnot_bal, hne_lap, hobs, hnot_ctrl⟩

end StrongStructuralObservability

end

end Papers.arxiv_2204_11483

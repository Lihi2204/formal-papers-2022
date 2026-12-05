module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ufuk Sevim and Leyla Goren-Sumer, "Consensus of Double Integrator Multiagent Systems under
Nonuniform Sampling and Changing Topology", arXiv:2212.02922 (2022-12-06),
https://arxiv.org/abs/2212.02922. Original paper copyright © 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.Digraph.RootedForest
public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import PaperLib.Combinatorics.MatrixTree.DirectedLaplacian
public import PaperLib.LinearAlgebra.Matrix.ConsensusProjection

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Gershgorin

/-!
# Directed Graph Laplacians, Spanning Trees, and Disagreement Spectra

Formalizes the graph-theoretic preliminaries and Laplacian spectral properties for multiagent
network topologies from Section 2.1 of Ufuk Sevim and Leyla Goren-Sumer, *Consensus of Double
Integrator Multiagent Systems under Nonuniform Sampling and Changing Topology*
(`arXiv:2212.02922v1`):

1. **Simple weighted directed graphs and in-degrees**: `IsSimpleWeightedGraph`, incoming
   information-flow neighbor sets `neighborFinset`, and weighted in-degrees `inDegree`, identifying
   the paper's Laplacian $L = D - W$ directly with `W.outLaplacian`.
2. **Directed spanning trees and support multigraphs**: `HasDirectedSpanningTree`,
   `supportMultigraph`, `supportWeight`, `outLaplacianMatrix_supportMultigraph_eq`, and the bridge
   `hasDirectedSpanningTree_iff_exists_isInArborescence` between rooted spanning trees in
   `W.supportDigraph.reverse` and rooted in-arborescences of `supportMultigraph W`.
3. **Laplacian spectrum, Gershgorin disc, and simple zero eigenvalue**: `outLaplacian_mulVec_one`,
   `zero_mem_spectrum_outLaplacian`, `zero_mem_spectrum_complex_outLaplacian`,
   `gershgorin_eigenvalues_outLaplacian`, `re_pos_of_mem_spectrum_outLaplacian_of_ne_zero`, and the
   spanning-tree criterion `rootMultiplicity_zero_charpoly_outLaplacian_eq_one_iff` (together with
   `rootMultiplicity_zero_charpoly_complex_outLaplacian_eq_one_iff`).
4. **Balanced (symmetric) graphs and disagreement-reduced eigenvalues**:
   `isHermitian_outLaplacian_of_isSymm`, `isSymm_outLaplacian_posSemidef`,
   `hasDirectedSpanningTree_iff_isStronglyConnected_of_isSymm`,
   `secondSmallestEigenvalue_pos_of_hasDirectedSpanningTree`, `posDef_reduced_outLaplacian`, and
   `eigenvalues_reduced_outLaplacian_mem_Icc`.
5. **Non-vacuity and sharpness witnesses on `Fin 3`**: `directedPath3_witness`,
   `disconnectedBalanced3_witness`, and `undirectedCycle3_consensus_witness`.

## Main declarations

- `IsSimpleWeightedGraph`, `neighborFinset`, `inDegree`, `inDegree_eq_outWeight`,
  `diagonal_inDegree_sub_eq_outLaplacian`
- `HasDirectedSpanningTree`, `supportMultigraph`, `supportWeight`,
  `outLaplacianMatrix_supportMultigraph_eq`,
  `hasDirectedSpanningTree_iff_exists_isInArborescence`
- `outLaplacian_mulVec_one`, `zero_mem_spectrum_outLaplacian`,
  `zero_mem_spectrum_complex_outLaplacian`, `gershgorin_eigenvalues_outLaplacian`,
  `re_pos_of_mem_spectrum_outLaplacian_of_ne_zero`
- `rootMultiplicity_zero_charpoly_outLaplacian_eq_one_iff`,
  `rootMultiplicity_zero_charpoly_complex_outLaplacian_eq_one_iff`
- `isHermitian_outLaplacian_of_isSymm`, `isSymm_outLaplacian_posSemidef`,
  `hasDirectedSpanningTree_iff_isStronglyConnected_of_isSymm`,
  `secondSmallestEigenvalue_pos_of_hasDirectedSpanningTree`, `posDef_reduced_outLaplacian`,
  `eigenvalues_reduced_outLaplacian_mem_Icc`
- `directedPath3`, `directedPath3_witness`, `disconnectedBalanced3`,
  `disconnectedBalanced3_witness`, `undirectedCycle3_consensus_witness`

## Source correspondence

- `preliminaries.tex` (Section 2.1, lines 3–13):
  - Simple weighted topology graphs $G = (V, E)$, neighbor sets $\mathcal{N}_i$, weighted
    in-degrees $d_i = \sum_{j \in \mathcal{N}_i} w_{ij}$, and $L = D - W$ (lines 3–9):
    `IsSimpleWeightedGraph`, `neighborFinset`, `inDegree`, `inDegree_eq_outWeight`,
    `diagonal_inDegree_sub_eq_outLaplacian`.
  - Directed spanning trees where information flows from the root along edges $(v_i, v_j) \in E$
    encoding $j \to i$ (line 5): `HasDirectedSpanningTree`, `supportMultigraph`, `supportWeight`,
    `hasDirectedSpanningTree_iff_exists_isInArborescence`.
  - $L \mathbf{1} = 0$, $0 \in \sigma(L)$, Gershgorin disc $|z - d_{\max}| \le d_{\max}$, and
    $\mathrm{Re}(\lambda) \ge 0$ (line 9): `outLaplacian_mulVec_one`,
    `zero_mem_spectrum_outLaplacian`, `zero_mem_spectrum_complex_outLaplacian`,
    `gershgorin_eigenvalues_outLaplacian`, `re_pos_of_mem_spectrum_outLaplacian_of_ne_zero`.
  - Theorem 1 (lines 11–13, algebraic multiplicity $1$ of eigenvalue $0$ iff $G$ has a spanning
    tree): `rootMultiplicity_zero_charpoly_outLaplacian_eq_one_iff`,
    `rootMultiplicity_zero_charpoly_complex_outLaplacian_eq_one_iff`.
  - Balanced symmetric graphs $W = W^T$ (line 7, together with the disagreement-basis spectral
    bounds used in Section 3): `isHermitian_outLaplacian_of_isSymm`,
    `isSymm_outLaplacian_posSemidef`, `hasDirectedSpanningTree_iff_isStronglyConnected_of_isSymm`,
    `secondSmallestEigenvalue_pos_of_hasDirectedSpanningTree`, `posDef_reduced_outLaplacian`,
    `eigenvalues_reduced_outLaplacian_mem_Icc`.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2212_02922

/-! ### 1. Simple Weighted Graphs, Neighbor Sets, and Weighted In-Degrees -/

section SimpleWeightedGraph
variable {V : Type*}

/-- A real square matrix `W` represents a simple weighted directed graph if all weights are
nonnegative and all diagonal entries vanish (no self-loops). -/
def IsSimpleWeightedGraph (W : Matrix V V ℝ) : Prop :=
  W.IsNonnegWeightMatrix ∧ ∀ i, W i i = 0

/-- Definitional unfolding of `IsSimpleWeightedGraph`. -/
theorem isSimpleWeightedGraph_def (W : Matrix V V ℝ) :
    IsSimpleWeightedGraph W ↔ W.IsNonnegWeightMatrix ∧ ∀ i, W i i = 0 := Iff.rfl

@[grind =]
theorem isSimpleWeightedGraph_iff {W : Matrix V V ℝ} :
    IsSimpleWeightedGraph W ↔ W.IsNonnegWeightMatrix ∧ ∀ i, W i i = 0 := Iff.rfl

/-- Every simple weighted graph matrix has nonnegative entries. -/
theorem IsSimpleWeightedGraph.isNonnegWeightMatrix {W : Matrix V V ℝ}
    (hW : IsSimpleWeightedGraph W) : W.IsNonnegWeightMatrix := hW.1

/-- Every entry of a simple weighted graph matrix is nonnegative. -/
theorem IsSimpleWeightedGraph.apply_nonneg {W : Matrix V V ℝ} (hW : IsSimpleWeightedGraph W)
    (i j : V) : 0 ≤ W i j := hW.1.apply_nonneg i j

/-- Every diagonal entry of a simple weighted graph matrix is zero. -/
theorem IsSimpleWeightedGraph.diag_eq_zero {W : Matrix V V ℝ} (hW : IsSimpleWeightedGraph W)
    (i : V) : W i i = 0 := hW.2 i

/-- Endpoints of any positive-weight edge in a simple weighted graph are distinct. -/
theorem IsSimpleWeightedGraph.ne_of_pos {W : Matrix V V ℝ} (hW : IsSimpleWeightedGraph W)
    {i j : V} (hpos : 0 < W i j) : i ≠ j := by
  rintro rfl
  exact hpos.ne' (hW.diag_eq_zero i)

/-- The support digraph of a simple weighted graph matrix is loopless. -/
theorem IsSimpleWeightedGraph.isLoopless_supportDigraph {W : Matrix V V ℝ}
    (hW : IsSimpleWeightedGraph W) : W.supportDigraph.IsLoopless := by
  intro i hi
  rw [Matrix.supportDigraph_adj] at hi
  exact hW.ne_of_pos hi rfl

@[simp]
theorem isSimpleWeightedGraph_zero : IsSimpleWeightedGraph (0 : Matrix V V ℝ) :=
  ⟨Matrix.isNonnegWeightMatrix_zero, fun _ ↦ rfl⟩

@[simp, grind =]
theorem isSimpleWeightedGraph_transpose_iff {W : Matrix V V ℝ} :
    IsSimpleWeightedGraph Wᵀ ↔ IsSimpleWeightedGraph W := by
  simp [isSimpleWeightedGraph_iff]

/-- On a simple weighted graph, the diagonal of `W.outLaplacian` equals `W.outWeight`. -/
theorem IsSimpleWeightedGraph.outLaplacian_diag [Fintype V] [DecidableEq V] {W : Matrix V V ℝ}
    (hW : IsSimpleWeightedGraph W) (i : V) :
    W.outLaplacian i i = W.outWeight i := by
  rw [Matrix.outLaplacian_diag, hW.diag_eq_zero, sub_zero]

section FiniteNeighbors
variable [Fintype V]

/-- Incoming-information neighbor finset $\mathcal{N}_i = \{j \mid w_{ij} > 0\}$ of agent `i`,
consisting of all agents `j` with a positive-weight incoming link `j → i`. -/
noncomputable def neighborFinset (W : Matrix V V ℝ) (i : V) : Finset V :=
  @Finset.filter V (fun j ↦ 0 < W i j) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `neighborFinset`. -/
theorem neighborFinset_def (W : Matrix V V ℝ) (i : V) :
    neighborFinset W i =
      @Finset.filter V (fun j ↦ 0 < W i j) (Classical.decPred _) Finset.univ := rfl

@[simp, grind =]
theorem mem_neighborFinset {W : Matrix V V ℝ} {i j : V} :
    j ∈ neighborFinset W i ↔ 0 < W i j := by
  simp [neighborFinset_def]

@[simp, grind =]
theorem neighborFinset_zero (i : V) : neighborFinset (0 : Matrix V V ℝ) i = ∅ := by
  ext j; simp

/-- No agent lies in its own neighbor finset in a simple weighted graph. -/
theorem IsSimpleWeightedGraph.notMem_neighborFinset_self {W : Matrix V V ℝ}
    (hW : IsSimpleWeightedGraph W) (i : V) : i ∉ neighborFinset W i := by
  simp [hW.diag_eq_zero i]

/-- Weighted in-degree $d_i = \sum_{j \in \mathcal{N}_i} w_{ij}$ of agent `i`, summing the weights
of all incoming information edges `j → i`. -/
noncomputable def inDegree (W : Matrix V V ℝ) (i : V) : ℝ :=
  ∑ j ∈ neighborFinset W i, W i j

/-- Definitional unfolding of `inDegree`. -/
theorem inDegree_def (W : Matrix V V ℝ) (i : V) :
    inDegree W i = ∑ j ∈ neighborFinset W i, W i j := rfl

@[simp, grind =]
theorem inDegree_zero (i : V) : inDegree (0 : Matrix V V ℝ) i = 0 := by
  simp [inDegree_def]

/-- The weighted in-degree of any agent is nonnegative. -/
theorem inDegree_nonneg (W : Matrix V V ℝ) (i : V) : 0 ≤ inDegree W i :=
  Finset.sum_nonneg fun _ hj ↦ (mem_neighborFinset.mp hj).le

/-- When row `i` of `W` has nonnegative entries, `inDegree W i` equals the row sum `W.outWeight i`.
-/
theorem inDegree_eq_outWeight {W : Matrix V V ℝ} {i : V} (hW : ∀ j, 0 ≤ W i j) :
    inDegree W i = W.outWeight i := by
  rw [inDegree_def, Matrix.outWeight_def]
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
  rw [mem_neighborFinset, not_lt] at hj
  exact le_antisymm hj (hW j)

/-- For any nonnegative weight matrix `W`, `Matrix.diagonal (inDegree W) - W` coincides with
`W.outLaplacian`. -/
theorem diagonal_inDegree_sub_eq_outLaplacian [DecidableEq V] {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) :
    Matrix.diagonal (inDegree W) - W = W.outLaplacian := by
  rw [Matrix.outLaplacian_def]
  congr 2
  ext i
  exact inDegree_eq_outWeight (hW.apply_nonneg i)

end FiniteNeighbors
end SimpleWeightedGraph

/-! ### 2. Directed Spanning Trees and Support Multigraphs -/

section DirectedSpanningTree
variable {V : Type*}

/-- A weighted graph `W` has a directed spanning tree if its information-flow digraph
`W.supportDigraph.reverse` (where `j → i` iff `0 < W i j`) contains a spanning rooted tree. -/
def HasDirectedSpanningTree (W : Matrix V V ℝ) : Prop :=
  ∃ T ≤ W.supportDigraph.reverse, T.IsRootedTree

/-- Definitional unfolding of `HasDirectedSpanningTree`. -/
theorem hasDirectedSpanningTree_def (W : Matrix V V ℝ) :
    HasDirectedSpanningTree W ↔ ∃ T ≤ W.supportDigraph.reverse, T.IsRootedTree := Iff.rfl

@[grind =]
theorem hasDirectedSpanningTree_iff {W : Matrix V V ℝ} :
    HasDirectedSpanningTree W ↔ ∃ T ≤ W.supportDigraph.reverse, T.IsRootedTree := Iff.rfl

/-- Existence of a directed spanning tree forces the vertex type `V` to be nonempty. -/
theorem HasDirectedSpanningTree.nonempty {W : Matrix V V ℝ} (h : HasDirectedSpanningTree W) :
    Nonempty V := by
  obtain ⟨T, -, hT⟩ := h
  exact hT.isOrientedTree.connected_toSimpleGraphInclusive.nonempty

/-- Support directed multigraph of `W` on vertex type `V`, with edge type
`{p : V × V // 0 < W p.1 p.2}`, source `p.1.1`, and target `p.1.2`. -/
def supportMultigraph (W : Matrix V V ℝ) :
    DirectedMultigraph V {p : V × V // 0 < W p.1 p.2} where
  src p := p.1.1
  tgt p := p.1.2

/-- Definitional unfolding of `supportMultigraph`. -/
theorem supportMultigraph_def (W : Matrix V V ℝ) :
    supportMultigraph W = ⟨fun p ↦ p.1.1, fun p ↦ p.1.2⟩ := rfl

@[simp, grind =]
theorem supportMultigraph_src (W : Matrix V V ℝ) (p : {p : V × V // 0 < W p.1 p.2}) :
    (supportMultigraph W).src p = p.1.1 := rfl

@[simp, grind =]
theorem supportMultigraph_tgt (W : Matrix V V ℝ) (p : {p : V × V // 0 < W p.1 p.2}) :
    (supportMultigraph W).tgt p = p.1.2 := rfl

/-- Positive edge weight `W p.1.1 p.1.2` assigned to each edge `p` of `supportMultigraph W`. -/
def supportWeight (W : Matrix V V ℝ) (p : {p : V × V // 0 < W p.1 p.2}) : ℝ :=
  W p.1.1 p.1.2

/-- Definitional unfolding of `supportWeight`. -/
theorem supportWeight_def (W : Matrix V V ℝ) (p : {p : V × V // 0 < W p.1 p.2}) :
    supportWeight W p = W p.1.1 p.1.2 := rfl

@[simp, grind =]
theorem supportWeight_apply (W : Matrix V V ℝ) (p : {p : V × V // 0 < W p.1 p.2}) :
    supportWeight W p = W p.1.1 p.1.2 := rfl

/-- Every edge of `supportMultigraph W` has strictly positive `supportWeight`. -/
theorem supportWeight_pos (W : Matrix V V ℝ) (p : {p : V × V // 0 < W p.1 p.2}) :
    0 < supportWeight W p := p.2

/-- The support multigraph of a simple weighted graph is loopless. -/
theorem IsSimpleWeightedGraph.isLoopless_supportMultigraph {W : Matrix V V ℝ}
    (hW : IsSimpleWeightedGraph W) : (supportMultigraph W).IsLoopless :=
  fun e ↦ hW.ne_of_pos e.2

/-- For any nonnegative weight matrix `W`, the outgoing Laplacian matrix of `supportMultigraph W`
with weights `supportWeight W` equals `W.outLaplacian`. -/
theorem outLaplacianMatrix_supportMultigraph_eq [Fintype V] [DecidableEq V] {W : Matrix V V ℝ}
    [Fintype {p : V × V // 0 < W p.1 p.2}] (hW : W.IsNonnegWeightMatrix) :
    (supportMultigraph W).outLaplacianMatrix (supportWeight W) = W.outLaplacian := by
  ext u v
  rw [DirectedMultigraph.outLaplacianMatrix_apply, Matrix.outLaplacian_apply]
  have hout : ∑ e ∈ (supportMultigraph W).outEdges u, supportWeight W e = W.outWeight u := by
    rw [← inDegree_eq_outWeight (hW.apply_nonneg u), inDegree_def]
    refine Finset.sum_bij (fun e _ ↦ e.1.2)
      (fun e he ↦ by
        have hsrc : e.1.1 = u := ((supportMultigraph W).mem_outEdges u e).mp he
        exact mem_neighborFinset.mpr (hsrc ▸ e.2))
      (fun e₁ he₁ e₂ he₂ h2 ↦ Subtype.ext (Prod.ext
        ((((supportMultigraph W).mem_outEdges u e₁).mp he₁).trans
          (((supportMultigraph W).mem_outEdges u e₂).mp he₂).symm) h2))
      (fun j hj ↦ ⟨⟨(u, j), mem_neighborFinset.mp hj⟩,
        ((supportMultigraph W).mem_outEdges u _).mpr rfl, rfl⟩)
      (fun e he ↦ by
        have hsrc : e.1.1 = u := ((supportMultigraph W).mem_outEdges u e).mp he
        simp [hsrc])
  have hfilt : ∑ e ∈ ((supportMultigraph W).outEdges u).filter
      (fun e ↦ (supportMultigraph W).tgt e = v), supportWeight W e = W u v := by
    by_cases huv : 0 < W u v
    · let e₀ : {p : V × V // 0 < W p.1 p.2} := ⟨(u, v), huv⟩
      have heq : ((supportMultigraph W).outEdges u).filter
          (fun e ↦ (supportMultigraph W).tgt e = v) = {e₀} :=
        Finset.eq_singleton_iff_unique_mem.mpr
          ⟨Finset.mem_filter.mpr ⟨((supportMultigraph W).mem_outEdges u e₀).mpr rfl, rfl⟩,
            fun e he ↦ Subtype.ext (Prod.ext
              (((supportMultigraph W).mem_outEdges u e).mp (Finset.mem_filter.mp he).1)
              (Finset.mem_filter.mp he).2)⟩
      rw [heq, Finset.sum_singleton, supportWeight_apply]
    · have hemp : ((supportMultigraph W).outEdges u).filter
          (fun e ↦ (supportMultigraph W).tgt e = v) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro e he htgt
        have hsrc : e.1.1 = u := ((supportMultigraph W).mem_outEdges u e).mp he
        have htgt' : e.1.2 = v := htgt
        exact huv (hsrc ▸ htgt' ▸ e.2)
      rw [hemp, Finset.sum_empty]
      exact (le_antisymm (not_lt.mp huv) (hW.apply_nonneg u v)).symm
  rw [hfilt]
  split_ifs with heq
  · rw [hout]
  · rfl

/-- On a finite nonempty vertex type, `W` has a directed spanning tree if and only if
`supportMultigraph W` admits a rooted in-arborescence. -/
theorem hasDirectedSpanningTree_iff_exists_isInArborescence [Finite V] [Nonempty V]
    {W : Matrix V V ℝ} :
    HasDirectedSpanningTree W ↔
      ∃ r : V, ∃ T : Finset {p : V × V // 0 < W p.1 p.2},
        (supportMultigraph W).IsInArborescence r T := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  constructor
  · rintro ⟨D, hDle, hDtree⟩
    obtain ⟨r, ⟨_, hr_reach⟩, -⟩ := hDtree.existsUnique_root
    let T : Finset {p : V × V // 0 < W p.1 p.2} :=
      Finset.univ.filter fun e ↦ D.Adj e.1.2 e.1.1
    refine ⟨r, T, (DirectedMultigraph.isInArborescence_iff_card_and_reaches _ r T).mpr ⟨?_, ?_⟩⟩
    · have hcardT : T.card = D.arcCount := by
        rw [Digraph.arcCount_eq_card_filter]
        refine Finset.card_bij (fun e _ ↦ (e.1.2, e.1.1))
          (fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩)
          (fun e₁ _ e₂ _ h ↦ Subtype.ext (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1))
          (fun q hq ↦ ?_)
        have hadj : D.Adj q.1 q.2 := (Finset.mem_filter.mp hq).2
        have hpos : 0 < W q.2 q.1 := hDle hadj
        exact ⟨⟨(q.2, q.1), hpos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
      rw [hcardT]
      exact hDtree.arcCount_add_one_eq_card
    · intro v
      induction hr_reach v with
      | refl => exact DirectedMultigraph.ReachesIn.refl _ T r
      | @tail a b _ hab ih =>
        let e : {p : V × V // 0 < W p.1 p.2} := ⟨(b, a), hDle hab⟩
        have he : e ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
        exact (DirectedMultigraph.ReachesIn.single (G := supportMultigraph W) he).trans ih
  · rintro ⟨r, T, hT⟩
    obtain ⟨hno_r, huniq, hnocyc⟩ :=
      (DirectedMultigraph.isInArborescence_iff_no_cycle _ r T).mp hT
    let D : Digraph V := ⟨fun u v ↦ ∃ e ∈ T, e.1 = (v, u)⟩
    have hDle : D ≤ W.supportDigraph.reverse := by
      rintro u v ⟨e, _, he⟩
      change 0 < W v u
      have hpos := e.2
      rwa [he] at hpos
    have hDor : D.IsOriented := by
      rintro u v ⟨e₁, he₁, h₁⟩ ⟨e₂, he₂, h₂⟩
      have hs₁ : (supportMultigraph W).src e₁ = v := by simp [h₁]
      have ht₁ : (supportMultigraph W).tgt e₁ = u := by simp [h₁]
      have hs₂ : (supportMultigraph W).src e₂ = u := by simp [h₂]
      have ht₂ : (supportMultigraph W).tgt e₂ = v := by simp [h₂]
      exact hnocyc v (Relation.TransGen.tail (.single ⟨e₁, he₁, hs₁, ht₁⟩) ⟨e₂, he₂, hs₂, ht₂⟩)
    have hDarc : D.arcCount = T.card := by
      rw [Digraph.arcCount_eq_card_filter]
      refine (Finset.card_bij (fun e _ ↦ (e.1.2, e.1.1))
        (fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, by ext <;> rfl⟩)
        (fun e₁ _ e₂ _ h ↦ Subtype.ext (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1))
        (fun q hq ↦ ?_)).symm
      obtain ⟨e, he, heq⟩ := (Finset.mem_filter.mp hq).2
      exact ⟨e, he, by rw [heq]⟩
    have hreach_r : ∀ v : V, D.toSimpleGraphInclusive.Reachable v r := by
      intro v
      have hvr := hT.2.2 v
      induction hvr using Relation.ReflTransGen.head_induction_on with
      | refl => exact SimpleGraph.Reachable.refl r
      | @head a b hstep _ ih =>
        rcases hstep with ⟨e, he, hs, ht⟩
        have hadjD : D.Adj b a := ⟨e, he, Prod.ext hs ht⟩
        have hadjG : D.toSimpleGraphInclusive.Adj a b :=
          ⟨(hDor.isLoopless.ne_of_adj hadjD).symm, .inr hadjD⟩
        exact hadjG.reachable.trans ih
    have hconn : D.toSimpleGraphInclusive.Connected :=
      ⟨fun u v ↦ (hreach_r u).trans (hreach_r v).symm⟩
    have horient : D.IsOrientationOf D.toSimpleGraphInclusive := ⟨hDor, rfl⟩
    have hcard_edge : Nat.card D.toSimpleGraphInclusive.edgeSet + 1 = Nat.card V := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
        ← horient.arcCount_eq_card_edgeFinset, hDarc, hT.card_eq_card_sub_one]
    have hGtree : D.toSimpleGraphInclusive.IsTree :=
      SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, hcard_edge⟩
    refine ⟨D, hDle, ⟨hDor, hGtree⟩, fun v u₁ hu₁ u₂ hu₂ ↦ ?_⟩
    rcases hu₁ with ⟨e₁, he₁, h₁⟩
    rcases hu₂ with ⟨e₂, he₂, h₂⟩
    have hs₁ : (supportMultigraph W).src e₁ = v := by simp [h₁]
    have hs₂ : (supportMultigraph W).src e₂ = v := by simp [h₂]
    have hvr : v ≠ r := hs₁ ▸ hno_r e₁ he₁
    have he12 : e₁ = e₂ := (huniq v hvr).unique ⟨he₁, hs₁⟩ ⟨he₂, hs₂⟩
    have hp : (v, u₁) = (v, u₂) := h₁.symm.trans ((congrArg Subtype.val he12).trans h₂)
    exact (Prod.mk.inj hp).2

end DirectedSpanningTree

/-! ### 3. Laplacian Eigenvalues, Gershgorin Disc, and Algebraic Multiplicity of Zero -/

section SpectrumAndMultiplicity
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The all-ones vector `1 : V → ℝ` lies in the right kernel of `W.outLaplacian`. -/
@[simp]
theorem outLaplacian_mulVec_one (W : Matrix V V ℝ) :
    W.outLaplacian *ᵥ (1 : V → ℝ) = 0 :=
  W.outLaplacian_mulVec_const 1

/-- On a nonempty finite vertex set, `0` belongs to the real spectrum of `W.outLaplacian`. -/
theorem zero_mem_spectrum_outLaplacian [Nonempty V] (W : Matrix V V ℝ) :
    (0 : ℝ) ∈ spectrum ℝ W.outLaplacian := by
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum,
    Module.End.hasEigenvalue_iff]
  intro hbot
  have hmem : (1 : V → ℝ) ∈ Module.End.eigenspace W.outLaplacian.toLin' 0 := by
    rw [Module.End.mem_eigenspace_iff, zero_smul, Matrix.toLin'_apply]
    exact outLaplacian_mulVec_one W
  rw [hbot, Submodule.mem_bot] at hmem
  exact one_ne_zero (congrFun hmem (Classical.arbitrary V))

/-- On a nonempty finite vertex set, `0` belongs to the complex spectrum of
`W.outLaplacian.map Complex.ofReal`. -/
theorem zero_mem_spectrum_complex_outLaplacian [Nonempty V] (W : Matrix V V ℝ) :
    (0 : ℂ) ∈ spectrum ℂ (W.outLaplacian.map Complex.ofReal) := by
  have hr : Polynomial.IsRoot W.outLaplacian.charpoly 0 :=
    Matrix.mem_spectrum_iff_isRoot_charpoly.mp (zero_mem_spectrum_outLaplacian W)
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly]
  have hmap : W.outLaplacian.map Complex.ofReal = W.outLaplacian.map (algebraMap ℝ ℂ) := rfl
  rw [hmap, Matrix.charpoly_map]
  simpa using hr.map (algebraMap ℝ ℂ)

/-- **Gershgorin disc bound for graph Laplacians**: on a nonempty finite simple weighted graph `W`,
every complex eigenvalue `z` of `W.outLaplacian` lies in the closed disc of center `dmax` and
radius `dmax` (where `dmax` is the maximum weighted in-degree) and has nonnegative real part. -/
theorem gershgorin_eigenvalues_outLaplacian [Nonempty V] {W : Matrix V V ℝ}
    (hW : IsSimpleWeightedGraph W) {z : ℂ}
    (hz : z ∈ spectrum ℂ (W.outLaplacian.map Complex.ofReal)) :
    z ∈ Metric.closedBall
        ((Finset.univ.sup' Finset.univ_nonempty W.outWeight : ℝ) : ℂ)
        (Finset.univ.sup' Finset.univ_nonempty W.outWeight) ∧
      0 ≤ z.re := by
  let Lℂ : Matrix V V ℂ := W.outLaplacian.map Complex.ofReal
  let dmax : ℝ := Finset.univ.sup' Finset.univ_nonempty W.outWeight
  have heig : Module.End.HasEigenvalue (Matrix.toLin' Lℂ) z := by
    rw [Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.spectrum_toLin']
    exact hz
  obtain ⟨k, hk⟩ := eigenvalue_mem_ball heig
  have hkk : Lℂ k k = (W.outWeight k : ℂ) := by
    change Complex.ofReal (W.outLaplacian k k) = _
    rw [hW.outLaplacian_diag k]
  have hrad : ∑ j ∈ Finset.univ.erase k, ‖Lℂ k j‖ = W.outWeight k := by
    have hsum : ∑ j ∈ Finset.univ.erase k, ‖Lℂ k j‖ = ∑ j ∈ Finset.univ.erase k, W k j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hj).1.symm
      simp only [Lℂ, Matrix.map_apply, Matrix.outLaplacian_apply_of_ne W hkj, Complex.ofReal_neg,
        norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hW.apply_nonneg k j)]
    rw [hsum, Finset.sum_erase_eq_sub (Finset.mem_univ k), ← Matrix.outWeight_def,
      hW.diag_eq_zero k, sub_zero]
  rw [hkk, hrad, Metric.mem_closedBall, Complex.dist_eq] at hk
  have hdk_le : W.outWeight k ≤ dmax := Finset.le_sup' W.outWeight (Finset.mem_univ k)
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_closedBall, Complex.dist_eq]
    have hsplit : z - (dmax : ℂ) =
        (z - (W.outWeight k : ℂ)) - ((dmax - W.outWeight k : ℝ) : ℂ) := by
      push_cast; ring
    have hdiff_norm : ‖((dmax - W.outWeight k : ℝ) : ℂ)‖ = dmax - W.outWeight k := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hdk_le)]
    rw [hsplit]
    calc ‖(z - (W.outWeight k : ℂ)) - ((dmax - W.outWeight k : ℝ) : ℂ)‖
        ≤ ‖z - (W.outWeight k : ℂ)‖ + ‖((dmax - W.outWeight k : ℝ) : ℂ)‖ := norm_sub_le _ _
      _ ≤ W.outWeight k + (dmax - W.outWeight k) := by linarith [hk, hdiff_norm]
      _ = dmax := by ring
  · have hre : W.outWeight k - z.re ≤ ‖z - (W.outWeight k : ℂ)‖ := by
      have h1 : ((W.outWeight k : ℂ) - z).re ≤ ‖(W.outWeight k : ℂ) - z‖ :=
        (le_abs_self _).trans (Complex.abs_re_le_norm _)
      rwa [Complex.sub_re, Complex.ofReal_re, norm_sub_rev] at h1
    linarith

/-- Every nonzero complex eigenvalue of the Laplacian of a nonempty finite simple weighted graph
has strictly positive real part. -/
theorem re_pos_of_mem_spectrum_outLaplacian_of_ne_zero [Nonempty V] {W : Matrix V V ℝ}
    (hW : IsSimpleWeightedGraph W) {z : ℂ}
    (hz : z ∈ spectrum ℂ (W.outLaplacian.map Complex.ofReal)) (hne : z ≠ 0) :
    0 < z.re := by
  obtain ⟨hball, hre_nonneg⟩ := gershgorin_eigenvalues_outLaplacian hW hz
  let dmax : ℝ := Finset.univ.sup' Finset.univ_nonempty W.outWeight
  have hdmax_nonneg : 0 ≤ dmax := by
    obtain ⟨i₀⟩ := ‹Nonempty V›
    exact (Matrix.outWeight_nonneg hW.apply_nonneg i₀).trans
      (Finset.le_sup' W.outWeight (Finset.mem_univ i₀))
  rw [Metric.mem_closedBall, Complex.dist_eq] at hball
  have hsq : ‖z - (dmax : ℂ)‖ ^ 2 ≤ dmax ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hball 2
  have hnorm_sq : ‖z - (dmax : ℂ)‖ ^ 2 = (z.re - dmax) ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [sq]
  have hpos_z : 0 < z.re ^ 2 + z.im ^ 2 := by
    have hns : 0 < Complex.normSq z := Complex.normSq_pos.mpr hne
    simpa [Complex.normSq_apply, sq] using hns
  nlinarith

private lemma rootMultiplicity_zero_eq_one_iff_coeff_one_ne_zero {R : Type*} [CommRing R]
    {p : Polynomial R} (h0 : p.coeff 0 = 0) :
    p.rootMultiplicity 0 = 1 ↔ p.coeff 1 ≠ 0 := by
  rw [Polynomial.rootMultiplicity_eq_natTrailingDegree']
  constructor
  · intro h1
    have hp0 : p ≠ 0 := by
      rintro rfl; simp at h1
    have htr : p.trailingCoeff ≠ 0 := Polynomial.trailingCoeff_ne_zero.mpr hp0
    rwa [Polynomial.trailingCoeff, h1] at htr
  · intro h1
    have hp0 : p ≠ 0 := fun hp ↦ h1 (by simp [hp])
    have hle : p.natTrailingDegree ≤ 1 := Polynomial.natTrailingDegree_le_of_ne_zero h1
    have hne0 : p.natTrailingDegree ≠ 0 := by
      intro ht0
      have htr : p.trailingCoeff ≠ 0 := Polynomial.trailingCoeff_ne_zero.mpr hp0
      rw [Polynomial.trailingCoeff, ht0, h0] at htr
      exact htr rfl
    omega

/-- Necessary and sufficient directed spanning-tree criterion for simplicity of the zero Laplacian
eigenvalue: on a nonempty finite simple weighted graph `W`, `0` is a root of multiplicity `1` of
`W.outLaplacian.charpoly` if and only if `W` has a directed spanning tree. -/
theorem rootMultiplicity_zero_charpoly_outLaplacian_eq_one_iff [Nonempty V] {W : Matrix V V ℝ}
    (hW : IsSimpleWeightedGraph W) :
    W.outLaplacian.charpoly.rootMultiplicity 0 = 1 ↔ HasDirectedSpanningTree W := by
  classical
  let G := supportMultigraph W
  let w := supportWeight W
  have hLap : W.outLaplacian = G.outLaplacianMatrix w :=
    (outLaplacianMatrix_supportMultigraph_eq hW.isNonnegWeightMatrix).symm
  have hdet0 : W.outLaplacian.det = 0 := by
    rw [hLap]
    exact G.det_outLaplacianMatrix_eq_zero w
  have hcoeff0 : W.outLaplacian.charpoly.coeff 0 = 0 := by
    have hsign := Matrix.det_eq_sign_charpoly_coeff W.outLaplacian
    rw [hdet0] at hsign
    exact (mul_eq_zero.mp hsign.symm).resolve_left (pow_ne_zero _ (by norm_num))
  rw [rootMultiplicity_zero_eq_one_iff_coeff_one_ne_zero hcoeff0, hLap,
    G.coeff_one_charpoly_outLaplacianMatrix w, mul_ne_zero_iff,
    and_iff_right (pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0)),
    hasDirectedSpanningTree_iff_exists_isInArborescence]
  have hprod_pos : ∀ T : Finset {p : V × V // 0 < W p.1 p.2}, 0 < ∏ e ∈ T, w e :=
    fun T ↦ Finset.prod_pos fun e _ ↦ supportWeight_pos W e
  have harb_nonneg : ∀ r : V, 0 ≤ G.arborescenceWeightSum w r := fun r ↦ by
    rw [DirectedMultigraph.arborescenceWeightSum_def]
    exact Finset.sum_nonneg fun T _ ↦ (hprod_pos T).le
  constructor
  · intro hsum_ne
    obtain ⟨r, -, hr_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
    rw [DirectedMultigraph.arborescenceWeightSum_def] at hr_ne
    obtain ⟨T, hTmem, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hr_ne
    exact ⟨r, T, (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hTmem |>.2⟩
  · rintro ⟨r, T, hT⟩
    have hTmem : T ∈ @Finset.filter _ (G.IsInArborescence r) (Classical.decPred _) Finset.univ :=
      (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ T, hT⟩
    have hr_pos : 0 < G.arborescenceWeightSum w r := by
      rw [DirectedMultigraph.arborescenceWeightSum_def]
      exact (hprod_pos T).trans_le
        (Finset.single_le_sum (fun T' _ ↦ (hprod_pos T').le) hTmem)
    have hsum_pos : 0 < ∑ r' : V, G.arborescenceWeightSum w r' :=
      hr_pos.trans_le (Finset.single_le_sum (fun r' _ ↦ harb_nonneg r') (Finset.mem_univ r))
    exact hsum_pos.ne'

/-- Complex characteristic-polynomial form of the spanning-tree criterion: `0` has algebraic
multiplicity `1` in `(W.outLaplacian.map Complex.ofReal).charpoly` if and only if `W` has a
directed spanning tree. -/
theorem rootMultiplicity_zero_charpoly_complex_outLaplacian_eq_one_iff [Nonempty V]
    {W : Matrix V V ℝ} (hW : IsSimpleWeightedGraph W) :
    (W.outLaplacian.map Complex.ofReal).charpoly.rootMultiplicity 0 = 1 ↔
      HasDirectedSpanningTree W := by
  have hmap : W.outLaplacian.map Complex.ofReal = W.outLaplacian.map (algebraMap ℝ ℂ) := rfl
  rw [hmap, Matrix.charpoly_map]
  have hrm := Polynomial.eq_rootMultiplicity_map (p := W.outLaplacian.charpoly)
    (RingHom.injective (algebraMap ℝ ℂ)) 0
  rw [map_zero] at hrm
  rw [← hrm]
  exact rootMultiplicity_zero_charpoly_outLaplacian_eq_one_iff hW

end SpectrumAndMultiplicity

/-! ### 4. Balanced (Symmetric) Graphs and Disagreement-Reduced Eigenvalues -/

section BalancedGraphs
variable {V κ : Type*}

/-- For a symmetric (balanced) weight matrix `W`, `W.outLaplacian` is Hermitian. -/
theorem isHermitian_outLaplacian_of_isSymm [Fintype V] [DecidableEq V] {W : Matrix V V ℝ}
    (hsymm : W.IsSymm) : W.outLaplacian.IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr ((Matrix.isSymm_outLaplacian_iff W).mpr hsymm)

/-- For a symmetric simple weighted graph `W`, `W.outLaplacian` is positive semidefinite. -/
theorem isSymm_outLaplacian_posSemidef [Fintype V] [DecidableEq V] {W : Matrix V V ℝ}
    (hW : IsSimpleWeightedGraph W) (hsymm : W.IsSymm) :
    W.outLaplacian.PosSemidef :=
  Matrix.symOutLaplacian_eq_of_isSymm hsymm ▸
    Matrix.posSemidef_symOutLaplacian_of_isWeightBalanced hW.apply_nonneg hsymm.isWeightBalanced

/-- On a nonempty vertex set, a symmetric weight matrix `W` has a directed spanning tree if and
only if `W` is strongly connected. -/
theorem hasDirectedSpanningTree_iff_isStronglyConnected_of_isSymm [Nonempty V]
    {W : Matrix V V ℝ} (hsymm : W.IsSymm) :
    HasDirectedSpanningTree W ↔ W.IsStronglyConnected := by
  rw [hsymm.isStronglyConnected_iff_preconnected]
  constructor
  · rintro ⟨T, hTle, hTtree⟩
    have hGle : T.toSimpleGraphInclusive ≤ W.supportDigraph.toSimpleGraphInclusive := by
      rw [← Digraph.toSimpleGraphInclusive_reverse W.supportDigraph,
        Digraph.toSimpleGraphInclusive_le_iff]
      intro u v ⟨huv, hne⟩
      exact ⟨hne, .inl (hTle huv)⟩
    exact hTtree.isOrientedTree.connected_toSimpleGraphInclusive.preconnected.mono hGle
  · intro hpre
    have hconn : W.supportDigraph.toSimpleGraphInclusive.Connected := ⟨hpre⟩
    obtain ⟨H, hHle, hHtree⟩ := hconn.exists_isTree_le
    obtain ⟨r₀⟩ := ‹Nonempty V›
    classical
    let p : ∀ v : V, H.Walk r₀ v := fun v ↦ Classical.choose (hHtree.existsUnique_path r₀ v)
    have hp : ∀ v : V, (p v).IsPath :=
      fun v ↦ (Classical.choose_spec (hHtree.existsUnique_path r₀ v)).1
    have hp_uniq : ∀ (v : V) (q : H.Walk r₀ v), q.IsPath → q = p v :=
      fun v q hq ↦ (Classical.choose_spec (hHtree.existsUnique_path r₀ v)).2 q hq
    let T : Digraph V := ⟨fun u v ↦ H.Adj u v ∧ (p u).length < (p v).length⟩
    have hTle : T ≤ W.supportDigraph.reverse := by
      rintro u v ⟨hadj, -⟩
      obtain ⟨_, hor⟩ := hHle hadj
      rcases hor with huv | hvu
      · change 0 < W v u
        rwa [hsymm.apply u v]
      · exact hvu
    have hTor : T.IsOriented := fun u v ⟨_, h1⟩ ⟨_, h2⟩ ↦ lt_asymm h1 h2
    have hlen_ne : ∀ {u v : V}, H.Adj u v → (p u).length ≠ (p v).length := by
      intro u v hadj heq
      by_cases hv : v ∈ (p u).support
      · have hq := hp_uniq v ((p u).takeUntil v hv) ((hp u).takeUntil hv)
        have hlt := (p u).length_takeUntil_lt_length hv hadj.ne.symm
        rw [hq] at hlt
        omega
      · have hq := hp_uniq v ((p u).concat hadj) ((hp u).concat hv hadj)
        have hlen := congrArg SimpleGraph.Walk.length hq
        rw [SimpleGraph.Walk.length_concat] at hlen
        omega
    have hTinc : T.toSimpleGraphInclusive = H := by
      ext u v
      simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
      refine ⟨fun ⟨_, h⟩ ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ h2.1.symm), fun hadj ↦ ⟨hadj.ne, ?_⟩⟩
      rcases lt_or_gt_of_ne (hlen_ne hadj) with hlt | hgt
      · exact .inl ⟨hadj, hlt⟩
      · exact .inr ⟨hadj.symm, hgt⟩
    refine ⟨T, hTle, ⟨hTor, hTinc.symm ▸ hHtree⟩, fun v u₁ ⟨hadj₁, hlt₁⟩ u₂ ⟨hadj₂, hlt₂⟩ ↦ ?_⟩
    have hmem : ∀ {u : V}, H.Adj u v → (p u).length < (p v).length → u ∈ (p v).support := by
      intro u hadj hlt
      by_contra hnot
      have hq := hp_uniq u ((p v).concat hadj.symm) ((hp v).concat hnot hadj.symm)
      have hlen := congrArg SimpleGraph.Walk.length hq
      rw [SimpleGraph.Walk.length_concat] at hlen
      omega
    have h1 := hHtree.isAcyclic.eq_penultimate_of_adj_end (hp v) hadj₁.symm (hmem hadj₁ hlt₁)
    have h2 := hHtree.isAcyclic.eq_penultimate_of_adj_end (hp v) hadj₂.symm (hmem hadj₂ hlt₂)
    exact h1.trans h2.symm

section FiniteBalanced
variable [Fintype V] [DecidableEq V]

/-- On a symmetric simple weighted graph with `2 ≤ Fintype.card V` and a directed spanning tree,
the algebraic connectivity `Matrix.secondSmallestEigenvalue` of `W.outLaplacian` is strictly
positive. -/
theorem secondSmallestEigenvalue_pos_of_hasDirectedSpanningTree
    (hcard : 2 ≤ Fintype.card V) {W : Matrix V V ℝ} (hW : IsSimpleWeightedGraph W)
    (hsymm : W.IsSymm) (htree : HasDirectedSpanningTree W) :
    0 < Matrix.secondSmallestEigenvalue (isHermitian_outLaplacian_of_isSymm hsymm) hcard := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hpsd := isSymm_outLaplacian_posSemidef hW hsymm
  have hconn := (hasDirectedSpanningTree_iff_isStronglyConnected_of_isSymm hsymm).mp htree
  have hker : ∀ x, W.outLaplacian *ᵥ x = 0 → ∀ i j, x i = x j :=
    fun _ hx ↦ (Matrix.outLaplacian_mulVec_eq_zero_iff_forall_eq hW.apply_nonneg hconn).mp hx
  exact Matrix.secondSmallestEigenvalue_pos hpsd (W.outLaplacian_mulVec_const 1) hker hcard

/-- For a symmetric simple weighted graph `W` with a directed spanning tree and any orthonormal
disagreement basis `R`, the reduced Laplacian `Rᵀ * W.outLaplacian * R` is positive definite. -/
theorem posDef_reduced_outLaplacian [Fintype κ] [DecidableEq κ] {W : Matrix V V ℝ}
    (hW : IsSimpleWeightedGraph W) (hsymm : W.IsSymm) (htree : HasDirectedSpanningTree W)
    {R : Matrix V κ ℝ} (hR : Matrix.IsDisagreementBasis R) :
    (Rᵀ * W.outLaplacian * R).PosDef := by
  have hne : Nonempty V := htree.nonempty
  have hpsd := isSymm_outLaplacian_posSemidef hW hsymm
  have hconn := (hasDirectedSpanningTree_iff_isStronglyConnected_of_isSymm hsymm).mp htree
  have hker : ∀ x, W.outLaplacian *ᵥ x = 0 → ∀ i j, x i = x j :=
    fun _ hx ↦ (Matrix.outLaplacian_mulVec_eq_zero_iff_forall_eq hW.apply_nonneg hconn).mp hx
  exact Matrix.posDef_reducedMatrix hpsd (W.outLaplacian_mulVec_const 1) hker hR

/-- For a symmetric simple weighted graph `W` on `2 ≤ Fintype.card V` agents with a directed
spanning tree and any orthonormal disagreement basis `R : Matrix V κ ℝ`, every eigenvalue of the
reduced Laplacian `Rᵀ * W.outLaplacian * R` lies in
`[Matrix.secondSmallestEigenvalue, Matrix.largestEigenvalue]`. -/
theorem eigenvalues_reduced_outLaplacian_mem_Icc [Nonempty V] [Fintype κ] [DecidableEq κ]
    (hcard : 2 ≤ Fintype.card V) {W : Matrix V V ℝ} (hW : IsSimpleWeightedGraph W)
    (hsymm : W.IsSymm) (htree : HasDirectedSpanningTree W)
    {R : Matrix V κ ℝ} (hR : Matrix.IsDisagreementBasis R) (j : κ) :
    Matrix.secondSmallestEigenvalue (isHermitian_outLaplacian_of_isSymm hsymm) hcard ≤
        (Matrix.isHermitian_reducedMatrix
          (isHermitian_outLaplacian_of_isSymm hsymm) R).eigenvalues j ∧
      (Matrix.isHermitian_reducedMatrix
          (isHermitian_outLaplacian_of_isSymm hsymm) R).eigenvalues j ≤
        Matrix.largestEigenvalue (isHermitian_outLaplacian_of_isSymm hsymm) := by
  let hL := isHermitian_outLaplacian_of_isSymm hsymm
  let hRred := Matrix.isHermitian_reducedMatrix hL R
  have hpsd := isSymm_outLaplacian_posSemidef hW hsymm
  have hconn := (hasDirectedSpanningTree_iff_isStronglyConnected_of_isSymm hsymm).mp htree
  have hker : ∀ x, W.outLaplacian *ᵥ x = 0 → ∀ i j, x i = x j :=
    fun _ hx ↦ (Matrix.outLaplacian_mulVec_eq_zero_iff_forall_eq hW.apply_nonneg hconn).mp hx
  let v : κ → ℝ := ⇑(hRred.eigenvectorBasis j)
  have hvv : v ⬝ᵥ v = 1 := by
    have hnorm : ‖hRred.eigenvectorBasis j‖ ^ 2 = 1 := by
      rw [hRred.eigenvectorBasis.orthonormal.1 j, one_pow]
    rw [PiLp.norm_sq_eq_of_L2] at hnorm
    simpa [v, dotProduct, sq] using hnorm
  have hdot : v ⬝ᵥ ((Rᵀ * W.outLaplacian * R) *ᵥ v) = hRred.eigenvalues j := by
    rw [hRred.mulVec_eigenvectorBasis j, dotProduct_smul, smul_eq_mul, hvv, mul_one]
  have hsand :=
    Matrix.reducedMatrix_rayleigh_sandwich hpsd (W.outLaplacian_mulVec_const 1) hker hcard hR v
  rw [hvv, mul_one, mul_one, hdot] at hsand
  exact hsand

end FiniteBalanced
end BalancedGraphs

/-! ### 5. Non-Vacuity and Hypothesis-Sharpness Witnesses on `Fin 3` -/

section Witnesses

/-- Weighted adjacency matrix on `Fin 3` of the directed path `2 → 1 → 0` (agent `1` receives
information from root `2`, and agent `0` receives information from agent `1`). -/
def directedPath3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) then 1 else 0

/-- Definitional unfolding of `directedPath3`. -/
theorem directedPath3_def :
    directedPath3 = Matrix.of fun i j ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) then 1 else 0 := rfl

@[simp, grind =]
theorem directedPath3_apply (i j : Fin 3) :
    directedPath3 i j = if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) then 1 else 0 := rfl

/-- Non-vacuity and asymmetry witness on `Fin 3`: `directedPath3` (`2 → 1 → 0`) is a simple
weighted graph with a directed spanning tree and simple zero Laplacian eigenvalue
(`rootMultiplicity 0 = 1`), yet is neither symmetric nor strongly connected. -/
theorem directedPath3_witness :
    IsSimpleWeightedGraph directedPath3 ∧
      HasDirectedSpanningTree directedPath3 ∧
      ¬ directedPath3.IsSymm ∧
      ¬ directedPath3.IsStronglyConnected ∧
      directedPath3.outLaplacian.charpoly.rootMultiplicity 0 = 1 := by
  have hsimple : IsSimpleWeightedGraph directedPath3 := by
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · simp only [directedPath3_apply]; split_ifs <;> norm_num
    · fin_cases i <;> simp
  have hnsymm : ¬ directedPath3.IsSymm := fun h ↦ by
    have h01 : directedPath3 1 0 = directedPath3 0 1 := h.apply 0 1
    simp at h01
  have hnconn : ¬ directedPath3.IsStronglyConnected := fun h ↦ by
    have h20 := h 2 0
    rcases Relation.ReflTransGen.cases_head h20 with h2eq0 | ⟨w, h2w, -⟩
    · exact absurd h2eq0 (by decide)
    · rw [Matrix.supportDigraph_adj] at h2w
      fin_cases w <;> simp at h2w
  have htree : HasDirectedSpanningTree directedPath3 := by
    refine ⟨directedPath3.supportDigraph.reverse, le_rfl, ⟨?_, ?_⟩, ?_⟩
    · intro u v huv hvu
      fin_cases u <;> fin_cases v <;> simp_all
    · have hpath : directedPath3.supportDigraph.reverse.toSimpleGraphInclusive =
          SimpleGraph.pathGraph 3 := by
        ext u v
        fin_cases u <;> fin_cases v <;>
          simp [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, SimpleGraph.pathGraph_adj]
      rw [hpath, SimpleGraph.isTree_pathGraph]
      decide
    · intro v u₁ hu₁ u₂ hu₂
      rw [Digraph.mem_inNeighborSet_iff] at hu₁ hu₂
      fin_cases v <;> fin_cases u₁ <;> fin_cases u₂ <;> simp_all
  exact ⟨hsimple, htree, hnsymm, hnconn,
    (rootMultiplicity_zero_charpoly_outLaplacian_eq_one_iff hsimple).mpr htree⟩

/-- Disconnected balanced simple weighted graph on `Fin 3` with unit undirected edge `0 ↔ 1` and
isolated agent `2`. -/
def disconnectedBalanced3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0

/-- Definitional unfolding of `disconnectedBalanced3`. -/
theorem disconnectedBalanced3_def :
    disconnectedBalanced3 =
      Matrix.of fun i j ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0 := rfl

@[simp, grind =]
theorem disconnectedBalanced3_apply (i j : Fin 3) :
    disconnectedBalanced3 i j = if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0 := rfl

/-- Sharpness witness on `Fin 3`: `disconnectedBalanced3` is a nonzero symmetric simple weighted
graph with no directed spanning tree and `rootMultiplicity 0 ≠ 1`. -/
theorem disconnectedBalanced3_witness :
    disconnectedBalanced3 ≠ 0 ∧
      IsSimpleWeightedGraph disconnectedBalanced3 ∧
      disconnectedBalanced3.IsSymm ∧
      ¬ HasDirectedSpanningTree disconnectedBalanced3 ∧
      disconnectedBalanced3.outLaplacian.charpoly.rootMultiplicity 0 ≠ 1 := by
  have hne0 : disconnectedBalanced3 ≠ 0 := fun h ↦ by
    have h01 := congrFun₂ h 0 1
    simp at h01
  have hsimple : IsSimpleWeightedGraph disconnectedBalanced3 := by
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · simp only [disconnectedBalanced3_apply]; split_ifs <;> norm_num
    · fin_cases i <;> simp
  have hsymm : disconnectedBalanced3.IsSymm := Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp
  have hnconn : ¬ disconnectedBalanced3.IsStronglyConnected := fun hconn ↦ by
    have hx : disconnectedBalanced3.outLaplacian *ᵥ ![(0 : ℝ), 0, 1] = 0 := by
      ext i; fin_cases i <;> simp [Matrix.outLaplacian_mulVec_apply]
    have hconst :=
      (Matrix.outLaplacian_mulVec_eq_zero_iff_forall_eq hsimple.apply_nonneg hconn).mp hx 0 2
    norm_num at hconst
  have hntree : ¬ HasDirectedSpanningTree disconnectedBalanced3 :=
    mt (hasDirectedSpanningTree_iff_isStronglyConnected_of_isSymm hsymm).mp hnconn
  exact ⟨hne0, hsimple, hsymm, hntree,
    mt (rootMultiplicity_zero_charpoly_outLaplacian_eq_one_iff hsimple).mp hntree⟩

/-- Balanced connected witness on `Fin 3`: `Matrix.undirectedCycle3` is a symmetric simple weighted
graph with a directed spanning tree, strictly positive `Matrix.secondSmallestEigenvalue`, and
Householder disagreement-reduced eigenvalues bounded in
`[Matrix.secondSmallestEigenvalue, Matrix.largestEigenvalue]`. -/
theorem undirectedCycle3_consensus_witness :
    ∃ hsymm : Matrix.undirectedCycle3.IsSymm,
      IsSimpleWeightedGraph Matrix.undirectedCycle3 ∧
        HasDirectedSpanningTree Matrix.undirectedCycle3 ∧
        0 < Matrix.secondSmallestEigenvalue (isHermitian_outLaplacian_of_isSymm hsymm)
          (by decide) ∧
        ∀ j : Fin 2,
          Matrix.secondSmallestEigenvalue (isHermitian_outLaplacian_of_isSymm hsymm) (by decide) ≤
              (Matrix.isHermitian_reducedMatrix (isHermitian_outLaplacian_of_isSymm hsymm)
                (Matrix.householderDisagreementBasis 2)).eigenvalues j ∧
            (Matrix.isHermitian_reducedMatrix (isHermitian_outLaplacian_of_isSymm hsymm)
                (Matrix.householderDisagreementBasis 2)).eigenvalues j ≤
              Matrix.largestEigenvalue (isHermitian_outLaplacian_of_isSymm hsymm) := by
  obtain ⟨hnn, hsymm, -, hconn, -, -⟩ := Matrix.undirectedCycle3_properties
  have hsimple : IsSimpleWeightedGraph Matrix.undirectedCycle3 :=
    ⟨hnn, fun i ↦ by simp⟩
  have htree : HasDirectedSpanningTree Matrix.undirectedCycle3 :=
    (hasDirectedSpanningTree_iff_isStronglyConnected_of_isSymm hsymm).mpr hconn
  refine ⟨hsymm, hsimple, htree,
    secondSmallestEigenvalue_pos_of_hasDirectedSpanningTree (by decide) hsimple hsymm htree,
    fun j ↦ eigenvalues_reduced_outLaplacian_mem_Icc (by decide) hsimple hsymm htree
      (Matrix.isDisagreementBasis_householderDisagreementBasis 2) j⟩

end Witnesses

end Papers.arxiv_2212_02922

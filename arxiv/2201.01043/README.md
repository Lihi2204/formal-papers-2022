# Spanning Trees of $K_{1,4}$-Free Graphs with Bounded Leaves and Branch Vertices (`arXiv:2201.01043v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Pham Hoang Ha**, *"Spanning trees of $K_{1,4}$-free graphs with a bounded number of leaves and branch vertices"* (`arXiv:2201.01043v1`), inside `namespace Papers.arxiv_2201_01043` under standard Lean axioms.

## Source & Attribution

- **Title**: *Spanning trees of $K_{1,4}$-free graphs with a bounded number of leaves and branch vertices*
- **Author(s)**: Pham Hoang Ha
- **Copyright**: Copyright © 2022 Pham Hoang Ha (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.01043 (`arXiv:2201.01043v1`, submitted 2022-01-04); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

For a tree $T$, let $L(T)$ denote its set of leaves (vertices of degree $1$) and $B(T)$ its set of branch vertices (vertices of degree at least $3$). For a finite graph $G$ and integer $p \ge 1$, $\sigma_p(G) \in \mathbb{N} \cup \{+\infty\}$ denotes the minimum degree sum $\sum_{v \in S} d_G(v)$ over all $p$-element independent sets $S \subseteq V(G)$ (with $\sigma_p(G) = +\infty$ when $\alpha(G) < p$). After surveying prior independence-number and degree-sum sufficient conditions in Section 1, Pham Hoang Ha proves the main theorem (**Theorem 1.15**) for connected $K_{1,4}$-free graphs: whenever $0 \le m \le k + 1$ and $\sigma_{m+2}(G) \ge |V(G)| - k$, $G$ admits a spanning tree $T$ satisfying $|L(T)| + |B(T)| \le m + k + 2$.

Section 2 derives **Corollary 2.1** ($m = 0$), **Theorem 2.2** ($m = k + 1$), and new unified proofs of **Theorem 1.8(i)** (Kyaw), **Theorem 2.3** (Momège), and **Theorem 1.10** (Hanh, confirming Flandrin et al.'s conjecture in the $K_{1,4}$-free case), and constructs an extremal family $G_{k,p}$ demonstrating sharpness of Theorem 2.2. Sections 3 and 4 develop Gould–Shull oblique adjacency, pseudoindependence, the reducible stem $R\_Stem(T)$, optimal spanning trees under lexicographic conditions `(C1)` and `(C2)`, and **Claims 4.1–4.7**.

The formalization builds on canonical `Mathlib` and `PaperLib` carriers (`SimpleGraph`, `SimpleGraph.IsTree`, `SimpleGraph.IsLeaf`, `SimpleGraph.leafFinset`, `SimpleGraph.IsBranchVertex`, `SimpleGraph.branchVertexSet`, `SimpleGraph.branchVertexFinset`, `SimpleGraph.IndepSetFreeOn`, `SimpleGraph.HasHamiltonianPath`, `RootedTree`, and `TreeGluing`).

### TeX-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration(s) | Module |
| --- | --- | --- |
| $K_{1,r}$-freeness & $\sigma_p(G)$ (Sec. 1, `main.tex:77–83, 114`) | `IsStarFree`, `minIndepDegreeSum`, `three_mul_minIndepDegreeSum_two_le_two_mul_three` | `Defs.lean` |
| Theorem 1.15 (`main.tex:182–184`) | `exists_spanningTree_card_leaf_add_branch_le`, `exists_nonvacuous_main_theorem_witness` | `MainTheorem.lean`, `Sharpness.lean` |
| Corollary 2.1 (`main.tex:189–191`) | `corollary_sigma_two` | `MainTheorem.lean` |
| Theorem 2.2 (`main.tex:194–196`) | `theorem_sigma_k_add_three` | `MainTheorem.lean` |
| Theorem 1.8(i) (`main.tex:138–143, 201`) | `theorem_kyaw_hamiltonian_path`, `hasHamiltonianPath_of_card_leaf_add_branch_le_three` | `MainTheorem.lean`, `BranchTree.lean` |
| Theorem 2.3 (`main.tex:198–201`) | `theorem_momege_hamiltonian_path` | `MainTheorem.lean` |
| Theorem 1.10 (`main.tex:154–157, 203`) | `card_branchVertexFinset_le_of_card_leaf_add_branch_le`, `theorem_hanh_branch_vertices` | `MainTheorem.lean` |
| Sharpness family $G_{k,p}$ (`main.tex:205–209`) | `sharpnessGraph`, `connected_sharpnessGraph`, `isStarFree_four_sharpnessGraph`, `card_sharpnessVert`, `card_sharpnessVert_ne_paper_formula`, `minIndepDegreeSum_sharpnessGraph_eq_order_sub`, `card_leafFinset_add_branchVertexFinset_ge_sharpnessGraph` | `Sharpness.lean` |
| Definition 3.1 (`main.tex:215–217`) | `firstNeighbor`, `nearEndpoint` | `Defs.lean` |
| Definition 3.2 (`main.tex:219–221`) | `farEndpoint`, `IsObliqueNeighbor` | `Defs.lean` |
| Definition 3.3 (`main.tex:223–225`) | `Pseudoadjacent`, `IsPseudoindependent` | `Defs.lean` |
| Definition 3.4 (`main.tex:227–229`) | `nearestBranch`, `reducibleStemVerts`, `reducibleStemCard`, `mem_reducibleStemVerts_iff_exists_branch_path` | `Defs.lean`, `TreeSurgery.lean` |
| Optimal spanning tree `(C1)`–`(C2)` & bounds (`main.tex:242–254`) | `OptimalSpanningTree`, `exists_optimalSpanningTree`, `branchVertexSet_nonempty_of_sum_ge`, `card_leafFinset_ge_of_sum_ge` | `Defs.lean`, `Claims1to4.lean` |
| Claim 4.1 (`main.tex:258–264`) | `claim1_leaves_indep` | `Claims1to4.lean` |
| Claim 4.2 (`main.tex:266–271`) | `claim2_not_adj_neighbor_of_branch` | `Claims1to4.lean` |
| Claim 4.3 (`main.tex:273–278`) | `claim3_not_adj_pred_on_branch_path` | `Claims1to4.lean` |
| Claim 4.4 (`main.tex:280–286`) | `claim4_unique_leaf_neighbor_of_internal_branch_path`, `claim4_card_leaf_neighbors_le_one` | `Claims1to4.lean` |
| Claim 4.5 (`main.tex:288–304`) | `claim5_leaves_pseudoindependent` | `Claim5.lean` |
| Claim 4.6 (`main.tex:306–329`) | `claim6_exists_edge_no_oblique_neighbor` | `Claim6.lean` |
| Claim 4.7 (`main.tex:331–350`) | `branchTree`, `isTree_branchTree`, `card_edgeFinset_branchTree`, `card_obliqueEdges_eq_degree`, `claim7_exists_indep_and_edges_no_oblique` | `BranchTree.lean`, `MainTheorem.lean` |

## Module Map

- [`Papers/arxiv_2201_01043.lean`](Papers/arxiv_2201_01043/): Umbrella module re-exporting all submodules of `Papers.arxiv_2201_01043`.
- [`Defs.lean`](Papers/arxiv_2201_01043/Defs.lean): $K_{1,r}$-freeness (`IsStarFree`), minimum independent degree sum $\sigma_p(G)$ (`minIndepDegreeSum`), tree-path orientation (`firstNeighbor`, `nearEndpoint`, `farEndpoint`), oblique neighbors, pseudoadjacency, pseudoindependence, nearest branch vertices (`nearestBranch`), reducible stems (`reducibleStemVerts`, `reducibleStemCard`), and existence of optimal spanning trees (`OptimalSpanningTree`, `exists_optimalSpanningTree`).
- [`TreeSurgery.lean`](Papers/arxiv_2201_01043/TreeSurgery.lean): Tree-cut and `splitSide` convexity lemmas, hanging-path degree characterization, reducible-stem branch-path convex-hull theorem (`mem_reducibleStemVerts_iff_exists_branch_path`), `swapEdges` degree/edge accounting, and 1-, 2-, and 3-edge-swap leaf-reduction lemmas.
- [`Claims1to4.lean`](Papers/arxiv_2201_01043/Claims1to4.lean): Branch-vertex and leaf lower bounds under `|L(T)| + |B(T)| ≥ m + k + 3` together with leaf-independence, branch-neighbor non-adjacency, consecutive branch-path non-adjacency, and unique internal leaf-neighbor bounds.
- [`Claim5.lean`](Papers/arxiv_2201_01043/Claim5.lean): Proof that the leaf set $L(T)$ is pseudoindependent with respect to any optimal spanning tree $T$ with $B(T) \neq \emptyset$ (`claim5_leaves_pseudoindependent`).
- [`Claim6.lean`](Papers/arxiv_2201_01043/Claim6.lean): Proof producing an edge without oblique leaf neighbors on every branch-to-branch path free of internal branch vertices (`claim6_exists_edge_no_oblique_neighbor`).
- [`BranchTree.lean`](Papers/arxiv_2201_01043/BranchTree.lean): Contracted branch-vertex tree $H$ on $B(T)$ (`branchTree`, `isTree_branchTree`, `card_edgeFinset_branchTree`), the oblique-neighbor degree bijection (`card_obliqueEdges_eq_degree`), and the Hamiltonian path criterion for spanning trees with $|L(T)| + |B(T)| \le 3$ (`hasHamiltonianPath_of_card_leaf_add_branch_le_three`).
- [`MainTheorem.lean`](Papers/arxiv_2201_01043/MainTheorem.lean): Existence of the $(m + 2)$-independent leaf subset and $k$ oblique-free tree edges, proof of the main spanning-tree bound, and derivations of all Section 2 degree-sum and Hamiltonian-path applications.
- [`Sharpness.lean`](Papers/arxiv_2201_01043/Sharpness.lean): Extremal graph family $G_{k,p}$ (`sharpnessGraph`), order formula disproof (`card_sharpnessVert_ne_paper_formula`) and exact order `k + 1 + (k + 3) * p` (`card_sharpnessVert`), exact $\sigma_{k+3}(G_{k,p}) = n - k - 1$, spanning-tree lower bound $|L(T)| + |B(T)| \ge 2k + 4$, and a joint non-vacuity witness (`exists_nonvacuous_main_theorem_witness`).

## Formalization Notes

### 1. Section 2 Sharpness Graph Order Formula (`main.tex:208`, `arXiv:2201.01043v1`)

- **Source text**: In Section 2 (`main.tex:207–209`), the sharpness graph $G$ for Theorem 2.2 is constructed from a path $P = x_1 x_2 \dots x_{k+1}$ of order $k + 1$ together with copies $D_0, D_1, \dots, D_{k+1}, D_{k+2}$ of $K_p$, and line 208 states $|G| = n = k + 1 + (k + 2)p$ and $\sigma_{k+3}(G) = n - k - 1$.
- **Discrepancy**: Because the index set $\{0, 1, \dots, k + 2\}$ has cardinality $k + 3$, there are $k + 3$ disjoint cliques of order $p$ rather than $k + 2$, so the true order of $G$ is $n = k + 1 + (k + 3)p$. With $n = k + 1 + (k + 3)p$, the minimum $(k + 3)$-independent degree sum (attained by choosing one vertex of degree $p$ from each $D_j$) equals $(k + 3)p = n - k - 1$, confirming the remainder of the sharpness argument.
- **Shared-carrier counterexample and exact theorems**: [`Sharpness.lean`](Papers/arxiv_2201_01043/Sharpness.lean) defines `Papers.arxiv_2201_01043.sharpnessGraph`, proves `Papers.arxiv_2201_01043.card_sharpnessVert_ne_paper_formula` (`Fintype.card (SharpnessVert k p) ≠ k + 1 + (k + 2) * p` for all `1 ≤ p`), proves the exact order `Papers.arxiv_2201_01043.card_sharpnessVert` (`Fintype.card (SharpnessVert k p) = k + 1 + (k + 3) * p`), and establishes `Papers.arxiv_2201_01043.minIndepDegreeSum_sharpnessGraph_eq_order_sub` ($\sigma_{k+3}(G) = n - k - 1$) together with `Papers.arxiv_2201_01043.card_leafFinset_add_branchVertexFinset_ge_sharpnessGraph` ($|L(T)| + |B(T)| \ge 2k + 4$ for every spanning tree $T$ when $k, p \ge 1$).

### 2. Claim 4.4 Leaf-Neighborhood Notation (`main.tex:280–284`, `arXiv:2201.01043v1`)

- **Source text**: Claim 4.4 (`main.tex:281`) writes $|N(L(T)) \cap \{x\}| \le 1$, whereas its proof (`main.tex:283–284`) immediately assumes the negation produces two distinct leaves $s, t \in L(T)$ with $xs, xt \in E(G)$.
- **Clarification**: For a set union $N_G(L(T))$, intersecting with the singleton $\{x\}$ trivially has cardinality at most $1$; the intended quantity used in the proof is the number of leaf neighbors of $x$ in $G$, namely $|N_G(x) \cap L(T)| \le 1$. Both the uniqueness form `Papers.arxiv_2201_01043.claim4_unique_leaf_neighbor_of_internal_branch_path` and the finite-cardinality form `Papers.arxiv_2201_01043.claim4_card_leaf_neighbors_le_one` (`(G.neighborFinset x ∩ T.leafFinset).card ≤ 1`) are proved in [`Claims1to4.lean`](Papers/arxiv_2201_01043/Claims1to4.lean).

### 3. Proof-Level Edge-Swap and Index Clarifications in Section 4 (`main.tex:300, 335, 349`)

- **Claim 4.5 Case 2b edge swap (`main.tex:300`)**: When ruling out $sy \in E(G)$ (printed as `sy \in E(T)` at `main.tex:300`) for $y \in N_T(x) \setminus \{z\}$ where $e = xz$, deleting $e = xz$ in $T' = T - \{uu_t, e\} + \{sy, tx\}$ could leave $\deg_{T'}(z) = 1$ if $\deg_T(z) = 2$. Replacing $e$ by $xy$ in $T' = T - \{uu_t, xy\} + \{sy, tx\}$ preserves the degrees of $z, x, y$ and strictly reduces $|L(T)|$, proving Claim 4.5 (`Papers.arxiv_2201_01043.claim5_leaves_pseudoindependent`) verbatim as stated.
- **Claim 4.7 and final display indices (`main.tex:335, 349`)**: The proof of Claim 4.7 writes $|L(T)| \ge k + 3$ and $L(X)$ in place of $|L(T)| \ge m + 2$ (`main.tex:253`) and $L(T)$, and line 349 writes $\sigma_{k+3}(G)$ in place of $\sigma_{m+2}(G)$. [`MainTheorem.lean`](Papers/arxiv_2201_01043/MainTheorem.lean) proves both Claim 4.7 and Theorem 1.15 (`Papers.arxiv_2201_01043.exists_spanningTree_card_leaf_add_branch_le`) verbatim for all $0 \le m \le k + 1$.

### 4. Encoding of $\sigma_p(G)$ and Subtraction-Free Degree-Sum Hypotheses

- `Papers.arxiv_2201_01043.minIndepDegreeSum` defines $\sigma_p(G)$ in $\mathbb{N}_\infty$ (`ENat`) as the infimum over all `p`-element independent `Finset`s of `G`, evaluating to `⊤` ($+\infty$) precisely when $\alpha(G) < p$. Degree-sum hypotheses $\sigma_{m+2}(G) \ge n - k$ and $\sigma_2(G) \ge \frac{2}{3}n$ are stated in subtraction- and division-free form `(Fintype.card V : ℕ∞) ≤ minIndepDegreeSum G (m + 2) + k` and `2 * (Fintype.card V : ℕ∞) ≤ 3 * minIndepDegreeSum G 2`, which are equivalent over $\mathbb{Z} \cup \{+\infty\}$ and $\mathbb{Q} \cup \{+\infty\}$ for every finite graph.

# The Generalized 3-Connectivity of Burnt Pancake Graphs and Godan Graphs (`arXiv:2211.05619v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *The generalized 3-connectivity of burnt pancake graphs and godan graphs* by Jing Wang, Zuozheng Zhang, and Yuanqiu Huang (`arXiv:2211.05619v1`, 2022).

## Formalization Notes

- **Paper**: Jing Wang, Zuozheng Zhang, Yuanqiu Huang, *"The generalized 3-connectivity of burnt pancake graphs and godan graphs"*, `arXiv:2211.05619` (`arXiv:2211.05619v1`, 2022), https://arxiv.org/abs/2211.05619
- **Source TeX**: `the_generalized_3-connectivity_of_burnt_pancake_graphs_and_godan_graphs.tex`
- **Axiom footprint**: Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Claim 3.2 (lines 283–285) — Missing Outward Out-Neighbor Hypothesis

#### Source statement
In Case 3 ($n = 3$) of the proof of Lemma 3.4 (`the_generalized_3-connectivity_of_burnt_pancake_graphs_and_godan_graphs.tex`, lines 263 and 283–285), let $H = BP_3^{j_1} \oplus BP_3^{j_2} \oplus BP_3^{j_3}$ for three pairwise distinct cluster labels $\{j_1, j_2, j_3\} \subseteq [[3]]$. Claim 3.2 states:

> Let $a_1, a_2$ and $a_3$ be any three vertices such that $a_i \in V(BP_n^{j_i})$ for $1 \le i \le 3$. Then $H \setminus \{a_1, a_2, a_3\}$ is connected.

#### Discrepancy and genuine-carrier counterexample
Without restricting the out-neighbors of the deleted vertices, $H \setminus \{a_1, a_2, a_3\}$ need not be connected. Take $j_1 = 1$, $j_2 = \bar{1}$, and $j_3 = 2$ (represented in `ClusterLabel 3` by `(0, true)`, `(0, false)`, and `(1, true)`). By Lemma 3.1(3), $|E(BP_3^1, BP_3^{\bar{1}})| = 0$ and $|E(BP_3^1, BP_3^2)| = (3 - 2)! \times 2^{3 - 2} = 2$. Writing the two cross edges between $BP_3^1$ and $BP_3^2$ as $u_1 \hat{u}_1$ and $u_2 \hat{u}_2$ with $u_1, u_2 \in V(BP_3^1)$ ($u_1 \ne u_2$) and $\hat{u}_1, \hat{u}_2 \in V(BP_3^2)$, choose $a_1 = u_1 \in V(BP_3^1)$, an arbitrary $a_2 \in V(BP_3^{\bar{1}})$, and $a_3 = \hat{u}_2 \in V(BP_3^2)$. Deleting $\{a_1, a_2, a_3\}$ removes an endpoint of both cross edges leaving $BP_3^1$ inside $H$, isolating the seven remaining vertices $V(BP_3^1) \setminus \{a_1\}$ from $(V(BP_3^{\bar{1}}) \setminus \{a_2\}) \cup (V(BP_3^2) \setminus \{a_3\})$.

This counterexample is formalized under all standing hypotheses of Case 3 on the canonical `burntPancakeGraph 3` carrier in `Papers/arxiv-2211.05619/BurntPancake/Main.lean` as `Papers.arxiv_2211_05619.not_burntPancakeThreeClusters_connected_delete_three`.

#### Repair and impact on Lemma 3.4 and Theorem 3.1
In Subcase 3.2 (lines 279–287) and Subcase 3.3 (lines 290–292), every vertex $u_i$ deleted from $BP_3^{j_i}$ is chosen via Lemma 3.3 specifically so that its out-neighbor $\hat{u}_i$ lies outside $V(H)$. Because each vertex of $BP_3$ is incident to a unique cross edge $v \hat{v}$, any vertex $u \in V(H)$ satisfying $\hat{u} \notin V(H)$ is incident to no cross edge internal to $H$; deleting at most one such vertex from each cluster leaves every punctured cluster $BP_3^{j_i} \setminus D$ connected (as $BP_3^{j_i} \cong BP_2$ is $2$-connected) and preserves all cross edges between clusters inside $H$.

This sharp condition is formalized and proved in `Papers/arxiv-2211.05619/BurntPancake/Main.lean` as `Papers.arxiv_2211_05619.burntPancakeThreeClusters_delete_outward_connected`, leaving the statements and conclusions of Lemma 3.4 (`burntPancakeGraph_exists_trees_three_clusters`) and Theorem 3.1 (`genConnectivity_three_burntPancakeGraph`) unchanged.

## Source & Attribution

- **Title**: *The generalized 3-connectivity of burnt pancake graphs and godan graphs*
- **Author(s)**: Jing Wang, Zuozheng Zhang, Yuanqiu Huang
- **Copyright**: Copyright © 2022 Jing Wang, Zuozheng Zhang, Yuanqiu Huang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.05619 (`arXiv:2211.05619v1`, 2022; arXiv `math.CO`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint `arXiv:2211.05619v1`. Statements and proofs have been translated into Lean 4, including a statement note and repair for Claim 3.2 documented in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, preliminary lemmas, structural properties, and main theorems of `arXiv:2211.05619v1` are formalized and proved in Lean 4 **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero external megatheorems, and zero unproved conjecture hypotheses:

1. **Generalized $k$-connectivity foundations** (`PaperLib.Combinatorics.SimpleGraph.GeneralizedConnectivity.{Basic,FanAugmentation,LiLiZhou}`):
   - Internally edge-disjoint $S$-trees (`SimpleGraph.InternallyEdgeDisjointTrees`), local generalized connectivity $\kappa_G(S)$ (`SimpleGraph.localGenConnectivity`), and generalized $k$-connectivity $\kappa_k(G)$ (`SimpleGraph.genConnectivity`) on `SimpleGraph V`.
   - Adjacent minimum-degree upper bound $\kappa_3(G) \le \delta(G) - 1$ (`SimpleGraph.genConnectivity_three_le_minDegree_sub_one`, Lemma 2.1).
   - Symmetric-difference fan augmentation (`SimpleGraph.IsVertexConnected.exists_fan_insert`, `SimpleGraph.IsVertexConnected.exists_fan_extend`) and the Li–Li–Zhou (2010) lower bound $\kappa(G) = 4k + r \implies \kappa_3(G) \ge 3k + \lceil r / 2 \rceil$ (`SimpleGraph.IsVertexConnected.le_genConnectivity_three`, `SimpleGraph.le_genConnectivity_three_of_vertexConnectivity_eq`, Lemma 2.2).
2. **Burnt pancake graphs $BP_n$** (`Papers.arxiv_2211_05619.BurntPancake.{Defs,Connectivity,Main}`):
   - `burntPancakeGraph n` on `SignedPerm n`, Cayley-graph realization, $n$-regularity, vertex count $2^n n!$, edge count $n \cdot n! \cdot 2^{n-1}$, cluster decomposition into $2n$ copies of $BP_{n-1}$, cross-edge counts, and closed-neighborhood out-neighbor distinctness (Definition 3.1, Lemma 3.1(1)&(3), Lemma 3.3).
   - Classical vertex connectivity $\kappa(BP_n) = n$ (Lemma 3.1(2)) and cluster-deleted connectivity $\kappa(BP_n \setminus V(BP_n^j)) = n - 1$ (Lemma 3.2).
   - Three-cluster connectivity in $BP_3$ (Claim 3.1), genuine-carrier counterexample and sharp outward out-neighbor repair for Claim 3.2 (see `## Formalization Notes`), three-cluster $\{x, y, z\}$-tree packing (Lemma 3.4), and the main theorem $\kappa_3(BP_n) = n - 1$ for $n \ge 2$ (`genConnectivity_three_burntPancakeGraph`, Theorem 3.1).
3. **Alternating group networks $AN_n$ and godan graphs $EA_n$** (`Papers.arxiv_2211_05619.Godan.{Defs,AlternatingConnectivity,Main}`):
   - `alternatingGroupNet n` on `alternatingGroup (Fin n)` and `godanGraph n` on `Equiv.Perm (Fin n)` via `SimpleGraph.mulCayley`, regularity, vertex/edge counts, parity-half isomorphisms $EA_n[A_n] \cong AN_n$ and $EA_n[S_n \setminus A_n] \cong AN_n$, cross-edge perfect matching, and cluster decomposition of $AN_{n+1}$ (Lemma 4.1(1), Definition 4.1, Lemma 4.2(1)–(3)).
   - Classical vertex connectivity $\kappa(AN_n) = n - 1$ (Lemma 4.1(2)), cluster-deleted connectivity $\kappa(AN_{n+1} \setminus V(AN_{n+1}^k)) = n - 1$, and $\kappa(EA_n) = n$ (Lemma 4.2(4)).
   - Generalized $3$-connectivity $\kappa_3(AN_n) = n - 2$ (`genConnectivity_three_alternatingGroupNet`, Lemma 4.1(3)) and the main theorem $\kappa_3(EA_n) = n - 1$ for $n \ge 3$ (`genConnectivity_three_godanGraph`, Theorem 4.1).

*Note on illustrative figures*: Figures 1, 2, 3, and 4 depict the small graphs $BP_2$, $BP_3$, $AN_3$, and $EA_3$ (whose `.pdf` image files were omitted in the arXiv source archive); all structural properties of $BP_2$, $BP_3$, $AN_3$, and $EA_3$ used in the proofs are established directly from the algebraic definitions.

## Module Layout

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2211.05619.lean` | Top-level paper umbrella re-exporting all modules |
| `Papers/arxiv-2211.05619/TreeGlue.lean` | Section 2 preliminary bridges (Lemma 2.1, Lemma 2.3, Lemma 2.4, Lemma 2.5), induced-walk lifting, and subtree gluing |
| `Papers/arxiv-2211.05619/BurntPancake/Defs.lean` | $BP_n$ (Definition 3.1), Cayley form, counts (Lemma 3.1(1),(3)), cluster isomorphism, and Lemma 3.3 |
| `Papers/arxiv-2211.05619/BurntPancake/Connectivity.lean` | $\kappa(BP_n) = n$ (Lemma 3.1(2)) and $\kappa(BP_n \setminus V(BP_n^j)) = n - 1$ (Lemma 3.2) |
| `Papers/arxiv-2211.05619/BurntPancake/Main.lean` | Claim 3.1, Claim 3.2 counterexample & repair, Lemma 3.4, and $\kappa_3(BP_n) = n - 1$ (Theorem 3.1) |
| `Papers/arxiv-2211.05619/Godan/Defs.lean` | $AN_n$ and $EA_n$ (Definition 4.1), regularity/counts (Lemma 4.1(1), Lemma 4.2(1)–(3)), cluster decomposition of $AN_{n+1}$ |
| `Papers/arxiv-2211.05619/Godan/AlternatingConnectivity.lean` | $\kappa(AN_n) = n - 1$ (Lemma 4.1(2)), $\kappa(AN_{n+1} \setminus V(AN_{n+1}^k)) = n - 1$, and $\kappa(EA_n) = n$ (Lemma 4.2(4)) |
| `Papers/arxiv-2211.05619/Godan/Main.lean` | $\kappa_3(AN_n) = n - 2$ (Lemma 4.1(3)) and $\kappa_3(EA_n) = n - 1$ (Theorem 4.1) |

## Source-to-Lean Correspondence

| Source item (`arXiv:2211.05619v1`) | Lean declaration(s) |
|:--- |:--- |
| Lemma 2.1 | `SimpleGraph.genConnectivity_three_le_minDegree_sub_one`, `Papers.arxiv_2211_05619.genConnectivity_three_le_sub_one_of_isRegularOfDegree` |
| Lemma 2.2 | `SimpleGraph.IsVertexConnected.le_genConnectivity_three`, `SimpleGraph.le_genConnectivity_three_of_vertexConnectivity_eq` |
| Lemma 2.3 | `Papers.arxiv_2211_05619.exists_internallyDisjoint_xy_paths` |
| Lemma 2.4 | `SimpleGraph.IsVertexConnected.exists_fan`, `Papers.arxiv_2211_05619.exists_fan_indexed` |
| Lemma 2.5 | `Papers.arxiv_2211_05619.exists_disjoint_XY_paths`, `Papers.arxiv_2211_05619.exists_disjoint_XY_paths_indexed` |
| Definition 3.1 | `Papers.arxiv_2211_05619.burntPancakeGraph`, `Papers.arxiv_2211_05619.burntPancakeGraph_eq_mulCayley` |
| Lemma 3.1 | `Papers.arxiv_2211_05619.burntPancakeGraph_isRegularOfDegree`, `Papers.arxiv_2211_05619.card_verts_burntPancakeGraph`, `Papers.arxiv_2211_05619.card_edgeFinset_burntPancakeGraph`, `Papers.arxiv_2211_05619.vertexConnectivity_burntPancakeGraph`, `Papers.arxiv_2211_05619.card_crossEdgeFinset` |
| Lemma 3.2 | `Papers.arxiv_2211_05619.burntPancakeComplementCluster_isVertexConnected`, `Papers.arxiv_2211_05619.vertexConnectivity_burntPancakeComplementCluster` |
| Lemma 3.3 | `Papers.arxiv_2211_05619.clusterLabel_outNeighbor_injective`, `Papers.arxiv_2211_05619.card_image_clusterLabel_outNeighbor`, `Papers.arxiv_2211_05619.card_image_clusterLabel_outNeighbor_closedNeighborhood` |
| Lemma 3.4 | `Papers.arxiv_2211_05619.burntPancakeGraph_exists_trees_three_clusters`, `Papers.arxiv_2211_05619.burntPancakeGraph_exists_trees_of_clusterLabel_ne` |
| Claim 3.1 | `Papers.arxiv_2211_05619.burntPancakeThreeClusters_connected`, `Papers.arxiv_2211_05619.burntPancakeThreeClusters_compl_connected` |
| Claim 3.2 | `Papers.arxiv_2211_05619.not_burntPancakeThreeClusters_connected_delete_three` (counterexample), `Papers.arxiv_2211_05619.burntPancakeThreeClusters_delete_outward_connected` (repair) |
| Theorem 3.1 | `Papers.arxiv_2211_05619.genConnectivity_three_burntPancakeGraph` |
| Lemma 4.1 | `Papers.arxiv_2211_05619.alternatingGroupNet_isRegularOfDegree`, `Papers.arxiv_2211_05619.card_alternatingGroup_fin`, `Papers.arxiv_2211_05619.card_edgeFinset_alternatingGroupNet`, `Papers.arxiv_2211_05619.vertexConnectivity_alternatingGroupNet`, `Papers.arxiv_2211_05619.genConnectivity_three_alternatingGroupNet` |
| Definition 4.1 | `Papers.arxiv_2211_05619.godanGenSet`, `Papers.arxiv_2211_05619.godanGraph` |
| Lemma 4.2 | `Papers.arxiv_2211_05619.godanGraph_isRegularOfDegree`, `Papers.arxiv_2211_05619.card_verts_godanGraph`, `Papers.arxiv_2211_05619.card_edgeFinset_godanGraph`, `Papers.arxiv_2211_05619.godanInduceAlternatingIso`, `Papers.arxiv_2211_05619.godanInduceOddIso`, `Papers.arxiv_2211_05619.godanCrossGraph_toSubgraph_isPerfectMatching`, `Papers.arxiv_2211_05619.godanCrossGraph_isRegularOfDegree`, `Papers.arxiv_2211_05619.card_godanCrossEdgeFinset`, `Papers.arxiv_2211_05619.vertexConnectivity_godanGraph` |
| Theorem 4.1 | `Papers.arxiv_2211_05619.genConnectivity_three_godanGraph` |

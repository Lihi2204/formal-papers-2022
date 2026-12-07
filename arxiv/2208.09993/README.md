# On the Sombor Index of Graphs with Given Connectivity and Number of Bridges

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On the Sombor index of graphs with given connectivity and number of bridges*
- **Author(s)**: Sakander Hayat, Muhammad Arshad, Kinkar Chandra Das
- **Copyright**: Copyright © 2022 Sakander Hayat, Muhammad Arshad, Kinkar Chandra Das (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.09993 (`arXiv:2208.09993v1`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization translates into Lean 4 (`namespace Papers.arxiv_2208_09993`, verified under standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`) the definitions, auxiliary graph switching lemmas, and extremal theorems of Hayat, Arshad, and Das (`arXiv:2208.09993v1`) on the Sombor index
$$SO(\Gamma) = \sum_{uv \in E(\Gamma)} \sqrt{d_\Gamma(u)^2 + d_\Gamma(v)^2}$$
for connected graphs of order $n$ with a given number of bridges $k$ ($\mathbb{B}_n^k$) or given vertex connectivity $k$ ($\mathbb{V}_n^k$). Every theorem is proved directly on canonical `SimpleGraph` carriers (`SimpleGraph.somborIndex`, `SimpleGraph.IsBridge`, `SimpleGraph.IsTree`, `SimpleGraph.cycleGraph`, `SimpleGraph.pathGraph`, `SimpleGraph.join`, and `SimpleGraph.vertexConnectivity`).

## Source-to-Module Mapping

| Source Section / Statement | Lean Module | Key Declarations |
|---|---|---|
| Sections 1–2: Graph classes $\mathbb{B}_n^k$, $\mathbb{V}_n^k$; Theorem 1, Corollary 1, Propositions 1–2, Lemma 1 | [`Papers/arxiv_2208_09993/Preliminaries.lean`](Papers/arxiv_2208_09993/Preliminaries.lean) | `InBridgeClass`, `InConnectivityClass`, `isBridge_iff_not_mem_cycle`, `isTree_iff_bridgeCount_eq_sub_one`, `card_verts_le_card_edgeFinset_of_not_isAcyclic`, `IsTree.degree_eq_one_of_antipodal`, `somborIndex_deleteEdge_lt` |
| Section 3: Auxiliary graph transformations $\tau, \alpha, \beta, \gamma, \delta$ and Lemmas 2–5, 7 | [`Papers/arxiv_2208_09993/GraphOperations.lean`](Papers/arxiv_2208_09993/GraphOperations.lean), [`Papers/arxiv_2208_09993/CycleSwitches.lean`](Papers/arxiv_2208_09993/CycleSwitches.lean) | `switchEdges`, `somborIndex_switchEdges_lt_of_local`, `tauSwitch`, `somborIndex_tauSwitch_lt`, `alphaSwitch`, `somborIndex_alphaSwitch_lt`, `somborIndex_alphaSwitch_general_lt`, `betaSwitch`, `somborIndex_betaSwitch_lt`, `gammaSwitch`, `somborIndex_gammaSwitch_lt`, `somborIndex_gammaSwitch_general_lt`, `somborIndex_vertexCycleMerge_lt`, `deltaSwitch`, `somborIndex_deltaSwitch_lt` |
| Section 3: Lemma 6 and Claim 1 (unique cycle of length $n - k$ and edge-disjoint cycles for minimizers in $\mathbb{B}_n^k$) | [`Papers/arxiv_2208_09993/UniqueCycleMinimizer.lean`](Papers/arxiv_2208_09993/UniqueCycleMinimizer.lean), [`Papers/arxiv_2208_09993/DisjointCycleMinimizer.lean`](Papers/arxiv_2208_09993/DisjointCycleMinimizer.lean) | `existsUnique_cycle_of_card_coTree_eq_one`, `exists_inBridgeClass_lt_of_chord`, `exists_inBridgeClass_lt_of_ear`, `exists_inBridgeClass_lt_of_touching_cycles`, `exists_inBridgeClass_lt_of_overlapping_cycles`, `exists_inBridgeClass_lt_of_disjoint_cycles`, `existsUnique_cycle_length_sub_of_min_somborIndex` |
| Section 4: Lollipop graph $\mathbb{P}_n^k$ (Figure 6), exact Sombor formulas for $C_n$, $P_n$, $\mathbb{P}_n^1$, $\mathbb{P}_n^k$ | [`Papers/arxiv_2208_09993/Lollipop.lean`](Papers/arxiv_2208_09993/Lollipop.lean), [`Papers/arxiv_2208_09993/BridgeExtremal.lean`](Papers/arxiv_2208_09993/BridgeExtremal.lean) | `lollipopGraph`, `lollipopGraphZeroIsoCycleGraph`, `lollipopGraph_sub_one_eq_pathGraph`, `somborIndex_cycleGraph`, `somborIndex_pathGraph`, `somborIndex_lollipopGraph_one`, `somborIndex_lollipopGraph_middle`, `lollipopGraph_inBridgeClass` |
| Section 4: Theorem 2 ($k = 0$), Theorem 5 ($k = n - 1$), and Claim 2 | [`Papers/arxiv_2208_09993/CycleAndTreeExtremal.lean`](Papers/arxiv_2208_09993/CycleAndTreeExtremal.lean) | `somborIndex_ge_of_bridgeless`, `somborIndex_ge_of_isTree`, `tauSwitch_isTree` |
| Section 4: Theorems 3 & 4 and Theorem 6 (unified $\mathbb{B}_n^k$ lower bound) | [`Papers/arxiv_2208_09993/UnicyclicBridgeExtremal.lean`](Papers/arxiv_2208_09993/UnicyclicBridgeExtremal.lean), [`Papers/arxiv_2208_09993/BridgeMainTheorems.lean`](Papers/arxiv_2208_09993/BridgeMainTheorems.lean) | `nonempty_iso_lollipopGraph_of_unicyclic_terminal`, `bridgeClassLowerBound`, `somborIndex_ge_of_one_bridge`, `somborIndex_ge_of_bridges`, `somborIndex_ge_of_inBridgeClass` |
| Section 5: Split-clique join $(K_{k_1} \cup K_{k_2}) \vee K_k$, Lemma 8, and Theorem 7 | [`Papers/arxiv_2208_09993/ConnectivityExtremal.lean`](Papers/arxiv_2208_09993/ConnectivityExtremal.lean) | `joinSplitCliqueGraph`, `extremalConnectivityGraph`, `somborSplitFn`, `extremalConnectivityBound`, `somborSplitFn_lt_step`, `somborIndex_joinSplitCliqueGraph`, `joinSplitCliqueGraph_inConnectivityClass`, `somborIndex_le_of_inConnectivityClass` |

## Formalization Notes

To make standing graph-theoretic conventions explicit in Lean 4's type theory, the following small-order and connectedness hypotheses are stated explicitly in the formalized theorems:

- **Corollary 1** (`isTree_iff_bridgeCount_eq_sub_one`): Explicitly requires `1 ≤ Fintype.card V`, matching the standard nonempty-graph convention and excluding the empty graph on $0$ vertices (where `0 = 0 - 1` under natural-number subtraction).
- **Proposition 1** (`card_verts_le_card_edgeFinset_of_not_isAcyclic`): Explicitly includes `G.Connected`, matching the paper's standing connectedness assumption and its spanning-tree proof.
- **Proposition 2** (`IsTree.degree_eq_one_of_antipodal`): Explicitly requires `2 ≤ Fintype.card V`, excluding the trivial one-vertex tree $K_1$ whose unique vertex is antipodal to itself and has degree $0$.
- **Theorems 2, 5, and 6** (`somborIndex_ge_of_bridgeless`, `somborIndex_ge_of_isTree`, and `somborIndex_ge_of_inBridgeClass`): Explicitly require `3 ≤ n`, matching the standing $n \ge 3$ convention of Section 4 (excluding $n \in \{1, 2\}$, where the closed-form lower bounds such as $\sqrt{8}\,n$ and $2(n - 3)\sqrt{2} + 2\sqrt{5}$ do not apply).
- **Theorem 3** (`somborIndex_ge_of_one_bridge`): Explicitly requires `4 ≤ n`, matching the Section 4 range $k = 1 \le n - 3$ (excluding the two-vertex tree $K_2$, which has $1$ bridge and $SO(K_2) = \sqrt{2}$).

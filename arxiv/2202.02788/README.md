# Vertex-Coloring Graphs with 4-Edge-Weightings (`arXiv:2202.02788v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Vertex-Coloring Graphs with 4-Edge-Weightings* (preprint title: *Vertex-coloring graphs with 4-edge-weightings*)
- **Author**: Ralph Keusch
- **Source**: https://arxiv.org/abs/2202.02788v3 (`arXiv:2202.02788v3`, submitted 2022-02-06, revised 2022-02-27; canonical URL https://arxiv.org/abs/2202.02788; published in *Combinatorica* 43, 2023, https://doi.org/10.1007/s00493-023-00027-6)
- **Copyright**: Copyright © 2022–2023 Ralph Keusch, retained under CC BY 4.0.
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization License**: The Lean 4 formalization code (`Papers/arxiv_2202_02788.lean` and `Papers/arxiv_2202_02788/*.lean`) together with `README.md` are licensed under the Apache License 2.0 (`Apache-2.0`, https://www.apache.org/licenses/LICENSE-2.0).
- **Disclaimer of Warranties**: The source preprint is licensed as-is without warranties of any kind, as set forth in Section 5 of CC BY 4.0.
- **Modifications & Adaptation**: These Lean 4 modules (`Papers/arxiv_2202_02788.lean` and `Papers/arxiv_2202_02788/*.lean`) together with `README.md` constitute an AI-generated formalization adapted from the source preprint.
- **Non-Endorsement**: No endorsement by the original author is implied.

## Mathematical Scope

This directory contains an unconditional formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of every theorem and lemma in Ralph Keusch's paper *"Vertex-Coloring Graphs with 4-Edge-Weightings"* (`arXiv:2202.02788v3`). No custom axioms or `sorry` placeholders are used.

Given a finite simple graph $G = (V, E)$ and an edge weighting $\omega : E \to \{1, \dots, k\}$, the weighted degree of a vertex $v \in V$ is

$$
s_\omega(v) := \sum_{w \in N(v)} \omega(\{v, w\}).
$$

An edge weighting $\omega$ is *vertex-coloring* if $s_\omega(u) \ne s_\omega(v)$ for every edge $\{u, v\} \in E$. A graph containing a connected component isomorphic to $K_2$ (an isolated edge) admits no vertex-coloring edge weighting. The **1–2–3 conjecture** of Karoński, Łuczak, and Thomason (2004) asserts that $k = 3$ suffices for every finite simple graph without a $K_2$ component; Keusch establishes the general upper bound $k = 4$:

- **Theorem 1**: Every finite simple graph $G$ without a connected component isomorphic to $K_2$ (`G.HasNoIsolatedEdge`) admits an edge weighting $\omega : E(G) \to \{1, 2, 3, 4\}$ (`ω : G.EdgeLabeling ℕ` with `1 ≤ ω e ∧ ω e ≤ 4`) such that `ω.weightedDegree u ≠ ω.weightedDegree v` for every adjacent pair `G.Adj u v`. Formally: `Papers.arxiv_2202_02788.exists_fourEdgeWeighting`, `Papers.arxiv_2202_02788.hasVertexColoringWeighting_four`, and the necessary-and-sufficient equivalence `Papers.arxiv_2202_02788.hasVertexColoringWeighting_four_iff_hasNoIsolatedEdge`.

## Module Mapping

| Source section / item | Lean module | Principal declarations |
|:--- |:--- |:--- |
| General definitions, reductions & cycle-graph characterization (Section 1; Section 2 setup) | `PaperLib.Combinatorics.SimpleGraph.EdgeWeighting` | `SimpleGraph.EdgeLabeling.weightedDegree`, `SimpleGraph.EdgeLabeling.IsVertexColoring`, `SimpleGraph.EdgeLabeling.IsKWeighting`, `SimpleGraph.HasVertexColoringWeighting`, `SimpleGraph.HasNoIsolatedEdge`, `SimpleGraph.hasVertexColoringWeighting_of_forall_connected_ge_three`, `SimpleGraph.Connected.exists_connected_induce_compl_singleton`, `SimpleGraph.IsMaxCut.connected_between`, `SimpleGraph.hasVertexColoringWeighting_cycleGraph_two_iff`, `SimpleGraph.not_hasVertexColoringWeighting_cycleGraph_two_of_not_dvd` |
| Lemma 2 (Section 2) & cut-edge path modification | `Papers.arxiv_2202_02788.FlowLemma` | `Papers.arxiv_2202_02788.FourEdgeWeighting.IsEdgeOrientation`, `Papers.arxiv_2202_02788.FourEdgeWeighting.IsSameSideOrientation`, `Papers.arxiv_2202_02788.FourEdgeWeighting.FlowVertex`, `Papers.arxiv_2202_02788.FourEdgeWeighting.FlowArc`, `Papers.arxiv_2202_02788.FourEdgeWeighting.exists_flow_card_eq`, `Papers.arxiv_2202_02788.FourEdgeWeighting.exists_flow_eq_card_of_isEdgeOrientation`, `Papers.arxiv_2202_02788.FourEdgeWeighting.exists_edgeDisjoint_paths`, `Papers.arxiv_2202_02788.FourEdgeWeighting.exists_edgeDisjoint_paths_of_isEdgeOrientation`, `Papers.arxiv_2202_02788.FourEdgeWeighting.exists_cutModification`, `Papers.arxiv_2202_02788.FourEdgeWeighting.exists_flow_cycleGraph_five` |
| Lemma 3 (Section 2) | `Papers.arxiv_2202_02788.SingleVertexLemma` | `Papers.arxiv_2202_02788.FourEdgeWeighting.exists_singleVertex_adjustment`, `Papers.arxiv_2202_02788.FourEdgeWeighting.pawGraph`, `Papers.arxiv_2202_02788.FourEdgeWeighting.exists_pawGraph_adjustment` |
| Spanning-tree parity adjustment (Proof of Theorem 1, Section 2) | `Papers.arxiv_2202_02788.ProvisionalWeighting` | `Papers.arxiv_2202_02788.FourEdgeWeighting.exists_provisional_weighting` |
| Theorem 1 (Section 1; proof in Section 2) & intended-domain witnesses | `Papers.arxiv_2202_02788.MainTheorem` | `Papers.arxiv_2202_02788.exists_fourEdgeWeighting`, `Papers.arxiv_2202_02788.hasVertexColoringWeighting_four`, `Papers.arxiv_2202_02788.hasVertexColoringWeighting_four_iff_hasNoIsolatedEdge`, `Papers.arxiv_2202_02788.cycleGraph_five_fourEdgeWeighting_witness`, `Papers.arxiv_2202_02788.cycleGraph_five_sum_bot_witness`, `Papers.arxiv_2202_02788.top_fin_two_sum_cycleGraph_five_not_fourEdgeWeighting` |
| Paper umbrella | `Papers.arxiv_2202_02788` | Re-exports all paper modules |

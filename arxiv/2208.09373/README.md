# Formalization of `arXiv:2208.09373`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Zeev Nutov's paper on minimum-power $k$ edge-disjoint
$st$-paths (`arXiv:2208.09373`), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A $2\sqrt{2k}$-approximation algorithm for minimum power $k$ edge disjoint $st$-paths* (compiled `main.tex` title; arXiv metadata retains the earlier title *An $2\sqrt{k}$-approximation algorithm for minimum power $k$ edge disjoint $st$ -paths*)
- **Author(s)**: Zeev Nutov
- **Copyright**: Zeev Nutov
- **Source**: https://arxiv.org/abs/2208.09373 (`arXiv:2208.09373v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Results

Every compiled definition, lemma, equation, corollary, tight construction, and theorem in
`main.tex` is formalized in `namespace Papers.arxiv_2208_09373` and exported via
`Papers/arxiv_2208_09373.lean`. For Theorem 1, the formalization provides an explicit executable
Successive Shortest Path algorithm (`minPowerKEDPAlgo`) together with both its exact
$2\sqrt{2k}$-approximation guarantee and a formal multi-tape Turing-machine polynomial-time
computability proof (`Turing.MultiTapeTM.ComputableInPolyTime`) under binary edge weights and
binary parameters `s`, `t`, `k`.

### Statement Correspondence (`main.tex`)

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2208_09373.*`) | Module |
| :--- | :--- | :--- |
| Definitions of $c(G)$, $p_c(v)$, $p_c(G)$, activation (`L61-67, 143-146`) | `edgeCost`, `nodePower`, `powerCost`, `activatedGraph`, `le_activatedGraph_nodePower`, `powerCost_le_sum_of_le_activatedGraph`, `powerCost_le_two_mul_edgeCost` | `Defs.lean` |
| Minimal $k$-$st$-edge/arc-connectivity (`L90, 149-151, 315-319`) | `HasEdgeDisjointPaths`, `IsMinimallyEdgeConnected`, `DigraphHasArcDisjointPaths`, `DigraphIsMinimallyArcConnected`, `MultidigraphIsMinimallyArcConnected`, `NetworkIsMinimallyConnected` | `Defs.lean` |
| Lemma 2 (`L322-371`) | `exists_minCut_ordering_network`, `exists_minCut_ordering_multidigraph`, `exists_minCut_ordering_digraph` | `MinCutOrdering.lean` |
| Lemma 3 (`L373-425`) | `card_arcs_le_sqrt_two_mul_of_ordering` | `EdgeDensity.lean` |
| Minimal orientation of $k$ paths (`L315-317`) | `exists_minimal_orientation` | `EdgeDensity.lean` |
| Lemma 1 (`L230-234, 427-436`) | `card_induced_arcs_le_sqrt_two_mul`, `card_induced_edges_le_sqrt_two_mul` | `EdgeDensity.lean` |
| Corollary 1 (`L189-192`) | `card_edges_le_sqrt_two_mul_card_verts`, `card_arcs_le_sqrt_two_mul_card_verts` | `EdgeDensity.lean` |
| Equation (1) (`L241-243`) | `sum_min_nodeWeight_le_sqrt_two_mul` | `PowerBound.lean` |
| Theorem 2 (`L153-157, 237-263`) | `edgeCost_le_sqrt_two_mul_powerCost` | `PowerBound.lean` |
| Tight example $G_\ell$ (`L272-309`) | `TightVert`, `tightGraph`, `card_tightVert`, `card_edgeFinsetOf_tightGraph`, `isMinimallyEdgeConnected_tightGraph`, `exists_tight_example` | `TightExample.lean` |
| Theorem 1 — real-cost reduction (`L138-140, 159-166`) | `powerCost_le_two_sqrt_two_mul_of_minEdgeCost`, `exists_two_sqrt_two_mul_approx_real` | `PowerBound.lean` |
| Theorem 1 — executable SSP & approximation (`L138-140, 159-166`) | `MinPowerKEDPInstance`, `minPowerKEDPAlgo`, `sspFlow_correct`, `minPowerKEDPAlgo_isApprox` | `BellmanFord.lean`, `Algorithm.lean` |
| Theorem 1 — polynomial-time complexity (`L138-140, 159-166`) | `encMinPowerKEDPInstance`, `computableInPolyTime_minPowerKEDPAlgo`, `theorem_t2_polyTime_approx` | `PolyTime.lean` |
| Concrete non-degenerate witnesses | `witness_minimallyEdgeConnected_undirected`, `witness_minimallyArcConnected_digraph`, `witness_minPowerKEDPInstance` | `Witnesses.lean` |

## Formalization Notes

- **Manuscript version and title alignment**: The arXiv landing-page metadata for `arXiv:2208.09373` (initial submission August 2022) retains the earlier title *"An $2\sqrt{k}$-approximation algorithm for minimum power $k$ edge disjoint $st$ -paths"*, whereas the compiled `main.tex` manuscript formalized here (a revised 2023+ version citing `arXiv:2307.12646`) is titled *"A $2\sqrt{2k}$-approximation algorithm for minimum power $k$ edge disjoint $st$-paths"* and proves the $2\sqrt{2k}$ approximation ratio and $\sqrt{2k}$ extremal density bounds.
- **Axiom hygiene**: All theorems, lemmas, corollaries, and complexity proofs depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Upstream Reuse

This formalization builds directly on canonical `Mathlib` and `CslibFrontier` libraries:

- **`Mathlib`**: `SimpleGraph`, `SimpleGraph.Walk`, `SimpleGraph.Walk.IsPath`, `SimpleGraph.deleteEdges`, `Digraph`, `Sym2`, `Finset`, `Real.sqrt`.
- **`CslibFrontier` (Max-Flow, Menger & Min-Cost Flow)**:
  - `Cslib.Algorithms.Lean.MaxFlow.Network`, `Network.Flow`, `Network.IsCut`, `Network.cutCapacity`, `Network.Flow.exists_flowPaths` (`CslibFrontier.Algorithms.Lean.MaxFlow.{Basic, Decomposition}`).
  - `Cslib.Algorithms.Lean.MaxFlow.exists_arcDisjoint_iff_forall_cut`, `exists_arcCap_iff_forall_isCut`, `exists_edgeDisjoint_iff_forall_cut` (`CslibFrontier.Algorithms.Lean.MaxFlow.Menger`).
  - `Cslib.Algorithms.Lean.MaxFlow.CostNetwork`, `CostNetwork.ofNetwork`, `CostNetwork.CompSlackness`, `CostNetwork.isMinCost_iff_exists_compSlackness` (`CslibFrontier.Algorithms.Lean.MaxFlow.MinCostFlow`).
  - `Cslib.Digraph.IsDipath`, `Cslib.Digraph.ArcDisjoint`, `Cslib.Multidigraph.IsDipath` (`CslibFrontier.Foundations.Combinatorics.{Digraph, Multidigraph}.Connectivity`).
- **`CslibFrontier` (Multi-Tape Turing-Machine Polynomial Time)**:
  - `Turing.MultiTapeTM.ComputableInPolyTime`, `enc_structure`, `encUnary`, `encNat`, `encIntBin`, `encList`, `encOption`, `encPair`, and the polynomial-time combinator libraries in `CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.*`.

## Building and Verification

```bash
lake build
lake exe module-system Papers.arxiv_2208_09373
lake exe axioms --module Papers.arxiv_2208_09373
lake exe runLinter --no-build
```

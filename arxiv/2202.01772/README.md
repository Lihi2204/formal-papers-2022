# How to find all connections in the Pantelides algorithm for delay differential-algebraic equations (`arXiv:2202.01772v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Daniel Collin, *"How to find all connections in the Pantelides algorithm for delay differential-algebraic equations"* (`arXiv:2202.01772v1`).

## Formalization Notes

### 1. Omitted Connectedness Hypothesis in Lemma 3.7(2)

- **Source location**: `arXiv:2202.01772v1` (`Paper_Daniel_Collin.tex`, Section 3, Lemma 3.7, item 2).
- **Source statement**: For a directed graph $G$ and root vertex $r$, the lemma asserts equivalence among:
  1. $G$ is an arborescence with root $r$,
  2. $G$ is a branching and $\delta^-(r) = \emptyset$,
  3. $\delta^-(r) = \emptyset$ and there exists a unique directed path from $r$ to $v$ for every vertex $v$ in $G$.
- **Note**: By Definition 3.5(4)–(5) (citing `\cite[Definitions 6.20, 6.22]{algmath}`), a *branching* is a directed graph whose underlying undirected graph is a forest and in which every vertex has in-degree at most $1$, whereas an *arborescence* is a *connected* branching. Without requiring that the underlying undirected graph of $G$ be connected (or that $G$ have $|V| - 1$ arcs), condition (2) is strictly weaker than conditions (1) and (3): any disconnected branching with $\delta^-(r) = \emptyset$ (for example, $V = \{\mathrm{false}, \mathrm{true}\}$ with empty arc set $B = \emptyset$ and root $r = \mathrm{false}$) satisfies (2) while failing (1) and (3).
- **Formalized counterexample**: `Papers.arxiv_2202_01772.counterexample_lemma_arborescence_disconnected` in [`ArborescenceCriteria.lean`](Papers/arxiv_2202_01772/ArborescenceCriteria.lean) proves on `V = Bool`, `B = ∅`, and `r = false` that `TauCeti.IsBranching (arcSetToSigma B)` and `(B.filter fun e ↦ e.2 = false).card = 0`, whereas `¬ TauCeti.IsRootedArborescence false (arcSetToSigma B)`.
- **Formalized statement**: Adding connectedness of the underlying undirected graph `(TauCeti.underlyingMultigraph (arcSetToSigma B)).Connected` to item (2) restores the three-way equivalence, proved in `Papers.arxiv_2202_01772.lemma_arborescence_tfae` in [`ArborescenceCriteria.lean`](Papers/arxiv_2202_01772/ArborescenceCriteria.lean).

### 2. Empty $C_{F_j}$ Edge Case in Definition 3.1 and Theorem 3.8

- **Source location**: `arXiv:2202.01772v1` (`Paper_Daniel_Collin.tex`, Section 3, Definition 3.1 and Theorem 3.8).
- **Source statement**: Definition 3.1 defines a connection $\mathcal{C}$ for an exposed equation $F_j$ as a set of connected alternating paths in which each $F_\ell \in C_{F_j}$ occurs once as target and there is at least one alternating path starting in $F_j$; Theorem 3.8 states a bijection between connections $\mathcal{C}$ and spanning arborescences $\mathcal{H} \subseteq H$ rooted at $F_j$.
- **Note**: When $C_{F_j} = \emptyset$, the connection graph $H = (\{F_j\}, \emptyset)$ has a unique spanning arborescence $\mathcal{H} = (\{F_j\}, \emptyset)$ with empty edge set, whereas no alternating path starts in $F_j$. In `Papers.arxiv_2202_01772.IsConnection` ([`ConnectionGraph.lean`](Papers/arxiv_2202_01772/ConnectionGraph.lean)), the requirement of an alternating path starting at $F_j$ is therefore guarded by `(reachableEquations G M F_j).Nonempty`, making $\mathcal{C} = \emptyset$ the unique connection when $C_{F_j} = \emptyset$ and preserving Theorem 3.8 (`connectionEquivArborescence`) unconditionally. When $C_{F_j}$ is nonempty and finite, `isConnection_iff_transGen` proves equivalence with directed reachability from $F_j$.

## Source & Attribution

- **Title**: *How to find all connections in the Pantelides algorithm for delay differential-algebraic equations*
- **Author(s)**: Daniel Collin
- **Copyright**: Copyright © 2022 Daniel Collin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.01772 (`arXiv:2202.01772v1`); arXiv math.DS (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, theorems, corollaries, algorithms, and worked examples in Sections 1–6 of `arXiv:2202.01772v1` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms:

- **Formalized**: DDAE graphs and shifting graphs; highest-shift matchings and exposed equations; alternating paths and reachable equation sets $C_{F_j}$; explicit vs. implicit connections; tree and arborescence characterizations (Lemmas 3.6 and 3.7); connection digraph $H = (V_H, E_H)$; the bijection between connections for $F_j$ and spanning arborescences of $H$ rooted at $F_j$ (Theorem 3.8) and cycle-freeness of connections (Corollary 3.9); Gabow–Myers bridge characterization, arc-replacement and descendant-closure lemmas, Algorithms 1–2 (`growAux`, `enumSpanningTrees`), and their full soundness, completeness, and duplicate-freeness proofs; Algorithm 3 (`findAllConnections`) and `findImplicitConnections` with exactness and duplicate-freeness proofs; worked DDAE examples (Examples 2.1, 3.4, 5.1, and 5.2) and the Section 6 parametric $n \times (n - 1)$ shifting-graph scenarios (including the exact $(n - 1)!$ connection count for Scenario 2).
- **Out of scope**: Empirical MATLAB CPU wall-clock timings in Tables 1–3 of Section 6 (hardware-dependent runtime measurements).

## Section-to-Module Mapping

| Paper Section / Result | Lean Module (`Papers.arxiv_2202_01772.*`) | Key Declarations |
| --- | --- | --- |
| Sections 1–2: DDAE graph $G$, shifting graph $G^S$, matching $\mathcal{M}$, exposed $F_j$, alternating paths $C_{F_j}$, explicit/implicit connections | [`ShiftingGraph`](Papers/arxiv_2202_01772/ShiftingGraph.lean) | `ShiftedDiffVar`, `ShiftEquivClass`, `ddaeGraph`, `shiftingGraph`, `IsHighestShiftMatching`, `IsExposed`, `IsAltStep`, `AltPath`, `reachableEquations`, `reachableEquations_iff_transGen`, `IsExplicitConnection`, `IsImplicitConnection` |
| Section 3, Definition 3.5, Lemma 3.6, Lemma 3.7 | [`ArborescenceCriteria`](Papers/arxiv_2202_01772/ArborescenceCriteria.lean) | `arcSetToSigma`, `IsSpanningArborescence`, `lemma_tree_iff_card_and_connected`, `IsDirectedArcPath`, `lemma_arborescence_tfae`, `counterexample_lemma_arborescence_disconnected` |
| Section 3, Definitions 3.1–3.2, Remark 3.3, Theorem 3.8, Corollary 3.9 | [`ConnectionGraph`](Papers/arxiv_2202_01772/ConnectionGraph.lean) | `IsConnection`, `ConnectionVertex`, `connectionRoot`, `connectionDigraph`, `matchedVarOfEdge`, `connectionToArcSet`, `arborescenceToConnection`, `isSpanningArborescence_connectionToArcSet`, `isConnection_arborescenceToConnection`, `connectionEquivArborescence`, `isConnection_iff_transGen`, `corollary_connection_cycle_free` |
| Section 4, Definition 4.1, Gabow–Myers bridge lemmas, Algorithms 1–2 | [`GabowEnumeration`](Papers/arxiv_2202_01772/GabowEnumeration.lean) | `deleteArc`, `IsBridgeFor`, `isDescendant`, `isNondescendant`, `isSpanningArborescence_replace_incoming`, `isBridgeFor_of_descendant_closed`, `growAux`, `enumSpanningTreesOfList`, `enumSpanningTrees` |
| Section 4, Correctness & duplicate-freeness of Algorithms 1–2 (Gabow–Myers Theorem 1, Lemma 2) | [`GabowCorrectness`](Papers/arxiv_2202_01772/GabowCorrectness.lean) | `GrowInvariant`, `growAux_spec`, `enumSpanningTreesOfList_spec`, `enumSpanningTreesOfList_nodup`, `enumSpanningTrees_spec`, `enumSpanningTrees_nodup` |
| Section 5, Algorithm 3 & implicit connection extraction | [`ConnectionAlgorithm`](Papers/arxiv_2202_01772/ConnectionAlgorithm.lean) | `arborescenceToConnectionOfAssign`, `findAllConnectionsOfList`, `findAllConnections`, `findAllConnections_spec`, `findAllConnections_nodup`, `findImplicitConnections`, `findImplicitConnections_spec` |
| Sections 2, 3, 5, 6: Examples 2.1/3.4/5.1/5.2 & Section 6 scenarios | [`Examples`](Papers/arxiv_2202_01772/Examples.lean) | `example1Occurs`, `example1_isHighestShiftMatching`, `example1_connections`, `example1_explicit_implicit`, `example2Occurs`, `example2_isHighestShiftMatching`, `example2_connections`, `example2_all_implicit`, `scenario1Graph`, `scenario2Graph`, `scenario3Graph`, `scenario2_connection_count` |

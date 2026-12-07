# The Existence of $m$-Tree-Connected $(g, f + f' - m)$-Factors (`arXiv:2205.06717v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Morteza Hasanvand's paper on connected and $m$-tree-connected graph factors
with prescribed degree bounds over finite loopless multigraphs.

## Source & Attribution

- **Title**: *The existence of $m$-tree-connected $(g,f+f'-m)$-factors using $(g,f)$-factors and
  $m$-tree-connected $(m,f')$-factors*
- **Author**: Morteza Hasanvand (Department of Mathematical Sciences, Sharif University of
  Technology, Tehran, Iran)
- **Source**: https://arxiv.org/abs/2205.06717 (`arXiv:2205.06717v1`, submitted 2022-05-13)
- **Copyright**: Copyright © 2022 Morteza Hasanvand, retained under the Creative Commons Attribution
  4.0 International License.
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  https://creativecommons.org/licenses/by/4.0/ (full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The original work is licensed "as-is" and provided without
  warranties of any kind, as set forth in Section 5 of the Creative Commons Attribution 4.0
  International Public License (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 files `Papers/arxiv_2205_06717.lean` and
  `Papers/arxiv_2205_06717/*.lean`, together with `README.md`, are an AI-generated
  formalization adapted from `arXiv:2205.06717v1` that translates and machine-checks the paper's
  mathematical definitions, lemmas, theorems, and proofs in Lean 4. No endorsement by or affiliation
  with the original author is implied.

## Formalization Notes

- **Section 3, Lemma 3.1 (, `main.tex:359`, `arXiv:2205.06717v1`)**:
  - **Printed statement**: *"Let $G$ be graph with an $m$-tree-connected factor $H$ and let $xy\in E(G)\setminus E(H)$. If $Q$ is a minimal $m$-tree-connected subgraph of $G$ including $x$ and $y$, then for every $e \in E(Q)$, the graph $H-e+xy$ remains $m$-tree-connected."*
  - **Statement note & counterexample**: Allowing $Q$ to be a minimal $m$-tree-connected subgraph of the ambient graph $G$ rather than of the factor $H$ lets $Q$ route connectivity between $x$ and $y$ through edges of $E(G) \setminus E(H)$, in which case an edge $e \in E(Q) \cap E(H)$ may separate a vertex outside $\{x, y\}$ in $H$ so that $H - e + xy$ is no longer $m$-tree-connected. Concretely, on $G = K_4$ (`Fin 4`, simple, loopless, finite) with $m = 1$, $H$ the spanning path $\{\{0, 2\}, \{2, 1\}, \{1, 3\}\}$, $xy = \{0, 1\} \in E(G) \setminus E(H)$, $Q$ the $2$-edge path $\{\{0, 3\}, \{1, 3\}\}$ (minimal $1$-tree-connected in $G$ containing $0$ and $1$), and $e = \{1, 3\} \in E(Q)$, the graph $H - e + xy$ has edge set $\{\{0, 2\}, \{2, 1\}, \{0, 1\}\}$ and isolates vertex $3$. Formalized under standard Lean axioms as `Papers.arxiv_2205_06717.exists_minimal_isTreeConnected_subgraph_ambient_not_exchange` (`Papers/arxiv_2205_06717/TreeExchange.lean`).
  - **Sharp repair & full downstream proofs**: Both applications of Lemma 3.1 in the proof of Theorem 3.2 (`main.tex:395` and `main.tex:427`) take $Q$ inside the $m$-tree-connected factor itself ($Q \le H$, formalized as `Papers.arxiv_2205_06717.IsMinTreeConnectedWith Q H m x y` in `Papers/arxiv_2205_06717/Defs.lean`). Under this intended condition $Q \le H$, the edge-exchange conclusion holds unconditionally (`Papers.arxiv_2205_06717.isTreeConnected_restrict_sdiff_union_of_isMinTreeConnectedWith` in `Papers/arxiv_2205_06717/TreeExchange.lean`), and all downstream theorems and corollaries (Theorem 3.2, Theorem 3.4, Corollary 3.5 / Theorem 1.3, the equivalence at line 480, and the two-Hamiltonian-path corollary at line 180) are proved in full.

## Mathematical Scope & Foundations

- **Multigraph carrier**: Following Section 1 (`main.tex`, line 139: *"all graphs have no loop, but
  multiple edges are allowed"*), graphs are represented by Mathlib's canonical multigraph type
  `Graph α β` equipped with `[G.Loopless]`, allowing arbitrary parallel edges between distinct
  vertices and specializing to simple graphs via `Graph.Simple`.
- **Reusable graph-factor & tree-connectivity infrastructure**: Degree-set factors
  (`Graph.IsSetFactor`, `Graph.HasSetFactor`), spanning $f'$-trees (`Graph.IsSpanningFTree`,
  `Graph.HasSpanningFTree`), Hamiltonian path reductions (`Graph.HasHamiltonianPath`), and
  $m$-tree-connectivity (`Graph.IsTreeConnected`, Nash–Williams–Tutte partition criterion,
  component non-cut leaf matchings, and fundamental spanning-tree edge exchange) are formalized in
  `PaperLib.Combinatorics.GraphFactor.SetFactor` and
  `PaperLib.Combinatorics.EdgeConnectivity.TreeConnectivity`, building on
  `PaperLib.Combinatorics.GraphFactor.Multigraph`,
  `PaperLib.Combinatorics.Graph.TreePacking`, and `TauCeti.Combinatorics.Graph`.
- **Scope note on Remark 3.3**: Every formalizable theorem, lemma, corollary, and prose mathematical
  consequence in `arXiv:2205.06717v1` (`main.tex`, lines 101–526) is formalized. Remark 3.3
  (`main.tex`, lines 438–440) is a brief qualitative pointer to external work (`arXiv:1806.07877`)
  noting that analogous arguments apply in $m$-rigid and supermodular settings, without introducing
  definitions or theorem statements in `arXiv:2205.06717v1`.

## Module Overview & Source Correspondence

| Module | Source material in `arXiv:2205.06717v1` (`main.tex`) | Key Lean declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2205_06717/Defs.lean` | Section 3, Lemma 3.1 (, line 359) minimal $m$-tree-connected subgraph predicate | `Papers.arxiv_2205_06717.IsMinTreeConnectedWith`, `isMinTreeConnectedWith_iff`, `.le`, `.left_mem`, `.right_mem`, `.isTreeConnected`, `.eq_of_le`, `.symm` |
| `Papers/arxiv_2205_06717/MatchingTreeExtension.lean` | Section 2, Theorem 2.1 (, lines 206–315) | `Papers.arxiv_2205_06717.exists_isSpanningSubgraph_connected_of_isMatching_of_isSpanningTree` |
| `Papers/arxiv_2205_06717/ConnectedFactors.lean` | Section 1 Theorems 1.1–1.2 & $k$-factor special case (lines 166–178); Section 2 Corollary 2.2 & unlabelled Corollary 2.3 (lines 321–350) | `Papers.arxiv_2205_06717.exists_connected_isGFFactor_of_forall_isMatching_isSpanningFTree`, `exists_connected_isGFFactor_of_hasGFFactor_of_hasSpanningFTree`, `exists_connected_isGFFactor_add_one_of_hasHamiltonianPath`, `exists_connected_isGFFactor_add_one_of_two_le_of_hasHamiltonianPath`, `exists_connected_isSetFactor_pair_of_hasHamiltonianPath`, `exists_connected_isSetFactor_pair_of_isKFactor_of_hasHamiltonianPath`, `exists_disconnected_one_factor_fin4_connected_extension` |
| `Papers/arxiv_2205_06717/TreeExchange.lean` | Section 3, Lemma 3.1 (, lines 358–360) and $K_4$ counterexample | `Papers.arxiv_2205_06717.exists_isMinTreeConnectedWith`, `isTreeConnected_restrict_sdiff_union_of_isMinTreeConnectedWith`, `exists_minimal_isTreeConnected_subgraph_ambient_not_exchange` |
| `Papers/arxiv_2205_06717/TreeConnectedFactors.lean` | Section 1 Theorem 1.3 & disjoint Hamiltonian-path consequence (lines 180–184); Section 3 Theorem 3.2, Theorem 3.4, line 480 equivalence, and unlabelled Corollary 3.5 (lines 365–490) | `Papers.arxiv_2205_06717.exists_isTreeConnected_factor_of_bipartite_deleteEdges`, `exists_isTreeConnected_factor_degree_bounds`, `exists_isTreeConnected_isGFFactor`, `forall_isTreeConnected_factor_degree_bounds_iff_hasGFFactor`, `exists_isTreeConnected_two_of_disjoint_isHamiltonianPath`, `exists_isTreeConnected_two_of_two_le_of_disjoint_isHamiltonianPath`, `exists_isTreeConnected_two_factor_completeGraph_four` |
| `Papers/arxiv_2205_06717.lean` | Paper umbrella re-exporting all modules | Public re-export of `Defs`, `MatchingTreeExtension`, `ConnectedFactors`, `TreeExchange`, and `TreeConnectedFactors` |

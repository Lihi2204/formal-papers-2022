# Path eccentricity of graphs (`arXiv:2202.02599v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper by Renzo Gómez and Juan Gutiérrez, *"Path eccentricity of graphs"*, `arXiv:2202.02599v1` (`https://arxiv.org/abs/2202.02599`, 2022).

## Source & Attribution

- **Title**: *Path eccentricity of graphs*
- **Author(s)**: Renzo Gómez, Juan Gutiérrez
- **Copyright**: Copyright © 2022 Renzo Gómez, Juan Gutiérrez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.02599 (`arXiv:2202.02599v1`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5 of CC BY 4.0).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from `arXiv:2202.02599v1`; no endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

### Statement Discrepancies & Repairs

1. **Right-tail neighborhood inclusion in Corollary 2 and terminal step of Algorithm 3 (`convex.tex`, lines 398–408 and 427–457, `arXiv:2202.02599v1`)**:
   - **Note**: Let $G = (X \cup Y, E)$ be a connected biconvex graph with ordering $X = \{x_1, \dots, x_n\}$ and $Y = \{y_1, \dots, y_m\}$ satisfying Lemma 2, core bipartite permutation graph $G_p = G[\{x_L, \dots, x_R\} \cup Y]$, and complete bipartite decomposition $(K_1, J_1), \dots, (K_k, J_k)$ of $G_p$. Corollary 2 (`convex.tex`, lines 398–408) states both $N_G(x_i) \subseteq V(K_1)$ for $1 \le i \le L$ and $N_G(x_j) \subseteq V(K_k) \cup J_k$ for $R \le j \le n$. While the left-tail inclusion holds because $V(K_1) = N_{G_p}(\ell_X(K_1)) \cup N_{G_p}(\ell_Y(K_1))$ contains $N_G(x_L)$, the right-tail inclusion need not hold when $k \ge 2$ because a neighbor $y \in N_G(x_R)$ can already be absorbed into $K_{k-1}$ before $K_k$ is formed. In addition, in Algorithm 3 (line 16, `convex.tex` line 449), testing $V(P') \cap N_G(x_n) = \emptyset$ rather than $V(P \cdot P') \cap N_G(x_n) = \emptyset$ can append a vertex $u \in N_G(x_n) \cap V(K_{k-1})$ that already lies on the prefix walk $P$ (and when $k = 1$ with $\ell_X(K_1) = r_X(K_1)$ and $r_Y(K_1) \in N_G(x_1)$, concatenating $P = \langle \ell_X(K_1) \rangle$ with $P' = \langle r_Y(K_1), r_X(K_1) \rangle$ repeats $\ell_X(K_1)$).
   - **Lean counterexample**: In [`Biconvex.lean`](Papers/arxiv_2202_02599/Biconvex.lean), `biconvexFirstLastCounterexample` is the $6$-vertex connected biconvex caterpillar on $X = \{x_0, x_1, x_2\}$ and $Y = \{y_0, y_1, y_2\}$ with $N_G(x_0) = \{y_0, y_1\}$, $N_G(x_1) = \{y_1, y_2\}$, and $N_G(x_2) = \{y_1\}$. Its anchors are $L = 0$ and $R = 1$, $G_p = G[\{x_0, x_1\} \cup Y] \cong P_5$ has complete bipartite decomposition $K_1 = \{x_0, y_0, y_1\}$, $J_1 = \emptyset$, $K_2 = \{x_1, y_2\}$, $J_2 = \emptyset$, and `cor_firstlast_second_inclusion_counterexample` verifies that $N_G(x_2) = \{y_1\}$ is disjoint from $V(K_2) \cup J_2 = \{x_1, y_2\}$. On the same graph, `algDomPathBiconvex_literal_line16_not_isPath` verifies that $P = \langle x_0, y_1 \rangle$ and $P' = \langle x_1 \rangle$ satisfy $V(P') \cap N_G(x_2) = \emptyset$, so appending $y_1 \in N_G(x_2)$ yields the non-simple walk $\langle x_0, y_1, x_1, y_1 \rangle$.
   - **Formalization repair**: In [`Biconvex.lean`](Papers/arxiv_2202_02599/Biconvex.lean), `cor_firstlast_left` proves the first inclusion $N_G(x_i) \subseteq V(K_1)$ ($1 \le i \le L$), and `cor_firstlast_right_repaired` proves the sharp right-tail characterization that for every $R \le j \le n$, every $y \in N_G(x_j)$ is adjacent in $G$ to $r_X(K_k)$ and belongs to $V(K_k) \cup J_k$ (when $k = 1$) or $V(K_{k-1}) \cup V(K_k) \cup J_k$ (when $k \ge 2$). Checking membership against the full constructed walk support (`algDomPathBiconvex`) avoids vertex repetition and establishes Theorem 3 (`thm_dompath_biconvex`) and Corollary 3 (`cor_biconvexbound`, $\mathrm{pe}(G) \le 1$) as stated in the paper.

2. **Connectivity hypothesis $k \ge 2$ in Corollary 5 (`kcon.tex`, lines 285–287, `arXiv:2202.02599v1`)**:
   - **Note**: Corollary 5 states that if $G$ is a $k$-connected graph on $n$ vertices with $k > (n - 4)/5$, then $G$ has a dominating path, deduced directly from Theorem 5 ($\mathrm{pe}(G) \le (n + k)/(3k + 2)$). Theorem 5 requires $k \ge 2$, which is not repeated in Corollary 5; for $k = 1$ and $n = 7$, the inequality $1 > (7 - 4)/5 = 3/5$ holds, whereas a $1$-connected $7$-vertex graph can have path eccentricity $2$.
   - **Lean counterexample**: In [`KConnected.lean`](Papers/arxiv_2202_02599/KConnected.lean), `counterexample_cor_k_conn_dom_k_eq_one` shows that `subdividedClaw 2` (obtained by subdividing each edge of $K_{1,3}$ once) is $1$-vertex-connected on $n = 7$ vertices with $1 > (7 - 4)/5$, yet has `pathEccent (subdividedClaw 2) = 2` and therefore admits no $1$-dominating path.
   - **Formalization repair**: [`KConnected.lean`](Papers/arxiv_2202_02599/KConnected.lean) proves the sharp $k \ge 2$ statement `cor_k_conn_dom_of_two_le` (every $k$-vertex-connected graph on $n$ vertices with $k \ge 2$ and $k > (n - 4)/5$ satisfies $\mathrm{pe}(G) \le 1$ and admits a $1$-dominating path), together with the sharp $k = 1$ companion `cor_connected_dom_of_card_le_six` from Theorem 4 (every connected graph on $n \le 6$ vertices admits a $1$-dominating path).

## Scope

Every mathematical definition, algorithm construction, lemma, proposition, theorem, corollary, tightness family, and counterexample compiled in `main.tex` (`arXiv:2202.02599v1`) is formalized inside `namespace Papers.arxiv_2202_02599`:

* **Algorithmic complexity boundary**:
  For Algorithms 1–3 (`alg:2dom-path-convex`, `alg:dom-path`, `alg:dom-path-biconvex`), the combinatorial path constructions, termination/step bounds (`length_algTwoDomPathConvex_le_two_mul_ncard`), and $\ell$-domination correctness proofs (`thm_convex_alg`, `thm_dompath`, `thm_dompath_biconvex`) are formalized on `SimpleGraph`; RAM-model $\mathcal{O}(|V(G)| + |E(G)|)$ running-time claims depending on PQ-tree / partition-refinement data structures are outside the graph-theoretic scope.
* **Statement discrepancies & repairs**:
  Two compiled statement discrepancies in `arXiv:2202.02599v1` (the right-tail neighborhood inclusion in Corollary 2 / guard in Algorithm 3, and the omitted $k \ge 2$ hypothesis in Corollary 5) are documented with compiling counterexamples and sharp amended theorems in `## Formalization Notes`.

## Section-to-Module Map

| Paper section / label | Lean module (`Papers/arxiv_2202_02599/`) | Summary of formalized content |
|:--- |:--- |:--- |
| Section 1 | [`Defs.lean`](Papers/arxiv_2202_02599/Defs.lean) | `distToSet`, `walkEccent`, `pathEccent` ($\mathrm{pe}(G)$), `IsDominatingPath`, `IsCentralPath`, `IsLongestPath`, `HasCentralLongestPaths`, radius & Hamiltonian bridges, and component lower-bound certificate `prop_certificate`. |
| Section 2.1 | [`Convex.lean`](Papers/arxiv_2202_02599/Convex.lean) | Convex orderings, $X$-convex and convex bipartite graphs, extreme neighbors $\ell(y), r(y)$, greedy path `algTwoDomPathConvex`, `thm_convex_alg`, `cor_convexbound` ($\mathrm{pe}(G) \le 2$), and $k$-connected convex tightness family `convexTightGraph`. |
| Section 2.2 | [`StrongOrdering.lean`](Papers/arxiv_2202_02599/StrongOrdering.lean) | `IsPermutationGraph`, `IsBipartitePermutationGraph`, `IsStrongBipartiteOrdering`, and Spinrad–Brandstädt–Stewart strong-ordering equivalence. |
| Section 2.2 (Properties (a)–(g)) | [`CompleteBipartiteDecomp.lean`](Papers/arxiv_2202_02599/CompleteBipartiteDecomp.lean) | Uehara–Valiente complete bipartite decomposition $(K_i, J_i)$ of connected bipartite permutation graphs and structural properties `(a)`–`(g)`. |
| Section 2.2 | [`BipartitePermutation.lean`](Papers/arxiv_2202_02599/BipartitePermutation.lean) | Algorithm 2 (`algDomPathBPG`), `thm_dompath`, and $\mathrm{pe}(G) \le 1$ on connected bipartite permutation graphs. |
| Section 4.2 (Cerioli et al., 2018) | [`CerioliLongestBPG.lean`](Papers/arxiv_2202_02599/CerioliLongestBPG.lean) | Canonical Hamiltonian path structure and Cerioli et al. longest-path edge-hitting lemma (`cerioli_longestPath_meets_edge`) for bipartite permutation graphs. |
| Section 2.2 | [`BiconvexCore.lean`](Papers/arxiv_2202_02599/BiconvexCore.lean) | `IsBiconvexOrdering`, `IsBiconvexBipartite`, extremal anchors $x_L, x_R$, core subgraph $G_p$, Yu–Chen lemma (`lem_yu`), and Abbas–Stewart lemma (`lem_lorna`). |
| Section 2.2 | [`Biconvex.lean`](Papers/arxiv_2202_02599/Biconvex.lean) | Counterexample & adjusted formulation for Corollary 2, repaired `algDomPathBiconvex`, `thm_dompath_biconvex`, `cor_biconvexbound` ($\mathrm{pe}(G) \le 1$), and $K_{k, k+2}$ tightness. |
| Section 3 | [`KConnected.lean`](Papers/arxiv_2202_02599/KConnected.lean) | Connected bound $\mathrm{pe}(G) \le (n - 1)/3$ + subdivided-$K_{1,3}$ tightness, distance-layer bound, Fan Lemma, longest-path eccentricity bound, $k$-connected bound $\mathrm{pe}(G) \le (n + k)/(3k + 2)$, and $k > (n - 4)/5$ dominating-path threshold. |
| Section 3 | [`KConnectedTightness.lean`](Papers/arxiv_2202_02599/KConnectedTightness.lean) | $K_{k, k+2}$ ($\ell = 1$), subdivided $K_{2,4}$ ($k = 2, \ell \ge 1$), $k$-matchings $G_1 \overset{k}{\equiv} G_2$, chains $P^k_\ell$, glued graphs $H^k_\ell$ with $\mathrm{pe}(H^k_\ell) = \ell$, and exact tightness regimes for $k = 3$, $k = 4$, and $k \ge 5$. |
| Section 4.1 | [`LongestTrees.lean`](Papers/arxiv_2202_02599/LongestTrees.lean) | Minimum-length central paths $P^*$, Cockayne et al. center containment & uniqueness up to reversal, $V(P^*) \subseteq V(P)$ for every longest path $P$ of a tree, and `cor_longest_tree`. |
| Section 4.1 & Section 5 | [`LongestPlanar.lean`](Papers/arxiv_2202_02599/LongestPlanar.lean) | $12$-vertex cactus counterexample, $2$-connected outerplanar (Sysło) and $2$-connected cactus centrality, $40$-vertex $2$-connected planar counterexample, $4$-connected planar centrality (Tutte), and Ore $\delta(G) \ge (n - 1)/2$ threshold. |
| Section 4.2 | [`LongestInterval.lean`](Papers/arxiv_2202_02599/LongestInterval.lean) | AT-free and interval graph $\mathrm{pe}(G) \le 1$ bounds, $3k$-vertex interval graph counterexample family ($k \ge 3$) with longest-path eccentricity $k - 1$, proper interval graphs, Bertossi's Hamiltonian path lemma, and `cor_longest_properinterval`. |
| Section 4.2 | [`LongestConvexBPG.lean`](Papers/arxiv_2202_02599/LongestConvexBPG.lean) | $21$-vertex convex bipartite counterexample (`walkEccent = 4` vs `pathEccent = 2`), non-Hamiltonian longest-path eccentricity $1$, and `cor_longest_bpg` on bipartite permutation graphs. |
| Formalization notes | [`## Formalization Notes`](#formalization-notes) | Documents statement discrepancies, compiling counterexamples, and adjusted formulations for `arXiv:2202.02599v1`. |

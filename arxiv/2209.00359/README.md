# On the Vertex Position Number of Graphs (`arXiv:2209.00359`)

Formalization in Lean 4 of Maya G.S. Thankachy, Elias John Thomas, Ullas Chandran S. V., James Tuite, Gabriele Di Stefano, and Grahame Erskine, *On the Vertex Position Number of Graphs* (`arXiv:2209.00359`, `v1`).

## Formalization Notes

All references below are to `main.tex` (`arXiv:2209.00359`, `v1`).

### 1. Sufficiency and Uniqueness Conditions in Lemma 4.3 (, lines 863–872)

- **Source statement**: Lemma 4.3 states that a vertex $u$ of a connected graph $G$ of order $n$ satisfies $p_u(G) = n - 2$ if and only if either (i) $d(u) = n - 2$, or (ii) $u$ has a neighbour $v$ that is a cutvertex of $G$ and $\{u, v\}$ dominates $G$, "in which case the unique largest $p_u$-set of $G$ is $S_u = V(G) \setminus \{u, v\}$."
- **Discrepancies**:
  1. **Sufficiency in case (ii) (no edges between $N(u) \setminus \{v\}$ and $N^2(u)$)**: In the paper's forward proof (lines 869–871), when $p_u(G) = n - 2$ and $d(u) \le n - 3$, the cutvertex neighbour $v \in N(u)$ is shown to be the *unique* neighbour in $N(u)$ of every vertex in $N^2(u)$, meaning that no vertex $y \in N^2(u)$ is adjacent to any $x \in N(u) \setminus \{v\}$. Without this condition, the literal conditions of (ii) are not sufficient for $p_u(G) = n - 2$: on the 5-vertex graph $G$ on $\{0, 1, 2, 3, 4\}$ with edges $\{0,1\}, \{0,2\}, \{1,3\}, \{2,3\}, \{1,4\}$ and $u = 0, v = 1$, $G$ is connected, $0 \sim 1$, $1$ is a cutvertex separating $4$ from $\{0, 2, 3\}$, and $\{0, 1\}$ dominates $G$, yet $p_0(G) = 2 \ne 3 = n - 2$ (because $0 \sim 2 \sim 3$ is a $0,3$-geodesic passing through $2$).
  2. **Uniqueness requires $d(u) \le n - 3$**: In the paper's proof (lines 867–872), uniqueness of $S_u = V(G) \setminus \{u, v\}$ is derived after separating out $d(u) = n - 2$. When both (i) and (ii) hold simultaneously—namely $d(u) = n - 2$ and $u$'s unique neighbour $v$ is a cutvertex dominating $G$, which occurs for an endpoint $u = 0$ of the path graph $P_3$ ($n = 3$, $v = 1$)—both $N(u) = \{1\}$ and $V(P_3) \setminus \{0, 1\} = \{2\}$ are $0$-position sets of maximum cardinality $n - 2 = 1$.
- **Counterexamples and amended statements** (`Papers/arxiv_2209_00359/Characterisation.lean`):
  - `lemma43_converse_cut_dom_counterexample` proves that on the 5-vertex graph `lemma43ConverseCounterexampleGraph` with $u = 0$ and $v = 1$, $G$ is connected, $0 \sim 1$, $1$ is a cutvertex, and $\{0, 1\}$ dominates $G$, yet $p_0(G) = 2 \ne 3 = 5 - 2$.
  - `lemma43_uniqueness_degree_n_sub_two_counterexample` proves that on `pathGraph 3` with $u = 0$ and $v = 1$, all hypotheses of case (ii) hold ($p_0(P_3) = 1 = 3 - 2$, $0 \sim 1$, $1$ is a cutvertex, and $\{0, 1\}$ dominates $P_3$), while both $\{1\}$ and $\{2\}$ are $0$-position sets of cardinality $1$.
  - `vertexPositionNum_eq_card_sub_two_iff` proves the sharp equivalence $p_u(G) = n - 2 \iff \text{(i)} \lor \text{(ii')}$ for every connected finite graph of order $n \ge 3$, where $\text{(ii')}$ includes the no-edge condition between $N(u) \setminus \{v\}$ and $N^2(u)$; `unique_maximum_isVertexPositionSet_of_vertexPositionNum_eq_card_sub_two` proves uniqueness of both $v$ and $S_u = V(G) \setminus \{u, v\}$ under the sharp hypothesis $d(u) \le n - 3$.

### 2. Edge-Addition Typo in Algorithm A Line 12 (, , lines 1058–1072)

- **Source statement**: In Algorithm A, for each $u \in V(G - x)$, a breadth-first search dequeues $v$ from $Q$ and inspects each $w \in N_G(v) \setminus R$ with $D[w] > D[v]$; when $D[w] > D[u] + 1$, line 12 writes `add uv to E(G)`.
- **Note**: Adding $uv$ instead of $uw$ connects $u$ to the intermediate queue vertex $v$ rather than the newly discovered vertex $w$. On the path graph $P_4$ with vertices $0 \sim 1 \sim 2 \sim 3$ and root $x = 0$, when $u = 1$ dequeues $v = 2$ and inspects $w = 3$ ($D[3] = 3 > D[1] + 1 = 2$), `add uv` re-adds the already-present edge $\{1, 2\}$ and omits the chord $\{1, 3\}$ of $(P_4)^*_0$, leaving $\alpha(G_{\mathrm{raw}} - 0) = 2 \ne 1 = p_0(P_4)$. Replacing `add uv` by `add uw` constructs $G^*_x$ as defined in Definition 5.3 (lines 907–909) and claimed in Theorem 5.7 (lines 1083–1091).
- **Counterexample and amended statement** (`Papers/arxiv_2209_00359/Complexity.lean`):
  - `algorithmA_line12_typo_counterexample` proves that on `pathGraph 4` with $x = 0$, the literal `add uv` transition (`algorithmARawGraphOn`) omits the edge $\{1, 3\}$ present in `(geodesicClosureGraph (pathGraph 4) 0)` and produces $\alpha(G_{\mathrm{raw}} - 0) = 2 \ne 1 = p_0(P_4)$.
  - `algorithmAGraph_eq_geodesicClosureGraph` and `algorithmAGraph_correct` formalize the corrected `add uw` BFS construction `algorithmAGraph` and prove that `algorithmAGraph G x = geodesicClosureGraph G x` and that any maximum independent set of `(algorithmAGraph G x) - x` yields a maximum $x$-position set of cardinality $p_x(G)$.

## Source & Attribution

- **Title**: *On the Vertex Position Number of Graphs*
- **Author(s)**: Maya G.S. Thankachy, Elias John Thomas, Ullas Chandran S. V., James Tuite, Gabriele Di Stefano, Grahame Erskine
- **Copyright**: Copyright © 2022 Maya G.S. Thankachy, Elias John Thomas, Ullas Chandran S. V., James Tuite, Gabriele Di Stefano, Grahame Erskine (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.00359 (`arXiv:2209.00359`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, corollaries, algorithms, and TikZ figure examples across Sections 1–5 of `arXiv:2209.00359` (`v1`, `main.tex`) are formalized and proved in Lean 4 **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

- **Open Problem 2.4**: The paper asks whether $\mathrm{vp}(G) / \mathrm{vp}^-(G)$ is bounded for connected graphs (`main.tex`, lines 512–514). Immediately preceding this question, Lemma 2.3 constructs the connected family $G(r)$ ($r \ge 3$) with $\mathrm{vp}^-(G(r)) = r$ and $\mathrm{vp}(G(r)) = 6r - 4$, which is formalized in `Papers/arxiv_2209_00359/SeparatingGraph.lean`.
- **Statement discrepancies**: Two minor statement discrepancies in Lemma 4.3 (the missing no-edge condition between $N(u) \setminus \{v\}$ and $N^2(u)$ in case (ii), and uniqueness requiring $d(u) \le n - 3$) and Algorithm A line 12 (`add uv` vs `add uw`) are documented in `## Formalization Notes`, accompanied by compiling counterexamples and proved repairs.

## Module Overview

| Module | Paper Section | Key Formalized Results |
|:--- |:--- |:--- |
| [`Papers/arxiv_2209_00359.lean`](Papers/arxiv_2209_00359/) | Umbrella | Re-exports all modules of `Papers.arxiv_2209_00359` |
| [`Defs.lean`](Papers/arxiv_2209_00359/Defs.lean) | Sections 1–2 | `IsVertexPositionSet`, `vertexPositionNum` ($p_x$), `upperVertexPositionNum` ($\mathrm{vp}$), `lowerVertexPositionNum` ($\mathrm{vp}^-$), disconnected component decomposition (`vertexPositionNum_eq_card_compl_add`), isolated-vertex characterization (`upperVertexPositionNum_eq_card_iff`), and $\mathrm{vp}(G) \ge \mathrm{gp}(G) - 1$ (`generalPositionNum_sub_one_le_upperVertexPositionNum`) |
| [`Bounds.lean`](Papers/arxiv_2209_00359/Bounds.lean) | Section 2 | Degree bounds (`lem:degree bound`), eccentricity/diameter/radius lower and upper bounds (`eccentricity bound`, `lem:eccentricity upper bound`), path characterization (`cor:path`), join formula (`upperVertexPositionNum_completeJoin`), degree lower bounds $\mathrm{vp}^-(G) \ge \lceil(\Delta+1)/3\rceil$ and $\lceil\Delta/2\rceil$ with Figure 2.3 tightness witnesses, and $\mathrm{vp}(G) \le n - \mathrm{rad}(G) - 1$ for $\mathrm{rad}(G) \ge 3$ |
| [`BoundaryNordhaus.lean`](Papers/arxiv_2209_00359/BoundaryNordhaus.lean) | Section 2 | Figure 2.1 & Table 1 evaluations (`fig21Graph`), boundary $x$-position sets (`pro:boundary`, `isVertexPositionSet_boundaryVerts`, Figure 2.4 witness), and Nordhaus–Gaddum bounds $n - 1 \le \mathrm{vp}(G) + \mathrm{vp}(\overline{G}) \le 2n - 1$ with equality characterizations and $C_n$ tightness (`thm:Nordhasu Gaddum`) |
| [`SeparatingGraph.lean`](Papers/arxiv_2209_00359/SeparatingGraph.lean) | Section 2 | Separating graph family $G(r)$ (`Figure 2.2`, `sepGraph`) with $\mathrm{vp}^-(G(r)) = r$, $\mathrm{gp}(G(r)) = 2r$, and $\mathrm{vp}(G(r)) = 6r - 4$ for $r \ge 3$ |
| [`GraphClasses.lean`](Papers/arxiv_2209_00359/GraphClasses.lean) | Section 3 | Constant-distance components of $x$-position sets (`lem:constant distance`), bipartite bound $\mathrm{vp}(G) \le \alpha(G)$ (`thm:bipartite graphs`), complete multipartite formulas (`thm:multipartite graphs`), cut-vertex-free maximum $x$-position sets (`exists_maximum_isVertexPositionSet_not_isCutVertex`), block graphs (`vertexPositionNum_of_isBlockGraph`), and trees (`cor:trees`) |
| [`GirthKneser.lean`](Papers/arxiv_2209_00359/GirthKneser.lean) | Section 3 | Girth upper bound (`girth bound`, `vertexPositionNum_le_card_sub_ball_of_girth`), Petersen graph Figure 3.1 witness (`petersen_girth_bound_tight`), and eventual Kneser graph formula $\mathrm{vp}(K(n, k)) = \binom{n - k}{k}$ (`thm:Kneser`) |
| [`Characterisation.lean`](Papers/arxiv_2209_00359/Characterisation.lean) | Section 4 | Characterizations of $\mathrm{vp}(G) = n - 1$ and $\mathrm{vp}^-(G) = n - 1$ (`cor:position num n-1`), cycles $\mathrm{vp}^-(G) = \mathrm{vp}(G) = 2$ (`cor:cycles`), $p_u(G) = n - 2$ (`lem:vertex position n-2` + `lemma43_uniqueness_degree_n_sub_two_counterexample`, `lemma43_converse_cut_dom_counterexample`), $\mathrm{vp}^-(G) = \mathrm{vp}(G) = n - 2$ (`thm:K_2,2,2,2`), and $\mathrm{vp}^-(G) = n - 2, \mathrm{vp}(G) = n - 1$ |
| [`Complexity.lean`](Papers/arxiv_2209_00359/Complexity.lean) | Section 5 | Reduced graph $\widetilde{G}_x$ (`reducedGraph`), geodesic closure graph $G^*_x$ (`geodesicClosureGraph`, Figure 5.1 witness), comparability-graph lemma (`isComparabilityGraph_geodesicClosureGraph`), independent-set reductions (`lem:equiv`, `lem:is`), BFS construction (`algorithmAGraph`, `algorithmA_line12_typo_counterexample`), and complexity bounds $O(nm\log(n^2/m))$ (`theo:comp`) and $O(n^4\log n)$ |

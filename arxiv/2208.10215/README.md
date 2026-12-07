# On the Monophonic Convexity in Complementary Prisms (`arXiv:2208.10215v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All notes below refer to the compiled LaTeX source `main.tex` of `arXiv:2208.10215v2` (*On the monophonic convexity in complementary prisms*, Neethu P. K., Ullas Chandran S. V., and Julliano R. Nascimento).

### 1. Theorem 3.2 (Section 3, `main.tex` lines 193–227)

- **Source statement (`arXiv:2208.10215v2`)**: For a disconnected graph $G$ with connected components $\{G_i\}_{i \in [r]}$ and minimum component order $k$, Theorem 3.2 states
  $$c_m(G\overline{G}) = \begin{cases} 2n(G) - 1 & \text{if } k = 1, \\ \max\!\big\{\omega(G),\, \alpha(G) + 2 - \min_{i \in [r]} \alpha(G_i)\big\} & \text{otherwise.} \end{cases}$$
- **Analysis**: When $k = 1$, an isolated vertex of $G$ is simplicial in $G\overline{G}$, and $c_m(G\overline{G}) = 2n(G) - 1$ holds as stated. When $k \ge 2$, let $l = \min_{i \in [r]} \alpha(G_i)$. In Case 3 of the proof ($S_G \neq \emptyset$ and $S_{\overline{G}} \neq \emptyset$, lines 223–226), the construction sets $H = \{u, \overline{u}\} \cup (\overline{I} \setminus V(\overline{G_i}))$ of cardinality $\alpha(G) + 2 - l$, asserting that $u, \overline{u}, \overline{x}$ is the unique induced $u, \overline{x}$-path in $G\overline{G}$ for $x \in I \setminus V(G_i)$. However, since $G_i$ is connected of order at least $k \ge 2$, $u$ has at least one neighbor $w \in V(G_i)$, and $w$ is non-adjacent to $x$ because $w$ and $x$ lie in distinct components of $G$. Therefore $u, w, \overline{w}, \overline{x}$ is also an induced path in $G\overline{G}$, forcing $w \in S_G$ and reducing Case 3 to $|S| = 2 \le \omega(G)$. In addition, when $l \ge 3$ and $\omega(G) < \alpha(G)$ (for example $C_6 \sqcup C_6$, where $k = 6$, $\omega = 2$, $\alpha = 6$, and $l = 3$), $\alpha(G) + 2 - l < \alpha(G)$, whereas $\overline{I}$ in Case 2 ($S_G = \emptyset$) is a proper clique of size $\alpha(G)$ in $G\overline{G}$. Hence for every disconnected graph with $k \ge 2$, the monophonic convexity number of $G\overline{G}$ is $\max\{\omega(G), \alpha(G)\}$.
- **Counterexample in Lean**: `Papers.arxiv_2208_10215.disjointTwoEdges` ($G = P_2 \sqcup P_2$ on `Fin 2 ⊕ Fin 2`, disconnected with $r = 2$ components each of order $k = 2$, $\omega(G) = 2$, $\alpha(G) = 2$, and $\min_i \alpha(G_i) = 1$, verified in `not_connected_disjointTwoEdges`, `forall_nonempty_neighborSet_disjointTwoEdges`, `cliqueNum_disjointTwoEdges`, `indepNum_disjointTwoEdges`, and `iInf_indepNum_component_disjointTwoEdges`) satisfies $c_m(G\overline{G}) = 2 \neq \max\{2, 2 + 2 - 1\} = 3$ (`Papers.arxiv_2208_10215.counterexample_thm_convexity_disconnected` in `Papers/arxiv_2208_10215/ConvexityNumber.lean`).
- **Amended theorems in Lean**: `Papers.arxiv_2208_10215.monophonicConvexityNum_complementaryPrism_of_exists_isolated`, `Papers.arxiv_2208_10215.monophonicConvexityNum_complementaryPrism_of_disconnected_of_forall_nonempty_neighborSet`, and `Papers.arxiv_2208_10215.monophonicConvexityNum_complementaryPrism_of_disconnected` in `Papers/arxiv_2208_10215/ConvexityNumber.lean`.

### 2. Theorem 5.1 (Section 5, `main.tex` lines 376–392)

- **Source statement (`arXiv:2208.10215v2`)**: For a disconnected graph $G$ with $t$ trivial (order-$1$) connected components, Theorem 5.1 states
  $$h_m(G\overline{G}) = \begin{cases} 2 & \text{if } t = 0, \\ t + 1 & \text{otherwise.} \end{cases}$$
- **Analysis**: In the proof for $t \ge 1$ (lines 389–391), the authors observe that the $t$ isolated vertices $v_1, \dots, v_t$ are simplicial in $G\overline{G}$ and have monophonic convex hull $[\{v_1, \dots, v_t\}]_{G\overline{G}} = \{v_i, \overline{v}_i : 1 \le i \le t\}$, and then choose a vertex $u$ from a nontrivial component $G_{t+1}$. That step implicitly assumes $G$ has at least one nontrivial component (equivalently $G$ has at least one edge, $t < r$). When all connected components of $G$ are trivial ($G = \overline{K_t}$ with $t = n(G) \ge 2$), the set $\{v_i, \overline{v}_i : 1 \le i \le t\}$ already equals the entire vertex set $V(G\overline{G})$, so $\{v_1, \dots, v_t\}$ is itself a minimum monophonic hull set and $h_m(G\overline{G}) = t$ rather than $t + 1$.
- **Counterexample in Lean**: `Papers.arxiv_2208_10215.edgelessTwo` ($G = \overline{K_2}$ on `Fin 2`, disconnected with $t = 2$ trivial components, whose complementary prism is $P_4$; verified in `not_connected_edgelessTwo`, `trivialComponentCount_edgelessTwo`, and `monophonicHullNum_complementaryPrism_edgelessTwo`) satisfies $h_m(\overline{K_2} K_2) = 2 \neq 2 + 1 = 3$ (`Papers.arxiv_2208_10215.counterexample_thm_hull_disconnected` in `Papers/arxiv_2208_10215/HullNumber.lean`).
- **Amended theorems in Lean**: `Papers.arxiv_2208_10215.monophonicHullNum_complementaryPrism_of_disconnected_of_zero`, `Papers.arxiv_2208_10215.monophonicHullNum_complementaryPrism_bot`, `Papers.arxiv_2208_10215.monophonicHullNum_complementaryPrism_of_disconnected_of_ne_bot`, and `Papers.arxiv_2208_10215.monophonicHullNum_complementaryPrism_of_disconnected` in `Papers/arxiv_2208_10215/HullNumber.lean`.

## Source & Attribution

- **Title**: *On the monophonic convexity in complementary prisms*
- **Author(s)**: Neethu P. K., Ullas Chandran S. V., Julliano R. Nascimento
- **Copyright**: Copyright © 2022 Neethu P. K., Ullas Chandran S. V., Julliano R. Nascimento (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.10215 (`arXiv:2208.10215v2`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the results of `arXiv:2208.10215v2` in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorem axioms or unproved hypotheses.

Graphs are represented by `SimpleGraph V` on an arbitrary finite vertex type `V`, with monophonic intervals, monophonically convex sets, monophonic convex hulls, and simplicial extreme points drawn from `PaperLib.Combinatorics.GraphConvexity.Monophonic`, the complementary prism `SimpleGraph.complementaryPrism` defined in `PaperLib.Combinatorics.SimpleGraph.ComplementaryPrism`, and the three numerical invariants (`SimpleGraph.monophonicConvexityNum`, `SimpleGraph.monophonicNum`, and `SimpleGraph.monophonicHullNum`) developed in `PaperLib.Combinatorics.GraphConvexity.MonophonicParameters`.

Two statement discrepancies in the disconnected formulas of Theorem 3.2 and Theorem 5.1 are documented in `## Formalization Notes` alongside concrete counterexamples on $P_2 \sqcup P_2$ and $\overline{K_2}$ and sharp repaired characterizations.

## Section-to-Module Mapping

| Paper Section | Lean Module | Main Formalized Results |
|:--- |:--- |:--- |
| Shared Foundation | `PaperLib/Combinatorics/SimpleGraph/ComplementaryPrism.lean` | `SimpleGraph.complementaryPrism`, embeddings, complement symmetry, connectivity, simpliciality, and induced-path lifting |
| Shared Foundation | `PaperLib/Combinatorics/GraphConvexity/MonophonicParameters.lean` | `SimpleGraph.monophonicConvexityNum`, `SimpleGraph.monophonicNum`, `SimpleGraph.monophonicHullNum`, attainment, isomorphism invariance, and Dourado–Protti–Szwarcfiter simplicial/hull bounds |
| Section 2 (Preliminaries) | `Papers/arxiv_2208_10215/Preliminaries.lean` | Remarks 2.1–2.3 (`simplicial_monophonicConvexityNum`, `simplicial_mem_of_isMonophonicSet`, `simplicial_mem_of_isMonophonicHullSet`, `monophonicHullNum_le_min`) and Proposition 2.4 (`monophonic_p4_subset_monophonicInterval`) |
| Section 3 (Monophonic convexity number) | `Papers/arxiv_2208_10215/ConvexityNumber.lean` | Theorem 3.1 (`monophonicConvexityNum_complementaryPrism_of_connected`), Theorem 3.2 repaired (`monophonicConvexityNum_complementaryPrism_of_disconnected`), and $P_2 \sqcup P_2$ witness (`counterexample_thm_convexity_disconnected`) |
| Section 4 (Monophonic number) | `Papers/arxiv_2208_10215/MonophonicNumber.lean` | Theorem 4.1 (`monophonicNum_complementaryPrism_of_disconnected`), Lemma 4.2 (`monophonicNum_complementaryPrism_of_three_le_diam`), Remark 4.3 (`eccent_eq_two_and_exists_not_adj_of_diam_eq_two`), Lemma 4.4 (`monophonicNum_complementaryPrism_cycleGraph_five`), Lemma 4.5 (`monophonicNum_complementaryPrism_of_diam_eq_two_of_not_iso_c5`), and Theorem 4.6 (`monophonicNum_complementaryPrism_of_connected`) |
| Section 5 (Monophonic hull number) | `Papers/arxiv_2208_10215/HullNumber.lean` | Theorem 5.1 repaired (`monophonicHullNum_complementaryPrism_of_disconnected`) with $\overline{K_2}$ witness (`counterexample_thm_hull_disconnected`), Petersen hull evaluation (`monophonicHullNum_complementaryPrism_cycleGraph_five`), and Theorem 5.2 (`monophonicHullNum_complementaryPrism_of_connected`) |

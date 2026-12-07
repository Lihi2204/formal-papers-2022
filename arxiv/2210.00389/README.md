# Triangle Counting Through Cover-Edges (`arXiv:2210.00389`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of all compiled mathematical definitions, lemmas, theorems, algorithms, and analytic cost bounds in *"Triangle Counting Through Cover-Edges"* (`arXiv:2210.00389`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Triangle Counting Through Cover-Edges*
- **Author(s)**: David A. Bader, Fuhuan Li, Anya Ganeshan, Ahmet Gundogdu, Jason Lew, Oliver Alvarado Rodriguez, Zhihui Du
- **Copyright**: Copyright © 2022 David A. Bader, Fuhuan Li, Anya Ganeshan, Ahmet Gundogdu, Jason Lew, Oliver Alvarado Rodriguez, Zhihui Du (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.00389 (`arXiv:2210.00389v4`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization License**: Apache License 2.0 (Apache-2.0) (https://www.apache.org/licenses/LICENSE-2.0)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2210_00389` and are re-exported from [Papers/arxiv_2210_00389.lean](Papers/arxiv_2210_00389/), built on canonical `SimpleGraph` carriers from Mathlib (`SimpleGraph`, `SimpleGraph.IsNClique`, `SimpleGraph.cliqueFinset`, `SimpleGraph.dist`, `SimpleGraph.diam`, `SimpleGraph.IsTree`, `SimpleGraph.IsAcyclic`) and `PaperLib` (`SimpleGraph.IsBFSTree`, `SimpleGraph.bfsLayer`, `SimpleGraph.IsIntraLayer`, `SimpleGraph.IsInterLayer`):

- [`Papers/arxiv_2210_00389/Defs.lean`](Papers/arxiv_2210_00389/Defs.lean): Cover-edge sets, BFS tree-/strut-/horizontal-edge classification, component-wise BFS spanning forests, existence of BFS trees/forests, and the disjoint three-way edge partition.
- [`Papers/arxiv_2210_00389/CoverEdge.lean`](Papers/arxiv_2210_00389/CoverEdge.lean): Lemma 1 (`lem:H-E`), Theorem 3 (`theo:Gen-CES`), and Lemma 2 (`lem:HE2`) for both single-root BFS spanning trees and arbitrary-graph BFS spanning forests.
- [`Papers/arxiv_2210_00389/CETC.lean`](Papers/arxiv_2210_00389/CETC.lean): Computable multi-component BFS (`bfsAllLevels`), Algorithm 1 (`alg:seq`, `cetc`), Theorem 4 (`theo:correctness`), and sequential $\mathcal{O}(m \cdot d_{\max})$ complexity bounds.
- [`Papers/arxiv_2210_00389/CommCETC.lean`](Papers/arxiv_2210_00389/CommCETC.lean): Bitwise XOR pairwise exchange schedule on $2^q$ processors, Algorithm 2 (`algparallel`, `commCetc`) correctness, Section 3.2 space/compute/communication cost analysis (including the AM-GM degree-product bound and $\mathcal{O}(pm)$-word communication bound), and non-degenerate concrete graph witnesses.

## Formalized Results

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2210_00389` |
| :--- | :--- |
| Definition 1 (`def:coveredge`, L152–156): Cover-Edge, Cover-Edge Set, ratio $k = \lvert S\rvert/\lvert E\rvert$ | `IsCoverEdge`, `IsCoverEdgeSet`, `isCoverEdgeSet_edgeSet`, `coverEdgeRatio`, `coverEdgeRatio_le_one` |
| Definition 2 (`def:bfsedges`, L158–165): BFS-Edge classification (Tree, Strut, Horizontal) | `IsTreeEdge`, `IsStrutEdge`, `IsHorizontalEdge`, `horizontalEdges`, `edge_classification`, `isHorizontalEdge_iff_isIntraLayer`, `exists_isBFSTree`, `IsBFSForest`, `exists_isBFSForest`, `forest_edge_classification` |
| Lemma 1 (`lem:H-E`, L175–187): Every triangle contains at least one horizontal-edge | `triangle_exists_horizontalEdge`, `triangle_exists_forestHorizontalEdge`, `validLeveling_triangle_exists_eq_level` |
| Theorem 3 (`theo:Gen-CES`, L190–197): All horizontal-edges form a valid cover-edge set | `isCoverEdgeSet_horizontalEdges`, `isCoverEdgeSet_forestHorizontalEdges` |
| Lemma 2 (`lem:HE2`, L204–217): Every triangle contains either 1 or 3 horizontal-edges (0 or 2 non-horizontal edges) | `ncard_horizontalEdges_in_triangle`, `ncard_forestHorizontalEdges_in_triangle`, `ncard_nonHorizontalEdges_in_triangle`, `validLeveling_triangle_dichotomy` |
| Algorithm 1 (`alg:seq`, L226–242): CETC (BFS + Cover-Edge Triangle Counting) | `bfsReachableWithin`, `bfsDistOpt`, `bfsAllLevels`, `exists_componentRoots_bfsAllLevels`, `orientedHorizontalEdges`, `cetcAccepts`, `cetcWithLevels`, `cetc` |
| Theorem 4 (`theo:correctness`, L244–258): CETC accurately counts all triangles | `cetc_eq_card_cliqueFinset`, `cetcWithLevels_eq_card_cliqueFinset`, `cetcWithLevels_bfsLayer`, `cetcWithLevels_bfsLevel` |
| Sequential Time Complexity (L138, L261–265): $\lvert S\rvert \le m$ and $\mathcal{O}(m \cdot d_{\max})$ work | `card_orientedHorizontalEdges_le_card_edgeFinset`, `cetcCommonNeighborChecks_le`, `cetcIntersectionWork_le`, `cetc_total_work_le` |
| Algorithm 2 (`algparallel`, L278–308): Comm-CETC with XOR exchange and sum reduction | `finXor`, `finXor_involutive`, `finXor_bijective`, `commCetcProcCount`, `commCetcWithLevels`, `commCetc`, `commCetc_eq_card_cliqueFinset`, `commCetcGeneral_eq_card_cliqueFinset` |
| Section 3.2.1 Space Analysis (L312–314): BFS level bound and extra bit space | `bfsLayer_le_diam`, `diam_lt_card_of_connected`, `extraSpaceBits`, `extraSpaceBits_le_of_connected` |
| Section 3.2.2 Compute Analysis (L316–319): AM-GM degree-product bound $\prod d_i \le (2m/n)^n$ and $\mathcal{O}(mn \log n)$ search bound | `prod_degree_le_avg_pow`, `prod_degree_eq_avg_pow_of_isRegular`, `sum_log_degree_eq_log_prod`, `sum_log_degree_le_mul_log_avg`, `commCetc_search_cost_bound` |
| Section 3.2.3 Total Communication (L320–336): Exact bit-volume identity and $\mathcal{O}(pm)$-word bound | `bfsCommBits`, `horizCommBits`, `reduceCommBits`, `totalCommBits`, `totalCommBits_real_eq`, `totalCommBits_eq_coverEdgeRatio`, `clog_diam_le_clog_card`, `totalCommBits_le_six_mul_words` |
| Concrete intended-domain witnesses | `witnessGraph`, `witnessBFSTree`, `witnessGraph_bfsTree_and_edge_types`, `cetc_witnessGraph`, `commCetc_witnessGraph`, `witnessDisconnected`, `cetc_witnessDisconnected` |

## Formalization Notes

- **Compiled TeX scope**: Several draft blocks in `main.tex` are wrapped in `\if 0 ... \fi` (lines 340–348, 360–363, 400–406, and 494–636) and are not part of the compiled document; they are excluded from the formalization. Section 4 (`main.tex:366-440`) presents empirical communication measurements on SNAP datasets and curve-fit estimates for Graph500 RMAT graphs rather than mathematical theorems.
- **Connected vs. disconnected graphs**: Definition 2 (`def:bfsedges`, `main.tex:158-165`) defines BFS levels from a single root $r$ (tacitly for connected graphs), while Algorithm 1 (`alg:seq` lines 2–3, `main.tex:219-220, 234-235`) performs BFS in each connected component. We formalize both single-root BFS spanning trees (`SimpleGraph.IsBFSTree`) and general component-wise BFS spanning forests (`IsBFSForest` and executable `bfsAllLevels`), proving that they coincide on connected graphs (`isBFSForest_ofConnected_iff`, `bfsLevel_ofConnected`).
- **Vertex ordering**: Lines 5 and 7 of Algorithm 1 (`main.tex:237, 239`) and lines 4, 6, 10, 12 of Algorithm 2 (`main.tex:290-298`) compare vertex identifiers ($u < v$, $v < w$). This is formalized via `[LinearOrder V]`.
- **Bitwise XOR exchange in Algorithm 2 (`algparallel` lines 8–10, `main.tex:294-296`)**: In round $j \in \{1, \dots, p-1\}$, processor $i$ swaps its horizontal cover-edge set $S_i$ with partner $i \oplus j$ and processes the received set $S_{i \oplus j}$ (written $S_j$ in lines 9–10 as shorthand for the remote batch received in iteration $j$). The bitwise XOR schedule $i \mapsto i \oplus j$ stays within $\{0, \dots, p-1\}$ and visits all $p - 1$ remote processors bijectively when $p = 2^q$ is a power of $2$ (matching $p \in \{4, 8, 128, 256\}$ in Table 1; `xor_out_of_range_three` records that $1 \oplus 2 = 3 \notin \{0, 1, 2\}$ when $p = 3$). We formalize both the $2^q$-processor XOR-exchange algorithm (`commCetc`) and a general $p$-processor all-to-all parallel reduction (`commCetcGeneral`).
- **Standard regularity hypotheses in cost bounds**: The sequential combined BFS-plus-intersection work bound $\mathcal{O}(m \cdot d_{\max})$ (`cetc_total_work_le`) and the log-sum AM-GM inequality $\sum_{v} \log(d(v)) = \log(\prod_v d(v)) \le n \log(2m/n)$ (`sum_log_degree_le_mul_log_avg`, `commCetc_search_cost_bound`) assume no isolated vertices (`∀ v, 0 < G.degree v`), while the product inequality $\prod_v d(v) \le (2m/n)^n$ (`prod_degree_le_avg_pow`) holds for every finite nonempty simple graph. The $\mathcal{O}(pm)$-word communication bound (`totalCommBits_le_six_mul_words`) assumes a connected graph with $m \ge 1$ edges and $p \ge 1$ processors.

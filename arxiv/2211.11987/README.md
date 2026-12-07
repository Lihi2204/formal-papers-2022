# The Tight Spanning Ratio of the Rectangle Delaunay Triangulation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **arXiv:2211.11987v1** (*The Tight Spanning Ratio of the Rectangle Delaunay Triangulation*) by Andrè van Renssen, Yuan Sha, Yucheng Sun, and Sampson Wong, proving unconditionally under standard Lean axioms that the spanning ratio of the rectangle Delaunay triangulation for any axis-aligned rectangle of aspect ratio $A \ge 1$ is at most $\sqrt{2}\sqrt{1 + A^2 + A\sqrt{1 + A^2}}$.

## Source & Attribution

- **Title**: *The Tight Spanning Ratio of the Rectangle Delaunay Triangulation*
- **Author(s)**: Andrè van Renssen, Yuan Sha, Yucheng Sun, Sampson Wong
- **Copyright**: Copyright © 2022 Andrè van Renssen, Yuan Sha, Yucheng Sun, and Sampson Wong
- **Source**: https://arxiv.org/abs/2211.11987 (`arXiv:2211.11987v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

- `Papers/arxiv_2211_11987/Defs.lean`: Planar coordinates (`Point2D := EuclideanSpace ℝ (Fin 2)`), homothet rectangles `Homothet`, clockwise boundary distance `Homothet.cwDist`, general position `InGeneralPosition`, the rectangle Delaunay triangulation `rectDelaunayGraph`, shortest-path distance `rectDelaunayDist` (defined via `SimpleGraph.vertexDist` from `CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.Basic`), geometric spanners `IsGeometricSpanner` and `spanningRatio`, gentle/steep edges, empty bounding rectangle `IsEmptyRectBetween`, and isometric rectangle transforms (`translateTransform`, `reflectXTransform`, `reflectYTransform`, `swapXYTransform`).
- `Papers/arxiv_2211_11987/CrossingSequence.lean`: Crossing sequence `CrossingSequence`, inductive rectangles/points (`IsInductive`, `inductivePoint`), potential predicate (`HasPotential`), and maximal high/low paths (`IsMaximalHighPath`, `IsMaximalLowPath`).
- `Papers/arxiv_2211_11987/CrossingSweep.lean`: Constructive existence of a crossing sequence (`exists_crossingSequence`) via finite `Finset.exists_min_image` sweeps whenever `R(u, v)` is empty and `(u, v)` is not an edge.
- `Papers/arxiv_2211_11987/PotentialLemmas.lean`: Section 3 Lemmas 1, 2, and 3 (`hasPotential_one`, `hasPotential_succ`, `hasPotential_of_forall_not_inductive`, `dist_le_of_hasPotential_sideE`, `dist_le_of_hasPotential_inductivePoint_sideE`, `maximalHighPath_bound`, `maximalLowPath_bound`).
- `Papers/arxiv_2211_11987/EmptyRectLemmas.lean`: Section 3 Lemmas 4 and 5 (`firstInductive_prop1`, `firstInductive_prop2a`–`2d`, `CrossingSequence.lowVert`, `neDown_high`, `neDown_low`).
- `Papers/arxiv_2211_11987/MainTheorem.lean`: Theorem 1 (`upperBound1`) and Theorem 2, the final tight spanning ratio upper bound (`rectDelaunayGraph_spanningRatio_dist`, `rectDelaunayGraph_isGeometricSpanner`, `spanningRatio_rectDelaunayGraph_le`).
- `Papers/arxiv_2211_11987/Witnesses.lean`: Intended-domain joint non-vacuity witnesses (`A = 1` and `A = 2`) and counterexamples for the literal wording of Lemma 5 (`lem_NEDown_literal_high_counterexample`, `lem_NEDown_low_terminal_counterexample`).

## Main Results

Every compiled definition, lemma, and theorem in `main.tex` (`arXiv:2211.11987v1`) is formalized in `namespace Papers.arxiv_2211_11987`:

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Preliminaries (`main.tex:85, 102-106, 595`) | `Papers.arxiv_2211_11987.Homothet`, `Papers.arxiv_2211_11987.InGeneralPosition`, `Papers.arxiv_2211_11987.rectDelaunayGraph`, `Papers.arxiv_2211_11987.rectDelaunayDist`, `Papers.arxiv_2211_11987.IsGeometricSpanner`, `Papers.arxiv_2211_11987.spanningRatio`, `Papers.arxiv_2211_11987.aspectRatio`, `Papers.arxiv_2211_11987.spanningRatioBound` |
| Crossing sequence (`main.tex:111-120`) | `Papers.arxiv_2211_11987.CrossingSequence`, `Papers.arxiv_2211_11987.exists_crossingSequence` |
| Definition 1: gentle/steep edges (`main.tex:124-126`) | `Papers.arxiv_2211_11987.IsGentle`, `Papers.arxiv_2211_11987.IsSteep` |
| Definition 2: inductive rectangle & point (`main.tex:134-136`) | `Papers.arxiv_2211_11987.CrossingSequence.IsInductive`, `Papers.arxiv_2211_11987.CrossingSequence.inductivePoint` |
| Definition 3: potential (`main.tex:138-140`) | `Papers.arxiv_2211_11987.CrossingSequence.HasPotential` |
| Lemma 1 (`main.tex:144-198`) | `Papers.arxiv_2211_11987.CrossingSequence.hasPotential_one`, `Papers.arxiv_2211_11987.CrossingSequence.hasPotential_succ`, `Papers.arxiv_2211_11987.CrossingSequence.hasPotential_of_forall_not_inductive` |
| Lemma 2 (`main.tex:202-208`) | `Papers.arxiv_2211_11987.CrossingSequence.dist_le_of_hasPotential_sideE`, `Papers.arxiv_2211_11987.CrossingSequence.dist_le_of_hasPotential_inductivePoint_sideE` |
| Definition 4: maximal high/low paths (`main.tex:212-217`) | `Papers.arxiv_2211_11987.CrossingSequence.IsMaximalHighPath`, `Papers.arxiv_2211_11987.CrossingSequence.IsMaximalLowPath` |
| Lemma 3 (`main.tex:228-234`) | `Papers.arxiv_2211_11987.CrossingSequence.maximalHighPath_bound`, `Papers.arxiv_2211_11987.CrossingSequence.maximalLowPath_bound` |
| Lemma 4 (`main.tex:238-376`) | `Papers.arxiv_2211_11987.CrossingSequence.firstInductive_prop1`, `Papers.arxiv_2211_11987.CrossingSequence.firstInductive_prop2a`, `Papers.arxiv_2211_11987.CrossingSequence.firstInductive_prop2b`, `Papers.arxiv_2211_11987.CrossingSequence.firstInductive_prop2c`, `Papers.arxiv_2211_11987.CrossingSequence.firstInductive_prop2d` |
| Lemma 5 (`main.tex:380-392`) | `Papers.arxiv_2211_11987.CrossingSequence.lowVert`, `Papers.arxiv_2211_11987.CrossingSequence.neDown_high`, `Papers.arxiv_2211_11987.CrossingSequence.neDown_low` (sharp repaired form; see Formalization Notes below) |
| Theorem 1 (`main.tex:400-575`) | `Papers.arxiv_2211_11987.upperBound1` |
| Theorem 2: spanning ratio upper bound (`main.tex:594-596`) | `Papers.arxiv_2211_11987.rectDelaunayGraph_spanningRatio_dist`, `Papers.arxiv_2211_11987.rectDelaunayGraph_isGeometricSpanner`, `Papers.arxiv_2211_11987.spanningRatio_rectDelaunayGraph_le` |

## Formalization Notes

1. **Lemma 5 (`main.tex:380-387`, `arXiv:2211.11987v1`) — fixed vs. running `y`-coordinate and terminal low-path vertex**:
   - In the first bullet of Lemma 5 (`main.tex:384`), the printed statement writes $L(x - x_{h_j}) \ge y_c - y \ge 0$ with the fixed coordinate $y_c = y_{h_i}$ rather than the running coordinate $y_{h_j} - y \ge 0$ that is proved in `main.tex:391` and applied in Theorem 1 (`main.tex:421, 461`). With fixed $y_c$, the statement fails under all standing hypotheses on the 4-point general-position configuration $\{(0, 0), (20, 10), (18, 13), (2, -2)\}$ for $L = 1$, where $k = 2$, $c = h_1 = (18, 13)$, and $h_2 = v = (20, 10)$ satisfies $L(x - x_{h_2}) = 0 < 3 = y_c - y$; this is proved under standard Lean axioms in `Papers.arxiv_2211_11987.lem_NEDown_literal_high_counterexample`. Replacing $y_c$ with the running coordinate $y_{h_j}$ gives the intended sharp result proved in `Papers.arxiv_2211_11987.CrossingSequence.neDown_high`.
   - In `arXiv:2211.11987v1` (`main.tex:111`), the terminal low vertex is defined as $l_k = l_{k-1}$ alongside $h_k = v$ (formalized verbatim in `Papers.arxiv_2211_11987.CrossingSequence.l_last`). Under that convention, in the second bullet of Lemma 5 (`main.tex:385`, in addition to the same $y_c$ vs. $y_{l_j}$ phrasing), if $l_{k-1}$ still satisfies $L(x - x_{l_{k-1}}) < y - y_{l_{k-1}}$, then no index $j \in \{i+1, \dots, k\}$ satisfies even the running inequality $L(x - x_{l_j}) \ge y - y_{l_j}$. This is proved under standard Lean axioms on the 4-point configuration $\{(0, 0), (20, 10), (2, 12), (18, -1)\}$ for $L = 1$ in `Papers.arxiv_2211_11987.lem_NEDown_low_terminal_counterexample`. Defining `Papers.arxiv_2211_11987.CrossingSequence.lowVert` to terminate the low sequence at $v$ at index $k$ (matching the $l_k = h_k = v$ terminal convention used in later revisions) makes $(l_{k-1}, v)$ an SE edge in $R_k$ with $L(x - x_v) = 0 = y - y_v$, yielding the intended sharp result proved in `Papers.arxiv_2211_11987.CrossingSequence.neDown_low` and completing Theorem 1 (`Papers.arxiv_2211_11987.upperBound1`) and Theorem 2 (`Papers.arxiv_2211_11987.spanningRatio_rectDelaunayGraph_le`) in full.

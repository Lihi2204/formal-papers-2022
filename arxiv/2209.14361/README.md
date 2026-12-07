# Metric Spaces in Which Many Triangles Are Degenerate (`arXiv:2209.14361`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Vašek Chvátal and Ida Kantor, *Metric spaces in which many triangles are degenerate* (`arXiv:2209.14361`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Metric spaces in which many triangles are degenerate*
- **Author(s)**: Vašek Chvátal, Ida Kantor
- **Copyright**: Copyright © 2022 Vašek Chvátal, Ida Kantor (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.14361 (`arXiv:2209.14361v2`); arXiv math.MG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All definitions, intermediate lemmas, main theorems, sharpness constructions, and concluding remarks of `arXiv:2209.14361` (Sections 1–3) are formalized in `namespace Papers.arxiv_2209_14361` on top of reusable betweenness, weak-saturation, and graph-metric modules (`PaperLib.Geometry.Metric.PseudometricBetweenness`, `PaperLib.Geometry.Metric.MetricBetweenness`, `PaperLib.Combinatorics.Hypergraph.WeakSaturation`, and `PaperLib.GroupTheory.HyperbolicProjectionHierarchy.TightGeodesic.RipsHyperbolic`) and proved under standard Lean axioms. One minor boundary condition in Section 2 (, requiring `|V| ≠ 4`; in particular `|V| ≥ 5`) is documented with explicit counterexamples and exact characterizations under `## Formalization Notes` below.

## Formalization Notes

The following minor boundary condition in Vašek Chvátal and Ida Kantor, *Metric spaces in which many triangles are degenerate* (`arXiv:2209.14361`, `main.tex`), is documented and resolved in the formalization:

- **Cardinality condition in Lemma 6 (, `main.tex:203–208`, `arXiv:2209.14361`)**:
  - *Source statement*: "All weakly $K^3_6$-saturated $3$-uniform hypergraphs are anchors."
  - *Counterexample*: The proof concatenates Lemma  with Theorem , which requires $|V| \ge 5$. When $|V| = 4$, the complete $3$-uniform hypergraph $K^3_4$ (`TauCeti.UniformHypergraph.complete 3 (Fin 4)`) has no $6$-element vertex subsets and its weak $K^3_6$-closure equals itself, so it is vacuously weakly $K^3_6$-saturated; however, the four-point cycle metric on `Fin 4` (with adjacent distances `1` and diagonal distances `2`) makes all four triangles degenerate while admitting no compatible linear order (`Papers.arxiv_2209_14361.lemma_kal_counterexample_fin4`, `Papers.arxiv_2209_14361.not_forall_isWeaklyCliqueSaturated_imp_isMetricAnchor`, and set-family `Papers.arxiv_2209_14361.set_kal_counterexample_fin4` / `Papers.arxiv_2209_14361.not_forall_weakCliqueClosure_eq_imp_isAnchor`, proved under standard Lean axioms).
  - *Sharp resolution*: Formalized for $|V| \ge 5$ (`Papers.arxiv_2209_14361.isMetricAnchor_of_isWeaklyCliqueSaturated_of_five_le`, `Papers.arxiv_2209_14361.isAnchor_of_weakCliqueClosure_eq_all_triangles`) and as the exact characterization $|V| \ne 4$ (`Papers.arxiv_2209_14361.isMetricAnchor_of_isWeaklyCliqueSaturated_of_card_ne_four`, `Papers.arxiv_2209_14361.forall_isWeaklyCliqueSaturated_imp_isMetricAnchor_iff`, `Papers.arxiv_2209_14361.isAnchor_of_weakCliqueClosure_eq_all_triangles_of_card_ne_four`). Neither Theorem  (where $\binom{n}{3} - n + 5 \le |E| \le \binom{n}{3}$ forces $n \ge 5$) nor Theorem  (which explicitly assumes $n \ge 5$) is affected.

## Module Map

- [`Papers/arxiv_2209_14361.lean`](Papers/arxiv_2209_14361/): root export module for the formalization.
- [`Papers/arxiv_2209_14361/AnchorsAndClosure.lean`](Papers/arxiv_2209_14361/AnchorsAndClosure.lean): Richmond–Richmond's theorem (`|V| ≥ 5`), set-family and `3`-uniform hypergraph metric anchors, four-point sharpness, greedy six-point `19`-of-`20` closure, the six-point `19`-of-`20` degenerate-triangle lemma, and weak $K^3_6$-saturation-to-anchor (`|V| ≠ 4`, with the `|V| = 4` counterexample).
- [`Papers/arxiv_2209_14361/SharpnessGraph.lean`](Papers/arxiv_2209_14361/SharpnessGraph.lean): the $n$-vertex sharpness graph realizing $\binom{n}{3} - n + 4$ degenerate triangles without forming a metric anchor or being weakly $K^3_6$-saturated ($n \ge 5$).
- [`Papers/arxiv_2209_14361/ExtremalAndRemarks.lean`](Papers/arxiv_2209_14361/ExtremalAndRemarks.lean): the $\binom{n}{3} - n + 5$ arbitrary-placement anchor theorem, the $3\binom{n-2}{2} + 1$ transversal-star anchor construction, pseudometric betweenness extensions (Remark 1), the $r$-uniform weak $K^r_k$-saturation threshold (Remark 2), minimal non-metricity of the `6`-vertex `19`-edge `3`-uniform hypergraph (Remark 3), and a joint intended-domain non-vacuity witness on `Fin 7`.

## Source Correspondence

| Source Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2209_14361`) |
| :--- | :--- |
| Abstract & Theorem 1 (, lines 106–125) | `forall_isDegenerateTriangle_of_exists_linearOrder`, `exists_linearOrder_of_all_triangles_degenerate`, `exists_isometry_real_of_all_triangles_degenerate`, `IsAnchor`, `IsMetricAnchor`, `isAnchor_all_triangles_of_five_le`, `isMetricAnchor_complete_of_five_le`, `not_isMetricAnchor_complete_fin4`, `exists_metricSpace_fin4_all_triangles_degenerate`, `fourCycleMetricSpace_counterexample` |
| Theorem 2 (, lines 126–128, 210–212) | `isMetricAnchor_of_card_edges_ge`, `isMetricAnchor_of_card_edges_eq`, `isMetricAnchor_of_card_edges_eq_nat`, `isAnchor_of_ncard_ge`, `isAnchor_of_ncard_eq`, `exists_isometry_real_of_card_degenerate_ge` |
| Sharpness remark after Theorem 2 (lines 129–130, 224) | `sharpnessGraph`, `sharpnessGraphMetricSpace`, `not_isDegenerateTriangle_sharpnessGraph_iff`, `card_edges_sharpnessGraphDegenerateHypergraph`, `not_isMetricAnchor_sharpnessGraphDegenerateHypergraph`, `not_isAnchor_sharpnessGraphDegenerateSet`, `exists_not_isMetricAnchor_card_edges_eq_choose_sub_add_four`, `exists_not_isAnchor_ncard_eq_choose_sub_add_four`, `not_isWeaklyCliqueSaturated_sharpnessGraphDegenerateHypergraph`, `exists_not_isWeaklyCliqueSaturated_six_card_edges_eq_choose_sub_add_four` |
| Theorem 3 (, lines 131–133, 226–228) | `exists_isMetricAnchor_of_five_le`, `exists_isAnchor_ncard_eq_of_five_le`, `exists_isometry_real_anchor_of_five_le` |
| Greedy closure & Lemma 4 (, lines 138–146, 196–198) | `nineteen_of_twenty_step_iff`, `exists_isMaximalWeakSatSeq_six`, `isMaximalWeakSatSeq_six_range_eq`, `isMaximalWeakSatSeq_six_union_eq`, `forall_isDegenerateTriangle_weakCliqueClosure`, `forall_isDegenerateTriangle_weakSatClosure_six` |
| Lemma 5 (, lines 149–195) | `all_triangles_degenerate_of_nineteen_of_card_eq_six`, `forall_isDegenerateTriangle_of_card_eq_six_of_nineteen`, `forall_isDegenerateTriangle_of_card_eq_six_of_nineteen_le` |
| Lemma 6 (, lines 203–208) | `lemma_kal_counterexample_fin4`, `not_forall_isWeaklyCliqueSaturated_imp_isMetricAnchor`, `set_kal_counterexample_fin4`, `not_forall_weakCliqueClosure_eq_imp_isAnchor`, `isMetricAnchor_of_isWeaklyCliqueSaturated_of_five_le`, `isMetricAnchor_of_isWeaklyCliqueSaturated_of_card_ne_four`, `forall_isWeaklyCliqueSaturated_imp_isMetricAnchor_iff`, `isAnchor_of_weakCliqueClosure_eq_all_triangles`, `isAnchor_of_weakCliqueClosure_eq_all_triangles_of_card_ne_four` |
| Lemma 7 (, lines 214–223) | `isWeaklyCliqueSaturated_six_of_card_eq`, `isWeaklyCliqueSaturated_six_of_card_eq_nat`, `weakCliqueClosure_six_eq_all_triangles_of_ncard_ge`, `exists_not_isWeaklyCliqueSaturated_six_card_edges_eq_choose_sub_add_four` |
| Lemma 8 (, lines 230–236) | `isWeaklyCliqueSaturated_transversalStar_six`, `card_edges_transversalStar_three`, `exists_isWeaklyCliqueSaturated_six_of_four_lt` |
| Section 3, Remark 1 (line 242) | `IsPseudometricAnchor`, `IsPseudometricSetAnchor`, `exists_nonmetric_isPseudometricBetweenness`, `exists_linearOrder_of_all_triangles_degenerate_pseudometric`, `isPseudometricAnchor_of_card_edges_ge`, `exists_isPseudometricAnchor_of_five_le`, `isPseudometricSetAnchor_of_ncard_ge`, `exists_isPseudometricSetAnchor_ncard_eq_of_five_le` |
| Section 3, Remark 2 (line 244) | `isWeaklyCliqueSaturated_of_card_eq`, `weakCliqueClosure_eq_all_r_subsets_of_ncard_ge` |
| Section 3, Remark 3 (line 246) | `deleteVertex`, `IsMetricHypergraph`, `IsMinimalNonMetricHypergraph`, `IsMinimalNonMetricHypergraph.deleteVertex_isMetric`, `not_isMetricHypergraph_of_card_eq_six_of_nineteen`, `card_edges_deleteVertex_of_card_eq_six_of_nineteen`, `isMinimalNonMetricHypergraph_of_card_eq_six_of_nineteen`, `isMinimalNonMetricHypergraph_fin6CompleteEraseOne` |

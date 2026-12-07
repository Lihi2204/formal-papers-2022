# Deterministic Metric $1$-Median Selection with Very Few Queries

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Ching-Lueh Chang, *Deterministic metric $1$-median selection with
very few queries* (`arXiv:2201.01436`, *Theoretical Computer Science* 996 (2024), 114720).

Every definition, lemma, corollary, theorem, algorithmic subroutine (Figures 1 and 2), and the
cited linear-query expander upper bound of Chang (2017, Theorem 6) is proved unconditionally in
`namespace Papers.arxiv_2201_01436` under standard Lean axioms with zero `sorry` and zero
megatheorem axioms, reusing `Mathlib`, `Cslib` (`Cslib.FreeM`, `Cslib.Algorithms.Lean.TimeM`,
`List.mergeM`), `CslibFrontier` (`Cslib.RotationMap`, `Cslib.RotationMap.shearTranslation`,
expander mixing, random regular expanders, and graph powers), and the textbook shared module
`PaperLib.Combinatorics.SpectralGraph.EdgeExpander`.

## Source & Attribution

- **Title**: *Deterministic metric $1$-median selection with very few queries*
- **Author(s)**: Ching-Lueh Chang
- **Copyright**: Copyright © 2022 Ching-Lueh Chang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.01436 (`arXiv:2201.01436v1`); DOI: https://doi.org/10.1016/j.tcs.2024.114720
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules & Main Results

All declarations are exported through `Papers/arxiv_2201_01436.lean` in
`namespace Papers.arxiv_2201_01436`, alongside the reusable textbook edge-expander module
`PaperLib/Combinatorics/SpectralGraph/EdgeExpander.lean` (`namespace PaperLib.SimpleGraph`).

| Source item (`median_lower_bound_few_queries.tex`) | Module | Lean declaration(s) |
| --- | --- | --- |
| §1 Exact & $\beta$-approx. $1$-median, folklore $(n-1)$-approx. | `MetricOneMedian.lean` | `medianCost`, `IsOneMedian`, `IsApproxOneMedian`, `isApproxOneMedian_card_sub_one` |
| §2 Lemma 1 | `MetricOneMedian.lean` | `half_card_mul_avgSubsetDist_le_subsetMedianCost_oneMedian` |
| §2 Lemma 2 | `MetricOneMedian.lean` | `IsSubsetOneMedian.subsetMedianCost_le_card_mul_avgSubsetDist` |
| §2 Eq. (1) | `MetricOneMedian.lean` | `medianCost_le_card_mul_dist_add_medianCost` |
| §2 Lemma 3 | `MetricOneMedian.lean` | `isApproxOneMedian_of_dist_le_two_mul_avgSubsetDist` |
| §2 Lemma 4 | `MetricOneMedian.lean` | `isApproxOneMedian_of_two_mul_avgSubsetDist_lt_dist` |
| §2 Lemma 5 | `MetricOneMedian.lean` | `IsSubsetApproxOneMedian.isApproxOneMedian`, `isApproxOneMedian_of_embedding` |
| §2 Theorem 6 (, Chang 2017) | `ExpanderMedianCore.lean`, `ShearExpanderTransport.lean`, `CorePeelingAlg.lean`, `CorePeelingCorrect.lean`, `CorePeelingComputable.lean`, `UpperBoundAlgorithm.lean` | `finShearExpander`, `peelCoreTimed`, `expanderSelectTimed`, `expanderSelectTimed_isApproxOneMedian`, `expanderMedianAlg`, `square_query_algorithm` |
| §2 Theorem 7 | `UpperBoundAlgorithm.lean` | `subsampledMedianAlg`, `sublinear_query_upper_bound` |
| §1 & §3.1 Query model, `FreeM`/`TimeM`, rational palettes | `QueryModel.lean`, `TameSimulation.lean` | `DistQuery`, `OracleAlg`, `MetricQueryAlg`, `computable_maxQueriesOnPalette` |
| §3 Figure 1 adversary `Adv`, Lemmas 8–12 | `AdversaryLowerBound.lean` | `advStep`, `adv_expander_le_curr`, `adv_answers_eq_final_dist`, `advStep_perm_degree_le_add_two`, `adv_output_sum_dist_ge`, `adv_final_dist_eq_one_of_notMem_badVertices` |
| §3 Cor. 13, Lemma 14, Cor. 15 | `AdversaryLowerBound.lean` | `adv_sum_dist_good_le`, `adv_shortest_walk_at_most_one_nonperm`, `advStep_card_perm_edgeFinset_le_succ` |
| §3 Lemmas 16–17, Theorem 18 | `AdversaryLowerBound.lean` | `adv_two_mul_card_badVertices_le`, `adv_good_point_sum_dist_le`, `not_approx_log_of_isBigO_linear_queries`, `not_approx_log_of_isBigO_linear_queries_freeM` |
| §3.1 Figure 2 simulator `Sim`, Lemmas 19–21 | `TameSimulation.lean` | `simOracleAlg`, `injOn_simRename`, `simRename_val_lt_of_mem_queryList`, `simRename_run_val_lt`, `simulation_preserves_approx_and_tame`, `MetricQueryAlg.sim_preserves_approx` |
| §3.1 Eq. (7), Theorem 22 | `SublinearLowerBound.lean` | `clusteredMetric`, `sublinearPalette`, `sublinear_query_lower_bound` |
| §3.1 Corollary (no $o(n)$-query $O(\log n)$-approx.) | `SublinearLowerBound.lean` | `no_sublinear_query_bigO_log_approx` |
| §3.1 Corollary (no asymptotically best $o(n)$-query ratio) | `UpperBoundAlgorithm.lean` | `no_sublinear_query_asymptotically_best_approx` |
| Appendix A Expander existence & Lemma | `EdgeExpander.lean`, `AdversaryLowerBound.lean` | `PaperLib.SimpleGraph.exists_isEdgeExpander_all_orders`, `PaperLib.SimpleGraph.IsEdgeExpander.sum_vertexSetDist_compl_le`, `exists_constant_degree_edge_expander`, `expander_sum_dist_compl_le` |

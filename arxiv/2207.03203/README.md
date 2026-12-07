# Thresholds for the Monochromatic Clique Transversal Game (`arXiv:2207.03203v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Thresholds for the monochromatic clique transversal game*
- **Author(s)**: Csilla Bujtás, Pakanun Dokyeesun, Sandi Klavžar
- **Copyright**: Copyright © 2023 Csilla Bujtás, Pakanun Dokyeesun, Sandi Klavžar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.03203 (`arXiv:2207.03203v1`); DOI: https://doi.org/10.1016/j.exmath.2022.11.001; Expositiones Mathematicae (Rank #234)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification Status

This directory formalizes the mathematical definitions, observations, claims, lemmas, propositions, theorems, corollaries, and remarks of Csilla Bujtás, Pakanun Dokyeesun, and Sandi Klavžar, *Thresholds for the monochromatic clique transversal game* (`arXiv:2207.03203v1`, *Expositiones Mathematicae* 2023) inside `namespace Papers.arxiv_2207_03203`, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms or external megatheorems. In particular, the small-cylinder and small-grid domination classifications ( and ) are proved from first principles in Lean rather than assumed from external enumerative tables.

## Reusable Mathematical Foundations (`PaperLib/`)

- `PaperLib/Combinatorics/PositionalGame/TurnBiasedGame.lean`: Biased `(p, q)` Maker–Breaker positional games (`Combinatorics.TurnMakerWinsFrom`, `Combinatorics.TurnBreakerWinsFrom`, `Combinatorics.TurnMakerWins`, `Combinatorics.TurnBreakerWins`), finite Zermelo determinacy, bias/board/family monotonicity, first-player advantage, transversal-dual switching (`Combinatorics.turnMakerWins_transversalDual_iff`), and local-degree Breaker winning strategies (`Combinatorics.turnBreakerWins_one_of_two_le_card`, `Combinatorics.turnBreakerWinsFrom_one_of_two_le_card`, `Combinatorics.turnBreakerWinsFrom_one_one_of_card_le_two`).
- `PaperLib/Combinatorics/PositionalGame/TurnBiasedThreshold.lean`: Extended (`ℕ∞`) and natural-number (`ℕ`) Breaker threshold biases (`Combinatorics.turnBreakerThresholdENat`, `Combinatorics.turnBreakerThreshold`), first-player advantage, local-degree upper bounds, and separating witnesses on `Fin 3`.
- `PaperLib/Combinatorics/SimpleGraph/CliqueHypergraph.lean`: Maximal-clique hypergraphs of finite simple graphs (`SimpleGraph.cliqueHyperedgesFinset`, `SimpleGraph.maxCliqueHypergraph`), Sperner antichain involution, isolated-vertex and triangle-free specializations, disjoint-sum decomposition (`SimpleGraph.cliqueHyperedgesFinset_sum`), and Cartesian box-product clique decomposition and monotonicity (`SimpleGraph.cliqueHyperedgesFinset_boxProd`, `SimpleGraph.card_filter_cliqueHyperedgesFinset_boxProd`, `SimpleGraph.cliqueHyperedgesFinset_boxProd_subset_of_le`).
- `PaperLib/Combinatorics/SimpleGraph/KIndependence.lean`: $k$-independent vertex sets (`SimpleGraph.IsKIndepSet`, `SimpleGraph.IsNKIndepSet`), the $k$-independence number (`SimpleGraph.kIndepNum`), disjoint-sum and isolated-vertex identities, and the deletion-degree minimax identity $\min_{X \subseteq V} \max\{\Delta(G - X), |X|\} = \min_{k \ge 0} \max\{k, |V| - \alpha_k(G)\}$ (`SimpleGraph.min_max_maxDegree_induce_compl_eq_kIndepNum`).

## Paper Structure & Source Correspondence (`Papers/arxiv_2207_03203/`)

| Source item (`main.tex`) | Module | Main Lean declaration(s) (`Papers.arxiv_2207_03203`) |
|:--- |:--- |:--- |
| Section 1: MT / MCT games & threshold biases $a_\ell(G)$, $a_\ell'(G)$ | `Basic.lean` | `mtAliceWins`, `mtBobWins`, `mctAliceWins`, `mctBobWins`, `mctAliceThreshold`, `mctBobStartThreshold`, `mctBobStartThresholdENat` |
| Observation 1.1 | `Basic.lean` | `turnMakerWins_transversalDual_switch`, `turnBreakerWins_transversalDual_switch` |
| Observation 1.2 | `Basic.lean` | `mtAliceWins_iff_breakerWins`, `mtBobWins_iff_makerWins`, `mtAliceWins_iff_makerWins_transversalDual`, `mctAliceWins_iff_breakerWins`, `mctBobWins_iff_makerWins`, `turnBreakerWinsFrom_terminal_iff_isTransversal`, `turnBreakerWinsFrom_terminal_iff_exists_mem_transversalDual` |
| Observation 1.3 | `Basic.lean` | `mctAliceWins_true_of_false`, `mctBobWins_false_of_true` |
| Observation 1.4 | `Basic.lean` | `mctAliceThreshold_le_mctBobStartThresholdENat`, `mctAliceThreshold_le_mctBobStartThreshold` |
| Observation 1.5 | `Basic.lean` | `turnBreakerWins_of_no_singletons`, `mctAliceWins_of_clique_degree_le`, `mctAliceWins_of_clique_degree_le_of_nonempty`, `mctAliceThreshold_le_mctBobStartThreshold_le_of_clique_degree_le` |
| Theorem 2.1 & Claims 1–3 | `TriangleFree.lean` | `mctAliceWins_of_min_max_kIndepNum_le`, `mctBobWins_of_lt_min_max_maxDegree_induce_compl`, `SimpleGraph.min_max_maxDegree_induce_compl_eq_kIndepNum`, `mctAliceThreshold_eq_min_max_kIndepNum`, `mctAliceThreshold_eq_min_max_maxDegree`, `mctBobStartThreshold_eq_maxDegree`, `mctAliceThreshold_le_maxDegree_of_cliqueFree_three` |
| Remark 2.2 (lines 232–243, isolated vertices) | `TriangleFree.lean` | `mctBobWins_false_of_exists_isIsolated`, `mctBobStartThresholdENat_eq_top_of_exists_isIsolated`, `mctAliceThreshold_eq_min_max_isolated_induce`, `mctAliceThreshold_eq_min_max_isolated` |
| Proposition 3.1 | `DisjointUnion.lean` | `max_mctAliceThreshold_le_sum`, `mctAliceThreshold_sum_le_add`, `mctAliceThreshold_sum_bounds` |
| Theorem 3.2 & Remark (line 313) | `DisjointUnion.lean` | `mctAliceThreshold_caterpillarGraph`, `mctAliceThreshold_caterpillarGraph_eq_of_le`, `mctAliceThreshold_caterpillarGraph_eq_of_div_two_le`, `mctAliceThreshold_caterpillarGraph_eq_add_one`, `mctAliceThreshold_caterpillarGraph_eq_add_two`, `mctAliceThreshold_caterpillarGraph_of_le` |
| Proposition 3.3 & Corollary 3.4 | `DisjointUnion.lean` | `mctAliceThreshold_caterpillarGraph_sum_eq`, `exists_isCaterpillar_disjointUnion_realization` |
| Theorem 4.1 | `TorusGraphs.lean` | `mctAliceThreshold_cycleGraph_boxProd_cycleGraph`, `mctBobStartThreshold_cycleGraph_boxProd_cycleGraph` |
| Lemma 4.3 & Proposition 4.4 | `CylinderTriangular.lean` | `mctAliceThreshold_cycleGraph_boxProd_pathGraph_le`, `mctBobStartThreshold_cycleGraph_boxProd_pathGraph_le`, `mctAliceThreshold_cycleGraph_three_boxProd_pathGraph`, `mctBobStartThreshold_cycleGraph_three_boxProd_pathGraph` |
| Proposition 4.5, Observation 4.6, Lemma 4.7 | `CylinderReductions.lean` | `mctAliceThreshold_cycleGraph_boxProd_pathGraph_two`, `mctBobStartThreshold_cycleGraph_of_four_le`, `two_lt_mctAliceThreshold_cycleGraph_boxProd_pathGraph`, `mctAliceThreshold_cycleGraph_boxProd_pathGraph_eq_three_iff` |
| Proposition 4.8 & Proposition 4.12 | `DominationSmallGrids.lean` | `dominationNumber_cycleGraph_boxProd_pathGraph_le_three`, `dominationNumber_pathGraph_boxProd_pathGraph_le_three`, `dominationNumber_rectGridGraph_le_three` |
| Theorem 4.2 | `CylinderGraphs.lean` | `mctAliceThreshold_cycleGraph_boxProd_pathGraph`, `mctBobStartThreshold_cycleGraph_boxProd_pathGraph` |
| Theorem 4.9, Proposition 4.10, Lemma 4.11, Lemma 4.13 | `GridGraphs.lean` | `mctAliceThreshold_pathGraph_two_boxProd_pathGraph`, `mctAliceThreshold_pathGraph_boxProd_pathGraph_le_three_iff`, `two_lt_mctAliceThreshold_pathGraph_boxProd_pathGraph`, `mctAliceThreshold_pathGraph_boxProd_pathGraph_eq_two_iff`, `mctAliceThreshold_pathGraph_boxProd_pathGraph`, `mctBobStartThreshold_pathGraph_boxProd_pathGraph`, `mctAliceThreshold_rectGridGraph`, `mctBobStartThreshold_rectGridGraph` |

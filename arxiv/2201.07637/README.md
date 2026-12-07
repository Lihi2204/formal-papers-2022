# On off-diagonal ordered Ramsey numbers of nested matchings

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Martin Balko and Marian Poljak, *On off-diagonal ordered Ramsey numbers of nested matchings* (`arXiv:2201.07637`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source checked: Martin Balko and Marian Poljak, *On off-diagonal ordered Ramsey numbers of nested matchings*, `arXiv:2201.07637` (`main.tex`, Discrete Mathematics, DOI: `10.1016/j.disc.2022.113223`).

None.

## Source & Attribution

- **Title**: *On off-diagonal ordered Ramsey numbers of nested matchings*
- **Author(s)**: Martin Balko, Marian Poljak
- **Copyright**: Copyright © 2023 Martin Balko, Marian Poljak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.07637 (`arXiv:2201.07637v2`); DOI: https://doi.org/10.1016/j.disc.2022.113223; Discrete Mathematics (Rank #107)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Computer-assisted bounds**: The SAT-solver upper bounds $r_<(NM_4^<, K_3^<) \leq 16$ and $r_<(NM_5^<, K_3^<) \leq 20$ are formalized and kernel-checked in Lean using an explicit dynamic-programming LRAT certificate verifier (`NestedMatchingLrat.lean`, `ExactSmallRamsey.lean`) with no external solver assumption. The non-existence of a blue triangle in $\chi_1$ on $15$ vertices, noted as computer-checked in the source text, is likewise verified directly by `decide` inside `Counterexamples.lean`.
- **Open conjectures and problems**: Open problems and conjectures stated in the paper are represented as explicit `Prop` predicates; Conjecture  is formally refuted (`not_rohatgiNestedMatchingConjecture`). Informal computational remarks (such as exact counts of all 15-vertex colorings or exhaustive computer searches on small orders) are empirical prose rather than formal theorem statements.

## Module & Result Correspondence

All declarations for this paper live inside `namespace Papers.arxiv_2201_07637`, built on shared ordered-graph and extremal-Ramsey foundations in `PaperLib.Combinatorics.OrderedGraph.NestedMatching` and `PaperLib.Combinatorics.GirthRamseyTheory`.

| Source Label / Topic | Paper Reference | Module & Main Declarations |
|:--- |:--- |:--- |
| Superpolynomial matchings | Theorem 1, L129–133 | `SuperpolynomialMatchings.lean`: `exists_orderedMatching_superpolynomial_ramsey`, `exists_orderedMatching_rpow_le_orderedRamseyNumber` |
| Subquadratic triangle problem | Problem, L148–152 | `SuperpolynomialMatchings.lean`: `SubquadraticMatchingTriangleProblem` |
| Rohatgi's bounds & conjecture | Prop & Conj, L170–182 | `NestedMatchingRamsey.lean`: `orderedRamseyNumber₂_nestedMatchingGraph_one_top_three`, `orderedRamseyNumber₂_nestedMatchingGraph_top_three_rohatgi`, `RohatgiNestedMatchingConjecture` |
| Improved `K_3^<` upper bound | Theorem, L216–220 & §3.1 | `NestedMatchingRamsey.lean`: `orderedRamseyNumber₂_nestedMatchingGraph_top_three_le`, `three_add_sqrt_five_mul_add_one_lt`, `orderedRamseyNumber₂_nestedMatchingGraph_top_three_upper_bounds` |
| Nested matching Turán & routes | Lemmas, L424–483 | `PaperLib.Combinatorics.OrderedGraph.NestedMatching`: `orderedTuranNumber_nestedMatchingGraph`, `orderedFree_nestedMatchingGraph_of_route_cover` |
| 1-queue 3-colorability | Lemma, L610–613 | `PaperLib.Combinatorics.OrderedGraph.NestedMatching`: `IsQueueGraph.colorable_three`, `maxQueueChromaticNumber_one` |
| Exact `NM_2^<` formula | Theorem, L250–253 & §3.3 | `NestedMatchingRamsey.lean`: `orderedRamseyNumber₂_nestedMatchingGraph_two_top`, `orderedRamseyNumber₂_nestedMatchingGraph_two_top_three` |
| Linear growth `Θ(mn)` | Theorem, L257–261 & §3.4 | `NestedMatchingRamsey.lean`: `orderedRamseyNumber₂_nestedMatchingGraph_top_succ_bounds`, `isTheta_orderedRamseyNumber₂_nestedMatchingGraph_top` |
| Counterexample lower bounds (`n ≥ 6`, `n = 4, 5`) | §3.2, L501–589 | `Counterexamples.lean`: `counterexampleGraph`, `four_mul_add_one_le_orderedRamseyNumber₂`, `chi1Graph`, `sixteen_le_orderedRamseyNumber₂_nestedMatchingGraph_four_top_three`, `chi2Graph`, `twenty_le_orderedRamseyNumber₂_nestedMatchingGraph_five_top_three` |
| SAT-certified small evaluations & disproof | Theorem & L222, §3.2 | `NestedMatchingLrat.lean` & `ExactSmallRamsey.lean`: `orderedRamseyNumber₂_nestedMatchingGraph_four_top_three`, `orderedRamseyNumber₂_nestedMatchingGraph_five_top_three`, `orderedRamseyNumber₂_nestedMatchingGraph_top_three_counterexamples`, `not_rohatgiNestedMatchingConjecture` |
| Queue chromatic lower bound | Corollary, L242–245 & §3.3 | `ExactSmallRamsey.lean`: `ceil_half_le_maxQueueChromaticNumber_of_lt`, `two_mul_add_two_le_maxQueueChromaticNumber` |
| Open problem for `NM_3^<` | Problem, L380–383 | `NestedMatchingRamsey.lean`: `NestedMatchingThreeProblem` |
| Goodness basics & cycle exclusion | §2.2 & Prop, L278–296 | `OrderedGoodness.lean`: `IsOrderedRamseyGoodAt`, `IsOrderedRamseyGood`, `IsOrderedRamseyGoodAt.of_succ`, `le_orderedRamseyNumber₂_top_of_connected`, `IsOrderedRamseyGood.isTree` |
| Expansion theorem & caterpillar goodness (, , Cor) | Lemma, Theorem, Cor, §2.2 & §4.1 | `OrderedGoodness.lean`: `exists_finset_isRightmost_orderedCopy`, `IsOrderedRamseyGoodAt.orderedJoin_orderedStarGraph_expansion`, `IsMonotoneCaterpillar`, `IsMonotoneCaterpillar.isOrderedRamseyGood`, `isOrderedRamseyGood_{orderedStarGraph,pathGraph}` |
| Forbidden patterns characterization | Prop & tree remark, L338–352, §4.2 | `CaterpillarCharacterization.lean`: `forbCatB`, `forbCatC`, `isMonotoneCaterpillar_iff_orderedFree`, `IsTree.isMonotoneCaterpillar_iff_orderedFree` |
| Nine forbidden 4-vertex trees (, Fig 3) | Corollary & caption, L355–365 | `CaterpillarCharacterization.lean`: `forbTreeA1`–`forbTreeC`, `IsTree.isMonotoneCaterpillar_iff_orderedFree_trees`, `isTree_forbTrees`, `forall_fin_four_isTree_not_isMonotoneCaterpillar_iff` |
| Goodness characterization conjecture | Conjecture, L391–394 | `CaterpillarCharacterization.lean`: `MonotoneCaterpillarGoodnessConjecture`, `monotoneCaterpillarGoodnessConjecture_iff` |

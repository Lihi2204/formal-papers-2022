# Formalization of `arxiv-2212.07580` — *Sharp bounds for rainbow matchings in hypergraphs*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Sharp bounds for rainbow matchings in hypergraphs*
- **Author(s)**: Cosmin Pohoata, Lisa Sauermann, and Dmitrii Zakharov
- **Copyright**: Copyright © 2022–2025 Cosmin Pohoata, Lisa Sauermann, and Dmitrii Zakharov (retained by the authors under the Creative Commons license below)
- **Source**: [https://arxiv.org/abs/2212.07580](https://arxiv.org/abs/2212.07580) (arXiv version [`arXiv:2212.07580v2`](https://arxiv.org/abs/2212.07580v2), submitted 2022-12-14, updated 2024-10-11); published in *Journal of the London Mathematical Society*, DOI: [https://doi.org/10.1112/jlms.70252](https://doi.org/10.1112/jlms.70252)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work is provided under CC BY 4.0 as-is without warranties of any kind (see Section 5 of the [CC BY 4.0 legal code](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2212_07580.lean`, `Papers/arxiv_2212_07580/*.lean`, and `README.md`) is an AI-generated adaptation of the source paper in which all mathematical definitions, statements, and proofs have been translated and formalized in Lean 4 (with any formalization notes recorded under `## Formalization Notes`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

- **Umbrella Target**: `Papers.arxiv_2212_07580` (`Papers/arxiv_2212_07580.lean`)
- **Dependencies**: `Mathlib`, `TauCeti`, and `PaperLib.Combinatorics.Hypergraph.PartiteMatching`
- **Axioms**: standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only; all cited external results used in the proofs are proved from first principles.

Complete, `sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization of *Sharp bounds for rainbow matchings in hypergraphs* (`arXiv:2212.07580v2`), covering all 29 mathematical items (problems, settings, definitions, theorems, propositions, lemmas, and claims, together with all labeled equations) across Sections 1–4 in 16 leaf modules plus the umbrella module `Papers/arxiv_2212_07580.lean`.

Every definition and theorem is modeled directly over canonical mathematical types (`TauCeti.UniformHypergraph`, `Hypergraph.IsPartite`, `SimpleGraph`, `SimpleGraph.ConnectedComponent`, `Finpartition`, `ZMod`, `LinearMap`, `MultilinearMap`, `ExteriorAlgebra`, `exteriorPower`, `Module.rank`, `Module.finrank`, `Nat.choose`, `Real.exp`, `Real.sqrt`, `Real.log`), with all declarations scoped strictly inside `namespace Papers.arxiv_2212_07580`. Both Proposition 4.1 (cited in Section 4.1 from Lovász–Sauermann, Proposition 3.1) and Lemma 4.4 (cited in Section 4.2 from Lovász–Sauermann, Lemma 3.4 / Alon / Behrend) are proved from first principles under standard Lean axioms.

### Highlights

- **Canonical Extremal Functions & Exact Thresholds (`Defs`, `Main`)**: `Papers.arxiv_2212_07580.rainbowMatchingEx` ($F(r, t)$) and `Papers.arxiv_2212_07580.partiteRainbowMatchingEx` ($f(r, t)$) are defined via `sSup` over universe-independent avoidance predicates (`Papers.arxiv_2212_07580.AvoidsRainbowMatching`, `Papers.arxiv_2212_07580.PartiteAvoidsRainbowMatching`), with universe-polymorphic equivalences `Papers.arxiv_2212_07580.avoidsRainbowMatching_iff.{u}` and `Papers.arxiv_2212_07580.partiteAvoidsRainbowMatching_iff.{u}` connecting finite constructions on `Fin n` to arbitrary vertex universes `Type u`, together with unconditional (`2 ≤ t`) attained-maximum witnesses (`Papers.arxiv_2212_07580.avoidsRainbowMatching_rainbowMatchingEx`, `Papers.arxiv_2212_07580.partiteAvoidsRainbowMatching_partiteRainbowMatchingEx`) and exact threshold characterizations (`Papers.arxiv_2212_07580.avoidsRainbowMatching_iff_le_rainbowMatchingEx`, `Papers.arxiv_2212_07580.not_avoidsRainbowMatching_succ_rainbowMatchingEx`, `Papers.arxiv_2212_07580.partiteAvoidsRainbowMatching_iff_le_partiteRainbowMatchingEx`, `Papers.arxiv_2212_07580.not_partiteAvoidsRainbowMatching_succ_partiteRainbowMatchingEx`).
- **Linear-Algebraic Upper Bounds & Tightness Witness (`LinearAlgebraBase`, `LinearAlgebraUpper`)**: `Papers.arxiv_2212_07580.exists_distinct_apply_ne_zero` (Theorem 4.18) is proved for arbitrary vector spaces `V` over an arbitrary field `F` using `((t - 1 : ℕ) : Cardinal) * Module.rank F V < (N : Cardinal)` via the self-contained induction proof, accompanied by the explicit tightness and non-vacuity witness `Papers.arxiv_2212_07580.exists_distinct_apply_ne_zero_sharp` showing `N = (t - 1) * d` does not suffice on `Fin d → F`, and yielding both Theorem 1.3 ($f(r,t) \le F(r,t) \le (t - 1)\binom{tr}{r}$) and the $r$-partite upper bound $f(r,t) \le (t - 1) t^r$ over exterior powers (`exteriorPower`).
- **Behrend Sum-Free Construction (`BehrendLemma`)**: Proves Lemma 4.4 (`Papers.arxiv_2212_07580.exists_behrend_sumFree_tuples`) with explicit constant `12`: for every `t ≥ 3` and prime `P ≥ t`, there exist `R ≥ P * exp(-12 √(ln P · ln t))` and `t`-tuples in `ZMod P` summing to `0` iff all `t` indices agree, along with coordinatewise injectivity (`Papers.arxiv_2212_07580.injective_of_behrend_sumFree_tuples`, `Papers.arxiv_2212_07580.exists_behrend_sumFree_tuples_injective`).
- **Tri-Color Sum-Free Binary Tuples (`TriColorSumFreeBalance`, `TriColorSumFreeGraph`, `TriColorSumFree`)**: Proves Proposition 4.1 (`Papers.arxiv_2212_07580.exists_tColor_sumFree_binary_tuples`) under standard Lean axioms via random `ZMod P`-linear maps vanishing on $\mathbbm{1}^n$, auxiliary bipartite graphs, and balanced multinomial partition counting, and deduces Theorem 4.2 (`Papers.arxiv_2212_07580.exists_matchings_fixed_t_stronger`) for all `t ≥ 2`, `r ≥ 2`.
- **Complete Sections 2, 3, 4.2, and 4.4 (`UpperBoundFixedR`, `LowerBoundFixedR`, `LinMapCounting`, `PartiteFixedTLowerSetup`, `PartiteFixedTLowerCount`, `PartiteFixedTLower`, `SimpleLowerBoundsGeneral`, `SimpleLowerBounds`, `Main`)**: Formalizes the spread-decomposition upper bound, the cyclic-shift explicit lower bound, the auxiliary-bipartite-graph probabilistic lower bound for $r$-partite hypergraphs, and the explicit simple lower bounds, assembled into all Section 1 theorems in `Main`.

## Module Architecture (Umbrella + 16 Leaf Modules)

| Module | Role & Key Public Declarations (`Papers.arxiv_2212_07580.*`) |
| :--- | :--- |
| `Papers/arxiv_2212_07580.lean` | Umbrella target `Papers.arxiv_2212_07580` publicly re-exporting all 16 leaf modules in alphabetical order |
| `BehrendLemma.lean` | `exists_behrend_sumFree_tuples`, `injective_of_behrend_sumFree_tuples`, `exists_behrend_sumFree_tuples_injective` |
| `Defs.lean` | `IsSizedMatching`, `HasRainbowMatching`, `IsPartiteUniform`, `AvoidsRainbowMatching`, `PartiteAvoidsRainbowMatching`, `avoidsRainbowMatching_iff.{u}`, `partiteAvoidsRainbowMatching_iff.{u}`, `rainbowMatchingEx`, `partiteRainbowMatchingEx`, `avoidsRainbowMatching_rainbowMatchingEx_of_bddAbove`, `avoidsRainbowMatching_iff_le_of_bddAbove`, `partiteAvoidsRainbowMatching_partiteRainbowMatchingEx_of_bddAbove`, `partiteAvoidsRainbowMatching_iff_le_of_bddAbove`, `partiteRainbowMatchingEx_le_rainbowMatchingEx_of_bddAbove` |
| `LinMapCounting.lean` | `zeroOnOnesSubspace`, `finrank_zeroOnOnesSubspace`, `card_zeroOnOnesSubspace`, `card_filter_zeroOnOnesSubspace_eq`, `card_filter_zeroOnOnesSubspace_le_of_mem_span`, `card_filter_zeroOnOnesSubspace_le_of_mem_span_range` |
| `LinearAlgebraBase.lean` | `exists_distinct_apply_ne_zero`, `exists_distinct_apply_ne_zero_of_finite`, `exists_distinct_apply_ne_zero_sharp`, `vandermondeVec`, `linearIndependent_vandermondeVec`, `prodExteriorPower`, `wedgeTopMultilinear`, `edgeVec`, `wedgeTopMultilinear_edgeVec_ne_zero_iff`, `partiteSubspace`, `finrank_partiteSubspace_le`, `partiteEdgeVec`, `partiteWedgeMultilinear`, `partiteWedgeMultilinear_partiteEdgeVec_ne_zero_iff` |
| `LinearAlgebraUpper.lean` | `exists_rainbowMatching_of_gt_mul_choose`, `not_avoidsRainbowMatching_of_gt_mul_choose`, `bddAbove_avoidsRainbowMatching`, `bddAbove_partiteAvoidsRainbowMatching`, `partiteRainbowMatchingEx_le_rainbowMatchingEx`, `rainbowMatchingEx_le_mul_choose`, `exists_rainbowMatching_partite_of_gt_mul_pow`, `partiteRainbowMatchingEx_le_mul_pow` |
| `LowerBoundFixedR.lean` | `cyclicShift`, `cyclicShift_iterate_apply`, `exists_partite_matchings_fixed_r` |
| `Main.lean` | `avoidsRainbowMatching_rainbowMatchingEx`, `avoidsRainbowMatching_iff_le_rainbowMatchingEx`, `not_avoidsRainbowMatching_succ_rainbowMatchingEx`, `partiteAvoidsRainbowMatching_partiteRainbowMatchingEx`, `partiteAvoidsRainbowMatching_iff_le_partiteRainbowMatchingEx`, `not_partiteAvoidsRainbowMatching_succ_partiteRainbowMatchingEx`, `rainbowMatchingEx_le_mul_add_pow`, `one_le_partiteRainbowMatchingEx`, `le_partiteRainbowMatchingEx_fixed_r`, `exists_bounds_fixed_r`, `rainbowMatchingEx_fixed_t_lower`, `partiteRainbowMatchingEx_fixed_t_bounds`, `rainbowMatchingEx_ge_choose_mul_pow_even`, `rainbowMatchingEx_ge_choose_mul_pow_odd`, `partiteRainbowMatchingEx_ge_sqrt_pow_odd`, `partiteRainbowMatchingEx_ge_sqrt_pow_even` |
| `PartiteFixedTLower.lean` | `eq_of_pairwise_disjoint_isolated`, `exists_partite_matchings_fixed_t_stronger`, `exists_partiteAvoidsRainbowMatching_fixed_t` |
| `PartiteFixedTLowerCount.lean` | `factorial_pow_le_pow`, `componentPartition`, `card_tuples_of_componentPartition_le`, `card_tuples_of_finrank_eq_le`, `finrank_span_pair_bounds`, `IsCandidate`, `IsIsolatedCandidate`, `candidate_iff_exists_behrend`, `card_filter_candidate_eq`, `card_filter_candidate_pair_le`, `card_filter_isolated_ge` |
| `PartiteFixedTLowerSetup.lean` | `partVertexEquiv`, `permAt`, `permTupleVec`, `partiteEdge`, `permTupleMatching`, `completePartiteHypergraph`, `isSizedMatching_permTupleMatching`, `auxiliaryBipartiteGraph`, `diffLinearMap`, `le_card_connectedComponent_auxiliaryBipartiteGraph` |
| `SimpleLowerBounds.lean` | `completePartite`, `completePartite_edges`, `mem_edges_completePartite`, `isPartite_completePartite`, `exists_partite_matchings_avoiding_rainbow_odd`, `exists_partite_matchings_avoiding_rainbow_even`, `exists_partite_matchings_avoiding_rainbow_simple`, `sqrt_mul_pred_pow_of_odd`, `sqrt_mul_pred_pow_of_even` |
| `SimpleLowerBoundsGeneral.lean` | `mapMatching`, `mem_mapMatching_iff`, `card_mapMatching`, `pairwise_disjoint_mapMatching`, `no_rainbow_transport`, `lift_matchings_avoiding_rainbow`, `exists_matchings_avoiding_rainbow_even`, `exists_matchings_avoiding_rainbow_odd`, `exists_matchings_avoiding_rainbow_simple` |
| `TriColorSumFree.lean` | `exists_tColor_sumFree_binary_tuples`, `exists_matchings_fixed_t_stronger` |
| `TriColorSumFreeBalance.lean` | `base_gt_nat`, `nat_pow_le_choose_mul`, `balancedCount`, `balancedCount_logConvex`, `balancedFuns`, `balancedFuns_card`, `two_mul_le_pow_sqrt`, `tupleSet`, `card_tupleSet`, `toVec`, `isCand`, `pairRank`, `card_filter_candidate`, `card_filter_two_candidates`, `finrank_two_tuples_bounds` |
| `TriColorSumFreeGraph.lean` | `exists_good_linear_map` |
| `UpperBoundFixedR.lean` | `exists_spread_decomp`, `exists_distinct_colors_of_sum_inv_le_one`, `exists_partial_rainbowMatching_of_spread_decomp`, `exists_rainbowMatching_of_le_pow` |

## Complete Source Correspondence (All 29 Mathematical Items + Labeled Equations)

| Source Item (`main.tex`) | Module(s) | Formalized Declaration(s) (`Papers.arxiv_2212_07580.*`) |
| :--- | :--- | :--- |
| 1. Problem 1.1 (`lines 72–82`) | `Defs`, `Main` | `IsSizedMatching`, `HasRainbowMatching`, `IsPartiteUniform`, `AvoidsRainbowMatching`, `PartiteAvoidsRainbowMatching`, `rainbowMatchingEx`, `partiteRainbowMatchingEx`, `avoidsRainbowMatching_rainbowMatchingEx`, `avoidsRainbowMatching_iff_le_rainbowMatchingEx`, `not_avoidsRainbowMatching_succ_rainbowMatchingEx`, `partiteAvoidsRainbowMatching_partiteRainbowMatchingEx`, `partiteAvoidsRainbowMatching_iff_le_partiteRainbowMatchingEx`, `not_partiteAvoidsRainbowMatching_succ_partiteRainbowMatchingEx` |
| 2. Theorem 1.2 (`lines 86–90`) | `Main` | `exists_bounds_fixed_r` |
| 3. Theorem 1.3 (`lines 98–102`) | `LinearAlgebraUpper` | `rainbowMatchingEx_le_mul_choose` |
| 4. Theorem 1.4 (`lines 112–115`) | `Main` | `rainbowMatchingEx_fixed_t_lower` |
| 5. Theorem 1.5 (`lines 120–123`) | `Main`, `LinearAlgebraUpper`, `PartiteFixedTLower` | `partiteRainbowMatchingEx_fixed_t_bounds`, `partiteRainbowMatchingEx_le_mul_pow`, `exists_partiteAvoidsRainbowMatching_fixed_t` |
| 6. Theorem 2.1 (`lines 142–144`) | `UpperBoundFixedR`, `Main` | `exists_rainbowMatching_of_le_pow`, `rainbowMatchingEx_le_mul_add_pow` |
| 7. Claim 2.2 (`lines 173–175`) | `UpperBoundFixedR` | `exists_distinct_colors_of_sum_inv_le_one` |
| 8. Claim 2.3 (`lines 186–188`) | `UpperBoundFixedR` | `exists_partial_rainbowMatching_of_spread_decomp` |
| 9. Theorem 3.1 (`lines 225–227`) | `LowerBoundFixedR`, `Main` | `cyclicShift`, `exists_partite_matchings_fixed_r`, `le_partiteRainbowMatchingEx_fixed_r` |
| 10. Proposition 4.1 (`lines 284–293`) | `TriColorSumFree`, `TriColorSumFreeBalance`, `TriColorSumFreeGraph` | `exists_tColor_sumFree_binary_tuples` |
| 11. Theorem 4.2 (`lines 303–307`) | `TriColorSumFree` | `exists_matchings_fixed_t_stronger` |
| 12. Theorem 4.3 (`lines 330–334`) | `PartiteFixedTLower` | `exists_partite_matchings_fixed_t_stronger` |
| 13. Lemma 4.4 (`lines 340–348`) | `BehrendLemma` | `exists_behrend_sumFree_tuples`, `injective_of_behrend_sumFree_tuples`, `exists_behrend_sumFree_tuples_injective` |
| 14. Lemma 4.6 (`lines 376–378`) | `PartiteFixedTLowerCount` | `card_filter_isolated_ge` |
| 15. Claim 4.7 (`lines 404–406`) | `PartiteFixedTLower` | `eq_of_pairwise_disjoint_isolated` |
| 16. Claim 4.8 (`lines 426–428`) | `LinMapCounting` | `card_filter_zeroOnOnesSubspace_eq` |
| 17. Claim 4.9 (`lines 435–437`) | `PartiteFixedTLowerCount` | `candidate_iff_exists_behrend` |
| 18. Claim 4.10 (`lines 448–450`) | `PartiteFixedTLowerCount` | `card_filter_candidate_eq` |
| 19. Claim 4.11 (`lines 474–476`) | `PartiteFixedTLowerCount`, `LinMapCounting` | `card_filter_candidate_pair_le`, `card_filter_zeroOnOnesSubspace_le_of_mem_span_range` |
| 20. Claim 4.12 (`lines 490–492`) | `PartiteFixedTLowerCount` | `finrank_span_pair_bounds` |
| 21. Claim 4.13 (`lines 503–506`) | `PartiteFixedTLowerCount` | `card_tuples_of_finrank_eq_le` |
| 22. Definition 4.14 (`lines 510–512`) | `PartiteFixedTLowerSetup` | `auxiliaryBipartiteGraph` |
| 23. Claim 4.15 (`lines 516–518`) | `PartiteFixedTLowerSetup` | `le_card_connectedComponent_auxiliaryBipartiteGraph` |
| 24. Claim 4.16 (`lines 532–534`) | `PartiteFixedTLowerCount` | `card_tuples_of_componentPartition_le` |
| 25. Claim 4.17 (`lines 541–543`) | `PartiteFixedTLowerCount` | `factorial_pow_le_pow` |
| 26. Theorem 4.18 & tightness remark (`lines 587–593`) | `LinearAlgebraBase` | `exists_distinct_apply_ne_zero`, `exists_distinct_apply_ne_zero_of_finite`, `exists_distinct_apply_ne_zero_sharp` |
| 27. Theorem 4.19 (`lines 638–641`) | `SimpleLowerBoundsGeneral`, `Main` | `exists_matchings_avoiding_rainbow_even`, `exists_matchings_avoiding_rainbow_odd`, `exists_matchings_avoiding_rainbow_simple`, `rainbowMatchingEx_ge_choose_mul_pow_even`, `rainbowMatchingEx_ge_choose_mul_pow_odd` |
| 28. Theorem 4.20 (`lines 647–649`) | `SimpleLowerBounds`, `Main` | `exists_partite_matchings_avoiding_rainbow_odd`, `exists_partite_matchings_avoiding_rainbow_even`, `exists_partite_matchings_avoiding_rainbow_simple`, `partiteRainbowMatchingEx_ge_sqrt_pow_odd`, `partiteRainbowMatchingEx_ge_sqrt_pow_even` |
| 29. Setting 4.5 & Equations (2.1), (4.1), (4.2) (`lines 154–156, 343–345, 352–364`) | `UpperBoundFixedR`, `BehrendLemma`, `PartiteFixedTLowerCount`, `PartiteFixedTLower` | `exists_spread_decomp` (Equation (2.1)); `exists_behrend_sumFree_tuples` (Equation (4.1)); Bertrand prime choice (Equation (4.2)), $R \ge P / t^{24t + 12\sqrt{r}}$ (`line 395`), and target sets $Y_i$ (`line 357`) proved inside `exists_partite_matchings_fixed_t_stronger` |

## Formalization Notes

None.

# On the Information Theoretic Secure Aggregation With Uncoded Groupwise Keys

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kai Wan, Xin Yao, Hua Sun, Mingyue Ji, and Giuseppe Caire, *"On the Information Theoretic Secure Aggregation With Uncoded Groupwise Keys"* (`arXiv:2204.11364`, compiled source `secure_aggregation_with_groupwise_keys_v7.tex`).

## Source & Attribution

- **Title**: *On the Information Theoretic Secure Aggregation With Uncoded Groupwise Keys*
- **Author(s)**: Kai Wan, Xin Yao, Hua Sun, Mingyue Ji, Giuseppe Caire
- **Copyright**: Copyright © 2022 Kai Wan, Xin Yao, Hua Sun, Mingyue Ji, Giuseppe Caire (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.11364 (`arXiv:2204.11364v2`); DOI: https://doi.org/10.1109/tit.2024.3422087; IEEE Transactions on Information Theory (Rank #113)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Mathematical Coverage

All formalized declarations live inside `namespace Papers.arxiv_2204_11364`, contain zero `sorry`s, and are proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

- **Mathematical coverage**: Every mathematical definition, system-model constraint, information-theoretic converse, linear coding and interference-alignment construction, rank lemma, and worked example in Sections II–IV and Appendices A–D is formalized in full:
  - System model (`Defs.lean`): `(K, U, S)` two-round protocol `GroupSecAggScheme`, uncoded groupwise key independence `HasIndependentKeys`, uniform inputs `HasUniformInputs`, decodability `IsDecodable`, security `IsSecure`, communication rates `round1Rate` and `round2Rate`, `Achievable`, `CapacityRegion`, and `neededKeyCount`.
  - Baseline converse (`Converse.lean`, `MainTheorems.lean`): Lemma 1 (`lemma1_converse`, `achievable_converse`, `capacityRegion_subset_converse`).
  - Optimal capacity region for $S > K - U$ (`MainTheorems.lean`): Theorem 1 (`theorem_main_result`), group-size invariance above $K - U + 1$ (`capacityRegion_eq_threshold`), exact corner-point achievability (`achievable_corner_point`), threshold active-key and key-length realization (`exists_optimal_scheme_threshold`), and quadratic needed-key bounds (`neededKeyCount_le_half_sq`, `neededKeyCount_le_sq`, `neededKeyCount_le_choose`). In the boundary case $U = 1$ ($S = K$), all $K$ cyclic sets collapse to $[K]$, so `neededKeyCount K 1 = 1` (`card_cyclicActiveV_u_eq_one`), while for $2 \le U \le K - U + 1$ there are $K$ distinct cyclic keys (`card_cyclicActiveV`).
  - Subregion converse and impossibility for $1 \le S \le K - U$ (`Converse.lean`, `EntropySubmodularity.lean`, `MainTheorems.lean`): Theorem 2 (`theorem_subregion`), covering $S = 1$ impossibility (`not_isFeasible_of_s_eq_one`, `capacityRegion_eq_empty_of_s_eq_one`), the generalized conditional-entropy submodularity bound of Appendix B (`condEntQ_submodular_sub_condMutQ`), the tighter round-1 bound for $2 \le S \le K - U$ (`subregion_round1Rate_ge`, `capacityRegion_subset_subregion`), and strict inclusion (`capacityRegion_ssubset_of_le_sub`).
  - Three-regime achievability (`LinearScheme.lean`, `Regime1Cyclic.lean`, `Regime2Pairwise.lean`, `Regime3Decodability.lean`, `Regime3Sets.lean`, `Regime3Alignment.lean`): general field-extension linear coding and Appendix C security (`linearSecAggScheme`, `linearSecAggScheme_isFeasible`, `capacityRegion_superset_of_linearCoding`), Regime 1 cyclic construction + Hall's marriage condition + Lemma 2 (`det_decPoly_ne_zero`, `exists_regime1_coding`), Regime 2 pairwise difference construction over arbitrary fields (`exists_regime2_coding`), and Regime 3 zero-forcing interference alignment + Lemma 3 / Appendix D 5-block specialization (`det_regime3DecPoly_ne_zero`, `card_regime3ActiveV`, `regime3A_fullRank`, `regime3A_nullRank`, `exists_regime3_coding`).
  - Worked examples (`Examples.lean`, `Example3.lean`): explicit feasibility, exact rates $(1, 1/U)$, key counts, and concrete finite-field witnesses over `ZMod 7`, `ZMod 2`, and `ZMod 11` for `(3, 2, 2)`, `(4, 3, 2)`, and `(6, 4, 3)` (Table I), plus `ZMod 2` witnesses for Theorem 1 and Theorem 2 in `MainTheorems.lean`.
- **Empirical sections**: Section V (`Experimental Results`, Amazon EC2 MPI4py runtime measurements) and Appendix E (`Data Tables`) report empirical cloud timing experiments only and contain no mathematical theorems.

## Module Map

- `Papers/arxiv_2204_11364/PolyUtil.lean`: Finite-field extensions (`exists_fieldExt_linearEquiv`), simultaneous Schwartz–Zippel non-vanishing (`exists_eval_ne_zero_of_sum_totalDegree_lt`), cofactor left-null vectors (`cofactorNullVec`), and rank–minor bridges.
- `Papers/arxiv_2204_11364/Entropy.lean`: Base-`q` discrete Shannon entropies (`entQ`, `condEntQ`, `mutQ`, `condMutQ`), equivalence invariance, chain rules, and data-processing inequalities.
- `Papers/arxiv_2204_11364/EntropySubmodularity.lean`: Joint independence tensorization, one-time-pad invariance, and generalized conditional entropy submodularity (`condEntQ_submodular_sub_condMutQ`, Appendix B).
- `Papers/arxiv_2204_11364/Defs.lean`: System model definitions (`GroupSubset`, `UserKeySubset`, `GroupSecAggScheme`, `HasUniformInputs`, `HasIndependentKeys`, `IsDecodable`, `IsSecure`, `IsFeasible`, `Achievable`, `CapacityRegion`, `neededKeyCount`).
- `Papers/arxiv_2204_11364/Combinatorics.lean`: Subset cardinalities and surviving-set extensions (`card_groupSubset`, `card_userKeySubset`, `card_userKeySubset_ge_two`, `exists_groupSubset_superset`, `exists_activeFirstRoundSet_swap`).
- `Papers/arxiv_2204_11364/Basic.lean`: Measurability accessors, mutual key–input independence (`iIndepFun_kvEval`), and uniform partial-sum laws (`entQ_sum_inputs_eq`, `indepFun_sum_inputs_of_exists_notMem`).
- `Papers/arxiv_2204_11364/MonotonicityAndRates.lean`: Normalized communication rate bounds, key-sharing group-size monotonicity (`achievable_mono_S`, `capacityRegion_mono_S`), and finite-field linear-algebra/uniform-pushforward helpers.
- `Papers/arxiv_2204_11364/Converse.lean`: Lemma 1 (`achievable_converse`, `capacityRegion_subset_converse`) and Theorem 2 (`not_isFeasible_of_s_eq_one`, `capacityRegion_eq_empty_of_s_eq_one`, `subregion_round1Rate_ge`, `capacityRegion_subset_subregion`, `capacityRegion_ssubset_of_le_sub`).
- `Papers/arxiv_2204_11364/LinearScheme.lean`: General two-round linear coding scheme (`linearSecAggScheme`), Appendix C security proof (`linearSecAggScheme_isSecure`), exact rates, active-key counts, and `capacityRegion_superset_of_linearCoding`.
- `Papers/arxiv_2204_11364/Regime1Cyclic.lean`: Regime 1 ($U \le K - U + 1$) cyclic key assignment, Hall's marriage condition (`hall_condition_cyclic`), Lemma 2 (`det_decPoly_ne_zero`), and `exists_regime1_coding`.
- `Papers/arxiv_2204_11364/Regime2Pairwise.lean`: Regime 2 ($U > K - U + 1$, $U = K - 1$) deterministic pairwise difference coding over any field (`exists_regime2_coding`).
- `Papers/arxiv_2204_11364/Regime3Decodability.lean`: Regime 3 ($K - U + 1 < U < K - 1$) user-block partition, cofactor vectors (`cofactorNullVecFin`), and Lemma 3 / Appendix D 5-block specialization (`det_regime3DecPoly_ne_zero`).
- `Papers/arxiv_2204_11364/Regime3Sets.lean`: Combinatorial key families $\mathcal{G}_1, \mathcal{G}_2, \mathcal{G}_3$, pairwise disjointness, and exact cardinality (`card_regime3ActiveV`).
- `Papers/arxiv_2204_11364/Regime3Alignment.lean`: Zero-forcing interference-alignment vectors (`regime3A`, `regime3S`), full-rank/null-rank verification (`regime3A_fullRank`, `regime3A_nullRank`), and `exists_regime3_coding`.
- `Papers/arxiv_2204_11364/Examples.lean`: Worked Example 1 `(3, 2, 2)` and Worked Example 2 `(4, 3, 2)` with `ZMod 7` and `ZMod 2` witnesses.
- `Papers/arxiv_2204_11364/Example3.lean`: Worked Example 3 `(6, 4, 3)` and Table I with `ZMod 11` witness.
- `Papers/arxiv_2204_11364/MainTheorems.lean`: Top-level paper results (`lemma1_converse`, `theorem_main_result`, `capacityRegion_eq_threshold`, `achievable_corner_point`, `exists_optimal_scheme_threshold`, `theorem_subregion`), needed-key bounds, and `ZMod 2` non-vacuity checks.
- `Papers/arxiv_2204_11364.lean`: Root umbrella module importing all paper submodules.

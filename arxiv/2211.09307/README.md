# Proactive Resilient Transmission and Scheduling Mechanisms for mmWave Networks

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical model, linear programs, structural theorems, algorithms,
and analytical examples from Mine Gokce Dogan, Martina Cardone, and Christina Fragouli,
*Proactive Resilient Transmission and Scheduling Mechanisms for mmWave Networks*,
`arXiv:2211.09307v1` (2022). All main theorems (including Lemma 1 and Theorem 1 `(P1)`–`(P2)`)
are proved unconditionally under standard Lean axioms; two localized secondary claims (Appendix A's
Algorithm 2 proof step for Theorem 1 `(P1)` and the equal-blockage second part of Remark 8) are
accompanied by formal counterexamples and complete repairs—see `## Formalization Notes` below.

## Source & Attribution

- **Title**: *Proactive Resilient Transmission and Scheduling Mechanisms for mmWave Networks*
- **Author(s)**: Mine Gokce Dogan, Martina Cardone, Christina Fragouli
- **Copyright**: Copyright © 2022 Mine Gokce Dogan, Martina Cardone, Christina Fragouli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.09307 (`arXiv:2211.09307v1`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations live strictly in `namespace Papers.arxiv_2211_09307` and are re-exported by
[`Papers/arxiv_2211_09307.lean`](Papers/arxiv_2211_09307/).

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2211_09307/Defs.lean` | $N$-relay Gaussian FD 1-2-1 networks (`FD121Network` over `TauCeti.Network` / `TauCeti.ArrowWalk`), simple source-to-destination paths (`SimplePath`), LP `P1` constraints `(P1a)–(P1c)`, Eqs. (1)–(2) and (4)–(5), Definition 1, and Remark 2. |
| `Papers/arxiv_2211_09307/LPProperties.lean` | Compactness of the LP `P1` feasible set, continuity and attainment of optimal approximate, average, and worst-case packet rates, permanent-blockage distribution `failurePatternProb`, expectation identity `expectedDeliveredRate_eq_avgRateObj`, and variance formula. |
| `Papers/arxiv_2211_09307/LinearPathsAndEqualCap.lean` | Remark 3 (epigraph LP reformulation), Lemma 1 (`≤ 2N + 2` active paths for optimal average rate), Remark 5 (`k_ℓ = 2N + 2` worst-case separation), Theorem 1 `(P1)` (edge-disjoint optimality for equal link capacities via Menger's theorem), and counterexample to Appendix A's Algorithm 2 (`L2_alg`). |
| `Papers/arxiv_2211_09307/ParallelTwoHop.lean` | Reusable $N$-relay parallel two-hop `FD121Network` infrastructure, LP feasibility reduction, and inverse-capacity water-filling optimality (`sqParallel_isOptimal`). |
| `Papers/arxiv_2211_09307/MotivatingExamples.lean` | Example 1 (Fig. 1, erasure vs. permanent blockage), Example 2 (Fig. 2a, worst-case `(400/41)c²` and average-case `3.24c`), Fig. 2b trade-off curve, Remark 4 (10-path network and equal-capacity parallel networks), and Example 3 (Fig. 3, `2705` paths, optimal average rate `64/125`). |
| `Papers/arxiv_2211_09307/OverlappingAndExamples.lean` | Fig. 5 network (`Fig5Arrow`, `fig5SimplePathEquiv`), Theorem 1 `(P2)` (worst-case `6/5 > 1` and average-case `6144/15625 > 1245328/3796875`), and Remark 6 asymptotic limits approaching `2` vs. `1`. |
| `Papers/arxiv_2211_09307/Remark6Gain.lean` | Capacity-scaling invariance (`scaleCapNet`) and Remark 6 arbitrarily large overlapping-path gains (`remark6_worstCase_gain_unbounded`, `remark6_avgCase_gain_unbounded`). |
| `Papers/arxiv_2211_09307/VarianceExample4.lean` | Remark 7 and Example 4 (Fig. 5 without `p_5`: equal optimal average rate `8192/15625`, characterization of all optimal edge-disjoint schedules, and strict variance reduction `91590656/244140625 < 188891136/244140625`). |
| `Papers/arxiv_2211_09307/PathSelectionAndHybrid.lean` | Algorithms 3 (`pathSelectionAlg`) and 4 (`selectBestPath`), soundness and cardinality bounds, Example 5 (Fig. 1 suboptimality), and Remark 8 (equal-capacity optimality, equal-blockage counterexample and sharp repairs). |
| `Papers/arxiv_2211_09307/HybridMDP.lean` | Section IV.B MDP (`HybridMDP`, `IsValidState`, `mdpStep`, `mdpReward`), informed exploration, Algorithm 1 (`runEpisode`), Eq. (3) SAC objective, and Example 6. |

## Source Correspondence

Compiled source: `bare_jrnl_new_sample4.tex` (`arXiv:2211.09307v1`).

- **Section II.A — System Model, LP `P1`, Eqs. (1)–(2), Definition 1, Remark 2** (`lines 133–176`):
  `FD121Network`, `SimplePath`, `IsFeasibleSchedule`, `approxCapObj`, `blockageRate`,
  `IsOptimalAvgRate`, `IsOptimalWorstCaseRate`, `avgRateObj_eq_approxCapObj_of_zero_blockProb`,
  `worstCaseRateObj_zero_eq_approxCapObj`, `optimalAvgRate_eq_optimalApproxCap_of_zero_blockProb`,
  `optimalWorstCaseRate_zero_eq_optimalApproxCap`.
- **Example 1 (Fig. 1)** (`lines 191–201`):
  `ex1Erasure_isOptimalApproxCap`, `ex1Erasure_optimalApproxCap`, `ex1_avgRate_erasureOpt`,
  `ex1_isOptimalAvgRate`, `ex1_optimalAvgRate`, `ex1_avgRate_p1_gt_p2`.
- **Section II.B — SAC Objective Eq. (3)** (`lines 210–214`):
  `sacObjective`, `sacObjective_zero_temp`, `sacObjective_eq_add_mul`.
- **Section III — Worst-Case & Average Objectives Eqs. (4)–(5), Remark 3** (`lines 219–246`):
  `worstCaseRateObj`, `avgRateObj`, `expectedDeliveredRate_eq_avgRateObj`, `card_failurePatterns`,
  `worstCase_epigraph_iff`, `isOptimalWorstCaseRate_iff_epigraph`.
- **Example 2, Fig. 2b Trade-off Curve, Remark 4** (`lines 249–295`):
  `ex2Worst_lpP1_optimal`, `ex2Worst_lpP1_worstCase_zero`, `ex2Worst_isOptimalWorstCaseRate`,
  `ex2Worst_optimalWorstCaseRate`, `ex2TradeoffSched_curve`, `ex2TradeoffSched_isOptimal`,
  `ex2Avg_lpP1_avgRate`, `ex2Avg_isOptimalAvgRate`, `ex2Avg_optimalAvgRate`,
  `rem4_k1_isOptimal`, `rem4_k2_isOptimal`, `equalCapParallel_isOptimalWorstCaseRate`.
- **Lemma 1, Remark 5, Example 3 (Fig. 3)** (`lines 299–325`):
  `exists_isOptimalAvgRate_card_activePaths_le`,
  `worstCaseRateObj_eq_zero_of_card_activePaths_le`,
  `parallelTwoNPlusThreeNet_not_isOptimalWorstCaseRate_of_card_activePaths_le`,
  `ex3_card_simplePath`, `ex3_isOptimalAvgRate`, `ex3_optimalAvgRate`.
- **Theorem 1 `(P1)` & `(P2)` (Fig. 5)** (`lines 329–358`, `686–750`):
  `exists_isOptimalAvgRate_isEdgeDisjoint_of_const_cap`,
  `exists_isOptimalWorstCaseRate_isEdgeDisjoint_of_const_cap`,
  `theorem1_P2_worstCase`, `theorem1_P2_avgCase`.
- **Remark 6, Remark 7, Example 4** (`lines 364–375`):
  `remark6_worstCase_gap`, `remark6_worstCase_tendsto_two`,
  `remark6_worstCase_edgeDisjoint_tendsto_one`, `remark6_avgCase_tendsto_two`,
  `remark6_worstCase_gain_unbounded`, `remark6_avgCase_gain_unbounded`,
  `optimalAvgRate_ex4Net`, `ex4EdgeDisjoint_eq_single_one`,
  `varianceDeliveredRate_ex4EdgeDisjointSched`, `varianceDeliveredRate_ex4OverlapSched`,
  `varianceDeliveredRate_ex4Overlap_lt_edgeDisjoint`,
  `varianceDeliveredRate_ex4Net_of_edgeDisjoint_optimal`.
- **Section IV.A & Appendix — Algorithms 3 & 4, Example 5, Remark 8**
  (`lines 392–449`, `755–799`):
  `selectBestPath`, `selectBestPathOn_sound`, `pathSelectionAlg`, `pathSelectionAlg_card_le`,
  `pathSelectionList_nodup`, `ex5_p1_strictly_optimal`, `ex5_selectBestPath`,
  `ex5_pathSelectionAlg`, `selectBestPath_not_always_optimal`,
  `remark8_part1_avgRate_le_iff_successProb_le`, `remark8_part1_le_iff_dijkstraLogWeight_ge`,
  `selectBestPath_optimal_of_const_cap`, `rem8Counter_all_paths`, `rem8Counter_widest`,
  `rem8Counter_avgOpt`, `disproof_remark8_part2_widest_path_equiv`,
  `disproof_remark8_part2_avg_opt_not_widest`, `disproof_remark8_part2_selectBestPath_optimal`,
  `selectBestPath_optimal_of_zero_blockProb`, `remark8_part2_repair_equal_length_equiv`,
  `selectBestPath_optimal_of_const_blockProb_layered`.
- **Section IV.B — Hybrid MDP, Algorithm 1, Example 6**
  (`lines 450–509`):
  `HybridMDP`, `IsValidState`, `mdpStep`, `isValidState_mdpStep`, `mdpReward`,
  `informedExplorationAction`, `runEpisode`, `runEpisode_valid`, `example6_next_state`,
  `example6_mdpStep`.

Section V (`Performance Evaluation`, `lines 512–679`) reports empirical Soft Actor-Critic
simulation comparisons (Figs. 6–7) and contains no additional mathematical theorems.

## Formalization Notes

1. **Appendix A, Algorithm 2 (`L2_alg`) (`bare_jrnl_new_sample4.tex:693–737`, `arXiv:2211.09307v1`)**:
   Theorem 1 `(P1)` holds unconditionally and is proved in `LinearPathsAndEqualCap.lean` via
   Menger's edge-disjoint path / min-cut theorem
   (`Papers.arxiv_2211_09307.exists_isOptimalWorstCaseRate_isEdgeDisjoint_of_const_cap`).
   However, the constructive proof in Appendix A via Algorithm 2 (`L2_alg`) restricts the output
   edge-disjoint family `S'` to a subset of the active paths `S = {p : x*_p > 0}` of an arbitrary
   optimal schedule `x*`, asserting at line 715 that `|S'| - k_ℓ > 0` and assigning
   `x_p = t* / (m (|S'| - k_ℓ))` at line 709 with total activation `∑ x_p = 1` claimed at lines
   731 and 735. On the 12-relay unit-capacity network `Papers.arxiv_2211_09307.erratum1Net`
   (which admits `M = 3` edge-disjoint paths and satisfies all standing hypotheses; non-vacuity:
   `Papers.arxiv_2211_09307.erratum1_nonvacuous`), the schedule `erratum1OptimalSchedule`
   activating 6 overlapping paths for `1/6` each is optimal for both `k_ℓ = 1` (`t* = 2/3`) and
   `k_ℓ = 2` (`t* = 1/3`), yet every edge-disjoint subset `S' ⊆ activePaths x*` has cardinality
   at most `2` (`erratum1_card_edgeDisjoint_subset_le_two`). Consequently:
   - At `k_ℓ = 2`, `|S'| - k_ℓ ≤ 0` (`Papers.arxiv_2211_09307.erratum1_algorithm2_fails_k2`),
     refuting line 715 and making the denominator in line 709 nonpositive (zero when `|S'| = 2`).
   - At `k_ℓ = 1`, `|S'| = 2` produces `x_p = 2/3` and `∑_{p ∈ S'} x_p = 4/3 > 1`
     (`Papers.arxiv_2211_09307.erratum1_algorithm2_fails_k1`), violating LP `P1` feasibility at
     lines 731 and 735.
   Replacing Algorithm 2 by choosing a maximum family of `M` edge-disjoint paths in the full
   network (guaranteed by Menger's theorem) repairs the proof of Theorem 1 `(P1)` completely.

2. **Remark 8, equal blockage probabilities (`bare_jrnl_new_sample4.tex:446–449`, `arXiv:2211.09307v1`)**:
   The first statement of Remark 8 (equal link capacities) holds unconditionally and is proved in
   `Papers.arxiv_2211_09307.selectBestPath_optimal_of_const_cap`. The second statement asserts
   that when link capacities differ and all link blockage probabilities are equal, maximizing the
   average packet rate is equivalent to the widest-path problem and `select_best_path` finds the
   optimal path. When the common blockage probability `q` lies in `(0, 1)` and paths have unequal
   hop lengths `|E_p|`, the objective `C_p (1 - q)^{|E_p|}` depends on path length, so both parts
   of this claim fail in general. On the 4-node (`N = 2`) network
   `Papers.arxiv_2211_09307.rem8CounterNet` with constant blockage probability `1/2`
   (non-vacuity: `Papers.arxiv_2211_09307.rem8CounterNet_standing_hyps`), there are exactly two
   simple paths (`Papers.arxiv_2211_09307.rem8Counter_all_paths`): the 3-hop path `p_2` is
   globally widest (`Papers.arxiv_2211_09307.rem8Counter_widest`, capacity `3 > 2`), yet the
   2-hop path `p_1` strictly maximizes average packet rate
   (`Papers.arxiv_2211_09307.rem8Counter_avgOpt`, `1/2 > 3/8`), refuting both directions of the
   widest-path `argmax` equivalence
   (`Papers.arxiv_2211_09307.disproof_remark8_part2_widest_path_equiv`,
   `Papers.arxiv_2211_09307.disproof_remark8_part2_avg_opt_not_widest`), and `selectBestPath`
   selects `p_2` rather than `p_1`
   (`Papers.arxiv_2211_09307.disproof_remark8_part2_selectBestPath_optimal`). Under either of
   two natural sharpened hypotheses—zero blockage probability `q = 0`
   (`Papers.arxiv_2211_09307.remark8_part2_repair_zero_blockProb_equiv`,
   `Papers.arxiv_2211_09307.selectBestPath_optimal_of_zero_blockProb`) or constant blockage
   probability `q ∈ [0, 1)` on an equal-hop-length / layered network
   (`Papers.arxiv_2211_09307.remark8_part2_repair_equal_length_equiv`,
   `Papers.arxiv_2211_09307.selectBestPath_optimal_of_const_blockProb_layered`)—both the
   widest-path equivalence and the optimality of `select_best_path` hold.

3. **Exact rational values for rounded decimals**:
   The paper reports two-decimal rounded figures in Example 2 (`9.76 c²`, `0.56 c`), Theorem 1
   `(P2)` (`0.39`), and Example 4 (`0.52`, `0.77`, `0.38`). The Lean theorems prove the exact
   rational values `(400/41) c²`, `(5/9) c`, `6144/15625`, `8192/15625`,
   `188891136/244140625`, and `91590656/244140625`, together with matching decimal bounds.

# Formalization of *Towards Optimal Tradeoff Between Data Freshness and Update Cost in Information-update Systems* (`arXiv:2204.14123v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zhongdong Liu, Bin Li, Zizhan Zheng, Y. Thomas Hou, and Bo Ji, *"Towards Optimal Tradeoff Between Data Freshness and Update Cost in Information-update Systems"* (`arXiv:2204.14123v2`, DOI `10.1109/JIOT.2023.3234872`).

All declarations reside in `namespace Papers.arxiv_2204_14123`, are re-exported by [`Papers/arxiv_2204_14123.lean`](Papers/arxiv_2204_14123/), and are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external megatheorems.

## Module Organization

| Module | Scope |
| --- | --- |
| `Papers/arxiv_2204_14123/SystemModel.lean` | Section III system model: `RequestStream`, AoI evolution `aoi`/`preAoi` (Eq. (1)), Figure 2 trajectory check, update count `updateCount` (Eq. (2)), total/average costs (Eqs. (3)–(5)), online policies `IsOnlinePolicy` ($\Pi$). |
| `Papers/arxiv_2204_14123/ModelAndGuidelines.lean` | Section IV & Appendices A–B: reactive policies $\Pi^R$, capped reactive policies $\Pi^{R+}$, $\Delta^*$ (Eq. (7)), sample-path dominance, and constructive proofs of Lemma 1 (`reactive_policy_sufficient`) and Lemma 2 (`capped_reactive_policy_sufficient`). |
| `Papers/arxiv_2204_14123/BernoulliArrivals.lean` | Measure-theoretic $\mathrm{Bernoulli}(\lambda)$ slot process (`bernoulliSlotMeasure`), geometric inter-arrival product space (`bernoulliArrivalMeasure`), renewal cycle measure (`bernoulliCycleMeasure`), and pushforward equivalences. |
| `Papers/arxiv_2204_14123/GeneralArrivalGuidelines.lean` | General-probability-space versions of Lemma 1 and Lemma 2 (`reactive_policy_sufficient_measure`, `capped_reactive_policy_sufficient_measure`, `online_capped_reactive_policy_sufficient_measure`) for arbitrary measurable request arrival processes. |
| `Papers/arxiv_2204_14123/ThresholdDefs.lean` | Definition 1 threshold-based policies `thresholdPolicy` ($\pi(\tau) \in \Pi^T$), extended thresholds `extendedThresholdPolicy`, and closed-form cost expression `thresholdAvgCostFormula` (Eq. (11)). |
| `Papers/arxiv_2204_14123/DiscountedMdp.lean` | Section V & Appendix C: request-epoch MDP (`isAdmissibleAction`, `epochCost`, `mdpTransProb`, `mdpPolicyKernel`), $\alpha$-discounted Bellman contraction (Eq. (17)), `hasSum_discountedPolicyValue` on `TauCeti.Probability.markovChainLaw`, and Lemma 3 (`discountedValueFn_monotone`). |
| `Papers/arxiv_2204_14123/AverageCostBellman.lean` | Appendix C & Appendix E: vanishing-discount diagonalization, uniform relative-value bound $|h_\alpha(s)| \le p$, Lemma 4 average-cost Bellman equation (`exists_avgBellmanEq_subseq`, `avgBellmanEq_avgOptGain_avgRelValue`), and greedy threshold structure. |
| `Papers/arxiv_2204_14123/AverageCostMdp.lean` | Section V & Appendix C: Theorem 1 optimality of stationary capped reactive threshold policies over all deterministic and randomized online policies (`exists_optimal_extended_threshold_policy`, `exists_optimal_threshold_policy_of_p_le_f`, `thm_exi_opt_avg_mdp_randomized`). |
| `Papers/arxiv_2204_14123/MarkovChainOptimality.lean` | Theorem 1 stationary Markov-chain optimality on `TauCeti.Probability.markovChainLaw` (Eq. (10), `thm_exi_opt_avg_mdp_markovChain`) and bounded-staleness counterexample (`counterexample_bounded_f_no_finite_threshold_opt`). |
| `Papers/arxiv_2204_14123/ThresholdPerformance.lean` | Section VI & Appendix D: Theorem 2 renewal-reward proof of `hasBernoulliLongTermAvgCost_thresholdPolicy` (Eq. (11)), including expected cycle request count (`integral_cycleReqCount`) and expected cycle cost (`integral_cycleCost`). |
| `Papers/arxiv_2204_14123/ThresholdOptimality.lean` | Discrete unimodality of `thresholdAvgCostFormula`, canonical piecewise-linear real extension `thresholdAvgCostRealExt_unimodal`, Example 1 linear-cost formula & calculus (`thresholdAvgCostFormula_linear`, `linear_opt_threshold_floor_ceil`), and small-$p$ counterexample (`counterexample_small_p_floor_zero`). |
| `Papers/arxiv_2204_14123/CorollaryAndExamples.lean` | Corollary 1 end-to-end optimality (`cor_opt_threshold_overall_optimal`, `cor_opt_threshold_canonical_realExt`), Example 1 overall optimality (`linear_opt_threshold_overall_optimal`), Section VII benchmark (`section7_linear_benchmark`), full-limit convergence (`tendsto_one_sub_alpha_mul_discountedValueFn`), `liminf` & product-measure randomized optimality, and unconditional non-vacuity witnesses. |
| `Papers/arxiv_2204_14123/QuadraticExample.lean` | Example 2 quadratic staleness cost ($f(\Delta) = \Delta^2$), cubic first-order equation, unique minimizing root on $(1/2, \infty)$, overall optimality (`quadratic_opt_threshold_overall`, `quadratic_opt_threshold_overall_of_sixth_le`), and small-$p$ counterexamples (`counterexample_quadratic_small_p`). |
| `Papers/arxiv_2204_14123/PeriodicPerformance.lean` | Section VII periodic policy `periodicPolicy`, non-reactivity (`not_isReactivePolicy_periodicPolicy`), exact sample-path AoI/update count, and long-term average expected cost (`hasBernoulliLongTermAvgCost_periodicPolicy`). |
| `Papers/arxiv_2204_14123/PeriodicOptimality.lean` | Section VII linear periodic optimality (`periodicAvgCostFormula_linear_opt_iff`), counterexamples to $d^* = \lceil \sqrt{2p/\lambda} \rceil$ (`counterexample_ceil_sqrt_periodic_suboptimal`, `counterexample_ceil_sqrt_periodic_suboptimal_at_one`), naive threshold (`deltaStar_linear_eq_ceil`), $\Omega(p)$ vs. $O(\sqrt{p})$ scaling, and $\lambda \to 0^+$ / $\lambda = 1$ regimes. |

## Source Correspondence

| Paper Item (`arXiv:2204.14123v2`) | Lean Declaration(s) (`Papers.arxiv_2204_14123.*`) |
| --- | --- |
| Sec. III, Eqs. (1)–(5), Fig. 2 | `RequestStream`, `aoi`, `preAoi`, `fig2_aoi_values`, `updateCount`, `stalenessCostTotal`, `totalCost`, `avgCostN`, `IsOnlinePolicy`, `HasMeasureLongTermAvgCost`, `HasBernoulliLongTermAvgCost` |
| Sec. IV-A, Eq. (6) & Lemma 1 (Appendix A) | `IsReactivePolicy`, `reactifyPolicy`, `totalCost_reactifySchedule_le`, `reactive_policy_sufficient`, `reactive_policy_sufficient_measure` |
| Sec. IV-B, Eqs. (7)–(8) & Lemma 2 (Appendix B) | `IsCappedReactivePolicy`, `deltaStar`, `capReactivePolicy`, `totalCost_capReactiveSchedule_le`, `capped_reactive_policy_sufficient`, `capped_reactive_policy_sufficient_measure` |
| Sec. V, MDP & Eqs. (9)–(10) | `isAdmissibleAction`, `epochCost`, `mdpTransProb`, `mdpPolicyKernel`, `hasSum_discountedPolicyValue` |
| Appendix C, Eqs. (15)–(17) & Lemma 3 | `discountedValueFn`, `discountedValueFn_bellman`, `finiteStageValue_monotone`, `tendsto_finiteStageValue`, `discountedValueFn_monotone` |
| Appendix C & Appendix E, Lemma 4 | `AvgBellmanEq`, `exists_avgBellmanEq_subseq`, `avgBellmanEq_avgOptGain_avgRelValue`, `avgBellmanEq_eq_mdpTransProb`, `tendsto_one_sub_alpha_mul_discountedValueFn` |
| Sec. V & Appendix C, Theorem 1 | `exists_optimal_extended_threshold_policy`, `exists_optimal_threshold_policy_of_p_le_f`, `exists_optimal_threshold_policy_of_pos_of_p_le_f`, `thm_exi_opt_avg_mdp_markovChain`, `thm_exi_opt_avg_mdp_randomized`, `thm_exi_opt_avg_mdp_randomized_prod`, `avgOptGain_le_liminf_ereal_of_isOnlinePolicy` |
| Sec. VI, Definition 1 | `thresholdPolicy`, `IsThresholdPolicy`, `eq_thresholdPolicy_of_isThresholdPolicy` |
| Sec. VI & Appendix D, Theorem 2, Eq. (11) | `thresholdAvgCostFormula`, `integral_cycleReqCount`, `integral_cycleCost`, `tendsto_bernoulliExpectedAvgCostN_thresholdPolicy`, `hasBernoulliLongTermAvgCost_thresholdPolicy` |
| Sec. VI, Corollary 1, Eq. (12) | `cor_opt_threshold_overall_optimal`, `cor_opt_threshold_overall_optimal_of_one_le`, `cor_opt_threshold_canonical_realExt`, `avgOptGain_eq_min_thresholdAvgCostFormula` |
| Sec. VI, Example 1, Eq. (13) | `linearStalenessCost`, `thresholdAvgCostFormula_linear`, `linearOptRealThreshold`, `linear_opt_threshold_overall_optimal`, `linear_opt_threshold_overall_optimal_of_half_le` |
| Sec. VI, Example 2, Eq. (14) | `quadraticStalenessCost`, `thresholdAvgCostFormula_quadratic`, `quadraticCubicPoly`, `existsUnique_quadraticOptRealThreshold`, `quadratic_opt_threshold_overall`, `quadratic_opt_threshold_overall_of_sixth_le` |
| Sec. VII analytical claims | `section7_linear_benchmark`, `deltaStar_linear_eq_ceil`, `periodicPolicy`, `not_isReactivePolicy_periodicPolicy`, `hasBernoulliLongTermAvgCost_periodicPolicy`, `periodicAvgCostFormula_linear`, `periodicAvgCostFormula_linear_opt_iff`, `naive_linear_cost_ge`, `opt_linear_cost_le`, `tendsto_linearRealCost_lam_zero`, `linear_eq_periodic_at_one`, `linearRealCost_at_one_opt` |
| Unconditional non-vacuity witnesses | `nonvacuity_guidelines_and_policies`, `nonvacuity_mdp_and_threshold_optimality` |

## Formalization Notes

1. **Bounded staleness cost ($\sup_\Delta f(\Delta) < p$) in Theorem 1 (Section V) and Corollary 1 (Section VI, `arXiv:2204.14123v2`)**:
   - In Section IV-B (Eq. (7)), $\Delta^* \triangleq \min\{\Delta \mid f(\Delta) \ge p\}$ is defined implicitly assuming that $f(\Delta) \ge p$ is eventually attained. When $f(\Delta) < p$ for all $\Delta \in \mathbb{N}$, no finite integer threshold $\tau \in \{1, 2, \dots\}$ (Definition 1, Section VI) need be optimal: `Papers.arxiv_2204_14123.counterexample_bounded_f_no_finite_threshold_opt` proves that for $f(0) = 0$, $f(\Delta) = 1$ ($\Delta \ge 1$), $p = 2$, and $\lambda = 1/2$, the never-updating policy (`extendedThresholdPolicy none`, corresponding to $\tau = \infty$) achieves average cost $1$, whereas every finite threshold $\tau \ge 1$ achieves average cost strictly greater than $1$.
   - *Sharp repair*: We formalize Theorem 1 unconditionally over extended thresholds $\tau^* \in \mathbb{N}_{\ge 1} \cup \{\infty\}$ (`exists_optimal_extended_threshold_policy`, `thm_exi_opt_avg_mdp_markovChain`) and prove finite-threshold optimality under the sharp condition $\exists d \in \mathbb{N},\ p \le f(d)$ (`exists_optimal_threshold_policy_of_p_le_f`, `exists_optimal_threshold_policy_of_pos_of_p_le_f`, `cor_opt_threshold_overall_optimal`).

2. **Floor boundary clamping ($\tau' < 1$) and cubic root selection in Corollary 1 (Eq. (12)), Example 1 (Eq. (13)), and Example 2 (Eq. (14), Section VI of `arXiv:2204.14123v2`)**:
   - Under Definition 1 (Section VI), thresholds are positive integers $\tau \ge 1$. When the continuous minimizer $\tau'$ satisfies $0 < \tau' < 1$, $\lfloor \tau' \rfloor = 0$ is not a valid positive integer threshold:
     - In Example 1 ($f(\Delta) = \Delta$), $\tau' \ge 1 \iff p \ge 1/2$ (`one_le_linearOptRealThreshold_iff`). At $p = 1/4, \lambda = 1/2$, `Papers.arxiv_2204_14123.counterexample_small_p_floor_zero` verifies $\tau' = \sqrt{3} - 1 \in (0, 1)$, $\lfloor \tau' \rfloor = 0$, and unique optimal positive integer threshold $\tau^* = 1$.
     - In Example 2 ($f(\Delta) = \Delta^2$), $\tau' \ge 1 \iff p \ge 1/6$ (`one_le_quadraticOptRealThreshold_iff`), and the cubic first-order equation $1 - 6p - 6\tau + 6\tau^2 + \lambda(4\tau - 1)(\tau - 1)^2 = 0$ can also have an additional spurious root in $(0, 1/2)$ (a local maximum) when $p < (1 - \lambda)/6$; `Papers.arxiv_2204_14123.counterexample_quadratic_small_p` verifies both phenomena at $(p, \lambda) = (1/12, 1/2)$ and $(1/24, 1/2)$, while `existsUnique_quadraticOptRealThreshold` proves uniqueness of the minimizing root on $(1/2, \infty)$.
   - *Sharp repair*: We prove the general clamped candidate set $\{\max(1, \lfloor \tau' \rfloor), \lceil \tau' \rceil\}$ for all $p \ge 0$ (`cor_opt_threshold_overall_optimal`, `linear_opt_threshold_overall_optimal`, `quadratic_opt_threshold_overall`) and the exact unclamped candidate set $\{\lfloor \tau' \rfloor, \lceil \tau' \rceil\}$ under the sharp conditions $1 \le \tau'$, $p \ge 1/2$, and $p \ge 1/6$, respectively (`cor_opt_threshold_overall_optimal_of_one_le`, `linear_opt_threshold_overall_optimal_of_half_le`, `quadratic_opt_threshold_overall_of_sixth_le`).

3. **Optimal integer period formula for periodic policies (Section VII of `arXiv:2204.14123v2`)**:
   - Section VII writes $d^* = \lceil \sqrt{2p/\lambda} \rceil$ and $\tau^* = d^* = \lceil \sqrt{2p} \rceil$ as $\lambda \to 1$. Whenever $k^2 < 2p/\lambda < k(k + 1)$ for a positive integer $k$, $\lceil \sqrt{2p/\lambda} \rceil = k + 1$ incurs strictly higher average cost than $d^* = k$: `Papers.arxiv_2204_14123.counterexample_ceil_sqrt_periodic_suboptimal` proves that at $(p, \lambda) = (50, 1/2)$ we have $\lceil \sqrt{2p/\lambda} \rceil = \lceil \sqrt{200} \rceil = 15$ whereas $d^* = 14$ is strictly better and globally optimal, and `Papers.arxiv_2204_14123.counterexample_ceil_sqrt_periodic_suboptimal_at_one` proves the same at $(p, \lambda) = (100, 1)$ for both periodic and threshold policies.
   - *Sharp repair*: `Papers.arxiv_2204_14123.periodicAvgCostFormula_linear_opt_iff` proves the exact characterization: for $p \ge 0$ and $\lambda > 0$, $d^* \ge 1$ minimizes the linear periodic average cost if and only if $d^*(d^* - 1) \le 2p/\lambda \le d^*(d^* + 1)$.

4. **Section VII simulation plots and trace experiments**:
   - The Monte-Carlo simulation plots (Figures 4–6 and 8) and Twitter Twemcache trace experiments (Figures 7 and 9) are empirical illustrations and carry no separate theorem obligations; all analytical claims stated in Section VII (the $\lambda = 0.1, p = 100$ benchmark, naive threshold $\Delta^* = \lceil p \rceil$, periodic policy cost and optimality, $\Omega(p)$ vs. $O(\sqrt{p})$ scaling, and the $\lambda \to 0^+$ and $\lambda = 1$ limits) are formalized.

## Source & Attribution

- **Title**: *Towards Optimal Tradeoff Between Data Freshness and Update Cost in Information-update Systems*
- **Author(s)**: Zhongdong Liu, Bin Li, Zizhan Zheng, Y. Thomas Hou, Bo Ji
- **Copyright**: Copyright © 2022 Zhongdong Liu, Bin Li, Zizhan Zheng, Y. Thomas Hou, Bo Ji (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.14123 (`arXiv:2204.14123v2`); DOI: https://doi.org/10.1109/JIOT.2023.3234872; arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

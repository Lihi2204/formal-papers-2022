# Minimizing the Age of Incorrect Information for Unknown Markovian Source

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Saad Kriouile and Mohamad Assaad, *"Minimizing the Age of Incorrect Information for Unknown Markovian Source"* (`arXiv:2210.09681v1`, `age_belief.tex`).

All declarations reside strictly in `namespace Papers.arxiv_2210_09681` and are verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

---

## Source & Attribution

- **Title**: *Minimizing the Age of Incorrect Information for Unknown Markovian Source*
- **Author(s)**: Saad Kriouile, Mohamad Assaad
- **Copyright**: Copyright © 2022 Saad Kriouile, Mohamad Assaad (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.09681 (`arXiv:2210.09681v1`); `arXiv cs.IT (2022)`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Mathematical Scope & Summary of Repairs

This formalization covers all mathematical models, definitions, assumptions, lemmas, propositions, theorems, corollaries, algorithms, and proofs in `age_belief.tex` (Sections 2–5 and Appendices A–M), as well as the Section 6 parameter configurations and theoretical linear-regret separation between the greedy policy and the online threshold-learning algorithm. (The two empirical Monte Carlo trajectory plots in Section 6 are numerical illustrations of these proven asymptotic regret rates.)

Five mathematical discrepancies in `arXiv:2210.09681v1` were identified during formalization; for each, machine-checked counterexamples under the paper's standing assumptions and sharp repaired theorems are proved (see [Formalization Notes](#formalization-notes) for full details):

1. **Threshold direction in the oscillating regime** (Section 3.2, Theorems 1 & 4; Appendix A): In the two-state oscillating volatile regime $1 - r < \lvert p - r \rvert$ ($N = 2$, $(N - 1)r \ge 4p$), both $V_\beta$ and $\Delta V_\beta$ are increasing in $a_j$ (`discountedValue_monotone_in_maoii_of_oscillating`, `discountedActionDiff_monotone_in_maoii`), so increasing-threshold policies in $a_j$ fail for both discounted (`erratum1_discounted_counterexample`) and undiscounted average cost (`erratum1_avgCost_counterexample`), while *decreasing* threshold policies in $a_j$ are globally optimal (`discounted_decreasing_threshold_of_oscillating`, `average_bellman_decreasing_threshold_of_oscillating`, `optimal_causalPolicy_of_oscillating`).
2. **Closed-form average MAoII and intersection threshold denominator** (Section 3.3, Proposition 2, Eq. (20) & Appendix D, Eq. (86)): The $(1 - N r)^{n+2}$ term in Eq. (20) requires denominator $N r (1 - (1 - \rho)(1 - N r))$ rather than $N r (1 - (1 - \rho)(1 - r))$ (`erratum2_prop2_eq21_counterexample`, repaired in `avgMaoiiCase1_eq_closed` and `lambdaThreshCase1_closed`).
3. **Even-threshold intersection monotonicity** (Section 3.3.2, Theorem 6 & Appendix E, Lemma 15): For $1 - r < \lvert p - r \rvert$, $n \mapsto \lambda(a_{2n})$ is strictly decreasing rather than increasing (`erratum3_case2_counterexample`), collapsing the optimal even threshold over $\{2n\} \cup \{\infty\}$ to a dichotomy between $0$ and $\infty$ at $\lambda_* = 1/(2r) - \overline{a^0}$ (`optimal_evenThreshold_dichotomy`, `optimal_evenThreshold_dichotomy_strict`).
4. **Exploration renewal concentration, threshold regularity, and Algorithm 2 confidence guards** (Section 5, Algorithm 2, Proposition 4 & Proof of Theorem 7): Proposition 4's geometric stopping-index Hoeffding bound fails (`erratum4_prop4_counterexample`), and $r \mapsto n(r)$ diverges near $r = 0$ (`unbounded_optThreshFin_near_zero`) and jumps at tie points (`erratum4_optThreshFin_not_lipschitz`). Adding a symmetric $3\sqrt{\log T / m}$ lower confidence guard (`repairedLearningPolicy`), Binomial/bounded-threshold renewal concentration (`repaired_prop4_explore_renewal_tail`, `prop7_postExplore_renewal_tail`), and Bellman-greedy coupling over co-optimal pairs `{n_0, n_1}` restores $R_\pi(T) \le K \log T$ and $\lvert R_\pi(T) \rvert \le K \log T$ for all $r^* \ne r_l$ (`repairedLearningPolicy_regret_bound`, `repairedLearningPolicy_abs_regret_bound`).
5. **Step-size condition and floor stalling in Algorithm 1** (Section 3.3.2, Algorithm 1 & Remark 2): Remark 2's bound $\alpha < 1 / ((1 - r)^2 - (p - r)^2)$ permits overshooting $n^*$ or stalling at floor increment $0$ (`erratum5_remark2_counterexample`); `repairedThresholdStep` guarantees finite-time convergence under $0 < \alpha$ and $\forall m,\, \alpha (\lambda(a_{m+1}) - \lambda(a_m)) < 1$ (`repairedThresholdAlg_terminates`).

---

## Module Architecture

Root umbrella module: [`Papers/arxiv_2210_09681.lean`](Papers/arxiv_2210_09681/) (`import Papers.arxiv_2210_09681`).

| Module | Mathematical Content |
| :--- | :--- |
| `ModelAndBelief` | Symmetric $N$-state Markovian source (`sourcePMF`, `sourceKernel`), volatile source assumption (`IsVolatileSource`), joint source-channel measure (`jointMeasure`), belief evolution (`beliefSeq`), conditional AoII law, and MAoII sequence `maoiiSeq` (Section 2, Lemmas 1–2; Appendix A, Lemmas 4, 6–9). |
| `CompanionSpectrum` | Lumped $(n+1)\times(n+1)$ transition matrix (`lumpedFullMatrix`), $n \times n$ companion matrix $Q$ (`lumpedCompanionMatrix`), characteristic polynomial, strict spectral radius bound $\gamma < 1$, and geometric matrix-power decay (Section 5, Proposition 9, Appendix M). |
| `ConcentrationBounds` | Adapted martingale-difference Hoeffding bounds (`adapted_bounded_sum_hoeffding`), empirical estimator `rHat`, high-probability event `goodEstimatorEvent`, Erratum 4 Proposition 4 counterexample, and Binomial / bounded-threshold renewal concentration (Section 5, Appendices F–G, I). |
| `DiscountedMDP` | Discounted Bellman operator (`bellmanOp`), contracting value iteration (`discountedValue`), Theorems 1–3, Erratum 1 discounted counterexample, Theorem 2 vanishing-discount subsequence limit (`vanishing_discount_subseq_limit`), average Bellman equation, and causal-policy lower bound (Sections 3.1–3.2, Appendices A–B, Lemma 5). |
| `ThresholdSteadyState` | Age-index DTMC kernel (`dtmcStepProb`), stationary distributions (`stationaryDistCase1`, `stationaryDistCase2Even`, non-existence for odd thresholds in Case 2), closed-form steady-state MAoII and active rate, and Erratum 2 counterexample (Section 3.3, Propositions 1–3, Appendix C). |
| `ThresholdOptimality` | Intersection thresholds (`lambdaThreshCase1`, `lambdaLimit`, `lambdaThreshCase2Even`), monotonicity/antitonicity, optimal threshold characterization (Theorems 5–6), Erratum 3 & 5 counterexamples, and repaired Algorithm 1 (`repairedThresholdAlg_terminates`) (Section 3.3, Appendices D–E, Lemmas 10–15). |
| `PolicyMarkovBridge` | Stationary age-index causal policies (`policyOfActive`, `thresholdCausalPolicy`, `evenThresholdCausalPolicy`, `neverTransmitPolicy`) and multi-step DTMC distribution pushforward on `jointMeasure`. |
| `BellmanOptimality` | Finite-horizon Bellman telescoping, Cesàro convergence of Bellman-greedy policies, global optimality over `CausalPolicy N` (`optimal_causalPolicy_of_monotone`, `optimal_causalPolicy_of_oscillating`), and Erratum 1 undiscounted average-cost counterexample (`erratum1_avgCost_counterexample`). |
| `PolicySteadyState` | Finite-horizon $\ell^1$ and expected-cost geometric decay (`exists_sum_dtmc_threshold_cost_sub_le`, `exists_sum_maoiiSeq_sub_limit_le`) and Cesàro steady-state convergence for threshold policies (Section 3.3 & Section 5). |
| `RegimeCostOptimality` | Exact regime-wise optimal causal cost $C^*$ and tie-point Bellman co-optimality (`bellman_greedy_of_case1_cost_eq`, `optimal_causalPolicy_cost_of_lt_lambdaLimit`, `optimal_causalPolicy_cost_of_lambdaLimit_le`). |
| `ThresholdMapRegularity` | Critical transition rate $r_l$ (`rLimit`), optimal threshold map (`optThreshFin`, `optThresh`), Erratum 4 near-zero unboundedness and tie-point discontinuity counterexamples, and compact interval / local ball regularity (`exists_optThreshFin_le_on_Icc`, `exists_ball_optThreshFin_eq`, `exists_ball_optThreshFin_mem_pair`). |
| `FeedbackPolicies` | Piggybacked 1-bit transition feedback causal policies (`FeedbackCausalPolicy`), feedback trajectories (`feedbackAoiiRV`, `feedbackStageCost`, `feedbackReceptionCount`), and joint filtration (`sourceChannelFiltration`). |
| `FeedbackBellman` | Conditional expectation identity `integral_feedbackAoiiRV_eq_maoiiSeq` and finite-horizon Bellman lower bound `finiteHorizon_avgCost_bellman_lower_bound_feedback` for arbitrary `FeedbackCausalPolicy N`. |
| `LearningAlgorithm` | Empirical history estimators (`histReceptionCount`, `histSampleCount`, `histSampleSum`, `histEstimator`), Algorithm 2 phase automaton (`LearningPhase`, `repairedPhaseStep`, `paperPhaseStep`), `repairedLearningPolicy`, `paperLearningPolicy`, and `greedyLearningPolicy`. |
| `StoppedMarkovHoeffding` | Strong Markov property of `sourceState` relative to `sourceChannelFiltration`, stopped reception times (`stoppedReceptionTime`), Lemma 3 (`learning_estimator_hoeffding`), and Corollary 1 (`learning_goodEstimatorEvent_prob_ge`). |
| `StoppingTimeBounds` | Trajectory phases (`phaseAt`), exploration stopping times (`explore0ExitTime`, `explore1ExitTime`), events `eventA` and `eventB`, Propositions 4–7, Appendix H Lemmas 17–18, and compact parameter confinement (`compact_confinement_on_good`). |
| `ExploitConcentration` | Co-optimal closed-ball thresholds (`exists_closedBall_coOptimal_threshold`), Appendix J Lemmas 19–20, filtration-measurable exploitation event `goodExploitAtL2`, and Proposition 8 (`prop8_exploit_disagreement_tail`). |
| `RegretHelpers` | Expected cumulative regret `feedbackRegret` (Eq. (26)), uniform stage-cost bounds, rare-event tail bounds, nonnegativity of `optimalAvgCost`, and Bellman potential witness (`avgBellman_witness_of_ne`). |
| `RegretFiniteCase` | Finite-threshold regime ($r^* < r_l$) $O(\log T)$ regret bound (`repairedLearningPolicy_regret_bound_of_lt_rLimit`) via Bellman-greedy coupling over $\{n_0, n_1\}$. |
| `RegretBound` | Infinite-threshold regime ($r_l < r^*$) $O(\log T)$ regret bound (`repairedLearningPolicy_regret_bound_of_rLimit_lt`), full Theorem 7 (`repairedLearningPolicy_regret_bound`), and two-sided regret bound (`repairedLearningPolicy_abs_regret_bound`). |
| `NumericalWitnesses` | Section 6 exact rational parameter witnesses (`section6_rLimit_bounds`, `section6_case_gt_rLimit`, `section6_case_lt_rLimit`, `section6_volatile_witness`). |
| `GreedyLinearRegret` | Theoretical linear regret lower bound $R_{\mathrm{greedy}}(T) \ge c_0 T - C_0$ for `greedyLearningPolicy` in the finite-threshold regime $r^* < r_l$ (`greedyLearningPolicy_linear_regret_of_lt_rLimit`). |

---

## Theorem & Definition Correspondence

| Source Item (`age_belief.tex`) | Module | Lean Declaration(s) |
| :--- | :--- | :--- |
| Section 2, Markovian source & channel, Eq. (1) | `ModelAndBelief` | `sourcePMF`, `sourceKernel`, `SourceChannelSpace`, `jointMeasure` |
| Section 2, Assumption 1 | `ModelAndBelief` | `IsVolatileSource` |
| Section 2, AoII & MAoII metrics, Eqs. (2)–(8) | `ModelAndBelief` | `aoiiRV`, `maoiiSeq`, `integral_aoiiRV_eq_maoiiSeq` |
| Section 2.3, Lemma 1 | `ModelAndBelief` | `beliefSeq`, `belief_evolution_succ` |
| Section 2.3, Lemma 2 | `ModelAndBelief` | `cond_aoiiRV_eq_zero`, `cond_aoiiRV_eq_of_pos_le`, `maoiiSeq_eq` |
| Section 3.1, Problem (9), Eq. (10) | `PolicyMarkovBridge`, `DiscountedMDP` | `policyStageCost`, `vanishing_discount_avg_bellman` |
| Section 3.2, Definition 1 (threshold policy) | `DiscountedMDP`, `PolicyMarkovBridge` | `thresholdCausalPolicy`, `evenThresholdCausalPolicy`, `neverTransmitPolicy` |
| Section 3.2, Eqs. (11)–(14), Bellman operator | `DiscountedMDP` | `bellmanOp`, `contractingWith_bellmanOp`, `discountedValue` |
| Section 3.2, Theorem 1 | `DiscountedMDP` | `discounted_threshold_of_monotone`, `discounted_decreasing_threshold_of_oscillating`, `erratum1_discounted_counterexample` |
| Section 3.2, Theorem 2 | `DiscountedMDP` | `vanishing_discount_subseq_limit`, `vanishing_discount_avg_bellman`, `avgCost_bellman_lower_bound` |
| Section 3.2, Theorem 3 | `DiscountedMDP` | `discountedValue_sub_zero_bound` |
| Section 3.2, Theorem 4 (average-cost threshold optimality) | `DiscountedMDP`, `BellmanOptimality` | `average_bellman_threshold_of_monotone`, `average_bellman_decreasing_threshold_of_oscillating`, `optimal_causalPolicy_of_monotone`, `optimal_causalPolicy_of_oscillating`, `erratum1_avgCost_counterexample` |
| Section 3.3, Proposition 1, Eqs. (18)–(19) | `ThresholdSteadyState` | `stationaryDistCase1`, `stationaryDistCase2Even`, `no_stationaryDist_case2Odd` |
| Section 3.3, Proposition 2, Eqs. (20)–(21) | `ThresholdSteadyState`, `PolicySteadyState` | `avgMaoiiCase1_eq_closed`, `avgMaoiiCase2Even_eq_closed`, `thresholdCausalPolicy_avgMaoii_tendsto`, `erratum2_prop2_eq21_counterexample` |
| Section 3.3, Proposition 3, Eqs. (22)–(23) | `ThresholdSteadyState`, `PolicySteadyState` | `avgActiveCase1_eq`, `avgActiveCase2Even_eq`, `thresholdCausalPolicy_avgActive_tendsto` |
| Section 3.3.1, Definition 2, Eq. (24) | `ThresholdOptimality` | `lambdaThreshCase1`, `lambdaLimit` |
| Section 3.3.1, Theorem 5 | `ThresholdOptimality`, `RegimeCostOptimality` | `optimal_threshold_case1`, `lambdaThreshCase1_closed`, `optimal_causalPolicy_cost_of_lt_lambdaLimit`, `optimal_causalPolicy_cost_of_lambdaLimit_le` |
| Section 3.3.2, Definition 3, Eq. (25) | `ThresholdOptimality` | `lambdaThreshCase2Even` |
| Section 3.3.2, Theorem 6 | `ThresholdOptimality` | `optimal_evenThreshold_dichotomy`, `optimal_evenThreshold_dichotomy_strict`, `erratum3_case2_counterexample` |
| Section 3.3.2, Algorithm 1 & Remark 2 | `ThresholdOptimality` | `repairedThresholdStep`, `repairedThresholdAlg_terminates`, `erratum5_remark2_counterexample` |
| Section 4, Definition 4 ($t_i, r_i, n(r_i), p(t), N(t)$) | `FeedbackPolicies`, `LearningAlgorithm` | `feedbackReceptionCount`, `histEstimator`, `optThresh`, `optThreshFin` |
| Section 4, Eq. (26) (regret function) | `RegretHelpers` | `feedbackRegret`, `feedbackRegret_def` |
| Section 4–5, Algorithm 2 | `LearningAlgorithm` | `LearningPhase`, `repairedPhaseStep`, `repairedLearningPolicy`, `paperLearningPolicy` |
| Section 5, Theorem 7 | `RegretFiniteCase`, `RegretBound` | `repairedLearningPolicy_regret_bound_of_lt_rLimit`, `repairedLearningPolicy_regret_bound_of_rLimit_lt`, `repairedLearningPolicy_regret_bound`, `repairedLearningPolicy_abs_regret_bound` |
| Section 5, Lemma 3 | `ConcentrationBounds`, `StoppedMarkovHoeffding` | `adapted_bounded_sum_hoeffding`, `learning_estimator_hoeffding` |
| Section 5, Corollary 1 | `ConcentrationBounds`, `StoppedMarkovHoeffding` | `goodEstimatorEvent`, `learning_goodEstimatorEvent_prob_ge` |
| Section 5, Proposition 4 | `ConcentrationBounds`, `StoppingTimeBounds` | `repaired_prop4_explore_renewal_tail`, `binomial_renewal_count_bound`, `erratum4_prop4_counterexample` |
| Section 5, Proposition 5 | `StoppingTimeBounds` | `explore0ExitTime`, `prop5_explore0ExitTime_tail` |
| Section 5, Proposition 6 ($T_1 \le L_1$) | `StoppingTimeBounds` | `explore1ExitTime`, `prop6_explore1ExitTime_tail`, `compact_confinement_on_good` |
| Section 5, Proposition 7 | `StoppingTimeBounds` | `prop7_postExplore_renewal_tail` |
| Section 5, Proposition 8 | `ExploitConcentration` | `goodExploitTrajectoryEvent`, `prop8_exploit_disagreement_tail` |
| Section 5, Proposition 9 | `CompanionSpectrum` | `lumpedFullMatrix`, `lumpedCompanionMatrix`, `lumpedCompanionMatrix_eigenvalue_norm_lt_one`, `exists_lumpedFullMatrix_pow_sub_stationary_le` |
| Section 6, Numerical parameter settings & greedy policy comparison | `LearningAlgorithm`, `NumericalWitnesses`, `GreedyLinearRegret` | `greedyLearningPolicy`, `section6_rLimit_bounds`, `section6_case_gt_rLimit`, `section6_case_lt_rLimit`, `greedyLearningPolicy_linear_regret_of_lt_rLimit` |
| Appendix A, Lemmas 4–9 | `ModelAndBelief`, `DiscountedMDP` | `maoiiSeq_strictMono`, `discountedValue_monotone_in_maoii`, `maoiiSeq_even_strictMono`, `maoiiSeq_odd_strictAnti`, `maoiiSeq_even_le_odd`, `abs_maoiiSeq_add_two_sub_antitone` |
| Appendices D–E, Lemmas 10–15 | `ThresholdOptimality` | `lambdaThreshCase1_strictMono`, `optimal_threshold_case1_succ`, `optimal_threshold_case1_inf`, `lambdaThreshCase2Even_strictAnti` |
| Appendices G–L, Lemmas 16–20 | `ConcentrationBounds`, `StoppingTimeBounds`, `ExploitConcentration` | `binomial_renewal_count_bound`, `explore0ExitTime_le_of_good_of_count`, `lem15_fixed_count_disagreement_le`, `lem_upper_bound_N_t_algebraic`, `rHat_tail_union_bound_le_pow_seven` |

## Formalization Notes

This section records mathematical discrepancies identified in the compiled LaTeX source of Saad Kriouile and Mohamad Assaad, *"Minimizing the Age of Incorrect Information for Unknown Markovian Source"* (`arXiv:2210.09681v1`, `age_belief.tex`), together with machine-checked counterexamples satisfying the paper's standing assumptions and the repaired theorems formalized in `Papers/arxiv_2210_09681/`.

---

### 1. Threshold Direction in the Oscillating Regime (Section 3.2, Theorems 1 & 4; Appendix A)

- **Compiled source location**: `age_belief.tex`, Theorem 1 (lines 701–703), Theorem 4 (lines 720–722), and Appendix A (lines 1820–1822).
- **Statement discrepancy**: Under Assumption 1 ($(N - 1)r \ge 4p$), Theorems 1 and 4 state unconditionally that the optimal discounted and average-cost scheduling policies are *increasing* threshold policies in $a_j$ (transmit when $a_j$ exceeds a threshold).
  In the two-state oscillating regime $1 - r < \lvert p - r \rvert$ ($N = 2$, $r \ge 4p$), $a_{2k}$ increases with $k$ while $a_{2k+1}$ decreases with $k$ (Appendix A, Lemma 6), and $a_{2k} \le a_{2k'+1}$ (Lemma 8). Consequently, Appendix A Lemma 5 remains true in both regimes — $V_\beta$ **is** increasing in $a_j$ (`discountedValue_monotone_in_maoii_of_oscillating`) — but because the one-step age shift $j \mapsto j + 1$ reverses the ordering of $a_j$ (`maoiiSeq_succ_antitone_of_oscillating`), the Bellman action-advantage difference $\Delta V_\beta(j) = \lambda + \rho\beta(V_\beta(0) - V_\beta(j + 1))$ is **increasing** rather than decreasing in $a_j$ (`discountedActionDiff_monotone_in_maoii`). Optimal policies in both the discounted and undiscounted average-cost problems are therefore *decreasing* threshold policies in $a_j$ (active when $a_j < \tau$, passive when $a_j > \tau$), rather than increasing threshold policies.
- **Machine-checked counterexamples**:
  - **Discounted problem (Theorem 1)** (`erratum1_discounted_counterexample` in `Papers/arxiv_2210_09681/DiscountedMDP.lean`): At $N = 2$, $p = 1/10$, $r = 9/10$, $\rho = 1/2$, $\beta = 9/10$, and $\lambda = 1/4$, the source satisfies `IsVolatileSource 2 (1/10) (9/10)` ($9/10 \ge 4/10$) and $1 - r < \lvert p - r \rvert$, with $a_0 = 0 < 27/100 = a_2$. Nevertheless,
    $$\Delta V_\beta(0) = -\frac{685}{43043} < 0 < \frac{104461}{8608600} = \Delta V_\beta(2),$$
    so active scheduling is strictly optimal at $j = 0$ ($a_0 = 0$) whereas passive idling is strictly optimal at $j = 2$ ($a_2 = 27/100$).
  - **Undiscounted average-cost problem (Theorem 4)** (`erratum1_avgCost_counterexample` in `Papers/arxiv_2210_09681/BellmanOptimality.lean`): At $N = 2$, $p = 1/10$, $r = 9/10$, $\rho = 1/2$, and $\lambda = 1/5$ (satisfying `IsVolatileSource 2 (1/10) (9/10)` and $1 - r < \lvert p - r \rvert$), the decreasing-threshold policy `policyOfActive 2 (fun j ↦ decide (maoiiSeq 2 (1/10) (9/10) j < 5/9))` attains exact undiscounted average cost $26341 / 50745 \approx 0.51909$, strictly beating every monotone-in-$a_j$ stationary policy (including every increasing threshold policy $a_j \ge \tau$, $a_j > \tau$, and `neverTransmitPolicy`) as well as every age-index threshold policy `thresholdCausalPolicy 2 n` ($\liminf \ge 527 / 1000 = 0.527 > 26341 / 50745$).
- **Sharp repair**:
  - Under the non-oscillating condition $\lvert p - r \rvert \le 1 - r$, $V_\beta(j)$ is monotone in $j$, $\Delta V_\beta(j)$ is antitone in $j$, and the optimal discounted and average-cost policies are increasing threshold policies in $j$ (and in $a_j$ when $\lvert p - r \rvert < 1 - r$): `discounted_threshold_of_monotone`, `discounted_threshold_maoii_of_strict`, `average_bellman_threshold_of_monotone` (`DiscountedMDP.lean`), and `optimal_causalPolicy_of_monotone` (`BellmanOptimality.lean`).
  - Under the oscillating volatile condition $1 - r < \lvert p - r \rvert$ and $(N - 1)r \ge 4p$, both $V_\beta$ and $\Delta V_\beta$ are increasing in $a_j$ (`discountedValue_monotone_in_maoii_of_oscillating`, `discountedActionDiff_monotone_in_maoii`), and an optimal *decreasing* threshold policy in $a_j$ exists in both the discounted and undiscounted average-cost problems: `discounted_decreasing_threshold_of_oscillating`, `discounted_decreasing_threshold_index_of_oscillating`, `average_bellman_decreasing_threshold_of_oscillating` (`DiscountedMDP.lean`), and `optimal_causalPolicy_of_oscillating` (`BellmanOptimality.lean`).

---

### 2. Closed-Form Average MAoII and Intersection Threshold Denominator (Section 3.3, Proposition 2, Eq. (20) & Appendix D, Eq. (86))

- **Compiled source location**: `age_belief.tex`, Proposition 2, Eq. (20) (lines 785–789) and Appendix D, Eq. (86) (lines 1922–1932).
- **Statement discrepancy**: For $1 - r \ge \lvert p - r \rvert$, the fourth term of Eq. (20) is written with denominator $N r (1 - (1 - \rho)(1 - r))$:
  $$+\frac{(1 - \rho)(1 - N r)^{n+2}}{N r (1 - (1 - \rho)(1 - r))},$$
  and Appendix D Eq. (86) propagates this into $\lambda(a_n)$ with numerator $1 - (1 - \rho)(1 + (N - 1)r)$ and denominator $1 - (1 - \rho)(1 - r)$ in the $(1 - N r)^{n+2}$ term. Expanding the geometric series $\sum_{i=0}^{n-1} (1 - \rho)^i (1 - N r)^i$ yields common ratio $(1 - \rho)(1 - N r)$, so the denominator in Eq. (20) must be $N r (1 - (1 - \rho)(1 - N r))$, and the corresponding factor in $\lambda(a_n)$ has numerator $\rho$ and denominator $1 - (1 - \rho)(1 - N r)$.
- **Machine-checked counterexample** (`erratum2_prop2_eq21_counterexample` in `Papers/arxiv_2210_09681/ThresholdSteadyState.lean`, where the legacy identifier `paperEq21Rhs` denotes the unmodified Eq. (20) right-hand side): At $N = 5$, $p = 0$, $r = 1/4$, $\rho = 1/2$, and threshold $n = 0$ (which satisfies `IsVolatileSource 5 0 (1/4)` and $\lvert p - r \rvert \le 1 - r$), the exact stationary average MAoII `avgMaoiiCase1 5 0 (1/4) (1/2) 0` equals $32/45$, whereas the unmodified Eq. (20) expression `paperEq21Rhs 5 0 (1/4) (1/2) 0` evaluates to $18/25 \ne 32/45$.
- **Sharp repair**: `avgMaoiiCase1_eq_closed` (`Papers/arxiv_2210_09681/ThresholdSteadyState.lean`) and `lambdaThreshCase1_closed` (`Papers/arxiv_2210_09681/ThresholdOptimality.lean`) establish the exact closed-form identities with denominator $N r (1 - (1 - \rho)(1 - N r))$ in Eq. (20) and numerator $\rho$ over denominator $1 - (1 - \rho)(1 - N r)$ in Eq. (86).

---

### 3. Monotonicity and Optimal Even-Threshold Dichotomy in the Oscillating Regime (Section 3.3.2, Theorem 6 & Appendix E, Lemma 15)

- **Compiled source location**: `age_belief.tex`, Theorem 6 (lines 856–863) and Appendix E, Lemma 15 (lines 2005–2007).
- **Statement discrepancy**: In the regime $1 - r < \lvert p - r \rvert$ ($N = 2$), Appendix E Lemma 15 claims that $n \mapsto \lambda(a_{2n})$ is increasing, and Theorem 6 states that for $\lambda(a_{2n}) < \lambda \le \lambda(a_{2(n+1)})$, the optimal even threshold policy is $a_{2(n+1)}$. For any volatile oscillating source ($N = 2$, $0 \le p$, $0 < r < 1$, $p + r = 1$, $r \ge 4p$, $0 < \rho < 1$), the sequence $n \mapsto \lambda(a_{2n})$ is strictly decreasing (`lambdaThreshCase2Even_strictAnti`), so the interval $(\lambda(a_{2n}), \lambda(a_{2(n+1)})]$ is empty for every $n \in \mathbb{N}$.
- **Machine-checked counterexample** (`erratum3_case2_counterexample` in `Papers/arxiv_2210_09681/ThresholdOptimality.lean`): At $N = 2$, $p = 1/10$, $r = 9/10$, and $\rho = 1/2$ (`IsVolatileSource 2 (1/10) (9/10)` and $1 - r < \lvert p - r \rvert$),
  $$\lambda(a_0) = \frac{45}{133} > \frac{7407}{26600} = \lambda(a_2),$$
  so no $\lambda \in \mathbb{R}$ satisfies $\lambda(a_0) < \lambda \le \lambda(a_2)$.
- **Sharp repair**: `optimal_evenThreshold_dichotomy` and `optimal_evenThreshold_dichotomy_strict` (`Papers/arxiv_2210_09681/ThresholdOptimality.lean`) prove that over $\{2n : n \in \mathbb{N}\} \cup \{\infty\}$, no positive even threshold $2n$ ($n \ge 1$) can beat $\min(\overline{a^0} + \lambda, 1/(2r))$, yielding an exact two-point dichotomy at the switching threshold $\lambda_* := \frac{1}{2r} - \overline{a^0}$ (which satisfies $\lambda_* < \lambda(a_0)$):
  - for $\lambda < \lambda_*$ (i.e., $\overline{a^0} + \lambda < 1/(2r)$), threshold $n^* = 0$ (always transmit) is uniquely optimal over $\{2n\} \cup \{\infty\}$;
  - for $\lambda = \lambda_*$ (i.e., $\overline{a^0} + \lambda = 1/(2r)$), threshold $0$ and the never-transmit policy ($\infty$) tie as optimal;
  - for $\lambda > \lambda_*$ (i.e., $1/(2r) < \overline{a^0} + \lambda$), the never-transmit policy ($\infty$, with average cost $1/(2r)$) strictly beats every finite even threshold $2n$.

---

### 4. Exploration Renewal Concentration, Threshold Regularity, and Algorithm 2 Confidence Guards (Section 5, Algorithm 2, Proposition 4 & Proof of Theorem 7)

- **Compiled source location**: `age_belief.tex`, Algorithm 2 (lines 966–990), Proposition 4 (lines 1042–1045; Appendix G, lines 2043–2059), and Proof of Theorem 7 (lines 1105–1106).
- **Statement discrepancies**:
  1. **Geometric Hoeffding bound at a random stopping index (Proposition 4)**: Proposition 4 claims that during threshold-$0$ exploration ($t \in [0, T_0 - 1]$) with $c = (1 - \rho)/\rho$,
     $$\mathbb{P}\!\left(N(t) > \frac{1}{c^2}\bigl(\sqrt{t c}\bigl(\sqrt{t c} - \sqrt{\log T}\bigr) - 1\bigr)\right) \ge 1 - \frac{2}{T^2},$$
     derived in Appendix G by applying Hoeffding's bounded-difference inequality to $\sum_{i=1}^{N(t)+1} c_i$, where $c_i \sim \mathrm{Geom}(\rho)$ are unbounded geometric random variables and $N(t) + 1$ is a random stopping index. For $c = 1$ ($\rho = 1/2$) and $t = T = 1000$, $N(1000) \sim \mathrm{Binomial}(1000, 1/2)$ has mean $500$, whereas the threshold on the right-hand side exceeds $900$, so the event holds with probability $< 2/1000^2$ rather than $\ge 1 - 2/1000^2$.
  2. **Global Lipschitz continuity and boundedness of $r \mapsto n(r)$ near $r = 0$ and at tie points (Proof of Theorem 7 & Algorithm 2)**: Line 1105 claims that on $[0, a]$ with $a < r_l$, the integer-valued optimal threshold map $r \mapsto n(r)$ is globally Lipschitz ($\lvert n(r) - n(r') \rvert < C_1 \delta$ for all $r, r' \in [0, a]$) and uniformly bounded. In fact, $n(r) \to +\infty$ as $r \to 0^+$, and at any tie point $\lambda = \lambda(n_0, r^*)$, $n(r)$ has a unit jump discontinuity ($n(r^*) = n_0$ while $n(r) \ge n_0 + 1$ immediately to the left of $r^*$). Moreover, Algorithm 2's second `While` loop (line 966) checks only the one-sided upper guard $r_{i-1} + 2\sqrt{\log T / (i - 1)} < r_l$, allowing the algorithm to enter the exploit phase with $r_{i-1}$ arbitrarily close to $0$.
- **Machine-checked counterexamples**:
  - `erratum4_prop4_counterexample` (`Papers/arxiv_2210_09681/ConcentrationBounds.lean`): At $\rho = 1/2$ ($c = 1$) and $t = T = 1000$ on `Fin 1000 → Bool`, proves `900 < prop4Threshold 1 1000 1000` and $\mathbb{P}(N(1000) > \mathrm{prop4Threshold}(1, 1000, 1000)) < 1 - 2/1000^2$.
  - `unbounded_optThreshFin_near_zero` (`Papers/arxiv_2210_09681/ThresholdMapRegularity.lean`): Proves that for any $N \ge 3$, $0 < \rho < 1$, $\lambda > 0$, $a > 0$, and $M \in \mathbb{N}$, there exists $r \in (0, \min(a, r_l)]$ with $r \le 1/(N - 1)$ such that `optThreshFin N r ρ lam > M`.
  - `erratum4_optThreshFin_not_lipschitz` (`Papers/arxiv_2210_09681/ThresholdMapRegularity.lean`): At $N = 5$, $r^* = 1/10$, $\rho = 1/2$, and $\lambda = \lambda(a_0) = 16/33$ ($r^* < r_l$), proves `optThreshFin 5 (1/10) (1/2) (16/33) = 0` while every neighborhood of $1/10$ contains valid $r < r_l$ with $\lvert n(r) - n(1/10) \rvert \ge 1$.
- **Sharp repair**:
  - **Symmetric confidence guard (`repairedLearningPolicy`)**: `repairedPhaseStep` and `repairedLearningPolicy` (`Papers/arxiv_2210_09681/LearningAlgorithm.lean`) guard the second `While` loop with both lower and upper confidence bounds $3\sqrt{\log T / m} < r_{i-1}$ and $r_{i-1} + 3\sqrt{\log T / m} < r_l$. On the high-probability concentration event $G(T)$, every exploit-phase estimate is confined to the compact interval $[r^*/2, \min((r^* + r_l)/2, 1/(N - 1))]$ (`compact_confinement_on_good` in `StoppingTimeBounds.lean`), where `optThreshFin` is uniformly bounded (`exists_optThreshFin_le_on_Icc` in `ThresholdMapRegularity.lean`) and takes values in a co-optimal pair $\{n_0, n_1\}$ on a closed ball around $r^*$ (`exists_closedBall_coOptimal_threshold` in `ExploitConcentration.lean`).
  - **Binomial and bounded-threshold renewal concentration**: `binomial_renewal_count_bound` and `bounded_threshold_renewal_tail_stoppingTime` (`ConcentrationBounds.lean`), together with `repaired_prop4_explore_renewal_tail` and `prop7_postExplore_renewal_tail` (`StoppingTimeBounds.lean`), establish $\mathbb{P}(\mathrm{renewalCount}(t) < K) \le 2 / T^2$ during threshold-$0$ exploration whenever $K(2/\rho) + (4/\rho^2)\log T + 1 \le t$, and the post-$T_1$ renewal tail $\le 2 / T^2$ whenever $K(M_{\mathrm{comp}} + 2/\rho) + (4/\rho^2)\log T + 1 \le t - L_1$.
  - **Bellman-greedy coupling**: `repairedLearningPolicy_regret_bound_of_lt_rLimit` (`RegretFiniteCase.lean`), `repairedLearningPolicy_regret_bound_of_rLimit_lt`, `repairedLearningPolicy_regret_bound`, and `repairedLearningPolicy_abs_regret_bound` (`RegretBound.lean`) establish $R_\pi(T) \le K \log T$ and $\lvert R_\pi(T) \rvert \le K \log T$ for all $T \ge 2$ and all $r^* \ne r_l$ (including tie points) by coupling `repairedLearningPolicy` with a Bellman-greedy policy over $\{n_0, n_1\}$ and telescoping the one-step average-cost Bellman equation directly, without assuming DTMC initialization at $a_0$ (`age_belief.tex:1214` fn. 3) or taking absolute deviations inside expectations (`age_belief.tex:1030`).

---

### 5. Step-Size Condition and Floor Stalling in Algorithm 1 (Section 3.3.2, Algorithm 1 & Remark 2)

- **Compiled source location**: `age_belief.tex`, Algorithm 1 (lines 869–891) and Remark 2 (lines 893–895).
- **Statement discrepancy**: Algorithm 1 updates $n_{t+1} = n_t + \lfloor \alpha (\lambda - \lambda(a_{n_t})) \rfloor$, and Remark 2 states that convergence is guaranteed whenever $\alpha < k / (\lambda(a_{n+k}) - \lambda(a_n))$, claiming specifically that $\alpha < 1 / ((1 - r)^2 - (p - r)^2)$ suffices. Even under this bound on $\alpha$, the product $\alpha (\lambda(a_1) - \lambda(a_0))$ can exceed $1$ (causing $n_t$ to overshoot $n^*$), while for small positive $\lambda - \lambda(a_n)$ or small $\alpha$, floor truncation $\lfloor \alpha (\lambda - \lambda(a_n)) \rfloor = 0$ stalls the iteration permanently at $n_t < n^*$.
- **Machine-checked counterexample** (`erratum5_remark2_counterexample` in `Papers/arxiv_2210_09681/ThresholdOptimality.lean`): At $N = 5$, $p = 3/25$, $r = 11/50$, and $\rho = 1/2$, Remark 2's threshold is $1 / ((1 - r)^2 - (p - r)^2) = 625/374$.
  1. For $\alpha = 3/2 < 625/374$, $1 < (3/2)(\lambda(a_1) - \lambda(a_0))$, and at $\lambda = 21/10$ (where $n^* = 1$ since $\lambda(a_1) = 45727/32025 < 21/10 \le 71260409/32291875 = \lambda(a_2)$), `paperThresholdStep` jumps from $0$ to $2 > n^*$.
  2. At $\lambda' = \lambda(a_0) + 1/10$, $\lfloor (3/2)(\lambda' - \lambda(a_0)) \rfloor = 0$ so `paperThresholdStep` stalls at $0$; similarly, for $\alpha' = 1/2 < 625/374$ and $\lambda'' = 3/2$ ($n^* = 1$), `paperThresholdStep` remains fixed at $0$ indefinitely.
- **Sharp repair**: `repairedThresholdStep` and `repairedThresholdAlg_terminates` (`Papers/arxiv_2210_09681/ThresholdOptimality.lean`) enforce a unit-progress floor $\max(1, \lfloor \alpha (\lambda - \lambda(a_n)) \rfloor)$ whenever $\lambda > \lambda(a_n)$, guaranteeing finite-time termination at the exact optimal threshold $n^*$ whenever $0 < \alpha$ and $\forall m,\, \alpha (\lambda(a_{m+1}) - \lambda(a_m)) < 1$ (preventing both stalling and overshoot).

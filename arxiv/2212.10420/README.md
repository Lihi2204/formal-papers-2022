# Settling the Reward Hypothesis (`arXiv:2212.10420v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Settling the Reward Hypothesis** by Michael Bowling, John D. Martin,
David Abel, and Will Dabney (`arXiv:2212.10420v2`).

## Source & Attribution

- **Title**: Settling the Reward Hypothesis
- **Authors**: Michael Bowling, John D. Martin, David Abel, Will Dabney
- **Copyright**: Copyright © 2022 Michael Bowling, John D. Martin, David Abel, Will Dabney
  (retained under the Creative Commons Attribution 4.0 International license)
- **Source**: https://arxiv.org/abs/2212.10420 (`arXiv:2212.10420v2`, submitted 2022-12-20;
  published in *Proceedings of the 40th International Conference on Machine Learning (ICML 2023)*,
  PMLR 202:2993–3009)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  canonical URL: https://creativecommons.org/licenses/by/4.0/ ; legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: The original paper is licensed under CC BY 4.0 without warranties
  of any kind, as described in Section 5 (Disclaimer of Warranties and Limitation of Liability) of
  the CC BY 4.0 legal code (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2212_10420/`,
  `Papers/arxiv_2212_10420.lean`, and `Papers/arxiv_2212_10420/README.md` (including
  `## Formalization Notes`) constitute an AI-generated formalization adapted from the source
  preprint `arXiv:2212.10420v2`, translating its mathematical definitions, axioms, assumptions,
  theorems, proofs, counterexamples, and algorithms into Lean 4. No endorsement by or affiliation
  with the original authors or copyright holders is implied.

---

## Mathematical Scope

This formalization covers all sections, appendices, figures, and algorithms of `arXiv:2212.10420v2`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), built on Mathlib's
canonical finitely supported probability simplex `Convexity.StdSimplex ℝ`, the shared preference
library `PaperLib.Order.Extension.PreferenceContour` (`Order.IsPreferenceRel`,
`Order.RepresentsPreference`), and the reusable convex-space von Neumann–Morgenstern expected
utility theorem promoted to `PaperLib.Optimization.GameTheory.VonNeumannMorgenstern`:

1. **Section 2 — The Reward Hypothesis**:
   Finitely supported probability distributions $\Delta(\mathcal{H})$ realized by Mathlib's
   `Convexity.StdSimplex ℝ` (`Papers.arxiv_2212_10420.FinDist`), general history-dependent
   stochastic environments and policies (`Papers.arxiv_2212_10420.Environment`,
   `Papers.arxiv_2212_10420.Policy`), the $n$-step induced history distribution $D^\pi_n$ and its
   product trajectory formula (`Papers.arxiv_2212_10420.inducedHistDist`,
   `Papers.arxiv_2212_10420.inducedHistDist_apply`), White's transition-dependent discounted
   return and $n$-step value $V^\pi_n$ (`Papers.arxiv_2212_10420.discountedReturn`,
   `Papers.arxiv_2212_10420.nStepValue`), and Assumptions 1–4
   (`Papers.arxiv_2212_10420.PolicyPrefGoal`, `Papers.arxiv_2212_10420.PolicyPrefReward`,
   `Papers.arxiv_2212_10420.RewardHypothesisHolds`).
2. **Section 3 & Appendix B — Rationality Axioms and the vNM Utility Theorem**:
   Axioms 1–4 (Completeness, Transitivity, Independence, Continuity), the finite-support von
   Neumann–Morgenstern Utility Theorem specialized from
   `PaperLib.Optimization.GameTheory.VonNeumannMorgenstern`
   (`Papers.arxiv_2212_10420.vnm_utility_theorem`,
   `Papers.arxiv_2212_10420.vnm_utility_theorem_expect`), uniqueness up to positive affine
   transformations (`Papers.arxiv_2212_10420.vnm_utility_unique_pos_affine`), strategic
   equivalence (Definition 1 and Lemma 9.1,
   `Papers.arxiv_2212_10420.strategicallyEquivalent_iff_exists_pos_affine`), and the
   history-dependent incremental reward telescoping identity and Section 3 corollary
   (`Papers.arxiv_2212_10420.sum_incrementalHistoryReward`,
   `Papers.arxiv_2212_10420.historyRewardHypothesis_of_isVNMPreference`).
3. **Section 4 & Appendix A — Temporal $\gamma$-Indifference and the Markov Reward Theorem**:
   Equal and $\alpha$-scaled preference-difference characterizations via convex mixtures, Axiom 5
   (`Papers.arxiv_2212_10420.IsTemporalGammaIndifferent`), Example 1 ($\gamma \equiv 1$), Theorem
   4.1 (`Papers.arxiv_2212_10420.markov_reward_theorem_for_gamma`,
   `Papers.arxiv_2212_10420.markov_reward_theorem`), uniqueness of the Markov reward up to a
   positive scale factor (`Papers.arxiv_2212_10420.markov_reward_unique_pos_scale`), uniqueness
   of the discount factor (`Papers.arxiv_2212_10420.markov_discount_unique_of_reward_ne_zero`),
   and the reward hypothesis corollary (`Papers.arxiv_2212_10420.rewardHypothesisHolds_of_axioms`).
4. **Section 5, Section 11 & Section 14 — Objective Goals, POMDP Designer Observations, and Constant Discounting**:
   Pre-discounted step rewards $r_i = (\prod_{j=1}^{i-1} \gamma(\bar{o}_j)) r(\bar{o}_i)$
   (`Papers.arxiv_2212_10420.prediscountedStepReward`,
   `Papers.arxiv_2212_10420.discountedReturn_eq_sum_prediscountedStepReward`), Assumptions 5–6,
   the literal strict-inequality counterexample
   (`Papers.arxiv_2212_10420.objective_strict_ineq_assumption_counterexample`) and repaired
   objective-goals reward hypothesis (`Papers.arxiv_2212_10420.objective_reward_hypothesis_of_axioms`),
   the POMDP designer state-action specialization $\bar{\mathcal{O}} = \mathcal{S} \times \mathcal{A}$
   (`Papers.arxiv_2212_10420.pomdp_objective_markov_reward`), and constant discounting
   (`Papers.arxiv_2212_10420.constant_discount_markov_reward`).
5. **Section 6.1 & Appendix B — Generalizing Shakerinava and Ravanbakhsh (2022)**:
   Axiom 6 (Memoryless, `Papers.arxiv_2212_10420.IsMemorylessPref`), Theorem 6.1 connecting the
   Memoryless axiom to Temporal $\gamma$-Indifference
   (`Papers.arxiv_2212_10420.memoryless_iff_temporalGammaIndifferent_pos` and the $\gamma(t) = 0$
   boundary counterexample `Papers.arxiv_2212_10420.memoryless_counterexample_gamma_eq_zero`),
   Axiom 7 (Additivity, `Papers.arxiv_2212_10420.IsAdditivePref`), Lemma 9.2
   (`Papers.arxiv_2212_10420.indiff_mix_prependTrans_swap`), and Theorem 6.2
   (`Papers.arxiv_2212_10420.additivity_iff_temporalGammaIndifferent_const_one`).
6. **Section 6.2 & Section 7.2 — Counterexamples and Challenges**:
   Abel et al.'s Steady State (Figure 1a, `Papers.arxiv_2212_10420.steadyState_inducedHistDist_eq`,
   `Papers.arxiv_2212_10420.steadyState_no_strict_policyPrefReward`) and Entailment (Figure 1b,
   explicit oscillating environment `Papers.arxiv_2212_10420.entailmentEnv`,
   `Papers.arxiv_2212_10420.entailmentEnv_opposing_policies_preferred`,
   `Papers.arxiv_2212_10420.not_isTemporalGammaIndifferent_of_pref_reversal`,
   `Papers.arxiv_2212_10420.entailment_two_prefix_no_temporal_gamma_indifferent`);
   Constrained MDP violations of Independence and Continuity (Figure 2,
   `Papers.arxiv_2212_10420.not_isIndependentPref_cmdpPref`,
   `Papers.arxiv_2212_10420.not_isContinuousPref_cmdpPref`); and variance-penalized risk-sensitive
   preferences (`Papers.arxiv_2212_10420.riskPref_not_isIndependentPref`,
   `Papers.arxiv_2212_10420.riskPref_not_isTemporalGammaIndifferent`,
   `Papers.arxiv_2212_10420.riskPref_two_step_opposite_beats_all_markov`,
   `Papers.arxiv_2212_10420.riskPref_two_step_opposite_action_optimal`).
7. **Section 10 & Section 11 (Appendices C and D) — Average Reward, Bias Optimality, and Constructive Algorithms**:
   Proposition 10.1 (`Papers.arxiv_2212_10420.exists_nStepValue_lt_of_hasAverageReward_lt`),
   Definition 2 (Bias Value, `Papers.arxiv_2212_10420.HasBiasValue`,
   `Papers.arxiv_2212_10420.HasBiasValue.hasAverageReward`), Proposition 10.2
   (`Papers.arxiv_2212_10420.exists_nStepValue_lt_of_hasBiasValue_lt`), and Algorithms 1–3
   (`PrefSort` via `List.mergeSort` plus the literal partition self-loop bug, `PrefScale` repaired
   interval bisection, and `Reward and Discount Design` exact and $\varepsilon$-approximate recovery
   in `Papers/arxiv_2212_10420/ConstructiveAlgorithm.lean`).
8. **Section 12 — Sequential Consistency (Axiom 8)**:
   Prefix-replacement operator $C[h \to A]$ (`Papers.arxiv_2212_10420.replacePrefix`), zero-mass
   literal counterexample
   (`Papers.arxiv_2212_10420.not_isSequentiallyConsistentPrefLiteral_of_strictPref`), guarded
   Axiom 8 (`Papers.arxiv_2212_10420.IsSequentiallyConsistentPref`), implication from Independence
   (`Papers.arxiv_2212_10420.isSequentiallyConsistentPref_of_isIndependentPref`), and Constrained
   MDP refutation (`Papers.arxiv_2212_10420.not_isSequentiallyConsistentPref_cmdpPref`).

---

## Section-to-Module Mapping

| Paper section / appendix | Lean module | Key declarations |
| :--- | :--- | :--- |
| General convex-space vNM utility theory (reusable library) | `PaperLib/Optimization/GameTheory/VonNeumannMorgenstern.lean` | `GameTheory.IsIndependentPref`, `GameTheory.IsContinuousPref`, `GameTheory.IsVNMPreference`, `GameTheory.StrategicallyEquivalent`, `GameTheory.strategicallyEquivalent_iff_exists_pos_affine`, `GameTheory.vnm_utility_theorem`, `GameTheory.vnm_utility_theorem_expect`, `GameTheory.vnm_utility_unique_pos_affine` |
| Section 2.1–2.2 (Goals as Preferences, Maximizing Cumulative Sums, Assumptions 1–4) | `Papers/arxiv_2212_10420/Foundations.lean` | `Papers.arxiv_2212_10420.FinDist`, `Papers.arxiv_2212_10420.Environment`, `Papers.arxiv_2212_10420.Policy`, `Papers.arxiv_2212_10420.inducedHistDist`, `Papers.arxiv_2212_10420.inducedHistDist_apply`, `Papers.arxiv_2212_10420.discountedReturn`, `Papers.arxiv_2212_10420.nStepValue`, `Papers.arxiv_2212_10420.PolicyPrefGoal`, `Papers.arxiv_2212_10420.PolicyPrefReward`, `Papers.arxiv_2212_10420.RewardHypothesisHolds` |
| Section 3 & Appendix B (Rationality Axioms 1–4, Theorem 3.1 vNM Utility Theorem, Lemma 9.1 Strategic Equivalence, History-Dependent Reward) | `Papers/arxiv_2212_10420/Foundations.lean`, `Papers/arxiv_2212_10420/VNMUtility.lean` | `Papers.arxiv_2212_10420.IsCompletePref`, `Papers.arxiv_2212_10420.IsTransitivePref`, `Papers.arxiv_2212_10420.IsIndependentPref`, `Papers.arxiv_2212_10420.IsContinuousPref`, `Papers.arxiv_2212_10420.IsVNMPreference`, `Papers.arxiv_2212_10420.IsMixtureAffine`, `Papers.arxiv_2212_10420.vnm_utility_theorem`, `Papers.arxiv_2212_10420.vnm_utility_theorem_expect`, `Papers.arxiv_2212_10420.vnm_utility_unique_pos_affine`, `Papers.arxiv_2212_10420.StrategicallyEquivalent`, `Papers.arxiv_2212_10420.strategicallyEquivalent_iff_exists_pos_affine`, `Papers.arxiv_2212_10420.sum_incrementalHistoryReward`, `Papers.arxiv_2212_10420.historyRewardHypothesis_of_isVNMPreference` |
| Section 4 & Appendix A (Axiom 5 Temporal $\gamma$-Indifference, Example 1, Theorem 4.1 Markov Reward Theorem) | `Papers/arxiv_2212_10420/Foundations.lean`, `Papers/arxiv_2212_10420/MarkovReward.lean` | `Papers.arxiv_2212_10420.IsTemporalGammaIndifferent`, `Papers.arxiv_2212_10420.sub_eq_sub_iff_indiff_half_mix`, `Papers.arxiv_2212_10420.sub_eq_mul_sub_iff_indiff_scaled_mix`, `Papers.arxiv_2212_10420.isTemporalGammaIndifferent_iff_sub_prependTrans`, `Papers.arxiv_2212_10420.markov_reward_theorem_for_gamma`, `Papers.arxiv_2212_10420.markov_reward_theorem`, `Papers.arxiv_2212_10420.markov_reward_unique_pos_scale`, `Papers.arxiv_2212_10420.markov_discount_unique_of_reward_ne_zero`, `Papers.arxiv_2212_10420.rewardHypothesisHolds_of_axioms` |
| Section 5, Section 11 & Section 14 (Objective Goals, Assumptions 5–6, POMDP Designer Observations, Constant Discounting) | `Papers/arxiv_2212_10420/Foundations.lean`, `Papers/arxiv_2212_10420/MarkovReward.lean` | `Papers.arxiv_2212_10420.prediscountedStepReward`, `Papers.arxiv_2212_10420.discountedReturn_eq_sum_prediscountedStepReward`, `Papers.arxiv_2212_10420.ObjectivePolicyPrefGoal`, `Papers.arxiv_2212_10420.ObjectivePolicyPrefReward`, `Papers.arxiv_2212_10420.ObjectivePolicyStrictPrefReward`, `Papers.arxiv_2212_10420.objective_strict_ineq_assumption_counterexample`, `Papers.arxiv_2212_10420.objective_reward_hypothesis_of_axioms`, `Papers.arxiv_2212_10420.pomdp_objective_markov_reward`, `Papers.arxiv_2212_10420.constant_discount_markov_reward` |
| Section 6.1 & Appendix B (Axiom 6 Memoryless, Theorem 6.1, Axiom 7 Additivity, Lemma 9.2, Theorem 6.2) | `Papers/arxiv_2212_10420/Shakerinava.lean` | `Papers.arxiv_2212_10420.IsMemorylessPref`, `Papers.arxiv_2212_10420.memoryless_counterexample_gamma_eq_zero`, `Papers.arxiv_2212_10420.memoryless_iff_temporalGammaIndifferent_pos`, `Papers.arxiv_2212_10420.IsAdditivePref`, `Papers.arxiv_2212_10420.indiff_mix_prependTrans_swap`, `Papers.arxiv_2212_10420.additivity_iff_temporalGammaIndifferent_const_one` |
| Section 6.2 & Section 7.2 (Steady State, Entailment, Constrained MDPs, Risk) | `Papers/arxiv_2212_10420/Counterexamples.lean` | `Papers.arxiv_2212_10420.steadyState_inducedHistDist_eq`, `Papers.arxiv_2212_10420.steadyState_no_strict_policyPrefReward`, `Papers.arxiv_2212_10420.entailmentEnv`, `Papers.arxiv_2212_10420.entailmentEnv_opposing_policies_preferred`, `Papers.arxiv_2212_10420.not_isTemporalGammaIndifferent_of_pref_reversal`, `Papers.arxiv_2212_10420.entailment_two_prefix_no_temporal_gamma_indifferent`, `Papers.arxiv_2212_10420.not_isIndependentPref_cmdpPref`, `Papers.arxiv_2212_10420.not_isContinuousPref_cmdpPref`, `Papers.arxiv_2212_10420.riskPref_not_isIndependentPref`, `Papers.arxiv_2212_10420.riskPref_not_isTemporalGammaIndifferent`, `Papers.arxiv_2212_10420.riskPref_two_step_opposite_beats_all_markov`, `Papers.arxiv_2212_10420.riskPref_two_step_opposite_action_optimal` |
| Section 10 / Appendix C (Propositions 10.1–10.2 Average Reward & Bias Optimality) | `Papers/arxiv_2212_10420/AverageReward.lean` | `Papers.arxiv_2212_10420.HasAverageReward`, `Papers.arxiv_2212_10420.exists_nStepValue_lt_of_hasAverageReward_lt`, `Papers.arxiv_2212_10420.HasBiasValue`, `Papers.arxiv_2212_10420.HasBiasValue.hasAverageReward`, `Papers.arxiv_2212_10420.exists_nStepValue_lt_of_hasBiasValue_lt` |
| Section 11 / Appendix D (Algorithms 1–3: `PrefSort`, `PrefScale`, `Reward and Discount Design`) | `Papers/arxiv_2212_10420/ConstructiveAlgorithm.lean` | `Papers.arxiv_2212_10420.prefSort`, `Papers.arxiv_2212_10420.prefSort_pairwise`, `Papers.arxiv_2212_10420.prefSort_literal_two_elem_self_loop`, `Papers.arxiv_2212_10420.prefScaleBisect`, `Papers.arxiv_2212_10420.abs_prefScaleBisect_sub_le`, `Papers.arxiv_2212_10420.abs_prefScaleBisect_sub_lt`, `Papers.arxiv_2212_10420.algUtility_eq_scaled_utility`, `Papers.arxiv_2212_10420.algReward_eq_scaled_reward`, `Papers.arxiv_2212_10420.algDiscount_eq_discount_of_ne_zero`, `Papers.arxiv_2212_10420.algDiscount_recovered_via_reference_outcome`, `Papers.arxiv_2212_10420.abs_algUtility_prefScaleBisect_sub_lt`, `Papers.arxiv_2212_10420.abs_algReward_prefScaleBisect_sub_lt` |
| Section 12 (Axiom 8 Sequential Consistency) | `Papers/arxiv_2212_10420/SequentialConsistency.lean` | `Papers.arxiv_2212_10420.prefixMass`, `Papers.arxiv_2212_10420.replacePrefix`, `Papers.arxiv_2212_10420.IsSequentiallyConsistentPref`, `Papers.arxiv_2212_10420.not_isSequentiallyConsistentPrefLiteral_of_strictPref`, `Papers.arxiv_2212_10420.isSequentiallyConsistentPref_of_isIndependentPref`, `Papers.arxiv_2212_10420.not_isSequentiallyConsistentPref_cmdpPref` |

---

## Formalization Notes

The following items record statement nuances in `arXiv:2212.10420v2` (`icml_paper.tex` and
`algorithms/*.tex`) where the literal compiled formulation requires a boundary condition or minor
correction to match the proof and intended claim. In each case, the Lean 4 formalization proves
both a standard-Lean-axioms counterexample to the literal formulation on genuine probability
distributions (`Papers.arxiv_2212_10420.FinDist = Convexity.StdSimplex ℝ`) satisfying all
standing hypotheses and the corresponding sharp repaired theorem (with all downstream results
proved).

1. **Section 5, Assumption 6 (`icml_paper.tex:430-433`, `icml_paper.tex:440`, `arXiv:2212.10420v2`) — Strict `>` vs. Weak `≥` in Objective Policy Preference**:
   Line 432 defines the weak objective-reward policy preference $\pi_1 \succsim_r \pi_2$ by
   requiring $\exists N$ such that $V^{\pi_1}_n > V^{\pi_2}_n$ for all $n \ge N$, and line 440
   asserts $\pi_1 \succsim_g \pi_2 \iff \pi_1 \succsim_r \pi_2$. Because strict inequality is
   irreflexive while Completeness (Axiom 1) makes $\pi \succsim_g \pi$ hold for every policy $\pi$,
   the literal strict inequality cannot coincide with weak goal preference whenever the policy
   space is nonempty (`Papers.arxiv_2212_10420.not_objectivePolicyStrictPrefReward_self`,
   `Papers.arxiv_2212_10420.objectivePolicyPrefGoal_self`,
   `Papers.arxiv_2212_10420.objective_strict_ineq_assumption_counterexample`). Replacing `>` with
   `≥` (matching Assumption 3 at `icml_paper.tex:164`) restores the weak equivalence, while `>`
   matches eventual strict goal preference
   (`Papers.arxiv_2212_10420.objective_reward_hypothesis_of_axioms`).

2. **Section 6.1, Theorem 6.1 (`icml_paper.tex:503-505` vs. Appendix B `icml_paper.tex:786,820`, `arXiv:2212.10420v2`) — Strict Positivity $\gamma(t) > 0$ vs. $\gamma(t) \in \mathbb{R}_{\ge 0}$**:
   Theorem 6.1 states equivalence between Axioms 1–5 with $\gamma(t) \in \mathbb{R}_{\ge 0}$ and
   Axioms 1–4 plus the Memoryless axiom (Axiom 6). Appendix B (`icml_paper.tex:786`) explicitly
   assumes $\gamma(t) > 0$, and the converse (`icml_paper.tex:820`) invokes Lemma 9.1, yielding a
   strictly positive scale factor $\gamma(t) > 0$. When $\gamma(t) = 0$ at some transition $t$,
   Temporal $\gamma$-Indifference forces $t \cdot A \sim t \cdot B$ for all $A, B$, violating
   Memoryless on any non-trivial preference relation
   (`Papers.arxiv_2212_10420.memoryless_counterexample_gamma_eq_zero`,
   `Papers.arxiv_2212_10420.not_isMemorylessPref_zeroDiscountPref`). Requiring $\gamma(t) > 0$
   for all $t$ yields the exact equivalence
   (`Papers.arxiv_2212_10420.memoryless_iff_temporalGammaIndifferent_pos`).

3. **Section 6.2, Entailment Remark (`icml_paper.tex:587-589`, Figure 1b `figures/soap_inexpress.pdf`, `arXiv:2212.10420v2`) — Single-Prefix Pair vs. Two-Prefix Opposing Actions**:
   Line 588 considers $A = (s_2, a_2)$, $B = (s_2, a_1)$, and a single transition $t = (s_1, a_1)$
   and notes that no $\gamma(t)$ satisfies Axiom 5 when $A \succsim B$. For a single pair and
   single transition with equal positive utility gaps
   $u(t \cdot A) - u(t \cdot B) = u(A) - u(B) > 0$, $\gamma(t) = 1$ satisfies the Axiom 5
   indifference (`Papers.arxiv_2212_10420.entailment_single_prefix_gamma_one_indiff`). Axiom 5 is
   refuted whenever a single transition reverses preference ($B \succsim A$ while
   $t \cdot A \succ t \cdot B$) or whenever entailment requires opposing actions after both
   first-step transitions $t_1 = (s_1, a_1)$ and $t_2 = (s_1, a_2)$ simultaneously
   (`Papers.arxiv_2212_10420.not_isTemporalGammaIndifferent_of_pref_reversal`,
   `Papers.arxiv_2212_10420.entailment_two_prefix_no_temporal_gamma_indifferent`,
   `Papers.arxiv_2212_10420.not_isTemporalGammaIndifferent_entailmentPref`,
   `Papers.arxiv_2212_10420.entailmentEnv_opposing_policies_preferred`).

4. **Section 7.2, Constrained MDP Continuity Example (`icml_paper.tex:675-680`, Figure 2 `figures/cmdp.pdf`, `arXiv:2212.10420v2`) — Choice of Infeasible Distribution $C$**:
   Line 676 chooses $A = \frac{1}{2} RL + \frac{1}{2} RR$, $B = \frac{1}{2} LR + \frac{1}{2} RR$,
   and $C = RR$ while describing $C$ as infeasible. In Figure 2 (`figures/cmdp.pdf`), $RR$ has
   $r_1(RR) = 0$ and $r_2(RR) = 1 \ge 0$, so $C = RR$ is feasible and indifferent to $B$
   (`Papers.arxiv_2212_10420.cmdp_continuity_literal_C_RR_is_feasible`). Replacing $C = RR$ by
   an infeasible history such as $C = LL$ ($r_2(LL) = -1 < 0$) yields $A \succ B \succ C$ with no
   break-even mixture weight $p \in [0, 1]$
   (`Papers.arxiv_2212_10420.cmdp_continuity_repaired_infeasible_C`,
   `Papers.arxiv_2212_10420.not_isContinuousPref_cmdpPref`).

5. **Section 11, Algorithms 1–3 (`icml_paper.tex:1048-1072`, `algorithms/prefsort.tex:17-27`, `algorithms/prefscale.tex:14-27`, `algorithms/alg_prefs_to_reward.tex:24-27`, `arXiv:2212.10420v2`) — `PrefSort` Pivot Partition, `PrefScale` Update Rule, and Zero-Reward Discount Ratio**:
   - In `algorithms/prefsort.tex:17-26`, although the prose (`icml_paper.tex:1050,1061`) specifies
     MergeSort, the pseudocode partitions around $t_{\lfloor n/2 \rfloor}$ without excluding the
     pivot before recursing on $\mathcal{K}$, causing a self-loop on 2-element inputs
     (`Papers.arxiv_2212_10420.prefSort_literal_two_elem_self_loop`,
     `Papers.arxiv_2212_10420.prefSort_literal_zero_based_two_elem_self_loop`). Using
     `List.mergeSort` recovers the intended $O(n \log n)$ ascending sort
     (`Papers.arxiv_2212_10420.prefSort_perm`, `Papers.arxiv_2212_10420.prefSort_pairwise`).
   - In `algorithms/prefscale.tex:15-19`, initializing $p_i^0 = 1$ and updating
     $p_i^k \gets 3 p_i^{k-1} / 2$ yields $p_i^1 = 3/2 > 1$ whenever $t_i \succ t_1$
     (`Papers.arxiv_2212_10420.prefScale_literal_first_step_gt_one`). Standard interval bisection
     on $[0, 1]$ stays in $[0, 1]$ and converges within tolerance $\varepsilon \in (0, 1]$
     (`Papers.arxiv_2212_10420.prefScaleBisectInterval_bounds`,
     `Papers.arxiv_2212_10420.abs_prefScaleBisect_sub_le`,
     `Papers.arxiv_2212_10420.abs_prefScaleBisect_sub_lt`).
   - In `algorithms/alg_prefs_to_reward.tex:26`, $\gamma(t_i) = u(t_i \cdot t_i) / u(t_i) - 1$
     recovers $\gamma(t_i)$ whenever $r(t_i) \ne 0$
     (`Papers.arxiv_2212_10420.algDiscount_eq_discount_of_ne_zero`), whereas $r(t_i) = 0$ gives
     $u(t_i) = u(t_i \cdot t_i) = 0$
     (`Papers.arxiv_2212_10420.algDiscount_div_zero_of_reward_eq_zero`). Evaluating
     $(u(t_i \cdot h^*) - u(t_i)) / u(h^*)$ against any reference history $h^*$ with
     $u(h^*) \ne 0$ recovers $\gamma(t_i)$ for all transitions
     (`Papers.arxiv_2212_10420.algDiscount_recovered_via_reference_outcome`).

6. **Section 12, Axiom 8 (`icml_paper.tex:1087-1101`, `arXiv:2212.10420v2`) — Positive Prefix Mass in Sequential Consistency**:
   When $C$ assigns zero probability mass to histories having prefix $h$
   ($\mathrm{prefixMass}(C, h) = 0$), prefix replacement leaves $C$ unchanged
   ($C[h \to A] = C = C[h \to B]$), refuting the unguarded equivalence whenever
   $h \cdot A \succ h \cdot B$
   (`Papers.arxiv_2212_10420.not_isSequentiallyConsistentPrefLiteral_of_strictPref`). Guarding
   Axiom 8 by $0 < \mathrm{prefixMass}(C, h)$ (as indicated in Footnote 5, `icml_paper.tex:1100`)
   makes Sequential Consistency follow from Independence
   (`Papers.arxiv_2212_10420.isSequentiallyConsistentPref_of_isIndependentPref`) while still
   being refuted by Constrained MDPs
   (`Papers.arxiv_2212_10420.not_isSequentiallyConsistentPref_cmdpPref`).

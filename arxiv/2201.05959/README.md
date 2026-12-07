# Master Equation for Discrete-Time Stackelberg Mean-Field Games with a Single Leader

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Deepanshu Vasal and Randall Berry, *"Master Equation for Discrete-Time
Stackelberg Mean Field Games with single leader"*, `arXiv:2201.05959v1`
(https://arxiv.org/abs/2201.05959).

## Source & Attribution

- **Title**: *Master Equation for Discrete-Time Stackelberg Mean Field Games with single leader*
- **Author(s)**: Deepanshu Vasal, Randall Berry
- **Copyright**: Copyright © 2022 Deepanshu Vasal, Randall Berry (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.05959 (`arXiv:2201.05959v1`); arXiv eess.SY (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

1. **Multi-stage commitment vs. stagewise feedback Stackelberg recursion (Sections III-A, IV-A, V,
   and Appendix D, `Main2.tex` lines 340–363, 427–431, 465–487, 504–560, 1427–1480,
   `arXiv:2201.05959v1`)**:
   - In Definition 1 (`Main2.tex` lines 353–363), the leader's optimality condition
     $\tilde{\sigma}^l \in BR^l(z)$ compares $(\tilde{\sigma}^l, \tilde{\sigma}^f)$ against
     arbitrary multi-period leader strategies $\sigma^l = (\sigma_t^l)_{t \in [T]}$ paired with
     multi-period follower best responses $\hat{\sigma}^f \in BR^f(z, \sigma^l)$ that anticipate
     the entire future leader strategy $\sigma_{t+1:T}^l$ (`IsCommitmentSMFE`). By contrast, the
     backward-recursion fixed-point equation (`Main2.tex` lines 427–431) and the inductive step in
     Appendix D (`Main2.tex` lines 1462–1478) evaluate a unilateral stage-$t$ prescription
     $\gamma_t^l$ against stage-$t$ follower best responses
     $\hat{\gamma}_t^f \in \bar{BR}_t^f(\pi_t, z_t, \gamma_t^l)$ computed under the *equilibrium*
     continuation value $V_{t+1}^f$ (holding future leader play at $\tilde{\sigma}_{t+1:T}^l$, as
     explicitly written in `Main2.tex` line 1478). When $T \ge 2$, a multi-period leader commitment
     $\sigma_{t+1:T}^l$ can alter followers' continuation incentives at stage $t + 1$ and induce a
     stage-$t$ follower action outside $\bar{BR}_t^f(\pi_t, z_t, \gamma_t^l)$, strictly improving the
     leader's cumulative payoff relative to every solution of the backward-forward recursion.
   - **Formalized counterexample**: `Papers.arxiv_2201_05959.counterexampleGame`
     (`Papers/arxiv_2201_05959/Counterexample.lean`) is a two-stage (`T = 2`) game on `Fin 2` with
     discount $\delta = 4 / 5 \in (0, 1)$ satisfying all standing model assumptions. Every solution
     $\theta$ of `IsBackwardEquilibriumGeneratingFn` yields leader stage-$0$ reward-to-go $0$
     (`Papers.arxiv_2201_05959.leaderRewardToGo_zero_eq_zero_of_isBackwardEquilibriumGeneratingFn`),
     whereas two-stage commitment (`committedLeaderStrategy`, `committedFollowerStrategy`) achieves
     leader reward-to-go $36 / 5 > 0$ (`Papers.arxiv_2201_05959.leaderRewardToGo_committedStrategy_zero`).
     `Papers.arxiv_2201_05959.not_isCommitmentSMFE_of_isBackwardEquilibriumGeneratingFn_counterexampleGame`
     and `Papers.arxiv_2201_05959.exists_counterexample_commitmentSMFE_backwardRecursion` prove
     under standard Lean axioms that no backward-forward solution on `counterexampleGame` satisfies
     `IsCommitmentSMFE`, while `counterexamplePolicy` satisfies `IsBackwardEquilibriumGeneratingFn`,
     `IsFeedbackSMFE`, and `IsHistoryFeedbackSMFE`. A separate non-degenerate two-stage witness
     `Papers.arxiv_2201_05959.witnessGame` (`exists_nondegenerate_privateState_smfe`) jointly
     inhabits all four equilibrium predicates.
   - **Sharp formalization of Theorems 1–2 and Section V**: We formalize full multi-period
     commitment (`IsCommitmentSMFE`), subgame-consistent commitment (`IsSubgameCommitmentSMFE`),
     Markovian stagewise feedback equilibrium (`IsFeedbackSMFE`), and history-level stagewise
     feedback equilibrium (`IsHistoryFeedbackSMFE`, matching Footnote 1 on `Main2.tex` line 303).
     For arbitrary finite horizon $T$, backward-forward recursion is both sufficient and necessary
     for `IsFeedbackSMFE` and `IsHistoryFeedbackSMFE`
     (`isFeedbackSMFE_of_backwardForwardRecursion`,
     `isHistoryFeedbackSMFE_of_backwardForwardRecursion`,
     `isHistoryFeedbackSMFE_iff_isFeedbackSMFE`,
     `isFeedbackSMFE_iff_isBackwardEquilibriumGeneratingFn`,
     `isHistoryFeedbackSMFE_iff_isBackwardEquilibriumGeneratingFn`,
     `exists_equilibriumGeneratingFn_of_isFeedbackSMFE`,
     `exists_equilibriumGeneratingFn_of_isHistoryFeedbackSMFE`) and necessary for
     `IsSubgameCommitmentSMFE` (`exists_equilibriumGeneratingFn_of_isSubgameCommitmentSMFE`), with
     parallel state-free characterizations in `NoLeaderState.lean`. When $T \le 1$, all commitment
     and feedback equilibrium notions coincide (`isCommitmentSMFE_iff_isFeedbackSMFE_of_le_one`,
     `isSubgameCommitmentSMFE_iff_isFeedbackSMFE_of_le_one`,
     `isStateFreeCommitmentSMFE_iff_isStateFreeFeedbackSMFE_of_le_one`), so backward-forward
     recursion is both sufficient and necessary for `IsCommitmentSMFE`
     (`isCommitmentSMFE_of_backwardForwardRecursion_of_le_one`,
     `exists_equilibriumGeneratingFn_of_isCommitmentSMFE_of_le_one`,
     `isStateFreeCommitmentSMFE_of_backwardForwardRecursion_of_le_one`,
     `exists_stateFreeEquilibriumGeneratingFn_of_isStateFreeCommitmentSMFE_of_le_one`).

2. **Follower transition kernel conditioning (Section II eq. (1) vs. Section III-A, Claim 1, and
   Lemma 4, `Main2.tex` lines 283, 338, 378, 523, 1055–1093, 1329–1368, `arXiv:2201.05959v1`)**:
   - Section II eq. (1) (`Main2.tex` line 283) writes $x_{t-1}^l$ inside the follower transition
     kernel $Q(x_t^{f,i} \mid z_{t-1}, a_{t-1}, x_{t-1}^l, x_{t-1}^f)$, whereas the mean-field law
     $\Lambda$ (line 338), the common-agent update $\phi$ (line 378), Section V (line 523), the
     factorization in Claim 1 (lines 1071–1085), and Lemma 4 (lines 1357–1368) omit $x_{t-1}^l$
     from $Q^f$. If $Q^f$ depends directly on the leader's unobserved private state $x_{t-1}^l$,
     conditional independence of leader and follower state histories given common observations
     fails.
   - **Formalized counterexample & sharp formalization**: Section II eq. (1) is formalized directly
     on `GeneralFollowerKernel` (`finitePopTransitionDist` and its finite-$N$ marginals in
     `Model.lean`), and `Papers.arxiv_2201_05959.not_condIndep_of_leaderStateDependent_followerKernel`
     (`Counterexample.lean`) proves on `Fin 2` under standard Lean axioms that direct
     $x_{t-1}^l$-dependence breaks conditional independence. `StackelbergMFG` uses `FollowerKernel`
     (matching Section III-A through Appendix F), under which Claim 1
     (`toReal_condJointHistoryDist_eq_mul`) and Lemma 4 (`posterior_leader_state_eq_beliefUpdate`,
     `followerRewardToGo_step_conditioning`, `followerRewardToGo_succ_decomposition`) hold
     unconditionally.

3. **Discount factor bounds (Section II, `Main2.tex` line 295)**:
   - `Main2.tex` line 295 states that players discount rewards by a discount factor $\delta \le 1$.
     Following the standard dynamic-programming convention that a discount factor lies in $[0, 1]$,
     both `StackelbergMFG` (`Model.lean`) and `StateFreeStackelbergMFG` (`NoLeaderState.lean`)
     record `0 ≤ discount` (`discount_nonneg`) alongside `discount ≤ 1` (`discount_le_one`).
     Nonnegativity $0 \le \delta$ is required for Bellman-operator monotonicity
     (`stageFollowerBellmanObj_mono`, `stageLeaderBellmanObj_mono`) and Theorem 1 when $T \ge 2$.

4. **Bayes belief update conditioning and Lemma 1 (Section I-A & Section III-B, `Main2.tex` lines
   274, 383–396)**:
   - Under the standing *a.s.* convention (`Main2.tex` line 274), the Bayes quotient in Lemma 1
     (`Main2.tex` lines 392–393) requires positive-probability conditioning events (`phiVal ≠ 0` and
     `0 < leaderActionProb π γl al` in `beliefUpdate_cancel_phi` and
     `exists_beliefUpdate_independent_of_theta`, `CommonAgent.lean`). On zero-probability off-path
     leader actions (`leaderActionProb π γl al = 0`), `beliefUpdate` totalizes via the prior-weighted
     transition pushforward `beliefPriorPush`.
   - In addition, the Lemma 1 statement (`Main2.tex` line 386) specifies
     $F(\pi_t, z_t, \gamma_t^l, a_t^l)$ conditioned on the observed leader action $a_t^l$ (used
     throughout Section IV and Appendices B–F), whereas the displayed proof quotient (`Main2.tex`
     lines 392–393) sums over $a_t^l$; both `beliefUpdate` and `marginalizedBeliefUpdate` are
     formalized in `CommonAgent.lean`.

5. **Numerical examples and illustrative plots (Section VI, `Main2.tex` lines 875–1006)**:
   - Section VI-A poses an infinite-horizon game with continuous leader action $c_t^l \in [0, C]$
     (`Main2.tex` lines 892–899), whereas Sections II–V develop the finite-horizon finite-action
     model (`StateFreeStackelbergMFG`, whose `leaderReward` takes `(t, z, al)` rather than
     $\gamma_t^f$). In `Examples.lean`, all analytical transition kernels, mean-field update laws,
     general stage payoffs (`infectionLeaderStageReward`, `techLeaderReward`), healthy-state
     stationarity and geometric convergence ($z_t(0) \to 1$, $z_t(1) \to 0$ for $q < 1$ as
     $t \to \infty$, clarifying `Main2.tex` line 900's phrasing "stationary mean-field value of 1
     i.e. all agents get healthy"), preference-stickiness inequalities, and network-externality
     monotonicity are formalized in full generality for arbitrary leader action space `Al`, paired
     with explicit finite-action two-stage (`T = 2`, `Al = Fin 2`) SMFE witnesses for both the
     infection spread game (`infectionExampleGame`, `infectionExamplePolicy`,
     `exists_nondegenerate_stateFree_infection_smfe`) and the technology adoption game
     (`techAdoptionExampleGame`, `techAdoptionExamplePolicy`,
     `exists_nondegenerate_stateFree_techAdoption_smfe`).
   - In Section VI-B (`Main2.tex` line 963), the profit expression writes $z_t(0)$ for the
     population mass at preference $-1$, which corresponds to `(z 0).toReal` under `techSign`
     (`0 ↦ -1`, `1 ↦ +1`). The numerical root-finding simulation plots in Figures 1–9 (`1_*.eps`,
     `b_*.eps`) are illustrative numerical outputs and are not formalized.

## Section-to-Module Mapping

| Paper section (`Main2.tex`) | Module | Principal declarations |
| :--- | :--- | :--- |
| Section I-A & Section II (`Main2.tex` lines 271–296, eqs. (1)–(2)) | `Papers/arxiv_2201_05959/Model.lean` | `mkPMF`, `pmfExpect`, `empiricalDist`, `iidProdDist`, `expect_empiricalDist_eq`, `variance_empiricalDist_eq`, `tendsto_variance_empiricalDist_zero`, `finitePopTransitionDist`, `StackelbergMFG` |
| Section III-B & Appendix A (`Main2.tex` lines 370–396, 1055–1093; Lemma 1, Claim 1) | `Papers/arxiv_2201_05959/CommonAgent.lean` | `equivCommonAgentLeader`, `equivCommonAgentFollower`, `meanFieldUpdate`, `beliefUpdate`, `marginalizedBeliefUpdate`, `beliefUpdate_cancel_phi`, `exists_beliefUpdate_independent_of_theta`, `condJointHistoryDist`, `toReal_condJointHistoryDist_eq_mul` |
| Section IV-A (`Main2.tex` lines 404–447, 499–502) | `Papers/arxiv_2201_05959/BackwardRecursion.lean` | `stageFollowerBellmanObj`, `IsStageFollowerBR`, `stageLeaderBellmanObj`, `IsStageStackelbergFixedPoint`, `backwardFollowerValue`, `backwardLeaderValue`, `IsBackwardEquilibriumGeneratingFn`, `socialWelfareLeaderReward` |
| Section III-A (`Main2.tex` lines 301–364, Definition 1) & Section IV-A forward pass (`Main2.tex` lines 450–462) | `Papers/arxiv_2201_05959/Equilibrium.lean` | `forwardLeaderStrategy`, `forwardFollowerStrategy`, `forwardBeliefTraj`, `forwardMeanFieldTraj`, `followerRewardToGo`, `followerHistoryRewardToGo`, `leaderRewardToGo`, `leaderHistoryRewardToGo`, `IsFollowerBestResponse`, `IsHistoryFollowerBestResponse`, `IsCommitmentSMFE`, `IsSubgameCommitmentSMFE`, `IsFeedbackSMFE`, `IsHistoryFeedbackSMFE` |
| Section IV-A Theorems 1–2 (`Main2.tex` lines 465–497) & Appendices B–F (Lemmas 2–6, lines 1095–1796) | `Papers/arxiv_2201_05959/MasterEquation.lean` | `posterior_leader_state_eq_beliefUpdate`, `followerRewardToGo_succ_decomposition`, `isHistoryFollowerBestResponse_of_backwardRecursion`, `isFeedbackSMFE_of_backwardForwardRecursion`, `isHistoryFeedbackSMFE_of_backwardForwardRecursion`, `isHistoryFeedbackSMFE_iff_isFeedbackSMFE`, `isCommitmentSMFE_of_backwardForwardRecursion_of_le_one`, `exists_equilibriumGeneratingFn_of_isFeedbackSMFE`, `isFeedbackSMFE_iff_isBackwardEquilibriumGeneratingFn`, `exists_equilibriumGeneratingFn_of_isSubgameCommitmentSMFE` |
| Section V (`Main2.tex` lines 504–560) | `Papers/arxiv_2201_05959/NoLeaderState.lean` | `StateFreeStackelbergMFG`, `stateFreeMeanFieldUpdate`, `IsStateFreeEquilibriumGeneratingFn`, `IsStateFreeCommitmentSMFE`, `IsStateFreeFeedbackSMFE`, `isStateFreeFeedbackSMFE_of_backwardForwardRecursion`, `isStateFreeFeedbackSMFE_iff_isStateFreeEquilibriumGeneratingFn`, `isStateFreeCommitmentSMFE_iff_isStateFreeFeedbackSMFE_of_le_one`, `exists_stateFreeEquilibriumGeneratingFn_of_isStateFreeSubgameCommitmentSMFE` |
| Non-vacuity witness & counterexamples (`## Formalization Notes`) | `Papers/arxiv_2201_05959/Counterexample.lean` | `witnessGame`, `exists_nondegenerate_privateState_smfe`, `counterexampleGame`, `not_isCommitmentSMFE_of_isBackwardEquilibriumGeneratingFn_counterexampleGame`, `exists_counterexample_commitmentSMFE_backwardRecursion`, `not_condIndep_of_leaderStateDependent_followerKernel` |
| Section V `Unit` bridges & Section VI numerical examples (`Main2.tex` lines 875–1006) | `Papers/arxiv_2201_05959/Examples.lean` | `isBackwardEquilibriumGeneratingFn_toStackelbergMFG_iff`, `isHistoryFollowerBestResponse_toStackelbergMFG`, `infectionKernel`, `stateFreeMeanFieldUpdate_infectionKernel_pure_zero`, `tendsto_healthy_mass_infectionMeanFieldIter_one`, `infectionExampleGame`, `exists_nondegenerate_stateFree_infection_smfe`, `techAdoptionKernel`, `toReal_techAdoptionKernel_stickiness`, `toReal_stateFreeMeanFieldUpdate_techAdoptionKernel_one`, `techAdoptionExampleGame`, `exists_nondegenerate_stateFree_techAdoption_smfe` |

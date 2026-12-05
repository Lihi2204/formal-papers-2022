# Global Convergence of Localized Policy Iteration in Networked Multi-Agent Reinforcement Learning (`arXiv:2211.17116v1`)

## Source & Attribution

- **Title**: *Global Convergence of Localized Policy Iteration in Networked Multi-Agent Reinforcement Learning*
- **Author(s)**: Yizhou Zhang, Guannan Qu, Pan Xu, Yiheng Lin, Zaiwei Chen, Adam Wierman
- **Copyright**: Copyright © 2022 Yizhou Zhang, Guannan Qu, Pan Xu, Yiheng Lin, Zaiwei Chen, Adam Wierman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.17116 (`arXiv:2211.17116v1`); arXiv cs.LG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

This repository entry formalizes `0-main.tex` (`arXiv:2211.17116v1`)
in Lean 4 (`v4.36.0`) strictly inside `namespace Papers.arxiv_2211_17116`, **under standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms or external
axiomatized pillars.

* **Scope**: Every compiled mathematical definition, assumption, algorithm, lemma, proposition,
  theorem, and corollary in `0-main.tex` (Sections 2–4, Section 6, and Appendices A–E) is formalized
  on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (finite `SimpleGraph` metrics,
  `SimpleGraph.closedNeighborSet`, `PMF`, `InformationTheory.pmfTVDist`, `IsProbDist`,
  `pmfShannonEntropyReal`, `MarkovDecisionProcess`, `Matrix.IsIrreducible` / `IsAperiodic` /
  `IsPrimitive`, `IsDoeblinMinorized`, `markovChainLaw`, and `azuma_hoeffding_abs_ge_le`). The
  empirical simulation setup and training-curve figures in Section 5 (,
  `fig:comparison_differ_tau`, `fig:comparison_differ_networksize`) are experimental evaluations
  outside the scope of mathematical formalization.
* **Statement discrepancies & repairs**: Ten statement and proof discrepancies (grouped across five
  areas: the omitted $\bar{r}I$ term in $Z^{\mathbf{V}^\zeta}$, missing column-sum condition on
  $C$, equality $\mu = 0$ at the temperature threshold, concave $(a+b)^\mu$ step for $0 < \mu < 1$,
  entrywise cancellation and missing factor $4$ in `lem:H_tilde_q_i`, effective-reward time index
  in `alg:beta-hop-TD-0`, omitted $\beta$-hop policy locality in `thm:beta-hop-policy-evaluation`,
  omitted factor $n$ in `\eqref{eq:T_eval}`, and $\Theta(\cdot)$ vs. upper bound $O(\cdot)$ in
  `cor:convergence_with_localized_td`) are formalized in their mathematically sound repaired forms,
  and each original discrepancy is verified via a compiling counterexample on genuine `NetworkMDP`,
  `SimpleGraph`, and `PMF` carriers in [Formalization Notes](#formalization-notes).
* **Joint hypothesis satisfiability**: [`PathGraphExample.lean`](Papers/arxiv_2211_17116/PathGraphExample.lean) exhibits a
  concrete non-degenerate 3-agent path-graph MDP (`pathGraphMDP` on `0 — 1 — 2`) jointly
  instantiating all hypotheses and main theorems at $\tau = 4000$.

---

## Module Map

* **Umbrella**: [`Papers/arxiv_2211_17116.lean`](Papers/arxiv_2211_17116/) — exports all modules below.
* **Model & Value Functions**: [`Model.lean`](Papers/arxiv_2211_17116/Model.lean) — networked MARL `NetworkMDP`, factorized
  transitions, stage rewards, `valueFn`, `localValueFn`, `qFn`, `localQFn`, `objective`, series
  representations.
* **Soft Bellman Operator**: [`Bellman.lean`](Papers/arxiv_2211_17116/Bellman.lean) — entropy-regularized `softBellman`,
  $\gamma$-contraction, unique fixed point `optValue`, `exists_optPolicy`.
* **TV Regularity & Entropy**: [`TVRegularity.lean`](Papers/arxiv_2211_17116/TVRegularity.lean) — `pmfTvDist` (aliasing
  `InformationTheory.pmfTVDist`), `IsSigmaRegular`, `entropy_lipschitz`, product-distribution bound `pmfTvDist_prodPMF_expect_le`.
* **Spatial Decay & Extensions**: [`SpatialDecay.lean`](Papers/arxiv_2211_17116/SpatialDecay.lean) — `IsDecayMatrix`, algebra of decaying matrices,
  `hopNhd`, `maxNhdSize`, `extendSub`.
* **Interaction Matrices & Truncation**: [`InteractionMatrices.lean`](Papers/arxiv_2211_17116/InteractionMatrices.lean) —
  `policyInterMat`, `IsPolicyDecay`, `DeltaDecayPolicy`,
  `IsKappaHopPolicy`, `qInterMat`, `IsQDecay`,
  `truncatedQ_error`, `NetworkMDP.transTVMat`, `abs_expect_markovChain_sub_le` / `pmfTvDist_markovChain_map_le`, `inducedTransInterMat_le`.
* **Policy-to-Q Decay**: [`PolicyToQDecay.lean`](Papers/arxiv_2211_17116/PolicyToQDecay.lean) — `nuPrimeRep`,
  `NetworkMDP.qInterMat_localQFn_le_tsum`, and `NetworkMDP.isQDecay_localQFn`
  (repaired ).
* **Second-Order Interaction & TV Performance Difference**: [`PerformanceDiff.lean`](Papers/arxiv_2211_17116/PerformanceDiff.lean)
  — `qSecondInterMat`, `isDecayMatrix_qSecondInterMat` /
  `isDecayMatrix_qSecondInterMat_of_one_le`,
  `NetworkMDP.norm_valueFn_sub_le_of_tv`.
* **Multiplicative Weights**: [`MultiplicativeWeights.lean`](Papers/arxiv_2211_17116/MultiplicativeWeights.lean) —
  log-ratio TV bound, `mwStep` / `mwIter`, `tendsto_mwIter_one_div`, `cor_q_policy_pi_p_decay`, `lem_q_policy`.
* **Prototype Convergence & Near-Optimality**: [`PrototypeOptimality.lean`](Papers/arxiv_2211_17116/PrototypeOptimality.lean)
  — `prototypeStep` / `prototypeIter`,
  `NetworkMDP.thm_convergence_prototype*`,
  `exists_optPolicy_mem_deltaDecayPolicy`, `truncatedPolicy`, `NetworkMDP.thm_subopt_dist_policy*`.
* **Sufficient Exploration & Geometric Mixing**: [`ExplorationMixing.lean`](Papers/arxiv_2211_17116/ExplorationMixing.lean) —
  `PiDelta`, `HasExplorativeBasePolicy`, perturbation lemmas, `isPrimitive_inducedTransMat_of_mem_piDelta`,
  `inducedStationaryDist_pos_uniform`, `inducedTransMat_geometric_mixing`, `xiMix`, `stateAction_geometric_mixing`.
* **Delayed-Mixing Azuma–Hoeffding**: [`MarkovChainAzuma.lean`](Papers/arxiv_2211_17116/MarkovChainAzuma.lean) —
  transition-pair conditioning and delayed-mixing concentration (`stateAction_azuma_Icc_ge_le`).
* **$\beta$-Hop Localized TD(0)**: [`LocalizedTDSetup.lean`](Papers/arxiv_2211_17116/LocalizedTDSetup.lean),
  [`LocalizedTDWeights.lean`](Papers/arxiv_2211_17116/LocalizedTDWeights.lean), [`LocalizedTD.lean`](Papers/arxiv_2211_17116/LocalizedTD.lean) —
  repaired `betaHopTD`, projected Bellman fixed point `projFixedQ`,
  epoch unrolling, and finite-sample evaluation theorem `NetworkMDP.thm_beta_hop_policy_evaluation`.
* **Localized Policy Improvement Error**: [`PolicyImprovementError.lean`](Papers/arxiv_2211_17116/PolicyImprovementError.lean) —
  `locAggQ`, `locMWIter`, `isDecayMatrix_locAggQ_rowMatrix` (repaired ),
  `lem_E2_bound`, `lem_policy_improvement_error_restated`, `NetworkMDP.lem_policy_improvement_error`.
* **LPI Convergence & Sample Complexity**: [`Convergence.lean`](Papers/arxiv_2211_17116/Convergence.lean) and
  [`SampleComplexity.lean`](Papers/arxiv_2211_17116/SampleComplexity.lean) — `lpiPolicy` / `lpiTracePMF`,
  `IsExactPolicyEval`,
  `NetworkMDP.thm_convergence_svi` / `thm_convergence_svi_logb`,
  `NetworkMDP.betaHopTDEvalBound_le` (`\eqref{eq:T_eval}`),
  `NetworkMDP.cor_convergence_with_localized_td` / `cor_convergence_with_localized_td_logb`.
* **Joint Domain Instantiation**: [`PathGraphExample.lean`](Papers/arxiv_2211_17116/PathGraphExample.lean) — concrete 3-agent
  path-graph witness instantiating `thm_subopt_dist_policy`, `thm_convergence_prototype`,
  `thm_beta_hop_policy_evaluation`, `thm_convergence_svi`, and
  `cor_convergence_with_localized_td`.
* **Errata Counterexamples**: [`ErrataCounterexamples.lean`](Papers/arxiv_2211_17116/ErrataCounterexamples.lean),
  [`UneditedLocalizedTD.lean`](Papers/arxiv_2211_17116/UneditedLocalizedTD.lean),
  [`ErrataTDRewardIndex.lean`](Papers/arxiv_2211_17116/ErrataTDRewardIndex.lean),
  [`ErrataTDLocality.lean`](Papers/arxiv_2211_17116/ErrataTDLocality.lean), and
  [`ErrataSampleComplexity.lean`](Papers/arxiv_2211_17116/ErrataSampleComplexity.lean).

---

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2211_17116'
lake exe axioms --module 'Papers.arxiv_2211_17116'
```

## Formalization Notes

This document records mathematical statement and proof discrepancies identified while formalizing
`0-main.tex` (`arXiv:2211.17116v1`, *Global Convergence of
Localized Policy Iteration in Networked Multi-Agent Reinforcement Learning*, Yizhou Zhang, Guannan
Qu, Pan Xu, Yiheng Lin, Zaiwei Chen, Adam Wierman). Every item below is accompanied by a compiling
Lean 4 counterexample constructed on genuine `NetworkMDP`, `SimpleGraph`, and `PMF` carriers
satisfying all stated hypotheses of `arXiv:2211.17116v1`, under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), together with the repaired theorem statements used in the
formalization.

---

### 1. Interaction Matrix $Z^{\mathbf{Q}^\zeta}$ and Column-Sum / Strict Threshold Hypotheses in `lem:policy-q` and Main Theorems

### 1a. Omitted $\bar{r}I$ term in $Z^{\mathbf{V}^\zeta}$ (, `0-main.tex:1030-1037`)

* **Source statement (`0-main.tex:1030-1037`, proof `1131-1197`)**: Lemma `lem:policy-q` bounds
  $$Z^{\mathbf{Q}^\zeta} \le \bar{r} I + \gamma(\bar{r} + n\tau\sigma)\sum_{t=0}^\infty \gamma^t Z^\zeta (C + Z^\zeta)^t C$$
  and, under $\nu \le 1/2$ and row bounds on $C$, concludes that $\mathbf{Q}^\zeta$ is $(\nu', \mu)$-decay with
  $\nu' = \bar{r} + \frac{\gamma(\bar{r} + n\tau\sigma)}{4(1-\gamma)}$, which at $n\tau\sigma = \nu'$ gives $\nu' = \bar{r}\frac{4 - 3\gamma}{4 - 5\gamma}$ (`0-main.tex:500, 625, 748`).
* **Discrepancy**: In `0-main.tex:1145-1155`, changing agent $j$'s state $s_j \to s_j'$ can also directly alter agent $j$'s own stage reward $r_j(s_j, a_j)$ at time $t = 0$ by up to $\bar{r}$, contributing an extra $\bar{r} I$ term to $Z^{\mathbf{V}^\zeta}$:
  $$Z^{\mathbf{V}^\zeta} \le \bar{r} I + (\bar{r} + n\tau\sigma)\sum_{t=0}^\infty \gamma^t Z^\zeta (C^z)^t.$$
  Propagating this into $Z^{\mathbf{Q}^\zeta} \le \bar{r}I + \gamma Z^{\mathbf{V}^\zeta} C$ adds $\gamma \bar{r} \sum_{t=0}^\infty \gamma^t (C + Z^\zeta)^t C$ to the matrix bound and increases the scalar decay bound to $\bar{r} + \frac{\gamma((\bar{r} + n\tau\sigma)\nu_Z + \bar{r}) \cdot \frac{1}{2}}{1 - \gamma(\nu_Z + 1/2)}$, whose fixed point when $\nu_Z \le 1/2$ and $n\tau\sigma = \nu'$ is $\nu'_{\mathrm{rep}} = \bar{r}\frac{4 - \gamma}{4 - 5\gamma}$ (and $\bar{r}\frac{8 - \gamma}{8 - 9\gamma}$ under $\nu_Z \le 1/4$).
* **Counterexample (`Papers/arxiv_2211_17116/ErrataCounterexamples.lean`)**:
  `Papers.arxiv_2211_17116.counterexample_lem_policy_q_omitted_rBar` exhibits a connected 2-agent Boolean `NetworkMDP` (`mdp1a`, $G = \top$, $\bar{r} = 1$, $\gamma = 1/2$, $\tau = 1$, $\mu = 1/10$, $\sigma = 0$) under the uniform policy $\zeta$ ($Z^\zeta = 0$, $C$ $(1/2, 1/10)$-decay), where $Z^{\mathbf{Q}^\zeta}_{0,0} \ge 40/31 > 5/4 = \bar{r} + \frac{\gamma(\bar{r} + n\tau\sigma)}{4(1-\gamma)} > 1$ (refuting both the matrix inequality and the scalar $\nu'$ bound).
* **Repaired formalization**: `nuPrimeRep`, `NetworkMDP.qInterMat_localQFn_le_tsum`, and `NetworkMDP.isQDecay_localQFn` in `PolicyToQDecay.lean`, propagated as `nuPrimeRep M.rBar M.γ` into `PrototypeOptimality.lean`, `PolicyImprovementError.lean`, `Convergence.lean`, and `SampleComplexity.lean` (so the factor $4 - 3\gamma$ in `thm:subopt_dist_policy`, `thm:convergence_prototype`, `thm:convergence_svi`, `lem:policy_improvement_error`, and `cor:convergence_with_localized_td` becomes $4 - \gamma$).

### 1b. Row-sum-only condition vs. two-sided decay definition of $C$ (, `0-main.tex:1035, 1191`)

* **Source statement (`0-main.tex:1035, 1191` and `498, 624, 741`)**: Lemma `lem:policy-q` assumes only the row sums $\forall i, \sum_{j \in \mathcal{N}_i} 2^\mu C_{ij} \le 1/2$ (and the main theorems assume $\sum_{j \in \mathcal{N}_i} C_{ij} < 1/2$), from which line 1191 infers that $C$ is $(1/2, \mu)$-decay under Definition `def:matrix_decay` (`0-main.tex:388-397`).
* **Discrepancy**: `def:matrix_decay` requires **both** row sums $\sum_j A_{ij}(\mathrm{dist}(i,j)+1)^\mu \le \nu$ and column sums $\sum_i A_{ij}(\mathrm{dist}(i,j)+1)^\mu \le \nu$. Row-sum bounds alone do not control column sums of $C$ when $\mathrm{dist}(i, j)$ is unbounded or on graphs with high-degree hubs.
* **Counterexample (`Papers/arxiv_2211_17116/ErrataCounterexamples.lean`)**:
  `Papers.arxiv_2211_17116.counterexample_lem_policy_q_star_col_sum` constructs a connected 4-agent star-graph `NetworkMDP` (`mdp1b` on `Fin 4` with center $0$ and leaves $1, 2, 3$) at $\mu = 1$ satisfying $\sum_j C_{ij} \le 1/4 < 1/2$ and $\sum_j 2^\mu C_{ij} \le 1/2$ for every $i$, yet the center column weighted sum equals $3/2 > 1/2$, so $C$ is not $(1/2, 1)$-decay.
* **Repaired formalization**: `NetworkMDP.isQDecay_localQFn` assumes `IsDecayMatrix G (1 / 2) μ M.transTVMat`, and the `logb` theorems (`thm_subopt_dist_policy_logb*`, `thm_convergence_prototype_logb*`, `thm_convergence_svi_logb`, `cor_convergence_with_localized_td_logb`) assume symmetric row and column bounds $\sum_j C_{ij} \le c_{\mathrm{bound}}$ and $\sum_i C_{ij} \le c_{\mathrm{bound}}$ with $c_{\mathrm{bound}} < 1/2$.

### 1c. Equality at the temperature threshold yields $\mu = 0$ (`0-main.tex:498, 504, 624, 625, 741, 743`)

* **Source statement**: Theorems `thm:subopt_dist_policy`, `thm:convergence_svi`, and `thm:convergence_prototype` state non-strict lower bounds $\tau \ge \dots$, and set $\mu = \min\{\log_2(\tau / \tau_{\mathrm{crit}}), \log_2(1 / (2 \sup_i \sum_j C_{ij}))\}$.
* **Discrepancy**: At equality $\tau = \tau_{\mathrm{crit}}$, $\log_2(\tau / \tau_{\mathrm{crit}}) = 0$, giving $\mu = 0$ and contradicting $\mu > 0$ in `def:matrix_decay` (`0-main.tex:389`).
* **Counterexample (`Papers/arxiv_2211_17116/ErrataCounterexamples.lean`)**:
  `Papers.arxiv_2211_17116.counterexample_tau_threshold_mu_eq_zero` proves that at equality (under either the paper's $4 - 3\gamma$ threshold or the repaired $4 - \gamma$ threshold), $\mu = 0$ and `IsDecayMatrix G ν μ A` fails for every matrix $A$.
* **Repaired formalization**: Explicit `Real.logb 2` formulations (`thm_subopt_dist_policy_logb`, `thm_convergence_prototype_logb`, `thm_convergence_svi_logb`, `cor_convergence_with_localized_td_logb`) require strict inequality `< τ`, while the general-$\mu$ statements accept any $\mu > 0$ via `IsDecayMatrix G (1 / 2) μ M.transTVMat` and non-strict threshold inequalities in `τ`.

---

### 2. Concave Power Step in `lem:q_second_interaction_matrix` for $0 < \mu < 1$ (`0-main.tex:1584, 1592`)

* **Source statement (`0-main.tex:1213-1215`, proof `1580-1596`)**: Lemma `lem:q_second_interaction_matrix` states that $H^Q$ is $(2^{\mu+1}\nu', \mu)$-decay for all $\mu > 0$, using $(\mathrm{dist}(i,\ell)+1 + \mathrm{dist}(j,\ell)+1)^\mu \le 2^{\mu-1}[(\mathrm{dist}(i,\ell)+1)^\mu + (\mathrm{dist}(j,\ell)+1)^\mu]$ at lines 1584 and 1592.
* **Discrepancy**: For $0 < \mu < 1$, $x \mapsto x^\mu$ is strictly concave, so $(a + b)^\mu \le 2^{\mu - 1}(a^\mu + b^\mu)$ reverses strictly whenever $a \ne b$ (by Jensen's inequality). For $0 < \mu \le 1$, subadditivity $(a + b)^\mu \le a^\mu + b^\mu$ holds instead without the factor $2^{\mu-1}$, giving decay constant $4\nu' \ge 2^{\mu+1}\nu'$ when $0 < \mu < 1$, and uniformly $\max(4, 2^{\mu+1})\nu'$ for all $\mu > 0$ (tightening to $2^{\mu+1}\nu'$ when $\mu \ge 1$).
* **Counterexample (`Papers/arxiv_2211_17116/ErrataCounterexamples.lean`)**:
  `Papers.arxiv_2211_17116.counterexample_lem_q_second_inter_rpow_ineq` evaluates the inequality on $G = \top$ (`Fin 2`) at $\mu = 1/2$, $i = \ell = 0$, $j = 1$, proving $2^{-1/2}(1 + 2^{1/2}) < 3^{1/2}$.
* **Repaired formalization**: `PerformanceDiff.lean` provides both the uniform bound `isDecayMatrix_qSecondInterMat` (constant $\max(4, 2^{\mu+1})\nu'$ for all $\mu > 0$, propagating factor $12$ into `muProtoUniform` and strict inequality $12 \nu'_{\mathrm{rep}} A_{\max}^2 e < \tau$) and the $\mu \ge 1$ specialization `isDecayMatrix_qSecondInterMat_of_one_le` (recovering $2^{\mu+1}\nu'$ and the paper's factor $6$ in `muProto` and `thm_*_of_one_le`).

---

### 3. Entrywise Bound and Factor of $4$ in `lem:H_tilde_q_i` (`0-main.tex:1832-1835, 1888, 1894`)

* **Source statement (`0-main.tex:1832-1835`, proof `1856-1896`)**: Proof line 1888 asserts $H^{\tilde{Q}^i}_{jk} \le H^Q_{jk} + 4\frac{|\mathcal{N}_i^\kappa|}{n}\varepsilon$, and Lemma `lem:H_tilde_q_i` (line 1834) concludes
  $$\sum_{\ell \in \mathcal{N}} H^{\tilde{Q}^i}_{i\ell}(\mathrm{dist}(i, \ell) + 1)^\mu \le 2^{\mu+1}\nu' + f(\kappa)(\kappa + 1)^\mu \varepsilon.$$
* **Discrepancies**:
  * **(3a) Entrywise inequality (`0-main.tex:1888`)**: Restricting the sum over $\ell \in \mathcal{N}$ to $\ell \in \mathcal{N}_i^\kappa \cap \mathcal{N}_j^\beta \cap \mathcal{N}_k^\beta$ ignores agents $\ell$ outside the subset. When second-order differences of $\ell \notin \mathcal{N}_i^\kappa$ cancel those inside $\mathcal{N}_i^\kappa$ in $Q = \frac{1}{n}\sum_\ell Q_\ell$, we can have $H^Q_{jk} = 0$ even at $\varepsilon = 0$ while $H^{\tilde{Q}^i}_{jk} > 0$.
  * **(3b) Missing factor of $4$ (`0-main.tex:1834, 1894`)**: Each mixed second difference in `locAggQ` accumulates up to $4$ copies of $|\hat{Q}_\ell - Q_\ell| \le \varepsilon$ per $\ell \in \mathcal{N}_i^\kappa$. Summing over $j \in \mathcal{N}_i^\kappa$ yields $4\frac{|\mathcal{N}_i^\kappa|^2}{n}(\kappa+1)^\mu\varepsilon \le 4 f(\kappa)(\kappa+1)^\mu\varepsilon$, not $f(\kappa)(\kappa+1)^\mu\varepsilon$ as stated at line 1834 (nor $|\mathcal{N}_i^\kappa|(\kappa+1)^\mu\varepsilon$ at line 1894).
* **Counterexamples (`Papers/arxiv_2211_17116/ErrataCounterexamples.lean`)**:
  * `Papers.arxiv_2211_17116.counterexample_lem_H_tilde_entrywise` constructs exact evaluators ($\varepsilon = 0$, $\kappa = 1$, $\beta = 2$) on the 3-agent path graph `0 — 1 — 2` where $Q_0 = -Q_2$ makes $Q \equiv 0$ and $H^Q_{0,1} = 0$, yet $H^{\tilde{Q}^0}_{0,1} \ge 1/3 > 0$.
  * `Papers.arxiv_2211_17116.counterexample_lem_H_tilde_missing_factor_four` constructs binary-action evaluators on $G = \top$ (`Fin 2`, $\kappa = \beta = 1$, $\nu' = 1/10$, $\mu = 1$, $\varepsilon = 1$) with $Q \equiv 0$ and $|Q_j - \hat{Q}_j| \le 1$, where $\sum_\ell \tilde{H}_{0\ell}(\mathrm{dist}(0,\ell)+1) \ge 12 > 22/5 \ge 2^{\mu+1}\nu' + f(\kappa)(\kappa+1)^\mu \varepsilon$.
* **Repaired formalization (`Papers/arxiv_2211_17116/PolicyImprovementError.lean`)**: Bounding each $\ell \in \mathcal{N}_i^\kappa$ summand directly via $\min(Z^Q_{\ell j}, Z^Q_{\ell k})$ yields `locAggNuH G κ ν' μ ε := max 4 (2 ^ (μ + 1)) * ν' + 4 * f(κ) * (κ + 1)^μ * ε` in `isDecayMatrix_locAggQ_rowMatrix`, and replacing $\beta = \frac{\kappa+1}{2}(2f(\kappa)c_{\mathrm{pe}}/\nu')^{1/\mu}$ with the ceiling radius `lpiBeta` keeps all downstream policy-improvement and convergence bounds valid.

---

### 4. $\beta$-Hop Localized TD(0) Update Index, Policy Locality, and Entropy Scale (`0-main.tex:613-627, 665, 693-699`)

### 4a. Effective-reward time index in `alg:beta-hop-TD-0` (`0-main.tex:665`)

* **Source statement (`0-main.tex:665`)**: Line 4 of `alg:beta-hop-TD-0` updates the table entry at $(s_{\mathcal{N}_i^\beta}(t-1), a_{\mathcal{N}_i^\beta}(t-1))$ using $\hat{r}_i(t)$ (evaluated at step $t$) instead of $\hat{r}_i(t-1)$ (evaluated at step $t-1$).
* **Discrepancy**: Using $\hat{r}_i(t)$ causes the asynchronous TD fixed point to average the next-step effective reward $\mathbb{E}_{z' \sim P(\cdot \mid z)}[\hat{r}_i(z')]$ rather than $\hat{r}_i(z)$, producing an irreducible $O(1)$ bias relative to $Q_i^\zeta$ whenever $\hat{r}_i$ depends on state or action (even under i.i.d. uniform transitions).
* **Counterexample (`Papers/arxiv_2211_17116/ErrataTDRewardIndex.lean`)**:
  `Papers.arxiv_2211_17116.counterexample_alg_beta_hop_td_reward_index` constructs a connected 2-agent Boolean `NetworkMDP` (`mdp4a`, $G = \top$, $\bar{r} = 1$, $\gamma = 1/10$, $\tau = 1$, $\sigma = 1$, $\beta = 9$, $\nu' = 1$, $\mu = 1$, $\delta = 1/2$, uniform $\zeta \in \Delta_{\kappa\text{-hop}}$) satisfying all hypotheses of `thm:beta-hop-policy-evaluation`, and proves that the unedited update `uneditedBetaHopTD` (defined in `UneditedLocalizedTD.lean`) violates the error threshold $2/9$ with probability $> 1/2 = 1 - \delta$ for every $K_2 \ge 1$ and arbitrarily large horizon $T$.
* **Repaired formalization**: `betaHopTDStep` / `betaHopTDValueIter` in `LocalizedTDSetup.lean` index $\hat{r}_i$ at the source state-action $(s(t), a(t))$ paired with target $(s(t+1), a(t+1))$ (corresponding to indexing $\hat{r}_i(t-1)$ at step $t \ge 1$).

### 4b. Implicit $\beta$-hop policy localization (`0-main.tex:613-627, 693-699`)

* **Source statement**: `thm:beta-hop-policy-evaluation` (`0-main.tex:693-699`) requires only that $\hat{\zeta}$ is $\sigma$-regular and $Q^{\hat{\zeta}}$ is $(\nu', \mu)$-decay (and `def:beta-hop-state-aggregation-policy-eva` and `thm:convergence_svi` omit an explicit $\kappa \le \beta$ constraint).
* **Discrepancy**: The effective reward $\hat{r}_i = r_i - n\tau\mathbb{E}_{a_i \sim \hat{\zeta}_i(\cdot \mid s)}\log \hat{\zeta}_i(a_i \mid s)$ depends on the local entropy of $\hat{\zeta}_i(\cdot \mid s)$. If $\hat{\zeta}_i$ depends on agent states outside $\mathcal{N}_i^\beta$, then `alg:beta-hop-TD-0` cannot compute $\hat{\zeta}_i(\cdot \mid s)$ from $s_{\mathcal{N}_i^\beta}$ alone and must lift $s_{\mathcal{N}_i^\beta}$ via arbitrary default states outside $\mathcal{N}_i^\beta$, creating a bias even when $Q_i^{\hat{\zeta}}$ is constant.
* **Counterexample (`Papers/arxiv_2211_17116/ErrataTDLocality.lean`)**:
  `Papers.arxiv_2211_17116.counterexample_thm_beta_hop_policy_eval_nonlocal` constructs a connected 2-agent Boolean `NetworkMDP` (`mdp4b`, $G = \top$, $\beta = 0$, $\tau = 1$, $\sigma = 2$, $\nu' = 1/1000$, $\mu = 1$) with constant reward $1$ and uniform transitions, paired with a policy `ζ4b` whose agent-0 action distribution varies with $s_1 \notin \mathcal{N}_0^0$. Its local $Q$-functions are constant (`IsQDecay` holds for $\nu' = 1/1000$), yet even the repaired update `betaHopTD` diverges from $Q_0^{\zeta}$ beyond $(2\nu'/(1-\gamma))(\beta+1)^{-\mu} = 1/450$ with probability $\ge 3/4 > 1/2$ for every $K_2 \ge 1$ and arbitrarily large $T$.
* **Repaired formalization**: `IsKappaHopPolicy G β ζ` is made explicit in `NetworkMDP.thm_beta_hop_policy_evaluation` (`LocalizedTD.lean`) and `NetworkMDP.IsExactPolicyEval` (`Convergence.lean`), and `κ ≤ β` is assumed in `NetworkMDP.thm_convergence_svi` and ensured by `lpiBeta := max κ ⌈...⌉₊` (`Convergence.lean`).

### 4c. Factor of $n$ in the effective-reward bound in `\eqref{eq:T_eval}` (`0-main.tex:696`)

* **Source statement (`0-main.tex:696`)**: Theorem `thm:beta-hop-policy-evaluation` states `\eqref{eq:T_eval}` with effective reward scale $\bar{r} + \tau \log A_{\max}$.
* **Discrepancy**: Because the local value function (`0-main.tex:351`) and `alg:beta-hop-TD-0` Line 2 (`0-main.tex:659`) define $\hat{r}_i(t) = r_i(t) - n\tau\mathbb{E}_{a_i \sim \hat{\zeta}_i} \log \hat{\zeta}_i$, the uniform upper bound is $\bar{r} + n\tau\log A_{\max}$, not $\bar{r} + \tau\log A_{\max}$ (a factor of $n = |\mathcal{N}|$ appears on $\tau\log A_{\max}$).
* **Counterexample (`Papers/arxiv_2211_17116/ErrataSampleComplexity.lean`)**:
  `Papers.arxiv_2211_17116.counterexample_eq_T_eval_missing_n` exhibits a 2-agent uniform `NetworkMDP` (`mdp5`) where `tdEffReward` exceeds $\bar{r} + \tau \log A_{\max}$ (`1 + 2 * log 2 > 1 + log 2`).
* **Repaired formalization**: `NetworkMDP.tdEffRewardBound` (`LocalizedTDSetup.lean`) is $\bar{r} + n\tau\log A_{\max}$, used in `NetworkMDP.betaHopTDEvalBound_le` (`SampleComplexity.lean`).

---

### 5. Two-Sided $\Theta(\cdot)$ vs. Upper Bound $O(\cdot)$ in `cor:convergence_with_localized_td` (`0-main.tex:635-641`)

* **Source statement (`0-main.tex:635-641`, Table `\ref{tab:notation}` line 1020)**: Corollary `cor:convergence_with_localized_td` writes that the sample complexity of `alg:SVI` with $\beta$-hop Localized TD(0) is
  $$\Theta\left(\frac{1}{\varepsilon^2} \frac{f(\kappa)^2 \log(1/\varepsilon)\log[f(\beta)\log(1/\varepsilon)]}{\xi(\tilde{\sigma},\beta)^2}\right),$$
  where Table `\ref{tab:notation}` defines $\Theta(\cdot)$ as both $O(\cdot)$ and $\Omega(\cdot)$.
* **Discrepancy**: The proof (`0-main.tex:642`) establishes only the upper bound $O(\cdot)$. Under the stated hypotheses of `cor:convergence_with_localized_td`, the uniform initial policy $\hat{\zeta}^0$ can already be optimal (when transitions and rewards are constant), so `alg:SVI` achieves $0 \le \varepsilon$ optimality gap in $M = 1$ epoch and $T = 0$ ($1$ sample total) for every $\varepsilon > 0$, refuting the $\Omega(1/\varepsilon^2 \dots)$ lower bound.
* **Counterexample (`Papers/arxiv_2211_17116/ErrataSampleComplexity.lean`)**:
  `Papers.arxiv_2211_17116.counterexample_cor_sample_complexity_lower_bound` proves that on `mdp5` (which satisfies every hypothesis of `cor_convergence_with_localized_td_logb`), $M = 1, T = 0$ achieves $0$ value and objective suboptimality with probability $1$ for all $\varepsilon > 0$, while for every $c_{\mathrm{lo}} > 0$ and $\varepsilon_0 > 0$, there exists $\varepsilon \in (0, \varepsilon_0]$ whose stated lower-bound expression strictly exceeds the achieved sample count $M(T+1) = 1$.
* **Repaired formalization**: `NetworkMDP.cor_convergence_with_localized_td` and `NetworkMDP.cor_convergence_with_localized_td_logb` in `SampleComplexity.lean` state the non-asymptotic upper bound ($O(\cdot)$ scaling).

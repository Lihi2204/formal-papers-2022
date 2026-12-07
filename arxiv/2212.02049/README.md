# Distributed Stochastic Gradient Descent with Cost-Sensitive and Strategic Agents

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Second derivative of the cost function in the proof of Theorem 1 (`App02.tex`, line 22; `02_System_Model.tex`, Assumption 2, line 24, `arXiv:2212.02049v1`)**

   - **Note**: In Appendix B (`App02.tex`, line 22), the proof of Theorem 1 states: *"According to Assumption 2, for $s > 0$, $h$ is twice differentiable and $h''(s) > 0$."* However, Assumption 2 (`02_System_Model.tex`, line 24) assumes only that $h : \mathbb{R}_{\ge 0} \to \mathbb{R}_{\ge 0}$ is strictly increasing with $h(0) = 0$ and is twice differentiable and convex on $\mathbb{R}_{>0}$, which implies $h''(s) \ge 0$ rather than $h''(s) > 0$. In particular, the affine-on-$\mathbb{R}_{>0}$ cost function $h(0) = 0$, $h(s) = s + 1$ for $s > 0$ used in Section V (`05_Experiments.tex`, line 27) satisfies every hypothesis of Assumption 2 while having $h''(s) = 0$ for all $s > 0$.

   - **Lean counterexample**: Formalized in `Papers/arxiv_2212_02049/ExperimentsAndCounterexamples.lean` via `Papers.arxiv_2212_02049.expCost`, `Papers.arxiv_2212_02049.isCostFunction_expCost` (verifying every condition of `IsCostFunction`), `Papers.arxiv_2212_02049.deriv2_expCost_of_pos` (proving `deriv (deriv expCost) s = 0` for all `s > 0`), and `Papers.arxiv_2212_02049.not_forall_deriv2_pos_of_isCostFunction` (proving `¬ (∀ h : ℝ → ℝ, IsCostFunction h → ∀ s : ℝ, 0 < s → 0 < deriv (deriv h) s)`).

   - **Amended proof step**: Theorem 1 itself holds in full generality under Assumption 2 without strengthening convexity to $h''(s) > 0$. Because $h$ is strictly increasing and convex on $\mathbb{R}_{>0}$, its first derivative is strictly positive at every $\nu_t > 0$ (`Papers.arxiv_2212_02049.IsCostFunction.deriv_pos`). Combining $h'(\nu_t) > 0$ with $h''(s) \ge 0$ (`Papers.arxiv_2212_02049.IsCostFunction.deriv2_nonneg`) yields
     $$J''(s) = -2\nu_t^2 h'(\nu_t)\frac{1}{s^3} - h''(s) < 0$$
     for all $s > 0$ (`Papers.arxiv_2212_02049.deriv2_auxUtilityFn_neg` and `Papers.arxiv_2212_02049.deriv2_auxUtilityFn_neg_expCost`), and global optimality of $s = \nu_t$ (`Papers.arxiv_2212_02049.auxUtilityFn_le_zero`, `Papers.arxiv_2212_02049.oaMechanism_cooperativeEquilibrium_and_budgetBalanced`) follows directly from `IsCostFunction`.

## Source & Attribution

- **Title**: *Distributed Stochastic Gradient Descent with Cost-Sensitive and Strategic Agents*
- **Author(s)**: Abdullah Basar Akbay, Cihan Tepedelenlioglu
- **Copyright**: Copyright © 2022 Abdullah Basar Akbay, Cihan Tepedelenlioglu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.02049 (`arXiv:2212.02049v1`); arXiv cs.LG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) — with zero `sorry`s and no additional axioms — the mathematical model, theoretical results, and analytical experimental setups of Abdullah Basar Akbay and Cihan Tepedelenlioglu, *"Distributed Stochastic Gradient Descent with Cost-Sensitive and Strategic Agents"* (`arXiv:2212.02049v1`). Empirical Monte Carlo training trajectories and validation-accuracy plots across SGD iterations (Figures 2–5) are numerical simulations in the source paper and are not simulated in Lean; all analytical objectives, gradient moment formulas, game-theoretic equilibrium and budget-balance theorems, variance estimators, regression models, and per-round reward/utility values are formalized.

Specifically, the formalization covers:

1. **System Model (`SystemModel.lean`)**:
   - Population objective $L(\theta) = \mathbb{E}[\ell(\theta; \mathbf{Z})]$ (`populationLoss`), single-sample gradient $\nabla_\theta \ell(\theta; \mathbf{z})$ (`sampleGrad`), population gradient $\mathbf{m}_t = \nabla L(\theta)$ (`populationGrad`), single-sample gradient variance $\sigma_t^2 = \mathbb{E}[\|\nabla_\theta \ell(\theta; \mathbf{Z}) - \mathbf{m}_t\|^2]$ (`singleSampleGradVar`), and the centered second-moment identity (`singleSampleGradVar_eq_integral_norm_sq_sub`).
   - Differentiability and gradient-expectation interchange (`IsDifferentiableLoss`, `IsDifferentiableLoss.populationGrad_eq`) and agent minibatch cost regularity (`IsCostFunction`: strictly increasing on $[0, \infty)$, $h(0) = 0$, twice differentiable and convex on $(0, \infty)$), together with strict positivity $h'(\nu) > 0$ (`IsCostFunction.deriv_pos`), nonnegativity $h''(s) \ge 0$ (`IsCostFunction.deriv2_nonneg`), and first-order tangent lower bounds (`IsCostFunction.tangent_le`).
   - Agent minibatch gradient computation (`agentStochGradVec`), optional participation reports in $\mathbb{R}^d \cup \{\bot\}$ (`agentGradReport`), active agent filtering (`participatingAgents`), server average gradient (`aggGradEstimate`), and SGD parameter updates (`sgdStep`).

2. **Stochastic Gradient Moments & Independence (`GradientMoments.lean`)**:
   - $L^2$ membership (`memLp_agentStochGradVec`), unbiasedness $\mathbb{E}[\mathbf{X}_{k,t} \mid \theta_{t-1}, S_{k,t}] = \mathbf{m}_t$ (`integral_agentStochGradVec_eq`), and variance $\sigma_t^2 / S_{k,t}$ (`integral_norm_agentStochGradVec_sub_sq_eq`) of each participating agent's stochastic gradient.
   - Mutual independence across distinct agents (`indepFun_agentStochGradVec`), unbiasedness (`integral_aggGradEstimate_agentGradReport_eq`) and variance (`integral_norm_aggGradEstimate_agentGradReport_sub_sq_eq`, specializing to $\sigma_t^2 / (K \nu_t)$ in `integral_norm_aggGradEstimate_coop_sq_eq`) of the server's aggregate gradient estimator, and unbiasedness of the distributed SGD update (`integral_sgdStep_eq`).

3. **Output-Agreement Reward Mechanism (`OutputAgreementMechanism.lean`)**:
   - Reference gradient $\widehat{\mathbf{m}}_{-k,t}$ averaged over other participating agents (`otherParticipatingAgents`, `referenceGrad`) and the output-agreement reward mechanism $R_{k,t}(\underline{\mathbf{X}}_t)$ (`oaReward`), paying $0$ to nonparticipating or sole-participating agents.
   - Expected reward (`expectedReward`), expected utility $u_{k,t}(\mathbf{S}_t)$ (`expectedUtility`), best response and pure-strategy Nash equilibrium (`GameTheory.IsBestResponse`, `GameTheory.IsNashEquilibrium`), cooperative equilibrium (`HasCooperativeEquilibrium`), and budget balance (`IsBudgetBalanced`).
   - **Lemma 1** (`oaMechanism_dist_sq_expectation`): exact formula $\mathbb{E}[\|\mathbf{X}_{k,t} - \widehat{\mathbf{m}}_{-k,t}\|^2 \mid \theta_{t-1}, \mathbf{S}_t] = \frac{\sigma_t^2}{S_{k,t}} + \frac{1}{|\mathcal{K}_{-k,t}|^2} \sum_{i \in \mathcal{K}_{-k,t}} \frac{\sigma_t^2}{S_{i,t}}$ whenever $S_{k,t} \neq 0$ and $\mathbf{S}_{-k,t} \neq \boldsymbol{0}$, plus closed-form expected reward identities (`expectedReward_oaReward_zero`, `expectedReward_oaReward_of_pos`).

4. **Cooperative Equilibrium, Budget Balance & Variance Estimation (`CooperativeEquilibrium.lean`)**:
   - Auxiliary single-agent utility function $J(s)$ (`auxUtilityFn`), strict concavity $J''(s) < 0$ on $(0, \infty)$ (`deriv2_auxUtilityFn_neg`), and strict suboptimality of every nonzero unilateral deviation $s \neq \nu_t$ (`auxUtilityFn_lt_zero_of_ne`).
   - **Theorem 1** (`oaMechanism_strictBestResponse_of_pos`, `oaMechanism_unique_pos_isBestResponse`, `oaMechanism_hasCooperativeEquilibrium`, `oaMechanism_isBudgetBalanced`, `oaMechanism_cooperativeEquilibrium_and_budgetBalanced`): existence of a cooperative Nash equilibrium at $\mathbf{S}_t = \boldsymbol{\nu}_t$ for $K \ge 2$ and $\nu_t \in \{1, \dots, n\}$, uniqueness of $\nu_t$ among positive best responses, and budget balance $\mathbb{E}[R_{k,t} \mid \theta_{t-1}, \mathbf{S}_t = \boldsymbol{\nu}_t] = h(\nu_t)$.
   - **Empirical Variance Estimator** (`empVarianceEst`, `expected_empVarianceEst_eq`): unbiasedness $\mathbb{E}[\widehat{\sigma}_{-k,t}^2] = \sigma_t^2$ when $K \ge 3$ and all agents $i \neq k$ select $\nu_t \neq 0$.

5. **Canonical Round Sample Space & Standard Gaussian Moments (`GaussianSampleSpace.lean`)**:
   - Canonical i.i.d. round product probability space (`roundSampleSpace`, `instIsProbabilityMeasureRoundSampleSpace`, `hasLaw_roundSampleSpace_eval`, `iIndepFun_roundSampleSpace`) and second- and fourth-order standard Gaussian moment identities on $\mathbb{R}^d$ (`integral_inner_sq_stdGaussian`, `integral_inner_smul_stdGaussian`, `integral_norm_sq_stdGaussian`, `integral_inner_sq_mul_norm_sq_stdGaussian`).

6. **Gaussian Linear Regression Model (`GaussianLinearRegression.lean`)**:
   - Concrete Gaussian linear regression model (`linRegLoss`, `linRegMeasure`) with closed-form population loss $\|\theta - \theta^*\|^2 + 1$ (`populationLoss_linRegLoss`), single-sample gradient (`sampleGrad_linRegLoss`), verified `IsDifferentiableLoss` (`isDifferentiableLoss_linRegLoss`), $L^2$ gradient integrability (`memLp_sampleGrad_linRegLoss`), and exact positive single-sample gradient variance $4((d + 1)\|\theta - \theta^*\|^2 + d)$ (`singleSampleGradVar_linRegLoss`, `singleSampleGradVar_linRegLoss_pos`).

7. **Experimental Instantiations & Appendix B Counterexample (`ExperimentsAndCounterexamples.lean`)**:
   - Experimental cost function `expCost` ($h(0) = 0$, $h(s) = s + 1$ for $s > 0$), compiling counterexample (`not_forall_deriv2_pos_of_isCostFunction`) to the Appendix B intermediate claim that $h''(s) > 0$ follows from convexity, and repaired second-derivative proof (`deriv2_auxUtilityFn_neg_expCost`).
   - Joint instantiation of Theorem 1 on the 10-agent, 100-dimensional Gaussian linear regression experiment with $\nu_t = 8$ (`linReg_oaMechanism_instantiation`), cooperative reward formula $\nu_t + 1$ (`linReg_oaMechanism_coop_reward_eq`), and exact expected reward and utility values at $s \in \{0, 2, 4, 8, 16\}$ (`linReg_oaMechanism_reward_values`).
   - Logistic regression sample loss (`logRegLoss`), positivity (`logRegLoss_pos`), $C^1$ regularity (`contDiff_logRegLoss`), closed-form gradient (`sampleGrad_logRegLoss`), uniform gradient norm bound (`norm_sampleGrad_logRegLoss_le`), differentiability (`isDifferentiableLoss_logRegLoss`), $L^2$ gradient integrability (`memLp_sampleGrad_logRegLoss`), and cooperative equilibrium and budget balance instantiation (`logReg_oaMechanism_instantiation`).

## Module Map

| Source Section (`arXiv:2212.02049v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section II (`02_System_Model.tex`) | `Papers.arxiv_2212_02049.SystemModel` | `populationLoss`, `populationGrad`, `singleSampleGradVar`, `IsDifferentiableLoss`, `IsCostFunction`, `agentStochGradVec`, `agentGradReport`, `aggGradEstimate`, `sgdStep` |
| Sections II–III (`02_System_Model.tex`, `03_ProblemFormulation.tex`) | `Papers.arxiv_2212_02049.GradientMoments` | `memLp_agentStochGradVec`, `integral_agentStochGradVec_eq`, `integral_norm_agentStochGradVec_sub_sq_eq`, `indepFun_agentStochGradVec`, `integral_aggGradEstimate_agentGradReport_eq`, `integral_norm_aggGradEstimate_coop_sq_eq`, `integral_sgdStep_eq` |
| Sections III–IV & Appendix A (`03_ProblemFormulation.tex`, `04_Reward_Mech.tex`, `App01.tex`) | `Papers.arxiv_2212_02049.OutputAgreementMechanism` | `referenceGrad`, `oaReward`, `expectedReward`, `expectedUtility`, `HasCooperativeEquilibrium`, `IsBudgetBalanced`, `oaMechanism_dist_sq_expectation`, `expectedReward_oaReward_of_pos` |
| Section IV & Appendix B (`04_Reward_Mech.tex`, `App02.tex`) | `Papers.arxiv_2212_02049.CooperativeEquilibrium` | `auxUtilityFn`, `deriv2_auxUtilityFn_neg`, `oaMechanism_strictBestResponse_of_pos`, `oaMechanism_cooperativeEquilibrium_and_budgetBalanced`, `empVarianceEst`, `expected_empVarianceEst_eq` |
| Sections II & V (`02_System_Model.tex`, `05_Experiments.tex`) | `Papers.arxiv_2212_02049.GaussianSampleSpace` | `roundSampleSpace`, `hasLaw_roundSampleSpace_eval`, `iIndepFun_roundSampleSpace`, `integral_inner_sq_stdGaussian`, `integral_norm_sq_stdGaussian`, `integral_inner_sq_mul_norm_sq_stdGaussian` |
| Section V (`05_Experiments.tex`) | `Papers.arxiv_2212_02049.GaussianLinearRegression` | `linRegLoss`, `linRegMeasure`, `sampleGrad_linRegLoss`, `populationLoss_linRegLoss`, `isDifferentiableLoss_linRegLoss`, `singleSampleGradVar_linRegLoss`, `singleSampleGradVar_linRegLoss_pos` |
| Section V & Appendix B (`05_Experiments.tex`, `App02.tex`) | `Papers.arxiv_2212_02049.ExperimentsAndCounterexamples` | `expCost`, `not_forall_deriv2_pos_of_isCostFunction`, `linReg_oaMechanism_instantiation`, `linReg_oaMechanism_reward_values`, `logRegLoss`, `isDifferentiableLoss_logRegLoss`, `logReg_oaMechanism_instantiation` |
| Top-level export | `Papers.arxiv_2212_02049` | Re-exports all seven submodules |

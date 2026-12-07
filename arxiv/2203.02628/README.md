# Target Network and Truncation Overcome the Deadly Triad in $Q$-learning

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of *Target Network and Truncation Overcome the Deadly Triad in $Q$-learning* by
Zaiwei Chen, John-Paul Clarke, and Siva Theja Maguluri (`arXiv:2203.02628v2`).

## Source & Attribution

- **Title**: *Target Network and Truncation Overcome The Deadly Triad in $Q$-Learning*
- **Author(s)**: Zaiwei Chen, John Paul Clarke, Siva Theja Maguluri
- **Copyright**: Copyright © 2022 Zaiwei Chen, John Paul Clarke, Siva Theja Maguluri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.02628 (`arXiv:2203.02628v2`); arXiv cs.LG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Canonical carriers**: Parameter vectors live in `EuclideanSpace ℝ (Fin d)` (`Mathlib.Analysis.InnerProductSpace.PiL2`), state-action value functions live in `S × A → ℝ` equipped with the $\ell_\infty$ sup-norm, and Markov chains, stationary distributions, total variation mixing, and unichain uniqueness build on `PaperLib.Probability.MarkovChain.FiniteMixing`, `PaperLib.Probability.MarkovChain.Unichain`, and `PaperLib.Probability.MarkovProcess.IntertwiningDuality`. Brouwer fixed-point existence for the truncated projected Bellman equation builds on `TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint`.
- **Mathematical scope**: Every definition, construction, algorithm, theorem, proposition, lemma, and analytical example in `arXiv:2203.02628v2` (Sections 2–4 and Appendices A–E) is formalized, including Baird's 7-state, 2-action, 14-parameter counterexample from Figure 5. Numerical simulation plots in Figures 1–4 are empirical illustrations rather than mathematical theorems. See [Formalization Notes](#formalization-notes) for four statement clarifications and their compiling counterexamples.

## Module Map

| Module | Source Coverage | Key Declarations |
| :--- | :--- | :--- |
| [`Setup.lean`](Papers/arxiv_2203_02628/Setup.lean) | Section 2, Lemma 4.2, Appendix C.4 | `IsMDPTransition`, `IsBoundedReward`, `bellmanOp`, `optimalQ`, `policyQValue`, `featureVec`, `linApprox`, `HasFullColumnRank`, `IsNormalizedFeature`, `vecTrunc`, `isMinOn_weightedLpNorm_linfBall_vecTrunc`, `isMinOn_weightedLinfNorm_linfBall_vecTrunc` |
| [`MarkovSA.lean`](Papers/arxiv_2203_02628/MarkovSA.lean) | Appendix B.2, Theorem B.1 | `markovSAIter`, `markovChainExpect`, `markovHistoryExpect`, `meanSAOperator`, `markovSA_mse_bound_of_mixing_horizon`, `chen2019_cor_2_1`, `chen2019_tau_zero_counterexample`, `chen2019_small_lip_counterexample` |
| [`Projection.lean`](Papers/arxiv_2203_02628/Projection.lean) | Section 3.2, Assumption 3.1, Sections 4.1 & 4.4 | `inducedStateMatrix`, `IsBehaviorPolicyMC`, `stationaryDist`, `exists_geometric_mixing_of_isBehaviorPolicyMC`, `stateMixingTime`, `gramMatrix`, `lambdaMin`, `exists_eigenvalue_eq_lambdaMin`, `projParam`, `projW`, `projectedBellmanOp`, `truncProjBellmanOp`, `approxError`, `subspaceApproxError` |
| [`Examples.lean`](Papers/arxiv_2203_02628/Examples.lean) | Section 4.3 (Example 4.1, Lemma 4.1), Appendix A | `chenExampleP`, `chenExample_projectedBellmanOp_indicator`, `chenExample_not_exists_fixedPoint`, `chenExample_tendsto_projectedBellmanOp_atTop`, `policyQValue_chenAlwaysA2_eq_optimalQ`, `bairdP`, `bairdNormPhi`, `hasFullColumnRank_bairdNormPhi`, `stateMixingTime_baird_le_one`, `tendsto_projectedBellmanOp_bairdNormPhi_zero` |
| [`RelatedLiterature.lean`](Papers/arxiv_2203_02628/RelatedLiterature.lean) | Appendix E (Lemma E.1, Zhang et al., Theorem E.1) | `NegativeDriftCondition`, `not_negativeDriftCondition_of_card_eq`, `IsModifiedBellmanFixedPt`, `modifiedBellmanOptimalQ_ne_optimalQ`, `IsCoupledQLimit`, `sigma_le_one_div_dim`, `carvalho_coupled_q_bound`, `coupledSlowLimit_tabular_uniform_eq_optimalQ` |
| [`AlgorithmsAndOuterLoop.lean`](Papers/arxiv_2203_02628/AlgorithmsAndOuterLoop.lean) | Sections 3.1, 4.1–4.4, Appendix B.1, Appendix D.2 | `tripleTransitionMatrix`, `tripleStationaryDist`, `exists_geometric_mixing_tripleTransitionMatrix`, `markovHistoryExpect_split`, `semiGradQIter`, `alg1TargetIter`, `alg1TruncQ`, `alg2TargetIter`, `alg3TargetAndQIter_vecTrunc_eq_alg1`, `alg4InnerIter`, `alg5NonlinearTargetIter`, `prop_outer_loop`, `outerLoopRecurrence_subspaceApproxError_counterexample` |
| [`MainTheorem.lean`](Papers/arxiv_2203_02628/MainTheorem.lean) | Section 3.2 (Theorem 3.1), Appendices B.2–B.3 | `alg4Inner_mse_bound_eq144`, `alg4Inner_mse_bound_eq21`, `alg4Inner_linf_expect_bound`, `thm_main_finite_sample_bound`, `thm_main_zero_init`, `thm_main_of_surjective`, `thm_main_of_bellman_complete`, `thm_main_zero_init_of_bellman_complete_bound`, `thm_main_zero_init_of_bellman_complete_converges`, `thm_main_sample_complexity`, `thm_main_bound_sample_complexity_lower` |
| [`MainResults.lean`](Papers/arxiv_2203_02628/MainResults.lean) | Section 4.2 (Proposition 4.1), Appendix D.1, joint instantiations | `rescaledUntruncStepOp`, `alg2InnerIter_eq_smul_rescaled`, `alg2_complete_basis_finite_sample_bound`, `prop_alg2_complete_basis_sample_complexity`, `exists_fixedPoint_truncProjBellmanOp`, `baird_joint_instantiation`, `chenExample_incomplete_basis_instantiation` |
| [`SubspaceApproxCounterexample.lean`](Papers/arxiv_2203_02628/SubspaceApproxCounterexample.lean) | Section 3.2, Proposition 4.2, Appendix B.1 (`subspaceApproxError` counterexamples) | `prop_outer_loop_subspaceApproxError_false_for_alg1`, `thm_main_zero_init_subspaceApproxError_false`, `alg1TruncQ_bellman_complete_nonzero_init_counterexample`, `truncProjBellmanOp_multiple_fixedPoints_of_bellman_complete` |

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2203_02628
lake exe axioms --module Papers.arxiv_2203_02628
```

## Formalization Notes

### Statement Notes & Clarifications for `arXiv:2203.02628v2`

This note records four statement clarifications encountered while formalizing *Target Network and Truncation Overcome the Deadly Triad in $Q$-learning* (`arXiv:2203.02628v2`, `paper.tex`) under standard Lean axioms, together with the verified Lean counterexamples and repairs.

### 1. Theorem B.1: Missing Boundary Guards $1 \le \tau_\alpha$ and $1 \le \max(L_1, L_2)$

- **Compiled source location**: Appendix B.2, Theorem B.1 (`paper.tex`, lines 492–508), reproducing Corollary 2.1 of Chen et al. (2019).
- **Clarification**: Defining $\tau_\alpha = \min\{k \ge 0 : \max_{y \in \mathcal{Y}} \|P^k(y, \cdot) - \nu(\cdot)\|_{\mathrm{TV}} \le \alpha\}$ over $k \ge 0$ without requiring $1 \le \tau_\alpha$, and omitting the normalization assumption $1 \le \max(L_1, L_2)$ (used in Lemma B.2 of Chen et al. (2019) to dominate the linear remainder in $(L_1 \|x^*\|_2 + L_2)$), admits counterexamples satisfying all stated hypotheses (1)–(4):
  1. When $\tau_\alpha = 0$ (achieved by any two-state uniform transition kernel with $\alpha = 1$, $L_1 = L_2 = \kappa = 1$, $x_0 = x^* = 0$), at $k = 1 \ge \tau_\alpha$ the bound predicts $\mathbb{E}[\|x_1 - x^*\|_2^2] \le 0$ whereas the actual mean-square error is $1$.
  2. Even when $\tau_\alpha = 1 \ge 1$ and Conditions (1)–(4) hold, choosing $L_1 = L_2 = \kappa = 1/1000 < 1$ on a symmetric two-state Markov chain with flip probability $1/10000$ and $\alpha = 4999/10000$ produces a strictly larger stationary MSE ($> 7/10$) than the stated right-hand side ($< 7/100$) for large $k$.
- **Verified Lean counterexamples & repair**:
  - `Papers.arxiv_2203_02628.chen2019_tau_zero_counterexample` (`MarkovSA.lean`)
  - `Papers.arxiv_2203_02628.chen2019_small_lip_counterexample` (`MarkovSA.lean`)
  - Repaired in `markovSA_mse_bound_of_mixing_horizon` and `chen2019_cor_2_1` (`MarkovSA.lean`) by adding $1 \le \tau_\alpha$ and $1 \le \max(L_1, L_2)$. Both guards hold automatically in the inner-loop analysis of Algorithm 1 via $\tau = t_\alpha + 1 \ge 1$ and $L_2 = (1 - \gamma)^{-1} > 1$ (`MainTheorem.lean`).

### 2. Proposition 4.2 & Theorem 3.1: Domain of $\mathcal{E}_{\mathrm{approx}}$ ($B_r$ vs. $\mathcal{W} \cap B_r$)

- **Compiled source location**: Section 3.2 (`paper.tex`, line 174), Proposition 4.2 (Eq. (11), lines 390–395), and Appendix B.1 (`paper.tex`, lines 446–465).
- **Clarification**: Section 3.2 defines $\mathcal{E}_{\mathrm{approx}} := \sup_{Q \in \mathcal{W} : \|Q\|_\infty \le r} \|\lceil \mathrm{Proj}_{\mathcal{W}} \mathcal{H}(Q) \rceil_r - \mathcal{H}(Q)\|_\infty$ over $\mathcal{W} \cap B_r$ (`subspaceApproxError`). However, because component-wise truncation $\lceil \cdot \rceil_r$ does not preserve the linear subspace $\mathcal{W}$, the truncated target estimates $\hat{Q}_t = \lceil \Phi \hat{\theta}_t \rceil_r$ lie in $B_r$ (`\|\hat{Q}_t\|_\infty \le r`) without necessarily belonging to $\mathcal{W}$. Consequently, $\|\lceil \mathrm{Proj}_{\mathcal{W}} \mathcal{H}(\hat{Q}_{t-1}) \rceil_r - \mathcal{H}(\hat{Q}_{t-1})\|_\infty$ need not be bounded by `subspaceApproxError`:
  1. **Genuine Algorithm 1 (`alg1TruncQ`) counterexample from $\hat{\theta}_0 = 0$**: On the 2-state, 1-action, 1-feature MDP (`boundaryP`, `boundaryR`, `boundaryPhi`, $\gamma = 3/10$, $r = 10/7$), starting Algorithm 1 at $\hat{\theta}_0 = 0$ with constant stepsize $\alpha = 10^{-13} \le \lambda_{\min}(1 - \gamma)^2 / 130$, $K \ge t_\alpha + 1$, and $T = 3$ outer iterations strictly violates both Proposition 4.2 and Theorem 3.1 when `approxError` is replaced by `subspaceApproxError`.
  2. **Deterministic recurrence and $\hat{\theta}_0 \ne 0$ under $\mathcal{H}(\mathcal{W}) \subseteq \mathcal{W}$**: On the 3-state, 1-action, 2-feature MDP (`outerErrataP`, `outerErrataR`, `outerErrataPhi`, $\gamma = 4/5$, $r = 5$) where $\mathcal{H}(\mathcal{W}) \subseteq \mathcal{W}$ (so `subspaceApproxError = 0` identically), taking $\hat{\theta}_0 = 0$, $\hat{\theta}_1 = (-20, 0)^\top$, and $\hat{\theta}_2 = (\Phi^\top D \Phi)^{-1} \Phi^\top D \mathcal{H}(\hat{Q}_1)$ at $T = 2$ breaks the outer-loop recurrence ($7.4 < 1783/240 \le \|\hat{Q}_2 - Q^*\|_\infty$), and running genuine Algorithm 1 (`alg1TruncQ`) from $\hat{\theta}_0 = (-20, 0)^\top$ at $T = 1$ strictly violates Theorem 3.1 with $E_4 = 0$.
  3. **Spurious fixed point under $\mathcal{H}(\mathcal{W}) \subseteq \mathcal{W}$**: On the 3-state, 2-action, 2-feature MDP (`triadP`, `triadPi`, `triadPhi`, `triadR` given by `(1/10, 9/10, 1/50, 1/50, 3/50, 23/50)` in $[1/50, 9/10]$, $\gamma = 19/20$, $r = 20$) satisfying all standing assumptions and $\mathcal{H}(\mathcal{W}) \subseteq \mathcal{W}$ (`subspaceApproxError = 0`), we still have $0 < \mathcal{E}_{\mathrm{approx}}(B_r)$ and the truncated projected Bellman operator `truncProjBellmanOp` admits a second fixed point `triadQSpurious` ($Q^\dagger \in B_{20}$) satisfying $\|Q^\dagger - Q^*\|_\infty \ge 10$.
- **Verified Lean counterexamples & repairs**:
  - `Papers.arxiv_2203_02628.prop_outer_loop_subspaceApproxError_false_for_alg1` and `Papers.arxiv_2203_02628.thm_main_zero_init_subspaceApproxError_false` (`SubspaceApproxCounterexample.lean`)
  - `Papers.arxiv_2203_02628.subspaceApproxError_outerErrata_eq_zero` and `Papers.arxiv_2203_02628.outerLoopRecurrence_subspaceApproxError_counterexample` (`AlgorithmsAndOuterLoop.lean`)
  - `Papers.arxiv_2203_02628.alg1TruncQ_bellman_complete_nonzero_init_counterexample` and `Papers.arxiv_2203_02628.truncProjBellmanOp_multiple_fixedPoints_of_bellman_complete` (`SubspaceApproxCounterexample.lean`)
  - Repaired in `prop_outer_loop` (`AlgorithmsAndOuterLoop.lean`) and `thm_main_finite_sample_bound` (`MainTheorem.lean`) by taking the supremum over the entire $\ell_\infty$-ball $B_r = \{Q : \|Q\|_\infty \le r\}$ (`approxError`), matching the expression $\sup_{Q:\|Q\|_\infty \le r} \|\lceil \mathrm{Proj}_{\mathcal{W}} \mathcal{H}(Q) \rceil_r - \mathcal{H}(Q)\|_\infty$ later written in Appendix D.1 (`paper.tex`, line 704). Under $\mathcal{W}$-completeness ($\mathcal{H}(\mathcal{W}) \subseteq \mathcal{W}$) alone, `approxError` need not vanish (`triadMDP`), and `alg1TruncQ` from nonzero initialization $\hat{\theta}_0 \ne 0$ can violate the $E_4 = 0$ bound (`outerErrata`), whereas from zero initialization $\hat{\theta}_0 = 0$, `MainTheorem.lean` proves both an all-$T$ finite-horizon bound around $\mathcal{H}^t(0) \in \mathcal{W} \cap B_r$ (`thm_main_zero_init_of_bellman_complete_bound`) and asymptotic convergence to $Q^*$ as $T \to \infty$, then $\alpha \to 0$, then $K \to \infty$ (`thm_main_zero_init_of_bellman_complete_converges`).

### 3. Theorem 3.1 & Appendix B.2 Proof-Step Discrepancy: Constant Stepsize $\alpha$ vs. $\alpha(t_\alpha + 1)$

- **Compiled source location**: Section 3.2, Theorem 3.1 (`paper.tex`, line 179), and Appendix B.2, *Verification of Condition (4)* (`paper.tex`, line 552).
- **Clarification**: Theorem 3.1 (line 179) states the stepsize condition as $\alpha \le \frac{\lambda_{\min}(1 - \gamma)^2}{130}$, whereas the proof step *Verification of Condition (4)* in Appendix B.2 (`paper.tex`, line 552) invokes Theorem B.1 on the inner-loop Markov chain $Y_k = (S_k, A_k, S_{k+1})$ at mixing horizon $\tau = t_\alpha + 1$, which actually requires the stronger Condition (4) inequality $\alpha (t_\alpha + 1) \le \frac{\lambda_{\min}(1 - \gamma)^2}{130}$ whenever $t_\alpha \ge 1$. Despite this gap in the Appendix B.2 proof step, Theorem 3.1 itself remains true as stated: whenever $\alpha (t_\alpha + 1) > \frac{\lambda_{\min}(1 - \gamma)^2}{130}$, the variance term $E_3 = \frac{24 \sqrt{\alpha(t_\alpha + 1)}}{\lambda_{\min}(1 - \gamma)^2}$ already exceeds $\frac{24}{\sqrt{130} \lambda_{\min}^{1/2} (1 - \gamma)} \ge \frac{2}{1 - \gamma} \ge \|\hat{Q}_T - Q^*\|_\infty$ pointwise (using $\lambda_{\min} \le 1$ from $\|\phi(s,a)\|_1 \le 1$), so `thm_main_finite_sample_bound` (`MainTheorem.lean`) is proved verbatim under $\alpha \le \frac{\lambda_{\min}(1 - \gamma)^2}{130}$.

### 4. Theorem 3.1: Total Sample Complexity Dependence on $(1 - \gamma)^{-1}$ and $\log(1/\epsilon)$

- **Compiled source location**: Section 3.2, Theorem 3.1 (`paper.tex`, lines 185–188), and Appendix B.3 (`paper.tex`, lines 596–599).
- **Clarification**: Balancing $E_1, E_2, E_3 \le \epsilon / 3$ in Eq. (1) yields inner-loop sample count $K = \mathcal{O}(\epsilon^{-2} \log^2(1/\epsilon)) \tilde{\mathcal{O}}((1 - \gamma)^{-4})$ and outer-loop iteration count $T = \mathcal{O}(\log(1 / ((1 - \gamma)\epsilon)) / (1 - \gamma))$. Consequently, the total sample count $K T$ scales as $\mathcal{O}(\epsilon^{-2} \log^3(1/\epsilon)) \tilde{\mathcal{O}}((1 - \gamma)^{-5})$ rather than $\mathcal{O}(\epsilon^{-2} \log^2(1/\epsilon)) \tilde{\mathcal{O}}((1 - \gamma)^{-4})$. For $\lambda_{\min} = 1$ and $\|\hat{Q}_0 - Q^*\|_\infty = (1 - \gamma)^{-1}$, enforcing $E_1 + E_2 + E_3 \le \epsilon$ in Eq. (1) implies $K T \ge \frac{576 \gamma}{(1 - \gamma)^5 \epsilon^2} \log\!\left(\frac{2}{(1 - \gamma)^2 \epsilon}\right) \log\!\left(\frac{1}{(1 - \gamma)\epsilon}\right)$.
- **Verified Lean theorems**:
  - `Papers.arxiv_2203_02628.thm_main_sample_complexity` (`MainTheorem.lean`)
  - `Papers.arxiv_2203_02628.thm_main_bound_sample_complexity_lower` (`MainTheorem.lean`)

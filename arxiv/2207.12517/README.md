# Scenario-Based Stochastic MPC for Systems with Uncertain Dynamics

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Francesco Micheli and John Lygeros**, *"Scenario-based Stochastic MPC for systems with uncertain dynamics"*, `arXiv:2207.12517v1` (2022).

## Formalization Notes

The notes below record a statement discrepancy identified while formalizing Francesco Micheli and John Lygeros, *"Scenario-based Stochastic MPC for systems with uncertain dynamics"*, `arXiv:2207.12517v1` (`Scenario_SMPC_for_systems_with_uncertain_dynamics.tex`), together with the formal counterexamples and amended theorems in `Papers/arxiv_2207_12517/`.

---

### 1. Empirical Sample-Average Objective vs. Deterministic / Epigraph Objective in Theorems 2 and 3

#### Source Locations (`arXiv:2207.12517v1`)

- **Section III**: Scenario Program `(7)` (lines 242–247) and Theorem 2 (sample-size bound `(8)`, lines 254–261).
- **Section IV-A**: Scenario Program `(9)` (lines 267–272) and Theorem 3 (sample-size bound `(10)`, lines 275–281).

#### Description of the Discrepancy

In the target chance-constrained finite-horizon optimal control problems `(5)` and `(6)`, the objective is the **expected** cost $\mathbb{E}[\tilde{J}(\Gamma, \Lambda, \vartheta, \boldsymbol{\eta})]$, which is a deterministic convex function $J_0(\Gamma, \Lambda)$ of the $d = m T + m n \frac{(T - 1) T}{2}$ policy variables under Assumption 1. In the sampled Scenario Programs `(7)` and `(9)`, however, the expectation is replaced by the **empirical sample average**
$$
  \frac{1}{N} \sum_{i=1}^N \tilde{J}(\Gamma, \Lambda, \vartheta^i, \boldsymbol{\eta}^i),
$$
and Theorems 2 and 3 assert that when $N$ satisfies the $d$-dimensional binomial tail bound
$$
  \sum_{i=0}^{d-1} \binom{N}{i} \varepsilon^i (1 - \varepsilon)^{N - i} \le \beta
$$
(with $\varepsilon = \varepsilon_1$ in Theorem 2 and $\varepsilon = \varepsilon_1 \varepsilon_2$ in Theorem 3), the unique optimal solution of `(7)` (respectively `(9)`) is feasible for the chance-constrained problem with probability at least $1 - \beta$. (Note also that Theorem 2 in the source text cites Problem `(5)` rather than its known-dynamics specialization `(6)`; `Papers.arxiv_2207_12517.isNestedDynamicsCCFeasible_dirac_iff` bridges the two.)

In standard convex scenario optimization (Calafiore & Campi, *IEEE TAC* 2006; Campi & Garatti, *SIAM J. Optim.* 2008; Calafiore, *SIAM J. Optim.* 2010; Prandini, Garatti & Lygeros, *IFAC* 2012), Helly's theorem bounds the number of support scenarios by $d$ when the objective function $J_0(\Gamma, \Lambda)$ is **deterministic** (independent of the sampled scenarios), or by $d + 1$ when a sample-dependent convex cost $\tilde{J}(\Gamma, \Lambda, \vartheta^i, \boldsymbol{\eta}^i)$ is cast in **epigraph** form $\min_{(\Gamma, \Lambda, t)} t$ subject to $\tilde{J}(\Gamma, \Lambda, \vartheta^i, \boldsymbol{\eta}^i) \le t$ (as noted in the remark preceding Theorem 2 on line 252). When the scenario program instead minimizes the sample average $\frac{1}{N} \sum_{i=1}^N \tilde{J}$ of a strictly convex disturbance-dependent cost whose unconstrained sample-average minimizer varies across scenarios, the optimizer depends on all $N$ cost realizations rather than at most $d$ active constraints, and the $d$-dimensional binomial tail bound can fail.

#### Formal Counterexamples on Genuine LTI MPC Instances

In `Papers/arxiv_2207_12517/ChanceFormulation.lean`, we construct a concrete scalar LTI MPC instance (`n = 1`, `m = 1`, `T = 1`, policy dimension `d = 1`, initial state $x_\tau = 0$) satisfying every standing and local assumption of `arXiv:2207.12517v1`:
- non-constant realizable dynamics $A(\vartheta) = [\pm 1]$, $B(\vartheta) = [1]$ (`Papers.arxiv_2207_12517.counterexA_true_ne_false`, `Papers.arxiv_2207_12517.isRealizableDynamics_counterex`);
- symmetric Rademacher disturbance $\eta_0 \in \{-1, +1\}$ under fair Bernoulli law (`Papers.arxiv_2207_12517.counterexDisturbanceLaw`, `Papers.arxiv_2207_12517.counterexKernel`);
- strictly convex quadratic trajectory cost $J(x_+, u) = x_+^2 + \frac{1}{3} u^2$ and continuous convex state constraint $f(x_+, u) = |x_+| - \frac{3}{2}$, satisfying Assumption 1 (`Papers.arxiv_2207_12517.isConvexMPCAssumption_counterex`);
- universal multisample feasibility and unique global optimizer across all finite scenario pools of size $M \ge 1$ (`Papers.arxiv_2207_12517.counterex_knownSP_feasible_and_unique`, `Papers.arxiv_2207_12517.counterex_uncertainSP_feasible_and_unique`).

For $N = 2$ scenarios, the unique sample-average optimizer is $u^*(\eta^1, \eta^2) = -\frac{3}{8}(\eta^1 + \eta^2)$, which satisfies the chance constraint if and only if $\eta^1 \ne \eta^2$ (probability $\frac{1}{2}$), whereas at joint risk $\varepsilon = \frac{2}{5}$ and confidence parameter $\beta = \frac{9}{25}$ the $d = 1$ binomial tail equals $B(2, 1, \frac{2}{5}) = (1 - \frac{2}{5})^2 = \frac{9}{25} \le \beta$, giving $\frac{1}{2} < \frac{16}{25} = 1 - \beta$:

- **Counterexample to the $d$-dimensional bound in Theorem 2 under `(7)`**: `Papers.arxiv_2207_12517.counterexample_theorem1_sampleAverage` ($\varepsilon_1 = \frac{2}{5}$, $\beta = \frac{9}{25}$), which also verifies that the $(d + 1) = 2$-dimensional epigraph bound $1 - B(2, 2, \frac{2}{5}) = \frac{4}{25} \le \frac{1}{2}$ holds.
- **Counterexample to the $d$-dimensional bound in Theorem 3 under `(9)`**: `Papers.arxiv_2207_12517.counterexample_theorem2_sampleAverage` ($\varepsilon_1 = \frac{9}{20}$, $\varepsilon_2 = \frac{8}{9}$, $\varepsilon_1 \varepsilon_2 = \frac{2}{5}$, $\beta = \frac{9}{25}$), which likewise verifies that the $(d + 1) = 2$-dimensional epigraph bound holds.

#### Amended Theorems Proved in `Papers/arxiv_2207_12517/ScenarioMPC.lean`

Both sharp formulations consistent with the paper's target optimal control problems and epigraph remark are formalized and proved in `Papers/arxiv_2207_12517/ScenarioMPC.lean`:

1. **Deterministic / expected convex policy objective $J_0(\Gamma, \Lambda)$ at support dimension $d = m T + m n \frac{(T - 1) T}{2}$** (matching the expected-cost objective of `(5)` and `(6)`, including the quadratic expected costs `Papers.arxiv_2207_12517.expectedQuadraticPolicyCost` and `Papers.arxiv_2207_12517.bootstrapExpectedQuadraticPolicyCost` in Section V):
   - Theorem 2: `Papers.arxiv_2207_12517.knownDynamicsScenarioMPC_feasible_prob_ge` and `Papers.arxiv_2207_12517.knownDynamicsScenarioMPC_feasible_prob_ge_of_convexOn`.
   - Theorem 3: `Papers.arxiv_2207_12517.uncertainDynamicsScenarioMPC_nested_prob_ge` and `Papers.arxiv_2207_12517.uncertainDynamicsScenarioMPC_nested_prob_ge_of_convexOn` (plus `Papers.arxiv_2207_12517.slackKnownScenarioMPC_prob_ge`, `Papers.arxiv_2207_12517.slackUncertainScenarioMPC_nested_prob_ge`, `Papers.arxiv_2207_12517.benchmarkGTSMPC_prob_ge`, `Papers.arxiv_2207_12517.benchmarkLSSMPC_prob_ge`, and `Papers.arxiv_2207_12517.benchmarkUDSMPC_prob_ge` at $d + 1 = 26$ with slack variable $\sigma$).
2. **Sample-dependent convex trajectory cost $J(\boldsymbol{x}_+, \boldsymbol{u})$ via the $(d + 1)$-dimensional epigraph program**:
   - Theorem 2 (epigraph): `Papers.arxiv_2207_12517.knownDynamicsScenarioMPC_epigraph_prob_ge`.
   - Theorem 3 (epigraph): `Papers.arxiv_2207_12517.uncertainDynamicsScenarioMPC_epigraph_nested_prob_ge`.

## Source & Attribution

- **Title**: *Scenario-based Stochastic MPC for systems with uncertain dynamics*
- **Authors**: Francesco Micheli and John Lygeros (Automatic Control Laboratory, Swiss Federal Institute of Technology (ETH) Zürich)
- **Copyright**: Copyright © 2022 Francesco Micheli and John Lygeros, retained under the Creative Commons license below.
- **Source**: https://arxiv.org/abs/2207.12517 (formalized version: `arXiv:2207.12517v1`, posted 2022-07-25)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is licensed "as-is" and without warranties of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2207_12517.lean` and `Papers/arxiv_2207_12517/*.lean`, together with `README.md`, constitute an AI-generated formalization adapted from `arXiv:2207.12517v1` that translates and formalizes the paper's definitions, algorithms, and theorems in Lean 4 (including statement refinements documented in `## Formalization Notes`). No endorsement by, or affiliation with, the original authors or ETH Zürich is implied.

## Scope & Foundations

Every formalizable mathematical definition, algorithm, sample-complexity bound, and theorem in Sections II–V of `arXiv:2207.12517v1` is proved in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), using **zero custom axioms**, **zero `megatheorem`s**, and **zero open-conjecture assumptions**:

1. **General Convex Scenario Optimization (`PaperLib.Optimization.ScenarioOptimization.{BinomialTail,HellySupport,NestedChance,CampiGaratti}`, namespace `ChanceConstrained`)**:
   Proves the complete distribution-free Campi–Garatti finite-sample feasibility theorem from first principles—including lower binomial and hypergeometric scenario tails, Boolean-cube interval-partition counting, Helly support theory, polytope restriction with simplex convex-roof regularization and finite-curve avoidance, measurable selection of unique convex minimizers without boundedness assumptions, the $(d + 1)$-dimensional epigraph lift, and Markov-kernel reductions from joint to nested chance constraints.
2. **Sample-Average vs. Deterministic/Epigraph Objective Note (`## Formalization Notes`)**:
   In Sections III and IV-A of `arXiv:2207.12517v1`, the sampled Scenario Programs `(7)` and `(9)` write the objective as the sample average $\frac{1}{N} \sum_{i=1}^N \tilde{J}$ of a disturbance-dependent convex cost, whereas the $d$-dimensional binomial tail bound $B(N, d, \varepsilon) \le \beta$ requires a deterministic (sample-independent) convex policy objective $J_0(\Gamma, \Lambda)$ (such as the expected cost $\mathbb{E}[\tilde{J}]$ of the target optimal control problems `(5)` and `(6)`) or a $(d + 1)$-dimensional epigraph reformulation. `ChanceFormulation.lean` proves explicit scalar LTI MPC counterexamples to the $d$-dimensional bound under sample-average objectives, and `ScenarioMPC.lean` proves both sharp formulations (deterministic convex policy costs at dimension $d$ and sample-dependent convex trajectory costs via epigraph programs at dimension $d + 1$).
3. **Section V Numerical Simulation Scope**:
   Figures 1–4 of `arXiv:2207.12517v1` display empirical Monte Carlo distributions over $400$ dataset realizations ($1000$ open-loop rollout tests and $10$-step closed-loop receding-horizon boxplots). All mathematical objects and analytical claims in Section V—the concrete two-state LTI plant, Moore–Penrose least-squares and empirical bootstrap estimators, soft-constrained slack penalty program ($d = 26$, $\rho = 10^5$), exact minimal integer sample thresholds $N = 523$ and $N = 1776$, closed-form expected quadratic policy cost, and unconditional $1 - 10^{-5}$ probabilistic guarantees for `GT-SMPC`, `LS-SMPC`, and `UD-SMPC`—are proved completely.

## Module Architecture & Section Mapping

| Paper Section (`arXiv:2207.12517v1`) | Lean Module | Key Formalized Results (`namespace Papers.arxiv_2207_12517`) |
|:--- |:--- |:--- |
| **Section II**: Problem formulation (Equations `(1)`–`(5)`, Assumption 1) | `Papers/arxiv_2207_12517/DynamicsPolicy.lean`, `Papers/arxiv_2207_12517/PolicyEquivalence.lean`, `Papers/arxiv_2207_12517/ChanceFormulation.lean` | LTI rollout `ltiDisturbanceRollout`, disturbance reconstruction `reconstructDisturbance`, stacked prediction operators `predF`, `predG`, `predH` (`horizonRolloutState_eq_predF_add_predG_add_predH`), policy space `DisturbanceAffinePolicy` with dimension $d = m T + m n \frac{(T-1)T}{2}$ (`finrank_disturbanceAffinePolicy`), Goulart–Kerrigan–Maciejowski state-feedback bijection `disturbanceAffineEquivCausalStateAffine` (`closedLoop_iff_eq_disturbanceAffineRollout`), convexity preservation `convexOn_tildeJ_of_convexOn` and `convexOn_tildef_of_convexOn`, nested chance feasibility `IsNestedDynamicsCCFeasible`, and `IsConvexMPCAssumption`. |
| **Section III**: Background: Scenario MPC with known dynamics (Equations `(6)`–`(8)`, Theorem 2) | `Papers/arxiv_2207_12517/ChanceFormulation.lean`, `Papers/arxiv_2207_12517/ScenarioMPC.lean` | Known-dynamics chance constraint `IsKnownDynamicsCCFeasible`, sampled feasible set `knownScenarioFeasibleSet`, finite-sample guarantees `knownDynamicsScenarioMPC_feasible_prob_ge` and `knownDynamicsScenarioMPC_feasible_prob_ge_of_convexOn` (dimension $d$), epigraph guarantee `knownDynamicsScenarioMPC_epigraph_prob_ge` (dimension $d + 1$), and sample-average counterexample `counterexample_theorem1_sampleAverage`. |
| **Section IV-A**: Uncertain-dynamics scenario program & nested guarantee (Equations `(9)`–`(12)`, Theorem 3) | `Papers/arxiv_2207_12517/ChanceFormulation.lean`, `Papers/arxiv_2207_12517/ScenarioMPC.lean` | Joint-to-nested Markov-kernel reduction `isNestedDynamicsCCFeasible_of_isJointDynamicsCCFeasible`, simultaneous risk splitting `forall_isNestedDynamicsCCFeasible_of_isJointDynamicsCCFeasible`, finite-sample nested guarantees `uncertainDynamicsScenarioMPC_nested_prob_ge`, `uncertainDynamicsScenarioMPC_nested_prob_ge_of_convexOn`, `uncertainDynamicsScenarioMPC_epigraph_nested_prob_ge`, `uncertainDynamicsScenarioMPC_risk_splitting_prob_ge`, and sample-average counterexample `counterexample_theorem2_sampleAverage`. |
| **Section IV-B**: Scenarios construction (Algorithm 4) | `Papers/arxiv_2207_12517/IdentificationBootstrap.lean`, `Papers/arxiv_2207_12517/ScenarioMPC.lean` | Horizon residual reconstruction `reconstructHorizonDisturbance`, Markov kernel `historicalResidualKernel`, sequential sampler `algo1SequentialSample`, exact semidirect-product pushforward `map_algo1SequentialSample_pi`, ground-truth disturbance recovery `historicalResidualKernel_apply_true_param`, and end-to-end nested MPC guarantee `algo1SequentialSample_nested_prob_ge`. |
| **Section IV-C**: Computational complexity ($\tilde{N}$ and sub-diagonal $\Lambda$) | `Papers/arxiv_2207_12517/DynamicsPolicy.lean`, `Papers/arxiv_2207_12517/ChanceFormulation.lean`, `Papers/arxiv_2207_12517/ScenarioMPC.lean` | Explicit sample-complexity bound `nestedSampleComplexityBound` ($\tilde{N} = \frac{2}{\varepsilon_1 \varepsilon_2}(d + \ln \frac{1}{\beta})$), `uncertainDynamicsScenarioMPC_of_nestedSampleComplexityBound_le`, sub-diagonal policy submodule `subdiagPolicySubmodule` of dimension $m T + m n (T - 1)$ (`finrank_subdiagPolicySubmodule`), and `subdiagScenarioMPC_nested_prob_ge`. |
| **Section V**: Numerical example (Equation `(13)`, Algorithm 5, `UD-SMPC`, `LS-SMPC`, `GT-SMPC`) | `Papers/arxiv_2207_12517/IdentificationBootstrap.lean`, `Papers/arxiv_2207_12517/SlackFormulation.lean`, `Papers/arxiv_2207_12517/SampleCountBounds.lean`, `Papers/arxiv_2207_12517/SlackBenchmark.lean`, `Papers/arxiv_2207_12517/ScenarioMPC.lean` | Least-squares identification `ltiLeastSquaresEstimator` and bootstrap law `bootstrapLTIParameterLaw` (`map_algo2BootstrapEstimators_pi_uniformOn`), soft-constrained slack program `slackPolicyDomain` ($d = 26$), `slackPenalizedObj`, `existsUnique_isMinOn_slackPenalizedObj`, closed-form expected quadratic cost `expectedQuadraticPolicyCost_eq_meanSquareQuadraticPolicyCost` and `bootstrapExpectedQuadraticPolicyCost`, exact minimal sample counts `isLeast_benchmark_known_sample_523` ($N = 523$) and `isLeast_benchmark_ud_sample_1776` ($N = 1776$), and unconditional $1 - 10^{-5}$ guarantees `benchmarkGTSMPC_prob_ge`, `benchmarkLSSMPC_prob_ge`, `benchmarkLSSMPC_canonicalExcitation_prob_ge`, and `benchmarkUDSMPC_prob_ge`. |

## Verification

Build and audit the reusable scenario-optimization leaves and paper umbrella from the repository root:

```bash
lake build --no-ansi -q PaperLib.Optimization.ScenarioOptimization.BinomialTail \
  PaperLib.Optimization.ScenarioOptimization.HellySupport \
  PaperLib.Optimization.ScenarioOptimization.NestedChance \
  PaperLib.Optimization.ScenarioOptimization.CampiGaratti \
  Papers.arxiv_2207_12517
lake exe runLinter --no-build PaperLib.Optimization.ScenarioOptimization.BinomialTail \
  PaperLib.Optimization.ScenarioOptimization.HellySupport \
  PaperLib.Optimization.ScenarioOptimization.NestedChance \
  PaperLib.Optimization.ScenarioOptimization.CampiGaratti \
  Papers.arxiv_2207_12517
lake exe axioms --module PaperLib.Optimization.ScenarioOptimization.CampiGaratti
lake exe axioms --module Papers.arxiv_2207_12517
```

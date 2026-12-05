# Formalization of *Model Predictive Control of Spreading Processes via Sparse Resource Allocation* (`arXiv:2210.15798v1`)

## Source & Attribution

- **Title**: *Model Predictive Control of Spreading Processes via Sparse Resource Allocation*
- **Author(s)**: Ruigang Wang, Armaghan Zafar, Ian R. Manchester
- **Copyright**: Copyright © 2022 Ruigang Wang, Armaghan Zafar, Ian R. Manchester (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.15798 (`arXiv:2210.15798v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (including `## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a Lean 4 formalization of the mathematical model, dynamic-programming relaxation, structural optimality properties, exponential cone program (ECP) reformulations, and closed-loop recursive feasibility and Lyapunov stability theory of Wang, Zafar, and Manchester (`arXiv:2210.15798v1`), together with explicit finite-network witnesses and sharp repairs for three subtleties documented under `## Formalization Notes`.

## Module Map

- **`Papers/arxiv_2210_15798.lean`**: Public entry point re-exporting all modules in `namespace Papers.arxiv_2210_15798`.
- **`Papers/arxiv_2210_15798/Model.lean`**:
  - Elementwise matrix and vector orderings (`EntrywiseLe`, `EntrywiseLt`, `VecLe`, `VecLt`, `Introduction.tex:19`).
  - Euler-forward discrete-time nonlinear and linearized SIS spreading dynamics (`sysMatrix`, `nlMatrix`, `nlStep`, `nlTraj`, `linTraj`, `problem.tex`, `eq:sys`–`eq:AB`), unit-cube invariance (`nlTraj_mem_unitCube`), and linear trajectory domination (`nlTraj_le_linTraj`, `eq:sys-lin`).
  - Infinite-horizon discounted outbreak risk (`risk`, `partialRisk`, `eq:risk`).
  - Logarithmic resource allocation model and exponential inverse map (`resourceAlloc`, `resourceCost`, `applyResource`, `applyResource_fst`, `applyResource_snd`, `eq:resource`), inverse identities (`applyResource_resourceAlloc`, `resourceAlloc_applyResource`), and telescoping additivity (`resourceAlloc_add`, `resourceCost_add`).
  - Non-convex optimal control problem (`IsOcpFeasible`, `eq:ocp`) and dynamic-programming convex relaxation (`IsBellmanSuperharmonic`, `riskBound`, `regRiskBound`, `IsRelaxedOcpFeasible`, `IsRelaxedOcpOptimal`, `eq:cond-p-k`, `eq:dp`).
- **`Papers/arxiv_2210_15798/RelaxedOcp.lean`**:
  - **Proposition 1** (`prop1_risk_le_riskBound`, `prop1_risk_le_riskBound_ocp`, `theory.tex:8–17`, `proof.tex:5–29`): Bellman superharmonicity yields summability of the discounted risk series and the upper bound `riskBound p x(0)` on the nonlinear infinite-horizon risk for any admissible tail-non-increasing rate sequence (and in particular for tail-constant OCP policies).
  - **Proposition 2** (`prop2_bellman_eq`, `theory.tex:39–45`, `proof.tex:31–60`): every globally optimal priority vector sequence satisfies Bellman's equation with equality.
  - **Proposition 3** (`prop3_strict_monotone`, `theory.tex:47–53`, `proof.tex:62–134`): before reaching the lower rate bound, optimal transition matrices and priority vectors decrease strictly elementwise at every step.
  - **Proposition 4** (`prop4_all_in_policy`, `theory.tex:55–60`, `proof.tex:135–159`): whenever the single-step budget cannot reach the lower rate bound in one step, the optimal controller allocates the full budget `\overline{\Gamma}` at the initial step.
- **`Papers/arxiv_2210_15798/ExponentialCone.lean`**:
  - Log-sum-exp and exponential-cone duality (`logSumExp_le_zero_iff_exists_expCone`, `bellman_logSumExp_iff_expCone`) built on `ProperCone.exponentialCone` and `Finset.logSumExp`.
  - Equivalence between the relaxed OCP (`eq:dp`) and the exponential cone program (`eq:ecp_formulation`, `theory.tex:97–125`): `relaxedOcp_to_ecp_feasible`, `ecp_to_relaxedOcp_feasible`, `ecp_optimal_iff_relaxedOcp_optimal`, and explicit `ProperCone.exponentialCone` membership (`ecp_feasible_expCone_form`).
  - Stabilizing rate set `stabilizingSet` (`\mathcal{A}`, `eq:CA`) and exponential cone program for computing `\Gamma_M` (`IsGammaMEcpFeasible`, `gammaMEcp_box_iff_admissible`, `gammaMEcp_mem_stabilizingSet`, `exists_isGammaMEcpFeasible_of_mem_stabilizingSet`, `gammaMEcp_feasible_expCone_form`, `eq:Gamma-M-1`–`eq:Gamma-M-2`, `theory.tex:127–144`).
- **`Papers/arxiv_2210_15798/SpectralResolvent.lean`**:
  - **Assumption 1** (`SatisfiesAssumption1`, `satisfiesAssumption1_iff`, `asmp:1`), entrywise spectral-radius monotonicity and scalar homogeneity (`realSpectralRadius_le_of_entrywiseLe`, `realSpectralRadius_smul`), nonnegative Neumann resolvent `(I - \alpha A)^{-1} = \sum_{k=0}^\infty (\alpha A)^k` (`inv_one_sub_smul_nonneg`, `inv_one_sub_smul_mono`), and finiteness of the discounted outbreak risk (`linRisk_finite_of_assumption1`, `theory.tex:64–71`).
  - **Assumption 2** (`SatisfiesAssumption2`, `satisfiesAssumption2_iff`, `asmp:2`), convexity of `\mathcal{A}` and `\Gamma(\overline{A}, \cdot)` (`stabilizingSet_convex`, `resourceCost_convexOn_stabilizingSet`, `rem:1`), forward invariance (`stabilizingSet_forward_invariant`), and strict Lyapunov condition `C - (1 - \alpha) C (I - \alpha A)^{-1} > 0` (`stabilizingSet_lyapunov_pos`, `eq:stability`, `theory.tex:73–95`, `proof.tex:182–190`).
- **`Papers/arxiv_2210_15798/ClosedLoopStability.lean`**:
  - Closed-loop MPC rollout (`ClosedLoopMpcRun`, `IsClosedLoopMpcRun`, `isClosedLoopMpcRun_iff`), initial feasibility (`initial_relaxedOcp_feasible`), one-step shift recursive feasibility (`recursive_feasibility_step`), and **Theorem 1** (`thm1_recursive_feasibility_and_stability`, `thm:1`, `theory.tex:88–91`, `proof.tex:160–206`) proving recursive feasibility, finite-time arrival at `(\underline{\beta}, \overline{\delta}) \in \mathcal{A}` (`closedLoop_eq_low_of_ge`, `closedLoop_mem_stabilizingSet_of_ge`, `closedLoop_p0_eq_resolvent_of_eq_low`), and unconditional strict decrease of both `\bar{R}_\epsilon` and the unregularized risk bound `\bar{R}` for all `k \ge \lceil \Gamma(\overline{A}, \underline{A}) / \overline{\Gamma} \rceil`.
  - Minimum stabilizing resource characterization and bounds (`gammaM`, `gammaM_def`, `stabilizationStep`, `stabilizationStep_def`, `gammaM_nonneg_and_le_resourceCost`, `gammaM_le_of_isGammaMEcpFeasible`, `gammaM_eq_sInf_ecp`, `stabilizationStep_le_ceil_resourceCost`) and general inside-`\mathcal{A}` one-step Lyapunov decrease (`closedLoop_lyapunov_decrease_of_stabilizing`).
- **`Papers/arxiv_2210_15798/Witnesses.lean`**:
  - Unconditional non-degenerate two-node joint-hypothesis witness (`nonvacuous_mpc_instance`) satisfying `IsValidRateBounds`, `SatisfiesAssumption1`, `SatisfiesAssumption2`, `IsGammaMEcpFeasible`, `IsEcpOptimal`, and a multi-step `IsClosedLoopMpcRun` starting from `(\overline{\beta}, \underline{\delta})` with active budget strictly below full-stabilization cost.
- **`Papers/arxiv_2210_15798/Errata.lean`**:
  - Compiling finite-network counterexamples under standard Lean axioms documenting three subtleties in `arXiv:2210.15798v1` (summarized below).

## Formalization Notes

Three mathematical statements or proof steps in the compiled source of `arXiv:2210.15798v1` admit finite-network counterexamples under all stated hypotheses; each is paired with a verified counterexample under standard Lean axioms in `Papers/arxiv_2210_15798/Errata.lean` and a sharp repaired theorem in the main development:

1. **Unit-cube invariance under column-sum vs. row-sum bounds (`problem.tex:25`, `arXiv:2210.15798v1`)**:
   - The preprint assumes $h \delta_j \le 1$ and the column-sum bound $h \sum_{i=1}^n \beta_{ij} < 1$ for all $j \in \mathcal{V}$, and states that $x(0) \in [0, 1]^n \Rightarrow x(k) \in [0, 1]^n$. Because node $i$'s infection inflow sums over row $i$ ($\sum_j \beta_{ij} x_j$), an asymmetric directed graph can satisfy every column-sum bound while row $0$ exceeds $1$.
   - **Counterexample**: `Papers.arxiv_2210_15798.erratum1_column_sum_leaves_unitCube` constructs a 3-node directed network ($\mathcal{E} = \{(0, 1), (0, 2)\}$, $h = 1$, $\delta_i = 1/10$, $\beta_{01} = \beta_{02} = 4/5$, $x(0) = (0, 1, 1)$) satisfying all stated bounds where $x_0(1) = 8/5 \notin [0, 1]$.
   - **Repair**: `IsValidRateBounds` in `Model.lean` uses the row-sum condition $h \sum_j \overline{\beta}_{ij} \le 1$, under which `nlStep_mem_unitCube` and `nlTraj_mem_unitCube` prove invariance of $[0, 1]^n$.

2. **Policy-shift step for the unregularized risk bound under $\epsilon$-regularization (`theory.tex:89`, `proof.tex:200–201`, `arXiv:2210.15798v1`)**:
   - In proving $\bar{R}(x(k)) > \bar{R}(x(k+1))$ for $A^*(0|k) \in \mathcal{A}$, `proof.tex:200–201` invokes optimality of the shifted policy at step $k+1$ to deduce $p^*(0|k+1) x(k+1) \le p^*(1|k) x(k+1)$. Because the relaxed OCP (`eq:dp`) minimizes the regularized objective $\bar{R}_\epsilon(p, x) = p(0) x + \epsilon \sum_i p_i(0)$ with $\epsilon > 0$, optimality instead yields $\bar{R}(x(k+1)) - p^*(1|k) x(k+1) \le \epsilon (\sum_i p^*_i(1|k) - \sum_i p^*_i(0|k+1))$ (`Papers.arxiv_2210_15798.regRiskBound_le_iff_riskBound_sub_le`), which permits $p^*(0|k+1) x(k+1) > p^*(1|k) x(k+1)$ when the optimal policy reallocates budget across nodes as $x$ changes.
   - **Counterexample**: `Papers.arxiv_2210_15798.erratum2_optimal_policy_shift_fails_unregularized` constructs a 2-node horizon-$L=2$ instance satisfying `IsValidRateBounds`, `SatisfiesAssumption1`, `SatisfiesAssumption2`, and `(β_0 0, δ_0 0) ∈ stabilizingSet`, with consecutive globally optimal solutions (`IsRelaxedOcpOptimal` at $k = 0$ and $k = 1$) where $p^*(1|0) x(1) = 11/237 < 2/43 = p^*(0|1) x(1)$.
   - **Repair**: `closedLoop_lyapunov_decrease_of_stabilizing` proves unconditional strict decrease of $\bar{R}_\epsilon$ and the exact discrete Lyapunov inequality for $\bar{R}$ whenever $A^*(0|k) \in \mathcal{A}$, and once $k \ge \lceil \Gamma(\overline{A}, \underline{A}) / \overline{\Gamma} \rceil$ (see Note 3), `closedLoop_eq_low_of_ge` and `closedLoop_p0_eq_resolvent_of_eq_low` force $p^*(0|k+1) = p^*(0|k) = C(I - \alpha \underline{A})^{-1}$, so `thm1_recursive_feasibility_and_stability` establishes unconditional strict decrease of both $\bar{R}_\epsilon$ and the unregularized risk bound $\bar{R}(x(k+1)) < \bar{R}(x(k))$.

3. **Resource threshold $K = \lceil \Gamma_M / \overline{\Gamma} \rceil$, membership in $\mathcal{A}$, and Theorem 1's risk-bound decrease (`theory.tex:89`, `proof.tex:192–196`, `arXiv:2210.15798v1`)**:
   - Defining $\Gamma_M = \inf_{A \in \mathcal{A}} \Gamma(\overline{A}, A)$ and $K = \lceil \Gamma_M / \overline{\Gamma} \rceil$, `proof.tex:194` infers $A^*(0|k) \in \mathcal{A}$ for $k \ge K$ from $\Gamma(\overline{A}, A^*(0|k)) = (k+1)\overline{\Gamma} > \Gamma_M$, and `theory.tex:89` (`thm:1`) concludes $\bar{R}(x(k)) > \bar{R}(x(k+1))$ for all $k \ge K$ and $x(k) \gneqq 0$. Even under uniform weights $W_{ij} = 1$, an optimal closed-loop MPC controller can allocate all available budget at steps $k = 0, \dots, K$ onto high-cost nodes already satisfying the stabilizing inequality while leaving a spreading edge outside $\mathcal{A}$, causing $\bar{R}(x(k+1)) > \bar{R}(x(k))$ at $k = K$.
   - **Counterexample**: `Papers.arxiv_2210_15798.erratum3_thm1_riskBound_increases_at_K` constructs a 3-node directed network ($\mathcal{E} = \{(0, 1)\}$, uniform weights $W_{ij} = 1$, $h = 1$, $\alpha = 9/10$, $\epsilon = 1/100$, $\overline{\Gamma} = \log 16$, $L = 1$, $c = (100, 1, 10^8)$, $x_0 = (0, 10^{-4}, 0)$) satisfying `IsValidRateBounds`, `SatisfiesAssumption1`, and `SatisfiesAssumption2`, together with a full closed-loop optimal trajectory `IsClosedLoopMpcRun` starting from $(\overline{\beta}, \underline{\delta})$ where $K = \mathrm{stabilizationStep} = 1$, yet at $k = 1 \ge K$ we have $x(1) \gneqq 0$, $(A^*(0|1)) \notin \mathcal{A}$, and $\bar{R}(x(1)) < \bar{R}(x(2))$.
   - **Repair**: `closedLoop_eq_low_of_ge`, `closedLoop_mem_stabilizingSet_of_ge`, and `thm1_recursive_feasibility_and_stability` prove non-circular recursive feasibility (`initial_relaxedOcp_feasible` and `recursive_feasibility_step`), finite-time arrival at $(\underline{\beta}, \overline{\delta}) \in \mathcal{A}$, and unconditional strict decrease of both $\bar{R}_\epsilon$ and $\bar{R}$ for all $k \ge \lceil \Gamma(\overline{A}, \underline{A}) / \overline{\Gamma} \rceil$.

## Scope Notes

- All formal definitions, propositions, remarks, and Theorem 1 (with the three source-threshold/bound subtleties counterexampled and sharply repaired under `## Formalization Notes`) in Sections I–III and the Proofs section (`Introduction.tex`, `problem.tex`, `theory.tex`, `proof.tex`) of `arXiv:2210.15798v1` are formalized.
- Section IV (`example.tex`) presents a 1,000-node numerical wildfire simulation benchmark (`Figs. 1–3`) with no formal mathematical theorems.

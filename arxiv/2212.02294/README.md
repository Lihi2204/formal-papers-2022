# Log-Domain Interior-Point Methods for Convex Quadratic Programming (`arXiv:2212.02294`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Log-domain interior-point methods for convex quadratic programming*
- **Author(s)**: Frank Permenter
- **Copyright**: Copyright © 2022 Frank Permenter (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.02294 (`arXiv:2212.02294v1`, initial submission 2022-12-05); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all mathematical definitions, assumptions, lemmas, propositions, and theorems in Frank Permenter, *"Log-domain interior-point methods for convex quadratic programming"* (`arXiv:2212.02294`, version `2022-12-05`), including the damped barrier log-domain update identities in Section 4.3 (*Computational comparison*). Table 1 in Section 4.3 reports only empirical iteration counts on randomly generated quadratic programs and is omitted from the formal proof development.

All declarations live in `namespace Papers.arxiv_2212_02294` and state quadratic program feasibility, optimality, and KKT conditions on the shared canonical definitions in `PaperLib.Optimization.NonlinearProgramming.QuadraticProgram`.

## Module & Theorem Map

| Source Reference | Module | Key Lean 4 Declarations (`Papers.arxiv_2212_02294.*`) |
|:--- |:--- |:--- |
| Section 1 | `Papers/arxiv_2212_02294/NewtonStep.lean` | `IsRegularQP`, `IsCentralPathPoint`, `isCentralPathPoint_zero_iff_isQPKKT` |
| Section 2 | `Papers/arxiv_2212_02294/NewtonStep.lean` | `vecExp`, `scalingDiag`, `IsLogCentralPathPoint`, `IsNewtonDirection`, `posDef_normalSystem`, `newtonPoint`, `newtonDir`, `isNewtonDirection_iff_eq` |
| Section 2 ( existence/uniqueness/continuity) | `Papers/arxiv_2212_02294/CentralPath.lean` | `logBarrierPotential`, `exists_logCentralPathPoint`, `unique_logCentralPathPoint`, `centeredPoint`, `centeredPrimal`, `continuousOn_centeredPoint` |
| Section 2 & Section 3.1 | `Papers/arxiv_2212_02294/Divergence.lean` | `divergence`, `centeredDivergence`, `centeredDivergenceGrad`, `centeredDivergenceHessian`, `hasFDerivAt_centeredDivergence`, `hasFDerivAt_centeredDivergenceGrad`, `posSemidef_half_centeredDivergenceHessian_sub_one`, `strongConvexOn_centeredDivergence`, `quadScaling`, `quadScalingInv`, `norm_sq_le_divergence_le_quadScaling` |
| Sections 2.1–2.2 | `Papers/arxiv_2212_02294/DivergenceConvergence.lean` | `deriv_lineDivergence_zero_le`, `secondDeriv_lineDivergence_le`, `sSup_secondDeriv_lineDivergence_le`, `dampedStepAlpha`, `lineDivergence_inv_alpha_lt`, `lineDivergence_one_le_of_alpha_eq_one`, `dampedNewtonStep`, `tendsto_dampedNewtonIter_centeredPoint` |
| Section 2.3 | `Papers/arxiv_2212_02294/DivergenceConvergence.lean` | `norm_newtonDir_sq_le`, `fullNewtonIter`, `fullNewtonIter_quadratic_conv` |
| Section 3.1 | `Papers/arxiv_2212_02294/ShortStep.lean` | `divergence_centeredPoint_le`, `shortStep`, `shortStepSteps_spec`, `shortStep_complexity_and_accuracy`, `exists_shortStep_params` |
| Section 3.2 | `Papers/arxiv_2212_02294/Algorithms.lean` | `primalDualFeasible_of_norm_newtonDir_le_one`, `qpObj_suboptimality_of_norm_newtonDir_le_one`, `longStepMuUpdate`, `exists_isQPPrimalOpt_of_isRegularQP`, `longStep_terminates_and_suboptimal`, `longStep_terminates_and_le_optVal`, `exists_newtonDir_affine_decomp`, `norm_affine_newtonDir_le_one_iff`, `leastSquaresMu`, `leastSquaresMu_spec` |
| Sections 4.1–4.3 & witnesses | `Papers/arxiv_2212_02294/BarrierComparison.lean` | `IsPrimalBarrierOpt`, `IsPrimalBarrierStep`, `primalBarrierStep_eq_newtonDir`, `dampedPrimalBarrier_eq_log_update`, `IsDualBarrierOpt`, `IsDualBarrierStep`, `dualBarrierStep_eq_newtonDir`, `dampedDualBarrier_eq_log_update`, `barrierStep_pos_of_norm_le_sub`, `barrierStep_log_arg_pos_of_norm_le_sub`, `exists_regularQP_witness_fin2_fin3`, `exists_primalDualBarrierStep_witness`, `exists_empty_longStep_feasibleMu_set`, `errata_unclamped_longstep_sInf_zero` |

## Non-Vacuity & Formalization note Note

- **Joint Non-Vacuity**:
  - `exists_regularQP_witness_fin2_fin3` in `Papers/arxiv_2212_02294/BarrierComparison.lean` constructs a non-degenerate 2-variable, 3-inequality convex quadratic program with strictly positive-definite quadratic cost matrix $W = \operatorname{diag}(2, 1) \succ 0$ (full rank 2, $W \neq 0$), strict primal feasibility, bounded sublevel sets, and positive-definite normal system $A^\top A + W \succ 0$, inhabiting `IsRegularQP`.
  - `exists_primalDualBarrierStep_witness` in `Papers/arxiv_2212_02294/BarrierComparison.lean` inhabits `IsRegularQP`, `IsPrimalBarrierStep`, and `IsDualBarrierStep` jointly at a non-centered point (`newtonDir W c A b v μ ≠ 0`).
  - `exists_shortStep_params` in `Papers/arxiv_2212_02294/ShortStep.lean` inhabits all parameter hypotheses of `shortStep_complexity_and_accuracy` for any nonempty constraint index type and `0 < μ₀`, `0 < μf`.
  - `exists_empty_longStep_feasibleMu_set` in `Papers/arxiv_2212_02294/BarrierComparison.lean` constructs a regular QP and point $v$ where $\{ \mu' > 0 : \|d(v, \mu')\|_\infty \le 1 \} = \emptyset$, showing the empty-set branch of `longStepMuUpdate` is genuinely inhabited.
- **Note**: See `## Formalization Notes` for the boundary clamping needed in the `longstep` $\mu$-update (, right).

## 1. Boundary Clamping in the `longstep` Barrier-Parameter Update

- **Source location**: `arXiv:2212.02294` (submitted 2022-12-05), Section 3, Figure 1 (, right, `longstep` algorithm), line 3 of the `while` loop (`main.tex`, line 650).
- **Statement in source**: At each iteration of `longstep` (with input $\mu_0 > \mu_f > 0$), the barrier parameter is updated via
  $$\mu \leftarrow \min\bigl(\mu,\; \inf \{ \mu' > 0 : \|d(v, \mu')\|_\infty \le 1 \}\bigr),$$
  with the convention $\inf \emptyset = +\infty$ (keeping $\mu$ unchanged when no $\mu' > 0$ satisfies $\|d(v, \mu')\|_\infty \le 1$, as noted at `main.tex`, lines 779–781).
- **Note**: When $\|d(v, \mu')\|_\infty \le 1$ holds for arbitrarily small $\mu' > 0$, the set $S = \{ \mu' > 0 : \|d(v, \mu')\|_\infty \le 1 \}$ is nonempty and satisfies $\inf S = 0 \notin (0, \infty)$. In that case the unclamped update sets $\mu \leftarrow \min(\mu, 0) = 0$, leaving the domain $\mu > 0$ (where $d(v, \mu)$ is defined via $\sqrt{\mu}^{-1}$) and violating the invariant $\|d(v_i, \mu_i)\|_\infty \ge 1$ used in the termination proof of Theorem 3.2 (, `main.tex`, line 848).
- **Counterexample in Lean**: `Papers.arxiv_2212_02294.errata_unclamped_longstep_sInf_zero` in `Papers/arxiv_2212_02294/BarrierComparison.lean` exhibits the one-variable regular QP $\min \{ \frac{1}{2} x^2 : x \ge 0 \}$ ($W = [1]$, $c = [0]$, $A = [1]$, $b = [0]$) initialized at $v_0 = [0]$. For every $\mu' > 0$, $x(0, \mu') = [\sqrt{\mu'}]$ solves the Newton system with $d(0, \mu') = [0]$, so $\{ \mu' > 0 : \|d(v_0, \mu')\|_\infty \le 1 \} = (0, \infty)$ and $\inf \{ \mu' > 0 : \|d(v_0, \mu')\|_\infty \le 1 \} = 0$.
- **Formalized statement**: Keeping $\mu$ unchanged when $S = \emptyset$ (faithful to $\inf \emptyset = +\infty$, with the empty-set case witnessed by `Papers.arxiv_2212_02294.exists_empty_longStep_feasibleMu_set`) and clamping the nonempty infimum below at the target tolerance $\mu_f > 0$,
  $$\mu \leftarrow \begin{cases} \max\bigl(\mu_f,\; \min(\mu, \inf S)\bigr) & \text{if } S \neq \emptyset, \\ \mu & \text{if } S = \emptyset \end{cases}$$
  (`Papers.arxiv_2212_02294.longStepMuUpdate` in `Papers/arxiv_2212_02294/Algorithms.lean`), preserves $\mu_i \ge \mu_f > 0$ at every step, guarantees $\|d(v_i, \mu_i)\|_\infty = 1$ whenever $\mu_f < \mu_{i+1} < \mu_i$, and restores Theorem 3.2 (`Papers.arxiv_2212_02294.longStep_terminates_and_suboptimal` and `longStep_terminates_and_le_optVal`) unconditionally for all $\beta \in [1/2, 1)$ and $\mu_0 > \mu_f > 0$.

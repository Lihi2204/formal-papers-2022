# A regularized Newton method for $\ell_q$-norm composite optimization problems

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yuqia Wu, Shaohua Pan, and Xiaoqi Yang,
*"A regularized Newton method for $\ell_q$-norm composite optimization problems"*,
`arXiv:2203.02957v2` (2022).

## Source & Attribution

- **Title**: *A regularized Newton method for $\ell_q$-norm composite optimization problems*
- **Author(s)**: Yuqia Wu, Shaohua Pan, Xiaoqi Yang
- **Copyright**: Copyright © 2022 Yuqia Wu, Shaohua Pan, Xiaoqi Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.02957v2 (`arXiv:2203.02957v2`); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This development formalizes all mathematical definitions, remarks, lemmas, propositions,
corollaries, theorems, and Example 1 in Sections 1–4 of `HpgSRN.tex` (`arXiv:2203.02957v2`),
together with an unconditional non-degenerate quadratic witness jointly inhabiting all Section 4
hypotheses. Section 5 of the paper consists solely of numerical experiments and tables, which
are outside mathematical proof scope.

The paper analyzes a hybrid proximal-gradient subspace regularized Newton method (`HpgSRN`,
Algorithms 1–2) for the nonconvex, non-Lipschitz composite problem
$$\min_{x \in \mathbb{R}^n} F(x) := f(Ax) + \lambda \|x\|_q^q, \qquad q \in (0, 1),\ \lambda > 0,$$
where $f : \mathbb{R}^m \to \mathbb{R}$ is $C^2$ and bounded below with locally Lipschitz Hessian
(Assumption 1).

## Module Structure

All declarations reside in `namespace Papers.arxiv_2203_02957` and are re-exported from
`Papers/arxiv_2203_02957.lean`.

| Module | Contents |
|---|---|
| `Papers/arxiv_2203_02957/Defs.lean` | Objective $F(x) = f(Ax) + \lambda \|x\|_q^q$, subspace restriction/embedding $F_S$, prox map, critical / $L$-stationary / $\varepsilon$-$L$-stationary points (Def. 2.4), subspace Hessian and regularized Hessian $G_k$, Algorithms 1–2 (`IsPGBacktrackingStep`, `SwitchingCondition`, `HpgSRNSequence`), Assumption 2 (`CurveRatioCondition`), eq. (3.7) (`DirectionControlCondition`), and $\mathcal{U}^*$ (`secondOrderStationarySub`). |
| `Papers/arxiv_2203_02957/SubdiffKL.lean` | Subdifferentials and regularity of $F$ (Lemma 2.3), $L$-stationarity vs. criticality (Remark 2.1), subspace smoothness and uniform derivative bounds (Lemma 2.5), and KL exponent $1/2$ equivalence and uniformization (Proposition 2.7). |
| `Papers/arxiv_2203_02957/AlgorithmProps.lean` | Proximal thresholding bound (Lemma 2.2), PG backtracking well-posedness and stopping (Remarks 3.1, 3.2(a)), descent and cluster-set properties (Lemma 3.1), uniform second-derivative lower bound (Lemma 3.2), switching condition and step-size bounds (Lemma 3.3), and bounded gap / infinitude of $\mathcal{K}_2$ (Corollary 3.4). |
| `Papers/arxiv_2203_02957/NewtonBounds.lean` | Regularized Hessian positive definiteness and Armijo well-posedness (Remark 3.2(c)), gradient and Newton direction bounds (Lemma 4.1), and local Hessian Lipschitzness and Armijo step-size lower bound (Lemma 4.2). |
| `Papers/arxiv_2203_02957/ObjectiveConvergence.lean` | Outer semicontinuity of prox-gradient map (Def. 2.1), sufficient decrease and $L$-stationarity of cluster points (Lemma 4.3), subdifferential distance bound and vanishing gradients/directions (Lemma 4.4), eventual support identification and $\mathcal{K}_2$ membership (Lemma 4.5), and $Q$-linear convergence of $\{F(x^k)\}$ under KL exponent $1/2$ (Proposition 4.6). |
| `Papers/arxiv_2203_02957/DirectionControl.lean` | Sufficiency of the direction-control condition (3.7) for Assumption 2 (Lemma 4.10). |
| `Papers/arxiv_2203_02957/IterateConvergence.lean` | Finite-length summability and global convergence to an $L$-stationary point (Theorem 4.7(i)), $R$-linear iterate convergence under KL exponent $1/2$ (Theorem 4.7(ii)), projection onto $\mathcal{U}^*$, and regularization bound $\zeta_k \le c_H \mathrm{dist}(u^k, \mathcal{U}^*)$ (Lemma 4.8). |
| `Papers/arxiv_2203_02957/SuperlinearConvergence.lean` | Self-contained Ueda–Yamashita step bounds and $Q$-superlinear convergence of order $1 + \sigma$ under local error bound and $\nabla^2 F_{S_*}(u^*) \succeq 0$ (Theorem 4.9). |
| `Papers/arxiv_2203_02957/Example.lean` | One-dimensional example satisfying Assumption 2 while failing the direction-control condition (3.7) (Example 1). |
| `Papers/arxiv_2203_02957/NonVacuity.lean` | Unconditional non-degenerate quadratic witness jointly satisfying Assumptions 1–2, KL exponent $1/2$, local error bound, positive definite subspace Hessian, and all `HpgSRNSequence` invariants. |

## Paper-to-Lean Result Map

| Paper item (`HpgSRN.tex`) | Lean declaration (`Papers.arxiv_2203_02957.*`) |
|---|---|
| Definition 2.1 (outer semicontinuity) | Reused canonical `Dynamics.IsOuterSemicontinuousAt` (applied in `isOuterSemicontinuousAt_proxGradMap`) |
| Lemma 2.2 (proximal thresholding bound) | `prox_minAbsNonzero_ge` |
| Lemma 2.3 (subdifferentials & regularity) | `innerFrechetSubdiff_lqQuasiNormPow`, `innerLimitingSubdiff_lqQuasiNormPow`, `innerHorizonSubdiff_lqQuasiNormPow`, `isSubdiffRegularAt_objective`, `innerLimitingSubdiff_objective` |
| Definition 2.4 ($L$- and $\varepsilon$-$L$-stationarity) & Remark 2.1 | `IsLStationary`, `IsEpsLStationary`, `isLStationary_iff_isCriticalPoint` |
| Lemma 2.5 (subspace $C^2$/$C^3$ & uniform bounds) | `contDiffAt_objectiveSub`, `gradient_objectiveSub_apply`, `hessianSub_apply`, `hessianSub_isSymmetric`, `contDiffAt_gSub_three`, `thirdDeriv_gSub_apply`, `exists_uniform_deriv_bounds`, `infDist_zero_limitingSubdiff_objective` |
| Definition 2.6 (KL property) | Reused canonical `VariationalAnalysis.HasLocalSubdiffKLAt`, `IsSubdiffKLFun`, `HasSubdiffLojasiewiczAt` |
| Proposition 2.7 (KL exponent $1/2$ equivalence) | `hasSubdiffLojasiewiczAt_half_objective_iff`, `exists_uniform_subdiffLojasiewicz_of_isCompact` |
| Algorithm 1 (PG backtracking) & Remark 3.1 | `IsPGBacktrackingStep`, `exists_pgBacktrackingStep` |
| Algorithm 2 (`HpgSRN`) & Remark 3.2(a),(c) | `SwitchingCondition`, `HpgSRNSequence`, `isEpsLStationary_of_pg_stopping`, `regHessianSub_posDef_of_grad_ne_zero`, `exists_armijo_step`, `norm_r_pos_of_mem_K2`, `inner_r_dSub_neg_of_mem_K2` |
| Lemma 3.1 (descent & cluster set) | `antitone_objective_seq`, `exists_tendsto_objective_seq`, `isCompact_clusterSet`, `objective_eq_on_clusterSet`, `muBar_lt_LTilde` |
| Lemma 3.2 (uniform second-derivative bound) | `exists_unif_second_deriv_lower_bound` |
| Lemma 3.3 (switching condition & step bounds) | `nu_lt_minAbsNonzero_x_of_mem_K2`, `exists_varpi_le_omegaBar`, `switchingCondition_of_small_step` |
| Corollary 3.4 (bounded gap & infinite $\mathcal{K}_2$) | `exists_gap_bound_K2`, `infinite_K2` |
| Lemma 4.1 (gradient & Newton direction bounds) | `norm_r_ge_varpi_div_four_mul_norm_x_sub`, `norm_d_le_inv_b2_mul_norm_r_rpow`, `exists_rMax_bounds_of_mem_K2` |
| Assumption 1 (locally Lipschitz $\nabla^2 f$) | `LocallyLipschitz (fderiv ℝ (gradient f))` |
| Lemma 4.2 (Hessian Lipschitz & Armijo bound) | `exists_lipschitzOn_hessian_f_of_isCompact`, `hessianSub_lipschitz_on_ball`, `armijo_rhs_lower_bound`, `exists_alpha_lower_bound` |
| Lemma 4.3 (descent & cluster $L$-stationarity) | `exists_sufficient_decrease`, `tendsto_norm_x_sub_xBar`, `isLStationary_of_mem_clusterSet` |
| Lemma 4.4 (subdiff bound & vanishing $r^k, d^k$) | `exists_infDist_limitingSubdiff_bound`, `exists_norm_r_le_mul_norm_sub`, `tendsto_norm_r_and_d_on_K2` |
| Lemma 4.5 (eventual support & $\mathcal{K}_2$) | `exists_stable_support_and_eventually_K2` |
| Proposition 4.6 ($Q$-linear $\{F(x^k)\}$) | `objective_qLinear_of_kl_half_on_clusterSet`, `objective_qLinear_convergence` |
| Assumption 2 (curvature-ratio condition) | `HpgSRNSequence.CurveRatioCondition` |
| Theorem 4.7(i) (global convergence & finite length) | `iterate_summable_and_tendsto_isLStationary` |
| Theorem 4.7(ii) ($R$-linear convergence of $\{x^k\}$) | `iterate_rLinear_of_kl_half` |
| Lemma 4.8 (regularization bound $\zeta_k$) | `exists_zeta_le_mul_infDist` |
| Theorem 4.9 ($Q$-superlinear rate $1+\sigma$) | `iterate_qSuperlinear_convergence` |
| Lemma 4.10 (eq. (3.7) implies Assumption 2) | `curveRatioCondition_of_directionControlCondition` |
| Example 1 (Assumption 2 strictly weaker than (3.7)) | `example1_curveRatio_and_not_directionControl` |

## Formalization Notes

None.

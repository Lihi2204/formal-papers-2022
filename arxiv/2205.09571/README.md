# Augmented Lagrangian Methods for Time-varying Constrained Online Convex Optimization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Haoyang Liu, Xiantao Xiao, and Liwei Zhang, *"Augmented Lagrangian Methods for Time-varying Constrained Online Convex Optimization"* (`arXiv:2205.09571`), carried out under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Augmented Lagrangian Methods for Time-varying Constrained Online Convex Optimization*
- **Author(s)**: Haoyang Liu, Xiantao Xiao, Liwei Zhang
- **Copyright**: Copyright © 2022 Haoyang Liu, Xiantao Xiao, Liwei Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.09571 (`arXiv:2205.09571v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

- **Source version**: `arXiv:2205.09571v1` (`TVOCO_LXZ_arxiv.tex`, submitted 2022-05-19).
- **Covered material**:
  - **Sections 2.1–2.2**: OCO metrics (`regret`, `violation`, `cautiousRegret`, `dynamicRegret`, `dynamicViolation`) and Remark 1 comparisons (`regret_le_cautiousRegret`, `regret_le_dynamicRegret`, `dynamicViolation_le_of_violation_le`, and $O(1/\sqrt{T})$ time-average regret and violation bounds), standing assumptions (`HasBoundedDiam`, `HasBoundedSubgrad`, `HasSlaterPoint`, `IsGlobalLowerModel`), existence of an offline optimum (`exists_offlineOpt`), augmented Lagrangian proximal update (`augLag`, `augLagProxObj`, `augLagProxStep`, `existsUnique_isMinOn_augLagProxObj`), delayed/zero-delay MALM trajectory existence and uniqueness (`IsMalmDelayTraj`, `malmPrimal`, `malmDual`, `malmState_isMalmDelayTraj`, `IsMalmDelayTraj.eq_malmPrimal_and_malmDual`), and Theorem 1 (`malm_regret_le`, `malm_violation_le`, `malm_canonical_regret_and_violation_le`) deduced at $\tau = 0$.
  - **Section 2.3**: Linearized, quadratic-linearized, truncated, and plain lower models (`linModelF`, `linModelG`, `quadLinModelF`, `truncModelF`, `plainModelF`, `plainModelG`), model-tightness inequalities (`linModelF_le_quadLinModelF`, `linModelF_le_truncModelF`), finite-dimensional subgradient selector existence, and uniform constraint bounds.
  - **Sections 3.1–3.3 & Appendix**: Model subdifferential inclusion and lower bounds (Eqs. (10)–(12)), Lemma 1 (`dual_sq_diff_recurrence`), Lemma 2 (`delayed_diff_sum_le_on`, `delayed_diff_sum_le`), constants `kappa0`–`kappa3` and `psiBound` (Eqs. (17)–(18)), Lemma 3 (`dual_norm_le_psi`), Appendix Lemma 4 (`drift_bound_finite`, `drift_bound_seq`), Theorem 2 (`delayed_malm_regret_le`, `delayed_malm_canonical_regret_le`), and Theorem 3 (`delayed_malm_violation_le`, `delayed_malm_canonical_violation_le`, `delayed_malm_dynamicViolation_le`).
  - **Section 4 mathematical formulations and intended-domain witnesses**:
    - **Section 4.1 (Online Network Resource Allocation)**: MOSP linear-constraint projection equivalence (`isMinOn_nraLinStepObj_iff_isMinOn_mospProjObj`) and concrete time-varying 6-edge, 4-node network resource allocation witness (`nra_zero_delay_malm_witness`).
    - **Section 4.2 (Online Logistic Regression)**: Logistic loss convexity and exact gradient / $\ell_1$ subgradient norm bounds, exact $p = 1$ linearized MALM subproblem equivalence (`isMinOn_augLagProxObj_p1_linModel_iff`), exact unconstrained closed-form minimizer (`p1LinUnconstrainedMin`, `isMinOn_p1LinUnconstrainedMin`), counterexamples to box-projected unconstrained minimization and the paper's unnumbered closed-form display for $\bar{x}_t$ in Section 4.2 (`erratum_olg_box_proj_not_min`, `erratum_olg_paper_unconstrained_not_min`), and a concrete 2D linearized-model OLG witness (`olg_zero_delay_malm_witness`).
    - **Section 4.3 (Online Quadratically Constrained Quadratic Program)**: General convex quadratic forms (`quadFormObj`, `hilbertSubdiff_quadFormObj`) and a concrete time-varying 2D delayed OQCQP witness (`oqcqp_delayed_malm_witness` at $\tau = 1$).
- **Formalization adjustments**:
  - Three compiled statement discrepancies in `arXiv:2205.09571v1` are documented with compiling counterexamples in [Formalization Notes](#formalization-notes):
    1. Assumption 4 uses ambient-space domination (`IsGlobalLowerModel`), repairing downstream Lemma 1, Lemma 3, and Theorems 1–3; literal $\mathcal{C}$-restricted domination (`IsLocalLowerModel`) is refuted by `erratum_local_model_refutes_recur_and_regret`.
    2. Appendix Lemma 4 quantifies step and drift hypotheses starting at $t = 0$ (`∀ t : ℕ`); 1-based indexing ($t \ge 1$) is refuted by `erratum_drift_lemma_one_based_index`.
    3. Section 4.2 (unnumbered display for $\bar{x}_t$) states that the box-constrained $p = 1$ linearized subproblem is solved by Euclidean projection onto $\mathcal{C}$ of a closed-form point $\bar{x}_t$; `isMinOn_p1LinUnconstrainedMin` gives the exact unconstrained minimizer, while `erratum_olg_paper_unconstrained_not_min` and `erratum_olg_box_proj_not_min` refute both the displayed formula and box projection of the exact unconstrained minimizer.
  - Theorems 1–3 explicitly include standard positivity and dimension guards implicit in the stepsize and denominator expressions (`0 < T` for $\alpha, \sigma > 0$, `[NeZero p]` for coordinatewise constraints $i \in \{1, \dots, p\}$, and finite-dimensionality of the Hilbert space). Theorems taking an already-given `IsOfflineOpt` point omit the unneeded `HasSlaterPoint` assumption (`delayed_malm_canonical_regret_le` and `malm_canonical_regret_and_violation_le` combine `exists_offlineOpt` with `HasSlaterPoint` directly).
  - Empirical MATLAB/CVX simulation plots and randomized numerical benchmarks in Section 4 are outside scope; exact deterministic problem classes and non-degenerate concrete witnesses for all three applications are formalized instead.

## Module Structure

| Module | Source correspondence | Key declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2205_09571/Problem.lean` | Sections 2.1–2.2, 3.1 | `posPartVec`, `regret`, `violation`, `HasBoundedDiam`, `HasBoundedSubgrad`, `HasSlaterPoint`, `IsGlobalLowerModel`, `exists_offlineOpt`, `augLag`, `augLagProxStep`, `IsMalmDelayTraj`, `malmPrimal`, `malmDual`, `IsMalmDelayTraj.eq_malmPrimal_and_malmDual` |
| `Papers/arxiv_2205_09571/Drift.lean` | Section 3.3 (Lemma 2), Appendix (Lemma 4) | `delayed_diff_sum_le_on`, `drift_bound_finite`, `drift_bound_seq`, `erratum_drift_lemma_one_based_index` |
| `Papers/arxiv_2205_09571/Analysis.lean` | Sections 3.2–3.3 (Lemma 1, Lemma 3) | `model_obj_lower_bound`, `model_constraint_lower_bound`, `abs_model_constraint_sub_le`, `augLagProxStep_variational_le`, `malm_step_comparison_ineq`, `dual_sq_diff_recurrence`, `kappa0`–`kappa3`, `psiBound`, `dual_norm_le_psi` |
| `Papers/arxiv_2205_09571/Models.lean` | Section 2.3 | `linModelF`, `linModelG`, `quadLinModelF`, `truncModelF`, `plainModelF`, `plainModelG`, `linModelF_le_quadLinModelF`, `linModelF_le_truncModelF`, `quadFormObj`, `convexOn_quadFormObj`, `hilbertSubdiff_quadFormObj` |
| `Papers/arxiv_2205_09571/Examples.lean` | Sections 4.1, 4.3 | `nraLinStepObj`, `mospProjObj`, `isMinOn_nraLinStepObj_iff_isMinOn_mospProjObj`, `nraBox`/`nraObj`/`nraConstr`, `hasBoundedSubgrad_nra`, `hasSlaterPoint_nra`, `oqcqpBall`/`oqcqpF`/`oqcqpG`, `hasBoundedSubgrad_oqcqp`, `hasSlaterPoint_oqcqp` |
| `Papers/arxiv_2205_09571/LogisticRegression.lean` | Section 4.2 | `logisticScalar_convexOn`, `logisticLoss`, `l1Constraint`, `p1LinSubproblemObj`, `isMinOn_augLagProxObj_p1_linModel_iff`, `p1LinUnconstrainedMin`, `isMinOn_p1LinUnconstrainedMin`, `erratum_olg_box_proj_not_min`, `erratum_olg_paper_unconstrained_not_min`, `olgBox2`/`olgObj`/`olgConstr` |
| `Papers/arxiv_2205_09571/Convergence.lean` | Sections 2.1–2.2 (Remark 1, Theorem 1), 3.2–3.3 (Theorems 2–3), 4.1–4.3 | `delayed_malm_regret_le`, `delayed_malm_canonical_regret_le`, `delayed_malm_violation_le`, `delayed_malm_canonical_violation_le`, `malm_regret_le`, `malm_violation_le`, `malm_timeAvg_regret_le`, `malm_timeAvg_violation_le`, `oqcqp_delayed_malm_witness`, `nra_zero_delay_malm_witness`, `olg_zero_delay_malm_witness`, `erratum_local_model_refutes_recur_and_regret` |
| `Papers/arxiv_2205_09571.lean` | Umbrella export | Re-exports all seven submodules under `Papers.arxiv_2205_09571` |

## Source-to-Lean Correspondence

| Compiled source reference | Lean declaration(s) |
| :--- | :--- |
| Eqs. (1)–(2), Remark 1 | `IsOfflineOpt`, `regret`, `violation`, `cautiousRegret`, `IsBudgetOpt`, `dynamicRegret`, `IsDynamicOpt`, `dynamicViolation`, `regret_le_cautiousRegret`, `regret_le_dynamicRegret`, `dynamicViolation_le_of_violation_le`, `malm_timeAvg_regret_le`, `malm_timeAvg_violation_le`, `delayed_malm_timeAvg_regret_le`, `delayed_malm_timeAvg_violation_le` |
| Assumptions 1–4 | `HasBoundedDiam`, `HasBoundedSubgrad`, `HasSlaterPoint`, `IsGlobalLowerModel`, `IsLocalLowerModel` |
| Eqs. (4)–(5), (7)–(9), Algorithms 1–2, Remark 3 | `augLag`, `augLagProxObj`, `existsUnique_isMinOn_augLagProxObj`, `augLagProxStep`, `IsMalmDelayTraj`, `malmState`, `malmPrimal`, `malmDual`, `malmState_isMalmDelayTraj`, `IsMalmDelayTraj.eq_malmPrimal_and_malmDual`, `malmState_zero_delay_step` |
| Section 2.3 models | `linModelF`/`linModelG`, `quadLinModelF`, `truncModelF`, `plainModelF`/`plainModelG`, `linModelF_le_quadLinModelF`, `linModelF_le_truncModelF`, `isGlobalLowerModel_*`, `exists_νg_*` |
| Section 3.2, Eqs. (10)–(12) | `hilbertSubdiff_model_subset`, `model_subgrad_norm_le`, `model_obj_lower_bound`, `model_constraint_lower_bound`, `abs_model_constraint_sub_le` |
| Lemma 1 | `dual_sq_diff_recurrence` |
| Lemma 2 | `delayed_diff_sum_le_on`, `delayed_diff_sum_le` |
| Eqs. (17)–(18), Lemma 3 | `kappa0`, `kappa1`, `kappa2`, `kappa3`, `psiBound`, `dual_norm_le_psi` |
| Theorem 1 | `malm_regret_le`, `malm_violation_le`, `malm_dynamicViolation_le`, `malm_canonical_regret_and_violation_le`, `malm_timeAvg_regret_le`, `malm_timeAvg_violation_le` |
| Theorem 2 | `delayed_malm_regret_le`, `delayed_malm_canonical_regret_le`, `delayed_malm_timeAvg_regret_le` |
| Theorem 3 | `delayed_malm_violation_le`, `delayed_malm_canonical_violation_le`, `delayed_malm_dynamicViolation_le`, `delayed_malm_timeAvg_violation_le` |
| Section 4.1 | `isMinOn_nraLinStepObj_iff_isMinOn_mospProjObj`, `hasBoundedSubgrad_nra`, `hasSlaterPoint_nra`, `isGlobalLowerModel_nra_plain`, `nra_zero_delay_malm_witness` |
| Section 4.2 | `logisticScalar_convexOn`, `convexOn_logisticLoss`, `mem_hilbertSubdiff_logisticLoss_iff`, `convexOn_l1Constraint`, `isMinOn_augLagProxObj_p1_linModel_iff`, `p1LinUnconstrainedMin`, `isMinOn_p1LinUnconstrainedMin`, `erratum_olg_box_proj_not_min`, `erratum_olg_paper_unconstrained_not_min`, `olg_zero_delay_malm_witness` |
| Section 4.3 | `convexOn_quadFormObj`, `hilbertSubdiff_quadFormObj`, `hasBoundedSubgrad_oqcqp`, `hasSlaterPoint_oqcqp`, `isGlobalLowerModel_oqcqp_plain`, `oqcqp_delayed_malm_witness` |
| Appendix Lemma 4 | `drift_bound_finite`, `drift_bound_seq`, `erratum_drift_lemma_one_based_index` |

## Formalization Notes

This section records statement discrepancies found in the compiled TeX source `TVOCO_LXZ_arxiv.tex` (`arXiv:2205.09571v1`), together with compiling counterexamples on concrete mathematical objects satisfying the paper's stated assumptions and the corresponding repaired Lean 4 statements.

### 1. Domain of Lower-Model Domination in Assumption 4

- **Source location**: `TVOCO_LXZ_arxiv.tex` (`arXiv:2205.09571v1`), Section 2.2, Assumption 4, and Section 3.2, Eqs. (10)–(12), downstream in Lemma 1, Lemma 3, Theorem 1, Theorem 2, and Theorem 3.
- **Discrepancy**: Assumption 4 states that $F_{t,x}(y) \le f_t(y)$ and $G^{(i)}_{t,x}(y) \le g^{(i)}_t(y)$ only for $y \in \mathcal{C}$ (`IsLocalLowerModel`). However, Section 3.2 deduces $\partial F_{t,x_t}(x_t) \subseteq \partial f_t(x_t)$ and $\partial G^{(i)}_{t,x_t}(x_t) \subseteq \partial g^{(i)}_t(x_t)$ directly from $f_t(x) \ge F_{t,x_t}(x) \ge F_{t,x_t}(x_t) + \langle u_t, x - x_t \rangle$. Without domination outside $\mathcal{C}$, a subgradient $u_t \in \partial F_{t,x_t}(x_t)$ at a boundary point $x_t \in \partial\mathcal{C}$ need not lie in $\partial f_t(x_t)$ (it can shift by elements of $-\mathcal{N}_{\mathcal{C}}(x_t)$ with arbitrarily large norm). As a consequence, Eq. (11), Lemma 1, and the $O(\sqrt{T})$ regret bound fail under the literal domain-restricted assumption, and Lemma 3 and Theorem 3 also depend downstream on this repair.
- **Compiled counterexample**: `Papers.arxiv_2205_09571.erratum_local_model_refutes_recur_and_regret` in [`Convergence.lean`](Papers/arxiv_2205_09571/Convergence.lean) constructs $\mathcal{X} = \mathbb{R}$, $\mathcal{C} = [0, 1]$, $p = 1$, $T = 100$, $\tau = 0$, $x_0 = 0$, $\alpha = 10$, $\sigma = 1/10$, $f_t(y) = (-1)^{t+1} y$, $g_t(y) = -1$, $G_{t,x}(y) = -1$, and
  $$F_{t,x}(y) = \begin{cases} -10y & t \text{ even},\ x = 0, \\ 1 + 10(y - 1) & t \text{ odd},\ x = 1, \\ f_t(y) & \text{otherwise}, \end{cases}$$
  with $D = \kappa_f = \kappa_g = \varepsilon_0 = \nu_g = 1$. Every standing assumption (`IsClosed C`, `Convex ℝ C`, `HasBoundedDiam`, `HasBoundedSubgrad`, `HasSlaterPoint`, and literal `IsLocalLowerModel`) holds, yet the MALM iterates alternate $x_{2k} = 0, x_{2k+1} = 1$ with $\lambda_t = 0$, yielding:
  1. $F_{0,0}(1) = -10 < -1 = f_0(0) - \kappa_f \|1 - 0\|$ (refuting Eq. (11));
  2. $2\kappa_f D + \frac{\sigma}{2}\nu_g^2 + \frac{\alpha}{2}(\|0 - x_0\|^2 - \|0 - x_1\|^2) - \varepsilon_0 \|\lambda_0\| = -2.95 < 0 = \frac{1}{2\sigma}(\|\lambda_1\|^2 - \|\lambda_0\|^2)$ (refuting Lemma 1 at $t = 0$);
  3. $\mathrm{Reg}(100) = 50 > 15 = \frac{\kappa_f^2 + \nu_g^2 + D^2}{2}\sqrt{100}$ (refuting Theorems 1 and 2).
- **Repair**: Require ambient-space domination $F_{t,x}(y) \le f_t(y)$ and $G^{(i)}_{t,x}(y) \le g^{(i)}_t(y)$ for all $y \in \mathcal{X}$ (`IsGlobalLowerModel`), matching Section 3.2's proof and all four conservative model constructions of Section 2.3 (`linModelF`, `quadLinModelF`, `truncModelF`, `plainModelF`). All downstream results—Lemma 1, Lemma 3, Theorem 1, Theorem 2, and Theorem 3—are proved under `IsGlobalLowerModel`.

### 2. One-Based Indexing in Appendix Lemma 4

- **Source location**: `TVOCO_LXZ_arxiv.tex` (`arXiv:2205.09571v1`), Appendix, Lemma 4 (citing `[ZLX2022, Lemma 6]`).
- **Discrepancy**: Lemma 4 sets $Z_0 = 0$ while quantifying both the one-step bound $\lvert Z_{t+1} - Z_t \rvert \le \delta_{\max}$ and the $t_0$-step drift condition over $t \in \{1, 2, \dots\}$. Because $t = 0$ is excluded, the initial increment $Z_1 - Z_0 = Z_1$ is unconstrained and can exceed the claimed upper bound at $t = 1$.
- **Compiled counterexample**: `Papers.arxiv_2205_09571.erratum_drift_lemma_one_based_index` in [`Drift.lean`](Papers/arxiv_2205_09571/Drift.lean) exhibits the nonnegative sequence $Z_0 = 0$, $Z_t = 101 - t$ for $1 \le t \le 100$, and $Z_t = 0$ for $t > 100$ with $t_0 = \theta = \delta_{\max} = \zeta = 1$. All 1-based hypotheses ($t \ge 1$) hold, whereas $Z_1 = 100 > 2 + 4 \log 8$.
- **Repair**: Quantify both the one-step increment bound and the conditional $t_0$-step drift condition starting at $t = 0$ (`∀ t : ℕ`, or `∀ k < N` / `k + t₀ ≤ N` on finite prefixes), formalized in `drift_bound_finite` and `drift_bound_seq`.

### 3. Closed-Form Subproblem Expression in Section 4.2

- **Source location**: `TVOCO_LXZ_arxiv.tex` (`arXiv:2205.09571v1`), Section 4.2, unnumbered display for the closed-form $p = 1$ linearized subproblem solution $\bar{x}_t$.
- **Discrepancy**: For the $p = 1$ linearized MALM subproblem $\min_{x \in \mathcal{C}} \bigl\{\frac{\alpha}{2}\|x\|^2 + a_t^T x + \frac{\sigma}{2}[b_t^T x + \gamma_t]_+^2\bigr\}$ over the $\ell^\infty$ box $\mathcal{C} = \{x \in \mathbb{R}^n : \|x\|_\infty \le M\}$, the text states $x_{t+1} = \Pi_{\mathcal{C}}(\bar{x}_t)$ where for $\alpha \gamma_t > a_t^T b_t$,
  $$\bar{x}_t = -\frac{1}{\alpha}\left(a_t + \frac{\sigma \gamma_t}{2} b_t\right) + \frac{\sigma b_t b_t^T}{2\alpha^2 + \alpha\sigma b^T b}.$$
  Two issues arise:
  1. In the unconstrained case ($\mathcal{C} = \mathbb{R}^n$), the rank-one Sherman–Morrison inverse of $\alpha I + \sigma b_t b_t^T$ applied to $-(a_t + \sigma \gamma_t b_t)$ is
     $$x^*_{\mathrm{unc}} = -\frac{1}{\alpha} a_t - \frac{\sigma(\alpha \gamma_t - a_t^T b_t)}{\alpha(\alpha + \sigma \|b_t\|^2)} b_t,$$
     whereas the displayed formula has an extra factor of $1/2$ on $\sigma \gamma_t$ and omits $a_t$ in the rank-one correction.
  2. Even with the exact unconstrained minimizer $x^*_{\mathrm{unc}}$, because the objective has a non-diagonal rank-one quadratic coupling $\frac{\sigma}{2}[b_t^T x + \gamma_t]_+^2$ when $b_t$ is not coordinate-aligned, the constrained minimizer over a box $\mathcal{C} = [-M, M]^n$ does not in general equal the Euclidean box projection $\Pi_{\mathcal{C}}(x^*_{\mathrm{unc}})$.
- **Compiled counterexamples and exact characterization**:
  1. `Papers.arxiv_2205_09571.p1LinUnconstrainedMin` and `Papers.arxiv_2205_09571.isMinOn_p1LinUnconstrainedMin` in [`LogisticRegression.lean`](Papers/arxiv_2205_09571/LogisticRegression.lean) establish the exact unconstrained global minimizer in any real inner product space for all $\alpha, \sigma > 0$.
  2. `Papers.arxiv_2205_09571.erratum_olg_paper_unconstrained_not_min` refutes unconstrained optimality of the displayed formula at $a = (-2, 0)$, $b = (1, 1)$, $\gamma = 0$, $\alpha = \sigma = 1$.
  3. `Papers.arxiv_2205_09571.erratum_olg_box_proj_not_min` shows that on $\mathcal{C} = [-1, 1]^2$ with $a = (-2, 0)$, $b = (1, 1)$, $\gamma = 0$, $\alpha = \sigma = 1$, the box projection $\Pi_{\mathcal{C}}(x^*_{\mathrm{unc}}) = (1, -2/3)$ yields objective value $-11/9 > -5/4$ attained at $(1, -1/2) \in \mathcal{C}$.

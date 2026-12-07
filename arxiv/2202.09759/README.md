# A Tseng Type Stochastic Forward-Backward Algorithm for Monotone Inclusions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Van Dung Nguyen and Nguyen The Vinh, *"A Tseng type stochastic forward-backward algorithm for monotone inclusions"* (`arXiv:2202.09759v1`).

## Formalization Notes

All references below refer to the compiled LaTeX source `main.tex` (`arXiv:2202.09759v1`). Counterexamples on genuine `SaddlePointProblem` / `StochasticPrimalDual` carriers are formalized and proved in `Papers/arxiv_2202_09759/Errata.lean`.

### 1. Inertial Parameter Rule in Eq. (4.5) (Algorithm 4.2)

- **Compiled claim**: Algorithm 4.2 (Eq. (4.5)) defines $\alpha_n = \theta$ when $x_n = x_{n-1}$ and $\alpha_n = \min\{\theta, \epsilon_n / \|x_n - x_{n-1}\|\}$ when $x_n \neq x_{n-1}$, ignoring the dual iterate difference $v_n - v_{n-1}$ even though the extrapolation update sets $u_n = v_n + \alpha_n (v_n - v_{n-1})$ and the proof applies $\alpha_n \|(x_n, v_n) - (x_{n-1}, v_{n-1})\| \le \epsilon_n$ in Eq. (4.22).
- **Counterexample (`errata_unrepaired_inertial_gap_unbounded`)**: On $\mathcal{H} = \mathcal{G} = \mathbb{R}$ with $f = 0$, $g = \delta_{(-\infty, 0]}$, $h(x) = x^2 / 2$, $\ell(v) = v$, $K = 0$, saddle point $(0, 0)$, initialization $x_{-1} = x_0 = 0$, $v_{-1} = 0$, $v_0 = 1$, $\theta = 1$, $\epsilon_n = 0$, $\epsilon = 1$, and $\lambda_n = 1 / (2 (n + 2)^2)$, evolving by the literal $x$-only rule yields $x_n = 0$, $\alpha_n = 1$, $v_n \ge (n + 1)/2$, and an arbitrarily large ergodic primal-dual gap $G(\hat{y}_N, 0) - G(0, \hat{z}_N) > M$ while the right-hand side of Eq. (4.9) remains $\le 4$.
- **Formalization**: `StochasticPrimalDual` defines $\alpha_n$ using the $L^2$ product norm on `WithLp 2 (H × G)` (`inertialParam θ (eps n) (WithLp.toLp 2 (x_n, v_n)) (WithLp.toLp 2 (x_{n-1}, v_{n-1}))`).

### 2. Missing Summation and Inertial Remainder in Eqs. (4.7) and (4.9) (Theorem 4.3)

- **Compiled claim**: Eq. (4.7) writes $C = \lambda_n^2 \mathsf{E}\|\mathsf{s}_n - \nabla \mathsf{h}(\mathsf{y}_n)\|^2 + (1 + 1/\epsilon)\lambda_n^2 \mathsf{E}\|\mathsf{r}_n - \nabla \mathsf{h}(\mathsf{w}_n)\|^2 < \infty$ without the summation $\sum_{n=0}^{+\infty}$ (though Eq. (4.32) sums $c_n$ over $n \in \mathbb{N}$), and Theorem 4.3 (Eq. (4.9)) omits the inertial remainder $\sum_{n=0}^{+\infty}(\epsilon_n^2 + \epsilon_n)$ introduced by Eq. (4.22) from the additive constant $C$.
- **Counterexample (`errata_omitted_inertial_remainder_gap_unbounded`)**: On $\mathcal{H} = \mathcal{G} = \mathbb{R}$ with $f = 0$, $g = \delta_{\{0\}}$, $h(x) = x^2 / 2$, $\ell = 0$, $K = 0$, saddle point $(0, 0)$, deterministic measure, exact gradients ($C_{\mathrm{grad}} = 0$), $\theta = 1$, $\lambda_n = 1/2$, $\epsilon_0 = 1$ ($\epsilon_{n+1} = 0$), $x_{-1} = -2$, $x_0 = 0$, and $v_{-1} = v_0 = 0$, the repaired `StochasticPrimalDual` iteration produces at $N = 0$ and $(x, v) = (x^\star, v^\star) = (0, 0)$ a gap of $1/8 > 0$ (violating Eq. (4.9) when $C = C_{\mathrm{grad}} = 0$), whereas including $\sum_{n=0}^{+\infty}(\epsilon_n^2 + \epsilon_n) = 2$ yields $1/8 \le 6$.
- **Formalization**: `ergodic_primalDualGap_bound` and `ergodic_primalDualGap_saddle_bound` include `((alg.eps n)^2 + alg.eps n)` inside the summand of `C_err`.

### 3. Nonnegativity Condition in Theorem 4.3 (Eq. (4.9)) at Non-Saddle Points

- **Compiled claim**: Theorem 4.3 states Eq. (4.9) for arbitrary $(x, v) \in \mathcal{H} \times \mathcal{G}$. However, passing from Eq. (4.30) to Eq. (4.31) drops $2\lambda_n \mathsf{E}[G(y_n, v) - G(x, z_n)]$, which requires $0 \le \mathsf{E}[G(y_n, v) - G(x, z_n)]$. This holds automatically at any saddle point $(x^\star, v^\star)$ by Eq. (4.4), but can fail at non-saddle points $(x, v)$.
- **Counterexample (`errata_arbitrary_point_gap_unbounded`)**: On $\mathcal{H} = \mathcal{G} = \mathbb{R}$ with $f = 0$, $g = \delta_{\{0\}}$, $h = \ell = 0$, $K = \mathrm{id}$, saddle point $(0, 0)$, deterministic measure, exact gradients ($C_{\mathrm{grad}} = 0$), $\theta = 1$, $\lambda_n = 9999/10000$, $\epsilon_2 = 1$ ($\epsilon_n = 0$ for $n \neq 2$), $x_{-1} = x_0 = 1000$, $v_{-1} = v_0 = 0$, target $(x, v) = (1000, 0)$, and $N = 3$, the `StochasticPrimalDual` iteration satisfies $\mathrm{LHS} > 240$ while the Eq. (4.9) upper bound (even with `C_err`) is $< 1$.
- **Formalization**: `ergodic_primalDualGap_bound` takes the explicit nonnegativity hypothesis `∀ n, 0 ≤ ∫ ω, (primalDualGap prob (alg.y n ω, v) - primalDualGap prob (x, alg.z n ω)).toReal ∂P`, and `ergodic_primalDualGap_saddle_bound` proves this bound unconditionally at `(prob.xStar, prob.vStar)`.

### 4. Typographical Note (Eq. (4.6))

- The notation display in Eq. (4.6) prior to Theorem 4.3 writes $\nabla \mathsf{h}(\mathsf{w}_n) = (\nabla h(w_n), \ell(u_n))$, omitting $\nabla$ on $\ell(u_n)$; the proof (e.g. Eq. (4.10) and Eq. (4.28)) consistently uses $\nabla \ell(u_n)$, which is formalized throughout `SaddlePoint.lean`.

## Source & Attribution

- **Title**: *A Tseng type stochastic forward-backward algorithm for monotone inclusions*
- **Author(s)**: Van Dung Nguyen, Nguyen The Vinh
- **Copyright**: Copyright © 2022 Van Dung Nguyen, Nguyen The Vinh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.09759 (`arXiv:2202.09759v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All declarations reside strictly inside `namespace Papers.arxiv_2202_09759` and depend **only on standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- Covers all mathematical definitions, lemmas, theorems, corollaries, and algorithmic remarks in Sections 2–4 of `main.tex`.
- Section 4 statements include three targeted repairs documented in `## Formalization Notes` alongside compiling counterexamples on genuine carriers in `Errata.lean`.
- Joint intended-domain satisfiability of the weak convergence, strong convergence, `O(1/n)` mean-squared error, composite minimization, and ergodic primal-dual gap theorems is verified on a symmetric Bernoulli probability space with nonzero gradient noise in `NonVacuity.lean`.

## Module Structure

| Module | Source Coverage | Main Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2202_09759.lean` | Root export | Re-exports all 6 modules below |
| `Papers/arxiv_2202_09759/Preliminaries.lean` | Section 2 (Lemmas 2.4–2.7) | `resolvent_mem_and_firmlyNonexpansive`, `maximalMonotone_add_lipschitz`, `robbins_siegmund_convergence`, `det_opial_weak_tendsto`, `stochastic_opial_weak_tendsto` |
| `Papers/arxiv_2202_09759/AlgorithmConvergence.lean` | Section 3 (Assumption 3.1 – Remark 3.6(1)) | `StandingAssumptions`, `inertialParam`, `StochasticTsengFB`, `one_step_norm_sq_bound`, `ae_tendsto_toWeakSpace_zeroSet`, `ae_tendsto_unique_zeroSet_of_uniformlyMonotone`, `ae_summable_weighted_sq_of_bounded_condExp` |
| `Papers/arxiv_2202_09759/ConvergenceRates.lean` | Section 3 (Lemma 3.7 – Corollary 3.10) | `phiPower`, `nonasymptotic_recurrence_bound_alpha_one`, `nonasymptotic_recurrence_bound_alpha_lt_one`, `mean_sq_error_isBigO`, `best_rate_isBigO_inv_nat`, `CompositeMinimization`, `composite_minimization_rate`, `composite_minimization_ae_weak_tendsto` |
| `Papers/arxiv_2202_09759/SaddlePoint.lean` | Section 4 (Problem 4.1 – Theorem 4.3) | `SaddlePointProblem`, `primalObjective`, `dualObjective`, `primalDualGap`, `StochasticPrimalDual`, `ergodicPrimalAvg`, `ergodicDualAvg`, `ergodic_primalDualGap_bound`, `ergodic_primalDualGap_saddle_bound` |
| `Papers/arxiv_2202_09759/Errata.lean` | Section 4 (Remark 4.4(1) & formalization notes disproofs) | `remark_step_upper_bound_equivalence`, `errata_unrepaired_inertial_gap_unbounded`, `errata_omitted_inertial_remainder_gap_unbounded`, `errata_arbitrary_point_gap_unbounded` |
| `Papers/arxiv_2202_09759/NonVacuity.lean` | Sections 3–4 non-vacuity | `nonvacuity_stochastic_composite_and_primal_dual` |

## Upstream Carriers Reused

- Monotone operators & resolvent calculus: `PaperLib.Optimization.MonotoneOperator.{MaximalMonotone,Perturbation,ResolventCalculus,Yosida}`.
- Variational analysis (`InGamma0`, `subdifferential`, `fenchelConjugate`, `proximalOp`, `infConv`, strong/uniform convexity & monotonicity): `PaperLib.Optimization.VariationalAnalysis.{InfimalConvolution,ProximalAverage,UniformConvexity}` and `TauCeti.Analysis.Convex.*`.
- Weak-space sequential compactness & Opial's lemma: `PaperLib.Analysis.NormedSpace.Opial` and `TauCeti.Analysis.Normed.Module.*`.
- Probability & stochastic approximation (Robbins–Siegmund): `PaperLib.Probability.StochasticApproximation.RobbinsSiegmund`.

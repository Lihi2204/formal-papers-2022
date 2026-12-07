# An Adaptive Gradient Method with Energy and Momentum (`arXiv:2203.12191`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the theoretical results in *An Adaptive Gradient
Method with Energy and Momentum* by Hailiang Liu and Xuping Tian (`arXiv:2203.12191`, published in
*Annals of Applied Mathematics* 38 (2022), 1–40). All declarations live in
`namespace Papers.arxiv_2203_12191` and are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.

## Formalization Notes

The following discrepancies were identified in the compiled LaTeX source `AEGDM.tex` of Hailiang
Liu and Xuping Tian, *An Adaptive Gradient Method with Energy and Momentum* (`arXiv:2203.12191`,
Ann. Appl. Math. 38 (2022), 1–40). Each item below is accompanied by a compiling Lean 4
counterexample on `EuclideanSpace ℝ (Fin 1)` in [`Errata.lean`](Papers/arxiv_2203_12191/Errata.lean) and a proof of the
amended statement in the corresponding formalization module.

### 1. Missing lower bound $0 \le \mu$ in Lemma A.1 and Theorems 4.1, 4.3, 4.5, 4.6, and 4.7

- **Source location**: `arXiv:2203.12191` (`AEGDM.tex`), Theorem 4.1 (lines 394–408), Theorem 4.3
  (line 451), Theorem 4.5 (lines 502–515), Theorem 4.6 (line 550), Theorem 4.7 (line 580), and
  Appendix A, Lemma A.1 (lines 1134–1145).
- **Note**: While Lemma A.2 (line 1167) and the discussion of Table 2 (line 1969) state
  $0 \le \mu < 1$ (or $\mu \in (0, 1)$), Lemma A.1 and Theorems 4.1, 4.3, 4.5, 4.6, and 4.7 state
  only $\mu < 1$. In Appendix A (`AEGDM.tex`, lines 1151–1163), the proof of Lemma A.1 applies
  Young's inequality $(\mu m_{t,i} + v_{t,i})^2 \le (1 + \epsilon)\mu^2 m_{t,i}^2 + (1 + \epsilon^{-1})v_{t,i}^2$
  with $\epsilon = (1 - \mu)/\mu > 0$, which requires $0 < \mu < 1$ (with $\mu = 0$ immediate). For
  negative $\mu < 0$, Lemma A.1 fails already at $T = 1$, and for $\mu \le -1$ the step norms
  $\|\theta_{t+1} - \theta_t\|$ can diverge exponentially even on smooth convex objectives with
  $f_t(\theta) + c > 0$.
- **Lean counterexamples** (`Errata.lean`):
  - `erratum_neg_momentum_lemmaA1_counterexample`: on $\mathbb{R}^1$ with $f_t(\theta) = \|\theta\|^2$,
    $c = 1$, $\theta_0 = 1$, $\eta = 1$, and $\mu = -1/2 < 1$, we have
    $G_0(1, 0)/(1 - \mu)^2 < G_0(1, \mu)$ at $T = 1$.
  - `erratum_neg_momentum_step_divergence`: on $\mathbb{R}^1$ with $f_0(\theta) = \|\theta\|^2$,
    $f_t(\theta) = 0$ for $t \ge 1$, $c = 1$, $\theta_0 = 1$, $\eta = 1$, and $\mu = -2 < 1$,
    every step satisfies $\|\theta_{t+1} - \theta_t\| = 2^t$, so neither
    $\|\theta_{t+1} - \theta_t\| \to 0$ nor $\sum_t \|\theta_{t+1} - \theta_t\|^2 < \infty$ holds.
  - `erratum_neg_momentum_stoch_step_sq_counterexample`: refutes the Theorem 4.5(i) expectation
    series bound at $T = 1$ with $\mu = -2$ under the Dirac probability measure.
- **Amended statements**: Adding the explicit hypothesis $0 \le \mu < 1$ restores Lemma A.1
  (`EnergyBounds.lean`: `seq_energy_momentum_sum_le`, `aegdm_energy_momentum_sum_le`), Theorem 4.1
  (`EnergyBounds.lean`: `aegdm_tsum_step_sq_le`, `aegdm_step_norm_tendsto_zero`), Theorem 4.3
  (`Regret.lean`: `aegdm_regret_bound_of_mem`, `projectedAegdm_regret_bound`,
  `boxProjectedAegdm_regret_bound`), Theorem 4.5
  (`StochasticStability.lean`: `stochAegdm_tsum_integral_step_sq_le`,
  `stochAegdm_integral_step_norm_tendsto_zero`), Theorem 4.6 (`StochasticConvergence.lean`:
  `stochAegdm_convergence_rate`), and Theorem 4.7 (`EnergyLowerBounds.lean`:
  `stochAegdm_energy_lower_bound`).

### 2. Strict versus non-strict monotonicity of $r_{t,i}$ and $\mathbb{E}[r_{t,i}]$

- **Source location**: `arXiv:2203.12191` (`AEGDM.tex`), Section 2 (line 291), Theorem 4.1
  (line 395), Theorem 4.5 (line 503), Eq. (4.8) in Theorem 4.7 (line 593), and Remark 4.8(2)
  (line 606).
- **Note**: Section 2, Theorem 4.1, and Theorem 4.5 assert that $r_{t,i}$ (resp.
  $\mathbb{E}[r_{t,i}]$) is *strictly* decreasing, while Eq. (4.8) in Theorem 4.7 and
  Remark 4.8(2) write $\min_i r_{T,i} > \min_i r^*_i > 0$. From the update
  $r_{t+1,i} = r_{t,i} / (1 + 2 \eta v_{t,i}^2)$, equality $r_{t+1,i} = r_{t,i}$ holds whenever
  $v_{t,i} = 0$ (for example, whenever $\partial_i f_t(\theta_t) = 0$ at a stationary point).
- **Lean counterexamples** (`Errata.lean`):
  - `erratum_stationary_energy_not_strictly_decreasing`: on $\mathbb{R}^1$ with
    $f_t(\theta) = \|\theta\|^2$, $c = 1$, and $\theta_0 = 0$, the trajectory stays constant with
    $r_{t,0} = 1 = \inf_s r_{s,0}$ for all $t$, violating $r_{t+1,0} < r_{t,0}$,
    $\mathbb{E}[r_{t+1,0}] < \mathbb{E}[r_{t,0}]$, and $\inf_s r_{s,0} < r_{t,0}$.
  - `erratum_thm47_strict_ineq_counterexample`: on $\mathbb{R}^1$ with the globally smooth,
    bounded-gradient, bounded objective $f(\theta) = 1 - \cos(\theta_0)$ at $\theta_0 = 0$
    ($L = 1$, $G_\infty = 1$, $f_{\min} = 0$, $c = 1$, $a = 1$, $B = 3$, $\eta = 1/4$, $\mu = 0$),
    every hypothesis of Theorem 4.7 and Remark 4.8(2) holds (including
    $\eta D_1 + \mu D_2 < \sqrt{f_{\min} + c}$), yet $\min_i r_{T,i} = \min_i r^*_i = 1 > 0$.
- **Amended statements**: Non-strict monotonicity (`aegdm_energy_antitone`,
  `stochAegdm_integral_energy_antitone`) and the exact strict-decrease characterizations
  (`aegdm_energy_succ_lt_iff`: $r_{t+1,i} < r_{t,i} \iff v_{t,i} \ne 0$;
  `stochAegdm_integral_energy_succ_lt_iff`), together with the non-strict asymptotic lower bound
  $0 < \min_i r^*_i \le \min_i r_{T,i}$ in `aegdm_energy_pos_lower_bound_of_noiseless` and
  `aegd_energy_pos_lower_bound_of_noiseless` (`EnergyLowerBounds.lean`).

### 3. Missing iterate-feasibility assumption $\theta_t \in \Theta$ in unprojected Theorem 4.3

- **Source location**: `arXiv:2203.12191` (`AEGDM.tex`), Theorem 4.3 (Eq. (4.3), lines 450–471),
  Remark 4.4(ii) (lines 489–491), and Appendix C (lines 1345–1356).
- **Note**: Theorem 4.3 considers the unprojected AEGDM update Eq. (3.3) alongside a
  convex feasible domain $\Theta$ of $\ell_\infty$-diameter $D_\infty$ and
  $\theta^* = \arg\min_{\theta \in \Theta} \sum_{t=0}^{T-1} f_t(\theta)$, without requiring
  $\theta_t \in \Theta$ for $t \ge 1$. In Appendix C (line 1353), the proof uses the bound
  $|\theta_{t,i} - \theta^*_i| \le D_\infty$ for every iterate $t = 0, \dots, T-1$. Without either
  requiring $\theta_t \in \Theta$ or projecting the iterates onto $\Theta$ (as discussed in
  Remark 4.4(ii)), an unprojected trajectory starting at $\theta_0 \in \Theta$ can leave $\Theta$
  and violate the regret bound Eq. (4.3).
- **Lean counterexample** (`Errata.lean`):
  - `erratum_unprojected_regret_counterexample`: on $\mathbb{R}^1$ with
    $\Theta = [-10^{-3}, 0]$, $\theta_0 = \theta^* = 0$, $\eta = 100$, $\mu = 0$, $c = 1$,
    $B = 2$, $T = 4$, and four smooth convex quadratics `regretCounterexampleObj` satisfying
    $f_t(\theta) + 1 > 0$ globally and $f_t(\theta_t) + 1 \le 2$ for $t < 4$, the first iterate
    $\theta_1 = 10$ leaves $\Theta$, the exact regret is $R(4) = 3$, and the Theorem 4.3 right-hand
    side is strictly less than $3$.
- **Amended statements** (`Regret.lean`):
  - `aegdm_regret_bound_of_mem`: proves Eq. (4.3) for unprojected AEGDM under the explicit
    iterate-feasibility hypothesis $\forall t < T,\; \theta_t \in \Theta$.
  - `projectedAegdm_regret_bound`: proves Eq. (4.3) unconditionally for the general Euclidean
    metric-projected AEGDM scheme (`Optimization.metricProj Θ`) onto an arbitrary closed convex
    set $\Theta$ of $\ell_\infty$-diameter $D_\infty$ (Remark 4.4(ii), with `IsClosed Θ`
    guaranteeing existence of the Euclidean projection).
  - `boxProjectedAegdm_regret_bound`: specializes `projectedAegdm_regret_bound` to
    coordinatewise clamping onto axis-aligned boxes `boxSet lo hi`.

### 4. Factor-of-2 omission in Appendix H Table 2 relative to Eq. (H.1) and Eq. (3.3)

- **Source location**: `arXiv:2203.12191` (`AEGDM.tex`), Appendix H (Eq. (H.1) and Table 2,
  lines 1916 and 1959–1961) versus Section 2 Algorithm 1 (line 282) and Section 3 Eq. (3.3)
  (line 351).
- **Note**: Equation (H.1) writes the generic update as
  $\theta_{t+1} = \theta_t - \eta A_t^{-1} m_{t+1}$, and Table 2 lists
  $A_t^{-1} = \operatorname{diag}\!\bigl[r_0 \odot \bigl(\prod_{j=0}^t (1 + 2\eta v_j \odot v_j)\bigr)^{-1}\bigr] = \operatorname{diag}(r_{t+1})$
  for both AEGD and AEGDM. Because the actual AEGD and AEGDM updates are
  $\theta_{t+1} = \theta_t - 2 \eta r_{t+1} \odot m_{t+1}$, matching Eq. (H.1) requires
  $A_t^{-1} = \operatorname{diag}(2 r_{t+1})$ (a factor of $2$).
- **Lean counterexamples** (`Errata.lean`):
  - `erratum_table2_factor_two_counterexample` (AEGDM row, $\eta = 1/100$, $\mu = 9/10$, $c = 1$)
    and `erratum_table2_aegd_factor_two_counterexample` (AEGD row, $\eta = 1/10$, $c = 1$) on
    $\mathbb{R}^1$ with $f(\theta) = \|\theta\|^2$, showing that `genericDiagStep` with
    `diag(r_{t+1})` disagrees with the actual update.
- **Amended statement** (`Algorithm.lean`): `aegdmStep_theta_eq_genericDiagStep` proves the exact
  identity $\theta_{t+1} = \mathrm{genericDiagStep}(\theta_t, \eta, 2 r_{t+1}, m_{t+1})$.

### Totalization Guards & Domain Hypotheses

- **Positive dimension `0 < n` in Theorem 4.7 and coordinate minima**: In the paper,
  $\theta \in \mathbb{R}^n$ ranges over coordinates $i \in [n] = \{1, \dots, n\}$ (implicitly
  $n \ge 1$). In Lean 4, `⨅ i : Fin 0, ...` over `ℝ` totalizes `Real.sInf ∅` to `0`, which
  would falsify the positive energy lower bound at $n = 0$; therefore `stochAegdm_energy_lower_bound`,
  `aegdm_energy_lower_bound_noiseless`, `aegdm_energy_pos_lower_bound_of_noiseless`,
  `aegd_energy_pos_lower_bound_of_noiseless`, and `le_minCoord` take an explicit `0 < n` guard.
- **Sharp hypotheses in Theorem 4.7 and Remark 4.8(2)**: While Appendix F derives global
  $L_F$-smoothness `hasLipschitzGrad_sqrt_add_const` of $\sqrt{f + c}$ using a global bound
  $\|\nabla f(x)\| \le G_\infty$, the quadratic descent inequality needed along the trajectory
  follows directly from $L$-smoothness of $f$ and concavity of $\sqrt{\cdot}$ without any
  global mean-gradient hypothesis. Accordingly, `stochAegdm_energy_lower_bound` requires only
  the iterate-level stochastic gradient bound $\|\nabla f(\theta_t; \xi_t)\| \le G_\infty$
  (matching Theorem 4.6), and the noiseless Theorem 4.7 Eq. (4.8) and Remark 4.8(2)
  declarations (`aegdm_energy_lower_bound_noiseless`,
  `aegdm_energy_pos_lower_bound_of_noiseless`, `aegd_energy_pos_lower_bound_of_noiseless`)
  hold for any $G_\infty \in \mathbb{R}$ without requiring any gradient-norm bound.
- **Closedness for general convex projection (`projectedAegdm_regret_bound`)**: Euclidean metric
  projection `Optimization.metricProj Θ` onto a bounded convex feasible domain $\Theta$ requires
  $\Theta$ to be closed (`IsClosed Θ`) for projection attainment in $\Theta$.

## Source & Attribution

- **Title**: *An Adaptive Gradient Method with Energy and Momentum*
- **Author(s)**: Hailiang Liu, Xuping Tian
- **Copyright**: Copyright © 2022 Hailiang Liu, Xuping Tian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.12191 (`arXiv:2203.12191v1`); DOI: https://doi.org/10.4208/aam.OA-2021-0095; Ann. Appl. Math. 38(2022)1-40
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers every compiled mathematical definition, algorithm, assumption, auxiliary
lemma, theorem, and theoretical remark in `arXiv:2203.12191` (`AEGDM.tex`, Sections 2–4, Section
5.1, Section 6, Appendices A–F, and Appendix H):

- **Algorithms & analytical structure**: AEGD (Algorithm 1), AEGDM (Algorithm 2), general
  closed-convex and coordinate-box projected AEGDM (Remark 4.4(ii)), discrete energy identities,
  classical-momentum reformulation, the continuous-time ODE Lyapunov law (Section 6), and the
  generic diagonal-preconditioned framework (Appendix H).
- **Online convex analysis**: Appendix A Lemmas A.1 and A.2, Theorem 4.1 (unconditional energy
  stability and solution properties, Appendix B), Theorem 4.3 (online regret bound, Appendix C),
  and Remark 4.4(i)–(ii) (asymptotic average regret convergence and projected regret).
- **Stochastic non-convex analysis**: Finite-sum / `b`-minibatch unbiased sampling (Section 2),
  Theorem 4.5 (stochastic energy stability and solution properties, Appendix D), Assumption 4.1,
  Appendix A Lemma A.3 (all five stochastic variance/deviation estimates), Theorem 4.6 (stochastic
  non-convex convergence rate, Appendix E), Theorem 4.7 (stochastic energy lower bound and
  noiseless positive energy threshold, Appendix F), and Remark 4.8(2) (deterministic AEGD
  recovery).
- **Benchmark & non-vacuity witnesses**: Analytical properties of the 2D-Rosenbrock test function
  (Section 5.1), a non-box closed-ball online regret witness, and a non-degenerate 2D non-convex
  stochastic finite-sum witness jointly inhabiting Assumption 4.1, Theorem 4.5, Theorem 4.6, and
  Theorem 4.7.
- **Documented technical refinements**: Four minor discrepancies between the literal wording in
  `arXiv:2203.12191` and the hypotheses needed for the stated inequalities are documented with
  compiling Lean counterexamples and sharp amended statements in
  `## Formalization Notes` and [`Errata.lean`](Papers/arxiv_2203_12191/Errata.lean).

**Out of scope**: Empirical image-classification experiments on MNIST, CIFAR-10, and CIFAR-100
(Section 5.2 and Appendix G, including empirical hyperparameter tables and training plots) are
experimental benchmarks rather than mathematical theorems and are not formalized.

## Section-to-Module Mapping

| Paper Section / Result (`arXiv:2203.12191`) | Lean Module | Key Declarations |
|---|---|---|
| Section 2 (Algorithm 1 AEGD, energy identity, power scaling) | [`Algorithm.lean`](Papers/arxiv_2203_12191/Algorithm.lean) | `aegdStep`, `aegdTraj`, `aegd_energy_sq_identity`, `energy_power_linear_discretization_iff` |
| Section 3 & Remark 4.4(ii) (Algorithm 2 AEGDM, projected updates, momentum reformulation) | [`Algorithm.lean`](Papers/arxiv_2203_12191/Algorithm.lean) | `AEGDMParams`, `AEGDMState`, `transformedGrad`, `aegdmStep`, `aegdmTraj`, `projectedAegdmStep`, `projectedAegdmTraj`, `metricProj_boxSet_eq_boxClamp`, `aegdm_classical_momentum_reformulation`, `aegdm_energy_prod_eq` |
| Section 6 (ODE Lyapunov law) & Appendix H (generic framework) | [`Algorithm.lean`](Papers/arxiv_2203_12191/Algorithm.lean) | `aegdm_ode_lyapunov_deriv_zero`, `aegdm_ode_energy_eq`, `genericDiagStep`, `aegdmStep_theta_eq_genericDiagStep` |
| Appendix A (Lemmas A.1, A.2) & Theorem 4.1 / Appendix B | [`EnergyBounds.lean`](Papers/arxiv_2203_12191/EnergyBounds.lean) | `seq_energy_momentum_sum_le`, `seq_energy_momentum_sum_bound`, `aegdm_tsum_step_sq_le`, `aegdm_step_norm_tendsto_zero`, `aegdm_avg_transformedGrad_abs_le`, `projectedAegdm_*` and `boxProjectedAegdm_*` counterparts |
| Theorem 4.3 / Appendix C & Remark 4.4(i)–(ii) | [`Regret.lean`](Papers/arxiv_2203_12191/Regret.lean) | `onlineRegret`, `regretConstC1`, `regretConstC2`, `aegdm_regret_bound_of_mem`, `projectedAegdm_regret_bound`, `boxProjectedAegdm_regret_bound`, `projectedAegdm_max_avg_regret_tendsto_zero_of_subhalf_decay`, `projectedAegdm_avg_regret_tendsto_zero_of_subhalf_decay`, `projectedAegdm_avg_regret_tendsto_zero_of_pos_inf`, `aegdm_*` / `boxProjectedAegdm_*` counterparts |
| Section 2 (`b`-minibatch sampling) & Theorem 4.5 / Appendix D | [`StochasticStability.lean`](Papers/arxiv_2203_12191/StochasticStability.lean) | `finiteSumObj`, `sampledFiniteSumObj`, `minibatch_sampledFiniteSumObj_avg_eq`, `minibatch_gradient_avg_eq`, `stochAegdmTraj`, `stochAegdm_integral_energy_antitone`, `stochAegdm_tsum_integral_step_sq_le`, `stochAegdm_avg_integral_transformedGrad_abs_le`, `stochAegd_integral_energy_sq_identity` |
| Assumption 4.1 & Appendix A Lemma A.3 (parts i–v) | [`StochasticAssumptions.lean`](Papers/arxiv_2203_12191/StochasticAssumptions.lean) | `IsStochasticSmoothObj`, `isStochasticSmoothObj_iff`, `stochAegdm_condExp_fStoch_ae_eq`, `stochAegdm_condExp_gradient_ae_eq`, `stochAegdm_gradient_norm_le_of_bound`, `stochAegdm_integral_sqrt_sq_eq`, `stochAegdm_condExp_sqrt_le_ae`, `stochAegdm_integral_sqrt_le`, `stochAegdm_integral_sq_sqrt_sub_le`, `stochAegdm_integral_abs_sqrt_sub_le`, `stochAegdm_integral_norm_transformedGrad_sub_sq_le` |
| Theorem 4.6 / Appendix E (constants & pathwise/freezing prep) | [`StochasticConvergencePrep.lean`](Papers/arxiv_2203_12191/StochasticConvergencePrep.lean) | `minCoord`, `stochConvConstC1`, `stochConvConstC2`, `stochConvConstC3`, `stochStepScale`, `integral_stochStepScale_inner_eq`, `stochAegdm_pathwise_step_bound`, `stochAegdm_pathwise_sums`, `integral_sum_abs_sum_mul_le` |
| Theorem 4.6 / Appendix E (stochastic non-convex convergence rate) | [`StochasticConvergence.lean`](Papers/arxiv_2203_12191/StochasticConvergence.lean) | `stochAegdm_convergence_rate` |
| Section 4.3 (`L_F`-smoothness), Theorem 4.7 / Appendix F, Remark 4.8(2) | [`EnergyLowerBounds.lean`](Papers/arxiv_2203_12191/EnergyLowerBounds.lean) | `sqrtObjSmoothConst`, `hasLipschitzGrad_sqrt_add_const`, `energyLowerConstD1`, `energyLowerConstD2`, `energyLowerConstD3`, `stochAegdm_energy_lower_bound`, `aegdm_energy_lower_bound_noiseless`, `aegdm_energy_pos_lower_bound_of_noiseless`, `aegd_energy_pos_lower_bound_of_noiseless` |
| Section 5.1 (2D-Rosenbrock) & 2D stochastic non-convex witness | [`Benchmarks.lean`](Papers/arxiv_2203_12191/Benchmarks.lean) | `rosenbrock2D`, `rosenbrock2D_isMinOn`, `rosenbrock2D_not_convex`, `rosenbrock2D_gradient`, `rosenbrock2D_aegdm_stability`, `bench_isStochasticSmoothObj`, `stochAegdm_theorems_nontrivial_fin2`, `stochAegdm_energy_lower_bound_nontrivial_fin2` |
| Formalization notes counterexamples | [`Errata.lean`](Papers/arxiv_2203_12191/Errata.lean) | `erratum_neg_momentum_lemmaA1_counterexample`, `erratum_neg_momentum_step_divergence`, `erratum_neg_momentum_stoch_step_sq_counterexample`, `erratum_stationary_energy_not_strictly_decreasing`, `erratum_thm47_strict_ineq_counterexample`, `erratum_unprojected_regret_counterexample`, `erratum_table2_factor_two_counterexample`, `erratum_table2_aegd_factor_two_counterexample` |

## Verification

Build the entire formalization with:

```bash
lake build
```

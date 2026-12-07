# Linesearch Newton-CG Methods for Convex Optimization with Noise (`arXiv:2205.06710`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Stefania Bellavia, Eugenio Fabrizi, and Benedetta Morini, *"Linesearch Newton-CG methods for convex optimization with noise"*, [`arXiv:2205.06710`](https://arxiv.org/abs/2205.06710) (`arXiv:2205.06710v1`, submitted 2022-05-13).

All definitions, lemmas, propositions, theorems, and corollaries are formalized in Lean 4 under `namespace Papers.arxiv_2205_06710` using canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

Modules in [`Papers/arxiv_2205_06710/`](Papers/arxiv_2205_06710/):

- [`Setting.lean`](Papers/arxiv_2205_06710/Setting.lean) (Section 2):
  - `HasLoewnerBounds`: symmetric Loewner sandwich $\lambda_1 I \preceq H \preceq \lambda_n I$ and spectral norm inequalities.
  - `IsInexactNewtonStep` (eq. (2)), `cgIterate_zero_inner_self` (eq. (9)), `lemma2_1_cg_step_bounds` (**Lemma 2.1**, eqs. (3)–(8)): Krylov orthogonality and Conjugate Gradient step/descent bounds via `Matrix.cgIterate`.
  - `SmoothStronglyConvexObjective` (**Assumption 2.2**, eq. (13)): $C^2$ $\lambda_1$-strongly convex objective with $\lambda_n$-Lipschitz gradient, strong convexity via `TauCeti.convexOn_of_hasFDerivAt_gradient`, tangent lower bound, quadratic upper bound, unique minimizer via `existsUnique_isMinOn_of_strongConvexOn`, gradient-norm bounds (eq. (14)), and optimality-gap bounds (eq. (15)).
  - `HasBoundedFunctionNoise` (**Assumption 2.3**, eq. (16)), `HasControllableFunctionNoise` (**Assumption 2.4**, eq. (17)), `IsTrueGradientStep`, `IsTrueGradientStep.norm_grad_le` (eq. (19)), `IsProbAccurateGradient` (**Assumption 2.5**, eq. (18)), and `HasUniformlyBoundedSPDModel` (**Assumption 2.6**, eq. (20)).
- [`HittingTime.lean`](Papers/arxiv_2205_06710/HittingTime.lean) (Section 3.1):
  - `hittingTimeSubopt` (**Definition 3.2**): suboptimality hitting time $N_\varepsilon \in \mathbb{N}_\infty$, `lt_hittingTimeSubopt_iff`, `isStoppingTime_hittingTimeSubopt`, stopping-time measurability `measurableSet_lt_hittingTimeSubopt`, and shared measurability helper `measurable_of_lt_sets`.
  - `logProgress` ($Z_k$, eq. (23)), `logProgressTarget` ($Z_\varepsilon$, eq. (24)), and pre-hitting bound `logProgress_lt_logProgressTarget`.
  - `stepLevel`, `upCount`, `downCount`, `upCount_grid_eq_log_div`, telescoping step-level potential bounds `telescoping_max_stepLevel`, `telescoping_min_stepLevel`, and grid-free `telescoping_min_stepLevel_gridfree`, plus truncated stopping time `truncN`.
- [`StochasticCounting.lean`](Papers/arxiv_2205_06710/StochasticCounting.lean) (Sections 3.1 & 4.1):
  - Pathwise Lyapunov count inequalities `lyapunov_count_bound` and `lyapunov_count_bound_strict`, Finset step-classification systems `pathwise_count_system` and grid-free `pathwise_count_system_gridfree`, and expectation linear algebra `expectation_linear_algebra`.
- [`StochasticComplexity.lean`](Papers/arxiv_2205_06710/StochasticComplexity.lean) (Sections 3.1 & 4.1):
  - `berahas_cao_scheinberg_expected_hitting_time_of_le`, `berahas_cao_scheinberg_expected_hitting_time`, and grid-free `berahas_cao_scheinberg_expected_hitting_time_gridfree` (**Theorem 3.3**, eq. (25) — Berahas, Cao, and Scheinberg 2019, Theorem 3.13): expected hitting-time bounds under probabilistically accurate gradients and bounded step-size/progress drift, plus non-grid overshoot counterexample `erratum_non_grid_t0_exceeds_printed_bound`.
  - `cartis_scheinberg_expected_hitting_time_of_le`, `cartis_scheinberg_expected_hitting_time`, and grid-free `cartis_scheinberg_expected_hitting_time_gridfree` (**Theorem 4.4 / Cartis–Scheinberg Theorem 2.1**): zero-residual expected hitting-time bounds for $\delta_g < 1/2$ and $\bar t \le t_0$.
- [`BoundedNoise.lean`](Papers/arxiv_2205_06710/BoundedNoise.lean) (Section 3):
  - `BoundedNoiseParams`, `boundedNoiseArmijo` (eq. (21)), and `boundedNoiseStepUpdate` (**Algorithm 3.1**), including step-size invariance `boundedNoiseStepUpdate_stepsize_mem`.
  - `boundedNoiseTBar` and `lemma3_1_sufficient_decrease_threshold` (**Lemma 3.1**).
  - `boundedNoiseM` and `BoundedNoiseAccuracyAssumption` (**Assumption 3.4**, eq. (26)).
  - `lemma3_5_true_successful_progress` (**Lemma 3.5**, eq. (27)), `lemma3_6_false_successful_progress`, and `lemma3_6_unsuccessful_progress` (**Lemma 3.6**).
  - `boundedNoise_expected_hitting_time`, `boundedNoise_expected_hitting_time_gridfree`, `boundedNoise_expected_hitting_time_integral`, and `boundedNoise_expected_hitting_time_integral_log`: Section 3 expected iteration complexity bounds via **Theorem 3.3**.
- [`DecreasingNoise.lean`](Papers/arxiv_2205_06710/DecreasingNoise.lean) (Section 4.1):
  - `DecreasingNoiseParams`, `decreasingNoiseArmijo` (eq. (31)), and `decreasingNoiseStepUpdate` (**Algorithm 4.1**).
  - `decreasingNoiseTBar`, `lemma4_1_sufficient_decrease_threshold` (**Lemma 4.1**), `lemma4_2_true_successful_progress` (**Lemma 4.2**, eq. (32)), `lemma4_3_false_successful_progress`, `lemma4_3_unsuccessful_progress` (**Lemma 4.3**), and `theorem4_4_expected_hitting_time`, `theorem4_4_expected_hitting_time_gridfree`, and `theorem4_4_expected_hitting_time_integral` (**Theorem 4.4**, `main.tex:767-813`, progress function eq. (33)).
- [`LocalConvergence.lean`](Papers/arxiv_2205_06710/LocalConvergence.lean) (Section 4.2):
  - `HasLipschitzHessian`, `HasLipschitzHessian.grad_taylor_remainder`, `IsProbAccurateHessian` (**Assumption 4.5**, eqs. (34)–(35)), `IsCondIndepGivenFiltration`, `lemma4_6_local_linear_contraction_step`, `lemma4_6_single_step_prob_lower_bound`, `lemma4_6_unconditional_union_bound`, and `lemma4_6_multi_step_local_contraction` (**Lemma 4.6**).
- [`FiniteSum.lean`](Papers/arxiv_2205_06710/FiniteSum.lean) (Section 5):
  - `finiteSumObjective`, `finiteSumGrad`, `finiteSumHess`, `subsampledGrad`, `subsampledHess` (eqs. (36)–(37)), full-batch recovery, and gradient norm bounds.
  - `gradSampleSizeBound` (eq. (38)) and `hessSampleSizeBound` (eq. (39)), with range and monotonicity properties.
  - `FiniteSumParams`, `gammaIter`, `subsampledGradLoop`, `subsampledGradLoop_terminates`, and `finiteSumStepUpdate` (**Algorithm 5.1**, eq. (40)).
  - `subsampledHess_hasLoewnerBounds`, `subsampledHess_uniformlyBoundedSPD`, `finiteSumObjective_smoothStronglyConvex`, and `exactEval_hasControllableFunctionNoise`.
- [`SubsamplingConcentration.lean`](Papers/arxiv_2205_06710/SubsamplingConcentration.lean) (Section 5):
  - Operator-Bernstein without-replacement concentration bounds `subsampledGrad_withoutReplacement_prob_ge` (eq. (38)) and `subsampledHess_withoutReplacement_prob_ge` (eq. (39)), plus bridges `subsampledGrad_withoutReplacement_isTrueGradientStep_prob_ge`, `finiteSum_subsampledGrad_isTrueGradientStep_prob_ge`, and `subsampledHess_withoutReplacement_toEuclideanCLM_prob_ge` to Assumptions 2.5 and 4.5.

## Formalization Notes

During formalization of `arXiv:2205.06710v1` (`main.tex`), localized discrepancies between the printed statements and the formal arguments were identified, proved false as printed via machine-checked counterexamples under standard Lean axioms, and repaired in the formalized statements and downstream proofs:

1. **Step-size upper cap (`\max` vs. `\min`) in Algorithms 3.1, 4.1, and 5.1** (`main.tex:409`, `main.tex:671`, `main.tex:955`):
   - The printed update on successful iterations writes $t_{k+1} = \max\{t_{\max}, \tau^{-1} t_k\}$ with $\tau \in (0, 1)$ and $t_k \in (0, t_{\max}]$. When $t_k = t_{\max}$, $\max\{t_{\max}, \tau^{-1} t_k\} = \tau^{-1} t_{\max} > t_{\max}$, violating the invariant $t_{k+1} \in (0, t_{\max}]$ (`main.tex:402, 663, 938`); when $t_k < \tau t_{\max}$, $\max\{t_{\max}, \tau^{-1} t_k\} = t_{\max} \neq \tau^{-1} t_k$, violating item (ii) of Theorems 3.3 and 4.4 (`main.tex:513, 785`).
   - Counterexample: `Papers.arxiv_2205_06710.erratum_algo_max_stepsize_exceeds_tmax` in [`FiniteSum.lean`](Papers/arxiv_2205_06710/FiniteSum.lean).
   - Repair: `boundedNoiseStepUpdate` ([`BoundedNoise.lean`](Papers/arxiv_2205_06710/BoundedNoise.lean)), `decreasingNoiseStepUpdate` ([`DecreasingNoise.lean`](Papers/arxiv_2205_06710/DecreasingNoise.lean)), and `finiteSumStepUpdate` ([`FiniteSum.lean`](Papers/arxiv_2205_06710/FiniteSum.lean)) use $\min\{t_{\max}, \tau^{-1} t_k\}$, preserving $t_{k+1} \in (0, t_{\max}]$ and yielding $t_{k+1} = \tau^{-1} t_k$ whenever $t_k \le \tau t_{\max}$.

2. **Parameter constraint $c + 2\theta < 1$ in Lemma 4.1** (`main.tex:655, 680-682`):
   - The printed text states $\theta < c / 2$ with $c \in (0, 1)$ and $\theta > 0$, while Lemma 4.1 defines $\bar t = \frac{2\kappa_1 \beta}{\kappa_1 \lambda_n + 2}(1 - c - 2\theta)$. Whenever $c \ge 1/2$ and $\theta \in [(1 - c)/2, c/2)$, we have $\theta < c / 2$ yet $\bar t \le 0$.
   - Counterexample: `Papers.arxiv_2205_06710.erratum_theta_lt_c_div_two_tbar_neg` in [`DecreasingNoise.lean`](Papers/arxiv_2205_06710/DecreasingNoise.lean) ($c = 4/5$, $\theta = 1/5$).
   - Repair: `DecreasingNoiseParams` ([`DecreasingNoise.lean`](Papers/arxiv_2205_06710/DecreasingNoise.lean)) includes `c + 2 * θ < 1`, ensuring `0 < decreasingNoiseTBar params lam1 lamN`.

3. **Final-step overshoot, $\bar t \le t_0$, and $\tau$-grid vs. grid-free expected hitting-time bounds** (Theorem 3.3 eq. (25), `main.tex:508-520`; Section 3 complexity bound, `main.tex:636-640`; and Theorem 4.4, `main.tex:767-775`, progress function eq. (33)):
   - In the Lyapunov argument for $k < N_\varepsilon$, Lemma 3.5 and Lemma 4.2 give $Z_{k+1} \ge Z_k + h(t_k) - r(\varepsilon_f)$ for all $k < N_\varepsilon$, including the stopping step $k = N_\varepsilon - 1$, where $Z_{N_\varepsilon}$ can exceed $Z_\varepsilon$ by $h(\bar t)$. Consequently, for small $Z_\varepsilon > 0$ where $N_\varepsilon = 1$ deterministically, the printed RHS without the $+ h(\bar t)$ term (equivalently $+ 1$ inside the bracket) is strictly smaller than $\mathbb{E}[N_\varepsilon] = 1$; furthermore, Theorem 4.4 omits $\bar t \le t_0$ (without which $\log_\tau(\bar t / t_0) < 0$ can make the printed bound negative for small $Z_\varepsilon > 0$).
   - In addition, when $t_0, t_{\max}$ are not assumed to lie on the Berahas–Cao–Scheinberg / Cartis–Scheinberg geometric lattice $\tau^{\mathbb{Z}} \bar t$, or when $\bar t \in (\tau t_{\max}, t_{\max}]$ (still allowed by $0 < \bar t \le t_{\max}$): (a) Algorithm 4.1 can violate Theorem 4.4 item (ii) ($T_{k+1} = \tau^{-1} T_k$ fails at $T_k = \bar t$ because the cap $\min(t_{\max}, \tau^{-1} \bar t) = t_{\max} < \tau^{-1}\bar t$ activates early, proved by `erratum_tbar_gt_tau_tmax_violates_item_ii`); (b) non-grid $t_0 \in (\bar t, \tau^{-1}\bar t)$ can force an extra large step before crossing below $\bar t$, exceeding the printed grid RHS (`erratum_non_grid_t0_exceeds_printed_bound`); and (c) true successful steps on non-grid trajectories satisfy $T_k \ge \tau \bar t$ rather than $T_k \ge \bar t$, shifting the minimum per-step progress from $h(\bar t)$ to $h(\tau \bar t)$ and adding $\max(0, -\mathrm{stepLevel}(\tau, \bar t, t_0))$.
   - Counterexamples: `Papers.arxiv_2205_06710.erratum_non_grid_t0_exceeds_printed_bound` ([`StochasticComplexity.lean`](Papers/arxiv_2205_06710/StochasticComplexity.lean)) and `Papers.arxiv_2205_06710.erratum_tbar_gt_tau_tmax_violates_item_ii`, `Papers.arxiv_2205_06710.erratum_printed_hitting_time_bound_fails_small_Zeps`, `Papers.arxiv_2205_06710.erratum_printed_hitting_time_bound_neg_when_t0_lt_tbar` ([`DecreasingNoise.lean`](Papers/arxiv_2205_06710/DecreasingNoise.lean)).
   - Formalization & Repair: [`StochasticComplexity.lean`](Papers/arxiv_2205_06710/StochasticComplexity.lean), [`BoundedNoise.lean`](Papers/arxiv_2205_06710/BoundedNoise.lean), and [`DecreasingNoise.lean`](Papers/arxiv_2205_06710/DecreasingNoise.lean) formalize both the $\tau$-lattice theorems (`berahas_cao_scheinberg_expected_hitting_time`, `berahas_cao_scheinberg_expected_hitting_time_of_le`, `cartis_scheinberg_expected_hitting_time`, `cartis_scheinberg_expected_hitting_time_of_le`, `boundedNoise_expected_hitting_time`, `boundedNoise_expected_hitting_time_integral`, `boundedNoise_expected_hitting_time_integral_log`, `theorem4_4_expected_hitting_time`, `theorem4_4_expected_hitting_time_integral`) AND the completely grid-free theorems requiring no $\tau^{\mathbb{Z}}\bar t$ alignment on $t_0, t_{\max}$ and only $0 < \bar t \le t_{\max}$ (`berahas_cao_scheinberg_expected_hitting_time_gridfree`, `cartis_scheinberg_expected_hitting_time_gridfree`, `boundedNoise_expected_hitting_time_gridfree`, `theorem4_4_expected_hitting_time_gridfree`, where `upCount(\tau, \bar t, t_0) = \max(0, \lceil \log_\tau(\bar t / t_0)\rceil)` replaces $\log_\tau(\bar t / t_0)$ off-grid and `boundedNoise_expected_hitting_time_gridfree` uses $\tau M$ in Assumption 3.4, $4\varepsilon_f / ((1 - \tau M)^{-\gamma} - 1) < \varepsilon$, to match $r(\varepsilon_f) \le \gamma h(\tau \bar t)$).

4. **Omitted Assumption 4.5 and conditional independence in Lemma 4.6** (`main.tex:837-884`):
   - The statement of Lemma 4.6 at `main.tex:838` omits Assumption 4.5, even though Hessian Lipschitz continuity (eq. (34)) and probabilistic Hessian accuracy (eq. (35)) are invoked in its proof (`main.tex:858-865`). Moreover, at `main.tex:884`, $P(I_k \cap J_k \mid \mathcal{F}_{k-1}) \ge (1 - \delta_g)(1 - \delta_H)$ requires conditional independence of $I_k$ and $J_k$ given $\mathcal{F}_{k-1}$; under arbitrary dependence, only the union bound $1 - \delta_g - \delta_H$ holds.
   - Counterexample: `Papers.arxiv_2205_06710.erratum_dependent_estimators_prob_bound` in [`LocalConvergence.lean`](Papers/arxiv_2205_06710/LocalConvergence.lean) exhibits fair-coin events $I = \{\mathrm{true}\}$ and $J = \{\mathrm{false}\}$ with $P(I) = P(J) = 1/2$ and $P(I \cap J) = 0 < 1/4$.
   - Repair: [`LocalConvergence.lean`](Papers/arxiv_2205_06710/LocalConvergence.lean) formalizes Lemma 4.6 with explicit `HasLipschitzHessian`, `IsProbAccurateHessian`, and `IsCondIndepGivenFiltration` hypotheses (`lemma4_6_local_linear_contraction_step`, `lemma4_6_single_step_prob_lower_bound`, `lemma4_6_multi_step_local_contraction`), alongside the unconditional union-bound counterpart `lemma4_6_unconditional_union_bound` ($1 - \delta_g - \delta_H$).

## Source & Attribution

- **Title**: *Linesearch Newton-CG methods for convex optimization with noise*
- **Authors / Creators**: Stefania Bellavia, Eugenio Fabrizi, Benedetta Morini
- **Copyright Notice**: Copyright © 2022 Stefania Bellavia, Eugenio Fabrizi, and Benedetta Morini.
- **Canonical Source**: [`arXiv:2205.06710v1`](https://arxiv.org/abs/2205.06710) (<https://arxiv.org/abs/2205.06710>, `arXiv:2205.06710v1`, submitted 2022-05-13)
- **License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) (<https://creativecommons.org/licenses/by/4.0/>; legal code at <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Warranty Disclaimer**: As provided under CC BY 4.0 Section 5, the original work and this adapted formalization are offered "as-is" without warranties of any kind, express or implied.
- **Adaptation Notice**: This Lean 4 formalization and accompanying documentation are an AI-generated derivative adaptation of the original LaTeX preprint (`arXiv:2205.06710v1`), translating its definitions, theorems, and proofs into formal Lean 4 code.
- **Non-Endorsement Notice**: No endorsement of this formalization by Stefania Bellavia, Eugenio Fabrizi, Benedetta Morini, or arXiv is implied.

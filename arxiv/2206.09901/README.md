# Formalization of *Only Tails Matter: Average-Case Universality and Robustness in the Convex Regime*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Only Tails Matter: Average-Case Universality and Robustness in the Convex Regime*
- **Author(s)**: Leonardo Cunha, Gauthier Gidel, Fabian Pedregosa, Damien Scieur, Courtney Paquette
- **Copyright**: Copyright © 2022 Leonardo Cunha, Gauthier Gidel, Fabian Pedregosa, Damien Scieur, Courtney Paquette (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.09901 (`arXiv:2206.09901v2`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Summary & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of every mathematical
definition, algorithm, lemma, proposition, theorem, and proof in `arXiv:2206.09901v2`
(`2022-06-20`), constructed from `main.tex` (with `preamble.tex`;
orphan `ICML/example_paper.tex` excluded). All theorems in `Papers/arxiv_2206_09901/` live
strictly inside `namespace Papers.arxiv_2206_09901` and are verified under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`).

Experimental plots and empirical benchmarks (`Section 5` and `Appendix D` figures in `.source/final_imgs/`
and `.source/new_imgs/`) are outside the mathematical theorem scope and are not formalized as
synthetic data wrappers. Where compiled `arXiv:2206.09901v2` claims contain missing
factors, inverted substitutions, sign/index typos, missing boundary terms, or strict asymptotic
equivalences (`∼`) that fail under Standing Assumption 4.1, those discrepancies are repaired in the
main theorems and witnessed by compiling counterexamples documented in
[Formalization Notes](#formalization-notes).

## Module Map

### Paper Formalization (`Papers.arxiv_2206_09901`)

- [`Papers/arxiv_2206_09901/AverageCase.lean`](Papers/arxiv_2206_09901/AverageCase.lean) — Random quadratic minimization
  (`quadObj`, `quadGrad`), first-order and oblivious momentum methods (`IsFirstOrderMethod`,
  `ObliviousFOM`, `momentumMethodIter`), polynomial representation (`obliviousFOMPoly`), empirical
  and expected spectral distributions (`empiricalSpectralDist`, `expectedSpectralDist`), repaired
  expected metric identities (`expected_sq_norm_sub_eq`, `expected_quadObj_eq`,
  `expected_sq_norm_quadGrad_eq`, `expected_metrics_of_normalized_cov`, `ex_twoDimRandomQuad`,
  `thm25_missing_dim_counterexample`), and orthogonal residual polynomial optimality
  (`optimalResidualPoly`, `existsUnique_optimalResidualPoly`,
  `optimalResidualPoly_eq_momentumMethodPoly`).
- [`Papers/arxiv_2206_09901/Methods.lean`](Papers/arxiv_2206_09901/Methods.lean) — Scaled Marchenko–Pastur and Beta
  spectral distributions (`marchenkoPasturScaled`, `betaSpectralDist`), residual and affine-shift
  three-term recurrences (`toResidualRecurrence`, `affineShiftRecurrence`,
  `affineShiftInvRecurrence`), Generalized Chebyshev Method (`gcmIter`,
  `shiftedResidualJacobiPoly`), Nesterov's accelerated method (`nesterovIter`, `nesterovPoly`,
  `not_exists_momentum_recurrence_nesterov`), gradient descent (`gdIter`, `gdPoly`), Laguerre
  method (`laguerreIter`, `laguerreResidualPoly`, `sum_genLaguerre_range_succ`), and Appendix B /
  Algorithm 1 errata witnesses.
- [`Papers/arxiv_2206_09901/EdgeConcentration.lean`](Papers/arxiv_2206_09901/EdgeConcentration.lean) — Standing Assumption
  4.1 (`HasEdgeConcentration`), Beta spectral comparison (`isTheta_of_betaSpectralDist`),
  oscillatory density family refuting strict `∼` under edge concentration
  (`oscillatoryEdgeDist`, `exists_oscillatoryEdgeDist_not_tendsto`), random quadratic matrix
  realization (`exists_randomQuad_of_esd`), and Theorem 4.5 gradient-descent average-case rates
  (`expected_gdIter_averageCase_rates`).
- [`Papers/arxiv_2206_09901/LaguerreAndWorstCase.lean`](Papers/arxiv_2206_09901/LaguerreAndWorstCase.lean) — Proposition 4.3
  repaired GCM worst-case exponents and rates (`gcmWorstCaseExp`, `gcmIter_worstCase_rates`,
  `gcm_worstCase_paper_e3_counterexample`) and Theorem 4.6 Laguerre residual optimality and
  `Θ(t ^ (-(α + 2)))` rates on Gamma distributions (`laguerreResidualPoly_eq_optimalResidualPoly`,
  `integral_laguerreResidualPoly_sq_mul_x_isTheta`, `expected_laguerreIter_rates`,
  `ex_gammaRandomQuad`).
- [`Papers/arxiv_2206_09901/GcmRates.lean`](Papers/arxiv_2206_09901/GcmRates.lean) — Theorem 4.1 repaired four-regime GCM
  average-case rates (`gcmAverageRate`, `expected_gcmIter_averageCase_rates`), double-critical,
  semi-critical, and oscillatory counterexamples (`gcm_critical_paper_exp_typo_counterexample`,
  `gcm_semicritical_missing_log_counterexample`, `gcm_not_asymptotically_equiv_counterexample`,
  `gcm_not_asymptotically_equiv_isEquivalent_counterexample`), and Theorem 4.2 asymptotic
  optimality over all oblivious first-order methods (`optimal_averageCase_rate_isTheta`,
  `expected_optimal_averageCase_rates`).
- [`Papers/arxiv_2206_09901/GcmRobustness.lean`](Papers/arxiv_2206_09901/GcmRobustness.lean) — Remark 3.3 robustness of GCM
  average-case convergence rates to overestimating `L` (`L' ≥ L`:
  `expected_gcmIter_overestimate_rates_isBigO`, `expected_optimal_averageCase_overestimate_rates`,
  `gcmOverestimateRate`, `expected_gcmIter_strict_overestimate_rates`,
  `gcmOverestimateRate_isLittleO_of_slow_alpha`).
- [`Papers/arxiv_2206_09901/NesterovBounds.lean`](Papers/arxiv_2206_09901/NesterovBounds.lean) — Nesterov three-regime
  rate function (`nesterovAverageRate`), exact `(1, 1)` Jacobi integral reduction via
  `Polynomial.nesterovPoly_eval_one_sub_sq`, and two-sided Beta spectral moment sandwich bounds
  using Liouville–Sonin and weighted $L^2$ Jacobi estimates from `PaperLib`
  (`exists_betaSpectralDist_nesterovPoly_sandwich`).
- [`Papers/arxiv_2206_09901/NesterovRates.lean`](Papers/arxiv_2206_09901/NesterovRates.lean) — Theorem 4.4 three-regime
  Nesterov average-case rates (`integral_nesterovPoly_sq_mul_pow_isTheta`,
  `expected_nesterovIter_averageCase_rates`) and oscillatory `L = 1, τ = 0, ξ = 0` counterexample
  (`exists_hasEdgeConcentration_nesterov_not_tendsto`,
  `nesterov_not_asymptotically_equiv_counterexample`).

### Companion `PaperLib` Prerequisites

Paper-independent Jacobi polynomial asymptotics and weighted $L^2$ bounds proved under standard
Lean axioms in `PaperLib.Analysis.OrthogonalPolynomials.JacobiAsymptotics`:

- [`NevaiWeak.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/OrthogonalPolynomials/JacobiAsymptotics/NevaiWeak.lean) —
  Nevai weak asymptotics of bounded three-term orthogonal polynomials, `JacobiNormSq` `Θ(1/t)`
  estimates, and interior Jacobi weight asymptotics.
- [`LiouvilleEnergy.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/OrthogonalPolynomials/JacobiAsymptotics/LiouvilleEnergy.lean) —
  Gamma ratio asymptotics, Sonin energy monotonicity/continuity extensions (`jacobiSoninEnergy`),
  Liouville–Jacobi differential equation, and Grönwall-type uniform energy bounds.
- [`SoninBounds.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/OrthogonalPolynomials/JacobiAsymptotics/SoninBounds.lean) —
  Szegő-type pointwise and derivative bounds on Jacobi polynomials across `[-1, 1]` and lower
  bounds at `x = 0` for `α < -1/2`.
- [`BlockLowerBounds.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/OrthogonalPolynomials/JacobiAsymptotics/BlockLowerBounds.lean) —
  Liouville–Jacobi oscillation block lower bounds on interior `Icc` intervals.
- [`WeightedL2Bounds.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/OrthogonalPolynomials/JacobiAsymptotics/WeightedL2Bounds.lean) —
  Sharp three-regime weighted $L^2$ Jacobi moment asymptotics (`jacobiWeightedL2Rate`,
  `integral_jacobiWeight_mul_jacobiPoly_sq_isTheta`) across subcritical, critical, and
  supercritical regimes.

## Verification

- Built and linted via `lake build` and `lake exe runLinter`.
- Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) across all
  eight leaf modules via `lake exe axioms --module`.

## Formalization Notes

This document records mathematical discrepancies found in the compiled LaTeX source
`main.tex` (`arXiv:2206.09901v2`, *Only Tails Matter:
Average-Case Universality and Robustness in the Convex Regime*, Leonardo Cunha, Gauthier
Gidel, Fabian Pedregosa, Damien Scieur, Courtney Paquette, 2022-06-20) under the paper's
standing assumptions, together with the verified Lean 4 repairs and compiling counterexamples
under standard Lean axioms.

### 1. Missing dimension factor $d$ in Theorem 2.5 (`thm: metrics`, `main.tex:350–358, 700–726`)

- **Compiled statement (`arXiv:2206.09901v2`)**: Under
  $\mathbb{E}[(\mathbf{x}_0 - \mathbf{x}^\star)(\mathbf{x}_0 - \mathbf{x}^\star)^\top] = R^2 I_d$
  and the normalized empirical spectral distribution
  $\mu_H = \frac{1}{d}\sum_{i=1}^d \delta_{\lambda_i}$, $\mu = \mathbb{E}_H[\mu_H]$, Theorem 2.5
  writes
  $\mathbb{E}[\|\mathbf{x}_t - \mathbf{x}^\star\|^2] = R^2 \int P_t^2(\lambda)\,d\mu(\lambda)$,
  $\mathbb{E}[f(\mathbf{x}_t) - f(\mathbf{x}^\star)] = \frac{R^2}{2} \int P_t^2(\lambda)\lambda\,d\mu(\lambda)$,
  and
  $\mathbb{E}[\|\nabla f(\mathbf{x}_t)\|^2] = R^2 \int P_t^2(\lambda)\lambda^2\,d\mu(\lambda)$.
  Line 705 writes $\mathbb{E}_H[\mathrm{tr}(g(H))] = \int g(\lambda)\,d\mu(\lambda)$, omitting
  the normalization factor $d$.
- **Mathematical discrepancy**: Because $\mu_H$ is normalized by $1/d$,
  $\mathbb{E}_H[\mathrm{tr}(g(H))] = d \int g(\lambda)\,d\mu(\lambda)$, introducing a factor of
  $d$ on the right-hand side of all three identities. The unscaled formulas hold when the
  initialization covariance is normalized to $(R^2 / d) I_d$.
- **Lean repair and counterexample**:
  - Normalized trace identity: `Papers.arxiv_2206_09901.ProbabilityTheory.integral_expectedSpectralDist_eq_trace`.
  - Repaired identities with factor $d$: `expected_sq_norm_sub_eq`, `expected_quadObj_eq`,
    `expected_sq_norm_quadGrad_eq`.
  - Normalized-covariance corollary without $d$: `expected_metrics_of_normalized_cov`.
  - Concrete $d = 2$ witness (`H` non-constant with eigenvalues $\{1, 2\}$ and $\{2, 3\}$,
    $R = 1$, one gradient step with $\alpha = 1/2$):
    `Papers.arxiv_2206_09901.ProbabilityTheory.ex_twoDimRandomQuad` proves
    $\mathbb{E}[\|\mathbf{x}_1 - \mathbf{x}^\star\|^2] = 1/4 = 2 \cdot (1/8)$,
    $\mathbb{E}[f(\mathbf{x}_1) - f(\mathbf{x}^\star)] = 1/4$, and
    $\mathbb{E}[\|\nabla f(\mathbf{x}_1)\|^2] = 5/4$, and `thm25_missing_dim_counterexample`
    explicitly refutes the unscaled right-hand sides.

### 2. Omitted reciprocal in Lemma B.1 (`lemma: to residual`, `main.tex:757–771`)

- **Compiled statement (`arXiv:2206.09901v2`)**: Line 769 writes
  $\delta_t = (\alpha_t + \gamma_t \delta_{t-1})$ ($\delta_0 = 0$) instead of
  $\delta_t = (\alpha_t + \gamma_t \delta_{t-1})^{-1}$, matching Algorithm 1 (line 429).
- **Lean repair and counterexample**:
  - Repaired recurrence: `Papers.arxiv_2206_09901.Polynomial.residualDelta` and
    `toResidualRecurrence`.
  - Counterexample (`Papers.arxiv_2206_09901.lemmaB1_paper_formula_ne`): for
    $\tilde{P}_t(\lambda) = (2 + \lambda)^t$, $\tilde{P}_0(0)/\tilde{P}_1(0) = 1/2 \neq 2 + 0\cdot 0$.

### 3. Inverted affine substitution in Lemma B.2 (`jacobi recurrence`, `main.tex:773–801`)

- **Compiled statement (`arXiv:2206.09901v2`)**: Lemma B.2 assumes $P_t(a\lambda + b) = \tilde{P}_t(\lambda)$
  and asserts $\alpha'_t = \alpha_t + b\beta_t$, $\beta'_t = a\beta_t$, $\gamma'_t = \gamma_t$.
  Lines 798–801 also invert the notation $\alpha_t, \beta_t$ relative to line 760 and use $n$ in
  place of $t$.
- **Mathematical discrepancy**: Under $P_t(a\lambda + b) = \tilde{P}_t(\lambda)$, substituting
  $m^{-1}(y) = (y - b)/a$ into line 777 gives $P_t(y) = (\alpha_t - (b/a)\beta_t + (\beta_t/a) y) P_{t-1}(y) + \gamma_t P_{t-2}(y)$.
  Conversely, $\alpha'_t = \alpha_t + b\beta_t$, $\beta'_t = a\beta_t$ holds for
  $P_t(\lambda) = \tilde{P}_t(a\lambda + b)$.
- **Lean repair and counterexample**:
  - Both directions proved: `Papers.arxiv_2206_09901.Polynomial.affineShiftRecurrence` and
    `affineShiftInvRecurrence`.
  - Counterexample (`Papers.arxiv_2206_09901.lemmaB2_paper_formula_ne`): for
    $\tilde{P}_1(\lambda) = \lambda$ ($\alpha_1 = 0, \beta_1 = 1$) and $m(\lambda) = 2\lambda + 1$,
    $P_1(m(\lambda)) = \tilde{P}_1(\lambda)$ requires $P_1(\lambda) = \frac{1}{2}\lambda - \frac{1}{2}$
    rather than $1 + 2\lambda$.

### 4. Typo and loop-index shift in Algorithm 1 (`algo: chebyshev`, `main.tex:414–435`)

- **Compiled statement (`arXiv:2206.09901v2`)**: In the numerator of $a_t$ (line 423),
  the final term inside the parentheses is written $2t^2 + 2$ instead of $2t^2 + 2t$. In
  addition, running the loop `t = 1, ..., T` evaluates the degree-$(t-1)$ ($k = t - 1$) coefficient
  formulas at index `t`, leaving step $t = 1$ using the $k = 1$ coefficients; conversely, the
  unseparated $k = t - 1$ rational formulas have removable poles at $t = 1$ ($k = 0$) along
  $\alpha + \beta = 0$ and $\alpha + \beta = -1$ (e.g., Chebyshev $\alpha = \beta = -1/2$) unless
  $k = 0$ is separated explicitly.
- **Lean repair and counterexample**:
  - Repaired coefficients and iteration (`gcmCoeffA`, `gcmCoeffB`, `gcmCoeffGamma`, `gcmDelta`,
    `gcmIter`) match the residual shifted Jacobi recurrence
    (`gcmIter_eq_aeval_shiftedResidualJacobiPoly`).
  - Counterexamples: `Papers.arxiv_2206_09901.gcm_algo1_paper_formula_ne` (numerator typo at
    $\alpha = \beta = 0, t = 2$) and `gcm_algo1_step_one_index_shift_ne` (step-1 linear
    coefficient $-15/7 \neq -3$ at $L = 1, \alpha = 1, \beta = 0$).

### 5. Sign and index typos in Laguerre formulas (`main.tex:807–809, 1066–1078`)

- **Compiled statement (`arXiv:2206.09901v2`)**: Line 808 writes
  $+\frac{t+\alpha-1}{t} L_{t-2}^\alpha(\lambda)$ instead of
  $-\frac{t+\alpha-1}{t} L_{t-2}^\alpha(\lambda)$ in the Laguerre three-term recurrence. In
  Appendix C, line 1068 writes $\sum_{k=0}^T L_t^\alpha(x) = L_t^{\alpha+1}(x)$ instead of
  $\sum_{k=0}^t L_k^\alpha(x) = L_t^{\alpha+1}(x)$, and line 1073 omits the square on $L_t^{\alpha+2}$.
- **Lean repair and counterexample**:
  - Repaired recurrence (`Papers.arxiv_2206_09901.Polynomial.genLaguerre_three_term`) and sum
    identity (`sum_genLaguerre_range_succ`).
  - Counterexample (`Papers.arxiv_2206_09901.laguerre_rec_paper_sign_ne`): at $t = 2, \alpha = 0, \lambda = 0$,
    the plus-sign RHS evaluates to $2 \neq 1 = L_2^0(0)$.

### 6. Exponent/boundary typos and `Θ` vs `∼` in Theorem 4.1 (`thm: jacobirates`, `main.tex:465–484, 831–845`)

- **Compiled statement (`arXiv:2206.09901v2`)**:
  1. In the double-critical case $\alpha = \tau + 1/2 \land \beta = \xi + l + 1/2$, lines 471 and 478
     write $t^{-2(\xi+2)\log t}$ and $t^{-2(\xi+3)\log t}$ (with $\log t$ inside the exponent)
     instead of $t^{-2(\xi+2)} \log t$ and $t^{-2(\xi+3)} \log t$ (cf. line 839).
  2. In the semi-critical boundary $(\alpha = \tau + 1/2 \land \beta < \xi + l + 1/2) \lor (\beta = \xi + l + 1/2 \land \alpha < \tau + 1/2)$,
     the `otherwise` branch omits the $\log t$ factor arising from Szegő's boundary case.
  3. Under Standing Assumption 4.1 (`HasEdgeConcentration L τ ξ ν`), Theorem 4.1 claims strict
     asymptotic equivalence $\mathbb{E}[\cdot] \sim C t^{e}$ as $t \to \infty$. Because Assumption 4.1
     constrains the density only up to $\Theta(\lambda^\xi)$ near $0$ and $\Theta((L-\lambda)^\tau)$
     near $L$, slow logarithmic oscillation of the density inside $(0, 1)$ keeps the ratio between
     positive constants without converging to any constant $C$.
  4. The statement invokes classical Jacobi orthogonal polynomials $P_t^{\alpha,\beta}$, which
     require $-1 < \alpha$ and $-1 < \beta$ for orthogonality and non-vanishing Algorithm 1
     denominators (`main.tex:423–428, 830`).
- **Lean repair and counterexamples**:
  - Complete 4-regime specification: `Papers.arxiv_2206_09901.Optimization.gcmAverageRate` and
    `expected_gcmIter_averageCase_rates` (`=Θ[Filter.atTop]`, under `-1 < α, -1 < β`).
  - Double-critical exponent counterexample: `gcm_critical_paper_exp_typo_counterexample`
    ($L = 1, \tau = \xi = -1/2, \alpha = 0, \beta = 1$).
  - Semi-critical missing-$\log t$ counterexample: `gcm_semicritical_missing_log_counterexample`
    ($L = 1, \tau = -1/2, \xi = 0, \alpha = 0, \beta = 0$).
  - Oscillatory non-convergence counterexamples under Assumption 4.1:
    `gcm_not_asymptotically_equiv_counterexample` and
    `gcm_not_asymptotically_equiv_isEquivalent_counterexample` (including a $d = 2$ random
    quadratic realization refuting `~[Filter.atTop]`).

### 7. Unconstrained $\alpha < -1/2$ boundary in Proposition 4.3 (`main.tex:552–572, 936–971`)

- **Compiled statement (`arXiv:2206.09901v2`)**: Proposition 4.3 defines $e_3$ (and $v(\alpha,\beta,l)$
  at line 942) with first branch $2(\alpha - \beta)$ whenever $\alpha > \beta - l$ (and
  $e_4 = 2(\alpha - \beta)$ for $\alpha > \beta - 2$). Line 553 also writes $\|\nabla f(\mathbf{x}_t) - f(\mathbf{x}^\star)\|$
  where $\|\nabla f(\mathbf{x}_t)\|^2$ (with initial factor $\|\mathbf{x}_0 - \mathbf{x}^\star\|^2$,
  omitted on both bounds in line 553) corresponds to $L^2 t^{e_4}$ and line 938; the Jacobi
  parameters implicitly satisfy $-1 < \alpha, -1 < \beta$.
- **Mathematical discrepancy**: On $-1 < \beta - l < \alpha < -1/2$ (including
  $-1 < \beta = \alpha < -1/2$), Szegő's Theorem 7.32.2 gives uniform interior behavior
  $|\tilde{P}_t^{\alpha,\beta}(\cos\theta)| = O(t^{-1/2})$ (line 958), while the normalization
  $|P_t^{\alpha,\beta}| = \Theta(t^{-\beta})|\tilde{P}_t^{\alpha,\beta}|$ and evaluation away
  from the endpoints give worst-case growth $\Theta(t^{-1 - 2\beta})$ rather than
  $O(t^{2(\alpha-\beta)}) = O(1)$. The sharp condition for the first branch is
  $\alpha > \beta - l \land -1/2 < \alpha$.
- **Lean repair and counterexample**:
  - Repaired exponent `gcmWorstCaseExp` and worst-case bounds `gcmIter_worstCase_rates`,
    `gcmIter_worstCase_rates_of_posSemidef_lipschitz`.
  - Counterexample (`Papers.arxiv_2206_09901.gcm_worstCase_paper_e3_counterexample`):
    at $\alpha = \beta = -3/4, L = 1, d = 2, H = \mathrm{diag}(1/2, 1), \mathbf{x}^\star = 0, \mathbf{x}_0 = e_0$,
    both $\beta - 1 < \alpha$ and $\beta - 2 < \alpha$ hold, yet both
    $f(\mathbf{x}_{2m}) - f(\mathbf{x}^\star)$ and $\|\nabla f(\mathbf{x}_{2m})\|^2$ grow as
    $\Omega((2m)^{1/2})$, disproving $O(t^{2(\alpha-\beta)}) = O(1)$.

### 8. `Θ` vs `∼` in Theorem 4.4 (`the: neste rates`, `main.tex:579–594, 974–1038`)

- **Compiled statement (`arXiv:2206.09901v2`)**: Theorem 4.4 states strict asymptotic
  equivalence $\mathbb{E}[f(\mathbf{x}_t) - f(\mathbf{x}^\star)] \sim C'_{1,\nu} \cdot \mathrm{rate}(t)$
  and $\mathbb{E}[\|\nabla f(\mathbf{x}_t)\|^2] \sim C'_{2,\nu} t^{-(\xi + 9/2)}$ under
  Standing Assumption 4.1 (`HasEdgeConcentration L τ ξ ν`).
- **Mathematical discrepancy**: Because Assumption 4.1 only constrains the density up to
  two-sided constants near $0$ and $L$, an oscillatory density near $0$ makes the Nesterov moment
  ratio oscillate without converging to any constant $C'_{1,\nu}$, even though the two-sided
  `Θ` bounds hold universally. (In the proof, line 980 also shifts $\xi$ by $l$ to match lines
  982–988, whereas lines 584–589 state the unshifted parameter.)
- **Lean repair and counterexample**:
  - Universal three-regime `=Θ[Filter.atTop]` theorem:
    `Papers.arxiv_2206_09901.Optimization.expected_nesterovIter_averageCase_rates`.
  - Oscillatory non-convergence counterexamples at $L = 1, \tau = 0, \xi = 0$:
    `exists_hasEdgeConcentration_nesterov_not_tendsto` and the $d = 2$ random SPD quadratic
    witness `nesterov_not_asymptotically_equiv_counterexample`.

### 9. Standing Assumption 4.1 domain and regularity (`main.tex:452–454, 885–905`)

- **Compiled statement (`arXiv:2206.09901v2`)**: The unnumbered Assumption at `main.tex:452–454`
  asks for a probability distribution $\nu_{\tau,\xi}$ supported in $(0, L]$ with
  $\nu'_{\tau,\xi}(x) > 0$ for $x \in [0, L]$, $d\nu_{\tau,\xi} = \Theta(\lambda^\xi)$ near $0$,
  and $d\nu_{\tau,\xi} = \Theta((L - \lambda)^\tau)$ near $L$.
- **Lean formalization (`HasEdgeConcentration`)**: `ProbabilityTheory.HasEdgeConcentration L τ ξ ν`
  makes explicit the forced integrability thresholds $0 < L$, $-1 < \tau$, and $-1 < \xi$ (necessary
  for any probability measure supported on $(0, L]$ with those edge tails) together with
  `ContinuousOn w (Set.Ioo 0 L)` and `∀ x ∈ Set.Ioo 0 L, 0 < w x` for the Lebesgue density `w`,
  which captures $\nu'_{\tau,\xi} > 0$ and supplies the continuity hypothesis required when
  applying van Assche's weak-convergence lemma (Lemma C.2, `main.tex:885–905`).

### 10. Degree bound and FOM correspondence in Proposition 2.2 (`main.tex:278, 306–312`)

- **Compiled statement (`arXiv:2206.09901v2`)**: Proposition 2.2 states that for iterates $\mathbf{x}_t$
  generated by a first-order method there exists a residual polynomial $P_t$ of degree $t$ with
  $\mathbf{x}_t - \mathbf{x}^\star = P_t(H)(\mathbf{x}_0 - \mathbf{x}^\star)$, and line 278 describes a one-to-one
  correspondence between residual polynomials and first-order methods.
- **Lean formalization**: `Optimization.exists_residualPoly_of_isFirstOrderMethod` establishes
  the sound forward existence of a residual polynomial `P` with `P.natDegree ≤ t` (since methods
  that stall, e.g., $\mathbf{x}_t = \mathbf{x}_0$, have residual polynomial $1$ of degree $0 < t$), while the
  uniform polynomial-to-algorithm correspondence across problem instances is formalized for
  oblivious and momentum first-order methods (`ObliviousFOM`, `obliviousFOMIter_sub_eq_aeval`,
  `momentumMethodIter_eq_aeval_momentumMethodPoly`).

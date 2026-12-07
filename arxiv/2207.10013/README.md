# On Entropic Tilting and Predictive Conditioning (`arXiv:2207.10013v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Emily Tallman and Mike West, *On Entropic Tilting and Predictive Conditioning* (`arXiv:2207.10013v2`), proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Formalization Notes

All references below are to the compiled LaTeX source `ET.tex` of Emily Tallman and Mike West, *On Entropic Tilting and Predictive Conditioning* (`arXiv:2207.10013v2`). Each discrepancy has a compiling counterexample on canonical carriers in `Papers/arxiv_2207_10013/Examples.lean` and a repaired formalization in the corresponding module.

### 1. Baseline Evaluation Point of the Conjugate KL Metric (`ET.tex` §1.3, line 106; §1.7, line 145)

- **Source statement**: Both sections write $\kappa(\mathbf{0}) = 0$ for the minimum of the Fenchel conjugate / minimized Kullback–Leibler divergence $\kappa(\mathbf{s})$, immediately after defining $\mathbf{s}_{\mathbf{0}} = E_p(\mathbf{s}(\mathbf{y}))$ as the baseline expected score corresponding to $\boldsymbol{\tau} = \mathbf{0}$.
- **Note**: The minimum value $0$ is attained at the baseline expected score $\mathbf{s}_{\mathbf{0}} = E_p[\mathbf{s}(\mathbf{y})]$, not at $\mathbf{s} = \mathbf{0}$ in general.
- **Counterexample (`Examples.lean`)**: `erratum_kl_at_zero_ne_zero` instantiates the shifted standard normal baseline $p = N(1, I_1)$ on $\mathbb{R}^1$ with score $s(y) = y$, showing $s_0 = E_p[y] = 1 \ne 0$, the target $s = 0$ is attained in the interior at $\tau = -1$, and $\kappa(0) = \mathrm{KL}_{p \mid f_{-1}} = \frac{1}{2} \ne 0$.
- **Formalization**: `scoreMean_zero`, `klDiv_scoreTiltedMeasure_zero` (`Defs.lean`), and `scoreCumulantConjugate_scoreMean_zero` (`ExponentialFamilyDuality.lean`) state the exact identity $\kappa(E_{f_0}[\mathbf{s}(\mathbf{y})]) = 0$.

### 2. Coordinatewise Monotonicity in Relaxed Entropic Tilting (`ET.tex` §1.7, lines 149–150)

- **Source statement**: Section 1.7 asserts that convexity of $\kappa(\mathbf{s})$ implies $\kappa(\mathbf{s}_1) > \kappa(\mathbf{s}) > \kappa(\mathbf{s}_{\mathbf{0}}) = 0$ for any elementwise ordered target vectors $\mathbf{s}_1 > \mathbf{s} > \mathbf{s}_{\mathbf{0}}$, and concludes that the optimal tilting vector at $\mathbf{s}$ minimizes KL divergence over all targets $\mathbf{s}_1 > \mathbf{s}$.
- **Note**: Convexity of $\kappa$ implies monotonicity along rays emanating from $\mathbf{s}_{\mathbf{0}}$ (i.e., $\mathbf{s}_{\mathbf{0}} + t(\mathbf{s} - \mathbf{s}_{\mathbf{0}})$ for $t \ge 0$), not along arbitrary coordinatewise increases $\mathbf{s}_1 > \mathbf{s}$ when $q \ge 2$. In dimension $q \ge 2$ with correlated scores, the optimal tilting multipliers $\boldsymbol{\tau}(\mathbf{s})$ can have negative components (as Section 4.2, line 385 notes), so increasing a coordinate with $\tau_j < 0$ can decrease $\kappa$.
- **Counterexample (`Examples.lean`)**: `erratum_ret_nonmonotone_bivNormal` instantiates the bivariate equicorrelated normal baseline $N(\mathbf{0}, \mathbf{V})$ with $\rho = 1/2$ and targets $\mathbf{s} = (2, 1/10) > (0, 0)$ and $\mathbf{s}_1 = (21/10, 1) > \mathbf{s}$ coordinatewise, showing $\kappa(\mathbf{s}_1) = 6.62 / 3 < 7.62 / 3 = \kappa(\mathbf{s})$ (i.e., $331/150 < 127/50$).
- **Formalized repair (`ExponentialFamilyDuality.lean`)**: `scoreCumulantConjugate_ray_mono`, `scoreCumulantConjugate_ray_mono_Icc`, and `scoreCumulantConjugate_ray_strictMono` establish general ray monotonicity from $\mathbf{s}_{\mathbf{0}}$; `ret_klDiv_scoreTiltedMeasure_le` and `ret_scoreCumulantConjugate_lt` establish global RET optimality and strict dominance whenever $\tau_j \ge 0$ for all $j$; and `ret_klDiv_scoreTiltedMeasure_le_oneDim` proves unconditional RET optimality in dimension $q = 1$.

### 3. Positive Definiteness of the Score Covariance Matrix (`ET.tex` §3.3, line 321)

- **Source statement**: After writing $V_f(\mathbf{s}(\mathbf{y})) = \partial^2 c(\boldsymbol{\tau}) / (\partial\boldsymbol{\tau}\partial\boldsymbol{\tau}')$, the text states without qualification: "That this is positive definite for all $\boldsymbol{\tau}$ is implied by, and implies, the convexity of $c(\boldsymbol{\tau})$."
- **Note**: Without minimality (non-degeneracy) of the score vector $\mathbf{s}(\mathbf{y})$, $c(\boldsymbol{\tau})$ is still convex, while $V_{f_\tau}(\mathbf{s}(\mathbf{y}))$ is only positive semidefinite; it is positive definite if and only if no nonzero linear combination $\langle \mathbf{v}, \mathbf{s}(\mathbf{y}) \rangle$ is $p$-almost surely constant.
- **Counterexample (`Examples.lean`)**: `erratum_cov_not_posDef_of_zero_score` takes the standard normal baseline $N(0, I_1)$ with identically zero score $s(y) \equiv 0$, where $c(\tau) \equiv 0$ is convex for all $\tau \in \mathbb{R}$ but $V_{f_0}(s(y)) = 0$ is not positive definite.
- **Formalized repair (`ExponentialFamily.lean`)**: `posSemidef_scoreCovMatrix` proves positive semidefiniteness for every interior $\boldsymbol{\tau}$, and `posDef_scoreCovMatrix_iff_isMinimalScore` proves that $(V_{f_\tau}(\mathbf{s}(\mathbf{y}))).\mathrm{PosDef}$ holds if and only if `IsMinimalScore p score`.

### 4. Factor of $1/2$ in the Quadratic Taylor Approximation of $\kappa(\mathbf{s})$ (`ET.tex` §3.6, line 361)

- **Source statement**: Section 3.6 writes the local quadratic approximation to the KL metric around $\mathbf{s}_0$ as $\kappa(\mathbf{s}) \approx (\mathbf{s} - \mathbf{s}_0)' \mathbf{V}^{-1} (\mathbf{s} - \mathbf{s}_0) = \boldsymbol{\tau}' \mathbf{V} \boldsymbol{\tau} / 2$.
- **Note**: Since $\nabla \kappa(\mathbf{s}_0) = \mathbf{0}$, $\nabla^2 \kappa(\mathbf{s}_0) = \mathbf{V}^{-1}$, and $\mathbf{s} - \mathbf{s}_0 \approx \mathbf{V}\boldsymbol{\tau}$, the second-order Taylor term in $\mathbf{s} - \mathbf{s}_0$ carries the factor $1/2$: $\kappa(\mathbf{s}) \approx \frac{1}{2}(\mathbf{s} - \mathbf{s}_0)' \mathbf{V}^{-1} (\mathbf{s} - \mathbf{s}_0) \approx \frac{1}{2}\boldsymbol{\tau}' \mathbf{V} \boldsymbol{\tau}$ (matching Section 4.2, line 381).
- **Counterexample (`Examples.lean`)**: `erratum_taylor_half_factor` proves $\frac{1}{2} \mathbf{s}' \boldsymbol{\Lambda} \mathbf{s} \ne \mathbf{s}' \boldsymbol{\Lambda} \mathbf{s}$ for every $\mathbf{s} \ne \mathbf{0}$ at $\rho = 0$ ($\mathbf{V} = \boldsymbol{\Lambda} = \mathbf{I}_2$).
- **Formalized repair (`ExponentialFamilyDuality.lean`)**: `scoreCumulantConjugate_taylor_two` and `scoreCumulantConjugate_scoreMean_taylor_two` prove the second-order Taylor expansions with the exact factor $1/2$.

### 5. Sign Condition on $\rho$ in the Bivariate Normal Reciprocal Cone (`ET.tex` §4.2, line 387)

- **Source statement**: Section 4.2 states without restricting the sign of $\rho$ that values of $\boldsymbol{\tau}$ satisfying $\tau_2 \ge \max\{-\rho \tau_1, -\tau_1/\rho\}$ imply expected scores $\mathbf{s} = \mathbf{V}\boldsymbol{\tau} \ge \mathbf{s}_{\mathbf{0}} = \mathbf{0}$.
- **Note**: The inequalities $s_1 = \tau_1 + \rho\tau_2 \ge 0$ and $s_2 = \rho\tau_1 + \tau_2 \ge 0$ are equivalent to $\tau_2 \ge \max\{-\rho\tau_1, -\tau_1/\rho\}$ when $0 < \rho < 1$, whereas when $-1 < \rho < 0$, dividing $\tau_1 + \rho\tau_2 \ge 0$ by $\rho < 0$ reverses the inequality to $-\rho\tau_1 \le \tau_2 \le -\tau_1/\rho$.
- **Counterexample (`Examples.lean`)**: `erratum_bivNormal_cone_neg_rho` exhibits $\rho = -1/2$ and $\boldsymbol{\tau} = (-1, 3)$, which satisfies $\max\{-\rho \tau_1, -\tau_1/\rho\} = -1/2 \le 3 = \tau_2$ yet gives $(V\boldsymbol{\tau})_1 = -5/2 < 0$.
- **Formalized repair (`Examples.lean`)**: `equicorr_nonneg_mean_iff_pos_rho` ($0 < \rho < 1$) and `equicorr_nonneg_mean_iff_neg_rho` ($-1 < \rho < 0$) establish the exact necessary and sufficient cone inequalities for both signs of $\rho$.

### 6. Equal-Quantile Target Probabilities (`ET.tex` §5.1, line 420)

- **Source statement**: After requiring $s_i > 0$ for $i = 1, \dots, q$ and $\mathbf{1}'\mathbf{s} < 1$ on line 418, line 420 writes "$s_i = q/(q+1)$ for each $i = 1{:}q$ defines equal quantile regions", followed on line 423 by "the target constraints impose $\mathbf{f}$ as the endpoints of the $100/(q+1)\%$ probability intervals".
- **Note**: Setting $s_i = q/(q+1)$ for each $i = 1, \dots, q$ gives $\mathbf{1}'\mathbf{s} = q^2/(q+1) > 1$ for every $q \ge 2$, violating $\mathbf{1}'\mathbf{s} < 1$; equal $1/(q+1)$ probability intervals correspond to $s_i = 1/(q+1)$ for $i = 1, \dots, q$ (so $\mathbf{1}'\mathbf{s} = q/(q+1) < 1$ and $s_{q+1} = 1/(q+1)$).
- **Counterexample (`Examples.lean`)**: `erratum_equalQuantile_sum_gt_one` verifies $\sum_{i=1}^2 \frac{2}{2 + 1} = \frac{4}{3} > 1$ for $q = 2$.
- **Formalized repair (`QuantileTilting.lean`)**: `equalQuantileProbs_pos_and_sum_lt_one`, `cdf_map_scoreTiltedMeasure_equalQuantile`, and `quantile_map_scoreTiltedMeasure_equalQuantile` prove positivity, $\mathbf{1}'\mathbf{s} < 1$, and exact $(i/(q+1))$-th quantile matching for $s_i = 1/(q+1)$.

### 7. Euler–Lagrange Integrand and Partial Derivative (`ET.tex` §2.4, lines 257–258)

- **Source statement**: Section 2.4 writes $H(\mathbf{y}, z) = z \log(z / p(\mathbf{y})) + \boldsymbol{\tau}'\mathbf{s} - z\boldsymbol{\tau}'\mathbf{s}(\mathbf{y})$ and $h(\mathbf{y}, z) = \partial_z H(\mathbf{y}, z) = 1 + \log(z) - \boldsymbol{\tau}'\mathbf{s}(\mathbf{y})$.
- **Note**: Including the constant $\boldsymbol{\tau}'\mathbf{s}$ inside the integrand assumes $\int d\mathbf{y} = 1$ (which fails for general non-probability reference measures $\mu$), and differentiating $z \log(z / p(\mathbf{y}))$ with respect to $z$ retains the $-\log p(\mathbf{y})$ term: $\partial_z H(\mathbf{y}, z) = 1 + \log(z / p(\mathbf{y})) - \boldsymbol{\tau}'\mathbf{s}(\mathbf{y})$.
- **Counterexample (`Examples.lean`)**: `erratum_eulerLagrange_integrand` exhibits counting measure on `Fin 2` (where $\mu(\Omega) = 2 \ne 1$, giving $1 \ne 0$ for the integrated Lagrangian) and $p = 2, z = 1, \tau = 0$ (where $1 + \log(1/2) \ne 1 + \log 1$).
- **Formalized repair (`Variational.lean`)**: `etEulerLagrangeIntegrand` defines $H(y, z) = z \log(z / p(y)) - z \langle \boldsymbol{\tau}, \mathbf{s}(y) \rangle$ (keeping $\langle \boldsymbol{\tau}, \mathbf{s} \rangle$ outside the integral), `hasDerivAt_etEulerLagrangeIntegrand` proves $\partial_z H(y, z) = 1 + \log(z / p(y)) - \langle \boldsymbol{\tau}, \mathbf{s}(y) \rangle$, and `etEulerLagrange_stationary_iff` characterizes stationarity as $f(y) = p(y)\exp(\langle \boldsymbol{\tau}, \mathbf{s}(y) \rangle - 1)$.

## Source & Attribution

- **Title**: *On Entropic Tilting and Predictive Conditioning*
- **Author(s)**: Emily Tallman, Mike West
- **Copyright**: Copyright © 2022 Emily Tallman, Mike West (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.10013 (`arXiv:2207.10013v2`); arXiv stat.ME (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all mathematical definitions, variational derivations, exponential-family duality theorems, analytical examples, and marginal quantile-constraint results in `ET.tex` (§1–§5):

1. **Foundations, Bayes' factors, estimating equations, and importance sampling (§1.1–§1.6)**: exponentially tilted measures `scoreTiltedMeasure`, natural parameter domain `tiltedIntegrableExpSet`, cumulant generating function `scoreCumulant`, normalizing constant `tiltedNormalizingConst`, expected score `scoreMean`, Kullback–Leibler identity $\mathrm{KL}_{p \mid f_\tau} = \langle \tau, s \rangle - c(\tau)$, universal existence for bounded scores, Cauchy non-existence, log Bayes' factors and 50:50 prior calibration `posteriorProb5050`, estimating equation `etMomentEq`, and normalized importance sampling weights `tiltedISWeights` with effective sample size bounds $1 \le \mathrm{ESS} \le I$.
2. **Relaxed Entropic Tilting (RET) and Maximum Entropy (§1.7–§1.8)**: ray monotonicity of the Fenchel conjugate KL metric $\kappa(s)$, global KL optimality under inequality constraints $E_g[s_j(y)] \ge E_{f_\tau}[s_j(y)]$ when $\tau \ge 0$ coordinatewise (and unconditionally in dimension $q = 1$), and equivalence between KL minimization and Shannon / relative differential entropy maximization (`shannonEntropyReal` for discrete uniform baselines, and `relDiffEntropy` / `diffEntropy` for arbitrary nonzero reference measures including improper flat priors such as Lebesgue `volume`).
3. **Variational and information-geometric proofs (§2.1–§2.5)**: discrete Lagrange multipliers with diagonal positive-definite Hessian $\mathrm{diag}(f_i^{-1})$, global discrete KL optimality and uniqueness, normalization-coordinate augmentation, finite-partition discretization together with $n \to \infty$ mesh-refinement limits for cumulants, tilted expectations, score means, KL divergences, and setwise probabilities, first-principles Gâteaux first and second variations (both Dirac-atom perturbations and general-measure relative perturbations $|h(y)| \le M f(y)$ supporting vanishing-tail densities on $\mathbb{R}$), Euler–Lagrange functional calculus, and the general Csiszár–Pythagorean decomposition.
4. **Regular exponential family geometry and perturbation expansions (§3.1–§3.6)**: parameter and mean identifiability under `IsMinimalScore`, convexity and strict convexity of $c(\tau)$ via Hölder's inequality, moment existence in $L^q$, Fréchet derivatives $\nabla_\tau c(\tau) = E_{f_\tau}[s(y)]$ and $\nabla_\tau E_{f_\tau}[s(y)] = V_{f_\tau}(s(y))$, coordinate monotonicity, local inverse Jacobian $\partial\tau/\partial s' = V_{f_\tau}(s(y))^{-1}$, gradient and Hessian duality $\nabla_s \kappa(s) = \tau(s)$ and $\nabla^2_s \kappa(s) = V_{f_\tau}(s(y))^{-1}$, global convexity of $\kappa$, and first- and second-order Taylor expansions around the baseline.
5. **Theoretical examples (§4.1–§4.2)**: univariate Poisson mean tilting (linearity of $c(\tau(s)) = s - \mu$, strict convexity of $\kappa(s)$, and non-convexity of KL in $\tau$) and bivariate equicorrelated normal mean tilting (tilted Gaussian $N(V\tau, V)$, coordinate inversion $\tau = \Lambda s$, sign-region classifications, reciprocal cone characterizations for $0 < \rho < 1$ and $-1 < \rho < 0$, and joint convexity).
6. **Marginal quantile constraints (§5.1–§5.4)**: extended interval partitions $\mathcal{I}_i = (f_{i-1}, f_i]$, indicator scores `quantileScore`, universal existence, cumulative marginal CDF and quantile correspondence, closed-form cumulant and inverse mean map, coordinate monotonicity and cross-antitonicity, closed-form analytic solution $\tau_i = \log((s_{0,q+1} s_i)/(s_{q+1} s_{0,i}))$ via Sherman–Morrison inversion, uniqueness, closed-form KL divergence, two-quantile extreme constraints, and $(q + 1)$-valued discrete importance sampling weights for `totalScore`, `fstScore`, `ratioScore`, and `invRatioScore`.

In Section 5.4 (`ET.tex` lines 480–558), all structural results on the $(q + 1)$-valued discrete importance weights, normalized density ratios, and quartile constraints are formalized for general baseline distributions and the paper's score functions; the synthetic Monte Carlo simulation histograms and approximate empirical ESS percentages shown in Figures 2–6 are numerical illustrations rather than formal theorems. Statement discrepancies identified during formalization are documented with compiling counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2207_10013/Defs.lean`: Core definitions (`scoreTiltedMeasure`, `tiltedIntegrableExpSet`, `scoreCumulant`, `tiltedNormalizingConst`, `scoreMean`, `etMomentEq`, `posteriorProb5050`, `tiltedISWeights`) and §1.1–§1.6 identities.
- `Papers/arxiv_2207_10013/Variational.lean`: Discrete Lagrange multipliers, diagonal Hessian, partition discretization and $n \to \infty$ mesh-refinement limits, general-measure Gâteaux variations for vanishing-tail densities, and Euler–Lagrange functional calculus (§2.1–§2.4).
- `Papers/arxiv_2207_10013/CsiszarMaxEnt.lean`: Csiszár–Pythagorean identity, global KL projection optimality/uniqueness, and discrete/continuous MaxEnt equivalence for general nonzero (possibly infinite/improper) reference measures (§1.8, §2.5).
- `Papers/arxiv_2207_10013/ExponentialFamily.lean`: Minimality, parameter identifiability, Hölder convexity of $c(\tau)$, $L^q$ moments, $\nabla_\tau c(\tau) = E_{f_\tau}[s(y)]$, coordinate monotonicity, and covariance positive definiteness (§3.1–§3.3).
- `Papers/arxiv_2207_10013/ExponentialFamilyDuality.lean`: Injectivity of `scoreMean`, $\nabla_\tau E_{f_\tau}[s(y)] = V_{f_\tau}(s(y))$, Fenchel conjugate $\kappa(s)$, local inverse theorem, gradient/Hessian duality, Taylor expansions, and Relaxed Entropic Tilting (§1.7, §3.1, §3.3–§3.6).
- `Papers/arxiv_2207_10013/Examples.lean`: Univariate Poisson and bivariate equicorrelated normal mean tilting (§4.1–§4.2), plus compiling counterexamples for all statement discrepancies in `arXiv:2207.10013v2`.
- `Papers/arxiv_2207_10013/QuantileTilting.lean`: Marginal quantile partitions, indicator scores, cumulative CDF/quantile characterizations, Sherman–Morrison analytic solution, uniqueness, KL formula, two-quantile constraints, and $(q + 1)$-valued importance weights (§5.1–§5.4).

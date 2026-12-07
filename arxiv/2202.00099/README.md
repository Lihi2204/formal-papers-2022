# Dynamic Origin-Destination Matrix Estimation in Urban Traffic (`arXiv:2202.00099v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical models, gradient and stochastic-approximation calculus, quadratic line search, constraint-feasibility bisection, neural-network and $k$-nearest-neighbor surrogate estimators, basinhopping global search invariants, synthetic $4 \times 4$ urban grid combinatorics, and linear-algebraic demand underdetermination analysis from `arXiv:2202.00099v2`.

## Formalization Notes

The notes below record four mathematical statement discrepancies encountered while formalizing the compiled LaTeX source `main.tex` (`arXiv:2202.00099v2`), together with their Lean 4 counterexamples and amended formulations. Separate harmless typographical slips that do not affect formal theorem statements are listed briefly at the end for traceability.

---

### 1. Row-Major Prose vs. Column-Major Vectorization Formula (Section 3, Lines 461–467)

* **Source location**: `main.tex` (`arXiv:2202.00099v2`), Section 3 (Notation and Problem Statement, Eq. (1)), lines 461–467.
* **Note**: In lines 462–464, the text states *"given a matrix $\mathbf{A} \in \mathbb{R}_{+}^{p_1 \times p_2}$, we concatenate consecutive rows of the matrix in a column vector"*, whereas the immediately following displayed definition on line 466 writes
  $$\mathrm{vec}(\mathbf{A}) = \mathbf{a} = \left[a_{11},\dots, a_{p_1 1},\dots, a_{12}, \dots, a_{p_1 2}, \dots, a_{p_1 p_2}\right]^\top \in \mathbb{R}^{p_1 \cdot p_2},$$
  which stacks consecutive **columns** of $\mathbf{A}$ (column-major order) rather than consecutive rows (row-major order). For any $p_1, p_2 \ge 2$, the two maps disagree whenever an off-diagonal entry is asymmetric.
* **Lean counterexample**: `TrafficDODE.exists_vecColMajor_ne_vecRowMajor` in [`ProblemFormulation.lean`](Papers/arxiv_2202_00099/ProblemFormulation.lean), exhibiting a nonnegative $2 \times 2$ real matrix $\mathbf{A} \in \mathbb{R}_+^{2 \times 2}$ with $\mathrm{vec}_{\mathrm{col}}(\mathbf{A}) \neq \mathrm{vec}_{\mathrm{row}}(\mathbf{A})$.
* **Resolution**: Both linear isomorphisms (`TrafficDODE.vecColMajorLinearEquiv` and `TrafficDODE.vecRowMajorLinearEquiv`) are formalized, and both are proved to preserve the Euclidean $\ell^2$ norm (`TrafficDODE.l2GridNorm_vecColMajor`, `TrafficDODE.l2GridNorm_vecRowMajor`), so all downstream discrepancy and objective definitions indexed directly over $W \times S$ and $Q \times S$ are invariant under the ordering convention.

---

### 2. Missing Square Exponent in the Denominator of $g^{(2)}_{ws}$ (Section 4.1.1, Line 765)

* **Source location**: `main.tex` (`arXiv:2202.00099v2`), Section 4.1.1 (An Assignment Matrix-based Approach), Eq. (12), lines 754–767.
* **Note**: Under the causal assignment-matrix relation $c_{qr} = \sum_{w \in W,\, s \le r} p_{qrws} x_{ws}$ (Eq. (9)) and the normalized count-discrepancy definition
  $$f^{(2)}(\mathbf{c}(\mathbf{x}), \hat{\mathbf{c}}) = \frac{\sqrt{\sum_{q \in Q,\, s \in S} (c_{qs} - \hat{c}_{qs})^2}}{\sqrt{\sum_{q \in Q,\, s \in S} \hat{c}_{qs}^2}}$$
  (Eq. (6)), Eq. (12) states the partial derivative as
  $$g^{(2)}_{ws} = \frac{\partial f^{(2)}}{\partial x_{ws}} = \frac{\sum_{q' \in Q,\, r' \in S,\, r' \ge s} (c_{q'r'} - \hat{c}_{q'r'}) \cdot p_{q'r'ws}}{\sqrt{\sum_{q' \in Q,\, r' \in S} (c_{q'r'} - \hat{c}_{q'r'})^2} \cdot \sqrt{\sum_{q' \in Q,\, r' \in S} \hat{c}_{q'r'}}},$$
  omitting the exponent $2$ on $\hat{c}_{q'r'}$ inside the second square root (compare Eq. (11), where $\tilde{x}_{w's'}^2$ is squared). For integer sensor counts $\hat{\mathbf{c}} \in \mathbb{Z}_+^{n_Q \cdot n_S}$, $\sum \hat{c}_{q'r'} = \sum \hat{c}_{q'r'}^2$ holds if and only if every $\hat{c}_{q'r'} \in \{0, 1\}$ (`TrafficDODE.sum_nat_eq_sum_sq_iff_le_one`, `TrafficDODE.secondGradPaper_nat_eq_secondGradExact_iff`); whenever any sensor records $\hat{c}_{q'r'} \ge 2$ vehicles and the numerator is nonzero, the printed formula differs from $\partial f^{(2)} / \partial x_{ws}$.
* **Lean counterexample**: `TrafficDODE.exists_secondGradPaper_ne_hasDerivAt` in [`GradientCalculus.lean`](Papers/arxiv_2202_00099/GradientCalculus.lean), constructing a positive-demand, valid assignment-matrix ($p = 1 \in [0, 1]$), positive integer sensor-count ($\hat{c} = 4 \in \mathbb{Z}_+$) instance with $\mathbf{c}(\mathbf{x}) \neq \hat{\mathbf{c}}$ where `secondGradExact = 1 / 4`, `secondGradPaper = 1 / 2`, `HasDerivAt` holds for `secondGradExact`, and `¬ HasDerivAt` holds for `secondGradPaper`.
* **Formalized statement**: `TrafficDODE.secondGradExact`, `TrafficDODE.hasFDerivAt_countDiscrepancy_assignMat`, `TrafficDODE.hasDerivAt_countDiscrepancy_assignMat_coord`, `TrafficDODE.hasDerivAt_dodeObjective_assignMat_dir`, and `TrafficDODE.strict_descent_amDescentDirExact` in [`GradientCalculus.lean`](Papers/arxiv_2202_00099/GradientCalculus.lean), replacing $\sqrt{\sum \hat{c}_{q'r'}}$ by $\sqrt{\sum \hat{c}_{q'r'}^2}$ (under the standard non-degeneracy guard $\mathbf{c}(\mathbf{x}) \neq \hat{\mathbf{c}}$ avoiding the Euclidean cone kink characterized by `TrafficDODE.differentiableAt_demandDiscrepancy_iff`).

---

### 3. Universal Instead of Existential Quantifier in Algorithm 1 Generation Check (Section 4.1.3, Line 891)

* **Source location**: `main.tex` (`arXiv:2202.00099v2`), Section 4.1.3 (Determining Step Lengths), Algorithm 1 (`DetermineMaxStepRate`), line 891 (and return specification on line 907).
* **Note**: The generation constraints (Eq. (7), line 677) require that **every** origin $i \in O$ satisfy $\sum_{j \in D,\, w = (i, j) \in W,\, s \in S} x_{ws} \le o_i$, and line 907 specifies that `DetermineMaxStepRate` returns *"the largest positive step rate that does not violate any constraints"*. However, the backtracking `if` condition on line 891 writes
  $$\sum_{j \in D,\, w = (i, j) \in W,\, s \in S} \breve{x}_{ws} > o_i \;\;\forall i \in O,$$
  which triggers backtracking only when **every** origin $i \in O$ simultaneously exceeds its trip-generation cap $o_i$, rather than when **at least one** origin $i \in O$ exceeds $o_i$. Whenever $|O| \ge 2$ and one origin exceeds its cap while another remains strictly within its cap (and not all variables sit at box bounds), the literal condition fails to backtrack and accepts a constraint-violating step rate.
* **Lean counterexample**: `TrafficDODE.exists_alg1_literal_misses_violation` in [`LineSearch.lean`](Papers/arxiv_2202_00099/LineSearch.lean), exhibiting a two-origin, two-OD-pair feasible box state where origin $0$ exceeds $o_0$, origin $1$ satisfies $o_1$, not all box bounds are binding (`¬ AllBoundsBinding`), `Alg1ViolatesAny` holds, and `¬ Alg1ViolatesLiteral`.
* **Formalized statement**: `TrafficDODE.Alg1ViolatesAny`, `TrafficDODE.repairedMaxStepRate`, `TrafficDODE.repairedMaxStepRate_spec`, and `TrafficDODE.repairedMaxStepRate_alg1_spec` in [`LineSearch.lean`](Papers/arxiv_2202_00099/LineSearch.lean), replacing $\forall i \in O$ by $\exists i \in O$ in the violation test and proving finite bisection termination within tolerance $\epsilon_1 > 0$.

---

### 4. Congestion Delay Percentage Conversion Slip (Section 5, Lines 1245–1246)

* **Source location**: `main.tex` (`arXiv:2202.00099v2`), Section 5 (Experimental Setup), lines 1245–1246.
* **Note**: Reporting the ratio of average congestion delay ($52\,\mathrm{s}$) to average total travel time ($338\,\mathrm{s}$), the text writes `52 seconds / 338 seconds = 0.15%`, omitting the factor of $100$ when converting the decimal fraction $52 / 338 = 2 / 13 \approx 0.1538$ to a percentage ($15.38\%$, not $0.15\% = 0.0015$).
* **Lean verification**: `TrafficDODE.delay_ratio_eq_two_div_thirteen`, `TrafficDODE.delay_ratio_gt_fifteen_percent`, `TrafficDODE.delay_ratio_lt_sixteen_percent`, and `TrafficDODE.delay_ratio_ne_zero_point_fifteen_percent` in [`ExperimentalSetup.lean`](Papers/arxiv_2202_00099/ExperimentalSetup.lean), proving $(52 : \mathbb{R}) / 338 = 2 / 13 \in (0.15, 0.16)$ and $(52 : \mathbb{R}) / 338 \neq 0.15 / 100$.

---

### Minor Typographical Notes

The following typographical slips in `main.tex` do not affect mathematical meaning and are handled directly via standard notation:

* **Section 5, line 1271 (RMSE display, Eq. (24))**: writes $\left(\frac{1}{n}\sum_{j = 1}^{n} (y_i - \hat{y}_i)^2\right)^{1/2}$ with summation dummy $j$ and summand index $i$; formalized via `NumericalAnalysis.rootMeanSquareError`.
* **Section 6.3.1, line 1406**: prose writes *"the corresponding vector of observed arc counts $\mathbf{c}(\mathbf{x})$"* where $\hat{\mathbf{c}}$ is meant.
* **Appendix B, lines 1769–1775**: writes $n$ instead of network depth $m_d$ in $\mathcal{W} = \{\mathbf{W}_1, \dots, \mathbf{W}_n\}$, $\mathcal{B} = \{\mathbf{b}_1, \dots, \mathbf{b}_n\}$, and $\sum_{i=1}^n \|\mathbf{W}_i\|_2^2$ in the FNN training objective while the FNN estimator composes $h_{m_d} \circ \dots \circ h_1$; formalized consistently over the full chain `NeuralNetwork.ANNChain` via `TrafficDODE.annChainWeightPenaltySq`.

## Source & Attribution

* **Title**: *A Comparison of Different Approaches to Dynamic Origin-Destination Matrix Estimation in Urban Traffic*
* **Authors**: Nicklas Sindlev Andersen, Marco Chiarandini, and Kristian Debrabant (University of Southern Denmark)
* **Source**: [https://arxiv.org/abs/2202.00099](https://arxiv.org/abs/2202.00099) — formalized from `arXiv:2202.00099v2` (`2022-01-31`, `main.tex`)
* **Copyright**: Copyright © 2022 Nicklas Sindlev Andersen, Marco Chiarandini, and Kristian Debrabant, retained under the source paper license below
* **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (full legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
* **Disclaimer of Warranties**: The original paper is provided on an "as-is" basis without warranties or conditions of any kind, as set forth in Section 5 of `CC BY 4.0` ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
* **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2202_00099.lean` and `Papers/arxiv_2202_00099/*.lean`) together with this `README.md` constitute an AI-generated formal mathematical translation and adaptation of the preprint `arXiv:2202.00099v2` into Lean 4. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Scope

* **Mathematical coverage vs. empirical software execution**: All mathematical definitions, optimization formulations, analytical derivatives, finite-difference stochastic estimators, polynomial line-search equations, constraint-clamping and bisection procedures, machine-learning architectures and cross-validation estimators, surrogate regret bounds, synthetic $4 \times 4$ grid counts, and rank-nullity non-identifiability properties in Sections 3–7 and Appendices A–B are formalized. External software runs of the C++/Python SUMO mesoscopic traffic simulator (`gaw1998` heuristic SUE iteration), Sobol quasi-random point generation, and empirical wall-clock/RMSE benchmarks from Python `scikit-learn`/`SciPy` executions (Table 1 and Figures 1–6) are external computational experiments; SUMO's Dynamic Traffic Assignment (DTA) map is represented at its exact paper signature $\Gamma \colon \mathbb{R}_+^{m \cdot n_S} \to \mathbb{Z}_+^{n_Q \cdot n_S}$ (`TrafficDODE.dtaReal`) alongside the causal assignment-matrix operator `TrafficDODE.assignMatCounts` and neural/$k$-NN surrogates.
* **Statement discrepancies**: Four compiled-source statement discrepancies (matrix vectorization ordering in Eq. (1), a missing square exponent in the denominator of $g^{(2)}_{ws}$ in Eq. (12), a universal rather than existential origin quantifier in Algorithm 1 line 891, and a factor-of-$100$ percentage slip in Section 5) are documented with compiling counterexamples and adjusted formulations in `## Formalization Notes`.

## Section-to-Module Mapping

All paper-specific declarations reside in `namespace Papers.arxiv_2202_00099.TrafficDODE` and are re-exported by the root umbrella [`Papers/arxiv_2202_00099.lean`](Papers/arxiv_2202_00099/):

| Module | Paper Sections (`main.tex`) | Mathematical Contents |
|:--- |:--- |:--- |
| [`ProblemFormulation.lean`](Papers/arxiv_2202_00099/ProblemFormulation.lean) | Section 3 (Eqs. (1)–(5)), Section 4 (Eqs. (6)–(7)), Section 5 (RMSE) | Directed `TrafficNetwork`, non-self-loop `odPairs`, time discretization `timeSubinterval`, column- and row-major vectorizations (`vecColMajor`, `vecRowMajor`), relative $\ell^2$ discrepancies (`demandDiscrepancy`, `countDiscrepancy`), `dodeObjective`, `boxFeasibleSet`, `generationFeasibleSet`, `dodeFeasibleSet` convexity/compactness, Weierstrass global minimum existence, and RMSE identities |
| [`GradientCalculus.lean`](Papers/arxiv_2202_00099/GradientCalculus.lean) | Section 4.1, Section 4.1.1 (Eqs. (8)–(13)), Appendix A | Causal linear relation `assignMatCounts`, exact Fréchet/directional/partial derivatives of $f^{(1)}$ (`firstGradCoord`, `hasFDerivAt_demandDiscrepancy`) and $f^{(2)}$ (`secondGradExact`, `hasFDerivAt_countDiscrepancy_assignMat`), cone-kink characterization, Eq. (12) counterexample (`exists_secondGradPaper_ne_hasDerivAt`), and strict local descent (`strict_descent_amDescentDirExact`) |
| [`SPSA.lean`](Papers/arxiv_2202_00099/SPSA.lean) | Section 4.1.2 (Eq. (14)) | Rademacher ($\pm 1$ Bernoulli) perturbations `IsRademacherVec`, reciprocal invariance `recipPerturbVec_eq_self`, decaying and fixed integer-compatible schedules (`spsaStepSchedule`, `spsaFixedStep`, `spsa_integer_perturbation`), one-sided estimator `spsaOneSidedGrad` / `spsaCountGrad`, uniform Bernoulli product measure bridges, exact finite-step quadratic unbiasedness (`rademacherExpectation_spsaOneSidedGrad_quadratic`), Spall $b \to 0$ asymptotic unbiasedness, and $O(b^2)$ cubic bias sharpness |
| [`LineSearch.lean`](Papers/arxiv_2202_00099/LineSearch.lean) | Section 4.1.3 (Eqs. (15)–(17), Algorithm 1) | Univariate `lineSearchFun`, quadratic completion of squares (`quadPoly_eq_min_add_sq`, `quadPoly_min_unique`), equally spaced `sampleGrid`, explicit 3-point quadratic interpolation (`threePointQuadCoeffs_unique`), Vandermonde normal equations (`isMin_quadLeastSquaresError_iff_normalEq`, `existsUnique_isMin_quadLeastSquaresError_of_three_distinct`), box clamping `clampBox`, Algorithm 1 quantifier counterexample (`exists_alg1_literal_misses_violation`), and verified bisection (`repairedMaxStepRate_alg1_spec`) |
| [`MLModels.lean`](Papers/arxiv_2202_00099/MLModels.lean) | Section 4.2.2 (Eq. (19)), Appendix B (FNN and $k$-NN) | ReLU hidden-layer / linear-output Feed-Forward Networks (`ANNChain.realize NeuralNetwork.relu`), transpose weight convention (`affineLayerOfTranspose`), squared Frobenius weight regularization (`annChainWeightPenaltySq`, `fnnPointLoss`, `fnnDatasetLoss`), Euclidean $k$-NN existence/uniqueness/convex-hull bounds (`IsKNearestSet`, `knnPredict`), and $K$-fold cross-validation MSE pooling (`cvScore_foldMSE_eq_globalMSE`, `equalKFoldPartition`) |
| [`SurrogateOptimization.lean`](Papers/arxiv_2202_00099/SurrogateOptimization.lean) | Section 4.2.1–4.2.3, Section 6.3.2, Section 7 | Supervised dataset `dtaDatasetSample`, active-sensor subset robustness (`restrictedCountDiscrepancy`), surrogate Lipschitz error and optimization regret bounds (`dodeObjective_surrogateMinimizer_le`), FNN surrogate global minimum attainment (`exists_isMinOn_fnn_surrogateObjective`), Metropolis-accepted `basinhopping` feasibility and best-value monotonicity (`f_basinhoppingBest_antitone`), and rank-nullity OD demand non-identifiability (`exists_distinct_feasible_demand_same_assignMatCounts`, `card_countVars_lt_card_demandVars` $192 < 528$) |
| [`ExperimentalSetup.lean`](Papers/arxiv_2202_00099/ExperimentalSetup.lean) | Section 4.1.4, Section 5, Section 6.1–6.2 (Table 2) | $4 \times 4$ grid network counts ($16$ nodes, $48$ directed arcs, $12$ perimeter zones, $132$ OD pairs, $528$ demand variables, $192$ count variables, $900\,\mathrm{s}$ intervals), LD and HD prior seed bounds and uniform expectations ($17/20$ and $21/20$), congestion delay ratio arithmetic ($52/338 = 2/13$), FNN hidden-width and $k$-NN neighbor grids ($\lfloor 2^{38/7}\rfloor = 43$), and per-iteration DTA budgets |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system PaperLib
lake exe axioms --module Papers.arxiv_2202_00099
```

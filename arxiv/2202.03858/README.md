# On Solving Robust Log-Optimal Portfolio: A Supporting Hyperplane Approximation Approach

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Author**: Chung-Han Hsieh
- **Source**: `arXiv:2202.03858v1` (*European Journal of Operational Research*, 2023, DOI `10.1016/j.ejor.2023.09.040`)
- **Axiom profile**: standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); zero custom or external axioms

## Formalization Notes

All notes below refer to the compiled LaTeX source `main.tex` of
Chung-Han Hsieh, *On Solving Robust Log-Optimal Portfolio: A Supporting Hyperplane Approximation
Approach* (`arXiv:2202.03858v1`).

---

### 1. Scenario Upper-Bound and Diversification Bound Typographical Slips (`main.tex:342, 467, 537`)

- **Source location**: Section 2.1 (`main.tex:342`), Section 2.4.3 (`main.tex:465–467`), and
  Problem 2.1 (, `main.tex:537`) in `arXiv:2202.03858v1`.
- **Note**:
  1. Line 342 defines $x_{i,\max} := \min_j x_i^j$ rather than $\max_j x_i^j$, whereas line 448
     uses $x_{i,\min} \le X_i(k) \le x_{i,\max}$ to derive the short-position survival bound on
     line 454. If $x_{i,\max}$ is evaluated as $\min_j x_i^j$, a short position can satisfy the
     printed inequality while producing negative next-period account wealth in a valid market with
     $x_i^j > -1$ and $V(0) > 0$.
  2. Line 467 writes $K_{i,\min} \ge 0$ and $K_{i,\max} \le 0$ for the holding interval
     $K_{i,\min} \le K_{i,L} + K_{i,S} \le K_{i,\max}$, reversing the intended signs (contrast
     line 468, $K_{i,\min} = 0$ and $K_{i,\max} = L/m > 0$, and Problem 3.1 on line 786,
     $K_{i,\min} < 0 < K_{i,\max}$). Under $K_{i,\min} \ge 0 \ge K_{i,\max}$, the interval is empty
     whenever $K_{i,\min} > 0$ or $K_{i,\max} < 0$ and reduces to $\{0\}$ otherwise.
  3. Line 537 writes $\sum_{i=1}^n p_j = 1$ for the probability-simplex normalization
     $\sum_{j=1}^m p_j = 1$ defined on line 522.
- **Lean counterexamples**:
  - `Papers.arxiv_2202_03858.min_typo_short_survival_counterexample`
    ([`PortfolioDynamics.lean`](Papers/arxiv_2202_03858/PortfolioDynamics.lean)): for $n = 1, m = 2$ with returns
    $x_1^1 = -1/5 > -1$ and $x_1^2 = 2 > -1$, leverage bound $L = 1$, and short weight
    $K_{1,L} = 0, K_{1,S} = -1$, the literal formula using $\min_j x_1^j = -1/5$ evaluates to
    $0 \le 1$, yet scenario $2$ yields gross return $1 + (K_{1,L} + K_{1,S}) x_1^2 = -1 < 0$.
  - `Papers.arxiv_2202_03858.reversed_holding_bounds_iff`
    ([`PortfolioDynamics.lean`](Papers/arxiv_2202_03858/PortfolioDynamics.lean)): characterizes when
    $\{w \in \mathbb{R} \mid k_{\min} \le w \le k_{\max}\}$ is empty under
    $0 \le k_{\min}$ and $k_{\max} \le 0$.
- **Formalized statement**: `scenarioMax` uses `Finset.sup'` ($\max_j x_i^j$), `IsDiversifiedFeasible`
  accepts general bounds $K_{i,\min} \le K_{i,\max}$ (with $K_{i,\min} \le 0 \le K_{i,\max}$ when the
  zero portfolio is included), and `polyhedralAmbiguitySet` normalizes over `Optimization.probSimplex m`.

---

### 2. Boundary Zero Wealth Under the Non-Strict Survival Inequality (`main.tex:442–455, 545–555, 1850–1878`)

- **Source location**: Section 2.4.2 (`main.tex:442–455`), Theorem 2.1
  (, `main.tex:545–555`), and
  Section 6.2 (, `main.tex:1850–1878`) in
  `arXiv:2202.03858v1`.
- **Note**: Section 2.4.2 defines survival via non-negative wealth $V(k) \ge 0$ and imposes
  the non-strict linear inequality
  $\sum_{i=1}^n K_{i,L} |\min\{x_{i,\min}, 0\}| - \sum_{i=1}^n K_{i,S} \max\{0, x_{i,\max}\} \le 1$,
  which keeps $\mathcal{K}$ closed and compact (Remarks 2.1 and 2.2(iii)) and guarantees
  $1 + K^\top x^j \ge 0$, but permits $1 + K^\top x^j = 0$ ($V_K(1) = 0$) on the boundary of
  $\mathcal{K}$. At $1 + K^\top x^j = 0$, the real scenario log-return $q_j(K) = \log(1 + K^\top x^j)$
  in Theorem 2.1, the tangent slope $1 / (1 + x_{\min})$ in Sections 3–4 (where Footnote 7 sets
  $x = K^\top x^j \ge x_{\min} > -1$), and the drawdown ratio $(V_K(\ell) - V_K(k)) / V_K(\ell)$ in
  Section 6.2 leave their real positive-argument domains.
- **Lean counterexample**:
  `Papers.arxiv_2202_03858.nonstrict_survival_zero_wealth_counterexample`
  ([`AdmissiblePortfolios.lean`](Papers/arxiv_2202_03858/AdmissiblePortfolios.lean)): in exact rational/real arithmetic on a
  single-asset, two-scenario market with $x_1^1 = -1/2 > -1$, $x_1^2 = 1/2 > -1$, $L = 2 \ge 1$,
  $K_{1,\min} = 0$, $K_{1,\max} = 2$, and $V(0) = 1 > 0$, the weight $K = 2$ belongs to
  `admissibleWeightSet` while producing $1 + K^\top x^1 = 0$ and $V_K(1) = 0$.
- **Formalized statement**: `accountValue_zero_cost_nonneg_of_isSplitSurvivalFeasible` proves
  non-negative wealth $V_K(k) \ge 0$ under the paper's non-strict constraint, while log-growth
  concavity, Weierstrass attainment, Theorem 2.1's dual concavity, and Section 6.2's logarithmic
  drawdown theorems make strict scenario solvency `IsStrictlySolventOn` ($0 < 1 + K^\top x^j$ across
  $K \in \mathcal{K}$) explicit, accompanied by the strict-margin criterion
  `isStrictlySolventOn_of_survivalLossExpr_lt_one` and automatic compact-domain return bounds
  `exists_return_bounds_of_isCompact_isStrictlySolventOn` ($-1 < x_{\min} \le K^\top x^j \le x_{\max}$).

---

### 3. Proportional Transaction Costs Shift the Optimal Portfolio Weight (`main.tex:484, 515`)

- **Source location**: Section 2.5, Footnote 5 (`main.tex:484`) and Remark 2.2(iv) (`main.tex:515`)
  in `arXiv:2202.03858v1`.
- **Note**: Footnote 5 and Remark 2.2(iv) state that under a linear trading policy, the
  log-optimal portfolio problem with percentage transaction costs $c_i \in (0, 1)$ is equivalent to
  that without transaction costs in the sense that the optimal constant weight vector $K$ remains
  unchanged. While the per-period expected log-growth rate is independent of initial wealth $V(0)$
  and horizon $N$, introducing a positive proportional transaction cost $c_i \in (0, 1)$ changes the
  effective return from $X_i$ to $X_i - \mathrm{sgn}(K_i) c_i$ and generally shifts the maximizing
  portfolio weight $K^*$.
- **Lean counterexample**:
  `Papers.arxiv_2202_03858.transaction_cost_shifts_optimum_counterexample`
  ([`ExpectedLogGrowth.lean`](Papers/arxiv_2202_03858/ExpectedLogGrowth.lean)): for $n = 1, m = 2$ with returns
  $x_1^1 = 1/5 > -1$, $x_1^2 = -1/10 > -1$, probabilities $p = (1/2, 1/2) \in S_2$, leverage limit
  $L = 1$, holding interval $\mathcal{K} = [0, 1]$, and transaction cost $c_1 = 1/10 \in (0, 1)$,
  the unique maximizer without transaction costs ($c_1 = 0$) on $\mathcal{K}$ is $K^* = 1$, whereas
  the unique maximizer with transaction cost $c_1 = 1/10$ on $\mathcal{K}$ is $K_c^* = 0 \ne 1$.
- **Formalized statement**:
  `Papers.arxiv_2202_03858.feeAdjustedLogGrowthRate_eq_expectedLogGrowthRate_splitFeeScenarios`
  ([`ExpectedLogGrowth.lean`](Papers/arxiv_2202_03858/ExpectedLogGrowth.lean)) proves the structural reduction that holds:
  in long-short split coordinates $(K^+, K^-) \in \mathbb{R}_+^n \times \mathbb{R}_-^n$, the
  fee-adjusted expected log-growth rate equals a zero-cost expected log-growth rate on the expanded
  $2n$-asset scenario vector $(x^j - c, x^j + c)$.

---

### 4. Terminal Node Clamping and Endpoint Anchoring in Optimal Hyperplane Selection (`main.tex:1286–1345`)

- **Source location**: Section 4.2, Algorithm 1 (, `main.tex:1286–1302`)
  and Theorem 4.1 (, `main.tex:1309–1345`) in
  `arXiv:2202.03858v1`.
- **Note**:
  1. Algorithm 1 iterates $x_i = (1 + \alpha^*) x_{i-1} + \alpha^*$ from $x_0 = x_{\min}$ until the
     first index $M \ge 1$ satisfying $x_M \ge x_{\max}$, whereas Theorem 4.1 and its proof write
     $[x_{i-1}, x_i] \subseteq [x_{\min}, x_{\max}]$ and $x_M = x_{\max}$. Whenever
     $(1 + x_{\max}) / (1 + x_{\min})$ is not an integer power of $1 + \alpha^*$, the unclamped
     terminal iterate satisfies $x_M > x_{\max}$, so $[x_{M-1}, x_M] \not\subseteq [x_{\min}, x_{\max}]$.
  2. Theorem 4.1 states minimality of the number of supporting hyperplanes without explicitly
     restricting to the endpoint-anchored partitions $x_{\min} = z_0 < z_1 < \dots < z_L = x_{\max}$
     introduced in Section 3.1 (`main.tex:691`) and assumed in the proof (`main.tex:1325`). If
     tangent nodes are placed in the interior $(x_{\min}, x_{\max})$ without anchoring at $x_{\min}$
     and $x_{\max}$, strictly fewer supporting hyperplanes can satisfy the uniform error bound
     $\sup_{x \in [x_{\min}, x_{\max}]} |\log(1 + x) - \min_k (a_k x + b_k)| \le \varepsilon$
     (`main.tex:1074`).
- **Lean counterexamples**:
  On $[x_{\min}, x_{\max}] = [0, 2]$ (satisfying $x_{\min} > -1$ and $x_{\max} \ge 0 \ge x_{\min}$)
  with tolerance $\varepsilon_0 = 2 \log 2 - \log(2 \log 2) - 1 > 0$ (for which $\alpha^* = 1$):
  - `Papers.arxiv_2202_03858.algPartitionSeq_overshoot_counterexample`
    ([`OptimalHyperplanes.lean`](Papers/arxiv_2202_03858/OptimalHyperplanes.lean)): Algorithm 1 halts at $M = 2$ (`3`
    supporting hyperplanes) with $x_0 = 0, x_1 = 1, x_2 = 3 > 2$, so
    $[x_1, x_2] = [1, 3] \not\subseteq [0, 2]$.
  - `Papers.arxiv_2202_03858.unanchored_two_hyperplanes_counterexample`
    ([`OptimalHyperplanes.lean`](Papers/arxiv_2202_03858/OptimalHyperplanes.lean)): every endpoint-anchored partition of
    $[0, 2]$ with uniform error at most $\varepsilon_0$ requires $L \ge 2$ (at least `3` supporting
    hyperplanes), whereas the `2` interior supporting hyperplanes tangent at $z = (1/4, 3/2)$
    already satisfy $\sup_{x \in [0, 2]} |\log(1 + x) - \min\{h_{1/4}(x), h_{3/2}(x)\}| \le \varepsilon_0$.
- **Formalized statement**:
  [`OptimalHyperplanes.lean`](Papers/arxiv_2202_03858/OptimalHyperplanes.lean) proves both the uniform error bound on
  $[x_{\min}, x_{\max}]$ for the raw prefix (`abs_log_sub_hyperplaneEnvelope_algPartitionSeq_le`)
  and the exact subinterval/uniform properties of the endpoint-clamped partition
  `clampedAlgPartition` (`Icc_clampedAlgPartition_subset_Icc`,
  `pairApproxError_clampedAlgPartition_le`,
  `abs_log_sub_hyperplaneEnvelope_clampedAlgPartition_le`), together with sharp minimality of
  `optimalSubintervalCount` across all endpoint-anchored partitions
  (`optimalSubintervalCount_le_of_anchored_partition`) and end-to-end $\varepsilon$-optimality of the
  resulting linear program (`exists_clampedAlgPartition_hyperplaneLP_eps_optimal` in
  [`HyperplaneLP.lean`](Papers/arxiv_2202_03858/HyperplaneLP.lean)).

## Source & Attribution

- **Title**: *On Solving Robust Log-Optimal Portfolio: A Supporting Hyperplane Approximation Approach*
- **Author(s)**: Chung-Han Hsieh
- **Copyright**: Copyright © 2022 Chung-Han Hsieh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.03858 (`arXiv:2202.03858v1`); DOI: https://doi.org/10.1016/j.ejor.2023.09.040; European Journal of Operational Research, 2023 (Rank #180)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the mathematical definitions, optimization problems, lemmas, theorems,
partition-selection algorithm, and structured analytic examples of `arXiv:2202.03858v1` under standard
Lean axioms inside `namespace Papers.arxiv_2202_03858`:

- **Sections 2.1–2.5 (Market model, transaction-cost dynamics, trading constraints, and expected log-growth)**:
  multi-asset finite-scenario returns, memoryless linear trading policies, equivalence of dollar
  and fee-adjusted multiplicative wealth recursions along solvent sample paths, long-short leverage,
  box-worst-case survival, and diversification constraints, convexity/closedness/compactness of the
  admissible weight set $\mathcal{K}$, multi-period identically distributed reduction of expected
  logarithmic growth, concavity, continuity, Weierstrass attainment of distributionally robust
  log-optimal portfolios on strictly solvent compact domains, and the $2n$-asset split-variable
  reduction for proportional transaction costs.
- **Section 2.6 & Section 3.2 (Polyhedral ambiguity duality and supporting-hyperplane LP)**:
  polyhedral ambiguity sets $\mathcal{P} = \{p \in S_m : A_0 p = d_0,\; A_1 p \le d_1\}$ over the
  probability simplex, primal attainment of worst-case expected log-growth, strong linear
  programming duality with dual attainment (proved directly for any nonempty polyhedral ambiguity
  set without requiring Slater interiority), equivalence and joint concavity of the dual-reformulated
  distributionally robust portfolio problem, box and relative-box ambiguity specializations, exact
  linear programming reformulation via supporting hyperplanes of $\log(1 + x)$, and uniform
  $\varepsilon$-suboptimality bounds connecting Algorithm 1 to the hyperplane LP.
- **Section 3.1 & Section 4 (Supporting hyperplane envelope and optimal partition selection)**:
  tangent supporting hyperplanes of $x \mapsto \log(1 + x)$ on $(-1, \infty)$, adjacent-hyperplane
  localization on ordered partitions, closed-form two-hyperplane subinterval supremum error
  $e_1(\chi)$ at the intersection point, right-hand limit $\lim_{x \to x_0^+} e_1(x) = 0$, strict
  monotonicity and unique solvability of $e_i(x) = \varepsilon$, the affine geometric progression
  $x_{i+1} = (1 + \alpha^*) x_i + \alpha^*$, termination and clamped partition properties of
  Algorithm 1, and strict minimality of the subinterval count among endpoint-anchored partitions of
  $[x_{\min}, x_{\max}]$.
- **Section 5 & Section 6.2 (Performance metrics and convex drawdown risk control)**:
  realized per-period, cumulative, and logarithmic wealth-growth identities, maximum percentage
  drawdown $d_K^*$ and complementary drawdown $D_K = 1 - d_K^*$, the pathwise and expected
  logarithmic complementary drawdown identity
  $\mathbb{E}[\log D_K] = \mathbb{E}[\min_{0 \le \ell < k \le N} \sum_{i=\ell}^{k-1} \log(1 + K^\top X(i))]$,
  convexity of the surrogate drawdown constraint set $\mathcal{D}_{K,\delta}$, and concavity and
  global attainment of the drawdown-constrained distributionally robust log-optimal portfolio
  problem.

For Section 5, all mathematical metric definitions, identities, and the relative-box linear program
are formalized; the historical S&P 500 Yahoo! Finance numerical backtest tables and plots are
empirical illustrations rather than formal theorems. Section 6.1 consists of informal future-work
remarks on moment ambiguity sets and contains no formal propositions. Statement discrepancies and
formalization notes relative to `arXiv:2202.03858v1` are recorded in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper section (`arXiv:2202.03858v1`) | Module | Key declarations |
|:--- |:--- |:--- |
| Umbrella export | [`Papers/arxiv_2202_03858.lean`](Papers/arxiv_2202_03858/) | Re-exports all twelve modules below |
| Sections 2.1–2.3 & Section 5 return metrics (`main.tex:316–410, 1620–1638`) | [`PortfolioDynamics.lean`](Papers/arxiv_2202_03858/PortfolioDynamics.lean) | `assetRateOfReturn`, `scenarioMin`, `scenarioMax`, `linearPolicy`, `feeAdjustedReturn`, `accountValue`, `accountValueDollarCost`, `accountValue_eq_prod`, `accountValueDollarCost_eq_accountValue`, `realizedPortfolioReturn`, `cumulativePortfolioReturn`, `realizedLogWealthGrowth` |
| Section 2.4 (`main.tex:413–476`) | [`AdmissiblePortfolios.lean`](Papers/arxiv_2202_03858/AdmissiblePortfolios.lean) | `netWeight`, `posWeight`, `negWeight`, `IsSplitLeverageFeasible`, `survivalLossExpr`, `IsSplitSurvivalFeasible`, `IsDiversifiedFeasible`, `splitAdmissibleSet`, `admissibleWeightSet`, `convex_admissibleWeightSet`, `isClosed_admissibleWeightSet`, `isCompact_admissibleWeightSet`, `IsStrictlySolventOn`, `exists_return_bounds_of_isCompact_isStrictlySolventOn` |
| Section 2.5 (`main.tex:480–517`) | [`ExpectedLogGrowth.lean`](Papers/arxiv_2202_03858/ExpectedLogGrowth.lean) | `scenarioLogReturn`, `expectedLogGrowthRate`, `worstCaseLogGrowth`, `expectedLogGrowthRate_eq_samplePath_mean`, `expectedLogGrowthRate_eq_integral_of_identDistrib`, `concaveOn_worstCaseLogGrowth`, `exists_isMaxOn_worstCaseLogGrowth`, `feeAdjustedLogGrowthRate`, `feeAdjustedLogGrowthRate_eq_expectedLogGrowthRate_splitFeeScenarios` |
| Section 2.6 (`main.tex:520–604`) | [`PolyhedralDuality.lean`](Papers/arxiv_2202_03858/PolyhedralDuality.lean) | `polyhedralAmbiguitySet`, `exists_isMinOn_worstCaseELG`, `worstCaseLagrangian`, `worstCaseDualObj`, `sInf_dotProduct_eq_sSup_worstCaseDualObj`, `robustPortfolioDualObj`, `robustPortfolioDualFeasible`, `isMaxOn_worstCaseLogGrowth_iff_exists_dual_isMaxOn`, `sSup_worstCaseLogGrowth_eq_sSup_robustPortfolioDualObj`, `concaveOn_robustPortfolioDualObj` |
| Section 2.6 (`main.tex:612–638`) & Section 5 (`main.tex:1489–1520`) | [`BoxAmbiguity.lean`](Papers/arxiv_2202_03858/BoxAmbiguity.lean) | `boxAmbiguitySet`, `boxConstraintMatrix`, `boxConstraintRHS`, `boxAmbiguitySet_eq_polyhedralAmbiguitySet`, `isMaxOn_boxAmbiguitySet_iff_exists_dual_isMaxOn`, `concaveOn_boxPortfolioDualObj`, `relativeBoxAmbiguitySet`, `boxConstraintRHS_relative` |
| Section 3.1 (`main.tex:682–738`) | [`SupportingHyperplanes.lean`](Papers/arxiv_2202_03858/SupportingHyperplanes.lean) | `logTangentSlope`, `logTangentIntercept`, `logSupportingHyperplane`, `hyperplaneEnvelope`, `log_one_add_le_hyperplaneEnvelope`, `concaveOn_hyperplaneEnvelope`, `strictMono_hyperplaneEnvelope`, `hyperplaneEnvelope_eq_min_adjacent` |
| Section 4.1 (`main.tex:1069–1195`) | [`PairApproxError.lean`](Papers/arxiv_2202_03858/PairApproxError.lean) | `hyperplaneIntersectX`, `hyperplaneIntersectY`, `pairApproxError`, `div_le_log_div_and_log_div_le`, `sSup_two_hyperplane_error_eq_pairApproxError`, `tendsto_pairApproxError_nhdsGT`, `strictMonoOn_pairApproxError` |
| Section 4.1 Remark & Section 4.2 (`main.tex:1200–1278`) | [`OptimalStepParams.lean`](Papers/arxiv_2202_03858/OptimalStepParams.lean) | `existsUnique_beta_gt_one`, `existsUnique_alpha_pos_of_beta_gt_one`, `existsUnique_alpha_beta_pair`, `optimalBeta`, `optimalAlpha`, `pairApproxError_eq_iff_affine`, `existsUnique_pairApproxError_eq`, `pairApproxError_le_iff_affine`, `iterative_successive_partition_point` |
| Section 4.2 (`main.tex:1280–1345`) | [`OptimalHyperplanes.lean`](Papers/arxiv_2202_03858/OptimalHyperplanes.lean) | `algPartitionSeq`, `optimalSubintervalCount`, `clampedAlgPartition`, `abs_log_sub_hyperplaneEnvelope_clampedAlgPartition_le`, `optimalSubintervalCount_le_of_anchored_partition`, `algPartitionSeq_overshoot_counterexample`, `unanchored_two_hyperplanes_counterexample` |
| Section 3.2 & Section 4.2 (`main.tex:741–980, 1352–1355`) | [`HyperplaneLP.lean`](Papers/arxiv_2202_03858/HyperplaneLP.lean) | `IsHyperplaneLPFeasible`, `IsPureLinearHyperplaneLPFeasible`, `isMaxOn_hyperplaneLP_iff_isMaxOn_approxWorstCaseLogGrowth`, `exists_isMaxOn_hyperplaneLP`, `worstCaseLogGrowth_sub_le_of_hyperplaneLP_max`, `exists_clampedAlgPartition_hyperplaneLP_eps_optimal`, `toyExample_joint_nonvacuity` |
| Section 5 drawdown metric & Section 6.2 (`main.tex:1634–1638, 1837–1898`) | [`DrawdownMetrics.lean`](Papers/arxiv_2202_03858/DrawdownMetrics.lean) | `maxPercentageDrawdown`, `complementaryDrawdown`, `log_complementaryDrawdown_accountValue_eq`, `pathLogDrawdownSum`, `concaveOn_pathLogDrawdownSum`, `expected_log_complementaryDrawdown_eq`, `log_one_sub_le_expected_log_complementaryDrawdown` |
| Section 6.2 (`main.tex:1865–1915`) | [`DrawdownControl.lean`](Papers/arxiv_2202_03858/DrawdownControl.lean) | `expectedLogDrawdown`, `drawdownSurrogateSet`, `convex_drawdownSurrogateSet`, `discreteDrawdownSurrogateSet`, `drawdown_robust_log_optimal_portfolio_concave`, `exists_isMaxOn_drawdown_robust_portfolio`, `exists_isMaxOn_admissible_drawdown_robust_portfolio`, `exists_twoAsset_twoPeriod_drawdown_witness` |

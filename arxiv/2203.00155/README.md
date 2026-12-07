# Performance of Distribution Regression with Doubling Measure under the seek of Closest Point

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ilqar Ramazanli, *"Performance of Distribution Regression with Doubling Measure under the seek of Closest Point"* (`arXiv:2203.00155v1`, [https://arxiv.org/abs/2203.00155](https://arxiv.org/abs/2203.00155)).

## Formalization Notes

All main formal statements in Ilqar Ramazanli, *"Performance of Distribution Regression with Doubling Measure under the seek of Closest Point"* (`arXiv:2203.00155v1`, [https://arxiv.org/abs/2203.00155](https://arxiv.org/abs/2203.00155)) — namely Definition 1, the deterministic error and stopping-threshold bounds for the Estimated Closest Point Distribution Regression algorithm, Lemma 1, and Theorem 1 (both the explicit constant $\frac{2}{e - 2} + 1$ and the $\mathcal{O}(m^{-1/d})$ rate) — hold faithfully as stated.

Two intermediate displays in the proof of Theorem 1 (Section 4, `Main Results`, of `arXiv:2203.00155v1`) contain minor discrepancies that do not affect the validity of Lemma 1 or Theorem 1. Both are accompanied by compiling Lean counterexamples on genuine normalized doubling probability spaces and repaired Lean theorems in [`Papers/arxiv_2203_00155/Witnesses.lean`](Papers/arxiv_2203_00155/Witnesses.lean).

---

### 1. Dyadic Layer-Cake Display Written as Equality Instead of Inequality

- **Source location**: `arXiv:2203.00155v1`, Section 4 (`Main Results`), proof of Theorem 1 (`main.tex`, lines 404–409).
- **Note**: After upper-bounding $\mathbb{E}[\min_{\omega \in \Omega} \|s - \omega\|]$ by $\sum_{i=0}^{\infty} 2^{-i} \mathbb{P}(2^{-(i+1)} < \min_{\omega \in \Omega} \|s - \omega\| \le 2^{-i})$, the text states that for any random variable $t$ taking values in $[0, 1]$,
  $$\mathbb{E}[t] = \mathbb{P}\!\left(t > \frac{1}{2}\right) + \frac{1}{2}\mathbb{P}\!\left(\frac{1}{4} < t \le \frac{1}{2}\right) + \frac{1}{2^2}\mathbb{P}\!\left(\frac{1}{2^3} < t \le \frac{1}{2^2}\right) + \cdots$$
  holds regardless of the underlying distribution. This equality fails whenever $t$ assigns positive probability to the interior of any dyadic shell $(2^{-(i+1)}, 2^{-i})$ (for instance, for the constant random variable $t \equiv \frac{3}{4}$ on the uniform $[0, 1]$ probability space, the left-hand side is $\frac{3}{4}$ whereas the right-hand side is $1$). Only the upper bound $\le$ holds in general, and only $\le$ is needed in the preceding display of the proof.
- **Counterexample and formalization**:
  - Counterexample: [`Papers.arxiv_2203_00155.counterexample_dyadic_layer_cake_eq`](Papers/arxiv_2203_00155/Witnesses.lean) proves on `(UnitCubeDist 1, uniformCubeMeasure 1)` that the constant $[0, 1]$-valued random variable $t \equiv \frac{3}{4}$ has expectation $\ne \sum_{i=0}^{\infty} 2^{-i} \mathbb{P}(2^{-(i+1)} < t \le 2^{-i})$.
  - Amended statement: [`Papers.arxiv_2203_00155.repaired_dyadic_layer_cake_le`](Papers/arxiv_2203_00155/Witnesses.lean) proves that for any probability space $(\Xi, \mathbb{P})$ and measurable $t : \Xi \to \mathbb{R}$ with $t \in [0, 1]$ $\mathbb{P}$-almost surely,
    $$\mathbb{E}[t] \le \sum_{i=0}^{\infty} \frac{1}{2^i} \mathbb{P}\!\left(\frac{1}{2^{i+1}} < t \le \frac{1}{2^i}\right).$$

---

### 2. Index Shift in the Telescoping Dyadic Difference Sum

- **Source location**: `arXiv:2203.00155v1`, Section 4 (`Main Results`), proof of Theorem 1 (`main.tex`, lines 420–422, carried into lines 426–448).
- **Note**: Lemma 1 bounds the dyadic shell expectation sum by
  $$\sum_{i=0}^{\infty} \frac{1}{2^i} \left(\left[1 - \frac{1}{2^{(i+1)d}}\right]^m - \left[1 - \frac{1}{2^{id}}\right]^m\right).$$
  When substituting Lemma 1 back into the proof of Theorem 1, the inner difference is shifted from $(i+1, i)$ to $(i, i-1)$ while keeping the outer factor $\frac{1}{2^i}$ and starting at $i = 0$:
  $$\mathbb{E}[\min\{\|s - \omega\| \mid \omega \in \Omega\}] \le \sum_{i=0}^{\infty} \frac{1}{2^i} \left(\left[1 - \frac{1}{2^{id}}\right]^m - \left[1 - \frac{1}{2^{(i-1)d}}\right]^m\right).$$
  At $i = 0$, $1 - 2^{-(0-1)d} = 1 - 2^d < 0$, so the $i = 0$ summand evaluates to $-(2^d - 1)^m$. For example, on the normalized doubling probability space `UnitCubeDist 1` with uniform Lebesgue measure ($d = 1$) at $s = 0$ with $m = 2$ independent samples, the left-hand side expectation is nonnegative ($\frac{1}{3}$), whereas the index-shifted infinite series on the right-hand side evaluates to $-1 + \frac{5}{21} = -\frac{16}{21} < 0$.
- **Counterexample and formalization**:
  - Counterexample: [`Papers.arxiv_2203_00155.counterexample_shifted_dyadic_sum_lt_zero`](Papers/arxiv_2203_00155/Witnesses.lean) proves for $d = 1$ and $m = 2$ on `(UnitCubeDist 1, uniformCubeMeasure 1)` at $s = 0$ that the shifted infinite series is strictly negative while the expected minimum distance is nonnegative, giving a counterexample to the shifted inequality.
  - Amended statement: [`Papers.arxiv_2203_00155.repaired_shifted_dyadic_sum_le`](Papers/arxiv_2203_00155/Witnesses.lean) (and [`Papers.arxiv_2203_00155.tsum_dyadic_diff_eq`](Papers/arxiv_2203_00155/NearestNeighbor.lean)) proves that for all $d \ge 0$ and $m \ge 1$, the unshifted series from Lemma 1 telescopes via summation by parts to
    $$\sum_{i=0}^{\infty} \frac{1}{2^{i+1}} \left(1 - \frac{1}{2^{(i+1)d}}\right)^m,$$
    from which Theorem 1's explicit upper bound $\big(\frac{2}{e - 2} + 1\big) m^{-1/d}$ (and the sharpened constant $2 + \frac{1}{e - 2}$) follows unconditionally.

## Source & Attribution

- **Title**: *Performance of Distribution Regression with Doubling Measure under the seek of Closest Point*
- **Author(s)**: Ilqar Ramazanli
- **Copyright**: Copyright © 2022 Ilqar Ramazanli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.00155 (`arXiv:2203.00155v1`); arXiv cs.LG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All definitions, algorithms, lemmas, and theorems in `arXiv:2203.00155v1` are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external axioms, and zero unproven conjectures.

Specifically, the formalization covers:

1. **Doubling Measures (`DoublingMeasure.lean`)**:
   - **Definition 1 (`HasDoublingDimension`)**: A probability distribution $\Psi$ on a pseudometric space $\Omega$ has doubling dimension $d$ if $\Psi(B(s, r)) \le (1/\varepsilon)^d \Psi(B(s, \varepsilon r))$ for all $s \in \Omega$, $r > 0$, and $0 < \varepsilon \le 1$, together with the real-valued ratio characterization (`hasDoublingDimension_iff_div_le`), monotonicity (`HasDoublingDimension.mono`), null-sphere / open-ball equivalence (`HasDoublingDimension.measure_ball_eq_closedBall`, `hasDoublingDimension_iff_ball`), and bridge to globally doubling metric measures (`HasDoublingDimension.toIsDoublingMetricMeasureWith`).
   - **Dyadic Ball Lower Bound (`HasDoublingDimension.measure_closedBall_inv_two_pow_ge`)**: Under $\Psi(B(s, 1)) = 1$, $\Psi(B(s, 2^{-i})) \ge 2^{-id}$ for all $i \in \mathbb{N}$, and $1 \le d$ whenever the support of $\Psi$ contains two distinct points (`HasDoublingDimension.one_le_of_support_nontrivial`).
2. **Kernel Estimators & Closest-Point Algorithm (`Algorithm.lean`)**:
   - **Multivariate KDE (`multivariateKDE`)**: Multivariate Euclidean kernel density estimator $\hat{p}(x) = \frac{1}{n} \sum_{j=1}^n \frac{1}{b^k} B(\|x - X_j\| / b)$, nonnegativity (`multivariateKDE_nonneg`), 1D reduction (`multivariateKDE_fin_one_eq_parzenRosenblattKDE`), and unit total integral (`integral_multivariateKDE_eq_one`).
   - **Kernel-Kernel Regression (`kernelKernelEstimator`)**: Metric-space kernel-kernel regression estimator, equivalence with Nadaraya–Watson regression for nonnegative kernels (`kernelKernelEstimator_eq_nadarayaWatsonEstimator`), and convex range preservation (`kernelKernelEstimator_mem_Icc`).
   - **Estimated Closest Point Distribution Regression (`estimatedClosestPoint`, `estimatedClosestPointBounded`)**: Stopping-condition feasibility via the triangle inequality (`exists_stopping_index_of_dist_le`) and $(5/9)\varepsilon \le \varepsilon$ regression error bounds for $L$-Lipschitz regression functions (`lipschitz_regression_error_le`, `estimatedClosestPoint_error_le`, `estimatedClosestPointBounded_error_le`).
3. **Expected Nearest-Neighbor Distance (`NearestNeighbor.lean`)**:
   - **Lemma 1 (`sum_dyadic_prob_minDist_le`, `sum_dyadic_prob_minDist_comp_le`)**: Dyadic shell probability sum bound for $m$ i.i.d. draws from $\Psi$.
   - **Theorem 1 (`expected_minDist_le_sharp`, `expected_minDist_le`, `expected_minDist_comp_le`, `expected_minDist_isBigO`)**: Explicit non-asymptotic bound $\mathbb{E}[\min_{1 \le j \le m} D(s, \omega_j)] \le \big(\frac{2}{e - 2} + 1\big) m^{-1/d}$ (and sharp constant $2 + \frac{1}{e - 2}$) as well as the asymptotic $\mathcal{O}(m^{-1/d})$ rate as $m \to \infty$.
   - **Sample-Complexity Guarantee (`prob_minDist_gt_le`, `prob_estimatedClosestPointBounded_succeeds_ge`)**: High-probability $\varepsilon$-accuracy of the bounded-horizon algorithm when $m \ge \big(\frac{9L}{\varepsilon \delta}\big(\frac{2}{e - 2} + 1\big)\big)^d$.
4. **Non-Degenerate Witnesses & Proof-Display Repairs (`Witnesses.lean`)**:
   - Concrete $d$-dimensional product-Bernoulli distribution space witnesses (`UnitCubeDist`, `uniformCubeMeasure`, `productBernoulliLaw`, `intendedDomain_joint_witness_two`).
   - Formal counterexamples and amended theorems for two intermediate proof-display slips in Section 4 (documented in `## Formalization Notes`).

## Module Map

| File | Description |
|:--- |:--- |
| [Papers/arxiv_2203_00155.lean](Papers/arxiv_2203_00155/) | Umbrella module re-exporting all formalization modules |
| [Papers/arxiv_2203_00155/DoublingMeasure.lean](Papers/arxiv_2203_00155/DoublingMeasure.lean) | Definition 1, dyadic ball lower bounds, open/closed ball equivalence, and dimension lower bounds |
| [Papers/arxiv_2203_00155/Algorithm.lean](Papers/arxiv_2203_00155/Algorithm.lean) | Multivariate KDE, Kernel-Kernel regression estimator, and closest-point algorithm correctness |
| [Papers/arxiv_2203_00155/NearestNeighbor.lean](Papers/arxiv_2203_00155/NearestNeighbor.lean) | Lemma 1, Theorem 1 (explicit and asymptotic $\mathcal{O}(m^{-1/d})$ bounds), and sample complexity |
| [Papers/arxiv_2203_00155/Witnesses.lean](Papers/arxiv_2203_00155/Witnesses.lean) | Product-Bernoulli doubling witnesses, joint instantiation, and proof-display repairs |

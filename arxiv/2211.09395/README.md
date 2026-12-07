# Multi-level Design for Multiple-Symbol Non-Coherent Unitary Constellations for Massive SIMO Systems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the mathematical model, multi-level constellation structure, low-complexity ML detector decoupling, max-min Kullback–Leibler divergence optimization, and bisection algorithm from `arXiv:2211.09395v1`.

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source
(`main-Final.tex`, `arXiv:2211.09395v1`) during formalization,
together with formal counterexamples and repairs verified in Lean 4 under standard Lean axioms.

### 1. Missing Logarithm in the Maximum-Likelihood Detector Objective (Eqs. (3), (7), (11))

- **Source location**: `main-Final.tex`, Section II (Eq. (3), line 137), Section III (Eq. (7), line 172), and Section III-B (Eq. (11), line 202).
- **Note**: From the conditional density $f(\mathbf{Y} \mid \mathbf{s})$ in Eq. (2) (line 132), maximizing $\ln f(\mathbf{Y} \mid \mathbf{s})$ over $\mathbf{s} \in \Omega_s$ is equivalent to maximizing
  $$\frac{\operatorname{tr}(\mathbf{Y}^H \mathbf{Y} \mathbf{s}^* \mathbf{s}^T)}{\sigma^2(\sigma^2 + \Vert\mathbf{s}\Vert^2)} - M \ln(\sigma^2 + \Vert\mathbf{s}\Vert^2).$$
  In Eq. (3) (and subsequently in Eqs. (7) and (11)), the logarithm is omitted from the second term, writing $-M(\sigma^2 + \Vert\mathbf{s}\Vert^2)$ (and $-M(\sigma^2 + \alpha^2)$). On equal-energy unitary constellations ($\Vert\mathbf{s}\Vert^2 = 1$), both terms are constant and yield the same maximizer, which matches the equal-energy setting of [Li et al., 2021]; however, for multi-level constellations with distinct energy levels $\alpha_n^2$, omitting $\ln$ changes the relative ranking of candidates across energy levels.
- **Formalization & Counterexample**:
  - `Papers.arxiv_2211_09395.paperMLScore` and `Papers.arxiv_2211_09395.exactLogLikelihoodScore` (`Papers/arxiv_2211_09395/SystemModel.lean`) define both metrics; `condPdf_le_iff_exactLogLikelihoodScore_le` proves that `exactLogLikelihoodScore` characterizes `condPdf` maximization, and `paperMLScore_le_iff_exact_of_sqNorm_eq` proves agreement when $\Vert\mathbf{s}_1\Vert^2 = \Vert\mathbf{s}_2\Vert^2$.
  - `Papers.arxiv_2211_09395.erratum_mlDetector_missing_log` (`Papers/arxiv_2211_09395/ErrataCounterexamples.lean`) exhibits a concrete instance ($M = 1$, $K = 2$, $\sigma^2 = 1$, unit direction $\mathbf{v} = [1, 0]^T$, amplitudes $\alpha_1 = \sqrt{1/2}$ and $\alpha_2 = \sqrt{3/2}$ satisfying $\frac{1}{2}(\alpha_1^2 + \alpha_2^2) = 1$, and received matrix $\mathbf{Y} = [\sqrt{3}, 0]$) in which $f(\mathbf{Y} \mid \alpha_1 \mathbf{v}) < f(\mathbf{Y} \mid \alpha_2 \mathbf{v})$ while `paperMLScore` strictly prefers $\alpha_1 \mathbf{v}$ over $\alpha_2 \mathbf{v}$ ($-1/2 > -7/10$).
  - `ml_decoupling_paperMLScore`, `ml_decoupling_exactLogLikelihoodScore`, and `ml_decoupling_condPdf` (`Papers/arxiv_2211_09395/MultiLevelDesign.lean`) establish the sequential $(\mathbf{v}_{\mathrm{ML}}, \alpha_{\mathrm{ML}})$ decoupling theorem for both metrics and for the exact conditional likelihood.

### 2. Missing Logarithm in the KL Divergence Display Integral (Eq. (4))

- **Source location**: `main-Final.tex`, Section II (Eq. (4), line 145).
- **Note**: Line 145 displays the antenna-averaged Kullback–Leibler divergence as $\frac{1}{M}\mathbb{E}_{f(\mathbf{Y}\mid\mathbf{s}_i)}\!\left(\frac{f(\mathbf{Y}\mid\mathbf{s}_i)}{f(\mathbf{Y}\mid\mathbf{s}_k)}\right)$, omitting $\ln$ inside the expectation (whereas the closed-form evaluation on lines 146–147 is the true KL divergence $\frac{1}{M} D_{\mathrm{KL}}(f(\cdot\mid\mathbf{s}_i) \Vert f(\cdot\mid\mathbf{s}_k))$). When $\mathbf{s}_i = \mathbf{s}_k$, the literal integral without $\ln$ equals $1/M$ rather than $0$.
- **Formalization & Counterexample**:
  - `Papers.arxiv_2211_09395.toReal_klDiv_simoCondMeasure` (`Papers/arxiv_2211_09395/ChannelDivergence.lean`) proves that $M^{-1} D_{\mathrm{KL}}(f(\cdot\mid\mathbf{s}_i) \Vert f(\cdot\mid\mathbf{s}_k))$ equals `gaussianKLPerAntenna σSq s_i s_k`, and `gaussianKLPerAntenna_eq_closedForm` (`Papers/arxiv_2211_09395/SystemModel.lean`) recovers lines 146–147.
  - `Papers.arxiv_2211_09395.erratum_klDef_missing_log` (`Papers/arxiv_2211_09395/ErrataCounterexamples.lean`) verifies at $M = 1, K = 1, \sigma^2 = 1, \mathbf{s}_i = \mathbf{s}_k = [1]^T$ that the literal integral without $\ln$ equals $1$ while the KL divergence per antenna equals $0$.

### 3. Incomplete Upper-Bracket Condition in Algorithm 1

- **Source location**: `main-Final.tex`, Section IV (Algorithm 1, line 273) and Appendix A (lines 354–367).
- **Note**: Line 273 specifies the initial upper bracket $r_u$ of Algorithm 1 only by the inequality
  $$\frac{1 - r_u^{2^{l_\alpha}}}{1 - r_u} \leq 2^{l_\alpha} \frac{1 + \sigma^2}{\sigma^2}.$$
  Because $\sum_{i=0}^{N-1} r^i = (1 - r^N)/(1 - r)$ is strictly increasing for $r > 1$ ($N = 2^{l_\alpha} \geq 2$), this inequality is equivalent to $\alpha_0^2(r_u) \geq 0$, i.e., $r_u \leq r_{\max}$ where $r_{\max} > 1$ is the unique root of $\alpha_0^2(r_{\max}) = 0$. It does not enforce $g(r_u) \leq 0$ (equivalently $r^* \leq r_u$). Choosing $r_u$ strictly below $r^*$ satisfies line 273 while failing to bracket the root $r^*$. When equality holds ($\frac{1 - r_u^N}{1 - r_u} = N \frac{1 + \sigma^2}{\sigma^2}$, i.e., $r_u = r_{\max}$), both $\alpha_0^2(r_u) = 0$ and $g(r_u) = -D_{\mathrm{inter}}(r_{\max}) < 0$ hold, so $[1, r_{\max}]$ always brackets $r^*$. (Appendix A also contains minor typographical notation slips: writing $k_\alpha$ for $l_\alpha$ in lines 354 and 365, $2^{k_\alpha - 1}$ for $2^{k_\alpha} - 1$ in line 365, and $\hat{r}_n > \hat{r}_n$ for $\hat{r}_n > \bar{r}_n$ in line 359.)
- **Formalization & Counterexample**:
  - `Papers.arxiv_2211_09395.rMaxRatio_satisfies_paper_param_eq` and `Papers.arxiv_2211_09395.alg1Interval_invariants` (`Papers/arxiv_2211_09395/BisectionAlgorithm.lean`) formalize the complete bracket requirement ($r_u > 1$, $\alpha_0^2(r_u) \geq 0$, and $g(r_u) \leq 0$, satisfied in particular at $r_u = r_{\max}$) and prove geometric convergence to $(r^*, \bar{\alpha}_0)$.
  - `Papers.arxiv_2211_09395.erratum_alg1_upper_bracket_insufficient` (`Papers/arxiv_2211_09395/ErrataCounterexamples.lean`) shows at $N = 2$ ($l_\alpha = 1$), $\sigma^2 = 1$, $T_v = 1/2$, $r_l = 1$, and $r_u = 11/10$ that $(1 - r_u^2)/(1 - r_u) = 21/10 \leq 4$ holds, yet $r_u < r^*$ and $r_u^{(k)} = 11/10$ remains fixed at every bisection iteration $k$.

## Source & Attribution

- **Title**: *Multi-level Design for Multiple-Symbol Non-Coherent Unitary Constellations for Massive SIMO Systems*
- **Author(s)**: Son T. Duong, Ha H. Nguyen, Ebrahim Bedeer
- **Copyright**: Copyright © 2022 Son T. Duong, Ha H. Nguyen, Ebrahim Bedeer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.09395 (`arXiv:2211.09395v1`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

All mathematical definitions, derivations, optimization theorems, and algorithm convergence results from Sections II–IV, Algorithm 1, and Appendix A of `arXiv:2211.09395v1` are formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` placeholders and zero custom axioms:

- **SIMO Block-Fading Channel, Conditional PDF, SNR & KL Divergence (Section II)**:
  - Rank-1-plus-noise covariance $\Sigma(\mathbf{s}) = \mathbf{s}^* \mathbf{s}^T + \sigma^2 \mathbf{I}_K$, determinant $(\sigma^2 + \Vert\mathbf{s}\Vert^2)(\sigma^2)^{K-1}$, and Sherman–Morrison inverse.
  - Measure-theoretic channel law $\mathbf{Y} = \mathbf{h} \mathbf{s}^T + \mathbf{N}$ for $\mathbf{h} \sim \mathcal{CN}(0, \mathbf{I}_M)$ and $\mathbf{N} \sim \mathcal{CN}(0, \sigma^2 \mathbf{I}_M \otimes \mathbf{I}_K)$, identification of its Radon–Nikodym density with $f(\mathbf{Y} \mid \mathbf{s})$, average per-antenna receive $\mathrm{SNR} = 1 / (K \sigma^2)$, and exact equality between $M^{-1} D_{\mathrm{KL}}(f(\cdot \mid \mathbf{s}_i) \Vert f(\cdot \mid \mathbf{s}_k))$ and the closed-form KL distance per antenna.
- **KL-Based Multi-Level Constellation Structure & ML Decoupling (Section III)**:
  - Polar decomposition $\mathbf{s} = \alpha \mathbf{v}$, additive decomposition $D_{\mathrm{KL}} = D_1 + D_2$ into directional and energy terms, product constellation $\Omega_s = \bigcup_{n=0}^{N-1} \alpha_n \Omega_v$ of cardinality $2^{l_\alpha + l_v}$ ($N = 2^{l_\alpha}$, $\operatorname{card}(\Omega_v) = 2^{l_v}$), $l_s + 1$ bit-allocation count, and global optimality of two-stage $(\mathbf{v}_{\mathrm{ML}}, \alpha_{\mathrm{ML}})$ maximum-likelihood detection.
- **Max-Min KL Optimization & Appendix A Uniqueness (Section IV & Appendix A)**:
  - Reduction of $\min_{\mathbf{s}_i \neq \mathbf{s}_k} D_{\mathrm{KL}}(\mathbf{s}_i, \mathbf{s}_k)$ on $\Omega_s$ to $\min\big(D_{\mathrm{intra}}(\mathcal{W}_0), \min_{0 \leq n \leq N-2} D_{\mathrm{inter}}(\mathcal{W}_n, \mathcal{W}_{n+1})\big)$ via monotonicity of $D_{\mathrm{intra}}$ and asymmetry/monotonicity of $D_{\mathrm{inter}}$.
  - Existence and uniqueness of the optimal geometric energy ratio $r^* \in (1, r_{\max})$ and optimal amplitude profile $\bar{\alpha}_0 < \dots < \bar{\alpha}_{N-1}$ satisfying the geometric progression $\sigma^2 + \bar{\alpha}_n^2 = (\sigma^2 + \bar{\alpha}_0^2)(r^*)^n$, equal-distance balance $D_{\mathrm{intra}}(\mathcal{W}_0) = D_{\mathrm{inter}}(\mathcal{W}_n, \mathcal{W}_{n+1})$, and average unit power constraint $\frac{1}{N}\sum_{n=0}^{N-1} \bar{\alpha}_n^2 = 1$, together with global max-min optimality and uniqueness (Appendix A) and the $N = 1$ ($l_\alpha = 0$) unitary reduction.
- **Bisection Algorithm & Domain Instantiation (Algorithm 1)**:
  - Bracket invariance, error bound $|r^{(k)} - r^*| \leq (r_u - 1) / 2^{k+1}$, finite termination for any $\varepsilon > 0$, convergence $(r^{(k)}, \alpha_0^{(k)}) \to (r^*, \bar{\alpha}_0)$, and simultaneous non-degenerate instantiation at $K = 2, M = 4, \sigma^2 = 1, l_\alpha = 1, l_v = 2$.
- **Empirical Simulation Plots (Section V)**:
  - Numerical Monte Carlo symbol-error-rate and bit-allocation curves in Section V (Figures 1–3) are simulation plots rather than mathematical theorem statements and are not part of the formalization.

## Module Structure

- [`Papers/arxiv_2211_09395.lean`](Papers/arxiv_2211_09395/): Root umbrella re-exporting all modules in the formalization.
- [`Papers/arxiv_2211_09395/SystemModel.lean`](Papers/arxiv_2211_09395/SystemModel.lean): Rank-1 covariance matrix determinant and inverse, conditional receive density $f(\mathbf{Y} \mid \mathbf{s})$, ML detection scores, and closed-form KL divergence per antenna.
- [`Papers/arxiv_2211_09395/ChannelDivergence.lean`](Papers/arxiv_2211_09395/ChannelDivergence.lean): Measure-theoretic SIMO block-fading channel pushforward, Lebesgue density theorem, average SNR power-ratio derivation, and exact bridge to `InformationTheory.klDiv`.
- [`Papers/arxiv_2211_09395/MultiLevelDesign.lean`](Papers/arxiv_2211_09395/MultiLevelDesign.lean): Polar decomposition, $D_1 + D_2$ KL decomposition, product constellation $\mathcal{W}_n = \alpha_n \Omega_v$, bit-allocation cardinality count, and sequential ML detection decoupling.
- [`Papers/arxiv_2211_09395/Optimization.lean`](Papers/arxiv_2211_09395/Optimization.lean): $D_{\mathrm{intra}}$ and $D_{\mathrm{inter}}$ reductions, geometric progression equations, intermediate-value existence and uniqueness of $(r^*, \bar{\alpha})$, Appendix A global optimality and uniqueness, and $N = 1$ reduction.
- [`Papers/arxiv_2211_09395/BisectionAlgorithm.lean`](Papers/arxiv_2211_09395/BisectionAlgorithm.lean): Algorithm 1 bisection brackets, bridge to `NumericalAnalysis.bisectionInterval`, termination and convergence rates, and non-degenerate $K = 2, M = 4, l_\alpha = 1, l_v = 2$ domain instantiation.
- [`Papers/arxiv_2211_09395/ErrataCounterexamples.lean`](Papers/arxiv_2211_09395/ErrataCounterexamples.lean): Formal counterexamples backing the three statement discrepancies documented in `## Formalization Notes`.

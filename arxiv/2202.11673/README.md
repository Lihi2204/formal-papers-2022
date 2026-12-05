# Extremal Characteristics of Conditional Models (`arXiv:2202.11673v1`)

## Formalization Notes

The notes below record mathematical statement discrepancies and typographical issues identified in the compiled LaTeX source (`paper3_extremes.tex`, `arXiv:2202.11673v1`) of Stan Tendijck, Jonathan Tawn, and Philip Jonathan, *Extremal Characteristics of Conditional Models* (*Extremes*, 2022, DOI: `10.1007/s10687-022-00453-7`).

Each mathematical discrepancy below is accompanied by a machine-checked counterexample on canonical real-analytic carriers and a proved repair in [ErrataCounterexamples.lean](Papers/arxiv_2202_11673/ErrataCounterexamples.lean) and [LaplaceExamples.lean](Papers/arxiv_2202_11673/LaplaceExamples.lean).

### 1. Proposition 2: Missing Uniform Measure Lower Bound on Rescaled Domain (and Parity of $k_0$)

- **Location**: `paper3_extremes.tex`, Section 2.2 (, lines 342–351) and Appendix A (, lines 794–825).
- **Source statement**: Assumes that $I \subseteq \mathbb{R}$ is connected with nonzero Lebesgue measure, $k_0 \ge 1$ is an integer, $g_n \in C^{k_0}(I)$ attains a unique strict maximum at $x_n^* \in I$ with $g_n^{(k_0)}(x_n^*) < 0$, scaled lower-order derivatives vanish, and the rescaled $k_0$-th derivative ratio converges below $3/2$ on $(-\delta, \delta)$, concluding that $\left(\int_I \mathrm{e}^{g_n(x) - g_n(x_n^*)}\,\mathrm{d}x\right)\left(-g_n^{(k_0)}(x_n^*)\right)^{1/k_0} \ge C_1 > 0$ for large $n$. Appendix A (line 824) concludes only that $I_n' \cap (-\delta, \delta)$ has positive measure for fixed $n$, without noting that its measure must stay bounded away from $0$ uniformly in $n$.
- **Note**: When $x_n^*$ lies at (or approaches) a boundary of $I$ and $\left(-g_n^{(k_0)}(x_n^*)\right)^{1/k_0} \to 0$, the rescaled domain $I_n' \cap (-\delta, \delta) = \{y \in (-\delta, \delta) : x_n^* + y(-g_n^{(k_0)}(x_n^*))^{-1/k_0} \in I\}$ can shrink to measure zero as $n \to \infty$, precluding a uniform lower bound $C_1 > 0$. Additionally, when $x_n^*$ is an interior point of $I$, an odd order $k_0$ does not produce a two-sided upper bound $-3|y|^{k_0}/(2k_0!)$ in the Taylor remainder.
- **Formal counterexample**: `Papers.arxiv_2202_11673.erratum_prop2_shrinking_domain_counterexample` in [ErrataCounterexamples.lean](Papers/arxiv_2202_11673/ErrataCounterexamples.lean) exhibits $I = [0, 1]$, $k_0 = 1$, $g_n(x) = -x/(n + 1)$, and $x_n^* = 0$, verifying every literal condition of Proposition 2 while showing that $\left(\int_I \mathrm{e}^{g_n(x) - g_n(0)}\,\mathrm{d}x\right)\left(-g_n'(0)\right) \to 0$.
- **Amended formalization**: `Papers.arxiv_2202_11673.prop2_generalized_laplace_approximation` in [LaplaceExamples.lean](Papers/arxiv_2202_11673/LaplaceExamples.lean) (and `Asymptotics.generalized_laplace_lower_bound` in `PaperLib/Analysis/Asymptotics/GeneralizedLaplace.lean`) assumes `Even k₀` (`1 ≤ k₀`) and an explicit uniform lower Lebesgue measure bound `m₀ > 0` on $\{y \in (-\delta, \delta) : x_n^* + y(-g_n^{(k_0)}(x_n^*))^{-1/k_0} \in I\}$ for $n \ge N_2$. (For $k_0 = 1$ on $I = [0, \infty)$ in Example 1, the exact evaluation `example1_monomial_exact` handles the boundary directly.)

### 2. Proposition 2: Pointwise Limit vs. Uniform Curvature Bound on $(-\delta, \delta)$

- **Location**: `paper3_extremes.tex`, Section 2.2 (, line 345) and Appendix A (line 815).
- **Source statement**: Equation in line 345 assumes only pointwise for each fixed $x \in (-\delta, \delta)$ that
  $$\lim_{n \to \infty} \frac{g_n^{(k_0)}\bigl(x_n^* + x[-g_n^{(k_0)}(x_n^*)]^{-1/k_0}\bigr)}{g_n^{(k_0)}(x_n^*)} < \frac{3}{2},$$
  whereas the proof in Appendix A (line 815) selects $N_1 \in \mathbb{N}$ such that $h_n^{(k_0)}(y) > -3/2$ holds uniformly for all $y \in (-\delta, \delta) \cap I_n'$ when $n > N_1$.
- **Note**: Pointwise convergence of the derivative ratio for each fixed $x$ does not yield a uniform bound across $(-\delta, \delta) \cap I_n'$ for large $n$: narrow high-curvature spikes migrating toward $0$ can leave every pointwise limit equal to $1 < 3/2$ while collapsing the integral to $0$.
- **Formal counterexample**: `Papers.arxiv_2202_11673.erratum_prop2_pointwise_vs_uniform_counterexample` in [ErrataCounterexamples.lean](Papers/arxiv_2202_11673/ErrataCounterexamples.lean) constructs an explicit smooth sequence $g_n \in C^2(\mathbb{R})$ on $I = \mathbb{R}$ with $k_0 = 2$, $x_n^* = 0$, $g_n'(0) = 0$, $g_n''(0) = -1$, unique strict global maximum at $0$, and pointwise limit $g_n''(x)/g_n''(0) \to 1$ for every $x \in \mathbb{R}$, yet $\left(\int_{\mathbb{R}} \mathrm{e}^{g_n(x) - g_n(0)}\,\mathrm{d}x\right)\sqrt{-g_n''(0)} \to 0$.
- **Amended formalization**: `Papers.arxiv_2202_11673.prop2_generalized_laplace_approximation` requires uniform-in-$y$ curvature control `≤ 3 / 2` across $y \in (-\delta, \delta)$ in the domain for $n \ge N_1$.

### 3. Example 1: Divergent Negative Exponent in Substituted Gamma Integral

- **Location**: `paper3_extremes.tex`, Section 2.3 (line 365).
- **Source display**:
  $$n^{1/p} \int_0^\infty \mathrm{e}^{-n x^p}\,\mathrm{d}x = \frac{1}{p}\int_0^\infty y^{-1/p - 1} \mathrm{e}^{-y}\,\mathrm{d}y = \Gamma\left(\frac{1}{p} + 1\right).$$
- **Note**: Under the change of variables $y = n x^p$, one has $\mathrm{d}x = \frac{1}{p} n^{-1/p} y^{1/p - 1}\,\mathrm{d}y$, so the exponent of $y$ in the integrand is $+1/p - 1$, not $-1/p - 1$. Because $-1/p - 1 < -1$ for every integer $p \ge 1$, the printed integrand $y^{-1/p - 1}\mathrm{e}^{-y}$ has a non-integrable singularity at $0^+$ and is not Lebesgue integrable on $(0, \infty)$.
- **Formal verification & repair**:
  - `Papers.arxiv_2202_11673.erratum_example1_negative_exponent_diverges` ([ErrataCounterexamples.lean](Papers/arxiv_2202_11673/ErrataCounterexamples.lean)) proves $\neg\text{IntegrableOn}(y \mapsto y^{-1/p - 1}\mathrm{e}^{-y}, (0, \infty))$ for every integer $p \ge 1$.
  - `Papers.arxiv_2202_11673.example1_corrected_gamma_integral` ([ErrataCounterexamples.lean](Papers/arxiv_2202_11673/ErrataCounterexamples.lean)) and `Papers.arxiv_2202_11673.example1_monomial_exact` ([LaplaceExamples.lean](Papers/arxiv_2202_11673/LaplaceExamples.lean)) prove the corrected identity $\frac{1}{p}\int_0^\infty y^{1/p - 1}\mathrm{e}^{-y}\,\mathrm{d}y = \Gamma(1/p + 1) = n^{1/p}\int_0^\infty \mathrm{e}^{-n x^p}\,\mathrm{d}x$.

### 4. Minor Typographical Notes

The following non-essential typographical slips in `paper3_extremes.tex` are noted for clarity:

- **Example 2 (lines 371–381)**: Line 371 writes $I = [0, \infty)$ in the opening sentence while lines 377 and 381 integrate over $(-\infty, \infty)$; line 373 also writes $g_n'(0 + x \cdot n) / g_n'(0) = 1 + 2 n^2 x$ whereas $g_n(x) = -x - n x^2$ has $g_n'(0) = -1$ and $g_n'(0 + x(-g_n'(0))^{-1})/g_n'(0) = 1 + 2nx$ (formalized with $|1 + 2nx|$ in `example2_shifted_quadratic_k1_fails` in [LaplaceExamples.lean](Papers/arxiv_2202_11673/LaplaceExamples.lean)).
- **Section 3 intermediate displays (lines 465–469)**: Line 465 omits the opening parenthesis in $\sqrt{2\sigma_0+\sigma_1)u}$, and lines 468–469 factor $\sqrt{2}(\sigma_0 + \sigma_1)\sqrt{u}$ instead of $\sqrt{2(\sigma_0 + \sigma_1)u}$. The target tail rates in lines 450–456, 463, and 473–476 use the exact $\sqrt{2(\sigma_0 + \sigma_1)u}$ scaling, as verified in [Extremes.lean](Papers/arxiv_2202_11673/HaverWinterstein/Extremes.lean).

## Source & Attribution

- **Title**: *Extremal Characteristics of Conditional Models*
- **Author(s)**: Stan Tendijck, Jonathan Tawn, Philip Jonathan
- **Copyright**: Copyright © 2022 Stan Tendijck, Jonathan Tawn, Philip Jonathan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.11673 (`arXiv:2202.11673v1`); DOI: https://doi.org/10.1007/s10687-022-00453-7; Extremes
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This Lean 4 formalization covers every analytical definition, construction, proposition, example, table classification, and proof in the compiled manuscript `paper3_extremes.tex` (`arXiv:2202.11673v1`). All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms and zero `sorry`s.

- **Section 2 (Methodology & Examples)**: classical interior Laplace approximation (`Proposition 1`), repaired generalized variable-mode Laplace lower bound (`Proposition 2`), explicit counterexamples to two missing hypotheses in literal `Proposition 2` and to the printed negative exponent in `Example 1`, and complete proofs of `Examples 1–3` (including real-parameter Gamma Stirling tightness in `Example 3`).
- **Section 3 (Haver–Winterstein Model)**: hybrid log-normal / Weibull marginal density (`HW_HS`), non-degenerate joint parameter witness (`nonempty_hwParams`), conditional log-normal kernel (`HW_TP`), two-mode structure and dominance (`2 * μ₂ < k`), two-sided logarithmic marginal survival bounds $\mathbb{P}(Y > y) = \exp\{-\log^2 y / (2(\sigma_0 + \sigma_1)) + O(\log y)\}$, exponential-scale quantile inversion, joint survival decay $\chi(u) = \exp\{-(2 + \sigma_1/\sigma_0)u + O(u^{1/2 + \mu_2/k})\}$, vanishing upper tail dependence $\chi = 0$, and negative asymptotic independence $\eta = (2 + \sigma_1/\sigma_0)^{-1} \in (0, 1/2)$.
- **Section 4 (Heffernan–Tawn Model & Inverted-Logistic Case Study)**: exact finite-threshold Heffernan–Tawn model on standard Laplace margins (`IsExactHTModel`) with a continuous bivariate probability-measure witness (`exists_isExactHTModel`), the finite-endpoint remark ($\eta = \alpha$), Proposition 3 ($\delta \ge (1 - \beta)^{-1}$), uniqueness of $c_0 \in (0, 1/\alpha)$ and all seven rows of Table 1 (`table1_row1`–`table1_row7`), monotonicity of Table 1 Row 2's $\eta(\alpha, \beta, \gamma)$ in $\alpha$ and $\beta$, negative extremal association ($\eta < 1/2$) with positive $(\alpha, \beta)$, and the inverted bivariate logistic case study showing non-$\eta$-invariance ($\eta_{HT} = (\xi + 1)^{-1} < 2^{-\xi} = \eta$ for $\xi \in (0, 1)$).
- **Outside theorem scope**: empirical Monte Carlo simulations and numerical integration plots (such as the simulated confidence bands in Figure 4 for $\xi = 0.35$) are numerical illustrations rather than mathematical theorems; the underlying analytical comparison $\eta_{HT} < \eta$ is proved in full generality for all $\xi \in (0, 1)$.

## Reusable Library Modules (`PaperLib/`)

Paper-independent analytical and probabilistic foundations developed for this formalization:

- `PaperLib/Analysis/Asymptotics/GeneralizedLaplace.lean`: classical interior Laplace approximation, repaired $k_0$-th order generalized variable-mode Laplace lower bound, Gamma evaluation of $\int_0^\infty \mathrm{e}^{-c x^p}\,\mathrm{d}x$, shifted Gaussian limit, and Stirling Gamma-integral limit.
- `PaperLib/Probability/ExtremeValue/AsymptoticIndependence.lean`: quantile-level tail dependence $\chi(p)$ and $\chi$, asymptotic independence $\eta(p)$ and $\eta$, exponential-scale joint survival `expScaleJointSurvival`, standard Laplace quantile inversion, and $\eta$ characterization on standard Laplace margins.
- `PaperLib/Statistics/Dependence/Copula/InvertedExtremeValue.lean`: inverted bivariate logistic copula on standard Laplace margins (`invLogisticLaplaceMeasure`), exact marginal and joint survival identities, and exact asymptotic independence $\eta = 2^{-\xi}$.

## Paper Modules (`Papers/arxiv_2202_11673/`)

Root import module: [Papers/arxiv_2202_11673.lean](Papers/arxiv_2202_11673/) (all declarations reside in `namespace Papers.arxiv_2202_11673`):

- [ErrataCounterexamples.lean](Papers/arxiv_2202_11673/ErrataCounterexamples.lean): shrinking-domain and pointwise-vs-uniform counterexamples to literal Proposition 2, divergence of $y^{-1/p-1}\mathrm{e}^{-y}$, and corrected Gamma evaluation for Example 1.
- [LaplaceExamples.lean](Papers/arxiv_2202_11673/LaplaceExamples.lean): Proposition 1, amended Proposition 2, and Examples 1–3.
- [HaverWinterstein/Basic.lean](Papers/arxiv_2202_11673/HaverWinterstein/Basic.lean): Haver–Winterstein parameters, `nonempty_hwParams`, marginal/joint measures, and two-mode bounds.
- [HaverWinterstein/Extremes.lean](Papers/arxiv_2202_11673/HaverWinterstein/Extremes.lean): marginal survival bounds, quantile inversion, exponential-scale joint survival bounds, $\chi = 0$, and $\eta = (2 + \sigma_1/\sigma_0)^{-1}$.
- [HeffernanTawn/Basic.lean](Papers/arxiv_2202_11673/HeffernanTawn/Basic.lean): Weibull residual tail survival, `IsExactHTModel`, continuous witness `exists_isExactHTModel`, finite-endpoint remark, and Proposition 3.
- [HeffernanTawn/Table.lean](Papers/arxiv_2202_11673/HeffernanTawn/Table.lean): characteristic root $c_0$, Table 1 Rows 1–4 ($\alpha \in (0, 1)$), monotonicity in $\alpha$ and $\beta$, and witness with $\alpha, \beta > 0$ and $\eta < 1/2$.
- [HeffernanTawn/TableBoundary.lean](Papers/arxiv_2202_11673/HeffernanTawn/TableBoundary.lean): Table 1 Rows 5–7 ($\alpha = 0$ boundary regimes).
- [HeffernanTawn/InvLogistic.lean](Papers/arxiv_2202_11673/HeffernanTawn/InvLogistic.lean): inverted-logistic conditional tail limit, associated exact HT measure $(X_{HT}, Y_{HT})$, Table 1 Row 6 match, and non-$\eta$-invariance $\eta_{HT} < \eta$.

See `## Formalization Notes` for documented statement discrepancies in the compiled preprint.

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2202_11673'
```

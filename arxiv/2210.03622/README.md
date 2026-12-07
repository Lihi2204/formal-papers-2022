# Bias-Reduced Estimation of Mean Absolute Deviation Around the Median

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Michele Lambardi di San Miniato, *"Bias-reduced estimation of mean absolute deviation around the median"* (`arXiv:2210.03622v1`, `https://arxiv.org/abs/2210.03622`, DOI `https://doi.org/10.2139/ssrn.4308385`).

## Overview

In a linear median-regression model $Y_i = x_i^\top \beta + \gamma \epsilon_i$ ($i = 1, \dots, n$) with i.i.d. errors satisfying $\mathbb{P}(\epsilon_i \le 0) = 1/2$, $\mathbb{E}|\epsilon_i| = 1$, and $v = \mathbb{V}|\epsilon_i| < \infty$, the oracle mean absolute deviation (MAD) around the true median regression line is

$$\bar{\gamma} = \gamma(\beta) = \frac{1}{n} \sum_{i=1}^n |Y_i - x_i^\top \beta|,$$

which is unbiased ($\mathbb{E}\bar{\gamma} = \gamma$) with variance $\mathbb{V}\bar{\gamma} = \gamma^2 v / n$. Replacing $\beta$ by the $\ell_1$-regression estimator $\hat{\beta} \in \arg\min_b \gamma(b)$ yields the plug-in MAD estimator $\hat{\gamma} = \gamma(\hat{\beta}) \le \bar{\gamma}$, which suffers a downward first-order bias of order $O(n^{-1})$ due to in-sample minimization pressure:

$$\hat{\gamma} - \bar{\gamma} = -\frac{1}{n} W_n^\top D_1^{-1} W_n + o_p(n^{-1}) = -\gamma \frac{\chi^2_p / n}{4 f(0)} + o_p(n^{-1}),$$

where $D_0 = \lim_{n\to\infty} n^{-1} X^\top X$, $D_1 = (f(0)/\gamma) D_0$, and $W_n \rightsquigarrow \mathcal{N}(0, D_0 / 4)$. Consequently, $\mathbb{E}\hat{\gamma} = (1 - c_n)\gamma + o(n^{-1})$ with $c_n = (p/n) / (4 f(0))$, motivating both the exact bias-reduced estimator $\tilde{\gamma} = \hat{\gamma} / (1 - c_n)$ and the empirical bias-reduced estimator $\check{\gamma} = \hat{\gamma} / (1 - \hat{c}_n)$ using a consistent density estimate $\hat{f}(0) = f(0) + o_p(1)$.

This formalization establishes both the Section 2 abstract deductions from the Bahadur–Kiefer representation and local asymptotic normality (LAN) expansion and the complete end-to-end linear-model proofs starting directly from the linear-model assumptions, together with explicit non-degenerate two-dimensional $\mathrm{Laplace}(0, 1)$ joint-satisfiability witnesses.

## Architecture & Module Map

### Paper Modules (`namespace Papers.arxiv_2210_03622`)

- [`Papers/arxiv-2210.03622.lean`](Papers/arxiv_2210_03622/): Umbrella module re-exporting all seven paper modules.
- [`Papers/arxiv-2210.03622/Defs.lean`](Papers/arxiv_2210_03622/Defs.lean): Core definitions (`madCriterion`, `oracleMad`, `pluginMad`, `biasCorrection`, `biasReducedMad`, `empiricalBiasCorrection`, `empiricalBiasReducedMad`, `madZStat`), stochastic order predicates (`IsLittleOInProb`, `IsLittleOReal`, `IsTightInProb`), finite-sample optimality and bias inequalities (`oracleMad_eq_linearModel`, `integral_oracleMad`, `isMinOn_expected_madCriterion`, `pluginMad_le_oracleMad`, `integral_pluginMad_le`), and error distribution evaluations (`normal_mad_error_properties` for $\mathcal{N}(0, \pi/2)$ and `laplace_mad_error_properties` for $\mathrm{Laplace}(0, 1)$).
- [`Papers/arxiv-2210.03622/Errata.lean`](Papers/arxiv_2210_03622/Errata.lean): Explicit counterexamples and repaired theorems for two source notes in `main.tex:111` ($\mathbb{V}\bar{\gamma} = \gamma^2 v / n$) and `main.tex:114` (Vitali uniform integrability for $\mathbb{E}[o_p(n^\alpha)] = o(n^\alpha)$).
- [`Papers/arxiv-2210.03622/AbstractAsymptotics.lean`](Papers/arxiv_2210_03622/AbstractAsymptotics.lean): Section 2 abstract deductions from Bahadur–Kiefer and LAN to Equations (3)–(5) (`eq_koenker_of_bahadur_lan`, `hasLaw_chiSquared_scaled_quadForm`, `eq_degfreed_of_eq_koenker`, `eq_leadbias_of_eq_degfreed`), first-order expectation bias elimination for $\tilde{\gamma}$ (`biasReducedMad_expectation_bias_reduced`, `biasReducedMad_sub_oracleMad_expansion`), and asymptotic equivalence of $\check{\gamma}$ and $\tilde{\gamma}$ up to $o_p(n^{-1})$ (`empiricalBiasCorrection_sub_biasCorrection`, `empiricalBiasReducedMad_sub_biasReducedMad`, `empiricalBiasReducedMad_sub_oracleMad_expansion`).
- [`Papers/arxiv-2210.03622/ZStat.lean`](Papers/arxiv_2210_03622/ZStat.lean): Asymptotic $\mathcal{N}(0, 1)$ distribution of `madZStat` for $\bar{\gamma}$, $\hat{\gamma}$, $\tilde{\gamma}$, and $\check{\gamma}$ (`madZStat_oracleMad_tendstoInDistribution`, `madZStat_of_degfreed_tendstoInDistribution`, `madZStat_biasReducedMad_tendstoInDistribution_of_expansion`, `madZStat_empiricalBiasReducedMad_tendstoInDistribution_of_expansion`), plus the non-degenerate 2D $\mathrm{Laplace}(0, 1)$ joint witness `exists_linearModel_mad_witness`.
- [`Papers/arxiv-2210.03622/BiasReduction.lean`](Papers/arxiv_2210_03622/BiasReduction.lean): End-to-end linear-model proofs (`linearModel_lan_at_tight`, `linearModel_lan_at_local`, `linearModel_oracleMad_consistent`, `linearModel_eq_koenker`, `linearModel_scaled_quadForm_tendstoInDistribution_chiSquared`, `linearModel_integral_scaled_quadForm_tendsto`, `linearModel_eq_degfreed`, `linearModel_eq_leadbias`, `linearModel_biasReducedMad_expectation_bias_reduced`, `linearModel_pluginMad_consistent`, `linearModel_biasReducedMad_sub_oracleMad_expansion`, `linearModel_empiricalBiasReducedMad_sub_biasReducedMad`, `linearModel_empiricalBiasReducedMad_sub_oracleMad_expansion`, `linearModel_madZStat_pluginMad_tendstoInDistribution`, `linearModel_madZStat_biasReducedMad_tendstoInDistribution`, `linearModel_madZStat_empiricalBiasReducedMad_tendstoInDistribution`, `linearModel_tendsto_mul_variance_pluginMad`).
- [`Papers/arxiv-2210.03622/LaplaceMedianMoments.lean`](Papers/arxiv_2210_03622/LaplaceMedianMoments.lean): Eighth-moment bounds for i.i.d. $\mathrm{Laplace}(0, 1)$ partial sums and sample medians (`integral_sum_pow_eight_le_of_mem_Icc`, `l1Median1D`, `median_card_lt_le_half`, `median_card_gt_le_half`, `abs_sum_abs_sub_median_le`, `integral_laplace_median_pow_eight_le`).
- [`Papers/arxiv-2210.03622/LeadBiasWitness.lean`](Papers/arxiv_2210_03622/LeadBiasWitness.lean): Non-degenerate joint-satisfiability witness `exists_linearModel_leadbias_witness` verifying both Vitali uniform integrability hypotheses (`hUI`, `hUI_sq`) and all expectation and variance conclusions on the 2D $\mathrm{Laplace}(0, 1)$ model.

### Reusable `PaperLib` Modules

- [`PaperLib/Statistics/QuantileRegression/ConvexArgminLimit.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Statistics/Estimation/QuantileRegression/ConvexArgminLimit.lean): Uniform convergence on compact balls of convex functions (`Statistics.convex_tendsto_uniform_on_closedBall`, `Statistics.convex_tendstoInMeasure_uniform_on_closedBall`) and the Convexity Lemma / argmin convergence in probability under quadratic LAN approximations (`Statistics.convex_argmin_tendstoInMeasure`, `Statistics.convex_argmin_tendstoInMeasure_exact`).
- [`PaperLib/Statistics/QuantileRegression/MedianAsymptotics.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Statistics/Estimation/QuantileRegression/MedianAsymptotics.lean): Knight's identity (`Statistics.knightIdentity`), median score CLT (`Statistics.medianScore_tendstoInDistribution`), pointwise and uniform convergence in probability of the median regression LAN objective (`Statistics.medianLanObj_tendstoInMeasure_uniform`), Koenker's Bahadur–Kiefer representation (`Statistics.koenker_median_bahadur_kiefer`), and LAN at the $\ell_1$-minimizer (`Statistics.koenker_median_lan_at_argmin`).

## Statement-to-Lean Mapping

| Paper Reference (`main.tex`) | Mathematical Statement | Lean 4 Declaration(s) |
| --- | --- | --- |
| §2 (`main.tex:104`) | MAD criterion $\gamma(b) = n^{-1}\sum_{i=1}^n \|Y_i - x_i^\top b\|$ | `Papers.arxiv_2210_03622.madCriterion` |
| §2 (`main.tex:105–106`) | Population optimality $\beta \in \arg\min_b \mathbb{E}\gamma(b)$, $\gamma = \mathbb{E}\gamma(\beta)$ | `Papers.arxiv_2210_03622.isMinOn_expected_madCriterion`, `integral_abs_sub_eq_gamma` |
| §2 (`main.tex:110`) | Oracle MAD $\bar{\gamma} = \gamma(\beta)$, unbiasedness $\mathbb{E}\bar{\gamma} = \gamma$, plug-in $\hat{\gamma} \le \bar{\gamma}$ | `Papers.arxiv_2210_03622.oracleMad`, `integral_oracleMad`, `pluginMad_le_oracleMad`, `integral_pluginMad_le` |
| §2 (`main.tex:110–111`) | Moments for $\mathcal{N}(0, \pi/2)$ ($v = \pi/2 - 1$) and $\mathrm{Laplace}(0, 1)$ ($v = 1$) | `Papers.arxiv_2210_03622.normal_mad_error_properties`, `laplace_mad_error_properties` |
| §2 (`main.tex:111`) | Oracle MAD variance $\mathbb{V}\bar{\gamma} = \gamma^2 v / n$ and plug-in variance limit | `Papers.arxiv_2210_03622.variance_oracleMad_eq`, `linearModel_tendsto_mul_variance_pluginMad` |
| §2 (`main.tex:114`) | Stochastic order $o_p(n^\alpha)$ and expectation transfer under uniform integrability | `Papers.arxiv_2210_03622.IsLittleOInProb`, `isLittleOReal_integral_of_isLittleOInProb_of_unifIntegrable` |
| Eq. (1) (`main.tex:117–119`) | Bahadur–Kiefer representation $\sqrt{n}(\hat{\beta} - \beta) = D_1^{-1} W_n + o_p(1)$ | `Statistics.koenker_median_bahadur_kiefer` |
| Eq. (2) (`main.tex:121–123`) | Local asymptotic normality $\frac{n}{2}\{\gamma(b_n) - \bar{\gamma}\} = -\delta_n^\top W_n + \frac{1}{2}\delta_n^\top D_1 \delta_n + o_p(1)$ | `Papers.arxiv_2210_03622.linearModel_lan_at_tight`, `linearModel_lan_at_local` |
| Eq. (3) (`main.tex:127–129`) | Quadratic expansion $\hat{\gamma} - \bar{\gamma} = -n^{-1} W_n^\top D_1^{-1} W_n + o_p(n^{-1})$ | `Papers.arxiv_2210_03622.eq_koenker_of_bahadur_lan`, `linearModel_eq_koenker` |
| Eq. (4) (`main.tex:131–134`) | Chi-squared form $\hat{\gamma} - \bar{\gamma} = -\gamma \frac{\chi^2_p / n}{4 f(0)} + o_p(n^{-1})$ | `Papers.arxiv_2210_03622.eq_degfreed_of_eq_koenker`, `linearModel_eq_degfreed` |
| Eq. (5) (`main.tex:136–138`) | Leading bias $\mathbb{E}\hat{\gamma} = (1 - c_n)\gamma + o(n^{-1})$, $c_n = \frac{p/n}{4f(0)}$ | `Papers.arxiv_2210_03622.eq_leadbias_of_eq_degfreed`, `linearModel_eq_leadbias` |
| §2 (`main.tex:139–140`) | Exact bias-reduced estimator $\tilde{\gamma} = \hat{\gamma}/(1 - c_n)$ and $\mathbb{E}\tilde{\gamma} = \gamma + o(n^{-1})$ | `Papers.arxiv_2210_03622.biasReducedMad`, `linearModel_biasReducedMad_expectation_bias_reduced` |
| §2 (`main.tex:142–144`) | Empirical bias-reduced estimator $\check{\gamma} = \hat{\gamma}/(1 - \hat{c}_n) = \tilde{\gamma} + o_p(n^{-1})$ | `Papers.arxiv_2210_03622.empiricalBiasReducedMad`, `linearModel_empiricalBiasReducedMad_sub_biasReducedMad` |
| §3 (`main.tex:154`) | Asymptotic normality $Z = (G/\gamma - 1)/\sqrt{v/n} \rightsquigarrow \mathcal{N}(0, 1)$ | `Papers.arxiv_2210_03622.linearModel_madZStat_{pluginMad,biasReducedMad,empiricalBiasReducedMad}_tendstoInDistribution` |
| §2–3 Joint Witnesses | Unconditional 2D $\mathrm{Laplace}(0, 1)$ joint satisfiability of all hypotheses | `Papers.arxiv_2210_03622.exists_linearModel_mad_witness`, `exists_linearModel_leadbias_witness` |

## Formalization Notes

1. **Scale factor $\gamma^2$ in the oracle MAD variance (`main.tex:111`, `arXiv:2210.03622v1`):**
   In `main.tex:111`, the variance of the oracle MAD estimator $\bar{\gamma} = n^{-1}\sum_{i=1}^n |Y_i - x_i^\top \beta|$ is written as $\mathbb{V}\bar{\gamma} = v / n$, omitting the $\gamma^2$ scale factor. Because $Y_i - x_i^\top \beta = \gamma \epsilon_i$ with $\gamma > 0$ and $\mathbb{V}|\epsilon_i| = v$, the exact identity is $\mathbb{V}\bar{\gamma} = \gamma^2 v / n$ (equivalently $\mathbb{V}(\bar{\gamma}/\gamma) = v / n$, matching the standardized $Z$-statistic denominator $\sqrt{v/n}$ in `main.tex:154`). In `Papers.arxiv_2210_03622.Errata`, `counterexample_variance_oracleMad_eq_v_div_n` constructs an explicit non-degenerate linear model ($p = 2$, $n = 1$, $\gamma = 2 > 0$, $\beta \neq 0$, nonzero covariates) where $\mathbb{V}\bar{\gamma} = 4v/n \neq v/n$, alongside the exact repaired variance identities `variance_oracleMad_eq` and `variance_oracleMad_div_gamma_eq` and the plug-in variance limit `Papers.arxiv_2210_03622.linearModel_tendsto_mul_variance_pluginMad` ($\lim_{n\to\infty} n\,\mathbb{V}\hat{\gamma}_n = \gamma^2 v$ and $\lim_{n\to\infty} n\,\mathbb{V}(\hat{\gamma}_n/\gamma) = v$).

2. **Uniform integrability for expectation convergence of $o_p(n^\alpha)$ sequences (`main.tex:114`, `arXiv:2210.03622v1`):**
   In `main.tex:114`, it is stated that every sequence $X_n = o_p(n^\alpha)$ with finite expectations satisfies $\mathbb{E}[X_n] = o(n^\alpha)$. Convergence in probability $X_n / n^\alpha \to_p 0$ alone does not guarantee $L^1$ convergence without uniform integrability. In `Papers.arxiv_2210_03622.Errata`, `counterexample_expectation_isLittleOInProb` exhibits, for every $\alpha \in \mathbb{R}$, an explicit sequence of integrable random variables on a probability space with $X_n = o_p(n^\alpha)$ and $\mathbb{E}[X_n] = n^\alpha \neq o(n^\alpha)$, while `isLittleOReal_integral_of_isLittleOInProb_of_unifIntegrable` and `isLittleOReal_integral_of_isLittleOInProb_of_uniformIntegrable` establish $\mathbb{E}[X_n] = o(n^\alpha)$ under Vitali's uniform integrability condition on $\{X_n / n^\alpha\}$. Both `Papers.arxiv_2210_03622.linearModel_eq_leadbias` (`main.tex:137`) and `Papers.arxiv_2210_03622.linearModel_tendsto_mul_variance_pluginMad` include this explicit uniform integrability hypothesis, and `Papers.arxiv_2210_03622.exists_linearModel_leadbias_witness` proves unconditionally that both uniform integrability hypotheses hold on a non-degenerate two-dimensional $\mathrm{Laplace}(0, 1)$ linear model.

3. **Section 3 numerical simulation plots (`main.tex:149–199`, Figures 1(a)–(d)):**
   Section 3 presents Monte Carlo normal QQ-plots (1000 replicates across normal/Laplace responses and normal/ANOVA designs) illustrating the finite-sample behavior of $Z$ across $(p, k = n/p)$, complementing the classical asymptotic normality and bias-reduction theorems formalized in `ZStat.lean` and `BiasReduction.lean`.

## Source & Attribution

- **Title:** Bias-reduced estimation of mean absolute deviation around the median
- **Author:** Michele Lambardi di San Miniato
- **Copyright:** Original paper copyright © 2022 Michele Lambardi di San Miniato
- **Source:** [arXiv:2210.03622v1](https://arxiv.org/abs/2210.03622) · DOI: [10.2139/ssrn.4308385](https://doi.org/10.2139/ssrn.4308385)
- **License:** Creative Commons Attribution 4.0 International ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), [legal code](https://creativecommons.org/licenses/by/4.0/legalcode)), provided without warranties (§ 5).
- **Adaptation & Non-Endorsement:** AI-generated Lean 4 formalization of the mathematical definitions, theorems, and proofs (incorporating the repaired variance scale factor and Vitali uniform integrability condition noted above), released under the Apache 2.0 license with no endorsement by the original author implied.

# A Stress-Strength Reliability Model using Exponential-Gamma$(3,\lambda)$ Distribution

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Beenu Thomas and V. M. Chacko, *A Stress-Strength Reliability Model using Exponential-Gamma$(3,\lambda)$ Distribution*, `arXiv:2212.07940v1`.

## Source & Attribution

- **Title**: *A Stress-Strength Reliability Model using Exponential-Gamma(3,$\lambda$) Distribution*
- **Author(s)**: Beenu Thomas, V. M. Chacko
- **Copyright**: Copyright © 2022 Beenu Thomas, V. M. Chacko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.07940 (`arXiv:2212.07940v1`); arXiv stat.ME (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

All definitions, propositions, and theorems of `arXiv:2212.07940v1` are formalized in `Papers.arxiv_2212_07940`.

## Module Map

- [`Papers/arxiv-2212.07940.lean`](Papers/arxiv_2212_07940/) — Top-level umbrella importing all six submodules.
- [`Distribution.lean`](Papers/arxiv_2212_07940/Distribution.lean) — Probability density (`egdPDFReal`, `egdPDF`), convex mixture decomposition into `expMeasure` and `gammaMeasure 3`, probability measure (`egdMeasure`), cumulative distribution function (`egdCDFFormula`, `cdf_egdMeasure_eq`), survival function (`survivalFun_egdMeasure_of_nonneg`), and exponential-power moments.
- [`StressStrength.lean`](Papers/arxiv_2212_07940/StressStrength.lean) — Closed-form stress-strength reliability $R = \mathbb{P}(X > Y)$ (`stressStrengthFormula`, `prob_gt_egd_eq_stressStrengthFormula`), five-term integral decomposition, range $(0, 1)$, swap identity $R(\lambda_1, \lambda_2) + R(\lambda_2, \lambda_1) = 1$, Fréchet derivative `hasFDerivAt_stressStrengthFormula`, exact rational values for Section 4 parameter pairs, and counterexamples to Section 2/3 display typos (`errata_line65_counterexample`, `errata_partialDeriv_counterexample`).
- [`MaximumLikelihood.lean`](Papers/arxiv_2212_07940/MaximumLikelihood.lean) — Joint likelihood (`egdLikelihood`), log-likelihood (`egdLogLik`), score equations (`egdScore1`), negative Hessian (`egdNegHess1`), strict concavity (`strictConcaveOn_egdLogLik1`), existence, uniqueness, positivity, and Borel measurability of `egdMLE` (`existsUnique_mle_of_pos`, `measurable_egdMLE`).
- [`FisherInfo.lean`](Papers/arxiv_2212_07940/FisherInfo.lean) — Single-observation Fisher information $I_1(r)$ (`egdFisherInfo`), finite-sample and asymptotic Fisher/covariance matrices (`egdSampleFisherMatrix`, `egdAsympFisherMatrix`, `egdAsympCovMatrix`), First and Second Bartlett identities (`integral_egdScoreTerm_eq_zero`, `integral_egdScoreTerm_sq_eq_fisherInfo`), and uniform local Lipschitz bound on `egdNegHessTerm` (`abs_egdNegHessTerm_sub_le`).
- [`AsymptoticNormality.lean`](Papers/arxiv_2212_07940/AsymptoticNormality.lean) — Plug-in reliability MLE $\hat{R}_{ML}$ (`stressStrengthMLE`), strong consistency and convergence in probability of `egdMLE` (`egdMLE_tendsto_ae`, `egdMLE_tendsto_measure_abs_sub_ge`), one-dimensional asymptotic normality (`tendstoInDistribution_egdMLE_1d`), and joint bivariate asymptotic normality in `EuclideanSpace ℝ (Fin 2)` (`tendstoInDistribution_egdMLE_2d`).
- [`ConfidenceInterval.lean`](Papers/arxiv_2212_07940/ConfidenceInterval.lean) — Asymptotic variance (`egdAsympVar`, `egdFiniteSampleAsympVar`), multivariate delta-method asymptotic normality of $\hat{R}_{ML}$ (`tendstoInDistribution_stressStrengthMLE`), studentized Slutsky convergence (`tendstoInDistribution_studentized_stressStrengthMLE`), asymptotic $100(1-\omega)\%$ confidence interval coverage (`stressStrengthCI`, `tendsto_prob_mem_stressStrengthCI_of_quantile`), asymptotic variance counterexample (`errata_asympVar_counterexample`), Section 5 jute fiber datasets and MLE well-definedness (`jute10mmSample`, `jute20mmSample`, `jute_fiber_mle_wellDefined`), and an active joint witness on `Measure.infinitePi` (`exists_egd_stressStrength_model_witness`).

## Paper-to-Formalization Correspondence

| Paper Location (`arXiv:2212.07940v1`) | Mathematical Content | Formal Declaration(s) |
|---|---|---|
| Section 1, Eq. (1) & Section 2 | $EGD(3, \lambda)$ PDF and CDF | `egdPDFReal`, `lintegral_egdPDF_eq_one`, `egdCDFFormula`, `cdf_egdMeasure_eq` |
| Section 2, Eq. (2) | Reliability $R = \mathbb{P}(X > Y)$ | `stressStrengthFormula`, `prob_gt_egd_eq_stressStrengthFormula` |
| Section 3, Eqs. (3)–(4) & score displays | Likelihood, log-likelihood, score equations, unique MLE | `egdLikelihood_eq_formula`, `log_egdLikelihood_eq_egdLogLik`, `hasDerivAt_egdLogLik1`, `existsUnique_mle_of_pos`, `egdMLE` |
| Section 3, Eq. (5) | Plug-in MLE $\hat{R}_{ML}$ | `stressStrengthMLE`, `stressStrengthMLE_eq_paper`, `measurable_stressStrengthMLE` |
| Section 3 (Fisher & gradient) | Fisher information matrix $I(\lambda)$ and gradient $d(\lambda)$ | `egdFisherInfo`, `egdSampleFisherMatrix`, `egdAsympFisherMatrix`, `hasFDerivAt_stressStrengthFormula` |
| Section 3 (Asymptotics & CI) | Delta-method normality of $\hat{R}_{ML}$, studentization, $100(1-\omega)\%$ CI | `tendstoInDistribution_egdMLE_2d`, `tendstoInDistribution_stressStrengthMLE`, `tendstoInDistribution_studentized_stressStrengthMLE`, `stressStrengthCI`, `tendsto_prob_mem_stressStrengthCI_of_quantile` |
| Section 4 (Parameters) | Exact $R(\lambda_1, \lambda_2)$ at $(0.5, 1.5)$, $(1, 1.5)$, $(1, 0.5)$ | `stressStrengthFormula_sim_values` |
| Section 5 (Datasets 1 & 2) | 10 mm and 20 mm jute fiber datasets and MLE existence/uniqueness | `jute10mmSample`, `jute20mmSample`, `jute_fiber_mle_wellDefined` |

Monte Carlo simulation averages in Section 4 (Tables 1–3) and numerical root-finding / goodness-of-fit p-values in Section 5 (Table 4) are empirical numerical outputs rather than mathematical theorems and are excluded accordingly. See [Formalization Notes](#formalization-notes) for mathematical discrepancies identified in `arXiv:2212.07940v1`.

## Formalization Notes

This document records mathematical discrepancies identified in Beenu Thomas and V. M. Chacko, *A Stress-Strength Reliability Model using Exponential-Gamma$(3,\lambda)$ Distribution* (`arXiv:2212.07940v1`, `main.tex`), together with formal counterexamples and corrected statements in `Papers.arxiv_2212_07940`.

1. **Direction of inequality in $R$ (Section 1, `main.tex:65`)**:
   - *Published text*: Line 65 writes $R = P(X < Y)$ while the Abstract (line 46), Section 1 (line 57), Section 2 (lines 75–102), and Section 4 define and evaluate $R = P(X > Y) = P(Y < X) = \int_0^\infty f_X(x) F_Y(x)\,dx$.
   - *Formal counterexample*: `Papers.arxiv_2212_07940.errata_line65_counterexample` (`StressStrength.lean`) proves that for independent $X \sim EGD(3, 1/2)$ and $Y \sim EGD(3, 3/2)$, $\mathbb{P}(X < Y) = 103/640 \neq 537/640 = \mathbb{P}(Y < X)$.
   - *Correction*: `prob_gt_egd_eq_stressStrengthFormula` formalizes $R = \mathbb{P}(Y < X) = \mathbb{P}(X > Y)$.

2. **Missing factor of $6$ in $\partial R / \partial \lambda_1$ (Section 3, line 157)**:
   - *Published text*: The numerator of $\partial R / \partial \lambda_1$ prints $(+\lambda_2^2 + 20\lambda_2 + 3)\lambda_1^3$, omitting the factor $6$ on $\lambda_2^2$.
   - *Formal counterexample*: `Papers.arxiv_2212_07940.errata_partialDeriv_counterexample` (`StressStrength.lean`) shows that at $(\lambda_1, \lambda_2) = (1, 1)$ the printed formula evaluates to $-183/512$, whereas the true partial derivative is $-47/128$.
   - *Correction*: `stressStrengthPartial1` and `hasDerivAt_stressStrengthFormula_fst` use $(6\lambda_2^2 + 20\lambda_2 + 3)\lambda_1^3$.

3. **Numerator term, denominator exponents, and missing parenthesis in $\partial R / \partial \lambda_2$ (Section 3, line 162)**:
   - *Published text*: The display for $\partial R / \partial \lambda_2$ omits $+3$ in $(6\lambda_1^2 + 20\lambda_1 + 3)\lambda_2^3$, drops a closing parenthesis in the numerator, and writes $(1+\lambda_1)^2(1+\lambda_2)$ in the denominator instead of $(1+\lambda_1)(1+\lambda_2)^2$.
   - *Formal counterexample*: `Papers.arxiv_2212_07940.errata_partialDeriv_counterexample` (`StressStrength.lean`) shows that at $(\lambda_1, \lambda_2) = (1, 1)$ the printed formula evaluates to $185/512$, whereas the true partial derivative is $47/128$.
   - *Correction*: `stressStrengthPartial2` and `hasDerivAt_stressStrengthFormula_snd` implement the exact derivative.

4. **Fisher information scaling and index typos in the asymptotic variance (Section 3, lines 166 and 170–171)**:
   - *Published text*: $I(\lambda)$ in lines 142–148 is the unnormalized two-sample Fisher matrix $I_{n,m}(\lambda_1, \lambda_2) = \mathrm{diag}(n I_1(\lambda_1), m I_1(\lambda_2))$, yet line 166 writes $\sqrt{n+m}(\hat{R}_{ML} - R) \to^d N(0, d^\prime(\lambda) I^{-1}(\lambda) d(\lambda))$ and line 170 writes $AV(\hat{R}_{ML}) = \frac{1}{n+m} d^\prime(\lambda) I^{-1}(\lambda) d(\lambda)$. Line 171 also prints $V(\hat{\lambda}_1) d_2^2$ (for $V(\hat{\lambda}_2) d_2^2$) and $(\hat{\lambda}_1 \hat{\lambda}_1)$ (for $\mathrm{Cov}(\hat{\lambda}_1, \hat{\lambda}_2) = 0$).
   - *Formal counterexample*: `Papers.arxiv_2212_07940.errata_asympVar_counterexample` (`ConfidenceInterval.lean`) verifies at $(n, m) = (10, 10)$ and $(\lambda_1, \lambda_2) = (1, 1)$ that $AV(\hat{R}_{ML}) = d^\top I_{10,10}^{-1} d > 0$ differs by a factor of $20$ from $\frac{1}{n+m} d^\top I_{10,10}^{-1} d$.
   - *Correction*: Under $n_k / (n_k + m_k) \to p \in (0, 1)$, $\sqrt{n_k + m_k}(\hat{R}_{ML} - R)$ has asymptotic variance $\sigma^2(p, \lambda_1, \lambda_2) = d^\top \bar{I}_p(\lambda_1, \lambda_2)^{-1} d$ (`egdAsympVar`, `tendstoInDistribution_stressStrengthMLE`), and the finite-sample asymptotic variance is $AV(\hat{R}_{ML}) = d^\top I_{n,m}(\lambda_1, \lambda_2)^{-1} d$ (`egdFiniteSampleAsympVar`, `tendstoInDistribution_studentized_stressStrengthMLE`).

5. **Minor typographical omissions in Section 3 displays (lines 108, 121, and 136)**:
   - *Published text*: Line 108 writes $\sum_{j=1}^n y_j$ for $\sum_{j=1}^m y_j$, line 121 omits $y_j$ in $-\sum_{j=1}^m$, and line 136 omits hats on $\lambda_1, \lambda_2$ on the right-hand side of $\hat{R}_{ML}$.
   - *Correction*: Formalized with exact sample sizes and estimator arguments in `egdLikelihood`, `egdLogLik`, and `stressStrengthMLE_eq_paper`.

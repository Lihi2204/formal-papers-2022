# On the Validity of Bootstrap Uncertainty Estimates in the Mallows--Binomial Model

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A Lean 4 formalization of the mathematical definitions, estimating equations, strong consistency, coordinate-wise local asymptotic normality (LAN), and nonparametric bootstrap validity results from Michael Pearce and Elena A. Erosheva, *On the validity of bootstrap uncertainty estimates in the Mallows-Binomial model* (`arXiv:2206.12365`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *On the validity of bootstrap uncertainty estimates in the Mallows-Binomial model*
- **Author(s)**: Michael Pearce, Elena A. Erosheva
- **Copyright**: Copyright © 2022 Michael Pearce, Elena A. Erosheva (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.12365 (`arXiv:2206.12365v2`); arXiv math.ST (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

The Mallows--Binomial model combines a Mallows $\phi$ ranking distribution on $\mathfrak{S}_J$ (parameterized by consensus ranking $\pi_p$ induced by ordering $p \in (0, 1)^J$ from least to greatest and dispersion $\theta > 0$) with $J$ independent $\mathrm{Binomial}(M, p_j)$ rating distributions. Because the discrete ordering $\pi_p$ enters the likelihood, discontinuities occur on hyperplanes where $p_j = p_k$ ($j \ne k$). Under the paper's interior and tie-free parameter assumptions ($p_{0j} \ne p_{0k}$ for $j \ne k$, $p_{0j} \in (a, b) \subset [0, 1]$, $\theta_0 \in (c, d) \subset [0, \infty)$, $J \ge 2$, $M \ge 1$), the formalization establishes every theoretical result of the preprint under standard Lean axioms:

1. **Model, Likelihood & Strong Consistency (`Model.lean`, `Consistency.lean`)**: Defines the consensus ranking $\pi_p$, proves open-ball local constancy of $\pi_p$ around any tie-free $p_0$, constructs the single-judge, finite-sample, and infinite i.i.d. Mallows--Binomial probability measures, proves the joint likelihood factorizations (Equations (1)--(8)), proves strict Kullback--Leibler identifiability and a uniform strong law of large numbers on compact parameter boxes, and constructs a measurable isotonic maximum likelihood estimator `canonicalMLE` whose estimates converge almost surely to $(p_0, \theta_0)$ and eventually preserve the true consensus ranking $\pi_{p_0}$.
2. **Coordinate-Wise LAN of $\hat{p}_j$ (`QualityLAN.lean`)**: Proves that on the constant-consensus open ball around $p_0$, $\frac{\partial}{\partial p_j} \bar{D}(\pi, \pi_p) = 0$, reducing the coordinate score equation to the Binomial MLE $\hat{p}_j = \bar{x}_j / M$, and proves $\sqrt{I}(\hat{p}_j - p_{0j}) \xrightarrow{d} \mathcal{N}(0, p_{0j}(1 - p_{0j}) / M)$ for every $j \in \{1, \dots, J\}$.
3. **Coordinate-Wise LAN of $\hat{\theta}$ (`DispersionLAN.lean`)**: Proves the dispersion score equation $\bar{D}(\pi, \pi_p) = \kappa_J(\theta) = -\psi_J'(\theta)/\psi_J(\theta)$, connects $\kappa_J(\theta)$ and $v_J(\theta)$ to their Fligner--Verducci closed forms (Equations (18)--(20)), proves the central limit theorem $\sqrt{I}(\bar{D}(\pi, \pi_{p_0}) - \kappa_J(\theta_0)) \xrightarrow{d} \mathcal{N}(0, v_J(\theta_0))$, and applies the $C^1$ delta method to $\kappa_J^{-1}$ to prove $\sqrt{I}(\hat{\theta} - \theta_0) \xrightarrow{d} \mathcal{N}(0, v_J(\theta_0)^{-1})$ with strictly positive finite asymptotic variance.
4. **Joint LAN, Nonparametric Bootstrap Validity & Marginal Coverage (`JointBootstrap.lean`)**: Combines consistency, local constancy of $\pi_p$, and coordinate-wise LAN for $(\hat{p}, \hat{\theta})$, proves almost-sure and in-probability Kolmogorov-distance consistency of the nonparametric bootstrap for all $J + 1$ coordinates of `canonicalMLE`, proves asymptotic marginal coverage $1 - \alpha_1 - \alpha_2$ of percentile and basic (Hall) bootstrap confidence intervals, and proves the $(J + 1)$-dimensional hypercube coverage lower bound $1 - (J + 1)\alpha$ from Section 4.

## Module Map

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2206_12365/Model.lean`](Papers/arxiv_2206_12365/Model.lean) | §2.1--§2.2 (Eqs. 1--8) | `consensusRanking`, `exists_ball_consensusRanking_eq`, `mallowsBinomialMeasure`, `mallowsBinomialSampleMeasure`, `mallowsBinomialInfiniteMeasure`, `logLikCriterion`, `scaledLikelihood` |
| [`Papers/arxiv_2206_12365/Consistency.lean`](Papers/arxiv_2206_12365/Consistency.lean) | §2.2 (Consistency) | `paramBox`, `isotonicParamBox`, `popFixedOrderLogLik`, `isKLIdentifiableOn_popFixedOrderLogLik`, `ae_tendsto_of_isEmpiricalMaximizerOn_scaledLikelihood`, `canonicalMLE`, `ae_tendsto_canonicalMLE` |
| [`Papers/arxiv_2206_12365/QualityLAN.lean`](Papers/arxiv_2206_12365/QualityLAN.lean) | §3.1 (Eqs. 9--13) | `hasDerivAt_logLikCriterion_update`, `eq_avgRating_div_of_isEmpiricalMaximizerOn_logLikCriterion`, `ae_eventually_canonicalMLE_fst_eq_avgRating_div`, `tendstoInDistribution_canonicalMLE_fst` |
| [`Papers/arxiv_2206_12365/DispersionLAN.lean`](Papers/arxiv_2206_12365/DispersionLAN.lean) | §3.2 (Eqs. 14--25) | `hasDerivAt_logLikCriterion_snd`, `deriv_logLikCriterion_snd_eq_zero_iff_eq_mallowsKappaInv`, `mallowsKappa_closedForm_of_pos`, `ae_eventually_canonicalMLE_snd_eq_mallowsKappaInv`, `dispersionAsympVar`, `tendstoInDistribution_canonicalMLE_snd` |
| [`Papers/arxiv_2206_12365/JointBootstrap.lean`](Papers/arxiv_2206_12365/JointBootstrap.lean) | §3.3 & §4 | `canonicalMLE_coordinatewiseLAN`, `bootCanonicalMLE`, `ae_tendsto_kolmogorovCdfDist_bootstrap_canonicalMLE_fst`, `ae_tendsto_kolmogorovCdfDist_bootstrap_canonicalMLE_snd`, `tendsto_measureReal_mem_Icc_bootstrap_percentileCI_canonicalMLE_fst`, `tendsto_measureReal_mem_Icc_bootstrap_percentileCI_canonicalMLE_snd`, `liminf_measureReal_mem_hypercube_bootstrap_percentileCI` |
| `Papers/arxiv_2206_12365.lean` | Root export | Re-exports all paper modules under `Papers.arxiv_2206_12365` |

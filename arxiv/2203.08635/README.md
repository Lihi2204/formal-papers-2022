# Measurability of Functionals and of Ideal Point Forecasts (`arXiv:2203.08635v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tobias Fissler and Hajo Holzmann, *Measurability of functionals and of
ideal point forecasts* (`arXiv:2203.08635v1`, Electronic Journal of Statistics 2022, Vol. 16,
No. 2, 5019–5034).

## Source & Attribution

- **Title**: *Measurability of functionals and of ideal point forecasts*
- **Author(s)**: Tobias Fissler, Hajo Holzmann
- **Copyright**: Copyright © 2022 Tobias Fissler, Hajo Holzmann (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.08635 (`arXiv:2203.08635v1`); DOI: https://doi.org/10.1214/22-EJS2062; Electronic Journal of Statistics 2022, Vol. 16, No. 2, 5019-5034
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled results and proofs in `main.tex` (`arXiv:2203.08635v1`,
Sections 2–5) are formalized under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s and zero custom axioms:

- **Section 2 (General framework for point forecasts)**: Markov-kernel characterization of
  conditional distributions (Lemma 3.1) and measurability of ideal point
  forecasts (Lemma 3.2), including the sub-$\sigma$-algebra regular
  conditional probability specialization.
- **Section 3 (Measurability of functionals — Examples 1–4)**:
  - Example 3.3 (Moments): Giry measurability of moments $P \mapsto \int x^k\,dP(x)$ on the
    $k$-th moment domain and Gaussian witness.
  - Example 3.4 (Quantiles): Giry measurability of lower and upper $\alpha$-quantiles,
    Kuratowski–Ryll-Nardzewski measurable selection from the quantile interval $[\underline{q}_\alpha,
    \overline{q}_\alpha]$ for Markov kernels, and conditional-law measurability at continuity points
    of the quantile function.
  - Example 3.5 (Weighted averages of quantiles): Giry measurability of extended-real weighted
    averages of quantiles $\int_0^1 q_\gamma(P) w(\gamma)\,d\gamma \in [-\infty, \infty]$ on the
    extended-real well-defined domain $\mathcal{P}_w$ (`erealWeightedQuantileProbaSet`) as well as
    their real-valued finite-integral restriction (`weightedQuantileProbaSet`) for nonnegative
    regulated weights $w$ via Riemann-sum approximation, specializing to extended-real and
    one-sided finite-tail upper Expected Shortfall, lower Expected Shortfall, and Range Value at
    Risk.
  - Lemma 3.6 & Example 3.7 (CoVaR/CoES): measurability of threshold
    evaluations $F \mapsto F((T(F), \infty))$, $F((-\infty, T(F)))$, $F(\{T(F)\})$ and of the
    discontinuity-corrected conditional law $\eta(\mathrm{P}_{X,Y})$, $\mathrm{CoVaR}_{\alpha \mid \beta}$,
    and $\mathrm{CoES}_{\alpha \mid \beta}$.
- **Section 4 (Elicitable functionals)**:
  - Theorem 4.1: Giry measurability of the lower elicited functional $T_{\min}$,
    upper elicited functional $T_{\max}$, and Bayes risk $T_{\mathrm{ent}}$ for jointly
    continuous loss functions with convex level sets, together with ideal point forecast
    measurability corollaries.
  - Example 4.2 (Expectiles and generalized $\tau$-quantiles): Newey–Powell asymmetric squared loss, strong
    convexity and coercivity of the modified expectile loss, first-order characterization, and
    consistency and Giry measurability of generalized $\tau$-quantiles for general convex
    strictly increasing $\phi_1, \phi_2 : [0, \infty) \to [0, \infty)$ with $\phi_1(0) =
    \phi_2(0) = 0$ (plus power-function and quadratic expectile specializations).
  - Example 4.3 (Variance and Expected Shortfall): elicitability and Giry measurability of variance
    (via squared loss), upper Expected Shortfall $\mathrm{ES}_\alpha^+$ (via the
    Rockafellar–Uryasev loss), and lower Expected Shortfall $\mathrm{ES}_\alpha^-$ (via the lower
    shortfall loss `lowerRuLoss`, consistent for $q_\alpha^-$ with Bayes risk $-\mathrm{ES}_\alpha^-$).
  - Identifiable functionals: Giry measurability of strictly identifiable functionals and ideal
    point forecasts induced by continuous identification functions.
- **Section 5 (Scoring rules)**:
  - Lemma 5.1: measurability of proper/strictly proper scoring rules on
    $\mathcal{P}(\mathbb{R})$ and $\mathcal{P}(\mathbb{R}^d)$ with right- or left-continuous
    representations, applied to the Continuous Ranked Probability Score (CRPS).
  - Example 5.4 (Logarithmic score): measurability of the logarithmic scoring rule on
    right-continuous densities with respect to Lebesgue measure on $\mathbb{R}$.

## Module Map

- [`Papers/arxiv_2203_08635/ForecastingFoundations.lean`](Papers/arxiv_2203_08635/ForecastingFoundations.lean): Section 2
  (Lemma 3.1, Lemma 3.2) and Section 3
  Example 3.3 integrable-law bridge.
- [`Papers/arxiv_2203_08635/MomentsAndQuantiles.lean`](Papers/arxiv_2203_08635/MomentsAndQuantiles.lean): Section 3
  Example 3.3 (higher moments) and Example 3.4 (lower/upper
  quantiles, quantile interval selections, and conditional-law measurability).
- [`Papers/arxiv_2203_08635/RegulatedWeights.lean`](Papers/arxiv_2203_08635/RegulatedWeights.lean): Nonnegative
  regulated weight infrastructure and Riemann-sum measurability for quantile integrals (supporting
  Example 3.5).
- [`Papers/arxiv_2203_08635/SpectralAndSystemicRisk.lean`](Papers/arxiv_2203_08635/SpectralAndSystemicRisk.lean): Section 3
  Example 3.5 (extended-real and finite-integral weighted quantile averages, ES, Range VaR),
  Lemma 3.6, and Example 3.7 ($\mathrm{CoVaR}$ and $\mathrm{CoES}$).
- [`Papers/arxiv_2203_08635/GeneralizedQuantiles.lean`](Papers/arxiv_2203_08635/GeneralizedQuantiles.lean): Expectile
  and generalized $\tau$-quantile loss definitions, continuity, convexity, and coercivity
  infrastructure (supporting Section 4).
- [`Papers/arxiv_2203_08635/ElicitableFunctionals.lean`](Papers/arxiv_2203_08635/ElicitableFunctionals.lean): Section 4
  (Theorem 4.1, expectiles and generalized $\tau$-quantiles,
  Example 4.3 for variance and upper/lower Expected Shortfall, and identifiable functionals).
- [`Papers/arxiv_2203_08635/ScoringRules.lean`](Papers/arxiv_2203_08635/ScoringRules.lean): Section 5
  (Lemma 5.1, CRPS, and Example 5.4).
- [`PaperLib/Probability/Cdf/ERealQuantile.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Cdf/ERealQuantile.lean),
  [`PaperLib/Probability/Decision/RiskMeasure.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Decision/RiskMeasure.lean),
  and [`PaperLib/Probability/Decision/SpectralRiskMeasure.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Decision/SpectralRiskMeasure.lean):
  Reusable extended-real lower/upper quantiles, Effros-measurable quantile intervals,
  Giry-measurable threshold evaluations, Rockafellar–Uryasev Expected Shortfall, and spectral risk
  measures on `ProbabilityMeasure ℝ`.

## Formalization Notes

- **Generalized $\tau$-quantile normalization (Section 4, Example 4.2)**: The source manuscript
  states $L_{\tau,\phi_1,\phi_2}(a,y) = \mathbf{1}\{y \le a\}(1-\tau)\phi_1(|a-y|) + \mathbf{1}\{y > a\}\tau\phi_2(|a-y|)$
  for convex, strictly increasing $\phi_1,\phi_2 : [0,\infty) \to [0,\infty)$ without explicitly
  repeating the normalization $\phi_1(0) = \phi_2(0) = 0$ (which is assumed in Bellini, Klar,
  Müller, and Rosazza Gianin 2014). If $\phi_1(0)$ or $\phi_2(0)$ is strictly positive, the
  expected loss can jump at atoms and fail to attain a minimum: in
  `not_isConsistentLoss_generalizedQuantileLoss_unnormalized`, for $\tau = 1/4$,
  $\phi_1(u) = \phi_2(u) = u + 1$, and $P = \delta_0$, the minimizer set is empty. Including
  $\phi_1(0) = \phi_2(0) = 0$ implies right-continuity at $0$ by convexity on $[0, \infty)$ and
  yields consistency (`isConsistentLoss_generalizedQuantileLoss`) and Giry measurability on the
  natural integrable domain `generalizedQuantileProbaSet`.
- **Lower Expected Shortfall Bayes-risk sign convention (Section 4, Example 4.3)**: Under the
  minimization Bayes-risk convention $T_{\mathrm{ent}}(P) = \min_a \bar{L}(a, P)$, upper
  Expected Shortfall $\mathrm{ES}_\alpha^+(P)$ equals the Bayes risk of the Rockafellar–Uryasev
  loss (`ruLoss α`), while the lower Expected Shortfall $\mathrm{ES}_\alpha^-(P) =
  \alpha^{-1} \int_0^\alpha q_u^-(P)\,du$ satisfies $-\mathrm{ES}_\alpha^-(P) = \min_a
  \mathbb{E}_P[L_\alpha^-(a, Y)]$ for the lower shortfall loss $L_\alpha^-(a, y) = -a +
  \alpha^{-1}\max(a - y, 0)$ (`lowerRuLoss α`), which has $q_\alpha^-(P)$ in its minimizer set
  (`valueAtRiskFunctional_mem_minimizerSet_lowerRuLoss`,
  `bayesRiskFunctional_lowerRuLoss_eq_neg_lowerExpectedShortfall`).

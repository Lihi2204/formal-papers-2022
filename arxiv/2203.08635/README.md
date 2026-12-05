# Measurability of Functionals and of Ideal Point Forecasts (`arXiv:2203.08635v1`)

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
  - Example 3.5 (Weighted averages of quantiles): Giry measurability of weighted averages of quantiles
    $\int_0^1 q_\gamma(P) w(\gamma)\,d\gamma$ for nonnegative regulated weights $w$ via Riemann-sum
    approximation, specializing to upper/lower Expected Shortfall and Range Value at Risk.
  - Lemma 3.6 & Example 3.7 (CoVaR/CoES): measurability of threshold
    evaluations $F \mapsto F((T(F), \infty))$, $F((-\infty, T(F)))$, $F(\{T(F)\})$ and of the
    discontinuity-corrected conditional law $\eta(\mathrm{P}_{X,Y})$, $\mathrm{CoVaR}_{\alpha \mid \beta}$,
    and $\mathrm{CoES}_{\alpha \mid \beta}$.
- **Section 4 (Elicitable functionals)**:
  - Theorem 4.1: Giry measurability of the lower elicited functional $T_{\min}$,
    upper elicited functional $T_{\max}$, and Bayes risk $T_{\mathrm{ent}}$ for jointly
    continuous loss functions with convex level sets, together with ideal point forecast
    measurability corollaries.
  - Expectiles and generalized $\tau$-quantiles: Newey–Powell asymmetric squared loss, strong
    convexity and coercivity of the modified expectile loss, first-order characterization, and
    Giry measurability of expectiles and generalized $\tau$-quantiles.
  - Example 4.3 (Variance and Expected Shortfall): elicitability and Giry measurability of variance (via
    squared loss) and Expected Shortfall $\mathrm{ES}_\alpha$ (via the Rockafellar–Uryasev
    loss).
  - Identifiable functionals: Giry measurability of strictly identifiable functionals and ideal
    point forecasts induced by continuous identification functions.
- **Section 5 (Scoring rules)**:
  - Lemma 5.1: measurability of proper/strictly proper scoring rules on
    $\mathcal{P}(\mathbb{R})$ and $\mathcal{P}(\mathbb{R}^d)$ with right- or left-continuous
    representations, applied to the Continuous Ranked Probability Score (CRPS).
  - Example 5.4 (Logarithmic score): measurability of the logarithmic scoring rule on
    right-continuous densities with respect to a $\sigma$-finite reference measure $\mu$ on $\mathbb{R}$.

## Module Map

- [`Papers/arxiv-2203.08635.lean`](Papers/arxiv_2203_08635/): Public umbrella importing all five
  paper modules.
- [`Papers/arxiv-2203.08635/ForecastingFoundations.lean`](Papers/arxiv_2203_08635/ForecastingFoundations.lean): Section 2
  (Lemma 3.1, Lemma 3.2) and Section 3
  Example 3.3 integrable-law bridge.
- [`Papers/arxiv-2203.08635/MomentsAndQuantiles.lean`](Papers/arxiv_2203_08635/MomentsAndQuantiles.lean): Section 3
  Example 3.3 (higher moments) and Example 3.4 (lower/upper
  quantiles, quantile interval selections, and conditional-law measurability).
- [`Papers/arxiv-2203.08635/SpectralAndSystemicRisk.lean`](Papers/arxiv_2203_08635/SpectralAndSystemicRisk.lean): Section 3
  Example 3.5 (weighted quantile averages, ES, Range VaR),
  Lemma 3.6, and Example 3.7 ($\mathrm{CoVaR}$ and $\mathrm{CoES}$).
- [`Papers/arxiv-2203.08635/ElicitableFunctionals.lean`](Papers/arxiv_2203_08635/ElicitableFunctionals.lean): Section 4
  (Theorem 4.1, expectiles and generalized $\tau$-quantiles,
  Example 4.3, and identifiable functionals).
- [`Papers/arxiv-2203.08635/ScoringRules.lean`](Papers/arxiv_2203_08635/ScoringRules.lean): Section 5
  (Lemma 5.1, CRPS, and Example 5.4).
- [`PaperLib/Probability/Cdf/ERealQuantile.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Cdf/ERealQuantile.lean):
  Reusable extended-real lower/upper quantiles, Effros-measurable quantile intervals, and
  Giry-measurable threshold evaluations on `ProbabilityMeasure ℝ`.

## Formalization Notes

None. All statements and examples in Sections 2–5 of `arXiv:2203.08635v1` are faithfully formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

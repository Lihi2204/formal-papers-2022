# Formalization of `arXiv:2212.09544v1`: Design and Structure Dependent Priors for Scale Parameters in Latent Gaussian Models

- **Authors**: Aldo Gardini, Fedele Greco, Carlo Trivisano
- **Preprint**: `arXiv:2212.09544v1` (`stat.ME`, `math.ST`, `stat.TH`)
- **Journal DOI**: `10.1214/24-BA1454` (*Bayesian Analysis*, 2024)
- **Lean Namespace**: `Papers.arxiv_2212_09544`
- **Axioms**: Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)

## Overview

This directory formalizes the mathematical definitions, integral equations, spectral decompositions, distributional identities, and counterexample repairs in Gardini, Greco, and Trivisano (*Design and Structure Dependent Priors for Scale Parameters in Latent Gaussian Models*, `arXiv:2212.09544v1`).

## Module Map

- [`Papers/arxiv_2212_09544.lean`](Papers/arxiv_2212_09544/) — Top-level umbrella module exporting all declarations in `Papers.arxiv_2212_09544`.
- [`Defs.lean`](Papers/arxiv_2212_09544/Defs.lean) — Core definitions: Beta distribution of the second kind `B2(b, p, q)` (Eq. (2)), centering matrix `M`, `(n - 1)`-normalized sampling variance `V_ν` and covariance `C_{u, v}` (Eq. (3)), `₂F₀` and `₂ℱ₀` mixture density (Eq. (6)), Pfaff-continued `₂F₁`, Box (1954) moment parameters `(α̃, β̃)` (Eq. (12)), DSD prior density and measure (Eq. (15)), and Ruben (1962) series coefficients (Appendix B).
- [`BetaTwoAndMellin.lean`](Papers/arxiv_2212_09544/BetaTwoAndMellin.lean) (building on [`B2Distribution.lean`](Papers/arxiv_2212_09544/B2Distribution.lean), [`BetaTwoMellin.lean`](Papers/arxiv_2212_09544/BetaTwoMellin.lean), and [`TwoF0Mixture.lean`](Papers/arxiv_2212_09544/TwoF0Mixture.lean)) — Section 2.1 tail and origin asymptotics of `B2(b, p, q)`, Half-`t` reparametrization (`B2(c² d, 1/2, d/2)`), Appendix A Mellin transform convolution, Proposition 3.1 (`twoF0PDFReal_eq_hypergeometric2F0`, `₂ℱ₀` Gamma–B2 mixture density, Mellin transform, moments, and Section 3.4 quantile calibration), plus the counterexample `prop2f0_erratum_integrates_half` to the extra `Γ(1 + α - p)` factor printed in Eq. (6).
- [`GaussianQuadraticForms.lean`](Papers/arxiv_2212_09544/GaussianQuadraticForms.lean) — Centering matrix projection properties, spectral decomposition of Gaussian quadratic forms (Appendix B), trace and nonzero eigenvalue equivalences (Eq. (4)), Section 3.1 conditional moments and Sørbye–Rue variance/marginal distinctness theorem, Section 3.2 i.i.d. benchmark Gamma law (`V | σ² ~ Gamma((n - 1)/2, ((n - 1)/2)/σ²)`), and Box (1954) two-moment Gamma matching (Eqs. (11)–(12)).
- [`RubenSeries.lean`](Papers/arxiv_2212_09544/RubenSeries.lean) (building on [`RubenCoeff.lean`](Papers/arxiv_2212_09544/RubenCoeff.lean) and [`RubenDensity.lean`](Papers/arxiv_2212_09544/RubenDensity.lean)) — Appendix B Ruben (1962) recursive Gamma-series expansion for positive-definite Gaussian quadratic forms and the counterexample to the spurious leading factor `k` in `g_k`.
- [`HypergeometricAndDSDNorm.lean`](Papers/arxiv_2212_09544/HypergeometricAndDSDNorm.lean) — Pfaff transformation, Euler integral positivity of `₂F₁(a, b; c; z)` for `c > b > 0` and `z < 1`, and positivity of the DSD normalizing constant `𝒦_DSD`.
- [`DSDPrior.lean`](Papers/arxiv_2212_09544/DSDPrior.lean) (building on [`DSDIntegralHelpers.lean`](Papers/arxiv_2212_09544/DSDIntegralHelpers.lean), [`DSDIntegralEq.lean`](Papers/arxiv_2212_09544/DSDIntegralEq.lean), and [`DSDMellin.lean`](Papers/arxiv_2212_09544/DSDMellin.lean)) — Theorem 3.1 (Eqs. (14)–(15)): positivity, unit-mass normalization, and Mellin convolution identity solving the Fredholm integral equation for the DSD prior; special cases (`V = 𝒱` recovering `B2(b, p, q)` and `p = α̃` recovering `B2(b β̃ / β, α, q)`); sharpness of `p ≤ α̃`; `(0, 1)` range and strict monotonicity of the B2 and DSD kernels; and the `m = 1` fixed-effect specialization (Section 3.2, lines 185–197) with counterexample to the omitted `(n - 1)` denominator in line 195.
- [`MellinInversion.lean`](Papers/arxiv_2212_09544/MellinInversion.lean) — Appendix A and Section 3.2 Bromwich Mellin inversion (`3_Balanced_priors.tex` lines 96–102 and 158–165) via vertical Stirling/Gamma bounds, Mellin–Barnes representation of Kummer's `U` (DLMF 13.4.17), and pointwise uniqueness at continuity points for Mellin-transformable solutions of the DSD Fredholm integral equation (Eq. (14)).
- [`IGMRFAndLinearPredictor.lean`](Papers/arxiv_2212_09544/IGMRFAndLinearPredictor.lean) — Section 2.2 positive Sørbye–Rue scaling normalization; Section 3.3 intrinsic GMRF orthogonal trend/residual decomposition (Eq. (17)), Moore–Penrose spectral pseudoinverse `K⁻`, constrained sampling variance and design-matrix eigenvalue equivalence, and rank-deficiency proofs for connected graph Laplacians / CAR (`κ = 1`), first-order random walks (`RW1`, `κ = 1`), and second-order random walks (`RW2`, `κ = 2`); Section 3.4 default `p = 1/2, q = 3/2` and monotonicity of the calibrated scale `b(π₀)`; and Section 3.5 linear predictor sampling variance decomposition (`V_η = ∑_j V_{ν_j} + 2 ∑_{k < j} C_{ν_j, ν_k}` and `𝔼[V_η] = (P + Q) 𝔼[𝒱]`).

## Scope & Verification Notes

- All mathematical definitions, propositions, theorems, and proofs in Sections 1–3 and Appendices A–B are formalized `sorry`-free under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Sections 4 and 5 present empirical Monte Carlo simulations (`B = 500` synthetic datasets) and posterior MCMC case studies (Munich rental and Tokyo rainfall datasets); their empirical plots and numerical summaries are non-deductive, whereas the structural rank-deficiency and variance-decomposition properties referenced in Section 5 are proved in [`IGMRFAndLinearPredictor.lean`](Papers/arxiv_2212_09544/IGMRFAndLinearPredictor.lean).
- Three minor formula discrepancies in `arXiv:2212.09544v1` are documented with compiling counterexamples and adjusted formulations in [Formalization Notes](#formalization-notes).

## Formalization Notes

This note documents three mathematical discrepancies identified in the compiled LaTeX source of Aldo Gardini, Fedele Greco, and Carlo Trivisano, *Design and Structure Dependent Priors for Scale Parameters in Latent Gaussian Models* (`arXiv:2212.09544v1`, DOI `10.1214/24-BA1454`), together with compiling counterexamples and amended statements in `namespace Papers.arxiv_2212_09544`.

### 1. Normalizing Constant in Proposition 3.1 (Section 3.2, Eq. (6) and proof of Proposition 3.1)

- **Printed statement**: Eq. (6) (`3_Balanced_priors.tex` line 71) writes the density of the Gamma–B2 mixture `X | y ~ Gamma(α, β / y)`, `Y ~ B2(b, p, q)` as
  $$f_X(x) = \left(\frac{b}{\beta}\right)^q \frac{\Gamma(1 + \alpha - p)}{\Gamma(p)\, B(\alpha, q)}\, x^{-q-1}\, {}_2F_0\!\left(\alpha + q,\, p + q;\, -;\, -\frac{b}{x\beta}\right),$$
  and the unnumbered display in the proof of Proposition 3.1 (`3_Balanced_priors.tex` line 100) likewise writes `\Gamma(1 + \alpha - p)` in place of `\Gamma(p + q)` in the Kummer `U` representation.
- **Counterexample**: At `\alpha = 2`, `\beta = 1`, `b = 1`, `p = 1`, and `q = 2`, the printed numerator has `\Gamma(1 + \alpha - p) = \Gamma(2) = 1` instead of `\Gamma(p + q) = \Gamma(3) = 2`, so the printed expression equals `(1 / 2) f_X(x)` on `(0, \infty)` and integrates over `(0, \infty)` to `1 / 2 \neq 1`. Formalized in [`prop2f0_erratum_integrates_half`](Papers/arxiv_2212_09544/BetaTwoAndMellin.lean).
- **Formalized statement**: Replacing `\Gamma(1 + \alpha - p)` with `\Gamma(p + q)` yields the normalized probability density
  $$f_X(x) = \left(\frac{b}{\beta}\right)^q \frac{\Gamma(p + q)}{\Gamma(p)\, B(\alpha, q)}\, x^{-q-1}\, {}_2F_0\!\left(\alpha + q,\, p + q;\, -;\, -\frac{b}{x\beta}\right),$$
  which matches DLMF 13.4.17 and integrates to `1` for all `\alpha, \beta, b, p, q > 0`. Formalized in [`twoF0PDFReal_eq_hypergeometric2F0`](Papers/arxiv_2212_09544/BetaTwoAndMellin.lean) and [`integral_twoF0PDFReal_eq_one`](Papers/arxiv_2212_09544/BetaTwoAndMellin.lean).

### 2. Scale Parameter in the Fixed-Effect Specialization (`3_Balanced_priors.tex`, Section 3.2, line 195)

- **Printed statement**: For a single fixed effect `\boldsymbol{\nu} = \mathbf{x}\beta` (`m = 1`, `\beta | \sigma^2 \sim \mathcal{N}(0, \sigma^2)`) with `s_x^2 = \mathbf{x}^\top \mathbf{M} \mathbf{x} / (n - 1) > 0` and `p = 1/2`, `3_Balanced_priors.tex` line 195 states that the DSD prior is `\sigma^2 \sim \mathrm{B2}(b / s_x^2, \alpha, q)`.
- **Counterexample**: From Eq. (12) with single nonzero eigenvalue `\lambda_1 = (n - 1) s_x^2` (since `V_\nu = (\sigma^2 / (n - 1)) \lambda_1 X_1 = \sigma^2 s_x^2 X_1`), one has `\tilde{\alpha} = 1/2` and `\tilde{\beta} = ((n - 1) / 2) / \lambda_1 = (2 s_x^2)^{-1}`, whereas the i.i.d. benchmark has `\alpha = \beta = (n - 1)/2`. Substituting these into Theorem 3.1 (`\mathrm{B2}(b\tilde{\beta}/\beta, \alpha, q)`) gives scale `b\tilde{\beta}/\beta = b / ((n - 1) s_x^2)`. At `n = 3`, `s_x^2 = 1`, `b = 1`, `q = 2`, the true DSD prior `\mathrm{B2}(1/2, 1, 2)` has mean `1/2`, whereas the printed `\mathrm{B2}(1, 1, 2)` has mean `1`. Formalized in [`fixedEffect_erratum_n_three`](Papers/arxiv_2212_09544/DSDPrior.lean).
- **Formalized statement**: For `m = 1` and `p = 1/2`, the DSD prior is `\sigma^2 \sim \mathrm{B2}(b / ((n - 1) s_x^2), (n - 1)/2, q)`, so the standardized variance `s_x^2 \sigma^2` follows `\mathrm{B2}(b / (n - 1), (n - 1)/2, q)` independently of `s_x^2`. Formalized in [`dsdMeasure_fixedEffect`](Papers/arxiv_2212_09544/DSDPrior.lean) and [`map_mul_samplingVariance_dsdMeasure_fixedEffect`](Papers/arxiv_2212_09544/DSDPrior.lean).

### 3. Auxiliary Sequence `g_k` in Ruben's Series (`appendices.tex`, Appendix B, line 48)

- **Printed statement**: In Appendix B (`appendices.tex` line 48), the recursive coefficients `c_k` for the density of `Q(\mathbf{x}) \sim \sum_{i=1}^r \lambda_i \chi^2_1` are stated using `g_k = k \sum_{i=1}^r (1 - \rho / \lambda_i)^k` with a leading factor `k`.
- **Counterexample**: For `r = 1`, `\lambda_1 = 2`, and `\rho = 1`, the extra factor `k` yields `c_2 = (5/32) c_0` (instead of `(3/32) c_0`) and `\sum_{k=0}^\infty c_k = 2^{-1/2} e^{1/2} \neq 1`, so the resulting Gamma series fails to integrate to `1`. Formalized in [`ruben_erratum_sum_gt_one`](Papers/arxiv_2212_09544/RubenSeries.lean).
- **Formalized statement**: Omitting the leading factor `k` and setting `g_k = \sum_{i=1}^r (1 - \rho / \lambda_i)^k` (Ruben 1962, Equation 2.7) makes `f_Q(q)` nonnegative and equal to the exact Lebesgue density of `\sum_{i=1}^r \lambda_i \chi^2_1` whenever `|1 - \rho / \lambda_i| < 1` for all `i`. Formalized in [`rubenPDFReal_eq_density`](Papers/arxiv_2212_09544/RubenSeries.lean).

## Source & Attribution

- **Title**: *Design and Structure Dependent Priors for Scale Parameters in Latent Gaussian Models*
- **Authors / Creators**: Aldo Gardini, Fedele Greco, Carlo Trivisano
- **Copyright**: Copyright © 2022 Aldo Gardini, Fedele Greco, Carlo Trivisano
- **Source Links**: [https://arxiv.org/abs/2212.09544](https://arxiv.org/abs/2212.09544) (`arXiv:2212.09544v1`), DOI [https://doi.org/10.1214/24-BA1454](https://doi.org/10.1214/24-BA1454)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Warranty Disclaimer**: As provided under CC BY 4.0 Section 5, the original work and this adapted formalization are provided as-is without warranties of any kind.
- **Adaptation / Modification Notice**: This directory contains an AI-generated Lean 4 formalization and accompanying documentation adapted from the original preprint (`arXiv:2212.09544v1`), translating its mathematical definitions, theorems, and proofs into machine-checked Lean 4 code and documenting minor formula corrections in `## Formalization Notes`.
- **Non-Endorsement**: No endorsement of this formalization by the original authors or licensors is implied.

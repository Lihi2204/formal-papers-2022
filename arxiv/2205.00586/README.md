# Fitting Generalized Tempered Stable Distribution: Fractional Fourier Transform (FRFT) Approach

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, statistical inference framework, numerical Fourier
inversion scheme, and goodness-of-fit analysis in `arXiv:2205.00586v2`.

## Formalization Notes

The notes below record mathematical statement discrepancies and boundary conditions identified while
formalizing A. H. Nzokem and V. T. Montshiwa, *Fitting Generalized Tempered Stable distribution:
Fractional Fourier Transform (FRFT) Approach*, `arXiv:2205.00586v2` (`fmodelArxiv.tex`),
together with their compiling counterexamples and amended statements in
`namespace Papers.arxiv_2205_00586`.

1. **Denominator misprint in the Bilateral Gamma characteristic exponent (Section 2.1, Theorem 2.2, Eq. 2.14, line 405)**
   - *Source text*: Prints the $(\beta_-, \beta_+) \to (0, 0)$ limit as
     $$\Psi(\xi) = \mu\xi i - \alpha_+ \log\left(1 - \frac{1}{\lambda_+} i\xi\right) - \alpha_- \log\left(1 + \frac{1}{\lambda_+} i\xi\right),$$
     with $\lambda_+$ in the denominator of both logarithmic terms instead of $\lambda_-$ in the
     second term.
   - *Discrepancy & Lean counterexample*: Taking $\beta_- \to 0$ in Eq. 2.7 via
     Eq. 2.16 produces $-\alpha_- \log(1 + i\xi / \lambda_-)$, which is also
     required to obtain the Variance-Gamma formula Eq. 2.15 when
     $\alpha_+ = \alpha_- = \alpha$ and $\lambda_+ \neq \lambda_-$. At
     $(\mu, \alpha_+, \alpha_-, \lambda_+, \lambda_-, \xi) = (0, 1, 1, 1, 2, 1)$, the printed
     expression evaluates to $-\log 2$ whereas both the true $(\beta_-, \beta_+) \to (0, 0)$ limit
     and the Variance-Gamma formula evaluate to $-\log(3/2 - i/2)$
     (`CharacteristicFunction.lean`: `erratum_bilateralGamma_misprint`).
   - *Formalized repair*: `bilateralGammaCharExp`, `tendsto_gtsCharExpRaw_bilateralGamma`,
     `tendsto_gtsCharExp_bilateralGamma`, `bilateralGammaCharExp_eq_varianceGammaCharExp`, and weak
     convergence in `CumulantsAndCLT.lean` (`tendsto_gtsProbMeasure_bilateralGamma`).

2. **Parameter boundary conditions at $\beta_\pm \in \{0, 1\}$ and $\lambda_\pm = 0$ (Section 1 Eq. 1.1, Section 2 Eq. 2.3 & Eq. 2.5, Section 2.1 Theorem 2.1 Eq. 2.7, and Theorem 2.3 Eq. 2.17)**
   - *Source text*: States the parameter range $0 \le \beta_+ \le 1$, $0 \le \beta_- \le 1$,
     $\alpha_\pm \ge 0$, $\lambda_\pm \ge 0$ (lines 336, 353), asserts finite-variation
     integrability $\int_{-\infty}^{+\infty} \min(1, |x|)\,V(dx) < +\infty$ in Eq. 2.5 (line 365),
     writes the uncompensated Fourier integral and Gamma formula $\Gamma(-\beta_\pm)\bigl((\lambda_\pm \mp i\xi)^{\beta_\pm} - \lambda_\pm^{\beta_\pm}\bigr)$
     in Theorem 2.1 (Eqs. 2.7--2.9), and states finite cumulants $\kappa_k$ with $\lambda_\pm^{k - \beta_\pm}$
     in the denominator in Theorem 2.3 (Eq. 2.17).
   - *Discrepancy & Lean counterexamples*:
     - At the upper endpoint $\beta_+ = 1$ (or $\beta_- = 1$) with $\alpha_+ > 0, \lambda_+ > 0$,
       $V(dx)$ remains a valid infinite-variation Lévy measure (`isLevyMeasure_gtsLevyMeasure_of_lt_two`),
       but $\int_0^1 x \cdot \alpha_+ e^{-\lambda_+ x} x^{-2}\,dx = +\infty$, so Eq. 2.5 fails
       (`LevyMeasure.lean`: `not_isFiniteVariationLevyMeasure_gtsLevyMeasure_of_one_le`,
       `witness_gtsLevyMeasure_boundary_one`) and the uncompensated integrand $e^{iy\xi} - 1$ in
       Eq. 2.9 is not integrable for $\xi \neq 0$ (`CharacteristicFunction.lean`:
       `not_integrable_cexp_sub_one_oneSidedGTSMeasure_of_one_le`).
     - At $\beta_\pm = 0$, $\Gamma(-\beta_\pm) = \Gamma(0)$ has a simple pole while
       $(\lambda_\pm \mp i\xi)^0 - \lambda_\pm^0 = 0$ (`CharacteristicFunction.lean`:
       `erratum_gtsCharExpRaw_at_zero`), corresponding to the logarithmic boundary treated as a
       limit in Theorem 2.2.
     - At $\lambda_+ = 0$ (untempered power-law tail) with $\beta_+ = 1/2, \alpha_+ = 1$, the first
       jump moment $\int x\,V(dx)$ diverges (`CumulantsAndCLT.lean`:
       `not_integrable_id_gtsLevyMeasure_zero_lam`), so finite cumulants $\kappa_k$ ($k \ge 1$) in
       Theorem 2.3 require $\lambda_+ > 0$ and $\lambda_- > 0$.
   - *Formalized repair*: Finite-variation GTS parameters (`GTSParams`) use the sharp domain
     $\beta_+ < 1$, $\beta_- < 1$, $\alpha_\pm \ge 0$, $\lambda_\pm > 0$ (which also covers the
     negative stability indices $\beta_\pm < 0$ analyzed in Eq. 2.4 and estimated in Table 2);
     `gtsCharExp_eq_gtsCharExpRaw` proves Eq. 2.7 for all $\beta_\pm < 1$ with $\beta_\pm \neq 0$,
     and `gtsCharExp_zero_left`, `gtsCharExp_zero_right`, and `gtsCharExp_zero_zero` give the exact
     logarithmic formulas when $\beta_+ = 0$ or $\beta_- = 0$.

3. **Exponent sign misprint and power-series convergence radius in Theorem 2.1, Theorem 2.3, and Theorem 2.5 proofs (Section 2.1, Eqs. 2.10--2.11, Eqs. 2.18--2.20, and Eq. 2.21)**
   - *Source text*: In the proof of Theorem 2.3, Eq. 2.18 (line 432) writes
     $e^{\lambda_- y}$ instead of $e^{-\lambda_- y}$ in the negative-jump integral; and the proofs
     of Theorem 2.1 (Eqs. 2.10--2.11), Theorem 2.3 (Eqs. 2.19--2.20), and Theorem 2.5 (Eq. 2.21,
     line 467) expand $\Psi(\xi)$ as a power series $\sum_{k=0}^{+\infty} \frac{\kappa_k}{k!}(i\xi)^k$
     without noting the convergence constraint on $\xi$.
   - *Discrepancy & Lean counterexamples*: With $e^{+\lambda_- y}$ for $\lambda_- > 0, \alpha_- > 0, \xi \neq 0$,
     the integral on $(0, \infty)$ diverges (`CumulantsAndCLT.lean`: `not_integrableOn_pos_exp_misprint`).
     Moreover, the binomial/cumulant power series has radius of convergence $\lambda_+$ (one-sided)
     and $\min(\lambda_+, \lambda_-)$ (two-sided), failing to be summable at $\xi = 2$ on
     `GTSParams.symmetricHalf` where $\lambda_+ = \lambda_- = 1$ (`CumulantsAndCLT.lean`:
     `not_summable_gtsCharExp_series_at_two`).
   - *Formalized repair*: Theorem 2.1 (`gtsCharExp_eq_gtsCharExpRaw`) is proved globally for all
     $\xi \in \mathbb{R}$ via Fubini and differentiation under the integral sign; the one-sided
     Gamma/binomial series (`hasSum_oneSidedGTS_gamma_series`, `hasSum_oneSidedGTS_binomial_series`)
     and two-sided cumulant series (`hasSum_gtsCharExp`) are proved on their exact convergence
     discs $|\xi| < \lambda_+$ and $|\xi| < \min(\lambda_+, \lambda_-)$, which contain a
     neighborhood of $0$ (determining all cumulants at $\xi = 0$ in `CumulantsAndMoments.lean` and
     bounding $\Psi(\xi / \sqrt{t\kappa_2})$ for all sufficiently large $t$ in Theorem 2.5).

4. **Equal-intensity and equal-index condition in Section 2 skewness/symmetry comparison (Section 2, line 353)**
   - *Source text*: States after Eq. 2.3 that when $\lambda_+ > \lambda_-$ the
     distribution is skewed to the left, when $\lambda_+ < \lambda_-$ it is skewed to the right,
     and when $\lambda_+ = \lambda_-$ the distribution is symmetric (citing Rachev et al., 2011).
   - *Discrepancy & Lean counterexample*: In Rachev et al.'s classical tempered stable (`CTS`/`CGMY`)
     subfamily, $\alpha_+ = \alpha_-$ and $\beta_+ = \beta_-$ hold by definition; in the full
     asymmetric GTS family with $\alpha_+ \neq \alpha_-$ (or $\beta_+ \neq \beta_-$), $\lambda_+ = \lambda_-$
     alone does not make the centered law symmetric or give zero skewness, as witnessed at
     $(\mu, \beta_+, \beta_-, \alpha_+, \alpha_-, \lambda_+, \lambda_-) = (0, 1/2, 1/2, 2, 1, 1, 1)$
     (`CumulantsAndCLT.lean`: `erratum_asymmetric_of_lamPos_eq_lamNeg`).
   - *Formalized repair*: General reflection duality is proved in `gtsMeasure_map_neg`, and under
     equal intensities $\alpha_+ = \alpha_- > 0$ and equal stability indices $\beta_+ = \beta_- < 1$,
     symmetry at $\lambda_+ = \lambda_-$ (`gtsMeasure_symmetric_of_eq`) and the exact skewness sign
     relations (`gtsSkewness_neg_of_lamNeg_lt_lamPos`, `gtsSkewness_pos_of_lamPos_lt_lamNeg`) hold.

## Source & Attribution

- **Title**: *Fitting Generalized Tempered Stable distribution: Fractional Fourier Transform (FRFT) Approach*
- **Author(s)**: A. H. Nzokem, V. T. Montshiwa
- **Copyright**: Copyright © 2022 A. H. Nzokem, V. T. Montshiwa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.00586 (`arXiv:2205.00586v2`); arXiv q-fin.ST (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live in `namespace Papers.arxiv_2205_00586` and are verified under **standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero
megatheorems, and zero unproved hypotheses.

- **Formalized mathematical scope**: Every definition, analytical equation, intermediate proof
  identity, theorem, and corollary in Sections 1--5 of `arXiv:2205.00586v2` is formalized on
  canonical `Mathlib`, `TauCeti`, and `PaperLib` probability, measure-theoretic, Fourier, and
  quadrature carriers, including:
  - Sections 1 & 2 (`Eq. 1.1`, `Eq. 2.1`--`Eq. 2.6`): 7-parameter GTS Lévy measure $V(dx)$,
    exponential tempering factorization $q(x)\,V_{\mathrm{stable}}(dx)$, positive/negative
    one-sided decomposition, total-mass finite-activity ($\beta_\pm < 0$, compound Poisson) vs.
    infinite-activity ($\beta_+ \ge 0 \lor \beta_- \ge 0$) dichotomy, finite-variation Lévy
    integrability ($\beta_\pm < 1$), raw jump moments, reflection symmetry, and skewness sign laws.
  - Section 2.1 (`Theorem 2.1`--`Theorem 2.3`, `Corollary 2.4`, `Theorem 2.5`): canonical Poisson
    random measure Lévy process realization $Y_t = t\mu + X_{+,t} - X_{-,t}$, closed-form Gamma
    characteristic exponent (`Theorem 2.1`), one-sided Gamma/binomial and two-sided cumulant
    power-series expansions, Bilateral Gamma and Variance-Gamma small-index limits in both
    characteristic exponent and weak convergence of probability measures (`Theorem 2.2`),
    closed-form cumulants $\kappa_k$ and canonical `ProbabilityTheory.cumulant` evaluation,
    moment/cumulant generating functions, skewness and leptokurtic kurtosis (`Theorem 2.3`),
    Lévy-process marginal scaling (`Corollary 2.4`), and asymptotic Gaussian convergence as
    $t \to +\infty$ (`Theorem 2.5`).
  - Sections 3 & 4 (`Eq. 3.1`--`Eq. 3.6`, `Table 2`, `Table 3`): daily logarithmic return
    identities, $p$-parameter and 7-parameter GTS likelihood, log-likelihood, score vector,
    Hessian matrix, $C^2$ GTS parameter regularity on `gtsSmoothDomain`, second-order local maximum
    optimality conditions, strict GTS density positivity, Newton--Raphson iteration (with exact
    one-step convergence on the Gaussian location benchmark), Discrete Fractional Fourier Transform
    (`dfrft`, backed by `FastFourier.frft`) reduction to `ZMod.dft`, Bluestein chirp-$z$
    convolution factorization, two-stage composite-midpoint FRFT density-grid convergence to
    `gtsDensity`, and concrete verification of the fitted S&P 500, SPY ETF, and Bitcoin BTC
    parameter vectors (`sp500Fit`, `spyFit`, `btcFit`).
  - Section 5 (`Eq. 5.1`--`Eq. 5.6`): GTS cumulative distribution function regularity and density
    derivative, GTS density Fourier transform $\mathscr{F}[f]$, shifted-CDF Fourier identity and
    tempered-distribution CDF Fourier identity with `TemperedDistribution.delta` (`Eq. 5.3`), both
    real-part Lebesgue and complex Cauchy principal value Gil-Pelaez CDF inversion formulas,
    two-sided Kolmogorov--Smirnov statistic (`ksStatistic`, `gtsKsStatistic`), grid error bound and
    exact sample-resolving grid evaluation (`ksGridApprox`), null law (`ksNullLaw`), $p$-value
    (`ksPValue`), and Massey/Kolmogorov exact finite-sample distribution-freeness on
    `TauCeti.Probability.uniformMeasure 0 1` under $H_0$.
- **Empirical data & numerical output boundary**: External Yahoo Finance / CoinMarketCap price time
  series, floating-point Newton--Raphson iteration traces (Appendices A--B, Tables 5--7), empirical
  summary and goodness-of-fit numbers (Tables 1--4, Appendices C--E), and data plots (Figures 1--4)
  are empirical numerical outputs rather than mathematical theorems; the fitted parameter vectors
  from Table 2 are instantiated as `GTSParams` values (`sp500Fit`, `spyFit`, `btcFit`) and verified
  against all analytical theorems. Statement discrepancies and boundary conditions in
  `arXiv:2205.00586v2` are documented in `## Formalization Notes`.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2205_00586/LevyMeasure.lean` | `GTSParams`, Table 2 fits, tempering product, total-mass dichotomy, finite variation ($\beta_\pm < 1$), jump moments, and $\beta_\pm = 1$ boundary sharpness |
| `Papers/arxiv_2205_00586/CharacteristicFunction.lean` | Canonical PRM GTS Lévy process and laws, Theorem 2.1, compound Poisson equivalence, continuous Fourier density (`gtsDensity`), and Theorem 2.2 limits |
| `Papers/arxiv_2205_00586/CumulantsAndMoments.lean` | Theorem 2.3 `ProbabilityTheory.cumulant` & `gtsCumulant` formulas, MGF/CGF on $(-\lambda_-, \lambda_+)$, holomorphic characteristic exponent, central moments, skewness, and kurtosis |
| `Papers/arxiv_2205_00586/CumulantsAndCLT.lean` | Corollary 2.4 marginal scaling, Theorem 2.1/2.3/2.5 power series and convergence radius, Theorem 2.5 CLT, Theorem 2.2 weak convergence, symmetry/skewness laws, and Table 3 witnesses |
| `Papers/arxiv_2205_00586/MaximumLikelihoodAndFRFT.lean` | Log-returns (`Eq. 3.1`), general ML score/Hessian optimality and Newton--Raphson (`Eq. 3.2`--`Eq. 3.6`), DFRFT (via `FastFourier.frft`), Bluestein chirp-$z$, and FRFT quadrature convergence |
| `Papers/arxiv_2205_00586/GtsMaximumLikelihood.lean` | 7-parameter GTS ML specialization, `ContDiffAt ℝ 2` parameter regularity on `gtsSmoothDomain`, discharged local MLE optimality, strict density positivity, and GTS FRFT convergence |
| `Papers/arxiv_2205_00586/KolmogorovSmirnov.lean` | GTS CDF (`Eq. 5.1`--`Eq. 5.2`), shifted-CDF Fourier transform (`Eq. 5.3`), Gil-Pelaez inversion (`Eq. 5.4`), KS statistic (`Eq. 5.5`), and grid approximation/exactness (`Eq. 5.6`) |
| `Papers/arxiv_2205_00586/KolmogorovSmirnovNull.lean` | Density Fourier transform $\mathscr{F}[f]$, tempered-distribution Eq. 5.3 with `TemperedDistribution.delta`, principal-value Gil-Pelaez (`Eq. 5.4`), KS null law/$p$-value (`Eq. 5.5`), and `uniformMeasure 0 1` universality |

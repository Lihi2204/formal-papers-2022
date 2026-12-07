# Formalization of *Using Importance Sampling in Estimating Weak Derivative* (`arXiv:2209.13184v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Cheng Jie, Michael C. Fu
- **Title**: *Using Importance Sampling in Estimating Weak Derivative*
- **Source**: `arXiv:2209.13184v3` (<https://arxiv.org/abs/2209.13184>, `stat.ME` / `math.OC`, 2022; revised 2023-03-27)
- **Lean namespace**: `Papers.arxiv_2209_13184`
- **Axioms**: Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`)

## Overview and Scope

This directory formalizes the mathematical definitions, weak-derivative decompositions,
importance-sampling unbiasedness and variance theorems, multidimensional ISWD gradient
estimators, probability-space equivalence results, M/M/1 FCFS queue sensitivity analysis, and
non-vacuity witnesses from Sections 1–3 of `arXiv:2209.13184v3` under standard Lean axioms:

- **Shared Definitions (`Defs.lean`)**: likelihood-ratio weight `isWeight`, sample-mean estimator
  `isEstimator`, sample variance estimator `isSampleVariance`, asymptotic variance
  `isAsymptoticVariance`, weak-derivative decomposition predicate `HasWeakDensityDeriv`, CDF
  integral `cdfOfDensity`, product densities `prodDensity` and `prodDensityExcept`, and classical
  WD / ISWD estimators (`wdCoordEstimator`, `wdSumEstimator`, `wdIidEstimator`,
  `iswdCoordEstimator`, `iswdSumEstimator`, `iswdIidEstimator`).
- **Section 2.1 (Weak Derivative Basics)**: weak derivative decomposition of a parametric density
  $\frac{\partial}{\partial\theta} f(x; \theta) = c(\theta)(f^+(x; \theta) - f^-(x; \theta))$,
  product-measure decomposition over independent coordinates (`prodDensity_eq_mul_prodDensityExcept`),
  differentiation of the cumulative distribution function `cdfOfDensity` (`hasDerivAt_cdfOfDensity`,
  `integral_deriv_Iic_eq_cdfOfDensity_deriv`), product-rule differentiation of expected performance
  measures (`hasDerivAt_integral_prodDensity_coord`), and probability-space expectation identities
  (`integral_wdCoordEstimator_eq`, `hasDerivAt_integral_wdCoordEstimator`,
  `hasDerivAt_integral_wdIidEstimator`, `sum_deriv_eq_integral_wdSumEstimator`).
- **Section 2.2 (Weak Derivative Examples)**: explicit weak derivative decompositions, density
  nonnegativity, unit normalization, `HasWeakDensityDeriv` instances, and likelihood ratios for:
  - Normal distribution $\mathcal{N}(\theta, \sigma^2)$ with respect to the mean $\theta$
    (`hasDerivAt_gaussianPDFReal`, `integral_gaussianPosDensity`, `integral_gaussianNegDensity`,
    `cdf_gaussian_weibull_eq`, `gaussian_likelihoodRatio_pos`, `gaussian_likelihoodRatio_neg`),
  - Gamma distribution $\mathrm{Gamma}(\alpha, \theta)$ with respect to the scale $\theta$
    (`hasDerivAt_gammaPDFReal`, `gamma_likelihoodRatio_pos`, `gamma_likelihoodRatio_neg`),
  - Exponential distribution $\mathrm{Exp}(\theta)$ with respect to the mean $\theta$
    (`hasDerivAt_exponentialPDFReal`, `exp_likelihoodRatio_pos`, `exp_likelihoodRatio_neg`).
- **Section 3.1 (Importance Sampling Basics)**: likelihood-ratio importance-sampling estimator
  `isEstimator`, change-of-measure identities (`isWeight_mul_eq`, `isWeight_sq_mul_eq`),
  centered asymptotic variance formula (`isAsymptoticVariance_eq_centered`, Equation (13)),
  unbiasedness (`integral_isEstimator_eq`, `integral_isEstimator_eq_expectation_nominal`), exact
  i.i.d. sample-mean variance $\sigma_q^2 / n$ (`variance_isEstimator_eq`), sample-variance
  expectation $\frac{n-1}{n}\sigma_q^2$ (`integral_isSampleVariance_eq`), and joint non-vacuity
  witness (`theorem1_nonvacuity_witness`).
- **Section 3.2 (Combining Importance Sampling with Weak Derivative — ISWD)**: single-run ISWD
  coordinate, summed, and i.i.d. estimators, change-of-measure unbiasedness relative to the
  classical WD estimator (`integral_iswdCoordEstimator_eq_wd`,
  `integral_wdCoordEstimator_eq_integral_iswdCoordEstimator`,
  `integral_wdSumEstimator_eq_integral_iswdSumEstimator`,
  `integral_wdIidEstimator_eq_integral_iswdIidEstimator`), parametric derivative identities under
  dominated differentiation (`integral_iswdCoordEstimator_eq_deriv`,
  `integral_iswdIidEstimator_eq_deriv`, `sum_deriv_eq_integral_iswdSumEstimator`), and
  unconditional non-vacuity witnesses (`hasDerivAt_cdfOfDensity_exponential`,
  `coordinatewise_iswd_nonvacuity_witness`, `iid_wd_iswd_nonvacuity_witness`).
- **Section 3.3 (ISWD Estimator in the M/M/1 FCFS Queue)**: $N$-th customer system time
  $T_N(X_1, \dots, X_N, A_1, \dots, A_N)$ built on the canonical Lindley waiting-time recursion
  `ProbabilityTheory.lindleyWait` (`fcfsSystemTime`, `fcfsSystemTime_one`,
  `fcfsSystemTime_succ_succ`), classical WD and single-run exponential ISWD estimators
  (`mm1WdEstimator`, `mm1IswdEstimator`, `mm1ExpIswdEstimator`), unconditional fixed-interarrival
  and random-interarrival unbiasedness (`hasDerivAt_integral_fcfsSystemTime_exp`,
  `hasDerivAt_mm1_random_interarrival`, `hasDerivAt_mm1_exp_interarrival`,
  `hasDerivAt_integral_fcfsSystemTime_exp_wd`, `hasDerivAt_mm1_exp_interarrival_wd`),
  probability-space equivalence between classical WD and ISWD (`mm1_wd_eq_iswd_expectation`,
  `mm1_exp_interarrival_wd_eq_iswd`), closed-form $N = 1, 2$ checks (`mm1_one_customer_iswd_check`,
  `mm1_two_customer_exp_check`), non-vacuity witness (`mm1_wd_iswd_nonvacuity_witness`), and the
  canonical `ProbabilityTheory.IsMM1Queue` bridge (`hasDerivAt_mm1_of_isMM1Queue`,
  `mm1_stationaryPathMeasure_iswd_witness`).

Section 3.3 concludes with a qualitative computation-time comparison (`main.tex`, lines 605–621)
and contains no additional mathematical theorems (`main.tex` has no Section 4).

## Module Map

- [`Papers/arxiv_2209_13184.lean`](Papers/arxiv_2209_13184/): root module re-exporting all ten
  development modules.
- [`Papers/arxiv_2209_13184/Defs.lean`](Papers/arxiv_2209_13184/Defs.lean): shared definitions and `@[simp]` evaluation
  lemmas for importance sampling, weak derivatives, product densities, and WD/ISWD estimators.
- [`Papers/arxiv_2209_13184/ImportanceSampling.lean`](Papers/arxiv_2209_13184/ImportanceSampling.lean): Section 3.1
  importance-sampling weights, sample-mean estimator, centered variance representation
  (Equation (13)), unbiasedness, variance $\sigma_q^2 / n$, sample-variance expectation, and
  joint non-vacuity witness.
- [`Papers/arxiv_2209_13184/Examples.lean`](Papers/arxiv_2209_13184/Examples.lean): Section 2.2 weak derivative
  decompositions and likelihood ratios for the Gaussian, Gamma, and Exponential families, plus
  formal counterexamples (`unnormalizedGaussianFormula_integral_ne_one`) to the Gaussian
  normalizing-constant typo in `main.tex`.
- [`Papers/arxiv_2209_13184/WeakDerivative.lean`](Papers/arxiv_2209_13184/WeakDerivative.lean): Sections 2.1 and 3.2
  weak-derivative instantiations, CDF differentiation, product densities, and Lebesgue-space
  ISWD unbiasedness (Equations (4), (6), (14), (15)).
- [`Papers/arxiv_2209_13184/WeakDerivativeExpectation.lean`](Papers/arxiv_2209_13184/WeakDerivativeExpectation.lean):
  probability-space expectation identities, WD-to-ISWD equivalence, and heterogeneous summed
  gradient sensitivity theorems.
- [`Papers/arxiv_2209_13184/WeakDerivativeWitnesses.lean`](Papers/arxiv_2209_13184/WeakDerivativeWitnesses.lean):
  unconditional non-degenerate joint-hypothesis witnesses for CDF weak derivatives,
  coordinatewise ISWD, and i.i.d. WD/ISWD estimators.
- [`Papers/arxiv_2209_13184/MM1Queue.lean`](Papers/arxiv_2209_13184/MM1Queue.lean): Section 3.3 FCFS system-time
  construction $T_N(X, A)$ via Lindley's recursion, nonnegativity and workload bounds, WD and
  exponential ISWD estimators (Equations (16)–(17)), and truncated exponential moment kernels.
- [`Papers/arxiv_2209_13184/MM1QueueUnbiasedness.lean`](Papers/arxiv_2209_13184/MM1QueueUnbiasedness.lean): Section 3.3
  fixed-interarrival ISWD unbiasedness (`hasDerivAt_integral_fcfsSystemTime_exp`) and closed-form
  $N = 1$ verification (`mm1_one_customer_iswd_check`).
- [`Papers/arxiv_2209_13184/MM1QueueFullModel.lean`](Papers/arxiv_2209_13184/MM1QueueFullModel.lean): Section 3.3 joint
  measurability, uniform moment bounds, random-interarrival and exponential-interarrival M/M/1
  unbiasedness, and probability-space classical WD vs. ISWD equivalence.
- [`Papers/arxiv_2209_13184/MM1QueueWitnesses.lean`](Papers/arxiv_2209_13184/MM1QueueWitnesses.lean): closed-form $N = 2$
  M/M/1 check (`mm1_two_customer_exp_check`), unconditional M/M/1 joint-hypothesis witness
  (`mm1_wd_iswd_nonvacuity_witness`), and canonical `ProbabilityTheory.IsMM1Queue` bridge
  (`hasDerivAt_mm1_of_isMM1Queue`, `mm1_stationaryPathMeasure_iswd_witness`).

## Formalization Notes

The following notational slips in the compiled text of `arXiv:2209.13184v3`
(`main.tex`) are handled collegially and rigorously as follows:

1. **Gaussian Density Normalizing Factor (`main.tex:298-304`, Section 2.2)**:
   The displayed normal density $\phi_{\theta,\sigma}(x) = \frac{1}{\sqrt{2\pi}\sigma^2}
   e^{-(x-\theta)^2/(2\sigma^2)}$ has $\sigma^2$ instead of $\sigma$ in the denominator, so its
   integral is $\sigma^{-1} \ne 1$ whenever $\sigma > 0$ and $\sigma \ne 1$ (proved under standard
   Lean axioms in `Papers.arxiv_2209_13184.unnormalizedGaussianFormula_integral` and
   `Papers.arxiv_2209_13184.unnormalizedGaussianFormula_integral_ne_one`). The formalization
   uses the canonical normal density
   `ProbabilityTheory.gaussianPDFReal θ ⟨σ ^ 2, sq_nonneg σ⟩ x` (denominator $\sqrt{2\pi}\sigma$),
   with scale-parameterized Weibull decomposition $\mathrm{Wei}(2, \sqrt{2}\sigma)$ matching the
   source's rate-parameterized $\mathrm{Wei}(2, 1/(2\sigma^2))$ (`cdf_gaussian_weibull_eq`).
2. **Importance Sampling Variance Subscript (`main.tex:395`, Section 3.1, Theorem 1)**:
   Theorem 1 writes $\mathrm{Var}_q(\hat{\mu}_q) = \sigma_p^2 / n$ immediately before defining
   $\sigma_q^2$ in Equation (13) (`main.tex:396-401`), a subscript slip for $\sigma_q^2 / n$
   (contrast proved under standard Lean axioms in
   `Papers.arxiv_2209_13184.variance_isEstimator_ne_nominal_variance`). The formalization proves
   `variance_isEstimator_eq` with the exact asymptotic variance `isAsymptoticVariance ν Y p q μ / n`.
3. **Leave-One-Out Product Density & Index Notational Slips (`main.tex:107-113, 155, 160, 227, 232-239, 498-521, 602`)**:
   Equations (4) and (6) write $f_{-1}(x_1, \dots, x_N)$ while defining it as the joint density of
   all variables except $X_i$; we formalize this as `prodDensityExcept f i x` indexed by
   `i : Fin N`. Likewise, Equation (3) omits $\partial/\partial\theta_i$ inside the integral,
   Equation (7) writes a single partial derivative on the left with $\sum_{i=1}^n$ on the right,
   Equation (15) retains coordinate subscripts $f_i^\pm/f_i$ in the i.i.d. display, and the
   unnumbered M/M/1 ISWD display (`main.tex:602`) omits outer parentheses around the summand; both
   the single-coordinate partial derivatives (`hasDerivAt_integral_wdCoordEstimator`,
   `integral_iswdCoordEstimator_eq_deriv`) and the summed/i.i.d. forms (`sum_deriv_eq_integral_wdSumEstimator`,
   `sum_deriv_eq_integral_iswdSumEstimator`, `hasDerivAt_integral_wdIidEstimator`,
   `integral_iswdIidEstimator_eq_deriv`, `mm1ExpIswdEstimator`) are formalized cleanly.

## Source & Attribution

- **Title**: *Using Importance Sampling in Estimating Weak Derivative* (listed on arXiv metadata as
  *"Using Importance Samping in Estimating Weak Derivative"*)
- **Authors / Creators**: Cheng Jie, Michael C. Fu (printed in `main.tex` as *"Micheal C.Fu"*)
- **Source**: `arXiv:2209.13184v3` (<https://arxiv.org/abs/2209.13184>)
- **Copyright / Dedication**: Public domain dedication under CC0 1.0
  (`SOURCE_LICENSE.txt`).
- **License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication
  (<https://creativecommons.org/publicdomain/zero/1.0/>; legal code:
  <https://creativecommons.org/publicdomain/zero/1.0/legalcode>).
- **Warranties**: Provided without warranties of any kind; see CC0 1.0 legal code Section 4
  (<https://creativecommons.org/publicdomain/zero/1.0/legalcode>).
- **Adaptation / Modification Notice**: This work is an AI-generated Lean 4 formalization and
  accompanying mathematical documentation adapted from the original preprint.
- **Non-Endorsement Notice**: No endorsement of this formalization by the original authors is
  implied.

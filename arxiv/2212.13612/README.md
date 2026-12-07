# Conjugate Bayesian Analysis of Compound-Symmetric Gaussian Models (`arXiv:2212.13612v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zachary M. Pisano, *"Conjugate Bayesian analysis of compound-symmetric Gaussian models"* (`arXiv:2212.13612v2`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical inaccuracies and minor typographical discrepancies identified in the compiled source of Zachary M. Pisano, *"Conjugate Bayesian analysis of compound-symmetric Gaussian models"* (`arXiv:2212.13612v2`, `main.tex`) during formalization in Lean 4, together with the corrected formulations formalized in `Papers/arxiv_2212_13612/` and explicit machine-checked counterexamples in [`Papers/arxiv_2212_13612/Errata.lean`](Papers/arxiv_2212_13612/Errata.lean).

---

### 1. Transposed Shape Updates in Theorem 2.1

- **Location**: Section 2.1 (Theorem 2.1, `main.tex` lines 231–232).
- **Published statement**: For independent $Y_1 \sim \Gamma(\alpha_1, \lambda_1)$ and $Y_2 \sim \Gamma(\alpha_2, \lambda_2)$ mapped to $\boldsymbol\eta = \mathbf{C}_d \boldsymbol Y = (Y_1 + Y_2, Y_1 - \frac{Y_2}{d - 1})^\top$, the theorem states the posterior shape updates
  $$\alpha_1 \mapsto \alpha_1 + \frac{n(d - 1)}{2}, \qquad \alpha_2 \mapsto \alpha_2 + \frac{n}{2}.$$
- **Note**: Under $\mathbf{C}_d$, $Y_1 = \frac{1}{d}(\eta_1 + (d - 1)\eta_2)$ carries exponent $\alpha_1 - 1$ on $\eta_1 + (d - 1)\eta_2$, while $Y_2 = \frac{d - 1}{d}(\eta_1 - \eta_2)$ carries exponent $\alpha_2 - 1$ on $\eta_1 - \eta_2$ (as shown in the paper's own proof, `main.tex` lines 714 and 719). Multiplying by the Gaussian likelihood $(\eta_1 - \eta_2)^{n(d-1)/2}(\eta_1 + (d-1)\eta_2)^{n/2}$ therefore increments $\alpha_1$ by $\frac{n}{2}$ and $\alpha_2$ by $\frac{n(d-1)}{2}$:
  $$\alpha_1 \mapsto \alpha_1 + \frac{n}{2}, \qquad \alpha_2 \mapsto \alpha_2 + \frac{n(d - 1)}{2}.$$
- **Counterexample and formalization**: `erratum1_thm_cs_prec_prior_counterexample` in [`Errata.lean`](Papers/arxiv_2212_13612/Errata.lean) verifies the discrepancy at $d = 3$, $n = 2$, $(\alpha_1, \alpha_2) = (1, 1)$, and $(\eta_1, \eta_2) = (3, 1) \in \mathcal{C}_3$. The amended theorem is formalized in `thm_cs_prec_prior` in [`KnownMeanPriors.lean`](Papers/arxiv_2212_13612/KnownMeanPriors.lean).

---

### 2. Transposed $C\Gamma$ Parameters and MGF Interval in Theorem C.2

- **Location**: Appendix C.4 (Theorem C.2, `main.tex` lines 1045, 1058, and 1070).
- **Published statements**:
  1. Line 1045 (and line 1058) writes $\eta_1 \sim C\Gamma\big(\frac{m(d-1)+2}{2}, \frac{m+2}{2}, \beta_1 - \frac{\beta_2}{d-1}, -\frac{d\beta_2}{d-1}\big)$, transposing the second and third parameters $(\beta, \lambda)$ of $C\Gamma(\alpha, \beta, \lambda, \delta)$ as defined in Appendix C.3 (`main.tex` line 975 and lines 1020–1023).
  2. Line 1070 asserts that $-\beta_1 < \beta_2 - t < (d - 1)\beta_1$ is equivalent to $t \in (\beta_2 - (d - 1)\beta_1, \beta_2 - \beta_1)$ and claims this interval contains $0$.
- **Note**:
  1. In $C\Gamma(\alpha, \beta, \lambda, \delta)$, the rate parameter is $\beta = \beta_1 - \frac{\beta_2}{d - 1}$ and the second shape parameter is $\lambda = \frac{m + 2}{2}$ (matching `main.tex` lines 1020–1023). Swapping $(\beta, \lambda)$ can even violate the $C\Gamma$ domain requirement $\delta < \beta$.
  2. Solving $-\beta_1 < \beta_2 - t < (d - 1)\beta_1$ for $t$ gives
     $$t \in \big(\beta_2 - (d - 1)\beta_1,\, \beta_1 + \beta_2\big),$$
     whose upper endpoint is $\beta_1 + \beta_2$ rather than $\beta_2 - \beta_1$.
- **Counterexample and formalization**: `erratum2_thm_distribution_cgamma_args_counterexample` (at $d = 3, m = 2, \beta_1 = 3, \beta_2 = -2$) and `erratum2_thm_distribution_mgf_interval_counterexample` (at $d = 3, \beta_1 = 2, \beta_2 = 0$) in [`Errata.lean`](Papers/arxiv_2212_13612/Errata.lean) verify both discrepancies. The repaired factorization and MGF identity are formalized in [`MarginalConditional.lean`](Papers/arxiv_2212_13612/MarginalConditional.lean).

---

### 3. Conditional Covariance $\boldsymbol\Sigma_j^*$ and E-Step Second Moments in Section 5 and Appendix D

- **Location**: Section 5 (`main.tex` line 549) and Appendix D (conditional distribution equation and EM derivation, `main.tex` lines 1123, 1129, 1139, and 1140).
- **Published statements**: For $(\mathbf{X}_{\cdot j}, \mathbf{Y}_{\cdot j}) \sim \mathcal{N}_{d_{\max}}(\mu \mathbf{1}_{d_{\max}}, (\sigma_1^* - \sigma_2^*)\mathbf{I}_{d_{\max}} + \sigma_2^* \mathbf{1}_{d_{\max}}\mathbf{1}_{d_{\max}}^\top)$, the conditional covariance $\boldsymbol\Sigma_j^* = \mathrm{Cov}(\mathbf{Y}_{\cdot j} \mid \mathbf{X}_{\cdot j} = \mathbf{x}_{\cdot j})$ is written as:
  - Line 549: $(\sigma_1 - \sigma_2)\mathbf{I}_{d_{\max}-d_j} + \sigma_2\frac{\sigma_1^2 - 2\sigma_1\sigma_2 - \sigma_2^2(d_j - 1)}{(\sigma_1 - \sigma_2)(\sigma_1 + (d_j - 1)\sigma_2)}\mathbf{1}_{d_{\max}-d_j}\mathbf{1}_{d_{\max}-d_j}^\top$;
  - Line 1129: $(\sigma_1^* - \sigma_2^*)\mathbf{I}_{d_{\max}-d_j} + \frac{\sigma_2^*}{\sigma_1^* + (d_j - 1)\sigma_2^*}\mathbf{1}_{d_{\max}-d_j}\mathbf{1}_{d_{\max}-d_j}^\top$;
  - Lines 1139–1140: $(Y_j^2)^* = \frac{(\sigma_1^* - \sigma_2^*)^2 + (d_j \sigma_1^* + 1)\sigma_2^*}{\sigma_1^* + (d_j - 1)\sigma_2^*} + (\mu_j^*)^2$ and $(Y_j Y_j')^* = \frac{\sigma_2^*}{\sigma_1^* + (d_j - 1)\sigma_2^*} + (\mu_j^*)^2$.
- **Note**: Applying the Schur complement $\boldsymbol\Sigma_{YY} - \boldsymbol\Sigma_{YX}\boldsymbol\Sigma_{XX}^{-1}\boldsymbol\Sigma_{XY}$ with $\mathbf{1}_{d_j}^\top \boldsymbol\Sigma_{XX}^{-1} \mathbf{1}_{d_j} = \frac{d_j}{\sigma_1^* + (d_j - 1)\sigma_2^*}$ gives
  $$\boldsymbol\Sigma_j^* = (\sigma_1^* - \sigma_2^*)\mathbf{I}_{d_{\max}-d_j} + \frac{\sigma_2^*(\sigma_1^* - \sigma_2^*)}{\sigma_1^* + (d_j - 1)\sigma_2^*}\mathbf{1}_{d_{\max}-d_j}\mathbf{1}_{d_{\max}-d_j}^\top,$$
  so the diagonal variance is $(\sigma_1^* - \sigma_2^*) + \frac{\sigma_2^*(\sigma_1^* - \sigma_2^*)}{\sigma_1^* + (d_j - 1)\sigma_2^*} = \frac{(\sigma_1^* - \sigma_2^*)(\sigma_1^* + d_j\sigma_2^*)}{\sigma_1^* + (d_j - 1)\sigma_2^*}$ and the off-diagonal covariance is $\frac{\sigma_2^*(\sigma_1^* - \sigma_2^*)}{\sigma_1^* + (d_j - 1)\sigma_2^*}$.
- **Counterexample and formalization**: `erratum3_cond_cov_sec5_counterexample`, `erratum3_cond_cov_appD_counterexample`, and `erratum3_estep_second_moment_counterexample` in [`Errata.lean`](Papers/arxiv_2212_13612/Errata.lean) verify all three formulas against the exact Schur complement. The repaired conditional Gaussian law and E-step moments are formalized in [`RandomInterceptEM.lean`](Papers/arxiv_2212_13612/RandomInterceptEM.lean).

---

### 4. $J - 1$ Denominators in Appendix D M-Step MLEs

- **Location**: Appendix D (`main.tex` lines 1146–1147).
- **Published statement**:
  $$\hat\sigma_1 = \frac{\mathrm{tr}(\mathbf{T}_{\boldsymbol\sigma}^*) - J d_{\max} \hat\mu^2}{d_{\max}(J - 1)}, \qquad \hat\sigma_2 = \frac{\mathbf{1}_{d_{\max}}^\top \mathbf{T}_{\boldsymbol\sigma}^* \mathbf{1}_{d_{\max}} - \mathrm{tr}(\mathbf{T}_{\boldsymbol\sigma}^*) - d_{\max}(d_{\max} - 1) J \hat\mu^2}{d_{\max}(d_{\max} - 1)(J - 1)}.$$
- **Note**: Maximizing the complete-data Gaussian expected log-likelihood over $J$ groups of size $d_{\max}$ divides by $J$ rather than $J - 1$ (which is the unbiased sample-covariance denominator rather than the MLE).
- **Counterexample and formalization**: `erratum4_mstep_denominator_counterexample` in [`Errata.lean`](Papers/arxiv_2212_13612/Errata.lean) verifies the discrepancy at $J = 2$, $d_{\max} = 2$. The repaired M-step MLEs and stationary-point equations are formalized in [`RandomInterceptEM.lean`](Papers/arxiv_2212_13612/RandomInterceptEM.lean).

---

### 5. Inverse-Gamma-to-Gamma Scaling in the Appendix A Proof of Theorem 4.2

- **Location**: Appendix A (Proofs of Theorems, proof of Theorem 4.2, `main.tex` lines 785–790).
- **Published statement**: The proof defines $Y_1 = 2d^2 Z_1^{-1}$, $Y_2 = \frac{2d^2}{(d-1)^2} Z_2^{-1}$ and sets $\beta_1 = \frac{(2d^3 - (d-1))\lambda_1 + (d-1)^3\lambda_2}{2d^3}$, $\beta_2 = \frac{(d-1)\lambda_1 - (d-1)^3\lambda_2}{2d^3}$ to reduce Theorem 4.2 to Theorem 4.1.
- **Note**: Note that the statement of Theorem 4.2 (`main.tex` lines 462–483) is mathematically sound. However, under $\boldsymbol\sigma = \mathbf{C}_d \boldsymbol Z$, $\boldsymbol\eta = \mathbf{C}_d \boldsymbol Y$, and $\boldsymbol{\mathcal{H}} = \frac{1}{2}\boldsymbol\Sigma^{-1}$, the exact relation is $Y_1 = \frac{1}{2d^2} Z_1^{-1}$ and $Y_2 = \frac{(d - 1)^2}{2d^2} Z_2^{-1}$, which induces $Y_1 \sim \Gamma(\alpha_1, 2d^2\lambda_1)$ and $Y_2 \sim \Gamma(\alpha_2, \frac{2d^2}{(d-1)^2}\lambda_2)$, i.e., $\beta_1 = 2d\lambda_1 + \frac{2d}{d-1}\lambda_2$ and $\beta_2 = 2d(d-1)\lambda_1 - \frac{2d}{d-1}\lambda_2$.
- **Counterexample and formalization**: `erratum5_unknown_mean_var_reduction_counterexample` in [`Errata.lean`](Papers/arxiv_2212_13612/Errata.lean) verifies the discrepancy at $d = 2$, $(Z_1, Z_2) = (1, 1)$, $(\lambda_1, \lambda_2) = (1, 1)$. The repaired bijection and pointwise kernel theorem are formalized in `prec_cov_unknown_mean_bijection` and `thm_var_prior_unknown_mean_kernel` in [`UnknownMean.lean`](Papers/arxiv_2212_13612/UnknownMean.lean), with the corresponding measure-level `withDensity` posterior conjugacy theorem `thm_var_prior_unknown_mean` in [`UnknownMeanPriors.lean`](Papers/arxiv_2212_13612/UnknownMeanPriors.lean).

---

### 6. Subscript Typo in Theorem 4.1 ($m_\nu$ vs. $m_\mu$)

- **Location**: Section 4 (Theorem 4.1, `main.tex` lines 450 and 452).
- **Published statement**: In the posterior hyperparameter updates of Theorem 4.1, the prior mean precision weight $m_\mu$ is printed as $m_\nu$ in two places (`main.tex` lines 450 and 452).
- **Note**: No parameter $m_\nu$ is defined in the source paper; the intended parameter is the prior mean precision weight $m_\mu$ introduced in the statement of Theorem 4.1. In addition, the formalization makes the implicit sample-size assumption $n \ge 1$ explicit so that the sample mean $\bar{\mathbf{x}} = \frac{1}{n}\sum_{i=1}^n \mathbf{x}_i$ is well-defined.
- **Formalization**: Formalized with $m_\mu$ in `thm_prec_prior_unknown_mean_kernel` ([`UnknownMean.lean`](Papers/arxiv_2212_13612/UnknownMean.lean)) and at the measure level in `thm_prec_prior_unknown_mean` ([`UnknownMeanPriors.lean`](Papers/arxiv_2212_13612/UnknownMeanPriors.lean)).

## Source & Attribution

- **Title**: *Conjugate Bayesian analysis of compound-symmetric Gaussian models*
- **Author(s)**: Zachary M. Pisano
- **Copyright**: Copyright © 2022 Zachary M. Pisano (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.13612 (`arXiv:2212.13612v2`); arXiv stat.ME (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Coverage

This formalization covers all analytical definitions, matrix preliminaries, conjugate prior theorems, exponential-family submodel reductions, marginal/conditional decompositions, unknown-mean hierarchical priors, and random-intercept EM algorithm derivations in `main.tex` (`arXiv:2212.13612v2`, the latest and only version in `.source/arxiv_metadata.json`, metadata updated `2023-03-16`), proved unconditionally under standard Lean axioms:

- **Section 1 & Section 2 (Theorems 2.1 and 2.2)**: The $d$-dimensional compound-symmetric positive-definite cone $\mathcal{C}_d$, the linear isomorphism $\mathbf{C}_d : \mathbb{R}_{>0}^2 \to \mathcal{C}_d$, known-mean Gaussian likelihood factorizations, and conjugate prior updates for independent Gamma variables (precision) and independent inverse-Gamma variables (variance-covariance).
- **Section 3.1 & Section 3.2**: Canonical $k$-rank exponential families, linearly nested rank-$\ell$ submodels, half-vectorization of symmetric $d \times d$ matrices, Wishart prior projection onto $\mathcal{C}_d$, and the closed-form normalizing constant $Z_d(m, \beta_1, \beta_2)$.
- **Section 3.3 & Appendix C (Lemma C.1 and Theorem C.2)**: Kummer's confluent hypergeometric transformation, Gauss's unit-parameter hypergeometric identity, shifted/scaled Kummer-Beta densities, marginal convolved-Gamma and conditional Kummer-Beta disintegration of the half-precision prior, and distributional equivalence with $\mathbf{C}_d \boldsymbol{Y}$.
- **Section 4 & Appendix A (Theorems 4.1 and 4.2)**: Unknown-mean Gaussian sufficient-statistic decompositions, pointwise conjugate normal-compound-symmetric prior kernel identities (`UnknownMean.lean`), and measure-level `withDensity` posterior conjugacy (`UnknownMeanPriors.lean`) for both precision and variance-covariance parameterizations.
- **Section 5 & Appendix D**: Random-intercept model parameterization, correlation positivity hypothesis test $H_0 : \sigma_\mu \le 0$ vs. $H_a : \sigma_\mu > 0$, positive-definiteness of the marginal block-diagonal covariance for all group sizes $1 \le d_j \le d_{\max}$ (including singleton groups $d_j = 1$), complete-data Gaussian augmentation to equal group size $d_{\max}$, conditional Gaussian distribution $\mathbf{Y}_{\cdot j} \mid \mathbf{X}_{\cdot j}$, E-step conditional sufficient statistics, and M-step maximum likelihood estimators.
- **Appendix B (Lemmas B.1–B.5)**: Equivalence between $\mathcal{C}_d$ and the open rectangle $\mathcal{R}_d$, positive-definite trace inequality (Lemma B.1), Frobenius-optimal compound-symmetric projection (Lemma B.2), trace-product invariance (Lemma B.3), determinant formula (Lemma B.4), and Sherman–Morrison inverse formula (Lemma B.5).

Regarding arXiv abstract metadata mentioning maximum a posteriori (MAP) estimation and the Rougier–Priebe (2019) flexibility penalty: `.source/main.tex` (`arXiv:2212.13612v2`) contains no Rougier–Priebe (2019) flexibility penalty (the `Rougier-2019` entry in `main.bib` is uncited in `main.tex`), and the Section 5 remark referring to "MAP estimates" (`main.tex` line 559) refers to the Appendix D EM algorithm, which explicitly assumes no prior (`main.tex` line 1102) and derives the Gaussian MLE updates formalized in [`RandomInterceptEM.lean`](Papers/arxiv_2212_13612/RandomInterceptEM.lean). Numerical Monte Carlo simulation outputs and empirical dataset plots in Section 5.1 (`Tables 1–2`, `Figures 2–5`) are illustrative computational examples rather than formal mathematical claims and are outside the theorem scope.

## Module Map

### Supporting Reusable Library Modules (`PaperLib/`)

- `PaperLib.Analysis.Matrix.CompoundSymmetric`: $d \times d$ compound-symmetric matrices, eigenvalues, determinant, inverse, positive-definiteness criterion, trace bounds, and Frobenius projection onto the compound-symmetric subspace.
- `PaperLib.Probability.Distributions.KummerBeta`: Kummer-Beta and shifted/scaled Kummer-Beta densities, normalizing constants, and pushforward laws.
- `PaperLib.Probability.Distributions.ConvolvedGamma`: Convolved-Gamma densities, normalizing constants, moment generating functions, and convolution of two independent Gamma distributions.

### Paper Formalization Modules (`Papers/arxiv_2212_13612/`)

- [`Papers/arxiv_2212_13612/Defs.lean`](Papers/arxiv_2212_13612/Defs.lean): Core definitions of $\mathcal{C}_d$, $\mathcal{R}_d$, $\mathbf{C}_d$, compound-symmetric matrices, likelihoods, normalizing constant $Z_d$, and prior measures.
- [`Papers/arxiv_2212_13612/MatrixPrelims.lean`](Papers/arxiv_2212_13612/MatrixPrelims.lean): Appendix B matrix lemmas (Lemmas B.1–B.5) and cone/rectangle/precision-covariance bijections.
- [`Papers/arxiv_2212_13612/ConjugatePriors.lean`](Papers/arxiv_2212_13612/ConjugatePriors.lean): Known-mean compound-symmetric Gaussian likelihood factorizations and precision–covariance likelihood equivalence.
- [`Papers/arxiv_2212_13612/ExponentialFamily.lean`](Papers/arxiv_2212_13612/ExponentialFamily.lean): Canonical exponential families, linearly nested submodels, and Wishart-to-compound-symmetric projection.
- [`Papers/arxiv_2212_13612/KnownMeanPriors.lean`](Papers/arxiv_2212_13612/KnownMeanPriors.lean): Known-mean conjugate prior density and measure theorems (Theorem 2.1 repaired and Theorem 2.2) in both $(\alpha_1, \alpha_2, \lambda_1, \lambda_2)$ and $(m, \beta_1, \beta_2)$ parameterizations.
- [`Papers/arxiv_2212_13612/MarginalConditional.lean`](Papers/arxiv_2212_13612/MarginalConditional.lean): Hypergeometric identities, affine Kummer-Beta density (Lemma C.1), marginal-conditional factorization, and Theorem C.2 (repaired).
- [`Papers/arxiv_2212_13612/UnknownMean.lean`](Papers/arxiv_2212_13612/UnknownMean.lean): Unknown-mean conjugate prior pointwise kernel theorems (Theorems 4.1 and 4.2).
- [`Papers/arxiv_2212_13612/UnknownMeanPriors.lean`](Papers/arxiv_2212_13612/UnknownMeanPriors.lean): Unknown-mean hierarchical prior measures and measure-level `withDensity` posterior conjugacy theorems (Theorems 4.1 and 4.2).
- [`Papers/arxiv_2212_13612/RandomInterceptEM.lean`](Papers/arxiv_2212_13612/RandomInterceptEM.lean): Random-intercept hypothesis test, marginal covariance positive-definiteness (`1 ≤ d j`), complete-data augmentation, repaired conditional covariance and E-step moments, and repaired M-step MLEs.
- [`Papers/arxiv_2212_13612/Errata.lean`](Papers/arxiv_2212_13612/Errata.lean): Machine-checked counterexamples on genuine carriers for the source discrepancies cataloged in `## Formalization Notes`.

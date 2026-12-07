# On the Kullback–Leibler Divergence between Pairwise Isotropic Gaussian-Markov Random Fields

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alexandre L. M. Levada, *"On the Kullback-Leibler divergence between pairwise isotropic Gaussian-Markov random fields"* (`arXiv:2203.13164v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All results in `ecrc-template.tex` (`arXiv:2203.13164v1`) hold as stated except for the following discrepancies in Section 3.2.

### 1. Missing Precision Matrix Factor $\Sigma^{-1}$ in the Multivariate MPL Estimator (Section 3.2)

- **Source location**: `ecrc-template.tex`, Section 3.2 ("Maximum pseudo-likelihood estimation of the inverse temperature"), lines 457–474, displayed equation for $\hat{\beta}_{\mathrm{MPL}}$.
- **Note**: Starting from the multivariate log pseudo-likelihood objective (with the sample-size multiplicity $n$ restored on the constant normalization terms; see Note 2 below)
  $$\log L(\vec{\theta}; X) = -\frac{nd}{2}\log(2\pi) - \frac{n}{2}\log|\Sigma| - \frac{1}{2}\sum_{i=1}^n \left[\vec{x}_i - \vec{\mu} - \beta \sum_{j \in \eta_i}(\vec{x}_j - \vec{\mu})\right]^T \Sigma^{-1} \left[\vec{x}_i - \vec{\mu} - \beta \sum_{j \in \eta_i}(\vec{x}_j - \vec{\mu})\right],$$
  Section 3.2 states the closed-form maximizer over $\beta \in \mathbb{R}$ as the unweighted Euclidean inner-product ratio
  $$\hat{\beta}_{\mathrm{MPL}}^{\mathrm{Eucl}} = \frac{\sum_{i=1}^n \sum_{j \in \eta_i} (\vec{x}_i - \vec{\mu})^T (\vec{x}_j - \vec{\mu})}{\sum_{i=1}^n \sum_{j \in \eta_i} \sum_{k \in \eta_i} (\vec{x}_j - \vec{\mu})^T (\vec{x}_k - \vec{\mu})}.$$
  Because the objective weights residuals by the precision matrix $\Sigma^{-1}$, differentiating with respect to $\beta$ retains $\Sigma^{-1}$ in both numerator and denominator. For a general positive-definite covariance matrix $\Sigma \succ 0$ that is not a scalar multiple of the identity matrix $I_d$, $\hat{\beta}_{\mathrm{MPL}}^{\mathrm{Eucl}}$ neither annihilates $\frac{\partial}{\partial \beta}\log L(\vec{\theta}; X)$ nor maximizes $\log L(\vec{\theta}; X)$. (In addition, line 464 repeats the quadratic form rather than the first-order stationarity equation $\sum_{i=1}^n [\sum_{j \in \eta_i}(\vec{x}_j - \vec{\mu})]^T \Sigma^{-1} [\vec{x}_i - \vec{\mu} - \beta \sum_{j \in \eta_i}(\vec{x}_j - \vec{\mu})] = 0$, and the denominator of the displayed $\hat{\beta}_{\mathrm{MPL}}$ formula writes $\sum_{j \in \eta_i}\sum_{j \in \eta_i}$ with repeated index $j$ instead of $\sum_{j \in \eta_i}\sum_{k \in \eta_i}$.)
- **Counterexample (`erratum_multivariateBetaMPLEuclidean_counterexample` in `PseudoLikelihood.lean`)**: Take $d = 2$, $n = 1$, site $0$ with single neighbor $\eta_0 = \{1\}$, zero mean $\vec{\mu} = (0, 0)^T$, positive-definite covariance $\Sigma = \mathrm{diag}(1, 4)$ (so $\Sigma^{-1} = \mathrm{diag}(1, 1/4)$), and observations $\vec{x}_0 = (1, 1)^T$, $\vec{x}_1 = (1, -2)^T$. Then:
  - The unweighted Euclidean ratio (`multivariateBetaMPLEuclidean`) evaluates to $\frac{1 \cdot 1 + 1 \cdot (-2)}{1^2 + (-2)^2} = -\frac{1}{5}$.
  - The true maximizer (`multivariateBetaMPL`) evaluates to $\frac{1 \cdot 1 + \frac{1}{4} \cdot 1 \cdot (-2)}{1^2 + \frac{1}{4}(-2)^2} = \frac{1/2}{2} = \frac{1}{4}$.
  - At $\beta = -1/5$, $\frac{\partial}{\partial \beta}\log L(\vec{\theta}; X) \ne 0$ and $\log L((\vec{\mu}, \Sigma, -1/5); X) < \log L((\vec{\mu}, \Sigma, 1/4); X)$.
- **Adjusted formulation (`deriv_multivariatePseudoLogLik_eq_zero_iff`, `multivariatePseudoLogLik_le_multivariateBetaMPL`, and `multivariateBetaMPL_smul_one_eq_euclidean` in `PseudoLikelihood.lean`)**: For any symmetric positive-definite covariance matrix $\Sigma \succ 0$ with nonzero denominator, the unique stationary point and global maximizer of $\beta \mapsto \log L((\vec{\mu}, \Sigma, \beta); X)$ is the $\Sigma^{-1}$-weighted ratio
  $$\hat{\beta}_{\mathrm{MPL}}(\Sigma) = \frac{\sum_{i=1}^n \sum_{j \in \eta_i} (\vec{x}_i - \vec{\mu})^T \Sigma^{-1} (\vec{x}_j - \vec{\mu})}{\sum_{i=1}^n \sum_{j \in \eta_i} \sum_{k \in \eta_i} (\vec{x}_j - \vec{\mu})^T \Sigma^{-1} (\vec{x}_k - \vec{\mu})},$$
  which reduces to the unweighted Euclidean formula whenever $\Sigma = c I_d$ ($c \ne 0$), and vanishes at $\vec{\mu} = 0$ when each $\vec{x}_i$ is $\Sigma^{-1}$-orthogonal to its neighbors $\vec{x}_j$ ($j \in \eta_i$).

### 2. Missing Sample-Size Multiplicity $n$ on Normalization Constants in the Multivariate Log Pseudo-Likelihood (Section 3.2)

- **Source location**: `ecrc-template.tex`, Section 3.2, line 458 (displayed equation for $\log L(\vec{\theta}; X)$).
- **Note**: Summing $\log p(\vec{x}_i \mid \eta_i, \vec{\theta})$ over $i = 1, \dots, n$ yields the Gaussian normalization constants $-\frac{nd}{2}\log(2\pi) - \frac{n}{2}\log|\Sigma|$ (matching the factor $n$ in the univariate log pseudo-likelihood $-\frac{n}{2}\log(2\pi\sigma^2) - \cdots$ of Section 2.2), whereas `ecrc-template.tex` line 458 omits the sample-size multiplicity $n$ and writes $-\frac{d}{2}\log(2\pi) - \frac{1}{2}\log|\Sigma|$. Because these normalization constants do not depend on $\beta$, omitting $n$ does not change $\frac{\partial}{\partial \beta}\log L(\vec{\theta}; X)$ or the maximizer $\hat{\beta}_{\mathrm{MPL}}$.
- **Formalization choice**: `multivariatePseudoLogLik` in `Defs.lean` inserts the exact sample-size multiplicity $n$ on both normalization constants (`-((n : ℝ) * (Fintype.card ι : ℝ) / 2) * Real.log (2 * Real.pi) - ((n : ℝ) / 2) * Real.log S.det - ...`).

## Source & Attribution

- **Title**: *On the Kullback-Leibler divergence between pairwise isotropic Gaussian-Markov random fields*
- **Author(s)**: Alexandre L. M. Levada
- **Copyright**: Copyright © 2022 Alexandre L. M. Levada (template copyright line `\CopyrightLine{2011}{Published by Elsevier Ltd.}` retained in source TeX)
- **Source**: https://arxiv.org/abs/2203.13164 (`arXiv:2203.13164v1`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

The preprint derives closed-form expressions for the asymmetric and symmetrized Kullback–Leibler (KL) divergences between univariate and multivariate pairwise isotropic Gaussian-Markov random fields (GMRFs) using local conditional Gaussian densities, as well as closed-form maximum pseudo-likelihood (MPL) estimators for the inverse temperature parameter $\beta$.

All mathematical definitions, intermediate second-moment and trace expansions, closed-form KL and symmetrized KL formulas, zero-temperature ($\beta = 0$) Gaussian specializations, covariance-patch decompositions ($\vec{\rho}$ and $\Sigma^-$ on a $3 \times 3$ second-order neighborhood with $\Delta = 8$), and maximum pseudo-likelihood optimality theorems from Sections 2 and 3 of `arXiv:2203.13164v1` are formalized under standard Lean axioms:

- **Section 2.1 (`UnivariateKL.lean`)**: Pointwise log-likelihood ratio decomposition for univariate local conditional densities, second-moment expansions of both quadratic forms, closed-form univariate KL divergence $D_{\mathrm{KL}}(p, q)$ and symmetrized KL divergence $D_{\mathrm{KL}}^{\mathrm{sym}}(p, q)$, reduction to univariate Gaussian KL divergence at $\beta_1 = \beta_2 = 0$, nonnegativity under innovation-variance and stationary coupled GMRF hypotheses (`univariateGMRFKLDiv_nonneg_of_innovation_var`, `univariateGMRFKLDiv_nonneg_of_stationary`, and `integral_univariateLocalLogRatio_nonneg_of_stationary`), and entry-sum KL formulas via the patch covariance decomposition of $\Sigma_p$ into $\vec{\rho}$ and $\Sigma_p^-$ (Figure 2, $\Delta = 8$).
- **Section 2.2 (`PseudoLikelihood.lean`)**: Differentiation of the univariate log pseudo-likelihood $\log L(\vec{\theta}; \mathbf{X})$, stationary-point characterization and global maximization at the closed-form estimator $\hat{\beta}_{\mathrm{MPL}}$, and equivalence with the patch sample-covariance ratio $\|\hat{\vec{\rho}}\|_+ / \|\hat{\Sigma}_p^-\|_+$.
- **Section 3.1 (`MultivariateKL.lean`)**: Pointwise multivariate local conditional log-likelihood ratio, trace and Mahalanobis expansions of the three $A$-terms and three $B$-terms, closed-form multivariate KL divergence $D_{\mathrm{KL}}(p, q)$, reverse divergence $D_{\mathrm{KL}}(q, p)$, symmetrized divergence $D_{\mathrm{KL}}^{\mathrm{sym}}(p, q)$, reduction to multivariate Gaussian KL divergence at $\beta_1 = \beta_2 = 0$, and reduction to the univariate case when $d = 1$.
- **Section 3.2 (`PseudoLikelihood.lean`)**: Differentiation and global maximization of the multivariate log pseudo-likelihood with respect to $\beta$, specialization to scalar covariance $\Sigma = c I_d$ recovering the paper's unweighted Euclidean ratio, vanishing criterion under $\Sigma^{-1}$-orthogonality, and an explicit counterexample and precision-weighted repair when $\Sigma$ is non-scalar (see `## Formalization Notes`).

*(Note: Section 1 background remarks and Section 4 qualitative discussion of future image-denoising and manifold-learning applications contain no formal theorem statements.)*

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2203_13164.lean`](Papers/arxiv_2203_13164/) | Top-level export module importing all formalization components. |
| [`Defs.lean`](Papers/arxiv_2203_13164/Defs.lean) | Local conditional Gaussian densities, asymmetric and symmetrized GMRF KL divergences, patch covariance matrix decompositions (`ρ`, `Σ⁻`, `Δ = 8`), and univariate/multivariate MPL estimators. |
| [`UnivariateKL.lean`](Papers/arxiv_2203_13164/UnivariateKL.lean) | Section 2.1 expectation derivations, closed-form univariate KL and symmetrized KL divergences, `β = 0` specialization, nonnegativity results, and patch-covariance entry-sum formulas. |
| [`MultivariateKL.lean`](Papers/arxiv_2203_13164/MultivariateKL.lean) | Section 3.1 trace-covariance expansions (`A₁–A₃`, `B₁–B₃`), closed-form multivariate KL and symmetrized KL divergences, `β = 0` specialization, and `d = 1` reduction. |
| [`PseudoLikelihood.lean`](Papers/arxiv_2203_13164/PseudoLikelihood.lean) | Sections 2.2 and 3.2 log pseudo-likelihood derivatives, critical-point and global optimality of `β̂_MPL`, patch sample-covariance ratio, scalar-covariance reduction, and Section 3.2 formalization note counterexample. |

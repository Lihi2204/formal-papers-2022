# Joint Distribution Properties of Fully Conditional Specification under Normal Inverse-Gamma Priors (`arXiv:2208.12930v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of:

> Mingyang Cai, Stef van Buuren, and Gerko Vink, *Joint distribution properties of Fully Conditional Specification under the normal linear model with normal inverse-gamma priors*, `arXiv:2208.12930v1`, DOI `10.1038/s41598-023-27786-y`, *Scientific Reports*, 2023, 13:644.

All formalized definitions, theorems, and errata counterexamples compile with zero `sorry` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) only.

## Source & Attribution

- **Title**: *Joint distribution properties of Fully Conditional Specification under the normal linear model with normal inverse-gamma priors*
- **Author(s)**: Mingyang Cai, Stef van Buuren, Gerko Vink
- **Copyright**: Copyright © 2022 Mingyang Cai, Stef van Buuren, Gerko Vink (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.12930 (`arXiv:2208.12930v1`); DOI: https://doi.org/10.1038/s41598-023-27786-y; Scientific Reports, 2023, 13:644
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage (Sections 1–4)**:
  - Joint modeling posterior predictive distribution and two-stage variable-wise FCS imputation kernels.
  - Liu et al. (2014) compatibility (`AreCompatibleConditionals`), incompatibility of quadratic normal conditionals (`incompatible_quadraticNormalConditionals`), and compatibility of multivariate normal linear regressions (`compatible_normalLinearConditionals`).
  - Hughes et al. (2014) non-informative margins condition (`HasNonInformativeMargins`), impossibility when both models share the full parameter space under a non-Dirac prior (`not_hasNonInformativeMargins_sameParam`), and finite-sample posterior factorization (`posterior_factorizes_of_hasNonInformativeMargins`).
  - Exact Schur block diagonalization of $\mathrm{NIW}_{q+1}(\mu_0, \tau, m, \Lambda)$ into independent priors on $\theta_j = (\alpha_j, \beta_j, \sigma_j)$ and $\theta_{-j} = (\mu_{-j}, \Sigma_{-j}) \sim \mathrm{NIW}_q(\mu_{0,-j}, \tau, m - 1, \Lambda_{-j})$, proving `hasNonInformativeMargins_normalInverseWishart`.
  - Repaired closed-form conditional normal and marginal Student-$t$ priors for $(\alpha_j, \beta_j, \sigma_j)$, large-$m$ weak Gaussian convergence (`tendsto_beta_marginal_atTop`, `tendsto_alpha_marginal_atTop`), complete-data NIW conjugacy, and incomplete-data posterior predictive density (`jmMissingPredictive_eq_withDensity`).
  - Exact coincidence of the two-stage variable-wise FCS kernel with the Gibbs full conditional of `jmMissingPredictive` (`fcsColumnRawKernel_eq_gibbsConditional`), invariance (`invariant_fcsColumnStepKernel`, `invariant_fcsSweepKernel`), strictly positive sweep density (`fcsSweepKernel_eq_withDensity`), Harris recurrence, ergodicity, strong law of large numbers, compact unit-box Doeblin minorization, total-variation convergence of FCS to JM under arbitrary visit orders (`tendsto_tvDist_fcsSweepKernel_comp`, `tendsto_tvDist_order_effect_disappearance`), and vanishing of mid-sweep order effects (`tendsto_tvDist_mid_sweep_order_effect_disappearance`, `sec4_order_effect_disappearance`).
- **Empirical simulation outputs & errata boundaries**:
  - Section 4 Table 1 (`Bias`, `Cov`, `Ciw` across 500 Monte Carlo replications under MCAR/MARr) and Figure 1 (empirical quantile–quantile plot comparing JM and FCS posterior draws of $\beta_1$ with batch-means confidence intervals) report empirical Monte Carlo outputs rather than deductive theorems. The formalization verifies the exact Section 4 data-generating covariance positive-definiteness (`sec4TrueCov`, `posDef_sec4TrueCov`), exact Section 4 induced regression priors (`sec4_sigma_marginal_eq`, `sec4_beta_given_sigma_eq`, `sec4_alpha_given_sigma_eq`, `sec4_beta_marginal_eq`, `sec4_alpha_marginal_eq`), and the rigorous asymptotic disappearance of order effects (`sec4_order_effect_disappearance`) for the $(z, x, y)$ visit order.
  - Seven literal formula misstatements in Section 3 (Equations (3), (5), (7), (8), and lines 140, 148–149) and Section 4 (lines 178–189) of `arXiv:2208.12930v1` are documented with compiling positive-definite counterexamples in [Formalization Notes](#formalization-notes) and [`Errata.lean`](Papers/arxiv_2208_12930/Errata.lean); the main formalization proves the mathematically exact corrected versions throughout.

## Module Map

| File | Scope |
| :--- | :--- |
| [`../arxiv-2208.12930.lean`](Papers/arxiv_2208_12930/) | Umbrella module re-exporting all paper modules |
| [`Compatibility.lean`](Papers/arxiv_2208_12930/Compatibility.lean) | Section 2 JM/FCS kernels, compatibility, non-informative margins, and MVN block reparameterization |
| [`Factorization.lean`](Papers/arxiv_2208_12930/Factorization.lean) | Partitioned matrix determinant, trace, and Gaussian quadratic form identities |
| [`Errata.lean`](Papers/arxiv_2208_12930/Errata.lean) | Seven compiling counterexamples refuting literal formula misstatements in Sections 3–4 |
| [`PriorFactorization.lean`](Papers/arxiv_2208_12930/PriorFactorization.lean) | Regression/marginal NIW priors and pointwise block density factorization |
| [`PriorPushforward.lean`](Papers/arxiv_2208_12930/PriorPushforward.lean) | Schur Jacobian pushforward factorization, independence, and non-informative margins proof |
| [`PosteriorConjugacy.lean`](Papers/arxiv_2208_12930/PosteriorConjugacy.lean) | Complete-data NIW conjugacy and incomplete-data marginal partition bounds |
| [`RegressionPriors.lean`](Papers/arxiv_2208_12930/RegressionPriors.lean) | Repaired regression Student-$t$ marginals, Gaussian limits as $m \to \infty$, and Section 4 prior setup |
| [`IncompleteDataPredictive.lean`](Papers/arxiv_2208_12930/IncompleteDataPredictive.lean) | Block likelihood factorization and closed-form JM missing-data predictive density |
| [`GibbsConditional.lean`](Papers/arxiv_2208_12930/GibbsConditional.lean) | Two-stage FCS kernel = JM Gibbs conditional, compact slice bounds, and invariance |
| [`FCSConvergence.lean`](Papers/arxiv_2208_12930/FCSConvergence.lean) | Full-sweep density, Harris recurrence, unit-box Doeblin minorization, TV convergence, and order-effect disappearance |
| [`../../PaperLib/Statistics/Bayesian/NormalInverseWishart.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Statistics/Bayesian/NormalInverseWishart.lean) | Reusable NIW measure, density, marginals, conditionals, and congruence/permutation equivariance |
| [Formalization Notes](#formalization-notes) | Mathematical discrepancy notes referencing compiling Lean counterexamples |

## Formalization Notes

This document records statement discrepancies found in the compiled LaTeX source of Mingyang Cai, Stef van Buuren, and Gerko Vink, *Joint distribution properties of Fully Conditional Specification under the normal linear model with normal inverse-gamma priors* (`arXiv:2208.12930v1`), together with the corresponding compiling positive-definite counterexamples in [`Errata.lean`](Papers/arxiv_2208_12930/Errata.lean) (proved under standard Lean axioms) and the repaired theorems formalized in this repository.

### 1. Inverse-Wishart Exponential Trace Parameterization (Section 3, Eq. (3), line 98)

- **Source statement**: With $\Sigma \sim W^{-1}(m, \Lambda)$ whose diagonal regression variance marginal is $\sigma_j \sim W^{-1}(m, \lambda_j)$ ($\lambda_j = \Lambda_j - \psi_j^T \Lambda_{-j}^{-1} \psi_j$, line 140), Equation (3) writes the exponential factor as $\exp\{-\frac{1}{2}\mathrm{tr}(\Lambda^{-1}\Sigma^{-1})\}$.
- **Discrepancy**: Under the inverse-Wishart density $\Sigma \sim W^{-1}(m, \Lambda)$ whose diagonal conditional Schur scalar has scale $\lambda_j = \Lambda_j - \psi_j^T \Lambda_{-j}^{-1}\psi_j$ (matching the cited Eaton (2007, Section 8.2) convention and Section 4 with $\Lambda = 60 I_3$ and $\lambda_j = 60$), the scale matrix in the exponential must be $\Lambda$ itself, i.e., $\exp\{-\frac{1}{2}\mathrm{tr}(\Lambda\Sigma^{-1})\}$, rather than $\Lambda^{-1}$.
- **Counterexample (`erratum_eq3_inverse_scale_counterexample`)**: For $p = 2$, $\Lambda = 2 I_2 \succ 0$, and $\Sigma = I_2 \succ 0$, $\mathrm{tr}(\Lambda^{-1}\Sigma^{-1}) = 1 \neq 4 = \mathrm{tr}(\Lambda\Sigma^{-1})$ and the conditional Schur scale satisfies $\lambda_0(\Lambda) = 2 \neq 1/2 = \lambda_0(\Lambda^{-1})$.
- **Repair**: [`normalInverseWishartPDFReal`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Statistics/Bayesian/NormalInverseWishart.lean) and [`niw_pdf_block_factorization`](Papers/arxiv_2208_12930/PriorFactorization.lean) use $\exp\{-\frac{1}{2}\mathrm{tr}(\Lambda \Sigma^{-1})\}$.

### 2. Extra $|\Sigma_{-j}|$ Factor and Conditioning Variance $\sigma_j$ (Section 3, Eqs. (5) & (7), lines 128, 136, and line 140)

- **Source statement**: Equations (5) and (7) append an explicit trailing factor $\times |\Sigma_{-j}|$ to $\pi(\theta_{-j})$, and line 140 writes $p(\beta_j \mid \sigma_j) \sim \mathcal{N}(\psi_j^T \Lambda_{-j}^{-1}, \lambda_j \Lambda_{-j}^{-1})$.
- **Discrepancy**: The Jacobian $|\det \Sigma_{-j}|$ of $(\alpha_j, \beta_j, \sigma_j, \Sigma_{-j}, \mu_{-j}) \mapsto (\mu, \Sigma)$ combines with $|\Sigma|^{-\frac{m+p+2}{2}} = \sigma_j^{-\frac{m+q+3}{2}} |\Sigma_{-j}|^{-\frac{m+q+3}{2}}$ to match $\sigma_j^{-(m/2+1)} \cdot \sigma_j^{-(q+1)/2} \cdot |\Sigma_{-j}|^{-\frac{(m-1)+q+2}{2}}$, absorbing $|\Sigma_{-j}|$ cleanly into $p(\Sigma_{-j}) = W^{-1}(m - 1, \Lambda_{-j})$ and the normal factor $|\tau^{-1}\Sigma_{-j}|^{-1/2} \propto |\Sigma_{-j}|^{-1/2}$; multiplying by an additional $|\Sigma_{-j}|$ would render $\pi(\theta_{-j})$ unnormalized and incompatible with the marginal inverse-Wishart prior. Second, in $p(\beta_j \mid \sigma_j)$ on line 140, the covariance must use the conditioning residual variance $\sigma_j$ ($\sigma_j \Lambda_{-j}^{-1}$) rather than the fixed hyperparameter $\lambda_j$.
- **Counterexample (`erratum_eq5_eq7_determinant_and_beta_cov_param_counterexample`)**: Shows $|\det(4 I_1)| = 4 \neq 1/2 = \det(\tau^{-1} \cdot 4 I_1)^{-1/2}$ ($\tau = 1$), and at $\Lambda = 60 I_3$ with $\sigma_0 = 2$ shows $\lambda_0 \Lambda_{-0}^{-1} = I_2 \neq \frac{1}{30} I_2 = \sigma_0 \Lambda_{-0}^{-1}$.
- **Repair**: [`map_blockReparamInv_prior_eq_niw`](Papers/arxiv_2208_12930/PriorPushforward.lean) and [`map_beta_sigma_conditionalRegressionPriorMeasure`](Papers/arxiv_2208_12930/RegressionPriors.lean).

### 3. Conditional Prior Mean and Covariance of $\beta_j \mid \sigma_j$ and Section 4 Prior (Section 3, Eq. (8), line 144, and Section 4, lines 178–189)

- **Source statement**: Equation (8) gives $p(\beta_j \mid \sigma_j) \sim \mathcal{N}(\psi_j^T \Lambda_{-j}, \lambda_j \Lambda_{-j})$, and Section 4 specifies for $\Lambda = 60 I_3$ ($\tau = 1, m = 3$) an unconditional joint normal prior $(\alpha, \beta)^T \sim \mathcal{N}(0, \mathrm{diag}(60, 3600, 3600))$ alongside $\pi(\sigma) \sim W^{-1}(3, 60)$.
- **Discrepancy**: In the conditional normal factorization $\exp\{-\frac{1}{2}\sigma_j^{-1}(\beta_j - \Lambda_{-j}^{-1}\psi_j)^T \Lambda_{-j} (\beta_j - \Lambda_{-j}^{-1}\psi_j)\}$, the precision matrix is $\sigma_j^{-1}\Lambda_{-j}$, so the exact conditional law is $\beta_j \mid \sigma_j \sim \mathcal{N}(\Lambda_{-j}^{-1}\psi_j, \sigma_j \Lambda_{-j}^{-1})$: $\Lambda_{-j}$ must be inverted in both the mean and the covariance, and the variance factor is $\sigma_j$ rather than $\lambda_j$. For Section 4's $\mu_0 = 0, \tau = 1, m = 3, \Lambda = 60 I_3$, the exact induced conditional laws are $\beta_j \mid \sigma_j \sim \mathcal{N}(0, (\sigma_j / 60) I_2)$ and $\alpha_j \mid \sigma_j \sim \mathcal{N}(0, \sigma_j)$, and the exact marginal laws are $\beta_j \sim t_3(0, \frac{1}{3} I_2)$ and $\alpha_j \sim t_3(0, 20)$ rather than an unconditional $\mathcal{N}(0, \mathrm{diag}(60, 3600, 3600))$.
- **Counterexample (`erratum_eq8_beta_covariance_counterexample`)**: Exhibits $\Lambda = 60 I_3$ ($\sigma_0 = 1$) where $3600 I_2 \neq \frac{1}{60} I_2$, and $\Lambda_2 = \bigl(\begin{smallmatrix} 2 & 1 \\ 1 & 2 \end{smallmatrix}\bigr) \succ 0$ where $(\Lambda_{-0}^{-1}\psi_0)_0 = 1/2 \neq 2 = (\Lambda_{-0}\psi_0)_0$.
- **Repair**: [`map_beta_sigma_conditionalRegressionPriorMeasure`](Papers/arxiv_2208_12930/RegressionPriors.lean), [`sec4_beta_given_sigma_eq`](Papers/arxiv_2208_12930/RegressionPriors.lean), [`sec4_alpha_given_sigma_eq`](Papers/arxiv_2208_12930/RegressionPriors.lean), [`sec4_beta_marginal_eq`](Papers/arxiv_2208_12930/RegressionPriors.lean), and [`sec4_alpha_marginal_eq`](Papers/arxiv_2208_12930/RegressionPriors.lean).

### 4. Conditional Prior Variance and Mean of $\alpha_j \mid \sigma_j$ (Section 3, Eq. (8), line 145)

- **Source statement**: Equation (8) writes $p(\alpha_j \mid \sigma_j) \sim \mathcal{N}(\mu_{0j} - \psi_j^T \Lambda_{-j}\mu_{02}, \tau^{-1}\sigma_j - (\mu_{-0j})^2 \lambda_j \Lambda_{-j}^{-1})$.
- **Discrepancy**: Integrating out $\beta_j \mid \sigma_j \sim \mathcal{N}(\Lambda_{-j}^{-1}\psi_j, \sigma_j \Lambda_{-j}^{-1})$ from $\alpha_j \mid \beta_j, \sigma_j \sim \mathcal{N}(\mu_{0j} - \langle \beta_j, \mu_{0,-j}\rangle, \tau^{-1}\sigma_j)$ adds variances by Gaussian convolution:
  $$\mathrm{Var}(\alpha_j \mid \sigma_j) = \tau^{-1}\sigma_j + \mu_{0,-j}^T (\sigma_j \Lambda_{-j}^{-1}) \mu_{0,-j} = \sigma_j(\tau^{-1} + \mu_{0,-j}^T \Lambda_{-j}^{-1} \mu_{0,-j}) > 0,$$
  with mean $\mu_{0j} - \psi_j^T \Lambda_{-j}^{-1}\mu_{0,-j}$. The source expression has a minus sign and $\lambda_j$ in place of $\sigma_j$, allowing negative (invalid) variances.
- **Counterexample (`erratum_eq8_alpha_conditional_variance_counterexample`)**: For $q = 1$, $\tau = 1$, $\Lambda = I_2$, $\mu_0 = (0, 2)^T$, and $\sigma_0 = 1$, the source variance evaluates to $-3 < 0$, whereas the true conditional variance is $5 > 0$.
- **Repair**: [`map_alpha_sigma_conditionalRegressionPriorMeasure`](Papers/arxiv_2208_12930/RegressionPriors.lean) and [`sec4_alpha_given_sigma_eq`](Papers/arxiv_2208_12930/RegressionPriors.lean).

### 5. Marginal Student-$t$ Distribution of $\beta_j$ (Section 3, line 148)

- **Source statement**: $\beta_j \sim t(\psi_j^T\Lambda_{-j}^{-1}, m\Lambda_{-j}^{-1}\lambda_j^{-1}, 2m - p + 1)$.
- **Discrepancy**: Mixing $\mathcal{N}(\Lambda_{-j}^{-1}\psi_j, \sigma_j \Lambda_{-j}^{-1})$ against $\sigma_j \sim W^{-1}(m, \lambda_j) = \mathrm{InvGamma}(m/2, \lambda_j/2)$ produces the multivariate Student-$t$ distribution $t_m(\Lambda_{-j}^{-1}\psi_j, (\lambda_j / m)\Lambda_{-j}^{-1})$ with $m$ degrees of freedom (not $2m - p + 1$) and scale matrix $(\lambda_j / m)\Lambda_{-j}^{-1}$ (not $m \Lambda_{-j}^{-1} \lambda_j^{-1}$).
- **Counterexample (`erratum_sec3_beta_marginal_studentT_counterexample`)**: For $p = 3$ ($q = 2$), $m = 4$, and $\Lambda = 2 I_3 \succ 0$, exact marginalization equals $t_4(0, \frac{1}{4} I_2)$, distinct from $t_6(0, I_2)$ both in parameters and as measures on $\mathbb{R}^2$.
- **Repair**: [`map_beta_conditionalRegressionPriorMeasure`](Papers/arxiv_2208_12930/RegressionPriors.lean) and [`sec4_beta_marginal_eq`](Papers/arxiv_2208_12930/RegressionPriors.lean).

### 6. Marginal Student-$t$ Distribution of $\alpha_j$ (Section 3, line 148)

- **Source statement**: $\alpha_j \sim t(\mu_{0j} - \psi_j^T\Lambda_{-j}\mu_{02}, m(\tau^{-1} - (\mu_{0,-j})^2\Lambda_{-j}^{-1})\Lambda_j^{-1}, 2m - p + 1)$.
- **Discrepancy**: Marginalizing $\alpha_j \mid \sigma_j \sim \mathcal{N}(\mu_{0j} - \psi_j^T\Lambda_{-j}^{-1}\mu_{0,-j}, \sigma_j(\tau^{-1} + \mu_{0,-j}^T\Lambda_{-j}^{-1}\mu_{0,-j}))$ over $\sigma_j \sim \mathrm{InvGamma}(m/2, \lambda_j/2)$ yields $t_m(\mu_{0j} - \psi_j^T\Lambda_{-j}^{-1}\mu_{0,-j}, (\lambda_j / m)(\tau^{-1} + \mu_{0,-j}^T\Lambda_{-j}^{-1}\mu_{0,-j}))$, with $m$ degrees of freedom and strictly positive scale proportional to $\lambda_j / m$. The source scale formula replaces $\lambda_j / m$ by $m\Lambda_j^{-1}$ and flips the sign inside $\tau^{-1} + \mu_{0,-j}^T \Lambda_{-j}^{-1}\mu_{0,-j}$, producing negative scales.
- **Counterexample (`erratum_sec3_alpha_marginal_studentT_counterexample`)**: For $p = 3$, $m = 4$, $\tau = 1$, $\Lambda = I_3$, and $\mu_0 = (0, 2, 0)^T$, the source scale evaluates to $-12 < 0$ and degrees of freedom to $6 \neq 4$, whereas the exact marginal law is $t_4(0, \frac{5}{4} I_1)$.
- **Repair**: [`map_alpha_conditionalRegressionPriorMeasure`](Papers/arxiv_2208_12930/RegressionPriors.lean) and [`sec4_alpha_marginal_eq`](Papers/arxiv_2208_12930/RegressionPriors.lean).

### 7. Large-$m$ Normal Approximation Variances (Section 3, lines 148–149)

- **Source statement**: As $m$ grows, $\beta_j$ and $\alpha_j$ are approximated by $\mathcal{N}(\psi_j^T\Lambda_{-j}^{-1}, \frac{\lambda_j\Lambda_{-j}}{m-1})$ and $\mathcal{N}(\mu_{0j} - \psi_j^T\Lambda_{-j}\mu_{02}, \frac{\Lambda_j}{(\tau^{-1} - (\mu_{-0j})^2\Lambda_{-j}^{-1})(m-1)})$.
- **Discrepancy**: For fixed $\Lambda_0$, the exact Student-$t$ scale matrices $(\lambda_0/m)\Lambda_{0,-j}^{-1}$ and $(\lambda_0/m)(\tau^{-1} + \mu_{0,-j}^T\Lambda_{0,-j}^{-1}\mu_{0,-j})$ converge to $0$ as $m \to \infty$ (yielding a Dirac limit), whereas under the stabilized scaling $\Lambda^{(m)} = (m / \lambda_0(1))\Lambda_0$ fixing the prior variance scale $\lambda_j/m$, the weak Gaussian limits are $\mathcal{N}(\Lambda_{0,-j}^{-1}\psi_{0,j}, s_0 \Lambda_{0,-j}^{-1})$ and $\mathcal{N}(\mu_{0j} - \langle \Lambda_{0,-j}^{-1}\psi_{0,j}, \mu_{0,-j}\rangle, s_0(\tau^{-1} + \mu_{0,-j}^T\Lambda_{0,-j}^{-1}\mu_{0,-j}))$. Moreover, for fixed finite $m > p - 1$, the source $\beta_j$ variance uses $\Lambda_{-j}$ instead of $\Lambda_{-j}^{-1}$ and $m - 1$ instead of $m$, while the source $\alpha_j$ variance inverts a sign-flipped difference and uses $\Lambda_j$ instead of $\lambda_j$.
- **Counterexample (`erratum_sec3_normal_limit_variance_counterexample`)**: Shows for $q = 2$, $m = 4$, $\Lambda = 60 I_3$ that $\frac{\lambda_0}{m-1}\Lambda_{-0} = 1200 I_2 \neq \frac{1}{4} I_2 = \frac{\lambda_0}{m}\Lambda_{-0}^{-1}$, and for $q = 2$, $m = 4$, $\tau = 1$, $\Lambda = I_3$, $\mu_0 = (0, 2, 0)^T$ that the source $\alpha_0$ normal-limit variance evaluates to $-1/9 < 0$ vs. true scale $5/4 > 0$.
- **Repair**: [`tendsto_beta_marginal_atTop`](Papers/arxiv_2208_12930/RegressionPriors.lean) and [`tendsto_alpha_marginal_atTop`](Papers/arxiv_2208_12930/RegressionPriors.lean).

### Additional Standing-Domain Conventions

- Line 95 writes $m \ge p$ for the inverse-Wishart degrees of freedom; the formalization assumes $m > q = p - 1$ (which $m \ge p$ implies) so that both the multivariate gamma normalization of $\mathrm{NIW}_{q+1}(\mu_0, \tau, m, \Lambda)$ and the induced marginal prior $\mathrm{NIW}_q(\mu_{0,-j}, \tau, m - 1, \Lambda_{-j})$ (`(q : ℝ) - 1 < m - 1`) are non-degenerate probability measures.

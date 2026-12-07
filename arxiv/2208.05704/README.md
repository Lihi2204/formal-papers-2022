# Learning Based Joint Coding-Modulation for Digital Semantic Communication Systems (`arXiv:2208.05704v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, variational inference lower bounds, image
semantic communication loss function, and Gumbel-max random coding theorems from *Learning Based
Joint Coding-Modulation for Digital Semantic Communication Systems* (`arXiv:2208.05704v2`).

## Formalization Notes

1. **Normalizing denominator exponent and posterior mean subscript in Eq. (15) (`conference_101719.tex:268-272`)**:
   - In Eq. (15) (line 268), the $m$-dimensional isotropic Gaussian probability densities for
     $\mathcal{N}(\boldsymbol{\mu}, \sigma_1^2 \mathbf{I}_{m \times m})$ and
     $\mathcal{N}(f_\psi(\mathbf{\hat z}), \sigma_2^2 \mathbf{I}_{m \times m})$ are written with
     normalizing factors $\frac{1}{(2\pi)^{m/2} \sigma_1}$ and $\frac{1}{(2\pi)^{m/2} \sigma_2}$
     rather than $\frac{1}{(2\pi)^{m/2} \sigma_1^m}$ and $\frac{1}{(2\pi)^{m/2} \sigma_2^m}$. For
     $m \ge 2$ and $\sigma_1 \neq 1$, omitting the exponent $m$ on $\sigma_1$ scales the integral
     over $\mathbb{R}^m$ by $\sigma_1^{m-1} \neq 1$, and omitting the exponent $m$ on $\sigma_2$
     shifts the additive constant $b$ in Eq. (15) from
     $-\frac{m}{2}\log(2\pi) - m\log\sigma_2 - \frac{m\sigma_1^2}{2\sigma_2^2}$ to
     $-\frac{m}{2}\log(2\pi) - \log\sigma_2 - \frac{m\sigma_1^2}{2\sigma_2^2}$.
   - In lines 269 and 272 of Eq. (15), the conditional mean of $p(\mathbf{x} \mid \mathbf{\hat z})$
     is written $\boldsymbol{\mu}_1$, corresponding to $\boldsymbol{\mu}$ introduced in Eq. (10)
     (line 242).
   - **Formalization**: `Papers.arxiv_2208_05704.gaussian_unscaled_density_integral_eq` and
     `Papers.arxiv_2208_05704.gaussian_unscaled_density_ne_one` (in
     `Papers/arxiv_2208_05704/GaussianCrossEntropy.lean`) prove that for all $m \ge 1$ and
     $\sigma > 0$, integrating the unscaled density printed in line 268 over $\mathbb{R}^m$ yields
     $\sigma^{m-1}$, which is $\neq 1$ whenever $m \ge 2$ and $\sigma \neq 1$.
     `Papers.arxiv_2208_05704.gaussian_refCrossEntropy_eq_mse` uses the properly normalized
     $m$-dimensional product Gaussian density with denominator $(2\pi)^{m/2} \sigma^m$ and mean
     $\boldsymbol{\mu}$, yielding $a = \frac{1}{2\sigma_2^2}$ and
     $b = -\frac{m}{2}\log(2\pi) - m\log\sigma_2 - \frac{m\sigma_1^2}{2\sigma_2^2}$.
     `Papers.arxiv_2208_05704.gaussian_normalizing_exponent_check` (in
     `Papers/arxiv_2208_05704/NonVacuityAndExamples.lean`) verifies the concrete case
     $m = 2, \sigma_1 = 2$.

2. **Empirical MSE strong-law limit vs. posterior-mean MSE in Corollary 1 (`conference_101719.tex:254`)**:
   - In the proof of Corollary 1 (line 254), the law of large numbers limit of the empirical batch
     MSE term $\frac{1}{N} \sum_{j=1}^N \|\mathbf{x}_j - f_\psi(\mathbf{\hat z}_j)\|_2^2$ is
     written as $\mathbb{E}_{p(\mathbf{\hat z})}[\|\boldsymbol{\mu} - f_\psi(\mathbf{\hat z})\|_2^2]$.
     Under the Gaussian posterior model $\mathbf{X} \mid \mathbf{\hat Z} = \mathbf{\hat z} \sim
     \mathcal{N}(\boldsymbol{\mu}(\mathbf{\hat z}), \sigma_1^2 \mathbf{I}_{m \times m})$ of
     Eq. (10) (line 242), the law of large numbers instead converges almost surely to the
     population single-sample expectation
     $\mathbb{E}_{p(\mathbf{\hat z}, \mathbf{x})}[\|\mathbf{X} - f_\psi(\mathbf{\hat Z})\|_2^2]
     = \mathbb{E}_{p(\mathbf{\hat z})}[\|\boldsymbol{\mu}(\mathbf{\hat z}) - f_\psi(\mathbf{\hat z})\|_2^2] + m \sigma_1^2$,
     which exceeds $\mathbb{E}_{p(\mathbf{\hat z})}[\|\boldsymbol{\mu}(\mathbf{\hat z}) - f_\psi(\mathbf{\hat z})\|_2^2]$
     by $m \sigma_1^2 > 0$ whenever $m \ge 1$ and $\sigma_1 > 0$.
   - **Formalization**: `Papers.arxiv_2208_05704.expected_sample_mse_eq` and
     `Papers.arxiv_2208_05704.mse_lln_limit_ne_mean_mse` (in
     `Papers/arxiv_2208_05704/ImageLoss.lean`, with concrete witness
     `Papers.arxiv_2208_05704.example_mse_lln_gap_witness` at $m = 2, \sigma_1 = 2$) prove the
     exact $+m \sigma_1^2$ shift and inequality. `Papers.arxiv_2208_05704.expected_sampleImageLoss_eq_population`
     and `Papers.arxiv_2208_05704.image_vilb_empirical_limit_bound` prove the adjusted formulation: when
     combined with the $-\frac{m \sigma_1^2}{2 \sigma_2^2}$ term in $b$ from Eq. (15) at
     $a = \frac{1}{2 \sigma_2^2}$, the $\frac{\lambda m \sigma_1^2}{2 \sigma_2^2}$ shifts cancel
     identically, yielding the exact empirical-limit variational lower bound
     $$-\mathbb{E}_{p(\mathbf{\hat z}, \mathbf{x})}\!\left[\sum_{s=1}^M -p(s \mid \mathbf{\hat z})\log p_{de,s}(s \mid \mathbf{\hat z}, \phi) + \frac{\lambda}{2\sigma_2^2}\|\mathbf{x} - f_\psi(\mathbf{\hat z})\|_2^2\right] + \lambda\!\left(-\frac{m}{2}\log(2\pi) - m\log\sigma_2\right) + K \le \mathrm{MI\text{-}OBJ}.$$

## Source & Attribution

- **Title**: *Learning Based Joint Coding-Modulation for Digital Semantic Communication Systems*
- **Author(s)**: Yufei Bo, Yiheng Duan, Shuo Shao, Meixia Tao
- **Copyright**: Copyright © 2022 Yufei Bo, Yiheng Duan, Shuo Shao, Meixia Tao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.05704 (`arXiv:2208.05704v2`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable mathematical definitions, lemmas, propositions, theorems, and corollaries in
Sections II and III of `arXiv:2208.05704v2` are proved unconditionally under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with two minor source-paper discrepancies
documented and repaired in [Formalization Notes](#formalization-notes). Section IV reports empirical
neural-network simulation experiments on CIFAR-10 and contains no mathematical theorem statements.

## Section-to-Module Mapping

| Source Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section II (Eq. (1)) & Section III-A (Eqs. (8)–(9)) | `Papers/arxiv_2208_05704/Defs.lean` | `bpskVal`, `bpskVec`, `bpskCoordFactor`, `bpskEncoderPMF`, `bpskEncoderKernel`, `bpskAwgnChannel`, `jointSystemMeasure`, `channelOutputMarginal_eq_comp`, `integral_channelOutputMarginal_eq`, `miObj` |
| Section III-A: Lemma 1 (Eq. (3)) & Theorem 1 / VILB (Eq. (2); Eqs. (5)–(8)) | `Papers/arxiv_2208_05704/VariationalBound.lean` | `barber_agakov_mutualInfo_eq`, `barber_agakov_mutualInfo_lower_bound`, `variational_lower_bound_lemma`, `vilb_theorem`, `vilb_bpsk_awgn_theorem` |
| Section III-B: Eq. (15), Gaussian normalizing factor verification, & categorical cross-entropy | `Papers/arxiv_2208_05704/GaussianCrossEntropy.lean` | `isoGaussianMeasure`, `isoGaussianPDFReal_eq_inv_pow_mul_exp`, `gaussian_unscaled_density_integral_eq`, `gaussian_unscaled_density_ne_one`, `gaussian_refCrossEntropy_eq_mse`, `gaussian_expected_neg_crossEntropy_eq_mse`, `categorical_refCrossEntropy_eq_sum`, `categorical_refCrossEntropy_eq_toReal_pmfCrossEntropy` |
| Section III-B: Corollary 1, Eq. (4), SLLN, & LLN MSE limit repair | `Papers/arxiv_2208_05704/ImageLoss.lean` | `vilb_single_bound`, `populationImageLoss`, `image_vilb_population_bound`, `empiricalImageLoss`, `expected_empiricalImageLoss`, `expected_sampleImageLoss_eq_population`, `expected_sample_mse_eq`, `mse_lln_limit_ne_mean_mse`, `image_vilb_empirical_limit_bound`, `empiricalImageLoss_tendsto_ae` |
| Section III-C: Gumbel-max random coding (Eq. (13)), vector-parameter reparameterization, & MC gradient SLLN | `Papers/arxiv_2208_05704/GumbelMax.lean` | `gumbelInvTransform`, `map_gumbelInvTransform_uniform`, `gumbelMaxBpsk`, `gumbelMaxBpsk_law`, `gumbelMaxCodeword`, `map_gumbelMaxCodeword_eq_bpskEncoderPMF`, `ae_gumbelPairPiMeasure_no_tie`, `integral_bpskEncoder_eq_integral_gumbel`, `hasFDerivAt_integral_gumbelReparam`, `hasGradientAt_integral_gumbelReparam`, `hasDerivAt_integral_gumbelReparam`, `gumbelSoftmaxBpsk`, `tendsto_integral_gumbelSoftmax_zero`, `gradient_integral_gumbelSoftmax_eq`, `gradient_integral_gumbelSoftmax_eq_integral_gradient`, `deriv_integral_gumbelSoftmax_eq`, `mcGradEstimator`, `expected_mcGradEstimator`, `mcGradEstimator_tendsto_ae`, `expected_mcGradEstimator_gumbelSoftmax`, `mcGradEstimator_gumbelSoftmax_tendsto_ae` |
| Intended-domain witnesses & formalization notes verifications | `Papers/arxiv_2208_05704/NonVacuityAndExamples.lean` | `exampleBpskEncoder_eval`, `exampleGaussianCrossEntropy_r2`, `exampleCategoricalCrossEntropy_fin2`, `gaussian_normalizing_exponent_check`, `example_vilb_nonvacuous`, `example_vilb_bpsk_awgn_nonvacuous`, `example_image_vilb_nonvacuous`, `example_mse_lln_gap_witness`, `example_gumbelSoftmax_gradient_nonvacuous` |

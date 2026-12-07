# Formalization of `arXiv:2210.01516v2`: Analysis of Conditional Randomisation and Permutation Schemes with Application to Conditional Independence Testing

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: Małgorzata Łazęcka, Bartosz Kołodziejek, Jan Mielniczuk, *Analysis of Conditional Randomisation and Permutation schemes with application to conditional independence testing* (`arXiv:2210.01516v2`, `Resampling_CMI_revised.tex`).
- **Root Module**: `Papers/arxiv_2210_01516.lean` (`Papers.arxiv_2210_01516`).
- **Status**: Complete, `sorry`-free formalization of all compiled mathematical definitions, lemmas, propositions, theorems, remarks, Appendix proofs, and Section 5 simulation models, including formal counterexamples and adjusted formulations for two source formula discrepancies (see `## Formalization Notes`).

## Module Structure

- `Papers/arxiv_2210_01516.lean` — Top-level umbrella re-exporting all 22 paper modules.
- `Papers/arxiv_2210_01516/Preliminaries.lean` — Discrete triple PMFs, marginals, conditional probabilities, conditional independence (`IsCondIndepPMF`), CI projection $p_{ci}$ (`ciProjection`), CI family $\mathcal{P}_{ci}$ (`ciFamily`), and linear shrinkage mixtures $p_\lambda$ (`shrinkagePMF`).
- `Papers/arxiv_2210_01516/EmpiricalSample.lean` — Empirical contingency counts, empirical PMF/marginal/conditional proportions, `IsGoodSamplePath`, and almost-sure strong law of large numbers (`ae_isGoodSamplePath_of_iid`).
- `Papers/arxiv_2210_01516/CMIProjection.lean` — Conditional mutual information functional `cmiFunctional`, equivalence of $\mathrm{CMI} = 0$ with `CondIndepFun` and stratumwise mutual information, and Kullback–Leibler Pythagorean projection optimality of $p_{ci}$ (Lemmas 10 and 11).
- `Papers/arxiv_2210_01516/EmpiricalCMIMLE.lean` — Empirical PMF `empiricalPMF` and constrained maximum-likelihood optimality of $\hat p_{ci}$ over $\mathcal{P}_{ci}$ (Remark 4).
- `Papers/arxiv_2210_01516/SimplexCovariance.lean` — Open and positive simplices (`openSimplex`, `posSimplex`), centered multinomial and contingency-table generalized hypergeometric covariance matrices (`multinomialCenteredCov`, `tableHypergeomCov`), positive semidefiniteness, and multinomial rank formulas (Remark 2).
- `Papers/arxiv_2210_01516/TableCovarianceRank.lean` — Kronecker product factorization (`tableHypergeomCov_eq_kronecker`) and exact contingency-table covariance rank formula (`rank_tableHypergeomCov`, Remark 2).
- `Papers/arxiv_2210_01516/ConditionalWeakLimit.lean` — 2-block discrete-fiber characteristic-function conditional weak-convergence helper (`tendstoInDistribution_prod_of_discrete_cond`) used in Lemmas 4 and 8.
- `Papers/arxiv_2210_01516/SequentialWeakLimit.lean` — General $d$-block multivariate and scalar sequential conditional weak-convergence criteria (Appendix Lemma 7 via `MeasureTheory.condExp` and `prefixSigma`), together with an unconditional non-degenerate joint witness (`exists_nondegenerate_lemma7_witness`).
- `Papers/arxiv_2210_01516/ExchangeableRank.lean` — Stratum-preserving permutation subgroup `stratumPerms`, Conditional Permutation resampling law `cpResampleMeasure`, and exchangeable rank super-uniformity and exact tie-free uniformity.
- `Papers/arxiv_2210_01516/CPValidity.lean` — Equivalence between `IsCondIndepPMF` and `CondIndepFun`, stratum-permutation likelihood invariance, $(B + 1)$-exchangeability, and finite-sample $p$-value Type-I error validity for CP (Theorem 1).
- `Papers/arxiv_2210_01516/CRValidity.lean` — Conditional Randomisation resampling measure `crResampleMeasure`, joint law `crJointMeasure`, exchangeability, finite-sample $p$-value validity (Section 3.2), and non-degenerate CI witness.
- `Papers/arxiv_2210_01516/HypergeometricCLT1D.lean` — Univariate hypergeometric central limit theorem via binomial local-limit factorization and Scheffé density convergence.
- `Papers/arxiv_2210_01516/CovarianceOrdering.lean` — CP and CR asymptotic covariance matrices (`cpCovMatrix`, `crCovMatrix`), Loewner dominance `cpCovMatrix p ≤ crCovMatrix p` (Lemma 12), and strictness witness on `Fin 2 × Fin 2 × Fin 1` (Remark 3).
- `Papers/arxiv_2210_01516/SimulationModels.lean` — Section 5 simulation models (`modelYToXZ`, `modelXZToY`, `modelXYToZ`, `modelXOR`), Gaussian threshold representations (Figure 1 DAGs), full-support positivity, non-CI proofs, uniform `XOR` projection, and $s = 4$ defaults.
- `Papers/arxiv_2210_01516/MultivariateHypergeometricCLT.lean` — Multivariate hypergeometric central limit theorem on `Fin d` and arbitrary finite index types `[Fintype ι]` (Lemma 8).
- `Papers/arxiv_2210_01516/ConditionalRandomization.lean` — Finite-sample CR covariance `crSampleCovMatrix`, almost-sure conditional weak limit $\sqrt{n}(\hat p^* - \hat p_{tci}) \xrightarrow{d} \mathcal{N}(0, \tilde\Sigma)$ (Theorem 5), and counterexample to the Appendix multinomial covariance formula.
- `Papers/arxiv_2210_01516/CMITaylorAndChiSquared.lean` — CMI gradient and Hessian calculus, second-order Taylor remainder bounds (Eq. (11)), Hessian-covariance equality $H_{\mathrm{CMI}}\Sigma = H_{\mathrm{CMI}}\tilde\Sigma$, idempotency, and trace $(|\mathcal{X}|-1)(|\mathcal{Y}|-1)|\mathcal{Z}|$ (Lemma 9), plus singular Gaussian quadratic-form $\chi^2$ law.
- `Papers/arxiv_2210_01516/TableHypergeometricMeasure.lean` — Contingency-table generalized hypergeometric measure `tableHypergeomMeasure` (Eq. (6)), row-0 peeling identity, normalization, and marginal/conditional laws.
- `Papers/arxiv_2210_01516/TableHypergeometricCLT.lean` — Contingency-table generalized hypergeometric central limit theorem on `openSimplex` and `posSimplex` (Lemma 4).
- `Papers/arxiv_2210_01516/ConditionalPermutation.lean` — Exact finite-sample factorial distribution (Theorem 2(i)) and almost-sure conditional weak limit $\sqrt{n}(\hat p^* - \hat p_{ci}) \xrightarrow{d} \mathcal{N}(0, \Sigma)$ (Theorem 2(ii)).
- `Papers/arxiv_2210_01516/ContingencyTableConvergence.lean` — Disproof of the literal covariance formula in Theorem 3 (`exists_literalTableConvergenceCov_ne_true_cov`), adjusted formulation of Theorem 3 (`ae_tendstoInDistribution_tableHypergeom_of_iid`, `ae_tendstoInDistribution_cond_tableCount_of_iid`), and unconditional permutation convergence (Remark 1).
- `Papers/arxiv_2210_01516/AsymptoticCMI.lean` — Asymptotic $\chi^2_{(|\mathcal{X}|-1)(|\mathcal{Y}|-1)|\mathcal{Z}|}$ convergence of $2n\,\mathrm{CMI}(\hat p^*)$ for both CP and CR and spectral representation (Theorem 6), `bootstrap.X` and `CIB` resampling measures with finite-sample $p$-value invalidity counterexamples (Remark 4), and joint non-vacuity witnesses (`exists_nonvacuity_simulationModel_witness`).

## Source-to-Lean Correspondence

| Source Reference (`Resampling_CMI_revised.tex`, `arXiv:2210.01516v2`) | Lean Declaration(s) in `Papers.arxiv_2210_01516` |
|---|---|
| Sec. 2 (ll. 157–180), Eq. (1) | `jointProb`, `marginalXZ`, `marginalYZ`, `marginalZ`, `condProbXYGivenZ`, `condProbXGivenZ`, `condProbYGivenZ`, `IsCondIndepPMF`, `cmiFunctional`, `condMutualInfoRVReal_eq_cmiFunctional`, `condMutualInfoRVReal_eq_zero_iff_condIndepFun`, `condMutualInfoRVReal_eq_zero_iff_forall_cond_mutualInfoRV` |
| Sec. 3.1.1 Theorem 1 (ll. 217–223) & Appendix proof (ll. 655–708) | `stratumPerms`, `cpResampleMeasure`, `resampledPValue`, `isExchangeable_cpJointMeasure`, `measureReal_resampledPValue_cpJointMeasure_le`, `measureReal_resampledPValue_cp_le` |
| Sec. 3.1.2 Theorem 2 (ll. 233–260, Eqs. (2), (3), (4)) | `map_stratumCounts_cpResampleMeasure`, `cpResampleMeasure_sampleCountXYZ_eq`, `cpCovMatrix`, `tendstoInDistribution_cpResample_of_isGoodSamplePath`, `ae_tendstoInDistribution_cpResample_of_iid` |
| Sec. 3.1.2 Theorem 3 (ll. 270–280, Eq. (5)) | `literalTableConvergenceCov`, `exists_literalTableConvergenceCov_ne_true_cov` (formalization note disproof); `ae_tendstoInDistribution_tableHypergeom_of_iid`, `ae_tendstoInDistribution_cond_tableCount_of_iid` (adjusted formulation) |
| Sec. 3.1.2 Remark 1 (ll. 282–291) | `liftBivariatePMF`, `liftBivariateSample`, `cpCovMatrix_liftBivariatePMF`, `ae_tendstoInDistribution_uncondPerm_of_iid` |
| Sec. 3.1.2 Remark 2 (ll. 298–300) | `tableHypergeomCov_eq_kronecker`, `rank_multinomialCenteredCov`, `rank_tableHypergeomCov` |
| Sec. 3.1.2 Lemma 4 (ll. 305–332, Eqs. (6), (7)) & Appendix proof (ll. 749–820) | `tableHypergeomMeasure`, `isProbabilityMeasure_tableHypergeomMeasure`, `tendstoInDistribution_tableHypergeom`, `tendstoInDistribution_tableHypergeom_of_mem_posSimplex`, `tendstoInDistribution_tableHypergeom_of_mem_posSimplex_uncond` |
| Sec. 3.2 CR $p$-value validity (ll. 338–343) | `crResampleMeasure`, `crJointMeasure`, `isExchangeable_crJointMeasure`, `measureReal_resampledPValue_crJointMeasure_le`, `measureReal_resampledPValue_cr_sample_le` |
| Sec. 3.2 Theorem 5 (ll. 345–352) & Appendix proof (ll. 829–872) | `crCovMatrix`, `crSampleCovMatrix`, `tendstoInDistribution_crResample_of_isGoodSamplePath`, `ae_tendstoInDistribution_crResample_of_iid`, `exists_crCovariance_ne_appendix_multinomial_witness` |
| Sec. 3.2 Remark 3 (ll. 354–359) & Appendix Lemma 12 (ll. 968–995) | `posSemidef_crCovMatrix_sub_cpCovMatrix`, `cpCovMatrix_le_crCovMatrix`, `exists_strict_covariance_ordering_witness` |
| Sec. 4 Theorem 6 (ll. 376–421, Eqs. (8), (11), (12)) | `cmiGrad`, `cmiHessian`, `cmiFunctional_secondOrder_integral`, `tendstoInDistribution_two_mul_cmiFunctional_cpResample_of_isGoodSamplePath`, `ae_tendstoInDistribution_two_mul_cmiFunctional_cpResample_of_iid`, `tendstoInDistribution_two_mul_cmiFunctional_crResample_of_isGoodSamplePath`, `ae_tendstoInDistribution_two_mul_cmiFunctional_crResample_of_iid`, `hasLaw_cmiQuadraticForm_eq_sum_eigenvalues` |
| Sec. 4 Remark 4 (ll. 424–432) | `empiricalPMF`, `sampleLogLikelihood_le_ciProjection_empiricalPMF`, `bootstrapXResampleMeasure`, `cibResampleMeasure`, `cmiHessian_mul_multinomialCenteredCov_ciProjectionVec`, `exists_bootstrapX_pvalue_invalid`, `exists_cib_pvalue_invalid` |
| Sec. 5 Simulation Models & Figure 1 (ll. 442–495) | `modelYToXZ`, `modelXZToY`, `modelXYToZ`, `modelXOR`, `ciProjection_modelXOR_eq_uniform`, `modelYToXZDefault`, `modelXZToYDefault`, `modelXYToZDefault`, `modelXORDefault`, `exists_nonvacuity_simulationModel_witness` |
| Appendix Lemma 7 (ll. 710–723) | `tendstoInDistribution_of_condExp_tendsto_inProbability`, `tendstoInDistribution_of_condExp_tendsto_ae_product`, `tendstoInDistribution_of_condExp_tendsto_ae`, `tendstoInDistribution_real_of_condExp_tendsto_ae`, `exists_nondegenerate_lemma7_witness` (plus 2-block discrete-fiber helper `tendstoInDistribution_prod_of_discrete_cond` used in Lemmas 4 and 8) |
| Appendix Lemma 8 (ll. 726–742) | `tendstoInDistribution_multivariateHypergeometric`, `tendstoInDistribution_multivariateHypergeometric_fin`, `tendstoInDistribution_multivariateHypergeometric_of_mem_posSimplex` |
| Appendix Lemma 9 (ll. 875–930) | `cmiHessian_mul_cpCovMatrix_eq`, `cmiHessian_mul_crCovMatrix_idemp`, `cmiHessian_mul_cpCovMatrix_idemp`, `trace_cmiHessian_mul_crCovMatrix`, `trace_cmiHessian_mul_cpCovMatrix` |
| Appendix Lemma 10 (ll. 932–948) | `klDiv_eq_add_klDiv_ciProjection`, `klDiv_ciProjection_le`, `klDiv_eq_klDiv_ciProjection_iff` |
| Appendix Lemma 11 (ll. 950–966) | `shrinkagePMF`, `ciProjection_shrinkagePMF`, `klDiv_shrinkagePMF_ciProjection_le`, `klDiv_shrinkagePMF_eq_iff` |

## Formalization Notes

1. **Swapped marginal subscripts in Theorem 3 (Eq. (5), `Resampling_CMI_revised.tex:279`)**
   - **Original statement**: Theorem 3 (`Resampling_CMI_revised.tex:270-280`) writes the asymptotic covariance matrix
     entries of the normalized $I \times J$ contingency table as
     $$\Sigma_{i,j}^{k,l} = p_{i.}(\delta_{ik} - p_{.k})\,p_{.j}(\delta_{jl} - p_{l.}).$$
   - **Discrepancy and counterexample**: The marginal subscripts in the two parenthetical factors
     are swapped: $p_{.k}$ (column marginal at row index $k$) appears in place of $p_{k.}$ (row
     marginal at $k$), and $p_{l.}$ (row marginal at column index $l$) appears in place of
     $p_{.l}$ (column marginal at $l$). When $I \neq J$, $p_{.k}$ and $p_{l.}$ are not even
     well-typed; when $I = J = 2$ with strictly positive independent product PMF
     $p(i, j) = \alpha_i \beta_j$ for $\alpha = (1/4, 3/4)$ and $\beta = (1/3, 2/3)$, the literal
     matrix `Papers.arxiv_2210_01516.literalTableConvergenceCov p` is non-symmetric
     (entry $((1, 0), (0, 0))$ equals $-1/16$ whereas entry $((0, 0), (1, 0))$ equals $-1/24$) and
     differs at $((0, 1), (0, 1))$ from the true limiting covariance ($1/36 \neq 1/24$). This is
     formally disproved in
     `Papers.arxiv_2210_01516.exists_literalTableConvergenceCov_ne_true_cov`.
   - **Formalization**: Matching Remark 1 (`Resampling_CMI_revised.tex:290`) and Lemma 4 (Eq. (7),
     `Resampling_CMI_revised.tex:330`), the true asymptotic covariance matrix is
     $$\Sigma_{i,j}^{k,l} = p_{i.}(\delta_{ik} - p_{k.})\,p_{.j}(\delta_{jl} - p_{.l})$$
     (`Papers.arxiv_2210_01516.tableHypergeomCov (rowMarginal p) (colMarginal p)`), under which
     Theorem 3 holds and is proved in
     `Papers.arxiv_2210_01516.ae_tendstoInDistribution_tableHypergeom_of_iid` and
     `Papers.arxiv_2210_01516.ae_tendstoInDistribution_cond_tableCount_of_iid`.

2. **Multinomial covariance formula in the Appendix proof of Theorem 5 (`Resampling_CMI_revised.tex:842-845`)**
   - **Original statement**: In the Appendix proof of Theorem 5, lines
     839–845 state that $\hat p^*$ follows a multinomial distribution with cell probabilities
     $\hat p_{tci}(x, y, z) = p(x \mid z)\hat p(y \mid z)\hat p(z)$ and conditional covariance
     $$(\mathrm{Cov}^*(\hat p^*))_{x,y,z}^{x',y',z'} = \begin{cases}
       \frac{1}{n}\hat p_{tci}(x,y,z)(1 - \hat p_{tci}(x,y,z)) & \text{if } (x,y,z) = (x',y',z'), \\
       -\frac{1}{n}\hat p_{tci}(x,y,z)\hat p_{tci}(x',y',z') & \text{if } (x,y,z) \neq (x',y',z').
     \end{cases}$$
   - **Discrepancy and counterexample**: Under Conditional Randomisation, $(Y_i, Z_i)_{i=1}^n$ are
     held fixed and only $X_i^* \sim p(\cdot \mid Z_i)$ is resampled independently for each $i$.
     Consequently, $\hat p^*$ is a sum of independent stratum-conditional multinomials rather than
     a single joint multinomial over $(x, y, z)$: cells with $(y, z) \neq (y', z')$ are
     conditionally independent and have zero covariance, and the diagonal variance for $(x, y, z)$
     is $\frac{1}{n}\hat p(y, z)\,p(x \mid z)(1 - p(x \mid z))$ rather than
     $\frac{1}{n}\hat p_{tci}(x, y, z)(1 - \hat p_{tci}(x, y, z))$. On the uniform full-support
     PMF over `Fin 2 × Fin 2 × Fin 1` with sample `[(0, 0, 0), (0, 1, 0)]` ($n = 2$), the true
     conditional variance of $\hat p^*(0, 0, 0)$ is $1/16$ (versus $3/32$ in line 843) and the
     true conditional covariance between $\hat p^*(0, 0, 0)$ and $\hat p^*(0, 1, 0)$ is $0$
     (versus $-1/32$ in line 844). This has a counterexample formalized in
     `Papers.arxiv_2210_01516.exists_crCovariance_ne_appendix_multinomial_witness`.
   - **Formalization**: The exact scaled finite-sample conditional covariance matrix is the
     block-diagonal matrix `Papers.arxiv_2210_01516.crSampleCovMatrix p sample` (proved in
     `Papers.arxiv_2210_01516.mul_integral_sub_empiricalProb_crResampleMeasure`), which converges
     almost surely to the covariance matrix $\tilde\Sigma$ (`crCovMatrix p`) stated in Theorem 5
     (`Resampling_CMI_revised.tex:351`), and Theorem 5 itself (`ae_tendstoInDistribution_crResample_of_iid`) is
     proved via the multivariate triangular-array Lindeberg–Feller central limit theorem.

## Source & Attribution

- **Title**: *Analysis of Conditional Randomisation and Permutation schemes with application to conditional independence testing*
- **Author(s)**: Małgorzata Łazęcka, Bartosz Kołodziejek, Jan Mielniczuk
- **Copyright**: Copyright © 2023 Małgorzata Łazęcka, Bartosz Kołodziejek, Jan Mielniczuk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.01516 (`arXiv:2210.01516v2`); arXiv math.ST
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

# Formalization of `arXiv:2210.02366v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, optimality theorems, statistical convergence results, and parametric probability models in Rayanne A. Luke, Anthony J. Kearsley, and Paul N. Patrone, *Optimal classification and generalized prevalence estimates for diagnostic settings with more than two classes*.

## Source & Attribution

- **Title**: *Optimal classification and generalized prevalence estimates for diagnostic settings with more than two classes*
- **Author(s)**: Rayanne A. Luke, Anthony J. Kearsley, Paul N. Patrone
- **Copyright**: Copyright © 2022 Rayanne A. Luke, Anthony J. Kearsley, Paul N. Patrone (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.02366 (`arXiv:2210.02366v1`); DOI: https://doi.org/10.1016/j.mbs.2023.108982; arXiv q-bio.QM (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Scope

- **Formalized mathematical content**:
  - Generalized prevalence simplex conditions, total-probability mixture densities, domain probability matrices, and reduced $(n-1) \times (n-1)$ linear system recovery (Sections 2.3 and 3.1).
  - Unbiasedness, $O(1/S)$ mean-square error, $O(1/\sqrt{S})$ root-mean-square error, and $L^2$ convergence of empirical Monte Carlo prevalence estimators for i.i.d. test samples drawn from the mixture law `mixtureMeasure` (Sections 3.1 and 4.1).
  - Determinantal equivalence $\det(\mathbf{P}_{\mathrm{full}}) = \det(\mathbf{P} - \mathbf{P}_n)$, column linear-dependence singularity characterization, singularity under empty/zero-probability or single-domain trial partitions, exact permutation recovery in the separated-support limit, and nearest-permutation verification for the example matrix of Eq. 18 (Section 5.1).
  - Optimal multiclass classification domains with deterministic tie-breaking $Z_{\mathscr{E}_k}$ (including $Z_{\mathscr{E}_n} = \emptyset$), tie-breaking loss invariance, and global minimization of the prevalence-weighted false classification loss $\mathscr{L}$ both unconditionally and under the null-boundary hypotheses of Appendix A, Lemma 1 (Section 3.2 and Appendix A).
  - Pointwise local accuracy bounds $1/n \le Z^\star(\mathbf{r}) \le 1$, characterization of $Z^\star(\mathbf{r}) = 1$ and $Z^\star(\mathbf{r}) = 1/n$ at multipoints, and full binary class-lumping projections into valid 2-class prevalence/density families (Section 5.2).
  - Logarithmic and piecewise log-linear MFI transformations, 1D Burr Type XII (wired to `PaperLib.Probability.Distributions.Burr`), stable characteristic-function properties, and reflected-Gumbel extreme-value models (wired to `TauCeti.Probability.Distributions.Gumbel.PDF`), mixed continuous–Dirac censored likelihoods and clamping pushforward probability measures, 2D diagonal coordinates and hybrid Gamma–Normal / Beta–Normal / Weibull–Normal factorizations and unit-integral normalizations (wired to `Mathlib` and `TauCeti`), plus unconditional non-degenerate 3-class continuous joint-hypothesis witnesses (Sections 3, 3.1, and Appendices B–D).
- **Non-mathematical empirical figures/tables**: Empirical SARS-CoV-2 serological dataset fits (`Ainsworth et al. 2020`, `Wei et al. 2021`) and Monte Carlo simulation tables/histograms (Tables 1–3, Figures 2–8, and Supplemental Figures S1–S4) are empirical data visualizations rather than mathematical claims and are not formalized.

## Module Map

- `Papers/arxiv_2210_02366.lean`: Top-level module re-exporting the five formalization components.
- `Papers/arxiv_2210_02366/Defs.lean`: Core definitions (`IsPrevalence`, `IsClassDensityFamily`, `mixtureDensity`, `domainMixtureProb`, `domainClassMatrix`, `reducedClassMatrix`, `estimatePrevalence`, `empiricalDomainProb`, `IsAdmissiblePartition`, `classificationLoss`, `tieBoundarySet`, `strictOptimalDomain`, `tiePartitionSet`, `optimalDomain`, `localAccuracy`, `IsMultipoint`) and foundational API lemmas.
- `Papers/arxiv_2210_02366/PrevalenceEstimation.lean`: Mixture probability identities, linear prevalence estimation, determinant/singularity equivalences, permutation-matrix separation limit, and unbiasedness plus $O(1/S)$ mean-square convergence.
- `Papers/arxiv_2210_02366/OptimalClassification.lean`: Tie-breaking partition structure, arbitrary tie-breaking loss invariance, Appendix A loss decomposition and Lemma 1 optimality, local accuracy bounds, multipoint characterization, and full binary class-lumping projections.
- `Papers/arxiv_2210_02366/ModelsAndCensoring.lean`: Measurement transforms, 1D Burr Type XII / stable / reflected-Gumbel extreme-value models, Dirac-atom data censoring with clamping pushforward equivalence, 2D hybrid Gamma–Normal / Beta–Normal / Weibull–Normal factorizations and unit-integral normalizations, and a concrete 3-class continuous diagnostic instantiation.
- `Papers/arxiv_2210_02366/ValidationAndWitnesses.lean`: Density-wired mixture-law unbiasedness and $O(1/S)$ MSE / $O(1/\sqrt{S})$ RMSE convergence, Section 5.1 limiting-case bridges and Eq. 18 nearest-permutation proof, and unconditional non-degenerate 3-class continuous joint-hypothesis witnesses.

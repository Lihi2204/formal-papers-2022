# Low-Rank Flat-Field Correction for Artifact Reduction in Spectral Computed Tomography

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (with standard axioms `propext`, `Classical.choice`, `Quot.sound`) of the mathematical framework and theorems from Bangsgaard, Burca, Ametova, Andersen, and Jørgensen (2022), *Low-rank flat-field correction for artifact reduction in spectral computed tomography* (`arXiv:2203.01637`).

## Formalization Notes

Source audited: `main_spectral.tex` (`arXiv:2203.01637`; staged preprint source checked strictly through `\end{document}` at line 327).

### 1. Eq. (6): Frobenius norm versus spectral-norm ratio

- **Source location**: `main_spectral.tex`, Section 2.1 (*Low-rank approximation*), lines 135–144, Eq. (6).
- **Source statement**: After defining $F^l = \sum_{i=1}^l \sigma_i U_i V_i^T$ as the best rank-$l$ approximation of $F \in \mathbb{R}^{rs \times m}$ in the spectral norm (with singular values $\sigma_1 \ge \sigma_2 \ge \cdots \ge 0$), Eq. (6) states:
  $$
  \frac{\|F^l - F\|_{\mathrm{F}}}{\|F\|_{\mathrm{F}}} = \frac{\sigma_{l+1}}{\sigma_1},
  $$
  citing the Eckart–Young–Mirsky theorem.
- **Note**:
  - In the **Euclidean spectral operator norm** $\|\cdot\|_2$, whenever $F \neq 0$ and $l < \min(rs, m)$ (using 1-based singular value indexing $\sigma_1, \dots, \sigma_{\min(rs,m)}$), $\|F^l - F\|_2 = \sigma_{l+1}$ and $\|F\|_2 = \sigma_1$, so the ratio $\sigma_{l+1}/\sigma_1$ holds exactly.
  - In the **Frobenius norm** $\|\cdot\|_{\mathrm{F}}$, however, $\|F^l - F\|_{\mathrm{F}} = \bigl(\sum_{i=l+1}^{\min(rs,m)} \sigma_i^2\bigr)^{1/2}$ and $\|F\|_{\mathrm{F}} = \bigl(\sum_{i=1}^{\min(rs,m)} \sigma_i^2\bigr)^{1/2}$. Consequently, the identity $\sigma_{l+1}/\sigma_1$ fails in general for the Frobenius norm: whenever $l = \operatorname{rank}(F) - 1 \ge 1$ (in particular, the rank-2, $l = 1$ case), the numerator equals $\sigma_{l+1} > 0$ while the denominator is $\bigl(\sum_{i=1}^{l+1} \sigma_i^2\bigr)^{1/2} > \sigma_1$, giving the strict inequality $\|F^l - F\|_{\mathrm{F}} / \|F\|_{\mathrm{F}} < \sigma_{l+1} / \sigma_1$; when $l + 1 < \operatorname{rank}(F)$, tail singular values beyond $\sigma_{l+1}$ also enter the numerator, so the Frobenius ratio may be smaller than, equal to, or larger than $\sigma_{l+1}/\sigma_1$.
- **Compiling Lean counterexample**:
  `Papers.arxiv_2203_01637.exists_eq_approxerror_frobenius_counterexample` in `Papers/arxiv_2203_01637/LowRankCorrection.lean` constructs a strictly positive flat-field measurement family with $s = 8$, $r = 2$, $m = 2$ and $F_j = \begin{pmatrix} 3 & 1 \\ 1 & 3 \end{pmatrix}$ for all $j \in \{0, \dots, 7\}$. The stacked matrix $F \in \mathbb{R}^{16 \times 2}$ has singular values $\sigma_1 = 8\sqrt{2}$ and $\sigma_2 = 4\sqrt{2}$ (in 0-indexed Lean, `D.s 0 = 8 * Real.sqrt 2` and `D.s 1 = 4 * Real.sqrt 2`). For every full SVD $D$ satisfying `D.IsFullSVD (stackFlatFieldsFlat F_meas)`, the rank-$1$ truncation satisfies
  $$
  \frac{\|F^1 - F\|_{\mathrm{F}}}{\|F\|_{\mathrm{F}}} = \frac{1}{\sqrt{5}} \neq \frac{1}{2} = \frac{\sigma_2}{\sigma_1}.
  $$
- **Repaired and exact formalizations** (in `Papers/arxiv_2203_01637/LowRankCorrection.lean`):
  - Spectral-norm form (exact for $\|\cdot\|_2$): `l2_opNorm_relError_fullSVDTrunc_eq` and `l2_opNorm_relError_fullSVDTrunc_eq_of_lt`.
  - Frobenius-norm form (exact for $\|\cdot\|_{\mathrm{F}}$): `frobenius_norm_relError_fullSVDTrunc_eq`.

## Source & Attribution

- **Title**: *Low-rank flat-field correction for artifact reduction in spectral computed tomography*
- **Author(s)**: Katrine O Bangsgaard, Genoveva Burca, Evelina Ametova, Martin S Andersen, Jakob S Jørgensen
- **Copyright**: Copyright © 2022 Katrine O Bangsgaard, Genoveva Burca, Evelina Ametova, Martin S Andersen, Jakob S Jørgensen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.01637 (`arXiv:2203.01637v1`); arXiv math.NA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source text covered**: `main_spectral.tex` (`arXiv:2203.01637`; compiled document strictly through `\end{document}` at line 327, excluding the uncompiled Appendix lines after `\end{document}`).
- **Formalized components**:
  1. Continuous Beer–Lambert attenuation and discretized Kronecker-diagonal forward model, connected by an explicit piecewise-constant spatial discretization theorem (`beerLambertIntensity_piecewiseConst_eq_discreteForwardModel`) and log-sinogram flat-field perturbation analysis (`neg_log_div_discreteForwardModel_perturbed`).
  2. Vertical flat-field stacking, unstacking equivalences, and the conventional Kronecker averaging estimator $\hat{Z} = \frac{1}{s}(\mathbf{1}_s^T \otimes I_{r \times r}) F$, together with Gram identities and $1/\sqrt{s}$ contraction bounds in both Euclidean operator norm and Frobenius norm.
  3. Full SVD rank-$l$ truncation $F^l = \sum_{i=1}^l \sigma_i U_i V_i^T$, residual factorizations, rank bounds, Eckart–Young–Mirsky global optimality in both the Euclidean operator norm (`eckartYoungMirsky_l2_opNorm_opt`) and the Frobenius norm (`eckartYoungMirsky_frobenius_opt`), spectral-gap bridges to tolerance-truncated and rank-truncated SVD, exact spectral- and Frobenius-norm relative approximation error identities, and a positive rank-2 counterexample to the Frobenius-norm expression in Eq. (6).
  4. The low-rank flat-field estimator $\hat{Z} = \frac{1}{s}(\mathbf{1}_s^T \otimes I_{r \times r}) F^l$, $1/\sqrt{s}$ contraction bounds relative to `flatFieldMean`, exact rank-1 separable recovery (`lowRankFlatFieldEst_rankOne_separable`), sinogram error bridges (`neg_log_div_discreteForwardModel_lowRank`, `neg_log_div_discreteForwardModel_lowRank_separable`), and positive `s = 8` / `s = 1` denoising witnesses.
  5. SVD operation-count scaling $\min(rs, m)^2 \max(rs, m)$ (Section 2.1), the neutron CT experimental dimension record `SpectralCTDimensions` and parameter checks from Table 1, and the channel-wise relative difference metric `RD(k)` with extremal/median channel existence and a 339-channel non-vacuity witness.
- **Outside formalization scope**: Empirical IMAT neutron CT measurement datasets, experimental figures and CNR summary tables, the ROI-based contrast-to-noise ratio (CNR) metric in Section 4.1 (which cites external definitions without giving a closed-form formula in the paper), and external numerical software pipelines (`AIR TOOLS II` Hann-filtered FBP, MATLAB WLS-TV, Wavelet-Fourier `WF`, and sorting/NLM `NLM` preprocessing).

## Module Structure & Source Mapping

| Module | Source sections / labels | Key declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2203_01637.lean` | Umbrella re-export (`arXiv:2203.01637`) | Public imports of all four paper modules |
| `Papers/arxiv_2203_01637/ForwardModel.lean` | Section 2, ,  | `lineSegmentIntegral`, `beerLambertIntensity`, `vecKronecker`, `discreteForwardModel`, `discreteForwardModelFlat`, `piecewiseConstAttenuation`, `raySystemMatrix`, `beerLambertIntensity_piecewiseConst_eq_discreteForwardModel`, `neg_log_div_discreteForwardModel_perturbed`, `exists_beerLambert_discrete_witness` |
| `Papers/arxiv_2203_01637/FlatFieldStacking.lean` | Section 2,  | `stackFlatFields`, `stackFlatFieldsFlat`, `unstackFlatFields`, `stackFlatFieldsLinearEquiv`, `flatFieldMean`, `kronMeanMatrix`, `kronMeanMatrixFlat`, `flatFieldMean_eq_kronMeanMatrixFlat_mul_stackFlatFieldsFlat`, `l2_opNorm_kronMeanMatrixFlat_mul_le`, `frobenius_norm_kronMeanMatrixFlat_mul_le`, `exists_stackFlatFields_kronMean_witness` |
| `Papers/arxiv_2203_01637/LowRankCorrection.lean` | Section 2.1, ,  | `fullSVDTrunc`, `fullSVDSigmaTail`, `eckartYoungMirsky_l2_opNorm_opt`, `eckartYoungMirsky_frobenius_opt`, `fullSVDTrunc_eq_truncSvdTol_of_gap`, `fullSVDTrunc_eq_truncatedSVD_of_gap`, `l2_opNorm_relError_fullSVDTrunc_eq`, `frobenius_norm_relError_fullSVDTrunc_eq`, `exists_eq_approxerror_frobenius_counterexample`, `lowRankFlatFieldEstWith`, `lowRankFlatFieldEst`, `lowRankFlatFieldEst_rankOne_separable`, `neg_log_div_discreteForwardModel_lowRank_separable`, `exists_lowRankFlatFieldEst_witness` |
| `Papers/arxiv_2203_01637/MetricsAndExperiments.lean` | Section 2.1 (SVD scaling), Section 3.1, Section 4.2 | `svdComplexity`, `svdComplexity_neutron_eight`, `svdComplexity_neutron_single`, `svdComplexity_neutron_ratio`, `SpectralCTDimensions`, `neutronScanDimensions`, `neutronSingleFlatFieldDimensions`, `relativeDifference`, `channelRelativeDifference`, `relativeDifference_eq_relativeL2Error`, `exists_min_max_channelRelativeDifference`, `exists_median_channelRelativeDifference_odd`, `exists_neutronChannel_relativeDifference_witness` |

## Source Notes

One statement discrepancy between the Frobenius norm written on the left-hand side of Eq. (6) and the spectral-norm formula $\sigma_{l+1} / \sigma_1$ on the right-hand side is documented in `## Formalization Notes`, together with a compiling rank-2 counterexample and both exact norm-specific formulas.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2203_01637'
lake exe axioms --module 'Papers.arxiv_2203_01637'
```

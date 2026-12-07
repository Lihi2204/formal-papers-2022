# A 3D Positioning-Based Channel Estimation Method for RIS-Aided mmWave Communications

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *A 3D Positioning-based Channel Estimation Method for RIS-aided mmWave Communications* (`arXiv:2203.14636v3`) by Yaoshen Cui, Haifan Yin, Li Tan, and Marco Di Renzo.

## Formalization Notes

All notes below refer specifically to the compiled source `bare_jrnl.tex` of `arXiv:2203.14636v3` (*A 3D Positioning-based Channel Estimation Method for RIS-aided mmWave Communications*, by Yaoshen Cui, Haifan Yin, Li Tan, and Marco Di Renzo). Neither of the two main theorems (Theorem 1's positive-branch distance estimator or Theorem 2's closed-form Fisher Information Matrix and CRLB) is affected by these localized typographical discrepancies; each discrepancy is paired with a counterexample on intended-domain parameters in `Papers/arxiv_2203_14636/SourceErrata.lean` alongside the amended statement.

### 1. Index set in $\partial J / \partial z$ (Section III-C, Proof of Theorem 1, Eq. (44), line 444)

- **Printed statement (`arXiv:2203.14636v3`)**:
  $$\frac{\partial J}{\partial z} = \sum_{m=1}^{4} \frac{2z(d_m - \hat{d}_m)}{d_m} - \sum_{m=2,4} \frac{2b(d_m - \hat{d}_m)}{d_m}.$$
- **Note**: Anchor $\bm{p}_2 = (0, a, 0)$ has $z$-coordinate $0$, while anchors $\bm{p}_3 = (0, a, b)$ and $\bm{p}_4 = (0, 0, b)$ have $z$-coordinate $b$ (`\label{eq:d-1}`–`\label{eq:d-4}`). Differentiating $J = \sum_{m=1}^4 (d_m - \hat{d}_m)^2$ with respect to $z$ therefore subtracts the terms $m = 3, 4$, not $m = 2, 4$:
  $$\frac{\partial J}{\partial z} = \sum_{m=1}^{4} \frac{2z(d_m - \hat{d}_m)}{d_m} - \sum_{m=3,4} \frac{2b(d_m - \hat{d}_m)}{d_m}.$$
  The subsequent derivation of `\label{eq:d_234}` relies on the $m = 3, 4$ index set.
- **Counterexample and formalization**: `erratum_J_diff_z_counterexample` (`SourceErrata.lean`) verifies that at $a = 1$, $b = 1$, $(x, y, z) = (1, 0, 0)$, and strictly positive measurements $\hat{d}_2 = d_2 / 2$ ($\hat{d}_m = d_m$ for $m \ne 2$), the true derivative $\frac{\partial J}{\partial z}$ equals $0$ while the printed formula evaluates to $-1$. The repaired derivative is proved in `hasDerivAt_coplanarMlObj_z` (`CoplanarLocalization.lean`).

### 2. Middle term of the ML quartic equation (Section III-C, Proof of Theorem 1, Eq. (47), lines 456–458)

- **Printed statement (`arXiv:2203.14636v3`)**:
  $$\frac{4 K_{13} d_1^4}{\hat{d}_1^2} - \frac{4 K_{13} d_1}{\hat{d}_1^3} + (K_{13} - K_{24}) d_1^2 = 0.$$
- **Note**: Substituting `\label{eq:d_234}` into $d_1^2 + d_3^2 - d_2^2 - d_4^2 = 0$ and clearing the factor $(2 d_1 - \hat{d}_1)^2$ produces the middle term $-\frac{4 K_{13} d_1^3}{\hat{d}_1}$ rather than $-\frac{4 K_{13} d_1}{\hat{d}_1^3}$ (transposed exponents $3$ and $1$). The roots `\label{eq:d1_result}` derived in the next line correspond to the corrected quartic.
- **Counterexample and formalization**: `erratum_ml_quartic_counterexample` (`SourceErrata.lean`) verifies at the exact noiseless point $(x, y, z) = (2, 0, 0)$ with $a = b = 1$ ($d_1 = \hat{d}_1 = 2$, $K_{13} = K_{24} = 10$) that the repaired quartic vanishes while the printed left-hand side equals $150 \ne 0$. The repaired quartic equivalence is proved in `ml_quartic_relation_iff` (`CoplanarLocalization.lean`).

### 3. Sign of $d_2, d_4$ for the negative-branch root $d_1^-$ (Section III-C, remark following Theorem 1, line 471)

- **Printed statement (`arXiv:2203.14636v3`)**: Following Theorem 1, the text states that if both roots $d_1^{\pm}$ are positive, the one yielding the smaller objective $J$ is selected.
- **Note**: Whenever all measured distances $\hat{d}_m$ are strictly positive, the negative-branch root $d_1^-$ always satisfies $2 d_1^- - \hat{d}_1 = -\hat{d}_1 \sqrt{K_{24} / K_{13}} < 0$ (`two_mul_mlDist1Minus_sub_neg`). Consequently, whenever $d_1^- > 0$ (which occurs whenever $K_{13} > K_{24}$), substituting $d_1^-$ into `\label{eq:d-ml-2}` and `\label{eq:d-ml-4}` yields strictly negative values $d_2^- < 0$ and $d_4^- < 0$, which cannot be Euclidean distances. The positive branch $d_1^+$ is therefore always the unique valid strictly positive solution.
- **Counterexample and formalization**: `erratum_ml_negative_branch_counterexample` (`SourceErrata.lean`) exhibits $(\hat{d}_1, \hat{d}_2, \hat{d}_3, \hat{d}_4) = (2, 1, 2, 1)$, where $d_1^+ = 3/2 > 0$ and $d_1^- = 1/2 > 0$, yet $d_2^- = d_4^- = -1/2 < 0$. The general negativity result and uniqueness of the positive branch are proved in `two_mul_mlDist1Minus_sub_neg`, `mlDist2_mlDist4_neg_of_mlDist1Minus_pos`, and `coplanar_ml_stationary_pos_iff` (`CoplanarLocalization.lean`).

### 4. Second partial derivative of $\ln P(\hat{\bm{d}} \mid \bm{p})$ (Appendix A, Eq. (63), lines 709–715)

- **Printed statement (`arXiv:2203.14636v3`)**:
  $$\frac{\partial^2 \ln P(\hat{\bm{d}} \mid \bm{p})}{\partial \bm{p}(i) \partial \bm{p}(j)} = \sum_{m=1}^M \frac{1}{\sigma_d^2} \left[ -\frac{(\bm{p}(i) - \bm{p}_m(i))(\bm{p}(j) - \bm{p}_m(j))}{d_m^2} + \frac{(\hat{d}_m - d_m)(\bm{p}(i) - \bm{p}_m(i))(\bm{p}(j) - \bm{p}_m(j))}{d_m^3} \right].$$
- **Note**: Differentiating `\label{eq:ln P}` with respect to $\bm{p}(j)$ via the quotient and product rules gives
  $$\frac{\partial^2 \ln P(\hat{\bm{d}} \mid \bm{p})}{\partial \bm{p}(i) \partial \bm{p}(j)} = \sum_{m=1}^M \frac{1}{\sigma_d^2} \left[ -\frac{(\bm{p}(i) - \bm{p}_m(i))(\bm{p}(j) - \bm{p}_m(j))}{d_m^2} - \frac{(\hat{d}_m - d_m)(\bm{p}(i) - \bm{p}_m(i))(\bm{p}(j) - \bm{p}_m(j))}{d_m^3} + \delta_{ij} \frac{\hat{d}_m - d_m}{d_m} \right].$$
  The printed formula reverses the sign on the $d_m^{-3}$ term and omits the diagonal Kronecker-delta term $+\delta_{ij}(\hat{d}_m - d_m) / d_m$. Because both terms are linear in $(\hat{d}_m - d_m)$ and $\mathbb{E}[\hat{d}_m - d_m] = 0$, the resulting Fisher Information Matrix `\label{eq:FIM}` and Theorem 2 are unaffected.
- **Counterexample and formalization**: `erratum_second_partial_log_likelihood_diag_counterexample` ($i = j = 0$ at $\bm{p} = (1, 0, 0)$, $\hat{d}_1 = 2$) and `erratum_second_partial_log_likelihood_offdiag_counterexample` ($i = 0, j = 1$ at $\bm{p} = (3, 4, 0)$, $\hat{d}_1 = 10$, isolating the sign reversal) in `SourceErrata.lean` show the printed expression disagrees with the true derivative (`-1` vs `0` and `-24/25` vs `0`). The repaired second derivative and resulting FIM expectation are proved in `hasDerivAt_partial_estDistanceLogLikelihood_coord` and `fisherInfoMatrix_eq_neg_expected_secondPartial` (`CoplanarLocalization.lean`).

### 5. Overlapping piecewise branches in the radiation pattern (Section IV, Eq. (54), lines 583–589)

- **Printed statement (`arXiv:2203.14636v3`)**:
  $$F(\vartheta, \varphi) = \begin{cases} \cos^3(\vartheta), & \vartheta \in [0, \pi/2],\ \varphi \in [0, 2\pi], \\ 0, & \vartheta \in (0, \pi/2],\ \varphi \in [0, 2\pi]. \end{cases}$$
- **Note**: The second branch domain is printed as $\vartheta \in (0, \pi/2]$ instead of the back half-space $\vartheta \in (\pi/2, \pi]$, overlapping the first branch on $(0, \pi/2]$ where $\cos^3(\vartheta) > 0$ on $(0, \pi/2)$.
- **Counterexample and formalization**: `erratum_radiation_pattern_overlap_counterexample` (`SourceErrata.lean`) verifies that at $\vartheta = \pi / 4$ and $\varphi = 0$, both printed branch conditions hold while $\cos^3(\pi / 4) \ne 0$. `cosCubedRadiationPattern` (`ChannelModel.lean`) formalizes the front-half-space support $[0, \pi / 2] \times [0, 2\pi]$ with value $0$ outside.

### 6. Factor of $K$ in the wideband SNR ratio (Section IV, Eq. (55), lines 599–601)

- **Printed statement (`arXiv:2203.14636v3`)**:
  $$\mathrm{SNR} = \frac{\|\bm{S}\tilde{\bm{w}}\|^2}{\|\bm{\eta}\|^2} = \frac{P_t \|\tilde{\bm{w}}\|^2}{\bar{\sigma}^2 K f_d}.$$
- **Note**: By Section III-B (lines 291–292), the per-subband transmit power is $\sigma_t^2 = P_t / K$ and the per-subband noise power is $\sigma_n^2 = \bar{\sigma}^2 f_d$. Hence the total signal energy across $K$ sub-bands is $\|\bm{S}\tilde{\bm{w}}\|^2 = (P_t / K) \|\tilde{\bm{w}}\|^2$, while the total $K$-subband noise energy is $\mathbb{E}[\|\bm{\eta}\|^2] = \sum_{k=1}^K \sigma_n^2 = \bar{\sigma}^2 K f_d$. Their ratio is $\frac{P_t \|\tilde{\bm{w}}\|^2}{\bar{\sigma}^2 K^2 f_d}$, which differs from the printed right-hand side $\frac{P_t \|\tilde{\bm{w}}\|^2}{\bar{\sigma}^2 K f_d}$ by a factor of $K$ whenever $K \ge 2$ (the printed right-hand side matches dividing $\|\bm{S}\tilde{\bm{w}}\|^2$ by a single sub-band's noise power $\sigma_n^2$).
- **Counterexample and formalization**: `erratum_wideband_snr_factor_K_counterexample` (`SourceErrata.lean`) verifies the $1 / 128 \ne 1$ discrepancy on Table I's $K = 128$ sub-bands. Both exact identities are proved in `DistanceEstimation.lean` (`widebandTotalSnr_eq` for total $K$-subband noise power and `widebandSnr_eq_signal_to_noise_ratio` for single-subband noise power).

## Source & Attribution

- **Title**: *A 3D Positioning-based Channel Estimation Method for RIS-aided mmWave Communications*
- **Author(s)**: Yaoshen Cui, Haifan Yin, Li Tan, Marco Di Renzo
- **Copyright**: Copyright © 2022 Yaoshen Cui, Haifan Yin, Li Tan, Marco Di Renzo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.14636 (`arXiv:2203.14636v3`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Version formalized**: `arXiv:2203.14636v3` (`bare_jrnl.tex`).
- **Mathematical scope**: All analytical definitions, channel and codebook constructions, wideband estimation formulas, Theorem 1 (closed-form coplanar maximum likelihood distance estimation), 3D UE coordinate reconstruction, Theorem 2 and Appendix A (Fisher Information Matrix and Cramér–Rao Lower Bounds, bridged to `ProbabilityTheory.gaussianReal`, `EuclideanSpace ℝ (Fin 3)`, and `PaperLib.InformationTheory.FisherInformation.Multivariate.CramerRao`), Algorithm 1 noiseless recovery, and Section IV metric identities are formalized. Empirical Monte Carlo simulation plots (Figs. 3–8 in Section IV) are outside the scope of formal proof.
- **Discrepancies**: Six minor discrepancies in displayed equations and a post-Theorem 1 root-selection remark of `arXiv:2203.14636v3` are documented with compiling intended-domain counterexamples and amended statements in `## Formalization Notes` and `Papers/arxiv_2203_14636/SourceErrata.lean`.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2203_14636` and are re-exported by `Papers/arxiv_2203_14636.lean`.

| Module | Paper Sections | Main Formalized Content |
|:--- |:--- |:--- |
| `Papers/arxiv_2203_14636/ChannelModel.lean` | Sections II, III-A, III-C, IV | RIS UPA geometry, radiation pattern $F(\vartheta, \varphi)$, reflection vector $\bm{\theta}$, BS-RIS / UE-RIS / cascaded BS-RIS-UE channels, received signal $r$, global optimality and radiation-pattern cancellation of $\check{\bm{\theta}}$, 3GPP 2D DFT RUS codebook $\tilde{\bm{\Theta}}$, active/inactive states, codeword selection, and shared-codebook pilot overhead $\tilde{N} + M = 20$. |
| `Papers/arxiv_2203_14636/DistanceEstimation.lean` | Sections III-B, IV | Wideband sub-band frequencies/wavelengths, Matrix Pencil distance estimator and exact principal-branch recovery, conventional per-subband MMSE estimator and Bochner-integral MSE optimality, JMMSE wideband estimator, positive definiteness of the regularized covariance matrix, diagonal reduction to per-subband MMSE, JMMSE error decomposition, matched-filter delay maximization, and SNR / sum-MSE / NMSE / throughput metrics. |
| `Papers/arxiv_2203_14636/CoplanarLocalization.lean` | Sections III-C, IV, Appendix A | 3D Euclidean distance bridged to `EuclideanSpace ℝ (Fin 3)`, 4-anchor rectangular geometry and general orthogonal-edge rectangle identity, Gaussian conditional likelihood $P(\hat{\bm{d}} \mid \bm{p})$, Theorem 1 stationary-point derivation on `HasDerivAt` and uniqueness of the positive branch $d_1^+$, closed-form 3D coordinate recovery, Appendix A log-likelihood first/second partial derivatives, closed-form FIM $\bm{\Psi}$, strict positive definiteness for $x \ne 0$, CRLB matrix $\bm{C} = \bm{\Psi}^{-1}$, and Table I benchmark verification. |
| `Papers/arxiv_2203_14636/CramerRaoBound.lean` | Sections III-C, IV, Appendix A | Identification of `estDistancePdf` with the product of Mathlib `ProbabilityTheory.gaussianPDFReal` densities, continuous linear score operator and Bartlett's second identity (`InformationTheory.fisherMatrix = localizationFim`), coordinate and total Cramér–Rao lower bound inequalities ($\tilde{\mathcal{C}} \le \tilde{\mathcal{M}}$), Table I product-Gaussian probability space witness, and end-to-end noiseless Algorithm 1 channel recovery. |
| `Papers/arxiv_2203_14636/SourceErrata.lean` | Sections III-C, IV, Appendix A | Compiling intended-domain counterexamples for all six discrepancies recorded in `## Formalization Notes`. |
| `Papers/arxiv_2203_14636.lean` | All | Umbrella module exporting all five leaf modules. |

# Formalization of `arXiv:2201.05488v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jan Østergaard, *"Stabilizing Error Correction Codes for Controlling LTI Systems over Erasure Channels"* (`arXiv:2201.05488v1`).

## Formalization Notes

All references below are to the compiled LaTeX source `stabilizing_codes_cdc_2021.tex` of Jan Østergaard, *"Stabilizing Error Correction Codes for Controlling LTI Systems over Erasure Channels"* (`arXiv:2201.05488v1`).

### 1. Lemma 2, Equation (16): $\|S + 1\|^2$ Printed in Place of $\|S - 1\|^2$

- **Source location**: `stabilizing_codes_cdc_2021.tex` (`arXiv:2201.05488v1`), Section IV-A, Lemma 2, Equation (16), line 406 (proof at lines 412–423, Equation (17)).
- **Note**: Equation (16) states the minimum sum-rate lower bound for a $(k, k')$ stabilizing code based on independent encodings as
  $$R_S \ge \frac{k}{2} \log_2 \left(1 + \frac{\|S + 1\|^2}{k'}\right),$$
  writing $\|S + 1\|^2$ instead of $\|S - 1\|^2$. Immediately below in the proof (lines 414–422, Equation (17)), the paper invokes the critical SNR threshold $\|S - 1\|^2$ required for stability (Section II, Equation (4) and line 282) and derives $R_S \ge \frac{k}{2} \log_2(1 + (k')^{-1}\|S - 1\|^2)$.
- **Counterexample**:
  - Consider the optimal sensitivity function `optSensitivityTwo` ($S(z) = (z - 2)/(z - 1/2)$) for an open-loop unstable pole at $z = 2$ (Section IV-B, Example 1), which satisfies $\|S - 1\|_2^2 = 3$ (`h2NormSq_optSensitivityTwo_sub_one`) and $\|S + 1\|_2^2 = 7$ (`h2NormSq_optSensitivityTwo_add_one`).
  - Realizing $S$ on the internally stable linear Gaussian system `optSensitivityTwoSystem` (`optSensitivityTwoPlant` with $P_{11} = 0$, $P_{12} = P_{21} = 1$, $P_{22}(z) = (z - 2)^{-1}$ and `optSensitivityTwoController` with $F = 1$, $L_w = 0$, $L_y = -3/2$, coding noise variance $\sigma_q^2 = 15/7$) gives $\gamma = 7.2$. For a $(4, 2)$ independent-encoding stabilizing code with per-description noise variance $\sigma^2 = 4 \sigma_q^2$, any $2$ received descriptions achieve $\mathrm{SNR} = 2 \cdot 7.2 / 4 = 3.6 > 3 = \|S - 1\|_2^2$, whereas the sum-rate is
    $$R_S = \frac{4}{2} \log_2\left(1 + \frac{7.2}{4}\right) = 2 \log_2(2.8) < 2 \log_2(4.5) = \frac{4}{2} \log_2\left(1 + \frac{\|S + 1\|_2^2}{2}\right).$$
- **Lean formalization (`Papers/arxiv_2201_05488/IndependentEncodings.lean`)**:
  - Counterexamples: `errata_lemma2_plus_one_false` (transfer-function level) and `errata_lemma2_plus_one_false_system` (full internally stable `LinearGaussianSystem` witness).
  - Amended theorems: `lemma2_min_sumRate_independent` and `lemma2_min_sumRate_system` (with $\|S - 1\|_2^2$).

### 2. Section IV-C, Equation (27): Per-Description Rate Printed as Sum-Rate $R_S$

- **Source location**: `stabilizing_codes_cdc_2021.tex` (`arXiv:2201.05488v1`), Section IV-C, Equation (27), lines 545–550 (citing Pradhan, Puri, and Ramchandran, *IEEE Trans. Inf. Theory* 50(1), pp. 47–61, January 2004).
- **Note**: Equation (27) writes
  $$R_S = \frac{1}{2k'}\log_2\left(\frac{k' + \sigma^2(1 + (k'-1)\rho)}{\sigma^2(1 - \rho)}\right) + \frac{1}{2k}\log_2\left(\frac{1 - \rho}{1 + (k-1)\rho}\right)$$
  (also carrying an extra closing parenthesis `\bigg)\bigg)` on line 548). The right-hand side is the symmetric **per-description** coding rate $R = R_S / k$ of Pradhan, Puri, and Ramchandran (2004), missing the leading factor of $k$. Without multiplying by $k$, the printed right-hand side falls strictly below Shannon's $k$-description Gaussian rate-distortion lower bound $\frac{1}{2}\log_2\bigl(1 + \frac{k}{\sigma^2(1 + (k-1)\rho)}\bigr)$ (which $R_S$ must equal when $k' = k$), fails to reduce to the independent-encoding sum-rate $\frac{k}{2}\log_2(1 + 1/\sigma^2)$ at $k' = 1, \rho = 0$ (Lemma 2), and differs by a factor of $2$ from Ozarow's 1980 two-channel Gaussian multiple-description sum-rate $\frac{1}{2}\log_2\bigl(\frac{(1+\sigma^2)^2}{\sigma^4(1-\rho^2)}\bigr)$ at $k = 2, k' = 1$.
- **Counterexample**:
  - For $k = 2$ descriptions of a standard normal source ($\sigma_v^2 = 1$) with unit-variance independent Gaussian noises ($\sigma^2 = 1, \rho = 0$), Shannon's joint $2$-description rate-distortion lower bound is $\frac{1}{2}\log_2 3 \approx 0.7925$ bits. The unscaled expression `mdPerDescRate` evaluates to $1/2 = 0.5$ bits when $k' = 1$ and $\frac{1}{4}\log_2 3 \approx 0.3962$ bits when $k' = 2$, both strictly below $\frac{1}{2}\log_2 3$.
- **Lean formalization (`Papers/arxiv_2201_05488/MultipleDescriptions.lean`)**:
  - Counterexample: `errata_eq28_missing_factor_k` (using `mdPerDescRate_two_one_one_zero`, `mdPerDescRate_two_two_one_zero`, and `shannonJointGaussianRate_two_one_zero`).
  - Amended definition and theorems: `mdSumRate k k' σSq ρ = k * mdPerDescRate k k' σSq ρ`, together with `mdSumRate_eq_shannon_of_eq` ($k' = k$), `mdSumRate_eq_indep_of_one_zero` ($k' = 1, \rho = 0$), `mdSumRate_eq_ozarow_two` ($k = 2, k' = 1$), and `mdSumRate_ge_shannon` (`shannonJointGaussianRate k σSq ρ ≤ mdSumRate k k' σSq ρ`).

### 3. Section IV, Definition 3, Equation (11): Upper Bound $\eta \le 1$ Under Negative Correlation

- **Source location**: `stabilizing_codes_cdc_2021.tex` (`arXiv:2201.05488v1`), Section IV, Definition 3, Equation (11), lines 341–348.
- **Note**: Definition 3 defines the code efficiency $\eta$ as
  $$\eta \triangleq \frac{\log_2(1 + \tilde{\gamma})}{k \log_2(1 + \hat{\gamma})}, \quad 0 \le \eta \le 1,$$
  stating $0 \le \eta \le 1$ without qualification, where $\hat{\gamma}$ is the single-description SNR and $\tilde{\gamma}$ is the combined $k$-description SNR. While $\eta \ge 0$ holds whenever $k \ge 1, \hat{\gamma} > 0, \tilde{\gamma} \ge 0$, the upper bound $\eta \le 1$ is equivalent to $1 + \tilde{\gamma} \le (1 + \hat{\gamma})^k$. This holds for independent encodings (where $\tilde{\gamma} = k\hat{\gamma}$ and $1 + k\hat{\gamma} \le (1 + \hat{\gamma})^k$ by Bernoulli's inequality), and more generally whenever the $k$ descriptions are conditionally independent given the source (by subadditivity of mutual information). For multiple-description codes with **negatively correlated** noises ($\rho < 0$, Section IV-C), however, the combined SNR $\tilde{\gamma} = \frac{k \sigma_v^2}{\sigma^2(1 + (k-1)\rho)}$ can exceed $(1 + \hat{\gamma})^k - 1$, yielding $\eta > 1$ (in that regime, $\frac{1}{2}\log_2(1 + \hat{\gamma})$ underestimates the true per-description coding rate $R_S / k$ because correlated descriptions incur excess rate above their marginal rates, as noted on lines 508–509).
- **Counterexample**:
  - Take $k = 2$, unit signal and noise variances $\sigma_v^2 = \sigma^2 = 1$, and pairwise noise correlation $\rho = -0.9 \in (-1, 0]$ (realized by a bivariate centered Gaussian noise vector $(q_0, q_1)$ with covariance matrix $\bigl(\begin{smallmatrix} 1 & -0.9 \\ -0.9 & 1 \end{smallmatrix}\bigr) \succ 0$, constructed in `exists_equicorrelated_gaussian`). Each single description has SNR $\hat{\gamma} = 1$, while the combined two-description average $\frac{1}{2}(w_0 + w_1) = v + \frac{1}{2}(q_0 + q_1)$ has noise variance $\frac{1}{2}(1 + \rho) = 0.05$ and SNR $\tilde{\gamma} = 20$. Thus
    $$\eta = \frac{\log_2(1 + 20)}{2 \log_2(1 + 1)} = \frac{\log_2 21}{2} > \frac{\log_2 16}{2} = 2 > 1$$
    (more generally, $\eta > 1$ holds for every $\rho \in (-1, -1/3)$).
- **Lean formalization (`Papers/arxiv_2201_05488/CausalCodes.lean`)**:
  - Counterexamples: `errata_efficiency_gt_one_of_neg_corr` and `errata_neg_corr_two_desc_efficiency_gt_one`.
  - Amended theorems: `codeEfficiency_nonneg`, `codeEfficiency_le_one_iff`, `codeEfficiency_le_one_of_le_pow`, and `codeEfficiency_indep_le_one`.

### 4. Section IV-A Lemma 1 (Equation (12)) & Section IV-C Lemma 5 (Equation (22)): Non-Strict Inequality $\le$ vs Strict Stabilization Threshold $>$

- **Source location**: `stabilizing_codes_cdc_2021.tex` (`arXiv:2201.05488v1`), Section IV-A, Lemma 1, Equation (12), line 374 (and proof lines 384, 392, Equations (13) and (15)), and Section IV-C, Lemma 5, Equation (22), line 516 (and proof line 525).
- **Note**: Throughout the paper (Section II line 282, Section IV line 331, Lemma 1 proof line 384 Eq. (13), Example 1 line 481, Lemma 5 proof line 525, and Section V line 580), mean-square stabilization requires the strict SNR inequality $\gamma' > \|S - 1\|^2$. In the proof of Lemma 1, line 392 (Equation (15)) derives the strict inequality
  $$\sigma^2 < \frac{\gamma k' \|L_y P_{21} S\|^2}{\|S - 1\|^2 (\gamma - \|S - 1\|^2)},$$
  but line 394 and Equation (12) (line 374) replace $<$ by $\le$, and Lemma 5 (Equation (22), line 516) similarly writes $\le$. At exact equality, every $k'$-description subset achieves $\gamma' = \|S - 1\|^2$, lying on the critical stability boundary rather than strictly above $\|S - 1\|^2$.
- **Counterexample & Lean formalization (`Papers/arxiv_2201_05488/IndependentEncodings.lean`, `MultipleDescriptions.lean`)**:
  - Boundary refutation: `errata_lemma1_boundary_eq` proves that at exact equality in Equation (12), every subset $\mathcal{I}$ of cardinality $k'$ satisfies $\mathrm{SNR}(\mathcal{I}) = \|S - 1\|_2^2$ and strict $(k, k')$ SNR-stabilization (`IsSnrStabilizingCode`) fails.
  - Amended theorems: strict sufficient conditions `lemma1_independent_stabilizing_code`, `lemma1_independent_stabilizing_code_gaussian`, and `lemma5_md_stabilizing_code` establish `IsSnrStabilizingCode` under strict inequality $<$, while `lemma1_independent_stabilizing_code_weak` and `lemma5_md_stabilizing_code_weak` establish boundary stabilization `IsSnrStabilizingCodeWeak` ($\gamma' \ge \|S - 1\|_2^2$) under non-strict inequality $\le$.

## Source & Attribution

- **Title**: *Stabilizing Error Correction Codes for Controlling LTI Systems over Erasure Channels*
- **Author(s)**: Jan Østergaard (Section on Artificial Intelligence and Sound, Department of Electronic Systems, Aalborg University)
- **Copyright**: Copyright © 2022 Jan Østergaard (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.05488 (`arXiv:2201.05488v1`, submitted 2022-01-14; arXiv cs.IT, math.IT, math.OC)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All theorems in this formalization are proved in Lean 4 under `namespace Papers.arxiv_2201_05488` using standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.

- **Formalized in full (Sections II–V analytical theory and examples)**:
  - **Section II (LTI feedback system & Hardy $\mathcal{H}_2$ foundations)**: Discrete-time rational transfer-function plants $P = \bigl(\begin{smallmatrix} P_{11} & P_{12} \\ P_{21} & P_{22} \end{smallmatrix}\bigr)$ and encoder-decoder filters $(F, L_w, L_y)$ over `RatFunc ℝ`, closed-loop well-posedness, Schur (discrete-time) stability (`IsDiscreteStable`), canonical isometric embedding into the boundary Hardy Hilbert space $\mathcal{H}_2$ (`toHardySpace`), internal stability (`IsInternallyStable`), linear Gaussian systems (`LinearGaussianSystem`), closed-loop signal-to-noise ratio $\gamma$ (Equation (4)) and output performance $\sigma_e^2$ (Equation (5)), the Szegő reproducing-kernel sensitivity lower bound $\|S - 1\|_2^2 \ge (|\alpha|^2 - 1)|S(\alpha)|^2$ for unstable poles $|\alpha| > 1$, and an explicit open-loop unstable plant and internally stabilizing controller witness for Example 1.
  - **Section III (Causal coders)**: Time-varying causal one-to-$k$ encoders $\mathcal{E}_i(y^i, s^i)$ and erasure-pattern-indexed causal decoders $\mathcal{D}_i^{\mathcal{I}^i}(y_c^{\mathcal{I}^i}, s^{\mathcal{I}^i})$ (Equations (9)–(10)), prefix-causality theorems, and a concrete delayless linear-averaging coder witness.
  - **Section IV-A & IV-B (Stabilizing codes, efficiency, independent encodings & Example 1)**: Definitions 1–4 (`LinearGaussianSystem`, `IsSnrStabilizingCode`, `codeEfficiency`, `IsIndependentEncodings` via `ProbabilityTheory.CondIndepFun`), derivation of conditional independence from mutual independence, subset-averaging Gaussianity and $1 / |\mathcal{I}|$ variance scaling, Lemmas 1–4 (Equations (12)–(20)), asymptotic efficiency $\lim_{x \to 0^+} \eta(x) = 1$, strict decreasing monotonicity of $\eta(x)$ for $k' < k$ (Figure 4), verification of the Example 1 $(4, 2)$ stabilizing code parameters at $\gamma = 7.2$, and an explicit product-Gaussian probability space witness (`indepEncodingMeasure`) inhabiting all hypotheses simultaneously on `example1LinearGaussianSystem`.
  - **Section IV-C (Multiple-description stabilizing codes & sum-rate)**: Equicorrelated noise families (`IsEquicorrelated`), $k'$-description average variance $\frac{\sigma^2}{k'}(1 + (k'-1)\rho)$ (Equation (23)), positive-definiteness of the equicorrelated covariance matrix for $-\frac{1}{k-1} < \rho < 1$, explicit jointly Gaussian construction (`exists_equicorrelated_gaussian`), Lemma 5 (Equations (22)–(26)) and strict enlargement of admissible coding noise variance over independent encodings when $\rho < 0$, and the Pradhan–Puri–Ramchandran symmetric $k$-description Gaussian sum-rate formula (Equation (27)) with specializations to Shannon's bound ($k' = k$), independent encodings ($k' = 1, \rho = 0$), and Ozarow's 1980 two-channel sum-rate ($k = 2, k' = 1$), plus the general inequality $R_{\mathrm{Shannon}} \le R_S$.
  - **Section V (Subtractively dithered quantization & simulation code parameters)**: Uniform mid-tread scalar quantizer $\mathcal{Q}_\Delta$, subtractively dithered quantization $w = \mathcal{Q}_\Delta(v + \xi) - \xi$ (Equation (28)), Zamir's uniform dither moment identities (exact zero mean and variance $\Delta^2 / 12$ independent of the source input $v$), and verification of the $(3, 2)$ independent, $(2, 1)$ independent, and $(3, 2)$ multiple-description ($\rho = -0.41$) simulation code SNR and efficiency parameters against the Example 1 stability threshold $3$.
- **Outside scope**:
  - Empirical Monte Carlo packet-loss trajectories ($10^6$-sample simulation averages plotted in Figure 5), numerical convex optimization algorithms for synthesizing optimal filters $(F, L)$ cited from Silva et al. (2016), and measured operational entropy-coder / nested-lattice index-assignment bitrates cited from Østergaard et al. (2006) and Zamir (2014).

## Section-to-Module Mapping

All modules live under `Papers/arxiv_2201_05488/` and are re-exported by `Papers/arxiv_2201_05488.lean`:

| Source Section (`stabilizing_codes_cdc_2021.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section II (Background, Eqs. (1)–(8), Fig. 2) | `LTISystem.lean` | `delayOp`, `Plant`, `Controller`, `sensitivity`, `feedbackController`, `IsWellPosed`, `closedLoop_equations_solve`, `transferEFromD_eq_feedback`, `IsProper`, `IsDiscreteStable`, `toHardySpace`, `h2NormSq`, `IsInternallyStable`, `snr_eq`, `performance_eq_transferEFromD` |
| Section III (Causal Coders, Eqs. (9)–(10)) | `CausalCodes.lean` | `ErasurePattern`, `CausalEncoder`, `CausalDecoder`, `CausalCoderSystem`, `CausalCoderSystem.encodeSeq_prefix_congr`, `CausalCoderSystem.decodeSeq_prefix_congr`, `linearAveragingCoder` |
| Section IV (Definitions 1–3, Eq. (11)) | `LTISystem.lean`, `CausalCodes.lean` | `LinearGaussianSystem`, `codingRate`, `performance`, `IsSnrStabilizingCode`, `IsSnrStabilizingCodeWeak`, `codeEfficiency`, `codeEfficiency_nonneg`, `codeEfficiency_indep_le_one`, `codeEfficiency_repetition` |
| Section IV-A (Definition 4, Lemmas 1–4, Eqs. (12)–(20)) | `IndependentEncodings.lean` | `IsIndependentEncodings`, `isIndependentEncodings_of_iIndepFun`, `hasGaussianLaw_subsetAvg`, `variance_subsetAvg_indep`, `lemma1_independent_stabilizing_code`, `lemma2_min_sumRate_independent`, `lemma2_min_sumRate_system`, `minSumRateEfficiency`, `lemma3_efficiency_eq`, `lemma3_tendsto_efficiency_one`, `lemma3_efficiency_strictAntiOn`, `lemma4_performance_ell_descriptions` |
| Section IV-B (Example 1, Eq. (21), Figs. 3–4) | `LTISystem.lean`, `IndependentEncodings.lean` | `h2NormSq_sub_one_ge_of_disk_zero`, `optSensitivityTwo`, `example1Plant`, `example1Controller`, `example1_isInternallyStable`, `example1LinearGaussianSystem`, `example1_min_rate_eq_one`, `example1_four_two_code_props`, `indepEncodingMeasure`, `example1_joint_gaussian_witness` |
| Section IV-C (Multiple Descriptions, Lemma 5, Eqs. (22)–(27)) | `MultipleDescriptions.lean` | `IsEquicorrelated`, `variance_avg_equicorrelated`, `equicorrelatedMatrix_posDef`, `exists_equicorrelated_gaussian`, `lemma5_md_stabilizing_code`, `lemma5_md_enlarges_noise_bound`, `example1_lemma5_md_stabilizing_code_witness`, `mdPerDescRate`, `mdSumRate`, `mdSumRate_eq_shannon_of_eq`, `mdSumRate_eq_indep_of_one_zero`, `mdSumRate_eq_ozarow_two`, `mdSumRate_ge_shannon` |
| Section V (Simulation Study, Eq. (28), Fig. 5) | `MultipleDescriptions.lean` | `uniformQuantizer`, `subDitherQuantize`, `subDitherError`, `subDitherError_mean_zero_uniform`, `subDitherError_variance_uniform`, `sim32Indep_isSnrStabilizingCode`, `sim32Indep_codeEfficiency_bounds`, `sim21Indep_isSnrStabilizingCode`, `sim32Md_isSnrStabilizingCode`, `sim32Md_codeEfficiency_gt` |

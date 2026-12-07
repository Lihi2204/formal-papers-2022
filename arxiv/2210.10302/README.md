# CFAR based NOMP for Line Spectral Estimation and Detection (`arXiv:2210.10302v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical model, detector design, false alarm and detection probability analysis, Newtonized Orthogonal Matching Pursuit with CFAR (NOMP-CFAR) algorithm, multiple-measurement-vector (MMV) and compressive sensing extensions, performance metrics, and 3D FMCW MIMO radar parameter-inversion equations from:

> Menghuai Xu, Jiang Zhu, Jun Fang, Ning Zhang, and Zhiwei Xu, *CFAR based NOMP for Line Spectral Estimation and Detection*, `arXiv:2210.10302v1` (2022).

## Formalization Notes

The notes below record three mathematical discrepancies in the compiled LaTeX source (`single12.tex`) of Menghuai Xu, Jiang Zhu, Jun Fang, Ning Zhang, and Zhiwei Xu, *CFAR based NOMP for Line Spectral Estimation and Detection* (`arXiv:2210.10302v1`), together with compiling Lean 4 counterexamples on genuine probability spaces and sharp amended statements.

---

### 1. Test-Reference Independence in CA-CFAR False Alarm Formulas

- **Source location (`arXiv:2210.10302v1`)**: Section III-A, Proposition 1 (eqs. (19)–(20), `single12.tex` lines 227–236) and Section III-C1 / Appendix A (eqs. (52) and (59)–(63), `single12.tex` lines 560–562 and 920–947).
- **Note**: Both Proposition 1 and the MMV false alarm derivation state exact false alarm identities assuming only the marginal distribution of the reference cells (eq. (18)). However, their proofs (eqs. (23)–(26) and eqs. (59)–(63)) condition on the random threshold $\hat{T}$ (respectively $\bar{T}$) and treat the $N$ DFT test cells $|\tilde{\mathcal{Y}}_{\tilde{\mathbf{n}}}|^2$ as independent of $\hat{T}$. When the reference window $\mathcal{T}_{\tilde{\mathbf{n}}_{\mathrm{peak}}} \subseteq \tilde{\mathcal{N}}$ is drawn from the same $N$-cell DFT spectrum as the test cells—even in configurations where eq. (18) holds without approximation—the threshold and the peak test cell are statistically coupled, so the exact false alarm probability differs from eqs. (19)–(20) and eqs. (52), (63).
- **Lean counterexamples**:
  - `Papers.arxiv_2210_10302.proposition1_marginalOnly_counterexample` (`Papers/arxiv_2210_10302/Errata.lean`): on 1D 2-point complex AWGN $\mathcal{Y} \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_2)$, using bin $0$ as a single reference cell ($N = 2$, $N_r = 1$) gives $\hat{T} = \alpha |\tilde{\mathcal{Y}}_0|^2 \sim \mathrm{Gamma}(1, 1/\alpha)$ exactly for every $\alpha > 0$, yet at $\alpha = 1$ the false alarm event $\{\hat{T} \le \max(|\tilde{\mathcal{Y}}_0|^2, |\tilde{\mathcal{Y}}_1|^2)\}$ has probability $1 \ne 2/3 = \mathrm{caFalseAlarmSum}\, 2\, 1\, 1$.
  - `Papers.arxiv_2210_10302.proposition1_sameSpectrum_half_counterexample` and `Papers.arxiv_2210_10302.proposition1_sameSpectrum_two_counterexample` (`Papers/arxiv_2210_10302/Errata.lean`): on $\mathcal{Y} \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_2)$ with the complementary DFT bin as the single reference cell, the CA-CFAR statistic $T(\mathcal{Y})$ satisfies $\mathbb{P}(T(\mathcal{Y}) \ge 1/2) = 1 \ne 5/6 = \mathrm{caFalseAlarmSum}\, 2\, 1\, (1/2)$ and $\mathbb{P}(T(\mathcal{Y}) \ge 2) = 2/3 \ne 7/15 = \mathrm{caFalseAlarmSum}\, 2\, 1\, 2$ (which also applies to the $S = 1$ MMV case via `mmvFalseAlarmIntegral_one_snapshot`).
- **Amended statements**: `Papers.arxiv_2210_10302.proposition1_caFalseAlarm` (`Papers/arxiv_2210_10302/FalseAlarmAnalysis.lean`) and `Papers.arxiv_2210_10302.mmvFalseAlarmProb_eq_mmvFalseAlarmIntegral` / `Papers.arxiv_2210_10302.mmvFalseAlarmProb_awgn_disjoint_eq_mmvFalseAlarmIntegral` (`Papers/arxiv_2210_10302/ExtensionsAndRadar.lean`), which explicitly assume independence between the test cells and reference cells.

---

### 2. OS-CFAR Threshold Density Parameterization

- **Source location (`arXiv:2210.10302v1`)**: Section III-A, Remark 3 (OS-CFAR threshold density, eq. (36), `single12.tex` lines 325–329).
- **Note**: For $\hat{T} = \alpha_{\mathrm{OS}} \tilde{\mathcal{Y}}_{(r)}$ formed from the $r$-th order statistic of $N_r$ i.i.d. $\mathrm{Exp}(1/\sigma^2)$ reference-window cell powers, eq. (36) writes
  $$p_{\hat{T}}(\hat{T}) = \frac{r}{\alpha_{\mathrm{OS}}} \binom{N}{r} \left[\mathrm{e}^{-\hat{T}/\alpha_{\mathrm{OS}}}\right]^{N - r + 1} \left[1 - \mathrm{e}^{-\hat{T}/\alpha_{\mathrm{OS}}}\right]^{r - 1},$$
  using the total DFT cell count $N$ instead of the reference-window size $N_r$ and omitting the noise variance $\sigma^2$ in the scale factor $\alpha_{\mathrm{OS}} \sigma^2$. Consequently, eq. (36) vanishes identically when $N < r \le N_r$, disagrees with the true Lebesgue PDF of $\hat{T}$ whenever $N \neq N_r$ or $\sigma^2 \neq 1$, and violates $\sigma^2$-invariance when substituted into eq. (26).
- **Lean counterexamples**:
  - `Papers.arxiv_2210_10302.osThresholdPDFReal_source_counterexample_integral` and `Papers.arxiv_2210_10302.osThresholdPDFReal_source_counterexample_sigma` (`Papers/arxiv_2210_10302/FalseAlarmAnalysis.lean`): unit-integral failure ($0 \ne 1$) for $(N, N_r, r, \alpha_{\mathrm{OS}}, \sigma^2) = (1, 2, 2, 1, 1)$ and Lebesgue density disagreement at $\sigma^2 = 4$.
  - `Papers.arxiv_2210_10302.osThresholdPDFReal_source_counterexample_Nr` and `Papers.arxiv_2210_10302.osFalseAlarmSourceIntegral_counterexample` (`Papers/arxiv_2210_10302/Errata.lean`): for $N = 4$ total cells and $N_r = 2$ reference cells ($r = 1$, $\alpha_{\mathrm{OS}} = 1$), `osThresholdPDFReal 2 1 1 1` disagrees almost everywhere on $(0, 1)$ with `osThresholdPDFReal 4 1 1 1`, and substituting the unscaled density into eq. (26) yields $\sigma^2$-dependent values ($4844/4845$ at $\sigma^2 = 4$ vs. $69/70$ at $\sigma^2 = 1$, against the true value $14/15$).
- **Amended statements**: `Papers.arxiv_2210_10302.osThresholdPDFReal`, `Papers.arxiv_2210_10302.integral_osThresholdPDFReal_eq_one`, `Papers.arxiv_2210_10302.hasPDF_osThreshold`, `Papers.arxiv_2210_10302.osFalseAlarmProb_eq_osFalseAlarmIntegral`, and `Papers.arxiv_2210_10302.osFalseAlarmIntegral_sigma_invariant` (`Papers/arxiv_2210_10302/FalseAlarmAnalysis.lean`), using $N_r$ and scale $\alpha_{\mathrm{OS}} \sigma^2$:
  $$p_{\hat{T}}(\hat{T}) = \frac{r}{\alpha_{\mathrm{OS}} \sigma^2} \binom{N_r}{r} \left[\mathrm{e}^{-\hat{T}/(\alpha_{\mathrm{OS}} \sigma^2)}\right]^{N_r - r + 1} \left[1 - \mathrm{e}^{-\hat{T}/(\alpha_{\mathrm{OS}} \sigma^2)}\right]^{r - 1} \quad (\hat{T} \ge 0).$$

---

### 3. Conditional Detection Probability Expression

- **Source location (`arXiv:2210.10302v1`)**: Section III-A, eq. (40) (`single12.tex` lines 400–404).
- **Note**: Eq. (40) writes
  $$\mathrm{P}_{\mathrm{D}}(\hat{T}) = \mathbb{P}\!\left(\left|\tilde{\mathcal{Y}}_{\hat{\mathbf{n}}}\right|^2 > \hat{T}\right) = \mathbb{P}\!\left(\frac{\left|\tilde{\mathcal{Y}}_{\hat{\mathbf{n}}}\right|^2}{\sigma^2} > \frac{2\hat{T}}{\sigma^2}\right) = Q_1\!\left(\sqrt{\frac{2 N x^2 |\beta_{\hat{\mathbf{n}}}|^2}{\sigma^2}},\, \sqrt{\frac{2\hat{T}}{\sigma^2}}\right).$$
  The second equality omits a factor of $2$ on the left-hand side (since $2|\tilde{\mathcal{Y}}_{\hat{\mathbf{n}}}|^2/\sigma^2 \sim \chi^2_2(2 N |x|^2 |\beta_{\hat{\mathbf{n}}}|^2 / \sigma^2)$), and the third equality writes $x^2$ instead of $|x|^2$ inside the square root, even though the sinusoidal amplitude $x \in \mathbb{C}$ is complex-valued (so $x^2$ can be negative or nonreal; eq. (42) immediately uses $|x|^2$).
- **Lean counterexamples**:
  - `Papers.arxiv_2210_10302.eq42_complex_sq_counterexample` (`Papers/arxiv_2210_10302/Errata.lean`): on 1D complex AWGN $\varepsilon \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_1)$ with $x = \mathrm{i}$ ($|x|^2 = 1$, $\mathrm{Re}(x^2) = -1 < 0$), $\omega_0 = 0$, $\hat{n} = 0$, and $\hat{T} = 1$, the true detection probability is $Q_1(\sqrt{2}, \sqrt{2})$, whereas using $\mathrm{Re}(x^2)$ yields $Q_1(\sqrt{-2}, \sqrt{2}) = \mathrm{e}^{-1} < Q_1(\sqrt{2}, \sqrt{2})$.
  - `Papers.arxiv_2210_10302.eq42_missing_factor_two_counterexample` (`Papers/arxiv_2210_10302/Errata.lean`): for $x = 1$, $\omega_0 = 0$, $\hat{n} = 0$, $\sigma^2 = 1$, and $\hat{T} = 1$, the unscaled event $\{|\tilde{\mathcal{Y}}_0|^2 / \sigma^2 > 2\hat{T}/\sigma^2\}$ has probability $Q_1(\sqrt{2}, \sqrt{4}) < Q_1(\sqrt{2}, \sqrt{2})$.
- **Amended statements**: `Papers.arxiv_2210_10302.condDetectionProb` and `Papers.arxiv_2210_10302.prob_normSq_gt_of_singleSinusoid` (`Papers/arxiv_2210_10302/DetectionAnalysis.lean`), establishing
  $$\mathbb{P}\!\left(\left|\tilde{\mathcal{Y}}_{\hat{\mathbf{n}}}\right|^2 > \hat{T}\right) = Q_1\!\left(\sqrt{\frac{2 N |x|^2 |\beta_{\hat{\mathbf{n}}}|^2}{\sigma^2}},\, \sqrt{\frac{2\hat{T}}{\sigma^2}}\right).$$

## Source & Attribution

- **Title**: *CFAR based NOMP for Line Spectral Estimation and Detection*
- **Author(s)**: Menghuai Xu, Jiang Zhu, Jun Fang, Ning Zhang, Zhiwei Xu
- **Copyright**: Copyright © 2022 Menghuai Xu, Jiang Zhu, Jun Fang, Ning Zhang, Zhiwei Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.10302 (`arXiv:2210.10302v1`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All formalized definitions, lemmas, and theorems are proved in Lean with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building on Mathlib, TauCeti, and the reusable first-order Marcum $Q_1$-function library (`PaperLib.Probability.MarcumQ.Basic` and `PaperLib.Probability.MarcumQ.ComplexGaussian`).

- **Formalized scope**: All mathematical definitions, unitary DFT and complex AWGN invariance theorems, CA-CFAR and OS-CFAR false alarm formulas and asymptotic/high-threshold bounds, Marcum $Q_1$ conditional and average detection probability derivations, multi-target product bounds, single- and multi-frequency least-squares optimality, spectral correlation derivatives and Newton refinement steps, greedy model-order estimation (MOE) invariants and fixed-point characterizations, MMV $\chi^2(2S)$ / $\chi^2(2SN_r)$ false alarm derivations, compressive generalized atoms, performance metrics, and 3D FMCW MIMO radar angular-frequency inversion from Sections II–V and Appendix A of `arXiv:2210.10302v1`.
- **Empirical / experimental scope**: Sections IV and V also present Monte Carlo simulation plots (Figs. 1–7) and 77 GHz TI IWR1642 millimeter-wave field radar experiments (Experiments 1–3, Figs. 8–14); those empirical simulation runs and experimental field measurements are not re-executed in Lean.

## Module Map

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Notation & Section II (Problem Setup) | [`Papers/arxiv_2210_10302/Defs.lean`](Papers/arxiv_2210_10302/Defs.lean) | `wrapAroundDist`, `steeringVec`, `SignalTensor`, `steeringTensor`, `lineSpectralTensor`, `tensorIndexEquiv`, `vectorizeTensor`, `kronSteeringVec`, `steeringMatrix`, `integratedSNR`, `perSampleSNR` |
| Section III-A (DFT, AWGN Invariance & Soft CFAR) | [`Papers/arxiv_2210_10302/DFTAndCFAR.lean`](Papers/arxiv_2210_10302/DFTAndCFAR.lean) | `normalizedDFT`, `normalizedIDFT`, `normalizedDFTMatrix`, `awgnTensorMeasure`, `hasLaw_normalizedDFT_of_awgn`, `hasLaw_normSq_normalizedDFT_of_awgn`, `peakCell`, `nompThreshold`, `caNoiseVarEst`, `cfarTestStat`, `softCFARScore`, `identDistrib_cfarTestStat_of_awgn`, `cfar_invariance_of_randomScale_awgn` |
| Section III-A (Proposition 1 & Remarks 1–3 False Alarm Analysis) | [`Papers/arxiv_2210_10302/FalseAlarmAnalysis.lean`](Papers/arxiv_2210_10302/FalseAlarmAnalysis.lean) | `caFalseAlarmIntegral`, `caFalseAlarmSum`, `caFalseAlarmIntegral_eq_caFalseAlarmSum`, `hasLaw_caThreshold`, `proposition1_caFalseAlarm`, `existsUnique_caThresholdMultiplier`, `tendsto_caFalseAlarmSum_atTop_nr`, `caFalseAlarmTermRatio_eq`, `osThresholdPDFReal`, `hasPDF_osThreshold`, `osFalseAlarmIntegral`, `osFalseAlarmIntegral_sigma_invariant` |
| Section III-A (Detection Probability Analysis) | [`Papers/arxiv_2210_10302/DetectionAnalysis.lean`](Papers/arxiv_2210_10302/DetectionAnalysis.lean) | `dftGridFreq`, `exists_dftGridFreq_wrapAroundDist_le`, `dirichletAttenuation1D`, `dirichletAttenuation`, `dirichletAttenuation1D_eq_sin_div`, `hasLaw_singleSinusoid_normalizedDFT`, `condDetectionProb`, `prob_normSq_gt_of_singleSinusoid`, `avgDetectionProb`, `integral_condDetectionProb_eq_avgDetectionProb`, `multiTargetDetectionUpperBound`, `prob_iInter_le_prod_upper` |
| Section III-B (NOMP-CFAR Algorithm & Greedy MOE) | [`Papers/arxiv_2210_10302/NOMPCFARAlgorithm.lean`](Papers/arxiv_2210_10302/NOMPCFARAlgorithm.lean) | `SpectralComponent`, `residualTensor`, `leaveOneOutResidual`, `singleFreqLSAmplitude_isMin`, `multiFreqLSSolution_isMin`, `spectralCorrelation1D_hasDerivAt`, `newtonRefineStep1D_ascent`, `cyclicRefineAndLS`, `MOEState`, `moeTransitionStep`, `runMOELoop`, `runNOMPCFAR`, `runNOMPCFAR_length_le`, `runNOMPCFAR_fixedPoint_spec`, `runNOMPCFAR_fixedPoint_witness` |
| Sections III-C, IV, V & Appendix A (MMV, Compressive, Metrics & 3D FMCW Radar) | [`Papers/arxiv_2210_10302/ExtensionsAndRadar.lean`](Papers/arxiv_2210_10302/ExtensionsAndRadar.lean) | `mmvLineSpectralTensor`, `mmvCFARTestStat`, `mmvFalseAlarmIntegral`, `mmvFalseAlarmIntegral_eq_expectation`, `mmvFalseAlarmProb_eq_mmvFalseAlarmIntegral`, `mmvFalseAlarmIntegral_one_snapshot`, `generalizedAtom`, `compressiveLineSpectralVec_eq_sum_generalizedAtom`, `isWellSeparatedFreqs`, `RadarParams`, `TargetState`, `recoverTargetState_leftInverse`, `intendedDomain_mmv_compressive_radar_witness` |
| Formalization Notes: Counterexamples & Repairs | [`Papers/arxiv_2210_10302/Errata.lean`](Papers/arxiv_2210_10302/Errata.lean) | `proposition1_marginalOnly_counterexample`, `proposition1_sameSpectrum_two_counterexample`, `osThresholdPDFReal_source_counterexample_Nr`, `osFalseAlarmSourceIntegral_counterexample`, `eq42_complex_sq_counterexample`, `eq42_missing_factor_two_counterexample`, `awgn_errata_canonical_witness` |
| Umbrella Export | [`Papers/arxiv_2210_10302.lean`](Papers/arxiv_2210_10302/) | Re-exports all modules under `Papers.arxiv_2210_10302` |

# Performance of Downlink and Uplink Integrated Sensing and Communications (ISAC) Systems

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the information-theoretic performance analysis of downlink and uplink integrated sensing and communications (ISAC) systems, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s.

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Chongjun Ouyang, Yuanwei Liu, and Hongwen Yang, *Performance of Downlink and Uplink Integrated Sensing and Communications (ISAC) Systems* (`arXiv:2202.06207v2`).

### 1. Receive- vs. Transmit-Antenna Index in the Uplink Ergodic Communication Rate Asymptotic

- **Source Location**: `arXiv:2202.06207v2`, Section IV-A, Theorem 5 (`Manuscript.tex`, lines 248–251).
- **Published Statement**:
  $$\lim_{p_{\mathrm{c}} \to \infty} \mathcal{R}_{\mathrm{u}, \mathrm{c}} = K \log_2 p_{\mathrm{c}} + \frac{1}{\ln 2} \sum_{t=0}^{K-1} \left(\sum_{a=1}^{M - t - 1} \frac{1}{a} - \mathbf{C}\right) - \frac{K}{L} \sum_{l=1}^{L} \log_2 \varrho_l^2,$$
  where $\mathbf{C}$ denotes the Euler–Mascheroni constant $\gamma$, $M$ is the number of base-station transmit antennas, $N$ is the number of base-station receive antennas, and $\mathbf{H}_{\mathrm{u}} = [\mathbf{h}_{\mathrm{u}, 1} \cdots \mathbf{h}_{\mathrm{u}, K}] \in \mathbb{C}^{N \times K}$ has independent $\mathcal{CN}(\mathbf{0}, \mathbf{I}_N)$ columns.
- **Note**: In the uplink channel $\mathbf{H}_{\mathrm{u}} \in \mathbb{C}^{N \times K}$, each user's channel vector $\mathbf{h}_{\mathrm{u}, k}$ has dimension $N$ (the number of receive antennas), not $M$ (the number of transmit antennas). Consequently, $\mathbf{H}_{\mathrm{u}}^{\mathsf{H}} \mathbf{H}_{\mathrm{u}}$ is a $K \times K$ central complex Wishart matrix with $N$ degrees of freedom (requiring $N \ge K$, as assumed in Section II), whose log-determinant expectation is
  $$\mathbb{E}\left\{\log_2 \det\left(\mathbf{H}_{\mathrm{u}}^{\mathsf{H}}\mathbf{H}_{\mathrm{u}}\right)\right\} = \frac{1}{\ln 2} \sum_{t=0}^{K-1} \left(\sum_{a=1}^{N - t - 1} \frac{1}{a} - \mathbf{C}\right).$$
  The published formula inadvertently carries over the upper summation limit $M - t - 1$ from the downlink result (Corollary 1, where $\mathbf{H}_{\mathrm{d}} \in \mathbb{C}^{M \times K}$), which differs from the true uplink limit whenever $M \ne N$. (In Section VI, the numerical simulation sets $M = N = 2$, where the two expressions coincide.)
- **Lean Counterexample (`Papers/arxiv_2202_06207/UplinkAndRateRegions.lean`)**:
  - `Papers.arxiv_2202_06207.published_theorem5_formula_false` and `Papers.arxiv_2202_06207.not_tendsto_publishedUplinkECRAsymptotic` instantiate the standing assumptions of the paper at $M = 2$, $N = 1$, $K = 1$, $L = 2$ (satisfying $1 \le K \le M$, $1 \le K \le N$, $L \ge M$, $L \ge N$), $\mathbf{R}_{\mathrm{T}} = \mathbf{I}_2 \succ \mathbf{0}$, and $\mathbf{S} = \mathbf{0}$ (so $\varrho_l^2 = 1$). For this system, $\mathcal{R}_{\mathrm{u}}(p_{\mathrm{c}}) = \log_2(1 + p_{\mathrm{c}} |h_{\mathrm{u}, 1}|^2)$ with $|h_{\mathrm{u}, 1}|^2 \sim \mathrm{Exp}(1)$, so
    $$\lim_{p_{\mathrm{c}} \to \infty} \left(\mathcal{R}_{\mathrm{u}, \mathrm{c}}(p_{\mathrm{c}}) - \log_2 p_{\mathrm{c}}\right) = -\frac{\gamma}{\ln 2},$$
    whereas the published formula evaluates to
    $$\frac{1}{\ln 2}\left(\sum_{a=1}^{1} \frac{1}{a} - \gamma\right) = \frac{1 - \gamma}{\ln 2} \ne -\frac{\gamma}{\ln 2}.$$
- **Amended Statement (`Papers/arxiv_2202_06207/UplinkAndRateRegions.lean`)**:
  - `Papers.arxiv_2202_06207.uplinkECR_sub_log_tendsto` proves that for all $1 \le K \le N$, $L \ge 1$, $\mathbf{R}_{\mathrm{T}} \in \mathbb{C}^{M \times M}$, and $\mathbf{S} \in \mathbb{C}^{M \times L}$,
    $$\lim_{p_{\mathrm{c}} \to \infty} \left(\mathcal{R}_{\mathrm{u}, \mathrm{c}}(p_{\mathrm{c}}) - K \log_2 p_{\mathrm{c}}\right) = \frac{1}{\ln 2} \sum_{t=0}^{K-1} \left(\sum_{a=1}^{N - t - 1} \frac{1}{a} - \mathbf{C}\right) - \frac{K}{L} \sum_{l=1}^{L} \log_2 \varrho_l^2.$$

## Source & Attribution

- **Title**: *Performance of Downlink and Uplink Integrated Sensing and Communications (ISAC) Systems*
- **Author(s)**: Chongjun Ouyang, Yuanwei Liu, Hongwen Yang
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2202.06207 (`arXiv:2202.06207v2`); arXiv cs.IT (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all analytical models, theorems, lemmas, corollaries, remarks, achievable rate regions, and the $2 \times 2$ benchmark instantiation of `arXiv:2202.06207v2`:

1. **System Models & Second-Order Statistics (Section II & Appendix C)**:
   - Downlink ISAC with $M$-transmit, $N$-receive base station, $K$ single-antenna communication users ($M \ge K \ge 1$, $N \ge K \ge 1$), and frame length $L$ ($L \ge M$, $L \ge N$): user received vectors $\mathbf{y}_{\mathrm{d}, k}^{\mathsf{H}} = \mathbf{h}_{\mathrm{d}, k}^{\mathsf{H}}(\mathbf{X}_{\mathrm{d}} + \mathbf{S}) + \mathbf{n}_{\mathrm{d}, k}^{\mathsf{H}}$, radar echo $\mathbf{Y}_{\mathrm{d}} = \mathbf{G}^{\mathsf{H}}(\mathbf{S} + \mathbf{X}_{\mathrm{d}}) + \mathbf{N}^{\mathsf{H}}$, power budgets, and exact interference-plus-noise covariance $\mathbb{E}[\mathbf{z}_n \mathbf{z}_n^{\mathsf{H}}] = \sigma^2 \mathbf{I}_L$ with $\sigma^2 = 1 + \mathrm{tr}(\mathbf{R}_{\mathrm{T}}\mathbf{\Sigma})$.
   - Uplink ISAC with MMSE-SIC decoding: received matrix $\mathbf{Y}_{\mathrm{u}} = \sum_{k=1}^K \mathbf{h}_{\mathrm{u}, k}\mathbf{x}_{\mathrm{u}, k}^{\mathsf{H}} + \mathbf{G}^{\mathsf{H}}\mathbf{S} + \mathbf{N}^{\mathsf{H}}$ and interference-plus-noise covariance $\mathbb{E}[\mathbf{b}_l \mathbf{b}_l^{\mathsf{H}}] = \varrho_l^2 \mathbf{I}_N$ with $\varrho_l^2 = 1 + |\mathbf{s}_l^{\mathsf{H}}\mathbf{R}_{\mathrm{T}}\mathbf{s}_l|$.
2. **Downlink Communications & Sensing (Section III & Appendices A–D)**:
   - Dirty-paper coding (DPC) sum-rate capacity $\mathcal{R}_{\mathrm{d}}$, outage probability decay $P_{\mathrm{d}} = \mathcal{O}(p_{\mathrm{c}}^{-MK})$, and exact diversity order $KM$ under common positive-definite spatial correlation $\mathbf{R}_k = \mathbf{R}$.
   - Ergodic communication rate high-SNR asymptotic $\lim_{p_{\mathrm{c}} \to \infty} (\mathcal{R}_{\mathrm{d}, \mathrm{c}} - K \log_2(p_{\mathrm{c}}/K)) = \mathbb{E}[\log_2 \det(\mathbf{H}_{\mathrm{d}}^{\mathsf{H}}\mathbf{H}_{\mathrm{d}})]$, high-SNR slope $K$, and exact i.i.d. evaluation $(\ln 2)^{-1} \sum_{t=0}^{K-1} (\sum_{a=1}^{M-t-1} a^{-1} - \gamma)$ for $\mathbf{R}_k = \mathbf{I}_M$.
   - Worst-case Gaussian sensing mutual information $\mathcal{I}_{\mathrm{d}, L} = N \log_2 \det(\mathbf{I}_L + \sigma^{-2}\mathbf{S}^{\mathsf{H}}\mathbf{R}_{\mathrm{T}}\mathbf{S})$, exact MIMO water-filling optimal waveform and rate $\mathcal{R}_{\mathrm{d}, \mathrm{s}}$, high-SNR affine approximation, and high-SNR slope $NM/L$.
   - Downlink frequency-division sensing and communications (D-FDSAC) high-SNR slopes $\alpha K$ and $(1-\alpha)NM/L$ and diversity order $KM$.
3. **Uplink Communications & Sensing (Section IV)**:
   - MMSE-SIC sum rate $\mathcal{R}_{\mathrm{u}}$, outage probability decay $P_{\mathrm{u}} = \mathcal{O}(p_{\mathrm{c}}^{-NK})$, and exact diversity order $KN$.
   - Repaired uplink ergodic communication rate asymptotic with the receive-antenna index $N - t - 1$ (alongside a compiling counterexample to the printed $M - t - 1$ expression; see `## Formalization Notes`) and high-SNR slope $K$.
   - Post-SIC uplink sensing mutual information $\mathcal{I}_{\mathrm{u}, L} = N \log_2 \det(\mathbf{I}_L + \mathbf{S}^{\mathsf{H}}\mathbf{R}_{\mathrm{T}}\mathbf{S})$, exact water-filling optimal waveform and rate $\mathcal{R}_{\mathrm{u}, \mathrm{s}}$, high-SNR affine limit, high-SNR slope $NM/L$, and U-FDSAC comparisons.
4. **Rate Regions & Numerical Benchmark (Sections V–VI)**:
   - Achievable communication-sensing rate regions for D-ISAC, U-ISAC, D-FDSAC, and U-FDSAC, downward-closedness, strict U-ISAC over U-FDSAC sensing rate dominance $\mathcal{R}_{\mathrm{u}, \mathrm{s}}^{\alpha} < \mathcal{R}_{\mathrm{u}, \mathrm{s}}$ for all $p_{\mathrm{s}} > 0$ and $\alpha \in (0, 1]$, and joint non-vacuity on the $2 \times 2$ Toeplitz benchmark ($M = 2, N = 2, L = 4, K = 2$, $(R_{\mathrm{T}})_{i,j} = 0.7^{|i-j|}$, $(R_k)_{i,j} = 0.8^{|i-j|}$).

*Note on numerical plots*: The Monte Carlo simulation curves in Section VI (Figures 1–3) are empirical visualizations of the analytical formulas above; the underlying analytical formulas, parameter instantiations, positive-definiteness of the Toeplitz correlation matrices, and analytical dominance properties are formalized directly.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2202_06207.lean`](Papers/arxiv_2202_06207/) | Top-level umbrella module exporting all project files |
| [`Papers/arxiv_2202_06207/MatrixHelpers.lean`](Papers/arxiv_2202_06207/MatrixHelpers.lean) | Complex `PosSemidef` Hadamard, trace, and Loewner bounds; DPC outer-product sandwich; MIMO water-filling optimization and high-SNR limit |
| [`Papers/arxiv_2202_06207/ComplexWishart.lean`](Papers/arxiv_2202_06207/ComplexWishart.lean) | Proper complex Gaussian column-matrix laws, isotropic domination, almost-sure full column rank, Frobenius-norm gamma laws and CDF bounds, and Schur-complement log-det expectations |
| [`Papers/arxiv_2202_06207/GaussianMI.lean`](Papers/arxiv_2202_06207/GaussianMI.lean) | Mutual information tensorization across independent pairs and closed-form mutual information for multi-antenna proper complex Gaussian channels |
| [`Papers/arxiv_2202_06207/SystemModel.lean`](Papers/arxiv_2202_06207/SystemModel.lean) | Downlink/uplink ISAC & FDSAC models, power constraints, DPC & MMSE-SIC sum rates, covariance identities, water-filling sensing rates, rate regions, and Toeplitz correlation matrices |
| [`Papers/arxiv_2202_06207/Downlink.lean`](Papers/arxiv_2202_06207/Downlink.lean) | Downlink outage probability & diversity order, ergodic rate & i.i.d. Euler-Mascheroni formula, sensing MI, water-filling SR, and D-FDSAC |
| [`Papers/arxiv_2202_06207/UplinkAndRateRegions.lean`](Papers/arxiv_2202_06207/UplinkAndRateRegions.lean) | Uplink outage probability & diversity order, repaired ergodic rate & counterexample, uplink sensing MI & SR, U-FDSAC, rate regions, and Section VI benchmark |

## Source-to-Lean Correspondence

| Source Item (`arXiv:2202.06207v2`) | Lean Declaration(s) (`namespace Papers.arxiv_2202_06207`) |
|:--- |:--- |
| Section II-A, Eqs. (1)–(2) | `downlinkUserSignal`, `downlinkSensingEcho`, `SatisfiesRadarPower`, `SatisfiesDownlinkCommPower` |
| Section II-B, Eq. (3) | `uplinkReceivedEcho`, `SatisfiesUplinkCommPower` |
| Section III-A, Eq. (4) | `powerSimplex`, `downlinkSumCRFromCols`, `downlinkSumCR`, `exists_powerSimplex_eq_downlinkSumCRFromCols` |
| Theorem 1 & Remark 1 (Downlink OP) | `downlinkOutageProb_isBigO`, `downlinkDiversityOrder` |
| Theorem 2 & Remark 2 (Downlink ECR) | `downlinkECR_sub_log_tendsto`, `downlinkECR_highSNR_slope` |
| Corollary 1 (i.i.d. Downlink ECR) | `downlinkECR_asymptotic_const_iid`, `downlinkECR_sub_log_tendsto_iid` |
| Lemma 1 & Appendix C (Downlink Sensing MI) | `downlink_interferencePlusNoise_cov`, `downlinkSensing_noise_cov`, `downlinkSensingMI_eq` |
| Theorem 3 & Remark 3 (Downlink SR, Eqs. (7)–(8)) | `downlinkMaxSR_eq_waterFilling`, `exists_downlinkWaveform_achieving_maxSR`, `downlinkMaxSR_sub_highSNR_tendsto`, `downlinkMaxSR_highSNR_slope` |
| Section III-C (D-FDSAC) | `downlinkFDSACECR_highSNR_slope`, `downlinkFDSACMaxSR_highSNR_slope`, `downlinkFDSACOutageProb_isBigO`, `downlinkFDSACDiversityOrder` |
| Section IV-A, Eqs. (9)–(10) | `varrhoSq`, `uplink_interferencePlusNoise_cov`, `uplinkSlotCR`, `uplinkSumCR` |
| Theorem 4 & Remark 4 (Uplink OP) | `uplinkOutageProb_isBigO`, `uplinkDiversityOrder` |
| Theorem 5 & Remark 5 (Uplink ECR, repaired) | `uplinkECR_sub_log_tendsto`, `uplinkECR_highSNR_slope`, `published_theorem5_formula_false` |
| Eqs. (11)–(12), Theorem 6, & Remark 6 (Uplink SR) | `uplinkSensingMI_eq`, `uplinkMaxSR_eq_waterFilling`, `uplinkMaxSR_sub_highSNR_tendsto`, `uplinkMaxSR_highSNR_slope` |
| Section IV-C & Remark 7 (U-FDSAC) | `uplinkFDSACECR_highSNR_slope`, `uplinkFDSACMaxSR_highSNR_slope`, `uplinkFDSACOutageProb_isBigO`, `uplinkFDSACDiversityOrder` |
| Section V, Eqs. (13)–(16) | `downlinkISACRateRegion`, `uplinkISACRateRegion`, `downlinkFDSACRateRegion`, `uplinkFDSACRateRegion`, `uplinkFDSACMaxSR_lt_uplinkMaxSR` |
| Section VI ($2 \times 2$ Benchmark) | `toeplitzCorrMatrix`, `posDef_toeplitzCorrMatrix_benchmark_RT`, `posDef_toeplitzCorrMatrix_benchmark_R`, `sectionVI_benchmark_joint_nonvacuity` |

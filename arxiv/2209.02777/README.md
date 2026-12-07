# Impact of Mobility on Downlink Cell-Free Massive MIMO Systems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, propositions, proofs, and information-theoretic
capacity lower bounds of **Abhinav Anand, Chandra R. Murthy, and Ribhu Chopra**, *"Impact of
Mobility on Downlink Cell-Free Massive MIMO Systems"* (`arXiv:2209.02777v1`).

## Source & Attribution

- **Title**: *Impact of Mobility on Downlink Cell-Free Massive MIMO Systems*
- **Author(s)**: Abhinav Anand, Chandra R. Murthy, Ribhu Chopra
- **Copyright**: Copyright © 2022 Abhinav Anand, Chandra R. Murthy, Ribhu Chopra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.02777 (`arXiv:2209.02777v1`); arXiv `cs.IT` (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Shared Carriers

- **Canonical Shared Carriers**: Built directly on `Mathlib`'s `MeasureTheory.Measure`,
  `ProbabilityTheory.gaussianReal`, `HasLaw`, `IndepFun`, and `iIndepFun`; `TauCeti`'s complex
  Lebesgue / Gaussian measures and log-likelihood-ratio identities; and `PaperLib`'s Bessel
  function interlacing (`Real.besselJ`), complex Gaussian Wick permanent identities
  (`ProbabilityTheory.stdRealGaussianPi`, `Matrix.permanent`), and Kullback–Leibler mutual
  information (`InformationTheory.klDiv`, `InformationTheory.mutualInfoRV`).
- **Scope**: Every mathematical definition, system-model equation, signal decomposition, Gaussian
  moment identity, closed-form SINR/SE formula, mutual-information lower bound, single-cell
  specialization identity, static (`n = 0`) specialization, and analytical structural property in
  Sections II–IV and Appendices A–C of `arXiv:2209.02777v1` is formalized inside
  `namespace Papers.arxiv_2209_02777`. Section V reports Monte Carlo numerical simulation plots
  evaluating the closed-form expressions from Sections III–IV on random geometric AP/UE drops and
  contains no additional theorems.

## Module Map

| Module | Paper Sections | Summary |
|:--- |:--- |:--- |
| `Papers/arxiv_2209_02777/SystemModel.lean` | Section II (Eqs. `(1)`–`(14)`) | Pilot books, `CellFreeNetwork`, Jakes Bessel aging (`jakesCorr`, velocity monotonicity), canonical Gaussian measure `cellFreeMeasure`, and all Section II uplink/downlink baseband signals. |
| `Papers/arxiv_2209_02777/GaussianLaw.lean` | Section II | Standard circularly symmetric complex normal law `stdComplexNormal` (`CN(0, 1)`) and joint independence of coordinate modes. |
| `Papers/arxiv_2209_02777/WickGaussian.lean` | Appendices A & B | Complex Gaussian Wick fourth-moment inner-product calculus (`IsLinearMode`, `IsPoly2Mode`, `cfInner`, `IsLinearMode.cfInner_quad_quad`). |
| `Papers/arxiv_2209_02777/ChannelCapacity.lean` | Appendices A–C | Worst-case uncorrelated additive-noise Shannon mutual-information lower bounds with and without side information (`mutualInfoRV_additive_noise_sideInfo_lower_bound`, `mutualInfoRV_additive_noise_sideInfo_condExp_lower_bound`, `mutualInfoRV_additive_noise_hardening_lower_bound`). |
| `Papers/arxiv_2209_02777/ChannelMoments.lean` | Section II, Appendix A (Eqs. `(4)`–`(6)`, `(15)`–`(16)`, `(43)`–`(46)`) | Exact covariance, unbiasedness, and MMSE orthogonality moments of `g_{mk}[0]`, `ĝ_{mk}`, `g̃_{mk}`, `z_{mk}[n]`, and per-antenna downlink pilot transmit power. |
| `Papers/arxiv_2209_02777/DownlinkTrainingMoments.lean` | Section II-B, Appendix A (Eqs. `(8)`–`(9)`, `(41)`, `(43)`, `(45)`) | Closed-form means, cross-moments, MMSE orthogonality, and variances of `d_{kk'}`, `\breve{y}_{dp, k}`, `d̂_{kk}`, `d̃_{kk}`, and `z_{kk'}[n]`. |
| `Papers/arxiv_2209_02777/DownlinkDataMoments.lean` | Section II-C (Eqs. `(10)`, `(16)`–`(17)`) | Centered effective-channel variance `integral_normSq_effChannelAt_sub_mean`, pseudo-variance `effChannelPseudoVar` (`integral_effChannelAt_sub_mean_sq`), and per-AP downlink data transmit power budget `integral_dlDataTxVec_normSq_le`. |
| `Papers/arxiv_2209_02777/CellFreeSpectralEfficiency.lean` | Section III (Proposition 1, Eqs. `(18)`–`(25)`), Appendix A (Eq. `(40)`) | Closed-form cell-free SINR/SE under downlink training (`proposition_1_cfSinrDT_eq_moments`, `proposition_1_cfSeDT_eq`) and statistical CSI, DT vs. CSI ordering, static `n = 0` limit, and Jakes mobility monotonicity. |
| `Papers/arxiv_2209_02777/CellFreeMutualInformation.lean` | Section III-B, Appendices A & C (Eqs. `(22)`–`(23)`, `(30)`–`(32)`) | Conditional uncorrelatedness and conditional second moment (`condExp_norm_sq_dlDataRx`) of effective downlink noise given `d̂_{kk}`, unconditional side-information mutual-information bound `sideInfo_rate_le_mutualInfo_dlDataRx`, Eq. `(23)` moment identity `cfSinrCSI_eq_moments`, and unconditional mutual-information bound `cfSeCSI_le_mutualInfo`. |
| `Papers/arxiv_2209_02777/CellularNetwork.lean` | Section IV, Appendix B (Eqs. `(47)`–`(55)`) | Multi-cell mMIMO network `CellularNetwork` under pilot reuse one, baseband signals and correlated-pilot / downlink-data decompositions (`cellularUlPilotProcessed_eq_decomp`, `cellularDlPilotProcessed_eq_decomp`, `cellularDataRx_eq_decomp`), canonical single-cell embedding `CellularNetwork.toCellFreeNetwork`, and BS transmit power budget. |
| `Papers/arxiv_2209_02777/CellularMoments.lean` | Section IV, Appendix B (Eqs. `(56)`–`(59)`) | Closed-form cellular effective-channel, downlink-pilot, MMSE estimation, and aged-channel second moments. |
| `Papers/arxiv_2209_02777/CellularSpectralEfficiency.lean` | Section IV, Appendices B & C (Propositions 2 & 3, Eqs. `(26)`–`(29)`, `(60)`) | Propositions 2 and 3 (`cellular_sideInfo_rate_le_mutualInfo`, `proposition_2_cellularSinrDT_eq_moments`, `proposition_2_cellularSeDT_eq`, `cellularSinrCSI_eq_moments`, `proposition_3_cellularSeCSI_le_mutualInfo`), exact single-cell specialization bridges from `CellFreeNetwork`, static `n = 0` limit, and mobility monotonicity. |
| `Papers/arxiv_2209_02777.lean` | All | Top-level umbrella re-exporting all twelve modules. |

## Key Formalized Results

1. **Proposition 1 — Cell-Free Downlink SE with Downlink Training** (`CellFreeNetwork.proposition_1_cfSinrDT_eq_moments`, `CellFreeNetwork.proposition_1_cfSeDT_eq`, Equations `(18)`–`(21)` & Appendix A Equations `(30)`–`(46)`): closed-form evaluation of desired-signal, multi-user interference, downlink MMSE estimation error, and channel-aging innovation second moments on `cellFreeMeasure`, paired with the Appendix A conditional-uncorrelatedness proof (`condExp_dlEffectiveNoise_eq_zero`, `condExp_conj_dataSym_mul_dlEffectiveNoise_eq_zero`, `condExp_conj_effChannelAt_mul_conj_dataSym_mul_dlEffectiveNoise_eq_zero`), conditional second-moment expansion (`condExp_norm_sq_dlDataRx`), and unconditional side-information Shannon capacity bound (`sideInfo_rate_le_mutualInfo_dlDataRx`, Equation `(32)`).
2. **Cell-Free Downlink SE with Statistical CSI** (`CellFreeNetwork.cfSinrCSI_eq_moments`, `CellFreeNetwork.cfSeCSI_le_mutualInfo`, Equations `(22)`–`(25)` & Appendix C): closed-form use-and-then-forget SINR/SE and unconditional Shannon mutual-information lower bound `cfSeCSI ≤ I(q_k[n]; r_{d, k}[n]) / ln 2`.
3. **Proposition 2 — Cellular Downlink SE with Downlink Training** (`CellularNetwork.cellular_sideInfo_rate_le_mutualInfo`, `CellularNetwork.proposition_2_cellularSinrDT_eq_moments`, `CellularNetwork.proposition_2_cellularSeDT_eq`, `CellularNetwork.cellularSinrDT_eq_cfSinrDT`, Equations `(26)`–`(27)` & Appendix B Equations `(47)`–`(59)`): correlated-pilot and downlink-data decompositions (`cellularDataRx_eq_decomp`), cellular side-information mutual-information bound, closed-form multi-cell SINR/SE under pilot reuse one, and exact single-cell specialization identity from `CellFreeNetwork`.
4. **Proposition 3 — Cellular Downlink SE with Statistical CSI** (`CellularNetwork.cellularSinrCSI_eq_moments`, `CellularNetwork.proposition_3_cellularSeCSI_le_mutualInfo`, `CellularNetwork.cellularSinrCSI_eq_cfSinrCSI`, Equations `(28)`–`(29)` & Appendix C Equation `(60)`): closed-form multi-cell statistical-CSI SINR/SE on explicit intra-cell and inter-cell interference carriers, exact single-cell specialization identity, and unconditional Shannon mutual-information lower bound on `cellularMeasure`.
5. **Downlink Training vs. Statistical CSI, Static Limits, and Mobility Monotonicity**: strict and non-strict SINR/SE dominance of downlink training over statistical CSI (`cfSeCSI_lt_cfSeDT`, `cellularSeCSI_lt_cellularSeDT`), exact reduction at `n = 0` to static channel-aging-free baselines (`cfSinrDT_zero`, `cfSinrCSI_zero`, `cellularSinrDT_zero`, `cellularSinrCSI_zero`), and monotonicity of SINR/SE in the squared Jakes Bessel factor `J_0(2π f_D[n])^2` and UE velocity (`jakesCorr_sq_antitone_in_velocity`, `cfSeDT_mono_jakesCorrSq`, `cfSeCSI_mono_jakesCorrSq`, `cellularSeDT_mono_jakesCorrSq`, `cellularSeCSI_mono_jakesCorrSq`).

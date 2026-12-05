# Performance Analysis of SPAD-Based Optical Wireless Communication with OFDM (`arXiv:2206.02062v1`)

Formalization under standard Lean axioms of the analytical communication model, Bussgang nonlinear distortion analysis, closed-form shot-noise variance derivation, and performance metrics in *Performance Analysis of SPAD-Based Optical Wireless Communication with OFDM* (`arXiv:2206.02062v1`).

## Source & Attribution

- **Title**: *Performance Analysis of SPAD-Based Optical Wireless Communication with OFDM*
- **Author(s)**: Shenjie Huang, Yichen Li, Cheng Chen, Mohammad Dehghani Soltani, Robert Henderson, Majid Safari, Harald Haas
- **Copyright**: Copyright © 2022 Shenjie Huang, Yichen Li, Cheng Chen, Mohammad Dehghani Soltani, Robert Henderson, Majid Safari, Harald Haas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.02062 (`arXiv:2206.02062v1`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, equations, and analytical propositions (Propositions 1–4) from Sections 2–4 of `arXiv:2206.02062v1`, together with formal verification of the analytical power-regime behaviors, joint probability-space non-vacuity witnesses, and Table I benchmark transmitter/receiver system. While Figs. 2–10 of Section 4 plot Monte Carlo simulation curves alongside analytical evaluations, all underlying analytical expressions, power-regime monotonicity and high-power asymptotics, saturation bounds and folding zero-crossing, existence of optimal symmetric clipping, $M$-QAM BER and adaptive spectral-efficiency capacity bounds, and Table I benchmark well-posedness are formally verified. Note in particular that at the saturation folding point where the Bussgang gain $\alpha(\zeta)$ changes sign (around $\overline{P}_{\mathrm{Rx}} \approx 1\,\mu\mathrm{W}$ in Section 4), $\alpha(\zeta) = 0$ gives $\gamma = 0$; strict positivity `0 < benchmarkSystemSNR ζ` is therefore proved both throughout the unsaturated operating regime ($0 < \zeta \le 5 \times 10^{-5}$) and for arbitrary $\zeta > 0$ away from the gain zero-crossing.

## Formalization Notes

None.

## Section-to-Module Map

| Source Section | Content | Lean Module |
| --- | --- | --- |
| Preliminaries & System Parameters | 1-to-1 recalls of `PaperLib` tilted Gaussian integrals, Bussgang linearization, and Gamma–Gamma fading, plus `DcoOfdmTransmitter`, `SpadReceiver`, `IsWellPosed`, and core waveform/SPAD definitions | [`Papers/arxiv-2206.02062/Defs.lean`](Papers/arxiv_2206_02062/Defs.lean) |
| Section 2.1 (Eq. (1)) | DCO-OFDM IFFT/FFT, Hermitian symmetry, real-valuedness, zero-DC sum, unit time-domain sample variance under $\sigma_X^2 = K / (K - 2)$, and Lyapunov CLT | [`Papers/arxiv-2206.02062/OfdmWaveformAndClt.lean`](Papers/arxiv_2206_02062/OfdmWaveformAndClt.lean) |
| Section 2.1 (Eqs. (2)–(6)) | Optical signal clipping, scaling/biasing uniqueness, dynamic range bounds, standard Gaussian expectation of `txOpticalSignal`, and symmetric clipping simplifications | [`Papers/arxiv-2206.02062/OpticalClippingAndPower.lean`](Papers/arxiv_2206_02062/OpticalClippingAndPower.lean) |
| Section 2.2–2.3 (Eqs. (7)–(17)) & Section 4 (Table I) | SPAD incident photon rate equivalence, FSO diffraction and Gamma–Gamma turbulence moments/mean, VLC LoS loss, PQ-SPAD array mean, variance, saturation peak, monotonicity regimes, sub-Poisson property, and Table I benchmarks | [`Papers/arxiv-2206.02062/ChannelAndSpadStats.lean`](Papers/arxiv_2206_02062/ChannelAndSpadStats.lean) |
| Section 3 (Eqs. (20)–(37), Props. 1–2) | Combined clipping + PQ-SPAD nonlinearity, Bussgang gain $\alpha$ (Prop. 1), closed-form first moment (Prop. 2), and ideal-receiver limits ($\tau_{\mathrm{d}} = 0$) | [`Papers/arxiv-2206.02062/DistortionMoments.lean`](Papers/arxiv_2206_02062/DistortionMoments.lean) |
| Section 3 (Eqs. (32), (38)–(56), Props. 3–4) | Closed-form second moment (Prop. 3), strict positivity of distortion-induced noise variance $\sigma_{w_{\mathrm{d}}}^2$, frequency-domain FFT channel decomposition, DC cancellation, and closed-form shot-noise variance $\sigma_{W_{\mathrm{s}}}^2$ (Prop. 4) | [`Papers/arxiv-2206.02062/DistortionAndShotNoise.lean`](Papers/arxiv_2206_02062/DistortionAndShotNoise.lean) |
| Section 3 (Eqs. (57)–(60)) & Section 4 (Table I, Figs. 4–10) | SDNR/SSNR/SNR harmonic relation, ideal SDNR invariance, Gaussian capacity upper bound, $M$-QAM BER, optimal symmetric clipping existence, adaptive QAM SE, and Table I benchmark system verification | [`Papers/arxiv-2206.02062/PerformanceMetricsAndCapacity.lean`](Papers/arxiv_2206_02062/PerformanceMetricsAndCapacity.lean) |
| Section 2 (Eq. (19)), Section 3 (Prop. 4) & Section 4 (Figs. 3–6, 10) | Explicit exponential-sum FFT evaluation, frequency-domain signal/distortion orthogonality, end-to-end Prop. 4 shot-noise variance, subcarrier capacity specialization, paralyzed-regime negative gain, high-power asymptotics of $\alpha$, benchmark saturation folding and gain zero-crossing, ideal SSNR/SNR strict monotonicity, adaptive QAM SE monotonicity, and joint probability-space witnesses | [`Papers/arxiv-2206.02062/OperatingRegimesAndWitnesses.lean`](Papers/arxiv_2206_02062/OperatingRegimesAndWitnesses.lean) |
| Umbrella Export | Re-exports all eight modules | [`Papers/arxiv-2206.02062.lean`](Papers/arxiv_2206_02062/) |

## Verification

- Lean 4 (`v4.36.0`) against Mathlib and TauCeti, verified with zero `sorry`s and standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).

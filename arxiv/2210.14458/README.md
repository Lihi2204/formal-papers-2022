# Joint Waveform and Passive Beamformer Design in Multi-IRS Aided Radar

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All entries below apply strictly to compiled text in `ICASSP_2023.tex` (`arXiv:2210.14458v3`).

### 1. Phase-rate coefficient $b_m$ in Theorem 1 (`ICASSP_2023.tex`, Section III, `\label{theorem1}`)

- **Source text**: In Theorem 1 (`\label{theorem1}`, `ICASSP_2023.tex`, Section III), when differentiating $\mathbf{b}_m(\theta_{ti,m})$ with $\theta_{ti,m} = \theta + \theta_m$ with respect to the scalar LoS DoA $\theta$, the scalar derivative coefficient is written as
  $$b_m = \mathrm{j}\frac{2\pi d_m}{\lambda}\cos(\theta_m).$$
- **Note**: By the chain rule applied to $\sin(\theta + \theta_m)$, the derivative of $\mathbf{b}_m(\theta + \theta_m)$ at $\theta$ multiplies by $\cos(\theta_{ti,m}) = \cos(\theta + \theta_m)$ rather than the constant $\cos(\theta_m)$. At $\theta_m = 0$ and $\theta = \pi/2$, the true derivative $\dot{\mathbf{H}}_m(\pi/2)$ and true Fisher information vanish, whereas the literal $\cos(\theta_m)$ formula yields a strictly positive Fisher information.
- **Counterexample**: `Papers.arxiv_2210_14458.theorem1_literal_counterexample` in [`FisherInformation.lean`](Papers/arxiv_2210_14458/FisherInformation.lean) constructs an explicit $M=1$, $N_r=N_t=2$, $N=2$, $N_m=2$ radar configuration with $d = d_1 = 1 > 0$, $\lambda = 2\pi > 0$, $\sigma = 1 > 0$, unit unimodular phase shifts and waveforms, $\theta_1 = 0$, and $\theta = \pi/2$, proving `(InformationTheory.fisherInfo ...).toReal = 0` while `0 < litFisher`.
- **Amended formalization**: `irsPhaseCoeff` (defined as $\mathrm{j}\frac{2\pi d_m}{\lambda}\cos(\vartheta)$ evaluated at $\vartheta = \theta + \theta_m$), `irsChannelDeriv`, `hasDerivAt_irsChannel`, `fisherInfo_eq_measureFisherInfo`, and `crlb_le_variance` in [`FisherInformation.lean`](Papers/arxiv_2210_14458/FisherInformation.lean).

### 2. Omitted scaling factors in Eq. (9) and Proposition 2 (`ICASSP_2023.tex`, Section III, `\label{eq:V_m}`, `\label{Neg_prop2}`, `\label{eq_neg10}`)

- **Source text**:
  - In Eq. (9) (`\label{eq:V_m}`, `ICASSP_2023.tex`, Section III), the IRS Jacobian block is written as
    $$\mathbf{D}_m = (\mathbf{C}_m^{\top}\mathrm{diag}(\mathbf{d}) \otimes \mathbf{C}_m^{\top}) + (\mathbf{C}_m^{\top} \otimes \mathbf{C}_m^{\top}\mathrm{diag}(\mathbf{d})).$$
  - In Proposition 2 (`\label{Neg_prop2}`, Eq. 10 `\label{eq_neg10}`, `ICASSP_2023.tex`, Section III), the quartic kernel matrix is written as
    $$\mathbf{T} = \mathbf{D}^{\mathrm{H}}\mathbf{P}^{\mathrm{H}}\mathbf{Z}^{\ast}\mathbf{P}\mathbf{D}.$$
- **Note**:
  1. Comparing Eq. (9) with $\dot{\mathbf{H}}_m$ in Theorem 1 and $\dot{\tilde{\mathbf{H}}}_m = \mathbf{D}_m \mathrm{vec}(\mathbf{V}_m)$, $\mathbf{D}_m$ omits the angular rate factor $b_m(\theta_{ti,m}) = \mathrm{j}\frac{2\pi d_m}{\lambda}\cos(\theta + \theta_m)$.
  2. Comparing the proof of Proposition 2 with Theorem 1 Eq. (5) (`\label{eq:fisher}`), the noise precision factor $\frac{2}{\sigma^2}$ is omitted from both the display and the definition of $\mathbf{T}$. With literal $\mathbf{T}$, the quartic form evaluates to $\frac{\sigma^2}{2} F_{\theta}(\boldsymbol{\nu})$ rather than $F_{\theta}(\boldsymbol{\nu})$ whenever $\sigma^2 \neq 2$.
- **Counterexamples**:
  - `Papers.arxiv_2210_14458.eq11_literal_counterexample` in [`QuadraticReformulation.lean`](Papers/arxiv_2210_14458/QuadraticReformulation.lean) proves `Matrix.vecCol (irsChannelDeriv ...) ≠ literalIrsJacobianBlock ... *ᵥ Matrix.vecCol (Matrix.vecMulVec vm vm)` on a broadside $N_t = N_m = 2$ configuration with $d = d_m = 1 > 0$, $\lambda = 2\pi > 0$, and unimodular `vm = 1`.
  - `Papers.arxiv_2210_14458.prop2_literal_counterexample` in [`QuadraticReformulation.lean`](Papers/arxiv_2210_14458/QuadraticReformulation.lean) proves `fisherInfo ... = 2 * litQuad`, `0 < litQuad`, and `fisherInfo ... ≠ litQuad` at $\sigma = 1 > 0$ even when $\mathbf{D}_m$ includes $b_m(\theta_{ti,m})$.
- **Amended formalization**: `irsJacobianBlock`, `vecCol_irsChannelDeriv_eq_mulVec`, `irsQuarticMatrix`, `fisherInfo_eq_quarticLeft`, and `fisherInfo_eq_quarticRight` in [`QuadraticReformulation.lean`](Papers/arxiv_2210_14458/QuadraticReformulation.lean).

## Source & Attribution

- **Title**: *Joint Waveform and Passive Beamformer Design in Multi-IRS-Aided Radar*
- **Author(s)**: Zahra Esmaeilbeig, Arian Eamaz, Kumar Vijay Mishra, Mojtaba Soltanalian
- **Copyright**: Copyright © 2022 Zahra Esmaeilbeig, Arian Eamaz, Kumar Vijay Mishra, Mojtaba Soltanalian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.14458 (`arXiv:2210.14458v3`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, remarks, theorems, propositions, quadratic/bi-quadratic reformulations, and algorithmic guarantees of `arXiv:2210.14458v3` (Sections II–V of `ICASSP_2023.tex`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

- The measure-theoretic Slepian–Bangs Fisher information identity and Cramér–Rao variance lower bound for circularly symmetric complex Gaussian vectors $\mathcal{CN}(\boldsymbol{\mu}(\theta), \sigma^2 \mathbf{I})$ are derived directly from quadratic-mean $L^2$ differentiability (`InformationTheory.HasScoreAt`) and `TauCeti.Probability.properComplexGaussianMeasure`.
- Statement discrepancies discovered in Theorem 1 (`\label{theorem1}`), Eq. (9) (`\label{eq:V_m}`), and Proposition 2 (`\label{Neg_prop2}`, Eq. 10 `\label{eq_neg10}`) are documented with compiling counterexamples and amended forms in `## Formalization Notes`.
- Section V numerical Monte Carlo simulation plots (Figure 1, `Images/results_v05.png`) are empirical evaluations; the formalization verifies a concrete multi-IRS configuration (`section5_multiIrs_radar_nonvacuous`) witnessing joint satisfiability of all physical, statistical, unimodularity, algorithmic monotonicity, and Fisher-information positivity requirements.

## Module Structure

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section II: Unimodular sets, steering vectors, channels, continuous/slow-time signal model (Eqs. 1–4), Remark 1 | [`SignalModel.lean`](Papers/arxiv_2210_14458/SignalModel.lean) | `unimodularVec`, `unimodularMat`, `txSteering`, `rxSteering`, `irsSteering`, `losChannel`, `irsChannel`, `fullContinuousReceivedSignal`, `nlosContinuousReceivedSignal`, `receivedVec`, `receivedMatrix`, `effectiveWaveformMat`, `channelStackMat`, `signalMeanVec`, `vecCol_receivedMatrix`, `doaShiftEquiv` |
| Section III (Eq. 6 `eq:Slepian`): Proper complex Gaussian Slepian–Bangs Fisher information and Cramér–Rao bound | [`SlepianBangs.lean`](Papers/arxiv_2210_14458/SlepianBangs.lean) | `pi_properComplexGaussianMeasure_eq`, `slepianBangs_hasScoreAt`, `slepianBangs_fisherInfo_eq`, `slepianBangs_trace_add_quad_eq`, `slepianBangs_cramerRao`, `slepianBangs_cramerRao_mse` |
| Section III: Signal law, Theorem 1 (Eq. 5), Remark 2, Proposition 1 (Eqs. 7–8), Note #1 | [`FisherInformation.lean`](Papers/arxiv_2210_14458/FisherInformation.lean) | `receivedSignalLaw`, `hasLaw_vecCol_receivedMatrix`, `hasLaw_vecCol_receivedMatrix_of_iid_cols`, `irsChannelDeriv`, `hasDerivAt_irsChannel`, `fisherInfo`, `crlb`, `fisherInfo_eq_measureFisherInfo`, `crlb_le_variance`, `crlb_le_mse`, `fisherInfo_los_eq`, `waveformQuadMatrix`, `waveformQuadMatrix_eq_smul_unscaled`, `fisherInfo_eq_waveformQuad`, `theorem1_literal_counterexample` |
| Section III: Reciprocal factorization, Eq. (9) (`eq:V_m`), Proposition 2 (Eqs. 10–11), Note #2 | [`QuadraticReformulation.lean`](Papers/arxiv_2210_14458/QuadraticReformulation.lean) | `irsReciprocalStackMat`, `irsJacobianBlock`, `vecCol_irsChannelDeriv_eq_mulVec`, `beamformerQuadLeft`, `beamformerQuadRight`, `irsQuarticMatrix`, `fisherInfo_eq_quarticLeft`, `fisherInfo_eq_quarticRight`, `eq11_literal_counterexample`, `prop2_literal_counterexample` |
| Sections III–IV: Joint objective (Eq. 12), UQP $\mathcal{P}_1$, PMLI monotonicity (Eqs. 13–14), diagonal loading, bi-quadratic & penalized UQP $\mathcal{P}_2$ (Eqs. 16–20) | [`UnimodularQuadratic.lean`](Papers/arxiv_2210_14458/UnimodularQuadratic.lean) | `unimodularBeamformer`, `jointDesignObj`, `crlb_antitone_of_jointDesignObj_le`, `uqpObj`, `pmliStep`, `uqpObj_le_uqpObj_pmliStep`, `diagLoadPosSemidef`, `diagLoadNegSemidef`, `biQuadObj`, `biQuadMatrix`, `biQuadObj_eq_biQuadMatrix`, `beamformerMaxEig`, `beamformerNegLoadedMat`, `penalizedBiQuadObj`, `beamformerPenaltyMat`, `beamformerPenaltyMaxEig`, `beamformerAugMat`, `uqpObj_beamformerAugMat` |
| Sections IV–V: Waveform PMLI (Eq. 15), UBeR Algorithm 1 (`algorithm_1`), Section V witness | [`UberAlgorithm.lean`](Papers/arxiv_2210_14458/UberAlgorithm.lean) | `waveformPmliStep`, `phaseAlignVec_smul_pos`, `waveformPmliStep_eq_unscaled`, `fisherInfo_le_waveformPmliStep`, `beamformerProjectedStep`, `beamformerProjectedStep_linear_optimal`, `penalizedBiQuadObj_le_beamformerProjectedStep`, `beamformerAugPmliStep`, `penalizedBiQuadObj_le_beamformerAugPmliStep`, `beamformerCanonicalStep`, `biQuadObj_sub_penalty_le_beamformerCanonicalStep`, `uberInnerLoop`, `uberInnerLoop_surrogate_monotone`, `uberInnerLoop_from_diag_le`, `uberOuterStep`, `uberAlgorithm`, `uberAlgorithm_mem_unimodular`, `jointDesignObj_le_uberOuterStep_waveform`, `crlb_uberOuterStep_waveform_le`, `section5_multiIrs_radar_nonvacuous` |
| Umbrella module | [`../arxiv_2210_14458.lean`](Papers/arxiv_2210_14458/) | Exports all six submodules under `Papers.arxiv_2210_14458` |

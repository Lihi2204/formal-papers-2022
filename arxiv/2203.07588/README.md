# When Cell-Free Massive MIMO Meets OTFS Modulation: The Downlink Case (`arXiv:2203.07588v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Mohammadali Mohammadi, Hien Quoc Ngo, and Michail Matthaiou**,
*"When Cell-Free Massive MIMO Meets OTFS Modulation: The Downlink Case"* (`arXiv:2203.07588v1`).

## Source & Attribution

- **Title**: *When Cell-Free Massive MIMO Meets OTFS Modulation: The Downlink Case*
- **Authors**: Mohammadali Mohammadi, Hien Quoc Ngo, and Michail Matthaiou (Centre for Wireless
  Innovation (CWI), Queen's University Belfast, U.K.)
- **Copyright**: Copyright © 2022 Mohammadali Mohammadi, Hien Quoc Ngo, and Michail Matthaiou
  (retained under the Creative Commons Attribution 4.0 International license)
- **Source**: https://arxiv.org/abs/2203.07588 (`arXiv:2203.07588v1`, submitted 14 March 2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  https://creativecommons.org/licenses/by/4.0/ (full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Pursuant to Section 5 of the Creative Commons Attribution 4.0
  International Public License (https://creativecommons.org/licenses/by/4.0/legalcode), the
  original work is provided "as-is" and "as-available", without representations or warranties of
  any kind.
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2203_07588/` (exported
  via `Papers/arxiv_2203_07588.lean`) and this `README.md` file are an AI-generated formalization
  adapted from the source preprint `arXiv:2203.07588v1` by translating and formalizing its
  mathematical definitions, signal and channel models, lemmas, theorems, and proofs in Lean 4. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All deductive definitions, delay-Doppler transform identities, SFFT complex-Gaussian noise
invariance, embedded-pilot linear MMSE channel estimation optimality and variance formulas,
Lemmas 1–4, Theorem 1, Corollary 1, Remark 1, and Section IV's analytical three-slope path-loss,
log-normal shadow-fading, thermal-noise, and equal power-control models from `arXiv:2203.07588v1`
are formalized inside `namespace Papers.arxiv_2203_07588` on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers (`Matrix.dftMatrix`, `TauCeti.Probability.properComplexGaussianMeasure`,
`ProbabilityTheory.gaussianReal`, and `Measure.pi`), with genuine Bochner-integral probabilistic
proofs and an explicit multi-AP, multi-user, multipath, fractional-Doppler intended-domain
non-vacuity witness.

The empirical Monte Carlo cumulative distribution and average throughput plots in Section IV
(Figures 1 and 2, evaluated over 200 random spatial and fading realizations) are numerical
simulations rather than deductive statements and lie outside the scope of the formalization.

## Section-to-Module Mapping

| Source Section (`arXiv:2203.07588v1`) | Lean Module | Primary Declarations (`namespace Papers.arxiv_2203_07588`) |
| :--- | :--- | :--- |
| Sections I, II, II-A (Unitary DFT on `Matrix.dftMatrix`, 2D ISFFT/SFFT, SFFT noise invariance, Heisenberg & Wigner transforms, multipath kinematics, fractional-Doppler cross-talk, Eqs. (1)–(7)) | `Papers/arxiv_2203_07588/OtfsTransforms.lean` | `dftMatrix_mul_conjTranspose`, `isfft`, `sfft`, `sfft_isfft`, `isfft_sfft`, `map_sfft_properComplexGaussian`, `heisenbergTransform`, `OtfsPath`, `uplinkReceivedTimeSignal`, `wignerTransform`, `dopplerDirichletRatio`, `ddCrossTalkAlpha`, `uplinkReceivedDDFrac` |
| Sections II-A, II-B, III (Vectorized DD path matrices $\mathbf{T}_{pq}^{(i)}$, effective channel $\mathbf{H}_{pq}$, uplink/downlink vector models, Lemmas 1–3, path-overlap coefficients $\chi, \kappa, \tilde{\kappa}$, Eqs. (8)–(9), (19), (21)) | `Papers/arxiv_2203_07588/PathMatrices.lean` | `otfsKronDft`, `otfsPermMatrix`, `otfsDopplerMatrix`, `otfsPathMatrix`, `otfsPathMatrix_mul_conjTranspose`, `conjTranspose_mul_otfsPathMatrix`, `trace_conjTranspose_mul_otfsPathMatrix` (Lemma 1); `otfsPathMatrix_mul_conjTranspose_diag_eq_zero` (Lemma 2); `norm_sum_otfsPathMatrix_mul_conjTranspose_sq_eq_one`, `sum_norm_sq_otfsPathMatrix_mul_conjTranspose_eq_one` (Lemma 3); `otfsChi`, `otfsKappa`, `otfsKappaRowL2`, `otfsChi_add_otfsKappaRowL2_eq_one`, `otfsChannelMatrix`, `uplinkReceivedVec`, `downlinkTransmitVec`, `downlinkReceivedVec` |
| Sections II-A, II-B, III (Complex & real Gaussian laws/moments, $L^2$ orthogonality, joint RV family, Eq. (23) five-term decomposition) | `Papers/arxiv_2203_07588/GaussianMoments.lean` | `complexNormalMeasure`, `integral_eq_zero_of_hasLaw_complexNormal`, `integral_sq_eq_zero_of_hasLaw_complexNormal`, `integral_norm_sq_of_hasLaw_complexNormal`, `integral_norm_pow_four_of_hasLaw_complexNormal`, `DlRvIndex`, `dlRvFamily`, `effectiveBeamformingGain`, `buGain`, `desiredSignalTerm`, `beamformingUncertaintyTerm`, `isiNormalized`, `iuiNormalized`, `downlinkReceivedVec_apply_eq_five_terms` |
| Sections II-A, IV (Embedded-pilot guard sets, probabilistic linear MMSE optimality & self-interference variance, closed-form $c_{pq,i}, \gamma_{pq,i}$, Eqs. (10)–(18); Section IV path loss, shadow fading, thermal noise, equal power control) | `Papers/arxiv_2203_07588/ChannelEstimation.lean` | `dedicatedImpulsePilotOverhead`, `fullGuardFractionalPilotOverhead`, `dopplerGuardSet`, `delayGuardSet`, `guardOverhead`, `card_product_guardSets_eq_guardOverhead`, `embeddedPilotSymbol`, `effectivePathIndicator`, `pilotReceivedObservation`, `mmseCoeffExact`, `mmseCoeffExact_orthogonality`, `mmseCoeffExact_minimizes_mse`, `integral_norm_sq_mmseEstimate`, `integral_norm_sq_mmseError`, `integral_norm_sq_selfInterference`, `selfInterferenceVarExact`, `selfInterferenceVarApprox`, `otherUserInterferenceVarApprox`, `mmseInterferenceXi`, `mmseCoeff`, `mmseCoeffExact_eq_mmseCoeff`, `mmseEstimateVar`, `mmseErrorVar`, `threeSlopePathLossDb`, `largeScaleFadingBeta`, `thermalNoisePower`, `equalPowerControl`, `sum_equalPowerControl_mul_eq_one` |
| Section III (Lemma 4 downlink AP transmit power; Theorem 1 desired signal $\mathbb{DS}_q$, fourth-order moment $\mathbb{V}_1$, beamforming uncertainty $\mathbb{BU}_q$, Eqs. (20), (22)–(23), (27)–(32)) | `Papers/arxiv_2203_07588/PowerAndSignalMoments.lean` | `apDownlinkNormalizedPower`, `apDownlinkPower`, `SatisfiesApPowerConstraint`, `integral_sum_norm_sq_downlinkTransmitVec`, `perSymbolApPowerConstraint_iff_satisfiesApPowerConstraint` (Lemma 4); `desiredSignalGain`, `integral_effectiveBeamformingGain_eq_desiredSignalGain`, `precodingMomentV1Raw`, `precodingMomentV1`, `beamformingUncertaintyVar`, `integral_norm_sq_buGain_eq_beamformingUncertaintyVar` |
| Section III (Theorem 1 ISI variance Eq. (34) and IUI variance Eq. (35)) | `Papers/arxiv_2203_07588/InterferenceMoments.lean` | `interSymbolInterferenceVarRowL2`, `interSymbolInterferenceVarLiteral`, `integral_norm_sq_isiNormalized_eq_rowL2`, `interUserInterferenceVar`, `integral_norm_sq_iuiNormalized_eq_interUserInterferenceVar` |
| Section III (Effective noise uncorrelatedness with desired signal and variance additivity after Eq. (23)) | `Papers/arxiv_2203_07588/EffectiveNoise.lean` | `effectiveNoiseTerm`, `downlinkReceivedVec_apply_eq_desired_add_effectiveNoise`, `integral_desiredSignalTerm_mul_conj_effectiveNoiseTerm_eq_zero`, `integral_norm_sq_effectiveNoiseTerm_eq_sum` |
| Sections III, IV (Theorem 1 UatF SINR & rate, unconditional collapse to Eq. (36), Corollary 1, Remark 1, equal power control, Eqs. (24)–(26), (36)) | `Papers/arxiv_2203_07588/DownlinkRate.lean` | `probDownlinkSubchannelSinr`, `probDownlinkAchievableRate`, `probDownlinkAchievableRate_eq_downlinkAchievableRateRowL2`, `probDownlinkAchievableRate_eq_downlinkAchievableRateDistinctDelays`, `downlinkAchievableRateLiteral_eq_distinctDelays`, `probDownlinkAchievableRate_eq_downlinkAchievableRateLiteral_of_distinctDelays`, `downlinkAchievableRateRowL2_invariant`, `downlinkAchievableRateLiteral_invariant_of_distinctDelays`, `perSymbolApPowerConstraint_equalPowerControl`, `downlinkAchievableRate_equalPowerControl_of_distinctDelays` |
| Sections II–IV (Canonical `Measure.pi` product space, counterexamples for Lemma 4 and Theorem 1 / Eq. (34), intended-domain non-vacuity witness) | `Papers/arxiv_2203_07588/ErrataAndWitnesses.lean` | `dlProductMeasure`, `DlGaussianProbModel`, `dlGaussianProbModel_dlProductMeasure`, `lemma4_literal_power_constraint_false`, `theorem1_eq33_literal_false`, `exists_nondegenerate_cellFreeOtfs_probabilitySpace_witness` |

## Formalization Notes

Two localized, repairable algebraic/variance discrepancies were identified in the compiled source
`ICC-2022_CameraReady.tex` (`arXiv:2203.07588v1`). Both admit
concrete product-probability-space counterexamples and sharp repairs under standard Lean axioms,
with all downstream results proved:

1. **Lemma 4 — Downlink AP transmit power constraint normalization (eqs. (20), (22)–(23),
   `ICC-2022_CameraReady.tex:506-511,566-612`, `arXiv:2203.07588v1`)**:
   - **Observation**: Each AP transmits an $MN$-dimensional conjugate-beamformed vector
     $\mathbf{x}_{d,p} = \sqrt{\rho_d}\sum_{q=1}^{K_u}\eta_{pq}^{1/2}\hat{\mathbf{H}}_{pq}^\dagger
     \mathbf{s}_q \in \mathbb{C}^{MN}$ whose covariance trace in eq. (23) contributes
     $\mathrm{tr}(\mathbf{I}_{MN}) = MN$, yielding the exact expectation
     $$\mathbb{E}\bigl\{\|\mathbf{x}_{d,p}\|^2\bigr\} = (MN)\rho_d
     \sum_{q=1}^{K_u}\sum_{i=1}^{L_{pq}} \eta_{pq}\gamma_{pq,i}$$
     rather than $\rho_d \sum_{q=1}^{K_u}\sum_{i=1}^{L_{pq}} \eta_{pq}\gamma_{pq,i}$ as written on
     line 611. Consequently, the unnormalized inequality $\mathbb{E}\{\|\mathbf{x}_{d,p}\|^2\} \le
     \rho_d$ in eq. (20) is not equivalent to $\sum_{q=1}^{K_u}\sum_{i=1}^{L_{pq}}
     \eta_{pq}\gamma_{pq,i} \le 1$ in eq. (22) whenever $MN \ge 2$.
   - **Counterexample & sharp repair**:
     - Counterexample: `Papers.arxiv_2203_07588.lemma4_literal_power_constraint_false`
       (`Papers/arxiv_2203_07588/ErrataAndWitnesses.lean`) constructs the genuine product
       probability space for $(N, M, M_a, K_u) = (2, 1, 1, 1)$ with
       $L = 1, \rho_d = 1, \beta = 2, \gamma = 1, \eta = 1$, where $\eta\gamma = 1 \le 1$ holds yet
       $\mathbb{E}\{\|\mathbf{x}_{d,0}\|^2\} = 2 > 1 = \rho_d$.
     - Sharp repair: `Papers.arxiv_2203_07588.integral_sum_norm_sq_downlinkTransmitVec` and
       `Papers.arxiv_2203_07588.perSymbolApPowerConstraint_iff_satisfiesApPowerConstraint`
       (`Papers/arxiv_2203_07588/PowerAndSignalMoments.lean`) prove the exact $MN$-scaled
       Bochner-integral identity and the sharp per-symbol average power equivalence
       $$\frac{1}{MN}\mathbb{E}\bigl\{\|\mathbf{x}_{d,p}\|^2\bigr\} \le \rho_d \iff
       \sum_{q=1}^{K_u}\sum_{i=1}^{L_{pq}} \eta_{pq}\gamma_{pq,i} \le 1.$$

2. **Theorem 1 / Eq. (34) — Inter-symbol interference (ISI) variance coefficient under overlapping
   path delays (eqs. (24), (34), `ICC-2022_CameraReady.tex:657-686,962-1048`, `arXiv:2203.07588v1`)**:
   - **Observation**: In deriving $\mathbb{E}\{|\mathbb{I}_{q,1}|^2\}$ across lines 965–1045, the
     zero-mean unit-variance independent symbols $s_{qr'}$ ($r' \neq r$) are dropped before taking
     the squared modulus, yielding the squared off-diagonal row sum
     $$\kappa_{pq,ij}(r) = \Bigl|\sum_{r' \neq r} \bigl[\mathbf{T}_{pq}^{(i)}
     (\mathbf{T}_{pq}^{(j)})^\dagger\bigr]_{(r,r')}\Bigr|^2$$
     in eq. (24) and eq. (34) instead of the exact variance factor obtained from
     $\mathbb{E}[s_{qr'}s_{qr''}^*] = \delta_{r',r''}$:
     $$\tilde{\kappa}_{pq,ij}(r) = \sum_{r' \neq r} \bigl|\bigl[\mathbf{T}_{pq}^{(i)}
     (\mathbf{T}_{pq}^{(j)})^\dagger\bigr]_{(r,r')}\bigr|^2 = 1 - \chi_{pq,ij}(r).$$
     When distinct propagation paths share the same delay tap modulo $M$ ($\ell_{pq,i} \equiv
     \ell_{pq,j} \pmod M$) with distinct fractional Dopplers, $\chi_{pq,ij}(r) + \kappa_{pq,ij}(r)
     \neq 1$ in general, so literal eq. (24) and eq. (34) differ from the exact UatF rate in
     eqs. (25)–(26).
   - **Counterexample & sharp repair**:
     - Counterexample: `Papers.arxiv_2203_07588.theorem1_eq33_literal_false`
       (`Papers/arxiv_2203_07588/ErrataAndWitnesses.lean`) exhibits a genuine product probability
       space for $(N, M, M_a, K_u) = (3, 2, 1, 1)$ with $L = 2$ same-delay paths ($\ell = 0$) and
       fractional Dopplers $\kappa_1 = -1/4, \kappa_2 = 1/4$, where $\chi = 1/9$, $\kappa = 4/9$,
       and $\tilde{\kappa} = 8/9$ on every subchannel $r$: the exact normalized ISI variance is
       $16/9$ (strictly exceeding literal eq. (34)'s $8/9$), and the exact UatF achievable rate is
       strictly less than literal eq. (24).
     - Sharp repair: Using $\tilde{\kappa}_{pq,ij}(r)$ (`otfsKappaRowL2`),
       `Papers.arxiv_2203_07588.integral_norm_sq_isiNormalized_eq_rowL2`
       (`Papers/arxiv_2203_07588/InterferenceMoments.lean`) and
       `Papers.arxiv_2203_07588.probDownlinkAchievableRate_eq_downlinkAchievableRateRowL2`
       (`Papers/arxiv_2203_07588/DownlinkRate.lean`) establish the exact probabilistic UatF
       achievable rate, which unconditionally collapses to the delay/Doppler-independent closed
       form of eq. (36) via unitarity $\chi_{pq,ij}(r) + \tilde{\kappa}_{pq,ij}(r) = 1$
       (`Papers.arxiv_2203_07588.probDownlinkAchievableRate_eq_downlinkAchievableRateDistinctDelays`).
       Under Corollary 1's pairwise distinct-delay assumption modulo $M$,
       $\kappa_{pq,ij}(r) = \tilde{\kappa}_{pq,ij}(r) = 1$, so Corollary 1
       (`Papers.arxiv_2203_07588.downlinkAchievableRateLiteral_eq_distinctDelays`) and Remark 1
       hold verbatim
       (`Papers.arxiv_2203_07588.probDownlinkAchievableRate_eq_downlinkAchievableRateLiteral_of_distinctDelays`).

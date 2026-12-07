# Optimal Phase Design for RIS Channel Estimation (`arXiv:2210.09605v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Chelsea L. Miller, Peter J. Smith, and
Pawel A. Dmochowski, *Optimal Phase Design for RIS Channel Estimation* (`arXiv:2210.09605v1`).
All definitions, lemmas, and theorems in [`Papers.arxiv_2210_09605`](Papers/arxiv_2210_09605/)
are proved strictly inside `namespace Papers.arxiv_2210_09605` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Optimal Phase Design for RIS Channel Estimation*
- **Author(s)**: Chelsea L. Miller, Peter J. Smith, Pawel A. Dmochowski
- **Copyright**: Copyright © 2022 Chelsea L. Miller, Peter J. Smith, Pawel A. Dmochowski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.09605 (`arXiv:2210.09605v1`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Coverage

- **Verified source version**: `arXiv:2210.09605v1` (`RIS_CE_mod_dft.tex`, 937 compiled lines through `\end{document}`).
- **Verification**: All declarations compile with zero `sorry` under standard Lean axioms only.
- **Formalized mathematical scope**:
  - **Section II (`SystemModel.lean`)**: cell/exclusion-zone geometry (`CellGeometry`, `benchmarkCellGeometry`), large-scale pathloss and dB shadow fading (`pathloss`, `logShadowFadingDB`), ULA/VURA steering vectors (`bsSteeringVec`, `risSteeringVecY`, `risSteeringVecZ`, `risSteeringVec`, `risSteeringVecFlat`, `risSteeringDiag`), clustered ray-based channel model with exponential cluster power decay (`clusterPower`, `subrayPower`, `clusteredChannelVec`, uniform-phase second-moment identity `integral_norm_sq_clusteredChannelVec`), Rician LoS+scattered RIS-BS channel (`losChannelBR`, `scatteredChannelBR`, `channelBR`), and end-to-end channel `totalChannel`.
  - **Section III (`VuraInterpolation.lean`, `TwoStageProtocol.lean`)**: 1-/2-/3-/$N_z$-point VURA column grouping and interpolation (`activeElementCount`, `interp1Pt`, `interp2Pt`, `interp3Pt`, `interpNzPt`, `flattenVuraEst`), Stage 1 observation matrix (`obsMatrix`, `estObsMatrix`, `errObsMatrix`), LMMSE estimator (`lmmseEstimatorMatrix`, `stage1Estimate`) and error decomposition (`scatteringError`, `noiseError`), proper complex Gaussian noise covariance via `Matrix.matrixExpectation` (`matrixExpect_noiseError_lmmse_eq_inv`, `matrixExpect_totalError_outer_eq_add`), and Stage 2 refinement/re-estimation (`stage2TotalChannelEst`, `refineWeight1`, `refineWeight2`, `reestimateWeight1`, `reestimateWeight2`).
  - **Section IV (`PartitionedGramInverse.lean`, `ErrorVarianceAnalysis.lean`)**: $2 \times 2$ partitioned Stage 1 LoS Gram blocks (`gramBlockA`, `gramBlockC`, `gramBlockD`) and two-sided block inverse (`noiseInvX11`, `noiseInvX21`, `noiseInvX22`, `noiseInvMatrix`), Schur-complement positive-definiteness bridge (`phaseSchurMatrix`, `posDef_phaseCorrMatrix_of_isUnit_estObsGram`, `schurScalar_pos_of_isUnit_estObsGram`, `inv_estObsGram_eq_smul_noiseInvMatrix`), Stage 1 pilot-count necessity (`tau1_pos_of_isUnit_estObsGram`, `nat_lt_of_isUnit_estObsGram`), unknown-scattering blocks (`scatterBlockAtilde`–`scatterBlockDtilde`), phase invariance of `scatterErrorY11`, closed form of `scatterErrorY22`, and `scatteringError_lmmse_eq_stacked_Y11_Y22`.
  - **Section V & Appendix A (`OptimalPhaseDesign.lean`, `DftTrainingComparison.lean`)**: MDFT matrix (`mdftMatrix`), orthogonality identities (`phaseSumVec_mdftMatrix`, `phaseCorrMatrix_mdftMatrix`), Stage 1 LoS Gram invertibility (`isUnit_estObsGram_mdftMatrix`), Appendix A spectral Cauchy-Schwarz trace bound (`eigenvalue_cauchy_schwarz`, `posDef_sq_card_le_re_trace_mul_re_trace_inv`, `re_trace_inv_phaseCorrMatrix_ge`), matrix-level and probabilistic LMMSE Theorem 1 (`mdft_optimal_total_error_variance`, `mdft_optimal_lmmse_total_error_covariance_trace`), augmented DFT comparison (`augDftMatrix` on canonical `Matrix.dftHadamardMatrix`, Sherman-Morrison inverse `dftCorrInv`, exact invertibility equivalence `isUnit_estObsGram_augDftMatrix_iff`, exact trace formulas `traceX11Dft`, `traceX22Dft`, strict MDFT superiority for $N \ge 2$), and intended-domain benchmark comparison (`benchmark_mdft_vs_dft_comparison`).
  - **Sections VI–VII (`OptimalRisTransmission.lean`, `SimplifiedSnrAnalysis.lean`, `PerformanceAnalysis.lean`)**: optimal single-user RIS transmission phase design (`optimalRisPhaseDiag` on canonical `ProbabilityTheory.unitPhase`, global optimality `norm_sq_totalChannel_diag_le_optimalRisPhaseDiag`), Gaussian phase-error measure (`gaussianPhaseErrorMeasure`), conditional, joint, zero-error, and clustered-channel mean SNR identities and analytical lower bounds (`integral_meanSnr_perturbedRisPhaseDiag`, `integral_joint_meanSnr_eq`, `integral_joint_meanSnr_ge_lowerBound`, `integral_joint_meanSnr_at_zero_error`, `integral_joint_meanSnr_clustered_eq`, `integral_joint_meanSnr_clustered_ge_lowerBound`), high-SNR SE drop asymptotic (`seDropApprox`, `tendsto_se_drop_atTop`), MRC SNR (`mrcSnr`, `mrcSnr_perfect_csi`), spectral efficiency (`spectralEfficiency`), NMSE factors $A_1$ and $A_2$ (`channelNmse_stage1_los_eq`, `integral_channelNmse_stage1_los_eq`, `integral_norm_sq_scattered_ris_error_eq_nmseFactorA2`, `nmseFactorA2_le_coherent_max`), MS phase error (`risPhaseErrorMS`), and Table I Scenarios 1–2 (`PropagationScenario`, `scenario1Benchmark_meanSnr_identity`, `scenario1Benchmark_joint_meanSnr_clustered_ge_lowerBound`, `scenario2Benchmark_a2_coherent_bound`).
- **Non-theorem empirical plots**: Section VII Monte Carlo simulation curves (Figs. 2–11) are empirical numerical plots rather than mathematical claims; the paper's underlying analytical metrics, scenario parameters (Table I), and high-SNR asymptotic approximations (`nmseFactorA1`, `nmseFactorA2`, `seDropApprox`, `mrcSnr`, `spectralEfficiency`, `risPhaseErrorMS`) are formalized directly.

## Module Map

| Module | Source Sections | Role |
|:--- |:--- |:--- |
| [`Papers/arxiv_2210_09605/SystemModel.lean`](Papers/arxiv_2210_09605/SystemModel.lean) | Sec. II, Eqs. (1)–(7), Fig. 1 | Geometry, pathloss, steering vectors, ray channels, Rician RIS-BS split |
| [`Papers/arxiv_2210_09605/VuraInterpolation.lean`](Papers/arxiv_2210_09605/VuraInterpolation.lean) | Sec. III-A | 1-, 2-, 3-pt (arc-length rotated parabola), and $N_z$-pt VURA interpolation |
| [`Papers/arxiv_2210_09605/TwoStageProtocol.lean`](Papers/arxiv_2210_09605/TwoStageProtocol.lean) | Sec. III, Eqs. (8)–(15) | Stage 1 LMMSE estimator, noise covariance, Stage 2 refinement |
| [`Papers/arxiv_2210_09605/PartitionedGramInverse.lean`](Papers/arxiv_2210_09605/PartitionedGramInverse.lean) | Sec. IV-A, Eqs. (16)–(22) | Partitioned Gram blocks and explicit two-sided Sherman-Morrison inverse |
| [`Papers/arxiv_2210_09605/ErrorVarianceAnalysis.lean`](Papers/arxiv_2210_09605/ErrorVarianceAnalysis.lean) | Sec. IV, Eqs. (16)–(31), App. A | Schur-complement PD bridge, rank necessity $\tau_1 > N$, noise & scattering split |
| [`Papers/arxiv_2210_09605/OptimalPhaseDesign.lean`](Papers/arxiv_2210_09605/OptimalPhaseDesign.lean) | Sec. V, App. A, Thm. 1, Eqs. (32)–(33), (45)–(46) | MDFT matrix, spectral Cauchy-Schwarz bound, Theorem 1 & LMMSE covariance optimality |
| [`Papers/arxiv_2210_09605/DftTrainingComparison.lean`](Papers/arxiv_2210_09605/DftTrainingComparison.lean) | Sec. V, Eqs. (34)–(36) | Augmented DFT design, invertibility iff, Sherman-Morrison inverse, MDFT advantage |
| [`Papers/arxiv_2210_09605/OptimalRisTransmission.lean`](Papers/arxiv_2210_09605/OptimalRisTransmission.lean) | Sec. VI Eq. (37), Sec. VII Eq. (40) | Optimal single-user RIS phases, global optimality, perturbation expansion |
| [`Papers/arxiv_2210_09605/SimplifiedSnrAnalysis.lean`](Papers/arxiv_2210_09605/SimplifiedSnrAnalysis.lean) | Sec. VI, Eqs. (38)–(39) | Gaussian phase-error measure, joint/clustered mean SNR bounds, SE drop limit |
| [`Papers/arxiv_2210_09605/PerformanceAnalysis.lean`](Papers/arxiv_2210_09605/PerformanceAnalysis.lean) | Sec. VII, Eqs. (40)–(44), Table I | MRC SNR, SE, NMSE factors $A_1, A_2$, MS phase error, Scenarios 1–2 |
| [`Papers/arxiv_2210_09605.lean`](Papers/arxiv_2210_09605/) | — | Public umbrella export |

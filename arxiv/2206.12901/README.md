# Formalization of `arxiv-2206.12901` (`nPIML`)

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization under standard Lean axioms of Pongpisit
Thanasutives, Takashi Morita, Masayuki Numao, and Ken-ichi Fukui, *Noise-aware Physics-informed
Machine Learning for Robust PDE Discovery* (`arXiv:2206.12901v5`,
`main.tex`). All declarations live in
`namespace Papers.arxiv_2206_12901`.

## Source & Attribution

- **Title**: *Noise-aware Physics-informed Machine Learning for Robust PDE Discovery*
- **Author(s)**: Pongpisit Thanasutives, Takashi Morita, Masayuki Numao, Ken-ichi Fukui
- **Copyright**: Copyright © 2022 Pongpisit Thanasutives, Takashi Morita, Masayuki Numao, Ken-ichi Fukui (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.12901 (`arXiv:2206.12901v5`); DOI: https://doi.org/10.1088/2632-2153/acb1f0; Mach. Learn.: Sci. Technol. 4 015009 (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

The formalization exports cleanly through the top-level umbrella `Papers/arxiv_2206_12901.lean`
across nine focused submodules in `namespace Papers.arxiv_2206_12901`:

1. `Papers/arxiv_2206_12901/Defs.lean`
   - Core activations (`halfTanhOne`, `componentReLU`), real-to-complex embeddings
     (`realToComplex`, `pairToComplex`), complex and hybrid network definitions
     (`ComplexAffineLayer`, `ComplexANNChain`, `ComplexANN`, `HybridComplexANN`) extending
     `PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed` and
     `Mathlib.Analysis.SpecialFunctions.Sigmoid`, canonical 5-PDE taxonomy (`CanonicalPDE`),
     derivative-order weighting (`derivativeOrderWeight`), and Section 3.2 experimental
     hyperparameters (`result.tex` lines 51–58, 72–78).
2. `Papers/arxiv_2206_12901/ComplexNetworks.lean`
   - Analytic and algebraic properties of `halfTanhOne` (including
     `halfTanhOne_eq_sigmoid_two_mul`, monotonicity, `ContDiff`, and derivatives),
     `componentReLU`, `realToComplex`, `pairToComplex`, naive complex matrix-vector expansion
     (`complexMulVec_re_im`), continuity and `ContDiff` of `ComplexAffineLayer`, `ComplexANNChain`,
     `ComplexANN`, and `HybridComplexANN`, Section 3.2 hyperparameter positivity/range bounds, and
     concrete architecture non-vacuity witnesses (`exists_nontrivial_realSolverANN`,
     `exists_nontrivial_complexANN`, `exists_nontrivial_hybridComplexSolver`).
3. `Papers/arxiv_2206_12901/SolverPreselector.lean`
   - Step (1) (`method.tex` Sections 2.1–2.2, `ALG1.tex` line 8): `SatisfiesDynamicalForm`,
     `SatisfiesComplexDynamicalForm`, `LinearDynamicalForm`, `ComplexLinearDynamicalForm`,
     `realSupLoss` / `complexReImSupLoss` (proved equal to complex `NeuralNetwork.dataLoss`),
     `atomicCandidateRow`, `atomicCandidateWeights`, `unsupLoss` / `complexUnsupLoss` (bridged to
     `NeuralNetwork.physicsLoss` with `Nf + Nr` `Fin.append` splitting), composed thresholded
     self-gated preselector (`preselectorGateRealWith`, `preselectorForwardRealWith`,
     `preselectorGateComplexWith`, `preselectorForwardComplexWith`, joint continuity, and
     inactive-column insensitivity), initialization and sharpness
     (`initThreshold_lt_candImportance`, `exists_zero_threshImportance_of_one_le_kappa`,
     `inv_card_lt_algFeatureImportance_iff`), order-weighted $L_0$ regularization over
     `EuclideanSpace.l0Norm` (`PaperLib.Optimization.SparseSphere.Basic`), smooth SL0
     relaxation over `ProbabilityTheory.unbiasedSampleVariance`
     (`PaperLib.Probability.Concentration.EmpiricalBernstein`) with strict `η`-antitonicity,
     exact `𝓝[>] 0` convergence (`tendsto_sl0L0Approx_nhdsWithin_zero`), and `ContDiffOn`,
     multi-task objectives (`multiTaskLoss`, `weightedMultiTaskLoss`), and a Cole–Hopf Burgers
     non-vacuity witness (`exists_nontrivial_burgersSolverPreselector_witness`).
4. `Papers/arxiv_2206_12901/CanonicalPDEs.lean`
   - Complex Re/Im derivative distributivity (`hasDerivAt_complex_iff`,
     `iteratedDeriv_complex_eq_re_add_im_mul_I`, nondifferentiability sharpness witness
     `not_deriv_complex_eq_of_nondiff`).
   - Canonical space-time domains (`canonicalSpatialDomain`, `canonicalTimeDomain`, KS/NLS training
     subsets), classical PDE predicates, nontrivial analytical solutions, local cutoff witnesses,
     negative non-solution witnesses, and `SatisfiesDynamicalForm` /
     `SatisfiesComplexDynamicalForm` bridges for all 5 canonical PDEs:
     - Burgers (`TauCeti.PDE.IsClassicalViscousBurgersOn`, `TauCeti.PDE.woodBurgersSol`,
       `PaperLib.Analysis.PDE.ViscousBurgers`)
     - KdV (`kdvResidual`, `IsCanonicalKdVSolutionOn`, `isCanonicalKdVSolutionOn_of_tauCeti`,
       `TauCeti.kdvSoliton`, `PaperLib.Analysis.PrioriEstimatesKortewegde.ConservationLaws`)
     - KS (`ksResidual`, `ksInitialCondition`, exact Kuramoto–Tsuzuki `ksTravelingWave`)
     - QHO (`qhoResidual`, `Real.harmonicOscillatorEigenfun`,
       `PaperLib.Analysis.SpecialFunctions.HarmonicOscillator`)
     - NLS (`nlsResidual`, exact focusing bright soliton `nlsBrightSoliton`).
5. `Papers/arxiv_2206_12901/NoiseAndMetrics.lean`
   - Biased Gaussian noise scaling (`gaussianNoiseStdScale`, `spatiotemporalNoiseSplit` over
     `ProbabilityTheory.sampleStdDev` from `PaperLib.Statistics.Nonparametric.HigherMoments`),
     `%CE` metrics (`percentCoeffError`, `meanPercentCoeffError`, `stdPercentCoeffError`), and
     concrete Burgers comparison witnesses (`burgersIPI_percentCoeffError_bounds`,
     `burgersIPI_selected_meanPercentCoeffError_lt_lambda1_zero`,
     `burgersHighNoiseDenoised_meanPercentCoeffError_lt_ablated`).
6. `Papers/arxiv_2206_12901/SparseIdentification.lean`
   - Step (2a) (`method.tex` Section 2.3, `result.tex` lines 56, 79): lex-indexed `MvPolynomial`
     polynomial feature libraries `interPoly2Monomials` ($P_2$, interaction-only) and
     `fullPoly2Monomials` (full degree `≤ 2`) with degree/constant-term/injectivity/
     `MvPolynomial.supported` theorems; guarded grid spacing `minDistinctGap` and 2D rectangular
     grid degeneracy guard `minIndexGap_rectGrid_eq_zero` (`method.tex` line 72); canonical
     column normalization reusing `Matrix.colL2Norm`, `Matrix.colL2Normalize`, and `Matrix.colL1Norm`
     (`PaperLib.Analysis.Matrix.{SparsityNorm,MatrixNormDuality,OperatorNormSchur}`) plus
     `colL2Norm_eq_groupScadNorm` (`PaperLib.Statistics.HighDimensional.ScadPenalty`) and
     `colL1Normalize`; STRidge objective and unconditional global ridge optimality via
     `ProbabilityTheory.ridgePrecision`/`ridgeMean`
     (`PaperLib.Statistics.Bayesian.RidgePrecision`); and active-support indexing counterexamples
     plus repaired `stridgeSupport` / `stridgeOrderEmb` / `selectionMatrix` /
     `effectiveCandidateMatrix`.
7. `Papers/arxiv_2206_12901/ModelSelection.lean`
   - Step (2b) (`method.tex` , , `result.tex` lines 97–139,
     `tables/lambdas_{burgers,kdv,ks,nls}.tex`): `InAgreement` equivalence API, `λ₁ = 0` and
     initialization corollaries, Burgers/NLS/KdV/KS table separation witnesses, Statsmodels BIC
     `npimlBic` bridged to `Real.bicCriterion` (exact $+ N(1 + \log(2\pi))$ offset), scale
     sensitivity (`npimlBic_solverRescale_shift`), and `bicSlope`.
8. `Papers/arxiv_2206_12901/DenoisingDFT.lean`
   - Step (3a) (`method.tex` , `result.tex` line 58): `ZMod.dft`-backed
     denoising DFT (`dftPSD`, `normalizedPSD`, `dftThreshold`, `dftThresholded`, `dftSignalRecon`,
     `dftLowPsdNoise`, `realDftNoise`) over `PaperLib.Analysis.Fourier.CyclicPlancherel` and
     `PaperLib.Analysis.Fourier.HermitianDFT` (`ZMod.invDFT_im_eq_zero_of_isHermitianFreq`)
     with Parseval energy conservation, orthogonal Pythagorean energy splitting, real-signal
     imaginary vanishing, sharp `α < 1` vs `1 ≤ α` retention dichotomy, and concrete `ZMod 4`
     witness (`exists_nontrivial_zmodFour_denoisingDFT_witness`).
9. `Papers/arxiv_2206_12901/DenoisingPINN.lean`
   - Step (3b) (`method.tex` Section 2.4, `ALG2.tex` lines 8–17, `result.tex` lines 72–79,
     203–206): double affine denoising (`affineDenoiseVar`, `betaCoordScale`, `betaClamp`,
     `denoiseSpaceTime`, `unbiasedStandardize` bridged to `ProbabilityTheory.standardizeVec`,
     `highNoiseProj` with `0.01`-std scaling); real dPINNs total loss (`dpinnTotalLoss`), Burgers
     alignment (`burgersEffectiveCandidates`), and Algorithm 2 real OLS global optimality and
     strict uniqueness via `PaperLib.Statistics.LinearModel.MultipleOLS` plus Wood Burgers
     witness (`exists_nontrivial_woodBurgers_alg2_witness`); and complex dPINNs total loss
     (`complexDpinnTotalLoss`) with Algorithm 2 complex OLS global optimality and strict uniqueness
     via `PaperLib.Statistics.LinearModel.ComplexOLS` plus QHO eigenstate witness
     (`exists_nontrivial_qho_complex_alg2_witness`).

## Source Scope & Empirical vs Formal Content

`arXiv:2206.12901` is an applied scientific machine learning manuscript whose
mathematical core comprises formal problem formulations, neural architectures,
regularization/DFT/denoising operators, Statsmodels BIC, five canonical PDE specifications, and
Definition 1, paired with empirical PyTorch training/evaluation tables
(`tables/{noise,tolerance,high_noise,lambdas_*}.tex`) and numerical diagnostic plots. The
formalization proves all exact mathematical equations, equivalences, convergence limits,
optimization characterizations, counterexamples, and symbolic/analytical PDE and table witnesses
under standard Lean axioms, without encoding floating-point stochastic optimizer trajectories
(LBFGS, MADGRAD, PCGrad, random Gaussian draws) as hypotheses.

## Non-Vacuity & Totalized-Value Guards

Concrete non-degenerate intended-domain witnesses are proved under standard Lean axioms across the
package: `exists_nontrivial_realSolverANN`, `exists_nontrivial_complexANN`,
`exists_nontrivial_hybridComplexSolver`, `exists_nontrivial_burgersSolverPreselector_witness`,
`exists_nontrivial_canonicalBurgersSolution`, `isCanonicalKdVSolution_canonicalKdVSoliton` +
`canonicalKdVSoliton_nonconstant`, `isCanonicalKSSolution_ksTravelingWave` +
`ksTravelingWave_nonconstant`, `isCanonicalQHOSolution_qhoEigenstate` +
`qhoEigenstate_zero_nontrivial`, `isCanonicalNLSSolution_nlsBrightSoliton` +
`nlsBrightSoliton_nontrivial`, local cutoff witnesses (`isCanonicalKdVSolution_cutoff_soliton`,
`isCanonicalKSSolution_cutoff_travelingWave`, `isCanonicalQHOSolution_cutoff_eigenstate`,
`isCanonicalNLSSolution_cutoff_brightSoliton`), `burgersEffectiveCandidateMatrix_eq`,
`exists_nontrivial_zmodFour_denoisingDFT_witness`, `exists_nontrivial_woodBurgers_alg2_witness`,
`exists_nontrivial_qho_complex_alg2_witness`, and agreement/precision witnesses from `result.tex`
and `tables/`.

Totalized Mathlib defaults are explicitly guarded by theorems and domain preconditions:
- Empty collocation/sample grids (`Nf = 0`, `N = 0`): `realSupLoss_zero_nf`, `unsupLoss_zero_n`,
  `candImportance_zero_n`, `dpinnTotalLoss_zero_nf`, `isMinOn_dpinnTotalLoss_zero_nf`,
  `complexDpinnTotalLoss_zero_nf`, `isMinOn_complexDpinnTotalLoss_zero_nf`.
- Zero variance / constant inputs / small cardinality:
  `sl0L0Approx_eq_zero_of_unbiasedVariance_eq_zero`, `sl0L0Approx_eq_zero_of_card_le_one`,
  `sl0L0Approx_const_one_finThree_eq_zero`, `minDistinctGap_eq_zero_of_forall_eq`,
  `normalizedPSD_eq_zero_of_unbiasedVariance_eq_zero`,
  `dftThreshold_eq_of_unbiasedVariance_eq_zero`, `unbiasedStandardize_eq_zero_of_const`.
- Zero columns, true zero coefficients, zero RSS, and equal degrees of freedom:
  `colL2Normalize_eq_zero_of_colL2Norm_eq_zero`, `colL1Normalize_eq_zero_of_colL1Norm_eq_zero`,
  `percentCoeffError_zero_true_guard`, `maxLogLikelihood_zero_rss_guard`,
  `npimlBic_zero_rss_guard`, `bicSlope_eq_zero_of_eq`.

## Formalization Notes

1. **Active STRidge support indexing (`method.tex:76–80`, `arXiv:2206.12901v5`, )**:
   Section 2.3 writes
   $$E = \{f_{i+1} \mid i \in \mathbb{N}_{\|\xi^{STR}\|_0} \land \xi^{STR}_{f_{i+1}} \neq 0\}, \quad \hat{\xi} = [\xi^{STR}_{f_1}, \dots, \xi^{STR}_{f_{|E|}}]^\top, \quad \mathcal{E} = [\boldsymbol{e}_{f_1}, \dots, \boldsymbol{e}_{f_{|E|}}],$$
   with $\mathbb{N}_{\|\xi^{STR}\|_0} = \{0, 1, \dots, \|\xi^{STR}\|_0 - 1\}$. Interpreting $f_{i+1}$
   literally as a positional coordinate index rather than an enumeration of the active support fails
   to recover the support of size $\|\xi^{STR}\|_0$:
   - Under literal 0-based positional restriction (`Papers.arxiv_2206_12901.naiveStridgeSupport`),
     `Papers.arxiv_2206_12901.errata_naiveStridgeSupport_burgers_counterexample` proves for the
     Burgers coefficient vector $\xi = [0, 0, \nu, -1, 0, 0]$ over $P_2([u, u_x, u_{xx}])$ that
     $\|\xi\|_0 = 2$ while the literal set is empty (`card = 0 ≠ 2`), dropping both active terms
     $u_{xx}$ (index `2`) and $u u_x$ (index `3`).
   - Under literal 1-based shifted positional restriction
     (`Papers.arxiv_2206_12901.naiveShiftedStridgeSupport`),
     `Papers.arxiv_2206_12901.errata_naiveShiftedStridgeSupport_zero_counterexample` proves for
     $\xi = [1, 0] \in \mathbb{R}^2$ that $\|\xi\|_0 = 1$ while the literal set is empty, dropping
     index `0`.
   - **Repair**: `Papers.arxiv_2206_12901.stridgeSupport` defines the active support directly over
     all $K$ library indices (`{ j : Fin K | ξ j ≠ 0 }`) with exact cardinality
     `Papers.arxiv_2206_12901.stridgeSupport_card_eq_l0Norm`, and
     `Papers.arxiv_2206_12901.stridgeOrderEmb` enumerates it in strictly increasing order so that
     `Papers.arxiv_2206_12901.selectionMatrix_mulVec_compactCoeff` ($\mathcal{E}\hat{\xi} = \xi$),
     `Papers.arxiv_2206_12901.effectiveCandidateMatrix_mulVec_compactCoeff`
     ($(P\mathcal{E})\hat{\xi} = P\xi$), and
     `Papers.arxiv_2206_12901.burgersEffectiveCandidateMatrix_eq` (recovering $[u_{xx}, u u_x]$)
     hold identically.

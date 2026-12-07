# Optimal Active Fault Detection in Inverter-Based Grids

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mohammad Pirani, Mehdi Hosseinzadeh, Joshua A. Taylor, and Bruno
Sinopoli, *Optimal Active Fault Detection in Inverter-Based Grids* (`arXiv:2209.06760v1`), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Optimal Active Fault Detection in Inverter-Based Grids*
- **Author(s)**: Mohammad Pirani, Mehdi Hosseinzadeh, Joshua A. Taylor, Bruno Sinopoli
- **Copyright**: Copyright © 2022 Mohammad Pirani, Mehdi Hosseinzadeh, Joshua A. Taylor, Bruno
  Sinopoli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.06760 (`arXiv:2209.06760`, pinned to `arXiv:2209.06760v1`);
  arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all mathematical modeling, multiple-model Kalman filtering, Bayesian
detection risk bounds, and active perturbation optimization results of `arXiv:2209.06760v1`,
together with the steady-state voltage attenuation and harmonic-injection comparison analyses of
Section IV, organized into ten focused submodules under `Papers/arxiv_2209_06760/`:

1. **Inverter Modeling and State-Space Realizations (`Defs`, `InverterControl`, `InverterModel`)**:
   - Three-phase balanced distributed generator (DG) circuit and cascaded outer-voltage /
     inner-current PI parameters (`InverterCircuit`, `InverterCircuit.IsPhysical`,
     `paperInverterCircuit`).
   - Continuous-time PI integral dynamics (`piIntegral`, `piController`, `hasDerivAt_piIntegral`),
     amplitude-invariant Park transformation `parkMatrixDQ` and right inverse `parkRightInvABC`
     (`parkMatrixDQ_mul_parkRightInvABC`, `hasDerivAt_parkMatrixDQ_mulVec`), transformation from
     three-phase $abc$ inductor dynamics to coupled $dq$ dynamics
     (`isCoupledDQCurrentDynamics_of_threePhase`), and feedforward $\omega L_1$ decoupling
     (`decouplingControlDQ`, `isDecoupledDQCurrentDynamics_of_decouplingControlDQ`).
   - Kronecker-product two-axis state-space realizations $I_2 \otimes A_h$, $I_2 \otimes B_h$, $C_h$
     (fault-free, $\mathbb{R}^6$) and $I_2 \otimes A_f$, $I_2 \otimes B_f$, $C_f$ (faulty FCL
     mode, $\mathbb{R}^4$), exact equivalence with the physical cascaded PI and FCL-saturated ODEs
     (`isFaultFreeCascadedODE_iff_stateSpace`, `isFaultyFCLODE_iff_stateSpace`), invertibility and
     uniqueness of steady-state equilibria (`existsUnique_faultFree_equilibrium`,
     `existsUnique_faulty_equilibrium`), Section IV-B steady-state perturbation voltage attenuation
     (`faultFree_equilibrium_pccVoltage`, `faulty_equilibrium_pccVoltage`), and forward-Euler
     discretization (`eulerDiscA`, `eulerDiscB`).

2. **Multiple-Model Kalman Filter & Trajectory Moments (`KalmanMoments`, `KalmanPosterior`)**:
   - Discrete-time LTI state-space modes (`DiscreteStateSpace`), second-order trajectory mean and
     cross-covariance identities (`vecMean_modeStateTrajectory`, `vecMean_modeOutputTrajectory`,
     `cov_modeStateTrajectory_eq_stateCrossCov`, `cov_modeOutputTrajectory_eq_outputCrossCov`),
     strict positive definiteness of the stacked horizon output covariance $\Sigma_{y|i}$
     (`posDef_stackedOutputCov`), and exact multivariate Gaussian law of stacked output trajectories
     (`hasLaw_stackedModeOutputTrajectory`).
   - Stabilizing Kalman predictor discrete algebraic Riccati equation (`IsKalmanPredictorDARE`,
     `existsUnique_isKalmanPredictorDARE`, `existsUnique_isKalmanPredictorDARE_of_posDef_covW`),
     sequential Gaussian innovation likelihood factorization, multiple-model Kalman filter (MMKF)
     Bayesian posterior probability recursions (`mmkfPosterior_nonneg_and_sum_eq_one`,
     `mmkfPosterior_eq_prod_div_sum`, `mmkfPosterior_eq_exp_stateSpaceInnovLogLikelihood`), and
     `Fin 2` non-vacuity and sharpness witnesses (`exists_coupled_fin_two_mmkf_realization`).

3. **Binary Mode Detection & Multivariate Gaussian Bhattacharyya Bound (`BinaryDetection`, `Bhattacharyya`)**:
   - Joint mode-observation probability model (`binaryModeJointMeasure`), zero-one, unit-bounded,
     and general nonnegative diagonal-zero classification losses (`zeroOneModeLoss`,
     `IsUnitBoundedModeLoss`, `detectionObjective`), and Bayes optimality of the maximum a
     posteriori (MAP) detector (`mapModeDetector`, `bayesModePosterior_le_mapModeDetector`,
     `detectionObjective_mapModeDetector_le`).
   - Hellinger-affinity risk upper bounds (`detectionObjective_mapModeDetector_le_hellingerAffinity`,
     `detectionObjective_mapModeDetector_le_mul_hellingerAffinity`), closed-form multivariate Gaussian
     Bhattacharyya distance $\phi \ge 0$ (`gaussianBhattacharyyaPhi`,
     `gaussianBhattacharyyaPhi_nonneg`, `gaussianBhattacharyyaPhi_eq_zero_iff`), exact Gaussian
     Hellinger affinity identity (`hellingerAffinity_multivariateGaussian`), multivariate Gaussian
     Bhattacharyya detection risk bounds (Theorem 1, `detectionObjective_map_multivariateGaussian_le`
     and `detectionObjective_map_multivariateGaussian_le_mul`), and data-processing monotonicity
     (`gaussianBhattacharyyaPhi_map_le`, `gaussianBhattacharyyaPhi_submatrix_le`).

4. **End-to-End Active Fault Detection & Optimal Perturbation Design (`PerturbationDesign`, `OptimalPerturbation`)**:
   - Forward-Euler discretized fault-free and faulty inverter modes (`faultFreeDiscreteMode`,
     `faultyDiscreteMode`), additive perturbation channel (`inverterPerturbationMatrix`,
     `perturbedInput`), and exact affine impulse-response decomposition of the stacked output
     separation (`stackedMarkovMatrix`, `stackedOutputMean_perturbedInput`,
     `outputMeanDiff_eq_affine`).
   - Exact multivariate Gaussian law (`hasLaw_horizonOutputGaussian`) and Theorem 1
     (Eqs. (22)–(23)) specialized to stacked state-space output trajectories
     (`detectionObjective_map_horizonOutputGaussian_le`,
     `detectionObjective_map_horizonOutputGaussian_le_mul`,
     `integral_loss_stackedModeOutputTrajectory_le`,
     `integral_loss_stackedModeOutputTrajectory_le_mul`).
   - Compactness of the $\ell_\infty$-bounded perturbation set (`feasiblePerturbationSet`),
     existence of an optimal perturbation sequence (`exists_optimal_perturbation_bound`,
     Eq. (24)), equivalence between minimizing $\hat{J}_d$ and maximizing $\phi$ or Mahalanobis
     output separation (`isMinOn_modeBhattacharyyaBound_iff_isMaxOn_phi`,
     `isMaxOn_modeBhattacharyyaPhi_iff_mahalanobis`), and bang-bang extreme-point optimality
     (`exists_bangBang_optimal_perturbation_bound`).
   - Passive FCL trigger indicator (`passiveFaultIndicator`), monotonicity of the optimal bound
     $\hat{J}_d^*(\gamma)$ in $\gamma$ (`optimalBhattacharyyaBound_antitone_in_bound`), strict
     improvement over passive detection when the differential impulse response is nonzero
     (`exists_strictly_better_than_passive_of_diffMarkov_ne_zero`), suboptimality of
     $3^{\mathrm{rd}}/5^{\mathrm{th}}/7^{\mathrm{th}}$-harmonic injection
     (`optimalBhattacharyyaBound_le_harmonic`), and end-to-end instantiations on
     `paperInverterCircuit` (`inverter_diffMarkov_one_eq_zero`,
     `inverter_horizon_one_bound_eq_passive`,
     `paperInverter_active_perturbation_strictly_improves_passive`, and Example 1
     `paperInverter_example1_active_improves_passive`).

5. **Source Discrepancy Repairs and Counterexamples (`Errata`)**:
   - Compiled Lean counterexamples under standard Lean axioms refuting six localized typographical
     and algebraic slips in `arXiv:2209.06760v1`, paired with the repaired physical and statistical
     definitions used throughout the main formalization.

Empirical simulation plots and CPU timing benchmarks in Section IV without formal mathematical
statements are outside the scope of theorem formalization, whereas all underlying analytical
mechanisms (Section IV-A tradeoff monotonicity, Section IV-B steady-state voltage attenuation,
and Section IV-C harmonic-injection suboptimality) are formalized.

## Source Traceability

| Source Item (`arXiv:2209.06760v1`) | Lean Declaration(s) |
| :--- | :--- |
| Section II-A & Section IV parameters | `InverterCircuit`, `InverterCircuit.IsPhysical`, `paperInverterCircuit`, `isPhysical_paperInverterCircuit` |
| Section II-B, Eqs. (1)–(6) | `voltageError`, `piIntegral`, `piController`, `hasDerivAt_piIntegral`, `inverterACVoltageDQ`, `IsThreePhaseCurrentDynamics`, `parkMatrixDQ`, `parkRightInvABC`, `parkMatrixDQ_mul_parkRightInvABC`, `hasDerivAt_parkMatrixDQ_mulVec`, `isCoupledDQCurrentDynamics_of_threePhase`, `decouplingControlDQ`, `isDecoupledDQCurrentDynamics_of_decouplingControlDQ` |
| Section II-C (Remark 1) & Section II-D, Eqs. (7)–(10) | `faultFreeChannelA`, `faultFreeChannelB`, `faultyChannelA`, `faultyChannelB`, `faultFreeMatA`, `faultFreeMatB`, `faultFreeMatC`, `faultyMatA`, `faultyMatB`, `faultyMatC`, `faultFreeMatA_eq_kronecker`, `faultFreeMatB_eq_kronecker`, `faultyMatA_eq_kronecker`, `faultyMatB_eq_kronecker`, `isFaultFreeCascadedODE_iff_stateSpace`, `isFaultyFCLODE_iff_stateSpace` |
| Section III, Eq. (11) (discrete modes) | `eulerDiscA`, `eulerDiscB`, `DiscreteStateSpace`, `DiscreteStateSpace.IsWellPosed`, `modeStateTrajectory`, `modeOutputTrajectory`, `faultFreeDiscreteMode`, `faultyDiscreteMode` |
| Section III, Eqs. (12)–(13) (Kalman predictor & DARE) | `steadyFilterGain`, `steadyPredictorGain`, `steadyInnovCov`, `IsKalmanPredictorDARE`, `existsUnique_isKalmanPredictorDARE`, `existsUnique_isKalmanPredictorDARE_of_posDef_covW` |
| Section III, Eqs. (14)–(16) (MMKF posterior & MAP rule) | `modeStepLikelihood`, `mmkfBayesStep`, `mmkfPosterior`, `mmkfPosterior_nonneg_and_sum_eq_one`, `mmkfPosterior_eq_prod_div_sum`, `mmkfPosterior_eq_exp_stateSpaceInnovLogLikelihood`, `bayesModePosterior`, `mapModeDetector`, `bayesModePosterior_le_mapModeDetector`, `detectionObjective_mapModeDetector_le` |
| Section III-A, Problem 1 & Eq. (17) (detection objective) | `zeroOneModeLoss`, `IsUnitBoundedModeLoss`, `detectionObjective`, `feasiblePerturbationSet` |
| Section III-A, Eqs. (18)–(21) (horizon moments) | `modeMeanState`, `modeMeanState_eq_pow_add_sum`, `vecMean_modeStateTrajectory`, `vecMean_modeOutputTrajectory`, `stateCrossCov`, `cov_modeStateTrajectory_eq_stateCrossCov`, `outputCrossCov`, `cov_modeOutputTrajectory_eq_outputCrossCov`, `stackedOutputMean`, `stackedOutputCov`, `posDef_stackedOutputCov`, `hasLaw_stackedModeOutputTrajectory`, `stackedOutputMean_perturbedInput`, `outputMeanDiff_eq_affine` |
| Section III-A, Theorem 1 and Eqs. (22)–(23) | `gaussianBhattacharyyaPhi`, `gaussianBhattacharyyaBound`, `gaussianBhattacharyyaPhi_nonneg`, `hellingerAffinity_multivariateGaussian`, `detectionObjective_map_multivariateGaussian_le`, `detectionObjective_map_multivariateGaussian_le_mul`, `modeBhattacharyyaPhi`, `modeBhattacharyyaBound`, `hasLaw_horizonOutputGaussian`, `detectionObjective_map_horizonOutputGaussian_le`, `detectionObjective_map_horizonOutputGaussian_le_mul`, `integral_loss_stackedModeOutputTrajectory_le`, `integral_loss_stackedModeOutputTrajectory_le_mul` |
| Section III-A, Eq. (24) & Remarks 2–3 | `exists_optimal_perturbation_bound`, `isMinOn_modeBhattacharyyaBound_iff_isMaxOn_phi`, `isMaxOn_modeBhattacharyyaPhi_iff_mahalanobis`, `exists_bangBang_optimal_perturbation_bound`, `passiveFaultIndicator`, `passiveFaultIndicator_eq_zero_iff` |
| Section III (Example 1) & Section IV-A–IV-C (analytical properties) | `optimalBhattacharyyaBound_antitone_in_bound`, `exists_strictly_better_than_passive_of_diffMarkov_ne_zero`, `faultFree_equilibrium_pccVoltage`, `faulty_equilibrium_pccVoltage`, `optimalBhattacharyyaBound_le_harmonic`, `inverter_diffMarkov_one_eq_zero`, `inverter_horizon_one_bound_eq_passive`, `paperInverter_active_perturbation_strictly_improves_passive`, `paperInverter_example1_active_improves_passive` |

## Formalization Notes

Six localized algebraic and indexing discrepancies were identified between printed display
formulas in `arXiv:2209.06760v1` and the underlying physical / probabilistic derivations. Each is
repaired in the main formalization (so all downstream modeling, MMKF, Theorem 1, Problem 1, and
Section IV results hold without any extra hypotheses) and is accompanied by a machine-checked
counterexample under standard Lean axioms in
[`Papers/arxiv_2209_06760/Errata.lean`](Papers/arxiv_2209_06760/Errata.lean):

1. **Missing resistive load factor $R$ in entry $(1, 2)$ of $A_h$ (Section II-D, Eq. (8))**:
   - *Printed*: The single-axis fault-free state matrix $A_h$ displays $(1, 2)$ entry
     $-k_i^I - k_i^I k_p^V$.
   - *Repair & counterexample*: Substituting the resistive load relation $V_{\mathrm{PCC}} = R I_i$
     (Section II-D) into $E_2 = V_{\mathrm{PCC}}^{\mathrm{ref}} - V_{\mathrm{PCC}}$ gives
     $E_1 = k_p^V (V_{\mathrm{PCC}}^{\mathrm{ref}} - R I_i) + z_3 + \Delta u - I_i$, so
     $\dot{z}_1 = k_i^I E_1$ has coefficient $-k_i^I - k_i^I k_p^V R$ on $I_i$ (matching the $R$
     factor already present in entry $(2, 2)$). Repaired in `faultFreeChannelA`; refuted on
     `paperInverterCircuit` by `faultFreeChannelAPaper_ne_faultFreeChannelA` and
     `exists_state_faultFreeMatAPaper_ne_innerIntegratorRate`.

2. **Integral gain $k_i^I$ in place of $k_p^V$ in entry $(2, 1)$ of $B_h$ (Section II-D, Eq. (8))**:
   - *Printed*: The single-axis fault-free input matrix $B_h$ displays $(2, 1)$ entry
     $\frac{k_p^I k_i^I V_{\mathrm{DC}}}{2 L_1}$.
   - *Repair & counterexample*: The proportional feedforward path from
     $V_{\mathrm{PCC}}^{\mathrm{ref}}$ through the outer voltage loop ($k_p^V$), inner current loop
     ($k_p^I$), and inverter AC gain ($\frac{V_{\mathrm{DC}}}{2 L_1}$) has coefficient
     $\frac{k_p^I k_p^V V_{\mathrm{DC}}}{2 L_1}$. Repaired in `faultFreeChannelB`; refuted on
     `paperInverterCircuit` by `faultFreeChannelBPaper_ne_faultFreeChannelB` and
     `faultFreeMatBPaper_ne_currentDerivRate_of_vRef_ne_zero`.

3. **Transposed state-index listing for $x_3$ and $x_4$ (Section II-D, below Eq. (8))**:
   - *Printed*: The prose immediately below Eq. (8) lists
     $\dot{x}_1 = k_i^I E_1^d$, $\dot{x}_3 = k_i^I E_1^q$, $\dot{x}_4 = k_i^V E_2^d$,
     $\dot{x}_6 = k_i^V E_2^q$ alongside $x_2 = I_i^d$ and $x_5 = I_i^q$.
   - *Repair & counterexample*: In the Kronecker realization
     $\dot{x} = (I_2 \otimes A_h) x + (I_2 \otimes B_h) u$ (Eq. (7)), $[x_1, x_2, x_3]^\top$
     is the $d$-axis block and $[x_4, x_5, x_6]^\top$ is the $q$-axis block, so
     $\dot{x}_3 = k_i^V E_2^d$ and $\dot{x}_4 = k_i^I E_1^q$. Verified by
     `faultFreeSwappedStateOrder_ne_kronecker` (conjugating by `swapStatesThreeFour`).

4. **Discrete Riccati transpose and predictor gain factor (Section III, Eqs. (12)–(13))**:
   - *Printed*: Eq. (12) writes $\hat{x}_{k+1|i} = A_i \hat{x}_{k|i} + B_i u_k + H_i (y_k - C_i \hat{x}_{k|i})$
     with $H_i = \Sigma_i C_i^\top (C_i \Sigma_i C_i^\top + \Sigma_v)^{-1}$, and Eq. (13)
     writes $0 = -\Sigma_i + A_i \Sigma_i A_i^\top + \Sigma_w - A_i^\top \Sigma_i C_i^\top [C_i \Sigma_i C_i^\top + \Sigma_v]^{-1} C_i \Sigma_i A_i$.
   - *Repair & counterexample*: For the one-step Kalman predictor recursion, the predictor gain
     multiplying $(y_k - C_i \hat{x}_{k|i})$ is $A_i H_i$ (`steadyPredictorGain`), and the
     corresponding DARE (`IsKalmanPredictorDARE`) has quadratic term
     $A_i \Sigma_i C_i^\top (C_i \Sigma_i C_i^\top + \Sigma_v)^{-1} C_i \Sigma_i A_i^\top$. Refuted by
     `not_exists_posSemidef_paperDAREResidual_erratum2` (no $\Sigma \succeq 0$ solves the printed
     equation on `erratum2StateSpace`, whereas `isKalmanPredictorDARE_erratum2StateSpace` proves
     existence and uniqueness of the repaired DARE solution) and
     `candidatePredictorErrorCov_steadyFilterGain_ne_kalmanCovarianceStep`.

5. **Unweighted Euclidean residual exponent in the MMKF posterior (Section III, Eq. (14))**:
   - *Printed*: Section III defines $\alpha_{k|i} = \|y_k - \hat{y}_{k|i}\|_2$ in
     $p_{k+1|i} \propto \beta_i e^{-\alpha_{k|i}} p_{k|i}$ (Eq. (14)).
   - *Repair & counterexample*: The multivariate Gaussian innovation density exponent is the
     squared Mahalanobis quadratic form
     $\frac{1}{2} (y_k - \hat{y}_{k|i})^\top \Sigma_{y|i}^{-1} (y_k - \hat{y}_{k|i})$
     (`modeStepLikelihood`, with $(2\pi)^{-n_z/2}$ cancelling in `mmkfBayesStep_modeStepLikelihood_eq_beta_exp`).
     Refuted by `paperStepLikelihoodFactor_ne_normalized_modeStepLikelihood` and
     `mmkfBayesStep_paperStepLikelihoodFactor_ne_modeStepLikelihood`.

6. **Index shift $(k - 1, l - 1)$ in the output cross-covariance formula (Section III-A, Eq. (21))**:
   - *Printed*: Eq. (21) expresses $\Sigma_{y,(k,l)|i}$ using
     $C_i \Sigma_{x,(k-1,l-1)|i} C_i^\top$ (with $+\,\Sigma_v$ on the diagonal $k = l$).
   - *Repair & counterexample*: Because $y_{k|i} = C_i x_{k|i} + v_k$ (Eq. (11)), the
     covariance between $y_{k|i}$ and $y_{l|i}$ uses the contemporaneous state cross-covariance
     $\Sigma_{x,(k,l)|i}$ (`outputCrossCov`, proved equal to the stochastic covariance in
     `cov_modeOutputTrajectory_eq_outputCrossCov`). Refuted by
     `paperOutputCrossCov_one_one_ne_outputCrossCov`,
     `paperOutputCrossCov_one_one_ne_vecCov_modeOutputTrajectory`, and
     `exists_secondOrderRealization_paperOutputCrossCov_ne_vecCov`.

Additional statement clarifications (no extra regularity assumptions beyond the source model):

- **General scaled loss and heterogeneous mode dimensions in Theorem 1**: Theorem 1 is formalized
  both for unit-bounded losses (`IsUnitBoundedModeLoss`, matching the canonical zero-one loss
  case) and for arbitrary nonnegative diagonal-zero losses scaled by
  $\max(\ell(\mathrm{true}, \mathrm{false}), \ell(\mathrm{false}, \mathrm{true}))$
  (`detectionObjective_map_multivariateGaussian_le_mul`,
  `detectionObjective_map_horizonOutputGaussian_le_mul`, and
  `integral_loss_stackedModeOutputTrajectory_le_mul`). Mode families support heterogeneous state
  dimensions (`nxh`, `nxf`, matching $n_h = 6 \neq 4 = n_f$ in the inverter model).
- **Sharpness of horizon $N \ge 2$ on `paperInverterCircuit`**: At horizon $N = 1$, the one-step
  perturbation feedthrough blocks $C_h B_h E$ and $C_f B_f E$ agree identically for every
  `InverterCircuit`, so no perturbation improves on passive detection at $N = 1$
  (`inverter_diffMarkov_one_eq_zero`, `inverter_horizon_one_bound_eq_passive`). Strict active
  improvement therefore holds starting at $N \ge 2$
  (`paperInverter_active_perturbation_strictly_improves_passive`), including Example 1 at $N = 8$.

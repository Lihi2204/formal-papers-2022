# Formalization of `arXiv:2210.16802v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Robust fixed-lag smoothing under model perturbations* by Shenglun Yi and
Mattia Zorzi (`arXiv:2210.16802v1`, compiled source `Final-FI-D-21-01970.tex`).

## Source & Attribution

- **Title**: *Robust fixed-lag smoothing under model perturbations*
- **Author(s)**: Shenglun Yi, Mattia Zorzi
- **Copyright**: Copyright © 2022 Shenglun Yi, Mattia Zorzi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.16802 (`arXiv:2210.16802v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results are formalized in namespace `Papers.arxiv_2210_16802` on canonical `Mathlib`,
`TauCeti`, and `PaperLib` carriers (`EuclideanSpace`, `Matrix`, `Matrix.PosDef`,
`ProbabilityTheory.multivariateGaussian`, `ProbabilityTheory.Kernel`,
`MeasureTheory.Measure.tilted`, `InformationTheory.klDiv`, and
`PaperLib.Probability.Filtering.KalmanRecursion` operators `kalmanInnovCov`,
`kalmanFilterGain`, `kalmanMeasUpdateCov`, `kalmanCovarianceStep`) with zero `sorry`s under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Every compiled mathematical definition, problem formulation, lemma, proposition, theorem,
corollary, algorithm, remark, and analytical derivation in Sections 2–7 is formalized, including the
exact state-space models and covariance/EM identities of Sections 6–7. The numerical Monte Carlo
plots and empirical RMSE tables (Figures 1–5 and Table 1) are empirical experiments outside the
formal theorem scope.

## Formalization Notes

Three minor repairable display discrepancies and subscript slips in the compiled source
(`Final-FI-D-21-01970.tex`, `arXiv:2210.16802v1`) are certified by concrete counterexamples in
`Papers/arxiv_2210_16802/Examples.lean` or normalized in their corresponding definitions:

1. **Proposition 1 — Reciprocal on $\theta_t$ (`Final-FI-D-21-01970.tex:623-628`, `arXiv:2210.16802v1`)**:
   Proposition 1 displays the reduced $n \times n$ divergence $\bar{\gamma}(P_{t+1}^{L,L}, \theta_t)$
   with $(P_{t+1}^{L,L} - \theta_t I)^{-1}$ instead of $(P_{t+1}^{L,L} - \theta_t^{-1} I)^{-1}$,
   whereas its proof (`Final-FI-D-21-01970.tex:639-650`) and Algorithm 2 Step 21 (`line 700`) use
   $\Gamma_{t+1} = P_{t+1}^{L,L} - \theta_t^{-1} I_n$ (matching $\theta_t = \lambda_t^{-1}$).
   - **Counterexample**: `Papers.arxiv_2210_16802.proposition1_literal_counterexample` evaluates
     the verified Section 7 model `sysIdModel (1/10) (9/10)` ($n = 2, m = 1$) at lag $L = 2$ with
     `V₀ = sysIdInitCov 2`, $P^{2,2} = I_2$, and $\theta = \tfrac{1}{2} \in (0, 1)$, giving
     $\gamma(P, \tfrac{1}{2}) = 1 - \ln 2 > 0$ while the literal display yields
     $\bar{\gamma}_{\mathrm{literal}}(I_2, \tfrac{1}{2}) = -2 < 0$ (with
     $\det(I_2 - I_2(I_2 - \tfrac{1}{2} I_2)^{-1}) = 1 > 0$).
   - **Repaired formalization**: `Papers.arxiv_2210_16802.gammaBarRepaired`,
     `Papers.arxiv_2210_16802.gammaDiv_eq_gammaBarRepaired`,
     `Papers.arxiv_2210_16802.proposition1_iff`,
     `Papers.arxiv_2210_16802.proposition1_existsUnique`,
     `Papers.arxiv_2210_16802.existsUnique_theta_gammaBarRepaired_eq`,
     `Papers.arxiv_2210_16802.reducedRiskSensitivityTheta`, and
     `Papers.arxiv_2210_16802.reducedRiskSensitivityTheta_blockOf_eq` (`RiskSensitivity.lean`)
     use $\Gamma = P_{t+1}^{L,L} - \theta_t^{-1} I_n$ and establish exact equivalence with
     $\gamma(\tilde P_{t+1}, \theta_t)$ on $(0, r(P_{t+1}^{L,L})^{-1})$.

2. **Remark 1 — Augmented Deterministic Input Vector (`Final-FI-D-21-01970.tex:592-593`, `arXiv:2210.16802v1`)**:
   Remark 1 writes the augmented deterministic input for $x_{t+1} = A x_t + B v_t + u_t$ as
   $w_t := [u_t^\top, u_{t-1}^\top, \dots, u_{t-L+1}^\top]^\top$, which has $L$ blocks instead of
   $L + 1$ and double-counts past inputs already shifted into $x_t, \dots, x_{t-L+1}$ by $\tilde A$.
   - **Counterexample**: `Papers.arxiv_2210_16802.remark1_literal_counterexample` on
     `sysIdModel (1/10) (9/10)` ($L = 2$, $x_0 = 0$, $v_0 = v_1 = 0$, $u_0 = [1, 0]^\top$,
     $u_1 = [0, 0]^\top$) shows block $1$ of $\tilde A \xi_1 + \tilde B v_1 + w_1$ equals
     $[2, 0]^\top \neq [1, 0]^\top = x_1$.
   - **Repaired formalization**: `Papers.arxiv_2210_16802.augInput`,
     `Papers.arxiv_2210_16802.augState_with_input_step`,
     `Papers.arxiv_2210_16802.optimalEstimatorWithInput`, and
     `Papers.arxiv_2210_16802.optimalEstimatorWithInput_error_eq` (`MinimaxSmoother.lean`) use
     $[u_t^\top, 0, \dots, 0]^\top$ and prove exact augmented dynamics and error invariance.

3. **Section 7 Heuristic Fixed-Lag EM Moment Subscripts (`Final-FI-D-21-01970.tex:1019-1022`, `arXiv:2210.16802v1`)**:
   In the heuristic fixed-lag approximation of the Section 7 REM $Q$-function (`line 1007`:
   *"an approximation of the moments of $\tilde f_{\alpha^n}^0$ required in $\mathcal Q(\alpha,\alpha^n)$ can be constructed by the robust fixed-lag smoother ... Clearly, such an approximation is legitimate if the lag $L$ is chosen big enough"*), the displayed definitions of $\Phi_{1,t}, \Phi_{2,t}, \Phi_{3,t}, \Phi_{5,t}$ (`Final-FI-D-21-01970.tex:1019-1022`) print smoothed estimates $\hat x_{t+1|t+L-1}$ and $\hat x_{t|t+L-1}$ together with block indices $\bar\Pi_{t+L-1}^{L,L}$ and $(\bar\Pi_{t+L-1}^{L,L-1})^\top$ (shifted by one step relative to the lag-$L$ smoother window $\hat x_{t-L+1|t} = \tilde H \hat\xi_{t+1}$ and covariance block $\bar\Pi_{t+1} = \tilde H \tilde\Pi_{t+1} \tilde H^\top = \tilde\Pi_{t+1}^{L,L}$, where block $(L-1, L-1)$ of $\tilde\Pi_{t+L}$ corresponds to $x_{t+1}$ and block $(L, L)$ of $\tilde\Pi_{t+L}$ corresponds to $x_t$). In `LeastFavorableEval.lean`, `remQFunction`, `remQFunction_eq_integral_residuals`, and `remQFunction_eq_integral_logPDF` formalize the exact algebraic and expected Gaussian log-density structure of $\mathcal Q(\alpha, \alpha^n)$ for any second-moment sequence $(\Phi_{1,t}, \dots, \Phi_{5,t})$ of $(x_{t+1}, x_t, y_{t+1})$ without relying on that large-$L$ heuristic approximation.

4. **Minor notation normalizations**: In `Final-FI-D-21-01970.tex:257`, $\hat \xi_t$ stands for the
   optimal estimator $g_t^0$ yielding $\hat \xi_{t+1}$ (`line 351`); in `line 274`, the displayed
   $J_t$ omits the leading $\frac{1}{2}$ from `line 261`, and `line 277` prints $x_{t+1}$ for
   $\xi_{t+1}$; in `line 391`, $\mathbb{R}^{(n+1)L}$ stands for $\mathbb{R}^{(L+1)n}$; in `line 615`,
   $j, k > 1$ stands for $j, k \ge 1$ (matching Algorithm 2 Step 1, `line 680`); in `line 658`, the
   trailing $\tilde H^\top$ represents $\tilde H$; in `line 666`, $V_t$ stands for $V_{t+1}$; in
   Algorithm 2 Step 7 (`line 686`), $R$ stands for $D D^\top$; and in the Section 7 REM
   noise-covariance display (`Final-FI-D-21-01970.tex`, `line 1006`), the selector printed as
   $[0\ I_n]$ is formalized as the dimensionally matching $(2,2)$ block selector $[0\ I_{(L+1)n}]$.

## Module Map

| Module | Contents |
|---|---|
| `Papers/arxiv_2210_16802/Defs.lean` | Core state-space model `StateSpaceModel`, noise positivity lemmas, block index types (`AugIdx`, `JointIdx`, `LFIdx`), and algorithm state carriers (`RflsState`, `EfficientRflsState`). |
| `Papers/arxiv_2210_16802/Model.lean` | Section 2 augmented matrices (`augA`–`augH`), degenerate transition kernel and support, finite-horizon KL chain rule (`klDiv_fullHorizonMeasure_eq_sum`, `klDiv_nominalFullHorizon_eq_sum`), Kalman recursion wiring onto `PaperLib.Probability.Filtering.KalmanRecursion` (`kalmanInnovCov`, `kalmanFilterGain`, `kalmanMeasUpdateCov`, `kalmanCovarianceStep`), marginal Gaussian law (`snd_compProd_nominalTransitionKernel`), Lemma 2 (`posDef_nominalRiccatiCov`, `posDef_jointCov`), UDL factorization, and Joseph form. |
| `Papers/arxiv_2210_16802/Variational.lean` | KL ambiguity balls (`klBall`, `jointAmbiguitySet`, `marginalAmbiguitySet`), admissible estimator classes (`admissibleEstimators`, `marginalAdmissibleEstimators`), Orlicz exponential integrability, and Gibbs variational optimality and uniqueness (`tilted_maximizes_of_klDiv_eq`, `eq_tilted_of_maximizes`). |
| `Papers/arxiv_2210_16802/VariationalBridge.lean` | Lemma 1 (`lemma1_optimality`, `lemma1_existsUnique_multiplier`, `lemma1_gaussian_prior`) and exact joint-to-marginal saddle-point lifting (`admissibleEstimators_eq_marginalAdmissibleEstimators`, `marginalAmbiguitySet_lift_saddle`). |
| `Papers/arxiv_2210_16802/RiskSensitivity.lean` | Spectral threshold `maxEigBlock`, perturbed covariance `perturbedCov`, Woodbury identity, monotonicity and boundary limits of `gammaDiv`, unique `riskSensitivityTheta`/`riskSensitivityLambda`, and repaired Proposition 1 (`gammaDiv_eq_gammaBarRepaired`, `proposition1_iff`, `proposition1_existsUnique`) plus standalone $n \times n$ solver (`existsUnique_theta_gammaBarRepaired_eq`, `reducedRiskSensitivityTheta`, `reducedRiskSensitivityTheta_blockOf_eq`). |
| `Papers/arxiv_2210_16802/GaussianTilting.lean` | Optimal affine smoother `optimalEstimator`, quadratic loss matrix `lossQuadMatrix`, Gaussian Lagrangian weight `lagrangianWeight` and concavity criterion (`negDef_lagrangianWeight_iff`), least-favorable joint covariance `leastFavorableJointCov`, exponential tilting (`tilted_multivariateGaussian_eq_leastFavorable`), KL formula (`klDiv_leastFavorable_eq_gammaDiv`), conditional posterior (`condDistrib_leastFavorableJoint`), and MSE optimality (`marginalObjective_optimalEstimator_le`). |
| `Papers/arxiv_2210_16802/MinimaxSmoother.lean` | Theorem 3 (`theorem2_marginal_saddle`, `theorem2_teo_Gauss`, `theorem2_minimax_ennreal`), zero-tolerance reduction (`theorem2_zero_tolerance`, `rflsStep_zero_tolerance`), Algorithm 1 (`rflsStep`, `rflsRun`, `rflsEstimate`), horizon-level inductive minimax solution (`problem1_rflsRun_solution`), closed-loop Algorithm 2 runner (`efficientRflsStepWithTol`, `efficientRflsRunWithTol`, `efficientRflsEstimateWithTol`, `rflsEstimate_eq_efficientRflsEstimateWithTol`), Corollary 1 (`corollary1_nondegenerate`), and repaired Remark 1 (`augInput`, `augState_with_input_step`, `optimalEstimatorWithInput`, `optimalEstimatorWithInput_error_eq`). |
| `Papers/arxiv_2210_16802/EfficientAlgo.lean` | Section 4 reformulation wired onto `ProbabilityTheory.kalmanFilterGain` and `ProbabilityTheory.kalmanMeasUpdateCov`, Algorithm 2 (`efficientRflsStep`, `efficientRflsRun`, `efficientRflsEstimate`), full multi-step equivalence with Algorithm 1 (`ofBlocks_efficientRflsRun_V`, `efficientRflsRun_xHat`, `efficientRflsEstimate_eq_augH_fullRflsMean`), and Eq. (4) initialization invariance (`augH_fullRflsMean_eq_of_init_eq`). |
| `Papers/arxiv_2210_16802/LeastFavorable.lean` | Section 5 Algorithm 3 backward recursion (`lfOmegaInv`, `lfWInv`, `lfNoiseCov`, `lfNoiseGain`, `lfNoiseFactor`), well-posedness (`rfls_backward_wellPosed`), completing-the-square and horizon Gaussian tilting (`lf_completing_the_square`, `lf_gaussian_tilt_horizon`, `lf_gaussian_tilt_horizon_rfls`, `lf_zero_theta`), and state-space reduction (`lfTraj_stateSpace_reduction`). |
| `Papers/arxiv_2210_16802/LeastFavorableEval.lean` | Arbitrary-smoother telescoping (`arbitrarySmoother_telescoping`), closed-loop error recursion (`arbitrarySmoother_closedLoop_error`), Lyapunov covariance recursion (`lfLyapunovCov`), Gaussian law and covariance of the smoothing error (`hasLaw_smoothingError`, `covMatrix_smoothingError`), finite-horizon product trajectory law (`hasLaw_lfHorizon_smoothingError_and_drivingNoise`, `hasLaw_lfHorizon_rfls`), and Section 7 noise covariance positivity and EM $Q$-function log-density bridge (`lfDrivingNoiseCov`, `posDef_lfDrivingNoiseCov`, `posDef_mul_lfDrivingNoiseCov_mul_transpose`, `remQFunction_eq_integral_logPDF`). |
| `Papers/arxiv_2210_16802/Examples.lean` | Counterexamples to literal Proposition 1 (`proposition1_literal_counterexample`) and literal Remark 1 (`remark1_literal_counterexample`), verified Section 6 Singer model (`singerModel`, `singerB_mul_transpose`, `posDef_singerInitCov`), verified Section 7 system-identification model (`sysIdModel`, `posDef_sysIdInitCov`), and joint non-vacuity checks (`singer_nonvacuity`, `sysId_nonvacuity`). |
| `Papers/arxiv_2210_16802.lean` | Top-level umbrella re-exporting `Defs` and all 10 theory/example modules. |

## Paper-to-Lean Correspondence

| Source Item (`Final-FI-D-21-01970.tex`) | Lean Declaration(s) |
|---|---|
| Nominal & augmented model (Eq. (1), Eq. (2), lines 179–200) | `StateSpaceModel`, `augA`, `augB`, `augC`, `augD`, `augH`, `nominalTransitionKernel`, `rank_transCov`, `support_nominalTransitionKernel` |
| Finite-horizon KL chain rule (Eq. (3), Eq. (5), lines 202–233) | `fullHorizonMeasure`, `klDiv_fullHorizonMeasure_eq_sum`, `klDiv_nominalFullHorizon_eq_sum` |
| Problem 1 & minimax formulation (Eq. (7), lines 247–268) | `jointAmbiguitySet`, `admissibleEstimators`, `jointObjective`, `theorem2_teo_Gauss`, `theorem2_minimax_ennreal`, `problem1_rflsRun_solution` |
| Lemma 1 (Eq. (9), lines 271–282) | `lemma1_optimality`, `lemma1_existsUnique_multiplier`, `lemma1_gaussian_prior` |
| Lemma 2 (lines 378–405) | `nominalRiccatiCov_eq_woodbury`, `posDef_nominalRiccatiCov`, `posDef_jointCov` |
| Theorem 3 (Eq. (15), Eq. (16), lines 409–558) | `theorem2_marginal_saddle`, `theorem2_teo_Gauss`, `theorem2_minimax_ennreal` |
| Corollary 1 (lines 560–565) | `corollary1_nondegenerate`, `problem1_rflsRun_solution` |
| Algorithm 1 (lines 572–589) & $c_t = 0$ (line 590) | `RflsState`, `rflsStep`, `rflsRun`, `rflsEstimate`, `theorem2_zero_tolerance`, `rflsStep_zero_tolerance` |
| Remark 1 (lines 592–593, repaired + counterexample) | `augInput`, `augState_with_input_step`, `optimalEstimatorWithInput`, `optimalEstimatorWithInput_error_eq`, `remark1_literal_counterexample` |
| Proposition 1 (lines 623–628, repaired + $n \times n$ solver + counterexample) | `gammaBarRepaired`, `gammaDiv_eq_gammaBarRepaired`, `proposition1_iff`, `proposition1_existsUnique`, `existsUnique_theta_gammaBarRepaired_eq`, `reducedRiskSensitivityTheta`, `reducedRiskSensitivityTheta_blockOf_eq`, `proposition1_literal_counterexample` |
| Algorithm 2 (lines 671–714) & initialization invariance (Eq. (4)) | `EfficientRflsState`, `efficientRflsStep`, `efficientRflsRun`, `efficientRflsEstimate`, `efficientRflsEstimate_eq_augH_fullRflsMean`, `efficientRflsStepWithTol`, `efficientRflsRunWithTol`, `efficientRflsEstimateWithTol`, `rflsEstimate_eq_efficientRflsEstimateWithTol`, `augH_fullRflsMean_eq_of_init_eq` |
| Section 5 Algorithm 3 (lines 752, 798–876) | `lfOmegaInv`, `lfNoiseCov`, `rfls_backward_wellPosed`, `lf_completing_the_square`, `lf_gaussian_tilt_horizon`, `lf_gaussian_tilt_horizon_rfls`, `lfTraj_stateSpace_reduction`, `arbitrarySmoother_closedLoop_error`, `hasLaw_smoothingError`, `covMatrix_smoothingError`, `hasLaw_lfHorizon_rfls` |
| Section 6 Singer tracking model (lines 879–903) | `singerModel`, `singerB_mul_transpose`, `singerD_mul_transpose`, `singerInitCov`, `posDef_singerInitCov`, `singer_nonvacuity` |
| Section 7 robust parameter estimation (lines 980–1047) | `lfDrivingNoiseCov`, `posDef_lfDrivingNoiseCov`, `posDef_mul_lfDrivingNoiseCov_mul_transpose`, `covMatrix_lfDrivingNoise`, `remQFunction`, `quadratic_residual_eq_trace_moments`, `remQFunction_eq_integral_logPDF`, `sysIdModel`, `sysIdInitCov`, `posDef_sysIdInitCov`, `sysId_nonvacuity` |

# An Extended Kalman Filter for Distance Estimation and Power Control in Mobile Molecular Communication

Lean 4 formalization of Dongliang Jing, Yongzhao Li, and Andrew W. Eckford, *An Extended Kalman Filter for Distance Estimation and Power Control in Mobile Molecular Communication* (`arXiv:2205.09596v1`).

## Formalization Notes

All references below are to the compiled preprint `kalman_filter.tex` (`arXiv:2205.09596v1`). Compiling Lean 4 counterexamples verifying each item are provided in [`ErrataVerification.lean`](Papers/arxiv_2205_09596/ErrataVerification.lean).

1. **Optimal Detection Threshold Formula — Missing Squares and Inverted Logarithm Sign (Section V.C, Equations 45–46, lines 668–672; Appendix B, Equations 77–78, lines 1035–1038)**
   - **Preprint statement**: Setting the derivative of the equiprobable Gaussian detection error probability $P_e(N_{\mathrm{th}})$ to zero yields the quadratic equation $(\sigma_1^2 - \sigma_0^2) N_{\mathrm{th}}^2 - 2(\mu_0\sigma_1^2 - \mu_1\sigma_0^2) N_{\mathrm{th}} + \mathcal{C} = 0$, where $\mathcal{C} = (\mu_0^2\sigma_1^2 - \mu_1^2\sigma_0^2) - 2\sigma_0^2\sigma_1^2 \ln(\sigma_1/\sigma_0) = (\mu_0^2\sigma_1^2 - \mu_1^2\sigma_0^2) + 2\sigma_0^2\sigma_1^2 \ln(\sigma_0/\sigma_1)$. In Equations (45)–(46) and (77)–(78), the preprint omits the square on $(\mu_0\sigma_1^2 - \mu_1\sigma_0^2)^2$ inside the square root, omits the squares on $\mu_0^2$ and $\mu_1^2$ in $\mathcal{C}$, and prints $-2\sigma_0^2\sigma_1^2 \ln(\sigma_0/\sigma_1)$ with the opposite sign on the logarithm term.
   - **Formalization**: `thresholdConstC` and `optimalThreshold` in [`OptimalThreshold.lean`](Papers/arxiv_2205_09596/OptimalThreshold.lean) formalize the exact quadratic root, and `optimalThreshold_isStrictGlobalMin` proves that it uniquely and strictly minimizes `detectionErrorProb` on $\mathbb{R}$ whenever $0 < \sigma_0 < \sigma_1$ and $\mu_0 < \mu_1$. A counterexample showing that the literal printed expression fails stationarity at $(\mu_0, \sigma_0, \mu_1, \sigma_1) = (0, 1, 2, 2)$ is proved in `erratum_optimalThreshold_not_stationary` ([`ErrataVerification.lean`](Papers/arxiv_2205_09596/ErrataVerification.lean)).

2. **Derivative Exponent Signs and Log-Likelihood Equation Typo (Appendix B, Equation 68, line 1003; line 1029)**
   - **Preprint statement**: Equation (68) (and Equation 75, line 1013) prints $\exp\bigl((N_{\mathrm{th}} - \mu_i)^2 / (2\sigma_i^2)\bigr)$ without the minus sign in the exponent, and line 1029 prints $\frac{(N_{\mathrm{th}} - \mu_0)^2}{2\sigma_0^2} - \frac{(N_{\mathrm{th}} - \mu_0)^2}{2\sigma_0^2} - \ln\frac{\sigma_0}{\sigma_1} = 0$ with the first term repeated instead of subtracting $\frac{(N_{\mathrm{th}} - \mu_1)^2}{2\sigma_1^2}$.
   - **Formalization**: `hasDerivAt_detectionErrorProb` and `deriv_detectionErrorProb_eq_zero_iff` in [`OptimalThreshold.lean`](Papers/arxiv_2205_09596/OptimalThreshold.lean) establish the exact derivative and log-likelihood quadratic equivalence; `erratum_derivative_sign_counterexample` and `erratum_log_equation_tautology` in [`ErrataVerification.lean`](Papers/arxiv_2205_09596/ErrataVerification.lean) verify the discrepancies.

3. **Aris–Taylor Effective Diffusion Coefficient (Section III.A, line 226)**
   - **Preprint statement**: Line 226 writes $D_{\mathrm{eff}} = 1 + \frac{1}{48}\frac{(v_{\mathrm{eff}} R_v)^2}{D_m}$, replacing the molecular diffusion coefficient $D_m$ in the leading term of the Taylor–Aris dispersion formula $D_{\mathrm{eff}} = D_m + \frac{(v_{\mathrm{eff}} R_v)^2}{48 D_m}$ with $1$.
   - **Formalization**: `arisTaylorEffectiveDiffusion` in [`PhysicalChannel.lean`](Papers/arxiv_2205_09596/PhysicalChannel.lean) uses the physical formula $D_m + \frac{(v_{\mathrm{eff}} R_v)^2}{48 D_m}$, and `erratum_arisTaylor_leading_one` in [`ErrataVerification.lean`](Papers/arxiv_2205_09596/ErrataVerification.lean) confirms the discrepancy at Table II's $D_m = 9 \times 10^{-9}\,\mathrm{m}^2/\mathrm{s}$.

4. **Process Noise Covariance Scalar vs. Standard Deviation (Section IV, line 339)**
   - **Preprint statement**: Line 236 specifies each discrete-time Brownian increment as $\mathcal{N}(0, 2 D_n T)$ (variance $2 D_n T$), whereas line 339 writes the 3D isotropic process noise covariance matrix as $Q = \sqrt{2 D_{rx} T}\,I$ using the standard deviation $\sqrt{2 D_{rx} T}$ instead of the variance $2 D_{rx} T$.
   - **Formalization**: [`ExtendedKalmanFilter.lean`](Papers/arxiv_2205_09596/ExtendedKalmanFilter.lean) keeps $Q$ general (requiring only $Q \succ 0$ for covariance positive definiteness), [`ErrataVerification.lean`](Papers/arxiv_2205_09596/ErrataVerification.lean) instantiates $Q = (2 D_{rx} T) I_3$, and `erratum_process_noise_cov_vs_std` confirms $2 D_{rx} T \neq \sqrt{2 D_{rx} T}$ at Table II parameters.

5. **Threshold Decision Inequality Polarity (Section V.C, line 631 vs. Equations 41–42, lines 650–651)**
   - **Preprint statement**: Line 631 writes $b_{rx,k} = 0$ when $N_{rx,k} \ge N_{\mathrm{th}}$ and $1$ otherwise, which inverts the OOK decision rule used immediately afterward in Equations (41)–(42) ($\mathcal{P}_F = \Pr(N_{rx,k} > N_{\mathrm{th}} \mid b_{tx,k} = 0)$ and $\mathcal{P}_D = \Pr(N_{rx,k} > N_{\mathrm{th}} \mid b_{tx,k} = 1)$).
   - **Formalization**: [`OptimalThreshold.lean`](Papers/arxiv_2205_09596/OptimalThreshold.lean) follows Equations (41)–(43), and `erratum_inverted_decision_rule` in [`ErrataVerification.lean`](Papers/arxiv_2205_09596/ErrataVerification.lean) shows that the inverted rule yields error probability $> 1/2$ at the midpoint $(\mu_0 + \mu_1)/2$.

6. **Duplicate Symbol $R_v$ for Receiver Radius in Table II (Section VI, Table II, line 768)**
   - **Preprint statement**: Table II prints the symbol $R_v$ for both "Vessel radius" ($10\,\mu\mathrm{m}$, line 766) and "Receiver radius" ($2.5\,\mu\mathrm{m}$, line 768), whereas Section II.A (line 141) denotes the receiver radius by $r_{rx}$.
   - **Formalization**: [`ErrataVerification.lean`](Papers/arxiv_2205_09596/ErrataVerification.lean) distinguishes `tableIIVesselRadius` ($R_v = 10\,\mu\mathrm{m}$) and `tableIIReceiverRadius` ($r_{rx} = 2.5\,\mu\mathrm{m}$).

7. **Signed Standardized Arguments in False-Alarm and Detection Probabilities (Section V.C, Equations 41–42, lines 650–651; Appendix B, line 983)**
   - **Preprint statement**: Equations (41)–(42) and Appendix B print $\mathcal{P}_F = Q\bigl(\sqrt{(N_{\mathrm{th}} - \mu_{0,k})^2 / \sigma_{0,k}^2}\bigr)$ and $\mathcal{P}_D = Q\bigl(\sqrt{(N_{\mathrm{th}} - \mu_{1,k})^2 / \sigma_{1,k}^2}\bigr)$, whereas Section V.D (Equations 50–52) and the optimization derivation in Appendix B use the signed standardized arguments $(N_{\mathrm{th}} - \mu_{i,k}) / \sigma_{i,k}$.
   - **Formalization**: `falseAlarmProb` and `detectionProb` in [`OptimalThreshold.lean`](Papers/arxiv_2205_09596/OptimalThreshold.lean) use the signed ratios `(nth - μ₀) / σ₀` and `(nth - μ₁) / σ₁`, matching Section V.D and the global minimization analysis.

8. **Unit Receiver Observation Volume in Counting Noise Variance (Section V.B vs. Section V.C, Equations 39 & 42; Appendix A, Equations 77 & 84)**
   - **Preprint statement**: Section V.B defines the counting noise variance as $\sigma_{n,k}^2 = N_{rx,k} / V_{rx}$, whereas Section V.C (Equations 39 and 42) and Appendix A (Equations 77 and 84) set $\sigma_{n,k}^2 = \mu_{0,k}$ and $\sigma_{n,k}^2 = \mu_{1,k}$ (corresponding to unit observation volume $V_{rx} = 1$).
   - **Formalization**: `sigma0Sq` and `sigma1Sq` in [`PowerControlMoments.lean`](Papers/arxiv_2205_09596/PowerControlMoments.lean) follow Equations (39) and (42) and Appendix A with $\sigma_{n,k}^2 = \mu_{i,k}$ (unit $V_{rx} = 1$).

9. **Radial Coordinate Verbal Description in Equation (1) (Section II.A, line 168)**
   - **Preprint statement**: Line 168 verbally refers to the argument $r$ of $v(r)$ in Equation (1) as the "longitudinal distance of the vessel", whereas lines 177 and 252 clarify that $r$ is the radial distance to the center of the vessel.
   - **Formalization**: `poiseuilleVelocity` in [`PhysicalChannel.lean`](Papers/arxiv_2205_09596/PhysicalChannel.lean) treats `r` as the radial offset from the vessel centerline.

## Source & Attribution

- **Title**: *An Extended Kalman Filter for Distance Estimation and Power Control in Mobile Molecular Communication*
- **Author(s)**: Dongliang Jing, Yongzhao Li, Andrew W. Eckford
- **Copyright**: Copyright © 2022 Dongliang Jing, Yongzhao Li, Andrew W. Eckford (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.09596 (`arXiv:2205.09596v1`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, derivations, and analytical claims in Sections II–V and Appendices A–B of `arXiv:2205.09596v1` (`kalman_filter.tex`) are formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section VI consists of Monte Carlo / numerical simulation plots (Figures 4–9) evaluated on the Table II parameters; the Table II parameter configuration itself is instantiated and verified in `ErrataVerification.lean`.

## Module Map

- [`Papers/arxiv-2205.09596.lean`](Papers/arxiv_2205_09596/): Root export module importing all submodules.
- [`PhysicalChannel.lean`](Papers/arxiv_2205_09596/PhysicalChannel.lean): Hagen–Poiseuille parabolic vessel flow profile (`poiseuilleVelocity`), cross-sectional radial distance (`perpendicularDistance`), nanomachine drift velocity (`nanomachineFlowVelocity`), Aris–Taylor dispersion channel impulse response (`channelImpulseResponse`), and discrete-time 3D random-walk transverse Gaussian marginals (`transverseCoord_hasLaw_gaussianReal`) from Sections II–III.
- [`ExtendedKalmanFilter.lean`](Papers/arxiv_2205_09596/ExtendedKalmanFilter.lean): 3D nonlinear drift state transition (`ekfStateTransition`), exact Fréchet derivative Jacobian matrix (`hasFDerivAt_ekfStateTransition`, `ekfJacobian_det`), inductive positive-definite covariance recursion (`ekfJacobianCovSeq_posDef`), feedback and update-mode state estimators (`ekfStateEstSeq`, `ekfStateEstSeq_updateMode_succ`), predicted longitudinal distance (`ekfPredictedDistance`), sample mean absolute error (`meanAbsError`), and Table I operation counts (`ekfTotal_complexity`) from Section IV.
- [`PowerControlMoments.lean`](Papers/arxiv_2205_09596/PowerControlMoments.lean): Power control molecule-release inversion law and expected received molecule stabilization (`expectedReceivedMolecules_powerControl`), equiprobable OOK Bernoulli(1/2) ISI moments via the law of total expectation and law of total variance (`totalISIVariance_eq_lawOfTotalVariance`), and binary hypothesis moments `mu0`, `sigma0Sq`, `mu1`, `sigma1Sq` with strict mean and variance ordering (`mu0_lt_mu1`, `sigma0Sq_lt_sigma1Sq`) from Sections V.A–V.B and Appendix A.
- [`OptimalThreshold.lean`](Papers/arxiv_2205_09596/OptimalThreshold.lean): Binary hypothesis testing false-alarm, detection, and equiprobable error probabilities (`detectionErrorProb`, `detectionErrorProb_eq_erf`), exact derivative (`hasDerivAt_detectionErrorProb`), likelihood-ratio quadratic equivalence (`deriv_detectionErrorProb_eq_zero_iff`), closed-form optimal detection threshold (`optimalThreshold`) with strict global optimality on `ℝ` (`optimalThreshold_isStrictGlobalMin`, plus equal-variance midpoint `equalVarOptimalThreshold_isStrictGlobalMin`), exact `2^k`-sequence bit-error probability decomposition (`seqErrorProb_split_last`), and slot-averaged Gaussian BER (`slotAvgGaussianBER`) from Sections V.C–V.D and Appendix B.
- [`ErrataVerification.lean`](Papers/arxiv_2205_09596/ErrataVerification.lean): Joint intended-domain parameter instantiations from Table II (`tableII_channel_and_ekf_jointly_valid`, `tableII_ook_pipeline_jointly_valid`) and compiling counterexamples for the compiled-source statement discrepancies documented in `## Formalization Notes`.

# Coverage Probability of STAR-RIS Assisted Massive MIMO Systems with Correlation and Phase Errors

Lean 4 formalization of Anastasios Papazafeiropoulos, Zaid Abdullah, Pandelis Kourtessis,
Steven Kisseleff, and Ioannis Krikidis, *"Coverage Probability of STAR-RIS assisted Massive MIMO
systems with Correlation and Phase Errors"* (`arXiv:2205.15710v1`, submitted 31 May 2022).

> **Key Formalization Finding (Proposition 1):** Under simultaneous spatial correlation
> ($\mathbf{R}_{\mathrm{RIS}}$ non-diagonal) and random phase-shift errors ($\lvert m \rvert < 1$),
> the cascaded channel vector $\bar{\mathbf{h}}_k = \mathbf{G} \mathbf{\Phi}_k^{\mathcal{X}}
> \widetilde{\mathbf{\Phi}}_k^{\mathcal{X}} \mathbf{h}_k$ is a scale-and-phase mixture of
> Gaussians rather than $\mathcal{CN}(\mathbf{0}, \bar{\mathbf{R}}_k)$, and the UatF downlink SNR
> equality of Proposition 1 (`Papazafeiropoulos_WCL2022-0862.tex:173-180`, Eq. (8),
> `arXiv:2205.15710v1`) does not hold in general; see `## Refuted Key Results` below. Both the
> explicit closed-form counterexample (`Papers.arxiv_2205_15710.erratum_uatfSNR_ne_closedFormSNR_correlated`),
> the multi-antenna interior Energy Splitting von Mises standing-hypothesis refutation
> (`Papers.arxiv_2205_15710.erratum_uatfSNR_ne_closedFormSNR_standing_witness`), and an
> unconditional universal upper bound
> (`Papers.arxiv_2205_15710.uatfSNR_cascadedChannelVec_le_closedFormSNR`) are proved under
> standard Lean axioms, alongside exact equality in the Gaussian regimes
> ($\mathbf{R}_{\mathrm{RIS}} = \mathbf{I}_N$ or zero phase errors) and all remaining analytical
> results (Proposition 2, `(P1)`, Lemma 1, and Projected Gradient Ascent).

## Scope and Formalization Summary

This development formalizes the analytical results of `arXiv:2205.15710v1` (compiled LaTeX source
`Papazafeiropoulos_WCL2022-0862.tex`, Equations (1)–(29)) in Lean 4 under standard Lean axioms
(`propext`, `Classical.choice`, and `Quot.sound`), with zero `sorry`s and no additional axioms:

1. **System and channel models (Section II & Section III.B, Eqs. (1)–(6))**:
   * Simultaneous transmitting and reflecting RIS (STAR-RIS) user regions (`t` transmission and
     `r` reflection), Energy Splitting (ES), Mode Switching (MS), and Conventional RIS passive
     beamforming matrices (`Papers.arxiv_2205_15710.StarRISConfig`,
     `Papers.arxiv_2205_15710.StarRISConfig.IsModeSwitching`,
     `Papers.arxiv_2205_15710.StarRISConfig.IsConventionalRIS`), including energy conservation
     $\beta_n^t + \beta_n^r = 1$ (Eq. (1), `Papers.arxiv_2205_15710.StarRISConfig.pbm_energy_sum`).
   * Line-of-sight BS--RIS channel matrix $\mathbf{G} \in \mathbb{C}^{M \times N}$ (Eq. (2),
     `Papers.arxiv_2205_15710.losChannelMatrix`), RIS--UE fast-fading vector
     $\mathbf{h}_k = \sqrt{\beta_k} \mathbf{R}_{\mathrm{RIS}}^{1/2} \mathbf{z}_k \sim \mathcal{CN}(\mathbf{0}, \beta_k \mathbf{R}_{\mathrm{RIS}})$
     (Eq. (3), `Papers.arxiv_2205_15710.risChannelVec`,
     `Papers.arxiv_2205_15710.hasLaw_risChannelVec`), received-signal adjoint identity connecting
     Eq. (5) and Eq. (6) (`Papers.arxiv_2205_15710.cvecInner_risChannelVec_eq_cascadedChannelVec`),
     and uniform planar array (UPA) spatial correlation matrix $\mathbf{R}_{\mathrm{RIS}}$ (Eq. (4))
     using signal-processing normalized $\mathrm{sinc}(x) = \sin(\pi x)/(\pi x)$
     (`Papers.arxiv_2205_15710.normalizedSinc`,
     `Papers.arxiv_2205_15710.upaCorrelationMatrix`,
     `Papers.arxiv_2205_15710.normUpaCorrelationMatrix`), with positive semidefiniteness proved
     analytically via spherical averaging over $S^2 \subset \mathbb{R}^3$
     (`Papers.arxiv_2205_15710.posSemidef_sincDistMatrix`).
   * Symmetric phase-shift error distributions on $[-\pi, \pi)$
     (`Papers.arxiv_2205_15710.IsSymmetricPhaseErrorLaw`), instantiated for uniform phase noise
     ($m = 0$), zero-mean von Mises phase noise ($m = I_1(\kappa) / I_0(\kappa)$ via modified
     Bessel functions of the first kind), and zero phase noise ($m = 1$), together with the
     effective correlation $\widetilde{\mathbf{R}}_{\mathrm{RIS}} = m^2 \mathbf{R}_{\mathrm{RIS}} +
     (1 - m^2)\mathbf{I}_N$ and cascaded covariance
     $\bar{\mathbf{R}}_k = \beta_k \mathbf{G} \mathbf{\Phi}_k \widetilde{\mathbf{R}}_{\mathrm{RIS}}
     \mathbf{\Phi}_k^{\mathsf{H}} \mathbf{G}^{\mathsf{H}}$.
2. **Cascaded channel moments, UatF SNR, and Proposition 1 (Section II.B, Section III.A, Appendix A, Eqs. (7)–(8), (18)–(20))**:
   * Exact first- and second-order moments $\mathbb{E}[\bar{\mathbf{h}}_k] = \mathbf{0}$ and
     $\mathbb{E}[\bar{\mathbf{h}}_k \bar{\mathbf{h}}_k^{\mathsf{H}}] = \bar{\mathbf{R}}_k$ under
     i.i.d. symmetric phase errors and unit-diagonal $\mathbf{R}_{\mathrm{RIS}}$
     (`Papers.arxiv_2205_15710.integral_cascadedChannelVec_apply`,
     `Papers.arxiv_2205_15710.covariance_cascadedChannelVec`), unit average MRT transmit power
     $\mathbb{E}[\|\mathbf{f}_k\|^2] = 1$
     (`Papers.arxiv_2205_15710.integral_norm_sq_mrtPrecoder`), the information-theoretic UatF
     mutual-information rate lower bound $\log_2(1 + \gamma_k^{\mathrm{UatF}}) \le I(q_k; y_k)$ for
     Eqs. (5)–(7) using `InformationTheory.mutualInfoRV`
     (`PaperLib.InformationTheory.KullbackLeibler.MutualInformation`) and
     `TauCeti.Probability.properComplexGaussianMeasure`
     (`Papers.arxiv_2205_15710.uatf_mutualInfo_lower_bound`), the unconditional MRT desired-signal
     power identity `Papers.arxiv_2205_15710.mrt_signal_expectation_cascaded`, and the universal
     UatF SNR upper bound $\gamma_k^{\mathrm{UatF}} \le \gamma_k(\bar{\mathbf{R}}_k, \sigma_0)$
     (`Papers.arxiv_2205_15710.mrt_total_power_expectation_cascaded_ge`,
     `Papers.arxiv_2205_15710.uatfSNR_cascadedChannelVec_le_closedFormSNR`).
   * Exact proper complex Gaussian law $\bar{\mathbf{h}}_k \sim \mathcal{CN}(\mathbf{0}, \bar{\mathbf{R}}_k)$
     and exact Proposition 1 equality
     $\gamma_k = \mathrm{tr}^2(\bar{\mathbf{R}}_k) / (\mathrm{tr}(\bar{\mathbf{R}}_k^2) + \sigma_0 \mathrm{tr}(\bar{\mathbf{R}}_k))$
     under Maximum Ratio Transmission (MRT) precoding whenever $\bar{\mathbf{h}}_k$ is proper
     complex Gaussian (`Papers.arxiv_2205_15710.proposition1_snr`), in particular when
     $\mathbf{R}_{\mathrm{RIS}} = \mathbf{I}_N$
     (`Papers.arxiv_2205_15710.hasLaw_cascadedChannelVec_of_eye`,
     `Papers.arxiv_2205_15710.uatfSNR_cascadedChannelVec_of_eye`) or when phase errors vanish
     (`Papers.arxiv_2205_15710.hasLaw_cascadedChannelVec_zero_err`,
     `Papers.arxiv_2205_15710.uatfSNR_cascadedChannelVec_zero_err`), alongside the general-regime
     refutations (`Papers.arxiv_2205_15710.erratum_cascadedChannelVec_not_gaussian`,
     `Papers.arxiv_2205_15710.erratum_uatfSNR_ne_closedFormSNR_correlated`,
     `Papers.arxiv_2205_15710.erratum_uatfSNR_ne_closedFormSNR_standing_witness`).
3. **Alzer's inequality, Proposition 2 coverage approximation, and protocol ordering (Section III.B, Appendix B, Eqs. (9), (21)–(23))**:
   * Alzer's two-sided inequalities for the regularized gamma function $P(L, x)$ with
     $\eta = L(L!)^{-1/L}$ (`Papers.arxiv_2205_15710.alzer_upper_bound`,
     `Papers.arxiv_2205_15710.alzer_lower_bound`, reusing
     `PaperLib.Analysis.SpecialFunctions.AlzerGammaInequality`), unit-mean $\mathrm{Gamma}(L, L)$
     Chebyshev concentration as $L \to \infty$ (Eq. (21),
     `Papers.arxiv_2205_15710.tendsto_unitMeanGamma_tail_of_gt`,
     `Papers.arxiv_2205_15710.tendsto_unitMeanGamma_tail_of_lt`) and tail bounds
     (`Papers.arxiv_2205_15710.alzer_gamma_tail_bounds`), Proposition 2's binomial identity
     (Eqs. (9), (22)–(23), `Papers.arxiv_2205_15710.coverageApprox_eq_one_sub_pow`), phase
     invariance under $m = 0$ or $\mathbf{R}_{\mathrm{RIS}} = \mathbf{I}_N$
     (`Papers.arxiv_2205_15710.starRISCoverage_eq_of_effectiveCorrelation_one`), and the protocol
     hierarchy `Conventional RIS ≤ MS ≤ ES`
     (`Papers.arxiv_2205_15710.protocol_coverage_hierarchy`).
4. **Optimization `(P1)`, Wirtinger gradients (Lemma 1), and Projected Gradient Ascent (Section III.C, Appendix C, Eqs. (10)–(17), (24)–(29))**:
   * Compactness of the ES, MS, and fixed-amplitude phase feasible sets, continuity of the
     regularized coverage objective, existence of global maximizers for single-user, alternating
     phase-only, and total sum coverage with $\sup_{\mathrm{Conv.\,RIS}} \le \max_{\mathrm{MS}} \le
     \max_{\mathrm{ES}}$ (`Papers.arxiv_2205_15710.exists_global_maximizer_P1_es`,
     `Papers.arxiv_2205_15710.exists_global_maximizer_P1_ms`,
     `Papers.arxiv_2205_15710.exists_phase_maximizer_P1`,
     `Papers.arxiv_2205_15710.exists_phase_maximizer_P1_config`,
     `Papers.arxiv_2205_15710.starRIS_global_optimum_and_protocol_ordering`).
   * Real Fréchet derivatives and canonical `TauCeti.conjWirtingerDeriv` / `Complex.conjWirtingerGrad`
     (reusing `PaperLib.Analysis.Complex.WirtingerGradient`) conjugate Wirtinger derivatives of
     $S_k$, $I_k$, $\gamma_k$, and $P_c^k$
     (`Papers.arxiv_2205_15710.hasFDerivAt_snrSignalTerm`,
     `Papers.arxiv_2205_15710.hasFDerivAt_snrInterfTerm`,
     `Papers.arxiv_2205_15710.hasFDerivAt_closedFormSNR_pbm`,
     `Papers.arxiv_2205_15710.hasFDerivAt_coverageApprox_pbm`,
     `Papers.arxiv_2205_15710.conjWirtingerGrad_snrSignalTerm`,
     `Papers.arxiv_2205_15710.conjWirtingerGrad_snrInterfTerm`,
     `Papers.arxiv_2205_15710.conjWirtingerGrad_closedFormSNR`,
     `Papers.arxiv_2205_15710.conjWirtingerGrad_coverageApprox`,
     `Papers.arxiv_2205_15710.hasFDerivAt_coverageApprox_phase`).
   * Orthogonal projection onto the constant-modulus PBM torus via canonical `Complex.unitCircleProj`
     (`Papers.arxiv_2205_15710.projectComplexPBM_minimizes_sq_dist`), strict local ascent of both
     real-phase and complex Wirtinger PGA at any non-stationary phase configuration, and finite-step
     backtracking line search (`Papers.arxiv_2205_15710.exists_pgaPhaseStep_strict_increase`,
     `Papers.arxiv_2205_15710.exists_pgaComplexStep_strict_increase`,
     `Papers.arxiv_2205_15710.exists_backtracking_pgaPhaseStep_strict_increase`,
     `Papers.arxiv_2205_15710.exists_backtracking_pgaComplexStep_strict_increase`,
     `Papers.arxiv_2205_15710.starRIS_alternating_pga_step_guarantee`).
5. **Empirical simulation plots (Section IV)**:
   * Section IV of `arXiv:2205.15710v1` presents Monte Carlo numerical plots (`Fig. 2` and `Fig. 3`)
     evaluating the analytical expressions above; those empirical simulation plots are not
     formalized as theorems, while the 3GPP UMi / UPA system parameters from Section IV
     ($d_{\mathrm{H}} = d_{\mathrm{V}} = \lambda/8$, $\beta_n^t = 0.4$, $\beta_n^r = 0.6$) and
     protocol non-vacuity / strict separation (`Conventional RIS < MS`) are instantiated in the
     concrete witnesses in `Papers/arxiv_2205_15710/SystemWitnesses.lean`.

## Refuted Key Results

* **Proposition 1 (`Papazafeiropoulos_WCL2022-0862.tex:173-180`, Eq. (8) `\label{DE_SNR}`, `arXiv:2205.15710v1`) and Section II.B cascaded-channel Gaussianity (`Papazafeiropoulos_WCL2022-0862.tex:144`, `arXiv:2205.15710v1`)** — disproved under standard Lean axioms by `Papers.arxiv_2205_15710.erratum_cascadedChannelVec_not_gaussian`, `Papers.arxiv_2205_15710.erratum_uatfSNR_ne_closedFormSNR_correlated`, and the full standing-hypothesis multi-antenna interior Energy Splitting von Mises refutation `Papers.arxiv_2205_15710.erratum_uatfSNR_ne_closedFormSNR_standing_witness` (with standing-hypothesis non-vacuity witness `Papers.arxiv_2205_15710.intended_domain_proposition1_standing_witness`). On a correlated $N = 2$, $M = 1$ UPA STAR-RIS with $d_{\mathrm{H}} = d_{\mathrm{V}} = \lambda/4$ (normalized $\mathrm{sinc}(1/2) = 2/\pi$) and uniform phase errors ($m = 0$), the cascaded channel vector $\bar{\mathbf{h}}_k$ has fourth moment $8 + 16/\pi^2 > 8$, so $\bar{\mathbf{h}}_k \not\sim \mathcal{CN}(\mathbf{0}, \bar{\mathbf{R}}_k)$, and for $\sigma_0 = 1$ the exact UatF SNR with MRT precoding is $2/(3 + 8/\pi^2) \ne 2/3 = \gamma_k(\bar{\mathbf{R}}_k, 1)$; moreover, on the $M = 2, N = 2$ correlated UPA ($d_{\mathrm{H}} = d_{\mathrm{V}} = \lambda/8$) with interior ES amplitudes ($\beta_n^t = 2/5, \beta_n^r = 3/5$) and smooth von Mises phase noise ($\kappa = 1$, $0 < m < 1$), `uatfSNR < closedFormSNR` strictly. Exact equality holds in the Gaussian regimes ($\mathbf{R}_{\mathrm{RIS}} = \mathbf{I}_N$ or $\tilde{\phi} = \mathbf{0}$), and the closed-form expression is a universal upper bound $\gamma_k^{\mathrm{UatF}} \le \gamma_k(\bar{\mathbf{R}}_k, \sigma_0)$ (`Papers.arxiv_2205_15710.uatfSNR_cascadedChannelVec_le_closedFormSNR`). Dependent downstream claims omitted due to refuted Proposition 1 equality: None — Proposition 2 (`coverageApprox`), optimization problem `(P1)`, Lemma 1 (`wirtingerGradCoverage`), and Projected Gradient Ascent (`exists_pgaPhaseStep_strict_increase`, `exists_pgaComplexStep_strict_increase`) operate directly on the closed-form functional $\gamma_k(\bar{\mathbf{R}}_k, \sigma_0)$ (`closedFormSNR`) and are all formalized in full.

## Formalization Notes

Every discrepancy noted below was identified against the compiled LaTeX source
`Papazafeiropoulos_WCL2022-0862.tex` (`arXiv:2205.15710v1`) and is witnessed by a compiling
standard-Lean-axioms theorem on genuine system carriers in
`Papers/arxiv_2205_15710/ErrataWitnesses.lean`:

1. **Cascaded channel distribution and Proposition 1 SNR equality (`Papazafeiropoulos_WCL2022-0862.tex:144`, `173-180`, `318`, Eq. (8) & Eq. (20), `arXiv:2205.15710v1`)**:
   Line 144 states that $\bar{\mathbf{h}}_k = \mathbf{G} \mathbf{\Phi}_k^{\mathcal{X}} \widetilde{\mathbf{\Phi}}_k^{\mathcal{X}} \mathbf{h}_k$ is distributed as $\mathcal{CN}(\mathbf{0}, \bar{\mathbf{R}}_k)$, and Appendix A (Eq. (20), line 318) applies the complex Gaussian fourth-moment identity `[Bjoernson2017, Lem. B.14]` to derive Proposition 1 (Eq. (8)). Conditioned on $\widetilde{\mathbf{\Phi}}_k$, $\bar{\mathbf{h}}_k$ is proper complex Gaussian $\mathcal{CN}(\mathbf{0}, \beta_k \mathbf{G} \mathbf{\Phi}_k \widetilde{\mathbf{\Phi}}_k \mathbf{R}_{\mathrm{RIS}} \widetilde{\mathbf{\Phi}}_k^{\mathsf{H}} \mathbf{\Phi}_k^{\mathsf{H}} \mathbf{G}^{\mathsf{H}})$, so its unconditional mean is $\mathbf{0}$ and covariance is $\bar{\mathbf{R}}_k$ (`Papers.arxiv_2205_15710.integral_cascadedChannelVec_apply`, `Papers.arxiv_2205_15710.covariance_cascadedChannelVec`), and its MRT desired-signal power satisfies $|\mathbb{E}[\bar{\mathbf{h}}_k^{\mathsf{H}} \mathbf{f}_k]|^2 = \mathrm{tr}(\bar{\mathbf{R}}_k)$ unconditionally (`Papers.arxiv_2205_15710.mrt_signal_expectation_cascaded`). However, unconditionally over $(\widetilde{\mathbf{\Phi}}_k, \mathbf{h}_k)$, $\bar{\mathbf{h}}_k$ is a Gaussian mixture whenever $\mathbf{R}_{\mathrm{RIS}}$ is non-diagonal and $\lvert m \rvert < 1$. On the $N = 2$, $M = 1$ UPA carrier with $d_{\mathrm{H}} = d_{\mathrm{V}} = \lambda/4$ ($r_{01} = \mathrm{sinc}(1/2) = 2/\pi$) and uniform phase errors ($m = 0$), $\mathbb{E}[\|\bar{\mathbf{h}}_k\|^4] = 8 + 4\,\mathrm{sinc}^2(1/2) = 8 + 16/\pi^2 > 8$, and at $\sigma_0 = 1$ the true UatF SNR is $2/(3 + 8/\pi^2) < 2/3 = \gamma_k(\bar{\mathbf{R}}_k, 1)$ (`Papers.arxiv_2205_15710.erratum_cascadedChannelVec_not_gaussian`, `Papers.arxiv_2205_15710.erratum_uatfSNR_ne_closedFormSNR_correlated`); likewise, strict inequality holds on the $M = 2, N = 2$ interior-ES von Mises standing-hypothesis witness (`Papers.arxiv_2205_15710.erratum_uatfSNR_ne_closedFormSNR_standing_witness`, alongside the standing-hypothesis non-vacuity witness `Papers.arxiv_2205_15710.intended_domain_proposition1_standing_witness`). In general, Proposition 1's formula is an unconditional upper bound (`Papers.arxiv_2205_15710.uatfSNR_cascadedChannelVec_le_closedFormSNR`), with exact Gaussianity and SNR equality when $\mathbf{R}_{\mathrm{RIS}} = \mathbf{I}_N$ (`Papers.arxiv_2205_15710.hasLaw_cascadedChannelVec_of_eye`, `Papers.arxiv_2205_15710.uatfSNR_cascadedChannelVec_of_eye`) or when phase errors vanish (`Papers.arxiv_2205_15710.hasLaw_cascadedChannelVec_zero_err`, `Papers.arxiv_2205_15710.uatfSNR_cascadedChannelVec_zero_err`).
2. **Effective correlation matrix: phase-error expectation and unit-diagonal normalization (`Papazafeiropoulos_WCL2022-0862.tex:107`, `109`, `144`, Eq. (4), `arXiv:2205.15710v1`)**:
   Line 144 writes $\widetilde{\mathbf{R}}_{\mathrm{RIS}}^{\mathcal{X}} = \mathbb{E}[\mathbf{\Phi}_k^{\mathcal{X}} \mathbf{R}_{\mathrm{RIS}} \mathbf{\Phi}_k^{\mathsf{H},\mathcal{X}}] = m^2 \mathbf{R}_{\mathrm{RIS}} + (1 - m^2)\mathbf{I}_N$, while Eq. (4) prints $r_{ij} = d_{\mathrm{H}} d_{\mathrm{V}} \mathrm{sinc}(2\|\mathbf{u}_i - \mathbf{u}_j\|/\lambda)$ and line 107 specifies $\mathrm{tr}(\mathbf{R}_{\mathrm{RIS}}) = N$. The expectation is over the random unitary phase-error matrix $\widetilde{\mathbf{\Phi}}_k$ (rather than the deterministic PBM $\mathbf{\Phi}_k^{\mathcal{X}}$), and for any diagonal unitary $\widetilde{\mathbf{\Phi}}_k$, the diagonal entries of $\widetilde{\mathbf{\Phi}}_k \mathbf{R}_{\mathrm{RIS}} \widetilde{\mathbf{\Phi}}_k^{\mathsf{H}}$ equal $(\mathbf{R}_{\mathrm{RIS}})_{ii}$ whereas those of $m^2 \mathbf{R}_{\mathrm{RIS}} + (1 - m^2)\mathbf{I}_N$ equal $m^2 (\mathbf{R}_{\mathrm{RIS}})_{ii} + (1 - m^2)$, so equality on the diagonal for $\lvert m \rvert < 1$ holds if and only if $(\mathbf{R}_{\mathrm{RIS}})_{ii} = 1$ (matching $\mathrm{tr}(\mathbf{R}_{\mathrm{RIS}}) = N$ via `Papers.arxiv_2205_15710.normUpaCorrelationMatrix`). The repaired identity is proved in `Papers.arxiv_2205_15710.integral_phaseErrorMatrix_conj_mul_apply`, and the unnormalized counterexample ($r_{00} = 1/16 \ne 1$) is proved in `Papers.arxiv_2205_15710.erratum_phaseErrorMatrix_conj_mul_requires_unit_diag`.
3. **Missing summation index $n$ in Proposition 2 (`Papazafeiropoulos_WCL2022-0862.tex:200`, `341`, Eq. (9) & Eq. (23), `arXiv:2205.15710v1`)**:
   Both Eq. (9) and Eq. (23) print $\sum_{n=1}^{L} \binom{L}{n} (-1)^{n+1} e^{-\eta T / \gamma_k}$ without the index $n$ in the exponent (whereas Lemma 1, Eq. (17), and Appendix C, Eq. (25), differentiate using $-n \eta T / \gamma_k$). Since $\sum_{n=1}^{L} \binom{L}{n} (-1)^{n+1} = 1$ for every $L \ge 1$, omitting $n$ collapses the sum to $e^{-\eta T / \gamma_k} < 1 - (1 - e^{-\eta T / \gamma_k})^L$ for all $L \ge 2$, $\gamma_k > 0$, $T > 0$ (`Papers.arxiv_2205_15710.erratum_coverage_missing_index_n`). The repaired definition and exact binomial identity are formalized in `Papers.arxiv_2205_15710.coverageApprox` and `Papers.arxiv_2205_15710.coverageApprox_eq_one_sub_pow`.
4. **Wirtinger gradient of $I_k$ in Lemma 1 (`Papazafeiropoulos_WCL2022-0862.tex:254-255`, `368`, Eq. (16) vs. Eq. (29), `arXiv:2205.15710v1`)**:
   Eq. (16) omits the factor of $2$ on the first term (present in Appendix C, Eq. (29), $2\,\mathrm{tr}(\bar{\mathbf{R}}_k' \bar{\mathbf{R}}_k) + \sigma_0\,\mathrm{tr}(\bar{\mathbf{R}}_k')$, from differentiating $\mathrm{tr}(\bar{\mathbf{R}}_k^2)$) and prints scalar $\mathrm{tr}(\cdot)$ in place of the vector $\mathrm{diag}(\cdot) \in \mathbb{C}^N$ (used in Eq. (15) and Appendix C line 373). Both discrepancies are witnessed on the UPA LoS carrier in `Papers.arxiv_2205_15710.erratum_wirtingerGradInterf_factor_two` and `Papers.arxiv_2205_15710.erratum_wirtingerGradInterf_scalar_trace`, and the exact repaired gradient is proved in `Papers.arxiv_2205_15710.wirtingerGradInterf`, `Papers.arxiv_2205_15710.hasFDerivAt_snrInterfTerm`, and `Papers.arxiv_2205_15710.conjWirtingerDeriv_snrInterfTerm`.
5. **Amplitude factor in the PGA projection update (`Papazafeiropoulos_WCL2022-0862.tex:243`, Eq. (12), `arXiv:2205.15710v1`)**:
   Eq. (12) writes $\mathbf{s}_{k,l+1}^w = \beta_n^t \exp(j \arg(\tilde{\mathbf{s}}_{k,l+1}))$ in place of $\sqrt{\beta_n^k} \exp(j \arg(\tilde{\mathbf{s}}_{k,l+1}))$. At Section IV's split $\beta_n^t = 2/5, \beta_n^r = 3/5$, scaling by $\beta_n^k$ breaks both the PBM modulus $\sqrt{\beta_n^k}$ and energy conservation (`Papers.arxiv_2205_15710.erratum_pga_projection_amplitude`). The repaired orthogonal projection onto $\{w : \|w_n\| = \sqrt{\beta_n^k}\}$ is proved in `Papers.arxiv_2205_15710.projectComplexPBM` and `Papers.arxiv_2205_15710.projectComplexPBM_minimizes_sq_dist`.
6. **Omitted square root in Appendix A intermediate step (`Papazafeiropoulos_WCL2022-0862.tex:308`, Eq. (18), `arXiv:2205.15710v1`)**:
   Because $\mathbf{f}_k = \bar{\mathbf{h}}_k / \sqrt{\mathbb{E}[\|\bar{\mathbf{h}}_k\|^2]}$, the denominator inside $\mathbb{E}[\bar{\mathbf{h}}_k^{\mathsf{H}} \mathbf{f}_k]$ is $\sqrt{\mathbb{E}[\|\bar{\mathbf{h}}_k\|^2]} = \sqrt{\mathrm{tr}(\bar{\mathbf{R}}_k)}$ rather than $\mathbb{E}[\|\bar{\mathbf{h}}_k\|^2]$. Without the square root, Eq. (18) evaluates to $1 \ne \mathrm{tr}(\bar{\mathbf{R}}_k)$ whenever $\mathrm{tr}(\bar{\mathbf{R}}_k) \notin \{0, 1\}$ (`Papers.arxiv_2205_15710.erratum_mrt_signal_intermediate_step`); the exact derivation is proved in `Papers.arxiv_2205_15710.mrt_signal_expectation` and `Papers.arxiv_2205_15710.mrt_signal_expectation_cascaded`.
7. **Normalizing constant of the unit-mean $\mathrm{Gamma}(L, L)$ density (`Papazafeiropoulos_WCL2022-0862.tex:344`, Appendix B, `arXiv:2205.15710v1`)**:
   Line 344 prints the density of $\tilde{g} \sim \mathrm{Gamma}(L, L)$ with normalizing constant $L^{-L}/\Gamma(L)$ instead of $L^L/\Gamma(L)$, which integrates to $L^{-2L} < 1$ for every $L \ge 2$ (`Papers.arxiv_2205_15710.erratum_unitMeanGamma_pdf_constant`). The formalization uses Mathlib's `ProbabilityTheory.gammaMeasure (L : ℝ) (L : ℝ)` (`Papers.arxiv_2205_15710.unitMeanGamma_mean`, `Papers.arxiv_2205_15710.unitMeanGamma_variance`).
8. **Minor typographical notation harmonized in definitions (`Papazafeiropoulos_WCL2022-0862.tex:72`, `94-95`, `239`, `arXiv:2205.15710v1`)**:
   In Section II.A (line 72), the last entry of $\mathbf{\Phi}_k^{\mathrm{MS}}$ prints $\sqrt{\beta_N^t}$ instead of $\sqrt{\beta_N^k}$ (`StarRISConfig.pbm` uses `cfg.amp k`). In Section II.B (Eq. (2), lines 94–95), the LoS channel entry prints $2\pi/\mu$ in place of $2\pi/\lambda$ and omits outer grouping parentheses around the two terms (`losChannelMatrix` uses `2 * Real.pi / lam * (...)`). In Section III.C (line 239), $\mathbf{s}_{k,l}$ is described in prose as $[\phi_1^{k,l}, \dots, \phi_N^{k,l}]^\T$ whereas Eq. (12), Lemma 1, and Appendix C (Eq. (28)) differentiate and project with respect to the complex PBM diagonal $w_n = \sqrt{\beta_n^k} e^{j\phi_n^k}$; the formalization proves exact derivatives and strict local ascent for both the complex PBM diagonal (`wirtingerGradCoverage`, `exists_pgaComplexStep_strict_increase`) and the real phase vector (`realPhaseGradCoverage`, `exists_pgaPhaseStep_strict_increase`).

## Module Map

| Source Section | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Umbrella export | `Papers/arxiv_2205_15710.lean` | Re-exports all modules below |
| Section II.A–B, III.B (Eqs. (1)–(2), (4)) | `Papers/arxiv_2205_15710/Defs.lean` | `StarRISConfig`, `IsModeSwitching`, `IsConventionalRIS`, `losChannelMatrix`, `normalizedSinc`, `upaCorrelationMatrix`, `normUpaCorrelationMatrix`, `posSemidef_sincDistMatrix`, `vonMisesPhaseErrorMeasure`, `phaseErrorCF_vonMises`, `effectiveCorrelation`, `cascadedCovariance` |
| Section II.B, III.A, App. A (Eqs. (7)–(8), (18)–(20)) | `Papers/arxiv_2205_15710/ChannelAndSNR.lean` | `integral_phaseErrorMatrix_conj_mul_apply`, `cascadedChannelVec`, `integral_cascadedChannelVec_apply`, `covariance_cascadedChannelVec`, `uatfSNR`, `mrtPrecoder`, `closedFormSNR`, `proposition1_snr` |
| Section III.B, App. B (Eqs. (9), (21)–(23)) | `Papers/arxiv_2205_15710/Coverage.lean` | `alzerEta`, `alzer_upper_bound`, `alzer_lower_bound`, `tendsto_unitMeanGamma_tail_of_gt`, `tendsto_unitMeanGamma_tail_of_lt`, `alzer_gamma_tail_bounds`, `coverageApprox`, `coverageApprox_eq_one_sub_pow`, `starRISCoverage`, `totalStarRISCoverage`, `protocol_coverage_hierarchy` |
| Section III.C (`(P1)`, Eq. (10)) | `Papers/arxiv_2205_15710/Optimization.lean` | `esParamSet`, `msParamSet`, `phaseBoxSet`, `exists_global_maximizer_P1_es`, `exists_global_maximizer_P1_ms`, `exists_global_maximizer_total_es`, `exists_global_maximizer_total_ms`, `exists_phase_maximizer_P1`, `exists_phase_maximizer_P1_config` |
| Section III.C (Lemma 1), App. C (Eqs. (13)–(17), (24)–(29)) | `Papers/arxiv_2205_15710/WirtingerGrad.lean` | `wirtingerGradSignal`, `wirtingerGradInterf`, `wirtingerGradSNR`, `wirtingerGradCoverage`, `hasFDerivAt_coverageApprox_pbm`, `conjWirtingerDeriv_snrSignalTerm`, `conjWirtingerGrad_snrSignalTerm`, `conjWirtingerGrad_snrInterfTerm`, `conjWirtingerGrad_closedFormSNR`, `conjWirtingerGrad_coverageApprox`, `realPhaseGradCoverage`, `hasFDerivAt_coverageApprox_phase` |
| Section III.C (PGA Eqs. (11)–(12)) | `Papers/arxiv_2205_15710/GradientAscent.lean` | `projectComplexPBM`, `projectComplexPBM_minimizes_sq_dist`, `pgaComplexStep`, `pgaPhaseStep`, `exists_pgaPhaseStep_strict_increase`, `exists_pgaComplexStep_strict_increase`, `exists_backtracking_pgaPhaseStep_strict_increase`, `exists_backtracking_pgaComplexStep_strict_increase` |
| Section III.A (Eqs. (5)–(7) UatF capacity) | `Papers/arxiv_2205_15710/UatFCapacity.lean` | `uatf_mutualInfo_lower_bound` |
| Section II.B, III.A, App. A (Eqs. (3), (5)–(8), (18)–(20) UatF bounds) | `Papers/arxiv_2205_15710/UatFBounds.lean` | `risChannelVec`, `hasLaw_risChannelVec`, `cvecInner_risChannelVec_eq_cascadedChannelVec`, `hasLaw_cascadedChannelVec_of_eye`, `integral_norm_sq_mrtPrecoder`, `mrt_signal_expectation_cascaded`, `mrt_total_power_expectation_cascaded_ge`, `uatfSNR_cascadedChannelVec_le_closedFormSNR` |
| End-to-end system assembly | `Papers/arxiv_2205_15710/MainResults.lean` | `starRIS_end_to_end_system_performance`, `starRIS_global_optimum_and_protocol_ordering`, `starRIS_alternating_pga_step_guarantee` |
| Disproofs & counterexamples | `Papers/arxiv_2205_15710/ErrataWitnesses.lean` | `erratum_cascadedChannelVec_not_gaussian`, `erratum_uatfSNR_ne_closedFormSNR_correlated`, `erratum_uatfSNR_ne_closedFormSNR_standing_witness`, `erratum_phaseErrorMatrix_conj_mul_requires_unit_diag`, `erratum_coverage_missing_index_n`, `erratum_wirtingerGradInterf_factor_two`, `erratum_wirtingerGradInterf_scalar_trace`, `erratum_pga_projection_amplitude`, `erratum_mrt_signal_intermediate_step`, `erratum_unitMeanGamma_pdf_constant` |
| Intended-domain witnesses | `Papers/arxiv_2205_15710/SystemWitnesses.lean` | `intended_domain_pga_hypotheses_jointly_satisfied`, `intended_domain_multi_antenna_witness`, `intended_domain_proposition1_standing_witness`, `intended_domain_conventional_ris_and_strict_protocol_witness` |

## Source & Attribution

* **Title**: *Coverage Probability of STAR-RIS assisted Massive MIMO systems with Correlation and Phase Errors*
* **Authors**: Anastasios Papazafeiropoulos, Zaid Abdullah, Pandelis Kourtessis, Steven Kisseleff, and Ioannis Krikidis
* **Source**: [https://arxiv.org/abs/2205.15710](https://arxiv.org/abs/2205.15710) (`arXiv:2205.15710v1`, submitted 31 May 2022)
* **Copyright**: Copyright © 2022 the author(s), retained under the Creative Commons Attribution 4.0 International license.
* **License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) (full legal text: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
* **Disclaimer of Warranties**: In accordance with Section 5 of the CC BY 4.0 license, the source work and this formalization are provided "as-is" without warranties or representations of any kind, express or implied.
* **Modification / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2205_15710.lean` and `Papers/arxiv_2205_15710/` together with `README.md` (`## Formalization Notes`) constitute an AI-generated Lean 4 formalization adapted from the source preprint `arXiv:2205.15710v1`, translating its definitions, propositions, lemmas, and proofs into machine-checked Lean 4 code and documenting mathematical discrepancies under `## Formalization Notes`.
* **Non-Endorsement**: Neither the original authors nor arXiv endorse or are affiliated with this formalization.

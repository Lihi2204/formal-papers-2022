# Reinforcement Learning Algorithm for Mixed Mean Field Control Games (`arXiv:2205.02330v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, dynamic programming and Bellman equations,
stochastic approximation operators and step-size schedules, continuous-time Linear-Quadratic (LQ)
forward-backward stochastic differential equation (FBSDE) / Riccati analytic solutions, and
$\varepsilon$-Nash approximation results from *Reinforcement Learning Algorithm for Mixed Mean
Field Control Games* (`arXiv:2205.02330v4`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Reinforcement Learning Algorithm for Mixed Mean Field Control Games*
- **Author(s)**: Andrea Angiuli, Nils Detering, Jean-Pierre Fouque, Mathieu Lauriere, Jimin Lin
- **Copyright**: Copyright © 2022 Andrea Angiuli, Nils Detering, Jean-Pierre Fouque, Mathieu Lauriere, Jimin Lin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.02330 (`arXiv:2205.02330v4`); arXiv math.OC (2022; subsequent revision updated 2023-02-15)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All declarations are isolated inside `namespace Papers.arxiv_2205_02330` and exported through
[`Papers/arxiv_2205_02330.lean`](Papers/arxiv_2205_02330/) under standard Lean axioms. Section 5
also reports empirical Monte Carlo simulations and numerical plots (Figures 1–2), while general
convergence and propagation-of-chaos proofs are deferred by the authors to a companion manuscript
in preparation; all mathematical formulations, dynamic programming equations, analytic Riccati and
Brownian FBSDE solutions, global Pontryagin optimality verifications, and $\varepsilon$-Nash
reduction arguments presented in `arXiv:2205.02330v4` are formalized below.

### Formalized Content

1. **Discrete-time finite-space MFCG models & MKV Q-learning (Sections 2–4 & 5.1.1)**:
   - Asymptotic, stationary, and finite-horizon extended formulations (`mfcgAsymptoticCost`,
     `IsAsymptoticMFCGSolution`, `IsStationaryMFCGSolution`,
     `isAsymptoticMFCGSolution_iff_isStationaryMFCGSolution`, `mfcgExtendedCost`,
     `mfcgExtendedQStar`, `mfcgExtendedVStar`).
   - Infinite-horizon McKean–Vlasov (MKV) action-value function, contractive Bellman operator,
     fixed-point characterization (`mfcgActionValue`, `mfcgMKVBellmanOp`,
     `contractingWith_mfcgMKVBellmanOp`, `mfcgOptimalQ`), and diagonal-consistency verification for
     general policy-dependent limiting local distributions $\mu^{*,\mu}_{x,a}$
     (`mfcgActionValue_greedyOptimalQ_eq_mfcgOptimalQ_of_diag`,
     `mfcgActionValue_greedyOptimalQ_eq_mfcgOptimalQ_of_tendsto`,
     `witness_mkvBellman_nonconst`), plus finite-horizon extended dynamic programming verification
     linking `mfcgExtendedCost` to `mfcgExtendedVStar`, `mfcgExtendedQStar`, and
     `mfcgExtendedGreedyPolicy` (`mem_discreteSimplex_mfcgExtendedStateFlow`,
     `mfcgExtendedCost_eq_sum_suffixCost`, `mfcgExtendedCost_greedy_eq_sum_VStar_of_diag`,
     `mfcgExtendedActionValue_greedy_eq_QStar_of_diag`, `isLeast_mfcgExtendedCost_greedy`,
     `witness_extendedDP_nonconst`).
   - Three-timescale stochastic approximation drift operators (`saDriftP`, `saDriftT`), simplex
     invariance (`mem_discreteSimplex_saUpdateP`), and equilibrium fixed-point characterization
     (`threeTimescale_equilibrium_fixedPoint`).
   - Polynomial learning-rate schedules, strict timescale separation, Robbins–Monro exponent
     conditions, U3-MF-QL empirical updates, and a non-degenerate `Fin 2 × Fin 2` witness
     (`witness_equilibrium`).
2. **Continuous-time asymptotic LQ MFCG & Ornstein–Uhlenbeck stationary law (Section 5.1 & Appendix B.1)**:
   - Hamiltonian minimizer, Gateaux measure derivative, discounted HJB residual, and explicit
     quadratic Riccati coefficients $(\Gamma_2, \Gamma_1, \Gamma_0)$
     (`asymHJBResidual_asymValueFun_eq_zero`).
   - Closed-loop mean ODE trajectory (`asymMeanTraj`), unique fixed-point mean $\hat{m}$
     (`asymEquilMean_iff`), Ornstein–Uhlenbeck stationary measure
     $\mathcal{N}(\hat{m}, \sigma^2/(4\Gamma_2))$ (`asymEquilMeasure`,
     `asymEquilMeasure_eq_gaussianReal`, `invariant_ornsteinUhlenbeckKernel_asymEquil`),
     and rational evaluation on the Section 5.1 benchmark parameters (`benchmarkAsymLQParams`).
3. **Finite-player LQ model, limiting MFCG, and $\varepsilon$-Nash approximation (Appendix A)**:
   - Finite-player group Hamiltonian, pointwise control minimizer, general and diagonal adjoint
     BSDE drift matching (`hasDerivAt_finiteGroupHamiltonian_state_coord`,
     `neg_deriv_finiteGroupHamiltonian_coord_eq`, `hasDerivAt_finiteGroupHamiltonian_state`,
     `neg_deriv_finiteGroupHamiltonian_eq`), repaired Riccati ODE system
     $(\eta_t, \zeta_t, \psi_t, \xi_t, \phi_t)$, and large-group-count convergence
     $\zeta_t \to \mathrm{riccatiTanh}(c_1 + c_2, T, t)$ as $M \to \infty$
     (`tendsto_finiteZeta_atTop`).
   - Limiting continuous-time MFCG closed-loop Brownian Itô processes (`limitOptimalX`,
     `limitOptimalY`, `limitOptimalControl`), forward SDE, backward SDE, mean fixed point,
     global Pontryagin optimality (`limitOptimalControl_isLeast_cost`), and non-degenerate witness
     (`limitMFCG_nondegenerate_witness`).
   - Empirical-mean Itô SDEs under `limitFeedbackControl` (`isMultiItoProcess_groupEmpMean`,
     `isMultiItoProcess_globalEmpMean`), finite-player group cost decomposition
     (`finiteGroupCost_eq_control_add_state`), concrete $\varepsilon$-Nash approximation reduction
     (`isEpsNash_finiteGroupCost_of_approx_bounds`), and non-degenerate
     `MultiWienerSpace (Fin 2 × Fin 2)` witness (`epsilonNash_nondegenerate_witness`).
4. **Continuous-time Traders' Problem (Section 5.2 & Appendix B.2)**:
   - Deterministic Riccati constants, coupled mean ODE system, centered Riccati ODE, and
     benchmark parameters (`benchmarkTraderLQParams`).
   - Closed-loop Brownian FBSDE solution (`traderOptimalX`, `traderOptimalY`, `traderOptimalZ`,
     `traderOptimalControl`), forward SDE, terminal condition, backward SDE, expectations,
     exact terminal-time variance formula (`variance_traderOptimalX`), global Pontryagin
     optimality (`traderOptimalControl_isLeast_cost`), and canonical Wiener-space witness
     (`traderProblem_nondegenerate_witness`).
   - Deterministic Itô-to-Wiener identification (`itoIntegral_det_ae_eq_wienerIntegralL2`),
     independence from $\mathcal{F}_0$ (`indepFun_itoIntegral_det_of_stronglyMeasurable_zero`),
     exact Gaussian marginal law of the optimal trader inventory $X_t$ (`hasLaw_traderOptimalX`),
     and non-degenerate $\sigma_0^2 > 0$ Gaussian benchmark witness
     (`traderGaussian_nondegenerate_witness`).
   - Finite-player self-financing portfolio wealth identity (`integral_traderPortfolioWealth_sub`,
     `traderFiniteObjective_eq`) and non-degenerate multi-Brownian witness
     (`traderWealth_nondegenerate_witness`).

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
| --- | --- | --- |
| Sections 2–4 & 5.1.1 (Discrete MFCG, MKV Q-learning, U3-MF-QL) | [`DiscreteMFCG.lean`](Papers/arxiv_2205_02330/DiscreteMFCG.lean) | `IsAsymptoticMFCGSolution`, `mfcgMKVBellmanOp`, `contractingWith_mfcgMKVBellmanOp`, `threeTimescale_equilibrium_fixedPoint`, `isRobbinsMonroStepSize_learningRatePow_iff`, `witness_equilibrium` |
| Sections 3.1–3.2 (MKV Bellman & extended DP verification) | [`DiscreteBellmanVerify.lean`](Papers/arxiv_2205_02330/DiscreteBellmanVerify.lean) | `mfcgAsymptoticCost_greedyOptimalQ_eq_inf_of_diag`, `mfcgActionValue_greedyOptimalQ_eq_mfcgOptimalQ_of_tendsto`, `mfcgExtendedCost_eq_sum_suffixCost`, `mfcgExtendedCost_greedy_eq_sum_VStar_of_diag`, `isLeast_mfcgExtendedCost_greedy`, `witness_mkvBellman_nonconst`, `witness_extendedDP_nonconst` |
| Section 5.1 & Appendix B.1 (Asymptotic LQ MFCG) | [`AsymptoticLQ.lean`](Papers/arxiv_2205_02330/AsymptoticLQ.lean) | `asymGamma2`, `asymGamma1`, `asymGamma0`, `asymHJBResidual_asymValueFun_eq_zero`, `asymMeanTraj`, `asymEquilMean_iff`, `invariant_ornsteinUhlenbeckKernel_asymEquil`, `benchmarkAsymLQParams` |
| Appendix A.1 (Finite-player LQ model) | [`FinitePlayerLQ.lean`](Papers/arxiv_2205_02330/FinitePlayerLQ.lean) | `finiteGroupHamiltonian`, `neg_deriv_finiteGroupHamiltonian_coord_eq`, `riccatiTanh`, `finiteEta`, `finiteZeta`, `finitePsi`, `finiteXi`, `finitePhi`, `finiteAnsatz_drift_eq_eqY`, `tendsto_finiteZeta_atTop` |
| Appendix A.2 (Limiting continuous-time MFCG) | [`LimitMFCG.lean`](Papers/arxiv_2205_02330/LimitMFCG.lean) | `limitMeanTraj`, `limitOptimalX`, `limitOptimalY`, `limitOptimalControl`, `limitOptimalControl_isLeast_cost`, `limitMFCG_nondegenerate_witness` |
| Appendix A.3 ($\varepsilon$-Nash approximation) | [`EpsilonNash.lean`](Papers/arxiv_2205_02330/EpsilonNash.lean) | `isMultiItoProcess_groupEmpMean`, `isMultiItoProcess_globalEmpMean`, `finiteGroupCost_eq_control_add_state`, `IsEpsNashEquilibrium`, `isEpsNash_finiteGroupCost_of_approx_bounds`, `paper_empMean_sde_discrepancy`, `epsilonNash_nondegenerate_witness` |
| Section 5.2 & Appendix B.2 (Traders' Riccati ODEs) | [`TradersRiccati.lean`](Papers/arxiv_2205_02330/TradersRiccati.lean) | `traderB`, `traderC`, `traderD`, `traderR`, `traderEtaBar`, `traderMeanX`, `traderMeanY`, `traderEta`, `traderPsi`, `benchmarkTraderLQParams` |
| Section 5.2 & Appendix B.2 (Traders' FBSDE & optimality) | [`TradersProblem.lean`](Papers/arxiv_2205_02330/TradersProblem.lean) | `traderMFCGCost`, `traderOptimalX`, `traderOptimalY`, `traderOptimalZ`, `traderOptimalControl`, `variance_traderOptimalX`, `traderOptimalControl_isLeast_cost`, `traderProblem_nondegenerate_witness` |
| Section 5.2 & Appendix B.2 (Traders' Gaussian marginal law) | [`TradersGaussian.lean`](Papers/arxiv_2205_02330/TradersGaussian.lean) | `hasLaw_itoIntegral_det`, `indepFun_itoIntegral_det_of_stronglyMeasurable_zero`, `hasLaw_traderOptimalX`, `traderGaussian_nondegenerate_witness` |
| Section 5.2 (Traders' self-financing wealth) | [`TradersWealth.lean`](Papers/arxiv_2205_02330/TradersWealth.lean) | `traderPortfolioWealth`, `integral_traderPortfolioWealth_sub`, `traderFiniteObjective_eq`, `traderWealth_nondegenerate_witness` |

## Formalization Notes

Four minor algebraic and typographical discrepancies in the compiled source (`arXiv:2205.02330v4`)
were identified, verified with explicit Lean witnesses under standard Lean axioms, and repaired in
the formalization:

1. **Initial-condition coefficient in $m_t^{\hat\alpha,\mu}$ (`main.tex:899`, Appendix B.1, , `arXiv:2205.02330v1`)**:
   For a fixed flow $\mu$ with mean $m$ and initial mean $m_0^{\hat\alpha,\mu}$, the linear ODE
   $\dot{m}_t^{\hat\alpha,\mu} = -2\Gamma_2 m_t^{\hat\alpha,\mu} - \Gamma_1$ is written as
   $$m_t^{\hat\alpha,\mu} = -\frac{\Gamma_1}{2\Gamma_2} + \left(m_0^{\hat\alpha,\mu} + \frac{\Gamma_1}{\Gamma_2}\right)\mathrm{e}^{-2\Gamma_2 t},$$
   omitting a factor of $2$ in the denominator of $\Gamma_1/\Gamma_2$ inside the exponential
   prefactor. At $t = 0$ this evaluates to $m_0^{\hat\alpha,\mu} + \Gamma_1/(2\Gamma_2) \ne m_0^{\hat\alpha,\mu}$
   whenever $\Gamma_1 \ne 0$ (proved in `Papers.arxiv_2205_02330.paper_asymMeanTraj_zero_ne` and
   evaluated on `benchmarkAsymLQParams` in
   `Papers.arxiv_2205_02330.paper_asymMeanTraj_initial_discrepancy`, giving $m_0 - 20/83 \ne m_0$).
   The unique solution satisfying the initial condition is
   $$m_t^{\hat\alpha,\mu} = -\frac{\Gamma_1}{2\Gamma_2} + \left(m_0^{\hat\alpha,\mu} + \frac{\Gamma_1}{2\Gamma_2}\right)\mathrm{e}^{-2\Gamma_2 t},$$
   formalized as `Papers.arxiv_2205_02330.asymMeanTraj` (`hasDerivAt_asymMeanTraj`,
   `asymMeanTraj_zero`, `tendsto_asymMeanTraj`). Because $\Gamma_2 > 0$, the asymptotic limit
   $-\Gamma_1/(2\Gamma_2)$ and resulting equilibrium mean $\hat{m}$ are unaffected.

2. **Swapped right-hand sides and cross-term in the finite-player Riccati ODE system (`main.tex:700-712`, Appendix A.1,  and `\eqref{ODE1}`, `arXiv:2205.02330v4`)**:
   Substituting $Y_t^{m,n} = \eta_t X_t^{m,n} + \phi_t \bar{\mu}_t + \xi_t \bar{\mu}_t^m$ into
   the diagonal adjoint BSDE `\eqref{eqY}` (`main.tex:659`) and equating coefficients of
   $\bar{\mu}_t$ and $\bar{\mu}_t^m$ gives
   $$\phi'_t - \phi_t^2 - 2\phi_t(\eta_t + \xi_t) = c_1\left(1 - \frac{1}{M}\right), \qquad \xi'_t - \xi_t^2 - 2\eta_t\xi_t = -c_2 + \frac{1}{M}c_1.$$
   In `main.tex:701-702`, the right-hand sides of the $\phi_t$ and $\xi_t$ equations are swapped
   and the cross-term $2\phi_t(\eta_t + \xi_t)$ is printed as $2\phi_t(\eta_t + \phi_t)$, so in
   `\eqref{ODE1}` (`main.tex:710`, which also prints $\xi_T = 0$ for $\zeta_T = 0$) $\zeta_t = \eta_t + \xi_t$ is written as solving
   $\zeta'_t - \zeta_t^2 = -\frac{1}{M}c_1$ (vanishing as $M \to \infty$). In fact
   $$\zeta'_t - \zeta_t^2 = -c_2 - \left(1 - \frac{1}{M}\right)c_1, \quad \zeta_T = 0,$$
   so $\zeta_t \to \mathrm{riccatiTanh}(c_1 + c_2, T, t) > 0$ (for $t < T$) as $M \to \infty$,
   and whenever $\bar{\mu}_t^m = \bar{\mu}_t$ the finite-player adjoint ansatz agrees identically
   with the limiting MFCG adjoint for all $M$ (`finiteAnsatz_eq_decomp`,
   `finiteAnsatz_eq_limit_of_eq`). The discrepancy is proved at $M = 2, c_1 = 1, c_2 = 1, T = 1$
   in `Papers.arxiv_2205_02330.paper_ode1_discrepancy`, and the repaired system is formalized by
   `finiteEta`, `finiteZeta`, `finitePsi`, `finiteXi`, `finitePhi` with ODE proofs
   `hasDerivAt_finiteEta`–`hasDerivAt_finitePhi`, exact BSDE drift matching
   `finiteAnsatz_drift_eq_eqY`, and limit `tendsto_finiteZeta_atTop`.

3. **Off-diagonal Kronecker deltas in the finite-player adjoint BSDE (`main.tex:647-650`, Appendix A.1, , `arXiv:2205.02330v4`)**:
   When differentiating the group Hamiltonian $H^{m,n}$ with respect to $x^{m',n'}$ for the
   general adjoint BSDE drift $-\partial_{x^{m',n'}} H^{m,n}$, `main.tex:648-649` prints
   $\delta_{\{m'=m, k=n'=n\}}$ and $\delta_{\{m'=m, n'=n\}}$ instead of $\delta_{\{m'=m, k=n'\}}$
   and $\delta_{\{m'=m\}}$. Both expressions agree on the diagonal $(m', n') = (m, n)$ used in
   `\eqref{eqY}` (`main.tex:657`), so the diagonal adjoint drift and Riccati analysis are
   unaffected, whereas off the diagonal at $m' = m$, $n' \ne n$ the printed expression drops
   $-c_2\bar{\mu}^m$ and the $k = n'$ term. The exact general derivative is proved in
   `hasDerivAt_finiteGroupHamiltonian_state_coord` and `neg_deriv_finiteGroupHamiltonian_coord_eq`,
   and the off-diagonal discrepancy at $M = 2, N = 2, m = 0, n = 0, m' = 0, n' = 1$ is proved in
   `Papers.arxiv_2205_02330.paper_nondiag_adjoint_discrepancy`.

4. **Diffusion factor $\sigma$ and limiting mean $\bar{\mu}_t^\infty$ in the empirical-mean SDEs (`main.tex:784-790`, Appendix A.3, , `arXiv:2205.02330v4`)**:
   When averaging $dX_t^{m,n} = [\eta_t^\infty(\bar{\mu}_t^\infty - X_t^{m,n}) - \phi_t^\infty \bar{\mu}_t^\infty]\,dt + \sigma\,dW_t^{m,n}$ (`main.tex:775-780`) over group $m$ and over the whole population, `main.tex:785, 789` omit the factor $\sigma$ on the Brownian sums and print $\bar{\mu}_t$ in place of $\bar{\mu}_t^\infty$ (which also drops the $\eta_t^\infty(\bar{\mu}_t^\infty - \bar{\mu}_t)$ drift term in the global-average SDE at `main.tex:789`). The exact drift and diffusion identities are formalized in `groupAvg_limitFeedbackControl`, `globalAvg_limitFeedbackControl`, `isMultiItoProcess_groupEmpMean`, and `isMultiItoProcess_globalEmpMean`, and the discrepancy against `main.tex:785, 789` is proved at concrete positive parameters $M = 2, N = 2, c_1 = 4, c_2 = 1, \sigma = 1/2, T = 1, x_0 = 1, t = 0$ in `Papers.arxiv_2205_02330.paper_empMean_sde_discrepancy`.

# On the Discrete Equation Model for Compressible Multiphase Fluid Flows

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Marco Petrella, Rémi Abgrall, and Siddhartha Mishra, *On the discrete
equation model for compressible multiphase fluid flows* (`arXiv:2204.01083v1`).

All sound definitions, propositions, theorems, and analytic/algebraic derivations in Sections 2–5
and Appendices A–D are formalized under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) inside namespace `Papers.arxiv_2204_01083`. Two statement discrepancies in the
source preprint are formally refuted by compiling counterexamples under standard Lean axioms and
replaced by sharp verified counterparts (detailed under `## Formalization Notes` below): (1) the
printed off-diagonal two-point interface probability event display in Section 3 (`main.tex:432` and
`main.tex:440`), and (2) the spatially varying $r_{i-1/2}^n \neq r_{i+1/2}^n$ case of
Proposition 4 (`main.tex:945-1032`).

## Source & Attribution

- **Title**: *On the discrete equation model for compressible multiphase fluid flows*
- **Author(s)**: Marco Petrella, Remi Abgrall, Siddhartha Mishra
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain
  Dedication.
- **Source**: https://arxiv.org/abs/2204.01083 (`arXiv:2204.01083v1`); DOI:
  https://doi.org/10.1016/j.jcp.2023.111974
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication
  (https://creativecommons.org/publicdomain/zero/1.0/, legal code:
  https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of
  CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Formalization Notes

### Refuted Claims and Sharp Counterparts

- **Off-diagonal two-point interface probability event (Section 3, `main.tex:432` and
  `main.tex:440`, `arXiv:2204.01083v1`):** The printed display defines
  $\mathcal{P}_{i+1/2}[\Sigma_p, \Sigma_q] := \mathcal{P}_{i+1/2}[\{X^{(p)}(x_{i+1/2}^+, t^n) =
  1,\, X^{(q)}(x_{i+1/2}^-, t^n) = 0\}]$ for $p \neq q$, which under a binary phase partition
  ($X^{(p)} + X^{(q)} = 1$) collapses to the diagonal probability
  $\mathcal{P}_{i+1/2}[\Sigma_p, \Sigma_p]$ and violates the row marginal consistency identity
  (Proposition 1, `main.tex:586`) on open non-mixing closure-saturated phase domains
  $D_0 = (0, 1/2)$, $D_1 = (1/2, 1)$ in $(0, 1)$ under `ProbabilityTheory.unitUniformMeasure`,
  where $\mathcal{P}[\Sigma_0, \Sigma_0] + \mathcal{P}_{\mathrm{printed}}[\Sigma_0, \Sigma_1] = 1
  \neq 1/2 = \alpha_0$. Disproof theorems:
  `Papers.arxiv_2204_01083.literalDisplayEventProb_eq_interfaceEventProb_diag` and
  `Papers.arxiv_2204_01083.exists_open_nonmixing_saturated_literalDisplay_ne` (unconditional
  `0`-hypothesis standing-hypothesis non-vacuity witnesses:
  `Papers.arxiv_2204_01083.exists_open_nonmixing_saturated_literalDisplay_ne` and
  `Papers.arxiv_2204_01083.interfaceEventProb_nonvacuity_witness`, alongside the general
  probability-space theorem
  `Papers.arxiv_2204_01083.interfaceEventProb_isConsistentInterfaceProb`).
  The formalization defines `Papers.arxiv_2204_01083.interfaceEventProb` ($\mu.\mathrm{real}(EL_p
  \cap ER_q)$, i.e. $\{X^{(p)}(x^-) = 1, X^{(p)}(x^+) = 0\}$), matching the marginal consistency
  identities in Proposition 1 and Appendix A (`main.tex:1456`). Downstream results not
  formalized (depend on the refuted literal display): None.

- **Forward Euler hyperbolic monotonicity for spatially varying $r$ (Proposition 4,
  `main.tex:945-1032`, `arXiv:2204.01083v1`):** While the forward Euler hyperbolic update
  $(\alpha_k \mathbf{U}_k)_i^{n+1}(r_L, r_R)$ is affine in $(r_L, r_R) \in [0, 1]^2$, the left
  and right cell interfaces enter the flux difference with opposite signs, and `main.tex:1024`
  treats $(\mathcal{P}_{i-1/2}^{(k)}(r_{i-1/2}^n), \mathcal{P}_{i+1/2}^{(k)}(r_{i+1/2}^n))$ as
  lying on the diagonal segment between $(0, 0)$ and $(1, 1)$ rather than the square $[0, 1]^2$.
  When $r_{i-1/2}^n \neq r_{i+1/2}^n$ and the left and right interface sensitivity slopes have
  opposite signs, the update can exit $[\min\{U_i^{k,n+1}(0), U_i^{k,n+1}(1)\},
  \max\{U_i^{k,n+1}(0), U_i^{k,n+1}(1)\}]$ even when all volume fractions are saturated and all
  numerical fluxes and Lagrangian fluxes are strictly positive. Disproof theorems:
  `Papers.arxiv_2204_01083.exists_not_mem_Icc_demOneParamFEStep` (with $\alpha_{i-1} = (1/4,
  3/4)$, $\alpha_i = (1/2, 1/2)$, $\alpha_{i+1} = (3/4, 1/4)$, strictly positive fluxes
  $F \equiv 1$, Lagrangian fluxes $F^{\mathrm{lag}} \equiv 1/2$, $\Delta t / \Delta x = 1$,
  $U_i^n = 9/8$, and $(r_{i-1/2}^n, r_{i+1/2}^n) = (1, 0) \in [0, 1]^2$, giving
  $U(0, 0) = U(1, 1) = 1$ yet $U(1, 0) = 9/8 \notin [1, 1]$) and
  `Papers.arxiv_2204_01083.exists_not_mem_Icc_demOneParamFEStep_hllc` (with 3-component
  stiffened-gas HLLC fluxes, $\gamma = (7/5, 22/5)$, $\pi_0 = (0, 0)$, $\Delta t = 1/10$,
  $\Delta x = 1$, and $(r_L, r_R) = (1, 0)$), alongside the standing-hypothesis non-vacuity witness
  `Papers.arxiv_2204_01083.demOneParamFEStep_nonvacuity_witness`. Sharp positive counterparts are
  proved for spatially uniform $r_{i-1/2}^n = r_{i+1/2}^n = r \in [0, 1]$
  (`Papers.arxiv_2204_01083.demOneParamFEStep_diag_mem_Icc`), arbitrary $(r_L, r_R) \in
  [0, 1]^2$ via four-corner enclosure
  (`Papers.arxiv_2204_01083.demOneParamFEStep_mem_Icc_fourCorner`), and same-sign interface
  sensitivities (`Papers.arxiv_2204_01083.demOneParamFEStep_mem_Icc_of_mul_nonneg`).
  Downstream results not formalized (depend on the refuted spatially varying case of Proposition 4):
  None.

### Hypothesis Clarifications

- **Wave-consistency hypothesis in Proposition 5 (`Papers.arxiv_2204_01083.IsWaveConsistentContactSolver`):**
  Proposition 5 characterizes the relaxation equilibrium variety via vanishing of the cell-wise
  relaxation residual `cellRelaxResidual`, showing `cellRelaxResidual = 0 ↔ L.u = R.u ∧ L.p = R.p`
  in `Papers.arxiv_2204_01083.cellRelaxResidual_eq_zero_iff_mechEquil`. In addition to the
  flux-vector splitting identity (`Papers.arxiv_2204_01083.cellRelaxResidual_of_fluxSplitting`),
  the formalization makes explicit the solver regularity hypothesis via the typeclass
  `Papers.arxiv_2204_01083.IsWaveConsistentContactSolver`, which requires positive left and right
  wave impedances $m_L, m_R > 0$ coupling pressure and velocity jumps across the contact wave
  ($p^* - p_L = m_L (u_L - \sigma)$ and $p^* - p_R = m_R (\sigma - u_R)$) whenever
  $\rho_L, \rho_R, a_L, a_R > 0$. This typeclass is instantiated for both the acoustic solver
  (`instIsWaveConsistentContactSolverAcoustic`) and the Toro HLLC solver
  (`instIsWaveConsistentContactSolverHllc`), and the corresponding equilibrium equivalence is also
  proved directly for the exact stiffened-gas Riemann solver (`exactRiemann_mechEquil_of_root`).

### Display and Notation Divergences

- **Ensemble total energy notation (Section 2.1, `main.tex:159`):** The ensemble average
  $\mathcal{E}[X^{(k)} \rho^{(k)} E^{(k)}]$ differs from $\alpha_k \rho_k E_k$ by the kinetic energy
  fluctuation $\frac{1}{2}(\mathcal{E}[X^{(k)} \rho^{(k)} {u^{(k)}}^2] - \alpha_k \rho_k u_k^2)$,
  which vanishes whenever $u^{(k)}$ is constant on $\{X^{(k)} \neq 0\}$
  (`Papers.arxiv_2204_01083.ensembleConsState_decomposition`,
  `Papers.arxiv_2204_01083.ensembleConsState_eq_of_const_velocity`).
- **Control-volume and semi-discrete index/factor typos (Section 2.2, `main.tex:288,
  304, 410, 411`):** Line 288 omits the $1/\Delta x$ factor before the outer boundary integrals
  (restored in line 306); lines 304 and 410 swap the cell-face flux arguments $(i-1, i)$ and
  $(i, i+1)$ (corrected in the Section 3 conservative-flux and ensemble semi-discrete displays);
  and line 411 writes $N_{\mathrm{int}}(\omega) / (2\Delta x)$ for the relaxation factor where lines
  567, 851, and 1716 write $N_{\mathrm{int}}(\omega) / \Delta x$.
- **Flux indicator index and tie-breaking (Section 3, `main.tex:448`):**
  $\beta_{i+1/2}^{(p,q)}$ is printed with $U_{i+1}^{(l)}$ in place of $U_{i+1}^{(q)}$ and with
  overlapping branches at $\sigma = 0$; formalized as
  `Papers.arxiv_2204_01083.contactFluxIndicator` (`if 0 ≤ σLR then 1 else -1`).
- **Interfacial velocity pressure-jump variable (Section 4.1, `main.tex:872`):** $u_I$ is
  printed with $(u_l - u_k)$ in the acoustic pressure-jump term instead of $(p_l - p_k)$ as derived
  in Appendix B.3.1 (`main.tex:1889`, `Papers.arxiv_2204_01083.interfacialVelocity`; non-equality
  witnessed by `Papers.arxiv_2204_01083.interfacialVelocity_ne_printed`).
- **Continuous-limit energy flux sign (Section 4.1, `main.tex:893`):** The dispersed
  non-conservative energy term is printed as $-r \partial_x(p_I u_I \alpha_k)$ on the right-hand
  side, whereas Appendix B.3.2 (`main.tex:1935`) derives $+r \partial_x(\alpha_k p_I u_I)$, yielding
  the conservative form at $r = 1$ noted in Remark 3 (`main.tex:898`,
  `Papers.arxiv_2204_01083.oneParamContLimitResidual`,
  `Papers.arxiv_2204_01083.oneParamContLimitResidual_one`; sign distinction proved in
  `Papers.arxiv_2204_01083.oneParamContLimitResidual_one_ne_printed_minus`).
- **Appendix B.1 star-pressure sum and antisymmetric speed swap (Appendix B.1,
  `main.tex:1620, 1667, 1683`):** The intermediate sum $p^*_{lk} + p^*_{kl}$ is printed with
  same-phase products $Z_k p_k + Z_l p_l$ instead of the cross-impedance average $Z_k p_l + Z_l p_k$
  from the interfacial pressure definition (`main.tex:1600`,
  `Papers.arxiv_2204_01083.acousticStarPressure_add_swap`,
  `Papers.arxiv_2204_01083.acousticStarPressure_add_swap_ne_samePhase_sec5`), and line 1620
  prints $AS(L, R) = -AS(L, R)$ for $AS(R, L) = -AS(L, R)$
  (`Papers.arxiv_2204_01083.acousticAntiSymSpeed_swap`).
- **Appendix B.3 notation typos and dispersed-limit equilibrium condition (`main.tex:1804, 1926,
  1930-1931, 1935`):** Line 1804 prints $(\beta_{i+1/2}^{(p,q)})^-$ for
  $(-\beta_{i+1/2}^{(p,q)})^+$; line 1926 repeats $\alpha^{disp}_{lk}$ for $\alpha^{disp}_{kl}$ and
  writes $+$ between the two terms instead of $-$ (`dispLagFlux_sum_eq_coeff`); lines 1930–1931
  write $|\sigma_i^\pm|$ in the denominator for $|\sigma_i|$; and line 1935 converges to
  $(\partial_x \alpha_k) [-u_I, 0, p_I, p_I u_I]^T$ at mechanical equilibrium ($u_k = u_l$,
  $p_k = p_l$, equilibrium-restricted convergence proved in
  `Papers.arxiv_2204_01083.tendsto_dispLagFlux_div_dx`), whereas off equilibrium
  $\alpha_k (F^{\mathrm{lag}}_{lk} - F^{\mathrm{lag}}_{kl}) \neq 0$ leaves a nonzero $O(1/\Delta x)$
  relaxation term and prevents convergence as $\Delta x \to 0^+$ (proved generally in
  `Papers.arxiv_2204_01083.not_tendsto_dispLagFlux_div_dx_of_offEquil` and witnessed concretely in
  `Papers.arxiv_2204_01083.exists_not_tendsto_dispLagFlux_div_dx`).
- **Section 5 & Appendix D minor notation typos (`main.tex:1094, 1123, 2070, 2103, 2105`):**
  Line 1094 writes $\gamma_1 = 1.4\,\mathrm{Pa}$ and $\pi_l$ (for $\pi_2$); line 1123 repeats
  $p_L = 10^5$ for $p_R = 10^5$; line 2070 writes $u_i'$ for $u_I'$; line 2103 writes $u_k$ for
  $u_{0,k}$; and line 2105 omits $\frac{d}{dt}$ before $(1/\rho_k)$ inside the integral defining
  $\overline{p'_I}$.
- **Numerical experiments (Section 5, `main.tex:1083-1416`):** Empirical
  simulation trajectories reported in Figures 5–13 (`main.tex`) are outside the scope of formal
  proof, while all analytical initial-condition constants, stiffened-gas EOS parameters, sound-speed
  benchmarks, mixture quantities, nearly-pure asymptotic formulas, piecewise regime profiles, and
  `1`-Lipschitz unit-interval clamping bounds (Section 5.5) are formalized.

## Module Map

- [`Papers/arxiv-2204.01083.lean`](Papers/arxiv_2204_01083/): top-level umbrella module re-exporting
  all seven formalization modules.
- [`EulerThermodynamics.lean`](Papers/arxiv_2204_01083/EulerThermodynamics.lean): 1D compressible Euler equations
  (Section 2.1), moving-interval Reynolds transport, multi-subcell control-volume conservation
  balance (Section 2.2), general and stiffened-gas thermodynamics, mixture quantities, and Section 5
  benchmark parameters.
- [`EulerEnsemble.lean`](Papers/arxiv_2204_01083/EulerEnsemble.lean): open-set phase partitions (Section 2.1),
  measure-theoretic ensemble averages, piecewise-smooth phasic control-volume conservation balance,
  and alternating-subcell interior jump summation (Table 1, Section 2).
- [`ProbabilityConvexity.lean`](Papers/arxiv_2204_01083/ProbabilityConvexity.lean): two-point cell-interface probability
  matrices (Section 3), marginal consistency (Proposition 1), extremal stratified (Remark 1) and
  dispersed (Proposition 2) bounds, Fréchet–Hoeffding copula realizations, local convexity (Theorem 3,
  Appendix A), nearly-pure phase formulas, and `1`-Lipschitz unit-interval clamping (Section 5.5).
- [`RiemannEquilibrium.lean`](Papers/arxiv_2204_01083/RiemannEquilibrium.lean): interfacial Lagrangian fluxes (Sections 2,
  4.3, and 5), acoustic (Appendix B.1), Toro HLLC, and stiffened-gas exact Riemann solvers,
  continuous-limit relaxation source derivation (Appendix B.1), and the solver-invariant mechanical
  equilibrium variety and Maxwellian embeddings (Section 4.3, Proposition 5, Appendix C).
- [`SchemeAndLimit.lean`](Papers/arxiv_2204_01083/SchemeAndLimit.lean): flux indicators (Section 3, Figure 2),
  semi-discrete one-parameter DEM flux operators, and forward Euler hyperbolic update convexity and
  spatially varying regime bounds and counterexamples (Proposition 4).
- [`ContinuousLimit.lean`](Papers/arxiv_2204_01083/ContinuousLimit.lean): continuous-limit stratified and dispersed
  convergence as $\Delta x \to 0^+$ (Section 4.1, Remark 3, Appendix B.2–B.3), off-equilibrium
  dispersed divergence proofs, display discrepancy witnesses, and Section 5.4 piecewise-constant
  regime profile.
- [`RelaxationStrategies.lean`](Papers/arxiv_2204_01083/RelaxationStrategies.lean): continuous-limit relaxation ODE
  reduction and FTC energy integration (Appendix D.1), $3 \times 3$ Newton–Raphson equilibrium
  system and negative Jacobian determinant (Appendix D.1), and the genuine Fréchet derivative and
  inverse conservative-to-primitive Jacobian for the linearized $6 \times 8$ projection-relaxation
  matrix $\Pi$ (Appendix D.2).

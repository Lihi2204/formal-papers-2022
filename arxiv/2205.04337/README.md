# Energy Decay Analysis for Porous Elastic System with Microtemperature: A Second Spectrum Approach

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Energy decay analysis for Porous elastic system with microtemperature : A second spectrum approach*
- **Author(s)**: Hamza Zougheib, Toufic El Arwadi, Mohammad El-Hindi
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2205.04337 (`arXiv:2205.04337v1`, arXiv math.AP)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization covers the entire mathematical content of Zougheib, El Arwadi, and El-Hindi (`arXiv:2205.04337v1`), establishing well-posedness, unconditional uniform exponential energy decay, conforming $P_1$-FEM / backward-Euler discrete energy decay, a priori error analysis, and second-order FEM matrix reformulation on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, together with formalized counterexamples and sharp repairs for the paper's technical discrepancies (detailed under `## Formalization Notes` below).

All declarations live in `namespace Papers.arxiv_2205_04337` across 21 leaf modules exported by `Papers/arxiv-2205.04337.lean`, built on canonical Sobolev spaces (`MeasureTheory.Lp`, `TauCeti.W1p`, `TauCeti.W1p0`, `TauCeti.Wkp`), semigroups (`TauCeti.Semigroups.ContractionSemigroup`, Lumer–Phillips, Gearhart–Prüss–Huang), and 1D $P_1$ finite elements (`Real.homogP1Submodule`, `Real.globalP1Interp`, `IsCoercive.galerkinProjector`).

## Module Inventory

| Module | Source Coverage | Key Declarations |
|---|---|---|
| `Papers/arxiv-2205.04337/Defs.lean` | §1 (`main.tex:111-198`), §2 Def. 1 (`main.tex:202-216`) | `PorousCoefficients`, `BeamL2`, `BeamH1`, `BeamH10`, `BeamH2`, `BeamH20`, `PhaseSpaceH`, `energy`, `WeakEq1`, `WeakEq2`, `WeakEq3`, `IsWeakSolution`, `IsStrongVariationalSolution`, `hasDerivWithinAt_energy_of_strongVariational` |
| `Papers/arxiv-2205.04337/DAE.lean` | §2 (`main.tex:150-216`) | `WeakEq2Dist`, `daePhiL`, `daeAccelL`, `weakEq1_and_weakEq2Dist_iff_dae`, `thermalInertiaEquiv`, `EnergySpace`, `sineModeH20`, `sineModeH10` |
| `Papers/arxiv-2205.04337/Semigroup.lean` | §2 (`main.tex:150-223`) | `porousGenerator`, `dissipative_porousGenerator`, `exists_resolvent_one_porousGenerator`, `porousSemigroup`, `porousOrbit` |
| `Papers/arxiv-2205.04337/FaedoGalerkin.lean` | §2 Steps 1–2 (`main.tex:224-284`) | `galerkinSubspace`, `galerkinStepMatrix`, `galerkinStepSol`, `galerkinApriori_energy_dissipation` |
| `Papers/arxiv-2205.04337/WellPosedness.lean` | §2 Thm. 1 (`main.tex:217-361`) | `IsCompatibleInitialData`, `incompatibleInitialData`, `not_isCompatibleInitialData_incompatible`, `isWeakSolution_porousOrbit`, `weakSolution_unique`, `exists_norm_sub_le_of_isWeakSolution`, `exists_isWeakSolution_iff_compatible`, `not_exists_isWeakSolution_incompatible` |
| `Papers/arxiv-2205.04337/Lyapunov.lean` | §3 Lemmas 1–2, Thm. 3 (`main.tex:372-523`) | `lyapunovF`, `lyapunovG`, `lyapunovL`, `hasDerivWithinAt_lyapunovF_le`, `hasDerivWithinAt_lyapunovG_le`, `counterexample_lemma2_boundary_gap`, `lyapunovL_equiv`, `energy_strongVariational_le_exp_of_boundary_nonpos` |
| `Papers/arxiv-2205.04337/ComplexSemigroup.lean` | §3 (`main.tex:366-371`) | `ComplexEnergySpace`, `porousComplexSemigroup`, `porousComplexGenerator`, `dissipative_porousComplexGenerator` |
| `Papers/arxiv-2205.04337/ImagResolventSet.lean` | §3 (`main.tex:366-371`) | `imag_mem_resolventSet_porousComplexGenerator`, `agmon_rep_sq_bound`, `trace_sq_le_agmon` |
| `Papers/arxiv-2205.04337/ResolventKinematics.lean` | §3 (`main.tex:366-371`) | `resolvent_kinematics`, `thermalEnergySum`, `thermalEnergySum_comp_bounds` |
| `Papers/arxiv-2205.04337/ResolventPhiBound.lean` | §3 (`main.tex:366-371`) | `resolvent_phi_id_aux`, `resolvent_phi_bound` |
| `Papers/arxiv-2205.04337/ResolventBoundary.lean` | §3 (`main.tex:366-371`) | `agmonTraceSq`, `resolvent_boundary_eps_bound` |
| `Papers/arxiv-2205.04337/ResolventEstimate.lean` | §3 (`main.tex:366-371`) | `exists_norm_resolvent_imag_le` |
| `Papers/arxiv-2205.04337/ExponentialStability.lean` | §3 Thm. 2 (`main.tex:366-371`) | `isUniformlyExponentiallyStable_porousComplexSemigroup`, `energy_porousOrbit_le_exp`, `energy_weakSolution_le_exp`, `energy_strongVariational_le_exp` |
| `Papers/arxiv-2205.04337/FiniteElement.lean` | §4 (`main.tex:525-549, 647-652`) | `femSubspace`, `femBasis`, `ritzProjL`, `ritzProjOntoL`, `norm_h10Val_sub_ritzProjL_le`, `norm_h10Val_h20_sub_ritzProjL_le` |
| `Papers/arxiv-2205.04337/NumericalApproximation.lean` | §4 Prop. 1 (`main.tex:540-627`) | `IsDiscreteStateCompatible`, `IsDiscreteStepNP`, `DiscreteTrajectoryNP`, `exists_unique_discreteStepNP`, `discreteEnergy_diff_nonpos_of_compatible`, `discreteEnergy_diff_lt_zero_iff`, `discreteTrajectoryNP_energy_diff_nonpos_of_two_le`, `counterexample_discreteEnergy_zero_equilibrium`, `counterexample_discreteEnergy_incompatible_step_one` |
| `Papers/arxiv-2205.04337/ErrorIdentities.lean` | §5 Steps 1–4 (`main.tex:634-810`) | `IsRegularExactSolution`, `discreteEq1Accel`, `ritzInitialState`, `projectedErrorState`, `linearErrorLHS_eq_energy_diff`, `error_steps1234_identity` |
| `Papers/arxiv-2205.04337/ErrorBounds.lean` | §5 Steps 5–7 (`main.tex:811-932`) | `errorEnergyZ`, `errorEnergyZ_equiv_two_mul_discreteEnergy`, `HasH1ErrorRegularity`, `step_nonSBP_bound`, `sbp_sequences_bounds` |
| `Papers/arxiv-2205.04337/ErrorEstimate.lean` | §5 Thm. 4 (`main.tex:634-639, 933-943`) | `projectedError_gronwall_bound`, `apriori_error_five_terms_ritzInit` |
| `Papers/arxiv-2205.04337/ErrorBlowupCounterexample.lean` | §5 Thm. 4 (`main.tex:549, 638`) | `norm_h10Grad_le_inv_mul_val`, `blowupCoeffs`, `blowup_isRegularExactSolution`, `counterexample_porosityRate_ritzInit_blowup` |
| `Papers/arxiv-2205.04337/ErrorEstimateRepair.lean` | §5 Thm. 4 (`main.tex:634-639`) | `compatibleInitialPair`, `compatibleInitialState`, `errorEnergyZ_compatibleInitialState_le`, `apriori_error_six_terms_compatibleInit` |
| `Papers/arxiv-2205.04337/NumericalSimulations.lean` | §6 (`main.tex:946-1006`) | `isDiscreteStepNP_secondOrder_iff`, `femMassMatrix`, `femAdvectionMatrix`, `femAdvectionTranspose`, `femStiffnessMatrix`, `isDiscreteStepNP_matrix_iff`, `counterexample_sec6_eq2_phi_typo` |

## Formalization Notes

The following technical discrepancies were identified between the compiled statements or derivations in `arXiv:2205.04337v1` (`main.tex`) and the verified statements on canonical carriers; each is accompanied by a formalized counterexample and sharp repair under standard Lean axioms:

1. **Section 2, Theorem 1 (`main.tex:217-223`, `arXiv:2205.04337v1`) — initial-data compatibility in $\mathcal{H}$**:
   - *Source discrepancy*: Theorem 1 states existence of a weak solution for arbitrary initial data $(u_0, u_1, u_2, \phi_0, w_0) \in \mathcal{H}$. Because the first two equations of the weak formulation `(W2.1)` (`main.tex:208-209`) are stationary elliptic/algebraic constraints at every time $t$, any continuous-in-time weak solution must satisfy both compatibility relations at $t = 0$.
   - *Counterexample & repair*: `Papers.arxiv_2205_04337.not_isCompatibleInitialData_incompatible` and `Papers.arxiv_2205_04337.not_exists_isWeakSolution_incompatible` construct explicit smooth initial data `incompatibleInitialData P ∈ PhaseSpaceH P.l` admitting no weak solution. `Papers.arxiv_2205_04337.exists_isWeakSolution_iff_compatible` proves global existence and uniqueness if and only if `IsCompatibleInitialData P V₀` holds.

2. **Section 3, Lemma 2 (`main.tex:415-422`, `arXiv:2205.04337v1`) & Theorem 2 lead-in (`main.tex:372, 414, 498-499`)**:
   - *Source discrepancy (boundary trace in Lemma 2)*: In Steps `2.9`–`2.10` (`main.tex:442-449`), substituting $(b/\sqrt{\xi}\,u_x + \sqrt{\xi}\phi)_x$ into $\delta \int_0^l \phi_x (b/\sqrt{\xi}\,u_x + \sqrt{\xi}\phi)_x\,dx$ integrates $\delta \frac{\rho b}{\mu \sqrt{\xi}} \int_0^l \phi_x u_{tt}\,dx$ by parts via $\phi_{xx}$, which introduces a non-vanishing boundary trace term $\frac{\delta b}{\sqrt{\xi}}\bigl[\phi_x u_x\bigr]_0^l$ (`lyapunovBoundaryTerm`) since $u_x, \phi_x$ need not vanish at $x = 0, l$.
   - *Counterexample & repair*: `Papers.arxiv_2205_04337.counterexample_lemma2_boundary_gap` (`Papers/arxiv-2205.04337/Lyapunov.lean`) exhibits a smooth generator-domain trajectory with boundary term `64 / 27` for which $\frac{d}{dt}\mathcal{G}(0)$ strictly exceeds the printed right-hand side for all admissible $\varepsilon_1 \in (0, 3/2]$, $\varepsilon_3 > 0$, and $C_2, C_3 \ge 0$. `Papers.arxiv_2205_04337.hasDerivWithinAt_lyapunovG_le` establishes the sharp repaired differential inequality including `lyapunovBoundaryTerm`, and `Papers.arxiv_2205_04337.energy_strongVariational_le_exp` (`Papers/arxiv-2205.04337/ExponentialStability.lean`) proves **Theorem 2** unconditionally via the complexified resolvent and Gearhart–Prüss–Huang without relying on Lemma 2.
   - *Minor typographical notes in Section 3*: `main.tex:372` refers to Theorem 2 as "Theorem 3"; `main.tex:414` and `main.tex:454` differ between $u_{tx}$ and $u_{ttx}$; `main.tex:498` prints $N_3$ instead of $N_2$ in the first branch of $N_0$ (repaired in `lyapunovN0`); and `main.tex:499` omits $\alpha$ from the last branch $N_2 \frac{C_1}{d}$ (absorbed cleanly into `lyapunovN0`).

3. **Section 4, Proposition 1 (`main.tex:555-558`, `arXiv:2205.04337v1`) — discrete energy decay**:
   - *Source discrepancy*: Proposition 1 states the strict inequality $\frac{E_n - E_{n-1}}{\Delta t} < 0$ for all $n = 0, \dots, N$ without restricting to $n \ge 1$, nonzero states, or compatible initial data at $n = 0$. At $n = 0$, $E_{-1}$ is undefined; at the zero equilibrium state $E_n = E_{n-1} = 0$; and at $n = 1$ with incompatible initial data violating discrete Eq. 1, step-1 energy can strictly increase. Moreover, `main.tex:603-608` invokes the continuous identity $\phi_{xt} = \frac{\rho}{b} u_{ttt} - \frac{\mu}{b} u_{xxt}$ to rewrite $(\hat{u}_h^n - \hat{u}_h^{n-1}, \hat{\phi}_{hx}^n)$, whereas in `(NP)` this step comes from differencing two consecutive discrete Eq. 1 equations ($n$ and $n - 1$), requiring $n \ge 2$ or discrete Eq. 1 compatibility at $n = 0$.
   - *Counterexamples & repair*: `Papers.arxiv_2205_04337.counterexample_discreteEnergy_zero_equilibrium` exhibits the zero state with $(E_1 - E_0)/\Delta t = 0$, and `Papers.arxiv_2205_04337.counterexample_discreteEnergy_incompatible_step_one` constructs an explicit trajectory from incompatible initial data with $(E_1 - E_0)/\Delta t = 62088 / 169 > 0$. The sharp repairs are proved in `discreteTrajectoryNP_energy_diff_nonpos_of_two_le` (unconditional non-positivity for $2 \le n \le N$), `discreteTrajectoryNP_energy_diff_nonpos_of_compatible` (non-positivity for $1 \le n \le N$ under `IsDiscreteStateCompatible`), and `discreteEnergy_diff_lt_zero_iff` (strict decay iff `prev ≠ 0` under compatibility).

4. **Section 5, Theorem 4 (`main.tex:634-639`, `arXiv:2205.04337v1`) — regularity hypotheses and initial compatibility for $\hat{\phi}_h^n - \phi_t(t_n)$**:
   - *Source discrepancy*:
     1. Theorem 4 states regularity only on $(u, \phi) \in (H^4(0, T; H^2(0, l)))^2$, while its proof (`main.tex:922, 929-930`) also uses $H^3(0, T; H^1)$ and $L^2(0, T; H^2)$ bounds on $w$.
     2. Under raw Ritz initialization (`ritzInitialState`), the five spatial/velocity/porous/thermal errors plus acceleration satisfy $O(h^2 + \Delta t^2)$ (`apriori_error_five_terms_ritzInit`), whereas the sixth term $\|\hat{\phi}_h^n - \phi_t(t_n)\|^2$ blows up as $O(1/\Delta t^2)$ at $n = 1$ whenever the raw Ritz state violates the discrete algebraic coupling between $u_h^0$ and $\phi_h^0$ (`main.tex:549, 638`).
     3. The display at `main.tex:893-895` drops a factor of $1/\Delta t$ in a Taylor remainder and bounds $\|\phi_{tt}(\xi_n)\|$ by an $L^2$ product, and `main.tex:682` writes $\hat{q}_x^n$ using $\hat{e}_{xx}^n$ (justified in weak form by differencing discrete Eq. 1 after accounting for the Ritz residual).
   - *Counterexample & repair*: `Papers.arxiv_2205_04337.counterexample_porosityRate_ritzInit_blowup` constructs an explicit smooth exact solution (`blowup_isRegularExactSolution`) with raw Ritz initialization for which $\|\hat{\phi}_h^1 - \phi_t(\Delta t)\|^2 \ge (\pi/3)/\Delta t^2$, refuting any $O(h^2 + \Delta t^2)$ bound on $\hat{\phi}_h^n$. `Papers.arxiv_2205_04337.apriori_error_five_terms_ritzInit` proves the unconditional 5-term + acceleration $O(h^2 + \Delta t^2)$ bound under raw Ritz initialization, and `Papers.arxiv_2205_04337.apriori_error_six_terms_compatibleInit` proves the full 6-term $O(h^2 + \Delta t^2)$ bound under the discrete-compatible initialization `compatibleInitialState`.

5. **Section 6, second-order discrete Eq. 2 typo & simulation data (`main.tex:957-958, 1005-1006`, `arXiv:2205.04337v1`)**:
   - *Source discrepancy*: Substituting $\hat{u}_h^n = (u_h^n - u_h^{n-1})/\Delta t$ into the second equation of `(NP)` (`main.tex:545`) yields $\frac{J}{(\Delta t)^2}(u_h^n - 2u_h^{n-1} + u_h^{n-2}, \bar{\phi}_{hx})$, whereas `main.tex:957-958` prints $\phi_h^n - 2\phi_h^{n-1} + \phi_h^{n-2}$ (contradicting both `main.tex:545` and the matrix system `main.tex:981`, which uses $A^n Y$ rather than $B^n Y$). In addition, `main.tex:1005-1006` omits $\delta, \kappa$ values and writes $j$ for $J$.
   - *Counterexample & repair*: `Papers.arxiv_2205_04337.counterexample_sec6_eq2_phi_typo` exhibits a genuine two-step `(NP)` trajectory on `sec6TypoCoeffs` (`s = 3`, `Δt = 1`) where the printed $\phi_h$ second difference fails, while `isDiscreteStepNP_secondOrder_iff` and `isDiscreteStepNP_matrix_iff` establish the exact equivalence with the repaired three-level system and matrix equations.

## Notes on Scope and Fidelity

- Every compiled definition, lemma, proposition, and theorem in `main.tex` is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Theorem 2 (`main.tex:366-371`) is proved unconditionally—with no wave-speed equality hypothesis and no auxiliary boundary-trace assumption—via the complexified semigroup resolvent estimate and Gearhart–Prüss–Huang (`TauCeti.Semigroups.ContractionSemigroup.isUniformlyExponentiallyStable_iff_resolvent_bounded_imag`), circumventing the boundary-trace gap in Lemma 2 (`main.tex:415-422`).
- The numerical plots in Section 6 (`main.tex:1005-1036`, figures `u.pdf`, `phi.pdf`, `w.pdf`, `e.pdf`, `loge.pdf`) illustrate the simulation parameters `simulationPorousCoefficients` (noting the typo `j = 0.001` vs. `J` and missing `κ, δ` specification in prose at `main.tex:1005-1006`).

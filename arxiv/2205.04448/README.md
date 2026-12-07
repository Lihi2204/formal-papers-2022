# Formalization of arXiv:2205.04448 (staged 2022-05-09 snapshot) — *Energy conserving and well-balanced discontinuous Galerkin methods for the Euler–Poisson equations in spherical symmetry*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All statement discrepancies found in compiled sections of `mnras_body.tex` (*Energy conserving and well-balanced discontinuous Galerkin methods for the Euler–Poisson equations in spherical symmetry*, Weijie Zhang, Yulong Xing, and Eirik Endeve, `arXiv:2205.04448`, staged 2022-05-09 source snapshot; `arxiv_metadata.json` is absent locally, DOI `10.1093/mnras/stac1257`) are documented below with exact source locations, mathematical explanations, compiling Lean 4 counterexamples satisfying all remaining original hypotheses, and sharp amended theorems. Minor typographical/notational slips that do not alter theorem truth values are recorded separately at the end.

---

### 1. sign in the HLLC intermediate-state energy formula (`mnras_body.tex` Section 3.3, Eq. (3.21), l. 302)

1. **Source location**: `mnras_body.tex` (staged 2022-05-09 snapshot), Section 3.3 (`sec:convention`), Eq. (3.21) for $\boldsymbol{u}_*^\pm$ below  (lines 298–304, specifically line 302).
2. **Counterexample explanation**: Line 302 prints the energy component of the HLLC intermediate state $\boldsymbol{u}_*^\pm$ as
   $$E_*^\pm = \rho_h^\pm\frac{S^\pm - u_h^\pm}{S^\pm - S^*}\left(\frac{E_h^\pm}{\rho_h^\pm} + (S^* - u_h^\pm)\left(S^* - \frac{p_h^\pm}{\rho_h^\pm(S^\pm - u_h^\pm)}\right)\right),$$
   with a minus sign before $p_h^\pm / (\rho_h^\pm(S^\pm - u_h^\pm))$ instead of Toro's Rankine–Hugoniot plus sign $S^* + p_h^\pm / (\rho_h^\pm(S^\pm - u_h^\pm))$. Across any reflecting interface $\boldsymbol{u}_L = (\rho, -m, E)^T$, $\boldsymbol{u}_R = (\rho, m, E)^T$ with a physically admissible state ($\gamma > 1$, $\rho > 0$, $p > 0$) and nonzero momentum $m \ne 0$, the contact wave speed satisfies $S^* = 0$ and $S^- < 0 < S^+$. Under the literal printed minus sign, the left intermediate energy flux evaluates to $-2 u p$ whereas the right intermediate energy flux evaluates to $+2 u p$, breaking Rankine–Hugoniot continuity across the contact wave $S^* = 0$ and producing a nonzero spurious energy flux across a reflecting wall. Restoring Toro's `+` sign makes both branches agree identically and vanish (`= 0`) at $S^* = 0$.
3. **Compiling Lean counterexample** (`Papers/arxiv_2205_04448/DiscretePoissonAndFlux.lean`):
   - `Papers.arxiv_2205_04448.hllcStarStateLeftPaper`, `Papers.arxiv_2205_04448.hllcStarStateRightPaper`
   - `Papers.arxiv_2205_04448.hllc_paper_branch_mismatch_at_zero_star`
4. **Sharp amended theorems** (`Papers/arxiv_2205_04448/DiscretePoissonAndFlux.lean`):
   - `Papers.arxiv_2205_04448.hllcStarStateLeft`, `Papers.arxiv_2205_04448.hllcStarStateRight`, `Papers.arxiv_2205_04448.hllcFlux`
   - `Papers.arxiv_2205_04448.hllcStarFlux_left_eq_right_of_starSpeed_zero`
   - `Papers.arxiv_2205_04448.hllcFlux_zero_of_starSpeed_zero`
   - `Papers.arxiv_2205_04448.hllcFlux_self`, `Papers.arxiv_2205_04448.hllcFlux_hydrostaticState`

---

### 2. Typographical denominator `7296 / 2196` in the RKF45 Butcher tableau (`mnras_body.tex` Section 3.4.1, l. 379)

1. **Source location**: `mnras_body.tex` (staged 2022-05-09 snapshot), Section 3.4.1 (`sec:lane`), Butcher tableau below  (lines 372–385, specifically row 4, line 379).
2. **Counterexample explanation**: Line 379 prints the fourth row of Fehlberg's 6-stage Runge–Kutta–Fehlberg (RKF45) Butcher tableau as
   $$\frac{12}{13} \;\Big|\; \frac{1932}{2197}, \; -\frac{7200}{2197}, \; \frac{7296}{2196},$$
   with denominator $2196$ instead of $2197 = 13^3$. Its row sum is
   $$\frac{1932}{2197} - \frac{7200}{2197} + \frac{7296}{2196} = \frac{12}{13} + \frac{7296}{2196 \cdot 2197} \ne \frac{12}{13},$$
   violating the Runge–Kutta node-consistency condition $c_i = \sum_j a_{ij}$. Replacing $7296 / 2196$ by Fehlberg's $7296 / 2197$ restores exact node consistency across all six stages alongside explicitness and order-1 weight consistency.
3. **Compiling Lean counterexamples** (`Papers/arxiv_2205_04448/EquilibriumRecovery.lean`):
   - `Papers.arxiv_2205_04448.rkf45PaperTableau`
   - `Papers.arxiv_2205_04448.rkf45PaperTableau_row3_sum_ne`
   - `Papers.arxiv_2205_04448.not_isNodeConsistent_rkf45PaperTableau`
4. **Sharp amended theorems** (`Papers/arxiv_2205_04448/EquilibriumRecovery.lean`):
   - `Papers.arxiv_2205_04448.rkf45Tableau`
   - `Papers.arxiv_2205_04448.rkf45Tableau_isExplicit`
   - `Papers.arxiv_2205_04448.rkf45Tableau_isNodeConsistent`
   - `Papers.arxiv_2205_04448.rkf45Tableau_isOrderOne`

---

### 3. Sign discrepancy on the gravitational flux boundary term in Proposition 3.3 (`mnras_body.tex` Section 3.5.1, , ll. 616–617)

1. **Source location**: `mnras_body.tex` (staged 2022-05-09 snapshot), Section 3.5.1, Proposition 3.3 (, lines 613–620, specifically lines 616–617; cf. the proof at line 650 and the continuous flux  at line 128).
2. **Counterexample explanation**: Lines 616–617 state the cellwise semi-discrete total energy conservation identity as
   $$\frac{\partial}{\partial t}\int_{K_j}\left(E_h + \frac{1}{2}\rho_h\Phi_h\right)r^2\,\mathrm{d}r + \left.\left(\hat{f}^{*,[3]} + \hat{f}^{*,[1]}\Phi_h - \frac{1}{8\pi G}\left(\Phi_h \frac{\partial}{\partial t}\left(\frac{\partial\Phi_h}{\partial r}\right) - \frac{\partial\Phi_h}{\partial t}\frac{\partial\Phi_h}{\partial r}\right)\right)r^2\right|_{r_{j-1/2}^+}^{r_{j+1/2}^-} = 0,$$
   with a minus sign before $\frac{1}{8\pi G}(\dots)$. In the proof (line 650), the gravitational part evaluates to
   $$\mathrm{II} = \frac{1}{8\pi G}\left.\left(\frac{\partial\Phi_h}{\partial t}\frac{\partial\Phi_h}{\partial r} - \Phi_h \frac{\partial}{\partial t}\left(\frac{\partial\Phi_h}{\partial r}\right)\right)r^2\right|_{r_{j-1/2}^+}^{r_{j+1/2}^-} = -\frac{1}{8\pi G}\left.\left(\Phi_h \frac{\partial}{\partial t}\left(\frac{\partial\Phi_h}{\partial r}\right) - \frac{\partial\Phi_h}{\partial t}\frac{\partial\Phi_h}{\partial r}\right)r^2\right|_{r_{j-1/2}^+}^{r_{j+1/2}^-}.$$
   Moving $\mathrm{I} + \mathrm{II}$ to the left-hand side therefore produces a **plus** sign $+\frac{1}{8\pi G}(\Phi_h \partial_t(\partial_r\Phi_h) - \partial_t\Phi_h \partial_r\Phi_h) r^2$, matching the continuous flux $F_g$ in  (line 128). On the concrete 2-cell radial mesh $x = (0, 1, 2)$ with $k = 0$, $\gamma = 6/5$, $G = 1/(4\pi)$, $\theta = \theta_5$, reflecting outer BC, $g_0 = 0$, $\Phi_R = 0$, and initial physically admissible pressure-jump state $(\rho_0, m_0, E_0) = (1, 0, 50)$ on $[0, 1]$ and $(\rho_1, m_1, E_1) = (1, 0, 5)$ on $[1, 2]$, the affine trajectory `tecWitnessTraj` satisfies every hypothesis of Proposition 3.3 at $t = 0$ (including `SatisfiesWBTECSemiDiscreteDG`, physical admissibility, and global energy conservation $\frac{\mathrm{d}}{\mathrm{d}t} E_{\mathrm{tot}} = 0$), yet at the interior face $r = 1$ we have $\Phi_h(1) = -1/2$, $\partial_r\Phi_h(1) = 1/3$, $\partial_t(\partial_r\Phi_h)(1) = -\hat{f}_1^{*,[1]}$, and $\partial_t\Phi_h(1) = \frac{5}{14}\hat{f}_1^{*,[1]}$ with $\hat{f}_1^{*,[1]} > 0$, making the gravitational flux jump strictly positive ($\frac{8}{21}\hat{f}_1^{*,[1]} > 0$) and the literal printed left-hand side on cell $K_0 = [0, 1]$ strictly negative ($-\frac{8}{21}\hat{f}_1^{*,[1]} \ne 0$). Flipping `-` to `+` yields the exact cellwise identity.
3. **Compiling Lean counterexample** (`Papers/arxiv_2205_04448/SemiDiscreteTEC.lean`):
   - `Papers.arxiv_2205_04448.tecWitnessState`, `Papers.arxiv_2205_04448.tecWitnessDeriv`, `Papers.arxiv_2205_04448.tecWitnessTraj`
   - `Papers.arxiv_2205_04448.propSemi_paper_sign_error_counterexample`
4. **Sharp amended theorems** (`Papers/arxiv_2205_04448/SemiDiscreteTEC.lean`):
   - `Papers.arxiv_2205_04448.semiDiscrete_cell_totalEnergy_conservation`
   - `Papers.arxiv_2205_04448.semiDiscrete_cell_totalEnergy_conservation_potentialDeriv`
   - `Papers.arxiv_2205_04448.semiDiscrete_global_totalEnergy_balance`
   - `Papers.arxiv_2205_04448.semiDiscrete_global_totalEnergy_conservation`

---

### 4. Missing factor `1/2` on `w^n` in the general RK2 update (`mnras_body.tex` Section 3.5.3, , l. 834)

1. **Source location**: `mnras_body.tex` (staged 2022-05-09 snapshot), Section 3.5.3 (`sec:full-high-conserve`), equation  (lines 832–836, specifically line 834).
2. **Counterexample explanation**: Line 834 prints the second stage of the second-order SSP-RK2 method as
   $$w^{n+1} = w^n + \frac{1}{2}\left(w^{(1)} + \Delta t\,\mathcal{L}(w^{(1)})\right) = w^n + \Delta t\left(\frac{\mathcal{L}(w^n) + \mathcal{L}(w^{(1)})}{2}\right),$$
   omitting the factor $\frac{1}{2}$ multiplying $w^n$ in the middle expression. Substituting $w^{(1)} = w^n + \Delta t\,\mathcal{L}(w^n)$ gives $\frac{3}{2} w^n + \frac{1}{2}\Delta t(\mathcal{L}(w^n) + \mathcal{L}(w^{(1)}))$, which differs from the right-hand side whenever $w^n \ne 0$ (e.g., $w^n = 1$, $\Delta t = 1$, $\mathcal{L} \equiv 0$ gives $3/2 \ne 1$). Restoring the leading factor $\frac{1}{2}$ yields the exact Heun / SSP-RK2 identity $\frac{1}{2} w^n + \frac{1}{2}(w^{(1)} + \Delta t\,\mathcal{L}(w^{(1)})) = w^n + \Delta t\,\frac{\mathcal{L}(w^n) + \mathcal{L}(w^{(1)})}{2}$, matching the actual DG scheme  (lines 842–845).
3. **Compiling Lean counterexample** (`Papers/arxiv_2205_04448/EnergyConservingRKDG.lean`):
   - `Papers.arxiv_2205_04448.rk2_paper_eq_mismatch`
4. **Sharp amended theorem** (`Papers/arxiv_2205_04448/EnergyConservingRKDG.lean`):
   - `Papers.arxiv_2205_04448.ssp_rk2_stage_identity`

---

### Minor Typographical and Notational Clarifications

The following harmless typographical/notational slips in `mnras_body.tex` (staged 2022-05-09 snapshot) are noted for completeness and resolved transparently in our definitions:

- **Section 3.3, l. 297**: prints `$\boldsymbol{u}_*^+, \boldsymbol{u}_*^+$` for the left and right intermediate states $\boldsymbol{u}_*^-, \boldsymbol{u}_*^+$.
- **Section 3.4.1, l. 349**: mixes partial and total differential symbols in $\partial\theta / \mathrm{d}\xi = -\varphi / \xi^2$ for the univariate derivative in $\xi$.
- **Section 3.5.3, ll. 866 & 870 (`eq:fully-scheme-3rd-0`–`eq:fully-scheme-3rd`)**: stage 1 writes $\Phi_h^{n+1/2}$ for $\Phi_h^{(0,1)} = \frac{1}{2}(\Phi_h^n + \Phi_h^{(1)})$, and stage 2 reuses the symbol $\Phi_h^{(0,2)}$ for $\frac{1}{2}(\Phi_h^n + \Phi_h^{(2)})$ (whereas in RK2 at l. 851 it denoted $\frac{1}{2}(\Phi_h^n + \Phi_h^{n+1})$).
- **Section 3.6, ll. 957, 959, 972 (`eq:tvd2`)**: l. 957 prints lowercase $\phi_h$ for $\Phi_h$; l. 959 omits the radial weight $r^2$ in prose $\int_{K_j}(E_h + \frac{1}{2}\rho_h\Phi_h)\,\mathrm{d}r$ (present in `eq:tvd2`, `eq:total-energy`, and `eq:total-energy-ef`); step 4 at l. 972 conflates pre-step and pre-limiting $(\rho_h, \Phi_h)$ whereas `eq:tvd2` (ll. 957–960) and Remark 3.7 (ll. 975–977) define the a posteriori map $(\rho_h, m_h, E_h)^T \mapsto (\tilde{\rho}_h, \tilde{m}_h, \tilde{\tilde{E}}_h)^T$.
- **Section 4.2(ii), ll. 1122 & 1126 (`eq:change`)**: writes $\boldsymbol{w}(r)$ on the left-hand side although the displayed formula depends on both $(r, t)$.
- **Section 4.4, ll. 1235–1239 (`eq:correction-energy`)**: defines $E_{\mathrm{tot}} = \int_\Omega (E + \frac{1}{2}\rho\Phi)\,r^2\,\mathrm{d}r$ without $4\pi$ at l. 1235 while writing $+4\pi\Delta t R^2 (\hat{f}^{n,[3]}_{N+1/2} + f^{(1),[3]}_{N+1/2} + 4 f^{(2),[3]}_{N+1/2})/6$ (also using index $n$ for $m$ and omitting hats on $f^{(1)}, f^{(2)}$) at l. 1238; `rk3TotalEnergyDefect_eq_zero` proves the exact reduced ($r^2\,\mathrm{d}r$) balance and `rk3TotalEnergyDefect_four_pi_eq_zero` + `sphericalEnergy_decomposition` prove the exact $4\pi r^2\,\mathrm{d}r$ balance matching §4.5 (ll. 1335–1338).

## Source & Attribution

- **Title**: *Energy conserving and well-balanced discontinuous Galerkin methods for the Euler–Poisson equations in spherical symmetry*
- **Author(s)**: Weijie Zhang, Yulong Xing, Eirik Endeve
- **Copyright**: Copyright © 2022 Weijie Zhang, Yulong Xing, Eirik Endeve (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.04448 (`arXiv:2205.04448v1`, staged 2022-05-09 snapshot; `arxiv_metadata.json` is absent locally, so no `vN` tag is separately pinned); DOI: https://doi.org/10.1093/mnras/stac1257; *Monthly Notices of the Royal Astronomical Society*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Summary & Scope

- **Source TeX**: `mnras_body.tex` (staged 2022-05-09 snapshot; included by `mnras_paper.tex`)
- **Entry module**: `Papers/arxiv_2205_04448.lean` (paper-specific declarations reside in `Papers.arxiv_2205_04448`)
- **Scope**: Formalizes the continuous Euler–Poisson system and Lane–Emden theory (Section 2), the discrete spherical Poisson solver, HLLC flux, RKF45 equilibrium recovery, well-balanced and total-energy-conserving semi-discrete and RKDG schemes, and spherical TVB/TEC slope limiters (Section 3, Propositions 3.2–3.4 and Remarks 3.1, 3.5–3.7), plus the analytical models, manufactured solutions, shock witnesses, and energy budgets in Section 4 (Sections 4.1, 4.2(ii), 4.3, 4.4, and 4.5); floating-point simulation plots and timing tables in Section 4 are empirical experiments outside the formal scope.
- **`PaperLib` prerequisites authored**:
  - `PaperLib.NumericalAnalysis.DiscontinuousGalerkin.BrokenPolynomials`
  - `PaperLib.NumericalAnalysis.DiscontinuousGalerkin.GaussRadauProjection`
- **`PaperLib` foundations reused**:
  - `PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto`
  - `PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta`
- **Verification**: `0` errors, `0` warnings, `0` `sorry`s, under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, zero `megatheorem` axioms and zero open-conjecture hypotheses).

## Mathematical Overview & Highlights

1. **Continuous Spherical Euler–Poisson System & Lane–Emden Reduction (`ContinuousModel.lean`)**:
   - Formalizes the spherically symmetric compressible Euler equations coupled with the radial Poisson equation (`SatisfiesMassPDE`, `SatisfiesMomentumPDE`, `SatisfiesEnergyPDE`, `SatisfiesSphericalPoisson`, `SatisfiesVectorEulerPoisson`), the ideal-gas EoS (`idealGasPressure`, `statePressure`, `soundSpeed`, `IsPhysicalEulerState`), and hydrostatic equilibria (`hydrostatic_satisfies_euler_pdes`, `equilibrium_weak_identity`).
   - Proves the exact reduction of polytropic hydrostatic equilibria $p = \kappa \rho^\gamma$ to the dimensionless Lane–Emden ODE (`satisfiesPolytropicSteadyDensity_iff_laneEmden`) and central scaled-density conditions (`laneEmden_scaledDensity_center`).
2. **Analytical Lane–Emden Solutions, Continuous Energy Laws & Benchmarks (`LaneEmdenAndEnergy.lean`)**:
   - Verifies the three closed-form analytical Lane–Emden solutions $\theta_0(\xi) = 1 - \frac{1}{6}\xi^2$, $\theta_1(\xi) = \frac{\sin \xi}{\xi}$, and $\theta_5(\xi) = (1 + \frac{1}{3}\xi^2)^{-1/2}$ together with their central boundary conditions and equivalence to the first-order ODE system (`satisfiesLaneEmden_iff_deriv_laneEmdenRHS`).
   - Proves the continuous pointwise and integral total energy conservation laws (`local_total_energy_conservation`, `integral_total_energy_conservation`, `deriv_integral_total_energy_conservation`), verifies the Section 4.2(ii) manufactured forced Euler–Poisson benchmark (`manufactured_forced_euler_poisson`), and proves continuity across $\rho_{\mathrm{nuc}}$ and algebraic equivalence for the Section 4.5 hybrid polytropic + thermal core-collapse EoS (`continuousOn_coreCollapsePolyPressure`, `continuousOn_coreCollapsePolyInternalEnergy`, `coreCollapseCombinedPressure_eq_explicit`).
3. **Vector DG Space & Exact Spherical Discrete Poisson Solver (`DiscretePoisson.lean`)**:
   - Builds the vector broken-polynomial DG space $\boldsymbol{\Pi}_h = (\mathcal{V}_h^k)^3$ (`IsVectorBrokenPoly`), componentwise left Gauss–Radau projection (`vectorGaussRadauProj`), and cellwise $r^2$-weighted Riesz representation solver (`solveCellRieszRSq`) over `BrokenPolynomials` and `GaussRadauProjection`.
   - Formalizes the exact cell-by-cell spherical Poisson solver (`discreteGravFlux`, `discretePotentialDeriv`, `discretePotential`), proves the explicit polynomial-plus-$r^{-2}$ and antiderivative formulas (`discretePotentialDeriv_eq_poly_add_inv_sq`, `discretePotential_eq_antideriv`), global $C^0$ / open-cell $C^1$ regularity, pointwise satisfaction of the spherical Poisson ODE (`satisfiesSphericalPoisson_discretePotential`), and the exact cellwise and global bilinear Green / reciprocity identities (`discretePotential_green_cell`, `discretePotential_green_global`).
4. **HLLC Riemann Flux & Standard Semi-Discrete DG Scheme (`DiscretePoissonAndFlux.lean`)**:
   - Formalizes the Euler HLLC Riemann solver (`hllcFlux`), proves strict wave-speed ordering $S^- < S^* < S^+$ (`hllcLeftSpeed_lt_hllcStarSpeed`, `hllcStarSpeed_lt_hllcRightSpeed`), contact-wave branch consistency, self-consistency, hydrostatic evaluation, reflecting-wall mass/energy flux vanishing, and the Note 1 disproof (`hllc_paper_branch_mismatch_at_zero_star`), followed by the standard semi-discrete DG scheme (`SatisfiesStandardSemiDiscreteDG`).
5. **RKF45 Equilibrium ODE & Reference Equilibrium Recovery (`EquilibriumRecovery.lean`)**:
   - Formalizes non-autonomous explicit RK integration and Fehlberg's 6-stage RKF45 Butcher tableau (`rkf45Tableau`, with Note 2 disproof `not_isNodeConsistent_rkf45PaperTableau`).
   - Formalizes center-trace equilibrium recovery (`recoveredEquilibrium`, `exact_center_recovery`), fluctuation decomposition (`equilibriumProj`, `fluctuationPart`), and the Remark 3.1 cutoff (`cutoffEquilibriumCell`).
6. **Well-Balanced DG Scheme, $O((\Delta r_j)^{k+1})$ Consistency & Proposition 3.2 (`WellBalancedDG.lean`)**:
   - Formalizes hydrostatic boundary reconstruction (`wbLeftState`, `wbRightState`, `wbInterfaceFlux`) and the well-balanced source correction (`wbSourceCorrectionCell`, `wbMomentumSourceCell`, `wbSourceCell`).
   - Proves the discrete equilibrium weak identity (`discrete_equilibrium_weak_identity`), the rigorous $O((\Delta r_j)^{k+1})$ consistency estimate for the source correction (`abs_wbSourceCorrectionFunctional_le`), **Proposition 3.2** (: `prop1_well_balanced_spatialOp_eq_zero`, `prop1_well_balanced_semiDiscrete`), and concrete Section 4.1 polytrope witnesses for both $\gamma = 2$ ($n = 1$) and $\gamma = 6/5$ ($n = 5$) (`benchmark_n1_well_balanced`, `benchmark_n5_well_balanced`).
7. **Spherical TVB and Total-Energy-Conserving Slope Limiter (`TVBLimiter.lean`)**:
   - Formalizes standard and $r^2$-weighted cell averages (`cellStdAvg`, `cellRSqAvg`), Cockburn–Shu TVB minmod slopes (`tvbMinmod`, `IsTroubledCell`), $r^2$-average-preserving linear reconstruction (`linearReconstructPoly`, `tvbLimitWithIndicator`), the cellwise TEC energy correction (`tecEnergyShift`, `tecCorrectEnergy`), and the combined fluctuation-indicated limiter (`wbTvbTecLimit`).
   - Proves broken-space closure, exact well-balanced invariance at hydrostatic equilibrium (`wbTvbTecLimit_eq_of_eq`, Remark 3.7), exact cellwise and global mass/momentum/total-energy conservation (`global_mass_wbTvbTecLimit`, `globalTotalEnergy_wbTvbTecLimit`), and a physically admissible Section 4.3 shock-limiting witness (`explosion_shock_wbTvbTecLimit_properties`).
8. **Semi-Discrete & Fully Discrete Total-Energy-Conserving RKDG Schemes (`SemiDiscreteTEC.lean`, `EnergyConservingRKDG.lean`)**:
   - Formalizes the TEC energy source term (`tecEnergySourceCell`), polynomial coefficientwise time differentiation (`polyTimeDeriv`, `brokenPolyTimeDeriv`), the semi-discrete WB+TEC scheme (`SatisfiesWBTECSemiDiscreteDG`), its well-balanced property (`semiDiscrete_wbTec_well_balanced`), the repaired **Proposition 3.3** local and global total energy conservation laws (`semiDiscrete_cell_totalEnergy_conservation`, `semiDiscrete_global_totalEnergy_conservation`), and the Note 3 non-stationary disproof and intended-domain witness (`propSemi_paper_sign_error_counterexample`).
   - Unifies Forward Euler (`SatisfiesFEWBTECStep`, explicit 3-stage constructive update `explicitFEWBTECStep`), SSP-RK2 (`SatisfiesRK2WBTECStep`, with Note 4 disproof `rk2_paper_eq_mismatch`), SSP-RK3 (`SatisfiesRK3WBTECStep`), and combined limited SSP-RK3 (`SatisfiesLimitedRK3Step`) through `SatisfiesRKWBTECStage`, proving **Proposition 3.4** (`fe_global_totalEnergy_conservation`, `fe_integral_totalEnergy_conservation`), **Remark 3.5** general outer-BC energy balances (`fe_global_totalEnergy_balance`, `rk2_global_totalEnergy_balance`, `rk3_global_totalEnergy_balance`), **Remark 3.6** well-balanced preservation (`fe_well_balanced`, `rk2_well_balanced`, `rk3_well_balanced`), multi-step limited RK3 conservation and well-balancedness (`limitedRK3_multistep_global_totalEnergy_conservation`, `limitedRK3_multistep_well_balanced`), a non-stationary Forward Euler witness (`fe_nonstationary_witness`), the Section 4.4 Yahil–Lattimer telescoping energy budget (`rk3TotalEnergyDefect_eq_zero`, `rk3TotalEnergyDefect_four_pi_eq_zero`), and the Section 4.5 $4\pi$-weighted energy decomposition (`sphericalEnergy_decomposition`).

## Source-to-Lean Correspondence

| Paper Item (`mnras_body.tex`) | Lean Module(s) | Key Declarations |
|:--- |:--- |:--- |
| §2.1 (`eq:mass`–`eq:poisson`, ll. 34–58) & §3.3 (`eq:problem`, ll. 250–264) | `ContinuousModel.lean` | `idealGasPressure`, `nonGravEnergy`, `eulerState`, `statePressure`, `soundSpeed`, `IsPhysicalEulerState`, `eulerFlux`, `eulerSource`, `SatisfiesVectorEulerPoisson`, `satisfiesVectorEulerPoisson_iff` |
| §2.2 (`eq:equilibrium`–`eq:lane-emden-boundary2`, ll. 60–118) | `ContinuousModel.lean` | `hydrostatic_satisfies_euler_pdes`, `polytropicPressure`, `SatisfiesPolytropicSteadyDensity`, `polytropic_equilibrium_implies_steadyDensity`, `SatisfiesLaneEmden`, `SatisfiesLaneEmdenIC`, `laneEmdenAlpha`, `satisfiesPolytropicSteadyDensity_iff_laneEmden` |
| §2.3 (`eq:total-energy-continuous`–`eq:total-energy`, ll. 120–168) | `LaneEmdenAndEnergy.lean` | `gravEnergyFlux`, `totalEnergyRadialFlux`, `local_total_energy_conservation`, `integral_total_energy_conservation`, `deriv_integral_total_energy_conservation` |
| §3.1 (`projection_Radau1`, `projection_Radau2`, ll. 174–201) | `PaperLib/.../{BrokenPolynomials,GaussRadauProjection}.lean`, `DiscretePoisson.lean` | `IsIntervalMesh`, `geomMesh`, `IsBrokenPoly`, `evalBrokenPoly`, `existsUnique_degreeLE_integral_mul_r_sq_eq`, `gaussRadauLeftProj`, `brokenGaussRadauLeftProj`, `abs_eval_brokenGaussRadauLeftProj_sub_le`, `IsVectorBrokenPoly`, `vectorGaussRadauProj`, `solveCellRieszRSq` |
| §3.2 (`eq:DG-poisson`–`eq:integral-poisson2`, ll. 202–247) | `DiscretePoisson.lean` | `ValidRadialPoissonBC`, `discreteGravFlux`, `discretePotentialDeriv`, `discretePotential`, `poissonPolyCoeff`, `poissonInvSqCoeff`, `discretePotentialDeriv_eq_poly_add_inv_sq`, `discretePotential_eq_antideriv`, `satisfiesSphericalPoisson_discretePotential`, `discretePotential_green_cell`, `discretePotential_green_global` |
| §3.3 (`eq:scheme0`–`eq:initial`, Eq. (3.21), ll. 248–316) | `DiscretePoissonAndFlux.lean` | `hllcLeftSpeed`, `hllcRightSpeed`, `hllcStarSpeed`, `hllcStarStateLeft`, `hllcStarStateRight`, `hllcFlux`, `hllcFlux_self`, `hllcFlux_hydrostaticState`, `hllc_paper_branch_mismatch_at_zero_star`, `dgFluxCell`, `standardSourceCell`, `SatisfiesStandardSemiDiscreteDG` |
| §3.4.1 (`eq:lane_emden1`–`eq:RKF45`, ll. 321–388) | `LaneEmdenAndEnergy.lean`, `EquilibriumRecovery.lean` | `laneEmdenTheta0`, `laneEmdenTheta1`, `laneEmdenTheta5`, `laneEmdenRHS`, `satisfiesLaneEmden_iff_deriv_laneEmdenRHS`, `explicitRKStages`, `explicitRKStep`, `rkf45Tableau`, `not_isNodeConsistent_rkf45PaperTableau` |
| §3.4.2 (`eq:reference_operator`–`eq:uf`, Remark 3.1, ll. 390–425) | `EquilibriumRecovery.lean` | `recoveredEquilibrium`, `polytropicLaneEmdenState`, `exact_center_recovery`, `equilibriumProj`, `fluctuationPart`, `cutoffEquilibriumCell` |
| §3.4.3–3.4.4 (`eq:u*`–`prop1`, Prop. 3.2, ll. 447–583) & §4.1 (`exam_well-balanced`, ll. 985–1000) | `WellBalancedDG.lean` | `OuterBC`, `wbLeftState`, `wbRightState`, `wbInterfaceFlux`, `wbSourceCorrectionCell`, `wbMomentumSourceCell`, `wbSourceCell`, `discrete_equilibrium_weak_identity`, `abs_wbSourceCorrectionFunctional_le`, `wbSpatialOpCell`, `SatisfiesWBSemiDiscreteDG`, `prop1_well_balanced_spatialOp_eq_zero`, `prop1_well_balanced_semiDiscrete`, `benchmark_n1_well_balanced`, `benchmark_n5_well_balanced` |
| §3.5.1 (`eq:conservative-source-term-3`–`prop-semi`, Prop. 3.3, ll. 589–654) | `SemiDiscreteTEC.lean` | `tecEnergySourceCell`, `polyTimeDeriv`, `brokenPolyTimeDeriv`, `wbTecSpatialOpCell`, `SatisfiesWBTECSemiDiscreteDG`, `semiDiscrete_wbTec_well_balanced`, `semiDiscrete_cell_totalEnergy_conservation`, `semiDiscrete_cell_totalEnergy_conservation_potentialDeriv`, `semiDiscrete_global_totalEnergy_balance`, `semiDiscrete_global_totalEnergy_conservation`, `propSemi_paper_sign_error_counterexample` |
| §3.5.2 (`eq:fully-scheme-ef`, Prop. 3.4, Remarks 3.5 & 3.6, ll. 697–820) | `EnergyConservingRKDG.lean` | `SatisfiesRKWBTECStage`, `SatisfiesFEWBTECStep`, `explicitFEWBTECStep`, `fe_global_totalEnergy_balance`, `fe_global_totalEnergy_conservation`, `fe_integral_totalEnergy_conservation`, `fe_well_balanced`, `fe_nonstationary_witness` |
| §3.5.3 (`eq:2ndRK`–`eq:fully-scheme-3rd`, ll. 824–885) | `EnergyConservingRKDG.lean` | `rk2_paper_eq_mismatch`, `ssp_rk2_stage_identity`, `ssp_rk3_stage_identities`, `SatisfiesRK2WBTECStep`, `rk2_global_totalEnergy_conservation`, `rk2_well_balanced`, `SatisfiesRK3WBTECStep`, `rk3_global_totalEnergy_conservation`, `rk3_well_balanced`, `SatisfiesLimitedRK3Step`, `limitedRK3_multistep_global_totalEnergy_conservation`, `limitedRK3_multistep_well_balanced` |
| §3.6 (`eq:tvd0`–`eq:tvd2`, Remark 3.7, ll. 886–977) & §4.3 (`exam_explosion`, ll. 1192–1200) | `TVBLimiter.lean` | `cellRSqMoment`, `cellStdAvg`, `cellRSqAvg`, `tvbMinmod`, `IsTroubledCell`, `linearReconstructPoly`, `tvbLimitWithIndicator`, `cellTotalEnergy`, `globalTotalEnergy`, `tecEnergyShift`, `tecCorrectEnergy`, `wbTvbTecLimit`, `wbTvbTecLimit_eq_of_eq`, `globalTotalEnergy_wbTvbTecLimit`, `explosion_shock_wbTvbTecLimit_properties` |
| §4.2(ii) (`eq:change`, ll. 1115–1135) & §4.5 hybrid EoS (ll. 1259–1294) | `LaneEmdenAndEnergy.lean` | `manufacturedState`, `manufacturedPotential`, `manufacturedForcing`, `manufactured_forced_euler_poisson`, `coreCollapsePolyPressure`, `coreCollapsePolyInternalEnergy`, `continuousOn_coreCollapsePolyPressure`, `continuousOn_coreCollapsePolyInternalEnergy`, `coreCollapseCombinedPressure_eq_explicit` |
| §4.4 (`exam_yahil`, `eq:correction-energy`, ll. 1210–1241) & §4.5 energies (ll. 1333–1338) | `EnergyConservingRKDG.lean` | `yahilSimilarityVar`, `rk3OuterEnergyCorrection`, `rk3TotalEnergyDefect`, `rk3TotalEnergyDefect_eq_zero`, `rk3TotalEnergyDefect_four_pi_eq_zero`, `sphericalInternalEnergy`, `sphericalKineticEnergy`, `sphericalGravEnergy`, `sphericalEnergy_decomposition` |

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| `PaperLib/NumericalAnalysis/DiscontinuousGalerkin/BrokenPolynomials.lean` | 1,036 |
| `PaperLib/NumericalAnalysis/DiscontinuousGalerkin/GaussRadauProjection.lean` | 1,324 |
| `Papers/arxiv_2205_04448/ContinuousModel.lean` | 688 |
| `Papers/arxiv_2205_04448/LaneEmdenAndEnergy.lean` | 885 |
| `Papers/arxiv_2205_04448/DiscretePoisson.lean` | 995 |
| `Papers/arxiv_2205_04448/DiscretePoissonAndFlux.lean` | 556 |
| `Papers/arxiv_2205_04448/EquilibriumRecovery.lean` | 532 |
| `Papers/arxiv_2205_04448/WellBalancedDG.lean` | 1,011 |
| `Papers/arxiv_2205_04448/TVBLimiter.lean` | 1,362 |
| `Papers/arxiv_2205_04448/SemiDiscreteTEC.lean` | 1,428 |
| `Papers/arxiv_2205_04448/EnergyConservingRKDG.lean` | 1,168 |
| `Papers/arxiv_2205_04448.lean` | 246 |
| **Total (`Papers/arxiv-2205.04448*`)** | **8,871** |
| **Total including `PaperLib` modules** | **11,231** |

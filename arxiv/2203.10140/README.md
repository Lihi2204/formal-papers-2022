# Fundamentals in Peaceman Model for Well-Block Radius for Non-Linear Flows Near Well

Formalization of Akif Ibragimov, Ernest Zakirov, Ilya Indrupskiy, and Daniil Anikeev,
*Fundamentals in Peaceman Model for Well-Block radius For Non-Linear Flows Near Well*
(`arXiv:2203.10140`, publication date `2022-03-18`; source file `AAPeaceman_Find_Arch.tex`).

## Formalization Notes

All references below refer to the compiled body of `AAPeaceman_Find_Arch.tex` (`arXiv:2203.10140`, publication date `2022-03-18`), excluding `%`-commented draft blocks. Every discrepancy below is accompanied by a compiling Lean counterexample on genuine mathematical carriers satisfying all standing assumptions of the paper, together with the amended statement.

### 1. Sign Reversal in `Theorem \ref{Peaceman-for-Green}` (`\eqref{G-Delta-G-R0}`, lines 482–508)

- **Source statement**: With `G(x) = \frac{1}{2\pi} \ln \frac{1}{r} + g(x, y)` (`\eqref{green-function}`, line 428), `Theorem \ref{Peaceman-for-Green}` states that there exists `R₀` such that if
  $$4 \left( G(x)\big|_{|x|=\Delta} - G(y)\big|_{|y|=R_0} \right) = 1 + O(\Delta),$$
  then `\ln(\Delta / R_0) = \pi/2 + O(\Delta)`.
- **Note**: Expanding `\eqref{green-function}` yields
  $$4 \left( G(x)\big|_{|x|=\Delta} - G(y)\big|_{|y|=R_0} \right) = \frac{2}{\pi} \ln \frac{R_0}{\Delta} + 4(g(x) - g(y)).$$
  For the Peaceman radius `R₀(Δ) = Δ e^{-π/2}`, `4 (G(x) - G(y)) = -1 + O(Δ)` rather than `+1 + O(Δ)`, whereas `4 (G(x) - G(y)) = 1 + O(Δ)` forces `R₀(Δ) = Δ e^{+π/2}` (`\ln(\Delta / R₀) = -\pi/2 + O(\Delta)`). Note also that line 433 (`\eqref{total-rate-green}`) writes `\int_\gamma q^0 \frac{\partial G}{\partial \nu} \, ds = q^0` using the inward unit normal into the pole (so the outward normal flux of `G` is `-1`; see `integral_inwardFlux_planarDirichletGreen_circleMap` in [GreenPeaceman.lean](Papers/arxiv_2203_10140/GreenPeaceman.lean)).
- **Formalization & counterexamples**:
  - `erratum_peaceman_for_green_peaceman_radius_neg_one` and `erratum_peaceman_for_green_inverted_radius` in [ErrataCounterexamples.lean](Papers/arxiv_2203_10140/ErrataCounterexamples.lean) exhibit both directions explicitly on the unit disk Dirichlet Green's function `NumericalAnalysis.planarDirichletGreen (Metric.ball 0 1)`.
  - `peaceman_for_green_disk_repaired` ([ErrataCounterexamples.lean](Papers/arxiv_2203_10140/ErrataCounterexamples.lean)) and `peaceman_for_green_asymptotic`, `peaceman_for_green_witness`, `peaceman_for_green_squareDomain` ([GreenPeaceman.lean](Papers/arxiv_2203_10140/GreenPeaceman.lean)) prove the sign-consistent equivalence `4 (G(y Δ) - G(x Δ)) - 1 = O(Δ) ↔ log (Δ / R₀ Δ) - π / 2 = O(Δ)` on general bounded open domains satisfying the exterior sphere condition.

### 2. Sign Convention in `\eqref{Darcy-Radial}` vs. `\eqref{closed-form-pressure-drop-Darcy-q}` (lines 525–532)

- **Source statement**: Line 526 writes `-\frac{\partial p}{\partial r} = \alpha v_r = \alpha \frac{q}{2\pi r}` (`\eqref{Darcy-Radial}`), and line 530 concludes `p(r) - p(R_e) = \frac{\alpha q}{2\pi} \ln \frac{r}{R_e}` (`\eqref{closed-form-pressure-drop-Darcy-q}`).
- **Note**: For a producing well (`q > 0`), radial flow is inward (`v_r = -q / (2\pi r)`), so `\frac{\partial p}{\partial r} = -\alpha v_r = +\frac{\alpha q}{2\pi r}` gives `p(r) - p(R_e) = \frac{\alpha q}{2\pi} \ln \frac{r}{R_e}`. Integrating `-\frac{\partial p}{\partial r} = +\frac{\alpha q}{2\pi r}` literally gives `p(r) - p(R_e) = -\frac{\alpha q}{2\pi} \ln \frac{r}{R_e}`, which differs from `\eqref{closed-form-pressure-drop-Darcy-q}` whenever `\alpha q \ne 0` and `r \ne R_e`.
- **Formalization & counterexamples**: `erratum_darcy_radial_positive_sign_discrepancy` and `erratum_darcy_radial_positive_sign_witness` ([ErrataCounterexamples.lean](Papers/arxiv_2203_10140/ErrataCounterexamples.lean)) witness this discrepancy, while [RadialFlow.lean](Papers/arxiv_2203_10140/RadialFlow.lean) formalizes the consistent inward-flux system `2π r v_r = -q` and `-p'(r) = α v_r` (`darcy_radial_ode_solution`, `darcy_pressure_drop`).

### 3. Diagonal vs. Axial Neighbors in `Assumption \ref{symmetry}` (line 576)

- **Source statement**: `Assumption \ref{symmetry}` (line 576) states `p_{-1,1} = p_{1,-1} = p_{-1,-1} = p_{1,1} = p_1`, and `Definition \ref{material balance}` (lines 580–585) reduces `\eqref{a-1}` at `(0, 0)` to `p_1 - p_0 = \frac{\alpha}{4} q`.
- **Note**: The five-point stencil `\eqref{a-1}` at `(0, 0)` couples `p_{0,0}` to its four *axial* neighbors `(±1, 0)` and `(0, ±1)`, not its diagonal corners `(±1, ±1)`. For the exact finite-difference solution `P_M` on `[-L, L]^2`, both axial symmetry and diagonal symmetry hold unconditionally (`D_4` symmetry), but the diagonal value differs from the axial value.
- **Formalization & counterexamples**: `erratum_assumption_symmetry_diag_vs_axial` ([ErrataCounterexamples.lean](Papers/arxiv_2203_10140/ErrataCounterexamples.lean)) and `fdWellMatrix_m2_witness` ([DiscreteBalance.lean](Papers/arxiv_2203_10140/DiscreteBalance.lean)) evaluate the exact `M = 2` matrix `fdWellMatrix 1 1 1 1 2 2`: all four diagonal entries equal `-1/16` (`p(1,1) - p(0,0) = 5/16 ≠ 1/4`), whereas the axial entry `p(1, 0) = -1/8` satisfies `p(1, 0) - p(0, 0) = 1/4 = (\alpha / 4) q`.

### 4. Limit of `p₀(Δ)` as `Δ → 0⁺` in the Reconstruction Remark (`\eqref{p-w-Delat}`, lines 686–693)

- **Source statement**: The second remark in Section `sweing-for` (lines 687–691) states that `\lim_{\Delta \to 0} p_0(\Delta)` exists and is uniquely determined by `q`, citing `p_w(\Delta) = p_0(\Delta) - \frac{\alpha q}{2\pi} \ln \frac{R_0(\Delta)}{r_w}` (`\eqref{p-w-Delat}`) on the simple annular domain with `\theta = r_w`.
- **Note**: On the radial annular Darcy solution `p(r)` with fixed wellbore pressure `p(r_w)` and nonzero production rate `q > 0` (`\alpha > 0`), choosing `p_1(\Delta) = p(\Delta)` and `p_0(\Delta) = p_1(\Delta) - \frac{\alpha}{4} q` makes the reconstructed wellbore pressure `p_0(\Delta) - \frac{\alpha q}{2\pi} \ln \frac{R_0(\Delta)}{r_w}` independent of `\Delta` and equal to `p(r_w)`, while `p_0(\Delta) = p(r_w) + \frac{\alpha q}{2\pi} \ln \frac{R_0(\Delta)}{r_w} \to -\infty` as `\Delta \to 0^+`.
- **Formalization & counterexamples**: `darcy_reconstruction_consistent_disk` in [PeacemanSewing.lean](Papers/arxiv_2203_10140/PeacemanSewing.lean) proves both the `\Delta`-invariance of the reconstructed well pressure and `Tendsto p₀ (𝓝[>] 0) atBot` when `α, q > 0`.

### 5. Missing `q²` Exponent in the Two-Term Forchheimer Radial Equations (lines 708, 720, 725)

- **Source statement**: Starting from `-\frac{\partial p}{\partial r} = \alpha_1 v_r + \beta_1 v_r |v_r|` (`\eqref{Radial-Two-Term}`, line 703), lines 708, 720, and 725 (`\eqref{Radial-grad-pressure-vs-v-r}` and `\eqref{closed-form-pressure-drop-two-terms-Forch}`) write `q` instead of `q^2` in the `\beta`-term (whereas lines 744, 748, 754, and 832 write `q^2`).
- **Note**: Substituting `|v_r| = q / (2\pi r h)` (`q > 0`) into `\eqref{Radial-Two-Term}` yields `q^2 / (4\pi^2 r^2)` in `\frac{\partial p}{\partial r}` and `(β q^2 / (4\pi^2))(1/R_1 - 1/R_2)` in `p(R_2) - p(R_1)`, disagreeing with the linear-in-`q` formulas whenever `\beta \ne 0`, `q \notin \{0, 1\}`, and `R_1 \ne R_2`.
- **Formalization & counterexamples**: `erratum_forchheimer_linear_rate_exponent_of_ode` and `erratum_forchheimer_linear_rate_exponent` in [ErrataCounterexamples.lean](Papers/arxiv_2203_10140/ErrataCounterexamples.lean) exhibit an explicit ODE solution at `α = β = h = 1`, `q = 2` on `(1, 2)` refuting the linear-in-`q` gradient and pressure-drop formulas.

### 6. Sign Slip in `\eqref{Dake_correct_derivation1}` (line 852)

- **Source statement**: Combining `\eqref{p_0-p_w-F}`, `\eqref{R_0-for-Forch}`, and `\eqref{delta-factor-Forch}`, line 852 writes
  $$p_0 - p_w = \frac{\alpha}{2\pi} q \left( \ln \frac{\Delta}{R_w} - \frac{\pi}{2} - \beta \frac{q}{2\alpha\pi} \left(\frac{1}{\Delta e^{-\delta \pi/2}} - \frac{1}{\Delta}\right) \right) + \beta \frac{q^2}{4\pi^2} \left(\frac{1}{R_w} - \frac{1}{\Delta e^{-\delta \pi/2}}\right),$$
  before arriving at `\eqref{Dake_correct_derivation2}` (line 859) and `\eqref{Dake_correct}` (line 865).
- **Note**: Substituting `-\delta \frac{\pi}{2} = -\frac{\pi}{2} + \beta \frac{q}{2\alpha\pi} \left(\frac{1}{R_0} - \frac{1}{\Delta}\right)` from `\eqref{delta-factor-Forch}` gives a `+` sign rather than `-` before `\beta \frac{q}{2\alpha\pi} \left(\frac{1}{R_0} - \frac{1}{\Delta}\right)`. This `+` sign is required for the `\frac{1}{R_0}` terms to cancel into `\eqref{Dake_correct}` (`\eqref{Dake_correct_derivation2}` itself retains an extraneous `-\frac{1}{\Delta e^{-\delta\pi/2}} + \frac{1}{\Delta e^{-\delta\pi/2}}` cancellation around `-\frac{1}{\Delta}`, while the final formula `\eqref{Dake_correct}` is exact).
- **Formalization & counterexamples**: `erratum_dake_derivation1_sign` and `dake_derivation1_repaired` ([ErrataCounterexamples.lean](Papers/arxiv_2203_10140/ErrataCounterexamples.lean)) exhibit an intended-domain solution (`Δ = 1, R_w = 1/10, α = 1, β = π²/2, δ = (2/π) log 2 ∈ (0, 1), q = 2(1 - δ) > 0, R₀ = 1/2`) refuting the `-`-signed intermediate expression while `dake_correct_of_forchheimer_gluing` ([PeacemanSewing.lean](Papers/arxiv_2203_10140/PeacemanSewing.lean)) proves the `+`-signed derivation leading to `\eqref{Dake_correct}`.

## Source & Attribution

- **Title**: *Fundamentals in Peaceman Model for Well-Block radius For Non-Linear Flows Near Well*
- **Author(s)**: Akif Ibragimov, Ernest Zakirov, Ilya Indrupskiy, Daniil Anikeev
- **Copyright**: Copyright © 2022 Akif Ibragimov, Ernest Zakirov, Ilya Indrupskiy, Daniil Anikeev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.10140 (`arXiv:2203.10140`); arXiv math.AP (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source artifacts**: The formalization covers all formalizable mathematical definitions, equations, theorems, remarks, and proofs in the compiled body of `AAPeaceman_Find_Arch.tex` (up to `\end{document}`, excluding `%`-commented draft blocks). Note that the staged source directory provides `AAPeaceman_Find_Arch.tex` and `SOURCE_LICENSE.txt` without the three illustrative PDF figures (`Imag-Well.pdf`, `Scheem-numerics.pdf`, `Anul_Gen.pdf`).

## Module Structure & Source Correspondence

| Source section (`AAPeaceman_Find_Arch.tex`) | Lean module | Main declarations |
|:--- |:--- |:--- |
| Sec. 1 (`\eqref{Mat-Bal}`–`\eqref{Mat-Bal-0}`), Sec. 4.1 (`\eqref{p_1-p_0-peac}`), Sec. 4.2 (`\eqref{a-0}`–`\eqref{a-01}`, `P_M`), Sec. 4.3 (`\eqref{Omega-0}`–`\eqref{p_1-p_0-1}`, `Assumption \ref{symmetry}`, `Definition \ref{material balance}`) | [DiscreteBalance.lean](Papers/arxiv_2203_10140/DiscreteBalance.lean) | `squareDomain`, `gridDomain`, `peacemanAlpha`, `anisoStencilOp`, `isoStencilOp`, `anisoFivePointBalance_reduce`, `fdWellMatrix`, `fdWellBlockMatrix`, `existsUnique_fdWellMatrix`, `existsUnique_fdWellBlockMatrix`, `fdWellMatrix_axial_eq`, `fdWellMatrix_diag_eq`, `fdWellMatrix_material_balance`, `fdWellMatrix_m1_witness`, `fdWellMatrix_m2_witness` |
| Sec. 3 (`\eqref{aq2.1}`–`\eqref{aq2.5}`), Sec. 4.3 (`\eqref{Darcy-Radial}`–`\eqref{anal-problem}`), Sec. 4.4 (`\eqref{Radial-Two-Term}`–`\eqref{closed-form-pressure-drop-two-terms-Forch}`) | [RadialFlow.lean](Papers/arxiv_2203_10140/RadialFlow.lean) | `planarAnnulus`, `darcyRadialPressure`, `planarRadialDarcyPressure`, `darcy_radial_ode_solution`, `darcy_radial_ode_unique`, `bvp_annulus_darcy_solution`, `planarAnnulus_dirichlet_flux_unique`, `wellIndex`, `productivityIndex`, `radialDarcyWellIndex`, `annularCapacity_eq_dirichletEnergy`, `forchheimerRadialPressure`, `forchheimerRadialPressureSigned`, `forchheimer_radial_ode_solution`, `forchheimer_radial_ode_unique`, `forchheimer_pressure_drop_eq` |
| Sec. 4.2 (`\ref{Green-sec}`, `\eqref{green-function}`–`\eqref{total-rate-green}`, convergence theorem, `Theorem \ref{Peaceman-for-Green}`) | [GreenPeaceman.lean](Papers/arxiv_2203_10140/GreenPeaceman.lean) | `hasPlanarExteriorSphere_squareDomain`, `discretePlanarGreen_squareDomain_tendsto_planarDirichletGreen`, `fdWellMatrix_tendsto_planarDirichletGreen`, `planarDirichletGreen_splitting`, `darcyScaledGreen_integral_normalDerivFlux_circleMap`, `integral_inwardFlux_planarDirichletGreen_circleMap`, `planarDirichletGreen_sub_eq_log_div_add_corrector`, `corrector_oscillation_bound_on_disk`, `peaceman_for_green_asymptotic`, `peaceman_for_green_witness`, `peaceman_for_green_ball_exact`, `peaceman_for_green_squareDomain` |
| Sec. 4.1 (`Theorem \ref{peac-wel-blok-R}`), Sec. 4.3 (`Theorem \ref{Peaceman-basic}`, reconstruction remarks), Sec. 4.4 (`Theorem \ref{glue-radial-Forch}` & remark), Sec. 5.1 (`\eqref{D-factor}`–`\eqref{Dake_correct}`) | [PeacemanSewing.lean](Papers/arxiv_2203_10140/PeacemanSewing.lean) | `peacemanDarcyRadius`, `peaceman_darcy_radius_iff`, `IsStrictlyWellPosedPeaceman`, `peaceman_basic_strictlyWellPosed`, `peaceman_basic_inner_trace_iff`, `fdWellMatrix_strictlyWellPosed_iff`, `darcy_reconstruction_case1_eq_case2`, `darcy_reconstruction_continuousAt_threshold`, `darcy_reconstruction_consistent_disk`, `forchheimerPeacemanRadius`, `forchheimerDeltaFun`, `forchheimer_gluing_iff`, `forchheimerDelta`, `peacemanDarcyRadius_lt_forchheimerPeacemanRadius`, `forchheimerDelta_strictAnti_beta`, `tendsto_forchheimerDelta_beta_nhdsGT_zero`, `dakeFactor`, `dakeSimulatorDrop`, `dakeExactDrop`, `dake_correct_of_forchheimer_gluing`, `fdWellMatrix_forchheimer_dake_wellPressure` |
| Compiled-source sign and exponent discrepancies and amended identities | [ErrataCounterexamples.lean](Papers/arxiv_2203_10140/ErrataCounterexamples.lean) | `erratum_peaceman_for_green_peaceman_radius_neg_one`, `erratum_peaceman_for_green_inverted_radius`, `peaceman_for_green_disk_repaired`, `erratum_darcy_radial_positive_sign_discrepancy`, `erratum_assumption_symmetry_diag_vs_axial`, `erratum_forchheimer_linear_rate_exponent`, `erratum_dake_derivation1_sign`, `dake_derivation1_repaired` |

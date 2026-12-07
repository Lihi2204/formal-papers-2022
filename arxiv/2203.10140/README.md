# Fundamentals in Peaceman Model for Well-Block Radius for Non-Linear Flows Near Well

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Akif Ibragimov, Ernest Zakirov, Ilya Indrupskiy, and Daniil Anikeev,
*Fundamentals in Peaceman Model for Well-Block radius For Non-Linear Flows Near Well*
(`arXiv:2203.10140v1`, publication date `2022-03-18`; source file `AAPeaceman_Find_Arch.tex`).

## Formalization Notes

All references below refer to the compiled body of `AAPeaceman_Find_Arch.tex` (`arXiv:2203.10140v1`, publication date `2022-03-18`), excluding `%`-commented draft blocks. Every discrepancy below is accompanied by a compiling Lean counterexample on genuine mathematical carriers satisfying all standing assumptions of the paper, together with the amended statement.

### 1. Sign Reversal in Theorem 3 (Section 5.2, Eq. (5.12))

- **Source statement**: With `G(x) = \frac{1}{2\pi} \ln \frac{1}{r} + g(x, y)` (Theorem 2, Eq. (5.10)), Theorem 3 (Eq. (5.12)) states that there exists `R₀` such that if
  $$4 \left( G(x)\big|_{|x|=\Delta} - G(y)\big|_{|y|=R_0} \right) = 1 + O(\Delta),$$
  then `\ln(\Delta / R_0) = \pi/2 + O(\Delta)` (Eq. (5.13)).
- **Note**: Expanding Eq. (5.10) yields
  $$4 \left( G(x)\big|_{|x|=\Delta} - G(y)\big|_{|y|=R_0} \right) = \frac{2}{\pi} \ln \frac{R_0}{\Delta} + 4(g(x) - g(y)).$$
  For the Peaceman radius `R₀(Δ) = Δ e^{-π/2}`, `4 (G(x) - G(y)) = -1 + O(Δ)` rather than `+1 + O(Δ)`, whereas `4 (G(x) - G(y)) = 1 + O(Δ)` forces `R₀(Δ) = Δ e^{+π/2}` (`\ln(\Delta / R₀) = -\pi/2 + O(\Delta)`). Note also that Eq. (5.11) (in Theorem 2) writes `\int_\gamma q^0 \frac{\partial G}{\partial \nu} \, ds = q^0` using the inward unit normal into the pole (so the outward normal flux of `G` is `-1`; see `integral_inwardFlux_planarDirichletGreen_circleMap` in [GreenPeaceman.lean](Papers/arxiv_2203_10140/GreenPeaceman.lean)).
- **Formalization & counterexamples**:
  - `erratum_peaceman_for_green_peaceman_radius_neg_one` and `erratum_peaceman_for_green_inverted_radius` in [ErrataCounterexamples.lean](Papers/arxiv_2203_10140/ErrataCounterexamples.lean) exhibit both directions explicitly on the unit disk Dirichlet Green's function `NumericalAnalysis.planarDirichletGreen (Metric.ball 0 1)`.
  - `peaceman_for_green_disk_repaired` ([ErrataCounterexamples.lean](Papers/arxiv_2203_10140/ErrataCounterexamples.lean)) and `peaceman_for_green_asymptotic`, `peaceman_for_green_witness`, `peaceman_for_green_squareDomain` ([GreenPeaceman.lean](Papers/arxiv_2203_10140/GreenPeaceman.lean)) prove the sign-consistent equivalence `4 (G(y Δ) - G(x Δ)) - 1 = O(Δ) ↔ log (Δ / R₀ Δ) - π / 2 = O(Δ)` on general bounded open domains satisfying the exterior sphere condition.

### 2. Sign Convention in Eq. (5.17) vs. Eq. (5.18) (Section 5.3)

- **Source statement**: Section 5.3, Eq. (5.17) writes `-\frac{\partial p}{\partial r} = \alpha v_r = \alpha \frac{q}{2\pi r}`, and Eq. (5.18) concludes `p(r) - p(R_e) = \frac{\alpha q}{2\pi} \ln \frac{r}{R_e}`.
- **Note**: For a producing well (`q > 0`), radial flow is inward (`v_r = -q / (2\pi r)`), so `\frac{\partial p}{\partial r} = -\alpha v_r = +\frac{\alpha q}{2\pi r}` gives `p(r) - p(R_e) = \frac{\alpha q}{2\pi} \ln \frac{r}{R_e}`. Integrating `-\frac{\partial p}{\partial r} = +\frac{\alpha q}{2\pi r}` literally gives `p(r) - p(R_e) = -\frac{\alpha q}{2\pi} \ln \frac{r}{R_e}`, which differs from Eq. (5.18) whenever `\alpha q \ne 0` and `r \ne R_e`.
- **Formalization & counterexamples**: `erratum_darcy_radial_positive_sign_discrepancy` and `erratum_darcy_radial_positive_sign_witness` ([ErrataCounterexamples.lean](Papers/arxiv_2203_10140/ErrataCounterexamples.lean)) witness this discrepancy, while [RadialFlow.lean](Papers/arxiv_2203_10140/RadialFlow.lean) formalizes the consistent inward-flux system `2π r v_r = -q` and `-p'(r) = α v_r` (`darcy_radial_ode_solution`, `darcy_pressure_drop`).

### 3. Diagonal vs. Axial Neighbors in Assumption 1 (Section 5.3, Eq. (5.27))

- **Source statement**: Assumption 1 (Section 5.3, Eq. (5.27)) states `p_{-1,1} = p_{1,-1} = p_{-1,-1} = p_{1,1} = p_1`, and Definition 1 (Eq. (5.28)) reduces Eq. (5.20) at `(0, 0)` to `p_1 - p_0 = \frac{\alpha}{4} q`.
- **Note**: The five-point stencil Eq. (5.20) at `(0, 0)` couples `p_{0,0}` to its four *axial* neighbors `(±1, 0)` and `(0, ±1)`, not its diagonal corners `(±1, ±1)`. For the exact finite-difference solution `P_M` on `[-L, L]^2`, both axial symmetry and diagonal symmetry hold unconditionally (`D_4` symmetry), but the diagonal value differs from the axial value.
- **Formalization & counterexamples**: `erratum_assumption_symmetry_diag_vs_axial` ([ErrataCounterexamples.lean](Papers/arxiv_2203_10140/ErrataCounterexamples.lean)) and `fdWellMatrix_m2_witness` ([DiscreteBalance.lean](Papers/arxiv_2203_10140/DiscreteBalance.lean)) evaluate the exact `M = 2` matrix `fdWellMatrix 1 1 1 1 2 2`: all four diagonal entries equal `-1/16` (`p(1,1) - p(0,0) = 5/16 ≠ 1/4`), whereas the axial entry `p(1, 0) = -1/8` satisfies `p(1, 0) - p(0, 0) = 1/4 = (\alpha / 4) q`.

### 4. Limit of `p₀(Δ)` as `Δ → 0⁺` in Remark 3 (Section 5.3, Eq. (5.40))

- **Source statement**: Remark 3 in Section 5.3 states that `\lim_{\Delta \to 0} p_0(\Delta)` exists and is uniquely determined by `q`, citing `p_w(\Delta) = p_0(\Delta) - \frac{\alpha q}{2\pi} \ln \frac{R_0(\Delta)}{r_w}` (Eq. (5.40)) on the simple annular domain with `\theta = r_w`.
- **Note**: On the radial annular Darcy solution `p(r)` with fixed wellbore pressure `p(r_w)` and nonzero production rate `q > 0` (`\alpha > 0`), choosing `p_1(\Delta) = p(\Delta)` and `p_0(\Delta) = p_1(\Delta) - \frac{\alpha}{4} q` makes the reconstructed wellbore pressure `p_0(\Delta) - \frac{\alpha q}{2\pi} \ln \frac{R_0(\Delta)}{r_w}` independent of `\Delta` and equal to `p(r_w)`, while `p_0(\Delta) = p(r_w) + \frac{\alpha q}{2\pi} \ln \frac{R_0(\Delta)}{r_w} \to -\infty` as `\Delta \to 0^+`.
- **Formalization & counterexamples**: `darcy_reconstruction_consistent_disk` in [PeacemanSewing.lean](Papers/arxiv_2203_10140/PeacemanSewing.lean) proves both the `\Delta`-invariance of the reconstructed well pressure and `Tendsto p₀ (𝓝[>] 0) atBot` when `α, q > 0`.

### 5. Missing `q²` Exponent in the Two-Term Forchheimer Radial Equations (Section 5.4, Eqs. (5.42), (5.44), (5.45))

- **Source statement**: Starting from `-\frac{\partial p}{\partial r} = \alpha_1 v_r + \beta_1 v_r |v_r|` (Section 5.4, Eq. (5.41)), Eqs. (5.42), (5.44), and (5.45) write `q` instead of `q^2` in the `\beta`-term (whereas Eqs. (5.47), (5.48), (5.49), and (6.1) write `q^2`).
- **Note**: Substituting `|v_r| = q / (2\pi r h)` (`q > 0`) into Eq. (5.41) yields `q^2 / (4\pi^2 r^2)` in `\frac{\partial p}{\partial r}` and `(β q^2 / (4\pi^2))(1/R_1 - 1/R_2)` in `p(R_2) - p(R_1)`, disagreeing with the linear-in-`q` formulas whenever `\beta \ne 0`, `q \notin \{0, 1\}`, and `R_1 \ne R_2`.
- **Formalization & counterexamples**: `erratum_forchheimer_linear_rate_exponent_of_ode` and `erratum_forchheimer_linear_rate_exponent` in [ErrataCounterexamples.lean](Papers/arxiv_2203_10140/ErrataCounterexamples.lean) exhibit an explicit ODE solution at `α = β = h = 1`, `q = 2` on `(1, 2)` refuting the linear-in-`q` gradient and pressure-drop formulas.

### 6. Sign Slip in Eq. (6.5) (Section 6.1)

- **Source statement**: Combining Eqs. (5.48), (5.50), and (5.51), Section 6.1, Eq. (6.5) writes
  $$p_0 - p_w = \frac{\alpha}{2\pi} q \left( \ln \frac{\Delta}{R_w} - \frac{\pi}{2} - \beta \frac{q}{2\alpha\pi} \left(\frac{1}{\Delta e^{-\delta \pi/2}} - \frac{1}{\Delta}\right) \right) + \beta \frac{q^2}{4\pi^2} \left(\frac{1}{R_w} - \frac{1}{\Delta e^{-\delta \pi/2}}\right),$$
  before arriving at Eq. (6.6) and Eq. (6.7).
- **Note**: Substituting `-\delta \frac{\pi}{2} = -\frac{\pi}{2} + \beta \frac{q}{2\alpha\pi} \left(\frac{1}{R_0} - \frac{1}{\Delta}\right)` from Eq. (5.51) gives a `+` sign rather than `-` before `\beta \frac{q}{2\alpha\pi} \left(\frac{1}{R_0} - \frac{1}{\Delta}\right)`. This `+` sign is required for the `\frac{1}{R_0}` terms to cancel into Eq. (6.7) (Eq. (6.6) itself retains an extraneous `-\frac{1}{\Delta e^{-\delta\pi/2}} + \frac{1}{\Delta e^{-\delta\pi/2}}` cancellation around `-\frac{1}{\Delta}`, while the final formula Eq. (6.7) is exact).
- **Formalization & counterexamples**: `erratum_dake_derivation1_sign` and `dake_derivation1_repaired` ([ErrataCounterexamples.lean](Papers/arxiv_2203_10140/ErrataCounterexamples.lean)) exhibit an intended-domain solution (`Δ = 1, R_w = 1/10, α = 1, β = π²/2, δ = (2/π) log 2 ∈ (0, 1), q = 2(1 - δ) > 0, R₀ = 1/2`) refuting the `-`-signed intermediate expression while `dake_correct_of_forchheimer_gluing` ([PeacemanSewing.lean](Papers/arxiv_2203_10140/PeacemanSewing.lean)) proves the `+`-signed derivation leading to Eq. (6.7).

## Source & Attribution

- **Title**: *Fundamentals in Peaceman Model for Well-Block radius For Non-Linear Flows Near Well*
- **Author(s)**: Akif Ibragimov, Ernest Zakirov, Ilya Indrupskiy, Daniil Anikeev
- **Copyright**: Copyright © 2022 Akif Ibragimov, Ernest Zakirov, Ilya Indrupskiy, Daniil Anikeev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.10140v1 (`arXiv:2203.10140v1`); arXiv math.AP (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source artifacts**: The formalization covers all formalizable mathematical definitions, equations, theorems, remarks, and proofs in the compiled body of `AAPeaceman_Find_Arch.tex` (up to `\end{document}`, excluding `%`-commented draft blocks). Note that the staged source directory provides `AAPeaceman_Find_Arch.tex` and `SOURCE_LICENSE.txt` without the three illustrative PDF figures (`Imag-Well.pdf`, `Scheem-numerics.pdf`, `Anul_Gen.pdf`).

## Module Structure & Source Correspondence

| Source section (`AAPeaceman_Find_Arch.tex`) | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 1 (Eqs. (1.1)–(1.2)), Section 5.1 (Eq. (5.1)), Section 5.2 (Eqs. (5.7)–(5.9), `P_M`), Section 5.3 (Eqs. (5.19)–(5.28), Assumption 1, Definition 1) | [DiscreteBalance.lean](Papers/arxiv_2203_10140/DiscreteBalance.lean) | `squareDomain`, `gridDomain`, `peacemanAlpha`, `anisoStencilOp`, `isoStencilOp`, `anisoFivePointBalance_reduce`, `fdWellMatrix`, `fdWellBlockMatrix`, `existsUnique_fdWellMatrix`, `existsUnique_fdWellBlockMatrix`, `fdWellMatrix_axial_eq`, `fdWellMatrix_diag_eq`, `fdWellMatrix_material_balance`, `fdWellMatrix_m1_witness`, `fdWellMatrix_m2_witness` |
| Section 3 (Eqs. (3.1)–(3.5)), Section 5.1 (Eqs. (5.1)–(5.4)), Section 5.3 (Eqs. (5.17)–(5.18), (5.26), (5.29)–(5.30), Definition 2), Section 5.4 (Eqs. (5.41)–(5.45)) | [RadialFlow.lean](Papers/arxiv_2203_10140/RadialFlow.lean) | `planarAnnulus`, `darcyRadialPressure`, `planarRadialDarcyPressure`, `darcy_radial_ode_solution`, `darcy_radial_ode_unique`, `bvp_annulus_darcy_solution`, `planarAnnulus_dirichlet_flux_unique`, `wellIndex`, `productivityIndex`, `radialDarcyWellIndex`, `annularCapacity_eq_dirichletEnergy`, `forchheimerRadialPressure`, `forchheimerRadialPressureSigned`, `forchheimer_radial_ode_solution`, `forchheimer_radial_ode_unique`, `forchheimer_pressure_drop_eq` |
| Section 5.2 (Theorem 2, Eqs. (5.10)–(5.11); Theorem 3, Eqs. (5.12)–(5.16)) | [GreenPeaceman.lean](Papers/arxiv_2203_10140/GreenPeaceman.lean) | `hasPlanarExteriorSphere_squareDomain`, `discretePlanarGreen_squareDomain_tendsto_planarDirichletGreen`, `fdWellMatrix_tendsto_planarDirichletGreen`, `planarDirichletGreen_splitting`, `darcyScaledGreen_integral_normalDerivFlux_circleMap`, `integral_inwardFlux_planarDirichletGreen_circleMap`, `planarDirichletGreen_sub_eq_log_div_add_corrector`, `corrector_oscillation_bound_on_disk`, `peaceman_for_green_asymptotic`, `peaceman_for_green_witness`, `peaceman_for_green_ball_exact`, `peaceman_for_green_squareDomain` |
| Section 5.1 (Main Problem 1, Theorem 1, Remark 1), Section 5.3 (Definition 2, Theorem 4, Remarks 2–3), Section 5.5 (Theorem 5, Remark 4), Section 6.1 (Dake Formula, Eqs. (6.1)–(6.7)) | [PeacemanSewing.lean](Papers/arxiv_2203_10140/PeacemanSewing.lean) | `peacemanDarcyRadius`, `peaceman_darcy_radius_iff`, `IsStrictlyWellPosedPeaceman`, `peaceman_basic_strictlyWellPosed`, `peaceman_basic_inner_trace_iff`, `fdWellMatrix_strictlyWellPosed_iff`, `darcy_reconstruction_case1_eq_case2`, `darcy_reconstruction_continuousAt_threshold`, `darcy_reconstruction_consistent_disk`, `forchheimerPeacemanRadius`, `forchheimerDeltaFun`, `forchheimer_gluing_iff`, `forchheimerDelta`, `peacemanDarcyRadius_lt_forchheimerPeacemanRadius`, `forchheimerDelta_strictAnti_beta`, `tendsto_forchheimerDelta_beta_nhdsGT_zero`, `dakeFactor`, `dakeSimulatorDrop`, `dakeExactDrop`, `dake_correct_of_forchheimer_gluing`, `fdWellMatrix_forchheimer_dake_wellPressure` |
| Compiled-source sign and exponent discrepancies and amended identities (Section 5.2 Theorem 3; Section 5.3 Eqs. (5.17)–(5.18), Assumption 1; Section 5.4 Eqs. (5.41)–(5.45); Section 6.1 Eqs. (6.5)–(6.7)) | [ErrataCounterexamples.lean](Papers/arxiv_2203_10140/ErrataCounterexamples.lean) | `erratum_peaceman_for_green_peaceman_radius_neg_one`, `erratum_peaceman_for_green_inverted_radius`, `peaceman_for_green_disk_repaired`, `erratum_darcy_radial_positive_sign_discrepancy`, `erratum_assumption_symmetry_diag_vs_axial`, `erratum_forchheimer_linear_rate_exponent`, `erratum_dake_derivation1_sign`, `dake_derivation1_repaired` |

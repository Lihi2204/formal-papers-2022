# Constructing Artificial Traffic Fluids by Designing Cruise Controllers (`arXiv:2203.02788v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Iasson Karafyllis, Dionysis Theodosis, and Markos Papageorgiou,
*"Constructing Artificial Traffic Fluids by Designing Cruise Controllers"* (`arXiv:2203.02788v1`,
2022-03-05).

## Formalization Notes

All references below are to the compiled source `2-D_ACC_SCL.tex`
(`arXiv:2203.02788v1`, lines 1–1260 up to `\end{document}`). Each note records a statement
discrepancy identified during Lean 4 formalization together with a compiling genuine-carrier
counterexample and the verified repair adopted in the formalization.

1. **Missing factor `1/2` in `\eqref{GrindEQ__5_6_}` (Section 5, Proof of Lemma 2, line 425)**
   - **Compiled statement**: Defines $f(v) := \frac{(v - v^*)^2}{(v_{\max} - v)v}$ and asserts
     $f(v_i) \le H_R(w)$ for all $w \in \Omega$, omitting the prefactor $\frac{1}{2}$ from the
     definition of $H_R(w)$ in `\eqref{GrindEQ__3_18_}` (line 217).
   - **Counterexample**: [`erratum_5_6_counterexample`](Papers/arxiv_2203_02788/SizeBounds.lean) exhibits an admissible
     two-vehicle road geometry (`exampleRoadGeometry`, $a = 1$, $v_{\max} = 4$, $v^* = 2$,
     $\varphi = \pi/4$, $p = 1$, $L = 1$), admissible potentials (`exampleCruisePotentials`,
     $\lambda = 2$), parameters $A = 1$, $b = 1$, and state $w \in \Omega$ with $x = (0, 3)$,
     $y = (0, 0)$, $\theta = (0, 0)$, $v = (1, 2)$, where $H_R(w) = \frac{1}{6} < \frac{1}{3} =
     f(v_1)$ (first vehicle, index `0 : Fin 2`).
   - **Formalization**: [`half_speedWell_le_relativisticCLF`](Papers/arxiv_2203_02788/SizeBounds.lean) proves the sharp bound
     $\frac{1}{2} f(v_i) \le H_R(w)$ for all $w \in \Omega$. The statement of Lemma 2 itself
     (`\eqref{GrindEQ__3_19_}`, [`lemma_2_relativistic_size`](Papers/arxiv_2203_02788/SizeBounds.lean)) holds as written
     using [`relSpeedLower`](Papers/arxiv_2203_02788/SizeBounds.lean) and [`relSpeedUpper`](Papers/arxiv_2203_02788/SizeBounds.lean), which
     incorporate the factor `2` matching $\frac{1}{2} f(v_i) \le H_R(w)$.

2. **Missing `- v^*` shift in the relaxation term of `\eqref{GrindEQ__4_10_}` (Section 4, lines 412 and 416)**
   - **Compiled statement**: After defining $w = g(v) = \int_{v^*}^v q(s)\,ds$ in
     `\eqref{GrindEQ__4_7_}`–`\eqref{GrindEQ__4_8_}`, equation `\eqref{GrindEQ__4_10_}` writes the
     relaxation term as $-\rho f(g^{-1}(w))$ (repeated in prose on line 416) rather than
     $-\rho f(g^{-1}(w) - v^*)$.
   - **Counterexample**: Since $g(v^*) = 0$ implies $g^{-1}(0) = v^* > 0$, at any uniform
     equilibrium $\rho \equiv \rho_0 \in (0, \bar{\rho}]$ and $v \equiv v^*$ ($w \equiv 0$) the
     original system `\eqref{GrindEQ__4_3_}`–`\eqref{GrindEQ__4_4_}` holds while any admissible
     relaxation function $f$ satisfying $f(0) = 0$ and $x f(x) > 0$ for $x \ne 0$ evaluates to
     $-\rho_0 f(g^{-1}(0)) = -\rho_0 f(v^*) < 0 \ne 0$.
     [`not_satisfiesPrintedEq410_of_equilibrium`](Papers/arxiv_2203_02788/MacroscopicTransform.lean) proves this
     refutation for all admissible fluids and relaxation functions, and
     [`erratum_4_10_counterexample`](Papers/arxiv_2203_02788/MacroscopicTransform.lean) instantiates it on the explicit
     admissible cutoff fluid `inducedPressure 2 0 (artificialFluidPotential 1 2)` with $\mu \equiv 0$,
     $v_{\max} = 4$, $v^* = 2$, $f = \mathrm{id}$, and $\rho_0 = 1$.
   - **Formalization**: [`SatisfiesTransformedMacroPRCC`](Papers/arxiv_2203_02788/MacroscopicTransform.lean) formalizes
     `\eqref{GrindEQ__4_10_}` with the shifted relaxation term $-\rho f(g^{-1}(w) - v^*)$, under
     which [`satisfiesMacroPRCC_iff_transformed`](Papers/arxiv_2203_02788/MacroscopicTransform.lean) and
     [`satisfiesTransformedMacroPRCC_iff_macroPRCC`](Papers/arxiv_2203_02788/MacroscopicTransform.lean) prove exact
     equivalence with `\eqref{GrindEQ__4_3_}`–`\eqref{GrindEQ__4_4_}`.

3. **Definition and Taylor remainder order of `\varphi` in `\eqref{A.14}`, `\eqref{A.17}`, `\eqref{A.21}`, and `\eqref{A.30}` (Appendix, lines 1147, 1165, 1170, 1185, 1247, and 1252)**
   - **Compiled statement**: Equation `\eqref{A.14}` defines $\varphi(s) := K(s)$, and the double
     integrals in `\eqref{A.17}` (line 1165) and `\eqref{A.30}` (line 1247) print
     $\int_{n s_{i+1}}^{n s_i} \int_{n s_i}^l \varphi'(r)\,dr\,dl$ (and lines 1170 and 1252 list
     $|\varphi'(m/\rho)|$ among the uniform derivative bounds) instead of $\varphi(s) := s K(s)$
     and second-derivative remainders $\varphi''(r)$. Factoring $n^2 K(n s_i) s_i - n^2 K(n
     s_{i+1}) s_{i+1} = n(\varphi(n s_i) - \varphi(n s_{i+1}))$ and identifying `\eqref{A.21}`
     with `\eqref{GrindEQ__4_4_}` via $\mu(\rho) = \frac{m^2}{\rho} K(\frac{m}{\rho}) = m
     \varphi(\frac{m}{\rho})$ both require $\varphi(s) = s K(s)$ and a second-order remainder
     with $\varphi''(r)$.
   - **Counterexample**: [`erratum_A_14_counterexample`](Papers/arxiv_2203_02788/MacroscopicIdentities.lean) constructs an
     explicit admissible kernel pair (`L = 2`, `lam = 3 < 2 * L`, `Φ = artificialFluidPotential 2 3`,
     `K = artificialFluidKernel 2 3`), a three-vehicle state `(x, v_vec) ∈ lineDomain 3 2 4`,
     $m = 8/3$, and smooth positive profiles $\rho, v$ simultaneously falsifying `\eqref{A.17}`
     under $\varphi := K$ with $\varphi'$ in the double integral, `\eqref{A.17}` under
     $\varphi := K$ with $\varphi''$ in the double integral, and the PDE viscosity identification
     between `\eqref{A.21}` and `\eqref{GrindEQ__4_4_}` under $\varphi := K$.
   - **Formalization**: [`viscAuxPhi`](Papers/arxiv_2203_02788/MacroscopicIdentities.lean) defines $\varphi(s) := s K(s)$, under
     which the exact discrete viscosity identity
     [`interp_viscosity_diff_identity`](Papers/arxiv_2203_02788/MacroscopicIdentities.lean) (with
     `deriv (deriv (viscAuxPhi K))` in the double integral), the $O(n^{-1})$ bound
     [`interp_viscosity_diff_bound`](Papers/arxiv_2203_02788/MacroscopicEstimates.lean), the macroscopic force expansion
     [`macroForceTerm_eq_expanded`](Papers/arxiv_2203_02788/MacroscopicEstimates.lean), and the continuum limits
     [`tendsto_macroPRCC_of_interp`](Papers/arxiv_2203_02788/MacroscopicLimit.lean) and
     [`tendsto_macroNCC_of_interp`](Papers/arxiv_2203_02788/MacroscopicLimit.lean) hold.

4. **Codomain of the interpolating force `G` in `\eqref{A.28}` (Appendix, line 1218)**
   - **Compiled statement**: Line 1218 specifies $G : \bar{\Omega} \to (0, \rho_{\max})$ satisfying
     $G(t, x_i(t)) = G_i(t)$ for $t \ge 0$ and $i = 1, \ldots, n$ in `\eqref{A.28}`.
   - **Counterexample**: By `\eqref{A.27}`, pairwise interaction forces cancel in aggregate so that
     $\sum_{i=1}^n G_i(t) = 0$ identically ([`sum_microLineForce_eq_zero`](Papers/arxiv_2203_02788/MacroscopicLine.lean)).
     Hence, for every $n \ge 1$ and every configuration, the forces $G_i(t)$ cannot all lie in
     $(0, \rho_{\max})$ ([`not_all_microLineForce_mem_Ioo_pos`](Papers/arxiv_2203_02788/MacroscopicLine.lean)).
   - **Formalization**: [`tendsto_macroNCC_of_interp`](Papers/arxiv_2203_02788/MacroscopicLimit.lean) models the interpolating
     force $G : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ as real-valued (`ℝ`-valued), matching
     the signed macroscopic force term [`macroForceTerm`](Papers/arxiv_2203_02788/MacroscopicModels.lean).

## Source & Attribution

- **Title**: *Constructing Artificial Traffic Fluids by Designing Cruise Controllers*
- **Author(s)**: Iasson Karafyllis, Dionysis Theodosis, Markos Papageorgiou
- **Copyright**: Copyright © 2022 Iasson Karafyllis, Dionysis Theodosis, Markos Papageorgiou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.02788 (`arXiv:2203.02788v1`, 2022-03-05); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled source coverage**: Covers all mathematical definitions, lemmas (Lemmas 1–3),
  theorems (Theorems 1–2), remarks, examples, macroscopic PDE models, artificial fluid
  constructions, and Appendix continuum-limit derivations in compiled lines 1–1260 (up to
  `\end{document}`) of `2-D_ACC_SCL.tex` (`arXiv:2203.02788v1`).
- **Simulation figure & Section 3.5 parameter conventions**:
  - Empirical Figure 1 (`image1`, Section 3.5, lines 312–314, plotting numerical decay rates of
    $H$ and numerical non-exponential decay checks) is a simulation plot rather than a mathematical
    theorem and is outside formalization scope; the corresponding analytical admissibility,
    closed-loop convergence, and kinematic bicycle trajectories for the `n = 10` viscous and
    inviscid benchmarks are formally proved in `ControllerExamples.lean`.
  - In Section 3.5 (lines 302–308), the source lists concrete numerical constants (`v_max = 35`,
    `a = 7.2`, `φ = 0.25`, `p = 5.11`, `L = 5.59`, `λ = 25`, `c = 1.5`, `ε = 0.2`, `A = 1`,
    `μ₁ = 0.4` for NCC) while omitting numerical values for `v*` and for PRCC `μ₁`, and printing
    `β = 1` for the CLF parameter `b = 1`. `ControllerExamples.lean` completes this admissible
    parameter choice with `v* = 30`, PRCC `μ₁ = 2/5 = 0.4`, and `b = 1`, verifying admissibility
    (`cos 0.25 > 30 / 35`).
- **Appendix continuum limit hypotheses**: In the Appendix (`\eqref{A.6}`–`\eqref{A.31}`), the
  passage from 1D longitudinal microscopic ODEs to the macroscopic PDE systems assumes sequences of
  microscopic solutions interpolated by smooth Eulerian profiles $(\rho, v)$ (and a continuous
  real-valued interpolating interaction force $G$ for NCC) satisfying uniform spacing and
  derivative bounds; `MacroscopicLimit.lean` formalizes these continuum limits conditionally on
  those regularity and interpolation hypotheses (`tendsto_macroPRCC_of_interp` and
  `tendsto_macroNCC_of_interp`). Literature remarks citing external work (such as inviscid NCC
  PDE stability in `[12]`, Remark (iii)) are context citations rather than claims proved here.
- **Formalization notes**: Four compiled statement discrepancies (in `\eqref{GrindEQ__5_6_}`,
  `\eqref{GrindEQ__4_10_}`, `\eqref{A.14}`/`\eqref{A.17}`/`\eqref{A.21}`/`\eqref{A.30}`, and
  `\eqref{A.28}`) are documented with compiling genuine-carrier counterexamples and verified repairs
  in `## Formalization Notes`.

## Module Map

All modules export public declarations inside `namespace Papers.arxiv_2203_02788` via
[`Papers/arxiv_2203_02788.lean`](Papers/arxiv_2203_02788/):

| Module | Paper Sections / Equations | Key Declarations |
|:--- |:--- |:--- |
| `Model.lean` | Sec. 2 `(2.1)`–`(2.7)`, Sec. 3.1 `(3.1)`–`(3.9)`, `(3.18)` | `TrafficState`, `RoadGeometry`, `IsAdmissibleRoad`, `roadDomain`, `CruisePotentials`, `IsAdmissiblePotentials`, `IsInviscid`, `newtonianCLF`, `relativisticCLF` |
| `SizeBounds.lean` | Sec. 3.2–3.3 Lemmas 1–2, Sec. 5 `(5.1)`–`(5.7)`, Lemma 3 | `angleSizeBound`, `latSizeBound`, `distSizeBound`, `relSpeedLower`, `relSpeedUpper`, `lemma_1_newtonian_partial_size`, `half_speedWell_le_relativisticCLF`, `lemma_2_relativistic_size`, `lemma_3_barbalat_second_deriv`, `erratum_5_6_counterexample` |
| `Coupling.lean` | Sec. 2 `(2.2)`, Sec. 3.2–3.3, Sec. 5 `(5.8)`–`(5.10)`, `(5.46b)`–`(5.47)` | `longForce`, `latForce`, `viscCoupling`, `viscDissipation`, `steerBaseDenom`, `sum_longForce_eq_zero`, `IsBicycleTrajectoryOn`, `hasDerivWithinAt_newtonianCLF`, `hasDerivWithinAt_relativisticCLF` |
| `TrajectoryBounds.lean` | Sec. 5 `(5.17)`–`(5.22)`, `(5.34)`–`(5.39)`, `(5.55)` | `abs_longForce_le`, `abs_latForce_le`, `abs_ellipticalDist_rate_le`, `exists_hasDerivAt_longForce_bound`, `exists_hasDerivAt_viscDissipation_bound` |
| `RelativisticFeedback.lean` | Sec. 3.3 `(3.20)`–`(3.27)`, Sec. 5 `(5.11)`–`(5.13)`, `(5.23)`–`(5.28)` | `prccQ`, `prccBeta`, `prccAlpha`, `prccAccel`, `prccSteer`, `prccVectorField`, `prccAccel_eq_of_isInviscid`, `prcc_decentralized_adjacent`, `exists_unique_prcc_trajectory`, `prcc_control_bounds` |
| `RelativisticController.lean` | Sec. 3.4 Theorem 1 `(3.28)`–`(3.31)`, Remark 2, Sec. 5 `(5.14)`–`(5.39)` | `tendsto_prccDissipation_zero`, `tendsto_prcc_velocities`, `tendsto_prcc_controls_zero`, `theorem_1_prcc_closed_loop`, `prcc_accel_le_of_sublevel` |
| `NewtonianFeedback.lean` | Sec. 3.2 `(3.11)`–`(3.17)`, Sec. 5 `(5.40)`–`(5.57)` | `nccGainK`, `nccAccel`, `nccSteer`, `nccVectorField`, `nccAccel_congr_of_isInviscid`, `exists_unique_ncc_global_solution`, `abs_nccAccel_le_nccBoundQ3`, `abs_nccSteer_le_nccBoundQ4` |
| `NewtonianController.lean` | Sec. 3.4 Theorem 2 `(3.32)`–`(3.33)`, Remark 2, Sec. 5 `(5.57)`–`(5.63)` | `ncc_decentralized_adjacent`, `tendsto_nccDissipation_zero`, `tendsto_ncc_velocities`, `tendsto_ncc_controls_zero`, `theorem_2_ncc_closed_loop`, `ncc_accel_le_of_sublevel` |
| `Sec35Potentials.lean` | Sec. 2 `(2.1)`–`(2.2)`, Sec. 3.5 `(3.34)`–`(3.37)` | `IsKinematicBicycleTrajectoryOn`, `isKinematicBicycleTrajectoryOn_steeringAngle_iff`, `sec35PairPotential`, `sec35BoundaryPotential`, `sec35ViscKernel`, `sec35Ramp`, `isAdmissiblePotentials_sec35` |
| `ControllerExamples.lean` | Sec. 3.5 (`n = 10` comparison) | `benchmarkRoad10`, `benchmarkPotentials10`, `benchmarkInitialState10_mem_roadDomain`, `benchmark10_prcc_viscous`, `benchmark10_prcc_inviscid`, `benchmark10_prcc_kinematic_trajectory`, `benchmark10_ncc_viscous`, `benchmark10_ncc_inviscid`, `benchmark10_ncc_kinematic_trajectory` |
| `MacroscopicModels.lean` | Sec. 4 `(4.1)`–`(4.6)`, Assumption H, Table 1, Remarks (i)–(iv), `(A.22)` | `IsAdmissibleTrafficFluid`, `macroQ`, `SatisfiesContinuityPDE`, `SatisfiesMacroPRCC`, `SatisfiesMacroNCC`, `traveling_equilibrium_macroPRCC`, `stationary_equilibrium_macroNCC`, `SatisfiesAssumptionHKernels`, `inducedViscosity`, `inducedPressure`, `artificialFluid_nonmonotone` |
| `MacroscopicTransform.lean` | Sec. 4 `(4.7)`–`(4.10)` | `macroSpeedMap`, `macroSpeedInv`, `SatisfiesTransformedMacroPRCC`, `satisfiesMacroPRCC_iff_transformed`, `not_satisfiesPrintedEq410_of_equilibrium`, `erratum_4_10_counterexample` |
| `MacroscopicLine.lean` | Appendix `(A.1)`–`(A.5)`, `(A.23)`–`(A.28)` | `interSpacing`, `lineDomain`, `microLineForce`, `sum_microLineForce_eq_zero`, `not_all_microLineForce_mem_Ioo_pos`, `allPairsLineForce_eq_microLineForce`, `IsMicroLinePRCCSol`, `IsMicroLineNCCSol` |
| `MacroscopicIdentities.lean` | Appendix `(A.6)`–`(A.17)`, `(A.29)`–`(A.30)` | `interp_continuity_integral_identity`, `interp_spacing_diff_identity`, `interp_pressure_diff_identity`, `viscAuxPhi`, `viscAuxTheta`, `interp_viscosity_diff_identity`, `interp_ncc_force_identity`, `erratum_A_14_counterexample` |
| `MacroscopicBridge.lean` | Sec. 1 Notation, Appendix `(A.1)`–`(A.5)`, `(A.10)` | `IsBigOInvPow`, `EqAddBigOInvPow`, `lineState`, `isBicycleTrajectoryOn_line_prcc_iff`, `isBicycleTrajectoryOn_line_ncc_iff`, `tendsto_continuityPDE_of_interp` |
| `MacroscopicEstimates.lean` | Appendix `(A.18)`–`(A.22)`, `(A.31)` | `interp_spacing_diff_bound`, `interp_pressure_diff_bound`, `interp_viscosity_diff_bound`, `interp_ncc_force_bound`, `macroForceTerm_eq_expanded`, `interp_force_inv_cube_diff_bound` |
| `MacroscopicLimit.lean` | Appendix `(A.1)`–`(A.31)` to Sec. 4 `(4.3)`–`(4.4)`, `(4.6)` | `tendsto_macroPRCC_of_interp`, `tendsto_macroNCC_of_interp`, `macro_continuum_limit_joint_nonvacuity` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2203_02788'
lake exe axioms --module 'Papers.arxiv_2203_02788'
```

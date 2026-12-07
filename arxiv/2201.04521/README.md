# Optimal Driving Under Traffic Signal Uncertainty (`arXiv:2201.04521v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Mallory E. Gaspard and Alexander Vladimirsky, *"Optimal Driving Under Traffic Signal Uncertainty"* (`arXiv:2201.04521v1`).

## Formalization Notes

Notes on compiled-source statement discrepancies and explicit hypothesis choices identified while formalizing Mallory E. Gaspard and Alexander Vladimirsky, *"Optimal Driving Under Traffic Signal Uncertainty"* (`arXiv:2201.04521v1`, CC BY 4.0).

### 1. Stage-1 Bilinear Self-Weight Positivity and Decoupling at Zero Velocity (`numerics.tex:65, 71–78`)

- **Compiled source claim**: In Section 4.1 (*Stage 1: Stationary HJB Solve*, `numerics.tex:57–79`), the semi-Lagrangian interpolation weights multiplying $(Q_{i, j}, Q_{i, j+1}, Q_{i-1, j+1}, Q_{i-1, j})$ are asserted to satisfy
  > *"with the nonnegative bilinear coefficients adding up to 1 and $\gamma_1(a) < 1$ for all $a$ values"* (`numerics.tex:64–65`),
  and the first equation of Eq. (15) (`numerics.tex:43–52`) over $a \in [0, \beta]$ is replaced (`numerics.tex:68–79`) by minimizing the decoupled quotient dividing by $1 - \gamma_1(a)$ over $a \in [0, \beta]$.
- **Note**: When $j = 0$ (zero initial speed $v_0 = 0$) and $a = 0$, the exact characteristic foot stagnates at $\tilde{\mathbf{x}}_{i, 0}^0 = \mathbf{x}_{i, 0}$, yielding $\gamma_1(0) = 1$ and $\gamma_2(0) = \gamma_3(0) = \gamma_4(0) = 0$. Consequently, $1 - \gamma_1(0) = 0$:
  1. The universal inequality $\gamma_1(a) < 1$ for all $a \in [0, \beta]$ fails at $j = 0, a = 0$ for every grid with $N_d \ge 1$ and $N_v \ge 1$.
  2. Merely restricting the decoupled quotient to $(0, \beta]$ does not preserve equivalence when the time-penalty weight vanishes ($c_3 = 0 < c_1$): on any such grid, $Q \equiv 0$ solves the coupled Stage-1 system globally via $a = 0$, whereas the decoupled quotient over $(0, \beta]$ at $(i, 0)$ is bounded strictly away from zero.
- **Formalization, counterexample, and adjusted formulation (`NumericsStage1.lean`)**: All proofs use standard Lean axioms inside `namespace Papers.arxiv_2201_04521`:
  - `Papers.arxiv_2201_04521.gamma1_zero_zero_eq_one`: proves `slFoot (G.gridState i 0) 0 τ = G.gridState i 0`, `gamma1 G i 0 τ 0 = 1`, and `gamma2 = gamma3 = gamma4 = 0` for every $i \ge 1$ and $\tau \in \mathbb{R}$.
  - `Papers.arxiv_2201_04521.gamma1_lt_one_iff`: gives the sharp equivalence $\gamma_1(a) < 1 \iff (0 < j \lor 0 < a)$ for $1 \le i$, $j < N_v$, $0 < \tau \le \Delta t$, and $a \in [0, \beta]$.
  - `Papers.arxiv_2201_04521.stage1_decoupled_iff_of_pos_vel`: proves unconditional coupled-vs.-decoupled equivalence over $a \in [0, \beta]$ whenever $0 < j < N_v$.
  - `Papers.arxiv_2201_04521.stage1_decoupled_zero_vel_iff_of_c3_pos`: proves the adjusted formulation at $j = 0$ when $c_3 > 0$: the decoupled ratio diverges to $+\infty$ as $a \to 0^+$ and minimizing it over $a \in (0, \beta]$ is equivalent to the coupled equation over $[0, \beta]$.
  - `Papers.arxiv_2201_04521.isStage1CoupledSolution_stage1SweepSolve` and `Papers.arxiv_2201_04521.stage1CoupledSolution_unique_of_c3_pos`: construct the single-sweep Gauss–Seidel solver `stage1SweepSolve` using the repaired $(0, \beta]$ domain at $j = 0$ and prove global existence and uniqueness for every $c_3 > 0$.
  - `Papers.arxiv_2201_04521.stage1_decoupled_discrepancy_of_c3_zero` and `Papers.arxiv_2201_04521.stage1_decoupled_counterexample_c3_zero`: prove the concrete counterexample on `benchmarkSignal 1 1 0` and the $345 \times 181$ `benchmarkGrid S0 1` at $\tau = \Delta t$, where $Q \equiv 0$ satisfies `IsStage1CoupledSolution` globally while $\gamma_1(0) = 1$ and the decoupled infimum over $(0, \beta]$ at $(1, 0)$ is strictly positive.

### 2. Conditional Tail-Probability Guard in Sequential Uncertain Dynamic Programming (`opt_driving_under_uncert.tex:67–71`)

- **Compiled source context**: In Section 3 (`opt_driving_under_uncert.tex:62–72`, Eq. (13)), the conditional transition probability $\hat{p}_i = \mathbb{P}(\widetilde{T}_Y = T_i \mid \widetilde{T}_Y > T_{i-1}) = p_i / \sum_{j=i}^n p_j$ implicitly assumes a nonzero surviving tail probability $\sum_{j=i}^n p_j > 0$.
- **Formalization (`Uncertainty.lean`)**:
  - `Papers.arxiv_2201_04521.uncertainPhaseIValue_eq_sInf_condExpectedCost` explicitly requires `0 < tailProbSum pmf i` ($\mathbb{P}(\widetilde{T}_Y \ge T_i) > 0$) to guard the division in `condExpectedCost` against Lean's `/ 0` totalization, without requiring every outcome mass (in particular the final mass $p_{n-1}$) to be positive.
  - At the initial stage $i = 0$, `Papers.arxiv_2201_04521.uncertainPhaseIValue_zero_eq_sInf_expectedCost` discharges `tailProbSum pmf 0 = 1 > 0` unconditionally for any `pmf : PMF (Fin n)`.

### 3. Weight Positivity and Horizon Equality in $\mathcal{J}_3$-Constrained Pareto Efficiency (`numerics.tex:146–157`)

- **Compiled source context**: Section 4.3 (`numerics.tex:153–157`) sweeps positive weight ratios $c_1 / c_2$ and chooses $c_3$ so that the $K$-optimal trajectory satisfies $\mathcal{J}_3 = T^\dagger$, producing a $\mathcal{J}_3$-constrained Pareto front for $(\mathcal{J}_1, \mathcal{J}_2)$.
- **Formalization (`ParetoFront.lean`)**:
  - `Papers.arxiv_2201_04521.isEfficient_fuelComfort_of_constrained_min`, `Papers.arxiv_2201_04521.isEfficient_fuelComfort_of_phaseGOptimal`, and `Papers.arxiv_2201_04521.isEfficient_fuelComfort_of_eq_phaseGValue` explicitly assume `0 < gamma`, `0 < S.c1`, `0 < S.c2`, and exact horizon equality `cumTimeCost t T_star = Td`, as strict Pareto efficiency over `admTd` fails if a scalarization weight vanishes or if `cumTimeCost t T_star < Td` leaves slack.
  - Under the weaker disjunction `0 < S.c1 ∨ 0 < S.c2`, weak Pareto efficiency is proved in `Papers.arxiv_2201_04521.isWeaklyEfficient_fuelComfort_of_constrained_min` and `Papers.arxiv_2201_04521.isWeaklyEfficient_fuelComfort_of_phaseGOptimal`.

### 4. Fixed-Horizon Characteristic Optimality and Example 1A Exact Analytical Costs (`examples.tex:13–33`)

- **Compiled source context**: Section 5 (`examples.tex:13–33`) derives the three-stage characteristic optimal control structure in Phase $G$ and reports the Example 1A optimal trajectory costs $\mathcal{J}_1 = 20.11$, $\mathcal{J}_2 = 66.82$, $\mathcal{J}_3 = 11.73\,\mathrm{s}$ from the $345 \times 181$ semi-Lagrangian grid for $(c_1, c_2, c_3) = (0.025, 0.025, 0.95)$ starting from $(80, 0)$.
- **Formalization (`ParetoAndCharacteristics.lean`)**:
  - `Papers.arxiv_2201_04521.phaseGCost_sub_characteristicControl_ge`, `Papers.arxiv_2201_04521.phaseGCost_le_of_characteristicControl_fixed_horizon`, `Papers.arxiv_2201_04521.ae_eq_characteristicControl_of_phaseGCost_eq`, and `Papers.arxiv_2201_04521.isEfficient_fuelComfort_characteristicControl` explicitly assume `0 < S.c2`, `0 ≤ pd`, `t₀ ≤ T`, terminal target attainment `dCoord (odeTraj t₀ x₀ (characteristicControl S pd T) T) = S.dStar` for the characteristic trajectory, and `dCoord (odeTraj t₀ x₀ a T) ≤ S.dStar` for competing fixed-horizon controls.
  - `Papers.arxiv_2201_04521.example1ControlA_admissible_and_costs` verifies three-stage admissibility, global Phase-$G$ optimality (`phaseGCost = phaseGValue` and `IsMinOn` over `admPhaseGSet`), $\mathcal{J}_3$-constrained Pareto efficiency, and the exact continuous-time analytical costs $(\mathcal{J}_1, \mathcal{J}_2, \mathcal{J}_3) = (20.12, 1251967/18750, 8401403749/716775000) \approx (20.12, 66.77, 11.72)$, matching the semi-Lagrangian grid figures in `examples.tex:30–31` up to discretization error.

## Source & Attribution

- **Title**: *Optimal Driving Under Traffic Signal Uncertainty*
- **Author(s)**: Mallory E. Gaspard, Alexander Vladimirsky
- **Copyright**: Copyright © 2022 Mallory E. Gaspard, Alexander Vladimirsky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.04521 (`arXiv:2201.04521v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations in `Papers.arxiv_2201_04521` are formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero external axioms, and zero unproved hypotheses. They cover:

- **Problem formulation (Section 2)**: frictionless point-mass corridor dynamics on `EuclideanSpace ℝ (Fin 2)`, multi-criteria running cost $K(\mathbf{x}, a) = c_1 [a]_+ + c_2 a^2 + c_3$, Phase-$G$ exit-time value function $q$, stationary HJB viscosity characterization, speed-limit boundary formula, and non-deceleration reduction to $[0, \beta]$.
- **State constraints and deterministic $Y$–$R$ phase (Section 2)**: braking invariant $\Phi_\alpha$, stopping parabola $d_\alpha(v)$ and red disallowed region $\mathcal{I}_R$, yellow acceleration boundary $d_\beta(v, t)$ and dilemma zone $\mathcal{I}_Y(t)$, exact dilemma-free criterion $\mathcal{I}_Y(T_Y) = \emptyset \iff \bar{v} / (2\alpha) < D_Y$, $t \to T_R$ closure limits, closed-form boundary values $C_\alpha$ and $C_\beta$, discontinuous backward-time HJB viscosity solutions on feasible open yellow/red domains, and jump discontinuity along $d = d_\beta(v, t)$.
- **Initial green phase under $\widetilde{T}_Y$ uncertainty (Section 3)**: yellow-transition terminal payoff $\delta(\mathbf{x}) = u(\mathbf{x}, T_Y)$, deterministic initial green value $w$, $n = 2$ algebraic expectation decomposition, general $n$-outcome conditional probabilities $\hat{p}_i$ and sequential backward value functions $w^i$ satisfying the recursive terminal conditions, discontinuous HJB characterizations, and full equivalence with non-anticipative expected-cost minimization.
- **Semi-Lagrangian numerical schemes and trajectory tracing (Section 4)**: Cartesian $(d, v, t)$ grid, CFL localization, Golden Section Search convergence, Stage-1 stationary bilinear weights, diagonal decoupling, single-sweep Gauss–Seidel existence/uniqueness (`stage1SweepSolve`, with the zero-velocity discrepancy, counterexample on `benchmarkGrid`, and sharp $c_3 > 0$ repair logged in `## Formalization Notes`), exact speed-limit nodal agreement, Stage-2 adaptive cut-cell interpolants (`redCutCellInterp`, `yellowCutCellInterp`), contraction-mapping time-slice fixed-point solvers and two-pass sweeps, Stage-3 distribution-reuse sweeps, and deterministic and $n$-outcome uncertain closed-loop trajectory-tracing ODE existence, uniqueness, and non-anticipativity.
- **Pareto fronts, characteristics, and numerical-section analytical results (Sections 4.3 & 5)**: $\mathcal{J}_3$-constrained Pareto efficiency for $(\mathcal{J}_1, \mathcal{J}_2)$, Pontryagin three-stage characteristic structure, strong-convexity optimality and almost-everywhere uniqueness, and concrete analytical theorems for Examples 1–5 (`examples.tex`). Computed floating-point plots and heatmaps reported in Section 5 figures are empirical simulation outputs and are outside formal scope, whereas all underlying analytical formulas, cost separations, feasibility thresholds, and exact benchmark instantiations are formally verified.

## Module Layout

### Paper Modules (`Papers.arxiv_2201_04521`)

- `Papers/arxiv_2201_04521/Defs.lean` — `TrafficSignal`, `benchmarkSignal`, `equalWeightSignal`, `StateVec`, `spatialDomain`, `controlSet`, `dynField`, `runningCost`, `constituentRunningCost`, `odeVel`, `odePos`, `odeTraj`.
- `Papers/arxiv_2201_04521/PhaseG.lean` — `IsAdmissiblePhaseG`, `phaseGCost`, `phaseGValue`, `phaseGValue_at_vBar`, `isStationaryHJSolutionOn_phaseGValue`, `phaseGValue_eq_sInf_nonneg_controls`.
- `Papers/arxiv_2201_04521/StateConstraints.lean` — `phiAlpha`, `dAlpha`, `disallowedR`, `exists_stop_before_dEll_iff`, `sR`, `sBeta`, `vCrit`, `sHatBeta`, `dBeta`, `exists_cross_by_tR_iff`, `disallowedY`, `disallowedY_tY_eq_empty_iff`, `disallowedY_tR_eq_closure_disallowedR`.
- `Papers/arxiv_2201_04521/PhaseYRValue.lean` — `IsCrossingPhaseYR`, `IsWaitingPhaseYR`, `IsAdmissiblePhaseYR`, `phaseYRCost`, `phaseYRValue`, `phaseYRValue_tG`, `phaseYRValue_shift_tY`, `phaseYRValue_downstream_eq_phaseGValue`.
- `Papers/arxiv_2201_04521/PhaseYRBoundaries.lean` — `sG`, `sAlpha`, `sHatAlpha`, `cAlpha`, `cBeta`, `phaseYRValue_on_dAlpha_eq_cAlpha`, `phaseYRValue_on_dBeta_eq_cBeta`.
- `Papers/arxiv_2201_04521/PhaseYRHJB.lean` — `isDiscontinuousBackwardHJSolutionOnSet_phaseYRValue`, `not_continuousAt_phaseYRValue_on_dBeta`, `dBeta_equalWeightSignal_example3`, `example3_cost_separation`, `not_continuousAt_phaseYRValue_example3`.
- `Papers/arxiv_2201_04521/NumericsGrid.lean` — `SLGrid`, `benchmarkGrid`, `slFoot`, `slFoot_cfl_bounds`, `slFoot_mem_cell_of_pos`, `slControlObj`, `existsUnique_isStrictUnimodalMinOn_slControlObj`, `slControlObj_goldenSectionIter_converges`.
- `Papers/arxiv_2201_04521/NumericsStage1.lean` — `gamma1`–`gamma4`, `stage1FootInterp`, `gamma1_zero_zero_eq_one`, `gamma1_lt_one_iff`, `stage1_decoupled_iff_of_pos_vel`, `stage1_decoupled_zero_vel_iff_of_c3_pos`, `stage1_decoupled_counterexample_c3_zero`, `stage1_speedLimit_row_eq_phaseGValue`, `stage1SweepSolve`, `isStage1CoupledSolution_stage1SweepSolve`, `stage1CoupledSolution_unique_of_c3_pos`.
- `Papers/arxiv_2201_04521/NumericsSweeps.lean` — `gridSpatialInterp`, `slNodeUpdate`, `stage2SLStep`, `exists_adaptive_red_step_pos`, `redBoundaryFormula`, `yellowBoundaryFormula`, `yellowTwoPassSL`, `stage3CondProb`, `stage3SLSweep`, `stage3SLSweep_congr_deltaGrid`, `trilinearCellInterp`, `gridTrilinearInterp`, `detTracedFeedback`.
- `Papers/arxiv_2201_04521/NumericsCutCells.lean` — boundary-formula links (`redBoundaryFormula_eq_phaseYRValue`, `yellowBoundaryFormula_eq_phaseYRValue`), `spaceTimeCutCellEval`, `dAlphaInv`, `dBetaInv`, `redCutCellInterp`, `gridRedCutInterp`, `yellowCutCellInterp`, `gridYellowCutInterp`.
- `Papers/arxiv_2201_04521/NumericsStage2.lean` — `adaptiveRedStep`, `adaptiveRedStep_feasible`, `SliceGrid`, `stage2RedSliceOp`, `contractingWith_stage2RedSliceOp`, `stage2RedSliceSolve`, `abs_stage2RedSliceSolve_sub_le`, `stage2RedSliceSolve_eq_slNodeUpdate_of_uncut`, `stage2RedSweep`.
- `Papers/arxiv_2201_04521/NumericsStage2Yellow.lean` — `dBeta_sub_abs_le`, `dBeta_time_sub_mem`, `adaptiveYellowStep`, `adaptiveYellowStep_feasible`, `stage2YellowSliceOp`, `contractingWith_stage2YellowSliceOp`, `stage2YellowSliceSolve`, `abs_stage2YellowSliceSolve_sub_le`, `stage2YellowSliceSolve_eq_slNodeUpdate_of_uncut`, `stage2YellowPass2Sweep`, `stage2YellowTwoPassSweep`.
- `Papers/arxiv_2201_04521/NumericsTracing.lean` — `activeGreenStage`, `uncertainTracedFeedback`, `uncertainTracedFeedback_nonanticipative`, `uncertainTracedFeedback_admissible`, `lipschitzWith_linearGridInterp`, `lipschitzWith_gridSpatialInterp`, `lipschitzWith_gridTrilinearInterp_state`, `existsUnique_detTracedTrajectory`, `existsUnique_uncertainTracedTrajectory`, `uncertainTracedTrajectory_nonanticipative`.
- `Papers/arxiv_2201_04521/Uncertainty.lean` — `deltaCost`, `detPhaseIGreenValue`, `twoOutcomeExpectedCost_pmf_eq_split`, `stage3CondProb_eq_condProb_measure`, `uncertainPhaseIValue`, `uncertainPhaseIValue_terminal_of_lt`, `isDiscontinuousBackwardHJSolutionOnSet_uncertainPhaseIValue`, `IsAdmissibleNonAnticipative`, `uncertainPhaseIValue_eq_sInf_condExpectedCost`, `uncertainPhaseIValue_zero_eq_sInf_expectedCost`.
- `Papers/arxiv_2201_04521/ParetoFront.lean` — `cumFuelCost`, `cumComfortCost`, `cumTimeCost`, `admTd`, `isEfficient_fuelComfort_of_constrained_min`, `isEfficient_fuelComfort_of_phaseGOptimal`, `isEfficient_fuelComfort_of_eq_phaseGValue`, `isEfficient_benchmarkSignal_at_vBar`.
- `Papers/arxiv_2201_04521/ParetoAndCharacteristics.lean` — `phaseGOptAccel`, `characteristicAccel`, `hjb_characteristic_control_three_stages`, `characteristicControl`, `phaseGCost_le_of_characteristicControl_fixed_horizon`, `ae_eq_characteristicControl_of_phaseGCost_eq`, `example1ControlA_admissible_and_costs`, `isEfficient_example1CharacteristicB`.
- `Papers/arxiv_2201_04521/Examples.lean` — `example2Start`, `example2_dAlpha_lt_and_waiting_admissible`, `example4Start`, `example4_crossing_separation`, `example5Start`, `example5PMF`, `example5_stage3CondProb_values`, `example5_crossing_feasible_T2_T3`.

### Supporting Reusable Modules

- `PaperLib/Analysis/Viscosity/StationaryHJ.lean` — stationary and backward-time first-order Hamilton–Jacobi viscosity theory.
- `PaperLib/Analysis/Viscosity/DiscontinuousHJ.lean` — semicontinuous envelopes, discontinuous viscosity solutions, and optimal-control Bellman dynamic-programming bridges.
- `PaperLib/NumericalAnalysis/SemiLagrangian/Bilinear.lean` — rectangular $\mathcal{Q}_1$ bilinear interpolation, quadratic error bounds, weight-one characterizations, and diagonal semi-Lagrangian fixed-point decoupling.

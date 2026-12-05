# Safe Hierarchical Model Predictive Control and Planning for Autonomous Systems

Lean 4 formalization under standard Lean axioms of Markus Kögel, Mohamed Ibrahim, Christian Kallies, and Rolf Findeisen, *Safe Hierarchical Model Predictive Control and Planning for Autonomous Systems*, `arXiv:2203.14269v1` (`paper.tex`).

## Formalization Notes

The notes below record two minor typographical discrepancies in Markus Kögel, Mohamed Ibrahim, Christian Kallies, and Rolf Findeisen, *Safe Hierarchical Model Predictive Control and Planning for Autonomous Systems*, `arXiv:2203.14269v1` (`paper.tex`), together with their compiling Lean counterexamples in [`Papers/arxiv_2203_14269/Errata.lean`](Papers/arxiv_2203_14269/Errata.lean) and the amended definitions used in the formalization.

### 1. Summation Index Shift in the Inter-Sampled Reference (Section 3.1, Eq. (12))

- **Source location**: `arXiv:2203.14269v1`, `paper.tex`, Section 3.1, Eq. (12) (`\label{input_lower}`, line 395).
- **Note**: Eq. (12) writes the inter-sampled reference trajectory over $j \in \{0, \ldots, M\}$ as
  $$x_{\text{ref}}(k_p M + j) = A^j x_p^\star(k_p \mid k_p) + \sum_{m=0}^{j} A^{m-1} B u_p^\star(k_p \mid k_p).$$
  At $m = 0$, the summand contains $A^{-1}$, which is undefined when $A$ is singular (for example, a discrete-time double integrator) and adds an extraneous $A^{-1} B u_p^\star$ term even when $A$ is invertible. Consequently, the literal formula fails the boundary consistency conditions $x_{\text{ref}}(k_p M) = x_p^\star(k_p \mid k_p)$ at $j = 0$ and $x_{\text{ref}}((k_p + 1) M) = A_p x_p^\star(k_p \mid k_p) + B_p u_p^\star(k_p \mid k_p)$ at $j = M$ (compare Eq. (6), and Eq. (10), where the sum runs over $m = 0, \ldots, \ell - 1$ with $A^m$).
- **Counterexamples**: Formalized in [`Papers/arxiv_2203_14269/Errata.lean`](Papers/arxiv_2203_14269/Errata.lean) as `eq12_literal_sum_fails_zero_and_period` (on the controllable 1-state plant $A = [1], B = [1], x_p^\star = [0], u_p^\star = [1], M = 2$, where the literal sum evaluates to $1 \neq 0$ at $j = 0$ and $3 \neq 2$ at $j = M$) and `eq12_singular_double_integrator_not_isUnit` (on the controllable singular double-integrator shift plant $A = \bigl[\begin{smallmatrix} 0 & 1 \\ 0 & 0 \end{smallmatrix}\bigr], B = \bigl[\begin{smallmatrix} 0 \\ 1 \end{smallmatrix}\bigr]$).
- **Formalized statement**: [`Papers/arxiv_2203_14269/UpperPlanner.lean`](Papers/arxiv_2203_14269/UpperPlanner.lean) defines `interSampleRef` with the standard zero-order hold sum $\sum_{m=0}^{j-1} A^m B u_p^\star$, satisfying `interSampleRef_zero` and `interSampleRef_period`.

### 2. Omitted Overdot on Angular Velocity in the 6-DOF Rigid-Body Equation (Appendix A, Eq. (18))

- **Source location**: `arXiv:2203.14269v1`, `paper.tex`, Appendix A, Eq. (18) (`\label{eq:lin_model_q}`, lines 828–837).
- **Note**: In the matrix Newton–Euler equation
  $$\begin{bmatrix} m_t \mathbf{I}_{3\times 3} & 0 \\ 0 & \mathbf{I} \end{bmatrix} \begin{bmatrix} \dot{V} \\ W \end{bmatrix} + \begin{bmatrix} W \times m_t V \\ W \times \mathbf{I} W \end{bmatrix} = \begin{bmatrix} F \\ T \end{bmatrix},$$
  the second entry of the derivative vector is printed as $W$ rather than $\dot{W}$, which literally yields $\mathbf{I} W + W \times \mathbf{I} W = T$ instead of the rotational Euler equation $\mathbf{I} \dot{W} + W \times \mathbf{I} W = T$.
- **Counterexample**: Formalized in [`Papers/arxiv_2203_14269/Errata.lean`](Papers/arxiv_2203_14269/Errata.lean) as `eq18_missing_overdot_counterexample`, showing that for symmetric positive-definite inertia $\mathbf{I} = I_3$, steady angular velocity $W = (1, 0, 0)^\top$, zero angular acceleration $\dot{W} = 0$, and zero torque $T = 0$, the rotational Euler equation holds while $\mathbf{I} W + W \times \mathbf{I} W = (1, 0, 0)^\top \neq 0$.
- **Formalized statement**: [`Papers/arxiv_2203_14269/QuadcopterDynamics.lean`](Papers/arxiv_2203_14269/QuadcopterDynamics.lean) defines `newtonEulerRotEq` and `newtonEulerBodyDyn` with angular acceleration $\dot{W}$ and proves the instantaneous kinetic-energy power balance `newtonEuler_kineticEnergy_hasDerivAt`.

## Source & Attribution

- **Title**: *Safe Hierarchical Model Predictive Control and Planning for Autonomous Systems*
- **Author(s)**: Markus Koegel, Mohamed Ibrahim, Christian Kallies, Rolf Findeisen
- **Copyright**: Copyright © 2022 Markus Koegel, Mohamed Ibrahim, Christian Kallies, Rolf Findeisen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.14269 (`arXiv:2203.14269v1`); arXiv eess.SY (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Coverage

Every theoretical definition, assumption, proposition, remark, MILP reformulation, and quadcopter dynamical model in `arXiv:2203.14269v1` is formalized and proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Uncertain plant, obstacles, operating modes & contracts (Sections 2–3)**: discrete-time linear dynamics with additive disturbances, polyhedral obstacles with disjunctive half-space characterization and Minkowski-enlarged obstacle avoidance, operating regions/modes with mode-dependent polyhedral disturbance bounds (Assumption 2), multi-rate planning dynamics $(A_p, B_p)$ and controllability inheritance via the Popov–Belevitch–Hautus criterion (Assumption 1), and precision contracts.
- **Upper-layer moving horizon planner (Section 3.1)**: inter-sample consistency (Assumption 3) and its direct polyhedral realization, terminal positive-invariant sets and steady-state synthesis (Assumption 4), upper-layer feasibility and $\ell_\infty$-norm cost, inter-sampled reference trajectory and obstacle avoidance, recursive feasibility of the upper-layer planner (Proposition 1), and open-loop planning without plant feedback (Remark 1).
- **Lower-layer cyclic-horizon tube MPC & closed-loop guarantees (Section 3.2)**: growing disturbance error tubes $\mathbb{E}_i(j)$ and robust positive invariance $\mathbb{Z}_i$, cyclic shrinking prediction horizon $L_k = M - \mathrm{rem}(k, M)$, affine auxiliary feedback law and quadratic tracking cost, constraint satisfaction and obstacle avoidance (Proposition 2), three-part proof and full induction for closed-loop recursive feasibility and obstacle avoidance across both layers (Proposition 3), and online output-corridor relaxation (Remark 3).
- **Big-M MILP reformulation (Section 3.3)**: H-polyhedral mode representations, soundness and completeness of big-M operating-mode scheduling and disjunctive polyhedral obstacle avoidance, and exact linear epigraph reformulation of the $\ell_\infty$ planning objective.
- **3D quadcopter model, multi-mode corridor passage & closed-loop witness (Section 4 & Appendix A)**: coupled 6-DOF Newton–Euler rigid-body equations and kinetic-energy power balance, decoupled 10-state linearized 3D quadcopter matrices with PBH controllability proofs, multi-rate zero-order hold discretization ($T_p = 0.5\text{ s}$, $T_t = 0.05\text{ s}$, $M = 10$), polyhedral velocity/attitude constraints, conservatism reduction across operating modes, and a concrete jointly inhabited two-mode 10-state 3D quadcopter closed-loop witness. Empirical CPU runtimes and numerical trajectory plots from Section 4 are not part of the formal mathematical development.

Two minor typographical discrepancies in `arXiv:2203.14269v1` (the summation index in Eq. (12) and the missing overdot on $W$ in Appendix A, Eq. (18)) are documented with compiling counterexamples and amended formulations in `## Formalization Notes`.

## Module Map

| Source Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 & Section 3 | [`Papers/arxiv_2203_14269/Formulation.lean`](Papers/arxiv_2203_14269/Formulation.lean) | `plantStep`, `plantTraj`, `PolytopeObstacle`, `not_mem_obstacleSet_iff`, `not_mem_of_not_mem_add_neg_image`, `OperatingMode`, `ModeDisturbanceBounded`, `planStateMat`, `planInputMat`, `controlTrajectory_const_mul`, `isControllable_of_isControllable_plan`, `ContractSet`, `SatisfiesContract` |
| Section 3.1 | [`Papers/arxiv_2203_14269/UpperPlanner.lean`](Papers/arxiv_2203_14269/UpperPlanner.lean) | `IsInterSampleConsistent`, `directInterSampleSet`, `IsTerminalInvariant`, `steadyStateTerminal_isTerminalInvariant`, `upperPlanCost`, `IsUpperPlanFeasible`, `interSampleRef`, `interSampleRef_state_and_obstacle_safe`, `upperPlan_recursive_feasible` (Prop. 1), `openLoopPlan_recursive_feasible` (Rem. 1) |
| Section 3.2 | [`Papers/arxiv_2203_14269/LowerTubeMPC.lean`](Papers/arxiv_2203_14269/LowerTubeMPC.lean) | `errorTube`, `errorTube_mono`, `IsRPI`, `errorTube_subset_rpi`, `cyclicHorizon`, `auxFeedbackLaw`, `lowerTrackCost`, `IsLowerMPCFeasible`, `lowerMPC_constraint_satisfaction_and_obstacle_avoidance` (Prop. 2), `lowerMPC_feasible_of_upperPlan_feasible`, `lowerMPC_feasible_step_within_period`, `contract_and_upperPlan_feasible_at_period_end`, `hierarchicalMPC_closedLoop_recursive_feasible_and_safe` (Prop. 3), `relaxedOutputSet_obstacle_avoidance` (Rem. 3) |
| Section 3.3 | [`Papers/arxiv_2203_14269/BigMMILP.lean`](Papers/arxiv_2203_14269/BigMMILP.lean) | `PolyhedralModeData`, `IsBigMModeFeasible`, `existsUnique_active_mode_of_isBinary_sum_one`, `activeMode_polyhedral_of_isBigMModeFeasible`, `isBigMModeFeasible_of_activeMode`, `IsBigMObstacleFeasible`, `enlargedObstacle_avoided_of_isBigMObstacleFeasible`, `isBigMObstacleFeasible_of_enlargedObstacle_avoided`, `exists_infNormEpigraph_le_iff_upperPlanCost_le` |
| Section 4 & Appendix A | [`Papers/arxiv_2203_14269/QuadcopterDynamics.lean`](Papers/arxiv_2203_14269/QuadcopterDynamics.lean) | `newtonEulerTransEq`, `newtonEulerRotEq`, `newtonEulerBodyDyn`, `newtonEuler_kineticEnergy_hasDerivAt`, `quadALon`, `quadALat`, `quadAAlt`, `quadA3D`, `quadB3D`, `quadC3D`, `isControllable_quad3D`, `zohStateMat_nat_mul`, `zohInputMat_nat_mul`, `zohStateMat_quad_plan`, `zohInputMat_quad_plan`, `quadStateSet`, `quadInputSet`, `isConvexPolyhedron_quadStateSet`, `isConvexPolyhedron_quadInputSet` |
| Section 1 & Section 4 | [`Papers/arxiv_2203_14269/MultiModeQuadcopter.lean`](Papers/arxiv_2203_14269/MultiModeQuadcopter.lean) | `enlargedObstacle_mono_of_contract_subset`, `corridor_blocked_fast_passable_slow`, `quadCenterBoxObstacle`, `quadDiscA`, `quadDiscB`, `isControllable_quadDisc`, `quadModes`, `quadContracts`, `quadTwoMode_joint_assumptions`, `quadTwoMode_corridor_mode_switch`, `quadTwoMode_closedLoop_safe` |
| Section 3.1 Eq. (12) & Appendix A Eq. (18) | [`Papers/arxiv_2203_14269/Errata.lean`](Papers/arxiv_2203_14269/Errata.lean) | `eq12InvertibleLiteralSum`, `eq12_literal_sum_fails_zero_and_period`, `eq12_singular_double_integrator_not_isUnit`, `eq18_missing_overdot_counterexample` |

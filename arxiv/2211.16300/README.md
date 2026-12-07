# Formalization of *Dual adaptive MPC using an exact set-membership reformulation* (`arXiv:2211.16300v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of the paper:

> Anilkumar Parsi, Diyou Liu, Andrea Iannelli, and Roy S. Smith,
> *"Dual adaptive MPC using an exact set-membership reformulation"*, `arXiv:2211.16300v1` (2022).

All definitions, assumptions, propositions, lemmas, corollaries, theorems, algorithms, remarks,
and the concrete two-dimensional uncertain linear benchmark system of Section 6 are proved in
Lean 4 inside `namespace Papers.arxiv_2211_16300` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s.

---

## Source & Attribution

- **Title**: *Dual adaptive MPC using an exact set-membership reformulation*
- **Author(s)**: Anilkumar Parsi, Diyou Liu, Andrea Iannelli, Roy S. Smith (Automatic Control
  Laboratory, ETH Zurich; Institute for Systems Theory and Automatic Control, University of
  Stuttgart)
- **Copyright**: Copyright © 2022 Anilkumar Parsi, Diyou Liu, Andrea Iannelli, Roy S. Smith
  (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2211.16300> (`arXiv:2211.16300v1`, submitted 29 November 2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`)
  (<https://creativecommons.org/licenses/by/4.0/>, legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2211_16300.lean` and
  `Papers/arxiv_2211_16300/*.lean`) and companion `README.md` are an AI-generated mathematical
  formalization adapted from the source preprint, translating its definitions, constructions, and
  proofs into Lean 4 inside `namespace Papers.arxiv_2211_16300`. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

---

## Formalization Notes

1. **Subscript $k$ in residual vector $d_{i+1}$ (Equation (8), `main_ESM.tex:153`, `arXiv:2211.16300v1`)**:
   - **Source text**: Equation (7) (`main_ESM.tex:140–146`, ) defines
     $$\Delta_k = \left\{\theta \,\middle|\, x_{i+1} - A(\theta)x_i - B(\theta)u_i \in \mathbb{W}, \: \forall i \in \mathbb{N}_{k-\tau}^{k-1}\right\} = \left\{\theta \,\middle|\, -H_w D_i\theta \le h_w + H_w d_{i+1}, \: \forall i \in \mathbb{N}_{k-\tau}^{k-1}\right\},$$
     while Equation (8) (`main_ESM.tex:153`) prints $d_{i+1} := A_0 x_k + B_0 u_k - x_{i+1}$ with
     subscript $k$ on $(x_k, u_k)$ instead of the loop index $i$.
   - **Repair & compiling counterexample**: Because $A(\theta)x_i + B(\theta)u_i = A_0 x_i + B_0 u_i + D_i \theta$
     (Equation (2)), exact equivalence in Equation (7) holds for
     $d_{i+1} := A_0 x_i + B_0 u_i - x_{i+1}$ (`UncertainLinearSystem.residualVec`), as proved
     for all $k, \tau$ in `nonFalsifiedSet_eq_nonFalsifiedPolyhedralSet`. When $\tau \ge 2$ and
     $A_0 x_k + B_0 u_k \ne A_0 x_i + B_0 u_i$, the literal formula
     `UncertainLinearSystem.literalResidualVec` excludes $\theta^* \in \Delta_k$, witnessed by the
     standard-Lean-axioms counterexample `example_eq8_literalResidualVec_counterexample` on the
     Section 6 system `exampleSystem` at $k = 2, \tau = 2$ with $w_t = 0$. Note that Equation (28)
     (`main_ESM.tex:355–358`, ) already uses the matching loop index $i$.
2. **Typographical note on Equation (41) and Equation (43) (`main_ESM.tex:482, 510`, `arXiv:2211.16300v1`)**:
   - The summation lower limits in the display objectives of Equations (41) and (43) are typeset as
     $\sum_{l-0}^{N-1}$ (hyphen instead of `=` in $\sum_{l=0}^{N-1}$). Both Lean objectives
     (`htTotalCost`, `ftTotalCost`) sum over `l : Fin N` ($0 \le l \le N - 1$).
3. **Remark 3 and terminal feedforward shift (`main_ESM.tex:531–578`, `arXiv:2211.16300v1`)**:
   - In the proof of **Theorem 1** (`main_ESM.tex:566`), the shifted terminal feedforward is written
     as $v_{N-1|k+1} = v_{N|k+1} = v_{N|k}$ assuming constant terminal reference
     ($r_{k+1+N} = r_{k+N}$). For general time-varying reference trajectories $r$,
     `shiftFTFeedforward` uses $v_{N|k+1} = v_{N|k} + K(r_{k+1+N} - r_{k+N})$, keeping the
     terminal control policy $K(x - r_{k+1+N}) + v_{N|k+1}$ identical to
     $K(x - r_{k+N}) + v_{N|k}$ across steps.
4. **Section 6 Numerical Example and Empirical Figures (`main_ESM.tex:586–620`, `arXiv:2211.16300v1`)**:
   - Figures 1 and 2 (`histogram.eps`, `tracking_and_parameter_estimation.eps`) present Monte Carlo
     simulation plots (500 closed-loop realizations comparing HT, FT, and exact-information costs
     and parameter trajectories for $\theta^* = [-1.16, 0.96]^\top$ over $t \in [0, 100]$). Section 6
     also omits explicit numerical formulas for the offline matrices $H_x, K, \Lambda_1^F, \Lambda_2^{F,i}$
     and initial online variables, stating only that $K$ and $H_x$ satisfy Assumptions 1 and 2 and
     that $\tau = 1, N = 8, N_p = 5$ on Equation (47). In `ExampleSystem.lean` and
     `ExampleNonVacuity.lean`, we supply concrete verifying instances ($K = \mathrm{diag}(-0.9, -1)$,
     $H_x = [I_2; -I_2]$, $\lambda_c = 141/200 < 1$, symbolic box dual multipliers, nonzero
     $x_0, w_k, r_k$, and step-0 projected LMS adaptation) proving every Section 6 assumption and
     closed-loop **Theorem 1** claim unconditionally under standard Lean axioms.

---

## Module Architecture & Section Correspondence

The formalization is organized inside `namespace Papers.arxiv_2211_16300` across eleven submodules
re-exported by the umbrella module `Papers/arxiv_2211_16300.lean`, building directly on canonical
`Mathlib` and `PaperLib` carriers (`Matrix.halfspacePolyhedron`, `Matrix.farkas_affine`,
`Matrix.IsSchurStable`, `Optimization.metricProj`, `Convex.IsPolytope`):

1. **`Papers/arxiv_2211_16300/Setup.lean`** — *Sections 1.1 & 2 (Equations (1)–(6))*:
   - Vector/matrix notation (`onesVec`, `matrixRow`, `vecInfNorm`).
   - Discrete-time uncertain linear systems (`UncertainLinearSystem`, `systemA`, `systemB`,
     `step`, `trajectory`, Equations (1)–(2)), polyhedral parameter and disturbance sets via
     `Matrix.halfspacePolyhedron` (Equations (3)–(4), (9)), mixed state-input polyhedral constraints
     (`StateInputConstraints`, Equation (6)), and tracking cost hierarchy (`IsValidCostWeights`
     with `Q.PosDef ∧ R.PosDef`, `trackingStageCost`, `trackingHorizonCost`,
     `worstCaseTrackingCost`, `optimalWorstCaseTrackingCost`, Equation (5)).
2. **`Papers/arxiv_2211_16300/Identification.lean`** — *Sections 3.1, 3.2, 3.3, 3.4, & 4.2*:
   - Regressor matrix `regressorD` and residual vectors `residualVec` / `literalResidualVec`
     (Equation (8)), non-falsified parameter sets $\Delta_k$ (`nonFalsifiedSet`,
     `nonFalsifiedPolyhedralSet`, `nonFalsifiedSet_eq_nonFalsifiedPolyhedralSet`, Equation (7)),
     set-membership sequence and row-wise LP updates (`IsSetMembershipSequence`,
     `IsRowwiseSetMembershipLPUpdate`, `exists_setMembershipSequence_rowwiseLP`, Equation (9)), and
     **Lemma 1** (`true_param_mem_setMembership`).
   - Projected LMS update (`lmsUnprojected`, `euclideanProj` via `Optimization.metricProj`,
     `lmsUpdate`, `lmsUpdate_mem`, `lmsUpdate_dist_le`, Equation (10)).
   - Control policy `tubeControlLaw` (Equation (11)), **Assumption 1**
     (`IsAsymptoticallyStabilizingGain` and equivalence `isAsymptoticallyStabilizingGain_iff_forall_isSchurStable`
     with `Matrix.IsSchurStable`), **Assumption 2** (`IsContractiveTubeMatrix`, Equation (26)),
     setpoint subspace (`SatisfiesSetpointSubspace`, `exists_setpointSubspace_of_rightInverse`,
     Equation (12)), and abstract tube predicates (`IsRobustStateTube`, `IsTerminalInvariantSet`,
     `IsPredictedStateTube`, Equations (13), (22)–(23), (32)).
3. **`Papers/arxiv_2211_16300/HomotheticTube.lean`** — *Sections 3.3.1, 3.4(a), & 4.2.1*:
   - Homothetic tube sets (`homotheticTubeSet`, `homotheticPolyhedralSet`, `IsHTBasePolytope`,
     Equations (14)–(15)), vertex mappings and support bounds (`htVertexState`, `htVertexInput`,
     `htVertexD`, `htVertexResidual`, `IsSupportBoundF`, `IsSupportBoundW`, Equation (16)), HT dual
     LP constraints (`SatisfiesHTRSTConstraints`, Equation (17)), **Proposition 1** (`ht_rst_sound`),
     and Farkas strong-duality necessity (`exists_ht_dual_of_vertex_ineq`,
     `ht_step_propagation_iff_exists_dual`).
   - HT terminal constraints (`SatisfiesHTTerminalConstraints`, Equation (24)) and **Proposition 3(a)**
     (`ht_terminal_sound`); HT predicted tube constraints (`SatisfiesHTPSTConstraints`,
     Equations (33)–(34)) and **Corollary 1.1** (`ht_pst_sound`).
4. **`Papers/arxiv_2211_16300/FlexibleTube.lean`** — *Sections 3.3.2, 3.4(b), & 4.2.2*:
   - Flexible tube sets (`flexibleTubeSet`, Equation (18)), extended parameter vector and closed-loop
     stack (`extParamVec`, `ftClosedLoopStack`), offline LP feasibility and optimality predicates
     (`IsFeasibleFTConstraintMultiplier`, `IsOptimalFTConstraintMultiplier`,
     `IsFeasibleFTPropagationMultiplier`, `IsOptimalFTPropagationMultiplier`, Equations (20)–(21)),
     FT RST constraints (`SatisfiesFTRSTConstraints`, Equation (19)), and **Proposition 2**
     (`ft_rst_sound`).
   - FT terminal constraints (`SatisfiesFTTerminalConstraints`, Equation (25)) and **Proposition 3(b)**
     (`ft_terminal_sound`); FT PST constraints (`SatisfiesFTPSTConstraints`, Equations (35)–(36)) and
     **Corollary 2.1** (`ft_pst_sound`, `ft_pst_sound_of_offline`); exact asymmetric coordinate
     hyperbox vertex map (`hyperboxMatrix`, `hyperboxVertices`,
     `hyperboxMatrix_halfspacePolyhedron_eq_convexHull`).
5. **`Papers/arxiv_2211_16300/PredictedIdentification.lean`** — *Sections 4.1 & 5 Remark 3*:
   - Nominal rollout (`SatisfiesPredictedMeasurements`, `predictedStateRollout`,
     `predictedInputRollout`, Equation (27)), predicted non-falsified sets (`predictedDeltaSet`,
     `predictedDeltaMatrix`, `predictedDeltaRHS`, `predictedDeltaSet_eq_halfspacePolyhedron`,
     Equation (28)), primal/dual EPPS LP formulation (`IsExactEPPSLPBound`, `SatisfiesEPPSDualStep`,
     `SatisfiesEPPSDualHorizon`, Equations (29)–(31)), Farkas strong duality necessity
     (`exists_satisfiesEPPSDualStep_of_isExactEPPSLPBound`, `isExactEPPSLPBound_iff_minimal_dual`),
     and Remark 3 cumulative dual relaxation (`cumulativePredictedDeltaSet`,
     `SatisfiesEPPSDualApproxStep`, Equations (44)–(45)).
6. **`Papers/arxiv_2211_16300/StageCost.lean`** — *Section 4.3 (Equations (37)–(39))*:
   - Convex continuous stage cost integrand (`mpcStageCostIntegrand`,
     `convexOn_mpcStageCostIntegrand`, `continuous_mpcStageCostIntegrand`), worst-case stage and
     terminal costs (`mpcStageCost`, `terminalScalingBeta`, `mpcTerminalCost`, Equation (37)),
     HT vertex-max stage cost equality (`htVertexStageCost`,
     `mpcStageCost_homotheticPolyhedralSet_eq_htVertexStageCost`, Equation (38)), and FT separated
     cost upper bound (`ftSeparatedStageCost`, `mpcStageCost_le_ftSeparatedStageCost`,
     Equation (39)).
7. **`Papers/arxiv_2211_16300/DualAdaptiveMPC.lean`** — *Sections 5.0.1 & 5.1 (HT Case)*:
   - HT decision variables (`HTOptVariables`, Equation (40)), total objective and feasibility/optimality
     predicates (`htTotalCost`, `htTotalCost_eq_mpcHorizonCost`, `IsFeasibleHTOptProblem`,
     `IsOptimalHTOptProblem`, Equation (41)), **Algorithm 1** control law (`htAppliedControl`,
     `htAppliedControl_mem_constraints_of_feasible`), shifted candidate (`shiftHTOptVariables`), and
     **Theorem 1 (HT)** (`ht_step_recursive_feasibility`,
     `ht_dual_adaptive_mpc_recursive_feasibility_and_safety`, `ht_dual_adaptive_mpc_of_rightInverse`,
     plus closed-loop controller solver formulations `ht_mpc_controller_recursive_feasibility_and_safety`
     and `ht_mpc_controller_of_rightInverse`, which cover optimal solvers via
     `IsOptimalHTOptProblem.to_isFeasible`).
8. **`Papers/arxiv_2211_16300/FlexibleDualMPC.lean`** — *Sections 5.0.2 & 5.1 (FT Exact Case)*:
   - FT decision variables (`FTOptVariables`, Equation (42)), objective, feasibility, and optimality
     predicates (`ftTotalCost`, `mpcHorizonCost_le_ftTotalCost`, `IsFeasibleFTOptProblem`,
     `IsOptimalFTOptProblem`, Equation (43)), **Algorithm 2** control law (`ftAppliedControl`),
     terminal tube shift (`ftTerminalRHSShift`, Equation (46)), single-step recursive feasibility,
     shared closed-loop trajectory and controller engines (`ft_closedLoop_general`,
     `ft_closedLoop_controller_general`), and **Theorem 1 (FT)**
     (`ft_dual_adaptive_mpc_recursive_feasibility_and_safety`, `ft_dual_adaptive_mpc_of_rightInverse`,
     `ft_mpc_controller_recursive_feasibility_and_safety`, and `ft_mpc_controller_of_rightInverse`,
     subsuming optimal solvers via `IsOptimalFTOptProblem.to_isFeasible`).
9. **`Papers/arxiv_2211_16300/FlexibleDualMPCApprox.lean`** — *Section 5 Remark 3 & Section 5.1 (FT Remark 3 Case)*:
   - Remark 3 relaxation predicate (`IsFeasibleFTOptProblemApprox`, Equations (44)–(45)),
     `FTApproxClosedLoopStep`, single-step recursive feasibility (`ft_approx_step_recursive_feasibility`),
     `ft_approx_dual_adaptive_mpc_recursive_feasibility_and_safety`,
     `ft_approx_dual_adaptive_mpc_of_rightInverse`, and closed-loop controller theorems
     (`ft_approx_mpc_controller_recursive_feasibility_and_safety`,
     `ft_approx_mpc_controller_of_rightInverse`).
10. **`Papers/arxiv_2211_16300/ExampleSystem.lean`** — *Section 6 System, Multipliers & Counterexample*:
    - Concrete 2D system (`exampleSystem`, Equation (47)), `exampleTheta0`, `exampleW`,
      `exampleConstraints`, valid cost weights (`isValidCostWeights_exampleQR`), compactness and
      boundedness theorems, verification of Assumptions 1–2 (`isContractiveTubeMatrix_exampleSystem`,
      `isAsymptoticallyStabilizingGain_exampleSystem`, `isSchurStable_exampleSystem_closedLoopA`),
      right-inverse of $B(\theta)$ (`exampleBRight`, `exists_setpointSubspace_exampleSystem`),
      symbolic multipliers and asymmetric box vertex reconstruction (`exampleVertexMap`), and the
      compiling Equation (8) counterexample `example_eq8_literalResidualVec_counterexample`.
11. **`Papers/arxiv_2211_16300/ExampleNonVacuity.lean`** — *Section 6 Unconditional Non-Vacuity Suite*:
    - Concrete nonzero initial state `exampleX0`, nonzero non-constant disturbances `exampleWSeq`,
      nonzero reference `exampleRefSeq`, step-0 `lmsUpdate` (`Optimization.metricProj`) + Lemma 1
      (`example_lmsUpdate_step0`), concrete feasible candidates (`exampleHTInitCand`,
      `exampleFTInitCand`), and joint unconditional closed-loop **Theorem 1** witnesses for HT, FT,
      and Remark 3 FT-approx (`example_dual_adaptive_mpc_joint_nonvacuity`).

---

## Fidelity Verification Table

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Section 1.1 (`main_ESM.tex:101-104`), notation $\mathbf{1}$, $[M]_i$, $\|v\|_\infty$ | `Papers.arxiv_2211_16300.onesVec`, `matrixRow`, `vecInfNorm` | Source defines all-ones vector $\mathbf{1}$, row $[M]_i$, and $\ell_\infty$ norm $\|v\|_\infty$; Lean takes exact finite dimensions and matrix/vector binders `(d : ℕ)`, `(M : Matrix (Fin r) (Fin c) ℝ) (i : Fin r)`, `(v : Fin d → ℝ)` | Exact real vector, row slice, and operator/supremum $\ell_\infty$ norm `‖v‖` with `@[simp]` and triangle/homogeneity lemmas | `onesVec`, `matrixRow`, `vecInfNorm` | Canonical `Fin d → ℝ` normed space (`‖v‖`) with exact finite-dimension binders | `FAITHFUL` |
| Equations (1)–(6) (`main_ESM.tex:106-133`, `eq:Dynamics`, `eq:Parameterization`, `eq:ParameterBounds`, `eq:DisturbanceBounds`, `eq:Cost_to_min`, `eq:Constraints`) | `UncertainLinearSystem`, `systemA`, `systemB`, `step`, `trajectory`, `Matrix.halfspacePolyhedron`, `StateInputConstraints`, `IsValidCostWeights`, `trackingStageCost`, `worstCaseTrackingCost`, `optimalWorstCaseTrackingCost` | Source specifies $x_{t+1} = A(\theta)x_t + B(\theta)u_t + w_t$ with affine $(A(\theta), B(\theta))$, polyhedral $\Theta, \mathbb{W}$, $Q, R \succ 0$ tracking cost (5), and $\mathbb{Z} = \{(x,u) \mid F x + G u \le \mathbf{1}\}$; Lean takes exact dimension and matrix parameters (`Q.PosDef ∧ R.PosDef`) | Exact affine dynamics, canonical `Matrix.halfspacePolyhedron` sets, worst-case supremum/infimum tracking cost bounds (`bddAbove_worstCaseTrackingCost`), and closed/convex/compactness characterizations | `UncertainLinearSystem`, `StateInputConstraints`, `IsValidCostWeights`, `Matrix.halfspacePolyhedron` | Reuses canonical `PaperLib` `Matrix.halfspacePolyhedron` for polyhedral sets; instantiates `Q.PosDef ∧ R.PosDef` on `exampleSystem` | `FAITHFUL` |
| Equations (7)–(8) (`main_ESM.tex:140-155`, `eq:SetInclusion`) | `UncertainLinearSystem.regressorD`, `residualVec`, `literalResidualVec`, `nonFalsifiedSet`, `nonFalsifiedPolyhedralSet`, `nonFalsifiedSet_eq_nonFalsifiedPolyhedralSet` | Source defines $\Delta_k$ and $D_i = D(x_i, u_i)$, printing $d_{i+1} := A_0 x_k + B_0 u_k - x_{i+1}$ in Eq. (8); Lean formalizes index-$i$ `residualVec` and literal index-$k$ `literalResidualVec` | Exact set equality $\Delta_k = \{\theta \mid -H_w D_i\theta \le h_w + H_w d_{i+1}\}$ and standard-Lean-axioms disproof `example_eq8_literalResidualVec_counterexample` | `regressorD`, `residualVec`, `nonFalsifiedSet`, `nonFalsifiedPolyhedralSet` | Case-1 repair + compiling counterexample at $k=2, \tau=2$ on `exampleSystem`; logged in Formalization Notes | `FAITHFUL (minor Eq. (8) typo repaired)` |
| Equation (9) & Lemma 1 (`main_ESM.tex:157-166`, `eq:Theta_k`) | `IsSetMembershipSequence`, `IsRowwiseSetMembershipLPUpdate`, `exists_setMembershipSequence_rowwiseLP`, `true_param_mem_setMembership` | Source Lemma 1 assumes row-wise LP updates Eqs. (7)–(9), $\theta^* \in \Theta_0 = \Theta$, $x_{t+1} = \mathrm{step}(\theta^*, x_t, u_t, w_t)$ with $w_t \in \mathbb{W}$; Lean takes exact `IsSetMembershipSequence`, `hdyn`, `hw_mem`, and `hθ₀` binders | Proves existence of row-wise LP update sequences and $\theta^* \in \Theta_k$ for all $k \ge 0$ (`true_param_mem_setMembership`) | `IsSetMembershipSequence`, `IsRowwiseSetMembershipLPUpdate`, `nonFalsifiedSet` | Constructs dynamic row-wise LP update sequences in closed loop and instantiates step 0 explicitly (`example_lmsUpdate_step0`) | `FAITHFUL` |
| Equation (10) (`main_ESM.tex:168-177`, `eq:LMS`) | `euclideanProj`, `lmsUnprojected`, `lmsUpdate`, `lmsUpdate_mem`, `lmsUpdate_dist_le` | Source defines $\tilde{\theta}_{k+1} = \bar{\theta}_k + \mu D(x_k, u_k)^\top (x_{k+1} - A(\bar{\theta}_k)x_k - B(\bar{\theta}_k)u_k)$ and Euclidean projection $\bar{\theta}_{k+1} = \Pi_{\Theta_k}(\tilde{\theta}_{k+1})$; Lean binds canonical `Optimization.metricProj` via `EuclideanSpace ℝ (Fin p)` | Proves $\bar{\theta}_{k+1} \in \Theta_k$ (`lmsUpdate_mem`, `lmsUpdate_mem_halfspacePolyhedron`) and optimality $\|\tilde{\theta}_{k+1} - \bar{\theta}_{k+1}\|_2 \le \|\tilde{\theta}_{k+1} - \theta\|_2$ (`lmsUpdate_dist_le`) | `euclideanProj`, `Optimization.metricProj`, `lmsUnprojected`, `lmsUpdate` | Canonical Euclidean metric projection via `Optimization.metricProj`; evaluated explicitly on step 0 (`example_lmsUpdate_step0`) | `FAITHFUL` |
| Section 3.2 Eq. (11), Assumption 1 & Eq. (12) (`main_ESM.tex:180-210`, `eq:InputParameterization`, `As:Feedback`, `eq:SetpointSubspace`) | `tubeControlLaw`, `UncertainLinearSystem.closedLoopA`, `IsAsymptoticallyStabilizingGain`, `isAsymptoticallyStabilizingGain_iff_forall_isSchurStable`, `SatisfiesSetpointSubspace`, `exists_setpointSubspace_of_rightInverse` | Source defines $u_{l|k}(x) = K(x - r_{k+l}) + v_{l|k}$, Assumption 1 ($A_{\mathrm{cl}}(\theta)^t x \to 0$), and Eq. (12); Lean takes exact system, gain, and set binders | Proves Assumption 1 $\iff \forall \theta \in \Theta,\ (A_{\mathrm{cl}}(\theta)).\mathrm{IsSchurStable}$ and setpoint feasibility under right-invertible $B(\bar{\theta}_k)$ | `tubeControlLaw`, `closedLoopA`, `Matrix.IsSchurStable`, `SatisfiesSetpointSubspace` | Reuses `PaperLib.Optimization.Control.DiscreteLyapunov.Basic` (`Matrix.IsSchurStable`); verified on `exampleSystem` | `FAITHFUL` |
| Equations (13)–(17) & Proposition 1 (`main_ESM.tex:212-250`, `eq:SetDynamics`, `eq:HT_Parameterization`, `eq:x_jlk`, `Pr:HT_RST`, `eq:HT_RST`) | `IsRobustStateTube`, `homotheticTubeSet`, `homotheticPolyhedralSet`, `IsHTBasePolytope`, `htVertexState`, `htVertexInput`, `htVertexD`, `htVertexResidual`, `IsSupportBoundF`, `IsSupportBoundW`, `SatisfiesHTRSTConstraints`, `ht_rst_sound`, `ht_step_propagation_iff_exists_dual` | Source assumes $\mathbb{X}_0 = \{x \mid H_x x \le \mathbf{1}\} = \mathrm{conv}\{x^j\}$, support bounds $\bar{f}, \bar{w}$ (Eq. (16)), and LP constraints (17a)–(17d); Lean takes exact `hbase`, `hf_bar`, `hw_bar`, `hRST` binders | Proves Proposition 1 (`ht_rst_sound`) and Farkas strong duality necessity (`exists_ht_dual_of_vertex_ineq`, `ht_step_propagation_iff_exists_dual`) via `Matrix.farkas_affine` | `IsHTBasePolytope`, `SatisfiesHTRSTConstraints`, `IsRobustStateTube`, `Matrix.farkas_affine` | Proves both sufficiency and Farkas necessity; `0 ∈ X₀` ensures exact scaling equivalence for $\alpha \ge 0$ (`IsHTBasePolytope.homotheticPolyhedralSet_eq_convexHull`) | `FAITHFUL` |
| Equations (18)–(21), Assumption 2 & Proposition 2 (`main_ESM.tex:253-287, 332-337`, `eq:FT_Parameterization`, `Pr:FT_RST`, `eq:FT_RST`, `eq:Flexible_Constraints_Lambda`, `eq:Flexible_Propagation_Lambda`, `As:Hx`) | `flexibleTubeSet`, `extParamVec`, `ftClosedLoopStack`, `IsContractiveTubeMatrix`, `IsFeasibleFTConstraintMultiplier`, `IsOptimalFTConstraintMultiplier`, `IsFeasibleFTPropagationMultiplier`, `IsOptimalFTPropagationMultiplier`, `SatisfiesFTRSTConstraints`, `ft_rst_sound`, `hyperboxMatrix`, `hyperboxVertices` | Source defines $\mathbb{X}_{l|k}^F$, offline LP multipliers $\Lambda_1^F, \Lambda_2^{F,i}$ (Eqs. (20)–(21)), Assumption 2 (Eq. (26)), and Eq. (19); Lean takes exact multiplier and step constraint binders | Proves Proposition 2 (`ft_rst_sound`), offline multiplier convexity transport (`of_subset_convexHull`), and hyperbox convex-hull vertex reconstruction (`hyperboxMatrix_halfspacePolyhedron_eq_convexHull`) | `flexibleTubeSet`, `ftClosedLoopStack`, `SatisfiesFTRSTConstraints`, `hyperboxMatrix`, `hyperboxVertices` | Includes LP optimality predicates (Equations (20)–(21)) and asymmetric hyperbox vertex reconstruction | `FAITHFUL` |
| Equations (22)–(25) & Proposition 3 (`main_ESM.tex:297-330`, `eq:TerminalControlLaw`, `eq:TerminalCondition`, `Prop:TerminalConditions`, `eq:HT_TermCond`, `eq:FT_TermCond`) | `IsTerminalInvariantSet`, `SatisfiesHTTerminalConstraints`, `ht_terminal_sound`, `SatisfiesFTTerminalConstraints`, `ft_terminal_sound` | Source defines terminal feedback Eq. (22), invariance Eq. (23), and HT/FT constraints Eqs. (24)–(25); Lean takes exact `hTerm` and offline assumption binders | Proves Proposition 3(a) (`ht_terminal_sound`) and Proposition 3(b) (`ft_terminal_sound`) | `IsTerminalInvariantSet`, `SatisfiesHTTerminalConstraints`, `SatisfiesFTTerminalConstraints` | Instantiated on `exampleSystem` (`satisfiesHTTerminalConstraints_exampleSystem`, `satisfiesFTTerminalConstraints_exampleSystem`) | `FAITHFUL` |
| Equations (27)–(31) & Remark 2 (`main_ESM.tex:346-386`, `eq:xhat`, `eq:Delta_hat`, `eq:Theta_hat`, `eq:EPPS_RHS`, `eq:EPPS_RHS_Dual`) | `SatisfiesPredictedMeasurements`, `predictedStateRollout`, `predictedInputRollout`, `predictedDeltaSet`, `predictedDeltaSet_eq_halfspacePolyhedron`, `IsExactEPPSLPBound`, `SatisfiesEPPSDualStep`, `exists_satisfiesEPPSDualStep_of_isExactEPPSLPBound`, `isExactEPPSLPBound_iff_minimal_dual`, `SatisfiesEPPSDualHorizon` | Source defines nominal rollout Eq. (27), predicted non-falsified sets Eq. (28), exact LP Eqs. (29)–(30), and dual LP Eq. (31); Lean takes exact matrix/vector and nonempty-locus binders | Proves polyhedral $\hat{\Delta}_{l|k}$, $\bar{\theta}_k \in \hat{\Delta}_{l|k}$, primal containment, Farkas strong duality necessity (`exists_satisfiesEPPSDualStep_of_isExactEPPSLPBound`), minimal dual equivalence, and horizon containment | `SatisfiesPredictedMeasurements`, `predictedDeltaSet`, `IsExactEPPSLPBound`, `SatisfiesEPPSDualStep`, `Matrix.farkas_affine` | Proves Farkas strong duality necessity for EPPS via canonical `Matrix.farkas_affine` | `FAITHFUL` |
| Equations (32)–(36) & Corollaries 1.1, 2.1 (`main_ESM.tex:390-434`, `eq:PST_dynamics`, `eq:HT_PST_*`, `eq:FT_PST_*`) | `IsPredictedStateTube`, `SatisfiesHTPSTConstraints`, `ht_pst_sound`, `SatisfiesFTPSTConstraints`, `ft_pst_sound`, `ft_pst_sound_of_offline` | Source defines predicted tubes conditioned on $\hat{\Theta}_{l|k}$ in HT (Eqs. (33)–(34)) and FT (Eqs. (35)–(36)); Lean takes exact constraints and vertex reconstruction binders | Proves Corollary 1.1 (`ht_pst_sound`) and Corollary 2.1 (`ft_pst_sound`, `ft_pst_sound_of_offline`) | `IsPredictedStateTube`, `SatisfiesHTPSTConstraints`, `SatisfiesFTPSTConstraints` | General $N_p \le N$ without simplifying $N_p = N$ | `FAITHFUL` |
| Equations (37)–(39) (`main_ESM.tex:436-466`, `eq:CostFunction*`) | `mpcStageCostIntegrand`, `convexOn_mpcStageCostIntegrand`, `continuous_mpcStageCostIntegrand`, `mpcStageCost`, `terminalScalingBeta`, `mpcTerminalCost`, `htVertexStageCost`, `mpcStageCost_homotheticPolyhedralSet_eq_htVertexStageCost`, `ftSeparatedStageCost`, `mpcStageCost_le_ftSeparatedStageCost` | Source defines $J_{\mathcal{S}}, J_{\mathcal{T}}$ with $\beta(j)$ (Eq. (37)), HT vertex cost $J_{\mathcal{S}}^H$ (Eq. (38)), and FT separated cost $J_{\mathcal{S}}^F$ (Eq. (39)); Lean takes exact `Q, R, K` and polytope/boundedness binders | Proves convexity/continuity of integrand, exact HT vertex equality (Eq. (38)), and FT separated upper bound (Eq. (39)) | `mpcStageCost`, `mpcTerminalCost`, `htVertexStageCost`, `ftSeparatedStageCost` | Exact geometric-series totalization of $\beta(j)$ (`terminalScalingBeta_eq_geom_sum`) | `FAITHFUL` |
| Equations (40)–(46), Remark 3, Algorithms 1–2 & Theorem 1 (`main_ESM.tex:468-578`, `eq:HT_OptProb`, `Alg:HT_DAMPC`, `eq:FT_OptProb`, `Alg:FT_DAMPC`, `eq:EPPS_RHS_Dual_apx`, `eq:Delta_tilde`) | `HTOptVariables`, `IsFeasibleHTOptProblem`, `IsOptimalHTOptProblem`, `htAppliedControl`, `ht_dual_adaptive_mpc_recursive_feasibility_and_safety`, `ht_mpc_controller_recursive_feasibility_and_safety`, `FTOptVariables`, `IsFeasibleFTOptProblem`, `IsOptimalFTOptProblem`, `IsFeasibleFTOptProblemApprox`, `ftAppliedControl`, `ftTerminalRHSShift`, `ft_dual_adaptive_mpc_recursive_feasibility_and_safety`, `ft_mpc_controller_recursive_feasibility_and_safety`, `ft_approx_dual_adaptive_mpc_recursive_feasibility_and_safety`, `ft_approx_mpc_controller_recursive_feasibility_and_safety` | Source Theorem 1 assumes Assumptions 1–2, initial feasibility of (41), (43), or Remark 3 (44)–(45) at $k = 0$, $\theta^*, \bar{\theta}_0 \in \Theta_0$, pre-initial dynamics, setpoint subspace Eq. (12) (or right-inverse), disturbances $w_k \in \mathbb{W}$, and any feasible causal closed-loop MPC controller re-solving (41)/(43) at each step $k$ (subsuming optimal solvers via `IsOptimal*.to_isFeasible`); Lean constructs closed-loop trajectories dynamically without any assumed `h_theta_seq` or `theta_bar_seq` | Proves both trajectory existence and universal closed-loop recursive feasibility & safety for arbitrary causal feasible MPC controllers (`ht_mpc_controller_*`, `ft_mpc_controller_*`, `ft_approx_mpc_controller_*`), **Lemma 1** ($\theta^* \in \Theta_k$), row-wise LP updates, projected LMS updates (`Optimization.metricProj`), Assumptions 1–2 preservation, and $(x_k, u_k) \in \mathbb{Z}$ for all $k \ge 0$ | `HTOptVariables`, `FTOptVariables`, `IsOptimalHTOptProblem`, `IsOptimalFTOptProblem`, `causalHistory`, `smRowwiseLPUpdate`, `lmsUpdate`, `FTApproxClosedLoopStep` | Fully dynamic closed-loop state construction from $k = 0$ for arbitrary online MPC controllers as well as right-inverse corollaries across HT, FT, and FT-approx | `FAITHFUL` |
| Section 6 Numerical Example (`main_ESM.tex:582-621`, Eq. (47), `eq:ExampleSystem`) | `exampleSystem`, `exampleTheta0`, `exampleW`, `exampleConstraints`, `isValidCostWeights_exampleQR`, `isAsymptoticallyStabilizingGain_exampleSystem`, `isContractiveTubeMatrix_exampleSystem`, `exists_setpointSubspace_exampleSystem`, `exampleVertexMap`, `example_lmsUpdate_step0`, `example_dual_adaptive_mpc_joint_nonvacuity` | Source defines the 2D system Eq. (47) ($n=m=p=2$), $\Theta = [-1.2, 1.2]^2$, $\mathbb{W} = [-0.1, 0.1]^2$, $\|x\|_\infty \le 3$, $\|u\|_\infty \le 2$, $Q = 4 I_2, R = I_2$, $\bar{\theta}_0 = [0.1, 0.1]^\top$, $\theta^* = [-1.16, 0.96]^\top$, $N = 8, N_p = 5, \tau = 1$; Lean supplies stabilizing $K = \mathrm{diag}(-0.9, -1)$, $H_x = [I_2; -I_2]$, and nonzero trajectories | Proves Assumptions 1–2 ($\lambda_c = 141/200$), uniform right-inverse of $B(\theta)$, symbolic multipliers, nontrivial step-0 `lmsUpdate` + Lemma 1, initial feasibility of (41), (43), (44)–(45), and joint unconditional closed-loop Theorem 1 non-vacuity across HT, FT, and FT-approx | `exampleSystem`, `exampleX0`, `exampleWSeq`, `exampleRefSeq`, `exampleHTInitCand`, `exampleFTInitCand`, `exampleVertexMap` | Exact Section 6 dimensions/parameters ($n=m=p=2$), asymmetric box vertex reconstruction, nonzero $x_0, w_k, r_k$, nontrivial `lmsUpdate`, standard Lean axioms only | `FAITHFUL` |

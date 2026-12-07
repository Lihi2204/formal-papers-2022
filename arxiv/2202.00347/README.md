# Finite-time enclosing control for multiple moving targets: a continuous estimator approach (`arXiv:2202.00347`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Liang Zhang, *"Finite-time enclosing control for multiple moving targets:
a continuous estimator approach"* (`arXiv:2202.00347v1`), developed from the compiled LaTeX source
`contineous_main.tex`.

## Source & Attribution

- **Title**: *Finite-time enclosing control for multiple moving targets: a continuous estimator approach*
- **Author(s)**: Liang Zhang
- **Copyright**: Copyright © 2022 Liang Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.00347 (`arXiv:2202.00347v1`); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

Every compiled mathematical definition, preliminary lemma, continuous estimator result, controller
design, real-error bound, Problem 1 solution, and Section VI benchmark specification in
`contineous_main.tex` is formalized under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) using sharp repaired hypotheses where the literal preprint text has omissions or
algebraic slips:

- **Repaired statements and explicit counterexamples**: Seven statement or proof discrepancies in
  `contineous_main.tex` are logged in [Formalization Notes](#formalization-notes), proved via
  explicit counterexamples on genuine carriers (`gamma_nonpos_sublevel_impossible`,
  `theorem3_nonzero_phi_sum_counterexample`, `theorem3_optimistic_threshold_counterexample`,
  `paper_remark2_second_criterion_counterexample`, `eq16_eq20_heterogeneous_radii_counterexample`,
  `angleConsensus_nonzero_equilibrium_counterexample`, `paperAngleLyapunov_deriv_pos_counterexample`,
  `theorem4_reversed_order_counterexample`, `theorem4_overtaking_counterexample`,
  `theorem5_arctan_bound_counterexample`, `theorem5_wrap_counterexample`), and accompanied by
  repaired theorems (`angleConsensus_globalAsymptoticStable`, `enclosingController_finiteTime_postT2`,
  `enclosingController_finiteTime_equal_init_radii`, `enclosingController_finiteTime_hetero_margin`,
  `realErrors_finiteTime_bounded_sharp`, `realErrors_finiteTime_bounded`,
  `problem1_finiteTime_enclosing`, `problem1_finiteTime_enclosing_tunable`).
- **Non-vacuous coupled witnesses**: Three explicit constructive witnesses verify joint
  satisfiability of all assumptions on moving/non-degenerate trajectories:
  `continuousEstimator_nonvacuous_witness`, `enclosingController_nonvacuous_witness`, and the
  full moving-leader Problem 1 witness `problem1_full_coupled_nonvacuous_witness`.
- **Simulation figures**: Section VI numerical simulation plots (Fig. 4 and Fig. 5) illustrate a
  numerical integration experiment and are outside the deductive theorem scope, whereas the Fig. 3
  graph topology (`benchmarkGraph`, `benchmarkObs`), initial conditions (`benchmarkFollowerInitPos`,
  `benchmarkLeaderTraj`), controller parameters (`benchmarkKe`–`benchmarkQ3`), and the unnumbered
  Section VI accuracy bounds (`benchmark_eq25_paper_epsilon_interval`,
  `benchmark_eq25_arcsin_lt_bound`) are all formalized in
  [`Papers/arxiv_2202_00347/Simulation.lean`](Papers/arxiv_2202_00347/Simulation.lean).

---

## Module Map

| File | Mathematical scope |
| :--- | :--- |
| [`PaperLib/Analysis/ODE/HomogeneousStability.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/ODE/HomogeneousStability.lean) | Paper-independent odd-rational `ODE.signedPow` identity, symmetric graph-Laplacian sums & connected walk bounds, standard-dilation homogeneity, finite-time Lyapunov decay, and Bhat–Bernstein stability |
| [`Papers/arxiv_2202_00347.lean`](Papers/arxiv_2202_00347/) | Public umbrella module importing all nine paper modules |
| [`Papers/arxiv_2202_00347/SystemModel.lean`](Papers/arxiv_2202_00347/SystemModel.lean) | Section III multi-agent system dynamics, Assumptions 1–3, LAP, planar polar coordinates, admissible spacing patterns, and Section VI benchmark data |
| [`Papers/arxiv_2202_00347/Preliminaries.lean`](Papers/arxiv_2202_00347/Preliminaries.lean) | Section II Theorems 1–2, Definitions 1–2, Lemma 1, and Lemma 2 (scalar and planar `Vec2` variants) |
| [`Papers/arxiv_2202_00347/Estimator.lean`](Papers/arxiv_2202_00347/Estimator.lean) | Section IV continuous estimator (eqs. (7)–(8)), conservation law, Theorem 3 (`estimatorSublevelBound`, `estimatorAccuracyBound`), parameter tuning, explicit counterexamples, and non-vacuity witness |
| [`Papers/arxiv_2202_00347/AngleConsensus.lean`](Papers/arxiv_2202_00347/AngleConsensus.lean) | Section V.A cycle Laplacian, invariant hyperplane `weightedZeroHyperplane`, literal Lemma 3 counterexamples, repaired Lemma 3 (`weightedAngleLyapunov`), and Lemma 4 |
| [`Papers/arxiv_2202_00347/ControllerModel.lean`](Papers/arxiv_2202_00347/ControllerModel.lean) | Section V.A estimated polar coordinates, enclosing control law (eqs. (20)–(21)), smooth angle lifting, exact closed-loop polar derivatives, and eq. (19)/(22) counterexample |
| [`Papers/arxiv_2202_00347/Controller.lean`](Papers/arxiv_2202_00347/Controller.lean) | Section V.A radial finite-time convergence, cyclic CCW ordering, and repaired Theorem 4 stability variants |
| [`Papers/arxiv_2202_00347/ControllerWitnesses.lean`](Papers/arxiv_2202_00347/ControllerWitnesses.lean) | Section V.A literal Theorem 4 counterexamples (`theorem4_reversed_order_counterexample`, `theorem4_overtaking_counterexample`) and coupled non-vacuity witness |
| [`Papers/arxiv_2202_00347/BoundedError.lean`](Papers/arxiv_2202_00347/BoundedError.lean) | Section V.B real tracking errors (eq. (26)), `arcsin` vs. `arctan` and wrap-around counterexamples, repaired Theorem 5, and Problem 1 theorems |
| [`Papers/arxiv_2202_00347/Simulation.lean`](Papers/arxiv_2202_00347/Simulation.lean) | Section VI Fig. 3 network, Tables I–II initial positions & gains, Section VI numeric accuracy bounds, and end-to-end moving-leader Problem 1 witness |
| [Formalization Notes](#formalization-notes) | Statement discrepancies, counterexamples, and repaired hypotheses |

---

## Source-to-Lean Correspondence

| Compiled source item (`contineous_main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Section II, Theorem 1 | `prelim_lyapunov_finiteTime_decay`, `prelim_finiteTime_lyapunov_neighborhood`, `gamma_nonpos_sublevel_impossible` (`Preliminaries.lean`), `ODE.finiteTime_lyapunov_decay` (`HomogeneousStability.lean`) |
| Section II, Definitions 1–2 (eq. (1)) | `standardDilation`, `IsStdHomogeneousFun`, `IsStdHomogeneousVectorField`, `isStdHomogeneousVectorField_fin_iff` (`Preliminaries.lean`), `ODE.IsHomogeneousFun`, `ODE.IsHomogeneousVectorField` (`HomogeneousStability.lean`) |
| Section II, Theorem 2 | `homog_finiteTimeStable_of_asymptotic_neg`, `homog_neg_of_finiteTimeStable_of_nonzero_traj`, `homog_finiteTimeStable_iff_of_semiflow` (`Preliminaries.lean`), `ODE.exists_finiteTime_zero_of_isHomogeneousVectorField_neg`, `ODE.not_exists_finiteTime_zero_of_isHomogeneousVectorField_nonneg` (`HomogeneousStability.lean`) |
| Section II, Lemma 1 | `summationFraction_lower`, `summationFraction_upper`, `summationFraction` (`Preliminaries.lean`) |
| Section II, Lemma 2 | `vecSignedPow`, `sum_sum_signedPow_mul`, `sum_sum_signedPow_self`, `sum_sum_signedPow_eq_zero`, `sum_sum_vecSignedPow_inner`, `sum_sum_vecSignedPow_eq_zero` (`Preliminaries.lean`), `Finset.sum_symm_*` (`HomogeneousStability.lean`) |
| Section III, eqs. (2)–(3) | `IsLeaderTrajectory`, `IsFollowerTrajectory` (`SystemModel.lean`) |
| Section III, Assumptions 1–3 | `UndirectedConnectedTopology`, `LeastObservation`, `BoundedLeaderVelocity` (`SystemModel.lean`) |
| Section III, eqs. (4)–(6), Fig. 1 | `leaderAveragePos`, `relPos`, `planarAngle`, `cyclicNext`, `angleWrapOffset`, `includedAngle`, `sum_includedAngle_eq_two_pi_of_strictMono`, `SpacingPattern`, `IsAdmissiblePattern` (`SystemModel.lean`) |
| Section III, Problem 1 | `problem1_finiteTime_enclosing`, `problem1_finiteTime_enclosing_tunable` (`BoundedError.lean`), `problem1_full_coupled_nonvacuous_witness` (`Simulation.lean`) |
| Section IV, eqs. (7)–(8) | `observedTargetPart`, `discontinuousEstimatorRhs`, `estimatorPhiRhs`, `IsContinuousEstimatorTraj`, `estimatorStateDeriv` (`Estimator.lean`) |
| Section IV, Theorem 3 (eqs. (9)–(13)) & tuning | `estimatorLyapunov`, `estimatorSublevelBound`, `estimatorAccuracyBound`, `estimatorLyapunov_finiteTime_sublevel`, `continuousEstimator_bounded_of_general_init`, `continuousEstimator_finiteTime_bound`, `continuousEstimator_finiteTime_convergent`, `continuousEstimator_tunable_accuracy`, `paperOptimisticThreshold`, `paper_tuning_alpha_log_criterion`, `theorem3_nonzero_phi_sum_counterexample`, `theorem3_optimistic_threshold_counterexample`, `paper_remark2_second_criterion_counterexample`, `continuousEstimator_nonvacuous_witness` (`Estimator.lean`) |
| Section V.A, eqs. (14)–(22) | `estRelPos`, `estRadius`, `estRelAngle`, `estIncludedAngle`, `estRadiusErr`, `estAngleErr`, `unitRadial`, `unitTangential`, `enclosingRadialCtrl`, `enclosingAngularCtrl`, `enclosingCtrl`, `IsEnclosingClosedLoop`, `isEnclosingClosedLoop_of_estimator`, `IsAngleLiftOn`, `hasDerivAt_estRadius`, `hasDerivAt_estRadiusErr`, `hasDerivAt_angleLift_of_closedLoop`, `exactAngleErrDeriv`, `hasDerivAt_estAngleErr`, `eq16_eq20_heterogeneous_radii_counterexample` (`ControllerModel.lean`) |
| Section V.A, Lemma 3 (eq. (23)) | `cycleLaplacianVec`, `angleConsensusField`, `weightedZeroHyperplane`, `angleConsensusSubField`, `paperAngleLyapunov`, `paperAngleLyapunov_deriv_pos_counterexample`, `angleConsensus_nonzero_equilibrium_counterexample`, `weightedAngleLyapunov`, `angleConsensus_globalAsymptoticStable`, `angleConsensusSub_globalAsymptoticStable_of_one_lt` (`AngleConsensus.lean`) |
| Section V.A, Lemma 4 | `angleConsensus_homogeneous`, `angleConsensus_finiteTimeStable_of_one_lt`, `angleConsensus_finiteTimeStable` (`AngleConsensus.lean`) |
| Section V.A, Theorem 4 (eqs. (24)–(25)) | `estRadiusLyapunov`, `estRadiusErr_finiteTime_zero`, `IsStrictCyclicCCWOrder`, `enclosingController_finiteTime_postT2`, `enclosingController_finiteTime_postT2_of_odd`, `enclosingController_finiteTime_equal_init_radii`, `enclosingController_finiteTime_hetero_margin` (`Controller.lean`), `theorem4_reversed_order_counterexample`, `theorem4_overtaking_counterexample`, `enclosingController_nonvacuous_witness` (`ControllerWitnesses.lean`) |
| Section V.B, eq. (26) | `realRadius`, `realRelAngle`, `realIncludedAngle`, `realRadiusErr`, `realAngleErr` (`BoundedError.lean`) |
| Section V.B, Theorem 5 (eqs. (27)–(29)) & Fig. 2 | `abs_realRadiusErr_le_of_estRadius_eq`, `abs_arg_one_add_le_arcsin`, `realIncludedAngle_perturbation_bound`, `theorem5_arctan_bound_counterexample`, `theorem5_wrap_counterexample`, `realErrors_finiteTime_bounded_sharp`, `realErrors_finiteTime_bounded_sharp_equal_init_radii`, `realErrors_finiteTime_bounded_sharp_hetero_margin`, `realErrors_finiteTime_bounded`, `continuousEstimator_tunable_enclosing_bounds` (`BoundedError.lean`) |
| Section VI, Fig. 3, Tables I–II, unnumbered accuracy display | `benchmarkPattern`, `benchmarkLeaderVel`, `benchmarkLeaderInitPos`, `benchmark_jointly_admissible` (`SystemModel.lean`), `benchmarkGraph`, `benchmarkGraph_connected`, `benchmarkObs`, `benchmarkObs_leastObservation`, `benchmarkFollowerInitPos`, `benchmarkFollowerInitPos_ccw`, `benchmarkLeaderTraj`, `benchmarkLeaderTraj_isLeaderTrajectory`, `benchmarkKe`–`benchmarkQ3`, `benchmark_eq25_paper_epsilon_interval`, `benchmark_eq25_arcsin_lt_bound`, `problem1_full_coupled_nonvacuous_witness` (`Simulation.lean`) |

---

## Building and Verification

```bash
lake build PaperLib.Analysis.ODE.HomogeneousStability
lake exe runLinter --no-build PaperLib.Analysis.ODE.HomogeneousStability
lake exe module-system Papers.arxiv_2202_00347 PaperLib.Analysis.ODE.HomogeneousStability
lake exe axioms --module Papers.arxiv_2202_00347
lake exe axioms --module PaperLib.Analysis.ODE.HomogeneousStability
```

## Formalization Notes

This section records statement discrepancies, sign/constant omissions, and missing hypotheses
identified while formalizing Liang Zhang, *"Finite-time enclosing control for multiple moving
targets: a continuous estimator approach"* (`arXiv:2202.00347v1`,
`contineous_main.tex`).
All items below are repairable discrepancies: for each structural failure of a literal statement
in the preprint, the formalization includes both an explicit counterexample theorem on genuine
canonical carriers under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and a
repaired theorem proving the intended result.

---

### 1. Theorem 1: Missing positivity `0 < γ` in the strict sublevel remark

- **Source location**: Section II, Theorem 1.
- **Discrepancy**: The sublevel hitting-time statement assumes only $\gamma < V(\mathbf{0})$
  (writing $V(\mathbf{x}_0)$ and $V^{1-\alpha}(\mathbf{0})$ interchangeably for the initial
  value) without requiring $0 < \gamma$. Whenever $V$ is nonnegative and $\gamma \le 0$, the
  condition $V(t) < \gamma$ can never hold and $\gamma^{1-\alpha}$ is not well-motivated on
  negative reals.
- **Formalization & repair**:
  - `Papers.arxiv_2202_00347.gamma_nonpos_sublevel_impossible`
    ([`Preliminaries.lean`](Papers/arxiv_2202_00347/Preliminaries.lean)) proves $\neg (V(t) < \gamma)$ for any
    $V \ge 0$ and $\gamma \le 0$.
  - `Papers.arxiv_2202_00347.prelim_lyapunov_finiteTime_decay` and
    `Papers.arxiv_2202_00347.prelim_finiteTime_lyapunov_neighborhood`
    ([`Preliminaries.lean`](Papers/arxiv_2202_00347/Preliminaries.lean), backed by `ODE.finiteTime_lyapunov_decay` in
    [`PaperLib/Analysis/ODE/HomogeneousStability.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/ODE/HomogeneousStability.lean))
    add the explicit hypothesis `0 < γ`.

---

### 2. Section III: Eq. (4) LAP index typo and pattern admissibility positivity

- **Source location**: Section III, eq. (4) and the following admissibility paragraph.
- **Discrepancy**:
  - Equation (4) prints the summation index as $i \in \mathcal{V}_F$
    (the follower set) instead of $i \in \mathcal{V}_L$ (the $m$ leaders). The proof of Theorem 3
    correctly sums over the $m$ leaders.
  - The prose admissibility condition following eq. (6) omits the positivity condition $a_i > 0$.
- **Formalization & repair**:
  - `Papers.arxiv_2202_00347.leaderAveragePos` ([`SystemModel.lean`](Papers/arxiv_2202_00347/SystemModel.lean)) sums
    over the $m$ leaders `Fin m`.
  - `Papers.arxiv_2202_00347.IsAdmissiblePattern` ([`SystemModel.lean`](Papers/arxiv_2202_00347/SystemModel.lean))
    requires `∀ i : Fin n, 0 < P.desiredAngles i`.

---

### 3. Section IV: Eq. (8) leader index, Theorem 3 proof constants, and Section VI accuracy display

- **Source location**: Section IV, eq. (8), Theorem 3 (eqs. (9)–(13)), the parameter-tuning
  remarks following Theorem 3, and the unnumbered accuracy display in Section VI.
- **Discrepancy**:
  - In eq. (8), $\tilde{\mathbf{p}}_i$ prints $\mathbf{p}_j$ rather
    than the leader position $\mathbf{p}_j^t$ (as written in eq. (7)).
  - In the proof of Theorem 3 (eqs. (10)–(13)):
    1. Equation (12) estimates the perturbation term via
       $2\sum_{i,j} \|\dot{\tilde{\mathbf{p}}}_i\|_2^{1/2} \|\mathbf{r}_i - \mathbf{r}_j\|_2$
       and the following display writes `= n\beta` where only $\le n\beta$ holds; the exact
       Cauchy–Schwarz bound against $V_1 = \frac{1}{2}\sum_{i,j} \|\mathbf{r}_i - \mathbf{r}_j\|_2^2$
       introduces the factor $2\sqrt{2} n^2 \beta$ rather than $2n\beta$ (eq. (13)).
    2. Equation (13) replaces the connected-graph sum
       $\sum_{i,s_1=1}^n a_{is_1} \|\mathbf{r}_i - \mathbf{r}_{s_1}\|_2^{1+1/\alpha_1}$
       directly by $V_1^{(\alpha_1+1)/(2\alpha_1)}$, omitting the connected walk factor
       $(2 / n^4)^{(\alpha_1+1)/(2\alpha_1)}$ from Cauchy–Schwarz and Lemma 1.
    3. The conservation step in the proof of Theorem 3 implicitly requires the zero-sum
       initialization $\sum_{i=1}^n \mathbf{\Phi}_i(0) = \mathbf{0}$ so that
       $\frac{1}{n}\sum_{i=1}^n \mathbf{r}_i(t) = \bar{\mathbf{p}}^t(t)$ holds identically for all
       $t \ge 0$ (and `t ≥ T_1` rather than `t > T_1` ensures the bound holds at $t = T_1$ and
       beyond).
  - In the unnumbered accuracy display in Section VI, the preprint prints the formula
    $\left(\frac{2n\beta}{n k_e}\right)^{2\alpha_1}$ while evaluating
    $\left(\frac{2n\beta}{n k_e}\right)^{\alpha_1} = (\sqrt{5}/6)^{7/3} \approx 0.099949$
    (consistent with $\epsilon = V_1^{1/2}$ having exponent $\alpha_1$ rather than $2\alpha_1$).
    Correspondingly, the tuning inequalities in the remarks after Theorem 3 are formulated for that
    paper threshold expression.
- **Formalization & repair**:
  - `Papers.arxiv_2202_00347.observedTargetPart` ([`Estimator.lean`](Papers/arxiv_2202_00347/Estimator.lean)) sums over
    observed leaders $\mathbf{p}_j^t$.
  - `Papers.arxiv_2202_00347.estimatorSublevelBound` and
    `Papers.arxiv_2202_00347.estimatorAccuracyBound` ([`Estimator.lean`](Papers/arxiv_2202_00347/Estimator.lean)) retain
    the exact constants $c_1 = n k_e (2/n^4)^{(\alpha_1+1)/(2\alpha_1)}$ and
    $c_2 = 2\sqrt{2} n^2 \beta$, establishing Theorem 3
    (`continuousEstimator_finiteTime_bound`, `continuousEstimator_finiteTime_convergent`), general
    nonzero-sum initialization (`continuousEstimator_bounded_of_general_init`), and parameter
    adjustability (`continuousEstimator_tunable_accuracy`).
  - `Papers.arxiv_2202_00347.theorem3_nonzero_phi_sum_counterexample`
    ([`Estimator.lean`](Papers/arxiv_2202_00347/Estimator.lean)) proves that without zero-sum initialization
    $\sum_{i=1}^n \mathbf{\Phi}_i(0) = \mathbf{0}$, a constant offset $\mathbf{\Phi}_i \equiv (1, 0)$
    keeps $\|\mathbf{r}_i(t) - \bar{\mathbf{p}}^t(t)\|_2 = 1$ for all $t \ge 0$ regardless of
    $k_e > 0$ and $\alpha_1 > 1$.
  - `Papers.arxiv_2202_00347.theorem3_optimistic_threshold_counterexample`
    ([`Estimator.lean`](Papers/arxiv_2202_00347/Estimator.lean)) exhibits an explicit stationary solution on the path graph
    $P_4$ ($m = 2$, $k_e = 2$, $\alpha_1 = 3$, $\beta = 1$, $\sum_{i=0}^3 \mathbf{\Phi}_i(0) = \mathbf{0}$,
    $V_1 = 20$) violating eq. (13)'s omitted-walk-factor inequality while
    $\|\mathbf{r}_0(t) - \bar{\mathbf{p}}^t(t)\|_2 = 3/2 > \text{paperOptimisticThreshold}\; 4\; 1\; 2\; 3\; \eta$
    for all $\eta \in (0, 1]$.
  - `Papers.arxiv_2202_00347.paperOptimisticThreshold`,
    `Papers.arxiv_2202_00347.paper_tuning_alpha_log_criterion`, and
    `Papers.arxiv_2202_00347.paper_remark2_second_criterion_counterexample`
    ([`Estimator.lean`](Papers/arxiv_2202_00347/Estimator.lean)) verify the first logarithmic tuning criterion and prove
    that the second criterion in Remark (2) after Theorem 3 reverses the settling-time inequality
    ($T_{1d} < 2(V_{10} - \varepsilon^{2/\alpha_1})/\eta$ whenever
    `paperOptimisticThreshold < V_10 - T_1d n (k_e - 2β)/2`, and degenerates via negative
    logarithm arguments or zero division at $\eta = n(k_e - 2\beta)$).
  - `Papers.arxiv_2202_00347.benchmark_eq25_paper_epsilon_interval`
    ([`Simulation.lean`](Papers/arxiv_2202_00347/Simulation.lean)) verifies that
    $(\sqrt{5}/6)^{7/3} \in (0.09994, 0.09995)$, matching the printed value `0.099949`.

---

### 4. Section V.A: Polar error dynamics in eqs. (16)–(19) and (22)

- **Source location**: Section V.A, eqs. (15)–(22).
- **Discrepancy**:
  1. Equations (16), (19), and (22) include a spurious factor of $1/2$ in
     $\dot{z}_i = \frac{1}{2} \mathbf{\varphi}_i'^T \Delta \dot{\mathbf{p}}'_i$ and
     $\dot{\mathbf{z}} = -\frac{k_z}{2}\mathbf{z}^{1/\alpha_2}$ (absent in eq. (25) where
     $\dot{z}_i = -k_z z_i^{1/\alpha_2}$). Differentiating $\sqrt{(\Delta p_i'^x)^2 + (\Delta p_i'^y)^2}$
     by the chain rule cancels the $1/2$ against the $2$ from the inner squares, giving
     $\dot{z}_i = \mathbf{\varphi}_i'^T \Delta \dot{\mathbf{p}}'_i = -k_z z_i^{1/\alpha_2}$.
  2. Equation (17) prints a spurious `-1` term in
     $\dot{\delta}_i = \dot{\bar{\theta}}'_i / a_i - 1$ (differentiating the constant $-1$ in
     $\delta_i = \bar{\theta}'_i/a_i - 1$), and eq. (18) prints $\Delta p_i'^y / \Delta p_i'^y$
     in the quotient of $\theta'_i$.
  3. Following eq. (15), the text asserts $\sum_{i=1}^n a_i \delta_i = 0$ unconditionally for
     wrapped included angles; because wrapped angles can wind around the circle multiple times when
     followers are not in strict counterclockwise cyclic order, $\sum_{i=1}^n \bar{\theta}'_i = 2\pi$
     (hence $\sum_{i=1}^n a_i \delta_i = 0$) holds specifically under strict counterclockwise cyclic
     ordering (`IsStrictCyclicCCWOrder`).
  4. Equations (19) and (22) commute $\mathbf{D}^{-1}$ past $\mathbf{L}_\theta$, writing
     $\dot{\delta} = -k_\delta \mathbf{D}^{-1}\mathbf{\Lambda}^{-1}\mathbf{L}_\theta \delta^{1/\alpha_3}$
     and dropping $\mathbf{L}_\theta \mathbf{D}^{-1} \mathbf{w}_d$. When follower estimated
     radii $\rho'_i$ are distinct, $\mathbf{L}_\theta \mathbf{D}^{-1} \mathbf{w}_d \neq \mathbf{0}$,
     adding the velocity-mismatch term $w_d (1/\rho'_{i_+} - 1/\rho'_i)/a_i$ in
     `exactAngleErrDeriv`.
- **Counterexample & repair**:
  - `Papers.arxiv_2202_00347.eq16_eq20_heterogeneous_radii_counterexample`
    ([`ControllerModel.lean`](Papers/arxiv_2202_00347/ControllerModel.lean)) proves that whenever `2 ≤ n`, `w_d > 0`, and
    `ρ 0 ≠ ρ 1`, `angleConsensusField` vanishes at `δ = 0` whereas `exactAngleErrDeriv` is
    strictly nonzero.
  - `Papers.arxiv_2202_00347.hasDerivAt_estRadiusErr` and
    `Papers.arxiv_2202_00347.hasDerivAt_estAngleErr` ([`ControllerModel.lean`](Papers/arxiv_2202_00347/ControllerModel.lean))
    establish the exact closed-loop derivatives, and
    `Papers.arxiv_2202_00347.exactAngleErrDeriv_eq_angleConsensusField_of_uniform_radii` proves
    equivalence with `angleConsensusField` once all estimated radii coincide.

---

### 5. Section V.A: Lemma 3 global stability domain and unweighted Lyapunov candidate

- **Source location**: Section V.A, Lemma 3 and its proof (eq. (23)).
- **Discrepancy**:
  1. Lemma 3 states global asymptotic stability of the system
     $\dot{\delta} = -k_\delta \mathbf{D}^{-1}\mathbf{\Lambda}^{-1}\mathbf{L}_\theta \delta^{1/\alpha_3}$
     on all of $\mathbb{R}^n$. Every constant vector $e\mathbf{1}$ with $e \neq 0$ is an
     equilibrium outside the invariant hyperplane, so global asymptotic stability fails on
     $\mathbb{R}^n$.
  2. The proof (eq. (23)) introduces the unweighted Lyapunov candidate
     $V_2(\delta) = \frac{\alpha_3+1}{\alpha_3}\sum_{i=1}^n |\delta_i|^{1+1/\alpha_3}$ and writes
     a symmetric-sum step as if the node weights $a_i \rho_i$ were uniform. When the products
     $a_i \rho_i$ differ across followers, $\dot{V}_2(\delta)$ can be strictly positive even inside
     the invariant hyperplane $\sum_{i=1}^n a_i \rho_i \delta_i = 0$.
- **Counterexamples & repair**:
  - `Papers.arxiv_2202_00347.angleConsensus_nonzero_equilibrium_counterexample`
    ([`AngleConsensus.lean`](Papers/arxiv_2202_00347/AngleConsensus.lean)) proves that `angleConsensusField` is not
    globally asymptotically stable on `Fin n → ℝ` for any `n ≥ 1`.
  - `Papers.arxiv_2202_00347.paperAngleLyapunov_deriv_pos_counterexample`
    ([`AngleConsensus.lean`](Papers/arxiv_2202_00347/AngleConsensus.lean)) constructs an explicit $n = 3$ witness
    (`k_δ = 1`, `α₃ = 9 / 3 = 3`, `ρ ≡ 1`, `a = ![8, 999, 1000] * (2π / 2007)`,
    `δ₀ = ![1, 8, -8]`) lying in `weightedZeroHyperplane (fun i ↦ a i * ρ i)` where
    $\dot{V}_2 > 0$.
  - `Papers.arxiv_2202_00347.angleConsensus_globalAsymptoticStable` and
    `Papers.arxiv_2202_00347.angleConsensusSub_globalAsymptoticStable_of_one_lt`
    ([`AngleConsensus.lean`](Papers/arxiv_2202_00347/AngleConsensus.lean)) repair Lemma 3 by restricting to
    `weightedZeroHyperplane (fun i ↦ a i * ρ i)` and using the weighted Lyapunov function
    `weightedAngleLyapunov`, yielding both global asymptotic stability and finite-time convergence
    via Lemma 4 (`angleConsensus_homogeneous`) and Theorem 2 (`angleConsensus_finiteTimeStable`).

---

### 6. Section V.A: Theorem 4 missing cyclic-ordering and non-overtaking hypotheses

- **Source location**: Section V.A, Theorem 4 (eqs. (24)–(25)).
- **Discrepancy**:
  1. Theorem 4 asserts finite-time convergence of both $|\rho'_i - \rho_d|$ and
     $|\bar{\theta}'_i - a_i|$ without assuming strict counterclockwise cyclic ordering at $T_2$
     or a condition preventing angular overtaking on $[0, T_2]$ when initial radii are distinct.
     - If followers begin on the target circle $\rho_d$ in reversed cyclic order, all hypotheses of
       Theorem 4 hold, yet $\delta_i(t) \equiv 1$ (`|\bar{\theta}'_i - a_i| \equiv 2\pi/3 > 0`)
       for all $t \ge 0$.
     - With heterogeneous initial radii (`ρ'_0(0) < ρ'_1(0)`), the inner agent rotates faster under
       $w_d / \rho'_i$ and can overtake its neighbor before $T_2$.
  2. In eq. (25) (proof of Theorem 4), substituting $\sum_{i=1}^n z_i^2 = 2 V_2$ omits the factor
     $2^{(\alpha_2+1)/(2\alpha_2)} > 1$ in $\dot{V}_2 \le -k_z (2V_2)^{(\alpha_2+1)/(2\alpha_2)}$,
     leaving the printed $T_2$ upper bound conservative and valid.
- **Counterexamples & repairs**:
  - `Papers.arxiv_2202_00347.theorem4_reversed_order_counterexample`
    ([`ControllerWitnesses.lean`](Papers/arxiv_2202_00347/ControllerWitnesses.lean)) constructs an explicit $n = 3$,
    $m = 1$ closed-loop trajectory satisfying every assumption of Theorem 4 with
    `estRadiusErr ≡ 0` and `estAngleErr ≡ 1` for all $t \ge 0$.
  - `Papers.arxiv_2202_00347.theorem4_overtaking_counterexample`
    ([`ControllerWitnesses.lean`](Papers/arxiv_2202_00347/ControllerWitnesses.lean)) constructs an inhabited
    closed-loop trajectory for $n = 2$, $m = 1$, $\mathbb{P} = \{10, 4, [\pi, \pi]^T\}$,
    $k_z = 1/10$, $\alpha_2 = 3$, $k_\delta = 1$, $\alpha_3 = 9/3 = 3$ starting from a strictly
    CCW-ordered admissible state ($\rho'_0(0) = 1/4 < \rho'_1(0) = 4 = \rho_d$,
    $\bar{\theta}'_0(0) = \pi/10$, $T_2 > 1$) that solves the exact estimator and enclosing
    controller ODEs on $[0, t_*)$ and hits angular overtaking ($\bar{\theta}'_0(t_*) = 0$,
    $|\delta_0(t_*)| = 1$, $\theta'_0(t_*) = \theta'_1(t_*)$, failing `IsStrictCyclicCCWOrder`)
    at an explicit time $0 < t_* < 1 < T_2$.
  - Repaired Theorem 4 is proved under three sharp conditions in
    [`Controller.lean`](Papers/arxiv_2202_00347/Controller.lean):
    1. `enclosingController_finiteTime_postT2` (and `_of_odd`), assuming strict cyclic CCW order at $T_2$;
    2. `enclosingController_finiteTime_equal_init_radii`, assuming equal positive initial estimated
       radii and strict cyclic CCW order at $t = 0$;
    3. `enclosingController_finiteTime_hetero_margin`, assuming strict cyclic CCW order at $t = 0$
       and an explicit $[0, T_2]$ angular-drift margin preventing overtaking before $T_2$.

---

### 7. Section V.B: Theorem 5 `arctan` vs. `arcsin`, wrap-around, and strict `<` bound

- **Source location**: Section V.B, Theorem 5 (eqs. (27)–(29)) and Fig. 2, plus minor Section VI
  print typos (Table I and the text describing Fig. 4).
- **Discrepancy**:
  1. Equation (29) and Fig. 2 write $\tan(\gamma_i) = \varepsilon / \rho_d$,
     deducing $|e_{\delta,i}| < 2\arctan(\varepsilon/\rho_d)/a_i$. Because the controller stabilizes
     $\|\Delta \mathbf{p}'_i\|_2 = \rho_d$ rather than $\|\Delta \mathbf{p}_i\|_2 = \rho_d$, the
     true relative vector $\Delta \mathbf{p}_i = \Delta \mathbf{p}'_i + (\mathbf{r}_i - \bar{\mathbf{p}}^t)$
     lies in a closed disk of radius $\varepsilon$ centered at $\Delta \mathbf{p}'_i$. Its extremal
     angular perturbation occurs when $\Delta \mathbf{p}_i \perp (\mathbf{r}_i - \bar{\mathbf{p}}^t)$,
     giving the strictly larger sharp bound $|\gamma_i| \le \arcsin(\varepsilon/\rho_d)$ whenever
     $0 < \varepsilon < \rho_d$.
  2. Even when $\varepsilon < \rho_d$, if $\varepsilon$ exceeds the sector wrap threshold
     $\rho_d \sin(\min(a_i, 2\pi - a_i)/2)$, the perturbation can push a real follower angle past its
     neighbor modulo $2\pi$, causing the wrapped included angle $\bar{\theta}_i$ to jump by $2\pi$
     and invalidating the $2\arcsin(\varepsilon/\rho_d)/a_i$ bound.
  3. Equation (28) claims $|e_{\rho,i}| < |\rho_i - \rho'_i| < \varepsilon$ from
     $\|\mathbf{r}_i - \bar{\mathbf{p}}^t\|_2 \le \varepsilon$ and $z_i = 0$; when
     $\mathbf{r}_i - \bar{\mathbf{p}}^t$ is collinear with $\Delta \mathbf{p}'_i$, equality
     $|e_{\rho,i}| = \varepsilon$ holds. Thus the sharp bound is non-strict ($|e_{\rho,i}| \le \varepsilon$
     and $|e_{\delta,i}| \le 2\arcsin(\varepsilon/\rho_d)/a_i$), while strict inequalities `< ε_ρ` and
     `< ε_δ` hold for any larger positive envelopes such as $\varepsilon_\rho = 2\varepsilon$ and
     $\varepsilon_\delta = 2 \cdot (2\arcsin(\varepsilon/\rho_d)/\min_i a_i)$.
  4. Minor Section VI print typos: Table I prints the header `$F_1$` in all four follower columns
     (`F_1, F_2, F_3, F_4`), and the simulation discussion writes `e_{z,i}` for `e_{\rho,i}`.
- **Counterexamples & repairs**:
  - `Papers.arxiv_2202_00347.theorem5_arctan_bound_counterexample`
    ([`BoundedError.lean`](Papers/arxiv_2202_00347/BoundedError.lean), $n = 4, \rho_d = 8, \varepsilon = 4$) exhibits
    zero-mean estimator offsets with $z_i = 0$ and $\delta_i = 0$ achieving
    $|e_{\delta,0}| = 2/3 = 2\arcsin(4/8)/(\pi/2) > 2\arctan(4/8)/(\pi/2)$.
  - `Papers.arxiv_2202_00347.theorem5_wrap_counterexample`
    ([`BoundedError.lean`](Papers/arxiv_2202_00347/BoundedError.lean), $n = 3, \rho_d = 8, \varepsilon = 4 < \rho_d$)
    exhibits $2\pi$ wrap-around yielding $|e_{\delta,0}| = 10 > 2 = 2\arcsin(4/8)/(\pi/6)$.
  - `Papers.arxiv_2202_00347.realErrors_finiteTime_bounded_sharp` (plus `_equal_init_radii`
    and `_hetero_margin`) proves the sharp bounds under the wrap-avoidance condition;
    `Papers.arxiv_2202_00347.realErrors_finiteTime_bounded` proves the unconditional bounds
    $|e_{\rho,i}| \le \varepsilon < 2\varepsilon$ and $|e_{\delta,i}| < 2\pi / a_i$; and
    `Papers.arxiv_2202_00347.benchmark_eq25_arcsin_lt_bound` ([`Simulation.lean`](Papers/arxiv_2202_00347/Simulation.lean))
    verifies that in the Section VI benchmark (`ε ≤ 0.09995, ρ_d = 8, min a_i = 2π/5`), the
    repaired `arcsin` bound and wrap-avoidance margin remain below `0.0199`.

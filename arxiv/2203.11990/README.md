# Formalization of `arXiv:2203.11990v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of the mathematical models, planar separation geometry,
trajectory recovery formulation, penalty-based two-stage iterative algorithm, sensitivity
trade-off laws, and Circle Problem benchmark geometry from Fernando H. C. Dias and David Rey,
*Aircraft Conflict Resolution with Trajectory Recovery Using Mixed-Integer Programming*,
`arXiv:2203.11990v1`.

## Formalization Notes

Source: Fernando H. C. Dias and David Rey, *Aircraft Conflict Resolution with Trajectory Recovery
Using Mixed-Integer Programming*, `arXiv:2203.11990v1` (`article.tex`).

The notes below record compiled mathematical and notational discrepancies in `arXiv:2203.11990v1`,
together with compiling Lean counterexamples on non-degenerate `Aircraft` configurations and the
amended statements in `Papers.arxiv_2203_11990`.

---

### 1. Sine/Cosine Transposition in Velocity Components (Section 2.2, lines 324–328)

- **Location**: `article.tex`, Section 2.2, lines 324–328 (immediately following Eq. (1)).
- **Compiled text**: Writes
  `v_{i,x} = q_i \hat{v}_i \sin(\hat{\theta}_i + \theta_i)` and
  `v_{i,y} = q_i \hat{v}_i \cos(\hat{\theta}_i + \theta_i)`,
  whereas the inline position equation at line 318, Eq. `\eqref{eq:v}` (lines 347–350), and the
  trigonometric expansion in Eq. `\eqref{eq:v2}` (lines 479–484) use
  `v_{i,x} = q_i \hat{v}_i \cos(\hat{\theta}_i + \theta_i)` and
  `v_{i,y} = q_i \hat{v}_i \sin(\hat{\theta}_i + \theta_i)`.
- **Counterexample**: `Papers.arxiv_2203_11990.counterexample_sin_cos_swap` in
  `Papers/arxiv_2203_11990/ConflictAvoidance.lean` (for `\hat{\theta}_i = 0`, `\theta_i = 0`,
  `q_i = 1`, `\hat{v}_i = 1 > 0`, the `(cos, sin)` velocity is `(1, 0)` while the transposed
  formula gives `(0, 1)`).
- **Resolution**: `Papers.arxiv_2203_11990.Aircraft.avoidanceVelocity` uses the `(cos, sin)`
  convention consistent with line 318, `\eqref{eq:v}`, and `\eqref{eq:v2}`.

### 2. Coordinate Typo in Euclidean Separation Condition (Section 2.2, `\eqref{eq:sepcond}`, line 355)

- **Location**: `article.tex`, Section 2.2, line 355.
- **Compiled text**: Writes `\sqrt{(x_i(t) - y_j(t))^2 + (y_i(t) - y_j(t))^2} \ge d`,
  replacing `x_j(t)` with `y_j(t)` in the first squared difference.
- **Counterexample**: `Papers.arxiv_2203_11990.counterexample_sepcond_yj_typo` in
  `Papers/arxiv_2203_11990/ConflictAvoidance.lean` exhibits two eastbound aircraft at `(10, 10)`
  and `(0, 10)` maintaining constant separation `10 > 5` for all `t \ge 0` while the printed
  expression evaluates to `0 < 5` at `t = 0`.
- **Resolution**: `Papers.arxiv_2203_11990.relAvoidancePosition` uses the Euclidean difference
  `p_i(t) - p_j(t) = (x_i(t) - x_j(t), y_i(t) - y_j(t))`.

### 3. Scale Factor `‖v_{ij}‖²` in `\eqref{grobust}` (Section 2.2, line 370)

- **Location**: `article.tex`, Section 2.2, line 370.
- **Compiled text**: Writes
  `g_{ij}(v_{ij}^x, v_{ij}^y) \equiv f_{ij}(t_{ij}^{\min}) = (v_{ij}^y)^2(\hat{x}_{ij}^2 - d^2) + (v_{ij}^x)^2(\hat{y}_{ij}^2 - d^2) - 2\hat{x}_{ij}\hat{y}_{ij}v_{ij}^x v_{ij}^y`,
  omitting the positive factor `\|v_{ij}\|^2 = (v_{ij}^x)^2 + (v_{ij}^y)^2` relating the minimum
  value `f_{ij}(t_{ij}^{\min})` to the homogeneous quadratic form `g_{ij}` (`\|v_{ij}\|^2 f_{ij}(t_{ij}^{\min}) = g_{ij}`).
- **Counterexample**: `Papers.arxiv_2203_11990.counterexample_grobust_scale_factor` in
  `Papers/arxiv_2203_11990/ConflictAvoidance.lean` (`\hat{p}_{ij} = (10, 0)`, `v_{ij} = (-2, 0)`,
  `d = 5` gives `f_{ij}(t_{ij}^{\min}) = -25` while `g_{ij}(v_{ij}) = -100`).
- **Resolution**: `EuclideanGeometry.norm_sq_mul_sepExcessPoly_tMin` proves the exact identity
  `‖v‖^2 * sepExcessPoly p₀ v d (tMin p₀ v) = sepQuadForm p₀ d v`; since `‖v‖^2 > 0` for `v \ne 0`,
  the sign condition `g_{ij} \ge 0` in `\eqref{eq:sepconditions}` is preserved
  (`pairUniformlySeparated_iff_sepQuadForm_or_tMin`).

### 4. Coordinate Transpositions in Definition  and `\eqref{eq:zd}` (Section 2.2, lines 421 & 432)

- **Location**: `article.tex`, Section 2.2, line 421 and line 432.
- **Compiled text**:
  1. Definition  writes `v_{ij}^x \gamma_{ij}^l - v_{ij}^y \phi_{ij}^l \ge 0 \land v_{ij}^x \gamma_{ij}^u - v_{ij}^y \phi_{ij}^u \le 0`, transposing `v_{ij}^x` and `v_{ij}^y` relative to the disjunctive tangent-line inequalities in `\eqref{eq:zd}` (lines 433–434) and Model 1 (lines 513–514), which write `v_{ij}^y \gamma_{ij}^l - v_{ij}^x \phi_{ij}^l \le 0` and `v_{ij}^y \gamma_{ij}^u - v_{ij}^x \phi_{ij}^u \ge 0`.
  2. Line 432 in `\eqref{eq:zd}` writes `v_{ij}^y \hat{x}_{ij} - v_{ij}^y \hat{y}_{ij} \ge 0` (if `z_{ij} = 0`), repeating `v_{ij}^y` instead of `v_{ij}^y \hat{x}_{ij} - v_{ij}^x \hat{y}_{ij} \ge 0` (as printed in Model 1, line 512).
- **Counterexamples**: `Papers.arxiv_2203_11990.counterexample_def1_vx_vy_swap` and
  `Papers.arxiv_2203_11990.counterexample_eq_zd_vy_typo` in
  `Papers/arxiv_2203_11990/ConflictAvoidance.lean`.
- **Resolution**: `pairConflictRegion`, `pairOpenConflictRegion`, and `pairDisjunctiveSeparated`
  use the consistent tangent-normal forms matching lines 431, 433–434, and Model 1 lines 511–514
  (`pairDisjunctiveSeparated_iff_model1_lines`, `pairUniformlySeparated_iff_disjunctive`).

### 5. Inverted Negation in Initial-Conflict Set `P_0` (Section 2.2, line 449)

- **Location**: `article.tex`, Section 2.2, line 449 (preceding `\eqref{fcons}`).
- **Compiled text**: Writes
  `\mathcal{P}_0 = \{(i, j) \in \mathcal{P} : g_{ij}^0((v_{ij}^x)^0, (v_{ij}^y)^0) \ge 0 \vee (t_{ij}^{\min})^0 \le 0\}`,
  which is the conflict-free set rather than its complement (contrary to the immediately following
  sentence: "a pair `(i, j)` of aircraft is initially in conflict if and only if condition
  `\eqref{eq:sepconditions}` is not satisfied").
- **Counterexample**: `Papers.arxiv_2203_11990.counterexample_P0_negation_typo` in
  `Papers/arxiv_2203_11990/ConflictAvoidance.lean` shows the printed condition accepts a diverging
  conflict-free pair and rejects a head-on colliding pair.
- **Resolution**: `Papers.arxiv_2203_11990.initiallyInConflict` defines `(i, j) \in P_0` as
  `g_{ij}^0 < 0 \land (t_{ij}^{\min})^0 > 0` (`initiallyInConflict_iff_not_separated`), under which
  `manoeuvre_cut_valid` holds unconditionally.

### 6. Omitted Linking Constraints in Displayed Model 1 Block (Section 2.2, lines 500–523)

- **Location**: `article.tex`, Section 2.2, lines 500–523.
- **Compiled text**: Line 500 states that Model 1 incorporates the manoeuvre-control variable `f_i`
  via `\eqref{eq:fqtheta}` and `\eqref{fcons}`, whereas the displayed Model 1 constraint list
  includes `\eqref{fcons}` and `\eqref{eq:qbound}`–`\eqref{eq:tbound}` without repeating
  `\eqref{eq:fqtheta}`.
- **Counterexample**: `Papers.arxiv_2203_11990.counterexample_model1_missing_linking` in
  `Papers/arxiv_2203_11990/ConflictAvoidance.lean` shows that without `\eqref{eq:fqtheta}`,
  `f_0 = false` is compatible with a non-nominal heading manoeuvre `\theta_0 = -\pi / 2`.
- **Resolution**: `Papers.arxiv_2203_11990.AvoidanceModel1Feasible` includes `ManoeuvreLinking`
  (`\eqref{eq:fqtheta}`) explicitly.

### 7. Inline Recovery Position Formula (Section 2.3, line 531)

- **Location**: `article.tex`, Section 2.3, line 531.
- **Compiled text**: Writes the recovery position at time `t` as
  `[\hat{x}_i + q_i \hat{v}_i \cos(\hat{\theta}_i + \theta_i) t_i + \hat{v}_i \cos(\hat{\theta}_i) t, \hat{y}_i + q_i \hat{v}_i \sin(\hat{\theta}_i + \theta_i) t_i + \hat{v}_i \sin(\hat{\theta}_i) t]^T`,
  using the initial heading `\hat{\theta}_i` instead of the recovery heading
  `\hat{\theta}_i - \theta_i^r(t_i)` toward `(\check{x}_i, \check{y}_i)` and writing `t` instead of
  the elapsed recovery time `t - t_i`.
- **Counterexample**: `Papers.arxiv_2203_11990.counterexample_recovery_velocity_formula` in
  `Papers/arxiv_2203_11990/RecoveryGeometry.lean` shows that continuing along `\hat{\theta}_i = 0`
  from a laterally deviated turn point stays on a parallel line and never reaches `(10, 0)`.
- **Resolution**: `recoveryVelocity` directs motion at nominal speed `\hat{v}_i` toward `p̌_i`
  (matching `\hat{\theta}_i - \theta_i^r(t_i)` via `recoveryVelocity_eq_trig`), and `fullTrajectory`
  uses elapsed time `t - t_i`, reaching `p̌_i` at `t_i + d_i^r(t_i) / \hat{v}_i`
  (`fullTrajectory_reaches_target`).

### 8. Sign Reversal in Ordering Constraints `\eqref{cons1}` and Model 2 (Section 2.3, lines 605–611 & 649–650)

- **Location**: `article.tex`, Section 2.3, lines 605–611 and lines 649–650
  (Model 2, ).
- **Compiled text**: Defines `\alpha_{ij} = 1` when `t_i < t_j` (activating `R_i A_j`) and
  `\beta_{ij} = 1` when `t_i > t_j` (activating `A_i R_j`), while writing
  `\alpha_{ij} \ge \frac{1}{|T|}(\sum m \rho_{im} - \sum n \rho_{jn})` and
  `\beta_{ij} \ge \frac{1}{|T|}(\sum n \rho_{jn} - \sum m \rho_{im})`, which force `\alpha_{ij} = 1`
  when `t_i > t_j` and `\beta_{ij} = 1` when `t_i < t_j`.
- **Counterexample**: `Papers.arxiv_2203_11990.counterexample_alpha_beta_sign_swap` in
  `Papers/arxiv_2203_11990/TrajectoryRecovery.lean` exhibits two aircraft whose avoidance legs are
  globally separated (`6 > 5`) and whose recovery assignment `(m_0 = 0, m_1 = 1)` with
  `\alpha_{01} = 0, \beta_{01} = 1` satisfies every constraint under the printed signs yet collides
  during `R_0 A_1` (`\|p_0(1) - p_1(1)\| = 1 < 5`).
- **Resolution**: `RecoveryModel2Feasible.orderAlpha` and `RecoveryModel2Feasible.orderBeta` reverse
  the difference signs so `m_i < m_j` forces `\alpha_{ij} = true` (`ordering_indicator_forces_alpha`)
  and `m_j < m_i` forces `\beta_{ij} = true` (`ordering_indicator_forces_beta`).

### 9. Conflict-Free Sets `\Omega` vs. Complements `\mathcal{T}^2 \setminus \Omega` in Model 2 (Section 2.3, lines 587–596, 616–620 & 652–654)

- **Location**: `article.tex`, Section 2.3, lines 587–596, lines 616–620, and
  lines 652–654 (Model 2).
- **Compiled text**: Defines `\Omega_{R_i R_j}`, `\Omega_{A_i R_j}`, and `\Omega_{R_i A_j}` as the
  *conflict-free* sets of recovery-time pairs (note also line 590 writes `\tau_{A_i R_j}` as the
  smallest root of `g_{A_i R_j} = 0` rather than `f_{A_i R_j}(t) = 0`, and lines 593–594 write index
  `m \le \tau` for elapsed time `t_i - t_j \le \tau`), then quantifies the exclusion constraints
  `\rho_{im} + \rho_{jn} \le 2 - \beta_{ij}`, `\rho_{im} + \rho_{jn} \le 2 - \alpha_{ij}`, and
  `\rho_{im} + \rho_{jn} \le 1` over `\Omega` rather than `\mathcal{T}^2 \setminus \Omega`.
- **Counterexample**: `Papers.arxiv_2203_11990.counterexample_omega_complement_swap` in
  `Papers/arxiv_2203_11990/TrajectoryRecovery.lean` shows that quantifying `\rho_{0,m} + \rho_{1,k} \le 1`
  over `\Omega_{R_0 R_1}` eliminates every one-hot assignment for two parallel conflict-free
  aircraft separated by `10 > 5`.
- **Resolution**: `SafePairAR` and `SafePairRA` measure elapsed stage duration `t_i - t_j` (resp.
  `t_j - t_i`) against `conflictEntryTime` (`safePairAR_iff_separated`, `safePairRA_iff_separated`),
  and `RecoveryModel2Feasible.exclAR`, `exclRA`, and `exclRR` quantify over `\neg SafePairAR`,
  `\neg SafePairRA`, and `\neg SafePairRR`, establishing full-horizon separation
  (`recoveryModel2_full_horizon_separated`).

## Source & Attribution

- **Title**: *Aircraft Conflict Resolution with Trajectory Recovery Using Mixed-Integer Programming*
- **Author(s)**: Fernando H. C. Dias, David Rey
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain
  Dedication.
- **Source**: https://arxiv.org/abs/2203.11990 (`arXiv:2203.11990v1`); arXiv math.OC (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication
  (https://creativecommons.org/publicdomain/zero/1.0/, legal code:
  https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of
  CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All modules compile under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only;
no external megatheorems or conditional conjecture hypotheses are used.

- **Formalized mathematical content**:
  - Reusable Euclidean planar velocity-obstacle geometry
    (`PaperLib.Geometry.Euclidean.VelocityObstacle` and
    `PaperLib.Geometry.Euclidean.ConflictEntryTime`): uniform linear separation, closest-approach
    time `tMin`, homogeneous quadratic separation functional `sepQuadForm`, canonical tangent
    normals and disjunctive half-plane linearization (`IsDisjunctivelySeparated`), coordinate root
    lines, and finite-horizon conflict entry time `conflictEntryTime`.
  - Core aircraft kinematics and domain structures (`Papers.arxiv_2203_11990.Defs`): `Aircraft`,
    `AvoidanceControl`, `AvoidanceBounds`, `VelocityBox`, canonical `pairVelocityBox`, avoidance and
    recovery trajectories (`fullTrajectory`), and discrete recovery time grid (`gridTime`,
    `assignedRecoveryTime`).
  - Section 2.2 (`Papers.arxiv_2203_11990.ConflictAvoidance`): trigonometric relative-velocity
    expansion, tight bounding-box properties of `pairVelocityBox`, lines `P` and `N`, conflict
    region, disjunctive separation equivalence, manoeuvre-control linking constraints, validity of
    initial-conflict cuts `f_i + f_j ≥ 1`, and Model 1 soundness (`avoidanceModel1_all_pairs_separated`).
  - Section 2.3 (`Papers.arxiv_2203_11990.RecoveryGeometry` and
    `Papers.arxiv_2203_11990.TrajectoryRecovery`): recovery triangle Pythagoras and law-of-sines
    identities (`law_of_sines_recovery`), trigonometric recovery velocity (`recoveryVelocity_eq_trig`),
    exact target-waypoint arrival (`fullTrajectory_reaches_target`), continuous-time equivalences
    for `Ω_{R_i R_j}`, `Ω_{A_i R_j}`, and `Ω_{R_i A_j}`, repaired Model 2 feasibility, full-horizon
    trajectory separation soundness (`recoveryModel2_full_horizon_separated`), and a joint two-stage
    head-on conflict-resolution witness (`witnessHeadOnTwoStageResolution`).
  - Section 2.4 & Section 3 (`Papers.arxiv_2203_11990.PenaltyAlgorithm`): per-aircraft and fleet
    total cost `TC_i`, anticipated recovery penalty `r_i`, penalized Stage 1 objective, Section 3.3
    sensitivity metrics `Σ_d, Σ_t` and variational comparative statics in `λ_f` and `λ_t`,
    Algorithm 1 full-horizon separation invariant (`algorithmIteration_full_horizon_separated`),
    and Circle Problem (`CP-N`) simultaneous collision, conflict-count (`N (N - 1) / 2`), and
    minimum-manoeuvre (`N - 1`) theorems.
- **Non-theorem computational benchmark boundary**: Empirical CPLEX solver runtimes, numerical
  optimality-gap tables, and randomly generated `RCP-N` instances in Section 3 are computational
  experiments rather than mathematical theorems and are not formalized.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Planar velocity-obstacle geometry | `PaperLib.Geometry.Euclidean.VelocityObstacle`, `PaperLib.Geometry.Euclidean.ConflictEntryTime` | `tMin`, `sepQuadForm`, `IsDisjunctivelySeparated`, `conflictEntryTime`, `isSeparatedOn_Icc_iff` |
| Core kinematics & grid | `Papers.arxiv_2203_11990.Defs` | `Aircraft`, `AvoidanceControl`, `AvoidanceBounds`, `pairVelocityBox`, `fullTrajectory`, `assignedRecoveryTime` |
| Section 2.2 (Avoidance, Model 1) | `Papers.arxiv_2203_11990.ConflictAvoidance` | `ManoeuvreLinking`, `initiallyInConflict`, `manoeuvre_cut_valid`, `AvoidanceModel1Feasible`, `avoidanceModel1_all_pairs_separated` |
| Section 2.3 (Recovery geometry & `Ω`) | `Papers.arxiv_2203_11990.RecoveryGeometry` | `recoveryTriangle_pythagoras`, `law_of_sines_recovery`, `recoveryVelocity_eq_trig`, `fullTrajectory_reaches_target`, `SafePairRR`, `SafePairAR`, `SafePairRA` |
| Section 2.3 (Recovery, Model 2) | `Papers.arxiv_2203_11990.TrajectoryRecovery` | `RecoveryModel2Feasible`, `ordering_indicator_forces_alpha`, `ordering_indicator_forces_beta`, `recoveryModel2_full_horizon_separated`, `witnessHeadOnTwoStageResolution` |
| Section 2.4 & Section 3 (Algorithm 1 & `CP-N`) | `Papers.arxiv_2203_11990.PenaltyAlgorithm` | `totalCost`, `recoveryPenalty`, `minimizer_manoeuvre_count_antitone_lamF`, `AlgorithmIteration`, `algorithmIteration_full_horizon_separated`, `circleProblem_all_pairs_initiallyInConflict`, `circleProblem_min_manoeuvres` |
| Umbrella export | `Papers.arxiv_2203_11990` | Re-exports all five paper modules |

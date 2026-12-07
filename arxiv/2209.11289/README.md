# Surveillance of a Faster Fixed-Course Target (`arXiv:2209.11289v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the two-phase optimal surveillance control problem studied by Weintraub,
Von Moll, Garcia, Casbeer, and Pachter in `arXiv:2209.11289v1`.

## Formalization Notes

The notes below record three statement discrepancies identified while formalizing
Isaac E. Weintraub, Alexander Von Moll, Eloy Garcia, David W. Casbeer, and Meir Pachter,
*"Surveillance of a Faster Fixed-Course Target"*, `arXiv:2209.11289v1` (2022-09-22). Each item is
accompanied by a compiling counterexample on the paper's own benchmark initial conditions from
Section VI, Table I (`main.tex`, lines 1087–1097) satisfying all standing and local assumptions
($0 < \alpha < 1$, $R > 0$, $x_O > 0$, $y_T = 0$, and $x_O^2 + (y_O - y_T)^2 > R^2$), together with
the sharp amended statement proved under standard Lean axioms.

---

### 1. Constant-Heading vs. Intercept-Then-Align Strategies in $\mathscr{B}_3$ (Lemmas 13–14 and Theorems 1–2)

- **Compiled source location (`arXiv:2209.11289v1`)**:
  - Section IV-B.3, Lemma 13 (Eq. (55), `main.tex`, lines 919–942).
  - Section IV-B.3, Lemma 14 (Eq. (60), `main.tex`, lines 962–1004).
  - Propagates to the $\mathscr{B}_3$ ("otherwise") clause of Section V, Theorem 1 (Eq. (61), `main.tex`, line 1030) and Theorem 2 (`main.tex`, line 1051).
- **Note**:
  Lemma 13 states that for $\mathbf{x} \in \mathscr{B}_3$, *any (constant)* observer heading
  $$\psi_{O,1}^* \in \left[\frac{\pi}{2} - \xi + \arcsin\!\left(\frac{\sin\xi}{\alpha}\right),\; \frac{3\pi}{2} - \xi - \arcsin\!\left(\frac{\sin\xi}{\alpha}\right)\right]$$
  is optimal and achieves $\lambda_{TO,2} = 0$ (hence $\overline{t}_{\mathrm{obs}} = \frac{2R}{1 - \alpha}$), and Lemma 14 derives the Phase-I approach time $t_{\mathrm{apr}} = \frac{y_O - R}{1 - \alpha \sin\psi_{O,1}}$ across that interval via the Apollonius boundary identity $\alpha \overline{TL''} = \overline{WL''}$ (Eq. (58), line 987).
  However, $\alpha \overline{TL''} = \overline{WL''}$ holds only at the two *boundary* intersections $L$ and $L'$ of the Apollonius circle with the $\hat{y}$-axis, corresponding to the two endpoint headings $\psi_{\mathrm{lo}}$ and $\psi_{\mathrm{hi}}$ (which are the two cases evaluated numerically in Section VI-C, Table III). For any strictly interior heading $\psi_{O,1} \in (\psi_{\mathrm{lo}}, \psi_{\mathrm{hi}})$ when $x_O > 0$ and $W$ lies strictly above the decision line, the ray from $W = (x_O, y_O - R)$ meets the $\hat{y}$-axis strictly inside the Apollonius disk ($\overline{WL''} < \alpha \overline{TL''}$). Under constant-speed, unswitched constant-heading motion $\dot{x}_O = \alpha \cos\psi_{O,1}, \dot{y}_O = \alpha \sin\psi_{O,1}$ (Eq. (3), line 340), the bottom point $W(t)$ crosses the $\hat{y}$-axis *before* the target arrives and overshoots into the left half-plane $x < 0$.
- **Compiling Lean counterexample**:
  `Papers.arxiv_2209_11289.scenarioC_constant_heading_counterexample` in `Papers/arxiv_2209_11289/Scenarios.lean` evaluates Scenario C from Table I ($\mathbf{x}_0 = (3, 6, 0)$, $\alpha = \frac{7}{10}$, $R = 2$, where $\mathbf{x}_0 \in \mathscr{B}_3$) at the midpoint heading $\psi_{\mathrm{mid}} = \frac{1}{2}(\psi_{\mathrm{lo}} + \psi_{\mathrm{hi}}) = \pi - \xi \in (\psi_{\mathrm{lo}}, \psi_{\mathrm{hi}})$. It proves both that at the Lemma 14 time $t_{\mathrm{apr}} = \frac{y_O - R}{1 - \alpha \sin\psi_{\mathrm{mid}}}$ the state lies strictly outside the observation disk, and that for *every* $t \in \mathbb{R}$ the unswitched constant-heading trajectory stays strictly outside the observation disk (yielding zero observation duration rather than $\overline{t}_{\mathrm{obs}} = \frac{40}{3}$).
- **Sharp amended statements**:
  1. **Single constant Phase-I headings**: `Papers.arxiv_2209_11289.constant_heading_optimal_of_mem_regionB3_endpoints` and `Papers.arxiv_2209_11289.eq_case3Heading_endpoints_of_rollout_zero` (`Papers/arxiv_2209_11289/MaximumApproachOptimality.lean`) prove that the two endpoint headings $\{\psi_{\mathrm{lo}}, \psi_{\mathrm{hi}}\}$ are precisely the single constant headings in $[\psi_{\mathrm{lo}}, \psi_{\mathrm{hi}}]$ that bring $W$ onto the target at contact ($\lambda_{TO,2} = 0$) with approach time $t_{\mathrm{apr}} = \frac{y_O - y_T - R}{1 - \alpha \sin\psi_{O,1}}$, achieving $\overline{t}_{\mathrm{obs}} = \frac{2R}{1 - \alpha}$.
  2. **Full interval via intercept-then-align Phase-I play**: `Papers.arxiv_2209_11289.twoStage_heading_optimal_of_mem_regionB3_Icc` (`Papers/arxiv_2209_11289/MaximumApproachOptimality.lean`) proves that for $x_O > 0$, *every* heading $\psi_{O,1} \in [\psi_{\mathrm{lo}}, \psi_{\mathrm{hi}}]$ is an optimal initial heading when the observer follows $\psi_{O,1}$ until $W(t)$ reaches the target's axis ($x_O(t_{\mathrm{axis}}) = 0$ at $t_{\mathrm{axis}} = \frac{-x_O}{\alpha \cos\psi_{O,1}}$) and then aligns northward ($\psi_O = \frac{\pi}{2}$) along the $\hat{y}$-axis until contact at $\lambda_{TO,2} = 0$, achieving the full maximum observation duration $\overline{t}_{\mathrm{obs}} = \frac{2R}{1 - \alpha}$.

---

### 2. Denominator Exponent in the $\mathscr{B}_2$ Branch of Theorem 1

- **Compiled source location (`arXiv:2209.11289v1`)**:
  Section V, Theorem 1 (Eq. (61), `main.tex`, line 1029).
- **Note**:
  In Eq. (61) (line 1029), the optimal observation time for $\mathbf{x} \in \mathscr{B}_2$ is written as
  $$\frac{2R}{1 - \alpha}\left(\alpha + \frac{y_O - y_I}{R}\right),$$
  omitting the exponent $2$ on $\alpha$ in the denominator $1 - \alpha^2$ that was established in Section IV-B.2, Lemma 11 (Eq. (49), line 796) and used to compute $t_{\mathrm{obs}} = 7.4276$ in Section VI-B (line 1154). Since $1 + \alpha > 1$ and $\alpha + \frac{y_O - y_I}{R} > 0$ on $\mathscr{B}_2$, multiplying by $\frac{1}{1 - \alpha}$ instead of $\frac{1}{1 - \alpha^2}$ inflates the value by a factor of $1 + \alpha$.
- **Compiling Lean counterexample**:
  `Papers.arxiv_2209_11289.scenarioB_thm1_denominator_discrepancy` in `Papers/arxiv_2209_11289/Scenarios.lean` evaluates Scenario B from Table I ($\mathbf{x}_0 = (5, 2, 0)$, $\alpha = \frac{4}{5}$, $R = 2$, where $\mathbf{x}_0 \in \mathscr{B}_2$) and proves that $\frac{2R}{1 - \alpha}\left(\alpha + \frac{y_O - y_I}{R}\right)$ strictly exceeds `Papers.arxiv_2209_11289.optimalObservationTime` and cannot be achieved by any admissible trajectory.
- **Sharp amended statement**:
  `Papers.arxiv_2209_11289.complete_solution_phase1` (`Papers/arxiv_2209_11289/CompleteSolution.lean`) and `Papers.arxiv_2209_11289.optimalObservationTime_eq_of_mem_regionB2` (`Papers/arxiv_2209_11289/LimitedApproach.lean`) establish the exact formula $t_{\mathrm{obs}} = \frac{2R}{1 - \alpha^2}\left(\alpha + \frac{y_O - y_I}{R}\right)$ for all $\mathbf{x} \in \mathscr{B}_2$.

---

### 3. Quadrant-Preserving Bearing vs. Single-Argument $\tan^{-1}$ in Theorem 2

- **Compiled source location (`arXiv:2209.11289v1`)**:
  Section V, Theorem 2 (`main.tex`, line 1054; cf. Eq. (44), line 648, and line 851).
- **Note**:
  In Theorem 2, for $\mathbf{x} \in \mathscr{B}_2$, the Phase-II optimal heading $\psi_{O,2}^*$ is specified by substituting $\lambda_{TO,2} = \tan^{-1}\!\left(\frac{x_O - x_I}{y_O - y_I}\right)$ into Eq. (24). When contact occurs on the upper half of the observation disk ($y_O - y_I < 0$), the true relative bearing from the target to the observer lies in $(\frac{\pi}{2}, \pi]$ (for $x_O > x_I$), whereas the single-argument principal-branch $\arctan\!\left(\frac{x_O - x_I}{y_O - y_I}\right) \in (-\frac{\pi}{2}, 0)$ reverses the signs of both $\sin\lambda_{TO,2} = \frac{x_O - x_I}{R}$ and $\cos\lambda_{TO,2} = \frac{y_O - y_I}{R}$ (and leaves the horizontal contact case $y_O = y_I$ undefined).
- **Compiling Lean counterexample**:
  `Papers.arxiv_2209_11289.scenarioB_thm2_arctan_discrepancy` in `Papers/arxiv_2209_11289/Scenarios.lean` shows that in Scenario B ($\mathbf{x}_0 = (5, 2, 0)$, $\alpha = \frac{4}{5}$, $R = 2 \implies y_O - y_I < 0 < x_O - x_I$), substituting principal-branch `Real.arctan ((x_O - x_I) / (y_O - y_I))` into `Papers.arxiv_2209_11289.optimalHeadingPhase2` yields an acute heading strictly below $\frac{\pi}{2}$ (approximately $78.88^\circ$) rather than the obtuse optimal heading strictly above $\frac{\pi}{2}$ (approximately $104.46^\circ$, matching Table II, line 1143), and causes the target to escape the observation disk before $t_2 + t_{\mathrm{obs}}$.
- **Sharp amended statement**:
  `Papers.arxiv_2209_11289.complete_solution_phase2` (`Papers/arxiv_2209_11289/CompleteSolution.lean`) uses the two-argument bearing `Papers.arxiv_2209_11289.case2Bearing` ($\mathrm{atan2}(x_O - x_I, y_O - y_I) \in (-\pi, \pi]$, equivalently substituting $\sin\lambda_{TO,2} = \frac{x_O - x_I}{R}$ and $\cos\lambda_{TO,2} = \frac{y_O - y_I}{R}$ directly via `Papers.arxiv_2209_11289.optimalHeadingPhase2_of_contact`), which holds across all of $\mathscr{B}_2$ without sign reversal or division-by-zero singularity.

## Source & Attribution

- **Title**: *Surveillance of a Faster Fixed-Course Target*
- **Author(s)**: Isaac E. Weintraub, Alexander Von Moll, Eloy Garcia, David W. Casbeer, Meir Pachter
- **Copyright**: Dedicated to the public domain by the authors / Air Force Research Laboratory
  (Distribution Unlimited, AFRL/RQ 22-OPSEC-PR-354) under the CC0 1.0 Universal (CC0 1.0) Public
  Domain Dedication.
- **Source**: https://arxiv.org/abs/2209.11289 (`arXiv:2209.11289v1`, 2022-09-22); arXiv math.OC
  (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication
  (https://creativecommons.org/publicdomain/zero/1.0/, legal code:
  https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of
  CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2209_11289.lean` and
  `Papers/arxiv_2209_11289/*.lean`) and companion `README.md` are an AI-generated
  mathematical formalization adapted from `arXiv:2209.11289v1`. No endorsement by or affiliation
  with the original authors or Air Force Research Laboratory is implied.

## Scope & Foundations

All results in this formalization are proved under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with no megatheorem axioms and no open-conjecture hypotheses.

The formalization models the continuous-time kinematics directly on `EuclideanSpace ℝ (Fin 3)` and
`EuclideanSpace ℝ (Fin 2)` using piecewise-$C^1$ ODE trajectories
(`Papers.arxiv_2209_11289.IsSurveillanceTrajectoryOn`), defines the optimal observation duration
`Papers.arxiv_2209_11289.optimalObservationTime` genuinely as the supremum of achievable in-range
durations $t_f - t_2$ over all admissible trajectories from the initial state, defines the
state-space regions $\mathscr{B}_1$, $\mathscr{B}_2$, and $\mathscr{B}_3$ directly from that
variational value function, and derives all closed-form geometric characterizations, optimal
headings, approach times, and benchmark scenarios from first principles.

Three statement discrepancies in `arXiv:2209.11289v1` — concerning single constant headings versus
two-stage intercept-then-align maneuvers on interior headings in $\mathscr{B}_3$ (Lemmas 13–14),
the $1 - \alpha^2$ denominator in the $\mathscr{B}_2$ branch of Theorem 1, and the two-argument
bearing $\mathrm{atan2}(x_O - x_I, y_O - y_I)$ in Theorem 2 — are documented with compiling
counterexamples on Scenarios B and C and sharp amended theorems in `## Formalization Notes`.

## Module Map

| Paper section (`arXiv:2209.11289v1`) | Lean module | Key contents |
|:--- |:--- |:--- |
| General Apollonius-sphere geometry | `PaperLib/Geometry/Euclidean/ApolloniusCircle.lean` | Coordinate-free Apollonius spheres and closed balls (`EuclideanGeometry.Sphere.apollonius`), completion of squares, equal-ratio perpendicular-bisector limit, and forward-ray interception cone and tangency theorems. |
| Section II (kinematics & rollouts) | `Papers/arxiv_2209_11289/Defs.lean` | State/position projections, observation disk and escape sets, terminal manifold, piecewise-$C^1$ trajectory dynamics (`IsSurveillanceTrajectoryOn`), and one-/two-stage constant-heading rollouts. |
| Section II (objective) & Section IV-A (Definitions 3–5) | `Papers/arxiv_2209_11289/ProblemFormulation.lean` | Integral cost functional `surveillanceObjective`, two-argument bearing `planarBearing`/`targetObserverBearing`, `maxObservationTime`, variational supremum `optimalObservationTime`, and disjoint exhaustive partition `regionB1`, `regionB2`, `regionB3`. |
| Section III (Pontryagin Minimum Principle & formulas) | `Papers/arxiv_2209_11289/ObservationPhase.lean` | Phase-II Pontryagin Hamiltonian `phase2Hamiltonian`, stationarity, costate constancy, terminal transversality, `optimalHeadingPhase2`, and closed-form duration `phase2ObservationTime`. |
| Section III (Lemmas 1–5) | `Papers/arxiv_2209_11289/ObservationOptimality.lean` | Global variational optimality (`phase2_optimal_heading_maximizes_observation`), strict interior disk invariance (`surveillanceRollout_optimalHeadingPhase2_strict_invariance`), monotonicity on $[-\pi, 0]$ and $[0, \pi]$, zero-time locus, and $\overline{t}_{\mathrm{obs}} = 2R/(1-\alpha)$. |
| Section IV-A (Definitions 1–2 & Lemma 6) | `Papers/arxiv_2209_11289/DecisionLine.lean` | Phase-I objective reductions, Apollonius ray-tangency `decisionLine` and `reachableCone`, inclination angle $\arccos \alpha$ (`angle_decisionLine_eq_arccos`), `diskBottomPoint`, and `decisionLineSignedDist`. |
| Section IV-A (variational-to-geometric bridge) | `Papers/arxiv_2209_11289/ReachableConeBridge.lean` | Sphere-in-reachable-cone upper/lower bounds on achievable durations and exact signed-distance characterizations `mem_regionB1_iff_geom`, `mem_regionB2_iff_geom`, `mem_regionB3_iff_geom`. |
| Section IV-A (Lemmas 7–10) | `Papers/arxiv_2209_11289/StatePartition.lean` | Geometric disk-versus-decision-line criteria `mem_regionB3_of_diskBottomPoint_above`, `mem_regionB1_of_disk_below_decisionLine`, `mem_regionB2_union_regionB3_of_two_intersections`, and `mem_regionB2_of_two_intersections_and_fst_lt`. |
| Section IV-B, Cases 1–2 geometry | `Papers/arxiv_2209_11289/ApproachPhase.lean` | Zero observation duration and strict escape confinement in $\mathscr{B}_1$, leftmost chord intersection `case2ContactPoint = (x_I, y_I)`, `case2Heading`, and `case2ApproachTime`. |
| Section IV-B, Case 2 optimality (Lemmas 11–12) | `Papers/arxiv_2209_11289/LimitedApproach.lean` | Closed-form optimal observation time in $\mathscr{B}_2$ (`optimalObservationTime_eq_of_mem_regionB2`) and global two-stage optimality of $\psi_{O,1}^* = \arccos \alpha + \pi / 2$ (`constant_heading_optimal_of_mem_regionB2`). |
| Section IV-B, Case 3 angles & timing | `Papers/arxiv_2209_11289/MaximumApproach.lean` | Bearing angle `case3AngleXi`, heading bounds `case3HeadingLo`/`case3HeadingHi`, `case3ApproachTime`, `case3AxisTime`, `case3AlignContactTime`, and decision-cone bounds on $\mathscr{B}_3$. |
| Section IV-B, Case 3 optimality (Lemmas 13–14) | `Papers/arxiv_2209_11289/MaximumApproachOptimality.lean` | Boundary constant-heading optimality and converse characterization (`constant_heading_optimal_of_mem_regionB3_endpoints`, `eq_case3Heading_endpoints_of_rollout_zero`) and full-interval intercept-then-align optimality (`twoStage_heading_optimal_of_mem_regionB3_Icc`). |
| Section V (Theorems 1–2) | `Papers/arxiv_2209_11289/CompleteSolution.lean` | Quadrant-preserving `case2Bearing` and complete synthesis theorems `complete_solution_phase1` and `complete_solution_phase2`. |
| Section VI (Scenarios A–C) | `Papers/arxiv_2209_11289/Scenarios.lean` | Benchmark verifications `scenarioA_no_observation`, `scenarioB_limited_observation`, `scenarioC_maximum_observation` and discrepancy witnesses `scenarioB_thm1_denominator_discrepancy`, `scenarioB_thm2_arctan_discrepancy`, `scenarioC_constant_heading_counterexample`. |
| Paper umbrella | `Papers/arxiv_2209_11289.lean` | Re-exports all modules of the formalization. |

# Envelopes and Waves: Safe Multivehicle Collision Avoidance for Horizontal Non-deterministic Turns

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (`Papers.arxiv_2205_04833`) of Yanni Kouskoulas, T. J. Machado, Daniel
Genin, Aurora Schmidt, Ivan Papusha, and Joshua Brulé, *Envelopes and Waves: Safe Multivehicle
Collision Avoidance for Horizontal Non-deterministic Turns* (`arXiv:2205.04833v1`).

## Source & Attribution

- **Title**: *Envelopes and Waves: Safe Multivehicle Collision Avoidance for Horizontal Non-deterministic Turns*
- **Author(s)**: Yanni Kouskoulas, T. J. Machado, Daniel Genin, Aurora Schmidt, Ivan Papusha, Joshua Brulé
- **Copyright**: Copyright © 2022 Yanni Kouskoulas, T. J. Machado, Daniel Genin, Aurora Schmidt, Ivan Papusha, Joshua Brulé (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.04833 (`arXiv:2205.04833v1`); DOI: https://doi.org/10.1007/s10009-022-00654-2; *International Journal on Software Tools for Technology Transfer*, 2022
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification Status

All modules are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry`s and no additional axioms or `megatheorem`s. Every compiled mathematical
definition, lemma, and theorem in `arXiv:2205.04833v1` (Sections 3–7; Sections 1–2 and 8–9 contain
only introductory motivation, literature review, and narrative future-work discussion without
mathematical theorems) is proved in `Papers/arxiv_2205_04833/`:

| Module | Paper Section(s) | Core Mathematical Content |
| :--- | :--- | :--- |
| `Papers.arxiv_2205_04833.Kinematics` | Sections 3.1–3.2 | `TurnBounds`, `TurnBounds.chi`, `distanceTraveled`, `turnPath`, `turnTraj`, `PathSegment`, `pathSegment_turnPath`, `toLocalCoords`, `reflectY` |
| `Papers.arxiv_2205_04833.TangentAngle` | Sections 3.3–3.4 | `thetaM`, `radiusM`, `kappa2`–`kappa4`, `kappaDeriv`, `tangent_angle_thetaM_between`, `depRadius_spec`, `depAngle_spec`, `straight_segment_sq_eq` |
| `Papers.arxiv_2205_04833.PathOrdering` | Section 4.2 | `depRadius_strictMono`, `depAngle_strictMono`, `pathLength_depAngle_strictMono`, `dMinLeft`, `dMaxLeft`, `leftReachableLengths_eq_Icc`, `dMinRight`, `dMaxRight`, `dMinEither`, `dMaxEither` |
| `Papers.arxiv_2205_04833.WaveApprox` | Section 6 | `fixedRadius_lower_bound`, `fixedRadius_upper_bound_of_half_wedge`, `fixedRadiusWedge_eq_halfSpace`, `linearWavefront`, `pathLength_depRadius_eq_linearWavefront`, `turningArcLength_eq_div_sinc`, `turningArcLength_bounds`, `circPixelSet_subset_circPixelPoly` |
| `Papers.arxiv_2205_04833.CollisionTiming` | Sections 4.1, 4.3, 5 | `reachableEnvelope`, `injOn_turnTraj_Ici`, `arrivalTimes_eq_Icc`, `leading_lagging_equiv`, `pointwise_safety`, `collision_timing`, `positionWave`, `encounterEarliestTime`, `encounterLatestTime` |
| `Papers.arxiv_2205_04833.EnvelopePartition` | Sections 5, 7 | `domainRefinement`, `strategyPartition`, `exists_region_subset_of_mem_strategyPartition`, `conflictRefinement`, `regionA`–`regionG`, `regions_union_eq_reachableEnvelope`, `convex_minLinDom`, `convex_maxLinDom`, `convex_regionD`, `shiftedFixedRadiusHalfSpace`, `fixedRadius_upper_bound_of_shifted_half_wedge`, `planarPolyhedron`, polygonal covering soundness |
| `Papers.arxiv_2205_04833.ConflictLoci` | Section 7.3 | `conflictWave`, `locusLeadLead`, `locusTrailTrail`, `locusOwnTrailIntrLead`, `locusIntrTrailOwnLead`, chamber decomposition (`Fin 6` / `Fin 5`), `exists_isLeast_max_circularArrivalTime_critical`, `exists_isLeast_max_circularArrivalTime_activeWavePoly`, `not_isLocalMax_min_circularArrivalTime`, `exists_isGreatest_min_circularArrivalTime_activeWavePoly`, `not_bddAbove_activeWavePoly_of_ray`, `exists_unbounded_encounterCollisionTimes` |
| `Papers.arxiv_2205_04833.LinearWaveProgram` | Section 7.1 | `linearFrontDist`, `linearBackDist`, `linearWaveFeasibleSet`, `mem_matrixPolyhedron_linearWave_iff`, `linearWaveFeasibleSet_nonempty_iff_not_exists_dual` (Farkas duality), `mem_linearWaveFeasibleSet_iff_collisionAtTime`, `isGLB_linearWave_earliestTime`, `isLUB_linearWave_latestTime` |
| `Papers.arxiv_2205_04833.CircularWaveProgram` | Section 7.2, Table 1 | `inCircularWaveQuad`, `inCircularWaveQuadGuarded`, `inMixedWaveB`, `inMixedWaveE`, `inMixedWaveG`, single-vehicle soundness on Regions `A`–`G`, `regionCollisionTimes_subset_waveFeasible`, `regionCollisionTimes_subset_circularWaveQuad_turnBack`, `regionCollisionTimes_subset_circularWaveGuarded_regionF_of_half_wedge`, `regionCollisionTimes_subset_mixedWave_BE`, `not_convex_circularWaveQuadFeasible` |

Umbrella import: `Papers/arxiv_2205_04833.lean`.

## Formalization Notes

Seven localized statement discrepancies in `arXiv:2205.04833v1` were identified and resolved with
compiling counterexample witnesses and sharp repaired statements in `Papers.arxiv_2205_04833`:

1. **Boundary approach angle $|\theta| = 2\pi$ in dependent-radius reachability**
   (`horiz-proof.tex:386-403`, , `arXiv:2205.04833v1`):
   For $(x, y) = (-1, 0)$, $\theta_m = 2\operatorname{atan}_2(0, -1) = 2\pi > 0$, so the stated
   disjunction allows $\theta = \theta_m = 2\pi$, where $1 - \cos(2\pi) = 0$ and no trajectory
   with $0 < r\theta_c < 2\pi |r|$ can reach $(-1, 0)$. `ReachableByAngle` in `TangentAngle.lean`
   adds $|\theta| < 2\pi$ (necessary and sufficient for `depRadius_spec`), with witness
   `Papers.arxiv_2205_04833.reachableByAnglePaper_erratum_witness` at $(-1, 0, 2\pi)$.

2. **Incomplete and overlapping phase-correction branches in $P(x, y, r)$**
   (`horiz-proof.tex:412-440`, , `arXiv:2205.04833v1`):
   For $r < 0$, the source writes $0$ when $(x < 0 \land y < 0) \lor y < 2r$ and $-2\pi$ when
   $(0 \le x \land 0 < y) \lor (x < 0 \land 2r < y)$. At reachable $(1, -1, -1)$ neither branch
   holds, while at reachable $(-1, -1, -1)$ both hold and the $0$ branch violates $r\theta > 0$.
   `phaseCorr` in `TangentAngle.lean` defines the $r < 0$ zero-phase branch as
   $(0 < x \land y < 0) \lor (x \le 0 \land y < 2r)$ (exact reflection of $r > 0$), with witness
   `Papers.arxiv_2205_04833.phaseCorrPaper_erratum_witness`.

3. **Half-plane restriction $[-\pi, \pi]$ in the bilateral distance formula $d^{\mathrm{either}}$**
   (`horiz-analysis_of_horizontal_motion.tex:281-293`, `arXiv:2205.04833v1`):
   When $\theta_\beta > \pi$ or $\theta_\alpha < -\pi$, turns cross the horizontal axis; e.g., at
   $(-1, 0)$ with $\theta_\beta = 3\pi/2$, $(-1, 0)$ is reachable with path length $3\pi/2 + 1 > 0$
   whereas the $y = 0$ clause returns $x = -1 < 0$. `dMinEither_isLeast`, `dMaxEither_isGreatest`,
   and `eitherReachableLengths_eq_Icc` in `PathOrdering.lean` include $-\pi \le \theta_\alpha$ and
   $\theta_\beta \le \pi$, with witness `Papers.arxiv_2205_04833.dEither_unbounded_angle_erratum_witness`.

4. **Half-wedge domain hypothesis in the fixed-radius upper bound**
   (`happrox-approx.tex:35-43` and `66-75`, `arXiv:2205.04833v1`):
   The upper bound requires $\Theta(x, y, r) \le \phi_2$, whereas $(x, y) \in S$ only gives
   $\operatorname{atan}_2(y, x) \le \phi_2$ ($\theta_m \le 2\phi_2$). At $(0, 2, 1, \pi/2)$,
   $(0, 2) \in S$ with $\Theta(0, 2, 1) = \pi > \pi/2$, giving $L(0, 2, \pi, 1) = \pi > \pi/2 + \sqrt{2}$.
   Repaired in `WaveApprox.lean` via `fixedRadius_upper_bound` (`depAngle x y r ≤ φ₂`) and
   `fixedRadius_upper_bound_of_half_wedge` (`arctan2 y x ≤ φ₂ / 2` and `r ≤ radiusM x y`, matching
   `figs/proving-overapprox2.pdf`), with witness
   `Papers.arxiv_2205_04833.fixedRadius_upper_bound_erratum_witness`.

5. **Upper angle bound $\phi_2 \le \pi$ in wedge-to-half-space equivalence**
   (`happrox-approx.tex:66-75`, `arXiv:2205.04833v1`):
   When $\pi < \phi_2 < 2\pi$, $\sin\phi_2 < 0$, so $(1, 0) \in S$ whereas
   $\cos\phi_2 \cdot 0 = 0 > \sin\phi_2 \cdot 1$ ($(1, 0) \notin G^R_v$).
   `fixedRadiusWedge_eq_halfSpace` in `WaveApprox.lean` establishes exact equality for $0 < \phi_2 \le \pi$,
   with witness `Papers.arxiv_2205_04833.fixedRadiusWedge_erratum_witness` at $\phi_2 = 5\pi/4$.

6. **Propagation speed scaling in circular back-wave quadratic constraints**
   (`happrox-approx.tex:380-386`, ,
   Eqs. `eq:own-circfront`–`eq:int-circback`, `arXiv:2205.04833v1`):
   In Regions A and C, the circular-arc approximation scales Euclidean distance by $1/\operatorname{sinc}(\theta/2)$,
   giving back-wave speed $v_b = s_\alpha \operatorname{sinc}(\theta_2/2) < s_\alpha$ rather than raw $s_\alpha$.
   At `own = (0, 0, 0, 1, 3, π/2, 2π/3, 1, 2)` and `intr = (2√3, 2, π, 1, 3, π/2, 2π/3, 1, 2)`,
   both vehicles collide at $(\sqrt{3}, 1)$ at $t = 2\pi/3$ inside Region A while $4 < (2\pi/3)^2$.
   Repaired in `CircularWaveProgram.lean` (`positionWave_regionA_inCircularWaveQuad`,
   `positionWave_regionC_inCircularWaveQuad`, `regionCollisionTimes_subset_circularWaveQuad_turnBack`),
   with witness `Papers.arxiv_2205_04833.circularWavePaper_unscaled_speed_erratum_witness`.

7. **Nonnegativity guard for negative initiation offsets in circular back-wave squaring**
   (`happrox-approx.tex:382` and `384`, Eqs. `eq:own-circback`–`eq:int-circback`,
   `arXiv:2205.04833v1`):
   In Region F, $c_b = -r_\beta \phi_2 < 0$, so when $0 \le t < -c_b / v_b$ we have $v_b t + c_b < 0$
   and squaring $\|p - c_b\| \ge v_b t + c_b$ falsely imposes $\|p - c_b\| \ge |v_b t + c_b|$.
   `inCircularWaveQuadGuarded` and `regionCollisionTimes_subset_circularWaveGuarded_regionF` in
   `CircularWaveProgram.lean` replace $(v_b t + c_b)^2$ with $(\max(v_b t + c_b, 0))^2$, with witness
   `Papers.arxiv_2205_04833.circularWavePaper_neg_offset_erratum_witness`.

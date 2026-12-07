# Real-Time Calibration of Disaggregated Traffic Demand (`arXiv:2210.17315v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical formulations, probabilistic derivations, optimization
models, fixed-point algorithms, error-propagation bounds, and synthetic grid network benchmarks of
*"Real-Time Calibration of Disaggregated Traffic Demand"* by Mozhgan Pourmoradnasseri, Kaveh
Khoshkhah, and Amnir Hadachi (`arXiv:2210.17315v1`, 2022-10-26).

## Source & Attribution

- **Title**: *Real-Time Calibration of Disaggregated Traffic Demand*
- **Author(s)**: Mozhgan Pourmoradnasseri, Kaveh Khoshkhah, Amnir Hadachi
- **Copyright**: Copyright © 2022 Mozhgan Pourmoradnasseri, Kaveh Khoshkhah, Amnir Hadachi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.17315 (`arXiv:2210.17315`, `arXiv:2210.17315v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions and theorems are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no custom axioms and no imported `megatheorem` pillars.

- **Formalized mathematical content (Sections 2–6 & Appendix A)**:
  - **Section 2 (Problem formulation)**: Directed transportation networks on `Digraph V` with
    directed link set `LinkArc D`, sensor subsets, origin–destination (OD) pairs, and simultaneous
    versus sequential dynamic OD estimation (DODE) least-squares objectives (`eq:simult`,
    `eq:seq`), including exact single-frame agreement and multi-frame subadditivity.
  - **Sections 3.1–3.3 (Route database, assignment matrix, and initial OD matrix)**: Directed-walk
    routes (`TauCeti.ArrowWalk D.AdjHom`), additive route travel times `routeTravelTime`,
    consistency of origin-to-sensor arrival times `sensorArrivalTime : ℝ≥0∞` ($\theta_{ik} = \infty$
    when sensor $k$ does not lie on route $i$), bounded dynamic route-database updates
    `insertRouteBounded`, multinomial logit route-choice weights `logitRouteProb` (`eq:logit`),
    measure-theoretic derivation of the uniform-departure sensor-crossing probability
    `sensorCrossingProb` (`eq:prob`) from `MeasureTheory.pdf.IsUniform`, assignment matrix entries
    `assignmentEntry` and `networkAssignmentMatrix` (`eq:sensor-crossig-pr`), expected sensor hits
    `expectedSensorHits`, and the unique sensor-sum-conserving seed OD scaling `seedScaleFactor`
    and `initialOdDemand` (`eq:scale`).
  - **Sections 3.4–3.8 (OD calibration, route assignment, Bernoulli sampling, and carryover)**:
    Equivalence of weighted Euclidean calibration (`eq:second-opt`) and stacked block bounded
    least-squares minimization (`eq:third-opt`), Cauchy–Schwarz comparison with the unsquared sum
    of norms (`eq:first-opt`), compactness existence, first-order variational characterization,
    exact quadratic growth, strict uniqueness and data continuity of `calibratedOdDemand` when
    $\lambda \ne 0$, Tikhonov regularization monotonicity in $\lambda$ (Section 6.1.2), route-level
    trip conservation for `expectedRouteTrips` (`eq:route assignment`), zero-rounding-bias
    expectation identities for 1-second discrete Bernoulli trip sampling (`bernoulliSecondPMF`,
    `bernoulliFramePMF`), two-frame trip completion bounds, and inter-frame carryover sensor-hit
    conservation (`carryoverCrossingProb`, `carryoverSensorHits`, `adjustedTrafficCounts`).
  - **Section 4 (Fixed-point enhancement and Steffensen's method)**: Synthesis of the network
    demand operator `networkDemandOperator` ($\mathcal{G}(\tau)$) and proof of its continuity on
    admissible travel-time boxes `Set.Icc ν (d • ν)`, coordinatewise clamping `boxClamp` and
    clamped fixed-point operator `clampedFixedPointMap` ($\bar{\mathcal{F}}$), Brouwer equilibrium
    existence (`exists_isFixedPt_clampedFixedPointMap` and
    `exists_supply_demand_clamped_equilibrium`), Banach contraction uniqueness, scalar Aitken
    $\Delta^2$ / Steffensen divided-difference representation, 1-step exactness on affine maps,
    local $C^2$ quadratic convergence, and Algorithm 1 (`steffensenAlgorithm`) box-feasibility,
    `minError` optimality, and fixed-point stability invariants.
  - **Sections 5 & 6 (Validation metrics, stage-error propagation, and synthetic grid networks)**:
    Metric, homogeneity, scale-invariance, and Cauchy–Schwarz properties of `rmse`, `nrmse`, and
    `relativeError`, intrinsic propagation bounds relating `iterationError` to `odCalibrationError`
    and `calibToSimError`, exact topological counts for the small $4 \times 4$ bidirectional grid
    (`16` nodes, `48` directed links, `240` OD pairs) and large $10 \times 10$ bidirectional grid
    (`100` nodes, `360` directed links, `48` outer/inner-ring POI junctions, `2256` OD pairs), and
    an end-to-end BPR congestion equilibrium theorem (`exists_smallGrid_end_to_end_equilibrium`)
    instantiating the full pipeline on the $4 \times 4$ synthetic grid network.
- **Empirical and simulator boundary (Sections 6–7)**:
  External microscopic simulations executed in SUMO (`duarouter`, embedded traffic-light signal
  controllers, simulation state files) and empirical runtime/error tables and heatmaps for the
  synthetic traffic traces and the Tartu city IoT case study (Sections 6.1.2, 6.2.2 Tables 1–4,
  and Section 7 Table 5) are empirical computational evaluations outside the formalization scope.

## Module Structure

| Module | Paper Sections | Highlights |
|:--- |:--- |:--- |
| `Papers/arxiv_2210_17315/NetworkAssignment.lean` | Sections 2, 3.1–3.3 | `LinkArc`, `routeTravelTime`, `sensorArrivalTime`, `simultaneousDodeObjective`, `sequentialDodeObjective`, `logitRouteProb`, `sensorCrossingProb`, `measure_uniform_departure_crossing_le_toReal`, `networkAssignmentMatrix`, `expectedSensorHits`, `initialOdDemand` |
| `Papers/arxiv_2210_17315/Calibration.lean` | Sections 3.4–3.8, 6.1.2 | `firstOptObjective`, `secondOptObjective`, `stackedCalibrationMatrix`, `thirdOptObjective`, `calibratedOdDemand`, `continuous_calibratedOdDemand`, `tikhonov_tradeoff_calibratedOdDemand`, `expectedRouteTrips`, `bernoulliFramePMF`, `two_frame_arrival_bounds`, `adjustedTrafficCounts` |
| `Papers/arxiv_2210_17315/FixedPoint.lean` | Section 4, Section 6.1 synthesis | `networkDemandOperator`, `clampedFixedPointMap`, `exists_supply_demand_clamped_equilibrium`, `steffensenScalarStep_dividedDiff`, `steffensenScalarStep_affine`, `exists_steffensenScalarStep_quad_conv`, `steffensenAlgorithm`, `exists_smallGrid_end_to_end_equilibrium` |
| `Papers/arxiv_2210_17315/ErrorMetrics.lean` | Sections 5, 6.1.1, 6.2.1, 6.2.2 | `rmse`, `nrmse`, `relativeError`, `relativeError_le_hundred_mul_nrmse`, `iterationError_le_stage_error_propagation`, `smallGridDigraph`, `smallGridOdPairs`, `largeGridDigraph`, `largeGridPoiFinset`, `largeGridOdPairs` |
| `Papers/arxiv_2210_17315.lean` | Umbrella | Re-exports all four paper modules under `namespace Papers.arxiv_2210_17315` |

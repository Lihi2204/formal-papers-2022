# A Fast-Solved Model for Energy-Efficient Train Control Based on Convex Optimization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the discrete energy-efficient train control (EETC) optimization model, its
second-order cone / convex relaxation and exactness theory, the Qingdao Metro Line 11 ($N = 238$)
rolling-stock and route benchmark parameters, and the independent trajectory recalculation procedure
from `arXiv:2201.10731v1`.

## Formalization Notes

- **Title**: *A fast-solved model for energy-efficient train control based on convex optimization*
- **Author(s)**: Minling Feng, Kunpeng Wu, Shaofeng Lu
- **Source**: https://arxiv.org/abs/2201.10731 (`arXiv:2201.10731v1`)

None.

## Source & Attribution

- **Title**: *A fast-solved model for energy-efficient train control based on convex optimization*
- **Author(s)**: Minling Feng, Kunpeng Wu, Shaofeng Lu
- **Copyright**: Copyright © 2022 Minling Feng, Kunpeng Wu, Shaofeng Lu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.10731 (`arXiv:2201.10731v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations in `Papers.arxiv_2201_10731` are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) and zero `sorry`s, with no additional axioms or external
megatheorems:

1. **Discrete EETC Optimization Model & Nonconvexity (Section 2.1)**:
   - Formalizes the $N$-segment, $(N+1)$-speed-point formulation (`TrainControlProgram`,
     `IsEqualSegmentPartition`, `IsSpeedLimited`, `IsPunctual`, `IsDavisDrag`,
     `IsMechanicalEnergyBalanced`, `IsElectricalEnergyBounded`, `IsEffortBounded`,
     `IsPowerBounded`, `netElectricalEnergy`, `TrainControlProgram.IsOrigFeasible`, and
     `TrainControlProgram.IsOrigOptimal`).
   - Proves global telescoping of mechanical energy across the $N$ segments, segmentwise equality of
     the piecewise-linear traction/regenerative-braking electrical conversion epigraph at every
     global optimum, and automatic positive lower bounds $\Delta d / T \le v_i$ on segment speeds.
   - Proves the nonconvexity of each nonlinear physical constraint identified in Section 2.1
     (reciprocal-speed punctuality via strict midpoint Jensen inequality, reciprocal-speed motor
     power bounds, quadratic Davis drag, and quadratic kinetic-energy balance), as well as the
     nonconvexity of the coupled feasible set `origFeasibleSet` on the concrete 238-segment Qingdao
     Metro Line 11 benchmark (`qingdaoMetroBenchmark`), exhibiting feasible trajectories with both
     regenerative braking ($F_i < 0$) and active traction ($F_j > 0$).

2. **Convexification, Second-Order Cone Structure & Exactness Theory (Section 2.2 & Section 3.3)**:
   - Formalizes the auxiliary reciprocal-speed ($\alpha_i \ge 1 / v_i$) and squared-speed
     ($\beta_i \ge v_i^2$, $\beta_i \le V_{i,\max}^2$) relaxations, bundling the relaxed
     punctuality, Davis drag, and mechanical energy equations as explicit affine maps and proving
     exact equivalences of both nonlinear inequalities with hyperbolic / rotated and Lorentz
     second-order cone membership (`ProperCone.rotatedSecondOrderCone`,
     `ProperCone.secondOrderCone`).
   - Proves speed-limit recovery from the squared-speed bounds on positive speeds, unconditional
     convexity of `relaxedFeasibleSet` for every `TrainControlProgram N`, local-to-global
     optimality of local minimizers on `relaxedFeasibleSet`, and automatic closed-interval bounds on
     $\alpha_i$ and $v_i$.
   - Formalizes the Figure 1(b) feasible-domain enlargement and disjoint partition
     `relaxedFeasibleSet = orangeStarSet ∪ blueShadedSet`, proving that original feasible
     trajectories lift canonically into `orangeStarSet` ($\alpha_i = 1 / v_i$, $\beta_i = v_i^2$),
     that points in `blueShadedSet` violate physical feasibility whenever $N > 0$, $\Delta d > 0$,
     $M \ne 0$, and $C \ne 0$, and that any relaxed global optimum lying in `orangeStarSet` is a
     global optimum of the original nonconvex EETC problem with zero relaxation gap.
   - Formalizes the Section 3.3 relative deviation metrics for $(\alpha_i, 1 / v_i)$ and
     $(\beta_i, v_i^2)$, proving nonnegativity on `relaxedFeasibleSet` and characterizing exactness
     by vanishing relative deviations, and proves nonemptiness of both `orangeStarSet` and
     `blueShadedSet` on the 238-segment Qingdao Metro Line 11 benchmark. Theoretical conditions
     guaranteeing relaxation exactness across general route/parameter regimes are noted in Section 4
     of `arXiv:2201.10731v1` as open future work.

3. **Independent Verification Simulation Procedure & Discrepancy Analysis (Section 3.1 & Appendix C)**:
   - Formalizes `Procedure 1` (`verificationProcedureLoop`) over $(N + 1)$ candidate position-speed
     nodes $(d_k, v_k)$, proving exact equivalence between the imperative accumulator loop and
     segmentwise summation (`simTotalEnergy`, `simTotalTime`), position and kinetic-energy
     telescoping, and exact agreement between the simulator's `if 0 ≤ e₄` traction/braking step and
     the optimization model's epigraph `minSegmentElecEnergy` when $0 < \eta_t$ and
     $\eta_b \eta_t \le 1$.
   - Proves exact zero energy and running-time recalculation discrepancy on constant-speed cruising
     trajectories over uniform grids, derives exact segmentwise running-time and midpoint-vs-right
     drag-quadrature discrepancy formulas on variable-speed trajectories (explaining notes `a` and
     `b` of Table 3, including strict sign characterizations under acceleration vs. deceleration),
     and instantiates both zero-discrepancy cruising and nonzero-discrepancy variable-speed cases on
     the 238-segment Qingdao Metro Line 11 benchmark.

4. **Numerical Solver Experiments Outside Formal Scope**:
   - Empirical CPU timing benchmarks, solver tolerances, piecewise-linear node counts, and numerical
     trajectories computed by Gurobi 9.5.0 (convex SOCP and MILP) and GPOPS 4.1 (Radau
     pseudospectral method) in Section 3 and Appendices A–B are empirical computational experiments
     rather than mathematical theorems.

## Module Architecture & Source Correspondence

| Source Section (`main.tex`) | Lean Module | Key Contents |
|:--- |:--- |:--- |
| Umbrella | `Papers/arxiv_2201_10731.lean` | Public re-export of all paper modules |
| §2.1, §3 Tables 1–2 | `Papers/arxiv_2201_10731/Model.lean` | `TrainControlProgram`, physical constraints (eqs. 1–10), energy telescoping, epigraph tightness, nonconvexity theorems, Qingdao Metro Line 11 ($N = 238$) program & nonconvexity witness |
| §2.2, Fig. 1(b), §3.3 | `Papers/arxiv_2201_10731/Relaxation.lean` | Relaxed constraints (eqs. 11–17), affine & rotated-SOCP structure, unconditional convexity, local-to-global optimality, `orangeStarSet` / `blueShadedSet` partition & exactness transfer, relative deviation metrics, $N = 238$ benchmarks |
| §3.1 Table 3, Appendix C | `Papers/arxiv_2201_10731/Verification.lean` | `Procedure 1` simulator loop & totals, telescoping & epigraph equivalence, cruising zero-gap theorem, acceleration/deceleration time & drag quadrature discrepancy formulas, $N = 238$ verification |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2201_10731'
lake exe module-system 'Papers.arxiv_2201_10731'
```

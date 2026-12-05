# Formalization of *Eco-Evolutionary Dynamics of Bimatrix Games* (`arXiv:2208.13306v2`)

Lean 4 (`v4.36.0`) formalization of Longmei Shu and Feng Fu, *Eco-Evolutionary Dynamics of
Bimatrix Games* (`arXiv:2208.13306v2`, DOI `10.1098/rspa.2022.0567`).

## Formalization Notes

Source: Longmei Shu and Feng Fu, *Eco-Evolutionary Dynamics of Bimatrix Games*,
`main.tex` (`arXiv:2208.13306v2` / `arXiv:2208.13306v2`, DOI
`10.1098/rspa.2022.0567`).

### Section 3.4 (`main.tex:541-554`): Pointwise Alignment Under Continuous Periodic Variation

* **Source statement (`main.tex:541-554`)**: Assuming $a(t) > b(t) > 0$
  with periodic equilibrium threshold $a^*(t) = b(t)/a(t)$ ranging in $[p_0, p_1] \subset (0, 1)$,
  Section 3.4 proposes ensuring that a trajectory $x(t)$ remains trapped between $p_0$ and $p_1$ by
  requiring the pointwise sign-alignment inequality
  $$[x(t) - a^*(t)]\dot{a}^*(t) \ge 0, \qquad p_0 < x(t) < p_1, \quad \forall t \in \mathbb{R}$$
  (equation `\eqref{continuous}`, `main.tex:545-548`), and equivalently (after clearing the positive
  denominator $a(t)^3$)
  $$[a(t)x(t) - b(t)][b'(t)a(t) - a'(t)b(t)] \ge 0, \qquad p_0 < x(t) < p_1, \quad \forall t \in \mathbb{R}$$
  (`main.tex:552-554`).

* **Issue**: While the denominator-clearing equivalence holds verbatim
  (`Papers.arxiv_2208_13306.continuousAlignCond_div_iff`), the global pointwise alignment
  inequality `[x(t) - a^*(t)] \dot{a}^*(t) \ge 0` cannot be satisfied globally by any solution
  $x : \mathbb{R} \to \mathbb{R}$ of the continuously varying replicator ODE
  $\dot{x} = x(1-x)(a(t)x - b(t))$ whenever $a^*(t) = b(t)/a(t)$ is differentiable,
  $T$-periodic ($T > 0$), and non-constant. Indeed, writing $u(t) = x(t) - a^*(t)$, $g(t) =
  x(t)(1-x(t))a(t)$, and $E(t) = \exp(-\int_0^t g(s)\,ds)$, we have
  $\frac{d}{dt}(E(t)u(t))^2 = -2 E(t)^2 u(t)\dot{a}^*(t) \le 0$. If $u(t_0) = 0$ at some $t_0$,
  then $u(t) = 0$ for all $t \ge t_0$, forcing $\dot{a}^*(t) = 0$ on $(t_0, \infty)$ and hence
  constant $a^*$ by periodicity; otherwise $u(t)$ has constant strict sign everywhere, forcing
  $\dot{a}^*(t)$ to have constant sign everywhere and hence $a^*$ to be monotone/antitone, again
  contradicting periodic non-constancy.

* **Formal disproof and concrete counterexample**:
  * `Papers.arxiv_2208_13306.not_continuousAlign_of_periodic_nonconst` (proved under standard Lean
    axioms in `Papers/arxiv_2208_13306/ContinuousVariation.lean`): no global ODE solution can
    satisfy `∀ t, 0 ≤ (x t - b t / a t) * deriv (fun s ↦ b s / a s) t`.
  * `Papers.arxiv_2208_13306.not_continuousAlignCond_of_periodic_nonconst`: corollary ruling out
    `continuousAlignCond (fun t ↦ b t / a t) x p₀ p₁`.
  * `Papers.arxiv_2208_13306.sinusoidal_continuousAlignCond_counterexample`: concrete periodic
    witness $a(t) = 3$, $b(t) = \tfrac{3}{2} + \tfrac{1}{6}\sin t$, $T = 2\pi$, $p_0 = \tfrac{4}{9}$,
    $p_1 = \tfrac{5}{9}$, satisfying all hypotheses (`0 < b t < a t`, `2π`-periodicity, range
    `[4/9, 5/9]` with attainment of both endpoints), yet `¬ continuousAlignCond aStar x (4/9) (5/9)`
    for every global ODE solution $x$.

* **Formalization**: Periodic trapping between $p_0$ and $p_1$ itself holds unconditionally without
  requiring global phase alignment (`\eqref{continuous}`). Instead of enforcing `[x(t) - a^*(t)]
  \dot{a}^*(t) \ge 0`, reversing time on the Poincaré period map over $[p_0, p_1]$ maps $[p_0, p_1]$
  strictly into $(p_0, p_1)$ whenever $b(t)/a(t) \in [p_0, p_1] \subset (0, 1)$ strictly avoids
  each endpoint at some time, guaranteeing by the intermediate value theorem a global $T$-periodic
  solution strictly trapped in $(p_0, p_1)$:
  * `Papers.arxiv_2208_13306.exists_periodic_trapped_oneDimReplicator` (general continuous
    $T$-periodic parameters $a, b$).
  * `Papers.arxiv_2208_13306.exists_periodic_trapped_sinusoidal` (concrete $2\pi$-periodic
    solution strictly inside `(4/9, 5/9)` for $a(t) = 3$, $b(t) = \tfrac{3}{2} + \tfrac{1}{6}\sin t$).

## Source & Attribution

- **Title**: *Eco-Evolutionary Dynamics of Bimatrix Games*
- **Author(s)**: Longmei Shu, Feng Fu
- **Copyright**: Copyright © 2022 Longmei Shu, Feng Fu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.13306 (`arXiv:2208.13306v2`, pinned to `arXiv:2208.13306v2`); DOI: https://doi.org/10.1098/rspa.2022.0567; Proceedings of the Royal Society A (Rank #224)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

* **Coverage**: All mathematical definitions, equations, dynamical stability classifications,
  constants of motion, figure-defined phase-portrait trapping constructions, non-trapping and
  finite-time escape results, and concrete witnesses across Sections 2–7 of
  `main.tex` are formalized. Section 8 (`main.tex:941-953`) consists
  of qualitative biological discussion, and qualitative phase diagrams in the source figures
  (Figs. 1–12) are captured rigorously via the proved nullcline, quadrant vector-field sign,
  trapping, non-trapping, periodic loop, and equilibrium theorems.
* **Section 3.4 Repair (`## Formalization Notes`)**: In Section 3.4 (`main.tex:541-554`),
  the pointwise sign-alignment inequality `[x(t) - a^*(t)]\dot{a}^*(t) \ge 0` is proved impossible
  along any global ODE solution whenever $a^*(t) = b(t)/a(t)$ is differentiable, periodic, and
  non-constant (`not_continuousAlign_of_periodic_nonconst`, witnessed concretely by
  `sinusoidal_continuousAlignCond_counterexample`), and is replaced by the unconditional Poincaré
  period-map trapping theorem `exists_periodic_trapped_oneDimReplicator` (instantiated in
  `exists_periodic_trapped_sinusoidal`). See `## Formalization Notes`.

## Canonical Upstream Carriers

* Normal-form game payoffs, Nash equilibria, and replicator vector fields:
  `Convexity.StdSimplex ℝ (Fin 2)`, `GameTheory.IsNashEquilibrium`,
  `GameTheory.IsMixedNashEquilibrium`, `GameTheory.mixedPayoff`
  (`PaperLib.Optimization.GameTheory.NashEquilibrium`), `GameTheory.replicatorField`,
  `GameTheory.replicatorParamField` (`PaperLib.Optimization.GameTheory.ReplicatorDynamics`),
  `Matrix (Fin 2) (Fin 2) ℝ`.
* Planar equilibrium stability and linearization: `ODE.IsLyapunovStable`,
  `ODE.IsLocallyAsymptoticallyStable`, `ODE.prodMatrixCLM`,
  `ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz`,
  `ODE.not_isLyapunovStable_of_contDiffAt_det_neg`, `ODE.isPlanarCharRoot_iff_charpoly`
  (`PaperLib.Analysis.ODE.PlanarEquilibrium`).
* Piecewise ODE gluing and non-autonomous flows: `ODE.glueTwoPiece`, `ODE.periodicExtendIco`,
  `ODE.contDiff_one_periodicExtendIco`, `ODE.periodic_periodicExtendIco`
  (`PaperLib.Analysis.ODE.PiecewiseGluing`), and `ODE.nonautonomousFlow`
  (`PaperLib.MeasureTheory.OptimalTransport.TransportFlow`).

## Module Map

| File | Sections / Topics | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2208_13306.lean` | Umbrella export | Exports all 11 modules below |
| [`Model.lean`](Papers/arxiv_2208_13306/Model.lean) | Sec. 2–4: game setup, switching, replicator ODEs, symmetric 1D reduction | `bimatrix`, `bimatrixPayoff`, `isNashEquilibrium_bimatrixPayoff_iff`, `envBimatrix`, `periodicSwitch`, `twoPhaseSwitch`, `bimatrixReplicatorVec`, `oneDimReplicatorVec`, `bimatrixReplicatorVec_eq_replicatorParamField`, `oneDimReplicatorVec_eq_replicatorField`, `bimatrixReplicatorVec_transpose_diag` |
| [`OneDimModel.lean`](Papers/arxiv_2208_13306/OneDimModel.lean) | Sec. 3.1–3.3: 1D phase line, power laws, transit times, symmetric/asymmetric trapping | `oneDimReplicatorVec_eq_zero_iff`, `leftLogPotential`, `rightLogPotential`, `oneDim_sym_left_power_law`, `oneDim_sym_right_power_law`, `oneDim_asym_left_power_law`, `transitTimeLeft`, `transitTimeRight`, `exists_periodic_trapped_from_left`, `exists_periodic_trapped_from_right`, `symDwellPeriod`, `exists_sym_periodic_trapped`, `asymArrivalTime` |
| [`ContinuousVariation.lean`](Papers/arxiv_2208_13306/ContinuousVariation.lean) | Sec. 3.4: continuous variation formalization note, counterexample, periodic trapping repair | `continuousAlignCond`, `continuousAlignCond_div_iff`, `not_continuousAlign_of_periodic_nonconst`, `sinusoidal_continuousAlignCond_counterexample`, `exists_periodic_trapped_oneDimReplicator`, `exists_periodic_trapped_sinusoidal` |
| [`BimatrixPhasePortrait.lean`](Papers/arxiv_2208_13306/BimatrixPhasePortrait.lean) | Sec. 4 & 7: equilibria, mixed Nash, quadrant signs, constant of motion, oscillatory center | `partialFraction_bimatrix`, `logMotionConst`, `motionConst`, `bimatrixReplicatorVec_eq_zero_iff`, `card_bimatrixEquilibria`, `isMixedNashEquilibrium_coexist`, `pos_diagonal_bimatrix_params`, `bimatrix_coordination_quadrant_signs`, `bimatrix_coordination_stability`, `pos_diagonal_bimatrix_stability`, `oscillatory_conditions_iff`, `bimatrix_oscillatory_quadrant_signs`, `oscillatory_coexist_linear_center`, `oscillatory_coexist_isLyapunovStable` |
| [`LinearizedSaddle.lean`](Papers/arxiv_2208_13306/LinearizedSaddle.lean) | Sec. 6: saddle linearization, exact solutions, manifolds, coordinates | `saddleJacobian`, `hasFDerivAt_bimatrixReplicatorVec_coexist`, `linearSaddleSol`, `existsUnique_eq_linearSaddleSol`, `linearSaddleFlow`, `eigSlope`, `unstableManifold`, `stableManifold`, `saddleS`, `saddleU` |
| [`SwitchedSaddleLoop.lean`](Papers/arxiv_2208_13306/SwitchedSaddleLoop.lean) | Sec. 6: switched loop engine and 4-configuration partition | `IsPeriodicSwitchedLinearLoop`, `switchedLoopCurve`, `exists_isPeriodicSwitchedLinearLoop_of_antiAligned`, `IsLeftRightConfig`, `IsUpDownConfig`, `IsSharedManifoldConfig`, `IsMixedConfig`, `saddleConfig_exhaustive_partition` |
| [`QuadrilateralTrapping.lean`](Papers/arxiv_2208_13306/QuadrilateralTrapping.lean) | Sec. 5 & 6: convex quadrilateral trapping and adjacent escape | `lrTrapQuad`, `lrTrapQuadOpen`, `exists_isPeriodicSwitchedLinearLoop_lrTrapQuadOpen`, `udTrapQuad`, `udTrapQuadOpen`, `exists_isPeriodicSwitchedLinearLoop_udTrapQuadOpen`, `{blue,bottom,right,left}AdjacentRegion`, `not_exists_isPeriodicSwitchedLinearLoop_blueAdjacentRegion` |
| [`SharedManifoldTrapping.lean`](Papers/arxiv_2208_13306/SharedManifoldTrapping.lean) | Sec. 6: shared-manifold segment, strip, and triangle trapping | `flipY`, `flipTimeRev`, `mem_openSegment_of_isPeriodicSwitchedLinearLoop_sharedStable`, `exists_isPeriodicSwitchedLinearLoop_parallelSharedStable`, `sharedUnstableStripOpen`, `sharedUnstableTriOpen`, `sharedStableTriOpen`, `exists_isPeriodicSwitchedLinearLoop_of_isSharedManifoldConfig` |
| [`MixedConfigurationTrapping.lean`](Papers/arxiv_2208_13306/MixedConfigurationTrapping.lean) | Sec. 6: non-convex mixed subregions and subregion periodic loops | `mixedGreenLeftOpen`, `mixedGreenRightOpen`, `mixedRedBridgeOpen`, `mixedCombinedOpen`, `closure_mixedSubregions`, `not_convex_mixedCombinedOpen`, `exists_isPeriodicSwitchedLinearLoop_mixed{RedBridge,GreenLeft,GreenRight}Open` |
| [`NonlinearSwitchTrapping.lean`](Papers/arxiv_2208_13306/NonlinearSwitchTrapping.lean) | Sec. 3.2 & 6: nonlinear switched trapping, `C¹`/corner regularity, witnesses | `nonlinA`, `nonlinB₁`, `nonlinB₂`, `bimatrixFlow`, `nonlinear_switch_x_contDiff_y_corner`, `nonlinBenchmarkTraj_spec`, `exists_periodic_trapped_nonlinear_switch`, `exists_asym_periodic_trapped_concrete`, `joint_nonvacuity_matrix_witnesses` |
| [`ButterflyLoopClassification.lean`](Papers/arxiv_2208_13306/ButterflyLoopClassification.lean) | Sec. 6: mixed figure-8 butterfly loop and 9-case classification | `exists_figureEight_loop_canonMixed`, `exists_figureEight_loop_of_isMixedConfig`, `exists_linearTrapping_of_ne` |

# Formalization: *The smallest bimolecular mass-action system with a vertical Andronov--Hopf bifurcation*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The smallest bimolecular mass-action system with a vertical Andronov-Hopf bifurcation*
- **Author(s)**: Murad Banaji, Balázs Boros, Josef Hofbauer
- **Copyright**: Copyright © 2022 Murad Banaji, Balázs Boros, Josef Hofbauer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.06119 (`arXiv:2210.06119v1`); DOI: https://doi.org/10.1016/j.aml.2023.108671; *Applied Mathematics Letters*, 143:108671, 2023
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of the mathematical constructions, calculations, and theorems in Murad Banaji, Balázs Boros, and Josef Hofbauer, *The smallest bimolecular mass-action system with a vertical Andronov--Hopf bifurcation* (`arXiv:2210.06119v1`, `main2.tex`). All definitions and proofs are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, with all paper-specific declarations scoped inside `namespace Papers.arxiv_2210_06119`.

### Formalized Results

1. **Network Structure & Benchmark Systems** (`ReactionNetworks.lean`, `BenchmarkNetworks.lean`):
   - The three-species, seven-complex, four-reaction bimolecular mass-action network `verticalHopfNetwork` (`Z + X → 2X`, `X + Y → 2Y`, `Y + Z → 0`, `0 → 2Z`, network equation (1)), its mass-action ODE `verticalHopfField` (ODE system (2)), stoichiometric rank `3`, bimolecularity, forward invariance of `nonnegOrthant3` and `posOrthant3`, and the inflow-modified variant `verticalHopfAltNetwork` (`0 → Z`).
   - Comparison networks from Section 2: the classical two-species Lotka system (`lotkaNetwork`), the three-reaction rank-`2` Ivanova system (`ivanovaNetwork`), the five-reaction non-bimolecular rank-`2` Lotka extension (`extendedLotkaNetwork`), and the nine-reaction May--Leonard system (`mayLeonardNetwork`, the nine-reaction system).
2. **Equilibrium Uniqueness & Routh--Hurwitz Stability Trichotomies** (`EquilibriumAndStability.lean`):
   - Unique positive equilibrium `posEquilibrium κ = (√(κ_3 κ_4 / (κ_1 κ_2)), √(κ_1 κ_4 / (κ_2 κ_3)), √(κ_2 κ_4 / (κ_1 κ_3)))` in both `posOrthant3` and `nonnegOrthant3`.
   - Jacobian linearization `jacobianAtPosEquil`, cubic characteristic polynomial invariants `(a_2, a_1, a_0)`, existence of a negative real eigenvalue, `\mathrm{sgn}(a_2 a_1 - a_0) = \mathrm{sgn}(\kappa_1 - \kappa_2 - \kappa_3)`, and Routh--Hurwitz trichotomy `(a)–(c)` (`κ_1 > κ_2 + κ_3`, `κ_1 = κ_2 + κ_3` with purely imaginary roots `± i √(2 κ_2 κ_4)`, and `κ_1 < κ_2 + κ_3` with unstable right half-plane eigenvalues), plus the corresponding bifurcation analyses for the May--Leonard and extended Lotka benchmark systems.
3. **Analytic Coordinate Conjugacy, Global Semiflows & Poincaré Return Contraction** (`TransformedCoordinates.lean`, `TransformedSemiflow.lean`, `PoincareSection.lean`):
   - Real-analytic diffeomorphism `\Psi` (`coordPsi` / `coordPsiInv`, the coordinate change) between `{(x, y, z) | x > 0 ∧ y > 0}` and `ℝ³`, transforming `verticalHopfField κ` at `κ_1 = κ_2 + κ_3` into the decoupled Newtonian/Hamiltonian `(p, q)` oscillator coupled to `r` (`transformedField`, the transformed `(p, q, r)`-ODE).
   - Constant of motion `V(x, y, z)` (`lyapunovV`) and planar Hamiltonian `H(p, q)` (`hamiltonianH`), global real-analytic planar flow `\widehat{\Phi}^t` (`planarFlow`), minimal positive period `\tau_q` (`planarPeriod`, analytic on `(0, ∞)`), bounded-cylinder trapping (`exists_cylinder_trapping`), global forward real-analytic semiflows `transformedSemiflow` and `origSemiflow`, exponential vertical fiber contraction (`norm_sub_transformedSemiflow_two_le`, the flow contraction bound), Poincaré return map `poincareReturn` (the return-map contraction bound), and real-analytic fixed-point section `poincareFixedPoint` (`h(q)`).
4. **Local & Global Real-Analytic Center Manifold and Main Theorems** (`LocalCenterGraph.lean`, `PolarCenterGraph.lean`, `PolarCenterTaylor.lean`, `LocalCenterGraphZero.lean`, `CenterManifold.lean`, `MainResults.lean`):
   - Direct real-analytic local center graph construction at the origin (`exists_local_center_graph_zero`) via Morse potential coordinates, polar Fourier--Taylor synthesis, and Cauchy polydisc estimates, glued with the analytic inverse function theorem away from `0` to establish that `transformedCenterSurface κ` (`\mathcal{C}`) and `centerManifold κ = \Psi^{-1}(\mathcal{C})` (`\mathcal{M}`) are two-dimensional real-analytic submanifolds (`TauCeti.IsAnalyticSubmanifold 2`) foliated by `posEquilibrium κ` and nonconstant periodic orbits `origPeriodicOrbit κ q` (`q > 0`).
   - **Theorem 1 (`theorem_main`)**: constancy of `lyapunovV κ` along positive trajectories (`lyapunovV_origSemiflow`), exact characterization of the global stable manifold `stableManifold κ` (`tendsto_origSemiflow_posEquilibrium_iff`), and the `\omega`-limit set dichotomy (`omegaLimitSet_origSemiflow_dichotomy`) for every initial condition in `posOrthant3`.
5. **Boundary Dynamics & Closure Intersection** (`BoundaryDynamics.lean`, `MainResults.lean`):
   - Rescaled `yz`-facet ODE `yzFacetField`, explicit Gaussian density/CDF family `yzFacetSol C`, Bernoulli classification of complete nonnegative boundary solutions (`complete_nonneg_solution_yzFacetField_iff`, `unique_complete_solution_on_frontier_nonnegOrthant3`), critical product bound `y z < 2 κ_4 / κ_3` on periodic orbits (`mul_coords_one_two_lt_of_periodic`), closure complete-solution invariance (`exists_complete_solution_mem_closure`), and **Theorem 2 (`theorem_intersect_boundary`)** identifying `closure (centerManifold κ) ∩ frontier nonnegOrthant3` with `Set.range (boundaryCurve κ)`.

## Module Map

- `Papers/arxiv_2210_06119.lean` — Root umbrella importing all 13 modules below.
- `Papers/arxiv_2210_06119/ReactionNetworks.lean` — Exceptional mass-action network (1), ODE (2), stoichiometric rank, orthant invariance, and integrating-factor lemmas.
- `Papers/arxiv_2210_06119/BenchmarkNetworks.lean` — Lotka, Ivanova, extended Lotka, and nine-reaction May--Leonard comparison networks.
- `Papers/arxiv_2210_06119/EquilibriumAndStability.lean` — Positive equilibrium uniqueness, Jacobian characteristic polynomial, and Routh--Hurwitz trichotomies `(a)–(c)` for the exceptional ODE and Section 2 benchmark networks.
- `Papers/arxiv_2210_06119/TransformedCoordinates.lean` — Real-analytic diffeomorphism `\Psi`, conjugated `(p, q, r)`-ODE, constant of motion `V`, planar Hamiltonian `H`, global flow `\widehat{\Phi}`, and minimal period `\tau_q`.
- `Papers/arxiv_2210_06119/TransformedSemiflow.lean` — Bounded-cylinder trapping, global forward semiflows `\Phi^t` and `origSemiflow`, and `r`-axis stable manifold convergence.
- `Papers/arxiv_2210_06119/PoincareSection.lean` — Vertical fiber contraction, Poincaré return map `R(q, r)`, analytic fixed-point graph `h(q)`, and periodic orbits `\gamma_q`.
- `Papers/arxiv_2210_06119/LocalCenterGraph.lean` — Ambient analytic graph submanifold charts, Morse potential coordinate `W(q)`, and homogeneous trigonometric-polynomial Fourier synthesis.
- `Papers/arxiv_2210_06119/PolarCenterGraph.lean` — Polar `(W, \theta, r)` coordinate transformation and periodic operator setup near `(0, 0, 0)`.
- `Papers/arxiv_2210_06119/PolarCenterTaylor.lean` — Recursive Taylor–Fourier coefficient construction and Cauchy majorant bounds for the local center manifold near `(0, 0, 0)`.
- `Papers/arxiv_2210_06119/LocalCenterGraphZero.lean` — Local real-analytic center manifold graph `g_0(p, q)` near the origin (`exists_local_center_graph_zero`).
- `Papers/arxiv_2210_06119/CenterManifold.lean` — Global two-dimensional real-analyticity and periodic-orbit foliation of `\mathcal{C}` and `\mathcal{M} = \Psi^{-1}(\mathcal{C})`.
- `Papers/arxiv_2210_06119/BoundaryDynamics.lean` — Gaussian boundary curve, rescaled `yz`-facet Bernoulli dynamics, boundary uniqueness on `\partial\mathbb{R}^3_{\geq 0}`, and closure-intersection engine.
- `Papers/arxiv_2210_06119/MainResults.lean` — Top-level proofs of Theorem 1 (`theorem_main`) and Theorem 2 (`theorem_intersect_boundary`).

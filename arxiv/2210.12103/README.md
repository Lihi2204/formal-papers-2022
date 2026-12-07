# Almost All 9-Regular Graphs Have a Modulo-5 Orientation

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Almost All 9-Regular Graphs Have a Modulo-5 Orientation*
- **Author(s)**: Michelle Delcourt, Reaz Huq, Paweł Prałat
- **Copyright**: Copyright © 2022 Michelle Delcourt, Reaz Huq, Paweł Prałat (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2210.12103> (`arXiv:2210.12103v5`); DOI: <https://doi.org/10.37236/12513>; *The Electronic Journal of Combinatorics* 32(2) (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (<https://creativecommons.org/licenses/by/4.0/>, legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This repository formalizes the definitions, moment calculations, discrete Laplace asymptotics,
small subgraph conditioning argument, and main asymptotic almost sure theorems of
`arXiv:2210.12103` in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main Theorems

- [`Papers.arxiv_2210_12103.thm_jaegp`](Papers/arxiv_2210_12103/MainTheorems.lean) (Theorem 1.1): under the uniform
  measure `SimpleGraph.uniformPrescribedDegreeMeasure (Function.const (Fin (2 * m)) 9)` on
  simple `9`-regular graphs on `2 * m` vertices, the probability of admitting a modulo-`5`
  orientation (`SimpleGraph.HasModuloOrientation 5`) converges to `1` as $m \to \infty$.
- [`Papers.arxiv_2210_12103.tendsto_nineConfigMeasure_hasModuloPairingOrientation`](Papers/arxiv_2210_12103/MainTheorems.lean):
  under the configuration-model pairing measure `nineConfigMeasure (2 * m)` on
  `NinePairing (2 * m)`, the probability of admitting a modulo-`5` pairing orientation
  converges to `1` as $m \to \infty$.
- [`Papers.arxiv_2210_12103.tendsto_uniformRegularMeasure_nine_isEdgeConnected_eight`](Papers/arxiv_2210_12103/MainTheorems.lean):
  asymptotically almost all simple `9`-regular graphs on `2 * m` vertices are
  `8`-edge-connected (`SimpleGraph.IsEdgeConnected 8`) as $m \to \infty$.
- [`Papers.arxiv_2210_12103.thm_jaegp_eight_edge_connected`](Papers/arxiv_2210_12103/MainTheorems.lean): conditioned on
  `8`-edge-connectivity (the hypothesis class of Jaeger's modulo-orientation conjecture for
  $p = 2$), asymptotically almost all simple `9`-regular graphs on `2 * m` vertices admit a
  modulo-`5` orientation as $m \to \infty$.

## Module Map

| Paper Section / Topic | Lean Module | Key Declarations |
|---|---|---|
| Section 1 & Setup: modulo-`5` orientations, pairings, cycle counts $X_k(n)$, Jaeger's conjecture ($p = 2$), `K_{9,9}` witness | [`Definitions.lean`](Papers/arxiv_2210_12103/Definitions.lean) | `IsValidPairingOrientation`, `validOrientationCount`, `cycleCount`, `jaegerConjectureNineRegular`, `exists_nineRegular_eightEdgeConnected_moduloFive_witness` |
| Subsection 1.1: Charlier polynomials, $\mathrm{Poisson}(\lambda)$ orthogonality, and falling-factorial expansions | [`CharlierPolynomials.lean`](Papers/arxiv_2210_12103/CharlierPolynomials.lean) | `charlierPoly`, `hasSum_poisson_charlierPoly_mul`, `exists_descFactorial_poly_expansion`, `exists_sq_charlier_descFactorial_expansion` |
| Subsection 1.1: multivariate finite-tuple Poisson convergence via truncated Bonferroni | [`PoissonConvergence.lean`](Papers/arxiv_2210_12103/PoissonConvergence.lean) | `tendsto_prob_eq_of_descFactorial_moments` |
| Subsection 1.1 `(a)`–`(d)`: Wormald–Janson small subgraph conditioning theorem | [`SmallSubgraphConditioning.lean`](Papers/arxiv_2210_12103/SmallSubgraphConditioning.lean) | `tendsto_measure_pos_of_smallSubgraphConditioning` |
| Section 2, Eq. `(1)`: exact first moment $\mathbb{E}[Y(2m)]$ and Stirling asymptotic | [`FirstMoment.lean`](Papers/arxiv_2210_12103/FirstMoment.lean) | `integral_validOrientationCount_even`, `tendsto_integral_validOrientationCount_div` |
| Section 2: cycle parameters $\lambda_k, \mu_k, \delta_k$ and variance series $\sum \lambda_k \delta_k^2 = \log(9/7)$ | [`CycleParameters.lean`](Papers/arxiv_2210_12103/CycleParameters.lean) | `lambdaCycle`, `muCycle`, `deltaCycle`, `hasSum_lambdaCycle_mul_deltaCycle_sq`, `exp_tsum_lambdaCycle_mul_deltaCycle_sq` |
| Section 2: cycle tuples, dihedral orbits, and overlapping-cycle bounds | [`CycleMoments.lean`](Papers/arxiv_2210_12103/CycleMoments.lean) | `CycleTuple`, `IsConsistentCycleTuple`, `IsDisjointCycleTuple`, `card_overlapping_cycleTuple_le` |
| Section 2, Condition `(a)`: untwisted joint cycle factorial moments | [`CycleUntwistedMoments.lean`](Papers/arxiv_2210_12103/CycleUntwistedMoments.lean) | `tendsto_integral_prod_descFactorial_cycleCount` |
| Section 2, Eqs. `(674)`–`(719)`: tilted pairing-extension bounds and cyclic sink counts | [`CycleTiltedCounting.lean`](Papers/arxiv_2210_12103/CycleTiltedCounting.lean) | `sum_validOrientationCount_extending_le`, `card_cycleEdgeOrient_with_sinks`, `card_pairing_extending_flipping_disjoint_eq` |
| Section 2, Eqs. `(695)`–`(706)`: exact edge-orientation fiber sum on disjoint cycle tuples | [`CycleTiltedExact.lean`](Papers/arxiv_2210_12103/CycleTiltedExact.lean) | `sum_validOrientationCount_edgeOrient_fiber` |
| Section 2, Condition `(b)`: tilted joint cycle factorial moments | [`CycleTiltedMoments.lean`](Papers/arxiv_2210_12103/CycleTiltedMoments.lean) | `sum_validOrientationCount_disjoint_cycleTuple`, `tendsto_integral_validOrientationCount_mul_prod_descFactorial_div` |
| Section 2, Eqs. `(2)`–`(5)`: exact second moment $\mathbb{E}[Y(2m)^2]$ | [`SecondMomentExact.lean`](Papers/arxiv_2210_12103/SecondMomentExact.lean) | `sum_sq_validOrientationCount_even`, `integral_sq_validOrientationCount_even` |
| Section 2 & 3: continuous rate function $f(\mathbf{z})$ on the `9`-dimensional polytope $J$ | [`SecondMomentPolytope.lean`](Papers/arxiv_2210_12103/SecondMomentPolytope.lean) | `exponentF`, `zHat`, `exponentF_zHat`, `not_isMaxOn_of_interior_z0_zero_weight` |
| Section 3: global maximum uniqueness on $J$ | [`SecondMomentOptimization.lean`](Papers/arxiv_2210_12103/SecondMomentOptimization.lean) | `exponentF_lt_of_ne_zHat` |
| Section 3: Hessian negative definiteness, determinant, Taylor bound, and global quadratic gap | [`SecondMomentHessian.lean`](Papers/arxiv_2210_12103/SecondMomentHessian.lean) | `negHessianB_posDef`, `det_negHessianB`, `exists_pos_exponentF_le_sub_sq` |
| Section 3, Eqs. `(6)`–`(9)`: discrete Laplace asymptotic and second-moment ratio $9/7$ | [`SecondMomentAsymptotics.lean`](Papers/arxiv_2210_12103/SecondMomentAsymptotics.lean) | `tendsto_integral_sq_validOrientationCount_div`, `tendsto_second_moment_ratio` |
| Section 1 Theorem 1.1 & Section 3: main theorems and `8`-edge-connectivity transfer | [`MainTheorems.lean`](Papers/arxiv_2210_12103/MainTheorems.lean) | `tendsto_nineConfigMeasure_hasModuloPairingOrientation`, `thm_jaegp`, `tendsto_uniformRegularMeasure_nine_isEdgeConnected_eight`, `thm_jaegp_eight_edge_connected` |

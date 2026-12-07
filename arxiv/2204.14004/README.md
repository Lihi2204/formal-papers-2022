# Lean 4 Formalization: *A simple algorithm for uniform sampling on the surface of a hypersphere*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of Stefan Schnabel and Wolfhard Janke, *A simple algorithm for uniform sampling on the surface of a hypersphere* (`arXiv:2204.14004`), built on canonical `Mathlib` and `TauCeti` probability and Euclidean-geometry carriers (`EuclideanSpace ℝ (Fin n)`, `Metric.sphere`, `Metric.ball`, `TauCeti.Probability.uniformSphereMeasure`, `TauCeti.Probability.uniformBallMeasure`, `TauCeti.Probability.uniformMeasure`, `ProbabilityTheory.betaMeasure`, `TauCeti.Probability.dirichletMeasure`, `TauCeti.orderStatistic`, `TauCeti.tupleSpacings`, and `TauCeti.sphereDirection`).

All mathematical claims and both derivations of the main algorithm in Sections 1–3, together with the mathematical equivalence of the Appendix A odd-dimensional normalization (`rand_vect_basic_odd`), are proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s. A minor statement discrepancy in Section 1.1 (an extra factor of $2\pi$ in the 3D polar method) is formally disproved and amended in both standard conventions (see `## Formalization Notes`). Empirical C++ runtime benchmark plots (Section 3, Figs. 1–4) and code performance measurements (Appendix A) are empirical evaluations outside mathematical theorem scope.

## Formalization Notes

Source file: `hypersphere_sampling_2.tex` (`arXiv:2204.14004`, Stefan Schnabel and Wolfhard Janke, *A simple algorithm for uniform sampling on the surface of a hypersphere*).

### 1. Extra factor of $2\pi$ in the 3D polar method (§1.1, `hypersphere_sampling_2.tex:70-75`)

### Note

In Section 1.1 (*Polar method*, `hypersphere_sampling_2.tex:70-75`), the compiled text specifies:

- Draw $X_3 \in [-1, 1)$ and $\phi \in [0, 2\pi)$.
- Assign $X_1 := \cos(2\pi\phi)\sqrt{1 - X_3^2}$ and $X_2 := \sin(2\pi\phi)\sqrt{1 - X_3^2}$.

When $\phi$ is drawn uniformly on $[0, 2\pi)$, the argument $2\pi\phi$ ranges uniformly over $[0, 4\pi^2)$, which is not an integer multiple of $2\pi$ (since $12\pi < 4\pi^2 < 13\pi$). Consequently, the pushforward law on the unit sphere $S^2 \subset \mathbb{R}^3$ is **not** uniform: its first-coordinate expectation is
$$\mathbb{E}[X_1] = \left(\frac{1}{2}\int_{-1}^{1} \sqrt{1 - z^2}\,dz\right)\left(\frac{1}{2\pi}\int_0^{2\pi} \cos(2\pi\phi)\,d\phi\right) = \left(\frac{1}{2}\int_{-1}^{1} \sqrt{1 - z^2}\,dz\right)\frac{\sin(4\pi^2)}{4\pi^2} > 0,$$
whereas the uniform measure on $S^2$ has zero expectation in every coordinate.

### Formal Disproof and Adjusted formulations (Standard Lean Axioms)

- **Disproof of the literal statement**: `Papers.arxiv_2204_14004.polarPointUnit_uniform_two_pi_ne_uniformSphereMeasure` in `Papers/arxiv_2204_14004/SphereGeometry.lean` proves under standard Lean axioms that pushing `uniformMeasure (-1) 1 × uniformMeasure 0 (2 * Real.pi)` forward by `polarPointUnit` does not equal `TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))`.
- **Adjusted formulation 1 ($\phi \in [0, 2\pi)$ with $\cos\phi, \sin\phi$)**: `Papers.arxiv_2204_14004.map_polarPoint_uniform` in `Papers/arxiv_2204_14004/SphereGeometry.lean`.
- **Adjusted formulation 2 ($\phi \in [0, 1)$ with $\cos(2\pi\phi), \sin(2\pi\phi)$)**: `Papers.arxiv_2204_14004.map_polarPointUnit_uniform` in `Papers/arxiv_2204_14004/SphereGeometry.lean`.

### Typographical Clarifications in §2.3

Two minor notation misprints in Section 2.3 do not affect the mathematical arguments and are interpreted according to their surrounding formulas:

- `hypersphere_sampling_2.tex:193` writes $(1 - X_1^2 + \dots + X_{n-2}^2)^{1/2}$ with omitted parentheses around the sum; the intended radius is $(1 - (X_1^2 + \dots + X_{n-2}^2))^{1/2}$, matching Eq. (16) (`hypersphere_sampling_2.tex:180-189`) and $(1 - r_{n-2}^2)^{1/2}$ later in the same paragraph.
- `hypersphere_sampling_2.tex:255` writes $\xi_i^2 := S_i = \hat{a}_1^2 + \hat{b}_1^2$ with index $1$ in place of $i$; the intended definition is $S_i = \hat{a}_i^2 + \hat{b}_i^2$, matching Section 2 (`hypersphere_sampling_2.tex:110`) and Eq. (21) (`hypersphere_sampling_2.tex:257-258`).

## Source & Attribution

- **Title**: *A simple algorithm for uniform sampling on the surface of a hypersphere*
- **Author(s)**: Stefan Schnabel, Wolfhard Janke
- **Copyright**: Copyright © 2022 Stefan Schnabel, Wolfhard Janke (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.14004v1 (`arXiv:2204.14004v1`); arXiv math.NA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- `Papers/arxiv_2204_14004.lean`: Public umbrella re-exporting all modules below.
- `Papers/arxiv_2204_14004/Basic.lean`: Block/projection maps (`appendVec`, `projFirst`, `projLast`, `dropCoord`, `pairBlock`, `unpairBlock`), low-dimensional sampler maps (`polarVec`/`polarPoint`/`polarPointUnit`, `marsaglia3Vec`/`marsaglia3Point`, `marsaglia4Vec`/`marsaglia4Point`), recursive lift and recursion maps (`sphereBallLiftVec`, `sphereLiftVec`, `sphereRecursionVec`, `sphereRecursionCoeff`), and `orderStatRatioMax` with telescoping identities.
- `Papers/arxiv_2204_14004/Algorithm.lean`: Sibuya's map (`sibuyaVec`, `sibuyaPoint`), Schnabel–Janke even-sphere (`schnabelJankeEvenSphere`, `schnabelJankeEvenSpherePoint`), even-ball (`schnabelJankeEvenBall`), and odd-sphere (`schnabelJankeOddSpherePoint`, `schnabelJankeOddSphereDropFirst`) maps, algebraic cancellation and recursion identities, unit-norm and ball-membership guarantees, Appendix A scaling identity (`rand_vect_basic_odd_scale_eq`), and measurability.
- `Papers/arxiv_2204_14004/SphereGeometry.lean`: Polar decomposition of `uniformBallMeasure`, Gaussian splitting (`map_appendVec_stdGaussian`), coordinate-drop renormalization (`map_sphereDirection_dropCoord_uniformSphereMeasure`), recursive lifts (`map_sphereLiftPoint_prod`, `map_sphereBallLiftPoint_prod`), `(n+2)`-sphere projection to the `n`-ball (`map_projFirst_uniformSphereMeasure_eq_uniformBallMeasure`), inductive even-sphere recursion (`map_sphereRecursionPoint`), 3D polar method (coordinate uniformity, adjusted formulations, and literal-statement disproof), and Marsaglia's `n = 3` and `n = 4` theorems.
- `Papers/arxiv_2204_14004/OrderStatistics.lean`: Maximum of i.i.d. power-law (`Beta(a, 1)`) and uniform variables (`map_max_pi_betaMeasure`, `map_max_pi_uniformMeasure`), joint independence and marginal laws of order-statistic ratios and maximum (`map_orderStatRatioMax_pi_betaMeasure`, `map_orderStatRatioMax_pi_uniformMeasure`), rescaled uniform order statistics and Dirichlet spacings (`map_rescaledOrderStats_prod_max_uniformMeasure`, `map_rescaledSpacings_prod_max_uniformMeasure`), and sorting-permutation matching invariance (`map_permuteBySort_prod`).
- `Papers/arxiv_2204_14004/MainTheorems.lean`: Sibuya's method (`map_sibuyaPoint_uniform`), modified Sibuya's method (`map_modifiedSibuyaPoint_prod_max`, `map_modifiedSibuyaPoint_uniform`), Schnabel–Janke even-sphere theorem via both Derivation 1 (`map_schnabelJankeEvenSpherePoint_via_sibuya`) and Derivation 2 (`map_schnabelJankeEvenSpherePoint_prod_maxRadius`, `map_schnabelJankeEvenSpherePoint_from_scratch`, `map_schnabelJankeEvenSpherePoint`), even-ball variant (`map_schnabelJankeEvenBall_uniformBallMeasure`), odd-sphere samplers (`map_schnabelJankeOddSpherePoint`, `map_schnabelJankeOddSphereDropFirst`), general-`n` ball sampling via `(n + 2)`-sphere projection (`map_projFirst_schnabelJankeEvenSpherePoint`, `map_projFirst_schnabelJankeOddSpherePoint`), and disk rejection acceptance probability `π / 4`, conditioning equivalence, and expected random-number ratio `4 / π`.

## Correspondence with the Source Paper

| Paper Section / Formula | Lean Declaration (`Papers.arxiv_2204_14004.*`) | Module |
|---|---|---|
| §1.1 Uniform coordinate on $S^2$ | `map_eval_uniformSphereMeasure_three` | `SphereGeometry` |
| §1.1 Polar method (literal disproof & repairs, Eqs. 1–2) | `polarPointUnit_uniform_two_pi_ne_uniformSphereMeasure`, `map_polarPoint_uniform`, `map_polarPointUnit_uniform` | `SphereGeometry` |
| §1.2 Disk polar decomposition & Marsaglia $n = 3$ (Eqs. 3–5) | `map_sphereDirection_prod_sq_norm_uniformBallMeasure_two`, `map_marsaglia3Point_uniformBallMeasure` | `SphereGeometry` |
| §1.3 Marsaglia $n = 4$ (Eqs. 6–7) | `map_marsaglia4Point_uniformBallMeasure` | `SphereGeometry` |
| §2 Even-sphere sampler (Eqs. 8–10) | `map_schnabelJankeEvenSpherePoint`, `norm_schnabelJankeEvenSphere_eq_one` | `MainTheorems`, `Algorithm` |
| §2 Odd-sphere sampler (L125) & Appendix A (`rand_vect_basic_odd`) | `map_schnabelJankeOddSpherePoint`, `map_schnabelJankeOddSphereDropFirst`, `rand_vect_basic_odd_scale_eq` | `MainTheorems`, `Algorithm` |
| §2 Even-ball variant (Eq. 11) & general-$n$ ball projection (L132) | `map_schnabelJankeEvenBall_uniformBallMeasure`, `map_projFirst_schnabelJankeEvenSpherePoint`, `map_projFirst_schnabelJankeOddSpherePoint` | `MainTheorems` |
| §2.1 Sibuya's method (Eqs. 12–13) | `map_sibuyaPoint_uniform`, `map_dirichletSphere_uniform` | `MainTheorems` |
| §2.2 Modified Sibuya & Derivation 1 (Eq. 14) | `map_rescaledSpacings_prod_max_uniformMeasure`, `map_modifiedSibuyaPoint_prod_max`, `map_schnabelJankeEvenSpherePoint_via_sibuya` | `OrderStatistics`, `MainTheorems` |
| §2.3 Projection $S_{d+2} \to B_d$, lift, & recursion (Eqs. 15–17) | `map_projFirst_uniformSphereMeasure_eq_uniformBallMeasure`, `map_sphereBallLiftPoint_prod`, `map_sphereLiftPoint_prod`, `map_sphereRecursionPoint` | `SphereGeometry` |
| §2.3 Power-law max & order-stat ratios (L205–207) | `map_max_pi_betaMeasure`, `map_orderStatRatioMax_pi_betaMeasure`, `map_permuteBySort_prod` | `OrderStatistics` |
| §2.3 Derivation 2 & ball scaling (Eqs. 18–21, L262) | `schnabelJankeEvenSphere_eq_recursion`, `map_schnabelJankeEvenSpherePoint_prod_maxRadius`, `map_schnabelJankeEvenSpherePoint_from_scratch` | `Algorithm`, `MainTheorems` |
| §1 & §3 Disk rejection probability $\pi/4$ & ratio $4/\pi$ (L267) | `unitSquareMeasure_ball_eq`, `cond_unitSquareMeasure_ball_eq_uniformBallMeasure`, `expected_random_numbers_ratio_disk_rejection` | `MainTheorems` |

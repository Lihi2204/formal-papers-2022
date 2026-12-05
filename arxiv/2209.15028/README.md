# Formalization of *"A smooth variational principle on Wasserstein space"* (`arXiv:2209.15028`)

## Source & Attribution

- **Title**: *A smooth variational principle on Wasserstein space*
- **Author(s)**: Erhan Bayraktar, Ibrahim Ekren, Xin Zhang
- **Copyright**: Copyright © 2023 Erhan Bayraktar, Ibrahim Ekren, Xin Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.15028 (`arXiv:2209.15028`); DOI: https://doi.org/10.1090/proc/16466; Proceedings of the American Mathematical Society
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Overview

This directory provides a `sorry`-free Lean 4 formalization of every compiled definition, lemma, proposition, and proof in `main.tex` (`arXiv:2209.15028`). All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without external axioms. The metric Borwein–Preiss variational principle (`exists_borwein_preiss_metric_sq`, citing Borwein–Zhu *Techniques of Variational Analysis*, Theorem 2.5.2) is also proved constructively in `BorweinPreiss.lean` under standard Lean axioms.

All declarations live strictly inside `namespace Papers.arxiv_2209_15028` and are built directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:
- $\mathcal{P}_2(\mathbb{R}^k)$ is realized via `TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin k))`;
- uniform spherical integration on $\mathcal{S}^{k-1}$ uses `TauCeti.Probability.uniformSphereMeasure` and `MeasureTheory.integral_abs_inner_rpow_uniformSphereMeasure`;
- isotropic Gaussian laws and convolutions use `TauCeti.Probability.gaussianWassersteinLaw` and `ProbabilityTheory.gaussianReal`;
- Lions $L$-differentiability uses `MeasureTheory.HasLionsDerivAt` (`PaperLib.MeasureTheory.OptimalTransport.LionsDerivative`).

The formalization covers all dimensions $k \in \mathbb{N}$ and records a concrete non-vacuity witness on $[0, 1] \times \mathcal{P}_2(\mathbb{R}^2)$ (`exists_smooth_variational_principle_witness`). Two compiling counterexamples in `VariationalPrinciple.lean` address an unscaled second-moment transfer factor in the proof of Proposition 2.1 (see [Formalization Notes](#formalization-notes)), whose sharp repair in `BorweinPreiss.lean` preserves Proposition 2.1 verbatim.

## Formalization Notes

### 1. Second-Moment Transfer Factor in the Proof of Proposition 2.1

- **Compiled location**: `main.tex`, Section 2, proof of Proposition 2.1, lines 487 and 489 (`arXiv:2209.15028`).
- **Compiled text**: With $W_2(\mu, \nu)^2 := \inf_{\pi \in \Pi(\mu, \nu)} \int \frac{1}{2}|x - y|^2 \, \pi(dx, dy)$ (, line 218) and $\kappa = \frac{1}{k}$ (, line 411), line 487 writes for all $\mu, \nu \in \mathcal{P}_2(\mathbb{R}^k)$ that
  $$\kappa \int |y|^2 \, \nu(dx) = \int d\theta \int |y|^2 \, \nu_\theta(dx) \le \int |x|^2 \, \mu(dy) + SW_2(\mu, \nu)^2,$$
  and line 489 substitutes $\nu = \mu_n^\sigma$ and $\mu = \tilde{\mu}^\sigma$ ($\sigma = 1/\delta$) together with part (i) to write
  $$\kappa \int |y|^2 \, \mu_n^\sigma \le \int |x|^2 \, \tilde{\mu}^\sigma(dx) + \frac{\lambda}{2^n \delta^2}.$$
- **Mathematical note**: Even after correcting the swapped dummy integration variables ($\nu(dy)$ and $\mu(dx)$), the unscaled inequality at lines 487 and 489 can fail because $y^2 \le 2x^2 + 2|x - y|^2$ introduces a factor of $2$ on $x^2$ and a factor of $2 \cdot 2 = 4$ on the half-squared Wasserstein cost $\frac{1}{2}|x - y|^2$ from  (whereas $y^2 \le x^2 + \frac{1}{2}|x - y|^2$ fails e.g. when $x = 0$, $y = 1$). Passing from $\int |x|^2 \, \tilde{\mu}^\sigma(dx)$ to $\int |x|^2 \, \tilde{\mu}(dx)$ in line 491 also adds $k \sigma^2 = k / \delta^2$ (`integral_norm_sq_gaussianConv`), which is absorbed into the constant $C$ on lines 491–493.
- **Lean counterexamples**: Both counterexamples are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in [`VariationalPrinciple.lean`](Papers/arxiv_2209_15028/VariationalPrinciple.lean):
  - `Papers.arxiv_2209_15028.errata_secondMoment_transfer_counterexample`: for $k = 1$ ($\kappa = 1$), $\mu = \delta_0$, and $\nu = \delta_1$,
    $$\kappa \int |y|^2 \, \nu(dy) = 1 > \frac{1}{2} \ge \int |x|^2 \, \mu(dx) + SW_2(\mu, \nu)^2.$$
  - `Papers.arxiv_2209_15028.errata_secondMoment_transfer_gaussianConv_counterexample`: for $k = 1$, $\sigma = 1$ ($\delta = 1$), $\tilde{\mu} = \delta_0$, $\mu_n = \delta_4$, and $\lambda = 8$, condition (i) of Proposition 2.1 holds ($\rho_1((0, \tilde{\mu}), (0, \mu_n)) \le 8 = \lambda / (2^0 \delta^2)$), while
    $$\kappa \int |y|^2 \, \mu_n^\sigma(dy) = 17 > 9 = \int |x|^2 \, \tilde{\mu}^\sigma(dx) + \frac{\lambda}{2^0 \delta^2}.$$
- **Sharp repair**: In [`BorweinPreiss.lean`](Papers/arxiv_2209_15028/BorweinPreiss.lean), `Papers.arxiv_2209_15028.sphereConstant_mul_integral_norm_sq_le` establishes the sharp corrected inequality under :
  $$\kappa \int_{\mathbb{R}^k} |y|^2 \, d\nu(y) \le 2 \int_{\mathbb{R}^k} |x|^2 \, d\mu(x) + 4 SW_2(\mu, \nu)^2$$
  (using $y^2 \le 2x^2 + 2(x - y)^2$ on each 1D optimal quantile coupling and $\kappa \le 1$). Combining this with the exact Gaussian convolution second-moment identity `Papers.arxiv_2209_15028.integral_norm_sq_gaussianConv` ($\int |x|^2 \, d\mu^\sigma(x) = \int |x|^2 \, d\mu(x) + k \sigma^2$) yields the uniform bound `regSlicedWassersteinSq_of_gauge_le` and preserves Proposition 2.1 (`Papers.arxiv_2209_15028.smooth_variational_principle_wasserstein`) intact with an explicit existential constant $C > 0$.

### 2. Minor Notational Clarifications

- **Vector codomain in Definition 1.1 (`main.tex`, lines 222–234)**: The text writes $L^2(\Omega, \mathcal{P}, \mathbb{P}; \mathbb{R})$ and $D_\mu u : \mathcal{P}_2(\mathbb{R}^k) \times \mathbb{R}^k \to \mathbb{R}$ where $\mathbb{R}^k$-valued random variables and derivatives are intended, and characterizes $L$-differentiability using a fixed atomless probability space. The Lean formalization models $D_\mu u : \mathcal{P}_2(\mathbb{R}^k) \times \mathbb{R}^k \to \mathbb{R}^k$ via `MeasureTheory.HasLionsDerivAt` (`PaperLib.MeasureTheory.OptimalTransport.LionsDerivative`) and proves differentiability over all probability spaces (`Papers.arxiv_2209_15028.IsLDifferentiableAt`, `Papers.arxiv_2209_15028.IsLDifferentiable`).
- **Dimension symbol in  (`main.tex`, line 421)**: The sphere $\mathcal{S}^{K-1}$ in line 421 denotes $\mathcal{S}^{k-1}$.

## Module Architecture

| Module | Mathematical Role |
| :--- | :--- |
| [`Papers.arxiv_2209_15028`](Papers/arxiv_2209_15028/) | Top-level entry module re-exporting all 10 submodules |
| [`Defs`](Papers/arxiv_2209_15028/Defs.lean) | $\mathcal{P}_2(\mathbb{R}^k)$, half-squared $W_2$ cost (`eq:wasdist`), spherical projections $P_\theta$ and $\mu_\theta$, $SW_2$, Gaussian convolution $\mu^\sigma$, $SW_2^\sigma$, isotropic constant $\kappa$ (`eq:kappa`), parabolic gauge $\rho_\sigma$, and $L$-differentiability (Definition 1.1) |
| [`Topology`](Papers/arxiv_2209_15028/Topology.lean) | Equivalence of $(\mathcal{P}_2(\mathbb{R}^k), SW_2^\sigma)$ and $(\mathcal{P}_2(\mathbb{R}^k), W_2)$, completeness and homeomorphism (`lem:1`), and the complete product space `TimeWassersteinSpace` |
| [`QuantileTransport`](Papers/arxiv_2209_15028/QuantileTransport.lean) | 1D quantile transport map $T^\sigma_\theta$, optimal realization of $W_2(\mu^\sigma_\theta, \nu^\sigma_\theta)^2$, directional and spherical-average Lions derivative fields, and quadratic $L^2(\mu)$ moment estimate (`eq:firstbound`) |
| [`OptimalCouplingStability`](Papers/arxiv_2209_15028/OptimalCouplingStability.lean) | 1D $W_2$-stability of quantile optimal couplings and $L^2$ measurability bounds for the Fréchet expansion |
| [`FirstDerivative`](Papers/arxiv_2209_15028/FirstDerivative.lean) | Fréchet $L$-differentiability of directional (`eq:dertheta`) and sliced (`eq:Dmusw`) regularized Wasserstein distances (`lem:2`) |
| [`FirstDerivativeContinuity`](Papers/arxiv_2209_15028/FirstDerivativeContinuity.lean) | Joint continuity of $(\mu, x) \mapsto D_\mu SW_2^\sigma(\mu, \nu)^2(x)$ and global `IsLDifferentiable` regularity (`lem:2`, Definition 1.1) |
| [`QuantileDerivative`](Papers/arxiv_2209_15028/QuantileDerivative.lean) | $C^1$ regularity of $T^\sigma_\theta$ for $\sigma > 0$, Stein integration-by-parts identity, uniform Gaussian-smoothed moment bounds, and directional mixed derivative $D^2_{x\mu}$ |
| [`SecondDerivative`](Papers/arxiv_2209_15028/SecondDerivative.lean) | Spatial Fréchet differentiability of $D_\mu SW_2^\sigma(\mu, \nu)^2$ (`eq:Dmxusw`), matrix representation, $L^1(\mu)$ operator-norm bound (`eq:secondbound`), and uniform ball bounds (`lem:3`) |
| [`BorweinPreiss`](Papers/arxiv_2209_15028/BorweinPreiss.lean) | Metric Borwein–Preiss variational principle with squared-distance weights, repaired second-moment transfer bound, and Gaussian convolution second-moment identity |
| [`VariationalPrinciple`](Papers/arxiv_2209_15028/VariationalPrinciple.lean) | Gauge perturbation $\phi_\delta$ (`eq:smooth`), time/measure/mixed regularity and moment estimates, main smooth variational principle (`prop:main`), non-vacuity witness, and second-moment transfer counterexamples |

## Source-to-Lean Correspondence

| Compiled source reference | Main Lean declaration(s) |
| :--- | :--- |
| Section 1.1, `eq:wasdist` (line 217) | `wassersteinSq`, `wassersteinSq_eq_sInf_coupling` |
| Section 1.1, Definition 1.1 (line 232) | `IsLDifferentiableAt`, `IsLDifferentiable` |
| Section 2, sliced & regularized $W_2$ (lines 244–254) | `projMap`, `projMeasure`, `slicedWassersteinDist`, `gaussianConv`, `toMeasure_projMeasure_gaussianConv`, `regSlicedWassersteinDist` |
| Section 2, Lemma 2.1 / `lem:1` (line 256) | `RegSlicedWassersteinSpace.instCompleteSpace`, `RegSlicedWassersteinSpace.homeomorphP2` |
| Section 2, quantile transport map (lines 286–288) | `quantileTransportMap1D`, `quantileTransportMap`, `wassersteinSq_projMeasure_eq_integral_quantileTransportMap` |
| Section 2, Lemma 2.2 / `lem:2`, `eq:dertheta`, `eq:Dmusw`, `eq:firstbound` (lines 291–302, 308) | `hasLionsDerivAt_projWassersteinSq_of_nonneg`, `hasLionsDerivAt_regSlicedWassersteinSq_of_nonneg`, `isLDifferentiable_regSlicedWassersteinSq`, `integral_norm_sq_lDerivRegSlicedWassersteinSq_le` |
| Section 2, `eq:kappa` (line 411) | `sphereConstant`, `integral_inner_sq_sphereMeasure`, `integral_sphere_mul_eq_sphereConstant_mul_one`, `integral_smulRight_innerSL_sphereMeasure` |
| Section 2, Lemma 2.3 / `lem:3`, `eq:Dmxusw`, `eq:secondbound` (lines 418–424) | `mixedDerivRegSlicedWassersteinSq`, `hasFDerivAt_lDerivRegSlicedWassersteinSq`, `integral_norm_mixedDerivRegSlicedWassersteinSq_le` |
| Section 2, gauge $\rho_\sigma$ (line 450) | `gaugeFunc`, `TimeWassersteinSpace`, `TimeWassersteinSpace.dist_sq_eq_gaugeFunc` |
| Section 2, Proposition 2.1 / `prop:main`, `eq:smooth` (lines 454–481) | `phiGauge`, `smooth_variational_principle_wasserstein`, `exists_smooth_variational_principle_witness` |

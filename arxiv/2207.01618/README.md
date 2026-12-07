# Interpolating Location Data with Brownian Motion (`arXiv:2207.01618v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

* **Authors**: Ludo Dekker, Kerim Đelić, Maarten van Dijk, Sven Holtrop, Noah Keuper,
  Lizanne van der Laan, Tess van Leeuwen, Caspar Meijs, Hanneke Schroten, and Lisanne van Wijk
* **Title**: *Interpolating Location Data with Brownian Motion*
* **Source**: [`arXiv:2207.01618v1`](https://arxiv.org/abs/2207.01618)
  (`cbs_project.tex`)

## Scope and Overview

This directory contains the Lean 4 formalization of the mathematical theory developed in
`arXiv:2207.01618v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
with all declarations placed inside `namespace Papers.arxiv_2207_01618`:

* **Section 3 and Appendix A**: sums and
  differences of independent 1D Gaussian random variables (Proposition A.1), the isotropic
  bivariate normal density and joint law of independent 1D Gaussians (Definition A.2,
  Proposition A.3), 1D Brownian motion and diffusive scaling (Definition A.4, Section 3.1), the 1D
  Brownian bridge and stationary Gaussian increment distributions (Proposition A.5, Section 3.2),
  and the Rayleigh and Rice distributions together with their mean formulas in terms of the
  half-order Laguerre function $L_{1/2}$ and modified Bessel functions $I_0, I_1$
  (Definitions A.6–A.7).
* **Sections 3.2 and 4.1 (Brownian Bridge Model and Expected Path Length)**: standard and general
  2D Brownian bridges on $[0, T]$ with diffusion parameter $\sigma_m$ and endpoint displacement
  $d \in \mathbb{R}^2$ (Equations (1)–(2)), discretized path length $\ell^n(Z)$ on general and
  uniform grids (Section 4.1.1), the expected path length formula (Equation (4)) and its asymptotic
  equivalence via Equation (5) (Section 4.1.2–4.1.3), a counterexample and repair for the
  intermediate distributional equality in Equation (3) (see [Formalization Notes](#formalization-notes)), and all
  limiting properties of $f(\sigma_m, T, d, n)$ with respect to $\sigma_m$, $T$, $n$, and $d$
  (Section 4.1.3).
* **Section 4.2 (Maximum Likelihood Estimation of the Diffusion Coefficient)**: the midpoint
  observation densities $f_k(z_{2k+1})$ across $m$ independent Brownian bridge segments, the joint
  likelihood function $L(\sigma_m \mid (z_0, t_0), \dots, (z_{2m}, t_{2m}))$ (Equation (6)), the
  closed-form maximum likelihood variance estimator $\hat{\sigma}_m^2$, and the global likelihood
  optimality theorem proving that $\hat{\sigma}_m = \sqrt{\hat{\sigma}_m^2}$ maximizes the
  likelihood over all $\sigma_m \in \mathbb{R}$.
* **Sections 4.3, 5.2, and 6.1 (Radius of Gyration and Gap Path-Length Estimator)**: the center of
  gravity $z_c$, the Radius of Gyration $\mathrm{RoG}$ (Equation (7)), the Steiner /
  Huygens–König decomposition and center-of-gravity optimality, translation invariance, the relative
  Radius-of-Gyration estimation error (Section 5.2), and the gap path-length estimator $\hat{L}$
  with its straight-line lower bound $\|d\| \le \hat{L}$ (Section 6.1).
* **Simulation and Discussion Sections**: Sections 1–2 (CBS travel survey background and
  experimental design), Section 5 (simulation results, Figures 6–9, Tables 1–2), Sections 6.2–6.3
  (discussion of experimental results and limitations), Section 7 (conclusion and outlook), and
  Appendix B (synthetic data-generating processes: discrete Brownian motion, fixed velocity random
  walk, angular random walk, random walk with internal state, and run-and-tumble) report numerical
  simulation experiments rather than further theorems; the mathematical estimators and error
  metrics evaluated in those sections (`expectedPathLengthFun`, `gapPathLengthEstimator`,
  `diffusionVarianceMLE`, `radiusOfGyration`, `rogRelativeError`) are formalized in
  `LimitsAndEstimation.lean`.

## Module Structure

| Paper Section | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Appendix A, Prop. A.1, Def. A.2, Prop. A.3 | `Papers/arxiv_2207_01618/Background.lean` | `hasLaw_add_indep_gaussianReal`, `hasLaw_sub_indep_gaussianReal`, `isotropicBivariateNormalPDF`, `isotropicBivariateNormalPDF_eq_multivariateGaussianPDFReal`, `bivariateNormalPDF_product_eq_isotropic`, `hasLaw_pair_indep_gaussianReal_isotropic` |
| Section 3.1–3.2, Appendix A, Def. A.4, Prop. A.5 | `Papers/arxiv_2207_01618/Background.lean` | `rescaledBrownian`, `hasLaw_rescaledBrownian_sub`, `isBrownianReal_rescaledBrownian`, `brownianBridge1D_chord_decomp`, `hasLaw_brownianBridge1D_eval`, `hasLaw_brownianBridge1D_sub`, `identDistrib_brownianBridge1D_sub` |
| Appendix A, Def. A.6–A.7 & Section 4.1.3, Eq. (5) | `Papers/arxiv_2207_01618/RiceLaguerre.lean` | `laguerreHalf`, `laguerreHalf_neg_eq_besselI`, `laguerreHalf_eq_besselI`, `tendsto_sqrt_pi_div_two_mul_laguerreHalf`, `ricePDFReal`, `riceMeasure`, `hasLaw_sqrt_sq_add_sq_rayleigh`, `expectation_sqrt_sq_add_sq_rayleigh`, `hasLaw_norm_multivariateGaussian_rice`, `integral_id_riceMeasure`, `expectation_norm_multivariateGaussian_rice_params` |
| Sections 3.2 & 4.1, Eq. (1)–(4) | `Papers/arxiv_2207_01618/BrownianBridgeModel.lean` | `stdBrownianBridge2D`, `bridgeMean`, `bridgeVar`, `generalBrownianBridge2D`, `hasLaw_generalBrownianBridge2D_sub`, `identDistrib_generalBrownianBridge2D_sub`, `discretePathLength`, `uniformDiscretePathLength`, `hasLaw_norm_nsmul_generalBrownianBridge2D_rice`, `expectation_uniformDiscretePathLength`, `norm_le_expectation_uniformDiscretePathLength`, `exists_counterexample_eq_discpathlength` |
| Section 4.1.3 & Section 6.1 | `Papers/arxiv_2207_01618/LimitsAndEstimation.lean` | `expectedPathLengthFun`, `norm_le_expectedPathLengthFun`, `expectedPathLengthFun_zero_dist`, `tendsto_expectedPathLengthFun_sigma_zero`, `tendsto_expectedPathLengthFun_sigma_atTop`, `tendsto_expectedPathLengthFun_horizon_zero`, `tendsto_expectedPathLengthFun_horizon_atTop`, `tendsto_expectedPathLengthFun_steps_one`, `tendsto_expectedPathLengthFun_steps_atTop`, `tendsto_expectedPathLengthFun_nat_steps_atTop`, `tendsto_expectedPathLengthFun_dist_atTop`, `tendsto_expectedPathLengthFun_dist_zero`, `gapPathLengthEstimator`, `norm_le_gapPathLengthEstimator` |
| Section 4.2, Eq. (6) | `Papers/arxiv_2207_01618/LimitsAndEstimation.lean` | `bridgeSegmentHorizon`, `bridgeSegmentDisp`, `bridgeSegmentMean`, `bridgeSegmentVar`, `bridgeObsPDF`, `diffusionLikelihood`, `diffusionVarianceMLE`, `diffusionLikelihood_eq_prod_mul_exp`, `diffusionLikelihood_le_at_sqrt_mle` |
| Section 4.3, Eq. (7) & Section 5.2 | `Papers/arxiv_2207_01618/LimitsAndEstimation.lean` | `pathCenter`, `radiusOfGyration`, `mean_sq_dist_eq_radiusOfGyration_sq_add`, `radiusOfGyration_le_sqrt_mean_sq_dist`, `radiusOfGyration_add_const`, `rogRelativeError`, `rogRelativeError_eq_one_iff`, `rogRelativeError_lt_one_iff`, `one_lt_rogRelativeError_iff` |

## Formalization Notes

This section records the mathematical discrepancies and explicit domain/independence conditions
addressed while formalizing *Interpolating Location Data with Brownian Motion* (`arXiv:2207.01618v1`,
`cbs_project.tex`) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

---

### 1. Section 4.1.2, Equation (3) — Equality in Expectation vs. Equality in Distribution for the Sum of Step Lengths

* **Source location**: `cbs_project.tex` (`arXiv:2207.01618v1`),
  Section 4.1.2 (*Distribution and Results*), lines 338–356, Equations (3)–(4).
* **Source statement**: For a uniform discretization $t_k = \frac{k}{n} T$ ($k = 0, \dots, n$) of a
  2D Brownian bridge $Z_t$ on $[0, T]$ with diffusion parameter $\sigma_m > 0$ and endpoint
  displacement $d \in \mathbb{R}^2$, the paper notes that each increment $Z_{t_k} - Z_{t_{k-1}}$ has
  the same distribution as $Z_{T/n}$ and then writes Equation (3) (`cbs_project.tex:344`):
  $$\ell^n(Z) \sim \sum_{k=1}^n \|Z_{T/n}\| = n \|Z_{T/n}\| = \|n Z_{T/n}\|,$$
  concluding (`cbs_project.tex:350–353`) that $\ell^n(Z) \sim \|n Z_{T/n}\|$ has the Rice
  distribution with parameters $A = \|d\|$ and $B = \sigma_m^2 T (n - 1)$, before taking expectations
  to obtain Equation (4) (`cbs_project.tex:355–356`):
  $$\mathbb{E}[\ell^n(Z)] = \sigma_m \sqrt{T(n - 1)} \sqrt{\frac{\pi}{2}} \, L_{\frac{1}{2}}\!\left(-\frac{\|d\|^2}{2 \sigma_m^2 T(n - 1)}\right).$$
* **Mathematical discrepancy**: Because the $n$ step increments $Z(t_k) - Z(t_{k-1})$ are identically
  distributed, linearity of expectation yields
  $$\mathbb{E}[\ell^n(Z)] = \sum_{k=1}^n \mathbb{E}[\|Z(t_k) - Z(t_{k-1})\|] = n \mathbb{E}[\|Z(T/n)\|] = \mathbb{E}[n \|Z(T/n)\|],$$
  so the expected path length formula in Equation (4) holds as stated. However, the intermediate
  equality in distribution $\ell^n(Z) \stackrel{d}{=} n \|Z(T/n)\|$ in Equation (3) does not hold in
  general: a sum of $n$ dependent identically distributed non-negative random variables need not
  have the same probability distribution as $n$ times a single summand.

  Concretely, for $n = 2$ and any non-zero endpoint displacement $d \neq 0$, the bridge endpoints
  satisfy $Z(0) = 0$ and $Z(T) = d$ almost surely, so by the triangle inequality
  $$\ell^2(Z) = \|Z(T/2) - Z(0)\| + \|Z(T) - Z(T/2)\| \ge \|Z(T) - Z(0)\| = \|d\| > 0$$
  almost surely, which implies $\mathbb{P}(\ell^2(Z) < \|d\|) = 0$. On the other hand,
  $2 \|Z(T/2)\| \sim \mathrm{Rice}(\|d\|, \sigma_m \sqrt{T})$ has a strictly positive variance
  parameter $\sigma_m^2 T > 0$ and therefore assigns strictly positive probability to the interval
  $(0, \|d\|)$.
* **Formalized counterexample**: In `Papers/arxiv_2207_01618/BrownianBridgeModel.lean`:
  * `Papers.arxiv_2207_01618.riceMeasure_Iio_pos`: proves that for any $A > 0$ and $\sigma > 0$,
    the Rice distribution $\mathrm{Rice}(A, \sigma)$ assigns strictly positive measure to
    $(-\infty, A)$.
  * `Papers.arxiv_2207_01618.not_hasLaw_uniformDiscretePathLength_two_riceMeasure_of_ne_zero`:
    proves that for any $\sigma_m > 0$, $T > 0$, and $d \neq 0$, the 2-step discrete path length
    $\ell^2(Z)$ does not follow $\mathrm{Rice}(\|d\|, \sigma_m \sqrt{T})$.
  * `Papers.arxiv_2207_01618.not_identDistrib_uniformDiscretePathLength_two_of_ne_zero`: proves
    that for any $\sigma_m > 0$, $T > 0$, and $d \neq 0$, $\ell^2(Z)$ is not identically distributed
    with $2 \|Z(T/2)\|$.
  * `Papers.arxiv_2207_01618.exists_counterexample_eq_discpathlength`: instantiates the
    counterexample on the canonical 2D Wiener space `ProbabilityTheory.piGluedWienerMeasure` with
    two independent standard Brownian motions `ProbabilityTheory.piGluedWienerProcess`.
* **Formalized repaired statements**: In `Papers/arxiv_2207_01618/BrownianBridgeModel.lean`:
  * `Papers.arxiv_2207_01618.identDistrib_generalBrownianBridge2D_sub` and
    `Papers.arxiv_2207_01618.identDistrib_norm_generalBrownianBridge2D_sub`: each individual step
    increment $Z(t_k) - Z(t_{k-1})$ and step length $\|Z(t_k) - Z(t_{k-1})\|$ has the same
    distribution as $Z(t_k - t_{k-1})$ and $\|Z(t_k - t_{k-1})\|$, respectively.
  * `Papers.arxiv_2207_01618.hasLaw_norm_nsmul_generalBrownianBridge2D_rice`: the rescaled single
    step norm $\|n \cdot Z(T/n)\|$ has the Rice distribution
    $\mathrm{Rice}(\|d\|, \sigma_m \sqrt{T(n - 1)})$.
  * `Papers.arxiv_2207_01618.expectation_uniformDiscretePathLength_eq_expectation_norm_nsmul` and
    `Papers.arxiv_2207_01618.expectation_uniformDiscretePathLength`: by linearity of expectation,
    $\mathbb{E}[\ell^n(Z)] = \mathbb{E}[\|n \cdot Z(T/n)\|]$, establishing Equation (4) under standard Lean axioms.
  * In the special case $n = 2$ and $d = 0$ (round-trip bridge), $Z(T) = 0$ almost surely implies
    $\ell^2(Z) = 2 \|Z(T/2)\|$ almost surely, so the distributional identity does hold in that case
    (`Papers.arxiv_2207_01618.hasLaw_uniformDiscretePathLength_two_zero_dist`).

---

### 2. Section 4.2, Equation (6) — Off-by-One Product Indexing in the Diffusion Likelihood

* **Source location**: `cbs_project.tex` (`arXiv:2207.01618v1`), Section 4.2, lines 404 and 422–424,
  Equation (6).
* **Source discrepancy & repair**: Given $2m + 1$ observations $(z_0, t_0), (z_1, t_1), \dots, (z_{2m}, t_{2m})$,
  there are $m$ Brownian bridge segments $[t_{2k}, t_{2k+2}]$ ($k = 0, \dots, m - 1$) with odd
  midpoint observations $z_{2k+1}$ (consistent with Figure 1 at `cbs_project.tex:128–133`, which
  uses $7$ points $z_0, \dots, z_6$ and $3$ bridges for $z_1, z_3, z_5$). Equation (6)
  (`cbs_project.tex:423`) writes the product upper limit as $\prod_{k=0}^{n} f_k(z_{2k+1})$ for
  $2n+1$ points, which would reference $z_{2n+1}$ and $z_{2n+2}$ out of bounds at $k = n$.
  `Papers.arxiv_2207_01618.diffusionLikelihood` (`LimitsAndEstimation.lean`) indexes the product over
  `Finset.range m` ($k = 0, \dots, m - 1$), and `diffusionLikelihood_le_at_sqrt_mle` proves global
  optimality of $\hat{\sigma}_m = \sqrt{\hat{\sigma}_m^2}$ under strict segment time ordering
  `t (2 * k) < t (2 * k + 1) ∧ t (2 * k + 1) < t (2 * k + 2)` and `0 < diffusionVarianceMLE m z t`.

---

### 3. Section 4.3, Equation (7) — Radius of Gyration Indexing and Subscript

* **Source location**: `cbs_project.tex` (`arXiv:2207.01618v1`), Section 4.3, lines 431–435,
  Equation (7).
* **Source discrepancy & repair**: Equation (7) (`cbs_project.tex:433`) omits the summation index
  subscript on $z$ (writing $\|z - z_c\|^2$), while summing over $i = 1, \dots, n$ with factor
  $1/n$ matching $z_c = \bar{z}_n = \frac{1}{n}\sum_{i=1}^n z_i$ (`cbs_project.tex:435`), even
  though line 431 writes $(z_0, t_0), \dots, (z_n, t_n)$. `Papers.arxiv_2207_01618.pathCenter` and
  `Papers.arxiv_2207_01618.radiusOfGyration` (`LimitsAndEstimation.lean`) consistently use the
  1-based index set `Finset.Icc 1 n` and `‖z i - pathCenter n z‖ ^ 2`.

---

### 4. Explicit Domain and Independence Conditions

* **Definition A.6 (Rayleigh distribution, `cbs_project.tex:768–774`)**:
  `Papers.arxiv_2207_01618.hasLaw_sqrt_sq_add_sq_rayleigh` and
  `Papers.arxiv_2207_01618.expectation_sqrt_sq_add_sq_rayleigh` (`RiceLaguerre.lean`) make explicit
  the independence assumption `IndepFun X Y P` (already used in Section 3.2, `cbs_project.tex:260`,
  and Proposition A.3; without independence, e.g., $X = Y$, $\sqrt{X^2 + Y^2} = \sqrt{2}|X|$ is
  not Rayleigh and has mean $\frac{2}{\sqrt{\pi}}\sigma \neq \sqrt{\frac{\pi}{2}}\sigma$) and the
  non-degenerate scale condition `0 < σ`.
* **Definition A.7 (Rice distribution, `cbs_project.tex:775–781`)**:
  `Papers.arxiv_2207_01618.hasLaw_norm_multivariateGaussian_rice`,
  `Papers.arxiv_2207_01618.expectation_norm_multivariateGaussian_rice`, and
  `Papers.arxiv_2207_01618.expectation_norm_multivariateGaussian_rice_params` (`RiceLaguerre.lean`)
  require `0 < σ` (resp. `0 < B`) for a non-degenerate Rice density and non-zero denominator
  $-A^2 / (2B)$.
* **Proposition A.3 (`cbs_project.tex:714–734`)**: the statement writes $N_2(\mu, \sigma^2 I_2)$
  with a vector $\sigma^2 = (\sigma_1^2, \sigma_2^2)^T$ while the proof uses a scalar $\sigma^2$.
  `Background.lean` formalizes both the general diagonal covariance
  (`hasLaw_pair_indep_gaussianReal_diagonal`) and the equal-variance isotropic specialization
  (`hasLaw_pair_indep_gaussianReal_isotropic`).
* **Equation (4) (`cbs_project.tex:355–356`)**: `expectation_uniformDiscretePathLength`
  (`BrownianBridgeModel.lean`) requires `0 < σ_m`, `0 < T` (the standing horizon condition from
  Section 3.2, `cbs_project.tex:241`), and `2 ≤ n` (at $n = 1$, $T(n - 1) = 0$ makes the
  denominator in Equation (4) vanish; the $n = 1$ straight-line case $\mathbb{E}[\ell^1(Z)] = \|d\|$
  is proved separately in `expectation_uniformDiscretePathLength_one`).
* **Section 4.1.1 (`cbs_project.tex:319`)**: the piecewise-linear trajectory formula in the paper
  writes $(t - t_{k-1})$ without dividing by $(t_k - t_{k-1})$. `discretizedBridgePath`
  (`BrownianBridgeModel.lean`) matches the paper's formula literally, while `discretePathLength`
  (`cbs_project.tex:323`) sums the Euclidean increment norms $\|Z_{t_k} - Z_{t_{k-1}}\|$ directly.

## Source & Attribution

* **Title**: *Interpolating Location Data with Brownian Motion*
* **Authors / Creators**: Ludo Dekker, Kerim Đelić, Maarten van Dijk, Sven Holtrop, Noah Keuper,
  Lizanne van der Laan, Tess van Leeuwen, Caspar Meijs, Hanneke Schroten, and Lisanne van Wijk
* **Source URI & Identifier**: https://arxiv.org/abs/2207.01618 (`arXiv:2207.01618v1`),
  arXiv stat.AP (2022)
* **Copyright Notice**: Copyright © 2022 Ludo Dekker, Kerim Đelić, Maarten van Dijk, Sven Holtrop,
  Noah Keuper, Lizanne van der Laan, Tess van Leeuwen, Caspar Meijs, Hanneke Schroten, and Lisanne
  van Wijk (retained under CC BY 4.0).
* **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  https://creativecommons.org/licenses/by/4.0/ (full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode).
* **Disclaimer of Warranties**: The original work is provided by its creators "as-is" and without
  representations or warranties of any kind, as set out in Section 5 of the CC BY 4.0 legal code
  (https://creativecommons.org/licenses/by/4.0/legalcode).
* **Adaptation / Modification Notice**: The Lean 4 files in `Papers/arxiv_2207_01618/` and
  companion `README.md` are an AI-generated adaptation of the source paper above,
  translating and formalizing its mathematical definitions, propositions, equations, and proofs in
  the Lean 4 theorem prover.
* **Non-Endorsement**: Nothing in this formalization constitutes or implies support, sponsorship, or
  endorsement by the original authors or copyright holders.

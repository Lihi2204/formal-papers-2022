# Domain-Decomposed Bayesian Inversion Based on Local Karhunen–Loève Expansions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in Zhihang Xu, Qifeng Liao, and Jinglai Li,
*Domain-decomposed Bayesian inversion based on local Karhunen–Loève expansions* (`arXiv:2211.04026v1`,
submitted 2022-11-08).

## Formalization Notes

Verified mathematical discrepancy between the compiled LaTeX source of Zhihang Xu, Qifeng Liao, and
Jinglai Li, *Domain-decomposed Bayesian inversion based on local Karhunen–Loève expansions*
(`arXiv:2211.04026v1`, submitted 2022-11-08) and the formalized Lean 4 statements.

### 1. Argument order in the Metropolis–Hastings detailed balance equation (`Sections/problem_setup.tex`, line 54)

- **Source location**: Section 2.1 (`Sections/problem_setup.tex`,
  lines 51–59).
- **Compiled statement**: Line 51 defines the Metropolis–Hastings transition density from current
  state $\xi^s$ to candidate state $\xi^\star$ by
  $$h(\xi^\star, \xi^s) = Q(\xi^\star \mid \xi^s)\,\alpha(\xi^\star, \xi^s),$$
  with acceptance probability (lines 58–59)
  $$\alpha(\xi^\star, \xi^s) = \min\!\left\{1,
  \frac{Q(\xi^s \mid \xi^\star)\,L(d_{\mathrm{obs}} \mid \xi^\star)\,\pi_0(\xi^\star)}
       {Q(\xi^\star \mid \xi^s)\,L(d_{\mathrm{obs}} \mid \xi^s)\,\pi_0(\xi^s)}\right\}.$$
  Line 54 then writes the detailed balance condition with the two arguments of $h$ swapped on both
  sides:
  $$\pi(\xi^s \mid d_{\mathrm{obs}})\,h(\xi^s, \xi^\star)
    = \pi(\xi^\star \mid d_{\mathrm{obs}})\,h(\xi^\star, \xi^s).$$
- **Note**: Because $h(\xi^\star, \xi^s)$ is the transition density from $\xi^s$ to
  $\xi^\star$, the printed display multiplies $\pi(\xi^s \mid d_{\mathrm{obs}})$ by the reverse
  transition density $h(\xi^s, \xi^\star)$ instead of the forward transition density
  $h(\xi^\star, \xi^s)$. Whenever $Q$ is positive and symmetric and
  $\pi(\xi^s \mid d_{\mathrm{obs}}) \ne \pi(\xi^\star \mid d_{\mathrm{obs}})$, the printed
  equation fails strictly.
- **Counterexample in Lean**: `Papers.arxiv_2211_04026.printed_detailedBalance_ne_of_lt` and
  `Papers.arxiv_2211_04026.exists_counterexample_printed_detailedBalance` in
  `Papers/arxiv_2211_04026/BayesianInversion.lean` exhibit a one-dimensional Gaussian Bayesian
  inverse problem ($F = \mathrm{id}$, $d_{\mathrm{obs}} = 0$, $\sigma_{\mathrm{obs}} = 1$,
  standard normal prior $\pi_0$, symmetric unit-variance Gaussian random-walk proposal $Q$,
  $\xi^s = 0$, $\xi^\star = 1$) satisfying all standing assumptions of Section 2.1 in which the
  printed equation fails strictly for every normalizing constant $Z > 0$.
- **Amended statement in Lean**: With the forward and reverse arguments placed consistently,
  $$\pi(\xi^s \mid d_{\mathrm{obs}})\,h(\xi^\star, \xi^s)
    = \pi(\xi^\star \mid d_{\mathrm{obs}})\,h(\xi^s, \xi^\star).$$
  This pointwise identity is proved in
  `Papers.arxiv_2211_04026.mhTransitionOp_detailedBalance`, and the corresponding
  measure-theoretic reversibility and invariance of the full Metropolis–Hastings Markov kernel are
  proved in `Papers.arxiv_2211_04026.isReversible_bayesianMHKernel` and
  `Papers.arxiv_2211_04026.invariant_bayesianMHKernel`
  (`Papers/arxiv_2211_04026/BayesianInversion.lean`).

## Source & Attribution

- **Title**: *Domain-decomposed Bayesian inversion based on local Karhunen-Lo\`{e}ve expansions*
- **Author(s)**: Zhihang Xu, Qifeng Liao, Jinglai Li
- **Copyright**: Copyright © 2022 Zhihang Xu, Qifeng Liao, Jinglai Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.04026 (`arXiv:2211.04026v1`); arXiv math.NA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, and theorems in this formalization are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry` and no
extra axioms. All declarations live inside `namespace Papers.arxiv_2211_04026` and are built on
canonical shared carriers (`MeasureTheory.Lp`, `Submodule.orthogonalProjectionOnto`,
`EuclideanSpace`, `ProbabilityTheory.IsCovarianceKernel`, `ProbabilityTheory.gaussianProcessLaw`,
`ProbabilityTheory.mvnNegLogLik`, `ProbabilityTheory.gibbsPosterior`,
`ProbabilityTheory.mhKernel`, `ProbabilityTheory.simpleKrigingPredMean`,
`ProbabilityTheory.simpleKrigingPredCov`, and `RadialBasis.gaussianKernel`).

This formalization covers all compiled mathematical definitions, constructions, and proofs in
Sections 2–5 of `arXiv:2211.04026v1`, including:

- Section 2.1: Bayesian inverse problem setup, isotropic Gaussian likelihood and data-misfit
  functional, Bayes' rule posterior and Gibbs-posterior equivalence, Metropolis–Hastings acceptance
  ratio, detailed balance (with a documented repair for the argument order in the printed detailed
  balance display; see `## Formalization Notes`), and Markov-kernel reversibility and invariance.
- Section 2.2 & Section 3.1: Fredholm covariance eigenpairs, finite-rank Mercer covariance kernels
  and trace identity, truncated Karhunen–Loève (KL) expansions in pointwise and `L²(D)` form, KL
  coordinate recovery, variance capture ratio monotonicity, non-overlapping domain decompositions,
  topological interfaces, and zero-extension localization in `L²(D)`.
- Section 3.2 & Section 5.3: Definition 1 (stitched field), Definition 2 (assembled field),
  Theorem 1 (orthogonal projection of the centralized stitched field onto the global KL span `V₁`),
  the post-Theorem 1 orthogonality, Pythagorean error decomposition, and `L²(D)` approximation
  optimality `‖a - â‖ ≤ ‖a - ă‖` (with strict inequality when the centralized stitched field lies
  outside `V₁`), posterior sample-mean/variance estimators and relative-error dominance `ε̂ ≤ ε̆`,
  and a concrete 2D three-subdomain strict-improvement witness on `(0, 3) × (0, 1)`.
- Section 4: Squared-exponential Gaussian covariance kernel and prior GP law, negative log marginal
  likelihood, noisy Gram positive definiteness, GP posterior predictive mean and variance with
  kriging bridge and variance bounds (`0 ≤ σ_n(x) ≤ k(x, x)`), active-learning interface selection,
  and a concrete 2D interface witness.

Empirical MATLAB finite-element discretizations, runtime benchmarks, and numerical tables/plots
from Section 5 are not mathematical theorems and are outside the scope of formal proof.

## Module Map

- `Papers/arxiv_2211_04026.lean`: Umbrella export module for `Papers.arxiv_2211_04026`.
- `Papers/arxiv_2211_04026/BayesianInversion.lean`: Bayesian inverse problem, Gaussian likelihood,
  Bayes posterior, Metropolis–Hastings acceptance ratio, detailed balance (disproof of swapped
  printed equation and proved repair), and MH Markov-kernel reversibility/invariance.
- `Papers/arxiv_2211_04026/KarhunenLoeve.lean`: Covariance eigenpairs, finite-rank Mercer kernels,
  truncated KL expansions, coordinate recovery, variance capture ratio, domain decompositions, and
  `L²(D)` zero-extensions.
- `Papers/arxiv_2211_04026/ProjectionTheorem.lean`: Stitched and assembled fields (Definitions 1–2),
  orthogonal projection theorem (Theorem 1), Pythagorean identity and `L²(D)` accuracy optimality,
  posterior sample-mean projection and relative-error dominance, and the 3-subdomain witness on
  `(0, 3) × (0, 1)`.
- `Papers/arxiv_2211_04026/GaussianProcessInterface.lean`: Gaussian kernel positive definiteness
  and prior GP law, negative log marginal likelihood, noisy GP posterior predictive mean and
  variance bounds, active-learning interface criterion, and 2D interface witness.
- `## Formalization Notes`: Verified discrepancy note for `arXiv:2211.04026`.

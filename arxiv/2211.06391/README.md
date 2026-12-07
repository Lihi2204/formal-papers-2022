# Online Signal Recovery via Heavy Ball Kaczmarz (`arXiv:2211.06391v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) of the theoretical results in Benjamin Jarman, Yotam Yaniv, and
Deanna Needell, *Online Signal Recovery via Heavy Ball Kaczmarz*, `arXiv:2211.06391v1` (2022).

## Scope & Overview

The paper introduces the Online Heavy Ball Kaczmarz (`OHBK(β)`) algorithm for recovering an unknown
signal $x^\ast \in \mathbb{R}^n$ from a stream of noiseless linear measurements
$(\varphi_t, y_t) \in \mathbb{R}^n \times \mathbb{R}$ ($y_t = \langle \varphi_t, x^\ast \rangle$),
with initialization $x_1 = x_0$ and update
$$x_{t+1} = x_t - \frac{\langle \varphi_t, x_t \rangle - y_t}{\|\varphi_t\|^2}\varphi_t + \beta(x_t - x_{t-1}).$$

All formalizable definitions, intermediate inequalities, recurrence lemmas, and convergence
theorems from the compiled source (`asilomarPaper.tex`,
`arXiv:2211.06391v1`) are proved unconditionally under standard Lean axioms inside
`namespace Papers.arxiv_2211_06391` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers
(`EuclideanSpace ℝ (Fin n)`, `Matrix (Fin n) (Fin n) ℝ`, `Matrix.PosSemidef`,
`LinearMap.singularValues`, `ProbabilityTheory.iIndepFun`, `ProbabilityTheory.IdentDistrib`,
`MeasureTheory.Measure.infinitePi`, `TauCeti.Probability.uniformSphereMeasure`,
`ProbabilityTheory.stdGaussian`).
Section 2 empirical simulations (`figures/*.pdf`) are excluded as non-theorem numerical plots.

### Module Layout

- [`Defs.lean`](Papers/arxiv_2211_06391/Defs.lean): `OHBK(β)` step and iterate sequences (`ohbkStep`, `ohbkIter`,
  `ohbkNoiselessIter`, Algorithm 1), normalized rank-one outer product
  `normalizedOuterProd`, expected normalized outer-product matrix `expectedNormalizedOuterProd`
  ($W = \mathbb{E}[\varphi \varphi^\top / \|\varphi\|^2]$), extremal singular values `sigmaMax`
  and `sigmaMin`, the momentum convergence condition `ohbkConvergenceCond`, and the recurrence
  parameters `recurrenceRateQ` and `recurrenceDelta`.
- [`Recurrence.lean`](Papers/arxiv_2211_06391/Recurrence.lean): Second-order linear recurrence bound
  `second_order_recurrence_bound` (Lemma 2, cited from Loizou & Richtárik 2020, Lemma 9),
  its all-index form `second_order_recurrence_bound_all`, the sharp comparison
  `add_le_recurrenceRateQ`, and the unconditional non-degenerate witness
  `second_order_recurrence_bound_nonvacuity` (with $a_1 < 0$).
- [`StepBound.lean`](Papers/arxiv_2211_06391/StepBound.lean): Deterministic one-step squared-error decomposition
  `norm_sq_ohbkStep_sub_eq_add` (Equation (1)) and the combined inequality
  `norm_sq_ohbkStep_sub_le` in terms of normalized inner products.
- [`MatrixExpectation.lean`](Papers/arxiv_2211_06391/MatrixExpectation.lean): Measurability, integrability, symmetry,
  positive semidefiniteness, unit trace, singular-value/eigenvalue identification
  (`singularValues_eq_eigenvalues₀`, `sigmaMax_eq_eigenvalues₀_zero`,
  `sigmaMin_eq_eigenvalues₀_last`), Rayleigh bounds, and the isotropic characterization
  $W = \frac{1}{n} I_n$ for sign/permutation-invariant distributions
  (`expectedNormalizedOuterProd_eq_smul_one_of_sign_perm_invariant`,
  `expectedNormalizedOuterProd_eq_smul_one_of_unit_sign_perm_invariant`), uniform unit-sphere
  directions (`expectedNormalizedOuterProd_eq_smul_one_of_unit_uniformSphere`,
  `expectedNormalizedOuterProd_eq_smul_one_of_uniformSphere`), and standard $n$-dimensional
  Gaussian distributions (`expectedNormalizedOuterProd_eq_smul_one_of_stdGaussian`).
- [`Convergence.lean`](Papers/arxiv_2211_06391/Convergence.lean): Prefix filtration measurability, independence
  factorization of the conditional normalized inner products (`integral_inner_sq_div_norm_sq_bounds`),
  expected squared-error recurrence (`expected_norm_sq_ohbkNoiselessIter_recurrence`),
  the $\beta = 0$ online Kaczmarz specialization (`ohbk_convergence_beta_zero`), the explicit
  Lemma 2 rate bound for $\beta > 0$ (`ohbk_linear_convergence_explicit`), and Theorem 1 for all
  $\beta \geq 0$ (`ohbk_linear_convergence_in_expectation`, Theorem 1).
- [`Isotropic.lean`](Papers/arxiv_2211_06391/Isotropic.lean): Isotropic specializations ($\beta + \beta^2 < \frac{1}{4n}$)
  for sign/permutation-invariant laws (`ohbk_isotropic_linear_convergence`,
  `ohbk_unit_sign_perm_linear_convergence`), uniform unit-sphere directions
  (`ohbk_unit_sphere_direction_linear_convergence`), uniform unit-sphere measurements
  (`ohbk_uniform_sphere_linear_convergence`), and standard $n$-dimensional Gaussian measurements
  (`ohbk_std_gaussian_linear_convergence`).
- [`IsotropicWitness.lean`](Papers/arxiv_2211_06391/IsotropicWitness.lean): Unconditional non-degenerate joint-hypothesis
  witnesses `ohbk_isotropic_linear_convergence_nonvacuity` ($n = 2$, $\beta = 1/16$,
  $x_0 = e_0 \neq 0 = x^\ast$, i.i.d. uniform measurements on $\{\pm e_0, \pm e_1\}$) and
  `ohbk_std_gaussian_linear_convergence_nonvacuity` (i.i.d. standard Gaussian measurements in
  $\mathbb{R}^2$).
- [`ErrataCounterexamples.lean`](Papers/arxiv_2211_06391/ErrataCounterexamples.lean): Constructive counterexamples
  witnessing the minor statement adjustments documented in `## Formalization Notes`, together with
  the sharpness boundary lemma `ohbk_negative_beta_divergence` for the standing assumption
  $0 \leq \beta$.
- [`../arxiv_2211_06391.lean`](Papers/arxiv_2211_06391/): Top-level re-export module.

## Formalization Notes

The following minor typographical discrepancies in `asilomarPaper.tex`
(`arXiv:2211.06391v1`) are resolved cleanly in the formalization (with constructive
counterexamples in [`ErrataCounterexamples.lean`](Papers/arxiv_2211_06391/ErrataCounterexamples.lean)):

- **Lemma 2 (Section 4, `asilomarPaper.tex:155`, `arXiv:2211.06391v1`)**: The conclusion
  prints "$q \leq a_1 + a_2$", whereas under $a_2 > 0$ and $a_1 + a_2 < 1$ the quadratic root
  $q = \frac{a_1 + \sqrt{a_1^2 + 4a_2}}{2}$ satisfies $a_1 + a_2 < q$ strictly (matching
  "$a_1 + a_2 \leq q < 1$" at `asilomarPaper.tex:264`). Proved reversed in
  `Papers.arxiv_2211_06391.errata_recurrence_a1_add_a2_direction` and
  `Papers.arxiv_2211_06391.errata_recurrence_a1_add_a2_witness`, and proved in the sharp
  direction in `Papers.arxiv_2211_06391.add_le_recurrenceRateQ`.
- **Section 4 (`asilomarPaper.tex:187, 192`, `arXiv:2211.06391v1`)**: The second-term bound for
  $\beta^2 \|x_t - x_{t-1}\|^2$ omits the square exponent on $\|x_{t-1} - x^\ast\|$ (which is
  restored at `asilomarPaper.tex:210`). Counterexample in
  `Papers.arxiv_2211_06391.errata_line187_missing_square`; squared inequality proved in
  `Papers.arxiv_2211_06391.momentum_diff_norm_sq_le`.
- **Section 4 (`asilomarPaper.tex:259`, `arXiv:2211.06391v1`)**: The sum $a_1 + a_2$ is printed
  with $+(1 + \beta)\sigma_{\min}(W)$ instead of $-(1 + \beta)\sigma_{\min}(W)$ (as in Theorem 1,
  line 133). Counterexample in `Papers.arxiv_2211_06391.errata_line259_plus_sign`.
- **Section 4 (`asilomarPaper.tex:261, 264`, `arXiv:2211.06391v1`)**: Line 264 prints
  $\sqrt{a_1^2 + 4a_1}$ instead of $\sqrt{a_1^2 + 4a_2}$ (`errata_line264_radical_typo`), and line
  261 writes $\mathbb{E}[\|x_t - x^\ast\|^2] \leq q^t (1 + \delta) \|x_0 - x^\ast\|^2$ with the
  unshifted Lemma 2 parameter $\delta = q - a_1$, which at $t = 1$ gives $q(1 + \delta) = q + a_2 < 1$
  while $x_1 = x_0$ (`errata_theorem1_t_one_exponent_shift`). Both sharp forms are proved:
  `Papers.arxiv_2211_06391.ohbk_linear_convergence_explicit` proves the $q^t (1 + \delta)$ bound
  for $x_{t+1}$, and `Papers.arxiv_2211_06391.ohbk_linear_convergence_in_expectation` rescales
  to $\delta' = (1 + \delta)/q - 1 > 0$ so the existential guarantee of Theorem 1
  holds for all $t \geq 0$.

## Source & Attribution

- **Title**: Online Signal Recovery via Heavy Ball Kaczmarz
- **Authors**: Benjamin Jarman, Yotam Yaniv, Deanna Needell
- **Source identifier**: `arXiv:2211.06391v1` (`https://arxiv.org/abs/2211.06391`, submitted
  2022-11-11)
- **Original copyright**: Copyright (c) 2022 the author(s)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  `https://creativecommons.org/licenses/by/4.0/` (legal code:
  `https://creativecommons.org/licenses/by/4.0/legalcode`)
- **Modifications & disclaimer**: Adapted (AI-generated Lean 4 formalization) by translating and
  formalizing the mathematical statements and proofs in Lean 4. Provided without warranties as
  set forth in the CC BY 4.0 legal code; no endorsement by the original authors is implied.

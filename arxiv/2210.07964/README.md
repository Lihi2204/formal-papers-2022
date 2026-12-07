# Formalization of `arXiv:2210.07964v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of *Analytical expression for the exact curved
surface area of a frustum of hemiellipsoid, through hypergeometric function approach* by
M. A. Pathan, M. I. Qureshi, and Javid Majid (`arXiv:2210.07964v1`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems or
unproved conjectures. Verified statement discrepancies in Theorem 3.1 and Section 4 (together with
machine-checked counterexamples and sharp repairs) are documented collegially under
[Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Analytical expression for the exact curved surface area of a frustum of hemiellipsoid, through hypergeometric function approach*
- **Author(s)**: M. A. Pathan, M. I. Qureshi, Javid Majid
- **Copyright**: Copyright © 2022 M. A. Pathan, M. I. Qureshi, Javid Majid (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.07964 (`arXiv:2210.07964v1`); arXiv math.GM (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Formalization Overview

All paper declarations live inside `namespace Papers.arxiv_2210_07964` and are exported through
`Papers/arxiv_2210_07964.lean`:

1. **`Defs.lean` — Core Geometric, Integral, and Hypergeometric Definitions**
   - Defines the upper hemiellipsoid height `hemiellipsoidHeight a b c`, normalized cutting-plane
     radii `frustumBeta c H` and `frustumGamma c h`, spatial surfaces `ellipsoidSurfaceSet a b c`
     and `hemiellipsoidFrustum a b c h H ⊆ EuclideanSpace ℝ (Fin 3)` (modeling Figures 1–4 of
     `Frustum.tex`), planar domains `ellipticalAnnulus` and `circularAnnulus`, curved surface area
     `frustumCurvedSurfaceArea` via 2-dimensional Euclidean Hausdorff measure `μHE[2]`, polar
     integrand `frustumIntegrand`, endpoint difference `frustumDiff`, specialized Srivastava triple
     series `frustumSrivastavaF3`, closed-form evaluator `frustumAreaTerm`, and negative-integer
     lower-parameter ${}_4F_3$ series `poleRegularized4F3Term` / `poleRegularized4F3`.

2. **`Geometry.lean` — Hemiellipsoid Frustum Geometry and Integral Reductions (`Frustum.tex`, Eq. (1.9) and Eqs. (3.3)–(3.9))**
   - Identifies `hemiellipsoidFrustum` with the graph immersion `TauCeti.graphImmersion` of
     `hemiellipsoidHeight a b c` over `ellipticalAnnulus a b β γ`
     (`graphImmersion_image_ellipticalAnnulus`), computes the exact partial derivatives and surface
     area element (`partialX_hemiellipsoidHeight`, `partialY_hemiellipsoidHeight`,
     `surfaceAreaElement_hemiellipsoidGraph`), proves finiteness of Hausdorff measure
     (`measure_hemiellipsoidFrustum_ne_top`), and reduces `frustumCurvedSurfaceArea` to the
     elliptical, circular, and polar iterated integrals
     (`frustumCurvedSurfaceArea_eq_elliptical_integral`,
     `frustumCurvedSurfaceArea_eq_circular_integral`,
     `frustumCurvedSurfaceArea_eq_polar_integral`,
     `frustumCurvedSurfaceArea_eq_polar_integral_swap`, `frustumCurvedSurfaceArea_pos`).

3. **`DefiniteIntegrals.lean` — Trigonometric Beta, Quadratic Trigonometric, and Radial Integrals (`Frustum.tex`, Eq. (1.10) & Theorems 2.1–2.3)**
   - Proves Euler's trigonometric Beta integral (`trig_beta_integral_complex`,
     `trig_beta_integral_real`), the complex and real quadratic trigonometric power integrals of
     Theorems 2.1 and 2.2 (`theorem_2_1_complex`, `theorem_2_1_real`, `theorem_2_1_arg_bounds`,
     `theorem_2_2_complex`, `theorem_2_2_real`, `theorem_2_2_arg_bounds`), and the radial
     binomial-quotient power integral of Theorem 2.3 (`theorem_2_3_complex`, `theorem_2_3_real`,
     `theorem_2_3_real_frustumDiff`, with non-resonant parameter condition `∀ n : ℕ, s + 1 + n ≠ 0`
     together with the explicit logarithmic evaluation `theorem_2_3_at_neg_one` at `s = -1`).

4. **`FrustumSrivastava.lean` — Sharp Convergence and Divergence of `frustumSrivastavaF3`**
   - Establishes the closed-form combinatorial term identity (`srivastavaF3Term_frustum`), sharp
     absolute and unconditional convergence on `0 ≤ x < 1`, `0 ≤ y < 1`, `|z| ≤ (1 - x) * (1 - y)`
     (`summable_norm_srivastavaF3Term_frustum`, `summable_srivastavaF3Term_frustum`), and exterior
     divergence when `(1 - x) * (1 - y) < |z|` (`not_summable_srivastavaF3Term_frustum`).

5. **`PoleShift4F3.lean` — Negative-Integer Lower-Parameter Pole Shift (`Frustum.tex`, Theorem 1.1, Eq. (1.1))**
   - Proves Theorem 1.1 (Eq. (1.1)) on `‖z‖ < 1` in both Olver-regularized form (`theorem_1_1_regularized`) and
     partially regularized form (`theorem_1_1_hasSum`, `theorem_1_1` on `poleRegularized4F3` with
     no lower-parameter non-resonance restrictions on `E` and `G`), plus the link to
     `Γ(E) Γ(G) Complex.regularizedHGFun` (`poleRegularized4F3_eq_gamma_mul_regularizedHGFun`).

6. **`SeriesSplitting.lean` — Closed-Interval Binomial Series and Appell–Srivastava Splitting (`Frustum.tex`, Eqs. (3.10)–(3.15))**
   - Connects the `p = 0` pole shift to the inner `p`-series of `frustumSrivastavaF3`
     (`pole_shift_p_zero_srivastava_summand`), extends Newton's half-power binomial expansion to
     `|r| ≤ 1` (`hasSum_ringChoose_one_half_mul_pow_of_abs_le_one`), and proves the termwise and
     infinite-sum decomposition into Appell's $F_2$ and Srivastava's $F^{(3)}$ on
     `c^2 r^2 ≤ b^2 (1 - r^2)` (`frustum_binom_term_split`, `summable_frustum_binom_term`,
     `appell_add_srivastava_frustum_eval`).

7. **`FrustumArea.lean` — Closed-Form Surface Area Formula (`Frustum.tex`, Theorem 3.1, Eq. (3.2))**
   - Proves the equivalence `c^2 γ^2 ≤ b^2 (1 - γ^2) ↔ c^4 ≤ (b^2 + c^2) h^2`
     (`frustum_convergence_iff`), monotonicity from `γ` to `β`
     (`frustum_convergence_beta_le_gamma`), parameter bounds (`frustum_stated_bounds`), the exact
     closed-form surface area identity (`theorem_3_1`, `theorem_3_1_frustumDiff`,
     `theorem_3_1_of_quartic_bound`, refined with the sharp closed-frustum convergence condition
     documented under [Formalization Notes](#formalization-notes)), and a concrete non-degenerate
     intended-domain witness (`exists_intended_frustum_witness`).

8. **`Applications.lean` — Section 4 Worked Applications and Discrepancy Proofs (`Frustum.tex`, Eqs. (4.1) and (4.2))**
   - Proves exact closed-form specializations for Section 4 Problem 1 (at both the stated heights
     `h = √(1/5), H = √(3/5)` on the convergence boundary in `problem_1_stated_heights` and the
     heights `h = 4/5, H = √(24/25)` matching `β = 1/5, γ = 3/5` in `problem_1_beta_gamma_eq`) and
     Problem 2 (`problem_2_exact`), together with strict-inequality proofs for the height-to-radius
     and third-argument sign discrepancies (`problem_1_beta_gamma_mismatch`,
     `problem_1_sign_discrepancy`, `problem_2_sign_discrepancy`); note that the floating-point
     decimal approximations reported alongside Eqs. (4.1) and (4.2) are numerical display
     values rather than separate analytical theorems. See [Formalization Notes](#formalization-notes)
     for details.

9. **`ErrataCounterexample.lean` — Counterexample Outside the Closed Convergence Region**
   - Proves at `(a, b, c, h, H) = (3, 2, 1, 1 / 6, 1 / 3)` that every inequality stated in Theorem
     3.1 holds (`erratum_thm_3_1_hypotheses_satisfied`), both Srivastava $F^{(3)}$ series diverge
     (`erratum_thm_3_1_srivastava_diverges`), and the totalized right-hand side of Eq. (3.2)
     is strictly less than `frustumCurvedSurfaceArea 3 2 1 (1 / 6) (1 / 3)`
     (`erratum_thm_3_1_formula_strict_lt`). See [Formalization Notes](#formalization-notes).

## Formalization Notes

Three minor source discrepancies in `Frustum.tex` (`arXiv:2210.07964v1`) are resolved collegially
with machine-checked counterexamples and sharp repairs under standard Lean axioms:

1. **Omitted Convergence Condition in Theorem 3.1 (Eq. (3.2), `Frustum.tex:360–373`)**
   - *Source statement (`arXiv:2210.07964v1`, `Frustum.tex:360–373`):* Theorem 3.1 states the
     closed-form identity (Eq. (3.2)) under `0 < h < H < c`, `β^2 = 1 - H^2/c^2`,
     `γ^2 = 1 - h^2/c^2`, `0 < β < γ < 1`, `|1 - b^2/a^2| < 1`, `a > b > c > 0`,
     `|-c^2 β^2 / a^2| < 1`, and `|-c^2 γ^2 / a^2| < 1`.
   - *Discrepancy and sharp repair:* In the derivation (`Frustum.tex:440–453`), expanding the polar
     integrand and summing Srivastava's triple hypergeometric series $F^{(3)}(x, y, z)$ at
     $(x, y, z) = (1 - b^2/a^2, \gamma^2, -c^2 \gamma^2 / a^2)$ requires $|z| \le (1 - x)(1 - y)$,
     i.e., $c^2 \gamma^2 \le b^2 (1 - \gamma^2) \iff c^4 \le (b^2 + c^2) h^2$. When
     $0 < h < c^2 / \sqrt{b^2 + c^2}$, all stated inequalities hold while the $F^{(3)}$ series
     diverge. At `(a, b, c, h, H) = (3, 2, 1, 1/6, 1/3)`,
     `Papers.arxiv_2210_07964.erratum_thm_3_1_hypotheses_satisfied` verifies all stated
     hypotheses, `Papers.arxiv_2210_07964.erratum_thm_3_1_srivastava_diverges` proves
     non-summability of both $F^{(3)}$ series, and
     `Papers.arxiv_2210_07964.erratum_thm_3_1_formula_strict_lt` proves strict inequality against
     the true surface area under Lean's totalized `tsum`. Both
     `Papers.arxiv_2210_07964.theorem_3_1` and `Papers.arxiv_2210_07964.theorem_3_1_of_quartic_bound`
     prove Eq. (3.2) under the sharp closed convergence hypothesis.

2. **Height-to-Radius Mismatch in Section 4, Problem 1 (Eq. (4.1), `Frustum.tex:528–553`)**
   - *Source statement (`arXiv:2210.07964v1`, `Frustum.tex:528–532`):* For $a = 3, b = 2, c = 1$,
     $H = \sqrt{0.6}$, and $h = \sqrt{0.2}$, the text writes `"then \beta = 0.2 and \gamma = 0.6"`
     and substitutes $\beta = 0.2, \gamma = 0.6$ into Eq. (4.1).
   - *Verification and both specializations:* With $c = 1$, the stated heights give
     $\beta = \sqrt{2/5} \ne 1/5$ and $\gamma = \sqrt{4/5} \ne 3/5$, whereas $\beta = 0.2$ and
     $\gamma = 0.6$ correspond to $H = \sqrt{24/25}$ and $h = 4/5$.
     `Papers.arxiv_2210_07964.problem_1_beta_gamma_mismatch` proves the mismatch and strict area
     inequality, while `Papers.arxiv_2210_07964.problem_1_stated_heights` and
     `Papers.arxiv_2210_07964.problem_1_beta_gamma_eq` establish exact closed-form evaluations for
     both parameter choices.

3. **Third-Argument Sign Omission in Section 4, Eqs. (4.1) and (4.2) (`Frustum.tex:538–550, 566–578`)**
   - *Source statement (`arXiv:2210.07964v1`, `Frustum.tex:538–550, 566–578`):* Whereas Eq. (3.2)
     uses $-c^2 \gamma^2 / a^2$ and $-c^2 \beta^2 / a^2$, Eq. (4.1) prints positive third
     arguments `0.04` and `0.0044...` (instead of `-1/25` and `-1/225`), and Eq. (4.2) prints
     positive third arguments `0.1024` and `0.0144` (instead of `-64/625` and `-9/625`).
   - *Verification and exact evaluations:* `Papers.arxiv_2210_07964.problem_1_sign_discrepancy` and
     `Papers.arxiv_2210_07964.problem_2_sign_discrepancy` prove that using positive third arguments
     yields a strictly larger value than the true curved surface area, while
     `Papers.arxiv_2210_07964.problem_2_exact` (alongside `problem_1_beta_gamma_eq`) establishes
     the exact identity with negative third arguments.

## Supporting `PaperLib` Modules

Reusable, paper-independent special-function definitions and theorems developed for this
formalization under standard Lean axioms:

- `PaperLib.Analysis.SpecialFunctions.Appell`: Appell's second two-variable hypergeometric
  series `Hypergeometric.appellF2`, absolute convergence on `‖x‖ + ‖y‖ < 1`, iterated ${}_2F_1$
  expansions, symmetry, and polynomial truncation.
- `PaperLib.Analysis.SpecialFunctions.Srivastava`: Srivastava's general triple hypergeometric
  series `Hypergeometric.srivastavaF3`, conditional convergence predicates, dominated convergence
  bound, evaluation at the origin, and iterated-sum reindexing API.
- `PaperLib.Analysis.SpecialFunctions.TrigBeta`: Euler's complex and real trigonometric Beta
  integrals on `[0, π / 2]` (`Complex.integral_sin_cpow_mul_cos_cpow`,
  `Real.integral_sin_rpow_mul_cos_rpow`) and full-period even cosine moments
  (`Complex.integral_cos_pow_two_mul`, `Real.integral_cos_pow_two_mul`).

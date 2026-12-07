# The Integral of Secant and Stereographic Projections of Conic Sections (`arXiv:2204.11187v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of George Jennings, David Ni, Wai Yan Pong, and Serban Raianu, *The Integral of Secant and Stereographic Projections of Conic Sections* (`arXiv:2204.11187v1`).

## Source & Attribution

- **Title**: *The Integral of Secant and Stereographic Projections of Conic Sections*
- **Author(s)**: George Jennings, David Ni, Wai Yan Pong, Serban Raianu
- **Copyright**: Copyright © 2022 George Jennings, David Ni, Wai Yan Pong, Serban Raianu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.11187 (`arXiv:2204.11187v1`); arXiv math.HO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope Notes

- **Role of Liouville's Theorem (Section 3)**: The source paper quotes Rosenlicht's statement of Liouville's theorem on integration in finite terms purely as historical motivation for trying the logarithmic-derivative ansatz $\sec x = u'(x)/u(x)$. None of the paper's subsequent derivations or integration proofs depend logically on Liouville's theorem; the resulting ODE characterization, algebraic identities `(one)` and `(two)`, and definite integral evaluations are completely unconditional calculus results.
- **Historical & pedagogical commentary**: Biographical remarks (Mercator, Gregory, Barrow, Weierstrass, Pythagoras) and textbook curriculum notes contain no formal claims beyond the proved calculus and algebraic results.

## Formalization Notes

- **Canonical `Real.sec` carrier (`Defs.lean`)**: The formalization imports `Real.sec` directly from `PaperLib.Analysis.SpecialFunctions.InverseSecant` rather than defining a separate local secant function.
- **Section 4, line 170 (`secant-arxiv.tex:170`, `arXiv:2204.11187v1`) — `x`-axis intercept coordinate order (`(0, s)` vs `(s, 0)`)**:
  - The compiled source text describes the line through `(x, y)` on the unit circle and `(0, 1)` as intersecting the `x`-axis at `(0, s)` where `s = \tan(\theta/2 + \pi/4)`, whereas both Figure 2 (`weierstrassMod.pdf`) and the slope equation immediately following on line 170 (`-1/s = (y - 1)/x`, so `x = s(1 - y)`) give the `x`-intercept `(s, 0)` with `s = x / (1 - y)`. A point `(0, s)` lies on the `x`-axis (`y = 0`) only when `s = 0`; for instance, at `(x, y) = (1, 0)`, `s = 1` and the stereographic image is `(1, 0) \neq (0, 1)`.
  - `Papers.arxiv_2204_11187.erratum_line170_intercept_point` (`HyperbolaAndUnification.lean`) proves `((0, s).2 = 0 ↔ s = 0)`, `affineToProj (0, s) ∈ (LinearMap.ker xAxisForm).projectivization ↔ s = 0`, the concrete counterexample at `(1, 0)`, and the repaired `(s, 0)` intercept and slope identities for all unit circle points with `x ≠ 0` and `y ≠ 1`, matching `Papers.arxiv_2204_11187.projStereographic_projPointD_xAxisForm` and `Papers.arxiv_2204_11187.projStereographic_circlePoint_top` (`CircleStereographic.lean`).
- **Section 4, line 217 (`secant-arxiv.tex:217`, `arXiv:2204.11187v1`) — hyperbola parameter formula (`w = \sqrt{2v}` vs `w = v\sqrt{2} = u/\sqrt{2}`)**:
  - The compiled source text writes `w = \sqrt{2v}` for the distance from `(v, v)` (where `v = u/2`) to the origin and immediately equates it to `w = u/\sqrt{2}`. The Euclidean distance from `(v, v)` to `(0, 0)` is `|v|\sqrt{2}` (which equals `v\sqrt{2} = u/\sqrt{2}` for `v \ge 0`), whereas `\sqrt{2v} = \sqrt{u} \neq u/\sqrt{2}` in general.
  - `Papers.arxiv_2204_11187.erratum_line217_sqrt_two_v_counterexample` (`HyperbolaAndUnification.lean`) verifies the concrete counterexample at `\theta = 0` (`u = 1`, `v = 1/2`, `dist !₂[v, v] 0 = u / \sqrt{2}`, `Real.sqrt (2 * v) = 1 \neq u / \sqrt{2}`), while `Papers.arxiv_2204_11187.erratum_line217_repaired_w_formula` and `Papers.arxiv_2204_11187.hyperbolaPoint_param_w` (`HyperbolaAndUnification.lean`) prove the repaired parameterization with `w = v * \sqrt{2} = u / \sqrt{2}`.

## Module Map

- [`Papers/arxiv_2204_11187.lean`](Papers/arxiv_2204_11187/): root export module importing all five submodules.
- [`Defs.lean`](Papers/arxiv_2204_11187/Defs.lean): `Real.sec` API (via `PaperLib.Analysis.SpecialFunctions.InverseSecant`), derivative/integrability API, half-angle and shifted half-angle trigonometric identities, `unitCircleSet`, `unitHyperbolaSet`, `unitHyperbolaRightBranch`, `homogHyperbolaZeroLocus`, projective stereographic projection `projStereographic` via `Projectivization.linearProjection`, and Figure 4 points `eucO`–`eucS`.
- [`SecantIntegrals.lean`](Papers/arxiv_2204_11187/SecantIntegrals.lean): Section 1 (`mercatorY`, `mercator_conformal_ode`, `mercatorY_satisfies_conformal_ode`) and Section 2 (Gregory's method, `turnbull_gregory_integral`, Barrow's substitution `integral_sec_barrow`, partial-fraction avoidance `inv_one_sub_sq_avoid_pf`, `inv_one_sub_sq_split_half`, `polynomial_partial_fraction_one_sub_sq` in `RatFunc ℝ`, Weierstrass substitution `integral_sec_weierstrass`, modified Weierstrass substitution `integral_sec_modified_weierstrass`, and `integral_sec_four_methods_agree`).
- [`BuildupsAndODE.lean`](Papers/arxiv_2204_11187/BuildupsAndODE.lean): Section 3 ODE equivalence `logDeriv_eq_sec_iff_ode`, auxiliary function `h(x) = u(x) * cos x` (`auxiliary_h_deriv`, `ode_quotient_hasDerivAt_zero`), convex-interval general solution `ode_general_solution_on_interval`, open-interval equivalence `ode_solution_iff_of_isOpen`, `gregory_ansatz_solves_ode`, algebraic identity `identity_one`, direct integral `integral_sec_via_identity_one`, second Gregory buildup `identity_one_to_gregory`, and `identity_two`.
- [`CircleStereographic.lean`](Papers/arxiv_2204_11187/CircleStereographic.lean): Section 4 (lines 125–180) and Figures 1–2: projective and Mathlib `stereographic` projections from `(-1, 0)` and `(0, 1)`, isosceles triangle angle identities (`angle_eucO_eucB_eucC_eq_half_abs`, `angle_eucO_eucD_eucE`), `circleStereoLeftEquiv` and `circleStereoTopEquiv` (plus bridges to `circleEquivGen`), `MvPolynomial (Fin 2) ℝ` rationalization (`integral_rational_trig_weierstrass`, `rationalizeWeierstrass_eval`, `rationalizeWeierstrass_sec`), Pythagorean triple correspondence, and `integral_sec_via_modWeierstrass_stereo`.
- [`HyperbolaAndUnification.lean`](Papers/arxiv_2204_11187/HyperbolaAndUnification.lean): Section 4 (lines 184–237) and Figures 3–4: intersection `homogHyperbola_inter_lineAtInfinity` at `P₋ = [1 : 1 : 0]` and `P₊ = [1 : -1 : 0]`, projective projection from `P₊` onto the `x`-axis (`u = x + y`) and `y = x` (`v = u / 2`), rational parametrizations in `u`, `v`, `w = v * √2 = u / √2`, `t = tan(θ/2)`, and `s = tan(θ/2 + π/4)`, Figure 3–4 triangle/collinearity/tangency/parallelism properties, main unification theorems `stereographic_circle_eq_hyperbola` and `stereographic_circlePoint_eq_hyperbolaPoint`, non-vacuity checks, and minor source typo counterexamples and repairs.

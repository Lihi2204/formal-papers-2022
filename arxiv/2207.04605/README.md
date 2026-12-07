# Analytic Implicit Functions (`arXiv:2207.04605v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kyung Soo Rim, *Analytic Implicit Functions* (`arXiv:2207.04605v1`,
compiled source `Implicit_function_theorem2022-v12_final.tex`,
lines 1–2308), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All declarations are exported by `Papers.arxiv_2207_04605` inside
`namespace Papers.arxiv_2207_04605`.

## Formalization Notes

All citations below refer strictly to compiled lines 1–2308 of
`Implicit_function_theorem2022-v12_final.tex`
(`arXiv:2207.04605v1`). Every item is accompanied by a compiling Lean counterexample on canonical
carriers satisfying the standing assumptions of the paper together with a proved amended statement
in `namespace Papers.arxiv_2207_04605`.

### 1. Boundary roots in Example 2.1(i)–(ii) and Example 5.4

* **Source locations**:
  * Section 2, Example 2.1(i) (`Implicit_function_theorem2022-v12_final.tex`, lines 356–361, `arXiv:2207.04605v1`).
  * Section 2, Example 2.1(ii) (`Implicit_function_theorem2022-v12_final.tex`, lines 369–372, `arXiv:2207.04605v1`).
  * Section 5, Example 5.4 (`Implicit_function_theorem2022-v12_final.tex`, lines 1920–1924, `arXiv:2207.04605v1`).
* **Note**: With `\sign_y f(x, y)` defined at line 332 as `1` when `f(x, y) ≥ 0` and `-1`
  when `f(x, y) < 0`, a root lying on the boundary of the vertical interval `I` can occur without
  `\sign_y f(x, ·)` having a jump discontinuity on `I`:
  1. In Example 2.1(i), for `f(x, y) = x^2 + y^2 - 1` on `[-1, 1] × [0, 2]`, at `x = ±1` one has
     `f(±1, y) = y^2 ≥ 0` for all `y ∈ [0, 2]`, so `\sign_y f(±1, y) ≡ 1` is constant on `[0, 2]`.
  2. In Example 2.1(ii), for `f(x, y) = y^2 - x^4` on `[-1, 1] × [0, 1]` or `[-1, 1] × [-1, 0]`, at
     `x = 0` one has `f(0, y) = y^2 ≥ 0` for all `y ∈ ℝ`, so `\sign_y f(0, y) ≡ 1` is constant.
  3. In Example 5.4, for `f_1(x, y, z) = x^2 + y^2 + (x - 1) z^2` and
     `f_2(x, y, z) = x^2 + 2 y^2 + (y - 1) z^2` on `[0, 0.5]^2 × [0, 3]`, at the corner
     `(x, y) = (0, 0)` the unique root `z = 0` lies on the boundary of `[0, 3]` rather than in the
     interior `(0, 3)`.
* **Formal counterexamples**:
  * `ex21Circle_signY_const_at_one`, `ex21Circle_not_hasSingleJumpOn` (`IntegralRepresentation.lean`).
  * `ex21Quartic_signY_const_at_zero`, `ex21Quartic_not_hasSingleJumpOn`,
    `ex21Quartic_not_hasOrientedUniqueRootOn_of_neg_pos` (`IntegralRepresentation.lean`).
  * `ex54_not_hasSingleJumpOn_origin` (`SystemExamples.lean`).
* **Amended statements**:
  * Strict interior jump discontinuity holds on the restricted rectangles `[-r, r] × [0, 2]` for
    `r ∈ (0, 1)` (`ex21Circle_hasSingleJumpOn`), on `[a, b] × [0, 1]` for `[a, b] ⊂ (0, 1)` or
    `(-1, 0)` (`ex21Quartic_hasSingleJumpOn_pos`, `ex21Quartic_hasSingleJumpOn_neg`), and on
    `[a, 1/2]^2 × [0, 3]` for `0 < a ≤ 1/2` (`ex54_hasSingleJumpOn_pos`).
  * Relaxing Assumption 1 to the boundary-inclusive oriented unique root condition
    `HasOrientedUniqueRootOn` preserves Lemma 2.1, Lemma 2.2, Theorem 2.3, and Theorem 3.2 on the
    full rectangles (`ex21Circle_hasOrientedUniqueRootOn`, `ex21Quartic_upper_branch_representation`,
    `ex21Quartic_lower_branch_representation`, `ex54_hasOrientedUniqueRootOn`).

### 2. Missing exponent on `\Delta_k` in the proof display of Lemma 3.1

* **Source location**: Section 3, proof of Lemma 3.1 (
  `Implicit_function_theorem2022-v12_final.tex`, line 617, `arXiv:2207.04605v1`).
* **Note**: The final unnumbered display writes
  `|V_{N_k}| = \Delta_k \prod_{0 ≤ i < j ≤ N_k} (j - i) > 0`, omitting the exponent
  `N_k (N_k + 1) / 2` on `\Delta_k` produced by factoring `\Delta_k` out of all
  `N_k (N_k + 1) / 2` pairwise difference factors of the `(N_k + 1) × (N_k + 1)` Vandermonde
  determinant. The statement of Lemma 3.1 itself (positivity, center independence, and
  invertibility) is unaffected.
* **Formal counterexample**: `det_diffVandermonde_ne_linear_delta_formula`
  (`VandermondeTensor.lean`) shows that for `\xi = 0`, `\eta = 1`, `a = 0`, `M = 2`,
  `\det V_2 = 1/4 ≠ (1/2) · 2 = 1`.
* **Amended statements**: `det_diffVandermonde_eq`, `det_diffVandermonde_pos`,
  `det_diffVandermonde_indep_of_center`, and `isUnit_diffVandermonde` (`VandermondeTensor.lean`).

### 3. Fixed-rectangle real-analyticity in Section 4 and dyadic weak-star convergence in Remark 5.1(ii)

* **Source locations**:
  * Section 4 setup (`Implicit_function_theorem2022-v12_final.tex`, lines 948–954, `arXiv:2207.04605v1`),
    tail bound Eq. (23) (lines 984–992), proof of Lemma 4.1 (lines 1030–1044), Theorem 4.2
    (lines 1049–1063), and Corollary 4.2.1 (lines 1071–1076).
  * Section 5, Remark 5.1(ii) (`Implicit_function_theorem2022-v12_final.tex`, lines 2173–2200,
    `arXiv:2207.04605v1`).
* **Note**:
  1. Lines 948–954 state that analyticity on an open neighborhood of a rectangle `R` allows one to
     assume the Taylor series of `g` at the center of `R` converges on `[-1 - \delta, 1 + \delta]^n`.
     In fact, a function can be real-analytic on all of `ℝ` while its Taylor series at `0` has
     radius of convergence strictly smaller than `1`, and equispaced histopolation on `[-1, 1]` then
     suffers the Runge phenomenon: `\|\tilde g_N\|_{L^\infty([-1, 1])} → ∞` exponentially, so
     `\tilde g_N` does not converge weak-star in `L^\infty([-1, 1])` (by the Banach–Steinhaus
     uniform boundedness principle).
  2. In the proof of Lemma 4.1 (line 1034), the argument moves absolute values inside the cell
     integral (`\int_{R_\alpha} |\tilde g_N - g_N| dx` from `|\int_{R_\alpha} (\tilde g_N - g_N) dx|`)
     and applies density of step functions in `L^1(R)` without establishing a uniform `L^\infty`
     bound. The same omitted uniform-boundedness step occurs in Remark 5.1(ii) (line 2199): although
     the dyadic integral identity `\int_{R_{2^{N'}, \alpha}} (\tilde g_{2^N} - g) dx = 0` for
     `N ≥ N'` (Eq. (32)) is valid, it does not imply weak-star convergence of `\tilde g_{2^N}`
     in `L^\infty(R)` for general continuous (or even globally real-analytic) implicit functions.
  3. In the intermediate display Eq. (23) (lines 986–991), the bound drops the
     coefficient constant `C` and sums over only `\beta_1 ≥ N` rather than all `n` coordinate tails
     `\beta_j ≥ N` (requiring the factor `n C`).
* **Formal counterexamples**:
  * In `RungeAndDyadic.lean`, the globally polynomial equation
    `rungeF(x, y) = (1 + 100 x^2)^2 y - (1 - 100 x^2) = 0` on `[-1, 1] × [-2, 2]` (and its
    origin-vanishing shift `rungeF0` on `[-1, 1] × [-3, 1]` with `rungeF0(0, 0) = 0` and
    `\partial_y rungeF0(0, 0) = 1`) has the globally real-analytic unique implicit solution
    `rungeG(x) = (1 - 100 x^2) / (1 + 100 x^2)^2` (`rungeF_analyticOnNhd`, `rungeG_analyticOnNhd`,
    `rungeF_hasSingleJumpOn`, `rungeF0_hasSingleJumpOn`, `rungeF0_at_zero`). Yet
    `runge_histo_eval_one` and `runge_histo_eval_one_tendsto_atTop` prove
    `|\tilde g_{2m}(1)| → ∞` exponentially, and Banach–Steinhaus yields
    `runge_not_weakStar_tendsto`, `runge0_not_weakStar_tendsto`, and
    `runge_dyadic_not_weakStar_tendsto` (even though `remark_dyadic_zero_integral` holds for
    `rungeG`).
* **Amended statements**:
  * Under the expanded-box power-series hypothesis `HasBoxPowerSeriesOn g a r` matching lines
    951–954 — which holds on a sufficiently small rectangle around `a` whenever `AnalyticAt ℝ g a`
    (`exists_box_hasBoxPowerSeriesOn_of_analyticAt`) — `lemma_uniform_limit`,
    `theorem_analytic_solution`, `corollary_analytic_cor`, and `corollary_analytic_cor_of_analyticAt`
    (`AnalyticImplicit.lean`) prove both uniform convergence on `R` and weak-star convergence in
    `WeakDual ℝ (Lp ℝ 1 (volume.restrict R))` via the Cauchy circle-integral nodal-polynomial bound
    (`HistopolationError.lean`).
  * `powerSeries_tail_bound` (`HistopolationError.lean`) proves the corrected tail estimate with
    the explicit factor `n C`, and `remark_dyadic_zero_integral` (`RungeAndDyadic.lean`) proves
    the exact dyadic integral identity Eq. (32).

### 4. Taylor coefficient typo in Example 4.1

* **Source location**: Section 4, Example 4.1 (
  `Implicit_function_theorem2022-v12_final.tex`, line 1202, `arXiv:2207.04605v1`).
* **Note**: In the Taylor coefficient matrix of `(1 - x^2 - y^2)^{1/2}`, the `(x^4, y^2)`
  entry is printed as `-1875` instead of `-0.1875 = -3/16` (the symmetric `(x^2, y^4)` entry on
  line 1200 is printed correctly as `-0.1875`).
* **Formal witness & amended statement**: `ex41Sphere_taylor_x4y2` and
  `ex41Sphere_taylor_x4y2_ne_typo` (`RungeAndDyadic.lean`).

### 5. Intermediate analyticity step in the proof of Theorem 5.2

* **Source location**: Section 5, proof of Theorem 5.2 (
  `Implicit_function_theorem2022-v12_final.tex`, lines 1556, 1579–1580, and 1588–1591,
  `arXiv:2207.04605v1`).
* **Note**: Theorem 5.2 assumes only that `f` is `C^1` with `\det J_{f,y}(a, b) ≠ 0` and
  that the final implicit function `g` is analytic, yet lines 1588–1591 assert that the first
  eliminated single-variable function `y_m = h_i(x, y^{\{m\}})` solving `f_i = 0` is analytic.
  Analyticity of `g` does not imply analyticity of the intermediate elimination functions `h_k`
  when `f` is only `C^1`.
* **Formal counterexample**: In `AnalyticSystem.lean`,
  `thm52CounterF(x, y_1, y_2) = (y_1, y_2 - y_1 |y_1|)` is `C^1` on `ℝ^3`
  (`contDiff_thm52CounterF`), vanishes at `(0, 0, 0)` with Jacobian determinant `1`
  (`thm52CounterF_origin_and_det`), and has the constant globally real-analytic implicit solution
  `g(x) = (0, 0)` (`thm52CounterF_unique_analytic_implicit`), yet the only pivot with
  `\partial_{y_2} f_i(0, 0, 0) ≠ 0` is `i = 2` (`thm52CounterF_unique_pivot`), whose eliminated
  function `h_2(x, y_1) = y_1 |y_1|` is not real-analytic at `(0, 0)`
  (`thm52CounterF_elim_not_analyticAt`, `thm52CounterF_not_analyticSystemSolution`).
* **Amended statements**: `theorem_system_of_analytic_solutions` and
  `theorem_system_of_analytic_solutions_analytic_g` (`AnalyticSystem.lean`) prove Theorem 5.2's
  variable-elimination representation Eq. (30) and Assumption 2 with `C^1`
  intermediate functions `h_k` under the `C^1` hypotheses on `f`, while `corollary_ift2assumption3`
  (Corollary 5.2.1) proves real-analyticity of every intermediate `h_k` and of `g` when every
  component of `f` is real-analytic.

## Source & Attribution

- **Title**: *Analytic Implicit Functions*
- **Author(s)**: Kyung Soo Rim
- **Copyright**: Copyright © 2022 Kyung Soo Rim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.04605 (`arXiv:2207.04605v1`); arXiv math.CA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original author or copyright holder is implied.

## Scope

Every formalizable compiled theorem, lemma, corollary, assumption, remark, and mathematical example
in `arXiv:2207.04605v1` (lines 1–2308, stopping at `\end{document}`) is formalized under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or `sorry`s.
Floating-point MATLAB tables and plots in Examples 3.1, 4.1, 4.2, 5.3, and 5.4 are not duplicated
as raw numeric tables; instead, the exact algebraic factorizations, jump conditions, exact
coefficient tensors, Taylor coefficients, monotonicity/degeneracy properties, and analytic
convergence statements underlying each example are proved symbolically. Several subtle discrepancies
in the source preprint (boundary-root cases of Assumption 1, a missing exponent in a proof display
of Lemma 3.1, the Runge divergence of equispaced histopolation without origin-polydisk power-series
convergence in Section 4 and Remark 5.1(ii), and an intermediate-analyticity step in the proof of
Theorem 5.2) are documented with formal counterexamples and amended theorems in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations (`Papers.arxiv_2207_04605`) |
|:--- |:--- |:--- |
| Sec. 1 (Unnumbered $C^1$ & analytic IFTs) | `IntegralRepresentation.lean` | `jacobianY`, `classical_implicit_function_rect`, `analytic_implicit_function_rect` |
| Sec. 2 (Assumption 1, `signY`, `heavisideY`, `v_{R'×I}`) | `Defs.lean` | `boxRect`, `signY`, `heavisideY`, `HasSingleJumpOn`, `HasOrientedUniqueRootOn`, `jumpOrientation`, `volumeElement`, `gridBlock`, `toWeakStarL1Dual` |
| Sec. 2 (Lemma 2.1, Lemma 2.2, Thm 2.3, Ex. 2.1) | `IntegralRepresentation.lean` | `lemma_fixing`, `lemma_sign`, `theorem_integral_representation`, `integral_representation_indep_of_rect`, `exists_boxRect_hasSingleJumpOn_of_contDiffAt`, `ex21Circle_*`, `ex21Quartic_*` |
| Sec. 2–3 (Tensor contractions, Lemma 3.1) | `VandermondeTensor.lean` | `contractFirstMode`, `contractSecondMode`, `contractAllModes`, `hadamardTensor`, `weightTensor`, `diffVandermonde`, `det_diffVandermonde_eq`, `det_diffVandermonde_pos`, `isUnit_diffVandermonde` |
| Sec. 3 (Thm 3.2, Cor. 3.2.1, Ex. 3.1) | `PolynomialImplicit.lean` | `cellData`, `polyCoeffTensor`, `evalGridPoly`, `theorem_polynomial_solution`, `polyCoeffTensor_eq_zero_of_degreeOf_lt`, `polyCoeffTensor_indep_of_partition`, `corollary_poly_ift`, `ex31_*` |
| Sec. 4 (Histopolation operator, monomial error bounds, tail estimate) | `HistopolationError.lean` | `histoPoly`, `histoPoly1D`, `histoPoly_comp_affine`, `histoPoly_prod`, `norm_histoPoly1D_pow_sub_le`, `exists_histoPoly_monomial_bound`, `powerSeries_tail_bound` |
| Sec. 4 (Lemma 4.1, Thm 4.2, Cor. 4.2.1) | `AnalyticImplicit.lean` | `HasBoxPowerSeriesOn`, `exists_box_hasBoxPowerSeriesOn_of_analyticAt`, `analyticApproxPoly`, `lemma_uniform_limit`, `theorem_analytic_solution`, `corollary_analytic_cor`, `corollary_analytic_cor_of_analyticAt`, `ex41Sphere_analytic_convergence` |
| Sec. 4 Examples 4.1–4.2, Remark 5.1(ii) (Eq. (32)), Runge counterexample | `RungeAndDyadic.lean` | `remark_dyadic_zero_integral`, `runge_histo_eval_one`, `runge_not_weakStar_tendsto`, `runge0_not_weakStar_tendsto`, `runge_dyadic_not_weakStar_tendsto`, `ex41Sphere_*`, `ex42Kepler_*` |
| Sec. 5 (Assumption 2, Lemma 5.1, Schur complement, Thm 5.2, Cor. 5.2.1) | `AnalyticSystem.lean` | `ElimFamily`, `solveElim`, `HasEliminationJumps`, `HasEliminationRoots`, `lemma_system_elimination`, `det_jacobianY_elimStep`, `theorem_system_of_analytic_solutions`, `corollary_ift2assumption3`, `thm52CounterF_elim_not_analyticAt`, `thm52CounterF_not_analyticSystemSolution` |
| Sec. 5 (Examples 5.1–5.4) | `SystemExamples.lean` | `ex51F_*`, `ex52F_*`, `ex52FDeriv_*`, `ex53F_*`, `ex53H2_polyCoeffTensor`, `ex54_*` |

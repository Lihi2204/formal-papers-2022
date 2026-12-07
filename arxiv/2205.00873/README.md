# A Generalization of Newton–Maclaurin's Inequalities (`arXiv:2205.00873`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`module` system) of Changyu Ren, *A Generalization of Newton–Maclaurin's
Inequalities* (`arXiv:2205.00873`). All statements are proved unconditionally in Lean with
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All items below refer to the compiled LaTeX source
main.tex (`arXiv:2205.00873`).

### 1. Theorem 1.1: Strictness on Non-Negative Tuples with Zeros

- **Source location**: `Theorem 1.1`, `main.tex` lines 100–110.
- **Note**: Theorem 1.1 states `(1.1)` and `(1.2)` for any non-negative $n$-tuple
  $x = (x_1, \dots, x_n)$ and adds that *"the inequality is strict unless all entries of $x$
  coincide."* When $x$ is non-negative but contains enough zero entries that $E_k(x) = E_{k+1}(x)
  = 0$, equality holds in both `(1.1)` and `(1.2)` even though the entries of $x$ do not all
  coincide.
- **Lean counterexample**: `Papers.arxiv_2205_00873.theorem_1_1_nonneg_counterexample` in
  [NewtonMaclaurin.lean](Papers/arxiv_2205_00873/NewtonMaclaurin.lean) takes $x = (1, 0, 0) \in \mathbb{R}^3$ (all entries
  non-negative, $x_0 \ne x_1$) and verifies $E_2(x) = E_3(x) = 0$, giving equality
  $E_2(x)^2 = E_1(x)E_3(x)$ in `(1.1)` and $E_2(x)^{1/2} = E_3(x)^{1/3}$ in `(1.2)` at $k = 2$.
- **Formalized statement**: For non-constant non-negative tuples, strictness in Newton's
  inequality `(1.1)` and the adjacent Maclaurin step `(1.2)` at index $k$ holds if and only if
  $E_k(x) > 0$, formalized in `Papers.arxiv_2205_00873.theorem_1_1_strict_of_pos` and
  `Papers.arxiv_2205_00873.theorem_1_1_strict_iff`; more generally, for $1 \le j < k \le n$,
  strictness $E_k(x)^{1/k} < E_j(x)^{1/j}$ holds whenever $E_j(x) > 0$
  (`Papers.arxiv_2205_00873.maclaurin_strict_of_pos`). In particular, strictness holds throughout
  whenever all entries $x_i$ are strictly positive (`esymmMean_pos_of_pos`).

### 2. Lemma 2.2: Multiplicity Lifting for $\partial_s F$ at $\alpha = 0$

- **Source location**: `Lemma 2.2`, `main.tex` lines 334–347.
- **Note**: Lemma 2.2 states that if a homogeneous bivariate polynomial $F(t, s)$ splits into
  real linear factors and a partial derivative $E$ obtained from $F$ has a multiple root $\alpha$,
  then $\alpha$ is also a root of multiplicity one higher in the polynomial from which $E$ is
  derived. When differentiating with respect to the second variable $s$ ($\partial_s F$) and evaluating
  at $s = 1$, a root at $\alpha = 0$ corresponds to powers of $t$ whose exponent is unchanged by
  $\partial_s$; consequently, a multiple root $\alpha = 0$ of $(\partial_s F)(t, 1)$ can have the same
  multiplicity in $F(t, 1)$ rather than multiplicity one higher.
- **Lean counterexample**: `Papers.arxiv_2205_00873.lemma_2_2_s_deriv_zero_counterexample` in
  [Sylvester.lean](Papers/arxiv_2205_00873/Sylvester.lean) takes the homogeneous degree-$3$ real-split form
  $F(t, s) = t^2 (t - s)$. Here $F(t, 1) = t^2 (t - 1)$ splits over $\mathbb{R}$ with degree $3$,
  $(\partial_s F)(t, 1) = -t^2$ is nonzero and has $\alpha = 0$ as a root of multiplicity $2$, and
  $F(t, 1)$ also has $0$ as a root of multiplicity $2$ (rather than $3$).
- **Formalized statement**: Multiplicity lifting holds unconditionally for $\partial_t F$ at all
  $\alpha \in \mathbb{R}$ (`rootMultiplicity_of_pderiv_zero`) and holds for $\partial_s F$ under the
  hypothesis $\alpha \ne 0$ (`rootMultiplicity_of_pderiv_one`). Because triple roots used in proving
  `(1.3)` satisfy $\alpha \ne 0$ whenever $E_k$ and $E_{k+1}$ do not both vanish, the deduction of
  Theorem 1.2's equality cases in [CubicReduction.lean](Papers/arxiv_2205_00873/CubicReduction.lean)
  (`all_eq_of_iterate_pderiv_rootMultiplicity`, `const_of_cubic_triple_root`) is unaffected once the
  $\alpha \ne 0$ guard is imposed.

### 3. Theorem 1.2 (and Lemma 2.1): Vanishing Denominators in Ratio Equality Conditions

- **Source location**: `Theorem 1.2`, `main.tex` lines 194–198 (and lines 398–403),
  and `Lemma 2.1`, `main.tex` lines 300–304.
- **Note**: Theorem 1.2 states that equality holds in `(1.3)` only if $x_1 = \dots = x_n$ or
  $$
  \frac{\alpha E_k(x) + E_{k+1}(x)}{\alpha E_{k-1}(x) + E_k(x)}
  = \frac{\alpha E_{k+1}(x) + E_{k+2}(x)}{\alpha E_k(x) + E_{k+1}(x)} = -\alpha.
  $$
  Similarly, Lemma 2.1 states the same ratio alternative for $n = 3$. When $\alpha E_k(x) + E_{k+1}(x)
  = 0$ and at least one of the outer combinations $\alpha E_{k-1}(x) + E_k(x)$ or
  $\alpha E_{k+1}(x) + E_{k+2}(x)$ vanishes, equality holds in `(1.3)` even when $x$ is neither
  constant nor has $n - 1$ entries equal to $-\alpha$, while the ratio condition is undefined in
  $\mathbb{R}$ due to zero denominators.
- **Lean counterexample**: `Papers.arxiv_2205_00873.theorem_1_2_eq_vanishing_counterexample` in
  [GeneralizedMaclaurin.lean](Papers/arxiv_2205_00873/GeneralizedMaclaurin.lean) takes $n = 4$, $k = 2$,
  $\alpha = 1$, and $x = (4, 0, 0, 0)$. Here $E_1 = 1$ and $E_2 = E_3 = E_4 = 0$, so equality holds
  in `(1.3)` ($0^2 = 1 \cdot 0$), $x_0 \ne x_1$, $x$ does not have $3$ entries equal to $-1$, and
  $\alpha E_2(x) + E_3(x) = 0$.
- **Formalized statement**: The ratio equivalence holds whenever both denominators $\alpha E_{k-1}(x)
  + E_k(x)$ and $\alpha E_k(x) + E_{k+1}(x)$ are nonzero
  (`generalized_newton_eq_ratio_iff_of_ne_zero` in [GeneralizedNewton.lean](Papers/arxiv_2205_00873/GeneralizedNewton.lean)),
  and the complete unguarded characterization (`generalized_newton_eq_iff`) adjoins the
  vanishing-denominator branch $\alpha E_k(x) + E_{k+1}(x) = 0 \land (\alpha E_{k-1}(x) + E_k(x)
  = 0 \lor \alpha E_{k+1}(x) + E_{k+2}(x) = 0)$. For `Lemma 2.1`, equality holds if and only if
  all three entries coincide or at least two entries equal $-\alpha$ (`lemma_2_1_eq_iff`,
  `lemma_2_1_eq_ratio_of_two_eq`).

## Source & Attribution

- **Title**: *A Generalization of Newton–Maclaurin’s Inequalities*
- **Author(s)**: Changyu Ren
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain
  Dedication.
- **Source**: https://arxiv.org/abs/2205.00873 (`arXiv:2205.00873v1`); DOI:
  https://doi.org/10.1093/imrn/rnad120; International Mathematics Research Notices
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication
  (https://creativecommons.org/publicdomain/zero/1.0/, legal code:
  https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0
  1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Main Results

All formalizable theorems, lemmas, and counterexamples in main.tex
are formalized in `namespace Papers.arxiv_2205_00873`:

- **Section 1 (Introduction & Classical Inequalities)**:
  - Elementary symmetric functions $\sigma_k(x)$ (`esymm`, `esymmZ`) and elementary symmetric means
    $E_k(x)$ (`esymmMean`, `esymmMeanZ`), linked to `MvPolynomial.esymm` and `TauCeti.esymmInt`.
  - **Theorem 1.1** (, eqs. `(1.1)`–`(1.2)`): Newton's inequality (`newton_ineq`),
    equality characterization when $E_k(x) \ne 0$ (`newton_eq_iff_const_of_ne_zero`), Maclaurin's
    inequality (`maclaurin_ineq`), and sharp strictness when $E_k(x) > 0$ (respectively
    $E_j(x) > 0$ for $j < k$; `theorem_1_1_strict_of_pos`, `theorem_1_1_strict_iff`,
    `maclaurin_strict_of_pos`, `esymmMean_pos_of_pos`), alongside counterexample
    `theorem_1_1_nonneg_counterexample`.
  - **Equation (1.6)**: quantitative Newton inequality $\sigma_k^2 - \sigma_{k-1}\sigma_{k+1} \ge
    \theta \sigma_k^2$ (`esymm_newton_theta`).
  - **Equation (1.5)**: counterexample $\alpha = (1, 0, 1)$, $x = (4, 4, 1/4, 1/4)$ yielding
    discrepancy $-825/1024 < 0$ (`section_1_counterexample`).
- **Section 2 (Generalized Newton–Maclaurin Inequalities)**:
  - **Lemma 2.1**: 3-variable sum-of-squares identity (`lemma_2_1_identity`),
    inequality (`lemma_2_1`), and equality characterizations (`lemma_2_1_eq_iff`,
    `lemma_2_1_eq_ratio_of_two_eq`).
  - **Lemma 2.2 & Reduction `(2.2)`**: Sylvester's
    root-preservation lemma under bivariate partial differentiation (`splits_pderiv_zero`,
    `splits_pderiv_one`, `splits_iterate_pderiv`), multiplicity lifting
    (`rootMultiplicity_of_pderiv_zero`, `rootMultiplicity_of_pderiv_one`), quadratic/cubic
    splitting (`quadratic_form_splits`, `cubic_splits_caseA`, `cubic_splits_caseB`), and
    triple-root collapse (`const_of_cubic_triple_root`).
  - **Theorem 1.2** (, eqs. `(1.3)`–`(1.4)`): generalized Newton inequality
    (`generalized_newton_ineq`), equality sufficiency for constant tuples and $(n-1)$-fold $-\alpha$
    tuples (`generalized_newton_eq_of_const_or_special`), sharp equality characterizations
    (`generalized_newton_eq_ratio_iff_of_ne_zero`, `generalized_newton_eq_iff`), and the
    generalized Maclaurin chain (`generalized_maclaurin_step`, `generalized_maclaurin_ineq`).
- **Section 3 (Sum-Hessian Quantitative Inequality)**:
  - **Lemmas 3.1–3.2**: algebraic positivity of the auxiliary
    binomial coefficients and residual quadratic coefficients (`lemma_3_1`, `lemma_3_2`), together
    with the three-variable quadratic decomposition (`lPoly_eq_decomp`, `L_fin3_ge_theta1`).
  - **Theorem 1.3** (, eq. `(1.7)`): quantitative inequality
    $(1-\theta)[\alpha\sigma_k + \sigma_{k+1}]^2 - [\alpha\sigma_{k-1} + \sigma_k]
    [\alpha\sigma_{k+1} + \sigma_{k+2}] \ge 0$ (`sum_hessian_newton_theta`) for all $n \ge 3$ and
    $0 \le k \le n - 1$, covering Subsection 3.1 (`theorem_1_3_k_zero`, `theorem_1_3_k_pred`,
    `theorem_1_3_n_three_k_one`) and Subsection 3.2.
  - **Remark 1.4**: endpoint counterexamples to `(1.3)` at $k = 0$ and $k = n - 1$
    (`remark_1_4_counterexample_zero`, `remark_1_4_counterexample_pred`).

Three minor boundary/vanishing-denominator hypotheses needed for strictness, multiplicity lifting,
and ratio equality criteria are documented with explicit Lean counterexamples and amended forms in
`## Formalization Notes`.

## File Structure

| Source section | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 1 definitions, Vieta & square identities | [Defs.lean](Papers/arxiv_2205_00873/Defs.lean) | `esymm`, `esymmZ`, `esymmMean`, `esymmMeanZ`, `prod_X_sub_C_eq_sum_esymmMean`, `sq_esymm_one`, `sq_esymm_pred`, `sq_esymm_two_fin3` |
| Section 2 (`Lemma 2.2`, Rolle & multiplicity lifting) | [Sylvester.lean](Papers/arxiv_2205_00873/Sylvester.lean) | `splits_derivative_of_splits`, `splits_pderiv_zero`, `splits_pderiv_one`, `splits_iterate_pderiv`, `rootMultiplicity_of_pderiv_zero`, `rootMultiplicity_of_pderiv_one`, `lemma_2_2_s_deriv_zero_counterexample` |
| Section 2 (`eq. (2.2)` homogenization & cubic reduction) | [CubicReduction.lean](Papers/arxiv_2205_00873/CubicReduction.lean) | `homogPoly`, `aeval_X_one_iterate_pderiv_homogPoly`, `quadratic_form_splits`, `cubic_form_splits`, `cubic_splits_caseA`, `cubic_splits_caseB`, `const_of_cubic_triple_root` |
| Section 1 (`Theorem 1.1`, `eqs. (1.1), (1.2), (1.6)`) | [NewtonMaclaurin.lean](Papers/arxiv_2205_00873/NewtonMaclaurin.lean) | `newton_ineq`, `newton_eq_iff_const_of_ne_zero`, `esymm_newton_theta`, `maclaurin_ineq`, `theorem_1_1_strict_of_pos`, `theorem_1_1_strict_iff`, `maclaurin_strict_of_pos`, `theorem_1_1_nonneg_counterexample` |
| Section 2 (`Lemma 2.1`, `Theorem 1.2`, `eq. (1.3)`) | [GeneralizedNewton.lean](Papers/arxiv_2205_00873/GeneralizedNewton.lean) | `lemma_2_1`, `lemma_2_1_eq_iff`, `generalized_newton_ineq`, `generalized_newton_eq_of_const_or_special`, `generalized_newton_eq_ratio_iff_of_ne_zero`, `generalized_newton_eq_iff` |
| Sections 1–2 (`Theorem 1.2` `eq. (1.4)`, `eq. (1.5)` & counterexamples) | [GeneralizedMaclaurin.lean](Papers/arxiv_2205_00873/GeneralizedMaclaurin.lean) | `generalized_maclaurin_step`, `generalized_maclaurin_ineq`, `esymmMean_fin4`, `section_1_counterexample`, `theorem_1_2_eq_vanishing_counterexample` |
| Section 3.2 (`Lemmas 3.1–3.2`, auxiliary parameters) | [SumHessianParams.lean](Papers/arxiv_2205_00873/SumHessianParams.lean) | `coeffA`, `coeffB`, `coeffC`, `coeffD`, `lemma_3_1`, `theta1`, `theta2`, `tParam`, `coeffA1`, `coeffA2`, `coeffA3`, `lemma_3_2` |
| Section 3 (`Theorem 1.3`, `Remark 1.4`, `eq. (1.7)`) | [SumHessianTheta.lean](Papers/arxiv_2205_00873/SumHessianTheta.lean) | `wPoly`, `vPoly`, `lPoly`, `lPoly_eq_decomp`, `L_fin3_ge_theta1`, `theorem_1_3_k_zero`, `theorem_1_3_k_pred`, `theorem_1_3_n_three_k_one`, `sum_hessian_newton_theta`, `remark_1_4_counterexample_zero`, `remark_1_4_counterexample_pred` |
| Umbrella re-export | [arxiv-2205.00873.lean](Papers/arxiv_2205_00873/) | Re-exports all eight modules |

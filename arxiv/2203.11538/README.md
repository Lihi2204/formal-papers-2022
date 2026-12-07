# Formalization of `arXiv:2203.11538`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the mathematical theory of isoparametric singularity extraction for 3D boundary element method (BEM) potential problems.

## Source & Attribution

- **Title**: *Isoparametric singularity extraction technique for 3D potential problems in BEM*
- **Author(s)**: Tadej Kanduc
- **Copyright**: Copyright © 2022 Tadej Kanduc (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.11538 (`arXiv:2203.11538v1`); DOI: https://doi.org/10.1016/j.cma.2022.115271; arXiv math.NA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Verification**: Every declaration in `Papers.arxiv_2203_11538` is verified with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms.
- **Coverage**: Formalizes all mathematical definitions, lemmas, propositions, theorems, corollaries, and remarks in Sections 2.1–2.5 and Appendices A.1–A.2 of `BEM3D_singExtraction.tex`, including the geometric decomposition figures `fig:Rxy_cases` (`Rxy_case1`–`Rxy_case5`) and `fig:Rxy_cases_T` (`Rxy_case1_T`–`Rxy_case5_T`), the recursion diagram `fig:recursionScheme`, and non-vacuity witnesses on the curved analytic regular surface `curvedWitnessSurface(x, y) = (x, y, x² + x y + y²)`.
- **Source-text discrepancies & repairs**: Five source discrepancies in Proposition 9, eqs. (11)–(12), Section 2.4.2 line 1073, Proposition 16, and Corollary 17 are refuted by explicit counterexamples and sharply repaired across all downstream theorems; see [Formalization Notes](#formalization-notes).
- **Non-theorem empirical content**: Section 3 (*Numerical tests*, `BEM3D_singExtraction.tex:1425–1706`) and the short *Conclusion* (`1708–1720`) present empirical MATLAB convergence plots on a spheroid mesh with no mathematical theorem statements.
- **Canonical shared carriers**: Built on `TauCeti.BinaryQuadraticForm ℝ`, `TauCeti.newtonianKernel 3`, `MvPolynomial.{eval, l1Norm, IsHomogeneous}`, `ParametricSurface.{paramTangent, normalCross, unitNormal, firstFundForm, surfaceAreaElement}`, `BoundaryElement.{greenKernel3D, doubleLayerKernel3D}`, `Quadrature.double_integral_affine_pullback_eq`, `BSpline.basis`, `NURBS.point`, `EuclideanSpace ℝ (Fin 2 | Fin 3)`, `ContDiffOn`, `iteratedFDeriv`, and `intervalIntegral`.

## Module Map

| Module | Paper Section | Contents |
| :--- | :--- | :--- |
| [`Papers.arxiv_2203_11538.Defs`](Papers/arxiv_2203_11538/Defs.lean) | Preliminaries | `IsPosDefForm`, `quadR2`, `quadR`, `formSwap`, `triShiftForm`, `formPoly`, `surfaceFirstForm`, `monomialTerm`, `zetaParam`, `puncturedDisk`, `SingularKernelSeries` |
| [`Papers.arxiv_2203_11538.Regularity`](Papers/arxiv_2203_11538/Regularity.lean) | Appendix A.1 | `zetaList`, Proposition 9 (`prop9_literal_n_plus_one_disproof` + sharp `iterPartial_monomialTerm_eq`), Lemma 10, Propositions 11–13 (`C^0`, `C^n`), uniform `iteratedFDeriv` bounds |
| [`Papers.arxiv_2203_11538.InnerIntegrals`](Papers/arxiv_2203_11538/InnerIntegrals.lean) | Appendix A.2 (Part 1) | Remark 8 (`formSwap`), Lemma 14 (`p = -1`), Lemma 15 (odd `p ≤ -3`, `q ∈ {0, 1}`), recurrence `(A.15)` (`innerAntideriv`, `outerAntideriv`) |
| [`Papers.arxiv_2203_11538.KernelExpansions`](Papers/arxiv_2203_11538/KernelExpansions.lean) | Sections 2.1–2.2 (Part 1) | 3D single/double-layer kernels `𝒢`, `ℋ`, `ℋ̄ = ℋ J`, eqs. (3)–(17), eqs. (11)–(12) counterexample/repair (`eqn11_missing_four_pi_counterexample`), `cPoly`, `dPoly`, `singleLayerKernelSeries`, `doubleLayerKernelSeries` |
| [`Papers.arxiv_2203_11538.KernelSeries`](Papers/arxiv_2203_11538/KernelSeries.lean) | Sections 2.1–2.2 (Part 2) | `HasExpGrowth` and punctured-disk convergence of `singleLayerKernelSeries` and `doubleLayerKernelSeries`, Remark 1 (flat affine surfaces), curved surface witness (`curvedWitnessSurface`) |
| [`Papers.arxiv_2203_11538.DomainSpeedup`](Papers/arxiv_2203_11538/DomainSpeedup.lean) | Sections 2.3–2.4, App. A FTC | Sub/div splittings, B-spline/NURBS decomposition, 5-case rectangle & triangle decompositions, triangle lookup-table counterexamples & repair (`eqn_tri_lookup_repaired`), rectangle/triangle FTC |
| [`Papers.arxiv_2203_11538.DoubleIntegrals`](Papers/arxiv_2203_11538/DoubleIntegrals.lean) | Appendix A.2 (Part 2a) | IBP for `I_{-1,0}^{(1)}`, Proposition 16 counterexamples (`prop16_p_neg_one_disproof`, `prop16_zeta_lt_neg_two_disproof`) and sharp repair (`doubleAntiderivBase`, `rectIntegral_eq_doubleAntideriv`) |
| [`Papers.arxiv_2203_11538.TriangleIntegrals`](Papers/arxiv_2203_11538/TriangleIntegrals.lean) | Appendix A.2 (Part 2b) | Corollary 17 counterexamples (`cor17_wrong_c_hat_disproof`, `cor17_missing_poly_disproof`) and sharp repair via `triShiftForm` (`doubleAntiderivTri`, `triTruncIntegral_eq_doubleAntideriv`) |
| [`Papers.arxiv_2203_11538.KernelSmoothness`](Papers/arxiv_2203_11538/KernelSmoothness.lean) | Section 2.5 (Part 1) | Series `ContDiffOn` API, Theorem 3 (`theorem3_subRegularized_smooth`), Corollary 4 (`cor4_truncKernel_*`), Remark 5 (`remark5_*`), Lemma 6 (`lemma6_inv_polyTerm_continuous`) |
| [`Papers.arxiv_2203_11538.DivisionSmoothness`](Papers/arxiv_2203_11538/DivisionSmoothness.lean) | Section 2.5 (Part 2) | Denominator/reciprocal derivative bounds, Theorem 7 (`theorem7_divRegularized_smooth`, single/double-layer cases), joint non-vacuity witnesses (`curvedWitness_sub_and_div_regularized_smooth`, `curvedWitness_doubleLayer_sub_and_div_smooth`) |
| [`Papers.arxiv_2203_11538`](Papers/arxiv_2203_11538/) | Umbrella Export | Root module exporting all ten submodules |

## Formalization Notes

During formalization of Tadej Kanduč, *"Isoparametric singularity extraction technique for 3D potential problems in BEM"* (`arXiv:2203.11538`, source file `BEM3D_singExtraction.tex`), five localized discrepancies were identified where literal source displays do not hold without sharp domain or algebraic adjustments. Each discrepancy is refuted by an explicit machine-checked counterexample under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and repaired sharply alongside all downstream theorems.

### 1. Proposition 9 (`pr:operations`) and Eqs. `(A.7)`–`(A.8)` (`eqn:der_Rxy`, `eqn:der_Rxy2`) — `BEM3D_singExtraction.tex:1851–1858, 1954–1962`

- **Source statement**: Differentiating a basis monomial $R(x,y)^p x^q y^r$ with respect to $x$ or $y$ (Proposition 9 bullet 2, and eqs. `(A.7)`–`(A.8)` inside the proof of Proposition 13 `pr:smooth`) is presented as a two-term sum (and `(n+1)`-term sum at order $n$) of functions of the same type $R^{p-2} \cdots$.
- **Discrepancy**: Differentiating $R^p x^q y^r$ where $R = \sqrt{a x^2 + b x y + c y^2}$ produces a third term proportional to $c \, q \, R^{p-2} x^{q-1} y^{r+2}$ whenever $q \ge 1$ and $c \ne 0$ (and symmetrically $a \, r \, R^{p-2} x^{q+2} y^{r-1}$ in $\partial_y$ when $r \ge 1$ and $a \ne 0$). Consequently, the literal two-term $n=1$ formula cannot match $\partial_x (R^{-3} x)$ on $Q(x,y) = x^2 + x y + y^2$.
- **Verified counterexample (`Regularity.lean`)**: `Papers.arxiv_2203_11538.prop9_literal_n_plus_one_disproof` proves that for $Q = \langle 1, 1, 1 \rangle$ (`isPosDefForm_unitHexForm`), no two-term linear combination $c_0 R^{p_0} x^{q_0} y^{r_0} + c_1 R^{p_1} x^{q_1} y^{r_1}$ agrees with $\partial_x(R(x,y)^{-3} x)$ on $\mathbb{R}^2 \setminus \{0\}$.
- **Sharp repair (`Regularity.lean`)**: Replaced the two-term ansatz with exact bivariate polynomial differential operators `diffXPoly`, `diffYPoly`, `diffPoly`, and `iterDiffPoly`. Theorem `iterPartial_monomialTerm_eq` proves that every $n$-th mixed partial derivative of $R^p x^q y^r$ on $\mathbb{R}^2 \setminus \{0\}$ equals `polyTerm Q (p - 2 * n) H`, where $H$ is homogeneous of degree $q + r + n$ with at most $2n + 1$ monomials, each preserving exact regularity $\zeta = \zeta(R^p x^q y^r) - n$. All regularity theorems (`prop13_polyTerm_smooth`, `prop13_smooth`, and downstream Section 2.5 theorems) follow from this repair.

### 2. Double-Layer Weight Normalization (Eqs. (11)–(12)) — `BEM3D_singExtraction.tex:498–506`

- **Source statement**: Eqs. (11)–(12) define $\bar{\mathcal{H}}(F(\mathbf{s}), F(\mathbf{t})) := \mathcal{H}(F(\mathbf{s}), F(\mathbf{t})) J(\mathbf{t})$ and equate it to $\langle F(\mathbf{s}) - F(\mathbf{t}), D_1 F(\mathbf{t}) \times D_2 F(\mathbf{t}) \rangle / \|F(\mathbf{s}) - F(\mathbf{t})\|^3$ and its Levi-Civita triple sum.
- **Discrepancy**: Because the 3D double-layer kernel $\mathcal{H}(\mathbf{x}, \mathbf{y}) = \partial \mathcal{G}(\mathbf{x}, \mathbf{y}) / \partial \mathbf{n}_{\mathbf{y}}$ carries the Newtonian factor $\frac{1}{4\pi}$ from eq. (3), the product $\mathcal{H}(F(\mathbf{s}), F(\mathbf{t})) J(\mathbf{t})$ carries the same factor $\frac{1}{4\pi}$, which is omitted on the right-hand side of eqs. (11)–(12).
- **Verified counterexample (`KernelExpansions.lean`)**: `Papers.arxiv_2203_11538.eqn11_missing_four_pi_counterexample` constructs $F(x,y) = (x, y, x^2 + y^2)$ (`quadGraph 1 0 1`, analytic at $\mathbf{s}$ and $\mathbf{t}$), $\mathbf{s} = (0,0)$, and $\mathbf{t} = (1,0)$, proving that `doubleLayerKernel3DParam F s t * surfaceAreaElement F t` is strictly unequal to $\langle F(\mathbf{s}) - F(\mathbf{t}), D_1 F(\mathbf{t}) \times D_2 F(\mathbf{t}) \rangle / \|F(\mathbf{s}) - F(\mathbf{t})\|^3$ and equals $(4\pi)^{-1}$ times that ratio.
- **Sharp repair (`KernelExpansions.lean`)**: Restored the exact $(4\pi)^{-1}$ normalization in `weightedDoubleLayerKernel_eq_mul_areaElement`, `doubleLayerKernel3DParam_mul_areaElement_eq`, `four_pi_mul_weightedDoubleLayerKernel`, and `weightedDoubleLayerKernel_eq_triple_sum`, aligning `doubleLayerKernelSeries` (`4 * π * ℋ̄`) and downstream Theorem 3 / Theorem 7 smoothings consistently with the single-layer normalization (`4 * π * 𝒢`).

### 3. Section 2.4.2 Triangle Lookup-Table Pullback — `BEM3D_singExtraction.tex:1073`

- **Source statement**: The lookup-table reduction of an origin-anchored triangle integral in Section 2.4.2 writes a scaling factor $a^{p/2}$ in front of $\int_0^1 \int_y^1 \cdots \, dx \, dy$.
- **Discrepancy**: Two typographical slips occur in the display at line 1073:
  1. The inner integration limits are printed $\int_0^1 \int_y^1 \cdots \, dx \, dy$ instead of the reference triangle $\int_0^1 \int_0^{1-y} \cdots \, dx \, dy$.
  2. The quadratic-form scaling factor uses the original coefficient $a = Q(1, 0)$ instead of the pulled-back leading coefficient $\bar{a} = Q(x_1, y_1)$ (`(triPullbackForm Q x₁ y₁ x₂ y₂).a`).
- **Verified counterexamples (`DomainSpeedup.lean`)**:
  - `Papers.arxiv_2203_11538.eqn_tri_lookup_L1073_disproof` evaluates $Q = \langle 1, 0, 1 \rangle$ under all standing assumptions ($p = -1 \le -1$ odd, $q = 1, r = 0$): for every $y \in (0, 1)$, $\int_0^{1-y} x R^{-1} \, dx = \sqrt{(1-y)^2 + y^2} - y \le \sqrt{1+y^2} - \sqrt{2} y = \int_y^1 x R^{-1} \, dx$ with strict inequality at $y = \frac{1}{2}$, so $\int_0^1 \int_0^{1-y} R^{-1} x \, dx \, dy < \int_0^1 \int_y^1 R^{-1} x \, dx \, dy$.
  - `Papers.arxiv_2203_11538.eqn_tri_lookup_L1073_factor_disproof` takes $Q = \langle 1, 0, 1 \rangle$, $(x_1, y_1) = (2, 0)$, $(x_2, y_2) = (0, 1)$, $p = -1$: $a^{p/2} = 1 \ne \frac{1}{2} = \bar{a}^{p/2}$.
- **Sharp repair (`DomainSpeedup.lean`)**: `Papers.arxiv_2203_11538.eqn_tri_lookup_repaired` proves the exact identity using `(triPullbackForm Q x₁ y₁ x₂ y₂).a ^ ((p : ℝ) / 2)` and reference-triangle limits $\int_0^1 \int_0^{1-y}$, building on `triIntegral_origin_pullback` and `IsPosDefForm.triNorm`.

### 4. Proposition 16 (`prn:I_pqr`) — `BEM3D_singExtraction.tex:2197–2233, 2328–2329`

- **Source statement**: Proposition 16 expresses the outer double antiderivative $F_{p,q,r}(x, y)$ of $R^p x^q y^r$ (odd $p \le -1$, $q, r \ge 0$) as a combination of $y^{\zeta_0+2} I_{-1,0}^{(1)}$ and $\sum_{\hat{p} \in \{p+2,\dots,-1\}} \sum_{\hat{r}=0}^{\zeta_0 - \hat{p} + 1} c_{\hat{p},\hat{r}} x^{\zeta_0 - \hat{p} - \hat{r} + 1} I_{\hat{p}, \hat{r}}^{(2)}$, omitting explicit lower bounds on $\zeta_0 = p + q + r$ and setting $\hat{p}$ starting at $p + 2$.
- **Discrepancy**:
  1. When $p = -1$, the literal range $\{p + 2, p + 4, \dots, -1\} = \{1, \dots, -1\}$ is empty, leaving no $I_{-1,\hat{r}}^{(2)}$ terms to balance the logarithmic derivative $y^{\zeta_0 + 2} \partial_y I_{-1,0}^{(1)}(x, y)$; e.g. for $p = -1, q = r = 0$, $c_0 y I_{-1,0}^{(1)}(x, y) + g(x) + h(y)$ cannot match $\partial_x \partial_y F = R^{-1}$.
  2. Without the regularity hypothesis $\zeta_0 \ge -1$ (for instance when $p = -3, q = r = 0$, so $\zeta_0 = -3$), the polynomial index range $0 \le \hat{r} \le \zeta_0 - (-1) + 1 = -1$ is empty, and $c_0 y^{-1} I_{-1,0}^{(1)}(x,y) + g(x) + h(y)$ cannot match $\partial_x \partial_y F = R^{-3}$.
- **Verified counterexamples (`DoubleIntegrals.lean`)**:
  - `Papers.arxiv_2203_11538.prop16_p_neg_one_disproof` and `prop16_p_neg_one_mixed_partial_disproof` for $Q = \langle 1, 0, 1 \rangle$, $p = -1, q = r = 0$.
  - `Papers.arxiv_2203_11538.prop16_zeta_lt_neg_two_disproof` and `prop16_zeta_lt_neg_two_mixed_partial_disproof` for $Q = \langle 1, 0, 1 \rangle$, $p = -3, q = r = 0$ ($\zeta_0 = -3$).
- **Sharp repair (`DoubleIntegrals.lean`)**: Replaced `{p + 2, ..., -1}` with `oddExponentSet p` ($\min(p + 2, -1) \le \hat{p} \le -1$, odd) and proved the sharp formula under `-1 ≤ zetaParam p q r` in `doubleAntiderivBase`, `hasDerivAt_doubleAntideriv` (explicitly tracking the pure-$y$ byproduct `cByprod * y^{(ζ₀+2).toNat}` from differentiating $y^{\zeta_0+2} I_{-1,0}^{(1)}$, which cancels across rectangular differences in `rectIntegral_eq_doubleAntideriv`), and `mixed_partial_doubleAntideriv`.

### 5. Corollary 17 — `BEM3D_singExtraction.tex:2334–2365`

- **Source statement**: Evaluating the outer antiderivative along the triangle hypotenuse $x = 1 - y$, Corollary 17 defines $\hat{a} := a$, $\hat{b} := b - 2a$, $\hat{c} := a + b + c$, and expresses $F_{p,q,r}^{[t]}(y)$ using the same sum over `oddExponentSet` and `outerAntideriv` with quadratic form $\hat{Q} = (\hat{a}, \hat{b}, \hat{c})$, without an explicit pure-$y$ polynomial correction $y^{\zeta_0+2}$.
- **Discrepancy**:
  1. Expanding $Q(1 - y, y) = a (1 - y)^2 + b (1 - y) y + c y^2 = a + (b - 2a) y + (a - b + c) y^2$ gives $\hat{c} = a - b + c$, not $a + b + c$. Using $a + b + c$ can even turn a strictly positive-definite form $Q$ into a degenerate form $\hat{Q}_{\mathrm{lit}}$ and fails the differentiation identity on $x = 1 - y$.
  2. Along $x = 1 - y$, the pure-$y$ derivative term `cByprod * (ζ₀ + 2) * y^{ζ₀ + 1}` generated by $\frac{d}{dy}\bigl[y^{\zeta_0+2} I_{-1,0}^{(1)}(1-y, y)\bigr]$ does not vanish or absorb into $I_{\hat{p},\hat{r}}^{(2)}(1, y)$, so a monomial proportional to $y^{\zeta_0 + 2}$ is required even when $\hat{Q}$ and $\hat{p} = -1$ are included.
- **Verified counterexamples (`TriangleIntegrals.lean`)**:
  - `Papers.arxiv_2203_11538.cor17_wrong_c_hat_not_posDef`, `cor17_wrong_c_hat_concrete_disproof`, and `cor17_wrong_c_hat_disproof`: on $Q = \langle 1, -4, 12 \rangle$ (positive definite), literal $\hat{Q}_{\mathrm{lit}} = \langle 1, -6, 9 \rangle$ is degenerate and no linear combination using $\hat{Q}_{\mathrm{lit}}$ (even with $\hat{p} = -1$ and $c_1 y$) differentiates to $y^2 I_{-3,0}^{(1)}(1-y, y)$ on $(0, 1/3)$.
  - `Papers.arxiv_2203_11538.cor17_missing_poly_disproof`: on $Q = \langle 1, 0, 1 \rangle$, $p = -1, q = r = 0$, even with the corrected `triShiftForm Q = ⟨1, -2, 2⟩` and $\hat{p} = -1$, no linear combination omitting $y^{\zeta_0+2}$ differentiates to $I_{-1,0}^{(1)}(1-y, y)$ on $(0, 1)$.
- **Sharp repair (`Defs.lean`, `TriangleIntegrals.lean`)**: Defined `triShiftForm Q = ⟨Q.a, Q.b - 2 * Q.a, Q.a - Q.b + Q.c⟩` (`IsPosDefForm.triShift`) and included `cByprod Q p q r * y ^ ((zetaParam p q r + 2).toNat)` in `doubleAntiderivTri`, proving `hasDerivAt_doubleAntiderivTri`, `triSubIntegral_eq_doubleAntideriv`, `doubleAntiderivAtZero`, `hasDerivAt_doubleAntiderivAtZero`, and `triTruncIntegral_eq_doubleAntideriv`.

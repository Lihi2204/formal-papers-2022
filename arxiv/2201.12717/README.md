# Maclaurin Integration: A Weapon Against Infamous Integrals (`arXiv:2201.12717v1`)

Complete, `sorry`-free Lean 4 formalization of Glenn Bruda, *Maclaurin Integration: A Weapon Against Infamous Integrals* (`arXiv:2201.12717v1`, submitted 2022-01-29, `math.GM`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2201_12717`.

## Formalization Notes

The notes below record mathematical subtleties and typographical formalization notes identified while formalizing Glenn Bruda, *Maclaurin Integration: A Weapon Against Infamous Integrals* (`arXiv:2201.12717v1`, `main.tex`).

### 1. Subsection 2.1 (`main.tex`, lines 285–296): $C^\infty$ Smoothness on $(0, 2)$ Is Necessary Only for Term Well-Definedness, Not Sufficient for Series Convergence

* **Source claim (`arXiv:2201.12717v1`, Subsection 2.1)**: The paper states that the Maclaurin Integration formula
  $$\int f(x)\,dx = -\sum_{u=0}^{\infty} \left(\frac{d^u}{dx^u}(x f(x)) \sum_{n=0}^{\infty} \frac{(1 - x)^{n + u + 1}}{\prod_{v=1}^{u+1}(n + v)}\right) + C$$
  is valid on $(0, 2)$ if:
  1. $f(x)$ is defined on $(0, 2)$,
  2. $f(x)$ is continuous on $(0, 2)$, and
  3. $x f(x)$ has derivatives of all orders on $(0, 2)$.
* **Mathematical obstruction**: In Subsection 1.3 (`main.tex`, lines 194–245), the author shows that the kernel tail $S_{N+1}(x) = \sum_{n=0}^\infty \frac{(1-x)^{n+N+2}}{\prod_{v=1}^{N+2}(n+v)}$ tends to $0$ as $N \to \infty$ for $x \in (0, 2)$, and concludes from this alone that the integral remainder $\int_1^x \frac{d^{N+1}}{dt^{N+1}}(t f(t)) S_N(t)\,dt$ vanishes. That conclusion requires the derivatives $\frac{d^u}{dx^u}(x f(x))$ not to grow faster than $|1 - x|^{-u}$, i.e. $t \mapsto t f(t)$ must be real-analytic at $x$ with radius of convergence exceeding $|1 - x|$ (in addition to vanishing of the integral remainder).
* **Explicit counterexample (`counterexample_smooth_divergent` in [`Formula.lean`](Papers/arxiv_2201_12717/Formula.lean))**: Consider
  $$f(x) = \frac{1}{x(x + 1/4)}$$
  on $(0, 2)$. Clearly $f$ is continuous on $(0, 2)$ and $x f(x) = (x + 1/4)^{-1}$ is $C^\infty$ on $(0, 2)$, satisfying all three conditions of Subsection 2.1. However, $x f(x)$ has a pole at $x = -1/4$ at distance $1/2 < |1 - 1/4| = 3/4$ from $x = 1/4$. At $x = 1/4$, the $u$-th Maclaurin Integration term satisfies
  $$|\text{maclaurinTerm}(f, u, 1/4)| \ge \frac{1}{u + 1} \left(\frac{3}{2}\right)^{u+1} \to +\infty,$$
  so the Maclaurin Integration series diverges at $x = 1/4 \in (0, 2)$.
* **Formalization resolution**: [`Formula.lean`](Papers/arxiv_2201_12717/Formula.lean) formalizes both:
  * the exact necessary-and-sufficient remainder theorem `maclaurin_integration_of_tendsto_remainder` (under summability and vanishing integral remainder),
  * the sharp analytic sufficiency theorems `maclaurin_integration_of_hasFPowerSeriesOnBall_of_eqOn`, `maclaurin_integration_of_hasFPowerSeriesOnBall`, and `maclaurin_integration_of_entire` (when $t \mapsto t f(t)$ extends analytically on a disk centered at $x$ of radius $R > |1 - x|$), and
  * the explicit disproof `counterexample_smooth_divergent` of the naive $C^\infty$ sufficiency claim.

### 2. Subsection 3.3 (`main.tex`, line 416): Stray Trailing Differential `dx` in Definition of $M(x)$

* **Source claim (`arXiv:2201.12717v1`, Subsection 3.3, line 416)**: The equation defining the doubly truncated approximation $M(x)$ is printed with a stray trailing differential $dx$ on the right-hand side:
  $$M(x) = -\sum_{u=0}^{p}\left(\frac{d^u}{dx^u}\left(\frac{x^6}{x^7+1}\right)\sum_{n=0}^{10}\frac{(1-x)^{n+u+1}}{\prod_{v=1}^{u+1}(n+v)}\right)dx.$$
* **Mathematical clarification**: As confirmed by the surrounding text (`main.tex`, line 418: *"show the value of $M(\frac{3}{2}) - M(\frac{1}{2})$ rounded to four decimal places"*), $M(x)$ is a scalar-valued function of $x$ obtained by truncating the outer sum at $p$ and the inner sum at $K = 10$ (no integration is performed on the right-hand side).
* **Formalization resolution**: `truncatedMaclaurinApprox p K x` in [`Applications.lean`](Papers/arxiv_2201_12717/Applications.lean) formalizes the intended scalar truncated sum without the stray differential, and `tendsto_truncatedMaclaurinApprox_inner` and `tendsto_truncatedMaclaurinApprox_diff` prove its convergence as $K \to \infty$ and $p \to \infty$.

## Source & Attribution

* **Title**: *Maclaurin Integration: A Weapon Against Infamous Integrals*
* **Author(s)**: Glenn Bruda
* **Source Version**: `arXiv:2201.12717v1` (`https://arxiv.org/abs/2201.12717`, submitted 2022-01-29)
* **Copyright**: Copyright © 2022 Glenn Bruda (retained under CC BY 4.0).
* **Source License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, `https://creativecommons.org/licenses/by/4.0/`, legal code: `https://creativecommons.org/licenses/by/4.0/legalcode`).
* **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see `https://creativecommons.org/licenses/by/4.0/legalcode`).
* **Modifications / Adaptation Notice**: Adapted (AI-generated Lean 4 formalization) from Glenn Bruda, *Maclaurin Integration: A Weapon Against Infamous Integrals*, `arXiv:2201.12717` (v1). Modifications: mathematical statements and proofs translated and formalized in Lean 4; no endorsement by or affiliation with the original author or copyright holders is implied.

## Module Structure

* [`Papers/arxiv_2201_12717.lean`](Papers/arxiv_2201_12717/): Top-level entry module exporting `Kernel`, `Formula`, and `Applications`.
* [`Papers/arxiv_2201_12717/Kernel.lean`](Papers/arxiv_2201_12717/Kernel.lean): Shifted geometric series on `(0, 2)` (Eqs. 1.1.1–1.1.2), iterated Maclaurin kernels `maclaurinKernel u x` ($S_u(x)$), truncated kernels `maclaurinKernelTrunc u K x` ($S_{u, K}(x)$), series terms `maclaurinTerm f u x`, differentiation identities `d/dx (-S_0(x)) = 1/x` and `d/dx (-S_{u+1}(x)) = S_u(x)`, integral representations, telescoping ratio bounds (Eq. 1.3.2), and vanishing of the tail kernel `lim_{N → ∞} S_{N+1}(x) = 0` on `(0, 2)` (Eq. 1.3.1).
* [`Papers/arxiv_2201_12717/Formula.lean`](Papers/arxiv_2201_12717/Formula.lean): Integration-by-parts step (Eq. 1.2.1), finite `N`-step and `3`-step Maclaurin expansions with explicit integral remainder (Eq. 1.2.2), main Maclaurin Integration series convergence theorems under vanishing integral remainder and under local/entire real-analyticity on `(0, 2)` (Section 2), antiderivative `+ C` differentiation, and the smooth non-analytic counterexample `f(x) = (x * (x + 1/4))⁻¹` disproving sufficiency of Subsection 2.1's `C^∞` conditions alone.
* [`Papers/arxiv_2201_12717/Applications.lean`](Papers/arxiv_2201_12717/Applications.lean): Weierstrass infinite product representation of `Real.Gamma` and Maclaurin Integration of `Real.Gamma` on `(0, 2)` (Subsection 3.1), Maclaurin Integration series and antiderivatives for `exp(x^2)` (Eq. 3.2.1), `exp(-x^2)`, `sin(x^2)`, and `cos(x^2)` (Subsection 3.2), and Maclaurin Integration of `x^5 / (x^7 + 1)` (Eq. 3.3.1), convergence of doubly truncated approximations `M_{p, K}(x)`, and rigorous enclosure `|∫_{1/2}^{3/2} x^5 / (x^7 + 1) dx - 0.3698| < 0.001` (Subsection 3.3).

## Source-to-Lean Correspondence

| Paper Location (`main.tex`, `arXiv:2201.12717v1`) | Lean Declaration (`Papers.arxiv_2201_12717`) |
|:--- |:--- |
| Section 1.1, Eq. (1.1.1) | `hasSum_geometric_Ioo` |
| Section 1.1, Eq. (1.1.2) | `hasSum_one_div_eq_one_sub_pow`, `one_div_eq_tsum_one_sub_pow`, `eq_mul_tsum_one_sub_pow` |
| Section 1.2, Eq. (1.2.1) | `maclaurin_ibp_step` |
| Section 1.2, Eq. (1.2.2) | `maclaurin_three_step_expansion`, `maclaurin_finite_expansion` |
| Section 1.3, Eq. (1.3.2) | `telescoping_ratio_prod`, `tendsto_ratio_test_factor` |
| Section 1.3, Eq. (1.3.1) | `abs_maclaurinKernel_le`, `tendsto_maclaurinKernel_zero` |
| Section 2, Formula | `maclaurin_integration_of_tendsto_remainder`, `maclaurin_integration_of_hasFPowerSeriesOnBall_of_eqOn`, `maclaurin_integration_of_hasFPowerSeriesOnBall`, `maclaurin_integration_of_entire`, `hasDerivAt_maclaurinSeries_add_const` |
| Subsection 2.1, Conditions | `counterexampleIntegrand`, `counterexample_smooth_divergent` |
| Subsection 3.1, Weierstrass Gamma | `weierstrassGammaFactor`, `gamma_nat_eq_factorial`, `weierstrass_gamma_tendsto`, `weierstrass_gamma_hasProd`, `gamma_eq_weierstrass_tprod`, `maclaurin_integral_gamma`, `maclaurin_integral_gamma_weierstrass` |
| Subsection 3.2, Eq. (3.2.1) & items 2–4 | `maclaurin_integral_exp_sq`, `maclaurin_integral_exp_neg_sq`, `maclaurin_integral_sin_sq`, `maclaurin_integral_cos_sq`, `hasDerivAt_maclaurinSeries_special_integrals` |
| Subsection 3.3, Eq. (3.3.1) & `M(x)` | `rationalExampleIntegrand`, `truncatedMaclaurinApprox`, `maclaurin_integral_rationalExample`, `tendsto_truncatedMaclaurinApprox_inner`, `tendsto_truncatedMaclaurinApprox_diff`, `integral_rationalExample_bounds` |

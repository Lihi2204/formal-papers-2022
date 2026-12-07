# Maclaurin Integration: A Weapon Against Infamous Integrals (`arXiv:2201.12717v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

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
* **Mathematical obstruction**: In Subsection 1.3 (`main.tex`, lines 194–245), the author shows that the kernel tail $S_{N+1}(x) = \sum_{n=0}^\infty \frac{(1-x)^{n+N+2}}{\prod_{v=1}^{N+2}(n+v)}$ tends to $0$ as $N \to \infty$ for $x \in (0, 2)$, and concludes from this alone that the integral remainder $\int_1^x \frac{d^{N+1}}{dt^{N+1}}(t f(t)) S_N(t)\,dt$ vanishes. That conclusion does not follow from $C^\infty$ smoothness alone: since $|S_u(t)| \le \frac{|1-t|^{u+1}}{(u+1)!(1 - |1-t|)}$, vanishing of the integral remainder requires the derivatives $\frac{d^u}{dt^u}(t f(t))$ not to grow faster than $u! \cdot r^{-u}$ for some $r > |1 - x|$ (for instance, when $t \mapsto t f(t)$ is real-analytic on a ball centered at $x$ of radius $R > |1 - x|$, which implies vanishing of the integral remainder as proved in `maclaurin_integration_of_hasFPowerSeriesOnBall`).
* **Explicit counterexample (`counterexample_smooth_divergent` in [`Formula.lean`](Papers/arxiv_2201_12717/Formula.lean))**: Consider
  $$f(x) = \frac{1}{x(x + 1/4)}$$
  on $(0, 2)$. Clearly $f$ is continuous on $(0, 2)$ and $x f(x) = (x + 1/4)^{-1}$ is $C^\infty$ on $(0, 2)$, satisfying all three conditions of Subsection 2.1. However, $x f(x)$ has a pole at $x = -1/4$ at distance $1/2 < |1 - 1/4| = 3/4$ from $x = 1/4$. At $x = 1/4$, the $u$-th Maclaurin Integration term satisfies
  $$|\text{maclaurinTerm}(f, u, 1/4)| \ge \frac{1}{u + 1} \left(\frac{3}{2}\right)^{u+1} \to +\infty,$$
  so the Maclaurin Integration series diverges at $x = 1/4 \in (0, 2)$.
* **Formalization resolution**: [`Formula.lean`](Papers/arxiv_2201_12717/Formula.lean) formalizes both:
  * the remainder convergence theorem `maclaurin_integration_of_tendsto_remainder` (proving sufficiency under summability and vanishing integral remainder),
  * the sharp analytic sufficiency theorems `maclaurin_integration_of_hasFPowerSeriesOnBall_of_eqOn`, `maclaurin_integration_of_hasFPowerSeriesOnBall`, and `maclaurin_integration_of_entire` (when $t \mapsto t f(t)$ extends analytically on a disk centered at $x$ of radius $R > |1 - x|$), and
  * the explicit disproofs `counterexample_smooth_divergent` and `not_maclaurin_formula_of_smooth` of the naive $C^\infty$ sufficiency claim.

### 2. Subsection 1.3 (`main.tex`, lines 190–192 and 211–245): Remainder Kernel Index and Ratio-Test Limit Order

* **Source details (`arXiv:2201.12717v1`, Subsection 1.3)**:
  * In the general $N$-step expansion at `main.tex`, line 191, the integral remainder after integrating by parts up to order $u = N$ is printed with kernel $S_{N+1}(x) = \sum_{n=0}^{\infty} \frac{(1-x)^{n+N+2}}{\prod_{v=1}^{N+2}(n+v)}$, whereas the preceding 3-step identity Eq. (1.2.2) (`main.tex`, lines 166–167, corresponding to $N = 2$) has kernel $S_2(x) = \sum_{n=0}^{\infty} \frac{(1-x)^{n+3}}{(n+1)(n+2)(n+3)} = S_N(x)$.
  * In the proof that $\lim_{N\to\infty} S_{N+1}(x) = 0$ (`main.tex`, lines 211–245), the Ratio Test writes $\lim_{n\to\infty}$ outside $\lim_{N\to\infty}$ inside the summand ratio and applies the limit to the factored $N$-dependent series.
* **Formalization resolution**: [`Formula.lean`](Papers/arxiv_2201_12717/Formula.lean) (`maclaurin_finite_expansion_Icc`, `maclaurin_finite_expansion`) proves the exact remainder $\int_1^x \frac{d^{N+1}}{dt^{N+1}}(t f(t)) S_N(t)\,dt$ matching Eq. (1.2.2), and [`Kernel.lean`](Papers/arxiv_2201_12717/Kernel.lean) evaluates the Ratio Test limit as $n \to \infty$ for each fixed index (`tendsto_ratio_test_factor`) and bounds $|S_u(x)| \le \frac{|1-x|^{u+1}}{(u+1)!(1 - |1-x|)}$ uniformly (`abs_maclaurinKernel_le`) to prove `tendsto_maclaurinKernel_zero`.

### 3. Subsection 3.3 (`main.tex`, line 416): Stray Trailing Differential `dx` in Definition of $M(x)$

* **Source claim (`arXiv:2201.12717v1`, Subsection 3.3, line 416)**: The equation defining the doubly truncated approximation $M(x)$ is printed with a stray trailing differential $dx$ on the right-hand side:
  $$M(x) = -\sum_{u=0}^{p}\left(\frac{d^u}{dx^u}\left(\frac{x^6}{x^7+1}\right)\sum_{n=0}^{10}\frac{(1-x)^{n+u+1}}{\prod_{v=1}^{u+1}(n+v)}\right)dx.$$
* **Mathematical clarification**: As confirmed by the surrounding text (`main.tex`, line 418: *"show the value of $M(\frac{3}{2}) - M(\frac{1}{2})$ rounded to four decimal places"*), $M(x)$ is a scalar-valued function of $x$ obtained by truncating the outer sum at $p$ and the inner sum at $K = 10$ (no integration is performed on the right-hand side).
* **Formalization resolution**: `truncatedMaclaurinApprox p K x` in [`Applications.lean`](Papers/arxiv_2201_12717/Applications.lean) formalizes the intended scalar truncated sum without the stray differential, and `tendsto_truncatedMaclaurinApprox_inner` and `tendsto_truncatedMaclaurinApprox_diff` prove its convergence as $K \to \infty$ and $p \to \infty$.

### 4. Subsection 3.3 (`main.tex`, lines 419–439): Numerical Table Rounding at $p = 1$

* **Source claim (`arXiv:2201_12717v1`, Subsection 3.3, line 426)**: In the seven-row numerical table for $M_{p, 10}(3/2) - M_{p, 10}(1/2)$ ($p = 0, \dots, 6$), the row $p = 1$ is printed rounded to four decimal places as `0.3222`.
* **Exact value**: The exact rational value at $p = 1$ is
  $$M_{1,10}(3/2) - M_{1,10}(1/2) = \frac{50985781744779227}{158217533990208000} \approx 0.3222511466,$$
  which lies $1.15 \times 10^{-6}$ above the rounding midpoint $0.32225$ and therefore rounds to `0.3223` (all other six rows $p = 0, 2, 3, 4, 5, 6$ match the table's four-decimal values `0.2661`, `0.3575`, `0.3852`, `0.3942`, `0.3862`, and `0.3733`).
* **Formalization resolution**: `truncatedMaclaurinApprox_table_exact` in [`Applications.lean`](Papers/arxiv_2201_12717/Applications.lean) certifies the exact rational values of all seven rows $p = 0, \dots, 6$, and `truncatedMaclaurinApprox_table` verifies the corresponding four-decimal bounds within $5 \times 10^{-5}$.

## Source & Attribution

* **Title**: *Maclaurin Integration: A Weapon Against Infamous Integrals*
* **Author(s)**: Glenn Bruda
* **Source Version**: `arXiv:2201.12717v1` (`https://arxiv.org/abs/2201.12717`, submitted 2022-01-29)
* **Copyright**: Copyright © 2022 Glenn Bruda (retained under CC BY 4.0).
* **Source License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, `https://creativecommons.org/licenses/by/4.0/`, legal code: `https://creativecommons.org/licenses/by/4.0/legalcode`).
* **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see `https://creativecommons.org/licenses/by/4.0/legalcode`).
* **Modifications / Adaptation Notice**: Adapted (AI-generated Lean 4 formalization) from Glenn Bruda, *Maclaurin Integration: A Weapon Against Infamous Integrals*, `arXiv:2201.12717` (v1). Modifications: mathematical statements and proofs translated and formalized in Lean 4; no endorsement by or affiliation with the original author or copyright holders is implied.

## Module Structure

* [`Papers/arxiv_2201_12717/Kernel.lean`](Papers/arxiv_2201_12717/Kernel.lean): Shifted geometric series on `(0, 2)` (Eqs. 1.1.1–1.1.2), iterated Maclaurin kernels `maclaurinKernel u x` ($S_u(x)$), truncated kernels `maclaurinKernelTrunc u K x` ($S_{u, K}(x)$), series terms `maclaurinTerm f u x`, differentiation identities `d/dx (-S_0(x)) = 1/x` and `d/dx (-S_{u+1}(x)) = S_u(x)`, integral representations, telescoping ratio bounds (Eq. 1.3.2), and vanishing of the tail kernel `lim_{N → ∞} S_{N+1}(x) = 0` on `(0, 2)` (Eq. 1.3.1).
* [`Papers/arxiv_2201_12717/Formula.lean`](Papers/arxiv_2201_12717/Formula.lean): Integration-by-parts step (Eq. 1.2.1), finite `N`-step and `3`-step Maclaurin expansions with explicit integral remainder (Eq. 1.2.2), main Maclaurin Integration series convergence theorems under vanishing integral remainder and under local/entire real-analyticity on `(0, 2)` (Section 2), antiderivative `+ C` differentiation, and the smooth (in fact real-analytic on `(0, 2)`) counterexample `f(x) = (x * (x + 1/4))⁻¹` whose local radius of convergence at `x = 1/4` is smaller than `|1 - x|` (`counterexample_smooth_divergent` and `not_maclaurin_formula_of_smooth`) disproving sufficiency of Subsection 2.1's `C^∞` conditions alone.
* [`Papers/arxiv_2201_12717/Applications.lean`](Papers/arxiv_2201_12717/Applications.lean): Weierstrass infinite product representation of `Complex.Gamma` on `ℂ \ ℤ_{≤0}` and `Real.Gamma` on `(0, ∞)` and Maclaurin Integration of `Real.Gamma` on `(0, 2)` (Subsection 3.1), Maclaurin Integration series and antiderivatives for `exp(x^2)` (Eq. 3.2.1), `exp(-x^2)`, `sin(x^2)`, and `cos(x^2)` (Subsection 3.2), and Maclaurin Integration of `x^5 / (x^7 + 1)` (Eq. 3.3.1), convergence of doubly truncated approximations `M_{p, K}(x)`, exact and 4-decimal verification of all seven numerical table rows `p = 0..6` (`K = 10`), and rigorous enclosure `|∫_{1/2}^{3/2} x^5 / (x^7 + 1) dx - 0.3698| < 0.001` (Subsection 3.3).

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
| Subsection 2.1, Conditions | `counterexampleIntegrand`, `counterexample_smooth_divergent`, `not_maclaurin_formula_of_smooth` |
| Subsection 3.1, Weierstrass Gamma | `weierstrassGammaFactor`, `weierstrassComplexGammaFactor`, `gamma_nat_eq_factorial`, `complex_gamma_nat_eq_factorial`, `weierstrass_gamma_tendsto`, `weierstrass_gamma_hasProd`, `gamma_eq_weierstrass_tprod`, `weierstrass_complex_gamma_tendsto`, `weierstrass_complex_gamma_hasProd`, `complex_gamma_eq_weierstrass_tprod`, `maclaurin_integral_gamma`, `maclaurin_integral_gamma_weierstrass` |
| Subsection 3.2, Eq. (3.2.1) & items 2–4 | `maclaurin_integral_exp_sq`, `maclaurin_integral_exp_neg_sq`, `maclaurin_integral_sin_sq`, `maclaurin_integral_cos_sq`, `hasDerivAt_maclaurinSeries_special_integrals` |
| Subsection 3.3, Eq. (3.3.1) & `M(x)` | `rationalExampleIntegrand`, `truncatedMaclaurinApprox`, `maclaurin_integral_rationalExample`, `tendsto_truncatedMaclaurinApprox_inner`, `tendsto_truncatedMaclaurinApprox_diff`, `truncatedMaclaurinApprox_table_exact`, `truncatedMaclaurinApprox_table`, `integral_rationalExample_bounds` |

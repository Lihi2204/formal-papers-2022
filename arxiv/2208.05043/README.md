# Formalization of `arXiv:2208.05043`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Quinn T. Kolt, Steven J. Kilner, and David L. Farnsworth, *"A table of Legendre-transformation pairs with methodologies for construction, authentication, and approximation of pairs"* (`arXiv:2208.05043`).

## Formalization Notes

Formalization notes on statement discrepancies and typographical slips observed in the compiled source of Quinn T. Kolt, Steven J. Kilner, and David L. Farnsworth, *"A table of Legendre-transformation pairs with methodologies for construction, authentication, and approximation of pairs"* (`arXiv:2208.05043`, `LegendreTransformationPairsWithBib.tex`).

### Statement Discrepancies (with Compiling Counterexamples and Repairs)

1. **Table 1, Part III, Entry `III.19` ($f(x) = \sinh^2 x$, line 810)**
   - **Printed statement**: Lists $g(m) = \frac{1}{2}\bigl(m\ln(m + \sqrt{m^2 + 1}) - 1 - \sqrt{m^2 + 1}\bigr)$ as the Legendre transform of $f(x) = \sinh^2 x$.
   - **Note**: The constant term $-1$ corresponds to $\cosh^2 x = \sinh^2 x + 1$ rather than $\sinh^2 x$. At $x = 0$, $f'(0) = 0$ and $0 \cdot f'(0) - f(0) = 0$, whereas the printed expression evaluates at $m = 0$ to $-1$.
   - **Counterexample and formalization**: `Papers.arxiv_2208_05043.LegendreTransform.deriv_sinh_sq_zero_and_intercept` and `not_isLegendrePairOn_sinh_sq_printed` disprove the printed expression; `isLegendrePairOn_sinh_sq` and `isConvexLegendreOn_sinh_sq` establish the sharp pair with $+1$ in place of $-1$, namely $g(m) = \frac{1}{2}\bigl(m\ln(m + \sqrt{m^2 + 1}) + 1 - \sqrt{m^2 + 1}\bigr)$ on $\mathbb{R}$.

2. **Table 1, Part III, Entry `III.20` ($f(x) = \cosh^2 x$, line 811)**
   - **Printed statement**: Lists $g(m) = -\bigl(\sqrt{1 - m^2} + \ln m - \ln(1 + \sqrt{1 - m^2})\bigr)$ as the Legendre transform of $f(x) = \cosh^2 x$.
   - **Note**: At $x_0 = \frac{1}{2}\mathrm{arsinh}(1/4) > 0$, the slope $m_0 = f'(x_0) = \sinh(2x_0) = 1/4$ lies strictly in $(0, 1)$, so every square root and logarithm in the printed formula has a strictly positive argument; however, $x_0 m_0 - \cosh^2 x_0 < 0$, whereas the printed expression evaluates to a strictly positive real number.
   - **Counterexample and formalization**: `Papers.arxiv_2208_05043.LegendreTransform.cosh_sq_printed_counterexample` and `not_isLegendrePairOn_cosh_sq_printed` refute the printed formula; `isLegendrePairOn_cosh_sq` and `isConvexLegendreOn_cosh_sq` establish the global dual $g(m) = \frac{1}{2}\bigl(m\ln(m + \sqrt{m^2 + 1}) - 1 - \sqrt{m^2 + 1}\bigr)$ on $\mathbb{R}$.

3. **Table 1, Part III, Entry `III.21` ($f(x) = \ln(\sinh x)$ on $0 < x$, line 812)**
   - **Printed statement**: Prints $g(m) = \frac{m}{2}\ln\frac{1 + m}{1 - m} + \frac{1}{2}\ln(1 - m^2)$ with domain note $0 < x,\; m < 1$ (repeating the formula of Entry `III.22` for $\ln(\cosh x)$).
   - **Note**: For every $x > 0$, $f'(x) = \coth x > 1$, so $f'$ never takes values in $(-\infty, 1)$, and for every $m < 1$ the set $\{mx - \ln(\sinh x) \mid x > 0\}$ is neither bounded above nor bounded below.
   - **Counterexample and formalization**: `Papers.arxiv_2208_05043.LegendreTransform.one_lt_deriv_log_sinh`, `not_isLegendrePairOn_log_sinh_Iio_one`, and `not_bddAbove_and_not_bddBelow_log_sinh_of_lt_one` formalize this obstruction; `isLegendrePairOn_log_sinh` and `isConcaveLegendreOn_log_sinh` establish the concave Legendre pair on $(0, \infty)$ and $(1, \infty)$ with dual $g(m) = \frac{m}{2}\ln\frac{m + 1}{m - 1} + \frac{1}{2}\ln(m^2 - 1)$.

4. **Table 1, Part IV, Entry `IV.2` ($f(x) = \cos x$ on $\pi/2 < x < \pi$, $-1 < m < 0$, line 855)**
   - **Printed statement**: Lists $g(m) = m\,\mathrm{Cos}^{-1}\sqrt{1 - m^2} + \sqrt{1 - m^2}$ for $\pi/2 < x < \pi$ and $-1 < m < 0$.
   - **Note**: For $\pi/2 < x < \pi$, $\cos x = -\sqrt{1 - \sin^2 x} = -\sqrt{1 - m^2} < 0$, so $x = \arccos(-\sqrt{1 - m^2})$ rather than $\arccos(\sqrt{1 - m^2})$. Evaluating at $x = 3\pi/4$ ($m = -\sqrt{2}/2$) gives $x m - \cos x = \frac{\sqrt{2}}{2}(1 - \frac{3\pi}{4})$, whereas the printed expression yields $\frac{\sqrt{2}}{2}(1 - \frac{\pi}{4})$.
   - **Counterexample and formalization**: `Papers.arxiv_2208_05043.LegendreTransform.cos_Ioo_pos_printed_dual_ne` disproves the printed formula at $x = 3\pi/4$; `isLegendrePairOn_cos_Ioo_pos` establishes the repaired pair with $g(m) = m\arccos(-\sqrt{1 - m^2}) + \sqrt{1 - m^2}$.

5. **Table 1, Part V, Entry `V.9` (Student's $t$-distribution with $\nu = 2$ degrees of freedom, line 995)**
   - **Printed statement**: Writes the closed-form cumulative distribution function as $\frac{\sqrt{2}}{4}\int_{-\infty}^x (1 + t^2/2)^{-3/2}\,dt = \frac{1}{2} + \frac{\sqrt{2}x}{4}(1 + x^2)^{-1/2}$.
   - **Note**: The factor $1/2$ multiplying $x^2$ inside the radical is omitted. Differentiating $\frac{1}{2} + \frac{\sqrt{2}x}{4}(1 + x^2/2)^{-1/2}$ yields $\frac{\sqrt{2}}{4}(1 + x^2/2)^{-3/2}$, whereas at $x = 1$ the printed formula evaluates to $\frac{1}{2} + \frac{1}{4}$ instead of $\frac{1}{2} + \frac{\sqrt{3}}{6}$.
   - **Counterexample and formalization**: `Papers.arxiv_2208_05043.LegendreTransform.studentT2CDF_one_ne_source_erratum` proves the inequality at $x = 1$; `studentT2CDF_eq_closed_form`, `isLegendrePairOn_studentT2CDF_Iio`, and `isLegendrePairOn_studentT2CDF_Ioi` formalize the true closed form and both Legendre-pair branches.

6. **Section 7 (`(u, v)`-space polar-reciprocal line conversion, line 477)**
   - **Printed statement**: Converts the line equation $ux + vy = 1$ (`\eqref{uv}`) to $(m, d)$-space via $m = -u/v$ and $d = 1/v$.
   - **Note**: Under the paper's convention $y = mx - d$ (Section 1, line 128), solving $ux + vy = 1$ for $y$ when $v \neq 0$ gives $y = (-u/v)x + 1/v = (-u/v)x - (-1/v)$, so $b = 1/v$ is the signed $y$-intercept in $y = mx + b$ whereas the negated intercept in $y = mx - d$ is $d = -1/v$.
   - **Counterexample and formalization**: `Papers.arxiv_2208_05043.LegendreTransform.uvLine_not_iff_slopeIntercept_pos_inv` proves that $ux + vy = 1$ is not equivalent to $y = (-u/v)x - 1/v$ for any $v \neq 0$; `uvLine_iff_slopeIntercept_b_of_ne_zero` and `uvLine_iff_slopeIntercept_d_of_ne_zero` formalize both the $(m, b)$ relation $b = 1/v$ and the repaired $(m, d)$ relation $d = -1/v$.

### Minor Typographical & Domain Notes

- **Section 3, equation `\eqref{lif}` (line 208)**: Prints $\mathcal{L}\{f(x)\}(m) = g(m) = mx(m) = f(x(m))$ with `$=$` in place of `$-$`; equation `\eqref{mff}` (line 218) immediately states the intended difference $m(f')^{-1}(m) - f((f')^{-1}(m))$.
- **Section 3, Method 4 vertical-shift display (line 289)**: Prints $\sup_x \{mx - (y(x) - a)\}$ in the intermediate step before concluding $\mathcal{L}\{y(x) + a\}(m) = \mathcal{L}\{y(x)\}(m) - a$; the identity itself is formalized in `IsLegendrePairOn.add_const` and `IsConvexLegendreOn.add_const`.
- **Section 5, equation `\eqref{usageex}` (lines 337–344)**: Line 337 introduces `\eqref{usageex}` as extending the first part of Entry `IV.1` ($\sin x$ on $-\pi/2 < x < 0$, convex, supremum $-(\pi/2)m + 1$ for $m \le 0$), whereas `\eqref{usageex}` displays $(\pi/2)m - 1$ for $m \le 0$, $m\arccos m - \sqrt{1 - m^2}$ for $0 < m < 1$, and $0$ for $1 \le m$, which is the concave supporting-line infimum of $\sin x$ on $[0, \pi/2]$ (the second part of Entry `IV.1`, formalized in `sinFullLegendre` and `isConcaveLegendreOn_sin_Icc`).
- **Table 1, Part I, Entry `I.12` (, line 706)**: When $f$ is differentiable and odd on a symmetric open domain containing $0$, $f'$ is even ($f'(-x) = f'(x)$) and hence not globally injective on the full symmetric domain; as noted in Section 5 (`Example \ref{conex}`) for $\sin x$, the dual curve comprises two opposite-sign branches $(g, -g)$ over the common slope range while the inverse relation $g^{-1}$ is even (`neg_branch_of_odd`, `even_slope_of_intercept_bijOn_of_odd`, `even_glued_dual_inv_of_odd_branches`).
- **Table 1, Part II, unit ramp entry $R(x) = \max\{0, x\}$ (line 741)**: Lists $0 < m \le 1$; at $m = 0$, $\sup_x(0 \cdot x - \max\{0, x\}) = 0$ is also attained (for all $x \le 0$), giving the full effective domain $0 \le m \le 1$ (`isConvexLegendreOn_max_zero_Ioc` and `isConvexLegendreOn_max_zero_Icc`).
- **Table 1, Part V, Entry `V.20` ($(x - 1)e^x$ on $-1 < x$, line 1034)**: The first occurrence of the principal Lambert branch prints $W_{-0}(m)$ with an extraneous minus sign for $W_0(m)$, while the second occurrence in the same entry prints $W_0(m)$ (`isLegendrePairOn_sub_one_mul_exp_Ioi`).

## Source & Attribution

- **Title**: *A table of Legendre-transformation pairs with methodologies for construction, authentication, and approximation of pairs*
- **Author(s)**: Quinn T. Kolt, Steven J. Kilner, David L. Farnsworth
- **Copyright**: Copyright © 2022 Quinn T. Kolt, Steven J. Kilner, David L. Farnsworth (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.05043 (`arXiv:2208.05043v1`); arXiv math.CA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, theorems, methodologies, worked examples, and Table 1 entries (Parts I–V) in the compiled LaTeX source (`LegendreTransformationPairsWithBib.tex`, `arXiv:2208.05043`). All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms, building on `Mathlib`, `TauCeti` (including `TauCeti.fenchelConjugate`), and `PaperLib` (including `Real.arcoth` in `PaperLib.Analysis.SpecialFunctions.Arcoth` and `Real.lambertWm1` in `PaperLib.Analysis.SpecialFunctions.LambertWm1`).

Where printed entries or displayed equations in `arXiv:2208.05043` contain typographical or domain discrepancies, both compiling counterexamples to the printed expressions and the sharp amended statements are formalized; see `## Formalization Notes` for details.

## Module Map

- [`Papers/arxiv_2208_05043.lean`](Papers/arxiv_2208_05043/): Umbrella module re-exporting all formalization modules.
- [`Defs.lean`](Papers/arxiv_2208_05043/Defs.lean): Parametric dual curves (`legendreSlope`, `legendreIntercept`, `legendreDualCurve`), classical differentiable Legendre pairs (`IsLegendrePairOn`), variational convex and concave Legendre–Fenchel pairs (`IsConvexLegendreOn`, `IsConcaveLegendreOn`), slope reciprocity, concavity preservation, involutivity, and Methods 1–4 with worked examples (Sections 1–3).
- [`Properties.lean`](Papers/arxiv_2208_05043/Properties.lean): Cubic-quadratic scaling reduction and all twelve operational rules in Table 1, Part I (`Properties`), including affine transformations, functional inversion, differentiation, definite integration, infimal convolution (`epi`-sum), quadratic regularization, and even/odd symmetry (Section 4 and Part I).
- [`Polynomials.lean`](Papers/arxiv_2208_05043/Polynomials.lean): Smoothness transfer, higher-derivative recursion (`legendreJetDeriv`), Taylor polynomial approximations (`x * sin x` around `0`), Clairaut's differential equation (`IsClairautSolutionOn`), integration-by-parts duality, `(m, b)`-space intercept transforms, and `(u, v)`-space polar-reciprocal line coordinates (Sections 6–7).
- [`Algebraic.lean`](Papers/arxiv_2208_05043/Algebraic.lean): All 17 algebraic Legendre-transformation pairs in Table 1, Part II (`Algebraic Functions`), covering power laws, semicircles, $\ell^p$ curves, hyperbolas, binomial power sums, piecewise-affine functions, unit ramp, rational functions, Huber loss, and general quadratics and cubics.
- [`ExponentialLog.lean`](Papers/arxiv_2208_05043/ExponentialLog.lean): Exponential, general-base exponential, logistic, centered logistic, logarithmic, logit, rational-logarithmic, algebraic-logarithmic, Fermi–Dirac, and Bose–Einstein pairs in Table 1, Part III (`III.1`–`III.15`).
- [`Hyperbolic.lean`](Papers/arxiv_2208_05043/Hyperbolic.lean): Hyperbolic and inverse hyperbolic pairs in Table 1, Part III (`III.16`–`III.27`), including domain-respecting counterexamples and repairs for $\sinh^2 x$, $\cosh^2 x$, and $\ln(\sinh x)$.
- [`Trigonometric.lean`](Papers/arxiv_2208_05043/Trigonometric.lean): Full supporting-line transform of $\sin x$, inflection and convexity/concavity analysis, and trigonometric Legendre-transformation pairs in Table 1, Part IV (`IV.1`–`IV.12`) (Section 5 and Part IV).
- [`InverseTrigLog.lean`](Papers/arxiv_2208_05043/InverseTrigLog.lean): Logarithmic-trigonometric, logarithmic-oscillatory, and inverse trigonometric pairs in Table 1, Part IV (`IV.13`–`IV.23`), including the Gudermannian identity $\arcsin(\tanh x) = \arctan(\sinh x)$.
- [`SpecialFunctions.lean`](Papers/arxiv_2208_05043/SpecialFunctions.lean): Error and complementary error functions and their inverses, standard normal CDF/Q-function/probit, Cauchy and Student's $t$-distributions, exponential and logarithmic integrals ($\mathrm{Ei}$, $\mathrm{li}$, $\mathrm{Li}$), and incomplete elliptic integrals of the first and second kinds in Table 1, Part V (`V.1`–`V.15`).
- [`BesselLambertGamma.lean`](Papers/arxiv_2208_05043/BesselLambertGamma.lean): Bessel function $J_0$, Lambert $W_0$ and $W_{-1}$ pairs, and lower and upper incomplete gamma functions $\gamma(r, x)$ and $\Gamma(r, x)$ in Table 1, Part V (`V.16`–`V.23`).
- `## Formalization Notes`: Summary of source statement discrepancies, compiling counterexamples, and repaired formalizations.

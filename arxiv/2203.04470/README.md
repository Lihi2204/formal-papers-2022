# General Null Lagrangians and Their Novel Role in Classical Dynamics (`arXiv:2203.04470v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

> Rupam Das and Zdzislaw E. Musielak, *"General Null Lagrangians and Their Novel Role in Classical Dynamics"*, *Physica Scripta*, Volume 97, Number 12, 2022 (`arXiv:2203.04470v2`, DOI: `10.1088/1402-4896/aca2fe`).

## Scope & Verification

All definitions, propositions, corollaries, examples, dynamical-system applications, and counterexample witnesses in `Papers/arxiv_2203_04470/` are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external `megatheorem` axioms, and zero unproved conjecture hypotheses. Every declaration in this formalization resides inside `namespace Papers.arxiv_2203_04470`.

Upstream variational, partial-derivative, and parametric-integral foundations are imported from:
- `PaperLib.Analysis.Calculus.PlanarPartial` (`partialFst`, `partialSnd`, `exists_potential_of_closed_rect`, `eq_of_partialFst_eq_zero`),
- `PaperLib.Analysis.Variational.EulerLagrange` (`TauCeti.lagrangianAction`, `TauCeti.intervalAction`, `TauCeti.IsActionStationary`, `TauCeti.isActionStationary_iff_eulerLagrange`),
- `TauCeti.Analysis.Calculus.ParametricIntegral` (`TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn`).

Typographical discrepancies identified in `Paper_rd_zm_v20.tex` (`arXiv:2203.04470v2`) are documented in `## Formalization Notes` alongside both compiling counterexamples to the literal printed expressions and proved amended statements.

## Module Map

| Module | Paper Sections | Highlights |
|:--- |:--- |:--- |
| `Papers/arxiv_2203_04470/Defs.lean` | Sec. 2 setup | 1D Lagrangian partial derivatives (`lagTimeDeriv`, `lagPosDeriv`, `lagMom`), `eulerLagrangeOp`, `IsNullLagrangianOn` / `IsNullLagrangian`, `affineVelLagrangian`, `genNullLagrangian`, `gaugeLagrangian`, linearity, locality, and `ContDiff` regularity APIs |
| `Papers/arxiv_2203_04470/Formalism.lean` | Sec. 2 (–) | Equivalence between `TauCeti.IsActionStationary` and vanishing of `eulerLagrangeOp`, endpoint-difference action identities for gauge Lagrangians, rectangular Poincaré converse (`exists_gauge_potential_of_isNullLagrangianOn`), and Section 2 standard/non-standard examples |
| `Papers/arxiv_2203_04470/Construction.lean` | Sec. 3.1 (–) | Generating-function characterization of null Lagrangians (Proposition 1), standard polynomial and trigonometric/exponential null examples, higher-harmonic operator `harmonicOp` and null Lagrangians (Proposition 2), and first-harmonic examples |
| `Papers/arxiv_2203_04470/Nonstandard.lean` | Sec. 3.2 (–) | Rational generating function `nsNullGen`, repaired non-standard null Lagrangian `nsNull1Lagrangian`, first harmonic `nsNull1Harmonic1Lagrangian`, rectangular gauge potential existence, and counterexamples for the printed auxiliary/denominator formulas |
| `Papers/arxiv_2203_04470/Composition.lean` | Sec. 4 & Sec. 6 (–, ) | Euler–Lagrange post-composition formula for `compLagrangian F L` (Proposition 3), `id`/`exp`/`log`/`inv` specializations, null-Lagrangian simplification (Corollary 1) and action-stationarity equivalence `d/dt [L_null] = 0`, explicit `nullEOM`, and higher-harmonic recurrence |
| `Papers/arxiv_2203_04470/ConstantDissipative.lean` | Sec. 5.1 & Sec. 5.2 (–) | Law of inertia (`inertiaNullLagrangian`), constant-coefficient dissipative operator `constCoeffDissipativeOp`, algebraic dichotomy, non-existence of velocity-affine null Lagrangians for the undamped harmonic oscillator, `dampedOscNullLagrangian`, and `quadDampingNullLagrangian` |
| `Papers/arxiv_2203_04470/TimeDependentSystems.lean` | Sec. 5.3 (–) | Time-dependent dissipative operator `timeDepDissipativeOp`, parametric integral coefficient `timeDepC` (with integration constant `c₀`), rigidity of time-dependent quadratic damping forcing constant `α₁` on open convex intervals, and `timeDepDampedOscNullLagrangian` |
| `Papers/arxiv_2203_04470/DisplacementSystems.lean` | Sec. 5.4 (–) | Displacement-dependent dissipative operator `dispDepDissipativeOp`, `spatialAntideriv`, `nullEOM_dispDep`, general and constant-`β₀` null conditions, and the three solvable subfamilies (`dispDepNullLagrangian`, `isNullLagrangianOn_dispDepNullLagrangian_case1`, `isNullLagrangianOn_dispDepNullLagrangian_case2`, `dispDepZeroBetaNullLagrangian`) |
| `Papers/arxiv_2203_04470/Comparison.lean` | Sec. 5.5 (–) | Three-way equation-of-motion equivalences comparing standard, non-standard, and null-derived Lagrangians for Newton's law of inertia, quadratic damping, and the damped harmonic oscillator, plus the reciprocal identity and  counterexample |

## Formalization Notes

The notes below record typographical and algebraic discrepancies in the compiled preprint source `Paper_rd_zm_v20.tex` (Rupam Das and Zdzislaw E. Musielak, *"General Null Lagrangians and Their Novel Role in Classical Dynamics"*, `arXiv:2203.04470v2`, published in *Physica Scripta* 97(12), 2022). Each item cites the exact location in `Paper_rd_zm_v20.tex`, pairs the literal printed expression with a compiling counterexample in `namespace Papers.arxiv_2203_04470` on smooth nonvanishing inputs satisfying the paper's standing assumptions, and points to the proved repaired declaration.

---

### 1. Section 3.2, Eqs.  and  (`Paper_rd_zm_v20.tex`, lines 519–522 & 536–544): Placement of `-f_1(t) f_3(t)` in `h_3(t)` vs. `h_4(t)`

- **Printed text**: In  (lines 519–522), the auxiliary time coefficients multiplying `t` and `1` in the numerator `h_3(t) t + h_4(t)` are written as
  `h_3(t) = \dot{f}_1(t) f_3(t) - f_1(t) \dot{f}_3(t) - f_1(t) f_3(t)` and `h_4(t) = \dot{f}_1(t) f_4(t) - f_1(t) \dot{f}_4(t)`, and the same `h_3(t), h_4(t)` are reused in .
- **Note**: Differentiating `f_2(t) x + f_3(t) t + f_4(t)` with respect to `t` produces `\dot{f}_2(t) x + \dot{f}_3(t) t + f_3(t) + \dot{f}_4(t)`, where `f_3(t)` carries power `t^0` rather than `t^1`. Placing `-f_1(t) f_3(t)` inside `h_3(t)` multiplies it by an extra factor of `t`. For smooth constant inputs `f_1 = f_2 = f_3 = 1`, `f_4 = 0`, `f = 0`, and `q(t) = 1` at `t = 2` (where all denominators equal `3 \neq 0` and `f_2(2) = 1 \neq 0`), the Euler–Lagrange operator evaluates to `1/9 \neq 0` on  and `1/27 \neq 0` on .
- **Counterexamples**: `printedNsNull1Lagrangian_not_null_h3_witness`, `printedNsNull1Harmonic1Lagrangian_not_null_h3_witness` (`Nonstandard.lean`).
- **Formalization**: Setting `h_3(t) = \dot{f}_1(t) f_3(t) - f_1(t) \dot{f}_3(t)` (`nsNullH₃`) and `h_4(t) = \dot{f}_1(t) f_4(t) - f_1(t) \dot{f}_4(t) - f_1(t) f_3(t)` (`nsNullH₄`) restores exact nullity in `isNullLagrangianOn_nsNull1Lagrangian` and `isNullLagrangianOn_nsNull1Harmonic1Lagrangian` (`Nonstandard.lean`).

---

### 2. Section 3.2, Eqs.  and  (`Paper_rd_zm_v20.tex`, lines 510 & 538): Coefficient `f_3(t)` vs. `f_2(t)` in the Second Denominator

- **Printed text**: In the bracketed logarithmic-rational term of both  (line 510) and  (line 538), the fraction `(f_3(t) t + f_4(t)) / (f_3(t) x + f_3(t) t + f_4(t))` is printed with `f_3(t) x` in the denominator instead of `f_2(t) x`.
- **Note**: Spatial integration of `\partial_t B(x, t)` for `B(x, t) = f_1(t) / (f_2(t) x + f_3(t) t + f_4(t))` produces the denominator `f_2(t) x + f_3(t) t + f_4(t)` throughout. For `f_1(t) = t`, `f_2 = 1`, `f_3 = 0`, `f_4 = 1`, `f = 0`, and `q(t) = 1` at `t = 0` (where all denominators are nonzero: `f_2(0) = 1`, `f_2(0) x + f_3(0) t + f_4(0) = 2`, and `f_3(0) x + f_3(0) t + f_4(0) = 1`), both printed Lagrangians have Euler–Lagrange value `-1/4 \neq 0`.
- **Counterexamples**: `printedNsNull1Lagrangian_not_null_denom_witness`, `printedNsNull1Harmonic1Lagrangian_not_null_denom_witness` (`Nonstandard.lean`).
- **Formalization**: Using `f_2(t) x + f_3(t) t + f_4(t)` in the denominator yields the null Lagrangians `nsNull1Lagrangian` and `nsNull1Harmonic1Lagrangian` (`Nonstandard.lean`).

---

### 3. Section 5.1 (`Paper_rd_zm_v20.tex`, lines 679 & 697): Constant Coefficients `B = c_1`, `C = c_2`, `f = c_3` in 

- **Printed text**: Line 697 states that choosing constants `B(x, t) = c_1`, `C(x, t) = c_2`, and `f(t) = c_3` in `L_{\mathrm{null}}(\dot{x}, x, t) = B(x, t)\dot{x} + C(x, t)x + f(t)` (, line 318, recalled at line 679) reduces the null Lagrangian to `L_{\mathrm{null}}(\dot{x}) = c_1 \dot{x}`.
- **Note**: Substituting constant `B = c_1` and `C = c_2` into the null condition `\partial B/\partial t = \partial(x C)/\partial x` gives `0 = c_2`. When `c_2 \neq 0` (for example `c_1 = 1`, `c_2 = 1`, `c_3 = 0`), the Euler–Lagrange operator equals `-c_2 \neq 0` and `(d/dt) L_{\mathrm{null}} = \ddot{x} + c_2 \dot{x}` rather than `\ddot{x}`. Moreover, reducing `L_{\mathrm{null}}` to `c_1 \dot{x}` requires `c_2 = 0` and `c_3 = 0`.
- **Counterexample**: `printedInertiaGenNull_not_null_witness` (`ConstantDissipative.lean`).
- **Formalization**: `isNullLagrangianOn_const_bcf_iff` and `isNullLagrangian_const_bcf_iff` prove that constant `(c_1, c_2, c_3)` yields a null Lagrangian if and only if `c_2 = 0`, and `inertiaNullLagrangian` sets `c_2 = c_3 = 0` (`ConstantDissipative.lean`).

---

### 4. Section 5.2, Eq.  (`Paper_rd_zm_v20.tex`, line 759): Omitted Factor `\beta_o` in the Damped-Oscillator Null Lagrangian

- **Printed text**: Equation  writes `L_{\mathrm{null}}(\dot{x}, x, t) = (\dot{x} + \frac{1}{2} x) B_o e^{\beta_o t / 2}` for the damped oscillator `\ddot{x} + \beta_o \dot{x} + \frac{1}{4}\beta_o^2 x = 0`.
- **Note**: Substituting `\gamma_o = \frac{1}{4}\beta_o^2` and `\alpha_o = 0` into `C(x, t) = (2 B_o \gamma_o / \beta_o) e^{\beta_o t / 2}` gives `C(x, t) = \frac{1}{2} \beta_o B_o e^{\beta_o t / 2}` (consistent with  in Section 5.5). Without `\beta_o` multiplying `\frac{1}{2} x`, at `B_o = 1` and `\beta_o = 2` along `q(t) = t e^{-t}` at `t = 0`, the printed expression has Euler–Lagrange value `1/2 \neq 0` and nonzero total time derivative `-1/2`.
- **Counterexample**: `printedDampedOscNullLagrangian_not_null_witness` (`ConstantDissipative.lean`).
- **Formalization**: `dampedOscNullLagrangian` restores the factor `\beta_o`, is globally null (`isNullLagrangian_dampedOscNullLagrangian`), and yields  via `eulerLagrangeOp_compLagrangian_dampedOscNull_eq_zero_iff` (`ConstantDissipative.lean`).

---

### 5. Section 5.4, Eq.  (`Paper_rd_zm_v20.tex`, line 908): Upper Integration Limit in `I_\alpha(x)`

- **Printed text**: Equation  writes `I_\alpha(x) = \int^t \alpha_2(\tilde{x})\,d\tilde{x}` with upper integration limit `t`.
- **Note**: In `B(x, t) = B_o e^{I_\alpha(x) + \beta_2(x) t / 2}`, reproducing the `\alpha_2(x)\dot{x}^2` term of  requires `\partial_x I_\alpha(x) = \alpha_2(x)`. Evaluating the upper integration limit literally at `t` instead of `x` makes `I_\alpha` a function of `t` alone (`t \mapsto \int_0^t \alpha_2(\tilde{x})\,d\tilde{x}`); for `B_o = 1`, `\alpha_2 = 1`, and constant `\beta_2 = 2`, the resulting `B_{\mathrm{printed}}(x, t) = e^{I_\alpha(t) + (\beta_2(x)/2) t}` is independent of `x`, giving `\partial_x B_{\mathrm{printed}}(x, t) = 0 \neq \alpha_2(x) B_{\mathrm{printed}}(x, t)` for every `(x, t) \in \mathbb{R}^2`.
- **Counterexample**: `printedEq19_false_witness` (`DisplacementSystems.lean`).
- **Formalization**: `spatialAntideriv` (`x \mapsto \int_{x_0}^x \alpha_2(u)\,du`) satisfies `HasDerivAt (spatialAntideriv α₂ x₀) (α₂ x) x` (`hasDerivAt_spatialAntideriv`), and `dispDepGen` takes a spatial antiderivative `Iα` satisfying `HasDerivAt Iα (α₂ x) x` (`DisplacementSystems.lean`).

---

### 6. Section 5.4, Eq.  (`Paper_rd_zm_v20.tex`, lines 924–927): Omitted Spatial Factor `x` in the General Displacement-Dependent Null Condition

- **Printed text**: Equation  prints the general compatibility relation for `(B, C)` in  and  as
  `\frac{1}{4}\frac{\beta_2^2(x)}{\gamma_2(x)} = 1 + \left[\frac{\gamma_2'(x)}{\gamma_2(x)} - \frac{\beta_2'(x)}{\beta_2(x)} + \alpha_2(x) + \frac{1}{2}\beta_2'(x) t\right]`, omitting the spatial factor `x` multiplying the bracketed sum (whereas  immediately below at lines 937–938 retains the factor `x` in `\frac{1}{4}\beta_o^2 = x \gamma_2'(x) + \gamma_2(x)[1 + \alpha_2(x) x]` upon setting `\beta_2(x) = \beta_o`).
- **Note**: By the product rule `\partial_x(x C(x, t)) = C(x, t) + x \partial_x C(x, t)`, dividing by `C(x, t)` multiplies `\partial_x C / C` by `x`. At `B_o = 1`, `\alpha_2 = 0`, `I_\alpha = 0`, `\beta_2 = 2`, `\gamma_2(x) = 1 + 1/x`, and `(x, t) = (2, 0)` (where `\beta_2(2) = 2 \neq 0` and `\gamma_2(2) = 3/2 \neq 0`), the null condition `\partial_t B = \partial_x(x C)` holds (`1 = 1`) and the left-hand side `\frac{1}{4}\frac{\beta_2(2)^2}{\gamma_2(2)}` equals `2/3`, whereas the printed right-hand side without the factor `x` evaluates to `1 + (-1/4)/(3/2) = 5/6 \neq 2/3`.
- **Counterexample**: `printedEq21_false_witness` (`DisplacementSystems.lean`).
- **Formalization**: `partialSnd_dispDepGen_eq_partialFst_iff` proves the exact characterization `(1 / 4) * (β₂ x ^ 2 / γ₂ x) = 1 + x * (deriv γ₂ x / γ₂ x - deriv β₂ x / β₂ x + α₂ x + (1 / 2) * deriv β₂ x * t)`, which specializes directly to  (`partialSnd_dispDepGen_constBeta_eq_partialFst_iff`) when `\beta_2` is constant (`DisplacementSystems.lean`).

---

### 7. Section 5.4, Eq.  (`Paper_rd_zm_v20.tex`, line 1024): Omitted Minus Sign in the Exponent of `\gamma_2(x)`

- **Printed text**: For the third special case `\beta_o = 0` (lines 991–1028), `B(x, t) = B_o e^{I_\alpha(x)}` (, line 994), `C(x, t) = B_o t \gamma_2(x) e^{I_\alpha(x)}` (, line 1001), and `L_{\mathrm{null}}(\dot{x}, x, t) = B_o [\dot{x} + x t \gamma_2(x)] e^{I_\alpha(x)}` (, line 1008), equation  (line 1024) prints the condition on `\gamma_2(x)` as `\gamma_2(x) = \frac{\tilde{c}_3}{x} e^{I_\alpha(x)}`.
- **Note**: Since `\partial_t B(x, t) = 0`, nullity requires `\partial_x [x C(x, t)] = B_o t \frac{d}{dx}[x \gamma_2(x) e^{I_\alpha(x)}] = 0`, i.e., `x \gamma_2(x) e^{I_\alpha(x)} = \tilde{c}_3`, which solves to `\gamma_2(x) = \frac{\tilde{c}_3}{x} e^{-I_\alpha(x)}` with a minus sign in the exponent. Substituting the printed `\gamma_2(x) = \frac{\tilde{c}_3}{x} e^{I_\alpha(x)}` into  gives `x t \gamma_2(x) e^{I_\alpha(x)} = \tilde{c}_3 t e^{2 I_\alpha(x)}`: for `B_o = 1`, `\tilde{c}_3 = 1`, `\alpha_2 = 1`, and `I_\alpha(x) = x`, along `q(t) = 1` at `t = 1`, `dispDepZeroBetaNullLagrangian` has Euler–Lagrange value `-2 e^2 \neq 0`.
- **Counterexample**: `printedEq29_not_null_witness` (`DisplacementSystems.lean`).
- **Formalization**: `dispDepZeroBeta_null_iff_exp_neg` proves that `\gamma_2(x) = (c_3 / x) e^{-I_\alpha(x)}` characterizes nullity on open convex intervals avoiding `0`, `isNullLagrangianOn_dispDepZeroBetaNullLagrangian` establishes nullity of , and `eulerLagrangeOp_compLagrangian_dispDepZeroBetaNull_eq_zero_iff` derives  (`DisplacementSystems.lean`).

---

### 8. Section 5.5, Eq.  (`Paper_rd_zm_v20.tex`, lines 1122–1124): Exponent Variable `x` vs. `t` in the Non-Standard Damped-Oscillator Lagrangian

- **Printed text**: Equation  prints `L_{\mathrm{nsd}}[\dot{x}, x, t] = e^{-\beta_o x / 2} / (\dot{x} + \frac{1}{2}\beta_o x)` for the damped oscillator `\ddot{x} + \beta_o \dot{x} + \frac{1}{4}\beta_o^2 x = 0`, and lines 1135–1137 state that `L_{\mathrm{nsd}}` is the exact reciprocal of `L_{\mathrm{null}}(\dot{x}, x, t) = c_3 (\dot{x} + \frac{1}{2}\beta_o x) e^{\beta_o t / 2}` when `c_3 = 1`.
- **Note**: With `x` instead of `t` in the numerator exponent `e^{-\beta_o x / 2}`, `L_{\mathrm{nsd}}` neither equals `(L_{\mathrm{null}})^{-1}` (at `\beta_o = 2`, `(t, x, v) = (1, 0, 1)`, the printed `L_{\mathrm{nsd}}` equals `1` whereas `(L_{\mathrm{null}})^{-1} = e^{-1}`) nor yields the damped-oscillator equation of motion (along the exact solution `q(t) = t e^{-t}` of `\ddot{x} + 2\dot{x} + x = 0`, the Euler–Lagrange operator of the printed `L_{\mathrm{nsd}}` at `t = 0` equals `1 \neq 0`).
- **Counterexample**: `printedDampedOscNonstandardLagrangian_erratum_witness` (`Comparison.lean`).
- **Formalization**: Replacing `x` by `t` in the numerator exponent defines `dampedOscNonstandardLagrangian`, which equals `(dampedOscNullLagrangian 1 β₀)⁻¹` identically (`dampedOscNonstandardLagrangian_eq_inv_null`) and yields the damped-oscillator equation of motion (`eulerLagrangeOp_dampedOscNonstandardLagrangian_eq_zero_iff` in `Comparison.lean`).

## Source & Attribution

- **Title**: *General Null Lagrangians and Their Novel Role in Classical Dynamics*
- **Author(s)**: Rupam Das, Zdzislaw E. Musielak
- **Copyright**: Copyright © 2022 Rupam Das, Zdzislaw E. Musielak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.04470 (`arXiv:2203.04470v2` / `arXiv:2203.04470`); DOI: https://doi.org/10.1088/1402-4896/aca2fe; Physica Scripta, Volume 97, Number 12, 2022 (Rank #164)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

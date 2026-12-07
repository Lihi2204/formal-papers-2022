# Exact Time-Dependent Solutions of a Fisher–KPP-Like Equation (`arXiv:2202.08915v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All line and equation references below refer to the compiled source `McCue__arXiv2020.tex` (`arXiv:2202.08915v1`).

### 1. Bessel Function `J_0` vs. Modified Bessel Function `I_0` in the Initial-Mass Equation

- **Compiled location**: Section 2.4, Equation `(14)`, line 177:
  $$\frac{1}{\beta} + 1 = J_0\!\left(\ln\!\left(\frac{\beta + u_0}{\beta}\right)\right) + L_0\!\left(\ln\!\left(\frac{\beta + u_0}{\beta}\right)\right).$$
- **Note**: Integrating the exact initial profile
  $$u(x, 0) = \beta\left[\exp\!\left(\ln\!\left(1 + \frac{u_0}{\beta}\right)\cos\!\left(\sqrt{1 + \beta}\,x\right)\right) - 1\right]$$
  over $0 < x < L = \pi / (2\sqrt{1 + \beta})$ with $\theta = \sqrt{1 + \beta}\,x$ and $a = \ln(1 + u_0 / \beta)$ gives
  $$\int_0^L u(x, 0)\,\mathrm{d}x = L\beta\left(\frac{2}{\pi}\int_0^{\pi/2} \mathrm{e}^{a\cos\theta}\,\mathrm{d}\theta - 1\right) = L\beta\bigl(I_0(a) + L_0(a) - 1\bigr),$$
  because $\mathrm{e}^{a\cos\theta} = \cosh(a\cos\theta) + \sinh(a\cos\theta)$ integrates to $\frac{\pi}{2}(I_0(a) + L_0(a))$, where $I_0$ is the **modified** Bessel function of the first kind rather than the ordinary Bessel function $J_0$.
- **Lean verification & repair (`Papers/arxiv_2202_08915/InitialMass.lean`)**:
  - `besselI_zero_add_modStruveL_zero_eq_intervalIntegral` and `integral_exactSolution_zero` establish the exact mass identity in terms of `Real.besselI 0` and `Real.modStruveL 0`.
  - `initialMass_eq_length_iff` and `existsUnique_initialPeak_mass_eq` prove the repaired algebraic equation $1/\beta + 1 = I_0(\ln((\beta + u_0)/\beta)) + L_0(\ln((\beta + u_0)/\beta))$ and the existence and uniqueness of $u_0 > 0$ for every $\beta > 0$.
  - `besselJ_zero_add_modStruveL_zero_ne_of_mass_eq` and `counterexample_eq_initialmasssolution_beta_one` prove that for every $\beta > 0$ and every mass-matching $u_0 > 0$ (in particular at $\beta = 1$), $J_0(\ln((\beta + u_0)/\beta)) + L_0(\ln((\beta + u_0)/\beta)) < 1/\beta + 1$ because $J_0(a) \le 1 < I_0(a)$ for $a > 0$.

### 2. Sign Convention in the `b`-Parameter Nonclassical Symmetry Ansatz

- **Compiled location**: Section 2.1, Equation `(9)`, line 118:
  $$u(x, t) = b\left[1 - \exp\!\left(\frac{\alpha}{\beta(b - 1)}\mathrm{e}^{-\beta t}\Psi(x)\right)\right].$$
- **Note**: For $D(u) = \frac{\beta(1 - b)}{\alpha(u - b)}$ in `(8)` (line 113) and $u^* = 0$, integrating $D(u')$ from $0$ to $u$ yields
  $$\int_0^u D(u')\,\mathrm{d}u' = \frac{\beta(1 - b)}{\alpha}\ln\!\left(1 - \frac{u}{b}\right) = -\frac{\beta(b - 1)}{\alpha}\ln\!\left(1 - \frac{u}{b}\right).$$
  Inverting $\int_0^u D(u')\,\mathrm{d}u' = \mathrm{e}^{-\beta t}\Psi(x)$ (`(6)`, line 101) produces $\alpha / (\beta(b - 1))$ with an opposite sign—equivalently $\alpha / (\beta(1 - b))$—so `(9)` as printed satisfies $\int_0^u D(u')\,\mathrm{d}u' = -\mathrm{e}^{-\beta t}\Psi(x)$. Because the Helmholtz equation $\Psi_{xx} + \alpha\Psi = 0$ is invariant under $\Psi \mapsto -\Psi$, `(9)` still solves the reaction-diffusion PDE, and at line 143 the choice $c_2 = -\beta\ln(1 + u_0/\beta)$ with $b = -\beta$, $\alpha = 1 + \beta$ cancels the minus sign and recovers `(3)` verbatim.
- **Lean verification & repair (`Papers/arxiv_2202_08915/NonclassicalSymmetry.lean`, `ExactSolution.lean`)**:
  - `integral_bFamilyDiffusivity_bFamilyAnsatz` and `bFamilyAnsatz_negates_transformation` verify that `bFamilyAnsatz` satisfies `(6)` with $-\Psi$, while `integral_bFamilyDiffusivity_bFamilyAnsatzRepaired` verifies the sign-repaired ansatz `bFamilyAnsatzRepaired`.
  - `satisfiesReactionDiffusion1D_bFamilyAnsatz`, `satisfiesReactionDiffusion1D_bFamilyAnsatzRepaired`, `exactSolution_eq_bFamilyAnsatz`, and `exactSolution_eq_bFamilyAnsatzRepaired` show that both forms solve the PDE and specialize identically to `exactSolution`.

### 3. Sign of the Second-Order Term in the Large-`β` Expansion of `R(u)`

- **Compiled location**: Section 2.3, display equation on line 162:
  $$D(u) \sim 1 - \frac{u}{\beta}, \quad R(u) \sim u(1 - u) + \frac{u^2(1 - u)}{2\beta}, \quad\mbox{as}\quad \beta \to \infty.$$
- **Note**: Expanding $\ln(1 + u/\beta) = \frac{u}{\beta} - \frac{u^2}{2\beta^2} + O(\beta^{-3})$ in $R(u) = \beta(1 - u)\ln(1 + u/\beta)$ yields a **minus** sign on the $O(\beta^{-1})$ correction:
  $$R(u) = u(1 - u) - \frac{u^2(1 - u)}{2\beta} + O(\beta^{-2}).$$
  In particular, for $0 < u < 1$ and $\beta > 0$, $R(u) < u(1 - u)$ strictly, so the correction approaches $u(1 - u)$ from below rather than from above.
- **Lean verification & repair (`Papers/arxiv_2202_08915/Asymptotics.lean`)**:
  - `tendsto_nonlinReaction_second_order_atTop` proves $\beta\bigl(R(u) - u(1 - u)\bigr) \to -u^2(1 - u)/2$ as $\beta \to \infty$, and `exists_abs_nonlinReaction_sub_second_order_le` establishes the $O(\beta^{-2})$ remainder bound.
  - `nonlinReaction_lt_logistic` ($R(u) < u(1 - u)$ on $(0, 1)$ for $\beta > 0$) and `not_tendsto_nonlinReaction_second_order_plus_atTop` ($u \notin \{0, 1\}$) disprove the printed `+` sign.

## Source & Attribution

- **Title**: *Exact time-dependent solutions of a Fisher-KPP-like equation obtained with nonclassical symmetry analysis*
- **Author(s)**: Scott W McCue, Bronwyn H Bradshaw-Hajek, Matthew J Simpson
- **Copyright**: Copyright © 2022 Scott W McCue, Bronwyn H Bradshaw-Hajek, Matthew J Simpson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.08915 (`arXiv:2202.08915v1`); arXiv nlin.SI (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all analytical definitions, nonclassical symmetry reductions, one-parameter exact time-dependent solutions, boundary and initial condition properties, extinction thresholds, large-`β` and small-`β` asymptotic expansions, initial-mass matching equations, and higher-dimensional radial generalizations in `McCue__arXiv2020.tex` (`arXiv:2202.08915v1`). All declarations live in `namespace Papers.arxiv_2202_08915` and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Numerical finite-difference / method-of-lines plots in Figure 1 are not simulated numerically; instead, the exact solutions and their analytical properties are proved symbolically. Three minor typographical sign or special-function discrepancies in the source TeX are documented with counterexamples and amended statements in `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2202_08915/Defs.lean` — Nonlinear diffusivity `D(u) = β / (u + β)`, reaction `R(u) = β (1 - u) ln(1 + u / β)`, two-parameter `b`-family functions, domain length `L(β) = π / (2 √(1 + β))`, exact solution `u(x, t)`, 1D and `n`-dimensional PDE predicates, strict concavity and unique maximizer of `R`, and verification of `TauCeti.PDE.IsFisherKPP`.
- `Papers/arxiv_2202_08915/NonclassicalSymmetry.lean` — Nonclassical symmetry reduction of `u_t = (D(u) u_x)_x + R(u)` to the Helmholtz equation `Ψ_xx + α Ψ = 0`, uniqueness/classification of positive-`α` Helmholtz modes, the `b`-parameter family and its sign-repaired transformation law, `n`-dimensional divergence-form reduction, and 2D/3D radially symmetric Bessel (`J_0`) and spherical Bessel (`j_0`) solutions.
- `Papers/arxiv_2202_08915/ExactSolution.lean` — Specialization of the nonclassical symmetry ansatz to the one-parameter family `u(x, t)`, `C^∞` regularity, classical PDE satisfaction, initial peak `u(0, 0) = u_0`, no-flux Neumann condition at `x = 0`, Dirichlet extinction condition at `x = L(β)`, spatial and temporal monotonicity, time-translation invariance, and uniform extinction as `t → ∞`.
- `Papers/arxiv_2202_08915/FourierCosineHelpers.lean` — Internal half-range odd-cosine Fourier series and Parseval identity helpers on `[0, L]` (`u_x(0) = 0`, `u(L) = 0`, `u_xx(L) = 0`).
- `Papers/arxiv_2202_08915/LateTimeHelpers.lean` — Internal analytical helpers for the 1D Fisher–KPP cosine supersolution barrier, positivity of `U_1`, and general linear `H¹` decay and uniform late-time asymptotics.
- `Papers/arxiv_2202_08915/FisherKPPLateTimeHelpers.lean` — Internal analytical helpers for 1D Fisher–KPP Duhamel variation-of-constants, `H¹` decay, and uniform late-time spatial asymptotics.
- `Papers/arxiv_2202_08915/DiskComparisonHelpers.lean` — Internal analytical helpers for the 2D nonlinear-diffusivity Kirchhoff parabolic comparison principle, Bessel-weighted mass decay, and uniform `O(exp(-β t))` extinction.
- `Papers/arxiv_2202_08915/LinearAndFisherKPP.lean` — Linearized Skellam problem (`u_t = u_xx + u`), separation-of-variables eigenmodes, modal ODE projections, sharp Wirtinger inequality and `L = π / 2` growth/extinction threshold, exponential `L²` and `H¹` decay and uniform/pointwise fundamental-mode late-time asymptotics `u ~ U_1 exp(-(π²/(4L²) - 1)t) cos(πx/(2L))` (with `U_1 > 0` for nontrivial data) for general classical linear and Fisher–KPP solutions on `(0, L)` (`L < π / 2`), and 2D disk extinction below `L < j_{0,1} / √(1 + β)` for both constant-diffusivity and general nonlinear-diffusivity `D(u) = β / (u + β)`, `R(u) = β (1 - u) ln(1 + u / β)` classical solutions.
- `Papers/arxiv_2202_08915/Asymptotics.lean` — Small-`u` linearization (`D(u) → 1`, `R(u) ~ u`), large-`β` asymptotic expansions of `D(u)`, `R(u)`, and `u(x, t)` (`β → ∞`), small-`β` domain limit (`L(β) → (π / 2)⁻` as `β → 0⁺`), and uniform late-time regime (`t ≫ 1 / β`).
- `Papers/arxiv_2202_08915/InitialMass.lean` — Half-period cosine-exponential integral representation of `I_0 + L_0` via modified Bessel and modified Struve functions, exact initial mass of `u(x, 0)` on `[0, L(β)]`, existence and uniqueness of the mass-matching peak `u_0 > 0` for every `β > 0`, and refutation of the printed `J_0` typo in favor of `I_0`.

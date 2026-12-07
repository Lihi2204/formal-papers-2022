# New nonlocal constants and first integrals for nonlinear Jacobi-type equations (`arXiv:2203.12219`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source checked: `Scomparin_Nonlocal_constants_Painleve.tex` (`arXiv:2203.12219`).

1. **Exponential sign pairing in autonomous Painlevé–Gambier nonlocal constants (, Eq. `\eqref{eq:r1}`, lines 213–215)**
   - **Note**: Substituting $\bar{B}(x) = \sqrt{\beta\gamma}\,x^{(n+1)/2}$ with $\gamma = 2/(\alpha - n - 1)$ into `\eqref{eq:I4}` gives $\frac{1}{2}\varphi'(x)\bar{B}(x) + \bar{B}'(x) = -\frac{1}{\gamma}\sqrt{\beta\gamma}\,x^{(n-1)/2}$. Thus the exponential argument $\mp \int_{t_0}^t (\frac{1}{2}\varphi'\bar{B} + \bar{B}')\,d\tau$ equals $\mp \sqrt{\beta/\gamma}\int_{t_0}^t x^{(n-1)/2}\,d\tau$ with the same $\pm$/$\mp$ sign pairing as `\eqref{eq:r1}` when $\gamma < 0$ (which holds for Painlevé–Gambier XVIII with $\gamma = -1$ and XXI with $\gamma = -4/3$), whereas when $\gamma > 0$ (such as Painlevé–Gambier XXII with $\gamma = 4$, where $\beta/\gamma = 1/4 > 0$) one has $-\frac{1}{\gamma}\sqrt{\beta\gamma} = -\sqrt{\beta/\gamma}$, reversing the $\mp$ sign in the exponent of `\eqref{eq:r1}`.
   - **Counterexample and formalization**: In `Papers/arxiv_2203_12219/AutonomousJacobi.lean`, `pgXXII_source_r1_ne_const` verifies on the smooth solution $x(t) = t^2$ on $(0, \infty)$ of Painlevé–Gambier XXII ($\ddot{x} - \frac{3}{4}x^{-1}\dot{x}^2 + 1 = 0$) that `pgAutNonlocalConstant 1 (3 / 2) 1 0 x 1 1 = 4 ≠ 2 = pgAutNonlocalConstant 1 (3 / 2) 1 0 x 1 2`, while `pgAutNonlocalConstant_const` proves constancy under `pgAutGamma α n < 0` (covering XVIII and XXI) and `autonomousNonlocalConstant_const` covers all signs of $\gamma$.

2. **Integral sign in the Painlevé–Gambier XX nonlocal constant (, lines 417–420)**
   - **Note**: For Painlevé–Gambier XX ($\ddot{x} - \frac{1}{2}x^{-1}\dot{x}^2 - 4x^2 - 2tx = 0$ with $\varphi = -\ln x$, $\eta(t, x) = -t^2 x$, and $\delta_2(t, x) = 2x^2$), we have $\partial_t\eta - \delta_2 = -2x(x+t)$ and $\partial_t(\partial_t\eta - \delta_2) = -2x$. Substituting into `\eqref{eq:Il}` gives
     $$\mathcal{I} = \frac{1}{2}\dot{x}^2 x^{-1} - 2x(x+t) - \int_{t_0}^t (-2x)\,d\tau = \frac{1}{2}\dot{x}^2 x^{-1} - 2x(x+t) + 2\int_{t_0}^t x\,d\tau,$$
     whereas line 419 prints $-2\smallint_{t_0}^t x\,dt$ (a minus sign before the integral instead of a plus sign).
   - **Counterexample and formalization**: In `Papers/arxiv_2203_12219/NonautonomousJacobiTimeIndep.lean`, `pgXXNonlocalConstant_const` proves constancy of the repaired functional `+ 2 * ∫ τ in t₀..t, x τ`, and `pgXXNonlocalConstant_source_formula_ne_const` proves on the Picard–Lindelöf local solution constructed in `exists_painleveGambierXXSol_witness` that the printed formula with `- 2 * ∫ τ in t₀..t, x τ` is not constant.

3. **Compatibility condition for $\partial_t\varphi \ne 0$ (Theorem `\ref{teo:xxkjkffx}`, Eq. `\eqref{eq:rr}`, lines 459–474)**
   - **Note**: In the proof of Theorem `\ref{teo:xxkjkffx}` (line 473), the derivation sets $k_\pm = \pm\rho_1$ and deduces `\eqref{eq:rr}` from $\partial_x k_\pm = 0$. From `\eqref{eq:k}` and `\eqref{eq:lopopo}`, one instead has $k_\pm = a e^\varphi \bar{B}_\pm = \pm 2\rho_1 / u$ where $u = \partial_t(2\ln|\partial_t\varphi| + \varphi) = 2\partial_t^2\varphi / \partial_t\varphi + \partial_t\varphi$. Consequently, the two conditions of `\eqref{eq:klk}` require $\partial_t k_\pm = 0$ (i.e. $\partial_t u = 0$) and $\partial_x k_\pm = \mp(\partial_t a \pm a b_\pm)e^\varphi$, which expands to
     $$\frac{2\rho_1'(x)}{u(t, x)} - \frac{2\rho_1(x)\,\partial_x u(t, x)}{u(t, x)^2} + \frac{\partial_t^2\varphi(t, x)}{\partial_t\varphi(t, x)} e^{\varphi(t, x)/2} + \frac{u(t, x)}{2}\frac{\rho_2(x)}{\rho_1(x)} = 0$$
     rather than `\eqref{eq:rr}`. (In the application of Subsection `\ref{eq:koprwrt}`, $\varphi(t, x) = t + x$, $\rho_1 = \varrho$, and $\rho_2 = 0$, so $u \equiv 1$, $\partial_t u = \partial_x u = 0$, $\rho_1' = 0$, and both conditions vanish identically.)
   - **Counterexample and formalization**: In `Papers/arxiv_2203_12219/NonautonomousJacobiTimeDep.lean`, `nonautonomousPtNe_errata_counterexample` constructs the smooth global solution $x(t) = -t - 2\ln((\sqrt{3}-1)/2)$ for $\varphi(t, q) = t + q$ and $\rho_1(q) = \rho_2(q) = 1$, showing that all hypotheses of Theorem `\ref{teo:xxkjkffx}` with `\eqref{eq:rr}` hold identically while $I(0) = 1 - \sqrt{3} \ne (1 - \sqrt{3})e^{(1+\sqrt{3})/4} = I(1)$, and `nonautonomousPtNeNonlocalConstant_const` proves invariance under the corrected compatibility conditions.

## Source & Attribution

- **Title**: *New nonlocal constants and first integrals for nonlinear Jacobi-type equations*
- **Author(s)**: Mattia Scomparin
- **Copyright**: Copyright © 2022 Mattia Scomparin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.12219 (`arXiv:2203.12219v2`); arXiv math.CA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes the theorems, nonlocal constants, first integrals, and Painlevé–Gambier applications of Mattia Scomparin, *New nonlocal constants and first integrals for nonlinear Jacobi-type equations* (`arXiv:2203.12219`). All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2203_12219`, building directly on `TauCeti.eulerLagrange1D` (`PaperLib.Analysis.Variational.NullLagrangian`) and planar partial derivatives `partialFst`/`partialSnd` (`PaperLib.Analysis.Calculus.PlanarPartial`).

Three statement discrepancies identified during formalization (in the sign pairing of Eq. `\eqref{eq:r1}` for $\gamma > 0$, the integral sign in the Painlevé–Gambier XX nonlocal constant of Subsection 3.1.1, and the compatibility condition `\eqref{eq:rr}` of Theorem `\ref{teo:xxkjkffx}`) are documented with compiling counterexamples and proved in amended form; see `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2203_12219.lean`: Root export module importing all four submodules.
- `Papers/arxiv_2203_12219/NonlocalConstants.lean`: Constancy on open preconnected intervals, Euler–Lagrange solution predicate `isEulerLagrangeSol`, and the Gorni–Zampieri nonlocal constant invariance theorem (`nonlocalConstant_const_of_eulerLagrange`, Theorem `\ref{teo:nonloconst}` / Eq. `\eqref{eq:nonlocGZ}`), plus a harmonic oscillator benchmark.
- `Papers/arxiv_2203_12219/AutonomousJacobi.lean`: Autonomous Jacobi ODE and Lagrangian, nonlocal constants $I_\pm$ (`autonomousNonlocalConstant_const`, Eq. `\eqref{eq:I4}`), first integral theorem (`autonomousFirstIntegral_const`, Theorem `\ref{teo:xxx}` / Eq. `\eqref{eq:I}`), and applications to Painlevé–Gambier equations XVIII, XXI, and XXII.
- `Papers/arxiv_2203_12219/NonautonomousJacobiTimeIndep.lean`: Non-autonomous Jacobi ODE and Nucci–Tamizhmani Lagrangian, nonlocal constant theorem for $\partial_t\varphi = 0$ (`nonautonomousPtZeroNonlocalConstant_const`, Theorem `\ref{teo:xxffx}` / Eq. `\eqref{eq:Il}`), autonomous reduction remark (`nonautonomousPtZero_autonomous_reduction`), and applications to Painlevé–Gambier equations IV and XX.
- `Papers/arxiv_2203_12219/NonautonomousJacobiTimeDep.lean`: Nonlocal constant theorem for $\partial_t\varphi \ne 0$ (`nonautonomousPtNeNonlocalConstant_const`, amended Theorem `\ref{teo:xxkjkffx}` / Eq. `\eqref{eq:lkj}`), local first-integral reduction (`nonautonomousPtNe_firstIntegral_remark`, Remark `\ref{rem:df}`), and explicit first integrals $\mathcal{I}, \mathcal{J}$ and closed-form solution for the exponential non-autonomous Jacobi equation.

# Formalization of `arXiv:2205.08823v1`: The BLUES Function Method for Second-Order PDEs

## Formalization Notes

The notes below record mathematical and notational discrepancies identified in Jonas Berx and Joseph O. Indekeu, *"The BLUES function method for second-order partial differential equations: application to a nonlinear telegrapher equation"* (`arXiv:2205.08823v1`, `BLUES_telegrapher16May_elsarticle.tex`).

### 1. Polynomial $t^3$ Coefficient in the First-Order Approximant $u^{(1)}(x,t)$ (Section 3, Eq. (22), line 299)

- **Location**: `BLUES_telegrapher16May_elsarticle.tex`, Section 3 (`sec:telegrapher`), Eq. (`eq:first-order_filled`), line 299.
- **Compiled statement**: For $\alpha = 1$ and initial conditions $f(x) = 1 + \sin x$, $g(x) = 0$, Eq. (22) prints
  $$u^{(1)}(x,t) = \sin x\left[e^{-t}(2t - (c^2 - 4)) - t^2 - (c^2 - 2)t + (c^2 - 3)\right] + \frac{1}{2}\cos(2x)\left[e^{-t} + t - 1\right] - \frac{1}{6}\left[3e^{-2t} - e^{-t}(6t^2 + 12t + 9) + (t^3 - 6t^2 + 9t)\right].$$
- **Note**: Evaluating the exact Duhamel integral from Eqs. (18)–(20) with $u^{(0)}(x,t) = \sin x + t + e^{-t}$ and $\mathcal{R}_x \mathbf{U}^{(0)}(x,t) = (0, c^2 u^{(0)}_{xx} - (u^{(0)})^2)^\top$, the constant-in-$x$ contribution to $\mathcal{R}_x \mathbf{U}^{(0)}(x,t)$ contains $-(t + e^{-t})^2 - \frac{1}{2}$, whose $-t^2$ term integrates against $(1 - e^{-(t-s)})$ to
  $$\int_0^t \left(1 - e^{-(t-s)}\right)(-s^2)\,ds = -\frac{t^3}{3} + t^2 - 2t + 2(1 - e^{-t}) = -\frac{1}{6}\left(2t^3 - 6t^2 + 12t - 12 + 12e^{-t}\right).$$
  Combining all constant-in-$x$ terms gives $-\frac{1}{6}[3e^{-2t} - e^{-t}(6t^2 + 12t + 9) + (2t^3 - 6t^2 + 9t)]$. The printed equation omits the factor of $2$ on $t^3$ (writing $t^3$ instead of $2t^3$), so the printed expression differs from the true first BLUES iterate by $-(t^3/6)$ for all $t \ne 0$, and fails the linear PDE identity $u^{(1)}_{tt} + u^{(1)}_t - c^2 u^{(0)}_{xx} + (u^{(0)})^2 = 1$ (leaving $-t - \frac{1}{2}$ instead of $0$).
- **Counterexample & Repair in Lean 4** (`Papers/arxiv_2205_08823/TrigExample.lean`):
  - `printedTrigFirstU`: Formalizes the printed formula from line 299.
  - `trigFirstU_sub_printedTrigFirstU`: Proves `trigFirstU c x t - printedTrigFirstU c x t = -(t ^ 3 / 6)`.
  - `printedTrigFirstU_ne_bluesIter`: Proves that at $(c, x, t) = (1, 0, 1)$, `printedTrigFirstU 1 0 1` is not equal to the first BLUES iterate (`bluesIter ... 1 0 1 0`).
  - `trigFirstU`, `trigFirstV`, `trigFirstApprox_eq`: Formalize the amended formula with `2 * t ^ 3` and prove exact equality with the first BLUES iterate for all $(c, x, t) \in \mathbb{R}^3$.

### 2. Derivative Order Index in Vector Reduction Prose (Section 2, line 135)

- **Location**: `BLUES_telegrapher16May_elsarticle.tex`, Section 2 (`sec:BLUES`), line 135.
- **Compiled statement**: Following Eq. (2) (`eq:nonlinear_operator_psi`), which introduces an $n$-component state vector $\mathbf{U} = (U_1, U_2, \dots, U_n)$ for an $n$th-order-in-time PDE, line 135 writes *"wherein $U_1 = u$, $U_2 = \partial u/\partial t$, ..., $U_n = \partial^n u/\partial t^n$"*.
- **Note**: For an $n$-component state vector starting with $U_1 = u$, the $n$th entry is $U_n = \partial^{n-1} u / \partial t^{n-1}$ (order $n - 1$, not $n$), so that $\partial_t U_n = \partial^n u / \partial t^n$ appears on the left-hand side of the first-order system $\partial_t \mathbf{U} - A\mathbf{U} = \boldsymbol{\psi}$. Section 3 (`sec:telegrapher`, line 224) uses the exact $(n - 1)$-order convention for $n = 2$, setting $\mathbf{U} = (u, v)^\top$ with $v = u_t$.
- **Resolution in Lean 4** (`Papers/arxiv_2205_08823/MatrixBlues.lean`): `companionMatrix` and `companion_bluesIter_deriv_tower` formalize the $n$-component tower with $0$-indexed entries $U_i = \partial_t^i u$ for $i \in \mathrm{Fin}\,n$ ($0 \le i \le n - 1$).

## Source & Attribution

- **Title**: *The BLUES function method for second-order partial differential equations: application to a nonlinear telegrapher equation*
- **Author(s)**: Jonas Berx, Joseph O. Indekeu
- **Copyright**: Copyright © 2022 Jonas Berx, Joseph O. Indekeu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.08823 (`arXiv:2205.08823v1`); DOI: https://doi.org/10.1016/j.padiff.2022.100392; Partial Differential Equations in Applied Mathematics 5, 100392   (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete Lean 4 formalization inside `namespace Papers.arxiv_2205_08823` of the analytical results in `BLUES_telegrapher16May_elsarticle.tex` (`arXiv:2205.08823v1`). The paper extends the Beyond Linear Use of Equation Superposition (BLUES) function method from first-order-in-time differential equations to $n$th-order-in-time PDEs via a companion-matrix first-order system, and applies the resulting iteration scheme to a quadratic nonlinear telegrapher equation.

## Module Map

- [`Papers/arxiv_2205_08823.lean`](Papers/arxiv_2205_08823/): Root umbrella re-exporting all three formalization modules.
- [`Papers/arxiv_2205_08823/MatrixBlues.lean`](Papers/arxiv_2205_08823/MatrixBlues.lean): Section 2 (`sec:BLUES`, Eqs. (1)–(11)) and Section 3 channel-decoupling remark:
  - `companionMatrix`: $n \times n$ companion matrix reducing an $n$th-order-in-time linear operator to a first-order system.
  - `linearTimeOp`, `residualOp`: Linear time-evolution operator $\mathcal{L}_t \mathbf{U} = \partial_t \mathbf{U} - A\mathbf{U}$ and residual operator $\mathcal{R}_x \mathbf{U} = \mathcal{L}_t \mathbf{U} - \mathcal{N}_{t,x} \mathbf{U}$.
  - `bluesKernel`, `bluesDuhamel`: Matrix exponential Green kernel $\exp(t A)$ and Duhamel integral representation $\exp(t A)\mathbf{C}(x) + \int_0^t \exp((t - t')A)\boldsymbol{\psi}(x, t')\,dt'$, proved via fundamental theorem of calculus and linear ODE uniqueness (`eq_bluesDuhamel_of_differentiable`).
  - `blues_fixedPoint_iff_sol`: Exact equivalence between the implicit BLUES residual equation $\mathbf{U} = \mathbf{U}^{(0)} + B * \mathcal{R}_x \mathbf{U}$ and solving the nonlinear system $\mathcal{N}_{t,x} \mathbf{U} = \boldsymbol{\psi}$ with $\mathbf{U}(x,0) = \mathbf{C}(x)$ (Eqs. (9)–(10)).
  - `bluesIter`, `bluesIter_channel_decoupling`, `companion_bluesIter_deriv_tower`: Recursive BLUES sequence $\mathbf{U}^{(n)}$, defect identity $\mathcal{L}_t \mathbf{U}^{(n)} = \boldsymbol{\psi} + \mathcal{R}_x \mathbf{U}^{(n-1)}$, decoupling of higher-order derivative channels into integrations against the last column of $\exp(t A)$, and preservation of the time-derivative tower $U^{(n)}_i = \partial_t^i u^{(n)}$.
- [`Papers/arxiv_2205_08823/Telegrapher.lean`](Papers/arxiv_2205_08823/Telegrapher.lean): Section 3 (`sec:telegrapher`, Eqs. (12)–(20)):
  - `linearTelegrapherOp`, `tendsto_linearTelegrapherOp_wave`, `tendsto_linearTelegrapherOp_diffusion`: Linear telegrapher operator $u_{tt} + \alpha u_t - c^2 u_{xx}$ and its wave ($\alpha \to 0$) and diffusion ($\alpha \to \infty$, $c^2/\alpha \to D$) limits.
  - `nonlinearTelegrapherOp`, `telegrapherCoeffMatrix`, `telegrapherResidualOp`, `telegrapher_firstOrder_iff`: Quadratic nonlinear telegrapher PDE $u_{tt} + \alpha u_t - c^2 u_{xx} + u^2 = 1$ with initial conditions $u(x,0) = f(x)$, $u_t(x,0) = g(x)$, and its equivalence with the two-component companion system.
  - `bluesKernel_telegrapherCoeffMatrix`, `bluesKernel_telegrapherCoeffMatrix_zero`: Closed-form matrix exponential $\exp(t A)$ (Eq. (18)) for $\alpha \ne 0$ and its undamped $\alpha = 0$ limit.
  - `telegrapherZerothApprox`, `bluesIter_zero_telegrapher`: Closed-form zeroth-order BLUES approximant $\mathbf{U}^{(0)}(x,t)$ (Eq. (20)).
- [`Papers/arxiv_2205_08823/TrigExample.lean`](Papers/arxiv_2205_08823/TrigExample.lean): Section 3 (`sec:telegrapher`, Eqs. (21)–(22)):
  - `trigZerothU`, `trigZerothV`, `trigZerothApprox_eq`: Closed-form zeroth approximant $\mathbf{U}^{(0)}(x,t) = (\sin x + t + e^{-t}, 1 - e^{-t})^\top$ for $\alpha = 1$, $f(x) = 1 + \sin x$, $g(x) = 0$ (Eq. (21)).
  - `trigFirstU`, `trigFirstV`, `trigFirstApprox_eq`: Exact closed-form first approximant $\mathbf{U}^{(1)}(x,t)$ (repaired Eq. (22)) proved by direct Duhamel integration of $\mathcal{R}_x \mathbf{U}^{(0)}$.
  - `printedTrigFirstU`, `trigFirstU_sub_printedTrigFirstU`, `printedTrigFirstU_ne_bluesIter`: Formal verification of the polynomial coefficient discrepancy in Eq. (22).
- `## Formalization Notes`: Documentation of mathematical/notational discrepancies in `arXiv:2205.08823v1`.

## Scope & Verification

All analytical definitions, operator equivalences, matrix exponential formulas, limiting regimes, and closed-form zeroth- and first-order BLUES approximants in Sections 2 and 3 of `arXiv:2205.08823v1` are proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Figures 1–3 (`Telegrapher_Xplot.pdf`, `Telegrapher_Tplot.pdf`, `Telegrapher_XplotBlues.pdf`) present numerical method-of-lines (`NDSolve`) and comparative series plots (ADM, VIM, HPM, GVIM) rather than mathematical theorems and are outside the analytical scope.

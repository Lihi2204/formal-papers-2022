# Lean 4 Formalization: *An approximate proximal numerical procedure concerning the generalized method of lines*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following typographical and statement discrepancies in Fabio Silva Botelho, *"An approximate proximal numerical procedure concerning the generalized method of lines"* (`arXiv:2205.15910v1`, `Numerical-LG-May-2022.tex`), were identified and resolved during formalization:

1. **Open vs. closed inequality signs in domain definition (Section 1, `Numerical-LG-May-2022.tex`, line 41)**:
   - *Source text*: After stating that $\Omega \subset \mathbb{R}^2$ is open, bounded, and connected, the display writes $\Omega = \{(x, y) \in \mathbb{R}^2 : y_1(x) \le y \le y_2(x),\, a \le x \le b\}$, which defines a closed subset of $\mathbb{R}^2$.
   - *Resolution*: Both the literal closed region (`closedDomain`) and the strict interior strip (`openDomain`, with $a < x < b$ and $y_1(x) < y < y_2(x)$) are formalized, with proofs that `openDomain` is open (`openDomain_isOpen`) and both sets are bounded (`closedDomain_isBounded`, `openDomain_isBounded`).

2. **Inductive elimination subscript (Section 2, `Numerical-LG-May-2022.tex`, line 98)**:
   - *Source text*: The inductive formula is printed as $u_n = a_n u_{n+1} + b_n T(u_n) + c_n + E_n$ with $T(u_n)$ on the right-hand side.
   - *Resolution*: Adding and subtracting $b_n T(u_{n+1})$ in the inductive step (lines 94–96) together with the error recurrence $E_n = a_n E_{n-1} + b_n (T(u_n) - T(u_{n+1}))$ (line 104, and subsequently used on lines 109 and 118) requires $T(u_{n+1})$ on the right-hand side: $u_n = a_n u_{n+1} + b_n T(u_{n+1}) + c_n + E_n$. This exact identity is formalized and proved in `exact_elimination_identity`.

3. **Boundary condition index on line $N - 1$ (Section 2, `Numerical-LG-May-2022.tex`, line 114)**:
   - *Source text*: The Dirichlet boundary condition at $y_2(x_{N-1})$ is printed as $u_{N-1}(y_1(x_{N-1})) = u_{N-2}(y_2(x_{N-1})) = 0$.
   - *Resolution*: As confirmed by the corresponding boundary condition for $u_{N-2}$ on line 121 ($u_{N-2}(y_1(x_{N-2})) = u_{N-2}(y_2(x_{N-2})) = 0$), the right endpoint condition on line $N - 1$ applies to $u_{N-1}$, namely $u_{N-1}(y_1(x_{N-1})) = u_{N-1}(y_2(x_{N-1})) = 0$ (`IsApproxBackwardSweep`).

4. **Extraneous factor $u$ and boundary label in polar BVP (Section 4, `Numerical-LG-May-2022.tex`, lines 155 and 158)**:
   - *Source text*: Line 155 prints $-\varepsilon(\partial_r^2 u + r^{-1}\partial_r u + r^{-2}\partial_\theta^2 u) u + \alpha u^3 - \beta u = f$, and line 158 writes $u = u_f(\theta)$ on $\partial \Gamma_2$ while line 162 defines $\partial \Omega_2 = \{(2, \theta) : 0 \le \theta \le 2\pi\}$.
   - *Resolution*: Both the Mathematica discretization (lines 206–215) and the standard polar Ginzburg–Landau PDE use the linear polar Laplacian $-\varepsilon(\partial_r^2 u + r^{-1}\partial_r u + r^{-2}\partial_\theta^2 u) + \alpha u^3 - \beta u = f$ (`polarGinzburgLandauOp`), with outer boundary condition on $\partial \Omega_2$.

5. **Derivative order in the seventh monomial of $u[10](x)$ (Section 4, `Numerical-LG-May-2022.tex`, line 241)**:
   - *Source text*: For $\varepsilon = 0.1$, the seventh term of $u[10](x)$ is printed as $+0.0016\, u_f[x]^2 u_f'[x]$.
   - *Resolution*: Under the Mathematica series truncation rules on lines 219–221 and the second-order angular derivative $D[u[m+1], \{x, 2\}]$ on line 212, no first-order derivative $u_f'[x]$ is generated from input $u[m8] = u_f[x]$; all corresponding expressions $u[20](x)$ through $u[90](x)$ (lines 244–315) carry $u_f[x]^2 u_f''[x]$, which spans the closed 8-dimensional jet algebra `TruncatedJet`.

## Source & Attribution

- **Title**: *An approximate proximal numerical procedure concerning the generalized method of lines*
- **Author(s)**: Fabio Silva Botelho
- **Copyright**: Copyright © 2022 Fabio Silva Botelho (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.15910 (`arXiv:2205.15910v1`); arXiv math.GM (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all analytical definitions, recurrences, algebraic elimination identities, error bounds, boundary-value uniqueness results, singular-limit equilibrium root analyses, and symbolic jet expansions in Fabio Silva Botelho, *"An approximate proximal numerical procedure concerning the generalized method of lines"* (`arXiv:2205.15910v1`), proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Planar domain and Ginzburg–Landau operators (`ProximalMethodOfLines.lean`)**: Formalizes strip-bounded planar domains $\Omega$ bounded between continuous graphs $y_1, y_2 : [a, b] \to \mathbb{R}$, proves openness and boundedness of the strict interior strip, states the weak/distributional Ginzburg–Landau equation $-\varepsilon \Delta u + \alpha u^3 - \beta u = f$ for $u \in W_0^{1,2}(\Omega)$ and $f \in L^2(\Omega)$ alongside the classical pointwise operator, and establishes the algebraic equivalence between the proximal partial finite-difference system and the three-term line recurrence.
- **Forward sweep, sharp bounds, and quantitative $O(1/K)$ error (`ProximalMethodOfLines.lean`)**: Formalizes the forward elimination sequences $a_n, b_n, c_n$ and residual sequence $E_n$, proves the sharp upper bounds $0 < a_n < (1 + K d^2 / \varepsilon)^{-1} < 1$ and $0 < b_n < \varepsilon / (K d^2)$, proves the exact elimination identity $u_n = a_n u_{n+1} + b_n T(u_{n+1}) + c_n + E_n$ together with the closed-form product-sum formula for $E_n$, and proves the quantitative bound $|E_n(y)| \le (M / K)(1 + \varepsilon / (K d^2))$.
- **Approximate backward line sweep and 1D BVP uniqueness (`ProximalMethodOfLines.lean`)**: Formalizes the decoupled line-by-line backward boundary-value sweep (`IsApproxBackwardSweep`), proves uniqueness of classical $C^2$ Dirichlet solutions on each vertical line via the interior-extremum second-derivative test (`lineBVP_unique_of_dirichlet`), and derives the exact residual decomposition between exact and approximate line sweeps (`exact_vs_approx_residual`).
- **Singular-limit cubic and polar symbolic jet iteration (`ProximalMethodOfLines.lean`, `PolarExpansionAndAsymptotics.lean`)**: Proves existence, uniqueness, and decimal bracketing $1.3247 < u_* < 1.3248$ of the real root of $u^3 - u - 1 = 0$ governing the interior plateau as $\varepsilon \to 0^+$ (Remarks in Sections 3 and 4), formalizes the polar annular Ginzburg–Landau operator and uniform radial grid, constructs the 8-dimensional commutative $\mathbb{R}$-algebra $\mathbb{R}[X, Y]/(X^4, Y^2)$ modeling the Mathematica series truncation in $(u_f, u_f'')$, and proves invariance of the 8-monomial jet expansion across all outer proximal iterations in Section 4.
- **Numerical computation boundary**: Floating-point surface plots (Section 3, Figures 1–3) and floating-point Mathematica polynomial tables (Section 4, lines 239–315) are numerical outputs rather than formal theorems; their underlying exact algebraic structures (the singular-limit equilibrium equation $u^3 - u - 1 = 0$ and the closed 8-monomial jet algebra) are formalized in full.

## Module Map

- `Papers/arxiv_2205_15910.lean`: Umbrella module re-exporting all formalized results.
- `Papers/arxiv_2205_15910/ProximalMethodOfLines.lean`: Planar domains, weak and classical Ginzburg–Landau operators, vertical-line discretization, forward recurrence bounds, exact elimination identity, $O(1/K)$ error bound, backward sweep uniqueness, and Section 3 equilibrium cubic root analysis.
- `Papers/arxiv_2205_15910/PolarExpansionAndAsymptotics.lean`: Equilibrium cubic root uniqueness/bracketing, polar annular operator and radial grid, 8-dimensional truncated symbolic jet algebra $\mathbb{R}[X, Y]/(X^4, Y^2)$, and Section 4 symbolic outer iteration invariance.
- `## Formalization Notes`: Typographical and statement discrepancies noted in `arXiv:2205.15910v1`.

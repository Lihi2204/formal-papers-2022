# Weierstrass Type Projective Riccati Equation Expansion Method and Solutions of KdV Equation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sirendaoreji, *"Weierstrass type projective Riccati equation expansion method and solutions of KdV equation"*, [`arXiv:2205.05766v1`](https://arxiv.org/abs/2205.05766) (`SD39.tex`).

## Mathematical Overview

1. **Projective Riccati Equations & Weierstrass-Type Solutions (Section 2, Equations `(2)`–`(12)`)**:
   - Models the Weierstrass differential equation $(w'(\xi))^2 = 4 w(\xi)^3 - g_2 w(\xi) - g_3$ together with its differentiated form $w''(\xi) = 6 w(\xi)^2 - g_2 / 2$ (`IsWeierstrassODE`) with invariants $g_2 = p^2 q^2 / 12$, $g_3 = p^3 q^3 / 216$, and proves that the real-axis restriction of Mathlib's `PeriodPair.weierstrassP` satisfies `IsWeierstrassODE`.
   - Constructs all four Weierstrass-type solutions $(F_k, G_k)$ ($k = 1, 2, 3, 4$) of the coupled projective Riccati system $F'(\xi) = p F(\xi) G(\xi)$, $G'(\xi) = q + p G(\xi)^2 - r F(\xi)$ (`IsProjectiveRiccatiSol`) together with their quadratic first integrals (`eq2:5`, `eq2:7`, `eq2:9`, and repaired `eq2:11`).
2. **Degenerate Weierstrass Conversion Formulas & Expansion Ansatz (Section 2, Equations `(13)`–`(20)`)**:
   - Proves that the four hyperbolic ($\theta > 0$: $\operatorname{sech}^2$, $\operatorname{csch}^2$) and trigonometric ($\theta < 0$: $\sec^2$, $\csc^2$) conversion formulas satisfy `IsWeierstrassODE (θ^2 / 12) (-θ^3 / 216)` on their natural domains, and specializes them at $\theta = -p q$ to match the invariants `(12)`.
   - Formalizes the general truncated projective Riccati series ansatz (`eq2:20`) and its $n = 2$ specialization (`eq3:3`).
3. **Traveling-Wave Reduction & Weierstrass-Type KdV Solutions (Section 3, Equations `(1)`–`(12)`)**:
   - Formalizes local classical solutions of the Korteweg–de Vries (KdV) equation $u_t + 6 u u_x + u_{xxx} = 0$ (`IsKdVLocalSol`) and proves the traveling-wave reduction $u(x, t) = u(x - \omega t)$ to $-\omega u'(\xi) + 6 u(\xi) u'(\xi) + u'''(\xi) = 0$ (`IsKdVTravelingODE`).
   - Derives the polynomial coefficient systems for Cases `(1)`–`(4)` (`KdVSystem1`–`KdVSystem4`), proves that the paper's parameter formulas (`eq3:4`, `eq3:6`, `eq3:8`–`eq3:9`, `eq3:11`) solve them, and proves that the resulting Weierstrass-type solutions (`eq3:5`, `eq3:7`, `eq3:10`, and repaired `eq3:12`) solve the KdV PDE.
4. **Explicit Solitary-Wave, Singular Solitary-Wave, and Periodic Solutions (Section 3)**:
   - Proves that all twelve explicit closed-form solutions $u_1^{(1)}$–$u_4^{(1)}$, $u_1^{(2)}$–$u_2^{(2)}$, $u_1^{(3)}$–$u_4^{(3)}$, and $u_1^{(4)}$–$u_2^{(4)}$ satisfy the KdV PDE on their regular open domains, proves the $q = -4$ specialization identities connecting $u_i^{(3)}$ to $u_j^{(1)}$, instantiates the parameter regimes from Figures 1–3, and provides compiling counterexamples for the source discrepancies documented in `## Formalization Notes`.
   - Section 4 of `SD39.tex` consists of concluding remarks summarizing Sections 2–3.

## Module Map

- [`Papers/arxiv_2205_05766/ProjectiveRiccati.lean`](Papers/arxiv_2205_05766/ProjectiveRiccati.lean): Weierstrass ODE, invariants (`eq2:12`), `PeriodPair.weierstrassP` bridge, and projective Riccati solutions (`eq2:3`–`eq2:11`).
- [`Papers/arxiv_2205_05766/DegenerateWeierstrass.lean`](Papers/arxiv_2205_05766/DegenerateWeierstrass.lean): Hyperbolic and trigonometric conversion formulas (`eq2:13`–`eq2:16`) and truncated expansion ansatz (`eq2:20`, `eq3:3`).
- [`Papers/arxiv_2205_05766/KdVMethod.lean`](Papers/arxiv_2205_05766/KdVMethod.lean): KdV PDE (`eq3:1`), traveling-wave reduction (`eq2:18`, `eq3:2`), determining systems `(1)`–`(4)`, parameter solutions (`eq3:4`, `eq3:6`, `eq3:8`, `eq3:11`), and Weierstrass-type KdV solutions (`eq3:5`, `eq3:7`, `eq3:10`, repaired `eq3:12`).
- [`Papers/arxiv_2205_05766/KdVSolutions.lean`](Papers/arxiv_2205_05766/KdVSolutions.lean): Explicit hyperbolic and trigonometric KdV solutions $u_i^{(1)}$–$u_i^{(4)}$, $q = -4$ specialization identities, Figure 1–3 parameter checks, and counterexamples to source misprints.
- `## Formalization Notes`: Detailed log of typographical/mathematical discrepancies identified in `arXiv:2205.05766v1`.

## Formalization Notes

The following mathematical and typographical discrepancies were identified in the compiled LaTeX source `SD39.tex` (`arXiv:2205.05766v1`, Sirendaoreji, *Weierstrass type projective Riccati equation expansion method and solutions of KdV equation*):

1. **Missing square in the Weierstrass differential equation (`SD39.tex`, Section 2, Equation `(eq2:2)`, line 94)**:
   - **Printed formula**: $\frac{dw}{d\xi} = 4 w^3 - g_2 w - g_3$.
   - **Discrepancy & repair**: The standard Weierstrass elliptic differential equation is $\left(\frac{dw}{d\xi}\right)^2 = 4 w^3 - g_2 w - g_3$, which is used throughout the remainder of the paper (e.g. to eliminate $(w')^2$ in Equations `(eq2:5)`, `(eq2:7)`, `(eq2:9)`, and `(eq2:11)`). For example, for the degenerate hyperbolic secant solution $w(\xi) = \frac{1}{12} - \frac{1}{4}\operatorname{sech}^2(\xi/2)$ (`eq2:13` with $\theta = 1$, $g_2 = 1/12$, $g_3 = -1/216$), at $\xi = -2$ we have $w'(-2) < 0$ whereas $4 w(-2)^3 - g_2 w(-2) - g_3 = (w'(-2))^2 > 0$. Moreover, `IsWeierstrassODE` explicitly includes the differentiated second-order equation $w''(\xi) = 6 w(\xi)^2 - g_2 / 2$ (which holds automatically wherever $w'(\xi) \neq 0$, as well as for `PeriodPair.weierstrassP` and all four degenerate conversion formulas) to exclude spurious constant simple-root solutions such as $w(\xi) \equiv pq/6$ that satisfy $(w')^2 = 4w^3 - g_2 w - g_3$ yet violate `(eq2:3)`.
   - **Formalization**: `IsWeierstrassODE` in `Papers/arxiv_2205_05766/ProjectiveRiccati.lean` formalizes $(w')^2 = 4 w^3 - g_2 w - g_3$ and $w'' = 6 w^2 - g_2 / 2$, and `erratum_eq2_2_counterexample` in `Papers/arxiv_2205_05766/KdVSolutions.lean` proves that the unsquared equation fails at $\xi = -2$.

2. **Denominator misprint in the quadratic identity for the fourth projective Riccati solution (`SD39.tex`, Section 2, Equation `(eq2:11)`, line 140)**:
   - **Printed formula**: $G^2(\xi) = -\frac{q}{p} + \frac{2r}{p} F(\xi) - \frac{p r^2 (p^2 + 4)}{q (p + 2)^2} F^2(\xi)$.
   - **Discrepancy & repair**: Differentiating $F_4(\xi)$ and $G_4(\xi)$ from `(eq2:10)` and eliminating $w(\xi)$ and $w'(\xi)$ yields denominator $q (p^2 + 2)^2$ rather than $q (p + 2)^2$ (which also matches the polynomial reduction coefficients later printed on line 396 of `SD39.tex`). For $(p, q, r) = (2, -1, 1)$ and $w(\xi) = \frac{1}{6} - \frac{1}{2}\operatorname{sech}^2(\frac{\sqrt{2}}{2}\xi)$ at $\xi = 0$, $F_4(0) = -3/4 \neq 0$ and $(p + 2)^2 = 16 \neq 36 = (p^2 + 2)^2$.
   - **Formalization**: `riccatiSol4_sq` in `Papers/arxiv_2205_05766/ProjectiveRiccati.lean` proves the amended identity with $q (p^2 + 2)^2$, and `erratum_eq2_11_counterexample` in `Papers/arxiv_2205_05766/KdVSolutions.lean` disproves the printed formula.

3. **Typographical coefficients in the $b_1, b_2$ terms of Case (3)'s algebraic determining system (`SD39.tex`, Section 3(3), lines 335–343)**:
   - **Printed formulas**:
     - Line 335: $65 b_2 p r^3 q + 260 b_2 p r^3$ (exact expansion coefficient: $60 b_2 p r^3 q + 240 b_2 p r^3$).
     - Line 337: $-19 b_2 p r q + 6 b_1 p r^2$ (exact expansion coefficient: $-15 b_2 p r q + 3 b_1 p r^2$).
     - Lines 339–340: $-14 b_1 p r^3 q - 56 b_1 p r^3 + 39 b_2 p r^2$ (exact expansion coefficient: $-12 b_1 p r^3 q - 48 b_1 p r^3 + 30 b_2 p r^2$).
     - Line 343: $-2 b_1 p q r + \dots$ (exact expansion coefficient: $-b_1 p q r + \dots$).
   - **Discrepancy & repair**: Expanding $-\omega u' + 6 u u' + u'''$ for $u(\xi) = a_0 + a_1 F + b_1 G + a_2 F^2 + b_2 F G$ using `(eq2:3)` and `(eq2:9)` yields the corrected coefficients above; on the branch $b_1 = b_2 = 0$ (`eq3:8`), every printed equation and every corrected equation agree identically.
   - **Formalization**: `KdVSystem3` in `Papers/arxiv_2205_05766/KdVMethod.lean` formalizes the exact determining equations, and `erratum_case3_system_counterexample` in `Papers/arxiv_2205_05766/KdVSolutions.lean` checks $(p, q, r, \omega, a_0, a_1, b_1, a_2, b_2) = (1, 1, 1, 0, 0, 0, 1, 0, 0)$ where the printed line-343 equation fails, and shows that shifting $a_0$ to $1/6$ satisfies the true $F^1 G^0$ coefficient equation while still violating the printed line-343 equation.

4. **Trailing constant term misprint in the fourth Weierstrass-type KdV solution (`SD39.tex`, Section 3(4), Equation `(eq3:12)`, line 434)**:
   - **Printed formula**:
     $$u(x, t) = \frac{144 p (p^2 q + \omega p + 12 q) \wp^2(\xi) + a \wp(\xi) + 864 q^2 \varepsilon \sqrt{-\frac{p^3 + 4p}{q}}\, \wp'(\xi) + a}{6 (p^2 q + 12 q + 12 p \wp(\xi))^2},$$
     followed on lines 435–436 by definitions of both $a$ and $b = q^2 (p^5 q + \omega p^4 - 36 p^3 q + 24 \omega p^2 + 144 \omega)$.
   - **Discrepancy & repair**: Substituting `(eq2:10)` and `(eq3:11)` into `(eq3:3)` produces $+ b$ (not $+ a$) as the constant term in the numerator (which also yields the explicit solutions $u_1^{(4)}$ and $u_2^{(4)}$ on lines 448–453 when substituting `(eq2:13)` and `(eq2:14)`). For $(p, q, \omega, \varepsilon) = (1, -1, 1, 1)$ and $w(\xi) = \frac{1}{12} - \frac{1}{4}\operatorname{sech}^2(\xi/2)$, $a = -2304 \neq 204 = b$, and replacing $+ b$ with $+ a$ changes the value at $(x, t) = (0, 0)$ and violates the KdV PDE $u_t + 6 u u_x + u_{xxx} = 0$ on $\mathbb{R} \times \mathbb{R}$ (evaluated at $(x, t) = (1, 0)$).
   - **Formalization**: `kdvWeierstrassSol4` in `Papers/arxiv_2205_05766/KdVMethod.lean` formalizes the amended formula with $+ b$, and `erratum_eq3_12_counterexample` in `Papers/arxiv_2205_05766/KdVSolutions.lean` proves that the printed $+ a$ formula fails `IsKdVLocalSol` on $\mathbb{R} \times \mathbb{R}$.

## Source & Attribution

- **Original Title**: *Weierstrass type projective Riccati equation expansion method and solutions of KdV equation*
- **Author**: Sirendaoreji
- **Source**: [`https://arxiv.org/abs/2205.05766`](https://arxiv.org/abs/2205.05766) (`arXiv:2205.05766v1`, `SD39.tex`)
- **Copyright**: Copyright © 2022 Sirendaoreji
- **License**: Creative Commons Attribution 4.0 International ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); full legal text at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Warranty Disclaimer**: Provided without warranties of any kind under CC BY 4.0 Section 5.
- **Adaptation Notice**: This Lean 4 formalization and accompanying documentation are an AI-generated adaptation of the original LaTeX preprint, translating and formalizing its mathematical definitions, equations, and proofs in Lean 4.
- **Non-Endorsement**: No endorsement of this adaptation by the original author or arXiv is implied.

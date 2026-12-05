# Optimal convergence rate of the explicit Euler method for convection-diffusion equations II: high dimensional cases

## Formalization Notes

Four minor repairable algebraic/formula slips in `arXiv:2205.05864v1` were identified, each documented with a formal counterexample theorem (proved under standard Lean axioms) and an adjusted formulation in [Formalization Notes](#formalization-notes):

1. **Note 1** (`\eqref{2Deqn2}`, line 185): $(2 b d_y + b d_{yy}) u_{yy}$ should be $(2 b d_y + d^2) u_{yy}$ (`erratum1_counterexample`).
2. **Note 2** (`\eqref{2Deqn1a}`, line 229): extra factor $\tau$ in $\tau (\dots + \tau a d_{ij} \delta_x^2 \Delta_y u_{ij}^k + \dots)$ should be $\tau (\dots + a d_{ij} \delta_x^2 \Delta_y u_{ij}^k + \dots)$ (`erratum2_counterexample`).
3. **Note 3** (`\eqref{2Deqn7bb}`, lines 349–351): $c^2 / (2 a^2 r_x^2) h_x^2$ and $d^2 / (2 b^2 r_y^2) h_y^2$ in $S_1, \dots, S_4$ should have $r_x^2, r_y^2$ in the numerator, i.e., $c^2 r_x^2 / (2 a^2) h_x^2$ and $d^2 r_y^2 / (2 b^2) h_y^2$ (`erratum3_counterexample`).
4. **Note 4** (`\eqref{eqn4.2}` line 411 & Section 4 derivation lines 448–449, 468–469): $-2 a f''(u) u_y u_{xy}$ should be $-2 b f''(u) u_y u_{xy}$ (and $-2 b g'(u)_{yyy}$ means $-2 b g'(u) u_{yyy}$), and the leading spatial error terms drop factors $f'(u)$ and $g'(u)$ on $u_{xxx}$ and $u_{yyy}$ (`erratum4_counterexample_utt`, `erratum4_counterexample_trunc`).

### Minor Typographical Notes

In addition to the four formalization notes in `## Formalization Notes`, the source preprint contains a few purely typographical notation slips that do not affect the mathematical statements:
- Section 5 (`\eqref{eqn6.4aa}`, `\eqref{eqn6.5aa}`, lines 565 and 567): capital `U_{i1}^k` and `U_{i,m_2-2}^k` appear where discrete grid values `u_{i1}^k` and `u_{i,m_2-2}^k` are intended.
- Section 6 (lines 604, 627, 677): `r_z = c \tau / h_z^2` and `a, b, c` in $p_{ijl}^k$ appear in place of $\kappa_1, \kappa_2, \kappa_3$, and the classical 3D scheme `\eqref{scheme_3D_class}` prints $p_{ijl}^k$ in place of $f_{ijl}^k$.
- Example 2 (lines 833, 841): prose cross-references `\eqref{2Deqn6}` and `\eqref{2Deqn7}` where Tables 2 and 3 (captions at lines 845 and 879) correctly cite `\eqref{2Deqn7}` (corrected constant-convection scheme) and `\eqref{2Deqn8}` (classical Euler scheme).

Every algebraic/formula discrepancy below is witnessed by a public counterexample theorem proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and all downstream results are formalized using the amended formulas.

---

### Note 1: Coefficient of $u_{yy}$ in the linear 2D $u_{tt}$ identity `\eqref{2Deqn2}`

- **Source location**: `Optimal_convergence_rate_high_dimension.tex`, line 185 (`arXiv:2205.05864v1`).
- **Source statement**: The expansion of $u_{tt}$ in `\eqref{2Deqn2}` writes the coefficient of $u_{yy}$ as
  $$(2 b d_y(\mathbf{x}) + b d_{yy}(\mathbf{x})) u_{yy}.$$
- **Discrepancy & repair**: Differentiating $u_t = a u_{xx} + b u_{yy} + c u_x + d u_y + f$ in $t$ and substituting $u_t$ yields $b (d u_y)_{yy} + d (b u_{yy} + d u_y)_y$, whose $u_{yy}$ term is $(2 b d_y + d^2) u_{yy}$ (matching the paper's own subsequent formulas `\eqref{2Deqn4}` at line 211 and `\eqref{2Deqn1a}` at line 226, which both use $(2 b d_y + d^2)$).
- **Formal counterexample**: `Papers.arxiv_2205_05864.erratum1_counterexample` (`Linear2D.lean`). On $(0, 1)^2 \times (0, 1]$ with $a = b = 1$, $c \equiv 0$, $d \equiv 1$, $f \equiv 0$, and smooth exact solution $u(x, y, t) = e^{y + 2t} \in \mathcal{C}^{6,6,4}$, we have $u_{tt}(0, 0, 0) = 4$, the amended identity `linear2DSecondTimeDerivRHS` evaluates to $4$, and the verbatim formula with $b d_{yy}$ evaluates to $3 \neq 4$.
- **Formalized statement**: `Papers.arxiv_2205_05864.linear2D_second_time_deriv_eq` (`Linear2D.lean`).

---

### Note 2: Spurious extra factor of $\tau$ in the linear 2D corrected scheme `\eqref{2Deqn1a}`

- **Source location**: `Optimal_convergence_rate_high_dimension.tex`, line 229 (`arXiv:2205.05864v1`).
- **Source statement**: Inside the parenthesized $\tau$-multiplied third/fourth-order correction group of `\eqref{2Deqn1a}`, the source prints
  $$\tau \Big( a b \delta_x^2 \delta_y^2 u_{ij}^k + \tau a d_{ij} \delta_x^2 \Delta_y u_{ij}^k + b c_{ij} \delta_y^2 \Delta_x u_{ij}^k \Big),$$
  producing $\tau^2 a d_{ij} \delta_x^2 \Delta_y u_{ij}^k$ instead of $\tau a d_{ij} \delta_x^2 \Delta_y u_{ij}^k$.
- **Discrepancy & repair**: The paper's own local truncation error expansion `\eqref{2Deqn4}` (line 213) and constant-coefficient specialization `\eqref{2Deqn7a}` (line 283) correctly carry the single factor $\tau a d_{ij} \delta_x^2 \Delta_y u_{ij}^k$. With the extra $\tau$, the local truncation error acquires an $O(\tau)$ discrepancy, breaking both second-order and fourth-order temporal consistency.
- **Formal counterexample**: `Papers.arxiv_2205_05864.erratum2_counterexample` (`LinearTrunc2D.lean`). On $(0, 1)^2 \times (0, 1]$ with $a = b = 1$, $c \equiv 0$, $d \equiv 1$, $f(x, y, t) = -2y - x^2$, and smooth exact polynomial solution $u(x, y, t) = x^2 y \in \mathcal{C}^{6,6,4}$, the repaired scheme `\eqref{2Deqn1a}` has identically zero local truncation error at every interior node, whereas the verbatim line 229 formula has local truncation error $2 \tau (1 - \tau) \neq 0$ for every $n \ge 2$.
- **Amended theorems**: `Papers.arxiv_2205_05864.localTruncErr2D_expansion`, `localTruncErr2D_order4`, and `localTruncErr2D_order2` (`LinearTrunc2D.lean`).

---

### Note 3: Inverted powers $r_x^2, r_y^2$ in the 9-point stencil weights $S_1, \dots, S_4$ of `\eqref{2Deqn7bb}`

- **Source location**: `Optimal_convergence_rate_high_dimension.tex`, lines 349–351 (`arXiv:2205.05864v1`).
- **Source statement**: In the proof of Theorem 1, the 9-point stencil weights $S_1, S_2, S_3, S_4$ are written with $r_x^2$ and $r_y^2$ in the denominator:
  $$S_{1,2} = (1 - 2 r_y)\Big(1 \pm \frac{c}{2 a} h_x\Big) r_x + \frac{c^2}{2 a^2 r_x^2} h_x^2, \qquad S_{3,4} = (1 - 2 r_x)\Big(1 \pm \frac{d}{2 b} h_y\Big) r_y + \frac{d^2}{2 b^2 r_y^2} h_y^2.$$
- **Discrepancy & repair**: From the term $\frac{\tau^2}{2} c^2 \delta_x^2 u_{ij}^k$ in `\eqref{2Deqn7a}`, the contribution to $u_{i \pm 1, j}^k$ is $\frac{c^2 \tau^2}{2 h_x^2} = \frac{c^2 r_x^2}{2 a^2} h_x^2$ (matching the $- \frac{c^2 r_x^2}{a^2} h_x^2$ term in $S_5$ on line 352), and similarly $\frac{d^2 r_y^2}{2 b^2} h_y^2$ for $S_3, S_4$. With $r_x^2, r_y^2$ in the denominator, the weights neither sum to $1$ nor reproduce `\eqref{2Deqn7a}`.
- **Formal counterexample**: `Papers.arxiv_2205_05864.erratum3_counterexample` (`Convergence2D.lean`). For admissible positive parameters $a = b = c_0 = d_0 = h_x = h_y = 1$, $\tau = 1/4$ ($r_x = r_y = 1/4$), the CFL condition `\eqref{CFL_cond}` holds, yet the verbatim weights sum to $263/8 \neq 1$ and fail `\eqref{2Deqn7bb}` on the constant grid function $w \equiv 1$ (giving $263/8 \neq 1$).
- **Amended theorems**: `Papers.arxiv_2205_05864.constConv_stencil9_eq`, `stencilWeights9_sum`, `stencilWeights9_nonneg`, and `thm1_apriori_estimate_2D_constConv` (`Convergence2D.lean`).

---

### Note 4: Diffusion coefficient in the nonlinear $u_{tt}$ identity `\eqref{eqn4.2}` and dropped flux derivatives in the Section 4 truncation expansion

- **Source location**: `Optimal_convergence_rate_high_dimension.tex`, lines 409, 411, 448–449, 452, and 468–469 (`arXiv:2205.05864v1`).
- **Source statements**:
  1. In `\eqref{eqn4.2}` (line 411) and its substitution (line 452), the source writes $-2 a f''(u) u_y u_{xy}$ (and $-\tau a f''(u) u_y u_{xy}$) in place of $-2 b f''(u) u_y u_{xy}$ (and $-\tau b f''(u) u_y u_{xy}$). Note that the paper's subsequent discretization (line 472) and final nonlinear scheme `\eqref{eqn4.3a}` (line 492) both use the correct coefficient $b$. (Line 409 also writes $-2 b g'(u)_{yyy}$ where $-2 b g'(u) u_{yyy}$ is meant.)
  2. In the intermediate truncation error displays (lines 448–449 and 468–469), the source writes
     $$h_x^2\Big(r_x - \frac{1}{6}\Big)\Big(\frac{a}{2} u_{xxxx} - u_{xxx}\Big) + h_y^2\Big(r_y - \frac{1}{6}\Big)\Big(\frac{b}{2} u_{yyyy} - u_{yyy}\Big),$$
     omitting the flux derivatives $f'(u)$ and $g'(u)$ on $u_{xxx}$ and $u_{yyy}$.
- **Discrepancy & repair**: Differentiating $u_t = -f'(u) u_x - g'(u) u_y + a u_{xx} + b u_{yy} + r(u)$ produces $-2 b f''(u) u_y u_{xy}$ from $b (u_t)_{yy}$ and $-(f'(u) u_t)_x$, and grouping $\frac{\tau}{2}(-2 a f'(u) u_{xxx}) + \frac{h_x^2}{6} f'(u) u_{xxx}$ yields $-h_x^2 (r_x - \frac{1}{6}) f'(u) u_{xxx}$ (and analogously $-h_y^2 (r_y - \frac{1}{6}) g'(u) u_{yyy}$). When $r_x = r_y = 1/6$, both repaired leading terms still vanish identically, preserving fourth-order consistency of `\eqref{eqn4.3a}`.
- **Formal counterexamples**:
  - `Papers.arxiv_2205_05864.erratum4_counterexample_utt` (`Nonlinear2D.lean`): for $a = 1, b = 2, f(v) = v^2 / 2, g \equiv 0, r(v) = v^2$ and smooth exact solution $u(x, y, t) = e^{x + y + 3 t}$ on $(0, 1)^2 \times (0, 1]$, we have $u_{tt}(0, 0, 0) = 9$, the repaired `nonlinear2DSecondTimeDerivRHS` equals $9$, and replacing $-2 b f''(u) u_y u_{xy}$ with $-2 a f''(u) u_y u_{xy}$ yields $11 \neq 9$.
  - `Papers.arxiv_2205_05864.erratum4_counterexample_trunc` (`Nonlinear2D.lean`): for $a = b = 1, f(v) = 2v, g \equiv 0, r \equiv 0$ and smooth exact solution $u(x, y, t) = e^{x - t}$ on $(0, 1)^2 \times (0, 1]$, the true leading spatial error coefficient $\frac{a}{2} u_{xxxx} - f'(u) u_{xxx}$ equals $-3/2$ at $(0, 0, 0)$, whereas dropping $f'(u)$ yields $-1/2 \neq -3/2$.
- **Amended theorems**: `Papers.arxiv_2205_05864.nonlinear2D_second_time_deriv_eq`, `nonlinearLocalTruncErr2D_expansion`, `nonlinearLocalTruncErr2D_order4`, and `nonlinearLocalTruncErr2D_order2` (`Nonlinear2D.lean`).

## Source & Attribution

- **Title**: *Optimal convergence rate of the explicit Euler method for convection-diffusion equations II: high dimensional cases*
- **Author(s)**: Qifeng Zhang, Jiyuan Zhang, Zhi-zhong Sun
- **Copyright**: Copyright © 2022 Qifeng Zhang, Jiyuan Zhang, Zhi-zhong Sun (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.05864 (`arXiv:2205.05864v1`); arXiv `math.NA`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This folder contains a Lean 4 formalization of the mathematical theory in Qifeng Zhang, Jiyuan Zhang, and Zhi-zhong Sun, *Optimal convergence rate of the explicit Euler method for convection-diffusion equations II: high dimensional cases* (`arXiv:2205.05864v1`).

All theorems and definitions live in `namespace Papers.arxiv_2205_05864`, exported via `Papers/arxiv_2205_05864.lean`, and are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external megatheorems.

### Formalized Content

Every compiled mathematical definition, scheme derivation, truncation error expansion, stability theorem, convergence theorem, CFL-domain comparison, Neumann boundary solver, and analytical example in Sections 1–7 of `Optimal_convergence_rate_high_dimension.tex` (`arXiv:2205.05864v1`) is formalized:

- **Section 2 (`Linear2D.lean`, `LinearTrunc2D.lean`)**:
  - 2D variable- and constant-coefficient linear convection-diffusion IBVPs `\eqref{eqn1}`, `\eqref{eqn2}`.
  - Second time derivative identity `\eqref{2Deqn2}` (`linear2D_second_time_deriv_eq`, `constLinear2D_second_time_deriv_eq`).
  - Corrected explicit Euler schemes `\eqref{2Deqn1}`, `\eqref{2Deqn5}`, `\eqref{2Deqn7}` and classical Euler schemes `\eqref{2Deqn6}`, `\eqref{2Deqn8}`.
  - Quantitative local truncation error expansion `\eqref{2Deqn4}` and consistency orders `\eqref{Local_err}` (`localTruncErr2D_order4`, `localTruncErr2D_order2`, `constLocalTruncErr2D_order4`, `constLocalTruncErr2D_order2`, `pureDiffLocalTruncErr2D_order4`, `pureDiffLocalTruncErr2D_order2`, `classicalLocalTruncErr2D_order2`, `constConvClassicalLocalTruncErr2D_order2`).
- **Section 3 (`Convergence2D.lean`)**:
  - 9-point stencil decomposition `\eqref{2Deqn7bb}` (`constConv_stencil9_eq`, `stencilWeights9_sum`, `stencilWeights9_nonneg`).
  - **Theorem 1** (A priori estimate, ): `thm1_apriori_estimate_2D_constConv` and pure-diffusion specialization `apriori_estimate_2D_pureDiff`.
  - **Remark 3.1**: CFL domain comparison (`cfl2DConstConv_of_pureDiff`, `classicalCFL2D_imp_cfl2DPureDiff`, `cfl2DPureDiff_not_classical_witness`, and doubled stability area `cfl2D_square_area_eq_double_triangle`).
  - **Theorem 2** (Optimal 2D convergence, ): `thm2_convergence_2D_constConv` and `convergence_2D_pureDiff` with uniform constants independent of `(m₁, m₂, n, k, u_num)`.
- **Section 4 (`Nonlinear2D.lean`)**:
  - 2D nonlinear convection-diffusion IBVP `\eqref{eqn4.1}` (`SatisfiesNonlinearPDE2D`, `SatisfiesNonlinearIBVP2D`).
  - Second time derivative identity `\eqref{eqn4.2}` (`nonlinear2D_second_time_deriv_eq`).
  - Corrected explicit nonlinear scheme `\eqref{eqn4.3}` and quantitative local truncation error expansion (`nonlinearLocalTruncErr2D_expansion`, `nonlinearLocalTruncErr2D_order4`, `nonlinearLocalTruncErr2D_order2`).
- **Section 5 (`Neumann2D.lean`)**:
  - 2D nonlinear Neumann IBVP `\eqref{eqn6.1}` (`SatisfiesNonlinearNeumannBC2D`, `SatisfiesNonlinearNeumannIBVP2D`).
  - Fourth-order 5-point one-sided boundary truncation bounds `\eqref{eqna}` (`neumann_left_order4_bound`, `neumann_right_order4_bound`, `neumann_bottom_order4_bound`, `neumann_top_order4_bound`).
  - Figure `\ref{sketch}` (`sketch.eps`) node partition into `solidPoints2D`, `hollowPoints2D`, and `starPoints2D`, discrete Neumann equations `\eqref{eqn_boundary}`, $m_1 = 4$ coupled invertibility (`leftRightNeumannOp5_m1_eq_4_existsUnique`), and 3-step explicit solver existence and uniqueness (`existsUnique_nonlinearNeumannSchemeSol`).
- **Section 6 & Section 7 (`Diffusion3D.lean`, `Convergence3D.lean`)**:
  - 3D linear convection-diffusion IBVP `\eqref{3D_diffu1}`, $u_{tt}$ identity, corrected 3D schemes `\eqref{3D_diffu2}` and Remark 6.3, and classical 3D Euler scheme `\eqref{scheme_3D_class}`.
  - 19-point stencil decomposition and 3D discrete $L^\infty$ a priori stability (`apriori_estimate_3D`, `apriori_estimate_3D_constConv`, `apriori_estimate_3D_classical`).
  - 3D local truncation error expansions (`constConvLocalTruncErr3D_expansion`, `localTruncErr3D_expansion`, `localTruncErr3D_order4`, `localTruncErr3D_order2`, `classicalLocalTruncErr3D_order2`).
  - **Section 6 Theorem 2**: `thm2_convergence_3D_pureDiff`, plus **Remark 6.3** constant-convection optimal convergence `thm_convergence_3D_constConv`.
  - **Remark 6.3 & Figure `\ref{sketch2}` (`Stable3D.eps`) & Section 7**: mutual non-inclusion witnesses between the corrected 3D cube $\max\{r_x, r_y, r_z\} \le 1/4$ and classical 3D pyramid $r_x + r_y + r_z \le 1/2$ (`cfl3D_cube_not_in_classical_witness`, `cfl3D_classical_not_in_cube_witness`), equal-ratio range comparison (`cfl3D_equal_ratio_comparison`), and volume comparison $1/64 < 1/48$ (`cfl3D_cube_volume_lt_pyramid`).
- **Section 6 Analytical Examples, Discrete Solvability & Uniform Consistency (`Examples.lean`, `Convergence3D.lean`)**:
  - Exact analytical PDE solutions, smoothness certificates (`MemC664` / `MemC6664`), flux regularity, discrete scheme solvability (`explicitGridTraj2D`), admissible optimal $r = 1/6$ grid families from Tables 1–3b, Table 7a, and Table 8a, and uniform convergence/consistency witnesses for Examples 1–7 (including homogeneous variable-coefficient convection in Example 3, Fisher, Chafee–Infante, 2D viscous Burgers via Cole–Hopf, and S-shape porous-media fluxes).
  - Empirical floating-point simulation tables (Tables 1–8b) and numerical surface/contour plots (Figures 1–5) in Section 6 are experimental illustrations rather than mathematical claims and are not replicated as floating-point computations.

## Module Map

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2205_05864.lean` | Root export module |
| `Papers/arxiv_2205_05864/Defs.lean` | Domains, space-time grids, difference operators, discrete $L^\infty$ norms |
| `Papers/arxiv_2205_05864/Smoothness.lean` | Partial & word derivatives, `MemC664`, `MemC6664`, compact bounds, 1D slice bridges |
| `Papers/arxiv_2205_05864/TaylorBounds.lean` | Forward, centered (orders 2 & 4), and 5-point one-sided Taylor remainder bounds |
| `Papers/arxiv_2205_05864/MixedPartial.lean` | 2D/3D Schwarz symmetry on closed cylinders and uniform derivative bounds |
| `Papers/arxiv_2205_05864/CrossDiff.lean` | 2D cross-difference truncation error bounds |
| `Papers/arxiv_2205_05864/CrossDiff3D.lean` | 3D cross-difference truncation error bounds (all 12 pairs) |
| `Papers/arxiv_2205_05864/Linear2D.lean` | Section 2 linear 2D PDEs, $u_{tt}$ identity, Note 1, corrected/classical schemes |
| `Papers/arxiv_2205_05864/LinearTrunc2D.lean` | Section 2 truncation error expansions (`O(τ²+h⁴)` / `O(τ²+h²)`), Note 2 |
| `Papers/arxiv_2205_05864/Convergence2D.lean` | Section 3 9-point stencil, Note 3, Theorem 1, CFL comparison, Theorem 2 |
| `Papers/arxiv_2205_05864/Nonlinear2D.lean` | Section 4 nonlinear 2D PDE, $u_{tt}$ identity, Note 4, scheme & truncation bounds |
| `Papers/arxiv_2205_05864/Neumann2D.lean` | Section 5 Neumann IBVP, 4th-order boundary bounds, Figure 1 partition, 3-step solver |
| `Papers/arxiv_2205_05864/Diffusion3D.lean` | Section 6 3D PDEs, $u_{tt}$, corrected/classical schemes, 19-point stencil, a priori bounds |
| `Papers/arxiv_2205_05864/Convergence3D.lean` | Section 6 3D truncation bounds, Theorem 2, Remark 6.3, Section 7 comparisons, Example 7 |
| `Papers/arxiv_2205_05864/Examples.lean` | Section 6 exact PDE/flux witnesses and joint non-vacuity for Examples 1–6 |

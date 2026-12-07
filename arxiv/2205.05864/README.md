# Optimal convergence rate of the explicit Euler method for convection-diffusion equations II: high dimensional cases

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Four minor repairable algebraic/formula slips in `arXiv:2205.05864v1` were identified, each documented with a formal counterexample theorem (proved under standard Lean axioms) and an adjusted formulation below, together with four minor explicit regularity/indexing adjustments:

1. **Note 1** (Eq. `(2.1)`, `Optimal_convergence_rate_high_dimension.tex:185`): $(2 b d_y + b d_{yy}) u_{yy}$ should be $(2 b d_y + d^2) u_{yy}$ (`erratum1_counterexample`).
2. **Note 2** (Eq. `(2.4a)`, `Optimal_convergence_rate_high_dimension.tex:229`): extra factor $\tau$ in $\tau (\dots + \tau a d_{ij} \delta_x^2 \Delta_y u_{ij}^k + \dots)$ should be $\tau (\dots + a d_{ij} \delta_x^2 \Delta_y u_{ij}^k + \dots)$ (`erratum2_counterexample`).
3. **Note 3** (Eq. `(3.3)`, `Optimal_convergence_rate_high_dimension.tex:349-351`): $c^2 / (2 a^2 r_x^2) h_x^2$ and $d^2 / (2 b^2 r_y^2) h_y^2$ in $S_1, \dots, S_4$ should have $r_x^2, r_y^2$ in the numerator, i.e., $c^2 r_x^2 / (2 a^2) h_x^2$ and $d^2 r_y^2 / (2 b^2) h_y^2$ (`erratum3_counterexample`).
4. **Note 4** (Eq. `(4.1)` at `Optimal_convergence_rate_high_dimension.tex:409-411` and Section 4 derivation at `Optimal_convergence_rate_high_dimension.tex:448-452, 468-469`): $-2 a f''(u) u_y u_{xy}$ should be $-2 b f''(u) u_y u_{xy}$ (and $-2 b g'(u)_{yyy}$ means $-2 b g'(u) u_{yyy}$), and the leading spatial error terms drop factors $f'(u)$ and $g'(u)$ on $u_{xxx}$ and $u_{yyy}$ (`erratum4_counterexample_utt`, `erratum4_counterexample_trunc`).

### Explicit Regularity, Mesh-Ratio, and Indexing Adjustments

- **Explicit source-term smoothness (`MemSmooth2D 2 2 1 f` / `MemSmooth3D 2 2 2 1 f`)**: In `thm2_convergence_2D_constConv`, `convergence_2D_pureDiff`, `thm_convergence_3D_constConv`, `thm2_convergence_3D_pureDiff`, and the 2D/3D $u_{tt}$ and local truncation lemmas (`Linear2D.lean`, `LinearTrunc2D.lean`, `Convergence2D.lean`, `Diffusion3D.lean`, `Convergence3D.lean`), the formalization explicitly assumes $f \in \mathcal{C}^{2,2,1}(\bar{\Omega} \times [0, T])$ (2D) or $f \in \mathcal{C}^{2,2,2,1}(\bar{\Omega} \times [0, T])$ (3D), matching the standing smoothness assumption in Section 1 (`Optimal_convergence_rate_high_dimension.tex:128`) required to evaluate the second-order corrected source terms $p_{ij}^k, q_{ij}^k, r_{ij}^k, p_{ijl}^k$ at every time level $0 \le k \le n - 1$ (`Optimal_convergence_rate_high_dimension.tex:217, 262, 290, 627`).
- **Bounded step-ratio assumption on standalone order-2 local truncation lemmas**: In `localTruncErr2D_order2`, `constLocalTruncErr2D_order2`, `pureDiffLocalTruncErr2D_order2`, `nonlinearLocalTruncErr2D_order2`, `localTruncErr3D_order2`, and `constConvLocalTruncErr3D_order2`, the general $O(\tau^2 + h_x^2 + h_y^2)$ / $O(\tau^2 + h_x^2 + h_y^2 + h_z^2)$ bound (Eq. `(2.5b)`, `Optimal_convergence_rate_high_dimension.tex:243`) assumes bounded step-ratios $r_x, r_y \le R_{\max}$ in the 2D linear lemmas (where $a, b > 0$), $|r_x|, |r_y| \le R_{\max}$ in `nonlinearLocalTruncErr2D_order2`, and $r_x, r_y, r_z \le R_{\max}$ in 3D (where $\kappa_1, \kappa_2, \kappa_3 > 0$), since the leading $h_x^2(r_x - 1/6) u_{xxxx}$ and analogous terms in Eq. `(2.3)` (`Optimal_convergence_rate_high_dimension.tex:209-210`) grow like $\tau$ if $r_x, r_y, r_z$ are unbounded. In all headline convergence theorems (`thm2_convergence_2D_constConv`, `convergence_2D_pureDiff`, `thm2_convergence_3D_pureDiff`, `thm_convergence_3D_constConv`), this bound is discharged automatically from the CFL condition (`Rmax = 1/2` in 2D, `Rmax = 1/4` in 3D).
- **3D Dirichlet boundary time-step indexing (`1 ≤ k ≤ n`)**: In `Diffusion3D.lean` (`IsCorrectedScheme3DSol`, `IsConstConvCorrectedScheme3DSol`, `IsClassicalEuler3DSol`), the 3D Dirichlet boundary condition is indexed by $1 \le k \le n$ rather than $0 \le k \le n$ as printed in Eqs. `(6.2c)` and `(6.4c)` (`Optimal_convergence_rate_high_dimension.tex:639, 679`). This matches the continuous boundary condition $t \in (0, T]$ in Eq. `(6.1c)` (`Optimal_convergence_rate_high_dimension.tex:596`) as well as all 2D corrected schemes `(2.4c)`, `(2.6c)`, `(2.8c)`, and `(4.2c)` (`Optimal_convergence_rate_high_dimension.tex:232, 257, 285, 496`), avoids an unstated $t = 0$ compatibility condition $\varphi = \alpha(\cdot, 0)$ on $\Gamma$, and strictly strengthens the 3D a priori and convergence theorems.
- **Minimum grid resolution (`5 ≤ m₁`, `5 ≤ m₂`) for decoupled 3-step Neumann execution**: In `Neumann2D.lean` (`neumannStep2D_satisfies_equations`, `neumannStep2D_unique`, `existsUnique_nonlinearNeumannSchemeSol`), the decoupled explicit 3-step Neumann solver assumes $5 \le m_1$ and $5 \le m_2$, which is proved (`leftStencil_mem_solid_iff`, `rightStencil_mem_solid_iff`, `bottomStencil_mem_solid_iff`, `topStencil_mem_solid_iff`) to be the exact threshold for all four interior points of each 5-point one-sided stencil in Eq. `(5.3)` (`Optimal_convergence_rate_high_dimension.tex:558-570`) to lie in `solidPoints2D`; at the threshold $m_1 = 4$, `leftRightNeumannOp5_m1_eq_4_existsUnique` proves that the resulting coupled $2 \times 2$ left/right system `(5.3a)`–`(5.3b)` remains uniquely solvable.

### Minor Typographical Notes

In addition to the formalization notes above, the source preprint contains a few purely typographical notation slips that do not affect the mathematical statements:
- Section 5 (Eqs. `(5.3c)`–`(5.3d)`, `Optimal_convergence_rate_high_dimension.tex:565-568`): capital `U_{i1}^k` and `U_{i,m_2-2}^k` appear where discrete grid values `u_{i1}^k` and `u_{i,m_2-2}^k` are intended.
- Section 6 (`Optimal_convergence_rate_high_dimension.tex:604, 627, 677`): `r_z = c \tau / h_z^2` and `a, b, c` in $p_{ijl}^k$ appear in place of $\kappa_3$ and $\kappa_1, \kappa_2, \kappa_3$, and the classical 3D scheme Eq. `(6.4a)` prints $p_{ijl}^k$ in place of $f_{ijl}^k$.
- Section 7, Example 2 (`Optimal_convergence_rate_high_dimension.tex:833, 841`): prose cross-references cite Eq. `(2.7)` and Eq. `(2.8)` where the subsequent table captions (Tables 3 and 4 at `Optimal_convergence_rate_high_dimension.tex:845, 879`) correctly cite Eq. `(2.8)` (corrected constant-convection scheme) and Eq. `(2.9)` (classical Euler scheme).

Every algebraic/formula discrepancy in Notes 1–4 is witnessed by a public counterexample theorem proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and all downstream results are formalized using the amended formulas.

---

### Note 1: Coefficient of $u_{yy}$ in the linear 2D $u_{tt}$ identity Eq. `(2.1)`

- **Source location**: `Optimal_convergence_rate_high_dimension.tex:185` (`arXiv:2205.05864v1`).
- **Source statement**: The expansion of $u_{tt}$ in Eq. `(2.1)` (`Optimal_convergence_rate_high_dimension.tex:176-191`) writes the coefficient of $u_{yy}$ as
  $$(2 b d_y(\mathbf{x}) + b d_{yy}(\mathbf{x})) u_{yy}.$$
- **Discrepancy & repair**: Differentiating $u_t = a u_{xx} + b u_{yy} + c u_x + d u_y + f$ in $t$ and substituting $u_t$ yields $b (d u_y)_{yy} + d (b u_{yy} + d u_y)_y$, whose $u_{yy}$ term is $(2 b d_y + d^2) u_{yy}$ (matching the paper's own subsequent formulas Eq. `(2.3)` at line 211 and Eq. `(2.4a)` at line 226, which both use $(2 b d_y + d^2)$).
- **Formal counterexample**: `Papers.arxiv_2205_05864.erratum1_counterexample` (`Linear2D.lean`). On $(0, 1)^2 \times (0, 1]$ with $a = b = 1$, $c \equiv 0$, $d \equiv 1$, $f \equiv 0$, and smooth exact solution $u(x, y, t) = e^{y + 2t} \in \mathcal{C}^{6,6,4}$, we have $u_{tt}(0, 0, 0) = 4$, the amended identity `linear2DSecondTimeDerivRHS` evaluates to $4$, and the verbatim formula with $b d_{yy}$ evaluates to $3 \neq 4$.
- **Formalized statement**: `Papers.arxiv_2205_05864.linear2D_second_time_deriv_eq` (`Linear2D.lean`).

---

### Note 2: Spurious extra factor of $\tau$ in the linear 2D corrected scheme Eq. `(2.4a)`

- **Source location**: `Optimal_convergence_rate_high_dimension.tex:229` (`arXiv:2205.05864v1`).
- **Source statement**: Inside the parenthesized $\tau$-multiplied third/fourth-order correction group of Eq. `(2.4a)` (`Optimal_convergence_rate_high_dimension.tex:226-230`), the source prints
  $$\tau \Big( a b \delta_x^2 \delta_y^2 u_{ij}^k + \tau a d_{ij} \delta_x^2 \Delta_y u_{ij}^k + b c_{ij} \delta_y^2 \Delta_x u_{ij}^k \Big),$$
  producing $\tau^2 a d_{ij} \delta_x^2 \Delta_y u_{ij}^k$ instead of $\tau a d_{ij} \delta_x^2 \Delta_y u_{ij}^k$.
- **Discrepancy & repair**: The paper's own local truncation error expansion Eq. `(2.3)` (`Optimal_convergence_rate_high_dimension.tex:213`) and constant-coefficient specialization Eq. `(2.8a)` (`Optimal_convergence_rate_high_dimension.tex:283`) correctly carry the single factor $\tau a d_{ij} \delta_x^2 \Delta_y u_{ij}^k$. With the extra $\tau$, the local truncation error acquires an $O(\tau)$ discrepancy, breaking both second-order and fourth-order temporal consistency.
- **Formal counterexample**: `Papers.arxiv_2205_05864.erratum2_counterexample` (`LinearTrunc2D.lean`). On $(0, 1)^2 \times (0, 1]$ with $a = b = 1$, $c \equiv 0$, $d \equiv 1$, $f(x, y, t) = -2y - x^2$, and smooth exact polynomial solution $u(x, y, t) = x^2 y \in \mathcal{C}^{6,6,4}$, the repaired scheme Eq. `(2.4a)` has identically zero local truncation error at every interior node, whereas the verbatim line 229 formula has local truncation error $2 \tau (1 - \tau) \neq 0$ for every $n \ge 2$.
- **Amended theorems**: `Papers.arxiv_2205_05864.localTruncErr2D_expansion`, `localTruncErr2D_order4`, and `localTruncErr2D_order2` (`LinearTrunc2D.lean`).

---

### Note 3: Inverted powers $r_x^2, r_y^2$ in the 9-point stencil weights $S_1, \dots, S_4$ of Eq. `(3.3)`

- **Source location**: `Optimal_convergence_rate_high_dimension.tex:349-351` (`arXiv:2205.05864v1`).
- **Source statement**: In the proof of Theorem 3.1 (`Optimal_convergence_rate_high_dimension.tex:339-371`), the 9-point stencil weights $S_1, S_2, S_3, S_4$ in Eq. `(3.3)` are written with $r_x^2$ and $r_y^2$ in the denominator:
  $$S_{1,2} = (1 - 2 r_y)\Big(1 \pm \frac{c}{2 a} h_x\Big) r_x + \frac{c^2}{2 a^2 r_x^2} h_x^2, \qquad S_{3,4} = (1 - 2 r_x)\Big(1 \pm \frac{d}{2 b} h_y\Big) r_y + \frac{d^2}{2 b^2 r_y^2} h_y^2.$$
- **Discrepancy & repair**: From the term $\frac{\tau^2}{2} c^2 \delta_x^2 u_{ij}^k$ in Eq. `(2.8a)` (`Optimal_convergence_rate_high_dimension.tex:281`), the contribution to $u_{i \pm 1, j}^k$ is $\frac{c^2 \tau^2}{2 h_x^2} = \frac{c^2 r_x^2}{2 a^2} h_x^2$ (matching the $- \frac{c^2 r_x^2}{a^2} h_x^2$ term in $S_5$ on line 352), and similarly $\frac{d^2 r_y^2}{2 b^2} h_y^2$ for $S_3, S_4$. With $r_x^2, r_y^2$ in the denominator, the weights neither sum to $1$ nor reproduce Eq. `(2.8a)`.
- **Formal counterexample**: `Papers.arxiv_2205_05864.erratum3_counterexample` (`Convergence2D.lean`). For admissible positive parameters $a = b = c_0 = d_0 = h_x = h_y = 1$, $\tau = 1/4$ ($r_x = r_y = 1/4$), the CFL condition Eq. `(3.2)` (`Optimal_convergence_rate_high_dimension.tex:326-333`) holds, yet the verbatim weights sum to $263/8 \neq 1$ and fail Eq. `(3.3)` on the constant grid function $w \equiv 1$ (giving $263/8 \neq 1$).
- **Amended theorems**: `Papers.arxiv_2205_05864.constConv_stencil9_eq`, `stencilWeights9_sum`, `stencilWeights9_nonneg`, and `thm1_apriori_estimate_2D_constConv` (`Convergence2D.lean`).

---

### Note 4: Diffusion coefficient in the nonlinear $u_{tt}$ identity Eq. `(4.1)` and dropped flux derivatives in the Section 4 truncation expansion

- **Source location**: `Optimal_convergence_rate_high_dimension.tex:409-411, 448-452, 468-469` (`arXiv:2205.05864v1`).
- **Source statements**:
  1. In Eq. `(4.1)` (`Optimal_convergence_rate_high_dimension.tex:411`) and its substitution (`Optimal_convergence_rate_high_dimension.tex:452`), the source writes $-2 a f''(u) u_y u_{xy}$ (and $-\tau a f''(u) u_y u_{xy}$) in place of $-2 b f''(u) u_y u_{xy}$ (and $-\tau b f''(u) u_y u_{xy}$). Note that the paper's subsequent discretization (`Optimal_convergence_rate_high_dimension.tex:472`) and final nonlinear scheme Eq. `(4.2a)` (`Optimal_convergence_rate_high_dimension.tex:492`) both use the correct coefficient $b$. (`Optimal_convergence_rate_high_dimension.tex:409` also writes $-2 b g'(u)_{yyy}$ where $-2 b g'(u) u_{yyy}$ is meant.)
  2. In the intermediate truncation error displays (`Optimal_convergence_rate_high_dimension.tex:448-449, 468-469`), the source writes
     $$h_x^2\Big(r_x - \frac{1}{6}\Big)\Big(\frac{a}{2} u_{xxxx} - u_{xxx}\Big) + h_y^2\Big(r_y - \frac{1}{6}\Big)\Big(\frac{b}{2} u_{yyyy} - u_{yyy}\Big),$$
     omitting the flux derivatives $f'(u)$ and $g'(u)$ on $u_{xxx}$ and $u_{yyy}$.
- **Discrepancy & repair**: Differentiating $u_t = -f'(u) u_x - g'(u) u_y + a u_{xx} + b u_{yy} + r(u)$ produces $-2 b f''(u) u_y u_{xy}$ from $b (u_t)_{yy}$ and $-(f'(u) u_t)_x$, and grouping $\frac{\tau}{2}(-2 a f'(u) u_{xxx}) + \frac{h_x^2}{6} f'(u) u_{xxx}$ yields $-h_x^2 (r_x - \frac{1}{6}) f'(u) u_{xxx}$ (and analogously $-h_y^2 (r_y - \frac{1}{6}) g'(u) u_{yyy}$). When $r_x = r_y = 1/6$, both repaired leading terms still vanish identically, preserving fourth-order consistency of Eq. `(4.2a)`.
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

All theorems and definitions live in `namespace Papers.arxiv_2205_05864` across the standalone modules under `Papers/arxiv_2205_05864/` and are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external megatheorems.

### Formalized Content

Every compiled mathematical definition, scheme derivation, truncation error expansion, stability theorem, convergence theorem, CFL-domain comparison, Neumann boundary solver, and analytical example in Sections 1–8 of `Optimal_convergence_rate_high_dimension.tex` (`arXiv:2205.05864v1`) is formalized:

- **Section 2 (`Linear2D.lean`, `LinearTrunc2D.lean`)**:
  - 2D variable- and constant-coefficient linear convection-diffusion IBVPs Eq. `(1.1)` (`Optimal_convergence_rate_high_dimension.tex:120-126`) and Eq. `(3.1)` (`Optimal_convergence_rate_high_dimension.tex:313-320`).
  - Second time derivative identity Eq. `(2.1)` (`linear2D_second_time_deriv_eq`, `constLinear2D_second_time_deriv_eq`).
  - Corrected explicit Euler schemes Eq. `(2.4)`, Eq. `(2.6)`, Eq. `(2.8)` and classical Euler schemes Eq. `(2.7)`, Eq. `(2.9)` (`Optimal_convergence_rate_high_dimension.tex:223-302`).
  - Quantitative local truncation error expansion Eq. `(2.3)` and consistency orders Eq. `(2.5)` (`localTruncErr2D_order4`, `localTruncErr2D_order2`, `constLocalTruncErr2D_order4`, `constLocalTruncErr2D_order2`, `pureDiffLocalTruncErr2D_order4`, `pureDiffLocalTruncErr2D_order2`, `classicalLocalTruncErr2D_order2`, `constConvClassicalLocalTruncErr2D_order2`).
- **Section 3 (`Convergence2D.lean`)**:
  - 9-point stencil decomposition Eq. `(3.3)` (`constConv_stencil9_eq`, `stencilWeights9_sum`, `stencilWeights9_nonneg`, `Optimal_convergence_rate_high_dimension.tex:341-357`).
  - **Theorem 3.1** (A priori estimate, `Optimal_convergence_rate_high_dimension.tex:323-338`): `thm1_apriori_estimate_2D_constConv` and pure-diffusion specialization `apriori_estimate_2D_pureDiff`.
  - **Remark 2** (Section 3, `Optimal_convergence_rate_high_dimension.tex:372-379`): CFL domain comparison (`cfl2DConstConv_of_pureDiff`, `classicalCFL2D_imp_cfl2DPureDiff`, `cfl2DPureDiff_not_classical_witness`, and doubled stability area `cfl2D_square_area_eq_double_triangle`).
  - **Theorem 3.2** (Optimal 2D convergence, `Optimal_convergence_rate_high_dimension.tex:381-397`): `thm2_convergence_2D_constConv` and `convergence_2D_pureDiff` with uniform constants independent of `(m₁, m₂, n, k, u_num)`.
- **Section 4 (`Nonlinear2D.lean`)**:
  - 2D nonlinear convection-diffusion IBVP Eq. `(1.2)` (`SatisfiesNonlinearPDE2D`, `SatisfiesNonlinearIBVP2D`, `Optimal_convergence_rate_high_dimension.tex:129-135`).
  - Second time derivative identity Eq. `(4.1)` (`nonlinear2D_second_time_deriv_eq`, `Optimal_convergence_rate_high_dimension.tex:405-417`).
  - Corrected explicit nonlinear scheme Eq. `(4.2)` (`Optimal_convergence_rate_high_dimension.tex:481-498`) and quantitative local truncation error expansion (`nonlinearLocalTruncErr2D_expansion`, `nonlinearLocalTruncErr2D_order4`, `nonlinearLocalTruncErr2D_order2`).
- **Section 5 (`Neumann2D.lean`)**:
  - 2D nonlinear Neumann IBVP Eq. `(5.1)` (`SatisfiesNonlinearNeumannBC2D`, `SatisfiesNonlinearNeumannIBVP2D`, `Optimal_convergence_rate_high_dimension.tex:519-527`).
  - Fourth-order 5-point one-sided boundary truncation bounds Eq. `(5.2)` (`neumann_left_order4_bound`, `neumann_right_order4_bound`, `neumann_bottom_order4_bound`, `neumann_top_order4_bound`, `Optimal_convergence_rate_high_dimension.tex:543-555`).
  - Figure 1 (`sketch.eps`, `Optimal_convergence_rate_high_dimension.tex:502-508`) node partition into `solidPoints2D`, `hollowPoints2D`, and `starPoints2D`, discrete Neumann equations Eq. `(5.3)` (`Optimal_convergence_rate_high_dimension.tex:558-570`), $m_1 = 4$ coupled invertibility (`leftRightNeumannOp5_m1_eq_4_existsUnique`), and 3-step explicit solver existence and uniqueness (`existsUnique_nonlinearNeumannSchemeSol`).
- **Section 6 & Section 8 (`Diffusion3D.lean`, `Convergence3D.lean`)**:
  - 3D linear convection-diffusion IBVP Eq. `(6.1)` (`Optimal_convergence_rate_high_dimension.tex:591-598`), $u_{tt}$ identity, corrected 3D schemes Eq. `(6.2)` (`Optimal_convergence_rate_high_dimension.tex:632-641`) and Remark 3 (`Optimal_convergence_rate_high_dimension.tex:669-696`), and classical 3D Euler scheme Eq. `(6.4)` (`Optimal_convergence_rate_high_dimension.tex:673-681`).
  - 19-point stencil decomposition and 3D discrete $L^\infty$ a priori stability (`apriori_estimate_3D`, `apriori_estimate_3D_constConv`, `apriori_estimate_3D_classical`).
  - 3D local truncation error expansions (`constConvLocalTruncErr3D_expansion`, `localTruncErr3D_expansion`, `localTruncErr3D_order4`, `localTruncErr3D_order2`, `classicalLocalTruncErr3D_order2`).
  - **Theorem 6.1** (`Optimal_convergence_rate_high_dimension.tex:644-660`): `thm2_convergence_3D_pureDiff`, plus **Remark 3** (Section 6, `Optimal_convergence_rate_high_dimension.tex:669-696`) constant-convection optimal convergence `thm_convergence_3D_constConv`.
  - **Remark 3**, **Figure 2** (`Stable3D.eps`, `Optimal_convergence_rate_high_dimension.tex:662-668`), and **Section 8** (Tables 13–14, `Optimal_convergence_rate_high_dimension.tex:1415-1454`): mutual non-inclusion witnesses between the corrected 3D cube $\max\{r_x, r_y, r_z\} \le 1/4$ and classical 3D pyramid $r_x + r_y + r_z \le 1/2$ (`cfl3D_cube_not_in_classical_witness`, `cfl3D_classical_not_in_cube_witness`), equal-ratio range comparison (`cfl3D_equal_ratio_comparison`), and volume comparison $1/64 < 1/48$ (`cfl3D_cube_volume_lt_pyramid`).
- **Section 7 Analytical Examples, Discrete Solvability & Uniform Consistency (`Examples.lean`, `Convergence3D.lean`)**:
  - Exact analytical PDE solutions, smoothness certificates (`MemC664` / `MemC6664`), flux regularity, discrete scheme solvability (`explicitGridTraj2D`), admissible optimal $r = 1/6$ grid families from Tables 1–6, Table 9, and Table 11 (`Optimal_convergence_rate_high_dimension.tex:724-1404`), and uniform convergence/consistency witnesses for Examples 1–7 (including homogeneous variable-coefficient convection in Example 3, Fisher, Chafee–Infante, 2D viscous Burgers via Cole–Hopf, and S-shape porous-media fluxes).
  - Empirical floating-point simulation tables (Tables 1–12) and numerical surface/contour plots (Figures 3–7) in Section 7 are experimental illustrations rather than mathematical claims and are not replicated as floating-point computations.

## Module Map

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2205_05864/Defs.lean` | Domains, space-time grids, difference operators, discrete $L^\infty$ norms |
| `Papers/arxiv_2205_05864/Smoothness.lean` | Partial & word derivatives, `MemC664`, `MemC6664`, compact bounds, 1D slice bridges |
| `Papers/arxiv_2205_05864/TaylorBounds.lean` | Forward, centered (orders 2 & 4), and 5-point one-sided Taylor remainder bounds |
| `Papers/arxiv_2205_05864/MixedPartial.lean` | 2D/3D Schwarz symmetry on closed cylinders and uniform derivative bounds |
| `Papers/arxiv_2205_05864/CrossDiff.lean` | 2D cross-difference truncation error bounds |
| `Papers/arxiv_2205_05864/CrossDiff3D.lean` | 3D cross-difference truncation error bounds (all 12 pairs) |
| `Papers/arxiv_2205_05864/Linear2D.lean` | Section 2 linear 2D PDEs, $u_{tt}$ identity, Note 1, corrected/classical schemes |
| `Papers/arxiv_2205_05864/LinearTrunc2D.lean` | Section 2 truncation error expansions (`O(τ²+h⁴)` / `O(τ²+h²)`), Note 2 |
| `Papers/arxiv_2205_05864/Convergence2D.lean` | Section 3 9-point stencil, Note 3, Theorem 3.1, CFL comparison, Theorem 3.2 |
| `Papers/arxiv_2205_05864/Nonlinear2D.lean` | Section 4 nonlinear 2D PDE, $u_{tt}$ identity, Note 4, scheme & truncation bounds |
| `Papers/arxiv_2205_05864/Neumann2D.lean` | Section 5 Neumann IBVP, 4th-order boundary bounds, Figure 1 partition, 3-step solver |
| `Papers/arxiv_2205_05864/Diffusion3D.lean` | Section 6 3D PDEs, $u_{tt}$, corrected/classical schemes, 19-point stencil, a priori bounds |
| `Papers/arxiv_2205_05864/Convergence3D.lean` | Section 6 3D truncation bounds, Theorem 6.1, Remark 3, Section 8 comparisons, Example 7 |
| `Papers/arxiv_2205_05864/Examples.lean` | Section 7 exact PDE/flux witnesses and joint non-vacuity for Examples 1–6 |

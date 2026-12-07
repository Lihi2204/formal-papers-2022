# Optimal Strategies for the Game of Protecting a Plane in 3-D

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Eloy Garcia, Isaac Weintraub, David W. Casbeer, and Meir Pachter, *"Optimal Strategies for the Game of Protecting a Plane in 3-D"* (`arXiv:2202.01826v1`).

## Formalization Notes

1. **Proof-display cofactor typo in the $x_E$-partial derivative of $V(\mathbf{x})$ (`GPlane3D.tex`, Section III, proof of Theorem 2, lines 374 and 383)**
   - **Compiled statement in `arXiv:2202.01826v1`**: In the expansion of $\frac{\partial V(\mathbf{x})}{\partial x_E}$ and the subsequent identity list in the proof of Theorem 2 (`GPlane3D.tex` lines 374 and 383), the coefficient of $R_3^2$ is written with the factor $(y_3 - y_1)\Lambda$:
     $$\mu_E \nu_3 - \nu_E \mu_3 - (y_3 - y_1)\Lambda = 0.$$
   - **Note**: In the preceding display (`GPlane3D.tex` line 362), the $R_3^2$ term carries the factor $-\frac{1}{2}(y_1 - y_2) R_3^2$ rather than $-\frac{1}{2}(y_3 - y_1) R_3^2$. Consequently, the expression $\mu_E \nu_3 - \nu_E \mu_3 - (y_3 - y_1)\Lambda$ evaluates to $(2 y_1 - y_2 - y_3)\Lambda$, which is nonzero whenever $\Lambda \neq 0$ and $2 y_1 \neq y_2 + y_3$. On the initial state $\mathbf{x}_0$ of Example 2 (`GPlane3D.tex` line 614), it evaluates to $21624489 / 6250 = 3459.91824 \neq 0$ (verified in `Papers.arxiv_2202_01826.errata_line374_counterexample`).
   - **Resolution**: Replacing $(y_3 - y_1)\Lambda$ by $(y_1 - y_2)\Lambda$ yields the exact polynomial identity
     $$\mu_E \nu_3 - \nu_E \mu_3 - (y_1 - y_2)\Lambda = 0$$
     (proved in `Papers.arxiv_2202_01826.muE_mul_nu_sub_nuE_mul_mu_zero`), which recovers the paper's stated partial derivative formula $\frac{\partial V(\mathbf{x})}{\partial x_E} = \frac{\nu_E}{\Lambda}(x_E - x^*)$ (`GPlane3D.tex` line 390) without modification.
2. **Example 4 switched-guidance witness (`GPlane3D.tex`, Section V, lines 653–658)**
   - **Note**: In Example 4, the source manuscript describes closed-loop numerical simulations (`FigEx4Traj.eps` and `FigEx4-2.eps`, not included in the arXiv source bundle) with guidance switches at $t_1 = 0.169$ and $t_2 = 2.588$ and capture by $P_2$ at terminal separation $z_E(t_f) = 2.130$ ($t_f = 5.15 - 2.130 = 3.020$), without giving closed-form analytical expressions for the switched wall-protection ODE trajectory.
   - **Formalization**: `Papers.arxiv_2202_01826.example4_greedy_suboptimal` constructs an explicit continuous, piecewise-admissible unit-speed trajectory from `example2State` under greedy downward evader play $\mathbf{u}_E = (0, 0, -1)$ in which the pursuers follow the initial optimal feedback heading `optStrategyP example2State` on $(0, 0.169)$, switch controls at $t_1 = 0.169$ and $t_2 = 2.588$, and achieve capture by $P_2$ at $t_f = 3.020$ with terminal separation $z_E(3.020) = 2.130 > V(\mathbf{x}_0)$.
3. **Minimax HJI sign positivity on $\operatorname{int}(\mathcal{R}_p \cap \mathcal{B}_{xy})$ (`GPlane3D.tex`, Section III, Theorem 2, lines 265–436)**
   - **Note**: While `GPlane3D.tex` verifies the HJI equality (`valueFn_satisfies_hji`), the minimax saddle-point inequality (`valueFn_satisfies_minimax_hji`) additionally requires $0 < \nu_E(\mathbf{x})/\Lambda(\mathbf{x})$ and $0 \le \nu_i(\mathbf{x})/\Lambda(\mathbf{x})$. `Papers.arxiv_2202_01826.nu_div_detLambda_pos_of_mem_interior` derives $\nu_E(\mathbf{x}) \neq 0$, $\Lambda(\mathbf{x}) \neq 0$, $0 < \nu_E(\mathbf{x})/\Lambda(\mathbf{x})$, and $0 < \nu_i(\mathbf{x})/\Lambda(\mathbf{x})$ directly on $\operatorname{int}(\mathcal{R}_p \cap \mathcal{B}_{xy})$, with `example2_mem_interior` providing an unconditional non-vacuity witness at `example2State`.

## Source & Attribution

- **Title**: *Optimal Strategies for the Game of Protecting a Plane in 3-D*
- **Author(s)**: Eloy Garcia, Isaac Weintraub, David W. Casbeer, Meir Pachter
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2202.01826 (`arXiv:2202.01826v1`); arXiv math.OC (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization covers the complete analytical and geometric theory of the three-pursuer, one-evader equal-speed reach-avoid differential game of protecting the plane $\Omega_G = \{(x, y, z) \in \mathbb{R}^3 \mid z = 0\}$ (`GPlane3D.tex`, Sections II–V):

- **Game formulation, Type $E$ preference order, and straight-line optimal play (Section II)**: Single-integrator kinematics on $\mathbb{R}^{12}$ with unit-sphere velocity controls $\mathcal{U} = \{\mathbf{u} \in \mathbb{R}^3 \mid \|\mathbf{u}\|_2 = 1\}$, two-termination set $\mathcal{T} = \mathcal{T}_p \cup \mathcal{T}_e$, Type $E$ order of preference over terminating payoffs and non-termination $\Upsilon$ (`Definition 1`), Pontryagin Hamiltonian saddle-point optimization over $\mathcal{U}$, co-state constancy, and straight-line optimal trajectories (`Theorem 1`).
- **Dominance regions, closed-form Value function, and HJI verification (Section III)**: Bisector planes $H_i(\mathbf{x}, \mathbf{p}) = 0$ and evader reachable region $\mathcal{E} = \bigcap_{i=1}^3 \mathcal{E}_i$, exact cofactor and Plücker identities, uniqueness and equidistance of the optimal interception point $I^*(\mathbf{x})$, Fréchet derivative and $C^1$ regularity of $V(\mathbf{x})$, Hamilton–Jacobi–Isaacs (HJI) PDE verification (`Theorem 2`), minimax saddle-point inequality derived on $\operatorname{int}(\mathcal{R}_p \cap \mathcal{B}_{xy})$, and closed-loop straight-line trajectory capture at $t_f = d_E(\mathbf{x}_0)$.
- **Barrier surface and Game of Kind solution (Section IV)**: Closed-form Barrier function $B(\mathbf{x})$ and Barrier surface $\mathcal{B} = \mathcal{B}_{xy} \cap \mathcal{B}_s$ (`Theorem 3`), fixed-pursuer 3-D cross-section sphere $\mathcal{C} = \mathcal{C}_{xy} \cap \mathcal{C}_s$ (`Corollary 1`), and barycentric convexity proof that $\Lambda(\mathbf{x}) \neq 0$ holds throughout $\mathcal{R}_p \cap \mathcal{B}_{xy}$ whenever the pursuers' $x$-$y$ projections are non-collinear.
- **Numerical examples (Section V)**: Rational and numerical verification of Examples 1 and 2 (serving also as a joint non-vacuity witness on the intended domain) and switched capture with sub-optimality of greedy descent in Example 4 ($t_f = 3.020$, $z_E(t_f) = 2.130 > V(\mathbf{x}_0)$). (Numerical simulation trajectory plots referenced as `.eps` figures in the TeX source are not present in the arXiv source bundle.)

## Module Map

All declarations live in `namespace Papers.arxiv_2202_01826`:

- [`Papers/arxiv_2202_01826/Defs.lean`](Papers/arxiv_2202_01826/Defs.lean): State space, dynamics, Type $E$ preference relations, Hamiltonian, dominance half-spaces, Value function, state-feedback strategies, Barrier function, and Barrier surface cross-sections.
- [`Papers/arxiv_2202_01826/ConvexityBridge.lean`](Papers/arxiv_2202_01826/ConvexityBridge.lean): Barycentric representation on $\mathcal{H}_{xy}$, non-degeneracy of $\Lambda(\mathbf{x})$ on $\mathcal{R}_p \cap \mathcal{B}_{xy}$, and automatic positivity of $\nu_E / \Lambda$ and $\nu_i / \Lambda$ on $\operatorname{int}(\mathcal{R}_p \cap \mathcal{B}_{xy})$.
- [`Papers/arxiv_2202_01826/GameDynamics.lean`](Papers/arxiv_2202_01826/GameDynamics.lean): Type $E$ preference order theorems (`Definition 1`), Pontryagin Hamiltonian saddle-point characterization on $\mathcal{U}$, and constant-heading straight-line trajectories (`Theorem 1`).
- [`Papers/arxiv_2202_01826/OptimalStrategies.lean`](Papers/arxiv_2202_01826/OptimalStrategies.lean): Dominance half-space equivalences, cofactor identities, uniqueness and equidistance of $I^*(\mathbf{x})$, $C^1$ differentiability of $V(\mathbf{x})$, HJI and minimax verification (`Theorem 2`), and closed-loop optimal trajectory synthesis.
- [`Papers/arxiv_2202_01826/BarrierSurface.lean`](Papers/arxiv_2202_01826/BarrierSurface.lean): Equidistance of $(a, b, 0)$, Barrier surface characterization (`Theorem 3`), fixed-pursuer spherical cross-section (`Corollary 1`), barycentric non-degeneracy on $\mathcal{R}_p \cap \mathcal{B}_{xy}$, and Section V examples.

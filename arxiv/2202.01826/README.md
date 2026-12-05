# Optimal Strategies for the Game of Protecting a Plane in 3-D

Lean 4 formalization of Eloy Garcia, Isaac Weintraub, David W. Casbeer, and Meir Pachter, *"Optimal Strategies for the Game of Protecting a Plane in 3-D"* (`arXiv:2202.01826`).

## Formalization Notes

1. **Proof-display cofactor typo in the $x_E$-partial derivative of $V(\mathbf{x})$ (`GPlane3D.tex`, Section III, proof of Theorem 2, lines 374 and 383)**
   - **Compiled statement in `arXiv:2202.01826`**: In the expansion of $\frac{\partial V(\mathbf{x})}{\partial x_E}$ and the subsequent identity list in the proof of Theorem 2 (`GPlane3D.tex` lines 374 and 383), the coefficient of $R_3^2$ is written with the factor $(y_3 - y_1)\Lambda$:
     $$\mu_E \nu_3 - \nu_E \mu_3 - (y_3 - y_1)\Lambda = 0.$$
   - **Note**: In the preceding display (`GPlane3D.tex` line 362), the $R_3^2$ term carries the factor $-\frac{1}{2}(y_1 - y_2) R_3^2$ rather than $-\frac{1}{2}(y_3 - y_1) R_3^2$. Consequently, the expression $\mu_E \nu_3 - \nu_E \mu_3 - (y_3 - y_1)\Lambda$ evaluates to $(2 y_1 - y_2 - y_3)\Lambda$, which is nonzero whenever $\Lambda \neq 0$ and $2 y_1 \neq y_2 + y_3$. On the initial state $\mathbf{x}_0$ of Example 2 (`GPlane3D.tex` line 614), it evaluates to $21624489 / 6250 = 3459.91824 \neq 0$ (verified in `Papers.arxiv_2202_01826.errata_line374_counterexample`).
   - **Resolution**: Replacing $(y_3 - y_1)\Lambda$ by $(y_1 - y_2)\Lambda$ yields the exact polynomial identity
     $$\mu_E \nu_3 - \nu_E \mu_3 - (y_1 - y_2)\Lambda = 0$$
     (proved in `Papers.arxiv_2202_01826.muE_mul_nu_sub_nuE_mul_mu_zero`), which recovers the paper's stated partial derivative formula $\frac{\partial V(\mathbf{x})}{\partial x_E} = \frac{\nu_E}{\Lambda}(x_E - x^*)$ (`GPlane3D.tex` line 390) without modification.

## Source & Attribution

- **Title**: *Optimal Strategies for the Game of Protecting a Plane in 3-D*
- **Author(s)**: Eloy Garcia, Isaac Weintraub, David W. Casbeer, Meir Pachter
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2202.01826 (`arXiv:2202.01826`); arXiv math.OC (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization covers the complete analytical and geometric theory of the three-pursuer, one-evader equal-speed reach-avoid differential game of protecting the plane $\Omega_G = \{(x, y, z) \in \mathbb{R}^3 \mid z = 0\}$ (`GPlane3D.tex`, Sections II–V):

- **Game formulation, Type $E$ preference order, and straight-line optimal play (Section II)**: Single-integrator kinematics on $\mathbb{R}^{12}$ with unit-sphere velocity controls $\mathcal{U} = \{\mathbf{u} \in \mathbb{R}^3 \mid \|\mathbf{u}\|_2 = 1\}$, two-termination set $\mathcal{T} = \mathcal{T}_p \cup \mathcal{T}_e$, Type $E$ order of preference over terminating payoffs and non-termination $\Upsilon$ (`Definition 1`), Pontryagin Hamiltonian saddle-point optimization over $\mathcal{U}$, co-state constancy, and straight-line optimal trajectories (`Theorem 1`).
- **Dominance regions, closed-form Value function, and HJI verification (Section III)**: Bisector planes $H_i(\mathbf{x}, \mathbf{p}) = 0$ and evader reachable region $\mathcal{E} = \bigcap_{i=1}^3 \mathcal{E}_i$, exact cofactor and Plücker identities, uniqueness and equidistance of the optimal interception point $I^*(\mathbf{x})$, Fréchet derivative and $C^1$ regularity of $V(\mathbf{x})$, Hamilton–Jacobi–Isaacs (HJI) PDE verification (`Theorem 2`), minimax saddle-point inequality, and closed-loop straight-line trajectory capture at $t_f = d_E(\mathbf{x}_0)$.
- **Barrier surface and Game of Kind solution (Section IV)**: Closed-form Barrier function $B(\mathbf{x})$ and Barrier surface $\mathcal{B} = \mathcal{B}_{xy} \cap \mathcal{B}_s$ (`Theorem 3`), fixed-pursuer 3-D cross-section sphere $\mathcal{C} = \mathcal{C}_{xy} \cap \mathcal{C}_s$ (`Corollary 1`), and barycentric convexity proof that $\Lambda(\mathbf{x}) \neq 0$ holds throughout $\mathcal{R}_p \cap \mathcal{B}_{xy}$ whenever the pursuers' $x$-$y$ projections are non-collinear.
- **Numerical examples (Section V)**: Rational and numerical verification of Examples 1 and 2 (serving also as a joint non-vacuity witness on the intended domain) and sub-optimality of greedy descent in Example 4. (Numerical simulation trajectory plots referenced as `.eps` figures in the TeX source are not present in the arXiv source bundle.)

## Module Map

All declarations live in `namespace Papers.arxiv_2202_01826` and are re-exported by `Papers/arxiv_2202_01826.lean`:

- [`Papers/arxiv_2202_01826/Defs.lean`](Papers/arxiv_2202_01826/Defs.lean): State space, dynamics, Type $E$ preference relations, Hamiltonian, dominance half-spaces, Value function, state-feedback strategies, Barrier function, and Barrier surface cross-sections.
- [`Papers/arxiv_2202_01826/GameDynamics.lean`](Papers/arxiv_2202_01826/GameDynamics.lean): Type $E$ preference order theorems (`Definition 1`), Pontryagin Hamiltonian saddle-point characterization on $\mathcal{U}$, and constant-heading straight-line trajectories (`Theorem 1`).
- [`Papers/arxiv_2202_01826/OptimalStrategies.lean`](Papers/arxiv_2202_01826/OptimalStrategies.lean): Dominance half-space equivalences, cofactor identities, uniqueness and equidistance of $I^*(\mathbf{x})$, $C^1$ differentiability of $V(\mathbf{x})$, HJI verification (`Theorem 2`), and closed-loop optimal trajectory synthesis.
- [`Papers/arxiv_2202_01826/BarrierSurface.lean`](Papers/arxiv_2202_01826/BarrierSurface.lean): Equidistance of $(a, b, 0)$, Barrier surface characterization (`Theorem 3`), fixed-pursuer spherical cross-section (`Corollary 1`), barycentric non-degeneracy on $\mathcal{R}_p \cap \mathcal{B}_{xy}$, and Section V examples.

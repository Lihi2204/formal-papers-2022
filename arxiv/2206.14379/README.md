# A projection method for porous media flow (`arXiv:2206.14379v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the continuum theory, staggered finite-difference and ENO2 discretizations, Chorin-style projection time-stepping, bilinear finite-element pressure solver, finite-strain viscoelastic constitutive equations, analytical manufactured solutions, and Flory–Huggins / Cahn–Hilliard gel thermodynamics from Nicholas J. Derr and Chris H. Rycroft, *"A projection method for porous media flow"*.

## Formalization Notes

1. **Section 3.5 (`main_arxiv.tex`, line 484, following Eq. (44)) — Parenthetical Jacobian sign in solid contraction**:
   - **Compiled source statement**: Following the volume-fraction Jacobian relation $J = \det \mathbf{F} = \phi_0 / \phi$ (Eq. (44), line 481), line 484 of `arXiv:2206.14379v1` states:
     > *"Specifically, if the solid contracts ($J < 0$) the amount of solid at a position in space must go up ($\phi > \phi_0$) and vice versa."*
   - **Note**: For physical solid volume fractions $\phi_0 > 0$ and $\phi > 0$, the Jacobian determinant $J = \phi_0 / \phi$ is strictly positive ($J > 0$), as is also required by the neo-Hookean stress power law $J^{1 + 2/D}$ in Eq. (43) (line 475). When the solid contracts ($\phi > \phi_0 > 0$), $J = \phi_0 / \phi$ satisfies $0 < J < 1$ rather than $J < 0$.
   - **Counterexample & adjusted formulation (`Papers/arxiv-2206.14379/Errata.lean`, `Papers/arxiv-2206.14379/ConstitutiveStress.lean`)**:
     - `contraction_neg_jacobian_counterexample` exhibits the explicit physical values $\phi_0 = 1/4$, $\phi = 1/2$, and $J = \phi_0 / \phi = 1/2$, where $\phi > \phi_0 > 0$ holds while $J < 0$ is false (`contraction_neg_jacobian_false`, `contraction_neg_jacobian_not_iff`), and `det_isotropicContractionMatrix_mem_Ioo` verifies $0 < \det((1/2)\mathbf{I}_d) < 1$ for any dimension $d \ge 1$.
     - `contraction_jacobian_repaired` (and `jacobian_lt_one_iff_init_lt_phi` in `ConstitutiveStress.lean`) establishes the sharp equivalence $0 < J < 1 \iff \phi_0 < \phi$ for $\phi_0, \phi > 0$ and $J = \phi_0 / \phi$.

2. **Section 2.1 (`main_arxiv.tex`, line 187, Eq. (5a)) — External solid mass source term**:
   - **Compiled source statement**: In Eq. (4) (line 181), the phase volume-fraction conservation equation includes both interphase transfer and external source terms $(s_{\alpha \leftarrow \beta} + s_\alpha)/\hat{\rho}_\alpha$, and Eq. (5b) (line 190) retains the external solid source term $+ s_\s / \hat{\rho}^\s$. However, Eq. (5a) (line 187) writes $\partial_t \phi + \nabla \cdot (\phi \mathbf{v}_\s) = s_{\s \leftarrow \f} / \hat{\rho}^\s$, omitting $+ s_\s / \hat{\rho}^\s$.
   - **Formalization (`Papers/arxiv-2206.14379/ContinuumMixture.lean`)**: `phaseVolumeFractionBalance_iff_coupled` proves the equivalence between the phase balance laws (Eq. (4)) and the printed Eqs. (5a)–(5b) under the hypothesis `s_s x t = 0`, while `phaseVolumeFractionBalance_iff_coupled_general` establishes the equivalence for arbitrary external solid source `s_s` by restoring `(s_sf x t + s_s x t) / ρhat_s`.

## Source & Attribution

- **Title**: *A projection method for porous media flow*
- **Author(s)**: Nicholas J. Derr, Chris H. Rycroft
- **Copyright**: Copyright © 2022 Nicholas J. Derr, Chris H. Rycroft (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.14379 (`arXiv:2206.14379v1`); arXiv physics.flu-dyn (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized content**: All mathematical definitions, derivations, spatial and temporal discretizations, conservation and summation-by-parts adjointness identities, `Q1` finite-element stiffness/load assemblies, finite-strain neo-Hookean and Kelvin–Voigt constitutive laws, analytical manufactured-solution verification theorems, and Flory–Huggins / Cahn–Hilliard spinodal thermodynamics in Sections 2–4 (Eqs. 1–52), plus a counterexample and adjusted formulation for a sign/bound discrepancy in Section 3.5 (`## Formalization Notes`).
- **Empirical experiments outside formal scope**: Floating-point C++/PETSc/MPI execution, empirical grid-convergence plots (`fig:mms`), phase-separation simulation snapshots (`fig:comp`), and multi-core wall-clock scaling measurements (`fig:gel_parallel`) in Section 4 are numerical experiments and are not formalized as theorems.

## Module Structure

| Module | Paper Section & Equations | Key Formalized Results |
|:--- |:--- |:--- |
| `Papers/arxiv-2206.14379/ContinuumMixture.lean` | Section 2, Eqs. (1)–(11) | Microscale phase averaging, apparent vs. intrinsic densities and stresses, equivalence of phase mass balance with solid volume-fraction transport and biphasic incompressibility, Carman–Kozeny drag, effective stress decomposition, total mechanical equilibrium, and Darcy flux law. |
| `Papers/arxiv-2206.14379/StaggeredGrid.lean` | Sections 3.1–3.2, Eqs. (12)–(22) | 2D and 3D staggered Cartesian grid geometry, periodic index wrapping, second-order corner-to-center, wall-to-center, and center-to-wall stencils, quadratic polynomial exactness, discrete conservation laws, and discrete summation-by-parts adjointness. |
| `Papers/arxiv-2206.14379/EnoAdvection.lean` | Section 3.2, Eqs. (23)–(28) | 1D, 2D, and 3D ENO2 smoothness indicators and upwind stencil selection, shift/scaling/reflection invariances, and exactness on general quadratic polynomials. |
| `Papers/arxiv-2206.14379/ProjectionTimeStep.lean` | Sections 3.3 & 3.5, Eqs. (29)–(36), (42) | Heun's two-stage RK2 method (exactness on quadratic trajectories), discrete periodic solid mass conservation, reference map Heun–ENO2 advection, intermediate velocity predictors, Chorin velocity projection deriving the elliptic pressure-increment PDE, third-order local truncation error scaling, and `Q1` projection energy nonnegativity. |
| `Papers/arxiv-2206.14379/BilinearProjection.lean` | Section 3.4, Eqs. (37)–(41) | Reference and global periodic `Q1` bilinear hat basis functions (partition of unity), exact closed-form integration of the `4 × 4` element stiffness matrix and load vector, global assembly, symmetry, positive semidefiniteness, constant-vector nullspace, and identification of the load vector with the cell-to-corner divergence. |
| `Papers/arxiv-2206.14379/ConstitutiveStress.lean` | Section 3.5, Eqs. (42)–(45) | Reference map kinematics, deformation gradient inversion `F = (∂X/∂x)⁻¹`, material advection `D^s X / Dt = 0`, compressible neo-Hookean elastic stress, volume-fraction Jacobian relation `J = φ₀ / φ`, and Kelvin–Voigt viscous stress with Clausius–Duhem dissipation. |
| `Papers/arxiv-2206.14379/ManufacturedAndGels.lean` | Sections 4.1–4.2, Eqs. (46)–(52) | Analytical manufactured solutions (strict volume-fraction bounds, exact biphasic incompressibility, exact solid mass conservation PDE, and manufactured body-force momentum balances) and Flory–Huggins / Cahn–Hilliard gel free energy, spinodal instability (`χ > 2`), and osmotic-capillary body force `f_t = -φ ∇μ`. |
| `Papers/arxiv-2206.14379/Errata.lean` | Section 3.5, line 484 | Counterexample and adjusted formulation for the parenthetical solid-contraction condition `J < 0` under `J = φ₀ / φ`. |
| `Papers/arxiv-2206.14379.lean` | Root re-export | Public re-export module for `Papers.arxiv_2206_14379`. |

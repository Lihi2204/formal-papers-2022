# Two-Field Mixed `hp`-Finite Elements for Refined Theories of Thermodynamics (`arXiv:2209.08525v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the analytical, finite-element, matrix-algebraic, and time-integration theory in Balázs Tóth, Zsombor Molnár, and Róbert Kovács, *Two-field mixed hp-finite elements for time-dependent problems in the refined theories of thermodynamics* (`arXiv:2209.08525v2`).

## Formalization Notes

The notes below record a mathematical statement discrepancy identified during formalization of Balázs Tóth, Zsombor Molnár, and Róbert Kovács, *Two-field mixed hp-finite elements for time-dependent problems in the refined theories of thermodynamics* (`arXiv:2209.08525v2`, `elsarticle-template.tex`).

### 1. Missing `\kappa^2` Factor on the Boundary Term of Eq. (10)

- **Source location**: `arXiv:2209.08525v2`, Section 2.1.2 ("Guyer--Krumhansl model"), Eq. (10) (`elsarticle-template.tex`, lines 178–179).
- **Note**:
  The strong Guyer--Krumhansl constitutive equation Eq. (2) on `\Omega = (0, \ell)` reads
  $$\tau\,\dot{q} + q + \lambda\,T' - \kappa^2\,q'' = 0.$$
  Testing against `v \in H^1(\Omega)` and integrating the second-order term `-\int_{\Omega} \kappa^2\,q''\,v\,\mathrm{d}\Omega` by parts yields
  $$-\kappa^2\bigl(q'(\ell)\,v(\ell) - q'(0)\,v(0)\bigr) + \int_{\Omega} \kappa^2\,q'\,v'\,\mathrm{d}\Omega.$$
  Moving the boundary term to the right-hand side therefore gives
  $$\int_{\Omega} \tau\,\dot{q}\,v\,\mathrm{d}\Omega + \int_{\Omega} q\,v\,\mathrm{d}\Omega + \int_{\Omega} \lambda\,T'\,v\,\mathrm{d}\Omega + \int_{\Omega} \kappa^2\,q'\,v'\,\mathrm{d}\Omega = \kappa^2\bigl(q'(\ell)\,v(\ell) - q'(0)\,v(0)\bigr).$$
  In `arXiv:2209.08525v2`, Eq. (10) omits the coefficient `\kappa^2` on the right-hand side and prints `q'(\ell)\,v(\ell) - q'(0)\,v(0)`. Whenever `\kappa^2 \neq 1` and `q'(\ell)\,v(\ell) - q'(0)\,v(0) \neq 0`, the printed equality fails for smooth strong solutions of Eqs. (2)–(3) and does not reduce to the Maxwell--Cattaneo--Vernotte equation Eq. (8) at `\kappa^2 = 0` when `q'(\ell)\,v(\ell) - q'(0)\,v(0) \neq 0`.
- **Lean counterexample on genuine Sobolev/L² carriers**:
  In [`Papers/arxiv_2209_08525/VariationalFormulation.lean`](Papers/arxiv_2209_08525/VariationalFormulation.lean), both the literal printed equation (`gkVarEq2Literal`) and the amended form (`gkVarEq2`) are formalized on `TauCeti.W1p` (`SobolevH1`) and `MeasureTheory.Lp` (`LebesgueL2`):
  - `exists_strong_gk_counterexample_gkVarEq2Literal` exhibits the smooth strong solution
    $$T(t, x) = T_c - \frac{t}{\rho\,c_V} - \frac{x^2}{2\lambda}, \qquad q(t, x) = x$$
    (with Dirichlet temperature `\tilde{T}(t) = T_c - t/(\rho c_V)`, Neumann flux `\tilde{q}(t) = \ell`, initial data `T_0(x) = T_c - x^2/(2\lambda)`, `q_0(x) = x`, positive parameters `0 < \ell, \rho, c_V, \lambda`, and arbitrary `\tau \in \mathbb{R}`, in particular `\tau > 0`), proves all strong PDE, regularity, boundary, and initial conditions together with `gkVarEq1` and the repaired `gkVarEq2`, and constructs `v = q \in H^1_{0,L}(0, \ell)` satisfying `\neg gkVarEq2Literal` whenever `\kappa^2 \neq 1`.
  - `rock_params_counterexample_gkVarEq2Literal` specializes this counterexample to the Section 3 rock-like material parameters (`\ell = 0.005`, `\rho = 2600`, `c_V = 800`, `\tau = 0.3`, `\lambda = 1`, `T_c = 293`) for both `\kappa^2 = 8 \times 10^{-6}` and `\kappa^2 = 0.8`.
- **Formalized statement**:
  `strong_implies_gk_variational`, `strong_implies_gk_variational_of_differentiableAt`, `gk_variational_iff_strong`, and `gk_variational_iff_strong_of_differentiableAt` prove exact strong-to-weak and weak-to-strong equivalence for `gkVarEq1` together with the corrected `gkVarEq2`, and `gkVarEq2_zero_iff_mcvVarEq2` proves exact reduction to `mcvVarEq2` at `\kappa = 0`.

## Source & Attribution

- **Title**: *Two-field mixed hp-finite elements for time-dependent problems in the refined theories of thermodynamics*
- **Author(s)**: Balázs Tóth, Zsombor Molnár, Róbert Kovács
- **Copyright**: Copyright © 2022 Balázs Tóth, Zsombor Molnár, Róbert Kovács (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.08525 (`arXiv:2209.08525v2`); arXiv math.NA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Boundaries

This formalization verifies the analytical formulations, function-space constructions, discrete matrix properties, implicit `\theta`-method solvability and energy stability, and benchmark problem data of Sections 1–3 of `arXiv:2209.08525v2` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), covering both Section 2's mixed Dirichlet–Neumann boundary conditions and Section 3's pure-Neumann heat-flux boundary conditions, subject to the empirical scope note below:

- **Strong PDEs and two-field variational formulations (Sections 1 & 2.1)**: Classical Fourier, dynamic-pressure, and Hooke constitutive laws, 1D energy balance, Guyer--Krumhansl and Maxwell--Cattaneo--Vernotte constitutive PDEs, Dirichlet/Neumann/initial conditions, and strong-to-weak / weak-to-strong equivalences on first-order Sobolev (`TauCeti.W1p`) and square-integrable (`MeasureTheory.Lp`) spaces (for both Section 2's mixed BCs in `VariationalFormulation.lean` and Section 3's pure-Neumann BCs in `PureNeumannFormulation.lean`).
  - As documented in `## Formalization Notes`, Eq. (10) in `arXiv:2209.08525v2` omits the factor `\kappa^2` on the boundary flux-gradient term `q'(\ell) v(\ell) - q'(0) v(0)`. Both the literal formula (`gkVarEq2Literal`, with compiling counterexamples) and the corrected formula (`gkVarEq2`, proving strong/weak equivalence) are formalized.
- **Hierarchical `hp`-FEM spaces & discrete de Rham structure (Sections 2.2 & 3)**: Master element `(-1, 1)`, affine physical element mappings, $H^1$-orthonormal integrated Legendre bubble shape functions `N_k`, global `C^0` conforming, left-homogeneous (`HpHomogLeftDOF`), both-endpoint-homogeneous (`HpHomogBothDOF`), and broken `hp`-FEM spaces with exact 1D derivative isomorphism `(V_h \cap H^1_{0,L}) \simeq Q_h`, Table 1 degree assignments, and DOF counts for both Section 2's mixed spaces (`section3_dof_counts`) and Section 3's pure-Neumann spaces (`section3_neumann_dof_counts`).
  - Note that the text of Section 2.2 writes `0 < x_1 < \dots < x_{n+1} = \ell` for the mesh nodes covering `\Omega = (0, \ell)`; the formalization indexes strict subdivisions of `[0, \ell]` with left boundary `nodes 0 = 0` and right boundary `nodes n = \ell` (`Order.IsStrictIntervalSubdivision`).
- **Semidiscrete matrix and block systems (Sections 2.2 & 3)**: Sobolev/L² lifts of the finite-element bases, consistent matrices (`\mathcal{C}`, `\mathcal{T}`, `\mathcal{K}`, `\mathcal{Q}`) for both Section 2 mixed (`SemidiscreteMatrix.lean`, `SemidiscreteBlocks.lean`) and Section 3 pure-Neumann (`PureNeumannFormulation.lean`, `PureNeumannBlocks.lean`) boundary conditions, symmetry and positive-definiteness of `\mathcal{C}`, `\mathcal{T}`, `\mathcal{K}`, and sign-flipped block energy matrix `\mathcal{A}^+`, full column rank of `\mathcal{Q}` (mixed) and constant-mode kernel characterization `mcvNeumannCouplingMatrix_mulVec_eq_zero_iff` (pure-Neumann), variational-to-matrix equivalence for Eqs. (11) and (12), and semidiscrete energy dissipation.
- **Transient numerical analysis & rock-material benchmarks (Section 3)**: Continuous and discrete maximum-norm relative error measures, implicit `\theta`-method step matrices and unique solvability for `-1 < \theta`, exact single-step discrete energy balance and unconditional energy stability for `0 \le \theta` (for both mixed `TransientAnalysis.lean` and pure-Neumann `PureNeumannTransient.lean` systems), analytical properties of the Neumann heat-pulse excitation `\tilde{q}_0(t)` (positivity, smoothness, exponential decay, closed-form integral `80` J/m², peak time, and equilibrium initial state `T_0 = 293` K, `q_0 = 0`), and joint intended-domain non-vacuity across all Section 3 rock-material parameters, refinement schedules, polynomial degrees, and `\theta \in [0, 1]` (`section3_rock_joint_nonvacuity` for Section 2 mixed operators and `section3_neumann_rock_joint_nonvacuity` for Section 3 pure-Neumann heat-pulse and homogeneous operators).

**Empirical scope note**: Figures 1–11 in Section 3 (whose external `.dat` and `.eps` data files are not present in the source archive) and the solver timing comparisons against COMSOL in Sections 3–4 are empirical numerical observations rather than proved mathematical theorems; the formalization establishes the underlying discrete well-posedness, energy stability, error-norm definitions, DOF counts, and problem data for both the mixed and pure-Neumann discretizations, while empirical convergence plots and wall-clock benchmarks lie outside deductive verification.

## Module Map

| Source section | Lean module | Main formalized content |
|:--- |:--- |:--- |
| Sections 1 & 2.1 (mixed) | [`VariationalFormulation.lean`](Papers/arxiv_2209_08525/VariationalFormulation.lean) | Constitutive laws, strong 1D PDEs, `SobolevH1`/`LebesgueL2` lifts, MCV & GK strong/weak equivalences, Eq. (10) counterexamples |
| Section 2.2 (spaces & mixed DOFs) | [`HierarchicalBasis.lean`](Papers/arxiv_2209_08525/HierarchicalBasis.lean) | Master element, Legendre bubble modes, global conforming/broken `hp`-FEM spaces, 1D de Rham isomorphism, Table 1, mixed DOF counts |
| Section 2.2 (mixed matrices) | [`SemidiscreteMatrix.lean`](Papers/arxiv_2209_08525/SemidiscreteMatrix.lean) | Sobolev/L² finite-element lifts, consistent mixed matrices, SPD properties, full column rank of `\mathcal{Q}` |
| Section 2.2 (mixed block ODEs) | [`SemidiscreteBlocks.lean`](Papers/arxiv_2209_08525/SemidiscreteBlocks.lean) | Mixed block matrices `\mathcal{A}`, `\mathcal{B}`, sign-flipped positive energy forms, variational equivalence, semidiscrete energy dissipation |
| Section 3 (errors & mixed `\theta`-steps) | [`TransientAnalysis.lean`](Papers/arxiv_2209_08525/TransientAnalysis.lean) | Error norms, implicit `\theta`-method solvability & discrete energy stability for Section 2 `HpHomogLeftDOF` block systems |
| Sections 2.1 & 3 (pure-Neumann continuous/matrices) | [`PureNeumannFormulation.lean`](Papers/arxiv_2209_08525/PureNeumannFormulation.lean) | Pure-Neumann variational formulations, `HpHomogBothDOF` & boundary lift, `section3_neumann_dof_counts`, spatial matrices & constant-mode kernel |
| Sections 2.2 & 3 (pure-Neumann block ODEs) | [`PureNeumannBlocks.lean`](Papers/arxiv_2209_08525/PureNeumannBlocks.lean) | Pure-Neumann load & GK boundary-lift vectors, block matrices, variational equivalences, semidiscrete energy balance/dissipation |
| Section 3 (pure-Neumann `\theta`-integration) | [`PureNeumannTransient.lean`](Papers/arxiv_2209_08525/PureNeumannTransient.lean) | Implicit `\theta`-method solvability, discrete energy balance (flux-driven & homogeneous), and stability for Section 3 pure-Neumann systems |
| Section 3 (heat pulse & rock benchmarks) | [`RockExperiments.lean`](Papers/arxiv_2209_08525/RockExperiments.lean) | Heat pulse `\tilde{q}_0(t)`, equilibrium initial data, rock parameters, $h$/$p$ schedules, mixed & pure-Neumann joint non-vacuity |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system
python3 .lake/packages/PaperLib/scripts/pre_commit.py
```

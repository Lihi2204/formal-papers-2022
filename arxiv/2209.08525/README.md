# Two-Field Mixed `hp`-Finite Elements for Refined Theories of Thermodynamics (`arXiv:2209.08525v1`)

Lean 4 (`v4.36.0`, `module` system) formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the analytical, finite-element, matrix-algebraic, and time-integration theory in Balázs Tóth, Zsombor Molnár, and Róbert Kovács, *Two-field mixed hp-finite elements for time-dependent problems in the refined theories of thermodynamics* (`arXiv:2209.08525v1`).

## Formalization Notes

The notes below record a mathematical statement discrepancy identified during formalization of Balázs Tóth, Zsombor Molnár, and Róbert Kovács, *Two-field mixed hp-finite elements for time-dependent problems in the refined theories of thermodynamics* (`arXiv:2209.08525v1`, `elsarticle-template.tex`).

### 1. Missing `\kappa^2` Factor on the Boundary Term of Eq. `\eqref{GKvareq2}`

- **Source location**: `arXiv:2209.08525v1`, Section 2.1.2 ("Guyer--Krumhansl model"), Eq. `(10)` (, `elsarticle-template.tex`, lines 178–179).
- **Note**:
  The strong Guyer--Krumhansl constitutive equation `\eqref{GKeq}` on `\Omega = (0, \ell)` reads
  $$\tau\,\dot{q} + q + \lambda\,T' - \kappa^2\,q'' = 0.$$
  Testing against `v \in H^1(\Omega)` and integrating the second-order term `-\int_{\Omega} \kappa^2\,q''\,v\,\mathrm{d}\Omega` by parts yields
  $$-\kappa^2\bigl(q'(\ell)\,v(\ell) - q'(0)\,v(0)\bigr) + \int_{\Omega} \kappa^2\,q'\,v'\,\mathrm{d}\Omega.$$
  Moving the boundary term to the right-hand side therefore gives
  $$\int_{\Omega} \tau\,\dot{q}\,v\,\mathrm{d}\Omega + \int_{\Omega} q\,v\,\mathrm{d}\Omega + \int_{\Omega} \lambda\,T'\,v\,\mathrm{d}\Omega + \int_{\Omega} \kappa^2\,q'\,v'\,\mathrm{d}\Omega = \kappa^2\bigl(q'(\ell)\,v(\ell) - q'(0)\,v(0)\bigr).$$
  In `arXiv:2209.08525v1`, Eq. `\eqref{GKvareq2}` omits the coefficient `\kappa^2` on the right-hand side and prints `q'(\ell)\,v(\ell) - q'(0)\,v(0)`. Whenever `\kappa^2 \neq 1` and `q'(\ell)\,v(\ell) - q'(0)\,v(0) \neq 0`, the printed equality fails for smooth strong solutions of `\eqref{GKeq}`–`\eqref{bale}` and does not reduce to the Maxwell--Cattaneo--Vernotte equation `\eqref{MCVvareq2}` at `\kappa^2 = 0` when `q'(\ell)\,v(\ell) - q'(0)\,v(0) \neq 0`.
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
- **Source**: https://arxiv.org/abs/2209.08525 (`arXiv:2209.08525v1`); arXiv math.NA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Boundaries

This formalization verifies the analytical formulations, function-space constructions, discrete matrix properties, implicit `\theta`-method solvability and energy stability, and benchmark problem data of Sections 1–3 of `arXiv:2209.08525v1` under standard Lean axioms, subject to the boundary-condition and empirical scope boundaries detailed below:

- **Strong PDEs and two-field variational formulations (Sections 1 & 2.1)**: Classical Fourier, dynamic-pressure, and Hooke constitutive laws, 1D energy balance, Guyer--Krumhansl and Maxwell--Cattaneo--Vernotte constitutive PDEs, Dirichlet/Neumann/initial conditions, and strong-to-weak / weak-to-strong equivalences on first-order Sobolev (`TauCeti.W1p`) and square-integrable (`MeasureTheory.Lp`) spaces (–, –).
  - As documented in `## Formalization Notes`, Eq. `\eqref{GKvareq2}` in `arXiv:2209.08525v1` omits the factor `\kappa^2` on the boundary flux-gradient term `q'(\ell) v(\ell) - q'(0) v(0)`. Both the literal formula (`gkVarEq2Literal`, with compiling counterexamples) and the corrected formula (`gkVarEq2`, proving strong/weak equivalence) are formalized.
- **Hierarchical `hp`-FEM spaces & discrete de Rham structure (Section 2.2)**: Master element `(-1, 1)`, affine physical element mappings, $H^1$-orthonormal integrated Legendre bubble shape functions `N_k`, global `C^0` conforming and broken `hp`-FEM spaces with exact 1D derivative isomorphism `(V_h \cap H^1_{0,L}) \simeq Q_h`, Table 1 degree assignments, and DOF counts (`section3_dof_counts`) for the Section 2 mixed spaces (`HpHomogLeftDOF` temperature and unconstrained flux) on the Section 3 benchmark meshes and polynomial degrees.
  - Note that the text of Section 2.2 writes `0 < x_1 < \dots < x_{n+1} = \ell` for the mesh nodes covering `\Omega = (0, \ell)`; the formalization indexes strict subdivisions of `[0, \ell]` with left boundary `nodes 0 = 0` and right boundary `nodes n = \ell` (`Order.IsStrictIntervalSubdivision`).
- **Semidiscrete matrix and block systems (Section 2.2)**: Sobolev/L² lifts of the finite-element bases, consistent matrices (`\mathcal{C}`, `\mathcal{T}`, `\mathcal{K}`, `\mathcal{Q}`), symmetry and positive-definiteness of `\mathcal{C}`, `\mathcal{T}`, `\mathcal{K}`, and sign-flipped block energy matrix `\mathcal{A}^+`, full column rank of `\mathcal{Q}`, variational-to-matrix equivalence for `\eqref{eq:time-dependent_matrix-equation}` and `\eqref{system}` (covering both general boundary flux-gradient loads `gkFluxGradLoadVec` and the homogeneous `\boldsymbol{0}`-RHS discrete case), and semidiscrete energy dissipation.
- **Transient numerical analysis & rock-material benchmarks (Section 3)**: Continuous and discrete maximum-norm relative error measures, implicit `\theta`-method step matrices and unique solvability for `-1 < \theta`, exact single-step discrete energy balance and unconditional energy stability for `0 \le \theta`, analytical properties of the Neumann heat-pulse excitation `\tilde{q}_0(t)` (positivity, smoothness, exponential decay, closed-form integral `80` J/m², peak time, and equilibrium initial state `T_0 = 293` K, `q_0 = 0`), and joint intended-domain non-vacuity across all Section 3 rock-material parameters, refinement schedules, polynomial degrees, and `\theta \in [0, 1]`.

**Boundary-condition and empirical scope disclosures**:
1. Sections 1–2 derive the variational and semidiscrete matrix system for mixed Dirichlet–Neumann boundary conditions (`T(t, 0) = \tilde{T}(t)`, `q(t, \ell) = \tilde{q}(t)`), whereas Section 3 specifies pure Neumann heat-flux boundary conditions (`\tilde{q}_0(t)` at `x = 0` and `\tilde{q}_\ell(t) = 0` at `x = \ell`). Only the mixed homogeneous-left-Dirichlet / right-Neumann discrete space (`HpHomogLeftDOF`, `T_h(t, 0) = 0`, right flux `q_\ell`) has formalized semidiscrete matrices (`SemidiscreteMatrix.lean`, `SemidiscreteBlocks.lean`) and discrete energy balance/stability theorems (`mcv_semidiscrete_energy_balance`, `gk_semidiscrete_energy_balance`, `mcvDiscreteEnergy_step_balance`, `gkDiscreteEnergy_step_balance`). Section 3's pure-Neumann excitation `\tilde{q}_0(t)` (`heatPulseFlux`) and `\tilde{q}_\ell = 0` (`rearPulseFlux`) are verified analytically alongside `equilibrium_initial_energyBalance_gkConstitutive` (`RockExperiments.lean`), and `section3_rock_joint_nonvacuity` instantiates the Section 2 `HpHomogLeftDOF` operators (`q_\ell = 0`) at Section 3 rock parameters; no separate pure-Neumann discrete matrix assembly or pure-Neumann discrete energy identity is formalized.
2. Figures 1–11 in Section 3 (whose external `.dat` and `.eps` data files are not present in the source archive) and the solver timing comparisons against COMSOL in Sections 3–4 are empirical numerical observations rather than proved mathematical theorems; the formalization establishes the underlying discrete well-posedness, energy stability, error-norm definitions, mixed-space DOF counts, and problem data, while empirical convergence plots and wall-clock benchmarks lie outside deductive verification.

## Module Map

| Source section | Lean module | Main formalized content |
|:--- |:--- |:--- |
| Umbrella export | [`Papers/arxiv_2209_08525.lean`](Papers/arxiv_2209_08525/) | Re-exports all six paper modules |
| Sections 1 & 2.1 | [`VariationalFormulation.lean`](Papers/arxiv_2209_08525/VariationalFormulation.lean) | Constitutive laws, strong 1D PDEs, `SobolevH1`/`LebesgueL2` lifts, MCV & GK strong/weak equivalences, `\eqref{GKvareq2}` counterexamples |
| Section 2.2 (spaces) & Section 3 (DOF counts) | [`HierarchicalBasis.lean`](Papers/arxiv_2209_08525/HierarchicalBasis.lean) | Master element, Legendre bubble modes, global conforming/broken `hp`-FEM spaces, 1D de Rham isomorphism, Table 1, Section 2 mixed-space DOF counts |
| Section 2.2 (element/global matrices) | [`SemidiscreteMatrix.lean`](Papers/arxiv_2209_08525/SemidiscreteMatrix.lean) | Sobolev/L² finite-element lifts, consistent matrices, SPD properties, full column rank of `\mathcal{Q}` |
| Section 2.2 (block ODEs) | [`SemidiscreteBlocks.lean`](Papers/arxiv_2209_08525/SemidiscreteBlocks.lean) | Block matrices `\mathcal{A}`, `\mathcal{B}`, sign-flipped positive energy forms, variational equivalence, semidiscrete energy dissipation |
| Section 3 (error measures & `\theta`-integration) | [`TransientAnalysis.lean`](Papers/arxiv_2209_08525/TransientAnalysis.lean) | Error norms, implicit `\theta`-method solvability & discrete energy stability for Section 2 `HpHomogLeftDOF` block systems |
| Section 3 (heat pulse & rock parameters) | [`RockExperiments.lean`](Papers/arxiv_2209_08525/RockExperiments.lean) | Heat pulse `\tilde{q}_0(t)`, equilibrium initial data, rock parameters, $h$/$p$ schedules, joint non-vacuity |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2209_08525'
lake exe axioms --module 'Papers.arxiv_2209_08525'
```

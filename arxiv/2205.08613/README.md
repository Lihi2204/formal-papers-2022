# Fast and Accurate Method for Computing Non-Smooth Solutions to Constrained Control Problems (`arXiv:2205.08613v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical formulations, piecewise Lagrange
discretizations, Gauss–Legendre quadrature residual bounds, flexible-mesh nonlinear programs, and
three-dimensional rigid-body attitude kinematics from `arXiv:2205.08613v1`.

## Formalization Notes

See [Formalization Notes](#formalization-notes) for details on:
1. Indexing Equations (12a)–(12b) over all $N$ subintervals $i \in \{0, \dots, N - 1\}$ rather than
   $i \in \{1, \dots, N - 1\}$ so strict node ordering $t_0 < t_1 < \dots < t_N$ holds whenever
   $(N - 1)\phi \ge 1$ (`Papers.arxiv_2205_08613.erratum1_literal_flexible_mesh_counterexample`,
   `Papers.arxiv_2205_08613.not_forall_strictMono_of_isLiteralFlexibleMesh`).
2. Even-$N$ parity required for the uniform mesh of Equation (7) on $[0, t_f]$ to place a mesh node
   at $t = t_f / 2$ (versus $t_f / 2 \in (t_7, t_8)$ for $N = 15$,
   `Papers.arxiv_2205_08613.uniformMesh_fifteen_satellite_ne_half`), and normalization of panel
   quadrature weights $w_i^k$ by $((t_f - t_0) N_F)^{-1}$ in Equations (10)–(11) to match the
   scaled residual $\epsilon_R$ of Equation (2).

This document records two minor index and parity discrepancies identified while formalizing the
compiled LaTeX source of Lucian Nita, Eduardo M. G. Vila, Marta A. Zagorowska, Eric C. Kerrigan,
Yuanbo Nie, Ian McInerney, and Paola Falugi, *"Fast and accurate method for computing non-smooth
solutions to constrained control problems"* (`arXiv:2205.08613v1`, DOI
`10.23919/ECC55457.2022.9838569`).

---

### 1. Omitted First Subinterval ($i = 0$) in Flexible-Mesh Bounds (Eq. (12))

* **Compiled source location (`arXiv:2205.08613v1`)**: Section III-A,
  `QuasiFlexibleMesh/quasiFlexibleMesh.tex`, lines 16–25,
  Equations (12a)–(12b).
* **Statement in source**: Given $N$ mesh subintervals $[t_i, t_{i+1}]$ ($i \in \{0, \dots, N - 1\}$,
  Eq. (3) ) with fixed endpoints $t_0 < t_N = t_f$ and flexibility parameter
  $\phi \in [0, 1)$, Equations (12a)–(12b) state
  $$t_{i+1} - t_i \le (1 + \phi) \cdot \frac{t_f - t_0}{N}, \qquad
    t_{i+1} - t_i \ge (1 - \phi) \cdot \frac{t_f - t_0}{N}, \qquad
    \forall i \in \{1, \dots, N - 1\},$$
  followed by the conclusion (line 25): *"It follows that if $\phi \in (0, 1)$ then
  $t_0 < t_1 < \dots < t_{N-1} < t_N$ and hence no overlaps are possible."*
* **Mathematical analysis**: Indexing Equations (12a)–(12b) over $i \in \{1, \dots, N - 1\}$ (the
  indices of the $N - 1$ interior decision nodes) omits the first subinterval $[t_0, t_1]$ ($i = 0$).
  While $t_1 < t_2 < \dots < t_N$ holds for all $\phi \in [0, 1)$, the first step $t_1 - t_0$ is
  bounded below only via telescoping from $t_N = t_f$:
  $$t_1 - t_0 = (t_f - t_0) - \sum_{i=1}^{N-1} (t_{i+1} - t_i)
    \ge \frac{t_f - t_0}{N}\bigl(1 - (N - 1)\phi\bigr).$$
  Whenever $(N - 1)\phi \ge 1$—for instance at the paper's Figure 4 parameters $\phi = 0.5$ and
  $N = 4 \in [2, 24]$ (`Results/performance2.tex`, line 8)—setting
  $t = (0, -\tfrac{1}{2}, 1, \tfrac{5}{2}, 4)$ on $[t_0, t_f] = [0, 4]$ satisfies Equations
  (12a)–(12b) for every $i \in \{1, 2, 3\}$ (`t_{i+1} - t_i = 3/2 = (1 + 0.5) * (4 / 4)`), yet
  $t_1 = -1/2 < 0 = t_0$.
* **Counterexample and sharp characterizations (`Papers/arxiv_2205_08613/MeshGeometry.lean`)**:
  * `Papers.arxiv_2205_08613.IsLiteralFlexibleMesh`: literal constraint over $1 \le i < N$.
  * `Papers.arxiv_2205_08613.erratum1_literal_flexible_mesh_counterexample`: machine-checked
    witness at $t_0 = 0$, $t_f = 4$, $N = 4$, $\phi = 1 / 2 \in (0, 1)$ satisfying
    `IsLiteralFlexibleMesh` with $t_1 < t_0$ and `¬ StrictMono t`.
  * `Papers.arxiv_2205_08613.not_forall_strictMono_of_isLiteralFlexibleMesh`: explicit negation
    of the universal strict-monotonicity implication for `IsLiteralFlexibleMesh` under all
    standing hypotheses ($0 < N$, $t_0 < t_f$, $\phi \in (0, 1)$).
  * `Papers.arxiv_2205_08613.forall_isLiteralFlexibleMesh_strictMono_iff`: proves that for
    $0 < N$, $t_0 < t_f$, and $\phi \in [0, 1)$, every `IsLiteralFlexibleMesh` is strictly
    increasing if and only if $(N - 1)\phi < 1$.
  * `Papers.arxiv_2205_08613.IsFlexibleMesh` and
    `Papers.arxiv_2205_08613.strictMono_of_isFlexibleMesh`: imposing Equations (12a)–(12b) across
    all $N$ subintervals $i \in \{0, \dots, N - 1\}$ ensures $t_0 < t_1 < \dots < t_N$
    unconditionally for all $0 < N$, $t_0 < t_f$, and $\phi < 1$. Notably, at $\phi = 0$ both
    `IsFlexibleMesh` and `IsLiteralFlexibleMesh` collapse to the exact uniform mesh
    (`Papers.arxiv_2205_08613.isFlexibleMesh_zero_iff_eq_uniformMesh`,
    `Papers.arxiv_2205_08613.isLiteralFlexibleMesh_zero_iff_eq_uniformMesh`).

---

### 2. Parity of $N$ for Uniform-Mesh Node Coincidence at $t = t_f / 2$

* **Compiled source location (`arXiv:2205.08613v1`)**: Section IV-A,
  `Results/solution1.tex`, lines 8 and 13 (referencing Equation (7)
   in `Problem/numsol.tex`, line 98).
* **Statement in source**: Discussing the $N = 15$-interval comparison in Figure 2 (line 8:
  *"using fixed and flexible meshes with 15 intervals"*), line 13 notes: *"with the (accidental)
  exception of control torque 1 ($u_1$) where the uniform distribution (7) has a time node
  coinciding with the discontinuity at $t = t_f / 2$."*
* **Mathematical analysis**: For $t_0 = 0 < t_f$ and $N > 0$, the uniform time-mesh nodes of
  Equation (7) are $t_i = i \cdot t_f / N$ ($i \in \{0, \dots, N\}$). A mesh node coincides with
  $t_f / 2$ if and only if $2 i = N$, i.e., $N$ is even ($i = N / 2$). When $N = 15$ is odd, no
  mesh node $t_i$ equals $t_f / 2$; instead, $t_f / 2 = \frac{15}{2} \cdot \frac{t_f}{15}$ is the
  midpoint of the interior of the eighth subinterval $(t_7, t_8)$ (coinciding with the central
  internal support point $\tau_7^2$ of a symmetric degree-$4$ polynomial on $[t_7, t_8]$, rather
  than an inter-element mesh boundary node $t_i$).
* **Counterexample and sharp characterizations (`Papers/arxiv_2205_08613/MeshGeometry.lean`,
  `Papers/arxiv_2205_08613/SatelliteKinematics.lean`)**:
  * `Papers.arxiv_2205_08613.exists_uniformMesh_eq_half_iff_even`: for $0 < N$ and $0 < t_f$,
    $(\exists i,\, \mathrm{uniformMesh}\,0\,t_f\,N\,i = t_f / 2) \iff \mathrm{Even}\,N$.
  * `Papers.arxiv_2205_08613.uniformMesh_fifteen_ne_half`,
    `Papers.arxiv_2205_08613.not_exists_uniformMesh_fifteen_eq_half`,
    `Papers.arxiv_2205_08613.uniformMesh_fifteen_satellite_ne_half`, and
    `Papers.arxiv_2205_08613.not_exists_uniformMesh_satellite_eq_half`: for $N = 15$ and any
    $t_f > 0$ (in particular $t_f = 28.630408\,\mathrm{s}$), every uniform-mesh node $t_i$
    ($0 \le i \le 15$) is distinct from $t_f / 2$, while
    `Papers.arxiv_2205_08613.uniformMesh_fifteen_midpoint_interval_seven` and
    `Papers.arxiv_2205_08613.uniformMesh_fifteen_half_mem_Ioo` establish
    $(t_7 + t_8) / 2 = t_f / 2 \in (t_7, t_8)$.
  * `Papers.arxiv_2205_08613.uniformMesh_satellite_midpoint_panel_error_pos` and
    `Papers.arxiv_2205_08613.isFlexibleMesh_satellite_midpointAlignedMesh`: on $[t_7, t_8]$, any
    single continuous polynomial has strictly positive $L^2$ error against a jump at $t_f / 2$,
    whereas a $15$-interval flexible mesh with $\phi = 0.5$ places $t_7 = t_f / 2$ exactly.

## Source & Attribution

* **Title**: *Fast and accurate method for computing non-smooth solutions to constrained control
  problems*
* **Authors**: Lucian Nita, Eduardo M. G. Vila, Marta A. Zagorowska, Eric C. Kerrigan, Yuanbo Nie,
  Ian McInerney, and Paola Falugi
* **Source**: https://arxiv.org/abs/2205.08613 (`arXiv:2205.08613v1`, submitted 2022-05-17);
  published in *Proc. 20th European Control Conference (ECC 2022)*, DOI:
  https://doi.org/10.23919/ECC55457.2022.9838569 (`10.23919/ECC55457.2022.9838569`)
* **Copyright**: Copyright © 2022 Lucian Nita, Eduardo M. G. Vila, Marta A. Zagorowska,
  Eric C. Kerrigan, Yuanbo Nie, Ian McInerney, and Paola Falugi, retained under the source license.
* **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
* **Disclaimer of Warranties**: Pursuant to Section 5 of CC BY 4.0, the source work is provided
  "as-is" and without warranties of any kind.
* **Modifications & Non-Endorsement**: These Lean 4 modules (`Papers/arxiv_2205_08613.lean` and
  `Papers/arxiv_2205_08613/*.lean`) and companion markdown files (`README.md`) are an
  AI-generated mathematical formalization adapted from the source preprint `arXiv:2205.08613v1`.
  No endorsement by the original authors or their institutions is implied.

## Scope & Foundations

All formalized declarations are proved in **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero custom axioms, megatheorems, or open-conjecture
hypotheses:

* **Formalized mathematical content (Sections II–III and analytical aspects of Section IV)**:
  * **Section II-A (Differential Equations and Control Problems, Eq. (1))**: continuous and
    piecewise-differentiable dynamic feasibility on $[t_0, t_f]$ over canonical Euclidean state
    spaces `EuclideanSpace ℝ (Fin Nx)` and control spaces `Fin Nu → ℝ`, together with smooth
    (`C^∞`) problem instances exhibiting non-unique smooth solutions, discontinuous controls, and
    non-differentiable corner states.
  * **Section II-B (Discretisation and Numerical Solution, Eqs. (2)–(7))**: normalized integrated
    squared residual $\epsilon_R$, almost-everywhere and continuous zero-residual equivalences,
    trial-subspace zero-residual characterization, subinterval covers, local and global piecewise
    Lagrange polynomial reconstructions, nodal interpolation, inter-element continuity via shared
    boundary supports ($s_i^a = s_{i+1}^0$), mixed-degree ($a \ne b$) support re-interpolation, and
    uniform time meshes.
  * **Section II-C (Integrated Residual Methods, Eqs. (8)–(11))**: support-point path-inequality
    relaxation, panelwise residual decomposition, discrete quadrature objective and quadrature error
    $\epsilon_Q$, shifted/normalized $(M + 1)$-point Gauss–Legendre panel weights and exactness on
    panelwise degree-$\le (2M + 1)$ polynomial squared residuals, and post-solve quadrature
    tolerance sandwich bounds.
  * **Section III (Flexible Mesh & Error/Performance Analysis, Eqs. (12)–(13))**: uniform and $L^2$
    approximation barriers for continuous/polynomial functions across interior jump discontinuities,
    flexible-mesh interval-length bounds, strict node ordering and non-overlap, collapse at
    $\phi = 0$ to the uniform mesh, feasible-set embedding of the fixed uniform-mesh NLP (11) into
    the flexible-mesh NLP (13), global-infimum monotonicity
    $J_{\mathrm{flex}}^\star \le J_{\mathrm{fixed}}^\star$, quadrature-perturbed residual bounds,
    and an explicit smooth bang-bang control problem demonstrating strict optimal-value separation
    ($0 = J_{\mathrm{flex}}^\star < J_{\mathrm{fixed}}^\star$).
  * **Section IV-A (Spacecraft Reorientation Kinematics & Switch Alignment)**: ordered principal
    moments of inertia ($0 < I_{zz} < I_{yy} < I_{xx}$) and gyroscopic coupling signs, unit
    quaternions $\|q\|_2 = 1$ and the $150^\circ$ boundary rotation, $\ell^\infty$ torque
    saturation $\|u\|_\infty \le 50$, skew-symmetric kinematic ODE norm preservation versus
    interior unit-norm drift of polynomial interpolants and direct DAE norm-residual enforcement,
    and $15$-interval uniform versus flexible ($\phi = 0.5$) mesh alignment at $t = t_f / 2$ for
    $t_f = 28.630408\,\mathrm{s}$.
* **Empirical computational material outside formal scope (Sections IV-B, IV-C, V)**: Julia v1.6 /
  Ipopt nonlinear-programming solver runs, cold-start iteration behavior, wall-clock execution time
  measurements averaged over repeated solves, and empirical log-log linear regression convergence
  slopes (`0.70` and `5.55` in Figures 2–4) are numerical benchmarks not modeled as formal theorems.

## Module Map

| Module | Paper Sections & Equations | Key Formalized Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2205_08613/LagrangeDiscretization.lean` | Sections II-A, II-B, III-A (Eqs. (1)–(6)) | Dynamic feasibility (`IsFeasibleTrajectory`, `IsPiecewiseFeasibleTrajectory`), smooth non-uniqueness/non-smoothness witnesses, `integratedResidual`, interior-jump approximation barriers, `localLagrangePoly`, `piecewiseLagrange`, and shared boundary-node continuity |
| `Papers/arxiv_2205_08613/MeshGeometry.lean` | Sections II-B, III-A, III-B, IV-A (Eqs. (3), (7), (12)) | `meshSubinterval`, `uniformMesh`, midpoint parity (`exists_uniformMesh_eq_half_iff_even`), `IsFlexibleMesh` vs. `IsLiteralFlexibleMesh`, strict ordering criteria, $\phi = 0$ uniform-mesh equivalence, and `affinePanelMap` |
| `Papers/arxiv_2205_08613/IntegratedResidualMethod.lean` | Sections II-C, III-A, III-B (Eqs. (8)–(11), (13)) | Panelwise integral decomposition, `IsSemiInfiniteIRMFeasible`, `discreteResidualObj`, `quadratureError`, shifted Gauss–Legendre exactness, `IsFixedMeshNLPFeasible`, `IsFlexibleMeshNLPFeasible`, `flexibleMeshOptimalObj_le_fixedMeshOptimalObj`, and quadrature-error perturbation bounds |
| `Papers/arxiv_2205_08613/DiscontinuitySeparation.lean` | Sections III-B, IV-A (Eqs. (11), (13)) | Joint feasibility (`isFixedMeshNLPFeasible_interior_supports_witness`) and strict discontinuity-capture separation (`strict_flexibleMesh_discontinuity_capture_separation`: $0 = J_{\mathrm{flex}}^\star < J_{\mathrm{fixed}}^\star$) on a smooth bang-bang control problem |
| `Papers/arxiv_2205_08613/SatelliteKinematics.lean` | Sections II-B, IV-A (`solution1.tex`, `numsol.tex`) | Mixed-degree support re-interpolation, `IsOrderedInertia`, `IsUnitQuaternion`, $150^\circ$ `axisAngleQuaternion`, `IsTorqueSaturated`, `quaternionOmega` ODE norm conservation vs. polynomial drift & DAE enforcement (`satellite_ode_and_dae_unitQuaternion_witness`), and $15$-panel flexible-mesh midpoint alignment |
| `Papers/arxiv_2205_08613.lean` | Umbrella export | Re-exports all five modules under `namespace Papers.arxiv_2205_08613` |

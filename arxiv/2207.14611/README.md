# On the Cosmological Constant as a Quantum Operator (`arXiv:2207.14611v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **P. Fernandez de Cordoba, R. Gallego Torrome, S. Gavasso, and J. M. Isidro**, *On the cosmological constant as a quantum operator*, `arXiv:2207.14611v1` (`gr-qc`, `math-ph`, `math.MP`).

## Formalization Notes

Authors: P. Fernandez de Cordoba, R. Gallego Torrome, S. Gavasso, and J. M. Isidro (`arXiv:2207.14611v1`).

## Source & Attribution

- **Title**: *On the cosmological constant as a quantum operator*
- **Author(s)**: P. Fernandez de Cordoba, R. Gallego Torrome, S. Gavasso, J. M. Isidro
- **Copyright**: Copyright © 2022 P. Fernandez de Cordoba, R. Gallego Torrome, S. Gavasso, J. M. Isidro (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.14611 (`arXiv:2207.14611v1`); arXiv gr-qc (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint (`arXiv:2207.14611v1`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical construction, equation, derivation, asymptotic limit, and structural claim in `main.tex` (`arXiv:2207.14611v1`, compiled lines 1–296) is formalized and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external `megatheorem` axioms and zero unproved conjecture hypotheses.

## Mathematical Carriers & Conventions

- **Fluid mechanics & Madelung transform (Section 2)**: The spatial domain is represented on `IncompressibleNavierStokes.Vec3` (`EuclideanSpace ℝ (Fin 3)`), using `TauCeti.PDE.pointwiseDiv`, `TauCeti.PDE.directionalConvection`, `IncompressibleNavierStokes.vecCurl`, `∇` (`gradient`), and `Δ` (`laplacian`). In `euler_of_quantumHamiltonJacobi`, the Madelung pressure term $\nabla Q / M$ is modeled via `IsPressureForceEulerSolutionOn` (matching the specific pressure acceleration $\nabla p / \rho$ in Table (3) without assuming integrability of $(\rho / M)\nabla Q$), together with `eulerFluid_of_quantumHamiltonJacobi_barotropic` for the scalar-pressure barotropic case $\nabla p / \rho = \nabla Q / M$.
- **Lorentzian FLRW spacetimes & spatial geometries (Section 3)**: `flrwLorentzMetric` constructs the warped Lorentzian metric $a(t)^2 g_M \oplus (-\mathrm{d}t^2)$ on `ContMDiffNondegenerateMetric` with `TauCeti.Manifold.IsLorentzianMetric 3` (using the $(-,+,+,+)$ signature convention matching `IsLorentzianMetric`, opposite in overall sign to the $(+,-,-,-)$ line element $\mathrm{d}s^2 = \mathrm{d}t^2 - a(t)^2 g_M$ in Eqs. (7), (11), (15)). The three spatial FLRW geometries are realized as genuine smooth Riemannian manifolds `WithMetric (warpedIntervalSphereMetric ...)` (`flatShellMetric`, `sphericalShellMetric`, `hyperbolicShellMetric`) with verified O'Neill Ricci tensors (`0`, `2 / R₀²`, `-2 / R₀²`) and intrinsic `TauCeti.Manifold.laplaceBeltrami` operators, alongside full $\mathbb{R}^3 \setminus \{0\}$ (`EuclideanSpace ℝ (Fin 3)`) and `TauCeti.sphereRoundMetricOfRadius` ($S^3(R_0)$).
- **Flat radial classification & spectral remark**: On `(0, ∞)`, `flat_poisson_radial_classification` characterizes all $C^2$ radial solutions of $\Delta U = C_0 / r^2$ as $C_0 \ln r + r_2 / r + c$ for all $C_0 \in \mathbb{R}$, and in the paper's scaled-logarithm form $C_0 \ln(r / r_1) + r_2 / r$ whenever $C_0 \neq 0$ (absorbing additive constants into $r_1 = \exp(-c / C_0) > 0$). For the Abstract's eigenvalue remark (`flatLambda_attain_pos`, `flatLambda_mul_eq_smul_ae_forces_zero`), $\Lambda_0(r) = C_0 / r^2$ attains every $\Lambda_0 > 0$ pointwise at $r = \sqrt{C_0 / \Lambda_0}$ while the multiplication operator $(C_0 / \Vert x\Vert^2)\psi$ on $L^2(\mathbb{R}^3)$ has empty point spectrum.

## Module Map

All paper declarations live strictly inside `namespace Papers.arxiv_2207_14611`, re-exported by `Papers/arxiv_2207_14611.lean`:

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2207_14611/Defs.lean` | Core definitions and `@[simp]`/`_def` APIs for `flrwScaleFactor`, Madelung polar variables (`madelungWavefunction`, `madelungDensity`, `madelungVelocity`, `quantumPotential`), continuity/Euler/Schrödinger/QHJ/Poisson predicates, and radial sources and potentials (`flatLambda`, `flatPotential`, `sphericalLambda`, `sphericalPotential`, `hyperbolicLambda`, `hyperbolicPotential`). |
| `Papers/arxiv_2207_14611/MadelungAndPoisson.lean` | Born-rule density identity, spatial Laplacian of `madelungWavefunction`, equivalence `schrodinger_iff_madelung_system`, Euler derivations (`euler_of_quantumHamiltonJacobi`, `eulerFluid_of_quantumHamiltonJacobi_barotropic`, `madelung_correspondence`), irrotationality and Poisson derivation (`force_curl_zero_and_poisson`), and wavepacket/quadratic witnesses. |
| `Papers/arxiv_2207_14611/FLRWSpacetime.lean` | 4D warped Lorentzian FLRW metric (`flrwLorentzMetric`, `flrwTimeOrientation`, `isLorentzianMetric_flrwLorentzMetric`, `flrwLorentzMetric_present_slice`), 3D spatial shells (`flatShellMetric`, `sphericalShellMetric`, `hyperbolicShellMetric`), O'Neill Ricci curvature proofs, radial Laplace--Beltrami formulas, and coordinate pullbacks $r = R_0\sin\chi$ and $r = R_0\sinh\chi$. |
| `Papers/arxiv_2207_14611/FlatAsymptotics.lean` | Small-angle asymptotic bounds for `cot`, `coth`, `ln sin`, and `ln sinh`, algebraic first-order Taylor reductions (`spherical_firstOrder_taylor_reduction`, `hyperbolic_firstOrder_taylor_reduction`), and pointwise/uniform $R_0 \to \infty$ limits (`tendsto_sphericalPotential_atTop`, `tendsto_hyperbolicPotential_atTop`) with explicit $O(R_0^{-2})$ bounds. |
| `Papers/arxiv_2207_14611/RadialPoissonSolutions.lean` | Forward ODE, Euclidean `Δ`, and shell `laplaceBeltrami` solutions plus complete $C^2$ radial classifications across flat, spherical, and hyperbolic spaces, zero-$\Lambda$ Newtonian harmonicity and correction-vanishing equivalences, `flrw_radial_poisson_unification`, spectral attainment/non-eigenvalue theorems, and concrete witnesses. |

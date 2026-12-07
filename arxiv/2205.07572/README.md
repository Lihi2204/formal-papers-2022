# The Cartesian Grid Active Flux Method with Adaptive Mesh Refinement

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, constructions, remarks, theorems,
corollaries, and analytical test configurations in Donna Calhoun, Erik Chudzik, and Christiane
Helzel, *"The Cartesian Grid Active Flux Method with Adaptive Mesh Refinement"*
(`arXiv:2205.07572v2`).

## Formalization Notes

- **Title**: *The Cartesian Grid Active Flux Method with Adaptive Mesh Refinement*
- **Authors**: Donna Calhoun, Erik Chudzik, and Christiane Helzel
- **Source**: `arXiv:2205.07572v2` (https://arxiv.org/abs/2205.07572; DOI: https://doi.org/10.1007/s10915-023-02106-8; Journal of Scientific Computing, 2023)

- **Theorem 4.2 (Section 4.3, proof display equation)**: In the intermediate expansion of the time-level-$t_n$ terms in the proof of Theorem 4.2, the final term of the second parenthesized group prints $\Psi(x_{i-\frac{1}{2}}, y_{j+\frac{1}{2}}, t_n)$ where the expansion of $-b(x_i, y_{j-\frac{1}{2}}, t_n)$ yields $\Psi(x_{i-\frac{1}{2}}, y_{j-\frac{1}{2}}, t_n)$. The theorem statement and cancellation identity are unaffected and are formalized directly in `Papers/arxiv_2205_07572/AdvectiveTransport.lean` (`fdVel_discrete_div_free`, `swirlTimeLevelCancel`, `swirl_preserves_constant_states`).

## Source & Attribution

- **Title**: *The Cartesian Grid Active Flux Method with Adaptive Mesh Refinement*
- **Author(s)**: Donna Calhoun, Erik Chudzik, Christiane Helzel
- **Copyright**: Copyright © 2023 Donna Calhoun, Erik Chudzik, Christiane Helzel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.07572 (`arXiv:2205.07572v2`); DOI: https://doi.org/10.1007/s10915-023-02106-8; Journal of Scientific Computing, 2023
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` constitute an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live in `namespace Papers.arxiv_2205_07572` and are proved **under standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no
unproved conjecture hypotheses.

The formalization covers Sections 2, 3, and 4 of `arXiv:2205.07572v2`, including every numbered
equation, geometric mesh construction, Remark 4.1, Theorem 4.2, Corollary 4.3 (and the accompanying
multirate subcycling non-preservation property for time-dependent swirl flows), and the analytical
initial data and exact PDE solutions of the Section 4 test suite. Empirical ForestClaw simulation
plots, mesh snapshots, and floating-point convergence rate tables report numerical experiments
rather than mathematical theorems.

See `## Formalization Notes` for notes on minor typographical details in the source preprint.

## Module Map

| Module | Paper Section | Key Contents & Main Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2205_07572/CartesianGrid.lean` | §2 | 2D Cartesian cells, `fvUpdate2D` (Eq. (1)), discrete rectangular/periodic conservation (`sum_Icc_prod_fvUpdate2D`, `sum_Icc_prod_fvUpdate2D_periodic`), 9-point space-time `simpsonFlux2D` (Eq. (2)), bicubic exactness (`mul_simpsonFlux2D_bicubic_poly`), 9-DOF / 4-DOF-per-cell biquadratic reconstruction (`CellDofs`, `reconstructBiquadratic`, Eq. (3), Fig. 1), and global $C^0$ continuity (`continuous_globalReconstruct`) |
| `Papers/arxiv_2205_07572/ScalarEquations.lean` | §2.1–§2.2 | 2D linear advection (`IsAdvectionSol2D`, `advectionPointHalf`, `advectionPointNext`, `upwind_mem_neighbor_cells_of_cfl`, Eqs. (4)–(6)) and 2D inviscid Burgers (`IsBurgersConsSol2D`, `isBurgersConsSol2D_iff_isBurgersAdvSol2D`, `burgersIter`, Banach contraction `contractingWith_burgersCharStep`, `existsUnique_burgersChar_fixedPt`, third-order accuracy `burgersIter_order_of_first_order_init`, Eqs. (7)–(10)) |
| `Papers/arxiv_2205_07572/SphericalMean.lean` | §2.3 | 2D differential operators (`laplacian2D`, `div2D`, `vorticity2D`), normalized disk average `sphericalMean2D` (Eq. (14)), polar-coordinate representation `sphericalMean2D_eq_sphericalMean2DAng`, and the 2D Darboux PDE `darboux_sphericalMean2DAng` |
| `Papers/arxiv_2205_07572/Acoustics.lean` | §2.3 | 2D linear acoustics PDE system `IsAcousticSol2D` (Eq. (11)), vorticity stationarity and wave equations, Eymann–Roe exact spherical-mean solution `isAcousticSol2D_eymannRoe` (Eq. (13)), and acoustic CFL disk-in-neighbor-stencil inclusion (`disc_subset_two_cells_of_acousticCfl`, `disc_subset_four_cells_of_acousticCfl`, Eq. (15)) |
| `Papers/arxiv_2205_07572/QuadtreeMesh.lean` | §3 | ForestClaw 2:1 quadtree mesh (`Quadrant`, `IsQuadtreePartition`, `IsWellBalanced`, Fig. 2) and spatial biquadratic grid-transfer operators (`fineToCoarseCell`, `coarseToFineCell`, mass conservation `coarseToFineCell_conservation`, exact $Q_2$ round-trip `fineToCoarseCell_coarseToFineCell`, interface continuity `isCompatibleCellDofs_refineGrid`, Figs. 3–4) |
| `Papers/arxiv_2205_07572/QuadtreeAMR.lean` | §3 | Recursive multirate subcycling (`subcycleTrace`, `count_subcycleTrace`, Fig. 6), 2-ghost-layer upwind reachability (`upwind_mem_twoGhostLayer_of_cfl`, Fig. 5), and Berger–Colella conservative flux synchronization (`conservativeFixFlux`, `conservativeFixFluxSubcycled`, `amr_conservative_fix_total_mass`, `amr_conservative_fix_subcycled_total_mass`) |
| `Papers/arxiv_2205_07572/AdvectiveTransport.lean` | §4.2–§4.3 | Variable-coefficient and space-time incompressible advection, solid-body rotation and **Remark 4.1** (`solidBodyActiveFlux_preserves_constant_states`), staggered stream-function velocities (`fdVelX`, `fdVelY`, `fdVel_discrete_div_free`), RK4 characteristic tracing (`rk4Back2D`), **Theorem 4.2** (`swirl_stream_preserves_constant_states`), and counterexample for naive face-nodal Simpson velocity quadrature (`not_naiveSimpson_preserves_constant_states`) |
| `Papers/arxiv_2205_07572/SwirlAMRCoarsening.lean` | §4.3 | 2:1 coarsening exactness of staggered velocities and Simpson swirl fluxes (`conservativeFixFlux_fdVelX/Y`, `swirlFaceFluxF/G`, `conservativeFixFlux_swirlFaceFluxF/G`, Fig. 9), quadrant geometry, and single-quadrant native swirl constant-state preservation (`qSwirlFluxL/R/B/T`, `swirl_quadrant_preserves_constant_states`, `swirl_amr_local_preserves_constant_states`) |
| `Papers/arxiv_2205_07572/SwirlAMR.lean` | §4.3 | **Corollary 4.3**: composite well-balanced AMR constant-state preservation without subcycling at both quadrant (`amrSwirlFluxL/R/B/T`, `swirlAMR_quadrant_preserves_constant_states`) and `N × N` patch (`patchAMRSwirlFluxL/R/B/T`, `patchAMROuterBoundaryFlux`, `patchAMRSwirlFlux_total_mass`, `swirlAMR_preserves_constant_states`) levels, and exact fourth-difference discrepancy proving multirate subcycling breaks constant-state preservation for time-dependent `swirlStream` (`swirlSubcycled_constant_state_discrepancy`, `not_swirlSubcycled_preserves_constant_states`) |
| `Papers/arxiv_2205_07572/TestProblems.lean` | §4.1, §4.3–§4.6 | Analytical test initial data and exact solutions: advection ring (`advectionStepH`, `advectionTestSol_pde_away`, Eq. (16)), smooth swirl (`swirlSmoothInit`, Eq. (29)), Burgers sine product (`burgersTestInit`, Eq. (30)), Lukáčová et al. exact standing acoustic wave (`isAcousticSol2D_lukacova`), high-frequency acoustic wave (`highFreqAcousticInit`, Eq. (32)), and stationary acoustic vortex equilibrium (`vortex_local_stationary_acoustic_equilibrium`) |

# Mass-Conservative Eulerian–Lagrangian RKDG Method for Wave Equations (`arXiv:2207.13736v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Xue Hong and Jing-Mei Qiu, *"A mass conservative Eulerian-Lagrangian Runge-Kutta discontinuous Galerkin method for wave equations with large time stepping"* (`arXiv:2207.13736v1`).

All definitions, intermediate lemmas, propositions, theorems, and counterexamples reside strictly inside `namespace Papers.arxiv_2207_13736` and are proven under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Formalization Notes

All entries below concern compiled text of Xue Hong and Jing-Mei Qiu (`arXiv:2207.13736v1`) strictly within the `\input` graph of `main.tex` prior to `\end{document}`. Each entry cites the exact compiled location, explains the discrepancy under the paper's standing assumptions, and points to a compiling Lean counterexample and adjusted formulation in [`Errata1D.lean`](Papers/arxiv_2207_13736/Errata1D.lean).

---

### 1. Missing $t^n$ stage RHS term in the SSPRK2 update formula

- **Compiled source location (`arXiv:2207.13736v1`)**: `algorithm_Q.tex`, lines 1233–1234, `\eqref{eq: sspRK2_system}` (item (b2)).
- **Note**: Using the SSPRK2 Butcher tableau (`\ref{Table:SSPRK2ButcherTable}`, with $c = (0, 1)$, $a_{21} = 1$, $b_1 = b_2 = 1/2$), the final stage update combines $U_h^n$ with $0.5 \Delta t$ times **both** the $t^n$ RHS operators $L_{11}(U_h^{(1)}(t^n), t^n, \tilde{I}_j^{(1)}(t^n)) + L_{12}(U_h^{(2)}(t^n), t^n, \tilde{I}_j^{(2)}(t^n))$ and the $t^{(1)} = t^{n+1}$ RHS operators $L_{11}(U_h(t^{(1)}), t^{(1)}, I_j) + L_{12}(U_h(t^{(1)}), t^{(1)}, I_j)$. The displayed equation `\eqref{eq: sspRK2_system}` includes the upstream $t^n$ projection integrals and the $0.5 \Delta t$ RHS terms at $t^{(1)}$, but omits the $0.5 \Delta t$ RHS terms at $t^n$. Without those terms, the scheme fails even first-order ODE consistency whenever the source term $F$ or flux divergence is nonzero.
- **Lean counterexample**: `Papers.arxiv_2207_13736.erratum_literalSSPRK2_ode_inconsistent` in [`Errata1D.lean`](Papers/arxiv_2207_13736/Errata1D.lean) constructs the literal scheme `literalSSPRK2WaveStep` on the unit periodic cell $[0, 1]$ with $a \equiv 1$, zero initial data $U^n = 0$, and constant unit source $F = (1, 0)^T$ (exact solution $u^1(x, \Delta t) = \Delta t$), showing that total mass equals $\Delta t / 2 \neq \Delta t$ for all $\Delta t > 0$.
- **Formalization**: `Papers.arxiv_2207_13736.ssprk2WaveStep` (in [`ELDGScheme1D.lean`](Papers/arxiv_2207_13736/ELDGScheme1D.lean)) includes both stage RHS evaluations weighted by $0.5 \Delta t$, and `Papers.arxiv_2207_13736.repaired_ssprk2_ode_consistent` verifies that it produces the exact increment $\Delta t$.

---

### 2. Missing Jacobian scaling in the moving-basis moment identity

- **Compiled source location (`arXiv:2207.13736v1`)**: `appendix.tex`, lines 30–35 (`\eqref{representation of basis}` and the displayed moment vector equality on line 35).
- **Note**: In the Appendix, $\{\Psi_{j,m}\}_{m=0}^k$ is taken to be an $L^2$-orthonormal basis on the background cell $I_j$, and $\psi_{j,m}^{(1)}(x, t) = \Psi_{j,m}(\xi(x, t))$ is its linear pullback onto the dynamic interval $\tilde{I}_j^{(1)}(t)$. When expanding $u_h^{1,(1)}(x, t) = \sum_{l=0}^k \hat{u}_j^{1,(1);(l)}(t)\,\psi_{j,l}^{(1)}(x, t)$ on $\tilde{I}_j^{(1)}(t)$, changing variables $dx = (|\tilde{I}_j^{(1)}(t)| / |I_j|)\,d\xi$ introduces the Jacobian ratio $|\tilde{I}_j^{(1)}(t)| / |I_j|$, so
  $$\int_{\tilde{I}_j^{(1)}(t)} u_h^{1,(1)}(x, t)\,\psi_{j,m}^{(1)}(x, t)\,dx = \frac{|\tilde{I}_j^{(1)}(t)|}{|I_j|}\,\hat{u}_j^{1,(1);(m)}(t)$$
  rather than $\hat{u}_j^{1,(1);(m)}(t)$ without scaling whenever $\nu_{j-1/2}^{(1)} \neq \nu_{j+1/2}^{(1)}$ and $t \neq t^{n+1}$.
- **Lean counterexample**: `Papers.arxiv_2207_13736.erratum_appendix_basis_unscaled_false` in [`Errata1D.lean`](Papers/arxiv_2207_13736/Errata1D.lean) instantiates the orthonormal $k = 0$ basis $\Psi_0 \equiv 1$ on $I_j = [0, 1]$ with $\nu_L = 0$, $\nu_R = 1$, $t^{n+1} = 1$, and $t = 1/2$, showing that the unscaled moment integral equals $1/2 \neq 1 = c_0$.
- **Formalization**: `Papers.arxiv_2207_13736.moving_basis_moment_scaled` establishes the exact identity with the factor $|\tilde{I}_j^{(1)}(t)| / |I_j|$ for arbitrary polynomial degree $k$ and orthonormal basis $\{\Psi_{j,m}\}$.

---

### 3. Homogeneous-source and global-vs.-local scope in the Mass Conservation Theorem

- **Compiled source location (`arXiv:2207.13736v1`)**: `algorithm_Q.tex`, lines 1437–1445 (Theorem "Mass conservation").
- **Note**: Two hypotheses/qualifications in the compiled theorem statement require refinement:
  1. **Omitted $F = 0$ hypothesis**: The theorem statement omits the homogeneous-source assumption $F = 0$, although the proof immediately sets $F = 0$ on line 1448. With nonzero source $F$, global mass changes by $\int_0^{\Delta t} \int_\Omega F_1\,dx\,dt$.
  2. **Global periodic conservation vs. background-cell locality**: The statement describes the scheme as *"locally mass conservative"* and writes $\sum \int_{I_j} U_h(x, t^{n+1})\,dx = \sum \int_{I_j} U_h(x, t^n)\,dx$. Even with $F = 0$ and periodic boundary conditions, individual background cell masses $\int_{I_j} u_h^{1,n+1}\,dx$ are generally not invariant; moreover, under large time stepping ($\mathrm{CFL} > 1$), a perturbation supported solely inside a non-adjacent background cell changes the updated integral on $I_0$, precluding a nearest-neighbor local flux form on fixed background cells.
- **Lean counterexamples**:
  - `Papers.arxiv_2207_13736.erratum_thm_mass_conservation_requires_F_zero` in [`Errata1D.lean`](Papers/arxiv_2207_13736/Errata1D.lean): on the unit periodic cell with $a \equiv 1$, $U^n = 0$, and $F = (1, 0)^T$, global mass changes from $0$ to $1 \neq 0$.
  - `Papers.arxiv_2207_13736.erratum_local_cell_mass_ne` in [`Errata1D.lean`](Papers/arxiv_2207_13736/Errata1D.lean): on the periodic Example 4 system ($a(x) = 2 + \sin x$, $N = 4$, $k = 0$, $F = 0$) with Eulerian mesh $\nu = 0$, Lax–Friedrichs dissipation $\alpha_{12}(x_{j+1/2}) = a(x_{j+1/2})$, $\Delta t = \pi / 4$, and constant data $U^n = (0, 1)$, cell $I_0 = [0, \pi / 2]$ acquires first-component mass $5\pi / 4 \neq 0$.
  - `Papers.arxiv_2207_13736.erratum_nonlocal_stencil_mass` in [`Errata1D.lean`](Papers/arxiv_2207_13736/Errata1D.lean): on $N = 4$ periodic cells of $[0, 4]$ ($\Delta x = 1$) with $a \equiv 4$, $\nu = (4, -4)$, $\alpha_{12} = 0$, $\Delta t = 1/2$ ($\mathrm{CFL} = a \Delta t / \Delta x = 2$), and $F = 0$, modifying $U^n$ solely inside the non-adjacent cell $I_2$ shifts $\int_{I_0} u_h^{1,n+1}\,dx$ from $0$ to $1$.
- **Formalization**: Global periodic conservation for $F = 0$ is proved in [`MassConservation1D.lean`](Papers/arxiv_2207_13736/MassConservation1D.lean) for Forward Euler (`forwardEulerWaveStep_mass_conserving`, `forwardEulerWaveStep_waveEig_mass_conserving`), repaired SSPRK2 (`ssprk2WaveStep_mass_conserving`), and RK2 midpoint (`rk2MidpointWaveStep_mass_conserving`), and generalized to arbitrary continuous sources $F$ in `forwardEulerWaveStep_mass_balance`.

---

### 4. Initial-condition mismatch in Example 4 table and figure captions

- **Compiled source location (`arXiv:2207.13736v1`)**: `numerical.tex`, line 496 vs. lines 527, 580, 639, and 655 (captions of , , , and ).
- **Note**: Line 496 specifies the exact solution of Example 4 as $u(x, t) = \sin(x - 2t)$, whose initial condition is $u(x, 0) = \sin(x)$ (giving initial velocity $u_t(x, 0) = -2\cos(x)$), whereas the four table and figure captions state *"with initial condition $u(x,0) = \cos(x)$"*.
- **Lean witness**: `Papers.arxiv_2207_13736.erratum_example4_caption_initial_mismatch` in [`Errata1D.lean`](Papers/arxiv_2207_13736/Errata1D.lean) verifies $u(0, 0) = \sin(0) = 0 \neq 1 = \cos(0)$ for $u(x, t) = \sin(x - 2t)$.
- **Formalization**: Replace $u(x, 0) = \cos(x)$ with $u(x, 0) = \sin(x)$ in those four captions, matching the PDE solution verified in `Papers.arxiv_2207_13736.ex4_exact_wave` ([`NumericalExamples.lean`](Papers/arxiv_2207_13736/NumericalExamples.lean)).

## Source & Attribution

- **Title**: *A mass conservative Eulerian-Lagrangian Runge-Kutta discontinuous Galerkin method for wave equations with large time stepping*
- **Author(s)**: Xue Hong, Jing-Mei Qiu
- **Copyright**: Copyright © 2022 Xue Hong, Jing-Mei Qiu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.13736 (`arXiv:2207.13736v1`); arXiv math.NA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Boundaries

- **Axiom footprint**: Proven entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using existing canonical `Mathlib` and `PaperLib` carriers, with zero `sorry`s and zero external axioms or conjecture hypotheses.
- **Included mathematical content**:
  - **1D partitions, broken DG spaces, $L^2$-projection, and scalar ELDG** (`intro.tex`, `algorithm_Q.tex` Sec. 2 & Sec. 3.1): `Mesh1D`, `uniformMesh1D`, `dgSpace`, periodic extension, variational $L^2$-projection `l2Proj`, dynamic intervals $\tilde{I}_j(t)$ and upstream intervals $I_j^\star$, bilinear adjoint velocity and pullback solution of the adjoint PDE, and scalar ELDG periodic mass conservation.
  - **Wave-to-hyperbolic-system reductions & NMC failure modes** (`intro.tex` Sec. 1, `algorithm_Q.tex` Sec. 3.1): general $d$-dimensional second-order wave equation reduction (`generalWaveEq_implies_system`), 1D $2\times 2$ wave system equivalence, eigen-decomposition and strict hyperbolicity, consistent global `(R, L)` decompositions, and constructive proofs of both non-mass-conservative (NMC) failure mechanisms (`nmc_remark_part1_flux_mismatch`, `nmc_remark_part2_initial_mass_mismatch`).
  - **1D wave ELDG semi-discrete & fully discrete RK schemes** (`algorithm_Q.tex` Sec. 3.1 Steps 3–4): moving-interval Reynolds transport differentiation, weak characteristic equations, operators $L_{im}$ with periodic Lax–Friedrichs fluxes, Forward Euler, repaired SSPRK2, and RK2 midpoint ELDG schemes.
  - **Global mass conservation & balance** (`algorithm_Q.tex` Sec. 3.1): exact periodic mass balance for continuous sources `F` (`forwardEulerWaveStep_mass_balance`) and global mass conservation when `F = 0` for Forward Euler, repaired SSPRK2, and RK2 midpoint steps with any globally consistent matrix pair `(R, L)`.
  - **2D Strang dimensional splitting & GL quadrature** (`algorithm_Q.tex` Sec. 3.2): 2D $3 \times 3$ wave system reduction, rectangular $Q^k$ polynomial spaces, $(k+1)^2$ tensor Gauss–Legendre nodes, exact quadrature conservation for `glNodalToDG`, and 2D Strang splitting preserving total periodic mass across all three components.
  - **Analytical test cases & joint non-vacuity** (`numerical.tex` Sec. 4, `appendix.tex`): analytical PDE models, exact solutions, and structural properties of Examples 1–6, a joint large-time-step ($\mathrm{CFL} = 1.2 > 1$) mass-conservation witness on Example 4 (`ex4_joint_mass_conservation_witness`), and the repaired Jacobian-scaled moving-basis moment identity (`moving_basis_moment_scaled`).
- **Excluded / out of scope**:
  - Empirical numerical simulation tables, $L^1/L^2/L^\infty$ convergence figures, and long-time empirical stability curves in Section 4 (`numerical.tex`).
  - TVD/slope limiters (applied numerically in Example 3), B-spline post-processing filters, fourth-order composition time splitting, and mesh-velocity vertex-perturbation CFL tuning heuristics.
  - Uncompiled `%`-commented draft material in the LaTeX sources (`main.tex` `\input` graph up to `\end{document}` only).

## Section-to-Module Mapping

| Source Section (`arXiv:2207.13736v1`) | Lean Module | Key Declarations |
|---|---|---|
| Sec. 1 & 2 (`intro.tex`, `algorithm_Q.tex:1–325`) | [`MeshAndProjection.lean`](Papers/arxiv_2207_13736/MeshAndProjection.lean) | `Mesh1D`, `uniformMesh1D`, `dgSpace`, `l2Proj`, `dynamicMesh`, `adjointPullback_solves_pde`, `scalar_reynolds_weak_identity`, `sum_scalarELDGRHS_const_one` |
| Sec. 1 & Sec. 3.1 (`intro.tex`, `algorithm_Q.tex:326–833`) | [`HyperbolicSystem1D.lean`](Papers/arxiv_2207_13736/HyperbolicSystem1D.lean) | `generalWaveEq_implies_system`, `waveEq1D_iff_waveSystem1D`, `waveMatrix1D_eq_eigDecomp`, `isStrictlyHyperbolicOn_waveFlux1D`, `eigPickup_sum_eq_basis`, `nmc_remark_part1_flux_mismatch`, `nmc_remark_part2_initial_mass_mismatch` |
| Sec. 3.1 Steps 3–4 (`algorithm_Q.tex:834–1256`) | [`ELDGScheme1D.lean`](Papers/arxiv_2207_13736/ELDGScheme1D.lean) | `intervalIntegral_deriv_dynamic`, `wave_char_reynolds_weak_ode`, `waveELDGRHS`, `periodicWaveLFNumFlux`, `ssprk2Tableau`, `rk2MidpointTableau`, `forwardEulerWaveStep`, `ssprk2WaveStep`, `rk2MidpointWaveStep` |
| Sec. 3.1 Mass conservation (`algorithm_Q.tex:1437–1476`) | [`MassConservation1D.lean`](Papers/arxiv_2207_13736/MassConservation1D.lean) | `dgTotalMass`, `singleEvalWaveCellLM_sum_const_one`, `forwardEulerWaveStep_mass_balance`, `forwardEulerWaveStep_mass_conserving`, `forwardEulerWaveStep_waveEig_mass_conserving`, `ssprk2WaveStep_mass_conserving`, `rk2MidpointWaveStep_mass_conserving` |
| Sec. 3.1, Sec. 4 & Appendix formalization notes | [`Errata1D.lean`](Papers/arxiv_2207_13736/Errata1D.lean) | `erratum_literalSSPRK2_ode_inconsistent`, `repaired_ssprk2_ode_consistent`, `moving_basis_moment_scaled`, `erratum_appendix_basis_unscaled_false`, `erratum_thm_mass_conservation_requires_F_zero`, `erratum_local_cell_mass_ne`, `erratum_nonlocal_stencil_mass`, `erratum_example4_caption_initial_mismatch` |
| Sec. 3.2 (`algorithm_Q.tex:1551–1698`) | [`StrangSplitting2D.lean`](Papers/arxiv_2207_13736/StrangSplitting2D.lean) | `IsWaveEq2D`, `IsWaveSystem2D`, `waveEq2D_implies_waveSystem2D`, `qkPolySubmodule`, `rectCellGLNode`, `glNodalToDG`, `dgTotalMass_glNodalToDG`, `strangSplitELDG2DStep`, `strangSplitELDG2D_mass_conserving`, `strangSplitELDG2D_euler_mass_conserving` |
| Sec. 4 Examples 1–6 (`numerical.tex:22–995`) | [`NumericalExamples.lean`](Papers/arxiv_2207_13736/NumericalExamples.lean) | `ex1_exact_isWaveEq1D`, `ex2_exact_system`, `ex3_step_initial_props`, `ex4_exact_wave`, `ex4_joint_mass_conservation_witness`, `ex5_matrices_noncommute`, `ex5_exact_satisfies_system`, `ex6_coeff_properties`, `ex6_exact_satisfies_system` |
| Root export barrel | [`../arxiv-2207.13736.lean`](Papers/arxiv_2207_13736/) | Public re-export of all 7 modules |

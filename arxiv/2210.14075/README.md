# Non-Oscillatory Limited-Time Integration for Conservation Laws and Convection-Diffusion Equations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jingcheng Lu and James D. Baeder, *"Non-Oscillatory Limited-Time Integration for Conservation Laws and Convection-Diffusion Equations"* (`arXiv:2210.14075v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

**Paper**: Jingcheng Lu and James D. Baeder, *"Non-Oscillatory Limited-Time Integration for Conservation Laws and Convection-Diffusion Equations"*, `arXiv:2210.14075v1` (`math.NA`, October 2022).

### 1. Radial Exponent in the 2D Isentropic Vortex Benchmark (Section 5.5)

- **Source location**: Section 5.5 (*2D Euler equations*), `main.tex` lines 777–786.
- **Printed statement**: After defining the perturbations
  $$(\delta u, \delta v) = \frac{\epsilon}{2\pi} e^{0.5(1 - r^2)}(-\bar{y}, \bar{x}), \qquad \delta T = -\frac{(\gamma - 1)\epsilon^2}{8\gamma\pi^2} e^{1 - r^2}, \qquad \delta S = 0,$$
  with $(\bar{x}, \bar{y}) = (x - 5, y - 5)$, $\gamma = 1.4$, and $\epsilon = 5$ on the mean flow $(\rho, p, u, v) = (1, 1, 1, 1)$, line 783 defines $r = \bar{x}^2 + \bar{y}^2$ (so $1 - r^2 = 1 - (\bar{x}^2 + \bar{y}^2)^2$), and lines 783–786 state that the exact solution of the 2D Euler equations is given by $u(x, y, t) = u(x - t, y - t, 0)$.
- **Note**: Substituting $r = \bar{x}^2 + \bar{y}^2$ into $e^{0.5(1 - r^2)}$ and $e^{1 - r^2}$ squares the quadratic form a second time. For a steady radially symmetric vortex advected by $(1, 1)$ to balance the centrifugal acceleration $\rho ((\delta u)^2 + (\delta v)^2) / \sqrt{\bar{x}^2 + \bar{y}^2}$ against the radial pressure gradient $\partial p / \partial \sqrt{\bar{x}^2 + \bar{y}^2}$, the Gaussian exponent must be $1 - (\bar{x}^2 + \bar{y}^2)$, i.e. $r^2 = \bar{x}^2 + \bar{y}^2$ rather than $r = \bar{x}^2 + \bar{y}^2$. Under the literal printed assignment $r = \bar{x}^2 + \bar{y}^2$, at $(x, y, t) = (6, 5, 0)$ (where $\bar{x} = 1$, $\bar{y} = 0$, $r = 1$, and $e^{1 - r^2} = 1$), the pressure-gradient term receives an extra chain-rule factor of $2 r = 2$ relative to the centrifugal term, leaving a strictly positive $x$-momentum PDE residual equal to $\rho(6, 5, 0) \cdot \frac{25}{4\pi^2} > 0$.
- **Counterexample in Lean**: `Papers.arxiv_2210_14075.vortexLiteral` (`Papers/arxiv_2210_14075/Benchmarks.lean`), with `Papers.arxiv_2210_14075.vortexLiteral_xMom_residual_at_6_5_0` and `Papers.arxiv_2210_14075.vortexLiteral_not_eulerSolution` proving that `vortexLiteral` lies everywhere in the physical 2D Euler admissible set `CompressibleEuler.eulerAdmissibleSet 2` and satisfies $u(x, y, t) = u(x - t, y - t, 0)$, yet has nonzero 2D compressible Euler PDE residual at $(6, 5, 0)$.
- **Amended statement in Lean**: `Papers.arxiv_2210_14075.vortexRepaired` (`Papers/arxiv_2210_14075/Benchmarks.lean`) sets $r^2 = \bar{x}^2 + \bar{y}^2$, agrees with the standard Shu isentropic vortex (`Papers.arxiv_2210_14075.vortexRepaired_eq_shuVortex`), stays in `CompressibleEuler.eulerAdmissibleSet 2` everywhere (`Papers.arxiv_2210_14075.vortexRepaired_admissible`), and solves the 2D compressible Euler equations identically on $\mathbb{R}^3$ (`Papers.arxiv_2210_14075.vortexRepaired_solves_pde`).

### 2. Prothero–Robinson $S$-Stability Quantifier and Regularity Clarification (Section 3)

- **Source location**: Section 3 (*Brief Review of the DIRK3 Scheme*), `main.tex` lines 157–176.
- **Note**: In the review of Prothero–Robinson $S$-stability on $y' = g'(t) + \lambda(y - g(t))$, if the step-size bound $h_0$ is required to be uniform (independent of the initial error $y_n - g(t_n)$), Alexander's 3-stage DIRK3 tableau fails uniform $S$-stability because of its nonzero Prothero–Robinson defect (`¬ dirk3Tableau.IsSStable`). When $h_0$ is allowed to depend pointwise on $(t_n, y_n)$ for $C^2$ forcing (`IsSStableAt`), `dirk3Tableau` is $S$-stable, strongly $S$-stable, $A$-stable, and $L$-stable (`Papers.arxiv_2210_14075.dirk3_protheroRobinson_stability_summary`, `Papers.arxiv_2210_14075.dirk3_isAStable_from_isSStableAt`), and Alexander's uniqueness theorem holds with the standard constant-diagonal, stiffly accurate, and node-consistent hypotheses stated explicitly (`Papers.arxiv_2210_14075.dirk3_alexander_uniqueness` in `Papers/arxiv_2210_14075/LDirk3OneD.lean`).

### 3. Trapezoidal Compatibility Condition for Huynh's Lemma (Section 4.3)

- **Source location**: Section 4.3 (*More on time-limiters*), `main.tex` lines 352–361, Eq. (4.8).
- **Note**: Section 4.3 remarks that positivity of the two slope ratios in the legacy Duraisamy–Baeder limiter implies monotonicity of the parabolic interpolant on $[t^n, t^{n+1}]$ via Huynh's lemma. Under the implicit Trapezoidal compatibility relation $u^{n+1}_j - u^n_j = \frac{\Delta t}{2}(L_j(\mathbf{u}^n) + L_j(\mathbf{u}^{n+1}))$ from Duraisamy–Baeder–Liu (2003), positivity of both ratios indeed forces both ratios to be $\ge 1$ and makes the initial- and terminal-slope parabolic Hermite interpolants coincide and be monotone (`Papers.arxiv_2210_14075.duraisamyTimeLimiter_pos_trapezoidal_monotone`). Without the Trapezoidal relation, monotonicity of both parabolic interpolants follows when the limiter equals $1$ (`Papers.arxiv_2210_14075.duraisamyTimeLimiter_eq_one_implies_parabolic_monotone` in `Papers/arxiv_2210_14075/TimeLimiters.lean`).

### 4. Minor Notational Typos in the Source Preprint (Sections 3, 4.2, and 4.4)

- **Section 3 (`main.tex` line 154)**: The displayed coefficient formula prints $b_3 = (6\alpha^2 - 20\alpha + 5)/4$ for the second weight $b_2$ used in Eq. (3.2) and Section 4.1 (`Papers.arxiv_2210_14075.dirk3Beta2_paper_eq`, `Papers.arxiv_2210_14075.dirk3Weights_sum_eq_one` in `Papers/arxiv_2210_14075/LDirk3OneD.lean`).
- **Section 4.2 (`main.tex` lines 315 and 324)**: The stage-3 coefficient formulas for $a^x_{31,i+1/2,j}$ and $a^y_{31,i,j+1/2}$ print superscripts $\theta^{(2),x}_{i+1/2,j}$ and $\theta^{(2),y}_{i,j+1/2}$ where $a^x_{32}, a^x_{33}$, $a^y_{32}, a^y_{33}$, and the interface-average definitions immediately below use $\theta^{(2)}_{i+1/2,j}$ and $\theta^{(2)}_{i,j+1/2}$ (`Papers.arxiv_2210_14075.IsLDirk3TwoDStep` in `Papers/arxiv_2210_14075/LDirk3TwoD.lean`).
- **Section 4.4 (`main.tex` line 373)**: The prose repeats "If $\sigma = 0$" for the fallback branch where the global TV sensor definition (`main.tex` lines 368–371) triggers the `IE-IE-IE` restart on the complementary case $\sigma = 1$ (`Papers.arxiv_2210_14075.globalTimeLimitedUpdate` in `Papers/arxiv_2210_14075/TimeLimiters.lean`).

## Source & Attribution

- **Title**: *Non-Oscillatory Limited-Time Integration for Conservation Laws and Convection-Diffusion Equations*
- **Author(s)**: Jingcheng Lu, James D. Baeder
- **Copyright**: Copyright © 2022 Jingcheng Lu, James D. Baeder (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.14075 (`arXiv:2210.14075`, pinned to `arXiv:2210.14075v1`); arXiv math.NA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, stability and TVD theorems, algorithmic constructions, time-limiter formulations, PDE models, and benchmark analytical properties in Sections 1–5 of `main.tex` under standard Lean axioms:

- **Section 2 (Semi-discrete conservation laws)**: 1D periodic (`Fin N → ℝ`) and integer-lattice (`ℤ → ℝ`) conservative finite-volume discretizations, constant-state consistency, and exact discrete mass conservation.
- **Section 3 (Alexander's 3-stage DIRK3)**: Parameter characterization (`dirk3Nu`, `dirk3Beta1`, `dirk3Beta2`), $A$-stability, $L$-stability, Prothero–Robinson $S$-stability, strong $S$-stability, uniqueness among 3-stage order-3, stiffly accurate, node-consistent, $S$-stable diagonally implicit Runge–Kutta methods with fixed diagonal parameter, negative amplification for large stiff eigenvalues, and explicit `Fin 4` non-TVD witnesses at stages 2 and 3.
- **Section 4.1 & 5.6 (1D `L-DIRK3`, scalar/observable limiters, convection–diffusion)**: Uniform-$\theta$ and `IE-IE-IE` ($\theta = 0$) tableaus, unconditional TVD and maximum-principle bounds for implicit 1D Rusanov steps, spatially-varying 1D `L-DIRK3` with discrete mass conservation and non-uniform local-limiter witnesses, guarded scalar and observable/Euler time-limiters (`periodicGradRatio`, `periodicObservableTimeLimiter`), the conservative minimum interface limiter (`periodicMinFaceLimiter`), and convection–diffusion parabolic flux extensions.
- **Section 4.2 (2D `L-DIRK3`)**: 2D periodic finite-difference schemes, 5-argument `minmod5`, 4-directional monotonicity indicators (`dirIndicatorX2D`, `dirIndicatorY2D`, `dirIndicatorDiagMain2D`, `dirIndicatorDiagAnti2D`) with diagonal discontinuity detection, observable 2D time-limiters, 2D `L-DIRK3` mass conservation and endpoint reductions, and unconditional 2D `IE-IE-IE` Rusanov $L^1$-contraction, TVD, and maximum principle.
- **Section 4.3 (Legacy Duraisamy–Baeder limiter & Huynh monotonicity)**: Parabolic interpolant monotonicity characterizations (`MonotoneOn`/`AntitoneOn`), exact Trapezoidal compatibility bridge for positive slope ratios, and separation witness against the proposed gradient-ratio limiter.
- **Section 4.4 (TVD global time limiting)**: Global TV sensor `globalTvSensor` and fallback update `globalTimeLimitedUpdate`, unconditional TVD, discrete mass conservation, linear $A$-stability inheritance, and restart/order-reduction witness.
- **Section 5 (Continuous benchmark PDE models & exact solutions)**: 1D linear advection (`sin⁴` exact solution and multi-wave initial data `multiWaveInit a₁ b₁ a₂ b₂ a₃ b₃` parameterized over three subintervals $[a_1, b_1], [a_2, b_2], [a_3, b_3] \subset [0, 2\pi]$ since `main.tex` Section 5.1 omits exact endpoints), 1D Burgers Rankine–Hugoniot speed, 1D compressible Euler conservative-to-canonical bridge, Fréchet flux Jacobian, diagonalization, characteristic Lax–Friedrichs splitting (`euler1DCharLF_rightEig_dissipation`), Sod/Lax/Osher–Shu admissibility, 1D/2D viscous Burgers and Buckley–Leverett models (bridged to `IsParabolicDiffusiveFlux` and global Lipschitz bounds), and 2D Euler isentropic vortex PDE verification (`vortexRepaired_solves_pde`) alongside a counterexample to the literal printed radial exponent (`vortexLiteral_not_eulerSolution`).

**Boundary of formalization**: Empirical WENO5 spatial-reconstruction simulation runs, Newton iteration counts, CPU timings, and numerical error tables/figures in Section 5 (`Figures 1–16`, `Tables 1–2`) are computational experiment reports rather than mathematical theorems and are not executed inside Lean; all mathematical formulas, initial conditions, PDE models, and stability claims underlying those benchmarks are formalized.

## Module Map

### Paper Modules (`Papers/arxiv_2210_14075/`)

- `Papers/arxiv_2210_14075/LDirk3OneD.lean`: Sections 2, 3, and 4.1 (1D semi-discrete CLs, Alexander DIRK3 review and Prothero–Robinson $S$-stability connections, uniform-$\theta$, `IE-IE-IE`, and 1D spatially-varying `L-DIRK3`).
- `Papers/arxiv_2210_14075/Dirk3ResolventHelpers.lean`: Internal `Fin N` circulant backward-Euler resolvent and `dirk3Tableau`/`ieThreeTableau` stage helpers used privately by `TimeLimiters.lean` in the Section 4.4 restart/acceptance witness.
- `Papers/arxiv_2210_14075/TimeLimiters.lean`: Sections 4.1, 4.3, 4.4, 5.4, and 5.6 (1D scalar/observable/Euler limiters, minimum face limiter, convection–diffusion extension, Duraisamy–Baeder legacy limiter & Huynh parabolic monotonicity, and TVD global time limiting).
- `Papers/arxiv_2210_14075/LDirk3TwoD.lean`: Section 4.2 (2D semi-discrete conservation laws, 4-directional indicators, `observableTimeLimiter2D`, and 2D `L-DIRK3` mass conservation, arbitrary-limiter constant-state preservation, and endpoint reductions).
- `Papers/arxiv_2210_14075/ImplicitTVDTwoD.lean`: Section 4.2 (2D periodic total variation, unconditional implicit 2D Rusanov $L^1$-contraction / TVD / maximum principle, 2D `IE-IE-IE` stability composition, and explicit-vs-implicit `Fin 3 × Fin 3` separation witnesses).
- `Papers/arxiv_2210_14075/Benchmarks.lean`: Section 5 (1D linear advection, Burgers, 1D Euler eigensystem and characteristic Lax–Friedrichs splitting, 1D/2D convection–diffusion models, and 2D Euler vortex verification and counterexample).
- `## Formalization Notes`: Formalization notes for the Section 5.5 2D isentropic vortex radial exponent, Section 3 Prothero–Robinson $S$-stability quantifier clarification, Section 4.3 Huynh/Trapezoidal compatibility condition, and minor source typographical notes.

### Reusable `PaperLib` Modules

- `PaperLib/NumericalAnalysis/TimeIntegration/SStability.lean`: Prothero–Robinson stage/step/defect theory, pointwise $C^2$ $S$-stability, strong $S$-stability, $A$/$L$-stability implications, and Alexander DIRK3 stability/uniqueness proofs.
- `PaperLib/NumericalAnalysis/TimeIntegration/ImplicitTVD.lean`: Harten's unconditional implicit incremental TVD and $L^\infty$ bounds on `ℤ → ℝ` and periodic `Fin N → ℝ`, implicit Rusanov TVD, and explicit-vs-implicit CFL separation witnesses.

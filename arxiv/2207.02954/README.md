# Lax–Wendroff Flux Reconstruction Method for Hyperbolic Conservation Laws (`arXiv:2207.02954v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical content of `arXiv:2207.02954v1` (`arXiv:2207.02954`,
submitted 2022-07-06) inside `namespace Papers.arxiv_2207_02954`, verified under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Formalization notes and statement discrepancies observed while formalizing Arpit Babbar, Sudarshan
Kumar Kenettinkara, and Praveen Chandrashekar, *"Lax-Wendroff flux reconstruction method for
hyperbolic conservation laws"*, `arXiv:2207.02954v1` (`arXiv:2207.02954`, submitted 2022-07-06;
DOI `10.1016/j.jcp.2022.111423`; `paper.tex`). Every item below
targets the compiled `.tex` source and is paired with a verified counterexample and repaired
statement in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Typographical term in the $N = 4$ EA face-extrapolation formula (`sec:numflux`, §5.2)

* **Source location**: `paper.tex`, Section 5.2 (EA procedure,
  Degree $N = 4$, line 578).
* **Note**: In the printed formula for the two-step face-extrapolated states
  $u_\alpha^{\pm 2}$, the fourth-order term literally repeats $+\frac{2^3}{3!} \mathbf{u}^{(3)}$
  in place of $+\frac{2^4}{4!} \mathbf{u}^{(4)}$:
  $$\mathbf{V}_\alpha^\top \left( \mathbf{u} \pm 2\mathbf{u}^{(1)} + \frac{2^2}{2!}\mathbf{u}^{(2)} \pm \frac{2^3}{3!}\mathbf{u}^{(3)} + \frac{2^3}{3!}\mathbf{u}^{(3)} \right)$$
  (contrast with $u_\alpha^\pm$ on line 577 and the corresponding interior $N = 4$ approximate
  Lax–Wendroff stencils on lines 455 and 462, which contain $+\frac{2^4}{4!}\mathbf{u}^{(4)}$).
* **Formalization and counterexample**
  ([`NumericalFluxAndFaceEval.lean`](Papers/arxiv_2207_02954/NumericalFluxAndFaceEval.lean)):
  * `eaN4FaceFluxLiteral` formalizes the literal expression of line 578, while `eaN4FaceFlux`
    uses the intended fourth-order coefficient $+\frac{2^4}{4!}\mathbf{u}^{(4)}$.
  * `eaN4FaceFluxLiteral_ne_aeFaceFlux_gll_linear` proves that on `5`-point
    Gauss–Lobatto–Legendre (GLL) nodes (`N = 4`) with linear advection flux $f(v) = v$,
    $\Delta x = \Delta t = 1$, and cubic nodal data $u_i = \xi_i^3$, the literal left-face flux
    `eaN4FaceFluxLiteral` evaluates to $-29/180 \neq -1/4 = \text{AE}$.
  * `eaN4FaceFlux_linear_eq_aeFaceFlux` (for general nodes and linear flux $f(v) = a v$) and
    `eaN4FaceFlux_eq_aeFaceFlux_gll_linear_witness` (value $-1/4$ on the same GLL cubic datum)
    verify exact agreement once the $+\frac{2^4}{4!}\mathbf{u}^{(4)}$ term is restored.

---

### 2. Overstated equivalence between AE and EA on GLL nodes for nonlinear fluxes (`sec:numflux`, Remark 3)

* **Source location**: `paper.tex`, Section 5.2, Remark 3
  (lines 598–600).
* **Note**: The opening sentence states that the **AE** and **EA** face-flux evaluation
  procedures differ only when there are no solution points on cell faces, asserting in particular
  that GLL solution points yield the same result for both methods because there is no boundary
  interpolation error; the third sentence then qualifies that the schemes coincide for constant
  linear advection and differ for variable-coefficient advection and nonlinear fluxes. In fact, on
  GLL nodes at polynomial degree $N \ge 2$, **AE** and **EA** already disagree for general
  nonlinear fluxes: **AE** interpolates pointwise nodal time-averaged fluxes $F_j$, whereas **EA**
  evaluates the nonlinear flux $f$ at combined Taylor-extrapolated arguments $u_\alpha^{\pm k}$
  that include the top-order term $u_\alpha^{(N)}$ even inside lower-order flux-derivative
  stencils.
* **Formalization and counterexample**
  ([`NumericalFluxAndFaceEval.lean`](Papers/arxiv_2207_02954/NumericalFluxAndFaceEval.lean)):
  * **Valid scope**: `eaN1FaceFlux_gll_eq_aeFaceFlux` proves exact equality of **AE** and **EA**
    on `2`-point GLL nodes (`N = 1`) for an arbitrary flux function $f$, and
    `eaN1FaceFlux_linear_eq_aeFaceFlux`–`eaN4FaceFlux_linear_eq_aeFaceFlux` prove exact equality
    at degrees $N = 1, 2, 3, 4$ for constant-coefficient linear fluxes $f(v) = a v$ on arbitrary
    nodes.
  * **Nonlinear GLL counterexample (`N = 2`)**: `eaN2FaceFlux_gll2_burgers_ne_aeFaceFlux` proves
    that on `3`-point GLL nodes (which include both faces $\xi_0 = 0$ and $\xi_2 = 1$) with
    Burgers' flux $f(v) = v^2 / 2$, $\Delta x = \Delta t = 1$, and linear nodal values
    $u_j = 1 - \xi_j$, `eaN2FaceFlux - aeFaceFlux = 1 / 2 ≠ 0` at the left face.

---

### 3. Summation index typo in the DFR-to-FR differentiation identity (`sec:frdfr`, Appendix C)

* **Source location**: `paper.tex`, Appendix C
  (lines 2050–2052).
* **Note**: In the expanded matrix-vector formula for
  $(\mathbf{D}_1^{\mathrm{DFR}} + \mathbf{b}_L \mathbf{V}_L^\top + \mathbf{b}_R \mathbf{V}_R^\top)\mathbf{p}$,
  the first and last entries of the interior-sum column vector literally read
  $\sum_{j=0}^N p(\xi_0)\tilde\ell_j'(\xi_0)$ and $\sum_{j=0}^N p(\xi_N)\tilde\ell_j'(\xi_N)$,
  repeating the fixed row coordinate $\xi_0$ (resp. $\xi_N$) inside $p(\cdot)$ instead of the
  summation index $p(\xi_j)$ written in line 2045.
* **Formalization and counterexample**
  ([`DirectFluxReconstruction.lean`](Papers/arxiv_2207_02954/DirectFluxReconstruction.lean)):
  * `dfrInterior_literal_2050_ne_deriv_witness` proves on `2`-point Gauss–Legendre nodes (`N = 1`)
    with $p(\xi) = \xi$ that the literal row-0 expression fails to equal $p'(\xi_0) = 1$.
  * `dfrInteriorDiffMatrix_gaussLegendre_eq` and `dfrContinuousFluxPoly_deriv_eq_fr` prove the
    intended equivalence $(\mathbf{D}_1^{\mathrm{DFR}} + \mathbf{b}_L \mathbf{V}_L^\top + \mathbf{b}_R \mathbf{V}_R^\top) = \mathbf{D}$
    and derivative identity using the summation index $p(\xi_j)$ for all $N \ge 0$.

## Source & Attribution

- **Title**: *Lax-Wendroff flux reconstruction method for hyperbolic conservation laws*
- **Author(s)**: Arpit Babbar, Sudarshan Kumar Kenettinkara, Praveen Chandrashekar
- **Copyright**: Copyright © 2022 Arpit Babbar, Sudarshan Kumar Kenettinkara, Praveen Chandrashekar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.02954 (`arXiv:2207.02954v1` / `arXiv:2207.02954`, submitted 2022-07-06); DOI: https://doi.org/10.1016/j.jcp.2022.111423
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: All mathematical definitions, numerical discretizations, algebraic
  identities, conservation laws, equivalence proofs, finite-difference and Taylor accuracy bounds,
  1D and 2D Fourier amplification operators and analytical CFL characterizations, TVD/TVB scalar
  and characteristic slope limiters, scalar and Euler approximate Riemann solvers, and analytical
  PDE/characteristic/shock benchmark solutions in the compiled paper (`paper.tex`, Sections 2–12
  and Appendices A–C) are formalized.
- **Empirical computation boundary**: Floating-point Python eigenvalue sampling tables (Tables 1
  and 2 for higher-degree numerical CFL searches, except for the exact algebraic cases such as
  $N = 0$ Radau in 1D/2D and $N = 1$ GLL + $g_2$ + `D2` in 1D where $\mathrm{CFL} = 1.000$ is
  proved analytically), empirical grid-convergence plots, and Julia wall-clock timing comparisons
  are numerical experiments rather than mathematical theorems.
- **Source discrepancies**: Three typographical/scoping discrepancies in the compiled preprint
  (`paper.tex` line 578 in §5.2, Remark 3 on lines 598–600 in §5.2, and lines 2050–2052 in
  Appendix C) are documented with compiling counterexamples and amended theorems in
  `## Formalization Notes`.

## Module Map

| Module | Paper sections | Main mathematical content |
|:--- |:--- |:--- |
| [`ElementCorrection.lean`](Papers/arxiv_2207_02954/ElementCorrection.lean) | §2, §3, §4.2 | Affine element maps `[0, 1] ↔ [x_L, x_R]`, barycentric weights and `Lagrange.derivMatrix` formulas, Vandermonde face vectors `V_L, V_R`, Radau (`N ≥ 0`) and $g_2$ (`N ≥ 1`) correction polynomials, continuous flux reconstruction, and operator identity $\partial_\xi \mathbf{F}_h = F_{e-1/2}\mathbf{b}_L + \mathbf{D}_1\mathbf{F} + F_{e+1/2}\mathbf{b}_R$. |
| [`DirectFluxReconstruction.lean`](Papers/arxiv_2207_02954/DirectFluxReconstruction.lean) | §4.3, Appendix C | Extended `(N + 3)`-point DFR nodes on `[0, 1]`, GLL node-collision impossibility, DFR continuous flux polynomial and differentiation matrix $\tilde{\mathbf{D}}$, Legendre derivative recurrences, and exact algebraic equivalence $\mathbf{b}_L^{\mathrm{DFR}} = \mathbf{b}_L^{\mathrm{FR}}$, $\mathbf{b}_R^{\mathrm{DFR}} = \mathbf{b}_R^{\mathrm{FR}}$, $\mathbf{D}_1^{\mathrm{DFR}} = \mathbf{D}_1^{\mathrm{FR}}$ on Gauss–Legendre nodes with Radau correction. |
| [`TimeAverageAndConservation.lean`](Papers/arxiv_2207_02954/TimeAverageAndConservation.lean) | §3, §4–§4.1, §6 Remark 4 | Semi-discrete RKFR RHS and conservation, Vincent one-parameter correction family specialization at $c = 0$ (Radau) and $c_{g_2}$ ($g_2$), Banach-space Taylor time-averaged flux and Cauchy–Kowalevski PDE commutation $\partial_t^{m+1} u = -\partial_x(\partial_t^m f)$, single-step 1D LWFR cell-level and periodic total-mass conservation on GL/GLL rules, and inflow Dirichlet boundary Gauss–Legendre quadrature error bounds. |
| [`ApproximateLaxWendroff.lean`](Papers/arxiv_2207_02954/ApproximateLaxWendroff.lean) | §4.4 | Centered finite-difference stencils (`fd1Order2`–`fd4Order2`) with polynomial exactness and Taylor remainder bounds, Jacobian-free nodal approximate Lax–Wendroff (ALW) procedures for degrees $N = 1, 2, 3, 4$, exact truncated-exponential reductions for linear flux $f(u) = a u$, and $O(\Delta t^{N+1})$ Taylor accuracy theorems. |
| [`NumericalFluxAndFaceEval.lean`](Papers/arxiv_2207_02954/NumericalFluxAndFaceEval.lean) | §5 | `D1` and `D2` Lax–Friedrichs/Rusanov numerical fluxes (`D2` upwind reduction vs `D1` failure on linear advection), local Rusanov, global Lax–Friedrichs, scalar Roe, Osher Burgers, and variable-advection upwind fluxes, and `AE` vs `EA` face-flux procedures ($N = 1..4$) with linear and $N = 1$ GLL equivalences, nonlinear separations, and `N = 4` face-trace repair. |
| [`FourierStability1D.lean`](Papers/arxiv_2207_02954/FourierStability1D.lean) | §6 | Linear-advection time-average matrix $\mathbf{T}(\sigma)$, exact equivalence of `lwfrUpdate` (`D1` and `D2`) with the 3-cell stencil, complex amplification matrix $\mathbf{H}(\sigma, \kappa)$, Fourier mode evolution, zero-wavenumber unit eigenvalue, `2π`-periodic spectral stability `IsFourierStable1D`, and exact `0 ≤ σ ≤ 1` CFL characterizations for $N = 0$ Radau (`D1`/`D2`) and $N = 1$ GLL + $g_2$ + `D2`. |
| [`EulerFluxes.lean`](Papers/arxiv_2207_02954/EulerFluxes.lean) | §9, Appendix A | 1D compressible Euler equations and polytropic EOS, LWFR Rusanov, Roe (with exact Roe linearization $f(U_r) - f(U_l) = A_{\mathrm{Roe}}(U_r - U_l)$ and $\mathbf{R}\mathbf{L} = \mathbf{L}\mathbf{R} = \mathbf{I}$), HLL, and HLLC fluxes with Rankine–Hugoniot jump conditions and exact preservation of stationary contact discontinuities. |
| [`TVDLimiter.lean`](Papers/arxiv_2207_02954/TVDLimiter.lean) | §7 | Three-argument `minmod3` and TVB-modified `minmodTVB`, limited linear polynomial reconstruction on `[0, 1]`, exact quadrature and integral cell-average conservation, extremum clipping, Cockburn–Shu interface trace bounds, monotone affine preservation, and TVB overshoot bounds. |
| [`CharTVDLimiter.lean`](Papers/arxiv_2207_02954/CharTVDLimiter.lean) | §7 | Characteristic-variable TVD and TVB nodal post-processing for `d`-component systems, exact vector cell-average conservation under $\mathbf{R}\mathbf{L} = \mathbf{I}$, and 1D Euler Roe-eigensystem instantiation. |
| [`AnalyticalBenchmarks.lean`](Papers/arxiv_2207_02954/AnalyticalBenchmarks.lean) | §8, §9 | 1D constant and variable-speed ($a(x) = x, x^2$) advection exact solutions, relative $L^2$ norm change, wave packet, square hat, and Jiang–Shu composite profiles, nodal Lagrange product non-multiplicativity, 1D inviscid Burgers characteristic solver and shock formation at $t_c = 5$, Buckley–Leverett strict monotonicity and unique convex/concave inflection $u_{\mathrm{buck}} \in (1/4, 1/3)$, and 1D Euler smooth density-wave and Riemann benchmarks. |
| [`TwoDimLWFR.lean`](Papers/arxiv_2207_02954/TwoDimLWFR.lean) | §10 | 2D Cartesian affine maps, tensor-product Lagrange interpolation and coordinate-line flux linearity, horizontal/vertical continuous flux reconstructions, exact equivalence of collocation and matrix updates, 2D cell-average, double-integral, and periodic mesh conservation, and 2D ALW recursion. |
| [`FourierStability2D.lean`](Papers/arxiv_2207_02954/FourierStability2D.lean) | Appendix B | 2D-to-1D index bijection $k = i + (N + 1) j$, Kronecker operators $R_1(\mathbf{A}) = \mathbf{I} \otimes \mathbf{A}$ and $R_2(\mathbf{A}) = \mathbf{A}^\top \otimes \mathbf{I}$, renumbered 2D ALW matrices $\mathbf{H}_1, \mathbf{T}$ and upwind (`D2`) matrices $\mathbf{A}_l, \mathbf{A}_b, \mathbf{A}_e$, equivalence with `twoDimLWFRUpdateMatrix`, 2D amplification matrix $H(\sigma_1, \sigma_2; \kappa_1, \kappa_2)$, coordinate-axis Kronecker decoupling to 1D, and exact $N = 0$ 2D CFL domain $|\sigma_1| + |\sigma_2| \le 1$. |
| [`TwoDimBenchmarks.lean`](Papers/arxiv_2207_02954/TwoDimBenchmarks.lean) | §11, §12 | 2D constant and rotational advection exact solutions and inflow/outflow signs, LeVeque's composite rotation signal (disjoint supports and `[0, 1]` range), 2D inviscid Burgers diagonal reduction and critical shock time $t_c = 1 / (2\pi)$, 2D compressible Euler equations, exact 2D isentropic vortex PDE verification, and Mach-10 Double Mach reflection shock Rankine–Hugoniot jump verification. |

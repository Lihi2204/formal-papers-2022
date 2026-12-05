# Spectral solver for Cauchy problems in polar coordinates using discrete Hankel transforms

Lean 4 formalization of Rundong Zhou and Nicolas Grisouard, *Spectral solver for Cauchy problems in polar coordinates using discrete Hankel transforms* (`arXiv:2210.09736v4`).

## Formalization Notes

All items below refer strictly to the compiled LaTeX source of Rundong Zhou and Nicolas Grisouard, *Spectral solver for Cauchy problems in polar coordinates using discrete Hankel transforms* (`arXiv:2210.09736v4`). Each discrepancy is accompanied by a compiling formal counterexample in [`Papers/arxiv_2210_09736/ErrataCounterexamples.lean`](Papers/arxiv_2210_09736/ErrataCounterexamples.lean) and [`Papers/arxiv_2210_09736/DiscreteHankel.lean`](Papers/arxiv_2210_09736/DiscreteHankel.lean).

### 1. Finite-`N` Discrete Bessel Orthogonality and Matrix Inversion (`sections/method.tex`, Section 2.1 `sec:DHT`, Eq. `eq:orthogonality`)

- **Compiled statement**: Equation (6) (`eq:orthogonality`) states that for finite `N` radial modes on the pseudospectral grid `r_{q, i} = k_{q, i} / k_{q, N + 1}`,
  $$\frac{2}{J_{q+1}^2(k_{q,m})}\bigl(J_q(k_{q,m}r),\, J_q(k_{q,n}r)\bigr)_q = \delta_{mn},$$
  and Equations (10)–(11) state that `M_{q, ij} = \phi_{q, i}(r_{q, j}) w_{q, i}` satisfies `\vec{f}_q = k_{N+1}^2 \mathbf{M}_q \cdot \vec{F}_q` with `\mathbf{M}_q` unitary (`\mathbf{M}_q \mathbf{M}_q^{-1} = \mathbf{I}`).
- **Note**: For finite `N`, the quadrature rule on `r_{q, i} = k_{q, i} / k_{q, N + 1}` is only asymptotically orthogonal as `N \to \infty`, not exact for finite `N`. Moreover, `M_{q, ij}` carries the `i`-dependent weight `w_{q, i} \propto J_{q+1}^{-2}(k_{q, i})`, so `M_q` is neither symmetric nor unitary, and the backward transform (Eq. (9), `eq:backward`) uses `M_q^{\mathsf{T}}` rather than `M_q`.
- **Counterexamples & formalization**:
  - `dhtOrthogonalityResidual_zero_one_ne_one`: proves `dhtOrthogonalityResidual 0 1 0 0 ≠ 1` (`q = 0, N = 1, m = n = 1`).
  - `dhtMatrix_zero_one_not_scaled_inv`: proves `k_{0, 2}^2 M_0ᵀ M_0ᵀ ≠ I` at `q = 0, N = 1`.
  - `dhtMatrix_zero_two_not_symmetric`: proves `M_0 0 1 ≠ M_0 1 0` at `q = 0, N = 2`.
  - `dhtBackward_eq_scaled_transpose_mulVec`, `dhtBackward_dhtForward_of_orth`, and `dhtMatrix_transpose_mul_self_of_orth`: formalize the exact matrix relation `f_q = k_{q, N + 1}^2 M_qᵀ F_q` and exact inversion conditional on discrete orthogonality.

### 2. Cardinal Interpolation and Finite-`N` Truncation Identity (`sections/method.tex`, Eq. `eq:cardinal`, Eq. `eq:equality`, `sections/appendix.tex`, Appendix A `sec:proof`)

- **Compiled statement**: Equation (`eq:cardinal`) writes
  $$f_q(r) = \sum_{i=1}^\infty f_q(r_{q, i}) C_{q, i}(r), \quad C_{q,i}(r) = \frac{2 k_{q,i}}{k_{q,i}^2 - r^2 k_{q, N+1}^2} \frac{J_q(r k_{q, N+1})}{J_{q+1}(k_{q,i})},$$
  and Equation (`eq:equality`) together with Appendix A (`sec:proof`) states that for finite `N`, `F_{q, j} = (J_{q+1}^2(k_{q, j}) / 2) a_{q, j}` and `S_q^N(r) = f_q^N(r)` for an arbitrary radial function `f_q(r)`.
- **Note**: In v4, Eq. (`eq:cardinal`) already uses `r k_{q, N + 1}` (matching `cardinalFn`), so `C_{q, i}(1) = 0` and the homogeneous Dirichlet boundary condition `f_q(1) = 0` holds. However, because discrete Bessel orthogonality (`eq:orthogonality`) holds only asymptotically as `N \to \infty` and not for finite `N`, `S_q^N(r)` and `f_q^N(r)` can differ at finite `N` (for instance, `S_q^N(r) \to f_q(r_{q, i})` as `r \to r_{q, i}`, whereas `f_q^N(r_{q, i}) \neq f_q(r_{q, i})` in general). (The diagnostic `cardinalPaper` in `DiscreteHankel.lean` separately records the unscaled `r / k_{q, N + 1}` variant.)
- **Counterexamples & formalization**:
  - `cardinalFn_one`, `cardinalFn_grid_ne`, `tendsto_cardinalFn_grid`, `cardinalInterp_one`, and `tendsto_cardinalInterp_grid`: formalize the cardinal functions `C_{q, i}(r)` with argument `r k_{q, N + 1}` from Eq. (`eq:cardinal`), proving `C_{q, i}(1) = 0` and Kronecker-delta interpolation on the pseudospectral grid.
  - `fourierBesselPartialSum_zero_one_const_ne_one`: proves for `f(r) = 1` at `q = 0, N = 1` that `f_0^1(r_{0, 1}) ≠ 1`, whereas `tendsto_cardinalInterp_grid` gives `S_0^1(r) \to 1` as `r \to r_{0, 1}`.
  - `dhtForward_partialSum_eq_sum_residual` and `dhtForward_eq_fourierBesselCoeff_of_orth`: formalize the exact finite-`N` residual identity and conditional recovery of `a_{q, j}` under discrete orthogonality.

### 3. Boundary Derivative Condition for `O(N^{-2p - 3/2})` Convergence (`sections/method.tex`, Section 2.3.2 `sec:cardinal_error`, Eq. `eq:p`)

- **Compiled statement**: Equation (`eq:p`) states that if `f_q(1) = f_q'(1) = f_q''(1) = \dots = f_q^{(p)}(1) = 0`, then the Fourier–Bessel truncation error decays as `E_D(p, N) \sim N^{-2p - 3/2}`.
- **Note**: As established by Boyd and Yu (2011) [`Boyd2011`], each additional factor of `N^{-2}` in Fourier–Bessel convergence requires the vanishing of successive even-order radial Bessel-operator iterates `((\Delta_q)^m f_q)(1) = 0` rather than vanishing of all raw derivatives up to order `p`. Vanishing of `f_q(1) = f_q'(1) = 0` (`p = 1` in `eq:p`) does not force `(\Delta_q f_q)(1) = 0`.
- **Counterexample & formalization**:
  - `deriv_boundaryPolyCounterexample_one`, `iteratedDeriv_two_boundaryPolyCounterexample_one`, and `radialLaplacianZero_boundaryPolyCounterexample_one`: prove that `f(r) = (1 - r)^2` satisfies `f(1) = f'(1) = 0` while `f''(1) = 2 ≠ 0` and `(\Delta_0 f)(1) = f''(1) + r^{-1} f'(1) = 2 ≠ 0`.

### 4. 1-D Straight-Wall Soliton Width, Multi-Vortex Zeroes for `|p| \ge 2`, and Energy Sign (`sections/example.tex`, Section 3.3 `sec:BEC`, Eq. `eq:background`, Eq. `eq:energy`)

- **Compiled statement**: Section 3.3 (`sec:BEC`) states that the exact stationary solution to the 1-D Gross–Pitaevskii equation for a straight wall at `x = 0` is `\psi_\infty = \tanh(x / (2\xi))`, writes `\psi_{\mathrm{v}}^{\{r_0; \theta_0; p\}}(r, \theta) = (r e^{i p \theta} - r_0 e^{i p \theta_0}) / \sqrt{\xi^2 + |r e^{i p \theta} - r_0 e^{i p \theta_0}|^2}` for circulation `\Gamma = 2\pi p` (`p \in \mathbb{Z}`), and writes the energy functional (Eq. `eq:energy`) as
  $$E = \frac{1}{2} \int \left[|\nabla \psi|^2 + \frac{1}{2\xi^2}(|\psi|^2 + 1)^2\right] \mathrm{d}\mathbf{a}.$$
- **Note**:
  1. Under the nondimensionalization (`eq:GPENdim`) used in (`eq:background`), the 1-D stationary Gross–Pitaevskii equation is `-\frac{1}{2}\psi'' + \frac{1}{2\xi^2}(\psi^2 - 1)\psi = 0`, whose exact wall soliton is `\tanh(x / (\sqrt{2}\xi))` (as used in `eq:background`) rather than `\tanh(x / (2\xi))` (which solves the equation without the `1/2` kinetic factor in Mason et al., 2006 [`Mason2006`]).
  2. For `|p| \ge 2`, the factor `r e^{i p \theta} - r_0 e^{i p \theta_0}` vanishes at `|p|` distinct points `(r_0, \theta_0 + 2\pi k / |p|)` on the circle `r = r_0` rather than defining a single charge-`p` vortex at `(r_0, \theta_0)`.
  3. Equation (`eq:energy`) has a sign typo `(|\psi|^2 + 1)^2` in place of `(|\psi|^2 - 1)^2`, giving nonzero bulk potential energy density `1 / \xi^2` at the ground state `|\psi| = 1`.
- **Counterexamples & formalization**:
  - `wrongWallSoliton_ne_zero_residual` and `straightWallSoliton_solves_1d_gpe`: prove that `\tanh(x / (2\xi))` has nonzero stationary GPE residual at `\xi = 1, x = 1`, whereas `\tanh(x / (\sqrt{2}\xi))` solves the exact 1-D stationary GPE for all `\xi \neq 0`.
  - `multiVortexAnsatz_extra_zero`: proves that for `p = 2, r_0 = 1/2, \theta_0 = 0`, `multiVortexAnsatz` vanishes at both `(1/2, 0)` and `(1/2, \pi)`.
  - `becEnergyPaper_at_unit_modulus` and `becEnergyPaper_sub_becEnergy`: prove that Eq. (`eq:energy`) (`becEnergyPaperWithGrad` / `becEnergyPaper`) evaluates to `\pi / \xi^2 > 0` at `\psi \equiv 1` and differs from the standard Gross–Pitaevskii energy (`becEnergy`) by `\xi^{-2} n_{\mathrm{tot}}`.

## Source & Attribution

- **Title**: *Spectral solver for Cauchy problems in polar coordinates using discrete Hankel transforms*
- **Author(s)**: Rundong Zhou, Nicolas Grisouard
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2210.09736 (`arXiv:2210.09736v4`); arXiv physics.comp-ph (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers.arxiv_2210_09736` and the supporting library module `PaperLib.Analysis.SpecialFunctions.FourierBesselOrthogonality` are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The formalization covers all mathematical definitions, analytical formulas, PDE verifications, convergence and operation-count bounds, conserved invariants, and boundary/symmetry properties in Sections 1–3 and the Appendix of `arXiv:2210.09736v4`, together with formal counterexamples for the finite-`N` and typographical discrepancies documented in `## Formalization Notes`. Empirical runtime timings and fitted log-log plots from numerical experiments in Section 3 are outside the scope of formal proof.

## Module Map

- [`Papers/arxiv_2210_09736.lean`](Papers/arxiv_2210_09736/): root export module importing all paper submodules.
- [`Papers/arxiv_2210_09736/DiscreteHankel.lean`](Papers/arxiv_2210_09736/DiscreteHankel.lean): azimuthal Fourier mode decomposition (`eq:azimuthal decompose`), continuous Fourier–Bessel series (`eq:basisfunction`), pseudospectral grid `r_{q, i}` (`eq:grid`), quadrature weights `w_{q, i}`, discrete inner product `(f, g)_q`, forward/backward DHT (`eq:forward`, `eq:backward`), matrix form `M_q`, cardinal interpolation (`eq:cardinal`), and conditional Fourier–Bessel truncation equivalence (`eq:equality`, `sec:proof`).
- [`Papers/arxiv_2210_09736/ErrorAndLaplacian.lean`](Papers/arxiv_2210_09736/ErrorAndLaplacian.lean): unconditional finite-`N` DHT residual identity, cubic spline interpolation error bound (`eq:numerical`), Bessel truncation error bounds (`eq:error`, `eq:total_error`, `eq:p`), `O(N^3)` complexity bounds (`sec:complexity`), globally `C^∞` complex Fourier–Bessel disk eigenmodes, Laplacian eigenvalue action, and exact exponential spectral time propagation (`sec:laplacian`, `eq:time_scheme`).
- [`Papers/arxiv_2210_09736/MembraneWave.lean`](Papers/arxiv_2210_09736/MembraneWave.lean): 2-D circular membrane wave equation (`eq:wave`, `eq:membrane_solution`, `eq:membrane_coefficient`), two-Gaussian membrane initial data (`eq:membrane_initial`), and boundary vanishing orders (`p = 0`, `p = ∞`, Dirichlet failure).
- [`Papers/arxiv_2210_09736/PoiseuilleFlow.lean`](Papers/arxiv_2210_09736/PoiseuilleFlow.lean): 1-D impulse-started Poiseuille pipe flow Bessel series (`eq:poiseuille`, `eq:poiseuille_analytical`), transient PDE satisfaction, `t → ∞` convergence to the parabolic profile, forward-Euler operator splitting, and exact 2-D steady profile for `G = y = r sin θ`.
- [`Papers/arxiv_2210_09736/GrossPitaevskii.lean`](Papers/arxiv_2210_09736/GrossPitaevskii.lean): nondimensional 2-D Gross–Pitaevskii equation (`eq:GPENdim`), quantized point-vortex and hyperbolic-tangent wall initial state (`eq:background`), 1-D straight-wall dark soliton, method-of-images vortex loop time (`eq:theoretical_looptime`), exact nonlinear phase-rotation substep, and unit-disk mass, angular momentum, and energy functionals (`eq:energy`).
- [`Papers/arxiv_2210_09736/ErrataCounterexamples.lean`](Papers/arxiv_2210_09736/ErrataCounterexamples.lean): compiling counterexamples for every item in `## Formalization Notes`.
- [`PaperLib/Analysis/SpecialFunctions/FourierBesselOrthogonality.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/SpecialFunctions/FourierBesselOrthogonality.lean): reusable continuous Fourier–Bessel orthogonality, Lommel cross-product and diagonal integrals on `[0, 1]`, derivative nonvanishing at positive zeros, zero-order Sturm–Liouville energy monotonicity, and the parabolic Poiseuille Bessel integral.

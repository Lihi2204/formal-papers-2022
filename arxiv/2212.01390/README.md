# A Lambert's Problem Solution via the Koopman Operator with Orthogonal Polynomials

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical theory in Julia Pasiecznik, Simone Servadio, and Richard
Linares, *A Lambert's Problem Solution via the Koopman Operator with Orthogonal Polynomials*
(`arXiv:2212.01390v1`).

## Source & Attribution

- **Title**: *A Lambert's Problem Solution via the Koopman Operator with Orthogonal Polynomials*
- **Author(s)**: Julia Pasiecznik, Simone Servadio, Richard Linares
- **Copyright**: Copyright © 2022 Julia Pasiecznik, Simone Servadio, Richard Linares (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.01390 (`arXiv:2212.01390v1`); arXiv math.NA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All Lean 4 theorems are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s and zero custom axioms:

- **Formalized**:
  - Autonomous ODEs, the infinitesimal Koopman generator $\mathcal{K}(g) = (\nabla_{\mathbf{x}} g)\mathbf{f}$,
    linearity and Leibniz product rules, real and complex Koopman eigenfunction exponential
    evolution $\phi(\mathbf{x}(t)) = e^{\lambda(t - t_0)}\phi(\mathbf{x}(t_0))$, multivariate
    orthonormal Legendre basis functions on $[-1, 1]^d$, Galerkin Koopman matrices and exactness on
    Koopman-invariant subspaces, real and complex left-eigenvector diagonalization $P K = \Lambda P$,
    and the Fréchet-derivative state transition matrix (STM).
  - Geocentric spherical coordinates and conjugate momenta, the $J_2$-perturbed Keplerian
    Hamiltonian $\mathcal{H}$, reduction to `TauCeti.centralForceHamiltonian` at $J_2 = 0$,
    equivalence with Cartesian two-body orbits (`TauCeti.stdSymplecticForm`) and Runge–Lenz
    conservation (`TauCeti.rungeLenz`), the eight Arnas–Linares orbital elements $(\Lambda, \eta, s,
    \gamma, \kappa, \beta, \chi, \rho)$, exact round-trip inverse transformations, algebraic
    invariants $s^2 + \gamma^2 + \rho^2 = 1$ and $\chi(s^2 + \gamma^2) = \rho\kappa^3$, and the
    $J_2$-perturbed Hamilton vector field of total polynomial degree at most $7$.
  - Unperturbed ($J_2 = 0$) linear oscillator dynamics, semiflow and $2\pi N$-periodicity in true
    anomaly, exact complex Koopman eigenfunctions $\Lambda \pm i\eta$ and $s \pm i\gamma$, Section 2
    complex STM instantiation on `unperturbedSystemMatrix`, chart-local trajectory equivalence
    (`toArnasLinares_eq_unperturbedOrbitalFlow_of_isSphericalJ2HamiltonTraj_zero_on`), and the
    Kepler conic radial law $r(\theta) = p / (1 + (\Lambda_0/\kappa_0) \cos\theta -
    (\eta_0/\kappa_0)\sin\theta)$.
  - True anomaly deviation $\Delta\theta = \arccos((\mathbf{r}_0 \cdot \mathbf{r}_f) / (\|\mathbf{r}_0\|
    \|\mathbf{r}_f\|))$, multi-revolution transfer angle $\Delta\theta_N = \Delta\theta + 2\pi N$,
    semi-major axis, specific orbital energy $E = -\mu / (2a)$, orbital period $T = 2\pi\sqrt{a^3/\mu}$,
    exact vis-viva equivalence, elliptical orbit characterization, conservation of specific energy along
    two-body Cartesian trajectories, the minimum-energy transfer bound for elliptical Lambert transfer
    velocities (proved via `TauCeti.rungeLenz`) and focus sharpness, multi-revolution Koopman matching,
    and quantitative geometric/energy verification for Curtis Example 5.2.
- **Outside scope**:
  - Numerical Levenberg–Marquardt root-finding iterations, floating-point Adams–Bashforth–Moulton
    trajectory propagation benchmarks, and plotted trajectory figures reported in Sections 4–5.

## Formalization Notes

- **Section 3, Eq. (24) (`main.tex:292`, `arXiv:2212.01390v1`)**:
  In Eq. (22), $\chi = \rho\kappa^3 / (s^2 + \gamma^2)$ where $\rho = p_\lambda / p_\theta$,
  $\kappa = \sqrt{\mu R_\oplus} / p_\theta$, $s = \sin(\varphi)$, and
  $\gamma = (p_\varphi / p_\theta)\cos(\varphi)$ satisfy $s^2 + \gamma^2 + \rho^2 = 1$.
  Differentiating $\chi(s^2 + \gamma^2) = \rho\kappa^3$ with respect to true anomaly $\theta$ along
  the remaining equations of Eq. (24) gives
  $$\frac{d}{d\theta}(\rho\kappa^3) = 12 J_2 s \gamma \rho \kappa^6 (\Lambda + \kappa), \qquad \frac{d}{d\theta}(s^2 + \gamma^2) = -6 J_2 s \gamma \rho^2 \kappa^3 (\Lambda + \kappa),$$
  so the quotient rule gives
  $$\frac{d\chi}{d\theta} = 12 J_2 s \gamma \chi \kappa^3 (\Lambda + \kappa) + 6 J_2 s \gamma \rho \chi^2 (\Lambda + \kappa).$$
  In `main.tex:292`, the factor $\gamma$ is omitted from the second term, written as
  $6 J_2 s \rho \chi^2 (\Lambda + \kappa)$.
  - `Papers.arxiv_2212_01390.j2OrbitalVectorField` faithfully records Eq. (24) as printed in
    `main.tex`, while `Papers.arxiv_2212_01390.j2OrbitalVectorFieldRepaired` supplies the
    repaired vector field with the factor $\gamma$ restored.
  - `Papers.arxiv_2212_01390.j2_lieDeriv_chi_relation` computes the exact residual
    $6 J_2 s \rho^2 \kappa^3 \chi (\Lambda + \kappa)(1 - \gamma)$ along `j2OrbitalVectorField`.
  - `Papers.arxiv_2212_01390.j2_eq25_chi_counterexample` and
    `Papers.arxiv_2212_01390.j2_eq25_chi_physical_counterexample` exhibit concrete non-degenerate
    algebraic and physical `SphericalState` counterexamples on the constraint manifold where the
    Lie derivative of $\chi(s^2 + \gamma^2) - \rho\kappa^3$ along Eq. (24) is $3\sqrt{3}/2 \ne 0$.
  - `Papers.arxiv_2212_01390.j2_repaired_lieDeriv_chi_relation` and
    `Papers.arxiv_2212_01390.hasDerivAt_toArnasLinares_chi` prove that the repaired vector field
    vanishes on the constraint manifold and matches the true time derivative along
    `IsSphericalJ2HamiltonTraj`.
- **Chart domain for $\beta$ (`toArnasLinares`)**: The arcsine expression for $\beta$ in Eq. (22)
  uses $\sqrt{p_\lambda^2 / (p_\theta^2 - p_\lambda^2)}$, matching the ascending-node longitude
  rate $d\beta/d\theta$ in Eq. (24) on the positive-momentum chart ($p_\varphi > 0$, $p_\lambda > 0$,
  $|p_\lambda| < p_\theta$); accordingly, `hasDerivAt_toArnasLinares_beta` and
  `toArnasLinares_eq_unperturbedOrbitalFlow_of_isSphericalJ2HamiltonTraj_zero_on` are stated on
  this local chart (witnessed by `inclinedCircularSphericalTraj`).

## Module Structure

| Module | Paper Section | Contents |
| :--- | :--- | :--- |
| `Papers/arxiv_2212_01390.lean` | Umbrella | Re-exports all formalization modules |
| `Papers/arxiv_2212_01390/Defs.lean` | Sections 2–5 | Shared spherical/orbital-element carriers, transformations, ODE predicates, and orbital energy/period quantities |
| `Papers/arxiv_2212_01390/KoopmanGalerkin.lean` | Section 2 (Eqs. (1)–(19)) | Infinitesimal Koopman generator, eigenfunction evolution, orthonormal Legendre Galerkin matrix, real/complex similarity diagonalization, and STM |
| `Papers/arxiv_2212_01390/SphericalHamiltonian.lean` | Section 3 (Eqs. (20)–(21), (23)) | Spherical $J_2$ Hamiltonian, canonical equations, `TauCeti` central-force/Runge–Lenz bridges, and equatorial/inclined circular orbits |
| `Papers/arxiv_2212_01390/OrbitalElements.lean` | Sections 3 & 3.2 (Eqs. (22), (24)) | Arnas–Linares orbital elements, inverse maps, algebraic invariants, $J_2$ vector field, Eq. (24) counterexample/repair, and degree-7 polynomial bound |
| `Papers/arxiv_2212_01390/TwoBodyKoopman.lean` | Sections 2 & 3.1 | Unperturbed two-body linear flow, semiflow and $2\pi N$-periodicity, complex Koopman eigenfunctions, Section 2 complex STM bridge, and Kepler conic equation |
| `Papers/arxiv_2212_01390/LambertProblem.lean` | Sections 4 & 5 (Eqs. (25)–(27)) | True anomaly deviation, multi-revolution angles, specific energy, vis-viva theorem, energy conservation, Runge–Lenz minimum-energy transfer bound, and Curtis Example 5.2 |

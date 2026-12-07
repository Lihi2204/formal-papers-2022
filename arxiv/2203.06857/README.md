# System of Kinematical Conservation Laws (KCL): A Review Article (`arXiv:2203.06857v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All notes below refer exclusively to the compiled source `KCL_review_article.tex` (up to `\end{document}`) of K. R. Arun and Phoolan Prasad, *System of Kinematical Conservation Laws (KCL): A Review Article* (`arXiv:2203.06857v1`).

### 1. Sign in the Two-Dimensional Ray-Angle Evolution Equation (Section 5, Equation (5.12))

- **Source location**: `KCL_review_article.tex`, lines 281–284.
- **Printed statement**:
  $$\frac{d\theta}{dt} = \left(-\sin\theta \frac{\partial}{\partial x} + \cos\theta \frac{\partial}{\partial y}\right) m.$$
- **Note**: Using $n_1 = \cos\theta$ and $n_2 = \sin\theta$, differentiating along a ray gives $\frac{dn_1}{dt} = -\sin\theta\,\frac{d\theta}{dt}$, while Equation (5.11) yields $\frac{dn_1}{dt} = \sin\theta\left(-\sin\theta\,m_x + \cos\theta\,m_y\right)$. Cancelling $\sin\theta$ introduces a minus sign:
  $$\frac{d\theta}{dt} = -\left(-\sin\theta \frac{\partial}{\partial x} + \cos\theta \frac{\partial}{\partial y}\right) m,$$
  which agrees with Equation (5.17), $\theta_t = -\frac{1}{g} m_\xi$.
- **Lean counterexample & amended theorem**:
  - Counterexample: `Papers.arxiv_2203_06857.planarEikonal_printed_eq_5_12_counterexample` (`Papers/arxiv_2203_06857/PlanarKCL.lean`), constructed on the smooth rotating planar wavefront $\varphi(x, y, t) = x\cos t - y\sin t$ with positive normal speed $m(x, y, t) = x\sin t + y\cos t > 0$ along the ray $X(t) = (2\sin t, 2\cos t)$ with angle $\theta(t) = -t$.
  - Amended statement: `Papers.arxiv_2203_06857.planarEikonal_hasDerivAt_angle_along_ray` (`Papers/arxiv_2203_06857/PlanarKCL.lean`).

### 2. Boundary Flux Sign in the Two-Dimensional Integral KCL (Section 6, Equation (6.1))

- **Source location**: `KCL_review_article.tex`, lines 326–329.
- **Printed statement**:
  $$\frac{d}{dt} \int_{\xi_\ell}^{\xi_r}(-g\sin\theta, g\cos\theta)(\xi,t)\,d\xi = \{(m\cos\theta, m\sin\theta)\}(\xi_\ell,t) - \{(m\cos\theta, m\sin\theta)\}(\xi_r,t)$$
  (with `\xi_ell` printed in the lower limit).
- **Note**: By the fundamental theorem of calculus on $[\xi_\ell, \xi_r]$, equivalence with the differential 2-D KCL system $(g\sin\theta)_t + (m\cos\theta)_\xi = 0$ and $(g\cos\theta)_t - (m\sin\theta)_\xi = 0$ in Equations (6.2)–(6.3) requires the opposite sign on the boundary flux difference:
  $$\frac{d}{dt} \int_{\xi_\ell}^{\xi_r}(-g\sin\theta, g\cos\theta)(\xi,t)\,d\xi = (m\cos\theta, m\sin\theta)(\xi_r,t) - (m\cos\theta, m\sin\theta)(\xi_\ell,t).$$
- **Lean counterexample & amended theorem**:
  - Counterexample: `Papers.arxiv_2203_06857.kcl2D_printed_eq_6_1_sign_counterexample` (`Papers/arxiv_2203_06857/PlanarKCL.lean`), evaluated on the smooth expanding circle $g(\xi, t) = 1 + t$, $\theta(\xi, t) = \xi$, $m(\xi, t) = 1$ over $[\xi_\ell, \xi_r] = [0, \pi / 2]$ at $t = 0$.
  - Amended definition and equivalence: `Papers.arxiv_2203_06857.SatisfiesKCL2DIntegralOn` and `Papers.arxiv_2203_06857.satisfiesKCL2DIntegralOn_iff_kcl2D` (`Papers/arxiv_2203_06857/PlanarKCL.lean`).

### 3. Boundary Flux Sign and Tangent-Vector Notation in the Three-Dimensional Integral KCL (Section 8, Equations (8.5)–(8.6))

- **Source location**: `KCL_review_article.tex`, lines 406–413.
- **Printed statement**:
  $$\frac{d}{dt} \int_{\xi_{1,\ell}}^{\xi_{1,r}} g_1(\xi_1,\xi_2,t)\mathbf{u}_1(\xi_1,\xi_2,t)\,d\xi_1 = m(\xi_{1,\ell},\xi_2,t)\mathbf{n}(\xi_{1,\ell},\xi_2,t) - m(\xi_{1,r},\xi_2,t)\mathbf{n}(\xi_{1,r},\xi_2,t),$$
  $$\frac{d}{dt} \int_{\xi_{2,\ell}}^{\xi_{2,r}} g_2(\xi_1,\xi_2,t)\mathbf{u}_2(\xi_1,\xi_2,t)\,d\xi_2 = m(\xi_1,\xi_{2,\ell},t)\mathbf{n}(\xi_1,\xi_{2,\ell},t) - m(\xi_1,\xi_{2,r},t)\mathbf{n}(\xi_1,\xi_{2,r},t).$$
- **Note**: In consistency with the symbolic differential 3-D KCL system $(g_1\mathbf{u})_t - (m\mathbf{n})_{\xi_1} = 0$ and $(g_2\mathbf{v})_t - (m\mathbf{n})_{\xi_2} = 0$ in Equation (8.7), the unit tangent vectors are $\mathbf{u}, \mathbf{v}$ (rather than $\mathbf{u}_1, \mathbf{u}_2$) and the boundary flux differences have the opposite sign:
  $$\frac{d}{dt} \int_{\xi_{1,\ell}}^{\xi_{1,r}} g_1(\xi_1,\xi_2,t)\mathbf{u}(\xi_1,\xi_2,t)\,d\xi_1 = (m\mathbf{n})(\xi_{1,r},\xi_2,t) - (m\mathbf{n})(\xi_{1,\ell},\xi_2,t),$$
  $$\frac{d}{dt} \int_{\xi_{2,\ell}}^{\xi_{2,r}} g_2(\xi_1,\xi_2,t)\mathbf{v}(\xi_1,\xi_2,t)\,d\xi_2 = (m\mathbf{n})(\xi_1,\xi_{2,r},t) - (m\mathbf{n})(\xi_1,\xi_{2,\ell},t).$$
- **Lean counterexample & amended theorem**:
  - Counterexample: `Papers.arxiv_2203_06857.kcl3D_printed_eq_8_5_8_6_sign_counterexample` (`Papers/arxiv_2203_06857/SpatialKCL.lean`), evaluated on the smooth expanding sphere $g_1(\xi_1, \xi_2, t) = 1 + t$, $g_2(\xi_1, \xi_2, t) = (1 + t)\sin\xi_1$, $m(\xi_1, \xi_2, t) = 1$ over $\xi_1 \in [\pi/4, \pi/2]$ at $\xi_2 = 0, t = 0$.
  - Amended definition and equivalence: `Papers.arxiv_2203_06857.SatisfiesKCL3DIntegralOn` and `Papers.arxiv_2203_06857.satisfiesKCL3DIntegralOn_iff_kcl3D` (`Papers/arxiv_2203_06857/SpatialKCL.lean`).

### 4. Explicit Domain, Positivity, Injectivity, and Solenoidal Hypotheses (Sections 7–8)

- **Source location**: `KCL_review_article.tex`, Section 5 (above Eq. (5.6), line 239; lines 256, 312), Section 7 (lines 343–364), and Section 8 (lines 398, 402, 421, 444–448).
- **Note**: The source text states that there is a one-to-one mapping between $\mathcal{D}_p$ and $\mathcal{D}_r$, treats $g, g_1, g_2, m$ as positive ray/arc-length metrics, and works with smooth wavefront evolutions $\Omega_t$. In the Lean formalization (`planarKCL_eikonal_and_ray_of_injOn`, `kcl3D_and_solenoidal_iff_exists_spatialRayCoordMap`, and `spatialKCL_eikonal_and_ray_of_injOn`), these standard assumptions are stated explicitly:
  - openness/convexity of the ray-coordinate domain $\mathcal{D}_r$, $C^1$ regularity of the scalar/frame fields, and $C^2$ regularity of the ray-coordinate map $X$;
  - metric positivity ($g > 0$ in 2-D, $g_1 > 0, g_2 > 0$ in 3-D, and $m > 0$) together with global injectivity (`InjOn X Dr`) to ensure invertibility of the Jacobian and a single-valued inverse $\Psi$ / arrival-time function $T(x) = (\Psi(x))_t$;
  - in 3-D, exactness of the differential form $d\mathbf{x} = (g_1\mathbf{u})\,d\xi_1 + (g_2\mathbf{v})\,d\xi_2 + (m\mathbf{n})\,dt$ holds if and only if both the 3-D KCL (Eq. (8.7)) and the geometrical solenoidal constraint (Eq. (8.9)) hold (`kcl3D_and_solenoidal_iff_exists_spatialRayCoordMap`), while `kcl3D_geometricalSolenoidal_of_init` proves that imposing Eq. (8.9) at $t = 0$ suffices for it to persist across all $t$.

### 5. Compiled Equation and Theorem Numbering Notes

- In `KCL_review_article.tex`, Section 4 skips four equation-label indices between `(4.3)` and the Euler equations labeled `4.8`–`4.13`, so the compiled manuscript numbers those equations as Eqs. (4.4)–(4.9). Similarly, in Section 7 the equation labeled `6.7` compiles as Eq. (7.1), and Section 7's equivalence result is formatted as an unnumbered section-heading theorem rather than a numbered theorem environment (whereas Section 8's equivalence result is `Theorem 8.1`).

## Source & Attribution

- **Title**: *System of Kinematical Conservation Laws (KCL) A Review Article*
- **Author(s)**: K. R. Arun, Phoolan Prasad
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2203.06857 (`arXiv:2203.06857v1`); arXiv math.AP (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This formalization covers the mathematical definitions, equivalences, entropy well-posedness and shock admissibility theorems, and geometric ray/KCL constructions in Sections 2–9 of K. R. Arun and Phoolan Prasad, *System of Kinematical Conservation Laws (KCL): A Review Article* (`arXiv:2203.06857v1`), proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Sections 2–3 (Scalar conservation laws, entropy solutions, and Rankine–Hugoniot shocks)**:
  - Integral mass balance, conservative continuity PDE, Euler's continuity equation, their equivalences under $C^1$ regularity, and an explicit positive-density non-uniqueness witness demonstrating system incompleteness (`Eqs. (2.1)–(2.3)`).
  - Scalar integral conservation balance, conservative and quasilinear/characteristic-speed PDEs, Leibniz and Rankine–Hugoniot jump relations across moving discontinuity curves, Lax shock admissibility, and global existence and time-slice $L^1_{\mathrm{loc}}$ / a.e. uniqueness for $L^\infty$ initial data (`Eqs. (3.1)–(3.5)`, `Definitions 3.1–3.3`, `Theorem 3.4`).
- **Section 4 (One-dimensional systems of conservation laws and polytropic Euler gasdynamics)**:
  - Integral conservation balance, divergence-form PDE, and Jacobian quasilinear PDE on `EuclideanSpace ℝ (Fin n)` with invertible state Jacobian (`Eqs. (4.1)–(4.3)`).
  - Primitive polytropic Euler equations $(\rho, q, p)$, quasilinear matrix representation, sound speed $a = \sqrt{\gamma p / \rho}$, exact characteristic polynomial $(X - (q - a))(X - q)(X - (q + a))$ and eigenvectors, forward-facing $3$-shock supersonic/subsonic speed inequalities, and strict specific entropy increase across Rankine–Hugoniot normal shocks (`Eqs. (4.4)–(4.9)`).
- **Sections 5–7 (Planar isotropic ray coordinates and 2-D KCL)**:
  - Planar level-set eikonal equation $\varphi_t + m\|\nabla\varphi\| = 0$, ray material derivative, tangential operator, and characteristic ray ODEs (`Eqs. (5.1)–(5.17)`).
  - Conserved tangential density $(-g\sin\theta, g\cos\theta)$ and ray-velocity flux $(m\cos\theta, m\sin\theta)$, integral and differential 2-D KCL, and local equivalence between 2-D KCL and the eikonal/ray system (`Eqs. (6.1)–(6.3)`, `Eqs. (7.1)–(7.2)`, Section 7 equivalence theorem).
- **Section 8 (Spatial isotropic ray coordinates and 3-D KCL)**:
  - Three-dimensional level-set eikonal equation and characteristic ray ODEs with surface tangential gradient $\mathbf{L} = \nabla - \mathbf{n}\langle\mathbf{n}, \nabla\rangle$ (`Eqs. (8.1)–(8.3)`).
  - Three-dimensional ray coordinates, unit normal $\mathbf{n} = (\mathbf{u} \times \mathbf{v}) / \|\mathbf{u} \times \mathbf{v}\|$, conserved density vectors $g_1 \mathbf{u}$ and $g_2 \mathbf{v}$ with ray-velocity flux $m \mathbf{n}$, integral and differential 3-D KCL, geometrical solenoidal constraint $(g_2 \mathbf{v})_{\xi_1} - (g_1 \mathbf{u})_{\xi_2} = 0$ and its automatic preservation in time, and local equivalence between 3-D KCL plus the solenoidal constraint and the 3-D eikonal/ray system (`Eqs. (8.4)–(8.9)`, `Theorem 8.1`).
- **Section 9 (Applications: concave-wedge linear caustics and periodic initial shock fronts)**:
  - Concave-wedge initial wavefront and exact caustic ray-crossing witness under linear constant-speed ray evolution (`Section 9.1`, `Figures 1 & 4`).
  - Two-dimensional sinusoidal periodic initial shock front $x_0(y) = 0.2 - 0.2\cos(\pi y / 2)$ and three-dimensional periodic smooth-pulse initial shock front $x_{3,0}(x_1, x_2) = \kappa(2 - \cos(\pi x_1 / a) - \cos(\pi x_2 / b))$ ($\kappa = 0.1, a = b = 2$) with uniform initial Mach number $M_0 = 1.2$, including periodicity, reflection symmetries, smoothness, and amplitude bounds (`Eqs. (9.1)–(9.2)`). Numerical visualizations reproduced from earlier articles in Figures 4–7 are outside the formalization scope.

## Section-to-Module Map

| Source Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sections 2–3 (`Eqs. (2.1)–(3.5)`) | `Papers/arxiv_2203_06857/ScalarBalanceAndShocks.lean` | `SatisfiesFluidMassBalanceOn`, `satisfiesFluidMassBalanceOn_iff_euler`, `exists_distinct_fluidMassBalance_same_init`, `SatisfiesScalarIntegralBalanceOn`, `satisfiesScalarIntegralBalanceOn_iff_pde`, `SatisfiesLaxShockEntropy`, `SatisfiesScalarJumpRelation`, `IsScalarShockAt`, `hasDerivAt_scalarIntegral_iff_jumpRelation` |
| Section 3 (`Theorem 3.4`) | `Papers/arxiv_2203_06857/ScalarEntropyWellPosedness.lean` | `SatisfiesGenKruzkovEntropyOn`, `IsGenKruzkovEntropySolution`, `scalarConservation_ivp_exists_unique`, `isScalarShockAt_of_isGenKruzkovEntropySolution_piecewiseC1` |
| Section 4 (`Eqs. (4.1)–(4.9)`) | `Papers/arxiv_2203_06857/ScalarAndSystemLaws.lean` | `SatisfiesSystemIntegralBalanceOn`, `satisfiesSystemIntegralBalanceOn_iff_pde`, `satisfiesSystemConservationPDEOn_iff_quasilinear`, `polytropicEulerState`, `polytropicEulerMatrix`, `charpoly_polytropicEulerMatrix`, `IsForwardFacingThreeShock`, `polytropicNormalShock_forwardFacing_and_entropy` |
| Sections 5–7 (`Eqs. (5.1)–(7.2)`, Section 7) | `Papers/arxiv_2203_06857/PlanarKCL.lean` | `SatisfiesPlanarEikonalOn`, `planarEikonal_hasDerivAt_angle_along_ray`, `IsPlanarRayCoordMapOn`, `planarRayCoord_diffKCL`, `SatisfiesKCL2DOn`, `SatisfiesKCL2DIntegralOn`, `satisfiesKCL2DIntegralOn_iff_kcl2D`, `kcl2D_iff_exists_planarRayCoordMap`, `planarKCL_eikonal_and_ray_of_injOn` |
| Section 8 (`Eqs. (8.1)–(8.9)`, `Theorem 8.1`) | `Papers/arxiv_2203_06857/SpatialKCL.lean` | `SatisfiesSpatialEikonalOn`, `spatialEikonal_hasDerivAt_normal_along_ray`, `IsSpatialRayCoordMapOn`, `SatisfiesKCL3DOn`, `SatisfiesKCL3DIntegralOn`, `satisfiesKCL3DIntegralOn_iff_kcl3D`, `SatisfiesGeometricalSolenoidalOn`, `kcl3D_geometricalSolenoidal_of_init`, `kcl3D_and_solenoidal_iff_exists_spatialRayCoordMap`, `spatialKCL_eikonal_and_ray_of_injOn` |
| Section 9 (`Eqs. (9.1)–(9.2)`) | `Papers/arxiv_2203_06857/PeriodicShockFronts.lean` | `concaveWedgeInitialCurve`, `concaveWedgeLinearRayMap_caustic_overlap`, `planarPeriodicShockInitial`, `planarPeriodicShockMach`, `spatialPeriodicShockInitial`, `spatialPeriodicShockMach` |

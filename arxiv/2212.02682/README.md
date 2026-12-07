# A New Locally Divergence-Free Path-Conservative Central-Upwind Scheme for Ideal and Shallow Water Magnetohydrodynamics

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, PDE systems, eigenstructure, exact
nonconservative cell and path quadratures, discrete and continuous local divergence-free invariance
theorems, benchmark initial-boundary configurations, and formalization notes counterexamples from
`arXiv:2212.02682v1`, proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

This file records four displayed-equation discrepancies identified during the Lean 4 formalization
of Alina Chertock, Alexander Kurganov, Michael Redle, and Kailiang Wu, *"A New Locally
Divergence-Free Path-Conservative Central-Upwind Scheme for Ideal and Shallow Water
Magnetohydrodynamics"*, `arXiv:2212.02682v1` (DOI: `10.1137/22m1539009`, *SIAM Journal on
Scientific Computing*, 2024). All counterexamples are verified under standard Lean axioms in
`Papers/arxiv_2212_02682/Counterexamples.lean` on physical states and meshes satisfying the
standing positivity and divergence-free assumptions of the paper.

---

### 1. Subscript on the Synchronized $y$-Slope in Equations (2.14) and (2.16) (`arXiv:2212.02682v1`)

- **Source location**: `main.tex`, Section 2.2.1, Equation (2.14) (line 473) and Equation (2.16)
  (line 491) in `arXiv:2212.02682v1`.
- **Note**: Equations (2.14) and (2.16) print the second synchronized magnetic slope
  assignment as $((b_1)_y)_{j,k} = \bar B_{j,k}$ and $((b_1)_y)_{j,k} = \sigma_{j,k} \bar B_{j,k}$
  (component $b_1$, index `4 : Fin 10`), rather than $((b_2)_y)_{j,k} = \sigma_{j,k} \bar B_{j,k}$
  (component $b_2$, index `5 : Fin 10`). Under the printed assignment, $((b_2)_y)_{j,k}$ falls back
  to the unsynchronized generalized minmod limiter (2.12), which does not sum to zero with
  $((b_1)_x)_{j,k} = \sigma_{j,k} \bar A_{j,k}$ when $\bar A_{j,k} + \bar B_{j,k} = 0$, violating
  the discrete local divergence-free identity $((b_1)_x)_{j,k} + ((b_2)_y)_{j,k} = 0$ stated on
  line 471 and in Theorem 2.2 (Equation (2.21)). Note that Equation (2.12) (line 455, $i \ne 6$),
  the surrounding prose (lines 469–471), the quadrature formulas (line 654), and the proof of
  Theorem 2.2 all use $((b_2)_y)_{j,k}$.
- **Counterexample**:
  `Papers.arxiv_2212_02682.exists_divFree_violation_of_literal_eq220f_subscript`
  (`Papers/arxiv_2212_02682/Counterexamples.lean`) constructs a periodic conservative grid state on
  `ZMod 4 × ZMod 4` with $\gamma = 5/3$, $\theta = 13/10$, $\Delta x = \Delta y = 1$, strictly
  positive density $\rho > 0$, strictly positive pressure $p > 0$, and $\bar A_{j,k} + \bar B_{j,k}
  = 0$ everywhere for which $((b_1)_x)_{1,1} + ((b_2)_y)_{1,1} \ne 0$ under `literalEq220fSlopeY`.
- **Formalized statement**: `idealMHDSlopeY` (`Papers/arxiv_2212_02682/IdealMHDReconstruction.lean`)
  assigns $\sigma_{j,k} \bar B_{j,k}$ to component `5` ($b_2$), and
  `idealMHDSlopeX_four_add_idealMHDSlopeY_five_eq_zero` together with Theorem 2.2
  (`idealMHD_ode_divFree_of_speed_bound`, `idealMHD_ode_divFree_finite_of_speed_bound`, and
  `idealMHD_shuOsherRK3Step_mem_divFreeSubmodule` in `Papers/arxiv_2212_02682/IdealMHDPCCU.lean`)
  establish $((b_1)_x)_{j,k} + ((b_2)_y)_{j,k} = 0$.

---

### 2. Normal Magnetic Field Component in the $y$-Direction Fast Magneto-Acoustic Speed (`arXiv:2212.02682v1`)

- **Source location**: `main.tex`, Section 2.2.2, unnumbered displayed equation on lines 588–591
  (specifically line 590) in `arXiv:2212.02682v1`.
- **Note**: In the formula for the squared $y$-directional fast magneto-acoustic speed
  $(c^{\mathrm{N(S)}}_{j,k})^2$, the discriminant inside the square root is printed with
  $-4 \gamma p^{\mathrm{N(S)}}_{j,k} ((b_1)^{\mathrm{N(S)}}_{j,k})^2$ instead of the $y$-normal
  magnetic component $-4 \gamma p^{\mathrm{N(S)}}_{j,k} ((b_2)^{\mathrm{N(S)}}_{j,k})^2$. When
  $|b_1| > |b_2|$ on a state with $\rho > 0$ and $p > 0$, the printed formula strictly
  underestimates the true $y$-directional fast magneto-acoustic speed $c_y$, so the resulting
  one-sided interface speed $s^+_{j,k+1/2}$ fails to enclose $v + c_y$ on a uniform resting state
  and breaks $x \leftrightarrow y$ rotational symmetry with $(c^{\mathrm{E(W)}}_{j,k})^2$.
- **Counterexample**:
  `Papers.arxiv_2212_02682.exists_strict_underestimate_of_literal_line590_speed`
  (`Papers/arxiv_2212_02682/Counterexamples.lean`) exhibits the resting state
  $(\rho, u, v, w, b_1, b_2, b_3, p) = (1, 0, 0, 0, 1, 0, 0, 1)$ at $\gamma = 5/3$, proving
  `literalLine590FastSpeedY (5 / 3) W < idealMHDFastSpeedY (5 / 3) W`, strict failure of interface
  wave-speed enclosure at `(W, W)`, and failure of $(b_1, b_2)$-swap symmetry.
- **Formalized statement**: `idealMHDFastSpeedY` (`Papers/arxiv_2212_02682/IdealMHDSpeeds.lean`)
  evaluates `idealMHDFastSpeedSq` with normal component `W 5` ($b_2$), satisfying exact swap
  symmetry `idealMHDFastSpeedX_swap` and `idealMHDFastSpeedY_swap` as well as strict one-sided
  speed separation `idealMHDSpeedYMinus_lt_idealMHDSpeedYPlus`.

---

### 3. Reversed Induction-Flux Signs in Equation (3.1) (`arXiv:2212.02682v1`)

- **Source location**: `main.tex`, Section 3.1, Equation (3.1) (lines 872–873) in `arXiv:2212.02682v1`.
- **Note**: The fourth and fifth equations of (3.1) are printed as
  $(ha)_t + (hbu - hav)_y = -u[(ha)_x + (hb)_y]$ and
  $(hb)_t + (hav - hbu)_x = -v[(ha)_x + (hb)_y]$, which reverses the sign of the induction flux
  $hav - hbu$ relative to the vector form (3.4) (lines 910 and 920:
  $F_5 = hbu - hav$ and $G_4 = hav - hbu$), the differentiated $(A, B)$ system (3.3)
  (lines 894–895), the 2D ideal MHD system (2.7), and the quasilinear matrices
  in Section 3.2.2. Under the printed signs in (3.1), smooth divergence-free
  traveling Alfvén-wave solutions of (3.4) fail (3.1), and the $5 \times 5$ $x$-directional
  quasilinear matrix acquires the factor $\mu^2 - u^2 + a^2$ instead of $(\mu - u)^2 - a^2$,
  losing real Alfvén eigenvalues whenever $|u| < |a|$.
- **Verified counterexamples**:
  `Papers.arxiv_2212_02682.exists_smooth_divFree_refuting_literal_eq31` and
  `Papers.arxiv_2212_02682.literalEq31QuasilinearMatrixX_char_det`
  (`Papers/arxiv_2212_02682/Counterexamples.lean`) prove that a $C^2$ positive-depth
  divergence-free solution of (3.4) refutes `IsLiteralEq31SWMHD` and that the characteristic
  determinant of `literalEq31QuasilinearMatrixX` replaces $(\mu - u)^2 - a^2$ by
  $\mu^2 - u^2 + a^2$ (having no real Alfvén roots whenever $|u| < |a|$).
- **Formalized statement**: `IsClassicalGodunovPowellSWMHD` and `IsClassicalConservativeSWMHD`
  (`Papers/arxiv_2212_02682/ShallowWaterMHDPDE.lean`) use $(hav - hbu)_y$ and $(hbu - hav)_x$,
  proved equivalent to the 7-component vector system (3.4) on $C^2$ positive-depth fields in
  `isClassicalVectorSWMHD_iff_godunovPowell` and shown to have all five real eigenvalues
  $u, u \pm a, u \pm \sqrt{a^2 + gh}$ in `swmhdQuasilinearMatrixX_char_det`
  (`Papers/arxiv_2212_02682/ShallowWaterMHDEigenstructure.lean`).

---

### 4. Duplicated Gravity Factor in $F_2(\bm U)$ in Equation (3.4) (`arXiv:2212.02682v1`)

- **Source location**: `main.tex`, Section 3.1, Equation (3.4) (line 910) in `arXiv:2212.02682v1`.
- **Note**: The second component of $\bm F(\bm U)$ on line 910 is printed as
  $hu^2 + \frac{g}{2} g h^2 - ha^2$ (i.e., $\frac{1}{2} g^2 h^2$), whereas the $hu$-momentum
  equation in (3.1) (line 870) and the symmetric $hv$-momentum flux $G_3(\bm U)$ on line 920
  both have hydrostatic pressure $\frac{g}{2} h^2$, and Section 3.2.2 (lines 976–978) specifies
  estimating the directional speeds from the eigenvalues of
  $\frac{\partial \bm F}{\partial \bm U} - Q$ and $\frac{\partial \bm G}{\partial \bm U} - R$,
  yielding the $x$-directional magnetogravity wave speeds $u \pm \sqrt{a^2 + gh}$ on lines 982–985
  (and $y$-directional speeds $v \pm \sqrt{b^2 + gh}$ on lines 986–989). Whenever $g > 0$,
  $g \ne 1$, and $h > 0$, the printed term $\frac{g}{2} g h^2$ disagrees with (3.1), breaks
  $90^\circ$ rotational symmetry between $\bm F$ and $\bm G$, and shifts the $x$-directional
  magnetogravity eigenvalue from $u \pm \sqrt{a^2 + gh}$ to $u \pm \sqrt{a^2 + g^2 h}$.
- **Verified counterexamples**:
  `Papers.arxiv_2212_02682.literalLine910QuasilinearMatrixX_char_det` and
  `Papers.arxiv_2212_02682.exists_flux_and_eigenvalue_mismatch_of_literal_line910`
  (`Papers/arxiv_2212_02682/Counterexamples.lean`) prove flux disagreement, failure of rotational
  symmetry, and nonsingularity of $\mu I - (\partial \bm F_{\mathrm{lit}}/\partial \bm U - Q_5)$ at
  the paper's magnetogravity speed $\mu = u + \sqrt{a^2 + gh}$ for all $g > 0$, $g \ne 1$, and
  $h > 0$ (including standard gravity $g = 9.81$, $h = 1$).
- **Formalized statement**: `swmhdFluxX` (`Papers/arxiv_2212_02682/ShallowWaterMHDFlux.lean`) and
  `swmhdPhysFluxX` (`Papers/arxiv_2212_02682/ShallowWaterMHDEigenstructure.lean`) use
  $hu^2 + \frac{g}{2} h^2 - ha^2$, satisfying exact rotational symmetry `swmhdFluxY_eq_swapXY`
  and yielding the characteristic polynomial $(\mu - u)\bigl((\mu - u)^2 - a^2\bigr)\bigl((\mu - u)^2 - (a^2 + gh)\bigr)$
  in `swmhdQuasilinearMatrixX_char_det`.

## Source & Attribution

- **Title**: *A New Locally Divergence-Free Path-Conservative Central-Upwind Scheme for Ideal and Shallow Water Magnetohydrodynamics*
- **Author(s)**: Alina Chertock, Alexander Kurganov, Michael Redle, Kailiang Wu
- **Copyright**: Copyright © 2024 Alina Chertock, Alexander Kurganov, Michael Redle, Kailiang Wu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.02682 (`arXiv:2212.02682v1`); DOI: https://doi.org/10.1137/22m1539009; *SIAM Journal on Scientific Computing* (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Notes

All declarations in `Papers/arxiv_2212_02682/` live inside `namespace Papers.arxiv_2212_02682`,
exported via `Papers/arxiv_2212_02682.lean`, and depend only on standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero external megatheorem axioms or unproved hypotheses.
Reusable finite-volume building blocks (`minmod3`, `genMinmodSlope`, `syncDivFreeFactor`,
piecewise linear cell/segment reconstructions, affine-ratio logarithmic quadratures, `pccuRHS2D`,
`shuOsherRK3Step`, and finite-mesh Grönwall uniqueness) are built on upstream
`TauCeti.PDE` (`Vec3`, `Spacetime3`, `spatialDiv`, `vecCurl`, `crossProduct3D`),
`PaperLib.NumericalAnalysis.FiniteVolume.CentralUpwind` (`minmod3`, `genMinmodSlope`),
`PaperLib.NumericalAnalysis.FiniteVolume.RiemannSolver` (`hllFlux`, `hllStarFlux`),
`PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta` (`forwardEulerStep`, `shuOsherStages`),
`PaperLib.NumericalAnalysis.FiniteVolume.GeneralizedMinmod` ($\ell^\infty$ Lipschitz regularity
and `syncDivFreeFactor`), and `PaperLib.NumericalAnalysis.FiniteVolume.PathConservative`.

- **Continuous PDEs and augmented formulations (§2.1, §3.1)**: Formalizes the 3D conservative and
  Godunov–Powell ideal MHD systems on `Spacetime3`, equivalence under $\nabla \cdot \bm b = 0$,
  $C^2$ preservation of $\nabla \cdot \bm b = 0$ and Godunov–Powell divergence advection, the 2D
  10-component augmented ideal MHD system (Equations (2.6)–(2.7)) and 7-component augmented
  SWMHD system (Equation (3.4)), exact $C^2$ derivations of the $(A, B)$ evolution equations
  (Equations (2.5) and (3.3)), and smooth non-constant Alfvén-wave witnesses.
- **Primitive reconstruction, wave speeds, and exact nonconservative quadratures (§2.2.1–§2.2.3,
  §3.2.1–§3.2.3)**: Formalizes generalized minmod reconstruction, synchronized magnetic slope
  limiting, density/pressure/depth/energy positivity preservation, Remark 2.1 (concrete positive
  conservative states whose linear conservative reconstruction yields negative ideal-gas pressure),
  fast magneto-acoustic wave speeds, the exact $5 \times 5$ SWMHD quasilinear matrices
  $\partial \bm F/\partial \bm U - Q$ and $\partial \bm G/\partial \bm U - R$ with real eigenvalue
  factorizations and speed-enclosure bounds, exact polynomial quadratures for ideal MHD, and exact
  logarithmic cell and linear-path quadratures (with removable-singularity limits) for SWMHD. Note
  that in Section 3.2.3 (`main.tex` line 1043), the prose phrase `R(\bm U)\bm U_x` refers to the
  $y$-directional nonconservative term $R(\bm U)\bm U_y$ from Equation (3.4) and is formalized
  accordingly.
- **Theorem 2.2 and SWMHD local divergence-free invariance (§2.2.4, §3.2.3)**: Proves algebraic
  cancellation of components $(9, 10)$ of the ideal MHD PCCU right-hand side and components
  $(6, 7)$ of the SWMHD PCCU right-hand side on divergence-free states, linear-subspace invariance
  under Forward Euler, arbitrary convex Shu–Osher Runge–Kutta stages, and 3-stage 3rd-order SSP-RK
  time stepping, and continuous-time ODE local divergence-free invariance: on arbitrary 2D index
  groups under explicit uniform divergence-trajectory and wave-speed bounds
  (`idealMHD_ode_divFree_of_speed_bound`, `swmhd_ode_divFree_of_bounded`), and on finite 2D grids
  `[Finite ιx] [Finite ιy]`, where compactness removes the divergence-trajectory bound for ideal
  MHD (`idealMHD_ode_divFree_finite_of_speed_bound`, which still takes explicit uniform wave-speed
  bounds `hS`, `hspeedX`, `hspeedY`) and eliminates explicit wave-speed bounds altogether for SWMHD
  (`swmhd_ode_divFree_fintype`, assuming $0 \le \theta \le 2$ and positive depth $h_{j,k}(t) > 0$).
- **Numerical benchmarks (§2.3, §3.3)**: Formalizes the analytical initial data, periodic (`ZMod N`)
  and zero-order extrapolated finite-grid (`Fin Nx × Fin Ny`) boundary realizations, positivity,
  flux consistency, and discrete local divergence-free invariance across SSP-RK3 time steps for all
  seven benchmark configurations (Examples 1–4 for ideal MHD and Examples 5–7 for SWMHD; empirical
  error tables and contour plots are numerical simulation outputs rather than theorems). In Example
  3 (ideal MHD rotor, Section 2.3), the inner core velocity formula uses the standard Balsara–Spicer
  radius parameter $r_0 = 0.1$, which makes the piecewise radial profile continuous across $r = 0.1$
  (`rotorInitPrim_match_inner`).
- **Formalization notes (`## Formalization Notes`)**: Four displayed-equation discrepancies in `arXiv:2212.02682v1`
  are documented in `## Formalization Notes` with verified counterexamples in `Counterexamples.lean`.

## Section-to-Module Mapping

| Paper Section (`arXiv:2212.02682v1`) | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| §2.1 Governing Equations ((2.1)–(2.4)) | `Papers/arxiv_2212_02682/IdealMHD3D.lean` | `IsClassicalIdealMHD3D`, `IsClassicalGodunovPowellMHD3D`, `isClassicalGodunovPowellMHD3D_iff_idealMHD3D_of_divFree`, `spatialDiv_eq_zero_of_induction3D`, `deriv_spatialDiv_add_div_advection_eq_zero_of_godunovPowell3D` |
| §2.1 2D Augmented Ideal MHD ((2.5)–(2.6)) | `Papers/arxiv_2212_02682/IdealMHD2D.lean` | `idealMHDToPrim`, `idealMHDOfPrim`, `idealMHDFluxX`, `idealMHDFluxY`, `idealMHDNonconsQ`, `idealMHDNonconsR`, `augmented_induction_A_eq_zero`, `augmented_induction_B_eq_zero`, `augmented_induction_div_eq_zero` |
| §2.1 2D Augmented Vector Ideal MHD ((2.6)–(2.7)) & Planar Lifting | `Papers/arxiv_2212_02682/IdealMHD2DVector.lean` | `IsClassicalGodunovPowellIdealMHD2D`, `IsClassicalVectorIdealMHD`, `isClassicalVectorIdealMHD_iff_godunovPowell2D`, `isClassicalGodunovPowellMHD3D_of_planar`, `exists_nontrivial_isClassicalVectorIdealMHD`, `exists_nonzero_AB_isClassicalVectorIdealMHD` |
| §2.2.1 Piecewise Linear Reconstruction & Remark 2.1 | `Papers/arxiv_2212_02682/IdealMHDReconstruction.lean` | `idealMHDSyncSigma`, `idealMHDSlopeX`, `idealMHDSlopeY`, `idealMHDSlopeX_four_add_idealMHDSlopeY_five_eq_zero`, `idealMHDReconE_zero_pos`, `idealMHDConsReconE_seven_pos`, `exists_idealMHDPressure_consLinearRecon_neg` |
| §2.2.2 One-Sided Local Speeds of Propagation | `Papers/arxiv_2212_02682/IdealMHDSpeeds.lean` | `idealMHDFastDiscr_nonneg`, `idealMHDFastSpeedX`, `idealMHDFastSpeedY`, `idealMHDRoeVel_mem_Icc`, `idealMHDSpeedXMinus_lt_idealMHDSpeedXPlus`, `idealMHDSpeedYMinus_lt_idealMHDSpeedYPlus` |
| §2.2.3 Discretization of Nonconservative Products | `Papers/arxiv_2212_02682/IdealMHDQuadrature.lean` | `idealMHDCellNonconsX`, `idealMHDCellNonconsY`, `idealMHDPathNonconsX`, `idealMHDPathNonconsY`, `idealMHD_intervalIntegral_cellNonconsX`, `idealMHD_intervalIntegral_cellNonconsY`, `idealMHD_intervalIntegral_pathNonconsX`, `idealMHD_intervalIntegral_pathNonconsY`, `idealMHD_intervalIntegral_pathNonconsX_deriv`, `idealMHD_intervalIntegral_pathNonconsY_deriv` |
| §2.2 & §2.2.4 CU Fluxes & Semi-Discrete Scheme | `Papers/arxiv_2212_02682/IdealMHDScheme.lean` | `idealMHDCUFluxX`, `idealMHDCUFluxY`, `idealMHDPCCURHS`, `idealMHDPCCURHS_const`, `idealMHDPCCURHS_eight_add_nine_eq_zero` |
| §2.2.4 Theorem 2.2 (Local Divergence-Free Property) | `Papers/arxiv_2212_02682/IdealMHDPCCU.lean` | `idealMHD_forwardEulerStep_mem_divFreeSubmodule`, `idealMHD_shuOsherStages_mem_divFreeSubmodule`, `idealMHD_shuOsherRK3Step_mem_divFreeSubmodule`, `idealMHD_iterate_shuOsherRK3Step_divFree`, `idealMHD_ode_divFree_of_speed_bound`, `idealMHD_ode_divFree_finite_of_speed_bound` |
| §3.1 SWMHD Vector Fluxes & Rotational Symmetry | `Papers/arxiv_2212_02682/ShallowWaterMHDFlux.lean` | `swmhdToPrim`, `swmhdOfPrim`, `swmhdFluxX`, `swmhdFluxY`, `swmhdNonconsQ`, `swmhdNonconsR`, `swmhdFluxY_eq_swapXY`, `swmhdFluxX_eq_swapXY` |
| §3.1 SWMHD Governing & Augmented PDEs ((3.1)–(3.4)) | `Papers/arxiv_2212_02682/ShallowWaterMHDPDE.lean` | `IsClassicalGodunovPowellSWMHD`, `IsClassicalConservativeSWMHD`, `IsClassicalVectorSWMHD`, `augmentedDivEqA_of_induction`, `augmentedDivEqB_of_induction`, `isClassicalVectorSWMHD_iff_godunovPowell` |
| §3.2.2 SWMHD Eigenstructure & Speeds | `Papers/arxiv_2212_02682/ShallowWaterMHDEigenstructure.lean` | `swmhdQuasilinearMatrixX_eq_fderiv_sub`, `swmhdQuasilinearMatrixX_char_det`, `swmhdQuasilinearMatrixX_det_eq_zero_iff`, `swmhdQuasilinearMatrixX_eigenvalue_mem_Icc_left` |
| §3.2.1 & §3.2.3 SWMHD Reconstruction & Log Quadrature | `Papers/arxiv_2212_02682/ShallowWaterMHDQuadrature.lean` | `swmhdSlopeX_three_add_swmhdSlopeY_four_eq_zero`, `swmhdReconE_zero_pos`, `swmhdCellNonconsX_intervalIntegral`, `swmhdCellNonconsY_intervalIntegral`, `swmhdPathNonconsX_intervalIntegral`, `swmhdPathNonconsY_intervalIntegral`, `swmhdCellNonconsX_tendsto_zero`, `swmhdCellNonconsY_tendsto_zero`, `swmhdPathNonconsX_tendsto_self`, `swmhdPathNonconsY_tendsto_self` |
| §3.2.3 SWMHD PCCU Scheme & Divergence-Free Property | `Papers/arxiv_2212_02682/ShallowWaterMHDPCCU.lean` | `swmhdPCCURHS`, `swmhdPCCURHS_const`, `swmhdDivFreeSubmodule_shuOsherRK3Step_mem`, `swmhd_iterate_shuOsherRK3Step_divFree`, `swmhd_ode_divFree_of_bounded`, `swmhd_ode_divFree_fintype` |
| §2.3 & §3.3 Finite-Grid Extrapolated Operators | `Papers/arxiv_2212_02682/BenchmarkExtrapolation.lean` | `clampFin`, `extrapolateGrid2D`, `idealMHDPCCURHSExtrap`, `swmhdPCCURHSExtrap`, `idealMHD_extrap_iterate_shuOsherRK3Step_divFree`, `swmhd_extrap_iterate_shuOsherRK3Step_divFree` |
| §2.3 Ideal MHD Benchmarks (Examples 1–4) | `Papers/arxiv_2212_02682/IdealMHDBenchmarks.lean` | `brioWu_extrap_divFree_and_pos`, `orszagTangSample_divFree_and_flux`, `rotorInitPrim_match_inner`, `rotorSample_divFree_and_pos`, `blast_extrap_divFree_and_pressure` |
| §3.3 SWMHD Benchmarks (Examples 5–7) | `Papers/arxiv_2212_02682/ShallowWaterMHDBenchmarks.lean` | `swOrszagTangSample_divFree_and_quad`, `swRotor_extrap_divFree_and_quad`, `swExplosion_extrap_divFree_and_pos` |
| Formalization notes Counterexamples (`## Formalization Notes`) | `Papers/arxiv_2212_02682/Counterexamples.lean` | `exists_divFree_violation_of_literal_eq220f_subscript`, `exists_strict_underestimate_of_literal_line590_speed`, `exists_smooth_divFree_refuting_literal_eq31`, `literalEq31QuasilinearMatrixX_char_det`, `exists_flux_and_eigenvalue_mismatch_of_literal_line910` |

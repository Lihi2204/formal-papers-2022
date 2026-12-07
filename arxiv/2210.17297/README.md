# Dynamic Modeling of the Motions of Variable-Shape Wave Energy Converters

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical derivations, Lagrangian equations of motion, panel-based
generalized hydrodynamic operators, Bretschneider wave-spectrum properties, and continuous-time
Reynolds-averaged fluid-structure interaction (FSI) models of `arXiv:2210.17297v3`.

## Formalization Notes

The notes below record compiled-source mathematical discrepancies encountered while formalizing
Mohamed A. Shabara and Ossama Abdelkhalik, *"Dynamic modeling of the motions of variable-shape wave
energy converters"*, `arXiv:2210.17297v3` (`Main_File.tex`). Each
item corresponds to a typographical or sign discrepancy in the compiled TeX relative to the paper's
own derivations or cited shell-theory formulas, paired with a machine-checked counterexample on
canonical carriers and the corresponding amended statement.

### 1. Parenthesization of the Radial Mode-Shape Amplitude Ratio (`Main_File.tex:334`, Eq. (9))

- **Compiled source (`Main_File.tex:334` vs. `Main_File.tex:1171`)**: Eq. (9)
  prints the radial Rayleigh–Ritz shape function as
  $$\Psi_n^r(\phi) = A \frac{(1 + (1 + \nu))\Omega_n^2}{1 - \Omega_n^2} P_n(\cos\phi),$$
  while Section 8.4 (`Main_File.tex:1171`) states that the $n = 1$ lower-branch mode ($\eta_2$,
  where $\Omega_{1,-}^2 = 0$) produces pure rigid-body translation of the spherical shell without
  shell deformation.
- **Note**: With the printed numerator $((1 + (1 + \nu))\Omega_n^2)$, evaluating at the
  $n = 1$ lower branch $\Omega_{1,-}^2 = 0$ gives $\Psi_1^r(\phi) = 0$. Consequently, the body-frame
  displacement at the north pole $\phi = 0$ vanishes (`printedMode_inertialDisp_at_zero`), fails to
  equal the rigid translation $[0, 0, A]^T$ for any $A \neq 0$
  (`printedMode_inertialDisp_ne_rigid`), and varies between the pole $\phi = 0$ and equator
  $\phi = \pi/2$ (`printedMode_inertialDisp_not_uniform`).
- **Formalization**: Placing the parenthesis as $(1 + (1 + \nu)\Omega_n^2) / (1 - \Omega_n^2)$ (matching
  Soedel's axisymmetric spherical-shell eigenvector formula cited at `Main_File.tex:335`) gives
  `radialModeRatio ν 0 = 1` at $\Omega_{1,-}^2 = 0$, producing exact spatially uniform rigid
  vertical translation $[0, 0, A]^T$ across the entire spherical shell (`rigidMode_inertialDisp_eq`,
  `sphericalFourModeBasis_rigid_mode_inertialDisp`) and zero elastic membrane strain
  (`elasticStiffnessMatrix_sphericalFourModeBasis_mulVec_rigid`).

### 2. Bending-Membrane Coefficient $\bar{B}$ (`Main_File.tex:341`, Eq. (12))

- **Compiled source (`Main_File.tex:337–342`)**: Eq. (10) defines the dimensionless
  squared frequencies via $\sqrt{\bar{A}^2 - 4 m \bar{B}}$, with Eq. (12) printing
  $$\bar{B} = 1 + \nu^2 + \frac{1}{12}\bigl[(m + 1)^2 - \nu^2\bigr].$$
- **Note**: Compared with Soedel's spherical-shell frequency determinant cited at
  `Main_File.tex:336`, Eq. (12) prints $+ \nu^2$ in place of $- \nu^2$ on the
  membrane term and omits the dimensionless thickness-to-radius factor $(h/r)^2$ on the bending
  term $\frac{1}{12}[(m + 1)^2 - \nu^2]$. At physical spherical-buoy parameters within the paper's
  operating regime ($n = 3$, $\nu = 3/10$, $h = 1/10$, $r = 2$), the printed discriminant
  $\bar{A}^2 - 4 m \bar{B}_{\mathrm{printed}}$ is strictly negative
  (`shellDiscriminantPrinted_neg_at_buoy_params`), so real frequency roots fail to exist.
- **Formalization**: Restoring $\bar{B} = 1 - \nu^2 + \frac{1}{12}(h/r)^2[(m + 1)^2 - \nu^2]$
  (`shellParamBbar`) ensures $\bar{A}^2 - 4 m \bar{B} > 0$ and $\Omega_{n,+}^2 > 0$ for all
  $n \in \mathbb{N}$, $\nu \in (-1, 1)$, $h \ge 0$, and $r > 0$ (`shellDiscriminant_pos`,
  `shellOmegaSqUpper_pos`).

### 3. Dimensional Natural Frequency Placement of $\Omega_n^2$ (`Main_File.tex:346`, Eq. (14))

- **Compiled source (`Main_File.tex:346`)**: Eq. (14) prints
  $$\omega_n^2 = \frac{E}{r^2 \rho \Omega_n^2}.$$
- **Note**: Placing the dimensionless squared frequency $\Omega_n^2$ in the denominator
  inverts its scaling relative to Soedel's definition $\Omega_n^2 = \rho r^2 \omega_n^2 / E$ and
  contradicts the Rayleigh quotient of the paper's own energy integrals Eq. (20) and
  Eq. (27): for the $n = 0$ breathing mode ($h_s = 0$), $\Omega_{0,+}^2 = \frac{2}{1 - \nu}$,
  $\boldsymbol{M}_{ee,00} = 4\pi \rho h r^2$, and
  $\boldsymbol{K}_{ee,00} = \frac{8\pi E h}{1 - \nu}$, so
  $\boldsymbol{K}_{ee,00} / \boldsymbol{M}_{ee,00} = \frac{2E}{(1 - \nu) r^2 \rho} =
  \frac{E \Omega_{0,+}^2}{r^2 \rho}$, which disagrees with `shellNatFreqSqPrinted` whenever
  $E, r, \rho > 0$ (`shellNatFreqSqPrinted_ne_shellNatFreqSq`,
  `shellNatFreqSqPrinted_ne_shellNatFreqSq_breathing`).
- **Formalization**: Defining `shellNatFreqSq E r ρ ΩSq := E * ΩSq / (r ^ 2 * ρ)` matches the breathing
  Rayleigh quotient identically (`elasticStiffnessMatrix_div_elasticMassMatrix_breathing`).

### 4. Poisson Cross-Term in Summary Formula for $\boldsymbol{K}_{ee}$ (`Main_File.tex:412`, Eq. (28))

- **Compiled source (`Main_File.tex:405–412`)**: Eqs. (26)–(27) (`Main_File.tex:405–407`) expand the
  membrane strain energy Eq. (23) (`Main_File.tex:396`) with the off-diagonal Poisson coupling
  $\nu\bigl(\zeta_{\phi\phi}^T \zeta_{\theta\theta} + \zeta_{\theta\theta}^T \zeta_{\phi\phi}\bigr)$,
  whereas the summary display Eq. (28) (`Main_File.tex:412`) prints
  $\nu\bigl(\zeta_{\phi\phi}^T \zeta_{\phi\phi} + \zeta_{\theta\theta}^T \zeta_{\theta\theta}\bigr)$.
- **Note**: Repeating the diagonal products in place of the cross-products alters the $(2,2)$
  ($n = 2$ membrane mode) entry of $\boldsymbol{K}_{ee}$ by
  $\frac{2\pi E h}{1 - \nu^2} \cdot \frac{48}{5}\nu$, so `elasticStiffnessMatrixPrinted` disagrees
  with `elasticStiffnessMatrix` on `sphericalDeformationBasis` for all $E, h > 0$ and
  $\nu \in (-1, 1) \setminus \{0\}$ (`elasticStiffnessMatrixPrinted_ne_elasticStiffnessMatrix_spherical`).
- **Formalization**: Retaining the symmetric cross-term from lines 405–406 (`elasticStiffnessMatrix`)
  yields the exact quadratic-form factorization of `shellStrainEnergyIntegral`
  (`shellStrainEnergyIntegral_eq_quadForm`,
  `shellStrainEnergyIntegral_eq_quadForm_sphericalDeformationBasis`).

### 5. Undeformed Vertical Offset in Panel Coordinate (`Main_File.tex:590–592`, Eq. (66))

- **Compiled source (`Main_File.tex:589–605`)**: Eq. (65) (`Main_File.tex:589`) writes
  $\vec{\boldsymbol{r}}_{dma} = \vec{\boldsymbol{r}}_{sa} + r\hat{\boldsymbol{e}}_3 +
  \boldsymbol{\Phi}_e\boldsymbol{\eta}$, while Eq. (66) (lines 590–592) writes the
  vertical coordinate ${\vec{\boldsymbol{r}}_{dma}}_{3,i}$ as the purely linear product
  $[C_{sa}(3,3),\; [C_{se}\boldsymbol{\Phi}_e(\phi_i)](3,:)]\,\vec{\mathbf{x}}$.
- **Note**: At undeformed equilibrium $\vec{\mathbf{x}} = \mathbf{0}$ on any sphere of
  radius $r > 0$, the linear expression `printedVerticalPosLinear` vanishes whereas the vertical
  component of `deformedPosInertial` at the south pole $\phi = \pi$ is $-r \neq 0$
  (`printedVerticalPosLinear_ne_deformedPosInertial_zero`).
- **Formalization**: Under constrained rotations, the true vertical coordinate equals the undeformed
  offset $r\cos\phi_i$ plus `printedVerticalPosLinear`
  (`deformedPosInertial_two_eq_offset_add_linear`), so `printedVerticalPosLinear` is the exact
  vertical displacement perturbation ${\vec{\boldsymbol{r}}_{dma}}_{3,i}(\vec{\mathbf{x}}) -
  {\vec{\boldsymbol{r}}_{dma}}_{3,i}(\mathbf{0})$ used in lines 603–604 to form
  $\boldsymbol{K}_h$ (`deformedPosInertial_vertical_perturbation`, `hydrostaticForce_eq_neg_mulVec`).

### 6. Leading Sign in Irregular-Wave Excitation Coefficient (`Main_File.tex:787–791`, Section 4.3)

- **Compiled source (`Main_File.tex:575–579` vs. `Main_File.tex:784–793`)**: For regular waves,
  Eq. (62) defines
  $\boldsymbol{Ex}(\omega, t) = -\sum_{i=1}^m p_{ex,i}(\omega, t) A_i \boldsymbol{v}_i$ from the
  inward-normal panel force $\vec{f}_i^{ext} = -F_{ext,i}\hat{\boldsymbol{c}}_{3,i}$
  (Eq. (53)). For irregular waves (Eq. (110)), the irregular-wave excitation coefficient equation in
  Section 4.3 (`Main_File.tex:787–791`) omits the leading minus sign.
- **Note**: For any frequency count $N_w$ and phase vector $\hat{\phi}$, omitting the minus
  sign negates the virtual-work generalized excitation force relative to projecting
  `irregularTimeExcitationPressure` (Eq. (110)) across the panel mesh
  (`irregularExcitationCoeffPrinted_eq_neg_generalizedForce`), disagreeing whenever the excitation
  force is nonzero (`irregularExcitationCoeffPrinted_ne_generalizedForce`, and at $N_w = 1$,
  $\hat{\phi} = 0$, `irregularExcitationCoeffPrinted_ne_regular`).
- **Formalization**: Retaining the leading minus sign in `irregularExcitationCoeff` yields the exact
  virtual-work panel-projection identity for arbitrary $N_w$ and $\hat{\phi}$
  (`generalizedForce_irregularExcitation`, `regularExcitationForce_irregularTimeExcitationPressure`)
  and agrees identically with `regularExcitationForce` at $N_w = 1$, $\hat{\phi} = 0$
  (`irregularExcitationForce_single_eq_regular`).

### 7. Sign of $\boldsymbol{Q}^{pto}$ in the General VSB Cummins Equation (`Main_File.tex:887`, Section 5)

- **Compiled source (`Main_File.tex:518`, `752`, `877`, `887–888`)**: Section 4.1 (`Main_File.tex:518`)
  defines $\boldsymbol{Q}^{pto} = -[c\dot{z}, \mathbf{0}]^T$ with the dissipative minus sign built
  into $\boldsymbol{Q}^{pto}$, and Eqs. (46), (106), and (107) together with the irregular-wave
  two-way FSI equations of motion in Section 4.3 place $+\boldsymbol{Q}^{pto}(t)$ on the right-hand
  side. The general VSB Cummins equation in Section 5 (`Main_File.tex:887`), modeled visually on the
  scalar Cummins equation Eq. (1) (`- u`), prints $-\boldsymbol{Q}^{pto}$ while stating on line 888
  that it reduces to Eq. (106) for regular waves and to the irregular-wave two-way FSI equation of
  motion in Section 4.3 for irregular waves.
- **Note**: Subtracting $\boldsymbol{Q}^{pto} = -[c\dot{z}, \mathbf{0}]^T$ flips passive PTO
  damping into negative damping $+[c\dot{z}, \mathbf{0}]^T$; for any multi-DoF flexible basis
  `B : ModalBasis N` and nonzero PTO damping $c_{\mathrm{pto}} \neq 0$, smooth trajectories with all
  $N + 1$ coordinates active satisfying `SatisfiesTwoWayFSIRegular` and `SatisfiesVSBCummins`
  violate `SatisfiesVSBCumminsPrinted` (`SatisfiesVSBCummins.not_satisfiesVSBCumminsPrinted`,
  `satisfiesVSBCumminsPrinted_not_iff_twoWayRegular`, and on the concrete 4-DoF $N = 3$ flexible
  spherical buoy `sphericalDeformationBasis`, `exists_nondegenerate_spherical_vsb_solution`).
- **Formalization**: Writing $+\boldsymbol{Q}^{pto}(t)$ on the right-hand side (`SatisfiesVSBCummins`)
  yields exact equivalence with `SatisfiesTwoWayFSIIrregular`
  (`satisfiesVSBCummins_iff_twoWayIrregular`), `SatisfiesTwoWayFSIRegular`
  (`satisfiesVSBCummins_iff_twoWayRegular`), and the scalar 1-DoF Cummins equation at $N = 0$ with
  $Q^{pto}(t) = [-u(t)]$ (`satisfiesVSBCummins_zero_modes_iff_scalarCummins`).

### 8. Time-Window Normalization in Reynolds Averaging (`Main_File.tex:904–906`)

- **Compiled source (`Main_File.tex:904–906`, `919–921`)**: The Reynolds-averaging equations on
  lines 904–906 print $\overline{\tilde{\boldsymbol{M}}} = \lim_{T \to \infty} \int_0^T
  \tilde{\boldsymbol{M}}(t)\,dt$ (and similarly for $\tilde{\boldsymbol{D}}$ and
  $\tilde{\boldsymbol{K}}$) without the factor $\frac{1}{T}$, while simultaneously asserting
  $\overline{\overline{\boldsymbol{M}} + \boldsymbol{M}'} = \overline{\overline{\boldsymbol{M}}} =
  \overline{\boldsymbol{M}}$ and $\overline{\boldsymbol{M}} = \boldsymbol{M} +
  \overline{\boldsymbol{M}_\infty}$.
- **Note**: In any complete real normed space, the unnormalized improper integral
  $\lim_{T \to \infty} \int_0^T M_0\,dt$ (`HasUnnormalizedIntegralLimit`) fails to converge for
  every nonzero constant $M_0$ (`not_exists_unnormalizedIntegralLimit_const_of_ne_zero`), including
  positive-definite diagonal mass matrices (`not_exists_unnormalizedIntegralLimit_diagonal_mass`)
  and the spherical VSB heave-modal structural mass matrix
  (`not_exists_unnormalizedIntegralLimit_sphericalHeaveModalMass`).
- **Formalization**: Including the standard Cesàro factor $T^{-1}$ (`HasTimeAverage`, `timeAverage`)
  preserves constant structural matrices, idempotence, zero-mean fluctuations, symmetry, positive
  semidefiniteness, and zero-mean harmonic perturbations around the undeformed fixed-shape buoy
  baseline (`hasTimeAverage_const_add`, `HasTimeAverage.add_reynoldsFluctuation`,
  `hasTimeAverage_fsb_matrix_add_harmonic_sum`, `hasTimeAverage_effectiveMass_panel_fsb`).

## Source & Attribution

- **Title**: *Dynamic modeling of the motions of variable-shape wave energy converters*
- **Author(s)**: Mohamed A. Shabara, Ossama Abdelkhalik
- **Copyright**: Copyright © 2022 Mohamed A. Shabara, Ossama Abdelkhalik (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.17297 (`arXiv:2210.17297v3`); DOI:
  https://doi.org/10.1016/j.rser.2022.113070 (*Renewable and Sustainable Energy Reviews* 173 (2023),
  113070).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All Lean 4 declarations in `Papers/arxiv_2210_17297/` live in `namespace Papers.arxiv_2210_17297`
and are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with
zero custom axioms, zero external megatheorems, and zero unproved hypotheses.

- **Analytical scope formalized (Sections 1–6, 7.1, 8.1, 8.2, 8.4)**:
  - **Section 1**: 1-DoF heave Cummins integrodifferential equation (`SatisfiesScalarCummins`),
    equivalence between causal finite-horizon `[0, t]` and half-line `(-∞, t]` convolutions, and
    global existence, uniqueness, and Duhamel convolution equivalence for Yu's finite-dimensional
    radiation state-space realization (`existsUnique_radiationState`,
    `radiationStateSpace_output_eq_conv`, `satisfiesScalarCummins_iff_of_radiationStateSpace`).
  - **Sections 2 & 8.4**: Inertial, body-fixed, and surface direction cosine matrices in
    $\mathrm{SO}(3)$; axisymmetric Rayleigh–Ritz kinematic operators (`ModalBasis`,
    `modalShapeMatrix`, `shellDeformationVec`); polar Legendre shape functions $P_n(\cos\phi)$ and
    Dirichlet pole conditions; Soedel spherical-shell frequency discriminant positivity and mode
    ratios; the 4-mode and 3-mode spherical shell bases (`sphericalFourModeBasis`,
    `sphericalDeformationBasis`); constrained-rotation surface velocity kinematics; spherical
    surface mass and kinetic-energy integrals (`totalKineticEnergy_constrained_eq`,
    `totalKineticEnergy_sphericalDeformationBasis_zero_thickness`); axisymmetric membrane strains,
    gravitational energy, and symmetry / positive definiteness of the Rayleigh–Ritz mass and
    stiffness matrices $\boldsymbol{M}_{ee}$ and $\boldsymbol{K}_{ee}$ together with the breathing
    Rayleigh quotient identity (`elasticStiffnessMatrix_div_elasticMassMatrix_breathing`).
  - **Section 3**: Continuum-to-discrete Lagrangian reduction, variational Euler–Lagrange
    characterization of the unconstrained equations of motion
    (`satisfiesDiscreteEulerLagrange_iff_undamped`), Rayleigh proportional modal damping
    $\boldsymbol{D}_{ee} = \alpha_d \boldsymbol{M}_{ee} + \beta_d \boldsymbol{K}_{ee}$, and the
    $(3 + N)$-DoF block-diagonal damped system (`satisfiesUnconstrainedDampedBlock_iff`).
  - **Sections 4 & 8.1**: Virtual-work generalized force projection (`generalizedForce_panel_normal`),
    passive linear PTO damping, harvested power/energy nonnegativity, $180^\circ$ velocity-force
    phase opposition (`ptoForce3D_cos_phase_shift`), deep-water Froude–Krylov pressure, generalized
    excitation ($\boldsymbol{Q}^{ext}$, $\boldsymbol{Ex}$), hydrostatic stiffness
    ($\boldsymbol{K}_h$, lower-hemisphere heave restoring positivity, and non-symmetry), radiation
    damping ($\boldsymbol{D}_r$), added mass ($\boldsymbol{M}_\infty$), Bretschneider wave energy
    spectrum positivity, strict unimodality at $f = f_p$, and exact zeroth moment
    $\int_0^\infty S(f)\,df = \frac{1}{16} H_s^2$ (`integral_bretschneiderSpectrum`), cosine-transform
    panel retardation kernels, and coupled two-way FSI equations for regular and irregular waves
    (`SatisfiesTwoWayFSIRegular`, `SatisfiesTwoWayFSIIrregular`).
  - **Sections 5 & 7.1**: General multi-DoF VSB Cummins equation (`SatisfiesVSBCummins`), exact
    reductions to the regular-wave and irregular-wave two-way FSI equations, and exact $N = 0$
    rigid-body reduction to the scalar 1-DoF Cummins equation
    (`satisfiesVSBCummins_zero_modes_iff_scalarCummins`).
  - **Sections 6 & 8.2**: Continuous-time Cesàro / Reynolds time-averaging (`HasTimeAverage`,
    `timeAverage`), fluctuation decomposition, symmetry and positive-semidefinite cone preservation,
    zero-mean harmonic-oscillation theorems around the undeformed fixed-shape buoy (FSB) panel
    matrices, Riemann-sum convergence of discrete radiation memory forces
    (`tendsto_averagedRadiationDiscrete_averagedRadiationConv`), one-way FSI equations of motion and
    mechanical energy-rate identity (`SatisfiesOneWayFSIRegular.hasDerivAt_mechanicalEnergy`), and
    joint non-vacuity on a concrete 4-DoF ($N = 3$) flexible spherical buoy with submerged surface
    panels (`exists_nondegenerate_spherical_vsb_solution`).
- **Empirical / numerical simulation boundary (Sections 7–8)**: Numerical boundary-element solver
  runs in NEMOH, fifth-order Runge–Kutta MATLAB time-stepping convergence tables (Table 1), and
  tabulated simulated wave-tank peak-to-peak trajectories and energy percentages (Tables 2–5 and
  associated plots) are numerical software benchmarks rather than mathematical theorems and are
  outside formal proof scope.
- **Statement discrepancies**: Eight typographical and sign discrepancies in the compiled preprint
  (along with machine-checked counterexamples and amended theorems) are documented in
  `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2210_17297.lean`: Top-level umbrella exporting all formalization modules.
- `Papers/arxiv_2210_17297/Kinematics.lean`: Section 1 scalar Cummins equation and Yu's radiation
  state-space realization; Section 2 reference frames, Legendre Rayleigh–Ritz modes, Soedel
  spherical-shell frequencies, Section 8.4 modal bases, and Section 2.2 surface kinematics.
- `Papers/arxiv_2210_17297/ShellEnergies.lean`: Sections 2.3–2.4 spherical surface mass integral,
  kinetic energy decoupling, membrane strains, gravitational energy, and positive definiteness of
  $\boldsymbol{M}_{ee}$ and $\boldsymbol{K}_{ee}$.
- `Papers/arxiv_2210_17297/Hydrodynamics.lean`: Sections 4.1–4.3 & 8.1 virtual-work generalized
  forces, passive PTO power and phase shift, panel excitation/hydrostatic/radiation/added-mass
  operators, Bretschneider spectrum analysis, and irregular-wave retardation convolutions.
- `Papers/arxiv_2210_17297/LagrangianMechanics.lean`: Sections 3, 4, 5, & 7.1 discrete Euler–Lagrange
  derivations, Rayleigh proportional damping, coupled two-way FSI equations, VSB Cummins formulation,
  and $N = 0$ rigid-body reduction.
- `Papers/arxiv_2210_17297/ReynoldsAveraging.lean`: Sections 6 & 8.2 continuous-time Reynolds
  averaging, fluctuation algebra, harmonic-oscillation mean theorems, discrete convolution
  convergence, and one-way FSI equations and energy balance.
- `Papers/arxiv_2210_17297/SphericalBuoySystem.lean`: End-to-end continuum-to-discrete Lagrangian
  synthesis, panel-level two-way-to-one-way Reynolds averaging theorems, and joint non-vacuity on
  the concrete $N = 3$ flexible spherical VSB WEC with submerged spherical panels.

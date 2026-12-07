# On The Dynamics Of Variable-Shape Wave Energy Converters

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Mohamed A. Shabara and Ossama Abdelkhalik**, *On The Dynamics Of Variable-Shape Wave Energy Converters* (`arXiv:2201.08942v2`).

## Formalization Notes

The notes below record statement discrepancies and notation conventions identified in the compiled LaTeX source `bare_jrnl_new_sample4.tex` of Mohamed A. Shabara and Ossama Abdelkhalik, *On The Dynamics Of Variable-Shape Wave Energy Converters* (`arXiv:2201.08942v2`). Equation numbers refer to the compiled numbering of `bare_jrnl_new_sample4.tex`. For each algebraic or sign discrepancy, the Lean formalization in `namespace Papers.arxiv_2201_08942` includes both a compiling counterexample to the literal printed expression on genuine domain carriers satisfying all standing assumptions and the amended theorem matching the authors' derivation and physical model.

---

### 1. Lower-Triangular Block Transposes in the Kinetic-Energy Gram Matrix

- **Source location**: Section 2.2, Equations (15) and (16) (expanding Equation (14)) of `bare_jrnl_new_sample4.tex` (`arXiv:2201.08942v2`).
- **Note**: Expanding the symmetric outer product $\begin{bmatrix} C_{sa}^T \\ -\mathcal{H}^T \\ C_{se}^T \end{bmatrix} \begin{bmatrix} C_{sa} & -\mathcal{H} & C_{se} \end{bmatrix}$ from Equation (14) requires the lower-triangular `(2,1)`, `(3,1)`, and `(3,2)` blocks to be $-\mathcal{H}^T C_{sa}$, $C_{se}^T C_{sa}$, and $-C_{se}^T \mathcal{H}$ (the transposes of the upper-triangular `(1,2)`, `(1,3)`, and `(2,3)` blocks $-C_{sa}^T \mathcal{H}$, $C_{sa}^T C_{se}$, and $-\mathcal{H}^T C_{se}$). In Equations (15) and (16), the upper-triangular blocks are repeated verbatim in the lower-triangular entries without transposition.
- **Counterexamples**:
  - `Papers.arxiv_2201_08942.printed_eq35_ne_kinetic_norm_sq` (`Papers/arxiv_2201_08942/ShellEnergy.lean`), at the non-pole equatorial colatitude $\phi = \pi/2, \theta = 0$ with `C_sa = euler321DCM 0 0 (Real.pi / 2) ∈ SO(3)`, `C_se = surfaceToBodyDCM (Real.pi / 2) 0 ∈ SO(3)`, `r = 2`, `v_sa = ![0, -1, 0]`, `ω_sa = 0`, and axisymmetric radial breathing velocity `v_dmc = axisymDisp (fun _ _ ↦ 0) (fun _ _ ↦ 1) (Real.pi / 2) 0` (`= ![0, 0, 1]`, satisfying `v_dmc 1 = 0`), for which the true squared inertial speed is `0` whereas `printedEq35Quadratic` evaluates to `1`.
  - `Papers.arxiv_2201_08942.printed_eq35_surface_integral_ne` (`Papers/arxiv_2201_08942/ShellEnergy.lean`), integrating over the full sphere $(\phi, \theta) \in [0, \pi] \times [0, 2\pi]$ on the smooth pole-regular axisymmetric mode $\dot{u}(\phi) = -\sin\phi$, $\dot{v}(\phi) = \cos\phi$ ($\dot{u}(0) = \dot{u}(\pi) = 0$, $v_{dmc,2}(\phi) = 0$) with `C_sa = euler321DCM 0 (Real.pi / 2) 0 ∈ SO(3)`, `v_sa = ![-1, 0, 0]`, and `ω_sa = 0`, where the true surface kinetic energy integral is `0` while the surface integral of `printedEq35Quadratic` in Equations (15)–(16) evaluates to $\frac{2}{3}\pi \rho h r^2 > 0$ for $\rho, h, r > 0$.
- **Formalized statement**: `Papers.arxiv_2201_08942.kineticQuadraticIntegrand_eq_repaired_gram` and `Papers.arxiv_2201_08942.surfaceInertialPos_speed_sq_eq_repaired_gram` (`Papers/arxiv_2201_08942/ShellEnergy.lean`).

---

### 2. Uncancelled $r^2$ Factor in the Distributed Shell Lagrangian Density

- **Source location**: Section 3.2, Equation (36) of `bare_jrnl_new_sample4.tex` (`arXiv:2201.08942v2`).
- **Note**: Substituting the membrane strain definitions $\varepsilon_{\phi\phi} = \frac{1}{r}(u_\phi + v)$ and $\varepsilon_{\theta\theta} = \frac{1}{r}(u\cot\phi + v)$ from Equations (21)–(22) into the spherical-shell strain energy integrand $\varepsilon^2 r^2 \sin\phi$ in Equation (23) cancels the factor $r^2$ (`shellStrainEnergy_eq_cancelled_radius`). Equation (36) writes $(u_\phi + v)^2$, $(u\cot\phi + v)^2$, and $2\nu(u_\phi + v)(u\cot\phi + v)$ while still multiplying by $r^2 \sin\phi$, scaling the elastic strain term by an extra factor of $r^2$ whenever $r \neq 1$.
- **Counterexample**: `Papers.arxiv_2201_08942.printedShellLagrangianDensity_integral_ne` (`Papers/arxiv_2201_08942/ShellVibration.lean`), evaluated on a uniform radial expansion ($u = 0, v = 1, \dot{u} = \dot{v} = 0$) of a thin shell of radius $r = 2$ ($E = 10^7, h = 0.01, \nu = 0.3$).
- **Formalized statement**: `Papers.arxiv_2201_08942.shellLagrangianDensity`, `Papers.arxiv_2201_08942.integral_shellLagrangianDensity_eq_sub`, and `Papers.arxiv_2201_08942.discreteLagrangian_add_integral_shellLagrangianDensity` (`Papers/arxiv_2201_08942/ShellVibration.lean`).

---

### 3. Variational Euler–Lagrange Membrane PDEs for Axisymmetric Shell Vibration

- **Source location**: Section 3.2, Equations (38)–(47) (specifically Equations (42), (44), (46), and (47)) of `bare_jrnl_new_sample4.tex` (`arXiv:2201.08942v2`).
- **Note**: In applying the distributed Euler–Lagrange operator (Equation (37)) to $\hat{\mathcal{L}}(\phi, u, u_\phi, v, \dot{u}, \dot{v})$, Equations (38) and (42) multiply $\frac{\partial}{\partial\phi}$ by $\frac{1}{r\cos\phi}$, Equations (42) and (46) write $+u\csc\phi + v$ in place of $\frac{\partial}{\partial\phi}(u\cot\phi + v) = u_\phi\cot\phi - u\csc^2\phi + v_\phi$, and Equations (46) and (47) carry the uncancelled $r^2$ factor, reverse the relative sign between the inertial terms $\rho h r^2 \ddot{u}, \rho h r^2 \ddot{v}$ and the elastic restoring terms, and omit $\nu$ on the hoop coupling term in Equations (44) and (47).
- **Counterexamples**:
  - `Papers.arxiv_2201_08942.printedEq49_6_ne_zero_on_rigidTranslation` (`Papers/arxiv_2201_08942/ShellVibration.lean`): static zero-strain rigid axial translation $u(\phi, t) = -\sin\phi$, $v(\phi, t) = \cos\phi$ at $\phi = \pi/4$ on a shell of radius $r = 2$ gives a strictly positive residual in Equation (46).
  - `Papers.arxiv_2201_08942.printedEq50_5_ne_zero_on_breathingMode` (`Papers/arxiv_2201_08942/ShellVibration.lean`): spatially uniform radial breathing oscillation $u = 0$, $v(\phi, t) = \cos(\omega_0 t)$ at the exact membrane breathing frequency $\omega_0^2 = \frac{2E}{\rho r^2(1-\nu)}$ gives a strictly negative residual in Equation (47).
- **Amended theorems**: `Papers.arxiv_2201_08942.repairedMeridionalShellPDE`, `Papers.arxiv_2201_08942.repairedRadialShellPDE`, `Papers.arxiv_2201_08942.shellPDE_eq_eulerLagrange_of_shellLagrangianDensity`, `Papers.arxiv_2201_08942.rigidTranslation_solves_repairedShellPDE`, and `Papers.arxiv_2201_08942.breathingMode_solves_repairedShellPDE` (`Papers/arxiv_2201_08942/ShellVibration.lean`).

---

### 4. Soedel Biquadratic Shell-Frequency Coefficients

- **Source location**: Section 3.2 (Rayleigh–Ritz Approximation), Equations (52)–(55) of `bare_jrnl_new_sample4.tex` (`arXiv:2201.08942v2`, citing W. Soedel, *Vibrations of Shells and Plates*, 2004).
- **Note**: In transcribing Soedel's dimensionless biquadratic characteristic equation $(1-\nu^2)\Omega_n^4 - A\Omega_n^2 + m B = 0$ with $\Omega_n^2 = \frac{1}{2(1-\nu^2)}(A \pm \sqrt{A^2 - 4 m B})$ (Equation (52)) and $m = n(n+1) - 2$ (Equation (53)), Equation (54) writes $B = 1 + \nu^2 + \frac{1}{12}[(m+1)^2 - \nu^2]$ instead of $(1 - \nu^2) + \frac{1}{12}(h/r)^2[(m+1)^2 - \nu^2]$ (omitting the dimensionless thickness-to-radius factor $(h/r)^2$ and writing $+\nu^2$ for $-\nu^2$), and Equation (55) writes $A = 3(1+\nu) + m + \frac{1}{2}[h/r]^2(m+3)(m+1+\nu)$ with $\frac{1}{2}$ instead of $\frac{1}{12}$. With the printed coefficients, the discriminant $A^2 - 4 m B$ under the square root in Equation (52) becomes strictly negative for Legendre mode $n = 3$ at $\nu = 0.3, h = 0.01, r = 2$.
- **Counterexample**: `Papers.arxiv_2201_08942.printed_soedelDiscriminant_neg_at_mode_three` (`Papers/arxiv_2201_08942/RayleighRitz.lean`), evaluated at $\nu = 0.3, h = 0.01, r = 2, n = 3$.
- **Amended theorems**: `Papers.arxiv_2201_08942.soedelCoeffB`, `Papers.arxiv_2201_08942.soedelCoeffA`, `Papers.arxiv_2201_08942.soedelDiscriminant_pos` (establishing $A_n^2 - 4 m_n B_n > 0$ for all $n \in \mathbb{N}$, all $h, r \in \mathbb{R}$, and $|\nu| < 1$), and `Papers.arxiv_2201_08942.soedelOmegaSq_zero_eq_two_div_one_sub` (`Papers/arxiv_2201_08942/RayleighRitz.lean`).

---

### 5. Placement of $\Omega_n^2$ in the Dimensional Natural-Frequency Relation

- **Source location**: Section 3.2 (Rayleigh–Ritz Approximation), Equation (56) of `bare_jrnl_new_sample4.tex` (`arXiv:2201.08942v2`).
- **Note**: Equation (56) writes $\omega_n^2 = \frac{E}{r^2 \rho \Omega_n^2}$ with the dimensionless squared frequency parameter $\Omega_n^2$ in the denominator rather than the numerator $\omega_n^2 = \frac{E}{r^2 \rho}\Omega_n^2$ (note that the factor $1 - \nu^2$ is already absorbed into the denominator of $\Omega_n^2$ in Equation (52), and the numerical natural frequencies reported by the authors in Section 5, Table I correspond to $\omega_n^2 = \frac{E}{r^2 \rho}\Omega_n^2$ and agree identically with the Rayleigh–Ritz generalized eigenvalue for $n = 0$).
- **Counterexample**: `Papers.arxiv_2201_08942.printedSoedelNaturalFreqSq_ne_rayleighRitz_breathing` (`Papers/arxiv_2201_08942/RayleighRitz.lean`), showing on the Section 5–6 benchmark sphere ($r = 2, h = 0.01, E = 10^7, \nu = 0.3, \rho_s = 2700$) that the literal Equation (56) expression disagrees with the Rayleigh–Ritz breathing-mode eigenvalue $K_{ee}/M_{ee}$.
- **Amended theorems**: `Papers.arxiv_2201_08942.soedelNaturalFreqSq`, `Papers.arxiv_2201_08942.soedelNaturalFreqSq_zero_eq`, and `Papers.arxiv_2201_08942.rayleighRitz_breathing_freqSq_eq_soedel` (`Papers/arxiv_2201_08942/RayleighRitz.lean`).

---

### 6. Poisson Cross-Strain Term in the Expanded Rayleigh–Ritz Stiffness Integrand

- **Source location**: Section 3.2 (Rayleigh–Ritz Approximation), Equation (63) (compared with Equation (61)) of `bare_jrnl_new_sample4.tex` (`arXiv:2201.08942v2`).
- **Note**: Equation (61) derives the Rayleigh–Ritz modal stiffness matrix with the symmetric cross-strain integrand $\nu(\zeta_{\phi\phi}^T \zeta_{\theta\theta} + \zeta_{\theta\theta}^T \zeta_{\phi\phi})$, whereas Equation (63) rearranges this term as $\nu(\zeta_{\phi\phi}^T \zeta_{\phi\phi} + \zeta_{\theta\theta}^T \zeta_{\theta\theta})$, replacing the cross-products by diagonal squares.
- **Counterexample**: `Papers.arxiv_2201_08942.printedLine597StiffnessMatrix_ne_modalStiffnessMatrix` (`Papers/arxiv_2201_08942/RayleighRitz.lean`), evaluated on the $n = 2$ Legendre shell mode ($r = 2, E = 10^7, h = 0.01, \nu = 0.3$).
- **Amended theorems**: `Papers.arxiv_2201_08942.modalStiffnessMatrix` and `Papers.arxiv_2201_08942.modalStiffnessMatrix_quadForm_eq_shellStrainEnergy` (`Papers/arxiv_2201_08942/RayleighRitz.lean`).

---

### 7. Orientation of Slice Height Increments in the Submerged-Volume Darboux Sums

- **Source location**: Section 4.2.1, Equations (97), (100), and (101) (and the inline slice-height definition between Equations (97) and (98)) of `bare_jrnl_new_sample4.tex` (`arXiv:2201.08942v2`).
- **Note**: The colatitude partition $\phi_1 \le \phi_2 \le \dots \le \phi_n = \pi$ runs from the waterline downward to the bottom pole, along which vertical heights decrease: $r_{dms_3}(\phi_n = \pi) \le \dots \le r_{dms_3}(\phi_1)$ (Equation (97)). Writing $\Delta r_{dms_3,i} = r_{dms_3,i} - r_{dms_3,i-1}$ makes every slice height nonpositive, so the printed upper Darboux sum in Equation (100) is nonpositive and strictly smaller than the printed lower Darboux sum in Equation (101). (Note also that the prose immediately preceding Equation (99) mentions $r_{dms_3}$ while Equation (99) itself takes the infimum of $r_{dms_1}(\phi)$.)
- **Counterexample**: `Papers.arxiv_2201_08942.printed_signed_diskHeight_makes_upper_lt_lower` (`Papers/arxiv_2201_08942/SubmergedVolume.lean`), on a semi-submerged sphere of radius $r = 2$ ($\phi_{\mathrm{top}} = \pi/2$), where `printedUpperSubmergedVolSum = -8 * Real.pi < 0 = printedLowerSubmergedVolSum`.
- **Amended theorems**: `Papers.arxiv_2201_08942.diskHeight` ($\Delta z_i = r_{dms_3}(\phi_{i-1}) - r_{dms_3}(\phi_i) \ge 0$), `Papers.arxiv_2201_08942.lowerSubmergedVolSum_le_exact_le_upperSubmergedVolSum`, `Papers.arxiv_2201_08942.tendsto_upperSubmergedVolSum_exact`, `Papers.arxiv_2201_08942.tendsto_lowerSubmergedVolSum_exact`, and `Papers.arxiv_2201_08942.exactSubmergedVol_undeformed_sphere` (`Papers/arxiv_2201_08942/SubmergedVolume.lean`).

---

### 8. Squared Radial Factor in the Submerged Surface-Area Darboux Sums

- **Source location**: Section 4.2.2, Equations (105) and (106) of `bare_jrnl_new_sample4.tex` (`arXiv:2201.08942v2`).
- **Note**: Approximating the lateral area of spherical zone $i$ via Archimedes' hat-box formula uses circumference $2\pi \bar{R}_i$ times vertical slice height $\Delta z_i$. Equations (105) and (106) instead sum $2\pi \bar{R}_i^2 \Delta r_{dms_3,i}$ and $2\pi \bar{r}_i^2 \Delta r_{dms_3,i}$ with squared radii $\bar{R}_i^2, \bar{r}_i^2$, giving $4\pi r^3$ rather than $4\pi r^2$ on a fully submerged sphere of radius $r$.
- **Counterexample**: `Papers.arxiv_2201_08942.printed_eq88_undeformed_sphere_ne_surface_area` (`Papers/arxiv_2201_08942/SubmergedArea.lean`), on a fully submerged undeformed sphere of radius $r = 2$, yielding `32 * Real.pi ≠ 16 * Real.pi`.
- **Amended theorems**: `Papers.arxiv_2201_08942.upperSubmergedAreaSum`, `Papers.arxiv_2201_08942.lowerSubmergedAreaSum`, `Papers.arxiv_2201_08942.midpointSubmergedArea`, `Papers.arxiv_2201_08942.lowerSubmergedAreaSum_le_integral_le_upperSubmergedAreaSum`, `Papers.arxiv_2201_08942.midpointSubmergedArea_second_order_error`, and `Papers.arxiv_2201_08942.submergedArea_undeformed_sphere` (`Papers/arxiv_2201_08942/SubmergedArea.lean`).

---

### 9. Vertical Component Sign in the Generalized Hydrodynamic Force Vector

- **Source location**: Section 4.2.3, Equation (112) of `bare_jrnl_new_sample4.tex` (`arXiv:2201.08942v2`).
- **Note**: The componentwise virtual-work derivation preceding Equation (112) gives the vertical component of the hydrodynamic generalized force on partition $i$ as $Q_{3,i}^{\mathrm{hydro}} = -F_{\mathrm{hydro},i}\cos\psi_i$, which is positive (upward) on the submerged lower hemisphere $\psi_i \in (\pi/2, \pi]$ where $\cos\psi_i \le 0$. In assembling the summed vector in Equation (112), an extra outer minus sign is placed before $\sum_{i=1}^m (-F_{\mathrm{hydro},i}\cos\psi_i)$, turning the vertical component into $+\sum_{i=1}^m F_{\mathrm{hydro},i}\cos\psi_i$ and reversing hydrostatic buoyancy downward.
- **Counterexample**: `Papers.arxiv_2201_08942.printed_eq81_buoyancy_points_downward` (`Papers/arxiv_2201_08942/HydrodynamicForces.lean`), for a submerged partition displacing $1\,\mathrm{m}^3$ of water ($\rho_w = 1000, g = 9.81$) at the bottom pole $\psi = \pi$ with zero wave excitation, giving `-9810 < 0`.
- **Amended theorems**: `Papers.arxiv_2201_08942.hydroGenForce`, `Papers.arxiv_2201_08942.hydroGenForce_eq_virtualWorkGenForce`, and `Papers.arxiv_2201_08942.hydroGenForce_trans_two_eq_archimedes_at_zero_wave` (`Papers/arxiv_2201_08942/HydrodynamicForces.lean`).

---

### 10. Leading Minus Sign in the Nodal Buoyant Force Expression

- **Source location**: Section 4.2, Equation (95) (`bare_jrnl_new_sample4.tex:648`) compared with Equation (109) (`bare_jrnl_new_sample4.tex:736`, `arXiv:2201.08942v2`).
- **Note**: Because $\hat{\boldsymbol{c}}_{3,i}$ is the outward surface normal (with vertical component $\cos\psi_i \le 0$ on the submerged lower hemisphere $\psi_i \in (\pi/2, \pi]$ and $\cos(\pi - \psi_i) = -\cos\psi_i \ge 0$), the zero-wave hydrodynamic force in Equation (109) (`bare_jrnl_new_sample4.tex:736`) is $-\frac{\rho_w V_{s,i} g}{\cos(\pi - \psi_i)}\hat{\boldsymbol{c}}_{3,i}$, pointing inward/upward with vertical component $+\rho_w V_{s,i} g$. Equation (95) (`bare_jrnl_new_sample4.tex:648`) omits this leading minus sign, reversing the nodal buoyant force downward.
- **Counterexample**: `Papers.arxiv_2201_08942.printed_eq68_buoyancy_points_downward` (`Papers/arxiv_2201_08942/HydrodynamicForces.lean`), at the bottom pole $\psi = \pi$ ($\rho_w = 1000, V_s = 1, g = 9.81$), where the un-negated expression gives vertical component `-9810 < 0`.
- **Amended theorems**: `Papers.arxiv_2201_08942.nodalBuoyantForce`, `Papers.arxiv_2201_08942.nodalBuoyantForce_eq_nodalHydroForce_zero_wave`, and `Papers.arxiv_2201_08942.nodalBuoyantForce_trans_two_eq_archimedes` (`Papers/arxiv_2201_08942/HydrodynamicForces.lean`).

---

### 11. Minor Notation and Modeling Conventions Clarified in the Formalization

- **Kinematics and frame subscripts (`Kinematics.lean`, Section 2.1–2.2, Equations (10), (13)–(14))**: In Equation (10) of `bare_jrnl_new_sample4.tex`, the translational velocity block ${}^a\dot{\vec{\boldsymbol{r}}}_{sa}$ inside $\dot{\vec{\mathbf{x}}}$ is commented out in the LaTeX source, while Equations (11) and (14)–(15) use the full three-block vector $[{}^a\dot{\vec{\boldsymbol{r}}}_{sa}^T, \vec{\omega}_{as}^T, {}^e\dot{\vec{\boldsymbol{r}}}_{dmc}^T]^T$. Equation (13) and the definition of $\mathcal{H}$ preceding Equation (14) print $C_{es}({}^e\vec{\boldsymbol{r}}_{cs} + {}^e\vec{\boldsymbol{r}}_{dmc})$ instead of $C_{se} = C_{es}^T$ as derived in Equations (8)–(11); `shellLeverSkew` uses the body-frame matrix $C_{se}$. The body-frame angular velocity denoted $\vec{\omega}_{as}$ in Sections 2–3.1 is denoted $\vec{\omega}_{sa}$ in Equations (72), (76)–(77), (80), and (84).
- **Shell kinetic decoupling and area measure (`ShellEnergy.lean`, Section 2.2–2.3, Equations (17), (23)–(25))**: Equation (17) adopts the standard small-deformation decoupling of the kinetic-energy cross terms (exact on the undeformed spherical shell, where `undeformedShell_com_lever_integral_eq_zero` and `undeformedShell_inertia_integral_eq_isotropic` verify vanishing center-of-mass lever coupling and isotropic inertia $\mathcal{J}_s = \frac{2}{3} m r^2 I_3$, and noted in Section 5 as having negligible effect on accuracy). Equation (23) omits $d\theta$ from the double integral and Equation (24) writes $r^2 \sin(\phi)\,dm$, both restored as $r^2 \sin(\phi)\,d\theta\,d\phi$ in Equation (25).
- **Isotropic gyroscopic term and Euler–Poincaré equation (`ShellVibration.lean`, `ForcedLagrangian.lean`, Equations (17), (33), (86))**: The body-frame rotational equation (Equation (33)) and the forced generalized-coordinate equation (Equation (86), `bare_jrnl_new_sample4.tex:569`) omit the Euler–Poincaré gyroscopic term $\vec{\boldsymbol{\omega}}_{as} \times (\boldsymbol{\mathcal{J}}_s \vec{\boldsymbol{\omega}}_{as})$ (respectively $\bar{\boldsymbol{B}}(\theta)^T [0, (\vec{\boldsymbol{\omega}}_{sa} \times \boldsymbol{\mathcal{J}}_s \vec{\boldsymbol{\omega}}_{sa})^T, 0]^T$). For the isotropic spherical inertia tensor $\boldsymbol{\mathcal{J}}_s = \mathcal{J}_s I_3$ introduced after Equation (17) (`bare_jrnl_new_sample4.tex:254`), this cross product vanishes identically (`isotropic_gyroscopic_cross_eq_zero`, `forced_eulerLagrange_iff_isotropicGenBuoyEOM`). For general symmetric $\boldsymbol{\mathcal{J}}_s$, `forced_eulerLagrange_iff_genBuoyEOM` proves the exact Euler–Poincaré identity with the gyroscopic term restored, and `nonIsotropic_gyroscopic_ne_zero` verifies its necessity on $\mathrm{diag}(1, 2, 3)$.
- **3-2-1 attitude kinematics and damping block (`AttitudeKinematics.lean`, Section 3, Equations (76)–(85))**: In Equations (76)–(79), $[\dot{\boldsymbol{B}}(\theta)]^{-1}$ denotes the time derivative $\frac{d}{dt}([\boldsymbol{B}(\theta)]^{-1})$ (`euler321RateToBodyOmegaDeriv`), and the 3-2-1 Euler-angle parametrization is nonsingular precisely away from gimbal lock $\cos\theta_2 \neq 0$ (`det_euler321RateToBodyOmega`, `isUnit_euler321RateToBodyOmega_iff`, `not_posDef_genMassMatrix_pi_div_two`). The last line of Equation (80) writes $\boldsymbol{D}\dot{\mathbf{q}}$ in place of $\boldsymbol{D}\bar{\boldsymbol{B}}\dot{\mathbf{q}}$, which is restored in Equation (85).
- **Holonomic constraints, rank deficiency, mass invariance, and PTO indexing (`ConstrainedDynamics.lean`, Section 4, Equations (88)–(94))**: Because the holonomic constraint $\boldsymbol{\Phi}_c \boldsymbol{\eta} = 0$ acts solely on the modal coordinates, $\boldsymbol{A} = \bar{\boldsymbol{\Phi}}_c \bar{\boldsymbol{B}}(\theta) = \bar{\boldsymbol{\Phi}}_c$ is independent of $\theta$ (`holonomicJacobianMatrix_eq_extendedConstraintMatrix`), so $\boldsymbol{b} = 0$ holds even for rotating motions (`holonomicJacobianMatrix_mulVec_accel_eq_zero`) and the Udwadia–Kalaba constraint force in Equation (90) is identical whether formed from $\boldsymbol{M}$ or $\bar{\boldsymbol{M}}(\theta)$ away from gimbal lock (`buoyConstraintForce_eq_udwadiaForce_genMassMatrix`). Because the circumferential row of $\boldsymbol{\Phi}_c$ vanishes by axisymmetry, $\boldsymbol{A}\boldsymbol{M}^{-1}\boldsymbol{A}^T$ is always singular (`not_isUnit_holonomicConstraintGram`), making the Moore–Penrose pseudoinverse in Equation (90) essential. In the unnumbered component list between Equations (93) and (94), $\theta_3$ is omitted and $\eta_1$ is labeled $Q_6^{pto}$, whereas Equation (94) and Section 4.2.3 use the consistent $(3 + 3 + N)$ indexing.
- **Section 6 benchmark PTO damping (`WECDesigns.lean`, Section 6)**: Both general theorems (for arbitrary $c \ge 0$ or $c > 0$) and the joint non-vacuity witnesses `benchmark_physical_vswec_nonvacuity` and `twoMode_rotated_vswec_nonvacuity` match Section 6 (`bare_jrnl_new_sample4.tex:894`) at $c = 8000\,\mathrm{N\cdot s/m}$.

## Source & Attribution

- **Title**: *On The Dynamics Of Variable-Shape Wave Energy Converters*
- **Author(s)**: Mohamed A. Shabara, Ossama Abdelkhalik
- **Copyright**: Copyright © 2022 Mohamed A. Shabara, Ossama Abdelkhalik (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.08942 (`arXiv:2201.08942v2`); DOI: https://doi.org/10.48550/arXiv.2201.08942; arXiv `math.DS` (submitted 2022-01-21, revised 2022-10-28)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from `arXiv:2201.08942v2`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every theorem in this formalization is proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero megatheorems, and zero unproved conjecture or preprint hypotheses.

- **Formalized analytical scope**: All compiled mathematical definitions, coordinate transformations, kinetic and membrane-strain energy integrals, discrete and distributed Euler–Lagrange equations, Rayleigh–Ritz Legendre modal discretizations, Soedel shell natural-frequency formulas, 3-2-1 Euler attitude kinematics, Darboux upper/lower discretizations for submerged volume and wetted surface area, virtual-work PTO and hydrodynamic generalized forces, Udwadia–Kalaba constrained dynamics for rank-deficient holonomic shell constraints, and the Section 5–6 analytical WEC designs (`FSB`, `VSWEC`, `VSWEC^0`, `VSWEC^{\pi/2}`) in `bare_jrnl_new_sample4.tex` (Sections 1–6).
- **Excluded uncompiled blocks and numerical simulations**: Uncompiled LaTeX source inside `\begin{comment}...\end{comment}` (the commented-out *Trapped Gas Forces* draft in Section 4 and the commented-out NEMOH two-way FSI paragraph in Section 5) and empirical time-domain numerical ODE integration plots and parameter sweeps in Section 6 (Figures 5–10 and numerical peak values in Table II) are outside the analytical theorem scope. All analytical identities cited in Sections 5–6 — including the exact agreement between the Rayleigh–Ritz breathing-mode eigenvalue and Soedel's closed-form frequency (`rayleighRitz_breathing_freqSq_eq_soedel`) and joint physical non-vacuity on the spherical buoy parameters (`benchmark_physical_vswec_nonvacuity`, `twoMode_rotated_vswec_nonvacuity`) — are proved in Lean.
- **Statement discrepancies**: Ten typographical/algebraic discrepancies and minor notation clarifications in compiled display equations of `arXiv:2201.08942v2` (`bare_jrnl_new_sample4.tex`) are documented with compiling counterexamples and amended formulations in `## Formalization Notes`.

## Shared Library Background

In addition to upstream `Mathlib`, `TauCeti` (`TauCeti.crossProductMatrix`, `CFC.sqrt`), and existing `PaperLib` modules (`PaperLib.Dynamics.RigidBody.EulerAngles`, `PaperLib.Dynamics.RigidBody.FrameMotion`, `PaperLib.NumericalAnalysis.LinearAlgebra.WeightedMinNorm`), this formalization uses the general constrained-mechanics leaf:

- `PaperLib/Dynamics/Hamiltonian/UdwadiaKalaba.lean`: Matrix square-root Moore–Penrose Gram identities and block-diagonal SPD inverses (`namespace Matrix`), the Udwadia–Kalaba constrained force and acceleration formulas via `(CFC.sqrt M)⁻¹` and Moore–Penrose pseudoinverses (supporting rank-deficient constraint matrices), Gauss's principle of least constraint, second-order differentiation of holonomic constraints, and block-decoupled mass invariance (`namespace Dynamics`).

## Paper Module Map (`namespace Papers.arxiv_2201_08942`)

All declarations specific to `arXiv:2201.08942v2` live inside `namespace Papers.arxiv_2201_08942` across the modules in `Papers/arxiv_2201_08942/`:

| Module | Sections in `bare_jrnl_new_sample4.tex` | Mathematical Content |
|:--- |:--- |:--- |
| `Papers/arxiv_2201_08942/Kinematics.lean` | Sec. 1, Sec. 2.0–2.1 | `(6 + N)` generalized-coordinate indexing, Cummins heave integro-differential equation, Yu–Falnes state-space Duhamel radiation formula, 3-2-1 Euler and spherical surface DCMs, and moving-frame flexible-shell velocity transport. |
| `Papers/arxiv_2201_08942/ShellEnergy.lean` | Sec. 2.2–2.3 | Symmetric $3 \times 3$-block kinetic-energy Gram quadratic form, spherical-shell mass, zero center-of-mass lever integral, isotropic rotational inertia $\frac{2}{3} m r^2 I_3$, gravitational potential energy, and axisymmetric membrane strain energy. |
| `Papers/arxiv_2201_08942/ShellVibration.lean` | Sec. 3.1–3.2 | Discrete rigid-body Lagrangian Fréchet calculus, vanishing isotropic gyroscopic cross term, distributed shell Lagrangian density, and variational Euler–Lagrange membrane PDEs verified on rigid translations and radial breathing modes. |
| `Papers/arxiv_2201_08942/RayleighRitz.lean` | Sec. 3.2, Sec. 5 (Table I) | Rayleigh–Ritz modal discretization, Legendre meridional and radial shape functions, Soedel biquadratic shell frequencies and discriminant positivity, modal mass/stiffness/Rayleigh-damping matrices, modal Euler–Lagrange equations, and exact breathing-mode Rayleigh–Ritz/Soedel agreement. |
| `Papers/arxiv_2201_08942/AttitudeKinematics.lean` | Sec. 3 (end) | Combined `(6 + N)` block matrices, 3-2-1 Euler angular-velocity map $B(\theta)$ and Poisson attitude theorem, $\det B(\theta) = -\cos\theta_2$ gimbal-lock criterion, and equivalence between quasi-velocity and generalized-coordinate free-buoy equations of motion. |
| `Papers/arxiv_2201_08942/ForcedLagrangian.lean` | Sec. 4 (opening) | Combined discrete-plus-modal Lagrangian $\mathcal{L}(q, \dot{q})$ in generalized coordinates, velocity and coordinate Fréchet derivatives, and forced Euler–Lagrange equivalence (both general Euler–Poincaré and isotropic spherical inertia forms). |
| `Papers/arxiv_2201_08942/SubmergedVolume.lean` | Sec. 4.2.1 | Colatitude disk partitions, Darboux upper and lower submerged-volume sums, sandwich inequalities, uniform convergence as $n \to \infty$, and Archimedes spherical-cap volume identities. |
| `Papers/arxiv_2201_08942/SubmergedArea.lean` | Sec. 4.2.2 | Darboux upper/lower sums and midpoint rule for submerged wetted area, $O(1/n)$ and $O(1/n^2)$ convergence rates on $C^1$/$C^2$ profiles, and Archimedes spherical-zone surface-area identities. |
| `Papers/arxiv_2201_08942/HydrodynamicForces.lean` | Sec. 4.1, Sec. 4.2.3, Sec. 6 | Virtual-work generalized forces, passive heave PTO force, instantaneous power and harvested energy nonnegativity/positivity, partitioned buoyant and wave-excitation forces, azimuthal horizontal force cancellation, and upward Archimedes hydrostatic limit. |
| `Papers/arxiv_2201_08942/ConstrainedDynamics.lean` | Sec. 4 | Holonomic surface no-deformation constraint $\Phi_c \eta = 0$, identity $A(\theta) = \bar{\Phi}_c \bar{B}(\theta) = \bar{\Phi}_c$, universal singularity of $A M^{-1} A^T$ due to the zero circumferential row, Udwadia–Kalaba constraint forces and accelerations, block mass invariance between $M$ and $\bar{M}(\theta)$, and heave decoupling. |
| `Papers/arxiv_2201_08942/WECDesigns.lean` | Sec. 5–6 | Analytical models of `FSB`, unconstrained `VSWEC`, apex-constrained `VSWEC^0` ($\phi_c = 0$), and equatorially constrained `VSWEC^{\pi/2}` ($\phi_c = \pi/2$), pole/equator Legendre constraint reductions, and joint physical non-vacuity theorems. |

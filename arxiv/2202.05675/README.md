# Mechanization of Scalar Field Theory in 1+1 Dimensions (`arXiv:2202.05675v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Filip Blaschke and Ondřej Nicolas Karpíšek, *"Mechanization of scalar field theory in 1+1 dimensions"* ([arXiv:2202.05675](https://arxiv.org/abs/2202.05675), version `arXiv:2202.05675v2`).

All declarations are isolated inside `namespace Papers.arxiv_2202_05675` and verified with zero `sorry`s strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms.

## Scope & Verification

This formalization covers all analytical definitions, identities, equations of motion, Noether conservation laws, moduli-space metric factorizations and determinants, continuum convergence theorems, collective-coordinate universality results, exact kink and oscillon solutions, asymptotic decay limits, and multi-cluster decompositions across Sections I–V of `master2.tex` (`arXiv:2202.05675v2`), together with machine-checked counterexamples and amended statements for the compiled-source discrepancies logged in `## Formalization Notes`.

Outside the scope of this analytical formalization (not claimed as formalized theorems):
- Numerical ODE integration trajectories, bouncing-window plots, and the lifetime scan (Section IV.A) in Sections III–V and the Gallery;
- Numerical approximations for higher-$N$ static energies beyond the exact `N = 1, 2` values and `N = 3` analytic energy ordering (e.g., `E_K^{N=4} ≈ 1.36`);
- The symbolic Ricci-scalar expression $\sqrt{\lvert \mathbf{g}^{\mathbf{XX}}\rvert}\mathbf{R}^{\mathbf{XX}}$ at equal adjacent slopes remarked in Section II.E (the metric, its determinant, and its parabolic flat-collapse regularity are formalized);
- Global PDE well-posedness of the continuum 1+1D Cauchy problem or non-asymptotic nonlinear lifetime estimates for the $N = 2$ oscillon ODE.

## Module Overview

Exported via [Papers/arxiv_2202_05675.lean](Papers/arxiv_2202_05675/) from 18 submodules under `Papers/arxiv_2202_05675/`:

1. **`FieldTheory.lean`**: Continuum 1+1D Lagrangian, energy, and momentum densities (`scalarLagrangianDensity`, `scalarEnergyDensity`, `scalarMomentumDensity`); $\phi^4$ double-well potential (`phi4Potential`, `phi4Primitive`); exact BPS kink (`bpsKink`, rest mass `4 / 3`, second moment `(π^2 - 6) / 9`); relativistic BPS kink CCM (`bpsKinkAnsatz`, `bpsKinkCCMLagrangian`); Gaussian oscillon CCM (`gaussianOscillonAnsatz`, `gaussianOscillonReducedLag`).
2. **`ScalingUniversality.lean`**: Two-kink superposition ansatz (`twokinkAnsatz`) and moduli-space singularity at zero separation (`twokinkMetric_det_pos`, `twokinkAnsatz_at_zero_separation`); universality of the relativistic kink CCM for general scaling backgrounds (`generalKinkAnsatz`) and the seven-term oscillon CCM (`generalOscillonAnsatz`).
3. **`MechField.lean`**: $N$-segment piecewise-linear mech-field (`mechField`), Heaviside representation (`mechFieldHeaviside`), weak spatial derivative (`mechFieldDeriv`), complex Fourier coefficients (`mechFourierCoeff`), exact Fourier inversion (`integral_mechFourier_complex`), and Taylor moment matching (`slopeJumpMoment`, `norm_mechFourierCoeff_sub_taylor_le`).
4. **`MechContinuum.lean`**: Uniform-grid mechanization (`uniformGrid`, `uniformSample`, `mechInterpolant`) with sharp `O(1 / N^2)` uniform field error (`abs_mechInterpolant_sub_le`) and `O(1 / N)` `L²`-gradient convergence (`tendsto_eLpNorm_deriv_mechInterpolant_sub`).
5. **`MechLagrangian.lean`**: Time derivatives (`mechFieldTimeDeriv`), segment velocity traces (`segVelTraceA`, `segVelTraceB`, `segAvgVel`), regularized potential slope average (`potentialSlopeAvg`), segment and total masses (`segMass`, `totalMass`), and exact spatial integration to `mechLagrangian`, `mechMomentum`, and `mechEnergy`.
6. **`ModuliMetric.lean`**: $2N \times 2N$ moduli-space Riemannian metric `moduliMetricMatrix`, congruence factorization `J^T Q J` (`moduliMetricMatrix_eq_transpose_mul`), kinetic-energy quadratic form identity (`mechKineticEnergy_eq_quadForm`), and strict positive definiteness (`moduliMetricMatrix_quadForm_pos`).
7. **`ModuliMetricDet.lean`**: Exact closed-form general-$N$ determinant (`moduliMetricMatrix_det`, `moduliMetricMatrix_det_slope`), `N = 1, 2` specializations, flat-segment block decoupling (`moduliMetricXX_eq_zero_of_flat_crossing`, `moduliMetricXPhiExt_eq_zero_of_flat_crossing`), determinant positivity away from boundary-flat/collision loci (`moduliMetricMatrix_det_pos`), and exponential spacing coordinates (`expSpacing`).
8. **`Dynamics.lean`**: Variational Euler–Lagrange system `MechEulerLagrange`, spatial translation invariance and Noether momentum conservation (`mechMomentum_conserved`), Legendre identity (`mechLegendreIdentity`), `potentialSlopeAvg` calculus, Galilean boost transformation (`mechLagrangian_galileanBoost`), and comoving-frame quadrature (`mechMomentum_comovingQuadrature`).
9. **`DynamicsEnergy.lean`**: Explicit segment coordinate forces (`segLagDerivW`, `segLagPhiDeriv`, `mechJointForceX_eq_derivW`, `mechJointForcePhi_eq_sum`) and Noether energy conservation (`mechEnergy_conserved`).
10. **`DynamicsBoost.lean`**: Mechanized boost generator `mechBoostGenerator` (`J_M^{01}`), closed-form `N = 1` evaluation (`mechBoostGenerator_N1_even`), and counterexample proving non-conservation (`mechBoostGenerator_not_conserved`).
11. **`DynamicsEOM.lean`**: Repaired explicit finite-difference `x_i` and `\phi_b` equations of motion (`mechEulerLagrange_iff_explicit`), topologically trivial `v_L = v_R` Fourier regularity near zero frequency, and parabolic collapse limits (`moduliMetricCollapseLimit`, `tendsto_moduliMetricMatrix_collapse`).
12. **`MechKinkOne.lean`**: $N = 1$ mech-kink reduction (`mechKinkOneLagrangian`, `mechEulerLagrange_N1_iff`), static mass and width (`mechKinkStaticMass`, `mechKinkStaticWidth`), exact isomorphism to the relativistic BPS kink CCM (`mechKinkOneLagrangian_eq_bpsCCM`), and moving Lorentz-contracted kink (`mechKinkMoving_is_eom`).
13. **`MechKinkOneExact.lean`**: Rest Derrick vibrational mode (`mechKinkRestOscWidth`, `mechKinkDerrickFreq`), repaired linearized width ODE (`mechKinkWidth_linearized_ode`), exact general `(E_K, P_K)` analytical solution (`mechKinkGenWidth`, `mechKinkGenCenter`, `mechKinkGenSol_is_eom`), and non-conservation of total mass (`mechKinkRestOsc_totalMass_not_conserved`).
14. **`MechKinkMulti.lean`**: General-$N$ static equations (`MechStaticEOM`, `mechStaticEOM_iff_slope_conditions`), universal continuum BPS lower bound (`mechEnergy_static_ge_bps_integral`, `4 / 3 ≤ E_stat` for `\phi^4`), general-$N$ Lorentz boost (`mechStaticBoost_is_eom`), and vacuum/boundary-ejection decoupling (`mechLagrangian_eject_left`, `mechLagrangian_eject_right`).
15. **`MechKinkTwoExact.lean`**: Spatial mirror symmetry (`mirrorX`, `mirrorPhi`), `N = 2` static system (`mechStatic_N2_iff`), exact closed-form `\phi^4` radical kinks (`phi4N2PhiPlus`, `phi4N2PhiMinus`, `phi4N2WidthA`, `phi4N2WidthB`, `phi4N2Energy`), and `N = 3` symmetric static kink existence and strict energy hierarchy (`exists_phi4N3_symmetric_static_kink`).
16. **`MechOscillon.lean`**: Topologically trivial reflection symmetry (`reflectX`, `reflectPhiTrivial`, `mechMomentum_eq_zero_of_reflectSymmetric`), symmetric `N = 2` mech-oscillon Lagrangian (`mechOscillonLagrangian`), `\phi^4` exponential ODE equivalence (`MechOscillonExpODEPhi4`, `mechOscillonExpODEPhi4_iff_eulerLagrange`), energy conservation, and universal energy coercivity (`mechOscillonExpEnergyPhi4_lower_bound`).
17. **`MechOscillonAsymptotics.lean`**: Small-amplitude late-time decay regime (`MechOscillonAsymptoticODE`), scaling Noether charge, Bogomolny bound, exact ray solution, closed-form general-orbit decay rates (`mechOscillonAsymptotic_general_tendsto`), and higher-`N` (`N = 3, 4, 6, 7`) multi-cluster vacuum splittings and two-segment plateau decoupling (`mechVacuumDoublePlateau_phi_zero`, `mechJointForcePhi_N3_kink_antikink`).
18. **`Errata.lean`**: Machine-checked discrepancy theorems and non-degenerate canonical counterexamples for formalization notes documented in `## Formalization Notes`.

## Formalization Notes

All entries below document mathematical discrepancies verified against the compiled LaTeX source `master2.tex` (`arXiv:2202.05675v2`, Filip Blaschke and Ondřej Nicolas Karpíšek, *"Mechanization of scalar field theory in 1+1 dimensions"*), together with repaired Lean 4 statements and compiling counterexamples on canonical carriers in `Papers/arxiv_2202_05675/`.

---

### 1. Quadratic Velocity Term in the `x_i` Momentum Flux (Eq. (31))

- **Source location**: `master2.tex` (`arXiv:2202.05675v2`), Section II.D, Eq. (31) (lines 384–385).
- **Printed formula**: Inside the time derivative $\frac{\mathrm{d}}{\mathrm{d}t}[\cdots]$ of the coordinate $x_i$ Euler–Lagrange equation, the paper writes
  $$\frac{1}{6}(\Delta x_a)^2 \dot{k}_{a+1}^2 - \frac{1}{2}\Delta\phi_a \Phi_{a+1,a}\,.$$
- **Amended mathematics**: Varying the kinetic term $\frac{1}{6}\dot{k}_{a+1}^2 (\Delta x_a)^3$ of $L_M$ (Eq. (18), lines 303–310) with respect to $\dot{x}_a$ uses $\partial\dot{k}_{a+1}/\partial\dot{x}_a = k_{a+1}/\Delta x_a$ and yields
  $$\frac{1}{3}(\Delta x_a)^2 k_{a+1}\dot{k}_{a+1} - \frac{1}{2}\Delta\phi_a \Phi_{a+1,a}\,,$$
  defined as `segEomXFlux` in `DynamicsEOM.lean`. Unlike $\dot{k}_{a+1}^2$ (degree $2$ in velocities), `segEomXFlux` is homogeneous of degree $1$ in $(\dot{x}, \dot{\phi})$, matching linearity of the canonical momentum $\partial L_M / \partial \dot{x}_i$.
- **Lean verification & counterexamples**:
  - `DynamicsEOM.segEomXFlux_sub_paperFlux`, `DynamicsEOM.mechEulerLagrangeX_iff_explicit`
  - `Errata.segEomXFlux_linear_in_vel`, `Errata.paperSegEomXFlux_not_homogeneous_in_vel`
  - `Errata.erratum1_eomNx_flux_discrepancy` (on the smooth non-degenerate $N = 1$ $\phi^4$ Derrick oscillation solution at $E_K = 2 > m_K$ and $t_1 = \pi / (2\omega_M)$, `segEomXFlux` satisfies the $x_i$ balance equation while `paperSegEomXFlux` violates it).

---

### 2. Omitted `a = 0` Segment in `totalMass`

- **Source location**: `master2.tex` (`arXiv:2202.05675v2`), Section II.D, Eq. (23) (lines 339–341).
- **Printed formula**: The total mass of the mech-field is printed as
  $$M \equiv \sum_{a=1}^{N-1} M_a = \sum_{a=1}^{N-1} k_{a+1}^2 \Delta x_a\,.$$
- **Amended mathematics**: Summing from $a = 1$ omits the first interior segment $M_0 = k_1^2 \Delta x_0$. For $N = 1$, this sum is empty ($0$), conflicting with both the paper's Galilean boost transformation $L_M \to L_M - P_M V + \frac{1}{2} M V^2$ (Eq. (25), lines 357–359) and the static $N = 1$ mass relation $m_K = M_0 = (\Delta\phi_0)^2 / \Delta x_0$ (line 480). Summing over all $N$ segments $a = 0, \dots, N - 1$ (`MechLagrangian.totalMass`) restores both identities.
- **Lean verification & counterexamples**:
  - `MechLagrangian.totalMass`, `Dynamics.mechLagrangian_galileanBoost`, `MechKinkOne.mechKinkStatic_totalMass_eq`
  - `Errata.erratum3_totalMass_index_and_galileanBoost` (on the static $N = 1$ $\phi^4$ mech-kink $x = ![0, R_K]$, summing over $1 \le a$ gives $0 \neq m_K = \sqrt{32/15}$ and breaks `mechLagrangian_galileanBoost` for every $V \neq 0$, whereas `totalMass` satisfies both).

---

### 3. Moduli-Space Metric Determinant and Interior-Flat Positivity

- **Source location**: `master2.tex` (`arXiv:2202.05675v2`), Section II.E, Eq. (40) (lines 427–429) and line 430.
- **Printed statement**: Eq. (40) writes
  $$\lvert \mathbf{g}^{\mathbf{X}\mathbf{X}}\rvert = \frac{1}{12^N}\prod_{a=0}^{N-1}\frac{(\Delta\phi_a)^4 (\Delta\phi_a \Delta x_{a+1} - \Delta\phi_{a+1}\Delta x_a)^2}{(\Delta x_a)^2}$$
  (referencing out-of-range $\Delta x_N, \Delta\phi_N$ at $a = N - 1$), and line 430 states that the determinant vanishes whenever *any* $\Delta\phi_a = 0$.
- **Amended mathematics**: By the factorization $\mathbf{g}^{\mathbf{X}\mathbf{X}} = J^T Q J$ (`ModuliMetric.moduliMetricMatrix_eq_transpose_mul`), the true $2N \times 2N$ determinant is
  $$\det \mathbf{g}^{\mathbf{X}\mathbf{X}} = \frac{1}{12^N}\frac{(\Delta\phi_0)^2 (\Delta\phi_{N-1})^2 \prod_{a=0}^{N-2}(\Delta\phi_{a+1}\Delta x_a - \Delta\phi_a \Delta x_{a+1})^2}{\prod_{a=0}^{N-1}(\Delta x_a)^2}$$
  (`ModuliMetricDet.moduliMetricMatrix_det`), which is homogeneous of degree $2N + 2$ in the field jumps (matching $(\Delta\phi_0)^4$ for $N = 1$, where boundary segments $0$ and $N - 1$ coincide, and degree $6$ for $N = 2$). Thus $\det \mathbf{g}^{\mathbf{X}\mathbf{X}}$ vanishes on flat *boundary* segments ($\Delta\phi_0 = 0$ or $\Delta\phi_{N-1} = 0$), whereas on flat *interior* segments ($\Delta\phi_a = 0$ with $0 < a < N - 1$) the determinant stays strictly positive whenever adjacent slopes differ (`ModuliMetricDet.moduliMetricMatrix_det_pos`).
- **Lean verification & counterexamples**:
  - `ModuliMetricDet.moduliMetricMatrix_det`, `ModuliMetricDet.moduliMetricMatrix_det_pos`
  - `Errata.erratum2_moduliMetric_det_homogeneity` (degree $2N + 2$ homogeneity)
  - `Errata.erratum2a_moduliMetric_det_N1_vs_N2` (for $N = 2$ with $v_L = -1, v_R = 1, x = ![0, 1, 2], \phi = ![1/2]$, $\det \mathbf{g}^{\mathbf{X}\mathbf{X}} = 1/256 \neq 9/4096$)
  - `Errata.erratum2b_moduliMetric_det_pos_of_interior_flat_N3` (for $N = 3$ with $x = ![0, 1, 2, 3], \phi = ![0, 0]$, the middle segment is flat, $\Delta\phi_1 = 0$, yet $\det \mathbf{g}^{\mathbf{X}\mathbf{X}} = 1/1728 > 0$).

---

### 4. Linearized `N = 1` Width ODE (`2κ` vs `κ`) and `φ⁴` Derrick Frequency

- **Source location**: `master2.tex` (`arXiv:2202.05675v2`), Section III.A, line 523, line 525, and Eq. (55) (lines 526–528).
- **Printed text and equations**:
  1. Line 525 cites Eq. (44) when referring to the width EOM Eq. (43), and Eq. (55) writes
     $$\Delta\ddot{x}_0 = \frac{12 E_K}{(\Delta\phi_0)^2} - \frac{12}{(\Delta\phi_0)^2}\Delta x_0\Bigl(\kappa + \frac{P_K^2}{(\Delta\phi_0)^2}\Bigr)\,.$$
  2. Line 523 prints $\omega_M^2 \approx 4.4$ for $\phi^4$ theory ($V(\phi) = \frac{1}{2}(1 - \phi^2)^2$).
- **Amended mathematics**:
  1. Eliminating $(\Delta\dot{x}_0)^2$ from Eq. (43) using $E_K = E_M^{N=1}$ (Eq. (45)) yields a $-\kappa$ contribution from the right-hand side of Eq. (43) and a second $-\kappa$ contribution from substituting the kinetic term, giving $2\kappa + P_K^2 / (\Delta\phi_0)^2 = (P_K^2 + m_K^2) / (\Delta\phi_0)^2$:
     $$\Delta\ddot{x}_0 = \frac{12 E_K}{(\Delta\phi_0)^2} - \frac{12}{(\Delta\phi_0)^2}\Delta x_0\Bigl(2\kappa + \frac{P_K^2}{(\Delta\phi_0)^2}\Bigr)\,.$$
     This matches the frequency in the paper's own general analytic solution in Eq. (56) (lines 530–533).
  2. For $\phi^4$ theory ($\kappa = 4/15$, $R_K = \sqrt{15/2}$, $m_K = \sqrt{32/15}$, $q_M = \sqrt{5/6}$), the exact mechanized Derrick frequency squared is $\omega_M^2 = m_K / q_M = 12 / R_K^2 = 8/5 = 1.6$ (whereas the continuum BPS value is $\omega_D^2 = M / Q = 12 / (\pi^2 - 6) \in (3, 3.2)$).
- **Lean verification & counterexamples**:
  - `MechKinkOneExact.mechKinkWidth_linearized_ode`, `MechKinkOneExact.mechKinkWidth_printed_ode_ne_on_static`
  - `Errata.erratum4a_mechKinkGenSol_ode_discrepancy_phi4` (every physical $(E_K, P_K)$ $\phi^4$ trajectory satisfies the $2\kappa$ ODE and violates the single-$\kappa$ ODE at all $t \in \mathbb{R}$)
  - `Errata.erratum4a_mechKinkStatic_ode_discrepancy_phi4` (on the static equilibrium $\Delta x_0 = R_K$, the printed $\kappa$ right-hand side evaluates to $6/R_K \neq 0$)
  - `Errata.mechKinkDerrickFreq_sq_phi4_bounds` ($\omega_M^2 = 8/5 \neq 22/5$).

---

### 5. Factor of `2` in the `N = 2` Static Interior Slope Equation

- **Source location**: `master2.tex` (`arXiv:2202.05675v2`), Section III.B, Eq. (59) (lines 575–577) and prose at line 579.
- **Printed equation and prose**: Eq. (59) writes $k_0 - k_1 + V(\phi_1)(1/k_0 - 1/k_1) = 0$, and the text at line 579 states that for $k_0 \neq k_1$ this reduces to $V(\phi_1) = k_0 k_1$.
- **Amended mathematics**: Varying $L_M$ with respect to $\phi_1$ yields
  $$\frac{1}{2}(k_0 - k_1) + V(\phi_1)\biggl(\frac{1}{k_0} - \frac{1}{k_1}\biggr) = 0\,,$$
  which reduces for $k_0 \neq k_1$ to $k_0 k_1 = 2 V(\phi_1)$. This matches both the paper's general-$N$ static equation $k_{a+1} k_a = 2 V(\phi_a)$ (Eq. (65), line 618) and the paper's exact $\phi^4$ $N = 2$ radical solutions in Eqs. (60)–(63) (lines 582–592).
- **Lean verification & counterexamples**:
  - `MechKinkTwoExact.mechStatic_N2_iff`, `MechKinkTwoExact.mechStatic_N2_slope_prod_iff`
  - `Errata.erratum5_phi4N2Plus_static_slope_factor_two`, `Errata.erratum5_phi4N2Minus_static_slope_factor_two` (verifying on both closed-form $\phi^4$ radical kinks `phi4N2PhiPlus` and `phi4N2PhiMinus` that $k_0 \neq k_1$, `MechStaticEOM` holds, $k_0 k_1 = 2 V(\phi_1)$, and both un-doubled forms fail).

---

### 6. Single-Segment vs. Two-Segment Vacuum-Plateau Decoupling (`N = 3` vs. `N ≥ 4`)

- **Source location**: `master2.tex` (`arXiv:2202.05675v2`), Section III.B footnote `[7]` (first footnote in Section III.B, line 557), Section IV.B (line 768), and Section V (lines 822–826).
- **Printed statement**: Lines 557 and 822–826 state that an $N = 3$ kink–antikink configuration separated by a single flat vacuum segment ($\phi_1 = \phi_2 = v_{\mathrm{mid}}$) is an exact dynamically decoupled solution of the equations of motion describing free moving $N = 1$ kinks.
- **Clarified mathematics**:
  - With $\phi_1, \phi_2$ held fixed at the vacuum $v_{\mathrm{mid}}$, the Lagrangian, energy, momentum, and all four position ($x_i$) Euler–Lagrange equations do decouple into an independent boosted $N = 1$ kink and anti-kink (`MechOscillonAsymptotics.mechLagrangian_N3_kink_antikink_split`, `MechOscillonAsymptotics.mechMovingKinkAntikink_N3_x_eom_and_energy`).
  - Under unconstrained variations in the full $(x, \phi)$ coordinates, however, the generalized force $\partial L_M / \partial \phi_1$ at the edge of a *single* flat segment is non-zero (`-((v_mid - v)/(2 w_1))(1 - v_1^2) ≠ 0`), because perturbing $\phi_1$ varies the adjacent non-flat kink segment while the flat middle segment contributes zero compensating force.
  - Full unconstrained decoupling—vanishing of both $\partial L_M / \partial \dot{\phi}_b$ and $\partial L_M / \partial \phi_b$—holds at any joint inside a **two-segment** vacuum plateau ($N \ge 4$, `MechOscillonAsymptotics.mechVacuumDoublePlateau_phi_zero`), while `mechEulerLagrange_vacuum_cluster_split` characterizes the decoupled $(x, \phi)$ equations away from the plateau boundary joints.
- **Lean verification & counterexamples**:
  - `MechOscillonAsymptotics.mechJointForcePhi_N3_kink_antikink` (proving `mechJointForcePhi V Vcal v v x xdot ![v_mid, v_mid] 0 0 ≠ 0` on a genuine boosted $N = 3$ $K\bar{K}$ pair)
  - `MechOscillonAsymptotics.mechVacuumDoublePlateau_phi_zero`, `MechOscillonAsymptotics.mechEulerLagrange_vacuum_cluster_split`.

## Source & Attribution

- **Title**: *"Mechanization of scalar field theory in 1+1 dimensions"*
- **Creators**: Filip Blaschke and Ondřej Nicolas Karpíšek
- **Source**: `master2.tex` (`arXiv:2202.05675v2`, submitted `2022-02-11`, updated `2022-05-17`; [https://arxiv.org/abs/2202.05675](https://arxiv.org/abs/2202.05675))
- **Original copyright**: Copyright (c) 2022 the author(s).
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/); full legal text at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Warranty disclaimer**: The original work and this adaptation are provided without warranties; see the CC BY 4.0 legalcode (`https://creativecommons.org/licenses/by/4.0/legalcode`).
- **Modification notice**: Adapted (AI-generated Lean 4 formalization); mathematical definitions, statements, and proofs were translated and formalized in Lean 4, with documented discrepancies corrected and witnessed in `## Formalization Notes` and `Errata.lean`. No endorsement by the original authors is implied.

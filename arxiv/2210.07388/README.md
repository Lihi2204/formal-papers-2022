# A Herglotz-Based Integrator for Nonholonomic Mechanical Systems (`arXiv:2210.07388v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, variational principles, contact-geometric
structure preservation, mechanical derivations, and discrete integrator equations of
**Elias Maciel, Inocencio Ortiz, and Christian E. Schaerer**, *"A Herglotz-based integrator for
nonholonomic mechanical systems"* (`arXiv:2210.07388v1`), verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record compiled mathematical statement discrepancies encountered while formalizing
Elias Maciel, Inocencio Ortiz, and Christian E. Schaerer,
*"A Herglotz-based integrator for nonholonomic mechanical systems"*, `arXiv:2210.07388v1`
(`Article-NonHolonomic_corrected_ARXIV.tex`), under standard Lean
axioms.

### 1. Steady Circular Rolling Condition for the Falling Disk (Section 4.4, Experiment 4)

- **Compiled source location (`arXiv:2210.07388v1`)**:
  `Article-NonHolonomic_corrected_ARXIV.tex`, Section 4.4, Experiment 4, unnumbered display on
  line 650, and Figures 17–20 captions on lines 665, 680, 687, and 694.
- **Printed statements**:
  In Section 4.4 (lines 649–651), for a falling rolling disk following a circular path at constant
  inclination $\theta = \theta_0$, precession rate $\dot{\phi} = \dot{\phi}_0$, and rolling rate
  $\dot{\psi} = \dot{\psi}_0$, the displayed condition reads
  \[
    (I_T - I_A - m R^2)^2 \sin(\theta_0) \dot{\theta}_0^2
      - (I_A + m R^2) \tan(\theta_0) \dot{\theta}_0 \dot{\psi}_0 - m g R = 0,
  \]
  while the captions of Figures 17–20 (lines 665, 680, 687, and 694) write
  \[
    \dot{\psi}_0
      = \frac{(I_T - I_A - m R^2) \sin(\theta_0) \dot{\phi}_0^2 - m g R}
             {(I_A + m R^2) \tan(\theta_0) \dot{\phi}_0}.
  \]
- **Note**:
  1. Along a circular path with constant inclination $\theta(t) \equiv \theta_0$, the inclination
     velocity is $\dot{\theta}_0 = 0$, so the literal display on line 650 (which writes
     $\dot{\theta}_0$ in place of $\dot{\phi}_0$ and squares the inertia factor
     $I_T - I_A - m R^2$) reduces to $-m g R = 0$, which admits no solution whenever $m, g, R > 0$.
  2. In Section 4.2 (line 410, potential $V = m g R \cos\theta$ on line 425, Lagrangian
     (4.10) on lines 428–432, and non-slipping constraints
     (4.11) on lines 437–440), $\theta$ denotes the inclination
     angle from the vertical axis ($\theta = 0$ upright, $\theta = \pi / 2$ fallen flat). Under
     this coordinate convention, projecting the conservative ($\alpha = 0$, $F = 0$) nonholonomic
     equations of motion onto the admissible inclination variation yields
     \[
       (I_T - I_A - m R^2) \cos(\theta_0) \sin(\theta_0) \dot{\phi}_0^2
         + (I_A + m R^2) \cos(\theta_0) \dot{\phi}_0 \dot{\psi}_0
         - m g R \sin(\theta_0) = 0,
     \]
     or equivalently, for $\cos(\theta_0) \neq 0$,
     \[
       (I_T - I_A - m R^2) \sin(\theta_0) \dot{\phi}_0^2
         + (I_A + m R^2) \dot{\phi}_0 \dot{\psi}_0
         - m g R \tan(\theta_0) = 0.
     \]
     By contrast, the caption formula on lines 665, 680, 687, and 694 corresponds to measuring the
     inclination angle $\tilde{\theta} = \frac{\pi}{2} - \theta$ from the horizontal plane with
     reversed spin sign $\tilde{\psi} = -\psi$ (where $\dot{\psi}_0$ diverges as the disk
     approaches the horizontal plane $\tilde{\theta} \to 0$, rather than at the upright vertical
     configuration $\theta \to 0$).
- **Lean counterexamples and repaired characterization**
  (`Papers/arxiv_2210_07388/FallingDiskKinematics.lean`, in `namespace Papers.arxiv_2210_07388`):
  - `not_experiment4_printedEq_at_constantInclination`: proves that for all $m, g, R > 0$,
    evaluating the literal display on line 650 along `diskSteadyCircularPath` (via `q t 2`,
    `deriv (fun τ ↦ q τ 2) t`, and `deriv (fun τ ↦ q τ 4) t`) is nonzero for every state and time.
  - `not_isSteadyCircularSolution_experiment4_captionPsiDot`: proves on the physical parameters of
    Experiment 4 ($m = 5$, $R = 1 / 2$, $I_A = \frac{1}{2} m R^2$, $I_T = \frac{1}{4} m R^2$,
    $g = 981 / 100$, $\theta_0 = 20\pi / 180$, $\dot{\phi}_0 = -3\pi / 10$) that the circular
    rolling trajectory initialized with the caption formula $\dot{\psi}_0$ satisfies neither
    `IsContinuousNonholonomicEL` nor `IsContinuousLagrangeDAlembertStationary` for
    (4.10) and (4.11) on any interval $[t_0, t_f]$ ($t_0 < t_f$).
  - `isSteadyCircularSolution_disk_iff`, `isSteadyCircularLagrangeDAlembert_disk_iff`,
    `isSteadyCircularSolution_disk_tan_iff`, and `isSteadyCircularSolution_experiment4_repaired`:
    prove the exact necessary and sufficient condition for steady circular rolling (both in Euler–
    Lagrange multiplier form and Lagrange–d'Alembert variational form) under the Section 4.2
    coordinates and instantiate the repaired Experiment 4 steady circular solution.

## Source & Attribution

- **Title**: *A Herglotz-based integrator for nonholonomic mechanical systems*
- **Author(s)**: Elias Maciel, Inocencio Ortiz, Christian E. Schaerer
- **Copyright**: Copyright © 2022 Elias Maciel, Inocencio Ortiz, Christian E. Schaerer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.07388 (`arXiv:2210.07388v1`, `arXiv:2210.07388`); arXiv math.NA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All declarations in `Papers/arxiv_2210_07388/` reside in `namespace Papers.arxiv_2210_07388` and
depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external
`megatheorem` axioms or open-conjecture hypotheses:

- **Shared geometric and variational foundations**:
  - Rigid-body orientations use `Matrix.specialOrthogonalGroup (Fin 3) ℝ` (`Mathlib`) and
    3D cross-product / Lie-algebra matrices (`Mathlib.LinearAlgebra.CrossProduct`,
    `TauCeti.LinearAlgebra.Matrix.CrossProduct`).
  - Continuous Lagrangian actions and smooth two-parameter fixed-endpoint variations use
    `TauCeti.lagrangianAction`, `TauCeti.IsActionStationary`,
    `TauCeti.Manifold.IsFixedEndpointVariation`, and `TauCeti.Manifold.variationField`
    (`TauCeti.Geometry.Symplectic.Hamiltonian.LagrangianAction`).
  - Canonical contact forms and contactomorphisms use `TauCeti.innerProductContactForm`,
    `Diffeomorph.IsContactomorphism`, `Diffeomorph.PreservesCoorientation`, and
    `Diffeomorph.IsStrictContactomorphism` (`TauCeti.Geometry.Contact`).
  - General forced and Cortés–Martínez nonholonomic discrete Lagrange–d'Alembert mechanics,
    unconstrained discrete Herglotz variational principles (on arbitrary real normed spaces `E`),
    and discrete contact Legendre momenta / contactomorphism preservation (on `V × V × ℝ`) live in
    `PaperLib.NumericalAnalysis.TimeIntegration.ContactIntegrator` (extending
    `PaperLib.NumericalAnalysis.TimeIntegration.VariationalIntegrator`), while the Section 3.3
    constrained discrete Herglotz integrator lives in
    `Papers/arxiv_2210_07388/DiscreteDiscretization.lean`.
- **Coordinate-chart and numerical-simulation scope**:
  - Sections 2 and 3 motivate variational mechanics on general smooth configuration manifolds $Q$
    before expressing nonholonomic constraints and Euler–Lagrange equations in local coordinates
    $(q, \dot{q}) \in \mathbb{R}^n \times \mathbb{R}^n$ (`A(q)\dot{q} + b(q) = 0` /
    `A(q)\dot{q} = 0`). Unconstrained discrete principles and contactomorphism theorems are proved
    on general real normed / inner product spaces; constrained continuous and discrete principles
    are formalized in coordinate charts `Fin n → ℝ`; and the rigid-body kinematics of the rolling
    sphere (Example 2.1) and falling rolling disk (Section 4.2) are formalized directly on
    `(Fin 2 → ℝ) × Matrix.specialOrthogonalGroup (Fin 3) ℝ` ($\mathbb{R}^2 \times \mathrm{SO}(3)$).
  - Floating-point MATLAB trajectory comparisons against `RKF45` and `ode15i` in Sections 4.3–4.4
    (Figures 4–20) are empirical numerical experiments; their exact symbolic initial-value setups,
    one-step/multi-step discrete rollouts over `ℝ`, time-dependent forcing (Experiment 3), and
    steady circular rolling characterization (Experiment 4; see `## Formalization Notes`) are formalized in
    Lean.

## Section-to-Module Mapping

| Paper section (`arXiv:2210.07388v1`) | Lean module | Main formalized results |
|:--- |:--- |:--- |
| Section 2 (Example 2.1, Defs. 2.2, 2.3, 2.6, Remark 2.4, Table 1) & Section 3.1 (eq. (3.1)) | `Papers/arxiv_2210_07388/ContinuousVariational.lean` | Rolling sphere on $\mathbb{R}^2 \times \mathrm{SO}(3)$ (`RollingSphereConfig`, `rollingSphereConfig_noSlip_iff`, `finrank_rollingSphereVelocitySubspace`); constrained Fundamental Lemma of Calculus of Variations (`fundamental_lemma_constrained_calc_var_iff`); continuous Hamilton (`isStationary_continuousAction_iff_eulerLagrange` on `TauCeti.IsActionStationary`), Lagrange–d'Alembert (`isStationary_lagrangeDAlembert_iff` on `TauCeti.Manifold.IsFixedEndpointVariation`), Remark 2.4 witness (`exists_perturbedCurve_violating_nonholonomic_constraint`), Banach-space IFT perturbed Herglotz action existence (`exists_continuousHerglotzAction_family`), and unconstrained/nonholonomic continuous Herglotz equivalences (`isStationary_continuousHerglotz_iff`, `isStationary_nonholonomicHerglotz_iff`). |
| Section 2 (eq. (2.4)), Section 3.2 (eqs. (3.2), (3.3)), & Section 3.3 (eq. (3.4)) | `PaperLib/NumericalAnalysis/TimeIntegration/ContactIntegrator.lean` & `Papers/arxiv_2210_07388/DiscreteDiscretization.lean` | Forced & nonholonomic discrete LA principles (`isStationary_forcedDiscreteLA_iff_isForcedDiscreteEulerLagrange`, `isStationary_nonholonomicForcedDiscreteLA_iff`), IFT perturbed discrete action families (`exists_discreteHerglotzAction_family`), local/terminal discrete Herglotz principles (`isDiscreteHerglotzLocalStationary_iff_isDiscreteHerglotzEL`, `isDiscreteHerglotzStationary_iff_isDiscreteHerglotzEL`), contactomorphism theorem (`isContactomorphism_of_discreteHerglotzStep`, `preservesCoorientation_of_discreteHerglotzStep`) in `ContactIntegrator.lean`; product discretization $\Psi = \Psi_1 \otimes \Psi_2$ (`contactProductDiscretize`), diagonal compatibility (`mem_discreteConstraintSet_leftPoint_diag`, `mem_discreteConstraintSet_midpoint_diag`), constrained discrete Herglotz principles (`IsConstrainedDiscreteHerglotzEL`, `isConstrainedDiscreteHerglotzLocalStationary_iff`, `isConstrainedDiscreteHerglotzStationary_iff`), and coordinate/first-order ($z_j$-only) bridges in `DiscreteDiscretization.lean`. |
| Section 3.2 & Remark 3.1 | `Papers/arxiv_2210_07388/DampedOscillatorContact.lean` | Global contact diffeomorphisms on $\mathbb{R}^3$ (`TauCeti.innerProductContactForm ℝ`) for first-order ($z_j$-only) and second-order (midpoint-action) Rayleigh-damped oscillator contact integrators (`isContactomorphism_dampedOscillatorFirstOrderStep`, `isContactomorphism_dampedOscillatorMidpointStep`), exact conformal factors `1 - α * h` and `(1 - α * h / 2) / (1 + α * h / 2)`, $N$-step stationary rollouts, concrete step-2 trajectory separation (`83 / 128` vs. `5 / 8`), and non-strict / non-contact negative witnesses. |
| Section 4.1 & Section 4.3 | `Papers/arxiv_2210_07388/FoucaultPendulum.lean` | Rotating-Earth planar Foucault pendulum energies (4.1) and 3D cross-product derivation of (4.2) (`foucaultCrossProduct_div_normSq_iff`), continuous LA (4.3) vs. Herglotz (4.5) residual and variational equivalences (`continuousHerglotzELResidual_foucault_eq_forcedELResidual`, `isNonholonomicHerglotzEL_foucault_iff_continuousNonholonomicEL`, `isStationary_foucaultContinuousHerglotz_iff_lagrangeDAlembert`), discrete LA and Herglotz Contact variational equivalences (`isStationary_foucaultLA_iff`, `isConstrainedDiscreteHerglotzStationary_foucault_iff`), identical discrete constraints (`foucaultLA_and_contact_same_discreteConstraint`), unique closed-form step solvers (`existsUnique_foucaultLAStep`, `existsUnique_foucaultContactStep`), and 1851 Paris Observatory Experiment 2 benchmark (`parisObservatoryBenchmark_contactIntegrator`). |
| Section 4.2 & Section 4.4 (Experiment 4) | `Papers/arxiv_2210_07388/FallingDiskKinematics.lean` | Euler-angle rigid-body orientation `diskOrientationSO3` on $\mathbb{R}^2 \times \mathrm{SO}(3)$ (`FallingDiskConfig`), $\mathrm{SO}(3)$ derivation of angular velocity (`pullback_deriv_diskOrientationSO3`), 3D contact no-slip derivation of (4.11) (`deriv_diskCenter3D_eq_cross_iff_nonSlipping`), 3D derivation of (4.10) (`diskLagrangian_eq_rigidBody3D`), global full row rank & explicit kernel basis of `diskConstraintMatrix`, sharp steady circular rolling characterization (`isSteadyCircularSolution_disk_iff`, `isSteadyCircularLagrangeDAlembert_disk_iff`, `isSteadyCircularSolution_disk_tan_iff`), repaired Experiment 4 solution, and counterexamples documented in `## Formalization Notes`. |
| Section 4.2, Section 4.4 (Experiments 1 & 3), & Appendix A | `Papers/arxiv_2210_07388/FallingDiskIntegrator.lean` | Midpoint/trapezoidal discrete falling-disk contact Lagrangian (`diskDiscreteLagrangianPanel`), verbatim formalization of all five Appendix A equations (A.1)–(A.5) (`IsFallingDiskAppendixIntegrator`), autonomous and nonautonomous ($F(t_k)$) constrained discrete Herglotz variational equivalences (`isConstrainedDiscreteHerglotzStationary_fallingDisk_iff`, `isPanelConstrainedDiscreteHerglotzStationary_fallingDisk_iff`, `isPanelConstrainedDiscreteHerglotzStationary_experiment3_iff`), and Experiment 1 physical rolling and sharpness witnesses. |
| Umbrella export | `Papers/arxiv_2210_07388.lean` | Re-exports all six modules of `Papers.arxiv_2210_07388`. |

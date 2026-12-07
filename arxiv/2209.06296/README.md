# Formalization of `arXiv:2209.06296v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of J. Antonio García and R. Abraham Sánchez-Isidro,
*$\sqrt{T\bar{T}}$-deformed oscillator inspired by ModMax* (`arXiv:2209.06296v2`).

## Source & Attribution

- **Title**: *$\sqrt{T\bar{T}}$-deformed oscillator inspired by ModMax*
- **Author(s)**: J. Antonio García, R. Abraham Sánchez-Isidro
- **Copyright**: Copyright © 2022 J. Antonio García, R. Abraham Sánchez-Isidro (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.06296 (`arXiv:2209.06296v2`); arXiv hep-th (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Canonical Carriers

- **Canonical carriers**:
  - 2D configuration and momentum spaces: `EuclideanSpace ℝ (Fin 2)` with the $90^\circ$
    isometric rotation `rot90` representing $\epsilon^{ij}$.
  - Phase space, symplectic mechanics, Legendre transform, and variational calculus:
    `TauCeti.strongDualCotangentSymplecticForm`, `poissonBracket`, `hamiltonianVectorField`,
    `linearLegendreMap`, `legendreHamiltonian`, `eulerLagrange_of_hasDerivAt_hamiltonianVectorField`,
    `energy_eq_of_eulerLagrange`, `noetherCharge`, `IsActionStationary`, and
    `isActionStationary_iff_eulerLagrange`.
  - Linearized phase-space propagator and $2\gamma$ deformation maps:
    `Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ`, `NormedSpace.exp`, and `Matrix.fromBlocks`.
  - 3D Hamiltonian nonlinear electrodynamics: `EuclideanSpace ℝ (Fin 3)` with `crossProduct`.
  - 4D covariant Lagrangian nonlinear electrodynamics: `Matrix (Fin 4) (Fin 4) ℝ`, `minkowskiEta`,
    and `hodgeDual4D`.
- **Coverage**: Formalizes the mathematical content of Sections 1–7, Footnotes 1–2, Appendices
  A–D, and the parameter regimes of Figures 1 and 2 (`figure1_joint_nonvacuity` and
  `figure2_joint_nonvacuity`). Numerical rendering of the trajectory and energy-transfer plots in
  Figures 1–2 of `arXiv:2209.06296v2` is outside the theorem-proving scope, while the exact
  initial-data regimes and qualitative dynamical properties plotted there are verified formally.

## Formalization Notes

Ten minor typographical or sign/factor discrepancies in the compiled LaTeX source of
`arXiv:2209.06296v2` (`2209.06296v2.tex`) were identified during
formalization. For each item, a disproof on genuine intended-domain witnesses under all standing
hypotheses is formalized in [`Errata.lean`](Papers/arxiv_2209_06296/Errata.lean) alongside the repaired theorem in the
corresponding module:

1. **`2209.06296v2.tex:224` (Section 2.2, Poisson bracket $[p^i, j_0]$)**:
   The preprint writes $[p^i, j_0] = -\epsilon^{ij} p^j$, whereas $j_0 = \epsilon^{kl} p^k q^l$
   (`rotCharge`, with $\epsilon^{01} = +1$ matching $[q^i, j_0] = +\epsilon^{ij} q^j$ on the same
   line) yields $[p^i, j_0] = +\epsilon^{ij} p^j = (\mathrm{rot90}\, p)_i$.
   - Witness: `Papers.arxiv_2209_06296.erratum_L224_mom_rotCharge_sign` ([`Errata.lean`](Papers/arxiv_2209_06296/Errata.lean)).
   - Repaired theorem: `Papers.arxiv_2209_06296.poissonBracket_momObs_rotCharge`
     ([`HamiltonianSymmetries.lean`](Papers/arxiv_2209_06296/HamiltonianSymmetries.lean)).

2. **`2209.06296v2.tex:397` (Section 3, linearized solution matrix equation)**:
   The preprint writes $\dot{z}^a = D^{ab} z_0^b$ with $D(t) = e^{C t}$, placing an extraneous
   time-derivative dot on the left-hand side; the solution $z(t) = D(t) z_0$ instead satisfies
   $\dot{z}(t) = C z(t) = (C D(t)) z_0$.
   - Witness: `Papers.arxiv_2209_06296.erratum_L397_linearized_ode_dot` ([`Errata.lean`](Papers/arxiv_2209_06296/Errata.lean)).
   - Repaired theorem: `Papers.arxiv_2209_06296.hasDerivAt_hamPropD_mulVec`
     ([`HamiltonianIntegration.lean`](Papers/arxiv_2209_06296/HamiltonianIntegration.lean)).

3. **`2209.06296v2.tex:604` (Section 6.2, Footnote 2, $2\gamma$ Lagrangian gradient identity)**:
   The footnote writes $L(2\gamma) = -\frac{1}{2}\left(\|\partial L/\partial \dot{q}\|^2 -
   \|\partial L/\partial q\|^2\right)$. Under $L_0 = \frac{1}{2}(\|v\|^2 - \|q\|^2)$ and
   $L(\gamma) = L_0\cosh\gamma + \sinh\gamma \sqrt{E_0^2 - J_0^2}$, the leading coefficient is
   $+\frac{1}{2}$.
   - Witness: `Papers.arxiv_2209_06296.erratum_L604_lagrangian_two_mul_sign` ([`Errata.lean`](Papers/arxiv_2209_06296/Errata.lean)).
   - Repaired theorem: `Papers.arxiv_2209_06296.deformedLagrangian_two_mul_eq_norm_grad`
     ([`DeformationMap.lean`](Papers/arxiv_2209_06296/DeformationMap.lean)).

4. **`2209.06296v2.tex:818` (Section 7.2, configuration-space Hannay angle $\Theta_H$)**:
   The preprint writes $\Theta_H = 2\pi\left(1 - \frac{\rho\sinh\gamma}{\sqrt{\sigma^2 - \rho^2}}\right)$
   in terms of $(\sigma, \rho) = (E_0, J_0)$. Because $C_2 = -B/A$ gives $1 + B/A = 1 - C_2$, the
   exact configuration-space expression has a plus sign:
   $\Theta_H = 2\pi\left(1 + \frac{\rho\sinh\gamma}{\sqrt{\sigma^2 - \rho^2}}\right)$.
   - Witnesses: `Papers.arxiv_2209_06296.erratum_L818_hannay_angle_sign`,
     `erratum_L818_hannay_angle_sign_witness` ([`Errata.lean`](Papers/arxiv_2209_06296/Errata.lean)).
   - Repaired theorem: `Papers.arxiv_2209_06296.hannayAngle_lagrangianMomentum`
     ([`DynamicalProperties.lean`](Papers/arxiv_2209_06296/DynamicalProperties.lean)).

5. **`2209.06296v2.tex:822` (Section 7.2, covariant derivative connection argument)**:
   The preprint writes $D v^i = \dot{v}^i + \frac{C_2}{C_1} \epsilon^{ij} q^j$ with $q^j$ in place
   of the differentiated vector $v^j$. The covariant time derivative satisfying $D^2 q =
   -(C_1^2)^{-1} q$ along solutions is $D u^i = \dot{u}^i + \frac{C_2}{C_1} \epsilon^{ij} u^j$.
   - Witness: `Papers.arxiv_2209_06296.erratum_L822_covDeriv_connection_arg` ([`Errata.lean`](Papers/arxiv_2209_06296/Errata.lean)).
   - Repaired definition & theorem: `Papers.arxiv_2209_06296.covDerivCurve`,
     `covDeriv_twice_lagrangianSolQ` ([`DynamicalProperties.lean`](Papers/arxiv_2209_06296/DynamicalProperties.lean)).

6. **`2209.06296v2.tex:826` (Section 7.2, covariant-derivative Lagrangian)**:
   The preprint writes $L = C_1 \|D q\|^2 - \frac{1}{C_1} \|q\|^2$, omitting the factor $\frac{1}{2}$
   in both terms; the exact identity is $L = \frac{1}{2} C_1 \|D q\|^2 - \frac{1}{2 C_1} \|q\|^2$.
   - Witness: `Papers.arxiv_2209_06296.erratum_L826_covDeriv_lagrangian_factor` ([`Errata.lean`](Papers/arxiv_2209_06296/Errata.lean)).
   - Repaired theorem: `Papers.arxiv_2209_06296.deformedLagrangian_eq_covDerivVec`
     ([`DynamicalProperties.lean`](Papers/arxiv_2209_06296/DynamicalProperties.lean)).

7. **`2209.06296v2.tex:974` (Appendix C, momentum continuity)**:
   The equation writes $\mathcal{P}_i = -\partial_j T^j_{\ i}$, omitting the time-derivative dot on
   the momentum density $\mathcal{P}_i$.
   - Witness: `Papers.arxiv_2209_06296.erratum_L974_momentum_continuity_missing_dot`
     ([`Errata.lean`](Papers/arxiv_2209_06296/Errata.lean)).
   - Repaired theorem: `Papers.arxiv_2209_06296.momentum_continuity_canonical`
     ([`ModMaxMaxwell.lean`](Papers/arxiv_2209_06296/ModMaxMaxwell.lean)).

8. **`2209.06296v2.tex:979` (Appendix C, spatial stress-tensor index placement)**:
   The printed spatial stress tensor uses $-D^i E_j - H^i B_j$ (`emStressTensor`) in place of the
   canonical $-D^i E_j - B^i H_j$ (`canonicalEmStressTensor`). For rotation-invariant 3D ModMax
   electrodynamics (`modMaxHamiltonian3D γ` with $\gamma \ne 0$), `emStressTensor` fails to be
   symmetric (`erratum_L979_stress_tensor_index_swap`), and on the smooth rotation-invariant
   quadratic theory $\mathcal{H}(\mathbf{D}, \mathbf{B}) = \frac{1}{2}\|\mathbf{D} +
   \mathbf{B}\|^2$ a static sourceless solution violates momentum continuity
   $\dot{\mathcal{P}}_i = -\partial_j T^j_{\ i}$ for `emStressTensor`
   (`erratum_L979_momentum_continuity_fails`), whereas `canonicalEmStressTensor` is symmetric and
   satisfies momentum continuity for every $C^2$ theory.
   - Witnesses: `Papers.arxiv_2209_06296.erratum_L979_stress_tensor_index_swap`,
     `erratum_L979_momentum_continuity_fails` ([`Errata.lean`](Papers/arxiv_2209_06296/Errata.lean)).
   - Repaired theorems: `Papers.arxiv_2209_06296.canonicalEmStressTensor_isSymm_iff`,
     `momentum_continuity_canonical` ([`ModMaxMaxwell.lean`](Papers/arxiv_2209_06296/ModMaxMaxwell.lean)).

9. **`2209.06296v2.tex:1094` (Appendix D, 4D Gaillard–Zumino PDE)**:
   The printed PDE carries an extraneous factor of $4$ on the left-hand side:
   $4(\mathcal{L}_S^2 - \mathcal{L}_P^2) P - 8\mathcal{L}_S \mathcal{L}_P S = P$. Because
   $\tilde{E}_{\mu\nu} E^{\mu\nu} = 4\bigl[(\mathcal{L}_S^2 - \mathcal{L}_P^2) P -
   2\mathcal{L}_S \mathcal{L}_P S\bigr]$ and $\tilde{F}_{\mu\nu} F^{\mu\nu} = 4 P$, dividing by
   $4$ yields $(\mathcal{L}_S^2 - \mathcal{L}_P^2) P - 2\mathcal{L}_S \mathcal{L}_P S = P$.
   - Witness: `Papers.arxiv_2209_06296.erratum_L1094_gaillard_zumino_factor` ([`Errata.lean`](Papers/arxiv_2209_06296/Errata.lean)).
   - Repaired theorem: `Papers.arxiv_2209_06296.gaillard_zumino_duality_iff`
     ([`ModMaxLagrangian.lean`](Papers/arxiv_2209_06296/ModMaxLagrangian.lean)).

10. **`2209.06296v2.tex:1099` (Appendix D, factorized 4D Gaillard–Zumino PDE)**:
    Inheriting the factor of $4$ above, the conformal factorized PDE is printed as
    $4(\sqrt{S^2 + P^2}\,\mathcal{L}_S - \mathcal{L})(\sqrt{S^2 + P^2}\,\mathcal{L}_S +
    \mathcal{L}) = P^2$; the exact equation is
    $(\sqrt{S^2 + P^2}\,\mathcal{L}_S - \mathcal{L})(\sqrt{S^2 + P^2}\,\mathcal{L}_S +
    \mathcal{L}) = P^2$.
    - Witness: `Papers.arxiv_2209_06296.erratum_L1099_factorized_gaillard_zumino_factor`
      ([`Errata.lean`](Papers/arxiv_2209_06296/Errata.lean)).
    - Repaired theorem: `Papers.arxiv_2209_06296.conformal_gaillard_zumino_factorized_iff`
      ([`ModMaxLagrangian.lean`](Papers/arxiv_2209_06296/ModMaxLagrangian.lean)).

## Module Map

| Module | Contents & Source Correspondence |
| :--- | :--- |
| [`../arxiv_2209_06296.lean`](Papers/arxiv_2209_06296/) | Root umbrella importing and re-exporting all 12 submodules |
| [`Basic.lean`](Papers/arxiv_2209_06296/Basic.lean) | Sec. 1–4: invariants $(E_0, J_0, s_0, j_0, P)$, all-orders $L(\gamma)$ & $H(\gamma)$, $\gamma$-flow equations, $\gamma = 0$ reductions, $SO(2)$ phase-space duality, and $(A, B)$, $(C_1, C_2)$ |
| [`PerturbativeFlow.lean`](Papers/arxiv_2209_06296/PerturbativeFlow.lean) | Sec. 2.1–2.2: recursive finite-order $\sqrt{T\overline{T}}$ flows, integral flow equations, low-order $L_k, H_k, E_k, J_k, s_k, j_k$, ratio invariance $s_k / j_k$, and $k \to \infty$ convergence |
| [`HamiltonianSymmetries.lean`](Papers/arxiv_2209_06296/HamiltonianSymmetries.lean) | Sec. 2.2 & App. B: canonical cotangent bundle embedding, Poisson brackets, deformed symmetry generators, homogeneity, and $(A, B)$ partial derivatives and gradient cancellations |
| [`HamiltonianIntegration.lean`](Papers/arxiv_2209_06296/HamiltonianIntegration.lean) | Sec. 3, 4 & App. B: Poisson involution, $4 \times 4$ generator splitting $C = C_A + C_B$, matrix-exponential factorization $D = D_A D_B$, and exact trajectories |
| [`LegendreTransform.lean`](Papers/arxiv_2209_06296/LegendreTransform.lean) | Sec. 2.1, 4 & App. A: homogeneous core $\bar{L}$, $(C_1, C_2)$ gradient cancellations, canonical Legendre map, Noether energy/angular momentum, direct Euler–Lagrange conservation of $(C_1, C_2)$, and $(C_1, C_2) \leftrightarrow (A, B)$ inversion |
| [`LagrangianIntegration.lean`](Papers/arxiv_2209_06296/LagrangianIntegration.lean) | Sec. 4, 5 & App. A: velocity Hessian $W^{ik}$, full second-order Euler–Lagrange reduction, exact trajectories, stationary action, and non-conservation of $(E_0, J_0)$ |
| [`DeformationMap.lean`](Papers/arxiv_2209_06296/DeformationMap.lean) | Sec. 6: Hamiltonian & Lagrangian $2\gamma$ deformation maps, $4 \times 4$ metric congruence $M^T g M = Q(2\gamma)$, and $2\gamma$ gradient-norm identities |
| [`ModMaxMaxwell.lean`](Papers/arxiv_2209_06296/ModMaxMaxwell.lean) | App. C (part 1): 3D sourceless nonlinear Maxwell PDEs, energy and canonical momentum continuity, stress-tensor symmetry/trace, and Lorentz, conformal, and duality conditions |
| [`ModMaxHamiltonian.lean`](Papers/arxiv_2209_06296/ModMaxHamiltonian.lean) | App. C (part 2): reduction to $(s, p)$ / $(u, v)$ PDEs, generalized Born–Infeld–ModMax family, strong/weak field limits, and symmetries of `modMaxHamiltonian3D` |
| [`ModMaxLagrangian.lean`](Papers/arxiv_2209_06296/ModMaxLagrangian.lean) | App. D: 4D covariant formalism, Bessel–Hagen conformal trace, Bianchi identity, Gaillard–Zumino duality PDEs, Jacobian, hyperbolic ansatz, and 4D ModMax symmetries |
| [`DynamicalProperties.lean`](Papers/arxiv_2209_06296/DynamicalProperties.lean) | Sec. 2.1 & Sec. 7: integral action flow, slow-envelope energy-transfer beat & quarter-period swap, Hannay angle, covariant derivative, and joint intended-domain non-vacuity |
| [`Errata.lean`](Papers/arxiv_2209_06296/Errata.lean) | Compiling canonical-carrier counterexamples for all 10 statement discrepancies in `arXiv:2209.06296v2` |

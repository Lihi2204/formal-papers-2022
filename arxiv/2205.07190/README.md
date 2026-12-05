# Thermodynamically Consistent Diffuse Interface Model for Cell Adhesion and Aggregation (`arXiv:2205.07190v1`)

Formalization in Lean 4 of every mathematical definition, lemma, and energy dissipation theorem of Lingyue Shen, Ping Lin, Zhiliang Xu, and Shixin Xu, *Thermodynamically Consistent Diffuse Interface Model for Cell Adhesion and Aggregation* (`arXiv:2205.07190v1`, 2022-05-15).

## Source & Attribution

- **Title**: Thermodynamically Consistent Diffuse Interface Model for Cell Adhesion and Aggregation
- **Authors**: Lingyue Shen, Ping Lin, Zhiliang Xu, Shixin Xu
- **Copyright**: Copyright © 2022 Lingyue Shen, Ping Lin, Zhiliang Xu, Shixin Xu
- **Source**: <https://arxiv.org/abs/2205.07190> (`arXiv:2205.07190v1`, 2022-05-15)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided without warranties of any kind under Section 5 of CC BY 4.0 (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization and accompanying documentation (`README.md`) are an AI-generated adapted work translating and formalizing the mathematical definitions, lemmas, and theorems of `arXiv:2205.07190v1` into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers every mathematical definition, lemma, and theorem in `arXiv:2205.07190v1` (`main.tex`), organized into six modular Lean 4 leaves under `namespace Papers.arxiv_2205_07190`:

1. **Local Free-Energy Potentials (`Potentials.lean`)** (Section 2.1, `\eqref{free energy phi}`–`\eqref{potential energy}`, lines 288–341; Section 3.1, lines 648–672):
   - Ginzburg–Landau double-well potential $W(s) = \frac{1}{4}(s^2 - 1)^2$, its classical derivatives $W'(s) = (s^2 - 1)s$ and $W''(s) = 3s^2 - 1$, and exact midpoint algebraic difference quotients.
   - Lennard-Jones-type overlap distances $d_1(a,b) = (a-1)(b-1)$, $d_2(a,b) = (a+1)(b+1)$, two-phase potential $H_2(q_1,q_2;a,b)$, multi-phase potential $H(q_1,q_2;\Phi) = \sum_{i<j} H_2(q_1,q_2;\phi_i,\phi_j)$, partial derivatives, and exact telescoping discrete slopes.
2. **Smooth-Domain Vector & Tensor Calculus (`Calculus.lean`)**:
   - Outward unit normal $\mathbf{n} = -\nabla \rho$, normal derivative $\partial_{\mathbf{n}}\phi$, tangential projection $\mathbf{v}_\tau$, surface gradient $\nabla_\Gamma \phi$, and boundary material derivative $\dot{\phi}$.
   - Matrix divergence integration by parts (`integral_inner_matDiv_eq`), smooth surface projection $\delta_\varepsilon(\phi)\mathcal{P}(\nabla\phi)$, vanishing of convective and pressure work for divergence-free no-penetration velocity fields, and differentiation under the integral sign on smooth bounded domains.
3. **Discrete Midpoint Integration-by-Parts Lemmas (`DiscreteLemmas.lean`)** (Section 3.1, lines 692–713):
   - Surface area functional $S(\phi)$ and discrete midpoint identity (`discreteSurfaceEnergy_identity`, Lemma `\label{lma:1}`).
   - Phase curvature $f(\phi)$, bending variation $g(\phi)$, and discrete midpoint bending identities (`discreteBendingEnergy_identity_general` and `discreteBendingEnergy_identity`, Lemma `\label{lma:2}`).
4. **Continuous Dimensionless Energy Dissipation Law (`ContinuousEnergyLaw.lean`)** (Section 2.2, `\eqref{sys_nd}`–`\eqref{bd_nd}`, lines 515–613):
   - Dimensionless kinetic, cell, and wall energies (`kineticEnergy`, `cellEnergy`, `wallEnergy`, `continuousTotalEnergy`), boundary chemical potential $L(\phi_i)$, and dissipation rate $\mathcal{D}_{cont}$.
   - Individual balance identities (`hasDerivAt_kineticEnergy`, `cahnHilliard_chemical_pairing`, `hasDerivAt_cellAndWallEnergy`, `inextensibility_multiplier_pairing`), Theorem 2.1 (`\label{thm:edp}`, `\eqref{energye3}`: `hasDerivAt_continuousTotalEnergy`, `hasDerivAt_continuousTotalEnergy_nonpos`), and a concrete non-vacuity witness on the unit disk (`isContinuousPhaseFieldFlow_quiescent_witness`).
5. **Time-Discrete Energy Stability Law (`DiscreteEnergyLaw.lean`)** (Section 3.1, `\eqref{sys_nd_dis}`–`\eqref{bd_nd_dis}`, lines 621–745):
   - Discrete energies, discrete dissipation $\mathcal{D}_{dis}$, intermediate pairing identities (`discreteKineticPairing_eq`, `discreteChemicalPotentialPairing_eq`, `discretePhaseFieldPairing_eq`, `discreteMultiplierPairing_eq`), Theorem 3.1 (`\label{energyTh_dis}`, `\eqref{energye3_dis}`: `discreteTotalEnergy_sub_eq`, `discreteTotalEnergy_le`), and a concrete non-vacuity witness (`isDiscreteMidpointStep_quiescent_witness`).
6. **Fully Discrete $C^0$ Finite Element Scheme & Optical Tweezers (`FullyDiscreteScheme.lean`)** (Section 3.2, `\eqref{sys_nd_fully_dis_weak}`, lines 746–769; Section 4.1, lines 780–795):
   - Mixed $C^0$ finite element weak formulation with auxiliary curvature variable $f_{i,h}$ (`IsFullyDiscreteWeakStep`), its discrete energy dissipation identity (`fullyDiscreteWeakStep_energy_law`), and a concrete non-vacuity witness (`isFullyDiscreteWeakStep_quiescent_witness`).
   - Optical-tweezers interaction potential $H_{tw}$ and stretching force $\mathbf{F}$ (`opticalTweezersPotential`, `opticalTweezersForce`, `opticalTweezersForce_eq_zero_of_disjoint_support` in Section 4.1; Sections 4.1–4.4 also present numerical simulation parameter sets and figures illustrating the calibrated scheme).

## Formalization Notes

Six minor repairable discrepancies were identified in `main.tex` (`arXiv:2205.07190v1`), each documented below together with its compiling counterexample and repaired formalization in `Papers.arxiv_2205_07190`:

1. **Diffusion sign in the continuous and time-discrete Cahn–Hilliard equations** (`main.tex:519` `\eqref{sys_nd}` and `main.tex:628` `\eqref{sys_nd_dis}`, `arXiv:2205.07190v1`):
   - Equations `\eqref{sys_nd}` and `\eqref{sys_nd_dis}` write $\partial_t \phi_i + (\mathbf{u}\cdot\nabla)\phi_i = -\mathcal{M}\Delta\mu_i$ and $\frac{\phi_i^{n+1}-\phi_i^n}{\Delta t} + (\mathbf{u}^{n+1/2}\cdot\nabla)\phi_i^{n+1/2} = -\mathcal{M}\Delta\mu_i^{n+1/2}$, whereas the dimensional system `\eqref{assumption_det}` (`main.tex:443`) and the energy pairing derivations `\eqref{phit1}` (`main.tex:589`) and `\eqref{phit_dis}` (`main.tex:735-736`) use $+\mathcal{M}\Delta\mu_i$. Testing against $\frac{\mu_i}{Re}$ under $\partial_{\mathbf{n}}\mu_i = 0$ on $\partial\Omega$ with $-\mathcal{M}\Delta\mu_i$ reverses the sign of the mobility term.
   - **Counterexample & Repair**: `Papers.arxiv_2205_07190.continuousCahnHilliard_sign_counterexample` (`ContinuousEnergyLaw.lean`) exhibits a smooth radial profile on $B(0,1) \subset \mathbb{R}^2$ violating `\eqref{phit1}` under $-\mathcal{M}\Delta\mu_i$. `Papers.arxiv_2205_07190.IsContinuousPhaseFieldFlow` (`ContinuousEnergyLaw.lean`) and `Papers.arxiv_2205_07190.IsDiscreteMidpointStep` (`DiscreteEnergyLaw.lean`) use $+\mathcal{M}\Delta\mu_i$ and $+\mathcal{M}\Delta\mu_i^{n+1/2}$, restoring Theorem 2.1 (`Papers.arxiv_2205_07190.hasDerivAt_continuousTotalEnergy`) and Theorem 3.1 (`Papers.arxiv_2205_07190.discreteTotalEnergy_sub_eq`).

2. **Boundary condition $f^{n+1/2} = 0$ in Lemma `\label{lma:2}`** (`main.tex:704-713`, `arXiv:2205.07190v1`):
   - Lemma `\label{lma:2}` states $\int_\Omega g(\phi^{n+1},\phi^n)(\phi^{n+1}-\phi^n)\,d\mathbf{x} = \int_\Omega \frac{1}{2\varepsilon}((f^{n+1})^2 - (f^n)^2)\,d\mathbf{x} - \int_{\partial\Omega_w} \partial_{\mathbf{n}} f^{n+1/2}(\phi^{n+1}-\phi^n)\,ds$ without repeating $f^{n+1/2} = 0$ on $\partial\Omega_w$ from `\eqref{bd_nd_dis}` (`main.tex:643`), leaving an additional Green's second identity boundary term $\int_{\partial\Omega_w} f^{n+1/2}\partial_{\mathbf{n}}(\phi^{n+1}-\phi^n)\,ds$.
   - **Counterexample & Repair**: `Papers.arxiv_2205_07190.discreteBendingEnergy_counterexample_nonzero_boundary` (`DiscreteLemmas.lean`) constructs smooth fields on $B(0,1) \subset \mathbb{R}^2$ where the unconditioned identity fails. `Papers.arxiv_2205_07190.discreteBendingEnergy_identity_general` (`DiscreteLemmas.lean`) establishes the general identity with the extra boundary term, and `Papers.arxiv_2205_07190.discreteBendingEnergy_identity` (`DiscreteLemmas.lean`) establishes Lemma `\label{lma:2}` under $f^{n+1/2} = 0$ on $\partial\Omega$.

3. **Non-telescoping midpoint coupling in the discrete multi-phase interaction slope** (`main.tex:651-652` and `main.tex:661-666`, `arXiv:2205.07190v1`):
   - Evaluating partner phases $j \ne i$ at $\phi_j^{n+1/2}$ in $H_i^k$ prevents $\sum_{i=1}^N \frac{H_i^{n+1}-H_i^n}{\phi_i^{n+1}-\phi_i^n}(\phi_i^{n+1}-\phi_i^n)$ from telescoping to $H(\Phi^{n+1}) - H(\Phi^n)$ when multiple phases evolve simultaneously.
   - **Counterexample & Repair**: `Papers.arxiv_2205_07190.discreteMultiInteraction_midpoint_sum_ne` (`Potentials.lean`) proves the discrepancy for $N = 2$ with $(\phi_1^n, \phi_2^n) = (0, 0)$ and $(\phi_1^{n+1}, \phi_2^{n+1}) = (1, 1)$. `Papers.arxiv_2205_07190.telescopingMultiInteractionSlope` and `Papers.arxiv_2205_07190.sum_telescopingMultiInteractionSlope_mul_sub` (`Potentials.lean`) use the symmetric arithmetic average of partner factors between time levels $n$ and $n+1$, telescoping identically in Theorem 3.1 and the fully discrete scheme.

4. **Midpoint vs. trapezoidal evaluation in the discrete surface-area penalty** (`main.tex:630` `\eqref{sys_nd_dis}`, `main.tex:640` `\eqref{bd_nd_dis}`, and `main.tex:758-762` `\eqref{sys_nd_fully_dis_weak}`, `arXiv:2205.07190v1`):
   - Because $S(\phi)$ is quartic in $\phi$ and quadratic in $\nabla\phi$, $S(\phi_i^{n+1/2}) \ne \frac{1}{2}(S(\phi_i^{n+1}) + S(\phi_i^n))$ in general, so evaluating the penalty coefficient at $S(\phi_i^{n+1/2})$ does not telescope to $\frac{(S(\phi_i^{n+1})-S_{0,i})^2 - (S(\phi_i^n)-S_{0,i})^2}{2S_{0,i}}$.
   - **Counterexample & Repair**: `Papers.arxiv_2205_07190.surfaceAreaFunctional_midpoint_ne` (`DiscreteEnergyLaw.lean`) exhibits the inequality on $B(0,1) \subset \mathbb{R}^2$. `Papers.arxiv_2205_07190.IsDiscreteMidpointStep`, `Papers.arxiv_2205_07190.discreteBoundaryChemicalPotential`, `Papers.arxiv_2205_07190.weakBoundaryChemicalPotential`, and `Papers.arxiv_2205_07190.IsFullyDiscreteWeakStep` use $\frac{1}{2}(S(\phi_i^{n+1}) + S(\phi_i^n))$ for exact telescoping.

5. **Summation order in the boundary relaxation dissipation term of Theorem 3.1** (`main.tex:682` `\eqref{energye3_dis}`, `arXiv:2205.07190v1`):
   - Equation `\eqref{energye3_dis}` writes $-\frac{1}{\kappa}\|\sum_{i=1}^N L(\phi_i^{n+1/2})\|_w^2$ with the sum inside the $L^2(\partial\Omega_w)$ norm, whereas summing $\kappa\dot{\phi}_i^{n+1/2} = -L(\phi_i^{n+1/2})$ yields $-\frac{1}{\kappa}\sum_{i=1}^N \|L(\phi_i^{n+1/2})\|_w^2$.
   - **Counterexample & Repair**: `Papers.arxiv_2205_07190.boundaryNorm_sum_sq_ne` (`DiscreteEnergyLaw.lean`) proves the discrepancy on $B(0,1) \subset \mathbb{R}^2$ for $N = 2$. `Papers.arxiv_2205_07190.discreteDissipation`, `Papers.arxiv_2205_07190.discreteTotalEnergy_sub_eq`, `Papers.arxiv_2205_07190.weakDissipation`, and `Papers.arxiv_2205_07190.fullyDiscreteWeakStep_energy_law` place the sum outside the boundary integral.

6. **Midpoint vs. trapezoidal evaluation of $W'$ in the fully discrete weak scheme** (`main.tex:763` `\eqref{sys_nd_fully_dis_weak}`, `arXiv:2205.07190v1`):
   - Defining $f_{i,h}^{n+1/2}$ via $\frac{1}{\varepsilon}W'(\phi_{i,h}^{n+1/2})$ prevents telescoping with $\frac{W(\phi_{i,h}^{n+1}) - W(\phi_{i,h}^n)}{\phi_{i,h}^{n+1} - \phi_{i,h}^n}$ because $W'(s) = s^3 - s$ is nonlinear.
   - **Counterexample & Repair**: `Papers.arxiv_2205_07190.doubleWellDeriv_midpoint_ne` (`FullyDiscreteScheme.lean`) verifies $W'(\frac{2+0}{2}) \ne \frac{1}{2}(W'(2) + W'(0))$. `Papers.arxiv_2205_07190.IsFullyDiscreteWeakStep` and `Papers.arxiv_2205_07190.fullyDiscreteWeakStep_energy_law` (`FullyDiscreteScheme.lean`) state the weak curvature equations at time levels $n+1$ and $n$ so that $f_{i,h}^{n+1/2} = \frac{1}{2}(f_{i,h}^{n+1} + f_{i,h}^n)$ uses the trapezoidal average $\frac{1}{2}(W'(\phi_{i,h}^{n+1}) + W'(\phi_{i,h}^n))$.

## Module Map

| Module | Description |
| :--- | :--- |
| `Papers.arxiv_2205_07190` (`Papers/arxiv_2205_07190.lean`) | Root umbrella module re-exporting all formalization leaves |
| `Papers.arxiv_2205_07190.Potentials` | Double-well and Lennard-Jones-type potentials, derivatives, and discrete slopes |
| `Papers.arxiv_2205_07190.Calculus` | Smooth-domain tensor calculus, matrix divergence integration by parts, and fluid identities |
| `Papers.arxiv_2205_07190.DiscreteLemmas` | Discrete midpoint surface-area and bending-energy identities (Lemmas `\label{lma:1}` and `\label{lma:2}`) |
| `Papers.arxiv_2205_07190.ContinuousEnergyLaw` | Continuous dimensionless energy dissipation law (Theorem 2.1) |
| `Papers.arxiv_2205_07190.DiscreteEnergyLaw` | Time-discrete midpoint energy stability theorem (Theorem 3.1) |
| `Papers.arxiv_2205_07190.FullyDiscreteScheme` | Fully discrete $C^0$ finite element energy law (Section 3.2) and optical-tweezers force (Section 4.1) |

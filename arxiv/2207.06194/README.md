# Bond-Based Peridynamics, a Survey Prospecting Nonlocal Theories of Fluid-Dynamics

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2207.06194v2`.

## Formalization Notes

Source: Nunzio Dimola, Alessandro Coclite, Giuseppe Fanizza, and Tiziano Politi,
*"Bond-based peridynamics, a survey prospecting nonlocal theories of fluid-dynamics"*,
`arXiv:2207.06194v2` (`Dimola_Peridynamics_Rev.tex`).

Four statement discrepancies in Sections 3 and 4
of `arXiv:2207.06194v2` were identified during formalization under standard Lean axioms. Each is
documented below together with exact source locations, standing-assumption witnesses, and the
corresponding formalized statements in `Papers/arxiv_2207_06194/Defs.lean`,
`Papers/arxiv_2207_06194/Models.lean`, and `Papers/arxiv_2207_06194/KernelFeatures.lean`.

---

### 1. Missing Exponent on the Local Fiber Stretch Ratio (Section 4.1, Eq. (4.5), )

* **Source location**: `arXiv:2207.06194v2`, Section 4.1 (*Nonlocality*,
  `Dimola_Peridynamics_Rev.tex`, lines 514–519, Eq. ).
* **Source statement**: For a unit reference fiber $\mathbf{e}_R \in \mathbb{R}^n$
  ($|\mathbf{e}_R| = 1$) and affinely deformed fiber
  $\mathbf{e} = (\mathbf{I} + \nabla_{\mathbf{x}}\mathbf{u}(\mathbf{x}))\mathbf{e}_R$, Eq. (4.5)
  writes
  $$s := \frac{|\mathbf{e}|}{|\mathbf{e}_R|} = \frac{\mathbf{e} \cdot \mathbf{e}}{1}
    = \bigl(1 + \nabla_{\mathbf{x}}\mathbf{u}\,\mathbf{e}_R \cdot \mathbf{e}_R
      + \nabla_{\mathbf{x}}\mathbf{u}^{\top}\mathbf{e}_R \cdot \mathbf{e}_R\bigr)
    + \nabla_{\mathbf{x}}\mathbf{u}^{\top}\nabla_{\mathbf{x}}\mathbf{u}\,\mathbf{e}_R \cdot \mathbf{e}_R.$$
* **Note**: Because $\mathbf{e} \cdot \mathbf{e} = |\mathbf{e}|^2$, the right-hand side
  equals the *squared* stretch ratio $(|\mathbf{e}| / |\mathbf{e}_R|)^2$ (the Green–Lagrange
  right Cauchy–Green quadratic form $\mathbf{e}_R \cdot \mathbf{C}\mathbf{e}_R$ in
  Gurtin, Fried, and Anand (2010), cited at line 505), rather than the unsquared stretch ratio
  $|\mathbf{e}| / |\mathbf{e}_R|$, whenever $|\mathbf{e}| \notin \{0, 1\}$.
* **Standing-assumption counterexample**: `Papers.arxiv_2207_06194.unrepaired_stretch_discrepancy_dim3`
  (`Papers/arxiv_2207_06194/KernelFeatures.lean`) instantiates smooth orientation-preserving
  uniform dilation $\mathbf{u}(\mathbf{x}) = \mathbf{x}$ on `EuclideanSpace ℝ (Fin 3)` (with
  $\det(\mathbf{I} + \nabla_{\mathbf{x}}\mathbf{u}) = 8 > 0$) and unit fiber
  $\mathbf{e}_R = \mathbf{e}_0$ ($|\mathbf{e}_R| = 1$), giving $\mathbf{e} = 2\mathbf{e}_R$,
  $|\mathbf{e}| / |\mathbf{e}_R| = 2$, and $\mathbf{e} \cdot \mathbf{e} = 4 \neq 2$.
* **Amended statements**: `Papers.arxiv_2207_06194.fiberStretch_sq_eq_linear_add_nonlinear` proves the exact
  quadratic decomposition for $(|\mathbf{e}| / |\mathbf{e}_R|)^2 = \langle \mathbf{e}, \mathbf{e} \rangle$,
  and `Papers.arxiv_2207_06194.fiberStretch_eq_sqrt` recovers $|\mathbf{e}| / |\mathbf{e}_R|$ as the square
  root of that quadratic form.

---

### 2. Reference-Distance vs. Deformed-Distance Singularity for Energetic Impenetrability (Section 4.2, Eqs. (3.20)/(3.22)/(4.8), , , )

* **Source location**: `arXiv:2207.06194v2`, Section 4.2 (*Impenetrability of matter
  principle*, `Dimola_Peridynamics_Rev.tex`, lines 530–538, Eq. , and lines 558–562
  discussing  / ).
* **Source statement**: Discussing the singular power-law hyperelastic model
  $$\Phi(\boldsymbol{\xi}, \boldsymbol{\eta})
    = \kappa \frac{|\boldsymbol{\xi} + \boldsymbol{\eta}|^p}{|\boldsymbol{\xi}|^{N + \alpha p}}
      + \Psi(\boldsymbol{\xi}, \boldsymbol{\eta}), \qquad p \ge 2, \; \alpha \in (0, 1)$$
  with smooth perturbation $\Psi$ (line 471), lines 530–538 and 558–561 state that the energy
  inequality $E[\mathbf{u}](t) \le E[\mathbf{u}](0)$ naturally excludes motions implying material
  compenetration for finite-energy configurations, before immediately adding the caveat (lines
  561–562) that a $|\boldsymbol{\xi}|^\beta$ denominator over $B_\delta(\mathbf{x})$ is a
  *necessary but nonsufficient* condition for impenetrability requiring closer investigation.
* **Note**: For unperturbed $\Psi = 0$ (and more generally any smooth bounded $\Psi$),
  the singularity $|\boldsymbol{\xi}|^{-(N + \alpha p)}$ is in the *reference* bond length
  $|\boldsymbol{\xi}| = |\mathbf{x}' - \mathbf{x}|$, whereas the numerator
  $|\boldsymbol{\xi} + \boldsymbol{\eta}|^p = |\mathbf{y}(\mathbf{x}') - \mathbf{y}(\mathbf{x})|^p$
  ($p \ge 2$) vanishes identically under compenetration ($\boldsymbol{\eta} = -\boldsymbol{\xi}$,
  so $\mathbf{y}(\mathbf{x}') = \mathbf{y}(\mathbf{x})$) for every pair of distinct points
  $\mathbf{x}' \neq \mathbf{x}$. Thus the reference-distance singularity penalizes spatial jump
  discontinuities rather than material compenetration; excluding compenetration energetically
  requires a repulsive singularity as the *deformed* distance $|\boldsymbol{\xi} + \boldsymbol{\eta}| \to 0^+$.
* **Standing-assumption counterexample**: `Papers.arxiv_2207_06194.compenetration_zero_energy_singularPower_dim3`
  (`Papers/arxiv_2207_06194/KernelFeatures.lean`) proves on $\Omega_0 = B_1(\mathbf{0}) \subset \mathbb{R}^3$
  (`EuclideanSpace ℝ (Fin 3)`) for all $\rho > 0$, $\delta > 0$, $\kappa > 0$, $p \ge 2$, and
  $\alpha \in (0, 1)$ with $\Psi = 0$ that $\mathbf{u}(\mathbf{x}, t) = -\mathbf{x}$ has initial
  data $\mathbf{u}_0, \mathbf{v}_0 \in L^2(\Omega_0)$, is an exact classical solution of
  $\rho \mathbf{u}_{tt} = \mathbf{K}\,\mathbf{u}$, and has identically zero
  mechanical and extended-real potential energy ($E[\mathbf{u}](t) = 0 \le E[\mathbf{u}](0)$),
  while collapsing every point of $\Omega_0$ to the origin ($\mathbf{x} + \mathbf{u}(\mathbf{x}, t) = \mathbf{0}$).
* **Amended statements**:
  1. `Papers.arxiv_2207_06194.ennrealPotentialEnergy_eq_top_of_collapse_ball`,
     `Papers.arxiv_2207_06194.not_collapse_ball_of_ennrealPotentialEnergy_le`, and
     `Papers.arxiv_2207_06194.deformedDistBarrier_apply_neg_self` prove that potentials with a deformed-distance
     repulsive singularity $\Phi(\boldsymbol{\xi}, -\boldsymbol{\xi}) = +\infty$ (such as
     $c / |\boldsymbol{\xi} + \boldsymbol{\eta}|^\gamma$ for $c, \gamma > 0$) assign infinite
     extended-real potential energy to any deformation collapsing a nonempty open ball in $\Omega_0$
     to a point, excluding such compenetration along finite-energy motions.
  2. `Papers.arxiv_2207_06194.ennrealPotentialEnergy_stepCrack_eq_top_dim1` proves that the reference-distance
     singularity $|\boldsymbol{\xi}|^{-(1 + \alpha p)}$ ($\alpha p \ge 1$, $p \ge 2$, $\kappa > 0$)
     of  instead assigns infinite extended-real potential energy to spatial step-crack
     jump discontinuities.

---

### 3. Reference Domain and Mass Density in Mechanical Energy (Section 4.2, Eq. (4.7))

* **Source location**: `arXiv:2207.06194v2`, Section 4.2 (*Impenetrability of matter
  principle*, `Dimola_Peridynamics_Rev.tex`, lines 530–532, Eq. (4.7)).
* **Source statement**: Source Eq. (4.7) defines total mechanical energy $E[\mathbf{u}](t)$ with
  kinetic term $\lVert \mathbf{u}_t(\cdot, t) \rVert_{L^2(\Omega_t)}^2 / 2$ (omitting the mass
  density $\rho > 0$ from `Dimola_Peridynamics_Rev.tex`, lines 243 and 257) and outer integral
  over the deformed domain $\Omega_t$ paired with reference horizon $B_\delta(\mathbf{x})$ and
  Lagrangian differences $\mathbf{x}' - \mathbf{x}, \mathbf{u}(\mathbf{x}', t) - \mathbf{u}(\mathbf{x}, t)$.
* **Note**: For $\rho \neq 1$ or motions with $\Omega_t \neq \Omega_0$, that literal formula
  differs from the Lagrangian mechanical energy associated with Section 2
  (`Dimola_Peridynamics_Rev.tex`, lines 243, 257, 266).
* **Formalized formulation**: `Papers/arxiv_2207_06194/Defs.lean` (`kineticEnergy`,
  `elasticPotentialEnergy`, `peridynamicEnergy`, `ennrealPotentialEnergy`) consistently uses the
  Lagrangian reference domain $\Omega_0$ and density factor $\rho / 2$ matching Section 2
  (`Dimola_Peridynamics_Rev.tex`, lines 243, 257, 266) and
  `Papers.arxiv_2207_06194.compenetration_zero_energy_singularPower_dim3`
  (`Papers/arxiv_2207_06194/KernelFeatures.lean`).

---

### 4. Micro-Modulus Boundary Values and Volume Normalization (Section 3, Eqs. (3.9)–(3.13))

* **Source location**: `arXiv:2207.06194v2`, Section 3 (*Peridynamic models for hyperelastic
  materials*, `Dimola_Peridynamics_Rev.tex`, lines 397–421: Eq. (3.9) at lines 397–404,
  cylindrical profile in prose at lines 406–410, and Eqs. (3.11)–(3.13) at lines 411–421).
* **Source statement**: Under `\numberwithin{equation}{section}`, Eq. (3.9) (`lines 397–404`)
  writes $\lim_{\boldsymbol{\xi} \to \delta} k(\boldsymbol{\xi}, \delta) = 0$ and
  $\int_{\mathbb{R}^n} \lim_{\delta \to 0} k(\boldsymbol{\xi}, \delta)\,d\mathbf{x} = 1$ for
  the dimensionless micro-modulus shape functions in prose (`lines 406–410`, cylindrical) and
  Eqs. (3.11)–(3.13) (`lines 411–421`, triangular, normal, quartic).
* **Note**: Literally, `cylindricalModulus` equals `1` on $\overline{B}_\delta(0)$
  (`Papers.arxiv_2207_06194.cylindricalModulus_of_le`), `normalModulus` equals
  $\exp(-1) \neq 0$ on $\lVert \boldsymbol{\xi} \rVert = \delta$
  (`Papers.arxiv_2207_06194.normalModulus_of_norm_eq`), and the unnormalized integrals
  $\int_{\mathbb{R}^n} k(\boldsymbol{\xi}, \delta)\,d\boldsymbol{\xi}$ scale like
  $\delta^n \to 0$ as $\delta \to 0^+$ rather than `1`.
* **Formalized resolution**: `Papers/arxiv_2207_06194/Models.lean` proves exact boundary values
  (`triangularModulus_of_norm_eq`, `normalModulus_of_norm_eq`, `quarticModulus_of_norm_eq`),
  integral positivity (`integral_cylindricalModulus_pos`, `integral_triangularModulus_pos`,
  `integral_normalModulus_pos`, `integral_quarticModulus_pos`), and Dirac-delta convergence via
  the volume-normalized kernel `Papers.arxiv_2207_06194.normalizedModulus`
  (`tendsto_integral_normalizedModulus_mul` and its four profile corollaries
  `tendsto_integral_normalizedCylindricalModulus_mul`,
  `tendsto_integral_normalizedTriangularModulus_mul`,
  `tendsto_integral_normalizedNormalModulus_mul`, and
  `tendsto_integral_normalizedQuarticModulus_mul`).

## Source & Attribution

* **Title**: *Bond-based peridynamics, a survey prospecting nonlocal theories of fluid-dynamics*
* **Authors / Creators**: Nunzio Dimola, Alessandro Coclite, Giuseppe Fanizza, and Tiziano Politi
* **Source**: [https://arxiv.org/abs/2207.06194](https://arxiv.org/abs/2207.06194) (`arXiv:2207.06194v2`, staged source file `Dimola_Peridynamics_Rev.tex`)
* **Copyright**: Copyright © 2022 Nunzio Dimola, Alessandro Coclite, Giuseppe Fanizza, Tiziano Politi (retained under the source license)
* **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (full legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
* **Disclaimer of Warranties**: In accordance with Section 5 of `CC BY 4.0`, the original work is licensed "as-is" and "as-available" without warranties or conditions of any kind.
* **Modification / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2207_06194.lean` and `Papers/arxiv_2207_06194/*.lean`) together with `README.md` are an AI-generated formalization adapted from the `arXiv:2207.06194v2` preprint, translating its continuum-mechanics definitions, derivations, constitutive models, and asymptotic analyses into machine-checked Lean 4 theorems.
* **Non-Endorsement Notice**: Nothing in this formalization constitutes or implies permission to assert that the original authors or licensors endorse this adaptation or any downstream use.

---

## Mathematical Scope

Every formalized theorem in `Papers.arxiv_2207_06194` is proved in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero imported megatheorems and zero open-conjecture hypotheses:

* **Formalized content (Sections 2–5)**: All mathematical definitions, physical symmetry and hyperelasticity characterizations, micro-modulus linearizations, hyperelastic constitutive kernels and potentials (Table 1 and nanostructures), 3D bulk-modulus calibration, micro-modulus shape properties and Dirac-delta approximate-identity limits, local versus nonlocal fiber kinematics, energetic impenetrability and crack-singularity analyses, Emmrich–Puhst regularized bond fracture, classical Lagrangian solid and Eulerian incompressible fluid balance identities (reusing canonical `PaperLib` carriers `Continuum.deformationGrad`, `EuclideanSpace.divergence`, and `TauCeti.PDE.cauchyStress` alongside spatial `tensorDivergence`), and the fading-memory peridynamic formulation together with its $s \to \infty$ solid limit, $s \to 0^+$ fluid expansion/limits, and a non-degenerate 3D planar Couette shear flow witness.
* **Survey background boundary**: Narrative literature review of numerical discretization schemes (mesh-free quadrature, adaptive mesh refinement, dual-horizon discretizations, and finite-element couplings in Section 1) and passing prose references to external cited literature—namely 1D Cauchy well-posedness and quadrature convergence (`\cite{emmrich2007analysis}`), 1D small-horizon convergence (`\cite{bobaru2009convergence}`), weak well-posedness and the energy inequality $E[\mathbf{u}](t) \le E[\mathbf{u}](0)$ for singular `\eqref{mod6}` on $\mathbb{R}^N$ (`\cite{Coclite_2018}`), well-posedness for regularized and bond-breaking linear peridynamics (`\cite{emmrich2016short}`, `\cite{DTT}`), and solitary-wave existence (`\cite{silling2016solitary}`, `\cite{pego2019existence}`)—are external literature references whose proofs lie outside `arXiv:2207.06194v2`. For the Cauchy problem, `Papers/arxiv_2207_06194/Defs.lean` defines `IsClassicalPeridynamicSolution` and `peridynamicEnergy`, and `Papers/arxiv_2207_06194/KernelFeatures.lean` instantiates `IsClassicalPeridynamicSolution` explicitly in `compenetration_zero_energy_singularPower_dim3`.

---

## Section-to-Module Mapping

| Source Section (`Dimola_Peridynamics_Rev.tex`) | Lean Module | Mathematical Contents |
|:--- |:--- |:--- |
| Sections 2 & 3 | `Papers/arxiv_2207_06194/Defs.lean` | Euclidean kinematics, stretch measures, Bochner nonlocal force operator `peridynamicForceOp`, Cauchy problem `IsClassicalPeridynamicSolution`, mechanical and extended-real energies, symmetry/hyperelasticity/isotropy predicates, `microModulusTensor`, and all surveyed constitutive potentials, kernels, and micro-moduli |
| Section 2 | `Papers/arxiv_2207_06194/Foundation.lean` | Global linear momentum balance from *actio et reactio*, 3D cross-product collinearity equivalence and global torque vanishing, closed-loop work and curl-free symmetry, spherical-rigidity radial hyperelastic representation ($n \ge 2$) and radial potential sufficiency, Householder-reflection isotropic reduction, and rank-one plus scalar isotropic `microModulusTensor` decomposition |
| Section 3 & Table 1 (–, , , ) | `Papers/arxiv_2207_06194/Models.lean` | Exact $\boldsymbol{\eta}$-gradients and symmetry verifications for all surveyed potentials/kernels, 3D Silling–Askari calibration $c = 18k / (\pi \delta^4)$, micro-modulus boundary behavior and Dirac-delta approximate identity for all four shape functions, and Lipschitz initial-energy finiteness of `singularPowerPotential` |
| Section 4 | `Papers/arxiv_2207_06194/KernelFeatures.lean` | Local fiber Fréchet Taylor expansions, squared stretch Green–Lagrange decomposition and 3D dilation witness, Jacobian orientation-collapse theorem, finite compenetration energy of non-singular kernels, deformed-distance repulsive impenetrability vs. 3D zero-energy compenetration and 1D step-crack divergence for `singularPowerPotential`, and Emmrich–Puhst `thetaEps`/`regularizedDamage` convergence to `pmbDamage` |
| Section 5 | `Papers/arxiv_2207_06194/FluidPerspective.lean` | Reuses canonical `PaperLib` carriers `Continuum.deformationGrad` (`deformationGrad_motion_eq_add_fderiv`), `EuclideanSpace.divergence` (`divergence_couetteShearVel`), and `TauCeti.PDE.cauchyStress` (`cauchyStress_eq_stretchingTensor`, `adjoint_cauchyStress_eq_self`), together with Piola–Cauchy stress symmetry equivalence, trajectory chain rule for `materialDeriv`, spatial `tensorDivergence` and incompressible Eulerian momentum equivalence, `stretchingTensor`, fading-memory operator `memoryForceOp`, exact $s > t$ and $s \to \infty$ solid limit, $s \to 0^+$ Taylor expansion and dominated-convergence fluid limits, and 3D planar Couette shear flow witness |
| Umbrella | `Papers/arxiv_2207_06194.lean` | Re-exports all five modules |

---

# Liouville-Type Theorems for Steady MHD and Hall--MHD Equations in $\mathbb{R}^2 \times \mathbb{T}$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Wentao Hu and Zhengce Zhang**, *"Liouville--type Theorems for Steady MHD and Hall--MHD Equations in $\mathbb{R}^2 \times \mathbb{T}$"* (`arXiv:2212.05809v1`).

## Source & Attribution

- **Title**: *Liouville--type Theorems for Steady MHD and Hall--MHD Equations in $\mathbb{R}^2 \times \mathbb{T}$*
- **Author(s)**: Wentao Hu, Zhengce Zhang
- **Copyright**: Copyright © 2022 Wentao Hu, Zhengce Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.05809 (`arXiv:2212.05809v1`); arXiv math.AP (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization establishes **Theorem 1.1** and all supporting lemmas of `arXiv:2212.05809v1` unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Unified Stationary MHD / Hall--MHD System (Eq. (1.4))**: For any smooth, uniformly bounded, $x_3$-periodic classical solution $(\mathbf{u}, \mathbf{b}, p)$ on $\mathbb{R}^2 \times \mathbb{T}$ whose local Dirichlet energy satisfies the polynomial growth condition
  $$\int_0^1 \int_{|x'| \leq R} \left(|\nabla \mathbf{u}|^2 + |\nabla \mathbf{b}|^2\right) dx \leq C R^\alpha \qquad (\alpha > 0, \ R \geq 1),$$
  both $\mathbf{u}$ and $\mathbf{b}$ must be constant vectors whenever any of the following holds:
  1. **Case (i)**: $(u^\theta, b^\theta)$ are axisymmetric;
  2. **Case (ii)**: $(u^r, b^r)$ are axisymmetric;
  3. **Case (iii)**: $(r u^r, r b^r)$ are uniformly bounded on $\mathbb{R}^2 \times \mathbb{T}$.
- **Axial Form in Cases (i) and (ii)**: Under conditions (i) or (ii), the constant solutions take the purely axial form $\mathbf{u} = (0, 0, c_1)$ and $\mathbf{b} = (0, 0, c_2)$.
- **Specializations & Non-Vacuity**: Specializes Theorem 1.1 to the stationary MHD equations ($\delta = 0$, Eq. (1.1)) and stationary Navier--Stokes equations ($\delta = 0, \mathbf{b} = 0$, Eq. (1.3)), and constructs explicit non-trivial axial solutions $(0, 0, c_1)$, $(0, 0, c_2)$ jointly satisfying all hypotheses of Theorem 1.1.
- **Intermediate Proof Repairs**: Two intermediate inequalities in Section 3.3 (Eq. (3.39) and Eqs. (3.56)–(3.58)) are repaired in the formalization without weakening any hypothesis or conclusion of Theorem 1.1; see [Formalization Notes](#formalization-notes) for details and compiling counterexamples.

## Module Map

- [`Papers/arxiv_2212_05809.lean`](Papers/arxiv_2212_05809/): Public library entry point importing all formalized modules.
- [`Defs.lean`](Papers/arxiv_2212_05809/Defs.lean): 3D Cartesian differential operators, `IsPeriodicInZ`, `IsStationaryHallMHDSolution`, `IsStationaryMHDSolution`, `IsStationaryNavierStokesSolution`, cylindrical frame and components (`cylPoint`, `cylRadialComp`, `cylSwirlComp`, `cylAxialComp`), axisymmetry and radial-weight predicates, slab domains, and `HasPolyDirichletGrowth`.
- [`Cylindrical.lean`](Papers/arxiv_2212_05809/Cylindrical.lean): Cylindrical coordinate chain rule, divergence identity (Eq. (1.6)), momentum equations (Eq. (1.5)), gradient-norm identity, pointwise cylindrical derivative bounds, and characterization of constant fields with axisymmetric swirl or radial components.
- [`Bogovskii.lean`](Papers/arxiv_2212_05809/Bogovskii.lean), [`BogovskiiRect2D.lean`](Papers/arxiv_2212_05809/BogovskiiRect2D.lean), [`BogovskiiBox3D.lean`](Papers/arxiv_2212_05809/BogovskiiBox3D.lean): Lemma 2.1 constructing 2D rectangular and 3D box Bogovskiĭ operators with $R$-independent $H_0^1$ bounds and weak integration-by-parts identities.
- [`Poincare.lean`](Papers/arxiv_2212_05809/Poincare.lean), [`PoincareCase3.lean`](Papers/arxiv_2212_05809/PoincareCase3.lean): Lemma 2.2 establishing zero-$z$-mean and annular Poincaré inequalities in Cases (i)--(ii), together with the zero-$(\theta, z)$-mean identity (Eq. (3.38)), repaired Case (iii) annular Poincaré inequality (`poincare_annulus_case3`), and counterexample (`not_poincare_annulus_case3_without_swirl`).
- [`CutoffEnergyBasic.lean`](Papers/arxiv_2212_05809/CutoffEnergyBasic.lean), [`CutoffEnergyPolar.lean`](Papers/arxiv_2212_05809/CutoffEnergyPolar.lean), [`CutoffEnergyBoxIBP.lean`](Papers/arxiv_2212_05809/CutoffEnergyBoxIBP.lean), [`CutoffEnergyIdentity.lean`](Papers/arxiv_2212_05809/CutoffEnergyIdentity.lean), [`PressurePeriodicity.lean`](Papers/arxiv_2212_05809/PressurePeriodicity.lean): Axisymmetric radial cutoff $\varphi_R$, weighted energy $Y(R)$ and derivative $Y'(R) = \int_{O_R}(|\nabla\mathbf{u}|^2 + |\nabla\mathbf{b}|^2)\,dx$, box integration by parts, axial periodicity of $p$, and the six-flux energy identity (Eq. (3.2)).
- [`EnergyFluxBounds.lean`](Papers/arxiv_2212_05809/EnergyFluxBounds.lean), [`EnergyFluxCase3.lean`](Papers/arxiv_2212_05809/EnergyFluxCase3.lean): Bounds for the non-pressure boundary fluxes $I_1, I_2, I_4, I_5, I_6$ in Cases (i)--(ii) (Eqs. (3.20)–(3.24)) and the repaired slice-mean-subtracted bounds for $I_2, I_4$ in Case (iii) (`energyFlux_I2_I4_case3_le`).
- [`ParametricBogovskii2D.lean`](Papers/arxiv_2212_05809/ParametricBogovskii2D.lean), [`PressureCase1.lean`](Papers/arxiv_2212_05809/PressureCase1.lean): $\theta$-parametric 2D Bogovskiĭ family (Eqs. (3.3)–(3.6)) and Case (i) pressure flux estimate (Eq. (3.19)).
- [`PressureCase2Bogovskii.lean`](Papers/arxiv_2212_05809/PressureCase2Bogovskii.lean), [`PressureCase2.lean`](Papers/arxiv_2212_05809/PressureCase2.lean): $\theta$-independent 2D Bogovskiĭ family (Eqs. (3.31)–(3.32)) and Case (ii) pressure flux estimate (Eq. (3.37)).
- [`PressureCase3Bogovskii.lean`](Papers/arxiv_2212_05809/PressureCase3Bogovskii.lean), [`PressureCase3.lean`](Papers/arxiv_2212_05809/PressureCase3.lean): 3D box Bogovskiĭ decomposition (Eqs. (3.40)–(3.42)) and Case (iii) pressure flux estimate (Eq. (3.55)).
- [`SaintVenantODE.lean`](Papers/arxiv_2212_05809/SaintVenantODE.lean): Saint--Venant differential inequality comparison theorems (Eq. (3.28), Eq. (3.27), and the $R^{-1}$-perturbed variant) plus the additive-constant non-vanishing counterexample.
- [`Liouville.lean`](Papers/arxiv_2212_05809/Liouville.lean): Main Theorem 1.1 (`liouville_hallMHD_slab`), case-by-case theorems (`liouville_hallMHD_slab_case1`, `liouville_hallMHD_slab_case2`, `liouville_hallMHD_slab_case3`), MHD and Navier--Stokes corollaries (`liouville_MHD_slab`, `liouville_navierStokes_slab`), and non-vacuity witness (`exists_nontrivial_stationaryHallMHDSolution_slab`).
- [Formalization Notes](#formalization-notes): Detailed analysis, counterexamples, and formal repairs for the two intermediate inequalities in Section 3.3.

## Formalization Notes

Formalized from **Wentao Hu and Zhengce Zhang**, *"Liouville--type Theorems for Steady MHD and Hall--MHD Equations in $\mathbb{R}^2 \times \mathbb{T}$"*, `arXiv:2212.05809v1` (`main.tex`).

### Summary

Theorem 1.1 and all supporting results of `arXiv:2212.05809v1` hold as stated. Two intermediate inequalities in Section 3.3 (Eq. (3.39) and Eqs. (3.56)–(3.58)) require minor corrections in their proof steps, as detailed below; both are repaired in the formalization without weakening any hypothesis or conclusion of Theorem 1.1(iii).

---

### 1. Cylindrical Swirl Connection Term in Eq. (3.39)

* **Location (`arXiv:2212.05809v1`)**: `main.tex`, Section 3.3, Eq. (3.39) (lines 530–536).
* **Statement in source**: From $\int_0^1 \int_0^{2\pi} u^r \, d\theta \, dz = 0$ (Eq. (3.38)), Eq. (3.39) writes
  $$\|u^r\|_{L^2(O_R)} \leq C R^{1/2} \|u^r\|_{L^2(\mathcal{D}_R)} \leq C R^{1/2} \|\overline{\nabla} u^r\|_{L^2(\mathcal{D}_R)} \leq C R \|\nabla \mathbf{u}\|_{L^2(O_R)},$$
  and analogously $\|b^r\|_{L^2(O_R)} \leq C R \|\nabla \mathbf{b}\|_{L^2(O_R)}$.
* **Discrepancy**: While the 2D Poincaré inequality on $[0, 2\pi] \times [0, 1]$ gives $\|u^r\|_{L^2(O_R)} \leq C R^{1/2} \|\overline{\nabla} u^r\|_{L^2(\mathcal{D}_R)}$, the cylindrical identity
  $$\partial_\theta u^r = (\partial_\theta \mathbf{u}) \cdot e_r + u^\theta$$
  contains the swirl connection term $u^\theta$. Thus $\|\partial_\theta u^r\|_{L^2(\mathcal{D}_R)}$ is bounded by $C R^{-1/2}(R \|\nabla \mathbf{u}\|_{L^2(O_R)} + \|u^\theta\|_{L^2(O_R)})$, not by $C R^{1/2} \|\nabla \mathbf{u}\|_{L^2(O_R)}$ alone.
* **Counterexample**: Let $\mathbf{u}(x_1, x_2, x_3) = (1, 0, 0)$ on $\mathbb{R}^2 \times \mathbb{T}$. Then $\mathbf{u}$ is smooth, bounded, $x_3$-periodic, and divergence-free, with $u^r(r, \theta, z) = \cos\theta$ satisfying $\int_0^1 \int_0^{2\pi} u^r \, d\theta \, dz = 0$ and $\|u^r\|_{L^2(O_R)}^2 = \frac{\pi}{2}(2R - 1) > 0$ for all $R \geq 2$, whereas $\nabla \mathbf{u} \equiv 0$. Formalized in [`not_poincare_annulus_case3_without_swirl`](Papers/arxiv_2212_05809/PoincareCase3.lean).
* **Repaired statement**: Including the $L^2(O_R)$ norm of the swirl component restores the bound:
  $$\|u^r\|_{L^2(O_R)}^2 \leq 512 \left(R^2 \|\nabla \mathbf{u}\|_{L^2(O_R)}^2 + \|u^\theta\|_{L^2(O_R)}^2\right)$$
  for all $R \geq 2$, formalized in [`poincare_annulus_case3`](Papers/arxiv_2212_05809/PoincareCase3.lean). In the Case (iii) pressure estimates (`K_{312}`, `K_{314}`, `K_{323}`, `K_{33}`), the resulting $\|u^\theta\|_{L^2(O_R)} \leq C R^{1/2} \|u^\theta\|_{L^\infty(O_R)}$ contribution enters at order $O(R^{-1/2}) \|\nabla \mathbf{u}\|_{L^2(O_R)}$ in `K_{312}` (and at order $O(R^{-1})$ in `K_{314}`), or cancels against the extra $R^{-1}$ decay from $r u^r \in L^\infty(\mathbb{R}^2 \times \mathbb{T})$ in `K_{323}` and `K_{33}`; moreover, [`PressureCase3.lean`](Papers/arxiv_2212_05809/PressureCase3.lean) avoids invoking Eq. (3.39) in these terms by bounding $r u^r \in L^\infty(\mathbb{R}^2 \times \mathbb{T})$ directly.

---

### 2. $O(1)$ Tail in Eqs. (3.56)–(3.58)

* **Location (`arXiv:2212.05809v1`)**: `main.tex`, Section 3.3, Eqs. (3.56), (3.57), and (3.58) (lines 634–650).
* **Statement in source**: Applying Hölder's inequality directly to $I_2$ and $I_4$ gives
  $$|I_2| \leq C \|(\mathbf{u}, \mathbf{b})\|_{L^\infty(O_R)}^2 \|u^r\|_{L^1(O_R)} \leq C R \|u^r\|_{L^\infty(O_R)}, \qquad |I_4| \leq C R \|b^r\|_{L^\infty(O_R)},$$
  and substituting these bounds together with $(R - 1)\|(u^r, b^r)\|_{L^\infty(O_R)} \leq \|(r u^r, r b^r)\|_{L^\infty(O_R)}$ into Eq. (3.58) is asserted to yield
  $$Y(R) = \int_{\mathbb{R}^2 \times \mathbb{T}} (|\nabla \mathbf{u}|^2 + |\nabla \mathbf{b}|^2)\varphi_R \, dx \leq C R^{1/2} \|(\nabla \mathbf{u}, \nabla \mathbf{b})\|_{L^2(O_R)}.$$
* **Discrepancy**: Because the $O(R \|(u^r, b^r)\|_{L^\infty(O_R)})$ terms in Eqs. (3.56) and (3.57) are not multiplied by $\|(\nabla \mathbf{u}, \nabla \mathbf{b})\|_{L^2(O_R)}$, bounding $R \|u^r\|_{L^\infty(O_R)} \leq \frac{R}{R - 1}\|r u^r\|_{L^\infty(O_R)} \leq 2 \|r u^r\|_{L^\infty}$ yields an $O(1)$ additive constant $C'$ in
  $$Y(R) \leq C R^{1/2} [Y'(R)]^{1/2} + C'.$$
  Unlike Eq. (3.28) ($Y(R) \leq C R^{1/2}[Y'(R)]^{1/2}$), an inequality with an $O(1)$ additive constant admits nonzero constant solutions $Y(R) \equiv C'$ (even with polynomial growth $Y(R) \leq C' R$) and does not imply $Y(R) \equiv 0$; see the compiling counterexample [`exists_nonzero_const_solution_ode_with_additive_const`](Papers/arxiv_2212_05809/SaintVenantODE.lean).
* **Repaired statement**: Using the zero-$(\theta, z)$-mean property $\int_0^1 \int_0^{2\pi} u^r \, d\theta \, dz = \int_0^1 \int_0^{2\pi} b^r \, d\theta \, dz = 0$ (Eq. (3.38)), one subtracts the $(\theta, z)$-slice mean $m_2(r) = \frac{1}{2\pi} \int_0^1 \int_0^{2\pi} (|\mathbf{u}|^2 + |\mathbf{b}|^2) \, d\theta \, dz$ in $I_2$ (and the $(\theta, z)$-slice mean $m_4(r)$ of $\mathbf{u} \cdot \mathbf{b}$ in $I_4$) before applying Cauchy–Schwarz and the 2D Poincaré inequality on $[0, 2\pi] \times [0, 1]$. Since $|\overline{\nabla}(|\mathbf{u}|^2 + |\mathbf{b}|^2)| \leq C R (|\nabla \mathbf{u}| + |\nabla \mathbf{b}|)$, this recovers the homogeneous bound
  $$|I_2(R)| \leq C_2 R^{1/2} \|(\nabla \mathbf{u}, \nabla \mathbf{b})\|_{L^2(O_R)}, \qquad |I_4(R)| \leq C_4 R^{1/2} \|(\nabla \mathbf{u}, \nabla \mathbf{b})\|_{L^2(O_R)}$$
  for all $R \geq 2$ (`energyFlux_I2_I4_case3_le` in [`EnergyFluxCase3.lean`](Papers/arxiv_2212_05809/EnergyFluxCase3.lean)), closing the Saint–Venant ODE argument for Theorem 1.1(iii).

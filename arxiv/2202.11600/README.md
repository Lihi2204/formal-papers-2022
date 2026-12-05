# Variational Problems on Riemannian Manifolds with Constrained Accelerations

Lean 4 formalization of Alexandre Anahory Simoes and Leonardo Colombo, *Variational problems on Riemannian manifolds with constrained accelerations* (`arXiv:2202.11600v1`).

## Formalization Notes

Source reference: Alexandre Anahory Simoes and Leonardo Colombo, *Variational problems on Riemannian manifolds with constrained accelerations* (`arXiv:2202.11600v1`, `samplepaper.tex`).

### 1. Omitted Inverse-Mass Factor $1/m$ in Section 4 Example 2 (`samplepaper.tex` lines 418–419)

- **Location**: Section 4 (Obstacle Avoidance), Example 2, `samplepaper.tex` lines 418–419.
- **Note**: On $\mathrm{SE}(2) \cong \mathbb{R}^2 \times \mathbb{S}^1$ endowed with the mass-inertia Riemannian metric $g = m(dx \otimes dx + dy \otimes dy) + J\,d\theta \otimes d\theta$ ($m, J > 0$), the inverse metric is
  $$g^{-1} = \frac{1}{m}\left(\frac{\partial}{\partial x} \otimes \frac{\partial}{\partial x} + \frac{\partial}{\partial y} \otimes \frac{\partial}{\partial y}\right) + \frac{1}{J}\frac{\partial}{\partial \theta} \otimes \frac{\partial}{\partial \theta}.$$
  For the circular obstacle potential $V(x,y,\theta) = \frac{\tau}{x^2 + y^2 - r^2}$, the differential is
  $$dV = -\frac{2\tau x}{(x^2 + y^2 - r^2)^2}\,dx - \frac{2\tau y}{(x^2 + y^2 - r^2)^2}\,dy,$$
  so the Riemannian gradient term $\frac{1}{2}\operatorname{grad}_g V = \frac{1}{2}\sharp_g(dV)$ appearing in Theorem 2 (`samplepaper.tex` line 393) is
  $$\frac{1}{2}\operatorname{grad}_g V = -\frac{\tau x}{m(x^2 + y^2 - r^2)^2}\frac{\partial}{\partial x} - \frac{\tau y}{m(x^2 + y^2 - r^2)^2}\frac{\partial}{\partial y}.$$
  In `samplepaper.tex` lines 418–419, the factor $1/m$ is omitted in the first two Euler–Lagrange equations (writing $-\frac{\tau x}{(x^2+y^2-r^2)^2}$ and $-\frac{\tau y}{(x^2+y^2-r^2)^2}$), which matches $\frac{1}{2}\operatorname{grad}_g V$ only when $m = 1$ (as in the numerical simulation on line 424).
- **Formalization & Counterexample**:
  - `Papers.arxiv_2202_11600.half_mgradient_obstaclePotential` (`PlanarObstacleAvoidance.lean`) establishes the exact identity for $\frac{1}{2}\operatorname{grad}_{g_{m,J}} V$ with the $1/m$ scaling.
  - `Papers.arxiv_2202_11600.planarExample2EulerLagrange_eq_zero_iff` (`PlanarObstacleAvoidance.lean`) formalizes the repaired coordinate Euler–Lagrange system with $-\tau x / (m(x^2+y^2-r^2)^2)$ and $-\tau y / (m(x^2+y^2-r^2)^2)$.
  - `Papers.arxiv_2202_11600.example2_unscaled_potential_counterexample` (`PlanarObstacleAvoidance.lean`) provides a concrete counterexample at $q_0 = ((1, 0), e^{i\cdot 0})$ with $m = 2$, $J = 1$, $\tau = 1$, $r = 1/2$, $\sigma = 0$, and $\lambda \equiv 0$, where the $x$-component of $\frac{1}{2}\operatorname{grad}_{g_{2,1}} V(q_0)$ equals $-8/9 \neq -16/9$, giving a counterexample to the unscaled $x$-equation of `samplepaper.tex` line 418.

### 2. Minor Typographical Slips in `samplepaper.tex`

The following minor typographical slips in the source TeX do not affect the mathematical statements formalized in Lean:

- **Lines 122 and 190**: The fiber definition $\mathcal{D}_q = \{ v_q \in T_q Q \mid \langle \mu^a(q), v_q \rangle,\ a = 1, \dots, n-k \}$ omits `$= 0$` in prose; formalized as the kernel intersection `constraintDistribution` in `Defs.lean`.
- **Lines 141 and 173**: Uses Einstein summation over $a$ and writes $S(\dot{c})$ without the subscript $a$; formalized as $\sum_a (\dot{\lambda}_a X_a + \lambda_a S_a(\dot{c}))$ in `VelocityConstraints.lean`.
- **Line 243**: Writes $X\langle X_A, Y \rangle$ with uppercase $X_A$ for $X_a$ in the proof of Lemma 1.
- **Line 310**: The vanishing boundary bracket $[\dot{\lambda}_a \langle \frac{D X_a}{dt}, \delta c \rangle]_{t=0}^{t=T}$ carries a dot on $\lambda_a$ instead of $\lambda_a$ (the term vanishes at $t = 0, T$ since $\delta c(0) = \delta c(T) = 0$).
- **Line 375**: Writes $\frac{\partial}{\partial z}$ in place of $\frac{\partial}{\partial \theta}$ in the argument $a\frac{\partial}{\partial x} + b\frac{\partial}{\partial y} + c\frac{\partial}{\partial z}$ of $S$ (while the right-hand side uses $c$ as the $\frac{\partial}{\partial \theta}$ coefficient); formalized in `constraintBundleOp_planarConstraint` in `PlanarRigidBody.lean`.

## Source & Attribution

- **Title**: *Variational problems on Riemannian manifolds with constrained accelerations*
- **Author(s)**: Alexandre Anahory Simoes, Leonardo Colombo
- **Copyright**: Copyright © 2022 Alexandre Anahory Simoes, Leonardo Colombo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.11600 (`arXiv:2202.11600v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: Formalizes all definitions, geometric lemmas, Euler–Lagrange characterizations for normal extremals under velocity and covariant-acceleration constraints (including obstacle avoidance potentials), equivalence with underactuated affine connection control systems, and the planar rigid body examples on $\mathrm{SE}(2) \cong \mathbb{R}^2 \times \mathbb{S}^1$ from `samplepaper.tex`. Numerical Runge–Kutta / shooting trajectory plots (Figure 1, `samplepaper.tex` lines 424–431) are computational simulations outside the theorem statements.
- **Note**: Section 4 Example 2 (`samplepaper.tex` lines 418–419) omits the inverse-mass factor $1/m$ from the Riemannian gradient $\frac{1}{2}\operatorname{grad}_{g_{m,J}} V$; see `## Formalization Notes` for details, the repaired coordinate equations, and a formal counterexample for $m = 2 \neq 1$.

## Module Map

- [`Papers/arxiv-2202.11600.lean`](Papers/arxiv_2202_11600/): Top-level module re-exporting all paper modules.
- [`Defs.lean`](Papers/arxiv_2202_11600/Defs.lean): Clamped endpoint conditions (`SatisfiesClampedBoundary`), annihilator distribution (`constraintDistribution`), Riesz-dual vector fields $X_a = \sharp(\mu^a)$ (`metricVectorField`), skew-adjoint bundle operators $S_a$ (`constraintBundleOp`), Lemma 1 (`inner_constraintBundleOp_eq_leviCivita_sub`), Lemma 2 (`alongCurve_acceleration_eq_iterated_add_curvature`), and pointwise first variation of the acceleration constraint pairing (`hasDerivAt_eval_acceleration`).
- [`SectionAlong.lean`](Papers/arxiv_2202_11600/SectionAlong.lean): Continuity and $C^k$ regularity lemmas for vector fields and Levi-Civita covariant derivatives along curves.
- [`VelocityConstraints.lean`](Papers/arxiv_2202_11600/VelocityConstraints.lean): Section 2 linear velocity constraints (`SatisfiesVelocityConstraints`), augmented bienergy functional (`augmentedVelocityBienergy`), normal extremal Euler–Lagrange characterization (`isVelocityConstraintNormalExtremal_iff`), and Remark 1 with speed weight $\sigma$ and potential $V$ (`isVelocityObstacleNormalExtremal_iff`).
- [`AccelerationConstraints.lean`](Papers/arxiv_2202_11600/AccelerationConstraints.lean): Section 3 linear covariant acceleration constraints (`SatisfiesAccelerationConstraints`), orthonormal frame equivalence with underactuated affine connection control systems (`satisfiesAccelerationConstraints_iff_existsUnique_control`, `curveBienergy_eq_half_integral_controlNormSq`), Theorem 1 (`isAccelerationConstraintNormalExtremal_iff`, `normalExtremal_acceleration_el`), Section 4 obstacle avoidance Theorem 2 (`isAccelerationObstacleNormalExtremal_iff`, `normalExtremal_accelerationObstacle_el`), and a curved Riemannian witness on $\mathbb{S}^2$ (`exists_sphereTwo_accelerationConstraintNormalExtremal`).
- [`PlanarRigidBody.lean`](Papers/arxiv_2202_11600/PlanarRigidBody.lean): Section 3 Example 1 on $\mathrm{SE}(2) \cong \mathbb{R}^2 \times \mathbb{S}^1$ with Riemannian metric $g = m(dx \otimes dx + dy \otimes dy) + J\,d\theta \otimes d\theta$, vanishing curvature and Christoffel symbols, constraint $\mu = \sin\theta\,dx - \cos\theta\,dy$, control equivalence, explicit formulas for $X$, $\nabla_{D^2 c/dt^2} X$, and $S$, and normal extremal ODEs (`planarExample1EulerLagrange_eq_zero_iff`).
- [`PlanarObstacleAvoidance.lean`](Papers/arxiv_2202_11600/PlanarObstacleAvoidance.lean): Section 4 Example 2 circular obstacle potential $V(x,y,\theta) = \tau / (x^2 + y^2 - r^2)$, repaired gradient $\frac{1}{2}\operatorname{grad}_{g_{m,J}} V$ (`half_mgradient_obstaclePotential`), repaired normal extremal ODEs (`planarExample2EulerLagrange_eq_zero_iff`), and the counterexample `example2_unscaled_potential_counterexample`.

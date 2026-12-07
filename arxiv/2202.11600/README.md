# Variational Problems on Riemannian Manifolds with Constrained Accelerations

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alexandre Anahory Simoes and Leonardo Colombo, *Variational problems on Riemannian manifolds with constrained accelerations* (`arXiv:2202.11600v2`).

## Formalization Notes

Source reference: Alexandre Anahory Simoes and Leonardo Colombo, *Variational problems on Riemannian manifolds with constrained accelerations* (`arXiv:2202.11600v2`, `samplepaper.tex`).

### 1. Unscaled Control Cost in Section 3 Example 1 (`samplepaper.tex` lines 351–361)

- **Location**: Section 3, Example 1, `samplepaper.tex` lines 351–361.
- **Note**: On $\mathrm{SE}(2) \cong \mathbb{R}^2 \times \mathbb{S}^1$ with mass-inertia metric $g_{m,J} = m(dx \otimes dx + dy \otimes dy) + J\,d\theta \otimes d\theta$ ($m, J > 0$), the $g_{m,J}$-orthonormal frame spanning $\mathcal{D} = \ker(\sin\theta\,dx - \cos\theta\,dy)$ is
  $$Y_1 = \frac{1}{\sqrt{m}}\left(\cos\theta\frac{\partial}{\partial x} + \sin\theta\frac{\partial}{\partial y}\right), \qquad Y_2 = \frac{1}{\sqrt{J}}\frac{\partial}{\partial\theta}.$$
  For the dynamic underactuated control equations $m\ddot{x} = \cos\theta\,u_r$, $m\ddot{y} = \sin\theta\,u_r$, $J\ddot{\theta} = u_\theta$, the $g_{m,J}$-bienergy integrand is
  $$\frac{1}{2}\left\langle \frac{D^2 c}{dt^2}, \frac{D^2 c}{dt^2} \right\rangle_{g_{m,J}} = \frac{1}{2}\left(m(\ddot{x}^2 + \ddot{y}^2) + J\ddot{\theta}^2\right) = \frac{1}{2}\left(\frac{u_r^2}{m} + \frac{u_\theta^2}{J}\right),$$
  which corresponds to the normalized controls $\tilde{u}_r = u_r/\sqrt{m}$ and $\tilde{u}_\theta = u_\theta/\sqrt{J}$. By contrast, the unscaled cost integrand written in `samplepaper.tex` line 356 satisfies
  $$\frac{1}{2}(u_r^2 + u_\theta^2) = \frac{1}{2}\left(m^2(\ddot{x}^2 + \ddot{y}^2) + J^2\ddot{\theta}^2\right),$$
  which equals $\frac{1}{2}\left\langle \frac{D^2 c}{dt^2}, \frac{D^2 c}{dt^2} \right\rangle_{g_{m,J}}$ only when $m = J = 1$.
- **Formalization & Counterexample**:
  - `Papers.arxiv_2202_11600.underactuatedControl_implies_constraint_and_cost` and `Papers.arxiv_2202_11600.exists_underactuatedControl_of_constraint` (`PlanarRigidBody.lean`) formalize the algebraic equivalence with $\frac{1}{2}(u_r^2 + u_\theta^2) = \frac{1}{2}(m^2(\ddot{x}^2 + \ddot{y}^2) + J^2\ddot{\theta}^2)$.
  - `Papers.arxiv_2202_11600.isOrthonormalDistributionFrame_planarConstraint`, `Papers.arxiv_2202_11600.half_inner_acceleration_planarCurve`, `Papers.arxiv_2202_11600.underactuatedControl_scaled_cost_eq_half_inner_acceleration`, and `Papers.arxiv_2202_11600.underactuatedControl_cost_eq_half_inner_acceleration_of_one` (`PlanarRigidBody.lean`) establish the $g_{m,J}$-orthonormal frame equivalence, the exact rescaled bienergy identity $\frac{1}{2}(u_r^2/m + u_\theta^2/J)$, and equality with $\frac{1}{2}(u_r^2 + u_\theta^2)$ when $m = J = 1$.
  - `Papers.arxiv_2202_11600.example1_unscaled_control_cost_counterexample` (`PlanarRigidBody.lean`) provides an explicit counterexample with $m = 2$, $J = 1$, $x(t) = t^2/2$, $y(t) = 0$, $\theta(t) = 0$, $u_r = 2$, $u_\theta = 0$ at $t = 0$, where $\frac{1}{2}(u_r^2 + u_\theta^2) = 2 \neq 1 = \frac{1}{2}\left\langle \frac{D^2 c}{dt^2}, \frac{D^2 c}{dt^2} \right\rangle_{g_{2,1}}$.

### 2. Omitted Inverse-Mass Factor $1/m$ in Section 4 Example 2 (`samplepaper.tex` lines 418–419)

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
  - `Papers.arxiv_2202_11600.planarExample2EulerLagrange_eq_zero_iff` and `Papers.arxiv_2202_11600.isAccelerationObstacleNormalExtremal_planarExample2_iff` (`PlanarObstacleAvoidance.lean`) formalize the repaired coordinate Euler–Lagrange system with $-\tau x / (m(x^2+y^2-r^2)^2)$ and $-\tau y / (m(x^2+y^2-r^2)^2)$.
  - `Papers.arxiv_2202_11600.example2_unscaled_potential_counterexample` (`PlanarObstacleAvoidance.lean`) provides a concrete counterexample at $q_0 = ((1, 0), e^{i\cdot 0})$ with $m = 2$, $J = 1$, $\tau = 1$, $r = 1/2$, $\sigma = 0$, and $\lambda \equiv 0$, where the $x$-component of $\frac{1}{2}\operatorname{grad}_{g_{2,1}} V(q_0)$ equals $-8/9 \neq -16/9$, giving a counterexample to the unscaled $x$-equation of `samplepaper.tex` line 418.

### 3. Minor Typographical Slips in `samplepaper.tex`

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
- **Source**: https://arxiv.org/abs/2202.11600 (`arXiv:2202.11600v2`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: Formalizes all definitions, geometric lemmas, Euler–Lagrange characterizations for normal extremals under velocity and covariant-acceleration constraints (including obstacle avoidance potentials), equivalence with underactuated affine connection control systems, and the planar rigid body examples on $\mathrm{SE}(2) \cong \mathbb{R}^2 \times \mathbb{S}^1$ from `samplepaper.tex`. Numerical Runge–Kutta / shooting trajectory plots (Figure 1, `samplepaper.tex` lines 424–431) are computational simulations outside the theorem statements.
- **Note**: Section 3 Example 1 (`samplepaper.tex` lines 351–361) equates the unscaled control cost $\frac{1}{2}(u_r^2 + u_\theta^2)$ with the $g_{m,J}$-bienergy integrand, which holds only when $m = J = 1$, and Section 4 Example 2 (`samplepaper.tex` lines 418–419) omits the inverse-mass factor $1/m$ from $\frac{1}{2}\operatorname{grad}_{g_{m,J}} V$; see `## Formalization Notes` for details, repaired identities, and formal counterexamples.

## Module Map

- [`Defs.lean`](Papers/arxiv_2202_11600/Defs.lean): Clamped endpoint conditions (`SatisfiesClampedBoundary`), annihilator distribution (`constraintDistribution`), Riesz-dual vector fields $X_a = \sharp(\mu^a)$ (`metricVectorField`), skew-adjoint bundle operators $S_a$ (`constraintBundleOp`), Lemma 1 (`inner_constraintBundleOp_eq_leviCivita_sub`), Lemma 2 (`alongCurve_acceleration_eq_iterated_add_curvature`), and pointwise first variation of the acceleration constraint pairing (`hasDerivAt_eval_acceleration`).
- [`SectionAlong.lean`](Papers/arxiv_2202_11600/SectionAlong.lean): Continuity and $C^k$ regularity lemmas for vector fields and Levi-Civita covariant derivatives along curves.
- [`VelocityConstraints.lean`](Papers/arxiv_2202_11600/VelocityConstraints.lean): Section 2 linear velocity constraints (`SatisfiesVelocityConstraints`), augmented bienergy functional (`augmentedVelocityBienergy`), normal extremal Euler–Lagrange characterization (`isVelocityConstraintNormalExtremal_iff`), and Remark 1 with speed weight $\sigma$ and potential $V$ (`isVelocityObstacleNormalExtremal_iff`).
- [`AccelerationConstraints.lean`](Papers/arxiv_2202_11600/AccelerationConstraints.lean): Section 3 linear covariant acceleration constraints (`SatisfiesAccelerationConstraints`), orthonormal frame equivalence with underactuated affine connection control systems (`satisfiesAccelerationConstraints_iff_existsUnique_control`, `curveBienergy_eq_half_integral_controlNormSq`), Theorem 1 (`isAccelerationConstraintNormalExtremal_iff`, `normalExtremal_acceleration_el`), Section 4 obstacle avoidance Theorem 2 (`isAccelerationObstacleNormalExtremal_iff`, `normalExtremal_accelerationObstacle_el`), and a curved Riemannian witness on $\mathbb{S}^2$ (`exists_sphereTwo_accelerationConstraintNormalExtremal`).
- [`PlanarRigidBodyMetric.lean`](Papers/arxiv_2202_11600/PlanarRigidBodyMetric.lean): Configuration space $\mathrm{SE}(2) \cong \mathbb{R}^2 \times \mathbb{S}^1$ (`PlanarRigidBodyConfig`), mass-inertia Riemannian metric $g = m(dx \otimes dx + dy \otimes dy) + J\,d\theta \otimes d\theta$ (`planarRigidBodyMetric`), vanishing curvature (`curvatureTensor_planarRigidBody_eq_zero`) and parallel coordinate fields, and covariant acceleration and bitension formulas along parametrized curves (`acceleration_planarCurve`, `bitension_planarCurve`).
- [`PlanarRigidBody.lean`](Papers/arxiv_2202_11600/PlanarRigidBody.lean): Section 3 Example 1 on $(\mathrm{SE}(2), g_{m,J})$: constraint $\mu = \sin\theta\,dx - \cos\theta\,dy$, $g_{m,J}$-orthonormal control equivalence and unscaled-cost counterexample (`isOrthonormalDistributionFrame_planarConstraint`, `underactuatedControl_scaled_cost_eq_half_inner_acceleration`, `example1_unscaled_control_cost_counterexample`), explicit formulas for $X$, $\nabla_{D^2 c/dt^2} X$, and $S$, and normal extremal ODEs specializing Theorem 1 (`planarExample1EulerLagrange_eq_zero_iff`, `normalExtremal_planarExample1_el`, `isAccelerationConstraintNormalExtremal_planarExample1_iff`).
- [`PlanarObstacleAvoidance.lean`](Papers/arxiv_2202_11600/PlanarObstacleAvoidance.lean): Section 4 Example 2 circular obstacle potential $V(x,y,\theta) = \tau / (x^2 + y^2 - r^2)$, repaired gradient $\frac{1}{2}\operatorname{grad}_{g_{m,J}} V$ (`half_mgradient_obstaclePotential`), repaired normal extremal ODEs specializing Theorem 2 (`planarExample2EulerLagrange_eq_zero_iff`, `normalExtremal_planarExample2_el`, `isAccelerationObstacleNormalExtremal_planarExample2_iff`), and the counterexample `example2_unscaled_potential_counterexample`.

# The Objective Deformation Component of a Velocity Field

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Bálint Kaszás, Tiemo Pedergnana, and George Haller, *"The Objective Deformation Component of a Velocity Field"* (`arXiv:2212.06617v1`, DOI `10.1016/j.euromechflu.2022.12.007`).

## Overview

- **Namespace**: `Papers.arxiv_2212_06617`
- **Root module**: [`Papers/arxiv_2212_06617.lean`](Papers/arxiv_2212_06617/)
- **Formalization notes**: Five minor mathematical discrepancies in `arXiv:2212.06617v1` are formalized with counterexamples and sharp repairs in [`Errata.lean`](Papers/arxiv_2212_06617/Errata.lean) and documented under [`## Formalization Notes`](#formalization-notes).

## Module Map

| Module | Source Correspondence (`main.tex`) | Main Content |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2212_06617/Defs.lean) | Sections 2 & 3.1 (`eq:sobolevnorm`–`eq:explicit vrb`) | `Vec3`, `Mat3`, `rigidBodyVel`, `massMeasure`, `massAvg`, `centerOfMass`, `meanVel`, `massL2Sq`, `inertiaIntegrand`, `inertiaTensor`, `angularMomentum`, `optimalAngularVel`, `optimalRigidBodyVel`, `deformationVel`. |
| [`Optimization.lean`](Papers/arxiv_2212_06617/Optimization.lean) | Sections 2, 3.1, 3.2.1; Appendices A, B, F (`eq:functional general def`–`eq:optimal solution-1`) | Orthogonal translational–rotational $L^2$ decomposition, first and second Fréchet variations of $\widetilde{L}_1$, strict global uniqueness of $(\bar{\mathbf{x}}, \bar{\mathbf{v}}, \boldsymbol{\omega}^*)$, time-interval optimality, Pythagorean kinetic energy decomposition, linearity, rigid-body recovery, idempotence $\boldsymbol{\omega}^{(2)} = \mathbf{0}$, constant-density volume-measure equivalence, and $\dot{\bar{\mathbf{x}}} = \bar{\mathbf{v}}$. |
| [`Objectivity.lean`](Papers/arxiv_2212_06617/Objectivity.lean) | Sections 3.2.2 & 3.2.3; Appendices C, D, E (`eq:Frame change`–`eq:equivalent deformation velocity ODE`) | Euclidean frame changes (`frameChange`, `pullbackMeasure`, `transformedVel`, `hasDerivAt_frameChange_trajectory`), objectivity of $\boldsymbol{\Theta}$, $\hat{\boldsymbol{\omega}} = \mathbf{Q}^T(\boldsymbol{\omega} - \dot{\mathbf{q}})$, $\hat{\mathbf{v}}_d = \mathbf{Q}^T \mathbf{v}_d$, global co-moving frame ODEs `IsComovingFrame` ($\mathbf{Q}_{RB}(t) \in \mathrm{SO}(3)$), physical observability $\hat{\mathbf{v}} = \hat{\mathbf{v}}_d = \mathbf{Q}_{RB}^T \mathbf{v}_d$, smooth trajectory conjugacy, and non-conjugacy example for $\mathbf{v}$ vs. $\mathbf{v}_d$. |
| [`Objectivization.lean`](Papers/arxiv_2212_06617/Objectivization.lean) | Section 3.3 (`eq:objectivized scalars`–`eq:mfunc`) | Spatial velocity gradient, curl, $\mathbf{S}_d = \mathbf{S}$, $\mathrm{IVD}_d = \mathrm{IVD}$, pointwise and spatial-integral objectivity of $E_d$, $\mathcal{E}_d$, $H_d$, $\mathbf{p}_d$, $\mathbf{l}_d$, $\mathbf{w}_d$, $\nabla \mathbf{v}_d$, $\mathbf{S}_d$, $\mathbf{W}_d$, Lagrangian `trajectoryLength` objectivity, and non-objectivity counterexample for `turbulentKineticEnergy`. |
| [`SobolevExtension.lean`](Papers/arxiv_2212_06617/SobolevExtension.lean) | Appendix G (`eq:alphanorm`–`eq:omegaalpha`) | Mass-normalized $H^k$ Sobolev norm `sobolevNormSq`, higher-derivative invariance ($i \ge 2$), regularized inertia tensor `inertiaTensorAlpha` ($\boldsymbol{\Theta}_\alpha = \boldsymbol{\Theta} + 2M\alpha\mathbf{I}$), and global uniqueness of `optimalAngularVelAlpha`. |
| [`Examples2D.lean`](Papers/arxiv_2212_06617/Examples2D.lean) | Section 4.1 (`eq:2dsystem`–`eq:streamfn`, Figures 1–3) | Planar-slab reduction (`planar_optimalAngularVel`), Example 1 (`vel2DExample1` vs. symmetric divergence-free `vel2DExample1Symmetric`), Example 2 (`vel2DExample2`, saddle preservation, and explicit unique $\mathbf{Q}_{RB}(t)$), and Example 3 (`gyreStreamFn`, `vel2DExample3`, emergence of boundary stagnation points for $\mathbf{v}_d$). |
| [`Examples3D.lean`](Papers/arxiv_2212_06617/Examples3D.lean) | Section 4.2 (`eq:abc`–`eq:transformed velocity`, Figures 5–6) | Cubic domain $U = [-\pi, \pi]^3$ (`cubeMeasure3D`), ABC flow (`abcVel`, `optimalAngularVel_abcVel`, `deformationVel_abcVel`), Beltrami identities ($\mathcal{E} = 2E$, $H = 4E^2$), non-proportionality of $E_d$ to $\mathcal{E}_d$ and $H_d$, and rotating-frame objectivity vs. time-dependent $\hat{E}(\mathbf{y}, t)$. |
| [`Errata.lean`](Papers/arxiv_2212_06617/Errata.lean) | `main.tex:757, 771, 973–992, 1292–1298, 1338` | Counterexamples and sharp repairs for five mathematical discrepancies in `arXiv:2212.06617v1`. |

## Scope Notes

- All mathematical definitions, variational derivations, objectivity and co-moving frame theorems, physical field objectivization results, Appendix A–G proofs, and analytical 2D/3D examples (Section 4.1 Examples 1–3 and Section 4.2) of `arXiv:2212.06617v1` are formalized in Lean 4 on canonical `Mathlib` and `TauCeti` carriers (`Fin 3 → ℝ`, `Matrix.specialOrthogonalGroup (Fin 3) ℝ`, `Matrix.PosDef`, `TauCeti.crossProductMatrix`, `TauCeti.dysonSeriesLeft`, `TauCeti.integral_annulus_eq_integral_circleMap`).
- Section 4.1 Example 4 (`main.tex:900–940`, Figures 4 and 7) illustrates the decomposition on an empirical AVISO satellite altimetry ocean surface velocity snapshot (computed using the accompanying code linked in Section 6 at `github.com/haller-group/DeformationVelocity`), while Sections 1, 5, and 6 contain motivational, discussion, and code-availability prose without formal theorems.

## Formalization Notes

Five minor mathematical discrepancies in `arXiv:2212.06617v1` (`main.tex`) are formalized with concrete counterexamples and sharp repairs in [`Errata.lean`](Papers/arxiv_2212_06617/Errata.lean) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Example 1 cubic term in Eq. (`eq:2dsystem`) (`main.tex:757` and `main.tex:771`, `arXiv:2212.06617v1`)**:
   - *Printed statement*: The second component of `eq:2dsystem` (`main.tex:757`) prints the cubic term $-0.005\,x(3x^2 - y^2)$ (`Papers.arxiv_2212_06617.vel2DExample1`), while `main.tex:771` reports $\omega_d = -2$ independent of $a$ on $[-a, a]^2 \times [-1, 1]$.
   - *Counterexample*: `Papers.arxiv_2212_06617.errata_eq2dsystem_omega_ne_neg_two` (via `Papers.arxiv_2212_06617.optimalAngularVel_vel2DExample1`) proves $\omega_d = -2 - \frac{11}{3000}a^2 \neq -2$ for all $a > 0$, `Papers.arxiv_2212_06617.errata_eq2dsystem_omega_at_thirty` evaluates $\omega_d = -5.3$ at $a = 30$, and `Papers.arxiv_2212_06617.errata_eq2dsystem_origin_jacobian_det` shows the origin planar Jacobian determinant of $\mathbf{v}_d$ equals $\left(\frac{11}{3000}a^2\right)^2 - 1$ (hyperbolic saddle at $a = 1$, elliptic center at $a = 30$ — contrasting with the hyperbolic saddle plotted in Figure 1(d) from the symmetric field).
   - *Sharp repair*: Replacing $-0.005\,x(3x^2 - y^2)$ by the divergence-free cubic term $-0.005\,y(3x^2 - y^2)$ (`Papers.arxiv_2212_06617.vel2DExample1Symmetric`) yields $\omega_d = -2$ for every $a > 0$ and $t \in \mathbb{R}$ (`Papers.arxiv_2212_06617.errata_eq2dsystem_repair`, `Papers.arxiv_2212_06617.optimalAngularVel_vel2DExample1Symmetric`, and `Papers.arxiv_2212_06617.velGrad_vel2DExample1Symmetric_center_to_saddle`, matching the saddle at the origin in Figure 1(b) and Figure 1(d)).

2. **Appendix G regularized inertia tensor in Eq. (`eq:omegaalpha`) (`main.tex:1338`, `arXiv:2212.06617v1`)**:
   - *Printed statement*: In Appendix G, the mass-normalized Sobolev objective (`eq:alphanorm`, `main.tex:1318`) scales every integral term by $M^{-1}$, whereas `eq:omegaalpha` (`main.tex:1338`) omits the total mass factor $M = \mu(\mathbb{R}^3)$ and writes $\boldsymbol{\Theta}_\alpha = \boldsymbol{\Theta}_0 + 2\alpha\mathbf{I}$ (`Papers.arxiv_2212_06617.unscaledInertiaTensorAlpha`).
   - *Counterexample*: `Papers.arxiv_2212_06617.errata_appendixG_unscaled_not_minimizer` exhibits the uniform cube $[-1, 1]^3$ of mass $M = 8 \neq 1$ with $\alpha = 1$ and $\mathbf{v}(\mathbf{x}) = (0, 0, 1) \times \mathbf{x}$, showing that `Papers.arxiv_2212_06617.unscaledOptimalAngularVelAlpha` evaluates to $(0, 0, 32/11)^T \neq (0, 0, 1)^T$ and strictly fails to minimize `Papers.arxiv_2212_06617.sobolevNormSq`.
   - *Sharp repair*: Using the mass-scaled tensor $\boldsymbol{\Theta}_\alpha = \boldsymbol{\Theta}_0 + 2M\alpha\mathbf{I}$ (`Papers.arxiv_2212_06617.inertiaTensorAlpha`), `Papers.arxiv_2212_06617.errata_appendixG_repair` (via `Papers.arxiv_2212_06617.sobolevNormSq_sub_rigidBodyVel_min` and `Papers.arxiv_2212_06617.sobolevNormSq_sub_rigidBodyVel_eq_min_iff`) proves global optimality and strict uniqueness of `Papers.arxiv_2212_06617.optimalAngularVelAlpha` for all $M > 0$, $\alpha \ge 0$, and $k \ge 1$.

3. **Section 4.2 Beltrami ABC-flow helicity identity (`main.tex:991–992` vs. `eq:objectivized scalars`, `main.tex:654`, `arXiv:2212.06617v1`)**:
   - *Printed statement*: With helicity defined as $H = |\mathbf{v} \cdot (\nabla \times \mathbf{v})|^2$ (`eq:objectivized scalars`, `main.tex:654`), `main.tex:991–992` states that for a Beltrami flow ($\nabla \times \mathbf{v} = \mathbf{v}$), classic helicity equals twice the kinetic energy ($H = 2E$).
   - *Counterexample*: `Papers.arxiv_2212_06617.errata_beltrami_helicity_ne_two_energy` evaluates the ABC flow (`Papers.arxiv_2212_06617.abcVel`) at $A = B = C = 1$, $\mathbf{x} = \mathbf{0}$, showing $\nabla \times \mathbf{v}(\mathbf{0}) = \mathbf{v}(\mathbf{0})$, $E(\mathbf{0}) = 3/2$, and $H(\mathbf{0}) = 9 \neq 3 = 2E(\mathbf{0})$.
   - *Sharp repair*: `Papers.arxiv_2212_06617.errata_beltrami_helicity_eq_four_energy_sq` proves $H(\mathbf{x}) = 4 E(\mathbf{x})^2$ for any Beltrami field with $\nabla \times \mathbf{v}(\mathbf{x}) = \mathbf{v}(\mathbf{x})$, alongside $\mathcal{E}(\mathbf{x}) = 2 E(\mathbf{x})$ (`Papers.arxiv_2212_06617.enstrophy_abcVel` and `Papers.arxiv_2212_06617.helicity_abcVel`).

4. **Section 4.2 ABC-flow deformation velocity sign (`main.tex:973–982`, `arXiv:2212.06617v1`)**:
   - *Printed statement*: Using $\boldsymbol{\omega} = \frac{3}{2\pi^2}(C, A, B)^T$ (`eq:abcomega`), `main.tex:974–981` prints $\mathbf{v}_d = \mathbf{v} - \frac{3}{2\pi^2}(B x_2 - A x_3,\, C x_3 - B x_1,\, A x_1 - C x_2)^T$ in 1-indexed coordinates $(x_1, x_2, x_3)$, reversing the sign of $\boldsymbol{\omega} \times \mathbf{x}$.
   - *Counterexample*: `Papers.arxiv_2212_06617.errata_abc_vd_printed_ne` distinguishes the printed subtraction from `Papers.arxiv_2212_06617.deformationVel` at $A = B = C = 1$, $\mathbf{x} = (0, 1, 0)^T$.
   - *Sharp repair*: `Papers.arxiv_2212_06617.errata_abc_vd_repair` and `Papers.arxiv_2212_06617.deformationVel_abcVel` establish $\mathbf{v}_d = \mathbf{v} - \boldsymbol{\omega} \times \mathbf{x}$ on $[-\pi, \pi]^3$ for all $A, B, C \in \mathbb{R}$.

5. **Appendix F vector triple product sign (`main.tex:1292–1298`, `eq:rigidbody omega`, `arXiv:2212.06617v1`)**:
   - *Printed statement*: In Appendix F (`main.tex:1293` and `eq:rigidbody omega`, `main.tex:1297`), $(\mathbf{x} - \bar{\mathbf{x}}) \times (\mathbf{p} \times (\mathbf{x} - \bar{\mathbf{x}}))$ is expanded with `+` as $|\mathbf{x} - \bar{\mathbf{x}}|^2\mathbf{p} + (\mathbf{x} - \bar{\mathbf{x}}) \otimes (\mathbf{x} - \bar{\mathbf{x}})\mathbf{p}$, whereas the BAC-CAB identity requires `-` to match $\boldsymbol{\Theta}\mathbf{p}$ and yield $\boldsymbol{\Theta}^{-1}\boldsymbol{\Theta}\mathbf{p} = \mathbf{p}$ (`main.tex:1298`).
   - *Counterexample*: `Papers.arxiv_2212_06617.errata_appendixF_plus_ne` gives $\mathbf{x} = (1, 0, 0)^T$, $\bar{\mathbf{x}} = \mathbf{0}$, $\mathbf{p} = (1, 0, 0)^T$, where the `+` form yields $(2, 0, 0)^T \neq \mathbf{0}$.
   - *Sharp repair*: `Papers.arxiv_2212_06617.errata_appendixF_repair` proves the exact BAC-CAB identity with `-` and equates it to `Papers.arxiv_2212_06617.inertiaIntegrand x xBar *ᵥ p`.

Minor typographical notes in `main.tex`:
- **Appendix F (`main.tex:1292`)**: Prints $(\mathbf{v} - \bar{\mathbf{x}})$ instead of $(\mathbf{v} - \bar{\mathbf{v}})$ in the intermediate rigid-body expression; `Papers.arxiv_2212_06617.angularMomentum_rigidBodyVel` uses the velocity residual `v x - meanVel μ v`.
- **Appendix G (`main.tex:1318`, `eq:alphanorm`)**: Prints $D_{\mathbf{x}}^k$ inside $\sum_{i=2}^k \beta_i \|\cdot\|^2$ instead of $D_{\mathbf{x}}^i$; `Papers.arxiv_2212_06617.sobolevNormSq` uses derivative order `i`.
- **Section 4.2 (`main.tex:1075–1076`)**: Refers to panels `(d)–(f)` and `(g)–(i)` of Figure 6, whereas `fig6.pdf` has six panels `(a)–(f)`: `(a)–(c)` show $E$ and $\hat{E}$, and `(d)–(f)` show $E_d$ and $\hat{E}_d$.

## Source & Attribution

- **Title**: *The Objective Deformation Component of a Velocity Field*
- **Author(s)**: Bálint Kaszás, Tiemo Pedergnana, George Haller
- **Copyright**: Copyright © 2022 Bálint Kaszás, Tiemo Pedergnana, George Haller (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.06617 (`arXiv:2212.06617v1`); DOI: https://doi.org/10.1016/j.euromechflu.2022.12.007; arXiv `physics.flu-dyn` (2022).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

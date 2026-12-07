# A Novel Assistive Controller Based on Differential Geometry for Users of the Differential-Drive Wheeled Mobile Robots (`arXiv:2202.01969v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in `arXiv:2202.01969v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical statement and derivation discrepancies identified while formalizing
`Motion_Dar_Differential_Arxiv.tex` (`arXiv:2202.01969v1`), together with the corresponding
machine-checked counterexamples and amended theorems in `namespace Papers.arxiv_2202_01969`.

### 1. Normal-Curvature Sign Between Eqs. (4) and (5) (`Motion_Dar_Differential_Arxiv.tex`, lines 199–209)

- **Source location**: Section II, Eq. (4) (lines 199–202) vs. Eq. (5) (lines 204–209).
- **Note**: Eq. (4) defines $k_n = k_n^w - k_n^s - \gamma_s$
  with $k_n^w = 1 / R_v$ and $k_n^s = 0$. Substituting this literally into
  Eq. (3) yields $k_n = (1 / R_v) - \gamma_s$, whereas
  Eq. (5) and all subsequent formulas in Propositions 1 and 2 and Remark 1
  use $((1 / R_v) + \gamma_s)\mathbf{e}_2$ and $\mathbf{v}_p = \delta(1 + R_v \gamma_s)\mathbf{e}_1$
  (corresponding to $k_n = (1 / R_v) + \gamma_s$).
- **Counterexample and formalization**: `DarbouxKinematics.literalCurvatureAngularVel_ne_virtualWheelAngularVel`
  (specialized to the Whill Model C radius $R_v = 0.133$ in
  `literalCurvatureAngularVel_ne_virtualWheelAngularVel_whill`) shows that the two expressions
  disagree whenever $\delta \neq 0$ and $\gamma_s \neq 0$. `virtualWheelAngularVel` and
  `virtualWheelLinearVel` follow Eq. (5) so that Proposition 1 and
  Remark 1 hold consistently.

### 2. Signed Base Length in Eq. (16) and Signed Angle Difference in Eq. (20) (`Motion_Dar_Differential_Arxiv.tex`, lines 328–333, 360–368)

- **Source location**: Proof of Proposition 2, Eq. (16) (lines 328–333) and Eq. (20) (lines 360–363).
- **Note**:
  1. Eq. (16) states domain $0 \le |u'_{\psi,u}| < \pi / 2$ with
     $l_i = 2 R_v \tan u'_{\psi,u}$. For negative steering angles $u'_{\psi,u} \in (-\pi/2, 0)$,
     $l_i < 0$ is negative rather than the geometric triangle base length
     $2 R_v \tan |u'_{\psi,u}|$, making the literal radical asymmetric between left and right turns
     and unbounded above as $u'_{\psi,u} \to (-\pi/2)^+$ (so $\max\{R_i\}$ used on lines 319 and
     406 does not exist; moreover $\cos(\pm\pi/2) = 0$ excludes the closed endpoints mentioned on
     line 404).
  2. Eq. (20) writes $\Delta\psi = u'_{\psi,u} - \psi(t) = S_c / R_v^2$
     before taking absolute values in Eq. (21)
     ($S_c = R_v^2 |u'_{\psi,u} - \psi(t)|$); when $u'_{\psi,u} < \psi(t)$,
     $u'_{\psi,u} - \psi(t) < 0 \le S_c / R_v^2$.
- **Counterexample and formalization**: `IncircleGeometry.literalRadiusRi_asymmetric` and
  `IncircleGeometry.literalRadiusRi_unbounded_left` verify asymmetry and unboundedness of the
  unsigned expression for any $R_v > 0$, while
  `SphericalCapGeometry.gaussBonnet_signed_diff_ne_capArea_div_sq` verifies the sign mismatch for
  $u'_{\psi,u} < \psi$. `Defs.curvatureRadiusRi` uses $l_i = 2 R_v \tan |u'_{\psi,u}|$, agreeing
  with `literalRadiusRi` on $[0, \pi/2)$ (`curvatureRadiusRi_eq_literalRadiusRi_of_nonneg`),
  matching `Affine.Simplex.inradius` on $(0, \pi/2)$ (`TangentTriangle.tangentTriangle_inradius_eq`),
  and remaining symmetric and bounded in $[R_v/\mu_r, R_v/\mu_r + R_v/2)$ on $(-\pi/2, \pi/2)$.

### 3. Piecewise Smoothness vs. Global $C^\infty$ Smoothness in Proposition 2 (`Motion_Dar_Differential_Arxiv.tex`, line 308)

- **Source location**: Statement of Proposition 2 (lines 308–316).
- **Note**: Proposition 2 describes the geometric controller functions $(\gamma_s, \alpha_s,
  \delta)$ as having $C^\infty$ smoothness. Because of $|u'_{\psi,u}|$ in $R_i$, the square-root
  cap diameter $a_c \propto |u'_{\psi,u} - \psi|^{1/2}$ in $\zeta$, and the piecewise exponential
  branch at $v_v = v_c$ in $\lambda_s$, all three functions are globally continuous and $C^\infty$
  on their open smooth strata, but fail to be differentiable at their switching/cusp points:
  $R_i$ and $\gamma_s$ have distinct one-sided derivatives at $u'_{\psi,u} = 0$, $\zeta$ and
  $\alpha_s$ have a square-root cusp along $u'_{\psi,u} = \psi$, and $\lambda_s$ and $\delta$ have
  a corner at $v_v = v_c$ whenever $u_{v,u} \neq 0$.
- **Counterexample and formalization**: Non-differentiability is proved in
  `IncircleGeometry.not_differentiableAt_curvatureRadiusRi_zero`,
  `IncircleGeometry.not_differentiableAt_normalCurvatureInput_zero`,
  `SphericalCapGeometry.not_differentiableAt_projectionAngleZeta_diag`,
  `SphericalCapGeometry.not_differentiableAt_geodesicCurvatureInput_diag`,
  `ControllerBounds.not_differentiableAt_arcLengthStep_critical`, and
  `ControllerBounds.not_differentiableAt_rollingRate_critical`. Global continuity and `ContDiffOn ℝ ⊤`
  smoothness on each open stratum are proved in `IncircleGeometry`, `SphericalCapGeometry`, and
  `ControllerBounds`.

### 4. Norm Bounds, Shared-Control Dominance, and Rest-Speed Safety in Proposition 2 (`Motion_Dar_Differential_Arxiv.tex`, lines 308, 318–324, 394–408)

- **Source location**: Statement and proof of Proposition 2,
  Eq. (15) (lines 318–324), Eq. (25) (line 395), Eq. (26) (line 400), and Eq. (27) (line 406),
  together with safety conditions (iii)–(iv) referenced on line 308.
- **Note**:
  1. In Eq. (15), the factor $(1 - m)^2$ (with
     $m = 1 / n \in (0, 1)$ for $n > 1$) scales the weighted controller term
     $\|(1 - m)\mathbf{u}_c\|^2$ rather than $\|\mathbf{u}_c\|^2$ itself, and because
     $\gamma_s(R_i) = 1 / R_i$ decreases with $R_i > 0$, the upper bound on $(1 + R_v \gamma_s)^2$
     occurs at $\gamma_s(\min\{R_i\}) = \gamma_s(R_i(0))$ rather than $\gamma_s(\max\{R_i\})$
     (reversing the first inequality in Eq. (27), line 406).
  2. In Eq. (25) (line 395), the third term is written
     $(1 - m)^2 \|\mathbf{u}_c\|$ instead of $(1 - m)^2 \|\mathbf{u}_c\|^2$ (restored in Eq. (26)),
     and the assertion on line 398 that $n > 1$ forces the user terms
     $m^2 \|\mathbf{u}_u\|^2 + 2 m(1 - m)\|\mathbf{u}_u\|\|\mathbf{u}_c\|$ to be smaller than
     $(1 - m)^2 \|\mathbf{u}_c\|^2$ (or that Eq. (26) alone implies $\|\mathbf{u}\|^2 <
     \|\mathbf{u}_b\|^2$) does not hold when $m \|\mathbf{u}_u\|$ is large relative to
     $(1 - m)\|\mathbf{u}_c\|$.
  3. Safety condition (iii) ($|u_v| \le |v_v|$) does not hold unconditionally at $v_v = 0$ when
     $u_{v,u} \neq 0$, and safety condition (iv) ($|\int_0^t u_\omega(\tau)\,d\tau| \le |\psi(t)|$)
     requires a compatible initial heading such as $\psi(0) = 0$.
- **Counterexample and formalization**: Disproved for the literal forms in
  `IncircleGeometry.normalCurvatureInput_sq_zero_gt_pi_div_six`,
  `ControllerBounds.counterexample_literal_norm_bound_factor_and_gamma`,
  `ControllerBounds.counterexample_sharedControl_user_dominance`,
  `ControllerBounds.counterexample_linearVelocitySafety_at_rest`, and
  `DarbouxKinematics.not_orientationSafety_of_nonzero_initial_heading`. Sharp amended bounds and
  exact dominance/safety conditions are established in
  `ControllerBounds.proposition_geometric_controller_norm_bound`,
  `ControllerBounds.proposition_weighted_controller_norm_bound`,
  `ControllerBounds.norm_sq_sharedControl_le`,
  `ControllerBounds.sharedControl_norm_sq_lt_of_quadratic_bound`,
  `ControllerBounds.sharedControl_user_terms_le_controller_term_iff`,
  `ControllerBounds.linearVelocitySafety_of_speed_bound`, and
  `DarbouxKinematics.orientationSafety_of_zero_initial_heading`.

## Source & Attribution

- **Title**: *A Novel Assistive Controller Based on Differential Geometry for Users of the Differential-Drive Wheeled Mobile Robots*
- **Author(s)**: Seyed Amir Tafrishi, Ankit A. Ravankar, Jose Salazar (Jose Victorio Salazar Luces), Yasuhisa Hirata
- **Copyright**: Copyright © 2022 Seyed Amir Tafrishi, Ankit A. Ravankar, Jose Salazar, Yasuhisa Hirata (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.01969 (`arXiv:2202.01969v1`); arXiv cs.RO / math.DG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Experimental section boundary**: Section V (*Experimental Studies*) reports empirical human-subject trials with six participants driving a Whill Model C wheelchair along Viviani and spiral trajectories together with NASA-TLX workload ratings. Those empirical plots and survey statistics lie outside theorem-proving scope; the physical Whill Model C parameters from Section V ($l = 0.5\text{ m}$, $R_v = 0.133\text{ m}$, $T = 2$, $\lambda_t = 25$, $\sigma = 0.38$, $v_m = 3\text{ m/s}$) are formalized in `ControllerBounds.lean` (`whill_wheelchair_joint_verification`) to demonstrate joint satisfiability of the kinematic, geometric, and safety hypotheses.
- **Formalization notes**: Statement discrepancies in `arXiv:2202.01969v1` (sign conventions in curvature differences and negative steering angles, piecewise smoothness at switching/cusp loci, and Euclidean norm-bound inequalities in Proposition 2) are documented in `## Formalization Notes` alongside machine-checked counterexamples and sharp amended statements.

## Module Overview

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2202_01969/Defs.lean` | Differential-drive kinematics on `EuclideanSpace ℝ (Fin 3)`, wheel-to-body matrices, planar Darboux frame vectors, virtual-wheel cross-product velocities, shared-control law on `EuclideanSpace ℝ (Fin 2)`, safety conditions, and assistive geometric controller functions |
| `Papers/arxiv_2202_01969/DarbouxKinematics.lean` | Wheel-velocity bijection, `darbouxOrthonormalBasis`, cross-product identities, Proposition 1 (`proposition_darboux_control_input`), shared-control convex combination and $n \to \infty$ limit, and trajectory yaw-integral safety |
| `Papers/arxiv_2202_01969/TangentTriangle.lean` | Construction of the Figure 4 tangent isosceles `Affine.Triangle` in `EuclideanSpace ℝ (Fin 2)` and identification of `Affine.Simplex.inradius` with Heron's radical and $R_v \sin\theta / (1 + \sin\theta)$ |
| `Papers/arxiv_2202_01969/IncircleGeometry.lean` | Symmetry, strict monotonicity, sharp bounds, Remark 1 velocity decrease, piecewise $C^\infty$ smoothness, and corner/asymmetry counterexamples for $R_i$ and $\gamma_s$ |
| `Papers/arxiv_2202_01969/SphereSurface.lean` | Extrinsic `ParametricSurface` Gaussian curvature $K = 1/R_v^2$, area element, Archimedes hat-box height, cap base diameter, and Gauss–Bonnet integral over a spherical cap of radius $R_v$ |
| `Papers/arxiv_2202_01969/SphericalCapGeometry.lean` | Spherical-cap radicand nonnegativity, scale invariance, Remark 2 monotonicity, $\zeta < \pi / 2$ bounds, piecewise $C^\infty$ smoothness, and diagonal cusp non-differentiability for $\zeta$ and $\alpha_s$ |
| `Papers/arxiv_2202_01969/ControllerBounds.lean` | Rolling-rate damping and high-speed limit (Remark 3), amended Proposition 2 norm bounds and Cauchy–Schwarz shared-control stability (Remark 4), linear-velocity safety bound, formalization notes counterexamples, and Whill Model C wheelchair verification |

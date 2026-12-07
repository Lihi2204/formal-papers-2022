# Singularly Perturbed Averaging with Application to Bio-Inspired 3D Source Seeking

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mahmoud Abdelgalil, Asmaa Eldesoukey, and Haithem Taha, *Singularly Perturbed Averaging with Application to Bio-Inspired 3D Source Seeking* (`arXiv:2203.16808v1`, `2022-03-31`).

## Formalization Notes

The following discrepancies and standing-assumption clarifications in `3d_source_seeking.tex` (`arXiv:2203.16808v1`, `2022-03-31`) were identified and resolved during formalization. Entries 1–5 include machine-checked witnesses and amended statements in `Papers/arxiv_2203_16808/ErrataWitnesses.lean`.

### 1. Codomain Typo in Assumption 2.1(2)

- **Source text**: Assumption 2.1(2) states $\mathbf{g}_i(\cdot,\cdot,\tau)\in\mathcal{C}^{3-i}(\mathbb{R}^{n+m};\mathbb{R}^n)$ and $\mathbf{g}_i\in\mathcal{C}^0(\mathbb{R}^{n+m+1};\mathbb{R}^n)$, writing the codomain as $\mathbb{R}^n$ instead of $\mathbb{R}^m$.
- **Note**: In Eq. (2), $\mathbf{y}\in\mathbb{R}^m$ satisfies $\dot{\mathbf{y}} = \mathbf{g}(\mathbf{x},\mathbf{y},t,\omega) + \omega^{-1/2}\mathbf{g}_3(\mathbf{x},\mathbf{y},t,\omega)$, so $\mathbf{g}_i$ takes values in the fast state space $\mathbb{R}^m$, not $\mathbb{R}^n$ (in Section III, $n = 12$ and $m = 2$).
- **Resolution & Lean witness**: `IsRegularSingPert` in `Defs.lean` types $g_i : E \to F \to \mathbb{R} \to F$. Theorem `Papers.arxiv_2203_16808.erratum_asmpA_codomain_n_ne_m` (`ErrataWitnesses.lean`) verifies $\dim_{\mathbb{R}}(\mathbb{R}^3 \times \mathbb{R}^{3\times 3}) \neq \dim_{\mathbb{R}} \mathbb{R}^2$ ($12 \neq 2$) while instantiating `IsRegularSingPert` on the 3D source-seeking system.

### 2. Reversed Cross-Product Sign in Averaged Angular Velocity (Eq. (27))

- **Source text**: In the proof of Proposition III.1, Eq. (27) writes the averaged body-frame angular velocity vector as
  $$\bar{\bm{\Lambda}}(\mathbf{p},\mathbf{Q}) = \frac{1}{4}\mathbf{Q}^\intercal \nabla c(\mathbf{p})\times\mathbf{e}_1$$
  (additionally, Eq. (26) prints unbarred $(\mathbf{p},\mathbf{Q})$ in $\widehat{\bar{\bm{\Lambda}}}(\mathbf{p},\mathbf{Q})$, just as Eq. (9) prints unbarred $\mathbf{x}$ in $\bar{\mathbf{y}} = \bm{\varphi}_0(\mathbf{x})$).
- **Note**: Under the standard hat-map convention $\widehat{\mathbf{u}}\mathbf{v} = \mathbf{u}\times\mathbf{v}$ used throughout Section III (including Eq. (31)), the vector triple product gives
  $$\left(\frac{1}{4}(\mathbf{Q}^\intercal \nabla c(\mathbf{p}))\times\mathbf{e}_1\right)\times\mathbf{e}_1 = -\frac{1}{4}(\mathrm{Id} - \mathbf{e}_1\mathbf{e}_1^\intercal)\mathbf{Q}^\intercal \nabla c(\mathbf{p}),$$
  which has the sign opposite to both the componentwise averaged rotational equation $\dot{\bar{\mathbf{q}}}_1 = \frac{1}{4}(\bar{\mathbf{q}}_2\bar{\mathbf{q}}_2^\intercal + \bar{\mathbf{q}}_3\bar{\mathbf{q}}_3^\intercal)\nabla c(\bar{\mathbf{p}})$ and the projection identity $\bar{\bm{\Lambda}}(\bar{\mathbf{p}},\bar{\mathbf{Q}})\times\mathbf{e}_1 = +\frac{1}{4}(\mathrm{Id} - \mathbf{e}_1\mathbf{e}_1^\intercal)\bar{\mathbf{Q}}^\intercal\nabla c(\bar{\mathbf{p}})$ in Eq. (32).
- **Resolution & Lean witness**: `sourceAvgAngVel` (`SourceSeekingSetup.lean`) defines $\bar{\bm{\Lambda}}(\mathbf{p},\mathbf{Q}) = \frac{1}{4}\mathbf{e}_1\times(\mathbf{Q}^\intercal \nabla c(\mathbf{p})) = -\frac{1}{4}((\mathbf{Q}^\intercal \nabla c(\mathbf{p}))\times\mathbf{e}_1)$ (`sourceAvgAngVel_eq_neg_cross`), which satisfies `sourceAvgAngVel_cross_basisVec1` (matching Eq. (32)) and equals the exact second-order Lie-bracket average of the 3D source-seeking system (`reducedAvgField_sourceSeeking` in `SourceSeekingAveraging.lean`). Theorem `Papers.arxiv_2203_16808.erratum_avg_rot_vel_sign_counterexample` (`ErrataWitnesses.lean`) evaluates the concave quadratic signal $c(\mathbf{p}) = -\tfrac{1}{2}\lVert\mathbf{p}\rVert^2$ (`IsSourceSeekingSignal c 0`) at $\mathbf{p}_0 = (0,-4,0)^\intercal$, $\mathbf{Q}_0 = I_3$, proving that the printed cross product contradicts both Eq. (32) and `reducedAvgField`, whereas `sourceAvgAngVel` satisfies both.

### 3. Dimension Typo and Unoriented Radial Unboundedness in Assumption 3.1

- **Source text**: Assumption 3.1 requires $c\in\mathcal{C}^3(\mathbb{R}^3;\mathbb{R})$ to be radially unbounded, have a unique critical point $\mathbf{p}^*\in\mathbb{R}^3$ with $\nabla c(\mathbf{p}) = 0 \iff \mathbf{p} = \mathbf{p}^*$, and satisfy $c(\mathbf{p}^*) - c(\mathbf{p}) \leq \kappa \lVert \nabla c(\mathbf{p})\rVert^2$ for all $\mathbf{p}\in\mathbb{R}^n$ and $\kappa > 0$.
- **Note**:
  1. The domain of $\mathbf{p}$ is $\mathbb{R}^3$, not $\mathbb{R}^n$.
  2. Standard unoriented radial unboundedness $|c(\mathbf{p})| \to \infty$ as $\lVert\mathbf{p}\rVert \to \infty$ allows $c(\mathbf{p}) \to +\infty$ (a global minimum rather than a global maximum at $\mathbf{p}^*$). For the convex paraboloid $c(\mathbf{p}) = \lVert\mathbf{p}\rVert^2$ with $\mathbf{p}^* = 0$, $c \in C^3(\mathbb{R}^3; \mathbb{R})$, $|c(\mathbf{p})| \to \infty$, $\nabla c(\mathbf{p}) = 2\mathbf{p} = 0 \iff \mathbf{p} = 0$, and $c(0) - c(\mathbf{p}) = -\lVert\mathbf{p}\rVert^2 \leq 0 \leq \kappa \lVert\nabla c(\mathbf{p})\rVert^2$ holds for every $\kappa > 0$, yet the trajectory $(\mathbf{p}(t), \mathbf{Q}(t)) = (e^{2t}\mathbf{e}_1, I_3)$ of the reduced averaged system (Eqs. (25)–(26)) diverges exponentially from $\{0\} \times \mathrm{SO}(3)$.
- **Resolution & Lean witness**: `IsSourceSeekingSignal` (`SourceSeekingSetup.lean`) requires oriented coercivity $c(\mathbf{p}^*) - c(\mathbf{p}) \to +\infty$ as $\lVert\mathbf{p}\rVert \to \infty$ (`Tendsto (fun p ↦ c p_star - c p) (cobounded _) atTop`), which holds for the Section IV benchmark $c(\mathbf{p}) = -\log(1 + \lVert\mathbf{p}\rVert^2/2)$ (`tendsto_logQuadraticSignal_cobounded` in `SourceSeekingStability.lean`) and implies GUAS (`sourceTargetSet_isAutGUASOn_sourceAvgField`) and SPUAS (`sourceTargetSet_isSingularlySPUASOn_closedLoop`). Theorem `Papers.arxiv_2203_16808.not_isAutGUASOn_convex_paraboloid_witness` (`SourceSeekingSetup.lean`, re-exported as `erratum_asmpB_unoriented_coercivity_counterexample` in `ErrataWitnesses.lean`) proves that $c(\mathbf{p}) = \lVert\mathbf{p}\rVert^2$ satisfies all printed conditions of Assumption 3.1 while failing GUAS.

### 4. Initial-Time Phase Shift $\theta = \tau + \omega t_0$ in Eqs. (37)–(42)

- **Source text**: Under the time scaling $\tau = \omega(t - t_0)$ with $\varepsilon = 1/\sqrt{\omega}$, Eqs. (37)–(42) evaluate $\bm{\varphi}_i(\mathbf{x}, \tau)$, $\mathbf{v}_i(\mathbf{x}, \mathbf{z}, \tau)$, and $\mathbf{h}_i(\mathbf{x}, \mathbf{z}, \tau)$ at $\tau$ rather than $\theta = \tau + \omega t_0$.
- **Note**: Since $\omega t = \omega(t_0 + \varepsilon^2 \tau) = \tau + \omega t_0$, the periodic arguments $\mathbf{f}_i(\mathbf{x}, \mathbf{y}, \omega t)$ and $\mathbf{g}_i(\mathbf{x}, \mathbf{y}, \omega t)$ in Eq. (2) equal $\mathbf{f}_i(\mathbf{x}, \mathbf{y}, \tau + \omega t_0)$ and $\mathbf{g}_i(\mathbf{x}, \mathbf{y}, \tau + \omega t_0)$, which coincide with evaluation at $\tau$ only when $t_0 = 0$ (or $\omega t_0 \in T\mathbb{Z}$).
- **Resolution & Lean witness**: `NearIdentityShift.lean` evaluates `nearIdZ`, `nearIdY`, `shiftedV1`, `shiftedV2`, `shiftedH1`, and `shiftedH2` at $\theta = \tau + (\varepsilon^2)^{-1} t_0$, recovering exact trajectory equivalence (`IsRegularSingPert.isSingPertSolIn_iff_isShiftedSingPertSolIn`) and $t_0$-uniform bounds (`IsRegularSingPert.exists_shifted_bounds`). Theorem `Papers.arxiv_2203_16808.erratum_shifted_phase_t0_counterexample` (`ErrataWitnesses.lean`) exhibits $f_1(x, y, s) = \cos s$ at $t_0 = \pi/2$, $\omega = 1$, $\tau = 0$, where evaluation at $\theta = \pi/2$ gives $0$ while evaluation at $\tau = 0$ gives $1$.

### 5. Base Point of $\partial_{\mathbf{w}}\mathbf{g}_1$ in $\mathbf{h}_2$ (Eq. (42))

- **Source text**: In Eq. (42), $\mathbf{h}_2(\mathbf{x}, \mathbf{z}, \tau)$ writes $+\partial_{\mathbf{w}}\mathbf{g}_1(\mathbf{x}, \mathbf{w}, \tau)|_{\mathbf{w}=\bm{\varphi}_0(\mathbf{x})}\bm{\varphi}_1(\mathbf{x}, \tau)$, whereas $\mathbf{v}_2(\mathbf{x}, \mathbf{z}, \tau)$ evaluates $\mathbf{C}(\mathbf{x}, \mathbf{z} + \bm{\varphi}_0(\mathbf{x}), \tau)\bm{\varphi}_1(\mathbf{x}, \tau)$ at $\mathbf{z} + \bm{\varphi}_0(\mathbf{x})$.
- **Note**: Expanding $\mathbf{g}_1(\mathbf{x}, \mathbf{z} + \bm{\varphi}_0(\mathbf{x}) + \varepsilon\bm{\varphi}_1 + \varepsilon^2\bm{\varphi}_2, \theta)$ in powers of $\varepsilon$ yields $\partial_{\mathbf{w}}\mathbf{g}_1(\mathbf{x}, \mathbf{z} + \bm{\varphi}_0(\mathbf{x}), \theta)\bm{\varphi}_1(\mathbf{x}, \theta)$ at order $\varepsilon^2$. Evaluating $\partial_{\mathbf{w}}\mathbf{g}_1$ at $\bm{\varphi}_0(\mathbf{x})$ instead leaves the residual $\varepsilon^2(\partial_{\mathbf{w}}\mathbf{g}_1(\mathbf{x}, \mathbf{z} + \bm{\varphi}_0(\mathbf{x}), \theta) - \partial_{\mathbf{w}}\mathbf{g}_1(\mathbf{x}, \bm{\varphi}_0(\mathbf{x}), \theta))\bm{\varphi}_1(\mathbf{x}, \theta)$ inside $\varepsilon^3 \mathbf{h}_3$, so $\lVert \mathbf{h}_3 \rVert \leq B_{h_3} + C_{h_3}\varepsilon^{-1}$ rather than $O(1)$, while $\varepsilon^3 \lVert \mathbf{h}_3 \rVert \leq (B_{h_3} + C_{h_3})\varepsilon^2 = O(\varepsilon^2)$ remains small enough that Lemma B.2, Proposition B.1, Theorem II.1, and Proposition III.1 all hold unchanged.
- **Resolution & Lean witness**: `shiftedH2` (`NearIdentityShift.lean`) matches Eq. (42) verbatim, `IsRegularSingPert.exists_shifted_bounds` (`NearIdentityBounds.lean`) establishes the exact `B_h3 + C_h3 * ε⁻¹` bound on `shiftedH3`, and `shifted_fast_exp_bound` (`BoundaryLayerLyapunov.lean`) absorbs $\varepsilon^3 \lVert \mathbf{h}_3 \rVert = O(\varepsilon^2)$ into the quadratic Lyapunov estimate. Theorem `Papers.arxiv_2203_16808.erratum_h2_partial_w_g1_residual` (`ErrataWitnesses.lean`) computes the explicit nonzero residual $2 z \cos\tau \cdot \varphi_1$ for $g_1(x, y, \tau) = y^2 \cos\tau$.

### 6. Joint Spatial-Derivative Continuity and Uniform Compact Remainder Bounds in Assumption 2.1

- **Source text**: Assumption 2.1(1)–(2) and (4) require $\mathbf{f}_i(\cdot,\cdot,\tau), \mathbf{g}_i(\cdot,\cdot,\tau) \in \mathcal{C}^{3-i}$ for each fixed $\tau$ alongside joint continuity in $(\mathbf{x},\mathbf{y},\tau)$, and require $\mathbf{f}_3, \mathbf{g}_3$ to be locally Lipschitz in $(\mathbf{x},\mathbf{y})$ and jointly continuous in $(\mathbf{x},\mathbf{y},t,\omega)$.
- **Note**: The Appendix B proof differentiates under the integral sign with respect to $\mathbf{x}$ and requires compact-set Lipschitz constants and remainder bounds to hold uniformly in $\tau \in \mathbb{R}$, $t \in \mathbb{R}$, and sufficiently large $\omega$.
- **Resolution**: `IsRegularSingPert` (`Defs.lean`) packages joint continuity of spatial derivatives via `ContDiffSpatial` and requires uniform compact boundedness and local Lipschitz bounds for $(\mathbf{f}_3, \mathbf{g}_3)$ over all $t \in \mathbb{R}$ and $\omega \geq \omega_0$ (for some $\omega_0 > 0$). Both conditions are verified for the 3D source-seeking system in `isRegularSingPert_sourceSeeking` (`SourceSeekingEmbedding.lean`).

### 7. Initial-Time Shifted Forward Intervals in Definition A.1

- **Source text**: Definition A.1 (Appendix A) states stability, attractivity, and uniform boundedness for all $t_0 \in \mathbb{R}$ over the unshifted intervals $t \in [0,\infty)$, $t_1 \in [T_f,\infty)$, and $t_2 \in [T_f/\omega,\infty)$.
- **Note**: Because the initial condition $(\mathbf{x}(t_0), \mathbf{y}(t_0)) = (\mathbf{x}_0, \mathbf{y}_0)$ is imposed at $t = t_0$ (matching Proposition B.1, which approximates trajectories on $[t_0, t_0 + t_f]$), the forward intervals must be shifted by $t_0$.
- **Resolution**: `IsSingularlySPUASOn` (`SingularPerturbation.lean`) evaluates the three SPUAS conditions on $[t_0, \infty)$, $[t_0 + T_f, \infty)$, and $[t_0 + T_f/\omega, \infty)$, respectively.

### 8. Parametric $(\mathbf{x}, \tau)$ Domain of $\bm{\varphi}_i$ in Lemma B.1

- **Source text**: Lemma B.1 (Appendix B) states that the periodic BVPs have unique solutions $\bm{\varphi}_i \in \mathcal{C}^{3-i}(\mathbb{R}^n; \mathbb{R}^m)$, omitting the fast-time variable $\tau$ from the domain.
- **Note**: Each $\bm{\varphi}_i(\mathbf{x}, \tau)$ depends jointly on $(\mathbf{x}, \tau) \in \mathbb{R}^n \times \mathbb{R}$, is $T$-periodic and continuously differentiable in $\tau$, and is $C^{3-i}$ in $\mathbf{x}$ with spatial derivatives jointly continuous in $(\mathbf{x}, \tau)$.
- **Resolution**: `PeriodicBVP.lean` types `reducedPhi1` and `reducedPhi2` as maps $E \to \mathbb{R} \to F$ and proves `ContDiffParam (3 - i)` regularity together with $T$-periodicity and $\tau$-differentiability (`IsRegularSingPert.contDiffParam_reducedPhi1`, `IsRegularSingPert.contDiffParam_reducedPhi2`, and companions).

## Source & Attribution

- **Title**: *Singularly Perturbed Averaging with Application to Bio-Inspired 3D Source Seeking*
- **Author(s)**: Mahmoud Abdelgalil, Asmaa Eldesoukey, Haithem Taha
- **Copyright**: Copyright © 2022 Mahmoud Abdelgalil, Asmaa Eldesoukey, Haithem Taha (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.16808 (`arXiv:2203.16808v1`, `2022-03-31`); arXiv `math.OC` (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled mathematical definitions, lemmas, propositions, and theorems in `arXiv:2203.16808v1` (Sections II–IV and Appendices A–B, excluding the commented-out `\iffalse 0 ... \fi` motivational draft blocks in `3d_source_seeking.tex`) are formalized in namespace `Papers.arxiv_2203_16808` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

## Module Overview & Source Correspondence

| Paper Location (`arXiv:2203.16808v1`) | Lean Module | Key Declarations (`Papers.arxiv_2203_16808.*`) |
|:--- |:--- |:--- |
| Section II, Eqs. (1)–(13), Assumption 2.1 | `Defs.lean` | `ContDiffParam`, `ContDiffSpatial`, `IsRegularSingPert`, `singPertTotalX`, `singPertTotalY`, `reducedTildeF1`, `reducedTildeF2`, `reducedAvgField` |
| Section II, Eqs. (7)–(13) (second-order oscillatory averaging) | `SecondOrderAveraging.lean` | `secondOrderAvgField`, `secondOrderAvg_traj_approx_on`, `secondOrderAvg_global_bounded_on`, `isSecondOrderSPUASOn_of_avgGUAS` |
| Appendix B, Lemma B.1, Eqs. (38)–(42) | `PeriodicBVP.lean` | `periodicBVPSol`, `hasDerivAt_periodicBVPSol`, `periodicBVPSol_periodic`, `isPeriodicBVP_iff`, `reducedPhi1`, `reducedPhi2` |
| Appendix B, Eqs. (32)–(37) (near-identity shift & shifted system) | `NearIdentityShift.lean` | `nearIdZ`, `nearIdY`, `shiftedV1`, `shiftedV2`, `shiftedH1`, `shiftedH2`, `shiftedV3`, `shiftedH3`, `IsShiftedSingPertSolIn`, `isSingPertSolIn_iff_isShiftedSingPertSolIn` |
| Appendix B (uniform compact Lipschitz & remainder bounds) | `NearIdentityBounds.lean` | `IsRegularSingPert.exists_shifted_bounds` |
| Appendix B (local existence, uniqueness & continuation) | `SingularPerturbationWellPosedness.lean` | `isSingPertSolIn_Icc_eqOn`, `isShiftedSingPertSolIn_Icc_eqOn`, `exists_isShiftedSingPertSolIn_Icc_of_stepInvariant` |
| Appendix B, Eqs. (45)–(48) (Hurwitz quadratic Lyapunov decay) | `BoundaryLayerLyapunov.lean` | `shifted_fast_exp_bound` |
| Appendix B, Eqs. (49)–(67) (slow-block Grönwall estimate) | `BoundaryLayerSlowBounds.lean` | `shifted_slow_block_gronwall` |
| Appendix B, Lemma B.2, Eqs. (43)–(67) | `BoundaryLayerLemma.lean` | `shifted_trajectory_approx_on`, `shifted_trajectory_approx` |
| Appendix A, Definition A.1; Appendix B, Proposition B.1; Section II, Theorem II.1 | `SingularPerturbation.lean` | `IsSingularlySPUASOn`, `IsSingularlySPUAS`, `singPert_trajectory_approx_on`, `singPert_trajectory_approx`, `isSingularlySPUASOn_of_reducedAvgField`, `isSingularlySPUAS_of_reducedAvgField` |
| Section III, Eqs. (14)–(20), Assumption 3.1, Eqs. (25)–(30) | `SourceSeekingSetup.lean` | `IsSourceSeekingSignal`, `sourceKinematics`, `sourceControlLaw`, `sourcePhaseManifold`, `sourceTargetSet`, `sourceAvgField`, `sourceTargetSet_isAutGUASOn_sourceAvgField`, `not_isAutGUASOn_convex_paraboloid_witness` |
| Section III, Eqs. (20)–(24) (co-rotating frame & singularly perturbed embedding) | `SourceSeekingEmbedding.lean` | `sourceSensorOffset`, `sourceSingPertF1`–`sourceSingPertG3`, `isSourceSeekingRotFrameSolOn_iff_isSingPertSolIn`, `isRegularSingPert_sourceSeeking` |
| Section III, Eqs. (25)–(27) (second-order Lie-bracket averaging) | `SourceSeekingAveraging.lean` | `sourceReducedPhi1`, `reducedPhi1_sourceSeeking`, `filterC_reducedPhi1_sourceSeeking`, `reducedAvgField_sourceSeeking` |
| Section III, Proposition III.1 & Remark 4, Eqs. (35)–(36); Section IV | `SourceSeekingStability.lean` | `sourceTargetSet_isSingularlySPUASOn_rotFrame`, `sourceTargetSet_isSingularlySPUASOn_closedLoop`, `lieBracketAvgField`, `not_isAutGUASOn_lieBracketAvgField`, `logQuadraticSignal`, `contDiff_logQuadraticSignal`, `tendsto_logQuadraticSignal_cobounded`, `gradient_logQuadraticSignal_eq_zero_iff`, `logQuadraticSignal_sub_le_norm_gradient_sq_on_ball` |
| Documented formalization notes (`arXiv:2203.16808v1`) | `ErrataWitnesses.lean` | `erratum_asmpA_codomain_n_ne_m`, `erratum_avg_rot_vel_sign_counterexample`, `erratum_asmpB_unoriented_coercivity_counterexample`, `erratum_shifted_phase_t0_counterexample`, `erratum_h2_partial_w_g1_residual` |

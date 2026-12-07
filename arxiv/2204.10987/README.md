# Formalization of *Koopman-based Policy Iteration for Robust Optimal Control* (`arxiv-2204.10987`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of:

> Alexander Krolicki, Sarang Sutavani, and Umesh Vaidya,
> *Koopman-based Policy Iteration for Robust Optimal Control*, `arXiv:2204.10987v1`
> (`root.tex`).

## Formalization Notes

Paper: Alexander Krolicki, Sarang Sutavani, and Umesh Vaidya,
*Koopman-based Policy Iteration for Robust Optimal Control* (`arXiv:2204.10987v1`,
`root.tex`).

### 1. Closed-Loop Trajectory Uniform Continuity in Barbalat's Lemma Proof (`root.tex:269`)

1. **Exact source location**:
   `root.tex`, Section III, proof of Theorem 1, line 269:
   > "Furthermore, $[\mathbb{U}_t \varphi]$ is uniformly continuous w.r.t. time which follows from the definition of the Koopman operator semi-groups and the fact that the solution of the closed loop system is uniformly continuous w.r.t. time."

2. **Mathematical explanation**:
   Under the paper's standing assumptions (`\label{assume_dynamics}` and `\label{assume_optimization}`: $\mathbf{f}, \mathbf{g}, \mathbf{h}, k, \ell \in \mathcal{C}^1(\mathbb{R}^n)$ with $\mathbf{f}(0) = 0$ and finite value $V^\star(\mathbf{x})$), a forward closed-loop trajectory $\mathbf{s}_t(\mathbf{x})$ on $[0, \infty)$ need not be uniformly continuous in $t$ unless the forward trajectory (or closed-loop vector field along the trajectory) is bounded. For example, on $\mathbb{R}$ with $f(x) = x$ and $g = h = q = k^\star = \ell^\star = V^\star = 0$, every smoothness, equilibrium, Koopman/classical HJIE, finite value-integral, and global saddle-point condition holds, yet the forward trajectory $s_t(1) = e^t$ is not uniformly continuous on $[0, \infty)$.

3. **Compiling Lean counterexamples satisfying all standing hypotheses**:
   - `Papers.arxiv_2204_10987.not_uniformContinuousOn_exp_flow` in `Papers/arxiv_2204_10987/KoopmanGenerator.lean`.
   - `Papers.arxiv_2204_10987.not_uniformContinuousOn_closedLoop_of_feedback_saddle` in `Papers/arxiv_2204_10987/RobustControl.lean`:
     ```lean
     theorem not_uniformContinuousOn_closedLoop_of_feedback_saddle :
         let f : ℝ → ℝ := id
         let g : ℝ → ℝ := 0
         let h : ℝ → ℝ := 0
         let q : ℝ → ℝ := 0
         let kStar : ℝ → ℝ := 0
         let lStar : ℝ → ℝ := 0
         let VStar : ℝ → ℝ := 0
         let s : ℝ → ℝ → ℝ := fun t x ↦ Real.exp t * x
         IsSmoothEquilibriumDynamics f g h ∧
           ContDiff ℝ 1 q ∧ (∀ x : ℝ, 0 ≤ q x) ∧ ContDiff ℝ 1 kStar ∧ ContDiff ℝ 1 lStar ∧
           IsAutonomousFlow (closedLoopField f g h kStar lStar) s ∧
           feedbackValueIntegral s q 1 1 kStar lStar = VStar ∧
           IsKoopmanHJISol f g h q 1 1 VStar ∧ IsClassicalHJISol f g h q 1 1 VStar ∧
           (∀ (x : ℝ → ℝ) (u w : ℝ → ℝ),
             gamePerformanceIndex q 1 1 x kStar w ≤ 0 ∧ 0 ≤ gamePerformanceIndex q 1 1 x u lStar) ∧
           ¬ UniformContinuousOn (fun t : ℝ ↦ s t (1 : ℝ)) (Ici (0 : ℝ))
     ```

4. **Amended proofs**:
   - `Papers.arxiv_2204_10987.IsAutonomousFlow.tendsto_koopmanOp_zero_of_integrableOn` (`KoopmanGenerator.lean`) explicitly includes the missing `UniformContinuousOn (fun t ↦ Dynamics.Semigroup.koopmanOp s t φ x) (Ici 0)` hypothesis.
   - `Papers.arxiv_2204_10987.isKoopmanPolicyEvalSol_feedbackValueIntegral` and `Papers.arxiv_2204_10987.koopmanHJI_of_openLoop_saddlePoint` (`KoopmanHJI.lean`) prove the policy-evaluation PDE `\eqref{ee}` and Theorem 1 directly from the semiflow integral-shift identity (`IsAutonomousFlow.integral_hasDerivWithinAt_koopmanOp_eq`) under $C^1$ differentiability of the value function and local integrability, without requiring global trajectory uniform continuity.

---

### 2. Disturbance Weight Sign/Exponent in Game Algebraic Riccati Equation (`root.tex:349`)

1. **Exact source location**:
   `root.tex`, Section V.A, Eq. `\eqref{hcare}`, lines 347–358:
   $$A^\top P + P A - P[H, B]\begin{bmatrix}-\gamma^2 I & 0 \\ 0 & I\end{bmatrix}\begin{bmatrix}H^\top \\ B^\top\end{bmatrix}P + C^\top C = 0.$$

2. **Mathematical explanation**:
   Expanding the block matrix product gives
   $$A^\top P + P A + \gamma^2 P H H^\top P - P B B^\top P + C^\top C = 0,$$
   which weights the disturbance quadratic term by $+\gamma^2$ rather than $+\gamma^{-2}$ (the bottom-left diagonal entry should be $-\gamma^{-2} I$, matching the classical HJIE `\eqref{HJI_orig}` on lines 221–224 and the numerical Riccati solution $P$ in `\eqref{3D P}`).

3. **Compiling Lean counterexample**:
   `Papers.arxiv_2204_10987.printed_hcare_typo_counterexample` in `Papers/arxiv_2204_10987/AnalyticalExamples.lean` exhibits $A = -I_3$, $B = [0, 0, 1]^\top$, $H = [1, 0, 0]^\top$, $Q = \mathrm{diag}(49/25, 2, 3)$, $\gamma = 5$, and $P = I_3$, where $P$ solves the true $\gamma^{-2}$-weighted GARE and both the classical and Koopman HJIEs (`IsGARESol`, `IsClassicalHJISol`, `IsKoopmanHJISol`), yet `printedHCAREResidual A b d Q 5 P ≠ 0` (the `(0, 0)` entry evaluates to `624 / 25 ≠ 0`).

4. **Amended equivalence**:
   `Papers.arxiv_2204_10987.isClassicalHJISol_quadObservable_iff_isGARESol` and `Papers.arxiv_2204_10987.isKoopmanHJISol_quadObservable_iff_isGARESol` (`AnalyticalExamples.lean`) prove the exact equivalence between $V(x) = \langle x, P x\rangle$ solving the classical/Koopman HJIE and $P$ solving the symmetric GARE $A^\top P + P A - r^{-1} P b b^\top P + \gamma^{-2} P d d^\top P + Q = 0$.

---

### 3. Example 3 Disturbance Vector Field (`root.tex:419`)

1. **Exact source location**:
   `root.tex`, Section V.C, line 419:
   $$\mathbf{h}(x) = \begin{bmatrix} 0 \\ \sin(4x_1) + 4 \end{bmatrix}.$$

2. **Mathematical explanation**:
   Both the drift term $-\frac{x_2(\sin(4x_1)+2)^2}{4\gamma^2}$ on line 412 and the analytical optimal adversarial policy $\omega^\star = \frac{1}{2\gamma^2}(\sin(4x_1)+2)x_2$ on line 424 (matching Vamvoudakis & Lewis, CDC 2010, cited as `[Lewis2010Synchronous]`) correspond to $\mathbf{h}(x) = [0, \sin(4x_1) + 2]^\top$. With the printed $\sin(4x_1) + 4$, $V^\star(x) = \frac{1}{4}x_1^4 + \frac{1}{2}x_2^2$ cannot satisfy the classical HJIE for *any* nonnegative state cost $q \ge 0$ when $\gamma \neq 0$, because evaluating at $x = [0, \gamma^{-1}]^\top$ forces $q(x) = -2/\gamma^4 < 0$.

3. **Compiling Lean counterexample and amended theorem**:
   - Counterexample: `Papers.arxiv_2204_10987.not_isClassicalHJISol_example3_printed_adversary_any_nonneg_cost` in `Papers/arxiv_2204_10987/AnalyticalExamples.lean`.
   - Amended theorem: `Papers.arxiv_2204_10987.isClassicalHJISol_example3` and `Papers.arxiv_2204_10987.isKoopmanHJISol_example3` (`AnalyticalExamples.lean`) prove exact classical and Koopman HJIE satisfaction with `example3AdversaryField x = [0, sin(4 x₁) + 2]ᵀ` and `example3StateCost x = x₁⁴ + x₂⁴` for every $\gamma \neq 0$.

---

### 4. Example 3 Printed Policy Coefficients and Initial Controller Sign (`root.tex:424`)

1. **Exact source location**:
   `root.tex`, Section V.C, line 424:
   > "$u = \frac{(\frac{x_2(\cos(2x_1)+2)^2}{4}-\frac{x_2(\sin(4x_1)+2)^2}{4\gamma^2})}{(\cos(2x_1)+2)}$ is used as the initial controller. ... The optimal control is $u^\star=-(\cos(2x_1)+2)x_2$ and the optimal adversarial disturbance $\omega^\star=\frac{1}{\gamma^2}(\sin(4x_1)+2)x_2$."

2. **Mathematical explanation**:
   - Because $r = 1$, Eq. `(8)` (`u(x) = -\frac{1}{2}r^{-1}\mathbf{g}\cdot\nabla V^\star` and `w(x) = \frac{1}{2\gamma^2}\mathbf{h}\cdot\nabla V^\star`) gives $u^\star(x) = -\frac{1}{2}(\cos(2x_1)+2)x_2$ and $\omega^\star(x) = \frac{1}{2\gamma^2}(\sin(4x_1)+2)x_2$; the printed formulas omit the factor $\frac{1}{2}$ and therefore fail the pointwise Isaacs saddle-point optimality condition.
   - The initial feedback controller $u_0(x)$ is chosen to cancel the trigonometric terms $+\frac{x_2(\cos(2x_1)+2)^2}{4} - \frac{x_2(\sin(4x_1)+2)^2}{4\gamma^2}$ in the second component of $\mathbf{f}(x)$ (line 412) when substituted into $\mathbf{f}(x) + \mathbf{g}(x)u_0(x)$, which requires a leading minus sign.

3. **Compiling Lean counterexamples and amended theorems**:
   - Counterexamples: `Papers.arxiv_2204_10987.example3_printed_policies_not_saddlePoint` and `Papers.arxiv_2204_10987.example3_printed_init_control_not_cancelling` in `Papers/arxiv_2204_10987/AnalyticalExamples.lean`.
   - Amended theorems: `Papers.arxiv_2204_10987.optimalControlLaw_example3`, `Papers.arxiv_2204_10987.optimalAdversaryLaw_example3`, and `Papers.arxiv_2204_10987.closedLoopField_example3InitControl` (`AnalyticalExamples.lean`).

---

### Editorial Note (Non-Formalization note Proof Typography)

- `root.tex`, Section III, line 261: inside the proof of Theorem 1, the inline definition $\varphi(\mathbf{x}) := (q + r k^2 - \gamma^2 \ell)(\mathbf{x})$ omits the exponent $2$ on $\ell$ that appears in the performance index `\eqref{perf_cost}` (line 206) and in the policy-evaluation PDE `\eqref{ee}` (line 262: $-q - r k^2 + \gamma^2 \ell^2$). The formalization uses the quadratic term $-\gamma^2 \ell^2$ throughout (`feedbackStageCost`).

## Source & Attribution

- **Title**: *Koopman-based Policy Iteration for Robust Optimal Control*
- **Author(s)**: Alexander Krolicki, Sarang Sutavani, Umesh Vaidya
- **Copyright**: Copyright © 2022 Alexander Krolicki, Sarang Sutavani, Umesh Vaidya (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.10987 (`arXiv:2204.10987v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

For a control- and disturbance-affine nonlinear system
$$\dot{\mathbf{x}} = \mathbf{f}(\mathbf{x}) + \mathbf{g}(\mathbf{x})u(t) + \mathbf{h}(\mathbf{x})\omega(t)$$
with quadratic-in-inputs infinite-horizon performance index
$$J(\mathbf{x}, u, \omega) = \int_0^\infty \left(q(\mathbf{x}(t)) + r u^2(t) - \gamma^2 \omega^2(t)\right)\,dt,$$
Krolicki, Sutavani, and Vaidya reformulate the classical Hamilton–Jacobi–Isaacs equation (HJIE) in terms of the Koopman infinitesimal generators $\mathcal{K}_{\mathbf{f} + \mathbf{g}k + \mathbf{h}\ell}$, $\mathcal{K}_{\mathbf{g}}$, and $\mathcal{K}_{\mathbf{h}}$:
$$\mathcal{K}_{\mathbf{f} + \mathbf{g}k^\star + \mathbf{h}\ell^\star} V^\star = -q - r(k^\star)^2 + \gamma^2(\ell^\star)^2, \qquad k^\star = -\frac{1}{2}r^{-1}\mathcal{K}_{\mathbf{g}} V^\star, \qquad \ell^\star = \frac{1}{2\gamma^2}\mathcal{K}_{\mathbf{h}} V^\star.$$
This linearizes each policy-evaluation subproblem along the closed-loop Koopman generator and enables finite-dimensional Koopman Policy Iteration (KPI) using Extended Dynamic Mode Decomposition (EDMD) snapshot approximations.

All definitions and theorems are built directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`Dynamics.Semigroup.IsSemiflow`, `Dynamics.Semigroup.koopmanOp`, `Dynamics.Semigroup.HasKoopmanGenerator`, `IsSaddlePointOn`, `GameTheory.IsNashEquilibriumOn`, `GameTheory.maximinValue`, `GameTheory.minimaxValue`, `Matrix.IsMatrixLeastSquaresSol`, `Matrix.IsLeastSquaresSol`, `Matrix.pinv`, `gradient`, `HasGradientAt`, and `EuclideanSpace ℝ (Fin n)`).

## Module Architecture

- [`Papers/arxiv_2204_10987.lean`](Papers/arxiv_2204_10987/) — Top-level umbrella module exporting all five formalization modules.
- [`Papers/arxiv_2204_10987/KoopmanGenerator.lean`](Papers/arxiv_2204_10987/KoopmanGenerator.lean) — Autonomous semiflows (`IsAutonomousFlow`), directional-derivative Koopman generators (`koopmanGen`), infinitesimal generator limit and Kolmogorov/Koopman evolution equations (`\eqref{dyn_sys}`–`\eqref{gen}`), integral-resolvent identities, Barbalat vanishing criteria, and the scalar exponential-flow sharpness witness (`not_uniformContinuousOn_exp_flow`).
- [`Papers/arxiv_2204_10987/EDMD.lean`](Papers/arxiv_2204_10987/EDMD.lean) — Lifted snapshot matrices (`liftedMatrix`), empirical Gram and cross-covariance matrices (`edmdG`, `edmdA`), Moore–Penrose EDMD Koopman operator (`edmdMatrix`) and generator (`edmdGenerator`), Frobenius least-squares optimality, normal-equation exactness, Koopman-invariant subspace recovery, KPI stage-cost least-squares regression (`costRegressionTarget`, `kpiCostCoeff`), linear value-function approximation (`basisApprox`), policy updates (`kpiControlUpdate`, `kpiAdversaryUpdate`), and finite-dimensional linear generator steps (`IsKPILinearStep`).
- [`Papers/arxiv_2204_10987/KoopmanHJI.lean`](Papers/arxiv_2204_10987/KoopmanHJI.lean) — Control- and disturbance-affine dynamics (`controlAffineField`, `IsControlAffineTrajectory`, `closedLoopField`), smooth equilibrium assumption (`IsSmoothEquilibriumDynamics`), two-player zero-sum differential game cost (`gameStageCost`, `gamePerformanceIndex`), classical and Koopman HJIE (`IsClassicalHJISol`, `IsKoopmanHJISol`), policy-evaluation PDE (`IsKoopmanPolicyEvalSol`), Isaacs Hamiltonian completion of squares (`isaacsHamiltonian_eq_completion_of_squares`), equivalence between classical and Koopman HJIE (`isKoopmanHJISol_and_zero_iff_isClassicalHJISol`), and necessity of the Koopman HJIE for open-loop saddle points (`koopmanHJI_of_openLoop_saddlePoint`).
- [`Papers/arxiv_2204_10987/RobustControl.lean`](Papers/arxiv_2204_10987/RobustControl.lean) — Finite-horizon completion of squares, $H_\infty$ dissipation and $L^2$-gain disturbance attenuation bounds (`hInfty_dissipation_bound`, `hInfty_l2_gain_bound_zero`, `hInfty_l2_gain_bound_Ioi_zero`), infinite-horizon saddle-point verification (`gamePerformanceIndex_saddlePoint_of_isKoopmanHJISol`), feedback Nash equilibrium and minimax/maximin value equality (`isSaddlePointOn_and_isNashEquilibriumOn_feedback_of_isKoopmanHJISol`, `maximinValue_and_minimaxValue_feedback_of_isKoopmanHJISol`), classical and Koopman HJBE (`IsClassicalHJBSol`, `IsKoopmanHJBSol`), optimal control verification, the $\gamma \to +\infty$ limit (`tendsto_classicalHJIResidual_atTop`, `tendsto_optimalAdversaryLaw_atTop`), exact Galerkin recovery of the HJIE from KPI stationary points and EDMD snapshots (`isClassicalHJISol_basisApprox_of_isKPIStationaryPoint`, `isClassicalHJISol_basisApprox_of_edmd_kpi`), and closed-loop differential-game witnesses.
- [`Papers/arxiv_2204_10987/AnalyticalExamples.lean`](Papers/arxiv_2204_10987/AnalyticalExamples.lean) — Exact analytical verification of the three control benchmarks in Section V:
  1. Linear systems, Game Algebraic Riccati Equation (`gareResidual`, `IsGARESol`), quadratic HJIE/GARE equivalence (`isClassicalHJISol_quadObservable_iff_isGARESol`, `isKoopmanHJISol_quadObservable_iff_isGARESol`), F-16 longitudinal matrices, and 6-monomial quadratic basis representation (`quadBasis3D`, `quadBasis3DCoeff`).
  2. 2D nonlinear HJBE benchmark (`example2Value`, `optimalControlLaw_example2`, `isClassicalHJISol_example2_zero_disturbance`, `isKoopmanHJISol_example2_zero_disturbance`, `basisApprox_example2Basis_eq`).
  3. 2D nonlinear HJIE benchmark (`example3Value`, `optimalControlLaw_example3`, `optimalAdversaryLaw_example3`, `isClassicalHJISol_example3`, `isKoopmanHJISol_example3`, `basisApprox_example3Basis_eq`, `closedLoopField_example3InitControl`), along with compiling counterexamples for the printed formula discrepancies in Section V.
- `## Formalization Notes` — Documentation of source statement and formula discrepancies with compiling counterexamples and amended theorems.

## Source Correspondence Summary

| Source item (`root.tex`) | Primary Lean declaration(s) | Module |
|:--- |:--- |:--- |
| Dynamical system `\eqref{dyn_sys}` (`:155–160`) | `IsAutonomousFlow`, `koopmanOp_abs_le_of_bounded` | `KoopmanGenerator` |
| Koopman generator `\eqref{K_generator}` (`:162–165`) | `koopmanGen`, `IsAutonomousFlow.hasKoopmanGenerator`, `IsAutonomousFlow.tendsto_div_sub_koopmanOp` | `KoopmanGenerator` |
| Semigroup evolution `\eqref{gen}` (`:166–169`) | `IsAutonomousFlow.hasDerivWithinAt_koopmanOp`, `IsAutonomousFlow.koopmanGen_koopmanOp_eq`, `IsAutonomousFlow.hasDerivWithinAt_koopmanOp_eq_gen` | `KoopmanGenerator` |
| EDMD snapshots & formula `\eqref{data}`, `\eqref{edmd_formula}` (`:173–184`) | `liftedMatrix`, `edmdG`, `edmdA`, `edmdMatrix`, `edmdMatrix_isMatrixLeastSquaresSol`, `edmdMatrix_isMatrixLeastSquaresSol_lifted`, `edmdMatrix_exact_of_invariant_subspace` | `EDMD` |
| EDMD generator `\eqref{Gene_def}` (`:185–187`) | `edmdGenerator`, `edmdGenerator_exact_of_invariant_subspace` | `EDMD` |
| Control-affine dynamics `\eqref{System_dynamics}` & Assumption 1 (`:194–200`) | `controlAffineField`, `IsControlAffineTrajectory`, `closedLoopField`, `IsSmoothEquilibriumDynamics` | `KoopmanHJI` |
| Performance index `\eqref{perf_cost}` & optimal policies `(8)` (`:202–228`) | `gameStageCost`, `gamePerformanceIndex`, `optimalControlLaw`, `optimalAdversaryLaw` | `KoopmanHJI` |
| Classical HJIE `\eqref{HJI_orig}` & $H_\infty$ / Nash equivalence (`:216–229`) | `classicalHJIResidual`, `IsClassicalHJISol`, `hInfty_dissipation_bound`, `hInfty_l2_gain_bound_zero`, `hInfty_l2_gain_bound_Ioi_zero`, `gamePerformanceIndex_saddlePoint_of_isKoopmanHJISol`, `maximinValue_and_minimaxValue_feedback_of_isKoopmanHJISol` | `KoopmanHJI`, `RobustControl` |
| Assumption 2, Theorem 1, & policy evaluation `\eqref{ee}` (`:236–276`) | `IsKoopmanPolicyEvalSol`, `IsKoopmanHJISol`, `isKoopmanHJISol_and_zero_iff_isClassicalHJISol`, `isKoopmanPolicyEvalSol_feedbackValueIntegral`, `koopmanHJI_of_openLoop_saddlePoint` | `KoopmanHJI` |
| HJBE & $\gamma \to \infty$ limit (`:279`) | `classicalHJBResidual`, `IsClassicalHJBSol`, `IsKoopmanHJBSol`, `optimalControl_verification_of_isKoopmanHJBSol`, `tendsto_classicalHJIResidual_atTop`, `tendsto_optimalAdversaryLaw_atTop` | `RobustControl` |
| KPI cost regression `\eqref{ls_cost}`, `\eqref{ls_cost_sol}` (`:288–300`) | `costRegressionTarget`, `kpiCostCoeff`, `kpiCostCoeff_isLeastSquaresSol`, `kpiCostCoeff_min_norm`, `kpiCostCoeff_exact_of_in_span` | `EDMD` |
| KPI linear step `\eqref{aa1}` & policy updates (`:301–319`) | `basisApprox`, `kpiControlUpdate`, `kpiAdversaryUpdate`, `IsKPILinearStep`, `kpi_exact_galerkin_recovery`, `IsKPIStationaryPoint`, `isClassicalHJISol_basisApprox_of_isKPIStationaryPoint`, `isClassicalHJISol_basisApprox_of_edmd_kpi` | `EDMD`, `RobustControl` |
| Section V.A Example 1: F-16 linear system & GARE `\eqref{3D sys}`, `\eqref{hcare}` (`:324–373`) | `linearDrift`, `quadObservable`, `gareResidual`, `IsGARESol`, `isClassicalHJISol_quadObservable_iff_isGARESol`, `isKoopmanHJISol_quadObservable_iff_isGARESol`, `quadBasis3D`, `quadBasis3DCoeff`, `f16A`, `f16B`, `f16H` | `AnalyticalExamples` |
| Section V.B Example 2: 2D nonlinear HJBE (`:383–403`) | `example2Drift`, `example2ControlField`, `example2Value`, `optimalControlLaw_example2`, `isClassicalHJISol_example2_zero_disturbance`, `isKoopmanHJISol_example2_zero_disturbance`, `basisApprox_example2Basis_eq` | `AnalyticalExamples` |
| Section V.C Example 3: 2D nonlinear HJIE (`:404–426`) | `example3Drift`, `example3ControlField`, `example3AdversaryField`, `example3Value`, `optimalControlLaw_example3`, `optimalAdversaryLaw_example3`, `isClassicalHJISol_example3`, `isKoopmanHJISol_example3`, `basisApprox_example3Basis_eq`, `closedLoopField_example3InitControl` | `AnalyticalExamples` |

## Scope

- **Scope**: Formalizes all mathematical definitions, assumptions, equations, Theorem 1, $H_\infty$/Nash/HJBE connections, EDMD and Koopman Policy Iteration theory, and the analytical GARE/HJBE/HJIE solutions and basis representations of Section V Examples 1–3. Empirical MATLAB simulation trajectories and CPU runtimes reported in Section V are outside the formal mathematical scope.
- **Line count**: ~4,250 lines of Lean 4 across 6 `.lean` files.

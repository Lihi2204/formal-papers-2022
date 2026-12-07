# Learning the Dynamical Response of Nonlinear Non-Autonomous Dynamical Systems with Deep Operator Learning Neural Networks

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, algorithms, error estimates, and benchmark dynamical systems in Guang Lin, Christian Moya, and Zecheng Zhang, *Learning the Dynamical Response of Nonlinear Non-Autonomous Dynamical Systems with Deep Operator Learning Neural Networks* (`arXiv:2206.06536`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Guang Lin, Christian Moya, and Zecheng Zhang, *Learning the Dynamical Response of Nonlinear Non-Autonomous Dynamical Systems with Deep Operator Learning Neural Networks* (`arXiv:2206.06536`, `main.tex`).

### 1. Unconstrained Margin Constant $C_4$ in the RK-2 Error Bound (Section 3.1, Lemma 3.1)

- **Source location**: `main.tex`, Section 3.1, Lemma 3.1 (, eqs. , , , and , lines 506–551).
- **Note**: Lemma 3.1 assumes that $f$ is Lipschitz with constant $C_1 > 0$, $\Phi$ is Lipschitz in $x$ with constant $C_2$, and the trained network satisfies the tightened uniform approximation bound
  $$\|\varphi(y_n, u_m^n) - \mathcal{F}_{\theta^*}(y_n, u_m^n)\| < \bar{e}(u_m) - C_4 h^2$$
  for an arbitrary positive constant $C_4 > 0$ (with $\bar{e}(u_m) - C_4 h_n^2 > 0$), and concludes that
  $$\|\hat{x}(t_n) - \tilde{x}(t_n)\| \le \hat{C}\,\bar{e}(u_m), \qquad \hat{C} = \frac{C_1 h}{2}\frac{1 - C_3^n}{1 - C_3}, \quad C_3 = 1 + (1 + C_2)\frac{C_1 h}{2}.$$
  In eqs. – (lines 530–549), the proof cancels the local trapezoidal quadrature remainder $\mathcal{O}(h^3)$ against the negative margin $-\frac{C_1 h_n}{2} C_4 h^2$ without imposing $C^2$ regularity on the local flow integrand $s \mapsto f(\tilde{x}(s), u_m^n)$ or a lower bound relating $C_4$ to the second-derivative bound of that integrand. Because $C_4 > 0$ is otherwise unconstrained, one can take $C_4$ arbitrarily small so that the trapezoidal remainder $\frac{M_3}{12} h_n^3$ strictly dominates $\frac{C_1 h_n}{2} C_4 h^2$, even when the network has zero approximation error ($\mathcal{F}_{\theta^*} = \Phi$) or is realized by a concrete smooth two-layer neural network.
- **Counterexamples**: Formalized in `Papers/arxiv_2206_06536/RungeKuttaWitnesses.lean`:
  1. `Papers.arxiv_2206_06536.counterexample_rk_error_unconstrained_C4`: on the smooth globally $1$-Lipschitz linear control system $f(x, u) = -x + (u, 0)$ over $\mathbb{R}^2$ with uniform partition $0 = t_0 < t_1 = 1$ ($M = 1$, $h = 1$), initial state $x_0 = (1, 0)$, zero local reconstruction, $\bar{e}(u_m) = e / 1000$, $C_4 = 1 / 10000 > 0$ (so $\bar{e}(u_m) - C_4 h^2 > 0$), and exact network $\mathcal{F}_{\theta^*} = \Phi$, we have $\hat{C} = 1 / 2$ for every $C_2 \ge 0$, whereas
     $$\|\hat{x}(t_1) - \tilde{x}(t_1)\| = \frac{3 e^{-1} - 1}{2} > \frac{e}{2000} = \hat{C}\,\bar{e}(u_m).$$
  2. `Papers.arxiv_2206_06536.counterexample_rk_error_twoLayerNet`: exhibits a concrete smooth `Real.tanh` two-layer neural network `TwoLayerNet 2 1 K` whose prediction approximates $\Phi$ strictly within $\bar{e}(u_m) - C_4 h^2$ across the entire compact domain $\overline{B}(0, 2) \times \{u_0\}$ while still strictly violating $\hat{C}\,\bar{e}(u_m)$ for every $C_2 \ge 0$.
- **Formalization**: `Papers.arxiv_2206_06536.norm_rk2DeepONetRolloutFromField_sub_localRollout_le` (`Papers/arxiv_2206_06536/RungeKuttaError.lean`) proves the sharp amended estimate by requiring $C^2$ regularity of the local integrand on $[0, h_k]$ with second-derivative norm bounded by $M_3$ and the compatibility condition $M_3 \le 6 C_1 C_4$, under which $\frac{M_3}{12} h_k^3 \le \frac{C_1 h_k}{2} C_4 h^2$. In addition, `Papers.arxiv_2206_06536.norm_rk2DeepONetRolloutFromField_sub_localRollout_unconditional_le` proves an unconditional bound with explicit $\frac{M_3}{12} h^3$ quadrature remainder and no lower bound on $\bar{e}(u_m)$, and `witness_rk_error_pendulum` and `witness_rk_theorem32_pendulum` (`Papers/arxiv_2206_06536/RungeKuttaWitnesses.lean`) verify multi-step intended-domain non-vacuity on the nonlinear pendulum swing-up control system with a concrete `Real.tanh` two-layer network.

## Source & Attribution

- **Title**: *Learning the Dynamical Response of Nonlinear Non-Autonomous Dynamical Systems with Deep Operator Learning Neural Networks* (arXiv metadata title: *On Learning the Dynamical Response of Nonlinear Control Systems with Deep Operator Networks*)
- **Author(s)**: Guang Lin, Christian Moya, Zecheng Zhang
- **Copyright**: Copyright © 2022 Guang Lin, Christian Moya, Zecheng Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.06536 (`arXiv:2206.06536v2`); arXiv math.DS (2022), submitted 2022-06-13
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2206_06536` and are exported by `Papers/arxiv_2206_06536.lean`:

- **`Papers/arxiv_2206_06536/Basic.lean`**:
  - Irregular finite time partitions (`TimePartition`, `stepSize`, `maxStep`, `uniformPartition`, `sum_stepSize`).
  - Globally Lipschitz non-autonomous control vector fields (`IsLipschitzControlField`) and exact/local ODE solution operators (`exactSolutionOp`, `localFlow`, `localSolutionOp`), including integral characterizations, endpoint time derivatives, and the functional-form representation (`lemma_functional_form`, `exists_functional_form_of_integral`).
  - DeepONet (`DeepONet`, `FeedforwardDeepONet`) and two-layer neural network (`TwoLayerNet`) architectures, empirical mean-squared training loss (`deeponetTrainingLoss`), recursive DeepONet rollout (`deeponetRollout`, Algorithm 1), and data-driven RK-2 rollouts (`rk2DeepONetRollout`, `rk2AutoDiffRollout`, `rk2DeepONetRolloutFromField`, Algorithm 2).
  - Discrete linear Grönwall recurrence inequalities (`geomCoeff`, `linear_recurrence_le`, `linear_recurrence_le_div`) and concrete non-vacuity witnesses (`dampedControlField`, `sampleFeedforwardDeepONet`, `sampleTwoLayerNet`).
- **`Papers/arxiv_2206_06536/Benchmarks.lean`**:
  - Smoothness (`ContDiff ℝ ⊤`), explicit local or global Lipschitz bounds, equilibria, and energy dissipation for the four explicit benchmark ODE systems of Section 4:
    1. Autonomous Lorenz 63 system (`lorenzField`, `lorenzClassicField`, `norm_lorenzField_sub_le_on_ball`, `not_globally_lipschitz_lorenzField`).
    2. Lotka–Volterra predator–prey control system (`predatorPreyField`, `predatorPreyInput`, `norm_predatorPreyField_sub_le_on_paper_domain`).
    3. Pendulum swing-up control system (`pendulumField`, `pendulumDampedField`, `pendulumEnergy`, `hasDerivAt_pendulumEnergy_damped`, `pendulumEnergy_antitone_damped`).
    4. Cart-pole control system (`cartPoleField`, `cartPoleDenom_gt`, `contDiff_cartPoleField`).
  - Componentwise discrete relative $\ell^2$ trajectory error (`trajectoryCoordRelL2Error`) and uniform pointwise error bounds (`trajectoryCoordRelL2Error_le_of_uniform_bound`, `trajectoryCoordRelL2Error_le_sup_pointwise_error`).
- **`Papers/arxiv_2206_06536/DeepONetError.lean`**:
  - Single-step and cumulative Grönwall input-discretization bounds (`norm_exactSolutionOp_sub_approxRollout_step_le`, `norm_exactSolutionOp_sub_approxRollout_le`) and sensor-refinement convergence (`tendsto_maxLocalInputError_zero`).
  - Vector-valued universal approximation theorems on compact state-input sets (`exists_twoLayerNet_norm_sub_lt`, `exists_twoLayerNet_tanh_norm_sub_lt`, `exists_twoLayerNet_relu_norm_sub_lt`, `exists_twoLayerNet_localSolutionOp_lt`).
  - Cumulative network rollout bounds (`norm_deeponetRollout_sub_approxRollout_le`, `norm_deeponetRollout_sub_approxRollout_of_lipschitzControl`), total DeepONet error bounds (`norm_exactSolutionOp_sub_deeponetRollout_le`, `norm_exactSolutionOp_sub_deeponetRollout_ode_le`, `exists_twoLayerNet_uniformRollout_error_le`), strict comparison against $t e^{c t}$ growth (`tildeC_mul_localInputErrorTerm_lt_horizon_mul_exp`), and joint non-vacuity on the nonlinear pendulum swing-up system (`pendulum_deeponet_nonvacuity`).
- **`Papers/arxiv_2206_06536/RungeKuttaError.lean`**:
  - Banach-space single-panel trapezoidal quadrature remainder (`norm_integral_sub_trapezoidal_le_of_hasDerivWithinAt`, `norm_integral_sub_trapezoidal_le`, `norm_localSolutionOp_sub_trapezoidal_le`) and $C^2$ smoothness bootstrap (`contDiffOn_trapezoidalIntegrand_localFlow`, `contDiffOn_trapezoidalIntegrand_pendulum`).
  - RK-2 amplification factor `C_3`, step-size threshold equivalence, and direct comparison against `checkC` (`rkGrowthFactor`, `hatC`, `rkGrowthFactor_lt_iff`, `hatC_lt_geomCoeff`, `hatC_lt_checkC`, `exp_lt_rkGrowthFactor_exp`).
  - Automatic-differentiation equivalence and end-to-end error bound for Algorithm 2 (`rk2AutoDiffRollout_eq_rk2DeepONetRolloutFromField`, `norm_exactSolutionOp_sub_rk2AutoDiffRollout_le`).
  - Unconditional RK-2 rollout bound (`norm_rk2DeepONetRolloutFromField_sub_localRollout_unconditional_le`), repaired conditional RK-2 rollout bound (`norm_rk2DeepONetRolloutFromField_sub_localRollout_le`), and total RK-2 error bound (`norm_exactSolutionOp_sub_rk2DeepONetRolloutFromField_le`).
- **`Papers/arxiv_2206_06536/RungeKuttaWitnesses.lean`**:
  - Analytical and concrete `Real.tanh` two-layer neural network counterexamples without curvature compatibility (`counterexample_rk_error_unconstrained_C4`, `counterexample_rk_error_twoLayerNet`).
  - Multi-step intended-domain non-vacuity witnesses on the nonlinear pendulum swing-up control system with oscillatory torque `pendulumOscInput`, piecewise-constant sensor reconstruction `constSensorRecon`, and concrete `Real.tanh` two-layer networks (`witness_rk_error_pendulum`, `witness_rk_theorem32_pendulum`).

## Scope & Verification Notes

- All mathematical definitions, lemmas, theorems, and benchmark ODE systems stated in `main.tex` are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Empirical JAX/Adam training runs, numerical simulation tables, and the external black-box Power System Toolbox simulator experiment in Section 4.5 (which provides no explicit ODE equations in the source) lie outside the mathematical theorem scope; the componentwise relative $\ell^2$ metric used to report trajectory errors is formalized in `Benchmarks.lean`.
- One statement discrepancy in Section 3.1 of the source is documented with compiling counterexamples and adjusted formulations in `## Formalization Notes`.

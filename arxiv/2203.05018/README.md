# Formalization of *Application of neural-network hybrid models in estimating the infection functions of nonlinear epidemic models* (`arXiv:2203.05018v1`)

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source (`main.tex`, `arXiv:2203.05018v1`) during formalization, together with the amended formulations used in the Lean 4 modules and compiling counterexamples in `Papers/arxiv-2203.05018/Errata.lean`.

### 1. Missing Square Root in the Trajectory $L^2$ Norm (`arXiv:2203.05018v1`, Section 3, line 107)

- **Source location**: `main.tex` (`arXiv:2203.05018v1`), Section 3, line 107, and Proof of Theorem 1, lines 133–136.
- **Note**: Line 107 defines the trajectory norm without a square root as
  $$\|(x_1(t), x_2(t), \dots, x_m(t))\| = \sum_{i=1}^m \int_0^T x_i(t)^2 \, dt.$$
  In lines 133–136 of the proof of Theorem 1, the reverse triangle inequality $\|u - D\| - \|v - D\| \le \|u - v\|$ (and $\|u - D\| \le \|D\| + \|u\|$) is applied to this functional. Without the square root, the functional is homogeneous of degree $2$ rather than $1$ and violates both the triangle inequality and the reverse triangle inequality.
- **Counterexample**: Formalized in `erratum1_l2SqIntegral_not_triangle` (`Papers/arxiv-2203.05018/Errata.lean`). For constant functions $u(t) = 2$, $v(t) = 0$, and $D(t) = 3$ on $[0, 1]$, the un-rooted squared integral gives $\int_0^1 |u - v|^2 = 4$, whereas $\left|\int_0^1 |u - D|^2 - \int_0^1 |v - D|^2\right| = |1 - 9| = 8 > 4$.
- **Formalized statement**: Defining `l2Norm T u = Real.sqrt (∫ t in 0..T, ‖u t‖ ^ 2)` (`Papers/arxiv-2203.05018/NeuralNet.lean`) restores homogeneity and Minkowski's triangle and reverse triangle inequalities (`l2Norm_add_le`, `l2Norm_sub_le`, `abs_l2Norm_sub_l2Norm_le`), under which the proof of Theorem 1 (`vanishing_gradient_oscillation`) holds.

### 2. Local Oscillation Bound vs. Pointwise Gradient Bound (`arXiv:2203.05018v1`, Section 3, Theorem 1, lines 124 and 140)

- **Source location**: `main.tex` (`arXiv:2203.05018v1`), Section 3, Theorem 1, line 124, and Proof of Theorem 1, line 140.
- **Note**: Line 140 deduces $\nabla_\theta L_\theta < \varepsilon$ directly from the uniform local oscillation bound $\forall \hat{\theta} \in B(\theta, a),\, |L_\theta - L_{\hat{\theta}}| < \varepsilon$. Bounding the oscillation of a differentiable function on a ball $B(\theta, a)$ by $\varepsilon$ gives no pointwise bound on its derivative at $\theta$ (e.g., a smooth function oscillating by $< \varepsilon$ on $B(\theta, a)$ can have arbitrarily large derivative at $\theta$, and without differentiability assumptions on $L_\theta$ and $R_0$, $\nabla_\theta L_\theta$ need not exist).
- **Counterexample**: Formalized in `erratum2_small_oscillation_large_deriv` (`Papers/arxiv-2203.05018/Errata.lean`). For any $\varepsilon > 0$ and radius $0 < a < 2$, the smooth function $L(\theta) = \frac{\varepsilon}{3} \sin(6\theta / a)$ satisfies $|L(\theta) - L(0)| < \varepsilon$ for all $\theta \in (-a, a)$, yet $|L'(0)| = 2\varepsilon / a > \varepsilon$.
- **Formalized statement**: `MainTheorems.lean` formalizes the exact local oscillation conclusion proven by the argument (`vanishing_gradient_oscillation`), the exact vanishing of the Fréchet derivative at $x_0 = x_{\mathrm{DFE}}$ (`fderiv_standardLoss_at_dfe`), and a quantitative Fréchet derivative bound `‖fderiv ℝ (fun θ ↦ standardLoss ...) θ₀‖ < ε` near $x_{\mathrm{DFE}}$ (`vanishing_gradient_norm_near_dfe`) under an added `hgrad_cont` (`ContinuousAt` of `(x₀, θ) ↦ fderiv ℝ (fun θ' ↦ standardLoss ... θ') θ` at `(dfe SStar, θ₀)`) hypothesis.

### 3. Non-Vanishing Infected Trajectory Hypothesis in Inverse Identifiability (`arXiv:2203.05018v1`, Section 3, Theorem 2, line 161)

- **Source location**: `main.tex` (`arXiv:2203.05018v1`), Section 3, Theorem 2, line 161, and lines 208–209.
- **Note**: Theorem 2 states that if Conditions (C1)–(C6) hold and $R_0^f(f^*) > 1$, then for every $\varepsilon > 0$, $\|f_\theta - f^*\| < \varepsilon$ if and only if there exists $\theta$ with $L_\theta < \varepsilon$, without explicitly restricting the initial condition $x_0$ away from the disease-free equilibrium $x_{\mathrm{DFE}} = (S^*, 0)$ (nor restricting $\theta$ to a compact parameter domain in the converse). When $x_0 = x_{\mathrm{DFE}}$, Condition (C5) gives $g_I((S^*, 0), y) = 0$ for every $y \in \mathbb{R}$, so $x_I(x_{\mathrm{DFE}}, f, t) \equiv 0$ independently of $f$; consequently, $L_\theta = 0$ for every $\theta$ with $R_0(f_\theta) \ge 1$ regardless of $\|f_\theta - f^*\|$.
- **Counterexample**: Formalized in `erratum3_dfe_loss_zero_despite_distinct_control` (`Papers/arxiv-2203.05018/Errata.lean`) on the nonlinear hybrid epidemic system `saturatedWitnessSys` satisfying Conditions (C1)–(C6): starting from $x_0 = x_{\mathrm{DFE}}$, the distinct constant functions $f_1 \equiv 0$ and $f_2 \equiv 1$ have identical infected trajectories ($x_I \equiv 0$) and $L = 0$ (with $\alpha = 0$), even though $|f_1(t) - f_2(t)| = 1$ for all $t \in [0, 1]$.
- **Formalized statement**: `MainTheorems.lean` separates the forward approximation bound (`targetLoss_lt_of_uniform_close`, which holds for every initial state $x_0$ under the explicit uniform-neighborhood threshold hypothesis `hR₀_above` that $1 \le R_0(f)$ on an $\eta_1$-ball around $f^*$ on $[0, T]$) from the Condition (C3) identifiability theorem (`control_eq_of_infected_traj_eq`) and the quantitative converse (`uniform_close_of_targetLoss_lt`, stated on compact parameter sets `ΘSet`). Both `control_eq_of_infected_traj_eq` and `uniform_close_of_targetLoss_lt` explicitly assume `InfectedDecoupled sys` (reflecting Section 2, line 70 of `main.tex`, where $g_I$ maps $(x_I, y)$ to $\mathbb{R}^{m_2}$, though omitted from (C1)–(C6) and not satisfied by the coupled Section 5 SIS/SIR models) and density of $\{t \in (0, T) \mid x_I(t) \neq 0\}$ in $[0, T]$ rather than everywhere non-vanishing on $(0, T)$.

## Source & Attribution

- **Title**: *Application of neural-network hybrid models in estimating the infection functions of nonlinear epidemic models*
- **Author(s)**: Chentong Li, Changsheng Zhou, Junmin Liu, Yao Rong
- **Copyright**: Copyright © 2022 Chentong Li, Changsheng Zhou, Junmin Liu, Yao Rong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.05018 (`arXiv:2203.05018v1`); arXiv math.DS (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization translates the mathematical framework, theorems, numerical discretization schemes, and epidemic ODE models of Chentong Li, Changsheng Zhou, Junmin Liu, and Yao Rong (`arXiv:2203.05018v1`, `main.tex`) into Lean 4 (`Papers.arxiv_2203_05018`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### Formalized Content

- **Section 2 (`Model.lean`)**: The compartmental hybrid epidemic ODE system $x' = g(x, f)$ on $\mathbb{R}^{m_1} \times \mathbb{R}^{m_2}$ (`HybridEpidemicSystem`), the six structural conditions (C1)–(C6) (`HybridEpidemicConditions`), global existence and uniqueness on $[0, T]$ (`existsUnique_hybridSol`, `hybridSol`), Grönwall trajectory perturbation bounds (`norm_hybridSol_sub_le`), and invariance of the disease-free equilibrium $x_{\mathrm{DFE}} = (S^*, 0)$ (`hybridSol_eq_dfe`, `infected_hybridSol_dfe`).
- **Section 3 (`NeuralNet.lean`, `MainTheorems.lean`)**:
  - Parametric feedforward neural networks realized on `NeuralNetwork.ANN` (`NetParam`), input continuity, joint parameter–input continuity, and uniform continuity on bounded parameter–input sets (`continuous_eval_input`, `continuous_eval_joint`, `uniformContinuousOn_eval_bounded`, corresponding to Lemma 1 `\label{lemma:fc}`).
  - Trajectory $L^2([0, T])$ norm `l2Norm` (repairing the un-rooted squared integral; see `## Formalization Notes`), Minkowski triangle and reverse triangle inequalities (`l2Norm_add_le`, `l2Norm_sub_le`, `abs_l2Norm_sub_l2Norm_le`), standard $L^2$ loss (`standardLoss`), bifurcation-regularized loss (`bifurcationLoss`, Eq. `\eqref{eq:m}`), and ground-truth comparison loss (`targetLoss`, Eq. `\eqref{eq:min}`).
  - **Theorem 1 (`\label{th:gradient}`, Vanishing gradient / local flatness)**: Uniform local oscillation bound near $x_{\mathrm{DFE}}$ when $R_0(f_\theta) < 1$ (`vanishing_gradient_oscillation`), exact vanishing of the Fréchet derivative at $x_0 = x_{\mathrm{DFE}}$ (`fderiv_standardLoss_at_dfe`), quantitative Fréchet derivative bound near $x_{\mathrm{DFE}}$ (`vanishing_gradient_norm_near_dfe`), and lower bound showing that the bifurcation penalty overcomes vanishing loss when $R_0(f_\theta) < 1$ (`bifurcationLoss_overcomes_vanishing`).
  - **Theorem 2 (`\label{th:existence}`, Existence and identifiability)**: Forward direction (`targetLoss_lt_of_uniform_close`) showing that uniform approximation $\|f_\theta - f^*\|_\infty < \varepsilon'$ yields $L_\theta < \varepsilon$ whenever $R_0(f^*) > 1$; Condition (C3) trajectory identifiability (`control_eq_of_infected_traj_eq`) showing that identical infected trajectories on $[0, T]$ with non-vanishing $x_I(t)$ imply $f_1(t) = f_2(t)$ on $[0, T]$; and the quantitative converse (`uniform_close_of_targetLoss_lt`) on compact parameter sets.
- **Sections 4–6 (`EpidemicModels.lean`)**:
  - Explicit Euler (`eulerStep`, `eulerTrajectory`) and fourth-order Runge–Kutta (`rk4HybridStep`, `rk4HybridTrajectory`) discretization schemes, together with the discrete MSE + bifurcation loss (`discreteBifurcationLoss`, Eq. `\eqref{eq:descrete}`).
  - Demographic SIS model (`SISParams`, `sisVectorField`, Eq. `\eqref{eq:SIS}`), unique disease-free equilibrium $S^* = \lambda / d$ (`sis_dfe_equilibrium`), Condition (C3) injectivity (`sis_infected_injective`), discrete and mean reproduction numbers (`sisDiscreteR0`, `sisMeanR0`), and periodic incidence functions $\beta_1(t)$ (`betaSimple`) and $\beta_2(t)$ (`betaComplex`).
  - Susceptible- and infected-dependent SIR models (`sirSVectorField`, Eq. `\eqref{eq:SIRS}`; `sirIVectorField`, Eq. `\eqref{eq:SIRI}`), mass conservation (`sirS_mass_conservation`, `sirI_mass_conservation`), Condition (C3) injectivity (`sirS_infected_injective`), Holling-type saturated incidence $\beta(u) = 0.2 u / (u + 20)$ (`hollingIncidence`), and basic reproduction numbers (`sirSR0`, `sirIR0`).
  - Normalized SIR model (`normSirVectorField`, Eq. `\eqref{eq:6.2}`), rescaling equivalence from $(\hat{S}, I) = (M s, M i)$ with $\beta_M = M \beta$ (`normSir_rescaling_equiv`), and dissipation of normalized mass $s + i$ (`normSir_sum_deriv_nonpos`).
  - Intended-domain non-vacuity witness (`saturatedWitnessSys`, `saturatedWitnessConditions`, `exists_nonvacuous_hybrid_system`) proving that Conditions (C1)–(C6) and `InfectedDecoupled` are jointly satisfiable on a nonlinear hybrid epidemic ODE system.
- **Source Discrepancies (`Errata.lean`, `## Formalization Notes`)**: Compiling counterexamples illustrating three discrepancies in the source text (`erratum1_l2SqIntegral_not_triangle`, `erratum2_small_oscillation_large_deriv`, `erratum3_dfe_loss_zero_despite_distinct_control`).

### Scope Boundaries

Sections 5 and 6 of `arXiv:2203.05018v1` also report empirical PyTorch training runs on synthetic ODE trajectories and historical U.S. COVID-19 case series (Figures 1–6). Those empirical training runs contain no additional mathematical theorems or proofs; all mathematical models, incidence functions, reproduction numbers, discretization schemes, and scaling identities underlying Sections 4–6 are formalized in `EpidemicModels.lean`.

## Module Inventory & Source Correspondence

| Source Reference (`arXiv:2203.05018v1`, `main.tex`) | Lean Module | Key Declarations |
|---|---|---|
| Section 2, Eq. (1), lines 66–70 | `Papers/arxiv-2203.05018/Model.lean` | `HybridState`, `HybridEpidemicSystem`, `HybridEpidemicSystem.g`, `IsHybridSol` |
| Section 2, Conditions (C1)–(C6), lines 73–102 | `Papers/arxiv-2203.05018/Model.lean` | `LipschitzInState`, `LipschitzInControl`, `InfectedInjectiveInControl`, `UniquePositiveSusceptibleEq`, `DiseaseFreeInvariance`, `ForwardBifurcation`, `HybridEpidemicConditions` |
| Section 2, ODE well-posedness & stability, lines 79–88 | `Papers/arxiv-2203.05018/Model.lean` | `existsUnique_hybridSol`, `hybridSol`, `norm_hybridSol_sub_le`, `hybridSol_eq_dfe`, `infected_hybridSol_dfe` |
| Section 3, Neural network & Lemma 1, lines 107–113 | `Papers/arxiv-2203.05018/NeuralNet.lean` | `LayerParam`, `NetParam`, `NetParam.toANN`, `NetParam.eval`, `continuous_eval_input`, `continuous_eval_joint`, `uniformContinuousOn_eval_bounded` |
| Section 3, Trajectory norm & losses (Eqs. (2), (3)), lines 107, 148, 155 | `Papers/arxiv-2203.05018/NeuralNet.lean` | `l2SqIntegral`, `l2Norm`, `l2Norm_add_le`, `abs_l2Norm_sub_l2Norm_le`, `standardLoss`, `bifurcationPenalty`, `bifurcationLoss`, `targetLoss` |
| Section 3, Theorem 1, lines 121–141 | `Papers/arxiv-2203.05018/MainTheorems.lean` | `vanishing_gradient_oscillation`, `fderiv_standardLoss_at_dfe`, `vanishing_gradient_norm_near_dfe`, `bifurcationLoss_overcomes_vanishing` |
| Section 3, Theorem 2, lines 160–211 | `Papers/arxiv-2203.05018/MainTheorems.lean` | `targetLoss_lt_of_uniform_close`, `control_eq_of_infected_traj_eq`, `l2Norm_pos_of_ne_zero`, `uniform_close_of_targetLoss_lt` |
| Section 4, Euler, RK4 & discrete loss (Eq. (4)), lines 222–230 | `Papers/arxiv-2203.05018/EpidemicModels.lean` | `eulerStep`, `eulerTrajectory`, `rk4HybridStep`, `rk4HybridTrajectory`, `discreteBifurcationLoss` |
| Section 5, SIS model (Eq. (5)) & periodic functions, lines 269–280 | `Papers/arxiv-2203.05018/EpidemicModels.lean` | `SISParams`, `sisVectorField`, `sisDfeSusceptible`, `sis_dfe_equilibrium`, `sis_infected_injective`, `sisDiscreteR0`, `sisMeanR0`, `betaSimple`, `betaComplex` |
| Section 5, SIR models (Eqs. (6), (7)) & Holling incidence, lines 311–331 | `Papers/arxiv-2203.05018/EpidemicModels.lean` | `sirSVectorField`, `sirS_mass_conservation`, `sirS_infected_injective`, `sirSR0`, `sirIVectorField`, `sirI_mass_conservation`, `sirIR0`, `hollingIncidence` |
| Section 6, Normalized SIR model (Eq. (8)), lines 351–367 | `Papers/arxiv-2203.05018/EpidemicModels.lean` | `normSirVectorField`, `normSir_rescaling_equiv`, `normSir_sum_deriv_nonpos` |
| Joint non-vacuity witnesses & discrepancy counterexamples | `Papers/arxiv-2203.05018/EpidemicModels.lean`, `Papers/arxiv-2203.05018/Errata.lean` | `saturatedWitnessSys`, `saturatedWitnessConditions`, `exists_nonvacuous_hybrid_system`, `bifurcatingWitnessSys`, `bifurcatingWitnessConditions`, `erratum1_l2SqIntegral_not_triangle`, `erratum2_small_oscillation_large_deriv`, `erratum3_dfe_loss_zero_despite_distinct_control` |

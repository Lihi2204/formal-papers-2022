# Model Predictive Control via On-Policy Imitation Learning (`arXiv:2210.09206v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Kwangjun Ahn, Zakaria Mhammedi, Horia Mania, Zhang-Wei Hong, Ali Jadbabaie
- **Root module**: `Papers/arxiv_2210_09206.lean` (`namespace Papers.arxiv_2210_09206`)

## Formalization Notes

1. **Unnormalized Covering Class and Sample-Size Notation in Lemma  (`main.tex:586–602`, `arXiv:2210.09206v1`)**
   - **Source statement**: In Appendix A (`Lemma `, `main.tex:586–593`), for $\delta \in (0, 1)$, $n \ge 16$, $\mathcal{M}(n) \coloneqq 10 \mathcal{N}_\infty(1/n, \Pi, 2n)$, and $\mathfrak{B}_u \coloneqq \sup_{u \in \mathcal{U}} \|u\|$, letting $\hat{\pi}$ be the time-varying policy `\ref{forward}` and supposing Assumption `\ref{ass:policy}` holds, the lemma states that with probability at least $1 - T\delta$, for all $t \in [0, T - 1]$,
     $$\mathbb{E}\left[\|\pi_\star(\hat{x}_t) - \hat{\pi}_t(\hat{x}_t)\|\right] \le \frac{30 \mathfrak{B}_u \ln(\mathcal{M}(n)/\delta)}{n - 1}.$$
   - **Discrepancies**:
     1. In the definition of the growth function (`main.tex:579–584`), $\mathcal{N}_\infty(\varepsilon, \mathcal{F}, m)$ is defined for real-valued classes $\mathcal{F} \subseteq \{f : X \to \mathbb{R}\}$ rather than vector-valued policy classes $\Pi \subseteq \{X \to \mathcal{U}\}$ (so $\mathcal{N}_\infty(1/n, \Pi, 2n)$ is ill-typed when $d_u > 1$). Even when $d_u = 1$ ($\mathcal{U} \subseteq \mathbb{R}$), applying $\mathcal{N}_\infty(1/n, \Pi, 2n)$ directly to the unnormalized policy class $\Pi$ instead of the $[0, 1]$-normalized loss class $\mathcal{L} := \{x \mapsto \|\pi_\star(x) - \pi(x)\| / (2\mathfrak{B}_u) : \pi \in \Pi\}$ makes the inequality false whenever $0 < \mathfrak{B}_u \le \frac{1}{2n}$: every $\pi, \pi_\star \in \Pi$ then satisfy $|\pi(x) - \pi_\star(x)| \le 2\mathfrak{B}_u \le 1/n$, collapsing $\mathcal{N}_\infty(1/n, \Pi, 2n)$ to $1$ and $\mathcal{M}(n)$ to $10$ regardless of the complexity of $\Pi$, whereas the empirical Bernstein / symmetrization argument of Maurer and Pontil (`main.tex:596–602`) requires a $[0, 1]$-valued loss class (`0 < \mathfrak{B}_u`).
     2. The hypothesis cites finite-class `Assumption \ref{ass:policy}` (`main.tex:120`), though Appendix A intentionally drops finiteness of $\Pi$ (keeping $\pi_\star \in \Pi$ and $\pi(x) \in \mathcal{U}$), and cites `\ref{forward}` (growing stage sample sizes $n_t \ge n$ and event probability $1 - \delta$), whereas the proof (`main.tex:596–602`) applies constant per-stage sample size $n$ (`forwardConstTrainMeasure`) and a union bound with probability $1 - T\delta$.
   - **Lean counterexample & amended statement** (`Papers/arxiv_2210_09206/ForwardTraining/NonFiniteClass.lean`):
     - `thm_emp_bern_nonfinite_unnormalized_counterexample` constructs a concrete 1D instance ($X = U = \mathbb{R}$, $\mathcal{U} = [-1/200, 1/200]$, $\mathfrak{B}_u = \sup_{u \in \mathcal{U}} |u| = 1/200 > 0$, $n = 100 \ge 16$, $T = 1$, $\delta = 1/2$, $D$ uniform on $\{0, \dots, 999\}$, $\Pi = \{X \to \mathcal{U}\}$, $\pi_\star \equiv 1/200$, and measurable constant-sample ERM $\hat{\pi}_\omega(0, x) = 1/200$ on $\{\omega_{0,i}\}$ and $-1/200$ elsewhere) where the unnormalized covering number satisfies $\mathcal{N}_\infty(1/100, \Pi, 200) = 1$ ($\mathcal{M} = 10$), yet every sample $\omega$ has expected error $\ge 9/1000 = 0.009 > 1/220 > \ln(20)/660 = 30 \mathfrak{B}_u \ln(\mathcal{M}/\delta)/(n - 1)$, so any event satisfying the unnormalized bound has probability $0 < 1 - T\delta = 1/2$.
     - `forward_nonfinite_generalization_bound` proves the amended bound using `ProbabilityTheory.uniformLinfCoveringNumber` (`(n : ℝ≥0)⁻¹`) on the normalized $[0, 1]$ loss class $\mathcal{L} = \{x \mapsto \|\pi_\star(x) - \pi(x)\| / (2\mathfrak{B}_u) : \pi \in \Pi\}$ (`0 < Bu`, `IsConstForwardERM`).

2. **Constants in Lemma  (`main.tex:803–813`, `arXiv:2210.09206v1`)**
   - **Source statement**: In Appendix C.4 (`Lemma `, `main.tex:803–813`),
     for the single-step nominal state-action value function
     $$\bar{Q}_t(x, u) := x^\top Q x + u^\top R u + \bar{J}_{T - 1 - t}(A x + B u)$$
     with $\|x\| \le B_x$, $\|u\|, \|v\| \le B_u$, and $L_{\bar{J}}$-Lipschitz $\bar{J}_{T - 1 - t}$,
     the lemma asserts
     $$|\bar{Q}_t(x, u) - \bar{Q}_t(x, v)| \le (\|R\| B_u + L_{\bar{J}} B_x \|B\|) \|u - v\|.$$
   - **Note**: In the derivation on `main.tex:809–813`:
     1. Expanding the quadratic control difference $u^\top R u - v^\top R v = (u - v)^\top R u + v^\top R (u - v)$ with $\|u\|, \|v\| \le B_u$ yields the upper bound $2 B_u \|R\| \|u - v\|$ rather than $\|R\| B_u \|u - v\|$.
     2. Comparing $\bar{J}_{T - 1 - t}(A x + B u)$ and $\bar{J}_{T - 1 - t}(A x + B v)$ via the $L_{\bar{J}}$-Lipschitz property of $\bar{J}_{T - 1 - t}$ gives $L_{\bar{J}} \|B (u - v)\| \le L_{\bar{J}} \|B\| \|u - v\|$, without multiplying by the state radius $B_x$ (which can be strictly less than $1$).
     3. In the proof of Theorem  (`main.tex:820–832`), the disturbed closed-loop trajectory $\tilde{x}_t$ lies in $(\bar{\mathcal{X}}_0 \oplus \Delta) \cap \mathcal{X}$, whereas $\bar{J}_{T - t}$ and $\bar{\pi}$ are defined on $\bar{\mathcal{X}}_0$; telescoping the reference value function along the Euclidean projection of $\tilde{x}_t$ onto $\bar{\mathcal{X}}_0$ (which shifts states by at most $\kappa \varepsilon$) keeps every evaluation inside $\bar{\mathcal{X}}_0$.
     Because $(2 B_u \|R\| + L_{\bar{J}} \|B\|)$ and the resulting state-projection terms remain horizon-independent system constants, the main suboptimality bound in Theorem  (`main.tex:421–430`) holds unchanged.
   - **Lean counterexample & amended statement** (`Papers/arxiv_2210_09206/ForwardSwitch/Performance.lean`):
     - `lem_lipschitzness_counterexample` exhibits a concrete open-loop unstable 2-dimensional polyhedral DARE system satisfying every standing and local assumption of Section 4 and Appendix C.4 ($A = \frac{11}{10} I_2$, $B = R = I_2$, $Q = \frac{1}{100} I_2 \succ 0$, stabilizing DARE solution $P^{\mathrm{lqr}} = \frac{11 + \sqrt{221}}{100} I_2$, compact convex polyhedra $\bar{\mathcal{X}} = \bar{\mathcal{O}}_\infty = \bar{\mathcal{X}}_0 = [-1, 1]^2$ and $\bar{\mathcal{U}} = [-1, 1]^2$ containing $0$ in their interiors, sharp Euclidean radii $B_x = B_u = \sqrt{2}$, $N = 2$, $T = 2$, $t = 1$ satisfying $1 \le t \le T$, and $L_{\bar{J}} = \frac{4}{5} > 0$ uniformly bounding both `LipschitzOnWith` and $|\bar{J}_s(z_1) - \bar{J}_s(z_2)| \le L_{\bar{J}} \max(\|z_1\|, \|z_2\|) \|z_1 - z_2\|$ on $\bar{\mathcal{X}}_0$ for every $s \ge 1$) where, at $x = 0 \in \bar{\mathcal{X}}_0$, $u = (1, 1) \in \bar{\mathcal{U}}$, and $v = (\frac{9}{10}, \frac{9}{10}) \in \bar{\mathcal{U}}$ (with $A x + B u, A x + B v \in \bar{\mathcal{X}}_0$), $|\bar{Q}_1(x, u) - \bar{Q}_1(x, v)| = \frac{19}{50} = 0.38 > 0.36 = \frac{9}{25} = (\|R\| B_u + L_{\bar{J}} B_x \|B\|) \|u - v\|$.
     - `refQ_control_lipschitz_repaired` proves the sharp bound
       $$|\bar{Q}_t(x, u) - \bar{Q}_t(x, v)| \le (2 B_u \|R\| + L_{\bar{J}} \|B\|) \|u - v\|,$$
       and `forwardSwitch_performance_guarantee` (via `forwardSwitch_performance_of_trajectory`) proves Theorem  directly on the Theorem  `Forward-Switch` event $\bar{\mathcal{E}}$ using the projected telescoping argument on $\bar{\mathcal{X}}_0$.

## Source & Attribution

- **Title**: *Model Predictive Control via On-Policy Imitation Learning*
- **Author(s)**: Kwangjun Ahn, Zakaria Mhammedi, Horia Mania, Zhang-Wei Hong, Ali Jadbabaie
- **Copyright**: Copyright © 2022 Kwangjun Ahn, Zakaria Mhammedi, Horia Mania, Zhang-Wei Hong, Ali Jadbabaie (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.09206 (`arXiv:2210.09206v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers every compiled mathematical definition, algorithm, lemma, proposition,
theorem, and corollary in Sections 2–4 and Appendices A–D of `arXiv:2210.09206v1` under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 2, Section 2.1 & Appendices A–C.2** (On-policy imitation learning via the Forward
  algorithm): control-affine dynamics, incremental input-to-state stability ($\delta\text{ISS}$),
  trajectory perturbation bounds under imitation mismatch, empirical Bernstein generalization bounds
  for finite and non-finite (uniform $L^\infty$ covering-number / growth-function) policy classes,
  Markov test-rollout reduction, and full trajectory error guarantees.
- **Section 3, Section 4.1 & Appendix D** (Linear Model Predictive Control and Tube-Based Robust
  MPC): discrete-time linear systems, stabilizing DARE solutions, maximal LQR positive invariant
  sets $\bar{\mathcal{O}}_\infty$, nominal MPC recursive feasibility and quadratic value coincidence
  on $\bar{\mathcal{O}}_\infty$, minimal disturbance-invariant sets $\Delta$, Pontryagin-difference
  state/input tightening, tube-based robust MPC ($\boldsymbol{\pi}$), Mayne's robust exponential
  stability theorem, and finite-time convergence $\tau^\star$ into
  $\bar{\mathcal{O}}_\infty$.
- **Section 4.2–4.3 & Appendices C.3–C.4** (The Forward-Switch Algorithm, Explicit Piecewise-Affine
  MPC, and Performance Guarantees): Euclidean projection of the robust MPC expert onto
  $\mathcal{U}$, validation-guided early switching (`Forward-Switch`), Bernstein validation-to-test
  tail bounds, high-probability closed-loop stability and constraint satisfaction,
  multiparametric strictly convex QP critical regions, explicit piecewise-affine MPC controller
  regularity (Section 4 & Appendix C.4, ), uniform horizon-independent
  value-function Lipschitz regularity (Appendix C.4, ), and the
  Forward-Switch suboptimality bound.
- **Section 5 & Appendix E** report numerical experiments on open-loop unstable 3- and
  5-dimensional linear systems (`main.tex:435–524, 907–927`) and contain no formal theorems.

Two discrepancies in intermediate appendix lemmas (`Lemma ` in
Appendix A, `main.tex:586–602`, and `Lemma ` in Appendix C.4,
`main.tex:803–813`) are documented, disproved by concrete compiling Lean counterexamples, and
repaired in `## Formalization Notes` and the corresponding Lean modules.

## Module Map

| Paper Section / Label | Lean Module | Key Declarations |
|---|---|---|
| Sec. 2, App. B | `Papers/arxiv_2210_09206/ControlAffine.lean` | `controlAffineTraj`, `feedbackTraj`, `stationaryFeedbackTraj`, `IsIncrementallyISS`, `sum_norm_disturbedTraj_sub_le_of_isIncrementallyISS`, `integral_avg_norm_feedbackTraj_sub_le` |
| Sec. 2 (`\ref{forward}`, , ), Sec. 2.1 | `Papers/arxiv_2210_09206/ForwardTraining/Core.lean` | `forwardSeriesConst`, `forwardSampleSize`, `policyRollout`, `extendPolicy`, `forwardTrainMeasure`, `IsPolicyClass`, `empiricalImitationLoss`, `forwardPolicy`, `IsForwardERM` |
| Sec. 2.1, App. B (`(B.3)`), App. C.1–C.2 | `Papers/arxiv_2210_09206/ForwardTraining/FiniteClass.lean` | `forwardGoodEvent`, `forward_empirical_bernstein_bound`, `sum_integral_imitation_loss_le`, `forward_markov_high_prob_bound_of_deltaTest`, `forward_markov_high_prob_bound` |
| Sec. 2.1, App. B | `Papers/arxiv_2210_09206/ForwardTraining/Trajectory.lean` | `forward_controlAffine_trajectory_bound` |
| App. A | `Papers/arxiv_2210_09206/ForwardTraining/NonFiniteClass.lean` | `forwardConstTrainMeasure`, `IsConstForwardERM`, `thm_emp_bern_nonfinite_unnormalized_counterexample`, `forward_nonfinite_generalization_bound`, `exists_infinite_policyClass_constForwardERM_witness` |
| Sec. 3 | `Papers/arxiv_2210_09206/MPC/LinearSystem.lean` | `matCLM`, `klqr`, `stageCost`, `linearTraj`, `mpcCost`, `mpcFeasibleDom`, `IsLQRPosInvariant`, `maxLQRPosInvariant`, `zero_mem_interior_maxLQRPosInvariant`, `lqr_clf_decrease` |
| Sec. 3 | `Papers/arxiv_2210_09206/MPC/NominalMPC.lean` | `existsUnique_isMPCMinimizer`, `mpcOptSeq`, `mpcValue`, `mpcPolicy`, `mpc_persistent_feasibility`, `mpcValue_step_le_sub_stageCost`, `mpcValue_eq_quad_of_mem_maxLQRPosInvariant`, `mpcPolicy_eq_klqr_of_mem_maxLQRPosInvariant` |
| Sec. 4.1, App. D (Mayne et al. 2005 Prop. 2) | `Papers/arxiv_2210_09206/MPC/RobustMPC.lean` | `IsDisturbanceInvariant`, `minDisturbanceInvariant`, `isDisturbanceInvariant_minDisturbanceInvariant`, `minDisturbanceInvariant_subset_closedBall`, `pontryaginDiff`, `rmpcValue`, `rmpcPolicy`, `rmpcValue_eq_mpcValue_ref`, `rmpcPolicy_eq_mpcPolicy_ref_add_klqr`, `rmpc_of_mem_disturbanceInvariant` |
| Sec. 4.1, App. D | `Papers/arxiv_2210_09206/MPC/RobustStability.lean` | `disturbanceInvariant_step`, `rmpc_step_feasible_and_lyapunov_decrease`, `rmpcDisturbedTraj`, `rmpc_robust_exponential_stability`, `rmpc_disturbed_traj_bounded`, `exists_time_to_posInvariant`, `exists_nontrivial_robustMPC_witness` |
| Sec. 3, Sec. 4, App. C.4 | `Papers/arxiv_2210_09206/MPC/ParametricQP.lean` | `kktMatrix`, `kktPrimalAff`, `kktCriticalRegion`, `isConvexPolyhedron_kktCriticalRegion`, `parametricQP_eq_kktPrimalAff_on_criticalRegion`, `mem_iUnion_kktCriticalRegion`, `isPiecewiseAffineOn_parametricQP` |
| Sec. 3, Sec. 4, App. C.4 | `Papers/arxiv_2210_09206/MPC/ExplicitPiecewiseAffine.lean` | `isConvexPolyhedron_pontryaginDiff`, `isConvexPolyhedron_maxLQRPosInvariant`, `isPiecewiseAffineOn_mpcOptSeq`, `isPiecewiseAffineOn_mpcPolicy`, `exists_lipschitzOnWith_mpcPolicy`, `isPiecewiseAffineOn_rmpcOptPair`, `isPiecewiseAffineOn_rmpcPolicy`, `exists_lipschitzOnWith_rmpcPolicy` |
| Sec. 4.3, App. C.4 | `Papers/arxiv_2210_09206/MPC/ReferenceValue.lean` | `refTraj`, `refValueT`, `refValueT_succ`, `quad_diff_le`, `exists_uniform_lipschitzOnWith_refValueT` |
| Sec. 4.2 (`\ref{forward-switch}`, , , , ), App. C.3 | `Papers/arxiv_2210_09206/ForwardSwitch/Stability.lean` | `rmpcProjectedExpert`, `continuous_rmpcProjectedExpert`, `measurable_rmpcProjectedExpert`, `switchStageCond`, `switchStopTime`, `forwardSwitchPolicy`, `switchTraj`, `trainSwitchMeasure`, `validation_all_in_Obar_bad_prob_le`, `forwardSwitch_stability` |
| Sec. 4.3, App. C.4 | `Papers/arxiv_2210_09206/ForwardSwitch/Performance.lean` | `refQ`, `switchValueT`, `lem_lipschitzness_counterexample`, `refQ_control_lipschitz_repaired`, `forwardSwitch_performance_of_trajectory`, `forwardSwitch_performance_guarantee`, `exists_nontrivial_forwardSwitch_polyhedral_witness` |

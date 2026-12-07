# Event-Triggered Safe Stabilizing Boundary Control for the Stefan PDE System with Actuator Dynamics

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2210.01454v1` by Shumon Koga, Cenk Demir, and Miroslav Krstic.

## Formalization Notes

The notes below record three mathematical discrepancies noted while formalizing Shumon Koga, Cenk
Demir, and Miroslav Krstic, *"Event-Triggered Safe Stabilizing Boundary Control for the Stefan PDE
System with Actuator Dynamics"* (`arXiv:2210.01454v1`). Each item identifies the exact location in
the compiled LaTeX source, provides a machine-checked counterexample on the classical one-phase
Stefan PDE carrier satisfying all standing assumptions, and states the adjusted formulations proved in
`Papers/arxiv_2210_01454/`.

---

### 1. Strict Gain Positivity $\delta_1 > 0$ for Positive Minimum Dwell Time (`tex/ControlDesign.tex`, line 72; `tex/Analysis.tex`, lines 10–14, 70)

- **Compiled source statement**: In Section III-A (`tex/ControlDesign.tex`, line 72), the design
  gains are specified as $\delta_2 \ge 0$ and $\delta_1 \ge 0$; Section III-B
  (Eq. (51), line 174) restricts $\delta_2 \in (0, 1)$ while leaving
  $\delta_1 \ge 0$. Theorem 1 (`tex/Analysis.tex`, lines 10–14) asserts the existence of a minimal
  dwell time $\tau > 0$ under the combined triggering mechanism Eq. (54),
  with formula $\tau = \min\{\tau_1, \tau_2\}$ (Eqs. (65)–(67), `tex/Analysis.tex`, lines 68–71).
- **Note**: At the boundary value $\delta_1 = 0$ permitted by $\delta_1 \ge 0$,
  Eq. (53) evaluates to $\mu_1 = \min\{0 \cdot c_1, (1 - \delta_2) c_2\} = 0$, which
  makes $\tau_1 = 0$ in Eq. (66) (`tex/Analysis.tex`, line 70), and hence $\tau = \min\{\tau_1, \tau_2\} = 0$.
  Moreover, whenever $q_{\mathrm{c}}(0) > 0$ and $c_1 = q_{\mathrm{c}}(0) / \sigma(0)$ (so
  Eq. (22) holds with equality and $h_3(0) = 0$), the ZOH input error satisfies
  $\tilde U^*(t) > \delta_2 c_2 h_3(t)$ for every $t \in (0, t^*)$ after $t_0 = 0$, so the
  triggering set $\mathcal{S}(t, 0)$ accumulates at $0$ with $\inf \mathcal{S}(t, 0) = 0$ and no
  positive dwell time $\tau > 0$ exists.
- **Verified PDE counterexample**: `Papers.arxiv_2210_01454.theorem_one_counterexample_delta1_zero`
  (`Papers/arxiv_2210_01454/SafetyAndZeno.lean`) constructs a classical Stefan PDE solution on
  $\alpha = \beta = k = 1$, $L = 3$, $T_{\mathrm{m}} = 0$, $s_0 = 1$, $s_r = 2$, $T_0 \equiv 0$,
  $q_{\mathrm{c}}(0) = 1$, $c_1 = c_2 = 1$, $\delta_1 = 0$, $\delta_2 = 1/2$ satisfying Assumptions
  1–3 and Eq. (22) for which $\mathcal{S}(0) = (0, \infty)$ and
  $\inf \mathcal{S}(0) = 0$.
- **Formalization**: Requiring $\delta_1 > 0$ (matching the positive simulation choice
  $\delta_1 = 10$ in Section V) ensures $\mu_1 > 0$ and $\tau = \min\{\tau_1, \tau_2\} > 0$
  uniformly across all initial data (`Papers.arxiv_2210_01454.minDwellTau_pos` and
  `Papers.arxiv_2210_01454.theorem_one_zeno_free_and_safe`).

---

### 2. Linear $h_3(t_j)$ Coefficient in the Inter-Event Expansion of $m_1(t)$ (`tex/Analysis.tex`, line 47, Eq. (61))

- **Compiled source statement**: In the proof of Theorem 1 (`tex/Analysis.tex`, lines 45–49,
  Eq. (61)), expanding $m_1(t) = \frac{(1 - \delta_2) c_1 c_2}{2} U^*(t_j)(t - t_j)^2 +
  \dot m_1(t_j)(t - t_j) + m_1(t_j)$ writes the linear term as
  $-\bigl(c_1(\mu_1 + c_1) h_2(t_j) - c_2(c_1 + c_2(1 - \delta_2)) h_3(t_j)\bigr)(t - t_j)$.
- **Note**: Substituting $U^*(t_j) = -c_1 h_2(t_j) + c_2 h_3(t_j)$ into Eq. (57)
  (`tex/Analysis.tex`, line 36),
  $\dot m_1(t_j) = (\mu_1 + c_1 + (1 - \delta_2) c_2) U^*(t_j) + (1 - \delta_2) c_1 c_2 h_2(t_j)$,
  yields the coefficient $(\mu_1 + c_1 + (1 - \delta_2) c_2) c_2$ on $h_3(t_j)(t - t_j)$, which
  exceeds the printed coefficient $c_2(c_1 + c_2(1 - \delta_2))$ by $\mu_1 c_2$.
- **Verified PDE counterexample**: `Papers.arxiv_2210_01454.m1_paper_formula_pde_counterexample`
  (`Papers/arxiv_2210_01454/LyapunovEquivalence.lean`) exhibits a closed-loop classical Stefan PDE
  solution satisfying all standing assumptions (with $\delta_1 = 1 > 0$) on which $m_1(t)$ strictly
  differs from the printed polynomial on $(t_0, t_1)$.
- **Formalization**: `Papers.arxiv_2210_01454.triggerMarginM1_zohStep_quad`
  (`Papers/arxiv_2210_01454/ControlAndTriggering.lean`) proves the exact identity with linear
  coefficient $(\mu_1 + c_1 + (1 - \delta_2) c_2) c_2 h_3(t_j)$. Because the omitted term
  $\mu_1 c_2 h_3(t_j)(t - t_j)$ is nonnegative for $t \ge t_j$ when $h_3(t_j) \ge 0$, the lower
  bound Eq. (63) and dwell-time constant $\tau_1$ hold unchanged
  (`Papers.arxiv_2210_01454.triggerMarginM1_zohStep_ge`).

---

### 3. Combined Lyapunov Decay Rate $\bar b$ for $\bar V = V + p V_h$ (`tex/Analysis.tex`, lines 133–138, Eq. (77))

- **Compiled source statement**: In the proof of Theorem 2 (`tex/Analysis.tex`, lines 129–139), for
  $\bar V = V + p V_h$ with $V_h = \frac{1}{2} h_3^2 + \frac{q}{2} h_1^2$, $q = 2 c_1 \mu_1$, and
  $p = \frac{8 s_r}{c_2 k^2 (1 - \delta_2)}$, Eq. (77) (`tex/Analysis.tex`, line 133) states
  $\dot{\bar V}(t) \le -\bar b \bar V(t) + a \dot s(t) \bar V(t)$ with
  $\bar b = \min\{b, 2 s_r / k^2\}$ (line 135), followed by
  Eq. (78), $\bar V(t) \le e^{a s_r} \bar V(0) e^{-\bar b t}$ (line 138).
- **Note**: Combining Eq. (71) and Eq. (75) gives
  $\dot V + p \dot V_h \le -b V - \frac{2 s_r}{k^2} h_3^2 - \frac{p c_1^2 \mu_1}{2} h_1^2 +
  a \dot s V$. Because $\bar V = V + \frac{p}{2} h_3^2 + p c_1 \mu_1 h_1^2$ weights $h_3^2$ by
  $\frac{p}{2} = \frac{4 s_r}{c_2 k^2 (1 - \delta_2)}$ rather than $1$, bounding $-\frac{2 s_r}{k^2}
  h_3^2$ in terms of $-\bar b \frac{p}{2} h_3^2$ requires $\bar b \le \frac{2 s_r / k^2}{p / 2} =
  \frac{1}{2} c_2 (1 - \delta_2)$ (and $\bar b \le \frac{1}{2} c_1$ on the $h_1^2$ term). When $c_2$
  is small relative to $s_r / k^2$, $h_3(t) \ge h_3(0) e^{-(1 + \delta_2) c_2 t}$ decays more slowly
  than $e^{-\min\{b, 2 s_r / k^2\} t}$, violating both Eq. (77) and Eq. (78).
- **Verified PDE counterexample**:
  `Papers.arxiv_2210_01454.combined_lyapunov_paper_barB_pde_counterexample`
  (`Papers/arxiv_2210_01454/LyapunovEquivalence.lean`) constructs a closed-loop classical Stefan PDE
  trajectory satisfying all standing assumptions ($\alpha = 32, \beta = k = 1, L = 3, T_{\mathrm{m}}
  = 0, s_0 = 1, s_r = 2, T_0 \equiv 0, q_{\mathrm{c}}(0) = 0, c_1 = 8, c_2 = 1/10, \delta_1 = 1,
  \delta_2 = 1/2$, so $\min\{b, 2 s_r / k^2\} = 1$) on which
  $\bar V(t) \le e^{a s_r} \bar V(0) e^{-t}$ fails for every $\varepsilon > 0$.
- **Formalization**: Defining
  $\bar b = \min\bigl\{b, \frac{1}{2} c_2 (1 - \delta_2), \frac{1}{2} c_1\bigr\} > 0$
  (`Papers.arxiv_2210_01454.stefanCombinedDecayBarB`) establishes both Eq. (77)
  (`Papers.arxiv_2210_01454.combined_lyapunov_dissipation_le`) and Eq. (78), $\bar V(t) \le e^{a s_r}
  \bar V(0) e^{-\bar b t}$ (`Papers.arxiv_2210_01454.closedLoop_stefanCombinedLyapunov_exp_decay`),
  preserving the existential global exponential stability statement of Theorem 2
  (`Papers.arxiv_2210_01454.theorem_two_exponential_stability`).

## Source & Attribution

- **Title**: *Event-Triggered Safe Stabilizing Boundary Control for the Stefan PDE System with Actuator Dynamics*
- **Author(s)**: Shumon Koga, Cenk Demir, Miroslav Krstic
- **Copyright**: Copyright © 2022 Shumon Koga, Cenk Demir, Miroslav Krstic (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.01454 (`arXiv:2210.01454v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, backstepping transformations, Lyapunov estimates, and main
theorems of `arXiv:2210.01454v1` are formalized inside `namespace Papers.arxiv_2210_01454` on the
classical one-dimensional one-phase Stefan free-boundary PDE carrier (`PDE.IsOnePhaseStefanSolution`
in `PaperLib.Analysis.PDE.OnePhaseStefan.Defs`).

- **Main components formalized**:
  - The weak parabolic minimum principle across piecewise continuous flux jumps, interface
    monotonicity $\dot s(t) \ge 0$, and global enthalpy conservation
    (`PaperLib/Analysis/PDE/OnePhaseStefan/MaximumPrinciple.lean`), together with classical
    one-phase Stefan well-posedness (`PaperLib/Analysis/PDE/OnePhaseStefan/WellPosedness.lean`).
  - The forward and inverse PDE-ODE Volterra backstepping kernels $\phi(x)$ and $\psi(x)$, exact
    Volterra resolvent inversion, target PDE-ODE spatial/temporal identities, and two-sided
    $L^2([0, s]) \times \mathbb{R}$ norm equivalence (`BacksteppingKernels.lean`,
    `TargetLyapunov.lean`).
  - High-order Control Barrier Functions ($h_1, h_2, h_3, h$), Zero-Order Hold (ZOH) safety and
    stability triggering conditions, exact quadratic margin trajectories $m_1(t), m_2(t)$, uniform
    minimum dwell-time positivity $\tau = \min\{\tau_1, \tau_2\} > 0$, global non-Zeno closed-loop
    existence and uniqueness, and global exponential stability $\Phi(t) \le M \Phi(0) e^{-b t}$
    (`ControlAndTriggering.lean`, `ClosedLoopSchedule.lean`, `SafetyAndZeno.lean`,
    `LyapunovEquivalence.lean`, `ExponentialStability.lean`).
- **Initial energy-deficit domain note**: In Eq. (22) ($c_1 \ge q_{\mathrm{c}}(0) / \sigma(0)$),
  strict positivity $\sigma(0) > 0$ avoids division by zero and ensures nonemptiness of every ZOH
  triggering epoch (`theorem_one_zeno_free_and_safe`, `theorem_two_exponential_stability`); the
  complementary boundary case $\sigma(0) = 0$ with $h_3(0) \ge 0$ (where $q_{\mathrm{c}}(0) = 0$ and
  zero ZOH updates occur after $t_0 = 0$) is proved separately with the same uniform exponential
  stability constants in `adiabatic_boundary_sigma_zero_safe_and_exponentially_stable`.
- **Empirical plots boundary**: Numerical simulation figures in Section V (`tex/Simulations.tex`,
  Figures 2–7) are empirical illustrations; the analytical zinc parameter setup ($s_0 = 5$,
  $\bar T = 1$, $T_{\mathrm{m}} = 420$, $s_r = 30$, $\delta_1 = 10$, $c_1 = 3.2 \times 10^{-3}$,
  $c_2 = 5 \times 10^{-3}$, $\delta_2 \in \{0.3, 0.7\}$) and its closed-loop theorem instantiation
  are verified in `section_five_zinc_simulation_assumptions` and
  `section_five_zinc_closedLoop_safe_and_exponentially_stable`.

## Module Structure

| Module | Contents & Source Correspondence (`arXiv:2210.01454v1`) |
|:--- |:--- |
| `Papers/arxiv_2210_01454/BacksteppingKernels.lean` | Section III-B (Eqs. (42)–(50)): forward linear kernel $\phi$, inverse damped-harmonic kernel $\psi$, Volterra resolvent identity, PDE-ODE backstepping bijection, spatial derivatives, target boundary conditions, and $L^2$ norm bounds |
| `Papers/arxiv_2210_01454/ControlAndTriggering.lean` | Sections II, III-A/B, IV-A (Assumptions 1–3, Eqs. (11)–(54), Eqs. (57)–(64)): CBFs, nominal safe control $U^*$, ZOH error $\tilde U^*$, triggering sets, quadratic margin expansions, and minimum dwell time $\tau = \min\{\tau_1, \tau_2\}$ |
| `Papers/arxiv_2210_01454/ClosedLoopSchedule.lean` | Sections III–IV: inductive global ZOH schedule `closedLoopSchedule`, piecewise-smooth actuator/deficit trajectories, non-Zeno divergence, and actuator-CBF Lyapunov dissipation (Eqs. (72)–(75)) |
| `Papers/arxiv_2210_01454/SafetyAndZeno.lean` | Section II Lemmas 1 & 2 (`lemma_one_stefan_wellPosed`, `lemma_two_overshoot_barriers`) and Eq. (20) ($\dot h_1 = -c_1 h_1 + h_3$), causal closed-loop PDE-actuator existence & uniqueness (`IsClosedLoopEventTriggeredStefan`), Section IV-A Theorem 1 (`theorem_one_zeno_free_and_safe`), and $\delta_1 = 0$ PDE counterexample |
| `Papers/arxiv_2210_01454/TargetLyapunov.lean` | Sections III-B & IV-B (Eqs. (46)–(50), Eqs. (70)–(71)): space-time target PDE-ODE equations and target Lyapunov dissipation `hasDerivAt_stefanTargetLyapunov_le` |
| `Papers/arxiv_2210_01454/LyapunovEquivalence.lean` | Section IV-B (Eq. (68), Eqs. (76)–(77)) & Section V: state squared norm $\Phi(t)$, repaired combined decay rate $\bar b$, piecewise-smooth schedule decay, two-sided $\bar V \leftrightarrow \Phi$ norm equivalence, PDE counterexamples, and zinc benchmark verification |
| `Papers/arxiv_2210_01454/ExponentialStability.lean` | Section IV-B Theorem 2 (`theorem_two_exponential_stability_explicit`, `theorem_two_exponential_stability`), asymptotic convergence to equilibrium, unified closed-loop safety + non-Zeno + stability, $\sigma_0 = 0$ adiabatic boundary regime, and Section V zinc closed-loop instantiation |

See `## Formalization Notes` for statement and derivation notes on `arXiv:2210.01454v1`.

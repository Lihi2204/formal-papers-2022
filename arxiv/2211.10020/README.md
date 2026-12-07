# Perception-Based Sampled-Data Optimization of Dynamical Systems (`arXiv:2211.10020v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Liliaokeawawa Cothren, Gianluca Bianchin, Sarah Dean, and Emiliano
Dall'Anese, *Perception-Based Sampled-Data Optimization of Dynamical Systems*
(`arXiv:2211.10020v3`, `main-corrected-2.tex`).

All definitions, assumptions, intermediate lemmas, theorems, counterexamples, and non-vacuity
witnesses are formalized in `namespace Papers.arxiv_2211_10020` on canonical `Mathlib` and
`PaperLib` carriers and proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

This section documents eight minor, repairable mathematical discrepancies identified in the
compiled v3 source `main-corrected-2.tex` of Liliaokeawawa Cothren, Gianluca Bianchin, Sarah Dean,
and Emiliano Dall'Anese, *Perception-Based Sampled-Data Optimization of Dynamical Systems*
(`arXiv:2211.10020v3`), together with notes on local positive invariance, open-interval
disturbance regularity, and scalar-objective Fréchet bridges for Theorems 1 and 2. Each source
discrepancy is accompanied by a formal genuine-carrier counterexample
theorem under standard Lean axioms in `Papers/arxiv_2211_10020/ErrataWitnesses.lean` together with
the amended theorem used in the downstream analysis.

### 1. Homogeneous Exponent Shift `c_{M_1}^{k+1}` vs. `c_{M_1}^k` in Theorem 1 (`main-corrected-2.tex:616, 942`)

- **Compiled source statement**: In Theorem 1 (Eq. (15), `main-corrected-2.tex:615–623`) and at
  the end of Appendix A Part 2 (`main-corrected-2.tex:936–955`), the homogeneous decay
  term for `\|z_k\|` at step `k` is printed with exponent `k + 1`:
  `\|z_k\| \le \frac{r_{M_1} m_2}{m_1} c_{M_1}^{k+1} \|z_0\| + \dots`, because Appendix A
  Eqs. (25)–(38) (`main-corrected-2.tex:870–920`) derive the bound for `\|\omega_{k+1}\|` and then
  substitute `\|\omega_k\|` (Eq. (40), `main-corrected-2.tex:923–931`) without shifting the index
  from `k + 1` to `k`.
- **Note**: On the linear plant `f(x, u, w) = -x` with `h(u, w) = 0`, `V(\tilde x, u, w) = \|\tilde x\|^2`,
  `\nabla\phi(u) = u`, `\nabla\psi(x) = 0`, `\tau = \log 2`, `\eta = 1`, `M_1 = \mathrm{diag}(0, 1/2)`,
  `r_{M_1} = 1 \ge 1`, `c_{M_1} = 1/2`, `m_1 = m_2 = 1`, `x_k = (1/2)^k`, and `u_k = u_k^* = x_k^* = 0`,
  all of Assumptions 1–5, Eq. (13), `IsSampledClosedLoopSequence`, and
  `\|M_1^j\|_2 \le r_{M_1} c_{M_1}^j` hold, yet at `k = 0` the literal bound asserts `1 \le 1/2`,
  whereas the unshifted `c_{M_1}^k` bound gives `1 \le 1`.
- **Formal counterexample and repair**:
  - Counterexample: `Papers.arxiv_2211_10020.erratum_thm1_literal_k_zero_counterexample`
  - Amended statement: `Papers.arxiv_2211_10020.thm1_sampled_transient_bound` (using `c_{M_1}^k`
    at step `k`).

### 2. Finite Geometric-Series Factor `c_{M_1} / (1 + c_{M_1})` vs. `1 / (1 - c_{M_1})` (`main-corrected-2.tex:624, 918, 946–950`)

- **Compiled source statement**: In Appendix A Part 2 (Eqs. (33)–(38),
  `main-corrected-2.tex:900–920`) and Theorem 1 (`main-corrected-2.tex:624`), the finite geometric
  sum `\sum_{s=0}^{k-1} c_{M_1}^{k-1-s} = \sum_{j=0}^{k-1} c_{M_1}^j` is upper-bounded by
  `\frac{c_{M_1}}{1 + c_{M_1}}`, defining `b := \frac{r_{M_1} c_{M_1}}{m_1 (1 + c_{M_1})}`.
- **Note**: For every `c_{M_1} \in [0, 1)` and `k \ge 1`,
  `\sum_{j=0}^{k-1} c_{M_1}^j \ge 1 > \frac{c_{M_1}}{1 + c_{M_1}}`. The standard geometric series
  upper bound for `c_{M_1} \in [0, 1)` is
  `\sum_{j=0}^{k-1} c_{M_1}^j = \frac{1 - c_{M_1}^k}{1 - c_{M_1}} \le \frac{1}{1 - c_{M_1}}`.
- **Formal counterexample and repair**:
  - Counterexample: `Papers.arxiv_2211_10020.erratum_geometric_series_factor_counterexample`
  - Amended statement: `Papers.arxiv_2211_10020.part2_omega_norm_bound` and
    `Papers.arxiv_2211_10020.thm1_sampled_transient_bound` (using
    `b := \frac{r_{M_1}}{m_1 (1 - c_{M_1})}`).

### 3. Equilibrium Shift in Lyapunov Norm Comparability Eq. (40) (`main-corrected-2.tex:923–935`)

- **Compiled source statement**: Equation (40) (`main-corrected-2.tex:923–931`) writes
  `m_1 \|z_k\| \le \|\omega_k\| \le m_2 \|z_k\|` with `m_1 := \min\{1, \sqrt{d_1}\}` and
  `m_2 := \max\{1, \sqrt{d_2}\}` (`main-corrected-2.tex:933–935`), where
  `\omega_k = [\|u_k - u_k^*\|, W_k]^\top` and `z_k = [x_k - x_k^*, u_k - u_k^*]^\top`.
- **Note**: By Assumption 3 (`main-corrected-2.tex:305–314, 770`),
  `W_k = \sqrt{V(x_k - h(u_k, w_k), u_k, w_k)}` satisfies
  `\sqrt{d_1} \|x_k - h(u_k, w_k)\| \le W_k \le \sqrt{d_2} \|x_k - h(u_k, w_k)\|` relative to the
  instantaneous equilibrium `h(u_k, w_k)` at the applied input `u_k`, whereas
  `z_k = (x_k - x_k^*, u_k - u_k^*)` is measured relative to the optimal equilibrium
  `x_k^* = h(u_k^*, w_k)`. On the linear plant `f(x, u, w) = -(x - u)` with `h(u, w) = u`,
  `V(\tilde x, u, w) = \|\tilde x\|^2` (`d_1 = d_2 = 1`, `m_1 = 1`), `x_k = u_k = 1`, `w_k = 0`,
  and `u_k^* = x_k^* = 0`, one has `W_k = 0` and `m_1 \|z_k\| = \sqrt{2} > 1 = \|\omega_k\|`.
  Using the Lipschitz bound `\|h(u_k, w_k) - h(u_k^*, w_k)\| \le \ell_{h_u} \|u_k - u_k^*\|` from
  Assumption 1 yields the shifted comparability constants `m_1 / (1 + \ell_{h_u})` and
  `m_2 (1 + \ell_{h_u})`.
- **Formal counterexample and repair**:
  - Counterexample: `Papers.arxiv_2211_10020.erratum_m1m2Bounds_unshifted_counterexample`
  - Unshifted bound relative to `h(u_k, w_k)`:
    `Papers.arxiv_2211_10020.m1_m2_equilibrium_norm_bounds`
  - Amended bound for `z_k = (x_k - x_k^*, u_k - u_k^*)`:
    `Papers.arxiv_2211_10020.m1_m2_shifted_tracking_norm_bounds` and
    `Papers.arxiv_2211_10020.thm1_sampled_transient_bound`.

### 4. Off-Diagonal Small-Gain Condition for Schur Stability of `M_1` (`main-corrected-2.tex:880–883`)

- **Compiled source statement**: In Appendix A Part 2 (`main-corrected-2.tex:880–883`), the text
  states that `M_1` is Schur whenever `\tau > \frac{1}{d_3} \log(d_2 / d_1)` (Eq. (13)) and
  `\eta \in (0, 2\mu/\ell^2)`.
- **Note**: Those two conditions ensure that the factors `c_w < 1` and `c_P \in [0, 1)` are
  individually contractive (`Papers.arxiv_2211_10020.lyapunovDecayFactor_lt_one_iff` and
  `Papers.arxiv_2211_10020.projGradContractionFactor_mem_Ico`), but the `(1, 1)` entry
  `c_w (1 + c_w \eta \ell_x \ell_{h_u}^2)` and off-diagonal product of `M_1` depend on the coupling
  quantity `c_w^2 \eta \ell_x \ell_{h_u}^2`; on the linear plant `f(x, u, w) = -(x - u)` with
  `h(u, w) = u` (`\ell_{h_u} = 1, \ell_{h_w} = 0`), `V(\tilde x, u, w) = \|\tilde x\|^2`
  (`d_1 = d_2 = 1, d_3 = 2`), `\nabla\phi = 0`, `\nabla\psi(x) = x`
  (`\ell_u = 0, \ell_x = 1, \mu = \ell = 1`), `\tau = \log(10 / 9) > 0` (`c_w = 9 / 10`), and
  `\eta = 1` (`c_P = 0`), all of Assumptions 1–5, `d_1 \le d_2`, `\tau > 0`, and Eq. (13) hold
  while `1 + \det(M_1) = 19 / 100 < 171 / 100 = \mathrm{tr}(M_1)`.
  The exact Jury condition `\mathrm{tr}(M_1) < 1 + \det(M_1)` holds if and only if
  `2 c_w^2 \eta \ell_x \ell_{h_u}^2 < (1 - c_P)(1 - c_w)`, and Theorem 1 explicitly hypothesizes
  constants `r_{M_1} > 0` and `c_{M_1} \in [0, 1)` satisfying `\|M_1^k\| \le r_{M_1} c_{M_1}^k`
  (`main-corrected-2.tex:624`). (Note also the minor typographic substitution `\ell_{h_x}` for
  `\ell_{h_u}` in row 2 of `M_1` in Eq. (7) at `main-corrected-2.tex:583` and the omitted factor of
  `\ell_{h_u}` in the `\|e_{x,k+1}\|` term at `main-corrected-2.tex:842`, which is restored in `M_2`
  at lines 589–592.)
- **Formal counterexample and repair**:
  - Counterexample: `Papers.arxiv_2211_10020.erratum_M1_schur_large_coupling_counterexample`
  - Exact Jury criteria: `Papers.arxiv_2211_10020.trace_lt_one_add_det_stabilityMatrixM1_iff`
    and `Papers.arxiv_2211_10020.trace_lt_one_add_det_repairedStabilityMatrixM1_iff`.

### 5. Post-Update Control-Jump Factor in Appendix A Part 1.a (`main-corrected-2.tex:770–774`)

- **Compiled source statement**: In Appendix A Part 1.a (`main-corrected-2.tex:770–774`), the
  post-update Lyapunov square-root
  `W_{k+1} := \sqrt{V(x_{k+1} - h(u_{k+1}, w_{k+1}), u_{k+1}, w_{k+1})}` is bounded using
  `W_{k+1} \le c_w W_k + c_w \ell_{h_u} \sqrt{d_1} \|u_{k+1} - u_k\| + \sqrt{\tau}\sigma_w'(\bar w)`,
  which multiplies the control-jump term `\|u_{k+1} - u_k\|` by the decay factor `c_w` and
  `\sqrt{d_1}` rather than `\sqrt{d_2}`.
- **Note**: On `[k\tau, (k+1)\tau]` the plant evolves under the held input `u_k`, so the
  exponential decay factor `e^{-d_3 \tau / 2}` contracts the pre-update state deviation
  `\|x_{k+1} - h(u_k, w_{k+1})\|` relative to `u_k`, whereas the instantaneous input switch
  `u_k \mapsto u_{k+1}` at `t = (k+1)\tau` shifts the equilibrium by
  `\|h(u_{k+1}, w_{k+1}) - h(u_k, w_{k+1})\| \le \ell_{h_u} \|u_{k+1} - u_k\|` without undergoing
  exponential decay over `[k\tau, (k+1)\tau]`. On the scalar linear plant `f(x, u, w) = -(x - u)`
  with `h(u, w) = u` (`\ell_{h_u} = 1`), `V(\tilde x, u, w) = \|\tilde x\|^2`
  (`d_1 = d_2 = 1`, `d_3 = 2`), `\tau = \log 2` (`c_w = 1/2`), `w \equiv 0`, `x_0 = u_0 = 0`,
  `x_1 = 0`, and `u_1 = 1`, all of Assumptions 1 and 3 and `IsIntervalPlantFlow` hold, yet
  `W_1 = 1 > 1/2 = c_w W_0 + c_w \ell_{h_u} \sqrt{d_1} \|u_1 - u_0\|`. Applying the upper
  quadratic bound of Assumption 3 (`W_{k+1} \le \sqrt{d_2} \|x_{k+1} - h(u_{k+1}, w_{k+1})\|`)
  together with the triangle inequality at `h(u_k, w_{k+1})` and the pre-update decay bound yields
  the sharp inequality
  `W_{k+1} \le c_w W_k + \sqrt{d_2}\ell_{h_u}\|u_{k+1} - u_k\| + \sqrt{d_2 / d_1}\sqrt{\tau}\sqrt{\sigma_w(\bar w)}`,
  producing the repaired post-update matrices `\widetilde M_1, \widetilde M_2, \widetilde M_3`
  with exact Jury small-gain condition `2 c_w \eta \ell_x \ell_{h_u}^2 < (1 - c_P)(1 - c_w)`.
- **Formal counterexample and repair**:
  - Counterexample: `Papers.arxiv_2211_10020.erratum_part1a_postUpdate_counterexample`
  - Pre-update & repaired post-update bounds:
    `Papers.arxiv_2211_10020.part1a_preUpdate_lyapunov_decay_le`,
    `Papers.arxiv_2211_10020.part1a_postUpdate_lyapunov_decay_le`,
    `Papers.arxiv_2211_10020.part1d_postUpdate_summary_bounds`
  - Repaired system matrices and end-to-end theorems:
    `Papers.arxiv_2211_10020.repairedStabilityMatrixM1`,
    `Papers.arxiv_2211_10020.repairedStabilityMatrixM2`,
    `Papers.arxiv_2211_10020.repairedStabilityVectorM3`,
    `Papers.arxiv_2211_10020.thm1_sampled_transient_bound`, and
    `Papers.arxiv_2211_10020.thm2_continuous_perception_transient_bound`.

### 6. Composite Gradient Lipschitz Constant for Nonlinear `h_u` (`main-corrected-2.tex:450`)

- **Compiled source statement**: Immediately following Assumption 5 (`main-corrected-2.tex:450`),
  the paper notes that Assumptions 1 and 5 imply that the composite gradient
  `u \mapsto \nabla\phi(u, t) + \partial_u h(u, w)^\top \nabla\psi(h(u, w), t)` is `\ell`-Lipschitz
  with `\ell := \ell_u + \ell_{h_u}^2 \ell_x`.
- **Note**: The formula `\ell_u + \ell_{h_u}^2 \ell_x` holds when the Jacobian
  `H(u) = \partial_u h(u, w)` is constant (i.e., affine `h_u`), or when the Lipschitz constant of
  the composite gradient is assumed directly. For nonlinear `h_u`, variation of `H(u)` contributes
  an additional curvature term `\|H(u_1) - H(u_2)\| \|\nabla\psi(h(u_2, w))\|`. On the nonlinear
  plant `f(x, u, w) = -(x - \sin u)` with `h(u, w) = \sin u` (`\ell_{h_u} = 1, \ell_{h_w} = 0`),
  exact Jacobian `H(u) = \cos u \cdot \mathrm{id}`, `\nabla\phi(t, u) = 10 u` (`\ell_u = 10`), and
  `\nabla\psi(t, x) = -2` (`\ell_x = 0`), Assumptions 1 and 5 hold with `\mu = 8` and
  `\ell = 10 + 1^2 \cdot 0 = 10`, yet at `u_1 = \pi, u_2 = 0` the composite gradient changes by
  `10\pi + 4 > 10\pi = \ell |u_1 - u_2|`.
- **Formal counterexample and repair**:
  - Counterexample: `Papers.arxiv_2211_10020.erratum_compositeGrad_lipschitz_nonlinear_counterexample`
  - Amended statements: `Papers.arxiv_2211_10020.norm_trueCompositeGrad_sub_le` (under constant
    Jacobian `hH_const`) and explicit composite-Lipschitz hypothesis `hlip` in
    `Papers.arxiv_2211_10020.thm1_sampled_transient_bound` and
    `Papers.arxiv_2211_10020.thm2_continuous_perception_transient_bound`.

### 7. Omitted Square Root on `\sigma_w(\bar w)` in Section 2 and Theorem 1 (`main-corrected-2.tex:322, 616, 774, 866, 952`)

- **Compiled source statement**: In Section 2 (`main-corrected-2.tex:322`), Theorem 1 (Eq. (15),
  `main-corrected-2.tex:616`), and Appendix A (`main-corrected-2.tex:952`), the disturbance term is
  printed as `\gamma \sigma_w(\sup \|\dot w\|)` and `b \|M_3\| \sigma_w(\sup \|\dot w\|)`, omitting
  the square root from `\sigma_w'(\cdot) := \sqrt{\sigma_w(\cdot)}` (which is introduced in
  Appendix A at line 774 and retained through line 866).
- **Note**: Because Assumption 3 bounds the quadratic Lyapunov function
  `d_1 \|\tilde x\|^2 \le V \le d_2 \|\tilde x\|^2` with `\dot V \le -d_3 V + \sigma_w(\|\dot w\|)`,
  taking square roots yields a disturbance gain proportional to `\sqrt{\sigma_w(\bar w)}`, not
  `\sigma_w(\bar w)`. On the disturbed linear plant `f(x, u, w) = -(x - w)` with `h(u, w) = w`,
  `V(\tilde x, u, w) = \|\tilde x\|^2` (`d_1 = d_2 = d_3 = 1`), and quadratic `\sigma_w(r) = r^2`
  (`ODE.IsClassK \sigma_w`), Assumptions 1 and 3 hold, yet for every choice of constants
  `k, a, \gamma > 0`, choosing a sufficiently small constant disturbance rate `\dot w \equiv \varepsilon > 0`
  gives `\|x(1) - h(0, w(1))\| = \varepsilon(1 - e^{-1}) > \gamma \varepsilon^2 = \gamma \sigma_w(\varepsilon)`
  from equilibrium initial condition `x(0) = h(0, w(0))`.
- **Formal counterexample and repair**:
  - Counterexample: `Papers.arxiv_2211_10020.erratum_sigma_w_sqrt_dropped_counterexample`
  - Amended statements: `Papers.arxiv_2211_10020.constant_input_iss_bound` and
    `Papers.arxiv_2211_10020.thm1_sampled_transient_bound` (using `\sqrt{\sigma_w(\bar w)}`,
    which is itself a class-`\mathcal{K}` function via `Papers.arxiv_2211_10020.isClassK_sqrt_comp`).

### 8. Printed Disturbance Sensitivity Vector `M_3` (`main-corrected-2.tex:593–596` vs. `840, 846`)

- **Compiled source statement**: In Section 4 (`main-corrected-2.tex:593–596`), the
  disturbance sensitivity vector is printed as
  `M_3 = [c_w \eta \ell_x \ell_{h_u}^2 (\sqrt{\tau} + 1), \frac{\eta \ell_x \ell_{h_u}}{\sqrt{d_1}} \sqrt{\tau}]^\top`
  (`Papers.arxiv_2211_10020.stabilityVectorM3Paper`), whereas the Appendix A derivation
  (`main-corrected-2.tex:840, 846`) for `\omega_k = [\|u_k - u_k^*\|, W_k]^\top` places
  `\frac{\eta \ell_x \ell_{h_u}}{\sqrt{d_1}} \sqrt{\tau}` in entry `0` and
  `\sqrt{\tau}(1 + c_w \eta \ell_x \ell_{h_u}^2)` (repaired to
  `\sqrt{d_2/d_1}\sqrt{\tau}(1 + \eta \ell_x \ell_{h_u}^2)` per Section 5 above) in entry `1`.
- **Note**: In the printed formula `stabilityVectorM3Paper`, both entries are multiplied by
  `\ell_x \ell_{h_u}`, so `M_3 = 0` identically whenever `\ell_x = 0` or `\ell_{h_u} = 0`. On the
  disturbed linear plant `f(x, u, w) = -(x - w)` with `h(u, w) = w` (`\ell_{h_u} = 0, \ell_{h_w} = 1`),
  `V(\tilde x, u, w) = \|\tilde x\|^2`, `\nabla\phi(u) = u`, `\nabla\psi(x) = 0` (`\ell_x = 0`),
  `w(s) = \min(\max(s, 0), 1)`, `\tau = 1`, `\eta = 1`, `x_0 = 0`, `x_1 = e^{-1}`, and
  `u_0 = u_1 = u_0^* = u_1^* = 0`, all of Assumptions 1–5, Eq. (13), and `IsIntervalPlantFlow` hold
  with `\|z_0\| = 0`, `\Delta u^* = 0`, and `M_3^{\mathrm{paper}} = 0`, yet `\|z_1\| = 1 - e^{-1} > 0`,
  giving a counterexample to Theorem 1 with printed `M_3` for every `b \in \mathbb{R}`.
- **Formal counterexample and repair**:
  - Counterexample: `Papers.arxiv_2211_10020.erratum_M3_paper_vanishes_counterexample`
  - Repaired vector and theorems: `Papers.arxiv_2211_10020.repairedStabilityVectorM3`,
    `Papers.arxiv_2211_10020.part2_matrix_recurrence`, and
    `Papers.arxiv_2211_10020.thm1_sampled_transient_bound`.

### 9. Local-Ball Positive Invariance and Open-Interval Disturbance Regularity in Theorems 1 and 2

- **Compiled source statement**: Theorem 1 (`main-corrected-2.tex:602–626`) and Theorem 2
  (`main-corrected-2.tex:645–657`) state their transient bounds for initial conditions `u(0) ∈ U_c` and
  `x(0) ∈ X_{eq} + B_n(r_I)` for a sufficiently small `0 < r_I < r_0` (and assuming
  `\Delta_u^* \le r_u`, `\sup_{0 \le s \le t} \|\dot w(s)\| \le r_w`, and
  `\sup_{\zeta \in \mathcal{Q}} \|\hat p(\zeta) - p(\zeta)\| + \bar\varepsilon \le r_p` for some
  finite `r_w, r_u, r_p > 0`), from which positive invariance of `\mathcal{X}` and membership of
  sampled observations `q(x_k) \in \mathcal{Q}` are intended to follow.
- **Formalization resolution and hypothesis adjustments**:
  - `LocalInvariance.lean` (`local_interval_barrier`, `sampled_closedLoop_local_invariance_of_budget`,
    `thm1_sampled_transient_bound_local_invariance_of_schur`,
    `thm1_sampled_transient_bound_local_invariance`,
    `thm1_sampled_transient_bound_local_invariance_smallInit`) and
    `ContinuousLocalInvariance.lean` (`perception_closedLoop_local_invariance_of_budget`,
    `thm2_continuous_perception_transient_bound_local_invariance_of_schur`,
    `thm2_continuous_perception_transient_bound_local_invariance`,
    `thm2_continuous_perception_transient_bound_local_invariance_smallInit`,
    `autonomous_driving_scalar_objectives_joint_nonvacuity`,
    `autonomous_driving_scalar_objectives_trajectory_nonvacuity`) derive state-domain positive
    invariance (`x(t) \in \mathcal{X}_{\mathrm{tr}} \subseteq \mathcal{X}` and
    `IsIntervalPlantFlow f \mathcal{X} \mathcal{W}`) and perception-observation containment
    (`q(x_k) \in \mathcal{Q}` and `\hat p(q(x_k)) \in \mathcal{X}`) from small thresholds
    `r_I, r_w, r_u, r_p > 0` (`r_I < r_0`) without assuming `x(t) \in \mathcal{X}` or `hQ_mem` a priori.
  - **Diameter-overshoot margin (`*_local_invariance_of_schur` and `*_local_invariance`)**:
    Under the paper's initial condition `u(0) \in \mathcal{U}_c`,
    `x(0) \in \mathcal{X}_{eq} + \mathcal{B}_n(r_I)` (`main-corrected-2.tex:624, 655`), the initial
    tracking vector `\omega_0` can have norm up to
    `\mathrm{diam}(\mathcal{U}_c) + \sqrt{d_2}(\mathrm{diam}(\mathcal{X}_{eq}) + r_I)` and
    experience a transient Schur overshoot factor `r_{M_1}` (`\|M_1^k\|_2 \le r_{M_1} c_{M_1}^k`).
    Consequently, `thm1_sampled_transient_bound_local_invariance_of_schur` and
    `thm2_continuous_perception_transient_bound_local_invariance_of_schur` additionally require the
    explicit diameter-overshoot margin
    `r_{M_1}(\mathrm{diam}(\mathcal{U}_c) + \sqrt{d_2}\,\mathrm{diam}(\mathcal{X}_{eq})) / \sqrt{d_1} < r_{\mathrm{tr}}`
    (analogous to `main-corrected-2.tex:324`) as an explicit premise outside the existential
    quantifiers. In `thm1_sampled_transient_bound_local_invariance` and
    `thm2_continuous_perception_transient_bound_local_invariance`, `r_{M_1}` is instantiated with
    the constructive Perron–Frobenius bound `schurNormFactor M_1` from
    `schurNormFactor_pos_and_exists_decay`, so this overshoot margin remains a premise outside `∃`.
  - **Small-initial-error tightening (`*_local_invariance_smallInit`)**:
    When no diameter-overshoot margin is assumed (requiring only `0 < r_0 \le r_{\mathrm{tr}} < r`),
    `thm1_sampled_transient_bound_local_invariance_smallInit` and
    `thm2_continuous_perception_transient_bound_local_invariance_smallInit` tighten the initial
    condition from `u(0) \in \mathcal{U}_c, x(0) \in \mathcal{X}_{eq} + \mathcal{B}_n(r_I)`
    (`main-corrected-2.tex:624, 655`) to `\|u(0) - u^*(0)\| < r_I` and
    `\|x(0) - h(u(0), w(0))\| < r_I`.
  - **Strict training-radius margin `r_{\mathrm{tr}} < r`**: Assumption 6
    (`main-corrected-2.tex:496`) allows `r_0 \le r_{\mathrm{tr}} \le r`, whereas all six
    `*_local_invariance*` theorems tighten the upper inequality to `r_{\mathrm{tr}} < r` so that
    `\mathcal{X}_{\mathrm{tr}} = \mathcal{X}_{eq} + \mathcal{B}_n[r_{\mathrm{tr}}] \subseteq \mathcal{X}_r \subseteq \mathcal{X}`
    and there is positive margin `r_p \le r - r_{\mathrm{tr}}` ensuring that every perturbed
    perception estimate `\hat p(q(x_k))` with `e_{\mathrm{NN}} + \bar\varepsilon \le r_p` remains
    in `\mathcal{X}_r \subseteq \mathcal{X}`.
  - **Quantification of intrinsic perception error `\bar\varepsilon`**:
    In all six `*_local_invariance*` theorems, the perception map `p`, intrinsic error bound
    `\bar\varepsilon` (`IsPerceptionObservationPair X q p \bar\varepsilon`), NN approximation
    `\hat p`, and NN error `e_{\mathrm{NN}}` are universally quantified *after* `r_I, r_w, r_u, r_p > 0`
    under `e_{\mathrm{NN}} + \bar\varepsilon \le r_p`, matching the quantification of `w, w_bar` and
    `u^*, \Delta_u^*` and applying non-vacuously to both `\bar\varepsilon = 0` and nonzero
    `\bar\varepsilon > 0`.
  - The backward-compatible abstract theorems `thm1_sampled_transient_bound_of_schur`,
    `thm1_sampled_transient_bound`, and `thm2_continuous_perception_transient_bound` (which take
    trajectory/observation containment as hypotheses) remain available.
  - Across `ContinuousTracking.lean` and `ContinuousLocalInvariance.lean`, the disturbance
    differentiability and derivative-bound hypotheses in `intersample_plant_tracking_bound` and
    Theorem 2 only require `HasDerivAt w (w' s) s` and `‖w'(s)‖ ≤ w_bar` on the open interval
    `Set.Ioo 0 t` (alongside continuity of `w` on `[0, \infty)` from Assumption 2).

### 10. Scalar Objective Functions and Fréchet Gradient/Jacobian Bridges (`HasSteadyStateObjectiveGradients`)

- **Compiled source statement**: In Section 2.2 (`main-corrected-2.tex:363–444`) and Section 3
  (`main-corrected-2.tex:472–489`), the steady-state optimization problem (Eqs. (2)–(3)) is
  formulated in terms of scalar costs `\phi` and `\psi`, and Assumption 5 and the controller
  (Eq. (4)) use their gradients `\nabla\phi`, `\nabla\psi` and the steady-state Jacobian
  `H(u) = \partial_u h_u(u)`.
- **Formalization resolution**:
  - `Controller.lean` introduces `HasSteadyStateObjectiveGradients` and proves the Fréchet
    derivative chain rule `hasFDerivAt_steadyStateObjective`, the optimality/VI equivalence
    `isVariationalInequalitySol_iff_isReducedSteadyStateOptimum`, and the bridge
    `isStronglyMonotoneCostPair_of_scalarObjectives` deriving `IsStronglyMonotoneCostPair` from
    scalar objectives `\phi, \psi` and `StrongConvexOn`.
  - Both scalar-objective versions (`thm1_sampled_transient_bound_of_optimum`,
    `thm2_continuous_perception_transient_bound_of_optimum`, all `*_local_invariance*` theorems,
    `autonomous_driving_scalar_objectives_joint_nonvacuity`, and
    `autonomous_driving_scalar_objectives_trajectory_nonvacuity`) and abstract-operator versions
    (`thm1_sampled_transient_bound`, `thm2_continuous_perception_transient_bound`) are proved.

## Source & Attribution

- **Title**: *Perception-Based Sampled-Data Optimization of Dynamical Systems*
- **Author(s)**: Liliaokeawawa Cothren, Gianluca Bianchin, Sarah Dean, Emiliano Dall'Anese
- **Copyright**: Copyright © 2022 Liliaokeawawa Cothren, Gianluca Bianchin, Sarah Dean, Emiliano Dall'Anese (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.10020 (`arXiv:2211.10020v3`); arXiv eess.SY (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- `Papers/arxiv_2211_10020/Defs.lean`: Section 2 (`main-corrected-2.tex:252–361`) — plant model
  Eq. (1), Assumption 1 (`IsSteadyStateEquilibriumMap`), Assumption 2 (`IsCompactDisturbanceSignal`),
  compactness of the steady-state equilibrium manifold `\mathcal{X}_{eq}`, Jacobian operator-norm
  bound `\|\nabla_u h(u, \bar w)\| \le \ell_{h_u}`, thickened neighborhoods `\mathcal{X}_r` and
  `\mathcal{X}_{\mathrm{tr}}`, Assumption 3 (`IsPlantLyapunovFunction`), constant-input exponential
  input-to-state stability (`constant_input_iss_bound`), and Assumption 4
  (`IsPerceptionObservationPair`).
- `Papers/arxiv_2211_10020/Controller.lean`: Subsection 2.2 (`main-corrected-2.tex:363–444`) and
  Section 3 (`main-corrected-2.tex:455–537`) — equivalence of the constrained steady-state
  optimization problem Eq. (2) and reduced problem Eq. (3), scalar-objective Fréchet gradient and
  strong-convexity bridges (`HasSteadyStateObjectiveGradients`,
  `hasFDerivAt_steadyStateObjective`, `isStronglyMonotoneCostPair_of_scalarObjectives`),
  Assumption 5 (`IsStronglyMonotoneCostPair`), composite Lipschitz constant
  `\ell = \ell_u + \ell_{h_u}^2 \ell_x`, existence and uniqueness of the variational optimizer
  (`existsUnique_variationalOptimizer`), metric-projection fixed-point characterization, ideal
  controller Eq. (4), Assumption 6 (`IsTrainingSetInDomain`), compactness of
  `\mathcal{X}_{\mathrm{tr}}` and `\mathcal{Q}`, zero-order hold control (`zohControl`), and
  Algorithm 1 / Eq. (5) (`IsPerceptionClosedLoopTrajectory`).
- `Papers/arxiv_2211_10020/SampledStability.lean`: Section 4 (`main-corrected-2.tex:562–626`) and
  Appendix A Parts 1.a–1.d — sampled closed-loop system Eq. (6), sampled tracking error `z_k`,
  contraction factors `c_w` and `c_P`, system matrices `M_1, M_2, M_3` and repaired post-update
  matrices `\widetilde M_1, \widetilde M_2, \widetilde M_3`, step-size, sampling-period, and exact
  Jury Schur conditions, and intermediate Lyapunov and projected-gradient contraction inequalities
  (`part1a_preUpdate_lyapunov_decay_le`, `part1a_postUpdate_lyapunov_decay_le`,
  `part1b_state_deviation_le`, `projectedGradStep_state_sensitivity`,
  `projectedGradStep_contraction`, `part1c_control_tracking_bound`,
  `part1b_control_increment_bound`, `part1d_postUpdate_summary_bounds`).
- `Papers/arxiv_2211_10020/SampledTransient.lean`: Appendix A Part 2 and Theorem 1 (Eq. (15),
  `main-corrected-2.tex:602–626`) — vector recurrence (`part2_matrix_recurrence`,
  `vec2Le_iterated_matrix_recurrence`, `part2_omega_norm_bound`), elementary Perron–Frobenius
  Schur power-decay theorem (`exists_l2OpNorm_pow_le_of_nonneg_trace_lt_one_add_det`), Lyapunov norm
  comparability (`m1_m2_equilibrium_norm_bounds`, `m1_m2_shifted_tracking_norm_bounds`), perception
  error decomposition (`perception_state_error_bound`), and Theorem 1
  (`thm1_sampled_transient_bound_of_schur`, `thm1_sampled_transient_bound`,
  `thm1_sampled_transient_bound_of_optimum`).
- `Papers/arxiv_2211_10020/LocalInvariance.lean`: Local positive invariance and observation
  containment for Theorem 1 (`main-corrected-2.tex:602–626`) — constructive Schur factor
  (`schurNormFactor`, `l2OpNorm_pow_le_of_vec_mul_le`, `schurNormFactor_pos_and_exists_decay`),
  topological exit-time Lyapunov barrier (`local_interval_barrier`), budget invariance
  (`sampled_closedLoop_local_invariance_of_budget`), and Theorem 1 without a priori `x(t) ∈ X`
  or `hQ_mem` (`thm1_sampled_transient_bound_local_invariance_of_schur`,
  `thm1_sampled_transient_bound_local_invariance`,
  `thm1_sampled_transient_bound_local_invariance_smallInit`).
- `Papers/arxiv_2211_10020/ContinuousTracking.lean`: Section 4 Theorem 2 (Eq. (16),
  `main-corrected-2.tex:645–669`) and Section 5 (`main-corrected-2.tex:683–736`) — continuous-time
  tracking error `z(t)`, inter-sample trajectory bounds on `(0, t)`
  (`intersample_tracking_error_bound`, `intersample_plant_tracking_bound`), Theorem 2
  (`thm2_continuous_perception_transient_bound`,
  `thm2_continuous_perception_transient_bound_of_optimum`), special cases (i)–(ii)
  (`thm2_subcase_exact_state_observation`, `thm2_subcase_time_invariant_exact_observation`),
  Remark 3 (`thm2_remark_nn_uniform_approx_customization`), Section 5 autonomous driving unicycle
  kinematics, polar error coordinates and stabilizing feedback law, obstacle-free polyhedral
  workspace `\mathcal{F}_k(x_k)`, waypoint-tracking log-barrier cost `\psi_k(x)`, and concrete
  joint non-vacuity (`autonomous_driving_joint_nonvacuity`).
- `Papers/arxiv_2211_10020/ContinuousLocalInvariance.lean`: Continuous-time local positive invariance
  for Theorem 2 (`main-corrected-2.tex:645–657`) and scalar-objective joint non-vacuity on bounded
  `X, Q` — (`perception_closedLoop_local_invariance_of_budget`,
  `thm2_continuous_perception_transient_bound_local_invariance_of_schur`,
  `thm2_continuous_perception_transient_bound_local_invariance`,
  `thm2_continuous_perception_transient_bound_local_invariance_smallInit`,
  `autonomous_driving_scalar_objectives_joint_nonvacuity`,
  `autonomous_driving_scalar_objectives_trajectory_nonvacuity`).
- `Papers/arxiv_2211_10020/ErrataWitnesses.lean`: genuine-carrier counterexamples under standard
  Lean axioms for the eight minor, repairable mathematical discrepancies documented in `## Formalization Notes`.

## Fidelity Table

| Paper Item | Source Location (`main-corrected-2.tex`) | Lean Declaration (`Papers.arxiv_2211_10020.*`) | Module | Kind | Status | Notes |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Plant dynamics Eq. (1) | Lines 270–277 | `IsPlantVectorFieldLipschitzOn`, `IsPlantSolution` | `Defs.lean` | `def` | Proved | Canonical normed vector spaces |
| Assumption 1 | Lines 279–282 | `IsSteadyStateEquilibriumMap`, `IsSteadyStateEquilibriumMap.norm_sub_left_le`, `IsSteadyStateEquilibriumMap.norm_sub_right_le` | `Defs.lean` | `def` / `theorem` | Proved | Unique `C^1` steady-state map `h(u, w) = h_u(u) + h_w(w)` |
| Assumption 2 | Lines 286–292 | `IsCompactDisturbanceSignal` | `Defs.lean` | `def` | Proved | Compact `\mathcal{W}_c \subseteq \mathcal{W}` |
| Equilibrium set `\mathcal{X}_{eq}` & Jacobian bound | Lines 295–302 | `equilibriumSet`, `isCompact_equilibriumSet`, `norm_fderiv_steadyState_le`, `thickenedEquilibriumSet`, `closedThickenedEquilibriumSet` | `Defs.lean` | `def` / `theorem` | Proved | Compactness and `\|\nabla_u h\| \le \ell_{h_u}` |
| Assumption 3 & constant-input ISS | Lines 305–325 | `IsPlantLyapunovFunction`, `lyapunov_diff_ineq_interval_bound`, `lyapunov_exp_decay_bound`, `constant_input_iss_bound` | `Defs.lean` | `def` / `theorem` | Proved | `C^1` Lyapunov differential inequality and `ODE.IsClassK`; repairs omitted `\sqrt{\sigma_w}` (Note 7) |
| Assumption 4 | Lines 348–352 | `IsPerceptionObservationPair`, `perceptionNoise`, `perception_comp_generative_eq` | `Defs.lean` | `def` / `theorem` | Proved | Compactness preservation and `\|p(q(x)) - x\| \le \bar\varepsilon` |
| Steady-state optimization equivalence & scalar bridges (Eqs. (2)–(3)) | Lines 369–410 | `IsConstrainedSteadyStateOptimum`, `IsReducedSteadyStateOptimum`, `isConstrainedSteadyStateOptimum_iff_isReducedSteadyStateOptimum`, `HasSteadyStateObjectiveGradients`, `hasFDerivAt_steadyStateObjective`, `isVariationalInequalitySol_iff_isReducedSteadyStateOptimum`, `isStronglyMonotoneCostPair_of_scalarObjectives` | `Controller.lean` | `def` / `theorem` | Proved | Exact equivalence and `HasFDerivAt` / `StrongConvexOn` bridge to `grad_ϕ, grad_ψ, H` (Note 10) |
| Assumption 5 & unique optimizer | Lines 433–444 | `IsStronglyMonotoneCostPair`, `compositeLipschitzConst`, `norm_approxCompositeGrad_sub_right_le`, `norm_trueCompositeGrad_sub_le`, `existsUnique_variationalOptimizer`, `isVariationalInequalitySol_iff_metricProj_eq` | `Controller.lean` | `def` / `theorem` | Proved | Uses `GameTheory.IsStronglyMonotoneOperatorOn` and `Optimization.metricProj`; documents constant-Jacobian requirement (Note 6) |
| Ideal controller Eq. (4) | Lines 472–480 | `samplingTime`, `samplingTimeSet`, `sampledGradMap`, `projectedGradStep`, `IsIdealControllerSequence` | `Controller.lean` | `def` / `theorem` | Proved | Sampled projected-gradient recursion |
| Assumption 6 & compactness of `\mathcal{Q}` | Lines 495–497 | `IsTrainingSetInDomain`, `perceptionTrainingSet`, `isCompact_closedThickenedEquilibriumSet`, `isCompact_perceptionTrainingSet` | `Controller.lean` | `def` / `theorem` | Proved | Compactness of `\mathcal{X}_{\mathrm{tr}}` and `\mathcal{Q} = q(\mathcal{X}_{\mathrm{tr}})` |
| Algorithm 1, Eq. (5) | Lines 508–537 | `zohControl`, `zohControl_eq_of_mem_Ico`, `IsPerceptionClosedLoopTrajectory` | `Controller.lean` | `def` / `theorem` | Proved | Piecewise-smooth zero-order hold perception-in-the-loop system |
| Sampled system Eq. (6) & matrices `M_1, M_2, M_3` | Lines 562–597 | `IsIntervalPlantFlow`, `IsSampledClosedLoopSequence`, `IsPerceptionClosedLoopTrajectory.to_isSampledClosedLoopSequence`, `sampledTrackingError`, `lyapunovDecayFactor`, `projGradContractionFactor`, `stabilityMatrixM1`, `stabilityMatrixM2`, `stabilityVectorM3`, `stabilityVectorM3Paper`, `repairedStabilityMatrixM1`, `repairedStabilityMatrixM2`, `repairedStabilityVectorM3` | `SampledStability.lean` | `def` / `theorem` | Proved | Includes exact Jury Schur criteria and repaired `\widetilde M_1, \widetilde M_2, \widetilde M_3` (Notes 4, 5, 8) |
| Step-size & sampling conditions | Lines 602–608 | `SatisfiesThm1Conditions`, `lyapunovDecayFactor_lt_one_iff`, `projGradContractionFactor_mem_Ico`, `trace_lt_one_add_det_stabilityMatrixM1_iff`, `trace_lt_one_add_det_repairedStabilityMatrixM1_iff` | `SampledStability.lean` | `def` / `theorem` | Proved | `c_w < 1`, `c_P \in [0, 1)`, and Jury small-gain condition |
| Appendix A Parts 1.a–1.d | Lines 758–851 | `part1a_preUpdate_lyapunov_decay_le`, `part1a_postUpdate_lyapunov_decay_le`, `part1b_state_deviation_le`, `projectedGradStep_state_sensitivity`, `projectedGradStep_contraction`, `part1c_control_tracking_bound`, `part1b_control_increment_bound`, `part1d_postUpdate_summary_bounds` | `SampledStability.lean` | `theorem` | Proved | Full ODE-level step-by-step derivation (Note 5 repaired) |
| Appendix A Part 2 & Theorem 1 | Lines 602–626, 855–963 | `part2_matrix_recurrence`, `vec2Le_iterated_matrix_recurrence`, `exists_l2OpNorm_pow_le_of_nonneg_trace_lt_one_add_det`, `part2_omega_norm_bound`, `m1_m2_equilibrium_norm_bounds`, `m1_m2_shifted_tracking_norm_bounds`, `perception_state_error_bound`, `thm1_sampled_transient_bound_of_schur`, `thm1_sampled_transient_bound`, `thm1_sampled_transient_bound_of_optimum` | `SampledTransient.lean` | `theorem` | Proved | End-to-end from `IsSampledClosedLoopSequence` and scalar objectives (Notes 1–10) |
| Theorem 1 local positive invariance | Lines 602–626 | `schurNormFactor`, `schurNormFactor_pos_and_exists_decay`, `local_interval_barrier`, `sampled_closedLoop_local_invariance_of_budget`, `thm1_sampled_transient_bound_local_invariance_of_schur`, `thm1_sampled_transient_bound_local_invariance`, `thm1_sampled_transient_bound_local_invariance_smallInit` | `LocalInvariance.lean` | `def` / `theorem` | Proved | Derives `x_k \in X`, `IsIntervalPlantFlow f X W`, and `q(x_k) \in Q, \hat p(q(x_k)) \in X`; `*_of_schur` / `thm1_*_local_invariance` use diameter-overshoot margin; `*_smallInit` tightens initial deviations (Note 9) |
| Theorem 2, sub-cases & Remark 3 | Lines 645–669 | `continuousTrackingError`, `intersample_tracking_error_bound`, `intersample_plant_tracking_bound`, `thm2_continuous_perception_transient_bound`, `thm2_continuous_perception_transient_bound_of_optimum`, `thm2_subcase_exact_state_observation`, `thm2_subcase_time_invariant_exact_observation`, `thm2_remark_nn_uniform_approx_customization` | `ContinuousTracking.lean` | `def` / `theorem` | Proved | Uses `Set.Ioo 0 t` disturbance regularity, `ODE.IsClassKL`/`IsClassKInf`, and scalar-objective bridge (Notes 1–10) |
| Theorem 2 local positive invariance & scalar-objective non-vacuity | Lines 645–657, 683–736 | `perception_closedLoop_local_invariance_of_budget`, `thm2_continuous_perception_transient_bound_local_invariance_of_schur`, `thm2_continuous_perception_transient_bound_local_invariance`, `thm2_continuous_perception_transient_bound_local_invariance_smallInit`, `autonomous_driving_scalar_objectives_joint_nonvacuity`, `autonomous_driving_scalar_objectives_trajectory_nonvacuity` | `ContinuousLocalInvariance.lean` | `theorem` | Proved | Derives `x(s) \in X` and `q(x_k) \in Q, \hat p(q(x_k)) \in X`; `*_of_schur` / `thm2_*_local_invariance` use diameter-overshoot margin; `*_smallInit` tightens initial deviations; joint and trajectory non-vacuity on bounded `X, Q` (Note 9) |
| Section 5 Autonomous Driving & Joint Non-Vacuity | Lines 683–736 | `unicycleVectorField`, `polarErrorVectorField`, `unicycleStabilizingForwardVel`, `unicycleStabilizingAngularVel`, `closedLoopPolarErrorField`, `polarErrorVectorField_stabilizing_eq`, `polarLyapunov_deriv_le_neg_two_kappa_cos_sq`, `freeWorkspace`, `convex_freeWorkspace`, `isClosed_freeWorkspace`, `waypointBarrierCost`, `waypointBarrierGrad`, `isStronglyMonotoneOperatorOn_waypointBarrierGrad`, `autonomous_driving_joint_nonvacuity` | `ContinuousTracking.lean` | `def` / `theorem` | Proved | Concrete 2D/3D vehicle kinematics, log-barrier cost, and joint non-vacuity including small-gain |
| Source discrepancy counterexamples | `main-corrected-2.tex` (see `## Formalization Notes`) | `erratum_thm1_literal_k_zero_counterexample`, `erratum_geometric_series_factor_counterexample`, `erratum_m1m2Bounds_unshifted_counterexample`, `erratum_M1_schur_large_coupling_counterexample`, `erratum_part1a_postUpdate_counterexample`, `erratum_compositeGrad_lipschitz_nonlinear_counterexample`, `erratum_sigma_w_sqrt_dropped_counterexample`, `erratum_M3_paper_vanishes_counterexample` | `ErrataWitnesses.lean` | `theorem` | Proved | Genuine-carrier counterexamples for Notes 1–8 under standard Lean axioms |

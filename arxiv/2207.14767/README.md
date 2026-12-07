# Formalization of `arXiv:2207.14767`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All items below refer to Jaap Eising, Shenyu Liu, Sonia Martínez, and Jorge Cortés, *Using data informativity for online stabilization of unknown switched linear systems*, **`arXiv:2207.14767v2` (2022-09-12)** (`root.tex`). Each statement discrepancy is accompanied by a machine-checked counterexample on genuine domain carriers under the paper's standing assumptions and a sharp amended theorem in `namespace Papers.arxiv_2207_14767` (proved using only standard Lean axioms).

---

### 1. Theorem 3.2: Strict vs. Non-Strict Uniform Stabilization in the LMI Equivalence

- **Location in `arXiv:2207.14767v2` (`root.tex`)**: Section 3.1, Definition 3.1 (eq. (3)) and Theorem 3.2 (eq. (5)).
- **Note**: Theorem 3.2 states an equivalence between non-strict data informativity for uniform stabilization with decay rate $\lambda \in (0, 1)$ ($(A + B K)^\top P (A + B K) \preceq \lambda P$ for all $(A, B) \in \Sigma(U_-, X)$, eq. (3)) and feasibility of the non-strict LMI (5) (`commonKLMI X_plus X_minus U_minus lam Q L ≥ 0` with `Q.PosDef`). Because the bottom-right block of eq. (5) is $Q \succ 0$ and the top-left block has $\lambda Q \succ 0$, any feasible pair $(Q, L)$ with $\lambda > 0$ forces the strict matrix inequality $\lambda P - (A + B K)^\top P (A + B K) \succ 0$ for all $(A, B) \in \Sigma(U_-, X)$. Consequently, when equality holds ($(A + B K)^\top P (A + B K) = \lambda P$), no $Q \succ 0$ and $L$ can satisfy eq. (5).
- **Formalization & Counterexample**:
  - `isStrictlyInformative_of_commonKLMI` and `isInformative_of_commonKLMI` prove that feasibility of `commonKLMI` (with `0 < lam`) implies both strict and non-strict informativity.
  - `exists_commonKLMI_of_isStrictlyInformative` and `isStrictlyInformative_iff_exists_commonKLMI` establish the exact equivalence for `IsStrictlyInformativeForUniformStabilization` when `(consistentSystems X_plus X_minus U_minus).Nonempty` and `0 < lam`.
  - `isInformative_not_exists_commonKLMI_counterexample` constructs a controllable 1D system from a contiguous trajectory `X = [1, 1/2]` ($n = 1, m = 1, T = 1$, `U_- = [0]`, $\lambda = 1/4$) that satisfies Definition 3.1 yet admits no `Q.PosDef` and `L` satisfying `0 ≤ commonKLMI`.

---

### 2. Corollary 3.6: Mode Identification Horizon $n + m + 1$ vs. $n + m$ When $x(0) = 0$

- **Location in `arXiv:2207.14767v2` (`root.tex`)**: Section 3.2, Algorithm 1 (Steps 1–5) and Corollary 3.6.
- **Note**: Corollary 3.6 states that under Assumptions 1 and 2, the online data collected by Algorithm 1 are informative for mode detection after at most $n + m$ time steps. At $t = 0$, however, the online input buffer $U_-^{\mathrm{on}}$ is empty (`[]`), so Step 1 of Algorithm 1 branches to Step 5 ($u(0) = 0$). When the initial state is $x(0) = 0$, the first data column $[x(0); u(0)] = [0; 0]$ is zero and yields $x(1) = 0$, leaving $\mathrm{rank}[X_-^{\mathrm{on}}; U_-^{\mathrm{on}}] = 0$ after 1 step; reaching full row rank $n + m$ can therefore require $n + m + 1$ steps when $x(0) = 0$ (while $n + m$ steps suffice whenever $x(0) \neq 0$).
- **Formalization & Counterexample**:
  - `isInformativeForModeDetection_after_at_most_n_add_m_add_one` proves finite-time mode identification in at most `n + m + 1` steps for all initial states `x(0)`.
  - `isInformativeForModeDetection_after_at_most_n_add_m_of_ne_zero` proves the `n + m` bound whenever `x(0) ≠ 0`.
  - `modeDetection_x0_zero_counterexample` constructs a 1D two-mode system ($n = 1, m = 1, p = 2$) with contiguous initialization trajectories satisfying Assumptions 1 and 2 and initialized at `x(0) = 0`, where at `t = n + m = 2` the online data remain compatible with both modes (`¬ IsInformativeForModeDetection`), whereas unique identification occurs at `t = n + m + 1 = 3`.

---

### 3. Assumption 3 and Discrete Timers: ADT Parameter Bound $1 \le \tau$ and AAT Timer Range $[0, T_0]$

- **Location in `arXiv:2207.14767v2` (`root.tex`)**: Section 4, Assumption 3 (eqs. (8)–(9)) and Theorem 4.1 (eqs. (12)–(14)).
- **Note**: Proofs are omitted from `arXiv:2207.14767v2` (`root.tex`), and the formalization constructs explicit discrete average dwell-time (ADT) and average activation-time (AAT) timers (`IsADTTimer` and `IsAATTimer`) to prove Theorem 4.1. Two subtle points arise in Assumption 3 and these timer bounds:
  1. In `root.tex`, Assumption 3(ii) (eq. (8)) writes "There exists $\tau$ and $N_0 \ge 1$" without imposing any lower bound on $\tau$ (neither $\tau > 0$ nor $\tau \ge 1$), even though Theorem 4.1 divides by $\tau$ in eqs. (12) and (14). Moreover, for a discrete ADT timer $\tau_d : \mathbb{N} \to [0, N_0]$ satisfying the trigger-step update $\tau_d(t + 1) = \tau_d(t) + 1/\tau - 1$ to stay bounded in $[0, N_0]$, we need $\tau \ge 1$ so that $1/\tau - 1 \le 0$. When $0 < \tau < 1$, any trajectory satisfying the jump relation diverges to $+\infty$ and cannot remain bounded in $[0, N_0]$.
  2. Under the AAT condition $M(t_a, t_b) \le T_0 + \eta(t_b - t_a)$ (Assumption 3(iii), eq. (9), with $T_0 \ge 0$ and $\eta \in [0, 1]$), the natural invariant range of the discrete AAT timer $\tau_a$ is $[0, T_0]$ (not $[0, N_0]$). When $T_0 > N_0$, no $[0, N_0]$-valued AAT timer exists in general.
- **Formalization & Counterexamples**:
  - `HasADT` includes `1 ≤ τ`, `exists_adt_timer` constructs `IsADTTimer` taking values in `[0, N₀]`, and `exists_aat_timer` constructs `IsAATTimer` taking values in `[0, T₀]`.
  - `adtTimer_tau_lt_one_counterexample` proves that under the raw ADT inequality `HasADTRaw` with `τ = 1/2`, no `[0, N₀]`-bounded `IsADTTimer` exists.
  - `aatTimer_range_N0_counterexample` proves that when `N₀ = 1` and `T₀ = 2`, no AAT timer taking values in `[0, N₀]` exists.

---

### 4. Algorithm 2: Online State Window Reset $X^{\mathrm{on}} \gets x(t + 1)$ vs. $X^{\mathrm{on}} \gets x(t)$

- **Location in `arXiv:2207.14767v2` (`root.tex`)**: Section 3.3, Algorithm 2 (stabilization-phase trigger reset).
- **Note**: When the stabilization-phase Lyapunov decrease check fails at step $t$ ($x(t + 1)^\top P_{\sigma_d} x(t + 1) > \lambda x(t)^\top P_{\sigma_d} x(t)$), the algorithm increments $t \gets t + 1$ and enters mode detection at time $t + 1$, where the current state is $x(t + 1)$. Algorithm 2 resets $X^{\mathrm{on}} \gets x(t)$ rather than $X^{\mathrm{on}} \gets x(t + 1)$, which pairs the pre-trigger state $x(t)$ directly with the post-detection-step state $x(t + 2)$ (skipping $x(t + 1)$) and yields an online transition inconsistent with every mode.
- **Formalization & Counterexample**:
  - `IsClosedLoopTrajectory` resets the online window at `mdPhaseStart isMD (t + 1) = t + 1` (`x(t + 1)`), so every online transition recorded during the new mode-detection phase is generated by the active plant mode under `HasNoMDModeSwitch`.
  - `alg2_reset_xt_counterexample` constructs a controllable 1D two-mode system satisfying Assumptions 1 and 2 in which a switch triggers at $t = 0$: resetting the online state matrix to $[x(0)]$ produces $[x(0), x(2)] = [1, 4]$, which is incompatible with every mode (`∀ i, ¬ AreCompatibleData`), whereas resetting to $[x(1)]$ produces $[x(1), x(2)] = [2, 4]$, which uniquely identifies the post-switch mode (`IsInformativeForModeDetection`).

---

### 5. Theorem 4.1: $\lambda \le \lambda_u$ Hypothesis and Trigger-Step Stale-Gain Jump Bound

- **Location in `arXiv:2207.14767v2` (`root.tex`)**: Section 4, Theorem 4.1 (eqs. (10)–(14)).
- **Note**:
  1. Theorem 4.1 only requires $\lambda_u > 0$ in eq. (10), permitting $\lambda_u < \lambda$. However, when $\lambda_u < \lambda$, the timer weight $U(\tau_d, \tau_a) = (\mu / \lambda)^{\tau_d} (\lambda_u / \lambda)^{\tau_a}$ decreases with $\tau_a$, the stability rate $a$ in eq. (14a) can violate $a \in (\lambda, 1)$, and the mode-detection amplification factor $(a / \lambda_u) U(\xi(t))$ can exceed $b$ in eq. (14b), breaking the estimate (13). Adding $\lambda \le \lambda_u$ ensures $a \in (\lambda, 1)$ and keeps mode-detection amplification bounded by $b$.
  2. At a stabilization trigger step $t$ (`isMD t = false`, `isMD (t + 1) = true`), the controller is still in the stabilization phase at time $t$ (Algorithm 2), so it applies the stale feedback control $u(t) = K_{\sigma_d(t)} x(t)$ to the switched plant $(A_{\sigma(t)}, B_{\sigma(t)})$ before entering mode detection at $t + 1$. Consequently $x(t + 1) = (A_{\sigma(t)} + B_{\sigma(t)} K_{\sigma_d(t)}) x(t)$, whereas the static matrix ratio $\mu := \max_{i, j} \|P_i P_j^{-1}\|$ (`modeJumpFactor P`, eq. (11)) alone does not bound $x(t + 1)^\top P_{\sigma_d(t + 1)} x(t + 1)$ in terms of $x(t)^\top P_{\sigma_d(t)} x(t)$ (even when $P_0 = P_1 = I$, so $\mu = 1$).
- **Formalization & Counterexamples**:
  - `stability_guarantee_closed_loop_repaired` includes `lam ≤ lam_u` and defines `effectiveJumpFactor A B K P = max (modeJumpFactor P) (triggerJumpFactor A B K P)` to bound both static mode-switch ratios and stale-gain trigger steps; `stability_guarantee_closed_loop_of_trigger_le` specializes directly to `μ = modeJumpFactor P` whenever `triggerJumpFactor A B K P ≤ modeJumpFactor P`.
  - `stability_lam_u_lt_lam_counterexample` constructs a controllable, uniformly stabilizable 1D two-mode closed-loop system ($(A_0, B_0) = (0, 1)$, $(A_1, B_1) = (0, 2)$, $K = 0$, $P = I$, $\lambda = 1/2$, $\lambda_u = 1/64$, $k = 4$, $u_{\max} = 1$, $N_0 = 1$, $\tau = 2$, $T_0 = 2$, $\eta = 1/2$, $x(0) = 0$) satisfying Assumptions 1, 2, and 3, eq. (10), eq. (12), and `IsClosedLoopTrajectory` ($\mu = 1$), where both $a \in (\lambda, 1)$ ($a = 1/8 < 1/2$) and eq. (13) at $t = 2$ fail.
  - `stability_trigger_step_counterexample` constructs a controllable, uniformly stabilizable 1D two-mode closed-loop system ($(A_0, B_0) = (1, 1/2000)$, $(A_1, B_1) = (1, 1)$, $K_0 = -2000$, $K_1 = -1$, $P_0 = P_1 = I$, $\lambda = 1/4$, $\lambda_u = 4$, $k = 2$, $u_{\max} = 1$, $N_0 = 2$, $\tau = 4$, $T_0 = 4$, $\eta = 1/8$, $x(0) = 10$) satisfying Assumptions 1, 2, and 3, $\lambda \le \lambda_u$, eq. (10), eq. (12), and `IsClosedLoopTrajectory` with $\mu = \mathrm{modeJumpFactor}(P) = 1$, where the stale feedback gain $K_0$ at trigger step $t = 2$ violates eq. (13) at $t = 3$.

## Source & Attribution

- **Title**: *Using data informativity for online stabilization of unknown switched linear systems*
- **Author(s)**: Jaap Eising, Shenyu Liu, Sonia Martinez, Jorge Cortes
- **Copyright**: Copyright © 2022 Jaap Eising, Shenyu Liu, Sonia Martinez, Jorge Cortes (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.14767 (`arXiv:2207.14767v2`, 2022-09-12; originally submitted 2022-07-29); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

- **Exact Source Version**: `arXiv:2207.14767v2` (2022-09-12), verified against `root.tex` through `\end{document}` (Section 5 consists solely of numerical simulation plots on a benchmark 5-mode system ($n = 5, m = 3, p = 5$) with no additional theorems, propositions, lemmas, or corollaries; Section 6 contains conclusions).

## Module Architecture

| Module | Paper Section(s) | Core Mathematical Content |
|:--- |:--- |:--- |
| `Papers/arxiv_2207_14767.lean` | All | Root umbrella re-exporting all seven paper modules |
| `Papers/arxiv_2207_14767/Informativity.lean` | Section 3.1 | Consistent system set $\Sigma(U_-, X)$, uniform stabilization informativity, block LMI (Theorem 3.2), sharpness counterexample, Assumption 1 |
| `Papers/arxiv_2207_14767/Timers.lean` | Section 4 | Alternating phase schedules, ADT/AAT switching assumptions (Assumption 3), discrete timers $\tau_d, \tau_a$, shifted trigger sets |
| `Papers/arxiv_2207_14767/ModeDetection.lean` | Section 3.2 | Data compatibility (Lemma 3.4), Assumption 2, experiment-design kernel lemma, Algorithm 1, Corollary 3.6 |
| `Papers/arxiv_2207_14767/ClosedLoop.lean` | Section 3.3 | Closed-loop switched feedback trajectories (Algorithm 2, Remark 3.7), mode-detection duration bound, alternating schedule bridge, prefix-constant trajectory construction, online reset counterexample |
| `Papers/arxiv_2207_14767/LyapunovBounds.lean` | Section 4 | Mode-detection LMI (eq. (10)) and quadratic growth, mode-switching and trigger-step jump factors (eq. (11)), extremal eigenvalue bounds |
| `Papers/arxiv_2207_14767/Stability.lean` | Sections 2 & 4 | Noncausal mode signal $\sigma_d$, extended Lyapunov function $W = U V$, three-case dissipation inequality, discrete comparison, Theorem 4.1, Problem 1 |
| `Papers/arxiv_2207_14767/Counterexamples.lean` | Section 4 | Closed-loop counterexamples for Theorem 4.1 (`stability_lam_u_lt_lam_counterexample`, `stability_trigger_step_counterexample`) and joint 2D `Fin 2` non-vacuity witness |

## Paper-to-Lean Correspondence

| Paper Reference (`arXiv:2207.14767v2`) | Lean Declaration (`namespace Papers.arxiv_2207_14767`) |
|:--- |:--- |
| Problem 1 (eq. (2)) | `SatisfiesISSEstimate`, `solves_online_switched_controller_problem`, `satisfiesISSEstimate_of_closedLoop` |
| Data slices $X_-, X_+$ & consistent set $\Sigma(U_-, X)$ (Section 3.1) | `trajXMinus`, `trajXPlus`, `consistentSystems`, `mem_consistentSystems_traj_iff` |
| Definition 3.1 (eqs. (3)–(4)) | `IsInformativeForUniformStabilization`, `IsStrictlyInformativeForUniformStabilization`, `uniformStabilization_decay` |
| LMI (eq. (5)) & Theorem 3.2 | `commonKLMI`, `isStrictlyInformative_of_commonKLMI`, `isInformative_of_commonKLMI`, `exists_commonKLMI_of_isStrictlyInformative`, `isStrictlyInformative_iff_exists_commonKLMI` |
| Assumption 1 | `IsModeDataInformative`, `IsModeDataInformative.exists_gains` |
| Definition 3.3 & Lemma 3.4 (eq. (6)) | `AreCompatibleData`, `areCompatibleData_iff_ker_le` |
| Assumption 2 | `HasControllableIncompatibleInit`, `IsConsistentModeInit` |
| Definition 3.5 (Informativity for mode detection) | `IsInformativeForModeDetection` |
| Experiment design & rank increment (Section 3.2) | `exists_ker_snd_ne_zero_of_isControllable`, `rank_fromCols_replicateCol_eq_add_one`, `isInformativeForModeDetection_of_rank_eq` |
| Algorithm 1 | `onlineXMinus`, `onlineXPlus`, `onlineUMinus`, `IsModeDetectionInput`, `isModeDetectionInput_iff_of_rank_lt`, `matchingModes`, `IsModeDetectionTrajectory`, `exists_modeDetectionTrajectory` |
| Corollary 3.6 | `isInformativeForModeDetection_after_at_most_n_add_m_add_one`, `isInformativeForModeDetection_after_at_most_n_add_m_of_ne_zero` |
| Remark 3.7 (eq. (7)) | `IsClosedLoopTrajectory.decay_of_stab_stay`, `IsClosedLoopTrajectory.stay_stab_of_mode_eq` |
| Algorithm 2 | `mdPhaseStart`, `IsStabilizationTrigger`, `IsClosedLoopTrajectory`, `IsClosedLoopTrajectory.md_duration_le_n_add_m_add_one`, `IsClosedLoopTrajectory.isAlternatingSchedule`, `exists_closedLoopTrajectory_of_const`, `exists_closedLoopTrajectory_of_prefix_const` |
| Assumption 3 (eqs. (8)–(9)) | `HasNoMDModeSwitch`, `IsAlternatingSchedule`, `IsClosedLoopTrajectory.isAlternatingSchedule`, `HasADT`, `HasAAT` |
| Discrete ADT/AAT timers supporting Theorem 4.1 | `IsADTTimer`, `IsAATTimer`, `exists_adt_timer`, `exists_aat_timer`, `shiftedTriggerSet_hasADT` |
| LMI (eq. (10)) & quadratic growth | `mdLMI`, `md_quad_le_of_mdLMI`, `exists_mdLMI_feasible` |
| Jump factor (eq. (11)) & eigenvalue bounds (Section 4) | `modeJumpFactor`, `quad_le_modeJumpFactor_mul`, `triggerJumpFactor`, `quad_trigger_le_triggerJumpFactor_mul`, `effectiveJumpFactor`, `minEigenvalue`, `maxEigenvalue` |
| Extended Lyapunov analysis for Theorem 4.1 | `noncausalCtrlMode`, `noncausalCtrlMode_eq_of_isMD_step`, `noncausalCtrlMode_mode_eq`, `timerWeight`, `timerWeight_bounds`, `extendedLyap`, `uniform_one_step_inequality_W`, `discrete_comparison_linear` |
| Theorem 4.1 (eqs. (12)–(14)) | `stabilityRate`, `stabilityOffset`, `HasStabilityRateCondition`, `exists_stabilityRateCondition_feasible`, `stability_guarantee_closed_loop_repaired`, `stability_guarantee_closed_loop_of_trigger_le` |

## Non-Vacuity & Sharpness Witnesses

- `exists_commonKLMI_witness_fin_two`: concrete 2D two-mode witness from contiguous initialization trajectories with unidentifiable single-mode dynamics satisfying `commonKLMI` feasibility and strict uniform stabilization.
- `exists_alternating_adt_aat_witness`: concrete infinite alternating schedule satisfying `HasADT` and `HasAAT` with explicit discrete timers.
- `modeDetection_witness_fin_two`: concrete 2D two-mode witness from contiguous initialization trajectories satisfying `IsModeDataInformative`, `HasControllableIncompatibleInit`, and `IsConsistentModeInit` where Algorithm 1 identifies the active mode in finite time.
- `exists_closedLoop_stability_witness_fin_two`: end-to-end 2D ($n = 2, m = 1, p = 2$) closed-loop trajectory witness with contiguous unidentifiable initialization trajectories, open-loop-unstable modes, nonzero feedback gain, distinct Lyapunov matrices (`modeJumpFactor P = 2 > 1`), and infinitely many plant mode switches satisfying all hypotheses of both `stability_guarantee_closed_loop_repaired` and `stability_guarantee_closed_loop_of_trigger_le`.

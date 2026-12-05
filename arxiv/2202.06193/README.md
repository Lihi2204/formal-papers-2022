# Online Scheduling of Transmission and Processing for AoI Minimization with Edge Computing (`arXiv:2202.06193v1`)

Lean 4 formalization of Jianhang Zhu and Jie Gong, *Online Scheduling of Transmission and Processing for AoI Minimization with Edge Computing* (`arXiv:2202.06193v1`), verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following notes document two minor statement discrepancies in Jianhang Zhu and Jie Gong, *Online Scheduling of Transmission and Processing for AoI Minimization with Edge Computing* (`arXiv:2202.06193v1`, `conference.tex`), together with their repairs and compiling Lean 4 counterexamples in `Papers/arxiv_2202_06193/ErrataExamples.lean`.

### 1. Extraneous `+ C` Term in the Long-Wait Threshold Fixed-Point Equation

- **Source location**: Section 3.1, Lemma 1, Eq. (13) (`conference.tex`, lines 153–162).
- **Note**: Eq. (12) defines the optimal long-wait policy by
  $$h(T_{k-1}, C_{k-1}) = \max\{C_{k-1}, \beta - T_{k-1}\},$$
  so the inter-generation cycle duration is $T + h(T, C) = \max\{T + C, \beta\}$ (consistent with the unnumbered display on line 165, $t_k - t_{k-1} = \max\{\beta, T_{k-1} + C_{k-1}\}$). However, Eq. (13) writes
  $$\mathbb{E}[T + C + h(T, C)] = \frac{\mathbb{E}[(T + C + h(T, C))^2]}{2\beta},$$
  which adds an extraneous $+ C$ inside both expectations (yielding $\max\{T + 2C, \beta + C\}$ instead of $\max\{T + C, \beta\}$). In addition, the standing assumption $\mathbb{E}[T] + \mathbb{E}[C] \ge 0$ in Lemma 1 requires strict positivity $\mathbb{E}[T + C] > 0$ (as stated in Section 2.1, line 97) and finite second moment $\mathbb{E}[(T + C)^2] < \infty$ so that a positive threshold $\beta > 0$ exists and the objective is finite.
- **Counterexample**: Take deterministic service durations $T \equiv 1$ and $C \equiv 2$ on the one-point probability space `Measure.dirac ()`. The true optimal long-wait threshold is $\beta^* = 3/2$, for which $\mathbb{E}[T + h(T, C)] = 3 = 9 / (2 \cdot (3/2)) = \mathbb{E}[(T + h(T, C))^2] / (2\beta^*)$, whereas Eq. (13) evaluates to $5 \ne 25 / 3$ (`Papers.arxiv_2202_06193.errata_eq_optimalbeta_counterexample`).
- **Repair formalized**: `Papers.arxiv_2202_06193.optimal_longWait_fixedPoint` proves that for $0 \le T, C$ a.s. with $0 < \mathbb{E}[T + C]$ and $\mathbb{E}[(T + C)^2] < \infty$, the unique positive threshold $\beta^* = \mathrm{renewalAoIThreshold}\ \mu\ (T + C)$ satisfies
  $$\mathbb{E}[T + h^*(T, C)] = \frac{\mathbb{E}[(T + h^*(T, C))^2]}{2\beta^*}.$$

### 2. Finite-$\lambda$ vs. Asymptotic Buffer-Emptying in the Large-Threshold PAoI-T Lemma

- **Source location**: Section 3.2, Lemma 2, Eq. (21) (`conference.tex`, lines 213–222).
- **Note**: The proof of Lemma 2 (line 221) asserts that for sufficiently large finite $\lambda$, "$P[W_k > T_{k-1} + C_{k-1}] = 1$ and $P[D_k = 0] = 1$ for any distribution of $T_{k-1}, C_{k-1}$," yielding $\Delta_p = \frac{1}{2}(\lambda + \mathbb{E}[T] + \mathbb{E}[C])$. For unbounded service-time distributions such as the exponential distributions used in Section 4, $\mathbb{P}(T_{k-1} + C_{k-1} > s) > 0$ for every finite $s \ge 0$, so $P[D_k = 0] < 1$ for every finite $\lambda$ and the linear relation holds asymptotically as $\lambda \to \infty$ rather than with exact equality at a finite $\lambda$.
- **Counterexample**: Under `expMeasure 1`, every threshold $s \ge 0$ satisfies $\mathbb{P}(X > s) = e^{-s} > 0$ (`Papers.arxiv_2202_06193.errata_lemma2_exp_tail_pos`).
- **Repair formalized**: `Papers.arxiv_2202_06193.paoiThreshold_largeThreshold_regime` proves that under bounded support ($C_{k-1} \le M$ a.s. and $T_{k-1} + C_{k-1} \le M$) and $D_{k-1} = 0$, every finite threshold $\lambda > 2M + \mathbb{E}[T] + \mathbb{E}[C]$ strictly prevents during-service dispatch on $[c_{k-1}, c_{k-1} + C_{k-1})$ and yields post-delivery waiting time $W_k = \lambda - T_{k-1} - \mathbb{E}[T] - \mathbb{E}[C] > T_{k-1} + C_{k-1}$; `Papers.arxiv_2202_06193.paoiThreshold_largeThreshold_avgAoI` takes $W_1 = \lambda - T_0 - \mathbb{E}[T] - \mathbb{E}[C]$ and $D_1 = 0$ a.s. as hypotheses (with $\lambda > \mathbb{E}[T] + \mathbb{E}[C]$) and proves that the stationary AoI equals $\frac{1}{2}(\lambda + \mathbb{E}[T] + \mathbb{E}[C])$.

## Source & Attribution

- **Title**: *Online Scheduling of Transmission and Processing for AoI Minimization with Edge Computing*
- **Author(s)**: Jianhang Zhu, Jie Gong
- **Copyright**: Copyright © 2022 Jianhang Zhu, Jie Gong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.06193 (`arXiv:2202.06193v1`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized results compile under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms:

- **Formalized mathematical content (Sections 1–4)**:
  - Section 1 motivating periodic schedule example comparing the zero-wait long-wait policy (asymptotic average AoI $9/2$) and continuous transmission (asymptotic average AoI $4$).
  - Section 2 two-hop generate-at-will tandem queue dynamics ($t_k$, $a_k$, $c_k$, $d_k$, $D_k$), the one-bit server feedback buffer occupancy invariant ($k - l - 1$ queued packets), continuous-time AoI sawtooth integral decomposition into trapezoid areas $Q_k$, expectation factorization under independence, stationary AoI objective reformulation, and asymptotic time-average AoI equivalence.
  - Section 3.1 stationary deterministic policy taxonomy $(f, g, h)$, long-wait constraint $t_k \ge c_{k-1} + C_{k-1}$ ($D_k = 0$), and global optimality of the threshold long-wait policy $h^*(T_{k-1}, C_{k-1}) = \max\{C_{k-1}, \beta^* - T_{k-1}\}$ over both single-cycle and multi-step causal schedules.
  - Section 3.2 looser post-service-start constraint $t_k \ge c_{k-1}$, single-buffer-slot invariant (at most one packet in the buffer), conditional Peak AoI estimators $\hat{A}_k^h(t)$ and $\hat{A}_k^g(t)$, monotonicity and universal lower bound $\mathbb{E}[T] + \mathbb{E}[C]$, immediate dispatch for $\lambda \le \mathbb{E}[T] + \mathbb{E}[C]$, and asymptotic linear scaling $\Delta_p = \frac{1}{2}(\lambda + \mathbb{E}[T] + \mathbb{E}[C])$ for large thresholds $\lambda$.
  - Section 3.3 and Section 4 Peak Age Threshold policy with Postponed Plan (PAoI-TP), the postponed feasibility locus $\Omega = \{l \ge 0 \mid l + \mathbb{E}[T] \ge \mathbb{E}[C \mid C > l]\}$, the exponential service-time dichotomy ($\Omega = [0, \infty)$ when $\mathbb{E}[T] \ge \mathbb{E}[C]$, and $\Omega = \emptyset$ degrading to the long-wait policy with $\lambda^* = \beta^* + \mathbb{E}[T] + \mathbb{E}[C]$ when $\mathbb{E}[T] < \mathbb{E}[C]$), and the closed-form characterization of $\Omega$ for uniform processing times.
- **Boundary**: The 100,000-packet Monte Carlo simulation plots in Section 4 (Figures 4–8) are numerical experiments rather than mathematical theorems and are not formalized. Two minor statement discrepancies in the preprint are documented with compiling counterexamples in `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2202_06193.lean` — Root umbrella importing all modules below under `Papers.arxiv_2202_06193`.
- `Papers/arxiv_2202_06193/QueueDynamics.lean` — Two-hop tandem queue epochs, one-bit feedback buffer occupancy (`bufferOccupancy_eq_sub`), trapezoid area factorization, stationary AoI reformulation, and time-average AoI limits.
- `Papers/arxiv_2202_06193/LongWaitPolicy.lean` — Section 1 periodic suboptimality example (`4 < 9/2`), stationary deterministic policy taxonomy (`StationaryDetPolicy`), long-wait buffer-zero property, and optimal threshold long-wait policy (`optimal_longWait_fixedPoint`, `optimal_longWait_singleCycle_le`, `optimal_longWait_cesaro_le`).
- `Papers/arxiv_2202_06193/PeakAgeThreshold.lean` — Post-service-start constraint (`looserConstraint_buffer_subsingleton`), conditional PAoI estimators (`estPeakAoIHigh`, `estPeakAoILow`), immediate dispatch for small $\lambda$, and large-threshold linear AoI scaling (`paoiThreshold_largeThreshold_avgAoI`).
- `Papers/arxiv_2202_06193/PostponedPlan.lean` — Postponed feasibility set (`postponedSet`), exponential service-time dichotomy (`postponedSet_expMeasure_eq_Ici`, `postponedSet_expMeasure_eq_empty`, `postponedPolicy_expMeasure_degrades_to_longWait`), and uniform service-time characterization (`mem_postponedSet_uniformMeasure_iff`).
- `Papers/arxiv_2202_06193/ErrataExamples.lean` — Compiling counterexamples on genuine probability measures witnessing the source discrepancies in `## Formalization Notes`.

### Supporting General Theory in `PaperLib`

- `PaperLib.Probability.AgeOfInformation.ContinuousAoI` — General sawtooth AoI sample paths, inter-delivery trapezoid decomposition, and algebraic factorization.
- `PaperLib.Probability.AgeOfInformation.TailExpectation` — Conditional tail expectations $\mathbb{E}[X \mid X > s]$, threshold monotonicity, and closed-form exponential and uniform evaluations.
- `PaperLib.Probability.AgeOfInformation.RenewalThreshold` — Single-hop renewal AoI ratio, unique positive optimal threshold $\beta^*$, and single-cycle and Cesàro optimality bounds.

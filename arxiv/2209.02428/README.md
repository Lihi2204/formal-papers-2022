# Hybrid Federated Split Learning and Predictive GAN-Powered Multi-Objective Optimization (`arXiv:2209.02428v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of the system model, convergence analysis (Lemma 1, Theorem 1, and round complexity), predictive GAN-powered multi-objective optimization algorithm, and hypervolume metric from:

> Benshun Yin, Zhiyong Chen, Meixia Tao,
> *Predictive GAN-powered Multi-Objective Optimization for Hybrid Federated Split Learning*,
> `arXiv:2209.02428v1` (2022).

## Formalization Notes

Verified mathematical discrepancies in compiled source `fed_split.tex` (`arXiv:2209.02428v1`), together with exact repairs and compiling counterexamples in [`ErrataAndWitnesses.lean`](Papers/arxiv_2209_02428/ErrataAndWitnesses.lean).

### 1. Heterogeneous local iteration counts $N_k$ invalidate Theorem 1

- **Source location**: `fed_split.tex` (`arXiv:2209.02428v1`), Section 3.2 (`fed_split.tex:337–366`, eqs. `(23)`–`(24)` and Theorem 1, eq. `(27)`) and Appendix B (`fed_split.tex:678–740`, Proof of Theorem 1).
- **Note**: Theorem 1 sets $N^{\max} = \max_{k \in \mathcal{K}} N_k$ and applies the single-step descent recurrence with the same aggregate gradient step at every index $n = 1, \dots, N^{\max}$ even when worker iteration counts $N_k$ differ. When some worker $k$ freezes early ($N_k < N^{\max}$), the virtual average update $\overline{\bm{w}}_t^n - \overline{\bm{w}}_t^{n-1}$ drops that worker's gradient term from $\sum_{j} \frac{D_j}{D} \nabla F_j$, so $\mathbb{E}[\overline{\bm{w}}_t^n - \overline{\bm{w}}_t^{n-1}]$ is no longer an unbiased estimate of $-\eta \nabla F(\overline{\bm{w}}_t^{n-1})$ (creating persistent objective bias toward workers with larger $N_k$). While Lemma 1 (`lemma1_nonSplit_expectation`, `lemma1_delayed_expectation`) still holds for arbitrary heterogeneous $N_k$, Theorem 1 does not.
- **Counterexample (`erratum1_heterogeneous_steps_counterexample`)**: Take $E = \mathbb{R}$, $K = 2$, $D_0 = D_1 = 1$, $I_0 = I_1 = 1$, $F_0(w) = \frac{1}{2}(w - 1)^2$, $F_1(w) = \frac{1}{2}(w + 1)^2$ ($L = \mu = 1$, $w^\ast = 0$), heterogeneous steps $N_0 = 1, N_1 = 2$ ($N^{\max} = 2$), $\eta = 1/20$, $G = 2$, $\tau = 1$, and $W_0 = -19/59$. Then $W_0$ is a fixed point ($W_1 = W_0$), all hypotheses of Lemma 1 and Theorem 1 (with heterogeneous $N_k$) hold, yet
  $$F(W_1) - F(w^\ast) = \frac{361}{6962} > \frac{665529}{13924000} = (1 - \mu \eta)^{N^{\max}} (F(W_0) - F(w^\ast)) + \hat{\alpha}(1).$$
- **Amended formalization**: `theorem1_convergence_bound` and `theorem1_convergence_bound_tight` in [`ConvergenceTheorem.lean`](Papers/arxiv_2209_02428/ConvergenceTheorem.lean) require homogeneous local iteration counts `∀ k, N k = Nmax`.

### 2. Global gradient boundedness ($\mathbb{E}\|\nabla F_k(\bm{w})\|^2 \le G^2$ for all $\bm{w}$) is incompatible with global $\mu$-strong convexity

- **Source location**: `fed_split.tex` (`arXiv:2209.02428v1`), Section 3.1 (`fed_split.tex:317–334`, Assumption 2, eq. `(21)`, Assumption 3, eq. `(22)`, and Assumption 4).
- **Note**: Assumption 2 assumes global $\mu$-strong convexity ($\mu > 0$) of $F = \sum_{k} \frac{D_k}{D} F_k$ over the entire ambient space, while Assumption 3 assumes a uniform global bound $\mathbb{E}\|\nabla F_k(\bm{w})\|^2 \le G^2$ for all $\bm{w}$ and all $k$ (note also a typographical omission of $\nabla$ in Assumption 3's display equation `\|F_k(\bm{w})\|^2 \le G^2`). On any nontrivial real inner product space, $\mu$-strong convexity together with Assumption 4 ($\nabla F(\bm{w}^\ast) = 0$) implies $\|\nabla F(\bm{w})\| \ge \mu \|\bm{w} - \bm{w}^\ast\|$, which is unbounded as $\|\bm{w}\| \to \infty$, making Assumptions 2, 3, and 4 jointly unsatisfiable.
- **Counterexample (`erratum2_strongConvex_incompatible_with_global_grad_bound`)**: Formally proved in full generality on any `[Nontrivial E]` for any `μ > 0`, `G : ℝ`, and probability measure `ℙ` via `two_mul_strongConvex_sub_le_norm_grad_sq` and `StrongConvexOn.half_mul_norm_sub_sq_le_of_isMin`.
- **Amended formalization**: `RoundIterGradSqBound` in [`ConvergenceIteration.lean`](Papers/arxiv_2209_02428/ConvergenceIteration.lean) scopes the second-moment gradient bound `≤ G^2` specifically to the local iterates visited during each round.

### 3. One-sided $L$-smoothness (Assumption 1) does not imply $L$-Lipschitz gradients as used in Appendix B

- **Source location**: `fed_split.tex` (`arXiv:2209.02428v1`), Section 3.1 (`fed_split.tex:310–315`, Assumption 1, eq. `(20)`) and Appendix B (`fed_split.tex:708`, Proof of Theorem 1, step `(b)`).
- **Note**: Assumption 1 states only the one-sided quadratic upper bound $F_k(\bm{w}_2) - F_k(\bm{w}_1) \le \langle \nabla F_k(\bm{w}_1), \bm{w}_2 - \bm{w}_1 \rangle + \frac{L}{2}\|\bm{w}_2 - \bm{w}_1\|^2$ without assuming convexity of each individual $F_k$ (only the weighted aggregate $F$ is assumed $\mu$-strongly convex in Assumption 2). Appendix B, step `(b)`, then invokes $\|\nabla F_k(\bm{w}_2) - \nabla F_k(\bm{w}_1)\| \le L \|\bm{w}_2 - \bm{w}_1\|$, which is false in general for nonconvex one-sided $L$-smooth functions (where negative curvature can be arbitrarily large).
- **Counterexample (`erratum3_oneSided_smoothness_not_gradLipschitz`)**: Take $E = \mathbb{R}$, $K = 10$, $D_k = 1$, $L = 2$, $\mu = 1$, $F_0(w) = -4 w^2$, and $F_k(w) = w^2$ for $1 \le k \le 9$. Every $F_k$ satisfies Assumption 1 with $L = 2$, and $F(w) = \frac{1}{2} w^2$ is $1$-strongly convex with $\nabla F(0) = 0$, yet $|\nabla F_0(1) - \nabla F_0(0)| = 8 > 2 = L |1 - 0|$.
- **Amended formalization**: [`ConvergenceIteration.lean`](Papers/arxiv_2209_02428/ConvergenceIteration.lean) and [`ConvergenceTheorem.lean`](Papers/arxiv_2209_02428/ConvergenceTheorem.lean) formalize Assumption 1 using the standard two-sided gradient Lipschitz smoothness predicate `TauCeti.HasLipschitzGrad L (F k) (gradF k)`.

### 4. Boundary contraction rate $\rho \in (0, 1)$ and Section 3.3 round-complexity formula

- **Source location**: `fed_split.tex` (`arXiv:2209.02428v1`), Section 3.2 (`fed_split.tex:357–366`, Theorem 1, eq. `(27)`) and Section 3.3 (`fed_split.tex:368–378`, `Discussion`, eqs. `(28)`–`(29)`).
- **Note**:
  1. Theorem 1 claims $\rho = 1 - \mu \eta \in (0, 1)$ whenever $\eta \le 1/L$; however, when $\mu = L$ (for example $F_k(w) = \frac{1}{2}w^2$, $\mu = L = 1$) and $\eta = 1/L = 1$, $\rho = 0 \notin (0, 1)$. (Theorem 1's convergence inequality itself still holds at $\rho = 0$ with $0^0 = 1$, while Section 3.3's $\log_\rho$ requires $\rho \in (0, 1)$.)
  2. In Section 3.3, $\hat{\alpha} = \hat{\alpha}(\tau)$ increases with $\tau$, so solving $\rho^{N^{\max}\tau} \mathbb{E}[F(\bm{W}_0) - F(\bm{w}^\ast)] + \hat{\alpha} \le \varepsilon$ as $\tau \ge \log_\rho(\phi)/N^{\max}$ treats $\hat{\alpha}$ as independent of $\tau$ and implicitly requires $\varepsilon > \hat{\alpha}_\infty$ (the geometric infinite-horizon limit). If $\varepsilon \le \hat{\alpha}_\infty$, the Theorem 1 upper bound cannot reach $\varepsilon$ for large $\tau$.
- **Counterexamples (`erratum4_boundary_rho_zero`, `erratum4_roundComplexity_infeasible_below_alphaInf`)**: Construct both the $\mu = L = 1, \eta = 1$ boundary witness ($\rho = 0$) and an explicit system ($K = 1, N_0 = 2, \mu = 1/2, L = 1, \eta = 1/2, G = 1, \varepsilon = 1/2$) where $\varepsilon < \hat{\alpha}_\infty = 4/7$ and the Theorem 1 bound stays strictly above $\varepsilon$ for all sufficiently large $\tau$.
- **Amended formalization**: `roundComplexity_iff` and `roundComplexity_sufficient_of_infiniteHorizon` in [`ConvergenceTheorem.lean`](Papers/arxiv_2209_02428/ConvergenceTheorem.lean) require $\rho \in (0, 1)$ and $\hat{\alpha}_\infty < \varepsilon$, bounding $\hat{\alpha}(\tau) \le \hat{\alpha}_\infty$ uniformly via `alphaAccum_le_alphaInfiniteHorizon`.

### 5. Section 2 feasibility guards and Shannon logarithm convention

- **Source location**: `fed_split.tex` (`arXiv:2209.02428v1`), Section 2.2–2.4 (`fed_split.tex:218–296`, eqs. `(6)`–`(19)`).
- **Note**: `IsFeasiblePolicy` in [`SystemModel.lean`](Papers/arxiv_2209_02428/SystemModel.lean) adds the implicit positivity guards `0 < φ.bandwidth k`, `splitIndicator φ k = 0 → 0 < φ.edgeFreq k`, and `0 ≤ φ.edgeFreq k` so all communication and server latency denominators are strictly positive. `shannonRate` uses `Real.log` matching the unsubscripted `\log` in `fed_split.tex:219,229,242–243` (eqs. `(6)`, `(9)`).

## Source & Attribution

- **Title**: *Predictive GAN-powered Multi-Objective Optimization for Hybrid Federated Split Learning*
- **Author(s)**: Benshun Yin, Zhiyong Chen, Meixia Tao
- **Copyright**: Copyright © 2022 Benshun Yin, Zhiyong Chen, Meixia Tao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.02428 (`arXiv:2209.02428v1`); arXiv cs.LG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical content**:
  - **Section 2 (`SystemModel.lean`)**: DNN layer cost profile (`LayerCost`), worker hardware/dataset capabilities (`WorkerCapabilities`), edge server and Shannon wireless channel (`NetworkChannel`), hybrid split policies (`SplitPolicy`), 4-stage parallel pipelining durations and adaptive CPU frequencies (`stageDuration`, `stageFreq`, `stageFreq_le_maxFreq`), parameter upload/download times, synchronous round latency and total worker energy (`roundMaxTime`, `roundTotalEnergy`), adaptive non-split frequency bounds (`nonSplitFreq_pos_and_le_maxFreq`), and the constrained bi-objective optimization problem (`hfslObjectives`, `IsFeasiblePolicy`, `IsParetoOptimalHfslPolicy`).
  - **Section 3 & Appendices A–B (`ConvergenceIteration.lean`, `ConvergenceTheorem.lean`)**: Global loss and gradient smoothness inheritance (`hasLipschitzGrad_globalLoss`), local/delayed/global/virtual-average sequences (`nonSplitLocalStep`, `delayedLocalStep`, `globalRoundSeq`, `virtualAvg`), **Lemma 1** (`lemma1_nonSplit_expectation`, `lemma1_delayed_expectation`), the strong-convexity Polyak–Łojasiewicz inequality (`two_mul_strongConvex_sub_le_norm_grad_sq`), one-step descent (`oneStep_pointwise_descent`), **Theorem 1** (`theorem1_convergence_bound` and the tighter `ℕ`-truncated variant `theorem1_convergence_bound_tight`) under the homogeneous step-count and visited-iterate gradient hypotheses documented in `## Formalization Notes`, and Section 3.3 round complexity (`roundComplexity_iff`, `roundComplexity_sufficient_of_infiniteHorizon`).
  - **Section 4 & Section 5.2 (`PredictiveGanMoo.lean`)**: Pareto dominance/incomparability/trichotomy (`paretoDominates`, `paretoIncomparable`, `pareto_trichotomy`, `hfslParetoFront` bridged to `Multiobjective.{IsEfficient, paretoFront}`), NSGA-III cutoff layer selection and elitism (`nsgaCutoffCount`, `nsga3_cutoff_selection_properties` bridged to `Multiobjective.nonDominatedLayers` and `frontZero`), Algorithm 2 dominance-pair search and reference-line projection (`refPoint`, `objDist`, `refLine`, `refLineProj`, `distToRefLine`, `distToRefLine_eq_dist_refLineProj`, `distToRefLine_eq_infDist`, `searchDominancePairs`, `selectDomTargets_dist_le_of_notMem`, `searchDomNextPool_eq_image_snd`), GAN minimax objective and training losses (`ganValue`, `discriminatorLoss`, `generatorLoss`), empirical population mean/covariance (`popMean`, `popCov`, `popCov_posSemidef`), and the Hypervolume indicator (`hfslHypervolume` bridged to `Multiobjective.hypervolume`, including `hfslHypervolume_lt_singleton_of_dominates`).
  - **Counterexamples & Joint Non-Vacuity (`ErrataAndWitnesses.lean`)**: Compiling counterexamples for each discrepancy recorded in `## Formalization Notes` together with non-degenerate joint witnesses on `EuclideanSpace ℝ (Fin 2)` and a 2-worker HFSL system.
- **Excluded empirical and heuristic material**: Algorithm 1's outer heuristic neural/genetic training loop and Section 5.1–5.4 simulation measurements (CIFAR-10 / MobileNetV3-Large GPU experiments and empirical plot comparisons in Figs. 6–9) are empirical/heuristic procedures rather than mathematical theorems and are omitted (while all mathematical sub-procedures of Algorithm 1 are formalized).

## Module Structure

- [`Papers/arxiv_2209_02428/Umbrella.lean`](Papers/arxiv_2209_02428/Umbrella.lean) — root export importing all paper modules.
- [`Papers/arxiv_2209_02428/SystemModel.lean`](Papers/arxiv_2209_02428/SystemModel.lean) — HFSL system model, adaptive frequencies, and bi-objective formulation (Section 2).
- [`Papers/arxiv_2209_02428/ConvergenceIteration.lean`](Papers/arxiv_2209_02428/ConvergenceIteration.lean) — Iterate trajectories, global smoothness, and Lemma 1 (Section 3.1–3.2, Appendix A).
- [`Papers/arxiv_2209_02428/ConvergenceTheorem.lean`](Papers/arxiv_2209_02428/ConvergenceTheorem.lean) — PL inequality, one-step descent, Theorem 1, and round complexity (Section 3.2–3.3, Appendix B).
- [`Papers/arxiv_2209_02428/PredictiveGanMoo.lean`](Papers/arxiv_2209_02428/PredictiveGanMoo.lean) — Pareto dominance, NSGA-III selection, Algorithm 2, GAN losses, and Hypervolume (Section 4, Section 5.2).
- [`Papers/arxiv_2209_02428/ErrataAndWitnesses.lean`](Papers/arxiv_2209_02428/ErrataAndWitnesses.lean) — Compiling counterexamples and joint non-vacuity witnesses.
- `## Formalization Notes` — Formalization notes and verified statement discrepancies in `arXiv:2209.02428v1`.

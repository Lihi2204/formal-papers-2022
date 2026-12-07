# Gradient Descent-Type Methods -- Background and Simple Unified Convergence Analysis

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Eight minor statement discrepancies in `main.tex` are formally witnessed and repaired (see [Formalization Notes](#formalization-notes) for full details):
1. **Compact continuity → Lipschitz (`main.tex:119`)**: refuted by `Real.sqrt` on `[0, 1]`; repaired under `C^1` regularity.
2. **Compact $C^1$ → $L$-smoothness (`main.tex:129, 371`)**: refuted by $\frac{2}{3}(\max(0, x))^{3/2}$ on `[0, 1]`; repaired under `C^2` regularity on a convex compact set.
3. **Nesterov $D_0$ formula with $\theta_{-1} = 1/2$ (`main.tex:624–627`)**: refuted for $F(w^0) > F(w^\star)$; repaired via $\theta_{-1} = 0$ and via $\theta_0 = 1$ at step $t = 1$.
4. **Algorithm 1 `(s - 1) T + t` index (`main.tex:743`)**: refuted for 0-based stages `s = 0, ..., S - 1`; repaired by `s * T + t`.
5. **Nonconvex SVRG variance $L^2 \Vert w^t - w^\star \Vert^2$ (`main.tex:780`)**: refuted on a 2-component strongly convex finite sum; repaired with $\frac{L^2}{b}\Vert w^t - \hat{w}^s\Vert^2$.
6. **Unsquared $\hat{\sigma}_t = \sigma^2 / b_t$ (`main.tex:809`)**: refuted for $u^t = \nabla\mathbf{F}(w^t, \mathcal{S}_t)$; repaired as $\hat{\sigma}_t^2 = \sigma^2 / b_t$.
7. **Hybrid SGD $(1 - L\eta + 2L^2\eta^2)$ factor (`main.tex:961, 971–972`)**: refuted for $\eta \in (\frac{1}{2L}, \frac{1}{L})$; repaired under $\eta \le \frac{1}{2L}$ while retaining $\mathcal{O}((T+1)^{-2/3})$ unconditionally from line 971.
8. **Convex SVRG variance under $L$-average smoothness (`main.tex:780`)**: refuted on a 9-component uniform finite sum with convex smooth components (`8 > 6`); repaired under component-wise convexity and component-wise $L$-smoothness.

Formalization target: Quoc Tran-Dinh and Marten van Dijk, *"Gradient Descent-Type Methods -- Background and Simple Unified Convergence Analysis"* (`arXiv:2212.09413`, 2022-12-19, `main.tex`).

All counterexamples, repairs, and downstream proofs below are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2212_09413`. Eight local statement discrepancies in the compiled source text were identified, witnessed by explicit counterexamples, and repaired cleanly so every downstream result holds in full.

---

### 1. Compact Continuity and Global Lipschitz Continuity (Section 1, `main.tex:119`)

- **Compiled source statement (`main.tex:119`)**: Section 1 remarks that $M$-Lipschitz continuity *"also holds if we consider $F$ to be continuous on a given compact set $\mathcal{W}$."*
- **Formalization note**: Continuity on a compact domain guarantees uniform continuity, not Lipschitz continuity; for example, $f(x) = \sqrt{x}$ is continuous on the compact interval $[0, 1]$ with unbounded slope near $0$.
- **Counterexample**: `Papers.arxiv_2212_09413.not_lipschitz_of_continuous_on_compact_counterexample` (`Structures.lean`) proves `IsCompact (Set.Icc (0 : ℝ) 1) ∧ ContinuousOn Real.sqrt (Set.Icc (0 : ℝ) 1)` yet `¬ ∃ M : ℝ≥0, LipschitzOnWith M Real.sqrt (Set.Icc (0 : ℝ) 1)`.
- **Formalization**: Continuous differentiability (`ContDiff ℝ 1 f`) on a compact set `W` implies Lipschitz continuity on `W`, proved in `Papers.arxiv_2212_09413.contDiff_two_convex_compact_lsmooth_or_lipschitz` (`Structures.lean`).

---

### 2. Compact $C^1$ Regularity and $L$-Smoothness (Sections 1 & 2.6, `main.tex:129, 371`)

- **Compiled source statements (`main.tex:129, 371`)**: Section 1 states that $L$-smoothness *"obviously holds if we assume that $F$ is continuously differentiable and then limit the domain of $F$ on a compact set"*, and Section 2.6 states: *"If $w, w' \in \mathcal{W}$, for a compact domain $\mathcal{W}$ and $F$ is continuously differentiable, then $F$ is $L$-smooth on $\mathcal{W}$."*
- **Formalization note**: Continuous differentiability ($C^1$) ensures that $\nabla F$ is continuous, not Lipschitz continuous; e.g., $f(x) = \frac{2}{3} (\max(0, x))^{3/2}$ is $C^1$ on $\mathbb{R}$ with derivative $\sqrt{\max(0, x)}$, which fails both Lipschitz gradient and the quadratic Taylor upper bound on $[0, 1]$.
- **Counterexample**: `Papers.arxiv_2212_09413.not_lsmooth_of_contDiff_on_compact_counterexample` (`Structures.lean`) constructs $f(x) = \frac{2}{3} (\max(0, x))^{3/2}$ with `ContDiff ℝ 1 f` and exact derivative $g(x) = \sqrt{\max(0, x)}$, proving that on the convex compact interval `[0, 1]` neither `Optimization.HasHolderGradOn 1 L f g (Set.Icc 0 1)` nor `Optimization.HasHolderCurvatureOn 1 L f g (Set.Icc 0 1)` holds for any `L : ℝ`.
- **Formalization**: Twice continuous differentiability (`ContDiff ℝ 2 f`) on a convex compact set `W` suffices for both `Optimization.HasHolderGradOn 1 L f g W` and `Optimization.HasHolderCurvatureOn 1 L f g W`, proved in `Papers.arxiv_2212_09413.contDiff_two_convex_compact_lsmooth_or_lipschitz` (`Structures.lean`).

---

### 3. Initial Potential $D_0$ in Nesterov's Accelerated Gradient Method (Section 2.7(e), `main.tex:624–627`)

- **Compiled source statement (`main.tex:624–627`)**: Section 2.7(e) sets $\theta_0 = 1$ and $\theta_{-1} = \frac{1}{2}$ at `main.tex:624`, and then states at `main.tex:627` that
  $$F(w^t) - F(w^\star) \le \frac{D_0}{\theta_{t-1}^2} = \frac{L}{2 \theta_{t-1}^2} \Vert w^0 - w^\star \Vert^2,$$
  equating $D_0 = \theta_{-1}^2 [F(w^0) - F(w^\star)] + \frac{L}{2} \Vert u^0 - w^\star \Vert^2$ with $\frac{L}{2} \Vert w^0 - w^\star \Vert^2$.
- **Formalization note**: When $u^0 = w^0$ and $\theta_{-1} = \frac{1}{2}$, we have $D_0 = \frac{1}{4}[F(w^0) - F(w^\star)] + \frac{L}{2}\Vert w^0 - w^\star\Vert^2$, which strictly exceeds $\frac{L}{2}\Vert w^0 - w^\star\Vert^2$ whenever $F(w^0) > F(w^\star)$ (even though the final $\mathcal{O}(1/(t+1)^2)$ rate at `main.tex:629` remains true for every $t \ge 0$).
- **Counterexample**: `Papers.arxiv_2212_09413.nag_D0_eq_half_norm_sq_counterexample` (`DeterministicConvergence.lean`) exhibits `F(w) = w^2 / 2`, `L = 1`, `w0 = u0 = 1`, `wStar = 0`, `θInit = 1/2`, satisfying all standing assumptions yet giving `D_0 = 5/8 ≠ 1/2`.
- **Repairs**:
  1. Setting $\theta_{-1} = 0$ still satisfies $\theta_0(\theta_0 - 1) = 0 \le \theta_{-1}^2$ and makes $D_0 = \frac{L}{2} \Vert w^0 - w^\star \Vert^2$ hold identically (`Papers.arxiv_2212_09413.nag_last_rate_repaired_zero_init`).
  2. Keeping $\theta_{-1} = \frac{1}{2}$, $\theta_0 = 1$ cancels the $F(w^0) - F(w^\star)$ term at step $t = 0$, giving $D_1 \le \frac{L}{2}\Vert w^0 - w^\star\Vert^2$ (`nag_D1_le`), the bound $F(w^t) - F(w^\star) \le \frac{L}{2\theta_{t-1}^2}\Vert w^0 - w^\star\Vert^2$ for all $t \ge 1$ (`nag_last_rate_of_theta0_one`), and the full $\frac{2L \Vert w^0 - w^\star \Vert^2}{(t+1)^2}$ rate for every $t \ge 0$ (`nag_half_linear_theta_rate`).

---

### 4. Zero-Based vs. One-Based Stage Index Formula in Algorithm 1 (Section 3.1, `main.tex:724, 742–743`)

- **Compiled source statements (`main.tex:724, 742–743`)**: Algorithm 1 loops outer stage index `s = 0` to `S - 1` (`main.tex:724`), and line 742 defines the single-loop iteration counter `k := \sum_{i=0}^{s-1} T_i + t`. For fixed `T_s := T`, line 743 prints `k := (s - 1) T + t`.
- **Formalization note**: Under 0-based stage indexing `s = 0, ..., S - 1`, the sum `\sum_{i=0}^{s-1} T` (with empty sum `0` at `s = 0`) evaluates to `s * T`, whereas `(s - 1) * T + t` is negative at `s = 0` for `0 ≤ t < T` and shifted down by `T` for all `s`.
- **Counterexample and formalization**: `Papers.arxiv_2212_09413.doubleToSingleIndex_minus_one_erratum` (`StochasticEstimators.lean`) proves `((0 : ℤ) - 1) * T + t < 0` and `((s : ℤ) - 1) * T + t < s * T + t` for `0 < T` and `t < T`; `sum_const_stage_eq_doubleToSingleIndex` and `alg1_doubleLoop_eq_singleLoop` formalize the exact single-loop counter `doubleToSingleIndex T s t = s * T + t`.

---

### 5. Snapshot Point vs. Minimizer in Nonconvex SVRG Variance Bound (Section 3.2(b), `main.tex:780`)

- **Compiled source statement (`main.tex:780`)**: Line 780 states the nonconvex SVRG variance bound as $\sigma_t^2 := L^2 \Vert w^t - w^\star \Vert^2$ under $L$-average smoothness.
- **Formalization note**: In the SVRG estimator $v^t = \hat{v}^s + [\nabla\mathbf{F}(w^t, \mathcal{S}_t) - \nabla\mathbf{F}(\hat{w}^s, \mathcal{S}_t)]$, the variance comes from comparing gradients at $w^t$ and the snapshot point $\hat{w}^s$, not at $w^\star$. When $w^t = w^\star \neq \hat{w}^s$, the printed formula evaluates to $0$ while the true estimator variance can be strictly positive.
- **Counterexample**: `Papers.arxiv_2212_09413.svrg_wStar_variance_counterexample` (`StochasticEstimators.lean`) constructs a two-component $\frac{1}{2}$-strongly convex finite sum ($f_0(w) = w^2$, $f_1(w) = 0$) with $L = 2$, $w^\star = w^t = 0$, $\hat{w}^s = 1$, $b = 1$, where $L^2 \Vert w^t - w^\star \Vert^2 = 0 < 1 = \mathbb{E}[\Vert v^t - \nabla F(w^t)\Vert^2]$.
- **Formalization**: The sharp variance bound $\mathbb{E}[\Vert v^t - \nabla F(w^t)\Vert^2 \mid \mathcal{F}_t] \le \frac{L^2}{b_t} \Vert w^t - \hat{w}^s \Vert^2 \le L^2 \Vert w^t - \hat{w}^s \Vert^2$ is proved in `svrgEst_variance_nonconvex_le` and `svrgEst_condExp_variance_nonconvex_le` (`StochasticEstimators.lean`).

---

### 6. Squared vs. Unsquared $\hat{\sigma}_t$ for Simple Mini-Batch Hybrid Estimator (Section 3.2(b), `main.tex:798, 805, 809`)

- **Compiled source statement (`main.tex:809`)**: For $u^t := \nabla \mathbf{F}(w^t, \mathcal{S}_t)$, line 809 writes $\hat{\sigma}_t = \frac{\sigma^2}{b_t}$, whereas line 798 defines $\hat{\sigma}_t^2$ as the variance upper bound $\mathbb{E}[\Vert u^t - \nabla F(w^t)\Vert^2 \mid \mathcal{F}_t] \le \hat{\sigma}_t^2$.
- **Formalization note**: By $1/b_t$ variance reduction, $\mathbb{E}[\Vert \nabla \mathbf{F}(w^t, \mathcal{S}_t) - \nabla F(w^t)\Vert^2 \mid \mathcal{F}_t] \le \sigma^2 / b_t$, so the variance bound requires $\hat{\sigma}_t^2 = \sigma^2 / b_t$ (not $\hat{\sigma}_t = \sigma^2 / b_t$, which would give $\hat{\sigma}_t^2 = \sigma^4 / b_t^2$).
- **Counterexamples**: `Papers.arxiv_2212_09413.hybridEst_hat_sigma_mismatch` and `Papers.arxiv_2212_09413.hybridEst_hat_sigma_counterexample` (`StochasticEstimators.lean`) witness the algebraic mismatch (`16 ≠ 4`) and refute both lines 798 and 805 on a symmetric Rademacher gradient with $\sigma = 1/2$, $b = 1$, $\beta = 1$.
- **Formalization**: `hybridEst_simple_u_variance` and `hybridEst_simple_u_cond_variance_le` (`StochasticEstimators.lean`) establish the exact $\sigma^2 / b_t$ variance bound for $u^t = \nabla\mathbf{F}(w^t, \mathcal{S}_t)$.

---

### 7. Polynomial Factor $(1 - L\eta + 2L^2\eta^2)$ and $\sigma_{-1}$ Shift in Hybrid Variance-Reduced SGD (Section 3.3(d), `main.tex:961, 971–972`)

- **Compiled source statements (`main.tex:961, 971–972`)**: Line 961 assumes $\eta \in (0, 1/L)$, line 971 gives
  $$\frac{1}{T+1} \sum_{t=0}^T \mathbb{E}[\Vert \nabla F(w^t)\Vert^2] \le \frac{2}{\eta(T+1)} D_0 + \frac{(1 - L\eta + 2L^2\eta^2)\beta^2}{L^2 \eta^2}\hat{\sigma}^2,$$
  and line 972 simplifies this to
  $$\frac{2[F(w^0) - F^\star]}{\eta(T+1)} + \frac{\Vert v^0\Vert^2}{T+1} + \frac{\sigma_{-1}^2}{2L^2\eta^2(T+1)} + \frac{\beta^2\hat{\sigma}^2}{L^2\eta^2},$$
  dropping both $(1 - L\eta + 2L^2\eta^2)$ from the last term and replacing $v^{-1}$ with $v^0$ in $D_0$.
- **Formalization note**: For $\eta \in (\frac{1}{2L}, \frac{1}{L})$, we have $1 - L\eta + 2L^2\eta^2 = 1 + L\eta(2L\eta - 1) > 1$, so the factor cannot be bounded above by $1$ under $\eta \in (0, 1/L)$ alone (for instance, when $L=1$, $\eta = 3/4$, it equals $11/8 > 1$). However, for $\eta = \frac{1}{L(T+1)^{1/3}}$ as in line 976, the polynomial factor is bounded above by $2$ (and in fact $1 - L\eta + 2L^2\eta^2 \in [7/8, 2]$ for all $\eta \in (0, 1/L]$), so line 971 itself yields the exact $\mathcal{O}((T+1)^{-2/3})$ rate for every $T \ge 0$ without needing $\eta \le \frac{1}{2L}$.
- **Counterexample**: `Papers.arxiv_2212_09413.hybrid_eta_poly_gt_one_counterexample` (`HybridSGDConvergence.lean`) proves `0 < η`, `η < 1 / L`, `1 < 1 - L * η + 2 * L^2 * η^2`, and strict inequality between the line 972 RHS and the line 971 RHS at `L = 1`, `η = 3 / 4`.
- **Repairs**:
  1. `Papers.arxiv_2212_09413.hybrid_sgd_avg_grad_sq_le` (`HybridSGDConvergence.lean`) proves line 971 verbatim for all `0 < η ≤ 1 / L`.
  2. `Papers.arxiv_2212_09413.hybrid_sgd_avg_grad_sq_le_repaired_half` (`HybridSGDConvergence.lean`) proves line 972 under `0 < η ≤ 1 / (2 * L)` and `vNeg1 = v 0`.
  3. `Papers.arxiv_2212_09413.hybrid_sgd_rate_two_thirds` (`HybridSGDConvergence.lean`) derives the unconditional $\mathcal{O}((T+1)^{-2/3})$ rate directly from line 971 for every `T : ℕ`.

---

### 8. Component-Wise Convexity and Smoothness in the Convex SVRG Variance Bound (Section 3.2(b), `main.tex:780`)

- **Compiled source statement (`main.tex:780`)**: Line 780 states that the SVRG estimator satisfies $\mathbb{E}_{\mathcal{S}_t}[\Vert v^t - \nabla F(w^t)\Vert^2] \le \sigma_t^2 := 4L[F(w^t) - F(w^\star) + F(\hat{w}^s) - F(w^\star)]$ *"if $F$ is convex and $L$-average smooth."*
- **Formalization note**: Convexity of $F$ together with $L$-average smoothness of the stochastic gradient $\nabla\mathbf{F}$ does not control the component-wise Bregman divergences required by the convex SVRG proof (even when every component $f_\xi$ is individually convex and smooth, $L$-average smoothness bounds $\mathbb{E}_\xi[\Vert \nabla f_\xi(w) - \nabla f_\xi(w')\Vert^2] \le L^2 \Vert w - w'\Vert^2$ rather than ensuring each $f_\xi$ is $L$-smooth). For example, with uniform measure on `Fin 9`, $f_0(w) = \frac{9}{2}w^2$, and $f_i(w) = 0$ for $i \neq 0$, we have $F(w) = \frac{1}{2}w^2$ (convex and $3$-smooth, minimized at $w^\star = 0$), every $f_\xi$ is convex and smooth, and $\nabla\mathbf{F}$ is $3$-average smooth ($\frac{1}{9}(9|w - w'|)^2 = 3^2|w - w'|^2$), yet at $w^t = 1$, $\hat{w}^s = 0$, $w^\star = 0$, $b = 1$, the SVRG variance equals $\frac{1}{9}(9 - 1)^2 + \frac{8}{9}(0 - 1)^2 = 8 > 6 = 4 \cdot 3 \cdot [F(1) - F(0) + F(0) - F(0)]$.
- **Counterexample**: `Papers.arxiv_2212_09413.svrg_convex_avgSmooth_variance_counterexample` (`StochasticEstimators.lean`) formalizes this `Fin 9` uniform-measure counterexample, proving convexity and $3$-smoothness of $F$, component-wise convexity and differentiability of every $f_\xi$, `IsAvgSmoothStoch ν G 3`, global optimality of $w^\star = 0$, and the strict inequality `6 < 8`.
- **Formalization**: `Papers.arxiv_2212_09413.svrgEst_variance_convex_le` (`StochasticEstimators.lean`) proves the sharp bound $\mathbb{E}[\Vert v^t - \nabla F(w^t)\Vert^2] \le \frac{4L}{b_t}[F(w^t) - F(w^\star) + F(\hat{w}^s) - F(w^\star)] \le 4L[F(w^t) - F(w^\star) + F(\hat{w}^s) - F(w^\star)]$ under component-wise convexity (`∀ ξ, ConvexOn ℝ univ (f ξ)`) and component-wise $L$-smoothness (`∀ ξ, TauCeti.HasLipschitzGrad L (f ξ) (fun x ↦ G x ξ)`).

## Source & Attribution

- **Title**: *Gradient Descent-Type Methods: Background and Simple Unified Convergence Analysis*
- **Author(s)**: Quoc Tran-Dinh, Marten van Dijk
- **Copyright**: Copyright © 2022 Quoc Tran-Dinh, Marten van Dijk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.09413 (`arXiv:2212.09413v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

- **Formalized scope**: All mathematical definitions, model properties, existence theorems, search-direction and proximal/dual-averaging results, structural assumption equivalences, unified deterministic and stochastic recursive convergence bounds, variance-reduced estimator bias/variance bounds (Algorithm 1, SVRG, SARAH, Hybrid), and oracle complexity estimates across Sections 1, 2 (2.1–2.9), and 3 (3.1–3.3) of `main.tex` (`arXiv:2212.09413`, 2022-12-19) are formalized in `namespace Papers.arxiv_2212_09413`.
- **Formalization notes and repairs**: Eight minor source statement discrepancies in `main.tex` are formally refuted with counterexamples and amended in `## Formalization Notes`, so all downstream convergence guarantees are proved in full under standard Lean axioms without omitted results.
- **Section 4 (Concluding remarks, `main.tex:988–1003`)**: Section 4 contains a retrospective summary and four open research questions (accelerated variance-reduced SGD, coordinate/shuffling methods in distributed/federated learning, bounded-delay asynchronous updates, and minimax/variational-inequality extensions) rather than proved claims.

---

## Module Map

- **`Papers/arxiv_2212_09413.lean`**: Root barrel re-exporting all seven formalization modules in `Papers.arxiv_2212_09413`.
- **`Papers/arxiv_2212_09413/Defs.lean`**: Structural predicates (`IsLipschitzObj`, `IsMuConvex`, `IsHolderUniformConvex`, `IsStarStronglyConvex`, `IsSharpAt`, `HasQuadraticGrowth`, `HasErrorBound`, `IsDescentDirection`, `IsStrictlyDescent`, `IsApproxNewtonDir`), algorithmic trajectories (`gdIter`, `steepestDescentSeq`, `momentumPair`, `momentumIter`, `nesterovThreeStep`, `nesterovThreeSeq`, `nagW`, `nagZ`, `nagU`, `nesterovMomentumState`, `dualAvgObj`, `dualAvgClosedForm`, `weightedAvg`, `uniformAvg`, `oracleComplexity`), recursive templates (`IsRecursiveEst`, `IsStochRecursiveEst`), stochastic gradient estimators (`IsAvgSmoothStoch`, `minibatchGrad`, `svrgEst`, `sarahEst`, `hybridEst`, `sgdIter`, `doubleToSingleIndex`), and concrete objective models (`leastSquaresObj`, `logisticRegObj`, `quadFormObj`, `smoothedNormObj`, `coerciveLipObj`, `glmFiniteSumObj`).
- **`Papers/arxiv_2212_09413/Structures.lean`**: Section 1 & 2.1–2.6 properties: least-squares and logistic-regression convexity/smoothness, quadratic nonconvex witness, coercivity, Weierstrass and strong-convexity existence/uniqueness, search-direction bounds, proximal indicator projection, Moreau decomposition, separable proximal decomposition, differentiable proximal optimality, dual-averaging closed form and equivalence to gradient descent, Lipschitz-vs-bounded-gradient equivalence, GLM smoothness, quadratic Taylor sandwich, Baillon–Haddad cocoercivity, Hölder endpoints, Polyak–Łojasiewicz/quadratic-growth/error-bound implications, plus Formalization notes 1–2 (`not_lipschitz_of_continuous_on_compact_counterexample`, `not_lsmooth_of_contDiff_on_compact_counterexample`, `contDiff_two_convex_compact_lsmooth_or_lipschitz`).
- **`Papers/arxiv_2212_09413/DeterministicConvergence.lean`**: Sections 2.7 & 2.8: unified deterministic recursive rates (`recursiveEst_one_*`, `recursiveEst_contraction_*`), subgradient method, nonconvex smooth GD, smooth convex GD, Nesterov accelerated gradient equivalence and convergence rates, oracle complexity (`gd_smooth_convex_eps_complexity`, `nag_smooth_convex_eps_complexity`), nontrivial witness (`quadHalfSq_witness`), and Note 3 (`nag_D0_eq_half_norm_sq_counterexample`, `nag_last_rate_repaired_zero_init`, `nag_half_linear_theta_rate`).
- **`Papers/arxiv_2212_09413/MinibatchCondExp.lean`**: Sections 3.2(a) & 3.3(c): Hilbert-space unconditional and conditional second-moment identities and i.i.d. mini-batch unbiasedness and `1 / b` variance reduction.
- **`Papers/arxiv_2212_09413/StochasticEstimators.lean`**: Sections 3.1 & 3.2(b): Algorithm 1 double-to-single loop bijection and trajectory equivalence, SVRG/SARAH/Hybrid bias and variance bounds, and Formalization notes 4–6 & 8 (`doubleToSingleIndex_minus_one_erratum`, `svrg_wStar_variance_counterexample`, `svrg_convex_avgSmooth_variance_counterexample`, `hybridEst_hat_sigma_mismatch`, `hybridEst_hat_sigma_counterexample`).
- **`Papers/arxiv_2212_09413/StochasticConvergence.lean`**: Sections 3.3(a)–(c): unified stochastic conditional-expectation recursion (`stochRecursiveEst_total_expectation_step`, `stochRecursiveEst_telescope`, `stochRecursiveEst_avg_rate`), nonsmooth convex SGD with constant and `C / √(t + 1)` diminishing stepsizes, and smooth nonconvex SGD.
- **`Papers/arxiv_2212_09413/HybridSGDConvergence.lean`**: Section 3.3(d): single-loop hybrid variance-reduced SGD Lyapunov recursion and `O((T + 1)^(-2/3))` rate (`hybrid_sgd_rate_two_thirds`), Note 7 (`hybrid_eta_poly_gt_one_counterexample`, `hybrid_sgd_avg_grad_sq_le_repaired_half`), and nontrivial stochastic joint witness (`stochastic_sgd_joint_witness`).

---

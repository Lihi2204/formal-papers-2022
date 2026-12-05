# Log Barriers for Safe Black-box Optimization with Application to Safe Reinforcement Learning

Lean 4 formalization of `arXiv:2207.10415v1` (`math.OC`, 2022) in `namespace Papers.arxiv_2207_10415`.

## Formalization Notes

**Paper**: Ilnura Usmanova, Yarden As, Maryam Kamgarpour, and Andreas Krause,
*"Log Barriers for Safe Black-box Optimization with Application to Safe Reinforcement Learning"*,
`arXiv:2207.10415v1` (`2022-07-21`, `math.OC`), https://arxiv.org/abs/2207.10415.

The notes below record eight mathematical statement and constant discrepancies encountered when
formalizing the compiled LaTeX source (`ExtendedLogBarriers.tex`, lines 1–1848) in Lean 4 under
standard Lean axioms. For each item, a concrete counterexample on genuine optimization and
probability carriers satisfying all standing assumptions of the paper is mechanized in
`Papers/arxiv-2207.10415/ErrataCounterexamples.lean` (Items 1–6) or
`Papers/arxiv-2207.10415/ErrataBoundaryZerothOrder.lean` (Items 7–8), alongside the corresponding
amended theorem in `namespace Papers.arxiv_2207_10415`.

---

### 1. One-Sided Quadratic Upper Smoothness vs. Two-Sided Gradient Lipschitz Continuity

- **Source location**: `ExtendedLogBarriers.tex` L76–77, Assumption 2 (L90), and Appendix A.3 (L1609)
  of `arXiv:2207.10415v1`.
- **Observation**: The smoothness definition at L76–77 states only the one-sided quadratic upper
  bound $f(x) \le f(y) + \langle \nabla f(y), x - y \rangle + \frac{M}{2}\lVert x - y \rVert^2$,
  whereas Appendix A.3 (L1609) and the zeroth-order smoothing bias bound (L1049) use two-sided
  gradient Lipschitz continuity $\lVert \nabla f(x) - \nabla f(y) \rVert \le M \lVert x - y \rVert$.
  For non-convex functions, a one-sided upper bound allows arbitrarily large negative curvature and
  does not bound $\lVert \nabla f(x) - \nabla f(y) \rVert$ with constant $M$.
- **Counterexample**: `Papers.arxiv_2207_10415.erratum1_oneSided_smoothness_not_gradient_lipschitz`
  (`ErrataCounterexamples.lean`) exhibits a smooth $1$-dimensional `BarrierProgram` satisfying
  bounded diameter, safe start, and extended MFCQ whose concave quadratic objective satisfies the
  one-sided upper bound with $M_0 = 1$ everywhere on $\mathbb{R}$ while violating $1$-Lipschitz
  continuity of $\nabla f^0$ on the feasible set.
- **Formalization**: `BarrierProgram.HasLipSmoothOn` (`Problem.lean`) states standard two-sided
  $M_0$- and $M_i$-gradient Lipschitz smoothness on the feasible set $\mathcal{X}$.

---

### 2. Dimension Factor, Union Bound, and Slack Floor in Log-Barrier Gradient Concentration (Lemma 1)

- **Source location**: `ExtendedLogBarriers.tex` Lemma 1 (L266–279), estimator bias note
  (L288–290), and Appendix A.1 (L1476–1516) of `arXiv:2207.10415v1`.
- **Observation**:
  1. Appendix A.1 applies scalar sub-Gaussian concentration directly to $d$-dimensional Euclidean
     gradient estimators without a $\sqrt{d}$ / $\varepsilon$-net factor, and omits the union-bound
     factor across the $2m + 1$ stochastic estimators ($G_n^0$, $G_n^i$, and $\bar\alpha_n^i$ for
     $i = 1, \dots, m$).
  2. The ratio $G_n^i / \bar\alpha_n^i$ in the bias bound (L288–290) requires a positive lower
     truncation floor $\bar\alpha \ge a > 0$ (or the high-probability event
     $\bar\alpha_n^i \ge -f^i(x)/2$) so that the reciprocal has finite expectation.
- **Counterexample**: `Papers.arxiv_2207_10415.erratum2_lemma1_missing_dim_and_union_bound`
  (`ErrataCounterexamples.lean`) constructs: (i) a convex $4$-dimensional `BarrierProgram` with a
  $1$-sub-Gaussian Rademacher objective gradient oracle for which $\lVert G_1 - \nabla B_\eta(0) \rVert = 2$
  surely, so the stated bound $2\sqrt{\log(1/\delta)}$ holds with probability $0 < 1 - \delta$ at
  $\delta = 1/2$; and (ii) a convex $1$-dimensional `BarrierProgram` with independent sub-Gaussian
  component events each holding with probability $1 - \delta$ whose joint log-barrier gradient error
  event fails with probability strictly greater than $\delta$.
- **Formalization**: `probReal_norm_lbGradEst_sub_le` (`StochasticOracle.lean`) incorporates the
  Euclidean covering factor $\sqrt{d \log 5}$ from `ProbabilityTheory.IsSubgaussianVec` and the
  explicit union bound $1 - (m \delta_{\mathrm{val}} + (m + 1)\delta_{\mathrm{grad}})$, while
  `norm_integral_lbGradEst_sub_le` and `norm_integral_lbGradEst_sub_le_of_ae_half` establish the
  truncated and high-probability slack-floor bias bounds.

---

### 3. Per-Constraint vs. Trajectory Union Confidence in Theorem 4 (`thm:safety`)

- **Source location**: `ExtendedLogBarriers.tex` Theorem 4 (L415–426) of `arXiv:2207.10415v1`.
- **Observation**: In Theorem 4, if each step $t < T$ and constraint $i \in \{1, \dots, m\}$
  satisfies $\mathbb{P}(-f^i(x_t) < [\alpha_t^i]_{\mathrm{low}}) \le \delta$, the trajectory-wide
  feasibility probability over $T$ adaptive steps and $m$ constraints is at least $1 - T m \delta$
  (equivalently, total failure budget $\bar\delta$ requires per-step per-constraint failure rate
  $\delta = \bar\delta / (m T)$ rather than $\bar\delta$).
- **Counterexample**: `Papers.arxiv_2207_10415.erratum3_thm_safety_union_bound`
  (`ErrataCounterexamples.lean`) constructs a convex $1$-dimensional `BarrierProgram` ($m = 1$,
  $T = 2$, $\delta = 1/4$) satisfying all hypotheses of Theorem 4 with exact log-barrier gradients
  for which $\mathbb{P}(\forall t \le 2,\, x_t \in \mathcal{X}) \le 9/16 < 3/4 = 1 - \delta$.
- **Formalization**: `probReal_forall_strictFeasible_ge` and
  `probReal_forall_strictFeasible_ge_of_perConstraint` (`LocalSmoothnessAndSafety.lean`) prove strict
  feasibility of all iterates with probability at least $1 - \sum_{t < T} \delta_t$ and
  $1 - T m \delta$, respectively.

---

### 4. Extraneous $\eta$ Factor in Appendix Step-Size Constant (`Appendix:5`)

- **Source location**: `ExtendedLogBarriers.tex` Appendix A.5 (L1737) compared with Lemma 5
  (L439–440) of `arXiv:2207.10415v1`.
- **Observation**: Lemma 5 in the main text states $\gamma_t \ge \eta C$ with
  $C = \frac{c}{2 K^2 (1 + m/c)} \min\{\dots\}$, whereas Appendix A.5 L1737 writes an extra factor
  of $\eta$ inside the numerator of $C$, which would imply $\gamma_t \ge \eta^2 (\dots)$ and fails
  when $\eta > 1$.
- **Counterexample**: `Papers.arxiv_2207_10415.erratum4_appendix5_extraneous_eta`
  (`ErrataCounterexamples.lean`) exhibits a convex $1$-dimensional `BarrierProgram` with $\eta = 8$
  satisfying all standing assumptions where `adaptiveGamma` equals $1/162 < 2/117 = \eta C_{\mathrm{app}}$,
  while satisfying the main-text lower bound `gammaLowerConst` $\cdot\, \eta \le \gamma_t$.
- **Formalization**: `gammaLowerConst` and `adaptiveGamma_ge_gammaLowerConst_mul`
  (`KeepingDistance.lean`) formalize the main-text constant $C$ and derive the non-convex descent
  rate in `nonconvex_minNormGradIdx_epsKKT_of_good` (`NonConvexConvergence.lean`).

---

### 5. Factor of $2$, Diameter Factor $R$, and Squared $\eta^2$ in Convex Convergence (Theorem 10)

- **Source location**: `ExtendedLogBarriers.tex` Theorem 10 (L722, L785, L796, L828–830) of
  `arXiv:2207.10415v1`.
- **Observation**: In the telescoping sum of the proof of Theorem 10 (L785, L796), dividing
  $2 \gamma_t \langle \Delta_t, x_{t+1} - x_\eta^* \rangle$ by $2 \sum_{t=0}^{T-1} \gamma_t$ cancels
  the factor $2$ rather than leaving $\frac{1}{2}$, so achieving $B_\eta(\bar x_T) - B_\eta(x_\eta^*) \le \eta$
  via $\frac{\lVert x_0 - x_\eta^* \rVert^2}{2 T C \eta} \le \frac{\eta}{2}$ and
  $\lVert \Delta_t \rVert R \le \frac{\eta}{2}$ requires gradient tolerance
  $\lVert \Delta_t \rVert \le \frac{\eta}{2 R}$ and horizon $T \ge \frac{\lVert x_0 - x_\eta^* \rVert^2}{C \eta^2}$
  (note that L830 omits the square on $\eta$ in the intermediate display while L722 states $\eta^2$).
- **Counterexample**: `Papers.arxiv_2207_10415.erratum5_thm_convex_factor_two`
  (`ErrataCounterexamples.lean`) provides genuine convex `BarrierProgram` witnesses demonstrating
  failure of the unscaled $\frac{1}{2}\langle \Delta_0, x_1 - x_\eta^* \rangle$ telescoping display,
  failure of the $\frac{1}{2}\lVert \Delta \rVert R$ bound at large $T$, and insufficiency of the
  unsquared $T \ge \lVert x_0 - x_\eta^* \rVert^2 / (2 C \eta_0)$ horizon bound.
- **Formalization**: `convex_round_convergence_of_good` and `probReal_convex_convergence_ge`
  (`ConvexConvergence.lean`) prove $B_\eta(\bar x_T) - B_\eta(x_\eta^*) \le \eta$ under
  $\lVert \Delta_t \rVert \le \frac{\eta}{2 R}$ and $T \ge \frac{\lVert x_0 - x_\eta^* \rVert^2}{C \eta^2}$.

---

### 6. Strong-Convexity Quadratic Growth Factor, Barrier Shift Sign, $T_0$ Scaling, and Restart Slack Bound (Theorem 11)

- **Source location**: `ExtendedLogBarriers.tex` Theorem 11 (L889, L905, and L912) of
  `arXiv:2207.10415v1`.
- **Observation**:
  1. Strong convexity with parameter $\mu > 0$ at the minimizer $x_{\eta_k}^*$ gives
     $\frac{\mu}{2}\lVert x - x_{\eta_k}^* \rVert^2 \le B_{\eta_k}(x) - B_{\eta_k}(x_{\eta_k}^*)$,
     i.e. $\lVert x - x_{\eta_k}^* \rVert^2 \le \frac{2}{\mu}(B_{\eta_k}(x) - B_{\eta_k}(x_{\eta_k}^*))$
     rather than $\frac{1}{\mu}(\dots)$ (L889).
  2. When $-f^i(z) \le 1$, $-\log(-f^i(z)) \ge 0$, so for $\eta_{k+1} = \omega \eta_k < \eta_k$ one
     has $B_{\eta_{k+1}}(z) \le B_{\eta_k}(z)$ rather than $B_{\eta_{k+1}}(z) \ge B_{\eta_k}(z)$
     (L905); the shift across rounds is bounded via Lemma 9 (`lemma:connection`) using the upper
     slack bound $-f^i \le \hat\beta$ and barrier-minimizer suboptimality.
  3. The initial round length $T_0$ at L912 omits the square on $\eta_0$ in
     $\lVert x_0 - x_{\eta_0}^* \rVert^2 / (C \eta_0^2)$.
  4. To ensure that the round-$k$ keeping-distance slack $2\,\mathrm{boundaryConstC}\,l\,K\,m \cdot \eta_k$
     satisfies the round-$(k+1)$ entry invariant $(\mathrm{boundaryBarC}\,l\,K\,m / 2)\cdot \eta_{k+1}$
     at restart ($\eta_{k+1} = \omega \eta_k$), the contraction factor $\omega$ in
     `StronglyConvexConvergence.lean` is additionally required to satisfy
     `ω ≤ strConvexRoundSlackBound l Kgrad m` (where
     `strConvexRoundSlackBound l K m = 4 * boundaryConstC l K m / boundaryBarC l K m ≤ 1 / 2`).
- **Counterexample**: `Papers.arxiv_2207_10415.erratum6_thm_str_convex_eq2_eq3_T0`
  (`ErrataCounterexamples.lean`) constructs genuine strongly convex `BarrierProgram` instances
  exhibiting the first three inequalities.
- **Formalization**: `strConvex_rounds_convergence_of_good` and `probReal_strConvex_multiRound_ge`
  (`StronglyConvexConvergence.lean`) prove multi-round geometric convergence with the factor $2/\mu$,
  the valid cross-round barrier shift bound, $T_0 \ge \lVert x_0 - x_{\eta_0}^* \rVert^2 / (C \eta_0^2)$,
  and the restart slack condition `ω ≤ strConvexRoundSlackBound l Kgrad m`, preserving the
  $\widetilde{O}(d / (\mu \eta^5))$ sample complexity.

---

### 7. Smoothness Sign Typo, Omitted Diameter $R$ in $\nu$, and Zeroth-Order Sample-Complexity Scaling (Corollary 15)

- **Source location**: `ExtendedLogBarriers.tex` Section 4.5.3 (L1104, L1107) and Corollary 15
  (L1120–1133) of `arXiv:2207.10415v1`.
- **Observation**:
  1. At L1104, the smooth upper bound on $f^i(x_t + \nu s_t)$ is written with $-\nu \langle \nabla f^i(x_t), s_t \rangle$
     instead of $+\nu \langle \nabla f^i(x_t), s_t \rangle$ (the subsequent step uses the Cauchy–Schwarz
     norm bound, which is sign-invariant).
  2. At L1107 and L1120, the third branch of the smoothing radius $\nu$ is written $\frac{\eta}{2 m M_0}$,
     omitting the feasible-set diameter factor $R$ needed in the convex and strongly-convex regimes
     where gradient bias $\nu M_0$ must be at most $O(\eta / R)$.
  3. Under uniform spherical two-point gradient estimation, the worst-case directional sub-Gaussian
     parameter satisfies $\hat\sigma^2 = O(d^2 L^2 + d^2 \sigma_\xi^2 / \nu^2)$, which combined with
     the $d$-dimensional Euclidean covering factor yields $O(d^3 \log(1/\delta))$ high-probability
     sub-Gaussian sample complexity, whereas applying Chebyshev's inequality to the $L^2$ variance
     bound ($\mathbb{E}\lVert G_\nu - \nabla f_\nu \rVert^2 = O(d L^2 + d^2 \sigma_\xi^2 / \nu^2)$)
     recovers $O(d^2 / \delta)$ dimension dependence with polynomial dependence on $1/\delta$.
- **Counterexample**: `Papers.arxiv_2207_10415.erratum7_sec453_sign_and_diameter`
  (`ErrataBoundaryZerothOrder.lean`) exhibits genuine convex `BarrierProgram` instances showing both
  failure of the $-\nu \langle \nabla f^i(x_t), s_t \rangle$ upper bound and violation of the convex
  smoothing bias budget under $\nu_{\mathrm{paper}} = \min\{\dots, \eta / (2 m M_0)\}$ when $R = 10$.
- **Formalization**: `safeSampleRadius` (`ZerothOrderConcentration.lean`) includes the diameter
  factor $\max(1, R)$ and gradient-norm caps, and `ZerothOrderSafeConvergence.lean` formalizes both
  the exponential-confidence sub-Gaussian rates (`O(d³ / η^{7,6,5})`) and the polynomial-confidence
  Chebyshev $L^2$ rates (`O(d² / (η^{7,6,5} δ))`).

---

### 8. Near-Boundary Superset Product Monotonicity in Fact 1 (`fact:alpha_prod`)

- **Source location**: `ExtendedLogBarriers.tex` Fact 1 (L480–481), Lemma 6 (L483–515), and
  Appendix A.4 (L1641, L1655–1682) of `arXiv:2207.10415v1`.
- **Observation**: Fact 1 states that under $\bar c = \frac{l}{K(2m + 1)}$, any subset of constraints
  with small slack increases its product $\prod_{i \in s} (-f^i(x_t))$ in one step, and the proof of
  Lemma 6 applies this monotonicity over multi-step active blocks to the union
  $s = \bigcup_{r=t}^{t_k} I_{\bar c \eta}(x_r) \supseteq I_{\bar c \eta}(x_t)$. When $s$ strictly
  contains $I_{\bar c \eta}(x_t)$, up to $m - 1$ indices in $s \setminus I_{\bar c \eta}(x_t)$ may
  lie outside the $\rho$-active set $I_\rho(x_t)$; for those indices, $\lVert G_t^i - \nabla f^i(x_t) \rVert$
  is bounded only by $2 K$ rather than $(-f^i(x_t)) K / \eta$, contributing up to
  $2(m - 1) K / \eta$ to $\lVert B \rVert$ in Appendix A.4 (L1665) and violating $\lVert B \rVert \le \lVert A \rVert$
  under the denominator $2m + 1$.
- **Counterexample**: `Papers.arxiv_2207_10415.erratum8_fact1_alpha_prod_superset`
  (`ErrataBoundaryZerothOrder.lean`) constructs a smooth $2$-dimensional `BarrierProgram` with $m = 20$
  constraints satisfying bounded diameter, safe start, and extended MFCQ, together with a strictly
  feasible point $x$ having $-f^1(x) < \bar c_{\mathrm{paper}} \eta$ and a superset
  $s \supseteq \mathrm{smallSlackSet}(P, \eta, x)$ on which $\lVert A \rVert < \lVert B \rVert$ and
  $\prod_{i \in s} (-f^i(x - \gamma g)) < \prod_{i \in s} (-f^i(x))$.
- **Formalization**: `boundaryBarC` (`KeepingDistance.lean`) sets
  $\bar c = \frac{l}{K(2m + 1 + 2(m - 1))}$, accounting for the at most $m - 1$ non-$\rho$-active
  constraints in $s \setminus I_{\bar c \eta}(x_t)$. Under this constant,
  `prod_neg_con_step_ge_of_smallSlack` (`fact:alpha_prod`) and `probReal_keeping_distance_ge`
  (`lemma:keeping_distance`) hold unconditionally for arbitrary supersets $s$ without any extra
  trajectory assumptions, preserving the asymptotic dependence $\bar c = \Theta(l / (m K))$.

## Source & Attribution

- **Title**: *Log Barriers for Safe Black-box Optimization with Application to Safe Reinforcement Learning*
- **Author(s)**: Ilnura Usmanova, Yarden As, Maryam Kamgarpour, Andreas Krause
- **Copyright**: Copyright © 2022 Ilnura Usmanova, Yarden As, Maryam Kamgarpour, Andreas Krause (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.10415 (`arXiv:2207.10415v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, corollaries, and counterexamples in
`Papers.arxiv_2207_10415` are proved under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero megatheorems and zero unproved conjecture or preprint
hypotheses.

- **Formalized mathematical scope**: Covers Sections 2, 3, 4 (including Sections 4.1–4.5), the
  mathematical problem formulations of Section 5 (synthetic benchmark programs in Section 5.1 and
  the discounted constrained Markov decision process problem in Section 5.2, `eq:rl-objective`), and
  Appendices A.1–A.8 of the compiled LaTeX source (`ExtendedLogBarriers.tex`, `intro_updated.tex`,
  `lbsgd_rl.tex`, `format.tex`).
- **Empirical boundary**: Numerical trajectory plots (`figs/`) and neural-network policy-gradient
  benchmark runs in Section 5 are empirical evaluations rather than mathematical claims and are
  outside the theorem scope.
- **Statement repairs**: Eight constant and hypothesis discrepancies in the compiled source of
  `arXiv:2207.10415v1` are documented with genuine-carrier counterexamples and amended statements
  in `## Formalization Notes`.

## Module Map

- `Papers/arxiv-2207.10415.lean`: Top-level umbrella module exporting `Papers.arxiv_2207_10415`.
- `Papers/arxiv-2207.10415/Problem.lean`: Constrained optimization carrier `BarrierProgram` on
  `EuclideanSpace ℝ (Fin d)` bridging to `Optimization.NonlinearProgram`, log-barrier penalty
  `logBarrier` and gradient `logBarrierGrad`, standing Assumptions 1–5 (`HasBoundedDiameter`,
  `HasLipSmoothOn`, `HasSafeStart`, `approxActiveSet`, `HasExtendedMFCQ`, `IsConvex`), and
  approximate KKT optimality `IsEpsKKTPoint` (`crit:1`,
  `isEpsKKTPoint_of_norm_logBarrierGrad_le`).
- `Papers/arxiv-2207.10415/ConvexConnection.lean`: Convex Slater implication (`fact:1`,
  `hasExtendedMFCQ_of_convex`), existence of primal and barrier minimizers, primal suboptimality
  transfer (`lemma:connection`, `obj_sub_min_le_of_logBarrier_sub_le`), and a non-degenerate `Fin 2`
  witness (`exists_barrierProgram_fin2_witness`).
- `Papers/arxiv-2207.10415/LocalSmoothnessAndSafety.lean`: Ray-segment local smoothness of the log
  barrier (`lemm:M2`, `logBarrier_sub_le`), adaptive step size `adaptiveGamma`
  (`lemma_adaptive_gamma`), and high-probability iterate strict feasibility (`thm:safety`,
  `probReal_forall_strictFeasible_ge`, `probReal_forall_strictFeasible_ge_of_perConstraint`).
- `Papers/arxiv-2207.10415/StochasticOracle.lean`: Stochastic first- and zeroth-order oracle carrier
  `StochasticOracle`, mini-batch empirical averages over product measures `batchMeasure`,
  log-barrier gradient estimator `lbGradEst`, high-probability sub-Gaussian error bound (`Lemma 1`,
  `probReal_norm_lbGradEst_sub_le`), truncated ratio bias (`appendix:bias`,
  `norm_integral_lbGradEst_sub_le`), and Rademacher oracle instantiation.
- `Papers/arxiv-2207.10415/KeepingDistance.lean`: Step-size lower bound (`lemma:gamma`,
  `gammaLowerConst`, `probReal_adaptiveGamma_ge`), near-boundary constraint product monotonicity
  (`fact:alpha_prod`, `boundaryBarC`, `prod_neg_con_step_ge_of_smallSlack`), and trajectory boundary
  distance guarantee (`lemma:keeping_distance`, `boundaryConstC`, `probReal_keeping_distance_ge`).
- `Papers/arxiv-2207.10415/NonConvexConvergence.lean`: Non-convex LB-SGD convergence to an
  $\eta$-KKT point and $O(d / \eta^7)$ sample complexity (`thm:non-convex`,
  `nonconvex_minNormGradIdx_epsKKT_of_good`, `probReal_nonConvex_convergence_ge`,
  `nonconvex_sample_complexity_le`) with a `Fin 2` witness.
- `Papers/arxiv-2207.10415/ConvexConvergence.lean`: Step-weighted iterate `weightedAvgIterate`,
  convex LB-SGD convergence and $O(d / \eta^6)$ sample complexity (`thm:convex`,
  `convex_round_convergence_of_good`, `probReal_convex_convergence_ge`,
  `convex_sample_complexity_le`) with a `Fin 2` witness.
- `Papers/arxiv-2207.10415/StronglyConvexConvergence.lean`: Geometric barrier schedule `etaSchedule`,
  multi-round restart strongly-convex LB-SGD convergence, and $\widetilde{O}(d / (\mu \eta^5))$
  sample complexity (`thm:str-convex`, `strConvex_rounds_convergence_of_good`,
  `probReal_strConvex_multiRound_ge`, `strConvex_total_samples_le`) with a `Fin 2` witness.
- `Papers/arxiv-2207.10415/ZerothOrderEstimator.lean`: Uniform-sphere two-point gradient estimator
  `zerothOrderGradEst` over `uniformSphereNoiseMeasure`, unbiasedness with respect to ball smoothing
  `NonsmoothOptimization.ballSmoothedFun` (`lemma:G`, `integral_zerothOrderGradEst_eq`), $O(\nu^2)$
  value bias, $O(\nu)$ gradient bias (`eq:bias`, `norm_gradient_ballSmoothedFun_sub_le`), and $L^2$
  variance bound (`eq:variance`, `integral_norm_sq_zerothOrderGradEst_sub_le`).
- `Papers/arxiv-2207.10415/ZerothOrderConcentration.lean`: Safe spherical sampling radius
  `safeSampleRadius`, query strict feasibility, sub-Gaussian vector concentration, and Chebyshev
  $L^2$ batch concentration (`probReal_zerothOrder_nonConvex_goodStep_ge`,
  `probReal_zerothOrder_convex_goodStep_ge`, `probReal_zerothOrder_nonConvex_chebyshev_goodStep_ge`,
  `probReal_zerothOrder_convex_chebyshev_goodStep_ge`).
- `Papers/arxiv-2207.10415/ZerothOrderTrajectory.lean`: Single-round and multi-round Markov
  trajectories (`zerothOrderTraj`, `zerothOrderMultiRoundStart`) and stopped-filtration probability
  lifting across product measures (`zerothOrderTrajMeasure`, `zerothOrderMultiRoundMeasure`).
- `Papers/arxiv-2207.10415/ZerothOrderSafeConvergence.lean`: End-to-end safe zeroth-order LB-SGD
  convergence (`corollary:zeroth-order`) in non-convex, convex, and strongly-convex regimes under
  both sub-Gaussian ($O(d^3 / \eta^{7,6,5})$) and Chebyshev ($O(d^2 / (\eta^{7,6,5} \delta))$) noise
  models, plus a concrete `Fin 2` Rademacher witness (`exists_zerothOrder_safeConvergence_fin2_witness`).
- `Papers/arxiv-2207.10415/Benchmarks.lean`: Formalizations of the synthetic box, Rosenbrock-ball,
  and non-convex Gaussian-ellipsoid constrained programs (Section 5.1) and the discounted
  constrained MDP reduction `ConstrainedMDP.toBarrierProgram` (Section 5.2, `eq:rl-objective`).
- `Papers/arxiv-2207.10415/ErrataCounterexamples.lean` and
  `Papers/arxiv-2207.10415/ErrataBoundaryZerothOrder.lean`: Genuine-carrier counterexamples for all
  eight compiled-source discrepancies documented in `## Formalization Notes`.

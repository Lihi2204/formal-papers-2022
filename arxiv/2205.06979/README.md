# Distributed Coordination for Seeking the Optimal Nash Equilibrium of Aggregative Games (`arXiv:2205.06979`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Xiaoyu Ma, Jinlong Lei, Peng Yi, and Jie Chen, *"Distributed coordination for seeking the optimal Nash equilibrium of aggregative games"* (`arXiv:2205.06979`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All items below refer to the compiled LaTeX source `equilibrium0407.tex`
(`arXiv:2205.06979`, Xiaoyu Ma, Jinlong Lei, Peng Yi, and Jie Chen, *Distributed coordination for
seeking the optimal Nash equilibrium of aggregative games*). Every discrepancy is accompanied by a
compiling formal counterexample on canonical carriers in `Papers/arxiv_2205_06979/Witnesses.lean`.

### 1. Communication Graph Consensus Contraction (Assumption 4, Section II, lines 426–430)

- **Source statement**: Assumption 4 requires only that the communication graph
  $\mathcal{G}$ be undirected and connected and that the weighted adjacency matrix $W$ be
  nonnegative and doubly stochastic ($W \mathbf{1}_N = \mathbf{1}_N$, $\mathbf{1}_N^T W = \mathbf{1}_N^T$).
  In Section III (line 604), the proof of Proposition 2 invokes $\rho < 1$, where $\rho$ is the
  spectral radius / consensus contraction factor of $W - \mathbf{1}_N \mathbf{1}_N^T / N$.
- **Note**: An undirected, connected, nonnegative doubly stochastic matrix without self-loops
  can be periodic (bipartite), in which case $\rho = 1$ and consensus tracking fails to contract.
- **Counterexample & formalization**: In `Papers/arxiv_2205_06979/Witnesses.lean`,
  `bipartiteSwapMatrix = !![(0 : ℝ), 1; 1, 0]` (`bipartiteSwapMatrix_properties`) is proven to be
  undirected, connected, and doubly stochastic while having `1 ≤ consensusFactor 1 bipartiteSwapMatrix`.
  `GraphAssumptions` (`Papers/arxiv_2205_06979/Assumptions.lean`) includes the explicit contraction
  condition `contraction : consensusFactor m W < 1`.

### 2. Forward-Euler Contraction for Merely Monotone Operators (Proposition 2, Section III, lines 523, 545–552)

- **Source statement**: Proposition 2 states that when $0 < \gamma_0 < 1/(L_F + \eta_0 L_1)$, the
  $(\eta_k \mu_g)$-strongly monotone and $(L_F + \eta_k L_1)$-Lipschitz map $T_k = F + \eta_k \nabla g$
  satisfies
  $$\|x^k - \gamma_k T_k(x^k) - (x_{\eta_k}^* - \gamma_k T_k(x_{\eta_k}^*))\| \le (1 - \gamma_k \eta_k \mu_g) \|x^k - x_{\eta_k}^*\|,$$
  giving the $(1, 1)$ matrix entry $H_{k,11} = 1 - \gamma_k \eta_k \mu_g$.
- **Note**: Because $F$ is assumed merely monotone rather than cocoercive, expanding
  $\|(x - y) - \gamma_k (T_k x - T_k y)\|^2$ yields the sharp Euler contraction factor
  $\sqrt{1 - 2\gamma_k \eta_k \mu_g + \gamma_k^2 (L_F + \eta_k L_1)^2}$, which strictly exceeds
  $1 - \gamma_k \eta_k \mu_g$ whenever $\gamma_k (L_F + \eta_k L_1)^2 > 2\eta_k \mu_g - \gamma_k \eta_k^2 \mu_g^2$.
- **Counterexample & formalization**: In `Papers/arxiv_2205_06979/Witnesses.lean`,
  `skewRotGameF` ($f_i(u, v) = 2(u_0 v_1 - u_1 v_0)$) paired with `sepQuadSocialG`
  (`skewRotGameF_violates_naive_prop2`) satisfies all standing assumptions and
  $0 < \gamma_0 < 1/(L_F + \eta_0 L_1)$ yet strictly violates Proposition 2's $1 - \gamma_k \eta_k \mu_g$
  bound at $k = 1$. In `Papers/arxiv_2205_06979/Algorithm.lean`, `errorVec_succ_le_sharp` proves the
  exact recursion with `eulerContract`, and `errorVec_succ_le` establishes the linear-rate recursion
  with $H_{k,11} = 1 - \theta \gamma_k \eta_k \mu_g$ ($\theta = 7/8$) under the small-gain quadratic
  condition $\gamma_k (L_F + \eta_k L_1)^2 \le (2 - 2\theta) \eta_k \mu_g$.

### 3. Stepsize Condition `max` vs. `min` and $L_2 = 0$ Case (Equation (16), Section III, lines 732–737)

- **Source statement**: Equation (16) writes
  $$0 < \gamma_0 < \max\left\{\frac{1}{L_F+\eta_0 L_1}, \frac{1-\rho}{\eta_0\mu_g+2(L_F+\eta_0L_1)}, \frac{1-\rho}{\eta_0\mu_g+4L_2\eta_0}, \frac{-c_2+\sqrt{c_2^2+4c_1c_3\eta_0}}{2c_1}\right\},$$
  whereas the proof (lines 761, 763, 774, 797) requires $\gamma_0$ to be strictly smaller than all
  four expressions simultaneously, and $c_1 = 0$ when $L_2 = 0$.
- **Counterexample & formalization**: `stepsize_max_threshold_exceeds_inv_L`
  (`Papers/arxiv_2205_06979/Witnesses.lean`) verifies that for $\eta_0 = 1/100$, the third branch
  equals $40/3 > 10 > 1/(L_F + \eta_0 L_1) = 50/51$. `StepsizeCondition`
  (`Papers/arxiv_2205_06979/Convergence.lean`) enforces all four upper bounds simultaneously and
  states the fourth condition in polynomial form $c_1 \gamma_0^2 + c_2 \gamma_0 < c_3 \eta_0$ so
  that $L_2 = 0$ ($c_1 = 0$) is covered without division by zero.

### 4. Unweighted Euclidean 2-Norm Contraction in Main Theorem Part (1) (Section III, lines 739, 766–771)

- **Source statement**: Main Theorem part (1) claims that for all $k \ge 1$,
  $\|\Delta_{k+1}\| \le (1 - 0.5\gamma_k \eta_k \mu_g)\|\Delta_k\| + \Theta \Gamma_{k-1}$ in the
  unweighted Euclidean 2-norm, deducing $\|\hat{H}_k\|_2 < \alpha_k$ from $\hat{H}_{k,ii} < \alpha_k$
  and $\det(\alpha_k I - \hat{H}_k) > 0$.
- **Note**: Because $\hat{H}_k$ is nonsymmetric, positivity of the principal minors of
  $\alpha_k I - \hat{H}_k$ implies $\rho(\hat{H}_k) < \alpha_k$ for the spectral radius rather than
  $\|\hat{H}_k\|_2 < \alpha_k$ for the induced Euclidean 2-norm. When $L_2 \|W - I_N\|$ is large
  (such as $L_2 = 100$), off-diagonal coupling amplifies $\|\Delta_k\|_2$ in a single step even
  when all hypotheses of `StepsizeCondition` hold.
- **Counterexample & formalization**: `consensusCoupledG_violates_unweighted_norm_part1`
  (`Papers/arxiv_2205_06979/Witnesses.lean`) constructs `consensusCoupledG 100` on `antiLazyMatrixW`,
  verifies all standing assumptions and `StepsizeCondition`, and shows that the unweighted
  Euclidean 2-norm inequality (`WithLp.toLp 2 (errorVec ...)`) fails at $k = 1$. Main Theorem
  parts (2) and (3) (`tendsto_errorVec_zero` and `tendsto_algIterates_optimalNE` in
  `Papers/arxiv_2205_06979/Convergence.lean`) hold unconditionally via the diagonally rescaled
  $\ell^\infty$ Lyapunov norm `weightedErrorNorm` (`norm_errorVec_succ_le_weighted_tail`).

### 5. Joint $C^1$ Regularity Clarification (Assumptions 1(b) and 3(a), lines 341, 402)

- **Source statement**: Assumption 1(b) states separate continuous differentiability of
  $f_i(\cdot, \beta)$ and $f_i(x_i, \cdot)$, and Assumption 3(a) states that $g(\mathbf{x})$ is
  differentiable while invoking partial gradients $\nabla_1 g_i$ and $\nabla_2 g_i$.
- **Clarification**: Separate continuous differentiability in each variable does not in general
  imply joint differentiability or the multivariable chain rule for composite maps
  $u \mapsto f_i(u, \bar{x}(u, x_{-i}))$ and $\mathbf{x} \mapsto \sum_i g_i(x_i, \bar{x})$.
  Accordingly, `GameRegularity` and `SocialCostAssumptions` (`Papers/arxiv_2205_06979/Assumptions.lean`)
  require joint $C^1$ regularity `ContDiff ℝ 1 (Function.uncurry (f i))` and
  `ContDiff ℝ 1 (Function.uncurry (g i))`.

### 6. Minor Notational Typos in Section IV Numerical Setup (lines 842, 859, 865)

- Line 842 writes $d = [d_1, \dots, d_m]^T$ for the $N$-player demand vector $d = [d_1, \dots, d_N]^T$.
- Line 859 writes $\mathbf{U} = I_N \otimes U + \frac{2}{N} \mathbf{1}_N \mathbf{1}_N^T \otimes I_m C_2$,
  whereas the quadratic form of $\sum_{i=1}^N (C_{2i}\bar{x})^T x_i$ has $(i, j)$-block
  $\frac{1}{N}(C_{2i} + C_{2j}^T)$.
- Line 865 states $p(\bar{x}) = 0.15$ for time instants $2\text{--}3$ (constant price offsets
  $b_{1,2} = b_{1,3} = 0.15$). These minor typos in the simulation description do not affect the
  analytical EV cost functions (`evGameCost`, `evSocialCost` in `Papers/arxiv_2205_06979/Witnesses.lean`).

## Source & Attribution

- **Title**: *Distributed coordination for seeking the optimal Nash equilibrium of aggregative games*
- **Author(s)**: Xiaoyu Ma, Jinlong Lei, Peng Yi, Jie Chen
- **Copyright**: Copyright © 2022 Xiaoyu Ma, Jinlong Lei, Peng Yi, Jie Chen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.06979 (`arXiv:2205.06979v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary of Results

All analytical definitions, standing assumptions, variational inequality reformulations, algorithm dynamics, tracking invariants, Lyapunov convergence estimates, and numerical-study model definitions from `equilibrium0407.tex` (Sections I–IV and the Appendix) are formalized under standard Lean axioms:

- **Variational inequality & Tikhonov trajectory (`Papers/arxiv_2205_06979/Assumptions.lean`)**:
  - Strategy space `StrategySpace m := EuclideanSpace ℝ (Fin m)` and joint profile space `ProfileSpace N m := PiLp 2 fun _ : Fin N ↦ StrategySpace m`, with aggregate averaging `avgVec`, stacked replication `repVec`, and Kronecker consensus identities (`repVec_avgVec_eq_kronIdMap`, `sub_repVec_avgVec_eq_kronIdMap`).
  - Nash equilibrium characterization via unconstrained variational inequalities (`isNashEquilibrium_iff_isVariationalInequalitySol`, `isNashEquilibrium_iff_eq_zero`; Section II, Proposition 1).
  - Strong monotonicity and Lipschitz continuity of the Tikhonov-regularized mapping $F + \eta \nabla g$ (`isStronglyMonotoneOperatorOn_gameMapF_add_smul_socialGradG`, `lipschitz_gameMapF_add_smul_socialGradG`; Section III, Lemma 2).
  - Closedness and convexity of the Nash equilibrium set (`isClosed_nashEqSet`, `convex_nashEqSet`), unique existence of the optimal Nash equilibrium (`existsUnique_optimalNE`, `optimalNE`), convergence of the Tikhonov trajectory $\mathbf{x}_{\eta_k}^* \to \mathbf{x}^*$ (`tendsto_tikhonovPt`; Section III, Lemma 3(a) and Appendix), and the stepwise drift bound $\|\mathbf{x}_{\eta_k}^* - \mathbf{x}_{\eta_{k-1}}^*\| \le (C/\mu_g)|1 - \eta_{k-1}/\eta_k|$ (`norm_tikhonovPt_sub_le`; Section III, Lemma 3(b)).
- **Distributed algorithm & one-step error matrix recursion (`Papers/arxiv_2205_06979/Algorithm.lean`)**:
  - Distributed Tikhonov-regularized gradient tracking algorithm (`AlgState`, `algInit`, `algStep`, `algIterates`; Section III, Algorithm 1).
  - Dynamic average tracking invariants $\bar{v}^k = \bar{x}^k$ and $\bar{y}^k = \overline{\nabla_2 g(\mathbf{x}^k, \mathbf{v}^k)}$ (`avgVec_v_eq_avgVec_x`, `avgVec_y_eq_avgVec_grad2`; Section III, Lemma 1).
  - Exact one-step error matrix recursion `errorVec_succ_le_sharp` using the forward-Euler contraction factor `eulerContract`, and the linear-rate recursion `errorVec_succ_le` (Section III, Proposition 2).
- **Convergence to the optimal Nash equilibrium (`Papers/arxiv_2205_06979/Convergence.lean`)**:
  - Polyak's diminishing-gain scalar recurrence (`Optimization.tendsto_zero_of_le_one_sub_mul_add_of_tail` in `PaperLib/Optimization/FirstOrder/PolyakRecurrence.lean`; Section III, Lemma 4).
  - Repaired quadratic stepsize condition `StepsizeCondition` (Equation (16)), tail weighted $\ell^\infty$ Lyapunov contraction `norm_errorVec_succ_le_weighted_tail`, convergence of all three error metrics `tendsto_errorVec_zero`, and convergence of the primal iterates $\mathbf{x}^k \to \mathbf{x}^*$ (`tendsto_algIterates_optimalNE`; Section III, Main Theorem).
- **Non-vacuity benchmark, EV charging model & formalization notes counterexamples (`Papers/arxiv_2205_06979/Witnesses.lean`)**:
  - Concrete two-player aggregative game (`benchmarkGameF`, `benchmarkSocialG`, `benchmarkMatrixW`) jointly inhabiting all standing assumptions (`exists_joint_standing_assumptions_witness`) with end-to-end convergence (`tendsto_algIterates_benchmark_optimalNE`).
  - Section IV electric vehicle charging game and social objective definitions (`evGameCost`, `evSocialCost`, `evPaperParams`, `partialGrad1_evGameCost`).
  - Compiling formal counterexamples for the four analytical statement discrepancies documented in `## Formalization Notes`. Empirical simulation figures in Section IV (`gradient.eps`, `opt.eps`, `trajectory5.eps`) are outside formal theorem scope.

## File Map

- [`Papers/arxiv_2205_06979/Assumptions.lean`](Papers/arxiv_2205_06979/Assumptions.lean): carriers, standing assumptions, variational inequality reformulation (Proposition 1), regularized monotonicity (Lemma 2), and Tikhonov trajectory properties (Lemma 3).
- [`Papers/arxiv_2205_06979/Algorithm.lean`](Papers/arxiv_2205_06979/Algorithm.lean): Algorithm 1, dynamic average tracking (Lemma 1), and one-step error matrix recursions (Proposition 2).
- [`Papers/arxiv_2205_06979/Convergence.lean`](Papers/arxiv_2205_06979/Convergence.lean): `StepsizeCondition`, weighted Lyapunov contraction, and Main Theorem convergence to `optimalNE`.
- [`Papers/arxiv_2205_06979/Witnesses.lean`](Papers/arxiv_2205_06979/Witnesses.lean): joint non-vacuity witness, Section IV EV model, and counterexamples to statement discrepancies.
- `## Formalization Notes`: detailed documentation of source statement discrepancies and formal repairs.
- [`PaperLib/Optimization/FirstOrder/PolyakRecurrence.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/FirstOrder/PolyakRecurrence.lean): reusable formalization of Polyak's diminishing-gain scalar recurrence (Lemma 2.2.3).

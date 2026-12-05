# A Hybrid Level-Based Learning Swarm Algorithm with Mutation Operator for Portfolio Optimization

Formalization in Lean 4 (`v4.36.0`, `module` system) of **Massimiliano Kaucic, Filippo
Piccotto, Gabriele Sbaiz, and Giorgio Valentinuz**, *A hybrid level-based learning swarm algorithm
with mutation operator for solving large-scale cardinality-constrained portfolio optimization
problems* (`arXiv:2206.14760v1`).

## Formalization Notes

Source: Massimiliano Kaucic, Filippo Piccotto, Gabriele Sbaiz, and Giorgio Valentinuz,
*A hybrid level-based learning swarm algorithm with mutation operator for solving large-scale
cardinality-constrained portfolio optimization problems*, `arXiv:2206.14760v1`
(`ArXiv_KPS.tex`).

All counterexamples below satisfy the standing assumptions of `arXiv:2206.14760v1` ($n \ge 2$,
symmetric positive definite covariance matrix $C$, $0 < l_i < u_i \le 1$, and $TR \in [0, 1]$) on
`EuclideanSpace ℝ (Fin n)`.

---

### 1. Proposition 3.4 (Section 3.3; Appendix A)

- **Source statement (`arXiv:2206.14760v1`, Eq. (3.13))**: For $\vec y \in \mathbb{R}^n$
  ($n \ge 2$) and coordinatewise closed convex subsets $\mathcal{C}_i \subset \mathbb{R}_+$, the
  optimal cardinality-$k$ support $K$ minimizing $\frac{1}{2}\|\vec x_K - \vec y\|^2$ subject to
  $x_i \in \mathcal{C}_i$ ($i \in K$) is stated to be the set $K^*$ of indices of the $k$ largest
  components of $\vec y$. In Appendix A, the proof treats the optimal value function
  $f(\pi_K(\vec y))$ as a single coordinate-symmetric map across supports, which implicitly assumes
  a uniform coordinate constraint $\mathcal{C}_i = \mathcal{C}$.
- **Note**: When $\mathcal{C}_i = [l_i, u_i]$ varies across assets $i$, selecting
  the $k$ largest entries of $\vec y$ need not minimize the distance because a slightly larger
  $y_i$ can be far from $[l_i, u_i]$ while a slightly smaller $y_j$ lies inside $[l_j, u_j]$.
- **Lean counterexample**: `Papers.arxiv_2206_14760.erratum_prop_proj_varying_C` in
  `Papers/arxiv_2206_14760/CardinalitySupport.lean` ($n = 2$, $k = 1$, $\vec y = (0.3, 0.25)$,
  $\mathcal{C}_0 = [0.6, 1.0]$, $\mathcal{C}_1 = [0.2, 1.0]$: $y_1 < y_0$ so $K^* = \{0\}$, yet
  every $x_0 \in \mathcal{C}_0$ gives $\frac{1}{2}\|x_{\{0\}} - y\|^2 \ge 0.07625 > 0.045 =
  \frac{1}{2}\|x_{\{1\}} - y\|^2$ at $x_{1,1} = 0.25 \in \mathcal{C}_1$).
- **Formalized statement**: `Papers.arxiv_2206_14760.prop_proj_uniform_nonneg` (with exchange lemma
  `Papers.arxiv_2206_14760.prop_proj_exchange`) proves that top-$k$ support selection is optimal
  whenever all coordinates share a common subset $C \subseteq [0, \infty)$ (such as the uniform box
  bounds $l_i = 0.001, u_i = 0.05$ used in Section 4).

---

### 2. Proposition 3.5 (Section 3.3; Appendix A)

- **Source statement (`arXiv:2206.14760v1`, Problems (2.11) and (3.16))**:
  States that optimization over $\vec x \in \mathcal{B}(K^*)$ with $\psi(\vec x) \le 0$ is
  equivalent to the mixed-integer problem (2.11) over $\mathcal{F}$, reconstructing the
  binary indicator via $\delta^*_i = 1$ if $i \in K^*$ and $0$ otherwise.
- **Statement discrepancies**:
  1. **Zero coordinates inside $K^*$**: A point $\vec x^* \in \mathcal{B}(K^*)$ may have
     $x^*_i = 0$ for some $i \in K^*$. Setting $\delta^*_i = 1$ on all $i \in K^*$ then violates
     the lower box bound $\delta^*_i l_i \le x^*_i$ whenever $l_i > 0$
     (`Papers.arxiv_2206_14760.erratum_prop_equiv_delta_one_on_K`: $n = 2$, $k = 2$,
     $K^* = \{0, 1\}$, $l = (0.1, 0.1)$, $u = (1, 1)$, $\mu = (1, -1)$, $C = I_2$,
     $\vec x_0 = (1, 0)$, $TR = 1$, where $\vec x^* = (1, 0)$ uniquely minimizes Problem (3.16)
     while $\delta^* = (1, 1)$ violates Eq. (2.8) at $i = 1$).
  2. **Fixed support $K^*$**: If a single $k$-element support $K^*$ is fixed before solving
     Problem (2.11) (e.g. from the top-$k$ entries of $\vec x_0$), the global optimum of
     Problem (2.11) can lie on a different cardinality-$k$ support
     (`Papers.arxiv_2206_14760.erratum_prop_equiv_fixed_K`: $n = 3$, $k = 2$,
     $l = (0.1, 0.1, 0.1)$, $u = (1, 1, 1)$, $\mu = (1, 0, 10)$, $C = I_3$,
     $\vec x_0 = (0.6, 0.4, 0)$, $TR = 1$).
- **Formalized statement**: `Papers.arxiv_2206_14760.prop_equiv_repaired` proves exact global
  equivalence between Problem (2.11) over `mixedFeasibleSet` and minimizing `portfolioObj` over
  `cardSemiContSimplexSet k l u` intersected with `SatisfiesTurnover`, using the active support
  selector $\delta^*_i = \mathrm{decide}(x^*_i \neq 0)$.

---

### 3. Proposition 3.7 (Section 3.3; Appendix A)

- **Source statement (`arXiv:2206.14760v1`, Eqs. (3.18)–(3.19))**:
  When $\mathcal{B}(K^*) \neq \emptyset$, defines $K^{**} = \{i \in K^* : y_i > 0\}$ and states that
  the orthogonal projection $P_{\mathcal{B}}(\vec y)$ onto the semi-continuous union of faces
  $\mathcal{B}(K^*)$ is obtained on the single face $K^{**}$ by solving Eq. (3.19)
  for $\eta^* \in \mathbb{R}$.
- **Statement discrepancies**:
  1. **Infeasible box-simplex on $K^{**}$**: Even when $\mathcal{B}(K^*)$ is nonempty, the subset
     $K^{**}$ can satisfy $\sum_{i \in K^{**}} u_i < 1$, so no $\eta^* \in \mathbb{R}$ solves Eq.
     (3.19) on $K^{**}$
     (`Papers.arxiv_2206_14760.erratum_proj_beck_infeasible_Kstarstar`: $n = 2$,
     $K^* = \{0, 1\}$, $l = (0.1, 0.1)$, $u = (0.8, 0.8)$, $\vec y = (0.9, 0)$).
  2. **Suboptimality of the single face $K^{**}$**: Even when the box-simplex on $K^{**}$ is
     nonempty, forcing $x_i \ge l_i$ on every $i \in K^{**}$ can yield strictly larger Euclidean
     distance to $\vec y$ than projecting onto a proper sub-face $S \subsetneq K^{**}$ where small
     positive coordinates are set to $0$
     (`Papers.arxiv_2206_14760.erratum_proj_beck_suboptimal_Kstarstar`: $n = 2$,
     $K^* = \{0, 1\}$, $l = (0.4, 0.4)$, $u = (1, 1)$, $\vec y = (0.99, 0.01)$).
- **Amended theorems**: `Papers.arxiv_2206_14760.exists_nearest_cardBoxSimplexSet_face`,
  `Papers.arxiv_2206_14760.projCardBoxSimplex`, and
  `Papers.arxiv_2206_14760.proj_cardBoxSimplexSet_via_faces` in
  `Papers/arxiv_2206_14760/BoxProjection.lean` characterize the exact Euclidean projection onto
  $\mathcal{B}(K^*)$ as the minimum-distance KKT water-filling projection `projOnFace S l u y` over
  all nonempty faces $S \subseteq K^*$.

---

### 4. Proposition 3.8 (Section 3.3, Self-Adaptive Penalty Equivalence)

- **Source statement (`arXiv:2206.14760v1`, Eq. (3.20) and Proposition 3.8)**: States
  that $\min_{\vec x \in \mathcal{B}} F(\vec x)$ with $F$ defined in Eq. (3.20) is
  equivalent to Problem (3.16) ($\min_{\vec x \in \mathcal{B},\, \psi(\vec x) \le 0}
  f(\vec x)$) without stating nondegeneracy conditions on the swarm parameters
  $(f^{min}, f^{max}, \psi^{max}, R_f)$.
- **Statement discrepancies**:
  1. **Zero feasibility ratio ($R_f = 0$)**: When no swarm particle satisfies the turnover
     constraint, Eq. (3.20) sets $f(\check{\vec z}) = f^{max}$ and $R_f = 0$, giving
     $F(\vec y) = 1$ on infeasible swarm particles while every turnover-feasible portfolio
     $\vec x \in \mathcal{B}$ with $f(\vec x) > f^{max}$ receives $F(\vec x) = \hat{f}(\vec x) > 1$;
     thus global minimizers of $F$ on $\mathcal{B}$ can be strictly infeasible
     (`Papers.arxiv_2206_14760.erratum_selfAdaptivePenalty_zero_Rf` in
     `Papers/arxiv_2206_14760/SelfAdaptivePenalty.lean`).
  2. **Zero maximum swarm violation ($\psi^{max} = 0$)**: When all swarm particles satisfy the
     turnover constraint (e.g. after Section 3.4 feasible initialization), the piecewise definition
     of $\Psi$ in Section 3.3 sets $\Psi(\vec y) = 0$ identically, so any out-of-swarm infeasible
     portfolio $\vec y \in \mathcal{B}$ with $f(\vec y) \le f(\check{\vec z})$ receives
     $F(\vec y) = \hat{f}(\check{\vec z})$ and can tie the global minimum of $F$ on $\mathcal{B}$
     (`Papers.arxiv_2206_14760.erratum_selfAdaptivePenalty_zero_psiMax`).
- **Amended theorems**: `Papers.arxiv_2206_14760.prop_selfAdaptivePenalty_global_equiv` proves
  exact global equivalence over `cardBoxSimplexSet K l u` whenever $f^{min} < f^{max}$,
  $\psi^{max} > 0$, and the swarm contains a turnover-feasible reference point in
  `cardBoxSimplexSet K l u` ($R_f > 0$); `Papers.arxiv_2206_14760.prop_selfAdaptivePenalty_swarm_equiv`
  proves within-swarm equivalence under $f^{min} < f^{max}$ and $R_f > 0$ (even when
  $\psi^{max} = 0$).

---

### 5. Monotonicity of $p_{swap}(g)$ (Section 3.2, Eq. (3.11))

- **Source statement (`arXiv:2206.14760v1`, Section 3.2 and Eq. (3.11))**: The prose in Section 3.2
  states that for each particle in $L_1$, the probability $p_{swap}(g)$ of applying the generalized
  swap operator decreases as the iteration counter $g$ increases, while Eq. (3.11) writes
  $p_{swap}(g) = \frac{1}{1 + \exp(-0.005 \cdot g)}$.
- **Note**: With the negative exponent $-0.005 \cdot g$, the logistic expression
  $(1 + \exp(-0.005 g))^{-1}$ is strictly increasing on $\mathbb{R}$, rising from $0.5$ at $g = 0$
  toward $1$ as $g \to \infty$.
- **Counterexample and formalization**: `Papers.arxiv_2206_14760.erratum_pSwap_strictMono` in
  `Papers/arxiv_2206_14760/Algorithm.lean` proves `StrictMono pSwap`, while
  `Papers.arxiv_2206_14760.pSwapDecreasing` (`1 / (1 + exp(0.005 * g))`) and
  `Papers.arxiv_2206_14760.pSwapDecreasing_strictAnti` /
  `Papers.arxiv_2206_14760.pSwapDecreasing_mem_Ioc` establish strict antitonicity into
  $(0, 0.5]$ for $g \ge 0$.

## Source & Attribution

- **Title**: *A hybrid level-based learning swarm algorithm with mutation operator for solving
  large-scale cardinality-constrained portfolio optimization problems*
- **Author(s)**: Massimiliano Kaucic, Filippo Piccotto, Gabriele Sbaiz, Giorgio Valentinuz
- **Copyright**: Copyright © 2022 Massimiliano Kaucic, Filippo Piccotto, Gabriele Sbaiz, Giorgio
  Valentinuz (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2206.14760> (`arXiv:2206.14760v1`, 2022-06-29; `arXiv math.OC
  (2022)`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (<https://creativecommons.org/licenses/by/4.0/>, legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2206_14760.lean` and
  `Papers/arxiv_2206_14760/*.lean`) and companion `README.md` are an AI-generated
  mathematical formalization adapted from the `arXiv:2206.14760v1` preprint under CC BY 4.0. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

- **Covered theory and algorithmic structures**:
  - **Section 2 (`Defs.lean`)**: Mean-variance portfolio return `portfolioReturn`, quadratic
    covariance risk `portfolioRisk`, portfolio dominance `IsPortfolioPreferred`, classical and
    modified Sharpe ratios `sharpeRatio` / `modifiedSharpeRatio` (defined directly via `Real.sign`
    and real exponentiation, with preference coherence across both positive and negative excess
    returns), and constrained feasible sets `mixedFeasibleSet`, `cardBoxSimplexSet`, and
    `cardSemiContSimplexSet`.
  - **Section 3.3 & Appendix A (`CardinalitySupport.lean`, `BoxProjection.lean`)**: Support masking
    `maskSupport`, coordinate projection/embedding `projSubset` / `embedSubset`, uniform nonnegative
    optimality of top-$k$ support selection `prop_proj_uniform_nonneg`, global mixed-integer to
    semi-continuous equivalence `prop_equiv_repaired`, hyperrectangle clamping `boxClamp`
    (`isMinOn_boxClamp`), and face-by-face water-filling projection `projOnFace` /
    `projCardBoxSimplex` / `proj_cardBoxSimplexSet_via_faces` built on
    `BoxProjection.boxSimplexProj`.
  - **Section 3.3 & Appendix B (`SelfAdaptivePenalty.lean`, `L1Penalty.lean`)**: Self-adaptive
    turnover penalty `selfAdaptivePenalty`, global equivalence over `cardBoxSimplexSet`
    (`prop_selfAdaptivePenalty_global_equiv`) and within-swarm equivalence
    (`prop_selfAdaptivePenalty_swarm_equiv`), exact $\ell_1$-penalty `l1Penalty`, zero-violation
    characterization `l1CV_zero_iff_mem_mixedFeasibleSet`, adaptive schedules `updateEps0` /
    `updateEpsI`, binary update `l1UpdateDelta`, and weight normalization `l1RefineWeights`.
  - **Sections 3.1, 3.2, 3.4 (`Algorithm.lean`)**: ALLSO level sizes `levelSize` / `lastLevelSize`
    (`sum_levelSizes`), two-exemplar velocity update bridged to `ParticleSwarm.nextVel`
    (`allsoVelUpdate_eq_particleSwarm_nextVel`), velocity clamping `clampVel`, adaptive indicators
    `aggregationIndicator`, `relativeImprovement`, `updateNumLevels`, `boundNumLevels`, `allsoPhi`,
    single and multi-swap mutation (`swapWeight`, `applySwapPair`, `applyMultiSwap`,
    `applyMultiSwap_mem_box_and_card_le`), refinement perturbation `refineDelta` /
    `refineMutation_mem_box_and_card_le`, swap schedule `pSwap` vs `pSwapDecreasing`, neighborhood
    rebalancing initialization `rebalanceInit` (`rebalanceInit_mem_mixedFeasibleSet`), and projected
    penalty-selection step invariants (`allsoProjectedPos`, `allsoPenaltySelect`).
  - **Section 4 (`Performance.lean`)**: Benchmark box-simplex feasibility witnesses for S&P 500,
    Russell 2000, Russell 3000, and MSCI World (`orlib_boxSimplex_feasible_witness`,
    `msci_boxSimplex_feasible_witness`), self-financing drifted weights `driftedWeights`, piecewise
    transaction cost schedule `segmentCost` / `transactionCost`, and ex-post performance measures
    (`exPostSharpe`, `omegaRatio`, `netWealth`, `portfolioCAGR`, `drawdown`, `costImpactPct`,
    `exPost_performance_witness`).
- **Out-of-scope empirical content**: Stochastic solver runs, historical OR-Library / MSCI price
  series, and empirical $t$-test tables and convergence plots in Section 4 are numerical
  experiments rather than deductive mathematical claims.

## Module Map

| Source section | Lean module | Main declarations (in `Papers.arxiv_2206_14760`) |
|:--- |:--- |:--- |
| Section 2 | `Papers/arxiv_2206_14760/Defs.lean` | `modifiedSharpeRatio`, `mixedFeasibleSet`, `modifiedSharpeRatio_lt_of_isPortfolioPreferred` |
| Section 3.3 (Propositions 3.4, 3.5), Appendix A | `Papers/arxiv_2206_14760/CardinalitySupport.lean` | `maskSupport`, `prop_proj_uniform_nonneg`, `prop_equiv_repaired` |
| Section 3.3 (Lemma 3.6 / Eq. (3.17), Proposition 3.7), Appendix A | `Papers/arxiv_2206_14760/BoxProjection.lean` | `boxClamp`, `projOnFace`, `projCardBoxSimplex`, `proj_cardBoxSimplexSet_via_faces` |
| Section 3.3 (Eq. (3.20), Proposition 3.8) | `Papers/arxiv_2206_14760/SelfAdaptivePenalty.lean` | `selfAdaptivePenalty`, `prop_selfAdaptivePenalty_global_equiv`, `prop_selfAdaptivePenalty_swarm_equiv` |
| Appendix B | `Papers/arxiv_2206_14760/L1Penalty.lean` | `l1Penalty`, `l1CV_zero_iff_mem_mixedFeasibleSet`, `updateEps0`, `updateEpsI`, `l1RefineWeights` |
| Sections 3.1, 3.2, 3.4 | `Papers/arxiv_2206_14760/Algorithm.lean` | `allsoVelUpdate_eq_particleSwarm_nextVel`, `applyMultiSwap_mem_box_and_card_le`, `rebalanceInit_mem_mixedFeasibleSet` |
| Section 4 | `Papers/arxiv_2206_14760/Performance.lean` | `experiment_box_bounds_feasible`, `driftedWeights_budget`, `transactionCost`, `exPost_performance_witness` |
| Umbrella export | `Papers/arxiv_2206_14760.lean` | Re-exports all seven modules above |
| Discrepancy notes | `## Formalization Notes` | Statement discrepancies, counterexamples, and amended theorems |

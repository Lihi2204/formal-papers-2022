# Lean 4 Formalization: *An Optimal Distributed Algorithm with Operator Extrapolation for Stochastic Aggregative Games*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Tongyu Wang, Peng Yi, Jie Chen, *An Optimal Distributed Algorithm with Operator Extrapolation for Stochastic Aggregative Games*, `arXiv:2205.07003v1`, compiled TeX file `Automatica_OE_AggregativeGame_0301.tex`.

During formalization, three minor statement adjustments were noted and resolved:

1. **Omitted self-loop lower bound in Assumption 1 (used in Lemma 1, Eq. (2))**:
   - *Source statement*: Assumption 1 requires each $W_k$ to be doubly stochastic, every positive edge weight $\omega_{ij,k} > 0$ to satisfy $\omega_{ij,k} \ge \eta$ for a constant $\eta \in (0, 1)$, and the $B$-step union graph to be strongly connected for all $k \ge 0$. Lemma 1 then cites Nedić and Ozdaglar (2009, Proposition 1) for the geometric consensus rate $|[\Phi(k, s)]_{ij} - 1/N| \le \theta \beta^{k-s}$ (Eq. (2)).
   - *Adjustment*: Nedić and Ozdaglar (2009, Assumption 2(b) and Proposition 1) additionally require positive self-loops $\omega_{ii,k} \ge \eta$ for all $i \in \mathcal{N}$ and $k \ge 0$. Without this self-loop condition, periodic bipartite weight sequences satisfy Assumption 1 as written without mixing to $\frac{1}{N}\mathbf{1}\mathbf{1}^\top$. Specifically, for $N = 2$ and constant weight matrix
     $$W_k = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix},$$
     every $W_k$ is doubly stochastic, every positive entry is $1 \ge 1/2$, and every $1$-step union graph ($B = 1$) is strongly connected, yet $\Phi(k, 0)$ alternates between $W_0$ (even $k$) and $\mathbf{I}_2$ (odd $k$), so $|[\Phi(k, 0)]_{0,0} - 1/2| = 1/2$ for all $k \ge 0$, violating Eq. (2) for large $k$.
   - *Formalization & counterexample*: `IsValidGraphSequence` in `Papers/arxiv_2205_07003/Defs.lean` matches the paper's stated Assumption 1 literally (without adding `selfLoop_ge`), and `periodicSwapMatrix_counterexample` in `Papers/arxiv_2205_07003/NedicConsensus.lean` formally proves this counterexample. To make Lemma 1 (`abs_transitionMatrix_sub_inv_le`) and its downstream applications (`proposition2_consensus_aggregate_bound`, `proposition1_expected_bregman_bound`, `theorem1_optimal_convergence_rate`, `corollary1_iteration_complexity`) mathematically sound, the missing self-loop condition is supplied as an explicit hypothesis `hself : ∀ k i, η ≤ W k i i` alongside `IsValidGraphSequence`, and discharged directly for complete-graph instantiations (`remark1_complete_graph_bound`, `lazyCompleteGraph_selfLoop_ge`).

2. **Implicit smoothness–monotonicity ordering $\mu \le L$ in Theorem 1 (Eq. (21)) and Corollary 1**:
   - *Source statement*: Theorem 1 sets $c_0 = 4L/\mu$ and $\alpha_k = \frac{1}{\mu(k + c_0 - 1)}$, and Section 4.4 relies on $c_0 \ge 4$ throughout the convergence analysis.
   - *Adjustment*: The inequality $c_0 = 4L/\mu \ge 4$ holds if and only if $\mu \le L$. Without this condition (for example, a constant pseudo-gradient on a bounded domain where $L = 0$ is admissible while $\mu > 0$), $c_0 = 0$ causes division by zero in $\alpha_1$. Because any $L$-Lipschitz mapping in Assumption 3 is also $\max(L, \mu)$-Lipschitz, assuming $\mu \le L$ is without loss of generality; `theorem1_optimal_convergence_rate` and `corollary1_iteration_complexity` in `Papers/arxiv_2205_07003/Convergence.lean` record this assumption explicitly as `hμL : μ ≤ L`.

3. **Explicit prefactors and $\sqrt{c_e}$ dependence in Corollary 1**:
   - *Source statement*: Corollary 1 states the iteration/communication complexity bound for $\mathbb{E}[\widehat{D}(\bar{\mathbf{x}}, \mathbf{x}^*)] \le \epsilon$ as a bare $\max\big(\frac{L\sqrt{\widehat{D}(\mathbf{x}_1, \mathbf{x}^*)}}{\mu\sqrt{\epsilon}}, \frac{\sqrt{\nu^2 + c_1}}{\mu\sqrt{\epsilon}}, \frac{\sqrt{L}}{\mu\sqrt{\epsilon}}, \frac{c_2 + 4\nu^2}{\mu^2 \epsilon}\big)$ without an asymptotic $\mathcal{O}(\cdot)$ or multiplicative prefactor, and without the factor $\sqrt{c_e}$ in the third term.
   - *Adjustment*: As a literal inequality, the bare $\max(\dots)$ does not hold because of the numerical constants in Theorem 1 (Eq. (21)) and the $c_e$-dependent term $\frac{2c_0(c_0+1)c_e}{\mu(c_0-1)(t+c_0+1)(t+c_0)}$, where $c_e = 4 N \tilde{C} \sum_{i=1}^N L_{f_i} M_i$. In `corollary1_iteration_complexity` (`Papers/arxiv_2205_07003/Convergence.lean`), the bound is repaired to a rigorous inequality by attaching the explicit prefactor `32` to the first, second, and fourth branches and `8 * Real.sqrt (thmCe X Lf η B)` to the third branch (alongside `1 ≤ t`, `μ ≤ L`, and `0 ≤ ν i`), preserving the $\mathcal{O}(\epsilon^{-1/2} + \epsilon^{-1})$ scaling in $\epsilon$.

## Source & Attribution

- **Title**: *An Optimal Distributed Algorithm with Operator Extrapolation for Stochastic Aggregative Games*
- **Author(s)**: Tongyu Wang, Peng Yi, Jie Chen
- **Copyright**: Copyright © 2022 Tongyu Wang, Peng Yi, Jie Chen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.07003 (`arXiv:2205.07003v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes the mathematical definitions, assumptions, lemmas, propositions, main convergence theorem, iteration complexity corollary, and Section 5 Nash–Cournot oligopoly model from Tongyu Wang, Peng Yi, and Jie Chen, *An Optimal Distributed Algorithm with Operator Extrapolation for Stochastic Aggregative Games* (`arXiv:2205.07003v1`, compiled source `Automatica_OE_AggregativeGame_0301.tex`).

- **Axioms**: Every theorem and lemma is proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.
- **Canonical carriers**: Player strategy spaces are modeled on `EuclideanSpace ℝ (Fin m)` and `PiLp 2`, Nash equilibria and variational inequalities use `GameTheory.IsNashEquilibriumOn` and `GameTheory.IsVariationalInequalitySol`, Bregman divergences and mirror-descent updates use `bregmanDivergence` and `Optimization.bregmanProx`, communication weight matrices use `doublyStochastic ℝ (Fin N)`, and stochastic gradient oracles use `IsStochasticSampleGame`, `MeasureTheory.Filtration`, and conditional expectations on probability spaces deriving Eq. (12) from Eq. (1) and Assumption 4.
- **Simulation notes**: Section 5 presents empirical Monte Carlo plots (Figure 1) comparing Algorithm 1 with projected gradient and extra-gradient baselines; the underlying Nash–Cournot oligopoly model, closed-form pseudo-gradients, and structural assumptions are formally verified on both deterministic and stochastic $N = 2, m = 2$ intended-domain instances (`cournot_joint_intended_domain_witness`, `cournot_stochastic_intended_domain_witness`).
- **Source notes**: Three minor adjustments identified during formalization (the explicit `hself : ∀ k i, η ≤ W k i i` self-loop hypothesis in Lemma 1 and downstream bounds with a compiling counterexample `periodicSwapMatrix_counterexample`, the explicit `μ ≤ L` ordering in Theorem 1 and Corollary 1, and the explicit branchwise `32` / `8 * Real.sqrt (thmCe X Lf η B)` prefactors in Corollary 1) are documented in `## Formalization Notes`.

## Module Map

| File | Module | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2205_07003/Defs.lean` | `Papers.arxiv_2205_07003.Defs` | Strategy spaces, aggregation maps, pseudo-gradients, NE–VI equivalence, Assumptions 1–3 and 5, Bregman divergence, Algorithm 1 |
| `Papers/arxiv_2205_07003/NedicConsensus.lean` | `Papers.arxiv_2205_07003.NedicConsensus` | State transition matrices $\Phi(k, s)$, Nedić–Ozdaglar (2009) geometric consensus bound (Lemma 1), periodic-swap counterexample |
| `Papers/arxiv_2205_07003/BregmanAnalysis.lean` | `Papers.arxiv_2205_07003.BregmanAnalysis` | Bregman quadratic bounds and three-point proximal inequality (Lemma 2), feasibility, step bounds, deterministic OE telescope (Lemma 3) |
| `Papers/arxiv_2205_07003/Consensus.lean` | `Papers.arxiv_2205_07003.Consensus` | Consensus tracking expansion and aggregate consensus error bound (Proposition 2) |
| `Papers/arxiv_2205_07003/StochasticOracle.lean` | `Papers.arxiv_2205_07003.StochasticOracle` | First-principles Eq. (1) & Assumption 4 stochastic gradient oracle (`IsStochasticSampleGame`, `StochasticAlgModel`) and derived conditional moment / Eq. (12) bounds |
| `Papers/arxiv_2205_07003/ExpectedDescent.lean` | `Papers.arxiv_2205_07003.ExpectedDescent` | Expected Bregman recursion (Proposition 1) and complete-graph bound (Remark 1) |
| `Papers/arxiv_2205_07003/Convergence.lean` | `Papers.arxiv_2205_07003.Convergence` | Optimal $\mathcal{O}(1/t^2) + \mathcal{O}(1/t)$ convergence rate (Theorem 1) and iteration complexity bound (Corollary 1) |
| `Papers/arxiv_2205_07003/NashCournot.lean` | `Papers.arxiv_2205_07003.NashCournot` | Section 5 Nash–Cournot oligopoly model, verification of Assumptions 1–5, and concrete deterministic & stochastic $N = 2, m = 2$ non-vacuity witnesses |

## Main Formalized Results

All declarations live in `namespace Papers.arxiv_2205_07003`:

- **Game Setup & Assumptions (Section 2)**:
  - `IsValidGraphSequence`, `IsValidPayoffGame`, `IsLipschitzGame`, `IsStronglyMonotoneGame` (Assumptions 1–3 and 5, matching Assumption 1 literally without `selfLoop_ge` and modeling local $C^1$ smoothness on $X_i \times \mathbb{R}^m$ via `ContDiffAt`).
  - `isAggregativeNashEquilibrium_iff_isVariationalInequalitySol`: equivalence between aggregative Nash equilibria (Eq. (1)) and solutions to $\mathrm{VI}(X, \phi)$ (Eq. (4)).
  - `existsUnique_aggregativeNashEquilibrium_of_stronglyMonotone`: existence and uniqueness of the aggregative Nash equilibrium under compact convex strategy sets and strong monotonicity.
- **Distributed Consensus Rate (Section 2.2, Lemma 1)**:
  - `abs_transitionMatrix_sub_inv_le`: Nedić–Ozdaglar (2009, Proposition 1) geometric bound $|[\Phi(k, s)]_{ij} - 1/N| \le \theta \beta^{k-s}$ (Lemma 1, Eq. (2)), with explicit self-loop hypothesis `hself : ∀ k i, η ≤ W k i i`.
  - `periodicSwapMatrix_counterexample`: proof that without the self-loop lower bound $w_{ii,k} \ge \eta$, the two-node periodic swap matrix $W_k = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ satisfies all stated conditions of Assumption 1 (`IsValidGraphSequence`) yet has $|[\Phi(k, 0)]_{0,0} - 1/2| = 1/2$ for all $k \ge 0$.
- **Bregman & Deterministic Operator Extrapolation Analysis (Section 4.1, Lemmas 2–3)**:
  - `bregmanDiv_ge_half_norm_sq`, `jointBregmanDiv_ge_half_norm_sq`, and `bregman_optimality_step_le` (Lemma 2, Eqs. (24)–(26)).
  - `algTrajectory_mem_jointStrategySet`, `norm_localAggOperator_le_gradBound`, and `norm_x_sub_x_succ_le` (feasibility, uniform operator bound, and one-step displacement bound).
  - `deterministic_oe_telescope` (Lemma 3, Eq. (30)): deterministic one-step and multi-step operator extrapolation telescoping inequality.
- **Stochastic Oracle, Expected Bregman Descent & Complete-Graph Specialization (Section 3.1–3.2 & Section 4.2, Assumption 4, Proposition 1 & Remark 1)**:
  - `sampleLocalGrad`, `IsStochasticSampleGame`, `StochasticAlgModel`, `StochasticAlgModel.noise_condExp_zero`, `StochasticAlgModel.condExp_gradNoise_coord_sq_le`, and `StochasticAlgModel.condExp_gradNoise_sq_le` (deriving unbiasedness and the Eq. (12) variance bound from Eq. (1) and Assumption 4).
  - `proposition1_expected_bregman_bound` (Proposition 1, Eq. (17)): expected Bregman recursion coupling primal progress, consensus error, and stochastic variance.
  - `remark1_complete_graph_bound` (Remark 1): specialization to a complete graph ($W_k = \frac{1}{N}\mathbf{1}\mathbf{1}^\top$, $\tilde{C} = 0$), recovering the centralized optimal rate of Kotsalis, Lan, and Li (2020, Theorem 3.3).
- **Consensus Tracking Bound (Section 3.2 & Section 4.3, Proposition 2)**:
  - `vHat_eq_sum_transitionMatrix`, `norm_strategyAggregate_div_sub_vHat_le`, and `proposition2_consensus_aggregate_bound` (Proposition 2, Eq. (19)).
- **Optimal Convergence Rate & Iteration Complexity (Section 3.2 & Section 4.4, Theorem 1 & Corollary 1)**:
  - `theorem1_optimal_convergence_rate` (Theorem 1, Eq. (21)): $\mathbb{E}[\widehat{D}(\mathbf{x}_{t+1}, \mathbf{x}^*)] = \mathcal{O}(1/t^2) + \mathcal{O}(1/t)$ under the step-size and extrapolation schedule $c_0 = 4L/\mu$, $\alpha_k = \frac{1}{\mu(k + c_0 - 1)}$, $\theta_k = (k + c_0 + 1)(k + c_0)$, $\lambda_k = \frac{\theta_{k-1}\alpha_{k-1}}{\theta_k \alpha_k}$ (with explicit `hself` and `hμL : μ ≤ L`), and rate constants `thmC1` (Eq. (22)), `thmC2` (Eq. (23)), and `thmCe`.
  - `corollary1_iteration_complexity` (Corollary 1): $\mathcal{O}(\epsilon^{-1/2} + \epsilon^{-1})$ communication/iteration complexity to reach $\mathbb{E}[\widehat{D}(\mathbf{x}_{t+1}, \mathbf{x}^*)] \le \epsilon$, with explicit prefactor $32$ on the first, second, and fourth branches and $8\sqrt{c_e}$ on the third branch.
- **Nash–Cournot Oligopoly Model (Section 5)**:
  - `cournotCost`, `cournotBox`, `cournotReg`, `lazyCompleteGraph`, `cournot_isValidPayoffGame`, `cournot_isLipschitzGame`, `cournot_isStronglyMonotoneGame`, `lazyCompleteGraph_isValidGraphSequence`, `lazyCompleteGraph_selfLoop_ge`, `cournot_joint_intended_domain_witness`, and `cournot_stochastic_intended_domain_witness`.

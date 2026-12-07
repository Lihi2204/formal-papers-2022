# Formalization of `arXiv:2210.12547v2` (*SurCo: Learning Linear Surrogates For Combinatorial Nonlinear Optimization Problems*)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical discrepancies encountered when formalizing the compiled source of `arXiv:2210.12547v2` (*SurCo: Learning Linear Surrogates For Combinatorial Nonlinear Optimization Problems*), together with compiling Lean counterexamples in [`Counterexamples.lean`](Papers/arxiv_2210_12547/Counterexamples.lean) and amended statements in [`ConnectedComponentsLipschitz.lean`](Papers/arxiv_2210_12547/ConnectedComponentsLipschitz.lean) and [`Applications.lean`](Papers/arxiv_2210_12547/Applications.lean).

### 1. Sign and Optimization Sense in the Concrete 2D Example

- **Compiled location**: Section 4.2 (`04_theoretical_understandings.tex:106` vs. Section 2 Eq. (1) `02_problem.tex:22-24`, `arXiv:2210.12547v2`).
- **Note**: Section 2 specifies minimization $\min_{x \in \Omega(y)} f(x; y)$ (`02_problem.tex:22-24`) and $\hat{x}^*(y) = \arg\min_{x \in \Omega(y)} c(y)^\top x$. Section 4.2 (`04_theoretical_understandings.tex:106`) sets $Y = [0, \pi/2]$, $\Omega = \mathrm{conv}\{(0, 0), (0, 1), (1, 0)\}$, $f(x; y) := (x_1 \cos y + x_2 \sin y)^2$, and $c(y) = (\cos y, \sin y)^\top$, and states that $x^*(y)$ takes values $(1, 0)$ and $(0, 1)$ while $c(y)$ reproduces $x^*(y)$. Since every $x = (x_1, x_2) \in \Omega$ satisfies $x_1 \ge 0$ and $x_2 \ge 0$, and $\cos y \ge 0, \sin y \ge 0$ on $[0, \pi/2]$, both $f(x; y) \ge 0$ and $c(y)^\top x \ge 0$ achieve their global minimum $0$ at $(0, 0) \in \Omega$ for every $y \in [0, \pi/2]$ (uniquely on $(0, \pi/2)$). Under literal minimization, the optimal solution map is therefore identically $(0, 0)$, which is $0$-Lipschitz rather than infinite-Lipschitz.
- **Lean counterexample**: `twoDimExample_origin_isCombinatorialOptSolution` and `twoDimExample_min_zero_lipschitz` in [`Counterexamples.lean`](Papers/arxiv_2210_12547/Counterexamples.lean) prove that `(0, 0)` minimizes both `twoDimLiteralMinObj · y` and `⟪twoDimExampleSurrogate y, ·⟫_ℝ` on `twoDimExampleFeasible` for all `y ∈ [0, π / 2]` (uniquely on `(0, π / 2)`), and that `xStarMin = 0` is `0`-Lipschitz.
- **Formalization**: Under maximization $\max_{x \in \Omega} f(x; y)$ (equivalently minimizing $-f(x; y)$ with negated linear surrogate $-(\cos y, \sin y)$), `twoDimExample_unique_opt_left`, `twoDimExample_unique_opt_right`, and `twoDimExample_infiniteLipschitz` in [`ConnectedComponentsLipschitz.lean`](Papers/arxiv_2210_12547/ConnectedComponentsLipschitz.lean) prove that $(1, 0)$ is uniquely optimal on $[0, \pi/4)$, $(0, 1)$ is uniquely optimal on $(\pi/4, \pi/2]$, any maximizer selector on $[0, \pi/2]$ has infinite Lipschitz constant, and `twoDimExampleSurrogate` is `1`-Lipschitz (`lipschitzWith_twoDimExampleSurrogate`).

### 2. Intermediate Steps in the Appendix A Proof of Theorem 

- **Compiled location**: Appendix A, proof of  (`00_main.tex:330-338`, `arXiv:2210.12547v2`).
- **Note**: The theorem statement (`04_theoretical_understandings.tex:96-99`) is valid (and holds unconditionally even without $d_{\min} > 0$, as proved in `infiniteLipschitz_of_lt_numConnectedComponents` in [`ConnectedComponentsLipschitz.lean`](Papers/arxiv_2210_12547/ConnectedComponentsLipschitz.lean)). However, three steps in the Appendix A proof do not hold in the stated generality:
  1. **Path connectivity of connected components (`00_main.tex:330`)**: The proof states that any two points $y, y'$ in a connected component $Y_j$ of $Y \subseteq \mathbb{R}^d$ are joined by a continuous path $\gamma : [0, 1] \to Y_j$. A connected component of a compact set $Y \subseteq \mathbb{R}^2$ need not be path-connected.
  2. **Strict inequality $t_0 < 1$ for the exit supremum (`00_main.tex:330-334`)**: With $t_0 := \sup \{t \in [0, 1] : \phi(\gamma(t)) \in R_k\}$, the proof asserts $0 \le t_0 < 1$ and selects $t'' = t_0 + \epsilon < 1$. When $\phi(\gamma(t)) \in R_k$ for all $t \in [0, 1)$ and $\phi(\gamma(1)) \in R_{k'}$ ($k' \neq k$), we have $t_0 = 1$, so $t_0 + \epsilon$ lies outside $[0, 1]$.
  3. **Local Lipschitz property of continuous curves (`00_main.tex:335`)**: The proof deduces from continuity of $\gamma$ that there exists $C(t_0)$ with $\|\gamma(t') - \gamma(t'')\|_2 \le C(t_0)\|t' - t''\|_2$ near $t_0$, which fails for non-Lipschitz continuous curves.
- **Lean counterexamples (`Counterexamples.lean`)**:
  - `isCompact_topologistSineCurve`, `isConnected_topologistSineCurve`, `card_connectedComponents_topologistSineCurve`, and `not_joinedIn_topologistSineCurve` prove that the closed topologist's sine curve is compact, connected ($\kappa(Y) = 1$), and finite-volume, yet admits no continuous path in $Y$ from $(0, 0)$ to $(1, \sin 1)$.
  - `componentInterDist_image_φStep` and `exitSupStep_eq_one` prove that on `unitSegment1D = [0, 1]` with the step map `φStep` ($\kappa(\phi(Y)) = 2 > 1 = \kappa(Y)$, $d_{\min} = 1 > 0$) and straight path `gammaLin t = t`, the supremum is $t_0 = 1$.
  - `continuousOn_γSqrt` and `not_locallyLipschitz_γSqrt_at_zero` prove that `γSqrt t = √t` is continuous on $[0, 1]$ into `unitSegment1D` while failing local Lipschitz continuity at $t_0 = 0$.
- **Repairs (`ConnectedComponentsLipschitz.lean`)**: `infiniteLipschitz_of_lt_numConnectedComponents` proves the general theorem unconditionally via `ContinuousOn.connectedComponentsMap` without paths or $d_{\min} > 0$, while `exists_pair_dist_ge_componentInterDist_of_lipschitz_curve` and `infiniteLipschitz_of_componentInterDist_pos_of_convex` repair the quantitative difference-quotient argument along Lipschitz curves and on convex domains $Y \subseteq \mathbb{R}^d$ by handling both $t_0 = 1$ and $t_0 < 1$.

### 3. Formalization Note: Summation Indices in Table Sharding (`05_settings.tex:40-42`)

- **Compiled location**: Section 5.1 (`05_settings.tex:40-42`, `arXiv:2210.12547v2`).
- **Note**: The display formula at `05_settings.tex:40` writes $\forall t, \sum_t x_{t,d} = 1$ and $\forall d, \sum_t m_t x_{t,d} \le M$, while `05_settings.tex:42` writes $\sum_d x_{t,d} = 1$ and $\sum_d m_t x_{t,d} \le M$. Following the accompanying prose ("each table $t$ should be assigned to exactly one device" and "memory consumption at each device $d$ should not exceed its capacity"), `shardingFeasibleSet` in [`Applications.lean`](Papers/arxiv_2210_12547/Applications.lean) sums over $d$ in the assignment constraint and over $t$ in the device capacity constraint.

## Source & Attribution

- **Title**: *SurCo: Learning Linear Surrogates For Combinatorial Nonlinear Optimization Problems*
- **Author(s)**: Aaron Ferber, Taoan Huang, Daochen Zha, Martin Schubert, Benoit Steiner, Bistra Dilkina, Yuandong Tian
- **Copyright**: Copyright © 2022 Aaron Ferber, Taoan Huang, Daochen Zha, Martin Schubert, Benoit Steiner, Bistra Dilkina, Yuandong Tian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.12547 (`arXiv:2210.12547v2`); arXiv cs.LG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the mathematical formulations, assumptions, algorithms, theoretical results, and application-domain models of `arXiv:2210.12547v2` in Lean 4, proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Problem specification and SurCo variants** (Sections 2–3, Appendix C): parametric nonlinear combinatorial optimization, MILP feasible sets, differentiable cost assumption, `SurCo-zero` / `SurCo-prior` / `SurCo-hybrid` objectives and updates, chain-rule adjoint gradients, feasibility preservation, $\lambda \to +\infty$ exact-penalty forcing, and the extreme-point / vertex limitation of linear surrogates.
- **Covering complexity and 1-NN generalization** (Section 4.1, Appendix A): $\delta$-covers, 1-nearest-neighbor regression error bound under $(\epsilon/L)$-covers, and Lebesgue volume lower bounds on sample complexity and covering numbers.
- **Connected-component obstruction to Lipschitzness** (Section 4.2, Appendix A): infinite Lipschitz constant when $\kappa(\phi(Y)) > \kappa(Y)$, specialization to integer-valued solution mappings on connected domains, repaired quantitative difference-quotient bounds along Lipschitz curves, and the repaired concrete 2D example on $[0, \pi/2]$.
- **Application domain models** (Section 5, Appendix D): embedding table sharding feasible sets, assignment-map equivalence, and the Appendix D 3-table / 2-device greedy-stall property; inverse photonic design via 3-by-3 cross brush unions and split-waveguide manufacturability; and stochastic nonlinear route planning with independent Gaussian edge travel times and standard Gaussian CDF arrival probabilities.

Two mathematical statement discrepancies in `arXiv:2210.12547v2` (the minimization vs. maximization convention in the Section 4.2 2D example and three proof-step claims in Appendix A) are documented with compiling counterexamples and repairs in `## Formalization Notes` and [`Counterexamples.lean`](Papers/arxiv_2210_12547/Counterexamples.lean); empirical runtime/latency benchmarks and neural-network training curves in Sections 5–6 and Appendices B and D are outside the mathematical theorem scope.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`../arxiv-2210.12547.lean`](Papers/arxiv_2210_12547/) | Umbrella module re-exporting all submodules |
| [`Formulation.lean`](Papers/arxiv_2210_12547/Formulation.lean) | Problem formulation, differentiable cost assumption, `SurCo-zero`/`prior`/`hybrid`, gradients, vertex limitation |
| [`CoveringComplexity.lean`](Papers/arxiv_2210_12547/CoveringComplexity.lean) | $\delta$-covers, 1-NN accuracy lemma, and Euclidean volume sample-complexity lower bounds |
| [`ConnectedComponentsLipschitz.lean`](Papers/arxiv_2210_12547/ConnectedComponentsLipschitz.lean) | Connected-component infinite-Lipschitz theorem, IP specialization, repaired quantitative bound, 2D example |
| [`Applications.lean`](Papers/arxiv_2210_12547/Applications.lean) | Table sharding, inverse photonic cross-brush designs, and Gaussian nonlinear route planning |
| [`Counterexamples.lean`](Papers/arxiv_2210_12547/Counterexamples.lean) | Formalization notes counterexamples and joint intended-domain non-vacuity witnesses |

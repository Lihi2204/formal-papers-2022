# Discrete-Time Risk-Sensitive Portfolio Optimization with Proportional Transaction Costs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Marcin Pitera and Łukasz Stettner, *"Discrete-time risk sensitive portfolio optimization with proportional transaction costs"*, `arXiv:2201.02828v1`.

## Overview & Scope

This formalization covers the mathematical definitions, standing assumptions, Bellman equations, lemmas, propositions, theorems, and analytical example derivations in Sections 2–6 of `arXiv:2201.02828v1`, built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 2 (`Model.lean`, `Dynamics.lean`, `ControlObjective.lean`, `VerificationBase.lean`, `Verification.lean`)**: Portfolio simplex $\mathcal{S}$, proportional transaction cost penalty $d(x)$, implicit capital decay factor $s(\pi(t-), \pi(t)) \in [\tilde{s}, 1]$ (Lemma 2.1), relative shift dynamics $G(\pi, w)$, entropic utility $\mu^\gamma$ and parameter monotonicity (Remark 2.2), log-return integrability and finite entropy assumption (A.1), long-run risk-sensitive objective $J(\pi)$ (Eqs. (2.4)–(2.5)), stationary and recursive Bellman equations (Eq. (2.6), Eq. (2.7)), Bellman verification upper bounds, and measurable Markov selector optimality via Kuratowski–Ryll-Nardzewski selection.
- **Section 3 (`Discounted.lean`, `DiscountedLimit.lean`)**: Punctured risk-sensitivity domain $\Gamma = [\gamma_-, \gamma_+] \setminus \{0\}$, single-step utility bounds $z^- \le z_\delta(\pi', \pi) \le z^+$ (Lemma 3.1), discounted Bellman operator $T_\alpha$ (Eq. (3.1)), value iteration convergence (Eqs. (3.6)–(3.8)), existence of continuous bounded solutions $v_\alpha$ (Theorem 3.2), finite-horizon discounted dynamic programming representation and limit (Remark 3.3), span bounds (Lemma 3.4), and convexity of $\delta \mapsto v_\alpha(\pi, \delta)$ on $(0, \gamma]$ for $\gamma > 0$.
- **Section 4 (`VanishingDiscount.lean`)**: Uniform boundedness of increment constants $\lambda^{(n)}_\alpha$ (Lemma 4.1), Arzelà–Ascoli vanishing-discount extraction of recursive Bellman solutions, measurable selectors, and optimal long-run value $\Lambda = \liminf_{n\to\infty} (\gamma n)^{-1} \sum_{k=0}^{n-1} \lambda^{(k)}$ for $\gamma < 0$ (Theorem 4.2, together with a counterexample to the unaveraged ratio $\lambda^{(n)} / (\gamma n)$), and convergence to a stationary Bellman solution and optimal measurable Markov selector strategy for $\gamma > 0$ (Theorem 4.3).
- **Section 5 (`SpanContraction.lean`, `SpanContractionLimit.lean`)**: Span seminorm $\|v\|_{\mathrm{sp}}$ and quotient norm identity Eq. (5.1), mixing condition (A.2), positive-density criterion and full-support counterexample (Remark 5.1), restricted Bellman operator $T_\delta$ on $\mathcal{S}_\delta$ and uniform span bound Eq. (5.2), tilted projection measures $\bar{\mu}_{(\pi', v)}$ and local span-contraction (Proposition 5.2), Banach fixed points on the constant-quotient Banach space (Eq. (5.11)), and existence of continuous bounded stationary Bellman solutions and optimal measurable Markov selector strategies for $\gamma < 0$ as $\delta_n \searrow 0$ (Theorem 5.3).
- **Section 6 (`Examples.lean`)**: Policy iteration operator (Eq. (6.1)), univariate reduction for the two-asset two-state model in Example 6.1 (Eqs. (6.2)–(6.3)), positive definiteness of the three-asset covariance matrix $\Sigma$, verification of (A.1) and (A.2) for the correlated Gaussian model in Example 6.2, and exact rationality of the Markowitz benchmark $\pi^* = (83/224, 45/112, 51/224)$ in Example 6.2. Monte Carlo simulation tables and trajectory plots (Figures 1–6) are empirical illustrations rather than formal theorem statements.

## Module Map

- [`Papers/arxiv_2201_02828.lean`](Papers/arxiv_2201_02828/): Root umbrella importing and re-exporting all modules of the formalization.
- [`Papers/arxiv_2201_02828/Model.lean`](Papers/arxiv_2201_02828/Model.lean): Portfolio simplex $\mathcal{S}$, interior $\mathcal{S}_0$ and restricted simplices $\mathcal{S}_\delta$, transaction cost penalty $d(x)$, and implicit capital decay $s(x, y)$.
- [`Papers/arxiv_2201_02828/Dynamics.lean`](Papers/arxiv_2201_02828/Dynamics.lean): Self-financing portfolio wealth recursion, Lemma 2.1, relative shift map $G(\pi, w)$, and one-step log-wealth bounds.
- [`Papers/arxiv_2201_02828/ControlObjective.lean`](Papers/arxiv_2201_02828/ControlObjective.lean): Entropic utility $\mu^\gamma$, Remark 2.2, standing assumption (A.1), admissible strategies, objective $J(\pi)$, and Bellman equations Eq. (2.6) and Eq. (2.7).
- [`Papers/arxiv_2201_02828/VerificationBase.lean`](Papers/arxiv_2201_02828/VerificationBase.lean): Bellman kernel continuity, finite-horizon exponential integrability, verification upper bounds, and Kuratowski–Ryll-Nardzewski measurable selector existence.
- [`Papers/arxiv_2201_02828/Verification.lean`](Papers/arxiv_2201_02828/Verification.lean): Admissible Markov feedback strategies from measurable selectors and optimal long-run attainment for Eq. (4.8) and Eq. (2.7).
- [`Papers/arxiv_2201_02828/Discounted.lean`](Papers/arxiv_2201_02828/Discounted.lean): Discounted domain $\Gamma$, single-step bounds (Lemma 3.1), and discounted Bellman operator $T_\alpha$.
- [`Papers/arxiv_2201_02828/DiscountedLimit.lean`](Papers/arxiv_2201_02828/DiscountedLimit.lean): Value iteration convergence, Theorem 3.2, finite-horizon discounted DP limit (Remark 3.3), Lemma 3.4, and parameter convexity.
- [`Papers/arxiv_2201_02828/VanishingDiscount.lean`](Papers/arxiv_2201_02828/VanishingDiscount.lean): Vanishing-discount analysis (Section 4): Lemma 4.1, Theorem 4.2, and Theorem 4.3.
- [`Papers/arxiv_2201_02828/SpanContraction.lean`](Papers/arxiv_2201_02828/SpanContraction.lean): Span seminorm (Eq. (5.1)), mixing assumption (A.2) (Remark 5.1 and counterexample), restricted operator $T_\delta$ (Eq. (5.2)), and local contraction (Proposition 5.2).
- [`Papers/arxiv_2201_02828/SpanContractionLimit.lean`](Papers/arxiv_2201_02828/SpanContractionLimit.lean): Restricted fixed points (Eq. (5.11)) and Theorem 5.3.
- [`Papers/arxiv_2201_02828/Examples.lean`](Papers/arxiv_2201_02828/Examples.lean): Analytical derivations for Examples 6.1 and 6.2.
- [Formalization Notes](#formalization-notes): Mathematical errata found in `arXiv:2201.02828v1` and their verified repairs.

## Source & Attribution

- **Title**: Discrete-time risk sensitive portfolio optimization with proportional transaction costs
- **Authors**: Marcin Pitera, Łukasz Stettner
- **Source**: `arXiv:2201.02828v1` (<https://arxiv.org/abs/2201.02828>)
- **Copyright**: Copyright © 2022 Marcin Pitera, Łukasz Stettner
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, <https://creativecommons.org/licenses/by/4.0/>; legal code at <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Warranty Disclaimer**: Provided without warranties of any kind (see `CC BY 4.0` Section 5, <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Adaptation & Modification Notice**: This directory contains an AI-generated Lean 4 formalization and accompanying documentation adapted from `arXiv:2201.02828v1` (`main.tex`), translating the definitions, theorems, and proofs into machine-checked Lean 4 declarations with minor mathematical corrections documented in [Formalization Notes](#formalization-notes).
- **Non-Endorsement Notice**: No endorsement of this formalization or its modifications by the original authors or licensors is implied.

## Formalization Notes

Formalization record for:
- **Title**: Discrete-time risk sensitive portfolio optimization with proportional transaction costs
- **Authors**: Marcin Pitera, Łukasz Stettner
- **Source**: `arXiv:2201.02828v1` (`main.tex`)

The items below document compiled equations or proof steps in `arXiv:2201.02828v1` whose literal formulas require minor correction under the paper's standing assumptions, together with the repaired formulations verified in Lean 4.

### 1. Missing Logarithm in the Entropic Utility Definition (Eq. (1.1), Eq. (2.4))

- **Location**: `main.tex:150-152` (Eq. (1.1)) and `main.tex:210-214` (Eq. (2.4)).
- **Original text**: Defines $\mu^\gamma(X) := \frac{1}{\gamma} \mathbb{E}[e^{\gamma X}]$ and writes $J(\pi) := \liminf_{n\to\infty} \frac{1}{n}\frac{1}{\gamma}\mathbb{E}[W_\pi(n-)^\gamma]$.
- **Mathematical issue**: Without the natural logarithm before $\mathbb{E}[e^{\gamma X}]$ (and before $\mathbb{E}[W_\pi(n-)^\gamma]$), $\mu^\gamma(X)$ is neither cash-additive ($\mu^\gamma(X + c) = \mu^\gamma(X) + c$) nor consistent with the paper's second-order Taylor expansion $\mu^\gamma(\ln W_t) = \mathbb{E}[\ln W_t] + \frac{\gamma}{2}\mathrm{Var}[\ln W_t] + O(\gamma^2, t)$ (`main.tex:154`) or Section 6 (`main.tex:725`, `730`).
- **Repair**: Use $\mu^\gamma(X) := \gamma^{-1}\ln \mathbb{E}[e^{\gamma X}]$, formalized as `Papers.arxiv_2201_02828.entropicUtility` in `Papers/arxiv_2201_02828/ControlObjective.lean` (via `ProbabilityTheory.entropicRisk`).

### 2. Non-Strict Inequality $F(1, x, y) \ge 1$ on the Diagonal (Lemma 2.1)

- **Location**: `main.tex:200` (proof of Lemma 2.1).
- **Original text**: States $F(1, x, y) > 1$ for all $x, y \in \mathcal{S}$, where $F(w, x, y) := w + d(wy - x)$.
- **Mathematical issue**: On the diagonal $x = y \in \mathcal{S}$, no rebalancing occurs, so $d(x - x) = 0$ and $F(1, x, x) = 1$ rather than $F(1, x, x) > 1$.
- **Repair**: Use the non-strict inequality $F(1, x, y) \ge 1$ (with equality $F(1, x, x) = 1$ and $s(x, x) = 1$ on the diagonal), which suffices for intermediate-value existence of $s(x, y) \in [\tilde{s}, 1]$ (`Papers.arxiv_2201_02828.capitalDecayAux_one_self` and `Papers.arxiv_2201_02828.capitalDecay_self` in `Papers/arxiv_2201_02828/Model.lean`, and `Papers.arxiv_2201_02828.exists_capitalDecay_of_validCostRates` in `Papers/arxiv_2201_02828/Dynamics.lean`).

### 3. Dominated-Convergence Bound for $\gamma \le \gamma_n < 0$ (Theorem 3.2)

- **Location**: `main.tex:357` (proof of Theorem 3.2).
- **Original text**: Claims $e^{\gamma_n \ln \langle \pi'_n, w(1)\rangle + v(G(\pi'_n, w(1)), \gamma_n e^{-\alpha})} \le e^{\gamma \min_i r_i(1) + \|v\|_{\sup}}$ when $\gamma \le \gamma_n < 0$.
- **Mathematical issue**: On events where $\min_i r_i(1) > 0$, multiplying by $\gamma \le \gamma_n < 0$ reverses the inequality to $\gamma_n \min_i r_i(1) > \gamma \min_i r_i(1)$, so $e^{\gamma_n \min_i r_i(1)} > e^{\gamma \min_i r_i(1)}$ (for instance, for $\gamma = -1$, $\gamma_n = -1/2$, and $\min_i r_i(1) = 1$, $e^{-1/2} > e^{-1}$).
- **Repair**: Bound $e^{\gamma_n \min_i r_i(1)} \le 1 + e^{\gamma \min_i r_i(1)}$ by splitting on $\min_i r_i(1) \ge 0$ versus $\min_i r_i(1) < 0$; the upper envelope $(1 + e^{\gamma \min_i r_i(1)}) e^{\|v\|_{\sup}}$ is integrable under (A.1) (`Papers/arxiv_2201_02828/Discounted.lean` and `Papers/arxiv_2201_02828/DiscountedLimit.lean`).

### 4. Cesàro Average in the Optimal Value Formula of Theorem 4.2

- **Location**: `main.tex:468` (statement of Theorem 4.2) and `main.tex:494`.
- **Original text**: States that $\Lambda := \liminf_{n\to\infty} \lambda^{(n)} / (\gamma n)$ equals $\sup_\pi J(\pi)$, and writes $\sum_{i=1}^n \lambda^{(n)}$ in the telescoping identity at `main.tex:494`.
- **Mathematical issue**: By Lemma 4.1, the sequence $(\lambda^{(n)})_{n\in\mathbb{N}}$ is uniformly bounded, so $\liminf_{n\to\infty} \lambda^{(n)} / (\gamma n) = 0$ identically whenever $\gamma \ne 0$. In the deterministic $d=1$ model with $r_0(t) = 1$ and $\gamma = -1$, the unique admissible strategy has $J(\pi) = 1$ and $\lambda^{(n)} = -1$ for all $n$, giving $\liminf_{n\to\infty} \lambda^{(n)} / (\gamma n) = 0 \ne 1 = \sup_\pi J(\pi)$.
- **Repair**: Replace $\lambda^{(n)} / (\gamma n)$ by the Cesàro average $\Lambda := \liminf_{n\to\infty} (\gamma n)^{-1} \sum_{k=0}^{n-1} \lambda^{(k)}$, which equals $\sup_\pi J(\pi)$ (`Papers.arxiv_2201_02828.exists_recursiveBellman_and_optimal_value_of_neg` and counterexample `Papers.arxiv_2201_02828.raw_lambda_div_gamma_n_ne_optimal_value_counterexample` in `Papers/arxiv_2201_02828/VanishingDiscount.lean`).

### 5. Monotonicity Sign of $(\lambda^{(n)})_{n\in\mathbb{N}}$ in the Proof of Theorem 4.3

- **Location**: `main.tex:520-536` (proof of Theorem 4.3).
- **Original text**: Claims that convexity of $\delta \mapsto v_\alpha(\pi, \delta)$ on $(0, \gamma]$ ($\gamma > 0$) yields $e^{-\alpha} \lambda_\alpha^{(n)} \le \lambda_\alpha^{(n+1)}$ and hence a non-decreasing sequence $(\lambda^{(n)})$.
- **Mathematical issue**: Since $\gamma e^{-\alpha (n+2)} < \gamma e^{-\alpha (n+1)} < \gamma e^{-\alpha n}$ for $\gamma > 0$ and $\alpha > 0$, the secant-slope inequality Eq. (4.10) (`main.tex:522`) has the larger slope on the left and simplifies to $e^{-\alpha}\lambda_\alpha^{(n)} \ge \lambda_\alpha^{(n+1)}$, so $(\lambda^{(n)})$ is **non-increasing** (and likewise $z^{(n)}(\pi) := v^{(n+1)}(\pi) - v^{(n)}(\pi) + \lambda^{(n)}$ has the reversed monotonicity direction).
- **Repair**: Reverse the inequality direction so $(\lambda^{(n)})$ is antitone and converges downward to $\lambda := \inf_n \lambda^{(n)}$, while the same boundedness and Arzelà–Ascoli extraction yield a stationary solution to Eq. (2.7) (`Papers.arxiv_2201_02828.exists_bellman02_of_pos` in `Papers/arxiv_2201_02828/VanishingDiscount.lean`).

### 6. Topological Full Support vs. Positive Lebesgue Density in Remark 5.1

- **Location**: `main.tex:575` (Remark 5.1).
- **Original text**: Claims that if $r(1)$ has full topological support on $\mathbb{R}^d$, then the mixing condition (A.2) (`main.tex:570`) holds automatically.
- **Mathematical issue**: For $d = 2$ and any $\gamma \ne 0$, a probability law supported on the dense countable set $\{(\ln a, \ln b) : a, b \in \mathbb{Q}_{>0}\} \subset \mathbb{R}^2$ with exponentially decaying weights satisfies (A.1) and has full topological support on $\mathbb{R}^2$ (`IsOpenPosMeasure`), yet for $\pi_1 = (1/2, 1/2) \in \mathcal{S}_{1/4}$ and $\pi_2 = (1/(1+\sqrt{2}), \sqrt{2}/(1+\sqrt{2})) \in \mathcal{S}_{1/4}$, the first coordinate of $G(\pi_1, e^{r(1)})$ is almost surely rational while that of $G(\pi_2, e^{r(1)})$ is almost surely irrational. Thus $\mathbb{P}[G(\pi_1, e^{r(1)}) \in A] - \mathbb{P}[G(\pi_2, e^{r(1)}) \in A] = 1$ for $A = \{y \in \mathbb{R}^2 : y_0 \in \mathbb{Q}\}$, violating (A.2) (`Papers.arxiv_2201_02828.exists_fullSupport_not_satisfiesMixingCondition` in `Papers/arxiv_2201_02828/SpanContraction.lean`).
- **Repair**: Assume that the law of $r(1)$ admits a continuous strictly positive density with respect to Lebesgue measure on $\mathbb{R}^d$, which implies (A.2) (`Papers.arxiv_2201_02828.satisfiesMixingCondition_of_posDensity` in `Papers/arxiv_2201_02828/SpanContraction.lean` and `Papers.arxiv_2201_02828.gaussianReturnLaw_satisfiesA2` in `Papers/arxiv_2201_02828/Examples.lean`).

### 7. Placement of $\gamma < 0$ in $T_\delta$ (Section 5)

- **Location**: `main.tex:579` and `main.tex:604` (Section 5).
- **Original text**: Writes $T_\delta v(\pi) := \sup_{\pi' \in \mathcal{S}_\delta} [\gamma \mu^\gamma(\dots)]$ with the negative factor $\gamma < 0$ inside the supremum.
- **Mathematical issue**: Placing $\gamma < 0$ inside $\sup_{\pi' \in \mathcal{S}_\delta}$ reverses the optimization sense relative to Eq. (2.7) (`main.tex:251`, `679`) and Eq. (5.11) (`main.tex:688`), which place $\gamma$ outside the supremum.
- **Repair**: Define $T_\delta v(\pi) := \gamma \sup_{\pi' \in \mathcal{S}_\delta} \mu^\gamma(\dots) = \inf_{\pi' \in \mathcal{S}_\delta} [\gamma \mu^\gamma(\dots)]$ (`Papers.arxiv_2201_02828.restrictedBellmanOp` in `Papers/arxiv_2201_02828/SpanContraction.lean`).

### 8. Optimization Sense in the Markowitz Benchmark (Example 6.2)

- **Location**: `main.tex:804` (Example 6.2, Markowitz benchmark formula).
- **Original text**: Defines $\pi^* := \arg\min_{\pi \in \mathcal{S}} (\pi^T \mu + \frac{\gamma}{2} \pi^T \Sigma \pi)$ for $\gamma = -5 < 0$ and reports $\pi^* \approx (0.3705357, 0.4017857, 0.2276786)$.
- **Mathematical issue**: For $\gamma = -5 < 0$ and positive definite $\Sigma$, the quadratic objective $f(\pi) = \pi^T \mu + \frac{\gamma}{2} \pi^T \Sigma \pi$ is strictly concave, and the exact rational vector $\pi^* = (83/224, 45/112, 51/224) \approx (0.3705357, 0.4017857, 0.2276786)$ is its unique global **maximizer** on $\mathcal{S}$ with exact value $f(\pi^*) = 941/896000 \approx 0.0010502232$, not a minimizer (for instance, at vertex $(1, 0, 0) \in \mathcal{S}$ we have $f(1, 0, 0) = 0.0025 - 0.006 = -0.0035 < 941/896000 = f(\pi^*)$, and at $(0, 1, 0) \in \mathcal{S}$ we have $f(0, 1, 0) = -0.0015 < 941/896000$).
- **Repair**: Replace $\arg\min_{\pi \in \mathcal{S}}$ by $\arg\max_{\pi \in \mathcal{S}}$ (`Papers.arxiv_2201_02828.example2MarkowitzObj_le_of_mem_portfolioSimplex` and the counterexample `Papers.arxiv_2201_02828.example2MarkowitzOpt_not_minimizer` in `Papers/arxiv_2201_02828/Examples.lean`).

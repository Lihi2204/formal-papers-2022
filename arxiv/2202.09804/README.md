# Gradient Tracking: A Unified Approach to Smooth Distributed Optimization

## Formalization Notes

The notes below record three statement discrepancies identified while formalizing Jingwang Li and Housheng Su, *"Gradient Tracking: A Unified Approach to Smooth Distributed Optimization"* (`arXiv:2202.09804`, `work8.tex`), together with the corresponding repairs and compiling counterexamples in [`ErrataCounterexamples.lean`](Papers/arxiv_2202_09804/ErrataCounterexamples.lean).

### 1. Aggregate Smoothness Constant: $\min_{i \in \mathcal{V}} l_i$ vs. $\max_{i \in \mathcal{V}} l_i$

- **Compiled location**: `work8.tex`, Section III, line 923 (`Let $l = \min_{i \in \mathcal{V}} l_i$`), referenced in Theorems 1–2 and Appendix lines 1089, 1110, 1147.
- **Note**: Under Assumption 2, each local function $f_i$ is $l_i$-smooth. Bounding $\|\nabla f(\mathbf{x}^{k+1}) - \nabla f(\mathbf{x}^k)\| \le l \|\mathbf{x}^{k+1} - \mathbf{x}^k\|$ (line 1089) and $\|\bar{\mathbf{g}}^k - \alpha \nabla F(\bar{\mathbf{x}}^k)\| \le \frac{\alpha l}{\sqrt{n}}\|\mathbf{x}^k - \mathbf{1}\bar{\mathbf{x}}^k\|$ (lines 1109–1112), as well as the ordering $\frac{1}{l} < \frac{1}{\bar{l}}$ used in line 1147, requires $l = \max_{i \in \mathcal{V}} l_i$ rather than $\min_{i \in \mathcal{V}} l_i$.
- **Counterexample**: Formalized in `Papers.arxiv_2202_09804.errata_min_smooth_counterexample` (`ErrataCounterexamples.lean`). For $n = 2$, $m = 1$, $f_0(x) = \frac{1}{2}\|x\|^2$ ($l_0 = 1$), $f_1(x) = 50\|x\|^2$ ($l_1 = 100$), $W_1 = W_2 = \begin{bmatrix} 3/4 & 1/4 \\ 1/4 & 3/4 \end{bmatrix}$ ($\sigma_1 = \sigma_2 = 1/2$), $\mu = 101/2$, $\beta = 0$, and $\alpha = 1/10$, the step-size bound with $l_{\min} = \min_i l_i = 1$ is satisfied, yet CTA-UGT diverges geometrically with $\|\mathbf{x}^k\| \ge (3/2)^k$.
- **Formalization**: Define `maxSmoothConst l` as $l = \max_{i \in \mathcal{V}} l_i$ in `Defs.lean` and use `maxSmoothConst l` in Theorems 1 and 2 (`Convergence.lean`).

### 2. Gradient Descent Contraction Factor: $\min$ vs. $\max$

- **Compiled location**: `work8.tex`, Section III, line 923 (`\eta = \min\{|1 - \alpha \mu|, |1 - \alpha \bar{l}|\}`), and Appendix Lemma 4, line 1057.
- **Note**: For a $\mu$-strongly convex and $\bar{l}$-smooth function $F$ with minimizer $x^*$, the worst-case contraction factor of $x \mapsto x - \alpha \nabla F(x)$ is $\eta = \max\{|1 - \alpha \mu|, |1 - \alpha \bar{l}|\}$ (matching the authors' own evaluation $\eta = 1 - \alpha \mu$ for $\alpha < \frac{1}{\bar{l}}$ on line 1147, where $1 - \alpha\mu \ge 1 - \alpha\bar{l} > 0$), whereas $\min\{|1 - \alpha\mu|, |1 - \alpha\bar{l}|\}$ underestimates the contraction factor and vanishes when $\alpha = 1/\bar{l}$ even if $\mu < \bar{l}$.
- **Counterexample**: Formalized in `Papers.arxiv_2202_09804.errata_min_contract_counterexample` (`ErrataCounterexamples.lean`). For $F(x) = \frac{1}{2}\|x\|^2$ on $\mathbb{R}^1$ ($\mu = 1$, $\bar{l} = 10$, $x^* = 0$) and $\alpha = 1/10$, $\min\{|1 - \alpha\mu|, |1 - \alpha\bar{l}|\} = 0$, whereas $\|x - \alpha\nabla F(x) - x^*\| = \frac{9}{10}\|x - x^*\| > 0$ for $x = e_0$.
- **Formalization**: Define `gdContractFactor α μ lBar := max |1 - α * μ| |1 - α * lBar|` in `Defs.lean` and prove the bound for all $\alpha \ge 0$ in `norm_grad_step_sub_minimizer_le` (`ConsensusAndSmoothness.lean`).

### 3. Spectral-Norm Gap $\sigma_r = \|W_r - \frac{1}{n}\mathbf{1}\mathbf{1}^\top\| \in (0, 1)$

- **Compiled location**: `work8.tex`, Section III, lines 907–910.
- **Note**: Lines 907–910 state that Assumption 1 (`W_1` and `W_2` are primitive and doubly stochastic) alone implies $\sigma_r = \|W_r - \frac{1}{n}\mathbf{1}\mathbf{1}^\top\|_2 \in (0, 1)$. While this holds for positive-diagonal weight matrices on strongly connected digraphs (as constructed on line 906, since $W_r^\top W_r$ is then irreducible) and also fails on the lower boundary $\sigma_r = 0$ when $W_r = \frac{1}{n}\mathbf{1}\mathbf{1}^\top$, a general primitive doubly stochastic matrix can have second largest singular value equal to $1$ (when $W_r^\top W_r$ is reducible).
- **Counterexample**: Formalized in `Papers.arxiv_2202_09804.errata_primitive_doublyStochastic_unit_singular_counterexample` (`ErrataCounterexamples.lean`). The $4 \times 4$ doubly stochastic matrix
  $$W = \begin{bmatrix} 1/2 & 1/2 & 0 & 0 \\ 0 & 0 & 1/2 & 1/2 \\ 1/2 & 1/2 & 0 & 0 \\ 0 & 0 & 1/2 & 1/2 \end{bmatrix}$$
  is primitive ($W^2 = \frac{1}{4}\mathbf{1}\mathbf{1}^\top > 0$), yet $(W - \frac{1}{4}\mathbf{1}\mathbf{1}^\top)(1, 1, -1, -1)^\top = (1, -1, 1, -1)^\top$, so $\|W - \frac{1}{4}\mathbf{1}\mathbf{1}^\top\|_2 = 1 \notin (0, 1)$.
- **Formalization**: Include the explicit hypothesis `‖W_r - avgMat n‖ ∈ Set.Ioo (0 : ℝ) 1` (stated in Theorem 1 and Theorem 2 at line 923) alongside `W_r ∈ doublyStochastic ℝ (Fin n)` and `W_r.IsPrimitive` in `Convergence.lean`.

### 4. $R$-Linear Rate Convention in Theorems 1–2

- **Formalization**: In `Convergence.lean`, Theorems 1 and 2 (`ctaUGT_linear_convergence_of_perronRoot_lt_one`, `ctaUGT_linear_convergence`, `atcUGT_linear_convergence_of_perronRoot_lt_one`, and `atcUGT_linear_convergence`) formalize the $R$-linear convergence rate $O(\rho(G_r(\alpha, \beta))^k)$ via the standard $R$-factor characterization $\forall \theta > \rho(G_r(\alpha, \beta)),\ \exists C \ge 0,\ \forall k,\ \|\mathbf{x}^k - \mathbf{1}_n \otimes x^*\| \le C \theta^k$ (together with an explicit $\rho \in (0, 1)$ geometric bound), rather than asserting a bound at $\theta = \rho(G_r(\alpha, \beta))$ itself.

## Source & Attribution

- **Title**: *Gradient Tracking: A Unified Approach to Smooth Distributed Optimization*
- **Author(s)**: Jingwang Li, Housheng Su
- **Copyright**: Copyright © 2022 Jingwang Li, Housheng Su (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.09804v1 (`arXiv:2202.09804v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete, `sorry`-free Lean 4 formalization of the mathematical definitions, algorithmic unifications, auxiliary lemmas, and $R$-linear convergence theorems of Li and Su (`arXiv:2202.09804v1`, `work8.tex`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The paper develops Unified Gradient Tracking (UGT) in two variants—Combine-Then-Adapt (`CTA-UGT`) and Adapt-Then-Combine (`ATC-UGT`)—for minimizing a smooth, globally $\mu$-strongly convex aggregate objective $F(x) = \frac{1}{n}\sum_{i=1}^n f_i(x)$ over directed networks with doubly stochastic weight matrices $W_1, W_2 \in \mathbb{R}^{n \times n}$, unifying DIGing, EXTRA, DLM, ATC tracking, Aug-DGM, Exact diffusion, NIDS, and related constant-stepsize methods, and proving $R$-linear convergence without requiring symmetry of $W_1, W_2$ or convexity of individual $f_i$.

## Scope

- All definitions, propositions, lemmas, and theorems in Sections II–III and the Appendix of `work8.tex` are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Numerical simulation plots in Section IV (Figures 1–4) are empirical illustrations and are not formalized as theorems.
- Three minor statement discrepancies in `work8.tex` Section III and the Appendix are amended in the formal theorem statements and accompanied by compiling counterexamples; see `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2202_09804.lean`](Papers/arxiv_2202_09804/): Top-level module re-exporting the formalization.
- [`Defs.lean`](Papers/arxiv_2202_09804/Defs.lean): Joint Euclidean state space `AgentState n m`, Kronecker weight-matrix action `kroneckerAction`, averaging operator `agentAvg`, `ctaUGTStep` / `ctaUGTSeq`, `atcUGTStep` / `atcUGTSeq`, comparison matrices `matrixG1` and `matrixG2`, error vector `errorVec`, and step-size bounds.
- [`Unification.lean`](Papers/arxiv_2202_09804/Unification.lean): Equivalence between centralized minimization (`globalObj`) and consensus-constrained network minimization (`Optimization.networkCost`), communication-round rewrite (Remark 1), explicit tracking sequence equivalences for EXTRA and Exact diffusion, and Table 1 parameter instantiations.
- [`ConsensusAndSmoothness.lean`](Papers/arxiv_2202_09804/ConsensusAndSmoothness.lean): Average trajectory invariants (Lemma 1 for both CTA-UGT and ATC-UGT), consensus contraction (Lemma 2), orthogonal projection bound (Lemma 3), centralized gradient descent contraction (Lemma 4), and network smoothness discrepancy bounds.
- [`SpectralRadius3x3.lean`](Papers/arxiv_2202_09804/SpectralRadius3x3.lean): Spectral-radius determinant criterion for nonnegative irreducible $3 \times 3$ matrices (Lemma 5), irreducibility and nonnegativity of $G_1(\alpha, \beta)$ and $G_2(\alpha, \beta)$, characteristic determinant expansions, and sufficient $(\alpha, \beta)$ conditions for $\rho(G_1) < 1$ and $\rho(G_2) < 1$.
- [`Convergence.lean`](Papers/arxiv_2202_09804/Convergence.lean): Stepwise comparison inequalities, iterated Perron–Frobenius error decay, Theorem 1 (CTA-UGT), Theorem 2 (ATC-UGT), and a concrete non-degenerate quadratic witness (`ugt_concrete_quadratic_witness`) verifying joint satisfiability of all hypotheses.
- [`ErrataCounterexamples.lean`](Papers/arxiv_2202_09804/ErrataCounterexamples.lean): Formal counterexamples on genuine carriers for the three statement discrepancies documented in `## Formalization Notes`.

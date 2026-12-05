# Formalization of *Q-linear Convergence of Distributed Optimization with Barzilai-Borwein Step Sizes* (`arXiv:2206.09285`)

Lean 4 (`module` system) formalization of Iyanuoluwa Emiola, *"Q-linear Convergence of Distributed Optimization with Barzilai-Borwein Step Sizes"*, `arXiv:2206.09285v1` (submitted 2022-06-18).

## Formalization Notes

All citations below refer to the compiled LaTeX body of `arXiv:2206.09285v1` (submitted 2022-06-18). Every substantive discrepancy below is paired with a compiling Lean 4 counterexample on strongly convex, Lipschitz-smooth objectives and doubly stochastic mixing matrices satisfying all standing assumptions of the paper, together with an amended theorem proved under standard Lean axioms.

---

### 1. Exact Minimizer Convergence of Distributed Barzilai–Borwein Iterates (`Theorem 1`, `Lemma 4`, `Lemma 6`)

- **Source location**: `Theorem 1` (Section 5.1), `Lemma 4` (Section 5.1), and `Lemma 6` (Section 5.2 and Appendix E).
- **Note**: `Theorem 1`, `Lemma 4`, and `Lemma 6` assert that with distributed Barzilai–Borwein step sizes $\alpha_{i1}(k)$ or $\alpha_{i2}(k)$ satisfying $1 / L_i \le \alpha_{i1}(k) \le 2 / (\mu_i + L_i)$ (and $1 / L \le \overline{\alpha_{i1}} \le 2 / (\mu + L)$), both the network average $\overline{x}(k) = \frac{1}{n}\sum_{i=1}^n x_i(k)$ and every local iterate $x_i(k)$ converge Q-linearly to the exact global minimizer $x^* = \arg\min_x \sum_{i=1}^n f_i(x)$.
  - In the proof of `Lemma 4`, the average update $\overline{x}(k+1) = \overline{x}(k) - \frac{1}{n}\sum_{i=1}^n \alpha_{i1}(k) \nabla f_i(x_i(k))$ is rewritten as $\overline{x}(k) - \overline{\alpha_{i1}}(k) g(k)$, omitting the step-heterogeneity residual $\frac{1}{n}\sum_{i=1}^n (\overline{\alpha_{i1}}(k) - \alpha_{i1}(k))\nabla f_i(x_i(k))$ and the consensus-gradient discrepancy $\nabla f_i(x_i(k)) - \nabla f_i(\overline{x}(k))$.
  - Moreover, even when step sizes are uniform ($\alpha_i(k) = \alpha > 0$) and all conditions hold, distributed gradient descent with non-diminishing step sizes $\alpha_{i1}(k) \ge 1 / L_i > 0$ does not converge to $x^*$ when the local objectives have distinct minimizers ($\nabla f_i(x^*) \neq 0$): instead, consensus coupling leaves an $O(\overline{\alpha})$ steady-state offset between $\overline{x}(k)$, $x_i(k)$, and $x^*$.
- **Lean counterexample**: `Papers.arxiv_2206_09285.counterexample_main_theorem_and_neighborhood_lemmas` (`Papers/arxiv_2206_09285/Counterexamples.lean:191`). On $\mathbb{R}$ with $n = 2$, $f_0(x) = (x - 1)^2$ ($\mu_0 = 2 \ge 1, L_0 = 2 \le 3$), $f_1(x) = \frac{3}{2}(x + \frac{2}{3})^2$ ($\mu_1 = 3 \ge 1, L_1 = 3$), global sum $f(x) = \frac{5}{2}x^2 + \frac{5}{3}$ and global average $\overline{f}(x) = \frac{5}{4}x^2 + \frac{5}{6}$ uniquely minimized at $x^* = 0$ ($\mu = 1 \le L = 3$), strictly positive symmetric doubly stochastic matrix $W = \begin{pmatrix} 3/4 & 1/4 \\ 1/4 & 3/4 \end{pmatrix}$ ($\lambda = 1/2 < 1$), $x_0 = (0, 0)$, and $\alpha_0 = (1/2, 1/3)$:
  - Both BB1 and BB2 step sizes equal $\alpha_0 = (1/2, 1/3)$ for all $k \ge 1$, lying inside $[1/3, 2/(1 + 3)] = [1/3, 1/2]$ with network average $5/12 \in [1/3, 1/2]$.
  - Strict secant curvature $0 < \langle s_i(k), y_i(k)\rangle$ and uniform iterate/gradient bounds ($|x_i(k)| \le 1$, $|\nabla f_i(x_i(k))| \le 4$) hold for all $k$.
  - Nevertheless, $\overline{x}(k) = 1/6 \neq 0$ for all $k \ge 1$, $x_0(k) \to 13/18 \neq 0$, and $x_1(k) \to -7/18 \neq 0$.
- **Amended formalization**: `Papers.arxiv_2206_09285.lemma_bounds_neighborhood1_repaired`, `Papers.arxiv_2206_09285.lemma_bounds_neighborhood2_repaired`, `Papers.arxiv_2206_09285.theorem_main_result_repaired`, and `Papers.arxiv_2206_09285.corollary_main_result_safeguarded_bb` (`Papers/arxiv_2206_09285/DistributedBB.lean:978,1017,1057,1106`), together with the triangle inequality `Papers.arxiv_2206_09285.dist_triangle_inequality` (Equation `(17)`, `DistributedBB.lean:615`). The amended theorems establish explicit geometric contraction at rate $\rho = \max(1 - \mu \alpha_{\min} + L(\alpha_{\max} - \alpha_{\min}), 0) < 1$ to an explicit $O(\alpha_{\max})$ neighborhood of $x^*$, collapsing to exact Q-linear convergence when consensus error, gradient norm at $x^*$, and step-size spread vanish.

---

### 2. Consensus Deviation Bounds and Cumulative Step-Size Indexing (`Lemma 3`, `Lemma 5`)

- **Source location**: `Lemma 3` (Section 5.1 and Appendix C) and `Lemma 5` (Section 5.2 and Appendix D).
- **Discrepancies**:
  1. **Omitted initial consensus disagreement**: Unrolling $X(k) = (W^k \otimes I_p)X(0) - \sum_{m=0}^{k-1}(W^{k-1-m} \otimes I_p)\operatorname{diag}(\alpha_i(m))\nabla f(X(m))$ drops the homogeneous initial-state term $(W^k \otimes I_p)X(0)$ in Appendix Equations `(30)` and `(38)`, causing the stated bound $\|x_i(k) - \overline{x}(k)\| \le G \bigl(\sum_{m=0}^{k-1} \alpha_{i1}^2(m)\bigr)^{1/2} \bigl(\sum_{m=0}^{k-1} \lambda^{2(k-1-m)}\bigr)^{1/2}$ to evaluate to $0$ at $k = 0$ even when $x_i(0) \neq \overline{x}(0)$.
  2. **Single-agent vs. network-wide step-gradient energy under uncoordinated step sizes**: Because $(W^{k-1-m} - \frac{1}{n}\mathbf{1}\mathbf{1}^T)\otimes I_p$ mixes all $n$ agents' updates, the $m$-th contribution to $\|x_i(k) - \overline{x}(k)\|$ depends on the network-wide energy $\bigl(\sum_{j=1}^n \alpha_j(m)^2 \|\nabla f_j(x_j(m))\|^2\bigr)^{1/2}$ rather than agent $i$'s own step size $\alpha_{i}(m)$ alone, even when initialized in consensus ($x_i(0) = \overline{x}(0)$).
  3. **Off-by-one cumulative step-size index**: The sum $\sum_{m=0}^k \alpha_i^2(m)$ has $k + 1$ terms rather than $k$ terms, so $\alpha_i(m) \le 1/\mu$ implies $\bigl(\sum_{m=0}^k \alpha_i^2(m)\bigr)^{1/2} \le \sqrt{k + 1}/\mu$ rather than $\sqrt{k}/\mu$ (which fails at $k = 0$ since $1/\mu > 0$).
  4. **Unit-norm bound vs. Q-linear convergence**: The concluding condition on $\sum_{m=0}^{k-1} \alpha_{i1}^2(m)$ establishes the uniform unit norm bound $\|x_i(k) - \overline{x}(k)\| \le 1$ rather than Q-linear convergence.
- **Lean counterexamples**:
  - `Papers.arxiv_2206_09285.counterexample_consensus_bound_initial_disagreement` (`Counterexamples.lean:465`): $n = 2$, $f_i(x) = \frac{1}{2}x^2$, $W = \begin{pmatrix} 3/4 & 1/4 \\ 1/4 & 3/4 \end{pmatrix}$ ($\lambda = 1/2$), $\alpha = 1/2$, $x_0 = (1, -1)$ gives $\|\nabla f_i(x_i(k))\| \le 1$ for all $k, i$, while $\|x_0(0) - \overline{x}(0)\| = 1 > 0$.
  - `Papers.arxiv_2206_09285.counterexample_consensus_bound_uncoordinated_stepsizes` (`Counterexamples.lean:539`): $n = 2$, $f_i(x) = \frac{1}{2}(x - 1)^2$, $W = \begin{pmatrix} 1/2 & 1/2 \\ 1/2 & 1/2 \end{pmatrix}$ ($\lambda = 0$), consensus initialization $x_0 = (0, 0)$, and uncoordinated steps $\alpha_0 = 1/10$, $\alpha_1 = 1$ gives $\|\nabla f_i(x_i(k))\| \le 1$ (and concatenated norm $\le \sqrt{2}$), yet at $k = 1$, $\|x_0(1) - \overline{x}(1)\| = 9/20 > 1/10$ (and $> \sqrt{2}/10$).
  - `Papers.arxiv_2206_09285.counterexample_cumulative_stepsize_index` (`Counterexamples.lean:651`): $\mu = 1$, $\alpha(m) = 1$ gives $\bigl(\sum_{m=0}^k \alpha(m)^2\bigr)^{1/2} = \sqrt{k + 1} > \sqrt{k}$ for every $k \ge 0$ (and $1 > 0$ at $k = 0$).
- **Amended formalization**: `Papers.arxiv_2206_09285.lemma_bounds1_repaired` and `Papers.arxiv_2206_09285.lemma_bounds2_repaired` (`DistributedBB.lean:676,712`), including the initial disagreement decay $\lambda^k \sqrt{\sum_i \|x_i(0) - \overline{x}(0)\|^2}$, network-wide step-gradient energy $\sqrt{\sum_j \alpha_j(m)^2 \|\nabla f_j(x_j(m))\|^2}$, uniform-stepsize Cauchy–Schwarz specialization, sharp $\sqrt{k+1}/\mu$ (and $k$-term $\sqrt{k}/\mu$) cumulative step bounds, geometric tail bound $1/\sqrt{1 - \lambda^2}$, and the unit-norm consensus bound $\|x_i(k) - \overline{x}(k)\| \le 1$.

---

### 3. Spectral Range of Raw Barzilai–Borwein Step Sizes (`Corollary 1`)

- **Source location**: `Corollary 1` (Section 5.1 and Appendix A; see also the proofs of `Lemma 1` in Section 3.1 and `Lemma 2` in Appendix B).
- **Note**: For $0 < \mu \le L$, the arithmetic inequalities $\frac{1}{L} \le \frac{2}{\mu + L} \le \frac{1}{\mu}$ hold as real numbers, and the spectral bracket $\frac{1}{L} \le \alpha_{i2}(k) \le \alpha_{i1}(k) \le \frac{1}{\mu}$ holds for Barzilai–Borwein Rayleigh quotients. However, raw BB1/BB2 step sizes $\alpha_{i1}(k), \alpha_{i2}(k)$ — and their network averages $\overline{\alpha_{i1}}(k), \overline{\alpha_{i2}}(k)$ — need not satisfy $\le \frac{2}{\mu + L}$ when $\mu < L$ unless explicitly safeguarded/clamped to $[1/L, 2/(\mu + L)]$.
- **Lean counterexample**: `Papers.arxiv_2206_09285.counterexample_average_stepsize_harmonic_bound` (`Counterexamples.lean:674`). On $\mathbb{R}^2$ with $f_i(q) = \frac{1}{2}(q_0^2 + 2 q_1^2)$ ($\mu = 1 < L = 2$) and displacement $s_i = (1, 0)$ along the minimal-curvature eigendirection, both BB1 and BB2 step sizes evaluate to $1$ for every agent, so $\overline{\alpha_{i1}} = \overline{\alpha_{i2}} = 1 > 2/3 = 2/(\mu + L)$.
- **Amended formalization**: `Papers.arxiv_2206_09285.corollary_cbb1_repaired` (`DistributedBB.lean:747`), proving both the arithmetic inclusions $1/L \le 2/(\mu + L) \le 1/\mu$ and the sharp spectral bracket $1/L \le \alpha_{i2}(k+1) \le \alpha_{i1}(k+1) \le 1/\mu$ (and the same $[1/L, 1/\mu]$ inclusion for their network averages), while `distSafeguardedBBStep1_mem_Icc` and `distSafeguardedBBStep2_mem_Icc` (`DistributedBB.lean:261,316`) provide explicit clamping to $[\alpha_{\min,i}, \alpha_{\max,i}] \subseteq [1/L, 2/(\mu + L)]$.

---

### 4. Strict Negative Limit Ratio and Distributed Convergence for $\mu = L$ (`Section 6`, `Corollary 2`, `Example 1`)

- **Source location**: `Section 6` (`Corollary 2` and `Example 1`).
- **Discrepancies**:
  1. **Impossible strict `< 0` norm ratio**: Substituting $1 - c_2 / L = 0$ (when $\mu = L$) into a strict inequality yields $\lim_{k \to \infty} \|x(k+1) - x^*\| / \|x(k) - x^*\| < 0$. Norms and their ratios are always nonnegative (including under totalized real division $0/0 = 0$). In the centralized setting with $\mu = L > 0$ and $\alpha_0 \neq 0$, BB1 and BB2 terminate at the exact minimizer in at most two steps ($x(k) = x^*$ for all $k \ge 2$).
  2. **Distributed iterates with distinct local minimizers when $\mu = L$**: Even when every local objective satisfies $\mu_i = L_i > 0$ (and global objective satisfies $\mu = L > 0$), if the local objectives do not share a common minimizer, distributed BB iterates with unit step sizes need not converge to the global minimizer $x^*$.
- **Lean counterexamples**:
  - `Papers.arxiv_2206_09285.not_norm_div_lt_zero` (`CentralizedBB.lean:675`) and `Papers.arxiv_2206_09285.counterexample_superlinear_ratio_nonneg` (`Counterexamples.lean:758`): $0 \le \|x(k+1) - x^*\| / \|x(k) - x^*\|$ for all $k$.
  - `Papers.arxiv_2206_09285.counterexample_superlinear_distributed` (`Counterexamples.lean:770`): On $\mathbb{R}$ with $n = 2$, $f_0(x) = \frac{1}{2}(x - 1)^2$ and $f_1(x) = \frac{1}{2}(x + 1)^2$ ($\mu_i = L_i = 1$, global sum $f(x) = x^2 + 1$ with $\mu = L = 2$, global average $\overline{f}(x) = \frac{1}{2}x^2 + \frac{1}{2}$ with $\overline{\mu} = \overline{L} = 1$, unique minimizer $x^* = 0$), $W = \begin{pmatrix} 3/4 & 1/4 \\ 1/4 & 3/4 \end{pmatrix}$ ($\lambda = 1/2$), $x_0 = (0, 0)$, and $\alpha_0 = (1, 1)$, both BB1 and BB2 step sizes stay identically $1$, yet $x_0(k) \to 2/3 \neq 0$, $x_1(k) \to -2/3 \neq 0$, and $\|x_0(k+1) - 0\| / \|x_0(k) - 0\| \to 1$.
- **Amended formalization**:
  - Centralized: `Papers.arxiv_2206_09285.corollary_superlinear_centralized_repaired` and `Papers.arxiv_2206_09285.example_superlinear_quadratic` (`CentralizedBB.lean:682,707`), proving exact two-step termination $x(k) = x^*$ for all $k \ge 2$ when $\mu = L > 0$ and $\alpha_0 \neq 0$.
  - Distributed: `Papers.arxiv_2206_09285.corollary_superlinear_distributed_repaired` (`DistributedBB.lean:1245`), proving exact consensus preservation and finite two-step termination $x_i(k) = x^*$ for all $k \ge 2$ and all $i$ when every $f_i$ is $\mu$-strongly convex and $\mu$-smooth ($\mu > 0$), all agents share a common minimizer $x^*$, and initialization uses consensus $x_i(0) = z_0$ with uniform nonzero step size $\alpha_0 \neq 0$.

---

### 5. Minor Indexing and Summation Typos in Display Equations (`Eqs. (15), (24)–(26)`)

- **Source location**: Equation `(15)` (Section 4) and Equations `(24)–(26)` (Section 7).
- **Discrepancies & formalization**:
  - **Equation `(15)`**: Writes $x_i(k+1) = \sum_{j \in N_i \cup \{i\}} \bigl(w_{ij} x_j(k) - \alpha_i(k)\nabla f_i(x_i(k))\bigr)$ with the gradient term inside the sum over $j$ rather than $x_i(k+1) = \sum_{j=1}^n w_{ij} x_j(k) - \alpha_i(k)\nabla f_i(x_i(k))$ as in Equation `(16)` and Appendix Equations `(29)` and `(37)`. Formalized using the intended consensus-coupled update in `distConsensusStep` and verified against the block Kronecker product `(W ⊗ I_p) X - diag(α ⊗ 1_p) ∇f(X)` in `distConsensusStep_eq_kronecker` (`DistributedBB.lean:112,480`).
  - **Equations `(24)–(26)`**: Equation `(24)` writes $\frac{1}{2}\sum_{i=1}^n x^T A_i x + b_i^T x$ without outer parentheses around $x^T A_i x + b_i^T x$, Equation `(25)` omits $\sum_{i=1}^n$ in $\nabla f(x) = \frac{1}{2}(A_i + A_i^T)x + b_i$, and Equation `(26)` writes $x^* = -2(A_i + A_i^T)^{-1} b$ instead of the global stationary solution $x^* = -\bigl(\sum_{i=1}^n (A_i + A_i^T)\bigr)^{-1}\bigl(\sum_{i=1}^n b_i\bigr)$ (which reduces to $-(A_1 + A_1^T)^{-1} b_1$ when $n = 1$). Formalized with exact Fréchet gradients and the exact global minimizer equivalence in `distQuadraticLocalObj`, `distQuadraticObj`, `hasFDerivAt_distQuadraticLocalObj`, `hasFDerivAt_distQuadraticObj`, and `isMinOn_distQuadraticObj_iff` (`DistributedQuadratic.lean:284–433`).

## Source & Attribution

- **Title**: *Q-linear Convergence of Distributed Optimization with Barzilai-Borwein Step Sizes*
- **Author(s)**: Iyanuoluwa Emiola
- **Copyright**: Copyright © 2022 Iyanuoluwa Emiola (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.09285v1 (`arXiv:2206.09285v1`, submitted 2022-06-18; arXiv math.OC)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Summary

All formalizable definitions, algorithms, assumptions, lemmas, theorems, corollaries, examples, and simulation objective models from the compiled source of `arXiv:2206.09285v1` are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) — with zero `sorry`s, zero external axioms, and zero unproven conjectures.

### Scope & Formalization Notes Boundaries

- **Centralized BB1 and BB2 Convergence (`Lemmas 1–2`)**: Formalized faithfully in `Papers/arxiv_2206_09285/CentralizedBB.lean` (`lemma_centralized_bb1_step_contraction`, `lemma_centralized_bb1`, `lemma_centralized_bb2_step_contraction`, `lemma_centralized_bb2`) for arbitrary real inner product spaces without finite-dimensionality restrictions. The Lean theorems establish both stepwise Nesterov contraction and global Q-linear convergence at rate $(1 - \mu / L)^k$ and $\bigl(\sqrt{(L - \mu)/(L + \mu)}\bigr)^k$ directly from strong convexity, Lipschitz continuity of $\nabla f$, and $1 / L \le \alpha(k) \le 2 / (\mu + L)$, deriving iterate and gradient boundedness as conclusions.
- **Distributed Convergence, Spectral Brackets, and Superlinear Termination (`Theorem 1`, `Lemmas 3–6`, `Corollaries 1–2`, `Example 1`)**: Several literal inequalities and convergence assertions in Sections 5–6 and the appendices of the preprint do not hold as stated (for example, non-diminishing distributed Barzilai-Borwein step sizes converge to an $O(\overline{\alpha})$ neighborhood of the global minimizer rather than to the exact minimizer when local minimizers differ; unrolled consensus deviations depend on initial disagreement and network-wide step-gradient energy; raw BB step sizes lie in $[1/L, 1/\mu]$ rather than $[1/L, 2/(\mu + L)]$; and isotropic $\mu = L$ objectives give two-step exact termination rather than a negative error ratio). Each discrepancy is documented in `## Formalization Notes`, refuted by a compiling Lean counterexample on strongly convex smooth quadratics in `Papers/arxiv_2206_09285/Counterexamples.lean`, and paired with a sharp amended theorem in `Papers/arxiv_2206_09285/CentralizedBB.lean` and `Papers/arxiv_2206_09285/DistributedBB.lean`.
- **Section 7 Numerical Simulations**: The two external figure PNGs (`centralized1_50.png`, `BB-Comparison111.png`) referenced in Section 7 are not bundled in the arXiv source archive. All underlying centralized least-squares and separable distributed quadratic objective functions, exact Fréchet gradients, spectral constants, global minimizer equations (with the missing summation over agents restored), and explicit Q-linear convergence trajectories are formalized analytically in `Papers/arxiv_2206_09285/DistributedQuadratic.lean` (`distributed_bb_nonvacuity_witness`).

## Section-to-Module Correspondence

| Source Section | Subject | Lean Module | Key Declarations (`namespace Papers.arxiv_2206_09285`) |
|:--- |:--- |:--- |:--- |
| Sec. 2 (Eqs. (2)–(6), Alg. 1, Assumptions 1–4) | Problem setup, BB1/BB2 step sizes, standing assumptions | `Papers/arxiv_2206_09285/CentralizedBB.lean` | `centralizedStepDev`, `centralizedGradDev`, `centralizedBBStep1`, `centralizedBBStep2`, `centralizedBB1Iter`, `centralizedBB2Iter`, `BoundedDecisionSet`, `BoundedIterates`, `BoundedGradients`, `StrictSecantCurvature` |
| Sec. 3 (Lemmas 1–2, App. B) | Centralized BB1 & BB2 Q-linear convergence | `Papers/arxiv_2206_09285/CentralizedBB.lean` | `bbStepUpperBound`, `nesterovCurvatureCoeff`, `lemma_centralized_bb1_step_contraction`, `lemma_centralized_bb1`, `lemma_centralized_bb2_step_contraction`, `lemma_centralized_bb2`, `centralized_bb_nonvacuity_witness` |
| Sec. 4 (Eqs. (9)–(16), Alg. 2) | Distributed BB step sizes, consensus step, Kronecker form | `Papers/arxiv_2206_09285/DistributedBB.lean` | `distStepDev`, `distGradDev`, `distBBStep1`, `distBBStep2`, `distSafeguardedBBStep1`, `distSafeguardedBBStep2`, `localGradStep`, `distConsensusStep`, `distBB1Iter`, `distBB2Iter`, `distConsensusStep_eq_kronecker` |
| Sec. 5 (Theorem 1, Eq. (17), Lemmas 3–6, Corollary 1, App. A, C–E) | Repaired consensus bounds, spectral bracket, and $O(\overline{\alpha})$ neighborhood Q-linear convergence | `Papers/arxiv_2206_09285/DistributedBB.lean` | `dist_triangle_inequality`, `lemma_bounds1_repaired`, `lemma_bounds2_repaired`, `corollary_cbb1_repaired`, `avg_step_size_gt_one_div_mul`, `nesterov_coeff_div_mul_le_one`, `lemma_bounds_neighborhood1_repaired`, `lemma_bounds_neighborhood2_repaired`, `theorem_main_result_repaired`, `corollary_main_result_safeguarded_bb` |
| Sec. 6 (Corollary 2, Example 1) | Isotropic ($\mu = L$) two-step exact termination | `Papers/arxiv_2206_09285/CentralizedBB.lean`, `Papers/arxiv_2206_09285/DistributedBB.lean` | `not_norm_div_lt_zero`, `corollary_superlinear_centralized_repaired`, `example_superlinear_quadratic`, `corollary_superlinear_distributed_repaired` |
| Sec. 7 (Centralized simulation objective, Eqs. (24)–(26)) | Least-squares and separable distributed quadratic models & witness | `Papers/arxiv_2206_09285/DistributedQuadratic.lean` | `centralizedLeastSquaresObj`, `hasGradientAt_centralizedLeastSquaresObj`, `distQuadraticLocalObj`, `distQuadraticObj`, `hasGradientAt_distQuadraticObj`, `isMinOn_distQuadraticObj_iff`, `distributed_bb_nonvacuity_witness` |
| Secs. 5–6 formalization notes refutations | Compiling counterexamples on strongly convex smooth objectives | `Papers/arxiv_2206_09285/Counterexamples.lean` | `counterexample_main_theorem_and_neighborhood_lemmas`, `counterexample_consensus_bound_initial_disagreement`, `counterexample_consensus_bound_uncoordinated_stepsizes`, `counterexample_cumulative_stepsize_index`, `counterexample_average_stepsize_harmonic_bound`, `counterexample_superlinear_ratio_nonneg`, `counterexample_superlinear_distributed` |

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2206_09285
```

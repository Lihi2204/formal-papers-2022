# On Distributed Exact Sparse Linear Regression over Networks (`arXiv:2204.00529v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, algorithms, and theorems from Tu Anh-Nguyen and César A. Uribe, *On Distributed Exact Sparse Linear Regression over Networks* (`arXiv:2204.00529v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record three mathematical statement discrepancies identified while formalizing Tu Anh-Nguyen and César A. Uribe, *On Distributed Exact Sparse Linear Regression over Networks* (`arXiv:2204.00529v1`, `root.tex`), together with compiling Lean 4 counterexamples on genuine carriers and the sharpened statements proved in the formalization.

---

### 1. Strict Lagrangian Duality Gap in Lemma 1 and Missing Zero-Gap Hypothesis in Theorem 3

- **Source location**: `arXiv:2204.00529v1`, `root.tex`, Lemma 1 (lines 193–204, proof lines 205–240) and Theorem 3 (lines 299–315, proof lines 317–351).
- **Note**:
  - Lemma 1 asserts unconditionally that $\max_y \phi(y) = z_{\mathrm{QIP}}$, where $\phi(y) = \min_{s^i \in S^p_k,\, -M s^i \le w^i \le M s^i} f(w, y)$ is the Lagrangian dual obtained by dualizing only the consensus constraints $L v^j = 0$.
  - In the proof (`root.tex:215–217`), the authors rewrite
    $$\min_{s^i \in S^p_k,\, -M s^i \le w^i \le M s^i} f(w, \hat{y}) = \max_y \min_{-M \hat{s}^i \le w^i \le M \hat{s}^i} f(w, y),$$
    and then commute $\min_{s \in (S^p_k)^N}$ with $\max_y$. Because $\hat{y}$ maximizes $\phi(y) = \min_{s \in (S^p_k)^N} g(s, y)$ rather than $g(\hat{s}, y)$ for a fixed sparsity tuple $\hat{s}$, one only has $\phi(\hat{y}) = g(\hat{s}, \hat{y}) \le \sup_y g(\hat{s}, y)$. Because the union of big-$M$ hyperrectangles over $s \in (S^p_k)^N$ is non-convex, strong duality $\sup_y \phi(y) = z_{\mathrm{QIP}}$ can fail with a strictly positive duality gap.
  - Consequently, Theorem 3 (`root.tex:299–315`) also requires the zero-duality-gap hypothesis $\max_y \phi(y) = z_{\mathrm{QIP}}$ (as well as uniqueness of the inner Lagrangian minimizer at dual maximizers when $\phi$ is nonsmooth, and $E(\mathcal{G}) \ne \emptyset$ in Eq. (7) at `root.tex:312`).
- **Lean counterexample**: `Papers.arxiv_2204_00529.lemma1_and_thm1_duality_gap_counterexample` in `Papers/arxiv_2204_00529/ErrataCounterexamples.lean` constructs a 2-agent connected complete network ($N = 2, p = 2, k = 1, \gamma = \frac{1}{2}, M = 100$) satisfying $M \ge \sqrt{\frac{\gamma}{2}\sum_{i=1}^N \|Y^i\|_2^2}$, where $z_{\mathrm{QIP}} = 90$ while $\phi(y) \le \frac{1079}{12} < 90$ for every $y \in \mathbb{R}^{2 \times 2}$.
- **Amended formalization**:
  - `Papers.arxiv_2204_00529.dualFunc_le_qipOptVal` (`Papers/arxiv_2204_00529/ProblemFormulation.lean`) proves unconditional weak duality $\phi(y) \le z_{\mathrm{QIP}}$.
  - `Papers.arxiv_2204_00529.zero_duality_gap_iff_saddle` (`Papers/arxiv_2204_00529/ProblemFormulation.lean`) establishes the exact necessary and sufficient saddle-point condition for $\phi(\hat{y}) = z_{\mathrm{QIP}}$.
  - `Papers.arxiv_2204_00529.eventually_sparsity_eq_of_isDeslrTraj`, `Papers.arxiv_2204_00529.tendsto_primal_of_isDeslrTraj`, and `Papers.arxiv_2204_00529.eventually_avgEdgeDiff_le_of_isDeslrTraj` (`Papers/arxiv_2204_00529/DualConvergence.lean`) prove Theorem 3 with the explicit zero-duality-gap hypothesis, dual-optimum inner uniqueness, and nonemptiness of $E(\mathcal{G})$.

---

### 2. Supergradient vs. Fréchet Gradient at Non-Unique Minimizers in Proposition 2

- **Source location**: `arXiv:2204.00529v1`, `root.tex`, Proposition 2 (lines 245–260).
- **Note**:
  - Proposition 2 states that $\phi(y)$ is concave and continuous with gradient $\nabla \phi(y) = [L \hat{v}^1; \dots; L \hat{v}^p]$ for any $(\hat{v}^1, \dots, \hat{v}^p, s) \in \argmin f(w, y)$.
  - While $\phi(y)$ is indeed concave and continuous everywhere, the discrete minimization over $(S^p_k)^N$ can admit multiple optimal solutions at symmetric multipliers $y$ whose Laplacian images $[L\hat{v}^1; \dots; L\hat{v}^p]$ differ, creating a nonsmooth kink where $\phi$ is not Fréchet differentiable and $[L\hat{v}^1; \dots; L\hat{v}^p]$ is a supergradient rather than a gradient.
- **Lean counterexample**: `Papers.arxiv_2204_00529.prop1_non_differentiable_kink_counterexample` in `Papers/arxiv_2204_00529/ErrataCounterexamples.lean` constructs a symmetric 2-agent connected network ($N = 2, p = 2, k = 1, \gamma = 1, M = 100$) where at $y = 0$, two distinct minimizers attain $\phi(0) = \frac{3}{4}$ with distinct Laplacian images $L v^1$, and proves `¬ DifferentiableAt ℝ (dualFunc kinkGraph kinkX kinkY 1 100 1) 0`.
- **Amended formalization**:
  - `Papers.arxiv_2204_00529.hasSupergradient_dualFunc` (`Papers/arxiv_2204_00529/DualConvergence.lean`) proves that $[L\hat{v}^1; \dots; L\hat{v}^p]$ is unconditionally a supergradient of $\phi$ at every $y$ for any minimizer of $f(\cdot, y)$.
  - `Papers.arxiv_2204_00529.hasFDerivAt_dualFunc_of_unique_minimizer` (`Papers/arxiv_2204_00529/DualConvergence.lean`) proves Fréchet differentiability of $\phi$ with derivative $[L\hat{v}^1; \dots; L\hat{v}^p]$ whenever the minimizer of $f(\cdot, y)$ over the big-$M$ sparse domain is unique.

---

### 3. Omitted Scalar Factor $\gamma$ in the Gradient Formula of Proposition 5

- **Source location**: `arXiv:2204.00529v1`, `root.tex`, Proposition 5 (lines 464–471).
- **Note**:
  - For $c(s) = \frac{1}{2}(\bar{Y}^T - d^T)\bigl(I + \gamma \sum_{r=1}^p s_r K_r\bigr)^{-1}(\bar{Y} - d) - \frac{1}{2} d^T d + \bar{Y}^T d$, Proposition 5 states that
    $$\nabla_{s_i} c(s) = -\frac{1}{2} \alpha(s)^T K_i \alpha(s), \qquad \alpha(s) = \Bigl(I + \gamma \sum_{r=1}^p s_r K_r\Bigr)^{-1}(\bar{Y} - d).$$
  - Differentiating $A(s)^{-1}$ where $A(s) = I + \gamma \sum_{r=1}^p s_r K_r$ yields $\frac{\partial A(s)}{\partial s_i} = \gamma K_i$, so the exact partial derivative carries an additional factor of $\gamma$:
    $$\frac{\partial c}{\partial s_i}(s) = -\frac{\gamma}{2} \alpha(s)^T K_i \alpha(s).$$
    The two formulas agree only when $\gamma = 1$.
- **Lean counterexample**: `Papers.arxiv_2204_00529.prop3_gamma_factor_counterexample` in `Papers/arxiv_2204_00529/ErrataCounterexamples.lean` evaluates the 1-feature instance ($p = 1, \gamma = 2, \bar{X} = 1, \bar{Y} = (1), d = (0)$), proving that $c(s) = \frac{1}{2}(1 + 2s)^{-1}$ has derivative $-1$ at $s = 0$, whereas $-\frac{1}{2} \alpha(0)^T K_1 \alpha(0) = -\frac{1}{2} \ne -1$.
- **Amended formalization**: `Papers.arxiv_2204_00529.hasFDerivAt_outerApproxVal` and `Papers.arxiv_2204_00529.partial_deriv_outerApproxVal` in `Papers/arxiv_2204_00529/LocalOuterApprox.lean` prove the exact Fréchet and partial derivatives with the $-\frac{\gamma}{2}$ coefficient alongside convexity (`outerApproxVal_convexOn`) and continuity (`outerApproxVal_continuousOn`) on $\mathrm{conv}(S^p_k)$.

## Source & Attribution

- **Title**: *On Distributed Exact Sparse Linear Regression over Networks*
- **Author(s)**: Tu Anh-Nguyen, César A. Uribe
- **Copyright**: Copyright © 2022 Tu Anh-Nguyen, César A. Uribe (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.00529 (`arXiv:2204.00529v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all analytical and algorithmic results in Sections 1–5 of `arXiv:2204.00529v1` under standard Lean axioms:

1. **Centralized vs. Distributed Big-$M$ QIP Reformulation (Sections 1–2)**:
   - Formalizes the $\ell_0$-constrained Tikhonov regression problem $\min_{\|w\|_0 \le k} \frac{1}{2}\sum_{i=1}^N \|Y^i - X^i w\|_2^2 + \frac{1}{\gamma}\|w\|_2^2$ and its distributed big-$M$ quadratic integer programming (QIP) reformulation with graph-Laplacian coupling $L v^j = 0$.
   - Proves that on any connected undirected network $\mathcal{G}$, $L v^j = 0$ for all $j \in \llbracket p \rrbracket$ is equivalent to network-wide consensus $w^1 = \dots = w^N$, and that the two optimization problems have identical optimal values whenever $M \ge \sqrt{\frac{\gamma}{2}\sum_{i=1}^N \|Y^i\|_2^2}$.
2. **Lagrangian Duality, Dual Differentiability, and Consensus Convergence (Sections 2 and 4)**:
   - Proves unconditional weak Lagrangian duality $\phi(y) \le z_{\mathrm{QIP}}$ and the exact saddle-point equivalence for zero duality gap $\phi(\hat{y}) = z_{\mathrm{QIP}}$.
   - Proves global concavity and continuity of $\phi(y)$, supergradient validity of $[L\hat{v}^1; \dots; L\hat{v}^p]$ at every inner minimizer, and Danskin Fréchet differentiability when the inner minimizer is unique.
   - Formalizes the decentralized dual-ascent scheme (Algorithm 1), proves convergence of diminishing-step-size subgradient ascent on finite-dimensional inner product spaces, and establishes asymptotic primal consensus, optimal regressor convergence (Theorem 3, under the repaired zero-duality-gap and dual-optimum uniqueness hypotheses), and agent-wise Cauchy convergence (Remark 1).
3. **Local QIP Transformation and Cutting-Plane Outer Approximation (Sections 3 and 5)**:
   - Proves the algebraic equivalence transforming the local agent subproblem into $\min_{\|w\|_0 \le k} \frac{1}{2}(\|\bar{Y} - \bar{X}w\|_2^2 + \frac{1}{\gamma}\|w\|_2^2) + d^T \bar{X} w$ up to an explicit additive constant.
   - Proves the Woodbury push-through matrix identity and closed-form evaluation of $c(s)$ for binary $s \in S^p_k$ (Proposition 4).
   - Proves convexity and continuity of $c(s)$ on $\mathrm{conv}(S^p_k)$ via matrix inverse convexity and establishes its exact partial derivatives $\nabla_{s_i} c(s) = -\frac{\gamma}{2} \alpha(s)^T K_i \alpha(s)$ (Proposition 5, restoring the factor $\gamma$).
   - Formalizes the cutting-plane outer approximation solver (Algorithm 2) and proves monotonicity of master lower bounds, global optimality upon meeting the stopping criterion $\eta_t \ge c(s_t)$, and finite termination within at most $|S^p_k| + 1$ iterations.
4. **Scope Boundaries & Amended Statements**:
   - Numerical simulation plots in Section 4 (Figures 1–3) are empirical experiments outside the formal scope; Remark 1's analytical Cauchy convergence statement is formalized.
   - Three statement discrepancies in `arXiv:2204.00529v1`—the missing zero-duality-gap hypothesis in Lemma 1 and Theorem 3, nonsmooth supergradient behavior at tied inner minimizers in Proposition 2, and the missing $\gamma$ factor in Proposition 5's gradient formula—are documented with compiling counterexamples and amended theorems in `## Formalization Notes`.

## Module Overview

| Source Reference (`arXiv:2204.00529v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1–2, Eqs. (1)–(2), Lemma 1 | `Papers/arxiv_2204_00529/ProblemFormulation.lean` | `l0Norm`, `sparsityPatternSet`, `centralizedObj`, `centralizedOptVal`, `qipObj`, `IsQipFeasible`, `qipOptVal`, `lapMatrix_mulVec_featureVec_eq_zero_iff`, `qipOptVal_eq_centralizedOptVal`, `lagrangian`, `dualFunc`, `dualFunc_le_qipOptVal`, `zero_duality_gap_iff_saddle` |
| Sec. 2 & 4, Prop. 2, Alg. 1, Thm. 3, Rem. 1 | `Papers/arxiv_2204_00529/DualConvergence.lean` | `dualFunc_concaveOn`, `dualFunc_continuous`, `hasSupergradient_dualFunc`, `hasFDerivAt_dualFunc_of_unique_minimizer`, `IsDeslrTraj`, `subgradient_ascent_tendsto_argmax`, `eventually_sparsity_eq_of_isDeslrTraj`, `tendsto_primal_of_isDeslrTraj`, `eventually_avgEdgeDiff_le_of_isDeslrTraj`, `cauchySeq_agent_of_isDeslrTraj` |
| Sec. 3 & 5, Eqs. (7)–(13), Props. 4–5, Alg. 2 | `Papers/arxiv_2204_00529/LocalOuterApprox.lean` | `localInnerObj_eq_transformedInnerObj`, `woodbury_pushThrough`, `prop_apply_woodbury`, `matrix_inv_quad_convex`, `outerApproxVal_convexOn`, `outerApproxVal_continuousOn`, `hasFDerivAt_outerApproxVal`, `partial_deriv_outerApproxVal`, `OuterApproxTraj`, `outerApprox_eta_mono`, `outerApprox_optimal_of_stop`, `outerApprox_finite_termination` |
| Sec. 2–3 Discrepancies | `Papers/arxiv_2204_00529/ErrataCounterexamples.lean` | `lemma1_and_thm1_duality_gap_counterexample`, `prop1_non_differentiable_kink_counterexample`, `prop3_gamma_factor_counterexample` |
| Umbrella Export | `Papers/arxiv_2204_00529.lean` | Re-exports all four modules in `namespace Papers.arxiv_2204_00529` |

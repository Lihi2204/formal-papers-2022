# Neural Collapse with Normalized Features (`arXiv:2209.09211v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Can Yaras, Peng Wang, Zhihui Zhu, Laura Balzano, and Qing Qu, *"Neural Collapse with Normalized Features: A Geometric Analysis over the Riemannian Manifold"* (`arXiv:2209.09211v2`, compiled root `main_revised.tex`).

## Formalization Notes

The notes below record mathematical statement and proof-step discrepancies observed in the compiled source `main_revised.tex` (`arXiv:2209.09211v2`) when formalizing its definitions and theorems in Lean 4.

### 1. Rotational Null Directions and Hessian Non-Degeneracy (Theorem 3.2)

- **Compiled location**: `Sections_revised_main/results.tex`, lines 49–50 (Theorem 3.2, `arXiv:2209.09211v2`).
- **Source statement**: The first bullet of Theorem 3.2 states that every Riemannian critical point $(\mathbf{W}, \mathbf{H})$ of the normalized UFM cross-entropy problem (Problem (P1)) that is not a local minimizer is a Riemannian strict saddle point, *"in the sense that the Riemannian Hessian $\mathrm{Hess}\,f(\mathbf{W}, \mathbf{H})$ at the critical point $(\mathbf{W}, \mathbf{H})$ is non-degenerate, and there exists a direction $\mathbf{\Delta} = (\mathbf{\Delta}_{\mathbf{W}}, \mathbf{\Delta}_{\mathbf{H}}) \in \mathrm{T}_{\mathbf{W}}\mathcal{OB}(d,K) \times \mathrm{T}_{\mathbf{H}}\mathcal{OB}(d,N)$ such that $\mathrm{Hess}\,f(\mathbf{W}, \mathbf{H})[\mathbf{\Delta}, \mathbf{\Delta}] < 0$."*
- **Note**: Under all standing assumptions of the theorem ($n \ge 1$ balanced samples, $d > K \ge 2$, and $0 < \tau < 2(d-2)(1 + (K \bmod 2)/K)^{-1}$), the Riemannian Hessian at a non-local-minimum critical point is never non-degenerate. As noted later in `Sections_revised_main/results.tex` (line 66), the objective $f(\mathbf{W}, \mathbf{H}) = g(\tau \mathbf{W}^\top \mathbf{H})$ and the oblique manifold constraints $\mathcal{OB}(d, K) \times \mathcal{OB}(d, N)$ are invariant under simultaneous left-orthogonal transformations $(\mathbf{W}, \mathbf{H}) \mapsto (\mathbf{Q}\mathbf{W}, \mathbf{Q}\mathbf{H})$ for $\mathbf{Q} \in O(d)$. Any infinitesimal rotation $(\mathbf{A}\mathbf{W}, \mathbf{A}\mathbf{H})$ with $\mathbf{A}^\top = -\mathbf{A}$ is tangent to $\mathcal{OB}(d, K) \times \mathcal{OB}(d, N)$ and lies in $\ker(\mathrm{Hess}\,f(\mathbf{W}, \mathbf{H}))$ at every critical point $(\mathbf{W}, \mathbf{H})$; whenever $\operatorname{rank}([\mathbf{W}, \mathbf{H}]) \ge 1$ and $d \ge 2$, a skew-symmetric matrix $\mathbf{A}$ acting nontrivially on a column of $\mathbf{W}$ or $\mathbf{H}$ produces a nonzero tangent vector in the kernel of the Riemannian Hessian.
- **Compiling Lean counterexample**: `Papers.arxiv_2209_09211.nonGlobalCriticalPoint_witness` in [`LandscapeAnalysis.lean`](Papers/arxiv_2209_09211/LandscapeAnalysis.lean) constructs the critical point $p = (\mathbf{e}_0 \mathbf{1}_2^\top, \mathbf{e}_0 \mathbf{1}_2^\top)$ on `UFMManifold 3 2 1` ($d = 3$, $K = 2$, $n = 1$, $\tau = 1 < \mathrm{landscapeTempBound}\,3\,2 = 2$), proves all standing landscape hypotheses hold, proves $p$ is a critical point (`∈ TauCeti.criticalPoints`), is not a local minimizer (`¬ IsLocalMin`), and admits a strictly negative-curvature direction, while proving `¬ TauCeti.IsManifoldNondegenerateCriticalPoint` via the explicit nonzero rotational null vector $\Delta_1 = (\mathbf{e}_1 \mathbf{1}_2^\top, \mathbf{e}_1 \mathbf{1}_2^\top) \in \ker(\mathrm{TauCeti.criticalHessian}\,f(p))$.
- **Formalized resolution**: `strictSaddle_of_not_isLocalMin` formalizes the strict negative-curvature property ($\exists \mathbf{\Delta},\ \mathrm{Hess}\,f(p)[\mathbf{\Delta}, \mathbf{\Delta}] < 0$) without asserting Hessian non-degeneracy, and `isMinOn_of_isLocalMin` and `satisfiesNeuralCollapse_of_isLocalMin` establish that every local minimizer is a global Neural Collapse minimizer under the exact standing hypotheses.

### 2. Case 2 Singular-Vector Inequality in Negative-Curvature Proof (Proposition 2)

- **Compiled location**: `Sections_revised_main/appendix.tex`, lines 589–596 (Proposition 2, Case 2, `arXiv:2209.09211v2`).
- **Source proof step**: Assuming $\beta_i \neq 0$ for all $i \in [N]$ at a non-optimal critical point $(\mathbf{W}, \mathbf{H})$ under $d > K$ and $\tau < 2(d-2)(1+(K \bmod 2)/K)^{-1}$, the proof picks unit leading singular vectors $\mathbf{u}_1 \in \mathbb{R}^K$, $\mathbf{v}_1 \in \mathbb{R}^N$ of $\mathbf{G} = \nabla g(\mathbf{M})$ with $\mathbf{u}_1^\top \mathbf{G} \mathbf{v}_1 = \|\mathbf{G}\|$, sets $\mathbf{\Delta} = (\mathbf{a}(-\mathbf{u}_1/n^{1/4})^\top, \mathbf{a}(n^{1/4}\mathbf{v}_1)^\top)$ with $\mathbf{a} \in \mathbb{S}^{d-1}$ orthogonal to all columns of $\mathbf{W}$ and $\mathbf{H}$, and claims at lines 591 and 595 that
  $$-\sum_{k=1}^K \frac{\alpha_k u_{1,k}^2}{\sqrt{n}} - \sum_{i=1}^N \sqrt{n}\,\beta_i v_{1,i}^2 < 2\|\mathbf{G}\|, \qquad \mathrm{Hess}\,f(\mathbf{W}, \mathbf{H})[\mathbf{\Delta}, \mathbf{\Delta}] < 0,$$
  because at least one index satisfies $\alpha_k > -\sqrt{n}\|\mathbf{G}\|$ or $\beta_i > -\|\mathbf{G}\|/\sqrt{n}$.
- **Note**: A single coordinate satisfying $\alpha_k > -\sqrt{n}\|\mathbf{G}\|$ or $\beta_i > -\|\mathbf{G}\|/\sqrt{n}$ does not bound the weighted sums over the leading singular vectors $\mathbf{u}_1, \mathbf{v}_1$: other coordinates $\alpha_k$ or $\beta_i$ can be strictly more negative than $-\sqrt{n}\|\mathbf{G}\|$ or $-\|\mathbf{G}\|/\sqrt{n}$ (down to $-\sqrt{Kn}\|\mathbf{G}\|$) while $\mathbf{u}_1$ and $\mathbf{v}_1$ concentrate on those coordinates. Consequently, both inequalities (591) and (595) can fail for the constructed rank-one direction $\mathbf{\Delta}$ on valid Case 2 critical points.
- **Compiling Lean counterexample**: `Papers.arxiv_2209_09211.prop_negative_curva_case2_counterexample` in [`LandscapeAnalysis.lean`](Papers/arxiv_2209_09211/LandscapeAnalysis.lean) constructs $(d, K, n, \tau) = (6, 5, 1, 1/10)$ with $\tau < \mathrm{landscapeTempBound}\,6\,5 = 20/3$, the rank-one critical point $\mathbf{W} = \mathbf{H} = \mathbf{e}_0 \mathbf{s}^\top$ for $\mathbf{s} = (1, 1, -1, -1, -1)$ (which satisfies all standing assumptions and $\beta_i < 0$ for all $i \in [5]$), $\mathbf{a} = \mathbf{e}_1$, and unit leading singular vectors $\mathbf{u}_1 = (\mathbf{e}_0 - \mathbf{e}_1)/\sqrt{2}$, $\mathbf{v}_1 = -\mathbf{u}_1$ achieving $\mathbf{u}_1^\top \mathbf{G} \mathbf{v}_1 = \|\mathbf{G}\| = 1/5$. It proves under standard Lean axioms that the left-hand side of (591) strictly exceeds $2\|\mathbf{G}\| = 2/5$ and that $\mathrm{Hess}\,f(\mathbf{W}, \mathbf{H})[\mathbf{\Delta}, \mathbf{\Delta}] > 0$.
- **Formalized resolution**: The statement of Proposition 2 itself holds unconditionally. In [`LandscapeAnalysis.lean`](Papers/arxiv_2209_09211/LandscapeAnalysis.lean), `exists_hessian_lt_zero_of_not_isMinOn` proves Case 2 via a full row-summation argument: given any point $p' = (\mathbf{W}', \mathbf{H}')$ with $f(p') < f(p)$ and the orthogonal unit vector $\mathbf{a} \perp \operatorname{col}(\mathbf{W}), \operatorname{col}(\mathbf{H})$, forming the $d$ tangent directions $\mathbf{\Delta}^{(r)} = (\mathbf{a}(\mathbf{w}'^r)^\top, \mathbf{a}(\mathbf{h}'^r)^\top)$ for $r \in [d]$ and summing `hessian_ceManifoldObjective_self` yields $\sum_{r=1}^d \mathrm{Hess}\,f(p)[\mathbf{\Delta}^{(r)}, \mathbf{\Delta}^{(r)}] \le 2\bigl(f(p') - f(p)\bigr) < 0$, forcing at least one $\mathbf{\Delta}^{(r)}$ to have strictly negative curvature.

### 3. Normalization and Temperature Factors in Intermediate Displays (Appendix C.2)

- **Compiled location**: `Sections_revised_main/appendix.tex`, lines 291–293 and 371–385 (Lemma C.2 proof).
- **Note**: Intermediate displays in the appendix omit the normalization factor $1/N = 1/(Kn)$ in $g(\mathbf{M})$ and set $\tau = 1$ inside $\exp(\tau)$ and $\exp(-\tau/(K-1))$; additionally, line 334 writes $\mathbf{W}\mathbf{g}_K$ for $\mathbf{W}\mathbf{g}_N$. Under the exact normalized objective `logitObjective K n M`, at Neural Collapse one has $\alpha_k = -p_{\mathrm{off}}$ and $\beta_i = -p_{\mathrm{off}}/n$ with $\|\nabla g(\mathbf{M})\| \le p_{\mathrm{off}}/\sqrt{n}$ where $p_{\mathrm{off}} = \exp(-\tau/(K-1))/(\exp(\tau) + (K-1)\exp(-\tau/(K-1)))$, so the spectral-norm characterization in Lemma C.2 (`isMinOn_ceManifoldObjective_univ_iff_alpha_beta`) holds identically.

### 4. Minor Typographical Slips in Gradient Displays (Section 2 & Appendix C.1)

- **Compiled location**: `Sections_revised_main/formulation.tex`, line 79, and `Sections_revised_main/appendix.tex`, lines 300–302.
- **Note**: Display-only equations write $\nabla g(\mathbf{W})^\top$ in place of $\nabla g(\mathbf{M})^\top$, and swap the subscripts $\mathrm{grad}_{\mathbf{W}}$ and $\mathrm{grad}_{\mathbf{H}}$ in the appendix display of the first-order optimality conditions. The formalization uses the exact Riemannian tangent projections proved in `ufmTangentW_mgradient_ceManifoldObjective` and `ufmTangentH_mgradient_ceManifoldObjective` in [`RiemannianGradient.lean`](Papers/arxiv_2209_09211/RiemannianGradient.lean).

## Source & Attribution

- **Title**: *Neural Collapse with Normalized Features: A Geometric Analysis over the Riemannian Manifold*
- **Author(s)**: Can Yaras, Peng Wang, Zhihui Zhu, Laura Balzano, Qing Qu
- **Copyright**: Copyright © 2022 Can Yaras, Peng Wang, Zhihui Zhu, Laura Balzano, Qing Qu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.09211 (`arXiv:2209.09211v2`); arXiv cs.LG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: All mathematical definitions, lemmas, propositions, and theorems from the compiled manuscript (`Sections_revised_main/{formulation,results,experiments,appendix}.tex`) are formalized faithfully on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, including the oblique manifold structure on $\mathcal{OB}(d, K) \times \mathcal{OB}(d, Kn)$, the global optimality theorem (Theorem 3.1), the strict-saddle and no-spurious-local-minima landscape theorem (Theorem 3.2), all supporting lemmas and propositions (Lemma B.1, Proposition 1, Lemma C.1, Lemma C.2, Lemma C.3, Lemma C.4, Lemma C.5, Proposition 2), the explicit Riemannian gradient and Hessian derivations, and the analytical label-smoothing comparison in Section 4.6.
- **Formalization notes & empirical remarks**: As detailed in `## Formalization Notes`, simultaneous left-orthogonal $O(d)$ invariance prevents the Riemannian Hessian from being non-degenerate at non-local-minimum critical points (`nonGlobalCriticalPoint_witness`), so `strictSaddle_of_not_isLocalMin` proves the strict negative-curvature property without claiming Hessian invertibility; in addition, the Case 2 leading-singular-vector bound in `Sections_revised_main/appendix.tex` (Proposition 2) fails on valid Case 2 critical points (`prop_negative_curva_case2_counterexample`), and `exists_hessian_lt_zero_of_not_isMinOn` proves Case 2 unconditionally via a full row-summation argument. Empirical deep-network/UFM training plots and tables (`Sections_revised_main/experiments.tex`, Sections 4.1–4.5) and future-work conjectures ($d \ll K$, unrestricted $\tau$, landscapes of focal and supervised contrastive losses beyond their definitions in `Defs.lean`) are non-theorem experimental/conjectural remarks outside formal proof scope.

## Module Map

| Module | Role |
|:--- |:--- |
| [`Papers/arxiv_2209_09211.lean`](Papers/arxiv_2209_09211/) | Root export importing all nine paper modules |
| [`Defs.lean`](Papers/arxiv_2209_09211/Defs.lean) | Sample indexing, `ObliqueSpace` / `UFMManifold`, CE/FL/LS/SC losses, `NC1`–`NC3`, `α`, `β` |
| [`SimplexETF.lean`](Papers/arxiv_2209_09211/SimplexETF.lean) | Sphere-inscribed simplex ETF properties, existence for `2 ≤ K ≤ d`, and NC structure |
| [`GlobalOptimality.lean`](Papers/arxiv_2209_09211/GlobalOptimality.lean) | Supporting-hyperplane CE bound, single-slice reduction, and global optimality (Theorem 3.1) |
| [`LabelSmoothing.lean`](Papers/arxiv_2209_09211/LabelSmoothing.lean) | Label-smoothing evaluation and `τ → +∞` divergence comparison (`NC` vs. rank-1) |
| [`CrossEntropyCalculus.lean`](Papers/arxiv_2209_09211/CrossEntropyCalculus.lean) | `C^∞` smoothness, first/second Fréchet derivatives, and convexity of `ceLoss` / `logitObjective` |
| [`RiemannianGradient.lean`](Papers/arxiv_2209_09211/RiemannianGradient.lean) | Product tangent-matrix bridge, Riemannian gradients (`grad_W`, `grad_H`), and critical points |
| [`RiemannianCalculus.lean`](Papers/arxiv_2209_09211/RiemannianCalculus.lean) | Extrinsic-to-intrinsic Riemannian Hessian formulas and bridge to `TauCeti.criticalHessian` |
| [`FirstOrderOptimality.lean`](Papers/arxiv_2209_09211/FirstOrderOptimality.lean) | Multiplier identities, trace conservation, spectral optimality iff, and `β_i = 0` collapse |
| [`LandscapeAnalysis.lean`](Papers/arxiv_2209_09211/LandscapeAnalysis.lean) | Strict-saddle and global landscape theorem (Theorem 3.2), witnesses, and counterexamples |
| [`ObliqueManifold.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/RiemannianGradient/ObliqueManifold.lean) | Paper-independent oblique manifold geometry, round metric, gradient, and Hessian API |

## Key Formalized Results

| Source item | Compiled location | Lean declaration(s) |
|:--- |:--- |:--- |
| Unnormalized/normalized UFM & Riemannian derivatives | `formulation.tex:41-93` | `ceUnnormalizedObjective_smul_left`, `ufmTangentW_mgradient_ceManifoldObjective`, `ufmTangentH_mgradient_ceManifoldObjective`, `hessian_ceManifoldObjective_self` |
| Theorem 3.1 (Global Optimality Condition) | `results.tex:13-29` | `ceManifoldObjective_ge_and_eq_iff`, `isMinOn_ceManifoldObjective_univ_iff`, `ceOptimalValue_le_ceAmbientObjective`, `ceAmbientObjective_eq_ceOptimalValue_iff_satisfiesNeuralCollapse`, `exists_satisfiesNeuralCollapse_ufmManifold` |
| Theorem 3.2 (Global Landscape Analysis) | `results.tex:46-56` | `isMinOn_of_isLocalMin`, `strictSaddle_of_not_isLocalMin`, `satisfiesNeuralCollapse_of_isLocalMin`, `ceManifoldObjective_eq_optimal_of_isLocalMin`, `globalMin_landscape_witness`, `nonGlobalCriticalPoint_witness` |
| Label-smoothing comparison (Section 4.6) | `experiments.tex:122-130` | `labelSmoothingAmbientObjective_of_satisfiesNeuralCollapse`, `labelSmoothingAmbientObjective_rankOne`, `tendsto_labelSmoothingAmbientObjective_neuralCollapse_atTop` |
| Lemma B.1 | `appendix.tex:192-200` | `isMinOn_ceManifoldObjective_replicateColumns` |
| Proposition 1 | `appendix.tex:210-215` | `ceOptimalValue_le_ceBarObjective`, `ceBarObjective_eq_ceOptimalValue_iff`, `isMinOn_ceBarManifoldObjective_univ_iff` |
| Lemma C.1 | `appendix.tex:309-327` | `alphaVec_eq_inner_frameCol`, `betaVec_eq_inner_frameCol`, `criticalPoints_eq_alphaVec_smul_frameCol`, `criticalPoints_eq_betaVec_smul_frameCol`, `abs_alphaVec_eq_norm_frameCol`, `abs_betaVec_eq_norm_frameCol` |
| Lemma C.2 | `appendix.tex:358-364` | `isMinOn_of_criticalPoints_alphaVec_betaVec_le`, `alphaVec_betaVec_le_of_satisfiesNeuralCollapse`, `isMinOn_ceManifoldObjective_univ_iff_alpha_beta` |
| Lemma C.3 | `appendix.tex:418-420` | `sum_alphaVec_eq_sum_betaVec` |
| Lemma C.4 | `appendix.tex:430-432` | `exists_frameCol_eq_of_betaVec_eq_zero` |
| Lemma C.5 | `appendix.tex:457-462` | `exists_unit_orthogonal_forall_temp`, `exists_unit_orthogonal_and_sum_inner_sq_lt` |
| Proposition 2 | `appendix.tex:496-501` | `exists_hessian_lt_zero_of_not_isMinOn`, `prop_negative_curva_case2_counterexample` |

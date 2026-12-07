# Convergence Rate Analysis of Gradient Descent-Ascent for Convex-Concave Saddle-Point Problems (`arXiv:2209.01272v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Moslem Zamani, Hadi Abbaszadehpeivasti, and Etienne de Klerk, *Convergence rate analysis of the gradient descent-ascent method for convex-concave saddle-point problems* (`arXiv:2209.01272v2`, compiled source `minimax_v_arXiv.tex`).

## Formalization Notes

This document records three minor statement discrepancies identified while formalizing Moslem Zamani, Hadi Abbaszadehpeivasti, and Etienne de Klerk, *Convergence rate analysis of the gradient descent-ascent method for convex-concave saddle-point problems* (`arXiv:2209.01272v2`, `minimax_v_arXiv.tex`), together with formal counterexamples and adjusted formulations proved under standard Lean axioms.

### 1. Missing parameter-order hypothesis $\mu < L$ in Theorem 1.1

- **Location**: `minimax_v_arXiv.tex:147-163` (`arXiv:2209.01272`, Section 1, Theorem 1.1 and equation `(1.4)`, citing Taylor, Hendrickx, and Glineur, *Math. Program.* 161 (2017), Theorem 4).
- **Preprint statement**: Given any $L \in (0, \infty)$, $\mu \in [0, \infty)$, and a finite index set $\mathcal{I}$, a family $\{(x^i; g^i; f^i)\}_{i \in \mathcal{I}} \subseteq \mathbb{R}^n \times \mathbb{R}^n \times \mathbb{R}$ is $\mathcal{F}_{\mu, L}$-interpolable if and only if pairwise interpolation inequality `(1.3)` holds (and similarly `(1.4)` for $L$-smooth $\mu$-strongly concave interpolation).
- **Note**: In Taylor, Hendrickx, and Glineur (2017, Theorem 4), the parameters satisfy $0 \le \mu < L$. Allowing arbitrary $L \in (0, \infty)$ and $\mu \in [0, \infty)$ permits $\mu = L$ (where $1 - \mu / L = 0$ causes division by zero in `(1.3)` and `(1.4)`) as well as $\mu > L$ (where $1 - \mu / L < 0$ is nonzero, so `(1.3)` and `(1.4)` hold trivially on any one-point family $\{(0; 0; 0)\}$, whereas $\mathcal{F}_{\mu, L}(\mathbb{R}^n)$ is empty for $n \ge 1$).
- **Counterexample and formalization**: Proved literally false for $L < \mu$ on any nontrivial Hilbert space in `Papers.arxiv_2209_01272.not_taylor_hendrickx_glineur_convex_literal`, and instantiated at concrete parameters $\mu = 2, L = 1$ (with $1 - \mu / L = -1 \neq 0$) on $\mathbb{R}$ in `Papers.arxiv_2209_01272.not_taylor_hendrickx_glineur_convex_concrete` and `Papers.arxiv_2209_01272.not_taylor_hendrickx_glineur_concave_concrete`.
- **Formalization**: Proved under the intended parameter regime `0 ≤ μ` and `μ < L` in `Papers.arxiv_2209_01272.taylor_hendrickx_glineur_convex` and `Papers.arxiv_2209_01272.taylor_hendrickx_glineur_concave`.

### 2. Missing parameter feasibility hypothesis $\mu_y \le L$ in Proposition 2.5

- **Location**: `minimax_v_arXiv.tex:396-403` (`arXiv:2209.01272`, Section 2, unlabeled Proposition following Proposition 2.4).
- **Preprint statement**: Given any $L, L_{xy}, \mu_y, t, r > 0$, there exists $F \in \mathcal{F}(L, L, L_{xy}, 0, \mu_y)$ with unique saddle point $(x^\star, y^\star)$ and initial point $(x^1, y^1)$ at distance $r$ from $(x^\star, y^\star)$ such that one GDA step satisfies $\|x^2 - x^\star\|^2 + \|y^2 - y^\star\|^2 \ge \alpha(\|x^1 - x^\star\|^2 + \|y^1 - y^\star\|^2)$ for some $\alpha \ge 1$.
- **Note**: For any nontrivial Hilbert space $F'$ (including $\mathbb{R}^2$), a function $y \mapsto -F(x, y)$ that is both $L$-smooth and $\mu_y$-strongly convex necessarily satisfies $\mu_y \le L$. Consequently, $\mathcal{F}(L, L, L_{xy}, 0, \mu_y)$ is empty whenever $L < \mu_y$, and the proof's quadratic matrix $\mathrm{diag}(L, \mu_y)$ is $L$-smooth in $y$ only when $\mu_y \le L$.
- **Counterexample and formalization**: Proved literally false for $L < \mu_y$ in `Papers.arxiv_2209_01272.not_isSmoothConvexConcave_of_ly_lt_muy`, `Papers.arxiv_2209_01272.not_prop_no_strong_convexity_counterexample_of_lt`, `Papers.arxiv_2209_01272.not_prop_no_strong_convexity_literal`, and the concrete positive-parameter instance `Papers.arxiv_2209_01272.not_prop_no_strong_convexity_concrete` ($L = 1, L_{xy} = 1, \mu_y = 2, t = 1, r = 1$ on $\mathbb{R}^2 \times \mathbb{R}^2$).
- **Formalization**: Proved with the additional parameter assumption `hμyL : μy ≤ L` in `Papers.arxiv_2209_01272.prop_no_strong_convexity_counterexample`.

### 3. Smoothness upper bound $\mu_F \le \min\{L_x, L_y\}$ in Section 3 remark

- **Location**: `minimax_v_arXiv.tex:499-503` (`arXiv:2209.01272`, Section 3, remark immediately following Definition 3.1).
- **Preprint statement**: Setting $y = y^\star$ in equation `(3.1)` gives $\langle \nabla_x F(x, y^\star), x - x^\star \rangle \ge \mu_F \|x - x^\star\|^2$, from which the remark concludes $\mu_F \le L_x$ and, by symmetry, $\mu_F \le \min\{L_x, L_y\}$.
- **Note**: Deducing $\mu_F \le L_x$ requires at least one point $(x, y)$ with $x \neq x^\star$ where $(x^\star, y^\star) = \Pi_{S^\star}((x, y))$, and likewise $\mu_F \le L_y$ requires a point with $y \neq y^\star$. When $S^\star$ is unbounded along one coordinate (so every point satisfies $y = y^\star$ or every point satisfies $x = x^\star$), only $\mu_F \le \max\{L_x, L_y\}$ holds in general when $S^\star$ is proper.
- **Counterexample and formalization**: `Papers.arxiv_2209_01272.qgg_min_bound_counterexample` constructs $F(x, y) = x^2$ on $\mathbb{R} \times \mathbb{R}$, showing that $F \in \mathcal{F}(2, 0, 0, 0, 0)$ with nonempty proper saddle-point set $S^\star = \{0\} \times \mathbb{R}$ satisfies quadratic gradient growth with parameter $\mu_F = 2 > 0 = \min\{2, 0\}$.
- **Formalization**: `Papers.arxiv_2209_01272.muF_le_lx_of_qgg` proves $\mu_F \le L_x$ whenever $x \neq (\Pi_{S^\star}(x, y))_1$, `Papers.arxiv_2209_01272.muF_le_ly_of_qgg` proves $\mu_F \le L_y$ whenever $y \neq (\Pi_{S^\star}(x, y))_2$, and `Papers.arxiv_2209_01272.muF_le_max_of_qgg` proves $\mu_F \le \max\{L_x, L_y\}$ whenever $S^\star$ is a proper nonempty subset of the product space (which is the bound used in Theorem 3.3).

## Source & Attribution

- **Title**: *Convergence rate analysis of the gradient descent-ascent method for convex-concave saddle-point problems*
- **Author(s)**: Moslem Zamani, Hadi Abbaszadehpeivasti, Etienne de Klerk
- **Copyright**: Copyright © 2022 Moslem Zamani, Hadi Abbaszadehpeivasti, Etienne de Klerk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.01272 (`arXiv:2209.01272v2`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all definitions, constructions, lemmas, propositions, theorems, and examples from `arXiv:2209.01272` on general real Hilbert spaces `E` and `F` (generalizing $\mathbb{R}^n$ and $\mathbb{R}^m$) under standard Lean axioms. Three minor statement discrepancies in the compiled preprint—the omitted parameter-order condition $\mu < L$ in Theorem 1.1 (`(1.3)`, `(1.4)`), the omitted parameter feasibility condition $\mu_y \le L$ in Proposition 2.5, and the remark $\mu_F \le \min\{L_x, L_y\}$ on page 11—are refuted with explicit counterexamples and proved in amended form; see [Formalization Notes](#formalization-notes).

The paper's unproved open conjecture (**Conjecture 1**, Section 2) is formalized as a universe-polymorphic predicate [`Papers.arxiv_2209_01272.conjecture1`](Papers/arxiv_2209_01272/Defs.lean). Numerical observations in the surrounding discussion (multi-step strict inequality for $k \ge 3$ and SDP tightness tests on problem `(2.6)`) and the concluding remarks on constrained saddle-point problems carry no formal theorem claims in the source.

## Modules

- [`Papers/arxiv_2209_01272.lean`](Papers/arxiv_2209_01272/) — Root module exporting all components of the formalization.
- [`Papers/arxiv_2209_01272/Defs.lean`](Papers/arxiv_2209_01272/Defs.lean) — Function class $\mathcal{F}(L_x, L_y, L_{xy}, \mu_x, \mu_y)$ (`IsSmoothConvexConcave`), saddle-point set $S^\star$ (`saddlePointSet`), Algorithm 1 (`gdaStep`, `gdaIter`), rate formulas (`gdaRate`, `gdaRatePoly`, `gdaOptStep`, `gdaOptRate`, `gdaRateQGG`), quadratic gradient growth (`HasQuadraticGradientGrowth`, Definition 3.1), `conjecture1` (Conjecture 1), existence and uniqueness of the saddle point when $\min\{\mu_x, \mu_y\} > 0$ (`existsUnique_saddlePoint_of_pos`), closedness and convexity of $S^\star$, and the introductory variational-inequality bound `(1.2)` (`vi_gda_one_step`).
- [`Papers/arxiv_2209_01272/Interpolation.lean`](Papers/arxiv_2209_01272/Interpolation.lean) — Differentiable $\mathcal{F}_{\mu, L}$-interpolability (`IsSmoothStronglyConvexInterpolable`), equivalence with bounded-curvature subdifferential interpolability (`hasLipschitzGrad_of_hasBoundedCurvature`, `isSmoothStronglyConvexInterpolable_iff_isBoundedCurvatureInterpolable`), Theorem 1.1 (`taylor_hendrickx_glineur_convex` for `(1.3)` and `taylor_hendrickx_glineur_concave` for `(1.4)`), and refutations for $L < \mu$ (`not_taylor_hendrickx_glineur_convex_literal`, `not_taylor_hendrickx_glineur_convex_concrete`, `not_taylor_hendrickx_glineur_concave_concrete`).
- [`Papers/arxiv_2209_01272/StrongConvexRate.lean`](Papers/arxiv_2209_01272/StrongConvexRate.lean) — Section 2 analysis: Lemma 2.1 (`gdaRatePoly_strictConvexOn`, `gdaRatePoly_convexOn`, `gdaRatePoly_mem_Ico`, `gdaRate_mem_Ico`), Theorem 2.2 (`gda_one_step_rate`, `gda_iter_rate`), dominance over the variational-inequality rate (`gdaRate_dominates_vi`, `gdaRate_dominates_vi_of_le`, `gda_step_interval_subset_vi`), Proposition 2.3 (`gdaRate_gdaOptStep`, `gdaOptStep_mem_Ioo`, `gdaOptStep_isMinOn`, `gdaOptStep_unique_min`, `gdaOptStep_zero`, `gdaOptRate_zero`, `prop1_optimal_step_of_mem`), and the optimal contraction gap (`one_sub_gdaOptRate_gt`).
- [`Papers/arxiv_2209_01272/TightnessExamples.lean`](Papers/arxiv_2209_01272/TightnessExamples.lean) — Bilinear saddle-point problem `(2.6)` on $\mathbb{R}^2 \times \mathbb{R}^2$ (`bilinearSaddle`), Proposition 2.4 (`prop2_exact_one_iteration`, `prop2_exact_one_iteration_of_mem`), Proposition 2.5 counterexample and adjusted formulation (`not_prop_no_strong_convexity_literal`, `not_prop_no_strong_convexity_concrete`, `prop_no_strong_convexity_counterexample`), and a non-degenerate Section 2 joint non-vacuity witness (`strongConvex_rate_nonvacuity_witness`).
- [`Papers/arxiv_2209_01272/QuadraticGradientGrowth.lean`](Papers/arxiv_2209_01272/QuadraticGradientGrowth.lean) — Section 3 analysis: rectangle structure of $S^\star$ (`saddlePointSet_prod_mem`), projection stability (`metricProj_saddlePointSet_fst_snd`), smoothness upper bounds (`muF_le_lx_of_qgg`, `muF_le_ly_of_qgg`, `muF_le_max_of_qgg`), counterexample to the page-11 remark $\mu_F \le \min\{L_x, L_y\}$ (`qgg_min_bound_counterexample`), Proposition 3.2 (`hasQuadraticGradientGrowth_of_strongConvex`), coupled and uncoupled examples `(3.2)` (`qggExample*`, `qggUncoupledExample*`), Theorem 3.3 (`gdaRateQGG_mem_Ico`, `gda_one_step_rate_qgg`, `gda_iter_rate_qgg`), Theorem 3.4 (`hasQuadraticGradientGrowth_of_linear_convergence`, `exists_qgg_of_linear_convergence`, `exists_qgg_of_iter_linear_convergence`), and a Section 3 non-vacuity witness (`qgg_section3_nonvacuity_witness`).

## Source-to-Lean Index

| Source item | Compiled location | Lean declaration(s) |
|:--- |:--- |:--- |
| Problem `(1.1)`, $S^\star$, $\mathcal{F}(L_x, L_y, L_{xy}, \mu_x, \mu_y)$ | `minimax_v_arXiv.tex:60-81` | `saddlePointSet`, `IsSmoothConvexConcave`, `existsUnique_saddlePoint_of_pos` |
| Algorithm 1 | `minimax_v_arXiv.tex:87-100` | `gdaStep`, `gdaIter` |
| VI bound `(1.2)` | `minimax_v_arXiv.tex:102-114` | `saddleOperator_lipschitz`, `saddleOperator_stronglyMonotone`, `vi_gda_one_step` |
| Theorem 1.1 (equations `(1.3)`, `(1.4)`; repaired; see [Formalization Notes](#formalization-notes)) | `minimax_v_arXiv.tex:147-163` | `taylor_hendrickx_glineur_convex`, `taylor_hendrickx_glineur_concave`, `not_taylor_hendrickx_glineur_convex_concrete` |
| Lemma 2.1 | `minimax_v_arXiv.tex:218-235` | `gdaRatePoly_strictConvexOn`, `gdaRatePoly_convexOn`, `gdaRatePoly_mem_Ico` |
| Theorem 2.2 (equation `(2.4)`) | `minimax_v_arXiv.tex:239-249` | `gda_one_step_rate`, `gda_iter_rate` |
| VI bound dominance | `minimax_v_arXiv.tex:116, 315-323` | `gdaRate_dominates_vi`, `gdaRate_dominates_vi_of_le`, `gda_step_interval_subset_vi` |
| Proposition 2.3 (equations `(2.7)`, `(2.8)`) | `minimax_v_arXiv.tex:327-351` | `gdaOptStep_mem_Ioo`, `gdaRate_gdaOptStep`, `gdaOptStep_isMinOn`, `gdaOptStep_unique_min`, `one_sub_gdaOptRate_gt`, `prop1_optimal_step_of_mem` |
| Bilinear problem `(2.6)`, Proposition 2.4 | `minimax_v_arXiv.tex:301-312, 355-372` | `bilinearSaddle`, `prop2_exact_one_iteration`, `prop2_exact_one_iteration_of_mem` |
| Proposition 2.5 (repaired; see [Formalization Notes](#formalization-notes)) | `minimax_v_arXiv.tex:396-403` | `not_prop_no_strong_convexity_literal`, `not_prop_no_strong_convexity_concrete`, `prop_no_strong_convexity_counterexample` |
| Conjecture 1 | `minimax_v_arXiv.tex:438-483` | `conjecture1` |
| Definition 3.1 (equation `(3.1)`) | `minimax_v_arXiv.tex:491-497` | `HasQuadraticGradientGrowth` |
| Smoothness bound remark (repaired; see [Formalization Notes](#formalization-notes)) | `minimax_v_arXiv.tex:499-503` | `qgg_min_bound_counterexample`, `muF_le_lx_of_qgg`, `muF_le_ly_of_qgg`, `muF_le_max_of_qgg` |
| Proposition 3.2 | `minimax_v_arXiv.tex:505-531` | `hasQuadraticGradientGrowth_of_strongConvex` |
| Coupled & uncoupled examples `(3.2)` | `minimax_v_arXiv.tex:533-546` | `qggExample*`, `qggUncoupledExample*` |
| Theorem 3.3 (equation `(3.4)`) | `minimax_v_arXiv.tex:569-614` | `gdaRateQGG_mem_Ico`, `gda_one_step_rate_qgg`, `gda_iter_rate_qgg` |
| Theorem 3.4 (converse) | `minimax_v_arXiv.tex:618-636` | `hasQuadraticGradientGrowth_of_linear_convergence`, `exists_qgg_of_linear_convergence`, `exists_qgg_of_iter_linear_convergence` |

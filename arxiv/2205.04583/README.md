# Dynamics of SGD with Stochastic Polyak Stepsizes: Truly Adaptive Variants and Convergence to Exact Solution

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the theoretical results in Antonio Orvieto, Simon Lacoste-Julien, and Nicolas Loizou, *"Dynamics of SGD with Stochastic Polyak Stepsizes: Truly Adaptive Variants and Convergence to Exact Solution"* (`arXiv:2205.04583v5`, May 2022), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

During the formalization of Antonio Orvieto, Simon Lacoste-Julien, and Nicolas Loizou, *"Dynamics of SGD with Stochastic Polyak Stepsizes: Truly Adaptive Variants and Convergence to Exact Solution"* (`arXiv:2205.04583v5`, `neurips_2022.tex`), six mathematical discrepancies in displayed statements and parameter conditions were identified. Each item below cites the exact compiled source location, states the discrepancy, references the compiling Lean counterexample or formal disproof on genuine mathematical carriers, and points to the amended theorem.

### 1. Reversed Monotonicity Inequality in Smooth `DecSPS` Stepsize Lemma

- **Source location**: Section 5.1,  (`neurips_2022.tex`, line 433, `arXiv:2205.04583v5`).
- **Note**: The lemma statement writes $\gamma_{k-1} \le \gamma_k$ (non-decreasing stepsizes) when $(c_k)_{k=0}^\infty$ is positive and non-decreasing. By definition, $\gamma_k \le \frac{c_{k-1}}{c_k}\gamma_{k-1} \le \gamma_{k-1}$, so the sequence $(\gamma_k)$ is non-increasing ($\gamma_k \le \gamma_{k-1}$), as noted in the remark immediately following the lemma (line 436) and proved in Appendix D.1 (line 1122).
- **Lean counterexample**: [`exists_counterexample_lemma_easy_bounds_direction`](Papers/arxiv_2205_04583/DecSPS.lean#L1358) in [DecSPS.lean](Papers/arxiv_2205_04583/DecSPS.lean) constructs $n = B = 1$ on $\mathbb{R}$ with $f_0(x) = x^2/2$, $\ell^* = 0$, $c_k = \sqrt{k+1}$, $\gamma_b = 1$, and $x^0 = 0$, where all hypotheses of the lemma hold yet $\gamma_1 = 1/\sqrt{2} < 1 = \gamma_0$.
- **Amended formalization**: [`decSPSStepsize_antitone`](Papers/arxiv_2205_04583/DecSPS.lean) ($\gamma_{k+1} \le \gamma_k$) and [`decSPSStepsize_bounds`](Papers/arxiv_2205_04583/DecSPS.lean) in [DecSPS.lean](Papers/arxiv_2205_04583/DecSPS.lean).

### 2. Reversed Parameter Ordering $\gamma_\ell \ge \gamma_b$ in Non-Smooth `DecSPS-NS`

- **Source location**: Section 5.3,  (`neurips_2022.tex`, line 517, `arXiv:2205.04583v5`).
- **Note**: The parameter description states $\gamma_\ell \ge \gamma_b$ while claiming that $\gamma_k \in [c_0 \gamma_\ell / c_k, c_0 \gamma_b / c_k]$. When $\gamma_\ell > \gamma_b$, that interval is empty and the outer $\min\{\cdot, c_{k-1}\gamma_{k-1}\}$ forces $\gamma_k \le c_0 \gamma_b / c_k < c_0 \gamma_\ell / c_k$. Consistency requires $0 < \gamma_\ell \le \gamma_b$.
- **Lean counterexample**: [`exists_counterexample_decSPSNS_gamma_l_ge_gamma_b`](Papers/arxiv_2205_04583/NonSmoothAndComparison.lean#L1319) in [NonSmoothAndComparison.lean](Papers/arxiv_2205_04583/NonSmoothAndComparison.lean) sets $\gamma_\ell = 2 > 1 = \gamma_b$ and $c_k = 1$ on $f_0(x) = x^2/2$, yielding $\gamma_0 = 1 < 2 = c_0 \gamma_\ell / c_0$.
- **Amended formalization**: [`decSPSNSStepsize_bounds`](Papers/arxiv_2205_04583/NonSmoothAndComparison.lean) under $0 < \gamma_\ell$ and $\gamma_\ell \le \gamma_b$ in [NonSmoothAndComparison.lean](Papers/arxiv_2205_04583/NonSmoothAndComparison.lean).

### 3. Reversed Monotonicity Inequality in Non-Smooth `DecSPS-NS` Stepsize Lemma

- **Source location**: Appendix E.1,  (`neurips_2022.tex`, line 1348, `arXiv:2205.04583v5`).
- **Note**: As in , the displayed statement writes $\gamma_{k-1} \le \gamma_k$ instead of $\gamma_k \le \gamma_{k-1}$, whereas the proof on line 1351 explicitly notes that $\gamma_k \le c_{k-1}\gamma_{k-1}/c_k$ is non-increasing (and line 1363 also prints the upper bound in the induction hypothesis as $c_0\gamma_\ell/c_k$ instead of $c_0\gamma_b/c_k$).
- **Lean counterexample**: [`exists_counterexample_lemma_easy_bounds_NS_direction`](Papers/arxiv_2205_04583/NonSmoothAndComparison.lean#L1331) in [NonSmoothAndComparison.lean](Papers/arxiv_2205_04583/NonSmoothAndComparison.lean) sets $\gamma_\ell = 1/2$, $\gamma_b = 1$, $c_k = \sqrt{k+1}$, and $x^0 = 0$, giving $\gamma_1 = (1/2)/\sqrt{2} < 1/2 = \gamma_0$.
- **Amended formalization**: [`decSPSNSStepsize_antitone`](Papers/arxiv_2205_04583/NonSmoothAndComparison.lean) ($\gamma_{k+1} \le \gamma_k$) and [`decSPSNSStepsize_bounds`](Papers/arxiv_2205_04583/NonSmoothAndComparison.lean) in [NonSmoothAndComparison.lean](Papers/arxiv_2205_04583/NonSmoothAndComparison.lean).

### 4. Unconditional $\tilde{x} \ne x^*$ Assertion in 1D Quadratic Bias Proposition

- **Source location**: Appendix C.1,  (`neurips_2022.tex`, line 1020, `arXiv:2205.04583v5`).
- **Note**: For $f(x) = \frac{1}{n}\sum_{i=1}^n \frac{a_i}{2}(x - x_i^*)^2$, the proposition asserts unconditionally that $\tilde{x} = \frac{1}{n}\sum_{i=1}^n x_i^* \ne \frac{\sum_{i=1}^n a_i x_i^*}{\sum_{i=1}^n a_i} = x^*$. While the $\mathcal{O}(1/k)$ mean-squared convergence to $\tilde{x}$ holds unconditionally, $\tilde{x} \ne x^*$ holds if and only if $\sum_{i,j=1}^n (a_i - a_j)(x_i^* - x_j^*) \ne 0$; in particular, $\tilde{x} = x^*$ whenever all $a_i$ are equal—even in non-interpolated problems with distinct $x_i^*$.
- **Lean counterexample**: [`exists_counterexample_prop_bias_unconditional`](Papers/arxiv_2205_04583/ApplicationsAndErrata.lean#L650) in [ApplicationsAndErrata.lean](Papers/arxiv_2205_04583/ApplicationsAndErrata.lean) exhibits $n = 2$ with positive curvatures $a = (1, 1)$ and distinct component minimizers $x^* = (1, -1)$, where $\tilde{x} = 0 = x^*$.
- **Amended formalization**: [`xTilde_sub_xStar_eq`](Papers/arxiv_2205_04583/ApplicationsAndErrata.lean), [`xTilde_ne_xStar_iff`](Papers/arxiv_2205_04583/ApplicationsAndErrata.lean), and [`quadBiasIter_true_mse_eq`](Papers/arxiv_2205_04583/BiasDynamics.lean).

### 5. Exponent Inside $\min$ and Decay Range $\beta$ in Asi–Duchi Quadratic-Growth Comparison ( and )

- **Source location**: Appendix A.1,  and  (`neurips_2022.tex`, lines 804–813, `arXiv:2205.04583v5`; summarizing Proposition 3 of Asi and Duchi, 2019).
- **Discrepancies**:
  1. Equation  (line 809) prints a squared numerator $(f_{\mathcal{S}}(x) - f_{\mathcal{S}}^*)^2$ inside $\min\bigl\{\alpha, \frac{(f_{\mathcal{S}}(x) - f_{\mathcal{S}}^*)^2}{\|\nabla f_{\mathcal{S}}(x)\|^2}\bigr\}$ rather than the linear numerator $f_{\mathcal{S}}(x) - f_{\mathcal{S}}^*$. With the squared numerator, the left-hand side scales as $\|x - x^*\|^4$ near $x^*$ on smooth quadratics, making the inequality unsatisfiable for any $\lambda_0, \lambda_1 > 0$.
  2. Proposition  (line 812) states convergence for $\alpha_k = \alpha_0 k^{-\beta}$ with $\beta \in (-\infty, \infty)$ instead of $\beta \in (-\infty, 1]$. For $\beta > 1$, $\sum_{k=1}^\infty \alpha_k < \infty$ and the iterates can fail to converge to $x^*$.
  *(Minor typographical note in the same subsection:  on line 797 writes $\gamma_0 \alpha$ for the constant $\lambda_0 \alpha$ introduced on line 794.)*
- **Lean counterexamples**: [`asiDuchi_printed_quartic_counterexample`](Papers/arxiv_2205_04583/NonSmoothAndComparison.lean#L1356) refutes  with the printed quartic numerator on $f_0(x) = x^2/2$, and [`asiDuchi_beta_gt_one_counterexample`](Papers/arxiv_2205_04583/NonSmoothAndComparison.lean#L1437) shows on $f_0(x) = x^2/2$ with $\alpha_0 = 1/2$, $\beta = 2$, and $x^0 = 1$ that all amended hypotheses hold with $\lambda_0 = 1/2, \lambda_1 = 1/4$ yet $\mathbb{E}[\|x^K\|^2] \ge 1/16$ for all $K$.
- **Amended formalization**: [`asiDuchi_quad_growth_geometric_of_nonpos`](Papers/arxiv_2205_04583/NonSmoothAndComparison.lean) ($\beta \le 0$) and [`asiDuchi_quad_growth_tendsto_zero`](Papers/arxiv_2205_04583/NonSmoothAndComparison.lean) ($\beta \le 1$) in [NonSmoothAndComparison.lean](Papers/arxiv_2205_04583/NonSmoothAndComparison.lean).

### 6. Global Differentiability vs. Shared-Minimizer Sharp Growth in Asi–Duchi Comparison ( and )

- **Source location**: Appendix A.1,  and  (`neurips_2022.tex`, lines 792–801, `arXiv:2205.04583v5`; summarizing Proposition 2 of Asi and Duchi, 2019, where Footnote 4 on line 790 notes that Asi and Duchi also cover subdifferentiable losses).
- **Note**: The proposition text assumes each $f_i$ is convex and differentiable on $\mathbb{R}^d$, while simultaneously assuming shared minimizers $\inf_x f_{\mathcal{S}}(x) = f_{\mathcal{S}}(x^*) = 0$ for all $|\mathcal{S}| = B$ and the sharp-growth inequality  with $\lambda_0, \lambda_1 > 0$. On every nontrivial inner product space, Fr\'echet differentiability at $x^*$ together with minimality forces $\nabla f_{\mathcal{S}}(x^*) = 0$, hence $\nabla f(x^*) = 0$ and $f(x^* + h) = o(\|h\|)$ as $h \to 0$. Choosing $\alpha = \lambda_1 \|h\| / \lambda_0 > 0$ in  and bounding $\min\{\alpha f_{\mathcal{S}}(x^*+h), \dots\} \le \alpha f_{\mathcal{S}}(x^*+h)$ yields $\lambda_0 \|h\| \le f(x^* + h)$, contradicting $f(x^* + h) \le (\lambda_0/2)\|h\|$ for small $h \ne 0$. Relaxing differentiability to convex subdifferentiability ($g_i(x) \in \partial f_i(x)$) restores consistency.
- **Lean disproof & witness**: [`asiDuchi_sharp_growth_differentiable_inconsistent`](Papers/arxiv_2205_04583/ApplicationsAndErrata.lean#L669) in [ApplicationsAndErrata.lean](Papers/arxiv_2205_04583/ApplicationsAndErrata.lean) proves `False` from global Fr\'echet differentiability, shared minimizers, and sharp growth on any nontrivial inner product space, while [`exists_fin2_asiDuchi_sharp_witness`](Papers/arxiv_2205_04583/ApplicationsAndErrata.lean#L746) constructs an explicit 2D non-smooth witness on $\mathbb{R}^2$ ($f_i(x) = |x_i|$) satisfying subdifferential sharp growth with $\lambda_0 = 1/4, \lambda_1 = 1/8$.
- **Amended formalization**: [`asiDuchi_sharp_growth_product_bound`](Papers/arxiv_2205_04583/NonSmoothAndComparison.lean), [`asiDuchi_sharp_growth_geometric_of_nonpos`](Papers/arxiv_2205_04583/NonSmoothAndComparison.lean) ($\beta \le 0$), and [`asiDuchi_sharp_growth_tendsto_zero`](Papers/arxiv_2205_04583/NonSmoothAndComparison.lean) ($\beta < 1$) formulated with subgradients `TauCeti.subdifferential` in [NonSmoothAndComparison.lean](Papers/arxiv_2205_04583/NonSmoothAndComparison.lean).

## Source & Attribution

- **Title**: *Dynamics of SGD with Stochastic Polyak Stepsizes: Truly Adaptive Variants and Convergence to Exact Solution*
- **Author(s)**: Antonio Orvieto, Simon Lacoste-Julien, Nicolas Loizou
- **Copyright**: Copyright © 2022 Antonio Orvieto, Simon Lacoste-Julien, Nicolas Loizou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.04583 (`arXiv:2205.04583v5`, submitted 2022-05-09); arXiv math.OC / NeurIPS 2022
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Summary

- **Axioms used**: Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`); no custom axioms, `sorry`s, or external theorem callbacks.
- **Theoretical coverage**: Every formalizable mathematical definition, lemma, proposition, theorem, and corollary in Sections 1–5, the $\ell_2$-regularized binary logistic regression objective in Section 6, and Appendices A–E of `arXiv:2205.04583v5` is formalized on real inner product spaces (`EuclideanSpace ℝ (Fin d)` / `[NormedAddCommGroup H] [InnerProductSpace ℝ H]`) and canonical infinite product probability spaces (`iidBatchMeasure`).
- **Non-formalized numerical experiments**: Empirical optimization plots and hyperparameter sensitivity figures on synthetic Gaussian data, LIBSVM A1A, and UCI Breast Cancer datasets (Section 6 and Appendix F) are numerical simulations outside the scope of a formal proof. Section 6's theoretical setting—nonnegativity, $L_i$-smoothness ($L_i = \|a_i\|^2 / 4 + \lambda$), $\lambda$-strong convexity, unique minimizer existence, and exact `DecSPS` convergence for $\ell_2$-regularized logistic regression—is formalized in [ApplicationsAndErrata.lean](Papers/arxiv_2205_04583/ApplicationsAndErrata.lean), together with an explicit non-interpolated 2D instance (`exists_noninterpolated_fin2_regLogistic_witness`).
- **Source statement repairs**: Six mathematical statement discrepancies in `arXiv:2205.04583v1` were identified during formalization, verified with explicit Lean counterexamples and formal disproofs, and repaired in the formalized statements; see `## Formalization Notes`.

## Module Overview

| Module | Paper Sections & Labels | Key Formalized Results |
|:--- |:--- |:--- |
| [Defs.lean](Papers/arxiv_2205_04583/Defs.lean) | Sec. 1–3, 5.2, App. B | Finite-sum & mini-batch objectives (`batchObj`, `fullObj`), discrepancy measures (`sigmaSq`, `sigmaHatSq`, `sigmaHatMaxSq`), batch-size antitonicity (`sigmaSq_antitone`), gradient self-bounding (`sub_iInf_div_norm_sq_bounds`), infinite product measure (`iidBatchMeasure`), and one-step tower expectation (`integral_iidBatchMeasure_step`). |
| [LowerBoundSPS.lean](Papers/arxiv_2205_04583/LowerBoundSPS.lean) | Sec. 2.1, 3, App. C (, , `\tag{SPS$_{\max}^\ell$}`, , , ) | Exact `SPS_max` and lower-bounded `SPS_max^l` stepsizes, one-step Fejér inequalities, $\mathcal{O}(1/K)$ convex Cesàro convergence (`spsMaxLB_convex_rate`, `spsMax_convex_rate`), linear contraction to a ball under strong convexity (`spsMaxLB_stronglyConvex_rate`, `spsMax_stronglyConvex_rate`), nonnegative `lStar = 0` specializations, and non-interpolated 2D witness. |
| [BiasDynamics.lean](Papers/arxiv_2205_04583/BiasDynamics.lean) | Sec. 4, App. C | Discrete variation of constants (`variation_of_constants_matrix`, `variation_of_constants_scalar`), 1D asymmetric quadratic curvature-cancellation counterexample (`0 ≠ 1/3`) and unbiased SGD fixed-point comparison, exact $\mathcal{O}(1/k)$ convergence of batch-size 1 decreasing-parameter SPS to `xTilde` (`quadBiasIter_mse_eq`, `quadBiasIter_true_mse_eq`), and $\mathcal{O}(1/n)$ variance collapse and convergence in probability of `weightedMinEstimator` under independent Gamma curvatures. |
| [DecSPS.lean](Papers/arxiv_2205_04583/DecSPS.lean) | Sec. 5.1–5.2, App. D | `DecSPS` stepsize sandwich bounds (`decSPSStepsize_bounds`) and antitonicity (`decSPSStepsize_antitone`), bounded-domain convex rates (`decSPS_bounded_domain_convex_rate`, `decSPS_sqrt_convex_rate`), recurrence contraction (`rec_contraction_bound`), almost-sure global iterate radius bound `D_max^2` (`decSPS_stronglyConvex_iterate_bound`), unconstrained $\mathcal{O}(1/\sqrt{K})$ convergence (`decSPS_unbounded_stronglyConvex_rate`), and monotonicity counterexample. |
| [NonSmoothAndComparison.lean](Papers/arxiv_2205_04583/NonSmoothAndComparison.lean) | Sec. 5.3, App. E, App. A.1 (, `\tag{DecSPS-NS}`, , , , , , ) | `DecSPS-NS` stepsize bounds, antitonicity, and $\mathcal{O}(1/\sqrt{K})$ subgradient rates (`decSPSNS_bounded_domain_convex_rate`, `decSPSNS_sqrt_convex_rate`), Asi–Duchi subdifferential sharp-growth and smooth quadratic-growth convergence rates (`asiDuchi_sharp_growth_tendsto_zero`, `asiDuchi_quad_growth_tendsto_zero`), and four formalization notes counterexamples. |
| [ApplicationsAndErrata.lean](Papers/arxiv_2205_04583/ApplicationsAndErrata.lean) | Sec. 6, Sec. 5.2, App. C.1, App. A.1 | $\ell_2$-regularized binary logistic regression nonnegativity, Fréchet derivative, $L_i$-smoothness (`‖a_i‖^2 / 4 + λ`), $\lambda$-strong convexity, unique minimizer, exact `DecSPS` convergence limit (`regLogistic_decSPS_tendsto`), non-interpolated 2D logistic witness (`exists_noninterpolated_fin2_regLogistic_witness`), sharp bias separation equivalence (`xTilde_ne_xStar_iff`), and differentiable sharp-growth inconsistency disproof (`asiDuchi_sharp_growth_differentiable_inconsistent`) with 2D non-smooth witness (`exists_fin2_asiDuchi_sharp_witness`). |
| [../arxiv-2205.04583.lean](Papers/arxiv_2205_04583/) | Umbrella module | Re-exports all six submodules under `Papers.arxiv_2205_04583`. |

## Building

From the repository root, build the entire paper formalization and verify axioms with:

```bash
lake build
lake exe axioms --module 'Papers.arxiv_2205_04583'
```

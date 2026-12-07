# Conditions for Linear Convergence of the Gradient Method for Non-Convex Optimization (`arXiv:2204.00647v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Conditions for linear convergence of the gradient method for non-convex optimization* (`arXiv:2204.00647v1`), formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Conditions for linear convergence of the gradient method for non-convex optimization*
- **Author(s)**: Hadi Abbaszadehpeivasti, Etienne de Klerk, Moslem Zamani
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2204.00647 (`arXiv:2204.00647v1`); arXiv math.OC (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Summary

This formalization covers all definitions, algorithms, propositions, theorems, and corollaries in the compiled manuscript `Linear_convergence_of_first_order_methods_for_non-convex_optimization_v5.tex` (draft notes following the end of the manuscript and numerical SDP solver plots in Figure 1 are outside the formalization scope). All results are proved unconditionally under standard Lean axioms.

### Module Structure

- [`Papers/arxiv_2204_00647.lean`](Papers/arxiv_2204_00647/): Top-level export module re-exporting all paper modules.
- [`Papers/arxiv_2204_00647/Defs.lean`](Papers/arxiv_2204_00647/Defs.lean): Minimizer sets, fast gradient iterate sequences, piecewise worst-case convergence rate functions, optimal step-length expressions, and bridges to canonical `Optimization.sublevelSet`, `NormedSpace.metricProjSet`, and `Optimization.gdIter`.
- [`Papers/arxiv_2204_00647/PLConvergence.lean`](Papers/arxiv_2204_00647/PLConvergence.lean): Classical Polyak convergence bound (Theorem 1), specialization of the smooth hypoconvex interpolation theorem (Theorem 2), and sharpened three-regime performance-estimation contraction bounds (Theorem 3, eq. (13)).
- [`Papers/arxiv_2204_00647/PLOptimalStep.lean`](Papers/arxiv_2204_00647/PLOptimalStep.lean): Continuity of the piecewise rate across regime boundaries, global optimality of `plOptimalStep` (Proposition 1), and the convex step-length specialization (Corollary 1).
- [`Papers/arxiv_2204_00647/LojasiewiczAndNecessity.lean`](Papers/arxiv_2204_00647/LojasiewiczAndNecessity.lean): Łojasiewicz gradient inequality (eq. (14)), rescaled contraction bound, proof that $\theta \ge 1/2$ for smooth curvature-bounded objectives on non-minimal sublevel sets (Theorem 4), and necessity and sufficiency of the Polyak–Łojasiewicz inequality for linear convergence of Algorithm 1 (Theorem 5).
- [`Papers/arxiv_2204_00647/FunctionClasses.lean`](Papers/arxiv_2204_00647/FunctionClasses.lean): Implications among quadratic gradient growth (Definition 2 / eq. (17), Proposition 2), quadratic functional growth (Definition 3 / eq. (22), Theorem 6, Theorem 7), and $(\gamma, \mu_s)$-quasar-convexity (Definition 4 / eq. (27), Theorem 8, Theorem 9), together with a joint non-vacuity witness (`quadratic_function_classes_witness`).

### Statement Correspondence

| Paper Item (`arXiv:2204.00647v1`) | Lean Declaration(s) |
| :--- | :--- |
| Algorithm 1 (Gradient method with fixed step lengths) | `Optimization.gdIter`, `Papers.arxiv_2204_00647.gdIter_one` |
| Definition 1 (PŁ inequality, eq. (4)) | `Optimization.SatisfiesPolyakLojasiewiczOn` |
| Theorem 1 (eqs. (5)–(6)) | `Papers.arxiv_2204_00647.polyak_pl_convergence`, `polyak_pl_convergence_unit_step` |
| Theorem 2 (eqs. (8)–(9)) | `Papers.arxiv_2204_00647.curvature_interpolation_rn` |
| Theorem 3 & eq. (13) | `Papers.arxiv_2204_00647.pl_pep_bound_left`, `pl_pep_bound_mid`, `pl_pep_bound_right`, `pl_pep_bound`, `pl_pep_bound_ratio`, `pl_pep_bound_special` |
| Proposition 1 (Optimal step length $t^\star$ for $\mu \le 0$) | `Papers.arxiv_2204_00647.pl_optimal_step_mem_Icc`, `pl_optimal_step_minimizes`, `plOptimalStepCubic_unique_root`, `plOptimalStep_eq_of_mem_Icc_of_root` |
| Corollary 1 (Convex specialization $\mu = 0$) | `Papers.arxiv_2204_00647.pl_optimal_step_convex` |
| Algorithm 2 (Fast gradient method) & first-step identity | `Papers.arxiv_2204_00647.fastGradientPair`, `fastGradientX`, `fastGradientY`, `fastGradientX_one` |
| Theorem 4 (Łojasiewicz exponent $\theta \ge 1/2$, eq. (14)) | `Papers.arxiv_2204_00647.lojasiewicz_rescaled_step_bound`, `lojasiewicz_rescaled_step_bound_witness`, `lojasiewicz_exponent_ge_half` |
| Theorem 5 (Necessity & sufficiency of PŁ for linear convergence) | `Papers.arxiv_2204_00647.IsLinearlyConvergentOnSublevel`, `pl_iff_algorithm1_linearly_convergent` |
| Definition 2 (Quadratic gradient growth, eq. (17)) | `Optimization.HasQuadraticGradientGrowthOn` |
| Proposition 2 & eq. (20) | `Papers.arxiv_2204_00647.quadraticGradientGrowth_implies_pl`, `quadraticGradientGrowth_pl_rate` |
| Definition 3 (Quadratic functional growth, eq. (22)) | `Optimization.HasQuadraticFunctionalGrowthOn` |
| Theorem 6 & eq. (23) | `Papers.arxiv_2204_00647.pl_implies_quadraticFunctionalGrowth`, `quadraticFunctionalGrowth_implies_quadraticGradientGrowth_weaklyConvex`, `quadraticFunctionalGrowth_implies_quadraticGradientGrowth_star`, `quadraticFunctionalGrowth_gd_rate_crQg`, `quadraticFunctionalGrowth_gd_rate_crQg_display` |
| Theorem 7 (eq. (26)) & tightness comparison over eq. (23) | `Papers.arxiv_2204_00647.quadraticFunctionalGrowth_pep_rate`, `quadraticFunctionalGrowth_pep_rate_display`, `pep_qfg_rate_tighter_than_crQg` |
| Definition 4 ($(\gamma, \mu_s)$-quasar-convexity, eq. (27)) | `Optimization.IsStronglyQuasarConvexOn` |
| Theorem 8 (eq. (28)) | `Papers.arxiv_2204_00647.quasarConvex_gd_rate` |
| Theorem 9 & sharpened PEP rate | `Papers.arxiv_2204_00647.quasarConvex_implies_quadraticGradientGrowth`, `quadraticGradientGrowth_implies_quasarConvex`, `quasarConvex_implies_pl`, `quasarConvex_pep_gd_rate` |

## Formalization Notes

This section records minor typographical and implicit-hypothesis clarifications identified while formalizing the compiled manuscript `Linear_convergence_of_first_order_methods_for_non-convex_optimization_v5.tex` (`arXiv:2204.00647v1`).

1. **Subscript typo $L_1$ in Theorem 1 (eq. (5))**:
   - **Source text**: Eq. (5) writes $f(x^2) - f^\star \le (1 - t_1 L (2 - t_1 L_1)\frac{\mu_p}{L})(f(x^1) - f^\star)$, whereas the theorem assumes $f$ is $L$-smooth and the specialization at $t_1 = 1/L$ in eq. (6) evaluates to $(1 - \frac{\mu_p}{L})(f(x^1) - f^\star)$.
   - **Formalization**: `Papers.arxiv_2204_00647.polyak_pl_convergence` uses the intended smoothness parameter $L$ throughout.

2. **Non-minimal initial point $f^\star < f(x^1)$ in Theorem 4**:
   - **Source text**: Theorem 4 states that if $f \in \mathcal{F}_{\mu, L}(\mathbb{R}^n)$ is non-constant and satisfies the Łojasiewicz inequality $(f(x) - f^\star)^{2\theta} \le \frac{1}{2\mu_p}\|\nabla f(x)\|^2$ (eq. (14)) on $X = \{x : f(x) \le f(x^1)\}$, then $\theta \ge \frac{1}{2}$. Its proof assumes $f(x^1) = f^1 > 0$ after shifting $f^\star = 0$.
   - **Boundary counterexample**: If $x^1$ is already a global minimizer ($f(x^1) = f^\star$), then $X = \{x : f(x) = f^\star\}$, on which $(f(x) - f^\star)^{2\theta} = 0 \le \frac{1}{2\mu_p}\|\nabla f(x)\|^2$ holds trivially for every $\theta \in (0, 1)$, including $\theta = 1/4 < 1/2$. This is formalized for $f(x) = \|x\|^2$ at $x_1 = 0$ in `Papers.arxiv_2204_00647.lojasiewicz_at_minimizer_counterexample`.
   - **Formalization**: `Papers.arxiv_2204_00647.lojasiewicz_exponent_ge_half` includes the explicit non-minimality hypothesis `fStar < f x1`.

3. **Standing curvature hypothesis $\mu \le 0$ in Theorem 5**:
   - **Source text**: Section 2 states after Theorem 2 that the paper investigates the smooth regime $L \in (0, \infty)$ and $\mu \in (-\infty, 0]$, and Theorem 5 invokes Theorem 3 for the sufficiency direction.
   - **Formalization**: `Papers.arxiv_2204_00647.pl_iff_algorithm1_linearly_convergent` makes explicit the Section 2 standing hypothesis $\mu \le 0$ (along with $0 < L$ and the global lower bound $f^\star$).

4. **Display left-hand side $f(x^{N+1}) - f(x^1)$ in eq. (23) and Theorem 7 (eq. (26))**:
   - **Source text**: Both eq. (23) and eq. (26) write $f(x^{N+1}) - f(x^1)$ on the left-hand side, while the proof of Theorem 7 establishes the sharper inequality $f(x^{N+1}) - f^\star \le \frac{L}{\mu_q}(2 - \frac{2\mu_q}{L})^N (f(x^1) - f^\star)$.
   - **Formalization**: Because Algorithm 1 with step length $1/L$ is monotone ($f(x^{N+1}) \le f(x^1)$), both the sharper $f(x^{N+1}) - f^\star$ inequality and the literal display inequality hold; both versions are formalized (`quadraticFunctionalGrowth_gd_rate_crQg`, `quadraticFunctionalGrowth_gd_rate_crQg_display`, `quadraticFunctionalGrowth_pep_rate`, and `quadraticFunctionalGrowth_pep_rate_display`).

5. **Standing curvature hypothesis $f \in \mathcal{F}_{\mu, L}(\mathbb{R}^n)$ in Theorem 9(ii)**:
   - **Source text**: Theorem 9 states that $x^\star$ is the unique solution of problem (1) without repeating $f \in \mathcal{F}_{\mu, L}(\mathbb{R}^n)$, which is invoked in the proof of part (ii) via eq. (2) ($f(x) \le f(x^\star) + \frac{L}{2}\|x - x^\star\|^2$, repeated as eq. (29)).
   - **Formalization**: `Papers.arxiv_2204_00647.quadraticGradientGrowth_implies_quasarConvex` carries the standing curvature hypothesis `Optimization.HasCurvatureBounds μ L f (gradient f)`.

6. **Positivity hypothesis $0 < \mu_s$ in Theorem 9(i) and (iii)**:
   - **Source text**: Definition 4 allows $\mu_s \ge 0$, whereas the conclusions of Theorem 9(i) (Definition 2 with $\mu_g = \frac{\mu_s \gamma}{2} + \frac{\mu_s \gamma^2}{4}$) and Theorem 9(iii) (Definition 1 with $\mu_p = \mu_s \gamma^2$) require $\mu_g > 0$ and $\mu_p > 0$, respectively, which forces $0 < \mu_s$.
   - **Formalization**: `Papers.arxiv_2204_00647.quasarConvex_implies_quadraticGradientGrowth` and `Papers.arxiv_2204_00647.quasarConvex_implies_pl` take `0 < μs` explicitly.

# Augmented Newton Method for Optimization: Global Linear Rate and Momentum Interpretation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record three minor statement-level discrepancies identified while formalizing Md Sarowar Morshed, *Augmented Newton Method for Optimization: Global Linear Rate and Momentum Interpretation* (`arXiv:2205.11033v1`, `ex_article.tex`), together with Lean 4 counterexamples under the paper's standing assumptions and the repaired formal statements.

---

### 1. Omitted Sublevel-Set Hypothesis $x_k \in \mathcal{Q}_\rho$ in Lemma 2.2

- **Source Location**: `ex_article.tex`, Section 2.3, Lemma 2.2 (Equation (10)).
- **Note**: Lemma 2.2 asserts
  $$f(x_k) - f^* \le \frac{1}{2\mu} \|\nabla f(x_k)\|_{\mathbf{H}^\dagger(x_k)}^2$$
  without explicitly assuming $x_k \in \mathcal{Q}_\rho$. However, Assumption 1 (Equation (8)) postulates relative strong convexity with parameter $\mu > 0$ only on the sublevel set $\mathcal{Q}_\rho$, and the proof of Lemma 2.2 applies Equation (8) with $y = x_k$. When $f$ is only locally relatively strongly convex on $\mathcal{Q}_\rho$ and its curvature flattens outside $\mathcal{Q}_\rho$, the inequality can fail strictly for $x_k \notin \mathcal{Q}_\rho$.
- **Lean Counterexample**: `Papers.arxiv_2205_11033.exists_not_sub_optVal_le_outside_levelSet` in [`Preliminaries.lean`](Papers/arxiv_2205_11033/Preliminaries.lean) constructs $f(t) = \frac{1}{12}t^4 + \frac{1}{2}t^2$ on $\mathbb{R}^1$ with $G = I_1$, $\mu = \frac{4}{5}$, $L = 2$, $\rho = 1$, $x_0 = y_0 = \frac{1}{2}$, and unique global minimizer $x^* = 0$: all standing assumptions hold, $x = 6 \notin \mathcal{Q}_1$, and $f(6) - f^* = 126 > \frac{1}{2\mu}\|\nabla f(6)\|_{\mathbf{H}^\dagger(6)}^2 = \frac{7605}{74}$.
- **Formalized statement**: `Papers.arxiv_2205_11033.sub_optVal_le_half_inv_quadNormSq_pinv` in [`Preliminaries.lean`](Papers/arxiv_2205_11033/Preliminaries.lean) includes the hypothesis `hx : x_k ∈ levelSet f G L ρ x₀ y₀`, which holds automatically along the PNM and ANM iterates.

---

### 2. Large-$\rho$ Limit for Singular Hessians with Anisotropic Metric $G$ in Lemma 3.3

- **Source Location**: `ex_article.tex`, Section 3.3, Lemma 3.3 (Equations (30)–(32)).
- **Note**: Lemma 3.3 states that for general positive semidefinite $\mathbf{H}(x_k) \succeq 0$ and general positive definite $G \succ 0$,
  $$\lim_{\rho \to \infty} x_{k+1}^{\mathrm{PNM}} = \lim_{\rho \to \infty} x_{k+1}^{\mathrm{ANM}} = x_k - \frac{1}{L}\mathbf{H}^\dagger(x_k)\nabla f(x_k),$$
  and omits the ANM step-regularity condition $G(x_k - x_{k-1}) \in \mathrm{Range}(\mathbf{H}(x_k))$ (Assumption 3) needed for the momentum term $\rho^{-1}\mathbf{K}(x_k)G(x_k - x_{k-1})$ to vanish as $\rho \to \infty$. By Lemma 2.4,
  $$\mathbf{K}(x_k) = G^{-1/2}\left(\rho^{-1}I + G^{-1/2}\mathbf{H}(x_k)G^{-1/2}\right)^{-1} G^{-1/2},$$
  so as $\rho \to \infty$ on $\mathrm{Range}(\mathbf{H}(x_k))$ (and under Assumption 3 for ANM), both updates converge to the $G$-weighted pseudoinverse step
  $$x_k - \frac{1}{L} G^{-1/2}\left(G^{-1/2}\mathbf{H}(x_k)G^{-1/2}\right)^\dagger G^{-1/2}\nabla f(x_k),$$
  which coincides with $x_k - \frac{1}{L}\mathbf{H}^\dagger(x_k)\nabla f(x_k)$ whenever $\mathbf{H}(x_k) \succ 0$ is nonsingular or $G = cI$ ($c > 0$) is isotropic, but can differ strictly when $\mathbf{H}(x_k)$ is rank-deficient and $G$ is anisotropic.
- **Lean Counterexample**: `Papers.arxiv_2205_11033.exists_pnmStep_anmStep_tendsto_ne_dampedNewtonStep` in [`SpecialCases.lean`](Papers/arxiv_2205_11033/SpecialCases.lean) constructs the two-dimensional convex quadratic $f(x_1, x_2) = \frac{1}{2}(x_1 + 2x_2)^2$ (rank-one Hessian) with $G = \mathrm{diag}(2, 1)$, $L = 1$, $x_{k-1} = (\frac{1}{2}, -2)^\top$, and $x_k = (1, 0)^\top$: all standing assumptions hold, yet both PNM and ANM steps converge as $\rho \to \infty$ to $(\frac{8}{9}, -\frac{4}{9})^\top \ne (\frac{4}{5}, -\frac{2}{5})^\top = x_k - \mathbf{H}^\dagger(x_k)\nabla f(x_k)$.
- **Amended Statements**: In [`SpecialCases.lean`](Papers/arxiv_2205_11033/SpecialCases.lean), `tendsto_pnmStep_atTop_weightedNewtonStep` and `tendsto_anmStep_atTop_weightedNewtonStep` establish the general $\rho \to \infty$ limit `weightedNewtonStep` (with step regularity for ANM), while `tendsto_pnmStep_atTop_dampedNewtonStep_of_posDef`, `tendsto_anmStep_atTop_dampedNewtonStep_of_posDef`, `tendsto_pnmStep_atTop_dampedNewtonStep_of_smul_one`, and `tendsto_anmStep_atTop_dampedNewtonStep_of_smul_one` recover $x_k - \frac{1}{L}\mathbf{H}^\dagger(x_k)\nabla f(x_k)$ when $\mathbf{H}(x_k) \succ 0$ or $G = cI$ ($c > 0$).

---

### 3. Omitted Sublevel-Set Hypothesis $x \in \mathcal{Q}_\rho$ in Lemma 4.3

- **Source Location**: `ex_article.tex`, Section 4, Lemma 4.3 (Equation (47)).
- **Note**: Lemma 4.3 states the chain of inequalities
  $$\|\nabla f(x)\|_{\mathbf{K}(x)}^2 \ge \xi(x)\|\nabla f(x)\|_{\mathbf{H}^\dagger(x)}^2 \ge \xi \|\nabla f(x)\|_{\mathbf{H}^\dagger(x)}^2$$
  for all $x \in \mathbb{R}^n$. While the first inequality holds for every $x \in \mathbb{R}^n$, the uniform constant $\xi = \min_{z \in \mathcal{Q}_\rho} \xi(z)$ (Equation (39)) is defined as the minimum of $\xi(z)$ over the sublevel set $\mathcal{Q}_\rho$ rather than all of $\mathbb{R}^n$. Outside $\mathcal{Q}_\rho$, $\xi(x)$ can be strictly smaller than $\xi$.
- **Lean Counterexample**: `Papers.arxiv_2205_11033.exists_not_condConstAt_ge_condConst_outside_levelSet` in [`SpectralBounds.lean`](Papers/arxiv_2205_11033/SpectralBounds.lean) constructs the smooth strongly convex function $f(t) = \sqrt{1 + t^2} + \frac{1}{2}t^2$ on $\mathbb{R}^1$ with $G = I_1$, $\mu = \frac{1}{2}$, $L = 2$, $\rho = 1$, $x_0 = y_0 = 1$, and unique global minimizer $x^* = 0$: all standing assumptions hold globally, $x = 2 \notin \mathcal{Q}_1$, and $\xi(2) < \xi$ so the second inequality reverses strictly at $x = 2$.
- **Amended Statements**: In [`SpectralBounds.lean`](Papers/arxiv_2205_11033/SpectralBounds.lean), `quadNormSq_regInvMatrix_gradient_ge_condConstAt` proves the first inequality for all $x \in \mathbb{R}^n$, and `condConstAt_mul_quadNormSq_pinv_ge_condConst` and `quadNormSq_regInvMatrix_gradient_ge_condConst` prove the second inequality for $x \in \mathcal{Q}_\rho$.

## Source & Attribution

- **Title**: *Augmented Newton Method for Optimization: Global Linear Rate and Momentum Interpretation*
- **Author(s)**: Md Sarowar Morshed
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2205.11033 (`arXiv:2205.11033v1`); arXiv math.OC (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of the mathematical definitions, standing assumptions, lemmas, algorithmic derivations, special-case reductions, and global linear convergence theorems of Md Sarowar Morshed, *Augmented Newton Method for Optimization: Global Linear Rate and Momentum Interpretation* (`arXiv:2205.11033v1`, compiled from `ex_article.tex` and `ex_shared.tex`), proven unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms.

All declarations live inside `namespace Papers.arxiv_2205_11033` on `EuclideanSpace ℝ (Fin n)` and `Matrix (Fin n) (Fin n) ℝ` (for arbitrary `n : ℕ`), using Moore–Penrose pseudoinverses, functional-calculus matrix square roots, Hermitian spectral decompositions, and Fréchet gradients/Hessians.

- **Covered Results**: Sections 1–4 of `arXiv:2205.11033v1`, including Assumptions 1–3, Lemmas 2.1–2.6, 3.1–3.3, and 4.1–4.4, Algorithms 1–2 (Penalty Newton Method and Augmented Newton Method), Remark 1 (adaptive penalty updates), Levenberg / Levenberg–Marquardt / heavy-ball momentum / 1D root-finding specializations (Section 3.3), and Theorems 4.5–4.6 (global linear convergence of PNM and ANM in objective value, Lyapunov potential, and iterates), plus a concrete two-dimensional nonlinear smoothed-hyperbolic Generalized Linear Model non-vacuity witness (`smoothedHyperbolicGLM2D_pnm_anm_convergence`).
- **Excluded Empirical Content**: Section 5 (`Numerical Experiments`) reports empirical benchmark plots on LIBSVM and synthetic problems without mathematical theorems or proofs, and is outside the scope of theorem formalization.
- **Formalization notes**: Three minor statement-level discrepancies in `arXiv:2205.11033v1` (omitted sublevel-set hypotheses $x_k \in \mathcal{Q}_\rho$ in Lemmas 2.2 and 4.3, and the singular-Hessian anisotropic-$G$ limit in Lemma 3.3) are documented in `## Formalization Notes` together with compiling counterexamples and amended theorems.

## Module Map

| File | Paper Coverage | Key Declarations (`Papers.arxiv_2205_11033.*`) |
|:--- |:--- |:--- |
| [`Papers/arxiv_2205_11033.lean`](Papers/arxiv_2205_11033/) | Top-level entry point | Re-exports all eight paper modules |
| [`Preliminaries.lean`](Papers/arxiv_2205_11033/Preliminaries.lean) | §1.1, §2.1–2.3, §4 (Assumptions 1–3; Lemmas 2.1, 2.2, 2.4, 2.5, 2.6) | `quadNormSq`, `hessianMatrix`, `regInvMatrix`, `dualCurvMatrix`, `levelSet`, `IsRelSmoothConvexOn`, `IsGradInHessianRange`, `IsAnmStepRegular`, `isLeast_inner_add_half_quadNormSq`, `sub_optVal_le_half_inv_quadNormSq_pinv`, `exists_not_sub_optVal_le_outside_levelSet`, `woodbury_matrix_inv`, `hessianMatrix_mul_regInvMatrix`, `ker_toEuclideanLin_transpose_mul_posSemidef_mul` |
| [`GeneralizedLinearModel.lean`](Papers/arxiv_2205_11033/GeneralizedLinearModel.lean) | §2.3 (Eqs. 11–13; Lemma 2.3) | `glmObjective`, `hessianMatrix_glmObjective_eq_mul_diagonal`, `glmSmoothConst`, `glmConvexConst`, `isRelSmoothConvexOn_glmObjective`, `smoothedHyperbolicGLM2D`, `smoothedHyperbolicGLM2D_assumptions` |
| [`SpectralLemmas.lean`](Papers/arxiv_2205_11033/SpectralLemmas.lean) | §4 (Eq. 39; Lemmas 4.1, 4.2) | `minEigenvalue`, `minPosEigenvalue`, `condConstAt`, `condConst`, `scaledSingularValues`, `eigenvalues₀_regInvMatrix_eq_dualCurvMatrix`, `minPosEigenvalue_regInvMatrix_eq_dualCurvMatrix`, `condConstAt_eq_minPosEigenvalue`, `condConstAt_eq_inf_scaledSingularValues`, `condConstAt_eq_div_minPosEigenvalue` |
| [`SpectralBounds.lean`](Papers/arxiv_2205_11033/SpectralBounds.lean) | §4 (Lemmas 4.3, 4.4) | `quadNormSq_regInvMatrix_gradient_ge_condConstAt`, `quadNormSq_regInvMatrix_gradient_ge_condConst`, `exists_not_condConstAt_ge_condConst_outside_levelSet`, `quadNormSq_dualCurvMatrix_sub_ge_condConstAt`, `posDef_sqrt_regInvMatrix_mul_mul_sqrt` |
| [`Algorithms.lean`](Papers/arxiv_2205_11033/Algorithms.lean) | §3.1–3.3 (Eqs. 17–28; Lemmas 3.1, 3.2; Algorithms 1–2; Remark 1) | `dampedNewtonStep_isProjectedNewtonSol`, `pnmPenaltyObj`, `pnmStep`, `isMinOn_pnmPenaltyObj_pnmStep`, `pnmIter`, `pnmAdaptiveIter`, `anmLagrangian`, `anmDualStep`, `anmPrimalStep`, `anmStep`, `isMinOn_anmLagrangian_anmPrimalStep`, `anmPrimalStep_sub_eq_anmStep`, `anmIter`, `anmAdaptiveIter` |
| [`SpecialCases.lean`](Papers/arxiv_2205_11033/SpecialCases.lean) | §3.3 (Eqs. 30–37; Lemma 3.3) | `weightedNewtonStep`, `tendsto_pnmStep_atTop_weightedNewtonStep`, `tendsto_anmStep_atTop_weightedNewtonStep`, `tendsto_pnmStep_atTop_dampedNewtonStep_of_posDef`, `tendsto_pnmStep_atTop_dampedNewtonStep_of_smul_one`, `exists_pnmStep_anmStep_tendsto_ne_dampedNewtonStep`, `levenbergStep`, `augLevenbergStep`, `levenbergMarquardtStep`, `augLevenbergMarquardtStep`, `momentumMatrix`, `anmStep_eq_pnmStep_add_momentumMatrix`, `scalarPnmRootStep`, `scalarAnmRootStep` |
| [`Convergence.lean`](Papers/arxiv_2205_11033/Convergence.lean) | §4 (Eq. 38; Theorem 4.5) | `lyapunovSeq`, `isCompact_levelSet`, `condConst_pos`, `pnmBetaConst`, `pnmRateConst`, `pnmRateConst_nonneg_and_lt_one`, `pnmStep_mem_levelSet_and_sub_optVal_le`, `pnmIter_sub_optVal_le`, `tendsto_pnmIter_optVal`, `tendsto_pnmIter_of_posDef` |
| [`AugmentedConvergence.lean`](Papers/arxiv_2205_11033/AugmentedConvergence.lean) | §4 (Theorem 4.6; GLM & Levenberg rates) | `anmRateConst`, `anmRateConst_nonneg_and_lt_one`, `anmStep_mem_levelPairSet_and_lyapunov_le`, `anmIter_lyapunovSeq_le`, `tendsto_anmIter_lyapunovSeq`, `tendsto_anmIter_optVal`, `tendsto_anmIter_step_sub`, `tendsto_anmIter_of_posDef`, `pnmIter_glmObjective_linear_rate`, `anmIter_glmObjective_linear_rate`, `levenbergIter_linear_rate`, `augLevenbergIter_linear_rate`, `smoothedHyperbolicGLM2D_pnm_anm_convergence` |

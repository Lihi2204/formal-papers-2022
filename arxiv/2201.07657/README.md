# Multiblock ADMM for Nonsmooth Nonconvex Optimization with Nonlinear Coupling Constraints (`arXiv:2201.07657`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record minor mathematical discrepancies and auxiliary adjustments identified between the compiled preprint (`mADMM.tex`, `arXiv:2201.07657v3`) and the verified Lean 4 statements.

### 1. Sublinear Convergence Rate Exponent in Theorem 3.2 (`mADMM.tex:759`)

- **Preprint statement**: Theorem 3.2 (`mADMM.tex:759`) states that if the Kurdyka--Łojasiewicz (KŁ) exponent satisfies $\sigma_{\tilde L} \in (1/2, 1]$, then $\|z^k - z^*\| \le w_1 k^{-(1 - \sigma_{\tilde L})/(\sigma_{\tilde L} - 1)}$ for all $k \ge k_1$.
- **Note**: For $\sigma_{\tilde L} \in (1/2, 1)$, the printed exponent $-(1 - \sigma_{\tilde L})/(\sigma_{\tilde L} - 1)$ simplifies algebraically to $+1$, yielding a growing bound $w_1 k^1$ rather than decay; at the closed endpoint $\sigma_{\tilde L} = 1$, the denominator $\sigma_{\tilde L} - 1$ vanishes and the desingularizing function $s^{1 - \sigma_{\tilde L}}$ is constant rather than strictly increasing.
- **Counterexample and formalization**: In [`ApplicationsAndErrata.lean`](Papers/arxiv_2201_07657/ApplicationsAndErrata.lean) (`erratum_thm_global_exponent_counterexample`), we verify at $\sigma_{\tilde L} = 3/4 \in (1/2, 1)$ that $-(1 - \sigma_{\tilde L})/(\sigma_{\tilde L} - 1) = 1$ diverges as $k \to \infty$, whereas the Attouch--Bolte (2009, Theorem 2, cited at `mADMM.tex:1109`) exponent is $-(1 - \sigma_{\tilde L})/(2\sigma_{\tilde L} - 1) = -1/2$. In [`GlobalConvergence.lean`](Papers/arxiv_2201_07657/GlobalConvergence.lean) (`thm_global`), we prove the decay bound $w_1 k^{-(1 - \sigma_{\tilde L})/(2\sigma_{\tilde L} - 1)}$ for $\sigma_{\tilde L} \in (1/2, 1)$.

### 2. Closed-Form Solution of the $x_1$-Subproblem in Lemma 4.1 (`mADMM.tex:853–864`)

- **Preprint statement**: Lemma 4.1 (`mADMM.tex:853–864`) considers minimizing $\lambda_1 \|x_1\|_1 + \langle \tilde c, x_1 \rangle + \mathfrak l_1 (\frac{1}{4}\|x_1\|_2^4 + \frac{1}{2}\|x_1\|_2^2)$ with $\lambda_1 > 0$ and $\mathfrak l_1 > 0$. It states that if $\tilde c \ne 0$, then $x_1^{k+1} = (\mathbf s_1 + \mathbf s_2) T(\tilde c) / \|T(\tilde c)\|_2$ where $T(\tilde c) = -(|\tilde c| - \lambda_1)_+ \operatorname{sgn}(\tilde c)$, and if $\tilde c = 0$, then $x_1^{k+1} = (\mathbf s_1 + \mathbf s_2) x'_1$ with $\mathbf c = -\lambda_1$ and $x'_1$ a standard basis vector.
- **Note**:
  1. When $\tilde c = 0$ and $\lambda_1 > 0$, substituting $\mathbf c = -\lambda_1 < 0$ into the depressed cubic $\mathfrak l_1 t^3 + \mathfrak l_1 t = \mathbf c$ gives $t^* = \mathbf s_1 + \mathbf s_2 < 0$, producing a nonzero vector $(\mathbf s_1 + \mathbf s_2) x'_1$ with strictly positive objective value, whereas the unique global minimizer is $x_1^* = 0$ (objective $0$), because the radial reduction in Appendix A.4 (`mADMM.tex:1131`) requires $t \in \mathbb R_+$.
  2. When $\tilde c \ne 0$ satisfies $\|\tilde c\|_\infty \le \lambda_1$, every component of $T(\tilde c)$ vanishes ($T(\tilde c) = 0$), so $T(\tilde c) / \|T(\tilde c)\|_2$ divides by zero while the unique global minimizer is again $x_1^* = 0$.
- **Counterexample and formalization**: In [`ApplicationsAndErrata.lean`](Papers/arxiv_2201_07657/ApplicationsAndErrata.lean), `erratum_lemma_x1_solution_zero_c_counterexample` and `erratum_lemma_x1_solution_small_c_counterexample` exhibit explicit counterexamples on $\mathbb R^1$ for both cases, and `lemma_x1_solution_repaired` proves that $x_1^* = 0$ when $\forall i,\, |\tilde c_i| \le \lambda_1$ and $x_1^* = (\mathbf s_1 + \mathbf s_2) T(\tilde c) / \|T(\tilde c)\|_2$ when $\exists i,\, \lambda_1 < |\tilde c_i|$ (for all $\lambda_1 \ge 0$ and $\mathfrak l_1 > 0$).

### 3. Surjectivity Constant in the Proof of Proposition 3.5 (`mADMM.tex:720`)

- **Preprint statement**: In the proof of Proposition 3.5 (`mADMM.tex:720`), the feasibility residual bound writes $R_c^{k+1} = \frac{1}{\beta}\|\Delta \omega^{k+1}\| \le \frac{1}{\beta \sigma_{\mathcal B}}\|\mathcal B^* \Delta \omega^{k+1}\|$ under Assumption `(A3)` ($\sigma_{\mathcal B} = \lambda_{\min}(\mathcal B \mathcal B^*) > 0$).
- **Note**: Because $\|\mathcal B^* \Delta \omega^{k+1}\|^2 \ge \sigma_{\mathcal B} \|\Delta \omega^{k+1}\|^2$, taking square roots gives $\|\Delta \omega^{k+1}\| \le \sigma_{\mathcal B}^{-1/2} \|\mathcal B^* \Delta \omega^{k+1}\|$, so the denominator factor is $\beta \sqrt{\sigma_{\mathcal B}}$ rather than $\beta \sigma_{\mathcal B}$ (the two differ whenever $\sigma_{\mathcal B} \ne 1$). This intermediate proof slip does not affect the big-$O$ statement of Proposition 3.5.
- **Formalization**: In [`IterationComplexity.lean`](Papers/arxiv_2201_07657/IterationComplexity.lean) (`prop_iteration_complexity`), we state and prove an explicit non-asymptotic bound with the exact factor $1 / (\beta \sqrt{\sigma_{\mathcal B}})$ valid for all $\sigma_{\mathcal B} > 0$.

### 4. Reciprocal Constant in Remark 4 (`mADMM.tex:767–772`)

- **Preprint statement**: Remark 4 relaxes $\lambda_{\min}(\mathcal B \mathcal B^*) > 0$ to $\operatorname{ran}\phi \subseteq \operatorname{Im}(\mathcal B)$ (so $\Delta \omega^{k+1} \in \operatorname{Im}(\mathcal B)$) and writes $\|\Delta \omega^{k+1}\|^2 \le \lambda^+_{\min}(\mathcal B^* \mathcal B)\|\mathcal B^* \Delta \omega^{k+1}\|^2$, where $\sigma_+ = \lambda^+_{\min}(\mathcal B^* \mathcal B) > 0$ is the smallest positive eigenvalue of $\mathcal B^* \mathcal B$.
- **Note**: Because $\|\mathcal B^* \Delta \omega^{k+1}\|^2 \ge \sigma_+ \|\Delta \omega^{k+1}\|^2$ for $\Delta \omega^{k+1} \in \operatorname{Im}(\mathcal B)$, isolating $\|\Delta \omega^{k+1}\|^2$ requires the reciprocal factor $1 / \sigma_+$ rather than $\sigma_+$.
- **Formalization**: In [`ClusterAndBoundedness.lean`](Papers/arxiv_2201_07657/ClusterAndBoundedness.lean) (`remark_relaxed_surjectivity`), we state and prove the inequality with the reciprocal constant `1 / σ_plus`.

### 5. Monotonicity Hypothesis in Appendix B (`Surrogates.lean`)

- **Preprint statement**: Appendix B verifies the subdifferential closeness condition (`AssumptionU`) for a concave-norm surrogate built from concave differentiable functions $\hat f_i : \mathbb R_+ \to \mathbb R$ composed with the block norm $\|x_i\|$.
- **Note**: Applying the limiting subdifferential chain rule at $x_i = 0$ (where the norm is nondifferentiable) requires $\hat f_i$ to be nondecreasing on $[0, \infty)$ ($\hat f_i'(t) \ge 0$ for all $t \ge 0$), which is left implicit in Appendix B.
- **Formalization**: In [`Surrogates.lean`](Papers/arxiv_2201_07657/Surrogates.lean) (`concaveNormSurrogate_subdiff_closeness`), we include the explicit nonnegativity hypothesis `hfHat_mono : ∀ t ≥ 0, 0 ≤ deriv (fHat i) t`.

## Source & Attribution

- **Title**: *Multiblock ADMM for nonsmooth nonconvex optimization with nonlinear coupling constraints*
- **Author(s)**: Le Thi Khanh Hien, Dimitri Papadimitriou
- **Copyright**: Copyright © 2022 Le Thi Khanh Hien, Dimitri Papadimitriou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.07657 (`arXiv:2201.07657v3`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes the mathematical definitions, assumptions, convergence theorems, complexity bounds, surrogate constructions, and subproblem solvers from `arXiv:2201.07657v3` (`mADMM.tex`) in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

- **Mathematical results formalized**: Sections 1–4.1 and Appendices A.1–A.4 and B (`Defs`, `Subsequential`, `ClusterAndBoundedness`, `Surrogates`, `IterationComplexity`, `LyapunovDescent`, `GlobalConvergence`, and `ApplicationsAndErrata`).
- **Scope boundary**: Sections 4.2–4.4 report empirical numerical benchmarks (CPU timings and fitting-error plots on synthetic and gene-expression datasets) without mathematical theorem statements and are outside the scope of the Lean formalization.
- **Statement and proof clarifications**: Two minor discrepancies in the preprint statements (the sublinear KŁ exponent in Theorem 3.2 and the zero/small-`c̃` cases in Lemma 4.1) are documented with explicit counterexamples and proved repairs in `## Formalization Notes` and [`ApplicationsAndErrata.lean`](Papers/arxiv_2201_07657/ApplicationsAndErrata.lean). Three additional proof/auxiliary adjustments (the `√σ_B` factor in the proof of Proposition 3.5 rather than its big-$O$ statement, the `1 / σ_plus` reciprocal constant in Remark 4, and the explicit monotonicity hypothesis `hfHat_mono` in Appendix B) are also documented in `## Formalization Notes`.

## Module Map

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2201_07657/Defs.lean) | Section 1–3 (Problem (1), Definition 2.1, Definition 2.2, Conditions 1–3, Algorithm 1) | `Problem`, `Problem.augLag`, `Problem.IsCriticalPoint`, `Problem.IsEpsStationary`, `StandingAssumptions`, `IsBlockSurrogate`, `ConditionC1`, `ConditionC2`, `ConditionC3`, `MADMMTrajectory`, `ParamCondition` |
| [`Subsequential.lean`](Papers/arxiv_2201_07657/Subsequential.lean) | Section 3.1 (Propositions 3.1–3.3) | `prop_nsdp_sufficient_xi`, `prop_nsdp_sufficient_y`, `prop_recursive1`, `lyapunovAugLag`, `prop_delta_converge` |
| [`ClusterAndBoundedness.lean`](Papers/arxiv_2201_07657/ClusterAndBoundedness.lean) | Section 3.1, Remark 4, Appendices A.1–A.2 (Theorem 3.1, Proposition 3.4) | `thm_subsequential`, `prop_bounded_sequence`, `remark_relaxed_surjectivity` |
| [`Surrogates.lean`](Papers/arxiv_2201_07657/Surrogates.lean) | Section 2.2, Remark 1, Appendix B (Example 2.1, Remark 1, Appendix B) | `proximalSurrogate`, `quadraticSurrogate`, `lipschitzGradSurrogate`, `bregmanSurrogate`, `lagProximalSurrogate`, `lagQuadraticSurrogate`, `lagLipschitzGradSurrogate`, `lagBregmanSurrogate`, `concaveNormSurrogate` |
| [`IterationComplexity.lean`](Papers/arxiv_2201_07657/IterationComplexity.lean) | Section 3.2 (Assumption 2, Proposition 3.5, lines 739–742) | `AssumptionU`, `prop_iteration_complexity`, `eps_stationary_complexity` |
| [`LyapunovDescent.lean`](Papers/arxiv_2201_07657/LyapunovDescent.lean) | Section 3.3, Appendix A.3 (Lyapunov function, lines 1067–1108) | `lyapunovFunc`, `lyapunovFunc_suff_decrease`, `lyapunovFunc_subgrad_bound`, `lyapunovFunc_tendsto_of_subseq`, `exists_uniform_lojasiewicz_of_isCompact` |
| [`GlobalConvergence.lean`](Papers/arxiv_2201_07657/GlobalConvergence.lean) | Section 3.3, Appendix A.3 (Theorem 3.2) | `thm_global` |
| [`ApplicationsAndErrata.lean`](Papers/arxiv_2201_07657/ApplicationsAndErrata.lean) | Section 4–4.1, Appendix A.4 (Lemma 4.1) | `nlqProblem`, `regularized_nlq_iff_nlq2`, `logisticLoss`, `isRelativelySmoothOn_quadClassifierAugTerm`, `lemma_x1_solution_repaired`, `exists_nontrivial_madmm_instance` |

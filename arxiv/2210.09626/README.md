# Formalization of `arXiv:2210.09626v1` (FLECS-CGD)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **FLECS-CGD: A Federated Learning Second-Order Framework via Compression and Sketching with Compressed Gradient Differences** by Artem Agafonov, Brahim Erraji, and Martin Takáč (`arXiv:2210.09626v1`).

## Scope

All formalizable definitions, algorithms, intermediate lemmas, main convergence theorems, and corollaries in `main.tex` (`arXiv:2210.09626v1`, Sections 1–4 and Appendix A & C) are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section 5 and Appendix B of the source consist of empirical LIBSVM numerical experiments and are outside the scope of formal proof. Where the compiled preprint contains minor typographical or algebraic discrepancies in displayed constants, both compiling counterexamples to the raw displays and proofs of the sharp amended statements are included and documented in `## Formalization Notes`.

## Formalization Notes

All references below are to the compiled LaTeX source `main.tex` (`arXiv:2210.09626v1`), using the compiled numbering of definitions, theorems, corollaries, lemmas, and equations.

1. **Domain/codomain notation in Definitions 1–2 (`main.tex`, lines 151, 158)**
   - **Note**: The prose states $F : \mathbb{R}^d \to \mathbb{R}^d$, whereas $F$ is a scalar objective $\mathbb{R}^d \to \mathbb{R}$ as in the inequalities on lines 153 and 160.
   - **Resolution**: Formalized with scalar objective `F : E → ℝ` in `IsStronglyConvexDiff` and `IsLSmoothDiff` (`Papers/arxiv_2210_09626/Preliminaries.lean`).

2. **Missing square on gradient noise norm in Assumption 3 (`main.tex`, lines 282, 536)**
   - **Note**: The displayed variance condition writes $\mathbb{E}[\|g_k^i - \nabla f_i(w_k)\|] \le \sigma_i^2$ without squaring the norm, whereas every step of the convergence proofs (lines 589–594, 634, 836, 844) uses the squared second-moment bound $\mathbb{E}[\|g_k^i - \nabla f_i(w_k)\|^2 \mid \mathcal{H}_k] \le \sigma_i^2$.
   - **Resolution**: Formalized with the squared norm in `HasBoundedGradVariance` and `HasBoundedGradVarianceExpectation` (`Papers/arxiv_2210_09626/Preliminaries.lean`).

3. **Omitted descent minus sign in Algorithm 4 (`main.tex`, line 429)**
   - **Note**: Line 429 writes $p_k = (|B_{k+1}|_\omega^\Omega)^{-1} \nabla F(w_k)$ without a leading minus sign, whereas Lemma 8 (line 507), Algorithm 5 (line 449), and the descent proofs (lines 672, 830) use $p_k = -\mathcal{A}_k \widetilde{g}_k$.
   - **Resolution**: `algApproxTruncDirection` and `flecsSearchDirection` (`Papers/arxiv_2210_09626/MatrixOperators.lean`, `Papers/arxiv_2210_09626/Algorithm.lean`) include the descent sign `-` consistently across both preconditioning rules.

4. **Stochastic gradient variance term in Lemma 10 (Eq. (13), `main.tex`, line 545)**
   - **Note**: The second display of Eq. (13) in Lemma 10 writes $\mathbb{E}_Q[\|\widetilde{g}_k - \nabla F(w_k)\|^2] \le \frac{\omega}{n^2}\sum_{i=1}^n \|\nabla f_i(w_k) - h_k^i\|^2$ without the stochastic gradient variance term, whereas the proof (lines 559–563) bounds the conditional compression variance $\mathbb{E}_Q[\|\widetilde{g}_k - g_k\|^2] \le \frac{\omega}{n^2}\sum_{i=1}^n \|g_k^i - h_k^i\|^2$ around the empirical stochastic gradient $g_k$, and taking total expectation around $\nabla F(w_k)$ incurs the additional stochastic gradient variance term $(1 + \omega)\frac{\sigma^2}{n}$.
   - **Resolution**: Conditionally given $\mathcal{G}_k$, `IsFlecsCgdProcess.condExp_norm_gtildeAvg_sub_gAvg_sq_le` (`Papers/arxiv_2210_09626/Algorithm.lean`) proves the exact bound around $g_k$; in total expectation around $\nabla F(w_k)$, `IsFlecsCgdProcess.integral_norm_gtildeAvg_sub_grad_sq_le` (`Papers/arxiv_2210_09626/AlgorithmMoments.lean`) proves the complete stochastic bound including the $(1 + \omega)\frac{\sigma^2}{n}$ term.

5. **Subscript in Lemma 10 (Eq. (14), `main.tex`, line 550)**
   - **Note**: The left-hand side of Eq. (14) writes $\mathbb{E}[\|\widetilde{g}_k - h_*^i\|^2]$ with a free worker index $i$, whereas the proof (lines 569–603) bounds $\mathbb{E}[\|\widetilde{g}_k - h_*\|^2]$ around $h_* = \frac{1}{n}\sum_{i=1}^n h_*^i = \nabla F(w^*) = 0$.
   - **Resolution**: `IsFlecsCgdProcess.integral_norm_gtildeAvg_sub_hstar_sq_le` (`Papers/arxiv_2210_09626/AlgorithmMoments.lean`) proves the general identity around the worker average $\frac{1}{n}\sum_{i=1}^n h_*^i$.

6. **Strongly convex step-size bound, contraction exponent, and Lyapunov weight `c` (Theorem 4, `main.tex`, lines 291–296, 662–666, 702, 743–745)**
   - **Discrepancies**:
     - The upper bound $\alpha \le \frac{5\mu\mu_1}{2L^2\mu_2^2(1 + \omega/n)}$ is too large for the coefficient reduction at line 698 (`2αμμ₁ - 2L²μ₂²α²(1 + ω/n) ≥ αμμ₁/2`).
     - In the Theorem 4 bound for $\mathbb{E}[\Psi_k]$, the display writes exponent $k + 1$ on $1 - \frac{\alpha\mu\mu_1}{2}$ multiplying $\Psi_0$, whereas unrolling $k$ steps from $\Psi_0$ yields exponent $k$.
     - Defining $c = \min\big(\frac{1 - \alpha\mu\mu_1/2 - \omega/n}{1 - \gamma}, \frac{\mu}{2\gamma L}\big)$ does not guarantee $c > 0$ or the line-743 contraction inequality $(1 - \gamma)c + \frac{\omega}{n} \le (1 - \frac{\alpha\mu\mu_1}{2})c$ across all parameter regimes.
   - **Counterexamples**: `erratum_strConv_alpha_bound_counterexample`, `erratum_strConv_exponent_counterexample`, `erratum_strConv_c_def_positive_counterexample`, and `erratum_strConv_c_def_contraction_counterexample` (`Papers/arxiv_2210_09626/StronglyConvex.lean`).
   - **Resolution**: `IsFlecsCgdProcess.strConv_lyapunov_converges` (`Papers/arxiv_2210_09626/StronglyConvex.lean`) proves linear convergence with rate $(1 - \frac{\alpha\mu\mu_1}{2})^k$ under the exact sharp step-size bound $0 < \alpha \le \frac{3\mu\mu_1}{4L^2\mu_2^2(1 + \omega/n)}$ and `IsAdmissibleStrConvWeight` (inhabited via `exists_admissible_strConvWeight` whenever $\frac{\omega}{n} \le \frac{\mu}{2\gamma L}(\gamma - \frac{\alpha\mu\mu_1}{2})$).

7. **Nonconvex compression-step-size quadratic $T(\gamma_k, \alpha)$ and error coefficients (Theorem 5, `main.tex`, lines 316–319, 822–824, 836, 844, 853–864, 875, 886)**
   - **Discrepancies**:
     - Line 316 omits Assumption 3 (`HasBoundedGradVariance`) from the theorem statement even though $\sigma^2$ appears in the bound and lines 836 and 844 invoke it.
     - Line 853 omits the factor $c\frac{L\alpha^2}{2}$ before $\frac{\gamma_k^2\omega - \gamma_k(1-\gamma_k)}{n}$, and lines 860–864 solve a mismatched quadratic inequality that does not imply non-positivity of the actual compression coefficient $\mu_2^2\frac{\omega}{n} + c((\omega+1)\gamma^2 - \gamma)$.
     - The Theorem 5 display omits $\gamma_k$ in the $\zeta^2$ numerator (present at line 875, omitted at lines 882 and 886) and omits $\alpha, \gamma_k$ in the $\sigma^2$ numerator and $\gamma_k$ in the $\sigma^2$ denominator compared to the derived bound at line 886.
   - **Counterexample**: `erratum_nonconvex_T_gamma_alpha_counterexample` (`Papers/arxiv_2210_09626/Nonconvex.lean`, taking $L = \mu_1 = \mu_2 = \omega = n = 1$, $c = 4$, $\alpha = 1/2$, $\gamma = 1/4$, where $0 < \mu_1 \le \mu_2$ and all three Theorem 5 hypotheses hold while $\mu_2^2\frac{\omega}{n} + c((\omega+1)\gamma^2 - \gamma) = \frac{1}{2} > 0$).
   - **Resolution**: `IsFlecsCgdProcess.nonconvex_lyapunov_step_le` and `IsFlecsCgdProcess.nonconvex_avg_grad_sq_le` (`Papers/arxiv_2210_09626/Nonconvex.lean`) prove the sharp telescoping bound under Assumption 3 (`HasBoundedGradVariance`) and $\mu_2^2\frac{\omega}{n} + c((\omega+1)\gamma^2 - \gamma) \le 0$, specializing constant $\gamma_k = \gamma_0$ and an explicit stationary point $x_*$ with $\nabla F(x_*) = 0$ as in Appendix C.3.

8. **Nonconvex Corollary 6 step-size numerator and denominator bound (Corollary 6, `main.tex`, lines 326–328, 891–901)**
   - **Discrepancies**: Setting $\alpha = \frac{2\mu_1 - 1}{L(\mu_2^2 + 2c\gamma)\sqrt{K}}$ yields $\alpha < 0$ and $2\mu_1 - L\alpha\mu_2^2 - 2cL\alpha\gamma < 1$ when $0 < \mu_1 < 1/2$ (and $K > 1$), and omits the $\gamma$ factor in the $\zeta^2$ numerator.
   - **Counterexample**: `erratum_nonconvex_corollary_denom_counterexample` (`Papers/arxiv_2210_09626/Nonconvex.lean`).
   - **Resolution**: `IsFlecsCgdProcess.nonconvex_avg_grad_sq_le_corollary` (`Papers/arxiv_2210_09626/Nonconvex.lean`) assumes $\mu_1 > 1/2$ and keeps the paper's step size $\alpha = \frac{2\mu_1 - 1}{L(\mu_2^2 + 2c\gamma)\sqrt{K}}$, ensuring $\alpha > 0$ and $2\mu_1 - L\alpha(\mu_2^2 + 2c\gamma) = 2\mu_1 - \frac{2\mu_1 - 1}{\sqrt{K}} \ge 1$ and deriving the explicit $O(1/\sqrt{K})$ complexity bound (with the restored $\gamma$ factor in the $\zeta^2$ term and sharpened $\mu_2^2/n$ in the $\sigma^2$ term).

## Source & Attribution

- **Title**: *FLECS-CGD: A Federated Learning Second-Order Framework via Compression and Sketching with Compressed Gradient Differences*
- **Author(s)**: Artem Agafonov, Brahim Erraji, Martin Takáč
- **Copyright**: Copyright © 2022 Artem Agafonov, Brahim Erraji, Martin Takáč (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.09626 (`arXiv:2210.09626v1`); arXiv cs.LG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2210_09626.Preliminaries` | Sec. 1 (Eq. (1)), Sec. 2 (Defs. 1–3), Sec. 4 (Assums. 1–5), App. C.1 (Eqs. 7–9) | `fedAvgObj`, `fedAvgGrad`, `IsStronglyConvexDiff`, `IsLSmoothDiff`, `IsPaperUnbiasedCompressor`, `hessianMatrix`, `isStronglyConvexDiff_and_isLSmoothDiff_of_hessian_bounds`, `HasBoundedDissimilarity`, `HasBoundedGradVariance`, `norm_convex_comb_sq`, `condExp_norm_sub_sq_eq`, `condExp_norm_avg_sub_sq_of_pairwise_ortho` |
| `Papers.arxiv_2210_09626.MatrixOperators` | App. A.1–A.2 (Def. 7, Algs. 2–5), App. C.1 (Lemmas 8–9) | `truncInvHessian`, `thinQRQActive`, `thinQRRActive`, `truncatedLSR1Update`, `directHessianUpdate`, `algApproxTruncDirection`, `fedSoniaDirection`, `fedSoniaDirection_eq`, `algApproxTruncOperator_loewner_bounds`, `fedSoniaOperator_loewner_bounds`, `exists_loewner_bounds_flecs_operators` |
| `Papers.arxiv_2210_09626.Algorithm` | Sec. 3 (Alg. 1), App. C.2–C.3 (Lemmas 10–12, conditional) | `FlecsHessianRule`, `FlecsDirectionRule`, `flecsSearchDirection_eq_neg_mulVec`, `FlecsDirectionBounds`, `IsFlecsCgdProcess`, `condExp_gtildeAvg_eq`, `condExp_norm_gtildeAvg_sub_gAvg_sq_le`, `condExp_norm_h_next_sub_sq_le_nonconvex`, `condExp_norm_h_next_sub_sq_le_convex` |
| `Papers.arxiv_2210_09626.AlgorithmMoments` | App. C.2–C.3 (Lemmas 10–12, total expectation) | `integral_gtildeAvg_eq`, `integral_norm_gtildeAvg_sub_grad_sq_le`, `integral_norm_gtildeAvg_sub_hstar_sq_le`, `integral_h_next_eq`, `integral_norm_h_next_sub_sq_le_nonconvex`, `integral_norm_h_next_sub_sq_le_of_hasBoundedGradVariance`, `exists_nontrivial_flecsCgdProcess` |
| `Papers.arxiv_2210_09626.StronglyConvex` | Sec. 4 (Thm. 4), App. C.2 | `strConvLyapunov`, `IsAdmissibleStrConvWeight`, `exists_admissible_strConvWeight`, `IsFlecsCgdProcess.strConv_f_diff_step_le`, `IsFlecsCgdProcess.strConv_lyapunov_step_le`, `IsFlecsCgdProcess.strConv_lyapunov_converges`, `exists_nontrivial_strConv_witness` |
| `Papers.arxiv_2210_09626.Nonconvex` | Sec. 4 (Thm. 5, Cor. 6), App. C.3 | `nonconvexLyapunov`, `IsFlecsCgdProcess.nonconvex_f_step_le`, `IsFlecsCgdProcess.nonconvex_memory_avg_step_le`, `IsFlecsCgdProcess.nonconvex_lyapunov_step_le`, `IsFlecsCgdProcess.nonconvex_avg_grad_sq_le`, `IsFlecsCgdProcess.nonconvex_avg_grad_sq_le_corollary`, `exists_nontrivial_nonconvex_witness` |

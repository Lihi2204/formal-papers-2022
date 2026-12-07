# Stochastic Comparisons of Tracy–Widom $\beta$ Distributions (`arXiv:2209.09386`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Virginia Pedreira, *Stochastic comparisons of Tracy-Widom $\beta$ distributions* (`arXiv:2209.09386`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Stochastic comparisons of Tracy-Widom $\beta$ distributions*
- **Author(s)**: Virginia Pedreira
- **Copyright**: Copyright © 2024 Virginia Pedreira (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.09386 (`arXiv:2209.09386v1`); DOI: https://doi.org/10.1007/s10959-024-01381-x; Journal of Theoretical Probability
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Canonical Carriers

Every declaration lives inside `namespace Papers.arxiv_2209_09386` and builds directly on canonical shared `Mathlib`, `TauCeti`, and `PaperLib` carriers under standard Lean axioms:

- **Stochastic Airy Operator & Tracy–Widom $\beta$ Law**: Hilbert form space `ProbabilityTheory.AiryFormSpace` (`L*`), quadratic forms `betaAiryForm` (`H_β`) and `rescaledBetaAiryForm` (`H_β^s`), variational eigenvalues `betaAiryEigenvalue` / `betaAiryPathEigenvalue` (`Λ_r^β`), Tracy–Widom $\beta$ probability measure `twBetaLaw` (`-Λ_0^β` under Wiener measure), and sharp right-tail and left-tail asymptotics (`tendsto_rpow_neg_three_halves_mul_log_twBetaLaw_Ioi` and `tendsto_rpow_neg_three_mul_log_twBetaLaw_Iic`).
- **Stochastic Dominance**: `ProbabilityTheory.IsStochasticallyDominated` (`μ ≤_{st} ν`, i.e., `ν (Ioi x) ≥ μ (Ioi x)` for all `x : ℝ`).
- **Symmetrized Last Passage Percolation**: directed up/right lattice paths `IsZUpRightPath` on `ℤ × ℤ`, path weights `zPathWeight`, and the three symmetrized finite-`N` models `lppVoid`, `lppSlash`, and `lppBackslash`.

### Notes on the Source Text

- **Line 109 display typo**: `Pedreira_Stochastic_comparisons_of_Tracy-Widom_beta_distributions.tex` line 109 prints $TW_1 \ge 2^{2/3}$ (omitting the $TW_2$ factor), whereas the surrounding compiled Section 1 couplings and identifications (lines 94–110: $L^{\boxbackslash} \ge 2^{2/3} L^{\boxvoid}$, $L^{\boxvoid} \ge L^{\boxslash}$, $L_{\boxbackslash} = TW_1$, $L_{\boxvoid} = TW_2$, $L_{\boxslash} = 2^{2/3} TW_4$, and $TW_2 \ge 2^{2/3} TW_4$) yield $TW_1 \ge 2^{2/3} TW_2 \ge 2^{4/3} TW_4$, proved via Theorem 1 in `twBeta_one_two_stochasticallyDominated`, `twBeta_two_four_stochasticallyDominated`, and `twBeta_one_four_stochasticallyDominated`.
- **Figure 1 (`eigenvalues_vs_beta.pdf`)**: plots the first four rescaled eigenvalues `(λ_i(β) - 2√n) n^{1/6} / β^{2/3}` of a `10 × 10` $\beta$-ensemble matrix as decreasing functions of `β`, motivating the optimal upper exponent `α = (β'/β)^{2/3}` in Theorem 1.
- **Line 98 and Line 266 formalization notes**: Both discrepancies are non-blocking and have explicit standard-Lean-axiom counterexamples and sharp repaired proofs recorded in [Formalization Notes](#formalization-notes).

## Module Map

- [Papers/arxiv_2209_09386.lean](Papers/arxiv_2209_09386/): root export module re-exporting both paper submodules with CC BY 4.0 attribution.
- [Papers/arxiv_2209_09386/SymmetrizedLPP.lean](Papers/arxiv_2209_09386/SymmetrizedLPP.lean): Section 1 lattice up/right paths, `lppVoid` / `lppSlash` / `lppBackslash`, finite-`N` couplings, the line 98 counterexamples (`half_lppBackslash_lt_witness`, `half_lppBackslash_gt_witness`) and repaired anti-diagonal inequality (`lppVoid_shifted_sub_half_diag_le_half_lppBackslash`), asymptotic dominance (`lpp_isStochasticallyDominated_slash_void`, `lpp_isStochasticallyDominated_two_two_thirds_void_backslash`), and intended-domain non-vacuity witnesses (`exists_nonDegenerate_iid_lpp_comparisons`, `exists_asymptotic_lpp_hypotheses_satisfied`).
- [Papers/arxiv_2209_09386/Comparison.lean](Papers/arxiv_2209_09386/Comparison.lean):
  - **Section 2**: deterministic Airy operator `airyOperator` (`A = -d²/dx² + x`) with positivity (`airyOperator_nonneg`, `airyOperator_pos`), Gram–Schmidt orthogonal projection `gramSchmidtProj`, sharp repaired approximation bound `gramSchmidt_orth_approx_bound`, and the line 266 counterexample (`exists_gramSchmidt_orth_approx_counterexample`, `not_gramSchmidt_orth_approx_bound_without_form_norm`).
  - **Section 3**: spatial Brownian scaling `isBrownianReal_spatialScale`, `s = 1` Loewner identity `loewner_diff_betaAiryForm_one` and comparison `loewner_one_stochasticallyDominated`, whole-spectrum coupled ordering `coupled_spectrum_comparison`, sufficiency `twBeta_stochasticallyDominated_of_bounds`, and tail necessity `le_rpow_two_thirds_of_twBeta_stochasticallyDominated` / `rpow_one_third_le_of_twBeta_stochasticallyDominated`.
  - **Main Result (Theorem 1) & Corollaries**: `twBeta_stochasticallyDominated_iff`, reversed-parameter impossibility `not_twBeta_stochasticallyDominated_of_lt`, Section 1 comparisons `twBeta_one_two_stochasticallyDominated`, `twBeta_two_four_stochasticallyDominated`, `twBeta_one_four_stochasticallyDominated`, and non-vacuity witness `twBeta_stochasticallyDominated_non_vacuity`.
- [Formalization Notes](#formalization-notes): detailed source discrepancy notes, counterexample theorems, and sharp repairs.

## Formalization Notes

This section records the two non-blocking discrepancies identified in `Pedreira_Stochastic_comparisons_of_Tracy-Widom_beta_distributions.tex` (`arXiv:2209.09386`), together with their standard-Lean-axiom counterexamples and sharp repairs.

### 1. Finite-$N$ Anti-Diagonal LPP Identity (Section 1, line 98)

* **Source claim (`Pedreira_Stochastic_comparisons_of_Tracy-Widom_beta_distributions.tex:98`)**:
  For even $N = 2 M$ under the $\boxbackslash$-coupled weights $w(i, j) = w(-j, -i)$ on $[-N, 0] \times [0, N]$ (with $[0, M]^2$ shifted to $[-2M, -M] \times [0, M]$), the paper states the exact finite-$N$ equality
  $$\frac{1}{2} G^{\boxbackslash}(N) = G^{\boxvoid}\left(\frac{N}{2}\right).$$
* **Discrepancy**: Both inequalities fail for general weights:
  1. **Reverse failure ($G^{\boxvoid}(M) > \frac{1}{2} G^{\boxbackslash}(2M)$)**: A reflected symmetric path on $[-2M, 0] \times [0, 2M]$ visits the anti-diagonal endpoint $(-M, M)$ once rather than twice, so $\frac{1}{2} G^{\boxbackslash}(2M)$ receives $\frac{1}{2} w(-M, M)$ instead of $w(-M, M)$. Whenever $w(-M, M) > 0$ dominates, $\frac{1}{2} G^{\boxbackslash}(2M) < G^{\boxvoid}(M)$.
  2. **Strict dominance ($G^{\boxvoid}(M) < \frac{1}{2} G^{\boxbackslash}(2M)$)**: Even when all anti-diagonal weights vanish, $G^{\boxbackslash}(2M)$ maximizes over all anti-diagonal endpoints $(-k, k)$ ($0 \le k \le 2M$) rather than only the midpoint $(-M, M)$, so off-midpoint paths can strictly beat $G^{\boxvoid}(M)$.
* **Counterexamples in Lean (`Papers/arxiv_2209_09386/SymmetrizedLPP.lean`)**:
  * `Papers.arxiv_2209_09386.half_lppBackslash_lt_witness` and `Papers.arxiv_2209_09386.not_forall_half_lppBackslash_eq_lppVoid_lt`.
  * `Papers.arxiv_2209_09386.half_lppBackslash_gt_witness` and `Papers.arxiv_2209_09386.not_forall_half_lppBackslash_eq_lppVoid_gt`.
* **Sharp repair**:
  * `Papers.arxiv_2209_09386.lppVoid_shifted_sub_half_diag_le_half_lppBackslash` proves the exact finite-$N$ bound
    $$G^{\boxvoid}_{\mathrm{shift}}(M) - \frac{1}{2} w(-M, M) \le \frac{1}{2} G^{\boxbackslash}(2M).$$
  * Under $N^{1/3}$ fluctuation rescaling, $\frac{1}{2} w(-M, M) / (b (2M)^{1/3}) \to 0$ in probability for any i.i.d. real law, so the asymptotic conclusion $L^{\boxbackslash} \ge_{\mathrm{st}} 2^{2/3} L^{\boxvoid}$ holds unconditionally (`Papers.arxiv_2209_09386.lpp_isStochasticallyDominated_two_two_thirds_void_backslash`).

### 2. Gram–Schmidt Compact-Support Approximation Bound (Section 2, line 266)

* **Source claim (`Pedreira_Stochastic_comparisons_of_Tracy-Widom_beta_distributions.tex:266`)**:
  For $f \in L^*$ orthogonal in $L^2(0, \infty)$ to the $L^2$-orthonormal eigenfunctions $f_0, \dots, f_{k-1}$ and $g \in L^*$ satisfying $\|f - g\|_{L^*} \le \varepsilon$, setting $\tilde{g} = g - \sum_{i=0}^{k-1} \langle g, f_i \rangle f_i$, the paper bounds
  $$\|f - \tilde{g}\|_{L^*} = \left\|f - g - \sum_{i=0}^{k-1}(\langle f, f_i \rangle - \langle g, f_i \rangle) f_i\right\|_{L^*} \le \|f - g\|_{L^*} + \sum_{i=0}^{k-1} |\langle f, f_i \rangle - \langle g, f_i \rangle| \le (k + 1)\varepsilon.$$
* **Discrepancy**: In the first inequality, taking the $L^*$-norm of $\langle f - g, f_i \rangle f_i$ omits the factor $\|f_i\|_{L^*}$. Because the eigenfunctions are normalized in $L^2(0, \infty)$ ($\|f_i\|_2 = 1$), their $L^*$-norms satisfy $\|f_i\|_{L^*} > 1$ and can be arbitrarily large, so the unscaled factor $(k + 1)$ fails even for $k = 1$.
* **Counterexamples in Lean (`Papers/arxiv_2209_09386/Comparison.lean`)**:
  * `Papers.arxiv_2209_09386.exists_gramSchmidt_orth_approx_counterexample` and `Papers.arxiv_2209_09386.not_gramSchmidt_orth_approx_bound_without_form_norm` construct an explicit $L^2$-unit element $f_0 \in L^*$ (supported on $[1, 3] \cup [200, 202]$), $u = 0$, and $g \in L^*$ with $2 \|u - g\|_{L^*} < \|u - \tilde{g}\|_{L^*}$.
* **Sharp repair**:
  * `Papers.arxiv_2209_09386.gramSchmidt_orth_approx_bound` establishes the sharp bound
    $$\|u - \tilde{g}\|_{L^*} \le \left(1 + \sum_{i=0}^{k-1} \|f_i\|_{L^*}\right) \|u - g\|_{L^*}.$$
  * Note also that $\tilde{g}$ itself need not have compact support when the eigenfunctions $f_i$ are not compactly supported; compact-support density in $L^* \cap \{f_0, \dots, f_{k-1}\}^\perp$ is proved directly via finite-codimension continuous right inversion in `ProbabilityTheory.exists_airyCompact_inter_orth_approx` (`PaperLib/Probability/StochasticAiryBeta/Basic.lean`).

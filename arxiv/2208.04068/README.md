# Systematic Review of Newton-Schulz Iterations with Unified Factorizations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

> Alexander Stotsky, *Systematic Review of Newton-Schulz Iterations with Unified Factorizations: Integration in the Richardson Method and Application to Robust Failure Detection in Electrical Networks*, `arXiv:2208.04068v1 (2022-08-08)`, <https://arxiv.org/abs/2208.04068>.

## Formalization Notes

Source: Alexander Stotsky, *Systematic Review of Newton-Schulz Iterations with Unified Factorizations: Integration in the Richardson Method and Application to Robust Failure Detection in Electrical Networks*, `arXiv:2208.04068 (2022-08-08)`, `Review_Stotsky_1.tex`.

### 1. Off-by-one residual index in Eq.  (Section 4)

- **Source location**: `Review_Stotsky_1.tex` (`arXiv:2208.04068 (2022-08-08)`), Section 4, Eq. , line 486.
- **Note**: The displayed equation reads
  $$\theta_k = \theta_{k-1} - G_k (A \theta_{k-1} - b) = F_{k-1} \theta_{k-1} + G_k b,$$
  where the inversion error is defined uniformly in the preceding sections (Eqs. , /, , ) and in lines 488 and 491 as $F_k = I - G_k A$. Expanding the middle expression gives
  $$\theta_{k-1} - G_k (A \theta_{k-1} - b) = (I - G_k A)\theta_{k-1} + G_k b = F_k \theta_{k-1} + G_k b,$$
  so the right-hand side carries index $k$ on $F_k$ rather than $k - 1$. Whenever $G_k \neq G_{k-1}$ and $(G_k - G_{k-1}) A \theta_{k-1} \neq 0$, the printed right-hand side $F_{k-1} \theta_{k-1} + G_k b$ differs from $\theta_{k-1} - G_k(A\theta_{k-1} - b)$.
- **Formal counterexample**: `Papers.arxiv_2208_04068.exists_posDef_richardson_printed_riri_ne_fin_two` in [`Papers/arxiv_2208_04068/Richardson.lean`](Papers/arxiv_2208_04068/Richardson.lean) constructs an explicit $2 \times 2$ symmetric positive definite matrix $A = \mathrm{diag}(2, 1)$ (`A.PosDef`), initial preconditioner $G_0 = \frac{1}{4} I$ with $\rho(I - G_0 A) < 1$, second-order Newton–Schulz sequence $G_k = \mathrm{secondOrderIter}(A, G_0, k)$, right-hand side $b = (1, 1)^T$, and initial vector $\theta_0 = (1, 0)^T$, proving that at step $k = 1$:
  $$\mathrm{richardsonMatrixStep}\; A\; G_1\; b\; \theta_0 \neq (I - G_0 A)\theta_0 + G_1 b.$$
- **Amended formalization**: `Papers.arxiv_2208_04068.richardsonMatrixStep_eq_one_sub_mulVec_add` and `Papers.arxiv_2208_04068.richardsonStepSeq_succ_eq_one_sub_mulVec_add` in [`Papers/arxiv_2208_04068/Richardson.lean`](Papers/arxiv_2208_04068/Richardson.lean) prove the exact identity $\theta_k = (I - G_k A)\theta_{k-1} + G_k b = F_k \theta_{k-1} + G_k b$.

## Source & Attribution

- **Title**: Systematic Review of Newton-Schulz Iterations with Unified Factorizations : Integration in the Richardson Method and Application to Robust Failure Detection in Electrical Networks
- **Author / Creator**: Alexander Stotsky
- **Source Preprint**: [`arXiv:2208.04068 (2022-08-08)`](https://arxiv.org/abs/2208.04068) (`https://arxiv.org/abs/2208.04068`, source TeX `Review_Stotsky_1.tex`)
- **Copyright**: Copyright © 2022 Alexander Stotsky (retained under the Creative Commons Attribution 4.0 International license)
- **License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) (`https://creativecommons.org/licenses/by/4.0/`, legal code: [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source preprint and this adapted formalization are provided without warranties of any kind (Section 5 of CC BY 4.0).
- **Modification / Adaptation Notice**: All Lean 4 modules in `Papers/arxiv_2208_04068.lean` and `Papers/arxiv_2208_04068/`, together with `README.md`, are an AI-generated Lean 4 formalization adapted from the source preprint.
- **Non-Endorsement Notice**: No endorsement by the original author of the source preprint is implied.

## Scope

- **Compiled TeX Scope**: Covers the active compiled document body of `Review_Stotsky_1.tex` (lines 174–923, strictly before `\end{document}`, excluding `%`-commented draft blocks).
- **Formalized Theory vs. External Empirical Simulations**: The formalization proves all algebraic, spectral, conditioning, regularization, and convergence theorems across Sections 1–5 over `Matrix n n ℝ` / `Matrix n n ℂ` and `EuclideanSpace ℝ n`. The empirical three-phase voltage dataset from the DOE/EPRI National Database of Power System Events (Event ID 2911) and MATLAB floating-point comparison runs plotted in Figures 1 and 2 are external experimental artifacts outside Lean's exact-arithmetic formalization; the mathematical properties underlying those plots (regularized condition-number blow-up as $\beta \to 0^+$, spectral radius approaching $1$, rank-$7$ deficiency of the $10 \times 10$ zeroed-column harmonic information matrix, and convergence of regularized Richardson first-harmonic amplitude estimation) are proved formally.

## Module Structure

All mathematical declarations live in `namespace Papers.arxiv_2208_04068`.

| Module | Paper Sections / Labels | Key Declarations |
|:--- |:--- |:--- |
| [`Papers.arxiv_2208_04068.NewtonSchulz`](Papers/arxiv_2208_04068/NewtonSchulz.lean) | Sec. 2.1–2.3 | `secondOrderStep`, `secondOrderIter`, `tendsto_secondOrderIter_inv`, `hyperpowerStep`, `hyperpowerStep_eq_petryshyn`, `hyperpowerIter`, `tendsto_hyperpowerIter_inv`, `durandIter`, `durandIter_sub_inv`, `durandIter_eq_hyperpowerStep`, `tendsto_durandIter_hyperpowerStep_inv`, `exists_noncomm_newtonSchulz_converges_fin_two` |
| [`Papers.arxiv_2208_04068.CombinedFactorization`](Papers/arxiv_2208_04068/CombinedFactorization.lean) | Sec. 2.4 & Sec. 3 (, , –) | `combinedAuxIter`, `combinedIter`, `one_sub_combinedIter_mul`, `combinedIter_one_eq_durandIter`, `tendsto_combinedIter_inv`, `hyperpowerStep_mul_succ`, `hyperpowerStep_succ_mul_succ`, `iterate_secondOrderStep_eq_hyperpowerStep`, `hyperpowerStep_eight`, `hyperpowerStep_nine`, `hyperpowerStep_ten`, `hyperpowerStep_eleven`, `hyperpowerEfficiencyIndex`, `spectralRadius_pow`, `spectralRadius_one_sub_hyperpowerStep_eleven_lt_eight`, `exists_noncomm_combined_factorization_fin_two` |
| [`Papers.arxiv_2208_04068.Richardson`](Papers/arxiv_2208_04068/Richardson.lean) | Sec. 4 | `spectrum_one_sub_mul_comm`, `spectralRadius_map_ofReal_one_sub_mul_lt_one_iff`, `richardsonMatrixStep`, `richardsonMatrixStep_eq_one_sub_mulVec_add`, `richardsonStepSeq`, `richardsonErrorOp`, `tendsto_richardsonStepSeq_of_one_sub_mul_tendsto_zero`, `tendsto_richardsonStepSeq_secondOrderIter`, `tendsto_richardsonStepSeq_hyperpowerIter`, `tendsto_richardsonStepSeq_durandIter`, `frozenSeq`, `tendsto_richardsonStepSeq_frozenSeq`, `exists_posDef_richardson_printed_riri_ne_fin_two`, `exists_noncomm_richardson_converges_fin_two` |
| [`Papers.arxiv_2208_04068.HarmonicInformation`](Papers/arxiv_2208_04068/HarmonicInformation.lean) | Sec. 1 & Sec. 5.1–5.2 (–, –) | `lsRegressorError`, `normalInfoMatrix`, `normalRhsVec`, `lsRegressorError_tfae`, `l2CondNumber_transpose_mul_self`, `gram_system_equivalence`, `harmonicRegressor`, `movingWindowSet`, `harmonicInfoMatrix`, `posDef_harmonicInfoMatrix_of_mul_lt_pi`, `zeroCols`, `zeroVecEntries`, `rank_zeroCols_eq_of_isUnit`, `rank_zeroCols_fin_ten_cols_three_four_five` |
| [`Papers.arxiv_2208_04068.TikhonovRegularization`](Papers/arxiv_2208_04068/TikhonovRegularization.lean) | Sec. 5.3 & Fig. 1 | `alphaPrecond`, `spectralRadius_one_sub_inv_alphaPrecond_lt_one`, `regInfoMatrix`, `posDef_regInfoMatrix`, `regInfoMatrix_mulVec_eq_iff_tikhonov`, `minEigenvalue_regInfoMatrix`, `maxEigenvalue_regInfoMatrix`, `spectralCond_regInfoMatrix_of_not_isUnit`, `tendsto_l2CondNumber_regInfoMatrix_atTop`, `tendsto_spectralRadius_precond_regInfoMatrix_nhds_one`, `posDef_harmonicInfoMatrix_fin_ten_witness` |
| [`Papers.arxiv_2208_04068.FaultDetection`](Papers/arxiv_2208_04068/FaultDetection.lean) | End-to-end integration of Sec. 2.4, 4 & 5 | `tendsto_richardsonStepSeq_combinedIter`, `tendsto_richardsonStepSeq_frozenSeq_combinedIter`, `regPrecond`, `spectralRadius_one_sub_regPrecond_mul_lt_one`, `tendsto_richardsonStepSeq_regInfoMatrix_secondOrderIter`, `tendsto_richardsonStepSeq_regInfoMatrix_combinedIter`, `tendsto_richardsonStepSeq_regInfoMatrix_frozenSeq_secondOrderIter`, `tendsto_tikhonovMatrix_mulVec_nhdsWithin_zero`, `tendsto_richardsonStepSeq_harmonicInfoMatrix_secondOrderIter`, `firstHarmonicAmp`, `tendsto_firstHarmonicAmp_regInfoMatrix_secondOrderIter`, `pinv_zeroCols_mulVec_eq_self`, `harmonic_fault_detection_fin_ten_end_to_end`, `harmonic_fault_free_baseline_fin_ten` |

## Discrepancies Noted

One off-by-one index discrepancy in Eq.  (Section 4) is documented with a compiling `2 × 2` SPD counterexample and amended identity in `## Formalization Notes`.

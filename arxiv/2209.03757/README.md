# Formalization of `arXiv:2209.03757`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Paper**: Andreas Frommer and Daniel B. Szyld, *On the Convergence of Randomized and Greedy
Relaxation Schemes for Solving Nonsingular Linear Systems of Equations*, *Numerical Algorithms*
(2022), `arXiv:2209.03757`, DOI `10.1007/s11075-022-01431-7`.
**Compiled Source**: `randomized_greedy_rev.tex` (`lines 1–1129`,
single `2022-09-08` source, no separate arXiv version metadata file present in the staged source).
**Root Umbrella**: [`Papers.arxiv_2209_03757`](Papers/arxiv_2209_03757/)

## Source & Attribution

- **Title**: *On the Convergence of Randomized and Greedy Relaxation Schemes for Solving Nonsingular Linear Systems of Equations*
- **Author(s)**: Andreas Frommer, Daniel B. Szyld
- **Copyright**: Copyright © 2022 Andreas Frommer, Daniel B. Szyld (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.03757 (`arXiv:2209.03757v1`); DOI: https://doi.org/10.1007/s11075-022-01431-7; Numer. Algorithms (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized in full**: Every formal mathematical definition, algorithm, lemma, theorem,
  corollary, and theoretical remark across Sections 1–4 (`Algorithms 1–3`, relaxed Jacobi
  splitting, Lemma `convex_comb:lem`, Theorem `GS_hpd:thm`, uniform/optimal rate comparison,
  symmetric diagonal scaling, Definition `weighted_l1:def`, Theorem `H_conv:thm`, $R_1$
  root-convergence factor bound and uniform-vs-greedy rate remarks, Theorem
  `Perron_Frobenius:thm`, Lemma `approx_Perron:lem`, Theorem `randomized_H_conv_w:thm`, Definition
  `H_M:def`, Lemma `vectors_for_H:lem`, and sharp repaired versions of Corollary
  `Jacobi_absolute_conv:cor` and Theorems `GS_H_conv:thm`, `GS_H_conv2:thm`, and
  `relaxed_rGS_conv_th`), proved under standard Lean axioms with zero `sorry`s.
- **Discrepancies and repairs**: Six statement discrepancies in Sections 2 and 4 are refuted by
  explicit Lean counterexamples on genuine matrices and proved under their sharp repaired
  formulations; see `## Formalization Notes` below. Minor proof/notation typos in Section 3 are
  also noted in `WeightedL1Relaxation.lean` and `PerronWeightedRelaxation.lean`.
- **Out of formal theorem scope**: Empirical numerical experiment plots and multigrid/Kaczmarz
  benchmark runs (`Numerical example`, Figures `hpd:fig`, `mg:fig`, `H:fig` in Sections 2 and 4)
  are not formalized as empirical figures (though the single Kaczmarz row-projection identity from
  `randomized_greedy_rev.tex:1077` is proved in [`RelaxationSetup.lean`](Papers/arxiv_2209_03757/RelaxationSetup.lean));
  concrete non-degenerate matrix witnesses instantiating all main theorems—including a 2D discrete
  Dirichlet variable-diffusion PDE matrix—are proved in [`Witnesses.lean`](Papers/arxiv_2209_03757/Witnesses.lean).

## Module Overview

| Module | Source Coverage | Key Declarations |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2209_03757/Defs.lean) | Section 1 (`Algs. 1–3`), relaxed Jacobi definitions, diagonal square roots, Kaczmarz step | `Papers.arxiv_2209_03757.vecResidual`, `Papers.arxiv_2209_03757.precondResidual`, `Papers.arxiv_2209_03757.relaxStep`, `Papers.arxiv_2209_03757.seqRelaxIndex`, `Papers.arxiv_2209_03757.seqRelaxIter`, `Papers.arxiv_2209_03757.IsRelaxSeq`, `Papers.arxiv_2209_03757.IsWeightedResidualGreedy`, `Papers.arxiv_2209_03757.IsStandardResidualGreedy`, `Papers.arxiv_2209_03757.IsWeightedPrecondGreedy`, `Papers.arxiv_2209_03757.greedyResidualSeq`, `Papers.arxiv_2209_03757.greedyPrecondSeq`, `Papers.arxiv_2209_03757.randChoiceMeasure`, `Papers.arxiv_2209_03757.randRelaxIter`, `Papers.arxiv_2209_03757.relaxedJacobiM`, `Papers.arxiv_2209_03757.relaxedJacobiN`, `Papers.arxiv_2209_03757.relaxedJacobiIter`, `Papers.arxiv_2209_03757.diagSqrt`, `Papers.arxiv_2209_03757.diagInvSqrt`, `Papers.arxiv_2209_03757.hpdGSWProb`, `Papers.arxiv_2209_03757.kaczmarzRelaxStep` |
| [`RelaxationSetup.lean`](Papers/arxiv_2209_03757/RelaxationSetup.lean) | Section 1 residual recurrences, cyclic Gauss–Seidel equivalence, greedy/randomized expectation setup, Kaczmarz projection | `Papers.arxiv_2209_03757.vecResidual_eq_mulVec_sub`, `Papers.arxiv_2209_03757.precondResidual_eq_inv_mulVec_vecResidual`, `Papers.arxiv_2209_03757.precondResidual_relaxStep`, `Papers.arxiv_2209_03757.vecResidual_relaxStep`, `Papers.arxiv_2209_03757.seqRelaxIter_card_eq_gaussSeidelStep`, `Papers.arxiv_2209_03757.seqRelaxIter_mul_card_eq_iterate_gaussSeidelStep`, `Papers.arxiv_2209_03757.isWeightedResidualGreedy_greedyResidualSeq`, `Papers.arxiv_2209_03757.isWeightedPrecondGreedy_greedyPrecondSeq`, `Papers.arxiv_2209_03757.condExp_randRelaxIter_eq`, `Papers.arxiv_2209_03757.integral_randRelaxIter_le_pow`, `Papers.arxiv_2209_03757.mulVec_kaczmarzRelaxStep_apply_self` |
| [`JacobiAndMeans.lean`](Papers/arxiv_2209_03757/JacobiAndMeans.lean) | Section 2 (`\eqref{JOR_splitting:eq}`–`\eqref{JOR_residual_formulation:eq}`), `\ref{convex_comb:lem}`, one-step product expectation | `Papers.arxiv_2209_03757.isMatrixSplitting_relaxedJacobi`, `Papers.arxiv_2209_03757.splittingIterMatrix_relaxedJacobi`, `Papers.arxiv_2209_03757.relaxStep_relaxedJacobi`, `Papers.arxiv_2209_03757.vecResidual_relaxStep_relaxedJacobi`, `Papers.arxiv_2209_03757.exists_relaxedJacobi_splitting_typo_counterexample`, `Papers.arxiv_2209_03757.inf_mul_le_harmonic_mul_arith`, `Papers.arxiv_2209_03757.harmonic_mul_arith_le_sup`, `Papers.arxiv_2209_03757.integral_randRelaxIter_one_randChoiceMeasure` |
| [`HpdRelaxation.lean`](Papers/arxiv_2209_03757/HpdRelaxation.lean) | Section 2 (`\ref{GS_hpd:thm}`: energy norm, randomized relaxed GS, relaxed Gauss–Southwell, optimality) | `Papers.arxiv_2209_03757.energyNorm_sq_relaxStep_relaxedJacobi`, `Papers.arxiv_2209_03757.hpdRGSAlpha`, `Papers.arxiv_2209_03757.hpdOptAlpha`, `Papers.arxiv_2209_03757.hpdRGSAlpha_le_hpdOptAlpha`, `Papers.arxiv_2209_03757.hpdRGSAlpha_opt_eq`, `Papers.arxiv_2209_03757.condExp_randRelaxIter_energyNorm_sq_le_hpd`, `Papers.arxiv_2209_03757.integral_randRelaxIter_energyNorm_sq_le_hpd`, `Papers.arxiv_2209_03757.hpdGSWAlpha`, `Papers.arxiv_2209_03757.hpdGSWAlpha_opt_eq`, `Papers.arxiv_2209_03757.energyNorm_sq_greedy_le_hpd`, `Papers.arxiv_2209_03757.energyNorm_sq_greedy_opt_le_hpd` |
| [`HpdScaling.lean`](Papers/arxiv_2209_03757/HpdScaling.lean) | Section 2 uniform vs. optimal comparison, symmetric diagonal scaling $G = D^{-1/2} A D^{-1/2}$ | `Papers.arxiv_2209_03757.hpdRGSAlpha_uniform`, `Papers.arxiv_2209_03757.hpdGSWAlpha_one_eq_hpdRGSAlpha_uniform`, `Papers.arxiv_2209_03757.hpdRGSAlpha_uniform_eq_hpdOptAlpha_iff`, `Papers.arxiv_2209_03757.hpdRGSAlpha_uniform_lt_hpdOptAlpha`, `Papers.arxiv_2209_03757.energyNorm_sq_standardGreedy_le_hpd`, `Papers.arxiv_2209_03757.posDef_diagScaled`, `Papers.arxiv_2209_03757.diagScaled_mulVec_eq_iff`, `Papers.arxiv_2209_03757.diagScaled_energyNorm_eq`, `Papers.arxiv_2209_03757.isRelaxSeq_diagScaled_iff`, `Papers.arxiv_2209_03757.diagScaled_greedy_energyNorm_sq_le`, `Papers.arxiv_2209_03757.exists_diagScaled_change_of_variables_typo_counterexample`, `Papers.arxiv_2209_03757.exists_hpdRelaxation_nonDiag_fin_two_witness` |
| [`WeightedL1Relaxation.lean`](Papers/arxiv_2209_03757/WeightedL1Relaxation.lean) | Section 3 (`\ref{weighted_l1:def}`, `\ref{H_conv:thm}`, $R_1$ root-convergence bound, uniform vs. greedy rate remarks) | `Papers.arxiv_2209_03757.weightedL1VecNorm_precondResidual_relaxStep_le`, `Papers.arxiv_2209_03757.weightedL1RandAlpha_opt_eq`, `Papers.arxiv_2209_03757.condExp_randRelaxIter_weightedL1_le`, `Papers.arxiv_2209_03757.integral_randRelaxIter_weightedL1_le`, `Papers.arxiv_2209_03757.weightedL1GreedyAlpha_opt_eq`, `Papers.arxiv_2209_03757.weightedL1VecNorm_precondResidual_le_of_isWeightedPrecondGreedy`, `Papers.arxiv_2209_03757.limsup_norm_sub_rpow_inv_le_of_weightedL1_bound`, `Papers.arxiv_2209_03757.exists_weightedL1GreedyAlpha_one_lt_and_gt_uniform` |
| [`PerronWeightedRelaxation.lean`](Papers/arxiv_2209_03757/PerronWeightedRelaxation.lean) | Section 3 (`\ref{Perron_Frobenius:thm}`, `\ref{approx_Perron:lem}`, `\ref{randomized_H_conv_w:thm}`) | `Papers.arxiv_2209_03757.perronRoot_eq_toReal_spectralRadius`, `Papers.arxiv_2209_03757.perronFrobenius_left_eigenvector`, `Papers.arxiv_2209_03757.weightedL1OpNorm_eq_perronRoot_of_isIrreducible`, `Papers.arxiv_2209_03757.approx_perron_left_vector`, `Papers.arxiv_2209_03757.exists_pos_weightedL1_randRelax_of_isIrreducible`, `Papers.arxiv_2209_03757.exists_pos_weightedL1_randRelax_lt` |
| [`HMatrixRelaxation.lean`](Papers/arxiv_2209_03757/HMatrixRelaxation.lean) | Section 4 (`\ref{H_M:def}`, `\ref{vectors_for_H:lem}`, repaired `\ref{Jacobi_absolute_conv:cor}`, repaired `\ref{GS_H_conv:thm}`) | `Papers.arxiv_2209_03757.isNonsingularMMatrix_iff_isZMatrix_and_unit_inv_nonneg`, `Papers.arxiv_2209_03757.vectors_for_H_row`, `Papers.arxiv_2209_03757.vectors_for_H_col`, `Papers.arxiv_2209_03757.weightedL1OpNorm_rightJacobiIter_lt_one_of_hMatrix`, `Papers.arxiv_2209_03757.weightedL1OpNorm_jacobiIter_lt_one_of_hMatrix_diagNorm`, `Papers.arxiv_2209_03757.erratum_jacobi_absolute_conv_counterexample`, `Papers.arxiv_2209_03757.gsHConv_colSum_lt_one`, `Papers.arxiv_2209_03757.integral_randRelaxIter_jacobi_weightedL1_vecResidual_le`, `Papers.arxiv_2209_03757.gsHConv_rand_rate_bounds`, `Papers.arxiv_2209_03757.weightedL1VecNorm_vecResidual_jacobi_le_of_isWeightedPrecondGreedy`, `Papers.arxiv_2209_03757.gsHConv_greedy_rate_bounds`, `Papers.arxiv_2209_03757.erratum_gs_h_conv_counterexample` |
| [`HMatrixRightJacobi.lean`](Papers/arxiv_2209_03757/HMatrixRightJacobi.lean) | Section 4 repaired `\ref{GS_H_conv2:thm}`, parameter-equality remark, and left Perron remarks (`lines 954–1001`) | `Papers.arxiv_2209_03757.weightedL1VecNorm_vecResidual_relaxStep_jacobi_le`, `Papers.arxiv_2209_03757.gsHConv_eq_gsHConv2_rate_params`, `Papers.arxiv_2209_03757.gsHConv_opt_greedy_iff_gsHConv2_opt_greedy`, `Papers.arxiv_2209_03757.condExp_randRelaxIter_jacobi_weightedL1_vecResidual_right_le`, `Papers.arxiv_2209_03757.integral_randRelaxIter_jacobi_weightedL1_vecResidual_right_le`, `Papers.arxiv_2209_03757.gsHConv2_rand_rate_bounds`, `Papers.arxiv_2209_03757.weightedL1VecNorm_vecResidual_jacobi_le_of_isWeightedResidualGreedy`, `Papers.arxiv_2209_03757.weightedL1VecNorm_vecResidual_jacobi_opt_le_of_isWeightedResidualGreedy`, `Papers.arxiv_2209_03757.weightedL1VecNorm_vecResidual_jacobi_greedyResidualSeq_opt_le`, `Papers.arxiv_2209_03757.erratum_gs_h_conv2_counterexample`, `Papers.arxiv_2209_03757.vecMul_comparisonMatrix_of_vecMul_rightJacobiIter_perron`, `Papers.arxiv_2209_03757.vecMul_comparisonMatrix_of_vecMul_jacobiIter_perron`, `Papers.arxiv_2209_03757.exists_leftPerron_jacobiIter_not_vecMul_comparisonMatrix_pos` |
| [`HMatrixRelaxedRGS.lean`](Papers/arxiv_2209_03757/HMatrixRelaxedRGS.lean) | Section 4 repaired `\ref{relaxed_rGS_conv_th}` and non-diagonally-dominant witness (`lines 1005–1043`) | `Papers.arxiv_2209_03757.isIrreducible_entrywiseAbs_iff_jacobiIter`, `Papers.arxiv_2209_03757.precondResidual_relaxedJacobi_eq`, `Papers.arxiv_2209_03757.weightedL1VecNorm_precondResidual_relaxedJacobi_eq`, `Papers.arxiv_2209_03757.relaxedJacobi_rho_nonneg_and_lt_one`, `Papers.arxiv_2209_03757.exists_pos_weightedL1_relaxedJacobi_randRelax_of_isIrreducible`, `Papers.arxiv_2209_03757.exists_pos_weightedL1_relaxedJacobi_randChoiceMeasure_of_isIrreducible`, `Papers.arxiv_2209_03757.exists_pos_weightedL1_relaxedJacobi_randRelax_lt`, `Papers.arxiv_2209_03757.exists_pos_weightedL1_relaxedJacobi_randChoiceMeasure_lt`, `Papers.arxiv_2209_03757.erratum_relaxed_rGS_conv_th_counterexample`, `Papers.arxiv_2209_03757.exists_hMatrixRelaxation_nonDiagDom_fin_two_witness` |
| [`Witnesses.lean`](Papers/arxiv_2209_03757/Witnesses.lean) | Non-degenerate instantiations across Sections 2–4 and `\eqref{the_system:eq}`–`\eqref{var_diffusion:eq}` | `Papers.arxiv_2209_03757.gridDiffusionB`, `Papers.arxiv_2209_03757.exists_complex_hpd_relaxation_witness`, `Papers.arxiv_2209_03757.exists_diffusion_hpd_hMatrix_witness`, `Papers.arxiv_2209_03757.exists_complex_nonDiagDom_hMatrix_relaxation_witness`, `Papers.arxiv_2209_03757.exists_reducible_hMatrix_relaxation_witness` |

## Formalization Notes

For each of the six statement discrepancies identified in `arXiv:2209.03757`
(`randomized_greedy_rev.tex`), a Lean counterexample on genuine
matrices satisfying all standing hypotheses and the sharp repaired formalization are proved under
standard Lean axioms:

1. **Sign discrepancy in the relaxed Jacobi splitting remainder**
   (`randomized_greedy_rev.tex:355`, `\eqref{JOR_splitting:eq}`, `arXiv:2209.03757`):
   - *Discrepancy*: The splitting $A = D - B$ is written as
     $A = \frac{1}{\omega} D - \left(\left(1 - \frac{1}{\omega}\right) D + B\right)$, whose
     right-hand side evaluates to $(\frac{2}{\omega} - 1) D - B \neq A$ for $\omega \neq 1$ and
     produces iteration matrix $(\omega - 1)I + \omega D^{-1} B$ rather than
     $H_\omega = (1 - \omega)I + \omega D^{-1} B$ (`randomized_greedy_rev.tex:359`). The intended
     remainder is $N_\omega = (\frac{1}{\omega} - 1)D + B$.
   - *Lean counterexample*: [`Papers.arxiv_2209_03757.exists_relaxedJacobi_splitting_typo_counterexample`](Papers/arxiv_2209_03757/JacobiAndMeans.lean)
     takes $A = I_2 \in \mathbb{R}^{2 \times 2}$ and $\omega = \frac{3}{2}$, proving both
     $\frac{1}{\omega}D - ((1 - \frac{1}{\omega})D + B) \neq A$ and mismatch with $H_\omega$.
   - *Repaired formalization*: [`Papers.arxiv_2209_03757.relaxedJacobiN`](Papers/arxiv_2209_03757/Defs.lean) defines
     $N_\omega = (\omega^{-1} - 1)D + B$, while
     [`Papers.arxiv_2209_03757.isMatrixSplitting_relaxedJacobi`](Papers/arxiv_2209_03757/JacobiAndMeans.lean) and
     [`Papers.arxiv_2209_03757.splittingIterMatrix_relaxedJacobi`](Papers/arxiv_2209_03757/JacobiAndMeans.lean) verify
     $A = M_\omega - N_\omega$ and $M_\omega^{-1} N_\omega = H_\omega$.

2. **Change-of-variables orientation discrepancy in symmetric diagonal scaling**
   (`randomized_greedy_rev.tex:531–538`, `arXiv:2209.03757`):
   - *Discrepancy*: For $G = D^{-1/2} A D^{-1/2}$ and right-hand side $D^{-1/2} b$, the text states
     that $Ax = b$ corresponds to $Gy = D^{-1/2} b$ via $x = D^{1/2} y$ and writes
     $\|y^k - y^*\|_G = \|D^{1/2} y^k - D^{1/2} y^*\|_A = \|x^k - x^*\|_A$. Because
     $G y = D^{-1/2} A (D^{-1/2} y)$, equivalence requires $x = D^{-1/2} y$ (i.e. $y = D^{1/2} x$)
     and yields $\|y\|_G = \|D^{-1/2} y\|_A$.
   - *Lean counterexample*: [`Papers.arxiv_2209_03757.exists_diagScaled_change_of_variables_typo_counterexample`](Papers/arxiv_2209_03757/HpdScaling.lean)
     takes $A = \mathrm{diag}(4, 1)$, $b = (4, 1)^T$, $G = I_2$, and $y^* = (2, 1)^T$ solving
     $G y^* = D^{-1/2} b$, showing $A(D^{1/2} y^*) \neq b$ and
     $\|y^*\|_G \neq \|D^{1/2} y^*\|_A$.
   - *Repaired formalization*: [`Papers.arxiv_2209_03757.diagScaled_mulVec_eq_iff`](Papers/arxiv_2209_03757/HpdScaling.lean),
     [`Papers.arxiv_2209_03757.diagScaled_mulVec_diagSqrt_eq_iff`](Papers/arxiv_2209_03757/HpdScaling.lean),
     [`Papers.arxiv_2209_03757.diagScaled_energyNorm_eq`](Papers/arxiv_2209_03757/HpdScaling.lean),
     [`Papers.arxiv_2209_03757.diagScaled_energyNorm_sub_eq`](Papers/arxiv_2209_03757/HpdScaling.lean),
     [`Papers.arxiv_2209_03757.isStandardResidualGreedy_diagScaled_iff`](Papers/arxiv_2209_03757/HpdScaling.lean), and
     [`Papers.arxiv_2209_03757.isRelaxSeq_diagScaled_iff`](Papers/arxiv_2209_03757/HpdScaling.lean) establish the exact
     equivalences under $x = D^{-1/2} y$.

3. **Weight orientation discrepancy in the H-matrix Jacobi contraction corollary**
   (`randomized_greedy_rev.tex:907–911`, `\ref{Jacobi_absolute_conv:cor}`, `arXiv:2209.03757`):
   - *Discrepancy*: For $u > 0$ from Lemma `\ref{vectors_for_H:lem}`(ii) satisfying
     $u^T \langle A \rangle > 0$, the corollary claims
     $\||D^{-1} B|\|_{1,u} < 1$, whereas $u^T \langle A \rangle > 0$ bounds the $u$-weighted column
     sums of $|B D^{-1}|$ (or of $|D^{-1} B|$ under $v_i = |a_{ii}| u_i$).
   - *Lean counterexample*: [`Papers.arxiv_2209_03757.erratum_jacobi_absolute_conv_counterexample`](Papers/arxiv_2209_03757/HMatrixRelaxation.lean)
     uses the irreducible H-matrix $A = \begin{pmatrix} 1 & 1 \\ 3 & 10 \end{pmatrix}$ and the
     constructive witness $u^T = e^T \langle A \rangle^{-1} = (\frac{13}{7}, \frac{2}{7})$, showing
     $\||D^{-1} B|\|_{1,u} = \frac{13}{2} > 1$ and proving $\||D^{-1} B|\|_{1,u'} > 3$ for every
     positive vector $u'$ satisfying $(u')^T \langle A \rangle > 0$.
   - *Repaired formalization*: [`Papers.arxiv_2209_03757.weightedL1OpNorm_rightJacobiIter_lt_one_of_hMatrix`](Papers/arxiv_2209_03757/HMatrixRelaxation.lean)
     and [`Papers.arxiv_2209_03757.weightedL1OpNorm_rightJacobiIter_witness_lt_one_of_hMatrix`](Papers/arxiv_2209_03757/HMatrixRelaxation.lean)
     prove $\||B D^{-1}|\|_{1,u} < 1$ under $u > 0$ and $u^T \langle A \rangle > 0$, while
     [`Papers.arxiv_2209_03757.weightedL1OpNorm_jacobiIter_lt_one_of_hMatrix_diagNorm`](Papers/arxiv_2209_03757/HMatrixRelaxation.lean)
     and [`Papers.arxiv_2209_03757.weightedL1OpNorm_jacobiIter_witness_lt_one_of_hMatrix_diagNorm`](Papers/arxiv_2209_03757/HMatrixRelaxation.lean)
     prove $\||D^{-1} B|\|_{1,v} < 1$ for $v_i = |a_{ii}| u_i$.

4. **Weight hypothesis discrepancy in unrelaxed Gauss–Seidel/Gauss–Southwell in $\|\cdot\|_{1,w}$**
   (`randomized_greedy_rev.tex:916–950`, `\ref{GS_H_conv:thm}`, `arXiv:2209.03757`):
   - *Discrepancy*: The theorem assumes $u^T \langle A \rangle > 0$ with $w_j = u_j / |a_{jj}|$ and
     claims the $u$-weighted column sums of $H = D^{-1} B$ satisfy $\rho_j < 1$ and that
     $\mathbb{E}[\|r^k\|_{1,w}]$ and greedy $\|r^k\|_{1,w}$ contract with rate
     $\alpha = \min_j (p_j / \gamma_j) > 0$. In fact, $\rho_j < 1$ for $H = D^{-1} B$ corresponds
     to $w^T \langle A \rangle > 0$ (with $u_i = |a_{ii}| w_i$), not $u^T \langle A \rangle > 0$.
   - *Lean counterexample*: [`Papers.arxiv_2209_03757.erratum_gs_h_conv_counterexample`](Papers/arxiv_2209_03757/HMatrixRelaxation.lean)
     takes $A = \begin{pmatrix} 1 & 1 \\ 3 & 10 \end{pmatrix}$, $u = (4, 1)^T$ (satisfying
     $u^T \langle A \rangle = (1, 6) > 0$), $b = (0, 10)^T$, $x^0 = (0, 0)^T$,
     $p = (\frac{1}{2}, \frac{1}{2})^T$, and $\beta = (1, 1)^T$, obtaining $\rho_1 = 4 > 1$,
     $\alpha = -\frac{3}{2} < 0$, $\alpha^{\g} = -\frac{3}{5} < 0$, $\|r^0\|_{1,w} = 1$,
     $\mathbb{E}[\|r^1\|_{1,w}] = \frac{5}{2} > 1$, greedy $\|r^1\|_{1,w} = 4 > 1$ with
     $(1 - \alpha^{\g})\|r^0\|_{1,w} = \frac{8}{5} < 4$ (and for $u_0^T = e^T \langle A \rangle^{-1}$,
     $\rho_1 = \frac{13}{2} > 1$).
   - *Repaired formalization*: [`Papers.arxiv_2209_03757.gsHConv_colSum_lt_one`](Papers/arxiv_2209_03757/HMatrixRelaxation.lean),
     [`Papers.arxiv_2209_03757.integral_randRelaxIter_jacobi_weightedL1_vecResidual_le`](Papers/arxiv_2209_03757/HMatrixRelaxation.lean),
     [`Papers.arxiv_2209_03757.gsHConv_rand_rate_bounds`](Papers/arxiv_2209_03757/HMatrixRelaxation.lean),
     [`Papers.arxiv_2209_03757.weightedL1VecNorm_vecResidual_jacobi_le_of_isWeightedPrecondGreedy`](Papers/arxiv_2209_03757/HMatrixRelaxation.lean),
     and [`Papers.arxiv_2209_03757.gsHConv_greedy_rate_bounds`](Papers/arxiv_2209_03757/HMatrixRelaxation.lean) prove the full
     theorem under $w > 0$, $w^T \langle A \rangle > 0$, and $u_i = |a_{ii}| w_i$.

5. **Iteration matrix, greedy weight, and Perron remark discrepancies for $\|\cdot\|_{1,u}$ convergence**
   (`randomized_greedy_rev.tex:958–997`, `\ref{GS_H_conv2:thm}`, `arXiv:2209.03757`):
   - *Discrepancies*: Part (i) defines $\rho_j$ via `\eqref{rhoj_def:eq}` ($H = D^{-1} B$) instead of
     $B D^{-1}$; part (ii) `\eqref{greedy_pick2:eq}` (`randomized_greedy_rev.tex:971`) includes an
     extraneous $1 / |a_{ii}|$ factor; and `randomized_greedy_rev.tex:994–997` attributes
     $u^T \langle A \rangle > 0$ to the left Perron vector $u$ of $|D^{-1} B|$ rather than
     $w_i = u_i / |a_{ii}|$ (or the left Perron vector of $|B D^{-1}|$).
   - *Lean counterexamples*: [`Papers.arxiv_2209_03757.erratum_gs_h_conv2_counterexample`](Papers/arxiv_2209_03757/HMatrixRightJacobi.lean)
     exhibits both $A = \begin{pmatrix} 1 & 1 \\ 3 & 10 \end{pmatrix}$ with $u = (4, 1)^T$
     ($\rho_1 = 4 > 1$, $\alpha = -\frac{3}{2} < 0$) and $A = \mathrm{diag}(1, 10)$,
     $u = (1, 1)^T$, $b = 0$, $x^0 = (2, 1)^T$ (giving $(1 - \alpha_{\opt}) \|r^0\|_{1,u} = 6 < 10 = \|r^1\|_{1,u}$);
     [`Papers.arxiv_2209_03757.exists_leftPerron_jacobiIter_not_vecMul_comparisonMatrix_pos`](Papers/arxiv_2209_03757/HMatrixRightJacobi.lean)
     shows $(u^T \langle A \rangle)_0 < 0$ for the left Perron eigenvector $u$ of $|D^{-1} B|$ on
     $A = \begin{pmatrix} 1 & 1 \\ 3 & 10 \end{pmatrix}$.
   - *Repaired formalization*: [`Papers.arxiv_2209_03757.weightedL1VecNorm_vecResidual_relaxStep_jacobi_le`](Papers/arxiv_2209_03757/HMatrixRightJacobi.lean),
     [`Papers.arxiv_2209_03757.integral_randRelaxIter_jacobi_weightedL1_vecResidual_right_le`](Papers/arxiv_2209_03757/HMatrixRightJacobi.lean),
     [`Papers.arxiv_2209_03757.gsHConv2_rand_rate_bounds`](Papers/arxiv_2209_03757/HMatrixRightJacobi.lean),
     [`Papers.arxiv_2209_03757.weightedL1VecNorm_vecResidual_jacobi_opt_le_of_isWeightedResidualGreedy`](Papers/arxiv_2209_03757/HMatrixRightJacobi.lean),
     [`Papers.arxiv_2209_03757.weightedL1VecNorm_vecResidual_jacobi_greedyResidualSeq_opt_le`](Papers/arxiv_2209_03757/HMatrixRightJacobi.lean),
     [`Papers.arxiv_2209_03757.vecMul_comparisonMatrix_of_vecMul_rightJacobiIter_perron`](Papers/arxiv_2209_03757/HMatrixRightJacobi.lean),
     and [`Papers.arxiv_2209_03757.vecMul_comparisonMatrix_of_vecMul_jacobiIter_perron`](Papers/arxiv_2209_03757/HMatrixRightJacobi.lean).

6. **Range of $\rho_\omega$ and sign of $\epsilon$ in relaxed randomized Gauss–Seidel**
   (`randomized_greedy_rev.tex:1005–1043`, `\ref{relaxed_rGS_conv_th}`, `arXiv:2209.03757`):
   - *Discrepancies*: $\rho_\omega = \omega \rho + |1 - \omega|$ lies in $[0, 1)$ (attaining $0$ when
     $A$ is diagonal and $\omega = 1$), not $(0, 1)$; and part (ii) (`randomized_greedy_rev.tex:1022–1023`)
     prints $1 - \rho_\omega + \epsilon$ instead of $1 - \rho_\omega - \epsilon$ in
     $\gamma_\omega(\epsilon)$ and $\alpha_\omega^{\opt}(\epsilon)$.
   - *Lean counterexample*: [`Papers.arxiv_2209_03757.erratum_relaxed_rGS_conv_th_counterexample`](Papers/arxiv_2209_03757/HMatrixRelaxedRGS.lean)
     takes $A = I_2$, $\omega = 1$ ($\rho_\omega = 0 \notin (0, 1)$), $\epsilon = \frac{1}{2}$,
     $p = (\frac{1}{2}, \frac{1}{2})^T$, $b = 0$, and $x^0 = (1, 0)^T$, proving that for every
     positive weight vector $w_\epsilon$,
     $(1 - \frac{1 - \rho_\omega + \epsilon}{2}) \|r^0\|_{1,w_\epsilon} < \mathbb{E}[\|r^1\|_{1,w_\epsilon}]$.
   - *Repaired formalization*: [`Papers.arxiv_2209_03757.relaxedJacobi_rho_nonneg_and_lt_one`](Papers/arxiv_2209_03757/HMatrixRelaxedRGS.lean),
     [`Papers.arxiv_2209_03757.exists_pos_weightedL1_relaxedJacobi_randRelax_of_isIrreducible`](Papers/arxiv_2209_03757/HMatrixRelaxedRGS.lean),
     and [`Papers.arxiv_2209_03757.exists_pos_weightedL1_relaxedJacobi_randRelax_lt`](Papers/arxiv_2209_03757/HMatrixRelaxedRGS.lean)
     establish $0 \le \rho_\omega < 1$ and the sharp $(1 - \rho_\omega - \epsilon) \min_j p_j$ rate.

# Formalization of `arXiv:2209.14845`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Computation of a new error bound for tensor complementarity problem with P tensor*
- **Author(s)**: R. Deb, A. Dutta, A. K. Das
- **Copyright**: Copyright © 2022 R. Deb, A. Dutta, A. K. Das (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.14845 (`arXiv:2209.14845v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the mathematical definitions, preliminary results, main error bounds, positive-diagonal specializations, bound comparisons, numerical example, and non-diagonal witness of R. Deb, A. Dutta, and A. K. Das, *Computation of a new error bound for tensor complementarity problem with P tensor* (`arXiv:2209.14845v1`), in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

- [`Papers/arxiv_2209_14845.lean`](Papers/arxiv_2209_14845/): Root export module importing all submodules below.
- [`Papers/arxiv_2209_14845/Defs.lean`](Papers/arxiv_2209_14845/Defs.lean): Tensor infinity norm `tensorInfNorm`, positively homogeneous operators `opT` and `opF`, Song–Qi moduli `alphaT` and `alphaF`, residual and global error bound predicates (`IsResidualFunction`, `IsLowerGlobalErrorBound`, `IsUpperGlobalErrorBound`, Definition 2.1), feasibility, strict feasibility, and solvability (`IsFeasibleTCP`, `IsStrictlyFeasibleTCP`, `IsSolvableTCP`, Definition 2.2 / compiled as definition 2.1), strong `P`-tensors (`IsStrongPTensor`, Definition 2.4 / compiled as definition 2.3), positive diagonal tensors (`IsPosDiagTensor`), and the error-bound quantities `akdResidual`, `akdDiscriminant`, `akdLowerBound`, `akdUpperBound`, `zzhLowerBound`, `zzhUpperBound`.
- [`Papers/arxiv_2209_14845/Preliminaries.lean`](Papers/arxiv_2209_14845/Preliminaries.lean): Positive homogeneity, compactness attainment on the unit $\ell_\infty$ sphere, even-order property of `P`-tensors (`IsPTensor.even_order`), operator/modulus bounds (`opF_norm_le_tensorInfNorm_rpow_mul`, `alphaF_le_tensorInfNorm_rpow`, `akdResidual_norm_le_max_mul`), Lemma 2.1 (`isPTensor_iff_alphaT_pos`, `isPTensor_iff_alphaF_pos`, Song–Qi 2015), Corollary 2.1 (`IsStrongPTensor.isPTensor`, `IsStrongPTensor.alphaT_pos`, `IsStrongPTensor.alphaF_pos`), Theorem 2.1 (`tcpSolutionSet_nonempty_and_compact_of_isPTensor`, Bai–Huang–Wang 2016), Theorem 2.2 (`IsStrongPTensor.existsUnique_isTCPSolution`, Bai–Huang–Wang 2016), Theorem 2.3 (`song_qi_solution_bound`, Song–Qi 2015), and Theorem 2.4 (`zheng_zhang_huang_error_bound`, Zheng–Zhang–Huang 2019).
- [`Papers/arxiv_2209_14845/MainResults.lean`](Papers/arxiv_2209_14845/MainResults.lean): Theorem 3.1 (`solution_norm_bounds_of_isPTensor`), Theorem 3.2 (`global_error_bound_of_isPTensor`), Definition 2.1 residual and global error bound instantiation (`akdResidual_self_eq_zero`, `akdResidual_norm_eq_zero_iff`, `isGlobalErrorBound_akdResidual`, `IsStrongPTensor.isGlobalErrorBound_akdResidual`), Theorem 3.3 (`relative_error_bound_of_isPTensor`), Lemma 3.1 (`alphaF_eq_min_diag_rpow`), Theorem 3.4 (`posDiagTensor_error_and_solution_bounds`), Theorem 3.5 (`posDiagTensor_relative_error_bound`), and Subsection 3.1 bound comparisons (`akdUpperBound_le_zzhUpperBound`, `zzhLowerBound_le_akdLowerBound_of_abs_eq_norm`).
- [`Papers/arxiv_2209_14845/NumericalExample.lean`](Papers/arxiv_2209_14845/NumericalExample.lean): Section 3.0.1 numerical example verification (`exampleTensor`, `exampleSol`, `exampleApprox`, `akdDiscriminant_example_eq`, `example_bounds_strict_improvement`), Equation (3.10) maximizer counterexample (`errata_maximizer_index_discrepancy`), and non-diagonal `P`-tensor joint-hypothesis witness (`nonDiagPTensor4_joint_witness`).

## Scope & Notes

- Every definition, lemma, theorem, bound comparison, and numerical verification in `arXiv:2209.14845v1` is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical `PaperLib` tensor complementarity and cubic tensor carriers.
- Standing implicit domain conditions from the paper—even tensor order $m \ge 2$ (so $m - 1 \ge 1$ is odd and the signed $(m - 1)$-th root is globally defined) and positive dimension $n \ge 1$ (so the unit $\ell_\infty$ sphere is nonempty)—are stated explicitly as hypotheses.
- Minor typographical discrepancies in the preprint are documented in [Formalization Notes](#formalization-notes).

## Formalization Notes

1. **Maximizer index in Theorem 3.2 (`arXiv:2209.14845v1`, `main.tex`, Section 3, Theorem 3.2, line 398 vs. Equation (3.10) at line 449)**:
   - *Source text*: The statement of Theorem 3.2 characterizes the index $t$ by
     $$\max_{i \in [n]} \{(u - z)_i (\mathcal{A}(u - z)^{m-1})_i\} = (u - z)_t (\mathcal{A}(u - z)^{m-1})_t,$$
     whereas Equation (3.10) in the proof (line 449) and the subsequent inequality chain (lines 467–471) apply the signed power $^{[1/(m-1)]}$:
     $$\max_{i \in [n]} \{(u - z)_i ((\mathcal{A}(u - z)^{m-1})^{[\frac{1}{m-1}]})_i\} = (u - z)_t ((\mathcal{A}(u - z)^{m-1})^{[\frac{1}{m-1}]})_t.$$
   - *Counterexample & repair*: On the $4$-th order $P$-tensor $\mathcal{A} = \mathrm{diag}(1, 8) \in T_{4,2}$ with $d = (1/2, 1/3)^T$, `errata_maximizer_index_discrepancy` (`Papers/arxiv_2209_14845/NumericalExample.lean`) proves that $d_1 (\mathcal{A} d^3)_1 = 1/16 < 8/81 = d_2 (\mathcal{A} d^3)_2$ (so the un-exponentiated maximum occurs at $t = 2$), whereas $d_2 (F_{\mathcal{A}} d)_2 = 2/9 < 1/4 = d_1 (F_{\mathcal{A}} d)_1$ (so the Equation (3.10) maximum occurs at $t = 1$). In `global_error_bound_of_isPTensor` (and Theorems 3.3, 3.4, and 3.5), $t$ is characterized as maximizing $i \mapsto (u - z)_i (F_{\mathcal{A}}(u - z))_i$, matching Equation (3.10) in the proof.

2. **Intermediate arithmetic values in the Numerical Example (`arXiv:2209.14845v1`, `main.tex`, Section 3.0.1, lines 642–680)**:
   - *Source text*: For $\mathcal{A} \in T_{4,2}$ with $a_{1111} = 1$, $a_{2222} = 8$, exact solution $z = (0, 0.5)^T$, and $u = (0.5, 0.4)^T$:
     - Line 642 prints $u - z = (0.5, 0.4)^T$ instead of $(0.5, -0.1)^T$, line 645 prints $\mathcal{A}(u - z)^3 = (0.125, 0.008)^T$ instead of $(0.125, -0.008)^T$, and line 648 prints $(\mathcal{A}(u - z)^3)^{[1/3]} = (0.5, 0.8)^T$ instead of $(0.5, -0.2)^T$.
     - Line 658 prints $v = (0.5, 0.4)^T$ instead of $v = \min((0.5, 0.4)^T, (1.5, -0.2)^T) = (0.5, -0.2)^T$ (note $\|v\|_\infty = 0.5$ and $t = 1$ with $v_1 = 0.5$ remain unchanged).
     - Line 676 prints $D = (0.5)^2 \cdot (1 + 2)^2 - 4 \cdot 1 \cdot (0.5) = 0.25$ (omitting the square on $v_1 = 0.5$), whereas the exact discriminant is $D = (0.5)^2 (1 + 2)^2 - 4 \cdot 1 \cdot (0.5)^2 = 1.25$.
   - *Counterexample & repair*: In `Papers/arxiv_2209_14845/NumericalExample.lean` (`opF_exampleApprox_sub_sol`, `akdResidual_example`, `akdDiscriminant_example_eq`, and `example_bounds_strict_improvement`), we prove on `exampleTensor`, `exampleSol`, and `exampleApprox` that `opF exampleTensor (exampleApprox - exampleSol) = ![1 / 2, -1 / 5]`, `akdResidual exampleTensor exampleQ exampleSol exampleApprox = ![1 / 2, -1 / 5]`, `akdDiscriminant exampleTensor exampleQ exampleSol exampleApprox 0 = 5 / 4`, and the strict bound-improvement chain
     $$LB = \frac{1}{6} < LB_{\mathrm{AKD}} = \frac{3/2 - \sqrt{5/4}}{2} < \|z - u\|_\infty = \frac{1}{2} < UB_{\mathrm{AKD}} = \frac{3/2 + \sqrt{5/4}}{2} < UB = \frac{3}{2}$$
     holds unconditionally.

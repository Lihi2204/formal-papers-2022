# Formalization of `arXiv:2201.05628`: A Note on the Sassenfeld Criterion and Its Relation to H-Matrices

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Thomas P. Wihler, *A note on the Sassenfeld criterion and its relation to H-matrices* (`arXiv:2201.05628`), built on canonical matrix, Ostrowski comparison matrix, H-matrix, $\ell_\infty$ operator-norm, and stationary splitting theories under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

No mathematical discrepancies were found in the compiled source `paper1.tex` for Thomas P. Wihler, *A note on the Sassenfeld criterion and its relation to H-matrices* (`arXiv:2201.05628`); all theorem statements hold as written.

### Minor Generalizations and Typographical Notes

1. **Proposition 3.2 (`pr:bound`, `paper1.tex` lines 217–223)**:
   - The paper states the inequality $\|\mat I_m - \mat P^{-1} \mat A\|_\infty \le \mu(\mat A, \mat P)$ under the assumption that $\mat A \in \mathbb{C}^{m \times m}$ is non-singular (and subsequently applies it in Corollary 3.3 without assuming $\mat A$ is non-singular). The proof relies only on $\mat P \in \mathcal{H}_m$, so `linfty_opNorm_one_sub_inv_mul_le` omits the unused non-singularity assumption on $\mat A$ and holds over any normed field `K`.
2. **Corollary 3.5 (`eq:delta`, `paper1.tex` lines 305–311)**:
   - The source `paper1.tex` contains a minor LaTeX macro typo at line 306, writing $\mat v \in \mathbb{R}^{m \times m}$ (`\RR`) where a vector $\mat v \in \mathbb{R}^m$ (`\R`) is intended. In Lean, `sassenfeldIndex_le_of_comparisonMatrix_mulVec_ge` takes `v : n → ℝ` (and holds over any normed field `K`), matching the intended statement.
3. **Theorem 4.4 (`thm:main`, `paper1.tex` lines 389–391)**:
   - The paper states $\mathcal{H}_m = \mathcal{S}_m$ for $m \ge 1$; in Lean (`isHMatrix_iff_isSassenfeldMatrix`), the equivalence holds for every finite index type `n` (including empty index types, where both predicates hold vacuously).
4. **Examples 4.6 (`paper1.tex` lines 474–476)**:
   - For a general H-matrix $\mat A$, the unscaled Sassenfeld indices $\mu(\mat A, \diag(\mat A))$ and $\mu(\mat A, \diag(\mat A) + \tril(\mat A))$ can be $\ge 1$, though both splittings converge (via fact (F4) for Jacobi, formalized in `tendsto_iterate_splittingStep_jacobi_of_isHMatrix`, and after positive diagonal right scaling for Gauß–Seidel, formalized in `exists_pos_diagonal_sassenfeldIndex_gaussSeidel_lt_one` and `tendsto_iterate_splittingStep_gaussSeidel_of_isHMatrix`).

## Source & Attribution

- **Title**: *A note on the Sassenfeld criterion and its relation to H-matrices*
- **Author(s)**: Thomas P. Wihler
- **Copyright**: Copyright © 2022 Thomas P. Wihler (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.05628 (`arXiv:2201.05628v2`); arXiv math.NA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Structure

All definitions, propositions, theorems, corollaries, and examples from the compiled paper (`paper1.tex`) are formalized unconditionally under standard Lean axioms inside `namespace Papers.arxiv_2201_05628`:

- [`Papers/arxiv_2201_05628/SassenfeldIndex.lean`](Papers/arxiv_2201_05628/SassenfeldIndex.lean):
  - **Sassenfeld vector & index** (`sassenfeldVec`, `sassenfeldIndex`): $\mat s(\mat A, \mat P) = \mathfrak{M}(\mat P)^{-1} |\mat A - \mat P| \mat e \ge \mat 0$ and $\mu(\mat A, \mat P) = \|\mat s(\mat A, \mat P)\|_\infty$.
  - **Iteration-matrix bound & shifted invertibility**: `linfty_opNorm_one_sub_inv_mul_le` ($\|\mat I - \mat P^{-1} \mat A\|_\infty \le \mu(\mat A, \mat P)$) and `isUnit_add_smul_of_sassenfeldIndex_lt` (invertibility of $\mat A + \tau \mat P$ whenever $|\tau + 1| > \mu(\mat A, \mat P)$).
  - **Iterative estimation & comparison bound**: `sassenfeldIterStep` ($|\diag(\mat P)| \mat s^{(k+1)} = |\off(\mat P)| \mat s^{(k)} + |\mat A - \mat P| \mat e$), monotone upper bounds `sassenfeldIndex_le_norm_iterate_sassenfeldIterStep`, convergence `tendsto_norm_iterate_sassenfeldIterStep` ($\lim_{k \to \infty} \|\mat s^{(k)}\|_\infty = \mu(\mat A, \mat P)$), and comparison estimate `sassenfeldIndex_le_of_comparisonMatrix_mulVec_ge` ($|\mat A - \mat P| \mat e \le \mathfrak{M}(\mat P) \mat v \implies \mu(\mat A, \mat P) \le \|\mat v\|_\infty$).
- [`Papers/arxiv_2201_05628/SassenfeldMatrix.lean`](Papers/arxiv_2201_05628/SassenfeldMatrix.lean):
  - **Sassenfeld matrices & condition number bound**: `IsSassenfeldMatrix` ($\exists \mat P \in \mathcal{H}_m,\ \mu(\mat A, \mat P) < 1$), invertibility `IsSassenfeldMatrix.isUnit`, and `linftyCondNumber_inv_mul_le` ($\kappa_\infty(\mat P^{-1} \mat A) \le \frac{1 + \mu(\mat A, \mat P)}{1 - \mu(\mat A, \mat P)}$).
  - **Main characterization theorem**: `isHMatrix_iff_isSassenfeldMatrix` and `setOf_isHMatrix_eq_setOf_isSassenfeldMatrix` ($\mathcal{H}_m = \mathcal{S}_m$).
  - **Stationary splitting convergence**: `norm_inv_mulVec_sub_iterate_splittingStep_le` ($\|\mat x - \mat x_n\|_\infty \le \mu(\mat A, \mat P)^n \|\mat x - \mat x_0\|_\infty$) and `tendsto_iterate_splittingStep_of_sassenfeldIndex_lt_one`.
- [`Papers/arxiv_2201_05628/SplittingExamples.lean`](Papers/arxiv_2201_05628/SplittingExamples.lean):
  - **Jacobi & Gauß–Seidel specializations**: `sassenfeldIndex_diagPart_le`, `sassenfeldVec_diagPart_apply`, `gaussSeidelPrecond`, `isHMatrix_gaussSeidelPrecond_iff`, `sassenfeldIndex_gaussSeidelPrecond_le`, and `comparisonMatrix_mulVec_sassenfeldVec_gaussSeidel_apply`.
  - **1D finite difference tridiagonal matrix**: `fdmTridiagMatrix`, `fdmTridiagMatrix_isHMatrix`, `sassenfeldIndex_fdmTridiagMatrix_jacobi` ($\mu(\mat A, 2\mat I_m) = 1$ for $m \ge 3$), and `sassenfeldIndex_fdmTridiagMatrix_gaussSeidel` ($\mu(\mat A, \diag(\mat A) + \tril(\mat A)) = 1 - 2^{1-m} < 1$ for $m \ge 1$).
  - **H-matrix splitting convergence**: `tendsto_iterate_splittingStep_jacobi_of_isHMatrix`, `exists_pos_diagonal_sassenfeldIndex_gaussSeidel_lt_one`, and `tendsto_iterate_splittingStep_gaussSeidel_of_isHMatrix`.

## Source-to-Lean Correspondence

| Paper Reference (`paper1.tex`) | Lean Declaration (`Papers.arxiv_2201_05628`) |
|:--- |:--- |
| Section 2, Facts (F1)–(F4) | `Matrix.IsHMatrix.isUnit`, `Matrix.isHMatrix_iff_exists_pos_generalizedRowDiagDom`, `Matrix.isHMatrix_tfae`, `Matrix.IsHMatrix.perronRoot_entrywiseAbs_jacobiIter_lt_one` |
| Section 3, Eq. `(3.3)` & Def. 3.1 | `sassenfeldVec`, `sassenfeldIndex` |
| Section 3, Prop. 3.2 (`pr:bound`) | `linfty_opNorm_one_sub_inv_mul_le` |
| Section 3, Cor. 3.3 (`cor:inv`) | `isUnit_add_smul_of_sassenfeldIndex_lt` |
| Section 3, Eq. `(3.5)` & Prop. 3.4 (`prop:it`) | `sassenfeldIterStep`, `exists_comparisonMatrix_mulVec_ge`, `sassenfeldIterStep_antitone_of_le`, `sassenfeldIndex_le_norm_iterate_sassenfeldIterStep`, `tendsto_norm_iterate_sassenfeldIterStep` |
| Section 3, Cor. 3.5 (`eq:delta`) | `sassenfeldIndex_le_of_comparisonMatrix_mulVec_ge` |
| Section 3, Example 3.6 (Jacobi & FDM) | `sassenfeldIndex_diagPart_le`, `fdmTridiagMatrix`, `sassenfeldIndex_fdmTridiagMatrix_jacobi` |
| Section 3, Example 3.7 (Gauß–Seidel & FDM) | `gaussSeidelPrecond`, `sassenfeldIndex_gaussSeidelPrecond_le`, `sassenfeldIndex_fdmTridiagMatrix_gaussSeidel` |
| Section 4.1, Def. 4.1 (`def:SF`) & Rem. 4.2 | `IsSassenfeldMatrix`, `IsSassenfeldMatrix.isUnit` |
| Section 4.1, Prop. 4.3 (Condition number bound) | `linftyCondNumber_inv_mul_le` |
| Section 4.2, Thm. 4.4 (`thm:main`) | `IsHMatrix.isSassenfeldMatrix`, `IsSassenfeldMatrix.isHMatrix`, `isHMatrix_iff_isSassenfeldMatrix`, `setOf_isHMatrix_eq_setOf_isSassenfeldMatrix` |
| Section 4.3, Prop. 4.5 (Iterative solvers) | `norm_inv_mulVec_sub_iterate_splittingStep_le`, `tendsto_iterate_splittingStep_of_sassenfeldIndex_lt_one` |
| Section 4.3, Examples 4.6 | `tendsto_iterate_splittingStep_jacobi_of_isHMatrix`, `exists_pos_diagonal_sassenfeldIndex_gaussSeidel_lt_one`, `tendsto_iterate_splittingStep_gaussSeidel_of_isHMatrix` |

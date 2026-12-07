# Formalization of `arxiv-2205.05051`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Title:** *Matrix pencils with the numerical range equal to the whole complex plane*  
**Authors:** Vadym Koval and Patryk Pagacz  
**Source:** `numericalRange.tex` (`arXiv:2205.05051v3`)  
**Umbrella module:** `Papers.arxiv_2205_05051` (`Papers/arxiv_2205_05051.lean`)

## Source & Attribution

- **Title**: *Matrix pencils with the numerical range equal to the whole complex plane*
- **Author(s)**: Vadym Koval, Patryk Pagacz
- **Copyright**: Copyright © 2022 Vadym Koval, Patryk Pagacz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.05051 (`arXiv:2205.05051v3`); DOI: https://doi.org/10.1016/j.laa.2022.10.021; arXiv math.NA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Shared Upstream Infrastructure (`PaperLib`)

- `PaperLib.Analysis.Matrix.NumericalRange`: classical matrix numerical range
  `Matrix.numericalRange`, Toeplitz–Hausdorff convexity `Matrix.convex_numericalRange`, and unitary
  invariance.
- `PaperLib.Analysis.Matrix.JointNumericalRange`: nonzero isotropic cones `Matrix.isotropicCone`,
  joint and pair numerical ranges (`Matrix.jointNumericalRange`, `Matrix.pairNumericalRange`,
  `Matrix.hermitianJointNumericalRange`), Cartesian equivalence `Matrix.pairComplexRealLinearEquiv`,
  `Fin 2` Bloch–Hopf ellipsoid line intersection
  (`Matrix.exists_mem_hermitianJointNumericalRange_fin_two_inter_line`), path-connectedness of
  complex isotropic cones (`Matrix.joinedIn_isotropicCone`), and the Au-Yeung–Tsing three-Hermitian
  convexity theorem (`Matrix.convex_hermitianJointNumericalRange_fin_three`) for
  `3 ≤ Fintype.card n`.
- `PaperLib.Analysis.Matrix.SimultaneousCongruence`: complex Finsler's lemma
  (`Matrix.exists_posDef_smul_add_smul_of_isHermitian`), canonical inertia block matrix
  `Matrix.signBlockDiag`, and Thompson's simultaneous $*$-congruence reduction of non-isotropic
  Hermitian pairs (`Matrix.exists_congruence_signBlockDiag_and_diagonal_of_isHermitian`).

## Module Layout (`Papers/arxiv_2205_05051/`)

All declarations live strictly in `namespace Papers.arxiv_2205_05051`.

- `Defs.lean` (Section 1): complex matrix polynomial evaluation `evalMatrixPoly`, numerical ranges
  `matrixPolyNumericalRange` and `pencilNumericalRange`, classical bridge
  `matrixPolyNumericalRange_X_sub_C` ($W(\lambda I - A) = W(A)$), common isotropic vectors
  `IsCommonIsotropicVec` / `HasCommonIsotropicVec`, universal-range implications, congruence and
  reindexing invariance, and `IsSemidefinite` / `IsIndefinite` predicates.
- `LinearPencils.lean` (Section 2):
  - Example 2.1: `ex2x2MatrixA`, `ex2x2MatrixB`,
    `not_hasCommonIsotropicVec_ex2x2`, `pencilNumericalRange_ex2x2_eq_univ`,
    `exists_fin_two_pencilNumericalRange_eq_univ_without_isotropic`.
  - Theorem 2.1: `hasCommonIsotropicVec_iff_zero_mem_jointNumericalRange`,
    `hasCommonIsotropicVec_pair_iff_zero_mem_pairNumericalRange`,
    `pencilNumericalRange_eq_univ_iff_zero_mem_convexHull`
    ($W(A\lambda + B) = \mathbb{C} \iff 0 \in \mathrm{conv}\, W(A, B)$ across all finite
    dimensions).
  - Corollaries 2.1 & 2.2:
    `hasCommonIsotropicVec_of_pencilNumericalRange_eq_univ_of_isHermitian_or`,
    `pencilNumericalRange_eq_univ_iff_hasCommonIsotropicVec_of_isHermitian_or`,
    `hasCommonIsotropicVec_of_range_ofReal_subset_pencilNumericalRange`,
    `hasCommonIsotropicVec_of_pencilNumericalRange_eq_univ_of_isHermitian`,
    `pencilNumericalRange_eq_univ_iff_hasCommonIsotropicVec_of_isHermitian`,
    `pencilNumericalRange_ne_range_ofReal_of_isHermitian`, plus `Fin 3` non-vacuity witnesses
    (`exists_fin_three_one_hermitian_nonvacuity`, `exists_fin_three_two_hermitian_nonvacuity`).
- `DissipativePencils.lean` (Abstract, Section 1, and Section 2, Theorem 2.2 & remarks):
  - Theorem 2.2: `hasCommonIsotropicVec_of_posSemidef_skew_decomp`,
    `hasCommonIsotropicVec_of_posSemidef_add_conjTranspose`,
    `pencilNumericalRange_eq_univ_iff_of_posSemidef_add_conjTranspose`.
  - Sharpness and non-vacuity: `exists_fin_three_not_convex_and_posSemidef_left_without_isotropic`
    and `exists_fin_three_dissipative_hamiltonian_nonvacuity`.
- `HermitianBlockDiag.lean` (Section 3):
  - Signed Thompson reduction to $m \le n$: `hermitianBlockDiag`, `numericalRange_diagonal_ofReal`,
    `numericalRange_diagonal_ofReal_eq_image_Icc_iff`, `signBlockDiag_ne_zero_iff_of_le`,
    `exists_sign_congruence_signBlockDiag_and_hermitianBlockDiag`, and block-diagonal quadratic-form
    characterization helpers.
  - Example 3.1: `bebianoMatrixA`, `bebianoMatrixB`,
    `isHermitian_bebianoMatrixA`, `isHermitian_bebianoMatrixB`,
    `not_hasCommonIsotropicVec_bebiano`, `pencilNumericalRange_bebiano_eq`.
- `HermitianPencils.lean` (Section 3, Theorem 3.1):
  - Five-case Hermitian pencil classification: `improvedLiRodman_case_a`..`improvedLiRodman_case_e`,
    compiling counterexample for the Case (e) $k > 0$ disjunction erratum
    (`erratum_improvedLiRodman_case_e_k_pos_counterexample`), and the unified mutually exclusive
    classification `improvedLiRodman`.
  - Basis-free consequences and witness: `hermitian_pencilNumericalRange_classification`,
    `not_range_ofReal_subset_pencilNumericalRange_of_isHermitian`,
    `hasCommonIsotropicVec_of_range_ofReal_subset_via_classification`, and
    `hermitian_indefinite_nonvacuity_fin_four`.
- `QuadraticPolynomials.lean` (Section 4):
  - Example 4.1: `vadymMatrixA`, `vadymMatrixB`, `vadymMatrixC`, `vadymPoly`,
    `not_hasCommonIsotropicVec_vadym`, `matrixPolyNumericalRange_vadymPoly_eq_univ`,
    `exists_hermitian_quadratic_numericalRange_eq_univ_without_isotropic`.
  - Proposition 4.1 (semidefinite quadratic rigidity):
    `hasCommonIsotropicVec_of_quadratic_isSemidefinite`,
    `quadratic_numericalRange_eq_univ_iff_hasCommonIsotropicVec_of_isSemidefinite`, and
    `quadratic_semidefinite_nonvacuity_fin_three`.

## Formalization Notes

One mathematical statement erratum occurs in Section 3, Theorem 3.1 of
`numericalRange.tex` (`arXiv:2205.05051v3`). It is repairable
(keeping all downstream conclusions valid) and is documented below with a compiling Lean
counterexample and sharp repaired theorem in `Papers/arxiv_2205_05051/HermitianPencils.lean`.

### Spurious $k > 0$ Disjunction in Theorem 3.1(e)

- **Source location**: `numericalRange.tex` (`arXiv:2205.05051v3`),
  Section 3, Theorem 3.1(e), line 304, and Proof Case 1, line 315.
- **Mathematical issue and counterexample**: Theorem 3.1(e) considers
  $P(\lambda) = A\lambda - B$ with $A = I_n \oplus (-I_m) \oplus 0_k$ ($n \ge m$, $A \neq 0$) and
  $B = B_1 \oplus B_2 \oplus B_3 = \mathrm{diag}(a_1, \dots, a_n, b_1, \dots, b_m, c_1, \dots, c_k)$
  such that $A$ and $B$ are both indefinite without a common nonzero isotropic vector, with
  $W(B_1) = [\alpha_1, \beta_1]$ and $W(B_2) = [\alpha_2, \beta_2]$. Line 304 asserts:
  > *"If $k > 0$ or $\alpha_1 + \alpha_2 > 0$, then $\alpha = -\alpha_2$, $\beta = \alpha_1$.
  > Otherwise, $\alpha = \beta_1$, $\beta = -\beta_2$."*

  In Proof Case 1 ($k \neq 0$, line 315), the proof writes *"We may assume that $c_1 > 0$ as all
  $c_i$ must have the same sign"*, which cannot be assumed without loss of generality once $n \ge m$
  is fixed (when $n > m$, negating $(A, B)$ reverses $n \ge m$, while negating $B$ alone negates
  $W(A\lambda - B)$ and interchanges $(-\alpha_2, \alpha_1)$ with $(\beta_1, -\beta_2)$).

  For $(n, m, k) = (2, 1, 1)$ (so $n = 2 > 1 = m$, $k = 1 > 0$, $A \neq 0$), $a = (1, 1)$,
  $b = (-3)$, and $c = (-1)$:
  - $A = \mathrm{diag}(1, 1, -1, 0)$ and $B = \mathrm{diag}(1, 1, -3, -1)$ are both indefinite
    Hermitian matrices;
  - if $\langle v, A v \rangle = |v_1|^2 + |v_2|^2 - |v_3|^2 = 0$, then
    $\langle v, B v \rangle = -2|v_3|^2 - |v_4|^2 = 0$, forcing $v = 0$, so $A$ and $B$ have no
    common nonzero isotropic vector;
  - $W(B_1) = [1, 1]$ ($\alpha_1 = \beta_1 = 1$) and $W(B_2) = [-3, -3]$ ($\alpha_2 = \beta_2 = -3$).

  Because $k = 1 > 0$, the literal condition $k > 0 \lor \alpha_1 + \alpha_2 > 0$ holds, so line
  304 assigns $\alpha = -\alpha_2 = 3$ and $\beta = \alpha_1 = 1$, which violates $\alpha < \beta$
  ($3 \not< 1$) and yields $\mathbb{R} \setminus (3, 1) = \mathbb{R}$, whereas the actual numerical
  range is $W(A\lambda - B) = \mathbb{R} \setminus (1, 3) = \mathbb{R} \setminus (\beta_1, -\beta_2)$.
- **Compiling Lean disproof (standard Lean axioms)**:
  `Papers.arxiv_2205_05051.erratum_improvedLiRodman_case_e_k_pos_counterexample` in
  `Papers/arxiv_2205_05051/HermitianPencils.lean`.
- **Sharp repair**: Remove the $k > 0 \lor$ disjunct and branch solely on $0 < \alpha_1 + \alpha_2$:
  set $(\alpha, \beta) = (-\alpha_2, \alpha_1)$ when $0 < \alpha_1 + \alpha_2$, and
  $(\alpha, \beta) = (\beta_1, -\beta_2)$ otherwise
  (`Papers.arxiv_2205_05051.improvedLiRodman_case_e` and
  `Papers.arxiv_2205_05051.improvedLiRodman`). When $k > 0$ and $B_3 > 0$, absence of a common
  isotropic vector automatically forces $0 < \alpha_1 + \alpha_2$; when $k > 0$ and $B_3 < 0$, it
  forces $\beta_1 + \beta_2 < 0$ (hence $\neg(0 < \alpha_1 + \alpha_2)$), giving $\beta_1 < -\beta_2$
  and $W(A\lambda - B) = \mathbb{R} \setminus (\beta_1, -\beta_2)$.

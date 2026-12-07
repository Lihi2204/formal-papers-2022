# Matrices Similar to Centrosymmetric Matrices (`arXiv:2210.04594v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Benjamín A. Itzá-Ortiz and Rubén A. Martínez-Avendaño, *Matrices similar to centrosymmetric matrices* (`arXiv:2210.04594v1`).

## Formalization Notes

All findings below refer strictly to the compiled LaTeX source `main.tex` (`arXiv:2210.04594v1`, published as Benjamín A. Itzá-Ortiz and Rubén A. Martínez-Avendaño, *Matrices similar to centrosymmetric matrices*, *J. Korean Math. Soc.* **59** (2022), no. 5, 997–1013).

### 1. Even-dimension second factor in 

- **Source location**: `main.tex`, line 1578 (even-dimension item of , Section 3 , `arXiv:2210.04594v1`).
- **Note**: For `n + 1` even (`n ≥ 3` odd), the second factor in the determinant factorization of `A^±` has `(m + 1) × (m + 1)` dimension with `m = (n - 1) / 2` (so `(n + 1) / 2 = m + 1`). In its last row, the subdiagonal entry at position `(m, m - 1)` is printed as `r_{\frac{n+1}{2}}`, whereas the superdiagonal entry `(m - 1, m)` is `r_{\frac{n+1}{2}-1}` and the direct evaluation of `A - B J` gives the symmetric entry `r_{\frac{n+1}{2}-1}` in both `(m - 1, m)` and `(m, m - 1)`.
- **Counterexample (`Papers/arxiv_2210_04594/TridiagonalApplications.lean`)**: `Papers.arxiv_2210_04594.corApm_even_printed_counterexample` proves that over any nontrivial commutative ring `K` (in particular `ℂ`, `ℝ`, `ℚ`, or `ℤ`), for `n = 3` (`4 × 4` matrices), `t = 0`, `ε ^ 2 = 1` (covering both `A^+` and `A^-`), and `r = ![0, 1, 2, 1]`, the symmetry hypothesis `r 1 = r 3` holds and `(cyclicTridiag 3 0 ε r).det = 1`, whereas the printed product with subdiagonal entry `r 2 = 2` equals `2 ≠ 1`.
- **Formalized statement**: `Papers.arxiv_2210_04594.det_cyclicTridiag_even` (`Papers/arxiv_2210_04594/TridiagonalApplications.lean`) proves the exact factorization over an arbitrary commutative ring `K` with subdiagonal entry `r ⟨i.1 + 1, _⟩` (giving `r_{\frac{n+1}{2}-1}` in the bottom-left subdiagonal slot), and `Papers.arxiv_2210_04594.corApm_even_printed_counterexample` confirms that the repaired product equals `1 = (cyclicTridiag 3 0 ε r).det`.

### 2. Solution-count remark in the `6 × 6` Toeplitz example

- **Source location**: `main.tex`, line 443 (closing remark of the `6 × 6` Toeplitz example in Section 1 , `arXiv:2210.04594v1`).
- **Note**: The remark asserts that when `α = ± √(35 / 3)` (equivalently `9 * α ^ 2 = 105`), "the only two solutions to the matrix equation `C = X B X` do not satisfy `X A = D X`". While it is true that no solution to `C = X B X` satisfies `X A = D X`, the equation `C = X B X` actually has infinitely many solutions rather than only two: for `9 * α ^ 2 = 105`, the `3 × 3` matrices `B` and `C` each have rank `2` with left and right kernels spanned by `v = (1, -2, 1)ᵀ`, so adding any complex scalar multiple `t • (v * vᵀ)` to a solution leaves `X * B * X` unchanged.
- **Counterexample (`Papers/arxiv_2210_04594/ToeplitzExamples.lean`)**: `Papers.arxiv_2210_04594.toeplitzLinear_six_sq_eq_105_solutions_erratum` exhibits explicit pairwise distinct `3 × 3` complex matrices `X_base + 0 • Z`, `X_base + 1 • Z`, and `X_base + 2 • Z` all solving `C = X * B * X`, and proves `Set.Infinite { X : Matrix (Fin 3) (Fin 3) ℂ | C = X * B * X }`.
- **Formalized statement**: `Papers.arxiv_2210_04594.toeplitzLinear_six_sq_eq_105_solutions_erratum` classifies the full solution set as two parallel complex affine lines `s • X_base + t • Z` (`s ∈ {1, -1}`, `t : ℂ`), and `Papers.arxiv_2210_04594.toeplitzLinear_six_sq_eq_105_no_intertwine` (`Papers/arxiv_2210_04594/ToeplitzExamples.lean`) proves that no solution in either line satisfies `X * A = D * X`.

### Formalization Notes

- **Typographical slip in the rank-reduction proof**: In `main.tex`, line 544 prints `$C = XDX$` where `$C = XBX$` is meant (which is formalized cleanly in `Papers/arxiv_2210_04594/RankReduction.lean`).
- **Unitary dilation remark (`line 993`)**: The remark states that if the rows of `X` are orthonormal, then `X_hat` can be chosen unitary. Because an `(n - s) × s` matrix with orthonormal rows satisfies `n - s ≤ s` (equivalently `n ≤ 2 * s`), this condition holds automatically in the `n / 2 ≤ s` regime (`Papers.arxiv_2210_04594.exists_unitary_isCentrosymmetric_dilation_of_orthonormal_rows`), while the dual `s ≤ n - s` regime corresponds to orthonormal columns (`Papers.arxiv_2210_04594.exists_unitary_isCentrosymmetric_dilation_of_orthonormal_cols`), both formalized in `Papers/arxiv_2210_04594/RankReduction.lean`.

## Source & Attribution

- **Title**: Matrices similar to centrosymmetric matrices
- **Authors**: Benjamín A. Itzá-Ortiz, Rubén A. Martínez-Avendaño
- **Copyright Notice**: Copyright © 2022 Benjamín A. Itzá-Ortiz and Rubén A. Martínez-Avendaño (retained by the authors under the source license)
- **Source**: [arXiv:2210.04594](https://arxiv.org/abs/2210.04594) (`arXiv:2210.04594v1`); published in *J. Korean Math. Soc.* **59** (2022), no. 5, 997–1013, DOI: `10.4134/JKMS.j220108` (`main.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); full legal code at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided without warranties of any kind, as set out in Section 5 of the CC BY 4.0 license ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2210_04594.lean`, the modules under `Papers/arxiv_2210_04594/`, and `README.md`) is an AI-generated adaptation translated and formalized from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

- **Scope**: Formalizes every definition, lemma, proposition, theorem, corollary, example, and mathematical remark in the compiled LaTeX body of `arXiv:2210.04594v1` (`main.tex`, Sections 1–3) strictly inside `namespace Papers.arxiv_2210_04594`. Two compiled statement discrepancies are documented in [Formalization Notes](#formalization-notes) with compiling counterexamples and proved repairs.
- **Axioms**: Every theorem in this formalization and its supporting `PaperLib` modules is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external axioms, and zero open-conjecture hypotheses.
- **Natural generalizations**:
  - Centrosymmetry, block characterizations, Aitken determinant factorizations, Theorem 1.3, and Theorem 2.2 / Theorem 2.4 hold over arbitrary commutative rings `[CommRing K]` (without assuming field structure or `char ≠ 2`).
  - Rank reduction and full-rank dilations (`RankReduction.lean`) hold for all `s ≤ n` (including `r = 0`, `s = 0`, `s = n`, `r = s`, and `r = n - s`), and the complex unitary dilation remark is proved for both orthonormal rows (`n ≤ 2 * s`) and orthonormal columns (`s ≤ n - s`, `n ≤ 2 * (n - s)`).
  - Section 3 determinant factorizations (`TridiagonalApplications.lean`) hold over any commutative ring `K` and any `ε : K` with `ε ^ 2 = 1` (covering `A^+` at `ε = 1` and `A^-` at `ε = -1`), with `Papers.arxiv_2210_04594.det_cyclicTridiag_even` proving the repaired even-dimension identity.

## Module Structure & Source Mapping

- **Umbrella module**: [`Papers/arxiv_2210_04594.lean`](Papers/arxiv_2210_04594/) (`'Papers.arxiv_2210_04594'`).
- **Reusable centrosymmetric matrix infrastructure**: `PaperLib.LinearAlgebra.Matrix.Centrosymmetric` (`Matrix.IsCentrosymmetric`, `Matrix.reversal` commutation laws, even/odd block characterizations , and characteristic-free Aitken determinant factorizations ).

| Module | Source section (`main.tex`) | Key Lean declarations |
|:--- |:--- |:--- |
| [`Similarity.lean`](Papers/arxiv_2210_04594/Similarity.lean) | Section 1 (, , , lines 137–348) | `Papers.arxiv_2210_04594.IsCentrosymmetric`, `Papers.arxiv_2210_04594.reversalMatrix`, `Papers.arxiv_2210_04594.isCentrosymmetric_iff_comm_reversal`, `Papers.arxiv_2210_04594.char_centrosymmetric_evenBlockMatrix_iff`, `Papers.arxiv_2210_04594.char_centrosymmetric_even_iff`, `Papers.arxiv_2210_04594.char_centrosymmetric_oddBlockMatrix_iff`, `Papers.arxiv_2210_04594.char_centrosymmetric_odd_iff`, `Papers.arxiv_2210_04594.isCentrosymmetric_conj_evenBlockMatrix`, `Papers.arxiv_2210_04594.isCentrosymmetric_conj_oddBlockMatrix`, `Papers.arxiv_2210_04594.exists_isConj_isCentrosymmetric_even`, `Papers.arxiv_2210_04594.exists_isConj_isCentrosymmetric_odd`, `Papers.arxiv_2210_04594.isCentrosymmetric_unitary_conj_evenBlockMatrix`, `Papers.arxiv_2210_04594.isCentrosymmetric_unitary_conj_oddBlockMatrix`, `Papers.arxiv_2210_04594.fin_two_non_necessity_witness`, `Papers.arxiv_2210_04594.exists_isConj_isCentrosymmetric_fin_two_complex_iff` |
| [`ToeplitzExamples.lean`](Papers/arxiv_2210_04594/ToeplitzExamples.lean) | Section 1 (Examples 1.4–1.5 & `2 × 2` remark, lines 350–447) | `Papers.arxiv_2210_04594.toeplitzLinear`, `Papers.arxiv_2210_04594.toeplitzLinear_four_similar_of_sq_ne_five`, `Papers.arxiv_2210_04594.toeplitzLinear_four_sq_eq_five_solutions`, `Papers.arxiv_2210_04594.toeplitzLinear_six_similar_of_nine_sq_ne`, `Papers.arxiv_2210_04594.toeplitzLinear_six_sq_eq_105_no_intertwine`, `Papers.arxiv_2210_04594.toeplitzLinear_six_sq_eq_105_solutions_erratum`, `Papers.arxiv_2210_04594.toeplitzLinear_two_block_eq_iff`, `Papers.arxiv_2210_04594.toeplitzLinear_two_similar_iff` |
| [`RankReduction.lean`](Papers/arxiv_2210_04594/RankReduction.lean) | Section 1 (Theorems 1.6–1.7 & unitary remark, lines 453–994) | `Papers.arxiv_2210_04594.exists_isConj_fromBlocks_isCentrosymmetric_of_rank`, `Papers.arxiv_2210_04594.exists_isConj_isCentrosymmetric_dilation_of_rank`, `Papers.arxiv_2210_04594.exists_unitary_isCentrosymmetric_dilation_of_orthonormal_rows`, `Papers.arxiv_2210_04594.exists_unitary_isCentrosymmetric_dilation_of_orthonormal_cols` |
| [`RiccatiFactorization.lean`](Papers/arxiv_2210_04594/RiccatiFactorization.lean) | Section 2 (, lines 998–1233) | `Papers.arxiv_2210_04594.det_centrosymmetric_evenBlockMatrix`, `Papers.arxiv_2210_04594.det_centrosymmetric_oddBlockMatrix`, `Papers.arxiv_2210_04594.det_fromBlocks_of_riccati_left`, `Papers.arxiv_2210_04594.det_eq_of_reindex_fromBlocks_of_riccati_left`, `Papers.arxiv_2210_04594.eq_zero_of_isCentrosymmetric_of_mul_self_eq_zero`, `Papers.arxiv_2210_04594.riccati_not_similar_centrosymmetric_witness`, `Papers.arxiv_2210_04594.det_fromBlocks_of_riccati_right`, `Papers.arxiv_2210_04594.det_eq_of_reindex_fromBlocks_of_riccati_right`, `Papers.arxiv_2210_04594.riccati_right_of_riccati_left_isUnit`, `Papers.arxiv_2210_04594.det_riccati_factors_eq_of_isUnit`, `Papers.arxiv_2210_04594.riccati_non_inverse_witness`, `Papers.arxiv_2210_04594.det_fromBlocks_eq_zero_of_riccati_system`, `Papers.arxiv_2210_04594.det_eq_zero_of_reindex_fromBlocks_of_riccati_system` |
| [`TridiagonalApplications.lean`](Papers/arxiv_2210_04594/TridiagonalApplications.lean) | Section 3 (, , , lines 1346–1800) | `Papers.arxiv_2210_04594.tridiag`, `Papers.arxiv_2210_04594.cyclicTridiag`, `Papers.arxiv_2210_04594.signedCycleShift`, `Papers.arxiv_2210_04594.shiftedCyclicTridiag`, `Papers.arxiv_2210_04594.signedCycleShift_mul_cyclicTridiag_mul_transpose`, `Papers.arxiv_2210_04594.isCentrosymmetric_shiftedCyclicTridiag`, `Papers.arxiv_2210_04594.det_cyclicTridiag_odd`, `Papers.arxiv_2210_04594.det_cyclicTridiag_three`, `Papers.arxiv_2210_04594.det_cyclicTridiag_even`, `Papers.arxiv_2210_04594.corApm_even_printed_counterexample`, `Papers.arxiv_2210_04594.borderTridiag`, `Papers.arxiv_2210_04594.isCentrosymmetric_borderTridiag`, `Papers.arxiv_2210_04594.det_borderTridiag_odd`, `Papers.arxiv_2210_04594.det_borderTridiag_three`, `Papers.arxiv_2210_04594.det_borderTridiag_even` |

## Verification

```bash
lake build --no-ansi -q PaperLib.LinearAlgebra.Matrix.Centrosymmetric 'Papers.arxiv_2210_04594'
lake exe runLinter --no-build PaperLib.LinearAlgebra.Matrix.Centrosymmetric 'Papers.arxiv_2210_04594'
lake env .lake/build/bin/module-system PaperLib.LinearAlgebra.Matrix.Centrosymmetric 'Papers.arxiv_2210_04594'
```

# Divisible Linear Rank Metric Codes (`arXiv:2211.08180`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record discrepancies between the compiled LaTeX source
`main.tex` (`arXiv:2211.08180v2`) and the formalized statements in
`Papers/arxiv_2211_08180/`.

1. **Theorem 2.2 (`main.tex:214-224`,
   restating Storme and Sziklai, *J. Algebraic Combin.* 14(3), 2001, Theorem 9 and Corollary 10)**
   - **Printed direction bound (`main.tex:217`)**: The inequality is printed as
     `|D| ≤ ((q + 3) / 2) q^{n - 2} + q^{n - 3} + ⋯ + q^2 + q`, omitting the trailing `+ 1`
     term and using `≤` rather than the strict Rédei-type bound of Storme and Sziklai (2001,
     Theorem 9):
     `2 * |D| < (q + 3) * q^{n - 2} + 2 * ∑_{i < n - 2} q^i` (with `2 ≤ n`).
     At `n = 2, q = 3` (`Fin 2 → ZMod 3`), the parabola `S = {(x, x^2) | x ∈ 𝔽_3}` has
     `|S| = 3 = 3^{2 - 1}` and `|D| = 3`, satisfying `2 * |D| ≤ (3 + 3) * 3^0` (`6 ≤ 6`), yet the
     secant-direction line `[1 : 0]` meets `S` in `1` point (`3 ∤ 1`) and `S` is not an
     `𝔽_3`-affine subspace (`Papers.arxiv_2211_08180.errata_thm22_bound_counterexample` in
     `Papers/arxiv_2211_08180/Section2Prelims.lean`; see also
     `Projectivization.exists_not_affineSubspace_at_threshold_fin_three_zmod_three` in
     `PaperLib/LinearAlgebra/LinearSet/StormeSziklai.lean` for boundary sharpness at `n = 3`,
     `q = 3`).
   - **Subfield of linearity (`main.tex:223`)**: The conclusion states that `S` is `𝔽_{q^e}`-linear
     rather than `𝔽_{p^e}`-linear (where `q = p^h`). Over `𝔽_9` (`p = 3, h = 2, n = 2`), the
     Frobenius graph `S = {(x, x^3) | x ∈ 𝔽_9}` has `|S| = 9`, `|D| ≤ 4 < 6`, and maximal
     prime-power multiplicity exponent `e = 1` (`1 ∣ 2`), so `S` is `𝔽_3`-linear (`𝔽_{p^1}`) but
     not `𝔽_9`-linear (`𝔽_{q^1}`), as verified by
     `Papers.arxiv_2211_08180.errata_thm22_subfield_counterexample`.
   - **Positivity and `2 < p^e` (`main.tex:221-223`)**: In `(ii)`, each line-multiplicity
     exponent `e_l` must satisfy `1 ≤ e_l` (with `e` taken as the maximal prime-power exponent `≥ 1`
     dividing all secant-direction line intersections; if `e_l = 0` were allowed, `p^0 = 1`
     divides every intersection size vacuously, as recorded in
     `Papers.arxiv_2211_08180.errata_thm22_gcd_counterexample`). Moreover, Storme and Sziklai
     (2001, Corollary 10) require `2 < p^e` for `𝔽_{p^e}`-affine linearity
     (`Projectivization.exists_not_affineSubspace_char_two_fin_three` in
     `PaperLib/LinearAlgebra/LinearSet/StormeSziklai.lean`).
   - **Formalization repair**: `Papers.arxiv_2211_08180.higher_dim_direction_theorem` in
     `Papers/arxiv_2211_08180/Section2Prelims.lean` formalizes the repaired Storme–Sziklai
     statement matching `PaperLib.LinearAlgebra.LinearSet.StormeSziklai`.

2. **Corollary 5.2 (`main.tex:741-747`)**
   - **Missing divisibility hypothesis (`main.tex:742`)**: The statement assumes positive integers
     `t, g, e, ℓ` with `e < t`, `g * e ≤ ℓ * t`, and `e ∤ t * ℓ`, omitting the divisibility
     condition `t ∣ g * e` needed in its proof (`main.tex:746`) when applying Proposition 5.1
     (`main.tex:725`), where `S_2 ⊆ 𝔽_{q^{tℓ}}` is an `𝔽_{q^t}`-subspace
     of `𝔽_q`-dimension `g * e`.
   - **Counterexample (`Papers.arxiv_2211_08180.errata_cor52_counterexample` in
     `Papers/arxiv_2211_08180/NegativeAnswers.lean`)**: For `(t, g, e, ℓ) = (3, 1, 2, 1)` over
     `𝔽_2` (`E = GaloisField 2 3`, length `e + g * e = 4`), all printed constraints hold
     (`2 < 3`, `2 ≤ 3`, `2 ∤ 3`), yet **no** `2`-dimensional non-degenerate `2`-divisible vector
     rank metric code exists in `𝔽_8^4` (since `9 * (2^2 - 1) = 27 ≠ 2^4 - 1 = 15`).
   - **Formalization repair**: `Papers.arxiv_2211_08180.exists_nondegenerate_divisible_vectorCode_not_arising`
     adds `htdvd : t ∣ g * e` and constructs the required code for all valid parameter tuples,
     with non-vacuity verified in `Papers.arxiv_2211_08180.cor52_witness_3_3_2_3` at
     `(t, g, e, ℓ) = (3, 3, 2, 3)` over `𝔽_2`.

## Source & Attribution

- **Title**: *Divisible Linear Rank Metric Codes*
- **Author(s)**: Olga Polverino, Paolo Santonastaso, John Sheekey, Ferdinando Zullo
- **Copyright**: Copyright © 2022–2023 Olga Polverino, Paolo Santonastaso, John Sheekey, Ferdinando Zullo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.08180 (`arXiv:2211.08180v2`); DOI: https://doi.org/10.1109/tit.2023.3241780; IEEE Transactions on Information Theory
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers every compiled definition, construction, lemma, proposition, theorem, corollary, and remark in `main.tex` up to `\end{document}` (lines 1–795; uncompiled draft material in lines 796–853 after `\end{document}` is excluded), together with Question 1.1 (`Papers.arxiv_2211_08180.QuestionOneOne`) and Open Problem 6.2 (`Papers.arxiv_2211_08180.OpenQuestionSixTwo`; Open Problems 6.1 and 6.3 are open-ended survey prompts documented in `Papers/arxiv_2211_08180/NegativeAnswers.lean`).

- **Theorem 4.11 generalization**: `nonSquare_linPoly_eDivisible_frobPow` proves Theorem 4.11 for all finite fields `F` (including `|F| = 2`, since `2 ≤ e` yields `2 < |F|^e`), with `nonSquare_linPoly_eDivisible_frobPow_gt_two` also provided for the `2 < |F|` specialization matching the printed statement.

## Module Map

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| [`Papers.arxiv_2211_08180`](Papers/arxiv_2211_08180/) | Root export | Re-exports all 9 modules below |
| [`Defs.lean`](Papers/arxiv_2211_08180/Defs.lean) | Sec. 1, Sec. 3.1 | `AreEquivMatrixCodes`, `IsDivisibleMatrixCode`, `embedMatrixCode`, `alternatingMatrixCode`, `leftIdealizer`, `IsFqMLinearMatrixCode`, `QuestionOneOne`, `blockDiagRepeatCode`, `leftIdealizer_blockDiagRepeatCode` |
| [`Section2Prelims.lean`](Papers/arxiv_2211_08180/Section2Prelims.lean) | Sec. 2.1–2.2 | `univariate_direction_theorem` (Thm. 2.1), `higher_dim_direction_theorem` (Thm. 2.2), `errata_thm22_*`, `finrank_inf_traceDual_orthogonal` (Prop. 2.3) |
| [`ModelsAndSystems.lean`](Papers/arxiv_2211_08180/ModelsAndSystems.lean) | Sec. 3.2–3.3 | `vectorRankDist`, `IsDivisibleVectorCode`, `basisCoordMatrix_smul`, `isFqMLinearMatrixCode_map_basisCoordMatrix`, `exists_equiv_preimage_basisCoordMatrix_submodule` (Prop. 3.2), `linPolyRank`, `exists_equiv_linPoly_submodule` (Rem. 3.3), `evalBasisEquiv` |
| [`VectorIsometries.lean`](Papers/arxiv_2211_08180/VectorIsometries.lean) | Sec. 3.4 (part 1) | `IsVectorRankIsometry`, `berger_isometry_classification`, `AreEquivVectorCodes`, `IsNondegenerateVectorCode` |
| [`Systems.lean`](Papers/arxiv_2211_08180/Systems.lean) | Sec. 3.4 (part 2) | `qSystemMinDist`, `IsQSystem`, `AreEquivQSystems`, `randrianarisoa_weight_formula`, `randrianarisoa_system_correspondence` (Thm. 3.6), `codeEquivClassEquivSystemEquivClass`, `hammingNorm_repeat` |
| [`SquareCase.lean`](Papers/arxiv_2211_08180/SquareCase.lean) | Sec. 4.1 | `prop_case2` (Prop. 4.1), `square_linPoly_eDivisible_frobPow` (Thm. 4.2), `linPolyCentralizer` (Rem. 4.3), `square_matrixCode_divisible_iff_arisesFromExtension{_direct}` (Cor. 4.4) |
| [`NonSquarePrelims.lean`](Papers/arxiv_2211_08180/NonSquarePrelims.lean) | Sec. 4.2 (prelims) | `mvLinPolyRank`, `mvEvalBasisEquiv` (Prop. 4.5), `exists_submodule_disjoint_of_mul_le` (Lem. 4.6), `exists_linearIndependent_subfamily_disjoint_kernel` (Thm. 4.7), `iInf_ker_eq_bot_iff_isNondegenerateVectorCode` (Rem. 4.8), `areEquivMvLinPolyCodes_iff_areEquivMatrixCodes_linear` (Rem. 4.9), `mvLinPoly_canonical_form` (Cor. 4.10) |
| [`NonSquareCase.lean`](Papers/arxiv_2211_08180/NonSquareCase.lean) | Sec. 4.2 (main) | `nonSquare_linPoly_eDivisible_frobPow` (Thm. 4.11), `nonSquare_matrixCode_divisible_iff_arisesFromExtension{_direct}` (Cor. 4.12) |
| [`NegativeAnswers.lean`](Papers/arxiv_2211_08180/NegativeAnswers.lean) | Sec. 5–6 | `prodSubmodule`, `no2dim_line_weight_mem` (Prop. 5.1), `errata_cor52_counterexample`, `exists_nondegenerate_divisible_vectorCode_not_arising` (Cor. 5.2), `cor52_witness_3_3_2_3`, `cor52_not_questionOneOne_3_3_2_3`, `OpenQuestionSixTwo` |

## Reusable Canonical Upstream Dependencies

- `PaperLib.LinearAlgebra.LinearSet.StormeSziklai`: Affine-line multiplicity predicates, the two atomic Storme–Sziklai (2001) megatheorems (`Projectivization.storme_sziklai_line_multiplicity`, `Projectivization.storme_sziklai_subfield_affineSubspace`), submodule/extension corollaries, planar base case, and threshold/char-2 sharpness counterexamples.
- `PaperLib.InformationTheory.Coding.Gabidulin`: `RankMetric.rankDist`, `RankMetric.minRankDist`, `RankMetric.vectorRankWeight`, `RankMetric.basisCoordMatrixLinearEquiv`.
- `PaperLib.FieldTheory.Finite.{SubfieldLattice,LinearizedPolynomial}`, `PaperLib.FieldTheory.FiniteDirection.Theorem`, `PaperLib.LinearAlgebra.LinearSet.{Basic,BlockingSet,TraceDuality,MinimumSize}`, `PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount`, and `TauCeti.InformationTheory.Coding.{Basic,Matrix}`.

# Formalization of `arxiv-2212.11712` — *Scalar product and distance in barycentric coordinates*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of:

> Vladimir Zolotov, *Scalar product and distance in barycentric coordinates*, arXiv:2212.11712v2 (`math.MG`, submitted 2022-12-22, updated 2022-12-28), `BaryProduct.tex`.

**Umbrella Target**: `Papers.arxiv_2212_11712` ([`Papers/arxiv_2212_11712.lean`](Papers/arxiv_2212_11712/))  
**Namespace**: All declarations live strictly inside `namespace Papers.arxiv_2212_11712`.

## Formalization Notes

This section documents the verified statement discrepancy in Section 6.3 (Equation (6.1), lines 409–414), the accompanying Lean counterexample (`FourPointStar`) and disproof (`not_sec63_literal_unsquared_iff`), the squared-distance repair (`isometry_euclideanSpace_iff_negType_sqDist`), and the Section 5 nonnegativity hypothesis mismatch between Lemmas 7 and 9 and the proof of Theorem 1.

Source: Vladimir Zolotov, *Scalar product and distance in barycentric coordinates* (`arXiv:2212.11712v2`, `math.MG`, submitted 2022-12-22, updated 2022-12-28; compiled source `BaryProduct.tex`).

### 1. Section 6.3 (Equation (6.1), lines 409–414): Unsquared vs. Squared Distance Matrix

- **Source location**: `BaryProduct.tex`, Section 6.3 ("Negative type inequalities and embeddability in Euclidean spaces"), lines 409–414 (`arXiv:2212.11712v2`, submitted 2022-12-22, updated 2022-12-28).
- **Note**: Lines 409–410 define the distance matrix of a finite metric space $Y = \{y_1, \dots, y_n\}$ as $D^Y_{i,j} = d(y_i, y_j)$ (unsquared, in contrast to $D_{ij} = \|x_i - x_j\|^2$ in Sections 2 and 5 and $D^Y_{i,j} = d^2(y_i, y_j)$ in Section 6.4, line 428) and state that $Y$ admits an isometric embedding into some Euclidean space if and only if $\lambda^T D^Y \lambda \le 0$ for every $\lambda \in \mathbb{R}^n$ satisfying $\sum_{i=1}^n \lambda_i = 0$ (Equation (6.1)).
- **Mathematical status**:
  - While isometric embeddability of $Y$ into a real inner-product space implies conditional negative definiteness of both $(y_1, y_2) \mapsto d(y_1, y_2)^2$ and $(y_1, y_2) \mapsto d(y_1, y_2)$ (`Papers.arxiv_2212_11712.isConditionallyNegDef_dist_of_isometry_innerProduct`), the converse direction fails for the unsquared matrix $D^Y_{i,j} = d(y_i, y_j)$.
  - Using $D^Y_{i,j} = d(y_i, y_j)$ realizes the snowflake metric $\sqrt{d}$ in Euclidean space rather than $d$ itself; equivalently, Equation (6.1) with unsquared $d$ characterizes isometric embeddability of $(Y, \sqrt{d})$ rather than $(Y, d)$.
- **Compiled Lean counterexample and disproof** (`Defs.lean`, `EuclideanEmbedding.lean`, `MetricApplications.lean`; standard Lean axioms only):
  - `Papers.arxiv_2212_11712.FourPointStar`: the four-point star tree $K_{1,3}$ with central hub `⟨0⟩` and three leaves `⟨1⟩, ⟨2⟩, ⟨3⟩` satisfying $d(\langle 0 \rangle, \langle k \rangle) = 1$ ($k \in \{1, 2, 3\}$) and $d(\langle j \rangle, \langle k \rangle) = 2$ ($j \neq k \in \{1, 2, 3\}$), verified as a genuine finite metric space (`Papers.arxiv_2212_11712.instMetricSpaceFourPointStar`).
  - `Papers.arxiv_2212_11712.isConditionallyNegDef_dist_fourPointStar` and `Papers.arxiv_2212_11712.fin_sum_mul_dist_fourPointStar_nonpos`: the unsquared distance matrix $D^Y_{i,j} = d(y_i, y_j)$ of `FourPointStar` satisfies $\lambda^T D^Y \lambda \le 0$ for all $\lambda \in \mathbb{R}^4$ with $\sum_i \lambda_i = 0$ (via the isometric embedding of $(K_{1,3}, \sqrt{d})$ onto $\{0, e_1, e_2, e_3\} \subset \mathbb{R}^3$).
  - `Papers.arxiv_2212_11712.not_exists_isometry_fourPointStar` and `Papers.arxiv_2212_11712.not_exists_isometry_euclideanSpace_fourPointStar`: `FourPointStar` admits no isometric embedding into any real inner-product space (in particular into no `EuclideanSpace ℝ (Fin d)`).
  - `Papers.arxiv_2212_11712.not_sec63_literal_unsquared_iff`: direct disproof of the literal universal equivalence stated in lines 409–414.
  - `Papers.arxiv_2212_11712.sec63_literal_unsquared_counterexample`: verifies simultaneously that the unique symmetric bilinear form on $\mathbb{R}^3$ matching the unsquared $D^Y$ of `FourPointStar` is positive semidefinite and induces a realization of $\sqrt{d}$ in `EuclideanSpace ℝ (Fin 3)`, while `FourPointStar` fails both Euclidean isometric embeddability and conditional negative definiteness for $d^2$.
- **Formalized statement**:
  - `Papers.arxiv_2212_11712.isometry_euclideanSpace_iff_negType_sqDist`, `Papers.arxiv_2212_11712.isometry_euclideanSpace_iff_isConditionallyNegDef_dist_sq`, and `Papers.arxiv_2212_11712.isometry_euclideanSpace_card_sub_one_iff_isConditionallyNegDef_dist_sq` establish Schoenberg's exact characterization for any finite metric space $Y$ using $D^Y_{i,j} = d(y_i, y_j)^2$ (`Papers.arxiv_2212_11712.sqDistKernelMatrix`), derived from `Papers.arxiv_2212_11712.inducedBilinForm` and `Papers.arxiv_2212_11712.theorem_bsp`.

### 2. Section 5 (Lemma 7, Lemma 9, Theorem 1, lines 265–346): Nonnegativity Hypothesis in Lemma Statements

- **Source location**: `BaryProduct.tex`, Section 5, Lemma 7 (lines 265–272), Lemma 9 (lines 291–299), and Proof of Theorem 1 (lines 322–346).
- **Note**: Lemmas 7 and 9 are stated with nonnegativity assumptions $\lambda_1, \dots, \lambda_n \ge 0$ and $\nu_1, \dots, \nu_n \ge 0$, whereas the proof of Theorem 1 (lines 325–346) applies Lemma 9 to arbitrary generalized absolute barycentric coordinates $\Lambda^b, \Lambda^e, \mathcal{V}^b, \mathcal{V}^e$ (which take negative entries whenever a point lies outside the convex hull of $x_1, \dots, x_n$).
- **Formalization**: The algebraic proofs of Lemma 7 and Lemma 9 use only the unit-sum condition $\sum_i w_i = 1$ and never invoke nonnegativity. `ScalarProduct.lean` proves the unrestricted unit-sum theorems `Papers.arxiv_2212_11712.lemma1_bilinear` and `Papers.arxiv_2212_11712.lemma2_bilinear` (used directly in `Papers.arxiv_2212_11712.theorem_bsp`), alongside the nonnegative specializations `Papers.arxiv_2212_11712.lemma1_nonneg` and `Papers.arxiv_2212_11712.lemma2_nonneg`.

## Source & Attribution

- **Title**: *Scalar product and distance in barycentric coordinates*
- **Author / Creator**: Vladimir Zolotov
- **Source Preprint**: [https://arxiv.org/abs/2212.11712v2](https://arxiv.org/abs/2212.11712v2) (`arXiv:2212.11712v2`, submitted 2022-12-22, updated 2022-12-28; source file `BaryProduct.tex`, `SOURCE_LICENSE.txt`)
- **Copyright**: Copyright © 2022 Vladimir Zolotov (retained under the Creative Commons license; no separate verbatim copyright line is present in `BaryProduct.tex`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — canonical URI [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/), full legal code [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided as-is without warranties (Section 5 of CC BY 4.0).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2212_11712/*.lean`, `Papers/arxiv_2212_11712.lean`) and companion documentation (`README.md`) are an AI-generated formalization adapted from the source preprint, including explicit domain hypotheses where needed and a formal disproof and squared-distance repair for the unsquared negative-type statement in Section 6.3.
- **Non-Endorsement**: Neither Vladimir Zolotov nor any affiliated party is affiliated with or endorses this formalization or the adaptations made herein.

## Scope & Mathematical Content

This formalization covers **every formalizable mathematical definition, lemma, theorem, and remark** in the compiled TeX source (`BaryProduct.tex`, lines 126–489, stopping strictly at `\end{document}` and excluding commented-out draft remarks):

- **Core definitions** (`Defs.lean`): Bilinear squared-norm functional `sqNorm`, pairwise squared-distance matrix `sqDistMatrix` ($D_{ij} = \|x_i - x_j\|^2$), generalized non-normalized and normalized barycentric coordinates (`IsNonnormBaryCoords`, `IsNormBaryCoords`), generalized displacement vectors (`IsDispVector`), squared metric distance matrix `sqDistKernelMatrix`, the four-point star tree $K_{1,3}$ (`FourPointStar` with its `MetricSpace` structure), and Sturm nonnegative curvature (`IsSturmNonnegCurv`).
- **Sections 2–4** (`BarycentricCoordinates.lean`, `SpanningWitnesses.lean`): Symmetric bilinear spaces `(M, B)` (`B.IsSymm`, without unnecessary finite-dimensionality or nondegeneracy assumptions), Euclidean (`innerₗ E`) and pseudo-Euclidean (`PseudoEuclidean.signedBilinForm`) specializations, affine-span existence, general-position uniqueness (`AffineBasis` bridge), multiplicity under affine dependence (`finrank ℝ M + 1 < card ι`), generalized displacement vector laws, and concrete Euclidean (`euclidTri`, `euclidQuad`) and nondegenerate neutral $(2, 2)$ pseudo-Euclidean (`pseudoSimplex`, `pseudoHex`) spanning witnesses.
- **Section 5** (`ScalarProduct.lean`): Generalized Huygens–Steiner identity (`lemma1_bilinear`, `lemma1_nonneg`, `barycenter_norm_sq_le`, `lemma1_pmf`), distance-matrix three-term decomposition (`lemma2_double_sum`, `lemma2_bilinear`, `lemma2_nonneg`, `lemma2_pmf`), and the barycentric scalar-product and squared-distance theorem (`theorem_bsp`, `theorem_bsp_eq_neg_half_mul`, `theorem_bsp_self`, `theorem_bsp_sqDist_of_isNormBaryCoords`) together with Euclidean and pseudo-Euclidean instantiations.
- **Section 6.2 & Overcomplete Evaluations** (`Applications.lean`): Double-centering MDS identity $G = (I - \tfrac{1}{n} J)(-\tfrac{1}{2} D)(I - \tfrac{1}{n} J)$ for nonempty finite families (`centeredGramMatrix_eq_centeringMatrix_mul`, `gram_sub_centroid_eq_centeringMatrix_mul`, positive semidefiniteness in Euclidean space, and indefinite diagonal witnesses in neutral $(2, 2)$ space), plus explicit multi-displacement evaluations on `euclidQuad` and `pseudoHex`.
- **Sections 6.3–6.4** (`EuclideanEmbedding.lean`, `InducedForm.lean`, `MetricApplications.lean`):
  - **Induced bilinear form**: Unique induced symmetric bilinear form `inducedBilinForm` on general-position simplices (`existsUnique_isSymm_bilinForm_sqDistMatrix_of_affineBasis`, `stdSimplexBasis`), together with Euclidean realization of positive-semidefinite bilinear forms (`exists_linearMap_euclideanSpace_eq_of_isPosSemidef`) via `TauCeti.Analysis.Matrix.GramFactorization`.
  - **Section 6.3**: Repaired Schoenberg finite Euclidean embeddability theorem using squared distances (`isometry_euclideanSpace_iff_negType_sqDist`, `isometry_euclideanSpace_iff_isConditionallyNegDef_dist_sq`, `isometry_euclideanSpace_card_sub_one_iff_isConditionallyNegDef_dist_sq`), and the four-point star tree $K_{1,3}$ (`FourPointStar`) counterexample and explicit universal disproof of the literal unsquared `D^Y_{i,j} = d(y_i, y_j)` version (`not_sec63_literal_unsquared_iff`, `sec63_literal_unsquared_counterexample`).
  - **Section 6.4**: Sturm nonnegative curvature (`IsSturmNonnegCurv`), `List.TFAE` equivalence with single-negative-weight zero-sum inequalities (`isSturmNonnegCurv_tfae`, `isSturmNonnegCurv_fintype_tfae`), and the `theorem_bsp` characterization via nonnegativity of vertex-to-opposite-face squared norms (`isSturmNonnegCurv_iff_nonneg_vertex_to_opposite_face`, `isSturmNonnegCurv_iff_nonneg_stdSimplex_opposite_face`), alongside positive (`euclidTri`) and negative (`FourPointStar`) witnesses.
- **Prose sections**: Sections 1 (overview of difference from MathOverflow post), 6.1 (literature survey), and 6.5 (intrinsic-triangulation and distance-geometry motivation) contain no formal theorems to prove. The citation remark at lines 444–450 (Lebedeva–Petrunin, 2022) is a literature reference not proved in the paper and is left unassumed.

## Module Architecture & Source Correspondence

All declarations below reside in `namespace Papers.arxiv_2212_11712`.

| Source Section (`BaryProduct.tex`) | Lean Module | LOC | Key Declarations |
|:--- |:--- | ---: |:--- |
| Core definitions (Sections 2–4, 6.3–6.4) | [`Papers/arxiv_2212_11712/Defs.lean`](Papers/arxiv_2212_11712/Defs.lean) | 263 | `sqNorm`, `sqDistMatrix`, `IsNonnormBaryCoords`, `IsNormBaryCoords`, `IsDispVector`, `sqDistKernelMatrix`, `FourPointStar`, `IsSturmNonnegCurv` |
| Sections 2–4 (Barycentric coordinates & displacements) | [`Papers/arxiv_2212_11712/BarycentricCoordinates.lean`](Papers/arxiv_2212_11712/BarycentricCoordinates.lean) | 598 | `sqDistMatrix_innerₗ`, `sqDistMatrix_signedBilinForm`, `eq_of_isNormBaryCoords`, `exists_smul_eq_of_isNonnormBaryCoords`, `eq_of_isDispVector`, `exists_ne_isDispVector_of_not_affineIndependent` |
| Sections 2–4 (Spanning witnesses) | [`Papers/arxiv_2212_11712/SpanningWitnesses.lean`](Papers/arxiv_2212_11712/SpanningWitnesses.lean) | 320 | `euclidTri`, `euclidQuad`, `pseudoSimplex`, `pseudoHex`, `exists_multiple_coords_and_disp_euclidQuad`, `sqDistMatrix_pseudoHex_pos_and_neg_with_multiplicity` |
| Section 5 (Theorem 1, Equation (BSP), Lemma 7, Lemma 9) | [`Papers/arxiv_2212_11712/ScalarProduct.lean`](Papers/arxiv_2212_11712/ScalarProduct.lean) | 409 | `lemma1_bilinear`, `lemma1_pmf`, `lemma2_bilinear`, `lemma2_pmf`, `theorem_bsp`, `theorem_bsp_self`, `theorem_bsp_inner`, `theorem_bsp_signedInner` |
| Sections 6.3–6.4 foundations ($K_{1,3}$, Gram realization, Sturm TFAE) | [`Papers/arxiv_2212_11712/EuclideanEmbedding.lean`](Papers/arxiv_2212_11712/EuclideanEmbedding.lean) | 599 | `isConditionallyNegDef_dist_fourPointStar`, `not_exists_isometry_fourPointStar`, `exists_linearMap_euclideanSpace_eq_of_isPosSemidef`, `isSturmNonnegCurv_fintype_tfae`, `not_isSturmNonnegCurv_fourPointStar` |
| Sections 6.3–6.4 (Induced bilinear form on affine bases) | [`Papers/arxiv_2212_11712/InducedForm.lean`](Papers/arxiv_2212_11712/InducedForm.lean) | 337 | `stdSimplexVertices`, `stdSimplexBasis`, `dispCoords`, `inducedBilinForm`, `existsUnique_isSymm_bilinForm_sqDistMatrix_of_affineBasis` |
| Section 6.2 (MDS Gram identity & overcomplete evaluations) | [`Papers/arxiv_2212_11712/Applications.lean`](Papers/arxiv_2212_11712/Applications.lean) | 446 | `baryCenter`, `centeredGramMatrix`, `centeringMatrix`, `centeredGramMatrix_eq_centeringMatrix_mul`, `gram_sub_centroid_eq_centeringMatrix_mul`, `bsp_euclidQuad_distinct_disp_agree`, `bsp_pseudoHex_negative_sqNorm` |
| Sections 6.3–6.4 (Schoenberg Equation (6.1) & Sturm Equation (6.2)) | [`Papers/arxiv_2212_11712/MetricApplications.lean`](Papers/arxiv_2212_11712/MetricApplications.lean) | 581 | `isometry_euclideanSpace_iff_negType_sqDist`, `not_sec63_literal_unsquared_iff`, `sec63_literal_unsquared_counterexample`, `isSturmNonnegCurv_iff_nonneg_vertex_to_opposite_face`, `sturm_fourPointStar_opposite_face_neg` |
| Umbrella re-export | [`Papers/arxiv_2212_11712.lean`](Papers/arxiv_2212_11712/) | 97 | Re-exports all eight modules cleanly |

## Verification

Verified with zero `sorry`s and zero linter errors on `Papers.arxiv_2212_11712` using Lean 4's module-system and standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound` only).

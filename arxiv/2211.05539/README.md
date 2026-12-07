# An Even More Straightforward Proof of Descartes's Circle Theorem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alden Bradford, *"An even more straightforward proof of Descartes's circle theorem"* (`arXiv:2211.05539v1`, *The Mathematical Intelligencer*, 2022).

## Formalization Notes

All notes below refer to the compiled LaTeX source of Alden Bradford, *"An even more straightforward proof of Descartes's circle theorem"* (`arXiv:2211.05539v1`, *The Mathematical Intelligencer*, 2022).

### 1. Subscript Typo in the Displayed Tetrahedral Cayley–Menger Matrix (`main.tex:50`)

- **Source statement**: In Section 2 (`Cayley-Menger determinants`, `main.tex:45–51`), the `5 × 5` tetrahedral Cayley–Menger determinant is displayed as
  $$288 v^2 = \begin{vmatrix} 0 & 1 & 1 & 1 & 1 \\ 1 & 0 & d_{12}^2 & d_{13}^2 & d_{14}^2 \\ 1 & d_{21}^2 & 0 & d_{23}^2 & d_{24}^2 \\ 1 & d_{31}^2 & d_{32}^2 & 0 & d_{34}^2 \\ 1 & d_{42}^2 & d_{42}^2 & d_{43}^2 & 0 \end{vmatrix}.$$
- **Note**: Entry `(5, 2)` (bottom row, second column) is printed as $d_{42}^2$ instead of $d_{41}^2$ (whereas the symmetric entry `(2, 5)` is $d_{14}^2$ and the adjacent entry `(5, 3)` is $d_{42}^2$). Evaluating the determinant of the literal displayed matrix on a general tetrahedron does not yield $288 v^2$.
- **Formalization resolution & witness**: `cayleyMengerPointsMatrix` in `Papers/arxiv_2211_05539/CayleyMenger.lean` uses the symmetric squared distance `dist (x i) (x j) ^ 2` at every `(i.succ, j.succ)` entry (`det_cayleyMengerPointsMatrix_three`). For the nondegenerate orthogonal unit tetrahedron `unitOrthTetrahedron` in `EuclideanSpace ℝ (Fin 3)` (of volume $1/6$, where $288 v^2 = 8$), `literalLine50Matrix_unitOrthTetrahedron_det` and `literalLine50Matrix_unitOrthTetrahedron_ne_volume_formula` in `Papers/arxiv_2211_05539/ErrataCounterexamples.lean` verify that the literal displayed matrix has determinant $12 \ne 8$.

## Source & Attribution

- **Title**: *An even more straightforward proof of Descartes's circle theorem*
- **Author(s)**: Alden Bradford
- **Copyright**: Copyright © 2022 Alden Bradford (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.05539 (`arXiv:2211.05539v1`); DOI: https://doi.org/10.1007/s00283-022-10234-6; Math Intelligencer (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All theorems, lemmas, definitions, and geometric examples in this formalization are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms and zero `sorry`s.

- **Mathematical coverage**: Every mathematical formula, matrix factorization, block congruence, Schur complement calculation, volume identity, and theorem in Sections 1–4 of `main.tex` (`arXiv:2211.05539v1`) is formalized with full proofs. Sections 5 and 6 (`Analysis` and `Acknowledgements`, lines 179–186) contain historical commentary and acknowledgements with no formal mathematical claims.
- **Canonical carriers**: Circles and spheres are represented by `EuclideanGeometry.Sphere`, external and internal tangencies by `EuclideanGeometry.Sphere.IsExtTangent` and `EuclideanGeometry.Sphere.IsIntTangent`, simplices and their volumes by `Affine.Simplex` and `Affine.Simplex.volume`, Cayley–Menger matrices and determinants by `Affine.Simplex.cayleyMengerMatrix` and `Affine.Simplex.cayleyMengerDet`, ambient Euclidean spaces by `EuclideanSpace ℝ (Fin n)` and general normed affine torsors `(V, P)`, and block Schur complements by `Matrix.det_fromBlocks₂₂` and `Matrix.det_one_add_mul_comm`.

## Paper-to-Module Mapping

| Source Location | Mathematical Content | Lean Module & Declarations |
|:--- |:--- |:--- |
| Section 1 (`Introduction`, `main.tex:21–30`) | Descartes's circle theorem `(1/r₁ + 1/r₂ + 1/r₃ + 1/r₄)² = 2(1/r₁² + 1/r₂² + 1/r₃² + 1/r₄²)` for four mutually tangent circles with signed radii (`dᵢⱼ² = (rᵢ + rⱼ)²`) | `Papers.arxiv_2211_05539.DescartesSoddy` (`AreSignedTangentSpheres`, `dist_sq_eq_add_sq_of_areSignedTangentSpheres`, `descartes_circle_theorem`, `descartes_circle_theorem_extTangent`, `descartes_circle_theorem_enclosing`) |
| Section 2 (`Cayley-Menger determinants`, `main.tex:31–85`) | Bordered Cayley–Menger matrices, Heron's triangle area formula (`-16 A²`), tetrahedral volume formula (`288 v²`), Bradford's `Uᵀ W U = D` factorization (`\lvert W \rvert = 8`, `\lvert U \rvert = 6v`), and vanishing on affinely dependent, lower-dimensional, or coplanar point sets | `Papers.arxiv_2211_05539.CayleyMenger` (`cayleyMengerPointsMatrix`, `det_cayleyMengerPointsMatrix_simplex`, `det_cayleyMengerPointsMatrix_two`, `det_cayleyMengerPointsMatrix_three`, `bradfordU`, `bradfordW`, `bradfordU_transpose_mul_bradfordW_mul_bradfordU`, `det_bradfordW_two`, `det_bradfordU`, `det_cayleyMengerPointsMatrix_two_eq_eight_mul_det_bradfordU_sq`, `det_cayleyMengerPointsMatrix_eq_zero_of_coplanar`, `det_cayleyMengerPointsMatrix_eq_zero_of_finrank_le`); `Papers.arxiv_2211_05539.DescartesSoddy` (`det_bradfordU_sq_eq`, `abs_det_bradfordU_eq`) |
| Section 3 (`Proof`, `main.tex:86–160`) | Elimination shear `P` (`det P = 1`), diagonal scaling `Q`, block reduction `Qᵀ Pᵀ D P Q = [0, Rᵀ; R, S]` with `S = 2 𝟏 𝟏ᵀ - 4 I` (`S² = 16 I`, `det S = -256`), Schur complement determinant, tetrahedral volume formula in terms of signed radii, and planar/coplanar deduction of Descartes's circle theorem | `Papers.arxiv_2211_05539.BlockCongruence` (`tangentCayleyMengerMatrix`, `eliminatingShearMatrix`, `det_eliminatingShearMatrix`, `radiusScaleMatrix`, `det_radiusScaleMatrix`, `soddyCoreMatrix`, `soddyCoreMatrix_two_sq`, `soddyCoreInvMatrix_two`, `det_soddyCoreMatrix_two`, `congruence_eq_fromBlocks`, `det_tangentCayleyMengerMatrix_two`); `Papers.arxiv_2211_05539.DescartesSoddy` (`tetrahedron_volume_sq_of_areSignedTangentSpheres`, `descartes_circle_theorem_of_coplanar`, `descartes_circle_theorem_of_finrank_le_two`) |
| Section 4 (`Generalizing to higher dimensions`, `main.tex:161–178`) | General `(n + 1)`-simplex Cayley–Menger volume formula, `det S = (-1)^{n+1} 2^{2n+3} n`, `S⁻¹ = (1/(4n)) 𝟏 𝟏ᵀ - (1/4) I`, `(n + 1)`-simplex squared volume for `n + 2` tangent spheres, and the Soddy–Gosset theorem in dimension `1 ≤ n` | `Papers.arxiv_2211_05539.CayleyMenger` (`det_cayleyMengerPointsMatrix_eq_volume_sq`, `det_cayleyMengerPointsMatrix_eq_zero_of_not_affineIndependent`); `Papers.arxiv_2211_05539.BlockCongruence` (`soddyCoreMatrix_mul_soddyCoreInvMatrix`, `det_soddyCoreMatrix`, `det_fromBlocks_soddyCore`, `det_tangentCayleyMengerMatrix`); `Papers.arxiv_2211_05539.DescartesSoddy` (`simplex_volume_sq_of_areSignedTangentSpheres`, `soddy_gosset_of_not_affineIndependent`, `soddy_gosset_of_finrank_le`, `soddy_gosset_euclideanSpace`, `soddy_gosset_of_isExtTangent`, `soddy_gosset_of_enclosing`) |
| Section 2, line 50 display note | Subscript discrepancy in entry `(5, 2)` of the displayed tetrahedral Cayley–Menger matrix (`d_{42}²` for `d_{41}²`) | `Papers.arxiv_2211_05539.ErrataCounterexamples` (`literalLine50Matrix`, `unitOrthTetrahedron`, `literalLine50Matrix_unitOrthTetrahedron_ne_volume_formula`) |

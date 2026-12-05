module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Sababheh, Hamid Reza Moradi, "New
   Orders Among Hilbert Space Operators", arXiv:2212.06382 (v2),
   https://arxiv.org/abs/2212.06382. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Analysis.Matrix.EuclideanLin

import PaperLib.Analysis.Matrix.BlockSingularValue.AudehKittanehTao

/-!
# Section 1 Matrix Singular-Value Lemmas for `arXiv:2212.06382v2`

Paper-facing wrappers for the Section 1 matrix block singular-value lemmas (`\label{0}`,
`main.tex:175-195`) of Mohammad Sababheh and Hamid Reza Moradi,
*"New orders among Hilbert space operators"*, `arXiv:2212.06382v2`.

All declarations live strictly in `namespace Papers.arxiv_2212_06382` under standard Lean axioms.
-/

public section

noncomputable section

open scoped ComplexOrder Matrix

namespace Papers.arxiv_2212_06382

/-- Section 1 Lemma: Audeh–Kittaneh matrix block singular-value inequality
`s_j(C) \le s_j(A \oplus B)`. -/
theorem lemma6_matrix_singularValues_le_diag {n : ℕ} {A B C : Matrix (Fin n) (Fin n) ℂ}
    (h : (Matrix.fromBlocks A Cᴴ C B).PosSemidef) (j : ℕ) :
    C.toEuclideanLin.singularValues j ≤
      (Matrix.fromBlocks A (0 : Matrix (Fin n) (Fin n) ℂ) 0 B).toEuclideanLin.singularValues
        j :=
  (PaperLib.Matrix.PosSemidef.singularValues_toEuclideanLin_le_fromBlocks_diag h).2.2 j

/-- Section 1 Lemma: Tao matrix block singular-value inequality
`2 s_j(C) \le s_j([[A, C^*], [C, B]])`. -/
theorem lemma7_tao_matrix_singularValues {n : ℕ} {A B C : Matrix (Fin n) (Fin n) ℂ}
    (h : (Matrix.fromBlocks A Cᴴ C B).PosSemidef) (j : ℕ) :
    2 * C.toEuclideanLin.singularValues j ≤
      (Matrix.fromBlocks A Cᴴ C B).toEuclideanLin.singularValues j :=
  PaperLib.Matrix.PosSemidef.two_mul_singularValues_toEuclideanLin_le_fromBlocks h j

end Papers.arxiv_2212_06382

end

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
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Analysis.Matrix.EuclideanLin

import PaperLib.Analysis.Matrix.BlockSingularValue.ComplexSum

/-!
# Section 2.2 Complex-Sum Singular-Value Counterexamples for arXiv:2212.06382v2

This module formalizes the Section 2.2 `2 × 2` positive semidefinite and positive definite
complex-sum singular-value counterexamples for Mohammad Sababheh and Hamid Reza Moradi,
*"New orders among Hilbert space operators"*, `arXiv:2212.06382v2`
(`main.tex`).

All declarations live strictly in `namespace Papers.arxiv_2212_06382` under standard Lean axioms.

## Source correspondence

* Section 2.2 singular-value complex-sum remark (`main.tex:688-691`):
  `not_forall_posSemidef_complexSum_singularValues_le`,
  `exists_posDef_complexSum_singularValues_one_lt`.
-/

public section

noncomputable section

open Complex
open scoped ComplexOrder

namespace Papers.arxiv_2212_06382

/-- Counterexample to the remark claiming `s_j(S + i T) ≤ s_j(S + T)` for general positive
semidefinite `2 × 2` matrices (`main.tex:688-691`). -/
theorem not_forall_posSemidef_complexSum_singularValues_le :
    ¬ ∀ (S T : Matrix (Fin 2) (Fin 2) ℂ), S.PosSemidef → T.PosSemidef →
      ∀ j < 2, (Matrix.toEuclideanLin (S + Complex.I • T)).singularValues j ≤
        (Matrix.toEuclideanLin (S + T)).singularValues j :=
  Matrix.not_forall_posSemidef_singularValues_add_I_smul_le

/-- Strictly positive definite `2 × 2` witness with `s₁(S + T) < s₁(S + i T)`
(`main.tex:688-691`). -/
theorem exists_posDef_complexSum_singularValues_one_lt :
    ∃ S T : Matrix (Fin 2) (Fin 2) ℂ, S.PosDef ∧ T.PosDef ∧
      (Matrix.toEuclideanLin (S + T)).singularValues 1 <
        (Matrix.toEuclideanLin (S + Complex.I • T)).singularValues 1 :=
  Matrix.exists_posDef_singularValues_one_add_lt_add_I_smul

end Papers.arxiv_2212_06382

end

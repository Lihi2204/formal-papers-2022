module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Małgorzata Łazęcka, Bartosz Kołodziejek,
   Jan Mielniczuk, "Analysis of Conditional Randomisation and Permutation schemes with
   application to conditional independence testing", arXiv:2210.01516 (v2),
   https://arxiv.org/abs/2210.01516. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2210_01516.SimplexCovariance

/-!
# Kronecker Factorization and Rank of Contingency-Table Covariance Matrices

This module proves the Kronecker product factorization `tableHypergeomCov_eq_kronecker` and exact
rank formula `rank_tableHypergeomCov` (Remark 2 of `arXiv:2210.01516v2`), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2210_01516.tableHypergeomCov_eq_kronecker`: Kronecker product identity
  `tableHypergeomCov α β = multinomialCenteredCov α ⊗ₖ multinomialCenteredCov β`.
* `Papers.arxiv_2210_01516.rank_tableHypergeomCov`: exact rank formula
  `(Fintype.card 𝒳 - 1) * (Fintype.card 𝒴 - 1)` for `α ∈ posSimplex 𝒳` and `β ∈ posSimplex 𝒴`.

## Source correspondence

* Remark 2 (`Resampling_CMI_revised.tex`, `arXiv:2210.01516v2`, lines 298–300):
  `tableHypergeomCov_eq_kronecker`, `rank_tableHypergeomCov`.
-/

public section

noncomputable section

open Matrix
open scoped Kronecker

namespace Papers.arxiv_2210_01516

/-- Kronecker product representation: `tableHypergeomCov α β` is the Kronecker product of
`multinomialCenteredCov α` and `multinomialCenteredCov β`. -/
theorem tableHypergeomCov_eq_kronecker {𝒳 𝒴 : Type*} [DecidableEq 𝒳] [DecidableEq 𝒴]
    (α : 𝒳 → ℝ) (β : 𝒴 → ℝ) :
    tableHypergeomCov α β =
      Matrix.kroneckerMap (· * ·) (multinomialCenteredCov α) (multinomialCenteredCov β) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [tableHypergeomCov_apply, Matrix.kroneckerMap_apply, multinomialCenteredCov_apply]
  ring

/-- Exact rank formula for the contingency-table covariance matrix:
`(tableHypergeomCov α β).rank = (Fintype.card 𝒳 - 1) * (Fintype.card 𝒴 - 1)` for
`α ∈ posSimplex 𝒳` and `β ∈ posSimplex 𝒴`. -/
theorem rank_tableHypergeomCov {𝒳 𝒴 : Type*} [Fintype 𝒳] [Fintype 𝒴]
    [DecidableEq 𝒳] [DecidableEq 𝒴] {α : 𝒳 → ℝ} {β : 𝒴 → ℝ}
    (hα : α ∈ posSimplex 𝒳) (hβ : β ∈ posSimplex 𝒴) :
    (tableHypergeomCov α β).rank = (Fintype.card 𝒳 - 1) * (Fintype.card 𝒴 - 1) := by
  rw [tableHypergeomCov_eq_kronecker]
  change (multinomialCenteredCov α ⊗ₖ multinomialCenteredCov β).rank = _
  rw [Matrix.rank_kronecker, rank_multinomialCenteredCov hα, rank_multinomialCenteredCov hβ]

end Papers.arxiv_2210_01516

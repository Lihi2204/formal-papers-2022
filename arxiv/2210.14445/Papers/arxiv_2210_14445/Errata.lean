module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hammed Olawale Fatoyinbo, David J. W.
   Simpson, "A synopsis of the non-invertible, two-dimensional, border-collision normal form
   with applications to power converters", arXiv:2210.14445 (v1),
   https://arxiv.org/abs/2210.14445, DOI: https://doi.org/10.1142/S0218127423300197. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_14445.BifurcationRegimes

import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Formal Verification of Eigenvalue Boundary Labels for the `LR`-Cycle

This module verifies the sharp eigenvalue conditions along the lower and upper stability
boundaries of the period-2 `LR`-cycle region in `arXiv:2210.14445v1`, Section 3.2 (lines
461–465).

In `NoninvertibleBCNF1.tex` (Section 3.2), the text states that along the lower boundary
`τ_R = (1 + δ_L)(1 + δ_R) / τ_L` the `LR`-cycle has an eigenvalue of `-1`, and along the upper
boundary `τ_R = (δ_L - 1)(1 - δ_R) / τ_L` it has an eigenvalue of `1`. Reusing the canonical
trace-determinant and eigenvalue equivalences (`lrCycle_eigenvalue_one_iff` and
`lrCycle_eigenvalue_neg_one_iff`) from `Papers.arxiv_2210_14445.BifurcationRegimes`, we exhibit
concrete parameter points verified to lie in subset `(i)` of the fourth quadrant `Q_4`
demonstrating that the two eigenvalue labels are transposed: `τ_R = (1 + δ_L)(1 + δ_R) / τ_L`
corresponds to eigenvalue `+1` (fold/saddle-node border collision), whereas
`τ_R = (δ_L - 1)(1 - δ_R) / τ_L` corresponds to eigenvalue `-1` (period-doubling flip).

## Main declarations

- `Papers.arxiv_2210_14445.erratum_lrCycle_lowerBoundary_eigenvalue_one`: concrete disproof on
  the lower boundary curve `τ_R = (1 + δ_L)(1 + δ_R) / τ_L` in subset `(i)`.
- `Papers.arxiv_2210_14445.erratum_lrCycle_upperBoundary_eigenvalue_neg_one`: concrete disproof
  with an admissible `LR`-cycle on the upper boundary curve `τ_R = (δ_L - 1)(1 - δ_R) / τ_L` in
  subset `(i)`.

## Source correspondence

- `NoninvertibleBCNF1.tex`: Section 3.2, lines 461–465.
-/

noncomputable section

public section

namespace Papers.arxiv_2210_14445

open Matrix

private lemma inQ4Subset_i_twoFifths_negTwoTwentyFifths :
    inQ4Subset .i ((2 / 5 : ℝ), (-2 / 25 : ℝ)) := by
  rw [inQ4Subset_i_iff, zetaThreeDiscriminant_def, zetaThreeCubicCoeffs_def]
  norm_num

/-- Concrete disproof of the `-1` eigenvalue label on the lower `LR`-cycle boundary in
Section 3.2 (`NoninvertibleBCNF1.tex`, lines 461–463): at
`(τ_L, δ_L, τ_R, δ_R) = (-4, 2/5, -161/500, -2/25)` (verified in subset `(i)` of `Q_4`, where
`τ_R = (1 + δ_L)(1 + δ_R) / τ_L`), `A_R A_L` has eigenvalue `1` and does not have `-1`. -/
theorem erratum_lrCycle_lowerBoundary_eigenvalue_one :
    let τL : ℝ := -4
    let δL : ℝ := 2 / 5
    let τR : ℝ := -161 / 500
    let δR : ℝ := -2 / 25
    let M := rightPieceMatrix τR δR * leftPieceMatrix τL δL
    inQ4Subset .i (δL, δR) ∧
      (δL, δR) ∈ fourthQuadrant ∧
      τR = (1 + δL) * (1 + δR) / τL ∧
      (M.map (algebraMap ℝ ℂ)).charpoly.IsRoot 1 ∧
      ¬ (M.map (algebraMap ℝ ℂ)).charpoly.IsRoot (-1) := by
  dsimp only
  have hi : inQ4Subset .i ((2 / 5 : ℝ), (-2 / 25 : ℝ)) :=
    inQ4Subset_i_twoFifths_negTwoTwentyFifths
  refine ⟨hi, inQ4Subset_subset_fourthQuadrant .i hi, by norm_num, ?_, ?_⟩
  · rw [lrCycle_eigenvalue_one_iff (by norm_num)]
    norm_num
  · rw [lrCycle_eigenvalue_neg_one_iff (by norm_num)]
    norm_num

/-- Concrete disproof of the `+1` eigenvalue label on the upper `LR`-cycle boundary in
Section 3.2 (`NoninvertibleBCNF1.tex`, lines 464–465): at
`(τ_L, δ_L, τ_R, δ_R) = (-4, 2/5, 81/500, -2/25)` (verified in subset `(i)` of `Q_4`, where
`τ_R = (δ_L - 1)(1 - δ_R) / τ_L`), the map with `μ = -1` has an admissible period-2
`LR`-cycle `(-541/968, 13/121) ↦ (325/242, 541/2420) ↦ (-541/968, 13/121)` whose Jacobian
`A_R A_L` has eigenvalue `-1` and does not have `1`. -/
theorem erratum_lrCycle_upperBoundary_eigenvalue_neg_one :
    let τL : ℝ := -4
    let δL : ℝ := 2 / 5
    let τR : ℝ := 81 / 500
    let δR : ℝ := -2 / 25
    let M := rightPieceMatrix τR δR * leftPieceMatrix τL δL
    let zL : ℝ × ℝ := (-541 / 968, 13 / 121)
    let zR : ℝ × ℝ := (325 / 242, 541 / 2420)
    inQ4Subset .i (δL, δR) ∧
      (δL, δR) ∈ fourthQuadrant ∧
      τR = (δL - 1) * (1 - δR) / τL ∧
      zL.1 < 0 ∧
      0 < zR.1 ∧
      bcnfMap τL δL τR δR (-1) zL = zR ∧
      bcnfMap τL δL τR δR (-1) zR = zL ∧
      Function.IsPeriodicPt (bcnfMap τL δL τR δR (-1)) 2 zL ∧
      (M.map (algebraMap ℝ ℂ)).charpoly.IsRoot (-1) ∧
      ¬ (M.map (algebraMap ℝ ℂ)).charpoly.IsRoot 1 := by
  dsimp only
  have hi : inQ4Subset .i ((2 / 5 : ℝ), (-2 / 25 : ℝ)) :=
    inQ4Subset_i_twoFifths_negTwoTwentyFifths
  have h1 : bcnfMap (-4) (2 / 5) (81 / 500) (-2 / 25) (-1) (-541 / 968, 13 / 121) =
      (325 / 242, 541 / 2420) := by
    rw [bcnfMap_of_nonpos _ _ _ _ _ (by norm_num)]
    ext <;> norm_num
  have h2 : bcnfMap (-4) (2 / 5) (81 / 500) (-2 / 25) (-1) (325 / 242, 541 / 2420) =
      (-541 / 968, 13 / 121) := by
    rw [bcnfMap_of_pos _ _ _ _ _ (by norm_num)]
    ext <;> norm_num
  refine ⟨hi, inQ4Subset_subset_fourthQuadrant .i hi, by norm_num, by norm_num, by norm_num,
    h1, h2, ?_, ?_, ?_⟩
  · simp [Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_succ_apply', h1, h2]
  · rw [lrCycle_eigenvalue_neg_one_iff (by norm_num)]
    norm_num
  · rw [lrCycle_eigenvalue_one_iff (by norm_num)]
    norm_num

end Papers.arxiv_2210_14445

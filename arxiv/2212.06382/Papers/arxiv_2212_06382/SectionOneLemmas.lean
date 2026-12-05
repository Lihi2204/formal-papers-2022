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

public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import PaperLib.Analysis.InnerProductSpace.OperatorMean.WeightedGeometricMean
public import Papers.arxiv_2212_06382.Defs

import PaperLib.Analysis.InnerProductSpace.CartesianNumerical.BlockFormula
import PaperLib.Analysis.InnerProductSpace.BlockPositivity
import PaperLib.Analysis.InnerProductSpace.OperatorMean.BlockCharacterization
import PaperLib.Analysis.InnerProductSpace.OperatorMean.VigierParallelSum

/-!
# Section 1 Block-Operator Lemmas for `arXiv:2212.06382v2`

Paper-facing wrappers for the Section 1 Hilbert-space block-operator and operator-mean lemmas
(`\label{1}`, `\eqref{eq_re_neg}`,
`main.tex:102-172`) of Mohammad Sababheh and Hamid Reza Moradi,
*"New orders among Hilbert space operators"*, `arXiv:2212.06382v2`.

All declarations live strictly in `namespace Papers.arxiv_2212_06382` under standard Lean axioms.
-/

public section

noncomputable section

open Complex ContinuousLinearMap
open scoped ComplexStarModule InnerProduct InnerProductSpace

namespace Papers.arxiv_2212_06382

section SectionOneLemmas

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Section 1 Lemma: block-swap symmetry for `2 × 2` block positivity. -/
theorem lemma1_blockOp_swap (A B C : H →L[ℂ] H) :
    0 ≤ blockOp A C (C†) B ↔ 0 ≤ blockOp B (C†) C A :=
  blockOp_swap_nonneg_iff A B C

/-- Section 1 Lemma (`\label{4}`, `main.tex:118-126`, `arXiv:2212.06382v2`): Lemma `\label{4}`
writes `A, B > O` (invertible positive), whereas if `C` is self-adjoint and
`[[A, C], [C, B]] ≥ 0`, the block-positivity hypothesis implies `0 ≤ A ∧ 0 ≤ B` and `± C ≤ A ♯ B`
via the Vigier-extended `opGeometricMean` (counterexample to invertibility `A, B > O` in
`Errata.lean`). -/
theorem lemma2_neg_opGeometricMean_le {A B C : H →L[ℂ] H} (hC : IsSelfAdjoint C)
    (hblk : 0 ≤ blockOp A C C B) :
    0 ≤ A ∧ 0 ≤ B ∧ -opGeometricMean A B ≤ C ∧ C ≤ opGeometricMean A B :=
  neg_opGeometricMean_le_and_le_of_blockOp_nonneg hC hblk

/-- Section 1 Lemma: for `A, B ≥ 0`, `[[A, C^*], [C, B]] ≥ 0` iff
`|\langle Cx, y\rangle|^2 \le \langle Ax, x\rangle \langle By, y\rangle`. -/
theorem lemma3_blockOp_nonneg_iff_sq {A B : H →L[ℂ] H} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (C : H →L[ℂ] H) :
    0 ≤ blockOp A (C†) C B ↔
      ∀ x y : H, ‖⟪C x, y⟫_ℂ‖ ^ 2 ≤
        (⟪A x, x⟫_ℂ).re * (⟪B y, y⟫_ℂ).re := by
  simpa only [RCLike.re_to_complex] using
    blockOp_nonneg_iff_norm_inner_sq_le hA hB C

/-- Section 1 Remark (`\eqref{eq_re_neg}`, `main.tex:136-155`): if `[[A, C^*], [C, B]] ≥ 0`,
then `± \mathcal{R}C ≤ (A + B) / 2`. -/
theorem rem_blockOp_nonneg_opRealPart_le {A B C : H →L[ℂ] H}
    (hblk : 0 ≤ blockOp A (C†) C B) :
    -(((2⁻¹ : ℝ) : ℂ) • (A + B)) ≤ (ℜ C : H →L[ℂ] H) ∧
      (ℜ C : H →L[ℂ] H) ≤ ((2⁻¹ : ℝ) : ℂ) • (A + B) := by
  have hA : 0 ≤ A := ContinuousLinearMap.nonneg_left_of_blockOp_nonneg hblk
  have hB : 0 ≤ B := ContinuousLinearMap.nonneg_right_of_blockOp_nonneg hblk
  have hswap : 0 ≤ blockOp B C (C†) A := by
    have hs := (lemma1_blockOp_swap A B (C†)).mp (by simpa only [adjoint_adjoint] using hblk)
    simpa only [adjoint_adjoint] using hs
  have hsum : 0 ≤ blockOp (A + B) (C† + C) (C + C†) (A + B) := by
    have hadd := add_nonneg hblk hswap
    rw [← blockOp_add] at hadd
    rwa [add_comm B A] at hadd
  have havg : 0 ≤ blockOp (((2⁻¹ : ℝ) : ℂ) • (A + B)) (ℜ C : H →L[ℂ] H)
      (ℜ C : H →L[ℂ] H) (((2⁻¹ : ℝ) : ℂ) • (A + B)) := by
    have hsmul : 0 ≤ ((2⁻¹ : ℝ) : ℂ) • blockOp (A + B) (C† + C) (C + C†) (A + B) :=
      nonneg_iff_isPositive.mpr
        ((nonneg_iff_isPositive.mp hsum).smul_of_nonneg
          (RCLike.ofReal_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 2⁻¹)))
    have hhalf : ((2⁻¹ : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; norm_num
    have hreal : ((2⁻¹ : ℝ) : ℂ) • (C + C†) = (ℜ C : H →L[ℂ] H) := by
      rw [PaperLib.ContinuousLinearMap.realPart_eq_half_add_adjoint, hhalf]
    rw [← blockOp_smul, add_comm (C†) C, hreal] at hsmul
    exact hsmul
  have hres := lemma2_neg_opGeometricMean_le (ℜ C).2 havg
  have hM_nn : 0 ≤ ((2⁻¹ : ℝ) : ℂ) • (A + B) :=
    nonneg_iff_isPositive.mpr
      ((nonneg_iff_isPositive.mp (add_nonneg hA hB)).smul_of_nonneg
        (RCLike.ofReal_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 2⁻¹)))
  rw [opGeometricMean_self hM_nn] at hres
  exact hres.2.2

/-- Section 1 Lemma: for invertible `A, B ≥ 0`, `[[A, C], [C^*, B]] ≥ 0` iff
`C B⁻¹ C^* ≤ A`. -/
theorem lemma4_schur_complement {A B : H →L[ℂ] H} (hA : 0 ≤ A) (_hAu : IsUnit A)
    (hB : 0 ≤ B) (hBu : IsUnit B) (C : H →L[ℂ] H) :
    0 ≤ blockOp A C (C†) B ↔ C ∘L Ring.inverse B ∘L C† ≤ A := by
  have hBsp : IsStrictlyPositive B := hBu.isStrictlyPositive hB
  rw [blockOp_nonneg_iff_comp_ringInverse_comp_le_of_isStrictlyPositive_right A hBsp C]
  exact and_iff_right (nonneg_iff_isPositive.mp hA).isSelfAdjoint

/-- Section 1 Lemma: geometric mean preserves `2 × 2` block positivity. -/
theorem lemma5_blockOp_opGeometricMean {A₁ A₂ B₁ B₂ C : H →L[ℂ] H}
    (h₁ : 0 ≤ blockOp A₁ C (C†) B₁) (h₂ : 0 ≤ blockOp A₂ C (C†) B₂) :
    0 ≤ blockOp (opGeometricMean A₁ A₂) C (C†) (opGeometricMean B₁ B₂) :=
  blockOp_adjoint_opGeometricMean_nonneg h₁ h₂

end SectionOneLemmas

end Papers.arxiv_2212_06382

end

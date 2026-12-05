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
public import PaperLib.Analysis.InnerProductSpace.OperatorMean.KuboAndo
public import PaperLib.Analysis.InnerProductSpace.OperatorMean.WeightedGeometricMean
public import Papers.arxiv_2212_06382.Defs

import PaperLib.Analysis.InnerProductSpace.CartesianNumerical.BlockFormula
import PaperLib.Analysis.InnerProductSpace.OperatorMean.BlockCharacterization
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2212_06382.MixedSchwarz
import Papers.arxiv_2212_06382.SectionOneLemmas
import TauCeti.Analysis.InnerProductSpace.Positive.Basic

/-!
# Section 2.1: One-Operator Inequalities for `arXiv:2212.06382v2`

This module formalizes the Hilbert-space operator-order inequalities from Section 2.1
(`One-operator inequalities`) of Mohammad Sababheh and Hamid Reza Moradi, *"New orders among
Hilbert space operators"*, `arXiv:2212.06382v2`. Singular-value, unitarily invariant seminorm,
and matrix inequalities for Section 2.1, together with the explicit `2 × 2` strictness example,
live in the sibling module `Papers/arxiv_2212_06382/OneOperatorMatrix.lean`.

All declarations live strictly in `namespace Papers.arxiv_2212_06382` under standard Lean axioms.

## Main declarations

* Semi-hyponormal and normal block/Loewner inequalities: `prop_semiHyponormal_blockOp`,
  `isStarNormal_blockOp_nonneg`, `semiHyponormal_blockOp_swap`,
  `semiHyponormal_blockOp_opRealPart`, `thm_semiHyponormal_neg_le_opRealPart_le`.
* `(α, β)`-normal block characterization and geometric-mean bounds:
  `thm_alphaBetaNormal_block_iff`, `alphaBetaNormal_blockOp_pair`,
  `alphaBetaNormal_blockOp_opGeometricMean`, `thm_alphaBetaNormal_neg_le_opRealPart_le`.
* Real-part bounds, weighted geometric and arithmetic mean bounds, and modulus comparison:
  `alphaBetaNormal_neg_le_opRealPart_le_adjoint_modulus`,
  `alphaBetaNormal_neg_le_opRealPart_le_modulus`, `thm_alphaBetaNormal_realPart_le`,
  `thm_alphaBetaNormal_weightedGeometricMean`, `thm_alphaBetaNormal_weightedArithmeticMean`,
  `thm_alphaBetaNormal_abs_opRealPart_le_modulus`,
  `thm_alphaBetaNormal_abs_opRealPart_le_adjoint_modulus`,
  `thm_alphaBetaNormal_abs_opRealPart_le`.

## Source correspondence

Corresponds to the operator-order part of Section 2.1 (`main.tex:221-461`, `arXiv:2212.06382v2`):
* `\label{03}`, `\eqref{7}` (`main.tex:223-240`): `prop_semiHyponormal_blockOp`,
  `isStarNormal_blockOp_nonneg`.
* `\label{3}`, `\eqref{29}`, `\eqref{30}` (`main.tex:252-283`):
  `semiHyponormal_blockOp_swap`, `semiHyponormal_blockOp_opRealPart`,
  `thm_semiHyponormal_neg_le_opRealPart_le`.
* Block characterization (`main.tex:319-361`): `thm_alphaBetaNormal_block_iff`.
* `\label{28}`, `\eqref{17}`, `\eqref{27}` (`main.tex:367-410`):
  `alphaBetaNormal_blockOp_pair`, `alphaBetaNormal_blockOp_opGeometricMean`,
  `thm_alphaBetaNormal_neg_le_opRealPart_le`.
* `\label{thm_real_del}` (`main.tex:423-436`) and weighted mean extensions:
  `alphaBetaNormal_neg_le_opRealPart_le_adjoint_modulus`,
  `alphaBetaNormal_neg_le_opRealPart_le_modulus`, `thm_alphaBetaNormal_realPart_le`,
  `thm_alphaBetaNormal_weightedGeometricMean`, `thm_alphaBetaNormal_weightedArithmeticMean`.
* `\label{15}` (`main.tex:441-461`):
  `thm_alphaBetaNormal_abs_opRealPart_le_modulus`,
  `thm_alphaBetaNormal_abs_opRealPart_le_adjoint_modulus`,
  `thm_alphaBetaNormal_abs_opRealPart_le`.
-/

public section

noncomputable section

open Complex ContinuousLinearMap
open scoped ComplexOrder ComplexStarModule InnerProduct InnerProductSpace

namespace Papers.arxiv_2212_06382

section Helpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma ofReal_smul_nonneg {c : ℝ} (hc : 0 ≤ c) {A : H →L[ℂ] H} (hA : 0 ≤ A) :
    0 ≤ (c : ℂ) • A :=
  nonneg_iff_isPositive.mpr
    ((nonneg_iff_isPositive.mp hA).smul_of_nonneg (RCLike.ofReal_nonneg.mpr hc))

omit [CompleteSpace H] in
private lemma ofReal_smul_le_ofReal_smul {c : ℝ} (hc : 0 ≤ c) {A B : H →L[ℂ] H} (hAB : A ≤ B) :
    (c : ℂ) • A ≤ (c : ℂ) • B := by
  rw [ContinuousLinearMap.le_def, ← smul_sub]
  exact (le_def.mp hAB).smul_of_nonneg (RCLike.ofReal_nonneg.mpr hc)

private lemma isSelfAdjoint_ofReal_smul {c : ℝ} {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    IsSelfAdjoint ((c : ℂ) • A) := by
  change ((c : ℂ) • A)† = (c : ℂ) • A
  rw [← star_eq_adjoint, star_smul, Complex.star_def, Complex.conj_ofReal,
    star_eq_adjoint, hA.adjoint_eq]

private lemma isSelfAdjoint_sq_of_isSelfAdjoint {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    IsSelfAdjoint (A ^ 2) := by
  change (A ∘L A)† = A ∘L A
  rw [adjoint_comp, hA.adjoint_eq]

private lemma sq_nonneg_of_isSelfAdjoint {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    0 ≤ A ^ 2 := by
  rw [pow_two, ContinuousLinearMap.mul_def]
  calc
    (0 : H →L[ℂ] H) ≤ A† ∘L A :=
      nonneg_iff_isPositive.mpr (ContinuousLinearMap.isPositive_adjoint_comp_self A)
    _ = A ∘L A := by rw [hA.adjoint_eq]

omit [CompleteSpace H] in
private lemma neg_le_of_nonneg {A B : H →L[ℂ] H} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    -A ≤ B := by
  have h1 : -A ≤ 0 := neg_nonpos.mpr hA
  exact le_trans h1 hB

private lemma half_blockOp_add_swap_nonneg {A C : H →L[ℂ] H}
    (h : 0 ≤ blockOp A (C†) C A) :
    0 ≤ blockOp A (ℜ C : H →L[ℂ] H) (ℜ C : H →L[ℂ] H) A := by
  have hswap : 0 ≤ blockOp A C (C†) A := (lemma1_blockOp_swap A A C).mpr h
  have hsum : 0 ≤ blockOp (A + A) (C† + C) (C + C†) (A + A) := by
    rw [blockOp_add]
    exact add_nonneg h hswap
  have hhalf := ofReal_smul_nonneg (c := (2⁻¹ : ℝ)) (by norm_num) hsum
  rw [← blockOp_smul] at hhalf
  have hA : ((2⁻¹ : ℝ) : ℂ) • (A + A) = A := by
    rw [← two_smul ℂ A, smul_smul]
    norm_num
  have hhalf' : ((2⁻¹ : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    push_cast
    norm_num
  have hC1 : ((2⁻¹ : ℝ) : ℂ) • (C + C†) = (ℜ C : H →L[ℂ] H) := by
    rw [PaperLib.ContinuousLinearMap.realPart_eq_half_add_adjoint, hhalf']
  have hC2 : ((2⁻¹ : ℝ) : ℂ) • (C† + C) = (ℜ C : H →L[ℂ] H) := by
    rw [add_comm, PaperLib.ContinuousLinearMap.realPart_eq_half_add_adjoint, hhalf']
  rwa [hA, hC1, hC2] at hhalf

private lemma sqrt_ofReal_sq_smul_sq {c : ℝ} (hc : 0 ≤ c) {A : H →L[ℂ] H} (hA : 0 ≤ A) :
    CFC.sqrt (((c ^ 2 : ℝ) : ℂ) • (A ^ 2)) = (c : ℂ) • A := by
  have hA_sa : A† = A := hA.isSelfAdjoint.adjoint_eq
  have hpos : ((c : ℂ) • A).IsPositive :=
    (nonneg_iff_isPositive.mp hA).smul_of_nonneg (RCLike.ofReal_nonneg.mpr hc)
  have hm := hpos.modulus_eq
  rw [ContinuousLinearMap.modulus_eq_sqrt] at hm
  have hmul : ((c : ℂ) • A)† ∘L ((c : ℂ) • A) = ((c ^ 2 : ℝ) : ℂ) • (A ^ 2) := by
    rw [← star_eq_adjoint, star_smul, Complex.star_def, Complex.conj_ofReal, star_eq_adjoint,
      hA_sa, smul_comp, comp_smul, smul_smul, ← sq, ← Complex.ofReal_pow,
      ← ContinuousLinearMap.mul_def, ← pow_two]
  rwa [hmul] at hm

end Helpers

section SemiHyponormal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A semi-hyponormal operator satisfies the `2 × 2` block positivity inequality
`0 ≤ blockOp |T| T^* T |T|`. -/
theorem prop_semiHyponormal_blockOp {T : H →L[ℂ] H} (hT : SemiHyponormal T) :
    0 ≤ blockOp T.modulus (T†) T T.modulus := by
  rw [lemma3_blockOp_nonneg_iff_sq T.modulus_nonneg T.modulus_nonneg T]
  intro x y
  have hmod : (⟪(T†).modulus y, y⟫_ℂ).re ≤ (⟪T.modulus y, y⟫_ℂ).re := by
    simpa [RCLike.re_to_complex] using re_inner_le_of_le ((semiHyponormal_iff T).mp hT) y
  have hx : 0 ≤ (⟪T.modulus x, x⟫_ℂ).re := by
    simpa [RCLike.re_to_complex] using T.isPositive_modulus.re_inner_nonneg_left x
  calc
    ‖⟪T x, y⟫_ℂ‖ ^ 2 ≤ (⟪T.modulus x, x⟫_ℂ).re * (⟪(T†).modulus y, y⟫_ℂ).re :=
      sq_norm_inner_le_modulus T x y
    _ ≤ (⟪T.modulus x, x⟫_ℂ).re * (⟪T.modulus y, y⟫_ℂ).re := by gcongr

/-- Specialization to normal operators: `0 ≤ blockOp |T| T^* T |T|`. -/
theorem isStarNormal_blockOp_nonneg {T : H →L[ℂ] H} (hT : IsStarNormal T) :
    0 ≤ blockOp T.modulus (T†) T T.modulus :=
  prop_semiHyponormal_blockOp (semiHyponormal_of_isStarNormal hT)

/-- Swapped `2 × 2` block positivity `0 ≤ blockOp |T| T T^* |T|` for a semi-hyponormal
operator. -/
theorem semiHyponormal_blockOp_swap {T : H →L[ℂ] H} (hT : SemiHyponormal T) :
    0 ≤ blockOp T.modulus T (T†) T.modulus :=
  (lemma1_blockOp_swap T.modulus T.modulus T).mpr (prop_semiHyponormal_blockOp hT)

/-- Real-part `2 × 2` block positivity `0 ≤ blockOp |T| (\mathcal{R}T) (\mathcal{R}T) |T|` for a
semi-hyponormal operator. -/
theorem semiHyponormal_blockOp_opRealPart {T : H →L[ℂ] H} (hT : SemiHyponormal T) :
    0 ≤ blockOp T.modulus (ℜ T : H →L[ℂ] H) (ℜ T : H →L[ℂ] H) T.modulus :=
  half_blockOp_add_swap_nonneg (prop_semiHyponormal_blockOp hT)

/-- Two-sided Loewner inequality `± \mathcal{R}T ≤ |T|` for a semi-hyponormal operator. -/
theorem thm_semiHyponormal_neg_le_opRealPart_le {T : H →L[ℂ] H} (hT : SemiHyponormal T) :
    -T.modulus ≤ (ℜ T : H →L[ℂ] H) ∧ (ℜ T : H →L[ℂ] H) ≤ T.modulus := by
  have h := lemma2_neg_opGeometricMean_le (ℜ T).2 (semiHyponormal_blockOp_opRealPart hT)
  rw [opGeometricMean_self T.modulus_nonneg] at h
  exact h.2.2

end SemiHyponormal

section AlphaBetaNormalInequalities

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Block-operator characterization of `(α, β)`-normality for `0 < α ≤ 1 ≤ β`, without
invertibility assumptions on `|T|` or `|T^*|`. -/
theorem thm_alphaBetaNormal_block_iff {α β : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hβ1 : 1 ≤ β)
    (T : H →L[ℂ] H) :
    (0 ≤ blockOp (((α⁻¹ ^ 2 : ℝ) : ℂ) • (T†).modulus ^ 2) (T.modulus ^ 2) (T.modulus ^ 2)
        (((α⁻¹ ^ 2 : ℝ) : ℂ) • (T†).modulus ^ 2) ∧
      0 ≤ blockOp (((β ^ 2 : ℝ) : ℂ) • T.modulus ^ 2) ((T†).modulus ^ 2) ((T†).modulus ^ 2)
        (((β ^ 2 : ℝ) : ℂ) • T.modulus ^ 2)) ↔
      AlphaBetaNormal α β T := by
  have hT2_sa : IsSelfAdjoint (T.modulus ^ 2) :=
    isSelfAdjoint_sq_of_isSelfAdjoint T.isSelfAdjoint_modulus
  have hTs2_sa : IsSelfAdjoint ((T†).modulus ^ 2) :=
    isSelfAdjoint_sq_of_isSelfAdjoint (T†).isSelfAdjoint_modulus
  have hT2_nn : 0 ≤ T.modulus ^ 2 := sq_nonneg_of_isSelfAdjoint T.isSelfAdjoint_modulus
  have hTs2_nn : 0 ≤ (T†).modulus ^ 2 := sq_nonneg_of_isSelfAdjoint (T†).isSelfAdjoint_modulus
  have hA1_sa : IsSelfAdjoint (((α⁻¹ ^ 2 : ℝ) : ℂ) • (T†).modulus ^ 2) :=
    isSelfAdjoint_ofReal_smul hTs2_sa
  have hA2_sa : IsSelfAdjoint (((β ^ 2 : ℝ) : ℂ) • T.modulus ^ 2) :=
    isSelfAdjoint_ofReal_smul hT2_sa
  have hA1_nn : 0 ≤ ((α⁻¹ ^ 2 : ℝ) : ℂ) • (T†).modulus ^ 2 :=
    ofReal_smul_nonneg (sq_nonneg _) hTs2_nn
  have hA2_nn : 0 ≤ ((β ^ 2 : ℝ) : ℂ) • T.modulus ^ 2 :=
    ofReal_smul_nonneg (sq_nonneg _) hT2_nn
  constructor
  · rintro ⟨hblk1, hblk2⟩
    have h1 := (neg_le_and_le_iff_blockOp_nonneg hA1_sa hT2_sa).mpr hblk1
    have h2 := (neg_le_and_le_iff_blockOp_nonneg hA2_sa hTs2_sa).mpr hblk2
    have hlow_scaled := ofReal_smul_le_ofReal_smul (sq_nonneg α) h1.2
    have hlow : ((α ^ 2 : ℝ) : ℂ) • T.modulus ^ 2 ≤ (T†).modulus ^ 2 := by
      rw [smul_smul, ← Complex.ofReal_mul, show α ^ 2 * α⁻¹ ^ 2 = 1 by field_simp [hα.ne'],
        Complex.ofReal_one, one_smul] at hlow_scaled
      exact hlow_scaled
    exact (alphaBetaNormal_iff α β T).mpr ⟨hα, hα1, hβ1, hlow, h2.2⟩
  · intro h
    refine ⟨?_, ?_⟩
    · refine (neg_le_and_le_iff_blockOp_nonneg hA1_sa hT2_sa).mp ?_
      exact ⟨neg_le_of_nonneg hA1_nn hT2_nn, h.modulus_sq_le_inv_sq_smul⟩
    · refine (neg_le_and_le_iff_blockOp_nonneg hA2_sa hTs2_sa).mp ?_
      exact ⟨neg_le_of_nonneg hA2_nn hTs2_nn, h.upper⟩

/-- Intermediate `2 × 2` block-positivity inequalities `\eqref{17}` for an `(α, β)`-normal
operator. -/
theorem alphaBetaNormal_blockOp_pair {α β : ℝ} {T : H →L[ℂ] H}
    (h : AlphaBetaNormal α β T) :
    0 ≤ blockOp (((α⁻¹ ^ (2⁻¹ : ℝ) : ℝ) : ℂ) • (T†).modulus) (T†) T
        (((α⁻¹ ^ (2⁻¹ : ℝ) : ℝ) : ℂ) • (T†).modulus) ∧
      0 ≤ blockOp (((β ^ (2⁻¹ : ℝ) : ℝ) : ℂ) • T.modulus) (T†) T
        (((β ^ (2⁻¹ : ℝ) : ℝ) : ℂ) • T.modulus) := by
  have hα : 0 < α := h.pos_left
  have hβ : 0 < β := lt_of_lt_of_le zero_lt_one h.one_le
  have hc1_nn : 0 ≤ α⁻¹ ^ (2⁻¹ : ℝ) := Real.rpow_nonneg (inv_nonneg.mpr hα.le) _
  have hc2_nn : 0 ≤ β ^ (2⁻¹ : ℝ) := Real.rpow_nonneg hβ.le _
  have hA1_nn : 0 ≤ ((α⁻¹ ^ (2⁻¹ : ℝ) : ℝ) : ℂ) • (T†).modulus :=
    ofReal_smul_nonneg hc1_nn (T†).modulus_nonneg
  have hA2_nn : 0 ≤ ((β ^ (2⁻¹ : ℝ) : ℝ) : ℂ) • T.modulus :=
    ofReal_smul_nonneg hc2_nn T.modulus_nonneg
  refine ⟨?_, ?_⟩
  · rw [blockOp_nonneg_iff_norm_inner_sq_le hA1_nn hA1_nn T]
    intro x y
    have hle_x : (⟪T.modulus x, x⟫_ℂ).re ≤ α⁻¹ * (⟪(T†).modulus x, x⟫_ℂ).re := by
      have hre := re_inner_le_of_le h.modulus_le_inv_smul x
      rw [smul_apply, inner_smul_left, ← Complex.ofReal_inv, Complex.conj_ofReal,
        RCLike.re_to_complex, RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero] at hre
      exact hre
    have hy_nn : 0 ≤ (⟪(T†).modulus y, y⟫_ℂ).re := by
      simpa [RCLike.re_to_complex] using (T†).isPositive_modulus.re_inner_nonneg_left y
    have hc1_sq : α⁻¹ ^ (2⁻¹ : ℝ) * α⁻¹ ^ (2⁻¹ : ℝ) = α⁻¹ := by
      rw [← Real.rpow_add (inv_pos.mpr hα)]
      norm_num
    calc
      ‖⟪T x, y⟫_ℂ‖ ^ 2 ≤ (⟪T.modulus x, x⟫_ℂ).re * (⟪(T†).modulus y, y⟫_ℂ).re :=
        sq_norm_inner_le_modulus T x y
      _ ≤ (α⁻¹ * (⟪(T†).modulus x, x⟫_ℂ).re) * (⟪(T†).modulus y, y⟫_ℂ).re := by gcongr
      _ = (α⁻¹ ^ (2⁻¹ : ℝ) * (⟪(T†).modulus x, x⟫_ℂ).re) *
          (α⁻¹ ^ (2⁻¹ : ℝ) * (⟪(T†).modulus y, y⟫_ℂ).re) := by
        conv_lhs => rw [← hc1_sq]
        ring
      _ = RCLike.re ⟪(((α⁻¹ ^ (2⁻¹ : ℝ) : ℝ) : ℂ) • (T†).modulus) x, x⟫_ℂ *
          RCLike.re ⟪(((α⁻¹ ^ (2⁻¹ : ℝ) : ℝ) : ℂ) • (T†).modulus) y, y⟫_ℂ := by
        simp only [smul_apply, inner_smul_left, Complex.conj_ofReal, RCLike.re_to_complex,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  · rw [blockOp_nonneg_iff_norm_inner_sq_le hA2_nn hA2_nn T]
    intro x y
    have hle_y : (⟪(T†).modulus y, y⟫_ℂ).re ≤ β * (⟪T.modulus y, y⟫_ℂ).re := by
      have hre := re_inner_le_of_le h.modulus_upper y
      simp only [smul_apply, inner_smul_left, Complex.conj_ofReal, RCLike.re_to_complex,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
      exact hre
    have hx_nn : 0 ≤ (⟪T.modulus x, x⟫_ℂ).re := by
      simpa [RCLike.re_to_complex] using T.isPositive_modulus.re_inner_nonneg_left x
    have hc2_sq : β ^ (2⁻¹ : ℝ) * β ^ (2⁻¹ : ℝ) = β := by
      rw [← Real.rpow_add hβ]
      norm_num
    calc
      ‖⟪T x, y⟫_ℂ‖ ^ 2 ≤ (⟪T.modulus x, x⟫_ℂ).re * (⟪(T†).modulus y, y⟫_ℂ).re :=
        sq_norm_inner_le_modulus T x y
      _ ≤ (⟪T.modulus x, x⟫_ℂ).re * (β * (⟪T.modulus y, y⟫_ℂ).re) := by gcongr
      _ = (β ^ (2⁻¹ : ℝ) * (⟪T.modulus x, x⟫_ℂ).re) *
          (β ^ (2⁻¹ : ℝ) * (⟪T.modulus y, y⟫_ℂ).re) := by
        conv_lhs => rw [← hc2_sq]
        ring
      _ = RCLike.re ⟪(((β ^ (2⁻¹ : ℝ) : ℝ) : ℂ) • T.modulus) x, x⟫_ℂ *
          RCLike.re ⟪(((β ^ (2⁻¹ : ℝ) : ℝ) : ℂ) • T.modulus) y, y⟫_ℂ := by
        simp only [smul_apply, inner_smul_left, Complex.conj_ofReal, RCLike.re_to_complex,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Intermediate geometric-mean `2 × 2` block positivity `\eqref{27}` for an `(α, β)`-normal
operator. -/
theorem alphaBetaNormal_blockOp_opGeometricMean {α β : ℝ} {T : H →L[ℂ] H}
    (h : AlphaBetaNormal α β T) :
    0 ≤ blockOp ((((β / α) ^ (4⁻¹ : ℝ) : ℝ) : ℂ) • opGeometricMean T.modulus (T†).modulus)
        (T†) T
        ((((β / α) ^ (4⁻¹ : ℝ) : ℝ) : ℂ) • opGeometricMean T.modulus (T†).modulus) := by
  have hα : 0 < α := h.pos_left
  have hβ : 0 < β := lt_of_lt_of_le zero_lt_one h.one_le
  have ⟨h17a, h17b⟩ := alphaBetaNormal_blockOp_pair h
  have h17a' : 0 ≤ blockOp (((α⁻¹ ^ (2⁻¹ : ℝ) : ℝ) : ℂ) • (T†).modulus) (T†) ((T†)†)
      (((α⁻¹ ^ (2⁻¹ : ℝ) : ℝ) : ℂ) • (T†).modulus) := by
    simpa only [adjoint_adjoint] using h17a
  have h17b' : 0 ≤ blockOp (((β ^ (2⁻¹ : ℝ) : ℝ) : ℂ) • T.modulus) (T†) ((T†)†)
      (((β ^ (2⁻¹ : ℝ) : ℝ) : ℂ) • T.modulus) := by
    simpa only [adjoint_adjoint] using h17b
  have hgm := lemma5_blockOp_opGeometricMean h17a' h17b'
  rw [adjoint_adjoint] at hgm
  have hsmul :
      opGeometricMean (((α⁻¹ ^ (2⁻¹ : ℝ) : ℝ) : ℂ) • (T†).modulus)
          (((β ^ (2⁻¹ : ℝ) : ℝ) : ℂ) • T.modulus) =
        ((Real.sqrt (α⁻¹ ^ (2⁻¹ : ℝ) * β ^ (2⁻¹ : ℝ)) : ℝ) : ℂ) •
          opGeometricMean (T†).modulus T.modulus :=
    opGeometricMean_smul_ofReal (Real.rpow_nonneg (inv_nonneg.mpr hα.le) (2⁻¹ : ℝ))
      (Real.rpow_nonneg hβ.le (2⁻¹ : ℝ)) (T†).modulus_nonneg T.modulus_nonneg
  rw [hsmul, opGeometricMean_comm (T†).modulus T.modulus] at hgm
  have hcoeff : Real.sqrt (α⁻¹ ^ (2⁻¹ : ℝ) * β ^ (2⁻¹ : ℝ)) = (β / α) ^ (4⁻¹ : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.mul_rpow (inv_nonneg.mpr hα.le) hβ.le,
      ← Real.rpow_mul (by positivity)]
    congr 1
    · rw [div_eq_mul_inv, mul_comm]
    · norm_num
  rwa [hcoeff] at hgm

/-- Geometric-mean two-sided real-part inequality for an `(α, β)`-normal operator:
`± \mathcal{R}T ≤ (β / α)^{1/4} (|T| ♯ |T^*|)`. -/
theorem thm_alphaBetaNormal_neg_le_opRealPart_le {α β : ℝ} {T : H →L[ℂ] H}
    (h : AlphaBetaNormal α β T) :
    -((((β / α) ^ (4⁻¹ : ℝ) : ℝ) : ℂ) • opGeometricMean T.modulus (T†).modulus) ≤
        (ℜ T : H →L[ℂ] H) ∧
      (ℜ T : H →L[ℂ] H) ≤
        ((((β / α) ^ (4⁻¹ : ℝ) : ℝ) : ℂ) • opGeometricMean T.modulus (T†).modulus) := by
  have hα : 0 < α := h.pos_left
  have hβ : 0 < β := lt_of_lt_of_le zero_lt_one h.one_le
  have hblk := half_blockOp_add_swap_nonneg (alphaBetaNormal_blockOp_opGeometricMean h)
  have hM_nn : 0 ≤ ((((β / α) ^ (4⁻¹ : ℝ) : ℝ) : ℂ) • opGeometricMean T.modulus (T†).modulus) :=
    ofReal_smul_nonneg (Real.rpow_nonneg (div_nonneg hβ.le hα.le) _) (opGeometricMean_nonneg _ _)
  have hres := lemma2_neg_opGeometricMean_le (ℜ T).2 hblk
  rw [opGeometricMean_self hM_nn] at hres
  exact hres.2.2

/-- Two-sided bound `± \mathcal{R}T ≤ α^{-1/2} |T^*|` (`\eqref{01}`) for an `(α, β)`-normal
operator. -/
theorem alphaBetaNormal_neg_le_opRealPart_le_adjoint_modulus {α β : ℝ} {T : H →L[ℂ] H}
    (h : AlphaBetaNormal α β T) :
    -(((α⁻¹ ^ (2⁻¹ : ℝ) : ℝ) : ℂ) • (T†).modulus) ≤ (ℜ T : H →L[ℂ] H) ∧
      (ℜ T : H →L[ℂ] H) ≤ ((α⁻¹ ^ (2⁻¹ : ℝ) : ℝ) : ℂ) • (T†).modulus := by
  have hα : 0 < α := h.pos_left
  have hA_nn : 0 ≤ ((α⁻¹ ^ (2⁻¹ : ℝ) : ℝ) : ℂ) • (T†).modulus :=
    ofReal_smul_nonneg (Real.rpow_nonneg (inv_nonneg.mpr hα.le) _) (T†).modulus_nonneg
  have hblk := half_blockOp_add_swap_nonneg (alphaBetaNormal_blockOp_pair h).1
  have hres := lemma2_neg_opGeometricMean_le (ℜ T).2 hblk
  rw [opGeometricMean_self hA_nn] at hres
  exact hres.2.2

/-- Two-sided bound `± \mathcal{R}T ≤ β^{1/2} |T|` (`\eqref{02}`) for an `(α, β)`-normal
operator. -/
theorem alphaBetaNormal_neg_le_opRealPart_le_modulus {α β : ℝ} {T : H →L[ℂ] H}
    (h : AlphaBetaNormal α β T) :
    -(((β ^ (2⁻¹ : ℝ) : ℝ) : ℂ) • T.modulus) ≤ (ℜ T : H →L[ℂ] H) ∧
      (ℜ T : H →L[ℂ] H) ≤ ((β ^ (2⁻¹ : ℝ) : ℝ) : ℂ) • T.modulus := by
  have hβ : 0 < β := lt_of_lt_of_le zero_lt_one h.one_le
  have hA_nn : 0 ≤ ((β ^ (2⁻¹ : ℝ) : ℝ) : ℂ) • T.modulus :=
    ofReal_smul_nonneg (Real.rpow_nonneg hβ.le _) T.modulus_nonneg
  have hblk := half_blockOp_add_swap_nonneg (alphaBetaNormal_blockOp_pair h).2
  have hres := lemma2_neg_opGeometricMean_le (ℜ T).2 hblk
  rw [opGeometricMean_self hA_nn] at hres
  exact hres.2.2

/-- Two-sided real-part bounds for an `(α, β)`-normal operator:
`± \mathcal{R}T ≤ β^{1/2} |T|` and `± \mathcal{R}T ≤ α^{-1/2} |T^*|`. -/
theorem thm_alphaBetaNormal_realPart_le {α β : ℝ} {T : H →L[ℂ] H}
    (h : AlphaBetaNormal α β T) :
    (-(((β ^ (2⁻¹ : ℝ) : ℝ) : ℂ) • T.modulus) ≤ (ℜ T : H →L[ℂ] H) ∧
        (ℜ T : H →L[ℂ] H) ≤ ((β ^ (2⁻¹ : ℝ) : ℝ) : ℂ) • T.modulus) ∧
      (-(((α⁻¹ ^ (2⁻¹ : ℝ) : ℝ) : ℂ) • (T†).modulus) ≤ (ℜ T : H →L[ℂ] H) ∧
        (ℜ T : H →L[ℂ] H) ≤ ((α⁻¹ ^ (2⁻¹ : ℝ) : ℝ) : ℂ) • (T†).modulus) :=
  ⟨alphaBetaNormal_neg_le_opRealPart_le_modulus h,
    alphaBetaNormal_neg_le_opRealPart_le_adjoint_modulus h⟩

/-- Weighted geometric-mean inequality for `(α, β)`-normal operators (`t ∈ [0, 1]`):
`± \mathcal{R}T ≤ α^{-t/2} β^{(1 - t)/2} (|T| ♯_t |T^*|)`. -/
theorem thm_alphaBetaNormal_weightedGeometricMean {α β t : ℝ} {T : H →L[ℂ] H}
    (h : AlphaBetaNormal α β T) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    -(((α ^ (-(t / 2)) * β ^ ((1 - t) / 2) : ℝ) : ℂ) •
        weightedGeometricMean t T.modulus (T†).modulus) ≤ (ℜ T : H →L[ℂ] H) ∧
      (ℜ T : H →L[ℂ] H) ≤ ((α ^ (-(t / 2)) * β ^ ((1 - t) / 2) : ℝ) : ℂ) •
        weightedGeometricMean t T.modulus (T†).modulus := by
  have hα : 0 < α := h.pos_left
  have hβ : 0 < β := lt_of_lt_of_le zero_lt_one h.one_le
  have ⟨hneg1, hle1⟩ := alphaBetaNormal_neg_le_opRealPart_le_modulus h
  have ⟨hneg2, hle2⟩ := alphaBetaNormal_neg_le_opRealPart_le_adjoint_modulus h
  have hgm := neg_le_and_le_weightedGeometricMean_of_le ht (ℜ T).2
    hneg1 hle1 hneg2 hle2
  have hsmul :
      weightedGeometricMean t (((β ^ (2⁻¹ : ℝ) : ℝ) : ℂ) • T.modulus)
          (((α⁻¹ ^ (2⁻¹ : ℝ) : ℝ) : ℂ) • (T†).modulus) =
        (((β ^ (2⁻¹ : ℝ)) ^ (1 - t) * (α⁻¹ ^ (2⁻¹ : ℝ)) ^ t : ℝ) : ℂ) •
          weightedGeometricMean t T.modulus (T†).modulus :=
    weightedGeometricMean_smul_ofReal ht (Real.rpow_nonneg hβ.le (2⁻¹ : ℝ))
      (Real.rpow_nonneg (inv_nonneg.mpr hα.le) (2⁻¹ : ℝ))
      T.modulus_nonneg (T†).modulus_nonneg
  rw [hsmul] at hgm
  have hcoeff : (β ^ (2⁻¹ : ℝ)) ^ (1 - t) * (α⁻¹ ^ (2⁻¹ : ℝ)) ^ t =
      α ^ (-(t / 2)) * β ^ ((1 - t) / 2) := by
    have h1 : (β ^ (2⁻¹ : ℝ)) ^ (1 - t) = β ^ ((1 - t) / 2) := by
      rw [← Real.rpow_mul hβ.le]
      congr 1
      ring
    have h2 : (α⁻¹ ^ (2⁻¹ : ℝ)) ^ t = α ^ (-(t / 2)) := by
      rw [← Real.rpow_mul (inv_nonneg.mpr hα.le), Real.inv_rpow hα.le,
        ← Real.rpow_neg hα.le]
      congr 1
      ring
    rw [h1, h2, mul_comm]
  rwa [hcoeff] at hgm

/-- Weighted arithmetic-mean inequality for `(α, β)`-normal operators (`t ∈ [0, 1]`):
`± \mathcal{R}T ≤ (β^{1/2} |T|) ∇_t (α^{-1/2} |T^*|)`. -/
theorem thm_alphaBetaNormal_weightedArithmeticMean {α β t : ℝ} {T : H →L[ℂ] H}
    (h : AlphaBetaNormal α β T) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    -weightedArithmeticMean t (((β ^ (2⁻¹ : ℝ) : ℝ) : ℂ) • T.modulus)
        (((α⁻¹ ^ (2⁻¹ : ℝ) : ℝ) : ℂ) • (T†).modulus) ≤ (ℜ T : H →L[ℂ] H) ∧
      (ℜ T : H →L[ℂ] H) ≤ weightedArithmeticMean t (((β ^ (2⁻¹ : ℝ) : ℝ) : ℂ) • T.modulus)
        (((α⁻¹ ^ (2⁻¹ : ℝ) : ℝ) : ℂ) • (T†).modulus) := by
  have ⟨hneg1, hle1⟩ := alphaBetaNormal_neg_le_opRealPart_le_modulus h
  have ⟨hneg2, hle2⟩ := alphaBetaNormal_neg_le_opRealPart_le_adjoint_modulus h
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have ht0 : 0 ≤ t := ht.1
  have hsum_R :
      ((1 - t : ℝ) : ℂ) • (ℜ T : H →L[ℂ] H) + (t : ℂ) • (ℜ T : H →L[ℂ] H) =
        (ℜ T : H →L[ℂ] H) := by
    rw [← add_smul, ← Complex.ofReal_add, sub_add_cancel, Complex.ofReal_one, one_smul]
  have hupper : (ℜ T : H →L[ℂ] H) ≤ weightedArithmeticMean t
      (((β ^ (2⁻¹ : ℝ) : ℝ) : ℂ) • T.modulus)
      (((α⁻¹ ^ (2⁻¹ : ℝ) : ℝ) : ℂ) • (T†).modulus) := by
    rw [weightedArithmeticMean_def, ← hsum_R]
    exact add_le_add (ofReal_smul_le_ofReal_smul ht1 hle1) (ofReal_smul_le_ofReal_smul ht0 hle2)
  have hlower : -weightedArithmeticMean t
      (((β ^ (2⁻¹ : ℝ) : ℝ) : ℂ) • T.modulus)
      (((α⁻¹ ^ (2⁻¹ : ℝ) : ℝ) : ℂ) • (T†).modulus) ≤ (ℜ T : H →L[ℂ] H) := by
    rw [weightedArithmeticMean_def, neg_add, ← hsum_R]
    have h1 := ofReal_smul_le_ofReal_smul ht1 hneg1
    have h2 := ofReal_smul_le_ofReal_smul ht0 hneg2
    rw [smul_neg] at h1 h2
    exact add_le_add h1 h2
  exact ⟨hlower, hupper⟩

/-- Modulus comparison `|\mathcal{R}T| ≤ \sqrt{(1 + β^2) / 2} |T|` for an `(α, β)`-normal
operator. -/
theorem thm_alphaBetaNormal_abs_opRealPart_le_modulus {α β : ℝ} {T : H →L[ℂ] H}
    (h : AlphaBetaNormal α β T) :
    (ℜ T : H →L[ℂ] H).modulus ≤ (Real.sqrt ((1 + β ^ 2) / 2) : ℂ) • T.modulus := by
  have hR_mod : (ℜ T : H →L[ℂ] H).modulus = CFC.sqrt ((ℜ T : H →L[ℂ] H) ^ 2) := by
    rw [modulus_eq_sqrt, (ℜ T).2.adjoint_eq, ← ContinuousLinearMap.mul_def, ← pow_two]
  have hI_nn : 0 ≤ (ℑ T : H →L[ℂ] H) ^ 2 := sq_nonneg_of_isSelfAdjoint (ℑ T).2
  have hsq_le :
      (ℜ T : H →L[ℂ] H) ^ 2 ≤ ((2⁻¹ : ℝ) : ℂ) • (T.modulus ^ 2 + (T†).modulus ^ 2) := by
    rw [← realPart_sq_add_imaginaryPart_sq_modulus]
    exact le_add_of_nonneg_right hI_nn
  have hsum_le :
      T.modulus ^ 2 + (T†).modulus ^ 2 ≤ ((1 + β ^ 2 : ℝ) : ℂ) • (T.modulus ^ 2) := by
    have h1 := add_le_add (le_refl (T.modulus ^ 2)) h.upper
    have h2 : T.modulus ^ 2 + ((β ^ 2 : ℝ) : ℂ) • (T.modulus ^ 2) =
        ((1 + β ^ 2 : ℝ) : ℂ) • (T.modulus ^ 2) := by
      rw [Complex.ofReal_add, Complex.ofReal_one, add_smul, one_smul]
    rwa [h2] at h1
  have hscaled :=
    le_trans hsq_le (ofReal_smul_le_ofReal_smul (by norm_num : (0 : ℝ) ≤ 2⁻¹) hsum_le)
  have hc_nn : 0 ≤ (1 + β ^ 2) / 2 := by positivity
  have hc_eq : ((2⁻¹ : ℝ) : ℂ) • (((1 + β ^ 2 : ℝ) : ℂ) • (T.modulus ^ 2)) =
      (((Real.sqrt ((1 + β ^ 2) / 2) ^ 2 : ℝ) : ℂ)) • (T.modulus ^ 2) := by
    rw [smul_smul, ← Complex.ofReal_mul, Real.sq_sqrt hc_nn]
    congr 2
    ring
  rw [hc_eq] at hscaled
  rw [hR_mod]
  calc
    CFC.sqrt ((ℜ T : H →L[ℂ] H) ^ 2)
        ≤ CFC.sqrt (((Real.sqrt ((1 + β ^ 2) / 2) ^ 2 : ℝ) : ℂ) • (T.modulus ^ 2)) :=
      CFC.sqrt_le_sqrt _ _ hscaled
    _ = (Real.sqrt ((1 + β ^ 2) / 2) : ℂ) • T.modulus :=
      sqrt_ofReal_sq_smul_sq (Real.sqrt_nonneg _) T.modulus_nonneg

/-- Modulus comparison `|\mathcal{R}T| ≤ \sqrt{(1 + α^2) / (2α^2)} |T^*|` for an
`(α, β)`-normal operator. -/
theorem thm_alphaBetaNormal_abs_opRealPart_le_adjoint_modulus {α β : ℝ} {T : H →L[ℂ] H}
    (h : AlphaBetaNormal α β T) :
    (ℜ T : H →L[ℂ] H).modulus ≤
      (Real.sqrt ((1 + α ^ 2) / (2 * α ^ 2)) : ℂ) • (T†).modulus := by
  have hα : 0 < α := h.pos_left
  have hR_mod : (ℜ T : H →L[ℂ] H).modulus = CFC.sqrt ((ℜ T : H →L[ℂ] H) ^ 2) := by
    rw [modulus_eq_sqrt, (ℜ T).2.adjoint_eq, ← ContinuousLinearMap.mul_def, ← pow_two]
  have hI_nn : 0 ≤ (ℑ T : H →L[ℂ] H) ^ 2 := sq_nonneg_of_isSelfAdjoint (ℑ T).2
  have hsq_le :
      (ℜ T : H →L[ℂ] H) ^ 2 ≤ ((2⁻¹ : ℝ) : ℂ) • (T.modulus ^ 2 + (T†).modulus ^ 2) := by
    rw [← realPart_sq_add_imaginaryPart_sq_modulus]
    exact le_add_of_nonneg_right hI_nn
  have hsum_le : T.modulus ^ 2 + (T†).modulus ^ 2 ≤
      ((α⁻¹ ^ 2 + 1 : ℝ) : ℂ) • ((T†).modulus ^ 2) := by
    have h1 := add_le_add h.modulus_sq_le_inv_sq_smul (le_refl ((T†).modulus ^ 2))
    have h2 : ((α⁻¹ ^ 2 : ℝ) : ℂ) • ((T†).modulus ^ 2) + (T†).modulus ^ 2 =
        ((α⁻¹ ^ 2 + 1 : ℝ) : ℂ) • ((T†).modulus ^ 2) := by
      rw [Complex.ofReal_add, Complex.ofReal_one, add_smul, one_smul]
    rwa [h2] at h1
  have hscaled :=
    le_trans hsq_le (ofReal_smul_le_ofReal_smul (by norm_num : (0 : ℝ) ≤ 2⁻¹) hsum_le)
  have hc_nn : 0 ≤ (1 + α ^ 2) / (2 * α ^ 2) := by positivity
  have hc_eq : ((2⁻¹ : ℝ) : ℂ) • (((α⁻¹ ^ 2 + 1 : ℝ) : ℂ) • ((T†).modulus ^ 2)) =
      (((Real.sqrt ((1 + α ^ 2) / (2 * α ^ 2)) ^ 2 : ℝ) : ℂ)) • ((T†).modulus ^ 2) := by
    rw [smul_smul, ← Complex.ofReal_mul, Real.sq_sqrt hc_nn]
    congr 2
    field_simp [hα.ne']
  rw [hc_eq] at hscaled
  rw [hR_mod]
  calc
    CFC.sqrt ((ℜ T : H →L[ℂ] H) ^ 2)
        ≤ CFC.sqrt (((Real.sqrt ((1 + α ^ 2) / (2 * α ^ 2)) ^ 2 : ℝ) : ℂ) •
            ((T†).modulus ^ 2)) := CFC.sqrt_le_sqrt _ _ hscaled
    _ = (Real.sqrt ((1 + α ^ 2) / (2 * α ^ 2)) : ℂ) • (T†).modulus :=
      sqrt_ofReal_sq_smul_sq (Real.sqrt_nonneg _) (T†).modulus_nonneg

/-- Combined modulus comparison for an `(α, β)`-normal operator:
`|\mathcal{R}T| ≤ \sqrt{(1 + α^2) / (2α^2)} |T^*|` and
`|\mathcal{R}T| ≤ \sqrt{(1 + β^2) / 2} |T|`. -/
theorem thm_alphaBetaNormal_abs_opRealPart_le {α β : ℝ} {T : H →L[ℂ] H}
    (h : AlphaBetaNormal α β T) :
    (ℜ T : H →L[ℂ] H).modulus ≤
        (Real.sqrt ((1 + α ^ 2) / (2 * α ^ 2)) : ℂ) • (T†).modulus ∧
      (ℜ T : H →L[ℂ] H).modulus ≤ (Real.sqrt ((1 + β ^ 2) / 2) : ℂ) • T.modulus :=
  ⟨thm_alphaBetaNormal_abs_opRealPart_le_adjoint_modulus h,
    thm_alphaBetaNormal_abs_opRealPart_le_modulus h⟩

end AlphaBetaNormalInequalities

end Papers.arxiv_2212_06382

end

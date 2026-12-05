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
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2212_06382.MixedSchwarz
import Papers.arxiv_2212_06382.SectionOneLemmas
import TauCeti.Analysis.InnerProductSpace.Positive.Basic

/-!
# Section 2.2: Two-Operator Order Inequalities for `arXiv:2212.06382v2`

This module formalizes the block-positivity and real/imaginary-part Loewner order inequalities of
Section 2.2 ("Two-operator inequalities") of Mohammad Sababheh and Hamid Reza Moradi,
*"New orders among Hilbert space operators"*, `arXiv:2212.06382v2`.

The singular-value and unitarily invariant seminorm bounds of Section 2.2 live in the sibling
module `Papers/arxiv_2212_06382/TwoOperatorSingularValues.lean`, and the valid positive-operator
complex-sum remarks live in `Papers/arxiv_2212_06382/TwoOperatorComplexSum.lean`.

All declarations live strictly in `namespace Papers.arxiv_2212_06382` under standard
Lean axioms.

## Main declarations

* Geometric-mean functional-calculus helpers: `opGeometricMean_cfc_sq_comp_self`,
  `opGeometricMean_cfc_sq_one`.
* Block positivity and real/imaginary-part order bounds (`\label{6}`–`\eqref{19}`):
  `lemma_twoOp_block_nonneg`, `blockOp_modulus_sq_comp_nonneg`,
  `blockOp_opGeometricMean_comp_nonneg`, `thm_opRealPart_comp_le`, `rem_opRealPart_one_le`,
  `rem_opImagPart_adjoint_comp_le`, `cor_opRealPart_add_opImagPart_le`,
  `cor_opRealPart_add_opImagPart_one_le`, `cor_opRealPart_comp_add_le`,
  `cor_opRealPart_comp_sub_le`, `cor_opRealPart_comp_add_le_half`,
  `cor_opRealPart_comp_sub_le_half`, `cor_opRealPart_add_rpow_le`, `cor_opRealPart_sub_rpow_le`,
  `rem_opRealPart_add_sub_I_smul`, `rem_opRealPart_cartesian_rpow`.
* Sibling modules for the remainder of Section 2.2:
  `TwoOperatorSingularValues` (`rem_tao_comp_singularValues` through
  `cor_singularValues_add_sub_I_smul_modulus`) and `TwoOperatorComplexSum`
  (`rem_posSemidef_complexSum_valid`, `rem_posSemidef_matrix_complexSum_valid`).

## Source correspondence

Corresponds to the order-inequality part of Section 2.2 (`main.tex:483-611`,
`arXiv:2212.06382v2`), with `main.tex:614-686` formalized in `TwoOperatorSingularValues.lean` and
`main.tex:688-691` formalized in `TwoOperatorComplexSum.lean` (counterexamples for non-commuting
`2 × 2` matrices live in `ErrataComplexSum.lean`):
* Lemma `\label{6}` (`main.tex:485-500`): `lemma_twoOp_block_nonneg`.
* `\eqref{9}`, `\eqref{13}`, Theorem `\label{23}` (`\eqref{14}`, `main.tex:508-543`):
  `blockOp_modulus_sq_comp_nonneg`, `blockOp_opGeometricMean_comp_nonneg`,
  `thm_opRealPart_comp_le`.
* Remark `\label{18}` (`main.tex:545-553`): `rem_opRealPart_one_le`,
  `rem_opImagPart_adjoint_comp_le`.
* Corollary (`main.tex:556-561`): `cor_opRealPart_add_opImagPart_le`,
  `cor_opRealPart_add_opImagPart_one_le`.
* Corollary `\eqref{2}`, `\eqref{5}` (`main.tex:566-588`): `cor_opRealPart_comp_add_le`,
  `cor_opRealPart_comp_sub_le`, `cor_opRealPart_comp_add_le_half`,
  `cor_opRealPart_comp_sub_le_half`.
* Corollary `\label{19}` (`main.tex:595-603`): `cor_opRealPart_add_rpow_le`,
  `cor_opRealPart_sub_rpow_le`.
* Remark (`main.tex:605-611`): `rem_opRealPart_add_sub_I_smul`,
  `rem_opRealPart_cartesian_rpow`.
-/

public section

noncomputable section

open Complex ContinuousLinearMap
open scoped ComplexStarModule InnerProduct InnerProductSpace NNReal

namespace Papers.arxiv_2212_06382

/-! ### Part A: Operator Mean and Functional Calculus Helpers -/

section Helpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma adjoint_smul_clm (c : ℂ) (T : H →L[ℂ] H) : (c • T)† = star c • T† := by
  rw [← star_eq_adjoint, star_smul, star_eq_adjoint]

private lemma adjoint_one_clm : (1 : H →L[ℂ] H)† = 1 :=
  (ContinuousLinearMap.isPositive_one (𝕜 := ℂ) (E := H)).isSelfAdjoint.adjoint_eq

private lemma I_smul_comp_conj_I_smul (A B : H →L[ℂ] H) :
    (Complex.I • A) ∘L B ∘L (Complex.I • A)† = A ∘L B ∘L A† := by
  ext x
  simp only [comp_apply, smul_apply, adjoint_smul_clm, Complex.star_def, Complex.conj_I,
    neg_smul, neg_apply, map_neg, map_smul]
  rw [smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]

private lemma modulus_sq_eq (T : H →L[ℂ] H) : T.modulus ^ 2 = T† ∘L T := by
  rw [pow_two]
  exact T.modulus_comp_modulus

private lemma adjoint_modulus_sq_eq (T : H →L[ℂ] H) : (T†).modulus ^ 2 = T ∘L T† := by
  rw [modulus_sq_eq, adjoint_adjoint]

private lemma modulus_smul_I (T : H →L[ℂ] H) : (Complex.I • T).modulus = T.modulus := by
  rw [eq_comm, ContinuousLinearMap.eq_modulus_iff]
  refine ⟨T.isPositive_modulus, ?_⟩
  rw [T.modulus_comp_modulus]
  ext x
  simp only [comp_apply, adjoint_smul_clm, Complex.star_def, Complex.conj_I, neg_smul,
    neg_apply, smul_apply, map_smul, smul_neg, smul_smul, Complex.I_mul_I, neg_neg, one_smul]

private lemma adjoint_modulus_smul_I (T : H →L[ℂ] H) :
    ((Complex.I • T)†).modulus = (T†).modulus := by
  rw [eq_comm, ContinuousLinearMap.eq_modulus_iff]
  refine ⟨(T†).isPositive_modulus, ?_⟩
  rw [(T†).modulus_comp_modulus, adjoint_adjoint, adjoint_adjoint]
  ext x
  simp only [comp_apply, adjoint_smul_clm, Complex.star_def, Complex.conj_I, neg_smul,
    neg_apply, smul_apply, map_neg, map_smul, smul_smul, Complex.I_mul_I, neg_neg, one_smul]

private lemma modulus_neg_eq (T : H →L[ℂ] H) : (-T).modulus = T.modulus := by
  rw [eq_comm, ContinuousLinearMap.eq_modulus_iff]
  refine ⟨T.isPositive_modulus, ?_⟩
  rw [T.modulus_comp_modulus, map_neg, neg_comp, comp_neg, neg_neg]

private lemma adjoint_modulus_neg_eq (T : H →L[ℂ] H) : ((-T)†).modulus = (T†).modulus := by
  rw [map_neg, modulus_neg_eq]

private lemma cfc_nonneg_of_nonneg {A : H →L[ℂ] H} (hA : 0 ≤ A) {f : ℝ → ℝ}
    (_hf : ContinuousOn f (Set.Ici 0)) (hf0 : ∀ t ≥ 0, 0 ≤ f t) : 0 ≤ cfc f A :=
  cfc_nonneg fun t ht ↦ hf0 t (spectrum_nonneg_of_nonneg hA ht)

private lemma cfc_sq_nonneg_of_nonneg {A : H →L[ℂ] H} (hA : 0 ≤ A) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ici 0)) : 0 ≤ cfc (fun t ↦ f t ^ 2) A :=
  cfc_nonneg_of_nonneg hA (hf.pow 2) fun t _ ↦ sq_nonneg (f t)

private lemma cfc_sqrt_cfc_sq {A : H →L[ℂ] H} (hA : 0 ≤ A) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ici 0)) (hf0 : ∀ t ≥ 0, 0 ≤ f t) :
    CFC.sqrt (cfc (fun t ↦ f t ^ 2) A) = cfc f A := by
  have hfs : ContinuousOn f (spectrum ℝ A) := hf.mono (spectrum_subset_Ici_of_nonneg hA)
  have hf_nn : 0 ≤ cfc f A := cfc_nonneg_of_nonneg hA hf hf0
  have hsq_nn : 0 ≤ cfc (fun t ↦ f t ^ 2) A := cfc_sq_nonneg_of_nonneg hA hf
  refine (CFC.sqrt_eq_iff _ _ hsq_nn hf_nn).mpr ?_
  rw [← pow_two, cfc_sq_eq hA.isSelfAdjoint hfs]

private lemma cfc_sqrt_sq_self {A : H →L[ℂ] H} (hA : 0 ≤ A) : CFC.sqrt (A ^ 2) = A := by
  have hA2 : 0 ≤ A ^ 2 := by
    rw [pow_two, ContinuousLinearMap.mul_def]
    have hsa : A† = A := hA.isSelfAdjoint.adjoint_eq
    calc (0 : H →L[ℂ] H) ≤ A† ∘L A :=
          nonneg_iff_isPositive.mpr (ContinuousLinearMap.isPositive_adjoint_comp_self A)
      _ = A ∘L A := by rw [hsa]
  exact (CFC.sqrt_eq_iff _ _ hA2 hA).mpr (pow_two A).symm

/-- For `0 ≤ A` and nonnegative continuous `f` on `[0, ∞)`, `f(A)^2 ♯ A^2 = f(A) A`. -/
theorem opGeometricMean_cfc_sq_comp_self {A : H →L[ℂ] H} (hA : 0 ≤ A) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ici 0)) (hf0 : ∀ t ≥ 0, 0 ≤ f t) :
    opGeometricMean (cfc (fun t ↦ f t ^ 2) A) (A ^ 2) = cfc f A ∘L A := by
  have hfs : ContinuousOn f (spectrum ℝ A) := hf.mono (spectrum_subset_Ici_of_nonneg hA)
  have hfsq : ContinuousOn (fun t ↦ f t ^ 2) (spectrum ℝ A) := hfs.pow 2
  have hsq_cont : ContinuousOn (fun t : ℝ ↦ t ^ 2) (spectrum ℝ A) :=
    (continuous_pow 2).continuousOn
  have hAid : A = cfc (id : ℝ → ℝ) A := (cfc_id ℝ A hA.isSelfAdjoint).symm
  have hA2 : A ^ 2 = cfc (fun t : ℝ ↦ t ^ 2) A := by
    conv_lhs => rw [hAid]
    exact cfc_sq_eq hA.isSelfAdjoint continuousOn_id
  have hcomm : Commute (cfc (fun t ↦ f t ^ 2) A) (A ^ 2) := by
    rw [commute_iff_eq, hA2, ← cfc_mul _ _ A hfsq hsq_cont, ← cfc_mul _ _ A hsq_cont hfsq]
    exact cfc_congr fun t _ ↦ mul_comm _ _
  have hA2_nn : 0 ≤ A ^ 2 := by
    rw [pow_two, ContinuousLinearMap.mul_def]
    calc (0 : H →L[ℂ] H) ≤ A† ∘L A :=
          nonneg_iff_isPositive.mpr (ContinuousLinearMap.isPositive_adjoint_comp_self A)
      _ = A ∘L A := by rw [hA.isSelfAdjoint.adjoint_eq]
  rw [opGeometricMean_def, weightedGeometricMean_eq_rpow_comp_rpow_of_commute
    ⟨by norm_num, by norm_num⟩ (cfc_sq_nonneg_of_nonneg hA hf) hA2_nn hcomm]
  have hhalf : (1 - (2⁻¹ : ℝ)) = 1 / 2 := by norm_num
  have hhalf' : (2⁻¹ : ℝ) = 1 / 2 := by norm_num
  rw [hhalf, hhalf', ← CFC.sqrt_eq_rpow, ← CFC.sqrt_eq_rpow,
    cfc_sqrt_cfc_sq hA hf hf0, cfc_sqrt_sq_self hA]

/-- For `0 ≤ A` and nonnegative continuous `g` on `[0, ∞)`, `g(A)^2 ♯ 1 = g(A)`. -/
theorem opGeometricMean_cfc_sq_one {A : H →L[ℂ] H} (hA : 0 ≤ A) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Ici 0)) (hg0 : ∀ t ≥ 0, 0 ≤ g t) :
    opGeometricMean (cfc (fun t ↦ g t ^ 2) A) 1 = cfc g A := by
  rw [opGeometricMean_def, weightedGeometricMean_one ⟨by norm_num, by norm_num⟩
    (cfc_sq_nonneg_of_nonneg hA hg)]
  rw [show (1 - (2⁻¹ : ℝ)) = 1 / 2 by norm_num, ← CFC.sqrt_eq_rpow,
    cfc_sqrt_cfc_sq hA hg hg0]

private lemma cfc_sqrt_comp_self {A : H →L[ℂ] H} (hA : 0 ≤ A) :
    cfc Real.sqrt A ∘L A = A ^ (3 / 2 : ℝ) := by
  have hcont : ContinuousOn Real.sqrt (Set.Ici 0) := Real.continuous_sqrt.continuousOn
  have hsq : cfc (fun t ↦ Real.sqrt t ^ 2) A = A := by
    conv_rhs => rw [← cfc_id ℝ A hA.isSelfAdjoint]
    exact cfc_congr fun t ht ↦ Real.sq_sqrt (spectrum_nonneg_of_nonneg hA ht)
  have hsqrt : cfc Real.sqrt A = A ^ (1 / 2 : ℝ) := by
    rw [← CFC.sqrt_eq_rpow, ← cfc_sqrt_cfc_sq hA hcont fun t _ ↦ Real.sqrt_nonneg t, hsq]
  rw [hsqrt]
  conv_lhs => rhs; rw [← CFC.rpow_one A hA]
  rw [← rpow_add_of_nonneg hA (by norm_num) (by norm_num)]
  norm_num

private lemma cfc_sqrt_sq_eq_self {A : H →L[ℂ] H} (hA : 0 ≤ A) :
    cfc (fun t ↦ Real.sqrt t ^ 2) A = A := by
  conv_rhs => rw [← cfc_id ℝ A hA.isSelfAdjoint]
  exact cfc_congr fun t ht ↦ Real.sq_sqrt (spectrum_nonneg_of_nonneg hA ht)

end Helpers

/-! ### Part B: Block Positivity and Real/Imaginary-Part Order Inequalities -/

section OrderInequalities

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Lemma**: for `S, T : H →L[ℂ] H` and continuous nonnegative `f, g` on
`[0, ∞)` with `f t * g t = t`, the block operator
`[[f(|T|)^2, T^* S^*], [S T, S g(|T^*|)^2 S^*]]` is positive semidefinite. -/
theorem lemma_twoOp_block_nonneg (S T : H →L[ℂ] H) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ici 0)) (hg : ContinuousOn g (Set.Ici 0))
    (hf0 : ∀ t ≥ 0, 0 ≤ f t) (hg0 : ∀ t ≥ 0, 0 ≤ g t) (hfg : ∀ t ≥ 0, f t * g t = t) :
    0 ≤ blockOp (cfc (fun t ↦ f t ^ 2) T.modulus) (T† ∘L S†) (S ∘L T)
      (S ∘L cfc (fun t ↦ g t ^ 2) (T†).modulus ∘L S†) := by
  have hA : 0 ≤ cfc (fun t ↦ f t ^ 2) T.modulus := cfc_sq_nonneg_of_nonneg T.modulus_nonneg hf
  have hG : 0 ≤ cfc (fun t ↦ g t ^ 2) (T†).modulus :=
    cfc_sq_nonneg_of_nonneg (T†).modulus_nonneg hg
  have hB : 0 ≤ S ∘L cfc (fun t ↦ g t ^ 2) (T†).modulus ∘L S† := by
    have h := ContinuousLinearMap.conj_le_conj_of_le hG (S†)
    simpa only [comp_zero, zero_comp, adjoint_adjoint] using h
  have hadj : (S ∘L T)† = T† ∘L S† := adjoint_comp S T
  rw [← hadj, blockOp_nonneg_iff_norm_inner_sq_le hA hB (S ∘L T)]
  intro x y
  have h1 : ⟪(S ∘L T) x, y⟫_ℂ = ⟪T x, (S†) y⟫_ℂ := by
    rw [comp_apply, adjoint_inner_right]
  have h2 : (⟪(S ∘L cfc (fun t ↦ g t ^ 2) (T†).modulus ∘L S†) y, y⟫_ℂ).re =
      (⟪cfc (fun t ↦ g t ^ 2) (T†).modulus ((S†) y), (S†) y⟫_ℂ).re := by
    rw [comp_apply, comp_apply, adjoint_inner_right]
  rw [RCLike.re_to_complex, RCLike.re_to_complex, h1, h2]
  exact sq_norm_inner_le_cfc_sq T hf hg hf0 hg0 hfg x ((S†) y)

/-- **Cauchy–Schwarz block positivity (`\eqref{9}`)**:
`0 ≤ [[|S^*|^2, S T], [T^* S^*, |T|^2]]`. -/
theorem blockOp_modulus_sq_comp_nonneg (S T : H →L[ℂ] H) :
    0 ≤ blockOp ((S†).modulus ^ 2) (S ∘L T) (T† ∘L S†) (T.modulus ^ 2) := by
  rw [adjoint_modulus_sq_eq S, modulus_sq_eq T]
  have h := ContinuousLinearMap.blockOp_adjoint_comp_nonneg T (S†)
  simpa only [adjoint_adjoint] using h

/-- **Geometric-mean block positivity (`\eqref{13}`)**:
`0 ≤ [[(S g^2(|T^*|) S^*) ♯ |S^*|^2, S T], [T^* S^*, f(|T|) |T|]]`. -/
theorem blockOp_opGeometricMean_comp_nonneg (S T : H →L[ℂ] H) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ici 0)) (hg : ContinuousOn g (Set.Ici 0))
    (hf0 : ∀ t ≥ 0, 0 ≤ f t) (hg0 : ∀ t ≥ 0, 0 ≤ g t) (hfg : ∀ t ≥ 0, f t * g t = t) :
    0 ≤ blockOp
      (opGeometricMean (S ∘L cfc (fun t ↦ g t ^ 2) (T†).modulus ∘L S†) ((S†).modulus ^ 2))
      (S ∘L T) (T† ∘L S†) (cfc f T.modulus ∘L T.modulus) := by
  have h8 : 0 ≤ blockOp (S ∘L cfc (fun t ↦ g t ^ 2) (T†).modulus ∘L S†) (S ∘L T)
      ((S ∘L T)†) (cfc (fun t ↦ f t ^ 2) T.modulus) := by
    have h6 := lemma_twoOp_block_nonneg S T hf hg hf0 hg0 hfg
    rw [← adjoint_comp S T] at h6
    exact (lemma1_blockOp_swap _ _ (S ∘L T)).mpr h6
  have h9 : 0 ≤ blockOp ((S†).modulus ^ 2) (S ∘L T) ((S ∘L T)†) (T.modulus ^ 2) := by
    rw [adjoint_comp S T]
    exact blockOp_modulus_sq_comp_nonneg S T
  have h13 := lemma5_blockOp_opGeometricMean h8 h9
  rw [adjoint_comp S T] at h13
  rwa [opGeometricMean_cfc_sq_comp_self T.modulus_nonneg hf hf0] at h13

/-- **Theorem (`\label{23}`, `\eqref{14}`)**:
`\pm \mathcal{R}(S T) \le \frac{1}{2}((S g^2(|T^*|) S^*) \sharp |S^*|^2 + f(|T|)|T|)`. -/
theorem thm_opRealPart_comp_le (S T : H →L[ℂ] H) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ici 0)) (hg : ContinuousOn g (Set.Ici 0))
    (hf0 : ∀ t ≥ 0, 0 ≤ f t) (hg0 : ∀ t ≥ 0, 0 ≤ g t) (hfg : ∀ t ≥ 0, f t * g t = t) :
    -(((2⁻¹ : ℝ) : ℂ) •
        (opGeometricMean (S ∘L cfc (fun t ↦ g t ^ 2) (T†).modulus ∘L S†) ((S†).modulus ^ 2) +
          cfc f T.modulus ∘L T.modulus)) ≤ (ℜ (S ∘L T) : H →L[ℂ] H) ∧
      (ℜ (S ∘L T) : H →L[ℂ] H) ≤ ((2⁻¹ : ℝ) : ℂ) •
        (opGeometricMean (S ∘L cfc (fun t ↦ g t ^ 2) (T†).modulus ∘L S†) ((S†).modulus ^ 2) +
          cfc f T.modulus ∘L T.modulus) := by
  set P := opGeometricMean (S ∘L cfc (fun t ↦ g t ^ 2) (T†).modulus ∘L S†) ((S†).modulus ^ 2)
  set Q := cfc f T.modulus ∘L T.modulus
  have h13 : 0 ≤ blockOp P (S ∘L T) (T† ∘L S†) Q :=
    blockOp_opGeometricMean_comp_nonneg S T hf hg hf0 hg0 hfg
  have h13_swap : 0 ≤ blockOp Q (T† ∘L S†) (S ∘L T) P := by
    have hs := (lemma1_blockOp_swap P Q (S ∘L T)).mp (by rwa [adjoint_comp])
    simpa only [adjoint_comp] using hs
  have hsum : 0 ≤ blockOp (P + Q) (S ∘L T + T† ∘L S†) (S ∘L T + T† ∘L S†) (P + Q) := by
    have hadd := add_nonneg h13 h13_swap
    rw [← blockOp_add] at hadd
    rwa [add_comm Q P, add_comm (T† ∘L S†) (S ∘L T)] at hadd
  have havg : 0 ≤ blockOp (((2⁻¹ : ℝ) : ℂ) • (P + Q)) (ℜ (S ∘L T) : H →L[ℂ] H)
      (ℜ (S ∘L T) : H →L[ℂ] H) (((2⁻¹ : ℝ) : ℂ) • (P + Q)) := by
    have hnn : (0 : ℝ) ≤ (2⁻¹ : ℝ) := by positivity
    have hsmul : 0 ≤ ((2⁻¹ : ℝ) : ℂ) •
        blockOp (P + Q) (S ∘L T + T† ∘L S†) (S ∘L T + T† ∘L S†) (P + Q) :=
      nonneg_iff_isPositive.mpr
        ((nonneg_iff_isPositive.mp hsum).smul_of_nonneg (RCLike.ofReal_nonneg.mpr hnn))
    have hhalf : ((2⁻¹ : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; norm_num
    have hreal : ((2⁻¹ : ℝ) : ℂ) • (S ∘L T + T† ∘L S†) = (ℜ (S ∘L T) : H →L[ℂ] H) := by
      rw [PaperLib.ContinuousLinearMap.realPart_eq_half_add_adjoint, hhalf, adjoint_comp S T]
    rwa [← blockOp_smul, hreal] at hsmul
  obtain ⟨hA, _, hneg, hle⟩ := lemma2_neg_opGeometricMean_le (ℜ (S ∘L T)).2 havg
  rw [opGeometricMean_self hA] at hneg hle
  exact ⟨hneg, hle⟩

/-- **Remark (`\label{18}`(i), `main.tex:548-549`)**:
`\pm \mathcal{R}T \le \frac{1}{2}(g(|T^*|) + f(|T|)|T|)`. -/
theorem rem_opRealPart_one_le (T : H →L[ℂ] H) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ici 0)) (hg : ContinuousOn g (Set.Ici 0))
    (hf0 : ∀ t ≥ 0, 0 ≤ f t) (hg0 : ∀ t ≥ 0, 0 ≤ g t) (hfg : ∀ t ≥ 0, f t * g t = t) :
    -(((2⁻¹ : ℝ) : ℂ) • (cfc g (T†).modulus + cfc f T.modulus ∘L T.modulus)) ≤
        (ℜ T : H →L[ℂ] H) ∧
      (ℜ T : H →L[ℂ] H) ≤
        ((2⁻¹ : ℝ) : ℂ) • (cfc g (T†).modulus + cfc f T.modulus ∘L T.modulus) := by
  have h := thm_opRealPart_comp_le (1 : H →L[ℂ] H) T hf hg hf0 hg0 hfg
  rw [adjoint_one_clm, (ContinuousLinearMap.isPositive_one (𝕜 := ℂ) (E := H)).modulus_eq,
    one_pow] at h
  simp only [← ContinuousLinearMap.mul_def, one_mul, mul_one] at h
  rwa [opGeometricMean_cfc_sq_one (T†).modulus_nonneg hg hg0] at h

/-- **Remark (`\label{18}`(ii))**:
`\pm \mathcal{I}(T^* S) \le \frac{1}{2}((S^* g^2(|T^*|) S) \sharp |S|^2 + f(|T|)|T|)`. -/
theorem rem_opImagPart_adjoint_comp_le (S T : H →L[ℂ] H) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ici 0)) (hg : ContinuousOn g (Set.Ici 0))
    (hf0 : ∀ t ≥ 0, 0 ≤ f t) (hg0 : ∀ t ≥ 0, 0 ≤ g t) (hfg : ∀ t ≥ 0, f t * g t = t) :
    -(((2⁻¹ : ℝ) : ℂ) •
        (opGeometricMean (S† ∘L cfc (fun t ↦ g t ^ 2) (T†).modulus ∘L S) (S.modulus ^ 2) +
          cfc f T.modulus ∘L T.modulus)) ≤ (ℑ (T† ∘L S) : H →L[ℂ] H) ∧
      (ℑ (T† ∘L S) : H →L[ℂ] H) ≤ ((2⁻¹ : ℝ) : ℂ) •
        (opGeometricMean (S† ∘L cfc (fun t ↦ g t ^ 2) (T†).modulus ∘L S) (S.modulus ^ 2) +
          cfc f T.modulus ∘L T.modulus) := by
  have h := thm_opRealPart_comp_le (Complex.I • S†) T hf hg hf0 hg0 hfg
  have hR : (ℜ ((Complex.I • S†) ∘L T) : H →L[ℂ] H) = (ℑ (T† ∘L S) : H →L[ℂ] H) := by
    rw [smul_comp, realPart_smul_I, ← neg_inj, neg_neg, ← imaginaryPart_adjoint_arg,
      adjoint_comp, adjoint_adjoint]
  have hconj : (Complex.I • S†) ∘L cfc (fun t ↦ g t ^ 2) (T†).modulus ∘L (Complex.I • S†)† =
      S† ∘L cfc (fun t ↦ g t ^ 2) (T†).modulus ∘L S := by
    rw [I_smul_comp_conj_I_smul, adjoint_adjoint]
  have hmod : ((Complex.I • S†)†).modulus ^ 2 = S.modulus ^ 2 := by
    rw [adjoint_modulus_smul_I, adjoint_adjoint]
  rw [hR, hconj, hmod] at h
  exact h

/-- **Corollary**:
`\pm (\mathcal{R}(S T^*) + \mathcal{I}(T S^*))` is bounded above by
`(S g^2(|T|) S^*) \sharp |S^*|^2 + f(|T^*|)|T^*|`. -/
theorem cor_opRealPart_add_opImagPart_le (S T : H →L[ℂ] H) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ici 0)) (hg : ContinuousOn g (Set.Ici 0))
    (hf0 : ∀ t ≥ 0, 0 ≤ f t) (hg0 : ∀ t ≥ 0, 0 ≤ g t) (hfg : ∀ t ≥ 0, f t * g t = t) :
    -(opGeometricMean (S ∘L cfc (fun t ↦ g t ^ 2) T.modulus ∘L S†) ((S†).modulus ^ 2) +
        cfc f (T†).modulus ∘L (T†).modulus) ≤
        (ℜ (S ∘L T†) : H →L[ℂ] H) + (ℑ (T ∘L S†) : H →L[ℂ] H) ∧
      (ℜ (S ∘L T†) : H →L[ℂ] H) + (ℑ (T ∘L S†) : H →L[ℂ] H) ≤
        opGeometricMean (S ∘L cfc (fun t ↦ g t ^ 2) T.modulus ∘L S†) ((S†).modulus ^ 2) +
          cfc f (T†).modulus ∘L (T†).modulus := by
  have hR := thm_opRealPart_comp_le S (T†) hf hg hf0 hg0 hfg
  have hI := rem_opImagPart_adjoint_comp_le (S†) (T†) hf hg hf0 hg0 hfg
  simp only [adjoint_adjoint] at hR hI
  set B := opGeometricMean (S ∘L cfc (fun t ↦ g t ^ 2) T.modulus ∘L S†) ((S†).modulus ^ 2) +
    cfc f (T†).modulus ∘L (T†).modulus
  have hhalf : ((2⁻¹ : ℝ) : ℂ) • B + ((2⁻¹ : ℝ) : ℂ) • B = B := by
    rw [← add_smul]
    have h1 : ((2⁻¹ : ℝ) : ℂ) + ((2⁻¹ : ℝ) : ℂ) = 1 := by norm_num
    rw [h1, one_smul]
  refine ⟨?_, ?_⟩
  · have h := add_le_add hR.1 hI.1
    rwa [← neg_add, hhalf] at h
  · have h := add_le_add hR.2 hI.2
    rwa [hhalf] at h

/-- **Corollary specialization**:
`\pm (\mathcal{R}T + \mathcal{I}T) \le g(|T|) + f(|T^*|)|T^*|`. -/
theorem cor_opRealPart_add_opImagPart_one_le (T : H →L[ℂ] H) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ici 0)) (hg : ContinuousOn g (Set.Ici 0))
    (hf0 : ∀ t ≥ 0, 0 ≤ f t) (hg0 : ∀ t ≥ 0, 0 ≤ g t) (hfg : ∀ t ≥ 0, f t * g t = t) :
    -(cfc g T.modulus + cfc f (T†).modulus ∘L (T†).modulus) ≤
        (ℜ T : H →L[ℂ] H) + (ℑ T : H →L[ℂ] H) ∧
      (ℜ T : H →L[ℂ] H) + (ℑ T : H →L[ℂ] H) ≤
        cfc g T.modulus + cfc f (T†).modulus ∘L (T†).modulus := by
  have h := cor_opRealPart_add_opImagPart_le (1 : H →L[ℂ] H) T hf hg hf0 hg0 hfg
  rw [adjoint_one_clm, (ContinuousLinearMap.isPositive_one (𝕜 := ℂ) (E := H)).modulus_eq,
    one_pow] at h
  simp only [← ContinuousLinearMap.mul_def, one_mul, mul_one] at h
  rwa [realPart_adjoint_arg, opGeometricMean_cfc_sq_one T.modulus_nonneg hg hg0] at h

/-- **Corollary (`\eqref{2}`, `+` case)**. -/
theorem cor_opRealPart_comp_add_le (T₁ T₂ T₃ T₄ : H →L[ℂ] H) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ici 0)) (hg : ContinuousOn g (Set.Ici 0))
    (hf0 : ∀ t ≥ 0, 0 ≤ f t) (hg0 : ∀ t ≥ 0, 0 ≤ g t) (hfg : ∀ t ≥ 0, f t * g t = t) :
    -(((2⁻¹ : ℝ) : ℂ) •
        (opGeometricMean (T₁ ∘L cfc (fun t ↦ g t ^ 2) (T₂†).modulus ∘L T₁†) ((T₁†).modulus ^ 2) +
          opGeometricMean (T₃ ∘L cfc (fun t ↦ g t ^ 2) (T₄†).modulus ∘L T₃†) ((T₃†).modulus ^ 2) +
          cfc f T₂.modulus ∘L T₂.modulus + cfc f T₄.modulus ∘L T₄.modulus)) ≤
        (ℜ (T₁ ∘L T₂ + T₃ ∘L T₄) : H →L[ℂ] H) ∧
      (ℜ (T₁ ∘L T₂ + T₃ ∘L T₄) : H →L[ℂ] H) ≤ ((2⁻¹ : ℝ) : ℂ) •
        (opGeometricMean (T₁ ∘L cfc (fun t ↦ g t ^ 2) (T₂†).modulus ∘L T₁†) ((T₁†).modulus ^ 2) +
          opGeometricMean (T₃ ∘L cfc (fun t ↦ g t ^ 2) (T₄†).modulus ∘L T₃†) ((T₃†).modulus ^ 2) +
          cfc f T₂.modulus ∘L T₂.modulus + cfc f T₄.modulus ∘L T₄.modulus) := by
  have h1 := thm_opRealPart_comp_le T₁ T₂ hf hg hf0 hg0 hfg
  have h2 := thm_opRealPart_comp_le T₃ T₄ hf hg hf0 hg0 hfg
  set P₁ := opGeometricMean (T₁ ∘L cfc (fun t ↦ g t ^ 2) (T₂†).modulus ∘L T₁†) ((T₁†).modulus ^ 2)
  set P₃ := opGeometricMean (T₃ ∘L cfc (fun t ↦ g t ^ 2) (T₄†).modulus ∘L T₃†) ((T₃†).modulus ^ 2)
  set Q₂ := cfc f T₂.modulus ∘L T₂.modulus
  set Q₄ := cfc f T₄.modulus ∘L T₄.modulus
  have hcomb : ((2⁻¹ : ℝ) : ℂ) • (P₁ + Q₂) + ((2⁻¹ : ℝ) : ℂ) • (P₃ + Q₄) =
      ((2⁻¹ : ℝ) : ℂ) • (P₁ + P₃ + Q₂ + Q₄) := by
    rw [← smul_add]
    congr 1
    abel
  rw [map_add, AddSubmonoid.coe_add]
  refine ⟨?_, ?_⟩
  · have h := add_le_add h1.1 h2.1
    rwa [← neg_add, hcomb] at h
  · have h := add_le_add h1.2 h2.2
    rwa [hcomb] at h

/-- **Corollary (`\eqref{2}`, `-` case)**. -/
theorem cor_opRealPart_comp_sub_le (T₁ T₂ T₃ T₄ : H →L[ℂ] H) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ici 0)) (hg : ContinuousOn g (Set.Ici 0))
    (hf0 : ∀ t ≥ 0, 0 ≤ f t) (hg0 : ∀ t ≥ 0, 0 ≤ g t) (hfg : ∀ t ≥ 0, f t * g t = t) :
    -(((2⁻¹ : ℝ) : ℂ) •
        (opGeometricMean (T₁ ∘L cfc (fun t ↦ g t ^ 2) (T₂†).modulus ∘L T₁†) ((T₁†).modulus ^ 2) +
          opGeometricMean (T₃ ∘L cfc (fun t ↦ g t ^ 2) (T₄†).modulus ∘L T₃†) ((T₃†).modulus ^ 2) +
          cfc f T₂.modulus ∘L T₂.modulus + cfc f T₄.modulus ∘L T₄.modulus)) ≤
        (ℜ (T₁ ∘L T₂ - T₃ ∘L T₄) : H →L[ℂ] H) ∧
      (ℜ (T₁ ∘L T₂ - T₃ ∘L T₄) : H →L[ℂ] H) ≤ ((2⁻¹ : ℝ) : ℂ) •
        (opGeometricMean (T₁ ∘L cfc (fun t ↦ g t ^ 2) (T₂†).modulus ∘L T₁†) ((T₁†).modulus ^ 2) +
          opGeometricMean (T₃ ∘L cfc (fun t ↦ g t ^ 2) (T₄†).modulus ∘L T₃†) ((T₃†).modulus ^ 2) +
          cfc f T₂.modulus ∘L T₂.modulus + cfc f T₄.modulus ∘L T₄.modulus) := by
  have h := cor_opRealPart_comp_add_le T₁ T₂ (Complex.I • T₃) (Complex.I • T₄) hf hg hf0 hg0 hfg
  have hsub : T₁ ∘L T₂ + (Complex.I • T₃) ∘L (Complex.I • T₄) = T₁ ∘L T₂ - T₃ ∘L T₄ := by
    rw [smul_comp, comp_smul, smul_smul, Complex.I_mul_I, neg_one_smul, ← sub_eq_add_neg]
  have hconj : (Complex.I • T₃) ∘L cfc (fun t ↦ g t ^ 2) ((Complex.I • T₄)†).modulus ∘L
      (Complex.I • T₃)† = T₃ ∘L cfc (fun t ↦ g t ^ 2) (T₄†).modulus ∘L T₃† := by
    rw [adjoint_modulus_smul_I, I_smul_comp_conj_I_smul]
  have hmod3 : ((Complex.I • T₃)†).modulus ^ 2 = (T₃†).modulus ^ 2 := by
    rw [adjoint_modulus_smul_I]
  rw [hsub, hconj, hmod3, modulus_smul_I] at h
  exact h

/-- **Corollary specialization (`\eqref{5}`, `+` case)**. -/
theorem cor_opRealPart_comp_add_le_half (T₁ T₂ T₃ T₄ : H →L[ℂ] H) :
    -(((2⁻¹ : ℝ) : ℂ) •
        (opGeometricMean (T₁ ∘L (T₂†).modulus ∘L T₁†) ((T₁†).modulus ^ 2) +
          opGeometricMean (T₃ ∘L (T₄†).modulus ∘L T₃†) ((T₃†).modulus ^ 2) +
          T₂.modulus ^ (3 / 2 : ℝ) + T₄.modulus ^ (3 / 2 : ℝ))) ≤
        (ℜ (T₁ ∘L T₂ + T₃ ∘L T₄) : H →L[ℂ] H) ∧
      (ℜ (T₁ ∘L T₂ + T₃ ∘L T₄) : H →L[ℂ] H) ≤ ((2⁻¹ : ℝ) : ℂ) •
        (opGeometricMean (T₁ ∘L (T₂†).modulus ∘L T₁†) ((T₁†).modulus ^ 2) +
          opGeometricMean (T₃ ∘L (T₄†).modulus ∘L T₃†) ((T₃†).modulus ^ 2) +
          T₂.modulus ^ (3 / 2 : ℝ) + T₄.modulus ^ (3 / 2 : ℝ)) := by
  have h := cor_opRealPart_comp_add_le T₁ T₂ T₃ T₄ Real.continuous_sqrt.continuousOn
    Real.continuous_sqrt.continuousOn (fun t _ ↦ Real.sqrt_nonneg t)
    (fun t _ ↦ Real.sqrt_nonneg t) (fun t ht ↦ Real.mul_self_sqrt ht)
  rw [cfc_sqrt_sq_eq_self (T₂†).modulus_nonneg, cfc_sqrt_sq_eq_self (T₄†).modulus_nonneg,
    cfc_sqrt_comp_self T₂.modulus_nonneg, cfc_sqrt_comp_self T₄.modulus_nonneg] at h
  exact h

/-- **Corollary specialization (`\eqref{5}`, `-` case)**. -/
theorem cor_opRealPart_comp_sub_le_half (T₁ T₂ T₃ T₄ : H →L[ℂ] H) :
    -(((2⁻¹ : ℝ) : ℂ) •
        (opGeometricMean (T₁ ∘L (T₂†).modulus ∘L T₁†) ((T₁†).modulus ^ 2) +
          opGeometricMean (T₃ ∘L (T₄†).modulus ∘L T₃†) ((T₃†).modulus ^ 2) +
          T₂.modulus ^ (3 / 2 : ℝ) + T₄.modulus ^ (3 / 2 : ℝ))) ≤
        (ℜ (T₁ ∘L T₂ - T₃ ∘L T₄) : H →L[ℂ] H) ∧
      (ℜ (T₁ ∘L T₂ - T₃ ∘L T₄) : H →L[ℂ] H) ≤ ((2⁻¹ : ℝ) : ℂ) •
        (opGeometricMean (T₁ ∘L (T₂†).modulus ∘L T₁†) ((T₁†).modulus ^ 2) +
          opGeometricMean (T₃ ∘L (T₄†).modulus ∘L T₃†) ((T₃†).modulus ^ 2) +
          T₂.modulus ^ (3 / 2 : ℝ) + T₄.modulus ^ (3 / 2 : ℝ)) := by
  have h := cor_opRealPart_comp_sub_le T₁ T₂ T₃ T₄ Real.continuous_sqrt.continuousOn
    Real.continuous_sqrt.continuousOn (fun t _ ↦ Real.sqrt_nonneg t)
    (fun t _ ↦ Real.sqrt_nonneg t) (fun t ht ↦ Real.mul_self_sqrt ht)
  rw [cfc_sqrt_sq_eq_self (T₂†).modulus_nonneg, cfc_sqrt_sq_eq_self (T₄†).modulus_nonneg,
    cfc_sqrt_comp_self T₂.modulus_nonneg, cfc_sqrt_comp_self T₄.modulus_nonneg] at h
  exact h

private lemma polar_rpow_factor_identities (S : H →L[ℂ] H) {t' : ℝ}
    (ht0 : 0 ≤ t') (ht1 : t' ≤ 3 / 2) :
    let t : ℝ := (2 / 3 : ℝ) * t'
    let A : H →L[ℂ] H := S.polarFactor ∘L (S.modulus ^ (1 - t))
    let B : H →L[ℂ] H := S.modulus ^ t
    A ∘L B = S ∧ B.modulus ^ (3 / 2 : ℝ) = S.modulus ^ t' ∧
      opGeometricMean (A ∘L (B†).modulus ∘L A†) ((A†).modulus ^ 2) ≤
        (S†).modulus ^ (2 - t') := by
  intro t A B
  have ht_0 : 0 ≤ t := by dsimp [t]; positivity
  have ht_1 : t ≤ 1 := by dsimp [t]; linarith
  have h1t_0 : 0 ≤ 1 - t := sub_nonneg.mpr ht_1
  have hB_nn : 0 ≤ B := CFC.rpow_nonneg
  have hB_sa : B† = B := hB_nn.isSelfAdjoint.adjoint_eq
  have hB_mod : B.modulus = B := (nonneg_iff_isPositive.mp hB_nn).modulus_eq
  have hB_adj_mod : (B†).modulus = B := by rw [hB_sa, hB_mod]
  have hAB : A ∘L B = S := by
    dsimp [A, B]
    rw [comp_assoc, ← rpow_add_of_nonneg S.modulus_nonneg h1t_0 ht_0, sub_add_cancel,
      CFC.rpow_one _ S.modulus_nonneg, S.polarFactor_comp_modulus]
  have hBrpow : B.modulus ^ (3 / 2 : ℝ) = S.modulus ^ t' := by
    rw [hB_mod]
    dsimp [B]
    rw [CFC.rpow_rpow_of_exponent_nonneg S.modulus t (3 / 2 : ℝ) ht_0 (by norm_num)
      S.modulus_nonneg]
    congr 1
    dsimp [t]
    ring
  have hA1 : A ∘L (B†).modulus ∘L A† ≤ (S†).modulus ^ (2 - t) := by
    dsimp [A]
    have h1t_nn : 0 ≤ S.modulus ^ (1 - t) := CFC.rpow_nonneg
    have hA_adj : (S.polarFactor ∘L (S.modulus ^ (1 - t)))† =
        (S.modulus ^ (1 - t)) ∘L S.polarFactor† := by
      rw [adjoint_comp, h1t_nn.isSelfAdjoint.adjoint_eq]
    rw [hB_adj_mod, hA_adj]
    dsimp [B]
    have hmid : (S.modulus ^ (1 - t)) ∘L ((S.modulus ^ t) ∘L (S.modulus ^ (1 - t))) =
        S.modulus ^ (2 - t) := by
      rw [← rpow_add_of_nonneg S.modulus_nonneg ht_0 h1t_0,
        ← rpow_add_of_nonneg S.modulus_nonneg h1t_0 (by linarith)]
      congr 1
      ring
    calc (S.polarFactor ∘L (S.modulus ^ (1 - t))) ∘L (S.modulus ^ t) ∘L
            ((S.modulus ^ (1 - t)) ∘L S.polarFactor†)
        = S.polarFactor ∘L ((S.modulus ^ (1 - t)) ∘L
            ((S.modulus ^ t) ∘L (S.modulus ^ (1 - t)))) ∘L S.polarFactor† := by
          simp only [comp_assoc]
      _ = S.polarFactor ∘L (S.modulus ^ (2 - t)) ∘L S.polarFactor† := by rw [hmid]
      _ ≤ (S†).modulus ^ (2 - t) :=
          polarFactor_comp_rpow_comp_adjoint_polarFactor_le S (by linarith)
  have hA2 : (A†).modulus ^ 2 ≤ (S†).modulus ^ (2 - 2 * t) := by
    rw [adjoint_modulus_sq_eq]
    dsimp [A]
    have h1t_nn : 0 ≤ S.modulus ^ (1 - t) := CFC.rpow_nonneg
    have hA_adj : (S.polarFactor ∘L (S.modulus ^ (1 - t)))† =
        (S.modulus ^ (1 - t)) ∘L S.polarFactor† := by
      rw [adjoint_comp, h1t_nn.isSelfAdjoint.adjoint_eq]
    rw [hA_adj]
    have hmid : (S.modulus ^ (1 - t)) ∘L (S.modulus ^ (1 - t)) = S.modulus ^ (2 - 2 * t) := by
      rw [← rpow_add_of_nonneg S.modulus_nonneg h1t_0 h1t_0]
      congr 1
      ring
    calc (S.polarFactor ∘L (S.modulus ^ (1 - t))) ∘L ((S.modulus ^ (1 - t)) ∘L S.polarFactor†)
        = S.polarFactor ∘L ((S.modulus ^ (1 - t)) ∘L (S.modulus ^ (1 - t))) ∘L
            S.polarFactor† := by
          simp only [comp_assoc]
      _ = S.polarFactor ∘L (S.modulus ^ (2 - 2 * t)) ∘L S.polarFactor† := by rw [hmid]
      _ ≤ (S†).modulus ^ (2 - 2 * t) :=
          polarFactor_comp_rpow_comp_adjoint_polarFactor_le S (by linarith)
  have hL1_nn : 0 ≤ A ∘L (B†).modulus ∘L A† := by
    have h := ContinuousLinearMap.conj_le_conj_of_le (B†).modulus_nonneg (A†)
    simpa only [comp_zero, zero_comp, adjoint_adjoint] using h
  have hL2_nn : 0 ≤ (A†).modulus ^ 2 := by
    rw [adjoint_modulus_sq_eq]
    exact nonneg_iff_isPositive.mpr (ContinuousLinearMap.isPositive_self_comp_adjoint A)
  have hgm_le : opGeometricMean (A ∘L (B†).modulus ∘L A†) ((A†).modulus ^ 2) ≤
      opGeometricMean ((S†).modulus ^ (2 - t)) ((S†).modulus ^ (2 - 2 * t)) :=
    opGeometricMean_mono hL1_nn hL2_nn hA1 hA2
  have hcomm : Commute ((S†).modulus ^ (2 - t)) ((S†).modulus ^ (2 - 2 * t)) := by
    rw [commute_iff_eq, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      ← rpow_add_of_nonneg (S†).modulus_nonneg (by linarith) (by linarith),
      ← rpow_add_of_nonneg (S†).modulus_nonneg (by linarith) (by linarith), add_comm]
  have hgm_eq : opGeometricMean ((S†).modulus ^ (2 - t)) ((S†).modulus ^ (2 - 2 * t)) =
      (S†).modulus ^ (2 - t') := by
    rw [opGeometricMean_def, weightedGeometricMean_eq_rpow_comp_rpow_of_commute
      ⟨by norm_num, by norm_num⟩ (CFC.rpow_nonneg : 0 ≤ (S†).modulus ^ (2 - t))
      (CFC.rpow_nonneg : 0 ≤ (S†).modulus ^ (2 - 2 * t)) hcomm]
    rw [CFC.rpow_rpow_of_exponent_nonneg (S†).modulus (2 - t) (1 - (2⁻¹ : ℝ)) (by linarith)
        (by norm_num) (S†).modulus_nonneg,
      CFC.rpow_rpow_of_exponent_nonneg (S†).modulus (2 - 2 * t) (2⁻¹ : ℝ) (by linarith)
        (by norm_num) (S†).modulus_nonneg,
      ← rpow_add_of_nonneg (S†).modulus_nonneg (mul_nonneg (by linarith) (by norm_num))
        (mul_nonneg (by linarith) (by norm_num))]
    congr 1
    dsimp [t]
    ring
  exact ⟨hAB, hBrpow, hgm_le.trans_eq hgm_eq⟩

/-- **Corollary (`\label{19}`, `+` case)**: for `0 ≤ t', v' ≤ 3/2`,
`\pm \mathcal{R}(S + T) \le \frac{1}{2}(|S|^{t'} + |S^*|^{2-t'} + |T|^{v'} + |T^*|^{2-v'})`. -/
theorem cor_opRealPart_add_rpow_le (S T : H →L[ℂ] H) {t' v' : ℝ}
    (ht0 : 0 ≤ t') (ht1 : t' ≤ 3 / 2) (hv0 : 0 ≤ v') (hv1 : v' ≤ 3 / 2) :
    -(((2⁻¹ : ℝ) : ℂ) •
        (S.modulus ^ t' + (S†).modulus ^ (2 - t') + T.modulus ^ v' + (T†).modulus ^ (2 - v'))) ≤
        (ℜ (S + T) : H →L[ℂ] H) ∧
      (ℜ (S + T) : H →L[ℂ] H) ≤ ((2⁻¹ : ℝ) : ℂ) •
        (S.modulus ^ t' + (S†).modulus ^ (2 - t') + T.modulus ^ v' +
          (T†).modulus ^ (2 - v')) := by
  obtain ⟨hAB_S, hBr_S, hgm_S⟩ := polar_rpow_factor_identities S ht0 ht1
  obtain ⟨hAB_T, hBr_T, hgm_T⟩ := polar_rpow_factor_identities T hv0 hv1
  set T₁ := S.polarFactor ∘L (S.modulus ^ (1 - (2 / 3 : ℝ) * t'))
  set T₂ := S.modulus ^ ((2 / 3 : ℝ) * t')
  set T₃ := T.polarFactor ∘L (T.modulus ^ (1 - (2 / 3 : ℝ) * v'))
  set T₄ := T.modulus ^ ((2 / 3 : ℝ) * v')
  have h5 := cor_opRealPart_comp_add_le_half T₁ T₂ T₃ T₄
  rw [hAB_S, hAB_T, hBr_S, hBr_T] at h5
  have hupper : opGeometricMean (T₁ ∘L (T₂†).modulus ∘L T₁†) ((T₁†).modulus ^ 2) +
        opGeometricMean (T₃ ∘L (T₄†).modulus ∘L T₃†) ((T₃†).modulus ^ 2) +
        S.modulus ^ t' + T.modulus ^ v' ≤
      S.modulus ^ t' + (S†).modulus ^ (2 - t') + T.modulus ^ v' + (T†).modulus ^ (2 - v') := by
    have hadd := add_le_add (add_le_add hgm_S hgm_T)
      (le_rfl (a := S.modulus ^ t' + T.modulus ^ v'))
    calc _ = (opGeometricMean (T₁ ∘L (T₂†).modulus ∘L T₁†) ((T₁†).modulus ^ 2) +
          opGeometricMean (T₃ ∘L (T₄†).modulus ∘L T₃†) ((T₃†).modulus ^ 2)) +
          (S.modulus ^ t' + T.modulus ^ v') := by abel
      _ ≤ ((S†).modulus ^ (2 - t') + (T†).modulus ^ (2 - v')) +
          (S.modulus ^ t' + T.modulus ^ v') := hadd
      _ = _ := by abel
  have hsmul : ((2⁻¹ : ℝ) : ℂ) •
      (opGeometricMean (T₁ ∘L (T₂†).modulus ∘L T₁†) ((T₁†).modulus ^ 2) +
        opGeometricMean (T₃ ∘L (T₄†).modulus ∘L T₃†) ((T₃†).modulus ^ 2) +
        S.modulus ^ t' + T.modulus ^ v') ≤
      ((2⁻¹ : ℝ) : ℂ) •
        (S.modulus ^ t' + (S†).modulus ^ (2 - t') + T.modulus ^ v' +
          (T†).modulus ^ (2 - v')) := by
    have hdiff := nonneg_iff_isPositive.mpr
      ((nonneg_iff_isPositive.mp (sub_nonneg.mpr hupper)).smul_of_nonneg
        (RCLike.ofReal_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 2⁻¹)))
    rwa [smul_sub, sub_nonneg] at hdiff
  exact ⟨(neg_le_neg hsmul).trans h5.1, h5.2.trans hsmul⟩

/-- **Corollary (`\label{19}`, `-` case)**: for `0 ≤ t', v' ≤ 3/2`,
`\pm \mathcal{R}(S - T) \le \frac{1}{2}(|S|^{t'} + |S^*|^{2-t'} + |T|^{v'} + |T^*|^{2-v'})`. -/
theorem cor_opRealPart_sub_rpow_le (S T : H →L[ℂ] H) {t' v' : ℝ}
    (ht0 : 0 ≤ t') (ht1 : t' ≤ 3 / 2) (hv0 : 0 ≤ v') (hv1 : v' ≤ 3 / 2) :
    -(((2⁻¹ : ℝ) : ℂ) •
        (S.modulus ^ t' + (S†).modulus ^ (2 - t') + T.modulus ^ v' + (T†).modulus ^ (2 - v'))) ≤
        (ℜ (S - T) : H →L[ℂ] H) ∧
      (ℜ (S - T) : H →L[ℂ] H) ≤ ((2⁻¹ : ℝ) : ℂ) •
        (S.modulus ^ t' + (S†).modulus ^ (2 - t') + T.modulus ^ v' +
          (T†).modulus ^ (2 - v')) := by
  have h := cor_opRealPart_add_rpow_le S (-T) ht0 ht1 hv0 hv1
  rwa [← sub_eq_add_neg, modulus_neg_eq, adjoint_modulus_neg_eq] at h

/-- **Remark (`S ± i T` cases)**: for `0 ≤ t', v' ≤ 3/2`,
`\pm \mathcal{R}(S \pm i T)` is bounded above by
`\frac{1}{2}(|S|^{t'} + |S^*|^{2-t'} + |T|^{v'} + |T^*|^{2-v'})`. -/
theorem rem_opRealPart_add_sub_I_smul (S T : H →L[ℂ] H) {t' v' : ℝ}
    (ht0 : 0 ≤ t') (ht1 : t' ≤ 3 / 2) (hv0 : 0 ≤ v') (hv1 : v' ≤ 3 / 2) :
    (-(((2⁻¹ : ℝ) : ℂ) •
        (S.modulus ^ t' + (S†).modulus ^ (2 - t') + T.modulus ^ v' + (T†).modulus ^ (2 - v'))) ≤
        (ℜ (S + Complex.I • T) : H →L[ℂ] H) ∧
      (ℜ (S + Complex.I • T) : H →L[ℂ] H) ≤ ((2⁻¹ : ℝ) : ℂ) •
        (S.modulus ^ t' + (S†).modulus ^ (2 - t') + T.modulus ^ v' +
          (T†).modulus ^ (2 - v'))) ∧
    (-(((2⁻¹ : ℝ) : ℂ) •
        (S.modulus ^ t' + (S†).modulus ^ (2 - t') + T.modulus ^ v' + (T†).modulus ^ (2 - v'))) ≤
        (ℜ (S - Complex.I • T) : H →L[ℂ] H) ∧
      (ℜ (S - Complex.I • T) : H →L[ℂ] H) ≤ ((2⁻¹ : ℝ) : ℂ) •
        (S.modulus ^ t' + (S†).modulus ^ (2 - t') + T.modulus ^ v' +
          (T†).modulus ^ (2 - v'))) := by
  have hadd := cor_opRealPart_add_rpow_le S (Complex.I • T) ht0 ht1 hv0 hv1
  have hsub := cor_opRealPart_sub_rpow_le S (Complex.I • T) ht0 ht1 hv0 hv1
  rw [modulus_smul_I, adjoint_modulus_smul_I] at hadd hsub
  exact ⟨hadd, hsub⟩

/-- **Remark Cartesian specialization**: for `0 ≤ t', v' ≤ 3/2`,
`\pm \mathcal{R}T \le \frac{1}{2}(|\mathcal{R}T|^{t'} + |\mathcal{R}T|^{2-t'} +`
`|\mathcal{I}T|^{v'} + |\mathcal{I}T|^{2-v'})`. -/
theorem rem_opRealPart_cartesian_rpow (T : H →L[ℂ] H) {t' v' : ℝ}
    (ht0 : 0 ≤ t') (ht1 : t' ≤ 3 / 2) (hv0 : 0 ≤ v') (hv1 : v' ≤ 3 / 2) :
    -(((2⁻¹ : ℝ) : ℂ) •
        ((ℜ T : H →L[ℂ] H).modulus ^ t' + (ℜ T : H →L[ℂ] H).modulus ^ (2 - t') +
          (ℑ T : H →L[ℂ] H).modulus ^ v' + (ℑ T : H →L[ℂ] H).modulus ^ (2 - v'))) ≤
        (ℜ T : H →L[ℂ] H) ∧
      (ℜ T : H →L[ℂ] H) ≤ ((2⁻¹ : ℝ) : ℂ) •
        ((ℜ T : H →L[ℂ] H).modulus ^ t' + (ℜ T : H →L[ℂ] H).modulus ^ (2 - t') +
          (ℑ T : H →L[ℂ] H).modulus ^ v' + (ℑ T : H →L[ℂ] H).modulus ^ (2 - v')) := by
  have h := (rem_opRealPart_add_sub_I_smul (ℜ T : H →L[ℂ] H) (ℑ T : H →L[ℂ] H)
    ht0 ht1 hv0 hv1).1
  rwa [realPart_add_I_smul_imaginaryPart, (ℜ T).2.adjoint_eq, (ℑ T).2.adjoint_eq] at h

end OrderInequalities

end Papers.arxiv_2212_06382

end

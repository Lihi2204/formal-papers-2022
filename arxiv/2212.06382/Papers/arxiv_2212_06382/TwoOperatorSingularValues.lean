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

public import PaperLib.Analysis.InnerProductSpace.OperatorMean.WeightedGeometricMean
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Papers.arxiv_2212_06382.Defs
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Basic
public import TauCeti.Analysis.Normed.Lp.ProdLp

import PaperLib.Analysis.Matrix.BlockSingularValue.AudehKittanehTao
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2212_06382.MixedSchwarz
import Papers.arxiv_2212_06382.SectionOneLemmas
import Papers.arxiv_2212_06382.TwoOperator
import TauCeti.Analysis.InnerProductSpace.Positive.Basic

/-!
# Section 2.2: Two-Operator Singular-Value and Seminorm Inequalities for `arXiv:2212.06382v2`

This module formalizes the singular-value and unitarily invariant seminorm inequalities of
Section 2.2 ("Two-operator inequalities") of Mohammad Sababheh and Hamid Reza Moradi,
*"New orders among Hilbert space operators"*, `arXiv:2212.06382v2`, building on the order
inequalities in `Papers/arxiv_2212_06382/TwoOperator.lean`.

All declarations live strictly in `namespace Papers.arxiv_2212_06382` under standard
Lean axioms.

## Main declarations

* Singular-value and unitarily invariant seminorm bounds (`\eqref{o1}`):
  `rem_tao_comp_singularValues`, `rem_tao_comp_unitarilyInvariantSeminorm`,
  `rem_audehKittaneh_opRealPart_singularValues`, `rem_chenZhang_opRealPart_singularValues`,
  `cor_singularValues_comp_add_sub`, `cor_singularValues_add_sub_I_smul`,
  `cor_singularValues_add_sub_I_smul_rpow`, `cor_singularValues_add_sub_I_smul_modulus`.

## Source correspondence

Corresponds to the singular-value portion of Section 2.2 (`main.tex:614-686`,
`arXiv:2212.06382v2`), alongside `TwoOperator.lean` (`main.tex:483-611`) and
`TwoOperatorComplexSum.lean` (`main.tex:688-691`):
* Remark (`main.tex:614-637`): `rem_tao_comp_singularValues`,
  `rem_tao_comp_unitarilyInvariantSeminorm`, `rem_audehKittaneh_opRealPart_singularValues`,
  `rem_chenZhang_opRealPart_singularValues`.
* Corollary `\label{cor_sing_ST}` (`\eqref{o1}`, `main.tex:640-686`):
  `cor_singularValues_comp_add_sub`, `cor_singularValues_add_sub_I_smul`,
  `cor_singularValues_add_sub_I_smul_rpow`,
  `cor_singularValues_add_sub_I_smul_modulus`.
-/

public section

noncomputable section

open Complex ContinuousLinearMap
open scoped ComplexStarModule InnerProduct InnerProductSpace NNReal

namespace Papers.arxiv_2212_06382

section Helpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma adjoint_smul_clm (c : ℂ) (T : H →L[ℂ] H) : (c • T)† = star c • T† := by
  rw [← star_eq_adjoint, star_smul, star_eq_adjoint]

private lemma adjoint_one_clm : (1 : H →L[ℂ] H)† = 1 :=
  (ContinuousLinearMap.isPositive_one (𝕜 := ℂ) (E := H)).isSelfAdjoint.adjoint_eq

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

private lemma cfc_rpow_eq_rpow {A : H →L[ℂ] H} (hA : 0 ≤ A) {p : ℝ} (hp : 0 ≤ p) :
    cfc (fun t : ℝ ↦ t ^ p) A = A ^ p := by
  by_cases hp0 : p = 0
  · subst hp0
    simp only [Real.rpow_zero]
    rw [cfc_const 1 A, Algebra.algebraMap_eq_smul_one, one_smul, CFC.rpow_zero A hA]
  · have hpos : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
    have hc : ContinuousOn (fun t : ℝ ↦ t ^ p) (Set.Ici 0) :=
      fun t _ ↦ ContinuousAt.continuousWithinAt (Real.continuousAt_rpow_const t p (Or.inr hp))
    rw [cfc_eq_smul_one_add_cfcₙ_sub hA hc, Real.zero_rpow hp0]
    simp only [zero_smul, zero_add, sub_zero]
    lift p to ℝ≥0 using hp
    have hpos' : (0 : ℝ≥0) < p := hpos
    rw [← CFC.nnrpow_eq_rpow hpos', CFC.nnrpow_eq_cfcₙ_real A p hA]

end Helpers

/-! ### Singular-Value and Unitarily Invariant Seminorm Inequalities -/

section SingularValuesAndSeminorms

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H]

/-- **Remark (Tao singular-value bound for `S T`)**:
`2 s_j(S T) \le s_j([[S g^2(|T^*|) S^* \sharp |S^*|^2, S T], [T^* S^*, f(|T|)|T|]])`. -/
theorem rem_tao_comp_singularValues (S T : H →L[ℂ] H) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ici 0)) (hg : ContinuousOn g (Set.Ici 0))
    (hf0 : ∀ t ≥ 0, 0 ≤ f t) (hg0 : ∀ t ≥ 0, 0 ≤ g t) (hfg : ∀ t ≥ 0, f t * g t = t)
    (j : ℕ) :
    2 * (S ∘L T : H →ₗ[ℂ] H).singularValues j ≤
      (blockOp
        (opGeometricMean (S ∘L cfc (fun t ↦ g t ^ 2) (T†).modulus ∘L S†) ((S†).modulus ^ 2))
        (S ∘L T) (T† ∘L S†) (cfc f T.modulus ∘L T.modulus) :
          WithLp 2 (H × H) →ₗ[ℂ] WithLp 2 (H × H)).singularValues j := by
  set P := opGeometricMean (S ∘L cfc (fun t ↦ g t ^ 2) (T†).modulus ∘L S†) ((S†).modulus ^ 2)
  set Q := cfc f T.modulus ∘L T.modulus
  have h13 : 0 ≤ blockOp P (S ∘L T) (T† ∘L S†) Q :=
    blockOp_opGeometricMean_comp_nonneg S T hf hg hf0 hg0 hfg
  have h13' : 0 ≤ blockOp P ((T† ∘L S†)†) (T† ∘L S†) Q := by
    simp only [adjoint_comp, adjoint_adjoint]
    exact h13
  have hT := PaperLib.ContinuousLinearMap.two_mul_singularValues_le_blockOp_of_nonneg h13' j
  have hadj : (T† ∘L S† : H →ₗ[ℂ] H).singularValues j =
      (S ∘L T : H →ₗ[ℂ] H).singularValues j := by
    rw [← adjoint_comp S T, ← ContinuousLinearMap.adjoint_toLinearMap,
      LinearMap.singularValues_adjoint]
  simp only [adjoint_comp, adjoint_adjoint] at hT
  rwa [hadj] at hT

/-- **Remark (Tao unitarily invariant seminorm bound for `S T`)**:
`2 N(S T \oplus 0) \le N([[S g^2(|T^*|) S^* \sharp |S^*|^2, S T], [T^* S^*, f(|T|)|T|]])`. -/
theorem rem_tao_comp_unitarilyInvariantSeminorm
    (N : TauCeti.UnitarilyInvariantSeminorm ℂ (WithLp 2 (H × H)) (WithLp 2 (H × H)))
    (S T : H →L[ℂ] H) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ici 0)) (hg : ContinuousOn g (Set.Ici 0))
    (hf0 : ∀ t ≥ 0, 0 ≤ f t) (hg0 : ∀ t ≥ 0, 0 ≤ g t) (hfg : ∀ t ≥ 0, f t * g t = t) :
    2 * N ((S ∘L T).withLpProdMap 2 (0 : H →L[ℂ] H) :
        WithLp 2 (H × H) →ₗ[ℂ] WithLp 2 (H × H)) ≤
      N (blockOp
        (opGeometricMean (S ∘L cfc (fun t ↦ g t ^ 2) (T†).modulus ∘L S†) ((S†).modulus ^ 2))
        (S ∘L T) (T† ∘L S†) (cfc f T.modulus ∘L T.modulus) :
          WithLp 2 (H × H) →ₗ[ℂ] WithLp 2 (H × H)) := by
  set P := opGeometricMean (S ∘L cfc (fun t ↦ g t ^ 2) (T†).modulus ∘L S†) ((S†).modulus ^ 2)
  set Q := cfc f T.modulus ∘L T.modulus
  have h13 : 0 ≤ blockOp P (S ∘L T) (T† ∘L S†) Q :=
    blockOp_opGeometricMean_comp_nonneg S T hf hg hf0 hg0 hfg
  have h13_swap : 0 ≤ blockOp Q (T† ∘L S†) (S ∘L T) P := by
    have hs := (lemma1_blockOp_swap P Q (S ∘L T)).mp (by rwa [adjoint_comp])
    simpa only [adjoint_comp] using hs
  have h13_swap' : 0 ≤ blockOp Q ((S ∘L T)†) (S ∘L T) P := by
    rwa [adjoint_comp]
  have hN_swap :=
    PaperLib.UnitarilyInvariantSeminorm.two_mul_map_blockOffDiag_le_blockOp N h13_swap'
  rw [adjoint_comp] at hN_swap
  let W : WithLp 2 (H × H) ≃ₗᵢ[ℂ] WithLp 2 (H × H) := LinearIsometryEquiv.withLpProdComm 2 ℂ H H
  have hoff_eq : ((S ∘L T).withLpProdMap 2 (0 : H →L[ℂ] H) :
      WithLp 2 (H × H) →ₗ[ℂ] WithLp 2 (H × H)) =
      (W : WithLp 2 (H × H) →ₗ[ℂ] WithLp 2 (H × H)) ∘ₗ
        (blockOp (0 : H →L[ℂ] H) (0 : H →L[ℂ] H) (S ∘L T) (0 : H →L[ℂ] H) :
          WithLp 2 (H × H) →ₗ[ℂ] WithLp 2 (H × H)) := by
    ext x
    simp [W, blockOp_apply]
  have hblk_eq : (blockOp P (S ∘L T) (T† ∘L S†) Q : WithLp 2 (H × H) →ₗ[ℂ] WithLp 2 (H × H)) =
      (W : WithLp 2 (H × H) →ₗ[ℂ] WithLp 2 (H × H)) ∘ₗ
        (blockOp Q (T† ∘L S†) (S ∘L T) P : WithLp 2 (H × H) →ₗ[ℂ] WithLp 2 (H × H)) ∘ₗ
        (W : WithLp 2 (H × H) →ₗ[ℂ] WithLp 2 (H × H)) := by
    ext x
    simp [W, blockOp_apply, add_comm]
  rw [hoff_eq, N.map_linearIsometryEquiv_comp, hblk_eq, N.map_linearIsometryEquiv_comp,
    N.map_comp_linearIsometryEquiv]
  exact hN_swap

/-- **Remark (Audeh–Kittaneh sandwich on `\label{19}`)**: for `0 ≤ t', v' ≤ 3/2`,
`s_j(\mathcal{R}(S \pm T))` is bounded above by
`\frac{1}{2} s_{j/2}(|S|^{t'} + |S^*|^{2-t'} + |T|^{v'} + |T^*|^{2-v'})`. -/
theorem rem_audehKittaneh_opRealPart_singularValues (S T : H →L[ℂ] H) {t' v' : ℝ}
    (ht0 : 0 ≤ t') (ht1 : t' ≤ 3 / 2) (hv0 : 0 ≤ v') (hv1 : v' ≤ 3 / 2) (j : ℕ) :
    ((ℜ (S + T) : H →L[ℂ] H) : H →ₗ[ℂ] H).singularValues j ≤
        (2⁻¹ : ℝ) *
          (((S.modulus ^ t' + (S†).modulus ^ (2 - t') + T.modulus ^ v' +
              (T†).modulus ^ (2 - v') : H →L[ℂ] H) : H →ₗ[ℂ] H).singularValues (j / 2)) ∧
      ((ℜ (S - T) : H →L[ℂ] H) : H →ₗ[ℂ] H).singularValues j ≤
        (2⁻¹ : ℝ) *
          (((S.modulus ^ t' + (S†).modulus ^ (2 - t') + T.modulus ^ v' +
              (T†).modulus ^ (2 - v') : H →L[ℂ] H) : H →ₗ[ℂ] H).singularValues (j / 2)) := by
  set B := S.modulus ^ t' + (S†).modulus ^ (2 - t') + T.modulus ^ v' + (T†).modulus ^ (2 - v')
  have hadd := cor_opRealPart_add_rpow_le S T ht0 ht1 hv0 hv1
  have hsub := cor_opRealPart_sub_rpow_le S T ht0 ht1 hv0 hv1
  have hs_add := (PaperLib.ContinuousLinearMap.singularValues_le_div_two_of_neg_le_and_le
    (ℜ (S + T)).2 hadd.1 hadd.2).2 j
  have hs_sub := (PaperLib.ContinuousLinearMap.singularValues_le_div_two_of_neg_le_and_le
    (ℜ (S - T)).2 hsub.1 hsub.2).2 j
  have hscale : ((((2⁻¹ : ℝ) : ℂ) • B : H →L[ℂ] H) : H →ₗ[ℂ] H).singularValues (j / 2) =
      (2⁻¹ : ℝ) * (B : H →ₗ[ℂ] H).singularValues (j / 2) := by
    rw [ContinuousLinearMap.toLinearMap_smul, LinearMap.singularValues_smul, Finsupp.smul_apply,
      smul_eq_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hscale] at hs_add hs_sub
  exact ⟨hs_add, hs_sub⟩

/-- **Chen–Zhang singular-value specialization**:
`s_j(\mathcal{R}S) \le \frac{1}{2} s_{j/2}(|S| + |S^*|)`. -/
theorem rem_chenZhang_opRealPart_singularValues (S : H →L[ℂ] H) (j : ℕ) :
    ((ℜ S : H →L[ℂ] H) : H →ₗ[ℂ] H).singularValues j ≤
      (2⁻¹ : ℝ) *
        (((S.modulus + (S†).modulus : H →L[ℂ] H) : H →ₗ[ℂ] H).singularValues (j / 2)) := by
  have h := (rem_audehKittaneh_opRealPart_singularValues S (0 : H →L[ℂ] H)
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 3 / 2)
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 3 / 2) j).1
  have h0mod : (0 : H →L[ℂ] H).modulus = 0 :=
    (ContinuousLinearMap.isPositive_zero (𝕜 := ℂ) (E := H)).modulus_eq
  have h0pow : (0 : H →L[ℂ] H) ^ (1 : ℝ) = 0 := CFC.zero_rpow (by norm_num)
  rw [add_zero, CFC.rpow_one _ S.modulus_nonneg, show (2 - 1 : ℝ) = 1 by norm_num,
    CFC.rpow_one _ (S†).modulus_nonneg, map_zero, h0mod, h0pow, add_zero, add_zero] at h
  exact h

/-- **Corollary (`\eqref{o1}`)**:
`s_j(T_1 T_2 \pm T_3 T_4) \le s_j(((T_1 g^2(|T_2^*|) T_1^*) \sharp |T_1^*|^2 +`
`(T_3 g^2(|T_4^*|) T_3^*) \sharp |T_3^*|^2) \oplus (f(|T_2|)|T_2| + f(|T_4|)|T_4|))`. -/
theorem cor_singularValues_comp_add_sub (T₁ T₂ T₃ T₄ : H →L[ℂ] H) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ici 0)) (hg : ContinuousOn g (Set.Ici 0))
    (hf0 : ∀ t ≥ 0, 0 ≤ f t) (hg0 : ∀ t ≥ 0, 0 ≤ g t) (hfg : ∀ t ≥ 0, f t * g t = t)
    (j : ℕ) :
    ((T₁ ∘L T₂ + T₃ ∘L T₄ : H →L[ℂ] H) : H →ₗ[ℂ] H).singularValues j ≤
        (((opGeometricMean (T₁ ∘L cfc (fun t ↦ g t ^ 2) (T₂†).modulus ∘L T₁†)
            ((T₁†).modulus ^ 2) +
          opGeometricMean (T₃ ∘L cfc (fun t ↦ g t ^ 2) (T₄†).modulus ∘L T₃†)
            ((T₃†).modulus ^ 2)).withLpProdMap 2
          (cfc f T₂.modulus ∘L T₂.modulus + cfc f T₄.modulus ∘L T₄.modulus) :
            WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
          WithLp 2 (H × H) →ₗ[ℂ] WithLp 2 (H × H)).singularValues j ∧
      ((T₁ ∘L T₂ - T₃ ∘L T₄ : H →L[ℂ] H) : H →ₗ[ℂ] H).singularValues j ≤
        (((opGeometricMean (T₁ ∘L cfc (fun t ↦ g t ^ 2) (T₂†).modulus ∘L T₁†)
            ((T₁†).modulus ^ 2) +
          opGeometricMean (T₃ ∘L cfc (fun t ↦ g t ^ 2) (T₄†).modulus ∘L T₃†)
            ((T₃†).modulus ^ 2)).withLpProdMap 2
          (cfc f T₂.modulus ∘L T₂.modulus + cfc f T₄.modulus ∘L T₄.modulus) :
            WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
          WithLp 2 (H × H) →ₗ[ℂ] WithLp 2 (H × H)).singularValues j := by
  have aux : ∀ A B C D : H →L[ℂ] H,
      ((A ∘L B + C ∘L D : H →L[ℂ] H) : H →ₗ[ℂ] H).singularValues j ≤
        (((opGeometricMean (A ∘L cfc (fun t ↦ g t ^ 2) (B†).modulus ∘L A†)
            ((A†).modulus ^ 2) +
          opGeometricMean (C ∘L cfc (fun t ↦ g t ^ 2) (D†).modulus ∘L C†)
            ((C†).modulus ^ 2)).withLpProdMap 2
          (cfc f B.modulus ∘L B.modulus + cfc f D.modulus ∘L D.modulus) :
            WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
          WithLp 2 (H × H) →ₗ[ℂ] WithLp 2 (H × H)).singularValues j := by
    intro A B C D
    have h1 := blockOp_opGeometricMean_comp_nonneg A B hf hg hf0 hg0 hfg
    have h2 := blockOp_opGeometricMean_comp_nonneg C D hf hg hf0 hg0 hfg
    have hsum : 0 ≤ blockOp
        (opGeometricMean (A ∘L cfc (fun t ↦ g t ^ 2) (B†).modulus ∘L A†) ((A†).modulus ^ 2) +
          opGeometricMean (C ∘L cfc (fun t ↦ g t ^ 2) (D†).modulus ∘L C†) ((C†).modulus ^ 2))
        (((A ∘L B + C ∘L D)†)†) ((A ∘L B + C ∘L D)†)
        (cfc f B.modulus ∘L B.modulus + cfc f D.modulus ∘L D.modulus) := by
      have h := add_nonneg h1 h2
      rw [← blockOp_add] at h
      simpa only [adjoint_adjoint, map_add, adjoint_comp] using h
    have hAK := PaperLib.ContinuousLinearMap.singularValues_le_prodMap_of_blockOp_nonneg hsum j
    rw [← ContinuousLinearMap.coe_withLpProdMap] at hAK
    rwa [← ContinuousLinearMap.adjoint_toLinearMap, LinearMap.singularValues_adjoint] at hAK
  refine ⟨aux T₁ T₂ T₃ T₄, ?_⟩
  have hsub := aux T₁ T₂ (-T₃) T₄
  rw [neg_comp, ← sub_eq_add_neg] at hsub
  simp only [map_neg, neg_comp, comp_neg, neg_neg, modulus_neg_eq] at hsub
  exact hsub

/-- **Corollary**:
`s_j(S \pm i T) \le s_j((g(|S^*|) + g(|T^*|)) \oplus (f(|S|)|S| + f(|T|)|T|))`. -/
theorem cor_singularValues_add_sub_I_smul (S T : H →L[ℂ] H) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ici 0)) (hg : ContinuousOn g (Set.Ici 0))
    (hf0 : ∀ t ≥ 0, 0 ≤ f t) (hg0 : ∀ t ≥ 0, 0 ≤ g t) (hfg : ∀ t ≥ 0, f t * g t = t)
    (j : ℕ) :
    ((S + Complex.I • T : H →L[ℂ] H) : H →ₗ[ℂ] H).singularValues j ≤
        (((cfc g (S†).modulus + cfc g (T†).modulus).withLpProdMap 2
          (cfc f S.modulus ∘L S.modulus + cfc f T.modulus ∘L T.modulus) :
            WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
          WithLp 2 (H × H) →ₗ[ℂ] WithLp 2 (H × H)).singularValues j ∧
      ((S - Complex.I • T : H →L[ℂ] H) : H →ₗ[ℂ] H).singularValues j ≤
        (((cfc g (S†).modulus + cfc g (T†).modulus).withLpProdMap 2
          (cfc f S.modulus ∘L S.modulus + cfc f T.modulus ∘L T.modulus) :
            WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
          WithLp 2 (H × H) →ₗ[ℂ] WithLp 2 (H × H)).singularValues j := by
  have h := cor_singularValues_comp_add_sub (1 : H →L[ℂ] H) S (1 : H →L[ℂ] H)
    (Complex.I • T) hf hg hf0 hg0 hfg j
  rw [adjoint_one_clm, (ContinuousLinearMap.isPositive_one (𝕜 := ℂ) (E := H)).modulus_eq,
    one_pow] at h
  simp only [← ContinuousLinearMap.mul_def, one_mul, mul_one] at h
  rwa [adjoint_modulus_smul_I, opGeometricMean_cfc_sq_one (S†).modulus_nonneg hg hg0,
    opGeometricMean_cfc_sq_one (T†).modulus_nonneg hg hg0, modulus_smul_I] at h

/-- **Corollary power specialization (`main.tex:682-683`)**: for `0 ≤ r ≤ 1`,
`s_j(S \pm i T) \le s_j((|S^*|^{1-r} + |T^*|^{1-r}) \oplus (|S|^{1+r} + |T|^{1+r}))`. -/
theorem cor_singularValues_add_sub_I_smul_rpow (S T : H →L[ℂ] H) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (j : ℕ) :
    ((S + Complex.I • T : H →L[ℂ] H) : H →ₗ[ℂ] H).singularValues j ≤
        ((((S†).modulus ^ (1 - r) + (T†).modulus ^ (1 - r)).withLpProdMap 2
          (S.modulus ^ (1 + r) + T.modulus ^ (1 + r)) :
            WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
          WithLp 2 (H × H) →ₗ[ℂ] WithLp 2 (H × H)).singularValues j ∧
      ((S - Complex.I • T : H →L[ℂ] H) : H →ₗ[ℂ] H).singularValues j ≤
        ((((S†).modulus ^ (1 - r) + (T†).modulus ^ (1 - r)).withLpProdMap 2
          (S.modulus ^ (1 + r) + T.modulus ^ (1 + r)) :
            WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
          WithLp 2 (H × H) →ₗ[ℂ] WithLp 2 (H × H)).singularValues j := by
  have hf_cont : ContinuousOn (fun t : ℝ ↦ t ^ r) (Set.Ici 0) :=
    fun t _ ↦ ContinuousAt.continuousWithinAt (Real.continuousAt_rpow_const t r (Or.inr hr0))
  have hg_cont : ContinuousOn (fun t : ℝ ↦ t ^ (1 - r)) (Set.Ici 0) :=
    fun t _ ↦ ContinuousAt.continuousWithinAt
      (Real.continuousAt_rpow_const t (1 - r) (Or.inr (sub_nonneg.mpr hr1)))
  have hf0 : ∀ t : ℝ, 0 ≤ t → 0 ≤ t ^ r := fun t ht ↦ Real.rpow_nonneg ht r
  have hg0 : ∀ t : ℝ, 0 ≤ t → 0 ≤ t ^ (1 - r) := fun t ht ↦ Real.rpow_nonneg ht (1 - r)
  have hfg : ∀ t : ℝ, 0 ≤ t → t ^ r * t ^ (1 - r) = t := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | htpos
    · by_cases hr_zero : r = 0
      · subst hr_zero; simp
      · simp [Real.zero_rpow hr_zero]
    · rw [← Real.rpow_add htpos, add_sub_cancel, Real.rpow_one]
  have h := cor_singularValues_add_sub_I_smul S T hf_cont hg_cont hf0 hg0 hfg j
  have hS1 : cfc (fun t : ℝ ↦ t ^ (1 - r)) (S†).modulus = (S†).modulus ^ (1 - r) :=
    cfc_rpow_eq_rpow (S†).modulus_nonneg (sub_nonneg.mpr hr1)
  have hT1 : cfc (fun t : ℝ ↦ t ^ (1 - r)) (T†).modulus = (T†).modulus ^ (1 - r) :=
    cfc_rpow_eq_rpow (T†).modulus_nonneg (sub_nonneg.mpr hr1)
  have hS2 : cfc (fun t : ℝ ↦ t ^ r) S.modulus ∘L S.modulus = S.modulus ^ (1 + r) := by
    rw [cfc_rpow_eq_rpow S.modulus_nonneg hr0]
    conv_lhs => rhs; rw [← CFC.rpow_one S.modulus S.modulus_nonneg]
    rw [← rpow_add_of_nonneg S.modulus_nonneg hr0 zero_le_one, add_comm]
  have hT2 : cfc (fun t : ℝ ↦ t ^ r) T.modulus ∘L T.modulus = T.modulus ^ (1 + r) := by
    rw [cfc_rpow_eq_rpow T.modulus_nonneg hr0]
    conv_lhs => rhs; rw [← CFC.rpow_one T.modulus T.modulus_nonneg]
    rw [← rpow_add_of_nonneg T.modulus_nonneg hr0 zero_le_one, add_comm]
  rw [hS1, hT1, hS2, hT2] at h
  exact h

/-- **Corollary modulus specialization (`r = 0`)**:
`s_j(S \pm i T) \le s_j((|S^*| + |T^*|) \oplus (|S| + |T|))`. -/
theorem cor_singularValues_add_sub_I_smul_modulus (S T : H →L[ℂ] H) (j : ℕ) :
    ((S + Complex.I • T : H →L[ℂ] H) : H →ₗ[ℂ] H).singularValues j ≤
        ((((S†).modulus + (T†).modulus).withLpProdMap 2 (S.modulus + T.modulus) :
            WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
          WithLp 2 (H × H) →ₗ[ℂ] WithLp 2 (H × H)).singularValues j ∧
      ((S - Complex.I • T : H →L[ℂ] H) : H →ₗ[ℂ] H).singularValues j ≤
        ((((S†).modulus + (T†).modulus).withLpProdMap 2 (S.modulus + T.modulus) :
            WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
          WithLp 2 (H × H) →ₗ[ℂ] WithLp 2 (H × H)).singularValues j := by
  have h := cor_singularValues_add_sub_I_smul_rpow S T le_rfl zero_le_one j
  rw [sub_zero, add_zero, CFC.rpow_one _ (S†).modulus_nonneg, CFC.rpow_one _ (T†).modulus_nonneg,
    CFC.rpow_one _ S.modulus_nonneg, CFC.rpow_one _ T.modulus_nonneg] at h
  exact h

end SingularValuesAndSeminorms

end Papers.arxiv_2212_06382

end

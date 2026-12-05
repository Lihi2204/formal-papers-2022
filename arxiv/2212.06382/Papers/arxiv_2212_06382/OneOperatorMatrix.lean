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
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Papers.arxiv_2212_06382.Defs
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Basic
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Normed.Lp.ProdLp

import PaperLib.Analysis.InnerProductSpace.CartesianNumerical.BlockFormula
import PaperLib.Analysis.InnerProductSpace.OperatorMean.BlockCharacterization
import PaperLib.Analysis.Matrix.BlockSingularValue.AudehKittanehTao
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2212_06382.OneOperator
import TauCeti.Analysis.InnerProductSpace.BlockSum
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.InnerProductSpace.KyFan
import TauCeti.Analysis.InnerProductSpace.Positive.Basic
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Section 2.1: Singular-Value, Seminorm, and Matrix Inequalities for `arXiv:2212.06382v2`

This module formalizes the finite-dimensional singular-value, unitarily invariant seminorm,
matrix, and `2 × 2` strictness-example results from Section 2.1 (`One-operator inequalities`) of
Mohammad Sababheh and Hamid Reza Moradi, *"New orders among Hilbert space operators"*,
`arXiv:2212.06382v2`, building on the operator-order inequalities in
`Papers/arxiv_2212_06382/OneOperator.lean`.

All declarations live strictly in `namespace Papers.arxiv_2212_06382` under standard Lean axioms.

## Main declarations

* Semi-hyponormal singular-value corollaries: `cor_semiHyponormal_singularValues`,
  `cor_semiHyponormal_singularValues_matrix`.
* `(α, β)`-normal singular-value and unitarily invariant seminorm corollaries:
  `cor_alphaBetaNormal_singularValues`, `cor_alphaBetaNormal_singularValues_directSum`,
  `cor_alphaBetaNormal_unitarilyInvariantSeminorm`, `cor_alphaBetaNormal_singularValues_matrix`,
  `cor_alphaBetaNormal_unitarilyInvariantSeminorm_matrix`.
* Explicit `2 × 2` strictness example: `example_alphaBetaNormal_twoByTwo`.

## Source correspondence

Corresponds to the singular-value, unitarily invariant seminorm, and `2 × 2` matrix parts of
Section 2.1 (`main.tex:291-480`, `arXiv:2212.06382v2`):
* Singular-value corollary `\label{cor_sing}` (`main.tex:291-300`):
  `cor_semiHyponormal_singularValues`, `cor_semiHyponormal_singularValues_matrix`.
* Singular-value and unitarily invariant norm corollary (`main.tex:412-419`):
  `cor_alphaBetaNormal_singularValues`, `cor_alphaBetaNormal_singularValues_directSum`,
  `cor_alphaBetaNormal_unitarilyInvariantSeminorm`, `cor_alphaBetaNormal_singularValues_matrix`,
  `cor_alphaBetaNormal_unitarilyInvariantSeminorm_matrix`.
* Explicit `2 × 2` example (`main.tex:463-480`): `example_alphaBetaNormal_twoByTwo`.
-/

public section

noncomputable section

open Complex ContinuousLinearMap Module
open scoped ComplexConjugate ComplexOrder ComplexStarModule InnerProduct InnerProductSpace Matrix
  MatrixOrder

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

end Helpers

section SemiHyponormal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Singular-value inequality for finite-dimensional semi-hyponormal operators:
`s_j(T) ≤ s_j(|T| ⊕ |T|)` and `s_j(\mathcal{R}T) ≤ s_j(|T| ⊕ |T|)`. -/
theorem cor_semiHyponormal_singularValues [FiniteDimensional ℂ H]
    {T : H →L[ℂ] H} (hT : SemiHyponormal T) (j : ℕ) :
    (T : H →ₗ[ℂ] H).singularValues j ≤
      ((T.modulus.withLpProdMap 2 T.modulus :
        WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
          WithLp 2 (H × H) →ₗ[ℂ] WithLp 2 (H × H)).singularValues j ∧
    ((ℜ T : H →L[ℂ] H) : H →ₗ[ℂ] H).singularValues j ≤
      ((T.modulus.withLpProdMap 2 T.modulus :
        WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
          WithLp 2 (H × H) →ₗ[ℂ] WithLp 2 (H × H)).singularValues j := by
  have h1 := PaperLib.ContinuousLinearMap.singularValues_le_prodMap_of_blockOp_nonneg
    (prop_semiHyponormal_blockOp hT) j
  have hblkR : 0 ≤ blockOp T.modulus ((ℜ T : H →L[ℂ] H)†) (ℜ T : H →L[ℂ] H) T.modulus := by
    rw [(ℜ T).2.adjoint_eq]
    exact semiHyponormal_blockOp_opRealPart hT
  have h2 := PaperLib.ContinuousLinearMap.singularValues_le_prodMap_of_blockOp_nonneg hblkR j
  rw [← ContinuousLinearMap.coe_withLpProdMap] at h1 h2
  exact ⟨h1, h2⟩

end SemiHyponormal

section MatrixBridge

private noncomputable def prodEuclideanEquivSumFin (n : ℕ) :
    WithLp 2 (EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n)) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin n ⊕ Fin n) :=
  (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin n ⊕ Fin n ↦ ℂ)).symm

private lemma prodEuclideanEquivSumFin_apply {n : ℕ}
    (x : WithLp 2 (EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n))) :
    prodEuclideanEquivSumFin n x = WithLp.toLp 2 (Sum.elim x.fst.ofLp x.snd.ofLp) := by
  ext i
  rcases i with i | j <;> rfl

private lemma prodEuclideanEquivSumFin_symm_apply {n : ℕ}
    (y : EuclideanSpace ℂ (Fin n ⊕ Fin n)) :
    (prodEuclideanEquivSumFin n).symm y =
      WithLp.toLp 2 (WithLp.toLp 2 (y.ofLp ∘ Sum.inl), WithLp.toLp 2 (y.ofLp ∘ Sum.inr)) :=
  rfl

private lemma toEuclideanCLM_eq_toContinuousLinearMap {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) M = M.toEuclideanLin.toContinuousLinearMap :=
  ContinuousLinearMap.ext fun x ↦ Matrix.toEuclideanCLM_apply M x

private lemma toEuclideanCLM_comp {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    A.toEuclideanLin.toContinuousLinearMap ∘L B.toEuclideanLin.toContinuousLinearMap =
      (A * B).toEuclideanLin.toContinuousLinearMap := by
  rw [← toEuclideanCLM_eq_toContinuousLinearMap, ← toEuclideanCLM_eq_toContinuousLinearMap,
    ← toEuclideanCLM_eq_toContinuousLinearMap, ← ContinuousLinearMap.mul_def]
  exact (_root_.map_mul (Matrix.toEuclideanCLM (𝕜 := ℂ)) A B).symm

private lemma toEuclideanCLM_adjoint {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (A.toEuclideanLin.toContinuousLinearMap)† = Aᴴ.toEuclideanLin.toContinuousLinearMap := by
  rw [← toEuclideanCLM_eq_toContinuousLinearMap, Matrix.adjoint_toEuclideanCLM,
    toEuclideanCLM_eq_toContinuousLinearMap]

private lemma toEuclideanCLM_smul {n : ℕ} (c : ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    c • A.toEuclideanLin.toContinuousLinearMap = (c • A).toEuclideanLin.toContinuousLinearMap := by
  rw [← toEuclideanCLM_eq_toContinuousLinearMap, ← toEuclideanCLM_eq_toContinuousLinearMap]
  exact (_root_.map_smul (Matrix.toEuclideanCLM (𝕜 := ℂ)) c A).symm

private lemma toEuclideanCLM_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    A.toEuclideanLin.toContinuousLinearMap + B.toEuclideanLin.toContinuousLinearMap =
      (A + B).toEuclideanLin.toContinuousLinearMap := by
  rw [← toEuclideanCLM_eq_toContinuousLinearMap, ← toEuclideanCLM_eq_toContinuousLinearMap,
    ← toEuclideanCLM_eq_toContinuousLinearMap]
  exact (_root_.map_add (Matrix.toEuclideanCLM (𝕜 := ℂ)) A B).symm

private lemma toEuclideanCLM_sub {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    A.toEuclideanLin.toContinuousLinearMap - B.toEuclideanLin.toContinuousLinearMap =
      (A - B).toEuclideanLin.toContinuousLinearMap := by
  rw [← toEuclideanCLM_eq_toContinuousLinearMap, ← toEuclideanCLM_eq_toContinuousLinearMap,
    ← toEuclideanCLM_eq_toContinuousLinearMap]
  exact (_root_.map_sub (Matrix.toEuclideanCLM (𝕜 := ℂ)) A B).symm

private lemma conj_toEuclideanCLM_fromBlocks_fin {n : ℕ}
    (A B C D : Matrix (Fin n) (Fin n) ℂ) :
    (prodEuclideanEquivSumFin n).symm.toContinuousLinearMap ∘L
        (Matrix.fromBlocks A B C D).toEuclideanLin.toContinuousLinearMap ∘L
        (prodEuclideanEquivSumFin n).toContinuousLinearMap =
      blockOp A.toEuclideanLin.toContinuousLinearMap
        B.toEuclideanLin.toContinuousLinearMap C.toEuclideanLin.toContinuousLinearMap
        D.toEuclideanLin.toContinuousLinearMap :=
  ContinuousLinearMap.ext fun x ↦ WithLp.ofLp_injective 2 <| Prod.ext
    (by
      simp [prodEuclideanEquivSumFin_symm_apply, prodEuclideanEquivSumFin_apply,
        blockOp_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.fromBlocks_mulVec,
        WithLp.toLp_add])
    (by
      simp [prodEuclideanEquivSumFin_symm_apply, prodEuclideanEquivSumFin_apply,
        blockOp_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.fromBlocks_mulVec,
        WithLp.toLp_add])

private lemma blockOp_nonneg_iff_fromBlocks_posSemidef {n : ℕ}
    (A C B : Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ blockOp A.toEuclideanLin.toContinuousLinearMap
        (C.toEuclideanLin.toContinuousLinearMap†)
        C.toEuclideanLin.toContinuousLinearMap B.toEuclideanLin.toContinuousLinearMap ↔
      (Matrix.fromBlocks A Cᴴ C B).PosSemidef := by
  have hadj : (C.toEuclideanLin.toContinuousLinearMap)† =
      Cᴴ.toEuclideanLin.toContinuousLinearMap :=
    ContinuousLinearMap.ext fun x ↦ ext_inner_left ℂ fun y ↦ by
      rw [adjoint_inner_right, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
      exact (LinearMap.adjoint_inner_right _ _ _).symm
  rw [hadj, ← conj_toEuclideanCLM_fromBlocks_fin A Cᴴ C B, nonneg_iff_isPositive,
    ← isPositive_toLinearMap_iff _]
  have hlin : ((prodEuclideanEquivSumFin n).symm.toContinuousLinearMap ∘L
      (Matrix.fromBlocks A Cᴴ C B).toEuclideanLin.toContinuousLinearMap ∘L
      (prodEuclideanEquivSumFin n).toContinuousLinearMap :
        WithLp 2 (EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n)) →ₗ[ℂ]
          WithLp 2 (EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n))) =
      ((prodEuclideanEquivSumFin n).symm.toLinearMap ∘ₗ
        (Matrix.fromBlocks A Cᴴ C B).toEuclideanLin ∘ₗ
        (prodEuclideanEquivSumFin n).symm.symm.toLinearMap) :=
    LinearMap.ext fun _ ↦ rfl
  rw [hlin,
    LinearMap.isPositive_linearIsometryEquiv_conj_iff (f := (prodEuclideanEquivSumFin n).symm),
    Matrix.isPositive_toEuclideanLin_iff]

/-- Matrix form of the semi-hyponormal singular-value corollary: if `M ∈ M_n(ℂ)` is
semi-hyponormal, then `s_j(M) ≤ s_j(|M| ⊕ |M|)` and `s_j(\mathcal{R}M) ≤ s_j(|M| ⊕ |M|)`. -/
theorem cor_semiHyponormal_singularValues_matrix {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : SemiHyponormal M.toEuclideanLin.toContinuousLinearMap) (j : ℕ) :
    let A : Matrix (Fin n) (Fin n) ℂ :=
      (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm M.toEuclideanLin.toContinuousLinearMap.modulus
    M.toEuclideanLin.singularValues j ≤
      (Matrix.fromBlocks A (0 : Matrix (Fin n) (Fin n) ℂ) 0 A).toEuclideanLin.singularValues j ∧
    (((2⁻¹ : ℝ) : ℂ) • (M + Mᴴ)).toEuclideanLin.singularValues j ≤
      (Matrix.fromBlocks A (0 : Matrix (Fin n) (Fin n) ℂ) 0 A).toEuclideanLin.singularValues j := by
  intro A
  have hA_clm : A.toEuclideanLin.toContinuousLinearMap =
      M.toEuclideanLin.toContinuousLinearMap.modulus := by
    rw [← toEuclideanCLM_eq_toContinuousLinearMap]
    exact (Matrix.toEuclideanCLM (𝕜 := ℂ)).apply_symm_apply _
  have hR_clm : (((2⁻¹ : ℝ) : ℂ) • (M + Mᴴ)).toEuclideanLin.toContinuousLinearMap =
      (ℜ M.toEuclideanLin.toContinuousLinearMap :
        EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) := by
    have hhalf : ((2⁻¹ : ℝ) : ℂ) = (1 / 2 : ℂ) := by
      push_cast
      norm_num
    rw [← toEuclideanCLM_eq_toContinuousLinearMap, map_smul, map_add,
      ← Matrix.adjoint_toEuclideanCLM, toEuclideanCLM_eq_toContinuousLinearMap,
      PaperLib.ContinuousLinearMap.realPart_eq_half_add_adjoint, hhalf]
  have hpsd1 : (Matrix.fromBlocks A Mᴴ M A).PosSemidef := by
    rw [← blockOp_nonneg_iff_fromBlocks_posSemidef, hA_clm]
    exact prop_semiHyponormal_blockOp hM
  have hpsd2 : (Matrix.fromBlocks A (((2⁻¹ : ℝ) : ℂ) • (M + Mᴴ))ᴴ
      (((2⁻¹ : ℝ) : ℂ) • (M + Mᴴ)) A).PosSemidef := by
    rw [← blockOp_nonneg_iff_fromBlocks_posSemidef, hA_clm, hR_clm,
      (ℜ M.toEuclideanLin.toContinuousLinearMap).2.adjoint_eq]
    exact semiHyponormal_blockOp_opRealPart hM
  exact ⟨(PaperLib.Matrix.PosSemidef.singularValues_toEuclideanLin_le_fromBlocks_diag hpsd1).2.2 j,
    (PaperLib.Matrix.PosSemidef.singularValues_toEuclideanLin_le_fromBlocks_diag hpsd2).2.2 j⟩

end MatrixBridge

section AlphaBetaNormalInequalities

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma modulus_le_inv_rpow_opGeometricMean {α β : ℝ} {T : H →L[ℂ] H}
    (h : AlphaBetaNormal α β T) :
    T.modulus ≤ ((α⁻¹ ^ (2⁻¹ : ℝ) : ℝ) : ℂ) • opGeometricMean T.modulus (T†).modulus := by
  have hα : 0 < α := h.pos_left
  have hsqrt : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  have hmono := opGeometricMean_mono T.modulus_nonneg
    (ofReal_smul_nonneg hα.le T.modulus_nonneg) (le_refl T.modulus) h.modulus_lower
  have hlhs : opGeometricMean T.modulus ((α : ℂ) • T.modulus) =
      ((Real.sqrt α : ℝ) : ℂ) • T.modulus := by
    calc
      opGeometricMean T.modulus ((α : ℂ) • T.modulus)
          = opGeometricMean (((1 : ℝ) : ℂ) • T.modulus) ((α : ℂ) • T.modulus) := by simp
      _ = ((Real.sqrt (1 * α) : ℝ) : ℂ) • opGeometricMean T.modulus T.modulus :=
        opGeometricMean_smul_ofReal zero_le_one hα.le T.modulus_nonneg T.modulus_nonneg
      _ = ((Real.sqrt α : ℝ) : ℂ) • T.modulus := by
        rw [one_mul, opGeometricMean_self T.modulus_nonneg]
  rw [hlhs] at hmono
  have hscaled := ofReal_smul_le_ofReal_smul (inv_nonneg.mpr hsqrt.le) hmono
  rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hsqrt.ne', Complex.ofReal_one,
    one_smul] at hscaled
  have hcoeff : (Real.sqrt α)⁻¹ = α⁻¹ ^ (2⁻¹ : ℝ) := by
    rw [Real.sqrt_eq_rpow, one_div, Real.inv_rpow hα.le]
  rwa [hcoeff] at hscaled

private lemma adjoint_modulus_le_rpow_opGeometricMean {α β : ℝ} {T : H →L[ℂ] H}
    (h : AlphaBetaNormal α β T) :
    (T†).modulus ≤ ((β ^ (2⁻¹ : ℝ) : ℝ) : ℂ) • opGeometricMean T.modulus (T†).modulus := by
  have hβ : 0 < β := lt_of_lt_of_le zero_lt_one h.one_le
  have hsqrt : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  have hlow : ((β⁻¹ : ℝ) : ℂ) • (T†).modulus ≤ T.modulus := by
    have hs := ofReal_smul_le_ofReal_smul (inv_nonneg.mpr hβ.le) h.modulus_upper
    rwa [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hβ.ne', Complex.ofReal_one,
      one_smul] at hs
  have hmono := opGeometricMean_mono
    (ofReal_smul_nonneg (inv_nonneg.mpr hβ.le) (T†).modulus_nonneg)
    (T†).modulus_nonneg hlow (le_refl (T†).modulus)
  have hlhs : opGeometricMean (((β⁻¹ : ℝ) : ℂ) • (T†).modulus) (T†).modulus =
      (((Real.sqrt β)⁻¹ : ℝ) : ℂ) • (T†).modulus := by
    calc
      opGeometricMean (((β⁻¹ : ℝ) : ℂ) • (T†).modulus) (T†).modulus
          = opGeometricMean (((β⁻¹ : ℝ) : ℂ) • (T†).modulus)
              (((1 : ℝ) : ℂ) • (T†).modulus) := by simp
      _ = ((Real.sqrt (β⁻¹ * 1) : ℝ) : ℂ) • opGeometricMean (T†).modulus (T†).modulus :=
        opGeometricMean_smul_ofReal (inv_nonneg.mpr hβ.le) zero_le_one
          (T†).modulus_nonneg (T†).modulus_nonneg
      _ = (((Real.sqrt β)⁻¹ : ℝ) : ℂ) • (T†).modulus := by
        rw [mul_one, Real.sqrt_inv, opGeometricMean_self (T†).modulus_nonneg]
  rw [hlhs] at hmono
  have hscaled := ofReal_smul_le_ofReal_smul hsqrt.le hmono
  rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hsqrt.ne', Complex.ofReal_one,
    one_smul] at hscaled
  have hcoeff : Real.sqrt β = β ^ (2⁻¹ : ℝ) := by rw [Real.sqrt_eq_rpow, one_div]
  rwa [hcoeff] at hscaled

omit [CompleteSpace H] in
private lemma singularValues_le_of_nonneg_le [FiniteDimensional ℂ H] {A B : H →L[ℂ] H}
    (hA : 0 ≤ A) (hAB : A ≤ B) (j : ℕ) :
    (A : H →ₗ[ℂ] H).singularValues j ≤ (B : H →ₗ[ℂ] H).singularValues j := by
  have hB : 0 ≤ B := le_trans hA hAB
  have hApos : (A : H →ₗ[ℂ] H).IsPositive :=
    (ContinuousLinearMap.isPositive_toLinearMap_iff _).mpr (nonneg_iff_isPositive.mp hA)
  have hBpos : (B : H →ₗ[ℂ] H).IsPositive :=
    (ContinuousLinearMap.isPositive_toLinearMap_iff _).mpr (nonneg_iff_isPositive.mp hB)
  by_cases hj : j < Module.finrank ℂ H
  · have heig := hApos.isSymmetric.eigenvalue_mono hBpos.isSymmetric rfl
      (fun x ↦ by
        have hre := re_inner_le_of_le hAB x
        simpa [RCLike.re_to_complex, inner_re_symm] using hre)
      ⟨j, hj⟩
    rwa [← PaperLib.LinearMap.IsPositive.singularValues_eq_eigenvalues hApos rfl ⟨j, hj⟩,
      ← PaperLib.LinearMap.IsPositive.singularValues_eq_eigenvalues hBpos rfl ⟨j, hj⟩] at heig
  · rw [LinearMap.singularValues_of_finrank_le _ (Nat.le_of_not_lt hj)]
    exact LinearMap.singularValues_nonneg _ _

/-- Singular-value inequality for finite-dimensional `(α, β)`-normal operators:
`s_j(T) ≤ (β / α)^{1/4} s_j(|T| ♯ |T^*|)` for all `j : ℕ`. -/
theorem cor_alphaBetaNormal_singularValues [FiniteDimensional ℂ H]
    {α β : ℝ} {T : H →L[ℂ] H} (h : AlphaBetaNormal α β T) (j : ℕ) :
    (T : H →ₗ[ℂ] H).singularValues j ≤
      ((β / α) ^ (4⁻¹ : ℝ)) *
        (opGeometricMean T.modulus (T†).modulus : H →ₗ[ℂ] H).singularValues j := by
  have hα : 0 < α := h.pos_left
  have hβ : 0 < β := lt_of_lt_of_le zero_lt_one h.one_le
  set G : H →L[ℂ] H := opGeometricMean T.modulus (T†).modulus
  have hmodT : (T.modulus : H →ₗ[ℂ] H).singularValues j = (T : H →ₗ[ℂ] H).singularValues j :=
    congrArg (fun σ : ℕ →₀ ℝ ↦ σ j)
      (LinearMap.singularValues_eq_of_norm_apply_eq fun x ↦ T.norm_modulus_apply x)
  have hmodTs : ((T†).modulus : H →ₗ[ℂ] H).singularValues j =
      (T : H →ₗ[ℂ] H).singularValues j := by
    have h1 := congrArg (fun σ : ℕ →₀ ℝ ↦ σ j)
      (LinearMap.singularValues_eq_of_norm_apply_eq fun x ↦ (T†).norm_modulus_apply x)
    have h2 : ((T† : H →L[ℂ] H) : H →ₗ[ℂ] H) = LinearMap.adjoint (T : H →ₗ[ℂ] H) :=
      T.adjoint_toLinearMap
    rw [h1, h2, LinearMap.singularValues_adjoint]
  have ha_le : (T : H →ₗ[ℂ] H).singularValues j ≤
      α⁻¹ ^ (2⁻¹ : ℝ) * (G : H →ₗ[ℂ] H).singularValues j := by
    have hle := singularValues_le_of_nonneg_le T.modulus_nonneg
      (modulus_le_inv_rpow_opGeometricMean h) j
    have hsmul :
        ((((α⁻¹ ^ (2⁻¹ : ℝ) : ℝ) : ℂ) • G : H →L[ℂ] H) : H →ₗ[ℂ] H).singularValues j =
          α⁻¹ ^ (2⁻¹ : ℝ) * (G : H →ₗ[ℂ] H).singularValues j := by
      change (((α⁻¹ ^ (2⁻¹ : ℝ) : ℝ) : ℂ) • (G : H →ₗ[ℂ] H)).singularValues j = _
      rw [LinearMap.singularValues_smul, Finsupp.smul_apply, smul_eq_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (inv_nonneg.mpr hα.le) _)]
    rwa [hmodT, hsmul] at hle
  have hb_le : (T : H →ₗ[ℂ] H).singularValues j ≤
      β ^ (2⁻¹ : ℝ) * (G : H →ₗ[ℂ] H).singularValues j := by
    have hle := singularValues_le_of_nonneg_le (T†).modulus_nonneg
      (adjoint_modulus_le_rpow_opGeometricMean h) j
    have hsmul :
        ((((β ^ (2⁻¹ : ℝ) : ℝ) : ℂ) • G : H →L[ℂ] H) : H →ₗ[ℂ] H).singularValues j =
          β ^ (2⁻¹ : ℝ) * (G : H →ₗ[ℂ] H).singularValues j := by
      change (((β ^ (2⁻¹ : ℝ) : ℝ) : ℂ) • (G : H →ₗ[ℂ] H)).singularValues j = _
      rw [LinearMap.singularValues_smul, Finsupp.smul_apply, smul_eq_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hβ.le _)]
    rwa [hmodTs, hsmul] at hle
  have hmin : min (α⁻¹ ^ (2⁻¹ : ℝ)) (β ^ (2⁻¹ : ℝ)) ≤ (β / α) ^ (4⁻¹ : ℝ) := by
    have hmin_nn : 0 ≤ min (α⁻¹ ^ (2⁻¹ : ℝ)) (β ^ (2⁻¹ : ℝ)) :=
      le_min (Real.rpow_nonneg (inv_nonneg.mpr hα.le) _) (Real.rpow_nonneg hβ.le _)
    have hsq : min (α⁻¹ ^ (2⁻¹ : ℝ)) (β ^ (2⁻¹ : ℝ)) ^ 2 ≤ α⁻¹ ^ (2⁻¹ : ℝ) * β ^ (2⁻¹ : ℝ) := by
      rw [sq]
      exact mul_le_mul (min_le_left _ _) (min_le_right _ _) hmin_nn
        (Real.rpow_nonneg (inv_nonneg.mpr hα.le) _)
    have hsqrt := Real.le_sqrt_of_sq_le hsq
    have hcoeff : Real.sqrt (α⁻¹ ^ (2⁻¹ : ℝ) * β ^ (2⁻¹ : ℝ)) = (β / α) ^ (4⁻¹ : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.mul_rpow (inv_nonneg.mpr hα.le) hβ.le,
        ← Real.rpow_mul (by positivity)]
      congr 1
      · rw [div_eq_mul_inv, mul_comm]
      · norm_num
    rwa [hcoeff] at hsqrt
  have hG_nn : 0 ≤ (G : H →ₗ[ℂ] H).singularValues j := LinearMap.singularValues_nonneg _ _
  calc
    (T : H →ₗ[ℂ] H).singularValues j
        ≤ min (α⁻¹ ^ (2⁻¹ : ℝ) * (G : H →ₗ[ℂ] H).singularValues j)
            (β ^ (2⁻¹ : ℝ) * (G : H →ₗ[ℂ] H).singularValues j) := le_min ha_le hb_le
    _ = min (α⁻¹ ^ (2⁻¹ : ℝ)) (β ^ (2⁻¹ : ℝ)) * (G : H →ₗ[ℂ] H).singularValues j :=
      (min_mul_of_nonneg _ _ hG_nn).symm
    _ ≤ (β / α) ^ (4⁻¹ : ℝ) * (G : H →ₗ[ℂ] H).singularValues j := by gcongr

/-- Direct-sum singular-value inequality for finite-dimensional `(α, β)`-normal operators:
`s_j(T) ≤ (β / α)^{1/4} s_j((|T| ♯ |T^*|) ⊕ (|T| ♯ |T^*|))` for all `j : ℕ`. -/
theorem cor_alphaBetaNormal_singularValues_directSum [FiniteDimensional ℂ H]
    {α β : ℝ} {T : H →L[ℂ] H} (h : AlphaBetaNormal α β T) (j : ℕ) :
    (T : H →ₗ[ℂ] H).singularValues j ≤
      ((β / α) ^ (4⁻¹ : ℝ)) *
        (((opGeometricMean T.modulus (T†).modulus).withLpProdMap 2
            (opGeometricMean T.modulus (T†).modulus) :
            WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
          WithLp 2 (H × H) →ₗ[ℂ] WithLp 2 (H × H)).singularValues j := by
  have hβ : 0 < β := lt_of_lt_of_le zero_lt_one h.one_le
  have hc_nn : 0 ≤ (β / α) ^ (4⁻¹ : ℝ) := Real.rpow_nonneg (div_nonneg hβ.le h.pos_left.le) _
  set G : H →L[ℂ] H := opGeometricMean T.modulus (T†).modulus
  have h1 := cor_alphaBetaNormal_singularValues h j
  have h2 : (G : H →ₗ[ℂ] H).singularValues j ≤ (G : H →ₗ[ℂ] H).singularValues (j / 2) :=
    (G : H →ₗ[ℂ] H).singularValues_antitone (Nat.div_le_self j 2)
  have h3 : (((G.withLpProdMap 2 G : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
        WithLp 2 (H × H) →ₗ[ℂ] WithLp 2 (H × H))).singularValues j =
      (G : H →ₗ[ℂ] H).singularValues (j / 2) := by
    rw [ContinuousLinearMap.coe_withLpProdMap]
    exact LinearMap.singularValues_prodMap_withLpMap_self (G : H →ₗ[ℂ] H) j
  rw [h3]
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hc_nn)

/-- Unitarily invariant seminorm inequality for finite-dimensional `(α, β)`-normal operators:
`N(T) ≤ (β / α)^{1/4} N(|T| ♯ |T^*|)`. -/
theorem cor_alphaBetaNormal_unitarilyInvariantSeminorm [FiniteDimensional ℂ H]
    {α β : ℝ} {T : H →L[ℂ] H} (h : AlphaBetaNormal α β T)
    (N : TauCeti.UnitarilyInvariantSeminorm ℂ H H) :
    N (T : H →ₗ[ℂ] H) ≤
      ((β / α) ^ (4⁻¹ : ℝ)) * N (opGeometricMean T.modulus (T†).modulus : H →ₗ[ℂ] H) := by
  have hα : 0 < α := h.pos_left
  have hβ : 0 < β := lt_of_lt_of_le zero_lt_one h.one_le
  have hc_nn : 0 ≤ (β / α) ^ (4⁻¹ : ℝ) := Real.rpow_nonneg (div_nonneg hβ.le hα.le) _
  set G : H →L[ℂ] H := opGeometricMean T.modulus (T†).modulus
  have hkyFan (k : ℕ) : (T : H →ₗ[ℂ] H).kyFanSum k ≤
      ((((β / α) ^ (4⁻¹ : ℝ) : ℝ) : ℂ) • (G : H →ₗ[ℂ] H)).kyFanSum k := by
    rw [LinearMap.kyFanSum_smul, Complex.norm_real, Real.norm_of_nonneg hc_nn,
      LinearMap.kyFanSum_def, LinearMap.kyFanSum_def, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ cor_alphaBetaNormal_singularValues h j
  have hN := N.map_le_of_kyFanSum_le hkyFan
  rwa [map_smul_eq_mul, Complex.norm_real, Real.norm_of_nonneg hc_nn] at hN

/-- Matrix singular-value inequality for `(α, β)`-normal matrices:
`s_j(M) ≤ (β / α)^{1/4} s_j(|M| ♯ |M^*|)`. -/
theorem cor_alphaBetaNormal_singularValues_matrix {n : ℕ}
    {α β : ℝ} {M : Matrix (Fin n) (Fin n) ℂ}
    (h : AlphaBetaNormal α β M.toEuclideanLin.toContinuousLinearMap) (j : ℕ) :
    let GM : Matrix (Fin n) (Fin n) ℂ :=
      (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
        (opGeometricMean M.toEuclideanLin.toContinuousLinearMap.modulus
          (M.toEuclideanLin.toContinuousLinearMap†).modulus)
    M.toEuclideanLin.singularValues j ≤
      ((β / α) ^ (4⁻¹ : ℝ)) * GM.toEuclideanLin.singularValues j := by
  intro GM
  have hGM : (opGeometricMean M.toEuclideanLin.toContinuousLinearMap.modulus
      (M.toEuclideanLin.toContinuousLinearMap†).modulus :
        EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)) = GM.toEuclideanLin :=
    LinearMap.ext fun x ↦ by
      rw [← Matrix.toEuclideanCLM_apply]
      exact DFunLike.congr_fun ((Matrix.toEuclideanCLM (𝕜 := ℂ)).apply_symm_apply _).symm x
  simpa only [LinearMap.coe_toContinuousLinearMap, hGM] using
    cor_alphaBetaNormal_singularValues h j

/-- Matrix unitarily invariant seminorm inequality for `(α, β)`-normal matrices:
`N(M) ≤ (β / α)^{1/4} N(|M| ♯ |M^*|)`. -/
theorem cor_alphaBetaNormal_unitarilyInvariantSeminorm_matrix {n : ℕ}
    {α β : ℝ} {M : Matrix (Fin n) (Fin n) ℂ}
    (h : AlphaBetaNormal α β M.toEuclideanLin.toContinuousLinearMap)
    (N : TauCeti.UnitarilyInvariantSeminorm ℂ
      (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin n))) :
    let GM : Matrix (Fin n) (Fin n) ℂ :=
      (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
        (opGeometricMean M.toEuclideanLin.toContinuousLinearMap.modulus
          (M.toEuclideanLin.toContinuousLinearMap†).modulus)
    N M.toEuclideanLin ≤ ((β / α) ^ (4⁻¹ : ℝ)) * N GM.toEuclideanLin := by
  intro GM
  have hGM : (opGeometricMean M.toEuclideanLin.toContinuousLinearMap.modulus
      (M.toEuclideanLin.toContinuousLinearMap†).modulus :
        EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)) = GM.toEuclideanLin :=
    LinearMap.ext fun x ↦ by
      rw [← Matrix.toEuclideanCLM_apply]
      exact DFunLike.congr_fun ((Matrix.toEuclideanCLM (𝕜 := ℂ)).apply_symm_apply _).symm x
  simpa only [LinearMap.coe_toContinuousLinearMap, hGM] using
    cor_alphaBetaNormal_unitarilyInvariantSeminorm h N

end AlphaBetaNormalInequalities

section Example

/-- Explicit `2 × 2` example for `T = [[1, 0], [1, 1]]`: `T` is `(α, β)`-normal with
`α^2 = (3 - √5) / 2`, `β^2 = (3 + √5) / 2`, `|\mathcal{R}T| = [[1, 1/2], [1/2, 1]]`, and both
modulus inequalities are strict. -/
theorem example_alphaBetaNormal_twoByTwo :
    let T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      (Matrix.of ![![(1 : ℂ), 0], ![1, 1]]).toEuclideanLin.toContinuousLinearMap
    let α : ℝ := Real.sqrt ((3 - Real.sqrt 5) / 2)
    let β : ℝ := Real.sqrt ((3 + Real.sqrt 5) / 2)
    AlphaBetaNormal α β T ∧
      (ℜ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).modulus =
        (Matrix.of ![![(1 : ℂ), 2⁻¹], ![2⁻¹, 1]]).toEuclideanLin.toContinuousLinearMap ∧
      (ℜ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).modulus <
        (Real.sqrt ((1 + β ^ 2) / 2) : ℂ) • T.modulus ∧
      (ℜ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).modulus <
        (Real.sqrt ((1 + α ^ 2) / (2 * α ^ 2)) : ℂ) • (T†).modulus := by
  intro T α β
  let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(1 : ℂ), 0], ![1, 1]]
  have hT_eq : T = M.toEuclideanLin.toContinuousLinearMap := rfl
  have hsqrt5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsqrt5_lt3 : Real.sqrt 5 < 3 := by nlinarith [Real.sqrt_nonneg 5, hsqrt5_sq]
  have hsqrt5_gt2 : 2 < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5, hsqrt5_sq]
  have hr_pos : 0 < (3 - Real.sqrt 5) / 2 := by linarith
  have hs_pos : 0 < (3 + Real.sqrt 5) / 2 := by linarith
  have hα_pos : 0 < α := Real.sqrt_pos.mpr hr_pos
  have hα_le_one : α ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  have hone_le_β : 1 ≤ β := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  have hα_sq : α ^ 2 = (3 - Real.sqrt 5) / 2 := Real.sq_sqrt hr_pos.le
  have hβ_sq : β ^ 2 = (3 + Real.sqrt 5) / 2 := Real.sq_sqrt hs_pos.le
  have hT_mod2 : T.modulus ^ 2 =
      (Matrix.of ![![(2 : ℂ), 1], ![1, 1]]).toEuclideanLin.toContinuousLinearMap := by
    rw [pow_two, ContinuousLinearMap.mul_def, T.modulus_comp_modulus, hT_eq,
      toEuclideanCLM_adjoint, toEuclideanCLM_comp]
    congr 2
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hTs_mod2 : (T†).modulus ^ 2 =
      (Matrix.of ![![(1 : ℂ), 1], ![1, 2]]).toEuclideanLin.toContinuousLinearMap := by
    rw [pow_two, ContinuousLinearMap.mul_def, (T†).modulus_comp_modulus, adjoint_adjoint, hT_eq,
      toEuclideanCLM_adjoint, toEuclideanCLM_comp]
    congr 2
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hlow : ((α ^ 2 : ℝ) : ℂ) • (T.modulus ^ 2) ≤ (T†).modulus ^ 2 := by
    rw [hT_mod2, hTs_mod2, toEuclideanCLM_smul, ContinuousLinearMap.le_def,
      toEuclideanCLM_sub, ← isPositive_toLinearMap_iff,
      LinearMap.coe_toContinuousLinearMap, Matrix.isPositive_toEuclideanLin_iff]
    let r : ℝ := (3 - Real.sqrt 5) / 2
    have hr12 : 0 < 1 - 2 * r := by dsimp [r]; linarith
    have hr_rel : (1 - r) ^ 2 = (1 - 2 * r) * (2 - r) := by
      dsimp [r]
      nlinarith [hsqrt5_sq]
    let B : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of ![![(Real.sqrt (1 - 2 * r) : ℂ),
        (((1 - r) / Real.sqrt (1 - 2 * r) : ℝ) : ℂ)], ![0, 0]]
    have hfac : Matrix.of ![![(1 : ℂ), 1], ![1, 2]] -
        ((α ^ 2 : ℝ) : ℂ) • Matrix.of ![![(2 : ℂ), 1], ![1, 1]] = Bᴴ * B := by
      have hsq_b : Real.sqrt (1 - 2 * r) ^ 2 = 1 - 2 * r := Real.sq_sqrt hr12.le
      have hsqrt_ne : Real.sqrt (1 - 2 * r) ≠ 0 := (Real.sqrt_pos.mpr hr12).ne'
      have hsqrtC_ne : (Real.sqrt (1 - 2 * r) : ℂ) ≠ 0 := by exact_mod_cast hsqrt_ne
      have hsq_bC : (Real.sqrt (1 - 2 * r) : ℂ) ^ 2 = ((1 - 2 * r : ℝ) : ℂ) := by
        exact_mod_cast hsq_b
      have hr_relC : (1 - (r : ℂ)) ^ 2 = (1 - 2 * (r : ℂ)) * (2 - (r : ℂ)) := by
        exact_mod_cast hr_rel
      have hαr : α ^ 2 = r := hα_sq
      rw [hαr]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [B, Matrix.mul_apply, Fin.sum_univ_two, Complex.conj_ofReal] <;>
        field_simp [hsqrtC_ne] <;>
        rw [hsq_bC] <;>
        push_cast <;>
        (try rw [hr_relC]) <;>
        ring
    rw [hfac]
    exact Matrix.posSemidef_conjTranspose_mul_self B
  have hupp : (T†).modulus ^ 2 ≤ ((β ^ 2 : ℝ) : ℂ) • (T.modulus ^ 2) := by
    rw [hT_mod2, hTs_mod2, toEuclideanCLM_smul, ContinuousLinearMap.le_def,
      toEuclideanCLM_sub, ← isPositive_toLinearMap_iff,
      LinearMap.coe_toContinuousLinearMap, Matrix.isPositive_toEuclideanLin_iff]
    let s : ℝ := (3 + Real.sqrt 5) / 2
    have hs21 : 0 < 2 * s - 1 := by dsimp [s]; linarith
    have hs_rel : (s - 1) ^ 2 = (2 * s - 1) * (s - 2) := by
      dsimp [s]
      nlinarith [hsqrt5_sq]
    let D : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of ![![(Real.sqrt (2 * s - 1) : ℂ),
        (((s - 1) / Real.sqrt (2 * s - 1) : ℝ) : ℂ)], ![0, 0]]
    have hfac : ((β ^ 2 : ℝ) : ℂ) • Matrix.of ![![(2 : ℂ), 1], ![1, 1]] -
        Matrix.of ![![(1 : ℂ), 1], ![1, 2]] = Dᴴ * D := by
      have hsq_d : Real.sqrt (2 * s - 1) ^ 2 = 2 * s - 1 := Real.sq_sqrt hs21.le
      have hsqrt_ne : Real.sqrt (2 * s - 1) ≠ 0 := (Real.sqrt_pos.mpr hs21).ne'
      have hsqrtC_ne : (Real.sqrt (2 * s - 1) : ℂ) ≠ 0 := by exact_mod_cast hsqrt_ne
      have hsq_dC : (Real.sqrt (2 * s - 1) : ℂ) ^ 2 = ((2 * s - 1 : ℝ) : ℂ) := by
        exact_mod_cast hsq_d
      have hs_relC : ((s : ℂ) - 1) ^ 2 = (2 * (s : ℂ) - 1) * ((s : ℂ) - 2) := by
        exact_mod_cast hs_rel
      have hβs : β ^ 2 = s := hβ_sq
      rw [hβs]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [D, Matrix.mul_apply, Fin.sum_univ_two, Complex.conj_ofReal] <;>
        field_simp [hsqrtC_ne] <;>
        rw [hsq_dC] <;>
        push_cast <;>
        (try rw [hs_relC]) <;>
        ring
    rw [hfac]
    exact Matrix.posSemidef_conjTranspose_mul_self D
  have hAB : AlphaBetaNormal α β T :=
    (alphaBetaNormal_iff α β T).mpr ⟨hα_pos, hα_le_one, hone_le_β, hlow, hupp⟩
  let R : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(1 : ℂ), 2⁻¹], ![2⁻¹, 1]]
  have hR_eq : (ℜ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      R.toEuclideanLin.toContinuousLinearMap := by
    rw [PaperLib.ContinuousLinearMap.realPart_eq_half_add_adjoint, hT_eq,
      toEuclideanCLM_adjoint, toEuclideanCLM_add, toEuclideanCLM_smul]
    congr 2
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, R] <;> norm_num
  have hR_pos :
      (ℜ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).IsPositive := by
    rw [hR_eq, ← isPositive_toLinearMap_iff, LinearMap.coe_toContinuousLinearMap,
      Matrix.isPositive_toEuclideanLin_iff]
    let E : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of ![![(1 : ℂ), 2⁻¹], ![0, ((Real.sqrt 3 / 2 : ℝ) : ℂ)]]
    have hfac : R = Eᴴ * E := by
      have h3 : ((Real.sqrt 3 : ℂ) / 2) * ((Real.sqrt 3 : ℂ) / 2) = (3 / 4 : ℂ) := by
        have hsq3 : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = (3 : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
          norm_num
        calc
          ((Real.sqrt 3 : ℂ) / 2) * ((Real.sqrt 3 : ℂ) / 2) =
              ((Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ)) / 4 := by ring
          _ = (3 / 4 : ℂ) := by rw [hsq3]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [R, E, Matrix.mul_apply, Fin.sum_univ_two, Complex.conj_ofReal, map_inv₀,
          map_ofNat, h3]
      norm_num
    rw [hfac]
    exact Matrix.posSemidef_conjTranspose_mul_self E
  have hR_mod :
      (ℜ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).modulus =
        R.toEuclideanLin.toContinuousLinearMap := by
    rw [hR_pos.modulus_eq, hR_eq]
  have ⟨hle_adj, hle_mod⟩ := thm_alphaBetaNormal_abs_opRealPart_le hAB
  let e0 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
  have hR2_e0 :
      ⟪e0, ((ℜ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ^ 2) e0⟫_ℂ =
        (5 / 4 : ℂ) := by
    have hR2 :
        (ℜ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ^ 2 =
          (R * R).toEuclideanLin.toContinuousLinearMap := by
      rw [hR_eq, pow_two, ContinuousLinearMap.mul_def, toEuclideanCLM_comp]
    rw [hR2, ← toEuclideanCLM_eq_toContinuousLinearMap, Matrix.toEuclideanCLM_apply]
    simp [e0, R, Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.inner_single_left]
    norm_num
  have hR2_e0_re :
      (⟪e0, ((ℜ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ^ 2) e0⟫_ℂ).re =
        5 / 4 := by
    rw [hR2_e0]
    norm_num
  have hT2_e0_val : ⟪e0, (T.modulus ^ 2) e0⟫_ℂ = 2 := by
    rw [hT_mod2, ← toEuclideanCLM_eq_toContinuousLinearMap, Matrix.toEuclideanCLM_apply]
    simp [e0, Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.inner_single_left]
  have hTs2_e0_val : ⟪e0, ((T†).modulus ^ 2) e0⟫_ℂ = 1 := by
    rw [hTs_mod2, ← toEuclideanCLM_eq_toContinuousLinearMap, Matrix.toEuclideanCLM_apply]
    simp [e0, Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.inner_single_left]
  have hne_mod :
      (ℜ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).modulus ≠
        (Real.sqrt ((1 + β ^ 2) / 2) : ℂ) • T.modulus := by
    intro heq
    have hsq_eq :
        (ℜ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ^ 2 =
          (((1 + β ^ 2) / 2 : ℝ) : ℂ) • (T.modulus ^ 2) := by
      have heq2 := congrArg (fun X ↦ X ^ 2) heq
      rw [pow_two, ContinuousLinearMap.mul_def,
        (ℜ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).modulus_comp_modulus,
        (ℜ T).2.adjoint_eq, ← ContinuousLinearMap.mul_def, ← pow_two] at heq2
      have hsq_sc :
          (Real.sqrt ((1 + β ^ 2) / 2) : ℂ) * (Real.sqrt ((1 + β ^ 2) / 2) : ℂ) =
            (((1 + β ^ 2) / 2 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
      have hsq_rhs : ((Real.sqrt ((1 + β ^ 2) / 2) : ℂ) • T.modulus) ^ 2 =
          (((1 + β ^ 2) / 2 : ℝ) : ℂ) • (T.modulus ^ 2) := by
        nth_rw 1 [pow_two]
        rw [ContinuousLinearMap.mul_def, smul_comp, comp_smul, smul_smul, hsq_sc,
          ← ContinuousLinearMap.mul_def, ← pow_two]
      rwa [hsq_rhs] at heq2
    have he0 := congrArg (fun X : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
      (⟪e0, X e0⟫_ℂ).re) hsq_eq
    have hT2_e0 : (⟪e0, ((((1 + β ^ 2) / 2 : ℝ) : ℂ) • (T.modulus ^ 2)) e0⟫_ℂ).re =
        1 + β ^ 2 := by
      rw [smul_apply, inner_smul_right, hT2_e0_val, ← Complex.ofReal_ofNat,
        ← Complex.ofReal_mul, Complex.ofReal_re]
      ring
    rw [hR2_e0_re, hT2_e0] at he0
    linarith [Real.sqrt_nonneg 5]
  have hne_adj :
      (ℜ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).modulus ≠
        (Real.sqrt ((1 + α ^ 2) / (2 * α ^ 2)) : ℂ) • (T†).modulus := by
    intro heq
    have hsq_eq :
        (ℜ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ^ 2 =
          (((1 + α ^ 2) / (2 * α ^ 2) : ℝ) : ℂ) • ((T†).modulus ^ 2) := by
      have heq2 := congrArg (fun X ↦ X ^ 2) heq
      rw [pow_two, ContinuousLinearMap.mul_def,
        (ℜ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).modulus_comp_modulus,
        (ℜ T).2.adjoint_eq, ← ContinuousLinearMap.mul_def, ← pow_two] at heq2
      have hsq_sc :
          (Real.sqrt ((1 + α ^ 2) / (2 * α ^ 2)) : ℂ) *
              (Real.sqrt ((1 + α ^ 2) / (2 * α ^ 2)) : ℂ) =
            (((1 + α ^ 2) / (2 * α ^ 2) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
      have hsq_rhs : ((Real.sqrt ((1 + α ^ 2) / (2 * α ^ 2)) : ℂ) • (T†).modulus) ^ 2 =
          (((1 + α ^ 2) / (2 * α ^ 2) : ℝ) : ℂ) • ((T†).modulus ^ 2) := by
        nth_rw 1 [pow_two]
        rw [ContinuousLinearMap.mul_def, smul_comp, comp_smul, smul_smul, hsq_sc,
          ← ContinuousLinearMap.mul_def, ← pow_two]
      rwa [hsq_rhs] at heq2
    have he0 := congrArg (fun X : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
      (⟪e0, X e0⟫_ℂ).re) hsq_eq
    have hTs2_e0 :
        (⟪e0, ((((1 + α ^ 2) / (2 * α ^ 2) : ℝ) : ℂ) • ((T†).modulus ^ 2)) e0⟫_ℂ).re =
          (1 + α ^ 2) / (2 * α ^ 2) := by
      rw [smul_apply, inner_smul_right, hTs2_e0_val, mul_one, Complex.ofReal_re]
    rw [hR2_e0_re, hTs2_e0] at he0
    have hα2_pos : 0 < α ^ 2 := sq_pos_of_pos hα_pos
    have hgt : (5 / 4 : ℝ) < (1 + α ^ 2) / (2 * α ^ 2) := by
      rw [lt_div_iff₀ (by positivity), hα_sq]
      linarith [hsqrt5_gt2]
    linarith
  exact ⟨hAB, hR_mod, lt_of_le_of_ne hle_mod hne_mod, lt_of_le_of_ne hle_adj hne_adj⟩

end Example

end Papers.arxiv_2212_06382

end

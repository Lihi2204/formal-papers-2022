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
public import TauCeti.Analysis.InnerProductSpace.KyFan
public import TauCeti.Analysis.InnerProductSpace.Positive.Basic
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Basic
public import TauCeti.Analysis.Matrix.EuclideanLin

import PaperLib.Analysis.Matrix.BlockSingularValue.ComplexSum

/-!
# Section 2.2: Positive-Operator Complex-Sum Bounds for `arXiv:2212.06382v2`

This module formalizes the valid positive-operator and positive-semidefinite-matrix complex-sum
(`S ± i T`) counterparts from the concluding remark of Section 2.2 (`main.tex:688-691`,
`arXiv:2212.06382v2`) of Mohammad Sababheh and Hamid Reza Moradi,
*"New orders among Hilbert space operators"*, `arXiv:2212.06382v2`.

The remaining Section 2.2 order and singular-value inequalities live in
`Papers/arxiv_2212_06382/TwoOperator.lean` and
`Papers/arxiv_2212_06382/TwoOperatorSingularValues.lean`; counterexamples showing that pointwise
singular-value domination `s_1(S + i T) ≤ s_1(S + T)` fails for non-commuting `2 × 2` matrices
live in `Papers/arxiv_2212_06382/ErrataComplexSum.lean`.

All declarations live strictly in `namespace Papers.arxiv_2212_06382` under standard
Lean axioms.

## Main declarations

* `rem_posSemidef_complexSum_valid`, `rem_posSemidef_matrix_complexSum_valid`.

## Source correspondence

Corresponds to the concluding remark of Section 2.2 (`main.tex:688-691`, `arXiv:2212.06382v2`):
* `rem_posSemidef_complexSum_valid`: operator form on finite-dimensional complex Hilbert spaces.
* `rem_posSemidef_matrix_complexSum_valid`: matrix form (from
  `PaperLib/Analysis/Matrix/BlockSingularValue/ComplexSum.lean`).
-/

public section

noncomputable section

open Complex ContinuousLinearMap
open scoped InnerProduct InnerProductSpace ComplexOrder

namespace Papers.arxiv_2212_06382

section Helpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma adjoint_smul_clm (c : ℂ) (T : H →L[ℂ] H) : (c • T)† = star c • T† := by
  rw [← star_eq_adjoint, star_smul, star_eq_adjoint]

end Helpers

/-! ### Positive-Operator and Matrix Complex-Sum Counterparts -/

section OperatorComplexSum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H]

/-- **Remark valid counterparts (operator form)**: for positive operators `S, T ≥ 0` on a
finite-dimensional complex Hilbert space `H`:
(1) Ky Fan sum domination `K_k(S \pm i T) \le K_k(S + T)`;
(2) unitarily invariant seminorm domination `N(S \pm i T) \le N(S + T)`;
(3) top singular-value domination `s_0(S \pm i T) \le s_0(S + T)`;
(4) pointwise singular-value domination `s_j(S \pm i T) \le s_j(S + T)` when `S` and `T` commute.
(For general non-commuting `2 × 2` positive definite matrices, `s_1(S + i T) \le s_1(S + T)`
fails; see `PaperLib/Analysis/Matrix/BlockSingularValue/ComplexSum.lean`.) -/
theorem rem_posSemidef_complexSum_valid {S T : H →L[ℂ] H} (hS : 0 ≤ S) (hT : 0 ≤ T) :
    (∀ k : ℕ, ((S + Complex.I • T : H →L[ℂ] H) : H →ₗ[ℂ] H).kyFanSum k ≤
        ((S + T : H →L[ℂ] H) : H →ₗ[ℂ] H).kyFanSum k ∧
      ((S - Complex.I • T : H →L[ℂ] H) : H →ₗ[ℂ] H).kyFanSum k ≤
        ((S + T : H →L[ℂ] H) : H →ₗ[ℂ] H).kyFanSum k) ∧
    (∀ N : TauCeti.UnitarilyInvariantSeminorm ℂ H H,
      N ((S + Complex.I • T : H →L[ℂ] H) : H →ₗ[ℂ] H) ≤ N ((S + T : H →L[ℂ] H) : H →ₗ[ℂ] H) ∧
        N ((S - Complex.I • T : H →L[ℂ] H) : H →ₗ[ℂ] H) ≤ N ((S + T : H →L[ℂ] H) : H →ₗ[ℂ] H)) ∧
    (((S + Complex.I • T : H →L[ℂ] H) : H →ₗ[ℂ] H).singularValues 0 ≤
        ((S + T : H →L[ℂ] H) : H →ₗ[ℂ] H).singularValues 0 ∧
      ((S - Complex.I • T : H →L[ℂ] H) : H →ₗ[ℂ] H).singularValues 0 ≤
        ((S + T : H →L[ℂ] H) : H →ₗ[ℂ] H).singularValues 0) ∧
    (Commute S T → ∀ j : ℕ,
      ((S + Complex.I • T : H →L[ℂ] H) : H →ₗ[ℂ] H).singularValues j ≤
        ((S + T : H →L[ℂ] H) : H →ₗ[ℂ] H).singularValues j ∧
      ((S - Complex.I • T : H →L[ℂ] H) : H →ₗ[ℂ] H).singularValues j ≤
        ((S + T : H →L[ℂ] H) : H →ₗ[ℂ] H).singularValues j) := by
  have hSpos : (S : H →ₗ[ℂ] H).IsPositive :=
    (ContinuousLinearMap.isPositive_toLinearMap_iff S).mpr (nonneg_iff_isPositive.mp hS)
  have hTpos : (T : H →ₗ[ℂ] H).IsPositive :=
    (ContinuousLinearMap.isPositive_toLinearMap_iff T).mpr (nonneg_iff_isPositive.mp hT)
  refine ⟨fun k ↦ ⟨by simpa only [ContinuousLinearMap.toLinearMap_add,
          ContinuousLinearMap.toLinearMap_smul] using
        LinearMap.kyFanSum_add_I_smul_le_of_isPositive hSpos hTpos k,
      by simpa only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_sub,
          ContinuousLinearMap.toLinearMap_smul] using
        LinearMap.kyFanSum_sub_I_smul_le_of_isPositive hSpos hTpos k⟩,
    fun N ↦ ⟨by simpa only [ContinuousLinearMap.toLinearMap_add,
          ContinuousLinearMap.toLinearMap_smul] using
        N.map_add_I_smul_le_of_isPositive hSpos hTpos,
      by simpa only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_sub,
          ContinuousLinearMap.toLinearMap_smul] using
        N.map_sub_I_smul_le_of_isPositive hSpos hTpos⟩,
    ⟨by simpa only [ContinuousLinearMap.toLinearMap_add,
          ContinuousLinearMap.toLinearMap_smul] using
        LinearMap.singularValues_zero_add_I_smul_le_of_isPositive hSpos hTpos,
      by simpa only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_sub,
          ContinuousLinearMap.toLinearMap_smul] using
        LinearMap.singularValues_zero_sub_I_smul_le_of_isPositive hSpos hTpos⟩,
    fun hcomm j ↦ ?_⟩
  have hST_comp : S ∘L T = T ∘L S := hcomm.eq
  have hTS : ∀ y : H, T (S y) = S (T y) := fun y ↦ by
    simpa only [comp_apply] using (DFunLike.congr_fun hST_comp y).symm
  have hST_comm : Commute (S : H →ₗ[ℂ] H) (T : H →ₗ[ℂ] H) := by
    rw [commute_iff_eq, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      ← ContinuousLinearMap.toLinearMap_comp, ← ContinuousLinearMap.toLinearMap_comp, hST_comp]
  have hST_pos : 0 ≤ S ∘L T := by
    rw [nonneg_iff_isPositive, ← ContinuousLinearMap.isPositive_toLinearMap_iff,
      ContinuousLinearMap.toLinearMap_comp]
    exact hSpos.comp_of_commute hTpos hST_comm
  have hSsa : S† = S := (nonneg_iff_isPositive.mp hS).isSelfAdjoint.adjoint_eq
  have hTsa : T† = T := (nonneg_iff_isPositive.mp hT).isSelfAdjoint.adjoint_eq
  have hnorm_le : ∀ (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (x : H),
      ‖(S + (σ : ℂ) • Complex.I • T) x‖ ≤ 1 * ‖(S + T) x‖ := by
    intro σ hσ x
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> ring
    have hre1 : ‖(S + (σ : ℂ) • Complex.I • T) x‖ ^ 2 =
        (⟪x, (S ∘L S + T ∘L T) x⟫_ℂ).re := by
      have hgram : (S + (σ : ℂ) • Complex.I • T)† ∘L (S + (σ : ℂ) • Complex.I • T) =
          S ∘L S + T ∘L T := by
        ext y
        simp only [map_add, adjoint_smul_clm, hSsa, hTsa, Complex.star_def, comp_apply,
          add_apply, smul_apply, map_smul, smul_add, smul_smul]
        have hconj : starRingEnd ℂ ((σ : ℂ) * Complex.I) = -((σ : ℂ) * Complex.I) := by
          rw [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
        have hprod : (σ : ℂ) * Complex.I * starRingEnd ℂ ((σ : ℂ) * Complex.I) = 1 := by
          rw [hconj]
          calc (σ : ℂ) * Complex.I * -((σ : ℂ) * Complex.I)
              = -(((σ * σ : ℝ) : ℂ) * (Complex.I * Complex.I)) := by push_cast; ring
            _ = 1 := by rw [hσ2, Complex.I_mul_I]; norm_num
        rw [hTS y, hprod, hconj, neg_smul, one_smul]
        module
      rw [← RCLike.re_to_complex, ← inner_self_eq_norm_sq (𝕜 := ℂ),
        ← ContinuousLinearMap.adjoint_inner_right, ← comp_apply, hgram]
    have hre2 : ‖(S + T) x‖ ^ 2 =
        (⟪x, (S ∘L S + T ∘L T + (2 : ℂ) • (S ∘L T)) x⟫_ℂ).re := by
      have hgram : (S + T)† ∘L (S + T) = S ∘L S + T ∘L T + (2 : ℂ) • (S ∘L T) := by
        ext y
        simp only [map_add, hSsa, hTsa, comp_apply, add_apply, smul_apply]
        rw [hTS y]
        module
      rw [← RCLike.re_to_complex, ← inner_self_eq_norm_sq (𝕜 := ℂ),
        ← ContinuousLinearMap.adjoint_inner_right, ← comp_apply, hgram]
    have hpos : 0 ≤ (⟪x, ((2 : ℂ) • (S ∘L T)) x⟫_ℂ).re := by
      rw [smul_apply, inner_smul_right, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
        Complex.re_ofReal_mul]
      have hnn := (nonneg_iff_isPositive.mp hST_pos).re_inner_nonneg_right x
      rw [RCLike.re_to_complex] at hnn
      positivity
    rw [hre1, hre2]
    simp only [add_apply, inner_add_right, Complex.add_re] at hpos ⊢
    linarith
  have hadd : ((S + Complex.I • T : H →L[ℂ] H) : H →ₗ[ℂ] H).singularValues j ≤
      ((S + T : H →L[ℂ] H) : H →ₗ[ℂ] H).singularValues j := by
    have h1 := LinearMap.singularValues_le_mul_of_norm_apply_le
      (A := ((S + T : H →L[ℂ] H) : H →ₗ[ℂ] H))
      (B := ((S + Complex.I • T : H →L[ℂ] H) : H →ₗ[ℂ] H)) (c := 1) (fun x ↦ by
        simpa using hnorm_le 1 (Or.inl rfl) x) j
    simpa using h1
  have hsub : ((S - Complex.I • T : H →L[ℂ] H) : H →ₗ[ℂ] H).singularValues j ≤
      ((S + T : H →L[ℂ] H) : H →ₗ[ℂ] H).singularValues j := by
    have h1 := LinearMap.singularValues_le_mul_of_norm_apply_le
      (A := ((S + T : H →L[ℂ] H) : H →ₗ[ℂ] H))
      (B := ((S - Complex.I • T : H →L[ℂ] H) : H →ₗ[ℂ] H)) (c := 1) (fun x ↦ by
        simpa [sub_eq_add_neg, neg_smul] using hnorm_le (-1) (Or.inr rfl) x) j
    simpa using h1
  exact ⟨hadd, hsub⟩

end OperatorComplexSum

section MatrixComplexSum

/-- **Remark valid counterparts (matrix form)** from
`PaperLib/Analysis/Matrix/BlockSingularValue/ComplexSum.lean`. -/
theorem rem_posSemidef_matrix_complexSum_valid {n : Type*} [Fintype n] [DecidableEq n]
    {S T : Matrix n n ℂ} (hS : S.PosSemidef) (hT : T.PosSemidef) :
    (∀ k : ℕ, (Matrix.toEuclideanLin (S + Complex.I • T)).kyFanSum k ≤
        (Matrix.toEuclideanLin (S + T)).kyFanSum k ∧
      (Matrix.toEuclideanLin (S - Complex.I • T)).kyFanSum k ≤
        (Matrix.toEuclideanLin (S + T)).kyFanSum k) ∧
    (∀ N : TauCeti.UnitarilyInvariantSeminorm ℂ (EuclideanSpace ℂ n) (EuclideanSpace ℂ n),
      N (Matrix.toEuclideanLin (S + Complex.I • T)) ≤ N (Matrix.toEuclideanLin (S + T)) ∧
        N (Matrix.toEuclideanLin (S - Complex.I • T)) ≤ N (Matrix.toEuclideanLin (S + T))) ∧
    ((Matrix.toEuclideanLin (S + Complex.I • T)).singularValues 0 ≤
        (Matrix.toEuclideanLin (S + T)).singularValues 0 ∧
      (Matrix.toEuclideanLin (S - Complex.I • T)).singularValues 0 ≤
        (Matrix.toEuclideanLin (S + T)).singularValues 0) ∧
    (Commute S T → ∀ j : ℕ,
      (Matrix.toEuclideanLin (S + Complex.I • T)).singularValues j ≤
        (Matrix.toEuclideanLin (S + T)).singularValues j ∧
      (Matrix.toEuclideanLin (S - Complex.I • T)).singularValues j ≤
        (Matrix.toEuclideanLin (S + T)).singularValues j) :=
  ⟨fun k ↦ ⟨Matrix.kyFanSum_toEuclideanLin_add_I_smul_le_of_posSemidef hS hT k,
      Matrix.kyFanSum_toEuclideanLin_sub_I_smul_le_of_posSemidef hS hT k⟩,
    fun N ↦ ⟨N.map_toEuclideanLin_add_I_smul_le_of_posSemidef hS hT,
      N.map_toEuclideanLin_sub_I_smul_le_of_posSemidef hS hT⟩,
    ⟨Matrix.singularValues_zero_toEuclideanLin_add_I_smul_le_of_posSemidef hS hT,
      Matrix.singularValues_zero_toEuclideanLin_sub_I_smul_le_of_posSemidef hS hT⟩,
    fun hcomm j ↦ ⟨Matrix.singularValues_toEuclideanLin_add_I_smul_le_of_commute hS hT hcomm j,
      Matrix.singularValues_toEuclideanLin_sub_I_smul_le_of_commute hS hT hcomm j⟩⟩

end MatrixComplexSum

end Papers.arxiv_2212_06382

end

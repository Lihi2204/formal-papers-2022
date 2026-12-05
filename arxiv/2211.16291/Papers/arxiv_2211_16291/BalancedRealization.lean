module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaolin Ren, Yang Zheng, Maryam Fazel, Na
   Li, "On Controller Reduction in Linear Quadratic Gaussian Control with Performance Bounds",
   arXiv:2211.16291 (v1), https://arxiv.org/abs/2211.16291. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16291.SimilarityInvariance

import PaperLib.Optimization.Control.Controllability.Hautus
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Balanced Realizations and Pernebo–Silverman Subblock Stability

This module establishes:

1. **Appendix A Proposition 1** (`prop_balanced_realization`): every Hurwitz-stable minimal
   realization `(A, B, C, D)` admits an invertible coordinate transformation `T` yielding a
   balanced realization whose controllability and observability Gramians equal the same positive
   definite diagonal matrix `Λ`, with `Λ^2` sharing the characteristic polynomial of `W_c W_o`.
2. **Pernebo–Silverman Subblock Stability** (`isHurwitzStable_blocks_of_balanced`,
   `arxiv.tex` Lemma 4 part 1): partitioning a balanced Hurwitz realization with disjoint diagonal
   blocks `Σ₁` and `Σ₂` yields Hurwitz-stable subblocks `A₁₁` and `A₂₂`.
-/

@[expose] public section

noncomputable section

open Complex Matrix Polynomial
open scoped Matrix

namespace Papers.arxiv_2211_16291

/-! ### 1. Existence of Balanced Minimal Realizations (`arxiv.tex` Appendix A, Proposition 1) -/

section BalancedRealizationExistence

private lemma diagonal_sqrt_mul_inv_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {σ : n → ℝ} (hσ : ∀ i, 0 < σ i) :
    Matrix.diagonal (fun i ↦ Real.sqrt (σ i)) *
      Matrix.diagonal (fun i ↦ (Real.sqrt (σ i))⁻¹) = 1 := by
  ext i j
  rw [Matrix.diagonal_mul_diagonal, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp [(Real.sqrt_pos.mpr (hσ i)).ne']
  · simp [hij]

private lemma diagonal_inv_mul_sqrt_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {σ : n → ℝ} (hσ : ∀ i, 0 < σ i) :
    Matrix.diagonal (fun i ↦ (Real.sqrt (σ i))⁻¹) *
      Matrix.diagonal (fun i ↦ Real.sqrt (σ i)) = 1 := by
  ext i j
  rw [Matrix.diagonal_mul_diagonal, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp [(Real.sqrt_pos.mpr (hσ i)).ne']
  · simp [hij]

private lemma diagonal_sqrt_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    {σ : n → ℝ} (hσ : ∀ i, 0 ≤ σ i) :
    Matrix.diagonal (fun i ↦ Real.sqrt (σ i)) * Matrix.diagonal (fun i ↦ Real.sqrt (σ i)) =
      Matrix.diagonal σ := by
  ext i j
  rw [Matrix.diagonal_mul_diagonal]
  by_cases hij : i = j
  · subst hij; simp [Real.mul_self_sqrt (hσ i)]
  · simp [hij]

private lemma balanced_transform_core {n : Type*} [Fintype n] [DecidableEq n]
    {Q U Λ Λ_half Λ_invh W_c W_o : Matrix n n ℝ}
    (hQ_u : IsUnit Q) (hU_u : IsUnit U) (hΛ_half_u : IsUnit Λ_half)
    (hQQ : Q * Qᵀ = W_c) (hUtU : Uᵀ * U = 1) (hUUt : U * Uᵀ = 1)
    (hUtMU : Uᵀ * (Qᵀ * W_o * Q) * U = Λ * Λ)
    (hΛ_inv_l : Λ_invh * Λ_half = 1) (hΛ_inv_r : Λ_half * Λ_invh = 1)
    (hΛ_half_sq : Λ_half * Λ_half = Λ)
    (hΛ_half_t : Λ_halfᵀ = Λ_half) (hΛ_invh_t : Λ_invhᵀ = Λ_invh) :
    let T := Λ_half * Uᵀ * Q⁻¹
    IsUnit T ∧ T * W_c * Tᵀ = Λ ∧ (T⁻¹)ᵀ * W_o * T⁻¹ = Λ ∧
      (Λ * Λ).charpoly = (W_c * W_o).charpoly := by
  intro T
  have hQ_r : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q ((Matrix.isUnit_iff_isUnit_det Q).mp hQ_u)
  have hQ_l : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul Q ((Matrix.isUnit_iff_isUnit_det Q).mp hQ_u)
  have hQt_l : Qᵀ * (Q⁻¹)ᵀ = 1 := by rw [← Matrix.transpose_mul, hQ_l, Matrix.transpose_one]
  have hUt_u : IsUnit Uᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det U).mp hU_u
  have hT_u : IsUnit T :=
    (hΛ_half_u.mul hUt_u).mul (Matrix.isUnit_nonsing_inv_iff.mpr hQ_u)
  have hT_inv : T⁻¹ = Q * U * Λ_invh := by
    refine (Matrix.inv_eq_right_inv ?_).symm.symm
    calc T * (Q * U * Λ_invh)
        = Λ_half * Uᵀ * (Q⁻¹ * Q) * U * Λ_invh := by simp only [T, Matrix.mul_assoc]
      _ = Λ_half * (Uᵀ * U) * Λ_invh := by rw [hQ_l, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hUtU, Matrix.mul_one, hΛ_inv_r]
  have hTWcTt : T * W_c * Tᵀ = Λ := by
    calc T * W_c * Tᵀ
        = (Λ_half * Uᵀ * Q⁻¹) * (Q * Qᵀ) * ((Q⁻¹)ᵀ * U * Λ_halfᵀ) := by
          simp only [T, ← hQQ, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = Λ_half * Uᵀ * (Q⁻¹ * Q) * (Qᵀ * (Q⁻¹)ᵀ) * U * Λ_half := by
          rw [hΛ_half_t]; simp only [Matrix.mul_assoc]
      _ = Λ_half * (Uᵀ * U) * Λ_half := by
          rw [hQ_l, Matrix.mul_one, hQt_l, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Λ := by rw [hUtU, Matrix.mul_one, hΛ_half_sq]
  have hTinvWoTinv : (T⁻¹)ᵀ * W_o * T⁻¹ = Λ := by
    have h1 : (T⁻¹)ᵀ * W_o * T⁻¹ = Λ_invh * (Uᵀ * (Qᵀ * W_o * Q) * U) * Λ_invh := by
      rw [hT_inv, Matrix.transpose_mul, Matrix.transpose_mul, hΛ_invh_t]
      simp only [Matrix.mul_assoc]
    rw [h1, hUtMU]
    calc Λ_invh * (Λ * Λ) * Λ_invh
        = (Λ_invh * Λ_half) * (Λ_half * Λ_half) * (Λ_half * Λ_invh) := by
          rw [← hΛ_half_sq]; simp only [Matrix.mul_assoc]
      _ = Λ := by rw [hΛ_inv_l, Matrix.one_mul, hΛ_inv_r, Matrix.mul_one, hΛ_half_sq]
  have hchar : (Λ * Λ).charpoly = (W_c * W_o).charpoly := by
    have hQU_u : IsUnit (Q * U) := hQ_u.mul hU_u
    have hQU_inv : (Q * U)⁻¹ = Uᵀ * Q⁻¹ := by
      refine (Matrix.inv_eq_right_inv ?_).symm.symm
      calc (Q * U) * (Uᵀ * Q⁻¹)
          = Q * (U * Uᵀ) * Q⁻¹ := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hUUt, Matrix.mul_one, hQ_r]
    have hsim : (Q * U)⁻¹ * (W_c * W_o) * (Q * U) = Λ * Λ := by
      rw [hQU_inv, ← hQQ, ← hUtMU]
      calc Uᵀ * Q⁻¹ * (Q * Qᵀ * W_o) * (Q * U)
          = Uᵀ * (Q⁻¹ * Q) * (Qᵀ * W_o * Q) * U := by simp only [Matrix.mul_assoc]
        _ = Uᵀ * (Qᵀ * W_o * Q) * U := by rw [hQ_l, Matrix.mul_one]
    have hQU_inv_u : IsUnit (Q * U)⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hQU_u
    have hinv_eq : ((Q * U)⁻¹)⁻¹ = Q * U :=
      Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hQU_u)
    have hconj := charpoly_conj_eq (W_c * W_o) hQU_inv_u
    rw [hinv_eq] at hconj
    rw [← hsim, hconj]
  exact ⟨hT_u, hTWcTt, hTinvWoTinv, hchar⟩

/-- **`arxiv.tex` Appendix A, Proposition 1** (`prop:balanced_realization`):
any Hurwitz-stable, controllable, observable real state-space system `(A, B, C, D)` admits an
invertible state transformation `T` yielding a balanced minimal realization `(A_b, B_b, C_b, D)`
with identical transfer matrix whose controllability and observability Gramians both equal a
positive diagonal matrix `Λ = diagonal σ` (and `Λ^2` shares the characteristic polynomial of
`W_c * W_o`). -/
theorem prop_balanced_realization {n m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} (D : Matrix p m ℝ)
    (hA : A.IsHurwitzStable) (hctrl : A.IsControllable B) (hobs : A.IsObservable C) :
    let W_c := Matrix.infiniteControllabilityGramian A B
    let W_o := Matrix.infiniteControllabilityGramian Aᵀ Cᵀ
    W_c.PosDef ∧ W_o.PosDef ∧
      A * W_c + W_c * Aᵀ + B * Bᵀ = 0 ∧
      Aᵀ * W_o + W_o * A + Cᵀ * C = 0 ∧
      ∃ (T : Matrix n n ℝ) (σ : n → ℝ), IsUnit T ∧ (∀ i, 0 < σ i) ∧
        let Λ := Matrix.diagonal σ
        let A_b := T * A * T⁻¹
        let B_b := T * B
        let C_b := C * T⁻¹
        transferMatrixWithFeedthrough A_b B_b C_b D = transferMatrixWithFeedthrough A B C D ∧
        A_b.IsHurwitzStable ∧ A_b.IsControllable B_b ∧ A_b.IsObservable C_b ∧
        T * W_c * Tᵀ = Λ ∧ (T⁻¹)ᵀ * W_o * T⁻¹ = Λ ∧
        Matrix.infiniteControllabilityGramian A_b B_b = Λ ∧
        Matrix.infiniteControllabilityGramian A_bᵀ C_bᵀ = Λ ∧
        A_b * Λ + Λ * A_bᵀ = -(B_b * B_bᵀ) ∧
        Λ * A_b + A_bᵀ * Λ = -(C_bᵀ * C_b) ∧
        (Λ * Λ).charpoly = (W_c * W_o).charpoly := by
  classical
  intro W_c W_o
  have hWc_pd : W_c.PosDef := hA.posDef_infiniteControllabilityGramian hctrl
  have hWo_pd : W_o.PosDef :=
    hA.transpose.posDef_infiniteControllabilityGramian
      (Matrix.isObservable_iff_isControllable_transpose_field.mp hobs)
  have hWc_lyap : A * W_c + W_c * Aᵀ = -(B * Bᵀ) :=
    hA.mul_infiniteControllabilityGramian_add_mul_transpose B
  have hWo_lyap : Aᵀ * W_o + W_o * A = -(Cᵀ * C) := by
    simpa [Matrix.transpose_transpose] using
      hA.transpose.mul_infiniteControllabilityGramian_add_mul_transpose Cᵀ
  refine ⟨hWc_pd, hWo_pd, by rw [hWc_lyap, neg_add_cancel], by rw [hWo_lyap, neg_add_cancel], ?_⟩
  obtain ⟨Q_gl, hQQ⟩ := hWc_pd.exists_generalLinearGroup_mul_transpose_eq
  set Q : Matrix n n ℝ := (Q_gl : Matrix n n ℝ)
  have hQ_u : IsUnit Q := (Q_gl : Matrix.GeneralLinearGroup n ℝ).isUnit
  set M : Matrix n n ℝ := Qᵀ * W_o * Q
  have hM_pd : M.PosDef := by
    have hM_eq : M = Qᴴ * W_o * Q := by simp [M, Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [hM_eq]
    exact hWo_pd.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hQ_u)
  set hM : M.IsHermitian := hM_pd.isHermitian
  set lam : n → ℝ := hM.eigenvalues
  have hlam_pos : ∀ i, 0 < lam i := fun i ↦ hM_pd.eigenvalues_pos i
  set σ : n → ℝ := fun i ↦ Real.sqrt (lam i)
  have hσ_pos : ∀ i, 0 < σ i := fun i ↦ Real.sqrt_pos.mpr (hlam_pos i)
  set U_unit := hM.eigenvectorUnitary
  set U : Matrix n n ℝ := (U_unit : Matrix n n ℝ)
  have hUtU : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self U_unit
  have hUUt : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self U_unit
  have hUtMU_lam : Uᵀ * M * U = Matrix.diagonal lam := by
    have h := hM.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at h
    simpa [U, U_unit, lam, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using h
  set Λ : Matrix n n ℝ := Matrix.diagonal σ
  set Λ_half : Matrix n n ℝ := Matrix.diagonal fun i ↦ Real.sqrt (σ i)
  set Λ_invh : Matrix n n ℝ := Matrix.diagonal fun i ↦ (Real.sqrt (σ i))⁻¹
  have hΛ_half_u : IsUnit Λ_half := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero,
      Finset.prod_ne_zero_iff]
    intro i _; exact (Real.sqrt_pos.mpr (hσ_pos i)).ne'
  have hΛ_inv_l : Λ_invh * Λ_half = 1 := diagonal_inv_mul_sqrt_eq_one hσ_pos
  have hΛ_inv_r : Λ_half * Λ_invh = 1 := diagonal_sqrt_mul_inv_eq_one hσ_pos
  have hΛ_half_sq : Λ_half * Λ_half = Λ :=
    diagonal_sqrt_mul_self fun i ↦ (hσ_pos i).le
  have hΛ_sq : Λ * Λ = Matrix.diagonal lam :=
    diagonal_sqrt_mul_self fun i ↦ (hlam_pos i).le
  have hU_u : IsUnit U := by
    rw [Matrix.isUnit_iff_isUnit_det]; exact isUnit_det_of_right_inverse hUUt
  obtain ⟨hT_u, hTWcTt, hTinvWoTinv, hchar⟩ :=
    balanced_transform_core hQ_u hU_u hΛ_half_u hQQ hUtU hUUt
      (hUtMU_lam.trans hΛ_sq.symm) hΛ_inv_l hΛ_inv_r hΛ_half_sq
      (Matrix.diagonal_transpose _) (Matrix.diagonal_transpose _)
  set T : Matrix n n ℝ := Λ_half * Uᵀ * Q⁻¹
  refine ⟨T, σ, hT_u, hσ_pos, ?_⟩
  intro Λ' A_b B_b C_b
  have hAb_hurw : A_b.IsHurwitzStable := (isHurwitzStable_conj_iff A hT_u).mpr hA
  have hWc_bal : Matrix.infiniteControllabilityGramian A_b B_b = Λ := by
    rw [infiniteControllabilityGramian_conj hA B hT_u, hTWcTt]
  have hT_inv_u := isUnit_transpose_inv_of_isUnit hT_u
  have hTT_inv := transpose_inv_inv_eq_transpose hT_u
  have hAb_t : A_bᵀ = (T⁻¹)ᵀ * Aᵀ * ((T⁻¹)ᵀ)⁻¹ := by
    simp only [A_b, Matrix.transpose_mul, hTT_inv, Matrix.mul_assoc]
  have hCb_t : C_bᵀ = (T⁻¹)ᵀ * Cᵀ := by simp only [C_b, Matrix.transpose_mul]
  have hWo_bal : Matrix.infiniteControllabilityGramian A_bᵀ C_bᵀ = Λ := by
    rw [hAb_t, hCb_t, infiniteControllabilityGramian_conj hA.transpose Cᵀ hT_inv_u,
      Matrix.transpose_transpose]
    exact hTinvWoTinv
  have hLyap_c : A_b * Λ + Λ * A_bᵀ = -(B_b * B_bᵀ) := by
    rw [← hWc_bal]; exact hAb_hurw.mul_infiniteControllabilityGramian_add_mul_transpose B_b
  have hLyap_o : Λ * A_b + A_bᵀ * Λ = -(C_bᵀ * C_b) := by
    have ho := hAb_hurw.transpose.mul_infiniteControllabilityGramian_add_mul_transpose C_bᵀ
    rw [hWo_bal, Matrix.transpose_transpose] at ho
    rwa [add_comm]
  refine ⟨transferMatrixWithFeedthrough_conj_eq A B C D hT_u, hAb_hurw,
    (isControllable_conj_iff A B hT_u).mpr hctrl, (isObservable_conj_iff A C hT_u).mpr hobs,
    hTWcTt, hTinvWoTinv, hWc_bal, hWo_bal, hLyap_c, hLyap_o, hchar⟩

end BalancedRealizationExistence

/-! ### 2. Pernebo–Silverman Subblock Hurwitz Stability (`arxiv.tex` Lemma 4 Part 1) -/

section PerneboSilverman

private lemma fromBlocks_transpose_add {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (A₁₁ : Matrix n₁ n₁ ℝ) (A₁₂ : Matrix n₁ n₂ ℝ)
    (A₂₁ : Matrix n₂ n₁ ℝ) (A₂₂ : Matrix n₂ n₂ ℝ)
    (σ₁ : n₁ → ℝ) (σ₂ : n₂ → ℝ) :
    let A := Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂
    let S := Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0 (Matrix.diagonal σ₂)
    A * S + S * Aᵀ = Matrix.fromBlocks
      (A₁₁ * Matrix.diagonal σ₁ + Matrix.diagonal σ₁ * A₁₁ᵀ)
      (A₁₂ * Matrix.diagonal σ₂ + Matrix.diagonal σ₁ * A₂₁ᵀ)
      (A₂₁ * Matrix.diagonal σ₁ + Matrix.diagonal σ₂ * A₁₂ᵀ)
      (A₂₂ * Matrix.diagonal σ₂ + Matrix.diagonal σ₂ * A₂₂ᵀ) := by
  intro A S
  dsimp only [A, S]
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_add]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

private lemma fromBlocks_left_lyap {n₁ n₂ : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    (A₁₁ : Matrix n₁ n₁ ℝ) (A₁₂ : Matrix n₁ n₂ ℝ)
    (A₂₁ : Matrix n₂ n₁ ℝ) (A₂₂ : Matrix n₂ n₂ ℝ)
    (σ₁ : n₁ → ℝ) (σ₂ : n₂ → ℝ) :
    let A := Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂
    let S := Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0 (Matrix.diagonal σ₂)
    S * A + Aᵀ * S = Matrix.fromBlocks
      (Matrix.diagonal σ₁ * A₁₁ + A₁₁ᵀ * Matrix.diagonal σ₁)
      (Matrix.diagonal σ₁ * A₁₂ + A₂₁ᵀ * Matrix.diagonal σ₂)
      (Matrix.diagonal σ₂ * A₂₁ + A₁₂ᵀ * Matrix.diagonal σ₁)
      (Matrix.diagonal σ₂ * A₂₂ + A₂₂ᵀ * Matrix.diagonal σ₂) := by
  intro A S
  dsimp only [A, S]
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_add]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

private lemma star_dotProduct_diag_pos {n : Type*} [Fintype n] [DecidableEq n]
    {σ : n → ℝ} (hσ : ∀ i, 0 < σ i) {u : n → ℂ} (hu : u ≠ 0) :
    0 < (star u ⬝ᵥ ((Matrix.diagonal (fun i ↦ (σ i : ℂ))) *ᵥ u)).re ∧
      (star u ⬝ᵥ ((Matrix.diagonal (fun i ↦ (σ i : ℂ))) *ᵥ u)).im = 0 := by
  have heq : star u ⬝ᵥ ((Matrix.diagonal (fun i ↦ (σ i : ℂ))) *ᵥ u) =
      ((∑ i : n, σ i * Complex.normSq (u i) : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, RCLike.star_def,
      Complex.ofReal_sum, Complex.ofReal_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_left_comm, mul_comm (starRingEnd ℂ (u i)) (u i), Complex.mul_conj]
  rw [heq, Complex.ofReal_re, Complex.ofReal_im]
  refine ⟨?_, rfl⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : n, u i₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hu (funext hall)
  refine Finset.sum_pos' (fun i _ ↦ mul_nonneg (hσ i).le (Complex.normSq_nonneg _))
    ⟨i₀, Finset.mem_univ i₀, mul_pos (hσ i₀) (Complex.normSq_pos.mpr hi₀)⟩

private lemma star_dotProduct_conjTranspose_mul_self_normSq {p n : Type*} [Fintype p] [Fintype n]
    (M : Matrix p n ℂ) (x : n → ℂ) :
    star x ⬝ᵥ ((Mᴴ * M) *ᵥ x) = ((∑ a : p, Complex.normSq ((M *ᵥ x) a) : ℝ) : ℂ) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [mul_comm, Complex.mul_conj]

private lemma balanced_eigenvector_adjoint_annihilators {n₁ m : Type*}
    [Fintype n₁] [Fintype m]
    {A₁₁ℂ : Matrix n₁ n₁ ℂ} {B₁ℂ : Matrix n₁ m ℂ} {S₁ℂ : Matrix n₁ n₁ ℂ}
    {μ : ℂ} (hμ0 : μ.re = 0)
    (hc₁₁ℂ : A₁₁ℂ * S₁ℂ + S₁ℂ * A₁₁ℂᴴ = -(B₁ℂ * B₁ℂᴴ))
    {w : n₁ → ℂ} (hAw : A₁₁ℂᴴ *ᵥ w = (-μ) • w) :
    B₁ℂᴴ *ᵥ w = 0 ∧ A₁₁ℂ *ᵥ (S₁ℂ *ᵥ w) = μ • (S₁ℂ *ᵥ w) := by
  have hstarμ : starRingEnd ℂ μ = -μ := by apply Complex.ext <;> simp [hμ0]
  have hBw : B₁ℂᴴ *ᵥ w = 0 := by
    have hlhs : star w ⬝ᵥ ((A₁₁ℂ * S₁ℂ + S₁ℂ * A₁₁ℂᴴ) *ᵥ w) = (0 : ℂ) := by
      rw [Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hAw,
        Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
      have h1 : star w ⬝ᵥ (A₁₁ℂ *ᵥ (S₁ℂ *ᵥ w)) =
          starRingEnd ℂ (-μ) * (star w ⬝ᵥ (S₁ℂ *ᵥ w)) := by
        have hadj : star w ⬝ᵥ (A₁₁ℂ *ᵥ (S₁ℂ *ᵥ w)) = star (A₁₁ℂᴴ *ᵥ w) ⬝ᵥ (S₁ℂ *ᵥ w) := by
          rw [Matrix.dotProduct_mulVec]
          congr 1
          simpa [Matrix.conjTranspose_conjTranspose] using
            Matrix.vecMul_conjTranspose A₁₁ℂᴴ (star w)
        rw [hadj, hAw, star_smul, smul_dotProduct, smul_eq_mul, RCLike.star_def]
      rw [h1, ← add_mul, map_neg, hstarμ, neg_neg, add_neg_cancel, zero_mul]
    have hrhs : star w ⬝ᵥ ((-(B₁ℂ * B₁ℂᴴ)) *ᵥ w) =
        -((∑ b : m, Complex.normSq ((B₁ℂᴴ *ᵥ w) b) : ℝ) : ℂ) := by
      rw [Matrix.neg_mulVec, dotProduct_neg]
      have heq := star_dotProduct_conjTranspose_mul_self_normSq B₁ℂᴴ w
      simpa [Matrix.conjTranspose_conjTranspose] using congrArg Neg.neg heq
    have heq : (0 : ℂ) = -((∑ b : m, Complex.normSq ((B₁ℂᴴ *ᵥ w) b) : ℝ) : ℂ) := by
      rw [← hlhs, ← hrhs, hc₁₁ℂ]
    have hsum0 : ∑ b : m, Complex.normSq ((B₁ℂᴴ *ᵥ w) b) = 0 := by
      have hre := congrArg Complex.re heq
      simp only [Complex.zero_re, Complex.neg_re, Complex.ofReal_re] at hre
      linarith
    ext b
    exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun c _ ↦
      Complex.normSq_nonneg _).mp hsum0 b (Finset.mem_univ b))
  have hASw : A₁₁ℂ *ᵥ (S₁ℂ *ᵥ w) = μ • (S₁ℂ *ᵥ w) := by
    have h1 := congrArg (· *ᵥ w) hc₁₁ℂ
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hAw,
      Matrix.mulVec_smul, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hBw,
      Matrix.mulVec_zero, neg_zero] at h1
    simpa [neg_smul] using eq_neg_of_add_eq_zero_left h1
  exact ⟨hBw, hASw⟩

private lemma map_real_complex_conjTranspose {α β : Type*} (M : Matrix α β ℝ) :
    Mᵀ.map (algebraMap ℝ ℂ) = (M.map (algebraMap ℝ ℂ))ᴴ := by
  ext i j; simp

private lemma neg_fromRows_mul_transpose {n₁ n₂ m : Type*} [Fintype m]
    (B₁ : Matrix n₁ m ℝ) (B₂ : Matrix n₂ m ℝ) :
    -(Matrix.fromRows B₁ B₂ * (Matrix.fromRows B₁ B₂)ᵀ) =
      Matrix.fromBlocks (-(B₁ * B₁ᵀ)) (-(B₁ * B₂ᵀ)) (-(B₂ * B₁ᵀ)) (-(B₂ * B₂ᵀ)) := by
  ext (i | i) (j | j) <;> simp [Matrix.mul_apply]

private lemma neg_transpose_fromCols_mul {n₁ n₂ p : Type*} [Fintype p]
    (C₁ : Matrix p n₁ ℝ) (C₂ : Matrix p n₂ ℝ) :
    -((Matrix.fromCols C₁ C₂)ᵀ * Matrix.fromCols C₁ C₂) =
      Matrix.fromBlocks (-(C₁ᵀ * C₁)) (-(C₁ᵀ * C₂)) (-(C₂ᵀ * C₁)) (-(C₂ᵀ * C₂)) := by
  ext (i | i) (j | j) <;> simp [Matrix.mul_apply]

private lemma balanced_eigenvector_re_and_C_zero {n₁ p : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype p] {A₁₁ℂ : Matrix n₁ n₁ ℂ} {C₁ℂ : Matrix p n₁ ℂ}
    {σ₁ : n₁ → ℝ} (hσ₁ : ∀ i, 0 < σ₁ i) {μ : ℂ} (hμ : 0 ≤ μ.re)
    (ho₁₁ℂ : Matrix.diagonal (fun i ↦ (σ₁ i : ℂ)) * A₁₁ℂ +
        A₁₁ℂᴴ * Matrix.diagonal (fun i ↦ (σ₁ i : ℂ)) = -(C₁ℂᴴ * C₁ℂ))
    {u : n₁ → ℂ} (hu : u ≠ 0) (hAu : A₁₁ℂ *ᵥ u = μ • u) :
    μ.re = 0 ∧ C₁ℂ *ᵥ u = 0 := by
  set S₁ℂ : Matrix n₁ n₁ ℂ := Matrix.diagonal fun i ↦ (σ₁ i : ℂ)
  have hlhs : star u ⬝ᵥ ((S₁ℂ * A₁₁ℂ + A₁₁ℂᴴ * S₁ℂ) *ᵥ u) =
      ((2 * μ.re : ℝ) : ℂ) * (star u ⬝ᵥ (S₁ℂ *ᵥ u)) := by
    rw [Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hAu,
      Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    have h2 : star u ⬝ᵥ (A₁₁ℂᴴ *ᵥ (S₁ℂ *ᵥ u)) =
        starRingEnd ℂ μ * (star u ⬝ᵥ (S₁ℂ *ᵥ u)) := by
      rw [dotProduct_mulVec, vecMul_conjTranspose, star_star, hAu, star_smul, smul_dotProduct,
        smul_eq_mul, RCLike.star_def]
    rw [h2, ← add_mul, Complex.add_conj]
  have hrhs : star u ⬝ᵥ ((-(C₁ℂᴴ * C₁ℂ)) *ᵥ u) =
      -((∑ a : p, Complex.normSq ((C₁ℂ *ᵥ u) a) : ℝ) : ℂ) := by
    rw [Matrix.neg_mulVec, dotProduct_neg, star_dotProduct_conjTranspose_mul_self_normSq]
  have heq : ((2 * μ.re : ℝ) : ℂ) * (star u ⬝ᵥ (S₁ℂ *ᵥ u)) =
      -((∑ a : p, Complex.normSq ((C₁ℂ *ᵥ u) a) : ℝ) : ℂ) := by
    rw [← hlhs, ← hrhs, ho₁₁ℂ]
  have hre := congrArg Complex.re heq
  have hsum_nn : 0 ≤ ∑ a : p, Complex.normSq ((C₁ℂ *ᵥ u) a) :=
    Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  obtain ⟨hpos, him0⟩ := star_dotProduct_diag_pos hσ₁ hu
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, him0, mul_zero, sub_zero,
    Complex.neg_re, Complex.ofReal_re] at hre
  have hμ0 : μ.re = 0 := by nlinarith
  have hsum0 : ∑ a : p, Complex.normSq ((C₁ℂ *ᵥ u) a) = 0 := by nlinarith
  refine ⟨hμ0, ?_⟩
  ext a
  exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
    Complex.normSq_nonneg _).mp hsum0 a (Finset.mem_univ a))

/-- **Pernebo–Silverman left-subblock Hurwitz stability**: in a Hurwitz-stable partitioned
system `fromBlocks A₁₁ A₁₂ A₂₁ A₂₂` solving both balanced Lyapunov equations with positive
diagonal blocks `Σ₁ = diagonal σ₁`, `Σ₂ = diagonal σ₂` having disjoint diagonals `σ₁ i ≠ σ₂ j`,
the upper-left block `A₁₁` is Hurwitz stable. -/
theorem isHurwitzStable_left_of_balanced {n₁ n₂ m p : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] [Fintype m] [Fintype p]
    {A₁₁ : Matrix n₁ n₁ ℝ} {A₁₂ : Matrix n₁ n₂ ℝ}
    {A₂₁ : Matrix n₂ n₁ ℝ} {A₂₂ : Matrix n₂ n₂ ℝ}
    {B₁ : Matrix n₁ m ℝ} {B₂ : Matrix n₂ m ℝ}
    {C₁ : Matrix p n₁ ℝ} {C₂ : Matrix p n₂ ℝ}
    {σ₁ : n₁ → ℝ} {σ₂ : n₂ → ℝ}
    (hA : (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂).IsHurwitzStable)
    (hσ₁ : ∀ i, 0 < σ₁ i) (hσ₂ : ∀ j, 0 < σ₂ j) (hdisj : ∀ i j, σ₁ i ≠ σ₂ j)
    (hLyapC : Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ *
        Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0 (Matrix.diagonal σ₂) +
        Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0 (Matrix.diagonal σ₂) *
          (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)ᵀ =
      -(Matrix.fromRows B₁ B₂ * (Matrix.fromRows B₁ B₂)ᵀ))
    (hLyapO : Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0 (Matrix.diagonal σ₂) *
        Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ +
        (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)ᵀ *
          Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0 (Matrix.diagonal σ₂) =
      -((Matrix.fromCols C₁ C₂)ᵀ * Matrix.fromCols C₁ C₂)) :
    A₁₁.IsHurwitzStable := by
  classical
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro μ v hv hAv
  by_contra! hμ
  set φ : ℝ →+* ℂ := algebraMap ℝ ℂ
  set A₁₁ℂ : Matrix n₁ n₁ ℂ := A₁₁.map φ
  set A₂₁ℂ : Matrix n₂ n₁ ℂ := A₂₁.map φ
  set A₁₂ℂ : Matrix n₁ n₂ ℂ := A₁₂.map φ
  set B₁ℂ : Matrix n₁ m ℂ := B₁.map φ
  set B₂ℂ : Matrix n₂ m ℂ := B₂.map φ
  set C₁ℂ : Matrix p n₁ ℂ := C₁.map φ
  set C₂ℂ : Matrix p n₂ ℂ := C₂.map φ
  set S₁ℂ : Matrix n₁ n₁ ℂ := Matrix.diagonal fun i ↦ (σ₁ i : ℂ)
  set S₂ℂ : Matrix n₂ n₂ ℂ := Matrix.diagonal fun j ↦ (σ₂ j : ℂ)
  have hS₁_map : (Matrix.diagonal σ₁).map φ = S₁ℂ := by
    ext i j; by_cases hij : i = j <;> simp [S₁ℂ, hij, φ]
  have hS₂_map : (Matrix.diagonal σ₂).map φ = S₂ℂ := by
    ext i j; by_cases hij : i = j <;> simp [S₂ℂ, hij, φ]
  rw [fromBlocks_transpose_add, neg_fromRows_mul_transpose, Matrix.fromBlocks_inj] at hLyapC
  rw [fromBlocks_left_lyap, neg_transpose_fromCols_mul, Matrix.fromBlocks_inj] at hLyapO
  have hc₁₁ℂ : A₁₁ℂ * S₁ℂ + S₁ℂ * A₁₁ℂᴴ = -(B₁ℂ * B₁ℂᴴ) := by
    have h := congrArg (Matrix.map · (algebraMap ℝ ℂ)) hLyapC.1
    rwa [Matrix.map_add _ (map_add _), Matrix.map_neg _ (map_neg _), map_mul_real_complex,
      map_mul_real_complex, map_mul_real_complex, hS₁_map, map_real_complex_conjTranspose,
      map_real_complex_conjTranspose] at h
  have hc₂₁ℂ : A₂₁ℂ * S₁ℂ + S₂ℂ * A₁₂ℂᴴ = -(B₂ℂ * B₁ℂᴴ) := by
    have h := congrArg (Matrix.map · (algebraMap ℝ ℂ)) hLyapC.2.2.1
    rwa [Matrix.map_add _ (map_add _), Matrix.map_neg _ (map_neg _), map_mul_real_complex,
      map_mul_real_complex, map_mul_real_complex, hS₁_map, hS₂_map, map_real_complex_conjTranspose,
      map_real_complex_conjTranspose] at h
  have ho₁₁ℂ : S₁ℂ * A₁₁ℂ + A₁₁ℂᴴ * S₁ℂ = -(C₁ℂᴴ * C₁ℂ) := by
    have h := congrArg (Matrix.map · (algebraMap ℝ ℂ)) hLyapO.1
    rwa [Matrix.map_add _ (map_add _), Matrix.map_neg _ (map_neg _), map_mul_real_complex,
      map_mul_real_complex, map_mul_real_complex, hS₁_map, map_real_complex_conjTranspose,
      map_real_complex_conjTranspose] at h
  have ho₂₁ℂ : S₂ℂ * A₂₁ℂ + A₁₂ℂᴴ * S₁ℂ = -(C₂ℂᴴ * C₁ℂ) := by
    have h := congrArg (Matrix.map · (algebraMap ℝ ℂ)) hLyapO.2.2.1
    rwa [Matrix.map_add _ (map_add _), Matrix.map_neg _ (map_neg _), map_mul_real_complex,
      map_mul_real_complex, map_mul_real_complex, hS₁_map, hS₂_map, map_real_complex_conjTranspose,
      map_real_complex_conjTranspose] at h
  have hμ0 : μ.re = 0 := (balanced_eigenvector_re_and_C_zero hσ₁ hμ ho₁₁ℂ hv hAv).1
  have hC₁_zero_of : ∀ u : n₁ → ℂ, A₁₁ℂ *ᵥ u = μ • u → C₁ℂ *ᵥ u = 0 := fun u hu ↦ by
    by_cases hu0 : u = 0
    · subst hu0; exact Matrix.mulVec_zero C₁ℂ
    · exact (balanced_eigenvector_re_and_C_zero hσ₁ hμ ho₁₁ℂ hu0 hu).2
  have hAw_of : ∀ u : n₁ → ℂ, A₁₁ℂ *ᵥ u = μ • u → A₁₁ℂᴴ *ᵥ (S₁ℂ *ᵥ u) = (-μ) • (S₁ℂ *ᵥ u) := by
    intro u hu
    have h1 := congrArg (· *ᵥ u) ho₁₁ℂ
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hu, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec,
      Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hC₁_zero_of u hu, Matrix.mulVec_zero,
      neg_zero] at h1
    simpa [neg_smul] using eq_neg_of_add_eq_zero_right h1
  let E : Submodule ℂ (n₁ → ℂ) := LinearMap.ker (A₁₁ℂ.mulVecLin - μ • LinearMap.id)
  have hmem_E_iff : ∀ u : n₁ → ℂ, u ∈ E ↔ A₁₁ℂ *ᵥ u = μ • u := fun u ↦ by
    simp [E, LinearMap.mem_ker, sub_eq_zero]
  have hE_mapsTo : Set.MapsTo (S₁ℂ * S₁ℂ).mulVecLin (E : Set (n₁ → ℂ)) (E : Set (n₁ → ℂ)) := by
    intro u hu
    rw [SetLike.mem_coe, hmem_E_iff] at hu ⊢
    simpa [Matrix.mulVec_mulVec] using
      (balanced_eigenvector_adjoint_annihilators hμ0 hc₁₁ℂ (hAw_of u hu)).2
  have _ : Nontrivial E := (Submodule.nontrivial_iff_ne_bot).mpr fun hbot ↦ by
    have hvE : v ∈ E := (hmem_E_iff v).mpr hAv
    rw [hbot, Submodule.mem_bot] at hvE; exact hv hvE
  let fE : Module.End ℂ E := (S₁ℂ * S₁ℂ).mulVecLin.restrict hE_mapsTo
  obtain ⟨r, hr⟩ := Module.End.exists_eigenvalue fE
  obtain ⟨⟨u, huE⟩, hu_eig⟩ := hr.exists_hasEigenvector
  have hu_ne : u ≠ 0 := fun h0 ↦ hu_eig.2 (Subtype.ext h0)
  have hu_eigE : A₁₁ℂ *ᵥ u = μ • u := (hmem_E_iff u).mp huE
  have hu_diag : (S₁ℂ * S₁ℂ) *ᵥ u = r • u := congrArg Subtype.val hu_eig.apply_eq_smul
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : n₁, u i₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hu_ne (funext hall)
  have hr_eq : r = ((σ₁ i₀ ^ 2 : ℝ) : ℂ) := by
    have hrow := congrFun hu_diag i₀
    rw [Matrix.diagonal_mul_diagonal, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hrow
    rw [← mul_right_cancel₀ hi₀ hrow]; push_cast; ring
  set w : n₁ → ℂ := S₁ℂ *ᵥ u
  have hBw : B₁ℂᴴ *ᵥ w = 0 :=
    (balanced_eigenvector_adjoint_annihilators hμ0 hc₁₁ℂ (hAw_of u hu_eigE)).1
  have hS₂_A₂₁ : (S₂ℂ * S₂ℂ) *ᵥ (A₂₁ℂ *ᵥ u) = r • (A₂₁ℂ *ᵥ u) := by
    have hstep1 : S₂ℂ *ᵥ (A₂₁ℂ *ᵥ u) = -(A₁₂ℂᴴ *ᵥ w) := by
      have h1 := congrArg (· *ᵥ u) ho₂₁ℂ
      rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hC₁_zero_of u hu_eigE, Matrix.mulVec_zero,
        neg_zero] at h1
      exact eq_neg_of_add_eq_zero_left h1
    have hstep2 : S₂ℂ *ᵥ (A₁₂ℂᴴ *ᵥ w) = -(A₂₁ℂ *ᵥ (r • u)) := by
      have h1 := congrArg (· *ᵥ w) hc₂₁ℂ
      rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hBw, Matrix.mulVec_zero, neg_zero] at h1
      have hSw : S₁ℂ *ᵥ w = r • u := by simpa [w, Matrix.mulVec_mulVec] using hu_diag
      rw [hSw] at h1; exact eq_neg_of_add_eq_zero_right h1
    rw [← Matrix.mulVec_mulVec, hstep1, Matrix.mulVec_neg, hstep2, neg_neg, Matrix.mulVec_smul]
  have hA₂₁u : A₂₁ℂ *ᵥ u = 0 := by
    ext j
    have hrow := congrFun hS₂_A₂₁ j
    rw [Matrix.diagonal_mul_diagonal, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul,
      hr_eq] at hrow
    have hdiff : (((σ₂ j ^ 2 - σ₁ i₀ ^ 2 : ℝ) : ℂ)) * (A₂₁ℂ *ᵥ u) j = 0 := by
      simp only [sq] at *; push_cast at *; linear_combination hrow
    have hne : σ₂ j ^ 2 - σ₁ i₀ ^ 2 ≠ 0 := fun h0 ↦
      hdisj i₀ j (by nlinarith [sub_eq_zero.mp h0, hσ₂ j, hσ₁ i₀])
    exact (mul_eq_zero.mp hdiff).resolve_left (Complex.ofReal_ne_zero.mpr hne)
  have hfull_eig : ((Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂).map φ) *ᵥ (Sum.elim u 0) =
      μ • (Sum.elim u 0) := by
    have hmap_blk : (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂).map φ =
        Matrix.fromBlocks A₁₁ℂ A₁₂ℂ A₂₁ℂ (A₂₂.map φ) := by
      ext (i | i) (j | j) <;> simp [A₁₁ℂ, A₁₂ℂ, A₂₁ℂ, φ]
    rw [hmap_blk, Matrix.fromBlocks_mulVec]
    ext (i | i) <;> simp [hu_eigE, hA₂₁u]
  have hne_full : (Sum.elim u (0 : n₂ → ℂ) : n₁ ⊕ n₂ → ℂ) ≠ 0 := fun h0 ↦
    hu_ne (funext fun i ↦ congrFun h0 (Sum.inl i))
  have hlt := (Matrix.isHurwitzStable_iff_forall_eigenvector _).mp hA μ _ hne_full hfull_eig
  linarith

/-- **Pernebo–Silverman subblock Hurwitz stability** (`arxiv.tex` Lemma 4 part 1):
in a Hurwitz-stable partitioned balanced realization with positive diagonal blocks `Σ₁`, `Σ₂`
sharing no eigenvalues, both sub-blocks `A₁₁` and `A₂₂` are Hurwitz stable. -/
theorem isHurwitzStable_blocks_of_balanced {n₁ n₂ m p : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] [Fintype m] [Fintype p]
    {A₁₁ : Matrix n₁ n₁ ℝ} {A₁₂ : Matrix n₁ n₂ ℝ}
    {A₂₁ : Matrix n₂ n₁ ℝ} {A₂₂ : Matrix n₂ n₂ ℝ}
    {B₁ : Matrix n₁ m ℝ} {B₂ : Matrix n₂ m ℝ}
    {C₁ : Matrix p n₁ ℝ} {C₂ : Matrix p n₂ ℝ}
    {σ₁ : n₁ → ℝ} {σ₂ : n₂ → ℝ}
    (hA : (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂).IsHurwitzStable)
    (hσ₁ : ∀ i, 0 < σ₁ i) (hσ₂ : ∀ j, 0 < σ₂ j) (hdisj : ∀ i j, σ₁ i ≠ σ₂ j)
    (hLyapC : Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ *
        Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0 (Matrix.diagonal σ₂) +
        Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0 (Matrix.diagonal σ₂) *
          (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)ᵀ =
      -(Matrix.fromRows B₁ B₂ * (Matrix.fromRows B₁ B₂)ᵀ))
    (hLyapO : Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0 (Matrix.diagonal σ₂) *
        Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ +
        (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)ᵀ *
          Matrix.fromBlocks (Matrix.diagonal σ₁) 0 0 (Matrix.diagonal σ₂) =
      -((Matrix.fromCols C₁ C₂)ᵀ * Matrix.fromCols C₁ C₂)) :
    A₁₁.IsHurwitzStable ∧ A₂₂.IsHurwitzStable := by
  refine ⟨isHurwitzStable_left_of_balanced hA hσ₁ hσ₂ hdisj hLyapC hLyapO, ?_⟩
  let e : n₁ ⊕ n₂ ≃ n₂ ⊕ n₁ := Equiv.sumComm n₁ n₂
  have hA_swap : (Matrix.fromBlocks A₂₂ A₂₁ A₁₂ A₁₁).IsHurwitzStable := by
    have heq : Matrix.fromBlocks A₂₂ A₂₁ A₁₂ A₁₁ =
        (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂).reindex e e := by
      ext (i | i) (j | j) <;> simp [e]
    rw [heq, Matrix.isHurwitzStable_iff, Matrix.charpoly_reindex]
    exact Matrix.isHurwitzStable_iff.mp hA
  rw [fromBlocks_transpose_add, neg_fromRows_mul_transpose, Matrix.fromBlocks_inj] at hLyapC
  rw [fromBlocks_left_lyap, neg_transpose_fromCols_mul, Matrix.fromBlocks_inj] at hLyapO
  have hC_swap : Matrix.fromBlocks A₂₂ A₂₁ A₁₂ A₁₁ *
      Matrix.fromBlocks (Matrix.diagonal σ₂) 0 0 (Matrix.diagonal σ₁) +
      Matrix.fromBlocks (Matrix.diagonal σ₂) 0 0 (Matrix.diagonal σ₁) *
        (Matrix.fromBlocks A₂₂ A₂₁ A₁₂ A₁₁)ᵀ =
      -(Matrix.fromRows B₂ B₁ * (Matrix.fromRows B₂ B₁)ᵀ) := by
    rw [fromBlocks_transpose_add, neg_fromRows_mul_transpose, Matrix.fromBlocks_inj]
    exact ⟨hLyapC.2.2.2, hLyapC.2.2.1, hLyapC.2.1, hLyapC.1⟩
  have hO_swap : Matrix.fromBlocks (Matrix.diagonal σ₂) 0 0 (Matrix.diagonal σ₁) *
      Matrix.fromBlocks A₂₂ A₂₁ A₁₂ A₁₁ +
      (Matrix.fromBlocks A₂₂ A₂₁ A₁₂ A₁₁)ᵀ *
        Matrix.fromBlocks (Matrix.diagonal σ₂) 0 0 (Matrix.diagonal σ₁) =
      -((Matrix.fromCols C₂ C₁)ᵀ * Matrix.fromCols C₂ C₁) := by
    rw [fromBlocks_left_lyap, neg_transpose_fromCols_mul, Matrix.fromBlocks_inj]
    exact ⟨hLyapO.2.2.2, hLyapO.2.2.1, hLyapO.2.1, hLyapO.1⟩
  exact isHurwitzStable_left_of_balanced hA_swap hσ₂ hσ₁ (fun j i ↦ (hdisj i j).symm)
    hC_swap hO_swap

end PerneboSilverman

end Papers.arxiv_2211_16291

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Hart, Bart van Bloemen Waanders,
   "Hyper-differential sensitivity analysis with respect to model discrepancy: Optimal solution
   updating", arXiv:2210.09044 (v1), https://arxiv.org/abs/2210.09044v1, DOI:
   https://doi.org/10.1016/j.cma.2023.116082. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.Matrix.PosDef

/-!
# Bi-Elliptic State Prior Precision, Weighted GSVD, and Truncated Spectral Solves

This module formalizes the elliptic state-space prior precision and covariance operators from
Section 4.3 (Footnote 2) and Section 6 (`Numerical results`) of `arXiv:2210.09044v1` under standard
Lean axioms: unrescaled precision `ellipticPrecision D M := D * M⁻¹ * D`, boundary-rescaled
precision `rescaledEllipticPrecision`, whitened covariance `whitenedEllipticCov`, the canonical
`(M, E⁻¹)`-weighted GSVD of `D⁻¹` constructed from `Matrix.IsHermitian.eigenvectorUnitary` and
`eigenvalues`, spectral formulas for `L⁻¹`, `L`, `(α • L + lam • 1)⁻¹`, and
`(α • L + lam • 1)⁻¹ * L⁻¹`, and rank-`S` truncated spectral solves with Euclidean `L²` bounds.

## Main declarations

* `Papers.arxiv_2210_09044.ellipticPrecision`,
  `Papers.arxiv_2210_09044.ellipticPrecision_posDef`,
  `Papers.arxiv_2210_09044.ellipticPrecision_inv`.
* `Papers.arxiv_2210_09044.rescaledEllipticPrecision`,
  `Papers.arxiv_2210_09044.whitenedEllipticCov`,
  `Papers.arxiv_2210_09044.rescaledEllipticPrecision_posDef`,
  `Papers.arxiv_2210_09044.rescaledEllipticPrecision_inv`.
* `Papers.arxiv_2210_09044.ellipticGSVDLeft`, `Papers.arxiv_2210_09044.ellipticGSVDRight`,
  `Papers.arxiv_2210_09044.ellipticGSVDSingularValues`,
  `Papers.arxiv_2210_09044.ellipticEigenvectors`,
  `Papers.arxiv_2210_09044.exists_elliptic_gsvd`.
* `Papers.arxiv_2210_09044.rescaledEllipticPrecision_inv_eq_of_gsvd`,
  `Papers.arxiv_2210_09044.shiftedResolvent_eq_of_gsvd`,
  `Papers.arxiv_2210_09044.rescaledEllipticPrecision_inv_spectral`,
  `Papers.arxiv_2210_09044.shiftedEllipticResolvent_mul_inv_spectral`.
* `Papers.arxiv_2210_09044.truncatedEllipticCov`,
  `Papers.arxiv_2210_09044.truncatedEllipticResolvent`,
  `Papers.arxiv_2210_09044.norm_rescaledEllipticPrecision_inv_sub_truncated_le`,
  `Papers.arxiv_2210_09044.norm_shiftedResolvent_sub_truncated_le`.

## Source correspondence

* `main.tex` (`arXiv:2210.09044v1`): Section 4.3 Footnote 2
  (line 426), Section 6.1 (line 504), and Section 6.2 (lines 580–584).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_09044

open Matrix
open scoped InnerProductSpace MatrixOrder

section PrivateHelpers
variable {ιm : Type*} [Fintype ιm] [DecidableEq ιm]

private theorem mul_eq_one_comm_matrix {A B : Matrix ιm ιm ℝ} (h : A * B = 1) : B * A = 1 := by
  have hdet : IsUnit A.det := isUnit_iff_ne_zero.mpr fun h0 ↦ zero_ne_one' ℝ <| by
    rw [← Matrix.det_one (n := ιm), ← h, Matrix.det_mul, h0, zero_mul]
  rw [← Matrix.inv_eq_right_inv h, Matrix.nonsing_inv_mul A hdet]
private theorem mulVec_injective_of_isUnit {A : Matrix ιm ιm ℝ} (hA : IsUnit A) :
    Function.Injective A.mulVec := fun _ _ hxy ↦ by
  have hdet := (Matrix.isUnit_iff_isUnit_det A).mp hA
  simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec] using
    congrArg A⁻¹.mulVec hxy
private theorem isUnit_nonsing_inv {A : Matrix ιm ιm ℝ} (hA : IsUnit A) : IsUnit A⁻¹ :=
  let hdet := (Matrix.isUnit_iff_isUnit_det A).mp hA
  ⟨⟨A⁻¹, A, Matrix.nonsing_inv_mul A hdet, Matrix.mul_nonsing_inv A hdet⟩, rfl⟩
private theorem transpose_cfcSqrt_eq {ι : Type*} [Fintype ι] (S : Matrix ι ι ℝ) :
    (by classical exact CFC.sqrt S)ᵀ = (by classical exact CFC.sqrt S) := by
  classical
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg S)).isHermitian.eq]
private theorem transpose_inv_cfcSqrt_eq (S : Matrix ιm ιm ℝ) :
    ((CFC.sqrt S)⁻¹)ᵀ = (CFC.sqrt S)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, transpose_cfcSqrt_eq]
private theorem cfcSqrt_inv_mul_self {S : Matrix ιm ιm ℝ} (hS : S.PosDef) :
    (CFC.sqrt S)⁻¹ * CFC.sqrt S = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
    (hS.isStrictlyPositive.isUnit_cfcSqrt S))
private theorem cfcSqrt_mul_inv_self {S : Matrix ιm ιm ℝ} (hS : S.PosDef) :
    CFC.sqrt S * (CFC.sqrt S)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
    (hS.isStrictlyPositive.isUnit_cfcSqrt S))
private theorem inv_eq_cfcSqrt_inv_mul_self {S : Matrix ιm ιm ℝ} (hS : S.PosDef) :
    S⁻¹ = (CFC.sqrt S)⁻¹ * (CFC.sqrt S)⁻¹ := by
  have hprod : (CFC.sqrt S * CFC.sqrt S) * ((CFC.sqrt S)⁻¹ * (CFC.sqrt S)⁻¹) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt S) (CFC.sqrt S)⁻¹, cfcSqrt_mul_inv_self hS,
      Matrix.one_mul, cfcSqrt_mul_inv_self hS]
  rw [CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg] at hprod
  exact Matrix.inv_eq_right_inv hprod
private theorem smul_conj_diagonal (c : ℝ) (W : Matrix ιm ιm ℝ) (f : ιm → ℝ) :
    c • (W * Matrix.diagonal f * Wᵀ) = W * Matrix.diagonal (fun k ↦ c * f k) * Wᵀ := by
  rw [← Matrix.smul_mul, ← Matrix.mul_smul]; congr 2; ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [Matrix.diagonal_apply_ne _ hij]
private theorem conj_diagonal_mul {W : Matrix ιm ιm ℝ} (hWtW : Wᵀ * W = 1) (f g : ιm → ℝ) :
    (W * Matrix.diagonal f * Wᵀ) * (W * Matrix.diagonal g * Wᵀ) =
      W * Matrix.diagonal (fun k ↦ f k * g k) * Wᵀ := by
  have h1 : W * Matrix.diagonal f * Wᵀ * (W * Matrix.diagonal g * Wᵀ) =
      W * Matrix.diagonal f * (Wᵀ * W) * Matrix.diagonal g * Wᵀ := by simp only [Matrix.mul_assoc]
  rw [h1, hWtW, Matrix.mul_one, Matrix.mul_assoc W (Matrix.diagonal f) (Matrix.diagonal g),
    Matrix.diagonal_mul_diagonal]
private theorem inv_conj_diagonal {W : Matrix ιm ιm ℝ} (hWtW : Wᵀ * W = 1) {f g : ιm → ℝ}
    (hfg : ∀ k, f k * g k = 1) : (W * Matrix.diagonal f * Wᵀ)⁻¹ = W * Matrix.diagonal g * Wᵀ := by
  apply Matrix.inv_eq_right_inv
  rw [conj_diagonal_mul hWtW, (funext hfg : (fun k ↦ f k * g k) = fun _ ↦ 1),
    Matrix.diagonal_one, Matrix.mul_one, mul_eq_one_comm_matrix hWtW]
end PrivateHelpers

section EllipticPrecision

variable {ιm : Type*} [Fintype ιm] [DecidableEq ιm]

/-- Unrescaled bi-elliptic state-space prior precision matrix `L = D * M⁻¹ * D`. -/
noncomputable def ellipticPrecision (D M : Matrix ιm ιm ℝ) : Matrix ιm ιm ℝ := D * M⁻¹ * D
theorem ellipticPrecision_def (D M : Matrix ιm ιm ℝ) :
    ellipticPrecision D M = D * M⁻¹ * D := by rfl
@[simp] theorem ellipticPrecision_apply (D M : Matrix ιm ιm ℝ) (i j : ιm) :
    ellipticPrecision D M i j = (D * M⁻¹ * D) i j := by rfl

/-- `ellipticPrecision D M` is symmetric when `D` is symmetric and `M` is positive definite. -/
theorem ellipticPrecision_isSymm {D M : Matrix ιm ιm ℝ} (hD_symm : D.IsSymm) (hM : M.PosDef) :
    (ellipticPrecision D M).IsSymm := by
  have hMinv : M⁻¹ᵀ = M⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      hM.isHermitian.eq]
  rw [Matrix.IsSymm, ellipticPrecision_def, Matrix.transpose_mul, Matrix.transpose_mul,
    hD_symm.eq, hMinv, Matrix.mul_assoc]

/-- `ellipticPrecision D M` is positive definite for symmetric invertible `D` and `M.PosDef`. -/
theorem ellipticPrecision_posDef {D M : Matrix ιm ιm ℝ} (hD_symm : D.IsSymm)
    (hD_unit : IsUnit D) (hM : M.PosDef) : (ellipticPrecision D M).PosDef := by
  have hDh : Dᴴ = D := by rw [Matrix.conjTranspose_eq_transpose_of_trivial, hD_symm.eq]
  simpa only [ellipticPrecision_def, hDh] using
    hM.inv.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hD_unit)

private theorem ellipticPrecision_mul_inv_formula {D M : Matrix ιm ιm ℝ} (hD_unit : IsUnit D)
    (hM : M.PosDef) : ellipticPrecision D M * (D⁻¹ * M * D⁻¹) = 1 := by
  have hDdet := (Matrix.isUnit_iff_isUnit_det D).mp hD_unit
  have hMdet := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  calc
    D * M⁻¹ * D * (D⁻¹ * M * D⁻¹) = D * (M⁻¹ * (D * D⁻¹) * M) * D⁻¹ := by
      simp only [Matrix.mul_assoc]
    _ = 1 := by
      rw [Matrix.mul_nonsing_inv D hDdet, Matrix.mul_one, Matrix.nonsing_inv_mul M hMdet,
        Matrix.mul_one, Matrix.mul_nonsing_inv D hDdet]

/-- Explicit inverse `(ellipticPrecision D M)⁻¹ = D⁻¹ * M * D⁻¹`. -/
theorem ellipticPrecision_inv {D M : Matrix ιm ιm ℝ} (hD_unit : IsUnit D) (hM : M.PosDef) :
    (ellipticPrecision D M)⁻¹ = D⁻¹ * M * D⁻¹ :=
  Matrix.inv_eq_right_inv (ellipticPrecision_mul_inv_formula hD_unit hM)

end EllipticPrecision

section RescaledEllipticPrecision

variable {ιm : Type*} [Fintype ιm] [DecidableEq ιm]

/-- Boundary-variance rescaled bi-elliptic state-space prior precision matrix
`L = γ⁻² (E^{-1/2} D M⁻¹ D E^{-1/2})`. -/
noncomputable def rescaledEllipticPrecision (γ : ℝ) (E D M : Matrix ιm ιm ℝ) : Matrix ιm ιm ℝ :=
  γ⁻¹ ^ 2 • ((CFC.sqrt E)⁻¹ * D * M⁻¹ * D * (CFC.sqrt E)⁻¹)
theorem rescaledEllipticPrecision_def (γ : ℝ) (E D M : Matrix ιm ιm ℝ) :
    rescaledEllipticPrecision γ E D M =
      γ⁻¹ ^ 2 • ((CFC.sqrt E)⁻¹ * D * M⁻¹ * D * (CFC.sqrt E)⁻¹) := by rfl
@[simp] theorem rescaledEllipticPrecision_apply (γ : ℝ) (E D M : Matrix ιm ιm ℝ) (i j : ιm) :
    rescaledEllipticPrecision γ E D M i j =
      γ⁻¹ ^ 2 * ((CFC.sqrt E)⁻¹ * D * M⁻¹ * D * (CFC.sqrt E)⁻¹) i j := by rfl

/-- `rescaledEllipticPrecision` as `(CFC.sqrt E)⁻¹`-congruence of `ellipticPrecision D M`. -/
theorem rescaledEllipticPrecision_eq_ellipticPrecision (γ : ℝ) (E D M : Matrix ιm ιm ℝ) :
    rescaledEllipticPrecision γ E D M =
      γ⁻¹ ^ 2 • ((CFC.sqrt E)⁻¹ * ellipticPrecision D M * (CFC.sqrt E)⁻¹) := by
  simp only [rescaledEllipticPrecision_def, ellipticPrecision_def, Matrix.mul_assoc]

/-- At `γ = 1` and `E = 1`, `rescaledEllipticPrecision` reduces to `ellipticPrecision`. -/
@[simp] theorem rescaledEllipticPrecision_one_one (D M : Matrix ιm ιm ℝ) :
    rescaledEllipticPrecision 1 1 D M = ellipticPrecision D M := by
  rw [rescaledEllipticPrecision_eq_ellipticPrecision]; simp [CFC.sqrt_one]

/-- Whitened elliptic state covariance operator `CFC.sqrt E * D⁻¹ * M * D⁻¹ * CFC.sqrt E`. -/
noncomputable def whitenedEllipticCov (E D M : Matrix ιm ιm ℝ) : Matrix ιm ιm ℝ :=
  CFC.sqrt E * D⁻¹ * M * D⁻¹ * CFC.sqrt E
theorem whitenedEllipticCov_def (E D M : Matrix ιm ιm ℝ) :
    whitenedEllipticCov E D M = CFC.sqrt E * D⁻¹ * M * D⁻¹ * CFC.sqrt E := by rfl
@[simp] theorem whitenedEllipticCov_apply (E D M : Matrix ιm ιm ℝ) (i j : ιm) :
    whitenedEllipticCov E D M i j = (CFC.sqrt E * D⁻¹ * M * D⁻¹ * CFC.sqrt E) i j := by rfl

/-- `rescaledEllipticPrecision γ E D M` is symmetric when `D` is symmetric and `M.PosDef`. -/
theorem rescaledEllipticPrecision_isSymm (γ : ℝ) (E : Matrix ιm ιm ℝ) {D M : Matrix ιm ιm ℝ}
    (hD_symm : D.IsSymm) (hM : M.PosDef) : (rescaledEllipticPrecision γ E D M).IsSymm := by
  rw [Matrix.IsSymm, rescaledEllipticPrecision_eq_ellipticPrecision, Matrix.transpose_smul,
    Matrix.transpose_mul, Matrix.transpose_mul, transpose_inv_cfcSqrt_eq,
    (ellipticPrecision_isSymm hD_symm hM).eq, Matrix.mul_assoc]

/-- `rescaledEllipticPrecision γ E D M` is positive definite for `γ ≠ 0`, `E.PosDef`, symmetric
invertible `D`, and `M.PosDef`. -/
theorem rescaledEllipticPrecision_posDef {γ : ℝ} (hγ : γ ≠ 0) {E D M : Matrix ιm ιm ℝ}
    (hE : E.PosDef) (hD_symm : D.IsSymm) (hD_unit : IsUnit D) (hM : M.PosDef) :
    (rescaledEllipticPrecision γ E D M).PosDef := by
  rw [rescaledEllipticPrecision_eq_ellipticPrecision]
  have hEu : IsUnit (CFC.sqrt E)⁻¹ := isUnit_nonsing_inv (hE.isStrictlyPositive.isUnit_cfcSqrt E)
  have hEh : ((CFC.sqrt E)⁻¹)ᴴ = (CFC.sqrt E)⁻¹ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, transpose_inv_cfcSqrt_eq]
  have hL := ellipticPrecision_posDef hD_symm hD_unit hM
  have hcong : ((CFC.sqrt E)⁻¹ * ellipticPrecision D M * (CFC.sqrt E)⁻¹).PosDef := by
    simpa only [hEh] using hL.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hEu)
  exact hcong.smul (by positivity)

/-- `whitenedEllipticCov E D M` is positive definite for `E.PosDef`, symmetric invertible `D`, and
`M.PosDef`. -/
theorem whitenedEllipticCov_posDef {E D M : Matrix ιm ιm ℝ} (hE : E.PosDef) (hD_symm : D.IsSymm)
    (hD_unit : IsUnit D) (hM : M.PosDef) : (whitenedEllipticCov E D M).PosDef := by
  have hBu : IsUnit (D⁻¹ * CFC.sqrt E) :=
    (isUnit_nonsing_inv hD_unit).mul (hE.isStrictlyPositive.isUnit_cfcSqrt E)
  have hBh : (D⁻¹ * CFC.sqrt E)ᴴ = CFC.sqrt E * D⁻¹ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      transpose_cfcSqrt_eq, Matrix.transpose_nonsing_inv, hD_symm.eq]
  have hEq : whitenedEllipticCov E D M = (D⁻¹ * CFC.sqrt E)ᴴ * M * (D⁻¹ * CFC.sqrt E) := by
    rw [hBh, whitenedEllipticCov_def]; simp only [Matrix.mul_assoc]
  rw [hEq]; exact hM.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hBu)

/-- Closed-form prior covariance
`(rescaledEllipticPrecision γ E D M)⁻¹ = γ ^ 2 • (CFC.sqrt E * D⁻¹ * M * D⁻¹ * CFC.sqrt E)`. -/
theorem rescaledEllipticPrecision_inv {γ : ℝ} (hγ : γ ≠ 0) {E D M : Matrix ιm ιm ℝ}
    (hE : E.PosDef) (hD_unit : IsUnit D) (hM : M.PosDef) :
    (rescaledEllipticPrecision γ E D M)⁻¹ =
      γ ^ 2 • (CFC.sqrt E * D⁻¹ * M * D⁻¹ * CFC.sqrt E) := by
  apply Matrix.inv_eq_right_inv
  rw [rescaledEllipticPrecision_eq_ellipticPrecision, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hscale : γ⁻¹ ^ 2 * γ ^ 2 = 1 := by field_simp [hγ]
  rw [hscale, one_smul]
  calc
    (CFC.sqrt E)⁻¹ * ellipticPrecision D M * (CFC.sqrt E)⁻¹ *
        (CFC.sqrt E * D⁻¹ * M * D⁻¹ * CFC.sqrt E) = (CFC.sqrt E)⁻¹ * ellipticPrecision D M *
          ((CFC.sqrt E)⁻¹ * CFC.sqrt E) * (D⁻¹ * M * D⁻¹) * CFC.sqrt E := by
      simp only [Matrix.mul_assoc]
    _ = 1 := by
      rw [cfcSqrt_inv_mul_self hE, Matrix.mul_one, Matrix.mul_assoc (CFC.sqrt E)⁻¹,
        ellipticPrecision_mul_inv_formula hD_unit hM, Matrix.mul_one, cfcSqrt_inv_mul_self hE]
end RescaledEllipticPrecision

section WeightedGSVDAndResolvent
variable {ιm : Type*} [Fintype ιm] [DecidableEq ιm]

/-- The Gram matrix `(CFC.sqrt M * D⁻¹ * CFC.sqrt E)ᵀ * (CFC.sqrt M * D⁻¹ * CFC.sqrt E)` is
Hermitian for any `E`, `D`, `M`. -/
theorem isHermitian_gram_whitenedInvElliptic (E D M : Matrix ιm ιm ℝ) :
    ((CFC.sqrt M * D⁻¹ * CFC.sqrt E)ᵀ * (CFC.sqrt M * D⁻¹ * CFC.sqrt E)).IsHermitian := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.isHermitian_conjTranspose_mul_self (CFC.sqrt M * D⁻¹ * CFC.sqrt E)

private theorem gram_whitenedInvElliptic_eq (E : Matrix ιm ιm ℝ) {D M : Matrix ιm ιm ℝ}
    (hD_symm : D.IsSymm) (hM : M.PosDef) :
    (CFC.sqrt M * D⁻¹ * CFC.sqrt E)ᵀ * (CFC.sqrt M * D⁻¹ * CFC.sqrt E) =
      whitenedEllipticCov E D M := by
  have hDinv : D⁻¹ᵀ = D⁻¹ := by rw [Matrix.transpose_nonsing_inv, hD_symm.eq]
  rw [Matrix.transpose_mul, Matrix.transpose_mul, transpose_cfcSqrt_eq, transpose_cfcSqrt_eq,
    hDinv]
  calc
    CFC.sqrt E * (D⁻¹ * CFC.sqrt M) * (CFC.sqrt M * D⁻¹ * CFC.sqrt E) =
        CFC.sqrt E * D⁻¹ * (CFC.sqrt M * CFC.sqrt M) * D⁻¹ * CFC.sqrt E := by
      simp only [Matrix.mul_assoc]
    _ = whitenedEllipticCov E D M := by
      rw [CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg, whitenedEllipticCov_def]

/-- Canonical generalized singular values `σ_k` of `D⁻¹` in the `(M, E⁻¹)` inner products. -/
noncomputable def ellipticGSVDSingularValues (E D M : Matrix ιm ιm ℝ) : ιm → ℝ :=
  fun k ↦ Real.sqrt ((isHermitian_gram_whitenedInvElliptic E D M).eigenvalues k)
theorem ellipticGSVDSingularValues_def (E D M : Matrix ιm ιm ℝ) :
    ellipticGSVDSingularValues E D M =
      fun k ↦ Real.sqrt ((isHermitian_gram_whitenedInvElliptic E D M).eigenvalues k) := by rfl
@[simp] theorem ellipticGSVDSingularValues_apply (E D M : Matrix ιm ιm ℝ) (k : ιm) :
    ellipticGSVDSingularValues E D M k =
      Real.sqrt ((isHermitian_gram_whitenedInvElliptic E D M).eigenvalues k) := by rfl

/-- Canonical right generalized singular vector matrix `V` of `D⁻¹`, constructed from
`Matrix.IsHermitian.eigenvectorUnitary`. -/
noncomputable def ellipticGSVDRight (E D M : Matrix ιm ιm ℝ) : Matrix ιm ιm ℝ :=
  CFC.sqrt E * ((isHermitian_gram_whitenedInvElliptic E D M).eigenvectorUnitary : Matrix ιm ιm ℝ)
theorem ellipticGSVDRight_def (E D M : Matrix ιm ιm ℝ) :
    ellipticGSVDRight E D M = CFC.sqrt E *
      ((isHermitian_gram_whitenedInvElliptic E D M).eigenvectorUnitary : Matrix ιm ιm ℝ) := by rfl
@[simp] theorem ellipticGSVDRight_apply (E D M : Matrix ιm ιm ℝ) (i k : ιm) :
    ellipticGSVDRight E D M i k = (CFC.sqrt E *
      ((isHermitian_gram_whitenedInvElliptic E D M).eigenvectorUnitary : Matrix ιm ιm ℝ))
      i k := by rfl

/-- Canonical left generalized singular vector matrix `U` of `D⁻¹` in the `M` inner product. -/
noncomputable def ellipticGSVDLeft (E D M : Matrix ιm ιm ℝ) : Matrix ιm ιm ℝ :=
  D⁻¹ * ellipticGSVDRight E D M * Matrix.diagonal (fun k ↦ (ellipticGSVDSingularValues E D M k)⁻¹)
theorem ellipticGSVDLeft_def (E D M : Matrix ιm ιm ℝ) :
    ellipticGSVDLeft E D M = D⁻¹ * ellipticGSVDRight E D M *
      Matrix.diagonal (fun k ↦ (ellipticGSVDSingularValues E D M k)⁻¹) := by rfl
@[simp] theorem ellipticGSVDLeft_apply (E D M : Matrix ιm ιm ℝ) (i k : ιm) :
    ellipticGSVDLeft E D M i k = (D⁻¹ * ellipticGSVDRight E D M *
      Matrix.diagonal (fun r ↦ (ellipticGSVDSingularValues E D M r)⁻¹)) i k := by rfl

/-- Canonical Euclidean-orthonormal eigenvector matrix `W = (CFC.sqrt E)⁻¹ * V`. -/
noncomputable def ellipticEigenvectors (E D M : Matrix ιm ιm ℝ) : Matrix ιm ιm ℝ :=
  (CFC.sqrt E)⁻¹ * ellipticGSVDRight E D M
theorem ellipticEigenvectors_def (E D M : Matrix ιm ιm ℝ) :
    ellipticEigenvectors E D M = (CFC.sqrt E)⁻¹ * ellipticGSVDRight E D M := by rfl
@[simp] theorem ellipticEigenvectors_apply (E D M : Matrix ιm ιm ℝ) (i k : ιm) :
    ellipticEigenvectors E D M i k = ((CFC.sqrt E)⁻¹ * ellipticGSVDRight E D M) i k := by rfl

/-- When `E.PosDef`, column `k` of `ellipticEigenvectors E D M` equals `eigenvectorBasis k`. -/
theorem ellipticEigenvectors_apply_eq_eigenvectorBasis {E : Matrix ιm ιm ℝ} (hE : E.PosDef)
    (D M : Matrix ιm ιm ℝ) (i k : ιm) : ellipticEigenvectors E D M i k =
      (isHermitian_gram_whitenedInvElliptic E D M).eigenvectorBasis k i := by
  have hEq : ellipticEigenvectors E D M =
      ((isHermitian_gram_whitenedInvElliptic E D M).eigenvectorUnitary : Matrix ιm ιm ℝ) := by
    rw [ellipticEigenvectors_def, ellipticGSVDRight_def, ← Matrix.mul_assoc,
      cfcSqrt_inv_mul_self hE, Matrix.one_mul]
  rw [hEq, Matrix.IsHermitian.eigenvectorUnitary_apply]

private theorem unitary_transpose_mul_self (U : Matrix.unitaryGroup ιm ℝ) :
    (U : Matrix ιm ιm ℝ)ᵀ * (U : Matrix ιm ιm ℝ) = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.prop
private theorem unitary_mul_transpose_self (U : Matrix.unitaryGroup ιm ℝ) :
    (U : Matrix ιm ιm ℝ) * (U : Matrix ιm ιm ℝ)ᵀ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.prop

/-- Right `E⁻¹`-orthonormality of `ellipticGSVDRight E D M`. -/
theorem ellipticGSVDRight_orthog {E : Matrix ιm ιm ℝ} (hE : E.PosDef) (D M : Matrix ιm ιm ℝ) :
    (ellipticGSVDRight E D M)ᵀ * E⁻¹ * ellipticGSVDRight E D M = 1 := by
  let U₀ : Matrix ιm ιm ℝ := (isHermitian_gram_whitenedInvElliptic E D M).eigenvectorUnitary
  have hVT : (ellipticGSVDRight E D M)ᵀ = U₀ᵀ * CFC.sqrt E := by
    rw [ellipticGSVDRight_def, Matrix.transpose_mul, transpose_cfcSqrt_eq]
  rw [hVT, ellipticGSVDRight_def, inv_eq_cfcSqrt_inv_mul_self hE]
  calc
    U₀ᵀ * CFC.sqrt E * ((CFC.sqrt E)⁻¹ * (CFC.sqrt E)⁻¹) * (CFC.sqrt E * U₀) =
        U₀ᵀ * (CFC.sqrt E * (CFC.sqrt E)⁻¹) * ((CFC.sqrt E)⁻¹ * CFC.sqrt E) * U₀ := by
      simp only [Matrix.mul_assoc]
    _ = 1 := by rw [cfcSqrt_mul_inv_self hE, cfcSqrt_inv_mul_self hE, Matrix.mul_one,
      Matrix.mul_one, unitary_transpose_mul_self _]

private theorem gsvd_orthog_transpose_mul_self {E V : Matrix ιm ιm ℝ} (hE : E.PosDef)
    (hV : Vᵀ * E⁻¹ * V = 1) : ((CFC.sqrt E)⁻¹ * V)ᵀ * ((CFC.sqrt E)⁻¹ * V) = 1 := by
  rw [Matrix.transpose_mul, transpose_inv_cfcSqrt_eq, Matrix.mul_assoc,
    ← Matrix.mul_assoc (CFC.sqrt E)⁻¹ (CFC.sqrt E)⁻¹ V, ← inv_eq_cfcSqrt_inv_mul_self hE,
    ← Matrix.mul_assoc, hV]

private theorem gsvd_orthog_mul_transpose_self {E V : Matrix ιm ιm ℝ} (hE : E.PosDef)
    (hV : Vᵀ * E⁻¹ * V = 1) : ((CFC.sqrt E)⁻¹ * V) * ((CFC.sqrt E)⁻¹ * V)ᵀ = 1 :=
  mul_eq_one_comm_matrix (gsvd_orthog_transpose_mul_self hE hV)

/-- Euclidean orthonormality `(ellipticEigenvectors E D M)ᵀ * ellipticEigenvectors E D M = 1`. -/
theorem ellipticEigenvectors_transpose_mul_self {E : Matrix ιm ιm ℝ} (hE : E.PosDef)
    (D M : Matrix ιm ιm ℝ) : (ellipticEigenvectors E D M)ᵀ * ellipticEigenvectors E D M = 1 :=
  gsvd_orthog_transpose_mul_self hE (ellipticGSVDRight_orthog hE D M)

/-- Co-orthonormality `ellipticEigenvectors E D M * (ellipticEigenvectors E D M)ᵀ = 1`. -/
theorem ellipticEigenvectors_mul_transpose_self {E : Matrix ιm ιm ℝ} (hE : E.PosDef)
    (D M : Matrix ιm ιm ℝ) : ellipticEigenvectors E D M * (ellipticEigenvectors E D M)ᵀ = 1 :=
  gsvd_orthog_mul_transpose_self hE (ellipticGSVDRight_orthog hE D M)

section PosDefElliptic
variable {E D M : Matrix ιm ιm ℝ}

/-- Every canonical singular value `ellipticGSVDSingularValues E D M k` is strictly positive. -/
theorem ellipticGSVDSingularValues_pos (hE : E.PosDef) (hD_symm : D.IsSymm) (hD_unit : IsUnit D)
    (hM : M.PosDef) (k : ιm) : 0 < ellipticGSVDSingularValues E D M k := by
  have hposDef : ((CFC.sqrt M * D⁻¹ * CFC.sqrt E)ᵀ * (CFC.sqrt M * D⁻¹ * CFC.sqrt E)).PosDef := by
    rw [gram_whitenedInvElliptic_eq E hD_symm hM]
    exact whitenedEllipticCov_posDef hE hD_symm hD_unit hM
  exact Real.sqrt_pos.mpr (hposDef.eigenvalues_pos k)

/-- Left `M`-orthonormality `(ellipticGSVDLeft E D M)ᵀ * M * ellipticGSVDLeft E D M = 1`. -/
theorem ellipticGSVDLeft_orthog (hE : E.PosDef) (hD_symm : D.IsSymm) (hD_unit : IsUnit D)
    (hM : M.PosDef) : (ellipticGSVDLeft E D M)ᵀ * M * ellipticGSVDLeft E D M = 1 := by
  let hH := isHermitian_gram_whitenedInvElliptic E D M
  let U₀ : Matrix ιm ιm ℝ := hH.eigenvectorUnitary
  let σ := ellipticGSVDSingularValues E D M
  have hDinv : D⁻¹ᵀ = D⁻¹ := by rw [Matrix.transpose_nonsing_inv, hD_symm.eq]
  have hUT : (ellipticGSVDLeft E D M)ᵀ =
      Matrix.diagonal (fun k ↦ (σ k)⁻¹) * U₀ᵀ * CFC.sqrt E * D⁻¹ := by
    rw [ellipticGSVDLeft_def, ellipticGSVDRight_def]
    simp only [U₀, σ, Matrix.transpose_mul, Matrix.diagonal_transpose, transpose_cfcSqrt_eq,
      hDinv, Matrix.mul_assoc]
  have hspec : U₀ᵀ * whitenedEllipticCov E D M * U₀ = Matrix.diagonal hH.eigenvalues := by
    rw [← gram_whitenedInvElliptic_eq E hD_symm hM]
    simpa [U₀, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
      Matrix.mul_assoc] using hH.conjStarAlgAut_star_eigenvectorUnitary
  have hlhs : (ellipticGSVDLeft E D M)ᵀ * M * ellipticGSVDLeft E D M =
      Matrix.diagonal (fun k ↦ (σ k)⁻¹) * (U₀ᵀ * whitenedEllipticCov E D M * U₀) *
        Matrix.diagonal (fun k ↦ (σ k)⁻¹) := by
    rw [hUT, ellipticGSVDLeft_def, ellipticGSVDRight_def, whitenedEllipticCov_def]
    simp only [U₀, σ, Matrix.mul_assoc]
  rw [hlhs, hspec, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  suffices hdiag : (fun k ↦ (σ k)⁻¹ * hH.eigenvalues k * (σ k)⁻¹) = fun _ ↦ (1 : ℝ) by
    rw [hdiag, Matrix.diagonal_one]
  ext k; have hσ_pos : 0 < σ k := ellipticGSVDSingularValues_pos hE hD_symm hD_unit hM k
  rw [← Real.sq_sqrt (le_of_lt (Real.sqrt_pos.mp hσ_pos))]; field_simp [ne_of_gt hσ_pos]; rfl

/-- Canonical `(M, E⁻¹)`-weighted GSVD factorization of `D⁻¹`. -/
theorem ellipticGSVD_inv_eq (hE : E.PosDef) (hD_symm : D.IsSymm) (hD_unit : IsUnit D)
    (hM : M.PosDef) : D⁻¹ = ellipticGSVDLeft E D M *
      Matrix.diagonal (ellipticGSVDSingularValues E D M) * (ellipticGSVDRight E D M)ᵀ * E⁻¹ := by
  let U₀ : Matrix ιm ιm ℝ := (isHermitian_gram_whitenedInvElliptic E D M).eigenvectorUnitary
  let σ := ellipticGSVDSingularValues E D M
  have hdiag : Matrix.diagonal (fun k ↦ (σ k)⁻¹) * Matrix.diagonal σ = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    suffices h1 : (fun k ↦ (σ k)⁻¹ * σ k) = fun _ ↦ (1 : ℝ) by rw [h1, Matrix.diagonal_one]
    ext k
    exact inv_mul_cancel₀ (ne_of_gt (ellipticGSVDSingularValues_pos hE hD_symm hD_unit hM k))
  have hEdet := (Matrix.isUnit_iff_isUnit_det E).mp hE.isUnit
  have hu : U₀ * U₀ᵀ = 1 := unitary_mul_transpose_self _
  have hVT : (ellipticGSVDRight E D M)ᵀ = U₀ᵀ * CFC.sqrt E := by
    rw [ellipticGSVDRight_def, Matrix.transpose_mul, transpose_cfcSqrt_eq]
  have h1 : D⁻¹ * (CFC.sqrt E * U₀) = D⁻¹ * (CFC.sqrt E * U₀) *
      Matrix.diagonal (fun k ↦ (σ k)⁻¹) * Matrix.diagonal σ := by
    rw [Matrix.mul_assoc _ (Matrix.diagonal _) (Matrix.diagonal σ), hdiag, Matrix.mul_one]
  rw [ellipticGSVDLeft_def, hVT, ellipticGSVDRight_def]
  calc
    D⁻¹ = D⁻¹ * ((CFC.sqrt E * CFC.sqrt E) * E⁻¹) := by
      rw [CFC.sqrt_mul_sqrt_self E hE.posSemidef.nonneg, Matrix.mul_nonsing_inv E hEdet,
        Matrix.mul_one]
    _ = D⁻¹ * CFC.sqrt E * (U₀ * U₀ᵀ) * CFC.sqrt E * E⁻¹ := by
      rw [hu, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = D⁻¹ * (CFC.sqrt E * U₀) * (U₀ᵀ * CFC.sqrt E) * E⁻¹ := by simp only [Matrix.mul_assoc]
    _ = _ := by conv_lhs => rw [h1]

/-- Existence of an `(M, E⁻¹)`-weighted GSVD of `D⁻¹` with positive singular values. -/
theorem exists_elliptic_gsvd (hE : E.PosDef) (hD_symm : D.IsSymm) (hD_unit : IsUnit D)
    (hM : M.PosDef) : ∃ (U V : Matrix ιm ιm ℝ) (σ : ιm → ℝ), (∀ k, 0 < σ k) ∧
      D⁻¹ = U * Matrix.diagonal σ * Vᵀ * E⁻¹ ∧ Uᵀ * M * U = 1 ∧ Vᵀ * E⁻¹ * V = 1 :=
  ⟨ellipticGSVDLeft E D M, ellipticGSVDRight E D M, ellipticGSVDSingularValues E D M,
    ellipticGSVDSingularValues_pos hE hD_symm hD_unit hM,
    ellipticGSVD_inv_eq hE hD_symm hD_unit hM,
    ellipticGSVDLeft_orthog hE hD_symm hD_unit hM, ellipticGSVDRight_orthog hE D M⟩

/-- Any `(M, E⁻¹)`-weighted GSVD `(U, V, σ)` of `D⁻¹` yields
`(rescaledEllipticPrecision γ E D M)⁻¹ = W * Matrix.diagonal (fun k ↦ (γ * σ k) ^ 2) * Wᵀ`. -/
theorem rescaledEllipticPrecision_inv_eq_of_gsvd {γ : ℝ} (hγ : γ ≠ 0) {U V : Matrix ιm ιm ℝ}
    {σ : ιm → ℝ} (hE : E.PosDef) (hD_symm : D.IsSymm) (hD_unit : IsUnit D) (hM : M.PosDef)
    (hD_inv : D⁻¹ = U * Matrix.diagonal σ * Vᵀ * E⁻¹) (hU : Uᵀ * M * U = 1) :
    (rescaledEllipticPrecision γ E D M)⁻¹ =
      ((CFC.sqrt E)⁻¹ * V) * Matrix.diagonal (fun k ↦ (γ * σ k) ^ 2) * ((CFC.sqrt E)⁻¹ * V)ᵀ := by
  let W := (CFC.sqrt E)⁻¹ * V
  have hDinv_symm : D⁻¹ᵀ = D⁻¹ := by rw [Matrix.transpose_nonsing_inv, hD_symm.eq]
  have hDE : D⁻¹ * CFC.sqrt E = U * Matrix.diagonal σ * Wᵀ := by
    have hWT : Wᵀ = Vᵀ * (CFC.sqrt E)⁻¹ := by rw [Matrix.transpose_mul, transpose_inv_cfcSqrt_eq]
    rw [hD_inv, inv_eq_cfcSqrt_inv_mul_self hE, hWT]
    calc
      U * Matrix.diagonal σ * Vᵀ * ((CFC.sqrt E)⁻¹ * (CFC.sqrt E)⁻¹) * CFC.sqrt E
          = U * Matrix.diagonal σ * Vᵀ * (CFC.sqrt E)⁻¹ * ((CFC.sqrt E)⁻¹ * CFC.sqrt E) := by
            simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal σ * (Vᵀ * (CFC.sqrt E)⁻¹) := by
            rw [cfcSqrt_inv_mul_self hE, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hED : CFC.sqrt E * D⁻¹ = W * Matrix.diagonal σ * Uᵀ := by
    simpa only [Matrix.transpose_mul, transpose_cfcSqrt_eq, hDinv_symm, Matrix.diagonal_transpose,
      Matrix.transpose_transpose, Matrix.mul_assoc] using congrArg Matrix.transpose hDE
  have hwhitened : CFC.sqrt E * D⁻¹ * M * D⁻¹ * CFC.sqrt E =
      W * Matrix.diagonal (fun k ↦ (σ k) ^ 2) * Wᵀ := by
    have h1 : CFC.sqrt E * D⁻¹ * M * D⁻¹ * CFC.sqrt E =
        (CFC.sqrt E * D⁻¹) * M * (D⁻¹ * CFC.sqrt E) := by simp only [Matrix.mul_assoc]
    rw [h1, hED, hDE]
    calc
      W * Matrix.diagonal σ * Uᵀ * M * (U * Matrix.diagonal σ * Wᵀ)
          = W * Matrix.diagonal σ * (Uᵀ * M * U) * Matrix.diagonal σ * Wᵀ := by
            simp only [Matrix.mul_assoc]
      _ = W * Matrix.diagonal (fun k ↦ (σ k) ^ 2) * Wᵀ := by
            rw [hU, Matrix.mul_one, Matrix.mul_assoc W (Matrix.diagonal σ) (Matrix.diagonal σ),
              Matrix.diagonal_mul_diagonal]; simp only [sq]
  rw [rescaledEllipticPrecision_inv hγ hE hD_unit hM, hwhitened, smul_conj_diagonal]
  suffices hfn : (fun k ↦ γ ^ 2 * σ k ^ 2) = fun k ↦ (γ * σ k) ^ 2 by rw [hfn]
  ext k; ring

/-- Any `(M, E⁻¹)`-weighted GSVD `(U, V, σ)` of `D⁻¹` with positive singular values yields
`rescaledEllipticPrecision γ E D M = W * Matrix.diagonal (fun k ↦ (γ * σ k)⁻¹ ^ 2) * Wᵀ`. -/
theorem rescaledEllipticPrecision_eq_of_gsvd {γ : ℝ} (hγ : γ ≠ 0) {U V : Matrix ιm ιm ℝ}
    {σ : ιm → ℝ} (hE : E.PosDef) (hD_symm : D.IsSymm) (hD_unit : IsUnit D) (hM : M.PosDef)
    (hσ : ∀ k, 0 < σ k) (hD_inv : D⁻¹ = U * Matrix.diagonal σ * Vᵀ * E⁻¹)
    (hU : Uᵀ * M * U = 1) (hV : Vᵀ * E⁻¹ * V = 1) :
    rescaledEllipticPrecision γ E D M =
      ((CFC.sqrt E)⁻¹ * V) * Matrix.diagonal (fun k ↦ (γ * σ k)⁻¹ ^ 2) *
        ((CFC.sqrt E)⁻¹ * V)ᵀ := by
  let L := rescaledEllipticPrecision γ E D M
  have hLdet := (Matrix.isUnit_iff_isUnit_det L).mp
    (rescaledEllipticPrecision_posDef hγ hE hD_symm hD_unit hM).isUnit
  have hinv : L⁻¹⁻¹ = ((CFC.sqrt E)⁻¹ * V) * Matrix.diagonal (fun k ↦ (γ * σ k)⁻¹ ^ 2) *
      ((CFC.sqrt E)⁻¹ * V)ᵀ := by
    rw [rescaledEllipticPrecision_inv_eq_of_gsvd hγ hE hD_symm hD_unit hM hD_inv hU]
    refine inv_conj_diagonal (gsvd_orthog_transpose_mul_self hE hV) fun k ↦ ?_
    have hσk := ne_of_gt (hσ k); field_simp [hγ, hσk]
  rw [← hinv, Matrix.nonsing_inv_nonsing_inv L hLdet]

/-- Shifted elliptic precision `α • L + lam • 1` is positive definite for `0 < α`, `0 ≤ lam`. -/
theorem shiftedEllipticResolvent_posDef {α lam γ : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam) (hγ : γ ≠ 0)
    (hE : E.PosDef) (hD_symm : D.IsSymm) (hD_unit : IsUnit D) (hM : M.PosDef) :
    (α • rescaledEllipticPrecision γ E D M + lam • (1 : Matrix ιm ιm ℝ)).PosDef := by
  have hL := (rescaledEllipticPrecision_posDef hγ hE hD_symm hD_unit hM).smul hα
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · simpa using hL
  · exact hL.add (Matrix.PosDef.one.smul hlam_pos)

/-- Exact spectral formula for `(α • L + lam • 1)⁻¹` from any `(M, E⁻¹)`-GSVD `(U, V, σ)`. -/
theorem shiftedResolvent_eq_of_gsvd {α lam γ : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam) (hγ : γ ≠ 0)
    {U V : Matrix ιm ιm ℝ} {σ : ιm → ℝ} (hE : E.PosDef) (hD_symm : D.IsSymm)
    (hD_unit : IsUnit D) (hM : M.PosDef) (hσ : ∀ k, 0 < σ k)
    (hD_inv : D⁻¹ = U * Matrix.diagonal σ * Vᵀ * E⁻¹)
    (hU : Uᵀ * M * U = 1) (hV : Vᵀ * E⁻¹ * V = 1) :
    (α • rescaledEllipticPrecision γ E D M + lam • 1)⁻¹ =
      ((CFC.sqrt E)⁻¹ * V) *
        Matrix.diagonal (fun k ↦ (γ * σ k) ^ 2 / (α + lam * (γ * σ k) ^ 2)) *
        ((CFC.sqrt E)⁻¹ * V)ᵀ := by
  let W := (CFC.sqrt E)⁻¹ * V
  have hWWt : W * Wᵀ = 1 := gsvd_orthog_mul_transpose_self hE hV
  have h1 : lam • (1 : Matrix ιm ιm ℝ) = W * Matrix.diagonal (fun _ : ιm ↦ lam) * Wᵀ := by
    calc
      lam • (1 : Matrix ιm ιm ℝ) = lam • (W * Matrix.diagonal (fun _ : ιm ↦ (1 : ℝ)) * Wᵀ) := by
        rw [Matrix.diagonal_one, Matrix.mul_one, hWWt]
      _ = W * Matrix.diagonal (fun _ : ιm ↦ lam) * Wᵀ := by
        simpa only [mul_one] using smul_conj_diagonal lam W (fun _ ↦ 1)
  have hpencil : α • rescaledEllipticPrecision γ E D M + lam • 1 =
      W * Matrix.diagonal (fun k ↦ α * (γ * σ k)⁻¹ ^ 2 + lam) * Wᵀ := by
    rw [rescaledEllipticPrecision_eq_of_gsvd hγ hE hD_symm hD_unit hM hσ hD_inv hU hV, h1,
      smul_conj_diagonal, ← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]
  rw [hpencil]
  refine inv_conj_diagonal (gsvd_orthog_transpose_mul_self hE hV) fun k ↦ ?_
  have hσk := ne_of_gt (hσ k)
  have hden : 0 < α + lam * (γ * σ k) ^ 2 := by positivity
  field_simp [hγ, hσk, ne_of_gt hden]

/-- Exact spectral formula for `(α • L + lam • 1)⁻¹ * L⁻¹` from any `(M, E⁻¹)`-GSVD. -/
theorem shiftedResolvent_mul_inv_eq_of_gsvd {α lam γ : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam)
    (hγ : γ ≠ 0) {U V : Matrix ιm ιm ℝ} {σ : ιm → ℝ} (hE : E.PosDef) (hD_symm : D.IsSymm)
    (hD_unit : IsUnit D) (hM : M.PosDef) (hσ : ∀ k, 0 < σ k)
    (hD_inv : D⁻¹ = U * Matrix.diagonal σ * Vᵀ * E⁻¹)
    (hU : Uᵀ * M * U = 1) (hV : Vᵀ * E⁻¹ * V = 1) :
    (α • rescaledEllipticPrecision γ E D M + lam • 1)⁻¹ *
        (rescaledEllipticPrecision γ E D M)⁻¹ =
      ((CFC.sqrt E)⁻¹ * V) *
        Matrix.diagonal (fun k ↦ (γ * σ k) ^ 4 / (α + lam * (γ * σ k) ^ 2)) *
        ((CFC.sqrt E)⁻¹ * V)ᵀ := by
  rw [shiftedResolvent_eq_of_gsvd hα hlam hγ hE hD_symm hD_unit hM hσ hD_inv hU hV,
    rescaledEllipticPrecision_inv_eq_of_gsvd hγ hE hD_symm hD_unit hM hD_inv hU,
    conj_diagonal_mul (gsvd_orthog_transpose_mul_self hE hV)]
  suffices hfn : (fun k ↦ (γ * σ k) ^ 2 / (α + lam * (γ * σ k) ^ 2) * (γ * σ k) ^ 2) =
      fun k ↦ (γ * σ k) ^ 4 / (α + lam * (γ * σ k) ^ 2) by rw [hfn]
  ext k; ring

/-- Canonical spectral decomposition of `(rescaledEllipticPrecision γ E D M)⁻¹`. -/
theorem rescaledEllipticPrecision_inv_spectral {γ : ℝ} (hγ : γ ≠ 0) (hE : E.PosDef)
    (hD_symm : D.IsSymm) (hD_unit : IsUnit D) (hM : M.PosDef) :
    (rescaledEllipticPrecision γ E D M)⁻¹ = ellipticEigenvectors E D M *
      Matrix.diagonal (fun k ↦ (γ * ellipticGSVDSingularValues E D M k) ^ 2) *
      (ellipticEigenvectors E D M)ᵀ :=
  rescaledEllipticPrecision_inv_eq_of_gsvd hγ hE hD_symm hD_unit hM
    (ellipticGSVD_inv_eq hE hD_symm hD_unit hM) (ellipticGSVDLeft_orthog hE hD_symm hD_unit hM)

/-- Canonical spectral decomposition of `rescaledEllipticPrecision γ E D M`. -/
theorem rescaledEllipticPrecision_spectral {γ : ℝ} (hγ : γ ≠ 0) (hE : E.PosDef)
    (hD_symm : D.IsSymm) (hD_unit : IsUnit D) (hM : M.PosDef) :
    rescaledEllipticPrecision γ E D M = ellipticEigenvectors E D M *
      Matrix.diagonal (fun k ↦ (γ * ellipticGSVDSingularValues E D M k)⁻¹ ^ 2) *
      (ellipticEigenvectors E D M)ᵀ :=
  rescaledEllipticPrecision_eq_of_gsvd hγ hE hD_symm hD_unit hM
    (ellipticGSVDSingularValues_pos hE hD_symm hD_unit hM)
    (ellipticGSVD_inv_eq hE hD_symm hD_unit hM) (ellipticGSVDLeft_orthog hE hD_symm hD_unit hM)
    (ellipticGSVDRight_orthog hE D M)

/-- Canonical spectral decomposition of `(α • rescaledEllipticPrecision γ E D M + lam • 1)⁻¹`. -/
theorem shiftedEllipticResolvent_spectral {α lam γ : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam)
    (hγ : γ ≠ 0) (hE : E.PosDef) (hD_symm : D.IsSymm) (hD_unit : IsUnit D) (hM : M.PosDef) :
    (α • rescaledEllipticPrecision γ E D M + lam • 1)⁻¹ = ellipticEigenvectors E D M *
      Matrix.diagonal (fun k ↦ (γ * ellipticGSVDSingularValues E D M k) ^ 2 /
        (α + lam * (γ * ellipticGSVDSingularValues E D M k) ^ 2)) *
      (ellipticEigenvectors E D M)ᵀ :=
  shiftedResolvent_eq_of_gsvd hα hlam hγ hE hD_symm hD_unit hM
    (ellipticGSVDSingularValues_pos hE hD_symm hD_unit hM)
    (ellipticGSVD_inv_eq hE hD_symm hD_unit hM) (ellipticGSVDLeft_orthog hE hD_symm hD_unit hM)
    (ellipticGSVDRight_orthog hE D M)

/-- Canonical spectral decomposition of `(α • L + lam • 1)⁻¹ * L⁻¹`. -/
theorem shiftedEllipticResolvent_mul_inv_spectral {α lam γ : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam)
    (hγ : γ ≠ 0) (hE : E.PosDef) (hD_symm : D.IsSymm) (hD_unit : IsUnit D) (hM : M.PosDef) :
    (α • rescaledEllipticPrecision γ E D M + lam • 1)⁻¹ *
      (rescaledEllipticPrecision γ E D M)⁻¹ = ellipticEigenvectors E D M *
        Matrix.diagonal (fun k ↦ (γ * ellipticGSVDSingularValues E D M k) ^ 4 /
          (α + lam * (γ * ellipticGSVDSingularValues E D M k) ^ 2)) *
        (ellipticEigenvectors E D M)ᵀ :=
  shiftedResolvent_mul_inv_eq_of_gsvd hα hlam hγ hE hD_symm hD_unit hM
    (ellipticGSVDSingularValues_pos hE hD_symm hD_unit hM)
    (ellipticGSVD_inv_eq hE hD_symm hD_unit hM) (ellipticGSVDLeft_orthog hE hD_symm hD_unit hM)
    (ellipticGSVDRight_orthog hE D M)
end PosDefElliptic
end WeightedGSVDAndResolvent

section TruncatedSpectralApproximation
variable {ιm : Type*}

/-- Truncated rank-`S` spectral approximation of the elliptic prior covariance `L⁻¹`. -/
noncomputable def truncatedEllipticCov (W : Matrix ιm ιm ℝ) (γ : ℝ) (σ : ιm → ℝ)
    (S : Finset ιm) : Matrix ιm ιm ℝ :=
  ∑ k ∈ S, (γ * σ k) ^ 2 • Matrix.vecMulVec (fun i ↦ W i k) (fun i ↦ W i k)
theorem truncatedEllipticCov_def (W : Matrix ιm ιm ℝ) (γ : ℝ) (σ : ιm → ℝ) (S : Finset ιm) :
    truncatedEllipticCov W γ σ S =
      ∑ k ∈ S, (γ * σ k) ^ 2 • Matrix.vecMulVec (fun i ↦ W i k) (fun i ↦ W i k) := by rfl
@[simp] theorem truncatedEllipticCov_apply (W : Matrix ιm ιm ℝ) (γ : ℝ) (σ : ιm → ℝ)
    (S : Finset ιm) (i j : ιm) :
    truncatedEllipticCov W γ σ S i j = ∑ k ∈ S, (γ * σ k) ^ 2 * (W i k * W j k) := by
  simp [truncatedEllipticCov_def, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Truncated rank-`S` spectral approximation of the shifted resolvent `(α • L + lam • 1)⁻¹`. -/
noncomputable def truncatedEllipticResolvent (W : Matrix ιm ιm ℝ) (α lam γ : ℝ) (σ : ιm → ℝ)
    (S : Finset ιm) : Matrix ιm ιm ℝ :=
  ∑ k ∈ S, ((γ * σ k) ^ 2 / (α + lam * (γ * σ k) ^ 2)) • Matrix.vecMulVec (W · k) (W · k)
theorem truncatedEllipticResolvent_def (W : Matrix ιm ιm ℝ) (α lam γ : ℝ) (σ : ιm → ℝ)
    (S : Finset ιm) : truncatedEllipticResolvent W α lam γ σ S = ∑ k ∈ S,
      ((γ * σ k) ^ 2 / (α + lam * (γ * σ k) ^ 2)) • Matrix.vecMulVec (W · k) (W · k) := by rfl
@[simp] theorem truncatedEllipticResolvent_apply (W : Matrix ιm ιm ℝ) (α lam γ : ℝ) (σ : ιm → ℝ)
    (S : Finset ιm) (i j : ιm) : truncatedEllipticResolvent W α lam γ σ S i j =
      ∑ k ∈ S, ((γ * σ k) ^ 2 / (α + lam * (γ * σ k) ^ 2)) * (W i k * W j k) := by
  simp [truncatedEllipticResolvent_def, Matrix.sum_apply, Matrix.vecMulVec_apply]

private theorem norm_sq_toLp_eq_dotProduct [Fintype ιm] (v : ιm → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

section TruncationError
variable [Fintype ιm] [DecidableEq ιm] {E D M : Matrix ιm ιm ℝ}

private theorem spectral_sub_sum_mulVec_eq (W : Matrix ιm ιm ℝ) (d : ιm → ℝ) (S : Finset ιm)
    (y : ιm → ℝ) : (W * Matrix.diagonal d * Wᵀ -
      ∑ k ∈ S, d k • Matrix.vecMulVec (fun i ↦ W i k) (fun i ↦ W i k)) *ᵥ y =
      W *ᵥ fun k ↦ if k ∈ Sᶜ then d k * (Wᵀ *ᵥ y) k else 0 := by
  have hsub : W * Matrix.diagonal d * Wᵀ -
      ∑ k ∈ S, d k • Matrix.vecMulVec (fun i ↦ W i k) (fun i ↦ W i k) =
      ∑ k ∈ Sᶜ, d k • Matrix.vecMulVec (fun i ↦ W i k) (fun i ↦ W i k) := by
    suffices hfull : W * Matrix.diagonal d * Wᵀ =
        ∑ k : ιm, d k • Matrix.vecMulVec (fun i ↦ W i k) (fun i ↦ W i k) by
      rw [hfull, ← Finset.sum_add_sum_compl S]; abel
    ext i j; simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.sum_apply,
      Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsub]; ext i
  have hlhs : ((∑ k ∈ Sᶜ, d k • Matrix.vecMulVec (fun r ↦ W r k) (fun s ↦ W s k)) *ᵥ y) i =
      ∑ k ∈ Sᶜ, W i k * (d k * (Wᵀ *ᵥ y) k) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul, Finset.sum_mul, Matrix.transpose_apply]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hrhs : (W *ᵥ fun k ↦ if k ∈ Sᶜ then d k * (Wᵀ *ᵥ y) k else 0) i =
      ∑ k ∈ Sᶜ, W i k * (d k * (Wᵀ *ᵥ y) k) := by
    simp only [Matrix.mulVec, dotProduct, mul_ite, mul_zero]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hlhs, hrhs]

private theorem norm_sq_spectral_truncation_eq {W : Matrix ιm ιm ℝ} (hWtW : Wᵀ * W = 1)
    (d : ιm → ℝ) (S : Finset ιm) (y : ιm → ℝ) : ‖WithLp.toLp 2 ((W * Matrix.diagonal d * Wᵀ -
      ∑ k ∈ S, d k • Matrix.vecMulVec (fun i ↦ W i k) (fun i ↦ W i k)) *ᵥ y)‖ ^ 2 =
      ∑ k ∈ Sᶜ, (d k) ^ 2 * ((Wᵀ *ᵥ y) k) ^ 2 := by
  let z : ιm → ℝ := fun k ↦ if k ∈ Sᶜ then d k * (Wᵀ *ᵥ y) k else 0
  rw [spectral_sub_sum_mulVec_eq, norm_sq_toLp_eq_dotProduct]
  have hz : W *ᵥ z = z ᵥ* Wᵀ := by
    simpa only [Matrix.transpose_transpose] using Matrix.mulVec_transpose Wᵀ z
  rw [Matrix.dotProduct_mulVec (W *ᵥ z) W z, hz, Matrix.vecMul_vecMul, hWtW, Matrix.vecMul_one]
  simp only [z, dotProduct, ite_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_ite_mem, Finset.univ_inter]
  exact Finset.sum_congr rfl fun k hk ↦ by simp only [hk, ↓reduceIte]; ring

private theorem norm_spectral_truncation_le {W : Matrix ιm ιm ℝ} (hWtW : Wᵀ * W = 1)
    {d : ιm → ℝ} {S : Finset ιm} {ε : ℝ} (hd_nonneg : ∀ k, k ∉ S → 0 ≤ d k) (hε : 0 ≤ ε)
    (hd_le : ∀ k, k ∉ S → d k ≤ ε) (y : ιm → ℝ) : ‖WithLp.toLp 2 ((W * Matrix.diagonal d * Wᵀ -
      ∑ k ∈ S, d k • Matrix.vecMulVec (fun i ↦ W i k) (fun i ↦ W i k)) *ᵥ y)‖ ≤
      ε * ‖WithLp.toLp 2 y‖ := by
  have hWWt : W * Wᵀ = 1 := mul_eq_one_comm_matrix hWtW
  have hparseval : ∑ k : ιm, ((Wᵀ *ᵥ y) k) ^ 2 = ‖WithLp.toLp 2 y‖ ^ 2 := by
    rw [norm_sq_toLp_eq_dotProduct]
    calc
      ∑ k : ιm, ((Wᵀ *ᵥ y) k) ^ 2 = (Wᵀ *ᵥ y) ⬝ᵥ (Wᵀ *ᵥ y) := by simp [dotProduct, sq]
      _ = y ⬝ᵥ y := by rw [Matrix.dotProduct_mulVec (Wᵀ *ᵥ y) Wᵀ y, Matrix.mulVec_transpose,
          Matrix.vecMul_vecMul, hWWt, Matrix.vecMul_one]
  refine le_of_sq_le_sq ?_ (mul_nonneg hε (norm_nonneg _))
  rw [norm_sq_spectral_truncation_eq hWtW]
  calc
    ∑ k ∈ Sᶜ, (d k) ^ 2 * ((Wᵀ *ᵥ y) k) ^ 2 ≤ ∑ k ∈ Sᶜ, ε ^ 2 * ((Wᵀ *ᵥ y) k) ^ 2 := by
      refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (hd_nonneg k (Finset.mem_compl.mp hk))
          (hd_le k (Finset.mem_compl.mp hk)) 2) (sq_nonneg _)
    _ ≤ ∑ k : ιm, ε ^ 2 * ((Wᵀ *ᵥ y) k) ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity
    _ = (ε * ‖WithLp.toLp 2 y‖) ^ 2 := by rw [← Finset.mul_sum, hparseval, mul_pow]

/-- Exact Parseval `L²`-error identity for `truncatedEllipticCov`. -/
theorem norm_sq_rescaledEllipticPrecision_inv_sub_truncated_eq {γ : ℝ} (hγ : γ ≠ 0)
    {U V : Matrix ιm ιm ℝ} {σ : ιm → ℝ} (hE : E.PosDef) (hD_symm : D.IsSymm)
    (hD_unit : IsUnit D) (hM : M.PosDef) (hD_inv : D⁻¹ = U * Matrix.diagonal σ * Vᵀ * E⁻¹)
    (hU : Uᵀ * M * U = 1) (hV : Vᵀ * E⁻¹ * V = 1) (S : Finset ιm) (y : ιm → ℝ) :
    ‖WithLp.toLp 2 (((rescaledEllipticPrecision γ E D M)⁻¹ -
        truncatedEllipticCov ((CFC.sqrt E)⁻¹ * V) γ σ S) *ᵥ y)‖ ^ 2 =
      ∑ k ∈ Sᶜ, (γ * σ k) ^ 4 * ((((CFC.sqrt E)⁻¹ * V)ᵀ *ᵥ y) k) ^ 2 := by
  rw [rescaledEllipticPrecision_inv_eq_of_gsvd hγ hE hD_symm hD_unit hM hD_inv hU,
    truncatedEllipticCov_def,
    norm_sq_spectral_truncation_eq (gsvd_orthog_transpose_mul_self hE hV)]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Euclidean `L²`-norm error bound for `truncatedEllipticCov` when discarded eigenvalues are at
most `ε ≥ 0`. -/
theorem norm_rescaledEllipticPrecision_inv_sub_truncated_le {γ ε : ℝ} (hγ : γ ≠ 0) (hε : 0 ≤ ε)
    {U V : Matrix ιm ιm ℝ} {σ : ιm → ℝ} (hE : E.PosDef) (hD_symm : D.IsSymm)
    (hD_unit : IsUnit D) (hM : M.PosDef) (hD_inv : D⁻¹ = U * Matrix.diagonal σ * Vᵀ * E⁻¹)
    (hU : Uᵀ * M * U = 1) (hV : Vᵀ * E⁻¹ * V = 1) {S : Finset ιm}
    (htail : ∀ k, k ∉ S → (γ * σ k) ^ 2 ≤ ε) (y : ιm → ℝ) :
    ‖WithLp.toLp 2 (((rescaledEllipticPrecision γ E D M)⁻¹ -
        truncatedEllipticCov ((CFC.sqrt E)⁻¹ * V) γ σ S) *ᵥ y)‖ ≤ ε * ‖WithLp.toLp 2 y‖ := by
  rw [rescaledEllipticPrecision_inv_eq_of_gsvd hγ hE hD_symm hD_unit hM hD_inv hU,
    truncatedEllipticCov_def]
  exact norm_spectral_truncation_le (gsvd_orthog_transpose_mul_self hE hV)
    (fun k _ ↦ sq_nonneg (γ * σ k)) hε htail y

/-- Sharp `Finset.sup'` Euclidean `L²`-norm error bound for `truncatedEllipticCov` on `Sᶜ`. -/
theorem norm_rescaledEllipticPrecision_inv_sub_truncated_le_sup' {γ : ℝ} (hγ : γ ≠ 0)
    {U V : Matrix ιm ιm ℝ} {σ : ιm → ℝ} (hE : E.PosDef) (hD_symm : D.IsSymm)
    (hD_unit : IsUnit D) (hM : M.PosDef) (hD_inv : D⁻¹ = U * Matrix.diagonal σ * Vᵀ * E⁻¹)
    (hU : Uᵀ * M * U = 1) (hV : Vᵀ * E⁻¹ * V = 1) {S : Finset ιm} (hSc : Sᶜ.Nonempty)
    (y : ιm → ℝ) :
    ‖WithLp.toLp 2 (((rescaledEllipticPrecision γ E D M)⁻¹ -
        truncatedEllipticCov ((CFC.sqrt E)⁻¹ * V) γ σ S) *ᵥ y)‖ ≤
      Sᶜ.sup' hSc (fun k ↦ (γ * σ k) ^ 2) * ‖WithLp.toLp 2 y‖ := by
  rcases hSc with ⟨k₀, hk₀⟩
  exact norm_rescaledEllipticPrecision_inv_sub_truncated_le hγ
    (le_trans (sq_nonneg _) (Finset.le_sup' (fun k ↦ (γ * σ k) ^ 2) hk₀)) hE hD_symm hD_unit hM
    hD_inv hU hV (fun _ hk ↦ Finset.le_sup' (fun r ↦ (γ * σ r) ^ 2) (Finset.mem_compl.mpr hk)) y

/-- Canonical Euclidean `L²`-norm error bound for `truncatedEllipticCov`. -/
theorem norm_rescaledEllipticPrecision_inv_sub_canonical_truncated_le {γ ε : ℝ} (hγ : γ ≠ 0)
    (hε : 0 ≤ ε) (hE : E.PosDef) (hD_symm : D.IsSymm) (hD_unit : IsUnit D) (hM : M.PosDef)
    {S : Finset ιm}
    (htail : ∀ k, k ∉ S → (γ * ellipticGSVDSingularValues E D M k) ^ 2 ≤ ε) (y : ιm → ℝ) :
    ‖WithLp.toLp 2 (((rescaledEllipticPrecision γ E D M)⁻¹ -
        truncatedEllipticCov (ellipticEigenvectors E D M) γ
          (ellipticGSVDSingularValues E D M) S) *ᵥ y)‖ ≤ ε * ‖WithLp.toLp 2 y‖ :=
  norm_rescaledEllipticPrecision_inv_sub_truncated_le hγ hε hE hD_symm hD_unit hM
    (ellipticGSVD_inv_eq hE hD_symm hD_unit hM) (ellipticGSVDLeft_orthog hE hD_symm hD_unit hM)
    (ellipticGSVDRight_orthog hE D M) htail y

/-- Euclidean `L²`-norm error bound for `truncatedEllipticResolvent`. -/
theorem norm_shiftedResolvent_sub_truncated_le {α lam γ ε : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam)
    (hγ : γ ≠ 0) (hε : 0 ≤ ε) {U V : Matrix ιm ιm ℝ} {σ : ιm → ℝ} (hE : E.PosDef)
    (hD_symm : D.IsSymm) (hD_unit : IsUnit D) (hM : M.PosDef) (hσ : ∀ k, 0 < σ k)
    (hD_inv : D⁻¹ = U * Matrix.diagonal σ * Vᵀ * E⁻¹) (hU : Uᵀ * M * U = 1)
    (hV : Vᵀ * E⁻¹ * V = 1) {S : Finset ιm}
    (htail : ∀ k, k ∉ S → (γ * σ k) ^ 2 / (α + lam * (γ * σ k) ^ 2) ≤ ε) (y : ιm → ℝ) :
    ‖WithLp.toLp 2 (((α • rescaledEllipticPrecision γ E D M + lam • 1)⁻¹ -
        truncatedEllipticResolvent ((CFC.sqrt E)⁻¹ * V) α lam γ σ S) *ᵥ y)‖ ≤
      ε * ‖WithLp.toLp 2 y‖ := by
  rw [shiftedResolvent_eq_of_gsvd hα hlam hγ hE hD_symm hD_unit hM hσ hD_inv hU hV,
    truncatedEllipticResolvent_def]
  exact norm_spectral_truncation_le (gsvd_orthog_transpose_mul_self hE hV)
    (fun _ _ ↦ by positivity) hε htail y

/-- Canonical Euclidean `L²`-norm error bound for `truncatedEllipticResolvent`. -/
theorem norm_shiftedResolvent_sub_canonical_truncated_le {α lam γ ε : ℝ} (hα : 0 < α)
    (hlam : 0 ≤ lam) (hγ : γ ≠ 0) (hε : 0 ≤ ε) (hE : E.PosDef) (hD_symm : D.IsSymm)
    (hD_unit : IsUnit D) (hM : M.PosDef) {S : Finset ιm}
    (htail : ∀ k, k ∉ S → (γ * ellipticGSVDSingularValues E D M k) ^ 2 /
      (α + lam * (γ * ellipticGSVDSingularValues E D M k) ^ 2) ≤ ε) (y : ιm → ℝ) :
    ‖WithLp.toLp 2 (((α • rescaledEllipticPrecision γ E D M + lam • 1)⁻¹ -
        truncatedEllipticResolvent (ellipticEigenvectors E D M) α lam γ
          (ellipticGSVDSingularValues E D M) S) *ᵥ y)‖ ≤ ε * ‖WithLp.toLp 2 y‖ :=
  norm_shiftedResolvent_sub_truncated_le hα hlam hγ hε hE hD_symm hD_unit hM
    (ellipticGSVDSingularValues_pos hE hD_symm hD_unit hM)
    (ellipticGSVD_inv_eq hE hD_symm hD_unit hM) (ellipticGSVDLeft_orthog hE hD_symm hD_unit hM)
    (ellipticGSVDRight_orthog hE D M) htail y
end TruncationError
end TruncatedSpectralApproximation

end Papers.arxiv_2210_09044

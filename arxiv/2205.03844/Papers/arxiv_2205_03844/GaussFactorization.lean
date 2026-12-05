module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir S. Gerdjikov, Georgi G. Grahovski,
   Alexander A. Stefanov, "Real Hamiltonian forms of affine Toda field theories: spectral
   aspects", arXiv:2205.03844 (v1), https://arxiv.org/abs/2205.03844, DOI:
   https://doi.org/10.1134/S0040577922080037. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_03844.CoxeterSpectral
public import TauCeti.LinearAlgebra.Matrix.LDU
public import Mathlib.LinearAlgebra.Matrix.IsDiag

import Mathlib.Tactic.Ring

/-!
# Gauss Factorization, Diagonal Minor Extraction, and `ℤ_h` Symmetry (`\label{eq:nu-gauss}`)

This module formalizes the triangular/diagonal Gauss factorization infrastructure for Section 4.2
and Section 5.1 of Gerdjikov, Grahovski, and Stefanov (`arXiv:2205.03844v1`):

1. **Unitriangular orderings and bridges to `TauCeti.LinearAlgebra.Matrix.LDU`**:
   `IsUnitUpperTriangularRel` and `IsUnitLowerTriangularRel` with respect to an injective index
   ordering `ord : Fin N → ℕ`, bridged to `Matrix.BlockUnitriangular` for closure under
   multiplication and inversion, unit determinant, and UDL/LDU uniqueness.
2. **Diagonal inverse and principal-minor extraction**: `isDiag_inv`,
   `det_toSquareBlockProp_isDiag`, and leading/trailing minor extraction
   (`diag_mul_eq_of_diag_unitUpper_mul_unitLower_eq` and
   `diag_mul_eq_of_diag_unitLower_mul_unitUpper_eq`) via `Matrix.det_toSquareBlockProp_blockLDU`.
3. **Ray-indexed Gauss factor data (`GaussFactorData`)**: `scatteringMatrix`, `sewingMatrix₀`,
   `sewingMatrix`, `gauss_sewing_identity`, `HasZhSymmetry`, and `ℤ_h`-propagation to even/odd
   rays (`\label{eq:Z_n-cons}`).

## Source correspondence

In `main.tex` (Sections 4.2 and 5.1):

* `\label{eq:nu-gauss}`: `IsUnitUpperTriangularRel`, `IsUnitLowerTriangularRel`,
  `eq_of_inv_unitUpper_mul_unitLower_eq`, `eq_of_inv_unitLower_mul_unitUpper_eq`,
  `diag_mul_eq_of_diag_unitUpper_mul_unitLower_eq`,
  `diag_mul_eq_of_diag_unitLower_mul_unitUpper_eq`, `GaussFactorData`, `gauss_sewing_identity`.
* `\label{eq:*-nu}`: `GaussFactorData.sewingMatrix₀`, `GaussFactorData.sewingMatrix`.
* `\label{eq:Z_n-cons}`: `GaussFactorData.HasZhSymmetry`,
  `zh_propagate_{S,T,D}{Plus,Minus}_{even,odd}`.
-/

public section

namespace Papers.arxiv_2205_03844

open Matrix BigOperators

/-! ### Unitriangular Orderings and `TauCeti.LinearAlgebra.Matrix.LDU` Bridges -/

/-- A matrix `M` is **upper unitriangular** with respect to an ordering `ord : Fin N → ℕ` if
`M i i = 1` for all `i` and `M i j = 0` whenever `ord j < ord i`. -/
def IsUnitUpperTriangularRel {N : ℕ} (ord : Fin N → ℕ)
    (M : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  (∀ i, M i i = 1) ∧ ∀ i j, ord j < ord i → M i j = 0

theorem isUnitUpperTriangularRel_def {N : ℕ} (ord : Fin N → ℕ) (M : Matrix (Fin N) (Fin N) ℂ) :
    IsUnitUpperTriangularRel ord M =
      ((∀ i, M i i = 1) ∧ ∀ i j, ord j < ord i → M i j = 0) := by rfl

theorem isUnitUpperTriangularRel_iff {N : ℕ} (ord : Fin N → ℕ) (M : Matrix (Fin N) (Fin N) ℂ) :
    IsUnitUpperTriangularRel ord M ↔
      (∀ i, M i i = 1) ∧ ∀ i j, ord j < ord i → M i j = 0 := by rfl

/-- A matrix `M` is **lower unitriangular** with respect to an ordering `ord : Fin N → ℕ` if
`M i i = 1` for all `i` and `M i j = 0` whenever `ord i < ord j`. -/
def IsUnitLowerTriangularRel {N : ℕ} (ord : Fin N → ℕ)
    (M : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  (∀ i, M i i = 1) ∧ ∀ i j, ord i < ord j → M i j = 0

theorem isUnitLowerTriangularRel_def {N : ℕ} (ord : Fin N → ℕ) (M : Matrix (Fin N) (Fin N) ℂ) :
    IsUnitLowerTriangularRel ord M =
      ((∀ i, M i i = 1) ∧ ∀ i j, ord i < ord j → M i j = 0) := by rfl

theorem isUnitLowerTriangularRel_iff {N : ℕ} (ord : Fin N → ℕ) (M : Matrix (Fin N) (Fin N) ℂ) :
    IsUnitLowerTriangularRel ord M ↔
      (∀ i, M i i = 1) ∧ ∀ i j, ord i < ord j → M i j = 0 := by rfl

theorem isUnitUpperTriangularRel_iff_blockUnitriangular {N : ℕ} {ord : Fin N → ℕ}
    (hord : Function.Injective ord) {M : Matrix (Fin N) (Fin N) ℂ} :
    IsUnitUpperTriangularRel ord M ↔ M.BlockUnitriangular ord := by
  rw [isUnitUpperTriangularRel_iff, Matrix.blockUnitriangular_iff]
  refine ⟨fun ⟨hd, hz⟩ ↦ ⟨fun i j hij ↦ hz i j hij, fun i j hij ↦ ?_⟩,
    fun ⟨hbt, hd⟩ ↦ ⟨fun i ↦ ?_, fun i j hij ↦ hbt hij⟩⟩
  · obtain rfl := hord hij; simpa using hd i
  · simpa using hd rfl

theorem isUnitLowerTriangularRel_iff_blockUnitriangular {N : ℕ} {ord : Fin N → ℕ}
    (hord : Function.Injective ord) {M : Matrix (Fin N) (Fin N) ℂ} :
    IsUnitLowerTriangularRel ord M ↔ M.BlockUnitriangular (OrderDual.toDual ∘ ord) := by
  rw [isUnitLowerTriangularRel_iff, Matrix.blockUnitriangular_iff]
  refine ⟨fun ⟨hd, hz⟩ ↦ ⟨fun i j hij ↦ hz i j (OrderDual.toDual_lt_toDual.mp hij),
      fun i j hij ↦ ?_⟩,
    fun ⟨hbt, hd⟩ ↦ ⟨fun i ↦ ?_, fun i j hij ↦ hbt (OrderDual.toDual_lt_toDual.mpr hij)⟩⟩
  · obtain rfl := hord (OrderDual.toDual.injective hij); simpa using hd i
  · simpa using hd rfl

theorem isUnitLowerTriangularRel_transpose_iff {N : ℕ} {ord : Fin N → ℕ}
    {M : Matrix (Fin N) (Fin N) ℂ} :
    IsUnitLowerTriangularRel ord M ↔ IsUnitUpperTriangularRel ord Mᵀ := by
  simp only [isUnitLowerTriangularRel_iff, isUnitUpperTriangularRel_iff, Matrix.transpose_apply]
  exact ⟨fun ⟨hd, hz⟩ ↦ ⟨hd, fun i j h ↦ hz j i h⟩, fun ⟨hd, hz⟩ ↦ ⟨hd, fun i j h ↦ hz j i h⟩⟩

/-- Product of upper unitriangular matrices is upper unitriangular. -/
theorem isUnitUpperTriangularRel_mul {N : ℕ} {ord : Fin N → ℕ}
    (hord : Function.Injective ord) {M₁ M₂ : Matrix (Fin N) (Fin N) ℂ}
    (h₁ : IsUnitUpperTriangularRel ord M₁) (h₂ : IsUnitUpperTriangularRel ord M₂) :
    IsUnitUpperTriangularRel ord (M₁ * M₂) :=
  (isUnitUpperTriangularRel_iff_blockUnitriangular hord).mpr
    (((isUnitUpperTriangularRel_iff_blockUnitriangular hord).mp h₁).mul
      ((isUnitUpperTriangularRel_iff_blockUnitriangular hord).mp h₂))

/-- Product of lower unitriangular matrices is lower unitriangular. -/
theorem isUnitLowerTriangularRel_mul {N : ℕ} {ord : Fin N → ℕ}
    (hord : Function.Injective ord) {M₁ M₂ : Matrix (Fin N) (Fin N) ℂ}
    (h₁ : IsUnitLowerTriangularRel ord M₁) (h₂ : IsUnitLowerTriangularRel ord M₂) :
    IsUnitLowerTriangularRel ord (M₁ * M₂) :=
  (isUnitLowerTriangularRel_iff_blockUnitriangular hord).mpr
    (((isUnitLowerTriangularRel_iff_blockUnitriangular hord).mp h₁).mul
      ((isUnitLowerTriangularRel_iff_blockUnitriangular hord).mp h₂))

/-- Inverse of an upper unitriangular matrix is upper unitriangular. -/
theorem isUnitUpperTriangularRel_inv {N : ℕ} {ord : Fin N → ℕ}
    (hord : Function.Injective ord) {M : Matrix (Fin N) (Fin N) ℂ}
    (hM : IsUnitUpperTriangularRel ord M) : IsUnitUpperTriangularRel ord M⁻¹ :=
  (isUnitUpperTriangularRel_iff_blockUnitriangular hord).mpr
    ((isUnitUpperTriangularRel_iff_blockUnitriangular hord).mp hM).inv

/-- Inverse of a lower unitriangular matrix is lower unitriangular. -/
theorem isUnitLowerTriangularRel_inv {N : ℕ} {ord : Fin N → ℕ}
    (hord : Function.Injective ord) {M : Matrix (Fin N) (Fin N) ℂ}
    (hM : IsUnitLowerTriangularRel ord M) : IsUnitLowerTriangularRel ord M⁻¹ :=
  (isUnitLowerTriangularRel_iff_blockUnitriangular hord).mpr
    ((isUnitLowerTriangularRel_iff_blockUnitriangular hord).mp hM).inv

/-- Determinant of an upper unitriangular matrix equals `1`. -/
theorem isUnitUpperTriangularRel_det_eq_one {N : ℕ} {ord : Fin N → ℕ}
    (hord : Function.Injective ord) {M : Matrix (Fin N) (Fin N) ℂ}
    (hM : IsUnitUpperTriangularRel ord M) : M.det = 1 :=
  ((isUnitUpperTriangularRel_iff_blockUnitriangular hord).mp hM).det_eq_one

/-- Determinant of a lower unitriangular matrix equals `1`. -/
theorem isUnitLowerTriangularRel_det_eq_one {N : ℕ} {ord : Fin N → ℕ}
    (hord : Function.Injective ord) {M : Matrix (Fin N) (Fin N) ℂ}
    (hM : IsUnitLowerTriangularRel ord M) : M.det = 1 :=
  ((isUnitLowerTriangularRel_iff_blockUnitriangular hord).mp hM).det_eq_one

/-- A matrix that is both upper and lower unitriangular equals `1`. -/
theorem eq_one_of_isUnitUpper_of_isUnitLower {N : ℕ} {ord : Fin N → ℕ}
    (hord : Function.Injective ord) {M : Matrix (Fin N) (Fin N) ℂ}
    (hu : IsUnitUpperTriangularRel ord M) (hl : IsUnitLowerTriangularRel ord M) : M = 1 := by
  rw [isUnitUpperTriangularRel_iff] at hu; rw [isUnitLowerTriangularRel_iff] at hl
  ext i j; rcases lt_trichotomy (ord i) (ord j) with hlt | heq | hgt
  · have hne : i ≠ j := fun h ↦ by subst h; exact lt_irrefl _ hlt
    simp [hl.2 i j hlt, hne]
  · obtain rfl := hord heq; simp [hu.1 i]
  · have hne : i ≠ j := fun h ↦ by subst h; exact lt_irrefl _ hgt
    simp [hu.2 i j hgt, hne]

/-- **UDL uniqueness:** if `U₁⁻¹ * L₁ = U₂⁻¹ * L₂` with `U₁, U₂` upper unitriangular and `L₁, L₂`
lower unitriangular, then `U₁ = U₂` and `L₁ = L₂`. -/
theorem eq_of_inv_unitUpper_mul_unitLower_eq {N : ℕ} {ord : Fin N → ℕ}
    (hord : Function.Injective ord) {U₁ U₂ L₁ L₂ : Matrix (Fin N) (Fin N) ℂ}
    (hU₁ : IsUnitUpperTriangularRel ord U₁) (hU₂ : IsUnitUpperTriangularRel ord U₂)
    (hL₁ : IsUnitLowerTriangularRel ord L₁) (hL₂ : IsUnitLowerTriangularRel ord L₂)
    (heq : U₁⁻¹ * L₁ = U₂⁻¹ * L₂) : U₁ = U₂ ∧ L₁ = L₂ := by
  have hU₁d := ((isUnitUpperTriangularRel_iff_blockUnitriangular hord).mp hU₁).isUnit_det
  have hU₂d := ((isUnitUpperTriangularRel_iff_blockUnitriangular hord).mp hU₂).isUnit_det
  have hL₁d := ((isUnitLowerTriangularRel_iff_blockUnitriangular hord).mp hL₁).isUnit_det
  have hcross : U₂ * U₁⁻¹ = L₂ * L₁⁻¹ := by
    calc U₂ * U₁⁻¹ = U₂ * (U₁⁻¹ * (L₁ * L₁⁻¹)) := by
          rw [Matrix.mul_nonsing_inv _ hL₁d, Matrix.mul_one]
      _ = U₂ * ((U₂⁻¹ * L₂) * L₁⁻¹) := by rw [← Matrix.mul_assoc U₁⁻¹, heq]
      _ = L₂ * L₁⁻¹ := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc U₂, Matrix.mul_nonsing_inv _ hU₂d, Matrix.one_mul]
  have h1 : U₂ * U₁⁻¹ = 1 := eq_one_of_isUnitUpper_of_isUnitLower hord
    (isUnitUpperTriangularRel_mul hord hU₂ (isUnitUpperTriangularRel_inv hord hU₁))
    (hcross ▸ isUnitLowerTriangularRel_mul hord hL₂ (isUnitLowerTriangularRel_inv hord hL₁))
  have h2 : L₂ * L₁⁻¹ = 1 := hcross.symm.trans h1
  exact ⟨by rw [← Matrix.one_mul U₁, ← h1, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hU₁d,
      Matrix.mul_one],
    by rw [← Matrix.one_mul L₁, ← h2, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hL₁d,
      Matrix.mul_one]⟩

/-- **LDU uniqueness:** if `L₁⁻¹ * U₁ = L₂⁻¹ * U₂` with `L₁, L₂` lower unitriangular and `U₁, U₂`
upper unitriangular, then `L₁ = L₂` and `U₁ = U₂`. -/
theorem eq_of_inv_unitLower_mul_unitUpper_eq {N : ℕ} {ord : Fin N → ℕ}
    (hord : Function.Injective ord) {L₁ L₂ U₁ U₂ : Matrix (Fin N) (Fin N) ℂ}
    (hL₁ : IsUnitLowerTriangularRel ord L₁) (hL₂ : IsUnitLowerTriangularRel ord L₂)
    (hU₁ : IsUnitUpperTriangularRel ord U₁) (hU₂ : IsUnitUpperTriangularRel ord U₂)
    (heq : L₁⁻¹ * U₁ = L₂⁻¹ * U₂) : L₁ = L₂ ∧ U₁ = U₂ := by
  have hL₁d := ((isUnitLowerTriangularRel_iff_blockUnitriangular hord).mp hL₁).isUnit_det
  have hL₂d := ((isUnitLowerTriangularRel_iff_blockUnitriangular hord).mp hL₂).isUnit_det
  have hU₁d := ((isUnitUpperTriangularRel_iff_blockUnitriangular hord).mp hU₁).isUnit_det
  have hcross : L₂ * L₁⁻¹ = U₂ * U₁⁻¹ := by
    calc L₂ * L₁⁻¹ = L₂ * (L₁⁻¹ * (U₁ * U₁⁻¹)) := by
          rw [Matrix.mul_nonsing_inv _ hU₁d, Matrix.mul_one]
      _ = L₂ * ((L₂⁻¹ * U₂) * U₁⁻¹) := by rw [← Matrix.mul_assoc L₁⁻¹, heq]
      _ = U₂ * U₁⁻¹ := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc L₂, Matrix.mul_nonsing_inv _ hL₂d, Matrix.one_mul]
  have h1 : L₂ * L₁⁻¹ = 1 := eq_one_of_isUnitUpper_of_isUnitLower hord
    (hcross ▸ isUnitUpperTriangularRel_mul hord hU₂ (isUnitUpperTriangularRel_inv hord hU₁))
    (isUnitLowerTriangularRel_mul hord hL₂ (isUnitLowerTriangularRel_inv hord hL₁))
  have h2 : U₂ * U₁⁻¹ = 1 := hcross.symm.trans h1
  exact ⟨by rw [← Matrix.one_mul L₁, ← h1, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hL₁d,
      Matrix.mul_one],
    by rw [← Matrix.one_mul U₁, ← h2, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hU₁d,
      Matrix.mul_one]⟩

/-! ### Diagonal Matrix Inverses and Principal-Minor Extraction -/

/-- Every diagonal entry of an invertible diagonal matrix is nonzero. -/
theorem isDiag_diag_ne_zero_of_isUnit {N : ℕ} {D : Matrix (Fin N) (Fin N) ℂ}
    (hD : D.IsDiag) (hDu : IsUnit D) (i : Fin N) : D i i ≠ 0 := by
  have hdet : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).mp hDu
  have hprod : D.det = ∏ j : Fin N, D j j := by
    conv_lhs => rw [← hD.diagonal_diag, Matrix.det_diagonal]
    rfl
  rw [hprod] at hdet
  exact Finset.prod_ne_zero_iff.mp hdet.ne_zero i (Finset.mem_univ i)

private lemma isDiag_inv_eq_diagonal {N : ℕ} {D : Matrix (Fin N) (Fin N) ℂ}
    (hD : D.IsDiag) (hDu : IsUnit D) : D⁻¹ = Matrix.diagonal fun i ↦ (D i i)⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [← hD.diagonal_diag, Matrix.diagonal_mul_diagonal]
  ext i j; by_cases hij : i = j
  · subst hij; simp [isDiag_diag_ne_zero_of_isUnit hD hDu]
  · simp [hij]

/-- The inverse of a diagonal matrix is diagonal. -/
theorem isDiag_inv {N : ℕ} {D : Matrix (Fin N) (Fin N) ℂ} (hD : D.IsDiag) : D⁻¹.IsDiag := by
  by_cases hDu : IsUnit D
  · rw [isDiag_inv_eq_diagonal hD hDu]; exact Matrix.isDiag_diagonal _
  · have hdet : D.det = 0 := by
      rw [Matrix.isUnit_iff_isUnit_det] at hDu; simpa [isUnit_iff_ne_zero] using hDu
    rw [Matrix.inv_def, hdet, Ring.inverse_zero, zero_smul]; exact Matrix.isDiag_zero

/-- Every diagonal entry of the inverse of an invertible diagonal matrix is nonzero. -/
theorem isDiag_inv_entry_ne_zero {N : ℕ} {D : Matrix (Fin N) (Fin N) ℂ}
    (hD : D.IsDiag) (hDu : IsUnit D) (i : Fin N) : D⁻¹ i i ≠ 0 := by
  rw [isDiag_inv_eq_diagonal hD hDu, Matrix.diagonal_apply_eq]
  exact inv_ne_zero (isDiag_diag_ne_zero_of_isUnit hD hDu i)

/-- The product of two diagonal matrices is diagonal. -/
theorem isDiag_mul {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsDiag) (hB : B.IsDiag) : (A * B).IsDiag := by
  rw [← hA.diagonal_diag, ← hB.diagonal_diag, Matrix.diagonal_mul_diagonal]
  exact Matrix.isDiag_diagonal _

private lemma isDiag_mul_apply {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsDiag) (i : Fin N) : (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i (fun k _ hki ↦ by simp [hA hki.symm]) (by simp)]

/-- Determinant of a square principal block of a diagonal matrix equals the product of its
selected diagonal entries. -/
theorem det_toSquareBlockProp_isDiag {N : ℕ} {D : Matrix (Fin N) (Fin N) ℂ}
    (hD : D.IsDiag) (p : Fin N → Prop) [DecidablePred p] :
    (D.toSquareBlockProp p).det = ∏ i ∈ Finset.univ.filter p, D i i := by
  have hsub : (D.toSquareBlockProp p).IsDiag := hD.submatrix Subtype.val_injective
  rw [← hsub.diagonal_diag, Matrix.det_diagonal]
  simp only [Matrix.diag_apply, Matrix.toSquareBlockProp_def, Matrix.of_apply]
  exact (Finset.prod_subtype (Finset.univ.filter p) (by simp) fun i ↦ D i i).symm

theorem toSquareBlockProp_mul_left_of_isDiag {N : ℕ} {D M : Matrix (Fin N) (Fin N) ℂ}
    (hD : D.IsDiag) (p : Fin N → Prop) [DecidablePred p] :
    (D * M).toSquareBlockProp p = D.toSquareBlockProp p * M.toSquareBlockProp p := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  simp only [Matrix.toSquareBlockProp_def, Matrix.of_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [hD hki.symm]) (by simp)]
  symm
  rw [Finset.sum_eq_single (⟨i, hi⟩ : {k // p k})]
  · intro b _ hne
    simp [hD (fun h ↦ hne (Subtype.ext h.symm))]
  · simp

theorem toSquareBlockProp_mul_right_of_isDiag {N : ℕ} {D M : Matrix (Fin N) (Fin N) ℂ}
    (hD : D.IsDiag) (p : Fin N → Prop) [DecidablePred p] :
    (M * D).toSquareBlockProp p = M.toSquareBlockProp p * D.toSquareBlockProp p := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  simp only [Matrix.toSquareBlockProp_def, Matrix.of_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hD hkj]) (by simp)]
  symm
  rw [Finset.sum_eq_single (⟨j, hj⟩ : {k // p k})]
  · intro b _ hne
    simp [hD (fun h ↦ hne (Subtype.ext h))]
  · simp

private lemma prod_filter_diag_mul_eq_of_det_one {N : ℕ}
    {D_L₁ D_R₁ D_L₂ D_R₂ M₁ M₂ : Matrix (Fin N) (Fin N) ℂ}
    (hDL₁ : D_L₁.IsDiag) (hDR₁ : D_R₁.IsDiag) (hDL₂ : D_L₂.IsDiag) (hDR₂ : D_R₂.IsDiag)
    (heq : D_L₁ * M₁ * D_R₁ = D_L₂ * M₂ * D_R₂)
    (p : Fin N → Prop) [DecidablePred p]
    (hm₁ : (M₁.toSquareBlockProp p).det = 1) (hm₂ : (M₂.toSquareBlockProp p).det = 1) :
    ∏ i ∈ Finset.univ.filter p, (D_L₁ * D_R₁) i i =
      ∏ i ∈ Finset.univ.filter p, (D_L₂ * D_R₂) i i := by
  have hdet := congrArg (fun X : Matrix (Fin N) (Fin N) ℂ ↦ (X.toSquareBlockProp p).det) heq
  rw [toSquareBlockProp_mul_right_of_isDiag hDR₁, toSquareBlockProp_mul_left_of_isDiag hDL₁,
    toSquareBlockProp_mul_right_of_isDiag hDR₂, toSquareBlockProp_mul_left_of_isDiag hDL₂,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, hm₁, hm₂, mul_one, mul_one,
    det_toSquareBlockProp_isDiag hDL₁, det_toSquareBlockProp_isDiag hDR₁,
    det_toSquareBlockProp_isDiag hDL₂, det_toSquareBlockProp_isDiag hDR₂,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib] at hdet
  simpa only [← isDiag_mul_apply hDL₁, ← isDiag_mul_apply hDL₂] using hdet

private lemma diag_mul_eq_of_insert_prod_eq {N : ℕ}
    {D_L₁ D_R₁ D_L₂ D_R₂ : Matrix (Fin N) (Fin N) ℂ}
    (hDL₁ : D_L₁.IsDiag) (hDR₁ : D_R₁.IsDiag) (hDL₂ : D_L₂.IsDiag) (hDR₂ : D_R₂.IsDiag)
    (hDL₁u : IsUnit D_L₁) (hDR₁u : IsUnit D_R₁)
    (h : ∀ i₀ : Fin N, ∃ s : Finset (Fin N), i₀ ∉ s ∧
      (∏ i ∈ insert i₀ s, (D_L₁ * D_R₁) i i = ∏ i ∈ insert i₀ s, (D_L₂ * D_R₂) i i) ∧
      (∏ i ∈ s, (D_L₁ * D_R₁) i i = ∏ i ∈ s, (D_L₂ * D_R₂) i i)) :
    D_L₁ * D_R₁ = D_L₂ * D_R₂ := by
  have hdiag₁ : (D_L₁ * D_R₁).IsDiag := isDiag_mul hDL₁ hDR₁
  have hdiag₂ : (D_L₂ * D_R₂).IsDiag := isDiag_mul hDL₂ hDR₂
  ext i₀ j₀; by_cases hij : i₀ = j₀
  · subst hij; obtain ⟨s, hi₀, hins, hs⟩ := h i₀
    rw [Finset.prod_insert hi₀, Finset.prod_insert hi₀, ← hs] at hins
    have hne : (∏ i ∈ s, (D_L₁ * D_R₁) i i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦
        isDiag_diag_ne_zero_of_isUnit hdiag₁ (hDL₁u.mul hDR₁u) i
    exact mul_right_cancel₀ hne hins
  · rw [hdiag₁ hij, hdiag₂ hij]

/-- **Trailing principal minor extraction for `D_L * U * L * D_R`:** if `D_L₁, D_R₁, D_L₂, D_R₂`
are diagonal (`D_L₁, D_R₁` invertible), `U₁, U₂` are upper unitriangular and `L₁, L₂` are lower
unitriangular for `ord`, and `D_L₁ * U₁ * L₁ * D_R₁ = D_L₂ * U₂ * L₂ * D_R₂`, then
`D_L₁ * D_R₁ = D_L₂ * D_R₂`. -/
theorem diag_mul_eq_of_diag_unitUpper_mul_unitLower_eq {N : ℕ} {ord : Fin N → ℕ}
    (hord : Function.Injective ord) {D_L₁ D_R₁ D_L₂ D_R₂ U₁ U₂ L₁ L₂ : Matrix (Fin N) (Fin N) ℂ}
    (hDL₁ : D_L₁.IsDiag) (hDR₁ : D_R₁.IsDiag) (hDL₂ : D_L₂.IsDiag) (hDR₂ : D_R₂.IsDiag)
    (hDL₁u : IsUnit D_L₁) (hDR₁u : IsUnit D_R₁)
    (hU₁ : IsUnitUpperTriangularRel ord U₁) (hU₂ : IsUnitUpperTriangularRel ord U₂)
    (hL₁ : IsUnitLowerTriangularRel ord L₁) (hL₂ : IsUnitLowerTriangularRel ord L₂)
    (heq : D_L₁ * U₁ * L₁ * D_R₁ = D_L₂ * U₂ * L₂ * D_R₂) :
    D_L₁ * D_R₁ = D_L₂ * D_R₂ := by
  have heq' : D_L₁ * (U₁ * L₁) * D_R₁ = D_L₂ * (U₂ * L₂) * D_R₂ := by
    simpa only [Matrix.mul_assoc] using heq
  have hdet_trail : ∀ (k : ℕ) {U L : Matrix (Fin N) (Fin N) ℂ},
      IsUnitUpperTriangularRel ord U → IsUnitLowerTriangularRel ord L →
      ((U * L).toSquareBlockProp fun i ↦ k ≤ ord i).det = 1 := by
    intro k U L hU hL
    have hp : ∀ ⦃i j : Fin N⦄, (OrderDual.toDual ∘ ord) j ≤ (OrderDual.toDual ∘ ord) i →
        k ≤ ord i → k ≤ ord j := fun i j hij hki ↦ hki.trans (OrderDual.toDual_le_toDual.mp hij)
    have hUL := Matrix.det_toSquareBlockProp_blockLDU (b := OrderDual.toDual ∘ ord)
      (L := U) (D := (1 : Matrix (Fin N) (Fin N) ℂ)) (U := L)
      ((isUnitUpperTriangularRel_iff_blockUnitriangular hord).mp hU)
      ((isUnitLowerTriangularRel_iff_blockUnitriangular hord).mp hL) hp
    rw [Matrix.mul_one, det_toSquareBlockProp_isDiag Matrix.isDiag_one] at hUL
    simpa using hUL
  refine diag_mul_eq_of_insert_prod_eq hDL₁ hDR₁ hDL₂ hDR₂ hDL₁u hDR₁u fun i₀ ↦ ?_
  refine ⟨Finset.univ.filter fun i ↦ ord i₀ + 1 ≤ ord i, by simp, ?_,
    prod_filter_diag_mul_eq_of_det_one hDL₁ hDR₁ hDL₂ hDR₂ heq' _
      (hdet_trail _ hU₁ hL₁) (hdet_trail _ hU₂ hL₂)⟩
  have hsplit : Finset.univ.filter (fun i ↦ ord i₀ ≤ ord i) =
      insert i₀ (Finset.univ.filter fun i ↦ ord i₀ + 1 ≤ ord i) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ (eq_or_lt_of_le h).imp (fun e ↦ hord e.symm) id,
      fun h ↦ h.elim (fun e ↦ e ▸ le_rfl) Nat.le_of_succ_le⟩
  rw [← hsplit]
  exact prod_filter_diag_mul_eq_of_det_one hDL₁ hDR₁ hDL₂ hDR₂ heq' _
    (hdet_trail _ hU₁ hL₁) (hdet_trail _ hU₂ hL₂)

/-- **Leading principal minor extraction for `D_L * L * U * D_R`:** if `D_L₁, D_R₁, D_L₂, D_R₂`
are diagonal (`D_L₁, D_R₁` invertible), `L₁, L₂` are lower unitriangular and `U₁, U₂` are upper
unitriangular for `ord`, and `D_L₁ * L₁ * U₁ * D_R₁ = D_L₂ * L₂ * U₂ * D_R₂`, then
`D_L₁ * D_R₁ = D_L₂ * D_R₂`. -/
theorem diag_mul_eq_of_diag_unitLower_mul_unitUpper_eq {N : ℕ} {ord : Fin N → ℕ}
    (hord : Function.Injective ord) {D_L₁ D_R₁ D_L₂ D_R₂ L₁ L₂ U₁ U₂ : Matrix (Fin N) (Fin N) ℂ}
    (hDL₁ : D_L₁.IsDiag) (hDR₁ : D_R₁.IsDiag) (hDL₂ : D_L₂.IsDiag) (hDR₂ : D_R₂.IsDiag)
    (hDL₁u : IsUnit D_L₁) (hDR₁u : IsUnit D_R₁)
    (hL₁ : IsUnitLowerTriangularRel ord L₁) (hL₂ : IsUnitLowerTriangularRel ord L₂)
    (hU₁ : IsUnitUpperTriangularRel ord U₁) (hU₂ : IsUnitUpperTriangularRel ord U₂)
    (heq : D_L₁ * L₁ * U₁ * D_R₁ = D_L₂ * L₂ * U₂ * D_R₂) :
    D_L₁ * D_R₁ = D_L₂ * D_R₂ := by
  have heq' : D_L₁ * (L₁ * U₁) * D_R₁ = D_L₂ * (L₂ * U₂) * D_R₂ := by
    simpa only [Matrix.mul_assoc] using heq
  have hdet_lead : ∀ {p : Fin N → Prop} [DecidablePred p] {L U : Matrix (Fin N) (Fin N) ℂ},
      (∀ ⦃i j : Fin N⦄, ord j ≤ ord i → p i → p j) →
      IsUnitLowerTriangularRel ord L → IsUnitUpperTriangularRel ord U →
      ((L * U).toSquareBlockProp p).det = 1 := by
    intro p _ L U hp hL hU
    have hLU := Matrix.det_toSquareBlockProp_blockLDU (b := ord)
      (L := L) (D := (1 : Matrix (Fin N) (Fin N) ℂ)) (U := U)
      ((isUnitLowerTriangularRel_iff_blockUnitriangular hord).mp hL)
      ((isUnitUpperTriangularRel_iff_blockUnitriangular hord).mp hU) hp
    rw [Matrix.mul_one, det_toSquareBlockProp_isDiag Matrix.isDiag_one] at hLU
    simpa using hLU
  refine diag_mul_eq_of_insert_prod_eq hDL₁ hDR₁ hDL₂ hDR₂ hDL₁u hDR₁u fun i₀ ↦ ?_
  have hlt : ∀ ⦃i j : Fin N⦄, ord j ≤ ord i → ord i < ord i₀ → ord j < ord i₀ :=
    fun _ _ hij hi ↦ lt_of_le_of_lt hij hi
  have hle : ∀ ⦃i j : Fin N⦄, ord j ≤ ord i → ord i ≤ ord i₀ → ord j ≤ ord i₀ :=
    fun _ _ hij hi ↦ hij.trans hi
  refine ⟨Finset.univ.filter fun i ↦ ord i < ord i₀, by simp, ?_,
    prod_filter_diag_mul_eq_of_det_one hDL₁ hDR₁ hDL₂ hDR₂ heq' _
      (hdet_lead hlt hL₁ hU₁) (hdet_lead hlt hL₂ hU₂)⟩
  have hsplit : Finset.univ.filter (fun i ↦ ord i ≤ ord i₀) =
      insert i₀ (Finset.univ.filter fun i ↦ ord i < ord i₀) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ (eq_or_lt_of_le h).imp (fun e ↦ hord e) id,
      fun h ↦ h.elim (fun e ↦ e ▸ le_rfl) le_of_lt⟩
  rw [← hsplit]
  exact prod_filter_diag_mul_eq_of_det_one hDL₁ hDR₁ hDL₂ hDR₂ heq' _
    (hdet_lead hle hL₁ hU₁) (hdet_lead hle hL₂ hU₂)

/-! ### Ray-Indexed Gauss Factor Data and `ℤ_h` Symmetry -/

/-- The ray-indexed Gauss factors `S_ν^±(λ), T_ν^±(λ), D_ν^±(λ)` of the scattering matrix
`T_ν(λ)` (`\label{eq:nu-gauss}`, `\label{eq:Z_n-cons}`), with diagonal `D_ν^±(λ)`. -/
structure GaussFactorData (N h : ℕ) where
  /-- Upper triangular factors `S_ν^+(λ)` from the `x → -∞` asymptotics. -/
  SPlus : ℕ → ℂ → Matrix (Fin N) (Fin N) ℂ
  /-- Lower triangular factors `S_ν^-(λ)` from the `x → -∞` asymptotics. -/
  SMinus : ℕ → ℂ → Matrix (Fin N) (Fin N) ℂ
  /-- Upper triangular factors `T_ν^+(λ)` from the `x → +∞` asymptotics. -/
  TPlus : ℕ → ℂ → Matrix (Fin N) (Fin N) ℂ
  /-- Lower triangular factors `T_ν^-(λ)` from the `x → +∞` asymptotics. -/
  TMinus : ℕ → ℂ → Matrix (Fin N) (Fin N) ℂ
  /-- Plus diagonal factors `D_ν^+(λ)` encoding integrals of motion. -/
  DPlus : ℕ → ℂ → Matrix (Fin N) (Fin N) ℂ
  /-- Minus diagonal factors `D_ν^-(λ)` encoding integrals of motion. -/
  DMinus : ℕ → ℂ → Matrix (Fin N) (Fin N) ℂ
  /-- Invertibility of `S_ν^+(λ)`. -/
  isUnit_SPlus : ∀ ν lam, IsUnit (SPlus ν lam)
  /-- Invertibility of `S_ν^-(λ)`. -/
  isUnit_SMinus : ∀ ν lam, IsUnit (SMinus ν lam)
  /-- Invertibility of `T_ν^+(λ)`. -/
  isUnit_TPlus : ∀ ν lam, IsUnit (TPlus ν lam)
  /-- Invertibility of `T_ν^-(λ)`. -/
  isUnit_TMinus : ∀ ν lam, IsUnit (TMinus ν lam)
  /-- Invertibility of `D_ν^+(λ)`. -/
  isUnit_DPlus : ∀ ν lam, IsUnit (DPlus ν lam)
  /-- Invertibility of `D_ν^-(λ)`. -/
  isUnit_DMinus : ∀ ν lam, IsUnit (DMinus ν lam)
  /-- Diagonality of `D_ν^+(λ)`. -/
  isDiag_DPlus : ∀ ν lam, (DPlus ν lam).IsDiag
  /-- Diagonality of `D_ν^-(λ)`. -/
  isDiag_DMinus : ∀ ν lam, (DMinus ν lam).IsDiag
  /-- Equality of the two Gauss factorizations of `T_ν(λ)` (`\label{eq:nu-gauss}`). -/
  gauss_factor_eq : ∀ ν lam,
    TMinus ν lam * DPlus ν lam * (SPlus ν lam)⁻¹ =
      TPlus ν lam * DMinus ν lam * (SMinus ν lam)⁻¹

namespace GaussFactorData

variable {N h : ℕ} (G : GaussFactorData N h)

/-- The scattering matrix `T_ν(λ) = T_ν^-(λ) D_ν^+(λ) (S_ν^+(λ))⁻¹` (`\label{eq:nu-gauss}`). -/
noncomputable def scatteringMatrix (ν : ℕ) (lam : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  G.TMinus ν lam * G.DPlus ν lam * (G.SPlus ν lam)⁻¹

theorem scatteringMatrix_def (ν : ℕ) (lam : ℂ) :
    G.scatteringMatrix ν lam = G.TMinus ν lam * G.DPlus ν lam * (G.SPlus ν lam)⁻¹ := by rfl

/-- The `t = 0` sewing matrix `G_{0,ν}(λ) = (S_ν^-(λ))⁻¹ S_ν^+(λ)` (`\label{eq:*-nu}`). -/
noncomputable def sewingMatrix₀ (ν : ℕ) (lam : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  (G.SMinus ν lam)⁻¹ * G.SPlus ν lam

theorem sewingMatrix₀_def (ν : ℕ) (lam : ℂ) :
    G.sewingMatrix₀ ν lam = (G.SMinus ν lam)⁻¹ * G.SPlus ν lam := by rfl

/-- The `(x, t)`-evolved sewing matrix `G_ν(x, t, λ)` (`\label{eq:*-nu}`). -/
noncomputable def sewingMatrix (Jtilde Itilde : Matrix (Fin N) (Fin N) ℂ)
    (x t : ℝ) (ν : ℕ) (lam : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  NormedSpace.exp (lam • ((x : ℂ) • Jtilde) - lam⁻¹ • ((t : ℂ) • Itilde)) *
    G.sewingMatrix₀ ν lam *
    NormedSpace.exp (-(lam • ((x : ℂ) • Jtilde) - lam⁻¹ • ((t : ℂ) • Itilde)))

theorem sewingMatrix_def (Jtilde Itilde : Matrix (Fin N) (Fin N) ℂ)
    (x t : ℝ) (ν : ℕ) (lam : ℂ) :
    G.sewingMatrix Jtilde Itilde x t ν lam =
      NormedSpace.exp (lam • ((x : ℂ) • Jtilde) - lam⁻¹ • ((t : ℂ) • Itilde)) *
        G.sewingMatrix₀ ν lam *
        NormedSpace.exp (-(lam • ((x : ℂ) • Jtilde) - lam⁻¹ • ((t : ℂ) • Itilde))) := by rfl

/-- **Gauss sewing identity (`\label{eq:nu-gauss}`):**
`(S_ν^-)⁻¹ S_ν^+ = (D_ν^-)⁻¹ (T_ν^+)⁻¹ T_ν^- D_ν^+`. -/
theorem gauss_sewing_identity (ν : ℕ) (lam : ℂ) :
    G.sewingMatrix₀ ν lam =
      (G.DMinus ν lam)⁻¹ * (G.TPlus ν lam)⁻¹ * G.TMinus ν lam * G.DPlus ν lam := by
  have h := G.gauss_factor_eq ν lam
  have hSP := (Matrix.isUnit_iff_isUnit_det _).mp (G.isUnit_SPlus ν lam)
  have hTP := (Matrix.isUnit_iff_isUnit_det _).mp (G.isUnit_TPlus ν lam)
  have hDM := (Matrix.isUnit_iff_isUnit_det _).mp (G.isUnit_DMinus ν lam)
  have h1 : G.TMinus ν lam * G.DPlus ν lam =
      G.TPlus ν lam * G.DMinus ν lam * ((G.SMinus ν lam)⁻¹ * G.SPlus ν lam) := by
    calc G.TMinus ν lam * G.DPlus ν lam
        = (G.TMinus ν lam * G.DPlus ν lam * (G.SPlus ν lam)⁻¹) * G.SPlus ν lam := by
          rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hSP, Matrix.mul_one]
      _ = (G.TPlus ν lam * G.DMinus ν lam * (G.SMinus ν lam)⁻¹) * G.SPlus ν lam := by rw [h]
      _ = G.TPlus ν lam * G.DMinus ν lam * ((G.SMinus ν lam)⁻¹ * G.SPlus ν lam) := by
          simp only [Matrix.mul_assoc]
  have h2 : (G.TPlus ν lam)⁻¹ * (G.TMinus ν lam * G.DPlus ν lam) =
      G.DMinus ν lam * ((G.SMinus ν lam)⁻¹ * G.SPlus ν lam) := by
    rw [h1]; simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hTP, Matrix.one_mul]
  have h3 : (G.DMinus ν lam)⁻¹ * ((G.TPlus ν lam)⁻¹ * (G.TMinus ν lam * G.DPlus ν lam)) =
      (G.SMinus ν lam)⁻¹ * G.SPlus ν lam := by
    rw [h2, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hDM, Matrix.one_mul]
  rw [sewingMatrix₀_def, ← h3]; simp only [Matrix.mul_assoc]

/-- **`ℤ_h`-covariance of Gauss factors (`\label{eq:Z_n-cons}`):**
`C_g X_ν(λ) C_g⁻¹ = X_{ν + 2}(λ ω)` for `X ∈ {S^±, T^±, D^±}`. -/
def HasZhSymmetry (Cg : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  IsUnit Cg ∧
  (∀ ν lam, Cg * G.SPlus ν lam * Cg⁻¹ = G.SPlus (ν + 2) (lam * coxeterPrimitiveRoot h)) ∧
  (∀ ν lam, Cg * G.SMinus ν lam * Cg⁻¹ = G.SMinus (ν + 2) (lam * coxeterPrimitiveRoot h)) ∧
  (∀ ν lam, Cg * G.TPlus ν lam * Cg⁻¹ = G.TPlus (ν + 2) (lam * coxeterPrimitiveRoot h)) ∧
  (∀ ν lam, Cg * G.TMinus ν lam * Cg⁻¹ = G.TMinus (ν + 2) (lam * coxeterPrimitiveRoot h)) ∧
  (∀ ν lam, Cg * G.DPlus ν lam * Cg⁻¹ = G.DPlus (ν + 2) (lam * coxeterPrimitiveRoot h)) ∧
  (∀ ν lam, Cg * G.DMinus ν lam * Cg⁻¹ = G.DMinus (ν + 2) (lam * coxeterPrimitiveRoot h))

theorem hasZhSymmetry_iff (Cg : Matrix (Fin N) (Fin N) ℂ) :
    G.HasZhSymmetry Cg ↔
      IsUnit Cg ∧
      (∀ ν lam, Cg * G.SPlus ν lam * Cg⁻¹ = G.SPlus (ν + 2) (lam * coxeterPrimitiveRoot h)) ∧
      (∀ ν lam, Cg * G.SMinus ν lam * Cg⁻¹ = G.SMinus (ν + 2) (lam * coxeterPrimitiveRoot h)) ∧
      (∀ ν lam, Cg * G.TPlus ν lam * Cg⁻¹ = G.TPlus (ν + 2) (lam * coxeterPrimitiveRoot h)) ∧
      (∀ ν lam, Cg * G.TMinus ν lam * Cg⁻¹ = G.TMinus (ν + 2) (lam * coxeterPrimitiveRoot h)) ∧
      (∀ ν lam, Cg * G.DPlus ν lam * Cg⁻¹ = G.DPlus (ν + 2) (lam * coxeterPrimitiveRoot h)) ∧
      (∀ ν lam, Cg * G.DMinus ν lam * Cg⁻¹ = G.DMinus (ν + 2) (lam * coxeterPrimitiveRoot h)) := by
  rfl

private lemma zh_propagate_even_aux {N h : ℕ} (X : ℕ → ℂ → Matrix (Fin N) (Fin N) ℂ)
    {Cg : Matrix (Fin N) (Fin N) ℂ}
    (hstep : ∀ ν lam, Cg * X ν lam * Cg⁻¹ = X (ν + 2) (lam * coxeterPrimitiveRoot h))
    (k : ℕ) (lam : ℂ) :
    X (2 * k) lam = Cg ^ k * X 0 (lam * (coxeterPrimitiveRoot h)⁻¹ ^ k) * (Cg⁻¹) ^ k := by
  induction k generalizing lam with
  | zero => simp
  | succ k ih =>
    have hs := hstep (2 * k) (lam * (coxeterPrimitiveRoot h)⁻¹)
    rw [show lam * (coxeterPrimitiveRoot h)⁻¹ * coxeterPrimitiveRoot h = lam by
      rw [mul_assoc, coxeterPrimitiveRoot_inv_mul, mul_one]] at hs
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, ← hs, ih (lam * (coxeterPrimitiveRoot h)⁻¹),
      pow_succ' Cg k, pow_succ Cg⁻¹ k, pow_succ' (coxeterPrimitiveRoot h)⁻¹ k, ← mul_assoc lam]
    simp only [Matrix.mul_assoc]

private lemma zh_propagate_odd_aux {N h : ℕ} (X : ℕ → ℂ → Matrix (Fin N) (Fin N) ℂ)
    {Cg : Matrix (Fin N) (Fin N) ℂ}
    (hstep : ∀ ν lam, Cg * X ν lam * Cg⁻¹ = X (ν + 2) (lam * coxeterPrimitiveRoot h))
    (k : ℕ) (lam : ℂ) :
    X (2 * k + 1) lam = Cg ^ k * X 1 (lam * (coxeterPrimitiveRoot h)⁻¹ ^ k) * (Cg⁻¹) ^ k := by
  induction k generalizing lam with
  | zero => simp
  | succ k ih =>
    have hs := hstep (2 * k + 1) (lam * (coxeterPrimitiveRoot h)⁻¹)
    rw [show lam * (coxeterPrimitiveRoot h)⁻¹ * coxeterPrimitiveRoot h = lam by
      rw [mul_assoc, coxeterPrimitiveRoot_inv_mul, mul_one]] at hs
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, ← hs, ih (lam * (coxeterPrimitiveRoot h)⁻¹),
      pow_succ' Cg k, pow_succ Cg⁻¹ k, pow_succ' (coxeterPrimitiveRoot h)⁻¹ k, ← mul_assoc lam]
    simp only [Matrix.mul_assoc]

/-- Propagation of `S_ν^+(λ)` to even rays `ν = 2k`. -/
theorem zh_propagate_SPlus_even {G : GaussFactorData N h} {Cg : Matrix (Fin N) (Fin N) ℂ}
    (hzh : G.HasZhSymmetry Cg) (k : ℕ) (lam : ℂ) :
    G.SPlus (2 * k) lam =
      Cg ^ k * G.SPlus 0 (lam * (coxeterPrimitiveRoot h)⁻¹ ^ k) * (Cg⁻¹) ^ k :=
  zh_propagate_even_aux G.SPlus hzh.2.1 k lam

/-- Propagation of `S_ν^+(λ)` to odd rays `ν = 2k + 1`. -/
theorem zh_propagate_SPlus_odd {G : GaussFactorData N h} {Cg : Matrix (Fin N) (Fin N) ℂ}
    (hzh : G.HasZhSymmetry Cg) (k : ℕ) (lam : ℂ) :
    G.SPlus (2 * k + 1) lam =
      Cg ^ k * G.SPlus 1 (lam * (coxeterPrimitiveRoot h)⁻¹ ^ k) * (Cg⁻¹) ^ k :=
  zh_propagate_odd_aux G.SPlus hzh.2.1 k lam

/-- Propagation of `S_ν^-(λ)` to even rays `ν = 2k`. -/
theorem zh_propagate_SMinus_even {G : GaussFactorData N h} {Cg : Matrix (Fin N) (Fin N) ℂ}
    (hzh : G.HasZhSymmetry Cg) (k : ℕ) (lam : ℂ) :
    G.SMinus (2 * k) lam =
      Cg ^ k * G.SMinus 0 (lam * (coxeterPrimitiveRoot h)⁻¹ ^ k) * (Cg⁻¹) ^ k :=
  zh_propagate_even_aux G.SMinus hzh.2.2.1 k lam

/-- Propagation of `S_ν^-(λ)` to odd rays `ν = 2k + 1`. -/
theorem zh_propagate_SMinus_odd {G : GaussFactorData N h} {Cg : Matrix (Fin N) (Fin N) ℂ}
    (hzh : G.HasZhSymmetry Cg) (k : ℕ) (lam : ℂ) :
    G.SMinus (2 * k + 1) lam =
      Cg ^ k * G.SMinus 1 (lam * (coxeterPrimitiveRoot h)⁻¹ ^ k) * (Cg⁻¹) ^ k :=
  zh_propagate_odd_aux G.SMinus hzh.2.2.1 k lam

/-- Propagation of `T_ν^+(λ)` to even rays `ν = 2k`. -/
theorem zh_propagate_TPlus_even {G : GaussFactorData N h} {Cg : Matrix (Fin N) (Fin N) ℂ}
    (hzh : G.HasZhSymmetry Cg) (k : ℕ) (lam : ℂ) :
    G.TPlus (2 * k) lam =
      Cg ^ k * G.TPlus 0 (lam * (coxeterPrimitiveRoot h)⁻¹ ^ k) * (Cg⁻¹) ^ k :=
  zh_propagate_even_aux G.TPlus hzh.2.2.2.1 k lam

/-- Propagation of `T_ν^+(λ)` to odd rays `ν = 2k + 1`. -/
theorem zh_propagate_TPlus_odd {G : GaussFactorData N h} {Cg : Matrix (Fin N) (Fin N) ℂ}
    (hzh : G.HasZhSymmetry Cg) (k : ℕ) (lam : ℂ) :
    G.TPlus (2 * k + 1) lam =
      Cg ^ k * G.TPlus 1 (lam * (coxeterPrimitiveRoot h)⁻¹ ^ k) * (Cg⁻¹) ^ k :=
  zh_propagate_odd_aux G.TPlus hzh.2.2.2.1 k lam

/-- Propagation of `T_ν^-(λ)` to even rays `ν = 2k`. -/
theorem zh_propagate_TMinus_even {G : GaussFactorData N h} {Cg : Matrix (Fin N) (Fin N) ℂ}
    (hzh : G.HasZhSymmetry Cg) (k : ℕ) (lam : ℂ) :
    G.TMinus (2 * k) lam =
      Cg ^ k * G.TMinus 0 (lam * (coxeterPrimitiveRoot h)⁻¹ ^ k) * (Cg⁻¹) ^ k :=
  zh_propagate_even_aux G.TMinus hzh.2.2.2.2.1 k lam

/-- Propagation of `T_ν^-(λ)` to odd rays `ν = 2k + 1`. -/
theorem zh_propagate_TMinus_odd {G : GaussFactorData N h} {Cg : Matrix (Fin N) (Fin N) ℂ}
    (hzh : G.HasZhSymmetry Cg) (k : ℕ) (lam : ℂ) :
    G.TMinus (2 * k + 1) lam =
      Cg ^ k * G.TMinus 1 (lam * (coxeterPrimitiveRoot h)⁻¹ ^ k) * (Cg⁻¹) ^ k :=
  zh_propagate_odd_aux G.TMinus hzh.2.2.2.2.1 k lam

/-- Propagation of `D_ν^+(λ)` to even rays `ν = 2k`. -/
theorem zh_propagate_DPlus_even {G : GaussFactorData N h} {Cg : Matrix (Fin N) (Fin N) ℂ}
    (hzh : G.HasZhSymmetry Cg) (k : ℕ) (lam : ℂ) :
    G.DPlus (2 * k) lam =
      Cg ^ k * G.DPlus 0 (lam * (coxeterPrimitiveRoot h)⁻¹ ^ k) * (Cg⁻¹) ^ k :=
  zh_propagate_even_aux G.DPlus hzh.2.2.2.2.2.1 k lam

/-- Propagation of `D_ν^+(λ)` to odd rays `ν = 2k + 1`. -/
theorem zh_propagate_DPlus_odd {G : GaussFactorData N h} {Cg : Matrix (Fin N) (Fin N) ℂ}
    (hzh : G.HasZhSymmetry Cg) (k : ℕ) (lam : ℂ) :
    G.DPlus (2 * k + 1) lam =
      Cg ^ k * G.DPlus 1 (lam * (coxeterPrimitiveRoot h)⁻¹ ^ k) * (Cg⁻¹) ^ k :=
  zh_propagate_odd_aux G.DPlus hzh.2.2.2.2.2.1 k lam

/-- Propagation of `D_ν^-(λ)` to even rays `ν = 2k`. -/
theorem zh_propagate_DMinus_even {G : GaussFactorData N h} {Cg : Matrix (Fin N) (Fin N) ℂ}
    (hzh : G.HasZhSymmetry Cg) (k : ℕ) (lam : ℂ) :
    G.DMinus (2 * k) lam =
      Cg ^ k * G.DMinus 0 (lam * (coxeterPrimitiveRoot h)⁻¹ ^ k) * (Cg⁻¹) ^ k :=
  zh_propagate_even_aux G.DMinus hzh.2.2.2.2.2.2 k lam

/-- Propagation of `D_ν^-(λ)` to odd rays `ν = 2k + 1`. -/
theorem zh_propagate_DMinus_odd {G : GaussFactorData N h} {Cg : Matrix (Fin N) (Fin N) ℂ}
    (hzh : G.HasZhSymmetry Cg) (k : ℕ) (lam : ℂ) :
    G.DMinus (2 * k + 1) lam =
      Cg ^ k * G.DMinus 1 (lam * (coxeterPrimitiveRoot h)⁻¹ ^ k) * (Cg⁻¹) ^ k :=
  zh_propagate_odd_aux G.DMinus hzh.2.2.2.2.2.2 k lam

end GaussFactorData

end Papers.arxiv_2205_03844

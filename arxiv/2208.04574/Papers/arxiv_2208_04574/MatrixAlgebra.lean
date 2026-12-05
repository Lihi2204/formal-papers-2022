module

public import PaperLib.Analysis.Elasticity.WalpoleProjector
public import PaperLib.Analysis.Matrix.ContinuumStrain
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Matrix Lifting, Axial/Anti Operators, Cross-Product Algebra, and Cartan Decomposition

Matrix algebra and Lie-algebraic identities used in the linearized isotropic Cosserat shell
model up to order $O(h^5)$ (`linear-models.tex`, Sections 2.1
and 3.1):

1. Lifted $2 \times 2 \to 3 \times 3$ matrices (`liftFlat` for $M^\flat$,
   `liftHat` for $\widehat{M}$) and $3 \times 2 \to 3 \times 3$ column-appending /
   extraction maps (`appendCol`, `appendZero`, `extractCols`), together with entrywise evaluation,
   linearity, transpose, trace, determinant, multiplication, and `Matrix.Norms.Frobenius` norm
   identities.
2. Lie-algebra isomorphism $\mathfrak{so}(3) \simeq \mathbb{R}^3$ via `anti` and `axl`, including
   skew-symmetry, cross-product action, Frobenius norm and inner product, and the Lie bracket
   identity `anti_cross_comm`.
3. Columnwise and rowwise matrix cross-product operations (`vecCrossMat`, `matTransposeCrossVec`)
   satisfying the column, triple-product, associativity, transposition, and identity matrix
   relations `\eqref{ec1}`–`\eqref{ec4}`.
4. Orthogonal Cartan decomposition of $\mathfrak{gl}(n)$ into traceless symmetric,
   skew-symmetric, and spherical parts (`cartan_decomp`, `frobenius_norm_sq_cartan`).

## Main declarations

- **Lifted and column-appended matrices**: `liftFlat`, `liftHat`, `trace_liftFlat`,
  `det_liftFlat`, `det_liftHat`, `liftFlat_mul_liftFlat`, `liftHat_eq_liftFlat_add`, `appendCol`,
  `appendZero`, `extractCols`, `frobenius_norm_sq_appendZero`, `appendCol_mulVec`,
  `transpose_appendCol_mul_appendCol`.
- **Axial and skew-symmetric operators**: `anti`, `axl`, `anti_isSkew`, `axl_anti`, `anti_axl`,
  `anti_mulVec_eq_cross`, `frobenius_norm_sq_anti`, `inner_anti_anti`, `anti_cross_comm`.
- **Matrix cross products**: `vecCrossMat`, `vecCrossMat_col`, `matTransposeCrossVec`,
  `matTransposeCrossVec_transpose`, `vecCrossMat_mulVec`, `dotProduct_vecCrossMat_mulVec`,
  `dotProduct_vecCrossMat_mulVec_comm`, `vecCrossMat_mul`, `transpose_mul_vecCrossMat`,
  `transpose_mul_vecCrossMat_eq`, `anti_eq_vecCrossMat_one`, `anti_eq_matTransposeCrossVec_one`.
- **Orthogonal Cartan decomposition**: `cartan_decomp`, `frobenius_norm_sq_cartan`,
  `frobenius_norm_sq_cartan_norm`.

## Source correspondence

- `linear-models.tex` (`arXiv:2208.04574v1`, CC0 1.0):
  Section 2.1 (`Notations`, lines 155–204) and Section 3.1 (`Linearized strain measures in the
  Cosserat shell model`, lines 540–602, equations `\eqref{ec1}`–`\eqref{ec4}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_04574

open Matrix
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

/-! ### Lifted `2 × 2` to `3 × 3` Matrices -/

section LiftedMatrices

/-- Lifts a `2 × 2` real matrix `M` to a `3 × 3` matrix `M^♭` by padding row and column `2`
with zeros. -/
def liftFlat (M : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if hi : i.val < 2 then
      if hj : j.val < 2 then M ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else 0

/-- Definitional unfolding of `liftFlat`. -/
theorem liftFlat_def (M : Matrix (Fin 2) (Fin 2) ℝ) :
    liftFlat M = Matrix.of fun i j ↦
      if hi : i.val < 2 then
        if hj : j.val < 2 then M ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
      else 0 := by rfl

@[simp, grind =]
theorem liftFlat_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 3) :
    liftFlat M i j =
      if hi : i.val < 2 then
        if hj : j.val < 2 then M ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
      else 0 := by rfl

/-- On embedded indices `i.castSucc, j.castSucc : Fin 3`, `liftFlat M` recovers `M i j`. -/
theorem liftFlat_castSucc_castSucc (M : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    liftFlat M i.castSucc j.castSucc = M i j := by
  fin_cases i <;> fin_cases j <;> simp

/-- Row `2` of `liftFlat M` is zero. -/
theorem liftFlat_two_left (M : Matrix (Fin 2) (Fin 2) ℝ) (j : Fin 3) : liftFlat M 2 j = 0 := by
  simp

/-- Column `2` of `liftFlat M` is zero. -/
theorem liftFlat_two_right (M : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 3) : liftFlat M i 2 = 0 := by
  simp

@[simp, grind =]
theorem liftFlat_zero : liftFlat 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `liftFlat` preserves matrix addition. -/
theorem liftFlat_add (M N : Matrix (Fin 2) (Fin 2) ℝ) :
    liftFlat (M + N) = liftFlat M + liftFlat N := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `liftFlat` preserves matrix subtraction. -/
theorem liftFlat_sub (M N : Matrix (Fin 2) (Fin 2) ℝ) :
    liftFlat (M - N) = liftFlat M - liftFlat N := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `liftFlat` preserves negation. -/
theorem liftFlat_neg (M : Matrix (Fin 2) (Fin 2) ℝ) : liftFlat (-M) = -liftFlat M := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `liftFlat` preserves scalar multiplication. -/
theorem liftFlat_smul (c : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    liftFlat (c • M) = c • liftFlat M := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Bundled `ℝ`-linear map `liftFlat : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ`. -/
def liftFlatLinearMap : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ where
  toFun := liftFlat
  map_add' := liftFlat_add
  map_smul' := liftFlat_smul

@[simp, grind =]
theorem liftFlatLinearMap_apply (M : Matrix (Fin 2) (Fin 2) ℝ) :
    liftFlatLinearMap M = liftFlat M := by rfl

/-- `liftFlat` is injective. -/
theorem liftFlat_injective : Function.Injective liftFlat := by
  intro M N h
  ext i j
  have hij := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ ↦ A i.castSucc j.castSucc) h
  simpa only [liftFlat_castSucc_castSucc] using hij

@[simp, grind =]
theorem liftFlat_inj {M N : Matrix (Fin 2) (Fin 2) ℝ} : liftFlat M = liftFlat N ↔ M = N :=
  liftFlat_injective.eq_iff

/-- Transposition commutes with `liftFlat`. -/
theorem transpose_liftFlat (M : Matrix (Fin 2) (Fin 2) ℝ) : (liftFlat M)ᵀ = liftFlat Mᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `liftFlat M` is symmetric when `M` is symmetric. -/
theorem isSymm_liftFlat {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsSymm) : (liftFlat M).IsSymm := by
  rw [IsSymm, transpose_liftFlat, hM.eq]

/-- `liftFlat M` preserves the matrix trace. -/
@[simp, grind =]
theorem trace_liftFlat (M : Matrix (Fin 2) (Fin 2) ℝ) : (liftFlat M).trace = M.trace := by
  simp [Matrix.trace, Fin.sum_univ_three, Fin.sum_univ_two]

/-- Every `liftFlat M` has zero determinant. -/
@[simp, grind =]
theorem det_liftFlat (M : Matrix (Fin 2) (Fin 2) ℝ) : (liftFlat M).det = 0 := by
  rw [Matrix.det_fin_three]; simp

/-- `liftFlat` is multiplicative on `2 × 2` matrices. -/
@[simp, grind =]
theorem liftFlat_mul_liftFlat (M N : Matrix (Fin 2) (Fin 2) ℝ) :
    liftFlat M * liftFlat N = liftFlat (M * N) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]

/-- The squared Frobenius norm of `liftFlat M` equals `‖M‖ ^ 2`. -/
theorem frobenius_norm_sq_liftFlat (M : Matrix (Fin 2) (Fin 2) ℝ) : ‖liftFlat M‖ ^ 2 = ‖M‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    frobenius_real_inner_eq_sum_mul, frobenius_real_inner_eq_sum_mul]
  simp [Fin.sum_univ_three, Fin.sum_univ_two]

/-- The Frobenius norm of `liftFlat M` equals `‖M‖`. -/
theorem frobenius_norm_liftFlat (M : Matrix (Fin 2) (Fin 2) ℝ) : ‖liftFlat M‖ = ‖M‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (liftFlat M)), ← Real.sqrt_sq (norm_nonneg M),
    frobenius_norm_sq_liftFlat]

/-- `liftFlat` preserves the Frobenius inner product. -/
theorem inner_liftFlat_liftFlat (M N : Matrix (Fin 2) (Fin 2) ℝ) :
    ⟪liftFlat M, liftFlat N⟫_ℝ = ⟪M, N⟫_ℝ := by
  simp only [frobenius_real_inner_eq_sum_mul, Fin.sum_univ_three, Fin.sum_univ_two,
    liftFlat_apply]
  norm_num

/-- Lifts a `2 × 2` real matrix `M` to a `3 × 3` matrix `M̂` by padding row and column `2`
with zeros except for `1` at entry `(2, 2)`. -/
def liftHat (M : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if hi : i.val < 2 then
      if hj : j.val < 2 then M ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else if j = 2 then 1 else 0

/-- Definitional unfolding of `liftHat`. -/
theorem liftHat_def (M : Matrix (Fin 2) (Fin 2) ℝ) :
    liftHat M = Matrix.of fun i j ↦
      if hi : i.val < 2 then
        if hj : j.val < 2 then M ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
      else if j = 2 then 1 else 0 := by rfl

@[simp, grind =]
theorem liftHat_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 3) :
    liftHat M i j =
      if hi : i.val < 2 then
        if hj : j.val < 2 then M ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
      else if j = 2 then 1 else 0 := by rfl

/-- On embedded indices `i.castSucc, j.castSucc : Fin 3`, `liftHat M` recovers `M i j`. -/
theorem liftHat_castSucc_castSucc (M : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    liftHat M i.castSucc j.castSucc = M i j := by
  fin_cases i <;> fin_cases j <;> simp

/-- Row `2` of `liftHat M` has `1` at column `2` and `0` elsewhere. -/
theorem liftHat_two_left (M : Matrix (Fin 2) (Fin 2) ℝ) (j : Fin 3) :
    liftHat M 2 j = if j = 2 then 1 else 0 := by
  simp

/-- Column `2` of `liftHat M` has `1` at row `2` and `0` elsewhere. -/
theorem liftHat_two_right (M : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 3) :
    liftHat M i 2 = if i = 2 then 1 else 0 := by
  fin_cases i <;> simp

/-- Entry `(2, 2)` of `liftHat M` equals `1`. -/
theorem liftHat_two_two (M : Matrix (Fin 2) (Fin 2) ℝ) : liftHat M 2 2 = 1 := by simp

/-- Decomposition `liftHat M = liftFlat M + liftHat 0` separating the `2 × 2` block from the
`(2, 2)` unit entry. -/
theorem liftHat_eq_liftFlat_add (M : Matrix (Fin 2) (Fin 2) ℝ) :
    liftHat M = liftFlat M + liftHat 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `liftHat 0` is the single-entry matrix with `1` at `(2, 2)`. -/
theorem liftHat_zero_eq_single : liftHat 0 = Matrix.single 2 2 (1 : ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Lifting the `2 × 2` identity gives the `3 × 3` identity. -/
@[simp, grind =]
theorem liftHat_one : liftHat 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `liftHat (M + N) = liftHat M + liftFlat N`. -/
theorem liftHat_add (M N : Matrix (Fin 2) (Fin 2) ℝ) :
    liftHat (M + N) = liftHat M + liftFlat N := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `liftHat (M - N) = liftHat M - liftFlat N`. -/
theorem liftHat_sub (M N : Matrix (Fin 2) (Fin 2) ℝ) :
    liftHat (M - N) = liftHat M - liftFlat N := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `liftHat M - liftHat N = liftFlat (M - N)`. -/
theorem liftHat_sub_liftHat (M N : Matrix (Fin 2) (Fin 2) ℝ) :
    liftHat M - liftHat N = liftFlat (M - N) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Transposition commutes with `liftHat`. -/
theorem transpose_liftHat (M : Matrix (Fin 2) (Fin 2) ℝ) : (liftHat M)ᵀ = liftHat Mᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `liftHat M` is symmetric when `M` is symmetric. -/
theorem isSymm_liftHat {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsSymm) : (liftHat M).IsSymm := by
  rw [IsSymm, transpose_liftHat, hM.eq]

/-- `liftHat M` has trace `M.trace + 1`. -/
@[simp, grind =]
theorem trace_liftHat (M : Matrix (Fin 2) (Fin 2) ℝ) : (liftHat M).trace = M.trace + 1 := by
  simp [Matrix.trace, Fin.sum_univ_three, Fin.sum_univ_two, add_assoc]

/-- `liftHat M` preserves the determinant of `M`. -/
@[simp, grind =]
theorem det_liftHat (M : Matrix (Fin 2) (Fin 2) ℝ) : (liftHat M).det = M.det := by
  rw [Matrix.det_fin_three, Matrix.det_fin_two]; simp

/-- `liftHat` is multiplicative on `2 × 2` matrices. -/
@[simp, grind =]
theorem liftHat_mul_liftHat (M N : Matrix (Fin 2) (Fin 2) ℝ) :
    liftHat M * liftHat N = liftHat (M * N) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]

/-- Multiplying `liftFlat M` and `liftHat N` on the right yields `liftFlat (M * N)`. -/
@[simp, grind =]
theorem liftFlat_mul_liftHat (M N : Matrix (Fin 2) (Fin 2) ℝ) :
    liftFlat M * liftHat N = liftFlat (M * N) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]

/-- Multiplying `liftHat M` and `liftFlat N` on the right yields `liftFlat (M * N)`. -/
@[simp, grind =]
theorem liftHat_mul_liftFlat (M N : Matrix (Fin 2) (Fin 2) ℝ) :
    liftHat M * liftFlat N = liftFlat (M * N) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]

/-- `liftHat` is injective. -/
theorem liftHat_injective : Function.Injective liftHat := by
  intro M N h
  ext i j
  have hij := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ ↦ A i.castSucc j.castSucc) h
  simpa only [liftHat_castSucc_castSucc] using hij

@[simp, grind =]
theorem liftHat_inj {M N : Matrix (Fin 2) (Fin 2) ℝ} : liftHat M = liftHat N ↔ M = N :=
  liftHat_injective.eq_iff

/-- For an invertible `2 × 2` matrix `M`, `(liftHat M)⁻¹ = liftHat M⁻¹`. -/
theorem liftHat_inv {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsUnit M) :
    (liftHat M)⁻¹ = liftHat M⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [liftHat_mul_liftHat, Matrix.mul_nonsing_inv M (Matrix.isUnit_iff_isUnit_det M |>.mp hM),
    liftHat_one]

/-- The squared Frobenius norm of `liftHat M` equals `‖M‖ ^ 2 + 1`. -/
theorem frobenius_norm_sq_liftHat (M : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖liftHat M‖ ^ 2 = ‖M‖ ^ 2 + 1 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    frobenius_real_inner_eq_sum_mul, frobenius_real_inner_eq_sum_mul]
  simp [Fin.sum_univ_three, Fin.sum_univ_two]

end LiftedMatrices

/-! ### Appending and Extracting Columns (`3 × 2 ↔ 3 × 3`) -/

section ColumnOperations

/-- Appends a vector `v : Fin 3 → ℝ` as the third column `(M | v)` of a `3 × 2` matrix `M`. -/
def appendCol (M : Matrix (Fin 3) (Fin 2) ℝ) (v : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if hj : j.val < 2 then M i ⟨j.val, hj⟩ else v i

/-- Definitional unfolding of `appendCol`. -/
theorem appendCol_def (M : Matrix (Fin 3) (Fin 2) ℝ) (v : Fin 3 → ℝ) :
    appendCol M v = Matrix.of fun i j ↦ if hj : j.val < 2 then M i ⟨j.val, hj⟩ else v i := by
  rfl

@[simp, grind =]
theorem appendCol_apply (M : Matrix (Fin 3) (Fin 2) ℝ) (v : Fin 3 → ℝ) (i j : Fin 3) :
    appendCol M v i j = if hj : j.val < 2 then M i ⟨j.val, hj⟩ else v i := by rfl

/-- On columns `j.castSucc`, `appendCol M v` equals `M`. -/
theorem appendCol_castSucc (M : Matrix (Fin 3) (Fin 2) ℝ) (v : Fin 3 → ℝ) (i : Fin 3)
    (j : Fin 2) : appendCol M v i j.castSucc = M i j := by
  fin_cases j <;> simp

/-- Column `2` of `appendCol M v` equals `v`. -/
theorem appendCol_two (M : Matrix (Fin 3) (Fin 2) ℝ) (v : Fin 3 → ℝ) (i : Fin 3) :
    appendCol M v i 2 = v i := by simp

/-- Appends a zero third column `(M | 0)` to a `3 × 2` real matrix `M`. -/
def appendZero (M : Matrix (Fin 3) (Fin 2) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  appendCol M 0

/-- Definitional unfolding of `appendZero`. -/
theorem appendZero_def (M : Matrix (Fin 3) (Fin 2) ℝ) : appendZero M = appendCol M 0 := by rfl

@[simp, grind =]
theorem appendZero_apply (M : Matrix (Fin 3) (Fin 2) ℝ) (i j : Fin 3) :
    appendZero M i j = if hj : j.val < 2 then M i ⟨j.val, hj⟩ else 0 := by rfl

/-- Extracts the first two columns of a `3 × 3` real matrix as a `3 × 2` matrix. -/
def extractCols (A : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ A i j.castSucc

/-- Definitional unfolding of `extractCols`. -/
theorem extractCols_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    extractCols A = Matrix.of fun i j ↦ A i j.castSucc := by rfl

@[simp, grind =]
theorem extractCols_apply (A : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) (j : Fin 2) :
    extractCols A i j = A i j.castSucc := by rfl

@[simp, grind =]
theorem extractCols_appendCol (M : Matrix (Fin 3) (Fin 2) ℝ) (v : Fin 3 → ℝ) :
    extractCols (appendCol M v) = M := by
  ext i j; fin_cases j <;> simp

@[simp, grind =]
theorem extractCols_appendZero (M : Matrix (Fin 3) (Fin 2) ℝ) :
    extractCols (appendZero M) = M := by
  ext i j; fin_cases j <;> simp

/-- Reconstructs a `3 × 3` matrix `A` from `extractCols A` and its third column. -/
theorem appendCol_extractCols (A : Matrix (Fin 3) (Fin 3) ℝ) :
    appendCol (extractCols A) (fun i ↦ A i 2) = A := by
  ext i j; fin_cases j <;> simp

@[simp, grind =]
theorem appendCol_zero : appendCol 0 0 = 0 := by ext i j; fin_cases j <;> simp

/-- `appendCol` is additive in `(M, v)`. -/
theorem appendCol_add (M₁ M₂ : Matrix (Fin 3) (Fin 2) ℝ) (v₁ v₂ : Fin 3 → ℝ) :
    appendCol (M₁ + M₂) (v₁ + v₂) = appendCol M₁ v₁ + appendCol M₂ v₂ := by
  ext i j; fin_cases j <;> simp

/-- `appendCol` respects subtraction in `(M, v)`. -/
theorem appendCol_sub (M₁ M₂ : Matrix (Fin 3) (Fin 2) ℝ) (v₁ v₂ : Fin 3 → ℝ) :
    appendCol (M₁ - M₂) (v₁ - v₂) = appendCol M₁ v₁ - appendCol M₂ v₂ := by
  ext i j; fin_cases j <;> simp

/-- `appendCol` respects negation in `(M, v)`. -/
theorem appendCol_neg (M : Matrix (Fin 3) (Fin 2) ℝ) (v : Fin 3 → ℝ) :
    appendCol (-M) (-v) = -appendCol M v := by
  ext i j; fin_cases j <;> simp

/-- `appendCol` respects scalar multiplication in `(M, v)`. -/
theorem appendCol_smul (c : ℝ) (M : Matrix (Fin 3) (Fin 2) ℝ) (v : Fin 3 → ℝ) :
    appendCol (c • M) (c • v) = c • appendCol M v := by
  ext i j; fin_cases j <;> simp

@[simp, grind =]
theorem appendZero_zero : appendZero 0 = 0 := by ext i j; fin_cases j <;> simp

/-- `appendZero` is additive. -/
theorem appendZero_add (M₁ M₂ : Matrix (Fin 3) (Fin 2) ℝ) :
    appendZero (M₁ + M₂) = appendZero M₁ + appendZero M₂ := by
  ext i j; fin_cases j <;> simp

/-- `appendZero` respects subtraction. -/
theorem appendZero_sub (M₁ M₂ : Matrix (Fin 3) (Fin 2) ℝ) :
    appendZero (M₁ - M₂) = appendZero M₁ - appendZero M₂ := by
  ext i j; fin_cases j <;> simp

/-- `appendZero` respects negation. -/
theorem appendZero_neg (M : Matrix (Fin 3) (Fin 2) ℝ) : appendZero (-M) = -appendZero M := by
  ext i j; fin_cases j <;> simp

/-- `appendZero` respects scalar multiplication. -/
theorem appendZero_smul (c : ℝ) (M : Matrix (Fin 3) (Fin 2) ℝ) :
    appendZero (c • M) = c • appendZero M := by
  ext i j; fin_cases j <;> simp

@[simp, grind =]
theorem extractCols_zero : extractCols 0 = 0 := by ext i j; simp

/-- `extractCols` is additive. -/
theorem extractCols_add (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    extractCols (A + B) = extractCols A + extractCols B := by
  ext i j; simp

/-- `extractCols` respects subtraction. -/
theorem extractCols_sub (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    extractCols (A - B) = extractCols A - extractCols B := by
  ext i j; simp

/-- `extractCols` respects negation. -/
theorem extractCols_neg (A : Matrix (Fin 3) (Fin 3) ℝ) : extractCols (-A) = -extractCols A := by
  ext i j; simp

/-- `extractCols` respects scalar multiplication. -/
theorem extractCols_smul (c : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    extractCols (c • A) = c • extractCols A := by
  ext i j; simp

/-- Action of `(M | v)` on a vector `x : Fin 3 → ℝ`. -/
theorem appendCol_mulVec (M : Matrix (Fin 3) (Fin 2) ℝ) (v x : Fin 3 → ℝ) :
    appendCol M v *ᵥ x = M *ᵥ (fun j ↦ x j.castSucc) + x 2 • v := by
  ext i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]; ring

/-- Action of `(M | 0)` on a vector `x : Fin 3 → ℝ`. -/
theorem appendZero_mulVec (M : Matrix (Fin 3) (Fin 2) ℝ) (x : Fin 3 → ℝ) :
    appendZero M *ᵥ x = M *ᵥ (fun j ↦ x j.castSucc) := by
  simp [appendZero_def, appendCol_mulVec]

/-- Left multiplication of `(M | v)` by a `3 × 3` matrix `A`. -/
theorem mul_appendCol (A : Matrix (Fin 3) (Fin 3) ℝ) (M : Matrix (Fin 3) (Fin 2) ℝ)
    (v : Fin 3 → ℝ) : A * appendCol M v = appendCol (A * M) (A *ᵥ v) := by
  ext i j; fin_cases j <;> simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Left multiplication of `(M | 0)` by a `3 × 3` matrix `A`. -/
theorem mul_appendZero (A : Matrix (Fin 3) (Fin 3) ℝ) (M : Matrix (Fin 3) (Fin 2) ℝ) :
    A * appendZero M = appendZero (A * M) := by
  simp [appendZero_def, mul_appendCol]

/-- Right multiplication of `(M | v)` by `liftFlat K`. -/
theorem appendCol_mul_liftFlat (M : Matrix (Fin 3) (Fin 2) ℝ) (v : Fin 3 → ℝ)
    (K : Matrix (Fin 2) (Fin 2) ℝ) : appendCol M v * liftFlat K = appendZero (M * K) := by
  ext i j; fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]

/-- Right multiplication of `(M | 0)` by `liftFlat K`. -/
theorem appendZero_mul_liftFlat (M : Matrix (Fin 3) (Fin 2) ℝ) (K : Matrix (Fin 2) (Fin 2) ℝ) :
    appendZero M * liftFlat K = appendZero (M * K) :=
  appendCol_mul_liftFlat M 0 K

/-- Right multiplication of `(M | v)` by `liftHat K`. -/
theorem appendCol_mul_liftHat (M : Matrix (Fin 3) (Fin 2) ℝ) (v : Fin 3 → ℝ)
    (K : Matrix (Fin 2) (Fin 2) ℝ) : appendCol M v * liftHat K = appendCol (M * K) v := by
  ext i j; fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]

/-- Right multiplication of `(M | 0)` by `liftHat K`. -/
theorem appendZero_mul_liftHat (M : Matrix (Fin 3) (Fin 2) ℝ) (K : Matrix (Fin 2) (Fin 2) ℝ) :
    appendZero M * liftHat K = appendZero (M * K) := by
  simpa [appendZero_def] using appendCol_mul_liftHat M 0 K

/-- Block formula for `(M₁ | v₁)ᵀ * (M₂ | v₂)`. -/
theorem transpose_appendCol_mul_appendCol (M₁ M₂ : Matrix (Fin 3) (Fin 2) ℝ)
    (v₁ v₂ : Fin 3 → ℝ) :
    (appendCol M₁ v₁)ᵀ * appendCol M₂ v₂ =
      liftFlat (M₁ᵀ * M₂) +
        Matrix.of fun i j ↦
          if hi : i.val < 2 then
            if j = 2 then (M₁ᵀ *ᵥ v₂) ⟨i.val, hi⟩ else 0
          else
            if hj : j.val < 2 then (M₂ᵀ *ᵥ v₁) ⟨j.val, hj⟩ else v₁ ⬝ᵥ v₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm]

/-- Product `(M₁ | 0)ᵀ * (M₂ | 0)` equals `liftFlat (M₁ᵀ * M₂)`. -/
theorem transpose_appendZero_mul_appendZero (M₁ M₂ : Matrix (Fin 3) (Fin 2) ℝ) :
    (appendZero M₁)ᵀ * appendZero M₂ = liftFlat (M₁ᵀ * M₂) := by
  rw [appendZero_def, appendZero_def, transpose_appendCol_mul_appendCol]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- When `v₂` is orthogonal to the columns of `M₁` and `v₁` is orthogonal to the columns of `M₂`,
`(M₁ | v₁)ᵀ * (M₂ | v₂) = liftFlat (M₁ᵀ * M₂) + (v₁ ⬝ᵥ v₂) • liftHat 0`. -/
theorem transpose_appendCol_mul_appendCol_of_orth {M₁ M₂ : Matrix (Fin 3) (Fin 2) ℝ}
    {v₁ v₂ : Fin 3 → ℝ} (h₁ : M₁ᵀ *ᵥ v₂ = 0) (h₂ : M₂ᵀ *ᵥ v₁ = 0) :
    (appendCol M₁ v₁)ᵀ * appendCol M₂ v₂ =
      liftFlat (M₁ᵀ * M₂) + (v₁ ⬝ᵥ v₂) • liftHat 0 := by
  rw [transpose_appendCol_mul_appendCol]
  ext i j; fin_cases i <;> fin_cases j <;> simp [h₁, h₂]

/-- When `v` is a unit vector orthogonal to the columns of `M`,
`(M | v)ᵀ * (M | v) = liftHat (Mᵀ * M)`. -/
theorem transpose_appendCol_mul_appendCol_self_of_orth {M : Matrix (Fin 3) (Fin 2) ℝ}
    {v : Fin 3 → ℝ} (hMv : Mᵀ *ᵥ v = 0) (hv : v ⬝ᵥ v = 1) :
    (appendCol M v)ᵀ * appendCol M v = liftHat (Mᵀ * M) := by
  rw [transpose_appendCol_mul_appendCol_of_orth hMv hMv, hv, one_smul, ← liftHat_eq_liftFlat_add]

/-- Squared Frobenius norm of `appendCol M v`. -/
theorem frobenius_norm_sq_appendCol (M : Matrix (Fin 3) (Fin 2) ℝ) (v : Fin 3 → ℝ) :
    ‖appendCol M v‖ ^ 2 = ‖M‖ ^ 2 + ∑ i : Fin 3, v i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    frobenius_real_inner_eq_sum_mul, frobenius_real_inner_eq_sum_mul]
  simp only [Fin.sum_univ_three, Fin.sum_univ_two, appendCol_apply, sq]
  norm_num; ring

/-- Squared Frobenius norm of `appendZero M` equals `‖M‖ ^ 2`. -/
theorem frobenius_norm_sq_appendZero (M : Matrix (Fin 3) (Fin 2) ℝ) :
    ‖appendZero M‖ ^ 2 = ‖M‖ ^ 2 := by
  simpa [appendZero_def] using frobenius_norm_sq_appendCol M 0

/-- Frobenius norm of `appendZero M` equals `‖M‖`. -/
theorem frobenius_norm_appendZero (M : Matrix (Fin 3) (Fin 2) ℝ) : ‖appendZero M‖ = ‖M‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (appendZero M)), ← Real.sqrt_sq (norm_nonneg M),
    frobenius_norm_sq_appendZero]

/-- `appendZero` preserves the Frobenius inner product. -/
theorem inner_appendZero (M₁ M₂ : Matrix (Fin 3) (Fin 2) ℝ) :
    ⟪appendZero M₁, appendZero M₂⟫_ℝ = ⟪M₁, M₂⟫_ℝ := by
  simp only [frobenius_real_inner_eq_sum_mul, Fin.sum_univ_three, Fin.sum_univ_two,
    appendZero_apply]
  norm_num

end ColumnOperations

/-! ### Lie Algebra `so(3)`: `anti` and `axl` Operators -/

section AxialAnti

/-- Maps an axial vector `q : Fin 3 → ℝ` to the skew-symmetric matrix `Anti(q) ∈ so(3)`. -/
def anti : (Fin 3 → ℝ) →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ where
  toFun q := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 0    | 0, 1 => -q 2 | 0, 2 => q 1
    | 1, 0 => q 2  | 1, 1 => 0    | 1, 2 => -q 0
    | 2, 0 => -q 1 | 2, 1 => q 0  | 2, 2 => 0
  map_add' p q := by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' c q := by ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Definitional unfolding of `anti`. -/
theorem anti_def (q : Fin 3 → ℝ) :
    anti q = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 0    | 0, 1 => -q 2 | 0, 2 => q 1
      | 1, 0 => q 2  | 1, 1 => 0    | 1, 2 => -q 0
      | 2, 0 => -q 1 | 2, 1 => q 0  | 2, 2 => 0 := by rfl

@[simp, grind =]
theorem anti_apply (q : Fin 3 → ℝ) (i j : Fin 3) :
    anti q i j =
      match i, j with
      | 0, 0 => 0    | 0, 1 => -q 2 | 0, 2 => q 1
      | 1, 0 => q 2  | 1, 1 => 0    | 1, 2 => -q 0
      | 2, 0 => -q 1 | 2, 1 => q 0  | 2, 2 => 0 := by rfl

/-- Explicit row-vector representation of `anti q`. -/
theorem anti_eq_vecCons (q : Fin 3 → ℝ) :
    anti q = Matrix.of ![![0, -q 2, q 1], ![q 2, 0, -q 0], ![-q 1, q 0, 0]] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Extracts the axial vector `axl(A) = ![-A 1 2, A 0 2, -A 0 1]` from a `3 × 3` real matrix. -/
def axl : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun A := fun i ↦
    match i with
    | 0 => -A 1 2
    | 1 => A 0 2
    | 2 => -A 0 1
  map_add' A B := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c A := by ext i; fin_cases i <;> simp

/-- Definitional unfolding of `axl`. -/
theorem axl_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    axl A = fun i ↦
      match i with
      | 0 => -A 1 2
      | 1 => A 0 2
      | 2 => -A 0 1 := by rfl

@[simp, grind =]
theorem axl_apply (A : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) :
    axl A i =
      match i with
      | 0 => -A 1 2
      | 1 => A 0 2
      | 2 => -A 0 1 := by rfl

/-- Explicit vector-literal representation of `axl A`. -/
theorem axl_eq_vecCons (A : Matrix (Fin 3) (Fin 3) ℝ) :
    axl A = ![-A 1 2, A 0 2, -A 0 1] := by
  ext i; fin_cases i <;> rfl

/-- Every matrix `anti q` is skew-symmetric. -/
@[simp, grind =]
theorem anti_isSkew (q : Fin 3 → ℝ) : (anti q)ᵀ = -anti q := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `axl` is a left inverse to `anti`. -/
@[simp, grind =]
theorem axl_anti (q : Fin 3 → ℝ) : axl (anti q) = q := by
  ext i; fin_cases i <;> simp

/-- On skew-symmetric `3 × 3` matrices `Aᵀ = -A`, `anti` is a left inverse to `axl`. -/
theorem anti_axl {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : Aᵀ = -A) : anti (axl A) = A := by
  have hAt : ∀ i j, A j i = -A i j := fun i j ↦ by
    simpa only [transpose_apply, Matrix.neg_apply] using congrFun (congrFun hA i) j
  have hdiag : ∀ i, A i i = 0 := fun i ↦ by linarith [hAt i i]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.reduceFinMk, Fin.mk_one, Fin.zero_eta, Fin.isValue, anti_apply, axl_apply,
      neg_neg] <;>
    first | exact (hdiag _).symm | exact (hAt _ _).symm

/-- `anti` is injective. -/
theorem anti_injective : Function.Injective anti := by
  intro p q h; exact by simpa using congrArg axl h

@[simp, grind =]
theorem anti_eq_zero_iff (q : Fin 3 → ℝ) : anti q = 0 ↔ q = 0 := by
  simpa using anti_injective.eq_iff (a := q) (b := 0)

/-- `anti q` has zero trace. -/
@[simp, grind =]
theorem trace_anti (q : Fin 3 → ℝ) : (anti q).trace = 0 := by
  simp [Matrix.trace, Fin.sum_univ_three]

/-- `anti q` has zero determinant. -/
@[simp, grind =]
theorem det_anti (q : Fin 3 → ℝ) : (anti q).det = 0 := by
  rw [Matrix.det_fin_three]; simp; ring

/-- Left multiplication by `anti q` realizes the vector cross product `q ⨯₃ x`. -/
theorem anti_mulVec_eq_cross (q x : Fin 3 → ℝ) : anti q *ᵥ x = q ⨯₃ x := by
  ext i; rw [cross_apply]
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- Right multiplication by `anti q` realizes the vector cross product `x ⨯₃ q`. -/
theorem vecMul_anti_eq_cross (x q : Fin 3 → ℝ) : x ᵥ* anti q = x ⨯₃ q := by
  ext j; rw [cross_apply]
  fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three] <;> ring

@[simp, grind =]
theorem anti_mulVec_self (q : Fin 3 → ℝ) : anti q *ᵥ q = 0 := by
  rw [anti_mulVec_eq_cross, cross_self]

@[simp, grind =]
theorem vecMul_anti_self (q : Fin 3 → ℝ) : q ᵥ* anti q = 0 := by
  rw [vecMul_anti_eq_cross, cross_self]

/-- Squared Frobenius norm of `anti q` equals `2 * ∑ i, q i ^ 2`. -/
theorem frobenius_norm_sq_anti (q : Fin 3 → ℝ) : ‖anti q‖ ^ 2 = 2 * ∑ i : Fin 3, q i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
  simp only [Fin.sum_univ_three, anti_apply, sq]; ring

/-- Frobenius inner product of `anti p` and `anti q` equals `2 * (p ⬝ᵥ q)`. -/
theorem inner_anti_anti (p q : Fin 3 → ℝ) : ⟪anti p, anti q⟫_ℝ = 2 * (p ⬝ᵥ q) := by
  rw [frobenius_real_inner_eq_sum_mul]
  simp only [Fin.sum_univ_three, anti_apply, vec3_dotProduct]; ring

/-- Product identity `anti p * anti q = vecMulVec q p - (p ⬝ᵥ q) • 1`. -/
theorem anti_mul_anti (p q : Fin 3 → ℝ) :
    anti p * anti q = Matrix.vecMulVec q p - (p ⬝ᵥ q) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.vecMulVec, vec3_dotProduct, Fin.sum_univ_three] <;> ring

/-- Lie-algebra isomorphism identity `[anti p, anti q] = anti (p ⨯₃ q)`. -/
theorem anti_cross_comm (p q : Fin 3 → ℝ) :
    anti p * anti q - anti q * anti p = anti (p ⨯₃ q) := by
  ext i j; rw [cross_apply]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- `Matrix.infinitesimalStrain (anti q) = 0`. -/
@[simp, grind =]
theorem infinitesimalStrain_anti (q : Fin 3 → ℝ) : Matrix.infinitesimalStrain (anti q) = 0 :=
  Matrix.infinitesimalStrain_eq_zero_of_transpose_eq_neg (anti_isSkew q)

/-- `Matrix.infinitesimalRotation (anti q) = anti q`. -/
@[simp, grind =]
theorem infinitesimalRotation_anti (q : Fin 3 → ℝ) :
    Matrix.infinitesimalRotation (anti q) = anti q :=
  Matrix.infinitesimalRotation_eq_self_of_transpose_eq_neg (anti_isSkew q)

end AxialAnti

/-! ### Matrix Cross-Product Operations -/

section MatrixCrossProduct

/-- Columnwise cross product `q × M` of a `3`-vector `q` and a `3 × n` matrix `M`, defined by
`anti q * M`. -/
def vecCrossMat {n : Type*} (q : Fin 3 → ℝ) (M : Matrix (Fin 3) n ℝ) : Matrix (Fin 3) n ℝ :=
  anti q * M

/-- Definitional unfolding of `vecCrossMat`. -/
theorem vecCrossMat_def {n : Type*} (q : Fin 3 → ℝ) (M : Matrix (Fin 3) n ℝ) :
    vecCrossMat q M = anti q * M := by rfl

@[simp, grind =]
theorem vecCrossMat_apply {n : Type*} (q : Fin 3 → ℝ) (M : Matrix (Fin 3) n ℝ) (i : Fin 3)
    (j : n) : vecCrossMat q M i j = (q ⨯₃ fun k ↦ M k j) i := by
  rw [vecCrossMat_def, ← anti_mulVec_eq_cross]; rfl

/-- Each column `j` of `vecCrossMat q M` equals the cross product of `q` with column `j` of
`M`. -/
theorem vecCrossMat_col {n : Type*} (q : Fin 3 → ℝ) (M : Matrix (Fin 3) n ℝ) (j : n) :
    (fun i ↦ vecCrossMat q M i j) = q ⨯₃ fun i ↦ M i j := by
  ext i; rw [vecCrossMat_apply]

/-- Row `j` of `(vecCrossMat q M)ᵀ` equals `q ⨯₃ Mᵀ j`. -/
theorem transpose_vecCrossMat_apply {n : Type*} (q : Fin 3 → ℝ) (M : Matrix (Fin 3) n ℝ)
    (j : n) : (vecCrossMat q M)ᵀ j = q ⨯₃ Mᵀ j :=
  vecCrossMat_col q M j

@[simp, grind =]
theorem vecCrossMat_zero_left {n : Type*} (M : Matrix (Fin 3) n ℝ) : vecCrossMat 0 M = 0 := by
  rw [vecCrossMat_def, map_zero, Matrix.zero_mul]

@[simp, grind =]
theorem vecCrossMat_zero_right {n : Type*} (q : Fin 3 → ℝ) :
    vecCrossMat q (0 : Matrix (Fin 3) n ℝ) = 0 := by
  rw [vecCrossMat_def, Matrix.mul_zero]

/-- `vecCrossMat` is additive in the vector argument. -/
theorem vecCrossMat_add_left {n : Type*} (q₁ q₂ : Fin 3 → ℝ) (M : Matrix (Fin 3) n ℝ) :
    vecCrossMat (q₁ + q₂) M = vecCrossMat q₁ M + vecCrossMat q₂ M := by
  rw [vecCrossMat_def, map_add, Matrix.add_mul, vecCrossMat_def, vecCrossMat_def]

/-- `vecCrossMat` is additive in the matrix argument. -/
theorem vecCrossMat_add_right {n : Type*} (q : Fin 3 → ℝ) (M₁ M₂ : Matrix (Fin 3) n ℝ) :
    vecCrossMat q (M₁ + M₂) = vecCrossMat q M₁ + vecCrossMat q M₂ := by
  rw [vecCrossMat_def, Matrix.mul_add, vecCrossMat_def, vecCrossMat_def]

/-- `vecCrossMat` respects subtraction in the vector argument. -/
theorem vecCrossMat_sub_left {n : Type*} (q₁ q₂ : Fin 3 → ℝ) (M : Matrix (Fin 3) n ℝ) :
    vecCrossMat (q₁ - q₂) M = vecCrossMat q₁ M - vecCrossMat q₂ M := by
  rw [vecCrossMat_def, map_sub, Matrix.sub_mul, vecCrossMat_def, vecCrossMat_def]

/-- `vecCrossMat` respects subtraction in the matrix argument. -/
theorem vecCrossMat_sub_right {n : Type*} (q : Fin 3 → ℝ) (M₁ M₂ : Matrix (Fin 3) n ℝ) :
    vecCrossMat q (M₁ - M₂) = vecCrossMat q M₁ - vecCrossMat q M₂ := by
  rw [vecCrossMat_def, Matrix.mul_sub, vecCrossMat_def, vecCrossMat_def]

/-- `vecCrossMat` respects negation in the vector argument. -/
theorem vecCrossMat_neg_left {n : Type*} (q : Fin 3 → ℝ) (M : Matrix (Fin 3) n ℝ) :
    vecCrossMat (-q) M = -vecCrossMat q M := by
  rw [vecCrossMat_def, map_neg, Matrix.neg_mul, vecCrossMat_def]

/-- `vecCrossMat` respects negation in the matrix argument. -/
theorem vecCrossMat_neg_right {n : Type*} (q : Fin 3 → ℝ) (M : Matrix (Fin 3) n ℝ) :
    vecCrossMat q (-M) = -vecCrossMat q M := by
  rw [vecCrossMat_def, Matrix.mul_neg, vecCrossMat_def]

/-- `vecCrossMat` respects scalar multiplication in the vector argument. -/
theorem vecCrossMat_smul_left {n : Type*} (c : ℝ) (q : Fin 3 → ℝ) (M : Matrix (Fin 3) n ℝ) :
    vecCrossMat (c • q) M = c • vecCrossMat q M := by
  rw [vecCrossMat_def, map_smul, Matrix.smul_mul, vecCrossMat_def]

/-- `vecCrossMat` respects scalar multiplication in the matrix argument. -/
theorem vecCrossMat_smul_right {n : Type*} (q : Fin 3 → ℝ) (c : ℝ) (M : Matrix (Fin 3) n ℝ) :
    vecCrossMat q (c • M) = c • vecCrossMat q M := by
  rw [vecCrossMat_def, Matrix.mul_smul, vecCrossMat_def]

@[simp, grind =]
theorem vecCrossMat_one (q : Fin 3 → ℝ) : vecCrossMat q 1 = anti q := by
  rw [vecCrossMat_def, Matrix.mul_one]

/-- Rowwise matrix cross product `M × qᵀ` of an `n × 3` matrix `M` with a `3`-vector `q`,
defined by `-(vecCrossMat q Mᵀ)ᵀ`. -/
def matTransposeCrossVec {n : Type*} (M : Matrix n (Fin 3) ℝ) (q : Fin 3 → ℝ) :
    Matrix n (Fin 3) ℝ :=
  -(vecCrossMat q Mᵀ)ᵀ

/-- Definitional unfolding of `matTransposeCrossVec`. -/
theorem matTransposeCrossVec_def {n : Type*} (M : Matrix n (Fin 3) ℝ) (q : Fin 3 → ℝ) :
    matTransposeCrossVec M q = -(vecCrossMat q Mᵀ)ᵀ := by rfl

/-- `matTransposeCrossVec M q` equals `M * anti q`. -/
theorem matTransposeCrossVec_eq_mul_anti {n : Type*} (M : Matrix n (Fin 3) ℝ) (q : Fin 3 → ℝ) :
    matTransposeCrossVec M q = M * anti q := by
  rw [matTransposeCrossVec_def, vecCrossMat_def, transpose_mul, transpose_transpose, anti_isSkew,
    Matrix.mul_neg, neg_neg]

@[simp, grind =]
theorem matTransposeCrossVec_apply {n : Type*} (M : Matrix n (Fin 3) ℝ) (q : Fin 3 → ℝ)
    (i : n) (j : Fin 3) : matTransposeCrossVec M q i j = (M i ⨯₃ q) j := by
  rw [matTransposeCrossVec_eq_mul_anti, ← vecMul_anti_eq_cross]; rfl

/-- Row `i` of `matTransposeCrossVec M q` equals `M i ⨯₃ q`. -/
theorem matTransposeCrossVec_row {n : Type*} (M : Matrix n (Fin 3) ℝ) (q : Fin 3 → ℝ) (i : n) :
    matTransposeCrossVec M q i = M i ⨯₃ q := by
  ext j; rw [matTransposeCrossVec_apply]

/-- On transposes, `matTransposeCrossVec Mᵀ q = -(vecCrossMat q M)ᵀ`. -/
theorem matTransposeCrossVec_transpose {n : Type*} (M : Matrix (Fin 3) n ℝ) (q : Fin 3 → ℝ) :
    matTransposeCrossVec Mᵀ q = -(vecCrossMat q M)ᵀ := by
  rw [matTransposeCrossVec_def, transpose_transpose]

/-- Transpose of `vecCrossMat q M` expressed via `matTransposeCrossVec`. -/
theorem transpose_vecCrossMat {n : Type*} (q : Fin 3 → ℝ) (M : Matrix (Fin 3) n ℝ) :
    (vecCrossMat q M)ᵀ = -matTransposeCrossVec Mᵀ q := by
  rw [matTransposeCrossVec_transpose, neg_neg]

/-- Transpose of `matTransposeCrossVec M q` expressed via `vecCrossMat`. -/
theorem transpose_matTransposeCrossVec {n : Type*} (M : Matrix n (Fin 3) ℝ) (q : Fin 3 → ℝ) :
    (matTransposeCrossVec M q)ᵀ = -vecCrossMat q Mᵀ := by
  rw [matTransposeCrossVec_def, transpose_neg, transpose_transpose]

@[simp, grind =]
theorem matTransposeCrossVec_zero_left {n : Type*} (q : Fin 3 → ℝ) :
    matTransposeCrossVec (0 : Matrix n (Fin 3) ℝ) q = 0 := by
  rw [matTransposeCrossVec_eq_mul_anti, Matrix.zero_mul]

@[simp, grind =]
theorem matTransposeCrossVec_zero_right {n : Type*} (M : Matrix n (Fin 3) ℝ) :
    matTransposeCrossVec M 0 = 0 := by
  rw [matTransposeCrossVec_eq_mul_anti, map_zero, Matrix.mul_zero]

/-- `matTransposeCrossVec` is additive in the matrix argument. -/
theorem matTransposeCrossVec_add_left {n : Type*} (M₁ M₂ : Matrix n (Fin 3) ℝ) (q : Fin 3 → ℝ) :
    matTransposeCrossVec (M₁ + M₂) q =
      matTransposeCrossVec M₁ q + matTransposeCrossVec M₂ q := by
  rw [matTransposeCrossVec_eq_mul_anti, Matrix.add_mul, matTransposeCrossVec_eq_mul_anti,
    matTransposeCrossVec_eq_mul_anti]

/-- `matTransposeCrossVec` is additive in the vector argument. -/
theorem matTransposeCrossVec_add_right {n : Type*} (M : Matrix n (Fin 3) ℝ) (q₁ q₂ : Fin 3 → ℝ) :
    matTransposeCrossVec M (q₁ + q₂) =
      matTransposeCrossVec M q₁ + matTransposeCrossVec M q₂ := by
  rw [matTransposeCrossVec_eq_mul_anti, map_add, Matrix.mul_add, matTransposeCrossVec_eq_mul_anti,
    matTransposeCrossVec_eq_mul_anti]

/-- `matTransposeCrossVec` respects subtraction in the matrix argument. -/
theorem matTransposeCrossVec_sub_left {n : Type*} (M₁ M₂ : Matrix n (Fin 3) ℝ) (q : Fin 3 → ℝ) :
    matTransposeCrossVec (M₁ - M₂) q =
      matTransposeCrossVec M₁ q - matTransposeCrossVec M₂ q := by
  rw [matTransposeCrossVec_eq_mul_anti, Matrix.sub_mul, matTransposeCrossVec_eq_mul_anti,
    matTransposeCrossVec_eq_mul_anti]

/-- `matTransposeCrossVec` respects subtraction in the vector argument. -/
theorem matTransposeCrossVec_sub_right {n : Type*} (M : Matrix n (Fin 3) ℝ) (q₁ q₂ : Fin 3 → ℝ) :
    matTransposeCrossVec M (q₁ - q₂) =
      matTransposeCrossVec M q₁ - matTransposeCrossVec M q₂ := by
  rw [matTransposeCrossVec_eq_mul_anti, map_sub, Matrix.mul_sub, matTransposeCrossVec_eq_mul_anti,
    matTransposeCrossVec_eq_mul_anti]

/-- `matTransposeCrossVec` respects scalar multiplication in the matrix argument. -/
theorem matTransposeCrossVec_smul_left {n : Type*} (c : ℝ) (M : Matrix n (Fin 3) ℝ)
    (q : Fin 3 → ℝ) : matTransposeCrossVec (c • M) q = c • matTransposeCrossVec M q := by
  rw [matTransposeCrossVec_eq_mul_anti, Matrix.smul_mul, matTransposeCrossVec_eq_mul_anti]

/-- `matTransposeCrossVec` respects scalar multiplication in the vector argument. -/
theorem matTransposeCrossVec_smul_right {n : Type*} (M : Matrix n (Fin 3) ℝ) (c : ℝ)
    (q : Fin 3 → ℝ) : matTransposeCrossVec M (c • q) = c • matTransposeCrossVec M q := by
  rw [matTransposeCrossVec_eq_mul_anti, map_smul, Matrix.mul_smul, matTransposeCrossVec_eq_mul_anti]

@[simp, grind =]
theorem matTransposeCrossVec_one (q : Fin 3 → ℝ) : matTransposeCrossVec 1 q = anti q := by
  rw [matTransposeCrossVec_eq_mul_anti, Matrix.one_mul]

/-- Associativity `(q₁ × M) q₂ = q₁ × (M q₂)`. -/
theorem vecCrossMat_mulVec {n : Type*} [Fintype n] (q₁ : Fin 3 → ℝ) (M : Matrix (Fin 3) n ℝ)
    (q₂ : n → ℝ) : vecCrossMat q₁ M *ᵥ q₂ = q₁ ⨯₃ (M *ᵥ q₂) := by
  rw [vecCrossMat_def, ← Matrix.mulVec_mulVec, anti_mulVec_eq_cross]

/-- Left vector action `q₁ ᵥ* (q₂ × M) = (q₁ × q₂) ᵥ* M`. -/
theorem vecMul_vecCrossMat {n : Type*} (q₁ q₂ : Fin 3 → ℝ) (M : Matrix (Fin 3) n ℝ) :
    q₁ ᵥ* vecCrossMat q₂ M = (q₁ ⨯₃ q₂) ᵥ* M := by
  rw [vecCrossMat_def, ← Matrix.vecMul_vecMul, vecMul_anti_eq_cross]

/-- Skew-symmetry of left vector action `q₁ ᵥ* (q₂ × M) = -(q₂ ᵥ* (q₁ × M))`. -/
theorem vecMul_vecCrossMat_eq_neg {n : Type*} (q₁ q₂ : Fin 3 → ℝ) (M : Matrix (Fin 3) n ℝ) :
    q₁ ᵥ* vecCrossMat q₂ M = -(q₂ ᵥ* vecCrossMat q₁ M) := by
  rw [vecMul_vecCrossMat, vecMul_vecCrossMat, ← cross_anticomm, Matrix.neg_vecMul]

/-- Scalar triple contraction `q₁ ⬝ᵥ ((q₂ × M) *ᵥ r) = (q₁ × q₂) ⬝ᵥ (M *ᵥ r)`. -/
theorem dotProduct_vecCrossMat_mulVec {n : Type*} [Fintype n] (q₁ q₂ : Fin 3 → ℝ)
    (M : Matrix (Fin 3) n ℝ) (r : n → ℝ) :
    dotProduct q₁ (vecCrossMat q₂ M *ᵥ r) = (q₁ ⨯₃ q₂) ⬝ᵥ (M *ᵥ r) := by
  rw [vecCrossMat_mulVec, triple_product_permutation, triple_product_permutation, dotProduct_comm]

/-- Antisymmetric scalar triple contraction
`q₁ ⬝ᵥ ((q₂ × M) *ᵥ r) = -q₂ ⬝ᵥ ((q₁ × M) *ᵥ r)`. -/
theorem dotProduct_vecCrossMat_mulVec_comm {n : Type*} [Fintype n] (q₁ q₂ : Fin 3 → ℝ)
    (M : Matrix (Fin 3) n ℝ) (r : n → ℝ) :
    dotProduct q₁ (vecCrossMat q₂ M *ᵥ r) = -dotProduct q₂ (vecCrossMat q₁ M *ᵥ r) := by
  rw [dotProduct_vecCrossMat_mulVec, dotProduct_vecCrossMat_mulVec, ← cross_anticomm,
    neg_dotProduct]

/-- Matrix associativity `(q₁ × M) * N = q₁ × (M * N)`. -/
theorem vecCrossMat_mul {k n : Type*} [Fintype k] (q₁ : Fin 3 → ℝ) (M : Matrix (Fin 3) k ℝ)
    (N : Matrix k n ℝ) : vecCrossMat q₁ M * N = vecCrossMat q₁ (M * N) := by
  rw [vecCrossMat_def, Matrix.mul_assoc, vecCrossMat_def]

/-- Transpose contraction `Nᵀ * (q₂ × M) = -(q₂ × N)ᵀ * M`. -/
theorem transpose_mul_vecCrossMat {n m : Type*} (N : Matrix (Fin 3) n ℝ) (q₂ : Fin 3 → ℝ)
    (M : Matrix (Fin 3) m ℝ) : Nᵀ * vecCrossMat q₂ M = -(vecCrossMat q₂ N)ᵀ * M := by
  rw [vecCrossMat_def, vecCrossMat_def, transpose_mul, anti_isSkew, Matrix.mul_neg, neg_neg,
    Matrix.mul_assoc]

/-- Transpose contraction `Nᵀ * (q₂ × M) = (Nᵀ × q₂ᵀ) * M`. -/
theorem transpose_mul_vecCrossMat_eq {n m : Type*} (N : Matrix (Fin 3) n ℝ) (q₂ : Fin 3 → ℝ)
    (M : Matrix (Fin 3) m ℝ) : Nᵀ * vecCrossMat q₂ M = matTransposeCrossVec Nᵀ q₂ * M := by
  rw [transpose_mul_vecCrossMat, matTransposeCrossVec_transpose]

/-- Associative bridge `N * (q₂ × M) = (N × q₂ᵀ) * M`. -/
theorem mul_vecCrossMat_eq_matTransposeCrossVec_mul {n m : Type*} (N : Matrix n (Fin 3) ℝ)
    (q₂ : Fin 3 → ℝ) (M : Matrix (Fin 3) m ℝ) :
    N * vecCrossMat q₂ M = matTransposeCrossVec N q₂ * M := by
  rw [vecCrossMat_def, matTransposeCrossVec_eq_mul_anti, Matrix.mul_assoc]

/-- Representation `anti ϑ = vecCrossMat ϑ 1`. -/
theorem anti_eq_vecCrossMat_one (ϑ : Fin 3 → ℝ) : anti ϑ = vecCrossMat ϑ 1 :=
  (vecCrossMat_one ϑ).symm

/-- Representation `anti ϑ = matTransposeCrossVec 1 ϑ`. -/
theorem anti_eq_matTransposeCrossVec_one (ϑ : Fin 3 → ℝ) :
    anti ϑ = matTransposeCrossVec 1 ϑ :=
  (matTransposeCrossVec_one ϑ).symm

/-- Columnwise cross product commutes with appending a third vector column. -/
theorem vecCrossMat_appendCol (q : Fin 3 → ℝ) (M : Matrix (Fin 3) (Fin 2) ℝ) (v : Fin 3 → ℝ) :
    vecCrossMat q (appendCol M v) = appendCol (vecCrossMat q M) (q ⨯₃ v) := by
  rw [vecCrossMat_def, mul_appendCol, anti_mulVec_eq_cross, vecCrossMat_def]

/-- Columnwise cross product commutes with appending a zero third column. -/
theorem vecCrossMat_appendZero (q : Fin 3 → ℝ) (M : Matrix (Fin 3) (Fin 2) ℝ) :
    vecCrossMat q (appendZero M) = appendZero (vecCrossMat q M) := by
  simpa [appendZero_def] using vecCrossMat_appendCol q M 0

end MatrixCrossProduct

/-! ### Orthogonal Cartan Decomposition of `gl(n)` -/

section CartanDecomposition

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Orthogonal Cartan decomposition of a square real matrix into its traceless symmetric
(`deviatoric (infinitesimalStrain X)`), skew-symmetric (`infinitesimalRotation X`), and
spherical (`((card n)⁻¹ * tr X) • 1`) components. -/
theorem cartan_decomp (X : Matrix n n ℝ) :
    X = Elasticity.deviatoric (Matrix.infinitesimalStrain X) + Matrix.infinitesimalRotation X +
      (((Fintype.card n : ℝ)⁻¹ * X.trace) • (1 : Matrix n n ℝ)) := by
  rw [Elasticity.deviatoric_def, Matrix.trace_infinitesimalStrain, smul_smul]
  have hsum := Matrix.infinitesimalStrain_add_infinitesimalRotation X
  ext i j
  have hij := congrFun (congrFun hsum i) j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
  linarith

/-- The traceless symmetric and skew-symmetric Cartan components are Frobenius-orthogonal. -/
theorem frobenius_inner_deviatoric_infinitesimalStrain_infinitesimalRotation (X : Matrix n n ℝ) :
    ⟪Elasticity.deviatoric (Matrix.infinitesimalStrain X),
      Matrix.infinitesimalRotation X⟫_ℝ = 0 := by
  rw [frobenius_real_inner_eq_sum_mul]
  have hS : (Elasticity.deviatoric (Matrix.infinitesimalStrain X)).IsSymm :=
    Elasticity.isSymm_deviatoric (Matrix.isSymm_infinitesimalStrain X)
  have hA : (Matrix.infinitesimalRotation X)ᵀ = -Matrix.infinitesimalRotation X :=
    Matrix.transpose_infinitesimalRotation X
  have hneg :
      ∑ i : n, ∑ j : n,
        Elasticity.deviatoric (Matrix.infinitesimalStrain X) i j *
          Matrix.infinitesimalRotation X i j =
      -(∑ i : n, ∑ j : n,
        Elasticity.deviatoric (Matrix.infinitesimalStrain X) i j *
          Matrix.infinitesimalRotation X i j) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hAij : Matrix.infinitesimalRotation X j i = -Matrix.infinitesimalRotation X i j := by
      simpa only [transpose_apply, Matrix.neg_apply] using congrFun (congrFun hA i) j
    rw [hS.apply j i, hAij]; ring
  linarith

/-- The traceless symmetric and spherical Cartan components are Frobenius-orthogonal. -/
theorem frobenius_inner_deviatoric_infinitesimalStrain_spherical (X : Matrix n n ℝ) :
    ⟪Elasticity.deviatoric (Matrix.infinitesimalStrain X),
      ((Fintype.card n : ℝ)⁻¹ * X.trace) • (1 : Matrix n n ℝ)⟫_ℝ = 0 := by
  cases isEmpty_or_nonempty n with
  | inl _ => simp [Subsingleton.elim X 0]
  | inr _ =>
    rw [real_inner_comm, frobenius_inner_smul_left, RCLike.conj_to_real,
      Elasticity.frobenius_inner_one_deviatoric, mul_zero]

/-- The skew-symmetric and spherical Cartan components are Frobenius-orthogonal. -/
theorem frobenius_inner_infinitesimalRotation_spherical (X : Matrix n n ℝ) :
    ⟪Matrix.infinitesimalRotation X,
      ((Fintype.card n : ℝ)⁻¹ * X.trace) • (1 : Matrix n n ℝ)⟫_ℝ = 0 := by
  rw [real_inner_comm, frobenius_inner_smul_left, RCLike.conj_to_real,
    frobenius_real_inner_eq_sum_mul]
  have htr :
      ∑ i : n, ∑ j : n, (1 : Matrix n n ℝ) i j * Matrix.infinitesimalRotation X i j =
        (Matrix.infinitesimalRotation X).trace := by
    simp only [Matrix.trace, Matrix.diag_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [htr, Matrix.trace_infinitesimalRotation, mul_zero]

/-- Three-way Frobenius Pythagorean identity for the Cartan decomposition of `X : Matrix n n ℝ`. -/
theorem frobenius_norm_sq_cartan (X : Matrix n n ℝ) :
    ‖X‖ ^ 2 = ‖Elasticity.deviatoric (Matrix.infinitesimalStrain X)‖ ^ 2 +
      ‖Matrix.infinitesimalRotation X‖ ^ 2 + (Fintype.card n : ℝ)⁻¹ * X.trace ^ 2 := by
  cases isEmpty_or_nonempty n with
  | inl _ => simp [Subsingleton.elim X 0]
  | inr _ =>
    rw [Matrix.frobenius_norm_sq_eq_infinitesimalStrain_add_infinitesimalRotation X,
      Elasticity.frobenius_norm_sq_eq_trace_add_deviatoric (Matrix.infinitesimalStrain X),
      Matrix.trace_infinitesimalStrain]
    ring

/-- Norm-of-summands form of the three-way Frobenius Pythagorean identity for `cartan_decomp`. -/
theorem frobenius_norm_sq_cartan_norm (X : Matrix n n ℝ) :
    ‖X‖ ^ 2 = ‖Elasticity.deviatoric (Matrix.infinitesimalStrain X)‖ ^ 2 +
      ‖Matrix.infinitesimalRotation X‖ ^ 2 +
      ‖((Fintype.card n : ℝ)⁻¹ * X.trace) • (1 : Matrix n n ℝ)‖ ^ 2 := by
  rw [frobenius_norm_sq_cartan, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  cases isEmpty_or_nonempty n with
  | inl _ => simp [Subsingleton.elim X 0]
  | inr _ =>
    have h1 : ‖(1 : Matrix n n ℝ)‖ ^ 2 = (Fintype.card n : ℝ) := by
      rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
      have hrow : ∀ i : n, ∑ j : n, (1 : Matrix n n ℝ) i j * (1 : Matrix n n ℝ) i j = 1 :=
        fun i ↦ by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [Ne.symm hji]
          · intro hi; exact absurd (Finset.mem_univ i) hi
      simp [hrow]
    have hd : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [h1]; field_simp [hd]

/-- Specialization of `frobenius_norm_sq_cartan` to `3 × 3` matrices. -/
theorem frobenius_norm_sq_cartan_fin3 (X : Matrix (Fin 3) (Fin 3) ℝ) :
    ‖X‖ ^ 2 = ‖Elasticity.deviatoric (Matrix.infinitesimalStrain X)‖ ^ 2 +
      ‖Matrix.infinitesimalRotation X‖ ^ 2 + (1 / 3 : ℝ) * X.trace ^ 2 := by
  simpa using frobenius_norm_sq_cartan X

end CartanDecomposition

end Papers.arxiv_2208_04574

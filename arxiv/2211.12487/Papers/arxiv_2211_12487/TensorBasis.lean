module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doruk Aksoy, David J. Gorsich, Shravan
   Veerapaneni, Alex A. Gorodetsky, "An Incremental Tensor Train Decomposition Algorithm",
   arXiv:2211.12487, https://arxiv.org/abs/2211.12487, DOI: https://doi.org/10.1137/22m1537734.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.TensorProduct.TensorTrain
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Tensor Train Unfolding Optimality, Block Core Expansion, and Orthogonal Residuals

Foundational matrix and tensor-train operations for incremental core expansion under standard Lean
axioms, built on canonical `PaperLib` carriers (`Matrix.frobeniusNorm`, `Matrix.ttUnfold`,
`Matrix.truncatedSVD`, and `Matrix.IsOrthonormalCols`):

1. Positivity and reindexing isometry properties for multi-mode tensor and matrix Frobenius norms,
   together with Eckart–Young–Mirsky rank-`r` unfolding optimality (`ttUnfold_eckart_young`).
2. Orthonormal column augmentation (`appendCols`), row stacking (`appendRows`), zero-padding of
   left bond dimensions (`padMatrixRows`, `padCoreRows`), and upper-block-triangular cancellation
   lemmas preserving `Matrix.IsOrthonormalCols` and prior tensor contractions.
3. Orthogonal residual projection (`orthResidual`), norm contractivity
   (`frobenius_norm_orthResidual_le`, `frobenius_norm_transpose_mul_le`), and Pythagorean Frobenius
   identities (`pythagoras_orthCols_add`, `pythagoras_orthCols_sub`).

## Main declarations

* `Papers.arxiv_2211_12487.frobeniusNorm_pos_of_ne_zero`,
  `Papers.arxiv_2211_12487.frobenius_norm_sq_eq_sum_sq`,
  `Papers.arxiv_2211_12487.frobenius_norm_sq_reindexed`,
  `Papers.arxiv_2211_12487.ttUnfold_eckart_young`
* `Papers.arxiv_2211_12487.appendCols`, `Papers.arxiv_2211_12487.appendRows`,
  `Papers.arxiv_2211_12487.padMatrixRows`, `Papers.arxiv_2211_12487.padCoreRows`,
  `Papers.arxiv_2211_12487.isOrthonormalCols_appendCols`,
  `Papers.arxiv_2211_12487.isOrthonormalCols_padCoreRows`,
  `Papers.arxiv_2211_12487.mul_upperBlock_castAdd`,
  `Papers.arxiv_2211_12487.mul_padMatrixRows`
* `Papers.arxiv_2211_12487.orthResidual`,
  `Papers.arxiv_2211_12487.orthResidual_add_proj`,
  `Papers.arxiv_2211_12487.transpose_mul_orthResidual`,
  `Papers.arxiv_2211_12487.pythagoras_orthCols_add`,
  `Papers.arxiv_2211_12487.pythagoras_orthCols_sub`,
  `Papers.arxiv_2211_12487.frobenius_norm_orthResidual_le`,
  `Papers.arxiv_2211_12487.frobenius_norm_transpose_mul_le`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2211.12487`):
* Section 2.1 (`\label{sec:tt}`, `\eqref{eq:deltasvd}`, `\eqref{eq:ttcoresstep1}`–
  `\eqref{eq:tt_core_reshape}`)
* Section 3.1 (`\eqref{eq:first_resid}`, `\eqref{eq:coreexpansion}`, `\eqref{eq:ukpad}`)
* Section 3.2 (`\eqref{eq:updatedslices}`, `\eqref{eq:updateequalitydcores}`)

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2211_12487

open scoped Matrix Matrix.Norms.Frobenius Kronecker InnerProductSpace
open Matrix

/-! ### 1. Multi-mode tensor Frobenius norms and mode-`k` unfoldings -/

section ModeUnfolding

/-- A nonzero real multi-mode tensor has strictly positive `Matrix.frobeniusNorm`. -/
theorem frobeniusNorm_pos_of_ne_zero {d : ℕ} {n : Fin d → ℕ}
    {A : ((p : Fin d) → Fin (n p)) → ℝ} (hA : A ≠ 0) :
    0 < Matrix.frobeniusNorm A :=
  lt_of_le_of_ne (Matrix.frobeniusNorm_nonneg A)
    (Ne.symm ((Matrix.frobeniusNorm_eq_zero A).not.mpr hA))

/-- Squared Frobenius norm of a real multi-mode tensor equals the sum of squared entries. -/
theorem sq_frobeniusNorm_eq_sum_sq {d : ℕ} {n : Fin d → ℕ}
    (A : ((p : Fin d) → Fin (n p)) → ℝ) :
    Matrix.frobeniusNorm A ^ 2 = ∑ i : (p : Fin d) → Fin (n p), (A i) ^ 2 := by
  rw [Matrix.sq_frobeniusNorm, Matrix.frobeniusInner_def]
  exact Finset.sum_congr rfl fun i _ ↦ (sq (A i)).symm

/-- Squared matrix Frobenius norm equals the double sum of squared entries. -/
theorem frobenius_norm_sq_eq_sum_sq {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) :
    ‖M‖ ^ 2 = ∑ i : m, ∑ j : n, (M i j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (M i j)).symm

/-- Reindexing matrix rows and columns by equivalences preserves the squared Frobenius norm. -/
theorem frobenius_norm_sq_reindexed {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    (e₁ : m₁ ≃ m₂) (e₂ : n₁ ≃ n₂) (M : Matrix m₂ n₂ ℝ) :
    ‖M.submatrix e₁ e₂‖ ^ 2 = ‖M‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq]
  simp only [Matrix.submatrix_apply]
  rw [e₁.sum_comp (fun x ↦ ∑ j : n₁, (M x (e₂ j)) ^ 2)]
  exact Finset.sum_congr rfl fun x _ ↦ e₂.sum_comp (fun y ↦ (M x y) ^ 2)

/-- Reindexing matrix rows and columns by equivalences preserves the Frobenius norm. -/
theorem frobenius_norm_reindexed {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    (e₁ : m₁ ≃ m₂) (e₂ : n₁ ≃ n₂) (M : Matrix m₂ n₂ ℝ) :
    ‖M.submatrix e₁ e₂‖ = ‖M‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (frobenius_norm_sq_reindexed e₁ e₂ M)

/-- Eckart–Young–Mirsky optimality for mode-`k` tensor unfoldings: for any `d`-mode real tensor `Y`,
cut `k ≤ d`, and target rank `r`, the rank-`r` truncated SVD of `Matrix.ttUnfold k hk Y` has rank
at most `r`, attains the exact Frobenius tail singular-value norm, and minimizes the Frobenius
approximation error over all matrices of rank at most `r`. -/
theorem ttUnfold_eckart_young {d : ℕ} {n : Fin d → ℕ} (k : ℕ) (hk : k ≤ d)
    (Y : ((p : Fin d) → Fin (n p)) → ℝ) (r : ℕ) :
    let Yk := Matrix.ttUnfold k hk Y
    (Yk.truncatedSVD r).rank ≤ r ∧
      ‖Yk - Yk.truncatedSVD r‖ =
        Real.sqrt (∑ j ∈ Finset.univ.filter
            (fun j : Fin (min (Fintype.card (TTSuffixIdx n k))
              (Fintype.card (TTPrefixIdx n k hk))) ↦ r ≤ (j : ℕ)),
          ((toEuclideanLin Yk).singularValues j) ^ 2) ∧
      ∀ B : Matrix (TTPrefixIdx n k hk) (TTSuffixIdx n k) ℝ, B.rank ≤ r →
        ‖Yk - Yk.truncatedSVD r‖ ≤ ‖Yk - B‖ := by
  intro Yk
  refine ⟨Yk.rank_truncatedSVD_le r, ?_, fun B hB ↦ ?_⟩
  · refine ((Real.sqrt_eq_iff_eq_sq
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (norm_nonneg _)).mpr ?_).symm
    exact (Yk.frobenius_norm_sub_truncatedSVD_sq r).symm
  · refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [Yk.frobenius_norm_sub_truncatedSVD_sq r]
    exact Yk.sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le hB

end ModeUnfolding

/-! ### 2. Block augmentation, zero-padding, orthonormality, and Pythagorean splitting -/

section OrthogonalAlgebra

/-- Horizontal concatenation `[A, B]` of `A : Matrix m (Fin r₁) ℝ` and `B : Matrix m (Fin r₂) ℝ`
indexed over `Fin (r₁ + r₂)`. -/
def appendCols {m : Type*} {r₁ r₂ : ℕ} (A : Matrix m (Fin r₁) ℝ) (B : Matrix m (Fin r₂) ℝ) :
    Matrix m (Fin (r₁ + r₂)) ℝ :=
  (Matrix.fromCols A B).submatrix id finSumFinEquiv.symm

/-- Definitional formula for `appendCols`. -/
theorem appendCols_def {m : Type*} {r₁ r₂ : ℕ}
    (A : Matrix m (Fin r₁) ℝ) (B : Matrix m (Fin r₂) ℝ) :
    appendCols A B = (Matrix.fromCols A B).submatrix id finSumFinEquiv.symm := by rfl

@[simp, grind =]
theorem appendCols_apply_castAdd {m : Type*} {r₁ r₂ : ℕ}
    (A : Matrix m (Fin r₁) ℝ) (B : Matrix m (Fin r₂) ℝ) (i : m) (j : Fin r₁) :
    appendCols A B i (Fin.castAdd r₂ j) = A i j := by
  rw [appendCols_def, Matrix.submatrix_apply, id_eq,
    show finSumFinEquiv.symm (Fin.castAdd r₂ j) = Sum.inl j from by
      apply finSumFinEquiv.injective; simp]
  rfl

@[simp, grind =]
theorem appendCols_apply_natAdd {m : Type*} {r₁ r₂ : ℕ}
    (A : Matrix m (Fin r₁) ℝ) (B : Matrix m (Fin r₂) ℝ) (i : m) (j : Fin r₂) :
    appendCols A B i (Fin.natAdd r₁ j) = B i j := by
  rw [appendCols_def, Matrix.submatrix_apply, id_eq,
    show finSumFinEquiv.symm (Fin.natAdd r₁ j) = Sum.inr j from by
      apply finSumFinEquiv.injective; simp]
  rfl

/-- Vertical concatenation `[A; B]` of `A : Matrix (Fin r₁) n ℝ` and `B : Matrix (Fin r₂) n ℝ`
indexed over `Fin (r₁ + r₂)`. -/
def appendRows {r₁ r₂ : ℕ} {n : Type*} (A : Matrix (Fin r₁) n ℝ) (B : Matrix (Fin r₂) n ℝ) :
    Matrix (Fin (r₁ + r₂)) n ℝ :=
  (Matrix.fromRows A B).submatrix finSumFinEquiv.symm id

/-- Definitional formula for `appendRows`. -/
theorem appendRows_def {r₁ r₂ : ℕ} {n : Type*}
    (A : Matrix (Fin r₁) n ℝ) (B : Matrix (Fin r₂) n ℝ) :
    appendRows A B = (Matrix.fromRows A B).submatrix finSumFinEquiv.symm id := by rfl

@[simp, grind =]
theorem appendRows_apply_castAdd {r₁ r₂ : ℕ} {n : Type*}
    (A : Matrix (Fin r₁) n ℝ) (B : Matrix (Fin r₂) n ℝ) (i : Fin r₁) (j : n) :
    appendRows A B (Fin.castAdd r₂ i) j = A i j := by
  rw [appendRows_def, Matrix.submatrix_apply, id_eq,
    show finSumFinEquiv.symm (Fin.castAdd r₂ i) = Sum.inl i from by
      apply finSumFinEquiv.injective; simp]
  rfl

@[simp, grind =]
theorem appendRows_apply_natAdd {r₁ r₂ : ℕ} {n : Type*}
    (A : Matrix (Fin r₁) n ℝ) (B : Matrix (Fin r₂) n ℝ) (i : Fin r₂) (j : n) :
    appendRows A B (Fin.natAdd r₁ i) j = B i j := by
  rw [appendRows_def, Matrix.submatrix_apply, id_eq,
    show finSumFinEquiv.symm (Fin.natAdd r₁ i) = Sum.inr i from by
      apply finSumFinEquiv.injective; simp]
  rfl

/-- Transpose of `appendCols A B` equals `appendRows Aᵀ Bᵀ`. -/
theorem transpose_appendCols {m : Type*} {r₁ r₂ : ℕ}
    (A : Matrix m (Fin r₁) ℝ) (B : Matrix m (Fin r₂) ℝ) :
    (appendCols A B)ᵀ = appendRows Aᵀ Bᵀ := by
  ext i j
  refine Fin.addCases (fun a ↦ by simp [Matrix.transpose_apply])
    (fun b ↦ by simp [Matrix.transpose_apply]) i

/-- Block product `[A, B] * [X; Y] = A * X + B * Y` over `Fin (r₁ + r₂)`. -/
theorem appendCols_mul_appendRows {m n : Type*} {r₁ r₂ : ℕ}
    (A : Matrix m (Fin r₁) ℝ) (B : Matrix m (Fin r₂) ℝ)
    (X : Matrix (Fin r₁) n ℝ) (Y : Matrix (Fin r₂) n ℝ) :
    appendCols A B * appendRows X Y = A * X + B * Y := by
  ext i j
  rw [Matrix.mul_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_add]
  simp only [appendCols_apply_castAdd, appendCols_apply_natAdd,
    appendRows_apply_castAdd, appendRows_apply_natAdd]

/-- Block multiplication `[A; B] * X = [A * X; B * X]` over `Fin (r₁ + r₂)`. -/
theorem appendRows_mul {n p : Type*} [Fintype n] {r₁ r₂ : ℕ}
    (A : Matrix (Fin r₁) n ℝ) (B : Matrix (Fin r₂) n ℝ) (X : Matrix n p ℝ) :
    appendRows A B * X = appendRows (A * X) (B * X) := by
  ext i j
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
  · simp [Matrix.mul_apply]
  · simp [Matrix.mul_apply]

/-- Zero-padding a matrix `M : Matrix (Fin rL) n ℝ` vertically with `rAdd` zero rows to form
`[M; 0] : Matrix (Fin (rL + rAdd)) n ℝ`. -/
def padMatrixRows {rL rAdd : ℕ} {n : Type*} (M : Matrix (Fin rL) n ℝ) :
    Matrix (Fin (rL + rAdd)) n ℝ :=
  appendRows M (0 : Matrix (Fin rAdd) n ℝ)

/-- Definitional formula for `padMatrixRows`. -/
theorem padMatrixRows_def {rL rAdd : ℕ} {n : Type*} (M : Matrix (Fin rL) n ℝ) :
    padMatrixRows (rAdd := rAdd) M = appendRows M (0 : Matrix (Fin rAdd) n ℝ) := by rfl

@[simp, grind =]
theorem padMatrixRows_apply_castAdd {rL rAdd : ℕ} {n : Type*}
    (M : Matrix (Fin rL) n ℝ) (i : Fin rL) (j : n) :
    padMatrixRows (rAdd := rAdd) M (Fin.castAdd rAdd i) j = M i j := by
  rw [padMatrixRows_def, appendRows_apply_castAdd]

@[simp, grind =]
theorem padMatrixRows_apply_natAdd {rL rAdd : ℕ} {n : Type*}
    (M : Matrix (Fin rL) n ℝ) (i : Fin rAdd) (j : n) :
    padMatrixRows (rAdd := rAdd) M (Fin.natAdd rL i) j = 0 := by
  rw [padMatrixRows_def, appendRows_apply_natAdd, Matrix.zero_apply]

/-- Appending columns `U_R` orthogonal to `U` preserves `Matrix.IsOrthonormalCols`:
`[U, U_R]ᵀ * [U, U_R] = 1` whenever `Uᵀ * U = 1`, `U_Rᵀ * U_R = 1`, and `Uᵀ * U_R = 0`. -/
theorem isOrthonormalCols_fromCols_of_transpose_mul_eq_zero
    {m r₁ r₂ : Type*} [Fintype m] [DecidableEq r₁] [DecidableEq r₂]
    {U : Matrix m r₁ ℝ} {U_R : Matrix m r₂ ℝ}
    (hU : U.IsOrthonormalCols) (hUR : U_R.IsOrthonormalCols) (horth : Uᵀ * U_R = 0) :
    (Matrix.fromCols U U_R).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff, Matrix.transpose_fromCols, Matrix.fromRows_mul_fromCols]
  have hRU : U_Rᵀ * U = 0 := by
    calc U_Rᵀ * U = (Uᵀ * U_R)ᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = 0 := by rw [horth, Matrix.transpose_zero]
  rw [Matrix.isOrthonormalCols_iff.mp hU, Matrix.isOrthonormalCols_iff.mp hUR, horth, hRU,
    Matrix.fromBlocks_one]

/-- Column orthonormality of `appendCols U U_R` over `Fin (r₁ + r₂)`. -/
theorem isOrthonormalCols_appendCols {m : Type*} [Fintype m] {r₁ r₂ : ℕ}
    {U : Matrix m (Fin r₁) ℝ} {U_R : Matrix m (Fin r₂) ℝ}
    (hU : U.IsOrthonormalCols) (hUR : U_R.IsOrthonormalCols) (horth : Uᵀ * U_R = 0) :
    (appendCols U U_R).IsOrthonormalCols := by
  have hfrom := isOrthonormalCols_fromCols_of_transpose_mul_eq_zero hU hUR horth
  rw [Matrix.isOrthonormalCols_iff] at hfrom ⊢
  ext a b
  have h := congrFun (congrFun hfrom (finSumFinEquiv.symm a)) (finSumFinEquiv.symm b)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
    finSumFinEquiv.symm.injective.eq_iff] at h ⊢
  simpa only [appendCols_def, Matrix.submatrix_apply, id_eq] using h

/-- Pythagorean identity in the Frobenius norm for a matrix `U` with orthonormal columns and a
matrix `E` orthogonal to `U` (`Uᵀ * E = 0`): `‖U * A + E‖_F^2 = ‖A‖_F^2 + ‖E‖_F^2`. -/
theorem pythagoras_orthCols_add
    {m r p : Type*} [Fintype m] [Fintype r] [Fintype p] [DecidableEq r]
    {U : Matrix m r ℝ} (hU : U.IsOrthonormalCols) (A : Matrix r p ℝ) {E : Matrix m p ℝ}
    (horth : Uᵀ * E = 0) :
    ‖U * A + E‖ ^ 2 = ‖A‖ ^ 2 + ‖E‖ ^ 2 := by
  have hinner : ⟪U * A, E⟫_ℝ = 0 := by
    rw [Matrix.frobenius_inner_mul_left_adj, horth, Matrix.frobenius_real_inner_eq_sum_mul]
    simp
  rw [norm_add_sq_real, hinner, mul_zero, add_zero, hU.frobenius_norm_mul_left A]

/-- Stepwise Pythagorean Frobenius identity: if `Y = U * B + E` with `Uᵀ * U = 1` and `Uᵀ * E = 0`,
then for any matrix `B_hat`, `‖Y - U * B_hat‖_F^2 = ‖E‖_F^2 + ‖B - B_hat‖_F^2`. -/
theorem pythagoras_orthCols_sub
    {m r p : Type*} [Fintype m] [Fintype r] [Fintype p] [DecidableEq r]
    {U : Matrix m r ℝ} (hU : U.IsOrthonormalCols) {Y E : Matrix m p ℝ} {B B_hat : Matrix r p ℝ}
    (hY : Y = U * B + E) (horth : Uᵀ * E = 0) :
    ‖Y - U * B_hat‖ ^ 2 = ‖E‖ ^ 2 + ‖B - B_hat‖ ^ 2 := by
  have hdecomp : Y - U * B_hat = U * (B - B_hat) + E := by
    rw [hY, Matrix.mul_sub]; abel
  rw [hdecomp, pythagoras_orthCols_add hU (B - B_hat) horth, add_comm]

/-- Orthogonal residual projection `(1 - U * Uᵀ) * Y` onto the orthogonal complement of the column
space of `U`. -/
def orthResidual {m r p : Type*} [Fintype m] [Fintype r] [DecidableEq m]
    (U : Matrix m r ℝ) (Y : Matrix m p ℝ) : Matrix m p ℝ :=
  (1 - U * Uᵀ) * Y

/-- Definitional formula for `orthResidual`. -/
theorem orthResidual_def {m r p : Type*} [Fintype m] [Fintype r] [DecidableEq m]
    (U : Matrix m r ℝ) (Y : Matrix m p ℝ) :
    orthResidual U Y = (1 - U * Uᵀ) * Y := by rfl

@[simp, grind =]
theorem orthResidual_sub {m r p : Type*} [Fintype m] [Fintype r] [DecidableEq m]
    (U : Matrix m r ℝ) (Y₁ Y₂ : Matrix m p ℝ) :
    orthResidual U (Y₁ - Y₂) = orthResidual U Y₁ - orthResidual U Y₂ := by
  rw [orthResidual_def, orthResidual_def, orthResidual_def, Matrix.mul_sub]

/-- Orthogonal decomposition `U * (Uᵀ * Y) + orthResidual U Y = Y`. -/
theorem orthResidual_add_proj {m r p : Type*} [Fintype m] [Fintype r] [DecidableEq m]
    (U : Matrix m r ℝ) (Y : Matrix m p ℝ) :
    U * (Uᵀ * Y) + orthResidual U Y = Y := by
  rw [orthResidual_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
  abel

/-- Orthogonality of `orthResidual U Y` to `U` when `U` has orthonormal columns. -/
theorem transpose_mul_orthResidual {m r p : Type*} [Fintype m] [Fintype r]
    [DecidableEq m] [DecidableEq r] {U : Matrix m r ℝ} (hU : U.IsOrthonormalCols)
    (Y : Matrix m p ℝ) :
    Uᵀ * orthResidual U Y = 0 := by
  rw [orthResidual_def, ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one,
    ← Matrix.mul_assoc Uᵀ U Uᵀ, Matrix.isOrthonormalCols_iff.mp hU, Matrix.one_mul, sub_self,
    Matrix.zero_mul]

/-- Any matrix of the form `U * M` is annihilated by `orthResidual U` when `U` has orthonormal
columns. -/
@[grind =]
theorem orthResidual_mul_self {m r p : Type*} [Fintype m] [Fintype r]
    [DecidableEq m] [DecidableEq r] {U : Matrix m r ℝ} (hU : U.IsOrthonormalCols)
    (M : Matrix r p ℝ) :
    orthResidual U (U * M) = 0 := by
  rw [orthResidual_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc Uᵀ U M, Matrix.isOrthonormalCols_iff.mp hU, Matrix.one_mul, sub_self]

/-- Frobenius Pythagorean decomposition `‖Y‖_F^2 = ‖Uᵀ * Y‖_F^2 + ‖orthResidual U Y‖_F^2` when `U`
has orthonormal columns. -/
theorem frobenius_norm_sq_eq_proj_add_orthResidual {m r p : Type*}
    [Fintype m] [Fintype r] [Fintype p] [DecidableEq m] [DecidableEq r]
    {U : Matrix m r ℝ} (hU : U.IsOrthonormalCols) (Y : Matrix m p ℝ) :
    ‖Y‖ ^ 2 = ‖Uᵀ * Y‖ ^ 2 + ‖orthResidual U Y‖ ^ 2 := by
  have h := pythagoras_orthCols_add hU (Uᵀ * Y) (transpose_mul_orthResidual hU Y)
  rwa [orthResidual_add_proj] at h

/-- Orthogonal residual projection does not increase the Frobenius norm. -/
theorem frobenius_norm_orthResidual_le {m r p : Type*}
    [Fintype m] [Fintype r] [Fintype p] [DecidableEq m] [DecidableEq r]
    {U : Matrix m r ℝ} (hU : U.IsOrthonormalCols) (Y : Matrix m p ℝ) :
    ‖orthResidual U Y‖ ≤ ‖Y‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_eq_proj_add_orthResidual hU Y]
  linarith [sq_nonneg ‖Uᵀ * Y‖]

/-- Left multiplication by `Uᵀ` for `U` with orthonormal columns does not increase the Frobenius
norm. -/
theorem frobenius_norm_transpose_mul_le {m r p : Type*}
    [Fintype m] [Fintype r] [Fintype p] [DecidableEq r]
    {U : Matrix m r ℝ} (hU : U.IsOrthonormalCols) (Y : Matrix m p ℝ) :
    ‖Uᵀ * Y‖ ≤ ‖Y‖ := by
  classical
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_eq_proj_add_orthResidual hU Y]
  linarith [sq_nonneg ‖orthResidual U Y‖]

/-- Zero-padding the left bond dimension of a reshaped TT-core
`U : Matrix (Fin rL × Fin n) (Fin rR) ℝ` from `rL` to `rL + rAdd`. -/
def padCoreRows {rL rAdd n rR : ℕ} (U : Matrix (Fin rL × Fin n) (Fin rR) ℝ) :
    Matrix (Fin (rL + rAdd) × Fin n) (Fin rR) ℝ :=
  Matrix.of fun ⟨α, i⟩ β ↦
    if h : α.1 < rL then U (⟨α.1, h⟩, i) β else 0

/-- Definitional formula for `padCoreRows`. -/
theorem padCoreRows_def {rL rAdd n rR : ℕ} (U : Matrix (Fin rL × Fin n) (Fin rR) ℝ) :
    padCoreRows (rAdd := rAdd) U =
      Matrix.of fun ⟨α, i⟩ β ↦ if h : α.1 < rL then U (⟨α.1, h⟩, i) β else 0 := by rfl

@[grind =]
theorem padCoreRows_apply_castAdd {rL rAdd n rR : ℕ} (U : Matrix (Fin rL × Fin n) (Fin rR) ℝ)
    (α : Fin rL) (i : Fin n) (β : Fin rR) :
    padCoreRows (rAdd := rAdd) U (Fin.castAdd rAdd α, i) β = U (α, i) β := by
  simp [padCoreRows, α.isLt]

@[grind =]
theorem padCoreRows_apply_natAdd {rL rAdd n rR : ℕ} (U : Matrix (Fin rL × Fin n) (Fin rR) ℝ)
    (α : Fin rAdd) (i : Fin n) (β : Fin rR) :
    padCoreRows (rAdd := rAdd) U (Fin.natAdd rL α, i) β = 0 := by
  have hnot : ¬ (rL + α.1 < rL) := by omega
  simp [padCoreRows, hnot]

@[simp, grind =]
theorem padCoreRows_apply_lt {rL rAdd n rR : ℕ} (U : Matrix (Fin rL × Fin n) (Fin rR) ℝ)
    {α : Fin (rL + rAdd)} (hα : α.1 < rL) (i : Fin n) (β : Fin rR) :
    padCoreRows (rAdd := rAdd) U (α, i) β = U (⟨α.1, hα⟩, i) β := by
  simp [padCoreRows, hα]

@[simp, grind =]
theorem padCoreRows_apply_ge {rL rAdd n rR : ℕ} (U : Matrix (Fin rL × Fin n) (Fin rR) ℝ)
    {α : Fin (rL + rAdd)} (hα : rL ≤ α.1) (i : Fin n) (β : Fin rR) :
    padCoreRows (rAdd := rAdd) U (α, i) β = 0 := by
  have hnot : ¬ α.1 < rL := by omega
  simp [padCoreRows, hnot]

@[simp]
theorem padCoreRows_zero_add {rL n rR : ℕ} (U : Matrix (Fin rL × Fin n) (Fin rR) ℝ) :
    padCoreRows (rAdd := 0) U = U := by
  ext ⟨α, i⟩ β
  simp [padCoreRows]

/-- Zero-padding the left bond dimension preserves orthonormal columns. -/
theorem isOrthonormalCols_padCoreRows {rL rAdd n rR : ℕ}
    {U : Matrix (Fin rL × Fin n) (Fin rR) ℝ} (hU : U.IsOrthonormalCols) :
    (padCoreRows (rAdd := rAdd) U).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff] at hU ⊢
  ext β₁ β₂
  have h := congrFun (congrFun hU β₁) β₂
  rw [Matrix.mul_apply, Fintype.sum_prod_type] at h ⊢
  rw [Fin.sum_univ_add]
  have htail :
      ∑ α : Fin rAdd, ∑ i : Fin n,
        (padCoreRows (rAdd := rAdd) U)ᵀ β₁ (Fin.natAdd rL α, i) *
        padCoreRows (rAdd := rAdd) U (Fin.natAdd rL α, i) β₂ = 0 := by
    refine Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
    simp [Matrix.transpose_apply]
  rw [htail, add_zero]
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.transpose_apply]

/-- Upper-block-triangular prefix cancellation: if `P_new` extends `P_old` by appending columns and
`S_new` has top-left block `S_old` and zero bottom-left block, then
`(P_new * S_new) x (Fin.castAdd s₂ b) = (P_old * S_old) x b`. -/
theorem mul_upperBlock_castAdd {α : Type*} {r₁ r₂ s₁ s₂ : ℕ}
    (P_old : Matrix α (Fin r₁) ℝ) (P_new : Matrix α (Fin (r₁ + r₂)) ℝ)
    (S_old : Matrix (Fin r₁) (Fin s₁) ℝ) (S_new : Matrix (Fin (r₁ + r₂)) (Fin (s₁ + s₂)) ℝ)
    (hP : ∀ x a, P_new x (Fin.castAdd r₂ a) = P_old x a)
    (hStl : ∀ a b, S_new (Fin.castAdd r₂ a) (Fin.castAdd s₂ b) = S_old a b)
    (hSbl : ∀ a b, S_new (Fin.natAdd r₁ a) (Fin.castAdd s₂ b) = 0)
    (x : α) (b : Fin s₁) :
    (P_new * S_new) x (Fin.castAdd s₂ b) = (P_old * S_old) x b := by
  rw [Matrix.mul_apply, Fin.sum_univ_add, Matrix.mul_apply]
  have hzero :
      ∑ a : Fin r₂, P_new x (Fin.natAdd r₁ a) * S_new (Fin.natAdd r₁ a) (Fin.castAdd s₂ b) = 0 :=
    Finset.sum_eq_zero fun a _ ↦ by rw [hSbl, mul_zero]
  rw [hzero, add_zero]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [hP, hStl]

/-- Multiplying a column-augmented matrix `P_new` extending `P_old` by a zero-padded matrix
`padMatrixRows X` cancels the appended columns: `P_new * padMatrixRows X = P_old * X`. -/
theorem mul_padMatrixRows {α γ : Type*} {r₁ r₂ : ℕ}
    (P_old : Matrix α (Fin r₁) ℝ) (P_new : Matrix α (Fin (r₁ + r₂)) ℝ)
    (X : Matrix (Fin r₁) γ ℝ)
    (hP : ∀ x a, P_new x (Fin.castAdd r₂ a) = P_old x a) :
    P_new * padMatrixRows (rAdd := r₂) X = P_old * X := by
  ext x j
  rw [Matrix.mul_apply, Fin.sum_univ_add, Matrix.mul_apply]
  have hzero :
      ∑ a : Fin r₂, P_new x (Fin.natAdd r₁ a) * padMatrixRows (rAdd := r₂) X
        (Fin.natAdd r₁ a) j = 0 :=
    Finset.sum_eq_zero fun a _ ↦ by simp
  rw [hzero, add_zero]
  exact Finset.sum_congr rfl fun a _ ↦ by simp [hP]

end OrthogonalAlgebra

end Papers.arxiv_2211_12487

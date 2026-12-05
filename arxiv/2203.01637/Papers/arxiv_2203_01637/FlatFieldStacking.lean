module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katrine O Bangsgaard, Genoveva Burca,
   Evelina Ametova, Martin S Andersen, Jakob S Jørgensen, "Low-rank flat-field correction for
   artifact reduction in spectral computed tomography", arXiv:2203.01637,
   https://arxiv.org/abs/2203.01637. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Logic.Equiv.Fin.Basic

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import Mathlib.Algebra.Order.Chebyshev
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Spectral Flat-Field Stacking and Conventional Kronecker Averaging

This module formalizes the spectral flat-field stacking construction and the conventional
Kronecker averaging operator from Section 2 of Bangsgaard, Burca, Ametova, Andersen, and
Jørgensen (2022), *Low-rank flat-field correction for artifact reduction in spectral computed
tomography* (`arXiv:2203.01637`), under standard Lean axioms.

Given $s$ spectral flat-field measurements $F_j \in \mathbb{R}^{r \times m}$ over $r$ detector
elements and $m$ energy channels, vertical block stacking assembles the $sr \times m$ matrix $F$,
and the conventional detector-intensity estimate $\hat{Z} = \frac{1}{s}\sum_{j=1}^s F_j$ is
represented as left multiplication by the Kronecker averaging matrix
$\frac{1}{s}(\mathbf{1}_s^T \otimes I_{r \times r})$.

## Main declarations

- `Papers.arxiv_2203_01637.stackFlatFields`, `stackFlatFieldsFlat`, `unstackFlatFields`,
  `stackFlatFieldsLinearEquiv`, `stackFlatFieldsFlatLinearEquiv`: vertical stacking and unstacking
  of spectral flat-fields as real matrices and linear equivalences.
- `Papers.arxiv_2203_01637.flatFieldMean`, `kronMeanMatrixRaw`, `kronMeanMatrix`,
  `kronMeanMatrixFlat`: the conventional mean estimator and its Kronecker matrix representation.
- `Papers.arxiv_2203_01637.flatFieldMean_eq_kronMeanMatrix_mul_stackFlatFields`,
  `flatFieldMean_eq_kronMeanMatrixFlat_mul_stackFlatFieldsFlat`, `flatFieldMean_const`,
  `kronMeanMatrix_single_mul`, `kronMeanMatrixFlat_single_mul`: exact algebraic identities for
  conventional flat-field averaging and the single-measurement reduction.
- `Papers.arxiv_2203_01637.kronMeanMatrix_mul_transpose`, `kronMeanMatrixFlat_mul_transpose`,
  `l2_opNorm_kronMeanMatrixFlat`, `l2_opNorm_kronMeanMatrixFlat_mul_le`,
  `frobenius_norm_kronMeanMatrixFlat`, `frobenius_norm_kronMeanMatrixFlat_mul_le`: Gram matrix
  identities, exact norms, and $1/\sqrt{s}$ contraction bounds in both Euclidean operator norm and
  Frobenius norm.
- `Papers.arxiv_2203_01637.exists_stackFlatFields_kronMean_witness`: concrete `2 × 2` spectral
  flat-field witness verifying stacking, averaging, and strict norm contraction.

## Source correspondence

- `main_spectral.tex`, Section 2, :
  `flatFieldMean`, `stackFlatFields`, `stackFlatFieldsFlat`, `kronMeanMatrix`,
  `kronMeanMatrixFlat`, `flatFieldMean_eq_kronMeanMatrix_mul_stackFlatFields`, and
  `flatFieldMean_eq_kronMeanMatrixFlat_mul_stackFlatFieldsFlat`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2203_01637

open scoped Matrix

/-! ### 1. Spectral Flat-Field Stacking and Unstacking -/

section Stacking

/-- Vertically stack `s` spectral flat-field matrices `F j : Matrix (Fin r) (Fin m) ℝ` into a
block-indexed matrix of size `(Fin s × Fin r) × Fin m`. -/
def stackFlatFields {s r m : ℕ} (F : Fin s → Matrix (Fin r) (Fin m) ℝ) :
    Matrix (Fin s × Fin r) (Fin m) ℝ :=
  Matrix.of fun p k ↦ F p.1 p.2 k

/-- Definitional expansion of `stackFlatFields`. -/
theorem stackFlatFields_def {s r m : ℕ} (F : Fin s → Matrix (Fin r) (Fin m) ℝ) :
    stackFlatFields F = Matrix.of fun p k ↦ F p.1 p.2 k :=
  rfl

/-- Entry formula for `stackFlatFields`. -/
@[simp, grind =]
theorem stackFlatFields_apply {s r m : ℕ} (F : Fin s → Matrix (Fin r) (Fin m) ℝ)
    (p : Fin s × Fin r) (k : Fin m) :
    stackFlatFields F p k = F p.1 p.2 k :=
  rfl

/-- Vertically stack `s` spectral flat-field matrices `F j : Matrix (Fin r) (Fin m) ℝ` into a
flattened `Fin (s * r) × Fin m` matrix using `finProdFinEquiv`. -/
def stackFlatFieldsFlat {s r m : ℕ} (F : Fin s → Matrix (Fin r) (Fin m) ℝ) :
    Matrix (Fin (s * r)) (Fin m) ℝ :=
  Matrix.reindex finProdFinEquiv (Equiv.refl (Fin m)) (stackFlatFields F)

/-- Definitional expansion of `stackFlatFieldsFlat`. -/
theorem stackFlatFieldsFlat_def {s r m : ℕ} (F : Fin s → Matrix (Fin r) (Fin m) ℝ) :
    stackFlatFieldsFlat F =
      Matrix.reindex finProdFinEquiv (Equiv.refl (Fin m)) (stackFlatFields F) :=
  rfl

/-- Entry formula for `stackFlatFieldsFlat`. -/
@[simp, grind =]
theorem stackFlatFieldsFlat_apply {s r m : ℕ} (F : Fin s → Matrix (Fin r) (Fin m) ℝ)
    (p : Fin (s * r)) (k : Fin m) :
    stackFlatFieldsFlat F p k = F p.divNat p.modNat k :=
  rfl

/-- Entry formula for `stackFlatFieldsFlat` at a stacked index `finProdFinEquiv (j, i)`. -/
theorem stackFlatFieldsFlat_apply_finProdFinEquiv {s r m : ℕ}
    (F : Fin s → Matrix (Fin r) (Fin m) ℝ) (j : Fin s) (i : Fin r) (k : Fin m) :
    stackFlatFieldsFlat F (finProdFinEquiv (j, i)) k = F j i k := by
  rw [stackFlatFieldsFlat_def, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Equiv.refl_symm, Equiv.coe_refl, id_eq, stackFlatFields_apply]

/-- Unstack a block-indexed `(Fin s × Fin r) × Fin m` matrix into `s` spectral flat-field
matrices of size `Fin r × Fin m`. -/
def unstackFlatFields {s r m : ℕ} (M : Matrix (Fin s × Fin r) (Fin m) ℝ) :
    Fin s → Matrix (Fin r) (Fin m) ℝ :=
  fun j ↦ Matrix.of fun i k ↦ M (j, i) k

/-- Definitional expansion of `unstackFlatFields`. -/
theorem unstackFlatFields_def {s r m : ℕ} (M : Matrix (Fin s × Fin r) (Fin m) ℝ) :
    unstackFlatFields M = fun j ↦ Matrix.of fun i k ↦ M (j, i) k :=
  rfl

/-- Entry formula for `unstackFlatFields`. -/
@[simp, grind =]
theorem unstackFlatFields_apply {s r m : ℕ} (M : Matrix (Fin s × Fin r) (Fin m) ℝ)
    (j : Fin s) (i : Fin r) (k : Fin m) :
    unstackFlatFields M j i k = M (j, i) k :=
  rfl

/-- Unstacking `stackFlatFields F` recovers `F`. -/
@[simp, grind =]
theorem unstackFlatFields_stackFlatFields {s r m : ℕ} (F : Fin s → Matrix (Fin r) (Fin m) ℝ) :
    unstackFlatFields (stackFlatFields F) = F := by
  ext j i k
  rfl

/-- Restacking `unstackFlatFields M` recovers `M`. -/
@[simp, grind =]
theorem stackFlatFields_unstackFlatFields {s r m : ℕ} (M : Matrix (Fin s × Fin r) (Fin m) ℝ) :
    stackFlatFields (unstackFlatFields M) = M := by
  ext ⟨j, i⟩ k
  rfl

/-- `stackFlatFields` as an `ℝ`-linear equivalence between tuples of `r × m` matrices and
`(Fin s × Fin r) × Fin m` matrices. -/
def stackFlatFieldsLinearEquiv (s r m : ℕ) :
    (Fin s → Matrix (Fin r) (Fin m) ℝ) ≃ₗ[ℝ] Matrix (Fin s × Fin r) (Fin m) ℝ where
  toFun := stackFlatFields
  invFun := unstackFlatFields
  left_inv := unstackFlatFields_stackFlatFields
  right_inv := stackFlatFields_unstackFlatFields
  map_add' F G := by ext ⟨j, i⟩ k; rfl
  map_smul' c F := by ext ⟨j, i⟩ k; rfl

/-- Evaluation of `stackFlatFieldsLinearEquiv`. -/
@[simp]
theorem stackFlatFieldsLinearEquiv_apply (s r m : ℕ) (F : Fin s → Matrix (Fin r) (Fin m) ℝ) :
    stackFlatFieldsLinearEquiv s r m F = stackFlatFields F :=
  rfl

/-- Evaluation of `(stackFlatFieldsLinearEquiv s r m).symm`. -/
@[simp]
theorem stackFlatFieldsLinearEquiv_symm_apply (s r m : ℕ)
    (M : Matrix (Fin s × Fin r) (Fin m) ℝ) :
    (stackFlatFieldsLinearEquiv s r m).symm M = unstackFlatFields M :=
  rfl

/-- `stackFlatFieldsFlat` as an `ℝ`-linear equivalence between tuples of `r × m` matrices and
flattened `Fin (s * r) × Fin m` matrices. -/
def stackFlatFieldsFlatLinearEquiv (s r m : ℕ) :
    (Fin s → Matrix (Fin r) (Fin m) ℝ) ≃ₗ[ℝ] Matrix (Fin (s * r)) (Fin m) ℝ :=
  (stackFlatFieldsLinearEquiv s r m).trans
    (Matrix.reindexLinearEquiv ℝ ℝ finProdFinEquiv (Equiv.refl (Fin m)))

/-- Evaluation of `stackFlatFieldsFlatLinearEquiv`. -/
@[simp]
theorem stackFlatFieldsFlatLinearEquiv_apply (s r m : ℕ)
    (F : Fin s → Matrix (Fin r) (Fin m) ℝ) :
    stackFlatFieldsFlatLinearEquiv s r m F = stackFlatFieldsFlat F :=
  rfl

/-- Evaluation of `(stackFlatFieldsFlatLinearEquiv s r m).symm`. -/
@[simp]
theorem stackFlatFieldsFlatLinearEquiv_symm_apply (s r m : ℕ)
    (M : Matrix (Fin (s * r)) (Fin m) ℝ) :
    (stackFlatFieldsFlatLinearEquiv s r m).symm M =
      unstackFlatFields (Matrix.reindex finProdFinEquiv.symm (Equiv.refl (Fin m)) M) :=
  rfl

end Stacking

/-! ### 2. Conventional Mean Estimator and Kronecker Averaging Operator -/

section KroneckerAveraging

open scoped Kronecker

/-- Conventional flat-field mean estimator `(s : ℝ)⁻¹ • ∑ j, F j`. For `s = 0`, Lean's totalized
inverse `(0 : ℝ)⁻¹ = 0` yields the zero matrix. -/
def flatFieldMean {s r m : ℕ} (F : Fin s → Matrix (Fin r) (Fin m) ℝ) :
    Matrix (Fin r) (Fin m) ℝ :=
  ((s : ℝ)⁻¹) • ∑ j : Fin s, F j

/-- Definitional expansion of `flatFieldMean`. -/
theorem flatFieldMean_def {s r m : ℕ} (F : Fin s → Matrix (Fin r) (Fin m) ℝ) :
    flatFieldMean F = ((s : ℝ)⁻¹) • ∑ j : Fin s, F j :=
  rfl

/-- Entry formula for `flatFieldMean`. -/
@[simp, grind =]
theorem flatFieldMean_apply {s r m : ℕ} (F : Fin s → Matrix (Fin r) (Fin m) ℝ)
    (i : Fin r) (k : Fin m) :
    flatFieldMean F i k = (s : ℝ)⁻¹ * ∑ j : Fin s, F j i k := by
  simp [flatFieldMean, Matrix.sum_apply]

/-- Raw Kronecker averaging matrix `s⁻¹ • (1_sᵀ ⊗ₖ I_r)` on product row indices `Unit × Fin r`. -/
def kronMeanMatrixRaw (s r : ℕ) : Matrix (Unit × Fin r) (Fin s × Fin r) ℝ :=
  ((s : ℝ)⁻¹) • ((Matrix.of fun (_ : Unit) (_ : Fin s) ↦ (1 : ℝ)) ⊗ₖ
    (1 : Matrix (Fin r) (Fin r) ℝ))

/-- Definitional expansion of `kronMeanMatrixRaw`. -/
theorem kronMeanMatrixRaw_def (s r : ℕ) :
    kronMeanMatrixRaw s r = ((s : ℝ)⁻¹) •
      ((Matrix.of fun (_ : Unit) (_ : Fin s) ↦ (1 : ℝ)) ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℝ)) :=
  rfl

/-- Entry formula for `kronMeanMatrixRaw`. -/
@[simp, grind =]
theorem kronMeanMatrixRaw_apply (s r : ℕ) (p : Unit × Fin r) (q : Fin s × Fin r) :
    kronMeanMatrixRaw s r p q = if p.2 = q.2 then (s : ℝ)⁻¹ else 0 := by
  simp [kronMeanMatrixRaw, Matrix.one_apply]

/-- Block-indexed Kronecker averaging matrix `s⁻¹ (1_sᵀ ⊗ₖ I_r)` of size
`Fin r × (Fin s × Fin r)`. -/
def kronMeanMatrix (s r : ℕ) : Matrix (Fin r) (Fin s × Fin r) ℝ :=
  Matrix.reindex (Equiv.punitProd (Fin r)) (Equiv.refl (Fin s × Fin r)) (kronMeanMatrixRaw s r)

/-- Definitional expansion of `kronMeanMatrix`. -/
theorem kronMeanMatrix_def (s r : ℕ) :
    kronMeanMatrix s r =
      Matrix.reindex (Equiv.punitProd (Fin r)) (Equiv.refl (Fin s × Fin r))
        (kronMeanMatrixRaw s r) :=
  rfl

/-- Entry formula for `kronMeanMatrix`. -/
@[simp, grind =]
theorem kronMeanMatrix_apply (s r : ℕ) (i : Fin r) (p : Fin s × Fin r) :
    kronMeanMatrix s r i p = if i = p.2 then (s : ℝ)⁻¹ else 0 := by
  simp [kronMeanMatrix]

/-- Flattened Kronecker averaging matrix `s⁻¹ (1_sᵀ ⊗ₖ I_r)` of size `Fin r × Fin (s * r)`. -/
def kronMeanMatrixFlat (s r : ℕ) : Matrix (Fin r) (Fin (s * r)) ℝ :=
  Matrix.reindex (Equiv.refl (Fin r)) finProdFinEquiv (kronMeanMatrix s r)

/-- Definitional expansion of `kronMeanMatrixFlat`. -/
theorem kronMeanMatrixFlat_def (s r : ℕ) :
    kronMeanMatrixFlat s r =
      Matrix.reindex (Equiv.refl (Fin r)) finProdFinEquiv (kronMeanMatrix s r) :=
  rfl

/-- Entry formula for `kronMeanMatrixFlat`. -/
@[simp, grind =]
theorem kronMeanMatrixFlat_apply (s r : ℕ) (i : Fin r) (p : Fin (s * r)) :
    kronMeanMatrixFlat s r i p = if i = p.modNat then (s : ℝ)⁻¹ else 0 := by
  simp [kronMeanMatrixFlat]

/-- Entry formula for `kronMeanMatrixFlat` at a stacked column index `finProdFinEquiv (j, i')`. -/
theorem kronMeanMatrixFlat_apply_finProdFinEquiv (s r : ℕ) (i : Fin r) (j : Fin s) (i' : Fin r) :
    kronMeanMatrixFlat s r i (finProdFinEquiv (j, i')) = if i = i' then (s : ℝ)⁻¹ else 0 := by
  rw [kronMeanMatrixFlat_def, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Equiv.refl_symm, Equiv.coe_refl, id_eq, kronMeanMatrix_apply]

/-- The conventional flat-field mean equals left multiplication of the block-stacked flat-fields by
`kronMeanMatrix s r`. -/
theorem flatFieldMean_eq_kronMeanMatrix_mul_stackFlatFields {s r m : ℕ}
    (F : Fin s → Matrix (Fin r) (Fin m) ℝ) :
    flatFieldMean F = kronMeanMatrix s r * stackFlatFields F := by
  ext i k
  rw [flatFieldMean_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp [Finset.mul_sum]

/-- The conventional flat-field mean equals left multiplication of the flattened stacked
flat-fields by `kronMeanMatrixFlat s r`. -/
theorem flatFieldMean_eq_kronMeanMatrixFlat_mul_stackFlatFieldsFlat {s r m : ℕ}
    (F : Fin s → Matrix (Fin r) (Fin m) ℝ) :
    flatFieldMean F = kronMeanMatrixFlat s r * stackFlatFieldsFlat F := by
  ext i k
  rw [flatFieldMean_apply, Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp_rw [kronMeanMatrixFlat_apply_finProdFinEquiv, stackFlatFieldsFlat_apply_finProdFinEquiv]
  simp [Finset.mul_sum]

/-- When `0 < s` and every spectral flat-field equals `Z`, the conventional flat-field mean
equals `Z`. -/
theorem flatFieldMean_const {s r m : ℕ} (hs : 0 < s) {F : Fin s → Matrix (Fin r) (Fin m) ℝ}
    {Z : Matrix (Fin r) (Fin m) ℝ} (hF : ∀ j, F j = Z) :
    flatFieldMean F = Z := by
  have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  ext i k
  simp [hF, hs0]

/-- When `s = 1`, left multiplication by `kronMeanMatrix 1 r` selects the single `r × m` block. -/
theorem kronMeanMatrix_single_mul {r m : ℕ} (M : Matrix (Fin 1 × Fin r) (Fin m) ℝ) :
    kronMeanMatrix 1 r * M = M.submatrix (fun i : Fin r ↦ ((0 : Fin 1), i)) id := by
  ext i k
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp

/-- When `s = 1`, left multiplication by `kronMeanMatrixFlat 1 r` reduces to row reindexing along
`Fin.cast (Nat.one_mul r).symm`. -/
theorem kronMeanMatrixFlat_single_mul {r m : ℕ} (M : Matrix (Fin (1 * r)) (Fin m) ℝ) :
    kronMeanMatrixFlat 1 r * M = M.submatrix (Fin.cast (Nat.one_mul r).symm) id := by
  ext i k
  rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_one]
  simp_rw [kronMeanMatrixFlat_apply_finProdFinEquiv]
  simp only [Nat.cast_one, inv_one, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Matrix.submatrix_apply, id_eq]
  rfl

end KroneckerAveraging

/-! ### 3. Gram Identities, Norms, and Contraction Bounds -/

section GramAndNorms

/-- For `0 < s`, the Gram matrix of `kronMeanMatrix s r` is `(s : ℝ)⁻¹ • 1`. -/
theorem kronMeanMatrix_mul_transpose {s r : ℕ} (hs : 0 < s) :
    kronMeanMatrix s r * (kronMeanMatrix s r)ᵀ = (s : ℝ)⁻¹ • (1 : Matrix (Fin r) (Fin r) ℝ) := by
  have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  ext i₁ i₂
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases h : i₁ = i₂
  · subst h
    simp [hs0]
  · simp [h]

/-- For `0 < s`, the Gram matrix of `kronMeanMatrixFlat s r` is `(s : ℝ)⁻¹ • 1`. -/
theorem kronMeanMatrixFlat_mul_transpose {s r : ℕ} (hs : 0 < s) :
    kronMeanMatrixFlat s r * (kronMeanMatrixFlat s r)ᵀ =
      (s : ℝ)⁻¹ • (1 : Matrix (Fin r) (Fin r) ℝ) := by
  rw [kronMeanMatrixFlat_def, Matrix.reindex_apply, Equiv.refl_symm, Equiv.coe_refl,
    Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id,
    kronMeanMatrix_mul_transpose hs]

section L2OpNorm

open scoped Matrix.Norms.L2Operator

private lemma l2_opNorm_pos_of_ne_zero {a b : ℕ} {A : Matrix (Fin a) (Fin b) ℝ}
    (hA : A ≠ 0) : 0 < ‖A‖ :=
  norm_pos_iff.mpr hA

/-- For `0 < s` and `0 < r`, the Euclidean operator norm of `kronMeanMatrixFlat s r` is
`(Real.sqrt s)⁻¹`. -/
theorem l2_opNorm_kronMeanMatrixFlat {s r : ℕ} (hs : 0 < s) (hr : 0 < r) :
    ‖kronMeanMatrixFlat s r‖ = (Real.sqrt s)⁻¹ := by
  have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr
  let K : Matrix (Fin r) (Fin (s * r)) ℝ := kronMeanMatrixFlat s r
  have hsq : ‖K‖ * ‖K‖ = (Real.sqrt s)⁻¹ * (Real.sqrt s)⁻¹ := by
    have h1 : ‖K‖ = ‖Kᵀ‖ := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.l2_opNorm_conjTranspose K).symm
    have h2 : ‖Kᵀ‖ * ‖Kᵀ‖ = ‖K * Kᵀ‖ := by
      have hconj : (Kᵀ)ᴴ * Kᵀ = K * Kᵀ := by
        rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
      simpa only [hconj] using (Matrix.l2_opNorm_conjTranspose_mul_self Kᵀ).symm
    rw [h1, h2, kronMeanMatrixFlat_mul_transpose hs, Matrix.l2_opNorm_smul_one,
      Real.norm_of_nonneg (by positivity), ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg s)]
  exact (mul_self_inj (norm_nonneg K) (by positivity)).mp hsq

/-- Left multiplication by `kronMeanMatrixFlat s r` contracts the Euclidean operator norm by at
most `(Real.sqrt s)⁻¹` for all `s r m : ℕ` (including `s = 0` and `r = 0`). -/
theorem l2_opNorm_kronMeanMatrixFlat_mul_le (s r m : ℕ)
    (E : Matrix (Fin (s * r)) (Fin m) ℝ) :
    ‖kronMeanMatrixFlat s r * E‖ ≤ (Real.sqrt s)⁻¹ * ‖E‖ := by
  by_cases hs : 0 < s
  · by_cases hr : 0 < r
    · calc
        ‖kronMeanMatrixFlat s r * E‖ ≤ ‖kronMeanMatrixFlat s r‖ * ‖E‖ :=
          Matrix.l2_opNorm_mul _ _
        _ = (Real.sqrt s)⁻¹ * ‖E‖ := by rw [l2_opNorm_kronMeanMatrixFlat hs hr]
    · have hr0 : r = 0 := Nat.eq_zero_of_not_pos hr
      subst hr0
      have hzero : kronMeanMatrixFlat s 0 * E = 0 := by
        ext ⟨_, hi⟩
        exact absurd hi (Nat.not_lt_zero _)
      rw [hzero, norm_zero]
      positivity
  · have hs0 : s = 0 := Nat.eq_zero_of_not_pos hs
    subst hs0
    have hzero : kronMeanMatrixFlat 0 r * E = 0 := by
      ext i k
      simp [Matrix.mul_apply]
    rw [hzero, norm_zero, Nat.cast_zero, Real.sqrt_zero, inv_zero, zero_mul]

end L2OpNorm

section FrobeniusNorm

open scoped InnerProductSpace Matrix.Norms.Frobenius

private lemma frobenius_norm_pos_of_ne_zero {a b : ℕ} {A : Matrix (Fin a) (Fin b) ℝ}
    (hA : A ≠ 0) : 0 < ‖A‖ :=
  norm_pos_iff.mpr hA

/-- For `0 < s`, the Frobenius norm of `kronMeanMatrixFlat s r` is `Real.sqrt ((r : ℝ) / s)`. -/
theorem frobenius_norm_kronMeanMatrixFlat {s r : ℕ} (hs : 0 < s) :
    ‖kronMeanMatrixFlat s r‖ = Real.sqrt ((r : ℝ) / s) := by
  let K : Matrix (Fin r) (Fin (s * r)) ℝ := kronMeanMatrixFlat s r
  have hsq : ‖K‖ ^ 2 = (r : ℝ) / s := by
    calc
      ‖K‖ ^ 2 = ‖Kᵀ‖ ^ 2 := by rw [Matrix.frobenius_norm_transpose]
      _ = ⟪Kᵀ, Kᵀ⟫_ℝ := (real_inner_self_eq_norm_sq Kᵀ).symm
      _ = ((Kᵀ)ᴴ * Kᵀ).trace := Matrix.frobenius_inner_eq_trace_conjTranspose_mul Kᵀ Kᵀ
      _ = (K * Kᵀ).trace := by
        rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
      _ = ((s : ℝ)⁻¹ • (1 : Matrix (Fin r) (Fin r) ℝ)).trace := by
        rw [kronMeanMatrixFlat_mul_transpose hs]
      _ = (r : ℝ) / s := by
        rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, mul_comm,
          div_eq_mul_inv]
  change ‖K‖ = Real.sqrt ((r : ℝ) / s)
  rw [← Real.sqrt_sq (norm_nonneg K), hsq]

/-- Left multiplication by `kronMeanMatrixFlat s r` contracts the Frobenius norm by at most
`(Real.sqrt s)⁻¹` for all `s r m : ℕ` (including `s = 0`). -/
theorem frobenius_norm_kronMeanMatrixFlat_mul_le (s r m : ℕ)
    (E : Matrix (Fin (s * r)) (Fin m) ℝ) :
    ‖kronMeanMatrixFlat s r * E‖ ≤ (Real.sqrt s)⁻¹ * ‖E‖ := by
  by_cases hs : 0 < s
  · have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
    have hnorm_sq (a b : ℕ) (A : Matrix (Fin a) (Fin b) ℝ) :
        ‖A‖ ^ 2 = ∑ i : Fin a, ∑ k : Fin b, A i k ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
      simp_rw [sq]
    have hentry (i : Fin r) (k : Fin m) :
        (kronMeanMatrixFlat s r * E) i k =
          (s : ℝ)⁻¹ * ∑ j : Fin s, E (finProdFinEquiv (j, i)) k := by
      rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      simp_rw [kronMeanMatrixFlat_apply_finProdFinEquiv]
      simp [Finset.mul_sum]
    have hsq_le : ‖kronMeanMatrixFlat s r * E‖ ^ 2 ≤ ((Real.sqrt s)⁻¹ * ‖E‖) ^ 2 := by
      rw [hnorm_sq, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg s), hnorm_sq]
      calc
        ∑ i : Fin r, ∑ k : Fin m, (kronMeanMatrixFlat s r * E) i k ^ 2
            = ∑ i : Fin r, ∑ k : Fin m,
                ((s : ℝ)⁻¹ ^ 2 * (∑ j : Fin s, E (finProdFinEquiv (j, i)) k) ^ 2) := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
              rw [hentry, mul_pow]
        _ ≤ ∑ i : Fin r, ∑ k : Fin m,
              ((s : ℝ)⁻¹ ^ 2 * ((s : ℝ) * ∑ j : Fin s, E (finProdFinEquiv (j, i)) k ^ 2)) := by
              refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
              refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
              simpa [Finset.card_univ, Fintype.card_fin] using
                sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin s)))
                  (f := fun j ↦ E (finProdFinEquiv (j, i)) k)
        _ = (s : ℝ)⁻¹ * ∑ i : Fin r, ∑ k : Fin m, ∑ j : Fin s,
              E (finProdFinEquiv (j, i)) k ^ 2 := by
              have hscalar : (s : ℝ)⁻¹ ^ 2 * (s : ℝ) = (s : ℝ)⁻¹ := by
                rw [sq, mul_assoc, inv_mul_cancel₀ hs0, mul_one]
              simp_rw [← mul_assoc, hscalar, ← Finset.mul_sum]
        _ = (s : ℝ)⁻¹ * ∑ p : Fin (s * r), ∑ k : Fin m, E p k ^ 2 := by
              congr 1
              calc
                ∑ i : Fin r, ∑ k : Fin m, ∑ j : Fin s, E (finProdFinEquiv (j, i)) k ^ 2
                    = ∑ i : Fin r, ∑ j : Fin s, ∑ k : Fin m, E (finProdFinEquiv (j, i)) k ^ 2 :=
                      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
                _ = ∑ j : Fin s, ∑ i : Fin r, ∑ k : Fin m, E (finProdFinEquiv (j, i)) k ^ 2 :=
                      Finset.sum_comm
                _ = ∑ p : Fin s × Fin r, ∑ k : Fin m, E (finProdFinEquiv p) k ^ 2 := by
                      rw [Fintype.sum_prod_type]
                _ = ∑ p : Fin (s * r), ∑ k : Fin m, E p k ^ 2 :=
                      finProdFinEquiv.sum_comp (fun p ↦ ∑ k : Fin m, E p k ^ 2)
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq_le
  · have hs0 : s = 0 := Nat.eq_zero_of_not_pos hs
    subst hs0
    have hzero : kronMeanMatrixFlat 0 r * E = 0 := by
      ext i k
      simp [Matrix.mul_apply]
    rw [hzero, norm_zero, Nat.cast_zero, Real.sqrt_zero, inv_zero, zero_mul]

end FrobeniusNorm

end GramAndNorms

/-! ### 4. Concrete Non-Vacuity Witness -/

section Witness

/-- Concrete `2 × 2` spectral flat-field witness (`s = 2`, `r = 2`, `m = 2`) with distinct
positive flat-field matrices `F 0` and `F 1`, exact agreement of `flatFieldMean F` and
`kronMeanMatrixFlat 2 2 * stackFlatFieldsFlat F` with the entrywise average, and strict
contraction on a nonzero residual in both the Euclidean operator norm and Frobenius norm. -/
theorem exists_stackFlatFields_kronMean_witness :
    ∃ (F : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (Z : Matrix (Fin 2) (Fin 2) ℝ)
      (E : Matrix (Fin (2 * 2)) (Fin 2) ℝ),
      (∀ j i k, 0 < F j i k) ∧
      F 0 ≠ F 1 ∧
      (∀ j i k, stackFlatFieldsFlat F (finProdFinEquiv (j, i)) k = F j i k) ∧
      (∀ i k, Z i k = (F 0 i k + F 1 i k) / 2) ∧
      flatFieldMean F = Z ∧
      kronMeanMatrixFlat 2 2 * stackFlatFieldsFlat F = Z ∧
      E ≠ 0 ∧
      kronMeanMatrixFlat 2 2 * E ≠ 0 ∧
      (@Norm.norm (Matrix (Fin 2) (Fin 2) ℝ)
        Matrix.instL2OpNormedAddCommGroup.toNorm (kronMeanMatrixFlat 2 2 * E) <
        @Norm.norm (Matrix (Fin (2 * 2)) (Fin 2) ℝ)
          Matrix.instL2OpNormedAddCommGroup.toNorm E) ∧
      (@Norm.norm (Matrix (Fin 2) (Fin 2) ℝ)
        Matrix.frobeniusNormedAddCommGroup.toNorm (kronMeanMatrixFlat 2 2 * E) <
        @Norm.norm (Matrix (Fin (2 * 2)) (Fin 2) ℝ)
          Matrix.frobeniusNormedAddCommGroup.toNorm E) := by
  let F₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i k ↦
    if i = 0 then (if k = 0 then 3 else 5) else (if k = 0 then 7 else 9)
  let F₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i k ↦
    if i = 0 then (if k = 0 then 1 else 3) else (if k = 0 then 5 else 11)
  let F : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun j ↦ if j = 0 then F₀ else F₁
  let Z : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i k ↦
    if i = 0 then (if k = 0 then 2 else 4) else (if k = 0 then 6 else 10)
  let Z₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  let E : Matrix (Fin (2 * 2)) (Fin 2) ℝ :=
    stackFlatFieldsFlat F - stackFlatFieldsFlat (fun _ ↦ Z₀)
  have hpos : ∀ j i k, 0 < F j i k := by
    intro j i k
    fin_cases j <;> fin_cases i <;> fin_cases k <;> norm_num [F, F₀, F₁]
  have hne : F 0 ≠ F 1 := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    norm_num [F, F₀, F₁] at h00
  have hstack : ∀ j i k, stackFlatFieldsFlat F (finProdFinEquiv (j, i)) k = F j i k :=
    fun j i k ↦ stackFlatFieldsFlat_apply_finProdFinEquiv F j i k
  have hZ : ∀ i k, Z i k = (F 0 i k + F 1 i k) / 2 := by
    intro i k
    fin_cases i <;> fin_cases k <;> norm_num [Z, F, F₀, F₁]
  have hmean : flatFieldMean F = Z := by
    ext i k
    fin_cases i <;> fin_cases k <;> simp [flatFieldMean_apply, Fin.sum_univ_two, Z, F, F₀, F₁] <;>
      norm_num
  have hkron : kronMeanMatrixFlat 2 2 * stackFlatFieldsFlat F = Z := by
    rw [← flatFieldMean_eq_kronMeanMatrixFlat_mul_stackFlatFieldsFlat, hmean]
  have hE_eq : E = stackFlatFieldsFlat (fun j ↦ F j - Z₀) := by
    ext p k
    simp [E, stackFlatFieldsFlat_apply]
  have hkronE : kronMeanMatrixFlat 2 2 * E = Z - Z₀ := by
    rw [hE_eq, ← flatFieldMean_eq_kronMeanMatrixFlat_mul_stackFlatFieldsFlat]
    ext i k
    simp [flatFieldMean_apply, Fin.sum_univ_two, hZ i k]
    ring
  have hE_ne : E ≠ 0 := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin (2 * 2)) (Fin 2) ℝ ↦ M 0 0) h
    have h0 : (0 : Fin (2 * 2)) = finProdFinEquiv ((0 : Fin 2), (0 : Fin 2)) := rfl
    rw [h0] at h00
    simp only [E, Matrix.sub_apply, Matrix.zero_apply,
      stackFlatFieldsFlat_apply_finProdFinEquiv] at h00
    norm_num [F, F₀, Z₀] at h00
  have hkronE_ne : kronMeanMatrixFlat 2 2 * E ≠ 0 := by
    rw [hkronE]
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    norm_num [Z, Z₀] at h00
  have hsqrt_lt : (Real.sqrt (2 : ℕ))⁻¹ < 1 := by
    have h1 : (1 : ℝ) < Real.sqrt (2 : ℕ) := by
      rw [Nat.cast_ofNat, ← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    exact inv_lt_one_of_one_lt₀ h1
  have hl2 :
      (@Norm.norm (Matrix (Fin 2) (Fin 2) ℝ)
        Matrix.instL2OpNormedAddCommGroup.toNorm (kronMeanMatrixFlat 2 2 * E) <
        @Norm.norm (Matrix (Fin (2 * 2)) (Fin 2) ℝ)
          Matrix.instL2OpNormedAddCommGroup.toNorm E) := by
    have hE_pos :
        0 < @Norm.norm (Matrix (Fin (2 * 2)) (Fin 2) ℝ)
          Matrix.instL2OpNormedAddCommGroup.toNorm E :=
      l2_opNorm_pos_of_ne_zero hE_ne
    have hle := l2_opNorm_kronMeanMatrixFlat_mul_le 2 2 2 E
    exact hle.trans_lt (by simpa only [one_mul] using mul_lt_mul_of_pos_right hsqrt_lt hE_pos)
  have hfrob :
      (@Norm.norm (Matrix (Fin 2) (Fin 2) ℝ)
        Matrix.frobeniusNormedAddCommGroup.toNorm (kronMeanMatrixFlat 2 2 * E) <
        @Norm.norm (Matrix (Fin (2 * 2)) (Fin 2) ℝ)
          Matrix.frobeniusNormedAddCommGroup.toNorm E) := by
    have hE_pos :
        0 < @Norm.norm (Matrix (Fin (2 * 2)) (Fin 2) ℝ)
          Matrix.frobeniusNormedAddCommGroup.toNorm E :=
      frobenius_norm_pos_of_ne_zero hE_ne
    have hle := frobenius_norm_kronMeanMatrixFlat_mul_le 2 2 2 E
    exact hle.trans_lt (by simpa only [one_mul] using mul_lt_mul_of_pos_right hsqrt_lt hE_pos)
  exact ⟨F, Z, E, hpos, hne, hstack, hZ, hmean, hkron, hE_ne, hkronE_ne, hl2, hfrob⟩

end Witness

end Papers.arxiv_2203_01637

end

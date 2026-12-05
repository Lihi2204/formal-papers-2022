module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François Bavaud, "Exact first moments of
   the RV coefficient by invariant orthogonal integration", arXiv:2210.00639,
   https://arxiv.org/abs/2210.00639. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Weighted Multidimensional Scaling, Standard Kernels, and the RV Coefficient

Foundational definitions and structural theorems for weighted configurations, double centering,
standard kernels, spectral decompositions on the nontrivial eigenspace orthogonal to the square-root
weights, factorial coordinates, configuration inertia, the bijection between squared Euclidean
dissimilarity matrices and standard kernels, the neutral kernel, and the weighted RV coefficient.

## Main declarations

- `IsWeightVector`, `IsSquaredEuclidean`, `weightDiag`, `sqrtWeightVec`, `sqrtWeightDiag`,
  `centeringMatrix`, `doubleCenteredMatrix`, `configKernel`: weighted configurations and weighted
  Torgerson–Gower double centering, including idempotence `centeringMatrix_sq` and symmetry
  characterizations `centeringMatrix_transpose_eq_iff` and
  `centeringMatrix_transpose_eq_iff_uniform`.
- `IsStandardKernel`, `doubleCenteredMatrix_eq_centered_mul_transpose`,
  `isStandardKernel_configKernel`: characterization of weighted scalar-product kernels.
- `exists_full_spectral_decomp`, `IsReducedFrame`, `exists_reduced_spectral_decomp`: full
  orthogonal eigendecomposition isolating the trivial zero-eigenvalue direction `sqrtWeightVec f`,
  and reduced frame decomposition on the `(n - 1)`-dimensional nontrivial eigenspace.
- `factorialCoords`, `sqDist_factorialCoords_eq`, `inertia_eq_trace_eq_sum_eigenvalues`:
  factorial coordinate embedding reproducing squared Euclidean dissimilarities and equating total
  inertia, kernel trace, and eigenvalue sum.
- `dissimFromKernel`, `isSquaredEuclidean_dissimFromKernel`, `configKernel_dissimFromKernel`,
  `dissimFromKernel_configKernel`: exact bijection between squared Euclidean dissimilarity matrices
  and standard kernels for fixed weights.
- `neutralKernel`, `isStandardKernel_neutralKernel`, `neutralKernel_mul_eq`,
  `mul_neutralKernel_eq`, `discreteDissim`, `isSquaredEuclidean_discreteDissim`,
  `configKernel_discreteDissim`: the neutral standard kernel and weighted discrete dissimilarities.
- `rvCoeff`, `rvCoeff_nonneg`, `rvCoeff_le_one`, `rvCoeff_self`, `weightedCov`,
  `rvCoeff_eq_crossCov`: the weighted RV coefficient, its `[0, 1]` bounds, self-similarity, and
  equivalence with the cross-covariance formulation.

## Source correspondence

- `ArXivVersionFirstRvMomentsFB.tex`:
  - Section 2.1 (, lines 160--204, Eqs. (1)--(3) / ,
    , ): weighted centering, standard kernels, full/reduced
    spectral decompositions, factorial coordinates, neutral kernel, and discrete dissimilarities.
  - Section 2.2 (, lines 206--238, Eqs. (4)--(5) / ,
    ): `rvCoeff`, bounds, self-similarity, and `rvCoeff_eq_crossCov`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2210_00639

/-! ### 1. Weighted configurations and double centering -/

/-- A weight vector on `Fin n` is a family of strictly positive weights summing to `1`. -/
def IsWeightVector {n : ℕ} (f : Fin n → ℝ) : Prop :=
  (∀ i, 0 < f i) ∧ ∑ i, f i = 1

/-- Definitional unfolding for `IsWeightVector`. -/
theorem isWeightVector_def {n : ℕ} (f : Fin n → ℝ) :
    IsWeightVector f ↔ (∀ i, 0 < f i) ∧ ∑ i, f i = 1 :=
  Iff.rfl

/-- Unfolding equivalence for `IsWeightVector`. -/
@[simp, grind =]
theorem isWeightVector_iff {n : ℕ} {f : Fin n → ℝ} :
    IsWeightVector f ↔ (∀ i, 0 < f i) ∧ ∑ i, f i = 1 :=
  Iff.rfl

/-- Positivity of each weight entry in a weight vector. -/
theorem IsWeightVector.pos {n : ℕ} {f : Fin n → ℝ} (hf : IsWeightVector f) (i : Fin n) :
    0 < f i :=
  hf.1 i

/-- Nonnegativity of each weight entry in a weight vector. -/
theorem IsWeightVector.nonneg {n : ℕ} {f : Fin n → ℝ} (hf : IsWeightVector f) (i : Fin n) :
    0 ≤ f i :=
  (hf.1 i).le

/-- Nonzero condition for each weight entry in a weight vector. -/
theorem IsWeightVector.ne_zero {n : ℕ} {f : Fin n → ℝ} (hf : IsWeightVector f) (i : Fin n) :
    f i ≠ 0 :=
  (hf.1 i).ne'

/-- Unit-sum property of a weight vector. -/
theorem IsWeightVector.sum_eq_one {n : ℕ} {f : Fin n → ℝ} (hf : IsWeightVector f) :
    ∑ i, f i = 1 :=
  hf.2

/-- Any weight vector on `Fin n` requires `1 ≤ n`. -/
theorem IsWeightVector.one_le_n {n : ℕ} {f : Fin n → ℝ} (hf : IsWeightVector f) :
    1 ≤ n := by
  by_contra! hn
  have hn0 : n = 0 := by omega
  subst hn0
  have hsum := hf.2
  simp at hsum

/-- A pairwise dissimilarity matrix `D` is squared Euclidean in dimension `r` if there exist
coordinates `X : Matrix (Fin n) (Fin r) ℝ` with `D i j = ∑ k, (X i k - X j k) ^ 2`. -/
def IsSquaredEuclidean {n r : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ X : Matrix (Fin n) (Fin r) ℝ, ∀ i j, D i j = ∑ k : Fin r, (X i k - X j k) ^ 2

/-- Definitional unfolding for `IsSquaredEuclidean`. -/
theorem isSquaredEuclidean_def {n r : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) :
    IsSquaredEuclidean (r := r) D ↔
      ∃ X : Matrix (Fin n) (Fin r) ℝ, ∀ i j, D i j = ∑ k : Fin r, (X i k - X j k) ^ 2 :=
  Iff.rfl

/-- Unfolding equivalence for `IsSquaredEuclidean`. -/
@[simp, grind =]
theorem isSquaredEuclidean_iff {n r : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} :
    IsSquaredEuclidean (r := r) D ↔
      ∃ X : Matrix (Fin n) (Fin r) ℝ, ∀ i j, D i j = ∑ k : Fin r, (X i k - X j k) ^ 2 :=
  Iff.rfl

/-- Diagonal matrix `diag(f)` of object weights. -/
def weightDiag {n : ℕ} (f : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal f

/-- Definitional unfolding for `weightDiag`. -/
theorem weightDiag_def {n : ℕ} (f : Fin n → ℝ) :
    weightDiag f = Matrix.diagonal f :=
  rfl

/-- Diagonal entry of `weightDiag f`. -/
@[simp, grind =]
theorem weightDiag_apply_same {n : ℕ} (f : Fin n → ℝ) (i : Fin n) :
    weightDiag f i i = f i := by
  simp [weightDiag]

/-- Off-diagonal entry of `weightDiag f`. -/
@[simp, grind =]
theorem weightDiag_apply_of_ne {n : ℕ} (f : Fin n → ℝ) {i j : Fin n} (h : i ≠ j) :
    weightDiag f i j = 0 := by
  simp [weightDiag, h]

/-- Transpose invariance of `weightDiag f`. -/
@[simp]
theorem weightDiag_transpose {n : ℕ} (f : Fin n → ℝ) :
    (weightDiag f)ᵀ = weightDiag f := by
  simp [weightDiag]

/-- Entrywise square root `fun i ↦ √(f i)` of a weight vector. -/
noncomputable def sqrtWeightVec {n : ℕ} (f : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ Real.sqrt (f i)

/-- Definitional unfolding for `sqrtWeightVec`. -/
theorem sqrtWeightVec_def {n : ℕ} (f : Fin n → ℝ) :
    sqrtWeightVec f = fun i ↦ Real.sqrt (f i) :=
  rfl

/-- Entrywise evaluation of `sqrtWeightVec`. -/
@[simp, grind =]
theorem sqrtWeightVec_apply {n : ℕ} (f : Fin n → ℝ) (i : Fin n) :
    sqrtWeightVec f i = Real.sqrt (f i) :=
  rfl

/-- Squared Euclidean norm of `sqrtWeightVec f` equals `1` for a weight vector. -/
theorem dotProduct_sqrtWeightVec_self {n : ℕ} {f : Fin n → ℝ} (hf : IsWeightVector f) :
    sqrtWeightVec f ⬝ᵥ sqrtWeightVec f = 1 := by
  simp [dotProduct, sqrtWeightVec, Real.mul_self_sqrt (hf.nonneg _), hf.sum_eq_one]

/-- Diagonal matrix `diag(√f)` of square-root weights. -/
noncomputable def sqrtWeightDiag {n : ℕ} (f : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (sqrtWeightVec f)

/-- Definitional unfolding for `sqrtWeightDiag`. -/
theorem sqrtWeightDiag_def {n : ℕ} (f : Fin n → ℝ) :
    sqrtWeightDiag f = Matrix.diagonal (sqrtWeightVec f) :=
  rfl

/-- Diagonal entry of `sqrtWeightDiag f`. -/
@[simp, grind =]
theorem sqrtWeightDiag_apply_same {n : ℕ} (f : Fin n → ℝ) (i : Fin n) :
    sqrtWeightDiag f i i = Real.sqrt (f i) := by
  simp [sqrtWeightDiag]

/-- Off-diagonal entry of `sqrtWeightDiag f`. -/
@[simp, grind =]
theorem sqrtWeightDiag_apply_of_ne {n : ℕ} (f : Fin n → ℝ) {i j : Fin n} (h : i ≠ j) :
    sqrtWeightDiag f i j = 0 := by
  simp [sqrtWeightDiag, h]

/-- Transpose invariance of `sqrtWeightDiag f`. -/
@[simp]
theorem sqrtWeightDiag_transpose {n : ℕ} (f : Fin n → ℝ) :
    (sqrtWeightDiag f)ᵀ = sqrtWeightDiag f := by
  simp [sqrtWeightDiag]

/-- Squaring `sqrtWeightDiag f` recovers `weightDiag f` for nonnegative weights. -/
theorem sqrtWeightDiag_mul_sqrtWeightDiag {n : ℕ} {f : Fin n → ℝ} (hf : ∀ i, 0 ≤ f i) :
    sqrtWeightDiag f * sqrtWeightDiag f = weightDiag f := by
  rw [sqrtWeightDiag, weightDiag, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [Real.mul_self_sqrt (hf i)]
  · simp [hij]

private theorem sqrtWeightDiag_mulVec_sqrtWeightVec {n : ℕ} {f : Fin n → ℝ}
    (hf : ∀ i, 0 ≤ f i) :
    sqrtWeightDiag f *ᵥ sqrtWeightVec f = f := by
  ext i
  simp [sqrtWeightDiag, Matrix.mulVec_diagonal, Real.mul_self_sqrt (hf i)]

/-- Weighted centering matrix `H = I - 1 fᵀ`. -/
def centeringMatrix {n : ℕ} (f : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - Matrix.of (fun _ j ↦ f j)

/-- Definitional unfolding for `centeringMatrix`. -/
theorem centeringMatrix_def {n : ℕ} (f : Fin n → ℝ) :
    centeringMatrix f = 1 - Matrix.of (fun _ j ↦ f j) :=
  rfl

/-- Entrywise formula for `centeringMatrix f`. -/
@[simp, grind =]
theorem centeringMatrix_apply {n : ℕ} (f : Fin n → ℝ) (i j : Fin n) :
    centeringMatrix f i j = (if i = j then 1 else 0) - f j := by
  simp [centeringMatrix, Matrix.one_apply]

/-- Row sums of `centeringMatrix f` vanish when `∑ i, f i = 1`. -/
private theorem sum_centeringMatrix_row {n : ℕ} {f : Fin n → ℝ} (hf : ∑ i, f i = 1) (i : Fin n) :
    ∑ j, centeringMatrix f i j = 0 := by
  simp [centeringMatrix_apply, Finset.sum_sub_distrib, hf]

private theorem centeringMatrix_transpose_mulVec {n : ℕ} {f : Fin n → ℝ}
    (hf : ∑ i, f i = 1) :
    (centeringMatrix f)ᵀ *ᵥ f = 0 := by
  ext j
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, centeringMatrix_apply,
    sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Pi.zero_apply]
  rw [← Finset.mul_sum, hf, mul_one, sub_self]

/-- Idempotence `H * H = H` of the weighted centering matrix when `∑ i, f i = 1`. -/
theorem centeringMatrix_sq {n : ℕ} {f : Fin n → ℝ} (hf : ∑ i, f i = 1) :
    centeringMatrix f * centeringMatrix f = centeringMatrix f := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [centeringMatrix_apply, mul_sub, sub_mul, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, ← Finset.sum_mul, hf, one_mul]
  ring

/-- The weighted centering matrix is symmetric if and only if all weights are equal. -/
theorem centeringMatrix_transpose_eq_iff {n : ℕ} (f : Fin n → ℝ) :
    (centeringMatrix f)ᵀ = centeringMatrix f ↔ ∀ i j, f i = f j := by
  rw [← Matrix.ext_iff]
  simp only [Matrix.transpose_apply, centeringMatrix_apply]
  constructor
  · intro h i j
    have hij := h i j
    by_cases hji : i = j
    · subst hji
      rfl
    · simp only [hji, Ne.symm hji, ↓reduceIte, zero_sub, neg_inj] at hij
      exact hij
  · intro h i j
    by_cases hji : i = j
    · subst hji
      rfl
    · simp [hji, Ne.symm hji, h i j]

/-- For positive dimension `n` and unit-sum weights, `Hᵀ = H` if and only if `f` is uniform. -/
theorem centeringMatrix_transpose_eq_iff_uniform {n : ℕ} {f : Fin n → ℝ}
    (hn : 0 < n) (hf : ∑ i, f i = 1) :
    (centeringMatrix f)ᵀ = centeringMatrix f ↔ ∀ i, f i = (n : ℝ)⁻¹ := by
  rw [centeringMatrix_transpose_eq_iff]
  constructor
  · intro h i
    have hsum : ∑ j : Fin n, f j = ∑ _j : Fin n, f i :=
      Finset.sum_congr rfl fun j _ ↦ h j i
    rw [hf, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp
    linarith
  · intro h i j
    rw [h i, h j]

/-- Weighted double-centered matrix `B = -(1 / 2) • (H * D * Hᵀ)`. -/
noncomputable def doubleCenteredMatrix {n : ℕ} (f : Fin n → ℝ) (D : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  -(1 / 2 : ℝ) • (centeringMatrix f * D * (centeringMatrix f)ᵀ)

/-- Definitional unfolding for `doubleCenteredMatrix`. -/
theorem doubleCenteredMatrix_def {n : ℕ} (f : Fin n → ℝ) (D : Matrix (Fin n) (Fin n) ℝ) :
    doubleCenteredMatrix f D = -(1 / 2 : ℝ) • (centeringMatrix f * D * (centeringMatrix f)ᵀ) :=
  rfl

/-- Entrywise formula for `doubleCenteredMatrix`. -/
@[simp, grind =]
theorem doubleCenteredMatrix_apply {n : ℕ} (f : Fin n → ℝ) (D : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) :
    doubleCenteredMatrix f D i j =
      -(1 / 2 : ℝ) * (centeringMatrix f * D * (centeringMatrix f)ᵀ) i j :=
  rfl

/-- Weighted configuration kernel `K = √Π * B * √Π`. -/
noncomputable def configKernel {n : ℕ} (f : Fin n → ℝ) (D : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  sqrtWeightDiag f * doubleCenteredMatrix f D * sqrtWeightDiag f

/-- Definitional unfolding for `configKernel`. -/
theorem configKernel_def {n : ℕ} (f : Fin n → ℝ) (D : Matrix (Fin n) (Fin n) ℝ) :
    configKernel f D = sqrtWeightDiag f * doubleCenteredMatrix f D * sqrtWeightDiag f :=
  rfl

/-- Entrywise formula `K i j = √(f i * f j) * B i j` for nonnegative weight `f i`. -/
theorem configKernel_apply {n : ℕ} (f : Fin n → ℝ) (D : Matrix (Fin n) (Fin n) ℝ)
    {i j : Fin n} (hi : 0 ≤ f i) :
    configKernel f D i j = Real.sqrt (f i * f j) * doubleCenteredMatrix f D i j := by
  rw [configKernel, sqrtWeightDiag, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [sqrtWeightVec_apply]
  rw [Real.sqrt_mul hi]
  ring

/-! ### 2. Standard kernels and spectral decompositions -/

/-- A square matrix `K` is a standard kernel for weights `f` if `K` is positive semidefinite and
annihilates `sqrtWeightVec f`. -/
def IsStandardKernel {n : ℕ} (f : Fin n → ℝ) (K : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  K.PosSemidef ∧ K *ᵥ sqrtWeightVec f = 0

/-- Definitional unfolding for `IsStandardKernel`. -/
theorem isStandardKernel_def {n : ℕ} (f : Fin n → ℝ) (K : Matrix (Fin n) (Fin n) ℝ) :
    IsStandardKernel f K ↔ K.PosSemidef ∧ K *ᵥ sqrtWeightVec f = 0 :=
  Iff.rfl

/-- Unfolding equivalence for `IsStandardKernel`. -/
@[simp, grind =]
theorem isStandardKernel_iff {n : ℕ} {f : Fin n → ℝ} {K : Matrix (Fin n) (Fin n) ℝ} :
    IsStandardKernel f K ↔ K.PosSemidef ∧ K *ᵥ sqrtWeightVec f = 0 :=
  Iff.rfl

/-- A standard kernel is positive semidefinite. -/
theorem IsStandardKernel.posSemidef {n : ℕ} {f : Fin n → ℝ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : IsStandardKernel f K) : K.PosSemidef :=
  hK.1

/-- A standard kernel is Hermitian (symmetric over `ℝ`). -/
theorem IsStandardKernel.isHermitian {n : ℕ} {f : Fin n → ℝ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : IsStandardKernel f K) : K.IsHermitian :=
  hK.1.isHermitian

/-- Right multiplication of a standard kernel with `sqrtWeightVec f` vanishes. -/
theorem IsStandardKernel.mulVec_sqrtWeightVec {n : ℕ} {f : Fin n → ℝ}
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : IsStandardKernel f K) :
    K *ᵥ sqrtWeightVec f = 0 :=
  hK.2

/-- Left multiplication of `sqrtWeightVec f` with a standard kernel vanishes. -/
theorem IsStandardKernel.vecMul_sqrtWeightVec {n : ℕ} {f : Fin n → ℝ}
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : IsStandardKernel f K) :
    sqrtWeightVec f ᵥ* K = 0 := by
  rw [← Matrix.mulVec_transpose, show Kᵀ = K from hK.isHermitian, hK.2]

private theorem sum_weight_mul_centered_col {n r : ℕ} {f : Fin n → ℝ}
    (hf : ∑ i, f i = 1) (X : Matrix (Fin n) (Fin r) ℝ) (k : Fin r) :
    ∑ i, f i * (centeringMatrix f * X) i k = 0 := by
  have hsum : (∑ i, f i * (centeringMatrix f * X) i k) =
      ∑ j, ((centeringMatrix f)ᵀ *ᵥ f) j * X j k := by
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsum]
  simp [centeringMatrix_transpose_mulVec hf]

private theorem sum_centeringMatrix_mul_centered {n r : ℕ} {f : Fin n → ℝ}
    (hf : ∑ i, f i = 1) (X : Matrix (Fin n) (Fin r) ℝ) (i : Fin n) (k : Fin r) :
    ∑ a, centeringMatrix f i a * (centeringMatrix f * X) a k = (centeringMatrix f * X) i k := by
  have h1 : ∀ a, centeringMatrix f i a * (centeringMatrix f * X) a k =
      (if i = a then 1 else 0) * (centeringMatrix f * X) a k -
        f a * (centeringMatrix f * X) a k := fun a ↦ by
    rw [centeringMatrix_apply]
    ring
  simp_rw [h1, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, sum_weight_mul_centered_col hf X k, sub_zero]

private theorem centered_entry_sub_centered_entry {n r : ℕ} (f : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin r) ℝ) (a b : Fin n) (k : Fin r) :
    (centeringMatrix f * X) a k - (centeringMatrix f * X) b k = X a k - X b k := by
  have h1 : ∀ u, (centeringMatrix f * X) u k = X u k - ∑ c, f c * X c k := fun u ↦ by
    rw [Matrix.mul_apply]
    have h2 : ∀ c, centeringMatrix f u c * X c k =
        (if u = c then 1 else 0) * X c k - f c * X c k := fun c ↦ by
      rw [centeringMatrix_apply]
      ring
    simp_rw [h2, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  rw [h1 a, h1 b]
  ring

/-- For squared Euclidean dissimilarities `D i j = ∑ k, (X i k - X j k) ^ 2` and unit-sum
weights, the double-centered matrix equals `(H * X) * (H * X)ᵀ`. -/
theorem doubleCenteredMatrix_eq_centered_mul_transpose {n r : ℕ}
    {f : Fin n → ℝ} {D : Matrix (Fin n) (Fin n) ℝ} {X : Matrix (Fin n) (Fin r) ℝ}
    (hD : ∀ i j, D i j = ∑ k : Fin r, (X i k - X j k) ^ 2) (hf : ∑ i, f i = 1) :
    doubleCenteredMatrix f D = (centeringMatrix f * X) * (centeringMatrix f * X)ᵀ := by
  ext i j
  rw [doubleCenteredMatrix_apply]
  set Y := centeringMatrix f * X
  have hrow : ∀ u, ∑ a, centeringMatrix f u a = 0 := sum_centeringMatrix_row hf
  have hmul : ∀ u k, ∑ a, centeringMatrix f u a * Y a k = Y u k :=
    sum_centeringMatrix_mul_centered hf X
  have hD' : ∀ a b, D a b = ∑ k : Fin r, (Y a k - Y b k) ^ 2 := fun a b ↦ by
    rw [hD a b]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [centered_entry_sub_centered_entry]
  have hHDH : (centeringMatrix f * D * (centeringMatrix f)ᵀ) i j =
      -2 * ∑ k : Fin r, Y i k * Y j k := by
    rw [Matrix.mul_apply]
    have hstep1 : (∑ b, (centeringMatrix f * D) i b * (centeringMatrix f)ᵀ b j) =
        ∑ a, ∑ b, centeringMatrix f i a * D a b * centeringMatrix f j b := by
      simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      exact Finset.sum_comm
    rw [hstep1]
    simp_rw [hD', Finset.mul_sum, Finset.sum_mul]
    have hswap : (∑ a, ∑ b, ∑ k : Fin r,
          centeringMatrix f i a * (Y a k - Y b k) ^ 2 * centeringMatrix f j b) =
        ∑ k : Fin r, ∑ a, ∑ b,
          centeringMatrix f i a * (Y a k - Y b k) ^ 2 * centeringMatrix f j b := by
      have h1 : ∀ a, (∑ b, ∑ k : Fin r,
            centeringMatrix f i a * (Y a k - Y b k) ^ 2 * centeringMatrix f j b) =
          ∑ k : Fin r, ∑ b,
            centeringMatrix f i a * (Y a k - Y b k) ^ 2 * centeringMatrix f j b :=
        fun a ↦ Finset.sum_comm
      simp_rw [h1]
      exact Finset.sum_comm
    rw [hswap]
    have hcomm : ∀ k : Fin r,
        (∑ a, ∑ b, centeringMatrix f i a * (Y a k - Y b k) ^ 2 * centeringMatrix f j b) =
        -2 * (Y i k * Y j k) := fun k ↦ by
      have hexp : ∀ a b, centeringMatrix f i a * (Y a k - Y b k) ^ 2 * centeringMatrix f j b =
          (centeringMatrix f i a * Y a k ^ 2) * centeringMatrix f j b -
          2 * ((centeringMatrix f i a * Y a k) * (centeringMatrix f j b * Y b k)) +
          centeringMatrix f i a * (centeringMatrix f j b * Y b k ^ 2) := fun a b ↦ by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hT1 : (∑ a, ∑ b, (centeringMatrix f i a * Y a k ^ 2) * centeringMatrix f j b) = 0 :=
        Finset.sum_eq_zero fun a _ ↦ by rw [← Finset.mul_sum, hrow j, mul_zero]
      have hT3 : (∑ a, ∑ b, centeringMatrix f i a * (centeringMatrix f j b * Y b k ^ 2)) = 0 := by
        have h3 : ∀ a, (∑ b, centeringMatrix f i a * (centeringMatrix f j b * Y b k ^ 2)) =
            centeringMatrix f i a * ∑ b, centeringMatrix f j b * Y b k ^ 2 :=
          fun a ↦ (Finset.mul_sum _ _ _).symm
        simp_rw [h3]
        rw [← Finset.sum_mul, hrow i, zero_mul]
      have hT2 : (∑ a, ∑ b, 2 * ((centeringMatrix f i a * Y a k) *
          (centeringMatrix f j b * Y b k))) = 2 * (Y i k * Y j k) := by
        have h2a : ∀ a, (∑ b, 2 * ((centeringMatrix f i a * Y a k) *
            (centeringMatrix f j b * Y b k))) =
            2 * (centeringMatrix f i a * Y a k) * ∑ b, centeringMatrix f j b * Y b k := fun a ↦ by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          ring
        simp_rw [h2a, hmul j, ← Finset.sum_mul, ← Finset.mul_sum, hmul i]
        ring
      rw [hT1, hT2, hT3]
      ring
    simp_rw [hcomm]
  rw [hHDH, Matrix.mul_apply]
  simp only [Matrix.transpose_apply]
  ring

/-- The configuration kernel `configKernel f D` of a weighted squared Euclidean configuration is a
standard kernel. -/
theorem isStandardKernel_configKernel {n r : ℕ} {f : Fin n → ℝ}
    {D : Matrix (Fin n) (Fin n) ℝ} (hf : IsWeightVector f)
    (hD : IsSquaredEuclidean (r := r) D) :
    IsStandardKernel f (configKernel f D) := by
  obtain ⟨X, hX⟩ := hD
  have hB : doubleCenteredMatrix f D = (centeringMatrix f * X) * (centeringMatrix f * X)ᵀ :=
    doubleCenteredMatrix_eq_centered_mul_transpose hX hf.2
  let M : Matrix (Fin n) (Fin r) ℝ := sqrtWeightDiag f * (centeringMatrix f * X)
  have hK : configKernel f D = M * Mᵀ := by
    rw [configKernel, hB]
    simp [M, Matrix.mul_assoc, Matrix.transpose_mul]
  refine ⟨?_, ?_⟩
  · rw [hK]
    simpa using Matrix.posSemidef_self_mul_conjTranspose M
  · rw [hK, ← Matrix.mulVec_mulVec]
    have hMt : Mᵀ *ᵥ sqrtWeightVec f = 0 := by
      rw [show Mᵀ = Xᵀ * (centeringMatrix f)ᵀ * sqrtWeightDiag f by
        simp [M, Matrix.transpose_mul, Matrix.mul_assoc]]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      rw [sqrtWeightDiag_mulVec_sqrtWeightVec hf.nonneg,
        centeringMatrix_transpose_mulVec hf.sum_eq_one, Matrix.mulVec_zero]
    rw [hMt, Matrix.mulVec_zero]

/-- Full spectral decomposition of a standard kernel `K`: there exist an orthogonal matrix `Uhat`
and nonnegative eigenvalues `lamhat` with `lamhat 0 = 0`, decreasing nontrivial eigenvalues, first
column `Uhat *ᵥ e₀ = sqrtWeightVec f`, and `K = Uhat * diag(lamhat) * Uhatᵀ`. -/
theorem exists_full_spectral_decomp {n : ℕ} (hn : 1 ≤ n)
    {f : Fin n → ℝ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hf : IsWeightVector f) (hK : IsStandardKernel f K) :
    ∃ (Uhat : Matrix.orthogonalGroup (Fin n) ℝ) (lamhat : Fin n → ℝ),
      lamhat ⟨0, hn⟩ = 0 ∧
      (∀ α, 0 ≤ lamhat α) ∧
      (∀ α β : Fin n, 0 < α.1 → α ≤ β → lamhat β ≤ lamhat α) ∧
      Uhat.1 *ᵥ Pi.single ⟨0, hn⟩ 1 = sqrtWeightVec f ∧
      K = Uhat.1 * Matrix.diagonal lamhat * Uhat.1ᵀ := by
  let w₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (sqrtWeightVec f)
  have hw₀_inner : ⟪w₀, w₀⟫_ℝ = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    exact dotProduct_sqrtWeightVec_self hf
  have hw₀_ne : w₀ ≠ 0 := by
    intro h
    rw [h, inner_zero_left] at hw₀_inner
    exact zero_ne_one hw₀_inner
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := (ℝ ∙ w₀)ᗮ
  have hfin1 : Module.finrank ℝ (ℝ ∙ w₀) = 1 := finrank_span_singleton hw₀_ne
  have hfin2 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ w₀)
  rw [hfin1, finrank_euclideanSpace_fin] at hfin2
  change 1 + Module.finrank ℝ S = n at hfin2
  have hfin : Module.finrank ℝ S = n - 1 := by omega
  let T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin K
  have hT : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hK.isHermitian
  have hTw₀ : T w₀ = 0 := by
    ext i
    simpa [T, w₀] using congr_fun hK.2 i
  have hS_inv : ∀ x ∈ S, T x ∈ S := by
    intro x hx
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hx ⊢
    rw [← hT w₀ x, hTw₀, inner_zero_left]
  let T_S : S →ₗ[ℝ] S := T.restrict hS_inv
  have hTS : T_S.IsSymmetric := hT.restrict_invariant hS_inv
  let b_S : OrthonormalBasis (Fin (n - 1)) ℝ S := hTS.eigenvectorBasis hfin
  let μ : Fin (n - 1) → ℝ := hTS.eigenvalues hfin
  have hanti_μ : Antitone μ := hTS.eigenvalues_antitone hfin
  have hμ_nonneg : ∀ α : Fin (n - 1), 0 ≤ μ α := by
    intro α
    have heig : T (b_S α : EuclideanSpace ℝ (Fin n)) =
        μ α • (b_S α : EuclideanSpace ℝ (Fin n)) :=
      congrArg Subtype.val (hTS.apply_eigenvectorBasis hfin α)
    have hnorm : ⟪(b_S α : EuclideanSpace ℝ (Fin n)),
        (b_S α : EuclideanSpace ℝ (Fin n))⟫_ℝ = 1 := by
      change ⟪b_S α, b_S α⟫_ℝ = 1
      simp
    have hinner : ⟪(b_S α : EuclideanSpace ℝ (Fin n)),
        T (b_S α : EuclideanSpace ℝ (Fin n))⟫_ℝ = μ α := by
      rw [heig, real_inner_smul_right, hnorm, mul_one]
    have hquad : ⟪(b_S α : EuclideanSpace ℝ (Fin n)),
        T (b_S α : EuclideanSpace ℝ (Fin n))⟫_ℝ =
        (b_S α : EuclideanSpace ℝ (Fin n)).ofLp ⬝ᵥ
          (K *ᵥ (b_S α : EuclideanSpace ℝ (Fin n)).ofLp) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      simp [T]
    have hpos := hK.1.dotProduct_mulVec_nonneg (b_S α : EuclideanSpace ℝ (Fin n)).ofLp
    simp only [star_trivial] at hpos
    linarith
  let v : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦
    if hi : i.1 = 0 then w₀ else (b_S ⟨i.1 - 1, by omega⟩ : EuclideanSpace ℝ (Fin n))
  let lamhat : Fin n → ℝ := fun i ↦
    if hi : i.1 = 0 then 0 else μ ⟨i.1 - 1, by omega⟩
  have hon : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
    · have hij : i = j := Fin.ext (by omega)
      subst hij
      have hvi : v i = w₀ := by simp [v, hi]
      rw [hvi, hw₀_inner]
      simp only [ite_true]
    · have hij : i ≠ j := Fin.ext_iff.not.mpr (by omega)
      have hmem : (b_S ⟨j.1 - 1, by omega⟩ : EuclideanSpace ℝ (Fin n)) ∈ S :=
        (b_S ⟨j.1 - 1, by omega⟩).2
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hmem
      have hvi : v i = w₀ := by simp [v, hi]
      have hvj : v j = (b_S ⟨j.1 - 1, by omega⟩ : EuclideanSpace ℝ (Fin n)) := by simp [v, hj]
      rw [hvi, hvj, hmem]
      simp only [hij, ite_false]
    · have hij : i ≠ j := Fin.ext_iff.not.mpr (by omega)
      have hmem : (b_S ⟨i.1 - 1, by omega⟩ : EuclideanSpace ℝ (Fin n)) ∈ S :=
        (b_S ⟨i.1 - 1, by omega⟩).2
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hmem
      have hvi : v i = (b_S ⟨i.1 - 1, by omega⟩ : EuclideanSpace ℝ (Fin n)) := by simp [v, hi]
      have hvj : v j = w₀ := by simp [v, hj]
      rw [hvi, hvj, hmem]
      simp only [hij, ite_false]
    · have hij_iff : (⟨i.1 - 1, by omega⟩ : Fin (n - 1)) = ⟨j.1 - 1, by omega⟩ ↔ i = j := by
        simp only [Fin.ext_iff]
        omega
      have hvi : v i = (b_S ⟨i.1 - 1, by omega⟩ : EuclideanSpace ℝ (Fin n)) := by simp [v, hi]
      have hvj : v j = (b_S ⟨j.1 - 1, by omega⟩ : EuclideanSpace ℝ (Fin n)) := by simp [v, hj]
      rw [hvi, hvj]
      change ⟪b_S ⟨i.1 - 1, by omega⟩, b_S ⟨j.1 - 1, by omega⟩⟫_ℝ = if i = j then 1 else 0
      simp only [orthonormal_iff_ite.mp b_S.orthonormal, hij_iff]
  have hsp : (Submodule.span ℝ (Set.range v))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    rw [Submodule.mem_orthogonal] at hy
    have hyS : y ∈ S := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      have hv0 : v ⟨0, hn⟩ = w₀ := by simp [v]
      rw [← hv0]
      exact hy _ (Submodule.subset_span ⟨⟨0, hn⟩, rfl⟩)
    have hy_repr : ∀ α : Fin (n - 1), ⟪b_S α, (⟨y, hyS⟩ : S)⟫_ℝ = 0 := by
      intro α
      let k : Fin n := ⟨α.1 + 1, by omega⟩
      have hk0 : k.1 ≠ 0 := by simp [k]
      have hk_eq : (⟨k.1 - 1, by omega⟩ : Fin (n - 1)) = α := Fin.ext (by simp [k])
      have hvk : v k = (b_S α : EuclideanSpace ℝ (Fin n)) := by
        simp [v, hk0, hk_eq]
      change ⟪(b_S α : EuclideanSpace ℝ (Fin n)), y⟫_ℝ = 0
      rw [← hvk]
      exact hy _ (Submodule.subset_span ⟨k, rfl⟩)
    have hyS0 : (⟨y, hyS⟩ : S) = 0 := by
      rw [← b_S.sum_repr ⟨y, hyS⟩]
      simp [OrthonormalBasis.repr_apply_apply, hy_repr]
    exact congrArg Subtype.val hyS0
  let b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    OrthonormalBasis.mkOfOrthogonalEqBot hon hsp
  have hb_apply : ∀ i, b i = v i :=
    fun i ↦ congr_fun (OrthonormalBasis.coe_of_orthogonal_eq_bot_mk hon hsp) i
  let Uhat₀ : Matrix (Fin n) (Fin n) ℝ :=
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.toMatrix b.toBasis
  have hUhat_mem : Uhat₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
    (EuclideanSpace.basisFun (Fin n) ℝ).toMatrix_orthonormalBasis_mem_orthogonal b
  let Uhat : Matrix.orthogonalGroup (Fin n) ℝ := ⟨Uhat₀, hUhat_mem⟩
  refine ⟨Uhat, lamhat, ?_, ?_, ?_, ?_, ?_⟩
  · simp [lamhat]
  · intro α
    by_cases hα : α.1 = 0
    · simp [lamhat, hα]
    · simp [lamhat, hα, hμ_nonneg]
  · intro α β hα hαβ
    have hα0 : α.1 ≠ 0 := hα.ne'
    have hβ0 : β.1 ≠ 0 := by
      have : α.1 ≤ β.1 := hαβ
      omega
    simp only [lamhat, hα0, dite_false, hβ0]
    exact hanti_μ (Fin.mk_le_mk.mpr (by omega))
  · ext i
    simp [Uhat, Uhat₀, Module.Basis.toMatrix_apply, hb_apply, v, w₀]
  · have hKU : K * Uhat.1 = Uhat.1 * Matrix.diagonal lamhat := by
      ext i k
      have hU_entry : ∀ r c : Fin n, Uhat.1 r c = (b c).ofLp r := fun r c ↦ by
        simp [Uhat, Uhat₀, Module.Basis.toMatrix_apply]
      have hTb : T (b k) = lamhat k • b k := by
        rw [hb_apply k]
        by_cases hk : k.1 = 0
        · simp [v, lamhat, hk, hTw₀]
        · simp only [v, lamhat, hk, dite_false]
          exact congrArg Subtype.val (hTS.apply_eigenvectorBasis hfin ⟨k.1 - 1, by omega⟩)
      have hKb : (K *ᵥ (b k).ofLp) i = (b k).ofLp i * lamhat k := by
        have h1 : (K *ᵥ (b k).ofLp) i = (T (b k)).ofLp i := rfl
        rw [h1, hTb]
        simp [mul_comm]
      rw [Matrix.mul_apply, Matrix.mul_diagonal]
      simp_rw [hU_entry]
      change (K *ᵥ (b k).ofLp) i = (b k).ofLp i * lamhat k
      exact hKb
    have hUU : Uhat.1 * Uhat.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp Uhat.2
    calc K = K * (Uhat.1 * Uhat.1ᵀ) := by rw [hUU, Matrix.mul_one]
      _ = (K * Uhat.1) * Uhat.1ᵀ := by rw [Matrix.mul_assoc]
      _ = Uhat.1 * Matrix.diagonal lamhat * Uhat.1ᵀ := by rw [hKU]

/-- A reduced orthonormal frame `U : Matrix (Fin n) (Fin (n - 1)) ℝ` for weights `f` satisfies
`U * Uᵀ = I - √f √fᵀ`, `Uᵀ * U = I`, and `Uᵀ *ᵥ √f = 0`. -/
def IsReducedFrame {n : ℕ} (f : Fin n → ℝ) (U : Matrix (Fin n) (Fin (n - 1)) ℝ) : Prop :=
  (U * Uᵀ = 1 - Matrix.vecMulVec (sqrtWeightVec f) (sqrtWeightVec f)) ∧
    (Uᵀ * U = 1) ∧
    (Uᵀ *ᵥ sqrtWeightVec f = 0)

/-- Definitional unfolding for `IsReducedFrame`. -/
theorem isReducedFrame_def {n : ℕ} (f : Fin n → ℝ) (U : Matrix (Fin n) (Fin (n - 1)) ℝ) :
    IsReducedFrame f U ↔
      (U * Uᵀ = 1 - Matrix.vecMulVec (sqrtWeightVec f) (sqrtWeightVec f)) ∧
        (Uᵀ * U = 1) ∧
        (Uᵀ *ᵥ sqrtWeightVec f = 0) :=
  Iff.rfl

/-- Unfolding equivalence for `IsReducedFrame`. -/
@[simp, grind =]
theorem isReducedFrame_iff {n : ℕ} {f : Fin n → ℝ} {U : Matrix (Fin n) (Fin (n - 1)) ℝ} :
    IsReducedFrame f U ↔
      (U * Uᵀ = 1 - Matrix.vecMulVec (sqrtWeightVec f) (sqrtWeightVec f)) ∧
        (Uᵀ * U = 1) ∧
        (Uᵀ *ᵥ sqrtWeightVec f = 0) :=
  Iff.rfl

/-- Reduced spectral decomposition of a standard kernel `K`: discarding the trivial zero-eigenvalue
direction `sqrtWeightVec f` yields a reduced frame `U : Matrix (Fin n) (Fin (n - 1)) ℝ` and
antitone nonnegative eigenvalues `lam : Fin (n - 1) → ℝ` with `K = U * diag(lam) * Uᵀ`. -/
theorem exists_reduced_spectral_decomp {n : ℕ} (hn : 1 ≤ n)
    {f : Fin n → ℝ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hf : IsWeightVector f) (hK : IsStandardKernel f K) :
    ∃ (U : Matrix (Fin n) (Fin (n - 1)) ℝ) (lam : Fin (n - 1) → ℝ),
      IsReducedFrame f U ∧
      (∀ α, 0 ≤ lam α) ∧
      Antitone lam ∧
      K = U * Matrix.diagonal lam * Uᵀ := by
  obtain ⟨Uhat, lamhat, h0, hnonneg, hanti, hcol, hspec⟩ := exists_full_spectral_decomp hn hf hK
  let e : Fin ((n - 1) + 1) ≃ Fin n := finCongr (Nat.sub_add_cancel hn)
  let U : Matrix (Fin n) (Fin (n - 1)) ℝ := Matrix.of fun i α ↦ Uhat.1 i (e α.succ)
  let lam : Fin (n - 1) → ℝ := fun α ↦ lamhat (e α.succ)
  have he0 : e 0 = ⟨0, hn⟩ := Fin.ext rfl
  have hcol0 : ∀ i, Uhat.1 i (e 0) = sqrtWeightVec f i := fun i ↦ by
    rw [he0]
    simpa [Matrix.mulVec_single_one] using congr_fun hcol i
  have hUU : Uhat.1 * Uhat.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp Uhat.2
  have hUtU : Uhat.1ᵀ * Uhat.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp Uhat.2
  refine ⟨U, lam, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · ext i j
    have hij := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j) hUU
    rw [Matrix.mul_apply, ← e.sum_comp, Fin.sum_univ_succ] at hij
    simp only [Matrix.transpose_apply, hcol0] at hij
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.vecMulVec_apply, U, Matrix.of_apply]
    linarith
  · ext α β
    have hab := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M (e α.succ) (e β.succ)) hUtU
    have hinj : e α.succ = e β.succ ↔ α = β :=
      e.apply_eq_iff_eq.trans Fin.succ_inj
    simpa [Matrix.mul_apply, U, Matrix.one_apply, hinj] using hab
  · ext α
    have ha0 := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M (e α.succ) (e 0)) hUtU
    have hne : e α.succ ≠ e 0 := fun h ↦ Fin.succ_ne_zero α (e.injective h)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hcol0, Matrix.one_apply, hne,
      ite_false] at ha0
    simpa [Matrix.mulVec, dotProduct, U] using ha0
  · intro α
    exact hnonneg (e α.succ)
  · intro α β hαβ
    apply hanti
    · exact Nat.succ_pos α.1
    · exact Fin.mk_le_mk.mpr (Nat.succ_le_succ hαβ)
  · ext i j
    rw [hspec]
    have hLHS : (Uhat.1 * Matrix.diagonal lamhat * Uhat.1ᵀ) i j =
        ∑ k : Fin n, Uhat.1 i k * lamhat k * Uhat.1 j k := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    have hRHS : (U * Matrix.diagonal lam * Uᵀ) i j =
        ∑ α : Fin (n - 1), U i α * lam α * U j α := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    rw [hLHS, hRHS, ← e.sum_comp, Fin.sum_univ_succ, he0, h0, mul_zero, zero_mul, zero_add]
    rfl

/-! ### 3. Factorial coordinates, inertia, and bijection with standard kernels -/

/-- Factorial coordinates `X_{iα} = U_{iα} √lam_α / √f_i` from a reduced spectral decomposition. -/
noncomputable def factorialCoords {n : ℕ} (f : Fin n → ℝ)
    (U : Matrix (Fin n) (Fin (n - 1)) ℝ) (lam : Fin (n - 1) → ℝ) :
    Matrix (Fin n) (Fin (n - 1)) ℝ :=
  Matrix.of fun i α ↦ U i α * Real.sqrt (lam α) / Real.sqrt (f i)

/-- Definitional unfolding for `factorialCoords`. -/
theorem factorialCoords_def {n : ℕ} (f : Fin n → ℝ)
    (U : Matrix (Fin n) (Fin (n - 1)) ℝ) (lam : Fin (n - 1) → ℝ) :
    factorialCoords f U lam = Matrix.of fun i α ↦ U i α * Real.sqrt (lam α) / Real.sqrt (f i) :=
  rfl

/-- Entrywise formula for `factorialCoords`. -/
@[simp, grind =]
theorem factorialCoords_apply {n : ℕ} (f : Fin n → ℝ)
    (U : Matrix (Fin n) (Fin (n - 1)) ℝ) (lam : Fin (n - 1) → ℝ)
    (i : Fin n) (α : Fin (n - 1)) :
    factorialCoords f U lam i α = U i α * Real.sqrt (lam α) / Real.sqrt (f i) :=
  rfl

/-- Kernel reconstructibility from a reduced spectral decomposition: `K = U * diag(lam) * Uᵀ`
determines the dissimilarity matrix `D` as
`K i i / f i + K j j / f j - 2 * K i j / √(f i * f j)`. -/
noncomputable def dissimFromKernel {n : ℕ} (f : Fin n → ℝ) (K : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ K i i / f i + K j j / f j - 2 * K i j / Real.sqrt (f i * f j)

/-- Definitional unfolding for `dissimFromKernel`. -/
theorem dissimFromKernel_def {n : ℕ} (f : Fin n → ℝ) (K : Matrix (Fin n) (Fin n) ℝ) :
    dissimFromKernel f K =
      Matrix.of fun i j ↦ K i i / f i + K j j / f j - 2 * K i j / Real.sqrt (f i * f j) :=
  rfl

/-- Entrywise formula for `dissimFromKernel`. -/
@[simp, grind =]
theorem dissimFromKernel_apply {n : ℕ} (f : Fin n → ℝ) (K : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) :
    dissimFromKernel f K i j =
      K i i / f i + K j j / f j - 2 * K i j / Real.sqrt (f i * f j) :=
  rfl

private theorem sqDist_factorialCoords_eq_dissimFromKernel {n : ℕ} {f : Fin n → ℝ}
    {K : Matrix (Fin n) (Fin n) ℝ} {U : Matrix (Fin n) (Fin (n - 1)) ℝ}
    {lam : Fin (n - 1) → ℝ}
    (hf : ∀ i, 0 < f i) (hlam : ∀ α, 0 ≤ lam α)
    (hK : K = U * Matrix.diagonal lam * Uᵀ) (i j : Fin n) :
    ∑ α : Fin (n - 1), (factorialCoords f U lam i α - factorialCoords f U lam j α) ^ 2 =
      dissimFromKernel f K i j := by
  have hcross : ∀ a b : Fin n,
      (∑ α : Fin (n - 1), factorialCoords f U lam a α * factorialCoords f U lam b α) =
      K a b / Real.sqrt (f a * f b) := fun a b ↦ by
    have hK_entry : K a b = ∑ α : Fin (n - 1), U a α * lam α * U b α := by
      rw [hK, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    have hterm : ∀ α : Fin (n - 1),
        factorialCoords f U lam a α * factorialCoords f U lam b α =
        (U a α * lam α * U b α) / Real.sqrt (f a * f b) := fun α ↦ by
      simp only [factorialCoords_apply]
      rw [Real.sqrt_mul (hf a).le]
      have hsq : Real.sqrt (lam α) * Real.sqrt (lam α) = lam α := Real.mul_self_sqrt (hlam α)
      calc (U a α * Real.sqrt (lam α) / Real.sqrt (f a)) *
            (U b α * Real.sqrt (lam α) / Real.sqrt (f b))
        _ = (U a α * (Real.sqrt (lam α) * Real.sqrt (lam α)) * U b α) /
            (Real.sqrt (f a) * Real.sqrt (f b)) := by ring
        _ = (U a α * lam α * U b α) / (Real.sqrt (f a) * Real.sqrt (f b)) := by rw [hsq]
    simp_rw [hterm, ← Finset.sum_div, hK_entry]
  have hsq_term : ∀ α : Fin (n - 1),
      (factorialCoords f U lam i α - factorialCoords f U lam j α) ^ 2 =
      factorialCoords f U lam i α * factorialCoords f U lam i α +
      factorialCoords f U lam j α * factorialCoords f U lam j α -
      2 * (factorialCoords f U lam i α * factorialCoords f U lam j α) := fun α ↦ by ring
  rw [Finset.sum_congr rfl fun α _ ↦ hsq_term α, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, hcross i i, hcross j j, hcross i j,
    Real.sqrt_mul_self (hf i).le, Real.sqrt_mul_self (hf j).le, dissimFromKernel_apply]
  ring

/-- Inverse map from standard kernels back to squared Euclidean dissimilarity matrices: for any
weight vector `f` and squared Euclidean dissimilarity matrix `D`,
`dissimFromKernel f (configKernel f D) = D`. -/
theorem dissimFromKernel_configKernel {n r : ℕ} {f : Fin n → ℝ}
    {D : Matrix (Fin n) (Fin n) ℝ} (hf : IsWeightVector f)
    (hD : IsSquaredEuclidean (r := r) D) :
    dissimFromKernel f (configKernel f D) = D := by
  obtain ⟨X, hX⟩ := hD
  have hB : doubleCenteredMatrix f D = (centeringMatrix f * X) * (centeringMatrix f * X)ᵀ :=
    doubleCenteredMatrix_eq_centered_mul_transpose hX hf.2
  set Y := centeringMatrix f * X
  ext i j
  rw [dissimFromKernel_apply,
    configKernel_apply f D (hf.nonneg i),
    configKernel_apply f D (hf.nonneg j),
    configKernel_apply f D (hf.nonneg i)]
  have hsi : Real.sqrt (f i * f i) = f i := Real.sqrt_mul_self (hf.nonneg i)
  have hsj : Real.sqrt (f j * f j) = f j := Real.sqrt_mul_self (hf.nonneg j)
  have hsij : Real.sqrt (f i * f j) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos (hf.pos i) (hf.pos j))).ne'
  rw [hsi, hsj, mul_div_cancel_left₀ _ (hf.ne_zero i),
    mul_div_cancel_left₀ _ (hf.ne_zero j),
    show 2 * (Real.sqrt (f i * f j) * doubleCenteredMatrix f D i j) / Real.sqrt (f i * f j) =
      2 * doubleCenteredMatrix f D i j by field_simp]
  rw [hB]
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  have hexp : (∑ k : Fin r, Y i k * Y i k) + (∑ k : Fin r, Y j k * Y j k) -
      2 * ∑ k : Fin r, Y i k * Y j k = ∑ k : Fin r, (Y i k - Y j k) ^ 2 := by
    simp_rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hexp, hX i j]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [centered_entry_sub_centered_entry]

/-- Factorial coordinates reproduce the squared Euclidean dissimilarities `D`. -/
theorem sqDist_factorialCoords_eq {n r : ℕ} {f : Fin n → ℝ}
    {D : Matrix (Fin n) (Fin n) ℝ} {U : Matrix (Fin n) (Fin (n - 1)) ℝ}
    {lam : Fin (n - 1) → ℝ}
    (hf : IsWeightVector f) (hD : IsSquaredEuclidean (r := r) D)
    (hlam : ∀ α, 0 ≤ lam α)
    (hK : configKernel f D = U * Matrix.diagonal lam * Uᵀ) (i j : Fin n) :
    ∑ α : Fin (n - 1), (factorialCoords f U lam i α - factorialCoords f U lam j α) ^ 2 = D i j := by
  rw [sqDist_factorialCoords_eq_dissimFromKernel hf.pos hlam hK i j]
  exact congrArg (fun M ↦ M i j) (dissimFromKernel_configKernel hf hD)

/-- Total configuration inertia `(1 / 2) * ∑ i j, f i * f j * D i j` equals
`trace (configKernel f D)` and also equals the sum `∑ α, lam α` of nontrivial eigenvalues. -/
theorem inertia_eq_trace_eq_sum_eigenvalues {n r : ℕ} {f : Fin n → ℝ}
    {D : Matrix (Fin n) (Fin n) ℝ} {U : Matrix (Fin n) (Fin (n - 1)) ℝ}
    {lam : Fin (n - 1) → ℝ}
    (hf : IsWeightVector f) (hD : IsSquaredEuclidean (r := r) D)
    (hU : IsReducedFrame f U)
    (hK : configKernel f D = U * Matrix.diagonal lam * Uᵀ) :
    (1 / 2 : ℝ) * ∑ i, ∑ j, f i * f j * D i j = Matrix.trace (configKernel f D) ∧
      Matrix.trace (configKernel f D) = ∑ α : Fin (n - 1), lam α := by
  obtain ⟨X, hX⟩ := hD
  have hB : doubleCenteredMatrix f D = (centeringMatrix f * X) * (centeringMatrix f * X)ᵀ :=
    doubleCenteredMatrix_eq_centered_mul_transpose hX hf.2
  set Y := centeringMatrix f * X
  constructor
  · have htr : Matrix.trace (configKernel f D) = ∑ k : Fin r, ∑ i, f i * Y i k ^ 2 := by
      rw [Matrix.trace]
      have hdiag : ∀ i, configKernel f D i i = f i * ∑ k : Fin r, Y i k ^ 2 := fun i ↦ by
        rw [configKernel_apply f D (hf.nonneg i),
          Real.sqrt_mul_self (hf.nonneg i), hB]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, sq]
      simp_rw [Matrix.diag_apply, hdiag, Finset.mul_sum]
      exact Finset.sum_comm
    have hin : (1 / 2 : ℝ) * ∑ i, ∑ j, f i * f j * D i j =
        ∑ k : Fin r, ∑ i, f i * Y i k ^ 2 := by
      have hD' : ∀ i j, f i * f j * D i j = ∑ k : Fin r, f i * f j * (Y i k - Y j k) ^ 2 :=
        fun i j ↦ by
          rw [hX i j, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [centered_entry_sub_centered_entry]
      simp_rw [hD']
      have hswap : (∑ i, ∑ j, ∑ k : Fin r, f i * f j * (Y i k - Y j k) ^ 2) =
          ∑ k : Fin r, ∑ i, ∑ j, f i * f j * (Y i k - Y j k) ^ 2 := by
        have h1 : ∀ i, (∑ j, ∑ k : Fin r, f i * f j * (Y i k - Y j k) ^ 2) =
            ∑ k : Fin r, ∑ j, f i * f j * (Y i k - Y j k) ^ 2 :=
          fun i ↦ Finset.sum_comm
        simp_rw [h1]
        exact Finset.sum_comm
      rw [hswap, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hexp : ∀ i j, f i * f j * (Y i k - Y j k) ^ 2 =
          (f i * Y i k ^ 2) * f j - 2 * ((f i * Y i k) * (f j * Y j k)) +
          f i * (f j * Y j k ^ 2) := fun i j ↦ by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hT1 : (∑ i, ∑ j, (f i * Y i k ^ 2) * f j) = ∑ i, f i * Y i k ^ 2 := by
        have h1 : ∀ i, (∑ j, (f i * Y i k ^ 2) * f j) = f i * Y i k ^ 2 :=
          fun i ↦ by rw [← Finset.mul_sum, hf.sum_eq_one, mul_one]
        simp [h1]
      have hT3 : (∑ i, ∑ j, f i * (f j * Y j k ^ 2)) = ∑ j, f j * Y j k ^ 2 := by
        have h3 : ∀ i, (∑ j, f i * (f j * Y j k ^ 2)) = f i * ∑ j, f j * Y j k ^ 2 :=
          fun i ↦ (Finset.mul_sum _ _ _).symm
        simp_rw [h3]
        rw [← Finset.sum_mul, hf.sum_eq_one, one_mul]
      have hT2 : (∑ i, ∑ j, 2 * ((f i * Y i k) * (f j * Y j k))) = 0 := by
        have hYk : ∑ j, f j * Y j k = 0 := sum_weight_mul_centered_col hf.sum_eq_one X k
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have h2a : ∀ j, 2 * ((f i * Y i k) * (f j * Y j k)) =
            2 * (f i * Y i k) * (f j * Y j k) := fun j ↦ by ring
        simp_rw [h2a, ← Finset.mul_sum, hYk, mul_zero]
      rw [hT1, hT2, hT3]
      ring
    rw [htr, hin]
  · rw [hK, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU.2.1, Matrix.one_mul,
      Matrix.trace_diagonal]

/-- Every standard kernel `K` induces a squared Euclidean dissimilarity matrix
`dissimFromKernel f K` in dimension `n - 1`. -/
theorem isSquaredEuclidean_dissimFromKernel {n : ℕ} {f : Fin n → ℝ}
    {K : Matrix (Fin n) (Fin n) ℝ} (hf : IsWeightVector f)
    (hK : IsStandardKernel f K) :
    IsSquaredEuclidean (r := n - 1) (dissimFromKernel f K) := by
  obtain ⟨U, lam, _, hlam, _, hspec⟩ := exists_reduced_spectral_decomp hf.one_le_n hf hK
  refine ⟨factorialCoords f U lam, fun i j ↦ ?_⟩
  exact (sqDist_factorialCoords_eq_dissimFromKernel hf.pos hlam hspec i j).symm

/-- For any standard kernel `K`, `configKernel f (dissimFromKernel f K) = K`. -/
theorem configKernel_dissimFromKernel {n : ℕ} {f : Fin n → ℝ}
    {K : Matrix (Fin n) (Fin n) ℝ} (hf : IsWeightVector f)
    (hK : IsStandardKernel f K) :
    configKernel f (dissimFromKernel f K) = K := by
  have hKsymm : ∀ a b, K a b = K b a := fun a b ↦
    congrArg (fun M ↦ M a b) hK.isHermitian.symm
  have hHrow : ∀ u, ∑ a, centeringMatrix f u a = 0 := sum_centeringMatrix_row hf.sum_eq_one
  have hHK : ∀ u b, ∑ a, centeringMatrix f u a * (K a b / Real.sqrt (f a)) =
      K u b / Real.sqrt (f u) := fun u b ↦ by
    have h1 : ∀ a, centeringMatrix f u a * (K a b / Real.sqrt (f a)) =
        (if u = a then 1 else 0) * (K a b / Real.sqrt (f a)) -
          Real.sqrt (f a) * K a b := fun a ↦ by
      rw [centeringMatrix_apply, sub_mul]
      congr 1
      have hs : Real.sqrt (f a) ≠ 0 := (Real.sqrt_pos.mpr (hf.pos a)).ne'
      have hsq : Real.sqrt (f a) * Real.sqrt (f a) = f a := Real.mul_self_sqrt (hf.nonneg a)
      calc f a * (K a b / Real.sqrt (f a))
        _ = (Real.sqrt (f a) * Real.sqrt (f a)) * (K a b / Real.sqrt (f a)) := by rw [hsq]
        _ = Real.sqrt (f a) * K a b := by field_simp
    have h2 : ∑ a, Real.sqrt (f a) * K a b = 0 := by
      have hvec : (sqrtWeightVec f ᵥ* K) b = 0 := by
        rw [hK.vecMul_sqrtWeightVec, Pi.zero_apply]
      simpa [Matrix.vecMul, dotProduct] using hvec
    simp_rw [h1, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, h2, sub_zero]
  ext i j
  rw [configKernel_apply f _ (hf.nonneg i), doubleCenteredMatrix_apply]
  have hHDH : (centeringMatrix f * dissimFromKernel f K * (centeringMatrix f)ᵀ) i j =
      -2 * K i j / Real.sqrt (f i * f j) := by
    rw [Matrix.mul_apply]
    have hstep1 : (∑ b, (centeringMatrix f * dissimFromKernel f K) i b *
          (centeringMatrix f)ᵀ b j) =
        ∑ a, ∑ b, centeringMatrix f i a * dissimFromKernel f K a b *
          centeringMatrix f j b := by
      simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      exact Finset.sum_comm
    rw [hstep1]
    have hexp : ∀ a b,
        centeringMatrix f i a * dissimFromKernel f K a b * centeringMatrix f j b =
        (centeringMatrix f i a * (K a a / f a)) * centeringMatrix f j b +
        centeringMatrix f i a * (centeringMatrix f j b * (K b b / f b)) -
        2 * ((centeringMatrix f i a * (K a b / Real.sqrt (f a))) *
          (centeringMatrix f j b / Real.sqrt (f b))) := fun a b ↦ by
      rw [dissimFromKernel_apply, Real.sqrt_mul (hf.nonneg a)]
      ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hT1 : (∑ a, ∑ b, (centeringMatrix f i a * (K a a / f a)) * centeringMatrix f j b) = 0 :=
      Finset.sum_eq_zero fun a _ ↦ by rw [← Finset.mul_sum, hHrow j, mul_zero]
    have hT2 : (∑ a, ∑ b, centeringMatrix f i a * (centeringMatrix f j b * (K b b / f b))) = 0 := by
      have hi2 : ∀ a, (∑ b, centeringMatrix f i a * (centeringMatrix f j b * (K b b / f b))) =
          centeringMatrix f i a * ∑ b, centeringMatrix f j b * (K b b / f b) :=
        fun a ↦ (Finset.mul_sum _ _ _).symm
      simp_rw [hi2]
      rw [← Finset.sum_mul, hHrow i, zero_mul]
    have hcross : (∑ a, ∑ b,
          (centeringMatrix f i a * (K a b / Real.sqrt (f a))) *
            (centeringMatrix f j b / Real.sqrt (f b))) =
        K i j / Real.sqrt (f i * f j) := by
      rw [Finset.sum_comm]
      have hinner : ∀ b,
          (∑ a, (centeringMatrix f i a * (K a b / Real.sqrt (f a))) *
            (centeringMatrix f j b / Real.sqrt (f b))) =
          (1 / Real.sqrt (f i)) * (centeringMatrix f j b * (K b i / Real.sqrt (f b))) := fun b ↦ by
        rw [← Finset.sum_mul, hHK i b, hKsymm i b]
        ring
      simp_rw [hinner, ← Finset.mul_sum, hHK j i, hKsymm j i, Real.sqrt_mul (hf.nonneg i)]
      ring
    have hcross2 : (∑ a, ∑ b,
          2 * ((centeringMatrix f i a * (K a b / Real.sqrt (f a))) *
            (centeringMatrix f j b / Real.sqrt (f b)))) =
        2 * (K i j / Real.sqrt (f i * f j)) := by
      simp_rw [← Finset.mul_sum]
      rw [hcross]
    rw [hT1, hT2, hcross2]
    ring
  rw [hHDH]
  have hsij : Real.sqrt (f i * f j) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos (hf.pos i) (hf.pos j))).ne'
  field_simp

/-! ### 4. Neutral kernel and weighted discrete distances -/

/-- The neutral standard kernel `K₀ = I - √f √fᵀ`. -/
noncomputable def neutralKernel {n : ℕ} (f : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - Matrix.vecMulVec (sqrtWeightVec f) (sqrtWeightVec f)

/-- Definitional unfolding for `neutralKernel`. -/
theorem neutralKernel_def {n : ℕ} (f : Fin n → ℝ) :
    neutralKernel f = 1 - Matrix.vecMulVec (sqrtWeightVec f) (sqrtWeightVec f) :=
  rfl

/-- Entrywise formula for `neutralKernel`. -/
@[simp, grind =]
theorem neutralKernel_apply {n : ℕ} (f : Fin n → ℝ) (i j : Fin n) :
    neutralKernel f i j = (if i = j then 1 else 0) - Real.sqrt (f i) * Real.sqrt (f j) := by
  simp [neutralKernel, Matrix.one_apply, Matrix.vecMulVec_apply]

/-- The neutral kernel `neutralKernel f` is a standard kernel for any weight vector `f`. -/
theorem isStandardKernel_neutralKernel {n : ℕ} {f : Fin n → ℝ} (hf : IsWeightVector f) :
    IsStandardKernel f (neutralKernel f) := by
  have hsymm : (neutralKernel f)ᵀ = neutralKernel f := by
    ext i j
    simp [eq_comm, mul_comm]
  have hsq : neutralKernel f * neutralKernel f = neutralKernel f := by
    ext i j
    rw [Matrix.mul_apply]
    have hexp : ∀ k, neutralKernel f i k * neutralKernel f k j =
        (if i = k then 1 else 0) * neutralKernel f k j -
        (if k = j then Real.sqrt (f i) * Real.sqrt (f k) else 0) +
        Real.sqrt (f i) * (Real.sqrt (f k) * Real.sqrt (f k)) * Real.sqrt (f j) := fun k ↦ by
      rw [neutralKernel_apply, neutralKernel_apply]
      split_ifs <;> ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Real.mul_self_sqrt (hf.nonneg _), ← Finset.sum_mul, ← Finset.mul_sum, hf.sum_eq_one]
    ring
  refine ⟨?_, ?_⟩
  · have hprod : neutralKernel f = neutralKernel f * (neutralKernel f)ᴴ := by
      conv_lhs => rw [← hsq]
      simp [hsymm]
    rw [hprod]
    exact Matrix.posSemidef_self_mul_conjTranspose (neutralKernel f)
  · ext i
    simp only [Matrix.mulVec, dotProduct, neutralKernel_apply, sub_mul, ite_mul, one_mul,
      zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      sqrtWeightVec_apply, Pi.zero_apply]
    have hmul : (∑ x, Real.sqrt (f i) * Real.sqrt (f x) * Real.sqrt (f x)) =
        Real.sqrt (f i) * ∑ x, Real.sqrt (f x) * Real.sqrt (f x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hmul]
    simp_rw [Real.mul_self_sqrt (hf.nonneg _)]
    rw [hf.sum_eq_one, mul_one, sub_self]

/-- Left multiplication by the neutral kernel leaves any standard kernel unchanged: `K₀ * K = K`. -/
theorem neutralKernel_mul_eq {n : ℕ} {f : Fin n → ℝ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : IsStandardKernel f K) :
    neutralKernel f * K = K := by
  ext i j
  rw [Matrix.mul_apply]
  have h1 : ∀ k, neutralKernel f i k * K k j =
      (if i = k then 1 else 0) * K k j - Real.sqrt (f i) * (Real.sqrt (f k) * K k j) := fun k ↦ by
    rw [neutralKernel_apply]
    ring
  have h2 : ∑ k, Real.sqrt (f k) * K k j = 0 := by
    have hvec : (sqrtWeightVec f ᵥ* K) j = 0 := by
      rw [hK.vecMul_sqrtWeightVec, Pi.zero_apply]
    simpa [Matrix.vecMul, dotProduct] using hvec
  simp_rw [h1, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, ← Finset.mul_sum, h2, mul_zero, sub_zero]

/-- Right multiplication by the neutral kernel leaves any standard kernel unchanged:
`K * K₀ = K`. -/
theorem mul_neutralKernel_eq {n : ℕ} {f : Fin n → ℝ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : IsStandardKernel f K) :
    K * neutralKernel f = K := by
  ext i j
  rw [Matrix.mul_apply]
  have h1 : ∀ k, K i k * neutralKernel f k j =
      K i k * (if k = j then 1 else 0) - (K i k * Real.sqrt (f k)) * Real.sqrt (f j) := fun k ↦ by
    rw [neutralKernel_apply]
    ring
  have h2 : ∑ k, K i k * Real.sqrt (f k) = 0 := by
    have hvec : (K *ᵥ sqrtWeightVec f) i = 0 := by
      rw [hK.mulVec_sqrtWeightVec, Pi.zero_apply]
    simpa [Matrix.mulVec, dotProduct] using hvec
  simp_rw [h1, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, ← Finset.sum_mul, h2, zero_mul, sub_zero]

/-- Weighted discrete dissimilarity matrix `D⁰_{ij} = (f_i)⁻¹ + (f_j)⁻¹` for `i ≠ j` and `0` on
the diagonal. -/
noncomputable def discreteDissim {n : ℕ} (f : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else (f i)⁻¹ + (f j)⁻¹

/-- Definitional unfolding for `discreteDissim`. -/
theorem discreteDissim_def {n : ℕ} (f : Fin n → ℝ) :
    discreteDissim f = Matrix.of fun i j ↦ if i = j then 0 else (f i)⁻¹ + (f j)⁻¹ :=
  rfl

/-- Diagonal entry of `discreteDissim`. -/
@[simp, grind =]
theorem discreteDissim_apply_same {n : ℕ} (f : Fin n → ℝ) (i : Fin n) :
    discreteDissim f i i = 0 := by
  simp [discreteDissim]

/-- Off-diagonal entry of `discreteDissim`. -/
@[simp, grind =]
theorem discreteDissim_apply_of_ne {n : ℕ} (f : Fin n → ℝ) {i j : Fin n} (h : i ≠ j) :
    discreteDissim f i j = (f i)⁻¹ + (f j)⁻¹ := by
  simp [discreteDissim, h]

private theorem dissimFromKernel_neutralKernel {n : ℕ} {f : Fin n → ℝ}
    (hf : IsWeightVector f) :
    dissimFromKernel f (neutralKernel f) = discreteDissim f := by
  ext i j
  rw [dissimFromKernel_apply]
  by_cases hij : i = j
  · subst hij
    rw [discreteDissim_apply_same, neutralKernel_apply]
    simp only [ite_true, Real.sqrt_mul_self (hf.nonneg i)]
    ring
  · have hsi : Real.sqrt (f i) ≠ 0 := (Real.sqrt_pos.mpr (hf.pos i)).ne'
    have hsj : Real.sqrt (f j) ≠ 0 := (Real.sqrt_pos.mpr (hf.pos j)).ne'
    have hfi : f i ≠ 0 := hf.ne_zero i
    have hfj : f j ≠ 0 := hf.ne_zero j
    have h1 : (1 - Real.sqrt (f i) * Real.sqrt (f i)) / f i = (f i)⁻¹ - 1 := by
      rw [Real.mul_self_sqrt (hf.nonneg i)]
      field_simp
    have h2 : (1 - Real.sqrt (f j) * Real.sqrt (f j)) / f j = (f j)⁻¹ - 1 := by
      rw [Real.mul_self_sqrt (hf.nonneg j)]
      field_simp
    have h3 : 2 * (0 - Real.sqrt (f i) * Real.sqrt (f j)) / Real.sqrt (f i * f j) = -2 := by
      rw [Real.sqrt_mul (hf.nonneg i)]
      field_simp
      ring
    rw [discreteDissim_apply_of_ne f hij, neutralKernel_apply, neutralKernel_apply,
      neutralKernel_apply]
    simp only [ite_true, hij, ite_false, h1, h2, h3]
    ring

/-- The weighted discrete dissimilarity matrix `discreteDissim f` is squared Euclidean. -/
theorem isSquaredEuclidean_discreteDissim {n : ℕ} {f : Fin n → ℝ} (hf : IsWeightVector f) :
    IsSquaredEuclidean (r := n - 1) (discreteDissim f) := by
  rw [← dissimFromKernel_neutralKernel hf]
  exact isSquaredEuclidean_dissimFromKernel hf (isStandardKernel_neutralKernel hf)

/-- The configuration kernel of the weighted discrete dissimilarity matrix is `neutralKernel f`. -/
theorem configKernel_discreteDissim {n : ℕ} {f : Fin n → ℝ} (hf : IsWeightVector f) :
    configKernel f (discreteDissim f) = neutralKernel f := by
  rw [← dissimFromKernel_neutralKernel hf]
  exact configKernel_dissimFromKernel hf (isStandardKernel_neutralKernel hf)

/-! ### 5. Weighted RV coefficient and cross-covariance equivalence -/

/-- Weighted RV coefficient `RV(K_X, K_Y) = Tr(K_X K_Y) / √(Tr(K_X²) Tr(K_Y²))`. -/
noncomputable def rvCoeff {n : ℕ} (KX KY : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Matrix.trace (KX * KY) / Real.sqrt (Matrix.trace (KX ^ 2) * Matrix.trace (KY ^ 2))

/-- Definitional unfolding for `rvCoeff`. -/
theorem rvCoeff_def {n : ℕ} (KX KY : Matrix (Fin n) (Fin n) ℝ) :
    rvCoeff KX KY =
      Matrix.trace (KX * KY) / Real.sqrt (Matrix.trace (KX ^ 2) * Matrix.trace (KY ^ 2)) :=
  rfl

private theorem trace_mul_nonneg_of_posSemidef {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ Matrix.trace (A * B) := by
  let U : Matrix (Fin n) (Fin n) ℝ :=
    (hA.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hUstar : star U = Uᵀ := by
    ext i j
    rfl
  have hspec : A = U * Matrix.diagonal hA.isHermitian.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, hUstar] using hA.isHermitian.spectral_theorem
  have htr : Matrix.trace (A * B) =
      Matrix.trace (Matrix.diagonal hA.isHermitian.eigenvalues * (Uᵀ * B * U)) := by
    conv_lhs => rw [hspec]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm U]
    simp only [Matrix.mul_assoc]
  rw [htr]
  have hdiag : Matrix.trace (Matrix.diagonal hA.isHermitian.eigenvalues * (Uᵀ * B * U)) =
      ∑ k, hA.isHermitian.eigenvalues k * (Uᵀ * B * U) k k := by
    simp [Matrix.trace, Matrix.diagonal_mul]
  rw [hdiag]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  have hUct : Uᴴ = Uᵀ := by
    ext a b
    rfl
  have hUtBU : (Uᵀ * B * U).PosSemidef := by
    rw [← hUct]
    exact hB.conjTranspose_mul_mul_same U
  exact mul_nonneg (hA.eigenvalues_nonneg k) hUtBU.diag_nonneg

/-- The weighted RV coefficient of two positive-semidefinite kernels is nonnegative. -/
theorem rvCoeff_nonneg {n : ℕ} {KX KY : Matrix (Fin n) (Fin n) ℝ}
    (hKX : KX.PosSemidef) (hKY : KY.PosSemidef) :
    0 ≤ rvCoeff KX KY :=
  div_nonneg (trace_mul_nonneg_of_posSemidef hKX hKY) (Real.sqrt_nonneg _)

/-- The weighted RV coefficient of two positive-semidefinite kernels is at most `1`. -/
theorem rvCoeff_le_one {n : ℕ} {KX KY : Matrix (Fin n) (Fin n) ℝ}
    (hKX : KX.PosSemidef) (hKY : KY.PosSemidef) :
    rvCoeff KX KY ≤ 1 := by
  rw [rvCoeff_def]
  have htrace_eq : ∀ A B : Matrix (Fin n) (Fin n) ℝ, B.IsHermitian →
      Matrix.trace (A * B) = ∑ p : Fin n × Fin n, A p.1 p.2 * B p.1 p.2 := fun A B hB ↦ by
    rw [Matrix.trace, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hBij : B j i = B i j := by
      have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M j i) hB.eq
      simpa using h1.symm
    rw [hBij]
  have htrXY : Matrix.trace (KX * KY) = ∑ p : Fin n × Fin n, KX p.1 p.2 * KY p.1 p.2 :=
    htrace_eq KX KY hKY.isHermitian
  have htrXX : Matrix.trace (KX ^ 2) = ∑ p : Fin n × Fin n, KX p.1 p.2 ^ 2 := by
    rw [sq, htrace_eq KX KX hKX.isHermitian]
    refine Finset.sum_congr rfl fun p _ ↦ (sq (KX p.1 p.2)).symm
  have htrYY : Matrix.trace (KY ^ 2) = ∑ p : Fin n × Fin n, KY p.1 p.2 ^ 2 := by
    rw [sq, htrace_eq KY KY hKY.isHermitian]
    refine Finset.sum_congr rfl fun p _ ↦ (sq (KY p.1 p.2)).symm
  have hcs : Matrix.trace (KX * KY) ^ 2 ≤ Matrix.trace (KX ^ 2) * Matrix.trace (KY ^ 2) := by
    rw [htrXY, htrXX, htrYY]
    exact Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin n))
      (fun p : Fin n × Fin n ↦ KX p.1 p.2) (fun p : Fin n × Fin n ↦ KY p.1 p.2)
  have hden_nonneg : 0 ≤ Real.sqrt (Matrix.trace (KX ^ 2) * Matrix.trace (KY ^ 2)) :=
    Real.sqrt_nonneg _
  rcases eq_or_lt_of_le hden_nonneg with hden0 | hden_pos
  · rw [← hden0, div_zero]
    exact zero_le_one
  · rw [div_le_one hden_pos]
    calc Matrix.trace (KX * KY)
      _ ≤ Real.sqrt (Matrix.trace (KX * KY) ^ 2) := Real.le_sqrt_of_sq_le le_rfl
      _ ≤ Real.sqrt (Matrix.trace (KX ^ 2) * Matrix.trace (KY ^ 2)) := Real.sqrt_le_sqrt hcs

/-- The weighted RV coefficient of a kernel with `0 < trace (KX ^ 2)` with itself equals `1`. -/
theorem rvCoeff_self {n : ℕ} {KX : Matrix (Fin n) (Fin n) ℝ}
    (hpos : 0 < Matrix.trace (KX ^ 2)) :
    rvCoeff KX KX = 1 := by
  rw [rvCoeff_def, ← sq, Real.sqrt_mul_self hpos.le, div_self hpos.ne']

/-- Weighted cross-covariance matrix `Σ_{XY} = (H X)ᵀ Π (H Y)`. -/
def weightedCov {n p q : ℕ} (f : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (Y : Matrix (Fin n) (Fin q) ℝ) :
    Matrix (Fin p) (Fin q) ℝ :=
  (centeringMatrix f * X)ᵀ * weightDiag f * (centeringMatrix f * Y)

/-- Definitional unfolding for `weightedCov`. -/
theorem weightedCov_def {n p q : ℕ} (f : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (Y : Matrix (Fin n) (Fin q) ℝ) :
    weightedCov f X Y = (centeringMatrix f * X)ᵀ * weightDiag f * (centeringMatrix f * Y) :=
  rfl

/-- Entrywise evaluation for `weightedCov`. -/
@[simp, grind =]
theorem weightedCov_apply {n p q : ℕ} (f : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (Y : Matrix (Fin n) (Fin q) ℝ)
    (a : Fin p) (b : Fin q) :
    weightedCov f X Y a b =
      ((centeringMatrix f * X)ᵀ * weightDiag f * (centeringMatrix f * Y)) a b :=
  rfl

private theorem trace_kernel_mul_eq_trace_weightedCov_mul {n p q : ℕ} {f : Fin n → ℝ}
    (hf : ∀ i, 0 ≤ f i) (A : Matrix (Fin n) (Fin p) ℝ) (B : Matrix (Fin n) (Fin q) ℝ) :
    Matrix.trace ((sqrtWeightDiag f * A * Aᵀ * sqrtWeightDiag f) *
        (sqrtWeightDiag f * B * Bᵀ * sqrtWeightDiag f)) =
      Matrix.trace ((Aᵀ * weightDiag f * B) * (Bᵀ * weightDiag f * A)) := by
  set W := sqrtWeightDiag f
  set Wsq := weightDiag f
  have hWW : W * W = Wsq := sqrtWeightDiag_mul_sqrtWeightDiag hf
  calc Matrix.trace ((W * A * Aᵀ * W) * (W * B * Bᵀ * W))
    _ = Matrix.trace (W * (A * Aᵀ * (W * W) * B * Bᵀ * W)) := by
      simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((A * Aᵀ * Wsq * B * Bᵀ * W) * W) := by
      rw [hWW, Matrix.trace_mul_comm W]
    _ = Matrix.trace (A * (Aᵀ * Wsq * B * Bᵀ * Wsq)) := by
      simp only [Matrix.mul_assoc, hWW]
    _ = Matrix.trace ((Aᵀ * Wsq * B) * (Bᵀ * Wsq * A)) := by
      rw [Matrix.trace_mul_comm A]
      simp only [Matrix.mul_assoc]

/-- Equivalence between the kernel formulation `rvCoeff KX KY` and the feature-space
cross-covariance formulation `Tr(Σ_{XY} Σ_{YX}) / √(Tr(Σ_{XX}²) Tr(Σ_{YY}²))`. -/
theorem rvCoeff_eq_crossCov {n p q : ℕ} {f : Fin n → ℝ}
    {X : Matrix (Fin n) (Fin p) ℝ} {Y : Matrix (Fin n) (Fin q) ℝ}
    {KX KY : Matrix (Fin n) (Fin n) ℝ}
    (hf : ∀ i, 0 ≤ f i)
    (hKX : KX = sqrtWeightDiag f * (centeringMatrix f * X) *
      (centeringMatrix f * X)ᵀ * sqrtWeightDiag f)
    (hKY : KY = sqrtWeightDiag f * (centeringMatrix f * Y) *
      (centeringMatrix f * Y)ᵀ * sqrtWeightDiag f) :
    rvCoeff KX KY =
      Matrix.trace (weightedCov f X Y * weightedCov f Y X) /
        Real.sqrt
          (Matrix.trace (weightedCov f X X ^ 2) * Matrix.trace (weightedCov f Y Y ^ 2)) := by
  rw [rvCoeff_def, hKX, hKY, sq, sq, sq, sq]
  rw [trace_kernel_mul_eq_trace_weightedCov_mul hf (centeringMatrix f * X) (centeringMatrix f * Y),
    trace_kernel_mul_eq_trace_weightedCov_mul hf (centeringMatrix f * X) (centeringMatrix f * X),
    trace_kernel_mul_eq_trace_weightedCov_mul hf (centeringMatrix f * Y) (centeringMatrix f * Y)]
  rfl

/-- Convenience version of `rvCoeff_eq_crossCov` taking `IsWeightVector f`. -/
theorem IsWeightVector.rvCoeff_eq_crossCov {n p q : ℕ} {f : Fin n → ℝ}
    {X : Matrix (Fin n) (Fin p) ℝ} {Y : Matrix (Fin n) (Fin q) ℝ}
    {KX KY : Matrix (Fin n) (Fin n) ℝ}
    (hf : IsWeightVector f)
    (hKX : KX = sqrtWeightDiag f * (centeringMatrix f * X) *
      (centeringMatrix f * X)ᵀ * sqrtWeightDiag f)
    (hKY : KY = sqrtWeightDiag f * (centeringMatrix f * Y) *
      (centeringMatrix f * Y)ᵀ * sqrtWeightDiag f) :
    rvCoeff KX KY =
      Matrix.trace (weightedCov f X Y * weightedCov f Y X) /
        Real.sqrt
          (Matrix.trace (weightedCov f X X ^ 2) * Matrix.trace (weightedCov f Y Y ^ 2)) :=
  Papers.arxiv_2210_00639.rvCoeff_eq_crossCov hf.nonneg hKX hKY

end arxiv_2210_00639

end Papers

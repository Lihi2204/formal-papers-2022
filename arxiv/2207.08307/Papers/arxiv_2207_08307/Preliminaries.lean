module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salman Ahmadi-Asl, "An Efficient Randomized
   Fixed-Precision Algorithm for Tensor Singular Value Decomposition", arXiv:2207.08307 (v11),
   https://arxiv.org/abs/2207.08307. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.BlockToeplitzDFT
public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Preliminaries for Tubal Tensor Algebra and Adjoint Operators

Third-order tubal tensor carriers, slices, tubes, mode-1 and mode-2 block concatenations, inner
products and Frobenius norms, block-circulant unfoldings and the t-product, discrete Fourier
transforms along the third mode with half-spectrum conjugate symmetry, tensor transpose, identity,
orthogonal, partially orthogonal, f-diagonal, and first-slice i.i.d. random tensors, operator
adjoints, and the left-t-product adjoint and Frobenius isometry identities, formalized in Lean with
standard axioms.

## Main declarations

* **Carriers, slices, tubes, and mode concatenations**: `TubalTensor`, `ComplexTubalTensor`,
  `toComplexTensor`, `reTensor`, `frontalSlice`, `lateralSlice`, `horizontalSlice`, `rowSlice`,
  `tube`, `castMode1`, `castMode2`, `concatMode1`, `concatMode2`, `concatBlocksMode1`,
  `concatBlocksMode2`.
* **Inner product and Frobenius norm**: `tubalInner`, `tubalFrobNorm`, `tubalEuclideanEquiv`,
  `inner_tubalEuclideanEquiv`, `norm_tubalEuclideanEquiv`, `tubalFrobNorm_sq`,
  `tubalFrobNorm_concatMode1_sq`, `tubalFrobNorm_concatMode2_sq`,
  `tubalFrobNorm_concatBlocksMode1_sq`, `tubalFrobNorm_concatBlocksMode2_sq`,
  `sum_tubalFrobNorm_rowSlice_sq`.
* **Block-circulant unfolding and t-product**: `unfoldTensor`, `foldTensor`, `circTensor`, `tProd`,
  `unfoldTensor_tProd`, `circTensor_tProd`, `tProd_assoc`, `tProd_concatMode1_left`,
  `tProd_concatMode2_right`, `tProd_concatMode2_concatMode1`,
  `tProd_concatBlocksMode2_concatBlocksMode1`.
* **Discrete Fourier transform and half-spectrum reduction**: `fftComplexTensor`, `fftTensor`,
  `ifftComplexTensor`, `ifftComplexTensor_fftComplexTensor`, `fftComplexTensor_ifftComplexTensor`,
  `dftMatrix_kronecker_one_mul_blockCirculant_mul_conjTranspose`, `fftTensor_tProd`, `tProdFFT`,
  `tProdFFT_eq_tProd`, `sum_frobenius_norm_sq_fftTensor`, `IsConjSymmetric`,
  `isConjSymmetric_fftTensor`, `halfSpectrumCount`, `halfSpectrumExtend`, `tProdHalfSpectrum`,
  `tProdHalfSpectrum_eq_tProd`.
* **Transpose, identity, orthogonal, f-diagonal, and random tensors**: `transposeTensor`,
  `idTensor`, `tProdPow`, `IsOrthogonalTensor`, `IsPartiallyOrthogonalTensor`,
  `isOrthogonalTensor_iff_isPartiallyOrthogonalTensor`,
  `isPartiallyOrthogonalTensor_iff_fftTensor`,
  `isOrthogonalTensor_iff_fftTensor_mem_unitaryGroup`, `IsFDiagonalTensor`,
  `IsRandomTubalTensor`, `firstSliceRandomTensor`, `isRandomTubalTensor_firstSliceRandomTensor`.
* **Linear operator adjoint, left t-product adjoint, and Frobenius preservation**:
  `IsLinearAdjoint`, `isLinearAdjoint_iff_eq_adjoint`, `tProdLeftMap`, `tProdLeftEuclideanMap`,
  `tubalInner_tProd_left`, `tubalInner_tProd_left_end`, `isLinearAdjoint_tProdLeftEuclideanMap`,
  `adjoint_tProdLeftEuclideanMap`, `tubalFrobNorm_tProd_of_isPartiallyOrthogonalTensor`,
  `tubalFrobNorm_tProd_of_isOrthogonalTensor`, `preliminaries_witness_2x2x3`.

## Source correspondence

* `main.tex` (`arXiv:2207.08307v11`):
  * Section I (`\label{Pre}`, lines 131–167, Table `\label{Tab_no}`, Figure `\label{fig1}`):
    third-order tensor carriers, frontal/lateral/horizontal slices, tubes, and mode-1/mode-2
    concatenations `\boxplus_1`, `\boxplus_2` (`concatMode1`, `concatMode2`, `concatBlocksMode1`,
    `concatBlocksMode2`).
  * Section I, Definition 1 (lines 170–181): `tubalInner`, `tubalFrobNorm`, `tubalFrobNorm_sq`.
  * Section I, Definition 2 (`\label{TPROD}`, lines 195–222): `unfoldTensor`, `foldTensor`,
    `circTensor`, `tProd`, `foldTensor_unfoldTensor`.
  * Section I, Algorithm 1 and Eqs.–
    (lines 225–255): `fftTensor`, `ifftComplexTensor`, `tProdFFT`, `tProdFFT_eq_tProd`,
    `halfSpectrumCount`, `tProdHalfSpectrum`, `tProdHalfSpectrum_eq_tProd`.
  * Section I, Definitions 3–7 (lines 257–275): `transposeTensor`, `idTensor`,
    `IsOrthogonalTensor`, `IsPartiallyOrthogonalTensor`, `IsFDiagonalTensor`,
    `IsRandomTubalTensor`, `firstSliceRandomTensor`.
  * Section I, Definition 8 (`\label{Def1}`, lines 276–281) and Section II, Lemma 1
    (`\label{Lem1}`, lines 373–402): `IsLinearAdjoint`, `tubalInner_tProd_left`,
    `tubalInner_tProd_left_end`, `isLinearAdjoint_tProdLeftEuclideanMap`,
    `tubalFrobNorm_tProd_of_isPartiallyOrthogonalTensor`,
    `tubalFrobNorm_tProd_of_isOrthogonalTensor`.

## Formalization Notes

* In Section I, Definition 8 (`\label{Def1}`, line 279), the inner-product space subscripts in
  `\langle \mathcal{L}(X), Y \rangle_{\mathcal{V}_1} =
  \langle X, \mathcal{L}^{adj}(Y) \rangle_{\mathcal{V}_2}` are transposed when
  `\mathcal{V}_1 \neq \mathcal{V}_2`: since `\mathcal{L} : \mathcal{V}_1 \to \mathcal{V}_2`,
  `\mathcal{L}(X)` lies in `\mathcal{V}_2` and `X` lies in `\mathcal{V}_1`, so the inner products
  are taken in `\mathcal{V}_2` on the left and `\mathcal{V}_1` on the right (coinciding when
  `\mathcal{V}_1 = \mathcal{V}_2`, as in Lemma 1). `IsLinearAdjoint` uses the well-typed inner
  products on `\mathcal{V}_2` and `\mathcal{V}_1`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Kronecker Matrix InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2207_08307

/-! ### 1. Carriers, slices, tubes, and mode concatenations -/

/-- A real third-order tensor in `\mathbb{R}^{I_1 \times I_2 \times I_3}`, represented by its
`I_3` frontal slices of size `I_1 \times I_2`. -/
abbrev TubalTensor (I₁ I₂ I₃ : ℕ) := Fin I₃ → Matrix (Fin I₁) (Fin I₂) ℝ

/-- A complex third-order tensor in `\mathbb{C}^{I_1 \times I_2 \times I_3}`, represented by its
`I_3` frontal slices of size `I_1 \times I_2`. -/
abbrev ComplexTubalTensor (I₁ I₂ I₃ : ℕ) := Fin I₃ → Matrix (Fin I₁) (Fin I₂) ℂ

/-- Embed a real third-order tensor entrywise into `\mathbb{C}^{I_1 \times I_2 \times I_3}`. -/
def toComplexTensor {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃) : ComplexTubalTensor I₁ I₂ I₃ :=
  fun k ↦ (X k).map Complex.ofReal
theorem toComplexTensor_def {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃) :
    toComplexTensor X = fun k ↦ (X k).map Complex.ofReal := rfl
@[simp, grind =] theorem toComplexTensor_apply {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃)
    (k : Fin I₃) (i : Fin I₁) (j : Fin I₂) : toComplexTensor X k i j = (X k i j : ℂ) := rfl

/-- Extract the entrywise real part of a complex third-order tensor. -/
def reTensor {I₁ I₂ I₃ : ℕ} (Z : ComplexTubalTensor I₁ I₂ I₃) : TubalTensor I₁ I₂ I₃ :=
  fun k ↦ (Z k).map Complex.re
theorem reTensor_def {I₁ I₂ I₃ : ℕ} (Z : ComplexTubalTensor I₁ I₂ I₃) :
    reTensor Z = fun k ↦ (Z k).map Complex.re := rfl
@[simp, grind =] theorem reTensor_apply {I₁ I₂ I₃ : ℕ} (Z : ComplexTubalTensor I₁ I₂ I₃)
    (k : Fin I₃) (i : Fin I₁) (j : Fin I₂) : reTensor Z k i j = (Z k i j).re := rfl
@[simp, grind =] theorem reTensor_toComplexTensor {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃) :
    reTensor (toComplexTensor X) = X := by ext k i j; simp

theorem toComplexTensor_injective {I₁ I₂ I₃ : ℕ} :
    Function.Injective (toComplexTensor (I₁ := I₁) (I₂ := I₂) (I₃ := I₃)) :=
  Function.LeftInverse.injective (g := reTensor) reTensor_toComplexTensor
@[simp] theorem toComplexTensor_zero {I₁ I₂ I₃ : ℕ} :
    toComplexTensor (0 : TubalTensor I₁ I₂ I₃) = 0 := by ext k i j; simp
theorem toComplexTensor_add {I₁ I₂ I₃ : ℕ} (X Y : TubalTensor I₁ I₂ I₃) :
    toComplexTensor (X + Y) = toComplexTensor X + toComplexTensor Y := by ext k i j; simp
theorem toComplexTensor_sub {I₁ I₂ I₃ : ℕ} (X Y : TubalTensor I₁ I₂ I₃) :
    toComplexTensor (X - Y) = toComplexTensor X - toComplexTensor Y := by ext k i j; simp
theorem toComplexTensor_smul {I₁ I₂ I₃ : ℕ} (c : ℝ) (X : TubalTensor I₁ I₂ I₃) :
    toComplexTensor (c • X) = (c : ℂ) • toComplexTensor X := by ext k i j; simp
@[simp] theorem reTensor_zero {I₁ I₂ I₃ : ℕ} :
    reTensor (0 : ComplexTubalTensor I₁ I₂ I₃) = 0 := by ext k i j; simp
theorem reTensor_add {I₁ I₂ I₃ : ℕ} (Z W : ComplexTubalTensor I₁ I₂ I₃) :
    reTensor (Z + W) = reTensor Z + reTensor W := by ext k i j; simp
theorem reTensor_sub {I₁ I₂ I₃ : ℕ} (Z W : ComplexTubalTensor I₁ I₂ I₃) :
    reTensor (Z - W) = reTensor Z - reTensor W := by ext k i j; simp
theorem reTensor_smul {I₁ I₂ I₃ : ℕ} (c : ℝ) (Z : ComplexTubalTensor I₁ I₂ I₃) :
    reTensor (c • Z) = c • reTensor Z := by ext k i j; simp

/-- The `k`-th frontal slice `X(:, :, k) \in \mathbb{R}^{I_1 \times I_2}`. -/
def frontalSlice {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃) (k : Fin I₃) :
    Matrix (Fin I₁) (Fin I₂) ℝ := X k
theorem frontalSlice_def {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃) (k : Fin I₃) :
    frontalSlice X k = X k := rfl
@[simp, grind =] theorem frontalSlice_apply {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃)
    (k : Fin I₃) (i : Fin I₁) (j : Fin I₂) : frontalSlice X k i j = X k i j := rfl

/-- The `j`-th lateral slice `X(:, j, :) \in \mathbb{R}^{I_1 \times I_3}`. -/
def lateralSlice {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃) (j : Fin I₂) :
    Matrix (Fin I₁) (Fin I₃) ℝ := Matrix.of fun i k ↦ X k i j
theorem lateralSlice_def {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃) (j : Fin I₂) :
    lateralSlice X j = Matrix.of fun i k ↦ X k i j := rfl
@[simp, grind =] theorem lateralSlice_apply {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃)
    (j : Fin I₂) (i : Fin I₁) (k : Fin I₃) : lateralSlice X j i k = X k i j := rfl

/-- The `i`-th horizontal slice `X(i, :, :) \in \mathbb{R}^{I_2 \times I_3}`. -/
def horizontalSlice {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃) (i : Fin I₁) :
    Matrix (Fin I₂) (Fin I₃) ℝ := Matrix.of fun j k ↦ X k i j
theorem horizontalSlice_def {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃) (i : Fin I₁) :
    horizontalSlice X i = Matrix.of fun j k ↦ X k i j := rfl
@[simp, grind =] theorem horizontalSlice_apply {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃)
    (i : Fin I₁) (j : Fin I₂) (k : Fin I₃) : horizontalSlice X i j k = X k i j := rfl

/-- The `i`-th horizontal slice viewed as a `1 \times I_2 \times I_3` sub-tensor. -/
def rowSlice {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃) (i : Fin I₁) : TubalTensor 1 I₂ I₃ :=
  fun k ↦ Matrix.of fun _ j ↦ X k i j
theorem rowSlice_def {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃) (i : Fin I₁) :
    rowSlice X i = fun k ↦ Matrix.of fun _ j ↦ X k i j := rfl
@[simp, grind =] theorem rowSlice_apply {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃)
    (i : Fin I₁) (k : Fin I₃) (u : Fin 1) (j : Fin I₂) : rowSlice X i k u j = X k i j := rfl

/-- The `(i, j)`-th mode-3 fiber (tube) `X(i, j, :) \in \mathbb{R}^{I_3}`. -/
def tube {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃) (i : Fin I₁) (j : Fin I₂) : Fin I₃ → ℝ :=
  fun k ↦ X k i j
theorem tube_def {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃) (i : Fin I₁) (j : Fin I₂) :
    tube X i j = fun k ↦ X k i j := rfl
@[simp, grind =] theorem tube_apply {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃)
    (i : Fin I₁) (j : Fin I₂) (k : Fin I₃) : tube X i j k = X k i j := rfl

/-- Reindex mode 1 and mode 2 of a tubal tensor along dimension equalities. -/
def castMode1 {M N I₂ I₃ : ℕ} (h : M = N) (X : TubalTensor M I₂ I₃) : TubalTensor N I₂ I₃ :=
  fun k ↦ (X k).submatrix (Fin.cast h.symm) id
@[simp, grind =] theorem castMode1_apply {M N I₂ I₃ : ℕ} (h : M = N) (X : TubalTensor M I₂ I₃)
    (k : Fin I₃) (i : Fin N) (j : Fin I₂) : castMode1 h X k i j = X k (Fin.cast h.symm i) j := rfl
/-- Reindex mode 2 of a tubal tensor along a dimension equality. -/
def castMode2 {I₁ M N I₃ : ℕ} (h : M = N) (X : TubalTensor I₁ M I₃) : TubalTensor I₁ N I₃ :=
  fun k ↦ (X k).submatrix id (Fin.cast h.symm)
@[simp, grind =] theorem castMode2_apply {I₁ M N I₃ : ℕ} (h : M = N) (X : TubalTensor I₁ M I₃)
    (k : Fin I₃) (i : Fin I₁) (j : Fin N) : castMode2 h X k i j = X k i (Fin.cast h.symm j) := rfl

/-- Mode-1 concatenation `A \boxplus_1 B \in \mathbb{R}^{(I_1 + J_1) \times I_2 \times I_3}`. -/
def concatMode1 {I₁ J₁ I₂ I₃ : ℕ} (A : TubalTensor I₁ I₂ I₃) (B : TubalTensor J₁ I₂ I₃) :
    TubalTensor (I₁ + J₁) I₂ I₃ :=
  fun k ↦ Matrix.of fun i j ↦ Fin.addCases (fun i₁ ↦ A k i₁ j) (fun i₂ ↦ B k i₂ j) i
theorem concatMode1_def {I₁ J₁ I₂ I₃ : ℕ} (A : TubalTensor I₁ I₂ I₃) (B : TubalTensor J₁ I₂ I₃) :
    concatMode1 A B =
      fun k ↦ Matrix.of fun i j ↦ Fin.addCases (fun i₁ ↦ A k i₁ j) (fun i₂ ↦ B k i₂ j) i := rfl
@[simp, grind =] theorem concatMode1_apply_castAdd {I₁ J₁ I₂ I₃ : ℕ} (A : TubalTensor I₁ I₂ I₃)
    (B : TubalTensor J₁ I₂ I₃) (k : Fin I₃) (i : Fin I₁) (j : Fin I₂) :
    concatMode1 A B k (Fin.castAdd J₁ i) j = A k i j := by simp [concatMode1]
@[simp, grind =] theorem concatMode1_apply_natAdd {I₁ J₁ I₂ I₃ : ℕ} (A : TubalTensor I₁ I₂ I₃)
    (B : TubalTensor J₁ I₂ I₃) (k : Fin I₃) (i : Fin J₁) (j : Fin I₂) :
    concatMode1 A B k (Fin.natAdd I₁ i) j = B k i j := by simp [concatMode1]
theorem concatMode1_apply_of_lt {I₁ J₁ I₂ I₃ : ℕ} (A : TubalTensor I₁ I₂ I₃)
    (B : TubalTensor J₁ I₂ I₃) (k : Fin I₃) {i : Fin (I₁ + J₁)} (hi : (i : ℕ) < I₁)
    (j : Fin I₂) : concatMode1 A B k i j = A k ⟨i, hi⟩ j := by
  conv_lhs => rw [show i = Fin.castAdd J₁ ⟨i, hi⟩ from Fin.ext rfl]
  exact concatMode1_apply_castAdd A B k ⟨i, hi⟩ j
theorem concatMode1_apply_of_ge {I₁ J₁ I₂ I₃ : ℕ} (A : TubalTensor I₁ I₂ I₃)
    (B : TubalTensor J₁ I₂ I₃) (k : Fin I₃) {i : Fin (I₁ + J₁)} (hi : I₁ ≤ (i : ℕ))
    (j : Fin I₂) : concatMode1 A B k i j = B k ⟨(i : ℕ) - I₁, by omega⟩ j := by
  conv_lhs => rw [show i = Fin.natAdd I₁ ⟨(i : ℕ) - I₁, by omega⟩ from Fin.ext (by simp; omega)]
  exact concatMode1_apply_natAdd A B k _ j

/-- Mode-2 concatenation `A \boxplus_2 B \in \mathbb{R}^{I_1 \times (I_2 + J_2) \times I_3}`. -/
def concatMode2 {I₁ I₂ J₂ I₃ : ℕ} (A : TubalTensor I₁ I₂ I₃) (B : TubalTensor I₁ J₂ I₃) :
    TubalTensor I₁ (I₂ + J₂) I₃ :=
  fun k ↦ Matrix.of fun i j ↦ Fin.addCases (fun j₁ ↦ A k i j₁) (fun j₂ ↦ B k i j₂) j
theorem concatMode2_def {I₁ I₂ J₂ I₃ : ℕ} (A : TubalTensor I₁ I₂ I₃) (B : TubalTensor I₁ J₂ I₃) :
    concatMode2 A B =
      fun k ↦ Matrix.of fun i j ↦ Fin.addCases (fun j₁ ↦ A k i j₁) (fun j₂ ↦ B k i j₂) j := rfl
@[simp, grind =] theorem concatMode2_apply_castAdd {I₁ I₂ J₂ I₃ : ℕ} (A : TubalTensor I₁ I₂ I₃)
    (B : TubalTensor I₁ J₂ I₃) (k : Fin I₃) (i : Fin I₁) (j : Fin I₂) :
    concatMode2 A B k i (Fin.castAdd J₂ j) = A k i j := by simp [concatMode2]
@[simp, grind =] theorem concatMode2_apply_natAdd {I₁ I₂ J₂ I₃ : ℕ} (A : TubalTensor I₁ I₂ I₃)
    (B : TubalTensor I₁ J₂ I₃) (k : Fin I₃) (i : Fin I₁) (j : Fin J₂) :
    concatMode2 A B k i (Fin.natAdd I₂ j) = B k i j := by simp [concatMode2]
theorem concatMode2_apply_of_lt {I₁ I₂ J₂ I₃ : ℕ} (A : TubalTensor I₁ I₂ I₃)
    (B : TubalTensor I₁ J₂ I₃) (k : Fin I₃) (i : Fin I₁) {j : Fin (I₂ + J₂)}
    (hj : (j : ℕ) < I₂) : concatMode2 A B k i j = A k i ⟨j, hj⟩ := by
  conv_lhs => rw [show j = Fin.castAdd J₂ ⟨j, hj⟩ from Fin.ext rfl]
  exact concatMode2_apply_castAdd A B k i ⟨j, hj⟩
theorem concatMode2_apply_of_ge {I₁ I₂ J₂ I₃ : ℕ} (A : TubalTensor I₁ I₂ I₃)
    (B : TubalTensor I₁ J₂ I₃) (k : Fin I₃) (i : Fin I₁) {j : Fin (I₂ + J₂)}
    (hj : I₂ ≤ (j : ℕ)) : concatMode2 A B k i j = B k i ⟨(j : ℕ) - I₂, by omega⟩ := by
  conv_lhs => rw [show j = Fin.natAdd I₂ ⟨(j : ℕ) - I₂, by omega⟩ from Fin.ext (by simp; omega)]
  exact concatMode2_apply_natAdd A B k i _

/-- Mode-1 concatenation of `s` blocks of row size `b` into `(s \cdot b) \times I_2 \times I_3`. -/
def concatBlocksMode1 {s b I₂ I₃ : ℕ} (B : Fin s → TubalTensor b I₂ I₃) :
    TubalTensor (s * b) I₂ I₃ :=
  fun k : Fin I₃ ↦ Matrix.of fun (i : Fin (s * b)) (j : Fin I₂) ↦
    B ⟨(i : ℕ) / b, by
        exact (Nat.div_lt_iff_lt_mul (Nat.pos_of_mul_pos_left (Fin.pos i))).mpr i.isLt⟩
      k ⟨(i : ℕ) % b, by exact Nat.mod_lt _ (Nat.pos_of_mul_pos_left (Fin.pos i))⟩ j
theorem concatBlocksMode1_def {s b I₂ I₃ : ℕ} (B : Fin s → TubalTensor b I₂ I₃) :
    concatBlocksMode1 B = fun k : Fin I₃ ↦ Matrix.of fun (i : Fin (s * b)) (j : Fin I₂) ↦
      B ⟨(i : ℕ) / b, by
          exact (Nat.div_lt_iff_lt_mul (Nat.pos_of_mul_pos_left (Fin.pos i))).mpr i.isLt⟩
        k ⟨(i : ℕ) % b, by exact Nat.mod_lt _ (Nat.pos_of_mul_pos_left (Fin.pos i))⟩ j := rfl
@[simp, grind =] theorem concatBlocksMode1_apply_mul_add {s b I₂ I₃ : ℕ}
    (B : Fin s → TubalTensor b I₂ I₃) (k : Fin I₃) (r : Fin s) (c : Fin b) (j : Fin I₂)
    (hrc : (r : ℕ) * b + c < s * b) :
    concatBlocksMode1 B k ⟨(r : ℕ) * b + c, hrc⟩ j = B r k c j := by
  have hb : 0 < b := Fin.pos c
  simp only [concatBlocksMode1, Matrix.of_apply]; congr 1
  · exact Fin.ext (by dsimp; rw [mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt c.isLt, add_zero])
  · exact Fin.ext (by dsimp; rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt])
theorem concatBlocksMode1_zero {b I₂ I₃ : ℕ} (B : Fin 0 → TubalTensor b I₂ I₃) :
    castMode1 (Nat.zero_mul b) (concatBlocksMode1 B) = (0 : TubalTensor 0 I₂ I₃) := by
  ext k i; exact i.elim0
theorem concatBlocksMode1_succ {s b I₂ I₃ : ℕ} (B : Fin (s + 1) → TubalTensor b I₂ I₃) :
    castMode1 (Nat.succ_mul s b) (concatBlocksMode1 B) =
      concatMode1 (concatBlocksMode1 (fun r : Fin s ↦ B r.castSucc)) (B (Fin.last s)) := by
  ext k i j; rw [castMode1_apply]
  rcases lt_or_ge (i : ℕ) (s * b) with hi | hi
  · rw [concatMode1_apply_of_lt _ _ _ hi]; simp only [concatBlocksMode1, Matrix.of_apply,
      Fin.val_cast]; rfl
  · rw [concatMode1_apply_of_ge _ _ _ hi]
    have hi_lt : (i : ℕ) < s * b + b := i.isLt
    have hb : 0 < b := by omega
    have hrem : (i : ℕ) - s * b < b := by omega
    have hcomm : b * s = s * b := Nat.mul_comm b s
    have heq : (i : ℕ) = b * s + ((i : ℕ) - s * b) := by omega
    simp only [concatBlocksMode1, Matrix.of_apply, Fin.val_cast]; congr 1
    · exact Fin.ext (by dsimp; rw [heq, Nat.mul_add_div hb, Nat.div_eq_of_lt hrem, add_zero])
    · exact Fin.ext (by dsimp; conv_lhs => rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem])

/-- Mode-2 concatenation of `s` blocks of column size `b` into
`I_1 \times (s \cdot b) \times I_3`. -/
def concatBlocksMode2 {I₁ s b I₃ : ℕ} (Q : Fin s → TubalTensor I₁ b I₃) :
    TubalTensor I₁ (s * b) I₃ :=
  fun k : Fin I₃ ↦ Matrix.of fun (i : Fin I₁) (j : Fin (s * b)) ↦
    Q ⟨(j : ℕ) / b, by
        exact (Nat.div_lt_iff_lt_mul (Nat.pos_of_mul_pos_left (Fin.pos j))).mpr j.isLt⟩
      k i ⟨(j : ℕ) % b, by exact Nat.mod_lt _ (Nat.pos_of_mul_pos_left (Fin.pos j))⟩
theorem concatBlocksMode2_def {I₁ s b I₃ : ℕ} (Q : Fin s → TubalTensor I₁ b I₃) :
    concatBlocksMode2 Q = fun k : Fin I₃ ↦ Matrix.of fun (i : Fin I₁) (j : Fin (s * b)) ↦
      Q ⟨(j : ℕ) / b, by
          exact (Nat.div_lt_iff_lt_mul (Nat.pos_of_mul_pos_left (Fin.pos j))).mpr j.isLt⟩
        k i ⟨(j : ℕ) % b, by exact Nat.mod_lt _ (Nat.pos_of_mul_pos_left (Fin.pos j))⟩ := rfl
@[simp, grind =] theorem concatBlocksMode2_apply_mul_add {I₁ s b I₃ : ℕ}
    (Q : Fin s → TubalTensor I₁ b I₃) (k : Fin I₃) (i : Fin I₁) (r : Fin s) (c : Fin b)
    (hrc : (r : ℕ) * b + c < s * b) :
    concatBlocksMode2 Q k i ⟨(r : ℕ) * b + c, hrc⟩ = Q r k i c := by
  have hb : 0 < b := Fin.pos c
  simp only [concatBlocksMode2, Matrix.of_apply]; congr 1
  · exact Fin.ext (by dsimp; rw [mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt c.isLt, add_zero])
  · exact Fin.ext (by dsimp; rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt])
theorem concatBlocksMode2_zero {I₁ b I₃ : ℕ} (Q : Fin 0 → TubalTensor I₁ b I₃) :
    castMode2 (Nat.zero_mul b) (concatBlocksMode2 Q) = (0 : TubalTensor I₁ 0 I₃) := by
  ext k _ j; exact j.elim0
theorem concatBlocksMode2_succ {I₁ s b I₃ : ℕ} (Q : Fin (s + 1) → TubalTensor I₁ b I₃) :
    castMode2 (Nat.succ_mul s b) (concatBlocksMode2 Q) =
      concatMode2 (concatBlocksMode2 (fun r : Fin s ↦ Q r.castSucc)) (Q (Fin.last s)) := by
  ext k i j; rw [castMode2_apply]
  rcases lt_or_ge (j : ℕ) (s * b) with hj | hj
  · rw [concatMode2_apply_of_lt _ _ _ _ hj]; simp only [concatBlocksMode2, Matrix.of_apply,
      Fin.val_cast]; rfl
  · rw [concatMode2_apply_of_ge _ _ _ _ hj]
    have hj_lt : (j : ℕ) < s * b + b := j.isLt
    have hb : 0 < b := by omega
    have hrem : (j : ℕ) - s * b < b := by omega
    have hcomm : b * s = s * b := Nat.mul_comm b s
    have heq : (j : ℕ) = b * s + ((j : ℕ) - s * b) := by omega
    simp only [concatBlocksMode2, Matrix.of_apply, Fin.val_cast]; congr 1
    · exact Fin.ext (by dsimp; rw [heq, Nat.mul_add_div hb, Nat.div_eq_of_lt hrem, add_zero])
    · exact Fin.ext (by dsimp; conv_lhs => rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem])

/-! ### 2. Inner product and Frobenius norm -/

/-- Entrywise Euclidean inner product of two real third-order tensors
`\sum_{i_1, i_2, i_3} X_{i_1 i_2 i_3} Y_{i_1 i_2 i_3}`. -/
def tubalInner {I₁ I₂ I₃ : ℕ} (X Y : TubalTensor I₁ I₂ I₃) : ℝ :=
  ∑ i₁ : Fin I₁, ∑ i₂ : Fin I₂, ∑ i₃ : Fin I₃, X i₃ i₁ i₂ * Y i₃ i₁ i₂
theorem tubalInner_def {I₁ I₂ I₃ : ℕ} (X Y : TubalTensor I₁ I₂ I₃) :
    tubalInner X Y = ∑ i₁ : Fin I₁, ∑ i₂ : Fin I₂, ∑ i₃ : Fin I₃, X i₃ i₁ i₂ * Y i₃ i₁ i₂ := rfl

/-- The Frobenius norm `\|X\|_F = \sqrt{\langle X, X \rangle}` of a real third-order tensor. -/
noncomputable def tubalFrobNorm {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃) : ℝ :=
  Real.sqrt (tubalInner X X)
theorem tubalFrobNorm_def {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃) :
    tubalFrobNorm X = Real.sqrt (tubalInner X X) := rfl

theorem tubalInner_eq_sum_slices {I₁ I₂ I₃ : ℕ} (X Y : TubalTensor I₁ I₂ I₃) :
    tubalInner X Y = ∑ k : Fin I₃, ∑ i : Fin I₁, ∑ j : Fin I₂, X k i j * Y k i j := by
  rw [tubalInner_def]
  trans ∑ i₁ : Fin I₁, ∑ k : Fin I₃, ∑ i₂ : Fin I₂, X k i₁ i₂ * Y k i₁ i₂
  · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  · exact Finset.sum_comm

/-- Linear equivalence identifying `TubalTensor I₁ I₂ I₃` with
`EuclideanSpace ℝ (Fin I₃ × Fin I₁ × Fin I₂)`. -/
def tubalEuclideanEquiv (I₁ I₂ I₃ : ℕ) :
    TubalTensor I₁ I₂ I₃ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin I₃ × Fin I₁ × Fin I₂) where
  toFun X := WithLp.toLp 2 fun p ↦ X p.1 p.2.1 p.2.2
  invFun v := fun k ↦ Matrix.of fun i j ↦ v.ofLp (k, i, j)
  left_inv X := by ext k i j; rfl
  right_inv v := by ext ⟨k, i, j⟩; rfl
  map_add' _ _ := by ext ⟨k, i, j⟩; rfl
  map_smul' _ _ := by ext ⟨k, i, j⟩; rfl

@[simp, grind =] theorem tubalEuclideanEquiv_apply {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃)
    (k : Fin I₃) (i : Fin I₁) (j : Fin I₂) :
    (tubalEuclideanEquiv I₁ I₂ I₃ X).ofLp (k, i, j) = X k i j := rfl

@[simp] theorem inner_tubalEuclideanEquiv {I₁ I₂ I₃ : ℕ} (X Y : TubalTensor I₁ I₂ I₃) :
    ⟪tubalEuclideanEquiv I₁ I₂ I₃ X, tubalEuclideanEquiv I₁ I₂ I₃ Y⟫_ℝ = tubalInner X Y := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, tubalInner_eq_sum_slices]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

theorem tubalInner_self_nonneg {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃) :
    0 ≤ tubalInner X X := by rw [← inner_tubalEuclideanEquiv]; exact real_inner_self_nonneg

@[simp] theorem tubalInner_self_eq_zero_iff {I₁ I₂ I₃ : ℕ} {X : TubalTensor I₁ I₂ I₃} :
    tubalInner X X = 0 ↔ X = 0 := by
  rw [← inner_tubalEuclideanEquiv, inner_self_eq_zero,
    map_eq_zero_iff _ (tubalEuclideanEquiv I₁ I₂ I₃).injective]

theorem tubalFrobNorm_nonneg {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃) :
    0 ≤ tubalFrobNorm X := Real.sqrt_nonneg _

/-- Squared Frobenius norm identity `\|X\|_F^2 = \langle X, X \rangle`. -/
@[simp, grind =] theorem tubalFrobNorm_sq {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃) :
    tubalFrobNorm X ^ 2 = tubalInner X X := Real.sq_sqrt (tubalInner_self_nonneg X)

@[simp] theorem norm_tubalEuclideanEquiv {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃) :
    ‖tubalEuclideanEquiv I₁ I₂ I₃ X‖ = tubalFrobNorm X := by
  rw [norm_eq_sqrt_real_inner, inner_tubalEuclideanEquiv, tubalFrobNorm_def]

theorem tubalInner_comm {I₁ I₂ I₃ : ℕ} (X Y : TubalTensor I₁ I₂ I₃) :
    tubalInner X Y = tubalInner Y X := by
  rw [← inner_tubalEuclideanEquiv, real_inner_comm, inner_tubalEuclideanEquiv]
@[simp, grind =] theorem tubalInner_zero_left {I₁ I₂ I₃ : ℕ} (Y : TubalTensor I₁ I₂ I₃) :
    tubalInner 0 Y = 0 := by rw [← inner_tubalEuclideanEquiv, map_zero, inner_zero_left]
@[simp, grind =] theorem tubalInner_zero_right {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃) :
    tubalInner X 0 = 0 := by rw [← inner_tubalEuclideanEquiv, map_zero, inner_zero_right]
theorem tubalInner_add_left {I₁ I₂ I₃ : ℕ} (X₁ X₂ Y : TubalTensor I₁ I₂ I₃) :
    tubalInner (X₁ + X₂) Y = tubalInner X₁ Y + tubalInner X₂ Y := by
  rw [← inner_tubalEuclideanEquiv, map_add, inner_add_left,
    inner_tubalEuclideanEquiv, inner_tubalEuclideanEquiv]
theorem tubalInner_add_right {I₁ I₂ I₃ : ℕ} (X Y₁ Y₂ : TubalTensor I₁ I₂ I₃) :
    tubalInner X (Y₁ + Y₂) = tubalInner X Y₁ + tubalInner X Y₂ := by
  rw [← inner_tubalEuclideanEquiv, map_add, inner_add_right,
    inner_tubalEuclideanEquiv, inner_tubalEuclideanEquiv]
theorem tubalInner_sub_left {I₁ I₂ I₃ : ℕ} (X₁ X₂ Y : TubalTensor I₁ I₂ I₃) :
    tubalInner (X₁ - X₂) Y = tubalInner X₁ Y - tubalInner X₂ Y := by
  rw [← inner_tubalEuclideanEquiv, map_sub, inner_sub_left,
    inner_tubalEuclideanEquiv, inner_tubalEuclideanEquiv]
theorem tubalInner_sub_right {I₁ I₂ I₃ : ℕ} (X Y₁ Y₂ : TubalTensor I₁ I₂ I₃) :
    tubalInner X (Y₁ - Y₂) = tubalInner X Y₁ - tubalInner X Y₂ := by
  rw [← inner_tubalEuclideanEquiv, map_sub, inner_sub_right,
    inner_tubalEuclideanEquiv, inner_tubalEuclideanEquiv]
theorem tubalInner_smul_left {I₁ I₂ I₃ : ℕ} (c : ℝ) (X Y : TubalTensor I₁ I₂ I₃) :
    tubalInner (c • X) Y = c * tubalInner X Y := by
  rw [← inner_tubalEuclideanEquiv, map_smul, real_inner_smul_left, inner_tubalEuclideanEquiv]
theorem tubalInner_smul_right {I₁ I₂ I₃ : ℕ} (c : ℝ) (X Y : TubalTensor I₁ I₂ I₃) :
    tubalInner X (c • Y) = c * tubalInner X Y := by
  rw [← inner_tubalEuclideanEquiv, map_smul, real_inner_smul_right, inner_tubalEuclideanEquiv]

@[simp, grind =] theorem tubalFrobNorm_zero {I₁ I₂ I₃ : ℕ} :
    tubalFrobNorm (0 : TubalTensor I₁ I₂ I₃) = 0 := by
  rw [← norm_tubalEuclideanEquiv, map_zero, norm_zero]
@[simp] theorem tubalFrobNorm_eq_zero_iff {I₁ I₂ I₃ : ℕ} {X : TubalTensor I₁ I₂ I₃} :
    tubalFrobNorm X = 0 ↔ X = 0 := by
  rw [← norm_tubalEuclideanEquiv, norm_eq_zero,
    map_eq_zero_iff _ (tubalEuclideanEquiv I₁ I₂ I₃).injective]
@[simp] theorem tubalFrobNorm_neg {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃) :
    tubalFrobNorm (-X) = tubalFrobNorm X := by
  rw [← norm_tubalEuclideanEquiv, map_neg, norm_neg, norm_tubalEuclideanEquiv]
theorem tubalFrobNorm_smul {I₁ I₂ I₃ : ℕ} (c : ℝ) (X : TubalTensor I₁ I₂ I₃) :
    tubalFrobNorm (c • X) = |c| * tubalFrobNorm X := by
  rw [← norm_tubalEuclideanEquiv, map_smul, norm_smul, Real.norm_eq_abs, norm_tubalEuclideanEquiv]
theorem abs_tubalInner_le {I₁ I₂ I₃ : ℕ} (X Y : TubalTensor I₁ I₂ I₃) :
    |tubalInner X Y| ≤ tubalFrobNorm X * tubalFrobNorm Y := by
  rw [← inner_tubalEuclideanEquiv, ← norm_tubalEuclideanEquiv X, ← norm_tubalEuclideanEquiv Y]
  exact abs_real_inner_le_norm _ _
theorem tubalFrobNorm_add_le {I₁ I₂ I₃ : ℕ} (X Y : TubalTensor I₁ I₂ I₃) :
    tubalFrobNorm (X + Y) ≤ tubalFrobNorm X + tubalFrobNorm Y := by
  rw [← norm_tubalEuclideanEquiv, map_add, ← norm_tubalEuclideanEquiv X,
    ← norm_tubalEuclideanEquiv Y]
  exact norm_add_le _ _
theorem tubalFrobNorm_sub_sq {I₁ I₂ I₃ : ℕ} (X Y : TubalTensor I₁ I₂ I₃) :
    tubalFrobNorm (X - Y) ^ 2 =
      tubalFrobNorm X ^ 2 - 2 * tubalInner X Y + tubalFrobNorm Y ^ 2 := by
  simp only [tubalFrobNorm_sq, tubalInner_sub_left, tubalInner_sub_right]
  rw [tubalInner_comm Y X]; ring

@[simp] theorem tubalFrobNorm_castMode1 {M N I₂ I₃ : ℕ} (h : M = N) (X : TubalTensor M I₂ I₃) :
    tubalFrobNorm (castMode1 h X) = tubalFrobNorm X := by subst h; rfl
@[simp] theorem tubalFrobNorm_castMode2 {I₁ M N I₃ : ℕ} (h : M = N) (X : TubalTensor I₁ M I₃) :
    tubalFrobNorm (castMode2 h X) = tubalFrobNorm X := by subst h; rfl

theorem tubalInner_concatMode1 {I₁ J₁ I₂ I₃ : ℕ}
    (A₁ : TubalTensor I₁ I₂ I₃) (A₂ : TubalTensor J₁ I₂ I₃)
    (B₁ : TubalTensor I₁ I₂ I₃) (B₂ : TubalTensor J₁ I₂ I₃) :
    tubalInner (concatMode1 A₁ A₂) (concatMode1 B₁ B₂) =
      tubalInner A₁ B₁ + tubalInner A₂ B₂ := by
  simp only [tubalInner_def, Fin.sum_univ_add, concatMode1_apply_castAdd, concatMode1_apply_natAdd]

/-- Squared Frobenius norm additivity across mode-1 concatenation. -/
theorem tubalFrobNorm_concatMode1_sq {I₁ J₁ I₂ I₃ : ℕ}
    (A : TubalTensor I₁ I₂ I₃) (B : TubalTensor J₁ I₂ I₃) :
    tubalFrobNorm (concatMode1 A B) ^ 2 = tubalFrobNorm A ^ 2 + tubalFrobNorm B ^ 2 := by
  simp only [tubalFrobNorm_sq, tubalInner_concatMode1]

theorem tubalInner_concatMode2 {I₁ I₂ J₂ I₃ : ℕ}
    (A₁ : TubalTensor I₁ I₂ I₃) (A₂ : TubalTensor I₁ J₂ I₃)
    (B₁ : TubalTensor I₁ I₂ I₃) (B₂ : TubalTensor I₁ J₂ I₃) :
    tubalInner (concatMode2 A₁ A₂) (concatMode2 B₁ B₂) =
      tubalInner A₁ B₁ + tubalInner A₂ B₂ := by
  simp only [tubalInner_def, Fin.sum_univ_add, concatMode2_apply_castAdd, concatMode2_apply_natAdd,
    Finset.sum_add_distrib]

/-- Squared Frobenius norm additivity across mode-2 concatenation. -/
theorem tubalFrobNorm_concatMode2_sq {I₁ I₂ J₂ I₃ : ℕ}
    (A : TubalTensor I₁ I₂ I₃) (B : TubalTensor I₁ J₂ I₃) :
    tubalFrobNorm (concatMode2 A B) ^ 2 = tubalFrobNorm A ^ 2 + tubalFrobNorm B ^ 2 := by
  simp only [tubalFrobNorm_sq, tubalInner_concatMode2]

/-- Squared Frobenius norm additivity across multi-block mode-1 concatenation. -/
theorem tubalFrobNorm_concatBlocksMode1_sq {s b I₂ I₃ : ℕ}
    (B : Fin s → TubalTensor b I₂ I₃) :
    tubalFrobNorm (concatBlocksMode1 B) ^ 2 = ∑ r : Fin s, tubalFrobNorm (B r) ^ 2 := by
  induction s with
  | zero => simp [tubalFrobNorm_sq, tubalInner_def]
  | succ s ih =>
    have hsucc := congrArg (fun T ↦ tubalFrobNorm T ^ 2) (concatBlocksMode1_succ B)
    rw [tubalFrobNorm_castMode1, tubalFrobNorm_concatMode1_sq] at hsucc
    rw [hsucc, ih, Fin.sum_univ_castSucc]

/-- Squared Frobenius norm additivity across multi-block mode-2 concatenation. -/
theorem tubalFrobNorm_concatBlocksMode2_sq {I₁ s b I₃ : ℕ}
    (Q : Fin s → TubalTensor I₁ b I₃) :
    tubalFrobNorm (concatBlocksMode2 Q) ^ 2 = ∑ r : Fin s, tubalFrobNorm (Q r) ^ 2 := by
  induction s with
  | zero => simp [tubalFrobNorm_sq, tubalInner_def]
  | succ s ih =>
    have hsucc := congrArg (fun T ↦ tubalFrobNorm T ^ 2) (concatBlocksMode2_succ Q)
    rw [tubalFrobNorm_castMode2, tubalFrobNorm_concatMode2_sq] at hsucc
    rw [hsucc, ih, Fin.sum_univ_castSucc]

/-- Squared Frobenius norm decomposition over horizontal `rowSlice` sub-tensors. -/
theorem sum_tubalFrobNorm_rowSlice_sq {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃) :
    ∑ i : Fin I₁, tubalFrobNorm (rowSlice X i) ^ 2 = tubalFrobNorm X ^ 2 := by
  simp [tubalFrobNorm_sq, tubalInner_def]

/-! ### 3. Block-circulant unfolding and t-product -/

/-- Column-block unfolding `\mathrm{unfold}(Y) \in \mathbb{R}^{(I_3 I_2) \times I_4}` stacking the
frontal slices of `Y` vertically. -/
def unfoldTensor {I₂ I₄ I₃ : ℕ} (Y : TubalTensor I₂ I₄ I₃) :
    Matrix (Fin I₃ × Fin I₂) (Fin I₄) ℝ := Matrix.of fun p j ↦ Y p.1 p.2 j
theorem unfoldTensor_def {I₂ I₄ I₃ : ℕ} (Y : TubalTensor I₂ I₄ I₃) :
    unfoldTensor Y = Matrix.of fun p j ↦ Y p.1 p.2 j := rfl
@[simp, grind =] theorem unfoldTensor_apply {I₂ I₄ I₃ : ℕ} (Y : TubalTensor I₂ I₄ I₃)
    (k : Fin I₃) (i : Fin I₂) (j : Fin I₄) : unfoldTensor Y (k, i) j = Y k i j := rfl

/-- Inverse folding `\mathrm{fold}(M) \in \mathbb{R}^{I_2 \times I_4 \times I_3}`. -/
def foldTensor {I₂ I₄ I₃ : ℕ} (M : Matrix (Fin I₃ × Fin I₂) (Fin I₄) ℝ) :
    TubalTensor I₂ I₄ I₃ := fun k ↦ Matrix.of fun i j ↦ M (k, i) j
theorem foldTensor_def {I₂ I₄ I₃ : ℕ} (M : Matrix (Fin I₃ × Fin I₂) (Fin I₄) ℝ) :
    foldTensor M = fun k ↦ Matrix.of fun i j ↦ M (k, i) j := rfl
@[simp, grind =] theorem foldTensor_apply {I₂ I₄ I₃ : ℕ} (M : Matrix (Fin I₃ × Fin I₂) (Fin I₄) ℝ)
    (k : Fin I₃) (i : Fin I₂) (j : Fin I₄) : foldTensor M k i j = M (k, i) j := rfl
@[simp, grind =] theorem foldTensor_unfoldTensor {I₂ I₄ I₃ : ℕ} (Y : TubalTensor I₂ I₄ I₃) :
    foldTensor (unfoldTensor Y) = Y := by ext k i j; rfl
@[simp, grind =] theorem unfoldTensor_foldTensor {I₂ I₄ I₃ : ℕ}
    (M : Matrix (Fin I₃ × Fin I₂) (Fin I₄) ℝ) : unfoldTensor (foldTensor M) = M := by
  ext ⟨k, i⟩ j; rfl

theorem unfoldTensor_injective {I₂ I₄ I₃ : ℕ} :
    Function.Injective (unfoldTensor (I₂ := I₂) (I₄ := I₄) (I₃ := I₃)) :=
  Function.LeftInverse.injective (g := foldTensor) foldTensor_unfoldTensor
theorem sum_unfoldTensor_mul {I₂ I₄ I₃ : ℕ} (X Y : TubalTensor I₂ I₄ I₃) :
    ∑ p : Fin I₃ × Fin I₂, ∑ j : Fin I₄, unfoldTensor X p j * unfoldTensor Y p j =
      tubalInner X Y := by rw [Fintype.sum_prod_type, tubalInner_eq_sum_slices]; rfl
/-- Frobenius inner product of mode-1 unfoldings equals `tubalInner`. -/
theorem frobenius_inner_unfoldTensor {I₂ I₄ I₃ : ℕ} (X Y : TubalTensor I₂ I₄ I₃) :
    ⟪unfoldTensor X, unfoldTensor Y⟫_ℝ = tubalInner X Y := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, sum_unfoldTensor_mul]

/-- Block-circulant matrix `\mathrm{circ}(X) \in \mathbb{R}^{(I_3 I_1) \times (I_3 I_2)}` with
`(r, c)`-th block `X(r - c)`. -/
def circTensor {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃) :
    Matrix (Fin I₃ × Fin I₁) (Fin I₃ × Fin I₂) ℝ := Matrix.blockCirculant X
theorem circTensor_def {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃) :
    circTensor X = Matrix.blockCirculant X := rfl
@[simp, grind =] theorem circTensor_apply {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃)
    (r c : Fin I₃) (i : Fin I₁) (j : Fin I₂) : circTensor X (r, i) (c, j) = X (r - c) i j := rfl

/-- The t-product `X * Y = \mathrm{fold}(\mathrm{circ}(X)\,\mathrm{unfold}(Y))`. -/
def tProd {I₁ I₂ I₄ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃) (Y : TubalTensor I₂ I₄ I₃) :
    TubalTensor I₁ I₄ I₃ := foldTensor (circTensor X * unfoldTensor Y)
theorem tProd_def {I₁ I₂ I₄ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃) (Y : TubalTensor I₂ I₄ I₃) :
    tProd X Y = foldTensor (circTensor X * unfoldTensor Y) := rfl
@[simp, grind =] theorem unfoldTensor_tProd {I₁ I₂ I₄ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃)
    (Y : TubalTensor I₂ I₄ I₃) : unfoldTensor (tProd X Y) = circTensor X * unfoldTensor Y := by
  rw [tProd_def, unfoldTensor_foldTensor]
theorem tProd_slice {I₁ I₂ I₄ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃) (Y : TubalTensor I₂ I₄ I₃)
    (k : Fin I₃) : tProd X Y k = ∑ d : Fin I₃, X (k - d) * Y d := by
  ext i j
  simp [tProd, foldTensor, circTensor, unfoldTensor, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.sum_apply]
@[simp, grind =] theorem tProd_apply {I₁ I₂ I₄ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃)
    (Y : TubalTensor I₂ I₄ I₃) (k : Fin I₃) (i : Fin I₁) (j : Fin I₄) :
    tProd X Y k i j = ∑ d : Fin I₃, ∑ m : Fin I₂, X (k - d) i m * Y d m j := by
  simp [tProd_slice, Matrix.sum_apply, Matrix.mul_apply]
@[simp] theorem circTensor_tProd {I₁ I₂ I₄ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃)
    (Y : TubalTensor I₂ I₄ I₃) : circTensor (tProd X Y) = circTensor X * circTensor Y := by
  rw [circTensor_def, circTensor_def, circTensor_def, Matrix.blockCirculant_mul,
    ← funext (tProd_slice X Y)]

/-- Associativity of `tProd`. -/
theorem tProd_assoc {I₁ I₂ I₄ I₅ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃)
    (Y : TubalTensor I₂ I₄ I₃) (Z : TubalTensor I₄ I₅ I₃) :
    tProd (tProd X Y) Z = tProd X (tProd Y Z) := by
  apply unfoldTensor_injective
  simp only [unfoldTensor_tProd, circTensor_tProd, Matrix.mul_assoc]
@[simp, grind =] theorem tProd_zero {I₁ I₂ I₄ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃) :
    tProd X (0 : TubalTensor I₂ I₄ I₃) = 0 := by ext k i j; simp
@[simp, grind =] theorem zero_tProd {I₁ I₂ I₄ I₃ : ℕ} (Y : TubalTensor I₂ I₄ I₃) :
    tProd (0 : TubalTensor I₁ I₂ I₃) Y = 0 := by ext k i j; simp
theorem tProd_add {I₁ I₂ I₄ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃) (Y₁ Y₂ : TubalTensor I₂ I₄ I₃) :
    tProd X (Y₁ + Y₂) = tProd X Y₁ + tProd X Y₂ := by
  ext k i j; simp [mul_add, Finset.sum_add_distrib]
theorem add_tProd {I₁ I₂ I₄ I₃ : ℕ} (X₁ X₂ : TubalTensor I₁ I₂ I₃) (Y : TubalTensor I₂ I₄ I₃) :
    tProd (X₁ + X₂) Y = tProd X₁ Y + tProd X₂ Y := by
  ext k i j; simp [add_mul, Finset.sum_add_distrib]
theorem tProd_sub {I₁ I₂ I₄ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃) (Y₁ Y₂ : TubalTensor I₂ I₄ I₃) :
    tProd X (Y₁ - Y₂) = tProd X Y₁ - tProd X Y₂ := by
  ext k i j; simp [mul_sub, Finset.sum_sub_distrib]
theorem sub_tProd {I₁ I₂ I₄ I₃ : ℕ} (X₁ X₂ : TubalTensor I₁ I₂ I₃) (Y : TubalTensor I₂ I₄ I₃) :
    tProd (X₁ - X₂) Y = tProd X₁ Y - tProd X₂ Y := by
  ext k i j; simp [sub_mul, Finset.sum_sub_distrib]
theorem smul_tProd {I₁ I₂ I₄ I₃ : ℕ} (c : ℝ) (X : TubalTensor I₁ I₂ I₃)
    (Y : TubalTensor I₂ I₄ I₃) : tProd (c • X) Y = c • tProd X Y := by
  ext k i j; simp [mul_assoc, Finset.mul_sum]
theorem tProd_smul {I₁ I₂ I₄ I₃ : ℕ} (c : ℝ) (X : TubalTensor I₁ I₂ I₃)
    (Y : TubalTensor I₂ I₄ I₃) : tProd X (c • Y) = c • tProd X Y := by
  ext k i j; simp [mul_left_comm, Finset.mul_sum]
theorem tProd_castMode2_castMode1 {I₁ M N I₄ I₃ : ℕ} (h : M = N) (X : TubalTensor I₁ M I₃)
    (Y : TubalTensor M I₄ I₃) : tProd (castMode2 h X) (castMode1 h Y) = tProd X Y := by
  subst h; rfl

@[simp] theorem tProd_concatMode1_left {I₁ J₁ I₂ I₄ I₃ : ℕ}
    (A₁ : TubalTensor I₁ I₂ I₃) (A₂ : TubalTensor J₁ I₂ I₃) (Y : TubalTensor I₂ I₄ I₃) :
    tProd (concatMode1 A₁ A₂) Y = concatMode1 (tProd A₁ Y) (tProd A₂ Y) := by
  ext k i j; rcases lt_or_ge (i : ℕ) I₁ with hi | hi
  · simp [concatMode1_apply_of_lt _ _ _ hi, tProd_apply]
  · simp [concatMode1_apply_of_ge _ _ _ hi, tProd_apply]
@[simp] theorem tProd_concatMode2_right {I₁ I₂ J₂ I₄ I₃ : ℕ}
    (X : TubalTensor I₁ I₂ I₃) (B₁ : TubalTensor I₂ I₄ I₃) (B₂ : TubalTensor I₂ J₂ I₃) :
    tProd X (concatMode2 B₁ B₂) = concatMode2 (tProd X B₁) (tProd X B₂) := by
  ext k i j; rcases lt_or_ge (j : ℕ) I₄ with hj | hj
  · simp [concatMode2_apply_of_lt _ _ _ _ hj, tProd_apply]
  · simp [concatMode2_apply_of_ge _ _ _ _ hj, tProd_apply]
@[simp] theorem tProd_concatMode2_concatMode1 {I₁ R₁ R₂ I₂ I₃ : ℕ}
    (Q₁ : TubalTensor I₁ R₁ I₃) (Q₂ : TubalTensor I₁ R₂ I₃)
    (B₁ : TubalTensor R₁ I₂ I₃) (B₂ : TubalTensor R₂ I₂ I₃) :
    tProd (concatMode2 Q₁ Q₂) (concatMode1 B₁ B₂) = tProd Q₁ B₁ + tProd Q₂ B₂ := by
  ext k i j; simp [tProd_apply, Fin.sum_univ_add, Finset.sum_add_distrib]
theorem tProd_concatBlocksMode1_left {s b I₂ I₄ I₃ : ℕ}
    (A : Fin s → TubalTensor b I₂ I₃) (Y : TubalTensor I₂ I₄ I₃) :
    tProd (concatBlocksMode1 A) Y = concatBlocksMode1 (fun r ↦ tProd (A r) Y) := by
  ext k i j; simp [concatBlocksMode1, tProd_apply]
theorem tProd_concatBlocksMode2_right {I₁ I₂ s b I₃ : ℕ}
    (X : TubalTensor I₁ I₂ I₃) (B : Fin s → TubalTensor I₂ b I₃) :
    tProd X (concatBlocksMode2 B) = concatBlocksMode2 (fun r ↦ tProd X (B r)) := by
  ext k i j; simp [concatBlocksMode2, tProd_apply]
theorem tProd_concatBlocksMode2_concatBlocksMode1 {I₁ s b I₂ I₃ : ℕ}
    (Q : Fin s → TubalTensor I₁ b I₃) (B : Fin s → TubalTensor b I₂ I₃) :
    tProd (concatBlocksMode2 Q) (concatBlocksMode1 B) = ∑ r : Fin s, tProd (Q r) (B r) := by
  induction s with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.sum_empty,
      ← tProd_castMode2_castMode1 (Nat.zero_mul b), concatBlocksMode2_zero, zero_tProd]
  | succ s ih =>
    rw [← tProd_castMode2_castMode1 (Nat.succ_mul s b), concatBlocksMode2_succ,
      concatBlocksMode1_succ, tProd_concatMode2_concatMode1, ih, Fin.sum_univ_castSucc]

/-! ### 4. Discrete Fourier transform and half-spectrum reduction -/

/-- Unnormalized discrete Fourier transform along mode 3 for complex third-order tensors. -/
noncomputable def fftComplexTensor {I₁ I₂ I₃ : ℕ} (Z : ComplexTubalTensor I₁ I₂ I₃) :
    ComplexTubalTensor I₁ I₂ I₃ :=
  fun k : Fin I₃ ↦ Matrix.of fun a b ↦
    ∑ t : Fin I₃,
      Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ) / (I₃ : ℂ)) * Z t a b
theorem fftComplexTensor_def {I₁ I₂ I₃ : ℕ} (Z : ComplexTubalTensor I₁ I₂ I₃) :
    fftComplexTensor Z = fun k : Fin I₃ ↦ Matrix.of fun a b ↦
      ∑ t : Fin I₃,
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ) / (I₃ : ℂ)) * Z t a b := rfl
@[simp, grind =] theorem fftComplexTensor_apply {I₁ I₂ I₃ : ℕ} (Z : ComplexTubalTensor I₁ I₂ I₃)
    (k : Fin I₃) (a : Fin I₁) (b : Fin I₂) : fftComplexTensor Z k a b =
      ∑ t : Fin I₃,
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ) / (I₃ : ℂ)) * Z t a b := rfl

/-- Unnormalized discrete Fourier transform `\widehat{X} = \mathrm{fft}(X, [], 3)` along mode 3. -/
noncomputable def fftTensor {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃) :
    ComplexTubalTensor I₁ I₂ I₃ := fftComplexTensor (toComplexTensor X)
theorem fftTensor_def {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃) :
    fftTensor X = fftComplexTensor (toComplexTensor X) := rfl
@[simp, grind =] theorem fftTensor_apply {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃)
    (k : Fin I₃) (a : Fin I₁) (b : Fin I₂) : fftTensor X k a b =
      ∑ t : Fin I₃,
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ) / (I₃ : ℂ)) * (X t a b : ℂ) := rfl

/-- Inverse discrete Fourier transform `\mathrm{ifft}(W, [], 3)` along mode 3. -/
noncomputable def ifftComplexTensor {I₁ I₂ I₃ : ℕ} (W : ComplexTubalTensor I₁ I₂ I₃) :
    ComplexTubalTensor I₁ I₂ I₃ :=
  fun t : Fin I₃ ↦ Matrix.of fun a b ↦
    (I₃ : ℂ)⁻¹ * ∑ k : Fin I₃,
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ) / (I₃ : ℂ)) * W k a b
theorem ifftComplexTensor_def {I₁ I₂ I₃ : ℕ} (W : ComplexTubalTensor I₁ I₂ I₃) :
    ifftComplexTensor W = fun t : Fin I₃ ↦ Matrix.of fun a b ↦
      (I₃ : ℂ)⁻¹ * ∑ k : Fin I₃,
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ) / (I₃ : ℂ)) * W k a b := rfl
@[simp, grind =] theorem ifftComplexTensor_apply {I₁ I₂ I₃ : ℕ} (W : ComplexTubalTensor I₁ I₂ I₃)
    (t : Fin I₃) (a : Fin I₁) (b : Fin I₂) : ifftComplexTensor W t a b =
      (I₃ : ℂ)⁻¹ * ∑ k : Fin I₃,
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ) / (I₃ : ℂ)) * W k a b := rfl

theorem fftComplexTensor_eq_sqrt_mul_dftMatrix {I₁ I₂ I₃ : ℕ}
    (Z : ComplexTubalTensor I₁ I₂ I₃) (k : Fin I₃) (a : Fin I₁) (b : Fin I₂) :
    fftComplexTensor Z k a b =
      (Real.sqrt I₃ : ℂ) * (Matrix.dftMatrix I₃ *ᵥ fun t ↦ Z t a b) k := by
  have hsqrt_ne : (Real.sqrt I₃ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Fin.pos k)))
  rw [fftComplexTensor_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Matrix.dftMatrix_apply, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hsqrt_ne, one_mul]
theorem ifftComplexTensor_eq_inv_sqrt_mul_conjTranspose_dftMatrix {I₁ I₂ I₃ : ℕ}
    (W : ComplexTubalTensor I₁ I₂ I₃) (t : Fin I₃) (a : Fin I₁) (b : Fin I₂) :
    ifftComplexTensor W t a b =
      (Real.sqrt I₃ : ℂ)⁻¹ * ((Matrix.dftMatrix I₃)ᴴ *ᵥ fun k ↦ W k a b) t := by
  have hsq : ((Real.sqrt I₃ : ℂ)⁻¹) * ((Real.sqrt I₃ : ℂ)⁻¹) = (I₃ : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg I₃),
      Complex.ofReal_natCast]
  rw [ifftComplexTensor_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Matrix.posDFTMatrix_def, Matrix.posDFTMatrix_apply, ← hsq,
    show 2 * Real.pi * Complex.I * (t : ℂ) * (k : ℂ) / (I₃ : ℂ) =
      2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ) / (I₃ : ℂ) by ring]; ring

private lemma dftMatrix_mul_conjTranspose_self (N : ℕ) [NeZero N] :
    Matrix.dftMatrix N * (Matrix.dftMatrix N)ᴴ = 1 := by
  rw [← Matrix.conjTranspose_posDFTMatrix, Matrix.conjTranspose_conjTranspose]
  exact Matrix.posDFTMatrix_conjTranspose_mul_self N
@[simp, grind =] theorem ifftComplexTensor_fftComplexTensor {I₁ I₂ I₃ : ℕ}
    (Z : ComplexTubalTensor I₁ I₂ I₃) : ifftComplexTensor (fftComplexTensor Z) = Z := by
  ext t a b; have : NeZero I₃ := ⟨(Fin.pos t).ne'⟩
  have hsqrt_ne : (Real.sqrt I₃ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Fin.pos t)))
  rw [ifftComplexTensor_eq_inv_sqrt_mul_conjTranspose_dftMatrix]
  simp_rw [fftComplexTensor_eq_sqrt_mul_dftMatrix]
  change (Real.sqrt I₃ : ℂ)⁻¹ *
    ((Matrix.dftMatrix I₃)ᴴ *ᵥ ((Real.sqrt I₃ : ℂ) • (Matrix.dftMatrix I₃ *ᵥ fun s ↦ Z s a b))) t =
    Z t a b
  rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hsqrt_ne,
    Matrix.mulVec_mulVec, Matrix.dftMatrix_conjTranspose_mul_self, Matrix.one_mulVec]
@[simp, grind =] theorem fftComplexTensor_ifftComplexTensor {I₁ I₂ I₃ : ℕ}
    (W : ComplexTubalTensor I₁ I₂ I₃) : fftComplexTensor (ifftComplexTensor W) = W := by
  ext k a b; have : NeZero I₃ := ⟨(Fin.pos k).ne'⟩
  have hsqrt_ne : (Real.sqrt I₃ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Fin.pos k)))
  rw [fftComplexTensor_eq_sqrt_mul_dftMatrix]
  simp_rw [ifftComplexTensor_eq_inv_sqrt_mul_conjTranspose_dftMatrix]
  change (Real.sqrt I₃ : ℂ) *
    (Matrix.dftMatrix I₃ *ᵥ
      ((Real.sqrt I₃ : ℂ)⁻¹ • ((Matrix.dftMatrix I₃)ᴴ *ᵥ fun t ↦ W t a b))) k = W k a b
  rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hsqrt_ne,
    Matrix.mulVec_mulVec, dftMatrix_mul_conjTranspose_self, Matrix.one_mulVec]
@[simp] theorem reTensor_ifftComplexTensor_fftTensor {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃) :
    reTensor (ifftComplexTensor (fftTensor X)) = X := by
  rw [fftTensor_def, ifftComplexTensor_fftComplexTensor, reTensor_toComplexTensor]
theorem fftTensor_injective {I₁ I₂ I₃ : ℕ} :
    Function.Injective (fftTensor (I₁ := I₁) (I₂ := I₂) (I₃ := I₃)) :=
  Function.LeftInverse.injective (g := fun W ↦ reTensor (ifftComplexTensor W))
    reTensor_ifftComplexTensor_fftTensor

private lemma dftMatrix_apply_add_right {N : ℕ} [NeZero N] (k m d : Fin N) :
    Matrix.dftMatrix N k (m + d) =
      Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (d : ℂ) / (N : ℂ)) *
        Matrix.dftMatrix N k m := by
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [Matrix.dftMatrix_apply, Matrix.dftMatrix_apply, mul_left_comm, ← Complex.exp_add]
  congr 1
  by_cases hmd : (m : ℕ) + d < N
  · congr 1
    rw [show ((m + d : Fin N) : ℕ) = (m : ℕ) + d by rw [Fin.val_add, Nat.mod_eq_of_lt hmd],
      Nat.cast_add]; ring
  · have hm := m.isLt; have hd := d.isLt
    rw [show ((m + d : Fin N) : ℕ) = (m : ℕ) + d - N by
        rw [Fin.val_add, Nat.mod_eq_sub_mod (not_lt.mp hmd), Nat.mod_eq_of_lt (by omega)],
      Nat.cast_sub (not_lt.mp hmd), Nat.cast_add]
    have hsplit :
        -2 * Real.pi * Complex.I * (k : ℂ) * ((m : ℂ) + (d : ℂ) - (N : ℂ)) / (N : ℂ) =
          (-2 * Real.pi * Complex.I * (k : ℂ) * (d : ℂ) / (N : ℂ) +
            -2 * Real.pi * Complex.I * (k : ℂ) * (m : ℂ) / (N : ℂ)) +
            ((k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      field_simp [hNne]; push_cast; ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Kronecker DFT block-diagonalization of a block-circulant matrix via `Matrix.dftMatrix` and
`fftComplexTensor`. -/
theorem dftMatrix_kronecker_one_mul_blockCirculant_mul_conjTranspose {I₁ I₂ I₃ : ℕ} [NeZero I₃]
    (Z : ComplexTubalTensor I₁ I₂ I₃) :
    (Matrix.dftMatrix I₃ ⊗ₖ (1 : Matrix (Fin I₁) (Fin I₁) ℂ)) *
        Matrix.blockCirculant Z *
        ((Matrix.dftMatrix I₃)ᴴ ⊗ₖ (1 : Matrix (Fin I₂) (Fin I₂) ℂ)) =
      Matrix.blockDiagRect (fftComplexTensor Z) := by
  ext ⟨k, a⟩ ⟨l, c⟩
  rw [Matrix.mul_kronecker_one_apply, Matrix.blockDiagRect_apply]
  simp_rw [Matrix.kronecker_one_mul_apply, Matrix.blockCirculant_apply]
  have hreidx (m : Fin I₃) :
      ∑ j : Fin I₃, Matrix.dftMatrix I₃ k j * Z (j - m) a c =
        ∑ d : Fin I₃, Matrix.dftMatrix I₃ k (m + d) * Z d a c :=
    (Fintype.sum_equiv (Equiv.addLeft m) _ _ fun d ↦ by simp).symm
  simp_rw [hreidx, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner (d : Fin I₃) :
      ∑ m : Fin I₃, Matrix.dftMatrix I₃ k (m + d) * Z d a c * (Matrix.dftMatrix I₃)ᴴ m l =
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (d : ℂ) / (I₃ : ℂ)) * Z d a c *
          (Matrix.dftMatrix I₃ * (Matrix.dftMatrix I₃)ᴴ) k l := by
    rw [Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [dftMatrix_apply_add_right]; ring
  simp_rw [hinner, dftMatrix_mul_conjTranspose_self I₃, Matrix.one_apply]
  split_ifs with hkl
  · simp [fftComplexTensor_apply]
  · simp

/-- Convolution theorem: `fftTensor` turns `tProd` into slicewise matrix multiplication. -/
@[simp] theorem fftTensor_tProd {I₁ I₂ I₄ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃)
    (Y : TubalTensor I₂ I₄ I₃) (k : Fin I₃) :
    fftTensor (tProd X Y) k = fftTensor X k * fftTensor Y k := by
  have : NeZero I₃ := ⟨(Fin.pos k).ne'⟩
  have hcirc : Matrix.blockCirculant (toComplexTensor (tProd X Y)) =
      Matrix.blockCirculant (toComplexTensor X) * Matrix.blockCirculant (toComplexTensor Y) := by
    have hmap := congrArg (Matrix.map · Complex.ofReal) (circTensor_tProd X Y)
    rw [circTensor_def, circTensor_def, circTensor_def, Matrix.map_blockCirculant] at hmap
    rw [show (fun m ↦ (tProd X Y m).map Complex.ofReal) = toComplexTensor (tProd X Y) from rfl]
      at hmap
    rw [hmap]; ext ⟨r, a⟩ ⟨c, b⟩; simp [Matrix.mul_apply, Fintype.sum_prod_type]
  have hmid :
      ((Matrix.dftMatrix I₃)ᴴ ⊗ₖ (1 : Matrix (Fin I₂) (Fin I₂) ℂ)) *
        (Matrix.dftMatrix I₃ ⊗ₖ (1 : Matrix (Fin I₂) (Fin I₂) ℂ)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.dftMatrix_conjTranspose_mul_self I₃, Matrix.one_mul,
      Matrix.one_kronecker_one]
  have hdiag : Matrix.blockDiagRect (fftTensor (tProd X Y)) =
      Matrix.blockDiagRect (fun m ↦ fftTensor X m * fftTensor Y m) := by
    rw [fftTensor_def, ← dftMatrix_kronecker_one_mul_blockCirculant_mul_conjTranspose, hcirc,
      ← Matrix.blockDiagRect_mul]
    calc
      (Matrix.dftMatrix I₃ ⊗ₖ (1 : Matrix (Fin I₁) (Fin I₁) ℂ)) *
          (Matrix.blockCirculant (toComplexTensor X) *
            Matrix.blockCirculant (toComplexTensor Y)) *
          ((Matrix.dftMatrix I₃)ᴴ ⊗ₖ (1 : Matrix (Fin I₄) (Fin I₄) ℂ)) =
        ((Matrix.dftMatrix I₃ ⊗ₖ (1 : Matrix (Fin I₁) (Fin I₁) ℂ)) *
          Matrix.blockCirculant (toComplexTensor X) *
          ((Matrix.dftMatrix I₃)ᴴ ⊗ₖ (1 : Matrix (Fin I₂) (Fin I₂) ℂ))) *
        ((Matrix.dftMatrix I₃ ⊗ₖ (1 : Matrix (Fin I₂) (Fin I₂) ℂ)) *
          Matrix.blockCirculant (toComplexTensor Y) *
          ((Matrix.dftMatrix I₃)ᴴ ⊗ₖ (1 : Matrix (Fin I₄) (Fin I₄) ℂ))) := by
        simp only [Matrix.mul_assoc]; congr 2
        rw [← Matrix.mul_assoc ((Matrix.dftMatrix I₃)ᴴ ⊗ₖ _), hmid, Matrix.one_mul]
      _ = Matrix.blockDiagRect (fftTensor X) * Matrix.blockDiagRect (fftTensor Y) := by
        rw [fftTensor_def, fftTensor_def,
          dftMatrix_kronecker_one_mul_blockCirculant_mul_conjTranspose,
          dftMatrix_kronecker_one_mul_blockCirculant_mul_conjTranspose]
  ext a b; simpa [Matrix.blockDiagRect_apply] using congrFun (congrFun hdiag (k, a)) (k, b)

/-- Fourier-domain t-product `\mathrm{re}(\mathrm{ifft}(\widehat{X}\,\widehat{Y}))`. -/
noncomputable def tProdFFT {I₁ I₂ I₄ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃)
    (Y : TubalTensor I₂ I₄ I₃) : TubalTensor I₁ I₄ I₃ :=
  reTensor (ifftComplexTensor (fun k ↦ fftTensor X k * fftTensor Y k))
theorem tProdFFT_def {I₁ I₂ I₄ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃) (Y : TubalTensor I₂ I₄ I₃) :
    tProdFFT X Y = reTensor (ifftComplexTensor (fun k ↦ fftTensor X k * fftTensor Y k)) := rfl

theorem ifftComplexTensor_fftTensor_mul {I₁ I₂ I₄ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃)
    (Y : TubalTensor I₂ I₄ I₃) :
    ifftComplexTensor (fun k ↦ fftTensor X k * fftTensor Y k) = toComplexTensor (tProd X Y) := by
  rw [show (fun k ↦ fftTensor X k * fftTensor Y k) = fftTensor (tProd X Y) from
    funext fun k ↦ (fftTensor_tProd X Y k).symm,
    fftTensor_def, ifftComplexTensor_fftComplexTensor]

@[simp] theorem tProdFFT_eq_tProd {I₁ I₂ I₄ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃)
    (Y : TubalTensor I₂ I₄ I₃) : tProdFFT X Y = tProd X Y := by
  rw [tProdFFT_def, ifftComplexTensor_fftTensor_mul, reTensor_toComplexTensor]

theorem sum_frobenius_norm_sq_fftComplexTensor {I₁ I₂ I₃ : ℕ}
    (Z : ComplexTubalTensor I₁ I₂ I₃) :
    ∑ k : Fin I₃, ‖fftComplexTensor Z k‖ ^ 2 = (I₃ : ℝ) * ∑ t : Fin I₃, ‖Z t‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos I₃ with rfl | hI₃
  · simp
  · have : NeZero I₃ := ⟨hI₃.ne'⟩
    let M : Matrix (Fin I₃) (Fin I₁ × Fin I₂) ℂ := Matrix.of fun t p ↦ Z t p.1 p.2
    let F : Matrix (Fin I₃) (Fin I₁ × Fin I₂) ℂ :=
      Matrix.of fun k p ↦ fftComplexTensor Z k p.1 p.2
    have hFM : F = (Real.sqrt I₃ : ℂ) • (Matrix.dftMatrix I₃ * M) := by
      ext k ⟨a, b⟩
      rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
      exact fftComplexTensor_eq_sqrt_mul_dftMatrix Z k a b
    have hM_norm : ‖M‖ ^ 2 = ∑ t : Fin I₃, ‖Z t‖ ^ 2 := by
      simp [M, Matrix.frobenius_norm_sq_eq_sum_normSq, Fintype.sum_prod_type]
    have hF_norm : ‖F‖ ^ 2 = ∑ k : Fin I₃, ‖fftComplexTensor Z k‖ ^ 2 := by
      simp [F, Matrix.frobenius_norm_sq_eq_sum_normSq, Fintype.sum_prod_type]
    have hunit : ‖Matrix.dftMatrix I₃ * M‖ ^ 2 = ‖M‖ ^ 2 := by
      have htr (A : Matrix (Fin I₃) (Fin I₁ × Fin I₂) ℂ) :
          ((‖A‖ ^ 2 : ℝ) : ℂ) = (Aᴴ * A).trace := by
        rw [← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq_to_K]
        push_cast; rfl
      apply Complex.ofReal_injective
      rw [htr, htr, Matrix.conjTranspose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc (Matrix.dftMatrix I₃)ᴴ, Matrix.dftMatrix_conjTranspose_mul_self I₃,
        Matrix.one_mul]
    rw [← hF_norm, ← hM_norm, hFM, norm_smul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg I₃), Real.sq_sqrt (Nat.cast_nonneg I₃), hunit]

/-- Parseval identity `\sum_{k=0}^{I_3 - 1} \|\widehat{X}_k\|_F^2 = I_3 \|X\|_F^2` for real
third-order tensors. -/
theorem sum_frobenius_norm_sq_fftTensor {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃) :
    ∑ k : Fin I₃, ‖fftTensor X k‖ ^ 2 = (I₃ : ℝ) * tubalFrobNorm X ^ 2 := by
  rw [fftTensor_def, sum_frobenius_norm_sq_fftComplexTensor, tubalFrobNorm_sq,
    tubalInner_eq_sum_slices]
  congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
    simp [Complex.normSq_ofReal]

private lemma conj_exp_neg_two_pi_I_fin {N : ℕ} (k t : Fin N) :
    starRingEnd ℂ (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ) / (N : ℂ))) =
      Complex.exp (-2 * Real.pi * Complex.I * ((-k : Fin N) : ℂ) * (t : ℂ) / (N : ℂ)) := by
  have hNpos : 0 < N := Fin.pos k
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  rw [← Complex.exp_conj, show starRingEnd ℂ
      (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ) / (N : ℂ)) =
      2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ) / (N : ℂ) by
    simp [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]]
  by_cases hk : (k : ℕ) = 0
  · have hneg : ((-k : Fin N) : ℕ) = 0 := by rw [Fin.val_neg' k, hk, Nat.sub_zero, Nat.mod_self]
    rw [hneg, hk]; simp
  · have hneg : ((-k : Fin N) : ℕ) = N - k := by
      rw [Fin.val_neg' k, Nat.mod_eq_of_lt (by omega)]
    rw [hneg, Nat.cast_sub k.isLt.le,
      show -2 * Real.pi * Complex.I * ((N : ℂ) - (k : ℂ)) * (t : ℂ) / (N : ℂ) =
        2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ) / (N : ℂ) +
          ((-(t : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hNne]; push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Conjugate-symmetry predicate `W(-k) = \overline{W(k)}` for complex frequency slices. -/
def IsConjSymmetric {I₁ I₂ I₃ : ℕ} (W : ComplexTubalTensor I₁ I₂ I₃) : Prop :=
  ∀ k : Fin I₃, W (-k) = (W k).map (starRingEnd ℂ)
theorem isConjSymmetric_def {I₁ I₂ I₃ : ℕ} (W : ComplexTubalTensor I₁ I₂ I₃) :
    IsConjSymmetric W ↔ ∀ k : Fin I₃, W (-k) = (W k).map (starRingEnd ℂ) := Iff.rfl

/-- Every real third-order tensor has a conjugate-symmetric mode-3 DFT
`\widehat{X}(-k) = \mathrm{conj}(\widehat{X}(k))`. -/
theorem fftTensor_neg {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃) (k : Fin I₃) :
    fftTensor X (-k) = (fftTensor X k).map (starRingEnd ℂ) := by
  ext a b; rw [Matrix.map_apply, fftTensor_apply, fftTensor_apply, map_sum]
  exact Finset.sum_congr rfl fun t _ ↦ by
    rw [map_mul, Complex.conj_ofReal, conj_exp_neg_two_pi_I_fin]

theorem isConjSymmetric_fftTensor {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃) :
    IsConjSymmetric (fftTensor X) := fftTensor_neg X

theorem toComplexTensor_reTensor_ifftComplexTensor_of_isConjSymmetric {I₁ I₂ I₃ : ℕ}
    {W : ComplexTubalTensor I₁ I₂ I₃} (hW : IsConjSymmetric W) :
    toComplexTensor (reTensor (ifftComplexTensor W)) = ifftComplexTensor W := by
  ext t a b
  have hconj : starRingEnd ℂ (ifftComplexTensor W t a b) = ifftComplexTensor W t a b := by
    have : NeZero I₃ := ⟨(Fin.pos t).ne'⟩
    rw [ifftComplexTensor_eq_inv_sqrt_mul_conjTranspose_dftMatrix, ← Matrix.posDFTMatrix_def,
      Matrix.mulVec, dotProduct, map_mul, map_inv₀, Complex.conj_ofReal, map_sum]
    congr 1
    refine (Fintype.sum_equiv (Equiv.neg (Fin I₃)) _ _ fun k ↦ ?_).symm
    simp only [Equiv.neg_apply, map_mul]
    have hsymm (u v : Fin I₃) : Matrix.posDFTMatrix I₃ u v = Matrix.posDFTMatrix I₃ v u := by
      simpa using congrFun (congrFun (Matrix.transpose_posDFTMatrix I₃) v) u
    have hpos : starRingEnd ℂ (Matrix.posDFTMatrix I₃ t (-k)) = Matrix.posDFTMatrix I₃ t k := by
      rw [hsymm t (-k), ← RCLike.star_def, Matrix.star_posDFTMatrix_apply, neg_neg, hsymm k t]
    have hw : starRingEnd ℂ (W (-k) a b) = W k a b := by
      rw [hW k, Matrix.map_apply, RingHomCompTriple.comp_apply, RingHom.id_apply]
    rw [hpos, hw]
  exact Complex.ext rfl (by simpa using (Complex.conj_eq_iff_im.mp hconj).symm)

theorem fftTensor_reTensor_ifftComplexTensor_of_isConjSymmetric {I₁ I₂ I₃ : ℕ}
    {W : ComplexTubalTensor I₁ I₂ I₃} (hW : IsConjSymmetric W) :
    fftTensor (reTensor (ifftComplexTensor W)) = W := by
  rw [fftTensor_def, toComplexTensor_reTensor_ifftComplexTensor_of_isConjSymmetric hW,
    fftComplexTensor_ifftComplexTensor]

/-- Number of non-redundant half-spectrum frequency slices `\lceil (I_3 + 1) / 2 \rceil =
\lfloor (I_3 + 2) / 2 \rfloor`. -/
def halfSpectrumCount (I₃ : ℕ) : ℕ := (I₃ + 2) / 2
theorem halfSpectrumCount_def (I₃ : ℕ) : halfSpectrumCount I₃ = (I₃ + 2) / 2 := rfl
@[simp] theorem natCeil_add_one_div_two (I₃ : ℕ) :
    ⌈((I₃ : ℝ) + 1) / 2⌉₊ = halfSpectrumCount I₃ := by
  rw [halfSpectrumCount_def]; rcases Nat.even_or_odd' I₃ with ⟨m, rfl | rfl⟩
  · rw [show (2 * m + 2) / 2 = m + 1 by omega]
    exact (Nat.ceil_eq_iff (by omega)).mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  · rw [show (2 * m + 1 + 2) / 2 = m + 1 by omega]
    exact (Nat.ceil_eq_iff (by omega)).mpr ⟨by push_cast; linarith, by push_cast; linarith⟩

/-- Mirror index `I_3 - k` for `k \ge \lceil (I_3 + 1) / 2 \rceil` lies in the lower half. -/
theorem sub_lt_halfSpectrumCount {I₃ : ℕ} {k : Fin I₃} (hk : halfSpectrumCount I₃ ≤ (k : ℕ)) :
    I₃ - (k : ℕ) < halfSpectrumCount I₃ ∧ ((-k : Fin I₃) : ℕ) = I₃ - (k : ℕ) := by
  have hk_lt := k.isLt; rw [halfSpectrumCount_def] at hk ⊢
  exact ⟨by omega, by rw [Fin.val_neg' k, Nat.mod_eq_of_lt (by omega)]⟩

/-- Upper-half frequency product recovery from conjugate symmetry of the mirror slice `I_3 - k`. -/
theorem fftTensor_mul_eq_conj_sub {I₁ I₂ I₄ I₃ : ℕ}
    (X : TubalTensor I₁ I₂ I₃) (Y : TubalTensor I₂ I₄ I₃)
    {k : Fin I₃} (hk : halfSpectrumCount I₃ ≤ (k : ℕ)) :
    fftTensor X k * fftTensor Y k =
      (fftTensor X ⟨I₃ - k, by have := k.isLt; have := sub_lt_halfSpectrumCount hk; omega⟩ *
        fftTensor Y ⟨I₃ - k, by have := k.isLt; have := sub_lt_halfSpectrumCount hk; omega⟩).map
          (starRingEnd ℂ) := by
  have : NeZero I₃ := ⟨(Fin.pos k).ne'⟩
  let k' : Fin I₃ := ⟨I₃ - k, by have := k.isLt; have := sub_lt_halfSpectrumCount hk; omega⟩
  have hk' : -k' = k := by
    have hneg : -k = k' := Fin.ext (sub_lt_halfSpectrumCount hk).2; rw [← hneg, neg_neg]
  conv_lhs => rw [← hk']
  rw [fftTensor_neg X k', fftTensor_neg Y k']
  ext r s; simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]; rfl

/-- Extend a complex slice family from `k < halfSpectrumCount I₃` to all `k : Fin I₃`. -/
def halfSpectrumExtend {I₁ I₂ I₃ : ℕ} (F : Fin I₃ → Matrix (Fin I₁) (Fin I₂) ℂ) :
    ComplexTubalTensor I₁ I₂ I₃ :=
  fun k ↦ if hk : (k : ℕ) < halfSpectrumCount I₃ then F k
    else (F ⟨I₃ - k, by have := k.isLt; rw [halfSpectrumCount_def] at hk; omega⟩).map
      (starRingEnd ℂ)

/-- Half-spectrum Fourier t-product computing matrix products for `k < \lceil (I_3+1)/2 \rceil`. -/
noncomputable def tProdHalfSpectrum {I₁ I₂ I₄ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃)
    (Y : TubalTensor I₂ I₄ I₃) : TubalTensor I₁ I₄ I₃ :=
  reTensor (ifftComplexTensor (halfSpectrumExtend fun k ↦ fftTensor X k * fftTensor Y k))
@[simp] theorem tProdHalfSpectrum_eq_tProd {I₁ I₂ I₄ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃)
    (Y : TubalTensor I₂ I₄ I₃) : tProdHalfSpectrum X Y = tProd X Y := by
  have hext : halfSpectrumExtend (fun k ↦ fftTensor X k * fftTensor Y k) =
      fun k ↦ fftTensor X k * fftTensor Y k := by
    ext k a b; simp only [halfSpectrumExtend]; split_ifs with hk
    · rfl
    · rw [← fftTensor_mul_eq_conj_sub X Y (not_lt.mp hk)]
  rw [tProdHalfSpectrum, hext, ← tProdFFT_def, tProdFFT_eq_tProd]

/-! ### 5. Transpose, identity, orthogonal, f-diagonal, and random tensors -/

/-- Transpose `X^T \in \mathbb{R}^{I_2 \times I_1 \times I_3}` transposing every frontal slice and
reversing slices `1, \dots, I_3 - 1` (`k \mapsto (X(-k))^{\mathsf{T}}`). -/
def transposeTensor {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃) : TubalTensor I₂ I₁ I₃ :=
  fun k ↦ (X (-k))ᵀ
theorem transposeTensor_def {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃) :
    transposeTensor X = fun k ↦ (X (-k))ᵀ := rfl
@[simp, grind =] theorem transposeTensor_apply {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃)
    (k : Fin I₃) (j : Fin I₂) (i : Fin I₁) : transposeTensor X k j i = X (-k) i j := rfl
@[simp] theorem transposeTensor_zero {I₁ I₂ I₃ : ℕ} :
    transposeTensor (0 : TubalTensor I₁ I₂ I₃) = 0 := by ext; rfl
@[simp] theorem transposeTensor_zero_slice {I₁ I₂ I₃ : ℕ} [NeZero I₃] (X : TubalTensor I₁ I₂ I₃) :
    transposeTensor X 0 = (X 0)ᵀ := by simp [transposeTensor]

theorem transposeTensor_pos_slice {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃)
    {k : Fin I₃} (hk : 0 < (k : ℕ)) :
    transposeTensor X k = (X ⟨I₃ - k, by have := k.isLt; omega⟩)ᵀ := by
  have : NeZero I₃ := ⟨(Fin.pos k).ne'⟩
  have hneg : (-k : Fin I₃) = ⟨I₃ - k, by have := k.isLt; omega⟩ :=
    Fin.ext (by rw [Fin.val_neg' k, Nat.mod_eq_of_lt (by have := k.isLt; omega)])
  ext j i; simp [hneg]
@[simp] theorem circTensor_transposeTensor {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃) :
    circTensor (transposeTensor X) = (circTensor X)ᵀ := (Matrix.transpose_blockCirculant X).symm
@[simp, grind =] theorem transposeTensor_transposeTensor {I₁ I₂ I₃ : ℕ}
    (X : TubalTensor I₁ I₂ I₃) : transposeTensor (transposeTensor X) = X := by
  ext k i j; have : NeZero I₃ := ⟨(Fin.pos k).ne'⟩; simp [transposeTensor]
@[simp] theorem transposeTensor_tProd {I₁ I₂ I₄ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃)
    (Y : TubalTensor I₂ I₄ I₃) :
    transposeTensor (tProd X Y) = tProd (transposeTensor Y) (transposeTensor X) := by
  rcases Nat.eq_zero_or_pos I₃ with rfl | hI₃
  · ext k; exact k.elim0
  · have : NeZero I₃ := ⟨hI₃.ne'⟩
    refine Matrix.blockCirculant_injective ?_
    change circTensor (transposeTensor (tProd X Y)) =
      circTensor (tProd (transposeTensor Y) (transposeTensor X))
    rw [circTensor_transposeTensor, circTensor_tProd, Matrix.transpose_mul, circTensor_tProd,
      circTensor_transposeTensor, circTensor_transposeTensor]
@[simp] theorem fftTensor_transposeTensor {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃) (k : Fin I₃) :
    fftTensor (transposeTensor X) k = (fftTensor X k)ᴴ := by
  have : NeZero I₃ := ⟨(Fin.pos k).ne'⟩; ext j i
  rw [Matrix.conjTranspose_apply, RCLike.star_def, fftTensor_apply, fftTensor_apply, map_sum]
  refine (Fintype.sum_equiv (Equiv.neg (Fin I₃)) _ _ fun t ↦ ?_).symm
  simp only [Equiv.neg_apply, transposeTensor_apply, neg_neg, map_mul, Complex.conj_ofReal]
  congr 1; simpa only [mul_right_comm _ (t : ℂ) (k : ℂ),
    mul_right_comm _ ((-t : Fin I₃) : ℂ) (k : ℂ)] using conj_exp_neg_two_pi_I_fin t k
@[simp] theorem tubalInner_transposeTensor {I₁ I₂ I₃ : ℕ} (X Y : TubalTensor I₁ I₂ I₃) :
    tubalInner (transposeTensor X) (transposeTensor Y) = tubalInner X Y := by
  rcases Nat.eq_zero_or_pos I₃ with rfl | hI₃
  · simp [tubalInner_def]
  · have : NeZero I₃ := ⟨hI₃.ne'⟩; rw [tubalInner_eq_sum_slices, tubalInner_eq_sum_slices]
    refine Fintype.sum_equiv (Equiv.neg (Fin I₃)) _ _ fun k ↦ ?_
    simp only [Equiv.neg_apply, transposeTensor_apply]; exact Finset.sum_comm
@[simp] theorem tubalFrobNorm_transposeTensor {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃) :
    tubalFrobNorm (transposeTensor X) = tubalFrobNorm X := by simp [tubalFrobNorm_def]
@[simp] theorem transposeTensor_concatMode2 {I₁ I₂ J₂ I₃ : ℕ}
    (A : TubalTensor I₁ I₂ I₃) (B : TubalTensor I₁ J₂ I₃) :
    transposeTensor (concatMode2 A B) = concatMode1 (transposeTensor A) (transposeTensor B) := by
  ext k j i; rcases lt_or_ge (j : ℕ) I₂ with hj | hj
  · simp [concatMode1_apply_of_lt _ _ _ hj, concatMode2_apply_of_lt _ _ _ _ hj]
  · simp [concatMode1_apply_of_ge _ _ _ hj, concatMode2_apply_of_ge _ _ _ _ hj]
@[simp] theorem transposeTensor_concatMode1 {I₁ J₁ I₂ I₃ : ℕ}
    (A : TubalTensor I₁ I₂ I₃) (B : TubalTensor J₁ I₂ I₃) :
    transposeTensor (concatMode1 A B) = concatMode2 (transposeTensor A) (transposeTensor B) := by
  ext k j i; rcases lt_or_ge (i : ℕ) I₁ with hi | hi
  · simp [concatMode2_apply_of_lt _ _ _ _ hi, concatMode1_apply_of_lt _ _ _ hi]
  · simp [concatMode2_apply_of_ge _ _ _ _ hi, concatMode1_apply_of_ge _ _ _ hi]
@[simp] theorem transposeTensor_concatBlocksMode2 {I₁ s b I₃ : ℕ}
    (Q : Fin s → TubalTensor I₁ b I₃) : transposeTensor (concatBlocksMode2 Q) =
      concatBlocksMode1 (fun r ↦ transposeTensor (Q r)) := by ext k j i; rfl
@[simp] theorem transposeTensor_concatBlocksMode1 {s b I₂ I₃ : ℕ}
    (B : Fin s → TubalTensor b I₂ I₃) : transposeTensor (concatBlocksMode1 B) =
      concatBlocksMode2 (fun r ↦ transposeTensor (B r)) := by ext k j i; rfl

/-- Identity tensor `I \in \mathbb{R}^{I_1 \times I_1 \times I_3}` with `I_0 = I_{I_1}` and
`I_k = 0` for `k \ne 0`. -/
def idTensor (I₁ I₃ : ℕ) : TubalTensor I₁ I₁ I₃ := fun k : Fin I₃ ↦ if (k : ℕ) = 0 then 1 else 0
theorem idTensor_def (I₁ I₃ : ℕ) :
    idTensor I₁ I₃ = fun k : Fin I₃ ↦ if (k : ℕ) = 0 then 1 else 0 := rfl
@[simp, grind =] theorem idTensor_slice (I₁ I₃ : ℕ) (k : Fin I₃) :
    idTensor I₁ I₃ k = if (k : ℕ) = 0 then 1 else 0 := rfl
theorem idTensor_eq_pi_single (I₁ I₃ : ℕ) [NeZero I₃] :
    idTensor I₁ I₃ = Pi.single (0 : Fin I₃) (1 : Matrix (Fin I₁) (Fin I₁) ℝ) := by
  ext k i j; by_cases hk : k = 0; · subst hk; simp
  · simp [hk, show (k : ℕ) ≠ 0 from fun h ↦ hk (Fin.ext h)]
@[simp] theorem circTensor_idTensor (I₁ I₃ : ℕ) [NeZero I₃] : circTensor (idTensor I₁ I₃) = 1 := by
  rw [circTensor_def, idTensor_eq_pi_single, Matrix.blockCirculant_one]
@[simp, grind =] theorem idTensor_tProd {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃) :
    tProd (idTensor I₁ I₃) X = X := by
  rcases Nat.eq_zero_or_pos I₃ with rfl | hI₃; · ext k; exact k.elim0
  · have : NeZero I₃ := ⟨hI₃.ne'⟩
    rw [tProd_def, circTensor_idTensor, Matrix.one_mul, foldTensor_unfoldTensor]
@[simp, grind =] theorem tProd_idTensor {I₁ I₂ I₃ : ℕ} (X : TubalTensor I₁ I₂ I₃) :
    tProd X (idTensor I₂ I₃) = X := by
  rcases Nat.eq_zero_or_pos I₃ with rfl | hI₃; · ext k; exact k.elim0
  · have : NeZero I₃ := ⟨hI₃.ne'⟩; refine Matrix.blockCirculant_injective ?_
    change circTensor (tProd X (idTensor I₂ I₃)) = circTensor X
    rw [circTensor_tProd, circTensor_idTensor, Matrix.mul_one]
@[simp] theorem transposeTensor_idTensor (I₁ I₃ : ℕ) :
    transposeTensor (idTensor I₁ I₃) = idTensor I₁ I₃ := by
  ext k i j; have : NeZero I₃ := ⟨(Fin.pos k).ne'⟩; by_cases hk : (k : ℕ) = 0
  · have h0 : k = 0 := Fin.ext hk; subst h0; simp [Matrix.one_apply, eq_comm]
  · have hneg : ((-k : Fin I₃) : ℕ) ≠ 0 := by
      rw [Fin.val_neg' k, Nat.mod_eq_of_lt (by have := k.isLt; omega)]; omega
    simp [hk, hneg]
@[simp] theorem fftTensor_idTensor (I₁ : ℕ) {I₃ : ℕ} (k : Fin I₃) :
    fftTensor (idTensor I₁ I₃) k = 1 := by
  have : NeZero I₃ := ⟨(Fin.pos k).ne'⟩; ext i j; rw [fftTensor_apply, Finset.sum_eq_single 0]
  · simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero, one_mul,
      idTensor_slice, ↓reduceIte, Matrix.one_apply]; split_ifs <;> simp
  · intro t _ ht; simp [show (t : ℕ) ≠ 0 from fun h ↦ ht (Fin.ext h)]
  · exact fun hm ↦ absurd (Finset.mem_univ 0) hm

/-- Iterated t-product power `A^{* n}` of a square third-order tensor. -/
def tProdPow {I₁ I₃ : ℕ} (A : TubalTensor I₁ I₁ I₃) : ℕ → TubalTensor I₁ I₁ I₃
  | 0 => idTensor I₁ I₃
  | n + 1 => tProd (tProdPow A n) A
@[simp, grind =] theorem tProdPow_zero {I₁ I₃ : ℕ} (A : TubalTensor I₁ I₁ I₃) :
    tProdPow A 0 = idTensor I₁ I₃ := rfl
@[simp, grind =] theorem tProdPow_succ {I₁ I₃ : ℕ} (A : TubalTensor I₁ I₁ I₃) (n : ℕ) :
    tProdPow A (n + 1) = tProd (tProdPow A n) A := rfl
/-- First t-product power of `A` equals `A`. -/
theorem tProdPow_one {I₁ I₃ : ℕ} (A : TubalTensor I₁ I₁ I₃) :
    tProdPow A 1 = A := idTensor_tProd A
@[simp] theorem fftTensor_tProdPow {I₁ I₃ : ℕ} (A : TubalTensor I₁ I₁ I₃) (n : ℕ) (k : Fin I₃) :
    fftTensor (tProdPow A n) k = (fftTensor A k) ^ n := by
  induction n with
  | zero => simp [pow_zero]
  | succ _ ih => rw [tProdPow_succ, fftTensor_tProd, ih, pow_succ]

/-- Orthogonal square tensor `Q \in \mathbb{R}^{I_1 \times I_1 \times I_3}` satisfying
`Q^T * Q = Q * Q^T = I`. -/
def IsOrthogonalTensor {I₁ I₃ : ℕ} (Q : TubalTensor I₁ I₁ I₃) : Prop :=
  tProd (transposeTensor Q) Q = idTensor I₁ I₃ ∧ tProd Q (transposeTensor Q) = idTensor I₁ I₃
theorem isOrthogonalTensor_def {I₁ I₃ : ℕ} (Q : TubalTensor I₁ I₁ I₃) : IsOrthogonalTensor Q ↔
    tProd (transposeTensor Q) Q = idTensor I₁ I₃ ∧
      tProd Q (transposeTensor Q) = idTensor I₁ I₃ := Iff.rfl
@[simp, grind =] theorem isOrthogonalTensor_iff {I₁ I₃ : ℕ} {Q : TubalTensor I₁ I₁ I₃} :
    IsOrthogonalTensor Q ↔ tProd (transposeTensor Q) Q = idTensor I₁ I₃ ∧
      tProd Q (transposeTensor Q) = idTensor I₁ I₃ := Iff.rfl

/-- Rectangular column-orthogonal (subunitary) tensor `Q \in \mathbb{R}^{I_1 \times R \times I_3}`
satisfying `Q^T * Q = I_R`. -/
def IsPartiallyOrthogonalTensor {I₁ R I₃ : ℕ} (Q : TubalTensor I₁ R I₃) : Prop :=
  tProd (transposeTensor Q) Q = idTensor R I₃
theorem isPartiallyOrthogonalTensor_def {I₁ R I₃ : ℕ} (Q : TubalTensor I₁ R I₃) :
    IsPartiallyOrthogonalTensor Q ↔ tProd (transposeTensor Q) Q = idTensor R I₃ := Iff.rfl
@[simp, grind =] theorem isPartiallyOrthogonalTensor_iff {I₁ R I₃ : ℕ}
    {Q : TubalTensor I₁ R I₃} :
    IsPartiallyOrthogonalTensor Q ↔ tProd (transposeTensor Q) Q = idTensor R I₃ := Iff.rfl
/-- Mode-2 dimension casting preserves partial orthogonality. -/
theorem isPartiallyOrthogonalTensor_castMode2 {I₁ M N I₃ : ℕ} (h : M = N)
    (Q : TubalTensor I₁ M I₃) :
    IsPartiallyOrthogonalTensor (castMode2 h Q) ↔ IsPartiallyOrthogonalTensor Q := by subst h; rfl

theorem isOrthogonalTensor_iff_isPartiallyOrthogonalTensor {I₁ I₃ : ℕ}
    {Q : TubalTensor I₁ I₁ I₃} : IsOrthogonalTensor Q ↔ IsPartiallyOrthogonalTensor Q := by
  refine ⟨And.left, fun h ↦ ⟨h, ?_⟩⟩
  rcases Nat.eq_zero_or_pos I₃ with rfl | hI₃; · ext k; exact k.elim0
  · have : NeZero I₃ := ⟨hI₃.ne'⟩
    have hcirc : (circTensor Q)ᵀ * circTensor Q = 1 := by
      simpa [circTensor_tProd, circTensor_transposeTensor] using congrArg circTensor h
    refine Matrix.blockCirculant_injective ?_
    change circTensor (tProd Q (transposeTensor Q)) = circTensor (idTensor I₁ I₃)
    rw [circTensor_tProd, circTensor_transposeTensor, circTensor_idTensor]
    exact mul_eq_one_comm.mp hcirc
theorem isPartiallyOrthogonalTensor_iff_fftTensor {I₁ R I₃ : ℕ} {Q : TubalTensor I₁ R I₃} :
    IsPartiallyOrthogonalTensor Q ↔ ∀ k : Fin I₃, (fftTensor Q k)ᴴ * fftTensor Q k = 1 := by
  rw [isPartiallyOrthogonalTensor_iff, ← fftTensor_injective.eq_iff, funext_iff]
  simp [fftTensor_tProd]
theorem isOrthogonalTensor_iff_fftTensor_mem_unitaryGroup {I₁ I₃ : ℕ}
    {Q : TubalTensor I₁ I₁ I₃} :
    IsOrthogonalTensor Q ↔ ∀ k : Fin I₃, fftTensor Q k ∈ Matrix.unitaryGroup (Fin I₁) ℂ := by
  rw [isOrthogonalTensor_iff_isPartiallyOrthogonalTensor, isPartiallyOrthogonalTensor_iff_fftTensor]
  exact forall_congr' fun _ ↦ (Matrix.mem_unitaryGroup_iff').symm
theorem isOrthogonalTensor_idTensor (I₁ I₃ : ℕ) : IsOrthogonalTensor (idTensor I₁ I₃) := by
  simp [IsOrthogonalTensor]
theorem isPartiallyOrthogonalTensor_idTensor (I₁ I₃ : ℕ) :
    IsPartiallyOrthogonalTensor (idTensor I₁ I₃) := by simp [IsPartiallyOrthogonalTensor]
theorem IsOrthogonalTensor.transposeTensor {I₁ I₃ : ℕ} {Q : TubalTensor I₁ I₁ I₃}
    (hQ : IsOrthogonalTensor Q) : IsOrthogonalTensor (transposeTensor Q) :=
  ⟨by simpa using hQ.2, by simpa using hQ.1⟩
theorem IsPartiallyOrthogonalTensor.tProd {I₁ R₁ R₂ I₃ : ℕ}
    {Q₁ : TubalTensor I₁ R₁ I₃} {Q₂ : TubalTensor R₁ R₂ I₃}
    (hQ₁ : IsPartiallyOrthogonalTensor Q₁) (hQ₂ : IsPartiallyOrthogonalTensor Q₂) :
    IsPartiallyOrthogonalTensor (tProd Q₁ Q₂) := by
  rw [IsPartiallyOrthogonalTensor, transposeTensor_tProd, tProd_assoc,
    ← tProd_assoc (transposeTensor Q₁), hQ₁, idTensor_tProd, hQ₂]
theorem IsOrthogonalTensor.tProd {I₁ I₃ : ℕ} {Q₁ Q₂ : TubalTensor I₁ I₁ I₃}
    (hQ₁ : IsOrthogonalTensor Q₁) (hQ₂ : IsOrthogonalTensor Q₂) :
    IsOrthogonalTensor (tProd Q₁ Q₂) :=
  isOrthogonalTensor_iff_isPartiallyOrthogonalTensor.mpr <|
    (isOrthogonalTensor_iff_isPartiallyOrthogonalTensor.mp hQ₁).tProd
      (isOrthogonalTensor_iff_isPartiallyOrthogonalTensor.mp hQ₂)

theorem isPartiallyOrthogonalTensor_concatMode2 {I₁ R₁ R₂ I₃ : ℕ}
    {Q₁ : TubalTensor I₁ R₁ I₃} {Q₂ : TubalTensor I₁ R₂ I₃}
    (hQ₁ : IsPartiallyOrthogonalTensor Q₁) (hQ₂ : IsPartiallyOrthogonalTensor Q₂)
    (horth : tProd (transposeTensor Q₁) Q₂ = 0) :
    IsPartiallyOrthogonalTensor (concatMode2 Q₁ Q₂) := by
  have horth' : tProd (transposeTensor Q₂) Q₁ = 0 := by
    simpa [transposeTensor_tProd] using congrArg transposeTensor horth
  rw [IsPartiallyOrthogonalTensor, transposeTensor_concatMode2, tProd_concatMode1_left,
    tProd_concatMode2_right, tProd_concatMode2_right, hQ₁, hQ₂, horth, horth']
  ext k i j
  rcases lt_or_ge (i : ℕ) R₁ with hi | hi <;> rcases lt_or_ge (j : ℕ) R₁ with hj | hj
  · rw [concatMode1_apply_of_lt _ _ _ hi, concatMode2_apply_of_lt _ _ _ _ hj]
    by_cases hk : (k : ℕ) = 0 <;> simp [idTensor_slice, hk, Matrix.one_apply, Fin.ext_iff]
  · rw [concatMode1_apply_of_lt _ _ _ hi, concatMode2_apply_of_ge _ _ _ _ hj]
    have hij : i ≠ j := fun h ↦ by subst h; omega
    by_cases hk : (k : ℕ) = 0 <;> simp [idTensor_slice, hk, hij]
  · rw [concatMode1_apply_of_ge _ _ _ hi, concatMode2_apply_of_lt _ _ _ _ hj]
    have hij : i ≠ j := fun h ↦ by subst h; omega
    by_cases hk : (k : ℕ) = 0 <;> simp [idTensor_slice, hk, hij]
  · rw [concatMode1_apply_of_ge _ _ _ hi, concatMode2_apply_of_ge _ _ _ _ hj]
    have hiff : (i : ℕ) - R₁ = (j : ℕ) - R₁ ↔ i = j := by rw [Fin.ext_iff]; omega
    by_cases hk : (k : ℕ) = 0 <;> simp [idTensor_slice, hk, Matrix.one_apply, Fin.ext_iff, hiff]

theorem isPartiallyOrthogonalTensor_concatBlocksMode2 {I₁ s b I₃ : ℕ}
    {Q : Fin s → TubalTensor I₁ b I₃}
    (hQ : ∀ r : Fin s, IsPartiallyOrthogonalTensor (Q r))
    (horth : ∀ r₁ r₂ : Fin s, r₁ ≠ r₂ → tProd (transposeTensor (Q r₁)) (Q r₂) = 0) :
    IsPartiallyOrthogonalTensor (concatBlocksMode2 Q) := by
  induction s with
  | zero => ext k i; exact (Fin.cast (Nat.zero_mul b) i).elim0
  | succ s ih =>
    rw [← isPartiallyOrthogonalTensor_castMode2 (Nat.succ_mul s b), concatBlocksMode2_succ]
    refine isPartiallyOrthogonalTensor_concatMode2
      (ih (fun r ↦ hQ r.castSucc) fun r₁ r₂ hne ↦
        horth r₁.castSucc r₂.castSucc (fun h ↦ hne (Fin.castSucc_inj.mp h)))
      (hQ (Fin.last s)) ?_
    rw [transposeTensor_concatBlocksMode2, tProd_concatBlocksMode1_left]
    have hz : (fun r : Fin s ↦ tProd (transposeTensor (Q r.castSucc)) (Q (Fin.last s))) = 0 := by
      ext r k i j; rw [horth r.castSucc (Fin.last s) (Fin.castSucc_ne_last r)]; rfl
    rw [hz]; ext k i j; rfl

/-- An f-diagonal tensor `S \in \mathbb{R}^{I_1 \times I_2 \times I_3}` has vanishing off-diagonal
entries `(i \ne j \implies S_k(i, j) = 0)` in every frontal slice. -/
def IsFDiagonalTensor {I₁ I₂ I₃ : ℕ} (S : TubalTensor I₁ I₂ I₃) : Prop :=
  ∀ (k : Fin I₃) (i : Fin I₁) (j : Fin I₂), (i : ℕ) ≠ (j : ℕ) → S k i j = 0
theorem isFDiagonalTensor_def {I₁ I₂ I₃ : ℕ} (S : TubalTensor I₁ I₂ I₃) :
    IsFDiagonalTensor S ↔
      ∀ (k : Fin I₃) (i : Fin I₁) (j : Fin I₂), (i : ℕ) ≠ (j : ℕ) → S k i j = 0 := Iff.rfl
@[simp, grind =] theorem isFDiagonalTensor_iff {I₁ I₂ I₃ : ℕ} {S : TubalTensor I₁ I₂ I₃} :
    IsFDiagonalTensor S ↔
      ∀ (k : Fin I₃) (i : Fin I₁) (j : Fin I₂), (i : ℕ) ≠ (j : ℕ) → S k i j = 0 := Iff.rfl
theorem isFDiagonalTensor_square_iff {I₁ I₃ : ℕ} {S : TubalTensor I₁ I₁ I₃} :
    IsFDiagonalTensor S ↔ ∀ k : Fin I₃, (S k).IsDiag :=
  ⟨fun h k _ _ hij ↦ h k _ _ (Fin.val_ne_of_ne hij),
   fun h k _ _ hij ↦ h k (Fin.ne_of_val_ne hij)⟩
theorem isFDiagonalTensor_zero (I₁ I₂ I₃ : ℕ) :
    IsFDiagonalTensor (0 : TubalTensor I₁ I₂ I₃) := fun _ _ _ _ ↦ rfl
theorem isFDiagonalTensor_idTensor (I₁ I₃ : ℕ) : IsFDiagonalTensor (idTensor I₁ I₃) := by
  rw [isFDiagonalTensor_square_iff]; intro k; simp only [idTensor_slice]; split_ifs
  · exact Matrix.isDiag_one
  · exact Matrix.isDiag_zero
theorem IsFDiagonalTensor.transposeTensor {I₁ I₂ I₃ : ℕ} {S : TubalTensor I₁ I₂ I₃}
    (hS : IsFDiagonalTensor S) : IsFDiagonalTensor (transposeTensor S) :=
  fun k j i hji ↦ hS (-k) i j hji.symm
theorem IsFDiagonalTensor.tProd {I₁ I₂ I₄ I₃ : ℕ} {S₁ : TubalTensor I₁ I₂ I₃}
    {S₂ : TubalTensor I₂ I₄ I₃} (h₁ : IsFDiagonalTensor S₁) (h₂ : IsFDiagonalTensor S₂) :
    IsFDiagonalTensor (tProd S₁ S₂) := by
  intro k i j hij; rw [tProd_apply]
  refine Finset.sum_eq_zero fun d _ ↦ Finset.sum_eq_zero fun m _ ↦ ?_
  by_cases him : (i : ℕ) = (m : ℕ)
  · rw [h₂ d m j (by omega), mul_zero]
  · rw [h₁ (k - d) i m him, zero_mul]
theorem IsFDiagonalTensor.tProdPow {I₁ I₃ : ℕ} {S : TubalTensor I₁ I₁ I₃}
    (hS : IsFDiagonalTensor S) (n : ℕ) : IsFDiagonalTensor (tProdPow S n) := by
  induction n with | zero => exact isFDiagonalTensor_idTensor I₁ I₃ | succ _ ih => exact ih.tProd hS
theorem isFDiagonalTensor_iff_fftTensor {I₁ I₂ I₃ : ℕ} {S : TubalTensor I₁ I₂ I₃} :
    IsFDiagonalTensor S ↔
      ∀ (k : Fin I₃) (i : Fin I₁) (j : Fin I₂), (i : ℕ) ≠ (j : ℕ) → fftTensor S k i j = 0 := by
  refine ⟨fun hS k i j hij ↦ by simp [fftTensor_apply, hS _ i j hij], fun hF t i j hij ↦ ?_⟩
  have h := congrFun (congrFun (congrFun (reTensor_ifftComplexTensor_fftTensor S) t) i) j
  rw [← h, reTensor_apply, ifftComplexTensor_apply]
  simp only [hF _ i j hij, mul_zero, Finset.sum_const_zero, Complex.zero_re]

/-- A random third-order tensor `\Omega : \Omega_0 \to \mathbb{R}^{I_1 \times I_2 \times I_3}` has
i.i.d. entries in its first frontal slice `\Omega(:,:,0)` and zero in slices `k \ne 0`. -/
def IsRandomTubalTensor {Ω₀ : Type*} [MeasurableSpace Ω₀] (μ : Measure Ω₀)
    {I₁ I₂ I₃ : ℕ} [NeZero I₃] (Ω : Ω₀ → TubalTensor I₁ I₂ I₃) : Prop :=
  ProbabilityTheory.iIndepFun (fun (p : Fin I₁ × Fin I₂) ω ↦ Ω ω 0 p.1 p.2) μ ∧
  (∀ p q : Fin I₁ × Fin I₂,
    ProbabilityTheory.IdentDistrib (fun ω ↦ Ω ω 0 p.1 p.2) (fun ω ↦ Ω ω 0 q.1 q.2) μ μ) ∧
  (∀ ω : Ω₀, ∀ k : Fin I₃, (k : ℕ) ≠ 0 → Ω ω k = 0)
theorem isRandomTubalTensor_def {Ω₀ : Type*} [MeasurableSpace Ω₀] (μ : Measure Ω₀)
    {I₁ I₂ I₃ : ℕ} [NeZero I₃] (Ω : Ω₀ → TubalTensor I₁ I₂ I₃) :
    IsRandomTubalTensor μ Ω ↔
      ProbabilityTheory.iIndepFun (fun (p : Fin I₁ × Fin I₂) ω ↦ Ω ω 0 p.1 p.2) μ ∧
      (∀ p q : Fin I₁ × Fin I₂,
        ProbabilityTheory.IdentDistrib (fun ω ↦ Ω ω 0 p.1 p.2) (fun ω ↦ Ω ω 0 q.1 q.2) μ μ) ∧
      (∀ ω : Ω₀, ∀ k : Fin I₃, (k : ℕ) ≠ 0 → Ω ω k = 0) := Iff.rfl

/-- Canonical embedding of an `I_1 \times I_2` matrix `G` into the `0`-th frontal slice. -/
def firstSliceRandomTensor {I₁ I₂ : ℕ} (G : Matrix (Fin I₁) (Fin I₂) ℝ) (I₃ : ℕ) :
    TubalTensor I₁ I₂ I₃ := fun k : Fin I₃ ↦ if (k : ℕ) = 0 then G else 0
@[simp, grind =] theorem firstSliceRandomTensor_slice {I₁ I₂ : ℕ} (G : Matrix (Fin I₁) (Fin I₂) ℝ)
    (I₃ : ℕ) (k : Fin I₃) : firstSliceRandomTensor G I₃ k = if (k : ℕ) = 0 then G else 0 := rfl
@[simp] theorem tProd_firstSliceRandomTensor {I₁ I₂ R I₃ : ℕ} [NeZero I₃]
    (X : TubalTensor I₁ I₂ I₃) (G : Matrix (Fin I₂) (Fin R) ℝ) (k : Fin I₃) :
    tProd X (firstSliceRandomTensor G I₃) k = X k * G := by
  rw [tProd_slice, Finset.sum_eq_single 0]; · simp
  · intro d _ hd; simp [show (d : ℕ) ≠ 0 from fun h ↦ hd (Fin.ext h)]
  · exact fun hm ↦ absurd (Finset.mem_univ 0) hm
@[simp] theorem fftTensor_firstSliceRandomTensor {I₁ I₂ I₃ : ℕ} (G : Matrix (Fin I₁) (Fin I₂) ℝ)
    (k : Fin I₃) : fftTensor (firstSliceRandomTensor G I₃) k = G.map Complex.ofReal := by
  have : NeZero I₃ := ⟨(Fin.pos k).ne'⟩; ext a b; rw [fftTensor_apply, Finset.sum_eq_single 0]
  · simp
  · intro t _ ht; simp [show (t : ℕ) ≠ 0 from fun h ↦ ht (Fin.ext h)]
  · exact fun hm ↦ absurd (Finset.mem_univ 0) hm

/-- Under `TauCeti.Probability.stdGaussianMatrix I₁ I₂`, `G \mapsto firstSliceRandomTensor G I₃`
satisfies `IsRandomTubalTensor`. -/
theorem isRandomTubalTensor_firstSliceRandomTensor (I₁ I₂ I₃ : ℕ) [NeZero I₃] :
    IsRandomTubalTensor (TauCeti.Probability.stdGaussianMatrix I₁ I₂)
      (fun G ↦ firstSliceRandomTensor G I₃) := by
  let μ := TauCeti.Probability.stdGaussianMatrix I₁ I₂
  have hmp := TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix I₁ I₂
  have heval (p : Fin I₁ × Fin I₂) :
      MeasurePreserving (fun G : Matrix (Fin I₁) (Fin I₂) ℝ ↦ G p.1 p.2) μ
        (ProbabilityTheory.gaussianReal 0 1) :=
    (MeasureTheory.measurePreserving_eval
      (fun _ : Fin I₁ × Fin I₂ ↦ ProbabilityTheory.gaussianReal 0 1) p).comp hmp
  have hmeas (p : Fin I₁ × Fin I₂) :
      Measurable (fun G : Matrix (Fin I₁) (Fin I₂) ℝ ↦ G p.1 p.2) := (heval p).measurable
  refine ⟨?_, ?_, fun _ _ hk ↦ by simp [firstSliceRandomTensor, hk]⟩
  · simp only [firstSliceRandomTensor_slice, Fin.val_zero, ↓reduceIte]
    rw [ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map (fun p ↦ (hmeas p).aemeasurable),
      hmp.map_eq]
    congr 1; funext p; exact (heval p).map_eq.symm
  · intro p q; simp only [firstSliceRandomTensor_slice, Fin.val_zero, ↓reduceIte]
    exact ⟨(hmeas p).aemeasurable, (hmeas q).aemeasurable,
      (heval p).map_eq.trans (heval q).map_eq.symm⟩

/-! ### 6. Operator adjoint, left t-product adjoint, and Frobenius preservation -/

/-- Operator adjoint relation `\langle L(x), y \rangle_{V_2} = \langle x, L^{\mathrm{adj}}(y)
\rangle_{V_1}` between real inner product spaces. -/
def IsLinearAdjoint {V₁ V₂ : Type*} [SeminormedAddCommGroup V₁] [InnerProductSpace ℝ V₁]
    [SeminormedAddCommGroup V₂] [InnerProductSpace ℝ V₂]
    (L : V₁ →ₗ[ℝ] V₂) (Ladj : V₂ →ₗ[ℝ] V₁) : Prop := ∀ (x : V₁) (y : V₂), ⟪L x, y⟫_ℝ = ⟪x, Ladj y⟫_ℝ
theorem isLinearAdjoint_def {V₁ V₂ : Type*} [SeminormedAddCommGroup V₁] [InnerProductSpace ℝ V₁]
    [SeminormedAddCommGroup V₂] [InnerProductSpace ℝ V₂]
    (L : V₁ →ₗ[ℝ] V₂) (Ladj : V₂ →ₗ[ℝ] V₁) :
    IsLinearAdjoint L Ladj ↔ ∀ (x : V₁) (y : V₂), ⟪L x, y⟫_ℝ = ⟪x, Ladj y⟫_ℝ := Iff.rfl
theorem isLinearAdjoint_iff_eq_adjoint {V₁ V₂ : Type*}
    [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [FiniteDimensional ℝ V₂]
    (L : V₁ →ₗ[ℝ] V₂) (Ladj : V₂ →ₗ[ℝ] V₁) :
    IsLinearAdjoint L Ladj ↔ Ladj = LinearMap.adjoint L := by
  rw [LinearMap.eq_adjoint_iff, isLinearAdjoint_def]
  exact ⟨fun h y x ↦ by rw [real_inner_comm, ← h x y, real_inner_comm],
    fun h x y ↦ by rw [real_inner_comm, ← h y x, real_inner_comm]⟩

/-- Left t-product linear operator `X \mapsto Q * X`. -/
def tProdLeftMap {I₁ R I₂ I₃ : ℕ} (Q : TubalTensor I₁ R I₃) :
    TubalTensor R I₂ I₃ →ₗ[ℝ] TubalTensor I₁ I₂ I₃ where
  toFun X := tProd Q X
  map_add' := tProd_add Q
  map_smul' c X := tProd_smul c Q X
@[simp, grind =] theorem tProdLeftMap_apply {I₁ R I₂ I₃ : ℕ} (Q : TubalTensor I₁ R I₃)
    (X : TubalTensor R I₂ I₃) : tProdLeftMap Q X = tProd Q X := rfl

/-- Left t-product operator transported to `EuclideanSpace` via `tubalEuclideanEquiv`. -/
def tProdLeftEuclideanMap {I₁ R I₂ I₃ : ℕ} (Q : TubalTensor I₁ R I₃) :
    EuclideanSpace ℝ (Fin I₃ × Fin R × Fin I₂) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin I₃ × Fin I₁ × Fin I₂) :=
  (tubalEuclideanEquiv I₁ I₂ I₃).toLinearMap.comp
    ((tProdLeftMap Q).comp (tubalEuclideanEquiv R I₂ I₃).symm.toLinearMap)

/-- Adjoint identity `\langle Q * X, Y \rangle = \langle X, Q^T * Y \rangle` for left
t-multiplication by any `Q \in \mathbb{R}^{I_1 \times R \times I_3}`. -/
theorem tubalInner_tProd_left {I₁ R I₂ I₃ : ℕ}
    (Q : TubalTensor I₁ R I₃) (X : TubalTensor R I₂ I₃) (Y : TubalTensor I₁ I₂ I₃) :
    tubalInner (tProd Q X) Y = tubalInner X (tProd (transposeTensor Q) Y) := by
  rw [← frobenius_inner_unfoldTensor (tProd Q X) Y, unfoldTensor_tProd,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial (circTensor Q), Matrix.mul_assoc,
    ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, ← circTensor_transposeTensor,
    ← unfoldTensor_tProd, frobenius_inner_unfoldTensor]
theorem tubalInner_tProd_left_end {I₁ I₂ I₃ : ℕ}
    (Q : TubalTensor I₁ I₁ I₃) (X Y : TubalTensor I₁ I₂ I₃) :
    tubalInner (tProd Q X) Y = tubalInner X (tProd (transposeTensor Q) Y) :=
  tubalInner_tProd_left Q X Y
theorem isLinearAdjoint_tProdLeftEuclideanMap {I₁ R I₂ I₃ : ℕ} (Q : TubalTensor I₁ R I₃) :
    IsLinearAdjoint (tProdLeftEuclideanMap (I₂ := I₂) Q)
      (tProdLeftEuclideanMap (I₂ := I₂) (transposeTensor Q)) := by
  intro x y
  obtain ⟨X, rfl⟩ := (tubalEuclideanEquiv R I₂ I₃).surjective x
  obtain ⟨Y, rfl⟩ := (tubalEuclideanEquiv I₁ I₂ I₃).surjective y
  simp [tProdLeftEuclideanMap, tubalInner_tProd_left]
@[simp] theorem adjoint_tProdLeftEuclideanMap {I₁ R I₂ I₃ : ℕ} (Q : TubalTensor I₁ R I₃) :
    LinearMap.adjoint (tProdLeftEuclideanMap (I₂ := I₂) Q) =
      tProdLeftEuclideanMap (I₂ := I₂) (transposeTensor Q) :=
  ((isLinearAdjoint_iff_eq_adjoint _ _).mp (isLinearAdjoint_tProdLeftEuclideanMap Q)).symm

theorem tubalInner_tProd_of_isPartiallyOrthogonalTensor {I₁ R I₂ I₃ : ℕ}
    {Q : TubalTensor I₁ R I₃} (hQ : IsPartiallyOrthogonalTensor Q)
    (A B : TubalTensor R I₂ I₃) : tubalInner (tProd Q A) (tProd Q B) = tubalInner A B := by
  rw [tubalInner_tProd_left, ← tProd_assoc, hQ, idTensor_tProd]

/-- Left t-multiplication by a partially orthogonal tensor `Q` (`Q^T * Q = I_R`) preserves the
Frobenius norm `\|Q * B\|_F = \|B\|_F`. -/
theorem tubalFrobNorm_tProd_of_isPartiallyOrthogonalTensor {I₁ R I₂ I₃ : ℕ}
    {Q : TubalTensor I₁ R I₃} (hQ : IsPartiallyOrthogonalTensor Q) (B : TubalTensor R I₂ I₃) :
    tubalFrobNorm (tProd Q B) = tubalFrobNorm B := by
  rw [tubalFrobNorm_def, tubalFrobNorm_def, tubalInner_tProd_of_isPartiallyOrthogonalTensor hQ]
theorem tubalFrobNorm_tProd_of_isOrthogonalTensor {I₁ I₂ I₃ : ℕ}
    {Q : TubalTensor I₁ I₁ I₃} (hQ : IsOrthogonalTensor Q) (B : TubalTensor I₁ I₂ I₃) :
    tubalFrobNorm (tProd Q B) = tubalFrobNorm B :=
  tubalFrobNorm_tProd_of_isPartiallyOrthogonalTensor hQ.1 B
theorem tubalFrobNorm_tProd_transposeTensor_right_of_isPartiallyOrthogonalTensor {I₁ I₂ R I₃ : ℕ}
    {V : TubalTensor I₂ R I₃} (hV : IsPartiallyOrthogonalTensor V) (A : TubalTensor I₁ R I₃) :
    tubalFrobNorm (tProd A (transposeTensor V)) = tubalFrobNorm A := by
  rw [← tubalFrobNorm_transposeTensor (tProd A (transposeTensor V)), transposeTensor_tProd,
    transposeTensor_transposeTensor, tubalFrobNorm_tProd_of_isPartiallyOrthogonalTensor hV,
    tubalFrobNorm_transposeTensor]

/-- Non-vacuity witness on genuine non-diagonal `2 \times 2 \times 3` real tensors: `Q` has
nonzero off-diagonal entries across distinct frontal slices (`k = 1` and `k = 2`), satisfies
`IsOrthogonalTensor Q`, and verifies `tProdFFT = tProd`, `tProdHalfSpectrum = tProd`, the adjoint
identity, and Frobenius norm preservation. -/
theorem preliminaries_witness_2x2x3 :
    ∃ Q B Y : TubalTensor 2 2 3,
      ¬ IsFDiagonalTensor Q ∧ ¬ IsFDiagonalTensor B ∧ Q 1 ≠ 0 ∧ Q 2 ≠ 0 ∧
      IsOrthogonalTensor Q ∧
      tProdFFT Q B = tProd Q B ∧
      tProdHalfSpectrum Q B = tProd Q B ∧
      tubalInner (tProd Q B) Y = tubalInner B (tProd (transposeTensor Q) Y) ∧
      tubalFrobNorm (tProd Q B) = tubalFrobNorm B := by
  let Q : TubalTensor 2 2 3 := fun
    | 0 => 0
    | 1 => Matrix.of fun | 0, 0 => 3 / 5 | 0, 1 => -4 / 5 | 1, 0 => 0 | 1, 1 => 0
    | 2 => Matrix.of fun | 0, 0 => 0 | 0, 1 => 0 | 1, 0 => 4 / 5 | 1, 1 => 3 / 5
  let B : TubalTensor 2 2 3 := fun k ↦
    Matrix.of fun i j ↦ ((k : ℕ) + 1 : ℝ) + 2 * (i : ℕ) - (j : ℕ)
  let Y : TubalTensor 2 2 3 := fun k ↦
    Matrix.of fun i j ↦ ((k : ℕ) : ℝ) - (i : ℕ) + 3 * (j : ℕ)
  have hQ_part : IsPartiallyOrthogonalTensor Q := by
    rw [IsPartiallyOrthogonalTensor]; ext k i j
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      simp [Q, tProd_apply, Fin.sum_univ_three, Fin.sum_univ_two, idTensor_slice]
    all_goals norm_num
  have hQ_orth : IsOrthogonalTensor Q :=
    isOrthogonalTensor_iff_isPartiallyOrthogonalTensor.mpr hQ_part
  refine ⟨Q, B, Y, ?_, ?_, ?_, ?_, hQ_orth, tProdFFT_eq_tProd Q B,
    tProdHalfSpectrum_eq_tProd Q B, tubalInner_tProd_left Q B Y,
    tubalFrobNorm_tProd_of_isOrthogonalTensor hQ_orth B⟩
  · intro hQ; have h01 := hQ 1 0 1 (by decide); norm_num [Q] at h01
  · intro hB; have h10 := hB 0 1 0 (by decide); norm_num [B] at h10
  · intro h1; have h00 := congrFun (congrFun h1 0) 0; norm_num [Q] at h00
  · intro h2; have h10 := congrFun (congrFun h2 1) 0; norm_num [Q] at h10

end Papers.arxiv_2207_08307

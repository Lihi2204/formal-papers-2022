module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhong-Heng Tan and Zhenyue Zhang, "Stable Discrete Minimization of Conformal Energy for Disk
Conformal Parameterization", arXiv:2210.09125 (v1), https://arxiv.org/abs/2210.09125. Original
paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Geometry.Polygon.SignedArea
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Foundational Matrix Operators and Disk Polygon Area for SDMCE

Foundational algebraic and geometric infrastructure for Stable Discrete Minimization of Conformal
Energy (SDMCE) on the two-dimensional unit disk (`SMDCE_R.tex`,
arXiv:2210.09125v1):

* **Matrix Frobenius and rowwise inner products** (`Papers.arxiv_2210_09125.frobInner`,
  `Papers.arxiv_2210_09125.rdot`, `Papers.arxiv_2210_09125.IsUnitBoundary`,
  `Papers.arxiv_2210_09125.angleMatrix`): bilinear, trace, and adjointness identities for
  $\langle A, B \rangle = \sum_{i,j} A_{ij} B_{ij}$, rowwise inner products
  $\mathrm{rdot}(A, B)_i = \sum_j A_{ij} B_{ij}$, unit-circle boundary constraints bridged to
  `EuclideanSpace ℝ (Fin 2)`, and central-angle boundary matrices $F_{i} = (\cos t_i, \sin t_i)$.
* **Symplectic $2 \times 2$ matrix $\Theta$ and cyclic difference operators $D_1, D_2$**
  (`Papers.arxiv_2210_09125.thetaMat`, `Papers.arxiv_2210_09125.cyclicShiftMat`,
  `Papers.arxiv_2210_09125.diffMat2`): orthogonality and skew-symmetry of
  $\Theta = \bigl[\begin{smallmatrix} 0 & -1 \\ 1 & 0 \end{smallmatrix}\bigr]$, permutation action
  and orthogonality of the backward cyclic shift $D_1$, skew-symmetry and constant-annihilation of
  $D_2 = D_1^\top - D_1$, and Frobenius self-adjointness of $X \mapsto D_2 X \Theta$.
* **Disk polygon discrete area and `Polygon.signedArea` bridge**
  (`Papers.arxiv_2210_09125.diskArea`, `Papers.arxiv_2210_09125.boundaryPolygon`,
  `Papers.arxiv_2210_09125.regularAngles`): all four equivalent representations of the discrete
  disk area $A(f) = \frac{1}{4}\langle F, D_2 F \Theta \rangle$, compatibility with
  `Polygon.signedArea EuclideanGeometry.stdPlaneOrientation`, translation invariance, reflection
  antisymmetry, the strict upper bound $A(f) < \pi$ for monotone boundary angles spanning at most
  $2\pi$, and closed-form regular $n$-gon and unit-disk inscribed square ($A = 2$) witnesses.

## Main declarations

* `Papers.arxiv_2210_09125.frobInner`,
  `Papers.arxiv_2210_09125.frobInner_eq_trace_transpose_mul`,
  `Papers.arxiv_2210_09125.frobInner_mul_left`, `Papers.arxiv_2210_09125.frobInner_mul_right`,
  `Papers.arxiv_2210_09125.frobInner_self_nonneg`,
  `Papers.arxiv_2210_09125.frobInner_self_eq_zero_iff`.
* `Papers.arxiv_2210_09125.rdot`, `Papers.arxiv_2210_09125.sum_rdot_eq_frobInner`,
  `Papers.arxiv_2210_09125.rdot_self_eq_one_iff`,
  `Papers.arxiv_2210_09125.rdot_diagonal_mul_left`.
* `Papers.arxiv_2210_09125.IsUnitBoundary`,
  `Papers.arxiv_2210_09125.isUnitBoundary_iff_norm_eq_one`,
  `Papers.arxiv_2210_09125.angleMatrix`, `Papers.arxiv_2210_09125.isUnitBoundary_angleMatrix`.
* `Papers.arxiv_2210_09125.thetaMat`, `Papers.arxiv_2210_09125.thetaMat_transpose`,
  `Papers.arxiv_2210_09125.thetaMat_mul_self`, `Papers.arxiv_2210_09125.det_thetaMat`,
  `Papers.arxiv_2210_09125.rdot_mul_thetaMat_self`,
  `Papers.arxiv_2210_09125.rdot_mul_thetaMat_mul_thetaMat`.
* `Papers.arxiv_2210_09125.cyclicShiftMat`, `Papers.arxiv_2210_09125.cyclicShiftMat_mulVec`,
  `Papers.arxiv_2210_09125.cyclicShiftMat_transpose_mulVec`,
  `Papers.arxiv_2210_09125.cyclicShiftMat_mul_transpose`,
  `Papers.arxiv_2210_09125.cyclicShiftMat_transpose_mul`.
* `Papers.arxiv_2210_09125.diffMat2`, `Papers.arxiv_2210_09125.diffMat2_mulVec`,
  `Papers.arxiv_2210_09125.diffMat2_transpose`,
  `Papers.arxiv_2210_09125.frobInner_diffMat2_thetaMat_symm`,
  `Papers.arxiv_2210_09125.diffMat2_mul_const_eq_zero`.
* `Papers.arxiv_2210_09125.diskArea`,
  `Papers.arxiv_2210_09125.diskArea_eq_half_sum_x_diffMat2_y`,
  `Papers.arxiv_2210_09125.diskArea_eq_half_sum_y_neg_diffMat2_x`,
  `Papers.arxiv_2210_09125.diskArea_eq_half_sum_det`,
  `Papers.arxiv_2210_09125.diskArea_angleMatrix`,
  `Papers.arxiv_2210_09125.boundaryPolygon`,
  `Papers.arxiv_2210_09125.diskArea_eq_signedArea_boundaryPolygon`,
  `Papers.arxiv_2210_09125.diskArea_const`, `Papers.arxiv_2210_09125.diskArea_add_const`,
  `Papers.arxiv_2210_09125.diskArea_neg_y`,
  `Papers.arxiv_2210_09125.diskArea_angleMatrix_lt_pi`,
  `Papers.arxiv_2210_09125.diskArea_angleMatrix_le_pi`,
  `Papers.arxiv_2210_09125.regularAngles`,
  `Papers.arxiv_2210_09125.diskArea_angleMatrix_regularAngles`,
  `Papers.arxiv_2210_09125.diskArea_angleMatrix_regularAngles_four`.

## Source correspondence

* `SMDCE_R.tex` (arXiv:2210.09125v1):
  - Section 3.1 (, eq. , lines 236–279):
    `Papers.arxiv_2210_09125.frobInner`, `Papers.arxiv_2210_09125.rdot`,
    `Papers.arxiv_2210_09125.IsUnitBoundary`, `Papers.arxiv_2210_09125.angleMatrix`,
    `Papers.arxiv_2210_09125.thetaMat`, `Papers.arxiv_2210_09125.diffMat2`,
    `Papers.arxiv_2210_09125.diskArea`,
    `Papers.arxiv_2210_09125.diskArea_eq_half_sum_x_diffMat2_y`,
    `Papers.arxiv_2210_09125.diskArea_eq_half_sum_y_neg_diffMat2_x`,
    `Papers.arxiv_2210_09125.diskArea_eq_half_sum_det`,
    `Papers.arxiv_2210_09125.diskArea_angleMatrix`,
    `Papers.arxiv_2210_09125.diskArea_eq_signedArea_boundaryPolygon`,
    `Papers.arxiv_2210_09125.diskArea_angleMatrix_lt_pi`,
    `Papers.arxiv_2210_09125.diskArea_angleMatrix_le_pi`.
  - Section 4.1 (eq. , lines 620–638):
    `Papers.arxiv_2210_09125.cyclicShiftMat`, `Papers.arxiv_2210_09125.cyclicShiftMat_mulVec`,
    `Papers.arxiv_2210_09125.cyclicShiftMat_transpose_mulVec`.

## Formalization Notes

None.
-/

public section

open Matrix
open scoped EuclideanGeometry

namespace Papers.arxiv_2210_09125

/-! ### Section 1: Matrix Frobenius Inner Product and Rowwise Inner Product (`rdot`) -/

section FrobInner

variable {l m n p : Type*}

/-- Matrix Frobenius inner product $\langle A, B \rangle = \sum_{i, j} A_{ij} B_{ij}$ of real
$m \times n$ matrices. -/
def frobInner [Fintype m] [Fintype n] (A B : Matrix m n ℝ) : ℝ :=
  ∑ i, ∑ j, A i j * B i j

/-- Definitional expansion of `Papers.arxiv_2210_09125.frobInner`. -/
theorem frobInner_def [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    frobInner A B = ∑ i, ∑ j, A i j * B i j := by rfl

/-- Symmetry of the matrix Frobenius inner product: `frobInner A B = frobInner B A`. -/
theorem frobInner_comm [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    frobInner A B = frobInner B A := by
  simp only [frobInner_def, mul_comm]

/-- Left additivity of `Papers.arxiv_2210_09125.frobInner`. -/
@[simp, grind =]
theorem frobInner_add_left [Fintype m] [Fintype n] (A₁ A₂ B : Matrix m n ℝ) :
    frobInner (A₁ + A₂) B = frobInner A₁ B + frobInner A₂ B := by
  simp only [frobInner_def, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

/-- Right additivity of `Papers.arxiv_2210_09125.frobInner`. -/
@[simp, grind =]
theorem frobInner_add_right [Fintype m] [Fintype n] (A B₁ B₂ : Matrix m n ℝ) :
    frobInner A (B₁ + B₂) = frobInner A B₁ + frobInner A B₂ := by
  simp only [frobInner_def, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

/-- Left subtraction linearity of `Papers.arxiv_2210_09125.frobInner`. -/
@[simp, grind =]
theorem frobInner_sub_left [Fintype m] [Fintype n] (A₁ A₂ B : Matrix m n ℝ) :
    frobInner (A₁ - A₂) B = frobInner A₁ B - frobInner A₂ B := by
  simp only [frobInner_def, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- Right subtraction linearity of `Papers.arxiv_2210_09125.frobInner`. -/
@[simp, grind =]
theorem frobInner_sub_right [Fintype m] [Fintype n] (A B₁ B₂ : Matrix m n ℝ) :
    frobInner A (B₁ - B₂) = frobInner A B₁ - frobInner A B₂ := by
  simp only [frobInner_def, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- Left scalar homogeneity of `Papers.arxiv_2210_09125.frobInner`. -/
@[simp, grind =]
theorem frobInner_smul_left [Fintype m] [Fintype n] (c : ℝ) (A B : Matrix m n ℝ) :
    frobInner (c • A) B = c * frobInner A B := by
  simp only [frobInner_def, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- Right scalar homogeneity of `Papers.arxiv_2210_09125.frobInner`. -/
@[simp, grind =]
theorem frobInner_smul_right [Fintype m] [Fintype n] (c : ℝ) (A B : Matrix m n ℝ) :
    frobInner A (c • B) = c * frobInner A B := by
  rw [frobInner_comm, frobInner_smul_left, frobInner_comm]

/-- Left zero absorption of `Papers.arxiv_2210_09125.frobInner`. -/
@[simp, grind =]
theorem frobInner_zero_left [Fintype m] [Fintype n] (B : Matrix m n ℝ) :
    frobInner 0 B = 0 := by
  simp [frobInner_def]

/-- Right zero absorption of `Papers.arxiv_2210_09125.frobInner`. -/
@[simp, grind =]
theorem frobInner_zero_right [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobInner A 0 = 0 := by
  simp [frobInner_def]

/-- Left negation linearity of `Papers.arxiv_2210_09125.frobInner`. -/
@[simp, grind =]
theorem frobInner_neg_left [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    frobInner (-A) B = -frobInner A B := by
  simp only [frobInner_def, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]

/-- Right negation linearity of `Papers.arxiv_2210_09125.frobInner`. -/
@[simp, grind =]
theorem frobInner_neg_right [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    frobInner A (-B) = -frobInner A B := by
  simp only [frobInner_def, Matrix.neg_apply, mul_neg, Finset.sum_neg_distrib]

/-- Nonnegativity of `frobInner A A` for every real matrix `A`. -/
theorem frobInner_self_nonneg [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ frobInner A A :=
  Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (A i j)

/-- Positive definiteness of `Papers.arxiv_2210_09125.frobInner`: `frobInner A A = 0` if and only
if `A = 0`. -/
@[simp, grind =]
theorem frobInner_self_eq_zero_iff [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobInner A A = 0 ↔ A = 0 := by
  rw [frobInner_def, Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (A i j))]
  simp_rw [Finset.mem_univ, true_imp_iff,
    Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_self_nonneg _),
    Finset.mem_univ, true_imp_iff, mul_self_eq_zero]
  exact ⟨fun h ↦ Matrix.ext fun i j ↦ h i j, fun h i j ↦ by simp [h]⟩

/-- Trace representation of the Frobenius inner product: `frobInner A B = (Aᵀ * B).trace`. -/
theorem frobInner_eq_trace_transpose_mul [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    frobInner A B = (Aᵀ * B).trace := by
  simp only [frobInner_def, trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

/-- Left matrix-multiplication adjointness: `frobInner (M * A) B = frobInner A (Mᵀ * B)`. -/
theorem frobInner_mul_left [Fintype l] [Fintype m] [Fintype n]
    (M : Matrix l m ℝ) (A : Matrix m n ℝ) (B : Matrix l n ℝ) :
    frobInner (M * A) B = frobInner A (Mᵀ * B) := by
  rw [frobInner_eq_trace_transpose_mul, frobInner_eq_trace_transpose_mul, transpose_mul,
    Matrix.mul_assoc]

/-- Right matrix-multiplication adjointness: `frobInner (A * N) B = frobInner A (B * Nᵀ)`. -/
theorem frobInner_mul_right [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix m n ℝ) (N : Matrix n p ℝ) (B : Matrix m p ℝ) :
    frobInner (A * N) B = frobInner A (B * Nᵀ) := by
  rw [frobInner_eq_trace_transpose_mul, frobInner_eq_trace_transpose_mul, transpose_mul,
    Matrix.mul_assoc, trace_mul_comm Nᵀ (Aᵀ * B), Matrix.mul_assoc]

end FrobInner

section Rdot

variable {m n : Type*}

/-- Rowwise Euclidean inner product $\mathrm{rdot}(A, B)_i = \sum_j A_{ij} B_{ij}$ of two matrices
`A B : Matrix m n ℝ` of the same shape. -/
def rdot [Fintype n] (A B : Matrix m n ℝ) : m → ℝ :=
  fun i ↦ ∑ j, A i j * B i j

/-- Definitional expansion of `Papers.arxiv_2210_09125.rdot`. -/
theorem rdot_def [Fintype n] (A B : Matrix m n ℝ) :
    rdot A B = fun i ↦ ∑ j, A i j * B i j := by rfl

/-- Evaluation of `Papers.arxiv_2210_09125.rdot` at row index `i`. -/
@[simp, grind =]
theorem rdot_apply [Fintype n] (A B : Matrix m n ℝ) (i : m) :
    rdot A B i = ∑ j, A i j * B i j := by rfl

/-- Symmetry of the rowwise inner product: `rdot A B = rdot B A`. -/
theorem rdot_comm [Fintype n] (A B : Matrix m n ℝ) :
    rdot A B = rdot B A := by
  ext i
  simp only [rdot_apply, mul_comm]

/-- Left additivity of `Papers.arxiv_2210_09125.rdot`. -/
@[simp, grind =]
theorem rdot_add_left [Fintype n] (A₁ A₂ B : Matrix m n ℝ) :
    rdot (A₁ + A₂) B = rdot A₁ B + rdot A₂ B := by
  ext i
  simp only [Pi.add_apply, rdot_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

/-- Right additivity of `Papers.arxiv_2210_09125.rdot`. -/
@[simp, grind =]
theorem rdot_add_right [Fintype n] (A B₁ B₂ : Matrix m n ℝ) :
    rdot A (B₁ + B₂) = rdot A B₁ + rdot A B₂ := by
  ext i
  simp only [Pi.add_apply, rdot_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

/-- Left subtraction linearity of `Papers.arxiv_2210_09125.rdot`. -/
@[simp, grind =]
theorem rdot_sub_left [Fintype n] (A₁ A₂ B : Matrix m n ℝ) :
    rdot (A₁ - A₂) B = rdot A₁ B - rdot A₂ B := by
  ext i
  simp only [Pi.sub_apply, rdot_apply, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- Right subtraction linearity of `Papers.arxiv_2210_09125.rdot`. -/
@[simp, grind =]
theorem rdot_sub_right [Fintype n] (A B₁ B₂ : Matrix m n ℝ) :
    rdot A (B₁ - B₂) = rdot A B₁ - rdot A B₂ := by
  ext i
  simp only [Pi.sub_apply, rdot_apply, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- Left scalar homogeneity of `Papers.arxiv_2210_09125.rdot`. -/
@[simp, grind =]
theorem rdot_smul_left [Fintype n] (c : ℝ) (A B : Matrix m n ℝ) :
    rdot (c • A) B = c • rdot A B := by
  ext i
  simp only [Pi.smul_apply, rdot_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- Right scalar homogeneity of `Papers.arxiv_2210_09125.rdot`. -/
@[simp, grind =]
theorem rdot_smul_right [Fintype n] (c : ℝ) (A B : Matrix m n ℝ) :
    rdot A (c • B) = c • rdot A B := by
  rw [rdot_comm, rdot_smul_left, rdot_comm]

/-- Left zero absorption of `Papers.arxiv_2210_09125.rdot`. -/
@[simp, grind =]
theorem rdot_zero_left [Fintype n] (B : Matrix m n ℝ) :
    rdot 0 B = 0 := by
  ext i
  simp [rdot_apply]

/-- Right zero absorption of `Papers.arxiv_2210_09125.rdot`. -/
@[simp, grind =]
theorem rdot_zero_right [Fintype n] (A : Matrix m n ℝ) :
    rdot A 0 = 0 := by
  ext i
  simp [rdot_apply]

/-- Left negation linearity of `Papers.arxiv_2210_09125.rdot`. -/
@[simp, grind =]
theorem rdot_neg_left [Fintype n] (A B : Matrix m n ℝ) :
    rdot (-A) B = -rdot A B := by
  ext i
  simp only [Pi.neg_apply, rdot_apply, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]

/-- Right negation linearity of `Papers.arxiv_2210_09125.rdot`. -/
@[simp, grind =]
theorem rdot_neg_right [Fintype n] (A B : Matrix m n ℝ) :
    rdot A (-B) = -rdot A B := by
  ext i
  simp only [Pi.neg_apply, rdot_apply, Matrix.neg_apply, mul_neg, Finset.sum_neg_distrib]

/-- Summing `rdot A B` over all rows recovers `frobInner A B`. -/
theorem sum_rdot_eq_frobInner [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    ∑ i, rdot A B i = frobInner A B := by rfl

/-- For a two-column matrix `F : Matrix m (Fin 2) ℝ`, `rdot F F i = 1` holds if and only if row `i`
lies on the unit circle `(F i 0) ^ 2 + (F i 1) ^ 2 = 1`. -/
theorem rdot_self_eq_one_iff (F : Matrix m (Fin 2) ℝ) (i : m) :
    rdot F F i = 1 ↔ (F i 0) ^ 2 + (F i 1) ^ 2 = 1 := by
  rw [rdot_apply, Fin.sum_univ_two, sq, sq]

/-- Left multiplication by `Matrix.diagonal d` scales the `i`-th entry of `rdot A B` by `d i`. -/
theorem rdot_diagonal_mul_left [Fintype m] [DecidableEq m] [Fintype n]
    (d : m → ℝ) (A B : Matrix m n ℝ) (i : m) :
    rdot (Matrix.diagonal d * A) B i = d i * rdot A B i := by
  simp only [rdot_apply, diagonal_mul, mul_assoc, Finset.mul_sum]

end Rdot

section UnitBoundary

/-- Unit-circle constraint $\mathrm{rdot}(F, F) = e$ on a boundary coordinate matrix
`F : Matrix Γ (Fin 2) ℝ`. -/
def IsUnitBoundary {Γ : Type*} (F : Matrix Γ (Fin 2) ℝ) : Prop :=
  ∀ i, rdot F F i = 1

/-- Definitional expansion of `Papers.arxiv_2210_09125.IsUnitBoundary`. -/
theorem isUnitBoundary_def {Γ : Type*} (F : Matrix Γ (Fin 2) ℝ) :
    IsUnitBoundary F = ∀ i, rdot F F i = 1 := by rfl

/-- Rowwise characterization of `Papers.arxiv_2210_09125.IsUnitBoundary`. -/
@[simp, grind =]
theorem isUnitBoundary_iff {Γ : Type*} (F : Matrix Γ (Fin 2) ℝ) :
    IsUnitBoundary F ↔ ∀ i, rdot F F i = 1 := Iff.rfl

/-- Bridge between `Papers.arxiv_2210_09125.IsUnitBoundary` and unit Euclidean norm in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isUnitBoundary_iff_norm_eq_one {Γ : Type*} (F : Matrix Γ (Fin 2) ℝ) :
    IsUnitBoundary F ↔
      ∀ i, ‖(WithLp.toLp 2 (F i) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  refine forall_congr' fun i ↦ ?_
  rw [rdot_self_eq_one_iff]
  have hnorm_sq :
      ‖(WithLp.toLp 2 (F i) : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
        (F i 0) ^ 2 + (F i 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  constructor
  · intro h
    have hsq : ‖(WithLp.toLp 2 (F i) : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 ^ 2 := by
      linarith
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  · intro h
    rw [← hnorm_sq, h, one_pow]

/-- Boundary vertex coordinate matrix $F_i = (\cos t_i, \sin t_i)$ associated with central angles
`t : Fin n → ℝ`. -/
noncomputable def angleMatrix {n : ℕ} (t : Fin n → ℝ) : Matrix (Fin n) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if j = 0 then Real.cos (t i) else Real.sin (t i)

/-- Definitional expansion of `Papers.arxiv_2210_09125.angleMatrix`. -/
theorem angleMatrix_def {n : ℕ} (t : Fin n → ℝ) :
    angleMatrix t = Matrix.of fun i j ↦ if j = 0 then Real.cos (t i) else Real.sin (t i) := by rfl

/-- First coordinate ($x$-component) of `angleMatrix t` at vertex `i`. -/
@[simp, grind =]
theorem angleMatrix_apply_zero {n : ℕ} (t : Fin n → ℝ) (i : Fin n) :
    angleMatrix t i 0 = Real.cos (t i) := by rfl

/-- Second coordinate ($y$-component) of `angleMatrix t` at vertex `i`. -/
@[simp, grind =]
theorem angleMatrix_apply_one {n : ℕ} (t : Fin n → ℝ) (i : Fin n) :
    angleMatrix t i 1 = Real.sin (t i) := by rfl

/-- Every central-angle matrix `angleMatrix t` satisfies `IsUnitBoundary`. -/
theorem isUnitBoundary_angleMatrix {n : ℕ} (t : Fin n → ℝ) :
    IsUnitBoundary (angleMatrix t) := by
  intro i
  rw [rdot_self_eq_one_iff, angleMatrix_apply_zero, angleMatrix_apply_one, Real.cos_sq_add_sin_sq]

end UnitBoundary

/-! ### Section 2: Symplectic Matrix $\Theta$, Cyclic Shift $D_1$, and Difference Operator $D_2$ -/

section SymplecticAndShift

/-- Standard $2 \times 2$ symplectic rotation matrix
$\Theta = \bigl[\begin{smallmatrix} 0 & -1 \\ 1 & 0 \end{smallmatrix}\bigr]$ mapping a row vector
$(x, y)$ to $(y, -x)$ under right multiplication. -/
def thetaMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => -1
    | 1, 0 => 1
    | 1, 1 => 0

/-- Definitional expansion of `Papers.arxiv_2210_09125.thetaMat`. -/
theorem thetaMat_def :
    thetaMat = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 0
      | 0, 1 => -1
      | 1, 0 => 1
      | 1, 1 => 0 := by rfl

/-- Entry `(0, 0)` of `thetaMat` is `0`. -/
@[simp, grind =]
theorem thetaMat_00 : thetaMat 0 0 = 0 := by rfl

/-- Entry `(0, 1)` of `thetaMat` is `-1`. -/
@[simp, grind =]
theorem thetaMat_01 : thetaMat 0 1 = -1 := by rfl

/-- Entry `(1, 0)` of `thetaMat` is `1`. -/
@[simp, grind =]
theorem thetaMat_10 : thetaMat 1 0 = 1 := by rfl

/-- Entry `(1, 1)` of `thetaMat` is `0`. -/
@[simp, grind =]
theorem thetaMat_11 : thetaMat 1 1 = 0 := by rfl

/-- First column entry of `F * thetaMat` at row `i` equals `F i 1`. -/
@[simp, grind =]
theorem mul_thetaMat_apply_zero {Γ : Type*} (F : Matrix Γ (Fin 2) ℝ) (i : Γ) :
    (F * thetaMat) i 0 = F i 1 := by
  rw [Matrix.mul_apply, Fin.sum_univ_two, thetaMat_00, thetaMat_10]
  ring

/-- Second column entry of `F * thetaMat` at row `i` equals `-F i 0`. -/
@[simp, grind =]
theorem mul_thetaMat_apply_one {Γ : Type*} (F : Matrix Γ (Fin 2) ℝ) (i : Γ) :
    (F * thetaMat) i 1 = -F i 0 := by
  rw [Matrix.mul_apply, Fin.sum_univ_two, thetaMat_01, thetaMat_11]
  ring

/-- Skew-symmetry of `thetaMat`: `thetaMatᵀ = -thetaMat`. -/
theorem thetaMat_transpose : thetaMatᵀ = -thetaMat := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Complex-structure identity `thetaMat * thetaMat = -1`. -/
theorem thetaMat_mul_self : thetaMat * thetaMat = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Right orthogonality of `thetaMat`: `thetaMat * thetaMatᵀ = 1`. -/
theorem thetaMat_mul_transpose : thetaMat * thetaMatᵀ = 1 := by
  rw [thetaMat_transpose, Matrix.mul_neg, thetaMat_mul_self, neg_neg]

/-- Left orthogonality of `thetaMat`: `thetaMatᵀ * thetaMat = 1`. -/
theorem thetaMat_transpose_mul : thetaMatᵀ * thetaMat = 1 := by
  rw [thetaMat_transpose, Matrix.neg_mul, thetaMat_mul_self, neg_neg]

/-- Unit determinant of `thetaMat`: `thetaMat.det = 1`. -/
@[simp, grind =]
theorem det_thetaMat : thetaMat.det = 1 := by
  rw [det_fin_two]
  simp

/-- Pointwise row orthogonality `rdot (F * thetaMat) F = 0`. -/
@[simp, grind =]
theorem rdot_mul_thetaMat_self {Γ : Type*} (F : Matrix Γ (Fin 2) ℝ) :
    rdot (F * thetaMat) F = 0 := by
  ext i
  rw [Pi.zero_apply, rdot_apply, Fin.sum_univ_two, mul_thetaMat_apply_zero, mul_thetaMat_apply_one]
  ring

/-- Right multiplication by `thetaMat` preserves rowwise inner products:
`rdot (F * thetaMat) (G * thetaMat) = rdot F G`. -/
@[simp, grind =]
theorem rdot_mul_thetaMat_mul_thetaMat {Γ : Type*} (F G : Matrix Γ (Fin 2) ℝ) :
    rdot (F * thetaMat) (G * thetaMat) = rdot F G := by
  ext i
  rw [rdot_apply, rdot_apply, Fin.sum_univ_two, Fin.sum_univ_two, mul_thetaMat_apply_zero,
    mul_thetaMat_apply_one, mul_thetaMat_apply_zero, mul_thetaMat_apply_one]
  ring

/-- Backward cyclic permutation matrix $D_1 = [e_2, \dots, e_n, e_1] \in \mathbb{R}^{n \times n}$
satisfying $(D_1 v)_i = v_{i - 1}$ with cyclic index arithmetic via `(finRotate n).symm`. -/
def cyclicShiftMat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if j = (finRotate n).symm i then 1 else 0

/-- Definitional expansion of `Papers.arxiv_2210_09125.cyclicShiftMat`. -/
theorem cyclicShiftMat_def (n : ℕ) :
    cyclicShiftMat n = Matrix.of fun i j ↦ if j = (finRotate n).symm i then 1 else 0 := by rfl

/-- Entry `(i, j)` of `cyclicShiftMat n`. -/
@[simp, grind =]
theorem cyclicShiftMat_apply (n : ℕ) (i j : Fin n) :
    cyclicShiftMat n i j = if j = (finRotate n).symm i then 1 else 0 := by rfl

/-- Action of `cyclicShiftMat n` on a vector `v`: `(D₁ v)ᵢ = v ((finRotate n).symm i)`. -/
@[simp, grind =]
theorem cyclicShiftMat_mulVec {n : ℕ} (v : Fin n → ℝ) :
    cyclicShiftMat n *ᵥ v = fun i ↦ v ((finRotate n).symm i) := by
  ext i
  simp [mulVec, dotProduct]

/-- Action of `(cyclicShiftMat n)ᵀ` on a vector `v`: `(D₁ᵀ v)ᵢ = v (finRotate n i)`. -/
@[simp, grind =]
theorem cyclicShiftMat_transpose_mulVec {n : ℕ} (v : Fin n → ℝ) :
    (cyclicShiftMat n)ᵀ *ᵥ v = fun i ↦ v (finRotate n i) := by
  ext i
  simp only [mulVec, dotProduct, Matrix.transpose_apply, cyclicShiftMat_apply]
  have hkey : ∀ j : Fin n, (i = (finRotate n).symm j) ↔ (j = finRotate n i) :=
    fun j ↦ ⟨fun h ↦ by rw [h, Equiv.apply_symm_apply], fun h ↦ by rw [h, Equiv.symm_apply_apply]⟩
  simp_rw [hkey]
  simp

/-- Left multiplication by `cyclicShiftMat n` cyclically shifts rows backward by
`(finRotate n).symm`. -/
@[simp, grind =]
theorem cyclicShiftMat_mul_apply {n : ℕ} {α : Type*} (A : Matrix (Fin n) α ℝ)
    (i : Fin n) (j : α) :
    (cyclicShiftMat n * A) i j = A ((finRotate n).symm i) j :=
  congrFun (cyclicShiftMat_mulVec fun k ↦ A k j) i

/-- Left multiplication by `(cyclicShiftMat n)ᵀ` cyclically shifts rows forward by `finRotate n`. -/
@[simp, grind =]
theorem cyclicShiftMat_transpose_mul_apply {n : ℕ} {α : Type*} (A : Matrix (Fin n) α ℝ)
    (i : Fin n) (j : α) :
    ((cyclicShiftMat n)ᵀ * A) i j = A (finRotate n i) j :=
  congrFun (cyclicShiftMat_transpose_mulVec fun k ↦ A k j) i

/-- Right orthogonality of the cyclic shift matrix: `cyclicShiftMat n * (cyclicShiftMat n)ᵀ = 1`. -/
theorem cyclicShiftMat_mul_transpose (n : ℕ) :
    cyclicShiftMat n * (cyclicShiftMat n)ᵀ = 1 := by
  ext i j
  rw [cyclicShiftMat_mul_apply, Matrix.transpose_apply, cyclicShiftMat_apply, Matrix.one_apply]
  simp only [(finRotate n).symm.injective.eq_iff]

/-- Left orthogonality of the cyclic shift matrix: `(cyclicShiftMat n)ᵀ * cyclicShiftMat n = 1`. -/
theorem cyclicShiftMat_transpose_mul (n : ℕ) :
    (cyclicShiftMat n)ᵀ * cyclicShiftMat n = 1 := by
  ext i j
  rw [cyclicShiftMat_transpose_mul_apply, cyclicShiftMat_apply, Equiv.symm_apply_apply,
    Matrix.one_apply]
  by_cases hij : i = j <;> simp [hij, eq_comm]

/-- A constant vector is fixed under `cyclicShiftMat n *ᵥ ·`. -/
theorem cyclicShiftMat_mulVec_const {n : ℕ} (c : ℝ) :
    cyclicShiftMat n *ᵥ (fun _ ↦ c) = fun _ ↦ c := by
  rw [cyclicShiftMat_mulVec]

/-- A constant row vector is fixed under `· ᵥ* cyclicShiftMat n`. -/
theorem const_vecMul_cyclicShiftMat {n : ℕ} (c : ℝ) :
    (fun _ ↦ c) ᵥ* cyclicShiftMat n = fun _ ↦ c := by
  rw [← mulVec_transpose, cyclicShiftMat_transpose_mulVec]

/-- Skew-symmetric cyclic central-difference matrix $D_2 = D_1^\top - D_1$ in
$\mathbb{R}^{n \times n}$ satisfying $(D_2 v)_i = v_{i+1} - v_{i-1}$. -/
def diffMat2 (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  (cyclicShiftMat n)ᵀ - cyclicShiftMat n

/-- Definitional expansion of `Papers.arxiv_2210_09125.diffMat2`. -/
theorem diffMat2_def (n : ℕ) :
    diffMat2 n = (cyclicShiftMat n)ᵀ - cyclicShiftMat n := by rfl

/-- Action of `diffMat2 n` on a vector `v`:
`(diffMat2 n *ᵥ v) i = v (finRotate n i) - v ((finRotate n).symm i)`. -/
@[simp, grind =]
theorem diffMat2_mulVec {n : ℕ} (v : Fin n → ℝ) :
    diffMat2 n *ᵥ v = fun i ↦ v (finRotate n i) - v ((finRotate n).symm i) := by
  ext i
  rw [diffMat2_def, sub_mulVec, Pi.sub_apply, cyclicShiftMat_transpose_mulVec,
    cyclicShiftMat_mulVec]

/-- Entry `(i, j)` of `diffMat2 n * A` equals `A (finRotate n i) j - A ((finRotate n).symm i) j`. -/
@[simp, grind =]
theorem diffMat2_mul_apply {n : ℕ} {α : Type*} (A : Matrix (Fin n) α ℝ) (i : Fin n) (j : α) :
    (diffMat2 n * A) i j = A (finRotate n i) j - A ((finRotate n).symm i) j := by
  rw [diffMat2_def, Matrix.sub_mul, Matrix.sub_apply, cyclicShiftMat_transpose_mul_apply,
    cyclicShiftMat_mul_apply]

/-- Skew-symmetry of `diffMat2 n`: `(diffMat2 n)ᵀ = -diffMat2 n`. -/
theorem diffMat2_transpose (n : ℕ) : (diffMat2 n)ᵀ = -diffMat2 n := by
  rw [diffMat2_def, transpose_sub, transpose_transpose, neg_sub]

/-- `diffMat2 n` annihilates constant column vectors on the right. -/
theorem diffMat2_mulVec_const {n : ℕ} (c : ℝ) :
    diffMat2 n *ᵥ (fun _ ↦ c) = 0 := by
  ext i
  simp

/-- `diffMat2 n` annihilates constant row vectors on the left. -/
theorem const_vecMul_diffMat2 {n : ℕ} (c : ℝ) :
    (fun _ ↦ c) ᵥ* diffMat2 n = 0 := by
  rw [← mulVec_transpose, diffMat2_transpose, neg_mulVec, diffMat2_mulVec_const, neg_zero]

/-- Frobenius self-adjointness of the combined linear operator $X \mapsto D_2 X \Theta$:
`frobInner (diffMat2 n * A * thetaMat) B = frobInner A (diffMat2 n * B * thetaMat)`. -/
theorem frobInner_diffMat2_thetaMat_symm {n : ℕ} (A B : Matrix (Fin n) (Fin 2) ℝ) :
    frobInner (diffMat2 n * A * thetaMat) B = frobInner A (diffMat2 n * B * thetaMat) := by
  rw [frobInner_mul_right, frobInner_mul_left, diffMat2_transpose, thetaMat_transpose,
    Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]

/-- `diffMat2 n` annihilates any matrix with identical rows `Matrix.of fun _ j ↦ c j`. -/
@[simp]
theorem diffMat2_mul_const_eq_zero {n : ℕ} {α : Type*} (c : α → ℝ) :
    diffMat2 n * Matrix.of (fun (_ : Fin n) j ↦ c j) = 0 := by
  ext i j
  simp

end SymplecticAndShift

/-! ### Section 3: Disk Polygon Discrete Area `diskArea` and Geometric Bridges -/

section DiskArea

/-- Discrete oriented area $A(f) = \frac{1}{4}\langle F, D_2 F \Theta \rangle$ enclosed by the
boundary polygon with vertex coordinate matrix `F : Matrix (Fin n) (Fin 2) ℝ`. -/
noncomputable def diskArea {n : ℕ} (F : Matrix (Fin n) (Fin 2) ℝ) : ℝ :=
  (1 / 4 : ℝ) * frobInner F (diffMat2 n * F * thetaMat)

/-- Definitional expansion of `Papers.arxiv_2210_09125.diskArea`. -/
theorem diskArea_def {n : ℕ} (F : Matrix (Fin n) (Fin 2) ℝ) :
    diskArea F = (1 / 4 : ℝ) * frobInner F (diffMat2 n * F * thetaMat) := by rfl

private lemma sum_x_diffMat2_y_eq_sum_y_neg_diffMat2_x {n : ℕ} (F : Matrix (Fin n) (Fin 2) ℝ) :
    (∑ i : Fin n, F i 0 * (diffMat2 n *ᵥ fun k ↦ F k 1) i) =
      ∑ i : Fin n, F i 1 * -(diffMat2 n *ᵥ fun k ↦ F k 0) i := by
  change (fun i ↦ F i 0) ⬝ᵥ (diffMat2 n *ᵥ fun k ↦ F k 1) = _
  rw [dotProduct_mulVec, ← mulVec_transpose, diffMat2_transpose, neg_mulVec]
  simp only [dotProduct, Pi.neg_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- First half-inner-product representation of `diskArea`:
$A(f) = \frac{1}{2}\langle x_\Gamma, D_2 y_\Gamma \rangle$. -/
theorem diskArea_eq_half_sum_x_diffMat2_y {n : ℕ} (F : Matrix (Fin n) (Fin 2) ℝ) :
    diskArea F = (1 / 2 : ℝ) * ∑ i, F i 0 * (diffMat2 n *ᵥ fun k ↦ F k 1) i := by
  have hexp : frobInner F (diffMat2 n * F * thetaMat) =
      (∑ i, F i 0 * (diffMat2 n *ᵥ fun k ↦ F k 1) i) +
        ∑ i, F i 1 * -(diffMat2 n *ᵥ fun k ↦ F k 0) i := by
    rw [frobInner_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.sum_univ_two, mul_thetaMat_apply_zero, mul_thetaMat_apply_one, diffMat2_mul_apply,
      diffMat2_mul_apply, diffMat2_mulVec, diffMat2_mulVec]
  rw [diskArea_def, hexp, ← sum_x_diffMat2_y_eq_sum_y_neg_diffMat2_x]
  ring

/-- Second half-inner-product representation of `diskArea`:
$A(f) = \frac{1}{2}\langle y_\Gamma, -D_2 x_\Gamma \rangle$. -/
theorem diskArea_eq_half_sum_y_neg_diffMat2_x {n : ℕ} (F : Matrix (Fin n) (Fin 2) ℝ) :
    diskArea F = (1 / 2 : ℝ) * ∑ i, F i 1 * -(diffMat2 n *ᵥ fun k ↦ F k 0) i := by
  rw [diskArea_eq_half_sum_x_diffMat2_y, sum_x_diffMat2_y_eq_sum_y_neg_diffMat2_x]

/-- Shoelace determinant representation of `diskArea`:
$A(f) = \frac{1}{2}\sum_i (y_i x_{i-1} - x_i y_{i-1})$. -/
theorem diskArea_eq_half_sum_det {n : ℕ} (F : Matrix (Fin n) (Fin 2) ℝ) :
    diskArea F =
      (1 / 2 : ℝ) * ∑ i, (F i 1 * F ((finRotate n).symm i) 0 -
        F i 0 * F ((finRotate n).symm i) 1) := by
  rw [diskArea_eq_half_sum_x_diffMat2_y]
  congr 1
  simp only [diffMat2_mulVec, mul_sub, Finset.sum_sub_distrib]
  have hrot : (∑ i : Fin n, F i 0 * F (finRotate n i) 1) =
      ∑ j : Fin n, F j 1 * F ((finRotate n).symm j) 0 := by
    rw [← (finRotate n).symm.sum_comp (fun i ↦ F i 0 * F (finRotate n i) 1)]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Equiv.apply_symm_apply, mul_comm]
  rw [hrot]

/-- Central-angle sine sum representation of `diskArea`:
$A(\mathrm{angleMatrix}(t)) = \frac{1}{2}\sum_i \sin(t_i - t_{i-1})$. -/
theorem diskArea_angleMatrix {n : ℕ} (t : Fin n → ℝ) :
    diskArea (angleMatrix t) =
      (1 / 2 : ℝ) * ∑ i, Real.sin (t i - t ((finRotate n).symm i)) := by
  rw [diskArea_eq_half_sum_det]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [angleMatrix_apply_zero, angleMatrix_apply_one, angleMatrix_apply_zero,
    angleMatrix_apply_one, ← Real.sin_sub]

/-- Planar `Polygon` in `EuclideanSpace ℝ (Fin 2)` whose `i`-th vertex is row `F i` of the
boundary coordinate matrix `F : Matrix (Fin n) (Fin 2) ℝ`. -/
def boundaryPolygon {n : ℕ} (F : Matrix (Fin n) (Fin 2) ℝ) :
    Polygon (EuclideanSpace ℝ (Fin 2)) n :=
  ⟨fun i ↦ WithLp.toLp 2 (F i)⟩

/-- Definitional expansion of `Papers.arxiv_2210_09125.boundaryPolygon`. -/
theorem boundaryPolygon_def {n : ℕ} (F : Matrix (Fin n) (Fin 2) ℝ) :
    boundaryPolygon F = ⟨fun i ↦ WithLp.toLp 2 (F i)⟩ := by rfl

/-- Vertex `i` of `boundaryPolygon F` is `WithLp.toLp 2 (F i)`. -/
@[simp, grind =]
theorem boundaryPolygon_apply {n : ℕ} (F : Matrix (Fin n) (Fin 2) ℝ) (i : Fin n) :
    boundaryPolygon F i = WithLp.toLp 2 (F i) := by rfl

/-- Exact bridge between `diskArea F` and `Polygon.signedArea` under the canonical right-handed
orientation `EuclideanGeometry.stdPlaneOrientation` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem diskArea_eq_signedArea_boundaryPolygon {n : ℕ} (F : Matrix (Fin n) (Fin 2) ℝ) :
    diskArea F = (boundaryPolygon F).signedArea EuclideanGeometry.stdPlaneOrientation := by
  rw [diskArea_eq_half_sum_det, Polygon.signedArea_stdPlaneOrientation_eq_sum_det, one_div]
  congr 1
  rw [← (finRotate n).symm.sum_comp (fun i ↦
    boundaryPolygon F i 0 * boundaryPolygon F (finRotate n i) 1 -
      boundaryPolygon F i 1 * boundaryPolygon F (finRotate n i) 0)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Equiv.apply_symm_apply, boundaryPolygon_apply, PiLp.toLp_apply]
  ring

/-- A constant boundary coordinate matrix (all boundary vertices collapsed to a single point `c`)
has `diskArea` equal to `0`. -/
@[simp]
theorem diskArea_const {n : ℕ} (c : Fin 2 → ℝ) :
    diskArea (Matrix.of fun (_ : Fin n) j ↦ c j) = 0 := by
  rw [diskArea_def, diffMat2_mul_const_eq_zero, Matrix.zero_mul, frobInner_zero_right, mul_zero]

/-- Quadratic expansion of `diskArea (F + G)` using the Frobenius symmetry of
$X \mapsto D_2 X \Theta$. -/
theorem diskArea_add {n : ℕ} (F G : Matrix (Fin n) (Fin 2) ℝ) :
    diskArea (F + G) =
      diskArea F + diskArea G + (1 / 2 : ℝ) * frobInner (diffMat2 n * F * thetaMat) G := by
  simp only [diskArea_def, Matrix.mul_add, Matrix.add_mul, frobInner_add_left, frobInner_add_right]
  have hsymm : frobInner F (diffMat2 n * G * thetaMat) =
      frobInner (diffMat2 n * F * thetaMat) G := by
    rw [frobInner_comm, frobInner_diffMat2_thetaMat_symm, frobInner_comm]
  have hcomm : frobInner G (diffMat2 n * F * thetaMat) =
      frobInner (diffMat2 n * F * thetaMat) G := frobInner_comm _ _
  linarith

/-- Translation invariance of `diskArea` under shifting all boundary vertices by `c : Fin 2 → ℝ`. -/
theorem diskArea_add_const {n : ℕ} (F : Matrix (Fin n) (Fin 2) ℝ) (c : Fin 2 → ℝ) :
    diskArea (F + Matrix.of fun _ j ↦ c j) = diskArea F := by
  rw [diskArea_add, diskArea_const, frobInner_diffMat2_thetaMat_symm, diffMat2_mul_const_eq_zero,
    Matrix.zero_mul, frobInner_zero_right]
  ring

/-- Negating the $y$-column (second column) of `F` negates `diskArea F`. -/
theorem diskArea_neg_y {n : ℕ} (F : Matrix (Fin n) (Fin 2) ℝ) :
    diskArea (Matrix.of fun i (j : Fin 2) ↦ if j = 0 then F i 0 else -F i 1) = -diskArea F := by
  rw [diskArea_eq_half_sum_x_diffMat2_y, diskArea_eq_half_sum_x_diffMat2_y]
  have hcol : (fun k ↦ (Matrix.of fun i (j : Fin 2) ↦ if j = 0 then F i 0 else -F i 1) k 1) =
      -(fun k ↦ F k 1) := by
    ext k
    simp
  rw [hcol, mulVec_neg]
  simp only [of_apply, ↓reduceIte, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, mul_neg]

private lemma finRotate_symm_zero_eq_last (m : ℕ) :
    (finRotate (m + 1)).symm 0 = Fin.last m := by
  refine (finRotate (m + 1)).symm_apply_eq.mpr ?_
  ext
  simp

private lemma finRotate_symm_succ_eq_castSucc {m : ℕ} (k : Fin m) :
    (finRotate (m + 1)).symm k.succ = k.castSucc :=
  (finRotate (m + 1)).symm_apply_eq.mpr (Fin.finRotate_castSucc k).symm

private lemma sum_succ_sub_castSucc {m : ℕ} (f : Fin (m + 1) → ℝ) :
    ∑ k : Fin m, (f k.succ - f k.castSucc) = f (Fin.last m) - f 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.succ_castSucc]
    have hstep : ∑ k : Fin m, (f k.succ.castSucc - f k.castSucc.castSucc) =
        f (Fin.last m).castSucc - f 0 := by
      simpa only [Function.comp_apply, Fin.castSucc_zero] using ih (f ∘ Fin.castSucc)
    rw [hstep, Fin.succ_last]
    ring

/-- **Strict area bound on the unit disk**: for `n ≥ 1` and any monotone central-angle tuple
`t : Fin n → ℝ` with total span `t ⟨n - 1, _⟩ - t ⟨0, _⟩ ≤ 2π`, the discrete polygon area
`diskArea (angleMatrix t)` is strictly less than `π`. -/
theorem diskArea_angleMatrix_lt_pi {n : ℕ} (hn : 1 ≤ n) {t : Fin n → ℝ} (ht : Monotone t)
    (hspan : t ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ - t ⟨0, hn⟩ ≤ 2 * Real.pi) :
    diskArea (angleMatrix t) < Real.pi := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hlast_eq : (⟨m + 1 - 1, Nat.sub_lt hn Nat.one_pos⟩ : Fin (m + 1)) = Fin.last m := by rfl
  have hzero_eq : (⟨0, hn⟩ : Fin (m + 1)) = 0 := by rfl
  rw [hlast_eq, hzero_eq] at hspan
  let δ : Fin (m + 1) → ℝ :=
    Fin.cases (2 * Real.pi - (t (Fin.last m) - t 0)) (fun k ↦ t k.succ - t k.castSucc)
  have hδ_nonneg : ∀ i : Fin (m + 1), 0 ≤ δ i := by
    refine Fin.cases (by dsimp [δ]; linarith) fun k ↦ ?_
    dsimp [δ]
    exact sub_nonneg.mpr (ht (Fin.castSucc_le_succ k))
  have hδ_sum : ∑ i : Fin (m + 1), δ i = 2 * Real.pi := by
    rw [Fin.sum_univ_succ]
    simp only [δ, Fin.cases_zero, Fin.cases_succ, sum_succ_sub_castSucc]
    ring
  have hsin_eq : ∀ i : Fin (m + 1),
      Real.sin (t i - t ((finRotate (m + 1)).symm i)) = Real.sin (δ i) := by
    refine Fin.cases ?_ fun k ↦ ?_
    · rw [finRotate_symm_zero_eq_last]
      have harg : t 0 - t (Fin.last m) = δ 0 - 2 * Real.pi := by
        dsimp [δ]
        ring
      rw [harg, Real.sin_sub_two_pi]
    · rw [finRotate_symm_succ_eq_castSucc]
      rfl
  have hexists_pos : ∃ i ∈ (Finset.univ : Finset (Fin (m + 1))), 0 < δ i := by
    by_contra! hall
    have hle : ∑ i : Fin (m + 1), δ i ≤ 0 := Finset.sum_nonpos hall
    linarith [Real.pi_pos]
  have hsum_lt : ∑ i : Fin (m + 1), Real.sin (δ i) < 2 * Real.pi := by
    rw [← hδ_sum]
    obtain ⟨i₀, hi₀_mem, hi₀_pos⟩ := hexists_pos
    exact Finset.sum_lt_sum (fun i _ ↦ Real.sin_le (hδ_nonneg i))
      ⟨i₀, hi₀_mem, Real.sin_lt hi₀_pos⟩
  rw [diskArea_angleMatrix]
  simp_rw [hsin_eq]
  linarith

/-- Non-strict area bound `diskArea (angleMatrix t) ≤ π` for `n ≥ 1` and monotone central angles
spanning at most `2π`. -/
theorem diskArea_angleMatrix_le_pi {n : ℕ} (hn : 1 ≤ n) {t : Fin n → ℝ} (ht : Monotone t)
    (hspan : t ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ - t ⟨0, hn⟩ ≤ 2 * Real.pi) :
    diskArea (angleMatrix t) ≤ Real.pi :=
  (diskArea_angleMatrix_lt_pi hn ht hspan).le

/-- Equally spaced central angles $t_i = \frac{2\pi i}{n}$ of a regular $n$-gon inscribed in the
unit circle. -/
noncomputable def regularAngles (n : ℕ) : Fin n → ℝ :=
  fun i ↦ 2 * Real.pi * (i : ℕ) / n

/-- Definitional expansion of `Papers.arxiv_2210_09125.regularAngles`. -/
theorem regularAngles_def (n : ℕ) :
    regularAngles n = fun i : Fin n ↦ 2 * Real.pi * (i : ℕ) / n := by rfl

/-- Evaluation of `regularAngles n` at index `i : Fin n`. -/
@[simp, grind =]
theorem regularAngles_apply (n : ℕ) (i : Fin n) :
    regularAngles n i = 2 * Real.pi * (i : ℕ) / n := by rfl

/-- `regularAngles n` is monotone for every `n : ℕ`. -/
theorem monotone_regularAngles (n : ℕ) : Monotone (regularAngles n) := by
  intro i j hij
  simp only [regularAngles_apply]
  have hij' : ((i : ℕ) : ℝ) ≤ (j : ℕ) := Nat.cast_le.mpr hij
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hij' (by positivity)) (Nat.cast_nonneg n)

/-- For `n ≥ 1`, the total angle span of `regularAngles n` satisfies
`regularAngles n ⟨n - 1, _⟩ - regularAngles n ⟨0, _⟩ ≤ 2π`. -/
theorem regularAngles_span_le_two_pi {n : ℕ} (hn : 1 ≤ n) :
    regularAngles n ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ - regularAngles n ⟨0, hn⟩ ≤
      2 * Real.pi := by
  simp only [regularAngles_apply, Nat.cast_zero, mul_zero, zero_div, sub_zero]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [div_le_iff₀ hn_pos]
  have hsub : (((n - 1 : ℕ) : ℝ)) ≤ n := by exact_mod_cast Nat.sub_le n 1
  exact mul_le_mul_of_nonneg_left hsub (by positivity)

/-- Closed-form discrete area of the regular unit-circle $n$-gon (`n ≥ 1`):
`diskArea (angleMatrix (regularAngles n)) = (n / 2) * sin (2π / n)`. -/
theorem diskArea_angleMatrix_regularAngles {n : ℕ} (hn : 1 ≤ n) :
    diskArea (angleMatrix (regularAngles n)) =
      ((n : ℝ) / 2) * Real.sin (2 * Real.pi / n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm : ∀ i : Fin (m + 1),
      Real.sin (regularAngles (m + 1) i -
        regularAngles (m + 1) ((finRotate (m + 1)).symm i)) =
        Real.sin (2 * Real.pi / (m + 1 : ℕ)) := by
    refine Fin.cases ?_ fun k ↦ ?_
    · rw [finRotate_symm_zero_eq_last]
      simp only [regularAngles_apply, Fin.val_zero, Nat.cast_zero, mul_zero, zero_div,
        Fin.val_last, zero_sub]
      have harg : -(2 * Real.pi * (m : ℝ) / ((m + 1 : ℕ) : ℝ)) =
          2 * Real.pi / ((m + 1 : ℕ) : ℝ) - 2 * Real.pi := by
        push_cast
        field_simp [hm_ne]
        ring
      rw [harg, Real.sin_sub_two_pi]
    · rw [finRotate_symm_succ_eq_castSucc]
      simp only [regularAngles_apply, Fin.val_succ, Fin.val_castSucc]
      congr 1
      push_cast
      field_simp [hm_ne]
      ring
  rw [diskArea_angleMatrix]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Concrete intended-domain witness: the regular square (`n = 4`) inscribed in the unit circle has
`diskArea` equal to `2`. -/
theorem diskArea_angleMatrix_regularAngles_four :
    diskArea (angleMatrix (regularAngles 4)) = 2 := by
  rw [diskArea_angleMatrix_regularAngles (by decide : 1 ≤ 4)]
  have harg : (2 * Real.pi / (4 : ℕ) : ℝ) = Real.pi / 2 := by
    push_cast
    ring
  rw [harg, Real.sin_pi_div_two]
  norm_num

end DiskArea

end Papers.arxiv_2210_09125

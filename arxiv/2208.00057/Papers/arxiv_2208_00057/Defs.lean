module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes J. Brust, Zichao (Wendy) Di,
   Sven Leyffer, Cosmin G. Petra, "Compact representations of structured BFGS matrices",
   arXiv:2208.00057 (v1), https://arxiv.org/abs/2208.00057, DOI:
   https://doi.org/10.1007/s10589-021-00297-0. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.QuasiNewton
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Foundational Matrices, Structured BFGS Recurrences, and Limited-Memory Window Operators

This module formalizes under standard Lean axioms the matrix building blocks, standard and
structured Broyden–Fletcher–Goldfarb–Shanno (BFGS) recursive Hessian updates, and limited-memory
sliding-window update operators for structured quasi-Newton optimization.

## Main declarations

* **History column matrices and bordering**:
  `Papers.«arxiv-2208.00057».colMatrix`, `Papers.«arxiv-2208.00057».appendCol`, and
  `Papers.«arxiv-2208.00057».borderMatrix`, together with column-appending algebraic identities
  (`colMatrix_succ`, `mul_appendCol`, `add_appendCol`, `appendCol_mulVec_snoc`,
  `transpose_appendCol_mulVec`, `mul_fromCols_appendCol`, `transpose_fromCols_appendCol_mul`).
* **Triangular and diagonal decompositions**:
  `Papers.«arxiv-2208.00057».strictLowerPart`, `Papers.«arxiv-2208.00057».upperTriPart`, and
  `Papers.«arxiv-2208.00057».diagPart`, with additive decompositions
  (`strictLowerPart_add_upperTriPart`, `diagPart_add_strictLowerPart_add_transpose_of_isSymm`),
  determinant and invertibility characterizations (`det_upperTriPart`, `det_diagPart`,
  `isUnit_upperTriPart_iff`, `isUnit_diagPart_iff`, `posDef_diagPart_iff`), and `Fin (k + 1)`
  bordering formulas (`transpose_appendCol_mul_appendCol`,
  `strictLowerPart_transpose_appendCol_mul_appendCol`,
  `upperTriPart_transpose_appendCol_mul_appendCol`,
  `diagPart_transpose_appendCol_mul_appendCol`,
  `symmPart_transpose_appendCol_mul_appendCol`).
* **Standard and structured BFGS recurrences (S-BFGS-M and S-BFGS-P)**:
  `Papers.«arxiv-2208.00057».bfgsStep`, `Papers.«arxiv-2208.00057».bfgsSeq`,
  `Papers.«arxiv-2208.00057».sbfgsHessVec`, `Papers.«arxiv-2208.00057».sbfgsSecantVec`,
  `Papers.«arxiv-2208.00057».sbfgsmStep`, `Papers.«arxiv-2208.00057».sbfgsmSeq`,
  `Papers.«arxiv-2208.00057».sbfgsmFullSeq`, `Papers.«arxiv-2208.00057».sbfgspStep`,
  `Papers.«arxiv-2208.00057».sbfgspSeq`, `Papers.«arxiv-2208.00057».sbfgspHatSeq`, and
  `Papers.«arxiv-2208.00057».sbfgspFullSeq`, bridging directly to `Optimization.bfgsUpdate`
  (`bfgsStep_eq_bfgsUpdate`) and proving symmetry, hereditary positive definiteness, secant
  equations, rank-at-most-two structure (`rank_sbfgspStep_sub_le_two`), and coincidence of
  S-BFGS-P with S-BFGS-M for constant known Hessians (`sbfgspSeq_eq_sbfgsmSeq_of_const`).
* **Limited-memory window operators**:
  `Papers.«arxiv-2208.00057».dropFirstCol`, `Papers.«arxiv-2208.00057».dropFirstRow`,
  `Papers.«arxiv-2208.00057».dropFirstRowCol`, `Papers.«arxiv-2208.00057».colUpdate`,
  `Papers.«arxiv-2208.00057».prodUpdate`, and `Papers.«arxiv-2208.00057».lmColSeq`, together with
  branch characterizations (`colUpdate_of_lt`, `colUpdate_of_ge`, `prodUpdate_of_lt`,
  `prodUpdate_of_ge`), exact product-update identities
  (`transpose_colUpdate_mul_colUpdate_eq_prodUpdate`, `diagPart_prodUpdate`,
  `upperTriPart_prodUpdate`, `strictLowerPart_prodUpdate`), and sliding-window indexing
  (`lmColSeq_apply`, `lmColSeq_eq_colMatrix_of_le`).

## Source correspondence

Anchored to `main_coap.tex` (`arXiv:2208.00057v1`):
* Section 1 (`\label{sec:intro}`), equations `\label{eq:intro_bfgs}`, `\label{eq:intro_cbfgs}`,
  `\label{eq:intro_sbfgsm}`, and `\label{eq:intro_sbfgsp}` (lines 262–415):
  `colMatrix`, `strictLowerPart`, `upperTriPart`, `diagPart`, `bfgsStep`, `bfgsSeq`,
  `sbfgsSecantVec`, `sbfgsmStep`, `sbfgsmSeq`, `sbfgsmFullSeq`, `sbfgspStep`, `sbfgspSeq`,
  `sbfgspHatSeq`, `sbfgspFullSeq`, and their symmetry, positive definiteness, secant, and rank-2
  properties.
* Section 2 preamble (`\label{sec:compact}`), equations `\label{eq:comp_usu}` and
  `\label{eq:comp_vsv}` (lines 417–432, 570–583):
  `sbfgsHessVec`, history column matrices, and triangular/diagonal Gram decompositions.
* Section 2.3 (`\label{subsec:limitedmemory}`) and Algorithms 1–2 (lines 814–861, 1050–1078,
  1165–1218):
  `dropFirstCol`, `dropFirstRow`, `dropFirstRowCol`, `colUpdate`, `prodUpdate`, `lmColSeq`, and
  the `prodUpdate` formulas for `Sᵀ U`, `D`, `R`, and `L`.
-/

@[expose] public section

open Matrix

namespace Papers.arxiv_2208_00057

/-! ### History Column Matrices and Single-Column Appending -/

section HistoryMatrices

/-- Collect the first `k` vectors `v 0, …, v (k - 1)` of a sequence `v : ℕ → ι → ℝ` as the columns
of an `ι × Fin k` real matrix `[ v₀, …, v_{k-1} ]`. -/
def colMatrix {ι : Type*} (v : ℕ → ι → ℝ) (k : ℕ) : Matrix ι (Fin k) ℝ :=
  Matrix.of fun i j ↦ v j.val i

/-- Definitional unfolding of `colMatrix`. -/
theorem colMatrix_def {ι : Type*} (v : ℕ → ι → ℝ) (k : ℕ) :
    colMatrix v k = Matrix.of fun i j ↦ v j.val i := rfl

/-- Entry `(i, j)` of `colMatrix v k` equals component `i` of vector `v j.val`. -/
@[simp, grind =]
theorem colMatrix_apply {ι : Type*} (v : ℕ → ι → ℝ) (k : ℕ) (i : ι) (j : Fin k) :
    colMatrix v k i j = v j.val i := rfl

/-- At horizon `k = 0`, `colMatrix v 0` is the zero `ι × Fin 0` matrix. -/
theorem colMatrix_zero {ι : Type*} (v : ℕ → ι → ℝ) : colMatrix v 0 = 0 := by
  ext _ j
  exact Fin.elim0 j

/-- Append a single column vector `v : ι → ℝ` to the right of an `ι × Fin k` matrix `A`, forming
`[ A, v ] : Matrix ι (Fin (k + 1)) ℝ`. -/
def appendCol {ι : Type*} {k : ℕ} (A : Matrix ι (Fin k) ℝ) (v : ι → ℝ) :
    Matrix ι (Fin (k + 1)) ℝ :=
  Matrix.of fun i j ↦ Fin.lastCases (v i) (fun j' ↦ A i j') j

/-- Definitional unfolding of `appendCol`. -/
theorem appendCol_def {ι : Type*} {k : ℕ} (A : Matrix ι (Fin k) ℝ) (v : ι → ℝ) :
    appendCol A v = Matrix.of fun i j ↦ Fin.lastCases (v i) (fun j' ↦ A i j') j := rfl

/-- Evaluating `appendCol A v` on a cast-successor column index recovers `A`. -/
@[simp, grind =]
theorem appendCol_castSucc {ι : Type*} {k : ℕ} (A : Matrix ι (Fin k) ℝ) (v : ι → ℝ)
    (i : ι) (j : Fin k) :
    appendCol A v i j.castSucc = A i j := by
  simp [appendCol_def]

/-- Evaluating `appendCol A v` on the final column index `Fin.last k` recovers `v`. -/
@[simp, grind =]
theorem appendCol_last {ι : Type*} {k : ℕ} (A : Matrix ι (Fin k) ℝ) (v : ι → ℝ) (i : ι) :
    appendCol A v i (Fin.last k) = v i := by
  simp [appendCol_def]

/-- Appending the zero vector to the zero matrix yields the zero matrix. -/
theorem appendCol_zero_zero {ι : Type*} {k : ℕ} :
    appendCol (0 : Matrix ι (Fin k) ℝ) (0 : ι → ℝ) = 0 := by
  ext i j
  refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;> simp

/-- Extending `colMatrix v` from `k` to `k + 1` columns appends `v k` on the right. -/
theorem colMatrix_succ {ι : Type*} (v : ℕ → ι → ℝ) (k : ℕ) :
    colMatrix v (k + 1) = appendCol (colMatrix v k) (v k) := by
  ext i j
  refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;> simp

/-- Left matrix multiplication distributes into `appendCol`. -/
theorem mul_appendCol {ι₁ ι₂ : Type*} [Fintype ι₂] {k : ℕ}
    (M : Matrix ι₁ ι₂ ℝ) (A : Matrix ι₂ (Fin k) ℝ) (v : ι₂ → ℝ) :
    M * appendCol A v = appendCol (M * A) (M *ᵥ v) := by
  ext i j
  refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;> simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- Matrix addition distributes componentwise over `appendCol`. -/
theorem add_appendCol {ι : Type*} {k : ℕ}
    (A B : Matrix ι (Fin k) ℝ) (u v : ι → ℝ) :
    appendCol A u + appendCol B v = appendCol (A + B) (u + v) := by
  ext i j
  refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;> simp

/-- Scalar multiplication distributes into `appendCol`. -/
theorem smul_appendCol {ι : Type*} {k : ℕ}
    (c : ℝ) (A : Matrix ι (Fin k) ℝ) (v : ι → ℝ) :
    c • appendCol A v = appendCol (c • A) (c • v) := by
  ext i j
  refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;> simp

/-- Matrix-vector product of `appendCol A v` with an extended vector `Fin.snoc x c`. -/
theorem appendCol_mulVec_snoc {ι : Type*} {k : ℕ}
    (A : Matrix ι (Fin k) ℝ) (v : ι → ℝ) (x : Fin k → ℝ) (c : ℝ) :
    appendCol A v *ᵥ Fin.snoc x c = A *ᵥ x + c • v := by
  ext i
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, mul_comm c (v i)]

/-- Matrix-vector product of `(appendCol A v)ᵀ` with a vector `x : ι → ℝ` appends `v ⬝ᵥ x` to
`Aᵀ *ᵥ x`. -/
theorem transpose_appendCol_mulVec {ι : Type*} [Fintype ι] {k : ℕ}
    (A : Matrix ι (Fin k) ℝ) (v x : ι → ℝ) :
    (appendCol A v)ᵀ *ᵥ x = Fin.snoc (Aᵀ *ᵥ x) (v ⬝ᵥ x) := by
  ext j
  refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;> simp [Matrix.mulVec, dotProduct]

/-- Left-multiplying a two-block column matrix `Matrix.fromCols` of column-appended blocks
distributes into `appendCol` on each block. -/
theorem mul_fromCols_appendCol {ι₁ ι₂ : Type*} [Fintype ι₂] {k : ℕ}
    (M : Matrix ι₁ ι₂ ℝ) (A₁ A₂ : Matrix ι₂ (Fin k) ℝ) (v₁ v₂ : ι₂ → ℝ) :
    M * Matrix.fromCols (appendCol A₁ v₁) (appendCol A₂ v₂) =
      Matrix.fromCols (appendCol (M * A₁) (M *ᵥ v₁)) (appendCol (M * A₂) (M *ᵥ v₂)) := by
  rw [Matrix.mul_fromCols, mul_appendCol, mul_appendCol]

end HistoryMatrices

/-! ### Triangular and Diagonal Matrix Decompositions and `Fin (k + 1)` Bordering -/

section TriangularDecompositions

/-- Strictly lower triangular part $L_k$ of a `Fin k × Fin k` matrix `A`, retaining entries with
`j < i` and setting entries on and above the diagonal to zero. -/
def strictLowerPart {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦ if j < i then A i j else 0

/-- Definitional unfolding of `strictLowerPart`. -/
theorem strictLowerPart_def {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) :
    strictLowerPart A = Matrix.of fun i j ↦ if j < i then A i j else 0 := rfl

/-- Entrywise formula for `strictLowerPart`. -/
@[simp, grind =]
theorem strictLowerPart_apply {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (i j : Fin k) :
    strictLowerPart A i j = if j < i then A i j else 0 := rfl

/-- The strictly lower triangular part of the zero matrix is zero. -/
theorem strictLowerPart_zero (k : ℕ) :
    strictLowerPart (0 : Matrix (Fin k) (Fin k) ℝ) = 0 := by
  ext i j
  simp

/-- Upper triangular part $R_k$ (including the main diagonal) of a `Fin k × Fin k` matrix `A`,
retaining entries with `i ≤ j` and setting strictly lower entries to zero. -/
def upperTriPart {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦ if i ≤ j then A i j else 0

/-- Definitional unfolding of `upperTriPart`. -/
theorem upperTriPart_def {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) :
    upperTriPart A = Matrix.of fun i j ↦ if i ≤ j then A i j else 0 := rfl

/-- Entrywise formula for `upperTriPart`. -/
@[simp, grind =]
theorem upperTriPart_apply {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (i j : Fin k) :
    upperTriPart A i j = if i ≤ j then A i j else 0 := rfl

/-- The upper triangular part of the zero matrix is zero. -/
theorem upperTriPart_zero (k : ℕ) :
    upperTriPart (0 : Matrix (Fin k) (Fin k) ℝ) = 0 := by
  ext i j
  simp

/-- Diagonal part $D_k = \mathrm{diag}(A_{00}, \dots, A_{k-1,k-1})$ of a `Fin k × Fin k` matrix
`A`. -/
def diagPart {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.diagonal (Matrix.diag A)

/-- Definitional unfolding of `diagPart`. -/
theorem diagPart_def {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) :
    diagPart A = Matrix.diagonal (Matrix.diag A) := rfl

/-- Entrywise formula for `diagPart`. -/
@[simp, grind =]
theorem diagPart_apply {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (i j : Fin k) :
    diagPart A i j = if i = j then A i i else 0 := by
  simp [diagPart_def, Matrix.diagonal_apply]

/-- The diagonal part of the zero matrix is zero. -/
theorem diagPart_zero (k : ℕ) :
    diagPart (0 : Matrix (Fin k) (Fin k) ℝ) = 0 := by
  ext i j
  simp

/-- `diagPart A` is symmetric for every `A`. -/
theorem isSymm_diagPart {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) : (diagPart A).IsSymm :=
  Matrix.isSymm_diagonal (Matrix.diag A)

/-- Transposing `diagPart A` leaves it unchanged. -/
theorem transpose_diagPart {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) :
    (diagPart A)ᵀ = diagPart A :=
  (isSymm_diagPart A).eq

/-- Decomposition of any square matrix into its strictly lower triangular and upper triangular
parts: `strictLowerPart A + upperTriPart A = A`. -/
theorem strictLowerPart_add_upperTriPart {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) :
    strictLowerPart A + upperTriPart A = A := by
  ext i j
  by_cases h : j < i
  · simp [h, not_le_of_gt h]
  · simp [h, le_of_not_gt h]

/-- Subtracting `strictLowerPart A` from `A` yields `upperTriPart A`. -/
theorem sub_strictLowerPart_eq_upperTriPart {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) :
    A - strictLowerPart A = upperTriPart A :=
  sub_eq_of_eq_add' (strictLowerPart_add_upperTriPart A).symm

/-- The symmetrized lower-plus-diagonal combination
`diagPart A + strictLowerPart A + (strictLowerPart A)ᵀ` is always symmetric, even when `A` is not
symmetric. -/
theorem isSymm_diagPart_add_strictLowerPart_add_transpose {k : ℕ}
    (A : Matrix (Fin k) (Fin k) ℝ) :
    (diagPart A + strictLowerPart A + (strictLowerPart A)ᵀ).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_add, transpose_diagPart,
    Matrix.transpose_transpose, add_assoc, add_comm (strictLowerPart A)ᵀ (strictLowerPart A),
    ← add_assoc]

/-- Symmetric triangular-diagonal decomposition: if `A` is symmetric, then
`diagPart A + strictLowerPart A + (strictLowerPart A)ᵀ = A`. -/
theorem diagPart_add_strictLowerPart_add_transpose_of_isSymm {k : ℕ}
    {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.IsSymm) :
    diagPart A + strictLowerPart A + (strictLowerPart A)ᵀ = A := by
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij, hij.ne, not_lt_of_gt hij, hA.apply i j]
  · simp
  · simp [hji, hji.ne', not_lt_of_gt hji]

/-- `upperTriPart A` is upper triangular (`BlockTriangular id`). -/
theorem blockTriangular_upperTriPart {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) :
    (upperTriPart A).BlockTriangular id := by
  intro i j hij
  simp only [upperTriPart_apply, id_eq] at hij ⊢
  exact ite_eq_right_iff.mpr fun hle ↦ absurd hij (not_lt_of_ge hle)

/-- Determinant of `upperTriPart A` equals the product of the diagonal entries of `A`. -/
theorem det_upperTriPart {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) :
    (upperTriPart A).det = ∏ i, A i i := by
  rw [Matrix.det_of_isUpperTriangular (blockTriangular_upperTriPart A)]
  exact Finset.prod_congr rfl fun i _ ↦ by simp

/-- Determinant of `diagPart A` equals the product of the diagonal entries of `A`. -/
theorem det_diagPart {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) :
    (diagPart A).det = ∏ i, A i i := by
  simp [diagPart_def]

/-- `upperTriPart A` is a unit in `Matrix (Fin k) (Fin k) ℝ` if and only if every diagonal entry of
`A` is nonzero. -/
theorem isUnit_upperTriPart_iff {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} :
    IsUnit (upperTriPart A) ↔ ∀ i, A i i ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_upperTriPart, Finset.prod_ne_zero_iff]
  simp

/-- `diagPart A` is a unit in `Matrix (Fin k) (Fin k) ℝ` if and only if every diagonal entry of `A`
is nonzero. -/
theorem isUnit_diagPart_iff {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} :
    IsUnit (diagPart A) ↔ ∀ i, A i i ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_diagPart, Finset.prod_ne_zero_iff]
  simp

/-- `diagPart A` is positive definite if and only if every diagonal entry of `A` is strictly
positive. -/
theorem posDef_diagPart_iff {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} :
    (diagPart A).PosDef ↔ ∀ i, 0 < A i i := by
  rw [diagPart_def, Matrix.posDef_diagonal_iff]
  rfl

/-- Border a `Fin k × Fin k` matrix `M` by a right column `c : Fin k → ℝ`, a bottom row
`r : Fin k → ℝ`, and a bottom-right corner scalar `d : ℝ` to form `[ M, c ; rᵀ, d ]` on
`Fin (k + 1) × Fin (k + 1)`. -/
def borderMatrix {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (c r : Fin k → ℝ) (d : ℝ) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.lastCases
      (Fin.lastCases d (fun j' ↦ r j') j)
      (fun i' ↦ Fin.lastCases (c i') (fun j' ↦ M i' j') j)
      i

/-- Definitional unfolding of `borderMatrix`. -/
theorem borderMatrix_def {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (c r : Fin k → ℝ) (d : ℝ) :
    borderMatrix M c r d =
      Matrix.of fun i j ↦
        Fin.lastCases
          (Fin.lastCases d (fun j' ↦ r j') j)
          (fun i' ↦ Fin.lastCases (c i') (fun j' ↦ M i' j') j)
          i := rfl

/-- Leading `k × k` block of `borderMatrix M c r d`. -/
@[simp, grind =]
theorem borderMatrix_castSucc_castSucc {k : ℕ}
    (M : Matrix (Fin k) (Fin k) ℝ) (c r : Fin k → ℝ) (d : ℝ) (i j : Fin k) :
    borderMatrix M c r d i.castSucc j.castSucc = M i j := by
  simp [borderMatrix_def]

/-- Top-right column border of `borderMatrix M c r d`. -/
@[simp, grind =]
theorem borderMatrix_castSucc_last {k : ℕ}
    (M : Matrix (Fin k) (Fin k) ℝ) (c r : Fin k → ℝ) (d : ℝ) (i : Fin k) :
    borderMatrix M c r d i.castSucc (Fin.last k) = c i := by
  simp [borderMatrix_def]

/-- Bottom-left row border of `borderMatrix M c r d`. -/
@[simp, grind =]
theorem borderMatrix_last_castSucc {k : ℕ}
    (M : Matrix (Fin k) (Fin k) ℝ) (c r : Fin k → ℝ) (d : ℝ) (j : Fin k) :
    borderMatrix M c r d (Fin.last k) j.castSucc = r j := by
  simp [borderMatrix_def]

/-- Bottom-right scalar corner of `borderMatrix M c r d`. -/
@[simp, grind =]
theorem borderMatrix_last_last {k : ℕ}
    (M : Matrix (Fin k) (Fin k) ℝ) (c r : Fin k → ℝ) (d : ℝ) :
    borderMatrix M c r d (Fin.last k) (Fin.last k) = d := by
  simp [borderMatrix_def]

/-- Transposing `borderMatrix M c r d` transposes `M` and swaps the border vectors `c` and `r`. -/
theorem transpose_borderMatrix {k : ℕ}
    (M : Matrix (Fin k) (Fin k) ℝ) (c r : Fin k → ℝ) (d : ℝ) :
    (borderMatrix M c r d)ᵀ = borderMatrix Mᵀ r c d := by
  ext i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;> simp

/-- Addition of `borderMatrix` matrices acts componentwise on all four pieces. -/
theorem add_borderMatrix {k : ℕ}
    (M₁ M₂ : Matrix (Fin k) (Fin k) ℝ) (c₁ c₂ r₁ r₂ : Fin k → ℝ) (d₁ d₂ : ℝ) :
    borderMatrix M₁ c₁ r₁ d₁ + borderMatrix M₂ c₂ r₂ d₂ =
      borderMatrix (M₁ + M₂) (c₁ + c₂) (r₁ + r₂) (d₁ + d₂) := by
  ext i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;> simp

/-- Negation of `borderMatrix` negates all four pieces. -/
theorem neg_borderMatrix {k : ℕ}
    (M : Matrix (Fin k) (Fin k) ℝ) (c r : Fin k → ℝ) (d : ℝ) :
    -borderMatrix M c r d = borderMatrix (-M) (-c) (-r) (-d) := by
  ext i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;> simp

/-- Action of `borderMatrix M c r d` on an extended vector `Fin.snoc x α`. -/
theorem borderMatrix_mulVec_snoc {k : ℕ}
    (M : Matrix (Fin k) (Fin k) ℝ) (c r : Fin k → ℝ) (d : ℝ) (x : Fin k → ℝ) (α : ℝ) :
    borderMatrix M c r d *ᵥ Fin.snoc x α = Fin.snoc (M *ᵥ x + α • c) (r ⬝ᵥ x + d * α) := by
  ext i
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, mul_comm α (c i')]

/-- Strictly lower triangular part of `borderMatrix M c r d`. -/
theorem strictLowerPart_borderMatrix {k : ℕ}
    (M : Matrix (Fin k) (Fin k) ℝ) (c r : Fin k → ℝ) (d : ℝ) :
    strictLowerPart (borderMatrix M c r d) = borderMatrix (strictLowerPart M) 0 r 0 := by
  ext i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simp
  · simp [Fin.castSucc_lt_last]
  · simp [not_lt_of_ge (Fin.le_last i'.castSucc)]
  · simp

/-- Upper triangular part of `borderMatrix M c r d`. -/
theorem upperTriPart_borderMatrix {k : ℕ}
    (M : Matrix (Fin k) (Fin k) ℝ) (c r : Fin k → ℝ) (d : ℝ) :
    upperTriPart (borderMatrix M c r d) = borderMatrix (upperTriPart M) c 0 d := by
  ext i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simp
  · simp [not_le_of_gt (Fin.castSucc_lt_last j')]
  · simp [Fin.le_last]
  · simp

/-- Diagonal part of `borderMatrix M c r d`. -/
theorem diagPart_borderMatrix {k : ℕ}
    (M : Matrix (Fin k) (Fin k) ℝ) (c r : Fin k → ℝ) (d : ℝ) :
    diagPart (borderMatrix M c r d) = borderMatrix (diagPart M) 0 0 d := by
  ext i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simp
  · simp [(Fin.castSucc_lt_last j').ne']
  · simp [(Fin.castSucc_lt_last i').ne]
  · simp

/-- Symmetrized lower-plus-diagonal part of `borderMatrix M c r d`: only the bottom row `r` and
corner `d` contribute, yielding `borderMatrix (diagPart M + strictLowerPart M +
(strictLowerPart M)ᵀ) r r d`. -/
theorem symmPart_borderMatrix {k : ℕ}
    (M : Matrix (Fin k) (Fin k) ℝ) (c r : Fin k → ℝ) (d : ℝ) :
    let B := borderMatrix M c r d
    diagPart B + strictLowerPart B + (strictLowerPart B)ᵀ =
      borderMatrix (diagPart M + strictLowerPart M + (strictLowerPart M)ᵀ) r r d := by
  intro B
  rw [diagPart_borderMatrix, strictLowerPart_borderMatrix, transpose_borderMatrix,
    add_borderMatrix, add_borderMatrix]
  simp

/-- Cross-Gram bordering formula for `(appendCol S s)ᵀ * appendCol U u`. -/
theorem transpose_appendCol_mul_appendCol {ι : Type*} [Fintype ι] {k : ℕ}
    (S U : Matrix ι (Fin k) ℝ) (s u : ι → ℝ) :
    (appendCol S s)ᵀ * appendCol U u =
      borderMatrix (Sᵀ * U) (Sᵀ *ᵥ u) (Uᵀ *ᵥ s) (s ⬝ᵥ u) := by
  ext i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;>
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]

/-- Weighted Gram bordering formula for `(appendCol S s)ᵀ * A * appendCol U u`. -/
theorem transpose_appendCol_mul_mat_mul_appendCol {ι : Type*} [Fintype ι] {k : ℕ}
    (S : Matrix ι (Fin k) ℝ) (s : ι → ℝ) (A : Matrix ι ι ℝ)
    (U : Matrix ι (Fin k) ℝ) (u : ι → ℝ) :
    (appendCol S s)ᵀ * A * appendCol U u =
      borderMatrix (Sᵀ * A * U) (Sᵀ *ᵥ (A *ᵥ u)) (Uᵀ *ᵥ (Aᵀ *ᵥ s)) (s ⬝ᵥ (A *ᵥ u)) := by
  have htr : ((appendCol S s)ᵀ * A) = (Aᵀ * appendCol S s)ᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [htr, mul_appendCol Aᵀ S s, transpose_appendCol_mul_appendCol]
  congr 1
  · rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  · rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mulVec_mulVec]
  · rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.transpose_transpose, dotProduct_comm]

/-- Block Gram product of two `Matrix.fromCols` of column-appended matrices in terms of
`borderMatrix`. -/
theorem transpose_fromCols_appendCol_mul {ι : Type*} [Fintype ι] {k : ℕ}
    (A₁ A₂ B₁ B₂ : Matrix ι (Fin k) ℝ) (a₁ a₂ b₁ b₂ : ι → ℝ) :
    (Matrix.fromCols (appendCol A₁ a₁) (appendCol A₂ a₂))ᵀ *
        Matrix.fromCols (appendCol B₁ b₁) (appendCol B₂ b₂) =
      Matrix.fromBlocks
        (borderMatrix (A₁ᵀ * B₁) (A₁ᵀ *ᵥ b₁) (B₁ᵀ *ᵥ a₁) (a₁ ⬝ᵥ b₁))
        (borderMatrix (A₁ᵀ * B₂) (A₁ᵀ *ᵥ b₂) (B₂ᵀ *ᵥ a₁) (a₁ ⬝ᵥ b₂))
        (borderMatrix (A₂ᵀ * B₁) (A₂ᵀ *ᵥ b₁) (B₁ᵀ *ᵥ a₂) (a₂ ⬝ᵥ b₁))
        (borderMatrix (A₂ᵀ * B₂) (A₂ᵀ *ᵥ b₂) (B₂ᵀ *ᵥ a₂) (a₂ ⬝ᵥ b₂)) := by
  rw [Matrix.transpose_fromCols, Matrix.fromRows_mul_fromCols]
  simp only [transpose_appendCol_mul_appendCol]

/-- Strictly lower triangular bordering identity for `(appendCol S s)ᵀ * appendCol U u`. -/
theorem strictLowerPart_transpose_appendCol_mul_appendCol {ι : Type*} [Fintype ι] {k : ℕ}
    (S U : Matrix ι (Fin k) ℝ) (s u : ι → ℝ) :
    strictLowerPart ((appendCol S s)ᵀ * appendCol U u) =
      borderMatrix (strictLowerPart (Sᵀ * U)) 0 (Uᵀ *ᵥ s) 0 := by
  rw [transpose_appendCol_mul_appendCol, strictLowerPart_borderMatrix]

/-- Upper triangular bordering identity for `(appendCol S s)ᵀ * appendCol U u`. -/
theorem upperTriPart_transpose_appendCol_mul_appendCol {ι : Type*} [Fintype ι] {k : ℕ}
    (S U : Matrix ι (Fin k) ℝ) (s u : ι → ℝ) :
    upperTriPart ((appendCol S s)ᵀ * appendCol U u) =
      borderMatrix (upperTriPart (Sᵀ * U)) (Sᵀ *ᵥ u) 0 (s ⬝ᵥ u) := by
  rw [transpose_appendCol_mul_appendCol, upperTriPart_borderMatrix]

/-- Diagonal bordering identity for `(appendCol S s)ᵀ * appendCol U u`. -/
theorem diagPart_transpose_appendCol_mul_appendCol {ι : Type*} [Fintype ι] {k : ℕ}
    (S U : Matrix ι (Fin k) ℝ) (s u : ι → ℝ) :
    diagPart ((appendCol S s)ᵀ * appendCol U u) =
      borderMatrix (diagPart (Sᵀ * U)) 0 0 (s ⬝ᵥ u) := by
  rw [transpose_appendCol_mul_appendCol, diagPart_borderMatrix]

/-- Symmetrized lower-plus-diagonal bordering identity for
`G = (appendCol S s)ᵀ * appendCol V v`, yielding `D_{k+1}^V + L_{k+1}^V + (L_{k+1}^V)ᵀ` bordered
by `Vᵀ *ᵥ s` and `s ⬝ᵥ v`. -/
theorem symmPart_transpose_appendCol_mul_appendCol {ι : Type*} [Fintype ι] {k : ℕ}
    (S V : Matrix ι (Fin k) ℝ) (s v : ι → ℝ) :
    let G := (appendCol S s)ᵀ * appendCol V v
    diagPart G + strictLowerPart G + (strictLowerPart G)ᵀ =
      borderMatrix
        (diagPart (Sᵀ * V) + strictLowerPart (Sᵀ * V) + (strictLowerPart (Sᵀ * V))ᵀ)
        (Vᵀ *ᵥ s) (Vᵀ *ᵥ s) (s ⬝ᵥ v) := by
  intro G
  dsimp only [G]
  rw [transpose_appendCol_mul_appendCol]
  exact symmPart_borderMatrix (Sᵀ * V) (Sᵀ *ᵥ v) (Vᵀ *ᵥ s) (s ⬝ᵥ v)

end TriangularDecompositions

/-! ### Standard and Structured BFGS Recursive Updates -/

section StructuredBFGS

variable {ι : Type*} [Fintype ι]

/-- Single primal BFGS Hessian update step
`B_{k+1} = B_k - (1 / (s_kᵀ B_k s_k)) (B_k s_k)(s_kᵀ B_k) + (1 / (s_kᵀ y_k)) y_k y_kᵀ`. -/
noncomputable def bfgsStep (B : Matrix ι ι ℝ) (s y : ι → ℝ) : Matrix ι ι ℝ :=
  B - (1 / (s ⬝ᵥ (B *ᵥ s))) • Matrix.vecMulVec (B *ᵥ s) (s ᵥ* B) +
    (1 / (s ⬝ᵥ y)) • Matrix.vecMulVec y y

/-- Definitional unfolding of `bfgsStep`. -/
theorem bfgsStep_def (B : Matrix ι ι ℝ) (s y : ι → ℝ) :
    bfgsStep B s y =
      B - (1 / (s ⬝ᵥ (B *ᵥ s))) • Matrix.vecMulVec (B *ᵥ s) (s ᵥ* B) +
        (1 / (s ⬝ᵥ y)) • Matrix.vecMulVec y y := rfl

/-- Entrywise formula for `bfgsStep`. -/
@[simp, grind =]
theorem bfgsStep_apply (B : Matrix ι ι ℝ) (s y : ι → ℝ) (i j : ι) :
    bfgsStep B s y i j =
      B i j - (1 / (s ⬝ᵥ (B *ᵥ s))) * ((B *ᵥ s) i * (s ᵥ* B) j) +
        (1 / (s ⬝ᵥ y)) * (y i * y j) := rfl

/-- When `B` is symmetric, `bfgsStep B s y` coincides with `Optimization.bfgsUpdate B s y`. -/
theorem bfgsStep_eq_bfgsUpdate {B : Matrix ι ι ℝ} (hB : B.IsSymm) (s y : ι → ℝ) :
    bfgsStep B s y = Optimization.bfgsUpdate B s y := by
  rw [bfgsStep_def, Optimization.bfgsUpdate_def, ← Matrix.mulVec_transpose, hB.eq,
    dotProduct_comm s y]

/-- Symmetry preservation of `bfgsStep`. -/
theorem isSymm_bfgsStep {B : Matrix ι ι ℝ} (hB : B.IsSymm) (s y : ι → ℝ) :
    (bfgsStep B s y).IsSymm := by
  rw [bfgsStep_eq_bfgsUpdate hB]
  exact Optimization.isSymm_bfgsUpdate hB s y

/-- Hereditary positive definiteness of `bfgsStep` when `B` is positive definite and `0 < s ⬝ᵥ y`
(noting that `0 < s ⬝ᵥ y` implies `s ≠ 0`). -/
theorem posDef_bfgsStep {B : Matrix ι ι ℝ} {s y : ι → ℝ}
    (hB : B.PosDef) (hsy : 0 < s ⬝ᵥ y) :
    (bfgsStep B s y).PosDef := by
  have hs : s ≠ 0 := fun h0 ↦ by simp [h0] at hsy
  rw [bfgsStep_eq_bfgsUpdate hB.isHermitian.isSymm]
  exact Optimization.posDef_bfgsUpdate hB hs (dotProduct_comm s y ▸ hsy)

/-- Secant equation `bfgsStep B s y *ᵥ s = y` whenever `s ⬝ᵥ (B *ᵥ s) ≠ 0` and `s ⬝ᵥ y ≠ 0`. -/
theorem bfgsStep_mulVec_secant {B : Matrix ι ι ℝ} {s y : ι → ℝ}
    (hs : s ⬝ᵥ (B *ᵥ s) ≠ 0) (hsy : s ⬝ᵥ y ≠ 0) :
    bfgsStep B s y *ᵥ s = y := by
  rw [bfgsStep_def, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.vecMulVec_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul, op_smul_eq_smul,
    smul_smul, smul_smul, ← Matrix.dotProduct_mulVec, dotProduct_comm y s]
  simp only [one_div, inv_mul_cancel₀ hs, inv_mul_cancel₀ hsy, one_smul, sub_self, zero_add]

/-- Iterated primal BFGS matrix sequence starting from `B₀` along step-secant pairs `(s k, y k)`. -/
noncomputable def bfgsSeq (B₀ : Matrix ι ι ℝ) (s y : ℕ → ι → ℝ) : ℕ → Matrix ι ι ℝ
  | 0 => B₀
  | k + 1 => bfgsStep (bfgsSeq B₀ s y k) (s k) (y k)

/-- Initial iterate of `bfgsSeq`. -/
@[simp, grind =]
theorem bfgsSeq_zero (B₀ : Matrix ι ι ℝ) (s y : ℕ → ι → ℝ) :
    bfgsSeq B₀ s y 0 = B₀ := rfl

/-- Recursive step of `bfgsSeq`. -/
@[simp, grind =]
theorem bfgsSeq_succ (B₀ : Matrix ι ι ℝ) (s y : ℕ → ι → ℝ) (k : ℕ) :
    bfgsSeq B₀ s y (k + 1) = bfgsStep (bfgsSeq B₀ s y k) (s k) (y k) := rfl

/-- Every iterate `bfgsSeq B₀ s y k` is symmetric when `B₀` is symmetric. -/
theorem isSymm_bfgsSeq {B₀ : Matrix ι ι ℝ} (hB₀ : B₀.IsSymm) (s y : ℕ → ι → ℝ) (k : ℕ) :
    (bfgsSeq B₀ s y k).IsSymm := by
  induction k with
  | zero => exact hB₀
  | succ k ih => exact isSymm_bfgsStep ih (s k) (y k)

/-- Every iterate `bfgsSeq B₀ s y k` is positive definite when `B₀` is positive definite and
`0 < s i ⬝ᵥ y i` for all `i < k`. -/
theorem posDef_bfgsSeq {B₀ : Matrix ι ι ℝ} {s y : ℕ → ι → ℝ} {k : ℕ}
    (hB₀ : B₀.PosDef) (hcurv : ∀ i < k, 0 < s i ⬝ᵥ y i) :
    (bfgsSeq B₀ s y k).PosDef := by
  induction k with
  | zero => exact hB₀
  | succ k ih =>
    exact posDef_bfgsStep (ih fun i hi ↦ hcurv i (Nat.lt_succ_of_lt hi))
      (hcurv k (Nat.lt_succ_self k))

/-- Secant equation `bfgsSeq B₀ s y (k + 1) *ᵥ s k = y k` under nonvanishing denominators. -/
theorem bfgsSeq_succ_mulVec_secant {B₀ : Matrix ι ι ℝ} {s y : ℕ → ι → ℝ} {k : ℕ}
    (hs : s k ⬝ᵥ (bfgsSeq B₀ s y k *ᵥ s k) ≠ 0) (hsy : s k ⬝ᵥ y k ≠ 0) :
    bfgsSeq B₀ s y (k + 1) *ᵥ s k = y k :=
  bfgsStep_mulVec_secant hs hsy

/-- Secant equation `bfgsSeq B₀ s y (k + 1) *ᵥ s k = y k` under positive definiteness of `B₀` and
positive curvature `0 < s i ⬝ᵥ y i` for `i ≤ k`. -/
theorem bfgsSeq_succ_mulVec_secant_of_posDef {B₀ : Matrix ι ι ℝ} {s y : ℕ → ι → ℝ} {k : ℕ}
    (hB₀ : B₀.PosDef) (hcurv : ∀ i ≤ k, 0 < s i ⬝ᵥ y i) :
    bfgsSeq B₀ s y (k + 1) *ᵥ s k = y k := by
  have hBk := posDef_bfgsSeq hB₀ fun i hi ↦ hcurv i hi.le
  have hsy := hcurv k le_rfl
  have hs_ne : s k ≠ 0 := fun h0 ↦ by simp [h0] at hsy
  have hquad : 0 < s k ⬝ᵥ (bfgsSeq B₀ s y k *ᵥ s k) := by
    simpa only [star_trivial] using hBk.dotProduct_mulVec_pos hs_ne
  exact bfgsSeq_succ_mulVec_secant hquad.ne' hsy.ne'

/-- Known-Hessian action vector $v_k = K_{k+1} s_k$ used in structured BFGS compact
representations. -/
def sbfgsHessVec (KNext : Matrix ι ι ℝ) (s : ι → ℝ) : ι → ℝ :=
  KNext *ᵥ s

/-- Definitional unfolding of `sbfgsHessVec`. -/
theorem sbfgsHessVec_def (KNext : Matrix ι ι ℝ) (s : ι → ℝ) :
    sbfgsHessVec KNext s = KNext *ᵥ s := rfl

/-- Componentwise evaluation of `sbfgsHessVec`. -/
@[simp, grind =]
theorem sbfgsHessVec_apply (KNext : Matrix ι ι ℝ) (s : ι → ℝ) (i : ι) :
    sbfgsHessVec KNext s i = (KNext *ᵥ s) i := rfl

/-- Structured secant vector $u_k = K_{k+1} s_k + \widehat{u}_k$, combining the known next-iterate
Hessian action $K_{k+1} s_k$ with the unknown-component gradient difference $\widehat{u}_k$. -/
def sbfgsSecantVec (KNext : Matrix ι ι ℝ) (s uHat : ι → ℝ) : ι → ℝ :=
  KNext *ᵥ s + uHat

/-- Definitional unfolding of `sbfgsSecantVec`. -/
theorem sbfgsSecantVec_def (KNext : Matrix ι ι ℝ) (s uHat : ι → ℝ) :
    sbfgsSecantVec KNext s uHat = KNext *ᵥ s + uHat := rfl

/-- Componentwise evaluation of `sbfgsSecantVec`. -/
@[simp, grind =]
theorem sbfgsSecantVec_apply (KNext : Matrix ι ι ℝ) (s uHat : ι → ℝ) (i : ι) :
    sbfgsSecantVec KNext s uHat i = (KNext *ᵥ s) i + uHat i := rfl

/-- Decomposition `sbfgsSecantVec KNext s uHat = sbfgsHessVec KNext s + uHat`. -/
theorem sbfgsSecantVec_eq_add (KNext : Matrix ι ι ℝ) (s uHat : ι → ℝ) :
    sbfgsSecantVec KNext s uHat = sbfgsHessVec KNext s + uHat := rfl

/-- Single structured BFGS-Minus (S-BFGS-M) update step for the unknown Hessian approximation
$A_{k+1}^{\mathrm{M}} = B_k^{\mathrm{M}} - K_{k+1} - \frac{1}{s_k^T B_k^{\mathrm{M}} s_k}
B_k^{\mathrm{M}} s_k s_k^T B_k^{\mathrm{M}} + \frac{1}{s_k^T u_k} u_k u_k^T$ with
$B_k^{\mathrm{M}} = A_k^{\mathrm{M}} + K_k$. -/
noncomputable def sbfgsmStep (A KCurr KNext : Matrix ι ι ℝ) (s u : ι → ℝ) : Matrix ι ι ℝ :=
  let B := A + KCurr
  B - KNext - (1 / (s ⬝ᵥ (B *ᵥ s))) • Matrix.vecMulVec (B *ᵥ s) (s ᵥ* B) +
    (1 / (s ⬝ᵥ u)) • Matrix.vecMulVec u u

/-- Definitional unfolding of `sbfgsmStep`. -/
theorem sbfgsmStep_def (A KCurr KNext : Matrix ι ι ℝ) (s u : ι → ℝ) :
    sbfgsmStep A KCurr KNext s u =
      let B := A + KCurr
      B - KNext - (1 / (s ⬝ᵥ (B *ᵥ s))) • Matrix.vecMulVec (B *ᵥ s) (s ᵥ* B) +
        (1 / (s ⬝ᵥ u)) • Matrix.vecMulVec u u := rfl

/-- Entrywise formula for `sbfgsmStep`. -/
@[simp, grind =]
theorem sbfgsmStep_apply (A KCurr KNext : Matrix ι ι ℝ) (s u : ι → ℝ) (i j : ι) :
    sbfgsmStep A KCurr KNext s u i j =
      (A + KCurr) i j - KNext i j -
        (1 / (s ⬝ᵥ ((A + KCurr) *ᵥ s))) * (((A + KCurr) *ᵥ s) i * (s ᵥ* (A + KCurr)) j) +
        (1 / (s ⬝ᵥ u)) * (u i * u j) := rfl

/-- Iterated S-BFGS-M unknown-Hessian approximation sequence $A_k^{\mathrm{M}}$. -/
noncomputable def sbfgsmSeq (A₀ : Matrix ι ι ℝ) (K : ℕ → Matrix ι ι ℝ) (s u : ℕ → ι → ℝ) :
    ℕ → Matrix ι ι ℝ
  | 0 => A₀
  | k + 1 => sbfgsmStep (sbfgsmSeq A₀ K s u k) (K k) (K (k + 1)) (s k) (u k)

/-- Initial iterate of `sbfgsmSeq`. -/
@[simp, grind =]
theorem sbfgsmSeq_zero (A₀ : Matrix ι ι ℝ) (K : ℕ → Matrix ι ι ℝ) (s u : ℕ → ι → ℝ) :
    sbfgsmSeq A₀ K s u 0 = A₀ := rfl

/-- Recursive step of `sbfgsmSeq`. -/
@[simp, grind =]
theorem sbfgsmSeq_succ (A₀ : Matrix ι ι ℝ) (K : ℕ → Matrix ι ι ℝ) (s u : ℕ → ι → ℝ) (k : ℕ) :
    sbfgsmSeq A₀ K s u (k + 1) =
      sbfgsmStep (sbfgsmSeq A₀ K s u k) (K k) (K (k + 1)) (s k) (u k) := rfl

/-- Full S-BFGS-M Hessian approximation sequence $B_k^{\mathrm{M}} = A_k^{\mathrm{M}} + K_k$. -/
noncomputable def sbfgsmFullSeq (A₀ : Matrix ι ι ℝ) (K : ℕ → Matrix ι ι ℝ) (s u : ℕ → ι → ℝ)
    (k : ℕ) : Matrix ι ι ℝ :=
  sbfgsmSeq A₀ K s u k + K k

/-- Definitional unfolding of `sbfgsmFullSeq`. -/
theorem sbfgsmFullSeq_def (A₀ : Matrix ι ι ℝ) (K : ℕ → Matrix ι ι ℝ) (s u : ℕ → ι → ℝ) (k : ℕ) :
    sbfgsmFullSeq A₀ K s u k = sbfgsmSeq A₀ K s u k + K k := rfl

/-- Entrywise formula for `sbfgsmFullSeq`. -/
@[simp, grind =]
theorem sbfgsmFullSeq_apply (A₀ : Matrix ι ι ℝ) (K : ℕ → Matrix ι ι ℝ) (s u : ℕ → ι → ℝ)
    (k : ℕ) (i j : ι) :
    sbfgsmFullSeq A₀ K s u k i j = sbfgsmSeq A₀ K s u k i j + K k i j := rfl

/-- Adding `KNext` to `sbfgsmStep A KCurr KNext s u` yields the standard primal BFGS update
`bfgsStep (A + KCurr) s u`. -/
theorem sbfgsmStep_add_eq_bfgsStep (A KCurr KNext : Matrix ι ι ℝ) (s u : ι → ℝ) :
    sbfgsmStep A KCurr KNext s u + KNext = bfgsStep (A + KCurr) s u := by
  ext i j
  simp only [Matrix.add_apply, sbfgsmStep_apply, bfgsStep_apply]
  ring

/-- `sbfgsmStep` equals `bfgsStep (A + KCurr) s u - KNext`. -/
theorem sbfgsmStep_eq_bfgsStep_sub (A KCurr KNext : Matrix ι ι ℝ) (s u : ι → ℝ) :
    sbfgsmStep A KCurr KNext s u = bfgsStep (A + KCurr) s u - KNext :=
  eq_sub_of_add_eq (sbfgsmStep_add_eq_bfgsStep A KCurr KNext s u)

/-- Exact equivalence between the full S-BFGS-M Hessian sequence $B_k^{\mathrm{M}}$ and the
standard BFGS sequence initialized at $B_0^{\mathrm{M}} = A_0 + K_0$ with secant vectors $u_i$. -/
theorem sbfgsmFullSeq_eq_bfgsSeq (A₀ : Matrix ι ι ℝ) (K : ℕ → Matrix ι ι ℝ)
    (s u : ℕ → ι → ℝ) (k : ℕ) :
    sbfgsmFullSeq A₀ K s u k = bfgsSeq (A₀ + K 0) s u k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [sbfgsmFullSeq_def, sbfgsmSeq_succ, sbfgsmStep_add_eq_bfgsStep, ← sbfgsmFullSeq_def, ih,
      bfgsSeq_succ]

/-- Expresses `sbfgsmSeq A₀ K s u k` directly as `bfgsSeq (A₀ + K 0) s u k - K k`. -/
theorem sbfgsmSeq_eq_bfgsSeq_sub (A₀ : Matrix ι ι ℝ) (K : ℕ → Matrix ι ι ℝ)
    (s u : ℕ → ι → ℝ) (k : ℕ) :
    sbfgsmSeq A₀ K s u k = bfgsSeq (A₀ + K 0) s u k - K k :=
  eq_sub_of_add_eq (sbfgsmFullSeq_eq_bfgsSeq A₀ K s u k)

/-- Symmetry of the full S-BFGS-M Hessian approximation $B_k^{\mathrm{M}}$ when $A_0 + K_0$ is
symmetric. -/
theorem isSymm_sbfgsmFullSeq {A₀ : Matrix ι ι ℝ} {K : ℕ → Matrix ι ι ℝ}
    (hB₀ : (A₀ + K 0).IsSymm) (s u : ℕ → ι → ℝ) (k : ℕ) :
    (sbfgsmFullSeq A₀ K s u k).IsSymm := by
  rw [sbfgsmFullSeq_eq_bfgsSeq]
  exact isSymm_bfgsSeq hB₀ s u k

/-- Symmetry of the unknown-Hessian S-BFGS-M approximation $A_k^{\mathrm{M}}$ when $A_0 + K_0$ and
$K_k$ are symmetric. -/
theorem isSymm_sbfgsmSeq {A₀ : Matrix ι ι ℝ} {K : ℕ → Matrix ι ι ℝ} {k : ℕ}
    (hB₀ : (A₀ + K 0).IsSymm) (hKk : (K k).IsSymm) (s u : ℕ → ι → ℝ) :
    (sbfgsmSeq A₀ K s u k).IsSymm := by
  rw [sbfgsmSeq_eq_bfgsSeq_sub]
  exact (isSymm_bfgsSeq hB₀ s u k).sub hKk

/-- Hereditary positive definiteness of the full S-BFGS-M Hessian sequence $B_k^{\mathrm{M}}$ when
$A_0 + K_0$ is positive definite and $0 < s_i^T u_i$ for all $i < k$. -/
theorem posDef_sbfgsmFullSeq {A₀ : Matrix ι ι ℝ} {K : ℕ → Matrix ι ι ℝ} {s u : ℕ → ι → ℝ}
    {k : ℕ} (hB₀ : (A₀ + K 0).PosDef) (hcurv : ∀ i < k, 0 < s i ⬝ᵥ u i) :
    (sbfgsmFullSeq A₀ K s u k).PosDef := by
  rw [sbfgsmFullSeq_eq_bfgsSeq]
  exact posDef_bfgsSeq hB₀ hcurv

/-- Structured secant equation $B_{k+1}^{\mathrm{M}} s_k = u_k$ under nonvanishing denominators. -/
theorem sbfgsmFullSeq_succ_mulVec_secant {A₀ : Matrix ι ι ℝ} {K : ℕ → Matrix ι ι ℝ}
    {s u : ℕ → ι → ℝ} {k : ℕ}
    (hs : s k ⬝ᵥ (sbfgsmFullSeq A₀ K s u k *ᵥ s k) ≠ 0) (hsu : s k ⬝ᵥ u k ≠ 0) :
    sbfgsmFullSeq A₀ K s u (k + 1) *ᵥ s k = u k := by
  rw [sbfgsmFullSeq_eq_bfgsSeq] at hs ⊢
  exact bfgsSeq_succ_mulVec_secant hs hsu

/-- Structured secant equation $B_{k+1}^{\mathrm{M}} s_k = u_k$ under positive definiteness of
$A_0 + K_0$ and positive curvature $0 < s_i^T u_i$ for $i ≤ k$. -/
theorem sbfgsmFullSeq_succ_mulVec_secant_of_posDef {A₀ : Matrix ι ι ℝ} {K : ℕ → Matrix ι ι ℝ}
    {s u : ℕ → ι → ℝ} {k : ℕ}
    (hB₀ : (A₀ + K 0).PosDef) (hcurv : ∀ i ≤ k, 0 < s i ⬝ᵥ u i) :
    sbfgsmFullSeq A₀ K s u (k + 1) *ᵥ s k = u k := by
  rw [sbfgsmFullSeq_eq_bfgsSeq]
  exact bfgsSeq_succ_mulVec_secant_of_posDef hB₀ hcurv

/-- Single structured BFGS-Plus (S-BFGS-P) update step for the unknown Hessian approximation
$A_{k+1}^{\mathrm{P}} = A_k^{\mathrm{P}} - \frac{1}{s_k^T \widehat{B}_k^{\mathrm{P}} s_k}
\widehat{B}_k^{\mathrm{P}} s_k s_k^T \widehat{B}_k^{\mathrm{P}} + \frac{1}{s_k^T u_k} u_k u_k^T$
with $\widehat{B}_k^{\mathrm{P}} = A_k^{\mathrm{P}} + K_{k+1}$. -/
noncomputable def sbfgspStep (A KNext : Matrix ι ι ℝ) (s u : ι → ℝ) : Matrix ι ι ℝ :=
  let BHat := A + KNext
  A - (1 / (s ⬝ᵥ (BHat *ᵥ s))) • Matrix.vecMulVec (BHat *ᵥ s) (s ᵥ* BHat) +
    (1 / (s ⬝ᵥ u)) • Matrix.vecMulVec u u

/-- Definitional unfolding of `sbfgspStep`. -/
theorem sbfgspStep_def (A KNext : Matrix ι ι ℝ) (s u : ι → ℝ) :
    sbfgspStep A KNext s u =
      let BHat := A + KNext
      A - (1 / (s ⬝ᵥ (BHat *ᵥ s))) • Matrix.vecMulVec (BHat *ᵥ s) (s ᵥ* BHat) +
        (1 / (s ⬝ᵥ u)) • Matrix.vecMulVec u u := rfl

/-- Entrywise formula for `sbfgspStep`. -/
@[simp, grind =]
theorem sbfgspStep_apply (A KNext : Matrix ι ι ℝ) (s u : ι → ℝ) (i j : ι) :
    sbfgspStep A KNext s u i j =
      A i j -
        (1 / (s ⬝ᵥ ((A + KNext) *ᵥ s))) * (((A + KNext) *ᵥ s) i * (s ᵥ* (A + KNext)) j) +
        (1 / (s ⬝ᵥ u)) * (u i * u j) := rfl

/-- Iterated S-BFGS-P unknown-Hessian approximation sequence $A_k^{\mathrm{P}}$. -/
noncomputable def sbfgspSeq (A₀ : Matrix ι ι ℝ) (K : ℕ → Matrix ι ι ℝ) (s u : ℕ → ι → ℝ) :
    ℕ → Matrix ι ι ℝ
  | 0 => A₀
  | k + 1 => sbfgspStep (sbfgspSeq A₀ K s u k) (K (k + 1)) (s k) (u k)

/-- Initial iterate of `sbfgspSeq`. -/
@[simp, grind =]
theorem sbfgspSeq_zero (A₀ : Matrix ι ι ℝ) (K : ℕ → Matrix ι ι ℝ) (s u : ℕ → ι → ℝ) :
    sbfgspSeq A₀ K s u 0 = A₀ := rfl

/-- Recursive step of `sbfgspSeq`. -/
@[simp, grind =]
theorem sbfgspSeq_succ (A₀ : Matrix ι ι ℝ) (K : ℕ → Matrix ι ι ℝ) (s u : ℕ → ι → ℝ) (k : ℕ) :
    sbfgspSeq A₀ K s u (k + 1) =
      sbfgspStep (sbfgspSeq A₀ K s u k) (K (k + 1)) (s k) (u k) := rfl

/-- Intermediate shifted S-BFGS-P Hessian matrix
$\widehat{B}_k^{\mathrm{P}} = A_k^{\mathrm{P}} + K_{k+1}$. -/
noncomputable def sbfgspHatSeq (A₀ : Matrix ι ι ℝ) (K : ℕ → Matrix ι ι ℝ) (s u : ℕ → ι → ℝ)
    (k : ℕ) : Matrix ι ι ℝ :=
  sbfgspSeq A₀ K s u k + K (k + 1)

/-- Definitional unfolding of `sbfgspHatSeq`. -/
theorem sbfgspHatSeq_def (A₀ : Matrix ι ι ℝ) (K : ℕ → Matrix ι ι ℝ) (s u : ℕ → ι → ℝ) (k : ℕ) :
    sbfgspHatSeq A₀ K s u k = sbfgspSeq A₀ K s u k + K (k + 1) := rfl

/-- Entrywise formula for `sbfgspHatSeq`. -/
@[simp, grind =]
theorem sbfgspHatSeq_apply (A₀ : Matrix ι ι ℝ) (K : ℕ → Matrix ι ι ℝ) (s u : ℕ → ι → ℝ)
    (k : ℕ) (i j : ι) :
    sbfgspHatSeq A₀ K s u k i j = sbfgspSeq A₀ K s u k i j + K (k + 1) i j := rfl

/-- Full S-BFGS-P Hessian approximation sequence $B_k^{\mathrm{P}} = A_k^{\mathrm{P}} + K_k$. -/
noncomputable def sbfgspFullSeq (A₀ : Matrix ι ι ℝ) (K : ℕ → Matrix ι ι ℝ) (s u : ℕ → ι → ℝ)
    (k : ℕ) : Matrix ι ι ℝ :=
  sbfgspSeq A₀ K s u k + K k

/-- Definitional unfolding of `sbfgspFullSeq`. -/
theorem sbfgspFullSeq_def (A₀ : Matrix ι ι ℝ) (K : ℕ → Matrix ι ι ℝ) (s u : ℕ → ι → ℝ) (k : ℕ) :
    sbfgspFullSeq A₀ K s u k = sbfgspSeq A₀ K s u k + K k := rfl

/-- Entrywise formula for `sbfgspFullSeq`. -/
@[simp, grind =]
theorem sbfgspFullSeq_apply (A₀ : Matrix ι ι ℝ) (K : ℕ → Matrix ι ι ℝ) (s u : ℕ → ι → ℝ)
    (k : ℕ) (i j : ι) :
    sbfgspFullSeq A₀ K s u k i j = sbfgspSeq A₀ K s u k i j + K k i j := rfl

/-- Adding `KNext` to `sbfgspStep A KNext s u` yields `bfgsStep (A + KNext) s u`. -/
theorem sbfgspStep_add_eq_bfgsStep (A KNext : Matrix ι ι ℝ) (s u : ι → ℝ) :
    sbfgspStep A KNext s u + KNext = bfgsStep (A + KNext) s u := by
  ext i j
  simp only [Matrix.add_apply, sbfgspStep_apply, bfgsStep_apply]
  ring

/-- One step of the full S-BFGS-P Hessian $B_{k+1}^{\mathrm{P}}$ equals the standard BFGS step
applied to $\widehat{B}_k^{\mathrm{P}} = A_k^{\mathrm{P}} + K_{k+1}$. -/
theorem sbfgspFullSeq_succ_eq_bfgsStep (A₀ : Matrix ι ι ℝ) (K : ℕ → Matrix ι ι ℝ)
    (s u : ℕ → ι → ℝ) (k : ℕ) :
    sbfgspFullSeq A₀ K s u (k + 1) = bfgsStep (sbfgspHatSeq A₀ K s u k) (s k) (u k) := by
  rw [sbfgspFullSeq_def, sbfgspSeq_succ, sbfgspStep_add_eq_bfgsStep, sbfgspHatSeq_def]

/-- Symmetry preservation of `sbfgspStep` when `A` and `KNext` are symmetric. -/
theorem isSymm_sbfgspStep {A KNext : Matrix ι ι ℝ} (hA : A.IsSymm) (hK : KNext.IsSymm)
    (s u : ι → ℝ) :
    (sbfgspStep A KNext s u).IsSymm := by
  have hsum : (sbfgspStep A KNext s u + KNext).IsSymm := by
    rw [sbfgspStep_add_eq_bfgsStep]
    exact isSymm_bfgsStep (hA.add hK) s u
  simpa using hsum.sub hK

/-- Symmetry of $A_k^{\mathrm{P}}$ when $A_0$ is symmetric and $K_{i+1}$ is symmetric for all
$i < k$. -/
theorem isSymm_sbfgspSeq {A₀ : Matrix ι ι ℝ} {K : ℕ → Matrix ι ι ℝ} {k : ℕ}
    (hA₀ : A₀.IsSymm) (hK : ∀ i < k, (K (i + 1)).IsSymm) (s u : ℕ → ι → ℝ) :
    (sbfgspSeq A₀ K s u k).IsSymm := by
  induction k with
  | zero => exact hA₀
  | succ k ih =>
    exact isSymm_sbfgspStep (ih fun i hi ↦ hK i (Nat.lt_succ_of_lt hi))
      (hK k (Nat.lt_succ_self k)) (s k) (u k)

/-- Positive definiteness of $B_{k+1}^{\mathrm{P}} = A_{k+1}^{\mathrm{P}} + K_{k+1}$ whenever
$\widehat{B}_k^{\mathrm{P}} = A_k^{\mathrm{P}} + K_{k+1}$ is positive definite and
$0 < s_k^T u_k$. -/
theorem posDef_sbfgspFullSeq_succ {A₀ : Matrix ι ι ℝ} {K : ℕ → Matrix ι ι ℝ}
    {s u : ℕ → ι → ℝ} {k : ℕ}
    (hHat : (sbfgspHatSeq A₀ K s u k).PosDef) (hsu : 0 < s k ⬝ᵥ u k) :
    (sbfgspFullSeq A₀ K s u (k + 1)).PosDef := by
  rw [sbfgspFullSeq_succ_eq_bfgsStep]
  exact posDef_bfgsStep hHat hsu

/-- The S-BFGS-P update increment `sbfgspStep A KNext s u - A` has matrix rank at most `2`. -/
theorem rank_sbfgspStep_sub_le_two (A KNext : Matrix ι ι ℝ) (s u : ι → ℝ) :
    (sbfgspStep A KNext s u - A).rank ≤ 2 := by
  let BHat := A + KNext
  let U : Matrix ι (Fin 2) ℝ :=
    Matrix.of fun i ↦ ![-(1 / (s ⬝ᵥ (BHat *ᵥ s))) * (BHat *ᵥ s) i, (1 / (s ⬝ᵥ u)) * u i]
  let V : Matrix (Fin 2) ι ℝ := Matrix.of ![s ᵥ* BHat, u]
  have hUV : sbfgspStep A KNext s u - A = U * V := by
    ext i j
    simp only [Matrix.sub_apply, sbfgspStep_apply, Matrix.mul_apply, Fin.sum_univ_two, U, V,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, BHat]
    ring
  rw [hUV]
  exact (Matrix.rank_mul_le_left U V).trans (U.rank_le_card_width.trans_eq (Fintype.card_fin 2))

/-- Structured secant equation $B_{k+1}^{\mathrm{P}} s_k = u_k$ under nonvanishing denominators. -/
theorem sbfgspFullSeq_succ_mulVec_secant {A₀ : Matrix ι ι ℝ} {K : ℕ → Matrix ι ι ℝ}
    {s u : ℕ → ι → ℝ} {k : ℕ}
    (hs : s k ⬝ᵥ (sbfgspHatSeq A₀ K s u k *ᵥ s k) ≠ 0) (hsu : s k ⬝ᵥ u k ≠ 0) :
    sbfgspFullSeq A₀ K s u (k + 1) *ᵥ s k = u k := by
  rw [sbfgspFullSeq_succ_eq_bfgsStep]
  exact bfgsStep_mulVec_secant hs hsu

/-- Structured secant equation $B_{k+1}^{\mathrm{P}} s_k = u_k$ when $\widehat{B}_k^{\mathrm{P}}$
is positive definite and $0 < s_k^T u_k$. -/
theorem sbfgspFullSeq_succ_mulVec_secant_of_posDef {A₀ : Matrix ι ι ℝ} {K : ℕ → Matrix ι ι ℝ}
    {s u : ℕ → ι → ℝ} {k : ℕ}
    (hHat : (sbfgspHatSeq A₀ K s u k).PosDef) (hsu : 0 < s k ⬝ᵥ u k) :
    sbfgspFullSeq A₀ K s u (k + 1) *ᵥ s k = u k := by
  have hs_ne : s k ≠ 0 := fun h0 ↦ by simp [h0] at hsu
  have hquad : 0 < s k ⬝ᵥ (sbfgspHatSeq A₀ K s u k *ᵥ s k) := by
    simpa only [star_trivial] using hHat.dotProduct_mulVec_pos hs_ne
  exact sbfgspFullSeq_succ_mulVec_secant hquad.ne' hsu.ne'

/-- When `KCurr = KNext`, a single S-BFGS-P step coincides identically with a single S-BFGS-M
step. -/
theorem sbfgspStep_eq_sbfgsmStep_self (A KNext : Matrix ι ι ℝ) (s u : ι → ℝ) :
    sbfgspStep A KNext s u = sbfgsmStep A KNext KNext s u := by
  ext i j
  simp only [sbfgspStep_apply, sbfgsmStep_apply, Matrix.add_apply]
  ring

/-- When the known Hessian sequence is constant on `{0, …, k}` (`∀ i ≤ k, K i = K 0`), the
S-BFGS-P and S-BFGS-M unknown-Hessian sequences coincide at step `k`. -/
theorem sbfgspSeq_eq_sbfgsmSeq_of_const {A₀ : Matrix ι ι ℝ} {K : ℕ → Matrix ι ι ℝ}
    {s u : ℕ → ι → ℝ} {k : ℕ} (hK : ∀ i ≤ k, K i = K 0) :
    sbfgspSeq A₀ K s u k = sbfgsmSeq A₀ K s u k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk0 : K k = K 0 := hK k (Nat.le_succ k)
    have hk1 : K (k + 1) = K 0 := hK (k + 1) le_rfl
    rw [sbfgspSeq_succ, sbfgsmSeq_succ, ih fun i hi ↦ hK i (Nat.le_succ_of_le hi), hk0, hk1,
      sbfgspStep_eq_sbfgsmStep_self]

end StructuredBFGS

/-! ### Limited-Memory Sliding-Window Operators -/

section LimitedMemory

/-- Remove the first column (index `0`) of an `ι × Fin (c + 1)` matrix, written $\underline{S}$. -/
def dropFirstCol {ι : Type*} {c : ℕ} (A : Matrix ι (Fin (c + 1)) ℝ) : Matrix ι (Fin c) ℝ :=
  A.submatrix id Fin.succ

/-- Definitional unfolding of `dropFirstCol`. -/
theorem dropFirstCol_def {ι : Type*} {c : ℕ} (A : Matrix ι (Fin (c + 1)) ℝ) :
    dropFirstCol A = A.submatrix id Fin.succ := rfl

/-- Entrywise evaluation of `dropFirstCol`. -/
@[simp, grind =]
theorem dropFirstCol_apply {ι : Type*} {c : ℕ} (A : Matrix ι (Fin (c + 1)) ℝ)
    (i : ι) (j : Fin c) :
    dropFirstCol A i j = A i j.succ := rfl

/-- Remove the first row (index `0`) of a `Fin (c + 1) × ι` matrix, written $\overline{M}$. -/
def dropFirstRow {ι : Type*} {c : ℕ} (A : Matrix (Fin (c + 1)) ι ℝ) : Matrix (Fin c) ι ℝ :=
  A.submatrix Fin.succ id

/-- Definitional unfolding of `dropFirstRow`. -/
theorem dropFirstRow_def {ι : Type*} {c : ℕ} (A : Matrix (Fin (c + 1)) ι ℝ) :
    dropFirstRow A = A.submatrix Fin.succ id := rfl

/-- Entrywise evaluation of `dropFirstRow`. -/
@[simp, grind =]
theorem dropFirstRow_apply {ι : Type*} {c : ℕ} (A : Matrix (Fin (c + 1)) ι ℝ)
    (i : Fin c) (j : ι) :
    dropFirstRow A i j = A i.succ j := rfl

/-- Remove both the first row and first column of a `Fin (c + 1) × Fin (c + 1)` matrix, written
$\underline{\overline{M}}$. -/
def dropFirstRowCol {c : ℕ} (A : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ) :
    Matrix (Fin c) (Fin c) ℝ :=
  A.submatrix Fin.succ Fin.succ

/-- Definitional unfolding of `dropFirstRowCol`. -/
theorem dropFirstRowCol_def {c : ℕ} (A : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ) :
    dropFirstRowCol A = A.submatrix Fin.succ Fin.succ := rfl

/-- Entrywise evaluation of `dropFirstRowCol`. -/
@[simp, grind =]
theorem dropFirstRowCol_apply {c : ℕ} (A : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ)
    (i j : Fin c) :
    dropFirstRowCol A i j = A i.succ j.succ := rfl

/-- Dropping the first column after dropping the first row yields `dropFirstRowCol`. -/
theorem dropFirstCol_dropFirstRow {c : ℕ} (A : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ) :
    dropFirstCol (dropFirstRow A) = dropFirstRowCol A := rfl

/-- Limited-memory column-window update $\mathrm{colUpdate}(S_k, s_k)$ with memory parameter `m` at
iteration `k`: appends `s` when `k < m`, and drops the oldest column before appending `s` when
`k ≥ m`. -/
def colUpdate {ι : Type*} (m k : ℕ) (S : Matrix ι (Fin (min k m)) ℝ) (s : ι → ℝ) :
    Matrix ι (Fin (min (k + 1) m)) ℝ :=
  Matrix.of fun i j ↦
    if k < m then
      if h : j.val < min k m then S i ⟨j.val, h⟩ else s i
    else
      if h : j.val + 1 < min k m then S i ⟨j.val + 1, h⟩ else s i

/-- Definitional unfolding of `colUpdate`. -/
theorem colUpdate_def {ι : Type*} (m k : ℕ) (S : Matrix ι (Fin (min k m)) ℝ) (s : ι → ℝ) :
    colUpdate m k S s =
      Matrix.of fun i j ↦
        if k < m then
          if h : j.val < min k m then S i ⟨j.val, h⟩ else s i
        else
          if h : j.val + 1 < min k m then S i ⟨j.val + 1, h⟩ else s i := rfl

/-- Entrywise formula for `colUpdate`. -/
@[simp, grind =]
theorem colUpdate_apply {ι : Type*} (m k : ℕ) (S : Matrix ι (Fin (min k m)) ℝ) (s : ι → ℝ)
    (i : ι) (j : Fin (min (k + 1) m)) :
    colUpdate m k S s i j =
      if k < m then
        if h : j.val < min k m then S i ⟨j.val, h⟩ else s i
      else
        if h : j.val + 1 < min k m then S i ⟨j.val + 1, h⟩ else s i := rfl

/-- Limited-memory product update $\mathrm{prodUpdate}(M, S, U, s, u)$ with memory parameter `m` at
iteration `k`: borders `M` by `(Sᵀ *ᵥ u, Uᵀ *ᵥ s, s ⬝ᵥ u)` when `k < m`, and borders the shifted
interior submatrix $\underline{\overline{M}}$ by
$(\underline{S}^T u, s^T \underline{U}, s^T u)$ when `k ≥ m`. -/
def prodUpdate {ι : Type*} [Fintype ι] (m k : ℕ)
    (M : Matrix (Fin (min k m)) (Fin (min k m)) ℝ)
    (S U : Matrix ι (Fin (min k m)) ℝ) (s u : ι → ℝ) :
    Matrix (Fin (min (k + 1) m)) (Fin (min (k + 1) m)) ℝ :=
  Matrix.of fun i j ↦
    if k < m then
      if hi : i.val < min k m then
        if hj : j.val < min k m then M ⟨i.val, hi⟩ ⟨j.val, hj⟩
        else (Sᵀ *ᵥ u) ⟨i.val, hi⟩
      else
        if hj : j.val < min k m then (Uᵀ *ᵥ s) ⟨j.val, hj⟩
        else s ⬝ᵥ u
    else
      if hi : i.val + 1 < min k m then
        if hj : j.val + 1 < min k m then M ⟨i.val + 1, hi⟩ ⟨j.val + 1, hj⟩
        else (Sᵀ *ᵥ u) ⟨i.val + 1, hi⟩
      else
        if hj : j.val + 1 < min k m then (Uᵀ *ᵥ s) ⟨j.val + 1, hj⟩
        else s ⬝ᵥ u

/-- Definitional unfolding of `prodUpdate`. -/
theorem prodUpdate_def {ι : Type*} [Fintype ι] (m k : ℕ)
    (M : Matrix (Fin (min k m)) (Fin (min k m)) ℝ)
    (S U : Matrix ι (Fin (min k m)) ℝ) (s u : ι → ℝ) :
    prodUpdate m k M S U s u =
      Matrix.of fun i j ↦
        if k < m then
          if hi : i.val < min k m then
            if hj : j.val < min k m then M ⟨i.val, hi⟩ ⟨j.val, hj⟩
            else (Sᵀ *ᵥ u) ⟨i.val, hi⟩
          else
            if hj : j.val < min k m then (Uᵀ *ᵥ s) ⟨j.val, hj⟩
            else s ⬝ᵥ u
        else
          if hi : i.val + 1 < min k m then
            if hj : j.val + 1 < min k m then M ⟨i.val + 1, hi⟩ ⟨j.val + 1, hj⟩
            else (Sᵀ *ᵥ u) ⟨i.val + 1, hi⟩
          else
            if hj : j.val + 1 < min k m then (Uᵀ *ᵥ s) ⟨j.val + 1, hj⟩
            else s ⬝ᵥ u := rfl

/-- Entrywise formula for `prodUpdate`. -/
@[simp, grind =]
theorem prodUpdate_apply {ι : Type*} [Fintype ι] (m k : ℕ)
    (M : Matrix (Fin (min k m)) (Fin (min k m)) ℝ)
    (S U : Matrix ι (Fin (min k m)) ℝ) (s u : ι → ℝ)
    (i j : Fin (min (k + 1) m)) :
    prodUpdate m k M S U s u i j =
      if k < m then
        if hi : i.val < min k m then
          if hj : j.val < min k m then M ⟨i.val, hi⟩ ⟨j.val, hj⟩
          else (Sᵀ *ᵥ u) ⟨i.val, hi⟩
        else
          if hj : j.val < min k m then (Uᵀ *ᵥ s) ⟨j.val, hj⟩
          else s ⬝ᵥ u
      else
        if hi : i.val + 1 < min k m then
          if hj : j.val + 1 < min k m then M ⟨i.val + 1, hi⟩ ⟨j.val + 1, hj⟩
          else (Sᵀ *ᵥ u) ⟨i.val + 1, hi⟩
        else
          if hj : j.val + 1 < min k m then (Uᵀ *ᵥ s) ⟨j.val + 1, hj⟩
          else s ⬝ᵥ u := rfl

/-- Growing-window characterization (`k < m`): `colUpdate m k S s` appends column `s` directly to
`S` up to canonical `Fin.cast` reindexing. -/
theorem colUpdate_of_lt {ι : Type*} {m k : ℕ} (hk : k < m)
    (S : Matrix ι (Fin (min k m)) ℝ) (s : ι → ℝ) :
    colUpdate m k S s =
      (appendCol (S.submatrix id (Fin.cast (Nat.min_eq_left hk.le).symm)) s).submatrix
        id (Fin.cast (Nat.min_eq_left hk)) := by
  ext i j
  have hj_lt : j.val < k + 1 := by have := j.isLt; omega
  simp only [colUpdate_apply, hk, ↓reduceIte, Matrix.submatrix_apply, id_eq]
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj_lt with hlt | heq
  · have hlt' : j.val < min k m := by omega
    have hcast : Fin.cast (Nat.min_eq_left hk) j = (⟨j.val, hlt⟩ : Fin k).castSucc := by
      ext; rfl
    rw [hcast, appendCol_castSucc]
    simp [hlt']
  · have hge : ¬ j.val < min k m := by omega
    have hcast : Fin.cast (Nat.min_eq_left hk) j = Fin.last k := by
      ext; exact heq
    rw [hcast, appendCol_last]
    simp [hge]

/-- Sliding-window characterization (`0 < m`, `m ≤ k`): `colUpdate m k S s` drops the first column
of `S` via `dropFirstCol` and appends `s` via `appendCol`. -/
theorem colUpdate_of_ge {ι : Type*} {m k : ℕ} (hm : 0 < m) (hk : m ≤ k)
    (S : Matrix ι (Fin (min k m)) ℝ) (s : ι → ℝ) :
    colUpdate m k S s =
      (appendCol
        (dropFirstCol (S.submatrix id (Fin.cast (by omega : m - 1 + 1 = min k m)))) s).submatrix
          id (Fin.cast (by omega : min (k + 1) m = m - 1 + 1)) := by
  ext i j
  have hnlt : ¬ k < m := not_lt.mpr hk
  have hj_lt : j.val < m - 1 + 1 := by have := j.isLt; omega
  simp only [colUpdate_apply, hnlt, ↓reduceIte, Matrix.submatrix_apply, id_eq]
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj_lt with hlt | heq
  · have hlt' : j.val + 1 < min k m := by omega
    have hcast :
        Fin.cast (by omega : min (k + 1) m = m - 1 + 1) j =
          (⟨j.val, hlt⟩ : Fin (m - 1)).castSucc := by
      ext; rfl
    rw [hcast, appendCol_castSucc]
    simp [hlt', dropFirstCol_apply]
  · have hge : ¬ j.val + 1 < min k m := by omega
    have hcast : Fin.cast (by omega : min (k + 1) m = m - 1 + 1) j = Fin.last (m - 1) := by
      ext; exact heq
    rw [hcast, appendCol_last]
    simp [hge]

/-- Growing-window characterization (`k < m`) of `prodUpdate` in terms of `borderMatrix`. -/
theorem prodUpdate_of_lt {ι : Type*} [Fintype ι] {m k : ℕ} (hk : k < m)
    (M : Matrix (Fin (min k m)) (Fin (min k m)) ℝ)
    (S U : Matrix ι (Fin (min k m)) ℝ) (s u : ι → ℝ) :
    let c₀ := Fin.cast (Nat.min_eq_left hk.le).symm
    let c₁ := Fin.cast (Nat.min_eq_left hk)
    prodUpdate m k M S U s u =
      (borderMatrix (M.submatrix c₀ c₀) ((S.submatrix id c₀)ᵀ *ᵥ u)
        ((U.submatrix id c₀)ᵀ *ᵥ s) (s ⬝ᵥ u)).submatrix c₁ c₁ := by
  intro c₀ c₁
  ext i j
  have hi_lt : i.val < k + 1 := by have := i.isLt; omega
  have hj_lt : j.val < k + 1 := by have := j.isLt; omega
  rw [prodUpdate_apply, Matrix.submatrix_apply]
  simp only [hk, ↓reduceIte]
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi_lt with hli | hei <;>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj_lt with hlj | hej
  · have hi' : i.val < min k m := by omega
    have hj' : j.val < min k m := by omega
    have hci : c₁ i = (⟨i.val, hli⟩ : Fin k).castSucc := by ext; rfl
    have hcj : c₁ j = (⟨j.val, hlj⟩ : Fin k).castSucc := by ext; rfl
    rw [hci, hcj, borderMatrix_castSucc_castSucc]
    simp [hi', hj', c₀]
  · have hi' : i.val < min k m := by omega
    have hj' : ¬ j.val < min k m := by omega
    have hci : c₁ i = (⟨i.val, hli⟩ : Fin k).castSucc := by ext; rfl
    have hcj : c₁ j = Fin.last k := by ext; exact hej
    rw [hci, hcj, borderMatrix_castSucc_last]
    simp [hi', hj', c₀, Matrix.mulVec, dotProduct]
  · have hi' : ¬ i.val < min k m := by omega
    have hj' : j.val < min k m := by omega
    have hci : c₁ i = Fin.last k := by ext; exact hei
    have hcj : c₁ j = (⟨j.val, hlj⟩ : Fin k).castSucc := by ext; rfl
    rw [hci, hcj, borderMatrix_last_castSucc]
    simp [hi', hj', c₀, Matrix.mulVec, dotProduct]
  · have hi' : ¬ i.val < min k m := by omega
    have hj' : ¬ j.val < min k m := by omega
    have hci : c₁ i = Fin.last k := by ext; exact hei
    have hcj : c₁ j = Fin.last k := by ext; exact hej
    rw [hci, hcj, borderMatrix_last_last]
    simp [hi', hj']

/-- Sliding-window characterization (`0 < m`, `m ≤ k`) of `prodUpdate` in terms of `borderMatrix`,
`dropFirstRowCol`, and `dropFirstCol`. -/
theorem prodUpdate_of_ge {ι : Type*} [Fintype ι] {m k : ℕ} (hm : 0 < m) (hk : m ≤ k)
    (M : Matrix (Fin (min k m)) (Fin (min k m)) ℝ)
    (S U : Matrix ι (Fin (min k m)) ℝ) (s u : ι → ℝ) :
    let c₀ := Fin.cast (by omega : m - 1 + 1 = min k m)
    let c₁ := Fin.cast (by omega : min (k + 1) m = m - 1 + 1)
    prodUpdate m k M S U s u =
      (borderMatrix (dropFirstRowCol (M.submatrix c₀ c₀))
        ((dropFirstCol (S.submatrix id c₀))ᵀ *ᵥ u)
        ((dropFirstCol (U.submatrix id c₀))ᵀ *ᵥ s) (s ⬝ᵥ u)).submatrix c₁ c₁ := by
  intro c₀ c₁
  ext i j
  have hnlt : ¬ k < m := not_lt.mpr hk
  have hi_lt : i.val < m - 1 + 1 := by have := i.isLt; omega
  have hj_lt : j.val < m - 1 + 1 := by have := j.isLt; omega
  rw [prodUpdate_apply, Matrix.submatrix_apply]
  simp only [hnlt, ↓reduceIte]
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi_lt with hli | hei <;>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj_lt with hlj | hej
  · have hi' : i.val + 1 < min k m := by omega
    have hj' : j.val + 1 < min k m := by omega
    have hci : c₁ i = (⟨i.val, hli⟩ : Fin (m - 1)).castSucc := by ext; rfl
    have hcj : c₁ j = (⟨j.val, hlj⟩ : Fin (m - 1)).castSucc := by ext; rfl
    rw [hci, hcj, borderMatrix_castSucc_castSucc]
    simp [hi', hj', c₀]
  · have hi' : i.val + 1 < min k m := by omega
    have hj' : ¬ j.val + 1 < min k m := by omega
    have hci : c₁ i = (⟨i.val, hli⟩ : Fin (m - 1)).castSucc := by ext; rfl
    have hcj : c₁ j = Fin.last (m - 1) := by ext; exact hej
    rw [hci, hcj, borderMatrix_castSucc_last]
    simp [hi', hj', c₀, Matrix.mulVec, dotProduct]
  · have hi' : ¬ i.val + 1 < min k m := by omega
    have hj' : j.val + 1 < min k m := by omega
    have hci : c₁ i = Fin.last (m - 1) := by ext; exact hei
    have hcj : c₁ j = (⟨j.val, hlj⟩ : Fin (m - 1)).castSucc := by ext; rfl
    rw [hci, hcj, borderMatrix_last_castSucc]
    simp [hi', hj', c₀, Matrix.mulVec, dotProduct]
  · have hi' : ¬ i.val + 1 < min k m := by omega
    have hj' : ¬ j.val + 1 < min k m := by omega
    have hci : c₁ i = Fin.last (m - 1) := by ext; exact hei
    have hcj : c₁ j = Fin.last (m - 1) := by ext; exact hej
    rw [hci, hcj, borderMatrix_last_last]
    simp [hi', hj']

/-- Exact product-update identity:
`(colUpdate m k S s)ᵀ * colUpdate m k U u = prodUpdate m k (Sᵀ * U) S U s u`. -/
theorem transpose_colUpdate_mul_colUpdate_eq_prodUpdate {ι : Type*} [Fintype ι] (m k : ℕ)
    (S U : Matrix ι (Fin (min k m)) ℝ) (s u : ι → ℝ) :
    (colUpdate m k S s)ᵀ * colUpdate m k U u = prodUpdate m k (Sᵀ * U) S U s u := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, colUpdate_apply, prodUpdate_apply]
  split_ifs <;> simp [Matrix.mulVec, dotProduct, mul_comm]

/-- Extracting `diagPart` commutes with `prodUpdate` by zeroing the off-diagonal matrix arguments
`S` and `U`. -/
theorem diagPart_prodUpdate_mat {ι : Type*} [Fintype ι] (m k : ℕ)
    (M : Matrix (Fin (min k m)) (Fin (min k m)) ℝ)
    (S U : Matrix ι (Fin (min k m)) ℝ) (s u : ι → ℝ) :
    diagPart (prodUpdate m k M S U s u) = prodUpdate m k (diagPart M) 0 0 s u := by
  ext i j
  have hi := i.isLt; have hj := j.isLt
  simp only [diagPart_apply, prodUpdate_apply, Matrix.transpose_zero, Matrix.zero_mulVec,
    Pi.zero_apply]
  split_ifs <;> simp_all [Fin.ext_iff] <;> omega

/-- Extracting `upperTriPart` commutes with `prodUpdate` by zeroing the third matrix argument
`U`. -/
theorem upperTriPart_prodUpdate_mat {ι : Type*} [Fintype ι] (m k : ℕ)
    (M : Matrix (Fin (min k m)) (Fin (min k m)) ℝ)
    (S U : Matrix ι (Fin (min k m)) ℝ) (s u : ι → ℝ) :
    upperTriPart (prodUpdate m k M S U s u) = prodUpdate m k (upperTriPart M) S 0 s u := by
  ext i j
  have hi := i.isLt; have hj := j.isLt
  simp only [upperTriPart_apply, prodUpdate_apply, Matrix.transpose_zero, Matrix.zero_mulVec,
    Pi.zero_apply]
  split_ifs <;> simp_all <;> omega

/-- Extracting `strictLowerPart` commutes with `prodUpdate` by zeroing `S` and `u`. -/
theorem strictLowerPart_prodUpdate_mat {ι : Type*} [Fintype ι] (m k : ℕ)
    (M : Matrix (Fin (min k m)) (Fin (min k m)) ℝ)
    (S U : Matrix ι (Fin (min k m)) ℝ) (s u : ι → ℝ) :
    strictLowerPart (prodUpdate m k M S U s u) = prodUpdate m k (strictLowerPart M) 0 U s 0 := by
  ext i j
  have hi := i.isLt; have hj := j.isLt
  simp only [strictLowerPart_apply, prodUpdate_apply, Matrix.transpose_zero, Matrix.zero_mulVec,
    Pi.zero_apply, dotProduct_zero]
  split_ifs <;> simp_all <;> omega

/-- Limited-memory diagonal update formula
`diagPart ((colUpdate m k S s)ᵀ * colUpdate m k U u) = prodUpdate m k (diagPart (Sᵀ * U)) 0 0 s u`.
-/
theorem diagPart_prodUpdate {ι : Type*} [Fintype ι] (m k : ℕ)
    (S U : Matrix ι (Fin (min k m)) ℝ) (s u : ι → ℝ) :
    diagPart ((colUpdate m k S s)ᵀ * colUpdate m k U u) =
      prodUpdate m k (diagPart (Sᵀ * U)) 0 0 s u := by
  rw [transpose_colUpdate_mul_colUpdate_eq_prodUpdate, diagPart_prodUpdate_mat]

/-- Limited-memory upper triangular update formula
`upperTriPart ((colUpdate m k S s)ᵀ * colUpdate m k U u) =
prodUpdate m k (upperTriPart (Sᵀ * U)) S 0 s u`. -/
theorem upperTriPart_prodUpdate {ι : Type*} [Fintype ι] (m k : ℕ)
    (S U : Matrix ι (Fin (min k m)) ℝ) (s u : ι → ℝ) :
    upperTriPart ((colUpdate m k S s)ᵀ * colUpdate m k U u) =
      prodUpdate m k (upperTriPart (Sᵀ * U)) S 0 s u := by
  rw [transpose_colUpdate_mul_colUpdate_eq_prodUpdate, upperTriPart_prodUpdate_mat]

/-- Limited-memory strictly lower triangular update formula
`strictLowerPart ((colUpdate m k S s)ᵀ * colUpdate m k U u) =
prodUpdate m k (strictLowerPart (Sᵀ * U)) 0 U s 0`. -/
theorem strictLowerPart_prodUpdate {ι : Type*} [Fintype ι] (m k : ℕ)
    (S U : Matrix ι (Fin (min k m)) ℝ) (s u : ι → ℝ) :
    strictLowerPart ((colUpdate m k S s)ᵀ * colUpdate m k U u) =
      prodUpdate m k (strictLowerPart (Sᵀ * U)) 0 U s 0 := by
  rw [transpose_colUpdate_mul_colUpdate_eq_prodUpdate, strictLowerPart_prodUpdate_mat]

/-- Symmetry preservation of self-Gram `prodUpdate m k M U U u u` when `M` is symmetric. -/
theorem isSymm_prodUpdate {ι : Type*} [Fintype ι] (m k : ℕ)
    {M : Matrix (Fin (min k m)) (Fin (min k m)) ℝ} (hM : M.IsSymm)
    (U : Matrix ι (Fin (min k m)) ℝ) (u : ι → ℝ) :
    (prodUpdate m k M U U u u).IsSymm := by
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  simp only [prodUpdate_apply]
  split_ifs <;> first | exact hM.apply _ _ | simp_all

/-- Iterated limited-memory column-history matrix sequence of window size `m` built from
`v : ℕ → ι → ℝ` by repeated `colUpdate`. -/
def lmColSeq {ι : Type*} (m : ℕ) (v : ℕ → ι → ℝ) : (k : ℕ) → Matrix ι (Fin (min k m)) ℝ
  | 0 => 0
  | k + 1 => colUpdate m k (lmColSeq m v k) (v k)

/-- Initial empty window `k = 0` of `lmColSeq`. -/
@[simp, grind =]
theorem lmColSeq_zero {ι : Type*} (m : ℕ) (v : ℕ → ι → ℝ) :
    lmColSeq m v 0 = 0 := rfl

/-- Recursive `colUpdate` step of `lmColSeq`. -/
@[simp, grind =]
theorem lmColSeq_succ {ι : Type*} (m : ℕ) (v : ℕ → ι → ℝ) (k : ℕ) :
    lmColSeq m v (k + 1) = colUpdate m k (lmColSeq m v k) (v k) := rfl

/-- Closed-form entry formula for the iterated limited-memory column matrix: column `j` at step `k`
stores `v (k - min k m + j.val)`. -/
theorem lmColSeq_apply {ι : Type*} (m : ℕ) (v : ℕ → ι → ℝ) (k : ℕ)
    (i : ι) (j : Fin (min k m)) :
    lmColSeq m v k i j = v (k - min k m + j.val) i := by
  induction k with
  | zero =>
    have hj := j.isLt
    omega
  | succ k ih =>
    have hj : j.val < min (k + 1) m := j.isLt
    rw [lmColSeq_succ, colUpdate_apply]
    by_cases hk : k < m
    · have hm0 : min k m = k := Nat.min_eq_left hk.le
      have hm1 : min (k + 1) m = k + 1 := Nat.min_eq_left hk
      simp only [hk, ↓reduceIte]
      by_cases hlt : j.val < min k m
      · simp only [hlt, ↓reduceDIte, ih ⟨j.val, hlt⟩]
        exact congr_arg (fun t ↦ v t i) (by omega)
      · simp only [hlt, ↓reduceDIte]
        exact congr_arg (fun t ↦ v t i) (by omega)
    · have hmk : m ≤ k := not_lt.mp hk
      have hm0 : min k m = m := Nat.min_eq_right hmk
      have hm1 : min (k + 1) m = m := Nat.min_eq_right (Nat.le_succ_of_le hmk)
      simp only [hk, ↓reduceIte]
      by_cases hlt : j.val + 1 < min k m
      · simp only [hlt, ↓reduceDIte, ih ⟨j.val + 1, hlt⟩]
        exact congr_arg (fun t ↦ v t i) (by omega)
      · simp only [hlt, ↓reduceDIte]
        exact congr_arg (fun t ↦ v t i) (by omega)

/-- When `k ≤ m`, the limited-memory history `lmColSeq m v k` coincides with the full history
matrix `colMatrix v k` up to `Fin.cast (Nat.min_eq_left hk)`. -/
theorem lmColSeq_eq_colMatrix_of_le {ι : Type*} {m k : ℕ} (hk : k ≤ m) (v : ℕ → ι → ℝ) :
    lmColSeq m v k = (colMatrix v k).submatrix id (Fin.cast (Nat.min_eq_left hk)) := by
  ext i j
  rw [lmColSeq_apply, Matrix.submatrix_apply, id_eq, colMatrix_apply, Fin.val_cast]
  congr 2
  omega

/-- Reindexing `lmColSeq m v k` along `(Nat.min_eq_left hk).symm` when `k ≤ m` recovers
`colMatrix v k` directly on `Fin k`. -/
theorem lmColSeq_submatrix_eq_colMatrix_of_le {ι : Type*} {m k : ℕ} (hk : k ≤ m)
    (v : ℕ → ι → ℝ) :
    (lmColSeq m v k).submatrix id (Fin.cast (Nat.min_eq_left hk).symm) = colMatrix v k := by
  ext i j
  rw [Matrix.submatrix_apply, id_eq, lmColSeq_eq_colMatrix_of_le hk]
  simp

end LimitedMemory

end Papers.arxiv_2208_00057

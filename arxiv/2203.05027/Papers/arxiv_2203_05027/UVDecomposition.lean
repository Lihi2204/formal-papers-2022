module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Muhammad Adil, Ramtin Madani, Sasan Tavakkol,
and Ali Davoudi, "A First-Order Numerical Algorithm without Matrix Operations",
arXiv:2203.05027 (v1), https://arxiv.org/abs/2203.05027. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Matrix.PosDef

import PaperLib.LinearAlgebra.Matrix.Woodbury

/-!
# UV Decomposition and Matrix-Free Diagonal Inversion Factors

Formalization of the UV matrix decomposition, its sparse nonzero-entry construction, the
matrix-free diagonal inversion factors $\mathbf{F}_{\mathbf{U}} =
(\mathbf{I} + \mathbf{U}\mathbf{U}^\top)^{-1}$ and $\mathbf{F}_{\mathbf{V}} =
(\mathbf{I} + \mathbf{V}\mathbf{V}^\top)^{-1}$, and the Woodbury matrix inversion identity
$(\mathbf{I} + \mathbf{U}^\top \mathbf{U})^{-1} =
\mathbf{I} - \mathbf{U}^\top \mathbf{F}_{\mathbf{U}} \mathbf{U}$ from Section IV of Adil,
Madani, Tavakkol, and Davoudi (`arXiv:2203.05027`).

## Main declarations

* **UV decomposition & column-sparsity criterion**:
  `Papers.arxiv_2203_05027.IsUVDecomposition`,
  `Papers.arxiv_2203_05027.isUVDecomposition_def`,
  `Papers.arxiv_2203_05027.isUVDecomposition_iff`,
  `Papers.arxiv_2203_05027.IsUVDecomposition.eq_mul_transpose`,
  `Papers.arxiv_2203_05027.IsUVDecomposition.isDiag_mul_transpose_left`,
  `Papers.arxiv_2203_05027.IsUVDecomposition.isDiag_mul_transpose_right`,
  `Papers.arxiv_2203_05027.IsUVDecomposition.transpose`,
  `Papers.arxiv_2203_05027.isUVDecomposition_zero`,
  `Papers.arxiv_2203_05027.isUVDecomposition_diagonal`,
  `Papers.arxiv_2203_05027.isUVDecomposition_diagonal_one`,
  `Papers.arxiv_2203_05027.isDiag_mul_transpose_of_col_subsingleton`,
  `Papers.arxiv_2203_05027.isUVDecomposition_of_col_subsingleton`,
  `Papers.arxiv_2203_05027.isUVDecomposition_of_existsUnique_col_nonzero`.
* **Matrix-free inversion factors & Woodbury identity**:
  `Papers.arxiv_2203_05027.uvFactorF`,
  `Papers.arxiv_2203_05027.uvFactorF_def`,
  `Papers.arxiv_2203_05027.posDef_one_add_mul_transpose`,
  `Papers.arxiv_2203_05027.isUnit_one_add_mul_transpose`,
  `Papers.arxiv_2203_05027.one_add_mul_transpose_mul_uvFactorF`,
  `Papers.arxiv_2203_05027.uvFactorF_mul_one_add_mul_transpose`,
  `Papers.arxiv_2203_05027.posDef_uvFactorF`,
  `Papers.arxiv_2203_05027.isSymm_uvFactorF`,
  `Papers.arxiv_2203_05027.transpose_uvFactorF`,
  `Papers.arxiv_2203_05027.isUnit_uvFactorF`,
  `Papers.arxiv_2203_05027.posDef_one_add_transpose_mul`,
  `Papers.arxiv_2203_05027.isUnit_one_add_transpose_mul`,
  `Papers.arxiv_2203_05027.one_add_transpose_mul_inv_eq_sub_uvFactorF`,
  `Papers.arxiv_2203_05027.one_add_transpose_mul_inv_mul_transpose_eq`,
  `Papers.arxiv_2203_05027.mul_transpose_eq_diagonal_of_isDiag`,
  `Papers.arxiv_2203_05027.one_le_one_add_sum_sq`,
  `Papers.arxiv_2203_05027.one_add_sum_sq_pos`,
  `Papers.arxiv_2203_05027.one_add_mul_transpose_eq_diagonal`,
  `Papers.arxiv_2203_05027.uvFactorF_eq_diagonal`,
  `Papers.arxiv_2203_05027.isDiag_uvFactorF`,
  `Papers.arxiv_2203_05027.uvFactorF_mulVec_apply`,
  `Papers.arxiv_2203_05027.IsUVDecomposition.isDiag_uvFactorF_left`,
  `Papers.arxiv_2203_05027.IsUVDecomposition.isDiag_uvFactorF_right`.
* **Sparse nonzero-entry construction & universal existence**:
  `Papers.arxiv_2203_05027.sparseUVFactorU`,
  `Papers.arxiv_2203_05027.sparseUVFactorU_def`,
  `Papers.arxiv_2203_05027.sparseUVFactorU_apply`,
  `Papers.arxiv_2203_05027.sparseUVFactorV`,
  `Papers.arxiv_2203_05027.sparseUVFactorV_def`,
  `Papers.arxiv_2203_05027.sparseUVFactorV_apply`,
  `Papers.arxiv_2203_05027.sparseUVFactorU_ne_zero_iff`,
  `Papers.arxiv_2203_05027.sparseUVFactorV_ne_zero_iff`,
  `Papers.arxiv_2203_05027.existsUnique_nonzero_col_sparseUVFactorU`,
  `Papers.arxiv_2203_05027.existsUnique_nonzero_col_sparseUVFactorV`,
  `Papers.arxiv_2203_05027.eq_sparseUVFactorU_mul_transpose_sparseUVFactorV`,
  `Papers.arxiv_2203_05027.isUVDecomposition_sparseUV`,
  `Papers.arxiv_2203_05027.sparseUVFactorU_mul_transpose_diag_apply`,
  `Papers.arxiv_2203_05027.sparseUVFactorU_mul_transpose_eq_diagonal`,
  `Papers.arxiv_2203_05027.sparseUVFactorV_mul_transpose_diag_apply`,
  `Papers.arxiv_2203_05027.sparseUVFactorV_mul_transpose_eq_diagonal`,
  `Papers.arxiv_2203_05027.exists_fin_isUVDecomposition`,
  `Papers.arxiv_2203_05027.exists_counterexample_eq8b_reversed_outer`.

## Source correspondence

Corresponds to Section IV of `arXiv:2203.05027`:
* Definition 1 (`main_admm.tex`, lines 491–494): `IsUVDecomposition`.
* Sparse nonzero-entry candidate construction (, , lines 496–506):
  `sparseUVFactorU`, `sparseUVFactorV`, `isUVDecomposition_sparseUV`,
  `exists_fin_isUVDecomposition`, `exists_counterexample_eq8b_reversed_outer`.
* Block 1 / Block 2 diagonal inversion factors, matrix inversion lemma, and Algorithm 1 Steps 1–3
  and 6 (, , , lines 590–596, 618–623, 664–666,
  691–694): `uvFactorF`, `posDef_one_add_mul_transpose`,
  `one_add_transpose_mul_inv_eq_sub_uvFactorF`, `one_add_mul_transpose_eq_diagonal`,
  `uvFactorF_eq_diagonal`, `isDiag_uvFactorF`, `uvFactorF_mulVec_apply`.

## Formalization Notes

* **Outer-product factor/transpose order in  (eq. (8b), `arXiv:2203.05027`,
  Section IV, line 501)**: Equation  writes
  $\mathbf{V} \triangleq \sum_{k=1}^o \dot{\mathbf{e}}_k^\top \ddot{\mathbf{e}}_{j_k}$, where
  $\dot{\mathbf{e}}_k \in \mathbb{R}^{o \times 1}$ and
  $\ddot{\mathbf{e}}_{j_k} \in \mathbb{R}^{n \times 1}$ are standard column basis vectors. As
  printed, the product $\dot{\mathbf{e}}_k^\top \ddot{\mathbf{e}}_{j_k}$ multiplies a $1 \times o$
  row by an $n \times 1$ column, which is conformable only when $o = n$ and then yields a
  $1 \times 1$ scalar matrix rather than an $n \times o$ matrix; moreover, even taking the
  $o \times n$ outer product in the printed factor order
  $\sum_{k=1}^o \dot{\mathbf{e}}_k \ddot{\mathbf{e}}_{j_k}^\top$ produces the transpose of the
  intended $n \times o$ factor and fails $\mathbf{A} = \mathbf{U}\mathbf{V}^\top$ on $3 \times 3$
  sparse matrices with $o = 3$ (`exists_counterexample_eq8b_reversed_outer`). Consistent
  with Definition 1 ($\mathbf{V} \in \mathbb{R}^{n \times o}$) and Example 1,
  `sparseUVFactorV` uses the outer product
  $\sum_{k=1}^o \ddot{\mathbf{e}}_{j_k} \dot{\mathbf{e}}_k^\top$, for which
  `isUVDecomposition_sparseUV` holds unconditionally.
-/

@[expose] public section

namespace Papers.arxiv_2203_05027

open Matrix

/-! ### 1. Definition of UV decomposition and single-nonzero-per-column criterion -/

section Defs

variable {m n o R : Type*}

/-- A pair `(U, V)` of matrices `U : Matrix m o R` and `V : Matrix n o R` is a **UV decomposition**
of `A : Matrix m n R` if `A = U * Vᵀ` and both `U * Uᵀ` and `V * Vᵀ` are diagonal matrices. -/
def IsUVDecomposition [Fintype o] [Mul R] [AddCommMonoid R]
    (A : Matrix m n R) (U : Matrix m o R) (V : Matrix n o R) : Prop :=
  A = U * Vᵀ ∧ (U * Uᵀ).IsDiag ∧ (V * Vᵀ).IsDiag

/-- Definitional equation for `IsUVDecomposition`. -/
theorem isUVDecomposition_def [Fintype o] [Mul R] [AddCommMonoid R]
    (A : Matrix m n R) (U : Matrix m o R) (V : Matrix n o R) :
    IsUVDecomposition A U V = (A = U * Vᵀ ∧ (U * Uᵀ).IsDiag ∧ (V * Vᵀ).IsDiag) :=
  rfl

/-- Characterization of `IsUVDecomposition A U V`. -/
@[simp, grind =]
theorem isUVDecomposition_iff [Fintype o] [Mul R] [AddCommMonoid R]
    {A : Matrix m n R} {U : Matrix m o R} {V : Matrix n o R} :
    IsUVDecomposition A U V ↔ A = U * Vᵀ ∧ (U * Uᵀ).IsDiag ∧ (V * Vᵀ).IsDiag :=
  Iff.rfl

/-- Factorization identity `A = U * Vᵀ` extracted from `IsUVDecomposition A U V`. -/
theorem IsUVDecomposition.eq_mul_transpose [Fintype o] [Mul R] [AddCommMonoid R]
    {A : Matrix m n R} {U : Matrix m o R} {V : Matrix n o R}
    (h : IsUVDecomposition A U V) : A = U * Vᵀ :=
  h.1

/-- Left Gram diagonality `(U * Uᵀ).IsDiag` extracted from `IsUVDecomposition A U V`. -/
theorem IsUVDecomposition.isDiag_mul_transpose_left [Fintype o] [Mul R] [AddCommMonoid R]
    {A : Matrix m n R} {U : Matrix m o R} {V : Matrix n o R}
    (h : IsUVDecomposition A U V) : (U * Uᵀ).IsDiag :=
  h.2.1

/-- Right Gram diagonality `(V * Vᵀ).IsDiag` extracted from `IsUVDecomposition A U V`. -/
theorem IsUVDecomposition.isDiag_mul_transpose_right [Fintype o] [Mul R] [AddCommMonoid R]
    {A : Matrix m n R} {U : Matrix m o R} {V : Matrix n o R}
    (h : IsUVDecomposition A U V) : (V * Vᵀ).IsDiag :=
  h.2.2

/-- Symmetry of UV decomposition under transposition: if `(U, V)` is a UV decomposition of `A`
over a commutative magma, then `(V, U)` is a UV decomposition of `Aᵀ`. -/
theorem IsUVDecomposition.transpose [Fintype o] [CommMagma R] [AddCommMonoid R]
    {A : Matrix m n R} {U : Matrix m o R} {V : Matrix n o R}
    (h : IsUVDecomposition A U V) : IsUVDecomposition Aᵀ V U := by
  refine ⟨?_, h.isDiag_mul_transpose_right, h.isDiag_mul_transpose_left⟩
  rw [h.eq_mul_transpose, transpose_mul, transpose_transpose]

/-- The pair `(0, 0)` is a UV decomposition of the zero matrix. -/
theorem isUVDecomposition_zero [Fintype o] [NonUnitalNonAssocSemiring R] :
    IsUVDecomposition (0 : Matrix m n R) (0 : Matrix m o R) (0 : Matrix n o R) := by
  simp

/-- Any pair of diagonal matrices `(diagonal d₁, diagonal d₂)` forms a UV decomposition of
`diagonal (fun i ↦ d₁ i * d₂ i)`. -/
theorem isUVDecomposition_diagonal [Fintype n] [DecidableEq n] [NonUnitalNonAssocSemiring R]
    (d₁ d₂ : n → R) :
    IsUVDecomposition (diagonal fun i ↦ d₁ i * d₂ i) (diagonal d₁) (diagonal d₂) := by
  simp [diagonal_mul_diagonal]

/-- Every diagonal matrix `diagonal d` admits the UV decomposition `(diagonal d, 1)`. -/
theorem isUVDecomposition_diagonal_one [Fintype n] [DecidableEq n] [NonAssocSemiring R]
    (d : n → R) : IsUVDecomposition (diagonal d) (diagonal d) 1 := by
  simp

/-- **Single-nonzero-per-column diagonality criterion**: if each column `k` of `M : Matrix d o R`
contains at most one nonzero entry, then `M * Mᵀ` is diagonal. -/
theorem isDiag_mul_transpose_of_col_subsingleton {d : Type*} [Fintype o]
    [NonUnitalNonAssocSemiring R] {M : Matrix d o R}
    (hM : ∀ k i₁ i₂, M i₁ k ≠ 0 → M i₂ k ≠ 0 → i₁ = i₂) :
    (M * Mᵀ).IsDiag := by
  intro i₁ i₂ hne
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [transpose_apply]
  by_cases h₁ : M i₁ k = 0
  · rw [h₁, zero_mul]
  · have h₂ : M i₂ k = 0 := by
      by_contra h₂
      exact hne (hM k i₁ i₂ h₁ h₂)
    rw [h₂, mul_zero]

/-- If `A = U * Vᵀ` and every column of `U` and of `V` has at most one nonzero entry, then `(U, V)`
is a UV decomposition of `A`. -/
theorem isUVDecomposition_of_col_subsingleton [Fintype o] [NonUnitalNonAssocSemiring R]
    {A : Matrix m n R} {U : Matrix m o R} {V : Matrix n o R} (hA : A = U * Vᵀ)
    (hU : ∀ k i₁ i₂, U i₁ k ≠ 0 → U i₂ k ≠ 0 → i₁ = i₂)
    (hV : ∀ k j₁ j₂, V j₁ k ≠ 0 → V j₂ k ≠ 0 → j₁ = j₂) :
    IsUVDecomposition A U V :=
  ⟨hA, isDiag_mul_transpose_of_col_subsingleton hU, isDiag_mul_transpose_of_col_subsingleton hV⟩

/-- If `A = U * Vᵀ` and every column of `U` and of `V` has a unique nonzero entry, then `(U, V)`
is a UV decomposition of `A`. -/
theorem isUVDecomposition_of_existsUnique_col_nonzero [Fintype o] [NonUnitalNonAssocSemiring R]
    {A : Matrix m n R} {U : Matrix m o R} {V : Matrix n o R}
    (hA : A = U * Vᵀ) (hU : ∀ k, ∃! i, U i k ≠ 0) (hV : ∀ k, ∃! j, V j k ≠ 0) :
    IsUVDecomposition A U V :=
  isUVDecomposition_of_col_subsingleton hA
    (fun k _ _ hi₁ hi₂ ↦ (hU k).unique hi₁ hi₂)
    (fun k _ _ hj₁ hj₂ ↦ (hV k).unique hj₁ hj₂)

end Defs

/-! ### 2. Matrix-free diagonal inversion factors and the matrix inversion lemma -/

section FactorF

/-- The matrix-free inversion factor `F_M = (I + M Mᵀ)⁻¹` associated with a factor matrix
`M : Matrix d o ℝ` (specializing to `F_U = (I + U Uᵀ)⁻¹` and `F_V = (I + V Vᵀ)⁻¹`). -/
noncomputable def uvFactorF {d o : Type*} [Fintype d] [DecidableEq d] [Fintype o]
    (M : Matrix d o ℝ) : Matrix d d ℝ :=
  (1 + M * Mᵀ)⁻¹

/-- Definitional equation for `uvFactorF`. -/
theorem uvFactorF_def {d o : Type*} [Fintype d] [DecidableEq d] [Fintype o]
    (M : Matrix d o ℝ) : uvFactorF M = (1 + M * Mᵀ)⁻¹ :=
  rfl

/-- For every real matrix `M : Matrix d o ℝ`, `1 + M * Mᵀ` is symmetric positive definite. -/
theorem posDef_one_add_mul_transpose {d o : Type*} [Finite d] [DecidableEq d] [Fintype o]
    (M : Matrix d o ℝ) : (1 + M * Mᵀ).PosDef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (PosDef.one (n := d) (R := ℝ)).add_posSemidef (posSemidef_self_mul_conjTranspose M)

/-- For every real matrix `M : Matrix d o ℝ`, `1 + M * Mᵀ` is invertible. -/
theorem isUnit_one_add_mul_transpose {d o : Type*} [Fintype d] [DecidableEq d] [Fintype o]
    (M : Matrix d o ℝ) : IsUnit (1 + M * Mᵀ) :=
  (posDef_one_add_mul_transpose M).isUnit

/-- Right inverse identity `(1 + M * Mᵀ) * uvFactorF M = 1`. -/
@[simp]
theorem one_add_mul_transpose_mul_uvFactorF {d o : Type*} [Fintype d] [DecidableEq d]
    [Fintype o] (M : Matrix d o ℝ) : (1 + M * Mᵀ) * uvFactorF M = 1 :=
  mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (isUnit_one_add_mul_transpose M))

/-- Left inverse identity `uvFactorF M * (1 + M * Mᵀ) = 1`. -/
@[simp]
theorem uvFactorF_mul_one_add_mul_transpose {d o : Type*} [Fintype d] [DecidableEq d]
    [Fintype o] (M : Matrix d o ℝ) : uvFactorF M * (1 + M * Mᵀ) = 1 :=
  nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (isUnit_one_add_mul_transpose M))

/-- The inversion factor `uvFactorF M = (1 + M * Mᵀ)⁻¹` is positive definite for every `M`. -/
theorem posDef_uvFactorF {d o : Type*} [Fintype d] [DecidableEq d] [Fintype o]
    (M : Matrix d o ℝ) : (uvFactorF M).PosDef :=
  (posDef_one_add_mul_transpose M).inv

/-- The inversion factor `uvFactorF M = (1 + M * Mᵀ)⁻¹` is symmetric for every `M`. -/
theorem isSymm_uvFactorF {d o : Type*} [Fintype d] [DecidableEq d] [Fintype o]
    (M : Matrix d o ℝ) : (uvFactorF M).IsSymm :=
  isHermitian_iff_isSymm.mp (posDef_uvFactorF M).isHermitian

/-- Transposition invariance `(uvFactorF M)ᵀ = uvFactorF M`. -/
@[simp]
theorem transpose_uvFactorF {d o : Type*} [Fintype d] [DecidableEq d] [Fintype o]
    (M : Matrix d o ℝ) : (uvFactorF M)ᵀ = uvFactorF M :=
  isSymm_uvFactorF M

/-- The inversion factor `uvFactorF M = (1 + M * Mᵀ)⁻¹` is invertible for every `M`. -/
theorem isUnit_uvFactorF {d o : Type*} [Fintype d] [DecidableEq d] [Fintype o]
    (M : Matrix d o ℝ) : IsUnit (uvFactorF M) :=
  (posDef_uvFactorF M).isUnit

/-- For every real matrix `U : Matrix m o ℝ`, `1 + Uᵀ * U` is symmetric positive definite. -/
theorem posDef_one_add_transpose_mul {m o : Type*} [Fintype m] [Finite o] [DecidableEq o]
    (U : Matrix m o ℝ) : (1 + Uᵀ * U).PosDef := by
  simpa only [transpose_transpose] using posDef_one_add_mul_transpose Uᵀ

/-- For every real matrix `U : Matrix m o ℝ`, `1 + Uᵀ * U` is invertible. -/
theorem isUnit_one_add_transpose_mul {m o : Type*} [Fintype m] [Fintype o] [DecidableEq o]
    (U : Matrix m o ℝ) : IsUnit (1 + Uᵀ * U) :=
  (posDef_one_add_transpose_mul U).isUnit

/-- **Matrix inversion lemma for `uvFactorF`**: for every real matrix `U : Matrix m o ℝ`,
`(1 + Uᵀ * U)⁻¹ = 1 - Uᵀ * uvFactorF U * U`, expressing the `o × o` inverse in terms of `U` and
`uvFactorF U = (1 + U * Uᵀ)⁻¹` without invertibility side conditions. -/
theorem one_add_transpose_mul_inv_eq_sub_uvFactorF {m o : Type*} [Fintype m] [DecidableEq m]
    [Fintype o] [DecidableEq o] (U : Matrix m o ℝ) :
    (1 + Uᵀ * U)⁻¹ = 1 - Uᵀ * uvFactorF U * U := by
  simpa only [conjTranspose_eq_transpose_of_trivial, inv_one, Matrix.mul_one, Matrix.one_mul,
    ← uvFactorF_def] using
    (PosDef.one (n := o) (R := ℝ)).woodbury_inv_eq_sub (PosDef.one (n := m) (R := ℝ)) U

/-- Push-through identity `(1 + Uᵀ * U)⁻¹ * Uᵀ = Uᵀ * uvFactorF U` for every real matrix `U`. -/
theorem one_add_transpose_mul_inv_mul_transpose_eq {m o : Type*} [Fintype m] [DecidableEq m]
    [Fintype o] [DecidableEq o] (U : Matrix m o ℝ) :
    (1 + Uᵀ * U)⁻¹ * Uᵀ = Uᵀ * uvFactorF U := by
  simpa only [← uvFactorF_def] using
    one_add_mul_inv_mul_eq (A₂ := Uᵀ) (A₄ := U) (isUnit_one_add_transpose_mul U)

/-- Whenever `M * Mᵀ` is diagonal over a semiring, `M * Mᵀ` equals the diagonal matrix with
`i`-th diagonal entry `∑ k, M i k ^ 2`. -/
theorem mul_transpose_eq_diagonal_of_isDiag {d o R : Type*} [DecidableEq d] [Fintype o]
    [Semiring R] {M : Matrix d o R} (hM : (M * Mᵀ).IsDiag) :
    M * Mᵀ = diagonal fun i ↦ ∑ k : o, M i k ^ 2 := by
  rw [← hM.diagonal_diag]
  congr 1; ext i
  simp [diag, Matrix.mul_apply, sq]

/-- Each diagonal denominator `1 + ∑ k, M i k ^ 2` is bounded below by `1`. -/
theorem one_le_one_add_sum_sq {d o : Type*} [Fintype o] (M : Matrix d o ℝ) (i : d) :
    1 ≤ 1 + ∑ k : o, M i k ^ 2 :=
  le_add_of_nonneg_right <| Finset.sum_nonneg fun k _ ↦ sq_nonneg (M i k)

/-- Each diagonal denominator `1 + ∑ k, M i k ^ 2` is strictly positive. -/
theorem one_add_sum_sq_pos {d o : Type*} [Fintype o] (M : Matrix d o ℝ) (i : d) :
    0 < 1 + ∑ k : o, M i k ^ 2 :=
  lt_of_lt_of_le zero_lt_one (one_le_one_add_sum_sq M i)

/-- Closed-form diagonal representation of `1 + M * Mᵀ` whenever `M * Mᵀ` is diagonal. -/
theorem one_add_mul_transpose_eq_diagonal {d o : Type*} [DecidableEq d] [Fintype o]
    {M : Matrix d o ℝ} (hM : (M * Mᵀ).IsDiag) :
    1 + M * Mᵀ = diagonal fun i ↦ 1 + ∑ k : o, M i k ^ 2 := by
  rw [← diagonal_one, mul_transpose_eq_diagonal_of_isDiag hM, diagonal_add]

/-- Closed-form diagonal representation of `uvFactorF M = (1 + M * Mᵀ)⁻¹` whenever `M * Mᵀ` is
diagonal: the `i`-th diagonal entry is `(1 + ∑ k, M i k ^ 2)⁻¹`. -/
theorem uvFactorF_eq_diagonal {d o : Type*} [Fintype d] [DecidableEq d] [Fintype o]
    {M : Matrix d o ℝ} (hM : (M * Mᵀ).IsDiag) :
    uvFactorF M = diagonal fun i ↦ (1 + ∑ k : o, M i k ^ 2)⁻¹ := by
  rw [uvFactorF_def, one_add_mul_transpose_eq_diagonal hM]
  refine inv_eq_right_inv ?_
  rw [diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [(one_add_sum_sq_pos M i).ne']
  · simp [hij]

/-- Whenever `M * Mᵀ` is diagonal, `uvFactorF M = (1 + M * Mᵀ)⁻¹` is also diagonal. -/
theorem isDiag_uvFactorF {d o : Type*} [Fintype d] [DecidableEq d] [Fintype o]
    {M : Matrix d o ℝ} (hM : (M * Mᵀ).IsDiag) : (uvFactorF M).IsDiag := by
  rw [uvFactorF_eq_diagonal hM]
  exact isDiag_diagonal _

/-- Matrix-free coordinatewise evaluation of `uvFactorF M *ᵥ v` when `M * Mᵀ` is diagonal:
multiplying by `(1 + M * Mᵀ)⁻¹` reduces to entrywise division by `1 + ∑ k, M i k ^ 2 ≥ 1`. -/
theorem uvFactorF_mulVec_apply {d o : Type*} [Fintype d] [DecidableEq d] [Fintype o]
    {M : Matrix d o ℝ} (hM : (M * Mᵀ).IsDiag) (v : d → ℝ) (i : d) :
    (uvFactorF M *ᵥ v) i = (1 + ∑ k : o, M i k ^ 2)⁻¹ * v i := by
  rw [uvFactorF_eq_diagonal hM, mulVec_diagonal]

/-- For any UV decomposition `(U, V)` of `A`, the left factor `uvFactorF U` is diagonal. -/
theorem IsUVDecomposition.isDiag_uvFactorF_left {m n o : Type*} [Fintype m] [DecidableEq m]
    [Fintype o] {A : Matrix m n ℝ} {U : Matrix m o ℝ} {V : Matrix n o ℝ}
    (h : IsUVDecomposition A U V) : (uvFactorF U).IsDiag :=
  isDiag_uvFactorF h.isDiag_mul_transpose_left

/-- For any UV decomposition `(U, V)` of `A`, the right factor `uvFactorF V` is diagonal. -/
theorem IsUVDecomposition.isDiag_uvFactorF_right {m n o : Type*} [Fintype n] [DecidableEq n]
    [Fintype o] {A : Matrix m n ℝ} {U : Matrix m o ℝ} {V : Matrix n o ℝ}
    (h : IsUVDecomposition A U V) : (uvFactorF V).IsDiag :=
  isDiag_uvFactorF h.isDiag_mul_transpose_right

end FactorF

/-! ### 3. General sparse nonzero-entry construction and eq. (8b) counterexample -/

section SparseConstruction

private lemma replicateCol_single_mul_transpose_apply {α β : Type*} [DecidableEq α]
    [DecidableEq β] (a : α) (b : β) (i : α) (k : β) :
    (Matrix.replicateCol (Fin 1) (Pi.single a (1 : ℝ)) *
      (Matrix.replicateCol (Fin 1) (Pi.single b (1 : ℝ)))ᵀ) i k =
      if i = a ∧ k = b then 1 else 0 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_one, replicateCol_apply, transpose_apply,
    Pi.single_apply]
  split_ifs <;> simp_all

/-- Sparse UV factor `U : Matrix m κ ℝ` constructed from an enumeration
`e : κ ≃ {p : m × n // A p.1 p.2 ≠ 0}` of the nonzero entries of `A` via the outer-product sum
`∑ k, A_{i_k, j_k} e_{i_k} e_kᵀ`. -/
def sparseUVFactorU {m n κ : Type*} [DecidableEq m] [Fintype κ] [DecidableEq κ]
    (A : Matrix m n ℝ) (e : κ ≃ {p : m × n // A p.1 p.2 ≠ 0}) : Matrix m κ ℝ :=
  ∑ k : κ, A (e k).1.1 (e k).1.2 •
    (Matrix.replicateCol (Fin 1) (Pi.single (e k).1.1 (1 : ℝ)) *
      (Matrix.replicateCol (Fin 1) (Pi.single k (1 : ℝ)))ᵀ)

/-- Definitional equation for `sparseUVFactorU`. -/
theorem sparseUVFactorU_def {m n κ : Type*} [DecidableEq m] [Fintype κ] [DecidableEq κ]
    (A : Matrix m n ℝ) (e : κ ≃ {p : m × n // A p.1 p.2 ≠ 0}) :
    sparseUVFactorU A e = ∑ k : κ, A (e k).1.1 (e k).1.2 •
      (Matrix.replicateCol (Fin 1) (Pi.single (e k).1.1 (1 : ℝ)) *
        (Matrix.replicateCol (Fin 1) (Pi.single k (1 : ℝ)))ᵀ) :=
  rfl

/-- Sparse UV factor `V : Matrix n κ ℝ` constructed from an enumeration
`e : κ ≃ {p : m × n // A p.1 p.2 ≠ 0}` of the nonzero entries of `A` via the repaired outer-product
sum `∑ k, e_{j_k} e_kᵀ`. -/
def sparseUVFactorV {m n κ : Type*} [DecidableEq n] [Fintype κ] [DecidableEq κ]
    (A : Matrix m n ℝ) (e : κ ≃ {p : m × n // A p.1 p.2 ≠ 0}) : Matrix n κ ℝ :=
  ∑ k : κ,
    Matrix.replicateCol (Fin 1) (Pi.single (e k).1.2 (1 : ℝ)) *
      (Matrix.replicateCol (Fin 1) (Pi.single k (1 : ℝ)))ᵀ

/-- Definitional equation for `sparseUVFactorV`. -/
theorem sparseUVFactorV_def {m n κ : Type*} [DecidableEq n] [Fintype κ] [DecidableEq κ]
    (A : Matrix m n ℝ) (e : κ ≃ {p : m × n // A p.1 p.2 ≠ 0}) :
    sparseUVFactorV A e = ∑ k : κ,
      Matrix.replicateCol (Fin 1) (Pi.single (e k).1.2 (1 : ℝ)) *
        (Matrix.replicateCol (Fin 1) (Pi.single k (1 : ℝ)))ᵀ :=
  rfl

/-- Entry `(i, k)` of `sparseUVFactorU A e`. -/
@[simp, grind =]
theorem sparseUVFactorU_apply {m n κ : Type*} [DecidableEq m] [Fintype κ] [DecidableEq κ]
    (A : Matrix m n ℝ) (e : κ ≃ {p : m × n // A p.1 p.2 ≠ 0}) (i : m) (k : κ) :
    sparseUVFactorU A e i k = if i = (e k).1.1 then A (e k).1.1 (e k).1.2 else 0 := by
  rw [sparseUVFactorU_def, Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, replicateCol_single_mul_transpose_apply, mul_ite,
    mul_one, mul_zero]
  rw [Finset.sum_eq_single k]
  · simp
  · intro k' _ hk'
    simp [hk'.symm]
  · intro hk
    exact (hk (Finset.mem_univ k)).elim

/-- Entry `(j, k)` of `sparseUVFactorV A e`. -/
@[simp, grind =]
theorem sparseUVFactorV_apply {m n κ : Type*} [DecidableEq n] [Fintype κ] [DecidableEq κ]
    (A : Matrix m n ℝ) (e : κ ≃ {p : m × n // A p.1 p.2 ≠ 0}) (j : n) (k : κ) :
    sparseUVFactorV A e j k = if j = (e k).1.2 then 1 else 0 := by
  rw [sparseUVFactorV_def, Matrix.sum_apply]
  simp only [replicateCol_single_mul_transpose_apply]
  rw [Finset.sum_eq_single k]
  · simp
  · intro k' _ hk'
    simp [hk'.symm]
  · intro hk
    exact (hk (Finset.mem_univ k)).elim

/-- Entry `(i, k)` of `sparseUVFactorU A e` is nonzero if and only if `i = (e k).1.1`. -/
theorem sparseUVFactorU_ne_zero_iff {m n κ : Type*} [DecidableEq m] [Fintype κ] [DecidableEq κ]
    (A : Matrix m n ℝ) (e : κ ≃ {p : m × n // A p.1 p.2 ≠ 0}) (i : m) (k : κ) :
    sparseUVFactorU A e i k ≠ 0 ↔ i = (e k).1.1 := by
  rw [sparseUVFactorU_apply]
  split_ifs with h
  · exact iff_of_true (e k).2 h
  · simp [h]

/-- Entry `(j, k)` of `sparseUVFactorV A e` is nonzero if and only if `j = (e k).1.2`. -/
theorem sparseUVFactorV_ne_zero_iff {m n κ : Type*} [DecidableEq n] [Fintype κ] [DecidableEq κ]
    (A : Matrix m n ℝ) (e : κ ≃ {p : m × n // A p.1 p.2 ≠ 0}) (j : n) (k : κ) :
    sparseUVFactorV A e j k ≠ 0 ↔ j = (e k).1.2 := by
  rw [sparseUVFactorV_apply]
  split_ifs with h <;> simp [h]

/-- Every column `k` of `sparseUVFactorU A e` has a unique nonzero entry, at row `(e k).1.1`. -/
theorem existsUnique_nonzero_col_sparseUVFactorU {m n κ : Type*} [DecidableEq m] [Fintype κ]
    [DecidableEq κ] (A : Matrix m n ℝ) (e : κ ≃ {p : m × n // A p.1 p.2 ≠ 0}) (k : κ) :
    ∃! i : m, sparseUVFactorU A e i k ≠ 0 :=
  ⟨(e k).1.1, (sparseUVFactorU_ne_zero_iff A e _ k).mpr rfl,
    fun i hi ↦ (sparseUVFactorU_ne_zero_iff A e i k).mp hi⟩

/-- Every column `k` of `sparseUVFactorV A e` has a unique nonzero entry, at row `(e k).1.2`. -/
theorem existsUnique_nonzero_col_sparseUVFactorV {m n κ : Type*} [DecidableEq n] [Fintype κ]
    [DecidableEq κ] (A : Matrix m n ℝ) (e : κ ≃ {p : m × n // A p.1 p.2 ≠ 0}) (k : κ) :
    ∃! j : n, sparseUVFactorV A e j k ≠ 0 :=
  ⟨(e k).1.2, (sparseUVFactorV_ne_zero_iff A e _ k).mpr rfl,
    fun j hj ↦ (sparseUVFactorV_ne_zero_iff A e j k).mp hj⟩

/-- Exact factorization `A = sparseUVFactorU A e * (sparseUVFactorV A e)ᵀ` for any enumeration `e`
of the nonzero entries of `A`. -/
theorem eq_sparseUVFactorU_mul_transpose_sparseUVFactorV {m n κ : Type*} [DecidableEq m]
    [DecidableEq n] [Fintype κ] [DecidableEq κ] (A : Matrix m n ℝ)
    (e : κ ≃ {p : m × n // A p.1 p.2 ≠ 0}) :
    A = sparseUVFactorU A e * (sparseUVFactorV A e)ᵀ := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hij : A i j = 0
  · rw [hij]
    symm
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [transpose_apply, sparseUVFactorU_apply, sparseUVFactorV_apply]
    split_ifs with hi hj
    · exfalso
      exact (e k).2 (by simpa only [← hi, ← hj] using hij)
    · exact mul_zero _
    · exact zero_mul _
    · exact zero_mul _
  · let p : {p : m × n // A p.1 p.2 ≠ 0} := ⟨(i, j), hij⟩
    symm
    rw [Finset.sum_eq_single (e.symm p)]
    · simp [transpose_apply, p]
    · intro k _ hk
      rw [transpose_apply, sparseUVFactorU_apply, sparseUVFactorV_apply]
      split_ifs with hi hj
      · exfalso
        apply hk
        apply e.injective
        rw [e.apply_symm_apply]
        ext <;> simp [p, hi, hj]
      · exact mul_zero _
      · exact zero_mul _
      · exact zero_mul _
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim

/-- **Correctness of the sparse UV construction**: for every matrix `A : Matrix m n ℝ` and every
bijection `e : κ ≃ {p : m × n // A p.1 p.2 ≠ 0}` enumerating its nonzero entries,
`(sparseUVFactorU A e, sparseUVFactorV A e)` is a UV decomposition of `A`. -/
theorem isUVDecomposition_sparseUV {m n κ : Type*} [DecidableEq m] [DecidableEq n] [Fintype κ]
    [DecidableEq κ] (A : Matrix m n ℝ) (e : κ ≃ {p : m × n // A p.1 p.2 ≠ 0}) :
    IsUVDecomposition A (sparseUVFactorU A e) (sparseUVFactorV A e) :=
  isUVDecomposition_of_existsUnique_col_nonzero
    (eq_sparseUVFactorU_mul_transpose_sparseUVFactorV A e)
    (existsUnique_nonzero_col_sparseUVFactorU A e)
    (existsUnique_nonzero_col_sparseUVFactorV A e)

/-- The `i`-th diagonal entry of `sparseUVFactorU A e * (sparseUVFactorU A e)ᵀ` equals the squared
Euclidean norm `∑ j, A i j ^ 2` of the `i`-th row of `A`, independent of the enumeration `e`. -/
theorem sparseUVFactorU_mul_transpose_diag_apply {m n κ : Type*} [DecidableEq m] [Fintype n]
    [Fintype κ] [DecidableEq κ] (A : Matrix m n ℝ) (e : κ ≃ {p : m × n // A p.1 p.2 ≠ 0})
    (i : m) :
    (sparseUVFactorU A e * (sparseUVFactorU A e)ᵀ) i i = ∑ j : n, A i j ^ 2 := by
  classical
  rw [Matrix.mul_apply]
  simp only [transpose_apply, sparseUVFactorU_apply]
  have hfilter :
      (∑ k : κ, (if i = (e k).1.1 then A (e k).1.1 (e k).1.2 else 0) *
          (if i = (e k).1.1 then A (e k).1.1 (e k).1.2 else 0)) =
        ∑ k ∈ Finset.univ.filter (fun k : κ ↦ (e k).1.1 = i), A i (e k).1.2 ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : (e k).1.1 = i
    · simp [hk, sq]
    · simp [Ne.symm hk, hk]
  rw [hfilter]
  have hbij :
      (∑ k ∈ Finset.univ.filter (fun k : κ ↦ (e k).1.1 = i), A i (e k).1.2 ^ 2) =
        ∑ j ∈ Finset.univ.filter (fun j : n ↦ A i j ≠ 0), A i j ^ 2 := by
    refine Finset.sum_bij (fun k _ ↦ (e k).1.2) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_filter] at hk ⊢
      exact ⟨Finset.mem_univ _, hk.2 ▸ (e k).2⟩
    · intro k₁ hk₁ k₂ hk₂ hcol
      rw [Finset.mem_filter] at hk₁ hk₂
      apply e.injective
      ext
      · exact hk₁.2.trans hk₂.2.symm
      · exact hcol
    · intro j hj
      rw [Finset.mem_filter] at hj
      refine ⟨e.symm ⟨(i, j), hj.2⟩, ?_, ?_⟩
      · rw [Finset.mem_filter]
        simp
      · simp
    · intro _ _
      rfl
  rw [hbij, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : A i j = 0 <;> simp [hj]

/-- Closed-form diagonal formula `sparseUVFactorU A e * (sparseUVFactorU A e)ᵀ =
diagonal (fun i ↦ ∑ j, A i j ^ 2)`. -/
theorem sparseUVFactorU_mul_transpose_eq_diagonal {m n κ : Type*} [DecidableEq m] [Fintype n]
    [Fintype κ] [DecidableEq κ] (A : Matrix m n ℝ) (e : κ ≃ {p : m × n // A p.1 p.2 ≠ 0}) :
    sparseUVFactorU A e * (sparseUVFactorU A e)ᵀ = diagonal fun i ↦ ∑ j : n, A i j ^ 2 := by
  have hD : (sparseUVFactorU A e * (sparseUVFactorU A e)ᵀ).IsDiag :=
    isDiag_mul_transpose_of_col_subsingleton fun k _ _ hi₁ hi₂ ↦
      (existsUnique_nonzero_col_sparseUVFactorU A e k).unique hi₁ hi₂
  rw [← hD.diagonal_diag]
  congr 1; ext i
  exact sparseUVFactorU_mul_transpose_diag_apply A e i

/-- The `j`-th diagonal entry of `sparseUVFactorV A e * (sparseUVFactorV A e)ᵀ` equals the number
of nonzero entries in column `j` of `A`, independent of the enumeration `e`. -/
theorem sparseUVFactorV_mul_transpose_diag_apply {m n κ : Type*} [Fintype m] [DecidableEq n]
    [Fintype κ] [DecidableEq κ] (A : Matrix m n ℝ) (e : κ ≃ {p : m × n // A p.1 p.2 ≠ 0})
    (j : n) :
    (sparseUVFactorV A e * (sparseUVFactorV A e)ᵀ) j j =
      ((Finset.univ.filter fun i : m ↦ A i j ≠ 0).card : ℝ) := by
  rw [Matrix.mul_apply]
  simp only [transpose_apply, sparseUVFactorV_apply]
  have hfilter :
      (∑ k : κ, (if j = (e k).1.2 then (1 : ℝ) else 0) *
          (if j = (e k).1.2 then (1 : ℝ) else 0)) =
        ((Finset.univ.filter fun k : κ ↦ (e k).1.2 = j).card : ℝ) := by
    rw [← Finset.sum_boole]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : (e k).1.2 = j
    · rw [hk]
      simp
    · simp [hk, Ne.symm hk]
  rw [hfilter]
  congr 1
  refine Finset.card_bij (fun k _ ↦ (e k).1.1) ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_filter] at hk ⊢
    exact ⟨Finset.mem_univ _, hk.2 ▸ (e k).2⟩
  · intro k₁ hk₁ k₂ hk₂ hrow
    rw [Finset.mem_filter] at hk₁ hk₂
    apply e.injective
    ext
    · exact hrow
    · exact hk₁.2.trans hk₂.2.symm
  · intro i hi
    rw [Finset.mem_filter] at hi
    exact ⟨e.symm ⟨(i, j), hi.2⟩, by simp, by simp⟩

/-- Closed-form diagonal formula `sparseUVFactorV A e * (sparseUVFactorV A e)ᵀ =
diagonal (fun j ↦ ((Finset.univ.filter fun i ↦ A i j ≠ 0).card : ℝ))`. -/
theorem sparseUVFactorV_mul_transpose_eq_diagonal {m n κ : Type*} [Fintype m] [DecidableEq n]
    [Fintype κ] [DecidableEq κ] (A : Matrix m n ℝ) (e : κ ≃ {p : m × n // A p.1 p.2 ≠ 0}) :
    sparseUVFactorV A e * (sparseUVFactorV A e)ᵀ =
      diagonal fun j ↦ ((Finset.univ.filter fun i : m ↦ A i j ≠ 0).card : ℝ) := by
  have hD : (sparseUVFactorV A e * (sparseUVFactorV A e)ᵀ).IsDiag :=
    isDiag_mul_transpose_of_col_subsingleton fun k _ _ hj₁ hj₂ ↦
      (existsUnique_nonzero_col_sparseUVFactorV A e k).unique hj₁ hj₂
  rw [← hD.diagonal_diag]
  congr 1; ext j
  exact sparseUVFactorV_mul_transpose_diag_apply A e j

/-- **Universal existence of a `Fin o`-indexed UV decomposition**: every real matrix
`A : Matrix m n ℝ` over finite index sets admits a UV decomposition `(U, V)` with inner dimension
`o = Fintype.card {p : m × n // A p.1 p.2 ≠ 0}` equal to the number of nonzero entries of `A`. -/
theorem exists_fin_isUVDecomposition {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    ∃ (o : ℕ) (U : Matrix m (Fin o) ℝ) (V : Matrix n (Fin o) ℝ),
      o = Fintype.card {p : m × n // A p.1 p.2 ≠ 0} ∧ IsUVDecomposition A U V := by
  classical
  let o := Fintype.card {p : m × n // A p.1 p.2 ≠ 0}
  let e : Fin o ≃ {p : m × n // A p.1 p.2 ≠ 0} := (Fintype.equivFin _).symm
  exact ⟨o, sparseUVFactorU A e, sparseUVFactorV A e, rfl, isUVDecomposition_sparseUV A e⟩

private def eq8bCounterexampleA : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 2, 0], ![0, 0, 3], ![4, 0, 0]]

private def eq8bCounterexampleIdx : Fin 3 → Fin 3 × Fin 3 :=
  ![(0, 1), (1, 2), (2, 0)]

private lemma eq8bCounterexampleA_idx_ne_zero (k : Fin 3) :
    eq8bCounterexampleA (eq8bCounterexampleIdx k).1 (eq8bCounterexampleIdx k).2 ≠ 0 := by
  fin_cases k <;> simp [eq8bCounterexampleA, eq8bCounterexampleIdx]

private noncomputable def eq8bCounterexampleEquiv :
    Fin 3 ≃ {p : Fin 3 × Fin 3 // eq8bCounterexampleA p.1 p.2 ≠ 0} :=
  Equiv.ofBijective
    (fun k ↦ ⟨eq8bCounterexampleIdx k, eq8bCounterexampleA_idx_ne_zero k⟩)
    ⟨by
      intro k₁ k₂ h
      have hval : eq8bCounterexampleIdx k₁ = eq8bCounterexampleIdx k₂ := congrArg Subtype.val h
      revert k₁ k₂ hval
      decide,
     by
      rintro ⟨⟨i, j⟩, hp⟩
      fin_cases i <;> fin_cases j <;> simp [eq8bCounterexampleA] at hp
      · exact ⟨0, by ext <;> rfl⟩
      · exact ⟨1, by ext <;> rfl⟩
      · exact ⟨2, by ext <;> rfl⟩⟩

/-- **Counterexample to the reversed outer-product factor order in eq. (8b)**:
there exists a $3 \times 3$ sparse real matrix `A` with $o = 3$ nonzero entries and an explicit
bijection `e : Fin 3 ≃ {p : Fin 3 × Fin 3 // A p.1 p.2 ≠ 0}` such that for the reversed outer
product `Vrev = ∑ k, e_k e_{j_k}ᵀ`, `sparseUVFactorU A e * Vrevᵀ ≠ A` (hence
`(sparseUVFactorU A e, Vrev)` is not a UV decomposition of `A`), whereas
`(sparseUVFactorU A e, sparseUVFactorV A e)` is a valid UV decomposition of `A`. -/
theorem exists_counterexample_eq8b_reversed_outer :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (e : Fin 3 ≃ {p : Fin 3 × Fin 3 // A p.1 p.2 ≠ 0}),
      Fintype.card {p : Fin 3 × Fin 3 // A p.1 p.2 ≠ 0} = 3 ∧
      let Vrev : Matrix (Fin 3) (Fin 3) ℝ :=
        ∑ k : Fin 3,
          Matrix.replicateCol (Fin 1) (Pi.single k (1 : ℝ)) *
            (Matrix.replicateCol (Fin 1) (Pi.single (e k).1.2 (1 : ℝ)))ᵀ
      sparseUVFactorU A e * Vrevᵀ ≠ A ∧
        ¬ IsUVDecomposition A (sparseUVFactorU A e) Vrev ∧
        IsUVDecomposition A (sparseUVFactorU A e) (sparseUVFactorV A e) := by
  refine ⟨eq8bCounterexampleA, eq8bCounterexampleEquiv, ?_, ?_⟩
  · simpa using Fintype.card_congr eq8bCounterexampleEquiv.symm
  · dsimp only
    set Vrev : Matrix (Fin 3) (Fin 3) ℝ :=
      ∑ k : Fin 3,
        Matrix.replicateCol (Fin 1) (Pi.single k (1 : ℝ)) *
          (Matrix.replicateCol (Fin 1) (Pi.single (eq8bCounterexampleEquiv k).1.2 (1 : ℝ)))ᵀ
    have hcoe : ∀ k : Fin 3, (eq8bCounterexampleEquiv k).1 = eq8bCounterexampleIdx k :=
      fun _ ↦ rfl
    have hne : sparseUVFactorU eq8bCounterexampleA eq8bCounterexampleEquiv * Vrevᵀ ≠
        eq8bCounterexampleA := by
      intro heq
      have h01 := congrFun₂ heq 0 1
      have hV : ∀ k j : Fin 3, Vrev k j = if j = (eq8bCounterexampleIdx k).2 then 1 else 0 := by
        intro k j
        simp only [Vrev, Matrix.sum_apply, replicateCol_single_mul_transpose_apply, hcoe]
        rw [Finset.sum_eq_single k]
        · simp
        · intro k' _ hk'
          simp [hk'.symm]
        · intro hk
          exact (hk (Finset.mem_univ k)).elim
      simp only [Matrix.mul_apply, Fin.sum_univ_three, transpose_apply, hV, sparseUVFactorU_apply,
        hcoe] at h01
      simp only [eq8bCounterexampleIdx, eq8bCounterexampleA] at h01
      norm_num at h01
    refine ⟨hne, fun hUV ↦ hne hUV.eq_mul_transpose.symm,
      isUVDecomposition_sparseUV eq8bCounterexampleA eq8bCounterexampleEquiv⟩

end SparseConstruction

end Papers.arxiv_2203_05027

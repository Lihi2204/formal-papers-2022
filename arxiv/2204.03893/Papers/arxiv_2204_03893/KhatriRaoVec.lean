module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yannis Voet, "On the fast assemblage of
   finite element matrices with application to nonlinear heat transfer problems",
   arXiv:2204.03893, https://arxiv.org/abs/2204.03893, DOI:
   https://doi.org/10.1016/j.amc.2022.127516. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.CrossApproximation
public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.LinearAlgebra.Matrix.ShiftMatrix.Kronecker
public import PaperLib.Optimization.Conic.SymmetricKronecker

/-!
# Column-Major Vectorization, Khatri–Rao Block Products, and Third-Order Tensor Algebra

This module develops the multilinear and block-matrix algebra underlying loop-free finite-element
matrix and third-order tensor assembly over commutative semirings:

1. **Vector Kronecker products, column stacking, and Roth column identities**:
   column-stacked matrices (`colStack`), rank-one outer-product vectorization (`vec_vecMulVec`,
   `vec_vecMulVec_self`) on `Matrix.kroneckerVec`, finite-sum vectorization (`vec_finset_sum`), and
   symmetric congruence specializations of Roth's column lemma (`vec_mul_mul_transpose`,
   `kronecker_mulVec_vec_mul_mul_transpose`).
2. **Khatri–Rao column combinations, Hadamard weight matrices, and horizontal block-row products**:
   columnwise Khatri–Rao linear combinations (`col_khatriRao`, `khatriRao_mulVec`,
   `vec_sum_smul_vecMulVec_eq_khatriRao_mulVec`, `colStack_vec_sum_smul_vecMulVec`,
   `vec_sum_smul_vecMulVec_mem_range_khatriRao`), two-pass diagonal scaling of Hadamard
   quadrature weight matrices (`hadamard_vecMulVec_apply`,
   `diagonal_mul_mul_diagonal_eq_hadamard_vecMulVec`, `const_hadamard_vecMulVec`),
   and horizontal block-row operator assembly (`blockRow`,
   `blockRow_mulVec_kroneckerVec`,
   `colStack_sum_smul_mulVec_eq_blockRow_mul_khatriRao`).
3. **Third-order tensors, column-major `vec3`, mode contractions, and symmetry row-elimination**:
   column-major third-order tensor vectorization (`vec3`, `vec3LinearEquiv`),
   three-way outer and Khatri–Rao products (`outer3`, `khatriRao3`,
   `vec3_outer3`, `vec3_outer3_self`,
   `vec3_sum_smul_outer3_eq_khatriRao3_mulVec`, `colStack_vec3_sum_smul_outer3`),
   matrix-vector outer products and vector-matrix Kronecker blocks (`matVecOuter`,
   `vecKroneckerMat`, `vec3_matVecOuter_mul_mul_transpose`,
   `vec3_sum_smul_matVecOuter_eq_blockRow_mulVec`,
   `colStack_vec3_sum_smul_matVecOuter`), first- and second-mode contractions with partial
   and full symmetry properties (`contractMode2`, `contractMode1`,
   `contractMode2_eq_contractMode1_of_symm12`, `contractMode2_isSymm_of_symm13`,
   `exists_symm12_contractMode2_not_isSymm`, `contractMode2_outer3`,
   `vec_contractMode2_sum_smul_outer3_self`), and upper-triangular row-elimination
   compression of vectorized symmetric matrices on `Matrix.UpperTriIdx` (`upperTriRows`,
   `unvecUpperTri`, `unvecUpperTri_isSymm`, `unvecUpperTri_upperTriRows_mulVec`,
   `unvecUpperTri_col_upperTriRows_mul`).

## Main declarations

* `colStack`, `vec_vecMulVec`, `vec_vecMulVec_self`,
  `vec_finset_sum`, `vec_mul_mul_transpose`,
  `kronecker_mulVec_vec_mul_mul_transpose`: column stacking and congruence vectorization
  identities on `Matrix.kroneckerVec`.
* `col_khatriRao`, `khatriRao_mulVec`,
  `vec_sum_smul_vecMulVec_eq_khatriRao_mulVec`, `colStack_vec_sum_smul_vecMulVec`,
  `vec_sum_smul_vecMulVec_mem_range_khatriRao`: Khatri–Rao assembly of weighted rank-one
  sums and column-space membership.
* `hadamard_vecMulVec_apply`, `diagonal_mul_mul_diagonal_eq_hadamard_vecMulVec`,
  `const_hadamard_vecMulVec`: Hadamard weight-matrix factorization and constant-coefficient
  specialization.
* `blockRow`, `blockRow_mulVec_kroneckerVec`,
  `colStack_sum_smul_mulVec_eq_blockRow_mul_khatriRao`,
  `vec_sum_smul_mul_mul_transpose_eq_blockRow_mulVec`,
  `colStack_vec_sum_smul_mul_mul_transpose`: horizontal block-row assembly of weighted
  congruence sums.
* `vec3`, `vec3LinearEquiv`, `outer3`, `khatriRao3`,
  `matVecOuter`, `vecKroneckerMat`,
  `vec3_sum_smul_outer3_eq_khatriRao3_mulVec`, `colStack_vec3_sum_smul_outer3`,
  `vec3_sum_smul_matVecOuter_eq_blockRow_mulVec`,
  `colStack_vec3_sum_smul_matVecOuter`: third-order tensor vectorization and assembly.
* `contractMode2`, `contractMode1`,
  `contractMode2_eq_contractMode1_of_symm12`, `contractMode2_isSymm_of_symm13`,
  `exists_symm12_contractMode2_not_isSymm`, `contractMode2_outer3`,
  `vec_contractMode2_sum_smul_outer3_self`: mode-1 and mode-2 tensor-vector contractions.
* `upperTriRows`, `unvecUpperTri`, `unvecUpperTri_isSymm`,
  `unvecUpperTri_upperTriRows_mulVec`, `unvecUpperTri_col_upperTriRows_mul`,
  `unvecUpperTri_col_upperTriRows_mul_of_eq_colStack`: symmetry row-elimination compression
  into `n * (n + 1) / 2` (`Matrix.card_upperTriIdx`) rows with exact symmetric reconstruction.

## Source correspondence

Corresponds to Y. Voet, *On the fast assemblage of finite element matrices with application to
nonlinear heat transfer problems*, `arXiv:2204.03893v2` (*Applied Mathematics and Computation* 436C
(2023) 127516, DOI `10.1016/j.amc.2022.127516`):

* Section 4:
  * Subsection 4.1 (mass-matrix vectorization and Hadamard weight matrix, Eq. (14)):
    `colStack`, `vec_vecMulVec`, `vec_vecMulVec_self`, `vec_finset_sum`, `col_khatriRao`,
    `khatriRao_mulVec`, `vec_sum_smul_vecMulVec_eq_khatriRao_mulVec`,
    `colStack_vec_sum_smul_vecMulVec`, `vec_sum_smul_vecMulVec_mem_range_khatriRao`,
    `hadamard_vecMulVec_apply`, `diagonal_mul_mul_diagonal_eq_hadamard_vecMulVec`,
    `const_hadamard_vecMulVec`.
  * Subsection 4.2 (conductivity-matrix vectorization and horizontal block-row product):
    `vec_mul_mul_transpose`, `blockRow`, `blockRow_mulVec_kroneckerVec`,
    `colStack_sum_smul_mulVec_eq_blockRow_mul_khatriRao`,
    `vec_sum_smul_mul_mul_transpose_eq_blockRow_mulVec`,
    `colStack_vec_sum_smul_mul_mul_transpose`.
* Section 5:
  * Mode contractions and symmetry properties of tangent tensors:
    `contractMode2`, `contractMode1`, `contractMode2_eq_contractMode1_of_symm12`,
    `contractMode2_isSymm_of_symm13`, `exists_symm12_contractMode2_not_isSymm`.
  * Subsection 5.1 (mass-tensor assembly via three-way Khatri–Rao product):
    `vec3`, `vec3LinearEquiv`, `outer3`, `khatriRao3`, `vec3_outer3`, `vec3_outer3_self`,
    `vec3_sum_smul_outer3_eq_khatriRao3_mulVec`, `colStack_vec3_sum_smul_outer3`.
  * Subsection 5.2 (conductivity-tensor assembly via vector-matrix Kronecker blocks):
    `matVecOuter`, `vecKroneckerMat`, `vec3_matVecOuter`, `vecKroneckerMat_mulVec`,
    `vec3_matVecOuter_mul_mul_transpose`, `vec3_sum_smul_matVecOuter_eq_blockRow_mulVec`,
    `colStack_vec3_sum_smul_matVecOuter`.
* Section 7:
  * Anisotropic matrix-conductivity Kronecker decoupling:
    `kronecker_mulVec_vec_mul_mul_transpose`.
  * Duplicate-row elimination on `V = Q * X` for symmetric local matrices (`Matrix.UpperTriIdx`,
    `Matrix.card_upperTriIdx`): `upperTriRows`, `unvecUpperTri`, `unvecUpperTri_isSymm`,
    `unvecUpperTri_upperTriRows_mulVec`, `unvecUpperTri_col_upperTriRows_mul`,
    `unvecUpperTri_col_upperTriRows_mul_of_eq_colStack`.
  * Decoupled assembly of the contracted mass tensor:
    `contractMode2_outer3`, `vec_contractMode2_sum_smul_outer3_self`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2204_03893

open Matrix
open PaperLib.Matrix (kroneckerVec kroneckerVec_apply)
open scoped Kronecker Matrix

/-! ### 1. Column stacking and Roth column identities -/

/-- The **column-stacked matrix** `[v c]_{c : e} : Matrix m e R` whose `c`-th column is `v c`. -/
def colStack {m e R : Type*} (v : e → m → R) : Matrix m e R :=
  Matrix.of fun i c ↦ v c i

/-- Definitional expansion of `colStack`. -/
theorem colStack_def {m e R : Type*} (v : e → m → R) :
    colStack v = Matrix.of fun i c ↦ v c i := by rfl

@[simp, grind =]
theorem colStack_apply {m e R : Type*} (v : e → m → R) (i : m) (c : e) :
    colStack v i c = v c i := by rfl

@[simp]
theorem col_colStack {m e R : Type*} (v : e → m → R) (c : e) :
    (colStack v).col c = v c := by rfl

@[simp]
theorem colStack_col {m e R : Type*} (A : Matrix m e R) :
    colStack A.col = A := by rfl

/-- Left-multiplying a column-stacked matrix `colStack v` by `Q` applies `Q *ᵥ ·` to each column. -/
theorem mul_colStack {l k e R : Type*} [Semiring R] [Fintype k]
    (Q : Matrix l k R) (v : e → k → R) :
    Q * colStack v = colStack (fun c ↦ Q *ᵥ v c) := by
  ext i c
  simp only [Matrix.mul_apply, colStack_apply, mulVec, dotProduct]

/-- Two column-stacked matrices are equal if and only if they have the same columns. -/
theorem colStack_ext_iff {m e R : Type*} {v w : e → m → R} :
    colStack v = colStack w ↔ ∀ c, v c = w c := by
  constructor
  · intro h c
    rw [← col_colStack v c, ← col_colStack w c, h]
  · intro h
    ext i c
    exact congrFun (h c) i

/-- Column-major vectorization of a rank-one outer product `vecMulVec u v` over a commutative
semiring reverses the factor order into `kroneckerVec v u`. -/
theorem vec_vecMulVec {m n R : Type*} [CommSemiring R] (u : m → R) (v : n → R) :
    (vecMulVec u v).vec = kroneckerVec v u := by
  ext ⟨i, j⟩
  simp only [vec, vecMulVec_apply, kroneckerVec_apply, mul_comm]

/-- Column-major vectorization of a symmetric rank-one outer product `vecMulVec u u` over a
commutative semiring equals `kroneckerVec u u`. -/
theorem vec_vecMulVec_self {m R : Type*} [CommSemiring R] (u : m → R) :
    (vecMulVec u u).vec = kroneckerVec u u :=
  vec_vecMulVec u u

/-- Column-major vectorization commutes with finite sums of matrices. -/
theorem vec_finset_sum {ι m n R : Type*} [AddCommMonoid R]
    (s : Finset ι) (F : ι → Matrix m n R) :
    (∑ a ∈ s, F a).vec = ∑ a ∈ s, (F a).vec :=
  vec_sum s F

/-- **Symmetric congruence specialization of Roth's column lemma**: over a commutative semiring `R`,
`(J * A * Jᵀ).vec = (J ⊗ₖ J) *ᵥ A.vec`. -/
theorem vec_mul_mul_transpose {n_p d R : Type*} [CommSemiring R] [Fintype d]
    (J : Matrix n_p d R) (A : Matrix d d R) :
    (J * A * Jᵀ).vec = (J ⊗ₖ J) *ᵥ A.vec :=
  (kronecker_mulVec_vec J A J).symm

/-- **Anisotropic congruence decoupling identity**: over a commutative semiring `R`, applying
`J ⊗ₖ J` to the vectorization of `B_inv * c * B_invᵀ` factors as
`((J ⊗ₖ J) * (B_inv ⊗ₖ B_inv)) *ᵥ c.vec`. -/
theorem kronecker_mulVec_vec_mul_mul_transpose {n_p d R : Type*} [CommSemiring R] [Fintype d]
    (J : Matrix n_p d R) (B_inv c : Matrix d d R) :
    (J ⊗ₖ J) *ᵥ (B_inv * c * B_invᵀ).vec = ((J ⊗ₖ J) * (B_inv ⊗ₖ B_inv)) *ᵥ c.vec := by
  rw [vec_mul_mul_transpose, mulVec_mulVec]

/-! ### 2. Khatri–Rao column combinations, Hadamard weights, and horizontal block-row calculus -/

/-- The `r`-th column of `A.khatriRao B` is the vector Kronecker product of the `r`-th columns of
`A` and `B`. -/
@[simp]
theorem col_khatriRao {m n q R : Type*} [Mul R]
    (A : Matrix m q R) (B : Matrix n q R) (r : q) :
    (A.khatriRao B).col r = kroneckerVec (A.col r) (B.col r) := by
  ext ⟨i, j⟩
  simp only [col_apply, khatriRao_apply, kroneckerVec_apply]

/-- Over a commutative semiring `R`, multiplying `A.khatriRao B` by a weight vector `Λ_e` forms the
`Λ_e`-weighted linear combination of columnwise vector Kronecker products. -/
theorem khatriRao_mulVec {m n q R : Type*} [CommSemiring R] [Fintype q]
    (A : Matrix m q R) (B : Matrix n q R) (Λ_e : q → R) :
    (A.khatriRao B) *ᵥ Λ_e = ∑ r : q, Λ_e r • kroneckerVec (A.col r) (B.col r) := by
  ext ⟨i, j⟩
  simp only [mulVec, dotProduct, khatriRao_apply, Finset.sum_apply, Pi.smul_apply,
    kroneckerVec_apply, col_apply, smul_eq_mul, mul_comm]

/-- Vectorizing a weighted sum of rank-one outer products `vecMulVec (B.col r) (A.col r)` produces
`(A.khatriRao B) *ᵥ Λ_e`. -/
theorem vec_sum_smul_vecMulVec_of {m n q R : Type*} [CommSemiring R] [Fintype q]
    (A : Matrix m q R) (B : Matrix n q R) (Λ_e : q → R) :
    (∑ r : q, Λ_e r • vecMulVec (B.col r) (A.col r)).vec = (A.khatriRao B) *ᵥ Λ_e := by
  rw [vec_finset_sum, khatriRao_mulVec]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [vec_smul, vec_vecMulVec]

/-- **Single-element Khatri–Rao rank-one assembly identity**: over a commutative semiring `R`,
the vectorization of `∑ r, Λ_e r • vecMulVec (Φ.col r) (Φ.col r)` equals `(Φ.khatriRao Φ) *ᵥ Λ_e`.
-/
theorem vec_sum_smul_vecMulVec_eq_khatriRao_mulVec {n_p q R : Type*} [CommSemiring R] [Fintype q]
    (Φ : Matrix n_p q R) (Λ_e : q → R) :
    (∑ r : q, Λ_e r • vecMulVec (Φ.col r) (Φ.col r)).vec = (Φ.khatriRao Φ) *ᵥ Λ_e :=
  vec_sum_smul_vecMulVec_of Φ Φ Λ_e

/-- **Multi-element Khatri–Rao rank-one assembly identity**: stacking the vectorized weighted
rank-one sums over all `e : elem` equals the single matrix product `(Φ.khatriRao Φ) * Λ`. -/
theorem colStack_vec_sum_smul_vecMulVec {n_p q elem R : Type*} [CommSemiring R] [Fintype q]
    (Φ : Matrix n_p q R) (Λ : Matrix q elem R) :
    colStack (fun e ↦ (∑ r : q, Λ r e • vecMulVec (Φ.col r) (Φ.col r)).vec) =
      (Φ.khatriRao Φ) * Λ := by
  have hmul : (Φ.khatriRao Φ) * Λ = colStack (fun e ↦ (Φ.khatriRao Φ) *ᵥ Λ.col e) := by
    rw [← mul_colStack, colStack_col]
  rw [hmul, colStack_ext_iff]
  intro e
  exact vec_sum_smul_vecMulVec_eq_khatriRao_mulVec Φ (Λ.col e)

/-- Every vectorized weighted sum `∑ r, Λ_e r • vecMulVec (Φ.col r) (Φ.col r)` lies in the column
space (`LinearMap.range`) of `(Φ.khatriRao Φ).mulVecLin`. -/
theorem vec_sum_smul_vecMulVec_mem_range_khatriRao {n_p q R : Type*} [CommSemiring R] [Fintype q]
    (Φ : Matrix n_p q R) (Λ_e : q → R) :
    (∑ r : q, Λ_e r • vecMulVec (Φ.col r) (Φ.col r)).vec ∈
      LinearMap.range (Φ.khatriRao Φ).mulVecLin :=
  ⟨Λ_e, (vec_sum_smul_vecMulVec_eq_khatriRao_mulVec Φ Λ_e).symm⟩

/-- Entrywise evaluation of the Hadamard product `S ⊙ vecMulVec w b` at `(r, e)`. -/
theorem hadamard_vecMulVec_apply {q elem R : Type*} [Mul R]
    (S : Matrix q elem R) (w : q → R) (b : elem → R) (r : q) (e : elem) :
    (S ⊙ vecMulVec w b) r e = S r e * (w r * b e) := rfl

/-- **Two-pass diagonal scaling identity for Hadamard weight matrices**: over a commutative
semiring `R`, `diagonal w * S * diagonal b = S ⊙ vecMulVec w b`, allowing row scaling by `w`
followed by column scaling by `b` without materializing `vecMulVec w b`. -/
theorem diagonal_mul_mul_diagonal_eq_hadamard_vecMulVec {q elem R : Type*} [CommSemiring R]
    [Fintype q] [Fintype elem] [DecidableEq q] [DecidableEq elem]
    (w : q → R) (S : Matrix q elem R) (b : elem → R) :
    diagonal w * S * diagonal b = S ⊙ vecMulVec w b := by
  ext r e
  rw [mul_diagonal, diagonal_mul, hadamard_vecMulVec_apply]
  ring

/-- **Constant-coefficient specialization of the Hadamard weight matrix**: when every entry of `S`
equals a constant scalar `c`, `(Matrix.of fun _ _ ↦ c) ⊙ vecMulVec w b = c • vecMulVec w b`. -/
theorem const_hadamard_vecMulVec {q elem R : Type*} [Semiring R]
    (c : R) (w : q → R) (b : elem → R) :
    (Matrix.of fun (_ : q) (_ : elem) ↦ c) ⊙ vecMulVec w b = c • vecMulVec w b := by
  ext r e
  simp only [hadamard_apply, of_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul]

/-- The **horizontal block-row matrix** `[B r]_{r : q} : Matrix row (q × col) R` concatenating a
family of matrices `B : q → Matrix row col R` side by side along the column index `q × col`. -/
def blockRow {row q col R : Type*} (B : q → Matrix row col R) : Matrix row (q × col) R :=
  Matrix.of fun i qc ↦ B qc.1 i qc.2

/-- Definitional expansion of `blockRow`. -/
theorem blockRow_def {row q col R : Type*} (B : q → Matrix row col R) :
    blockRow B = Matrix.of fun i qc ↦ B qc.1 i qc.2 := by rfl

@[simp, grind =]
theorem blockRow_apply {row q col R : Type*}
    (B : q → Matrix row col R) (i : row) (qc : q × col) :
    blockRow B i qc = B qc.1 i qc.2 := by rfl

/-- Applying `blockRow B` to a vector Kronecker product `kroneckerVec Λ_e w_e` evaluates the
`Λ_e`-weighted sum `∑ r, Λ_e r • (B r *ᵥ w_e)`. -/
theorem blockRow_mulVec_kroneckerVec {row q col R : Type*} [CommSemiring R]
    [Fintype q] [Fintype col]
    (B : q → Matrix row col R) (Λ_e : q → R) (w_e : col → R) :
    blockRow B *ᵥ kroneckerVec Λ_e w_e = ∑ r : q, Λ_e r • (B r *ᵥ w_e) := by
  ext i
  simp only [mulVec, dotProduct, blockRow_apply, kroneckerVec_apply, Fintype.sum_prod_type,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  ring

/-- **Multi-element horizontal block-row Khatri–Rao identity**: stacking the weighted sums
`∑ r, Λ r e • (B r *ᵥ W.col e)` across all `e : elem` equals `blockRow B * (Λ.khatriRao W)`. -/
theorem colStack_sum_smul_mulVec_eq_blockRow_mul_khatriRao
    {row q col elem R : Type*} [CommSemiring R] [Fintype q] [Fintype col]
    (B : q → Matrix row col R) (Λ : Matrix q elem R) (W : Matrix col elem R) :
    colStack (fun e ↦ ∑ r : q, Λ r e • (B r *ᵥ W.col e)) = blockRow B * (Λ.khatriRao W) := by
  have hmul :
      blockRow B * (Λ.khatriRao W) =
        colStack (fun e ↦ blockRow B *ᵥ (Λ.khatriRao W).col e) := by
    rw [← mul_colStack, colStack_col]
  rw [hmul, colStack_ext_iff]
  intro e
  rw [col_khatriRao, blockRow_mulVec_kroneckerVec]
  rfl

/-- **Single-element conductivity congruence assembly**: vectorizing
`∑ r, Λ_e r • (J r * A_e * (J r)ᵀ)` yields
`blockRow (fun r ↦ J r ⊗ₖ J r) *ᵥ kroneckerVec Λ_e A_e.vec`. -/
theorem vec_sum_smul_mul_mul_transpose_eq_blockRow_mulVec
    {n_p d q R : Type*} [CommSemiring R] [Fintype q] [Fintype d]
    (J : q → Matrix n_p d R) (A_e : Matrix d d R) (Λ_e : q → R) :
    (∑ r : q, Λ_e r • (J r * A_e * (J r)ᵀ)).vec =
      blockRow (fun r ↦ J r ⊗ₖ J r) *ᵥ kroneckerVec Λ_e A_e.vec := by
  rw [vec_finset_sum, blockRow_mulVec_kroneckerVec]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [vec_smul, vec_mul_mul_transpose]

/-- **Multi-element conductivity congruence assembly**: stacking the vectorizations of
`∑ r, Λ r e • (J r * A e * (J r)ᵀ)` over all `e : elem` factors as
`blockRow (fun r ↦ J r ⊗ₖ J r) * (Λ.khatriRao (colStack fun e ↦ (A e).vec))`. -/
theorem colStack_vec_sum_smul_mul_mul_transpose
    {n_p d q elem R : Type*} [CommSemiring R] [Fintype q] [Fintype d]
    (J : q → Matrix n_p d R) (A : elem → Matrix d d R) (Λ : Matrix q elem R) :
    colStack (fun e ↦ (∑ r : q, Λ r e • (J r * A e * (J r)ᵀ)).vec) =
      blockRow (fun r ↦ J r ⊗ₖ J r) * (Λ.khatriRao (colStack fun e ↦ (A e).vec)) := by
  rw [← colStack_sum_smul_mulVec_eq_blockRow_mul_khatriRao, colStack_ext_iff]
  intro e
  rw [vec_finset_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [vec_smul, vec_mul_mul_transpose, col_colStack]

/-! ### 3. Third-order tensors, column-major `vec3`, and three-way Khatri–Rao products -/

/-- **Column-major vectorization** of a third-order tensor `T : I → J → K → R`, indexed by
`K × (J × I)` so that the first mode `i : I` varies fastest, `j : J` varies second, and `k : K`
varies slowest: `vec3 T (k, (j, i)) = T i j k`. -/
def vec3 {I J K R : Type*} (T : I → J → K → R) : K × (J × I) → R :=
  fun kji ↦ T kji.2.2 kji.2.1 kji.1

/-- Definitional expansion of `vec3`. -/
theorem vec3_def {I J K R : Type*} (T : I → J → K → R) :
    vec3 T = fun kji ↦ T kji.2.2 kji.2.1 kji.1 := by rfl

@[simp, grind =]
theorem vec3_apply {I J K R : Type*} (T : I → J → K → R) (kji : K × (J × I)) :
    vec3 T kji = T kji.2.2 kji.2.1 kji.1 := by rfl

@[simp]
theorem vec3_add' {I J K R : Type*} [Add R] (T₁ T₂ : I → J → K → R) :
    vec3 (T₁ + T₂) = vec3 T₁ + vec3 T₂ := by rfl

@[simp]
theorem vec3_smul {I J K S R : Type*} [SMul S R] (c : S) (T : I → J → K → R) :
    vec3 (c • T) = c • vec3 T := by rfl

/-- Column-major third-order tensor vectorization commutes with finite sums. -/
theorem vec3_finset_sum {ι I J K R : Type*} [AddCommMonoid R]
    (s : Finset ι) (F : ι → I → J → K → R) :
    vec3 (∑ a ∈ s, F a) = ∑ a ∈ s, vec3 (F a) := by
  ext kji
  simp only [vec3_apply, Finset.sum_apply]

/-- Column-major third-order tensor vectorization `vec3` bundled as an `R`-linear
equivalence `(I → J → K → R) ≃ₗ[R] (K × (J × I) → R)` over any semiring `R`. -/
def vec3LinearEquiv (R I J K : Type*) [Semiring R] :
    (I → J → K → R) ≃ₗ[R] (K × (J × I) → R) where
  toFun := vec3
  invFun v i j k := v (k, (j, i))
  map_add' := vec3_add'
  map_smul' := vec3_smul
  left_inv _ := by rfl
  right_inv _ := by rfl

section Vec3LinearEquiv
variable {R I J K : Type*} [Semiring R]

/-- Definitional expansion of `vec3LinearEquiv`. -/
theorem vec3LinearEquiv_def :
    vec3LinearEquiv R I J K =
      { toFun := vec3, invFun := fun v i j k ↦ v (k, (j, i)),
        map_add' := vec3_add', map_smul' := vec3_smul,
        left_inv := fun _ ↦ by rfl, right_inv := fun _ ↦ by rfl } := by rfl

/-- The underlying function of `vec3LinearEquiv R I J K` is `vec3`. -/
theorem coe_vec3LinearEquiv : ⇑(vec3LinearEquiv R I J K) = vec3 := by rfl

@[simp, grind =]
theorem vec3LinearEquiv_apply (T : I → J → K → R) (kji : K × (J × I)) :
    vec3LinearEquiv R I J K T kji = T kji.2.2 kji.2.1 kji.1 := by rfl

@[simp, grind =]
theorem vec3LinearEquiv_symm_apply (v : K × (J × I) → R) (i : I) (j : J) (k : K) :
    (vec3LinearEquiv R I J K).symm v i j k = v (k, (j, i)) := by rfl

@[simp]
theorem vec3LinearEquiv_symm_vec3 (T : I → J → K → R) :
    (vec3LinearEquiv R I J K).symm (vec3 T) = T := by rfl

end Vec3LinearEquiv

/-- The **three-way outer product** `u ∘ v ∘ w : I → J → K → R` of three vectors, defined entrywise
by `outer3 u v w i j k = u i * v j * w k`. -/
def outer3 {I J K R : Type*} [Mul R] (u : I → R) (v : J → R) (w : K → R) : I → J → K → R :=
  fun i j k ↦ u i * v j * w k

/-- Definitional expansion of `outer3`. -/
theorem outer3_def {I J K R : Type*} [Mul R] (u : I → R) (v : J → R) (w : K → R) :
    outer3 u v w = fun i j k ↦ u i * v j * w k := by rfl

@[simp, grind =]
theorem outer3_apply {I J K R : Type*} [Mul R]
    (u : I → R) (v : J → R) (w : K → R) (i : I) (j : J) (k : K) :
    outer3 u v w i j k = u i * v j * w k := by rfl

/-- The **three-way column-wise Khatri–Rao product** `A ⊙ B ⊙ C : Matrix (K × (J × I)) q R`,
defined as `A.khatriRao (B.khatriRao C)`. -/
def khatriRao3 {K J I q R : Type*} [Mul R]
    (A : Matrix K q R) (B : Matrix J q R) (C : Matrix I q R) : Matrix (K × (J × I)) q R :=
  A.khatriRao (B.khatriRao C)

/-- Definitional expansion of `khatriRao3`. -/
theorem khatriRao3_def {K J I q R : Type*} [Mul R]
    (A : Matrix K q R) (B : Matrix J q R) (C : Matrix I q R) :
    khatriRao3 A B C = A.khatriRao (B.khatriRao C) := by rfl

@[simp, grind =]
theorem khatriRao3_apply {K J I q R : Type*} [Mul R]
    (A : Matrix K q R) (B : Matrix J q R) (C : Matrix I q R) (kji : K × (J × I)) (r : q) :
    khatriRao3 A B C kji r = A kji.1 r * (B kji.2.1 r * C kji.2.2 r) := by rfl

/-- Column-major vectorization of a three-way outer product `outer3 u v w` over a commutative
semiring equals the nested vector Kronecker product `kroneckerVec w (kroneckerVec v u)`. -/
theorem vec3_outer3 {I J K R : Type*} [CommSemiring R] (u : I → R) (v : J → R) (w : K → R) :
    vec3 (outer3 u v w) = kroneckerVec w (kroneckerVec v u) := by
  ext ⟨k, j, i⟩
  simp only [vec3_apply, outer3_apply, kroneckerVec_apply]
  ring

/-- Column-major vectorization of a symmetric three-way outer product `outer3 u u u` over a
commutative semiring equals `kroneckerVec u (kroneckerVec u u)`. -/
theorem vec3_outer3_self {I R : Type*} [CommSemiring R] (u : I → R) :
    vec3 (outer3 u u u) = kroneckerVec u (kroneckerVec u u) :=
  vec3_outer3 u u u

/-- Vectorizing a weighted sum of three-way outer products `outer3 (C.col r) (B.col r) (A.col r)`
yields `khatriRao3 A B C *ᵥ Λ_e`. -/
theorem vec3_sum_smul_outer3_of {I J K q R : Type*} [CommSemiring R] [Fintype q]
    (C : Matrix I q R) (B : Matrix J q R) (A : Matrix K q R) (Λ_e : q → R) :
    vec3 (∑ r : q, Λ_e r • outer3 (C.col r) (B.col r) (A.col r)) =
      khatriRao3 A B C *ᵥ Λ_e := by
  rw [vec3_finset_sum, khatriRao3_def, khatriRao_mulVec]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [vec3_smul, vec3_outer3, col_khatriRao]

/-- **Single-element three-way Khatri–Rao assembly identity**: over a commutative semiring `R`,
`vec3 (∑ r, Λ_e r • outer3 (Φ.col r) (Φ.col r) (Φ.col r)) = khatriRao3 Φ Φ Φ *ᵥ Λ_e`. -/
theorem vec3_sum_smul_outer3_eq_khatriRao3_mulVec {n_p q R : Type*} [CommSemiring R] [Fintype q]
    (Φ : Matrix n_p q R) (Λ_e : q → R) :
    vec3 (∑ r : q, Λ_e r • outer3 (Φ.col r) (Φ.col r) (Φ.col r)) =
      khatriRao3 Φ Φ Φ *ᵥ Λ_e :=
  vec3_sum_smul_outer3_of Φ Φ Φ Λ_e

/-- **Multi-element three-way Khatri–Rao assembly identity**: stacking the vectorized local
symmetric third-order tensors across all `e : elem` equals `khatriRao3 Φ Φ Φ * Λ`. -/
theorem colStack_vec3_sum_smul_outer3 {n_p q elem R : Type*} [CommSemiring R] [Fintype q]
    (Φ : Matrix n_p q R) (Λ : Matrix q elem R) :
    colStack (fun e ↦ vec3 (∑ r : q, Λ r e • outer3 (Φ.col r) (Φ.col r) (Φ.col r))) =
      khatriRao3 Φ Φ Φ * Λ := by
  have hmul :
      khatriRao3 Φ Φ Φ * Λ = colStack (fun e ↦ khatriRao3 Φ Φ Φ *ᵥ Λ.col e) := by
    rw [← mul_colStack, colStack_col]
  rw [hmul, colStack_ext_iff]
  intro e
  exact vec3_sum_smul_outer3_eq_khatriRao3_mulVec Φ (Λ.col e)

/-! ### 4. Matrix-vector outer products and vector-matrix Kronecker blocks -/

/-- The **matrix-vector outer product** `M ∘ w : I → J → K → R` of a matrix `M : Matrix I J R` and
a vector `w : K → R`, defined entrywise by `matVecOuter M w i j k = M i j * w k`. -/
def matVecOuter {I J K R : Type*} [Mul R] (M : Matrix I J R) (w : K → R) : I → J → K → R :=
  fun i j k ↦ M i j * w k

/-- Definitional expansion of `matVecOuter`. -/
theorem matVecOuter_def {I J K R : Type*} [Mul R] (M : Matrix I J R) (w : K → R) :
    matVecOuter M w = fun i j k ↦ M i j * w k := by rfl

@[simp, grind =]
theorem matVecOuter_apply {I J K R : Type*} [Mul R]
    (M : Matrix I J R) (w : K → R) (i : I) (j : J) (k : K) :
    matVecOuter M w i j k = M i j * w k := by rfl

/-- The **vector-matrix Kronecker product** `w ⊗ B : Matrix (K × row) col R` treating `w : K → R`
as a column vector, defined entrywise by `vecKroneckerMat w B (k, i) c = w k * B i c`. -/
def vecKroneckerMat {K row col R : Type*} [Mul R]
    (w : K → R) (B : Matrix row col R) : Matrix (K × row) col R :=
  Matrix.of fun kr c ↦ w kr.1 * B kr.2 c

/-- Definitional expansion of `vecKroneckerMat`. -/
theorem vecKroneckerMat_def {K row col R : Type*} [Mul R]
    (w : K → R) (B : Matrix row col R) :
    vecKroneckerMat w B = Matrix.of fun kr c ↦ w kr.1 * B kr.2 c := by rfl

@[simp, grind =]
theorem vecKroneckerMat_apply {K row col R : Type*} [Mul R]
    (w : K → R) (B : Matrix row col R) (kr : K × row) (c : col) :
    vecKroneckerMat w B kr c = w kr.1 * B kr.2 c := by rfl

/-- Column-major vectorization of `matVecOuter M w` over a commutative semiring equals
`kroneckerVec w M.vec`. -/
theorem vec3_matVecOuter {I J K R : Type*} [CommSemiring R] (M : Matrix I J R) (w : K → R) :
    vec3 (matVecOuter M w) = kroneckerVec w M.vec := by
  ext ⟨k, j, i⟩
  simp only [vec3_apply, matVecOuter_apply, kroneckerVec_apply, vec, mul_comm]

/-- Multiplying `vecKroneckerMat w B` by a vector `x` equals `kroneckerVec w (B *ᵥ x)`. -/
theorem vecKroneckerMat_mulVec {K row col R : Type*} [Semiring R] [Fintype col]
    (w : K → R) (B : Matrix row col R) (x : col → R) :
    vecKroneckerMat w B *ᵥ x = kroneckerVec w (B *ᵥ x) := by
  ext ⟨k, r⟩
  simp only [mulVec, dotProduct, vecKroneckerMat_apply, kroneckerVec_apply, Finset.mul_sum,
    mul_assoc]

/-- **Vectorized congruence-outer-product identity**: over a commutative semiring `R`,
`vec3 (matVecOuter (J * A * Jᵀ) w) = vecKroneckerMat w (J ⊗ₖ J) *ᵥ A.vec`. -/
theorem vec3_matVecOuter_mul_mul_transpose {n_p K d R : Type*} [CommSemiring R] [Fintype d]
    (J : Matrix n_p d R) (A : Matrix d d R) (w : K → R) :
    vec3 (matVecOuter (J * A * Jᵀ) w) = vecKroneckerMat w (J ⊗ₖ J) *ᵥ A.vec := by
  rw [vec3_matVecOuter, vec_mul_mul_transpose, vecKroneckerMat_mulVec]

/-- **Single-element conductivity-tensor assembly identity**: vectorizing the weighted sum
`∑ r, Λ_e r • matVecOuter (J r * A_e * (J r)ᵀ) (Φ.col r)` produces
`blockRow (fun r ↦ vecKroneckerMat (Φ.col r) (J r ⊗ₖ J r)) *ᵥ kroneckerVec Λ_e A_e.vec`. -/
theorem vec3_sum_smul_matVecOuter_eq_blockRow_mulVec
    {n_p K d q R : Type*} [CommSemiring R] [Fintype q] [Fintype d]
    (J : q → Matrix n_p d R) (Φ : Matrix K q R) (A_e : Matrix d d R) (Λ_e : q → R) :
    vec3 (∑ r : q, Λ_e r • matVecOuter (J r * A_e * (J r)ᵀ) (Φ.col r)) =
      blockRow (fun r ↦ vecKroneckerMat (Φ.col r) (J r ⊗ₖ J r)) *ᵥ
        kroneckerVec Λ_e A_e.vec := by
  rw [vec3_finset_sum, blockRow_mulVec_kroneckerVec]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [vec3_smul, vec3_matVecOuter_mul_mul_transpose]

/-- **Multi-element conductivity-tensor assembly identity**: stacking the vectorized conductivity
tensors across all `e : elem` factors into the matrix-matrix product
`blockRow (fun r ↦ vecKroneckerMat (Φ.col r) (J r ⊗ₖ J r)) * (Λ.khatriRao W)`. -/
theorem colStack_vec3_sum_smul_matVecOuter
    {n_p K d q elem R : Type*} [CommSemiring R] [Fintype q] [Fintype d]
    (J : q → Matrix n_p d R) (Φ : Matrix K q R) (A : elem → Matrix d d R)
    (Λ : Matrix q elem R) :
    colStack (fun e ↦ vec3 (∑ r : q, Λ r e • matVecOuter (J r * A e * (J r)ᵀ) (Φ.col r))) =
      blockRow (fun r ↦ vecKroneckerMat (Φ.col r) (J r ⊗ₖ J r)) *
        (Λ.khatriRao (colStack fun e ↦ (A e).vec)) := by
  rw [← colStack_sum_smul_mulVec_eq_blockRow_mul_khatriRao, colStack_ext_iff]
  intro e
  rw [vec3_sum_smul_matVecOuter_eq_blockRow_mulVec, blockRow_mulVec_kroneckerVec]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [col_colStack]

/-! ### 5. Mode-1 and mode-2 tensor contractions and symmetry properties -/

/-- **Second-mode tensor-vector contraction** `T ∘₂ v : Matrix I K R`, with `(i, k)`-entry
`∑ j : J, T i j k * v j`. -/
def contractMode2 {I J K R : Type*} [Fintype J] [Semiring R]
    (T : I → J → K → R) (v : J → R) : Matrix I K R :=
  Matrix.of fun i k ↦ ∑ j : J, T i j k * v j

/-- Definitional expansion of `contractMode2`. -/
theorem contractMode2_def {I J K R : Type*} [Fintype J] [Semiring R]
    (T : I → J → K → R) (v : J → R) :
    contractMode2 T v = Matrix.of fun i k ↦ ∑ j : J, T i j k * v j := by rfl

@[simp, grind =]
theorem contractMode2_apply {I J K R : Type*} [Fintype J] [Semiring R]
    (T : I → J → K → R) (v : J → R) (i : I) (k : K) :
    contractMode2 T v i k = ∑ j : J, T i j k * v j := by rfl

/-- **First-mode tensor-vector contraction** `T ∘₁ v : Matrix J K R`, with `(j, k)`-entry
`∑ i : I, T i j k * v i`. -/
def contractMode1 {I J K R : Type*} [Fintype I] [Semiring R]
    (T : I → J → K → R) (v : I → R) : Matrix J K R :=
  Matrix.of fun j k ↦ ∑ i : I, T i j k * v i

/-- Definitional expansion of `contractMode1`. -/
theorem contractMode1_def {I J K R : Type*} [Fintype I] [Semiring R]
    (T : I → J → K → R) (v : I → R) :
    contractMode1 T v = Matrix.of fun j k ↦ ∑ i : I, T i j k * v i := by rfl

@[simp, grind =]
theorem contractMode1_apply {I J K R : Type*} [Fintype I] [Semiring R]
    (T : I → J → K → R) (v : I → R) (j : J) (k : K) :
    contractMode1 T v j k = ∑ i : I, T i j k * v i := by rfl

/-- Left additivity of `contractMode2` in the tensor argument. -/
theorem contractMode2_add_left {I J K R : Type*} [Fintype J] [Semiring R]
    (T₁ T₂ : I → J → K → R) (v : J → R) :
    contractMode2 (T₁ + T₂) v = contractMode2 T₁ v + contractMode2 T₂ v := by
  ext i k
  simp only [contractMode2_apply, Pi.add_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

/-- Left scalar homogeneity of `contractMode2` in the tensor argument. -/
theorem contractMode2_smul_left {I J K S R : Type*} [Fintype J] [Semiring R]
    [DistribSMul S R] [IsScalarTower S R R]
    (c : S) (T : I → J → K → R) (v : J → R) :
    contractMode2 (c • T) v = c • contractMode2 T v := by
  ext i k
  simp only [contractMode2_apply, Pi.smul_apply, Matrix.smul_apply, smul_mul_assoc,
    Finset.smul_sum]

/-- `contractMode2` commutes with finite sums in the tensor argument. -/
theorem contractMode2_finset_sum_left {ι I J K R : Type*} [Fintype J] [Semiring R]
    (s : Finset ι) (F : ι → I → J → K → R) (v : J → R) :
    contractMode2 (∑ a ∈ s, F a) v = ∑ a ∈ s, contractMode2 (F a) v := by
  ext i k
  simp only [contractMode2_apply, Finset.sum_apply, Matrix.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- Right additivity of `contractMode2` in the vector argument. -/
theorem contractMode2_add_right {I J K R : Type*} [Fintype J] [Semiring R]
    (T : I → J → K → R) (v₁ v₂ : J → R) :
    contractMode2 T (v₁ + v₂) = contractMode2 T v₁ + contractMode2 T v₂ := by
  ext i k
  simp only [contractMode2_apply, Pi.add_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

/-- Right scalar homogeneity of `contractMode2` in the vector argument. -/
theorem contractMode2_smul_right {I J K S R : Type*} [Fintype J] [Semiring R]
    [DistribSMul S R] [SMulCommClass S R R]
    (T : I → J → K → R) (c : S) (v : J → R) :
    contractMode2 T (c • v) = c • contractMode2 T v := by
  ext i k
  simp only [contractMode2_apply, Pi.smul_apply, Matrix.smul_apply, mul_smul_comm, Finset.smul_sum]

/-- Left additivity of `contractMode1` in the tensor argument. -/
theorem contractMode1_add_left {I J K R : Type*} [Fintype I] [Semiring R]
    (T₁ T₂ : I → J → K → R) (v : I → R) :
    contractMode1 (T₁ + T₂) v = contractMode1 T₁ v + contractMode1 T₂ v := by
  ext j k
  simp only [contractMode1_apply, Pi.add_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

/-- Left scalar homogeneity of `contractMode1` in the tensor argument. -/
theorem contractMode1_smul_left {I J K S R : Type*} [Fintype I] [Semiring R]
    [DistribSMul S R] [IsScalarTower S R R]
    (c : S) (T : I → J → K → R) (v : I → R) :
    contractMode1 (c • T) v = c • contractMode1 T v := by
  ext j k
  simp only [contractMode1_apply, Pi.smul_apply, Matrix.smul_apply, smul_mul_assoc,
    Finset.smul_sum]

/-- `contractMode1` commutes with finite sums in the tensor argument. -/
theorem contractMode1_finset_sum_left {ι I J K R : Type*} [Fintype I] [Semiring R]
    (s : Finset ι) (F : ι → I → J → K → R) (v : I → R) :
    contractMode1 (∑ a ∈ s, F a) v = ∑ a ∈ s, contractMode1 (F a) v := by
  ext j k
  simp only [contractMode1_apply, Finset.sum_apply, Matrix.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- Right additivity of `contractMode1` in the vector argument. -/
theorem contractMode1_add_right {I J K R : Type*} [Fintype I] [Semiring R]
    (T : I → J → K → R) (v₁ v₂ : I → R) :
    contractMode1 T (v₁ + v₂) = contractMode1 T v₁ + contractMode1 T v₂ := by
  ext j k
  simp only [contractMode1_apply, Pi.add_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

/-- Right scalar homogeneity of `contractMode1` in the vector argument. -/
theorem contractMode1_smul_right {I J K S R : Type*} [Fintype I] [Semiring R]
    [DistribSMul S R] [SMulCommClass S R R]
    (T : I → J → K → R) (c : S) (v : I → R) :
    contractMode1 T (c • v) = c • contractMode1 T v := by
  ext j k
  simp only [contractMode1_apply, Pi.smul_apply, Matrix.smul_apply, mul_smul_comm, Finset.smul_sum]

/-- If `T : I → I → K → R` is symmetric in its first two modes (`∀ i j k, T i j k = T j i k`), then
second-mode contraction equals first-mode contraction: `contractMode2 T v = contractMode1 T v`. -/
theorem contractMode2_eq_contractMode1_of_symm12 {I K R : Type*} [Fintype I] [Semiring R]
    {T : I → I → K → R} {v : I → R} (hT : ∀ i j k, T i j k = T j i k) :
    contractMode2 T v = contractMode1 T v := by
  ext i k
  simp only [contractMode2_apply, contractMode1_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hT]

/-- If `T : I → J → I → R` is symmetric in its first and third modes (`∀ i j k, T i j k = T k j i`),
then `contractMode2 T v` is a symmetric matrix for every `v : J → R`. -/
theorem contractMode2_isSymm_of_symm13 {I J R : Type*} [Fintype J] [Semiring R]
    {T : I → J → I → R} {v : J → R} (hT : ∀ i j k, T i j k = T k j i) :
    (contractMode2 T v).IsSymm := by
  ext i k
  simp only [transpose_apply, contractMode2_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hT]

/-- Symmetry in the first two modes (`∀ i j k, T i j k = T j i k`) does not imply that
`contractMode2 T v` is symmetric: there exist `T : Fin 2 → Fin 2 → Fin 2 → ℤ` and `v : Fin 2 → ℤ`
with `T` symmetric in modes 1 and 2 such that `¬ (contractMode2 T v).IsSymm`. -/
theorem exists_symm12_contractMode2_not_isSymm :
    ∃ (T : Fin 2 → Fin 2 → Fin 2 → ℤ) (v : Fin 2 → ℤ),
      (∀ i j k, T i j k = T j i k) ∧ ¬ (contractMode2 T v).IsSymm := by
  refine ⟨fun i j k ↦ if i = 0 ∧ j = 0 ∧ k = 1 then 1 else 0,
    fun j ↦ if j = 0 then 1 else 0, ?_, ?_⟩
  · intro i j k
    by_cases h : i = 0 ∧ j = 0 ∧ k = 1
    · rcases h with ⟨rfl, rfl, rfl⟩; rfl
    · have h' : ¬ (j = 0 ∧ i = 0 ∧ k = 1) := by tauto
      simp only [h, h', ↓reduceIte]
  · intro hsymm
    have h01 := congrFun (congrFun hsymm.eq 1) 0
    simp at h01

/-- Contracting a three-way outer product `outer3 u w z` in its second mode against `v` over a
commutative semiring produces the dot-product-scaled outer product `(w ⬝ᵥ v) • vecMulVec u z`. -/
theorem contractMode2_outer3 {I J K R : Type*} [Fintype J] [CommSemiring R]
    (u : I → R) (w : J → R) (z : K → R) (v : J → R) :
    contractMode2 (outer3 u w z) v = (w ⬝ᵥ v) • vecMulVec u z := by
  ext i k
  simp only [contractMode2_apply, outer3_apply, Matrix.smul_apply, dotProduct, vecMulVec_apply,
    smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **Decoupled Khatri–Rao assembly of the contracted symmetric tensor**: over a commutative
semiring `R`, contracting `∑ r, Λ_e r • outer3 (Φ.col r) (Φ.col r) (Φ.col r)` in mode 2 against
`v` and vectorizing yields `(Φ.khatriRao Φ) *ᵥ (fun r ↦ Λ_e r * (Φ.col r ⬝ᵥ v))`. -/
theorem vec_contractMode2_sum_smul_outer3_self {n_p q R : Type*} [Fintype n_p] [Fintype q]
    [CommSemiring R] (Φ : Matrix n_p q R) (Λ_e : q → R) (v : n_p → R) :
    (contractMode2 (∑ r : q, Λ_e r • outer3 (Φ.col r) (Φ.col r) (Φ.col r)) v).vec =
      (Φ.khatriRao Φ) *ᵥ (fun r ↦ Λ_e r * (Φ.col r ⬝ᵥ v)) := by
  rw [contractMode2_finset_sum_left]
  have hterm : ∀ r : q,
      contractMode2 (Λ_e r • outer3 (Φ.col r) (Φ.col r) (Φ.col r)) v =
        (Λ_e r * (Φ.col r ⬝ᵥ v)) • vecMulVec (Φ.col r) (Φ.col r) := fun r ↦ by
    rw [contractMode2_smul_left, contractMode2_outer3, smul_smul]
  simp_rw [hterm]
  exact vec_sum_smul_vecMulVec_eq_khatriRao_mulVec Φ (fun r ↦ Λ_e r * (Φ.col r ⬝ᵥ v))

/-! ### 6. Symmetry row-elimination compression on `V = Q * X` -/

/-- Row-eliminated submatrix of `Q : Matrix (Fin n × Fin n) col R` retaining only the
`n * (n + 1) / 2` (`Matrix.card_upperTriIdx`) rows indexed by `Matrix.UpperTriIdx n`. -/
def upperTriRows {n : ℕ} {col R : Type*} (Q : Matrix (Fin n × Fin n) col R) :
    Matrix (UpperTriIdx n) col R :=
  Q.submatrix Subtype.val id

/-- Definitional expansion of `upperTriRows`. -/
theorem upperTriRows_def {n : ℕ} {col R : Type*} (Q : Matrix (Fin n × Fin n) col R) :
    upperTriRows Q = Q.submatrix Subtype.val id := by rfl

@[simp, grind =]
theorem upperTriRows_apply {n : ℕ} {col R : Type*}
    (Q : Matrix (Fin n × Fin n) col R) (idx : UpperTriIdx n) (c : col) :
    upperTriRows Q idx c = Q idx.1 c := by rfl

@[simp, grind =]
theorem upperTriRows_mulVec_apply {n : ℕ} {col R : Type*} [Fintype col] [Semiring R]
    (Q : Matrix (Fin n × Fin n) col R) (x : col → R) (idx : UpperTriIdx n) :
    (upperTriRows Q *ᵥ x) idx = (Q *ᵥ x) idx.1 := by rfl

/-- Eliminating duplicate rows before multiplying `Q * X` equals restricting `Q * X` to
`UpperTriIdx n`. -/
theorem upperTriRows_mul {n : ℕ} {col elem R : Type*} [Fintype col] [Semiring R]
    (Q : Matrix (Fin n × Fin n) col R) (X : Matrix col elem R) :
    upperTriRows Q * X = upperTriRows (Q * X) := by
  ext idx e
  simp only [Matrix.mul_apply, upperTriRows_apply]

/-- Symmetric matrix reconstruction from an upper-triangular column-major vector
`u : UpperTriIdx n → R`, setting entry `(i, j)` to `u ⟨(j, i), hij⟩` when `j ≤ i` and to
`u ⟨(i, j), _⟩` otherwise. -/
def unvecUpperTri {n : ℕ} {R : Type*} (u : UpperTriIdx n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    if hij : j ≤ i then
      u (⟨(j, i), hij⟩ : UpperTriIdx n)
    else
      u (⟨(i, j), le_of_not_ge hij⟩ : UpperTriIdx n)

/-- Definitional expansion of `unvecUpperTri`. -/
theorem unvecUpperTri_def {n : ℕ} {R : Type*} (u : UpperTriIdx n → R) :
    unvecUpperTri u = Matrix.of fun i j ↦
      if hij : j ≤ i then
        u (⟨(j, i), hij⟩ : UpperTriIdx n)
      else
        u (⟨(i, j), le_of_not_ge hij⟩ : UpperTriIdx n) := by rfl

@[simp, grind =]
theorem unvecUpperTri_apply {n : ℕ} {R : Type*}
    (u : UpperTriIdx n → R) (i j : Fin n) :
    unvecUpperTri u i j =
      if hij : j ≤ i then
        u (⟨(j, i), hij⟩ : UpperTriIdx n)
      else
        u (⟨(i, j), le_of_not_ge hij⟩ : UpperTriIdx n) := by rfl

/-- Every matrix reconstructed by `unvecUpperTri` is symmetric. -/
theorem unvecUpperTri_isSymm {n : ℕ} {R : Type*} (u : UpperTriIdx n → R) :
    (unvecUpperTri u).IsSymm := by
  ext i j
  simp only [transpose_apply, unvecUpperTri_apply]
  split_ifs with h₁ h₂
  · obtain rfl : i = j := le_antisymm h₁ h₂
    rfl
  · rfl
  · rfl
  · exact absurd (le_total i j) (by tauto)

/-- **Exact symmetric matrix recovery from row-eliminated `Q *ᵥ x`**: if `M` is symmetric and
`Q *ᵥ x = M.vec`, then reconstructing from the `n * (n + 1) / 2` entries of `upperTriRows Q *ᵥ x`
recovers `M` without loss of information. -/
theorem unvecUpperTri_upperTriRows_mulVec {n : ℕ} {col R : Type*} [Fintype col] [Semiring R]
    {Q : Matrix (Fin n × Fin n) col R} {x : col → R} {M : Matrix (Fin n) (Fin n) R}
    (hM : M.IsSymm) (hQx : Q *ᵥ x = M.vec) :
    unvecUpperTri (upperTriRows Q *ᵥ x) = M := by
  have hval : ∀ ji : Fin n × Fin n, (Q *ᵥ x) ji = M ji.2 ji.1 := fun ji ↦ by
    simpa only [vec] using congrFun hQx ji
  ext i j
  simp only [unvecUpperTri_apply]
  split_ifs with hij
  · rw [upperTriRows_mulVec_apply, hval (j, i)]
  · rw [upperTriRows_mulVec_apply, hval (i, j), hM.apply j i]

/-- **Columnwise symmetric matrix recovery from row-eliminated `upperTriRows Q * X`**: if `M` is
symmetric and column `e` of `Q * X` equals `M.vec`, then applying `unvecUpperTri` to column `e` of
`upperTriRows Q * X` recovers `M`. -/
theorem unvecUpperTri_col_upperTriRows_mul {n : ℕ} {col elem R : Type*}
    [Fintype col] [Semiring R]
    {Q : Matrix (Fin n × Fin n) col R} {X : Matrix col elem R}
    {M : Matrix (Fin n) (Fin n) R} {e : elem}
    (hM : M.IsSymm) (hQXe : (Q * X).col e = M.vec) :
    unvecUpperTri ((upperTriRows Q * X).col e) = M := by
  have hmul : Q *ᵥ X.col e = M.vec := by
    rw [← hQXe]
    ext ji
    simp only [mulVec, dotProduct, col_apply, Matrix.mul_apply]
  have hcol : (upperTriRows Q * X).col e = upperTriRows Q *ᵥ X.col e := by
    ext idx
    simp only [col_apply, Matrix.mul_apply, mulVec, dotProduct]
  rw [hcol]
  exact unvecUpperTri_upperTriRows_mulVec hM hmul

/-- **Family-wise symmetric matrix recovery from `upperTriRows Q * X`**: when `Q * X` stacks the
vectorizations of a family of symmetric matrices `M : elem → Matrix (Fin n) (Fin n) R`, every `M e`
is recovered from `(upperTriRows Q * X).col e` via `unvecUpperTri`. -/
theorem unvecUpperTri_col_upperTriRows_mul_of_eq_colStack {n : ℕ} {col elem R : Type*}
    [Fintype col] [Semiring R]
    {Q : Matrix (Fin n × Fin n) col R} {X : Matrix col elem R}
    {M : elem → Matrix (Fin n) (Fin n) R}
    (hM : ∀ e, (M e).IsSymm) (hQX : Q * X = colStack fun e ↦ (M e).vec) (e : elem) :
    unvecUpperTri ((upperTriRows Q * X).col e) = M e := by
  apply unvecUpperTri_col_upperTriRows_mul (hM e)
  rw [hQX, col_colStack]

attribute [nolint defsWithUnderscore]
  vec3 vec3LinearEquiv khatriRao3 outer3 matVecOuter colStack blockRow vecKroneckerMat
  contractMode1 contractMode2 upperTriRows unvecUpperTri

end Papers.arxiv_2204_03893

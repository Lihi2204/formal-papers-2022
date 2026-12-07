module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Hart, Bart van Bloemen Waanders,
   "Hyper-differential sensitivity analysis with respect to model discrepancy: Optimal solution
   updating", arXiv:2210.09044 (v3), https://arxiv.org/abs/2210.09044v3, DOI:
   https://doi.org/10.1016/j.cma.2023.116082. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Discrepancy Operator Parameterization and Kronecker Block Algebra

This module formalizes the finite-dimensional discretization, Riesz-representation parameterization
of affine model discrepancy operators via the canonical Gram mass matrix `Matrix.gram ℝ ψ`,
Kronecker vector/row/column block helpers, and full row-rank surjectivity of the stacked
discrepancy observation matrix from Sections 3 and 4.2 of `arXiv:2210.09044v3`.

## Main declarations

* `Papers.arxiv_2210_09044.ParamIdx`: block parameter index `ιm ⊕ (ιm × ιn)` of size
  `m * (n + 1)`.
* `Papers.arxiv_2210_09044.riesz_affine_discrepancy`: coordinate Riesz parameterization of
  affine functionals on `Z_h = Submodule.span ℝ (Set.range ψ)` using `Matrix.gram ℝ ψ`.
* `Papers.arxiv_2210_09044.kronRowVec` and `Papers.arxiv_2210_09044.kronColVec`: block
  Kronecker factors `A ⊗ vᵀ` and `A ⊗ v`, with exact bridge lemmas to `Matrix.kronecker`.
* `Papers.arxiv_2210_09044.discrepancyMatrix` and `Papers.arxiv_2210_09044.discrepancyEval`:
  the operator parameterization `δ(z, θ) = (I_m, I_m ⊗ zᵀ M_z) θ`.
* `Papers.arxiv_2210_09044.obsMatrix`, `Papers.arxiv_2210_09044.obsMatrix_mulVec_surjective`,
  and `Papers.arxiv_2210_09044.infinite_obsMatrix_mulVec_eq`: stacked observation matrix `A`
  and its surjectivity and infinite-fiber property under linear independence of `{z_ℓ}`.

## Source correspondence

* `main.tex` (`arXiv:2210.09044v3`): Section 3 and Section 4.2 (`\label{eqn:Aell}`,
  Assumption 1, range of `A`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_09044

open Matrix
open scoped Kronecker InnerProductSpace

/-- Index type `ιm ⊕ (ιm × ιn)` for the discrepancy parameter vector `θ = (θ₀, θ₁, …, θₘ)` of
length `m * (n + 1)`. -/
abbrev ParamIdx (ιm ιn : Type*) := ιm ⊕ (ιm × ιn)

/-- Cardinality of `ParamIdx ιm ιn` equals `card ιm * (card ιn + 1)`. -/
theorem card_paramIdx (ιm ιn : Type*) [Fintype ιm] [Fintype ιn] :
    Fintype.card (ParamIdx ιm ιn) = Fintype.card ιm * (Fintype.card ιn + 1) := by
  simp only [ParamIdx, Fintype.card_sum, Fintype.card_prod]
  ring

section GramAndRiesz

/-- A coordinate vector `z : ιn → ℝ` represents `∑ j, z j • ψ j` in `Z_h = span ℝ (range ψ)`,
and its Riesz inner-product vector against `{ψ_j}` equals `Matrix.gram ℝ ψ *ᵥ z`. -/
theorem inner_basis_sum_smul_eq_gram_mulVec {Z : Type*} [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] {ιn : Type*} [Fintype ιn] (ψ : ιn → Z) (z : ιn → ℝ) (j : ιn) :
    ⟪∑ k, z k • ψ k, ψ j⟫_ℝ = (Matrix.gram ℝ ψ *ᵥ z) j := by
  simp only [sum_inner, inner_smul_left, mulVec, dotProduct, Matrix.gram_apply,
    RCLike.conj_to_real]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [real_inner_comm]
  ring

end GramAndRiesz

section KroneckerVectorBlocks

variable {ιm ιn ιp : Type*}

/-- Block Kronecker product `A ⊗ vᵀ : Matrix ιm (ιm × ιn) ℝ`, with entry `(i, (i', j))`
equal to `A i i' * v j`. -/
def kronRowVec (A : Matrix ιm ιm ℝ) (v : ιn → ℝ) : Matrix ιm (ιm × ιn) ℝ :=
  Matrix.of fun i jk ↦ A i jk.1 * v jk.2

theorem kronRowVec_def (A : Matrix ιm ιm ℝ) (v : ιn → ℝ) :
    kronRowVec A v = Matrix.of fun i jk ↦ A i jk.1 * v jk.2 :=
  rfl

@[simp]
theorem kronRowVec_apply (A : Matrix ιm ιm ℝ) (v : ιn → ℝ) (i : ιm) (jk : ιm × ιn) :
    kronRowVec A v i jk = A i jk.1 * v jk.2 :=
  rfl

/-- Block Kronecker product `A ⊗ v : Matrix (ιm × ιn) ιm ℝ`, with entry `((i, j), k)`
equal to `A i k * v j`. -/
def kronColVec (A : Matrix ιm ιm ℝ) (v : ιn → ℝ) : Matrix (ιm × ιn) ιm ℝ :=
  Matrix.of fun ij k ↦ A ij.1 k * v ij.2

theorem kronColVec_def (A : Matrix ιm ιm ℝ) (v : ιn → ℝ) :
    kronColVec A v = Matrix.of fun ij k ↦ A ij.1 k * v ij.2 :=
  rfl

@[simp]
theorem kronColVec_apply (A : Matrix ιm ιm ℝ) (v : ιn → ℝ) (ij : ιm × ιn) (k : ιm) :
    kronColVec A v ij k = A ij.1 k * v ij.2 :=
  rfl

/-- Equivalence between `kronRowVec A v` and `A ⊗ₖ replicateRow Unit v`. -/
theorem kronRowVec_eq_kronecker (A : Matrix ιm ιm ℝ) (v : ιn → ℝ) :
    kronRowVec A v = (A ⊗ₖ Matrix.replicateRow Unit v).submatrix
      (Equiv.prodPUnit ιm).symm id := by
  ext i ⟨i', j⟩
  simp

/-- Equivalence between `kronColVec A v` and `A ⊗ₖ replicateCol Unit v`. -/
theorem kronColVec_eq_kronecker (A : Matrix ιm ιm ℝ) (v : ιn → ℝ) :
    kronColVec A v = (A ⊗ₖ Matrix.replicateCol Unit v).submatrix
      id (Equiv.prodPUnit ιm).symm := by
  ext ⟨i, j⟩ k
  simp

@[simp]
theorem transpose_kronRowVec (A : Matrix ιm ιm ℝ) (v : ιn → ℝ) :
    (kronRowVec A v)ᵀ = kronColVec Aᵀ v := by
  ext ⟨i, j⟩ k
  simp

@[simp]
theorem transpose_kronColVec (A : Matrix ιm ιm ℝ) (v : ιn → ℝ) :
    (kronColVec A v)ᵀ = kronRowVec Aᵀ v := by
  ext i ⟨j, k⟩
  simp

@[simp]
theorem kronRowVec_zero (A : Matrix ιm ιm ℝ) : kronRowVec A (0 : ιn → ℝ) = 0 := by
  ext i ⟨j, k⟩; simp

@[simp]
theorem kronColVec_zero (A : Matrix ιm ιm ℝ) : kronColVec A (0 : ιn → ℝ) = 0 := by
  ext ⟨i, j⟩ k; simp

/-- Scalar homogeneity of `kronRowVec` in the vector argument. -/
theorem kronRowVec_smul (A : Matrix ιm ιm ℝ) (c : ℝ) (v : ιn → ℝ) :
    kronRowVec A (c • v) = c • kronRowVec A v := by
  ext i ⟨j, k⟩; simp [mul_left_comm]

/-- Scalar homogeneity of `kronColVec` in the vector argument. -/
theorem kronColVec_smul (A : Matrix ιm ιm ℝ) (c : ℝ) (v : ιn → ℝ) :
    kronColVec A (c • v) = c • kronColVec A v := by
  ext ⟨i, j⟩ k; simp [mul_left_comm]

/-- Additivity of `kronRowVec` in the vector argument. -/
theorem kronRowVec_add (A : Matrix ιm ιm ℝ) (u v : ιn → ℝ) :
    kronRowVec A (u + v) = kronRowVec A u + kronRowVec A v := by
  ext i ⟨j, k⟩; simp [mul_add]

/-- Additivity of `kronColVec` in the vector argument. -/
theorem kronColVec_add (A : Matrix ιm ιm ℝ) (u v : ιn → ℝ) :
    kronColVec A (u + v) = kronColVec A u + kronColVec A v := by
  ext ⟨i, j⟩ k; simp [mul_add]

/-- Subtraction linearity of `kronRowVec` in the vector argument. -/
theorem kronRowVec_sub (A : Matrix ιm ιm ℝ) (u v : ιn → ℝ) :
    kronRowVec A (u - v) = kronRowVec A u - kronRowVec A v := by
  ext i ⟨j, k⟩; simp [mul_sub]

/-- Subtraction linearity of `kronColVec` in the vector argument. -/
theorem kronColVec_sub (A : Matrix ιm ιm ℝ) (u v : ιn → ℝ) :
    kronColVec A (u - v) = kronColVec A u - kronColVec A v := by
  ext ⟨i, j⟩ k; simp [mul_sub]

/-- Left matrix multiplication commutes into the matrix factor of `kronRowVec`. -/
theorem mul_kronRowVec [Fintype ιm] (A B : Matrix ιm ιm ℝ) (v : ιn → ℝ) :
    A * kronRowVec B v = kronRowVec (A * B) v := by
  ext i ⟨j, k⟩
  simp [Matrix.mul_apply, Finset.sum_mul, mul_assoc]

/-- Right matrix multiplication commutes into the matrix factor of `kronColVec`. -/
theorem kronColVec_mul [Fintype ιm] (A B : Matrix ιm ιm ℝ) (v : ιn → ℝ) :
    kronColVec A v * B = kronColVec (A * B) v := by
  ext ⟨i, j⟩ k
  simp [Matrix.mul_apply, Finset.sum_mul, mul_right_comm]

/-- Outer Kronecker product `(A ⊗ u) (B ⊗ vᵀ) = (A B) ⊗ (u vᵀ)`. -/
theorem kronColVec_mul_kronRowVec [Fintype ιm]
    (A B : Matrix ιm ιm ℝ) (u v : ιn → ℝ) :
    kronColVec A u * kronRowVec B v = (A * B) ⊗ₖ Matrix.vecMulVec u v := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [Matrix.mul_apply, kronColVec_apply, kronRowVec_apply, Matrix.kroneckerMap_apply,
    Matrix.vecMulVec_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  ring

/-- Inner Kronecker contraction `(A ⊗ uᵀ) (B ⊗ v) = (u ⬝ᵥ v) • (A B)`. -/
theorem kronRowVec_mul_kronColVec [Fintype ιm] [Fintype ιn]
    (A B : Matrix ιm ιm ℝ) (u v : ιn → ℝ) :
    kronRowVec A u * kronColVec B v = (u ⬝ᵥ v) • (A * B) := by
  ext i k
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kronRowVec_apply, kronColVec_apply,
    Matrix.smul_apply, smul_eq_mul, dotProduct]
  calc
    ∑ x : ιm, ∑ y : ιn, A i x * u y * (B x k * v y)
        = ∑ x : ιm, (A i x * B x k) * ∑ y : ιn, u y * v y := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          ring
    _ = (∑ y : ιn, u y * v y) * ∑ x : ιm, A i x * B x k := by
          rw [← Finset.sum_mul, mul_comm]

/-- Mixed product `(A ⊗ uᵀ) (B ⊗ C) = (A B) ⊗ (Cᵀ u)ᵀ`. -/
theorem kronRowVec_mul_kronecker [Fintype ιm] [Fintype ιn]
    (A B : Matrix ιm ιm ℝ) (C : Matrix ιn ιp ℝ) (u : ιn → ℝ) :
    kronRowVec A u * (B ⊗ₖ C) = kronRowVec (A * B) (Cᵀ *ᵥ u) := by
  ext i ⟨k, l⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kronRowVec_apply, Matrix.kroneckerMap_apply,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  calc
    ∑ x : ιm, ∑ y : ιn, A i x * u y * (B x k * C y l)
        = ∑ x : ιm, (A i x * B x k) * ∑ y : ιn, C y l * u y := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          ring
    _ = (∑ x : ιm, A i x * B x k) * ∑ y : ιn, C y l * u y := by
          rw [← Finset.sum_mul]

/-- Mixed product `(B ⊗ C) (A ⊗ u) = (B A) ⊗ (C u)`. -/
theorem kronecker_mul_kronColVec [Fintype ιm] [Fintype ιn]
    (B A : Matrix ιm ιm ℝ) (C : Matrix ιp ιn ℝ) (u : ιn → ℝ) :
    (B ⊗ₖ C) * kronColVec A u = kronColVec (B * A) (C *ᵥ u) := by
  ext ⟨k, l⟩ i
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, kronColVec_apply,
    Matrix.mulVec, dotProduct]
  calc
    ∑ x : ιm, ∑ y : ιn, B k x * C l y * (A x i * u y)
        = ∑ x : ιm, (B k x * A x i) * ∑ y : ιn, C l y * u y := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          ring
    _ = (∑ x : ιm, B k x * A x i) * ∑ y : ιn, C l y * u y := by
          rw [← Finset.sum_mul]

/-- Action of `kronRowVec A u` on a pure tensor `x ⊗ y` yields `(u ⬝ᵥ y) • (A *ᵥ x)`. -/
theorem kronRowVec_mulVec_tensor [Fintype ιm] [Fintype ιn]
    (A : Matrix ιm ιm ℝ) (u : ιn → ℝ) (x : ιm → ℝ) (y : ιn → ℝ) :
    kronRowVec A u *ᵥ (fun ij : ιm × ιn ↦ x ij.1 * y ij.2) = (u ⬝ᵥ y) • (A *ᵥ x) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kronRowVec_apply, Pi.smul_apply,
    smul_eq_mul]
  calc
    ∑ i' : ιm, ∑ j : ιn, A i i' * u j * (x i' * y j)
        = ∑ i' : ιm, (A i i' * x i') * ∑ j : ιn, u j * y j := by
          refine Finset.sum_congr rfl fun i' _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
    _ = (∑ j : ιn, u j * y j) * ∑ i' : ιm, A i i' * x i' := by
          rw [← Finset.sum_mul, mul_comm]

/-- Action of `kronColVec A u` on `x` yields the pure tensor `(A *ᵥ x) ⊗ u`. -/
theorem kronColVec_mulVec [Fintype ιm]
    (A : Matrix ιm ιm ℝ) (u : ιn → ℝ) (x : ιm → ℝ) :
    kronColVec A u *ᵥ x = fun ij : ιm × ιn ↦ (A *ᵥ x) ij.1 * u ij.2 := by
  ext ⟨i, j⟩
  simp [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_right_comm]

/-- The block Kronecker product `(1 : Matrix ιm ιm ℝ) ⊗ vᵀ` matches `kronRowVec 1 (M_z *ᵥ z)`
when `M_z` is symmetric. -/
theorem kronRowVec_one_eq_kronecker_vecMul [DecidableEq ιm] [Fintype ιn]
    {M_z : Matrix ιn ιn ℝ} (hMz : M_z.IsSymm) (z : ιn → ℝ) :
    kronRowVec (1 : Matrix ιm ιm ℝ) (M_z *ᵥ z) =
      ((1 : Matrix ιm ιm ℝ) ⊗ₖ Matrix.replicateRow Unit (z ᵥ* M_z)).submatrix
        (Equiv.prodPUnit ιm).symm id := by
  ext i ⟨j, k⟩
  simp only [kronRowVec_apply, Matrix.submatrix_apply, Equiv.prodPUnit_symm_apply, id_eq,
    Matrix.kroneckerMap_apply, Matrix.replicateRow_apply, Matrix.mulVec, Matrix.vecMul,
    dotProduct]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [hMz.apply k r, mul_comm]

end KroneckerVectorBlocks

section DiscrepancyMatrix

variable {ιm ιn ιN : Type*}

/-- The discrepancy Jacobian / parameterization matrix `δ_θ(z) = (I_m, I_m ⊗ (M_z z)ᵀ)`
mapping `θ : ParamIdx ιm ιn → ℝ` to `ιm → ℝ`. -/
noncomputable def discrepancyMatrix (ιm : Type*) [Fintype ιn]
    (M_z : Matrix ιn ιn ℝ) (z : ιn → ℝ) : Matrix ιm (ParamIdx ιm ιn) ℝ := by
  classical
  exact Matrix.of fun i ↦ Sum.elim (fun k ↦ if i = k then 1 else 0)
    (fun jk ↦ (if i = jk.1 then 1 else 0) * (M_z *ᵥ z) jk.2)

theorem discrepancyMatrix_def (ιm : Type*) [Fintype ιn]
    (M_z : Matrix ιn ιn ℝ) (z : ιn → ℝ) :
    discrepancyMatrix ιm M_z z = by
      classical
      exact Matrix.of fun i ↦ Sum.elim (fun k ↦ if i = k then 1 else 0)
        (fun jk ↦ (if i = jk.1 then 1 else 0) * (M_z *ᵥ z) jk.2) :=
  rfl

@[simp]
theorem discrepancyMatrix_inl [DecidableEq ιm] [Fintype ιn]
    (M_z : Matrix ιn ιn ℝ) (z : ιn → ℝ) (i k : ιm) :
    discrepancyMatrix ιm M_z z i (Sum.inl k) = if i = k then 1 else 0 := by
  classical
  simp only [discrepancyMatrix, Matrix.of_apply, Sum.elim_inl]
  split_ifs <;> rfl

@[simp]
theorem discrepancyMatrix_inr [DecidableEq ιm] [Fintype ιn]
    (M_z : Matrix ιn ιn ℝ) (z : ιn → ℝ) (i : ιm) (jk : ιm × ιn) :
    discrepancyMatrix ιm M_z z i (Sum.inr jk) = (if i = jk.1 then 1 else 0) * (M_z *ᵥ z) jk.2 := by
  classical
  simp only [discrepancyMatrix, Matrix.of_apply, Sum.elim_inr]
  split_ifs <;> rfl

/-- Evaluation of the parameterized model discrepancy operator
`δ(z, θ) = discrepancyMatrix ιm M_z z *ᵥ θ`. -/
noncomputable def discrepancyEval [Fintype ιm] [Fintype ιn]
    (M_z : Matrix ιn ιn ℝ) (z : ιn → ℝ) (θ : ParamIdx ιm ιn → ℝ) : ιm → ℝ :=
  discrepancyMatrix ιm M_z z *ᵥ θ

theorem discrepancyEval_def [Fintype ιm] [Fintype ιn]
    (M_z : Matrix ιn ιn ℝ) (z : ιn → ℝ) (θ : ParamIdx ιm ιn → ℝ) :
    discrepancyEval M_z z θ = discrepancyMatrix ιm M_z z *ᵥ θ :=
  rfl

@[simp]
theorem discrepancyEval_apply [Fintype ιm] [Fintype ιn]
    (M_z : Matrix ιn ιn ℝ) (z : ιn → ℝ) (θ : ParamIdx ιm ιn → ℝ) (i : ιm) :
    discrepancyEval M_z z θ i =
      θ (Sum.inl i) + ∑ j : ιn, (M_z *ᵥ z) j * θ (Sum.inr (i, j)) := by
  classical
  simp only [discrepancyEval, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    discrepancyMatrix_inl, discrepancyMatrix_inr, Fintype.sum_prod_type]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_comm]
  simp

@[simp]
theorem discrepancyEval_zero_right [Fintype ιm] [Fintype ιn]
    (M_z : Matrix ιn ιn ℝ) (z : ιn → ℝ) :
    discrepancyEval (ιm := ιm) M_z z 0 = 0 := by
  ext i; simp

/-- Additivity of `discrepancyEval` in the parameter vector `θ`. -/
theorem discrepancyEval_add_right [Fintype ιm] [Fintype ιn]
    (M_z : Matrix ιn ιn ℝ) (z : ιn → ℝ) (θ₁ θ₂ : ParamIdx ιm ιn → ℝ) :
    discrepancyEval M_z z (θ₁ + θ₂) =
      discrepancyEval M_z z θ₁ + discrepancyEval M_z z θ₂ := by
  ext i; simp [add_add_add_comm, Finset.sum_add_distrib, mul_add]

/-- Scalar homogeneity of `discrepancyEval` in the parameter vector `θ`. -/
theorem discrepancyEval_smul_right [Fintype ιm] [Fintype ιn]
    (M_z : Matrix ιn ιn ℝ) (z : ιn → ℝ) (c : ℝ) (θ : ParamIdx ιm ιn → ℝ) :
    discrepancyEval M_z z (c • θ) = c • discrepancyEval M_z z θ := by
  ext i; simp [Finset.mul_sum, mul_add, mul_left_comm]

/-- Finite-sum linearity of `discrepancyEval` in the parameter vector `θ`. -/
theorem discrepancyEval_sum_right {κ : Type*} [Fintype ιm] [Fintype ιn]
    (M_z : Matrix ιn ιn ℝ) (z : ιn → ℝ) (s : Finset κ) (θ : κ → ParamIdx ιm ιn → ℝ) :
    discrepancyEval M_z z (∑ k ∈ s, θ k) = ∑ k ∈ s, discrepancyEval M_z z (θ k) := by
  ext i
  simp only [discrepancyEval_apply, Finset.sum_apply, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]

/-- **Coordinate Riesz parameterization theorem**: for any linearly independent family
`ψ : ιn → Z` in a real inner product space `Z`, intercepts `c : ιm → ℝ`, and continuous linear
functionals `ℓ : ιm → StrongDual ℝ (Submodule.span ℝ (Set.range ψ))` on the spanned subspace,
there exists a unique parameter vector `θ : ParamIdx ιm ιn → ℝ` such that every coordinate
combination `zVec = ∑ j, zCoord j • ψ j` satisfies
`c i + ℓ i zVec = discrepancyEval (Matrix.gram ℝ ψ) zCoord θ i`. -/
theorem riesz_affine_discrepancy {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [Fintype ιm] [Fintype ιn]
    (ψ : ιn → Z) (hψ : LinearIndependent ℝ ψ)
    (c : ιm → ℝ) (ℓ : ιm → StrongDual ℝ (Submodule.span ℝ (Set.range ψ))) :
    ∃! θ : ParamIdx ιm ιn → ℝ,
      ∀ (i : ιm) (zCoord : ιn → ℝ),
        let zVec : Submodule.span ℝ (Set.range ψ) :=
          ⟨∑ j, zCoord j • ψ j, Submodule.sum_mem _ fun j _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)⟩
        c i + ℓ i zVec = discrepancyEval (Matrix.gram ℝ ψ) zCoord θ i := by
  classical
  let Zh := Submodule.span ℝ (Set.range ψ)
  have hM : (Matrix.gram ℝ ψ).PosDef := Matrix.posDef_gram_of_linearIndependent hψ
  have hSymm : (Matrix.gram ℝ ψ).IsSymm := (Matrix.isHermitian_gram (𝕜 := ℝ) ψ).isSymm
  let b : ιn → Zh := fun j ↦ ⟨ψ j, Submodule.subset_span ⟨j, rfl⟩⟩
  let a : ιm → ιn → ℝ := fun i ↦
    (Matrix.gram ℝ ψ)⁻¹ *ᵥ (fun j ↦ ℓ i (b j))
  let θ₀ : ParamIdx ιm ιn → ℝ := Sum.elim c fun ij ↦ a ij.1 ij.2
  refine ⟨θ₀, ?_, ?_⟩
  · intro i zCoord zVec
    simp only [discrepancyEval_apply, θ₀, Sum.elim_inl, Sum.elim_inr]
    congr 1
    have hz : zVec = ∑ j, zCoord j • b j := by
      ext
      simp [zVec, b]
    rw [hz, map_sum]
    simp_rw [map_smul, smul_eq_mul]
    have ha : ∀ j, ℓ i (b j) = (Matrix.gram ℝ ψ *ᵥ a i) j := fun j ↦ by
      have : Matrix.gram ℝ ψ *ᵥ ((Matrix.gram ℝ ψ)⁻¹ *ᵥ fun k ↦ ℓ i (b k)) = fun k ↦ ℓ i (b k) := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM.det_pos.ne'.isUnit,
          Matrix.one_mulVec]
      exact (congrFun this j).symm
    calc
      ∑ j : ιn, zCoord j * ℓ i (b j)
          = zCoord ⬝ᵥ (Matrix.gram ℝ ψ *ᵥ a i) := by
            simp only [dotProduct]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [ha j]
      _ = (Matrix.gram ℝ ψ *ᵥ zCoord) ⬝ᵥ a i := by
            simp only [dotProduct, Matrix.mulVec]
            calc
              ∑ j : ιn, zCoord j * ∑ k : ιn, Matrix.gram ℝ ψ j k * a i k
                  = ∑ j : ιn, ∑ k : ιn, Matrix.gram ℝ ψ k j * zCoord j * a i k := by
                    refine Finset.sum_congr rfl fun j _ ↦ ?_
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun k _ ↦ ?_
                    rw [hSymm.apply k j]
                    ring
              _ = ∑ k : ιn, (∑ j : ιn, Matrix.gram ℝ ψ k j * zCoord j) * a i k := by
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun k _ ↦ ?_
                    rw [Finset.sum_mul]
      _ = ∑ j : ιn, (Matrix.gram ℝ ψ *ᵥ zCoord) j * a i j := rfl
  · intro θ' hθ'
    ext p
    rcases p with i | ⟨i, j⟩
    · have h0 := hθ' i 0
      simp only [discrepancyEval_apply, Pi.zero_apply, zero_smul, Finset.sum_const_zero,
        Matrix.mulVec_zero, zero_mul, add_zero] at h0
      have hℓ0 : ℓ i ⟨0, Submodule.zero_mem _⟩ = 0 := map_zero (ℓ i)
      rw [hℓ0, add_zero] at h0
      exact h0.symm
    · have h0 := hθ' i 0
      simp only [discrepancyEval_apply, Pi.zero_apply, zero_smul, Finset.sum_const_zero,
        Matrix.mulVec_zero, zero_mul, add_zero] at h0
      have hℓ0 : ℓ i ⟨0, Submodule.zero_mem _⟩ = 0 := map_zero (ℓ i)
      rw [hℓ0, add_zero] at h0
      have hbasis : ∀ k, (Matrix.gram ℝ ψ *ᵥ fun r ↦ θ' (Sum.inr (i, r))) k = ℓ i (b k) := by
        intro k
        have hk := hθ' i (Pi.single k 1)
        simp only [discrepancyEval_apply, ← h0, add_right_inj] at hk
        have hvec : ℓ i ⟨∑ j : ιn, (Pi.single k (1 : ℝ) : ιn → ℝ) j • ψ j,
            Submodule.sum_mem _ fun j _ ↦
              Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)⟩ = ℓ i (b k) :=
          congrArg (ℓ i) (Subtype.ext (by simp [b]))
        rw [hvec] at hk
        rw [hk]
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← hSymm.apply k r]
        simp [Pi.single_apply]
      have hmul : (fun r ↦ θ' (Sum.inr (i, r))) = a i := by
        have h1 : Matrix.gram ℝ ψ *ᵥ (fun r ↦ θ' (Sum.inr (i, r))) = fun k ↦ ℓ i (b k) :=
          funext hbasis
        calc
          (fun r ↦ θ' (Sum.inr (i, r)))
              = (1 : Matrix ιn ιn ℝ) *ᵥ (fun r ↦ θ' (Sum.inr (i, r))) :=
                (Matrix.one_mulVec _).symm
          _ = ((Matrix.gram ℝ ψ)⁻¹ * Matrix.gram ℝ ψ) *ᵥ (fun r ↦ θ' (Sum.inr (i, r))) := by
                rw [Matrix.nonsing_inv_mul _ hM.det_pos.ne'.isUnit]
          _ = (Matrix.gram ℝ ψ)⁻¹ *ᵥ (Matrix.gram ℝ ψ *ᵥ (fun r ↦ θ' (Sum.inr (i, r)))) :=
                (Matrix.mulVec_mulVec _ _ _).symm
          _ = a i := by rw [h1]
      exact congrFun hmul j

end DiscrepancyMatrix

section ObservationMatrix

variable {ιm ιn ιN : Type*}

/-- The stacked observation matrix `A : Matrix (ιN × ιm) (ParamIdx ιm ιn) ℝ`, obtained by
vertically concatenating the discrepancy evaluation blocks
`A_ℓ = discrepancyMatrix ιm M_z (zData ℓ)` for `ℓ ∈ ιN`. -/
noncomputable def obsMatrix (ιm : Type*) [Fintype ιn]
    (M_z : Matrix ιn ιn ℝ) (zData : ιN → ιn → ℝ) :
    Matrix (ιN × ιm) (ParamIdx ιm ιn) ℝ :=
  Matrix.of fun li ↦ discrepancyMatrix ιm M_z (zData li.1) li.2

theorem obsMatrix_def (ιm : Type*) [Fintype ιn]
    (M_z : Matrix ιn ιn ℝ) (zData : ιN → ιn → ℝ) :
    obsMatrix ιm M_z zData = Matrix.of fun li ↦ discrepancyMatrix ιm M_z (zData li.1) li.2 :=
  rfl

@[simp]
theorem obsMatrix_inl [DecidableEq ιm] [Fintype ιn]
    (M_z : Matrix ιn ιn ℝ) (zData : ιN → ιn → ℝ) (l : ιN) (i k : ιm) :
    obsMatrix ιm M_z zData (l, i) (Sum.inl k) = if i = k then 1 else 0 := by
  simp [obsMatrix]

@[simp]
theorem obsMatrix_inr [DecidableEq ιm] [Fintype ιn]
    (M_z : Matrix ιn ιn ℝ) (zData : ιN → ιn → ℝ) (l : ιN) (i : ιm) (jk : ιm × ιn) :
    obsMatrix ιm M_z zData (l, i) (Sum.inr jk) =
      (if i = jk.1 then 1 else 0) * (M_z *ᵥ zData l) jk.2 := by
  simp [obsMatrix]

/-- Applying `obsMatrix ιm M_z zData` to `θ` evaluates `discrepancyEval M_z (zData l) θ` at
every data point `l`. -/
@[simp]
theorem obsMatrix_mulVec_apply [Fintype ιm] [Fintype ιn]
    (M_z : Matrix ιn ιn ℝ) (zData : ιN → ιn → ℝ) (θ : ParamIdx ιm ιn → ℝ) (l : ιN) (i : ιm) :
    (obsMatrix ιm M_z zData *ᵥ θ) (l, i) = discrepancyEval M_z (zData l) θ i := by
  classical
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
    discrepancyEval_apply, obsMatrix]

/-- Under Assumption 1 (linear independence of `{z_ℓ}`) and positive definiteness of `M_z`, the
set `{M_z *ᵥ z_ℓ}` is linearly independent in `ιn → ℝ`, so the linear map
`v ↦ (ℓ ↦ (M_z *ᵥ z_ℓ) ⬝ᵥ v)` is surjective. -/
private theorem surjective_dotProduct_massMatrix_zData
    [Fintype ιn] [Finite ιN] {M_z : Matrix ιn ιn ℝ} (hMz : M_z.PosDef)
    {zData : ιN → ιn → ℝ} (hz : LinearIndependent ℝ zData) :
    Function.Surjective (fun v : ιn → ℝ ↦ fun l : ιN ↦ (M_z *ᵥ zData l) ⬝ᵥ v) := by
  classical
  have := Fintype.ofFinite ιN
  let L : (ιn → ℝ) →ₗ[ℝ] (ιN → ℝ) :=
    { toFun := fun v l ↦ (M_z *ᵥ zData l) ⬝ᵥ v
      map_add' := fun u v ↦ by ext l; simp [dotProduct_add]
      map_smul' := fun c v ↦ by ext l; simp [dotProduct_smul] }
  change Function.Surjective L
  rw [← LinearMap.range_eq_top]
  by_contra hne
  obtain ⟨q, hcompl⟩ := Submodule.exists_isCompl (LinearMap.range L)
  have hq_ne : q ≠ ⊥ := by
    intro hq
    apply hne
    have htop := hcompl.sup_eq_top
    rwa [hq, sup_bot_eq] at htop
  obtain ⟨y, hyq, hy0⟩ := (Submodule.ne_bot_iff q).mp hq_ne
  have hy_coord : ∃ l₀ : ιN, y l₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hy0 (funext hall)
  obtain ⟨l₀, hl₀⟩ := hy_coord
  let f : (ιN → ℝ) →ₗ[ℝ] ℝ :=
    (LinearMap.proj l₀).comp
      (q.subtype.comp (Submodule.projectionOnto q (LinearMap.range L) hcompl.symm))
  have hf_range : ∀ v : ιn → ℝ, f (L v) = 0 := by
    intro v
    have hmem : L v ∈ LinearMap.range L := ⟨v, rfl⟩
    simp [f, Submodule.projectionOnto_apply_of_mem_right hcompl.symm hmem]
  have hfy : f y ≠ 0 := by
    simp [f, Submodule.projectionOnto_apply_of_mem_left hcompl.symm hyq, hl₀]
  let c : ιN → ℝ := fun l ↦ f (Pi.single l 1)
  have hcz : ∑ l, c l • zData l = 0 := by
    have hv_zero : ∀ v : ιn → ℝ, (∑ l : ιN, c l • (M_z *ᵥ zData l)) ⬝ᵥ v = 0 := by
      intro v
      have hLv : f (L v) = 0 := hf_range v
      have hLv_expand : L v = ∑ l : ιN, (L v l) • Pi.single l (1 : ℝ) := by
        ext l'; simp [Pi.single_apply]
      have hfl : f (L v) = ∑ l : ιN, c l * ((M_z *ᵥ zData l) ⬝ᵥ v) := by
        conv_lhs => rw [hLv_expand, map_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [map_smul, smul_eq_mul, mul_comm]; rfl
      rw [hfl] at hLv
      calc
        (∑ l : ιN, c l • (M_z *ᵥ zData l)) ⬝ᵥ v
            = ∑ j : ιn, (∑ l : ιN, c l * (M_z *ᵥ zData l) j) * v j := by
              simp [dotProduct, Finset.sum_apply]
        _ = ∑ l : ιN, c l * ∑ j : ιn, (M_z *ᵥ zData l) j * v j := by
              simp_rw [Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = 0 := hLv
    have hMsum : M_z *ᵥ (∑ l : ιN, c l • zData l) = 0 := by
      have hmul : ∑ l : ιN, c l • (M_z *ᵥ zData l) = M_z *ᵥ (∑ l : ιN, c l • zData l) := by
        simp [Matrix.mulVec_sum, Matrix.mulVec_smul]
      rw [← hmul]
      ext j
      simpa using hv_zero (Pi.single j 1)
    exact (Matrix.PosDef.mulVec_injective hMz).eq_iff' (Matrix.mulVec_zero M_z) |>.mp hMsum
  have hc_zero : ∀ l : ιN, c l = 0 := fun l ↦
    (linearIndependent_iff'.mp hz) Finset.univ c hcz l (Finset.mem_univ l)
  apply hfy
  have hy : y = ∑ l : ιN, y l • Pi.single l (1 : ℝ) := by ext l'; simp [Pi.single_apply]
  rw [hy, map_sum]
  simp [c, hc_zero]

/-- **Surjectivity of `A`** (Section 4.2): under Assumption 1 (linear independence of `{z_ℓ}`)
and positive definiteness of `M_z`, the range of `obsMatrix ιm M_z zData` is all of `ℝ^(N×m)`. -/
theorem obsMatrix_mulVec_surjective [Fintype ιm] [Fintype ιn] [Finite ιN]
    {M_z : Matrix ιn ιn ℝ} (hMz : M_z.PosDef)
    {zData : ιN → ιn → ℝ} (hz : LinearIndependent ℝ zData) :
    Function.Surjective (obsMatrix ιm M_z zData).mulVec := by
  intro b
  have hsurj := surjective_dotProduct_massMatrix_zData hMz hz
  choose v hv using fun i : ιm ↦ hsurj (fun l : ιN ↦ b (l, i))
  let θ : ParamIdx ιm ιn → ℝ := Sum.elim (fun _ ↦ 0) (fun ij ↦ v ij.1 ij.2)
  refine ⟨θ, ?_⟩
  ext ⟨l, i⟩
  rw [obsMatrix_mulVec_apply, discrepancyEval_apply]
  simp only [θ, Sum.elim_inl, Sum.elim_inr, zero_add]
  exact congrFun (hv i) l

/-- **Underdetermined inverse problem** (Section 4.2): when `ιm` is nonempty, `M_z` is positive
definite, and `{z_ℓ}` is linearly independent, there exist infinitely many parameter vectors `θ`
satisfying `A *ᵥ θ = b` for any observation vector `b`. -/
theorem infinite_obsMatrix_mulVec_eq [Fintype ιm] [Fintype ιn] [Finite ιN]
    [Nonempty ιm] {M_z : Matrix ιn ιn ℝ} (hMz : M_z.PosDef)
    {zData : ιN → ιn → ℝ} (hz : LinearIndependent ℝ zData) (b : ιN × ιm → ℝ) :
    Set.Infinite {θ : ParamIdx ιm ιn → ℝ | obsMatrix ιm M_z zData *ᵥ θ = b} := by
  classical
  have hsurj := surjective_dotProduct_massMatrix_zData hMz hz
  let i₀ : ιm := Classical.arbitrary ιm
  refine Set.infinite_of_injective_forall_mem
    (f := fun t : ℝ ↦
      let θ₀ : ιm → ℝ := Pi.single i₀ t
      let v : ιm → ιn → ℝ := fun i ↦ (hsurj (fun l : ιN ↦ b (l, i) - θ₀ i)).choose
      Sum.elim θ₀ fun ij ↦ v ij.1 ij.2) ?_ ?_
  · intro t₁ t₂ ht
    have h0 := congrFun ht (Sum.inl i₀)
    simpa [Pi.single_apply] using h0
  · intro t
    ext ⟨l, i⟩
    dsimp only [Set.mem_ofPred_eq]
    rw [obsMatrix_mulVec_apply, discrepancyEval_apply]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have hv := congrFun
      (hsurj (fun l' : ιN ↦ b (l', i) - (Pi.single i₀ t : ιm → ℝ) i)).choose_spec l
    dsimp only at hv
    change (Pi.single i₀ t : ιm → ℝ) i + ((M_z *ᵥ zData l) ⬝ᵥ
      (hsurj (fun l' : ιN ↦ b (l', i) - (Pi.single i₀ t : ιm → ℝ) i)).choose) = b (l, i)
    rw [hv]
    ring

end ObservationMatrix

end Papers.arxiv_2210_09044

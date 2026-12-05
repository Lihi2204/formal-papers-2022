module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Dyro, Edward Schmerling, Nikos
   Arechiga, Marco Pavone, "Second-Order Sensitivity Analysis for Bilevel Optimization",
   arXiv:2205.02329, https://arxiv.org/abs/2205.02329. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.AdjointSensitivity.SecondOrder
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Stacked Second-Order Coordinate Derivatives and Kronecker Product Rules

This module defines the stacked second-order partial derivative matrix `stackedMixedDeriv`
($D_{a b} g \in \mathbb{R}^{(p m) \times n}$) and stacked Hessian matrix `stackedHessianFst`
($H_a g \in \mathbb{R}^{(p m) \times m}$) for vector-valued maps on finite-dimensional real
coordinate spaces, matching the conventions of Section 1.3 (Notation) and Appendix A of
Dyro–Schmerling–Aréchiga–Pavone (`arXiv:2205.02329`).

It also proves the algebraic Kronecker product identities used in the second-order implicit
function theorem and its efficient evaluation:
- `(A ⊗ₖ 1)⁻¹ = A⁻¹ ⊗ₖ 1` for invertible `A` (Appendix A, proof of Theorem 2);
- the matrix-valued derivative rules `D_a (A(a) B) = (I ⊗ Bᵀ) D_a A(a)` and
  `D_a (B A(a)) = (B ⊗ I) D_a A(a)` in the row-stacked representation (Appendix A, Eq. (11)–(12));
- the 3-tensor Einstein-summation representations of `(A ⊗ I) C` and `(I ⊗ B) C`
  (Appendix B) and the sensitivity-vector factorization `((D_z f_U) ⊗ I) ((D_z k)⁻¹ ⊗ I) =
  ((D_z f_U (D_z k)⁻¹) ⊗ I)` (Section 4.1).

## Main declarations

- `Papers.arxiv_2205_02329.stackedJacobian`: row-stacked Jacobian of a matrix-valued map
  `A : (ι → ℝ) → Matrix r c ℝ` as a `Matrix (r × c) ι ℝ`.
- `Papers.arxiv_2205_02329.stackedMixedDeriv`, `Papers.arxiv_2205_02329.stackedHessianFst`,
  `Papers.arxiv_2205_02329.stackedHessianMap`: stacked mixed second-order derivative $D_{ab} g$,
  stacked partial Hessian $H_a g$, and stacked Hessian $H_x h$ of a vector-valued map.
- `Papers.arxiv_2205_02329.kronecker_one_nonsing_inv`: `(A ⊗ₖ 1)⁻¹ = A⁻¹ ⊗ₖ 1` for `IsUnit A.det`.
- `Papers.arxiv_2205_02329.stackedJacobian_mul_const`,
  `Papers.arxiv_2205_02329.stackedJacobian_const_mul`:
  Kronecker derivative rules for right and left multiplication by a constant matrix.
- `Papers.arxiv_2205_02329.stackedJacobian_comp`: chain rule for matrix-valued compositions.
- `Papers.arxiv_2205_02329.kronecker_one_mul_apply_eq_sum`,
  `Papers.arxiv_2205_02329.one_kronecker_mul_apply_eq_sum`: 3D tensor Einstein summation formulas
  for `(A ⊗ₖ 1) * C` and `(1 ⊗ₖ B) * C` (Appendix B).
- `Papers.arxiv_2205_02329.sensitivity_kronecker_factorization`: sensitivity-vector factorization
  `(row ⊗ₖ 1) * (A⁻¹ ⊗ₖ 1) = (row * A⁻¹) ⊗ₖ 1` (Section 4.1).

## Source correspondence

Corresponds to `sections/introduction.tex` (Section 1.3, lines
61–70), `sections/analysis.tex` (Section 4.1, lines 15–24), `sections/appendix.tex` (Appendix A,
lines 25–50, 74; Appendix B, lines 180–229).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_02329

open AdjointSensitivity
open scoped Matrix Kronecker ContDiff

/-! ### 1. Row-Stacked Jacobians and Stacked Second-Order Derivatives -/

section StackedDefs

variable {ι α β γ r c : Type*}

/-- Row-stacked Jacobian of a matrix-valued map `M : (ι → ℝ) → Matrix r c ℝ` at `x`:
entry `((i, j), k)` is the partial derivative `∂(M(·) i j) / ∂x_k` at `x`. -/
noncomputable def stackedJacobian [DecidableEq ι]
    (M : (ι → ℝ) → Matrix r c ℝ) (x : ι → ℝ) : Matrix (r × c) ι ℝ :=
  Matrix.of fun ij k ↦ fderiv ℝ (fun x' ↦ M x' ij.1 ij.2) x (Pi.single k 1)

/-- Definitional expansion of `Papers.arxiv_2205_02329.stackedJacobian`. -/
theorem stackedJacobian_def [DecidableEq ι] (M : (ι → ℝ) → Matrix r c ℝ) (x : ι → ℝ) :
    stackedJacobian M x =
      Matrix.of fun ij k ↦ fderiv ℝ (fun x' ↦ M x' ij.1 ij.2) x (Pi.single k 1) := by rfl

@[simp, grind =]
theorem stackedJacobian_apply [DecidableEq ι] (M : (ι → ℝ) → Matrix r c ℝ) (x : ι → ℝ)
    (i : r) (j : c) (k : ι) :
    stackedJacobian M x (i, j) k = fderiv ℝ (fun x' ↦ M x' i j) x (Pi.single k 1) := by rfl

/-- Stacked mixed second-order partial derivative `D_{ab} g(a, b) ∈ ℝ^{(γ × α) × β}` of a
vector-valued map `g : (α → ℝ) → (β → ℝ) → (γ → ℝ)`, stacking the Jacobians
`D_b (∇_a (g_i))` vertically over output coordinates `i : γ`. -/
noncomputable def stackedMixedDeriv [DecidableEq α] [DecidableEq β]
    (g : (α → ℝ) → (β → ℝ) → (γ → ℝ)) (a : α → ℝ) (b : β → ℝ) : Matrix (γ × α) β ℝ :=
  Matrix.of fun ik j ↦ hessXU (fun a' b' ↦ g a' b' ik.1) a b ik.2 j

/-- Definitional expansion of `Papers.arxiv_2205_02329.stackedMixedDeriv`. -/
theorem stackedMixedDeriv_def [DecidableEq α] [DecidableEq β]
    (g : (α → ℝ) → (β → ℝ) → (γ → ℝ)) (a : α → ℝ) (b : β → ℝ) :
    stackedMixedDeriv g a b =
      Matrix.of fun ik j ↦ hessXU (fun a' b' ↦ g a' b' ik.1) a b ik.2 j := by rfl

@[simp, grind =]
theorem stackedMixedDeriv_apply [DecidableEq α] [DecidableEq β]
    (g : (α → ℝ) → (β → ℝ) → (γ → ℝ)) (a : α → ℝ) (b : β → ℝ)
    (i : γ) (k : α) (j : β) :
    stackedMixedDeriv g a b (i, k) j = hessXU (fun a' b' ↦ g a' b' i) a b k j := by rfl

/-- Stacked mixed second-order partial derivative `D_{ba} g(a, b) ∈ ℝ^{(γ × β) × α}` of
`g : (α → ℝ) → (β → ℝ) → (γ → ℝ)`, stacking `D_a (∇_b (g_i))` vertically over `i : γ`. -/
noncomputable def stackedMixedDerivSwap [DecidableEq α] [DecidableEq β]
    (g : (α → ℝ) → (β → ℝ) → (γ → ℝ)) (a : α → ℝ) (b : β → ℝ) : Matrix (γ × β) α ℝ :=
  Matrix.of fun ij k ↦ hessUX (fun a' b' ↦ g a' b' ij.1) a b ij.2 k

/-- Definitional expansion of `Papers.arxiv_2205_02329.stackedMixedDerivSwap`. -/
theorem stackedMixedDerivSwap_def [DecidableEq α] [DecidableEq β]
    (g : (α → ℝ) → (β → ℝ) → (γ → ℝ)) (a : α → ℝ) (b : β → ℝ) :
    stackedMixedDerivSwap g a b =
      Matrix.of fun ij k ↦ hessUX (fun a' b' ↦ g a' b' ij.1) a b ij.2 k := by rfl

@[simp, grind =]
theorem stackedMixedDerivSwap_apply [DecidableEq α] [DecidableEq β]
    (g : (α → ℝ) → (β → ℝ) → (γ → ℝ)) (a : α → ℝ) (b : β → ℝ)
    (i : γ) (j : β) (k : α) :
    stackedMixedDerivSwap g a b (i, j) k = hessUX (fun a' b' ↦ g a' b' i) a b j k := by rfl

/-- Stacked Hessian `H_a g(a, b) ∈ ℝ^{(γ × α) × α}` in the first variable of
`g : (α → ℝ) → (β → ℝ) → (γ → ℝ)`, stacking the scalar Hessians `H_a (g_i)` vertically. -/
noncomputable def stackedHessianFst [DecidableEq α]
    (g : (α → ℝ) → (β → ℝ) → (γ → ℝ)) (a : α → ℝ) (b : β → ℝ) : Matrix (γ × α) α ℝ :=
  Matrix.of fun ik l ↦ hessXX (fun a' b' ↦ g a' b' ik.1) a b ik.2 l

/-- Definitional expansion of `Papers.arxiv_2205_02329.stackedHessianFst`. -/
theorem stackedHessianFst_def [DecidableEq α]
    (g : (α → ℝ) → (β → ℝ) → (γ → ℝ)) (a : α → ℝ) (b : β → ℝ) :
    stackedHessianFst g a b =
      Matrix.of fun ik l ↦ hessXX (fun a' b' ↦ g a' b' ik.1) a b ik.2 l := by rfl

@[simp, grind =]
theorem stackedHessianFst_apply [DecidableEq α]
    (g : (α → ℝ) → (β → ℝ) → (γ → ℝ)) (a : α → ℝ) (b : β → ℝ)
    (i : γ) (k l : α) :
    stackedHessianFst g a b (i, k) l = hessXX (fun a' b' ↦ g a' b' i) a b k l := by rfl

/-- Stacked Hessian `H_b g(a, b) ∈ ℝ^{(γ × β) × β}` in the second variable of
`g : (α → ℝ) → (β → ℝ) → (γ → ℝ)`, stacking the scalar Hessians `H_b (g_i)` vertically. -/
noncomputable def stackedHessianSnd [DecidableEq β]
    (g : (α → ℝ) → (β → ℝ) → (γ → ℝ)) (a : α → ℝ) (b : β → ℝ) : Matrix (γ × β) β ℝ :=
  Matrix.of fun ij l ↦ hessUU (fun a' b' ↦ g a' b' ij.1) a b ij.2 l

/-- Definitional expansion of `Papers.arxiv_2205_02329.stackedHessianSnd`. -/
theorem stackedHessianSnd_def [DecidableEq β]
    (g : (α → ℝ) → (β → ℝ) → (γ → ℝ)) (a : α → ℝ) (b : β → ℝ) :
    stackedHessianSnd g a b =
      Matrix.of fun ij l ↦ hessUU (fun a' b' ↦ g a' b' ij.1) a b ij.2 l := by rfl

@[simp, grind =]
theorem stackedHessianSnd_apply [DecidableEq β]
    (g : (α → ℝ) → (β → ℝ) → (γ → ℝ)) (a : α → ℝ) (b : β → ℝ)
    (i : γ) (j l : β) :
    stackedHessianSnd g a b (i, j) l = hessUU (fun a' b' ↦ g a' b' i) a b j l := by rfl

/-- Stacked Hessian `H_x h(x) ∈ ℝ^{(γ × α) × α}` of a single-variable vector map
`h : (α → ℝ) → (γ → ℝ)`, stacking the scalar Hessians `coordHessian (fun x ↦ h x i) x`
vertically over `i : γ`. -/
noncomputable def stackedHessianMap [DecidableEq α]
    (h : (α → ℝ) → (γ → ℝ)) (x : α → ℝ) : Matrix (γ × α) α ℝ :=
  Matrix.of fun ik l ↦ coordHessian (fun x' ↦ h x' ik.1) x ik.2 l

/-- Definitional expansion of `Papers.arxiv_2205_02329.stackedHessianMap`. -/
theorem stackedHessianMap_def [DecidableEq α] (h : (α → ℝ) → (γ → ℝ)) (x : α → ℝ) :
    stackedHessianMap h x =
      Matrix.of fun ik l ↦ coordHessian (fun x' ↦ h x' ik.1) x ik.2 l := by rfl

@[simp, grind =]
theorem stackedHessianMap_apply [DecidableEq α] (h : (α → ℝ) → (γ → ℝ)) (x : α → ℝ)
    (i : γ) (k l : α) :
    stackedHessianMap h x (i, k) l = coordHessian (fun x' ↦ h x' i) x k l := by rfl

/-- `stackedHessianMap h x` is the row-stacked Jacobian of the coordinate Jacobian map
`x' ↦ coordJacobian h x'`. -/
theorem stackedHessianMap_eq_stackedJacobian [DecidableEq α]
    (h : (α → ℝ) → (γ → ℝ)) (x : α → ℝ) :
    stackedHessianMap h x = stackedJacobian (coordJacobian h) x := by
  ext ⟨i, k⟩ l
  rfl

/-- `stackedHessianFst g a b` is the row-stacked Jacobian in `a` of `partialJacX g · b`. -/
theorem stackedHessianFst_eq_stackedJacobian [DecidableEq α]
    (g : (α → ℝ) → (β → ℝ) → (γ → ℝ)) (a : α → ℝ) (b : β → ℝ) :
    stackedHessianFst g a b = stackedJacobian (fun a' ↦ partialJacX g a' b) a := by
  ext ⟨i, k⟩ l
  rfl

/-- `stackedHessianSnd g a b` is the row-stacked Jacobian in `b` of `partialJacU g a ·`. -/
theorem stackedHessianSnd_eq_stackedJacobian [DecidableEq β]
    (g : (α → ℝ) → (β → ℝ) → (γ → ℝ)) (a : α → ℝ) (b : β → ℝ) :
    stackedHessianSnd g a b = stackedJacobian (fun b' ↦ partialJacU g a b') b := by
  ext ⟨i, j⟩ l
  rfl

/-- `stackedMixedDeriv g a b` is the row-stacked Jacobian in `b` of `partialJacX g a ·`. -/
theorem stackedMixedDeriv_eq_stackedJacobian [DecidableEq α] [DecidableEq β]
    (g : (α → ℝ) → (β → ℝ) → (γ → ℝ)) (a : α → ℝ) (b : β → ℝ) :
    stackedMixedDeriv g a b = stackedJacobian (fun b' ↦ partialJacX g a b') b := by
  ext ⟨i, k⟩ j
  rfl

/-- `stackedMixedDerivSwap g a b` is the row-stacked Jacobian in `a` of `partialJacU g · b`. -/
theorem stackedMixedDerivSwap_eq_stackedJacobian [DecidableEq α] [DecidableEq β]
    (g : (α → ℝ) → (β → ℝ) → (γ → ℝ)) (a : α → ℝ) (b : β → ℝ) :
    stackedMixedDerivSwap g a b = stackedJacobian (fun a' ↦ partialJacU g a' b) a := by
  ext ⟨i, j⟩ k
  rfl

end StackedDefs

/-! ### 2. Algebraic Kronecker Product Identities and Derivative Rules -/

section KroneckerAlgebra

variable {R : Type*} [CommRing R]

/-- For an invertible matrix `A`, the Kronecker product `A ⊗ₖ 1` is invertible with
inverse `A⁻¹ ⊗ₖ 1` (Appendix A, Eq. (7)). -/
theorem kronecker_one_nonsing_inv {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m m R) (hA : IsUnit A.det) :
    (A ⊗ₖ (1 : Matrix n n R))⁻¹ = A⁻¹ ⊗ₖ (1 : Matrix n n R) := by
  have hmul : (A ⊗ₖ (1 : Matrix n n R)) * (A⁻¹ ⊗ₖ (1 : Matrix n n R)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_nonsing_inv A hA, Matrix.mul_one,
      Matrix.one_kronecker_one]
  exact Matrix.inv_eq_right_inv hmul

/-- Left-inverse form of `(A ⊗ₖ 1)⁻¹ = A⁻¹ ⊗ₖ 1`. -/
theorem kronecker_one_inv_mul {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m m R) (hA : IsUnit A.det) :
    (A⁻¹ ⊗ₖ (1 : Matrix n n R)) * (A ⊗ₖ (1 : Matrix n n R)) = 1 := by
  rw [← Matrix.mul_kronecker_mul, Matrix.nonsing_inv_mul A hA, Matrix.mul_one,
    Matrix.one_kronecker_one]

/-- Invertibility of `A` transfers to `A ⊗ₖ 1`. -/
theorem isUnit_det_kronecker_one {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m m R) (hA : IsUnit A.det) :
    IsUnit (A ⊗ₖ (1 : Matrix n n R)).det := by
  rw [Matrix.det_kronecker, Matrix.det_one, one_pow, mul_one]
  exact hA.pow _

/-- **Sensitivity-vector factorization** (Section 4.1): for a row vector `row : Matrix Unit m R`
(representing `D_z f_U`), an invertible matrix `A : Matrix m m R`, and identity `I_n`,
`(row ⊗ₖ I_n) * (A⁻¹ ⊗ₖ I_n) = (row * A⁻¹) ⊗ₖ I_n`. -/
theorem sensitivity_kronecker_factorization {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (row : Matrix Unit m R) (A : Matrix m m R) :
    (row ⊗ₖ (1 : Matrix n n R)) * (A⁻¹ ⊗ₖ (1 : Matrix n n R)) =
      (row * A⁻¹) ⊗ₖ (1 : Matrix n n R) := by
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- **Appendix B, Evaluating `(A ⊗ I) C` efficiently**: viewing `C : Matrix (n × p) r R`
as a 3-tensor `C̃ i j k = C (i, j) k`, the `((i, j), k)` entry of `(A ⊗ₖ 1) * C` equals
`∑ l, A i l * C (l, j) k`. -/
theorem kronecker_one_mul_apply_eq_sum {m n p r : Type*} [Fintype n] [Fintype p]
    [DecidableEq p] (A : Matrix m n R) (C : Matrix (n × p) r R)
    (i : m) (j : p) (k : r) :
    ((A ⊗ₖ (1 : Matrix p p R)) * C) (i, j) k = ∑ l : n, A i l * C (l, j) k := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    simp [hb.symm]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- **Appendix B, Evaluating `(I ⊗ B) C` efficiently**: viewing `C : Matrix (p × n) r R`
as a 3-tensor `C̃ i j k = C (i, j) k`, the `((i, j), k)` entry of `(1 ⊗ₖ B) * C` equals
`∑ l, B j l * C (i, l) k`. -/
theorem one_kronecker_mul_apply_eq_sum {m n p r : Type*} [Fintype n] [Fintype p]
    [DecidableEq p] (B : Matrix m n R) (C : Matrix (p × n) r R)
    (i : p) (j : m) (k : r) :
    (((1 : Matrix p p R) ⊗ₖ B) * C) (i, j) k = ∑ l : n, B j l * C (i, l) k := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp [Matrix.kroneckerMap_apply]
  · intro b _ hb
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    simp [Matrix.kroneckerMap_apply, hb.symm]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Reduction of a row-vector Kronecker product `(row ⊗ₖ I_n) * H` to a weighted sum of
`n × n` slices: `((row ⊗ₖ 1) * H) ((), j) k = ∑ i, row () i * H (i, j) k`
(Section 4.1 & Appendix C, weighted summation of Hessians). -/
theorem row_kronecker_one_mul_apply_eq_sum {m n r : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (row : Matrix Unit m R) (H : Matrix (m × n) r R)
    (j : n) (k : r) :
    ((row ⊗ₖ (1 : Matrix n n R)) * H) ((), j) k = ∑ i : m, row () i * H (i, j) k :=
  kronecker_one_mul_apply_eq_sum row H () j k

end KroneckerAlgebra

/-! ### 3. Matrix Derivative Rules in Row-Stacked Form (Appendix A, Eq. (11)–(13)) -/

section MatrixDerivRules

variable {ι κ r s t : Type*}

/-- **Appendix A, Eq. (11)**: `D_a (A(a) B) = (I ⊗ Bᵀ) (D_a A(a))` in row-stacked coordinates,
for any constant matrix `B` and map `A` whose entries are differentiable at `a`. -/
theorem stackedJacobian_mul_const [Finite ι] [Fintype s] [Fintype r]
    [DecidableEq r] [DecidableEq ι]
    {A : (ι → ℝ) → Matrix r s ℝ} {a : ι → ℝ} (B : Matrix s t ℝ)
    (hA : ∀ i j, DifferentiableAt ℝ (fun x ↦ A x i j) a) :
    stackedJacobian (fun x ↦ A x * B) a =
      ((1 : Matrix r r ℝ) ⊗ₖ Bᵀ) * stackedJacobian A a := by
  cases nonempty_fintype ι
  ext ⟨i, k⟩ l
  rw [stackedJacobian_apply, one_kronecker_mul_apply_eq_sum]
  have hfun : (fun x ↦ (A x * B) i k) = fun x ↦ ∑ j : s, A x i j * B j k := by
    funext x
    simp [Matrix.mul_apply]
  rw [hfun]
  have hfd : HasFDerivAt (fun x ↦ ∑ j : s, A x i j * B j k)
      (∑ j : s, (B j k) • fderiv ℝ (fun x ↦ A x i j) a) a := by
    have hterm : ∀ j : s, HasFDerivAt (fun x ↦ A x i j * B j k)
        ((B j k) • fderiv ℝ (fun x ↦ A x i j) a) a := by
      intro j
      simpa only [mul_comm (A _ i j)] using (hA i j).hasFDerivAt.const_mul (B j k)
    simpa only [Finset.sum_fn] using HasFDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦ hterm j
  rw [hfd.fderiv, sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Matrix.transpose_apply, stackedJacobian_apply]

/-- **Appendix A, Eq. (12)**: `D_a (B A(a)) = (B ⊗ I) (D_a A(a))` in row-stacked coordinates,
for any constant matrix `B` and map `A` whose entries are differentiable at `a`. -/
theorem stackedJacobian_const_mul [Finite ι] [Fintype s] [Fintype t]
    [DecidableEq t] [DecidableEq ι]
    (B : Matrix r s ℝ) {A : (ι → ℝ) → Matrix s t ℝ} {a : ι → ℝ}
    (hA : ∀ j k, DifferentiableAt ℝ (fun x ↦ A x j k) a) :
    stackedJacobian (fun x ↦ B * A x) a =
      (B ⊗ₖ (1 : Matrix t t ℝ)) * stackedJacobian A a := by
  cases nonempty_fintype ι
  ext ⟨i, k⟩ l
  rw [stackedJacobian_apply, kronecker_one_mul_apply_eq_sum]
  have hfun : (fun x ↦ (B * A x) i k) = fun x ↦ ∑ j : s, B i j * A x j k := by
    funext x
    simp [Matrix.mul_apply]
  rw [hfun]
  have hfd : HasFDerivAt (fun x ↦ ∑ j : s, B i j * A x j k)
      (∑ j : s, (B i j) • fderiv ℝ (fun x ↦ A x j k) a) a := by
    have hterm : ∀ j : s, HasFDerivAt (fun x ↦ B i j * A x j k)
        ((B i j) • fderiv ℝ (fun x ↦ A x j k) a) a := fun j ↦
      (hA j k).hasFDerivAt.const_mul (B i j)
    simpa only [Finset.sum_fn] using HasFDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦ hterm j
  rw [hfd.fderiv, sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [stackedJacobian_apply]

/-- **Appendix A, Eq. (13)**: Chain rule for matrix-valued maps in row-stacked form:
`D_a (A(c(a))) = (D_c A(c(a))) (D_a c(a))`. -/
theorem stackedJacobian_comp [Finite ι] [Fintype κ] [DecidableEq κ] [DecidableEq ι]
    {A : (κ → ℝ) → Matrix r s ℝ} {c : (ι → ℝ) → (κ → ℝ)} {a : ι → ℝ}
    (hA : ∀ i j, DifferentiableAt ℝ (fun y ↦ A y i j) (c a))
    (hc : DifferentiableAt ℝ c a) :
    stackedJacobian (fun x ↦ A (c x)) a =
      stackedJacobian A (c a) * coordJacobian c a := by
  cases nonempty_fintype ι
  ext ⟨i, j⟩ l
  rw [stackedJacobian_apply, Matrix.mul_apply]
  have hcomp : HasFDerivAt (fun x ↦ A (c x) i j)
      ((fderiv ℝ (fun y ↦ A y i j) (c a)).comp (fderiv ℝ c a)) a :=
    (hA i j).hasFDerivAt.comp a hc.hasFDerivAt
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
  have hvec : fderiv ℝ c a (Pi.single l 1) =
      ∑ u : κ, (coordJacobian c a u l) • Pi.single u (1 : ℝ) := by
    ext u
    rw [Finset.sum_apply]
    have hsum : ∑ c_1 : κ, (coordJacobian c a c_1 l • Pi.single c_1 (1 : ℝ)) u =
        coordJacobian c a u l := by
      simp [Pi.single_apply]
    rw [hsum, coordJacobian_apply]
    let pr : (κ → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) u
    have heval : HasFDerivAt (fun x ↦ c x u) (pr.comp (fderiv ℝ c a)) a :=
      pr.hasFDerivAt.comp a hc.hasFDerivAt
    rw [heval.fderiv]
    rfl
  rw [hvec, map_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm, stackedJacobian_apply]

/-- Product rule for differentiating `x ↦ A x * B x` in row-stacked coordinates:
`D_x (A(x) B(x)) = (I ⊗ B(x)ᵀ) D_x A(x) + (A(x) ⊗ I) D_x B(x)`. -/
theorem stackedJacobian_mul [Finite ι] [Fintype r] [Fintype s] [Fintype t]
    [DecidableEq r] [DecidableEq t] [DecidableEq ι]
    {A : (ι → ℝ) → Matrix r s ℝ} {B : (ι → ℝ) → Matrix s t ℝ} {a : ι → ℝ}
    (hA : ∀ i j, DifferentiableAt ℝ (fun x ↦ A x i j) a)
    (hB : ∀ j k, DifferentiableAt ℝ (fun x ↦ B x j k) a) :
    stackedJacobian (fun x ↦ A x * B x) a =
      ((1 : Matrix r r ℝ) ⊗ₖ (B a)ᵀ) * stackedJacobian A a +
        (A a ⊗ₖ (1 : Matrix t t ℝ)) * stackedJacobian B a := by
  cases nonempty_fintype ι
  ext ⟨i, k⟩ l
  rw [stackedJacobian_apply, Matrix.add_apply, one_kronecker_mul_apply_eq_sum,
    kronecker_one_mul_apply_eq_sum]
  have hfun : (fun x ↦ (A x * B x) i k) = fun x ↦ ∑ j : s, A x i j * B x j k := by
    funext x
    simp [Matrix.mul_apply]
  rw [hfun]
  have hfd : fderiv ℝ (fun x ↦ ∑ j : s, A x i j * B x j k) a =
      ∑ j : s, fderiv ℝ (fun x ↦ A x i j * B x j k) a :=
    fderiv_fun_sum fun j _ ↦ (hA i j).mul (hB j k)
  rw [hfd, sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [fderiv_fun_mul (hA i j) (hB j k)]
  simp only [add_apply, smul_apply, smul_eq_mul,
    Matrix.transpose_apply, stackedJacobian_apply]
  ring

/-- Row-stacked Jacobian of a sum of matrix-valued maps. -/
theorem stackedJacobian_add [Finite ι] [DecidableEq ι]
    {A B : (ι → ℝ) → Matrix r s ℝ} {a : ι → ℝ}
    (hA : ∀ i j, DifferentiableAt ℝ (fun x ↦ A x i j) a)
    (hB : ∀ i j, DifferentiableAt ℝ (fun x ↦ B x i j) a) :
    stackedJacobian (fun x ↦ A x + B x) a =
      stackedJacobian A a + stackedJacobian B a := by
  cases nonempty_fintype ι
  ext ⟨i, j⟩ l
  rw [stackedJacobian_apply, Matrix.add_apply, stackedJacobian_apply, stackedJacobian_apply]
  exact congrArg (fun L ↦ L (Pi.single l 1))
    ((hA i j).hasFDerivAt.add (hB i j).hasFDerivAt).fderiv

/-- Row-stacked Jacobian of a constant matrix-valued map vanishes. -/
@[simp]
theorem stackedJacobian_const [DecidableEq ι] (C : Matrix r s ℝ) (a : ι → ℝ) :
    stackedJacobian (fun _ : ι → ℝ ↦ C) a = 0 := by
  ext ⟨i, j⟩ l
  simp [stackedJacobian_apply]

/-- Row-stacked Jacobian depends only on the local germ around `a`. -/
theorem stackedJacobian_congr [DecidableEq ι] {A B : (ι → ℝ) → Matrix r s ℝ} {a : ι → ℝ}
    (h : A =ᶠ[nhds a] B) :
    stackedJacobian A a = stackedJacobian B a := by
  ext ⟨i, j⟩ l
  rw [stackedJacobian_apply, stackedJacobian_apply]
  have hij : (fun x ↦ A x i j) =ᶠ[nhds a] (fun x ↦ B x i j) :=
    h.mono fun x hx ↦ congrFun (congrFun hx i) j
  rw [hij.fderiv_eq]

end MatrixDerivRules

end Papers.arxiv_2205_02329

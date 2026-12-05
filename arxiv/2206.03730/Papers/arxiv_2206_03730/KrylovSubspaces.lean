module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Cipolla, S. Pozza, M. Redivo-Zaglia, N.
   Van Buggenhout, "A Lanczos-type procedure for tensors", arXiv:2206.03730 (v1),
   https://arxiv.org/abs/2206.03730. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Polynomial.Basic
public import Papers.arxiv_2206_03730.StarAlgebra

/-!
# Matrix Polynomials, Krylov-Type Tensor Subspaces, and `⋆`-Biorthonormal Bases

This file formalizes matrix-coefficient tensor polynomials, primal and dual Krylov-type 3-mode
tensor subspaces, slice-matrix spans, and `⋆`-biorthonormal hypervector bases from Section 3.1
and Section 3.2 of `arXiv:2206.03730` (`arXiv:2206.03730v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2206_03730.MatrixPoly`, `Papers.arxiv_2206_03730.polyTensorEval`,
  `Papers.arxiv_2206_03730.dualPolyTensorEval`: `M × M` matrix polynomials and their primal and
  conjugate-transposed `⋆`-power tensor evaluations.
* `Papers.arxiv_2206_03730.basisTensorV`, `Papers.arxiv_2206_03730.basisTensorW`,
  `Papers.arxiv_2206_03730.IsStarBiorthonormal`: 4-mode basis tensors and `⋆`-biorthonormality.
* `Papers.arxiv_2206_03730.rightHyperVecSpan`, `Papers.arxiv_2206_03730.leftHyperVecSpan`,
  `Papers.arxiv_2206_03730.krylovSubspace`, `Papers.arxiv_2206_03730.dualKrylovSubspace`:
  slice-matrix spans and primal/dual Krylov-type submodules.
* `Papers.arxiv_2206_03730.rescaling_starHyperVecInner`,
  `Papers.arxiv_2206_03730.rescaling_starHyperVecInner_eq_one`: invertible slice-matrix rescaling
  identity preserving unit `⋆`-inner product.

## Source correspondence

* Section 3.1 (`sec:KrylovSubspaces`, `def:bases`, `eq:biorthcond`, lines 279–320 in
  `arXiv:2206.03730v1`): `MatrixPoly`, `polyTensorEval`, `dualPolyTensorEval`, `krylovSubspace`,
  `dualKrylovSubspace`, `rightHyperVecSpan`, `leftHyperVecSpan`,
  `krylovSubspace_vecToHyperVec_eq_rightHyperVecSpan`,
  `dualKrylovSubspace_dualVecToHyperVec_eq_leftHyperVecSpan`, `basisTensorV`, `basisTensorW`,
  `IsStarBiorthonormal`.
* Section 3.2 (`sec:tensorLanczos`, line 387): `rescaling_starHyperVecInner`,
  `rescaling_starHyperVecInner_eq_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_03730

open scoped Matrix

/-! ### Matrix Polynomials and 4-Mode Tensor Evaluation -/

/-- Polynomials with `M × M` matrix coefficients over `R`. -/
abbrev MatrixPoly (R : Type*) [Semiring R] (M : ℕ) : Type _ :=
  Polynomial (Matrix (Fin M) (Fin M) R)

section MatrixPolySemiring

variable {R : Type*} [Semiring R] {N M : ℕ} (𝒜 : Tensor4 R N N M)

/-- Primal evaluation `p(𝒜) = ∑ k ∈ p.support, 𝒜^{k_*} ×ₜ p_k` of a matrix polynomial at `𝒜`. -/
noncomputable def polyTensorEval (p : MatrixPoly R M) : Tensor4 R N N M :=
  ∑ k ∈ p.support, starTensorPow 𝒜 k ×ₜ p.coeff k

theorem polyTensorEval_def (p : MatrixPoly R M) :
    polyTensorEval 𝒜 p = ∑ k ∈ p.support, starTensorPow 𝒜 k ×ₜ p.coeff k := by rfl
@[simp] theorem polyTensorEval_zero : polyTensorEval 𝒜 (0 : MatrixPoly R M) = 0 := by
  simp [polyTensorEval_def]
@[simp] theorem polyTensorEval_monomial (k : ℕ) (α : Matrix (Fin M) (Fin M) R) :
    polyTensorEval 𝒜 (Polynomial.monomial k α) = starTensorPow 𝒜 k ×ₜ α := by
  change (Polynomial.monomial k α).sum (fun i β ↦ starTensorPow 𝒜 i ×ₜ β) = _
  rw [Polynomial.sum_monomial_index]; exact tensorMatRight_zero (starTensorPow 𝒜 k)
@[simp] theorem polyTensorEval_C (α : Matrix (Fin M) (Fin M) R) :
    polyTensorEval 𝒜 (Polynomial.C α) = starTensorId N M ×ₜ α := by
  rw [← Polynomial.monomial_zero_left, polyTensorEval_monomial, starTensorPow_zero]
@[simp] theorem polyTensorEval_one : polyTensorEval 𝒜 (1 : MatrixPoly R M) = starTensorId N M := by
  rw [← Polynomial.C_1, polyTensorEval_C, tensorMatRight_one]
@[simp] theorem polyTensorEval_X : polyTensorEval 𝒜 (Polynomial.X : MatrixPoly R M) = 𝒜 := by
  rw [Polynomial.X, polyTensorEval_monomial, starTensorPow_one, tensorMatRight_one]
@[simp] theorem polyTensorEval_X_pow (k : ℕ) :
    polyTensorEval 𝒜 ((Polynomial.X : MatrixPoly R M) ^ k) = starTensorPow 𝒜 k := by
  rw [Polynomial.X_pow_eq_monomial, polyTensorEval_monomial, tensorMatRight_one]
@[simp] theorem polyTensorEval_add (p q : MatrixPoly R M) :
    polyTensorEval 𝒜 (p + q) = polyTensorEval 𝒜 p + polyTensorEval 𝒜 q := by
  exact Polynomial.sum_add_index p q (fun k α ↦ starTensorPow 𝒜 k ×ₜ α)
    (fun _ ↦ tensorMatRight_zero _) (fun _ α₁ α₂ ↦ tensorMatRight_add _ α₁ α₂)

/-- Finite-sum linearity of `polyTensorEval`. -/
theorem polyTensorEval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → MatrixPoly R M) :
    polyTensorEval 𝒜 (∑ i ∈ s, f i) = ∑ i ∈ s, polyTensorEval 𝒜 (f i) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Right multiplication of a matrix polynomial by `C β` acts by `×ₜ β` on its evaluation. -/
theorem polyTensorEval_mul_C (p : MatrixPoly R M) (β : Matrix (Fin M) (Fin M) R) :
    polyTensorEval 𝒜 (p * Polynomial.C β) = polyTensorEval 𝒜 p ×ₜ β := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [add_mul, polyTensorEval_add, polyTensorEval_add, hp, hq, add_tensorMatRight]
  | monomial k α =>
    rw [← Polynomial.monomial_zero_left, Polynomial.monomial_mul_monomial, add_zero,
      polyTensorEval_monomial, polyTensorEval_monomial, tensorMatRight_tensorMatRight]

/-- Left multiplication of a matrix polynomial by `X` acts by `𝒜 ⋆ₜ ·` on its evaluation. -/
theorem polyTensorEval_X_mul (p : MatrixPoly R M) :
    polyTensorEval 𝒜 (Polynomial.X * p) = 𝒜 ⋆ₜ polyTensorEval 𝒜 p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [mul_add, polyTensorEval_add, polyTensorEval_add, hp, hq, starTensorMul_add]
  | monomial k α =>
    rw [Polynomial.X, Polynomial.monomial_mul_monomial, one_mul, add_comm 1 k,
      polyTensorEval_monomial, polyTensorEval_monomial, starTensorPow_succ',
      starTensorMul_tensorMatRight]

/-- Fixed-range expansion of `polyTensorEval 𝒜 p` when `p ∈ Polynomial.degreeLT _ n`. -/
theorem polyTensorEval_eq_sum_range {n : ℕ} {p : MatrixPoly R M}
    (hp : p ∈ Polynomial.degreeLT (Matrix (Fin M) (Fin M) R) n) :
    polyTensorEval 𝒜 p = ∑ k ∈ Finset.range n, starTensorPow 𝒜 k ×ₜ p.coeff k := by
  refine Finset.sum_subset (fun k hk ↦ Finset.mem_range.mpr <| WithBot.coe_lt_coe.mp <|
    (Polynomial.le_degree_of_mem_supp k hk).trans_lt (Polynomial.mem_degreeLT.mp hp))
    (fun k _ hk ↦ by rw [Polynomial.notMem_support_iff.mp hk, tensorMatRight_zero])

end MatrixPolySemiring

section MatrixPolyRing

variable {R : Type*} [Ring R] {N M : ℕ} (𝒜 : Tensor4 R N N M)

@[simp] theorem polyTensorEval_neg (p : MatrixPoly R M) :
    polyTensorEval 𝒜 (-p) = -polyTensorEval 𝒜 p := by
  exact eq_neg_of_add_eq_zero_left <| by
    rw [← polyTensorEval_add, neg_add_cancel, polyTensorEval_zero]
@[simp] theorem polyTensorEval_sub (p q : MatrixPoly R M) :
    polyTensorEval 𝒜 (p - q) = polyTensorEval 𝒜 p - polyTensorEval 𝒜 q := by
  rw [sub_eq_add_neg, polyTensorEval_add, polyTensorEval_neg, sub_eq_add_neg]

end MatrixPolyRing

section DualMatrixPolySemiring

variable {R : Type*} [Semiring R] [StarAddMonoid R] {N M : ℕ} (𝒜 : Tensor4 R N N M)

/-- Dual evaluation `p^D(𝒜) = ∑ k ∈ p.support, (p_k)ᴴ ₜ× 𝒜^{k_*}` of a matrix polynomial at `𝒜`. -/
noncomputable def dualPolyTensorEval (p : MatrixPoly R M) : Tensor4 R N N M :=
  ∑ k ∈ p.support, (p.coeff k)ᴴ ₜ× starTensorPow 𝒜 k

theorem dualPolyTensorEval_def (p : MatrixPoly R M) :
    dualPolyTensorEval 𝒜 p = ∑ k ∈ p.support, (p.coeff k)ᴴ ₜ× starTensorPow 𝒜 k := by rfl
@[simp] theorem dualPolyTensorEval_zero : dualPolyTensorEval 𝒜 (0 : MatrixPoly R M) = 0 := by
  simp [dualPolyTensorEval_def]
@[simp] theorem dualPolyTensorEval_monomial (k : ℕ) (α : Matrix (Fin M) (Fin M) R) :
    dualPolyTensorEval 𝒜 (Polynomial.monomial k α) = αᴴ ₜ× starTensorPow 𝒜 k := by
  change (Polynomial.monomial k α).sum (fun i β ↦ βᴴ ₜ× starTensorPow 𝒜 i) = _
  rw [Polynomial.sum_monomial_index]
  rw [Matrix.conjTranspose_zero, zero_tensorMatLeft]
@[simp] theorem dualPolyTensorEval_C (α : Matrix (Fin M) (Fin M) R) :
    dualPolyTensorEval 𝒜 (Polynomial.C α) = αᴴ ₜ× starTensorId N M := by
  rw [← Polynomial.monomial_zero_left, dualPolyTensorEval_monomial, starTensorPow_zero]
@[simp] theorem dualPolyTensorEval_add (p q : MatrixPoly R M) :
    dualPolyTensorEval 𝒜 (p + q) = dualPolyTensorEval 𝒜 p + dualPolyTensorEval 𝒜 q := by
  exact Polynomial.sum_add_index p q (fun k α ↦ αᴴ ₜ× starTensorPow 𝒜 k)
    (fun _ ↦ by rw [Matrix.conjTranspose_zero, zero_tensorMatLeft])
    (fun _ α₁ α₂ ↦ by rw [Matrix.conjTranspose_add, add_tensorMatLeft])

/-- Finite-sum linearity of `dualPolyTensorEval`. -/
theorem dualPolyTensorEval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → MatrixPoly R M) :
    dualPolyTensorEval 𝒜 (∑ i ∈ s, f i) = ∑ i ∈ s, dualPolyTensorEval 𝒜 (f i) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Left multiplication of a matrix polynomial by `X` acts on the right by `· ⋆ₜ 𝒜` under dual
evaluation. -/
theorem dualPolyTensorEval_X_mul (p : MatrixPoly R M) :
    dualPolyTensorEval 𝒜 (Polynomial.X * p) = dualPolyTensorEval 𝒜 p ⋆ₜ 𝒜 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [mul_add, dualPolyTensorEval_add, dualPolyTensorEval_add, hp, hq, add_starTensorMul]
  | monomial k α =>
    rw [Polynomial.X, Polynomial.monomial_mul_monomial, one_mul, add_comm 1 k,
      dualPolyTensorEval_monomial, dualPolyTensorEval_monomial, starTensorPow_succ,
      ← tensorMatLeft_starTensorMul]

/-- Fixed-range expansion of `dualPolyTensorEval 𝒜 p` when `p ∈ Polynomial.degreeLT _ n`. -/
theorem dualPolyTensorEval_eq_sum_range {n : ℕ} {p : MatrixPoly R M}
    (hp : p ∈ Polynomial.degreeLT (Matrix (Fin M) (Fin M) R) n) :
    dualPolyTensorEval 𝒜 p = ∑ k ∈ Finset.range n, (p.coeff k)ᴴ ₜ× starTensorPow 𝒜 k := by
  refine Finset.sum_subset (fun k hk ↦ Finset.mem_range.mpr <| WithBot.coe_lt_coe.mp <|
    (Polynomial.le_degree_of_mem_supp k hk).trans_lt (Polynomial.mem_degreeLT.mp hp))
    (fun k _ hk ↦ by
      rw [Polynomial.notMem_support_iff.mp hk, Matrix.conjTranspose_zero, zero_tensorMatLeft])

end DualMatrixPolySemiring

section DualMatrixPolyStarRing

variable {R : Type*} [Semiring R] [StarRing R] {N M : ℕ} (𝒜 : Tensor4 R N N M)

@[simp] theorem dualPolyTensorEval_one :
    dualPolyTensorEval 𝒜 (1 : MatrixPoly R M) = starTensorId N M := by
  rw [← Polynomial.C_1, dualPolyTensorEval_C, Matrix.conjTranspose_one, one_tensorMatLeft]
@[simp] theorem dualPolyTensorEval_X :
    dualPolyTensorEval 𝒜 (Polynomial.X : MatrixPoly R M) = 𝒜 := by
  rw [Polynomial.X, dualPolyTensorEval_monomial, Matrix.conjTranspose_one, starTensorPow_one,
    one_tensorMatLeft]
@[simp] theorem dualPolyTensorEval_X_pow (k : ℕ) :
    dualPolyTensorEval 𝒜 ((Polynomial.X : MatrixPoly R M) ^ k) = starTensorPow 𝒜 k := by
  rw [Polynomial.X_pow_eq_monomial, dualPolyTensorEval_monomial, Matrix.conjTranspose_one,
    one_tensorMatLeft]

/-- Right multiplication of a matrix polynomial by `C α` acts on the left by `αᴴ ₜ× ·` under dual
evaluation. -/
theorem dualPolyTensorEval_mul_C (p : MatrixPoly R M) (α : Matrix (Fin M) (Fin M) R) :
    dualPolyTensorEval 𝒜 (p * Polynomial.C α) = αᴴ ₜ× dualPolyTensorEval 𝒜 p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [add_mul, dualPolyTensorEval_add, dualPolyTensorEval_add, hp, hq, tensorMatLeft_add]
  | monomial k β =>
    rw [← Polynomial.monomial_zero_left, Polynomial.monomial_mul_monomial, add_zero,
      dualPolyTensorEval_monomial, dualPolyTensorEval_monomial, Matrix.conjTranspose_mul,
      tensorMatLeft_tensorMatLeft]

end DualMatrixPolyStarRing

section DualMatrixPolyRing

variable {R : Type*} [Ring R] [StarAddMonoid R] {N M : ℕ} (𝒜 : Tensor4 R N N M)

@[simp] theorem dualPolyTensorEval_neg (p : MatrixPoly R M) :
    dualPolyTensorEval 𝒜 (-p) = -dualPolyTensorEval 𝒜 p := by
  exact eq_neg_of_add_eq_zero_left <| by
    rw [← dualPolyTensorEval_add, neg_add_cancel, dualPolyTensorEval_zero]
@[simp] theorem dualPolyTensorEval_sub (p q : MatrixPoly R M) :
    dualPolyTensorEval 𝒜 (p - q) = dualPolyTensorEval 𝒜 p - dualPolyTensorEval 𝒜 q := by
  rw [sub_eq_add_neg, dualPolyTensorEval_add, dualPolyTensorEval_neg, sub_eq_add_neg]

end DualMatrixPolyRing

/-! ### Basis 4-Mode Tensors and `⋆`-Biorthonormality -/

section BasisTensorDefs

variable {R : Type*} {n N M : ℕ}

/-- The `N × n × M × M` right basis 4-mode tensor `𝒱_n` whose `k`-th hypervector column is `V k`. -/
def basisTensorV (V : Fin n → HyperVec R N M) : Tensor4 R N n M := Matrix.of fun i k ↦ V k i
@[simp, grind =] theorem basisTensorV_apply (V : Fin n → HyperVec R N M) (i : Fin N) (k : Fin n) :
    basisTensorV V i k = V k i := by rfl

/-- The `n × N × M × M` left basis 4-mode tensor `𝒲_n` whose `k`-th hypervector row is `W k`. -/
def basisTensorW (W : Fin n → HyperVec R N M) : Tensor4 R n N M := Matrix.of fun k i ↦ W k i
@[simp, grind =] theorem basisTensorW_apply (W : Fin n → HyperVec R N M) (k : Fin n) (i : Fin N) :
    basisTensorW W k i = W k i := by rfl

end BasisTensorDefs

section BasisTensors

variable {R : Type*} [Semiring R] {n N₁ N₂ N M : ℕ}

/-- Columnwise action `(𝒜 ⋆ₜ basisTensorV V) i k = (𝒜 ⋆ᵥ V k) i`. -/
theorem starTensorMul_basisTensorV_apply (𝒜 : Tensor4 R N₁ N₂ M) (V : Fin n → HyperVec R N₂ M)
    (i : Fin N₁) (k : Fin n) : (𝒜 ⋆ₜ basisTensorV V) i k = (𝒜 ⋆ᵥ V k) i := by
  simp [starTensorMul_apply, starTensorHyperVec_apply]

/-- Rowwise action `(basisTensorW W ⋆ₜ 𝒜) k i = (W k ᵥ⋆ 𝒜) i`. -/
theorem basisTensorW_starTensorMul_apply (W : Fin n → HyperVec R N₁ M) (𝒜 : Tensor4 R N₁ N₂ M)
    (k : Fin n) (i : Fin N₂) : (basisTensorW W ⋆ₜ 𝒜) k i = (W k ᵥ⋆ 𝒜) i := by
  simp [starTensorMul_apply, starHyperVecTensor_apply]

/-- Entrywise evaluation `(basisTensorW W ⋆ₜ basisTensorV V) i j = W i ⋆ₕ V j`. -/
theorem basisTensorW_starTensorMul_basisTensorV (W V : Fin n → HyperVec R N M) (i j : Fin n) :
    (basisTensorW W ⋆ₜ basisTensorV V) i j = W i ⋆ₕ V j := by
  simp [starTensorMul_apply, starHyperVecInner_eq_sum]

/-- Two `n`-tuples of hypervectors `V, W` are `⋆`-biorthonormal if
`basisTensorW W ⋆ₜ basisTensorV V = starTensorId n M`. -/
def IsStarBiorthonormal (V W : Fin n → HyperVec R N M) : Prop :=
  basisTensorW W ⋆ₜ basisTensorV V = starTensorId n M

theorem isStarBiorthonormal_def (V W : Fin n → HyperVec R N M) :
    IsStarBiorthonormal V W ↔ basisTensorW W ⋆ₜ basisTensorV V = starTensorId n M := by rfl

@[simp] theorem isStarBiorthonormal_iff {V W : Fin n → HyperVec R N M} :
    IsStarBiorthonormal V W ↔ ∀ i j : Fin n, W i ⋆ₕ V j = if i = j then 1 else 0 := by
  refine ⟨fun h i j ↦ ?_, fun h ↦ Matrix.ext fun i j ↦ ?_⟩
  · have hij := congr_fun (congr_fun h i) j
    rwa [basisTensorW_starTensorMul_basisTensorV, starTensorId_apply] at hij
  · rw [basisTensorW_starTensorMul_basisTensorV, h i j, starTensorId_apply]

/-- Right `Matrix (Fin M) (Fin M) R`-linear independence of a `⋆`-biorthonormal family `V`. -/
theorem IsStarBiorthonormal.eq_zero_of_sum_hyperVecMatRight_eq_zero {V W : Fin n → HyperVec R N M}
    (h : IsStarBiorthonormal V W) {η : Fin n → Matrix (Fin M) (Fin M) R}
    (hsum : ∑ k : Fin n, V k ×ᵥ η k = 0) (i : Fin n) : η i = 0 := by
  have hi : W i ⋆ₕ ∑ k : Fin n, V k ×ᵥ η k = η i := by
    rw [starHyperVecInner_sum]
    simp_rw [starHyperVecInner_hyperVecMatRight, isStarBiorthonormal_iff.mp h i, ite_mul, one_mul,
      zero_mul]
    simp
  rw [← hi, hsum, starHyperVecInner_zero]

/-- Left `Matrix (Fin M) (Fin M) R`-linear independence of a `⋆`-biorthonormal dual family `W`. -/
theorem IsStarBiorthonormal.eq_zero_of_sum_hyperVecMatLeft_eq_zero {V W : Fin n → HyperVec R N M}
    (h : IsStarBiorthonormal V W) {η : Fin n → Matrix (Fin M) (Fin M) R}
    (hsum : ∑ k : Fin n, η k ᵥ× W k = 0) (j : Fin n) : η j = 0 := by
  have hj : (∑ k : Fin n, η k ᵥ× W k) ⋆ₕ V j = η j := by
    rw [sum_starHyperVecInner]
    simp_rw [hyperVecMatLeft_starHyperVecInner, isStarBiorthonormal_iff.mp h _ j, mul_ite, mul_one,
      mul_zero]
    simp
  rw [← hj, hsum, zero_starHyperVecInner]

/-- Simultaneous left and right slice-matrix action `(g ᵥ× W) ⋆ₕ (V ×ᵥ d) = g * (W ⋆ₕ V) * d`. -/
theorem hyperVecMatLeft_starHyperVecInner_hyperVecMatRight
    (g d : Matrix (Fin M) (Fin M) R) (W V : HyperVec R N M) :
    (g ᵥ× W) ⋆ₕ (V ×ᵥ d) = g * (W ⋆ₕ V) * d := by
  rw [hyperVecMatLeft_starHyperVecInner, starHyperVecInner_hyperVecMatRight, Matrix.mul_assoc]

end BasisTensors

/-! ### Hypervector Slice Spans and Krylov-Type Subspaces -/

section KrylovCommRing

variable {R : Type*} [CommRing R] {n N M : ℕ}

private lemma inv_mul_of_isUnit {A : Matrix (Fin M) (Fin M) R} (hA : IsUnit A) : A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA)

private lemma smul_hyperVecMatRight (c : R) (A : HyperVec R N M) (α : Matrix (Fin M) (Fin M) R) :
    c • (A ×ᵥ α) = A ×ᵥ (c • α) := by ext i j₁ j₂; simp

private lemma smul_hyperVecMatLeft (c : R) (α : Matrix (Fin M) (Fin M) R) (B : HyperVec R N M) :
    c • (α ᵥ× B) = (c • α) ᵥ× B := by ext i j₁ j₂; simp

/-- Rescaling identity `(g⁻¹ ᵥ× W) ⋆ₕ (V ×ᵥ g) = g⁻¹ * (W ⋆ₕ V) * g`. -/
theorem rescaling_starHyperVecInner (g : Matrix (Fin M) (Fin M) R) (W V : HyperVec R N M) :
    (g⁻¹ ᵥ× W) ⋆ₕ (V ×ᵥ g) = g⁻¹ * (W ⋆ₕ V) * g := by
  exact hyperVecMatLeft_starHyperVecInner_hyperVecMatRight g⁻¹ g W V

/-- Invertible rescaling preserves unit `⋆`-inner product:
`W ⋆ₕ V = 1 → (g⁻¹ ᵥ× W) ⋆ₕ (V ×ᵥ g) = 1`. -/
theorem rescaling_starHyperVecInner_eq_one {g : Matrix (Fin M) (Fin M) R} (hg : IsUnit g)
    {W V : HyperVec R N M} (hWV : W ⋆ₕ V = 1) : (g⁻¹ ᵥ× W) ⋆ₕ (V ×ᵥ g) = 1 := by
  rw [rescaling_starHyperVecInner, hWV, mul_one, inv_mul_of_isUnit hg]

/-- The right `M × M`-slice span `⟨V_1, …, V_n⟩ = { ∑ k, V k ×ᵥ η k }` as an `R`-submodule. -/
def rightHyperVecSpan (V : Fin n → HyperVec R N M) : Submodule R (HyperVec R N M) where
  carrier := { x | ∃ η : Fin n → Matrix (Fin M) (Fin M) R, x = ∑ k, V k ×ᵥ η k }
  zero_mem' := by exact ⟨0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨η₁, rfl⟩ ⟨η₂, rfl⟩
    exact ⟨η₁ + η₂, by simp [hyperVecMatRight_add, Finset.sum_add_distrib]⟩
  smul_mem' := by
    rintro c _ ⟨η, rfl⟩
    exact ⟨c • η, by simp [Finset.smul_sum, smul_hyperVecMatRight]⟩

@[simp] theorem mem_rightHyperVecSpan_iff {V : Fin n → HyperVec R N M} {x : HyperVec R N M} :
    x ∈ rightHyperVecSpan V ↔ ∃ η : Fin n → Matrix (Fin M) (Fin M) R, x = ∑ k, V k ×ᵥ η k := by rfl

/-- Every generator `V k` belongs to `rightHyperVecSpan V`. -/
theorem mem_rightHyperVecSpan_self (V : Fin n → HyperVec R N M) (k : Fin n) :
    V k ∈ rightHyperVecSpan V := by
  refine ⟨fun j ↦ if j = k then 1 else 0, ?_⟩
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk; simp [hjk]
  · intro hk; exact False.elim (hk (Finset.mem_univ k))

/-- Closure of `rightHyperVecSpan V` under right slice-matrix multiplication `· ×ᵥ α`. -/
theorem hyperVecMatRight_mem_rightHyperVecSpan {V : Fin n → HyperVec R N M} {x : HyperVec R N M}
    (hx : x ∈ rightHyperVecSpan V) (α : Matrix (Fin M) (Fin M) R) :
    x ×ᵥ α ∈ rightHyperVecSpan V := by
  rcases hx with ⟨η, rfl⟩
  exact ⟨fun k ↦ η k * α, by ext i j₁ j₂; simp [Finset.sum_apply, Finset.sum_mul, Matrix.mul_assoc]⟩

/-- Prefix monotonicity of `rightHyperVecSpan` along an `ℕ`-indexed sequence of hypervectors. -/
theorem rightHyperVecSpan_mono_nat (F : ℕ → HyperVec R N M) {m l : ℕ} (hml : m ≤ l) :
    rightHyperVecSpan (fun k : Fin m ↦ F k.1) ≤ rightHyperVecSpan (fun k : Fin l ↦ F k.1) := by
  induction hml with
  | refl => exact le_rfl
  | @step r _ ih =>
    exact ih.trans fun x ⟨η, hx⟩ ↦ ⟨Fin.snoc η 0, by rw [hx, Fin.sum_univ_castSucc]; simp⟩

/-- The left `M × M`-slice span `⟨W_1^D, …, W_n^D⟩ = { ∑ k, η k ᵥ× W k }` as an `R`-submodule. -/
def leftHyperVecSpan (W : Fin n → HyperVec R N M) : Submodule R (HyperVec R N M) where
  carrier := { x | ∃ η : Fin n → Matrix (Fin M) (Fin M) R, x = ∑ k, η k ᵥ× W k }
  zero_mem' := by exact ⟨0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨η₁, rfl⟩ ⟨η₂, rfl⟩
    exact ⟨η₁ + η₂, by simp [add_hyperVecMatLeft, Finset.sum_add_distrib]⟩
  smul_mem' := by
    rintro c _ ⟨η, rfl⟩
    exact ⟨c • η, by simp [Finset.smul_sum, smul_hyperVecMatLeft]⟩

@[simp] theorem mem_leftHyperVecSpan_iff {W : Fin n → HyperVec R N M} {x : HyperVec R N M} :
    x ∈ leftHyperVecSpan W ↔ ∃ η : Fin n → Matrix (Fin M) (Fin M) R, x = ∑ k, η k ᵥ× W k := by rfl

/-- Every generator `W k` belongs to `leftHyperVecSpan W`. -/
theorem mem_leftHyperVecSpan_self (W : Fin n → HyperVec R N M) (k : Fin n) :
    W k ∈ leftHyperVecSpan W := by
  refine ⟨fun j ↦ if j = k then 1 else 0, ?_⟩
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk; simp [hjk]
  · intro hk; exact False.elim (hk (Finset.mem_univ k))

/-- Closure of `leftHyperVecSpan W` under left slice-matrix multiplication `α ᵥ× ·`. -/
theorem hyperVecMatLeft_mem_leftHyperVecSpan {W : Fin n → HyperVec R N M} {x : HyperVec R N M}
    (hx : x ∈ leftHyperVecSpan W) (α : Matrix (Fin M) (Fin M) R) :
    α ᵥ× x ∈ leftHyperVecSpan W := by
  rcases hx with ⟨η, rfl⟩
  exact ⟨fun k ↦ α * η k, by ext i j₁ j₂; simp [Finset.sum_apply, Finset.mul_sum, Matrix.mul_assoc]⟩

/-- Prefix monotonicity of `leftHyperVecSpan` along an `ℕ`-indexed sequence of hypervectors. -/
theorem leftHyperVecSpan_mono_nat (F : ℕ → HyperVec R N M) {m l : ℕ} (hml : m ≤ l) :
    leftHyperVecSpan (fun k : Fin m ↦ F k.1) ≤ leftHyperVecSpan (fun k : Fin l ↦ F k.1) := by
  induction hml with
  | refl => exact le_rfl
  | @step r _ ih =>
    exact ih.trans fun x ⟨η, hx⟩ ↦ ⟨Fin.snoc η 0, by rw [hx, Fin.sum_univ_castSucc]; simp⟩

private lemma mul_C_mem_degreeLT {p : MatrixPoly R M} {m : ℕ}
    (hp : p ∈ Polynomial.degreeLT (Matrix (Fin M) (Fin M) R) m) (α : Matrix (Fin M) (Fin M) R) :
    p * Polynomial.C α ∈ Polynomial.degreeLT (Matrix (Fin M) (Fin M) R) m := by
  rw [Polynomial.mem_degreeLT] at hp ⊢
  exact (Polynomial.degree_mul_le p _).trans_lt
    (lt_of_le_of_lt (add_le_of_nonpos_right Polynomial.degree_C_le) hp)

private lemma X_mul_mem_degreeLT {p : MatrixPoly R M} {m : ℕ}
    (hp : p ∈ Polynomial.degreeLT (Matrix (Fin M) (Fin M) R) m) :
    Polynomial.X * p ∈ Polynomial.degreeLT (Matrix (Fin M) (Fin M) R) (m + 1) := by
  rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero] at hp ⊢
  rintro (_ | k) hk
  · omega
  · rw [Polynomial.coeff_X_mul]; exact hp k (by omega)

/-- The `n`-th primal Krylov-type tensor subspace `𝒦_n(𝒜, A) = { p(𝒜) ⋆ᵥ A | deg(p) < n }`. -/
def krylovSubspace (𝒜 : Tensor4 R N N M) (A : HyperVec R N M) (n : ℕ) :
    Submodule R (HyperVec R N M) where
  carrier :=
    { x | ∃ p ∈ Polynomial.degreeLT (Matrix (Fin M) (Fin M) R) n, polyTensorEval 𝒜 p ⋆ᵥ A = x }
  zero_mem' := by exact ⟨0, Submodule.zero_mem _, by simp⟩
  add_mem' := by
    rintro _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
    exact ⟨p + q, Submodule.add_mem _ hp hq, by rw [polyTensorEval_add, add_starTensorHyperVec]⟩
  smul_mem' := by
    rintro c _ ⟨p, hp, rfl⟩
    refine ⟨p * Polynomial.C (c • 1), mul_C_mem_degreeLT hp (c • 1), ?_⟩
    rw [polyTensorEval_mul_C, tensorMatRight_starTensorHyperVec]
    ext i j₁ j₂
    simp [Matrix.sum_apply, Finset.mul_sum]

@[simp] theorem mem_krylovSubspace_iff {𝒜 : Tensor4 R N N M} {A : HyperVec R N M} {n : ℕ}
    {x : HyperVec R N M} :
    x ∈ krylovSubspace 𝒜 A n ↔
      ∃ p ∈ Polynomial.degreeLT (Matrix (Fin M) (Fin M) R) n, polyTensorEval 𝒜 p ⋆ᵥ A = x := by
  rfl

/-- Monotonicity of `krylovSubspace 𝒜 A n` in `n`. -/
theorem krylovSubspace_mono {𝒜 : Tensor4 R N N M} {A : HyperVec R N M} {m n : ℕ} (hmn : m ≤ n) :
    krylovSubspace 𝒜 A m ≤ krylovSubspace 𝒜 A n := by
  rintro _ ⟨p, hp, rfl⟩; exact ⟨p, Polynomial.degreeLT_mono hmn hp, rfl⟩

/-- Left `⋆`-multiplication by `𝒜` maps `krylovSubspace 𝒜 A m` into `krylovSubspace 𝒜 A (m + 1)`. -/
theorem starTensorHyperVec_mem_krylovSubspace_succ {𝒜 : Tensor4 R N N M} {A x : HyperVec R N M}
    {m : ℕ} (hx : x ∈ krylovSubspace 𝒜 A m) : 𝒜 ⋆ᵥ x ∈ krylovSubspace 𝒜 A (m + 1) := by
  rcases hx with ⟨p, hp, rfl⟩
  exact ⟨Polynomial.X * p, X_mul_mem_degreeLT hp,
    by rw [polyTensorEval_X_mul, starTensorHyperVec_assoc]⟩

/-- Identification of `krylovSubspace 𝒜 (a ⊗ᵢ 1) n` with the right slice-matrix span of
`starTensorPow 𝒜 k ⋆ᵥ (a ⊗ᵢ 1)` (`0 ≤ k < n`). -/
theorem krylovSubspace_vecToHyperVec_eq_rightHyperVecSpan
    (𝒜 : Tensor4 R N N M) (a : Fin N → R) (n : ℕ) :
    krylovSubspace 𝒜 (a ⊗ᵢ (1 : Matrix (Fin M) (Fin M) R)) n =
      rightHyperVecSpan (fun k : Fin n ↦ starTensorPow 𝒜 k.1 ⋆ᵥ (a ⊗ᵢ 1)) := by
  ext x; simp only [mem_krylovSubspace_iff, mem_rightHyperVecSpan_iff]; constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨fun k ↦ p.coeff k.1, by
      rw [polyTensorEval_eq_sum_range 𝒜 hp, sum_starTensorPow_tensorMatRight_vecToHyperVec,
        ← Fin.sum_univ_eq_sum_range]⟩
  · rintro ⟨η, rfl⟩
    refine ⟨∑ k : Fin n, Polynomial.monomial k.1 (η k),
      Submodule.sum_mem _ fun k _ ↦ Polynomial.monomial_coe_mem_degreeLT k (η k), ?_⟩
    rw [polyTensorEval_finset_sum, sum_starTensorHyperVec]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [polyTensorEval_monomial, starTensorHyperVec_tensorMatRight_vecToHyperVec]

end KrylovCommRing

section DualKrylovStarRing

variable {R : Type*} [CommRing R] [StarRing R] {N M : ℕ}

/-- The `n`-th dual Krylov-type tensor subspace `𝒦_n^D(B^D, 𝒜) = { B^D ᵥ⋆ p^D(𝒜) | deg(p) < n }`. -/
def dualKrylovSubspace (B : HyperVec R N M) (𝒜 : Tensor4 R N N M) (n : ℕ) :
    Submodule R (HyperVec R N M) where
  carrier :=
    { x | ∃ p ∈ Polynomial.degreeLT (Matrix (Fin M) (Fin M) R) n,
        B ᵥ⋆ dualPolyTensorEval 𝒜 p = x }
  zero_mem' := by exact ⟨0, Submodule.zero_mem _, by simp⟩
  add_mem' := by
    rintro _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
    exact ⟨p + q, Submodule.add_mem _ hp hq, by rw [dualPolyTensorEval_add, starHyperVecTensor_add]⟩
  smul_mem' := by
    rintro c _ ⟨p, hp, rfl⟩
    refine ⟨p * Polynomial.C (star c • 1), mul_C_mem_degreeLT hp (star c • 1), ?_⟩
    rw [dualPolyTensorEval_mul_C, Matrix.conjTranspose_smul, star_star, Matrix.conjTranspose_one,
      starHyperVecTensor_tensorMatLeft]
    ext i j₁ j₂
    simp [Matrix.sum_apply, Finset.mul_sum]

@[simp] theorem mem_dualKrylovSubspace_iff {B : HyperVec R N M} {𝒜 : Tensor4 R N N M} {n : ℕ}
    {x : HyperVec R N M} :
    x ∈ dualKrylovSubspace B 𝒜 n ↔
      ∃ p ∈ Polynomial.degreeLT (Matrix (Fin M) (Fin M) R) n, B ᵥ⋆ dualPolyTensorEval 𝒜 p = x := by
  rfl

/-- Monotonicity of `dualKrylovSubspace B 𝒜 n` in `n`. -/
theorem dualKrylovSubspace_mono {B : HyperVec R N M} {𝒜 : Tensor4 R N N M} {m n : ℕ}
    (hmn : m ≤ n) : dualKrylovSubspace B 𝒜 m ≤ dualKrylovSubspace B 𝒜 n := by
  rintro _ ⟨p, hp, rfl⟩; exact ⟨p, Polynomial.degreeLT_mono hmn hp, rfl⟩

/-- Right `⋆`-multiplication by `𝒜` maps `dualKrylovSubspace B 𝒜 m` into
`dualKrylovSubspace B 𝒜 (m + 1)`. -/
theorem starHyperVecTensor_mem_dualKrylovSubspace_succ {B x : HyperVec R N M} {𝒜 : Tensor4 R N N M}
    {m : ℕ} (hx : x ∈ dualKrylovSubspace B 𝒜 m) : x ᵥ⋆ 𝒜 ∈ dualKrylovSubspace B 𝒜 (m + 1) := by
  rcases hx with ⟨p, hp, rfl⟩
  exact ⟨Polynomial.X * p, X_mul_mem_degreeLT hp,
    by rw [dualPolyTensorEval_X_mul, starHyperVecTensor_assoc]⟩

/-- Identification of `dualKrylovSubspace (dualVecToHyperVec b 1) 𝒜 n` with the left slice-matrix
span of `dualVecToHyperVec b 1 ᵥ⋆ starTensorPow 𝒜 k` (`0 ≤ k < n`). -/
theorem dualKrylovSubspace_dualVecToHyperVec_eq_leftHyperVecSpan
    (b : Fin N → R) (𝒜 : Tensor4 R N N M) (n : ℕ) :
    dualKrylovSubspace (dualVecToHyperVec b (1 : Matrix (Fin M) (Fin M) R)) 𝒜 n =
      leftHyperVecSpan (fun k : Fin n ↦ dualVecToHyperVec b 1 ᵥ⋆ starTensorPow 𝒜 k.1) := by
  ext x; simp only [mem_dualKrylovSubspace_iff, mem_leftHyperVecSpan_iff]; constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨fun k ↦ (p.coeff k.1)ᴴ, by
      rw [dualPolyTensorEval_eq_sum_range 𝒜 hp, dualVecToHyperVec_sum_tensorMatLeft_starTensorPow,
        ← Fin.sum_univ_eq_sum_range]⟩
  · rintro ⟨η, rfl⟩
    refine ⟨∑ k : Fin n, Polynomial.monomial k.1 (η k)ᴴ,
      Submodule.sum_mem _ fun k _ ↦ Polynomial.monomial_coe_mem_degreeLT k (η k)ᴴ, ?_⟩
    rw [dualPolyTensorEval_finset_sum, starHyperVecTensor_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [dualPolyTensorEval_monomial, Matrix.conjTranspose_conjTranspose,
        starHyperVecTensor_dualVecToHyperVec_tensorMatLeft]

end DualKrylovStarRing

end Papers.arxiv_2206_03730

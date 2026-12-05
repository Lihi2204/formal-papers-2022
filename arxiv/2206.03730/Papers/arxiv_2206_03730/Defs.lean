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

public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Tensor Carriers, Operations, and Block Matrix Flattenings

This file defines the 4-mode tensor and 3-mode hypervector carriers, coordinate-array and
block-matrix flattenings, and the six tensor-matrix-vector product families introduced in
Section 2 of `arXiv:2206.03730v1`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2206_03730.Tensor4`, `Papers.arxiv_2206_03730.HyperVec`: 4-mode tensors
  `Matrix (Fin N₁) (Fin N₂) (Matrix (Fin M) (Fin M) R)` and 3-mode hypervectors
  `Fin N → Matrix (Fin M) (Fin M) R`.
* `Papers.arxiv_2206_03730.toArray4Equiv`, `Papers.arxiv_2206_03730.toArray3Equiv`:
  equivalences with 4-way and 3-way coordinate arrays.
* `Papers.arxiv_2206_03730.blockMatrixEquiv`, `Papers.arxiv_2206_03730.blockMatrixRingEquiv`,
  `Papers.arxiv_2206_03730.hyperVecBlockEquiv`,
  `Papers.arxiv_2206_03730.hyperVecDualBlockEquiv`: linear and ring equivalences identifying
  4-mode tensors and 3-mode hypervectors with flattened block matrices.
* `Papers.arxiv_2206_03730.starTensorMul` (`⋆ₜ`), `Papers.arxiv_2206_03730.starTensorId`,
  `Papers.arxiv_2206_03730.starTensorPow`, `Papers.arxiv_2206_03730.starTensorHyperVec` (`⋆ᵥ`),
  `Papers.arxiv_2206_03730.starHyperVecTensor` (`ᵥ⋆`),
  `Papers.arxiv_2206_03730.starHyperVecInner` (`⋆ₕ`): the tensor-tensor, tensor-hypervector,
  dual hypervector-tensor, and hypervector inner `⋆`-products together with the `⋆`-identity and
  `⋆`-powers.
* `Papers.arxiv_2206_03730.tensorMatRight` (`×ₜ`), `Papers.arxiv_2206_03730.tensorMatLeft`
  (`ₜ×`), `Papers.arxiv_2206_03730.hyperVecMatRight` (`×ᵥ`),
  `Papers.arxiv_2206_03730.hyperVecMatLeft` (`ᵥ×`): left and right slicewise `M × M` matrix
  actions on 4-mode tensors and 3-mode hypervectors.
* `Papers.arxiv_2206_03730.vecToHyperVec` (`⊗ᵢ`), `Papers.arxiv_2206_03730.dualVecToHyperVec`,
  `Papers.arxiv_2206_03730.vecToHyperVec_eq_kronecker_col`: lifting vectors and conjugated dual
  vectors to hypervectors and bridging to the matrix Kronecker product.

## Source correspondence

* Section 2 (`sec:pre`, Tables `tab:notation_summary` and `table:ops`, Definitions 1–6 including
  `def:THV` in `arXiv:2206.03730v1`): `Tensor4`, `HyperVec`, `toArray4Equiv`,
  `toArray3Equiv`, `blockMatrixEquiv`, `blockMatrixRingEquiv`, `hyperVecBlockEquiv`,
  `hyperVecDualBlockEquiv`, `starTensorMul`, `starTensorId`, `starTensorPow`,
  `starTensorHyperVec`, `starHyperVecTensor`, `starHyperVecInner`, `tensorMatRight`,
  `tensorMatLeft`, `hyperVecMatRight`, `hyperVecMatLeft`, `vecToHyperVec`, `dualVecToHyperVec`,
  `vecToHyperVec_eq_kronecker_col`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_03730

open scoped Matrix

/-! ### Carriers and Coordinate Array Equivalences -/

section Carriers

/-- A 4-mode tensor of shape `N₁ × N₂ × M × M` with entries in `R`, represented as an
`N₁ × N₂` matrix of `M × M` matrix slices. -/
abbrev Tensor4 (R : Type*) (N₁ N₂ M : ℕ) : Type _ :=
  Matrix (Fin N₁) (Fin N₂) (Matrix (Fin M) (Fin M) R)

/-- A 3-mode tensor (hypervector) of shape `N × M × M` with entries in `R`, represented as an
`N`-indexed family of `M × M` matrix slices. -/
abbrev HyperVec (R : Type*) (N M : ℕ) : Type _ :=
  Fin N → Matrix (Fin M) (Fin M) R

variable {R : Type*} {N₁ N₂ N M : ℕ}

/-- Equivalence between `Tensor4 R N₁ N₂ M` and 4-argument coordinate arrays
`Fin N₁ → Fin N₂ → Fin M → Fin M → R`. -/
def toArray4Equiv : Tensor4 R N₁ N₂ M ≃ (Fin N₁ → Fin N₂ → Fin M → Fin M → R) where
  toFun 𝒜 i₁ i₂ j₁ j₂ := 𝒜 i₁ i₂ j₁ j₂
  invFun f := Matrix.of fun i₁ i₂ ↦ Matrix.of (f i₁ i₂)
  left_inv _ := by rfl
  right_inv _ := by rfl

@[simp, grind =]
theorem toArray4Equiv_apply (𝒜 : Tensor4 R N₁ N₂ M) (i₁ : Fin N₁) (i₂ : Fin N₂) (j₁ j₂ : Fin M) :
    toArray4Equiv 𝒜 i₁ i₂ j₁ j₂ = 𝒜 i₁ i₂ j₁ j₂ := by rfl

@[simp, grind =]
theorem toArray4Equiv_symm_apply (f : Fin N₁ → Fin N₂ → Fin M → Fin M → R)
    (i₁ : Fin N₁) (i₂ : Fin N₂) (j₁ j₂ : Fin M) :
    toArray4Equiv.symm f i₁ i₂ j₁ j₂ = f i₁ i₂ j₁ j₂ := by rfl

/-- Equivalence between `HyperVec R N M` and 3-argument coordinate arrays
`Fin N → Fin M → Fin M → R`. -/
def toArray3Equiv : HyperVec R N M ≃ (Fin N → Fin M → Fin M → R) where
  toFun A i j₁ j₂ := A i j₁ j₂
  invFun f i := Matrix.of (f i)
  left_inv _ := by rfl
  right_inv _ := by rfl

@[simp, grind =]
theorem toArray3Equiv_apply (A : HyperVec R N M) (i : Fin N) (j₁ j₂ : Fin M) :
    toArray3Equiv A i j₁ j₂ = A i j₁ j₂ := by rfl

@[simp, grind =]
theorem toArray3Equiv_symm_apply (f : Fin N → Fin M → Fin M → R) (i : Fin N) (j₁ j₂ : Fin M) :
    toArray3Equiv.symm f i j₁ j₂ = f i j₁ j₂ := by rfl

end Carriers

/-! ### Block Matrix Flattenings and Operations over a Semiring -/

section Semiring

variable {R : Type*} [Semiring R] {N₁ N₂ N₃ N M : ℕ}

/-- Linear equivalence flattening a 4-mode tensor `Tensor4 R N₁ N₂ M` into an `(N₁ M) × (N₂ M)`
block matrix indexed by `(Fin N₁ × Fin M) × (Fin N₂ × Fin M)`. -/
def blockMatrixEquiv : Tensor4 R N₁ N₂ M ≃ₗ[R] Matrix (Fin N₁ × Fin M) (Fin N₂ × Fin M) R where
  toFun 𝒜 := Matrix.of fun p q ↦ 𝒜 p.1 q.1 p.2 q.2
  invFun B := Matrix.of fun i₁ i₂ ↦ Matrix.of fun j₁ j₂ ↦ B (i₁, j₁) (i₂, j₂)
  left_inv _ := by rfl
  right_inv _ := by rfl
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl

@[simp, grind =]
theorem blockMatrixEquiv_apply (𝒜 : Tensor4 R N₁ N₂ M) (p : Fin N₁ × Fin M) (q : Fin N₂ × Fin M) :
    blockMatrixEquiv 𝒜 p q = 𝒜 p.1 q.1 p.2 q.2 := by rfl

@[simp, grind =]
theorem blockMatrixEquiv_symm_apply (B : Matrix (Fin N₁ × Fin M) (Fin N₂ × Fin M) R)
    (i₁ : Fin N₁) (i₂ : Fin N₂) (j₁ j₂ : Fin M) :
    blockMatrixEquiv.symm B i₁ i₂ j₁ j₂ = B (i₁, j₁) (i₂, j₂) := by rfl

/-- Linear equivalence flattening a 3-mode hypervector `HyperVec R N M` into an `(N M) × M`
block column matrix indexed by `(Fin N × Fin M) × Fin M`. -/
def hyperVecBlockEquiv : HyperVec R N M ≃ₗ[R] Matrix (Fin N × Fin M) (Fin M) R where
  toFun A := Matrix.of fun p j₂ ↦ A p.1 p.2 j₂
  invFun B i := Matrix.of fun j₁ j₂ ↦ B (i, j₁) j₂
  left_inv _ := by rfl
  right_inv _ := by rfl
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl

@[simp, grind =]
theorem hyperVecBlockEquiv_apply (A : HyperVec R N M) (p : Fin N × Fin M) (j₂ : Fin M) :
    hyperVecBlockEquiv A p j₂ = A p.1 p.2 j₂ := by rfl

@[simp, grind =]
theorem hyperVecBlockEquiv_symm_apply (B : Matrix (Fin N × Fin M) (Fin M) R)
    (i : Fin N) (j₁ j₂ : Fin M) :
    hyperVecBlockEquiv.symm B i j₁ j₂ = B (i, j₁) j₂ := by rfl

/-- Linear equivalence flattening a dual 3-mode hypervector `HyperVec R N M` into an `M × (N M)`
block row matrix indexed by `Fin M × (Fin N × Fin M)`. -/
def hyperVecDualBlockEquiv : HyperVec R N M ≃ₗ[R] Matrix (Fin M) (Fin N × Fin M) R where
  toFun B := Matrix.of fun j₁ q ↦ B q.1 j₁ q.2
  invFun C i := Matrix.of fun j₁ j₂ ↦ C j₁ (i, j₂)
  left_inv _ := by rfl
  right_inv _ := by rfl
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl

@[simp, grind =]
theorem hyperVecDualBlockEquiv_apply (B : HyperVec R N M) (j₁ : Fin M) (q : Fin N × Fin M) :
    hyperVecDualBlockEquiv B j₁ q = B q.1 j₁ q.2 := by rfl

@[simp, grind =]
theorem hyperVecDualBlockEquiv_symm_apply (C : Matrix (Fin M) (Fin N × Fin M) R)
    (i : Fin N) (j₁ j₂ : Fin M) :
    hyperVecDualBlockEquiv.symm C i j₁ j₂ = C j₁ (i, j₂) := by rfl

/-- The `⋆`-product of compatible 4-mode tensors `𝒜 : Tensor4 R N₁ N₂ M` and
`ℬ : Tensor4 R N₂ N₃ M`, contracting the shared mode `Fin N₂` via `M × M` matrix multiplication. -/
def starTensorMul (𝒜 : Tensor4 R N₁ N₂ M) (ℬ : Tensor4 R N₂ N₃ M) : Tensor4 R N₁ N₃ M :=
  𝒜 * ℬ

/-- Scoped notation `𝒜 ⋆ₜ ℬ` for the 4-mode tensor `⋆`-product `starTensorMul`. -/
scoped infixl:70 " ⋆ₜ " => starTensorMul

theorem starTensorMul_def (𝒜 : Tensor4 R N₁ N₂ M) (ℬ : Tensor4 R N₂ N₃ M) :
    starTensorMul 𝒜 ℬ = 𝒜 * ℬ := by rfl

@[simp, grind =]
theorem starTensorMul_apply (𝒜 : Tensor4 R N₁ N₂ M) (ℬ : Tensor4 R N₂ N₃ M)
    (i₁ : Fin N₁) (i₂ : Fin N₃) :
    (𝒜 ⋆ₜ ℬ) i₁ i₂ = ∑ k : Fin N₂, 𝒜 i₁ k * ℬ k i₂ := by exact Matrix.mul_apply

/-- The 4-mode `⋆`-identity tensor `ℐ_*` of shape `N × N × M × M`, with `M × M` identity slices on
the diagonal `i₁ = i₂` and zero slices off the diagonal. -/
def starTensorId (N M : ℕ) : Tensor4 R N N M := 1

theorem starTensorId_def (N M : ℕ) : (starTensorId N M : Tensor4 R N N M) = 1 := by rfl

@[simp, grind =]
theorem starTensorId_apply (N M : ℕ) (i₁ i₂ : Fin N) :
    (starTensorId N M : Tensor4 R N N M) i₁ i₂ = if i₁ = i₂ then 1 else 0 := by
  exact Matrix.one_apply

theorem starTensorId_apply_same (N M : ℕ) (i : Fin N) :
    (starTensorId N M : Tensor4 R N N M) i i = 1 := by simp

theorem starTensorId_apply_of_ne (N M : ℕ) {i₁ i₂ : Fin N} (h : i₁ ≠ i₂) :
    (starTensorId N M : Tensor4 R N N M) i₁ i₂ = 0 := by simp [h]

/-- The `k`-th `⋆`-power `𝒜^{k_*}` of a square-outer-mode tensor `𝒜 : Tensor4 R N N M`. -/
def starTensorPow (𝒜 : Tensor4 R N N M) (k : ℕ) : Tensor4 R N N M := 𝒜 ^ k

theorem starTensorPow_def (𝒜 : Tensor4 R N N M) (k : ℕ) : starTensorPow 𝒜 k = 𝒜 ^ k := by rfl

@[simp, grind =]
theorem starTensorPow_zero (𝒜 : Tensor4 R N N M) : starTensorPow 𝒜 0 = starTensorId N M := by rfl

@[simp, grind =]
theorem starTensorPow_one (𝒜 : Tensor4 R N N M) : starTensorPow 𝒜 1 = 𝒜 := by exact pow_one 𝒜

theorem starTensorPow_succ (𝒜 : Tensor4 R N N M) (k : ℕ) :
    starTensorPow 𝒜 (k + 1) = starTensorPow 𝒜 k ⋆ₜ 𝒜 := by exact pow_succ 𝒜 k

theorem starTensorPow_succ' (𝒜 : Tensor4 R N N M) (k : ℕ) :
    starTensorPow 𝒜 (k + 1) = 𝒜 ⋆ₜ starTensorPow 𝒜 k := by exact pow_succ' 𝒜 k

theorem starTensorPow_add (𝒜 : Tensor4 R N N M) (j k : ℕ) :
    starTensorPow 𝒜 (j + k) = starTensorPow 𝒜 j ⋆ₜ starTensorPow 𝒜 k := by exact pow_add 𝒜 j k

/-- Right tensor-hypervector `⋆`-product `𝒜 ⋆ᵥ A`, contracting `Fin N₂` via `M × M` matrix
multiplication `(𝒜 ⋆ᵥ A) i₁ = ∑ k, 𝒜 i₁ k * A k`. -/
def starTensorHyperVec (𝒜 : Tensor4 R N₁ N₂ M) (A : HyperVec R N₂ M) : HyperVec R N₁ M :=
  𝒜 *ᵥ A

/-- Scoped notation `𝒜 ⋆ᵥ A` for the right tensor-hypervector `⋆`-product. -/
scoped infixr:73 " ⋆ᵥ " => starTensorHyperVec

theorem starTensorHyperVec_def (𝒜 : Tensor4 R N₁ N₂ M) (A : HyperVec R N₂ M) :
    starTensorHyperVec 𝒜 A = 𝒜 *ᵥ A := by rfl

@[simp, grind =]
theorem starTensorHyperVec_apply (𝒜 : Tensor4 R N₁ N₂ M) (A : HyperVec R N₂ M) (i₁ : Fin N₁) :
    (𝒜 ⋆ᵥ A) i₁ = ∑ k : Fin N₂, 𝒜 i₁ k * A k := by rfl

/-- Left (dual) hypervector-tensor `⋆`-product `B ᵥ⋆ 𝒜`, contracting `Fin N₁` via `M × M` matrix
multiplication `(B ᵥ⋆ 𝒜) i₂ = ∑ k, B k * 𝒜 k i₂`. -/
def starHyperVecTensor (B : HyperVec R N₁ M) (𝒜 : Tensor4 R N₁ N₂ M) : HyperVec R N₂ M :=
  B ᵥ* 𝒜

/-- Scoped notation `B ᵥ⋆ 𝒜` for the left hypervector-tensor `⋆`-product. -/
scoped infixl:73 " ᵥ⋆ " => starHyperVecTensor

theorem starHyperVecTensor_def (B : HyperVec R N₁ M) (𝒜 : Tensor4 R N₁ N₂ M) :
    starHyperVecTensor B 𝒜 = B ᵥ* 𝒜 := by rfl

@[simp, grind =]
theorem starHyperVecTensor_apply (B : HyperVec R N₁ M) (𝒜 : Tensor4 R N₁ N₂ M) (i₂ : Fin N₂) :
    (B ᵥ⋆ 𝒜) i₂ = ∑ k : Fin N₁, B k * 𝒜 k i₂ := by rfl

/-- Hypervector `M × M`-valued inner `⋆`-product `B ⋆ₕ A = ∑ k, B k * A k`. -/
def starHyperVecInner (B A : HyperVec R N M) : Matrix (Fin M) (Fin M) R :=
  B ⬝ᵥ A

/-- Scoped notation `B ⋆ₕ A` for the hypervector `⋆`-inner product. -/
scoped infixl:72 " ⋆ₕ " => starHyperVecInner

theorem starHyperVecInner_def (B A : HyperVec R N M) : starHyperVecInner B A = B ⬝ᵥ A := by rfl

theorem starHyperVecInner_eq_sum (B A : HyperVec R N M) :
    B ⋆ₕ A = ∑ k : Fin N, B k * A k := by rfl

@[simp, grind =]
theorem starHyperVecInner_apply (B A : HyperVec R N M) (j₁ j₂ : Fin M) :
    (B ⋆ₕ A) j₁ j₂ = ∑ k : Fin N, ∑ m : Fin M, B k j₁ m * A k m j₂ := by
  simp [starHyperVecInner_eq_sum, Matrix.sum_apply, Matrix.mul_apply]

/-- Right tensor-matrix product `𝒜 ×ₜ α`, multiplying every `(i₁, i₂)` slice on the right by `α`. -/
def tensorMatRight (𝒜 : Tensor4 R N₁ N₂ M) (α : Matrix (Fin M) (Fin M) R) : Tensor4 R N₁ N₂ M :=
  Matrix.of fun i₁ i₂ ↦ 𝒜 i₁ i₂ * α

/-- Scoped notation `𝒜 ×ₜ α` for the right tensor-matrix product. -/
scoped infixl:71 " ×ₜ " => tensorMatRight

theorem tensorMatRight_def (𝒜 : Tensor4 R N₁ N₂ M) (α : Matrix (Fin M) (Fin M) R) :
    tensorMatRight 𝒜 α = Matrix.of (fun i₁ i₂ ↦ 𝒜 i₁ i₂ * α) := by rfl

@[simp, grind =]
theorem tensorMatRight_apply (𝒜 : Tensor4 R N₁ N₂ M) (α : Matrix (Fin M) (Fin M) R)
    (i₁ : Fin N₁) (i₂ : Fin N₂) :
    (𝒜 ×ₜ α) i₁ i₂ = 𝒜 i₁ i₂ * α := by rfl

/-- Left tensor-matrix product `α ₜ× 𝒜`, multiplying every `(i₁, i₂)` slice on the left by `α`. -/
def tensorMatLeft (α : Matrix (Fin M) (Fin M) R) (𝒜 : Tensor4 R N₁ N₂ M) : Tensor4 R N₁ N₂ M :=
  Matrix.of fun i₁ i₂ ↦ α * 𝒜 i₁ i₂

/-- Scoped notation `α ₜ× 𝒜` for the left tensor-matrix product. -/
scoped infixr:71 " ₜ× " => tensorMatLeft

theorem tensorMatLeft_def (α : Matrix (Fin M) (Fin M) R) (𝒜 : Tensor4 R N₁ N₂ M) :
    tensorMatLeft α 𝒜 = Matrix.of (fun i₁ i₂ ↦ α * 𝒜 i₁ i₂) := by rfl

@[simp, grind =]
theorem tensorMatLeft_apply (α : Matrix (Fin M) (Fin M) R) (𝒜 : Tensor4 R N₁ N₂ M)
    (i₁ : Fin N₁) (i₂ : Fin N₂) :
    (α ₜ× 𝒜) i₁ i₂ = α * 𝒜 i₁ i₂ := by rfl

/-- Right hypervector-matrix product `A ×ᵥ α`, multiplying every slice `A i` on the right by `α`. -/
def hyperVecMatRight (A : HyperVec R N M) (α : Matrix (Fin M) (Fin M) R) : HyperVec R N M :=
  fun i ↦ A i * α

/-- Scoped notation `A ×ᵥ α` for the right hypervector-matrix product. -/
scoped infixl:71 " ×ᵥ " => hyperVecMatRight

theorem hyperVecMatRight_def (A : HyperVec R N M) (α : Matrix (Fin M) (Fin M) R) :
    hyperVecMatRight A α = fun i ↦ A i * α := by rfl

@[simp, grind =]
theorem hyperVecMatRight_apply (A : HyperVec R N M) (α : Matrix (Fin M) (Fin M) R) (i : Fin N) :
    (A ×ᵥ α) i = A i * α := by rfl

/-- Left hypervector-matrix product `α ᵥ× A`, multiplying every slice `A i` on the left by `α`. -/
def hyperVecMatLeft (α : Matrix (Fin M) (Fin M) R) (A : HyperVec R N M) : HyperVec R N M :=
  fun i ↦ α * A i

/-- Scoped notation `α ᵥ× A` for the left hypervector-matrix product. -/
scoped infixr:71 " ᵥ× " => hyperVecMatLeft

theorem hyperVecMatLeft_def (α : Matrix (Fin M) (Fin M) R) (A : HyperVec R N M) :
    hyperVecMatLeft α A = fun i ↦ α * A i := by rfl

@[simp, grind =]
theorem hyperVecMatLeft_apply (α : Matrix (Fin M) (Fin M) R) (A : HyperVec R N M) (i : Fin N) :
    (α ᵥ× A) i = α * A i := by rfl

/-- Vector-to-hypervector product `a ⊗ᵢ C`, lifting a vector `a : Fin N → R` and a slice matrix
`C : Matrix (Fin M) (Fin M) R` to the hypervector `fun i ↦ a i • C`. -/
def vecToHyperVec (a : Fin N → R) (C : Matrix (Fin M) (Fin M) R) : HyperVec R N M :=
  fun i ↦ a i • C

/-- Scoped notation `a ⊗ᵢ C` for the vector-to-hypervector product `vecToHyperVec`. -/
scoped infixr:74 " ⊗ᵢ " => vecToHyperVec

theorem vecToHyperVec_def (a : Fin N → R) (C : Matrix (Fin M) (Fin M) R) :
    vecToHyperVec a C = fun i ↦ a i • C := by rfl

@[simp, grind =]
theorem vecToHyperVec_apply (a : Fin N → R) (C : Matrix (Fin M) (Fin M) R) (i : Fin N) :
    (a ⊗ᵢ C) i = a i • C := by rfl

/-- Dual vector-to-hypervector product, lifting a vector `b : Fin N → R` via `star` and a slice
matrix `C : Matrix (Fin M) (Fin M) R` to the hypervector `fun i ↦ star (b i) • C`. -/
def dualVecToHyperVec [Star R] (b : Fin N → R) (C : Matrix (Fin M) (Fin M) R) : HyperVec R N M :=
  fun i ↦ star (b i) • C

theorem dualVecToHyperVec_def [Star R] (b : Fin N → R) (C : Matrix (Fin M) (Fin M) R) :
    dualVecToHyperVec b C = fun i ↦ star (b i) • C := by rfl

@[simp, grind =]
theorem dualVecToHyperVec_apply [Star R] (b : Fin N → R) (C : Matrix (Fin M) (Fin M) R)
    (i : Fin N) :
    dualVecToHyperVec b C i = star (b i) • C := by rfl

theorem dualVecToHyperVec_eq_vecToHyperVec_star [Star R] (b : Fin N → R)
    (C : Matrix (Fin M) (Fin M) R) :
    dualVecToHyperVec b C = star b ⊗ᵢ C := by rfl

/-! ### Compatibility of Block Matrix Flattenings with Products and Kronecker Product -/

/-- Block flattening sends the tensor `⋆`-product `𝒜 ⋆ₜ ℬ` to ordinary matrix multiplication. -/
@[simp, grind =]
theorem blockMatrixEquiv_starTensorMul (𝒜 : Tensor4 R N₁ N₂ M) (ℬ : Tensor4 R N₂ N₃ M) :
    blockMatrixEquiv (𝒜 ⋆ₜ ℬ) = blockMatrixEquiv 𝒜 * blockMatrixEquiv ℬ := by
  ext ⟨i₁, j₁⟩ ⟨i₃, j₂⟩
  simp [Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]

@[simp]
theorem blockMatrixEquiv_mul (𝒜 : Tensor4 R N₁ N₂ M) (ℬ : Tensor4 R N₂ N₃ M) :
    blockMatrixEquiv (𝒜 * ℬ) = blockMatrixEquiv 𝒜 * blockMatrixEquiv ℬ := by
  exact blockMatrixEquiv_starTensorMul 𝒜 ℬ

/-- Block flattening sends the `⋆`-identity tensor `starTensorId N M` to the `(N M) × (N M)`
identity matrix. -/
@[simp, grind =]
theorem blockMatrixEquiv_starTensorId (N M : ℕ) :
    blockMatrixEquiv (starTensorId N M : Tensor4 R N N M) = 1 := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  by_cases hi : i₁ = i₂ <;> simp [hi, Matrix.one_apply]

@[simp]
theorem blockMatrixEquiv_one (N M : ℕ) : blockMatrixEquiv (1 : Tensor4 R N N M) = 1 := by
  exact blockMatrixEquiv_starTensorId N M

/-- Ring equivalence identifying the square 4-mode tensor `⋆`-algebra `Tensor4 R N N M` with the
ring of `(N M) × (N M)` block matrices `Matrix (Fin N × Fin M) (Fin N × Fin M) R`. -/
def blockMatrixRingEquiv : Tensor4 R N N M ≃+* Matrix (Fin N × Fin M) (Fin N × Fin M) R where
  __ := (blockMatrixEquiv : Tensor4 R N N M ≃ₗ[R] Matrix (Fin N × Fin M) (Fin N × Fin M) R)
  map_mul' := by exact blockMatrixEquiv_mul

@[simp, grind =]
theorem blockMatrixRingEquiv_apply (𝒜 : Tensor4 R N N M) :
    blockMatrixRingEquiv 𝒜 = blockMatrixEquiv 𝒜 := by rfl

@[simp, grind =]
theorem blockMatrixRingEquiv_symm_apply (B : Matrix (Fin N × Fin M) (Fin N × Fin M) R) :
    blockMatrixRingEquiv.symm B = blockMatrixEquiv.symm B := by rfl

@[simp, grind =]
theorem blockMatrixEquiv_starTensorPow (𝒜 : Tensor4 R N N M) (k : ℕ) :
    blockMatrixEquiv (starTensorPow 𝒜 k) = blockMatrixEquiv 𝒜 ^ k := by
  simpa only [starTensorPow_def, blockMatrixRingEquiv_apply] using map_pow blockMatrixRingEquiv 𝒜 k

/-- Block flattening sends `𝒜 ⋆ᵥ A` to the matrix product of `blockMatrixEquiv 𝒜` and
`hyperVecBlockEquiv A`. -/
@[simp, grind =]
theorem hyperVecBlockEquiv_starTensorHyperVec (𝒜 : Tensor4 R N₁ N₂ M) (A : HyperVec R N₂ M) :
    hyperVecBlockEquiv (𝒜 ⋆ᵥ A) = blockMatrixEquiv 𝒜 * hyperVecBlockEquiv A := by
  ext ⟨i₁, j₁⟩ j₂
  simp [Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]

/-- Block flattening sends `A ×ᵥ α` to right matrix multiplication `hyperVecBlockEquiv A * α`. -/
@[simp, grind =]
theorem hyperVecBlockEquiv_hyperVecMatRight (A : HyperVec R N M) (α : Matrix (Fin M) (Fin M) R) :
    hyperVecBlockEquiv (A ×ᵥ α) = hyperVecBlockEquiv A * α := by
  ext ⟨i, j₁⟩ j₂
  simp [Matrix.mul_apply]

/-- Dual block flattening sends `B ᵥ⋆ 𝒜` to the matrix product of `hyperVecDualBlockEquiv B` and
`blockMatrixEquiv 𝒜`. -/
@[simp, grind =]
theorem hyperVecDualBlockEquiv_starHyperVecTensor
    (B : HyperVec R N₁ M) (𝒜 : Tensor4 R N₁ N₂ M) :
    hyperVecDualBlockEquiv (B ᵥ⋆ 𝒜) = hyperVecDualBlockEquiv B * blockMatrixEquiv 𝒜 := by
  ext j₁ ⟨i₂, j₂⟩
  simp [Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]

/-- Dual block flattening sends `α ᵥ× B` to left matrix multiplication
`α * hyperVecDualBlockEquiv B`. -/
@[simp, grind =]
theorem hyperVecDualBlockEquiv_hyperVecMatLeft
    (α : Matrix (Fin M) (Fin M) R) (B : HyperVec R N M) :
    hyperVecDualBlockEquiv (α ᵥ× B) = α * hyperVecDualBlockEquiv B := by
  ext j₁ ⟨i, j₂⟩
  simp [Matrix.mul_apply]

/-- Block flattening sends the hypervector `⋆`-inner product `B ⋆ₕ A` to the matrix product
`hyperVecDualBlockEquiv B * hyperVecBlockEquiv A`. -/
theorem starHyperVecInner_eq_dualBlock_mul_block (B A : HyperVec R N M) :
    B ⋆ₕ A = hyperVecDualBlockEquiv B * hyperVecBlockEquiv A := by
  ext j₁ j₂
  simp [Matrix.mul_apply, Fintype.sum_prod_type]

/-- Rearranging `a ⊗ᵢ C` as an `(N M) × M` block matrix yields the Kronecker product of the single
column matrix `Matrix.replicateCol Unit a` with `C`. -/
theorem vecToHyperVec_eq_kronecker_col (a : Fin N → R) (C : Matrix (Fin M) (Fin M) R) :
    hyperVecBlockEquiv (a ⊗ᵢ C) =
      Matrix.reindex (.refl _) (Equiv.punitProd (Fin M))
        (Matrix.kronecker (Matrix.replicateCol Unit a) C) := by
  ext ⟨i, j₁⟩ j₂
  simp

/-- Rearranging `dualVecToHyperVec b C` as an `(N M) × M` block matrix yields the Kronecker product
of the conjugated column matrix `Matrix.replicateCol Unit (star b)` with `C`. -/
theorem dualVecToHyperVec_eq_kronecker_col [Star R] (b : Fin N → R) (C : Matrix (Fin M) (Fin M) R) :
    hyperVecBlockEquiv (dualVecToHyperVec b C) =
      Matrix.reindex (.refl _) (Equiv.punitProd (Fin M))
        (Matrix.kronecker (Matrix.replicateCol Unit (star b)) C) := by
  exact vecToHyperVec_eq_kronecker_col (star b) C

end Semiring

end Papers.arxiv_2206_03730

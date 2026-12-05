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

public import Papers.arxiv_2206_03730.Defs

/-!
# Associativity, Bimodule Laws, and Lifted-Vector Identities for the Tensor `⋆`-Algebra

This file proves the associativity of all tensor and hypervector `⋆`-products (Section 2 Lemma 1
and Appendix A.1 of `arXiv:2206.03730v1`), distributivity, identity, subtraction, and slice-matrix
bimodule compatibility laws, together with the slice-matrix commutativity and inner-product
identities for lifted hypervectors `a ⊗ᵢ I_M` and `b̄ ⊗ᵢ I_M` (Section 3.1), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2206_03730.starTensorHyperVec_assoc`,
  `Papers.arxiv_2206_03730.starTensorHyperVec_self_assoc`,
  `Papers.arxiv_2206_03730.starHyperVecTensor_assoc`,
  `Papers.arxiv_2206_03730.starHyperVec_assoc`,
  `Papers.arxiv_2206_03730.starTensorMul_assoc`: associativity of all tensor and hypervector
  `⋆`-products.
* `Papers.arxiv_2206_03730.starTensorMul_tensorMatRight`,
  `Papers.arxiv_2206_03730.tensorMatLeft_starTensorMul`,
  `Papers.arxiv_2206_03730.tensorMatRight_starTensorMul`,
  `Papers.arxiv_2206_03730.starTensorHyperVec_hyperVecMatRight`,
  `Papers.arxiv_2206_03730.hyperVecMatLeft_starHyperVecTensor`,
  `Papers.arxiv_2206_03730.hyperVecMatLeft_starHyperVecInner`,
  `Papers.arxiv_2206_03730.starHyperVecInner_hyperVecMatRight`: compatibility between `⋆`-products
  and `×`-matrix actions.
* `Papers.arxiv_2206_03730.starTensorHyperVec_tensorMatRight_vecToHyperVec`,
  `Papers.arxiv_2206_03730.sum_starTensorPow_tensorMatRight_vecToHyperVec`,
  `Papers.arxiv_2206_03730.starHyperVecTensor_dualVecToHyperVec_tensorMatLeft`,
  `Papers.arxiv_2206_03730.dualVecToHyperVec_sum_tensorMatLeft_starTensorPow`,
  `Papers.arxiv_2206_03730.starHyperVecInner_dualVecToHyperVec_vecToHyperVec`: slice-matrix
  commutativity and sesquilinear inner-product laws for lifted vectors.

## Source correspondence

* Section 2 Lemma 1 (`lemma:properties_defintions1` in `arXiv:2206.03730v1`) and Appendix A.1
  (`app:assoc`): `starTensorHyperVec_self_assoc`, `starTensorHyperVec_assoc`,
  `starHyperVec_assoc`, `starTensorMul_assoc`, plus distributivity and `×`-action compatibility.
* Section 3.1 (`sec:KrylovSubspaces`, lines 295–300):
  `starTensorHyperVec_tensorMatRight_vecToHyperVec`,
  `sum_starTensorPow_tensorMatRight_vecToHyperVec`,
  `starHyperVecTensor_dualVecToHyperVec_tensorMatLeft`,
  `dualVecToHyperVec_sum_tensorMatLeft_starTensorPow`,
  `starHyperVecInner_dualVecToHyperVec_vecToHyperVec`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_03730

open scoped Matrix

/-! ### Associativity, Identity, Distributivity, and Bimodule Laws -/

section Semiring

variable {R : Type*} [Semiring R] {N₀ N₁ N₂ N₃ N M : ℕ}

/-- Right tensor-hypervector `⋆`-multiplication is associative:
`(𝒞 ⋆ₜ 𝒜) ⋆ᵥ A = 𝒞 ⋆ᵥ (𝒜 ⋆ᵥ A)`. -/
theorem starTensorHyperVec_assoc
    (𝒞 : Tensor4 R N₁ N₂ M) (𝒜 : Tensor4 R N₂ N₃ M) (A : HyperVec R N₃ M) :
    (𝒞 ⋆ₜ 𝒜) ⋆ᵥ A = 𝒞 ⋆ᵥ (𝒜 ⋆ᵥ A) := by
  simp only [starTensorHyperVec_def, starTensorMul_def, Matrix.mulVec_mulVec]

/-- Self-product specialization of tensor-hypervector `⋆`-associativity:
`(𝒜 ⋆ₜ 𝒜) ⋆ᵥ A = 𝒜 ⋆ᵥ (𝒜 ⋆ᵥ A)`. -/
theorem starTensorHyperVec_self_assoc (𝒜 : Tensor4 R N₁ N₁ M) (A : HyperVec R N₁ M) :
    (𝒜 ⋆ₜ 𝒜) ⋆ᵥ A = 𝒜 ⋆ᵥ (𝒜 ⋆ᵥ A) :=
  starTensorHyperVec_assoc 𝒜 𝒜 A

/-- Left hypervector-tensor `⋆`-multiplication is associative:
`B ᵥ⋆ (𝒞 ⋆ₜ 𝒜) = (B ᵥ⋆ 𝒞) ᵥ⋆ 𝒜`. -/
theorem starHyperVecTensor_assoc
    (B : HyperVec R N₁ M) (𝒞 : Tensor4 R N₁ N₂ M) (𝒜 : Tensor4 R N₂ N₃ M) :
    B ᵥ⋆ (𝒞 ⋆ₜ 𝒜) = (B ᵥ⋆ 𝒞) ᵥ⋆ 𝒜 := by
  simp only [starHyperVecTensor_def, starTensorMul_def, Matrix.vecMul_vecMul]

/-- Associativity (adjoint compatibility) of the left and right tensor-hypervector `⋆`-actions with
the hypervector `⋆`-inner product: `(B ᵥ⋆ 𝒜) ⋆ₕ A = B ⋆ₕ (𝒜 ⋆ᵥ A)`. -/
theorem starHyperVec_assoc (B : HyperVec R N₁ M) (𝒜 : Tensor4 R N₁ N₂ M) (A : HyperVec R N₂ M) :
    (B ᵥ⋆ 𝒜) ⋆ₕ A = B ⋆ₕ (𝒜 ⋆ᵥ A) := by
  simp only [starHyperVecInner_def, starHyperVecTensor_def, starTensorHyperVec_def,
    Matrix.dotProduct_mulVec]

/-- Associativity of the 4-mode tensor `⋆`-product:
`(𝒞 ⋆ₜ 𝒜) ⋆ₜ ℬ = 𝒞 ⋆ₜ (𝒜 ⋆ₜ ℬ)`. -/
theorem starTensorMul_assoc
    (𝒞 : Tensor4 R N₀ N₁ M) (𝒜 : Tensor4 R N₁ N₂ M) (ℬ : Tensor4 R N₂ N₃ M) :
    (𝒞 ⋆ₜ 𝒜) ⋆ₜ ℬ = 𝒞 ⋆ₜ (𝒜 ⋆ₜ ℬ) := by
  simp only [starTensorMul_def, Matrix.mul_assoc]

@[simp, grind =]
theorem starTensorId_starTensorMul (𝒜 : Tensor4 R N₁ N₂ M) : starTensorId N₁ M ⋆ₜ 𝒜 = 𝒜 := by
  simp only [starTensorMul_def, starTensorId_def, Matrix.one_mul]

@[simp, grind =]
theorem starTensorMul_starTensorId (𝒜 : Tensor4 R N₁ N₂ M) : 𝒜 ⋆ₜ starTensorId N₂ M = 𝒜 := by
  simp only [starTensorMul_def, starTensorId_def, Matrix.mul_one]

@[simp, grind =]
theorem starTensorId_starTensorHyperVec (A : HyperVec R N M) : starTensorId N M ⋆ᵥ A = A := by
  simp only [starTensorHyperVec_def, starTensorId_def, Matrix.one_mulVec]

@[simp, grind =]
theorem starHyperVecTensor_starTensorId (B : HyperVec R N M) : B ᵥ⋆ starTensorId N M = B := by
  simp only [starHyperVecTensor_def, starTensorId_def, Matrix.vecMul_one]

@[simp, grind =]
theorem zero_starTensorMul (ℬ : Tensor4 R N₂ N₃ M) : (0 : Tensor4 R N₁ N₂ M) ⋆ₜ ℬ = 0 := by
  simp only [starTensorMul_def, Matrix.zero_mul]

@[simp, grind =]
theorem starTensorMul_zero (𝒜 : Tensor4 R N₁ N₂ M) : 𝒜 ⋆ₜ (0 : Tensor4 R N₂ N₃ M) = 0 := by
  simp only [starTensorMul_def, Matrix.mul_zero]

theorem add_starTensorMul (𝒜₁ 𝒜₂ : Tensor4 R N₁ N₂ M) (ℬ : Tensor4 R N₂ N₃ M) :
    (𝒜₁ + 𝒜₂) ⋆ₜ ℬ = 𝒜₁ ⋆ₜ ℬ + 𝒜₂ ⋆ₜ ℬ := by
  simp only [starTensorMul_def, Matrix.add_mul]

theorem starTensorMul_add (𝒜 : Tensor4 R N₁ N₂ M) (ℬ₁ ℬ₂ : Tensor4 R N₂ N₃ M) :
    𝒜 ⋆ₜ (ℬ₁ + ℬ₂) = 𝒜 ⋆ₜ ℬ₁ + 𝒜 ⋆ₜ ℬ₂ := by
  simp only [starTensorMul_def, Matrix.mul_add]

theorem sum_starTensorMul {ι : Type*}
    (s : Finset ι) (f : ι → Tensor4 R N₁ N₂ M) (ℬ : Tensor4 R N₂ N₃ M) :
    (∑ c ∈ s, f c) ⋆ₜ ℬ = ∑ c ∈ s, f c ⋆ₜ ℬ := by
  ext i₁ i₂ j₁ j₂
  simp only [starTensorMul_apply, Matrix.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem starTensorMul_sum {ι : Type*}
    (𝒜 : Tensor4 R N₁ N₂ M) (s : Finset ι) (f : ι → Tensor4 R N₂ N₃ M) :
    𝒜 ⋆ₜ (∑ c ∈ s, f c) = ∑ c ∈ s, 𝒜 ⋆ₜ f c := by
  ext i₁ i₂ j₁ j₂
  simp only [starTensorMul_apply, Matrix.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

@[simp, grind =]
theorem zero_starTensorHyperVec (A : HyperVec R N₂ M) : (0 : Tensor4 R N₁ N₂ M) ⋆ᵥ A = 0 := by
  simp only [starTensorHyperVec_def, Matrix.zero_mulVec]

@[simp, grind =]
theorem starTensorHyperVec_zero (𝒜 : Tensor4 R N₁ N₂ M) : 𝒜 ⋆ᵥ (0 : HyperVec R N₂ M) = 0 := by
  simp only [starTensorHyperVec_def, Matrix.mulVec_zero]

theorem add_starTensorHyperVec (𝒜₁ 𝒜₂ : Tensor4 R N₁ N₂ M) (A : HyperVec R N₂ M) :
    (𝒜₁ + 𝒜₂) ⋆ᵥ A = 𝒜₁ ⋆ᵥ A + 𝒜₂ ⋆ᵥ A := by
  simp only [starTensorHyperVec_def, Matrix.add_mulVec]

theorem starTensorHyperVec_add (𝒜 : Tensor4 R N₁ N₂ M) (A₁ A₂ : HyperVec R N₂ M) :
    𝒜 ⋆ᵥ (A₁ + A₂) = 𝒜 ⋆ᵥ A₁ + 𝒜 ⋆ᵥ A₂ := by
  simp only [starTensorHyperVec_def, Matrix.mulVec_add]

theorem sum_starTensorHyperVec {ι : Type*}
    (s : Finset ι) (f : ι → Tensor4 R N₁ N₂ M) (A : HyperVec R N₂ M) :
    (∑ c ∈ s, f c) ⋆ᵥ A = ∑ c ∈ s, f c ⋆ᵥ A := by
  ext i₁ j₁ j₂
  simp only [starTensorHyperVec_apply, Finset.sum_apply, Matrix.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem starTensorHyperVec_sum {ι : Type*}
    (𝒜 : Tensor4 R N₁ N₂ M) (s : Finset ι) (f : ι → HyperVec R N₂ M) :
    𝒜 ⋆ᵥ (∑ c ∈ s, f c) = ∑ c ∈ s, 𝒜 ⋆ᵥ f c := by
  ext i₁ j₁ j₂
  simp only [starTensorHyperVec_apply, Finset.sum_apply, Matrix.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

@[simp, grind =]
theorem zero_starHyperVecTensor (𝒜 : Tensor4 R N₁ N₂ M) : (0 : HyperVec R N₁ M) ᵥ⋆ 𝒜 = 0 := by
  simp only [starHyperVecTensor_def, Matrix.zero_vecMul]

@[simp, grind =]
theorem starHyperVecTensor_zero (B : HyperVec R N₁ M) : B ᵥ⋆ (0 : Tensor4 R N₁ N₂ M) = 0 := by
  simp only [starHyperVecTensor_def, Matrix.vecMul_zero]

theorem add_starHyperVecTensor (B₁ B₂ : HyperVec R N₁ M) (𝒜 : Tensor4 R N₁ N₂ M) :
    (B₁ + B₂) ᵥ⋆ 𝒜 = B₁ ᵥ⋆ 𝒜 + B₂ ᵥ⋆ 𝒜 := by
  simp only [starHyperVecTensor_def, Matrix.add_vecMul]

theorem starHyperVecTensor_add (B : HyperVec R N₁ M) (𝒜₁ 𝒜₂ : Tensor4 R N₁ N₂ M) :
    B ᵥ⋆ (𝒜₁ + 𝒜₂) = B ᵥ⋆ 𝒜₁ + B ᵥ⋆ 𝒜₂ := by
  simp only [starHyperVecTensor_def, Matrix.vecMul_add]

theorem starHyperVecTensor_sum {ι : Type*}
    (B : HyperVec R N₁ M) (s : Finset ι) (f : ι → Tensor4 R N₁ N₂ M) :
    B ᵥ⋆ (∑ c ∈ s, f c) = ∑ c ∈ s, B ᵥ⋆ f c := by
  ext i₂ j₁ j₂
  simp only [starHyperVecTensor_apply, Finset.sum_apply, Matrix.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem sum_starHyperVecTensor {ι : Type*}
    (s : Finset ι) (f : ι → HyperVec R N₁ M) (𝒜 : Tensor4 R N₁ N₂ M) :
    (∑ c ∈ s, f c) ᵥ⋆ 𝒜 = ∑ c ∈ s, f c ᵥ⋆ 𝒜 := by
  ext i₂ j₁ j₂
  simp only [starHyperVecTensor_apply, Finset.sum_apply, Matrix.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

@[simp, grind =]
theorem zero_starHyperVecInner (A : HyperVec R N M) : (0 : HyperVec R N M) ⋆ₕ A = 0 := by
  simp only [starHyperVecInner_def, zero_dotProduct]

@[simp, grind =]
theorem starHyperVecInner_zero (B : HyperVec R N M) : B ⋆ₕ (0 : HyperVec R N M) = 0 := by
  simp only [starHyperVecInner_def, dotProduct_zero]

theorem add_starHyperVecInner (B₁ B₂ A : HyperVec R N M) :
    (B₁ + B₂) ⋆ₕ A = B₁ ⋆ₕ A + B₂ ⋆ₕ A := by
  simp only [starHyperVecInner_def, add_dotProduct]

theorem starHyperVecInner_add (B A₁ A₂ : HyperVec R N M) :
    B ⋆ₕ (A₁ + A₂) = B ⋆ₕ A₁ + B ⋆ₕ A₂ := by
  simp only [starHyperVecInner_def, dotProduct_add]

theorem sum_starHyperVecInner {ι : Type*}
    (s : Finset ι) (f : ι → HyperVec R N M) (A : HyperVec R N M) :
    (∑ c ∈ s, f c) ⋆ₕ A = ∑ c ∈ s, f c ⋆ₕ A := by
  simp only [starHyperVecInner_def, sum_dotProduct]

theorem starHyperVecInner_sum {ι : Type*}
    (B : HyperVec R N M) (s : Finset ι) (f : ι → HyperVec R N M) :
    B ⋆ₕ (∑ c ∈ s, f c) = ∑ c ∈ s, B ⋆ₕ f c := by
  simp only [starHyperVecInner_def, dotProduct_sum]

@[simp, grind =]
theorem tensorMatRight_one (𝒜 : Tensor4 R N₁ N₂ M) :
    𝒜 ×ₜ (1 : Matrix (Fin M) (Fin M) R) = 𝒜 := by ext i₁ i₂ j₁ j₂; simp

@[simp, grind =]
theorem one_tensorMatLeft (𝒜 : Tensor4 R N₁ N₂ M) :
    (1 : Matrix (Fin M) (Fin M) R) ₜ× 𝒜 = 𝒜 := by ext i₁ i₂ j₁ j₂; simp

@[simp, grind =]
theorem zero_tensorMatRight (α : Matrix (Fin M) (Fin M) R) :
    (0 : Tensor4 R N₁ N₂ M) ×ₜ α = 0 := by ext i₁ i₂ j₁ j₂; simp

@[simp, grind =]
theorem tensorMatRight_zero (𝒜 : Tensor4 R N₁ N₂ M) :
    𝒜 ×ₜ (0 : Matrix (Fin M) (Fin M) R) = 0 := by ext i₁ i₂ j₁ j₂; simp

@[simp, grind =]
theorem zero_tensorMatLeft (𝒜 : Tensor4 R N₁ N₂ M) :
    (0 : Matrix (Fin M) (Fin M) R) ₜ× 𝒜 = 0 := by ext i₁ i₂ j₁ j₂; simp

@[simp, grind =]
theorem tensorMatLeft_zero (α : Matrix (Fin M) (Fin M) R) :
    α ₜ× (0 : Tensor4 R N₁ N₂ M) = 0 := by ext i₁ i₂ j₁ j₂; simp

theorem add_tensorMatRight (𝒜₁ 𝒜₂ : Tensor4 R N₁ N₂ M) (α : Matrix (Fin M) (Fin M) R) :
    (𝒜₁ + 𝒜₂) ×ₜ α = 𝒜₁ ×ₜ α + 𝒜₂ ×ₜ α := by ext i₁ i₂ j₁ j₂; simp [add_mul]

theorem tensorMatRight_add (𝒜 : Tensor4 R N₁ N₂ M) (α₁ α₂ : Matrix (Fin M) (Fin M) R) :
    𝒜 ×ₜ (α₁ + α₂) = 𝒜 ×ₜ α₁ + 𝒜 ×ₜ α₂ := by ext i₁ i₂ j₁ j₂; simp [mul_add]

theorem add_tensorMatLeft (α₁ α₂ : Matrix (Fin M) (Fin M) R) (𝒜 : Tensor4 R N₁ N₂ M) :
    (α₁ + α₂) ₜ× 𝒜 = α₁ ₜ× 𝒜 + α₂ ₜ× 𝒜 := by ext i₁ i₂ j₁ j₂; simp [add_mul]

theorem tensorMatLeft_add (α : Matrix (Fin M) (Fin M) R) (𝒜₁ 𝒜₂ : Tensor4 R N₁ N₂ M) :
    α ₜ× (𝒜₁ + 𝒜₂) = α ₜ× 𝒜₁ + α ₜ× 𝒜₂ := by ext i₁ i₂ j₁ j₂; simp [mul_add]

theorem tensorMatRight_tensorMatRight (𝒜 : Tensor4 R N₁ N₂ M) (α β : Matrix (Fin M) (Fin M) R) :
    (𝒜 ×ₜ α) ×ₜ β = 𝒜 ×ₜ (α * β) := by ext i₁ i₂ j₁ j₂; simp [Matrix.mul_assoc]

theorem tensorMatLeft_tensorMatLeft (α β : Matrix (Fin M) (Fin M) R) (𝒜 : Tensor4 R N₁ N₂ M) :
    α ₜ× (β ₜ× 𝒜) = (α * β) ₜ× 𝒜 := by ext i₁ i₂ j₁ j₂; simp [Matrix.mul_assoc]

theorem tensorMatLeft_tensorMatRight (α : Matrix (Fin M) (Fin M) R) (𝒜 : Tensor4 R N₁ N₂ M)
    (β : Matrix (Fin M) (Fin M) R) :
    (α ₜ× 𝒜) ×ₜ β = α ₜ× (𝒜 ×ₜ β) := by ext i₁ i₂ j₁ j₂; simp [Matrix.mul_assoc]

@[simp, grind =]
theorem hyperVecMatRight_one (A : HyperVec R N M) :
    A ×ᵥ (1 : Matrix (Fin M) (Fin M) R) = A := by ext i j₁ j₂; simp

@[simp, grind =]
theorem one_hyperVecMatLeft (A : HyperVec R N M) :
    (1 : Matrix (Fin M) (Fin M) R) ᵥ× A = A := by ext i j₁ j₂; simp

@[simp, grind =]
theorem zero_hyperVecMatRight (α : Matrix (Fin M) (Fin M) R) :
    (0 : HyperVec R N M) ×ᵥ α = 0 := by ext i j₁ j₂; simp

@[simp, grind =]
theorem hyperVecMatRight_zero (A : HyperVec R N M) :
    A ×ᵥ (0 : Matrix (Fin M) (Fin M) R) = 0 := by ext i j₁ j₂; simp

@[simp, grind =]
theorem zero_hyperVecMatLeft (A : HyperVec R N M) :
    (0 : Matrix (Fin M) (Fin M) R) ᵥ× A = 0 := by ext i j₁ j₂; simp

@[simp, grind =]
theorem hyperVecMatLeft_zero (α : Matrix (Fin M) (Fin M) R) :
    α ᵥ× (0 : HyperVec R N M) = 0 := by ext i j₁ j₂; simp

theorem add_hyperVecMatRight (A₁ A₂ : HyperVec R N M) (α : Matrix (Fin M) (Fin M) R) :
    (A₁ + A₂) ×ᵥ α = A₁ ×ᵥ α + A₂ ×ᵥ α := by ext i j₁ j₂; simp [add_mul]

theorem hyperVecMatRight_add (A : HyperVec R N M) (α₁ α₂ : Matrix (Fin M) (Fin M) R) :
    A ×ᵥ (α₁ + α₂) = A ×ᵥ α₁ + A ×ᵥ α₂ := by ext i j₁ j₂; simp [mul_add]

theorem add_hyperVecMatLeft (α₁ α₂ : Matrix (Fin M) (Fin M) R) (A : HyperVec R N M) :
    (α₁ + α₂) ᵥ× A = α₁ ᵥ× A + α₂ ᵥ× A := by ext i j₁ j₂; simp [add_mul]

theorem hyperVecMatLeft_add (α : Matrix (Fin M) (Fin M) R) (A₁ A₂ : HyperVec R N M) :
    α ᵥ× (A₁ + A₂) = α ᵥ× A₁ + α ᵥ× A₂ := by ext i j₁ j₂; simp [mul_add]

theorem hyperVecMatRight_hyperVecMatRight (A : HyperVec R N M) (α β : Matrix (Fin M) (Fin M) R) :
    (A ×ᵥ α) ×ᵥ β = A ×ᵥ (α * β) := by ext i j₁ j₂; simp [Matrix.mul_assoc]

theorem hyperVecMatLeft_hyperVecMatLeft (α β : Matrix (Fin M) (Fin M) R) (A : HyperVec R N M) :
    α ᵥ× (β ᵥ× A) = (α * β) ᵥ× A := by ext i j₁ j₂; simp [Matrix.mul_assoc]

theorem hyperVecMatLeft_hyperVecMatRight (α : Matrix (Fin M) (Fin M) R) (A : HyperVec R N M)
    (β : Matrix (Fin M) (Fin M) R) :
    (α ᵥ× A) ×ᵥ β = α ᵥ× (A ×ᵥ β) := by ext i j₁ j₂; simp [Matrix.mul_assoc]

/-- Right slice-matrix multiplication commutes with left `⋆`-tensor multiplication:
`(𝒜 ⋆ₜ ℬ) ×ₜ α = 𝒜 ⋆ₜ (ℬ ×ₜ α)`. -/
theorem starTensorMul_tensorMatRight (𝒜 : Tensor4 R N₁ N₂ M) (ℬ : Tensor4 R N₂ N₃ M)
    (α : Matrix (Fin M) (Fin M) R) :
    (𝒜 ⋆ₜ ℬ) ×ₜ α = 𝒜 ⋆ₜ (ℬ ×ₜ α) := by
  ext i₁ i₂ j₁ j₂; simp [Finset.sum_mul, Matrix.mul_assoc]

/-- Left slice-matrix multiplication commutes with right `⋆`-tensor multiplication:
`α ₜ× (𝒜 ⋆ₜ ℬ) = (α ₜ× 𝒜) ⋆ₜ ℬ`. -/
theorem tensorMatLeft_starTensorMul (α : Matrix (Fin M) (Fin M) R)
    (𝒜 : Tensor4 R N₁ N₂ M) (ℬ : Tensor4 R N₂ N₃ M) :
    α ₜ× (𝒜 ⋆ₜ ℬ) = (α ₜ× 𝒜) ⋆ₜ ℬ := by
  ext i₁ i₂ j₁ j₂; simp [Finset.mul_sum, Matrix.mul_assoc]

/-- Middle slice-matrix associativity across `⋆`-tensor multiplication:
`(𝒜 ×ₜ α) ⋆ₜ ℬ = 𝒜 ⋆ₜ (α ₜ× ℬ)`. -/
theorem tensorMatRight_starTensorMul (𝒜 : Tensor4 R N₁ N₂ M) (α : Matrix (Fin M) (Fin M) R)
    (ℬ : Tensor4 R N₂ N₃ M) :
    (𝒜 ×ₜ α) ⋆ₜ ℬ = 𝒜 ⋆ₜ (α ₜ× ℬ) := by
  ext i₁ i₂ j₁ j₂; simp [Matrix.mul_assoc]

/-- Right slice-matrix multiplication commutes with left tensor-hypervector `⋆`-action:
`𝒜 ⋆ᵥ (A ×ᵥ α) = (𝒜 ⋆ᵥ A) ×ᵥ α`. -/
theorem starTensorHyperVec_hyperVecMatRight (𝒜 : Tensor4 R N₁ N₂ M) (A : HyperVec R N₂ M)
    (α : Matrix (Fin M) (Fin M) R) :
    𝒜 ⋆ᵥ (A ×ᵥ α) = (𝒜 ⋆ᵥ A) ×ᵥ α := by
  ext i₁ j₁ j₂; simp [Finset.sum_mul, Matrix.mul_assoc]

/-- Left slice-matrix multiplication commutes with right hypervector `⋆`-evaluation:
`(α ₜ× 𝒜) ⋆ᵥ A = α ᵥ× (𝒜 ⋆ᵥ A)`. -/
theorem tensorMatLeft_starTensorHyperVec (α : Matrix (Fin M) (Fin M) R)
    (𝒜 : Tensor4 R N₁ N₂ M) (A : HyperVec R N₂ M) :
    (α ₜ× 𝒜) ⋆ᵥ A = α ᵥ× (𝒜 ⋆ᵥ A) := by
  ext i₁ j₁ j₂; simp [Finset.mul_sum, Matrix.mul_assoc]

/-- Middle slice-matrix transfer between tensor and hypervector:
`(𝒜 ×ₜ α) ⋆ᵥ A = 𝒜 ⋆ᵥ (α ᵥ× A)`. -/
theorem tensorMatRight_starTensorHyperVec (𝒜 : Tensor4 R N₁ N₂ M) (α : Matrix (Fin M) (Fin M) R)
    (A : HyperVec R N₂ M) :
    (𝒜 ×ₜ α) ⋆ᵥ A = 𝒜 ⋆ᵥ (α ᵥ× A) := by
  ext i₁ j₁ j₂; simp [Matrix.mul_assoc]

/-- Left slice-matrix multiplication commutes with right tensor `⋆`-action on dual hypervectors:
`(α ᵥ× B) ᵥ⋆ 𝒜 = α ᵥ× (B ᵥ⋆ 𝒜)`. -/
theorem hyperVecMatLeft_starHyperVecTensor (α : Matrix (Fin M) (Fin M) R)
    (B : HyperVec R N₁ M) (𝒜 : Tensor4 R N₁ N₂ M) :
    (α ᵥ× B) ᵥ⋆ 𝒜 = α ᵥ× (B ᵥ⋆ 𝒜) := by
  ext i₂ j₁ j₂; simp [Finset.mul_sum, Matrix.mul_assoc]

/-- Right slice-matrix multiplication commutes with left dual hypervector `⋆`-action:
`B ᵥ⋆ (𝒜 ×ₜ α) = (B ᵥ⋆ 𝒜) ×ᵥ α`. -/
theorem starHyperVecTensor_tensorMatRight (B : HyperVec R N₁ M) (𝒜 : Tensor4 R N₁ N₂ M)
    (α : Matrix (Fin M) (Fin M) R) :
    B ᵥ⋆ (𝒜 ×ₜ α) = (B ᵥ⋆ 𝒜) ×ᵥ α := by
  ext i₂ j₁ j₂; simp [Finset.sum_mul, Matrix.mul_assoc]

/-- Middle slice-matrix transfer for left dual hypervector `⋆`-action:
`B ᵥ⋆ (α ₜ× 𝒜) = (B ×ᵥ α) ᵥ⋆ 𝒜`. -/
theorem starHyperVecTensor_tensorMatLeft (B : HyperVec R N₁ M) (α : Matrix (Fin M) (Fin M) R)
    (𝒜 : Tensor4 R N₁ N₂ M) :
    B ᵥ⋆ (α ₜ× 𝒜) = (B ×ᵥ α) ᵥ⋆ 𝒜 := by
  ext i₂ j₁ j₂; simp [Matrix.mul_assoc]

/-- Left slice-matrix linearity of the hypervector `⋆`-inner product:
`(α ᵥ× B) ⋆ₕ A = α * (B ⋆ₕ A)`. -/
theorem hyperVecMatLeft_starHyperVecInner (α : Matrix (Fin M) (Fin M) R) (B A : HyperVec R N M) :
    (α ᵥ× B) ⋆ₕ A = α * (B ⋆ₕ A) := by
  simp only [starHyperVecInner_eq_sum, hyperVecMatLeft_apply, Matrix.mul_assoc, Finset.mul_sum]

/-- Right slice-matrix linearity of the hypervector `⋆`-inner product:
`B ⋆ₕ (A ×ᵥ β) = (B ⋆ₕ A) * β`. -/
theorem starHyperVecInner_hyperVecMatRight (B A : HyperVec R N M) (β : Matrix (Fin M) (Fin M) R) :
    B ⋆ₕ (A ×ᵥ β) = (B ⋆ₕ A) * β := by
  simp only [starHyperVecInner_eq_sum, hyperVecMatRight_apply, ← Matrix.mul_assoc, Finset.sum_mul]

/-- Adjoint transfer of a slice matrix across the hypervector `⋆`-inner product:
`(B ×ᵥ α) ⋆ₕ A = B ⋆ₕ (α ᵥ× A)`. -/
theorem hyperVecMatRight_starHyperVecInner (B : HyperVec R N M) (α : Matrix (Fin M) (Fin M) R)
    (A : HyperVec R N M) :
    (B ×ᵥ α) ⋆ₕ A = B ⋆ₕ (α ᵥ× A) := by
  simp only [starHyperVecInner_eq_sum, hyperVecMatRight_apply, hyperVecMatLeft_apply,
    Matrix.mul_assoc]

@[simp, grind =]
theorem zero_vecToHyperVec (C : Matrix (Fin M) (Fin M) R) : (0 : Fin N → R) ⊗ᵢ C = 0 := by
  ext i j₁ j₂; simp

@[simp, grind =]
theorem vecToHyperVec_zero (a : Fin N → R) : a ⊗ᵢ (0 : Matrix (Fin M) (Fin M) R) = 0 := by
  ext i j₁ j₂; simp

theorem add_vecToHyperVec (a₁ a₂ : Fin N → R) (C : Matrix (Fin M) (Fin M) R) :
    (a₁ + a₂) ⊗ᵢ C = a₁ ⊗ᵢ C + a₂ ⊗ᵢ C := by ext i j₁ j₂; simp [add_mul]

theorem vecToHyperVec_add (a : Fin N → R) (C₁ C₂ : Matrix (Fin M) (Fin M) R) :
    a ⊗ᵢ (C₁ + C₂) = a ⊗ᵢ C₁ + a ⊗ᵢ C₂ := by ext i j₁ j₂; simp [mul_add]

@[simp, grind =]
theorem zero_dualVecToHyperVec [StarAddMonoid R] (C : Matrix (Fin M) (Fin M) R) :
    dualVecToHyperVec (0 : Fin N → R) C = 0 := by ext i j₁ j₂; simp

@[simp, grind =]
theorem dualVecToHyperVec_zero [Star R] (b : Fin N → R) :
    dualVecToHyperVec b (0 : Matrix (Fin M) (Fin M) R) = 0 := by ext i j₁ j₂; simp

theorem add_dualVecToHyperVec [StarAddMonoid R] (b₁ b₂ : Fin N → R)
    (C : Matrix (Fin M) (Fin M) R) :
    dualVecToHyperVec (b₁ + b₂) C = dualVecToHyperVec b₁ C + dualVecToHyperVec b₂ C := by
  ext i j₁ j₂; simp [add_mul]

end Semiring

/-! ### Subtraction and Negation Laws over a Ring -/

section Ring

variable {R : Type*} [Ring R] {N₁ N₂ N₃ N M : ℕ}

@[simp, grind =]
theorem neg_starTensorMul (𝒜 : Tensor4 R N₁ N₂ M) (ℬ : Tensor4 R N₂ N₃ M) :
    (-𝒜) ⋆ₜ ℬ = -(𝒜 ⋆ₜ ℬ) := by
  simp only [starTensorMul_def, Matrix.neg_mul]

@[simp, grind =]
theorem starTensorMul_neg (𝒜 : Tensor4 R N₁ N₂ M) (ℬ : Tensor4 R N₂ N₃ M) :
    𝒜 ⋆ₜ (-ℬ) = -(𝒜 ⋆ₜ ℬ) := by
  simp only [starTensorMul_def, Matrix.mul_neg]

theorem sub_starTensorMul (𝒜₁ 𝒜₂ : Tensor4 R N₁ N₂ M) (ℬ : Tensor4 R N₂ N₃ M) :
    (𝒜₁ - 𝒜₂) ⋆ₜ ℬ = 𝒜₁ ⋆ₜ ℬ - 𝒜₂ ⋆ₜ ℬ := by
  simp only [starTensorMul_def, Matrix.sub_mul]

theorem starTensorMul_sub (𝒜 : Tensor4 R N₁ N₂ M) (ℬ₁ ℬ₂ : Tensor4 R N₂ N₃ M) :
    𝒜 ⋆ₜ (ℬ₁ - ℬ₂) = 𝒜 ⋆ₜ ℬ₁ - 𝒜 ⋆ₜ ℬ₂ := by
  simp only [starTensorMul_def, Matrix.mul_sub]

@[simp, grind =]
theorem neg_starTensorHyperVec (𝒜 : Tensor4 R N₁ N₂ M) (A : HyperVec R N₂ M) :
    (-𝒜) ⋆ᵥ A = -(𝒜 ⋆ᵥ A) := by
  simp only [starTensorHyperVec_def, Matrix.neg_mulVec]

@[simp, grind =]
theorem starTensorHyperVec_neg (𝒜 : Tensor4 R N₁ N₂ M) (A : HyperVec R N₂ M) :
    𝒜 ⋆ᵥ (-A) = -(𝒜 ⋆ᵥ A) := by
  simp only [starTensorHyperVec_def, Matrix.mulVec_neg]

theorem sub_starTensorHyperVec (𝒜₁ 𝒜₂ : Tensor4 R N₁ N₂ M) (A : HyperVec R N₂ M) :
    (𝒜₁ - 𝒜₂) ⋆ᵥ A = 𝒜₁ ⋆ᵥ A - 𝒜₂ ⋆ᵥ A := by simp [sub_eq_add_neg, add_starTensorHyperVec]

theorem starTensorHyperVec_sub (𝒜 : Tensor4 R N₁ N₂ M) (A₁ A₂ : HyperVec R N₂ M) :
    𝒜 ⋆ᵥ (A₁ - A₂) = 𝒜 ⋆ᵥ A₁ - 𝒜 ⋆ᵥ A₂ := by simp [sub_eq_add_neg, starTensorHyperVec_add]

@[simp, grind =]
theorem neg_starHyperVecTensor (B : HyperVec R N₁ M) (𝒜 : Tensor4 R N₁ N₂ M) :
    (-B) ᵥ⋆ 𝒜 = -(B ᵥ⋆ 𝒜) := by
  simp only [starHyperVecTensor_def, Matrix.neg_vecMul]

@[simp, grind =]
theorem starHyperVecTensor_neg (B : HyperVec R N₁ M) (𝒜 : Tensor4 R N₁ N₂ M) :
    B ᵥ⋆ (-𝒜) = -(B ᵥ⋆ 𝒜) := by
  simp only [starHyperVecTensor_def, Matrix.vecMul_neg]

theorem sub_starHyperVecTensor (B₁ B₂ : HyperVec R N₁ M) (𝒜 : Tensor4 R N₁ N₂ M) :
    (B₁ - B₂) ᵥ⋆ 𝒜 = B₁ ᵥ⋆ 𝒜 - B₂ ᵥ⋆ 𝒜 := by simp [sub_eq_add_neg, add_starHyperVecTensor]

theorem starHyperVecTensor_sub (B : HyperVec R N₁ M) (𝒜₁ 𝒜₂ : Tensor4 R N₁ N₂ M) :
    B ᵥ⋆ (𝒜₁ - 𝒜₂) = B ᵥ⋆ 𝒜₁ - B ᵥ⋆ 𝒜₂ := by simp [sub_eq_add_neg, starHyperVecTensor_add]

@[simp, grind =]
theorem neg_starHyperVecInner (B A : HyperVec R N M) : (-B) ⋆ₕ A = -(B ⋆ₕ A) := by
  simp only [starHyperVecInner_def, neg_dotProduct]

@[simp, grind =]
theorem starHyperVecInner_neg (B A : HyperVec R N M) : B ⋆ₕ (-A) = -(B ⋆ₕ A) := by
  simp only [starHyperVecInner_def, dotProduct_neg]

theorem sub_starHyperVecInner (B₁ B₂ A : HyperVec R N M) :
    (B₁ - B₂) ⋆ₕ A = B₁ ⋆ₕ A - B₂ ⋆ₕ A := by
  simp only [starHyperVecInner_def, sub_dotProduct]

theorem starHyperVecInner_sub (B A₁ A₂ : HyperVec R N M) :
    B ⋆ₕ (A₁ - A₂) = B ⋆ₕ A₁ - B ⋆ₕ A₂ := by
  simp only [starHyperVecInner_def, dotProduct_sub]

theorem sub_tensorMatRight (𝒜₁ 𝒜₂ : Tensor4 R N₁ N₂ M) (α : Matrix (Fin M) (Fin M) R) :
    (𝒜₁ - 𝒜₂) ×ₜ α = 𝒜₁ ×ₜ α - 𝒜₂ ×ₜ α := by ext i₁ i₂ j₁ j₂; simp [sub_mul]

theorem tensorMatRight_sub (𝒜 : Tensor4 R N₁ N₂ M) (α₁ α₂ : Matrix (Fin M) (Fin M) R) :
    𝒜 ×ₜ (α₁ - α₂) = 𝒜 ×ₜ α₁ - 𝒜 ×ₜ α₂ := by ext i₁ i₂ j₁ j₂; simp [mul_sub]

theorem sub_tensorMatLeft (α₁ α₂ : Matrix (Fin M) (Fin M) R) (𝒜 : Tensor4 R N₁ N₂ M) :
    (α₁ - α₂) ₜ× 𝒜 = α₁ ₜ× 𝒜 - α₂ ₜ× 𝒜 := by ext i₁ i₂ j₁ j₂; simp [sub_mul]

theorem tensorMatLeft_sub (α : Matrix (Fin M) (Fin M) R) (𝒜₁ 𝒜₂ : Tensor4 R N₁ N₂ M) :
    α ₜ× (𝒜₁ - 𝒜₂) = α ₜ× 𝒜₁ - α ₜ× 𝒜₂ := by ext i₁ i₂ j₁ j₂; simp [mul_sub]

theorem sub_hyperVecMatRight (A₁ A₂ : HyperVec R N M) (α : Matrix (Fin M) (Fin M) R) :
    (A₁ - A₂) ×ᵥ α = A₁ ×ᵥ α - A₂ ×ᵥ α := by ext i j₁ j₂; simp [sub_mul]

theorem hyperVecMatRight_sub (A : HyperVec R N M) (α₁ α₂ : Matrix (Fin M) (Fin M) R) :
    A ×ᵥ (α₁ - α₂) = A ×ᵥ α₁ - A ×ᵥ α₂ := by ext i j₁ j₂; simp [mul_sub]

theorem sub_hyperVecMatLeft (α₁ α₂ : Matrix (Fin M) (Fin M) R) (A : HyperVec R N M) :
    (α₁ - α₂) ᵥ× A = α₁ ᵥ× A - α₂ ᵥ× A := by ext i j₁ j₂; simp [sub_mul]

theorem hyperVecMatLeft_sub (α : Matrix (Fin M) (Fin M) R) (A₁ A₂ : HyperVec R N M) :
    α ᵥ× (A₁ - A₂) = α ᵥ× A₁ - α ᵥ× A₂ := by ext i j₁ j₂; simp [mul_sub]

end Ring

/-! ### Vector-to-Hypervector Commutativity and Inner Product Laws -/

section CommSemiring

variable {R : Type*} [CommSemiring R] {N₁ N₂ N M : ℕ}

/-- When a slice matrix `α` commutes with `C`, `α` commutes past the lifted hypervector `a ⊗ᵢ C`:
`α ᵥ× (a ⊗ᵢ C) = (a ⊗ᵢ C) ×ᵥ α`. -/
theorem hyperVecMatLeft_vecToHyperVec_of_commute
    (a : Fin N → R) {α C : Matrix (Fin M) (Fin M) R} (h : Commute α C) :
    α ᵥ× (a ⊗ᵢ C) = (a ⊗ᵢ C) ×ᵥ α := by
  ext i j₁ j₂
  simp only [hyperVecMatLeft_apply, hyperVecMatRight_apply, vecToHyperVec_apply,
    Matrix.mul_smul, Matrix.smul_mul, h.eq]

/-- Every `M × M` matrix `α` commutes past `a ⊗ᵢ 1` over a commutative semiring:
`α ᵥ× (a ⊗ᵢ 1) = (a ⊗ᵢ 1) ×ᵥ α`. -/
@[simp, grind =]
theorem hyperVecMatLeft_vecToHyperVec_one (a : Fin N → R) (α : Matrix (Fin M) (Fin M) R) :
    α ᵥ× (a ⊗ᵢ (1 : Matrix (Fin M) (Fin M) R)) = (a ⊗ᵢ 1) ×ᵥ α :=
  hyperVecMatLeft_vecToHyperVec_of_commute a (Commute.one_right α)

/-- General slice-matrix commutativity for `(𝒜 ×ₜ α) ⋆ᵥ (a ⊗ᵢ C)` whenever `Commute α C`. -/
theorem starTensorHyperVec_tensorMatRight_vecToHyperVec_of_commute
    (𝒜 : Tensor4 R N₁ N₂ M) {α C : Matrix (Fin M) (Fin M) R} (a : Fin N₂ → R)
    (h : Commute α C) :
    (𝒜 ×ₜ α) ⋆ᵥ (a ⊗ᵢ C) = (𝒜 ⋆ᵥ (a ⊗ᵢ C)) ×ᵥ α := by
  rw [tensorMatRight_starTensorHyperVec, hyperVecMatLeft_vecToHyperVec_of_commute a h,
    starTensorHyperVec_hyperVecMatRight]

/-- Slice-matrix commutativity for lifted hypervectors `A = a ⊗ᵢ 1`:
`(𝒜 ×ₜ α) ⋆ᵥ (a ⊗ᵢ 1) = (𝒜 ⋆ᵥ (a ⊗ᵢ 1)) ×ᵥ α`. -/
theorem starTensorHyperVec_tensorMatRight_vecToHyperVec
    (𝒜 : Tensor4 R N₁ N₂ M) (α : Matrix (Fin M) (Fin M) R) (a : Fin N₂ → R) :
    (𝒜 ×ₜ α) ⋆ᵥ (a ⊗ᵢ (1 : Matrix (Fin M) (Fin M) R)) = (𝒜 ⋆ᵥ (a ⊗ᵢ 1)) ×ᵥ α :=
  starTensorHyperVec_tensorMatRight_vecToHyperVec_of_commute 𝒜 a (Commute.one_right α)

/-- Polynomial-sum form of right slice-matrix commutativity for `A = a ⊗ᵢ 1`:
`(∑ k ∈ range n, starTensorPow 𝒜 k ×ₜ α k) ⋆ᵥ (a ⊗ᵢ 1) =
  ∑ k ∈ range n, (starTensorPow 𝒜 k ⋆ᵥ (a ⊗ᵢ 1)) ×ᵥ α k`. -/
theorem sum_starTensorPow_tensorMatRight_vecToHyperVec
    (𝒜 : Tensor4 R N N M) (α : ℕ → Matrix (Fin M) (Fin M) R) (a : Fin N → R) (n : ℕ) :
    (∑ k ∈ Finset.range n, starTensorPow 𝒜 k ×ₜ α k) ⋆ᵥ
        (a ⊗ᵢ (1 : Matrix (Fin M) (Fin M) R)) =
      ∑ k ∈ Finset.range n, (starTensorPow 𝒜 k ⋆ᵥ (a ⊗ᵢ 1)) ×ᵥ α k := by
  rw [sum_starTensorHyperVec]
  exact Finset.sum_congr rfl fun k _ ↦
    starTensorHyperVec_tensorMatRight_vecToHyperVec (starTensorPow 𝒜 k) (α k) a

/-- General dual slice-matrix commutativity for `dualVecToHyperVec b C ᵥ⋆ (α ₜ× 𝒜)` whenever
`Commute C α`. -/
theorem starHyperVecTensor_dualVecToHyperVec_tensorMatLeft_of_commute [Star R]
    (b : Fin N₁ → R) {C α : Matrix (Fin M) (Fin M) R} (𝒜 : Tensor4 R N₁ N₂ M)
    (h : Commute C α) :
    dualVecToHyperVec b C ᵥ⋆ (α ₜ× 𝒜) = α ᵥ× (dualVecToHyperVec b C ᵥ⋆ 𝒜) := by
  rw [starHyperVecTensor_tensorMatLeft, dualVecToHyperVec_eq_vecToHyperVec_star,
    ← hyperVecMatLeft_vecToHyperVec_of_commute (star b) h.symm,
    hyperVecMatLeft_starHyperVecTensor]

/-- Dual slice-matrix commutativity for conjugated lifted hypervectors
`B^D = dualVecToHyperVec b 1`:
`dualVecToHyperVec b 1 ᵥ⋆ (α ₜ× 𝒜) = α ᵥ× (dualVecToHyperVec b 1 ᵥ⋆ 𝒜)`. -/
theorem starHyperVecTensor_dualVecToHyperVec_tensorMatLeft [Star R]
    (b : Fin N₁ → R) (α : Matrix (Fin M) (Fin M) R) (𝒜 : Tensor4 R N₁ N₂ M) :
    dualVecToHyperVec b (1 : Matrix (Fin M) (Fin M) R) ᵥ⋆ (α ₜ× 𝒜) =
      α ᵥ× (dualVecToHyperVec b 1 ᵥ⋆ 𝒜) :=
  starHyperVecTensor_dualVecToHyperVec_tensorMatLeft_of_commute b 𝒜 (Commute.one_left α)

/-- Polynomial-sum form of left slice-matrix commutativity for `B^D = dualVecToHyperVec b 1`:
`dualVecToHyperVec b 1 ᵥ⋆ (∑ k ∈ range n, α k ₜ× starTensorPow 𝒜 k) =
  ∑ k ∈ range n, α k ᵥ× (dualVecToHyperVec b 1 ᵥ⋆ starTensorPow 𝒜 k)`. -/
theorem dualVecToHyperVec_sum_tensorMatLeft_starTensorPow [Star R]
    (b : Fin N → R) (α : ℕ → Matrix (Fin M) (Fin M) R) (𝒜 : Tensor4 R N N M) (n : ℕ) :
    dualVecToHyperVec b (1 : Matrix (Fin M) (Fin M) R) ᵥ⋆
        (∑ k ∈ Finset.range n, α k ₜ× starTensorPow 𝒜 k) =
      ∑ k ∈ Finset.range n, α k ᵥ× (dualVecToHyperVec b 1 ᵥ⋆ starTensorPow 𝒜 k) := by
  rw [starHyperVecTensor_sum]
  exact Finset.sum_congr rfl fun k _ ↦
    starHyperVecTensor_dualVecToHyperVec_tensorMatLeft b (α k) (starTensorPow 𝒜 k)

/-- Hypervector `⋆`-inner product of two lifted vectors:
`(b ⊗ᵢ C) ⋆ₕ (a ⊗ᵢ D) = (b ⬝ᵥ a) • (C * D)`. -/
theorem starHyperVecInner_vecToHyperVec_vecToHyperVec
    (b a : Fin N → R) (C D : Matrix (Fin M) (Fin M) R) :
    (b ⊗ᵢ C) ⋆ₕ (a ⊗ᵢ D) = (b ⬝ᵥ a) • (C * D) := by
  simp only [starHyperVecInner_eq_sum, vecToHyperVec_apply, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, ← Finset.sum_smul, dotProduct]
  simp_rw [mul_comm (a _)]

/-- Hypervector `⋆`-inner product of a dual lifted vector and a primal lifted vector:
`dualVecToHyperVec b C ⋆ₕ (a ⊗ᵢ D) = (star b ⬝ᵥ a) • (C * D)`. -/
theorem starHyperVecInner_dualVecToHyperVec_vecToHyperVec [Star R]
    (b a : Fin N → R) (C D : Matrix (Fin M) (Fin M) R) :
    dualVecToHyperVec b C ⋆ₕ (a ⊗ᵢ D) = (star b ⬝ᵥ a) • (C * D) := by
  rw [dualVecToHyperVec_eq_vecToHyperVec_star]
  exact starHyperVecInner_vecToHyperVec_vecToHyperVec (star b) a C D

@[simp, grind =]
theorem starHyperVecInner_dualVecToHyperVec_vecToHyperVec_one [Star R] (b a : Fin N → R) :
    dualVecToHyperVec b (1 : Matrix (Fin M) (Fin M) R) ⋆ₕ (a ⊗ᵢ 1) = (star b ⬝ᵥ a) • 1 := by
  rw [starHyperVecInner_dualVecToHyperVec_vecToHyperVec, mul_one]

end CommSemiring

end Papers.arxiv_2206_03730

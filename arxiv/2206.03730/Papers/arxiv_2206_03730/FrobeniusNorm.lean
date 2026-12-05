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

public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2206_03730.StarAlgebra

/-!
# Frobenius Norms on 3-Mode Hypervectors and 4-Mode Tensors

This file defines the Frobenius norms on 3-mode hypervectors `HyperVec 𝕜 N M` and 4-mode tensors
`Tensor4 𝕜 N₁ N₂ M` over `RCLike` scalars, establishes their isometry with the matrix Frobenius
norms of the flattened block matrices, proves definiteness, homogeneity, subadditivity, and
`⋆`-submultiplicativity, and provides genuine-carrier counterexamples confirming the necessity of
the outer square root omitted in the displayed formulas of `arXiv:2206.03730v1`, under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2206_03730.hyperVecFrobNorm`: Frobenius norm `√(∑ i, ∑ j, ∑ l, ‖A i j l‖ ^ 2)` on
  3-mode hypervectors.
* `Papers.arxiv_2206_03730.tensor4FrobNorm`: Frobenius norm
  `√(∑ i₁, ∑ i₂, ∑ j₁, ∑ j₂, ‖𝒜 i₁ i₂ j₁ j₂‖ ^ 2)` on 4-mode tensors.
* `Papers.arxiv_2206_03730.hyperVecFrobNorm_eq_block_frobenius_norm`,
  `Papers.arxiv_2206_03730.hyperVecFrobNorm_eq_dualBlock_frobenius_norm`,
  `Papers.arxiv_2206_03730.tensor4FrobNorm_eq_block_frobenius_norm`: isometric identification
  with the matrix Frobenius norms of `hyperVecBlockEquiv`, `hyperVecDualBlockEquiv`, and
  `blockMatrixEquiv`.
* `Papers.arxiv_2206_03730.tensor4FrobNorm_starTensorMul_le`,
  `Papers.arxiv_2206_03730.hyperVecFrobNorm_starTensorHyperVec_le`,
  `Papers.arxiv_2206_03730.hyperVecFrobNorm_starHyperVecTensor_le`,
  `Papers.arxiv_2206_03730.frobenius_norm_starHyperVecInner_le`: submultiplicativity of Frobenius
  norms across all `⋆`-products.
* `Papers.arxiv_2206_03730.unrootedHyperVecSumSq_not_homog_and_not_subadd`,
  `Papers.arxiv_2206_03730.unrootedTensor4SumSq_not_homog_and_not_subadd`: counterexamples over
  `ℂ` showing that the unrooted squared-modulus sums fail positive scalar homogeneity and the
  triangle inequality.
* `Papers.arxiv_2206_03730.fin2_star_algebra_witness`: concrete non-commuting `Fin 2` witness
  over `ℂ` for the `⋆`-algebra operations and Frobenius norms.

## Source correspondence

* Section 4 (`sec:break`, line 501 in `arXiv:2206.03730v1`) and Section 5.1 (`sec:errorMeasures`,
  line 591): `hyperVecFrobNorm`, `tensor4FrobNorm`, `hyperVecFrobNorm_eq_block_frobenius_norm`,
  `tensor4FrobNorm_eq_block_frobenius_norm`, `tensor4FrobNorm_starTensorMul_le`,
  `hyperVecFrobNorm_starTensorHyperVec_le`, `hyperVecFrobNorm_starHyperVecTensor_le`.

## Formalization Notes

* In Section 4 (line 501) and Section 5.1 (line 591) of `arXiv:2206.03730v1`, the displayed formulas
  for `‖V̂_{k+1}‖_F` and `‖𝒜‖_F` omit the outer square root, writing the sum of squared moduli
  `∑ |·|²` rather than `√(∑ |·|²)`. Without the outer square root, positive scalar homogeneity and
  subadditivity fail on nonzero tensors (witnessed on `ℂ` in
  `unrootedHyperVecSumSq_not_homog_and_not_subadd` and
  `unrootedTensor4SumSq_not_homog_and_not_subadd`). `hyperVecFrobNorm` and `tensor4FrobNorm`
  include the outer square root `√(∑ ‖·‖²)`, matching `Matrix.Norms.Frobenius` under block
  flattening while `hyperVecFrobNorm_sq` and `tensor4FrobNorm_sq` recover the squared sums.
-/

public section

namespace Papers.arxiv_2206_03730

open scoped Matrix

/-! ### Frobenius Norms and Block-Flattening Isometries -/

section Frobenius

open scoped Matrix.Norms.Frobenius

variable {𝕜 : Type*} [RCLike 𝕜] {N₁ N₂ N₃ N M : ℕ}

/-- The Frobenius norm of a 3-mode hypervector `A : HyperVec 𝕜 N M`, defined as
`√(∑ i, ∑ j, ∑ l, ‖A i j l‖ ^ 2)`. -/
noncomputable def hyperVecFrobNorm (A : HyperVec 𝕜 N M) : ℝ :=
  √(∑ i : Fin N, ∑ j : Fin M, ∑ l : Fin M, ‖A i j l‖ ^ 2)

theorem hyperVecFrobNorm_def (A : HyperVec 𝕜 N M) :
    hyperVecFrobNorm A = √(∑ i : Fin N, ∑ j : Fin M, ∑ l : Fin M, ‖A i j l‖ ^ 2) := by rfl

/-- The Frobenius norm of a 4-mode tensor `𝒜 : Tensor4 𝕜 N₁ N₂ M`, defined as
`√(∑ i₁, ∑ i₂, ∑ j₁, ∑ j₂, ‖𝒜 i₁ i₂ j₁ j₂‖ ^ 2)`. -/
noncomputable def tensor4FrobNorm (𝒜 : Tensor4 𝕜 N₁ N₂ M) : ℝ :=
  √(∑ i₁ : Fin N₁, ∑ i₂ : Fin N₂, ∑ j₁ : Fin M, ∑ j₂ : Fin M, ‖𝒜 i₁ i₂ j₁ j₂‖ ^ 2)

theorem tensor4FrobNorm_def (𝒜 : Tensor4 𝕜 N₁ N₂ M) :
    tensor4FrobNorm 𝒜 =
      √(∑ i₁ : Fin N₁, ∑ i₂ : Fin N₂, ∑ j₁ : Fin M, ∑ j₂ : Fin M, ‖𝒜 i₁ i₂ j₁ j₂‖ ^ 2) := by rfl

/-- Equivalence between `hyperVecFrobNorm A` and the matrix Frobenius norm of its `(N M) × M`
block flattening `hyperVecBlockEquiv A`. -/
theorem hyperVecFrobNorm_eq_block_frobenius_norm (A : HyperVec 𝕜 N M) :
    hyperVecFrobNorm A = ‖hyperVecBlockEquiv A‖ := by
  rw [hyperVecFrobNorm_def, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  congr 1
  rw [Fintype.sum_prod_type]
  simp_rw [hyperVecBlockEquiv_apply, Real.rpow_two]

/-- Equivalence between `hyperVecFrobNorm B` and the matrix Frobenius norm of its `M × (N M)`
dual block flattening `hyperVecDualBlockEquiv B`. -/
theorem hyperVecFrobNorm_eq_dualBlock_frobenius_norm (B : HyperVec 𝕜 N M) :
    hyperVecFrobNorm B = ‖hyperVecDualBlockEquiv B‖ := by
  rw [hyperVecFrobNorm_def, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  congr 1
  simp_rw [Fintype.sum_prod_type, hyperVecDualBlockEquiv_apply, Real.rpow_two]
  rw [Finset.sum_comm]

/-- Equivalence between `tensor4FrobNorm 𝒜` and the matrix Frobenius norm of its
`(N₁ M) × (N₂ M)` block flattening `blockMatrixEquiv 𝒜`. -/
theorem tensor4FrobNorm_eq_block_frobenius_norm (𝒜 : Tensor4 𝕜 N₁ N₂ M) :
    tensor4FrobNorm 𝒜 = ‖blockMatrixEquiv 𝒜‖ := by
  rw [tensor4FrobNorm_def, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  congr 1
  simp_rw [Fintype.sum_prod_type, blockMatrixEquiv_apply, Real.rpow_two]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- The squared Frobenius norm of a 3-mode hypervector equals the sum of its squared entrywise
moduli. -/
theorem hyperVecFrobNorm_sq (A : HyperVec 𝕜 N M) :
    hyperVecFrobNorm A ^ 2 = ∑ i : Fin N, ∑ j : Fin M, ∑ l : Fin M, ‖A i j l‖ ^ 2 := by
  exact Real.sq_sqrt <| Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The squared Frobenius norm of a 4-mode tensor equals the sum of its squared entrywise
moduli. -/
theorem tensor4FrobNorm_sq (𝒜 : Tensor4 𝕜 N₁ N₂ M) :
    tensor4FrobNorm 𝒜 ^ 2 =
      ∑ i₁ : Fin N₁, ∑ i₂ : Fin N₂, ∑ j₁ : Fin M, ∑ j₂ : Fin M, ‖𝒜 i₁ i₂ j₁ j₂‖ ^ 2 := by
  exact Real.sq_sqrt <| Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem hyperVecFrobNorm_nonneg (A : HyperVec 𝕜 N M) : 0 ≤ hyperVecFrobNorm A := by
  exact Real.sqrt_nonneg _

theorem tensor4FrobNorm_nonneg (𝒜 : Tensor4 𝕜 N₁ N₂ M) : 0 ≤ tensor4FrobNorm 𝒜 := by
  exact Real.sqrt_nonneg _

@[simp, grind =]
theorem hyperVecFrobNorm_zero : hyperVecFrobNorm (0 : HyperVec 𝕜 N M) = 0 := by
  rw [hyperVecFrobNorm_eq_block_frobenius_norm, map_zero, norm_zero]

@[simp, grind =]
theorem tensor4FrobNorm_zero : tensor4FrobNorm (0 : Tensor4 𝕜 N₁ N₂ M) = 0 := by
  rw [tensor4FrobNorm_eq_block_frobenius_norm, map_zero, norm_zero]

/-- Definiteness of `hyperVecFrobNorm`: the Frobenius norm vanishes if and only if the hypervector
is zero. -/
@[simp, grind =]
theorem hyperVecFrobNorm_eq_zero {A : HyperVec 𝕜 N M} : hyperVecFrobNorm A = 0 ↔ A = 0 := by
  rw [hyperVecFrobNorm_eq_block_frobenius_norm, norm_eq_zero, LinearEquiv.map_eq_zero_iff]

/-- Definiteness of `tensor4FrobNorm`: the Frobenius norm vanishes if and only if the 4-mode
tensor is zero. -/
@[simp, grind =]
theorem tensor4FrobNorm_eq_zero {𝒜 : Tensor4 𝕜 N₁ N₂ M} : tensor4FrobNorm 𝒜 = 0 ↔ 𝒜 = 0 := by
  rw [tensor4FrobNorm_eq_block_frobenius_norm, norm_eq_zero, LinearEquiv.map_eq_zero_iff]

theorem hyperVecFrobNorm_pos_iff {A : HyperVec 𝕜 N M} : 0 < hyperVecFrobNorm A ↔ A ≠ 0 :=
  (hyperVecFrobNorm_nonneg A).lt_iff_ne'.trans <| not_iff_not.mpr hyperVecFrobNorm_eq_zero

theorem tensor4FrobNorm_pos_iff {𝒜 : Tensor4 𝕜 N₁ N₂ M} : 0 < tensor4FrobNorm 𝒜 ↔ 𝒜 ≠ 0 :=
  (tensor4FrobNorm_nonneg 𝒜).lt_iff_ne'.trans <| not_iff_not.mpr tensor4FrobNorm_eq_zero

/-- Positive homogeneity of `hyperVecFrobNorm` with respect to scalar multiplication. -/
@[simp, grind =]
theorem hyperVecFrobNorm_smul (c : 𝕜) (A : HyperVec 𝕜 N M) :
    hyperVecFrobNorm (c • A) = ‖c‖ * hyperVecFrobNorm A := by
  rw [hyperVecFrobNorm_eq_block_frobenius_norm, hyperVecFrobNorm_eq_block_frobenius_norm,
    map_smul, norm_smul]

/-- Positive homogeneity of `tensor4FrobNorm` with respect to scalar multiplication. -/
@[simp, grind =]
theorem tensor4FrobNorm_smul (c : 𝕜) (𝒜 : Tensor4 𝕜 N₁ N₂ M) :
    tensor4FrobNorm (c • 𝒜) = ‖c‖ * tensor4FrobNorm 𝒜 := by
  rw [tensor4FrobNorm_eq_block_frobenius_norm, tensor4FrobNorm_eq_block_frobenius_norm,
    map_smul, norm_smul]

@[simp, grind =]
theorem hyperVecFrobNorm_neg (A : HyperVec 𝕜 N M) :
    hyperVecFrobNorm (-A) = hyperVecFrobNorm A := by
  rw [hyperVecFrobNorm_eq_block_frobenius_norm, hyperVecFrobNorm_eq_block_frobenius_norm,
    map_neg, norm_neg]

@[simp, grind =]
theorem tensor4FrobNorm_neg (𝒜 : Tensor4 𝕜 N₁ N₂ M) :
    tensor4FrobNorm (-𝒜) = tensor4FrobNorm 𝒜 := by
  rw [tensor4FrobNorm_eq_block_frobenius_norm, tensor4FrobNorm_eq_block_frobenius_norm,
    map_neg, norm_neg]

/-- Triangle inequality for `hyperVecFrobNorm`. -/
theorem hyperVecFrobNorm_add_le (A B : HyperVec 𝕜 N M) :
    hyperVecFrobNorm (A + B) ≤ hyperVecFrobNorm A + hyperVecFrobNorm B := by
  simpa only [hyperVecFrobNorm_eq_block_frobenius_norm, map_add] using
    norm_add_le (hyperVecBlockEquiv A) (hyperVecBlockEquiv B)

/-- Triangle inequality for `tensor4FrobNorm`. -/
theorem tensor4FrobNorm_add_le (𝒜 ℬ : Tensor4 𝕜 N₁ N₂ M) :
    tensor4FrobNorm (𝒜 + ℬ) ≤ tensor4FrobNorm 𝒜 + tensor4FrobNorm ℬ := by
  simpa only [tensor4FrobNorm_eq_block_frobenius_norm, map_add] using
    norm_add_le (blockMatrixEquiv 𝒜) (blockMatrixEquiv ℬ)

theorem hyperVecFrobNorm_sub_le (A B : HyperVec 𝕜 N M) :
    hyperVecFrobNorm (A - B) ≤ hyperVecFrobNorm A + hyperVecFrobNorm B := by
  simpa only [sub_eq_add_neg, hyperVecFrobNorm_neg] using hyperVecFrobNorm_add_le A (-B)

theorem tensor4FrobNorm_sub_le (𝒜 ℬ : Tensor4 𝕜 N₁ N₂ M) :
    tensor4FrobNorm (𝒜 - ℬ) ≤ tensor4FrobNorm 𝒜 + tensor4FrobNorm ℬ := by
  simpa only [sub_eq_add_neg, tensor4FrobNorm_neg] using tensor4FrobNorm_add_le 𝒜 (-ℬ)

/-- Submultiplicativity of `tensor4FrobNorm` with respect to the 4-mode `⋆`-product `𝒜 ⋆ₜ ℬ`. -/
theorem tensor4FrobNorm_starTensorMul_le (𝒜 : Tensor4 𝕜 N₁ N₂ M) (ℬ : Tensor4 𝕜 N₂ N₃ M) :
    tensor4FrobNorm (𝒜 ⋆ₜ ℬ) ≤ tensor4FrobNorm 𝒜 * tensor4FrobNorm ℬ := by
  simpa only [tensor4FrobNorm_eq_block_frobenius_norm, blockMatrixEquiv_starTensorMul] using
    Matrix.frobenius_norm_mul (blockMatrixEquiv 𝒜) (blockMatrixEquiv ℬ)

/-- Submultiplicativity of `hyperVecFrobNorm` under the tensor-hypervector `⋆`-product `𝒜 ⋆ᵥ A`. -/
theorem hyperVecFrobNorm_starTensorHyperVec_le (𝒜 : Tensor4 𝕜 N₁ N₂ M) (A : HyperVec 𝕜 N₂ M) :
    hyperVecFrobNorm (𝒜 ⋆ᵥ A) ≤ tensor4FrobNorm 𝒜 * hyperVecFrobNorm A := by
  simpa only [hyperVecFrobNorm_eq_block_frobenius_norm, tensor4FrobNorm_eq_block_frobenius_norm,
    hyperVecBlockEquiv_starTensorHyperVec] using
    Matrix.frobenius_norm_mul (blockMatrixEquiv 𝒜) (hyperVecBlockEquiv A)

/-- Submultiplicativity of `hyperVecFrobNorm` under the dual hypervector-tensor `⋆`-product
`B ᵥ⋆ 𝒜`. -/
theorem hyperVecFrobNorm_starHyperVecTensor_le (B : HyperVec 𝕜 N₁ M) (𝒜 : Tensor4 𝕜 N₁ N₂ M) :
    hyperVecFrobNorm (B ᵥ⋆ 𝒜) ≤ hyperVecFrobNorm B * tensor4FrobNorm 𝒜 := by
  simpa only [hyperVecFrobNorm_eq_dualBlock_frobenius_norm, tensor4FrobNorm_eq_block_frobenius_norm,
    hyperVecDualBlockEquiv_starHyperVecTensor] using
    Matrix.frobenius_norm_mul (hyperVecDualBlockEquiv B) (blockMatrixEquiv 𝒜)

/-- Cauchy–Schwarz / submultiplicativity bound for the matrix Frobenius norm of `B ⋆ₕ A`. -/
theorem frobenius_norm_starHyperVecInner_le (B A : HyperVec 𝕜 N M) :
    ‖B ⋆ₕ A‖ ≤ hyperVecFrobNorm B * hyperVecFrobNorm A := by
  rw [starHyperVecInner_eq_dualBlock_mul_block, hyperVecFrobNorm_eq_dualBlock_frobenius_norm B,
    hyperVecFrobNorm_eq_block_frobenius_norm A]
  exact Matrix.frobenius_norm_mul (hyperVecDualBlockEquiv B) (hyperVecBlockEquiv A)

/-- Submultiplicativity of `hyperVecFrobNorm` under right slice-matrix multiplication `A ×ᵥ α`. -/
theorem hyperVecFrobNorm_hyperVecMatRight_le (A : HyperVec 𝕜 N M) (α : Matrix (Fin M) (Fin M) 𝕜) :
    hyperVecFrobNorm (A ×ᵥ α) ≤ hyperVecFrobNorm A * ‖α‖ := by
  simpa only [hyperVecFrobNorm_eq_block_frobenius_norm, hyperVecBlockEquiv_hyperVecMatRight] using
    Matrix.frobenius_norm_mul (hyperVecBlockEquiv A) α

/-- Submultiplicativity of `hyperVecFrobNorm` under left slice-matrix multiplication `α ᵥ× B`. -/
theorem hyperVecFrobNorm_hyperVecMatLeft_le (α : Matrix (Fin M) (Fin M) 𝕜) (B : HyperVec 𝕜 N M) :
    hyperVecFrobNorm (α ᵥ× B) ≤ ‖α‖ * hyperVecFrobNorm B := by
  simpa only [hyperVecFrobNorm_eq_dualBlock_frobenius_norm,
    hyperVecDualBlockEquiv_hyperVecMatLeft] using
    Matrix.frobenius_norm_mul α (hyperVecDualBlockEquiv B)

end Frobenius

/-! ### Counterexamples for Unrooted Squared-Modulus Formulas and Concrete `Fin 2` Witness -/

section Witnesses

/-- On `HyperVec ℂ 2 2`, the unrooted sum of squared moduli `∑ i, ∑ j, ∑ l, ‖A i j l‖ ^ 2`
fails both positive scalar homogeneity and the triangle inequality, confirming the necessity of the
outer square root in `hyperVecFrobNorm`. -/
theorem unrootedHyperVecSumSq_not_homog_and_not_subadd :
    ∃ A : HyperVec ℂ 2 2, A ≠ 0 ∧
      (∑ i : Fin 2, ∑ j : Fin 2, ∑ l : Fin 2, ‖((2 : ℂ) • A) i j l‖ ^ 2) ≠
        ‖(2 : ℂ)‖ * (∑ i : Fin 2, ∑ j : Fin 2, ∑ l : Fin 2, ‖A i j l‖ ^ 2) ∧
      ¬ ((∑ i : Fin 2, ∑ j : Fin 2, ∑ l : Fin 2, ‖(A + A) i j l‖ ^ 2) ≤
          (∑ i : Fin 2, ∑ j : Fin 2, ∑ l : Fin 2, ‖A i j l‖ ^ 2) +
          (∑ i : Fin 2, ∑ j : Fin 2, ∑ l : Fin 2, ‖A i j l‖ ^ 2)) := by
  let a : Fin 2 → ℂ := ![1, 0]
  let A : HyperVec ℂ 2 2 := a ⊗ᵢ 1
  refine ⟨A, ?_, ?_, ?_⟩
  · intro h0
    have h1 : A 0 0 0 = 0 := congr_fun (congr_fun (congr_fun h0 0) 0) 0
    simp [A, a] at h1
  · simp only [A, a, Pi.smul_apply, vecToHyperVec_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply]
    norm_num
  · simp only [A, a, Pi.add_apply, vecToHyperVec_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply]
    norm_num

/-- On `Tensor4 ℂ 2 2 2`, the unrooted sum of squared moduli
`∑ i₁, ∑ i₂, ∑ j₁, ∑ j₂, ‖𝒜 i₁ i₂ j₁ j₂‖ ^ 2` fails both positive scalar homogeneity and the
triangle inequality, confirming the necessity of the outer square root in `tensor4FrobNorm`. -/
theorem unrootedTensor4SumSq_not_homog_and_not_subadd :
    ∃ 𝒜 : Tensor4 ℂ 2 2 2, 𝒜 ≠ 0 ∧
      (∑ i₁ : Fin 2, ∑ i₂ : Fin 2, ∑ j₁ : Fin 2, ∑ j₂ : Fin 2, ‖((2 : ℂ) • 𝒜) i₁ i₂ j₁ j₂‖ ^ 2) ≠
        ‖(2 : ℂ)‖ *
          (∑ i₁ : Fin 2, ∑ i₂ : Fin 2, ∑ j₁ : Fin 2, ∑ j₂ : Fin 2, ‖𝒜 i₁ i₂ j₁ j₂‖ ^ 2) ∧
      ¬ ((∑ i₁ : Fin 2, ∑ i₂ : Fin 2, ∑ j₁ : Fin 2, ∑ j₂ : Fin 2,
            ‖(𝒜 + 𝒜) i₁ i₂ j₁ j₂‖ ^ 2) ≤
          (∑ i₁ : Fin 2, ∑ i₂ : Fin 2, ∑ j₁ : Fin 2, ∑ j₂ : Fin 2, ‖𝒜 i₁ i₂ j₁ j₂‖ ^ 2) +
          (∑ i₁ : Fin 2, ∑ i₂ : Fin 2, ∑ j₁ : Fin 2, ∑ j₂ : Fin 2, ‖𝒜 i₁ i₂ j₁ j₂‖ ^ 2)) := by
  let 𝒜 : Tensor4 ℂ 2 2 2 := starTensorId 2 2
  refine ⟨𝒜, ?_, ?_, ?_⟩
  · intro h0
    have h1 : 𝒜 0 0 0 0 = 0 := congr_fun (congr_fun (congr_fun (congr_fun h0 0) 0) 0) 0
    simp [𝒜] at h1
  · simp only [𝒜, Matrix.smul_apply, starTensorId_apply, smul_eq_mul, Fin.sum_univ_two,
      Fin.isValue, ↓reduceIte, Fin.zero_eq_one_iff, Fin.one_eq_zero_iff, Matrix.one_apply]
    norm_num
  · simp only [𝒜, Matrix.add_apply, starTensorId_apply, Fin.sum_univ_two, Fin.isValue,
      ↓reduceIte, Fin.zero_eq_one_iff, Fin.one_eq_zero_iff, Matrix.one_apply]
    norm_num

/-- Concrete `Fin 2` witness over `ℂ` exhibiting non-commuting `2 × 2 × 2 × 2` tensors, lifted
primal and dual hypervectors satisfying `B ⋆ₕ A = 1`, slice-matrix commutativity, and exact
Frobenius norm evaluations (`tensor4FrobNorm 𝒜 = 5` and `hyperVecFrobNorm A = 2`). -/
theorem fin2_star_algebra_witness :
    ∃ (𝒜 ℬ : Tensor4 ℂ 2 2 2) (a b : Fin 2 → ℂ) (α : Matrix (Fin 2) (Fin 2) ℂ),
      let A : HyperVec ℂ 2 2 := a ⊗ᵢ 1
      let B : HyperVec ℂ 2 2 := dualVecToHyperVec b 1
      𝒜 ⋆ₜ ℬ ≠ ℬ ⋆ₜ 𝒜 ∧
      B ⋆ₕ A = 1 ∧
      (B ᵥ⋆ 𝒜) ⋆ₕ A = B ⋆ₕ (𝒜 ⋆ᵥ A) ∧
      (𝒜 ×ₜ α) ⋆ᵥ A = (𝒜 ⋆ᵥ A) ×ᵥ α ∧
      B ᵥ⋆ (α ₜ× 𝒜) = α ᵥ× (B ᵥ⋆ 𝒜) ∧
      toArray4Equiv 𝒜 0 1 1 0 = 4 ∧
      toArray3Equiv A 1 0 0 = Complex.I ∧
      tensor4FrobNorm 𝒜 = 5 ∧
      hyperVecFrobNorm A = 2 := by
  let S₀₀ : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun j₁ j₂ ↦ if j₁ = 0 ∧ j₂ = 1 then 3 else 0
  let S₀₁ : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun j₁ j₂ ↦ if j₁ = 1 ∧ j₂ = 0 then 4 else 0
  let 𝒜 : Tensor4 ℂ 2 2 2 :=
    Matrix.of fun i₁ i₂ ↦
      if i₁ = 0 ∧ i₂ = 0 then S₀₀
      else if i₁ = 0 ∧ i₂ = 1 then S₀₁
      else 0
  let ℬ : Tensor4 ℂ 2 2 2 :=
    Matrix.of fun i₁ i₂ ↦ if i₁ = 1 ∧ i₂ = 0 then (1 : Matrix (Fin 2) (Fin 2) ℂ) else 0
  let a : Fin 2 → ℂ := ![1, Complex.I]
  let b : Fin 2 → ℂ := ![1, 0]
  let α : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun j₁ j₂ ↦ if j₁ = 0 then 2 else 1
  refine ⟨𝒜, ℬ, a, b, α, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hcomm
    have hval := congr_fun (congr_fun (congr_fun (congr_fun hcomm 0) 0) 1) 0
    simp [𝒜, ℬ, S₀₀, S₀₁] at hval
  · rw [starHyperVecInner_dualVecToHyperVec_vecToHyperVec_one]
    simp [a, b, dotProduct, Fin.sum_univ_two]
  · exact starHyperVec_assoc (dualVecToHyperVec b 1) 𝒜 (a ⊗ᵢ 1)
  · exact starTensorHyperVec_tensorMatRight_vecToHyperVec 𝒜 α a
  · exact starHyperVecTensor_dualVecToHyperVec_tensorMatLeft b α 𝒜
  · simp [𝒜, S₀₁]
  · simp [a]
  · have hsum :
        (∑ i₁ : Fin 2, ∑ i₂ : Fin 2, ∑ j₁ : Fin 2, ∑ j₂ : Fin 2, ‖𝒜 i₁ i₂ j₁ j₂‖ ^ 2) = 25 := by
      simp only [𝒜, S₀₀, S₀₁, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, and_self,
        ↓reduceIte, Fin.zero_eq_one_iff, Fin.one_eq_zero_iff]
      norm_num
    rw [tensor4FrobNorm_def, hsum, show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  · have hsum :
        (∑ i : Fin 2, ∑ j : Fin 2, ∑ l : Fin 2, ‖(a ⊗ᵢ (1 : Matrix (Fin 2) (Fin 2) ℂ)) i j l‖ ^ 2)
          = 4 := by
      simp only [a, vecToHyperVec_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply, ↓reduceIte,
        Fin.zero_eq_one_iff, Fin.one_eq_zero_iff]
      norm_num
    rw [hyperVecFrobNorm_def, hsum, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

end Witnesses

end Papers.arxiv_2206_03730

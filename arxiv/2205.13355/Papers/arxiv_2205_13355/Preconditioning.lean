module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erin Carson, Ieva Daužickaitė, "Single-Pass
   Nyström Approximation in Mixed Precision", arXiv:2205.13355 (v3),
   https://arxiv.org/abs/2205.13355, DOI: https://doi.org/10.1137/22m154079x. Original paper
   copyright (c) 2022–2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LowRankPreconditioning

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Spectral Limited Memory and Mixed-Precision Nyström Preconditioners

Formalization of the spectral limited memory preconditioner (LMP), the finite-precision Nyström
preconditioner, the split-preconditioned shifted coefficient matrix, and the spectral condition
number bound expressions from Section 3 and Section 4.2.1 of Erin Carson and Ieva Daužickaitė,
*Single-Pass Nyström Approximation in Mixed Precision* (`arXiv:2205.13355v3`,
`main_arxiv.tex`).

## Main declarations

- **Spectral LMP**: `spectralLMP`, `spectralLMP_def`, `spectralLMPInv`, `spectralLMPInv_def`,
  `spectralLMP_zero_left`, `spectralLMPInv_zero_left`, `isSymm_spectralLMP`,
  `transpose_spectralLMP`, `isSymm_spectralLMPInv`, `transpose_spectralLMPInv`,
  `mul_transpose_mul_self_of_orthogonal`, `mul_transpose_idempotent`,
  `one_sub_mul_transpose_mul_self`, `transpose_mul_one_sub_mul_transpose`,
  `one_sub_mul_transpose_idempotent`, `mul_transpose_nonneg`, `one_sub_mul_transpose_le_one`,
  `one_sub_mul_transpose_nonneg`, `mul_transpose_le_one`, `spectralLMP_mul_spectralLMPInv`,
  `spectralLMPInv_mul_spectralLMP`, `inv_spectralLMP`, `inv_spectralLMPInv`, `posDef_spectralLMP`,
  `posDef_spectralLMPInv`, `spectralLMPInv_mul_shifted_mul_eigvecs`,
  `mulVec_spectralLMPInv_mul_shifted_of_orthogonal`, `sqrt_spectralLMPInv_mul_shifted_mul_sqrt`.
- **Finite-precision Nyström LMP**: `nystromLMP`, `nystromLMP_def`, `nystromLMPInv`,
  `nystromLMPInv_def`, `nystromLMP_zero_left`, `nystromLMPInv_zero_left`, `isSymm_nystromLMP`,
  `transpose_nystromLMP`, `isSymm_nystromLMPInv`, `transpose_nystromLMPInv`,
  `nystromLMP_eq_smul_approx_add_compl`, `posDef_nystromLMP`, `posDef_nystromLMPInv`,
  `inv_nystromLMPInv`, `inv_nystromLMP`, `cfcSqrt_nystromLMPInv`, `nystromLMPInv_le_one`,
  `one_le_nystromLMP`, `norm_nystromLMPInv_le_one`, `norm_sqrt_nystromLMPInv_le_one`,
  `norm_nystromLMPInv_eq_one`, `sqrt_nystromLMPInv_mul_approx_shifted_mul_sqrt`.
- **Condition bound quantities & split-preconditioned operator**: `precondCondLowerBound`,
  `precondCondLowerBound_def`, `precondCondLowerBound_zero_err`, `precondCondUpperBound`,
  `precondCondUpperBound_def`, `precondCondUpperBound_zero_err`, `precondCondSpdUpperBound`,
  `precondCondSpdUpperBound_def`, `precondCondSpdUpperBound_zero_err`,
  `precondCondSpdGeneralUpperBound`, `precondCondSpdGeneralUpperBound_def`,
  `precondCondSpdGeneralUpperBound_zero_err`, `precondCondSpdGeneralUpperBound_le_iff`,
  `posDef_shifted_of_posDef`, `splitPrecondShifted`, `splitPrecondShifted_def`,
  `splitPrecondShifted_zero_left`, `transpose_splitPrecondShifted`, `isSymm_splitPrecondShifted`,
  `posDef_splitPrecondShifted`.
- **Exact-deflation witness**: `exists_exact_deflation_witness_fin_two`.

## Source correspondence

- `main_arxiv.tex` (`arXiv:2205.13355v3`):
  - Section 3 (eqs. (3.1)–(3.3)): `spectralLMP`, `spectralLMPInv`, `inv_spectralLMP`,
    `posDef_spectralLMP`, `spectralLMPInv_mul_shifted_mul_eigvecs`,
    `mulVec_spectralLMPInv_mul_shifted_of_orthogonal`, `sqrt_spectralLMPInv_mul_shifted_mul_sqrt`,
    `exists_exact_deflation_witness_fin_two`.
  - Section 3.1 (eq. (3.4)) & Section 4.2.1 (`b_low`, `b_upp`, `b_uppspd`): `nystromLMP`,
    `nystromLMPInv`, `cfcSqrt_nystromLMPInv`, `norm_nystromLMPInv_eq_one`, `precondCondLowerBound`,
    `precondCondUpperBound`, `precondCondSpdUpperBound`, `precondCondSpdGeneralUpperBound`,
    `precondCondSpdGeneralUpperBound_le_iff`, `splitPrecondShifted`, `posDef_splitPrecondShifted`.

The extremal eigenvalue bounds and spectral condition number bounds of Theorem 3.1 (together with
perturbed witnesses and counterexamples) are proved in
`Papers.arxiv_2205_13355.PreconditioningBounds`.
-/

public section

open scoped MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2205_13355

open Matrix

section OrthoBlockHelpers
variable {n k : Type*} [Fintype k] [DecidableEq k]

private def orthoBlockDiag [DecidableEq n] (U : Matrix n k ℝ) (d : k → ℝ) : Matrix n n ℝ :=
  1 - U * Uᵀ + U * diagonal d * Uᵀ
private lemma isSymm_mul_diagonal_mul_transpose (U : Matrix n k ℝ) (d : k → ℝ) :
    (U * diagonal d * Uᵀ).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose,
    Matrix.mul_assoc]
private lemma isSymm_orthoBlockDiag [DecidableEq n] (U : Matrix n k ℝ) (d : k → ℝ) :
    (orthoBlockDiag U d).IsSymm :=
  (isSymm_one.sub (by rw [IsSymm, transpose_mul, transpose_transpose])).add
    (isSymm_mul_diagonal_mul_transpose U d)
private lemma smul_mul_diagonal_mul_transpose (c : ℝ) (U : Matrix n k ℝ) (d : k → ℝ) :
    c • (U * diagonal d * Uᵀ) = U * diagonal (fun i ↦ c * d i) * Uᵀ := by
  have hd : c • diagonal d = diagonal (fun i ↦ c * d i) := by
    ext i j; by_cases h : i = j <;> simp [h]
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, hd]
private lemma mul_diagonal_const (U : Matrix n k ℝ) (c : ℝ) :
    U * diagonal (fun _ ↦ c) = c • U := by ext i j; simp [mul_diagonal, mul_comm]
private lemma orthoBlockDiag_one [DecidableEq n] (U : Matrix n k ℝ) :
    orthoBlockDiag U (fun _ ↦ 1) = 1 := by simp [orthoBlockDiag, diagonal_one]
private lemma posSemidef_mul_diagonal_mul_transpose (U : Matrix n k ℝ)
    {d : k → ℝ} (hd : ∀ i, 0 ≤ d i) : (U * diagonal d * Uᵀ).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (PosSemidef.diagonal hd).mul_mul_conjTranspose_same U

private lemma orthoBlockDiag_mul_orthoBlockDiag [Fintype n] [DecidableEq n] {U : Matrix n k ℝ}
    (hU : Uᵀ * U = 1) (d₁ d₂ : k → ℝ) :
    orthoBlockDiag U d₁ * orthoBlockDiag U d₂ = orthoBlockDiag U (fun i ↦ d₁ i * d₂ i) := by
  have h1U : (1 - U * Uᵀ) * U = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hU, Matrix.mul_one, sub_self]
  have hU1 : Uᵀ * (1 - U * Uᵀ) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hU, Matrix.one_mul, sub_self]
  have h11 : (1 - U * Uᵀ) * (1 - U * Uᵀ) = 1 - U * Uᵀ := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, h1U, Matrix.zero_mul, sub_zero]
  have h12 : (1 - U * Uᵀ) * (U * diagonal d₂ * Uᵀ) = 0 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h1U, Matrix.zero_mul, Matrix.zero_mul]
  have h21 : (U * diagonal d₁ * Uᵀ) * (1 - U * Uᵀ) = 0 := by
    rw [Matrix.mul_assoc (U * diagonal d₁), hU1, Matrix.mul_zero]
  have h22 : (U * diagonal d₁ * Uᵀ) * (U * diagonal d₂ * Uᵀ) =
      U * diagonal (fun i ↦ d₁ i * d₂ i) * Uᵀ := by
    calc (U * diagonal d₁ * Uᵀ) * (U * diagonal d₂ * Uᵀ)
        = U * diagonal d₁ * (Uᵀ * U) * diagonal d₂ * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * (diagonal d₁ * diagonal d₂) * Uᵀ := by
          rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * diagonal (fun i ↦ d₁ i * d₂ i) * Uᵀ := by rw [diagonal_mul_diagonal]
  dsimp [orthoBlockDiag]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h11, h12, h21, h22, add_zero, zero_add]

private lemma posSemidef_one_sub_mul_transpose_aux [Fintype n] [DecidableEq n] {U : Matrix n k ℝ}
    (hU : Uᵀ * U = 1) : (1 - U * Uᵀ).PosSemidef := by
  have hidem : (1 - U * Uᵀ) * (1 - U * Uᵀ) = 1 - U * Uᵀ := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul, sub_self,
      sub_zero]
  have hsymm : (1 - U * Uᵀ)ᴴ = 1 - U * Uᵀ := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_one, transpose_mul,
      transpose_transpose]
  rw [show 1 - U * Uᵀ = (1 - U * Uᵀ)ᴴ * (1 - U * Uᵀ) by rw [hsymm, hidem]]
  exact posSemidef_conjTranspose_mul_self (1 - U * Uᵀ)

private lemma posSemidef_orthoBlockDiag [Fintype n] [DecidableEq n] {U : Matrix n k ℝ}
    (hU : Uᵀ * U = 1) {d : k → ℝ} (hd : ∀ i, 0 ≤ d i) : (orthoBlockDiag U d).PosSemidef :=
  (posSemidef_one_sub_mul_transpose_aux hU).add (posSemidef_mul_diagonal_mul_transpose U hd)
private lemma isUnit_orthoBlockDiag [Fintype n] [DecidableEq n] {U : Matrix n k ℝ}
    (hU : Uᵀ * U = 1) {d : k → ℝ} (hd : ∀ i, d i ≠ 0) : IsUnit (orthoBlockDiag U d) := by
  refine isUnit_iff_exists.mpr ⟨orthoBlockDiag U (fun i ↦ (d i)⁻¹), ?_, ?_⟩
  · rw [orthoBlockDiag_mul_orthoBlockDiag hU,
      show (fun i ↦ d i * (d i)⁻¹) = fun _ ↦ 1 from funext fun i ↦ mul_inv_cancel₀ (hd i),
      orthoBlockDiag_one]
  · rw [orthoBlockDiag_mul_orthoBlockDiag hU,
      show (fun i ↦ (d i)⁻¹ * d i) = fun _ ↦ 1 from funext fun i ↦ inv_mul_cancel₀ (hd i),
      orthoBlockDiag_one]
private lemma posDef_orthoBlockDiag [Fintype n] [DecidableEq n] {U : Matrix n k ℝ}
    (hU : Uᵀ * U = 1) {d : k → ℝ} (hd : ∀ i, 0 < d i) : (orthoBlockDiag U d).PosDef :=
  (posSemidef_orthoBlockDiag hU fun i ↦ (hd i).le).posDef_iff_isUnit.mpr
    (isUnit_orthoBlockDiag hU fun i ↦ (hd i).ne')
private lemma cfcSqrt_orthoBlockDiag [Fintype n] [DecidableEq n] {U : Matrix n k ℝ}
    (hU : Uᵀ * U = 1) {d : k → ℝ} (hd : ∀ i, 0 ≤ d i) :
    CFC.sqrt (orthoBlockDiag U d) = orthoBlockDiag U (fun i ↦ Real.sqrt (d i)) := by
  rw [CFC.sqrt_eq_iff _ _ (posSemidef_orthoBlockDiag hU hd).nonneg
      (posSemidef_orthoBlockDiag hU fun i ↦ Real.sqrt_nonneg (d i)).nonneg,
    orthoBlockDiag_mul_orthoBlockDiag hU,
    show (fun i ↦ Real.sqrt (d i) * Real.sqrt (d i)) = d from
      funext fun i ↦ Real.mul_self_sqrt (hd i)]
private lemma orthoBlockDiag_le_one [DecidableEq n] (U : Matrix n k ℝ)
    {d : k → ℝ} (hd : ∀ i, d i ≤ 1) : orthoBlockDiag U d ≤ 1 := by
  rw [Matrix.le_iff, show 1 - orthoBlockDiag U d = U * diagonal (fun i ↦ 1 - d i) * Uᵀ by
    dsimp [orthoBlockDiag]; rw [show 1 - (1 - U * Uᵀ + U * diagonal d * Uᵀ) =
      U * (1 - diagonal d) * Uᵀ by rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]; abel,
      ← diagonal_one, diagonal_sub]]
  exact posSemidef_mul_diagonal_mul_transpose U fun i ↦ sub_nonneg.mpr (hd i)
private lemma one_le_orthoBlockDiag [DecidableEq n] (U : Matrix n k ℝ)
    {d : k → ℝ} (hd : ∀ i, 1 ≤ d i) : 1 ≤ orthoBlockDiag U d := by
  rw [Matrix.le_iff, show orthoBlockDiag U d - 1 = U * diagonal (fun i ↦ d i - 1) * Uᵀ by
    dsimp [orthoBlockDiag]; rw [show (1 - U * Uᵀ + U * diagonal d * Uᵀ) - 1 =
      U * (diagonal d - 1) * Uᵀ by rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]; abel,
      ← diagonal_one, diagonal_sub]]
  exact posSemidef_mul_diagonal_mul_transpose U fun i ↦ sub_nonneg.mpr (hd i)
end OrthoBlockHelpers

/-! ### 1. Spectral Limited Memory Preconditioner -/

section SpectralLMPDefs

variable {n k : Type*} [DecidableEq n] [Fintype k] [DecidableEq k]

/-- The **spectral limited memory preconditioner** (LMP)
`P = 1 - U * Uᵀ + (1 / (α + μ)) • (U * diagonal (fun i ↦ θ i + μ) * Uᵀ)`. -/
noncomputable def spectralLMP (U : Matrix n k ℝ) (θ : k → ℝ) (α μ : ℝ) : Matrix n n ℝ :=
  1 - U * Uᵀ + (1 / (α + μ)) • (U * diagonal (fun i ↦ θ i + μ) * Uᵀ)
/-- Definitional unfolding of `spectralLMP`. -/
theorem spectralLMP_def (U : Matrix n k ℝ) (θ : k → ℝ) (α μ : ℝ) :
    spectralLMP U θ α μ =
      1 - U * Uᵀ + (1 / (α + μ)) • (U * diagonal (fun i ↦ θ i + μ) * Uᵀ) := by rfl
/-- The **inverse spectral limited memory preconditioner**
`P⁻¹ = 1 - U * Uᵀ + (α + μ) • (U * diagonal (fun i ↦ (θ i + μ)⁻¹) * Uᵀ)`. -/
noncomputable def spectralLMPInv (U : Matrix n k ℝ) (θ : k → ℝ) (α μ : ℝ) : Matrix n n ℝ :=
  1 - U * Uᵀ + (α + μ) • (U * diagonal (fun i ↦ (θ i + μ)⁻¹) * Uᵀ)
/-- Definitional unfolding of `spectralLMPInv`. -/
theorem spectralLMPInv_def (U : Matrix n k ℝ) (θ : k → ℝ) (α μ : ℝ) :
    spectralLMPInv U θ α μ =
      1 - U * Uᵀ + (α + μ) • (U * diagonal (fun i ↦ (θ i + μ)⁻¹) * Uᵀ) := by rfl
@[simp, grind =] theorem spectralLMP_zero_left (θ : k → ℝ) (α μ : ℝ) :
    spectralLMP (0 : Matrix n k ℝ) θ α μ = 1 := by simp [spectralLMP_def]
@[simp, grind =] theorem spectralLMPInv_zero_left (θ : k → ℝ) (α μ : ℝ) :
    spectralLMPInv (0 : Matrix n k ℝ) θ α μ = 1 := by simp [spectralLMPInv_def]
private lemma spectralLMP_eq_orthoBlockDiag (U : Matrix n k ℝ) (θ : k → ℝ) (α μ : ℝ) :
    spectralLMP U θ α μ = orthoBlockDiag U (fun i ↦ (1 / (α + μ)) * (θ i + μ)) := by
  rw [spectralLMP_def, orthoBlockDiag, smul_mul_diagonal_mul_transpose]
private lemma spectralLMPInv_eq_orthoBlockDiag (U : Matrix n k ℝ) (θ : k → ℝ) (α μ : ℝ) :
    spectralLMPInv U θ α μ = orthoBlockDiag U (fun i ↦ (α + μ) * (θ i + μ)⁻¹) := by
  rw [spectralLMPInv_def, orthoBlockDiag, smul_mul_diagonal_mul_transpose]
/-- Symmetry of `spectralLMP` for arbitrary `U`, `θ`, `α`, and `μ`. -/
theorem isSymm_spectralLMP (U : Matrix n k ℝ) (θ : k → ℝ) (α μ : ℝ) :
    (spectralLMP U θ α μ).IsSymm := by
  rw [spectralLMP_eq_orthoBlockDiag]; exact isSymm_orthoBlockDiag U _
@[simp, grind =] theorem transpose_spectralLMP (U : Matrix n k ℝ) (θ : k → ℝ) (α μ : ℝ) :
    (spectralLMP U θ α μ)ᵀ = spectralLMP U θ α μ := (isSymm_spectralLMP U θ α μ).eq
/-- Symmetry of `spectralLMPInv` for arbitrary `U`, `θ`, `α`, and `μ`. -/
theorem isSymm_spectralLMPInv (U : Matrix n k ℝ) (θ : k → ℝ) (α μ : ℝ) :
    (spectralLMPInv U θ α μ).IsSymm := by
  rw [spectralLMPInv_eq_orthoBlockDiag]; exact isSymm_orthoBlockDiag U _
@[simp, grind =] theorem transpose_spectralLMPInv (U : Matrix n k ℝ) (θ : k → ℝ) (α μ : ℝ) :
    (spectralLMPInv U θ α μ)ᵀ = spectralLMPInv U θ α μ := (isSymm_spectralLMPInv U θ α μ).eq
end SpectralLMPDefs

section OrthogonalProjectorHelpers
variable {n k : Type*}
/-- If `Uᵀ * U = 1`, then `(U * Uᵀ) * U = U`. -/
theorem mul_transpose_mul_self_of_orthogonal [Fintype n] [Fintype k] [DecidableEq k]
    {U : Matrix n k ℝ} (hU : Uᵀ * U = 1) : (U * Uᵀ) * U = U := by
  rw [Matrix.mul_assoc, hU, Matrix.mul_one]
/-- Idempotence of the subspace projector `U * Uᵀ` when `Uᵀ * U = 1`. -/
theorem mul_transpose_idempotent [Fintype n] [Fintype k] [DecidableEq k]
    {U : Matrix n k ℝ} (hU : Uᵀ * U = 1) : (U * Uᵀ) * (U * Uᵀ) = U * Uᵀ := by
  rw [← Matrix.mul_assoc, mul_transpose_mul_self_of_orthogonal hU]
/-- Right annihilation `(1 - U * Uᵀ) * U = 0` when `Uᵀ * U = 1`. -/
theorem one_sub_mul_transpose_mul_self [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    {U : Matrix n k ℝ} (hU : Uᵀ * U = 1) : (1 - U * Uᵀ) * U = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, mul_transpose_mul_self_of_orthogonal hU, sub_self]
/-- Left annihilation `Uᵀ * (1 - U * Uᵀ) = 0` when `Uᵀ * U = 1`. -/
theorem transpose_mul_one_sub_mul_transpose [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    {U : Matrix n k ℝ} (hU : Uᵀ * U = 1) : Uᵀ * (1 - U * Uᵀ) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hU, Matrix.one_mul, sub_self]
/-- Idempotence of the complementary projector `1 - U * Uᵀ` when `Uᵀ * U = 1`. -/
theorem one_sub_mul_transpose_idempotent [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    {U : Matrix n k ℝ} (hU : Uᵀ * U = 1) : (1 - U * Uᵀ) * (1 - U * Uᵀ) = 1 - U * Uᵀ := by
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, one_sub_mul_transpose_mul_self hU,
    Matrix.zero_mul, sub_zero]
/-- Loewner nonnegativity `0 ≤ U * Uᵀ` for any real rectangular matrix `U`. -/
theorem mul_transpose_nonneg [Fintype k] (U : Matrix n k ℝ) :
    (0 : Matrix n n ℝ) ≤ U * Uᵀ := by
  rw [Matrix.le_iff, sub_zero]
  simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose U
/-- Loewner upper bound `1 - U * Uᵀ ≤ 1` for any real rectangular matrix `U`. -/
theorem one_sub_mul_transpose_le_one [DecidableEq n] [Fintype k] (U : Matrix n k ℝ) :
    1 - U * Uᵀ ≤ 1 := by
  rw [Matrix.le_iff, sub_sub_cancel]
  simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose U
/-- Loewner nonnegativity `0 ≤ 1 - U * Uᵀ` when `Uᵀ * U = 1`. -/
theorem one_sub_mul_transpose_nonneg [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    {U : Matrix n k ℝ} (hU : Uᵀ * U = 1) : (0 : Matrix n n ℝ) ≤ 1 - U * Uᵀ :=
  (posSemidef_one_sub_mul_transpose_aux hU).nonneg
/-- Loewner upper bound `U * Uᵀ ≤ 1` when `Uᵀ * U = 1`. -/
theorem mul_transpose_le_one [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    {U : Matrix n k ℝ} (hU : Uᵀ * U = 1) : U * Uᵀ ≤ 1 := by
  rw [Matrix.le_iff]; exact posSemidef_one_sub_mul_transpose_aux hU
end OrthogonalProjectorHelpers

section SpectralLMPAlgebra

variable {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]

/-- Exact right-inverse identity `spectralLMP U θ α μ * spectralLMPInv U θ α μ = 1`. -/
theorem spectralLMP_mul_spectralLMPInv {U : Matrix n k ℝ} (hU : Uᵀ * U = 1) {θ : k → ℝ} {α μ : ℝ}
    (hαμ : α + μ ≠ 0) (hθμ : ∀ i, θ i + μ ≠ 0) :
    spectralLMP U θ α μ * spectralLMPInv U θ α μ = 1 := by
  rw [spectralLMP_eq_orthoBlockDiag, spectralLMPInv_eq_orthoBlockDiag,
    orthoBlockDiag_mul_orthoBlockDiag hU,
    show (fun i ↦ 1 / (α + μ) * (θ i + μ) * ((α + μ) * (θ i + μ)⁻¹)) = fun _ ↦ 1 from
      funext fun i ↦ by field_simp [hαμ, hθμ i], orthoBlockDiag_one]

/-- Exact left-inverse identity `spectralLMPInv U θ α μ * spectralLMP U θ α μ = 1`. -/
theorem spectralLMPInv_mul_spectralLMP {U : Matrix n k ℝ} (hU : Uᵀ * U = 1) {θ : k → ℝ} {α μ : ℝ}
    (hαμ : α + μ ≠ 0) (hθμ : ∀ i, θ i + μ ≠ 0) :
    spectralLMPInv U θ α μ * spectralLMP U θ α μ = 1 := by
  rw [spectralLMPInv_eq_orthoBlockDiag, spectralLMP_eq_orthoBlockDiag,
    orthoBlockDiag_mul_orthoBlockDiag hU,
    show (fun i ↦ (α + μ) * (θ i + μ)⁻¹ * (1 / (α + μ) * (θ i + μ))) = fun _ ↦ 1 from
      funext fun i ↦ by field_simp [hαμ, hθμ i], orthoBlockDiag_one]

/-- Closed-form matrix inverse `(spectralLMP U θ α μ)⁻¹ = spectralLMPInv U θ α μ`. -/
theorem inv_spectralLMP {U : Matrix n k ℝ} (hU : Uᵀ * U = 1) {θ : k → ℝ} {α μ : ℝ}
    (hαμ : α + μ ≠ 0) (hθμ : ∀ i, θ i + μ ≠ 0) :
    (spectralLMP U θ α μ)⁻¹ = spectralLMPInv U θ α μ :=
  inv_eq_right_inv (spectralLMP_mul_spectralLMPInv hU hαμ hθμ)

/-- Closed-form matrix inverse `(spectralLMPInv U θ α μ)⁻¹ = spectralLMP U θ α μ`. -/
theorem inv_spectralLMPInv {U : Matrix n k ℝ} (hU : Uᵀ * U = 1) {θ : k → ℝ} {α μ : ℝ}
    (hαμ : α + μ ≠ 0) (hθμ : ∀ i, θ i + μ ≠ 0) :
    (spectralLMPInv U θ α μ)⁻¹ = spectralLMP U θ α μ :=
  inv_eq_right_inv (spectralLMPInv_mul_spectralLMP hU hαμ hθμ)

/-- Symmetric positive definiteness of `spectralLMP` when `Uᵀ * U = 1`, `0 < α + μ`, and
`∀ i, 0 < θ i + μ`. -/
theorem posDef_spectralLMP {U : Matrix n k ℝ} (hU : Uᵀ * U = 1) {θ : k → ℝ} {α μ : ℝ}
    (hαμ : 0 < α + μ) (hθμ : ∀ i, 0 < θ i + μ) : (spectralLMP U θ α μ).PosDef := by
  rw [spectralLMP_eq_orthoBlockDiag]
  exact posDef_orthoBlockDiag hU fun i ↦ mul_pos (one_div_pos.mpr hαμ) (hθμ i)

/-- Symmetric positive definiteness of `spectralLMPInv` when `Uᵀ * U = 1`, `0 < α + μ`, and
`∀ i, 0 < θ i + μ`. -/
theorem posDef_spectralLMPInv {U : Matrix n k ℝ} (hU : Uᵀ * U = 1) {θ : k → ℝ} {α μ : ℝ}
    (hαμ : 0 < α + μ) (hθμ : ∀ i, 0 < θ i + μ) : (spectralLMPInv U θ α μ).PosDef := by
  rw [spectralLMPInv_eq_orthoBlockDiag]
  exact posDef_orthoBlockDiag hU fun i ↦ mul_pos hαμ (inv_pos.mpr (hθμ i))

private lemma shifted_mul_eigvecs {A : Matrix n n ℝ} {U : Matrix n k ℝ} {θ : k → ℝ}
    (hAU : A * U = U * diagonal θ) (μ : ℝ) :
    (A + μ • 1) * U = U * diagonal (fun i ↦ θ i + μ) := by
  rw [Matrix.add_mul, hAU, Matrix.smul_mul, Matrix.one_mul, ← mul_diagonal_const, ← Matrix.mul_add,
    diagonal_add]

private lemma transpose_eigvecs_mul_shifted {A : Matrix n n ℝ} (hA : A.IsSymm)
    {U : Matrix n k ℝ} {θ : k → ℝ} (hAU : A * U = U * diagonal θ) (μ : ℝ) :
    Uᵀ * (A + μ • 1) = diagonal (fun i ↦ θ i + μ) * Uᵀ := by
  have hsymm : (A + μ • 1)ᵀ = A + μ • 1 := (hA.add (isSymm_one.smul μ)).eq
  simpa only [transpose_mul, hsymm, diagonal_transpose] using
    congrArg transpose (shifted_mul_eigvecs hAU μ)

/-- **Exact-eigenpair deflation on the preconditioner subspace**: if `Uᵀ * U = 1`,
`A * U = U * diagonal θ`, and `∀ i, θ i + μ ≠ 0`, then `spectralLMPInv U θ α μ * (A + μ • 1)` maps
every column of `U` to eigenvalue `α + μ`. -/
theorem spectralLMPInv_mul_shifted_mul_eigvecs {A : Matrix n n ℝ} {U : Matrix n k ℝ}
    (hU : Uᵀ * U = 1) {θ : k → ℝ} (hAU : A * U = U * diagonal θ) (α : ℝ) {μ : ℝ}
    (hθμ : ∀ i, θ i + μ ≠ 0) :
    spectralLMPInv U θ α μ * (A + μ • 1) * U = (α + μ) • U := by
  rw [Matrix.mul_assoc, shifted_mul_eigvecs hAU μ, spectralLMPInv_eq_orthoBlockDiag,
    orthoBlockDiag, Matrix.add_mul]
  have h1 : (1 - U * Uᵀ) * (U * diagonal (fun i ↦ θ i + μ)) = 0 := by
    rw [← Matrix.mul_assoc, one_sub_mul_transpose_mul_self hU, Matrix.zero_mul]
  have h2 : (U * diagonal (fun i ↦ (α + μ) * (θ i + μ)⁻¹) * Uᵀ) *
      (U * diagonal (fun i ↦ θ i + μ)) = (α + μ) • U := by
    rw [Matrix.mul_assoc (U * diagonal (fun i ↦ (α + μ) * (θ i + μ)⁻¹)) Uᵀ,
      ← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul, Matrix.mul_assoc, diagonal_mul_diagonal,
      show (fun i ↦ (α + μ) * (θ i + μ)⁻¹ * (θ i + μ)) = fun _ ↦ α + μ from
        funext fun i ↦ by rw [mul_assoc, inv_mul_cancel₀ (hθμ i), mul_one],
      mul_diagonal_const]
  rw [h1, h2, zero_add]

/-- **Exact-eigenpair preservation on the orthogonal complement**: for symmetric `A` satisfying
`A * U = U * diagonal θ` and `Uᵀ *ᵥ v = 0`, `spectralLMPInv U θ α μ * (A + μ • 1)` acts on `v`
identically as `A + μ • 1`. -/
theorem mulVec_spectralLMPInv_mul_shifted_of_orthogonal {A : Matrix n n ℝ} (hA : A.IsSymm)
    {U : Matrix n k ℝ} {θ : k → ℝ} (hAU : A * U = U * diagonal θ) (α μ : ℝ) {v : n → ℝ}
    (hv : Uᵀ *ᵥ v = 0) :
    (spectralLMPInv U θ α μ * (A + μ • 1)) *ᵥ v = (A + μ • 1) *ᵥ v := by
  set w := (A + μ • 1) *ᵥ v
  have hUw : Uᵀ *ᵥ w = 0 := by
    dsimp [w]
    rw [mulVec_mulVec, transpose_eigvecs_mul_shifted hA hAU μ, ← mulVec_mulVec, hv, mulVec_zero]
  rw [← mulVec_mulVec]
  change spectralLMPInv U θ α μ *ᵥ w = w
  rw [spectralLMPInv_def, add_mulVec, sub_mulVec, one_mulVec, smul_mulVec, ← mulVec_mulVec,
    ← mulVec_mulVec, hUw, mulVec_zero, mulVec_zero, sub_zero, smul_zero, add_zero]

/-- **Symmetric split-preconditioned exact-eigenpair deflation**: sandwiching `A + μ • 1` by
`CFC.sqrt (spectralLMPInv U θ α μ)` maps the `U`-subspace to `(α + μ) • (U * Uᵀ)` and preserves
`(1 - U * Uᵀ) * (A + μ • 1) * (1 - U * Uᵀ)` on the orthogonal complement. -/
theorem sqrt_spectralLMPInv_mul_shifted_mul_sqrt {A : Matrix n n ℝ} (hA : A.IsSymm)
    {U : Matrix n k ℝ} (hU : Uᵀ * U = 1) {θ : k → ℝ} (hAU : A * U = U * diagonal θ)
    {α μ : ℝ} (hαμ : 0 ≤ α + μ) (hθμ : ∀ i, 0 < θ i + μ) :
    CFC.sqrt (spectralLMPInv U θ α μ) * (A + μ • 1) * CFC.sqrt (spectralLMPInv U θ α μ) =
      (1 - U * Uᵀ) * (A + μ • 1) * (1 - U * Uᵀ) + (α + μ) • (U * Uᵀ) := by
  have hd_nn : ∀ i, 0 ≤ (α + μ) * (θ i + μ)⁻¹ :=
    fun i ↦ mul_nonneg hαμ (inv_nonneg.mpr (hθμ i).le)
  set s : k → ℝ := fun i ↦ Real.sqrt ((α + μ) * (θ i + μ)⁻¹)
  have hsqrt : CFC.sqrt (spectralLMPInv U θ α μ) = orthoBlockDiag U s := by
    rw [spectralLMPInv_eq_orthoBlockDiag, cfcSqrt_orthoBlockDiag hU hd_nn]
  set B := A + μ • 1
  have hcross_r : (1 - U * Uᵀ) * B * (U * diagonal s * Uᵀ) = 0 := by
    calc (1 - U * Uᵀ) * B * (U * diagonal s * Uᵀ)
        = (1 - U * Uᵀ) * (B * U) * diagonal s * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = ((1 - U * Uᵀ) * U) * diagonal (fun i ↦ θ i + μ) * diagonal s * Uᵀ := by
          dsimp [B]; rw [shifted_mul_eigvecs hAU μ]; simp only [Matrix.mul_assoc]
      _ = 0 := by
          rw [one_sub_mul_transpose_mul_self hU, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
  have hcross_l : (U * diagonal s * Uᵀ) * B * (1 - U * Uᵀ) = 0 := by
    calc (U * diagonal s * Uᵀ) * B * (1 - U * Uᵀ)
        = U * diagonal s * (Uᵀ * B) * (1 - U * Uᵀ) := by simp only [Matrix.mul_assoc]
      _ = U * diagonal s * diagonal (fun i ↦ θ i + μ) * (Uᵀ * (1 - U * Uᵀ)) := by
          dsimp [B]; rw [transpose_eigvecs_mul_shifted hA hAU μ]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [transpose_mul_one_sub_mul_transpose hU, Matrix.mul_zero]
  have hfn : (fun i ↦ s i * (θ i + μ) * s i) = fun _ ↦ α + μ := funext fun i ↦ by
    calc s i * (θ i + μ) * s i = (s i * s i) * (θ i + μ) := by ring
      _ = (α + μ) * (θ i + μ)⁻¹ * (θ i + μ) := by rw [Real.mul_self_sqrt (hd_nn i)]
      _ = α + μ := by rw [mul_assoc, inv_mul_cancel₀ (hθμ i).ne', mul_one]
  have hdiag_term : (U * diagonal s * Uᵀ) * B * (U * diagonal s * Uᵀ) = (α + μ) • (U * Uᵀ) := by
    calc (U * diagonal s * Uᵀ) * B * (U * diagonal s * Uᵀ)
        = U * diagonal s * (Uᵀ * (B * U)) * diagonal s * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * (diagonal s * diagonal (fun i ↦ θ i + μ) * diagonal s) * Uᵀ := by
          dsimp [B]; rw [shifted_mul_eigvecs hAU μ, ← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul]
          simp only [Matrix.mul_assoc]
      _ = (α + μ) • (U * Uᵀ) := by
          rw [diagonal_mul_diagonal, diagonal_mul_diagonal, hfn, mul_diagonal_const,
            Matrix.smul_mul]
  rw [hsqrt]; dsimp only [orthoBlockDiag]
  rw [Matrix.add_mul (1 - U * Uᵀ) (U * diagonal s * Uᵀ) B,
    Matrix.add_mul ((1 - U * Uᵀ) * B) (U * diagonal s * Uᵀ * B),
    Matrix.mul_add ((1 - U * Uᵀ) * B) (1 - U * Uᵀ) (U * diagonal s * Uᵀ),
    Matrix.mul_add (U * diagonal s * Uᵀ * B) (1 - U * Uᵀ) (U * diagonal s * Uᵀ),
    hcross_r, hcross_l, hdiag_term, add_zero, zero_add]
end SpectralLMPAlgebra

/-! ### 2. Finite-Precision Nyström Preconditioner -/

section NystromLMPDefs
variable {n k : Type*} [DecidableEq n] [Fintype k] [DecidableEq k]
/-- The **finite-precision Nyström limited memory preconditioner**
`P̂ = spectralLMP Û θ lam_k μ`. -/
noncomputable def nystromLMP (Û : Matrix n k ℝ) (θ : k → ℝ) (lam_k μ : ℝ) : Matrix n n ℝ :=
  spectralLMP Û θ lam_k μ
/-- Definitional unfolding of `nystromLMP`. -/
theorem nystromLMP_def (Û : Matrix n k ℝ) (θ : k → ℝ) (lam_k μ : ℝ) :
    nystromLMP Û θ lam_k μ = spectralLMP Û θ lam_k μ := by rfl
/-- The **inverse finite-precision Nyström limited memory preconditioner**
`P̂⁻¹ = spectralLMPInv Û θ lam_k μ`. -/
noncomputable def nystromLMPInv (Û : Matrix n k ℝ) (θ : k → ℝ) (lam_k μ : ℝ) : Matrix n n ℝ :=
  spectralLMPInv Û θ lam_k μ
/-- Definitional unfolding of `nystromLMPInv`. -/
theorem nystromLMPInv_def (Û : Matrix n k ℝ) (θ : k → ℝ) (lam_k μ : ℝ) :
    nystromLMPInv Û θ lam_k μ = spectralLMPInv Û θ lam_k μ := by rfl
@[simp, grind =] theorem nystromLMP_zero_left (θ : k → ℝ) (lam_k μ : ℝ) :
    nystromLMP (0 : Matrix n k ℝ) θ lam_k μ = 1 := by simp [nystromLMP_def]
@[simp, grind =] theorem nystromLMPInv_zero_left (θ : k → ℝ) (lam_k μ : ℝ) :
    nystromLMPInv (0 : Matrix n k ℝ) θ lam_k μ = 1 := by simp [nystromLMPInv_def]
/-- Symmetry of `nystromLMP`. -/
theorem isSymm_nystromLMP (Û : Matrix n k ℝ) (θ : k → ℝ) (lam_k μ : ℝ) :
    (nystromLMP Û θ lam_k μ).IsSymm := isSymm_spectralLMP Û θ lam_k μ
@[simp, grind =] theorem transpose_nystromLMP (Û : Matrix n k ℝ) (θ : k → ℝ) (lam_k μ : ℝ) :
    (nystromLMP Û θ lam_k μ)ᵀ = nystromLMP Û θ lam_k μ := (isSymm_nystromLMP Û θ lam_k μ).eq
/-- Symmetry of `nystromLMPInv`. -/
theorem isSymm_nystromLMPInv (Û : Matrix n k ℝ) (θ : k → ℝ) (lam_k μ : ℝ) :
    (nystromLMPInv Û θ lam_k μ).IsSymm := isSymm_spectralLMPInv Û θ lam_k μ
@[simp, grind =] theorem transpose_nystromLMPInv (Û : Matrix n k ℝ) (θ : k → ℝ) (lam_k μ : ℝ) :
    (nystromLMPInv Û θ lam_k μ)ᵀ = nystromLMPInv Û θ lam_k μ :=
  (isSymm_nystromLMPInv Û θ lam_k μ).eq
/-- Additive decomposition of `nystromLMP` into scaled approximation plus complement. -/
theorem nystromLMP_eq_smul_approx_add_compl (Û : Matrix n k ℝ) (θ : k → ℝ) (lam_k μ : ℝ) :
    nystromLMP Û θ lam_k μ =
      (1 / (lam_k + μ)) • (Û * diagonal θ * Ûᵀ + μ • (Û * Ûᵀ)) + (1 - Û * Ûᵀ) := by
  rw [nystromLMP_def, spectralLMP_def]
  have hdiag : diagonal (fun i ↦ θ i + μ) = diagonal θ + μ • (1 : Matrix k k ℝ) := by
    ext i j; by_cases h : i = j <;> simp [h]
  rw [hdiag, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    add_comm]
end NystromLMPDefs

section NystromLMPSpectral

variable {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]

/-- Positive definiteness of `nystromLMP`. -/
theorem posDef_nystromLMP {Û : Matrix n k ℝ} (hÛ : Ûᵀ * Û = 1) {θ : k → ℝ} {lam_k μ : ℝ}
    (hlam_μ : 0 < lam_k + μ) (hθ : ∀ i, lam_k ≤ θ i) : (nystromLMP Û θ lam_k μ).PosDef :=
  posDef_spectralLMP hÛ hlam_μ fun i ↦ by linarith [hθ i]

/-- Positive definiteness of `nystromLMPInv`. -/
theorem posDef_nystromLMPInv {Û : Matrix n k ℝ} (hÛ : Ûᵀ * Û = 1) {θ : k → ℝ} {lam_k μ : ℝ}
    (hlam_μ : 0 < lam_k + μ) (hθ : ∀ i, lam_k ≤ θ i) : (nystromLMPInv Û θ lam_k μ).PosDef :=
  posDef_spectralLMPInv hÛ hlam_μ fun i ↦ by linarith [hθ i]

/-- Exact inverse `(nystromLMPInv Û θ lam_k μ)⁻¹ = nystromLMP Û θ lam_k μ`. -/
theorem inv_nystromLMPInv {Û : Matrix n k ℝ} (hÛ : Ûᵀ * Û = 1) {θ : k → ℝ} {lam_k μ : ℝ}
    (hlam_μ : 0 < lam_k + μ) (hθ : ∀ i, lam_k ≤ θ i) :
    (nystromLMPInv Û θ lam_k μ)⁻¹ = nystromLMP Û θ lam_k μ :=
  inv_spectralLMPInv hÛ hlam_μ.ne' fun i ↦ (by linarith [hθ i] : 0 < θ i + μ).ne'

/-- Exact inverse `(nystromLMP Û θ lam_k μ)⁻¹ = nystromLMPInv Û θ lam_k μ`. -/
theorem inv_nystromLMP {Û : Matrix n k ℝ} (hÛ : Ûᵀ * Û = 1) {θ : k → ℝ} {lam_k μ : ℝ}
    (hlam_μ : 0 < lam_k + μ) (hθ : ∀ i, lam_k ≤ θ i) :
    (nystromLMP Û θ lam_k μ)⁻¹ = nystromLMPInv Û θ lam_k μ :=
  inv_spectralLMP hÛ hlam_μ.ne' fun i ↦ (by linarith [hθ i] : 0 < θ i + μ).ne'

/-- Closed-form positive semidefinite matrix square root of `nystromLMPInv`. -/
theorem cfcSqrt_nystromLMPInv {Û : Matrix n k ℝ} (hÛ : Ûᵀ * Û = 1) {θ : k → ℝ}
    {lam_k μ : ℝ} (hlam_μ : 0 ≤ lam_k + μ) (hd : ∀ i, 0 < θ i + μ) :
    CFC.sqrt (nystromLMPInv Û θ lam_k μ) =
      1 - Û * Ûᵀ + Û * diagonal (fun i ↦ Real.sqrt ((lam_k + μ) * (θ i + μ)⁻¹)) * Ûᵀ := by
  have hd_nn : ∀ i, 0 ≤ (lam_k + μ) * (θ i + μ)⁻¹ := fun i ↦
    mul_nonneg hlam_μ (inv_nonneg.mpr (hd i).le)
  rw [nystromLMPInv_def, spectralLMPInv_eq_orthoBlockDiag, cfcSqrt_orthoBlockDiag hÛ hd_nn,
    orthoBlockDiag]

/-- Loewner upper bound `nystromLMPInv Û θ lam_k μ ≤ 1`. -/
theorem nystromLMPInv_le_one {m : Type*} [DecidableEq m] (Û : Matrix m k ℝ)
    {θ : k → ℝ} {lam_k μ : ℝ} (hlam_μ : 0 < lam_k + μ) (hθ : ∀ i, lam_k ≤ θ i) :
    nystromLMPInv Û θ lam_k μ ≤ 1 := by
  rw [nystromLMPInv_def, spectralLMPInv_eq_orthoBlockDiag]
  refine orthoBlockDiag_le_one Û fun i ↦ ?_
  rw [← div_eq_mul_inv, div_le_one (by linarith [hθ i])]; linarith [hθ i]

/-- Loewner lower bound `1 ≤ nystromLMP Û θ lam_k μ`. -/
theorem one_le_nystromLMP {m : Type*} [DecidableEq m] (Û : Matrix m k ℝ)
    {θ : k → ℝ} {lam_k μ : ℝ} (hlam_μ : 0 < lam_k + μ) (hθ : ∀ i, lam_k ≤ θ i) :
    1 ≤ nystromLMP Û θ lam_k μ := by
  rw [nystromLMP_def, spectralLMP_eq_orthoBlockDiag]
  refine one_le_orthoBlockDiag Û fun i ↦ ?_
  rw [one_div_mul_eq_div, one_le_div hlam_μ]; linarith [hθ i]

private lemma norm_le_one_of_posSemidef_le_one {M : Matrix n n ℝ} (hM : M.PosSemidef)
    (hle : M ≤ 1) : ‖M‖ ≤ 1 := by
  have heq : ‖M‖ = hM.isHermitian.isSymm.maxEigenvalue := hM.maxEigenvalue_eq_l2_opNorm.symm
  by_cases hne : Nonempty n
  · rw [heq]
    refine (hM.isHermitian.isSymm.maxEigenvalue_le_of_le isSymm_one hle).trans ?_
    exact isSymm_one.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ by rw [one_mulVec, one_mul]
  · have _ : IsEmpty n := not_nonempty_iff.mp hne
    rw [Subsingleton.elim M 0, norm_zero]; exact zero_le_one

/-- Euclidean operator norm bound `‖nystromLMPInv Û θ lam_k μ‖ ≤ 1`. -/
theorem norm_nystromLMPInv_le_one {Û : Matrix n k ℝ} (hÛ : Ûᵀ * Û = 1) {θ : k → ℝ} {lam_k μ : ℝ}
    (hlam_μ : 0 < lam_k + μ) (hθ : ∀ i, lam_k ≤ θ i) : ‖nystromLMPInv Û θ lam_k μ‖ ≤ 1 :=
  norm_le_one_of_posSemidef_le_one (posDef_nystromLMPInv hÛ hlam_μ hθ).posSemidef
    (nystromLMPInv_le_one Û hlam_μ hθ)

/-- Euclidean operator norm bound `‖CFC.sqrt (nystromLMPInv Û θ lam_k μ)‖ ≤ 1`. -/
theorem norm_sqrt_nystromLMPInv_le_one {Û : Matrix n k ℝ} (hÛ : Ûᵀ * Û = 1) {θ : k → ℝ}
    {lam_k μ : ℝ} (hlam_μ : 0 < lam_k + μ) (hθ : ∀ i, lam_k ≤ θ i) :
    ‖CFC.sqrt (nystromLMPInv Û θ lam_k μ)‖ ≤ 1 := by
  refine norm_le_one_of_posSemidef_le_one (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)) ?_
  rw [cfcSqrt_nystromLMPInv hÛ hlam_μ.le (fun i ↦ by linarith [hθ i]), ← orthoBlockDiag]
  refine orthoBlockDiag_le_one Û fun i ↦ Real.sqrt_le_one.mpr ?_
  rw [← div_eq_mul_inv, div_le_one (by linarith [hθ i])]; linarith [hθ i]

/-- Exact Euclidean operator norm `‖nystromLMPInv Û θ lam_k μ‖ = 1` whenever
`(∃ i, θ i = lam_k) ∨ Fintype.card k < Fintype.card n`. -/
theorem norm_nystromLMPInv_eq_one {Û : Matrix n k ℝ} (hÛ : Ûᵀ * Û = 1) {θ : k → ℝ} {lam_k μ : ℝ}
    (hlam_μ : 0 < lam_k + μ) (hθ : ∀ i, lam_k ≤ θ i)
    (h1 : (∃ i, θ i = lam_k) ∨ Fintype.card k < Fintype.card n) :
    ‖nystromLMPInv Û θ lam_k μ‖ = 1 := by
  refine le_antisymm (norm_nystromLMPInv_le_one hÛ hlam_μ hθ) ?_
  have hpsd := (posDef_nystromLMPInv hÛ hlam_μ hθ).posSemidef
  refine le_trans ?_ hpsd.maxEigenvalue_eq_l2_opNorm.le
  rcases h1 with ⟨i₀, hi₀⟩ | hcard
  · let e : k → ℝ := Pi.single i₀ 1
    let v : n → ℝ := Û *ᵥ e
    have hv_dot : dotProduct v v = 1 := by
      dsimp [v]; rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hÛ, one_mulVec]; simp [e]
    have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv_dot
    have hdiag_e : diagonal (fun i ↦ (θ i + μ)⁻¹) *ᵥ e = (lam_k + μ)⁻¹ • e := by
      ext j; by_cases hj : j = i₀
      · subst hj; simp [e, hi₀, mulVec_diagonal]
      · simp [e, hj, mulVec_diagonal]
    have heig : nystromLMPInv Û θ lam_k μ *ᵥ v = (1 : ℝ) • v := by
      dsimp [v]
      rw [nystromLMPInv_def, spectralLMPInv_def, add_mulVec, sub_mulVec, one_mulVec, smul_mulVec,
        mulVec_mulVec, mul_transpose_mul_self_of_orthogonal hÛ, sub_self, zero_add, mulVec_mulVec,
        Matrix.mul_assoc (Û * diagonal (fun i ↦ (θ i + μ)⁻¹)), hÛ, Matrix.mul_one,
        ← mulVec_mulVec, hdiag_e, mulVec_smul, smul_smul, mul_inv_cancel₀ hlam_μ.ne']
    exact (hpsd.isHermitian.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul hv_ne heig).2
  · have hnot_inj : ¬ Function.Injective Ûᵀ.mulVecLin := fun hinj ↦ by
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      rw [Module.finrank_pi, Module.finrank_pi] at hle
      exact not_le_of_gt hcard hle
    rw [injective_iff_map_eq_zero] at hnot_inj; push Not at hnot_inj
    obtain ⟨v, hv0, hv_ne⟩ := hnot_inj
    have hUv : Ûᵀ *ᵥ v = 0 := hv0
    have heig : nystromLMPInv Û θ lam_k μ *ᵥ v = (1 : ℝ) • v := by
      rw [nystromLMPInv_def, spectralLMPInv_def, add_mulVec, sub_mulVec, one_mulVec, smul_mulVec,
        ← mulVec_mulVec, ← mulVec_mulVec, hUv, mulVec_zero, mulVec_zero, sub_zero, smul_zero,
        add_zero, one_smul]
    exact (hpsd.isHermitian.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul hv_ne heig).2

/-- **Exact preconditioned Nyström approximation identity** for `Â_N = Û * diagonal θ * Ûᵀ`. -/
theorem sqrt_nystromLMPInv_mul_approx_shifted_mul_sqrt {Û : Matrix n k ℝ} (hÛ : Ûᵀ * Û = 1)
    {θ : k → ℝ} {lam_k μ : ℝ} (hlam_μ : 0 < lam_k + μ) (hθ : ∀ i, lam_k ≤ θ i) :
    CFC.sqrt (nystromLMPInv Û θ lam_k μ) * (Û * diagonal θ * Ûᵀ + μ • 1) *
        CFC.sqrt (nystromLMPInv Û θ lam_k μ) =
      μ • (1 - Û * Ûᵀ) + (lam_k + μ) • (Û * Ûᵀ) := by
  have hÂU : (Û * diagonal θ * Ûᵀ) * Û = Û * diagonal θ := by
    rw [Matrix.mul_assoc (Û * diagonal θ), hÛ, Matrix.mul_one]
  rw [nystromLMPInv_def, sqrt_spectralLMPInv_mul_shifted_mul_sqrt
    (isSymm_mul_diagonal_mul_transpose Û θ) hÛ hÂU hlam_μ.le (fun i ↦ by linarith [hθ i])]
  have h0 : (1 - Û * Ûᵀ) * (Û * diagonal θ * Ûᵀ) = 0 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, one_sub_mul_transpose_mul_self hÛ,
      Matrix.zero_mul, Matrix.zero_mul]
  rw [Matrix.mul_add, h0, zero_add, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    one_sub_mul_transpose_idempotent hÛ]

end NystromLMPSpectral

/-! ### 3. Condition Bound Quantities and Split-Preconditioned Shifted Operator -/

section ConditionBoundDefs

/-- Lower bound quantity `b_low = max 1 ((lam_k + μ - norm_ℰ) / (μ + lam_min))`. -/
noncomputable def precondCondLowerBound (lam_k μ lam_min norm_ℰ : ℝ) : ℝ :=
  max 1 ((lam_k + μ - norm_ℰ) / (μ + lam_min))

/-- Definitional unfolding of `precondCondLowerBound`. -/
theorem precondCondLowerBound_def (lam_k μ lam_min norm_ℰ : ℝ) :
    precondCondLowerBound lam_k μ lam_min norm_ℰ =
      max 1 ((lam_k + μ - norm_ℰ) / (μ + lam_min)) := by rfl

@[simp, grind =] theorem precondCondLowerBound_zero_err (lam_k μ lam_min : ℝ) :
    precondCondLowerBound lam_k μ lam_min 0 = max 1 ((lam_k + μ) / (μ + lam_min)) := by
  simp [precondCondLowerBound_def]

/-- Upper bound quantity `b_upp = 1 + (lam_k + norm_E + 2 * norm_ℰ) / (μ - norm_ℰ)`. -/
noncomputable def precondCondUpperBound (lam_k μ norm_E norm_ℰ : ℝ) : ℝ :=
  1 + (lam_k + norm_E + 2 * norm_ℰ) / (μ - norm_ℰ)

/-- Definitional unfolding of `precondCondUpperBound`. -/
theorem precondCondUpperBound_def (lam_k μ norm_E norm_ℰ : ℝ) :
    precondCondUpperBound lam_k μ norm_E norm_ℰ =
      1 + (lam_k + norm_E + 2 * norm_ℰ) / (μ - norm_ℰ) := by rfl

@[simp, grind =] theorem precondCondUpperBound_zero_err (lam_k μ norm_E : ℝ) :
    precondCondUpperBound lam_k μ norm_E 0 = 1 + (lam_k + norm_E) / μ := by
  simp [precondCondUpperBound_def]

/-- Verbatim SPD upper bound quantity `b_uppspd`. -/
noncomputable def precondCondSpdUpperBound (lam_k μ lam_min norm_E norm_ℰ : ℝ) : ℝ :=
  (lam_k + μ + norm_E + norm_ℰ) * (1 / (lam_k + μ) + (norm_ℰ + 1) / (lam_min + μ))

/-- Definitional unfolding of `precondCondSpdUpperBound`. -/
theorem precondCondSpdUpperBound_def (lam_k μ lam_min norm_E norm_ℰ : ℝ) :
    precondCondSpdUpperBound lam_k μ lam_min norm_E norm_ℰ =
      (lam_k + μ + norm_E + norm_ℰ) * (1 / (lam_k + μ) + (norm_ℰ + 1) / (lam_min + μ)) := by rfl

@[simp, grind =] theorem precondCondSpdUpperBound_zero_err (lam_k μ lam_min norm_E : ℝ) :
    precondCondSpdUpperBound lam_k μ lam_min norm_E 0 =
      (lam_k + μ + norm_E) * (1 / (lam_k + μ) + 1 / (lam_min + μ)) := by
  simp [precondCondSpdUpperBound_def]

/-- Unconditional general SPD upper bound valid for all `0 < lam_k + μ`. -/
noncomputable def precondCondSpdGeneralUpperBound (lam_k μ lam_min norm_E norm_ℰ : ℝ) : ℝ :=
  (lam_k + μ + norm_E + norm_ℰ) *
    ((1 / (lam_k + μ)) * (1 + norm_ℰ / (lam_min + μ)) + 1 / (lam_min + μ))

/-- Definitional unfolding of `precondCondSpdGeneralUpperBound`. -/
theorem precondCondSpdGeneralUpperBound_def (lam_k μ lam_min norm_E norm_ℰ : ℝ) :
    precondCondSpdGeneralUpperBound lam_k μ lam_min norm_E norm_ℰ =
      (lam_k + μ + norm_E + norm_ℰ) *
        ((1 / (lam_k + μ)) * (1 + norm_ℰ / (lam_min + μ)) + 1 / (lam_min + μ)) := by rfl

@[simp, grind =] theorem precondCondSpdGeneralUpperBound_zero_err (lam_k μ lam_min norm_E : ℝ) :
    precondCondSpdGeneralUpperBound lam_k μ lam_min norm_E 0 =
      (lam_k + μ + norm_E) * (1 / (lam_k + μ) + 1 / (lam_min + μ)) := by
  simp [precondCondSpdGeneralUpperBound_def]

/-- Necessary and sufficient comparison: `precondCondSpdGeneralUpperBound ≤
precondCondSpdUpperBound` holds if and only if `1 ≤ lam_k + μ ∨ norm_ℰ = 0`. -/
theorem precondCondSpdGeneralUpperBound_le_iff {lam_k μ lam_min norm_E norm_ℰ : ℝ}
    (hlam_μ : 0 < lam_k + μ) (hmin : 0 < lam_min + μ) (hE : 0 ≤ norm_E) (hℰ : 0 ≤ norm_ℰ) :
    precondCondSpdGeneralUpperBound lam_k μ lam_min norm_E norm_ℰ ≤
        precondCondSpdUpperBound lam_k μ lam_min norm_E norm_ℰ ↔
      1 ≤ lam_k + μ ∨ norm_ℰ = 0 := by
  have hfac_pos : 0 < lam_k + μ + norm_E + norm_ℰ := by linarith
  have hdiff : precondCondSpdUpperBound lam_k μ lam_min norm_E norm_ℰ -
      precondCondSpdGeneralUpperBound lam_k μ lam_min norm_E norm_ℰ =
      (lam_k + μ + norm_E + norm_ℰ) *
        (((lam_k + μ - 1) * norm_ℰ) / ((lam_k + μ) * (lam_min + μ))) := by
    rw [precondCondSpdUpperBound_def, precondCondSpdGeneralUpperBound_def]
    field_simp [hlam_μ.ne', hmin.ne']; ring
  rw [← sub_nonneg, hdiff, mul_nonneg_iff_of_pos_left hfac_pos, div_eq_mul_inv,
    mul_nonneg_iff_of_pos_right (inv_pos.mpr (mul_pos hlam_μ hmin))]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_cases hℰ0 : norm_ℰ = 0
    · exact Or.inr hℰ0
    · exact Or.inl (by linarith [nonneg_of_mul_nonneg_left h (lt_of_le_of_ne hℰ (Ne.symm hℰ0))])
  · rcases h with h1 | rfl
    · exact mul_nonneg (sub_nonneg.mpr h1) hℰ
    · simp
end ConditionBoundDefs

section SplitPrecondShiftedDefs
/-- If `A` is positive definite and `0 ≤ μ`, then `A + μ • 1` is positive definite. -/
theorem posDef_shifted_of_posDef {n : Type*} [DecidableEq n] {A : Matrix n n ℝ} (hApd : A.PosDef)
    {μ : ℝ} (hμ : 0 ≤ μ) : (A + μ • 1).PosDef := by
  rcases eq_or_lt_of_le hμ with rfl | hμ_pos
  · simpa using hApd
  · exact hApd.add (PosDef.one.smul hμ_pos)
private lemma transpose_cfcSqrt {n : Type*} [Fintype n] (M : Matrix n n ℝ)
    [NonUnitalContinuousFunctionalCalculus ℝ (Matrix n n ℝ) IsSelfAdjoint] :
    (CFC.sqrt M)ᵀ = CFC.sqrt M :=
  (conjTranspose_eq_transpose_of_trivial _).symm.trans
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian.eq

variable {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]

/-- The **split-preconditioned shifted coefficient matrix** `P̂⁻¹/² * (A + μ • 1) * P̂⁻¹/²`. -/
noncomputable def splitPrecondShifted (A : Matrix n n ℝ) (Û : Matrix n k ℝ) (θ : k → ℝ)
    (lam_k μ : ℝ) : Matrix n n ℝ :=
  CFC.sqrt (nystromLMPInv Û θ lam_k μ) * (A + μ • 1) * CFC.sqrt (nystromLMPInv Û θ lam_k μ)
/-- Definitional unfolding of `splitPrecondShifted`. -/
theorem splitPrecondShifted_def (A : Matrix n n ℝ) (Û : Matrix n k ℝ) (θ : k → ℝ) (lam_k μ : ℝ) :
    splitPrecondShifted A Û θ lam_k μ =
      CFC.sqrt (nystromLMPInv Û θ lam_k μ) * (A + μ • 1) *
        CFC.sqrt (nystromLMPInv Û θ lam_k μ) := by rfl
@[simp, grind =] theorem splitPrecondShifted_zero_left (A : Matrix n n ℝ) (θ : k → ℝ)
    (lam_k μ : ℝ) : splitPrecondShifted A (0 : Matrix n k ℝ) θ lam_k μ = A + μ • 1 := by
  simp [splitPrecondShifted_def]
@[simp, grind =] theorem transpose_splitPrecondShifted (A : Matrix n n ℝ) (Û : Matrix n k ℝ)
    (θ : k → ℝ) (lam_k μ : ℝ) :
    (splitPrecondShifted A Û θ lam_k μ)ᵀ = splitPrecondShifted Aᵀ Û θ lam_k μ := by
  rw [splitPrecondShifted_def, splitPrecondShifted_def, transpose_mul, transpose_mul,
    transpose_cfcSqrt, transpose_add, transpose_smul, transpose_one, Matrix.mul_assoc]
/-- Symmetry of `splitPrecondShifted` when `A` is symmetric. -/
theorem isSymm_splitPrecondShifted {A : Matrix n n ℝ} (hA : A.IsSymm) (Û : Matrix n k ℝ)
    (θ : k → ℝ) (lam_k μ : ℝ) : (splitPrecondShifted A Û θ lam_k μ).IsSymm := by
  rw [IsSymm, transpose_splitPrecondShifted, hA.eq]
/-- Symmetric positive definiteness of `splitPrecondShifted`. -/
theorem posDef_splitPrecondShifted {A : Matrix n n ℝ} {Û : Matrix n k ℝ} {θ : k → ℝ}
    {lam_k μ : ℝ} (hAμ : (A + μ • 1).PosDef) (hÛ : Ûᵀ * Û = 1) (hlam_μ : 0 < lam_k + μ)
    (hθ : ∀ i, lam_k ≤ θ i) : (splitPrecondShifted A Û θ lam_k μ).PosDef := by
  have hunit : IsUnit (CFC.sqrt (nystromLMPInv Û θ lam_k μ)) :=
    (posDef_nystromLMPInv hÛ hlam_μ hθ).isStrictlyPositive.isUnit_cfcSqrt _
  have htr : (CFC.sqrt (nystromLMPInv Û θ lam_k μ))ᴴ = CFC.sqrt (nystromLMPInv Û θ lam_k μ) := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_cfcSqrt]
  rw [splitPrecondShifted_def]; nth_rewrite 1 [← htr]
  exact hAμ.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.mpr hunit)
end SplitPrecondShiftedDefs

/-! ### 4. Exact-Deflation Witness on `Fin 2` -/

section ExactDeflationWitness

private lemma isSymm_minEigenvalue_congr_eq {n : Type*} [Fintype n] {M₁ M₂ : Matrix n n ℝ}
    (h₁ : M₁.IsSymm) (h₂ : M₂.IsSymm) (h : M₁ = M₂) : h₁.minEigenvalue = h₂.minEigenvalue := by
  subst h; rfl

private lemma isSymm_maxEigenvalue_congr_eq {n : Type*} [Fintype n] {M₁ M₂ : Matrix n n ℝ}
    (h₁ : M₁.IsSymm) (h₂ : M₂.IsSymm) (h : M₁ = M₂) : h₁.maxEigenvalue = h₂.maxEigenvalue := by
  subst h; rfl

private lemma maxEigenvalue_diagonal_two {a b : ℝ} (hab : b ≤ a)
    (hS : (diagonal ![a, b]).IsSymm) : hS.maxEigenvalue = a := by
  refine le_antisymm (hS.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ ?_) ?_
  · simp only [mulVec_diagonal, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]; nlinarith [sq_nonneg (c 1)]
  · have hv : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by have := congrFun h0 0; norm_num at this
    exact (hS.eigenvalue_mem_Icc_of_mulVec_eq_smul hv
      (by ext i; fin_cases i <;> simp [mulVec_diagonal])).2

private lemma minEigenvalue_diagonal_two {a b : ℝ} (hab : b ≤ a)
    (hS : (diagonal ![a, b]).IsSymm) : hS.minEigenvalue = b := by
  refine le_antisymm ?_ (hS.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ ?_)
  · have hv : (![0, 1] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by have := congrFun h0 1; norm_num at this
    exact (hS.eigenvalue_mem_Icc_of_mulVec_eq_smul hv
      (by ext i; fin_cases i <;> simp [mulVec_diagonal])).1
  · simp only [mulVec_diagonal, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]; nlinarith [sq_nonneg (c 0)]

/-- **Exact-deflation witness on `Fin 2` (`ℰ = 0`)**: reduces `κ₂` from `10` to `1`. -/
theorem exists_exact_deflation_witness_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (Û : Matrix (Fin 2) (Fin 2) ℝ) (θ : Fin 2 → ℝ)
      (hApd : A.PosDef) (hAμ : (A + (1 : ℝ) • 1).PosDef)
      (hÛ : Ûᵀ * Û = 1) (hθ : ∀ i, (1 : ℝ) ≤ θ i),
      hAμ.spectralCond = 10 ∧ nystromLMPInv Û θ 1 1 ≠ 1 ∧
      (posDef_splitPrecondShifted hAμ hÛ (by norm_num : (0 : ℝ) < 1 + 1) hθ).spectralCond = 1 ∧
      precondCondLowerBound 1 1 hApd.isHermitian.isSymm.minEigenvalue 0 = 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![19, 1]
  let Û : Matrix (Fin 2) (Fin 2) ℝ := 1; let θ : Fin 2 → ℝ := ![19, 1]
  have hApd : A.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hAμ_eq : A + (1 : ℝ) • 1 = diagonal ![20, 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A] <;> norm_num
  have hAμ : (A + (1 : ℝ) • 1).PosDef :=
    hAμ_eq ▸ PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hÛ : Ûᵀ * Û = 1 := by simp [Û]
  have hθ : ∀ i, (1 : ℝ) ≤ θ i := fun i ↦ by fin_cases i <;> simp [θ]
  have hA_min : hApd.isHermitian.isSymm.minEigenvalue = 1 :=
    minEigenvalue_diagonal_two (by norm_num) hApd.isHermitian.isSymm
  have hAμ_cond : hAμ.spectralCond = 10 := by
    rw [PosDef.spectralCond_def,
      isSymm_maxEigenvalue_congr_eq _ (isSymm_diagonal ![20, 2]) hAμ_eq,
      isSymm_minEigenvalue_congr_eq _ (isSymm_diagonal ![20, 2]) hAμ_eq,
      maxEigenvalue_diagonal_two (by norm_num) _, minEigenvalue_diagonal_two (by norm_num) _]
    norm_num
  have hPinv_ne : nystromLMPInv Û θ 1 1 ≠ 1 := fun h1 ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h1
    simp [nystromLMPInv_def, spectralLMPInv_def, Û, θ] at h00; norm_num at h00
  have hsplit_eq : splitPrecondShifted A Û θ 1 1 = (2 : ℝ) • 1 := by
    rw [splitPrecondShifted_def, show A = Û * diagonal θ * Ûᵀ by simp [A, Û, θ],
      sqrt_nystromLMPInv_mul_approx_shifted_mul_sqrt hÛ (by norm_num) hθ]
    simp [Û]; norm_num
  set hPD := posDef_splitPrecondShifted hAμ hÛ (by norm_num : (0 : ℝ) < 1 + 1) hθ
  have hsplit_cond : hPD.spectralCond = 1 := by
    refine le_antisymm ?_ hPD.one_le_spectralCond
    have hle := hPD.spectralCond_le_of_rayleigh_bounds (lo := 2) (hi := 2) (by norm_num)
      (fun c ↦ by rw [hsplit_eq, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul])
      (fun c ↦ by rw [hsplit_eq, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul])
    norm_num at hle; exact hle
  refine ⟨A, Û, θ, hApd, hAμ, hÛ, hθ, hAμ_cond, hPinv_ne, hsplit_cond, ?_⟩
  rw [precondCondLowerBound_zero_err, hA_min]; norm_num

end ExactDeflationWitness

end Papers.arxiv_2205_13355

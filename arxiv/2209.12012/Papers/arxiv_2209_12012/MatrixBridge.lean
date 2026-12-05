module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna,
"p-adic Magic Contractions, p-adic von Neumann Inequality and p-adic Sz.-Nagy Dilation",
arXiv:2209.12012 (v1), https://arxiv.org/abs/2209.12012. Original paper copyright (c) 2022
K. Mahesh Krishna, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Data.Matrix.Block
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Papers.arxiv_2209_12012.Defs

/-!
# Matrix Magic Contractions, Finite-Dimensional Operator Bridge, and p-adic Witnesses

This module formalizes the algebraic matrix formulation of magic contractions and Halmos block
dilations, the exact operator-matrix equivalence on finite-dimensional p-adic Hilbert spaces
`Fin d → K`, and explicit nonzero, non-unitary contractive magic contractions over `ℚ_[p]` on
`Fin 2 → ℚ_[p]` and `C₀(ℕ, ℚ_[p])` for K. Mahesh Krishna, *p-adic Magic Contractions, p-adic von
Neumann Inequality and p-adic Sz.-Nagy Dilation* (`arXiv:2209.12012v1`). All results are proved
under standard Lean axioms.

## Main declarations

- **Algebraic matrix magic contractions and Halmos block matrices (Remark 2.12, Problem 2.19)**:
  `starHalmosBlock`, `IsStarMagicDefectPair`,
  `IsStarMagicDefectPair.starHalmosBlock_mul_conjTranspose`,
  `IsStarMagicDefectPair.conjTranspose_mul_starHalmosBlock`, `IsStarMagicContraction`,
  `transposeHalmosBlock`, `IsTransposeMagicDefectPair`,
  `IsTransposeMagicDefectPair.transposeHalmosBlock_mul_transpose`,
  `IsTransposeMagicDefectPair.transpose_mul_transposeHalmosBlock`, `IsTransposeMagicContraction`.
- **Equivalence bridge to `Fin d → K` (Example 2.2)**: `toPadicCLM`,
  `norm_toPadicCLM_le_of_forall_le`, `isPadicAdjointPair_toPadicCLM`,
  `isPadicSelfAdjoint_toPadicCLM_iff`, `isPadicUnitary_toPadicCLM_iff`,
  `isMagicDefectPair_toPadicCLM_iff`, `isMagicContraction_toPadicCLM_iff`.
- **Non-trivial magic contractions over `ℚ_[p]` (Examples 2.2 and 2.3)**:
  `padicPythagoreanA`, `padicPythagoreanB`, `padicPythagorean_sq_add_sq`,
  `norm_padicPythagoreanA`, `padicFinTwoMagicOp`, `isMagicContraction_padicFinTwoMagicOp`,
  `padicFinTwoMagicOp_ne_zero`, `not_isPadicUnitary_padicFinTwoMagicOp`,
  `norm_padicFinTwoMagicOp_le_one`, `padicFinTwoDefect_mul_self_ne_zero`, `padicC0NatMagicOp`,
  `isMagicContraction_padicC0NatMagicOp`, `padicC0NatMagicOp_ne_zero`,
  `not_isPadicUnitary_padicC0NatMagicOp`, `norm_padicC0NatMagicOp_le_one`.
-/

public section

namespace Papers.arxiv_2209_12012

open NormedSpace ContinuousLinearMap Matrix
open scoped Matrix ZeroAtInfty

/-! ### Algebraic matrix magic contractions over star-rings and commutative rings -/

section StarHalmosDef

variable {n R : Type*} [Ring R] [StarRing R]

/-- The `2 × 2` block Halmos dilation matrix `[[T, M_{T*}], [M_T, -Tᴴ]]` over a `⋆`-ring. -/
def starHalmosBlock (T M_T M_Tstar : Matrix n n R) : Matrix (n ⊕ n) (n ⊕ n) R :=
  Matrix.fromBlocks T M_Tstar M_T (-Tᴴ)

/-- Definitional unfolding equality for `starHalmosBlock`. -/
theorem starHalmosBlock_def (T M_T M_Tstar : Matrix n n R) :
    starHalmosBlock T M_T M_Tstar = Matrix.fromBlocks T M_Tstar M_T (-Tᴴ) := by
  unfold starHalmosBlock; rfl

@[simp, grind =]
theorem starHalmosBlock_apply_inl_inl (T M_T M_Tstar : Matrix n n R) (i j : n) :
    starHalmosBlock T M_T M_Tstar (Sum.inl i) (Sum.inl j) = T i j := by
  rw [starHalmosBlock_def]; rfl

@[simp, grind =]
theorem starHalmosBlock_apply_inl_inr (T M_T M_Tstar : Matrix n n R) (i j : n) :
    starHalmosBlock T M_T M_Tstar (Sum.inl i) (Sum.inr j) = M_Tstar i j := by
  rw [starHalmosBlock_def]; rfl

@[simp, grind =]
theorem starHalmosBlock_apply_inr_inl (T M_T M_Tstar : Matrix n n R) (i j : n) :
    starHalmosBlock T M_T M_Tstar (Sum.inr i) (Sum.inl j) = M_T i j := by
  rw [starHalmosBlock_def]; rfl

@[simp, grind =]
theorem starHalmosBlock_apply_inr_inr (T M_T M_Tstar : Matrix n n R) (i j : n) :
    starHalmosBlock T M_T M_Tstar (Sum.inr i) (Sum.inr j) = (-Tᴴ) i j := by
  rw [starHalmosBlock_def]; rfl

end StarHalmosDef

section StarMagic

variable {n R : Type*} [Fintype n] [DecidableEq n] [Ring R] [StarRing R]

/-- Matrices `M_T, M_Tstar : Matrix n n R` form a *`⋆`-magic defect pair* for `T : Matrix n n R`
over a `⋆`-ring `R`. -/
def IsStarMagicDefectPair (T M_T M_Tstar : Matrix n n R) : Prop :=
  M_Tᴴ = M_T ∧ M_Tstarᴴ = M_Tstar ∧
    M_T ^ 2 = 1 - Tᴴ * T ∧ M_Tstar ^ 2 = 1 - T * Tᴴ ∧ T * M_T = M_Tstar * T

/-- Definitional characterization of `IsStarMagicDefectPair`. -/
theorem isStarMagicDefectPair_def (T M_T M_Tstar : Matrix n n R) :
    IsStarMagicDefectPair T M_T M_Tstar ↔
      M_Tᴴ = M_T ∧ M_Tstarᴴ = M_Tstar ∧
        M_T ^ 2 = 1 - Tᴴ * T ∧ M_Tstar ^ 2 = 1 - T * Tᴴ ∧ T * M_T = M_Tstar * T := by
  unfold IsStarMagicDefectPair; exact Iff.rfl

@[simp, grind =]
theorem isStarMagicDefectPair_iff {T M_T M_Tstar : Matrix n n R} :
    IsStarMagicDefectPair T M_T M_Tstar ↔
      M_Tᴴ = M_T ∧ M_Tstarᴴ = M_Tstar ∧
        M_T ^ 2 = 1 - Tᴴ * T ∧ M_Tstar ^ 2 = 1 - T * Tᴴ ∧ T * M_T = M_Tstar * T :=
  isStarMagicDefectPair_def T M_T M_Tstar

/-- Taking conjugate transposes of `T * M_T = M_Tstar * T` yields `M_T * Tᴴ = Tᴴ * M_Tstar`. -/
theorem IsStarMagicDefectPair.defect_mul_conjTranspose {T M_T M_Tstar : Matrix n n R}
    (h : IsStarMagicDefectPair T M_T M_Tstar) : M_T * Tᴴ = Tᴴ * M_Tstar := by
  rcases isStarMagicDefectPair_iff.mp h with ⟨hM, hMs, -, -, hTM⟩
  simpa only [conjTranspose_mul, hM, hMs] using congrArg Matrix.conjTranspose hTM

/-- Right unitary identity `U * Uᴴ = 1` for the Halmos block matrix of a `⋆`-magic defect pair. -/
theorem IsStarMagicDefectPair.starHalmosBlock_mul_conjTranspose {T M_T M_Tstar : Matrix n n R}
    (h : IsStarMagicDefectPair T M_T M_Tstar) :
    starHalmosBlock T M_T M_Tstar * (starHalmosBlock T M_T M_Tstar)ᴴ = 1 := by
  have hMT := h.defect_mul_conjTranspose
  rcases isStarMagicDefectPair_iff.mp h with ⟨hM, hMs, hsq, hssq, hTM⟩
  rw [starHalmosBlock_def, fromBlocks_conjTranspose, hM, hMs, conjTranspose_neg,
    conjTranspose_conjTranspose, fromBlocks_multiply]
  have h11 : T * Tᴴ + M_Tstar * M_Tstar = 1 := by rw [← sq, hssq, add_sub_cancel]
  have h12 : T * M_T + M_Tstar * -T = 0 := by rw [mul_neg, hTM, add_neg_cancel]
  have h21 : M_T * Tᴴ + -Tᴴ * M_Tstar = 0 := by rw [neg_mul, hMT, add_neg_cancel]
  have h22 : M_T * M_T + -Tᴴ * -T = 1 := by rw [← sq, neg_mul_neg, hsq, sub_add_cancel]
  rw [h11, h12, h21, h22, fromBlocks_one]

/-- Left unitary identity `Uᴴ * U = 1` for the Halmos block matrix of a `⋆`-magic defect pair. -/
theorem IsStarMagicDefectPair.conjTranspose_mul_starHalmosBlock {T M_T M_Tstar : Matrix n n R}
    (h : IsStarMagicDefectPair T M_T M_Tstar) :
    (starHalmosBlock T M_T M_Tstar)ᴴ * starHalmosBlock T M_T M_Tstar = 1 := by
  have hMT := h.defect_mul_conjTranspose
  rcases isStarMagicDefectPair_iff.mp h with ⟨hM, hMs, hsq, hssq, hTM⟩
  rw [starHalmosBlock_def, fromBlocks_conjTranspose, hM, hMs, conjTranspose_neg,
    conjTranspose_conjTranspose, fromBlocks_multiply]
  have h11 : Tᴴ * T + M_T * M_T = 1 := by rw [← sq, hsq, add_sub_cancel]
  have h12 : Tᴴ * M_Tstar + M_T * -Tᴴ = 0 := by rw [mul_neg, ← hMT, add_neg_cancel]
  have h21 : M_Tstar * T + -T * M_T = 0 := by rw [neg_mul, ← hTM, add_neg_cancel]
  have h22 : M_Tstar * M_Tstar + -T * -Tᴴ = 1 := by rw [← sq, neg_mul_neg, hssq, sub_add_cancel]
  rw [h11, h12, h21, h22, fromBlocks_one]

/-- A square matrix `T : Matrix n n R` over a `⋆`-ring `R` is a *`⋆`-magic contraction* if it
admits a `⋆`-magic defect pair `(M_T, M_Tstar)`. -/
def IsStarMagicContraction (T : Matrix n n R) : Prop :=
  ∃ M_T M_Tstar : Matrix n n R, IsStarMagicDefectPair T M_T M_Tstar

/-- Definitional characterization of `IsStarMagicContraction`. -/
theorem isStarMagicContraction_def (T : Matrix n n R) :
    IsStarMagicContraction T ↔
      ∃ M_T M_Tstar : Matrix n n R, IsStarMagicDefectPair T M_T M_Tstar := by
  unfold IsStarMagicContraction; exact Iff.rfl

@[simp, grind =]
theorem isStarMagicContraction_iff {T : Matrix n n R} :
    IsStarMagicContraction T ↔
      ∃ M_T M_Tstar : Matrix n n R,
        M_Tᴴ = M_T ∧ M_Tstarᴴ = M_Tstar ∧
          M_T ^ 2 = 1 - Tᴴ * T ∧ M_Tstar ^ 2 = 1 - T * Tᴴ ∧ T * M_T = M_Tstar * T :=
  isStarMagicContraction_def T

end StarMagic

section TransposeHalmosDef

variable {n R : Type*} [CommRing R]

/-- The `2 × 2` block Halmos dilation matrix `[[T, M_{T*}], [M_T, -Tᵀ]]` over a commutative
ring. -/
def transposeHalmosBlock (T M_T M_Tstar : Matrix n n R) : Matrix (n ⊕ n) (n ⊕ n) R :=
  Matrix.fromBlocks T M_Tstar M_T (-Tᵀ)

/-- Definitional unfolding equality for `transposeHalmosBlock`. -/
theorem transposeHalmosBlock_def (T M_T M_Tstar : Matrix n n R) :
    transposeHalmosBlock T M_T M_Tstar = Matrix.fromBlocks T M_Tstar M_T (-Tᵀ) := by
  unfold transposeHalmosBlock; rfl

@[simp, grind =]
theorem transposeHalmosBlock_apply_inl_inl (T M_T M_Tstar : Matrix n n R) (i j : n) :
    transposeHalmosBlock T M_T M_Tstar (Sum.inl i) (Sum.inl j) = T i j := by
  rw [transposeHalmosBlock_def]; rfl

@[simp, grind =]
theorem transposeHalmosBlock_apply_inl_inr (T M_T M_Tstar : Matrix n n R) (i j : n) :
    transposeHalmosBlock T M_T M_Tstar (Sum.inl i) (Sum.inr j) = M_Tstar i j := by
  rw [transposeHalmosBlock_def]; rfl

@[simp, grind =]
theorem transposeHalmosBlock_apply_inr_inl (T M_T M_Tstar : Matrix n n R) (i j : n) :
    transposeHalmosBlock T M_T M_Tstar (Sum.inr i) (Sum.inl j) = M_T i j := by
  rw [transposeHalmosBlock_def]; rfl

@[simp, grind =]
theorem transposeHalmosBlock_apply_inr_inr (T M_T M_Tstar : Matrix n n R) (i j : n) :
    transposeHalmosBlock T M_T M_Tstar (Sum.inr i) (Sum.inr j) = (-Tᵀ) i j := by
  rw [transposeHalmosBlock_def]; rfl

end TransposeHalmosDef

section TransposeMagic

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- Matrices `M_T, M_Tstar : Matrix n n R` form a *transpose magic defect pair* for
`T : Matrix n n R` over a commutative ring `R`. -/
def IsTransposeMagicDefectPair (T M_T M_Tstar : Matrix n n R) : Prop :=
  M_Tᵀ = M_T ∧ M_Tstarᵀ = M_Tstar ∧
    M_T ^ 2 = 1 - Tᵀ * T ∧ M_Tstar ^ 2 = 1 - T * Tᵀ ∧ T * M_T = M_Tstar * T

/-- Definitional characterization of `IsTransposeMagicDefectPair`. -/
theorem isTransposeMagicDefectPair_def (T M_T M_Tstar : Matrix n n R) :
    IsTransposeMagicDefectPair T M_T M_Tstar ↔
      M_Tᵀ = M_T ∧ M_Tstarᵀ = M_Tstar ∧
        M_T ^ 2 = 1 - Tᵀ * T ∧ M_Tstar ^ 2 = 1 - T * Tᵀ ∧ T * M_T = M_Tstar * T := by
  unfold IsTransposeMagicDefectPair; exact Iff.rfl

@[simp, grind =]
theorem isTransposeMagicDefectPair_iff {T M_T M_Tstar : Matrix n n R} :
    IsTransposeMagicDefectPair T M_T M_Tstar ↔
      M_Tᵀ = M_T ∧ M_Tstarᵀ = M_Tstar ∧
        M_T ^ 2 = 1 - Tᵀ * T ∧ M_Tstar ^ 2 = 1 - T * Tᵀ ∧ T * M_T = M_Tstar * T :=
  isTransposeMagicDefectPair_def T M_T M_Tstar

/-- Taking transposes of `T * M_T = M_Tstar * T` yields `M_T * Tᵀ = Tᵀ * M_Tstar`. -/
theorem IsTransposeMagicDefectPair.defect_mul_transpose {T M_T M_Tstar : Matrix n n R}
    (h : IsTransposeMagicDefectPair T M_T M_Tstar) : M_T * Tᵀ = Tᵀ * M_Tstar := by
  rcases isTransposeMagicDefectPair_iff.mp h with ⟨hM, hMs, -, -, hTM⟩
  simpa only [transpose_mul, hM, hMs] using congrArg Matrix.transpose hTM

/-- Right orthogonality identity `U * Uᵀ = 1` for the transpose Halmos block matrix. -/
theorem IsTransposeMagicDefectPair.transposeHalmosBlock_mul_transpose
    {T M_T M_Tstar : Matrix n n R} (h : IsTransposeMagicDefectPair T M_T M_Tstar) :
    transposeHalmosBlock T M_T M_Tstar * (transposeHalmosBlock T M_T M_Tstar)ᵀ = 1 := by
  have hMT := h.defect_mul_transpose
  rcases isTransposeMagicDefectPair_iff.mp h with ⟨hM, hMs, hsq, hssq, hTM⟩
  rw [transposeHalmosBlock_def, fromBlocks_transpose, hM, hMs, transpose_neg, transpose_transpose,
    fromBlocks_multiply]
  have h11 : T * Tᵀ + M_Tstar * M_Tstar = 1 := by rw [← sq, hssq, add_sub_cancel]
  have h12 : T * M_T + M_Tstar * -T = 0 := by rw [mul_neg, hTM, add_neg_cancel]
  have h21 : M_T * Tᵀ + -Tᵀ * M_Tstar = 0 := by rw [neg_mul, hMT, add_neg_cancel]
  have h22 : M_T * M_T + -Tᵀ * -T = 1 := by rw [← sq, neg_mul_neg, hsq, sub_add_cancel]
  rw [h11, h12, h21, h22, fromBlocks_one]

/-- Left orthogonality identity `Uᵀ * U = 1` for the transpose Halmos block matrix. -/
theorem IsTransposeMagicDefectPair.transpose_mul_transposeHalmosBlock
    {T M_T M_Tstar : Matrix n n R} (h : IsTransposeMagicDefectPair T M_T M_Tstar) :
    (transposeHalmosBlock T M_T M_Tstar)ᵀ * transposeHalmosBlock T M_T M_Tstar = 1 := by
  have hMT := h.defect_mul_transpose
  rcases isTransposeMagicDefectPair_iff.mp h with ⟨hM, hMs, hsq, hssq, hTM⟩
  rw [transposeHalmosBlock_def, fromBlocks_transpose, hM, hMs, transpose_neg, transpose_transpose,
    fromBlocks_multiply]
  have h11 : Tᵀ * T + M_T * M_T = 1 := by rw [← sq, hsq, add_sub_cancel]
  have h12 : Tᵀ * M_Tstar + M_T * -Tᵀ = 0 := by rw [mul_neg, ← hMT, add_neg_cancel]
  have h21 : M_Tstar * T + -T * M_T = 0 := by rw [neg_mul, ← hTM, add_neg_cancel]
  have h22 : M_Tstar * M_Tstar + -T * -Tᵀ = 1 := by rw [← sq, neg_mul_neg, hssq, sub_add_cancel]
  rw [h11, h12, h21, h22, fromBlocks_one]

/-- A square matrix `T : Matrix n n R` over a commutative ring `R` is a *transpose magic
contraction* if it admits a transpose magic defect pair `(M_T, M_Tstar)`. -/
def IsTransposeMagicContraction (T : Matrix n n R) : Prop :=
  ∃ M_T M_Tstar : Matrix n n R, IsTransposeMagicDefectPair T M_T M_Tstar

/-- Definitional characterization of `IsTransposeMagicContraction`. -/
theorem isTransposeMagicContraction_def (T : Matrix n n R) :
    IsTransposeMagicContraction T ↔
      ∃ M_T M_Tstar : Matrix n n R, IsTransposeMagicDefectPair T M_T M_Tstar := by
  unfold IsTransposeMagicContraction; exact Iff.rfl

@[simp, grind =]
theorem isTransposeMagicContraction_iff {T : Matrix n n R} :
    IsTransposeMagicContraction T ↔
      ∃ M_T M_Tstar : Matrix n n R,
        M_Tᵀ = M_T ∧ M_Tstarᵀ = M_Tstar ∧
          M_T ^ 2 = 1 - Tᵀ * T ∧ M_Tstar ^ 2 = 1 - T * Tᵀ ∧ T * M_T = M_Tstar * T :=
  isTransposeMagicContraction_def T

/-- Over a commutative ring with trivial involution (`star = id`), `⋆`-magic defect pairs
coincide with transpose magic defect pairs. -/
theorem isStarMagicDefectPair_iff_isTransposeMagicDefectPair [StarRing R] [TrivialStar R]
    {T M_T M_Tstar : Matrix n n R} :
    IsStarMagicDefectPair T M_T M_Tstar ↔ IsTransposeMagicDefectPair T M_T M_Tstar := by
  simp only [isStarMagicDefectPair_iff, isTransposeMagicDefectPair_iff,
    conjTranspose_eq_transpose_of_trivial]

/-- Over a commutative ring with trivial involution (`star = id`), `⋆`-magic contractions
coincide with transpose magic contractions. -/
theorem isStarMagicContraction_iff_isTransposeMagicContraction [StarRing R] [TrivialStar R]
    {T : Matrix n n R} :
    IsStarMagicContraction T ↔ IsTransposeMagicContraction T := by
  simp only [isStarMagicContraction_def, isTransposeMagicContraction_def,
    isStarMagicDefectPair_iff_isTransposeMagicDefectPair]

end TransposeMagic

/-! ### Operator bridge to finite-dimensional p-adic Hilbert spaces `Fin d → K` -/

section ToPadicCLMBasic

variable {K : Type*} [NormedField K] {d : ℕ}

/-- Realize a square matrix `A : Matrix (Fin d) (Fin d) K` over a normed field `K` as the bounded
linear operator `x ↦ A *ᵥ x` on `Fin d → K` equipped with the sup norm. -/
noncomputable def toPadicCLM (A : Matrix (Fin d) (Fin d) K) : (Fin d → K) →L[K] (Fin d → K) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ A *ᵥ x
      map_add' := fun x y ↦ mulVec_add A x y
      map_smul' := fun c x ↦ by simpa only [RingHom.id_apply] using mulVec_smul A c x }
    (∑ i : Fin d, ∑ j : Fin d, ‖A i j‖)
    fun x ↦ by
      have hC : 0 ≤ (∑ i : Fin d, ∑ j : Fin d, ‖A i j‖) * ‖x‖ :=
        mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
          (norm_nonneg x)
      refine (pi_norm_le_iff_of_nonneg hC).mpr fun i ↦ ?_
      calc ‖(A *ᵥ x) i‖ = ‖∑ j : Fin d, A i j * x j‖ := rfl
        _ ≤ ∑ j : Fin d, ‖A i j * x j‖ := norm_sum_le _ _
        _ ≤ ∑ j : Fin d, ‖A i j‖ * ‖x‖ := Finset.sum_le_sum fun j _ ↦ by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x j) (norm_nonneg _)
        _ = (∑ j : Fin d, ‖A i j‖) * ‖x‖ := (Finset.sum_mul _ _ _).symm
        _ ≤ (∑ i' : Fin d, ∑ j : Fin d, ‖A i' j‖) * ‖x‖ := mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
            (Finset.mem_univ i)) (norm_nonneg x)

/-- Definitional unfolding equality for `toPadicCLM`. -/
theorem toPadicCLM_def (A : Matrix (Fin d) (Fin d) K) :
    ⇑(toPadicCLM A) = fun x ↦ A *ᵥ x := by unfold toPadicCLM; rfl

@[simp, grind =]
theorem toPadicCLM_apply (A : Matrix (Fin d) (Fin d) K) (x : Fin d → K) :
    toPadicCLM A x = A *ᵥ x := by rw [toPadicCLM_def]

@[simp, grind =]
theorem toPadicCLM_zero : toPadicCLM (0 : Matrix (Fin d) (Fin d) K) = 0 := by ext x i; simp

@[simp, grind =]
theorem toPadicCLM_one : toPadicCLM (1 : Matrix (Fin d) (Fin d) K) = 1 := by ext x i; simp

@[simp, grind =]
theorem toPadicCLM_add (A B : Matrix (Fin d) (Fin d) K) :
    toPadicCLM (A + B) = toPadicCLM A + toPadicCLM B := by ext x i; simp [add_mulVec]

@[simp, grind =]
theorem toPadicCLM_neg (A : Matrix (Fin d) (Fin d) K) :
    toPadicCLM (-A) = -toPadicCLM A := by ext x i; simp [neg_mulVec]

@[simp, grind =]
theorem toPadicCLM_sub (A B : Matrix (Fin d) (Fin d) K) :
    toPadicCLM (A - B) = toPadicCLM A - toPadicCLM B := by
  rw [sub_eq_add_neg, toPadicCLM_add, toPadicCLM_neg, sub_eq_add_neg]

@[simp, grind =]
theorem toPadicCLM_mul (A B : Matrix (Fin d) (Fin d) K) :
    toPadicCLM (A * B) = toPadicCLM A * toPadicCLM B := by ext x i; simp [mulVec_mulVec]

@[simp, grind =]
theorem toPadicCLM_pow (A : Matrix (Fin d) (Fin d) K) (m : ℕ) :
    toPadicCLM (A ^ m) = toPadicCLM A ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, toPadicCLM_mul, ih, pow_succ]

/-- The matrix-to-operator map `toPadicCLM` is injective. -/
theorem toPadicCLM_injective : Function.Injective (toPadicCLM (K := K) (d := d)) := by
  intro A B hAB; ext i j
  have hcol := congrFun (DFunLike.congr_fun hAB (Pi.single j 1)) i
  simpa only [toPadicCLM_apply, mulVec_single_one, col_apply] using hcol

@[simp, grind =]
theorem toPadicCLM_inj {A B : Matrix (Fin d) (Fin d) K} :
    toPadicCLM A = toPadicCLM B ↔ A = B := toPadicCLM_injective.eq_iff

/-- Every continuous `K`-linear endomorphism of `Fin d → K` is realized by a `d × d` matrix via
`toPadicCLM`. -/
theorem toPadicCLM_surjective : Function.Surjective (toPadicCLM (K := K) (d := d)) := by
  intro L
  refine ⟨Matrix.of fun i j ↦ L (Pi.single j 1) i, ?_⟩
  ext x i
  have hx : x = ∑ j : Fin d, x j • Pi.single j (1 : K) := by ext k; simp [Pi.single_apply]
  calc (toPadicCLM (Matrix.of fun i j ↦ L (Pi.single j 1) i) x) i
      = ∑ j : Fin d, L (Pi.single j 1) i * x j := by simp [mulVec, dotProduct]
    _ = (∑ j : Fin d, x j • L (Pi.single j 1)) i := by simp [mul_comm]
    _ = L x i := by conv_rhs => rw [hx]; rw [map_sum]; simp only [map_smul]

end ToPadicCLMBasic

section ToPadicCLMUltrametricNorm

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] {d : ℕ}

/-- Over an ultrametric normed field `K`, if every entry of `A : Matrix (Fin d) (Fin d) K` has norm
at most `C ≥ 0`, then `‖toPadicCLM A‖ ≤ C`. -/
theorem norm_toPadicCLM_le_of_forall_le {A : Matrix (Fin d) (Fin d) K} {C : ℝ}
    (hC : 0 ≤ C) (hA : ∀ i j : Fin d, ‖A i j‖ ≤ C) : ‖toPadicCLM A‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦ ?_
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC (norm_nonneg x))).mpr fun i ↦ ?_
  rw [toPadicCLM_apply, mulVec, dotProduct]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg hC (norm_nonneg x)) fun j _ ↦ ?_
  rw [norm_mul]; exact mul_le_mul (hA i j) (norm_le_pi_norm x j) (norm_nonneg _) hC

end ToPadicCLMUltrametricNorm

section ToPadicCLMHilbertBridge

variable {K : Type*} [NormedField K] [IsUltrametricDist K] {d : ℕ}

/-- On `Fin d → K`, `toPadicCLM A` and `toPadicCLM Aᵀ` form a p-adic adjoint pair. -/
theorem isPadicAdjointPair_toPadicCLM (A : Matrix (Fin d) (Fin d) K) :
    IsPadicAdjointPair (toPadicCLM A) (toPadicCLM Aᵀ) := by
  rw [isPadicAdjointPair_iff]
  intro x y
  simp only [inner_fin_fun_eq, toPadicCLM_apply, mulVec, dotProduct, transpose_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- `toPadicCLM A` on `Fin d → K` is p-adic self-adjoint if and only if `Aᵀ = A`. -/
@[grind =]
theorem isPadicSelfAdjoint_toPadicCLM_iff {A : Matrix (Fin d) (Fin d) K} :
    IsPadicSelfAdjoint (toPadicCLM A) ↔ Aᵀ = A := by
  rw [isPadicSelfAdjoint_iff]
  constructor
  · intro hAA; exact toPadicCLM_injective ((isPadicAdjointPair_toPadicCLM A).unique hAA)
  · intro htr; simpa only [htr] using isPadicAdjointPair_toPadicCLM A

/-- `toPadicCLM U` on `Fin d → K` is p-adic unitary if and only if `U * Uᵀ = 1 ∧ Uᵀ * U = 1`. -/
@[grind =]
theorem isPadicUnitary_toPadicCLM_iff {U : Matrix (Fin d) (Fin d) K} :
    IsPadicUnitary (toPadicCLM U) ↔ U * Uᵀ = 1 ∧ Uᵀ * U = 1 := by
  rw [isPadicUnitary_iff]
  constructor
  · rintro ⟨V, hUV, hmul1, hmul2⟩
    have hV : toPadicCLM Uᵀ = V := (isPadicAdjointPair_toPadicCLM U).unique hUV
    subst hV
    rw [← toPadicCLM_mul, ← toPadicCLM_one, toPadicCLM_inj] at hmul1 hmul2
    exact ⟨hmul1, hmul2⟩
  · rintro ⟨hmul1, hmul2⟩
    refine ⟨toPadicCLM Uᵀ, isPadicAdjointPair_toPadicCLM U, ?_, ?_⟩
    · rw [← toPadicCLM_mul, hmul1, toPadicCLM_one]
    · rw [← toPadicCLM_mul, hmul2, toPadicCLM_one]

/-- Exact operator-matrix dictionary for magic defect pairs on `Fin d → K`. -/
@[grind =]
theorem isMagicDefectPair_toPadicCLM_iff {T M_T M_Tstar : Matrix (Fin d) (Fin d) K} :
    IsMagicDefectPair (toPadicCLM T) (toPadicCLM M_T) (toPadicCLM M_Tstar) ↔
      IsTransposeMagicDefectPair T M_T M_Tstar := by
  rw [isMagicDefectPair_iff, isTransposeMagicDefectPair_iff]
  constructor
  · rintro ⟨Tstar, hT, hM, hMs, hsq, hssq, hTM⟩
    have hTstar : toPadicCLM Tᵀ = Tstar := (isPadicAdjointPair_toPadicCLM T).unique hT
    subst hTstar
    have hMtr : M_Tᵀ = M_T := isPadicSelfAdjoint_toPadicCLM_iff.mp (isPadicSelfAdjoint_iff.mpr hM)
    have hMstr : M_Tstarᵀ = M_Tstar :=
      isPadicSelfAdjoint_toPadicCLM_iff.mp (isPadicSelfAdjoint_iff.mpr hMs)
    rw [← toPadicCLM_pow, ← toPadicCLM_mul, ← toPadicCLM_one, ← toPadicCLM_sub,
      toPadicCLM_inj] at hsq hssq
    rw [← toPadicCLM_mul, ← toPadicCLM_mul, toPadicCLM_inj] at hTM
    exact ⟨hMtr, hMstr, hsq, hssq, hTM⟩
  · rintro ⟨hMtr, hMstr, hsq, hssq, hTM⟩
    refine ⟨toPadicCLM Tᵀ, isPadicAdjointPair_toPadicCLM T, ?_, ?_, ?_, ?_, ?_⟩
    · exact isPadicSelfAdjoint_iff.mp (isPadicSelfAdjoint_toPadicCLM_iff.mpr hMtr)
    · exact isPadicSelfAdjoint_iff.mp (isPadicSelfAdjoint_toPadicCLM_iff.mpr hMstr)
    · rw [← toPadicCLM_pow, ← toPadicCLM_mul, ← toPadicCLM_one, ← toPadicCLM_sub, hsq]
    · rw [← toPadicCLM_pow, ← toPadicCLM_mul, ← toPadicCLM_one, ← toPadicCLM_sub, hssq]
    · rw [← toPadicCLM_mul, ← toPadicCLM_mul, hTM]

/-- Exact operator-matrix dictionary for magic contractions on `Fin d → K`. -/
@[grind =]
theorem isMagicContraction_toPadicCLM_iff {T : Matrix (Fin d) (Fin d) K} :
    IsMagicContraction (toPadicCLM T) ↔ IsTransposeMagicContraction T := by
  rw [isMagicContraction_def, isTransposeMagicContraction_def]
  constructor
  · rintro ⟨M₁, M₂, hM⟩
    obtain ⟨M_T, rfl⟩ := toPadicCLM_surjective M₁
    obtain ⟨M_Tstar, rfl⟩ := toPadicCLM_surjective M₂
    exact ⟨M_T, M_Tstar, isMagicDefectPair_toPadicCLM_iff.mp hM⟩
  · rintro ⟨M_T, M_Tstar, hM⟩
    exact ⟨toPadicCLM M_T, toPadicCLM M_Tstar, isMagicDefectPair_toPadicCLM_iff.mpr hM⟩

end ToPadicCLMHilbertBridge

/-! ### Non-unitary magic contractions over `ℚ_[p]` in finite and infinite dimensions -/

section PadicWitnesses

variable (p : ℕ) [Fact p.Prime]

/-- First Pythagorean rational `(1 - p^2) / (1 + p^2)` inside `ℚ_[p]`. -/
noncomputable def padicPythagoreanA : ℚ_[p] :=
  (1 - (p : ℚ_[p]) ^ 2) / (1 + (p : ℚ_[p]) ^ 2)

/-- Definitional unfolding equality for `padicPythagoreanA`. -/
theorem padicPythagoreanA_def :
    padicPythagoreanA p = (1 - (p : ℚ_[p]) ^ 2) / (1 + (p : ℚ_[p]) ^ 2) := by
  unfold padicPythagoreanA; rfl

/-- Second Pythagorean rational `(2 p) / (1 + p^2)` inside `ℚ_[p]`. -/
noncomputable def padicPythagoreanB : ℚ_[p] :=
  (2 * (p : ℚ_[p])) / (1 + (p : ℚ_[p]) ^ 2)

/-- Definitional unfolding equality for `padicPythagoreanB`. -/
theorem padicPythagoreanB_def :
    padicPythagoreanB p = (2 * (p : ℚ_[p])) / (1 + (p : ℚ_[p]) ^ 2) := by
  unfold padicPythagoreanB; rfl

private lemma norm_padic_sq_lt_one : ‖((p : ℚ_[p]) ^ 2)‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) Padic.norm_p_lt_one two_ne_zero

private lemma norm_one_add_padic_sq : ‖(1 : ℚ_[p]) + (p : ℚ_[p]) ^ 2‖ = 1 := by
  have hlt := norm_padic_sq_lt_one p
  have hne : ‖(1 : ℚ_[p])‖ ≠ ‖((p : ℚ_[p]) ^ 2)‖ := by rw [norm_one]; exact hlt.ne'
  rw [Padic.add_eq_max_of_ne hne, norm_one, max_eq_left hlt.le]

private lemma norm_one_sub_padic_sq : ‖(1 : ℚ_[p]) - (p : ℚ_[p]) ^ 2‖ = 1 := by
  rw [sub_eq_add_neg]
  have hlt : ‖-((p : ℚ_[p]) ^ 2)‖ < 1 := by simpa only [norm_neg] using norm_padic_sq_lt_one p
  have hne : ‖(1 : ℚ_[p])‖ ≠ ‖-((p : ℚ_[p]) ^ 2)‖ := by rw [norm_one]; exact hlt.ne'
  rw [Padic.add_eq_max_of_ne hne, norm_one, max_eq_left hlt.le]

private lemma one_add_padic_sq_ne_zero : (1 : ℚ_[p]) + (p : ℚ_[p]) ^ 2 ≠ 0 := by
  intro h; have hnorm := congrArg norm h
  rw [norm_one_add_padic_sq p, norm_zero] at hnorm; exact one_ne_zero hnorm

/-- Pythagorean identity `a ^ 2 + b ^ 2 = 1` in `ℚ_[p]` for `padicPythagoreanA p` and
`padicPythagoreanB p`. -/
theorem padicPythagorean_sq_add_sq : padicPythagoreanA p ^ 2 + padicPythagoreanB p ^ 2 = 1 := by
  have hden := one_add_padic_sq_ne_zero p
  rw [padicPythagoreanA_def, padicPythagoreanB_def]; field_simp [hden]; ring

/-- The p-adic norm of `padicPythagoreanA p` equals `1` for every prime `p`. -/
theorem norm_padicPythagoreanA : ‖padicPythagoreanA p‖ = 1 := by
  rw [padicPythagoreanA_def, norm_div, norm_one_sub_padic_sq p, norm_one_add_padic_sq p, div_one]

/-- `padicPythagoreanA p` is nonzero for every prime `p`. -/
theorem padicPythagoreanA_ne_zero : padicPythagoreanA p ≠ 0 := by
  intro h; have hnorm := norm_padicPythagoreanA p; rw [h, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- `padicPythagoreanB p` is nonzero for every prime `p`. -/
theorem padicPythagoreanB_ne_zero : padicPythagoreanB p ≠ 0 := by
  rw [padicPythagoreanB_def]
  refine div_ne_zero (mul_ne_zero two_ne_zero ?_) (one_add_padic_sq_ne_zero p)
  exact_mod_cast (Fact.out : p.Prime).ne_zero

/-- Diagonal `2 × 2` matrix `diag(padicPythagoreanA p, 0)` over `ℚ_[p]`. -/
noncomputable def padicFinTwoMagicMatrix : Matrix (Fin 2) (Fin 2) ℚ_[p] :=
  Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then padicPythagoreanA p else 0

/-- Definitional unfolding equality for `padicFinTwoMagicMatrix`. -/
theorem padicFinTwoMagicMatrix_def :
    padicFinTwoMagicMatrix p =
      Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then padicPythagoreanA p else 0 := by
  unfold padicFinTwoMagicMatrix; rfl

/-- Diagonal `2 × 2` defect matrix `diag(padicPythagoreanB p, 1)` over `ℚ_[p]`. -/
noncomputable def padicFinTwoDefectMatrix : Matrix (Fin 2) (Fin 2) ℚ_[p] :=
  Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then padicPythagoreanB p else 1

/-- Definitional unfolding equality for `padicFinTwoDefectMatrix`. -/
theorem padicFinTwoDefectMatrix_def :
    padicFinTwoDefectMatrix p =
      Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then padicPythagoreanB p else 1 := by
  unfold padicFinTwoDefectMatrix; rfl

/-- `padicFinTwoDefectMatrix p` forms a symmetric transpose magic defect pair for
`padicFinTwoMagicMatrix p` over `ℚ_[p]`. -/
theorem isTransposeMagicDefectPair_padicFinTwoMagicMatrix :
    IsTransposeMagicDefectPair (padicFinTwoMagicMatrix p)
      (padicFinTwoDefectMatrix p) (padicFinTwoDefectMatrix p) := by
  have hab : padicPythagoreanB p ^ 2 = 1 - padicPythagoreanA p ^ 2 := by
    linear_combination padicPythagorean_sq_add_sq p
  rw [isTransposeMagicDefectPair_iff, padicFinTwoMagicMatrix_def, padicFinTwoDefectMatrix_def]
  have hsq : (Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then padicPythagoreanB p else 1) ^ 2 =
      1 - (Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then padicPythagoreanA p else 0) *
        Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then padicPythagoreanA p else 0 := by
    rw [sq, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one,
      Matrix.diagonal_sub]
    ext i j
    by_cases hij : i = j
    · subst hij; by_cases hi : i = 0 <;> simp [hi, ← sq, hab]
    · simp [Matrix.diagonal_apply_ne _ hij]
  refine ⟨Matrix.diagonal_transpose _, Matrix.diagonal_transpose _, ?_, ?_, ?_⟩
  · simpa only [Matrix.diagonal_transpose] using hsq
  · simpa only [Matrix.diagonal_transpose] using hsq
  · rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; by_cases hi : i = 0 <;> simp [hi, mul_comm]
    · simp [Matrix.diagonal_apply_ne _ hij]

/-- Bounded linear operator on `Fin 2 → ℚ_[p]` induced by `diag(padicPythagoreanA p, 0)`. -/
noncomputable def padicFinTwoMagicOp : (Fin 2 → ℚ_[p]) →L[ℚ_[p]] (Fin 2 → ℚ_[p]) :=
  toPadicCLM (padicFinTwoMagicMatrix p)

/-- Definitional unfolding equality for `padicFinTwoMagicOp`. -/
theorem padicFinTwoMagicOp_def :
    padicFinTwoMagicOp p = toPadicCLM (padicFinTwoMagicMatrix p) := by
  unfold padicFinTwoMagicOp; rfl

@[simp, grind =]
theorem padicFinTwoMagicOp_apply (x : Fin 2 → ℚ_[p]) :
    padicFinTwoMagicOp p x = (padicFinTwoMagicMatrix p) *ᵥ x := by
  rw [padicFinTwoMagicOp_def, toPadicCLM_apply]

/-- `padicFinTwoMagicOp p` is a magic contraction on `Fin 2 → ℚ_[p]`. -/
theorem isMagicContraction_padicFinTwoMagicOp :
    IsMagicContraction (padicFinTwoMagicOp p) := by
  rw [padicFinTwoMagicOp_def, isMagicContraction_toPadicCLM_iff]
  exact ⟨padicFinTwoDefectMatrix p, padicFinTwoDefectMatrix p,
    isTransposeMagicDefectPair_padicFinTwoMagicMatrix p⟩

/-- `padicFinTwoMagicOp p` is nonzero on `Fin 2 → ℚ_[p]`. -/
theorem padicFinTwoMagicOp_ne_zero : padicFinTwoMagicOp p ≠ 0 := by
  intro h0
  rw [padicFinTwoMagicOp_def, ← toPadicCLM_zero, toPadicCLM_inj] at h0
  have h00 := congrFun (congrFun h0 0) 0
  simp only [padicFinTwoMagicMatrix_def, Matrix.diagonal_apply_eq, ↓reduceIte,
    Matrix.zero_apply] at h00
  exact padicPythagoreanA_ne_zero p h00

/-- `padicFinTwoMagicOp p` is not a p-adic unitary operator on `Fin 2 → ℚ_[p]`. -/
theorem not_isPadicUnitary_padicFinTwoMagicOp :
    ¬ IsPadicUnitary (padicFinTwoMagicOp p) := by
  rw [padicFinTwoMagicOp_def, isPadicUnitary_toPadicCLM_iff]
  rintro ⟨hmul, -⟩
  have h11 := congrFun (congrFun hmul 1) 1
  simp only [padicFinTwoMagicMatrix_def, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_apply_eq, one_ne_zero, ↓reduceIte, mul_zero, Matrix.one_apply_eq] at h11
  exact zero_ne_one h11

/-- `padicFinTwoMagicOp p` is norm-contractive (`‖padicFinTwoMagicOp p‖ ≤ 1`). -/
theorem norm_padicFinTwoMagicOp_le_one : ‖padicFinTwoMagicOp p‖ ≤ 1 := by
  rw [padicFinTwoMagicOp_def]
  refine norm_toPadicCLM_le_of_forall_le zero_le_one fun i j ↦ ?_
  rw [padicFinTwoMagicMatrix_def]
  by_cases hij : i = j
  · subst hij; by_cases hi : i = 0 <;> simp [hi, norm_padicPythagoreanA p]
  · simp [Matrix.diagonal_apply_ne _ hij]

/-- The defect square `padicFinTwoDefectMatrix p * padicFinTwoDefectMatrix p` is nonzero (its
`(1, 1)` entry equals `1`), showing that the `N + 1` defect remainder in Egerváry dilation is
nonzero. -/
theorem padicFinTwoDefect_mul_self_ne_zero :
    padicFinTwoDefectMatrix p * padicFinTwoDefectMatrix p ≠ 0 := by
  intro h0
  have h11 := congrFun (congrFun h0 1) 1
  simp only [padicFinTwoDefectMatrix_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
    one_ne_zero, ↓reduceIte, mul_one, Matrix.zero_apply] at h11

/-- Coordinate projection onto index `0 : ℕ` on `C₀(ℕ, ℚ_[p])`. -/
noncomputable def padicC0NatCoordZeroProj : C₀(ℕ, ℚ_[p]) →L[ℚ_[p]] C₀(ℕ, ℚ_[p]) :=
  (ZeroAtInftyContinuousMap.singleCLM ℚ_[p] (0 : ℕ)).comp
    (ZeroAtInftyContinuousMap.evalCLM ℚ_[p] (0 : ℕ))

/-- Definitional unfolding equality for `padicC0NatCoordZeroProj`. -/
theorem padicC0NatCoordZeroProj_def :
    padicC0NatCoordZeroProj p =
      (ZeroAtInftyContinuousMap.singleCLM ℚ_[p] (0 : ℕ)).comp
        (ZeroAtInftyContinuousMap.evalCLM ℚ_[p] (0 : ℕ)) := by
  unfold padicC0NatCoordZeroProj; rfl

@[simp, grind =]
theorem padicC0NatCoordZeroProj_apply (f : C₀(ℕ, ℚ_[p])) (n : ℕ) :
    padicC0NatCoordZeroProj p f n = if n = 0 then f 0 else 0 := by
  rw [padicC0NatCoordZeroProj_def, ContinuousLinearMap.comp_apply,
    ZeroAtInftyContinuousMap.evalCLM_apply, ZeroAtInftyContinuousMap.singleCLM_apply,
    ZeroAtInftyContinuousMap.single_apply]

/-- `padicC0NatCoordZeroProj p` is a p-adic projection on `C₀(ℕ, ℚ_[p])`. -/
theorem isPadicProjection_padicC0NatCoordZeroProj :
    IsPadicProjection (padicC0NatCoordZeroProj p) := by
  rw [isPadicProjection_iff]
  refine ⟨?_, ?_⟩
  · rw [padicC0NatCoordZeroProj_def]
    exact (isPadicAdjointPair_singleCLM_evalCLM (K := ℚ_[p]) (X := ℚ_[p]) (0 : ℕ)).comp
      (isPadicAdjointPair_singleCLM_evalCLM (K := ℚ_[p]) (X := ℚ_[p]) (0 : ℕ)).symm
  · ext f n
    rw [sq, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      padicC0NatCoordZeroProj_apply]
    by_cases hn : n = 0 <;> simp [hn]

/-- Rank-one operator `padicPythagoreanA p • P₀` on `C₀(ℕ, ℚ_[p])`. -/
noncomputable def padicC0NatMagicOp : C₀(ℕ, ℚ_[p]) →L[ℚ_[p]] C₀(ℕ, ℚ_[p]) :=
  padicPythagoreanA p • padicC0NatCoordZeroProj p

/-- Definitional unfolding equality for `padicC0NatMagicOp`. -/
theorem padicC0NatMagicOp_def :
    padicC0NatMagicOp p = padicPythagoreanA p • padicC0NatCoordZeroProj p := by
  unfold padicC0NatMagicOp; rfl

@[simp, grind =]
theorem padicC0NatMagicOp_apply (f : C₀(ℕ, ℚ_[p])) (n : ℕ) :
    padicC0NatMagicOp p f n = if n = 0 then padicPythagoreanA p * f 0 else 0 := by
  rw [padicC0NatMagicOp_def]
  simp only [smul_apply, smul_eq_mul, padicC0NatCoordZeroProj_apply]
  by_cases hn : n = 0 <;> simp [hn]

/-- Self-adjoint defect operator `padicPythagoreanB p • P₀ + (1 - P₀)` for `padicC0NatMagicOp p`. -/
noncomputable def padicC0NatMagicDefect : C₀(ℕ, ℚ_[p]) →L[ℚ_[p]] C₀(ℕ, ℚ_[p]) :=
  padicPythagoreanB p • padicC0NatCoordZeroProj p + (1 - padicC0NatCoordZeroProj p)

/-- Definitional unfolding equality for `padicC0NatMagicDefect`. -/
theorem padicC0NatMagicDefect_def :
    padicC0NatMagicDefect p =
      padicPythagoreanB p • padicC0NatCoordZeroProj p + (1 - padicC0NatCoordZeroProj p) := by
  unfold padicC0NatMagicDefect; rfl

@[simp, grind =]
theorem padicC0NatMagicDefect_apply (f : C₀(ℕ, ℚ_[p])) (n : ℕ) :
    padicC0NatMagicDefect p f n = if n = 0 then padicPythagoreanB p * f 0 else f n := by
  rw [padicC0NatMagicDefect_def]
  simp only [add_apply, sub_apply, one_apply_eq_self, smul_apply, smul_eq_mul,
    padicC0NatCoordZeroProj_apply]
  by_cases hn : n = 0 <;> simp [hn]

/-- `padicC0NatMagicDefect p` forms a symmetric magic defect pair for `padicC0NatMagicOp p` on
`C₀(ℕ, ℚ_[p])`. -/
theorem isMagicDefectPair_padicC0NatMagicOp :
    IsMagicDefectPair (padicC0NatMagicOp p)
      (padicC0NatMagicDefect p) (padicC0NatMagicDefect p) := by
  have hP₀ : IsPadicAdjointPair (padicC0NatCoordZeroProj p) (padicC0NatCoordZeroProj p) :=
    (isPadicProjection_iff.mp (isPadicProjection_padicC0NatCoordZeroProj p)).1
  have hT : IsPadicAdjointPair (padicC0NatMagicOp p) (padicC0NatMagicOp p) := by
    rw [padicC0NatMagicOp_def]; exact hP₀.smul (padicPythagoreanA p)
  have hM : IsPadicSelfAdjoint (padicC0NatMagicDefect p) := by
    rw [isPadicSelfAdjoint_iff, padicC0NatMagicDefect_def]
    exact (hP₀.smul (padicPythagoreanB p)).add (isPadicAdjointPair_one.sub hP₀)
  have hab : padicPythagoreanB p ^ 2 = 1 - padicPythagoreanA p ^ 2 := by
    linear_combination padicPythagorean_sq_add_sq p
  have hsq : padicC0NatMagicDefect p ^ 2 = 1 - padicC0NatMagicOp p * padicC0NatMagicOp p := by
    ext f n
    simp only [sq, mul_apply_eq_comp, sub_apply, one_apply_eq_self, padicC0NatMagicDefect_apply,
      padicC0NatMagicOp_apply]
    by_cases hn : n = 0
    · subst hn; simp only [↓reduceIte]; linear_combination f 0 * hab
    · simp [hn]
  have hTM : padicC0NatMagicOp p * padicC0NatMagicDefect p =
      padicC0NatMagicDefect p * padicC0NatMagicOp p := by
    ext f n
    simp only [mul_apply_eq_comp, padicC0NatMagicOp_apply, padicC0NatMagicDefect_apply]
    by_cases hn : n = 0
    · subst hn; simp only [↓reduceIte]; ring
    · simp [hn]
  exact IsMagicDefectPair.of_isPadicAdjointPair hT hM hM hsq hsq hTM

/-- `padicC0NatMagicOp p` is a magic contraction on `C₀(ℕ, ℚ_[p])`. -/
theorem isMagicContraction_padicC0NatMagicOp :
    IsMagicContraction (padicC0NatMagicOp p) :=
  isMagicContraction_iff.mpr
    ⟨padicC0NatMagicDefect p, padicC0NatMagicDefect p, isMagicDefectPair_padicC0NatMagicOp p⟩

/-- `padicC0NatMagicOp p` is nonzero on `C₀(ℕ, ℚ_[p])`. -/
theorem padicC0NatMagicOp_ne_zero : padicC0NatMagicOp p ≠ 0 := by
  intro h0
  have hval := DFunLike.congr_fun
    (DFunLike.congr_fun h0 (ZeroAtInftyContinuousMap.single (0 : ℕ) (1 : ℚ_[p]))) 0
  simp only [padicC0NatMagicOp_apply, ↓reduceIte, ZeroAtInftyContinuousMap.single_eq_same,
    mul_one, zero_apply] at hval
  exact padicPythagoreanA_ne_zero p hval

/-- `padicC0NatMagicOp p` is not a p-adic unitary operator on `C₀(ℕ, ℚ_[p])`. -/
theorem not_isPadicUnitary_padicC0NatMagicOp :
    ¬ IsPadicUnitary (padicC0NatMagicOp p) := by
  rw [isPadicUnitary_iff]
  rintro ⟨V, -, hUV, -⟩
  have hval := DFunLike.congr_fun
    (DFunLike.congr_fun hUV (ZeroAtInftyContinuousMap.single (1 : ℕ) (1 : ℚ_[p]))) 1
  simp only [mul_apply_eq_comp, padicC0NatMagicOp_apply, one_ne_zero, ↓reduceIte,
    one_apply_eq_self, ZeroAtInftyContinuousMap.single_eq_same] at hval
  exact zero_ne_one hval

/-- `padicC0NatMagicOp p` has operator norm at most `1` on `C₀(ℕ, ℚ_[p])`. -/
theorem norm_padicC0NatMagicOp_le_one : ‖padicC0NatMagicOp p‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [one_mul]
  refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg f)).mpr fun n ↦ ?_
  rw [padicC0NatMagicOp_apply]
  by_cases hn : n = 0
  · subst hn
    simp only [↓reduceIte, norm_mul, norm_padicPythagoreanA p, one_mul]
    exact ZeroAtInftyContinuousMap.norm_coe_le_norm f 0
  · simp [hn, norm_nonneg f]

end PadicWitnesses

end Papers.arxiv_2209_12012

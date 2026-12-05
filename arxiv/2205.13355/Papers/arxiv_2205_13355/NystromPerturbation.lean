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

public import Papers.arxiv_2205_13355.NystromErrorBounds
public import Papers.arxiv_2205_13355.WeightedPseudoinverse

import TauCeti.Analysis.Matrix.SingularValues

/-!
# Finite-Precision Single-Pass Nyström Perturbation Analysis

Formalization of the unshifted finite-precision single-pass Nyström approximation, symmetrized
sketch-product perturbation, exact total-error decomposition (eq. (2.5)), first-order Fréchet
approximation, exact quadratic Schur-complement remainder, and nonlinear Banach–Rayleigh
perturbation bounds accompanying Section 2 of Erin Carson and Ieva Daužickaitė, *Single-Pass
Nyström Approximation in Mixed Precision* (`arXiv:2205.13355v3`,
`main_arxiv.tex`). The shifted Frobenius-norm analysis of
Algorithm 2.1 and Theorem 2.1 is formalized in `FrobeniusNystrom.lean` and
`ShiftedFinitePrecision.lean`.

## Main declarations

- **Perturbed Nyström & error decomposition**: `symmetrizedSketchPerturb`,
  `isSymm_symmetrizedSketchPerturb`, `l2_opNorm_symmetrizedSketchPerturb_le`,
  `perturbedNystromGram`, `isSymm_perturbedNystromGram`, `perturbedNystromGram_eq_symmetrized_mul`,
  `perturbedPsdNystromApprox`, `perturbedPsdNystromApprox_eq_inv`,
  `isSymm_perturbedPsdNystromApprox`, `posSemidef_perturbedPsdNystromApprox`,
  `psdNystromFiniteError`, `isSymm_psdNystromFiniteError`,
  `add_psdNystromError_add_psdNystromFiniteError`, `l2_opNorm_sub_perturbedPsdNystromApprox_le`.
- **First-order Fréchet, measurability, Schur remainder & nonlinear bounds**:
  `nystromFirstOrderPerturb`, `nystromFirstOrderPerturb_eq_sub_symmetrized`,
  `isSymm_nystromFirstOrderPerturb`, `l2_opNorm_nystromFirstOrderPerturb_le`,
  `l2_opNorm_sub_add_nystromFirstOrderPerturb_le`, `measurable_symmetrizedSketchPerturb`,
  `measurable_perturbedNystromGram`, `measurable_perturbedPsdNystromApprox`,
  `measurable_psdNystromFiniteError`, `measurable_nystromFirstOrderPerturb`,
  `posDef_perturbedNystromGram`, `l2_opNorm_inv_perturbedNystromGram_le`,
  `perturbedPsdNystromApprox_eq_add_firstOrder_add_remainder`,
  `add_nystromFirstOrderPerturb_le_perturbedPsdNystromApprox`, `l2_opNorm_psdNystromFiniteError_le`,
  `l2_opNorm_psdNystromFiniteError_le_of_half`,
  `l2_opNorm_sub_perturbedPsdNystromApprox_le_of_half`,
  `exists_perturbedPsdNystromApprox_witness_fin_two`.
-/

public section

namespace Papers.arxiv_2205_13355

open Matrix MeasureTheory
open scoped MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### 1. Finite-Precision Nyström Approximation, Symmetrized Perturbation & Total Error -/

section SymmetrizedPerturbAndGram
variable {n k : Type*} [Fintype n]

/-- The **symmetrized sketch-product perturbation** `(1 / 2) • (Qᵀ * Δ + Δᵀ * Q)`. -/
noncomputable def symmetrizedSketchPerturb (Q Δ : Matrix n k ℝ) : Matrix k k ℝ :=
  (2 : ℝ)⁻¹ • (Qᵀ * Δ + Δᵀ * Q)

/-- Definitional expansion of `symmetrizedSketchPerturb`. -/
theorem symmetrizedSketchPerturb_def (Q Δ : Matrix n k ℝ) :
    symmetrizedSketchPerturb Q Δ = (2 : ℝ)⁻¹ • (Qᵀ * Δ + Δᵀ * Q) := by rfl

@[simp, grind =] theorem symmetrizedSketchPerturb_zero_left (Δ : Matrix n k ℝ) :
    symmetrizedSketchPerturb (0 : Matrix n k ℝ) Δ = 0 := by simp [symmetrizedSketchPerturb_def]

@[simp, grind =] theorem symmetrizedSketchPerturb_zero_right (Q : Matrix n k ℝ) :
    symmetrizedSketchPerturb Q (0 : Matrix n k ℝ) = 0 := by simp [symmetrizedSketchPerturb_def]

/-- Symmetry of `symmetrizedSketchPerturb Q Δ` for all `Q, Δ`. -/
theorem isSymm_symmetrizedSketchPerturb (Q Δ : Matrix n k ℝ) :
    (symmetrizedSketchPerturb Q Δ).IsSymm := by
  rw [symmetrizedSketchPerturb_def]
  have hsum : (Qᵀ * Δ + Δᵀ * Q).IsSymm := by
    rw [IsSymm, transpose_add, transpose_mul, transpose_mul, transpose_transpose,
      transpose_transpose, add_comm]
  exact hsum.smul (2 : ℝ)⁻¹

/-- The **perturbed Nyström core Gram matrix** `Qᵀ * A * Q + symmetrizedSketchPerturb Q Δ`. -/
noncomputable def perturbedNystromGram (A : Matrix n n ℝ) (Q Δ : Matrix n k ℝ) : Matrix k k ℝ :=
  Qᵀ * A * Q + symmetrizedSketchPerturb Q Δ

/-- Definitional expansion of `perturbedNystromGram`. -/
theorem perturbedNystromGram_def (A : Matrix n n ℝ) (Q Δ : Matrix n k ℝ) :
    perturbedNystromGram A Q Δ = Qᵀ * A * Q + symmetrizedSketchPerturb Q Δ := by rfl

@[simp, grind =] theorem perturbedNystromGram_zero_perturb (A : Matrix n n ℝ) (Q : Matrix n k ℝ) :
    perturbedNystromGram A Q 0 = Qᵀ * A * Q := by simp [perturbedNystromGram_def]

@[simp, grind =] theorem perturbedNystromGram_zero_sketch (A : Matrix n n ℝ) (Δ : Matrix n k ℝ) :
    perturbedNystromGram A (0 : Matrix n k ℝ) Δ = 0 := by simp [perturbedNystromGram_def]

/-- Symmetry of `perturbedNystromGram A Q Δ` when `A` is symmetric. -/
theorem isSymm_perturbedNystromGram {A : Matrix n n ℝ} (hA : A.IsSymm) (Q Δ : Matrix n k ℝ) :
    (perturbedNystromGram A Q Δ).IsSymm := by
  rw [perturbedNystromGram_def]
  have hQAQ : (Qᵀ * A * Q).IsSymm := by
    rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hA.eq, Matrix.mul_assoc]
  exact hQAQ.add (isSymm_symmetrizedSketchPerturb Q Δ)

/-- Symmetrizing `B = Qᵀ * (A * Q + Δ)` as `(1 / 2) • (B + Bᵀ)` yields `perturbedNystromGram A Q Δ`
for symmetric `A`. -/
theorem perturbedNystromGram_eq_symmetrized_mul {A : Matrix n n ℝ} (hA : A.IsSymm)
    (Q Δ : Matrix n k ℝ) :
    (2 : ℝ)⁻¹ • (Qᵀ * (A * Q + Δ) + (Qᵀ * (A * Q + Δ))ᵀ) = perturbedNystromGram A Q Δ := by
  have hB : Qᵀ * (A * Q + Δ) = Qᵀ * A * Q + Qᵀ * Δ := by rw [Matrix.mul_add, ← Matrix.mul_assoc]
  have hBt : (Qᵀ * (A * Q + Δ))ᵀ = Qᵀ * A * Q + Δᵀ * Q := by
    rw [hB, transpose_add, transpose_mul, transpose_mul, transpose_transpose, hA.eq,
      transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [hBt, hB, perturbedNystromGram_def, symmetrizedSketchPerturb_def,
    show Qᵀ * A * Q + Qᵀ * Δ + (Qᵀ * A * Q + Δᵀ * Q) =
      (2 : ℝ) • (Qᵀ * A * Q) + (Qᵀ * Δ + Δᵀ * Q) by rw [two_smul]; abel,
    smul_add, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
end SymmetrizedPerturbAndGram

section SymmetrizedPerturbNorm
private lemma l2_opNorm_transpose_mul_le_of_orthonormal {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq k] {Q : Matrix n k ℝ} (hQ : Qᵀ * Q = 1) (Δ : Matrix n k ℝ) :
    ‖Qᵀ * Δ‖ ≤ ‖Δ‖ := by
  classical
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Δ) fun x ↦ ?_
  let y : EuclideanSpace ℝ k := toEuclideanLin (Qᵀ * Δ) x
  have hQy : ‖toEuclideanLin Q y‖ = ‖y‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_left,
      ← toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial,
      toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, hQ, toLpLin_one,
      LinearMap.id_apply, real_inner_self_eq_norm_sq]
  have hy_sq : ‖y‖ ^ 2 ≤ ‖y‖ * (‖Δ‖ * ‖x‖) := by
    calc ‖y‖ ^ 2 = ⟪y, toEuclideanLin Qᵀ (toEuclideanLin Δ x)⟫ := by
          rw [← real_inner_self_eq_norm_sq]; simp [y, toEuclideanLin, toLpLin_mul_same]
      _ = ⟪toEuclideanLin Q y, toEuclideanLin Δ x⟫ := by
          rw [← conjTranspose_eq_transpose_of_trivial Q, toEuclideanLin_conjTranspose_eq_adjoint,
            LinearMap.adjoint_inner_right]
      _ ≤ ‖y‖ * ‖toEuclideanLin Δ x‖ := (real_inner_le_norm _ _).trans_eq (by rw [hQy])
      _ ≤ ‖y‖ * (‖Δ‖ * ‖x‖) := mul_le_mul_of_nonneg_left
          ((LinearMap.toContinuousLinearMap (toEuclideanLin Δ)).le_opNorm x) (norm_nonneg y)
  change ‖y‖ ≤ ‖Δ‖ * ‖x‖
  by_cases hy0 : ‖y‖ = 0
  · rw [hy0]; positivity
  · exact le_of_mul_le_mul_left (by simpa only [sq] using hy_sq)
      (lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy0))

/-- Spectral operator-norm bound `‖symmetrizedSketchPerturb Q Δ‖ ≤ ‖Δ‖` when `Qᵀ * Q = 1`. -/
theorem l2_opNorm_symmetrizedSketchPerturb_le {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    {Q : Matrix n k ℝ} (hQ : Qᵀ * Q = 1) (Δ : Matrix n k ℝ) :
    ‖symmetrizedSketchPerturb Q Δ‖ ≤ ‖Δ‖ := by
  have h1 : ‖Qᵀ * Δ‖ ≤ ‖Δ‖ := l2_opNorm_transpose_mul_le_of_orthonormal hQ Δ
  have h2 : ‖Δᵀ * Q‖ ≤ ‖Δ‖ := by
    have htr : Δᵀ * Q = (Qᵀ * Δ)ᴴ := by
      rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose]
    rwa [htr, l2_opNorm_conjTranspose]
  rw [symmetrizedSketchPerturb_def, norm_smul, Real.norm_of_nonneg (by positivity)]
  linarith [(norm_add_le (Qᵀ * Δ) (Δᵀ * Q)).trans (add_le_add h1 h2)]
end SymmetrizedPerturbNorm

section PerturbedApproxAndFiniteError
variable {n k : Type*} [Fintype n] [Fintype k]

/-- The **finite-precision single-pass Nyström approximation**
`(A * Q + Δ) * (perturbedNystromGram A Q Δ).pinv * (A * Q + Δ)ᵀ`. -/
noncomputable def perturbedPsdNystromApprox (A : Matrix n n ℝ) (Q Δ : Matrix n k ℝ) :
    Matrix n n ℝ :=
  (A * Q + Δ) * (perturbedNystromGram A Q Δ).pinv * (A * Q + Δ)ᵀ

/-- Definitional expansion of `perturbedPsdNystromApprox`. -/
theorem perturbedPsdNystromApprox_def (A : Matrix n n ℝ) (Q Δ : Matrix n k ℝ) :
    perturbedPsdNystromApprox A Q Δ =
      (A * Q + Δ) * (perturbedNystromGram A Q Δ).pinv * (A * Q + Δ)ᵀ := by rfl

@[simp, grind =] theorem perturbedPsdNystromApprox_zero_perturb (A : Matrix n n ℝ)
    (Q : Matrix n k ℝ) : perturbedPsdNystromApprox A Q 0 = psdNystromApprox A Q := by
  rw [perturbedPsdNystromApprox_def, perturbedNystromGram_zero_perturb, add_zero,
    psdNystromApprox_def]

@[simp, grind =] theorem perturbedPsdNystromApprox_zero_sketch (A : Matrix n n ℝ)
    (Δ : Matrix n k ℝ) : perturbedPsdNystromApprox A (0 : Matrix n k ℝ) Δ = 0 := by
  simp [perturbedPsdNystromApprox_def]

/-- Inverse-Gram formula for `perturbedPsdNystromApprox A Q Δ` when `perturbedNystromGram A Q Δ` is
nonsingular. -/
theorem perturbedPsdNystromApprox_eq_inv [DecidableEq k] {A : Matrix n n ℝ} {Q Δ : Matrix n k ℝ}
    (hG : IsUnit (perturbedNystromGram A Q Δ)) :
    perturbedPsdNystromApprox A Q Δ =
      (A * Q + Δ) * (perturbedNystromGram A Q Δ)⁻¹ * (A * Q + Δ)ᵀ := by
  rw [perturbedPsdNystromApprox_def, IsUnit.pinv_eq_inv hG]

private lemma isSymm_pinv_real {M : Matrix k k ℝ} (hM : M.IsSymm) : M.pinv.IsSymm := by
  rw [IsSymm, ← conjTranspose_eq_transpose_of_trivial, ← pinv_conjTranspose,
    conjTranspose_eq_transpose_of_trivial, hM.eq]

/-- Symmetry of `perturbedPsdNystromApprox A Q Δ` when `A` is symmetric. -/
theorem isSymm_perturbedPsdNystromApprox {A : Matrix n n ℝ} (hA : A.IsSymm) (Q Δ : Matrix n k ℝ) :
    (perturbedPsdNystromApprox A Q Δ).IsSymm := by
  rw [perturbedPsdNystromApprox_def, IsSymm, transpose_mul, transpose_mul, transpose_transpose,
    (isSymm_pinv_real (isSymm_perturbedNystromGram hA Q Δ)).eq, Matrix.mul_assoc]

/-- Positive semidefiniteness of `perturbedPsdNystromApprox A Q Δ` when
`(perturbedNystromGram A Q Δ).PosSemidef`. -/
theorem posSemidef_perturbedPsdNystromApprox {A : Matrix n n ℝ} {Q Δ : Matrix n k ℝ}
    (hG : (perturbedNystromGram A Q Δ).PosSemidef) :
    (perturbedPsdNystromApprox A Q Δ).PosSemidef := by
  classical
  let S : Matrix k k ℝ := CFC.sqrt (perturbedNystromGram A Q Δ)
  have hS_herm : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
  have hG_eq : perturbedNystromGram A Q Δ = S * Sᴴ := by
    rw [hS_herm, CFC.sqrt_mul_sqrt_self _ hG.nonneg]
  rw [perturbedPsdNystromApprox_def, ← conjTranspose_eq_transpose_of_trivial (A * Q + Δ),
    hG_eq, pinv_self_mul_conjTranspose]
  exact (posSemidef_conjTranspose_mul_self S.pinv).mul_mul_conjTranspose_same (A * Q + Δ)

/-- The **finite-precision Nyström error matrix**
`psdNystromApprox A Q - perturbedPsdNystromApprox A Q Δ`. -/
noncomputable def psdNystromFiniteError (A : Matrix n n ℝ) (Q Δ : Matrix n k ℝ) : Matrix n n ℝ :=
  psdNystromApprox A Q - perturbedPsdNystromApprox A Q Δ

/-- Definitional expansion of `psdNystromFiniteError`. -/
theorem psdNystromFiniteError_def (A : Matrix n n ℝ) (Q Δ : Matrix n k ℝ) :
    psdNystromFiniteError A Q Δ = psdNystromApprox A Q - perturbedPsdNystromApprox A Q Δ := by rfl

@[simp, grind =] theorem psdNystromFiniteError_zero_perturb (A : Matrix n n ℝ) (Q : Matrix n k ℝ) :
    psdNystromFiniteError A Q 0 = 0 := by simp [psdNystromFiniteError_def]

@[simp, grind =] theorem psdNystromFiniteError_zero_sketch (A : Matrix n n ℝ) (Δ : Matrix n k ℝ) :
    psdNystromFiniteError A (0 : Matrix n k ℝ) Δ = 0 := by simp [psdNystromFiniteError_def]

/-- Symmetry of `psdNystromFiniteError A Q Δ` when `A` is symmetric. -/
theorem isSymm_psdNystromFiniteError {A : Matrix n n ℝ} (hA : A.IsSymm) (Q Δ : Matrix n k ℝ) :
    (psdNystromFiniteError A Q Δ).IsSymm :=
  psdNystromFiniteError_def A Q Δ ▸
    (isSymm_psdNystromApprox hA Q).sub (isSymm_perturbedPsdNystromApprox hA Q Δ)

/-- Exact additive decomposition
`perturbedPsdNystromApprox A Q Δ + psdNystromError A Q + psdNystromFiniteError A Q Δ = A`. -/
@[simp, grind =]
theorem add_psdNystromError_add_psdNystromFiniteError (A : Matrix n n ℝ) (Q Δ : Matrix n k ℝ) :
    perturbedPsdNystromApprox A Q Δ + psdNystromError A Q + psdNystromFiniteError A Q Δ = A := by
  rw [psdNystromError_def, psdNystromFiniteError_def]; abel

/-- **Total-error spectral triangle inequality**:
`‖A - perturbedPsdNystromApprox A Q Δ‖ ≤ ‖psdNystromError A Q‖ + ‖psdNystromFiniteError A Q Δ‖`. -/
theorem l2_opNorm_sub_perturbedPsdNystromApprox_le [DecidableEq n] (A : Matrix n n ℝ)
    (Q Δ : Matrix n k ℝ) :
    ‖A - perturbedPsdNystromApprox A Q Δ‖ ≤
      ‖psdNystromError A Q‖ + ‖psdNystromFiniteError A Q Δ‖ := by
  rw [show A - perturbedPsdNystromApprox A Q Δ =
      psdNystromError A Q + psdNystromFiniteError A Q Δ by
    rw [psdNystromError_def, psdNystromFiniteError_def]; abel]
  exact norm_add_le _ _
end PerturbedApproxAndFiniteError

/-! ### 2. First-Order Fréchet Perturbation, Schur-Complement Remainder & Nonlinear Bounds -/

section FirstOrderPerturb
variable {n k : Type*} [Fintype n] [Fintype k]

/-- The **first-order Fréchet perturbation** of `psdNystromApprox A Q` with respect to `Δ`:
`W * Δᵀ + Δ * Wᵀ - (1 / 2) • (W * Qᵀ * Δ * Wᵀ) - (1 / 2) • (W * Δᵀ * Q * Wᵀ)`
(`W = weightedPinv A Q`). -/
noncomputable def nystromFirstOrderPerturb (A : Matrix n n ℝ) (Q Δ : Matrix n k ℝ) :
    Matrix n n ℝ :=
  weightedPinv A Q * Δᵀ + Δ * (weightedPinv A Q)ᵀ -
    (2 : ℝ)⁻¹ • (weightedPinv A Q * Qᵀ * Δ * (weightedPinv A Q)ᵀ) -
    (2 : ℝ)⁻¹ • (weightedPinv A Q * Δᵀ * Q * (weightedPinv A Q)ᵀ)

/-- Definitional expansion of `nystromFirstOrderPerturb`. -/
theorem nystromFirstOrderPerturb_def (A : Matrix n n ℝ) (Q Δ : Matrix n k ℝ) :
    nystromFirstOrderPerturb A Q Δ =
      weightedPinv A Q * Δᵀ + Δ * (weightedPinv A Q)ᵀ -
        (2 : ℝ)⁻¹ • (weightedPinv A Q * Qᵀ * Δ * (weightedPinv A Q)ᵀ) -
        (2 : ℝ)⁻¹ • (weightedPinv A Q * Δᵀ * Q * (weightedPinv A Q)ᵀ) := by rfl

@[simp, grind =] theorem nystromFirstOrderPerturb_zero_perturb (A : Matrix n n ℝ)
    (Q : Matrix n k ℝ) : nystromFirstOrderPerturb A Q 0 = 0 := by
  simp [nystromFirstOrderPerturb_def]

@[simp, grind =] theorem nystromFirstOrderPerturb_zero_sketch (A : Matrix n n ℝ)
    (Δ : Matrix n k ℝ) : nystromFirstOrderPerturb A (0 : Matrix n k ℝ) Δ = 0 := by
  simp [nystromFirstOrderPerturb_def]

/-- Compact form of `nystromFirstOrderPerturb` via `symmetrizedSketchPerturb`. -/
theorem nystromFirstOrderPerturb_eq_sub_symmetrized (A : Matrix n n ℝ) (Q Δ : Matrix n k ℝ) :
    nystromFirstOrderPerturb A Q Δ =
      weightedPinv A Q * Δᵀ + Δ * (weightedPinv A Q)ᵀ -
        weightedPinv A Q * symmetrizedSketchPerturb Q Δ * (weightedPinv A Q)ᵀ := by
  rw [nystromFirstOrderPerturb_def, symmetrizedSketchPerturb_def, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, smul_add, sub_sub]
  simp only [Matrix.mul_assoc]

/-- Symmetry of `nystromFirstOrderPerturb A Q Δ` for all `A, Q, Δ`. -/
theorem isSymm_nystromFirstOrderPerturb (A : Matrix n n ℝ) (Q Δ : Matrix n k ℝ) :
    (nystromFirstOrderPerturb A Q Δ).IsSymm := by
  rw [nystromFirstOrderPerturb_eq_sub_symmetrized]
  have h1 : (weightedPinv A Q * Δᵀ + Δ * (weightedPinv A Q)ᵀ).IsSymm := by
    rw [IsSymm, transpose_add, transpose_mul, transpose_mul, transpose_transpose,
      transpose_transpose, add_comm]
  have h2 : (weightedPinv A Q * symmetrizedSketchPerturb Q Δ * (weightedPinv A Q)ᵀ).IsSymm := by
    rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose,
      (isSymm_symmetrizedSketchPerturb Q Δ).eq, Matrix.mul_assoc]
  exact h1.sub h2

/-- **First-order spectral perturbation bound**: when `Qᵀ * Q = 1`,
`‖nystromFirstOrderPerturb A Q Δ‖ ≤ (2 * ‖weightedPinv A Q‖ + ‖weightedPinv A Q‖ ^ 2) * ‖Δ‖`. -/
theorem l2_opNorm_nystromFirstOrderPerturb_le [DecidableEq n] [DecidableEq k]
    (A : Matrix n n ℝ) {Q : Matrix n k ℝ} (hQ : Qᵀ * Q = 1) (Δ : Matrix n k ℝ) :
    ‖nystromFirstOrderPerturb A Q Δ‖ ≤
      (2 * ‖weightedPinv A Q‖ + ‖weightedPinv A Q‖ ^ 2) * ‖Δ‖ := by
  let W := weightedPinv A Q; let S := symmetrizedSketchPerturb Q Δ
  have hWt : ‖Wᵀ‖ = ‖W‖ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose W
  have hΔt : ‖Δᵀ‖ = ‖Δ‖ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose Δ
  have hS : ‖S‖ ≤ ‖Δ‖ := l2_opNorm_symmetrizedSketchPerturb_le hQ Δ
  have hterm1 : ‖W * Δᵀ‖ ≤ ‖W‖ * ‖Δ‖ := (l2_opNorm_mul W Δᵀ).trans_eq (by rw [hΔt])
  have hterm2 : ‖Δ * Wᵀ‖ ≤ ‖Δ‖ * ‖W‖ := (l2_opNorm_mul Δ Wᵀ).trans_eq (by rw [hWt])
  have hterm3 : ‖W * S * Wᵀ‖ ≤ ‖W‖ ^ 2 * ‖Δ‖ := by
    calc ‖W * S * Wᵀ‖ ≤ ‖W * S‖ * ‖Wᵀ‖ := l2_opNorm_mul _ _
      _ ≤ ‖W‖ * ‖S‖ * ‖W‖ := by
          rw [hWt]; exact mul_le_mul_of_nonneg_right (l2_opNorm_mul W S) (norm_nonneg _)
      _ ≤ ‖W‖ * ‖Δ‖ * ‖W‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS (norm_nonneg W)) (norm_nonneg W)
      _ = ‖W‖ ^ 2 * ‖Δ‖ := by ring
  rw [nystromFirstOrderPerturb_eq_sub_symmetrized]
  calc ‖W * Δᵀ + Δ * Wᵀ - W * S * Wᵀ‖
      ≤ (‖W * Δᵀ‖ + ‖Δ * Wᵀ‖) + ‖W * S * Wᵀ‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (‖W‖ * ‖Δ‖ + ‖Δ‖ * ‖W‖) + ‖W‖ ^ 2 * ‖Δ‖ := add_le_add (add_le_add hterm1 hterm2) hterm3
    _ = (2 * ‖W‖ + ‖W‖ ^ 2) * ‖Δ‖ := by ring

/-- **Total first-order Nyström error triangle inequality** when `Qᵀ * Q = 1`. -/
theorem l2_opNorm_sub_add_nystromFirstOrderPerturb_le [DecidableEq n] [DecidableEq k]
    (A : Matrix n n ℝ) {Q : Matrix n k ℝ} (hQ : Qᵀ * Q = 1) (Δ : Matrix n k ℝ) :
    ‖A - (psdNystromApprox A Q + nystromFirstOrderPerturb A Q Δ)‖ ≤
      ‖psdNystromError A Q‖ + (2 * ‖weightedPinv A Q‖ + ‖weightedPinv A Q‖ ^ 2) * ‖Δ‖ := by
  rw [show A - (psdNystromApprox A Q + nystromFirstOrderPerturb A Q Δ) =
      psdNystromError A Q - nystromFirstOrderPerturb A Q Δ by rw [psdNystromError_def]; abel]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl (l2_opNorm_nystromFirstOrderPerturb_le A hQ Δ))
end FirstOrderPerturb

section Measurability
private lemma measurable_transpose_fin {m l : ℕ} :
    Measurable (Matrix.transpose : Matrix (Fin m) (Fin l) ℝ → Matrix (Fin l) (Fin m) ℝ) :=
  continuous_id.matrix_transpose.measurable
private lemma measurable_matrix_add_fin {m l : ℕ} {α : Type*} [MeasurableSpace α]
    {f g : α → Matrix (Fin m) (Fin l) ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun ω ↦ f ω + g ω :=
  Measurable.of_eval_matrix _ fun _ _ ↦
    (Matrix.measurable_apply.comp hf).add (Matrix.measurable_apply.comp hg)
private lemma measurable_matrix_sub_fin {m l : ℕ} {α : Type*} [MeasurableSpace α]
    {f g : α → Matrix (Fin m) (Fin l) ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun ω ↦ f ω - g ω :=
  Measurable.of_eval_matrix _ fun _ _ ↦
    (Matrix.measurable_apply.comp hf).sub (Matrix.measurable_apply.comp hg)

/-- Borel measurability of `ω ↦ symmetrizedSketchPerturb (Q ω) (Δ ω)`. -/
@[fun_prop] theorem measurable_symmetrizedSketchPerturb {n k : ℕ} {α : Type*} [MeasurableSpace α]
    {Q Δ : α → Matrix (Fin n) (Fin k) ℝ} (hQ : Measurable Q) (hΔ : Measurable Δ) :
    Measurable fun ω ↦ symmetrizedSketchPerturb (Q ω) (Δ ω) := by
  rw [show (fun ω ↦ symmetrizedSketchPerturb (Q ω) (Δ ω)) =
      fun ω ↦ (2 : ℝ)⁻¹ • ((Q ω)ᵀ * Δ ω + (Δ ω)ᵀ * Q ω) from
    funext fun ω ↦ symmetrizedSketchPerturb_def (Q ω) (Δ ω)]
  have hsum := measurable_matrix_add_fin
    (TauCeti.measurable_matrix_mul.comp ((measurable_transpose_fin.comp hQ).prodMk hΔ))
    (TauCeti.measurable_matrix_mul.comp ((measurable_transpose_fin.comp hΔ).prodMk hQ))
  exact Measurable.of_eval_matrix _ fun _ _ ↦
    measurable_const.mul (Matrix.measurable_apply.comp hsum)

/-- Borel measurability of `ω ↦ perturbedNystromGram A (Q ω) (Δ ω)`. -/
@[fun_prop] theorem measurable_perturbedNystromGram {n k : ℕ} {α : Type*} [MeasurableSpace α]
    (A : Matrix (Fin n) (Fin n) ℝ) {Q Δ : α → Matrix (Fin n) (Fin k) ℝ}
    (hQ : Measurable Q) (hΔ : Measurable Δ) :
    Measurable fun ω ↦ perturbedNystromGram A (Q ω) (Δ ω) := by
  rw [show (fun ω ↦ perturbedNystromGram A (Q ω) (Δ ω)) =
      fun ω ↦ (Q ω)ᵀ * (A * Q ω) + symmetrizedSketchPerturb (Q ω) (Δ ω) from
    funext fun ω ↦ by rw [perturbedNystromGram_def, Matrix.mul_assoc]]
  have hAQ : Measurable fun ω ↦ A * Q ω :=
    (continuous_const.matrix_mul continuous_id).measurable.comp hQ
  exact measurable_matrix_add_fin
    (TauCeti.measurable_matrix_mul.comp ((measurable_transpose_fin.comp hQ).prodMk hAQ))
    (measurable_symmetrizedSketchPerturb hQ hΔ)

/-- Borel measurability of `ω ↦ perturbedPsdNystromApprox A (Q ω) (Δ ω)`. -/
@[fun_prop] theorem measurable_perturbedPsdNystromApprox {n k : ℕ} {α : Type*} [MeasurableSpace α]
    (A : Matrix (Fin n) (Fin n) ℝ) {Q Δ : α → Matrix (Fin n) (Fin k) ℝ}
    (hQ : Measurable Q) (hΔ : Measurable Δ) :
    Measurable fun ω ↦ perturbedPsdNystromApprox A (Q ω) (Δ ω) := by
  rw [show (fun ω ↦ perturbedPsdNystromApprox A (Q ω) (Δ ω)) =
      fun ω ↦ (A * Q ω + Δ ω) * (perturbedNystromGram A (Q ω) (Δ ω)).pinv * (A * Q ω + Δ ω)ᵀ from
    funext fun ω ↦ perturbedPsdNystromApprox_def A (Q ω) (Δ ω)]
  have hAQ : Measurable fun ω ↦ A * Q ω :=
    (continuous_const.matrix_mul continuous_id).measurable.comp hQ
  have hY := measurable_matrix_add_fin hAQ hΔ
  exact TauCeti.measurable_matrix_mul.comp ((TauCeti.measurable_matrix_mul.comp
    (hY.prodMk (measurable_pinv.comp (measurable_perturbedNystromGram A hQ hΔ)))).prodMk
    (measurable_transpose_fin.comp hY))

/-- Borel measurability of `ω ↦ psdNystromFiniteError A (Q ω) (Δ ω)`. -/
@[fun_prop] theorem measurable_psdNystromFiniteError {n k : ℕ} {α : Type*} [MeasurableSpace α]
    (A : Matrix (Fin n) (Fin n) ℝ) {Q Δ : α → Matrix (Fin n) (Fin k) ℝ}
    (hQ : Measurable Q) (hΔ : Measurable Δ) :
    Measurable fun ω ↦ psdNystromFiniteError A (Q ω) (Δ ω) := by
  rw [show (fun ω ↦ psdNystromFiniteError A (Q ω) (Δ ω)) =
      fun ω ↦ psdNystromApprox A (Q ω) - perturbedPsdNystromApprox A (Q ω) (Δ ω) from
    funext fun ω ↦ psdNystromFiniteError_def A (Q ω) (Δ ω)]
  exact measurable_matrix_sub_fin ((measurable_psdNystromApprox A).comp hQ)
    (measurable_perturbedPsdNystromApprox A hQ hΔ)

/-- Borel measurability of `ω ↦ nystromFirstOrderPerturb A (Q ω) (Δ ω)`. -/
@[fun_prop] theorem measurable_nystromFirstOrderPerturb {n k : ℕ} {α : Type*} [MeasurableSpace α]
    (A : Matrix (Fin n) (Fin n) ℝ) {Q Δ : α → Matrix (Fin n) (Fin k) ℝ}
    (hQ : Measurable Q) (hΔ : Measurable Δ) :
    Measurable fun ω ↦ nystromFirstOrderPerturb A (Q ω) (Δ ω) := by
  rw [show (fun ω ↦ nystromFirstOrderPerturb A (Q ω) (Δ ω)) =
      fun ω ↦ weightedPinv A (Q ω) * (Δ ω)ᵀ + Δ ω * (weightedPinv A (Q ω))ᵀ -
        weightedPinv A (Q ω) * symmetrizedSketchPerturb (Q ω) (Δ ω) * (weightedPinv A (Q ω))ᵀ from
    funext fun ω ↦ nystromFirstOrderPerturb_eq_sub_symmetrized A (Q ω) (Δ ω)]
  have hW := (measurable_weightedPinv A).comp hQ
  have hWt := measurable_transpose_fin.comp hW
  exact measurable_matrix_sub_fin
    (measurable_matrix_add_fin
      (TauCeti.measurable_matrix_mul.comp (hW.prodMk (measurable_transpose_fin.comp hΔ)))
      (TauCeti.measurable_matrix_mul.comp (hΔ.prodMk hWt)))
    (TauCeti.measurable_matrix_mul.comp ((TauCeti.measurable_matrix_mul.comp
      (hW.prodMk (measurable_symmetrizedSketchPerturb hQ hΔ))).prodMk hWt))
end Measurability

section SchurComplementAndNonlinearBounds
variable {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]

/-- **Positive definiteness of `perturbedNystromGram A Q Δ`** when `(Qᵀ * A * Q).PosDef`,
`Qᵀ * Q = 1`, and `‖(Qᵀ * A * Q)⁻¹‖ * ‖Δ‖ < 1`. -/
theorem posDef_perturbedNystromGram {A : Matrix n n ℝ} {Q Δ : Matrix n k ℝ}
    (hM : (Qᵀ * A * Q).PosDef) (hQ : Qᵀ * Q = 1) (hΔ : ‖(Qᵀ * A * Q)⁻¹‖ * ‖Δ‖ < 1) :
    (perturbedNystromGram A Q Δ).PosDef := by
  let M := Qᵀ * A * Q; let S := symmetrizedSketchPerturb Q Δ
  have hB_herm : (perturbedNystromGram A Q Δ).IsHermitian := by
    rw [perturbedNystromGram_def, isHermitian_iff_isSymm]
    exact hM.isHermitian.isSymm.add (isSymm_symmetrizedSketchPerturb Q Δ)
  by_cases hk : Nonempty k
  · have hM_inv_norm : ‖M⁻¹‖ = (hM.isHermitian.isSymm.minEigenvalue)⁻¹ := by
      have heq : ‖LinearMap.toContinuousLinearMap (toEuclideanLin M⁻¹)‖ = ‖M⁻¹‖ := rfl
      rw [← heq, ← hM.inv.posSemidef.maxEigenvalue_eq_l2_opNorm, hM.maxEigenvalue_inv]
    have hlt : (hM.isHermitian.isSymm.minEigenvalue)⁻¹ * ‖Δ‖ < 1 := hM_inv_norm ▸ hΔ
    have hΔ_lt : ‖Δ‖ < hM.isHermitian.isSymm.minEigenvalue := by
      simpa only [mul_one] using (inv_mul_lt_iff₀ hM.isSymm_minEigenvalue_pos).mp hlt
    have hS_le : ‖S‖ ≤ ‖Δ‖ := l2_opNorm_symmetrizedSketchPerturb_le hQ Δ
    refine PosDef.of_dotProduct_mulVec_pos hB_herm fun x hx ↦ ?_
    rw [star_trivial, perturbedNystromGram_def, add_mulVec, dotProduct_add]
    have hM_ray := hM.isHermitian.isSymm.minEigenvalue_mul_dotProduct_le x
    let u : EuclideanSpace ℝ k := WithLp.toLp 2 x
    have hu_sq : ‖u‖ ^ 2 = dotProduct x x := by
      rw [EuclideanSpace.real_norm_sq_eq]; simp [u, dotProduct, sq]
    have habs : |dotProduct x (S *ᵥ x)| ≤ ‖S‖ * dotProduct x x := by
      calc |dotProduct x (S *ᵥ x)| = |⟪u, toEuclideanLin S u⟫| := by
            rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]; rfl
        _ ≤ ‖u‖ * (‖S‖ * ‖u‖) := (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
            ((LinearMap.toContinuousLinearMap (toEuclideanLin S)).le_opNorm u) (norm_nonneg u))
        _ = ‖S‖ * dotProduct x x := by rw [← hu_sq]; ring
    have hx_pos : 0 < dotProduct x x := by
      simpa only [star_trivial] using (dotProduct_self_star_pos_iff (v := x)).mpr hx
    linarith [(abs_le.mp habs).1, mul_pos (sub_pos.mpr (hS_le.trans_lt hΔ_lt)) hx_pos]
  · have : IsEmpty k := not_nonempty_iff.mp hk
    exact PosDef.of_dotProduct_mulVec_pos hB_herm fun x hx ↦ (hx (Subsingleton.elim x 0)).elim

/-- **Inverse spectral norm bound for `perturbedNystromGram A Q Δ`** when `(Qᵀ * A * Q).PosDef`,
`Qᵀ * Q = 1`, and `‖(Qᵀ * A * Q)⁻¹‖ * ‖Δ‖ < 1`. -/
theorem l2_opNorm_inv_perturbedNystromGram_le {A : Matrix n n ℝ} {Q Δ : Matrix n k ℝ}
    (hM : (Qᵀ * A * Q).PosDef) (hQ : Qᵀ * Q = 1) (hΔ : ‖(Qᵀ * A * Q)⁻¹‖ * ‖Δ‖ < 1) :
    ‖(perturbedNystromGram A Q Δ)⁻¹‖ ≤ ‖(Qᵀ * A * Q)⁻¹‖ / (1 - ‖(Qᵀ * A * Q)⁻¹‖ * ‖Δ‖) := by
  have hMS : ‖(Qᵀ * A * Q)⁻¹‖ * ‖symmetrizedSketchPerturb Q Δ‖ ≤ ‖(Qᵀ * A * Q)⁻¹‖ * ‖Δ‖ :=
    mul_le_mul_of_nonneg_left (l2_opNorm_symmetrizedSketchPerturb_le hQ Δ) (norm_nonneg _)
  rw [perturbedNystromGram_def]
  exact (isUnit_add_and_l2_opNorm_inv_le hM.isUnit (hMS.trans_lt hΔ)).2.trans
    (div_le_div_of_nonneg_left (norm_nonneg _) (sub_pos.mpr hΔ) (sub_le_sub_left hMS 1))

/-- **Exact Schur-complement expansion of `perturbedPsdNystromApprox A Q Δ`** into
`psdNystromApprox A Q + nystromFirstOrderPerturb A Q Δ` plus the quadratic remainder
`(Δ - W * S) * B⁻¹ * (Δ - W * S)ᵀ` when `A` is symmetric and `Qᵀ * A * Q`, `B` are nonsingular. -/
theorem perturbedPsdNystromApprox_eq_add_firstOrder_add_remainder {A : Matrix n n ℝ} (hA : A.IsSymm)
    {Q Δ : Matrix n k ℝ} (hM : IsUnit (Qᵀ * A * Q)) (hG : IsUnit (perturbedNystromGram A Q Δ)) :
    perturbedPsdNystromApprox A Q Δ =
      psdNystromApprox A Q + nystromFirstOrderPerturb A Q Δ +
        (Δ - weightedPinv A Q * symmetrizedSketchPerturb Q Δ) *
          (perturbedNystromGram A Q Δ)⁻¹ *
          (Δ - weightedPinv A Q * symmetrizedSketchPerturb Q Δ)ᵀ := by
  let Y := A * Q; let M := Qᵀ * A * Q; let S := symmetrizedSketchPerturb Q Δ
  let B := perturbedNystromGram A Q Δ; let W := weightedPinv A Q; let R := Δ - W * S
  have hdetM : IsUnit M.det := (isUnit_iff_isUnit_det M).mp hM
  have hdetB : IsUnit B.det := (isUnit_iff_isUnit_det B).mp hG
  have hMt : Mᵀ = M := by
    dsimp [M]; rw [transpose_mul, transpose_mul, transpose_transpose, hA.eq, Matrix.mul_assoc]
  have hSt : Sᵀ = S := (isSymm_symmetrizedSketchPerturb Q Δ).eq
  have hBt : Bᵀ = B := (isSymm_perturbedNystromGram hA Q Δ).eq
  have hW_eq : W = Y * M⁻¹ := weightedPinv_eq_mul_inv hM
  have hWM : W * M = Y := by rw [hW_eq, Matrix.mul_assoc, nonsing_inv_mul M hdetM, Matrix.mul_one]
  have hWMWt : W * M * Wᵀ = psdNystromApprox A Q := by
    have hWt : Wᵀ = M⁻¹ * Yᵀ := by rw [hW_eq, transpose_mul, transpose_nonsing_inv, hMt]
    rw [hWM, hWt, psdNystromApprox_def, IsUnit.pinv_eq_inv hM]; simp only [Y, M, Matrix.mul_assoc]
  have hYΔ : Y + Δ = W * B + R := by
    dsimp [B, R]; rw [perturbedNystromGram_def, Matrix.mul_add, hWM]; abel
  have hYΔt : (Y + Δ)ᵀ = B * Wᵀ + Rᵀ := by rw [hYΔ, transpose_add, transpose_mul, hBt]
  have hexp : (W * B + R) * B⁻¹ * (B * Wᵀ + Rᵀ) =
      W * B * Wᵀ + W * Rᵀ + R * Wᵀ + R * B⁻¹ * Rᵀ := by
    have h1 : W * B * B⁻¹ * (B * Wᵀ) = W * B * Wᵀ := by
      rw [Matrix.mul_assoc W B B⁻¹, mul_nonsing_inv B hdetB, Matrix.mul_one, ← Matrix.mul_assoc]
    have h2 : W * B * B⁻¹ * Rᵀ = W * Rᵀ := by
      rw [Matrix.mul_assoc W B B⁻¹, mul_nonsing_inv B hdetB, Matrix.mul_one]
    have h3 : R * B⁻¹ * (B * Wᵀ) = R * Wᵀ := by
      calc R * B⁻¹ * (B * Wᵀ) = R * (B⁻¹ * B) * Wᵀ := by simp only [Matrix.mul_assoc]
        _ = R * Wᵀ := by rw [nonsing_inv_mul B hdetB, Matrix.mul_one]
    rw [Matrix.mul_add ((W * B + R) * B⁻¹), Matrix.add_mul, Matrix.add_mul, Matrix.add_mul,
      h1, h2, h3]; abel
  have hlin : W * B * Wᵀ + W * Rᵀ + R * Wᵀ =
      psdNystromApprox A Q + nystromFirstOrderPerturb A Q Δ := by
    have hWBWt : W * B * Wᵀ = psdNystromApprox A Q + W * S * Wᵀ := by
      dsimp [B]; rw [perturbedNystromGram_def, Matrix.mul_add, Matrix.add_mul, hWMWt]
    have hWRt : W * Rᵀ = W * Δᵀ - W * S * Wᵀ := by
      dsimp [R]; rw [transpose_sub, transpose_mul, hSt, Matrix.mul_sub, ← Matrix.mul_assoc]
    have hRWt : R * Wᵀ = Δ * Wᵀ - W * S * Wᵀ := by dsimp [R]; rw [Matrix.sub_mul]
    rw [hWBWt, hWRt, hRWt, nystromFirstOrderPerturb_eq_sub_symmetrized]; abel
  rw [perturbedPsdNystromApprox_eq_inv hG]; change (Y + Δ) * B⁻¹ * (Y + Δ)ᵀ = _
  rw [hYΔt, hYΔ, hexp, hlin]

/-- **Loewner lower bound**: `psdNystromApprox A Q + nystromFirstOrderPerturb A Q Δ ≤
perturbedPsdNystromApprox A Q Δ` when `A.IsSymm`, `IsUnit (Qᵀ * A * Q)`, and
`(perturbedNystromGram A Q Δ).PosDef`. -/
theorem add_nystromFirstOrderPerturb_le_perturbedPsdNystromApprox {A : Matrix n n ℝ}
    (hA : A.IsSymm) {Q Δ : Matrix n k ℝ} (hM : IsUnit (Qᵀ * A * Q))
    (hG : (perturbedNystromGram A Q Δ).PosDef) :
    psdNystromApprox A Q + nystromFirstOrderPerturb A Q Δ ≤ perturbedPsdNystromApprox A Q Δ := by
  rw [Matrix.le_iff, perturbedPsdNystromApprox_eq_add_firstOrder_add_remainder hA hM hG.isUnit,
    add_sub_cancel_left,
    ← conjTranspose_eq_transpose_of_trivial (Δ - weightedPinv A Q * symmetrizedSketchPerturb Q Δ)]
  exact hG.inv.posSemidef.mul_mul_conjTranspose_same _

/-- **Nonlinear finite-precision Nyström error bound** when `A.IsSymm`, `(Qᵀ * A * Q).PosDef`,
`Qᵀ * Q = 1`, and `‖(Qᵀ * A * Q)⁻¹‖ * ‖Δ‖ < 1`. -/
theorem l2_opNorm_psdNystromFiniteError_le [DecidableEq n] {A : Matrix n n ℝ} (hA : A.IsSymm)
    {Q Δ : Matrix n k ℝ} (hM : (Qᵀ * A * Q).PosDef) (hQ : Qᵀ * Q = 1)
    (hΔ : ‖(Qᵀ * A * Q)⁻¹‖ * ‖Δ‖ < 1) :
    ‖psdNystromFiniteError A Q Δ‖ ≤
      (2 * ‖weightedPinv A Q‖ + ‖weightedPinv A Q‖ ^ 2) * ‖Δ‖ +
        ‖(Qᵀ * A * Q)⁻¹‖ * (1 + ‖weightedPinv A Q‖) ^ 2 * ‖Δ‖ ^ 2 /
          (1 - ‖(Qᵀ * A * Q)⁻¹‖ * ‖Δ‖) := by
  let W := weightedPinv A Q; let S := symmetrizedSketchPerturb Q Δ
  let B := perturbedNystromGram A Q Δ; let R := Δ - W * S
  have hB_pd : B.PosDef := posDef_perturbedNystromGram hM hQ hΔ
  have hE_eq : psdNystromFiniteError A Q Δ = -(nystromFirstOrderPerturb A Q Δ + R * B⁻¹ * Rᵀ) := by
    rw [psdNystromFiniteError_def,
      perturbedPsdNystromApprox_eq_add_firstOrder_add_remainder hA hM.isUnit hB_pd.isUnit]; abel
  have hR_norm : ‖R‖ ≤ (1 + ‖W‖) * ‖Δ‖ := by
    calc ‖Δ - W * S‖ ≤ ‖Δ‖ + ‖W‖ * ‖S‖ :=
          (norm_sub_le Δ (W * S)).trans (add_le_add le_rfl (l2_opNorm_mul W S))
      _ ≤ ‖Δ‖ + ‖W‖ * ‖Δ‖ := add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (l2_opNorm_symmetrizedSketchPerturb_le hQ Δ) (norm_nonneg W))
      _ = (1 + ‖W‖) * ‖Δ‖ := by ring
  have hRt_norm : ‖Rᵀ‖ = ‖R‖ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose R
  have hR_sq : ‖R‖ ^ 2 ≤ (1 + ‖W‖) ^ 2 * ‖Δ‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg R) hR_norm 2).trans_eq (by ring)
  have hrem : ‖R * B⁻¹ * Rᵀ‖ ≤
      ‖(Qᵀ * A * Q)⁻¹‖ * (1 + ‖W‖) ^ 2 * ‖Δ‖ ^ 2 / (1 - ‖(Qᵀ * A * Q)⁻¹‖ * ‖Δ‖) := by
    calc ‖R * B⁻¹ * Rᵀ‖ ≤ ‖B⁻¹‖ * ‖R‖ ^ 2 := by
          refine ((l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
            (l2_opNorm_mul R B⁻¹) (norm_nonneg _))).trans_eq ?_
          rw [hRt_norm]; ring
      _ ≤ (‖(Qᵀ * A * Q)⁻¹‖ / (1 - ‖(Qᵀ * A * Q)⁻¹‖ * ‖Δ‖)) * ((1 + ‖W‖) ^ 2 * ‖Δ‖ ^ 2) :=
          mul_le_mul (l2_opNorm_inv_perturbedNystromGram_le hM hQ hΔ) hR_sq
            (sq_nonneg _) (div_nonneg (norm_nonneg _) (sub_nonneg.mpr hΔ.le))
      _ = _ := by ring
  rw [hE_eq, norm_neg]
  exact (norm_add_le _ _).trans (add_le_add (l2_opNorm_nystromFirstOrderPerturb_le A hQ Δ) hrem)

/-- **Linearized-form nonlinear error bound** under `‖(Qᵀ * A * Q)⁻¹‖ * ‖Δ‖ ≤ 1 / 2`. -/
theorem l2_opNorm_psdNystromFiniteError_le_of_half [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.IsSymm) {Q Δ : Matrix n k ℝ} (hM : (Qᵀ * A * Q).PosDef) (hQ : Qᵀ * Q = 1)
    (hΔ : ‖(Qᵀ * A * Q)⁻¹‖ * ‖Δ‖ ≤ 1 / 2) :
    ‖psdNystromFiniteError A Q Δ‖ ≤
      (1 + 4 * ‖weightedPinv A Q‖ + 2 * ‖weightedPinv A Q‖ ^ 2) * ‖Δ‖ := by
  refine (l2_opNorm_psdNystromFiniteError_le hA hM hQ (by linarith)).trans ?_
  let W := weightedPinv A Q
  have hden : 1 / 2 ≤ 1 - ‖(Qᵀ * A * Q)⁻¹‖ * ‖Δ‖ := by linarith
  have hinv_le : (1 - ‖(Qᵀ * A * Q)⁻¹‖ * ‖Δ‖)⁻¹ ≤ 2 := by
    have h := inv_anti₀ (by positivity : (0 : ℝ) < 1 / 2) hden; norm_num at h; exact h
  have hrem_le : ‖(Qᵀ * A * Q)⁻¹‖ * (1 + ‖W‖) ^ 2 * ‖Δ‖ ^ 2 / (1 - ‖(Qᵀ * A * Q)⁻¹‖ * ‖Δ‖) ≤
      (1 + ‖W‖) ^ 2 * ‖Δ‖ := by
    calc ‖(Qᵀ * A * Q)⁻¹‖ * (1 + ‖W‖) ^ 2 * ‖Δ‖ ^ 2 / (1 - ‖(Qᵀ * A * Q)⁻¹‖ * ‖Δ‖)
        = ((‖(Qᵀ * A * Q)⁻¹‖ * ‖Δ‖) * ((1 + ‖W‖) ^ 2 * ‖Δ‖)) *
            (1 - ‖(Qᵀ * A * Q)⁻¹‖ * ‖Δ‖)⁻¹ := by ring
      _ ≤ ((1 / 2) * ((1 + ‖W‖) ^ 2 * ‖Δ‖)) * 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hΔ (by positivity)) hinv_le
            (inv_nonneg.mpr (by linarith)) (by positivity)
      _ = (1 + ‖W‖) ^ 2 * ‖Δ‖ := by ring
  linarith [show (2 * ‖W‖ + ‖W‖ ^ 2) * ‖Δ‖ + (1 + ‖W‖) ^ 2 * ‖Δ‖ =
    (1 + 4 * ‖W‖ + 2 * ‖W‖ ^ 2) * ‖Δ‖ by ring]

/-- **Total nonlinear Nyström error bound** under `‖(Qᵀ * A * Q)⁻¹‖ * ‖Δ‖ ≤ 1 / 2`. -/
theorem l2_opNorm_sub_perturbedPsdNystromApprox_le_of_half [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.IsSymm) {Q Δ : Matrix n k ℝ} (hM : (Qᵀ * A * Q).PosDef) (hQ : Qᵀ * Q = 1)
    (hΔ : ‖(Qᵀ * A * Q)⁻¹‖ * ‖Δ‖ ≤ 1 / 2) :
    ‖A - perturbedPsdNystromApprox A Q Δ‖ ≤
      ‖psdNystromError A Q‖ +
        (1 + 4 * ‖weightedPinv A Q‖ + 2 * ‖weightedPinv A Q‖ ^ 2) * ‖Δ‖ :=
  (l2_opNorm_sub_perturbedPsdNystromApprox_le A Q Δ).trans
    (add_le_add le_rfl (l2_opNorm_psdNystromFiniteError_le_of_half hA hM hQ hΔ))
end SchurComplementAndNonlinearBounds

/-! ### 3. Concrete `Fin 2` Witness -/

section Witnesses
/-- **Concrete `2 × 2` SPD witness (`k = 1`) for finite-precision Nyström perturbation**:
for `A = diagonal ![4, 1]`, `Q = Matrix.of ![![1], ![0]]`, and
`Δ = Matrix.of ![![3 / 5], ![4 / 5]]`, `‖Δ‖ = 1`, `‖(Qᵀ * A * Q)⁻¹‖ * ‖Δ‖ = 1 / 4 ≤ 1 / 2`, the
Schur-complement remainder equals `diagonal ![0, 16 / 115]` (strictly positive on `![0, 1]`), and
the nonlinear error bound holds. -/
theorem exists_perturbedPsdNystromApprox_witness_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (Q Δ : Matrix (Fin 2) (Fin 1) ℝ),
      A.PosDef ∧ Qᵀ * Q = 1 ∧ Δ ≠ 0 ∧ ‖Δ‖ = 1 ∧ ‖(Qᵀ * A * Q)⁻¹‖ * ‖Δ‖ = 1 / 4 ∧
      perturbedPsdNystromApprox A Q Δ = Matrix.of ![![(23 / 5 : ℝ), 4 / 5], ![4 / 5, 16 / 115]] ∧
      nystromFirstOrderPerturb A Q Δ = Matrix.of ![![(3 / 5 : ℝ), 4 / 5], ![4 / 5, 0]] ∧
      perturbedPsdNystromApprox A Q Δ - (psdNystromApprox A Q + nystromFirstOrderPerturb A Q Δ) =
        diagonal ![(0 : ℝ), 16 / 115] ∧
      0 < dotProduct ![(0 : ℝ), 1] ((perturbedPsdNystromApprox A Q Δ -
        (psdNystromApprox A Q + nystromFirstOrderPerturb A Q Δ)) *ᵥ ![(0 : ℝ), 1]) ∧
      ‖psdNystromFiniteError A Q Δ‖ ≤ 7 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(4 : ℝ), 1]
  let Q : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)], ![0]]
  let Δ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(3 / 5 : ℝ)], ![4 / 5]]
  have hApd : A.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hQ : Qᵀ * Q = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [Q, Matrix.mul_apply, Fin.sum_univ_two]
  have hΔ_ne : Δ ≠ 0 := fun h ↦ by simpa [Δ] using congr_fun₂ h 0 0
  have h1_norm : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 := by
    rw [← diagonal_one, l2_opNorm_diagonal]; simp
  have hΔ_norm : ‖Δ‖ = 1 := (sq_eq_sq₀ (norm_nonneg Δ) zero_le_one).mp <| by
    have hgram : Δᴴ * Δ = 1 := by
      ext i j; fin_cases i; fin_cases j; simp [Δ, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    rw [sq, ← l2_opNorm_conjTranspose_mul_self Δ, hgram, h1_norm, one_pow]
  have hQAQ : Qᵀ * A * Q = (4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [A, Q, Matrix.mul_apply, Fin.sum_univ_two]
  have hQAQ_pd : (Qᵀ * A * Q).PosDef := hQAQ ▸ PosDef.one.smul (by norm_num : (0 : ℝ) < 4)
  have hQAQ_inv : (Qᵀ * A * Q)⁻¹ = (1 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
    inv_eq_right_inv (by rw [hQAQ, smul_mul_smul_comm, one_mul]; norm_num)
  have hQAQ_inv_norm : ‖(Qᵀ * A * Q)⁻¹‖ = 1 / 4 := by
    rw [hQAQ_inv, norm_smul, h1_norm, mul_one, Real.norm_of_nonneg (by positivity)]
  have hprod_quarter : ‖(Qᵀ * A * Q)⁻¹‖ * ‖Δ‖ = 1 / 4 := by rw [hQAQ_inv_norm, hΔ_norm, mul_one]
  have hB : perturbedNystromGram A Q Δ = (23 / 5 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [perturbedNystromGram_def, symmetrizedSketchPerturb_def, hQAQ]
    ext i j; fin_cases i; fin_cases j; simp [Q, Δ, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hB_inv : (perturbedNystromGram A Q Δ)⁻¹ = (5 / 23 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
    inv_eq_right_inv (by rw [hB, smul_mul_smul_comm, one_mul]; norm_num)
  have hpert_eq : perturbedPsdNystromApprox A Q Δ =
      Matrix.of ![![(23 / 5 : ℝ), 4 / 5], ![4 / 5, 16 / 115]] := by
    rw [perturbedPsdNystromApprox_eq_inv
      (posDef_perturbedNystromGram hQAQ_pd hQ (by linarith)).isUnit, hB_inv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, Q, Δ, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hW_eq : weightedPinv A Q = Q := by
    rw [weightedPinv_eq_mul_inv hQAQ_pd.isUnit, hQAQ_inv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Q, Matrix.mul_apply, Fin.sum_univ_two]
  have hW_norm : ‖weightedPinv A Q‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
    rw [hW_eq, sq, ← l2_opNorm_conjTranspose_mul_self Q, conjTranspose_eq_transpose_of_trivial,
      hQ, h1_norm, one_pow]
  have hfo_eq : nystromFirstOrderPerturb A Q Δ =
      Matrix.of ![![(3 / 5 : ℝ), 4 / 5], ![4 / 5, 0]] := by
    rw [nystromFirstOrderPerturb_eq_sub_symmetrized, symmetrizedSketchPerturb_def, hW_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q, Δ, Matrix.mul_apply, Fin.sum_univ_two, vecMul, dotProduct, vecHead, Function.swap];
      norm_num
  have happrox_eq : psdNystromApprox A Q = diagonal ![(4 : ℝ), 0] := by
    rw [← weightedPinv_mul_transpose_mul_eq_psdNystromApprox, hW_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Q, vecMul, dotProduct]
  have hrem_eq : perturbedPsdNystromApprox A Q Δ -
      (psdNystromApprox A Q + nystromFirstOrderPerturb A Q Δ) = diagonal ![(0 : ℝ), 16 / 115] := by
    rw [hpert_eq, happrox_eq, hfo_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num
  have hfe_le : ‖psdNystromFiniteError A Q Δ‖ ≤ 7 := by
    have h := l2_opNorm_psdNystromFiniteError_le_of_half (Δ := Δ) hApd.isHermitian.isSymm
      hQAQ_pd hQ (by linarith [hprod_quarter])
    rw [hW_norm, hΔ_norm] at h; linarith
  exact ⟨A, Q, Δ, hApd, hQ, hΔ_ne, hΔ_norm, hprod_quarter, hpert_eq, hfo_eq, hrem_eq,
    by rw [hrem_eq]; simp [dotProduct, mulVec, Fin.sum_univ_two], hfe_le⟩
end Witnesses

end Papers.arxiv_2205_13355

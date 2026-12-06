module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chuan-gang Kang, "Convergence rates of the
   Kaczmarz-Tanabe method for linear systems", arXiv:2210.02602 (v1),
   https://arxiv.org/abs/2210.02602. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Papers.arxiv_2210_02602.TanabeTheory

import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Convergence Rates and Perturbation Bounds for the Kaczmarz–Tanabe Method

This module establishes the residual monotonicity identities, singular-value contraction and
fluctuation factors, spectral pseudoinverse norm identities for `(1 - Qᵀ Q)^{1/2}`, exact and
strict convergence rates for consistent linear systems, global convergence to the affine
minimum-norm projection `P_{N(A)} y₀ + A⁺ b`, and sharp perturbation error estimates for the
Kaczmarz–Tanabe method, together with concrete counterexamples showing why consistency and
perturbation-range or full-row-rank conditions are indispensable.

## Main declarations

- `norm_kaczmarzTanabeResidual_succ_sq`, `norm_kaczmarzTanabeResidual_succ_sq_le`,
  `norm_kaczmarzTanabeResidual_succ_sq_perturbed`,
  `norm_kaczmarzTanabeResidual_succ_sq_le_perturbed`: exact and perturbed residual
  squared-norm drop identity and monotonicity under `‖L‖ ≤ 1`.
- `singularValues_kaczmarzIterMatrix_le_one`, `kaczmarzRateFactor`,
  `kaczmarzStrictRateFactor`, `kaczmarzFluctuationFactor`: singular-value upper bound
  `σ_i(Q) ≤ 1`, full contraction factor `K(A)`, strict sub-unit contraction factor `K̄(A)`, and
  perturbation fluctuation factor `Φ(A) = (1 - K̄(A))⁻¹`.
- `kaczmarzStrictRateFactor_lt_one`, `kaczmarzStrictRateFactor_eq_of_rank_eq`,
  `kaczmarzFluctuationFactor_eq_inv_one_sub_strictRateFactor`,
  `kaczmarzRateFactor_eq_l2_opNorm_sq`: algebraic and spectral relations among `K(A)`,
  `K̄(A)`, `Φ(A)`, and `‖Q‖²`.
- `isSymm_sqrt_one_sub_kaczmarzIterMatrix_transpose_mul_self`,
  `posSemidef_sqrt_one_sub_kaczmarzIterMatrix_transpose_mul_self`,
  `singularValues_sqrt_one_sub_kaczmarzIterMatrix_transpose_mul_self`,
  `l2_opNorm_pinv_sqrt_one_sub_transpose_mul_self`,
  `inv_opNorm_pinv_mul_le_norm_sqrt_one_sub_transpose_mul_self`,
  `le_norm_sqrt_one_sub_kaczmarzIterMatrix_transpose_mul_self_sq`,
  `norm_kaczmarzIterMatrix_sq_le_strictRateFactor_mul`: singular values and Moore–Penrose
  pseudoinverse norm of `(1 - Qᵀ Q)^{1/2}` and spectral lower/upper bounds on `(ker A)ᗮ`.
- `norm_kaczmarzTanabeError_succ_sq`,
  `norm_kaczmarzTanabeError_succ_sq_eq_sub_sqrt`,
  `norm_kaczmarzTanabeError_succ_sq_le_strict`,
  `norm_kaczmarzTanabeError_sq_le_strict_pow`,
  `norm_kaczmarzTanabeError_succ_sq_le`, `norm_kaczmarzTanabeError_sq_le_pow`,
  `tendsto_kaczmarzTanabeIter`,
  `exists_inconsistent_kaczmarzTanabeError_violates_rate`: exact error norm drop, strict and
  full geometric convergence bounds, global convergence for consistent systems, and a `2 × 1`
  inconsistent counterexample.
- `norm_kaczmarzTanabePerturbedError_succ_le_general`,
  `norm_kaczmarzTanabePerturbedError_le_general`,
  `norm_kaczmarzRowMatrix_transpose_mul_scaling_apply_le_two_mul_pinv`,
  `l2_opNorm_kaczmarzRowMatrix_transpose_mul_scaling_le_two_mul_pinv_of_rank_eq`,
  `norm_kaczmarzTanabePerturbedError_succ_le`,
  `norm_kaczmarzTanabePerturbedError_le`,
  `norm_kaczmarzTanabePerturbedError_succ_le_of_rank_eq`,
  `norm_kaczmarzTanabePerturbedError_le_of_rank_eq`,
  `exists_perturbed_error_violates_two_mul_pinv`: general, range-restricted, and
  full-row-rank perturbation error bounds, together with a `5 × 1` out-of-range counterexample.

## Source correspondence

- `arXiv:2210.02602v1`
  (`Convergence_rates_of_the_Kaczmarz-Tanabe_method_for_linear_systems.tex`):
  - Theorem 2.9 (`L323–331`): `norm_kaczmarzTanabeResidual_succ_sq`,
    `norm_kaczmarzTanabeResidual_succ_sq_le`.
  - Theorem 2.10 and Eqs. (12)–(18) (`L354–442`):
    `singularValues_kaczmarzIterMatrix_le_one`,
    `kaczmarzRateFactor`, `kaczmarzRateFactor_eq_l2_opNorm_sq`,
    `singularValues_sqrt_one_sub_kaczmarzIterMatrix_transpose_mul_self`,
    `l2_opNorm_pinv_sqrt_one_sub_transpose_mul_self`,
    `inv_opNorm_pinv_mul_le_norm_sqrt_one_sub_transpose_mul_self`,
    `norm_kaczmarzTanabeError_succ_sq`,
    `norm_kaczmarzTanabeError_succ_sq_eq_sub_sqrt`,
    `norm_kaczmarzTanabeError_succ_sq_le`, `norm_kaczmarzTanabeError_sq_le_pow`,
    `exists_inconsistent_kaczmarzTanabeError_violates_rate`.
  - Corollary 2.11 (`L454–459`): `kaczmarzStrictRateFactor`,
    `kaczmarzStrictRateFactor_lt_one`, `kaczmarzStrictRateFactor_eq_of_rank_eq`,
    `le_norm_sqrt_one_sub_kaczmarzIterMatrix_transpose_mul_self_sq`,
    `norm_kaczmarzIterMatrix_sq_le_strictRateFactor_mul`,
    `norm_kaczmarzTanabeError_succ_sq_le_strict`,
    `norm_kaczmarzTanabeError_sq_le_strict_pow`, `tendsto_kaczmarzTanabeIter`.
  - Theorem 3.1 and Eq. (22) (`L481–494`):
    `norm_kaczmarzTanabeResidual_succ_sq_perturbed`,
    `norm_kaczmarzTanabeResidual_succ_sq_le_perturbed`.
  - Theorem 3.3 and Eqs. (23)–(27) (`L511–540`):
    `kaczmarzFluctuationFactor`,
    `kaczmarzFluctuationFactor_eq_inv_one_sub_strictRateFactor`,
    `norm_kaczmarzTanabePerturbedError_succ_le_general`,
    `norm_kaczmarzTanabePerturbedError_le_general`,
    `norm_kaczmarzRowMatrix_transpose_mul_scaling_apply_le_two_mul_pinv`,
    `l2_opNorm_kaczmarzRowMatrix_transpose_mul_scaling_le_two_mul_pinv_of_rank_eq`,
    `norm_kaczmarzTanabePerturbedError_succ_le`,
    `norm_kaczmarzTanabePerturbedError_le`,
    `norm_kaczmarzTanabePerturbedError_succ_le_of_rank_eq`,
    `norm_kaczmarzTanabePerturbedError_le_of_rank_eq`,
    `exists_perturbed_error_violates_two_mul_pinv`.
-/

public section

namespace Papers.arxiv_2210_02602

open scoped Matrix.Norms.L2Operator InnerProductSpace MatrixOrder
open Matrix

variable {m n : ℕ}

/-! ### Private linear-algebra helpers -/

private lemma toEuclideanLin_mul_apply {p q r : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (N : Matrix (Fin q) (Fin r) ℝ) (x : EuclideanSpace ℝ (Fin r)) :
    (M * N).toEuclideanLin x = M.toEuclideanLin (N.toEuclideanLin x) := by
  ext i
  simp [mulVec_mulVec]

private lemma toEuclideanLin_one_apply {p : ℕ} (x : EuclideanSpace ℝ (Fin p)) :
    (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin x = x := by
  ext i
  simp

private lemma toEuclideanLin_sub_matrix_apply {p q : ℕ} (M N : Matrix (Fin p) (Fin q) ℝ)
    (x : EuclideanSpace ℝ (Fin q)) :
    (M - N).toEuclideanLin x = M.toEuclideanLin x - N.toEuclideanLin x := by
  ext i
  simp

private lemma norm_toEuclideanLin_le {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (x : EuclideanSpace ℝ (Fin q)) :
    ‖M.toEuclideanLin x‖ ≤ ‖M‖ * ‖x‖ :=
  M.l2_opNorm_mulVec x

private lemma inner_transpose_right {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (x : EuclideanSpace ℝ (Fin q)) (y : EuclideanSpace ℝ (Fin p)) :
    ⟪M.toEuclideanLin x, y⟫_ℝ = ⟪x, Mᵀ.toEuclideanLin y⟫_ℝ := by
  rw [← conjTranspose_eq_transpose_of_trivial, toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_inner_right]

private lemma norm_apply_sq_eq_sub_inner_one_sub_transpose_mul_self {p : ℕ}
    (M : Matrix (Fin p) (Fin p) ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    ‖M.toEuclideanLin x‖ ^ 2 =
      ‖x‖ ^ 2 - ⟪(1 - Mᵀ * M).toEuclideanLin x, x⟫_ℝ := by
  have hinner : ⟪Mᵀ.toEuclideanLin (M.toEuclideanLin x), x⟫_ℝ = ‖M.toEuclideanLin x‖ ^ 2 := by
    rw [inner_transpose_right, transpose_transpose, real_inner_self_eq_norm_sq]
  rw [toEuclideanLin_sub_matrix_apply, toEuclideanLin_one_apply, toEuclideanLin_mul_apply,
    inner_sub_left, real_inner_self_eq_norm_sq, hinner, sub_sub_cancel]

/-! ### Exact and perturbed residual monotonicity -/

/-- For every right-hand side `b : EuclideanSpace ℝ (Fin m)` (both exact and perturbed), the
Kaczmarz–Tanabe residual sequence `r_k = b - A y_k` satisfies the squared-norm step identity
`‖r_{k+1}‖² = ‖r_k‖² - ⟪(I - Lᵀ L) r_k, r_k⟫`, where `L = kaczmarzResidMatrix A`. -/
theorem norm_kaczmarzTanabeResidual_succ_sq (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (y₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ‖(kaczmarzTanabeResidual A) b y₀ (k + 1)‖ ^ 2 =
      ‖(kaczmarzTanabeResidual A) b y₀ k‖ ^ 2 -
        ⟪(1 - (kaczmarzResidMatrix A)ᵀ * (kaczmarzResidMatrix A)).toEuclideanLin
          ((kaczmarzTanabeResidual A) b y₀ k), (kaczmarzTanabeResidual A) b y₀ k⟫_ℝ := by
  rw [kaczmarzTanabeResidual_succ,
    norm_apply_sq_eq_sub_inner_one_sub_transpose_mul_self (kaczmarzResidMatrix A)]

/-- If `‖kaczmarzResidMatrix A‖ ≤ 1`, then the squared Euclidean norm of the Kaczmarz–Tanabe
residual sequence `r_k = b - A y_k` is monotonically nonincreasing for every right-hand side `b`. -/
theorem norm_kaczmarzTanabeResidual_succ_sq_le {A : Matrix (Fin m) (Fin n) ℝ}
    (hL : ‖(kaczmarzResidMatrix A)‖ ≤ 1) (b : EuclideanSpace ℝ (Fin m))
    (y₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ‖(kaczmarzTanabeResidual A) b y₀ (k + 1)‖ ^ 2 ≤ ‖(kaczmarzTanabeResidual A) b y₀ k‖ ^ 2 := by
  rw [kaczmarzTanabeResidual_succ]
  have hle : ‖(kaczmarzResidMatrix A).toEuclideanLin ((kaczmarzTanabeResidual A) b y₀ k)‖ ≤
      ‖(kaczmarzTanabeResidual A) b y₀ k‖ :=
    (norm_toEuclideanLin_le (kaczmarzResidMatrix A) _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hL)
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

/-- For an additive right-hand-side perturbation `b + δb`, the perturbed Kaczmarz–Tanabe residual
`r_k^δ = (b + δb) - A y_k^δ` satisfies `‖r_{k+1}^δ‖² = ‖r_k^δ‖² - ⟪(I - Lᵀ L) r_k^δ, r_k^δ⟫`. -/
theorem norm_kaczmarzTanabeResidual_succ_sq_perturbed (A : Matrix (Fin m) (Fin n) ℝ)
    (b δb : EuclideanSpace ℝ (Fin m)) (y₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ‖(kaczmarzTanabeResidual A) (b + δb) y₀ (k + 1)‖ ^ 2 =
      ‖(kaczmarzTanabeResidual A) (b + δb) y₀ k‖ ^ 2 -
        ⟪(1 - (kaczmarzResidMatrix A)ᵀ * (kaczmarzResidMatrix A)).toEuclideanLin
          ((kaczmarzTanabeResidual A) (b + δb) y₀ k),
          (kaczmarzTanabeResidual A) (b + δb) y₀ k⟫_ℝ :=
  (norm_kaczmarzTanabeResidual_succ_sq A) (b + δb) y₀ k

/-- For an additive right-hand-side perturbation `b + δb`, if `‖kaczmarzResidMatrix A‖ ≤ 1`, then
`‖r_{k+1}^δ‖² ≤ ‖r_k^δ‖²`. -/
theorem norm_kaczmarzTanabeResidual_succ_sq_le_perturbed {A : Matrix (Fin m) (Fin n) ℝ}
    (hL : ‖(kaczmarzResidMatrix A)‖ ≤ 1) (b δb : EuclideanSpace ℝ (Fin m))
    (y₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ‖(kaczmarzTanabeResidual A) (b + δb) y₀ (k + 1)‖ ^ 2 ≤
      ‖(kaczmarzTanabeResidual A) (b + δb) y₀ k‖ ^ 2 :=
  norm_kaczmarzTanabeResidual_succ_sq_le hL (b + δb) y₀ k

/-! ### Singular values of `Q` and contraction/fluctuation factors -/

/-- Every singular value of the full-cycle Kaczmarz matrix `Q` is at most `1`. -/
theorem singularValues_kaczmarzIterMatrix_le_one (A : Matrix (Fin m) (Fin n) ℝ) (i : ℕ) :
    (kaczmarzIterMatrix A).toEuclideanLin.singularValues i ≤ 1 :=
  LinearMap.singularValues_le_of_norm_apply_le zero_le_one
    (fun x ↦ by simpa only [one_mul] using (norm_kaczmarzIterMatrix_toEuclideanLin_le A) x) i

/-- Full singular-value contraction factor
`K(A) = 1 - min ({1} ∪ {1 - σ_i(Q)² | i : Fin n})` of the Kaczmarz–Tanabe iteration matrix `Q`. -/
noncomputable def kaczmarzRateFactor (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  1 - (insert (1 : ℝ) ((Finset.univ : Finset (Fin n)).image
    fun i : Fin n ↦ 1 - (kaczmarzIterMatrix A).toEuclideanLin.singularValues i ^ 2)).min'
    (Finset.insert_nonempty _ _)

/-- Definitional unfolding of `kaczmarzRateFactor`. -/
theorem kaczmarzRateFactor_def (A : Matrix (Fin m) (Fin n) ℝ) :
    (kaczmarzRateFactor A) =
      1 - (insert (1 : ℝ) ((Finset.univ : Finset (Fin n)).image
        fun i : Fin n ↦ 1 - (kaczmarzIterMatrix A).toEuclideanLin.singularValues i ^ 2)).min'
        (Finset.insert_nonempty _ _) := by rfl

/-- Strict sub-unit singular-value contraction factor
`K̄(A) = 1 - min ({1} ∪ {1 - σ_i(Q)² | i : Fin n, σ_i(Q) < 1})` on `(ker A)ᗮ`. -/
noncomputable def kaczmarzStrictRateFactor (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  1 - (insert (1 : ℝ) (((Finset.univ : Finset (Fin n)).filter
    fun i : Fin n ↦ (kaczmarzIterMatrix A).toEuclideanLin.singularValues i < 1).image
    fun i : Fin n ↦ 1 - (kaczmarzIterMatrix A).toEuclideanLin.singularValues i ^ 2)).min'
    (Finset.insert_nonempty _ _)

/-- Definitional unfolding of `kaczmarzStrictRateFactor`. -/
theorem kaczmarzStrictRateFactor_def (A : Matrix (Fin m) (Fin n) ℝ) :
    (kaczmarzStrictRateFactor A) =
      1 - (insert (1 : ℝ) (((Finset.univ : Finset (Fin n)).filter
        fun i : Fin n ↦ (kaczmarzIterMatrix A).toEuclideanLin.singularValues i < 1).image
        fun i : Fin n ↦ 1 - (kaczmarzIterMatrix A).toEuclideanLin.singularValues i ^ 2)).min'
        (Finset.insert_nonempty _ _) := by rfl

/-- Fluctuation amplification factor
`max ({1} ∪ {(1 - σ_i(Q)²)⁻¹ | i : Fin n, σ_i(Q) < 1})` governing noise amplification in the
perturbed Kaczmarz–Tanabe iteration. -/
noncomputable def kaczmarzFluctuationFactor (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  (insert (1 : ℝ) (((Finset.univ : Finset (Fin n)).filter
    fun i : Fin n ↦ (kaczmarzIterMatrix A).toEuclideanLin.singularValues i < 1).image
    fun i : Fin n ↦ (1 - (kaczmarzIterMatrix A).toEuclideanLin.singularValues i ^ 2)⁻¹)).max'
    (Finset.insert_nonempty _ _)

/-- Definitional unfolding of `kaczmarzFluctuationFactor`. -/
theorem kaczmarzFluctuationFactor_def (A : Matrix (Fin m) (Fin n) ℝ) :
    (kaczmarzFluctuationFactor A) =
      (insert (1 : ℝ) (((Finset.univ : Finset (Fin n)).filter
        fun i : Fin n ↦ (kaczmarzIterMatrix A).toEuclideanLin.singularValues i < 1).image
        fun i : Fin n ↦ (1 - (kaczmarzIterMatrix A).toEuclideanLin.singularValues i ^ 2)⁻¹)).max'
        (Finset.insert_nonempty _ _) := by rfl

/-! ### Algebraic properties of `kaczmarzRateFactor`, `kaczmarzStrictRateFactor`, and
`kaczmarzFluctuationFactor` -/

private lemma sq_singularValues_kaczmarzIterMatrix_le_one (A : Matrix (Fin m) (Fin n) ℝ) (i : ℕ) :
    (kaczmarzIterMatrix A).toEuclideanLin.singularValues i ^ 2 ≤ 1 := by
  have h0 := (kaczmarzIterMatrix A).toEuclideanLin.singularValues_nonneg i
  have h1 := (singularValues_kaczmarzIterMatrix_le_one A) i
  nlinarith

private lemma sq_singularValues_kaczmarzIterMatrix_lt_one_of_lt_one
    {A : Matrix (Fin m) (Fin n) ℝ} {i : ℕ}
    (hi : (kaczmarzIterMatrix A).toEuclideanLin.singularValues i < 1) :
    (kaczmarzIterMatrix A).toEuclideanLin.singularValues i ^ 2 < 1 := by
  have h0 := (kaczmarzIterMatrix A).toEuclideanLin.singularValues_nonneg i
  nlinarith

/-- For every `i : Fin n`, `σ_i(Q)² ≤ kaczmarzRateFactor A`. -/
theorem sq_singularValues_le_kaczmarzRateFactor (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin n) :
    (kaczmarzIterMatrix A).toEuclideanLin.singularValues i ^ 2 ≤ (kaczmarzRateFactor A) := by
  rw [kaczmarzRateFactor_def]
  have hmem : 1 - (kaczmarzIterMatrix A).toEuclideanLin.singularValues i ^ 2 ∈
      insert (1 : ℝ) ((Finset.univ : Finset (Fin n)).image
        fun j : Fin n ↦ 1 - (kaczmarzIterMatrix A).toEuclideanLin.singularValues j ^ 2) :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hle := Finset.min'_le _ _ hmem
  linarith

/-- For every `i : Fin n` with `σ_i(Q) < 1`, `σ_i(Q)² ≤ kaczmarzStrictRateFactor A`. -/
theorem sq_singularValues_le_kaczmarzStrictRateFactor {A : Matrix (Fin m) (Fin n) ℝ} {i : Fin n}
    (hi : (kaczmarzIterMatrix A).toEuclideanLin.singularValues i < 1) :
    (kaczmarzIterMatrix A).toEuclideanLin.singularValues i ^ 2 ≤ (kaczmarzStrictRateFactor A) := by
  rw [kaczmarzStrictRateFactor_def]
  have hmem : 1 - (kaczmarzIterMatrix A).toEuclideanLin.singularValues i ^ 2 ∈
      insert (1 : ℝ) (((Finset.univ : Finset (Fin n)).filter
        fun j : Fin n ↦ (kaczmarzIterMatrix A).toEuclideanLin.singularValues j < 1).image
        fun j : Fin n ↦ 1 - (kaczmarzIterMatrix A).toEuclideanLin.singularValues j ^ 2) :=
    Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩))
  have hle := Finset.min'_le _ _ hmem
  linarith

/-- The full contraction factor `kaczmarzRateFactor A` is nonnegative. -/
theorem kaczmarzRateFactor_nonneg (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ (kaczmarzRateFactor A) := by
  rw [kaczmarzRateFactor_def]
  have hle : (insert (1 : ℝ) ((Finset.univ : Finset (Fin n)).image
      fun i : Fin n ↦ 1 - (kaczmarzIterMatrix A).toEuclideanLin.singularValues i ^ 2)).min'
      (Finset.insert_nonempty _ _) ≤ 1 :=
    Finset.min'_le _ 1 (Finset.mem_insert_self _ _)
  linarith

/-- The full contraction factor `kaczmarzRateFactor A` is at most `1`. -/
theorem kaczmarzRateFactor_le_one (A : Matrix (Fin m) (Fin n) ℝ) :
    (kaczmarzRateFactor A) ≤ 1 := by
  rw [kaczmarzRateFactor_def]
  have hnn : 0 ≤ (insert (1 : ℝ) ((Finset.univ : Finset (Fin n)).image
      fun i : Fin n ↦ 1 - (kaczmarzIterMatrix A).toEuclideanLin.singularValues i ^ 2)).min'
      (Finset.insert_nonempty _ _) := by
    refine Finset.le_min' _ _ _ fun y hy ↦ ?_
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact zero_le_one
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      linarith [(sq_singularValues_kaczmarzIterMatrix_le_one A) i]
  linarith

/-- The strict contraction factor `kaczmarzStrictRateFactor A` is nonnegative. -/
theorem kaczmarzStrictRateFactor_nonneg (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ (kaczmarzStrictRateFactor A) := by
  rw [kaczmarzStrictRateFactor_def]
  have hle : (insert (1 : ℝ) (((Finset.univ : Finset (Fin n)).filter
      fun i : Fin n ↦ (kaczmarzIterMatrix A).toEuclideanLin.singularValues i < 1).image
      fun i : Fin n ↦ 1 - (kaczmarzIterMatrix A).toEuclideanLin.singularValues i ^ 2)).min'
      (Finset.insert_nonempty _ _) ≤ 1 :=
    Finset.min'_le _ 1 (Finset.mem_insert_self _ _)
  linarith

/-- The strict contraction factor `kaczmarzStrictRateFactor A` is strictly less than `1` for every
matrix `A`. -/
theorem kaczmarzStrictRateFactor_lt_one (A : Matrix (Fin m) (Fin n) ℝ) :
    (kaczmarzStrictRateFactor A) < 1 := by
  rw [kaczmarzStrictRateFactor_def]
  have hpos : 0 < (insert (1 : ℝ) (((Finset.univ : Finset (Fin n)).filter
      fun i : Fin n ↦ (kaczmarzIterMatrix A).toEuclideanLin.singularValues i < 1).image
      fun i : Fin n ↦ 1 - (kaczmarzIterMatrix A).toEuclideanLin.singularValues i ^ 2)).min'
      (Finset.insert_nonempty _ _) := by
    refine (Finset.lt_min'_iff _ _).mpr fun y hy ↦ ?_
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact zero_lt_one
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      have hi' := (Finset.mem_filter.mp hi).2
      linarith [sq_singularValues_kaczmarzIterMatrix_lt_one_of_lt_one hi']
  linarith

/-- The strict contraction factor is bounded above by the full contraction factor:
`kaczmarzStrictRateFactor A ≤ kaczmarzRateFactor A`. -/
theorem kaczmarzStrictRateFactor_le_kaczmarzRateFactor (A : Matrix (Fin m) (Fin n) ℝ) :
    (kaczmarzStrictRateFactor A) ≤ (kaczmarzRateFactor A) := by
  rw [kaczmarzStrictRateFactor_def, kaczmarzRateFactor_def]
  have hsub : insert (1 : ℝ) (((Finset.univ : Finset (Fin n)).filter
      fun i : Fin n ↦ (kaczmarzIterMatrix A).toEuclideanLin.singularValues i < 1).image
      fun i : Fin n ↦ 1 - (kaczmarzIterMatrix A).toEuclideanLin.singularValues i ^ 2) ⊆
      insert (1 : ℝ) ((Finset.univ : Finset (Fin n)).image
      fun i : Fin n ↦ 1 - (kaczmarzIterMatrix A).toEuclideanLin.singularValues i ^ 2) :=
    Finset.insert_subset_insert _
      (Finset.image_subset_image (Finset.filter_subset _ _))
  have hmin : (insert (1 : ℝ) ((Finset.univ : Finset (Fin n)).image
      fun i : Fin n ↦ 1 - (kaczmarzIterMatrix A).toEuclideanLin.singularValues i ^ 2)).min'
      (Finset.insert_nonempty _ _) ≤
      (insert (1 : ℝ) (((Finset.univ : Finset (Fin n)).filter
      fun i : Fin n ↦ (kaczmarzIterMatrix A).toEuclideanLin.singularValues i < 1).image
      fun i : Fin n ↦ 1 - (kaczmarzIterMatrix A).toEuclideanLin.singularValues i ^ 2)).min'
      (Finset.insert_nonempty _ _) :=
    Finset.min'_subset _ hsub
  linarith

/-- When `A` has full column rank (`A.rank = n`), every singular value of `Q` is strictly less than
`1`, so `kaczmarzStrictRateFactor A = kaczmarzRateFactor A`. -/
theorem kaczmarzStrictRateFactor_eq_of_rank_eq {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.rank = n) :
    (kaczmarzStrictRateFactor A) = (kaczmarzRateFactor A) := by
  have hker : LinearMap.ker A.toEuclideanLin = ⊥ := by
    have hdim := LinearMap.finrank_range_add_finrank_ker A.toEuclideanLin
    rw [← rank_eq_finrank_range_toEuclideanLin, finrank_euclideanSpace_fin, hA] at hdim
    exact Submodule.finrank_eq_zero.mp (by omega)
  have hlt : ∀ i : Fin n, (kaczmarzIterMatrix A).toEuclideanLin.singularValues i < 1 := by
    intro i
    refine lt_of_le_of_ne ((singularValues_kaczmarzIterMatrix_le_one A) i) ?_
    intro heq
    let i' : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
      Fin.cast finrank_euclideanSpace_fin.symm i
    let v := (kaczmarzIterMatrix A).toEuclideanLin.rightSingularBasis i'
    have hv1 : ‖v‖ = 1 := (kaczmarzIterMatrix A).toEuclideanLin.rightSingularBasis.norm_eq_one i'
    have hQv : ‖(kaczmarzIterMatrix A).toEuclideanLin v‖ = 1 := by
      rw [(kaczmarzIterMatrix A).toEuclideanLin.norm_apply_rightSingularBasis i']
      simpa [i'] using heq
    have hv_ker : v ∈ LinearMap.ker A.toEuclideanLin :=
      (norm_kaczmarzIterMatrix_toEuclideanLin_eq_iff A v).mp (hQv.trans hv1.symm)
    rw [hker, Submodule.mem_bot] at hv_ker
    simp [hv_ker] at hv1
  have hfilt : ((Finset.univ : Finset (Fin n)).filter
      fun i : Fin n ↦ (kaczmarzIterMatrix A).toEuclideanLin.singularValues i < 1) = Finset.univ :=
    Finset.filter_eq_self.mpr fun i _ ↦ hlt i
  rw [kaczmarzStrictRateFactor_def, kaczmarzRateFactor_def, hfilt]

/-- Exact algebraic identity `kaczmarzFluctuationFactor A = (1 - kaczmarzStrictRateFactor A)⁻¹`
holding unconditionally for every matrix `A`. -/
theorem kaczmarzFluctuationFactor_eq_inv_one_sub_strictRateFactor (A : Matrix (Fin m) (Fin n) ℝ) :
    (kaczmarzFluctuationFactor A) = (1 - (kaczmarzStrictRateFactor A))⁻¹ := by
  rw [kaczmarzFluctuationFactor_def, kaczmarzStrictRateFactor_def, sub_sub_cancel]
  set F := (Finset.univ : Finset (Fin n)).filter
    fun i : Fin n ↦ (kaczmarzIterMatrix A).toEuclideanLin.singularValues i < 1
  set S := insert (1 : ℝ) (F.image fun i : Fin n ↦
    1 - (kaczmarzIterMatrix A).toEuclideanLin.singularValues i ^ 2)
  set T := insert (1 : ℝ) (F.image fun i : Fin n ↦
    (1 - (kaczmarzIterMatrix A).toEuclideanLin.singularValues i ^ 2)⁻¹)
  have hS_pos : ∀ s ∈ S, 0 < s := by
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact zero_lt_one
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs
      linarith [sq_singularValues_kaczmarzIterMatrix_lt_one_of_lt_one (Finset.mem_filter.mp hi).2]
  have hmin_mem : S.min' (Finset.insert_nonempty _ _) ∈ S := Finset.min'_mem S _
  have hmin_pos : 0 < S.min' (Finset.insert_nonempty _ _) := hS_pos _ hmin_mem
  refine le_antisymm ?_ ?_
  · refine Finset.max'_le T _ _ fun t ht ↦ ?_
    rcases Finset.mem_insert.mp ht with rfl | ht
    · have hle1 : S.min' (Finset.insert_nonempty _ _) ≤ 1 :=
        Finset.min'_le S 1 (Finset.mem_insert_self _ _)
      simpa using inv_anti₀ hmin_pos hle1
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
      have hmem : 1 - (kaczmarzIterMatrix A).toEuclideanLin.singularValues i ^ 2 ∈ S :=
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi)
      exact inv_anti₀ hmin_pos (Finset.min'_le S _ hmem)
  · rcases Finset.mem_insert.mp hmin_mem with h1 | hmem
    · rw [h1, inv_one]
      exact Finset.le_max' T 1 (Finset.mem_insert_self _ _)
    · obtain ⟨i, hi, h1⟩ := Finset.mem_image.mp hmem
      rw [← h1]
      exact Finset.le_max' T _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi))

/-- The fluctuation factor `kaczmarzFluctuationFactor A` is always at least `1`. -/
theorem one_le_kaczmarzFluctuationFactor (A : Matrix (Fin m) (Fin n) ℝ) :
    1 ≤ (kaczmarzFluctuationFactor A) := by
  rw [kaczmarzFluctuationFactor_def]
  exact Finset.le_max' _ 1 (Finset.mem_insert_self _ _)

/-- Full contraction factor equals the squared Euclidean operator norm `‖Q‖ ^ 2`. -/
theorem kaczmarzRateFactor_eq_l2_opNorm_sq (A : Matrix (Fin m) (Fin n) ℝ) :
    (kaczmarzRateFactor A) = ‖(kaczmarzIterMatrix A)‖ ^ 2 := by
  by_cases hn : Nonempty (Fin n)
  · refine le_antisymm ?_ ?_
    · rw [kaczmarzRateFactor_def]
      have hmin_mem := Finset.min'_mem (insert (1 : ℝ) ((Finset.univ : Finset (Fin n)).image
        fun i : Fin n ↦ 1 - (kaczmarzIterMatrix A).toEuclideanLin.singularValues i ^ 2))
        (Finset.insert_nonempty _ _)
      rcases Finset.mem_insert.mp hmin_mem with h1 | hmem
      · rw [h1, sub_self]
        positivity
      · obtain ⟨i, _, h1⟩ := Finset.mem_image.mp hmem
        rw [← h1, sub_sub_cancel]
        let i' : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
          Fin.cast finrank_euclideanSpace_fin.symm i
        let v := (kaczmarzIterMatrix A).toEuclideanLin.rightSingularBasis i'
        have hv1 : ‖v‖ = 1 :=
          (kaczmarzIterMatrix A).toEuclideanLin.rightSingularBasis.norm_eq_one i'
        have hQv : ‖(kaczmarzIterMatrix A).toEuclideanLin v‖ =
            (kaczmarzIterMatrix A).toEuclideanLin.singularValues i := by
          simp [i', v]
        have hle : (kaczmarzIterMatrix A).toEuclideanLin.singularValues i ≤
            ‖(kaczmarzIterMatrix A)‖ := by
          simpa [hQv, hv1] using norm_toEuclideanLin_le (kaczmarzIterMatrix A) v
        exact pow_le_pow_left₀ ((kaczmarzIterMatrix A).toEuclideanLin.singularValues_nonneg i) hle 2
    · obtain ⟨v, hv1, _, hQv⟩ :=
        exists_unit_eigenvector_conjTranspose_mul_self (kaczmarzIterMatrix A)
      have hn_pos : 0 < n := by
        simpa only [Fintype.card_fin] using Fintype.card_pos (α := Fin n)
      let i0 : Fin n := ⟨0, hn_pos⟩
      let T := (kaczmarzIterMatrix A).toEuclideanLin
      let w := T.rightSingularBasis
      have hQv_sq : ‖T v‖ ^ 2 ≤ T.singularValues i0 ^ 2 * ‖v‖ ^ 2 := by
        have hinner : ‖T v‖ ^ 2 = RCLike.re ⟪(LinearMap.adjoint T ∘ₗ T) v, v⟫_ℝ := by
          simp only [LinearMap.comp_apply, LinearMap.adjoint_inner_left,
            real_inner_self_eq_norm_sq, RCLike.re_to_real]
        rw [hinner, LinearMap.re_inner_apply_self_eq_sum_of_eigenbasis _ w
          T.adjoint_comp_self_rightSingularBasis v]
        have hnorm_sum : T.singularValues i0 ^ 2 * ‖v‖ ^ 2 =
            ∑ j, T.singularValues i0 ^ 2 * ‖w.repr v j‖ ^ 2 := by
          rw [← Finset.mul_sum]
          congr 1
          simp_rw [w.repr_apply_apply]
          exact (w.sum_sq_norm_inner_right v).symm
        rw [hnorm_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        exact mul_le_mul_of_nonneg_right (T.sq_singularValues_antitone (Nat.zero_le j.1))
          (sq_nonneg _)
      rw [show T v = (kaczmarzIterMatrix A).toEuclideanLin v from rfl, hQv, hv1, one_pow,
        mul_one] at hQv_sq
      exact hQv_sq.trans ((sq_singularValues_le_kaczmarzRateFactor A) i0)
  · have : IsEmpty (Fin n) := not_nonempty_iff.mp hn
    have hzero : (kaczmarzIterMatrix A) = 0 := Subsingleton.elim _ _
    simp [kaczmarzRateFactor_def, hzero]

/-! ### Spectral lower bounds and pseudoinverse norm of `(1 - Qᵀ Q)^{1/2}` -/

/-- The positive-semidefinite square root `CFC.sqrt (1 - Qᵀ Q)` is symmetric. -/
theorem isSymm_sqrt_one_sub_kaczmarzIterMatrix_transpose_mul_self
    (A : Matrix (Fin m) (Fin n) ℝ) :
    (CFC.sqrt (1 - (kaczmarzIterMatrix A)ᵀ * (kaczmarzIterMatrix A))).IsSymm := by
  rw [IsSymm, ← conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.nonneg_iff_posSemidef.mp
    (CFC.sqrt_nonneg (1 - (kaczmarzIterMatrix A)ᵀ * (kaczmarzIterMatrix A)))).isHermitian.eq

/-- The positive-semidefinite square root `CFC.sqrt (1 - Qᵀ Q)` is positive semidefinite. -/
theorem posSemidef_sqrt_one_sub_kaczmarzIterMatrix_transpose_mul_self
    (A : Matrix (Fin m) (Fin n) ℝ) :
    (CFC.sqrt (1 - (kaczmarzIterMatrix A)ᵀ * (kaczmarzIterMatrix A))).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp
    (CFC.sqrt_nonneg (1 - (kaczmarzIterMatrix A)ᵀ * (kaczmarzIterMatrix A)))

/-- Squared-norm identity `‖(1 - Qᵀ Q)^{1/2} x‖² = ⟪(1 - Qᵀ Q) x, x⟫ = ‖x‖² - ‖Q x‖²`. -/
theorem norm_sqrt_one_sub_kaczmarzIterMatrix_transpose_mul_self_sq
    (A : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖(CFC.sqrt (1 - (kaczmarzIterMatrix A)ᵀ * (kaczmarzIterMatrix A))).toEuclideanLin x‖ ^ 2 =
      ⟪(1 - (kaczmarzIterMatrix A)ᵀ * (kaczmarzIterMatrix A)).toEuclideanLin x, x⟫_ℝ := by
  let B := 1 - (kaczmarzIterMatrix A)ᵀ * (kaczmarzIterMatrix A)
  have hB : B.PosSemidef := (posSemidef_one_sub_kaczmarzIterMatrix_transpose_mul_self A)
  have hsq : CFC.sqrt B * CFC.sqrt B = B := CFC.sqrt_mul_sqrt_self B hB.nonneg
  have hsymm : (CFC.sqrt B)ᵀ = CFC.sqrt B :=
    ((isSymm_sqrt_one_sub_kaczmarzIterMatrix_transpose_mul_self A)).eq
  calc ‖(CFC.sqrt B).toEuclideanLin x‖ ^ 2
      = ⟪(CFC.sqrt B).toEuclideanLin x, (CFC.sqrt B).toEuclideanLin x⟫_ℝ :=
        (real_inner_self_eq_norm_sq _).symm
    _ = ⟪x, (CFC.sqrt B)ᵀ.toEuclideanLin ((CFC.sqrt B).toEuclideanLin x)⟫_ℝ :=
        inner_transpose_right _ _ _
    _ = ⟪x, B.toEuclideanLin x⟫_ℝ := by rw [hsymm, ← toEuclideanLin_mul_apply, hsq]
    _ = ⟪B.toEuclideanLin x, x⟫_ℝ := real_inner_comm _ _

/-- On `(LinearMap.ker A.toEuclideanLin)ᗮ`, the full-cycle Kaczmarz matrix `Q` satisfies the
strict squared-norm contraction `‖Q x‖² ≤ kaczmarzStrictRateFactor A * ‖x‖²`. -/
theorem norm_kaczmarzIterMatrix_sq_le_strictRateFactor_mul
    (A : Matrix (Fin m) (Fin n) ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ (LinearMap.ker A.toEuclideanLin)ᗮ) :
    ‖(kaczmarzIterMatrix A).toEuclideanLin x‖ ^ 2 ≤ (kaczmarzStrictRateFactor A) * ‖x‖ ^ 2 := by
  let T := (kaczmarzIterMatrix A).toEuclideanLin
  let w := T.rightSingularBasis
  have hinner : ‖T x‖ ^ 2 = RCLike.re ⟪(LinearMap.adjoint T ∘ₗ T) x, x⟫_ℝ := by
    simp only [LinearMap.comp_apply, LinearMap.adjoint_inner_left,
      real_inner_self_eq_norm_sq, RCLike.re_to_real]
  rw [show ‖(kaczmarzIterMatrix A).toEuclideanLin x‖ ^ 2 = ‖T x‖ ^ 2 from rfl, hinner,
    LinearMap.re_inner_apply_self_eq_sum_of_eigenbasis _ w T.adjoint_comp_self_rightSingularBasis x]
  have hnorm_sum : (kaczmarzStrictRateFactor A) * ‖x‖ ^ 2 =
      ∑ j, (kaczmarzStrictRateFactor A) * ‖w.repr x j‖ ^ 2 := by
    rw [← Finset.mul_sum]
    congr 1
    simp_rw [w.repr_apply_apply]
    exact (w.sum_sq_norm_inner_right x).symm
  rw [hnorm_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  let j_fin : Fin n := Fin.cast finrank_euclideanSpace_fin j
  have hj_val : (j : ℕ) = (j_fin : ℕ) := rfl
  rcases lt_or_eq_of_le ((singularValues_kaczmarzIterMatrix_le_one A) j) with hlt | heq
  · have hlt' : T.singularValues j_fin < 1 := by simpa [T, ← hj_val] using hlt
    have hle := sq_singularValues_le_kaczmarzStrictRateFactor hlt'
    exact mul_le_mul_of_nonneg_right (by simpa [T, ← hj_val] using hle) (sq_nonneg _)
  · have hw_ker : w j ∈ LinearMap.ker A.toEuclideanLin := by
      rw [← norm_kaczmarzIterMatrix_toEuclideanLin_eq_iff]
      have h1 : ‖T (w j)‖ = 1 := by rw [T.norm_apply_rightSingularBasis j]; exact heq
      have h2 : ‖w j‖ = 1 := w.norm_eq_one j
      exact h1.trans h2.symm
    have hrepr0 : w.repr x j = 0 := by
      rw [w.repr_apply_apply]
      exact (Submodule.mem_orthogonal _ _).mp hx (w j) hw_ker
    simp [hrepr0]

/-- Spectral lower bound on `(LinearMap.ker A.toEuclideanLin)ᗮ`:
`‖(1 - Qᵀ Q)^{1/2} x‖² ≥ (1 - kaczmarzStrictRateFactor A) * ‖x‖²`. -/
theorem le_norm_sqrt_one_sub_kaczmarzIterMatrix_transpose_mul_self_sq
    (A : Matrix (Fin m) (Fin n) ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ (LinearMap.ker A.toEuclideanLin)ᗮ) :
    (1 - (kaczmarzStrictRateFactor A)) * ‖x‖ ^ 2 ≤
      ‖(CFC.sqrt (1 - (kaczmarzIterMatrix A)ᵀ * (kaczmarzIterMatrix A))).toEuclideanLin x‖ ^ 2 := by
  have h1 := (norm_sqrt_one_sub_kaczmarzIterMatrix_transpose_mul_self_sq A) x
  have h2 := norm_apply_sq_eq_sub_inner_one_sub_transpose_mul_self (kaczmarzIterMatrix A) x
  have h3 := (norm_kaczmarzIterMatrix_sq_le_strictRateFactor_mul A) hx
  linarith

/-- The singular values of `(1 - Qᵀ Q)^{1/2}` in reverse order equal `√(1 - σ_{n-1-i}(Q)²)`
for every `i : Fin n`. -/
theorem singularValues_sqrt_one_sub_kaczmarzIterMatrix_transpose_mul_self
    (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin n) :
    (CFC.sqrt (1 - (kaczmarzIterMatrix A)ᵀ *
        (kaczmarzIterMatrix A))).toEuclideanLin.singularValues i =
      Real.sqrt (1 - (kaczmarzIterMatrix A).toEuclideanLin.singularValues i.rev ^ 2) := by
  let Q := (kaczmarzIterMatrix A)
  let B := 1 - Qᵀ * Q
  let S := CFC.sqrt B
  have hB : B.PosSemidef := (posSemidef_one_sub_kaczmarzIterMatrix_transpose_mul_self A)
  have hsq : S * S = B := CFC.sqrt_mul_sqrt_self B hB.nonneg
  have hS_symm : Sᵀ = S := ((isSymm_sqrt_one_sub_kaczmarzIterMatrix_transpose_mul_self A)).eq
  let T := Q.toEuclideanLin
  let w : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    T.rightSingularBasis.reindex ((finCongr finrank_euclideanSpace_fin).trans Fin.revPerm)
  let μ : Fin n → ℝ := fun k ↦ 1 - T.singularValues k.rev ^ 2
  have hμ_nn : ∀ k : Fin n, 0 ≤ μ k := fun k ↦ by
    dsimp only [μ]
    linarith [(sq_singularValues_kaczmarzIterMatrix_le_one A) k.rev]
  have hμ_anti : Antitone μ := by
    intro k₁ k₂ hk
    dsimp only [μ]
    have hrev : (k₂.rev : ℕ) ≤ (k₁.rev : ℕ) := Fin.rev_anti hk
    linarith [T.sq_singularValues_antitone hrev]
  have heig : ∀ k : Fin n,
      (LinearMap.adjoint S.toEuclideanLin ∘ₗ S.toEuclideanLin) (w k) = (μ k : ℝ) • w k := by
    intro k
    have hadj : LinearMap.adjoint S.toEuclideanLin = S.toEuclideanLin := by
      rw [← toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial, hS_symm]
    rw [LinearMap.comp_apply, hadj, ← toEuclideanLin_mul_apply, hsq]
    have hB_apply : B.toEuclideanLin (w k) = w k - (LinearMap.adjoint T ∘ₗ T) (w k) := by
      dsimp only [B, T]
      rw [toEuclideanLin_sub_matrix_apply, toEuclideanLin_one_apply, toEuclideanLin_mul_apply,
        LinearMap.comp_apply, ← toEuclideanLin_conjTranspose_eq_adjoint,
        conjTranspose_eq_transpose_of_trivial]
    rw [hB_apply]
    let k' : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
      Fin.cast finrank_euclideanSpace_fin.symm k.rev
    have hwk : w k = T.rightSingularBasis k' := by
      simp [w, k']
    rw [hwk, T.adjoint_comp_self_rightSingularBasis k']
    have hval : (k' : ℕ) = (k.rev : ℕ) := rfl
    simp only [μ, hval, RCLike.ofReal_real_eq_id, id_eq]
    rw [sub_smul, one_smul]
  have hsq_sv := S.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
    w hμ_anti heig i
  have h1 : S.toEuclideanLin.singularValues i ^ 2 = (Real.sqrt (μ i)) ^ 2 := by
    rw [hsq_sv, Real.sq_sqrt (hμ_nn i)]
  exact (sq_eq_sq₀ (S.toEuclideanLin.singularValues_nonneg i) (Real.sqrt_nonneg _)).mp h1

private lemma pinv_isHermitian_eq_cfc_inv {p : ℕ} {B : Matrix (Fin p) (Fin p) ℝ}
    (hB : B.IsHermitian) :
    B.pinv = hB.cfc (·⁻¹) := by
  let U : Matrix (Fin p) (Fin p) ℝ := hB.eigenvectorUnitary
  have hU_mul : U * star U = 1 := Unitary.coe_mul_star_self hB.eigenvectorUnitary
  have hstar_mul : star U * U = 1 := Unitary.coe_star_mul_self hB.eigenvectorUnitary
  let d : Fin p → ℝ := hB.eigenvalues
  let dinv : Fin p → ℝ := fun i ↦ (d i)⁻¹
  have hB_eq : B = U * diagonal d * star U := by
    simpa [IsHermitian.cfc, U, d, Unitary.conjStarAlgAut_apply, Function.comp_def] using
      hB.spectral_theorem
  have hG_eq : hB.cfc (·⁻¹) = U * diagonal dinv * star U := by
    simp [IsHermitian.cfc, U, d, dinv, Unitary.conjStarAlgAut_apply, Function.comp_def]
  have hd_mul_dinv_mul_d : diagonal d * diagonal dinv * diagonal d = diagonal d := by
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1; ext i
    by_cases h0 : d i = 0
    · simp [dinv, h0]
    · simp [dinv, mul_inv_cancel₀ h0]
  have hdinv_mul_d_mul_dinv : diagonal dinv * diagonal d * diagonal dinv = diagonal dinv := by
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1; ext i
    by_cases h0 : d i = 0
    · simp [dinv, h0]
    · simp [dinv, inv_mul_cancel₀ h0]
  have hcomm_proj : ∀ f : Fin p → ℝ, (U * diagonal f * star U).IsHermitian := by
    intro f
    rw [IsHermitian, ← star_eq_conjTranspose, star_mul, star_mul, star_star,
      star_eq_conjTranspose (diagonal f), diagonal_conjTranspose, star_trivial, Matrix.mul_assoc]
  refine (eq_pinv_iff_isMoorePenroseInverse.mpr ?_).symm
  rw [isMoorePenroseInverse_iff, hG_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc B * (U * diagonal dinv * star U) * B
        = (U * diagonal d * star U) * (U * diagonal dinv * star U) *
            (U * diagonal d * star U) := by rw [← hB_eq]
      _ = U * (diagonal d * (star U * U) * diagonal dinv * (star U * U) * diagonal d) *
            star U := by simp only [Matrix.mul_assoc]
      _ = U * (diagonal d * diagonal dinv * diagonal d) * star U := by
            rw [hstar_mul, Matrix.mul_one, Matrix.mul_one]
      _ = B := by rw [hd_mul_dinv_mul_d, ← hB_eq]
  · calc (U * diagonal dinv * star U) * B * (U * diagonal dinv * star U)
        = (U * diagonal dinv * star U) * (U * diagonal d * star U) *
            (U * diagonal dinv * star U) := by rw [← hB_eq]
      _ = U * (diagonal dinv * (star U * U) * diagonal d * (star U * U) * diagonal dinv) *
            star U := by simp only [Matrix.mul_assoc]
      _ = U * (diagonal dinv * diagonal d * diagonal dinv) * star U := by
            rw [hstar_mul, Matrix.mul_one, Matrix.mul_one]
      _ = U * diagonal dinv * star U := by rw [hdinv_mul_d_mul_dinv]
  · have hprod : B * (U * diagonal dinv * star U) =
        U * diagonal (fun i ↦ d i * dinv i) * star U := by
      calc B * (U * diagonal dinv * star U)
          = (U * diagonal d * star U) * (U * diagonal dinv * star U) := by rw [← hB_eq]
        _ = U * (diagonal d * (star U * U) * diagonal dinv) * star U := by
              simp only [Matrix.mul_assoc]
        _ = U * diagonal (fun i ↦ d i * dinv i) * star U := by
              rw [hstar_mul, Matrix.mul_one, diagonal_mul_diagonal]
    rw [hprod]
    exact hcomm_proj _
  · have hprod : (U * diagonal dinv * star U) * B =
        U * diagonal (fun i ↦ dinv i * d i) * star U := by
      calc (U * diagonal dinv * star U) * B
          = (U * diagonal dinv * star U) * (U * diagonal d * star U) := by rw [← hB_eq]
        _ = U * (diagonal dinv * (star U * U) * diagonal d) * star U := by
              simp only [Matrix.mul_assoc]
        _ = U * diagonal (fun i ↦ dinv i * d i) * star U := by
              rw [hstar_mul, Matrix.mul_one, diagonal_mul_diagonal]
    rw [hprod]
    exact hcomm_proj _

/-- When `A ≠ 0`, the Moore–Penrose pseudoinverse of `(1 - Qᵀ Q)^{1/2}` satisfies the exact
spectral norm identity
`‖(CFC.sqrt (1 - (kaczmarzIterMatrix A)ᵀ * kaczmarzIterMatrix A)).pinv‖ ^ 2 =
kaczmarzFluctuationFactor A`. -/
theorem l2_opNorm_pinv_sqrt_one_sub_transpose_mul_self {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A ≠ 0) :
    ‖(CFC.sqrt (1 - (kaczmarzIterMatrix A)ᵀ * (kaczmarzIterMatrix A))).pinv‖ ^ 2 =
      (kaczmarzFluctuationFactor A) := by
  let S := CFC.sqrt (1 - (kaczmarzIterMatrix A)ᵀ * (kaczmarzIterMatrix A))
  have hS : S.PosSemidef := (posSemidef_sqrt_one_sub_kaczmarzIterMatrix_transpose_mul_self A)
  have hH : S.IsHermitian := hS.isHermitian
  have hSne : S ≠ 0 := by
    intro h0
    apply hA
    have hkerS : LinearMap.ker S.toEuclideanLin = ⊤ := by
      ext x
      simp [h0]
    have hkerA : LinearMap.ker A.toEuclideanLin = ⊤ := by
      rw [← (ker_sqrt_one_sub_kaczmarzIterMatrix_transpose_mul_self A)]
      exact hkerS
    have hlin0 : A.toEuclideanLin = 0 := LinearMap.ker_eq_top.mp hkerA
    exact toEuclideanLin.injective (by simpa using hlin0)
  have hn : Nonempty (Fin n) := by
    by_contra hn0
    have : IsEmpty (Fin n) := not_nonempty_iff.mp hn0
    exact hSne (Subsingleton.elim _ _)
  have hpinv : S.pinv = hH.cfc (·⁻¹) := pinv_isHermitian_eq_cfc_inv hH
  have hnorm_pinv : ‖S.pinv‖ = ‖fun i : Fin n ↦ (hH.eigenvalues i)⁻¹‖ := by
    rw [hpinv]
    simp only [IsHermitian.cfc, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
      CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal,
      Function.comp_def, RCLike.ofReal_real_eq_id, id_eq]
  -- Relate the multiset/set of eigenvalues `hH.eigenvalues` to `S.toEuclideanLin.singularValues`
  have hsym : S.toEuclideanLin.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hH
  have hpos_lin : S.toEuclideanLin.IsPositive := by
    refine ⟨hsym, fun x ↦ ?_⟩
    have hdot := (posSemidef_iff_dotProduct_mulVec.mp hS).2 x.ofLp
    simpa [PiLp.inner_apply, dotProduct, mulVec] using hdot
  have heig0_eq_sv : ∀ k : Fin (Fintype.card (Fin n)),
      hH.eigenvalues₀ k = S.toEuclideanLin.singularValues k := by
    intro k
    let k_fin : Fin n := Fin.cast (Fintype.card_fin n) k
    have hsq := S.toEuclideanLin.sq_singularValues_fin finrank_euclideanSpace k
    have h1 : S.toEuclideanLin.singularValues k ^ 2 = hH.eigenvalues₀ k ^ 2 := by
      rw [hsq]
      have hadj : LinearMap.adjoint S.toEuclideanLin = S.toEuclideanLin := hsym.adjoint_eq
      -- `S.toEuclideanLin` is positive, so eigenvalues of `S† S` are squares of eigenvalues of `S`
      let w := hsym.eigenvectorBasis finrank_euclideanSpace
      have hw_eig : ∀ j : Fin (Fintype.card (Fin n)),
          (LinearMap.adjoint S.toEuclideanLin ∘ₗ S.toEuclideanLin) (w j) =
            ((hH.eigenvalues₀ j ^ 2 : ℝ) : ℝ) • w j := by
        intro j
        rw [LinearMap.comp_apply, hadj]
        have hev : S.toEuclideanLin (w j) = (hH.eigenvalues₀ j : ℝ) • w j :=
          hsym.apply_eigenvectorBasis finrank_euclideanSpace j
        rw [hev, map_smul, hev, smul_smul, ← sq]
      have hanti_sq : Antitone (fun j ↦ hH.eigenvalues₀ j ^ 2) := fun j₁ j₂ hj ↦
        pow_le_pow_left₀ (hpos_lin.nonneg_eigenvalues finrank_euclideanSpace j₂)
          (hH.eigenvalues₀_antitone hj) 2
      rw [← hsq]
      exact S.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
        w hanti_sq hw_eig k
    exact ((sq_eq_sq₀ (S.toEuclideanLin.singularValues_nonneg k)
      (hpos_lin.nonneg_eigenvalues finrank_euclideanSpace k)).mp h1).symm
  -- Thus for every `i : Fin n`, `hH.eigenvalues i = √(1 - σ_{rev}(Q)^2)` for a bijection `e_bi`!
  let e_card : Fin (Fintype.card (Fin n)) ≃ Fin n := Fintype.equivOfCardEq (Fintype.card_fin _)
  let φ : Fin n ≃ Fin n :=
    (e_card.symm.trans (finCongr (Fintype.card_fin n))).trans Fin.revPerm
  have heig_formula : ∀ i : Fin n,
      hH.eigenvalues i =
        Real.sqrt (1 - (kaczmarzIterMatrix A).toEuclideanLin.singularValues (φ i) ^ 2) := by
    intro i
    change hH.eigenvalues₀ (e_card.symm i) = _
    rw [heig0_eq_sv (e_card.symm i)]
    let k_n : Fin n := finCongr (Fintype.card_fin n) (e_card.symm i)
    have hval : ((e_card.symm i : Fin (Fintype.card (Fin n))) : ℕ) = (k_n : ℕ) := rfl
    rw [hval, (singularValues_sqrt_one_sub_kaczmarzIterMatrix_transpose_mul_self A) k_n]
    rfl
  -- Now prove `‖S.pinv‖ ^ 2 = (kaczmarzFluctuationFactor A)` by `le_antisymm`!
  refine le_antisymm ?_ ?_
  · rw [hnorm_pinv]
    have hbound : ‖fun i : Fin n ↦ (hH.eigenvalues i)⁻¹‖ ≤
        Real.sqrt (kaczmarzFluctuationFactor A) := by
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦ ?_
      rw [heig_formula i]
      set σ := (kaczmarzIterMatrix A).toEuclideanLin.singularValues (φ i)
      rcases lt_or_eq_of_le ((singularValues_kaczmarzIterMatrix_le_one A) (φ i)) with hlt | heq
      · have hpos : 0 < 1 - σ ^ 2 := by
          linarith [sq_singularValues_kaczmarzIterMatrix_lt_one_of_lt_one hlt]
        rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), ← Real.sqrt_inv]
        refine Real.sqrt_le_sqrt ?_
        rw [kaczmarzFluctuationFactor_def]
        have hmem_filt : φ i ∈ (Finset.univ : Finset (Fin n)).filter
            (fun j : Fin n ↦ (kaczmarzIterMatrix A).toEuclideanLin.singularValues j < 1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ (φ i), hlt⟩
        exact Finset.le_max' _ _ (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem
            (fun j : Fin n ↦ (1 - (kaczmarzIterMatrix A).toEuclideanLin.singularValues j ^ 2)⁻¹)
            hmem_filt))
      · have hσ1 : σ = 1 := heq
        simp [hσ1]
    have hsq_le := pow_le_pow_left₀ (norm_nonneg _) hbound 2
    rwa [Real.sq_sqrt (zero_le_one.trans (one_le_kaczmarzFluctuationFactor A))] at hsq_le
  · -- Since `S ≠ 0`, `hH.eigenvalues ≠ 0`, so there exists `i₀` with `hH.eigenvalues i₀ ≠ 0`,
    -- meaning `σ_{φ i₀}(Q) < 1`!
    have heig_ne : hH.eigenvalues ≠ 0 := mt hH.eigenvalues_eq_zero_iff.mp hSne
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp heig_ne
    have hlt₀ : (kaczmarzIterMatrix A).toEuclideanLin.singularValues (φ i₀) < 1 := by
      refine lt_of_le_of_ne ((singularValues_kaczmarzIterMatrix_le_one A) (φ i₀)) ?_
      intro heq
      apply hi₀
      simp [heig_formula i₀, heq]
    rw [kaczmarzFluctuationFactor_def]
    refine Finset.max'_le _ _ _ fun y hy ↦ ?_
    rcases Finset.mem_insert.mp hy with rfl | hy
    · -- `1 ≤ ‖S.pinv‖ ^ 2`: take `i₀` where `σ_{φ i₀} < 1`, so `(1 - σ^2)⁻¹ ≥ 1`
      set σ₀ := (kaczmarzIterMatrix A).toEuclideanLin.singularValues (φ i₀)
      have hpos₀ : 0 < 1 - σ₀ ^ 2 := by
        linarith [sq_singularValues_kaczmarzIterMatrix_lt_one_of_lt_one hlt₀]
      have hle1 : 1 - σ₀ ^ 2 ≤ 1 := by
        linarith [sq_nonneg σ₀]
      have h1_le : 1 ≤ (Real.sqrt (1 - σ₀ ^ 2))⁻¹ := by
        have hsqrt_le : Real.sqrt (1 - σ₀ ^ 2) ≤ 1 := by simpa using Real.sqrt_le_sqrt hle1
        have hsqrt_pos : 0 < Real.sqrt (1 - σ₀ ^ 2) := Real.sqrt_pos.mpr hpos₀
        simpa using inv_anti₀ hsqrt_pos hsqrt_le
      have hle_norm : (Real.sqrt (1 - σ₀ ^ 2))⁻¹ ≤ ‖S.pinv‖ := by
        rw [hnorm_pinv]
        have h := norm_le_pi_norm (fun i : Fin n ↦ (hH.eigenvalues i)⁻¹) i₀
        rwa [heig_formula i₀, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))] at h
      have h1_le_norm : 1 ≤ ‖S.pinv‖ := h1_le.trans hle_norm
      nlinarith
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      have hj_lt : (kaczmarzIterMatrix A).toEuclideanLin.singularValues j < 1 :=
        (Finset.mem_filter.mp hj).2
      let i_j : Fin n := φ.symm j
      have hφ_ij : φ i_j = j := φ.apply_symm_apply j
      set σ_j := (kaczmarzIterMatrix A).toEuclideanLin.singularValues j
      have hpos_j : 0 < 1 - σ_j ^ 2 := by
        linarith [sq_singularValues_kaczmarzIterMatrix_lt_one_of_lt_one hj_lt]
      have hle_norm : (Real.sqrt (1 - σ_j ^ 2))⁻¹ ≤ ‖S.pinv‖ := by
        rw [hnorm_pinv]
        have h := norm_le_pi_norm (fun i : Fin n ↦ (hH.eigenvalues i)⁻¹) i_j
        rwa [heig_formula i_j, hφ_ij,
          Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))] at h
      have hsq_le := pow_le_pow_left₀ (by positivity) hle_norm 2
      rwa [inv_pow, Real.sq_sqrt hpos_j.le] at hsq_le

/-- Spectral lower bound via the Moore–Penrose pseudoinverse norm: for `A ≠ 0` and
`x ∈ (LinearMap.ker A.toEuclideanLin)ᗮ`, `‖((1 - Qᵀ Q)^{1/2})†‖⁻¹ * ‖x‖ ≤ ‖(1 - Qᵀ Q)^{1/2} x‖`. -/
theorem inv_opNorm_pinv_mul_le_norm_sqrt_one_sub_transpose_mul_self
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ (LinearMap.ker A.toEuclideanLin)ᗮ) :
    ‖(CFC.sqrt (1 - (kaczmarzIterMatrix A)ᵀ * (kaczmarzIterMatrix A))).pinv‖⁻¹ * ‖x‖ ≤
      ‖(CFC.sqrt (1 - (kaczmarzIterMatrix A)ᵀ * (kaczmarzIterMatrix A))).toEuclideanLin x‖ := by
  have hsq_pinv := l2_opNorm_pinv_sqrt_one_sub_transpose_mul_self hA
  rw [(kaczmarzFluctuationFactor_eq_inv_one_sub_strictRateFactor A)] at hsq_pinv
  have h1_sub_pos : 0 < 1 - (kaczmarzStrictRateFactor A) :=
    sub_pos.mpr (kaczmarzStrictRateFactor_lt_one A)
  have hinv_sq :
      (‖(CFC.sqrt (1 - (kaczmarzIterMatrix A)ᵀ * (kaczmarzIterMatrix A))).pinv‖⁻¹) ^ 2 =
        1 - (kaczmarzStrictRateFactor A) := by
    rw [inv_pow, hsq_pinv, inv_inv]
  have hbound := (le_norm_sqrt_one_sub_kaczmarzIterMatrix_transpose_mul_self_sq A) hx
  rw [← hinv_sq, ← mul_pow] at hbound
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp hbound

/-! ### Convergence rates for consistent linear systems and counterexample for inconsistent
systems -/

/-- For a consistent system `b ∈ LinearMap.range A.toEuclideanLin`, the squared Euclidean norm of
the exact Kaczmarz–Tanabe error satisfies
`‖e_{k+1}‖² = ‖e_k‖² - ⟪(1 - Qᵀ Q) e_k, e_k⟫`. -/
theorem norm_kaczmarzTanabeError_succ_sq {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} (hb : b ∈ LinearMap.range A.toEuclideanLin)
    (y₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ‖(kaczmarzTanabeError A) b y₀ (k + 1)‖ ^ 2 =
      ‖(kaczmarzTanabeError A) b y₀ k‖ ^ 2 -
        ⟪(1 - (kaczmarzIterMatrix A)ᵀ * (kaczmarzIterMatrix A)).toEuclideanLin
          ((kaczmarzTanabeError A) b y₀ k), (kaczmarzTanabeError A) b y₀ k⟫_ℝ := by
  rw [kaczmarzTanabeError_succ_eq_iterMatrix hb y₀ k,
    norm_apply_sq_eq_sub_inner_one_sub_transpose_mul_self (kaczmarzIterMatrix A)]

/-- Squared-norm drop identity via the positive-semidefinite square root `(1 - Qᵀ Q)^{1/2}`: for
`b ∈ LinearMap.range A.toEuclideanLin`,
`‖e_{k+1}‖² = ‖e_k‖² - ‖(1 - Qᵀ Q)^{1/2} e_k‖²`. -/
theorem norm_kaczmarzTanabeError_succ_sq_eq_sub_sqrt {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} (hb : b ∈ LinearMap.range A.toEuclideanLin)
    (y₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ‖(kaczmarzTanabeError A) b y₀ (k + 1)‖ ^ 2 =
      ‖(kaczmarzTanabeError A) b y₀ k‖ ^ 2 -
        ‖(CFC.sqrt (1 - (kaczmarzIterMatrix A)ᵀ * (kaczmarzIterMatrix A))).toEuclideanLin
          ((kaczmarzTanabeError A) b y₀ k)‖ ^ 2 := by
  rw [norm_kaczmarzTanabeError_succ_sq hb y₀ k,
    norm_sqrt_one_sub_kaczmarzIterMatrix_transpose_mul_self_sq]

/-- Strict one-step contraction bound for consistent linear systems: for
`b ∈ LinearMap.range A.toEuclideanLin`,
`‖e_{k+1}‖² ≤ kaczmarzStrictRateFactor A * ‖e_k‖²`, where `kaczmarzStrictRateFactor A ∈ [0, 1)`. -/
theorem norm_kaczmarzTanabeError_succ_sq_le_strict {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} (hb : b ∈ LinearMap.range A.toEuclideanLin)
    (y₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ‖(kaczmarzTanabeError A) b y₀ (k + 1)‖ ^ 2 ≤
      (kaczmarzStrictRateFactor A) * ‖(kaczmarzTanabeError A) b y₀ k‖ ^ 2 := by
  rw [kaczmarzTanabeError_succ_eq_iterMatrix hb y₀ k]
  exact (norm_kaczmarzIterMatrix_sq_le_strictRateFactor_mul A)
    ((kaczmarzTanabeError_mem_orthogonal_ker A) b y₀ k)

/-- Geometric strict-rate bound for consistent linear systems: for
`b ∈ LinearMap.range A.toEuclideanLin` and every `k : ℕ`,
`‖e_{k+1}‖² ≤ kaczmarzStrictRateFactor A ^ (k + 1) * ‖e_0‖²`. -/
theorem norm_kaczmarzTanabeError_sq_le_strict_pow {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} (hb : b ∈ LinearMap.range A.toEuclideanLin)
    (y₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ‖(kaczmarzTanabeError A) b y₀ (k + 1)‖ ^ 2 ≤
      (kaczmarzStrictRateFactor A) ^ (k + 1) * ‖(kaczmarzTanabeError A) b y₀ 0‖ ^ 2 := by
  induction k with
  | zero =>
    rw [zero_add, pow_one]
    exact norm_kaczmarzTanabeError_succ_sq_le_strict hb y₀ 0
  | succ k ih =>
    calc ‖(kaczmarzTanabeError A) b y₀ (k + 2)‖ ^ 2
        ≤ (kaczmarzStrictRateFactor A) * ‖(kaczmarzTanabeError A) b y₀ (k + 1)‖ ^ 2 :=
          norm_kaczmarzTanabeError_succ_sq_le_strict hb y₀ (k + 1)
      _ ≤ (kaczmarzStrictRateFactor A) *
            ((kaczmarzStrictRateFactor A) ^ (k + 1) * ‖(kaczmarzTanabeError A) b y₀ 0‖ ^ 2) :=
          mul_le_mul_of_nonneg_left ih (kaczmarzStrictRateFactor_nonneg A)
      _ = (kaczmarzStrictRateFactor A) ^ (k + 2) * ‖(kaczmarzTanabeError A) b y₀ 0‖ ^ 2 := by ring

/-- Full singular-value one-step contraction bound for consistent linear systems: for
`b ∈ LinearMap.range A.toEuclideanLin`, `‖e_{k+1}‖² ≤ kaczmarzRateFactor A * ‖e_k‖²`. -/
theorem norm_kaczmarzTanabeError_succ_sq_le {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} (hb : b ∈ LinearMap.range A.toEuclideanLin)
    (y₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ‖(kaczmarzTanabeError A) b y₀ (k + 1)‖ ^ 2 ≤
      (kaczmarzRateFactor A) * ‖(kaczmarzTanabeError A) b y₀ k‖ ^ 2 :=
  (norm_kaczmarzTanabeError_succ_sq_le_strict hb y₀ k).trans
    (mul_le_mul_of_nonneg_right (kaczmarzStrictRateFactor_le_kaczmarzRateFactor A) (sq_nonneg _))

/-- Full singular-value geometric bound for consistent linear systems: for
`b ∈ LinearMap.range A.toEuclideanLin` and every `k : ℕ`,
`‖e_{k+1}‖² ≤ kaczmarzRateFactor A ^ (k + 1) * ‖e_0‖²`. -/
theorem norm_kaczmarzTanabeError_sq_le_pow {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} (hb : b ∈ LinearMap.range A.toEuclideanLin)
    (y₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ‖(kaczmarzTanabeError A) b y₀ (k + 1)‖ ^ 2 ≤
      (kaczmarzRateFactor A) ^ (k + 1) * ‖(kaczmarzTanabeError A) b y₀ 0‖ ^ 2 :=
  (norm_kaczmarzTanabeError_sq_le_strict_pow hb y₀ k).trans
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (kaczmarzStrictRateFactor_nonneg A)
        (kaczmarzStrictRateFactor_le_kaczmarzRateFactor A) (k + 1))
      (sq_nonneg _))

/-- Global convergence of the Kaczmarz–Tanabe iteration for every consistent linear system
`b ∈ LinearMap.range A.toEuclideanLin`: `kaczmarzTanabeIter A b y₀ k` converges as `k → ∞` to the
affine orthogonal-projection solution `P_{N(A)} y₀ + A⁺ b`. -/
theorem tendsto_kaczmarzTanabeIter {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} (hb : b ∈ LinearMap.range A.toEuclideanLin)
    (y₀ : EuclideanSpace ℝ (Fin n)) :
    Filter.Tendsto ((kaczmarzTanabeIter A) b y₀) Filter.atTop
      (nhds ((LinearMap.ker A.toEuclideanLin).starProjection y₀ + A.pinv.toEuclideanLin b)) := by
  have hsq_all : ∀ k : ℕ, ‖(kaczmarzTanabeError A) b y₀ k‖ ^ 2 ≤
      (kaczmarzStrictRateFactor A) ^ k * ‖(kaczmarzTanabeError A) b y₀ 0‖ ^ 2 := by
    intro k
    cases k with
    | zero => simp
    | succ k => exact norm_kaczmarzTanabeError_sq_le_strict_pow hb y₀ k
  have htend_rhs : Filter.Tendsto
      (fun k : ℕ ↦ (kaczmarzStrictRateFactor A) ^ k * ‖(kaczmarzTanabeError A) b y₀ 0‖ ^ 2)
      Filter.atTop (nhds 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (kaczmarzStrictRateFactor_nonneg A)
        (kaczmarzStrictRateFactor_lt_one A)).mul_const (‖(kaczmarzTanabeError A) b y₀ 0‖ ^ 2)
  have htend_sq : Filter.Tendsto (fun k : ℕ ↦ ‖(kaczmarzTanabeError A) b y₀ k‖ ^ 2)
      Filter.atTop (nhds 0) :=
    squeeze_zero (fun k ↦ sq_nonneg _) hsq_all htend_rhs
  have htend_norm : Filter.Tendsto (fun k : ℕ ↦ ‖(kaczmarzTanabeError A) b y₀ k‖)
      Filter.atTop (nhds 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp htend_sq
    rw [Real.sqrt_zero] at h
    refine h.congr fun k ↦ ?_
    exact Real.sqrt_sq (norm_nonneg _)
  have htend_err : Filter.Tendsto ((kaczmarzTanabeError A) b y₀) Filter.atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr htend_norm
  let x_lim := (LinearMap.ker A.toEuclideanLin).starProjection y₀ + A.pinv.toEuclideanLin b
  have hadd := htend_err.add_const x_lim
  rw [zero_add] at hadd
  refine hadd.congr fun k ↦ ?_
  dsimp only [x_lim]
  rw [kaczmarzTanabeError_def]
  abel

/-- Counterexample showing that on an inconsistent `2 × 1` system with nonzero rows, the error-rate
inequality `‖e_1‖² ≤ K(A) * ‖e_0‖²` fails (`1 > 0`), so consistency `b ∈ range A` is essential. -/
theorem exists_inconsistent_kaczmarzTanabeError_violates_rate :
    ∃ (A : Matrix (Fin 2) (Fin 1) ℝ) (b : EuclideanSpace ℝ (Fin 2))
      (y₀ : EuclideanSpace ℝ (Fin 1)),
      (HasNonzeroRows A) ∧
        ‖(kaczmarzTanabeError A) b y₀ 1‖ ^ 2 >
          (kaczmarzRateFactor A) * ‖(kaczmarzTanabeError A) b y₀ 0‖ ^ 2 := by
  let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)], ![1]]
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  let y₀ : EuclideanSpace ℝ (Fin 1) := 0
  refine ⟨A, b, y₀, ?_, ?_⟩
  · rw [hasNonzeroRows_iff]
    intro i hi
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hi
    fin_cases i <;> simp [A] at h0
  · have hnorm : ∀ i : Fin 2, ‖(rowVec A) i‖ ^ 2 = 1 := by
      intro i
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      fin_cases i <;> simp [A]
    have hP0 : (kaczmarzRowProj A) 0 = 0 := by
      ext r c; fin_cases r; fin_cases c
      simp [kaczmarzRowProj_def, hnorm 0, vecMulVec_apply, A]
    have hP1 : (kaczmarzRowProj A) 1 = 0 := by
      ext r c; fin_cases r; fin_cases c
      simp [kaczmarzRowProj_def, hnorm 1, vecMulVec_apply, A]
    have hQ0 : (kaczmarzQStep A) 0 = 0 := by
      rw [kaczmarzQStep_def]
      change (kaczmarzSuffixProd A) (0 + 1) = 0
      have h1 := kaczmarzSuffixProd_eq_succ_mul A 1
      simpa [hP1] using h1
    have hQ1 : (kaczmarzQStep A) 1 = 1 := kaczmarzQStep_last A rfl
    have hQ : (kaczmarzIterMatrix A) = 0 := by
      rw [kaczmarzIterMatrix_def]
      have h0 := kaczmarzSuffixProd_eq_qStep_mul A 0
      simpa [hQ0, hP0] using h0
    have hK : (kaczmarzRateFactor A) = 0 := by
      rw [(kaczmarzRateFactor_eq_l2_opNorm_sq A), hQ, norm_zero, sq, mul_zero]
    have hG : IsMoorePenroseInverse A (Matrix.of ![![(1 / 2 : ℝ), 1 / 2]]) := by
      rw [isMoorePenroseInverse_iff]
      refine ⟨?_, ?_, ?_, ?_⟩
      · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, A] <;>
          norm_num
      · ext i j; fin_cases i; fin_cases j <;> simp [Matrix.mul_apply, A] <;> norm_num
      · refine IsHermitian.ext fun i j ↦ ?_
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, A]
      · refine IsHermitian.ext fun i j ↦ ?_
        fin_cases i; fin_cases j; simp [Matrix.mul_apply, Fin.sum_univ_two, A]
    have hpinv : A.pinv = Matrix.of ![![(1 / 2 : ℝ), 1 / 2]] :=
      (eq_pinv_iff_isMoorePenroseInverse.mpr hG).symm
    have hpinv_b : A.pinv.toEuclideanLin b = 0 := by
      ext j; fin_cases j
      simp [hpinv, b]
    have he0 : (kaczmarzTanabeError A) b y₀ 0 = 0 := by
      simp [kaczmarzTanabeError_def, y₀, hpinv_b]
    have hy1 : (kaczmarzTanabeIter A) b y₀ 1 = WithLp.toLp 2 ![-1] := by
      rw [kaczmarzTanabeIter_succ, kaczmarzTanabeIter_zero, kaczmarzTanabeStep_eq_iterMatrix,
        hQ, map_zero, zero_add, kaczmarzRowMatrix_transpose_mul_scaling_toEuclideanLin]
      ext j; fin_cases j
      simp [Fin.sum_univ_two, hQ0, hQ1, hnorm, b, A]
    have he1_norm : ‖(kaczmarzTanabeError A) b y₀ 1‖ ^ 2 = 1 := by
      rw [kaczmarzTanabeError_def, hy1, hpinv_b]
      simp only [y₀, map_zero, sub_zero, ← real_inner_self_eq_norm_sq, PiLp.inner_apply,
        Fin.sum_univ_one]
      norm_num
    rw [he1_norm, hK, zero_mul]
    exact zero_lt_one

/-! ### Perturbed linear systems: sharp range/rank bounds and counterexample -/

private lemma l2_opNorm_le_bound {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v : EuclideanSpace ℝ (Fin q), ‖M.toEuclideanLin v‖ ≤ C * ‖v‖) :
    ‖M‖ ≤ C := by
  rw [l2_opNorm_def M]
  exact ContinuousLinearMap.opNorm_le_bound _ hC h

private lemma linear_recurrence_unroll {q c : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hc : 0 ≤ c)
    (e : ℕ → ℝ) (hstep : ∀ k : ℕ, e (k + 1) ≤ q * e k + c) (k : ℕ) :
    e (k + 1) ≤ q ^ (k + 1) * e 0 + 2 * (1 - q ^ (k + 1)) * (1 - q ^ 2)⁻¹ * c := by
  have h1_sub_q : 0 < 1 - q := sub_pos.mpr hq1
  have h1_add_q : 0 < 1 + q := by linarith
  have h1_sub_q2 : 0 < 1 - q ^ 2 := by nlinarith
  have hgeom : ∀ j : ℕ, e (j + 1) ≤ q ^ (j + 1) * e 0 + (1 - q ^ (j + 1)) * (1 - q)⁻¹ * c := by
    intro j
    induction j with
    | zero =>
      rw [zero_add, pow_one, mul_inv_cancel₀ h1_sub_q.ne', one_mul]
      exact hstep 0
    | succ j ih =>
      calc e (j + 2)
          ≤ q * e (j + 1) + c := hstep (j + 1)
        _ ≤ q * (q ^ (j + 1) * e 0 + (1 - q ^ (j + 1)) * (1 - q)⁻¹ * c) + c := by
            gcongr
        _ = q ^ (j + 2) * e 0 + (1 - q ^ (j + 2)) * (1 - q)⁻¹ * c := by
            have h1 : (1 - q) * (1 - q)⁻¹ * c = c := by
              rw [mul_inv_cancel₀ h1_sub_q.ne', one_mul]
            calc q * (q ^ (j + 1) * e 0 + (1 - q ^ (j + 1)) * (1 - q)⁻¹ * c) + c
                = q ^ (j + 2) * e 0 + q * (1 - q ^ (j + 1)) * (1 - q)⁻¹ * c +
                    (1 - q) * (1 - q)⁻¹ * c := by
                  rw [h1]
                  ring
              _ = q ^ (j + 2) * e 0 + (1 - q ^ (j + 2)) * (1 - q)⁻¹ * c := by ring
  have hpow_le : q ^ (k + 1) ≤ 1 := pow_le_one₀ hq0 hq1.le
  have hfac_eq : (1 - q)⁻¹ = (1 + q) * (1 - q ^ 2)⁻¹ := by
    have h1 : 1 - q ^ 2 = (1 - q) * (1 + q) := by ring
    rw [h1, mul_inv]
    field_simp [h1_sub_q.ne', h1_add_q.ne']
  have hfac_le : (1 - q)⁻¹ ≤ 2 * (1 - q ^ 2)⁻¹ := by
    rw [hfac_eq]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr h1_sub_q2.le)
    linarith
  have hterm_le : (1 - q ^ (k + 1)) * (1 - q)⁻¹ * c ≤
      2 * (1 - q ^ (k + 1)) * (1 - q ^ 2)⁻¹ * c := by
    calc (1 - q ^ (k + 1)) * (1 - q)⁻¹ * c
        ≤ (1 - q ^ (k + 1)) * (2 * (1 - q ^ 2)⁻¹) * c := by gcongr
      _ = 2 * (1 - q ^ (k + 1)) * (1 - q ^ 2)⁻¹ * c := by ring
  have hgk := hgeom k
  linarith

/-- General one-step perturbation error bound: for any consistent right-hand side
`b ∈ LinearMap.range A.toEuclideanLin` and any perturbed right-hand side `bδ`,
`‖e_{k+1}^δ‖ ≤ √(K̄(A)) * ‖e_k^δ‖ + ‖A_Sᵀ M (bδ - b)‖`. -/
theorem norm_kaczmarzTanabePerturbedError_succ_le_general {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} (hb : b ∈ LinearMap.range A.toEuclideanLin)
    (bδ : EuclideanSpace ℝ (Fin m)) (y₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ‖(kaczmarzTanabePerturbedError A) b bδ y₀ (k + 1)‖ ≤
      Real.sqrt (kaczmarzStrictRateFactor A) * ‖(kaczmarzTanabePerturbedError A) b bδ y₀ k‖ +
        ‖((kaczmarzRowMatrix A)ᵀ * (kaczmarzScalingMatrix A)).toEuclideanLin (bδ - b)‖ := by
  rw [kaczmarzTanabePerturbedError_succ hb bδ y₀ k]
  have hsq := (norm_kaczmarzIterMatrix_sq_le_strictRateFactor_mul A)
    ((kaczmarzTanabePerturbedError_mem_orthogonal_ker A) b bδ y₀ k)
  have hsq' : ‖(kaczmarzIterMatrix A).toEuclideanLin
      ((kaczmarzTanabePerturbedError A) b bδ y₀ k)‖ ^ 2 ≤
      (Real.sqrt (kaczmarzStrictRateFactor A) *
        ‖(kaczmarzTanabePerturbedError A) b bδ y₀ k‖) ^ 2 := by
    rwa [mul_pow, Real.sq_sqrt (kaczmarzStrictRateFactor_nonneg A)]
  have hQ_le : ‖(kaczmarzIterMatrix A).toEuclideanLin
      ((kaczmarzTanabePerturbedError A) b bδ y₀ k)‖ ≤
      Real.sqrt (kaczmarzStrictRateFactor A) * ‖(kaczmarzTanabePerturbedError A) b bδ y₀ k‖ :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq'
  have htri := norm_add_le
    ((kaczmarzIterMatrix A).toEuclideanLin ((kaczmarzTanabePerturbedError A) b bδ y₀ k))
    (((kaczmarzRowMatrix A)ᵀ * (kaczmarzScalingMatrix A)).toEuclideanLin (bδ - b))
  linarith

/-- General unrolled perturbation error bound: for any consistent right-hand side
`b ∈ LinearMap.range A.toEuclideanLin` and any perturbed right-hand side `bδ`,
`‖e_{k+1}^δ‖ ≤ √(K̄(A))^(k+1) * ‖e_0^δ‖ + 2 * (1 - √(K̄(A))^(k+1)) * Φ(A) * ‖A_Sᵀ M‖ * ‖bδ - b‖`,
where `Φ(A) = kaczmarzFluctuationFactor A`. -/
theorem norm_kaczmarzTanabePerturbedError_le_general {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} (hb : b ∈ LinearMap.range A.toEuclideanLin)
    (bδ : EuclideanSpace ℝ (Fin m)) (y₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ‖(kaczmarzTanabePerturbedError A) b bδ y₀ (k + 1)‖ ≤
      (Real.sqrt (kaczmarzStrictRateFactor A)) ^ (k + 1) *
        ‖(kaczmarzTanabePerturbedError A) b bδ y₀ 0‖ +
        2 * (1 - (Real.sqrt (kaczmarzStrictRateFactor A)) ^ (k + 1)) *
          (kaczmarzFluctuationFactor A) *
          ‖(kaczmarzRowMatrix A)ᵀ * (kaczmarzScalingMatrix A)‖ * ‖bδ - b‖ := by
  let q := Real.sqrt (kaczmarzStrictRateFactor A)
  let c := ‖(kaczmarzRowMatrix A)ᵀ * (kaczmarzScalingMatrix A)‖ * ‖bδ - b‖
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq1 : q < 1 := by
    calc Real.sqrt (kaczmarzStrictRateFactor A)
        < Real.sqrt 1 := Real.sqrt_lt_sqrt (kaczmarzStrictRateFactor_nonneg A)
          (kaczmarzStrictRateFactor_lt_one A)
      _ = 1 := Real.sqrt_one
  have hc : 0 ≤ c := by positivity
  have hstep : ∀ j : ℕ, ‖(kaczmarzTanabePerturbedError A) b bδ y₀ (j + 1)‖ ≤
      q * ‖(kaczmarzTanabePerturbedError A) b bδ y₀ j‖ + c := by
    intro j
    have h1 := norm_kaczmarzTanabePerturbedError_succ_le_general hb bδ y₀ j
    have h2 := norm_toEuclideanLin_le ((kaczmarzRowMatrix A)ᵀ * (kaczmarzScalingMatrix A)) (bδ - b)
    dsimp only [q, c]
    linarith
  have hunroll := linear_recurrence_unroll hq0 hq1 hc
    (fun j ↦ ‖(kaczmarzTanabePerturbedError A) b bδ y₀ j‖) hstep k
  have hq2 : (1 - q ^ 2)⁻¹ = (kaczmarzFluctuationFactor A) := by
    dsimp only [q]
    rw [Real.sq_sqrt (kaczmarzStrictRateFactor_nonneg A),
      ← (kaczmarzFluctuationFactor_eq_inv_one_sub_strictRateFactor A)]
  rw [hq2] at hunroll
  simpa only [q, c, mul_assoc] using hunroll

/-- On `LinearMap.range A.toEuclideanLin`, `A_Sᵀ M` acts identically to `(1 - Q̃) A⁺` and satisfies
the Euclidean norm bound `‖A_Sᵀ M v‖ ≤ 2 * ‖A⁺‖ * ‖v‖`. -/
theorem norm_kaczmarzRowMatrix_transpose_mul_scaling_apply_le_two_mul_pinv
    {A : Matrix (Fin m) (Fin n) ℝ} {v : EuclideanSpace ℝ (Fin m)}
    (hv : v ∈ LinearMap.range A.toEuclideanLin) :
    ((kaczmarzRowMatrix A)ᵀ * (kaczmarzScalingMatrix A)).toEuclideanLin v =
      ((1 - (kaczmarzTildeMatrix A)) * A.pinv).toEuclideanLin v ∧
    ‖((kaczmarzRowMatrix A)ᵀ * (kaczmarzScalingMatrix A)).toEuclideanLin v‖ ≤
      2 * ‖A.pinv‖ * ‖v‖ := by
  have hproj : (A * A.pinv).toEuclideanLin v = v := by
    rw [toEuclideanLin_mul_apply]
    exact mul_pinv_toEuclideanLin_eq_of_mem_range hv
  have heq : ((kaczmarzRowMatrix A)ᵀ * (kaczmarzScalingMatrix A)).toEuclideanLin v =
      ((1 - (kaczmarzTildeMatrix A)) * A.pinv).toEuclideanLin v := by
    have hstep1 : ((kaczmarzRowMatrix A)ᵀ * (kaczmarzScalingMatrix A)).toEuclideanLin v =
        ((kaczmarzRowMatrix A)ᵀ * (kaczmarzScalingMatrix A)).toEuclideanLin
          ((A * A.pinv).toEuclideanLin v) :=
      congrArg ((kaczmarzRowMatrix A)ᵀ * (kaczmarzScalingMatrix A)).toEuclideanLin hproj.symm
    have hstep2 : ((kaczmarzRowMatrix A)ᵀ * (kaczmarzScalingMatrix A)).toEuclideanLin
          ((A * A.pinv).toEuclideanLin v) =
        ((1 - (kaczmarzTildeMatrix A)) * A.pinv).toEuclideanLin v := by
      rw [← toEuclideanLin_mul_apply, ← (one_sub_kaczmarzTildeMatrix_mul_pinv A)]
    exact hstep1.trans hstep2
  refine ⟨heq, ?_⟩
  have h1_le : ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 1 :=
    l2_opNorm_le_bound 1 zero_le_one fun u ↦ by rw [toEuclideanLin_one_apply, one_mul]
  have h1_sub_le : ‖(1 : Matrix (Fin n) (Fin n) ℝ) - (kaczmarzTildeMatrix A)‖ ≤ 2 := by
    have hlt := (l2_opNorm_kaczmarzTildeMatrix_lt_one A)
    have hsub := norm_sub_le (1 : Matrix (Fin n) (Fin n) ℝ) (kaczmarzTildeMatrix A)
    linarith
  rw [heq, toEuclideanLin_mul_apply]
  calc ‖(1 - (kaczmarzTildeMatrix A)).toEuclideanLin (A.pinv.toEuclideanLin v)‖
      ≤ ‖1 - (kaczmarzTildeMatrix A)‖ * ‖A.pinv.toEuclideanLin v‖ :=
        norm_toEuclideanLin_le _ _
    _ ≤ 2 * (‖A.pinv‖ * ‖v‖) := by
        refine mul_le_mul h1_sub_le (norm_toEuclideanLin_le A.pinv v) (norm_nonneg _)
          (by positivity)
    _ = 2 * ‖A.pinv‖ * ‖v‖ := by ring

/-- When `A` has full row rank (`A.rank = m`), `‖A_Sᵀ M‖ ≤ 2 * ‖A⁺‖`. -/
theorem l2_opNorm_kaczmarzRowMatrix_transpose_mul_scaling_le_two_mul_pinv_of_rank_eq
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.rank = m) :
    ‖(kaczmarzRowMatrix A)ᵀ * (kaczmarzScalingMatrix A)‖ ≤ 2 * ‖A.pinv‖ := by
  have hrange : LinearMap.range A.toEuclideanLin = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [← rank_eq_finrank_range_toEuclideanLin, finrank_euclideanSpace_fin]
    exact hA
  refine l2_opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hv : v ∈ LinearMap.range A.toEuclideanLin := by rw [hrange]; trivial
  exact (norm_kaczmarzRowMatrix_transpose_mul_scaling_apply_le_two_mul_pinv hv).2

/-- One-step perturbed Kaczmarz–Tanabe error bound when `b` and `bδ - b` lie in
`LinearMap.range A.toEuclideanLin`:
`‖e_{k+1}^δ‖ ≤ √(K̄(A)) * ‖e_k^δ‖ + 2 * ‖A⁺‖ * ‖bδ - b‖`. -/
theorem norm_kaczmarzTanabePerturbedError_succ_le {A : Matrix (Fin m) (Fin n) ℝ}
    {b bδ : EuclideanSpace ℝ (Fin m)} (hb : b ∈ LinearMap.range A.toEuclideanLin)
    (hδ : bδ - b ∈ LinearMap.range A.toEuclideanLin)
    (y₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ‖(kaczmarzTanabePerturbedError A) b bδ y₀ (k + 1)‖ ≤
      Real.sqrt (kaczmarzStrictRateFactor A) * ‖(kaczmarzTanabePerturbedError A) b bδ y₀ k‖ +
        2 * ‖A.pinv‖ * ‖bδ - b‖ := by
  have h1 := norm_kaczmarzTanabePerturbedError_succ_le_general hb bδ y₀ k
  have h2 := (norm_kaczmarzRowMatrix_transpose_mul_scaling_apply_le_two_mul_pinv hδ).2
  linarith

/-- Unrolled perturbed Kaczmarz–Tanabe error bound when `b` and `bδ - b` lie in
`LinearMap.range A.toEuclideanLin`:
`‖e_{k+1}^δ‖ ≤ √(K̄(A))^(k+1) * ‖e_0^δ‖ + 4 * (1 - √(K̄(A))^(k+1)) * Φ(A) * ‖A⁺‖ * ‖bδ - b‖`. -/
theorem norm_kaczmarzTanabePerturbedError_le {A : Matrix (Fin m) (Fin n) ℝ}
    {b bδ : EuclideanSpace ℝ (Fin m)} (hb : b ∈ LinearMap.range A.toEuclideanLin)
    (hδ : bδ - b ∈ LinearMap.range A.toEuclideanLin)
    (y₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ‖(kaczmarzTanabePerturbedError A) b bδ y₀ (k + 1)‖ ≤
      (Real.sqrt (kaczmarzStrictRateFactor A)) ^ (k + 1) *
        ‖(kaczmarzTanabePerturbedError A) b bδ y₀ 0‖ +
        4 * (1 - (Real.sqrt (kaczmarzStrictRateFactor A)) ^ (k + 1)) *
          (kaczmarzFluctuationFactor A) * ‖A.pinv‖ * ‖bδ - b‖ := by
  let q := Real.sqrt (kaczmarzStrictRateFactor A)
  let c := 2 * ‖A.pinv‖ * ‖bδ - b‖
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq1 : q < 1 := by
    calc Real.sqrt (kaczmarzStrictRateFactor A)
        < Real.sqrt 1 := Real.sqrt_lt_sqrt (kaczmarzStrictRateFactor_nonneg A)
          (kaczmarzStrictRateFactor_lt_one A)
      _ = 1 := Real.sqrt_one
  have hc : 0 ≤ c := by positivity
  have hstep : ∀ j : ℕ, ‖(kaczmarzTanabePerturbedError A) b bδ y₀ (j + 1)‖ ≤
      q * ‖(kaczmarzTanabePerturbedError A) b bδ y₀ j‖ + c := fun j ↦
    norm_kaczmarzTanabePerturbedError_succ_le hb hδ y₀ j
  have hunroll := linear_recurrence_unroll hq0 hq1 hc
    (fun j ↦ ‖(kaczmarzTanabePerturbedError A) b bδ y₀ j‖) hstep k
  have hq2 : (1 - q ^ 2)⁻¹ = (kaczmarzFluctuationFactor A) := by
    dsimp only [q]
    rw [Real.sq_sqrt (kaczmarzStrictRateFactor_nonneg A),
      ← (kaczmarzFluctuationFactor_eq_inv_one_sub_strictRateFactor A)]
  rw [hq2] at hunroll
  calc ‖(kaczmarzTanabePerturbedError A) b bδ y₀ (k + 1)‖
      ≤ q ^ (k + 1) * ‖(kaczmarzTanabePerturbedError A) b bδ y₀ 0‖ +
          2 * (1 - q ^ (k + 1)) * (kaczmarzFluctuationFactor A) * c := hunroll
    _ = (Real.sqrt (kaczmarzStrictRateFactor A)) ^ (k + 1) *
          ‖(kaczmarzTanabePerturbedError A) b bδ y₀ 0‖ +
          4 * (1 - (Real.sqrt (kaczmarzStrictRateFactor A)) ^ (k + 1)) *
            (kaczmarzFluctuationFactor A) * ‖A.pinv‖ * ‖bδ - b‖ := by
        dsimp only [q, c]
        ring

/-- Full-row-rank (`A.rank = m`) one-step perturbed error bound holding for arbitrary `b` and
`bδ`: `‖e_{k+1}^δ‖ ≤ √(K̄(A)) * ‖e_k^δ‖ + 2 * ‖A⁺‖ * ‖bδ - b‖`. -/
theorem norm_kaczmarzTanabePerturbedError_succ_le_of_rank_eq {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.rank = m) (b bδ : EuclideanSpace ℝ (Fin m))
    (y₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ‖(kaczmarzTanabePerturbedError A) b bδ y₀ (k + 1)‖ ≤
      Real.sqrt (kaczmarzStrictRateFactor A) * ‖(kaczmarzTanabePerturbedError A) b bδ y₀ k‖ +
        2 * ‖A.pinv‖ * ‖bδ - b‖ := by
  have hrange : LinearMap.range A.toEuclideanLin = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [← rank_eq_finrank_range_toEuclideanLin, finrank_euclideanSpace_fin]
    exact hA
  exact norm_kaczmarzTanabePerturbedError_succ_le (by rw [hrange]; trivial)
    (by rw [hrange]; trivial) y₀ k

/-- Full-row-rank (`A.rank = m`) unrolled perturbed error bound holding for arbitrary `b` and
`bδ`:
`‖e_{k+1}^δ‖ ≤ √(K̄(A))^(k+1) * ‖e_0^δ‖ + 4 * (1 - √(K̄(A))^(k+1)) * Φ(A) * ‖A⁺‖ * ‖bδ - b‖`. -/
theorem norm_kaczmarzTanabePerturbedError_le_of_rank_eq {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.rank = m) (b bδ : EuclideanSpace ℝ (Fin m))
    (y₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ‖(kaczmarzTanabePerturbedError A) b bδ y₀ (k + 1)‖ ≤
      (Real.sqrt (kaczmarzStrictRateFactor A)) ^ (k + 1) *
        ‖(kaczmarzTanabePerturbedError A) b bδ y₀ 0‖ +
        4 * (1 - (Real.sqrt (kaczmarzStrictRateFactor A)) ^ (k + 1)) *
          (kaczmarzFluctuationFactor A) * ‖A.pinv‖ * ‖bδ - b‖ := by
  have hrange : LinearMap.range A.toEuclideanLin = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [← rank_eq_finrank_range_toEuclideanLin, finrank_euclideanSpace_fin]
    exact hA
  exact norm_kaczmarzTanabePerturbedError_le (by rw [hrange]; trivial)
    (by rw [hrange]; trivial) y₀ k

/-- Counterexample showing that on an overdetermined `5 × 1` matrix `A` of ones with consistent
`b = 0` and out-of-range perturbation `bδ = e_4`, the bound
`‖e_1^δ‖ ≤ √(K(A)) * ‖e_0^δ‖ + 2 * ‖A⁺‖ * ‖bδ - b‖` fails (`1 > 2 / √5`). -/
theorem exists_perturbed_error_violates_two_mul_pinv :
    ∃ (A : Matrix (Fin 5) (Fin 1) ℝ) (b bδ : EuclideanSpace ℝ (Fin 5))
      (y₀ : EuclideanSpace ℝ (Fin 1)),
      (HasNonzeroRows A) ∧ b ∈ LinearMap.range A.toEuclideanLin ∧
        ‖(kaczmarzTanabePerturbedError A) b bδ y₀ 1‖ >
          Real.sqrt (kaczmarzRateFactor A) * ‖(kaczmarzTanabePerturbedError A) b bδ y₀ 0‖ +
            2 * ‖A.pinv‖ * ‖bδ - b‖ := by
  let A : Matrix (Fin 5) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let b : EuclideanSpace ℝ (Fin 5) := 0
  let i4 : Fin 5 := 4
  let bδ : EuclideanSpace ℝ (Fin 5) := EuclideanSpace.single i4 1
  let y₀ : EuclideanSpace ℝ (Fin 1) := 0
  refine ⟨A, b, bδ, y₀, ?_, Submodule.zero_mem _, ?_⟩
  · rw [hasNonzeroRows_iff]
    intro i hi
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hi
    simp [A] at h0
  · have hnorm : ∀ i : Fin 5, ‖(rowVec A) i‖ ^ 2 = 1 := by
      intro i
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_one]
      simp [A]
    have hPi : ∀ i : Fin 5, (kaczmarzRowProj A) i = 0 := by
      intro i
      ext r c; fin_cases r; fin_cases c
      simp [kaczmarzRowProj_def, hnorm i, vecMulVec_apply, A]
    have hQi_lt : ∀ i : Fin 5, i.1 < 4 → (kaczmarzQStep A) i = 0 := by
      intro i hi
      rw [kaczmarzQStep_def]
      have hj : i.1 + 1 < 5 := by omega
      let j : Fin 5 := ⟨i.1 + 1, hj⟩
      change (kaczmarzSuffixProd A) j.1 = 0
      rw [kaczmarzSuffixProd_eq_succ_mul A j, hPi j, Matrix.mul_zero]
    have hQ4 : (kaczmarzQStep A) i4 = 1 := kaczmarzQStep_last A rfl
    have hQ : (kaczmarzIterMatrix A) = 0 := by
      rw [kaczmarzIterMatrix_def]
      change (kaczmarzSuffixProd A) (0 : Fin 5).1 = 0
      rw [kaczmarzSuffixProd_eq_succ_mul A 0, hPi 0, Matrix.mul_zero]
    have hK : (kaczmarzRateFactor A) = 0 := by
      rw [(kaczmarzRateFactor_eq_l2_opNorm_sq A), hQ, norm_zero, sq, mul_zero]
    have he0 : (kaczmarzTanabePerturbedError A) b bδ y₀ 0 = 0 := by
      simp [kaczmarzTanabePerturbedError_def, b, y₀]
    have hy1 : (kaczmarzTanabeIter A) bδ y₀ 1 = WithLp.toLp 2 ![1] := by
      rw [kaczmarzTanabeIter_succ, kaczmarzTanabeIter_zero, kaczmarzTanabeStep_eq_iterMatrix,
        hQ, map_zero, zero_add, kaczmarzRowMatrix_transpose_mul_scaling_toEuclideanLin]
      ext j; fin_cases j
      rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single i4]
      · simp [hQ4, hnorm, bδ, i4, A]
      · intro i _ hi_ne
        have hi_val_ne : i.1 ≠ 4 := fun hv ↦ hi_ne (Fin.ext hv)
        have hi_lt : i.1 < 4 := by omega
        simp [hQi_lt i hi_lt]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    have he1_norm : ‖(kaczmarzTanabePerturbedError A) b bδ y₀ 1‖ = 1 := by
      rw [kaczmarzTanabePerturbedError_def, hy1]
      simp only [b, y₀, map_zero, sub_zero, EuclideanSpace.norm_eq, Fin.sum_univ_one]
      norm_num
    have hbδ_norm : ‖bδ - b‖ = 1 := by
      simp [b, bδ]
    let G : Matrix (Fin 1) (Fin 5) ℝ := Matrix.of fun _ _ ↦ 1 / 5
    have hMP : IsMoorePenroseInverse A G := by
      rw [isMoorePenroseInverse_iff]
      refine ⟨?_, ?_, ?_, ?_⟩
      · ext i j
        simp [Matrix.mul_apply, A, G]
      · ext i j
        simp [Matrix.mul_apply, A, G]
      · refine IsHermitian.ext fun i j ↦ ?_
        simp [Matrix.mul_apply, A, G]
      · refine IsHermitian.ext fun i j ↦ ?_
        simp [Matrix.mul_apply, A, G]
    have hpinv : A.pinv = G := (eq_pinv_iff_isMoorePenroseInverse.mpr hMP).symm
    have hG_norm_le : ‖G‖ ≤ (Real.sqrt 5)⁻¹ := by
      refine l2_opNorm_le_bound G (by positivity) fun v ↦ ?_
      let u : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 fun _ ↦ 1 / 5
      have hGu_sq : ‖G.toEuclideanLin v‖ ^ 2 = ⟪u, v⟫_ℝ ^ 2 := by
        have h1 : ‖G.toEuclideanLin v‖ ^ 2 = (G.toEuclideanLin v 0) ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_one]
          simp [sq]
        have h2 : G.toEuclideanLin v 0 = ⟪u, v⟫_ℝ := by
          simp only [G, u, toLpLin_apply, mulVec, dotProduct, Matrix.of_apply, PiLp.inner_apply,
            RCLike.inner_apply, conj_trivial]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
        rw [h1, h2]
      have hu_norm_sq : ‖u‖ ^ 2 = (5 : ℝ)⁻¹ := by
        rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
        simp [u]
        norm_num
      have hcs : ⟪u, v⟫_ℝ ^ 2 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
        have h := abs_real_inner_le_norm u v
        have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
        rwa [sq_abs, mul_pow] at hsq
      have hsq_le : ‖G.toEuclideanLin v‖ ^ 2 ≤ ((Real.sqrt 5)⁻¹ * ‖v‖) ^ 2 := by
        rw [hGu_sq, mul_pow, inv_pow, Real.sq_sqrt (by norm_num)]
        rwa [← hu_norm_sq]
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq_le
    have hlt_2sqrt5 : 2 * (Real.sqrt 5)⁻¹ < 1 := by
      have h5 : (2 : ℝ) < Real.sqrt 5 := by
        have hsq : (2 : ℝ) ^ 2 < (Real.sqrt 5) ^ 2 := by
          rw [Real.sq_sqrt (by norm_num)]
          norm_num
        exact (pow_lt_pow_iff_left₀ (by norm_num) (by positivity) two_ne_zero).mp hsq
      have hpos : 0 < Real.sqrt 5 := by positivity
      exact (mul_inv_lt_iff₀ hpos).mpr (by linarith)
    rw [he1_norm, hK, Real.sqrt_zero, zero_mul, zero_add, hbδ_norm, mul_one, hpinv]
    have h2G : 2 * ‖G‖ ≤ 2 * (Real.sqrt 5)⁻¹ := by linarith
    linarith

end Papers.arxiv_2210_02602

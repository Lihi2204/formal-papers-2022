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

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import PaperLib.Analysis.Matrix.HadamardProduct
import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import PaperLib.Analysis.Matrix.SpectralStepsize
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Matrix Norms, Coercivity, Resolvent Identity, and Diagonal Regularization

This module collects the Euclidean operator norm and Frobenius norm helpers, coercivity-based
invertibility and inverse-norm bounds, the matrix resolvent identity, Kronecker submultiplicativity
bounds, and diagonal-regularization coercivity results supporting the perturbation error analysis
(Section 4.2 and Appendix A) of Dyro–Schmerling–Aréchiga–Pavone (`arXiv:2205.02329`).

## Main declarations

- `Papers.arxiv_2205_02329.l2OpNorm`, `Papers.arxiv_2205_02329.frobNorm`,
  `Papers.arxiv_2205_02329.frobNorm_sq_eq_sum`, `Papers.arxiv_2205_02329.l2OpNorm_le_frobNorm`
- `Papers.arxiv_2205_02329.frobenius_norm_mul_le_l2_opNorm_mul_frobenius`,
  `Papers.arxiv_2205_02329.frobenius_norm_mul_le_frobenius_mul_l2_opNorm`,
  `Papers.arxiv_2205_02329.frobenius_norm_kronecker_one_mul_le`,
  `Papers.arxiv_2205_02329.frobenius_norm_one_kronecker_mul_le`
- `Papers.arxiv_2205_02329.isUnit_det_of_coercive`,
  `Papers.arxiv_2205_02329.l2_opNorm_inv_le_of_coercive`,
  `Papers.arxiv_2205_02329.nonsing_inv_sub_nonsing_inv`,
  `Papers.arxiv_2205_02329.l2_opNorm_inv_sub_inv_le`
- `Papers.arxiv_2205_02329.coercive_add_smul_one_general`,
  `Papers.arxiv_2205_02329.coercive_add_smul_one_of_symm`,
  `Papers.arxiv_2205_02329.coercive_add_smul_one_nonsym_counterexample`
-/

public section

namespace Papers.arxiv_2205_02329

open scoped Matrix Kronecker InnerProductSpace

/-! ### 1. Operator/Frobenius Norm Helpers and Coercivity -/

section NormHelpers

/-- Convenience wrapper for the `ℓ²` Euclidean operator norm on `Matrix m n ℝ`, keeping the
operator norm unambiguous alongside the Frobenius norm `‖·‖_F`. -/
noncomputable def l2OpNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : ℝ :=
  @Norm.norm (Matrix m n ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm A

/-- Definitional expansion of `Papers.arxiv_2205_02329.l2OpNorm`. -/
theorem l2OpNorm_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) :
    l2OpNorm A = @Norm.norm (Matrix m n ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm A := by rfl

/-- Convenience wrapper for the Frobenius norm on `Matrix m n ℝ`. -/
noncomputable def frobNorm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ℝ :=
  @Norm.norm (Matrix m n ℝ) Matrix.frobeniusNormedAddCommGroup.toNorm A

/-- Definitional expansion of `Papers.arxiv_2205_02329.frobNorm`. -/
theorem frobNorm_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobNorm A = @Norm.norm (Matrix m n ℝ) Matrix.frobeniusNormedAddCommGroup.toNorm A := by rfl

theorem l2OpNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : 0 ≤ l2OpNorm A := by
  open scoped Matrix.Norms.L2Operator in
  exact norm_nonneg A

theorem frobNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ frobNorm A := by
  open scoped Matrix.Norms.Frobenius in
  exact norm_nonneg A

/-- The squared Frobenius norm equals the sum of squared matrix entries. -/
theorem frobNorm_sq_eq_sum {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobNorm A ^ 2 = ∑ i : m, ∑ j : n, (A i j) ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  rw [frobNorm_def, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp [Real.norm_eq_abs, sq_abs]

theorem l2OpNorm_eq_opNorm_toEuclideanCLM {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) :
    l2OpNorm A = ‖A.toEuclideanLin.toContinuousLinearMap‖ := by
  open scoped Matrix.Norms.L2Operator in
  exact Matrix.l2_opNorm_def A

theorem l2OpNorm_add_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A B : Matrix m n ℝ) : l2OpNorm (A + B) ≤ l2OpNorm A + l2OpNorm B := by
  open scoped Matrix.Norms.L2Operator in
  exact norm_add_le A B

theorem l2OpNorm_sub_rev {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A B : Matrix m n ℝ) : l2OpNorm (A - B) = l2OpNorm (B - A) := by
  open scoped Matrix.Norms.L2Operator in
  exact norm_sub_rev A B

theorem l2OpNorm_mul_le {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq n] [DecidableEq p] (A : Matrix m n ℝ) (B : Matrix n p ℝ) :
    l2OpNorm (A * B) ≤ l2OpNorm A * l2OpNorm B := by
  open scoped Matrix.Norms.L2Operator in
  exact Matrix.l2_opNorm_mul A B

theorem l2OpNorm_smul_one_le {m : Type*} [Fintype m] [DecidableEq m] (c : ℝ) :
    l2OpNorm (c • (1 : Matrix m m ℝ)) ≤ |c| := by
  open scoped Matrix.Norms.L2Operator in
  calc ‖c • (1 : Matrix m m ℝ)‖
      = |c| * ‖(1 : Matrix m m ℝ)‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ |c| * 1 := mul_le_mul_of_nonneg_left Matrix.l2_opNorm_one_le (abs_nonneg c)
    _ = |c| := mul_one _

theorem l2OpNorm_transpose {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) : l2OpNorm Aᵀ = l2OpNorm A := by
  rw [l2OpNorm_def, l2OpNorm_def]
  open scoped Matrix.Norms.L2Operator in
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose A

theorem l2OpNorm_kronecker_one_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m m ℝ) :
    l2OpNorm (A ⊗ₖ (1 : Matrix n n ℝ)) ≤ l2OpNorm A := by
  open scoped Matrix.Norms.L2Operator in
  calc ‖A ⊗ₖ (1 : Matrix n n ℝ)‖
      = ‖A‖ * ‖(1 : Matrix n n ℝ)‖ := Matrix.l2_opNorm_kronecker A (1 : Matrix n n ℝ)
    _ ≤ ‖A‖ * 1 := mul_le_mul_of_nonneg_left Matrix.l2_opNorm_one_le (norm_nonneg A)
    _ = ‖A‖ := mul_one _

theorem l2OpNorm_one_kronecker_le {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq m] [DecidableEq p] (B : Matrix n p ℝ) :
    l2OpNorm ((1 : Matrix m m ℝ) ⊗ₖ B) ≤ l2OpNorm B := by
  open scoped Matrix.Norms.L2Operator in
  calc ‖(1 : Matrix m m ℝ) ⊗ₖ B‖
      = ‖(1 : Matrix m m ℝ)‖ * ‖B‖ := Matrix.l2_opNorm_kronecker (1 : Matrix m m ℝ) B
    _ ≤ 1 * ‖B‖ := mul_le_mul_of_nonneg_right Matrix.l2_opNorm_one_le (norm_nonneg B)
    _ = ‖B‖ := one_mul _

theorem l2OpNorm_le_frobNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : l2OpNorm A ≤ frobNorm A := by
  open scoped Matrix.Norms.L2Operator in
  have h : ‖A‖ ≤ @Norm.norm (Matrix m n ℝ) Matrix.frobeniusNormedAddCommGroup.toNorm A := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (frobNorm_nonneg A) fun v ↦ ?_
    have hsq : ‖A.toEuclideanLin v‖ ^ 2 ≤ (frobNorm A * ‖v‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, frobNorm_sq_eq_sum, EuclideanSpace.norm_sq_eq,
        Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hcoord : (A.toEuclideanLin v).ofLp i = ∑ j : n, A i j * v.ofLp j := by
        simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      rw [hcoord, Real.norm_eq_abs, sq_abs]
      simpa only [Real.norm_eq_abs, sq_abs] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j : n ↦ A i j) (fun j : n ↦ v.ofLp j)
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (frobNorm_nonneg A) (norm_nonneg v))).mp hsq
  exact h

theorem frobNorm_neg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobNorm (-A) = frobNorm A := by
  open scoped Matrix.Norms.Frobenius in
  exact norm_neg A

theorem frobNorm_add_le {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  open scoped Matrix.Norms.Frobenius in
  exact norm_add_le A B

theorem frobNorm_transpose {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobNorm Aᵀ = frobNorm A := by
  open scoped Matrix.Norms.Frobenius in
  exact Matrix.frobenius_norm_transpose A

/-- Left spectral-to-Frobenius submultiplicativity: `‖M * X‖_F ≤ ‖M‖_op * ‖X‖_F`. -/
theorem frobenius_norm_mul_le_l2_opNorm_mul_frobenius {m n p : Type*} [Fintype m] [Fintype n]
    [Fintype p] [DecidableEq n] (M : Matrix m n ℝ) (X : Matrix n p ℝ) :
    frobNorm (M * X) ≤ l2OpNorm M * frobNorm X := by
  rw [l2OpNorm_eq_opNorm_toEuclideanCLM]
  exact Matrix.frobenius_norm_mul_le_opNorm_mul M X

/-- Right spectral-to-Frobenius submultiplicativity: `‖X * N‖_F ≤ ‖X‖_F * ‖N‖_op`. -/
theorem frobenius_norm_mul_le_frobenius_mul_l2_opNorm {m n p : Type*} [Fintype m] [Fintype n]
    [Fintype p] [DecidableEq p] (X : Matrix m n ℝ) (N : Matrix n p ℝ) :
    frobNorm (X * N) ≤ frobNorm X * l2OpNorm N := by
  rw [l2OpNorm_eq_opNorm_toEuclideanCLM, mul_comm]
  exact Matrix.frobenius_norm_mul_le_mul_opNorm X N

/-- Kronecker left multiplication preserves the operator-to-Frobenius bound:
`‖(M ⊗ₖ I) * X‖_F ≤ ‖M‖_op * ‖X‖_F`. -/
theorem frobenius_norm_kronecker_one_mul_le {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq m] [DecidableEq n] (M : Matrix m m ℝ) (X : Matrix (m × n) p ℝ) :
    frobNorm ((M ⊗ₖ (1 : Matrix n n ℝ)) * X) ≤ l2OpNorm M * frobNorm X :=
  (frobenius_norm_mul_le_l2_opNorm_mul_frobenius (M ⊗ₖ (1 : Matrix n n ℝ)) X).trans
    (mul_le_mul_of_nonneg_right (l2OpNorm_kronecker_one_le M) (frobNorm_nonneg X))

/-- Kronecker `(I ⊗ₖ B)` left multiplication satisfies
`‖(I ⊗ₖ B) * X‖_F ≤ ‖B‖_op * ‖X‖_F`. -/
theorem frobenius_norm_one_kronecker_mul_le {m n p q : Type*} [Fintype m] [Fintype n]
    [Fintype p] [Fintype q] [DecidableEq m] [DecidableEq p]
    (B : Matrix n p ℝ) (X : Matrix (m × p) q ℝ) :
    frobNorm (((1 : Matrix m m ℝ) ⊗ₖ B) * X) ≤ l2OpNorm B * frobNorm X :=
  (frobenius_norm_mul_le_l2_opNorm_mul_frobenius ((1 : Matrix m m ℝ) ⊗ₖ B) X).trans
    (mul_le_mul_of_nonneg_right (l2OpNorm_one_kronecker_le B) (frobNorm_nonneg X))

/-- A coercive square matrix `‖A v‖ ≥ α ‖v‖` (`α > 0`) is invertible (`IsUnit A.det`). -/
theorem isUnit_det_of_coercive {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) {α : ℝ} (hα : 0 < α)
    (hcoerc : ∀ v : EuclideanSpace ℝ m, α * ‖v‖ ≤ ‖A.toEuclideanLin v‖) :
    IsUnit A.det := by
  have hinj : Function.Injective A.toEuclideanLin := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hle : α * ‖v‖ ≤ 0 := by
      simpa [hv] using hcoerc v
    have hv0 : ‖v‖ ≤ 0 := nonpos_of_mul_nonpos_right hle hα
    exact norm_eq_zero.mp (le_antisymm hv0 (norm_nonneg v))
  have hinj_lin : Function.Injective (Matrix.toLin' A) := by
    intro x y hxy
    have hv : A.toEuclideanLin (WithLp.toLp 2 x) = A.toEuclideanLin (WithLp.toLp 2 y) := by
      ext i
      simpa [Matrix.toLpLin_apply, Matrix.toLin'_apply] using congrFun hxy i
    have heq := hinj hv
    ext i
    simpa using congrArg (fun w : EuclideanSpace ℝ m ↦ w.ofLp i) heq
  have hdet0 : A.det ≠ 0 := by
    intro h0
    rw [← LinearMap.det_toLin'] at h0
    have hker := LinearMap.bot_lt_ker_of_det_eq_zero h0
    obtain ⟨x, hxker, hxne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker.ne'
    exact hxne (hinj_lin (by simpa using hxker))
  exact isUnit_iff_ne_zero.mpr hdet0

/-- A coercive square matrix `‖A v‖ ≥ α ‖v‖` (`α > 0`) satisfies `‖A⁻¹‖_op ≤ α⁻¹`. -/
theorem l2_opNorm_inv_le_of_coercive {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) {α : ℝ} (hα : 0 < α)
    (hcoerc : ∀ v : EuclideanSpace ℝ m, α * ‖v‖ ≤ ‖A.toEuclideanLin v‖) :
    l2OpNorm A⁻¹ ≤ α⁻¹ := by
  have hunit : IsUnit A.det := isUnit_det_of_coercive A hα hcoerc
  rw [l2OpNorm_eq_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hα.le) fun y ↦ ?_
  have hmul : A.toEuclideanLin (A⁻¹.toEuclideanLin y) = y := by
    ext i
    have h1 : (A * A⁻¹) *ᵥ y.ofLp = y.ofLp := by
      rw [Matrix.mul_nonsing_inv A hunit, Matrix.one_mulVec]
    simpa [Matrix.toLpLin_apply, Matrix.mulVec_mulVec] using congrFun h1 i
  have hle := hcoerc (A⁻¹.toEuclideanLin y)
  rw [hmul] at hle
  have hle' : ‖A⁻¹.toEuclideanLin y‖ ≤ α⁻¹ * ‖y‖ := by
    rw [inv_mul_eq_div, le_div_iff₀' hα]
    exact hle
  simpa using hle'

/-- Matrix resolvent identity for invertible matrices:
`M₁⁻¹ - M₂⁻¹ = M₁⁻¹ * (M₂ - M₁) * M₂⁻¹`. -/
theorem nonsing_inv_sub_nonsing_inv {m : Type*} [Fintype m] [DecidableEq m]
    (M₁ M₂ : Matrix m m ℝ) (h₁ : IsUnit M₁.det) (h₂ : IsUnit M₂.det) :
    M₁⁻¹ - M₂⁻¹ = M₁⁻¹ * (M₂ - M₁) * M₂⁻¹ := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc M₁⁻¹ M₂ M₂⁻¹,
    Matrix.mul_nonsing_inv M₂ h₂, Matrix.mul_one, Matrix.nonsing_inv_mul M₁ h₁, Matrix.one_mul]

/-- Norm bound on the difference of inverses:
`‖M₁⁻¹ - M₂⁻¹‖_op ≤ ‖M₁⁻¹‖_op * ‖M₁ - M₂‖_op * ‖M₂⁻¹‖_op`. -/
theorem l2_opNorm_inv_sub_inv_le {m : Type*} [Fintype m] [DecidableEq m]
    (M₁ M₂ : Matrix m m ℝ) (h₁ : IsUnit M₁.det) (h₂ : IsUnit M₂.det) :
    l2OpNorm (M₁⁻¹ - M₂⁻¹) ≤ l2OpNorm M₁⁻¹ * l2OpNorm (M₁ - M₂) * l2OpNorm M₂⁻¹ := by
  rw [nonsing_inv_sub_nonsing_inv M₁ M₂ h₁ h₂]
  calc l2OpNorm (M₁⁻¹ * (M₂ - M₁) * M₂⁻¹)
      ≤ l2OpNorm (M₁⁻¹ * (M₂ - M₁)) * l2OpNorm M₂⁻¹ := l2OpNorm_mul_le _ _
    _ ≤ (l2OpNorm M₁⁻¹ * l2OpNorm (M₂ - M₁)) * l2OpNorm M₂⁻¹ :=
        mul_le_mul_of_nonneg_right (l2OpNorm_mul_le _ _) (l2OpNorm_nonneg _)
    _ = l2OpNorm M₁⁻¹ * l2OpNorm (M₁ - M₂) * l2OpNorm M₂⁻¹ := by
        rw [l2OpNorm_sub_rev M₂ M₁]

/-- Left distributivity of the real Kronecker product over subtraction. -/
theorem sub_kronecker_real {r c p q : Type*}
    (A₁ A₂ : Matrix r c ℝ) (B : Matrix p q ℝ) :
    (A₁ - A₂) ⊗ₖ B = A₁ ⊗ₖ B - A₂ ⊗ₖ B := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [Matrix.kroneckerMap_apply, sub_mul]

/-- Right distributivity of the real Kronecker product over subtraction. -/
theorem kronecker_sub_real {r c p q : Type*}
    (A : Matrix r c ℝ) (B₁ B₂ : Matrix p q ℝ) :
    A ⊗ₖ (B₁ - B₂) = A ⊗ₖ B₁ - A ⊗ₖ B₂ := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [Matrix.kroneckerMap_apply, mul_sub]

/-- Frobenius norm of a constant `(Unit × Unit) × Unit` real matrix. -/
theorem frobNorm_unitProd_const (c : ℝ) :
    frobNorm (Matrix.of fun (_ : Unit × Unit) (_ : Unit) ↦ c) = |c| := by
  have hsq : frobNorm (Matrix.of fun (_ : Unit × Unit) (_ : Unit) ↦ c) ^ 2 = |c| ^ 2 := by
    rw [frobNorm_sq_eq_sum]
    simp
  exact (sq_eq_sq₀ (frobNorm_nonneg _) (abs_nonneg c)).mp hsq

end NormHelpers

/-! ### 2. Diagonal-Regularization Coercivity -/

section RegularizedCoercivity

/-- General accretive coercivity under diagonal regularization:
if `‖A v‖ ≥ α₁ ‖v‖` (`α₁ ≥ 0`), `⟪v, A v⟫ ≥ 0` for all `v`, and `ε ≥ 0`, then
`‖(A + ε I) v‖ ≥ √(α₁² + ε²) ‖v‖`. -/
theorem coercive_add_smul_one_general {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) {α₁ ε : ℝ}
    (hα₁ : 0 ≤ α₁) (hε : 0 ≤ ε)
    (hcoerc : ∀ v : EuclideanSpace ℝ m, α₁ * ‖v‖ ≤ ‖A.toEuclideanLin v‖)
    (hacc : ∀ v : EuclideanSpace ℝ m, 0 ≤ ⟪v, A.toEuclideanLin v⟫_ℝ) :
    ∀ v : EuclideanSpace ℝ m,
      Real.sqrt (α₁ ^ 2 + ε ^ 2) * ‖v‖ ≤ ‖(A + ε • (1 : Matrix m m ℝ)).toEuclideanLin v‖ := by
  intro v
  have hact : (A + ε • (1 : Matrix m m ℝ)).toEuclideanLin v = A.toEuclideanLin v + ε • v := by
    ext i
    simp [Matrix.toLpLin_apply]
  rw [hact]
  have hsq : (Real.sqrt (α₁ ^ 2 + ε ^ 2) * ‖v‖) ^ 2 ≤ ‖A.toEuclideanLin v + ε • v‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), norm_add_sq_real, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hε, mul_pow, inner_smul_right, real_inner_comm]
    have h1 : α₁ ^ 2 * ‖v‖ ^ 2 ≤ ‖A.toEuclideanLin v‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg hα₁ (norm_nonneg v)) (hcoerc v) 2
    have h2 : 0 ≤ 2 * (ε * ⟪v, A.toEuclideanLin v⟫_ℝ) := by
      have := hacc v
      positivity
    nlinarith
  exact (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg v)) (norm_nonneg _)).mp hsq

/-- Symmetric positive semidefinite coercivity under diagonal regularization:
if `A` is symmetric (`A.IsSymm`), `‖A v‖ ≥ α₁ ‖v‖` (`α₁ ≥ 0`), `⟪v, A v⟫ ≥ 0` for all `v`,
and `ε ≥ 0`, then `‖(A + ε I) v‖ ≥ (α₁ + ε) ‖v‖`. -/
theorem coercive_add_smul_one_of_symm {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) {α₁ ε : ℝ}
    (hα₁ : 0 ≤ α₁) (hε : 0 ≤ ε)
    (hsymm : A.IsSymm)
    (hcoerc : ∀ v : EuclideanSpace ℝ m, α₁ * ‖v‖ ≤ ‖A.toEuclideanLin v‖)
    (hacc : ∀ v : EuclideanSpace ℝ m, 0 ≤ ⟪v, A.toEuclideanLin v⟫_ℝ) :
    ∀ v : EuclideanSpace ℝ m,
      (α₁ + ε) * ‖v‖ ≤ ‖(A + ε • (1 : Matrix m m ℝ)).toEuclideanLin v‖ := by
  have hH : A.IsHermitian := by
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  -- Every eigenvalue `μ_i` satisfies `μ_i ≥ 0` (from `hacc`) and `|μ_i| ≥ α₁` (from `hcoerc`),
  -- hence `μ_i ≥ α₁` and `μ_i + ε ≥ α₁ + ε`.
  have heig : ∀ i : m, α₁ ≤ hH.eigenvalues i := by
    intro i
    let u : EuclideanSpace ℝ m := hH.eigenvectorBasis i
    have hu_norm : ‖u‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
    have hAu : A.toEuclideanLin u = (hH.eigenvalues i) • u := by
      simpa [u] using hH.mulVec_eigenvectorBasis i |> fun h ↦ by
        ext j
        simpa [Matrix.toLpLin_apply, u] using congrFun h j
    have hnonneg : 0 ≤ hH.eigenvalues i := by
      have h0 := hacc u
      rw [hAu, inner_smul_right, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one] at h0
      exact h0
    have hge := hcoerc u
    rw [hAu, norm_smul, hu_norm, mul_one, mul_one, Real.norm_eq_abs,
      abs_of_nonneg hnonneg] at hge
    exact hge
  intro v
  have hact : (A + ε • (1 : Matrix m m ℝ)).toEuclideanLin v = A.toEuclideanLin v + ε • v := by
    ext i
    simp [Matrix.toLpLin_apply]
  rw [hact]
  have hsq : ((α₁ + ε) * ‖v‖) ^ 2 ≤ ‖A.toEuclideanLin v + ε • v‖ ^ 2 := by
    rw [mul_pow, ← hH.eigenvectorBasis.repr.norm_map v, ← hH.eigenvectorBasis.repr.norm_map
      (A.toEuclideanLin v + ε • v)]
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hcoord :
        (hH.eigenvectorBasis.repr (A.toEuclideanLin v + ε • v)).ofLp i =
          (hH.eigenvalues i + ε) * (hH.eigenvectorBasis.repr v).ofLp i := by
      rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply,
        inner_add_right, inner_smul_right]
      have hinnerA : ⟪hH.eigenvectorBasis i, A.toEuclideanLin v⟫_ℝ =
          hH.eigenvalues i * ⟪hH.eigenvectorBasis i, v⟫_ℝ := by
        have hAu : A.toEuclideanLin (hH.eigenvectorBasis i) =
            (hH.eigenvalues i) • hH.eigenvectorBasis i := by
          ext j
          simpa [Matrix.toLpLin_apply] using congrFun (hH.mulVec_eigenvectorBasis i) j
        calc ⟪hH.eigenvectorBasis i, A.toEuclideanLin v⟫_ℝ
            = ⟪Aᵀ.toEuclideanLin (hH.eigenvectorBasis i), v⟫_ℝ := by
                rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
                  Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
          _ = ⟪A.toEuclideanLin (hH.eigenvectorBasis i), v⟫_ℝ := by rw [hsymm.eq]
          _ = ⟪(hH.eigenvalues i) • hH.eigenvectorBasis i, v⟫_ℝ := by rw [hAu]
          _ = hH.eigenvalues i * ⟪hH.eigenvectorBasis i, v⟫_ℝ := by rw [inner_smul_left]; simp
      rw [hinnerA]
      ring
    rw [hcoord, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow]
    have hμ : α₁ + ε ≤ hH.eigenvalues i + ε := by linarith [heig i]
    have hsqμ : (α₁ + ε) ^ 2 ≤ (hH.eigenvalues i + ε) ^ 2 :=
      pow_le_pow_left₀ (add_nonneg hα₁ hε) hμ 2
    exact mul_le_mul_of_nonneg_right hsqμ (sq_nonneg _)
  exact (sq_le_sq₀ (mul_nonneg (add_nonneg hα₁ hε) (norm_nonneg v)) (norm_nonneg _)).mp hsq

/-- Skew-symmetric counterexample showing that the diagonal-regularization coercivity upgrade
`‖Ã v‖ ≥ α₁ ‖v‖ ∧ vᵀ Ã v ≥ 0 ⟹ ‖(Ã + ε I) v‖ ≥ (α₁ + ε) ‖v‖` fails without symmetry:
for `Ã = !![0, -1; 1, 0]` and `α₁ = ε = 1`, `‖Ã v‖ = ‖v‖` and `vᵀ Ã v = 0 ≥ 0` for all
`v ∈ ℝ²`, yet `‖(Ã + I) e₀‖ = √2 < 2 = (1 + 1) ‖e₀‖`. -/
theorem coercive_add_smul_one_nonsym_counterexample :
    let A_tilde : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0
    (∀ v : EuclideanSpace ℝ (Fin 2), 1 * ‖v‖ ≤ ‖A_tilde.toEuclideanLin v‖) ∧
    (∀ v : EuclideanSpace ℝ (Fin 2), 0 ≤ ⟪v, A_tilde.toEuclideanLin v⟫_ℝ) ∧
    ∃ v : EuclideanSpace ℝ (Fin 2),
      ‖(A_tilde + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin v‖ <
        (1 + 1) * ‖v‖ := by
  intro A_tilde
  have hact : ∀ v : EuclideanSpace ℝ (Fin 2),
      (A_tilde.toEuclideanLin v).ofLp 0 = -v.ofLp 1 ∧
      (A_tilde.toEuclideanLin v).ofLp 1 = v.ofLp 0 := by
    intro v
    constructor <;> simp [A_tilde, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  refine ⟨?_, ?_, ?_⟩
  · intro v
    have hsq : ‖A_tilde.toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two,
        (hact v).1, (hact v).2]
      simp [Real.norm_eq_abs, sq_abs]
      ring
    have heq : ‖A_tilde.toEuclideanLin v‖ = ‖v‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    rw [heq, one_mul]
  · intro v
    rw [PiLp.inner_apply, Fin.sum_univ_two, (hact v).1, (hact v).2]
    simp [RCLike.inner_apply]
    linarith
  · refine ⟨PiLp.single 2 (0 : Fin 2) (1 : ℝ), ?_⟩
    set v : EuclideanSpace ℝ (Fin 2) := PiLp.single 2 (0 : Fin 2) (1 : ℝ)
    have hv_norm : ‖v‖ = 1 := by simp [v, PiLp.norm_single]
    have hv0 : v.ofLp 0 = 1 := by simp [v]
    have hv1 : v.ofLp 1 = 0 := by simp [v]
    have hsq : ‖(A_tilde + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin v‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have h0 : ((A_tilde + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin v).ofLp 0 =
          1 := by
        simp [A_tilde, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, hv0, hv1]
      have h1 : ((A_tilde + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin v).ofLp 1 =
          1 := by
        simp [A_tilde, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, hv0, hv1]
      rw [h0, h1]
      norm_num
    rw [hv_norm]
    have hlt : ‖(A_tilde + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin v‖ ^ 2 <
        ((1 + 1) * 1 : ℝ) ^ 2 := by
      rw [hsq]
      norm_num
    nlinarith [norm_nonneg ((A_tilde + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin v)]

end RegularizedCoercivity

end Papers.arxiv_2205_02329

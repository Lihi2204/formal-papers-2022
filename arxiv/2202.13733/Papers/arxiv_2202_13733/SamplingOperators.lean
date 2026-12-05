module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaspard Beugnot, Julien Mairal, Alessandro
   Rudi, "On the Benefits of Large Learning Rates for Kernel Methods", arXiv:2202.13733 (v1),
   https://arxiv.org/abs/2202.13733. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Papers.arxiv_2202_13733.Defs

/-!
# RKHS Sampling Operators, Empirical Covariance, and Dual Gradient Dynamics

RKHS feature maps, kernel Gram matrices, empirical covariance and sampling operators, square
completion for kernel ridge regression, dual `ℝ^n` gradient descent recurrences, and spectral filter
residuals for `arXiv:2202.13733v1` under standard Lean axioms.

## Main declarations
- `rkhsFeature`, `kernelMatrix`, `posSemidef_kernelMatrix`, `rkhsEmpiricalRisk`, `empiricalCovOp`,
  `isPositive_empiricalCovOp`, `opNormSq_empiricalCovOp`, `sampleSpan`,
  `mapsTo_empiricalCovOp_sampleSpan`: RKHS feature map, Gram matrix, risk, covariance, and `H_n`.
- `samplingOp`, `samplingOp_adjoint_apply`, `samplingOp_adjoint_comp_samplingOp`,
  `samplingOp_comp_samplingOp_adjoint`, `eigenvector_kernelMatrix_of_empiricalCovOp`,
  `eq_sqrt_smul_samplingOp_adjoint_iff`: `Ŝ`, `Ŝ*`, `T = Ŝ* Ŝ`, `K / n = Ŝ Ŝ*`, and `α ↔ θ`.
- `posDef_regKernelMatrix`, `isSPD_empiricalCovOp_add_smul_id`, `rkhsRegMinimizer`,
  `rkhsRegMinVal`, `rkhsEmpiricalRisk_eq_empiricalLoss`, `rkhsUnregMinimizer`,
  `rkhsEmpiricalRisk_zero_eq_empiricalLoss`: quadratic rewrite for `λ > 0` and `λ = 0`.
- `empiricalQuadLoss_eq_dual_norm_sq`, `half_norm_sub_sq_eq_dual_inner`, `dualTrainGdStep`,
  `dualTrainGdStep_iterate_sub_eq`, `dualHilbertGdStep`, `dualHilbertGdStep_iterate_sub_eq`,
  `spectralFilterOp`, `inner_spectralFilterOp_sub_ambientEigenvec`: dual `ℝ^n` losses, dual GD
  recurrences, and spectral filter residual identity.

## Source correspondence
- `arXiv:2202.13733v1`, `main.tex` (`\label{eq:def_empirical_risk}`,
  `\label{eq:def_empirical_covariance}`, `\label{eq:def_empirical_risk_quadratic}`);
  `sections/useful_operators.tex` (`\label{sec:appendix_operators}`,
  `\label{eq:relation_alpha_theta}`); `sections/appendix.tex`
  (`\label{sec:appendix_comparison_spectral_filters}`,
  `\label{sec:appendix_gradient_descent_in_practice}`,
  `\label{eq:in_practice_gradient_updates_train_loss}`,
  `\label{eq:in_practice_gradient_updates_hilbert}`).

## Formalization notes
1. **Regularized quadratic operator (`main.tex` `\label{eq:def_empirical_risk_quadratic}`, line 479,
   `arXiv:2202.13733v1`)**: Writes `(1 / 2) ‖θ - θ̂‖_T² + L̂*` with `L̂*` depending on `λ` via
   `(K / n + λ I_n)⁻¹`; for `λ > 0`, matching `rkhsEmpiricalRisk` requires `T + λ I_H`
   (`rkhsEmpiricalRisk_eq_empiricalLoss`), reducing to `T` with `L̂* = 0` when `λ = 0`.
-/

public section
open scoped InnerProductSpace Matrix
namespace Papers.arxiv_2202_13733

section EmpiricalRiskDef
variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H X ℝ]
/-- Regularized RKHS empirical square-loss risk on `H`. -/
noncomputable def rkhsEmpiricalRisk {n : ℕ} (x : Fin n → X) (y : Fin n → ℝ) (lam : ℝ) (θ : H) :
    ℝ := (1 / (n : ℝ)) * ∑ i : Fin n, (1 / 2 : ℝ) * (θ (x i) - y i) ^ 2 + (lam / 2) * ‖θ‖ ^ 2
/-- Definitional unfolding of `rkhsEmpiricalRisk`. -/
theorem rkhsEmpiricalRisk_def {n : ℕ} (x : Fin n → X) (y : Fin n → ℝ) (lam : ℝ) (θ : H) :
    rkhsEmpiricalRisk x y lam θ = (1 / (n : ℝ)) *
      ∑ i : Fin n, (1 / 2 : ℝ) * (θ (x i) - y i) ^ 2 + (lam / 2) * ‖θ‖ ^ 2 := by rfl
end EmpiricalRiskDef

section RKHSFeatureAndOperators
variable {X : Type*} (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ]
/-- Canonical RKHS feature vector `φ(x) = K_x ∈ H` representing point evaluation at `x : X`. -/
noncomputable def rkhsFeature (x : X) : H := RKHS.kerFun H x (1 : ℝ)
/-- Empirical kernel Gram matrix `K_{i,j} = ⟪rkhsFeature H (x i), rkhsFeature H (x j)⟫_ℝ`. -/
noncomputable def kernelMatrix {n : ℕ} (x : Fin n → X) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ⟪rkhsFeature H (x i), rkhsFeature H (x j)⟫_ℝ
/-- Empirical covariance operator `(1 / n) • ∑ i, φ(x_i) ⊗ φ(x_i)` on `H`. -/
noncomputable def empiricalCovOp {n : ℕ} (x : Fin n → X) : H →L[ℝ] H := (1 / (n : ℝ)) •
  ∑ i : Fin n, InnerProductSpace.rankOne ℝ (rkhsFeature H (x i)) (rkhsFeature H (x i))
/-- Finite-dimensional sample subspace `H_n = span_ℝ {φ(x_1), ..., φ(x_n)} ≤ H`. -/
noncomputable def sampleSpan {n : ℕ} (x : Fin n → X) : Submodule ℝ H :=
  Submodule.span ℝ (Set.range fun i : Fin n ↦ rkhsFeature H (x i))
/-- Empirical sampling operator `Ŝ : H →L[ℝ] EuclideanSpace ℝ (Fin n)`. -/
noncomputable def samplingOp {n : ℕ} (x : Fin n → X) : H →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (1 / √(n : ℝ)) • ∑ i : Fin n,
    InnerProductSpace.rankOne ℝ (EuclideanSpace.single i (1 : ℝ)) (rkhsFeature H (x i))
/-- Closed-form regularized RKHS empirical risk minimizer `(1 / √n) • Ŝ* ((K / n + λ I_n)⁻¹ y)`. -/
noncomputable def rkhsRegMinimizer {n : ℕ} (x : Fin n → X) (y : Fin n → ℝ) (lam : ℝ) : H :=
  (1 / √(n : ℝ)) • (samplingOp H x).adjoint
    (((1 / (n : ℝ)) • kernelMatrix H x + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹.toEuclideanLin
      (WithLp.toLp 2 y))
/-- Minimum regularized risk `(1 / (2 n)) * ⟪y, (I_n - (K / n) (K / n + λ I_n)⁻¹) y⟫_ℝ`. -/
noncomputable def rkhsRegMinVal {n : ℕ} (x : Fin n → X) (y : Fin n → ℝ) (lam : ℝ) : ℝ :=
  (1 / (2 * (n : ℝ))) * ⟪WithLp.toLp 2 y,
    ((1 : Matrix (Fin n) (Fin n) ℝ) - ((1 / (n : ℝ)) • kernelMatrix H x) *
      ((1 / (n : ℝ)) • kernelMatrix H x + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹).toEuclideanLin
        (WithLp.toLp 2 y)⟫_ℝ
/-- Unregularized RKHS empirical risk minimizer `θ̂_0 = √n • Ŝ* (K⁻¹ y)`. -/
noncomputable def rkhsUnregMinimizer {n : ℕ} (x : Fin n → X) (y : Fin n → ℝ) : H :=
  √(n : ℝ) • (samplingOp H x).adjoint ((kernelMatrix H x)⁻¹.toEuclideanLin (WithLp.toLp 2 y))

section RKHSTheorems
variable {H}
/-- Definitional unfolding of `rkhsFeature`. -/
theorem rkhsFeature_def (x : X) : rkhsFeature H x = RKHS.kerFun H x (1 : ℝ) := by rfl
/-- Left reproducing property `⟪rkhsFeature H x, θ⟫_ℝ = θ x`. -/
@[simp, grind =] theorem inner_rkhsFeature_left (x : X) (θ : H) :
    ⟪rkhsFeature H x, θ⟫_ℝ = θ x := by simp [rkhsFeature_def]
/-- Right reproducing property `⟪θ, rkhsFeature H x⟫_ℝ = θ x`. -/
@[simp, grind =] theorem inner_rkhsFeature_right (θ : H) (x : X) :
    ⟪θ, rkhsFeature H x⟫_ℝ = θ x := by rw [real_inner_comm, inner_rkhsFeature_left]
/-- Pointwise evaluation of `rkhsFeature H x` at `x'` via `RKHS.kernel`. -/
@[simp, grind =] theorem rkhsFeature_apply (x x' : X) :
    (rkhsFeature H x) x' = RKHS.kernel H x' x (1 : ℝ) := by rw [rkhsFeature_def, RKHS.kerFun_apply]
/-- Uniform pointwise evaluation bound `|θ x| ≤ C_K * ‖θ‖` from `‖rkhsFeature H x‖ ≤ C_K`. -/
theorem norm_eval_le_of_norm_rkhsFeature_le {C_K : ℝ} (hC : ∀ x : X, ‖rkhsFeature H x‖ ≤ C_K)
    (θ : H) (x : X) : |θ x| ≤ C_K * ‖θ‖ := by
  rw [← inner_rkhsFeature_left]
  exact (abs_real_inner_le_norm _ θ).trans (mul_le_mul_of_nonneg_right (hC x) (norm_nonneg θ))
/-- Definitional unfolding of `kernelMatrix`. -/
theorem kernelMatrix_def {n : ℕ} (x : Fin n → X) :
    kernelMatrix H x = Matrix.of fun i j ↦ ⟪rkhsFeature H (x i), rkhsFeature H (x j)⟫_ℝ := by rfl
/-- Entrywise evaluation of `kernelMatrix`. -/
@[simp, grind =] theorem kernelMatrix_apply {n : ℕ} (x : Fin n → X) (i j : Fin n) :
    kernelMatrix H x i j = ⟪rkhsFeature H (x i), rkhsFeature H (x j)⟫_ℝ := by rfl
/-- Symmetry of the empirical kernel Gram matrix `kernelMatrix H x`. -/
theorem isSymm_kernelMatrix {n : ℕ} (x : Fin n → X) : (kernelMatrix H x).IsSymm := by
  ext i j; rw [Matrix.transpose_apply, kernelMatrix_apply, kernelMatrix_apply, real_inner_comm]
/-- Positive semidefiniteness of the empirical kernel Gram matrix `kernelMatrix H x`. -/
theorem posSemidef_kernelMatrix {n : ℕ} (x : Fin n → X) : (kernelMatrix H x).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_kernelMatrix x)) fun v ↦ ?_
  have hquad : star v ⬝ᵥ (kernelMatrix H x *ᵥ v) =
      ⟪∑ i : Fin n, v i • rkhsFeature H (x i), ∑ j : Fin n, v j • rkhsFeature H (x j)⟫_ℝ := by
    rw [sum_inner]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_left, inner_sum]; simp only [star_trivial, conj_trivial, dotProduct,
      Matrix.mulVec, kernelMatrix_apply, inner_smul_right, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hquad, real_inner_self_eq_norm_sq]; exact sq_nonneg _
/-- Definitional unfolding of `empiricalCovOp`. -/
theorem empiricalCovOp_def {n : ℕ} (x : Fin n → X) : empiricalCovOp H x = (1 / (n : ℝ)) •
    ∑ i : Fin n, InnerProductSpace.rankOne ℝ (rkhsFeature H (x i)) (rkhsFeature H (x i)) := by rfl
/-- Evaluation of `empiricalCovOp H x` at `θ : H`. -/
@[simp, grind =] theorem empiricalCovOp_apply {n : ℕ} (x : Fin n → X) (θ : H) :
    empiricalCovOp H x θ = (1 / (n : ℝ)) • ∑ i : Fin n, θ (x i) • rkhsFeature H (x i) := by
  rw [empiricalCovOp_def, smul_apply, sum_apply]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
    rw [InnerProductSpace.rankOne_apply, inner_rkhsFeature_left]
/-- Self-adjointness of `empiricalCovOp H x`. -/
theorem isSelfAdjoint_empiricalCovOp {n : ℕ} (x : Fin n → X) :
    IsSelfAdjoint (empiricalCovOp H x) := by
  rw [empiricalCovOp_def, IsSelfAdjoint, star_smul, star_sum, star_trivial]
  simp [ContinuousLinearMap.star_eq_adjoint]
/-- Quadratic form identity `opNormSq (empiricalCovOp H x) θ = (1 / n) * ∑ i, (θ (x i)) ^ 2`. -/
theorem opNormSq_empiricalCovOp {n : ℕ} (x : Fin n → X) (θ : H) :
    opNormSq (empiricalCovOp H x) θ = (1 / (n : ℝ)) * ∑ i : Fin n, (θ (x i)) ^ 2 := by
  rw [opNormSq_def, empiricalCovOp_apply, inner_smul_right, inner_sum]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_smul_right, inner_rkhsFeature_right, sq]
/-- Positive semidefiniteness of `empiricalCovOp H x` as a continuous linear operator on `H`. -/
theorem isPositive_empiricalCovOp {n : ℕ} (x : Fin n → X) : (empiricalCovOp H x).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff']; refine ⟨isSelfAdjoint_empiricalCovOp x, fun θ ↦ ?_⟩
  rw [real_inner_comm, ← opNormSq_def, opNormSq_empiricalCovOp]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
/-- Definitional unfolding of `sampleSpan`. -/
theorem sampleSpan_def {n : ℕ} (x : Fin n → X) :
    sampleSpan H x = Submodule.span ℝ (Set.range fun i : Fin n ↦ rkhsFeature H (x i)) := by rfl
/-- Finite dimensionality of `sampleSpan H x`. -/
instance instFiniteDimensionalSampleSpan {n : ℕ} (x : Fin n → X) :
    FiniteDimensional ℝ (sampleSpan H x) := by
  rw [sampleSpan_def]; exact FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
/-- Each sample feature vector `rkhsFeature H (x i)` belongs to `sampleSpan H x`. -/
theorem rkhsFeature_mem_sampleSpan {n : ℕ} (x : Fin n → X) (i : Fin n) :
    rkhsFeature H (x i) ∈ sampleSpan H x := by
  rw [sampleSpan_def]; exact Submodule.subset_span ⟨i, rfl⟩
/-- Every value `empiricalCovOp H x θ` lies in `sampleSpan H x`. -/
theorem empiricalCovOp_mem_sampleSpan {n : ℕ} (x : Fin n → X) (θ : H) :
    empiricalCovOp H x θ ∈ sampleSpan H x := by
  rw [empiricalCovOp_apply]; exact (sampleSpan H x).smul_mem _ ((sampleSpan H x).sum_mem fun i _ ↦
    (sampleSpan H x).smul_mem _ (rkhsFeature_mem_sampleSpan x i))
/-- Invariance of `sampleSpan H x` under `empiricalCovOp H x`. -/
theorem mapsTo_empiricalCovOp_sampleSpan {n : ℕ} (x : Fin n → X) :
    ∀ v ∈ sampleSpan H x, empiricalCovOp H x v ∈ sampleSpan H x :=
  fun v _ ↦ empiricalCovOp_mem_sampleSpan x v
/-- Definitional unfolding of `samplingOp`. -/
theorem samplingOp_def {n : ℕ} (x : Fin n → X) : samplingOp H x = (1 / √(n : ℝ)) • ∑ i : Fin n,
    InnerProductSpace.rankOne ℝ (EuclideanSpace.single i (1 : ℝ)) (rkhsFeature H (x i)) := by rfl
/-- Coordinate evaluation `(samplingOp H x f) i = (1 / √n) * f (x i)`. -/
@[simp, grind =] theorem samplingOp_apply {n : ℕ} (x : Fin n → X) (f : H) (i : Fin n) :
    samplingOp H x f i = (1 / √(n : ℝ)) * f (x i) := by
  rw [samplingOp_def, smul_apply, sum_apply]; simp [Pi.single_apply]
/-- Inner-product coordinate form `(samplingOp H x f) i = (1 / √n) * ⟪f, rkhsFeature H (x i)⟫_ℝ`. -/
theorem samplingOp_apply_inner {n : ℕ} (x : Fin n → X) (f : H) (i : Fin n) :
    samplingOp H x f i = (1 / √(n : ℝ)) * ⟪f, rkhsFeature H (x i)⟫_ℝ := by
  rw [samplingOp_apply, inner_rkhsFeature_right]
/-- Exact formula `(samplingOp H x).adjoint α = (1 / √n) • ∑ i, α i • φ(x_i)` for `Ŝ*`. -/
@[simp, grind =] theorem samplingOp_adjoint_apply {n : ℕ} (x : Fin n → X)
    (α : EuclideanSpace ℝ (Fin n)) :
    (samplingOp H x).adjoint α = (1 / √(n : ℝ)) • ∑ i : Fin n, α i • rkhsFeature H (x i) := by
  apply ext_inner_left ℝ; intro θ
  rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, inner_smul_right, inner_sum,
    Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [samplingOp_apply, RCLike.inner_apply, conj_trivial, inner_smul_right,
    inner_rkhsFeature_right]; ring
/-- The range of `(samplingOp H x).adjoint` lies inside `sampleSpan H x`. -/
theorem samplingOp_adjoint_mem_sampleSpan {n : ℕ} (x : Fin n → X) (α : EuclideanSpace ℝ (Fin n)) :
    (samplingOp H x).adjoint α ∈ sampleSpan H x := by
  rw [samplingOp_adjoint_apply]; exact (sampleSpan H x).smul_mem _ ((sampleSpan H x).sum_mem
    fun i _ ↦ (sampleSpan H x).smul_mem _ (rkhsFeature_mem_sampleSpan x i))
private lemma one_div_sqrt_nat_mul_self (n : ℕ) :
    (1 / √(n : ℝ)) * (1 / √(n : ℝ)) = 1 / (n : ℝ) := by
  rw [div_mul_div_comm, one_mul, ← sq, Real.sq_sqrt (Nat.cast_nonneg n)]
/-- Operator factorization `Ŝ* ∘L Ŝ = empiricalCovOp H x` (`T = Ŝ* Ŝ`). -/
theorem samplingOp_adjoint_comp_samplingOp {n : ℕ} (x : Fin n → X) :
    (samplingOp H x).adjoint.comp (samplingOp H x) = empiricalCovOp H x := by
  ext θ; rw [ContinuousLinearMap.comp_apply, samplingOp_adjoint_apply, empiricalCovOp_apply]
  simp_rw [samplingOp_apply, mul_smul, ← Finset.smul_sum, smul_smul, one_div_sqrt_nat_mul_self]
/-- Dual factorization `Ŝ (Ŝ* α) = (1 / n) • K α` (`K / n = Ŝ Ŝ*`). -/
theorem samplingOp_comp_samplingOp_adjoint {n : ℕ} (x : Fin n → X)
    (α : EuclideanSpace ℝ (Fin n)) :
    samplingOp H x ((samplingOp H x).adjoint α) =
      (1 / (n : ℝ)) • (kernelMatrix H x).toEuclideanLin α := by
  ext i
  have hval : ((samplingOp H x).adjoint α) (x i) =
      (1 / √(n : ℝ)) * ∑ j : Fin n, kernelMatrix H x i j * α j := by
    rw [← inner_rkhsFeature_left, samplingOp_adjoint_apply, inner_smul_right, inner_sum]; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [inner_smul_right, kernelMatrix_apply, mul_comm]
  rw [samplingOp_apply, hval, ← mul_assoc, one_div_sqrt_nat_mul_self]
  simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
/-- Intertwining identity `T (Ŝ* α) = Ŝ* ((1 / n) • K α)` between `empiricalCovOp` and `K / n`. -/
theorem empiricalCovOp_samplingOp_adjoint {n : ℕ} (x : Fin n → X)
    (α : EuclideanSpace ℝ (Fin n)) :
    empiricalCovOp H x ((samplingOp H x).adjoint α) =
      (samplingOp H x).adjoint ((1 / (n : ℝ)) • (kernelMatrix H x).toEuclideanLin α) := by
  rw [← samplingOp_adjoint_comp_samplingOp, ContinuousLinearMap.comp_apply,
    samplingOp_comp_samplingOp_adjoint]
/-- Inverse intertwining identity `T (Ŝ* ((K / n)⁻¹ α)) = Ŝ* α` when `0 < n` and `K` is invertible
(`T⁻¹ Ŝ* = Ŝ* (K / n)⁻¹` on `sampleSpan H x`). -/
theorem empiricalCovOp_samplingOp_adjoint_inv {n : ℕ} (hn : 0 < n) (x : Fin n → X)
    (hK : IsUnit (kernelMatrix H x).det) (α : EuclideanSpace ℝ (Fin n)) :
    empiricalCovOp H x
        ((samplingOp H x).adjoint (((1 / (n : ℝ)) • kernelMatrix H x)⁻¹.toEuclideanLin α)) =
      (samplingOp H x).adjoint α := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hUnit : IsUnit (((1 / (n : ℝ)) • kernelMatrix H x).det) := by
    rw [Matrix.det_smul, Fintype.card_fin]
    exact (isUnit_iff_ne_zero.mpr (pow_ne_zero n (one_div_ne_zero hn_ne))).mul hK
  rw [empiricalCovOp_samplingOp_adjoint]
  congr 1
  have hlin : (1 / (n : ℝ)) • (kernelMatrix H x).toEuclideanLin
      (((1 / (n : ℝ)) • kernelMatrix H x)⁻¹.toEuclideanLin α) =
      (((1 / (n : ℝ)) • kernelMatrix H x) *
        ((1 / (n : ℝ)) • kernelMatrix H x)⁻¹).toEuclideanLin α := by
    ext i; simp [Matrix.toEuclideanLin, Matrix.mulVec_mulVec]
  rw [hlin, Matrix.mul_nonsing_inv _ hUnit]
  ext i; simp [Matrix.toEuclideanLin]
/-- Eigenvector correspondence between `empiricalCovOp H x` and `(1 / n) • kernelMatrix H x`. -/
theorem eigenvector_kernelMatrix_of_empiricalCovOp {n : ℕ} (x : Fin n → X) {e : H} {σ : ℝ}
    (heig : empiricalCovOp H x e = σ • e) (he : ‖e‖ = 1) (hσ : 0 < σ) :
    let u := (1 / √σ) • samplingOp H x e
    ‖u‖ = 1 ∧ (1 / (n : ℝ)) • (kernelMatrix H x).toEuclideanLin u = σ • u ∧
      (1 / √σ) • (samplingOp H x).adjoint u = e := by
  intro u
  have hsqσ : (1 / √σ) * (1 / √σ) = 1 / σ := by
    rw [div_mul_div_comm, one_mul, ← sq, Real.sq_sqrt hσ.le]
  have hadj_e : (samplingOp H x).adjoint (samplingOp H x e) = σ • e := by
    rw [← ContinuousLinearMap.comp_apply, samplingOp_adjoint_comp_samplingOp, heig]
  have hnsq : ‖u‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]; dsimp only [u]
    rw [inner_smul_left, inner_smul_right, conj_trivial, ← mul_assoc, hsqσ,
      ← ContinuousLinearMap.adjoint_inner_right, hadj_e, inner_smul_right,
      real_inner_self_eq_norm_sq, he, one_pow, mul_one, one_div_mul_cancel hσ.ne']
  refine ⟨by nlinarith [norm_nonneg u], ?_, ?_⟩
  · rw [← samplingOp_comp_samplingOp_adjoint]; dsimp only [u]
    rw [map_smul, map_smul, hadj_e, map_smul, smul_comm]
  · dsimp only [u]
    rw [map_smul, smul_smul, hsqσ, hadj_e, smul_smul, one_div_mul_cancel hσ.ne', one_smul]
/-- Forward dual representation: if `θ = √n • Ŝ* α`, then `√n • Ŝ θ = K α`. -/
theorem sqrt_smul_samplingOp_of_eq_adjoint {n : ℕ} (x : Fin n → X) {θ : H}
    {α : EuclideanSpace ℝ (Fin n)} (hθ : θ = √(n : ℝ) • (samplingOp H x).adjoint α) :
    √(n : ℝ) • samplingOp H x θ = (kernelMatrix H x).toEuclideanLin α := by
  rcases eq_or_ne n 0 with rfl | hn
  · ext i; exact i.elim0
  · rw [hθ, map_smul, smul_smul, ← sq, Real.sq_sqrt (Nat.cast_nonneg n),
      samplingOp_comp_samplingOp_adjoint, smul_smul, mul_one_div_cancel (Nat.cast_ne_zero.mpr hn),
      one_smul]
/-- For any `θ ∈ sampleSpan H x`, `θ = √n • Ŝ* α` holds iff `√n • Ŝ θ = K α`. -/
theorem eq_sqrt_smul_samplingOp_adjoint_iff_kernelMatrix {n : ℕ} (x : Fin n → X) {θ : H}
    (hθ : θ ∈ sampleSpan H x) (α : EuclideanSpace ℝ (Fin n)) :
    θ = √(n : ℝ) • (samplingOp H x).adjoint α ↔
      √(n : ℝ) • samplingOp H x θ = (kernelMatrix H x).toEuclideanLin α := by
  refine ⟨sqrt_smul_samplingOp_of_eq_adjoint x, fun hKα ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · have hspan : sampleSpan H x = ⊥ := by
      rw [sampleSpan_def, Set.range_eq_empty, Submodule.span_empty]
    have hθ0 : θ = 0 := (Submodule.mem_bot ℝ).mp (hspan ▸ hθ); simp [hθ0]
  · let θ' := √(n : ℝ) • (samplingOp H x).adjoint α
    have hsqrt_ne : √(n : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).ne'
    have hsub_zero : √(n : ℝ) • samplingOp H x (θ - θ') = 0 := by
      rw [map_sub, smul_sub, hKα, sqrt_smul_samplingOp_of_eq_adjoint x rfl, sub_self]
    have hdiff_op : samplingOp H x (θ - θ') = 0 := (smul_eq_zero.mp hsub_zero).resolve_left hsqrt_ne
    have horth_gen (i : Fin n) : ⟪θ - θ', rkhsFeature H (x i)⟫_ℝ = 0 := by
      have hi : samplingOp H x (θ - θ') i = 0 := congr_fun (congr_arg WithLp.ofLp hdiff_op) i
      rw [samplingOp_apply_inner] at hi
      exact (mul_eq_zero.mp hi).resolve_left (one_div_ne_zero hsqrt_ne)
    have hmem : θ - θ' ∈ sampleSpan H x := (sampleSpan H x).sub_mem hθ
      ((sampleSpan H x).smul_mem _ (samplingOp_adjoint_mem_sampleSpan x α))
    have horth : ∀ v ∈ sampleSpan H x, ⟪θ - θ', v⟫_ℝ = 0 := fun v hv ↦ by
      rw [sampleSpan_def] at hv
      exact Submodule.span_induction (fun _ ⟨i, hi⟩ ↦ hi ▸ horth_gen i) (inner_zero_right _)
        (fun _ _ _ _ hu hw ↦ by rw [inner_add_right, hu, hw, add_zero])
        (fun _ _ _ hu ↦ by rw [inner_smul_right, hu, mul_zero]) hv
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (horth (θ - θ') hmem))
private lemma toEuclideanLin_mul_apply {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  ext i; simp [Matrix.toEuclideanLin, Matrix.mulVec_mulVec]
private lemma eq_toEuclideanLin_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M.det)
    (u v : EuclideanSpace ℝ (Fin n)) : u = M.toEuclideanLin v ↔ v = M⁻¹.toEuclideanLin u := by
  refine ⟨fun hu ↦ ?_, fun hv ↦ ?_⟩
  · rw [hu, ← toEuclideanLin_mul_apply, Matrix.nonsing_inv_mul _ hM]
    ext i; simp [Matrix.toEuclideanLin]
  · rw [hv, ← toEuclideanLin_mul_apply, Matrix.mul_nonsing_inv _ hM]
    ext i; simp [Matrix.toEuclideanLin]
/-- Invertible-Gram relation `√n • Ŝ θ = K α ↔ α = √n • K⁻¹ (Ŝ θ)` in `ℝ^n`. -/
theorem sqrt_smul_samplingOp_eq_iff {n : ℕ} (x : Fin n → X)
    (hK : IsUnit (kernelMatrix H x).det) (θ : H) (α : EuclideanSpace ℝ (Fin n)) :
    √(n : ℝ) • samplingOp H x θ = (kernelMatrix H x).toEuclideanLin α ↔
      α = √(n : ℝ) • (kernelMatrix H x)⁻¹.toEuclideanLin (samplingOp H x θ) := by
  rw [eq_toEuclideanLin_iff hK, map_smul]
/-- Dual equivalence `θ = √n • Ŝ* α ↔ α = √n • K⁻¹ (Ŝ θ)` on `sampleSpan H x` for invertible `K`. -/
theorem eq_sqrt_smul_samplingOp_adjoint_iff {n : ℕ} (x : Fin n → X) {θ : H}
    (hθ : θ ∈ sampleSpan H x) (hK : IsUnit (kernelMatrix H x).det)
    (α : EuclideanSpace ℝ (Fin n)) :
    θ = √(n : ℝ) • (samplingOp H x).adjoint α ↔
      α = √(n : ℝ) • (kernelMatrix H x)⁻¹.toEuclideanLin (samplingOp H x θ) :=
  (eq_sqrt_smul_samplingOp_adjoint_iff_kernelMatrix x hθ α).trans
    (sqrt_smul_samplingOp_eq_iff x hK θ α)
/-- Positive definiteness of `(1 / n) • kernelMatrix H x + lam • 1` for `0 < lam`. -/
theorem posDef_regKernelMatrix {n : ℕ} (x : Fin n → X) {lam : ℝ} (hlam : 0 < lam) :
    ((1 / (n : ℝ)) • kernelMatrix H x + lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]; ext i j; simp [Matrix.one_apply, real_inner_comm, eq_comm]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    have hnn := (posSemidef_kernelMatrix (H := H) x).dotProduct_mulVec_nonneg v
    have hvv : 0 < star v ⬝ᵥ v := by
      simp only [dotProduct, Pi.star_apply, star_trivial]
      exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (v j))
        ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
    have hexp : star v ⬝ᵥ (((1 / (n : ℝ)) • kernelMatrix H x + lam • 1) *ᵥ v) =
        (1 / (n : ℝ)) * (star v ⬝ᵥ (kernelMatrix H x *ᵥ v)) + lam * (star v ⬝ᵥ v) := by
      simp [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul]
    rw [hexp]; positivity
/-- For every `0 < lam`, `empiricalCovOp H x + lam • id` is SPD on `H`. -/
theorem isSPD_empiricalCovOp_add_smul_id {n : ℕ} (x : Fin n → X) {lam : ℝ} (hlam : 0 < lam) :
    Optimization.IsSPD (empiricalCovOp H x + lam • ContinuousLinearMap.id ℝ H) := by
  refine ⟨(isSelfAdjoint_empiricalCovOp x).add
    ((IsSelfAdjoint.all lam).smul Optimization.isSPD_id.isSelfAdjoint), fun θ hθ ↦ ?_⟩
  rw [add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_right, inner_smul_right,
    ← opNormSq_def, real_inner_self_eq_norm_sq]
  have hpos : 0 < ‖θ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hθ)
  nlinarith [opNormSq_nonneg (isPositive_empiricalCovOp x) θ]
/-- Definitional unfolding of `rkhsRegMinimizer`. -/
theorem rkhsRegMinimizer_def {n : ℕ} (x : Fin n → X) (y : Fin n → ℝ) (lam : ℝ) :
    rkhsRegMinimizer H x y lam = (1 / √(n : ℝ)) • (samplingOp H x).adjoint
      (((1 / (n : ℝ)) • kernelMatrix H x + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹.toEuclideanLin
        (WithLp.toLp 2 y)) := by rfl
/-- Membership `rkhsRegMinimizer H x y lam ∈ sampleSpan H x`. -/
theorem rkhsRegMinimizer_mem_sampleSpan {n : ℕ} (x : Fin n → X) (y : Fin n → ℝ) (lam : ℝ) :
    rkhsRegMinimizer H x y lam ∈ sampleSpan H x := by
  rw [rkhsRegMinimizer_def]
  exact (sampleSpan H x).smul_mem _ (samplingOp_adjoint_mem_sampleSpan x _)
/-- Definitional unfolding of `rkhsRegMinVal`. -/
theorem rkhsRegMinVal_def {n : ℕ} (x : Fin n → X) (y : Fin n → ℝ) (lam : ℝ) :
    rkhsRegMinVal H x y lam = (1 / (2 * (n : ℝ))) * ⟪WithLp.toLp 2 y,
      ((1 : Matrix (Fin n) (Fin n) ℝ) - ((1 / (n : ℝ)) • kernelMatrix H x) *
        ((1 / (n : ℝ)) • kernelMatrix H x + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹).toEuclideanLin
          (WithLp.toLp 2 y)⟫_ℝ := by rfl
/-- Definitional unfolding of `rkhsUnregMinimizer`. -/
theorem rkhsUnregMinimizer_def {n : ℕ} (x : Fin n → X) (y : Fin n → ℝ) :
    rkhsUnregMinimizer H x y = √(n : ℝ) • (samplingOp H x).adjoint
      ((kernelMatrix H x)⁻¹.toEuclideanLin (WithLp.toLp 2 y)) := by rfl
/-- Membership `rkhsUnregMinimizer H x y ∈ sampleSpan H x`. -/
theorem rkhsUnregMinimizer_mem_sampleSpan {n : ℕ} (x : Fin n → X) (y : Fin n → ℝ) :
    rkhsUnregMinimizer H x y ∈ sampleSpan H x := by
  rw [rkhsUnregMinimizer_def]
  exact (sampleSpan H x).smul_mem _ (samplingOp_adjoint_mem_sampleSpan x _)
private lemma expand_opNormSq_sub {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] {A : V →L[ℝ] V} (hA : IsSelfAdjoint A) (u v : V) :
    opNormSq A (u - v) = opNormSq A u - 2 * ⟪u, A v⟫_ℝ + opNormSq A v := by
  have h : ⟪v, A u⟫_ℝ = ⟪u, A v⟫_ℝ := by
    rw [real_inner_comm, ← ContinuousLinearMap.adjoint_inner_right, hA.adjoint_eq, real_inner_comm]
  simp only [opNormSq_def, map_sub, inner_sub_left, inner_sub_right, h]; ring
/-- Quadratic completion of squares for `rkhsEmpiricalRisk` when `0 < lam` under `T + lam • id`. -/
theorem rkhsEmpiricalRisk_eq_empiricalLoss {n : ℕ} (x : Fin n → X) (y : Fin n → ℝ) {lam : ℝ}
    (hlam : 0 < lam) (θ : H) :
    rkhsEmpiricalRisk x y lam θ =
      empiricalLoss (empiricalCovOp H x + lam • ContinuousLinearMap.id ℝ H)
        (rkhsRegMinimizer H x y lam) (rkhsRegMinVal H x y lam) θ := by
  let K := kernelMatrix H x; let M : Matrix (Fin n) (Fin n) ℝ := (1 / (n : ℝ)) • K + lam • 1
  let yv : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 y; let β := M⁻¹.toEuclideanLin yv
  let T_lam : H →L[ℝ] H := empiricalCovOp H x + lam • ContinuousLinearMap.id ℝ H
  let θStar : H := rkhsRegMinimizer H x y lam
  have hM : IsUnit M.det :=
    isUnit_iff_ne_zero.mpr (posDef_regKernelMatrix (H := H) x hlam).det_pos.ne'
  have hMβ : M.toEuclideanLin β = yv := by
    dsimp only [β]; rw [← toEuclideanLin_mul_apply, Matrix.mul_nonsing_inv _ hM]
    ext i; simp [Matrix.toEuclideanLin]
  have hTθStar : T_lam θStar = (1 / √(n : ℝ)) • (samplingOp H x).adjoint yv := by
    dsimp only [T_lam, θStar]; rw [rkhsRegMinimizer_def, map_smul, add_apply, smul_apply,
      ContinuousLinearMap.id_apply, ← samplingOp_adjoint_comp_samplingOp,
      ContinuousLinearMap.comp_apply, samplingOp_comp_samplingOp_adjoint]
    change (1 / √(n : ℝ)) • ((samplingOp H x).adjoint ((1 / (n : ℝ)) • K.toEuclideanLin β) +
      lam • (samplingOp H x).adjoint β) = _
    rw [← map_smul (samplingOp H x).adjoint lam β, ← map_add]
    have hlin : (1 / (n : ℝ)) • K.toEuclideanLin β + lam • β = M.toEuclideanLin β := by
      ext i; simp [M, Matrix.toEuclideanLin]
    rw [hlin, hMβ]
  have hlin_term : ⟪θ, T_lam θStar⟫_ℝ = (1 / (n : ℝ)) * ∑ i : Fin n, θ (x i) * y i := by
    rw [hTθStar, inner_smul_right, ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply,
      Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [samplingOp_apply, RCLike.inner_apply, conj_trivial]; dsimp only [yv]
    change (1 / √(n : ℝ)) * (y i * ((1 / √(n : ℝ)) * θ (x i))) = _
    linear_combination θ (x i) * y i * one_div_sqrt_nat_mul_self n
  have hquad_θ : opNormSq T_lam θ =
      (1 / (n : ℝ)) * ∑ i : Fin n, (θ (x i)) ^ 2 + lam * ‖θ‖ ^ 2 := by
    dsimp only [T_lam]; rw [opNormSq_def, add_apply, smul_apply, ContinuousLinearMap.id_apply,
      inner_add_right, inner_smul_right, ← opNormSq_def, opNormSq_empiricalCovOp,
      real_inner_self_eq_norm_sq]
  have hconst : (1 / 2 : ℝ) * opNormSq T_lam θStar + rkhsRegMinVal H x y lam =
      (1 / (2 * (n : ℝ))) * ∑ i : Fin n, (y i) ^ 2 := by
    have hopStar : opNormSq T_lam θStar =
        (1 / (n : ℝ)) * ⟪yv, (((1 / (n : ℝ)) • K) * M⁻¹).toEuclideanLin yv⟫_ℝ := by
      rw [opNormSq_def, hTθStar]; dsimp only [θStar]; rw [rkhsRegMinimizer_def, inner_smul_left,
        inner_smul_right, conj_trivial, ← mul_assoc, one_div_sqrt_nat_mul_self,
        ContinuousLinearMap.adjoint_inner_right, samplingOp_comp_samplingOp_adjoint,
        real_inner_comm, toEuclideanLin_mul_apply, map_smul]; rfl
    have hy : ⟪yv, (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin yv⟫_ℝ = ∑ i : Fin n, (y i) ^ 2 :=
      (PiLp.inner_apply _ _).trans (Finset.sum_congr rfl fun i _ ↦ by
        simp [yv, Matrix.toEuclideanLin, sq])
    rw [hopStar, rkhsRegMinVal_def]
    change (1 / 2 : ℝ) * ((1 / (n : ℝ)) * ⟪yv, (((1 / (n : ℝ)) • K) * M⁻¹).toEuclideanLin yv⟫_ℝ) +
      (1 / (2 * (n : ℝ))) * ⟪yv, ((1 : Matrix (Fin n) (Fin n) ℝ) -
        ((1 / (n : ℝ)) • K) * M⁻¹).toEuclideanLin yv⟫_ℝ = _
    rw [map_sub, LinearMap.sub_apply, inner_sub_right, ← hy]; ring
  rw [empiricalLoss_def,
    expand_opNormSq_sub (isSPD_empiricalCovOp_add_smul_id x hlam).isSelfAdjoint, hquad_θ, hlin_term]
  have hpt (i : Fin n) : (1 / 2 : ℝ) * (θ (x i) - y i) ^ 2 =
      (1 / 2 : ℝ) * (θ (x i)) ^ 2 - θ (x i) * y i + (1 / 2 : ℝ) * (y i) ^ 2 := by ring
  have hsum_expand : (1 / (n : ℝ)) * ∑ i : Fin n, (1 / 2 : ℝ) * (θ (x i) - y i) ^ 2 =
      (1 / 2 : ℝ) * ((1 / (n : ℝ)) * ∑ i : Fin n, (θ (x i)) ^ 2) -
        (1 / (n : ℝ)) * ∑ i : Fin n, θ (x i) * y i +
        (1 / (2 * (n : ℝ))) * ∑ i : Fin n, (y i) ^ 2 := by
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  rw [rkhsEmpiricalRisk_def, hsum_expand]; linarith [hconst]
/-- Unregularized (`lam = 0`) quadratic rewrite of `rkhsEmpiricalRisk` when `K` is `PosDef`. -/
theorem rkhsEmpiricalRisk_zero_eq_empiricalLoss {n : ℕ} (x : Fin n → X) (y : Fin n → ℝ)
    (hK : (kernelMatrix H x).PosDef) (θ : H) : rkhsEmpiricalRisk x y 0 θ =
      empiricalLoss (empiricalCovOp H x) (rkhsUnregMinimizer H x y) 0 θ := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [rkhsEmpiricalRisk_def, empiricalLoss_def, opNormSq_def, empiricalCovOp_def]
  · have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hKdet : IsUnit (kernelMatrix H x).det := isUnit_iff_ne_zero.mpr hK.det_pos.ne'
    let yv : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 y
    have hSθStar : √(n : ℝ) • samplingOp H x (rkhsUnregMinimizer H x y) = yv := by
      rw [sqrt_smul_samplingOp_of_eq_adjoint x (rkhsUnregMinimizer_def x y),
        ← toEuclideanLin_mul_apply, Matrix.mul_nonsing_inv _ hKdet]; ext i
      simp [yv, Matrix.toEuclideanLin]
    have heval (i : Fin n) : rkhsUnregMinimizer H x y (x i) = y i := by
      have hi : √(n : ℝ) * samplingOp H x (rkhsUnregMinimizer H x y) i = y i :=
        congr_fun (congr_arg WithLp.ofLp hSθStar) i
      rwa [samplingOp_apply, ← mul_assoc, mul_one_div_cancel (Real.sqrt_pos.mpr hn_pos).ne',
        one_mul] at hi
    have hsum : ∑ i : Fin n, (1 / 2 : ℝ) * (θ (x i) - y i) ^ 2 =
        (1 / 2 : ℝ) * ∑ i : Fin n, ((θ - rkhsUnregMinimizer H x y) (x i)) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [RKHS.coe_sub, Pi.sub_apply, heval i]
    rw [rkhsEmpiricalRisk_def, empiricalLoss_def, opNormSq_empiricalCovOp, hsum]; ring
/-- Dual `ℝ^n` identity `empiricalQuadLoss T θStar θ = (1 / (2 n)) * ‖K (α - αStar)‖ ^ 2`. -/
theorem empiricalQuadLoss_eq_dual_norm_sq {n : ℕ} (x : Fin n → X) {θ θStar : H}
    {α αStar : EuclideanSpace ℝ (Fin n)} (hθ : θ = √(n : ℝ) • (samplingOp H x).adjoint α)
    (hθStar : θStar = √(n : ℝ) • (samplingOp H x).adjoint αStar) :
    empiricalQuadLoss (empiricalCovOp H x) θStar θ =
      (1 / (2 * (n : ℝ))) * ‖(kernelMatrix H x).toEuclideanLin (α - αStar)‖ ^ 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [empiricalQuadLoss_def, opNormSq_def, empiricalCovOp_def]
  · have hsqrt_ne : √(n : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).ne'
    have hsub : θ - θStar = √(n : ℝ) • (samplingOp H x).adjoint (α - αStar) := by
      rw [hθ, hθStar, ← smul_sub, ← map_sub]
    have hnorm : ‖(kernelMatrix H x).toEuclideanLin (α - αStar)‖ ^ 2 =
        ∑ i : Fin n, ((θ - θStar) (x i)) ^ 2 := by
      rw [← sqrt_smul_samplingOp_of_eq_adjoint x hsub, EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (√(n : ℝ) * samplingOp H x (θ - θStar) i) ^ 2 = _
      rw [samplingOp_apply, ← mul_assoc, mul_one_div_cancel hsqrt_ne, one_mul]
    rw [empiricalQuadLoss_def, opNormSq_empiricalCovOp, hnorm]; ring
/-- Dual `ℝ^n` identity `(1 / 2) * ‖θ - θStar‖ ^ 2 = (1 / 2) * ⟪α - αStar, K (α - αStar)⟫_ℝ`. -/
theorem half_norm_sub_sq_eq_dual_inner {n : ℕ} (x : Fin n → X) {θ θStar : H}
    {α αStar : EuclideanSpace ℝ (Fin n)} (hθ : θ = √(n : ℝ) • (samplingOp H x).adjoint α)
    (hθStar : θStar = √(n : ℝ) • (samplingOp H x).adjoint αStar) : (1 / 2 : ℝ) * ‖θ - θStar‖ ^ 2 =
      (1 / 2 : ℝ) * ⟪α - αStar, (kernelMatrix H x).toEuclideanLin (α - αStar)⟫_ℝ := by
  rcases eq_or_ne n 0 with rfl | hn
  · have h0 : α - αStar = 0 := Subsingleton.elim _ _; simp [hθ, hθStar, h0]
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hsub : θ - θStar = √(n : ℝ) • (samplingOp H x).adjoint (α - αStar) := by
      rw [hθ, hθStar, ← smul_sub, ← map_sub]
    rw [show ‖θ - θStar‖ ^ 2 = ⟪α - αStar, (kernelMatrix H x).toEuclideanLin (α - αStar)⟫_ℝ by
      rw [← real_inner_self_eq_norm_sq, hsub, inner_smul_left, inner_smul_right, conj_trivial,
        ← mul_assoc, ← sq, Real.sq_sqrt (Nat.cast_nonneg n),
        ContinuousLinearMap.adjoint_inner_right, samplingOp_comp_samplingOp_adjoint,
        real_inner_comm, inner_smul_right, ← mul_assoc, mul_one_div_cancel hn_ne, one_mul]]
end RKHSTheorems
end RKHSFeatureAndOperators

section DualGradientDescent
variable {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (yVec : EuclideanSpace ℝ (Fin n)) (η : ℝ)
/-- Single dual gradient descent update `α ↦ α - (η / n) • K (K α - yVec)` on training loss. -/
noncomputable def dualTrainGdStep (α : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  α - (η / (n : ℝ)) • K.toEuclideanLin (K.toEuclideanLin α - yVec)
/-- Definitional unfolding of `dualTrainGdStep`. -/
theorem dualTrainGdStep_def (α : EuclideanSpace ℝ (Fin n)) :
    dualTrainGdStep K yVec η α = α - (η / (n : ℝ)) • K.toEuclideanLin (K.toEuclideanLin α - yVec) :=
  by rfl
/-- Single dual gradient descent update `α ↦ α - η • (K α - yVec)` on the RKHS norm. -/
noncomputable def dualHilbertGdStep (α : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  α - η • (K.toEuclideanLin α - yVec)
/-- Definitional unfolding of `dualHilbertGdStep`. -/
theorem dualHilbertGdStep_def (α : EuclideanSpace ℝ (Fin n)) :
    dualHilbertGdStep K yVec η α = α - η • (K.toEuclideanLin α - yVec) := by rfl
end DualGradientDescent

section DualGradientDescentIter
variable {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) {yVec αStar : EuclideanSpace ℝ (Fin n)}
/-- Closed-form `t`-step recurrence `(I - (η / n) K²) ^ t (α₀ - αStar)` for `dualTrainGdStep`. -/
theorem dualTrainGdStep_iterate_sub_eq (hStar : K.toEuclideanLin αStar = yVec) (η : ℝ)
    (α₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) : (dualTrainGdStep K yVec η)^[t] α₀ - αStar =
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) -
        (η / (n : ℝ)) • (K * K).toEuclideanLin.toContinuousLinearMap) ^ t) (α₀ - αStar) := by
  induction t with
  | zero => simp
  | succ t ih =>
    let α := (dualTrainGdStep K yVec η)^[t] α₀
    have hmul : K.toEuclideanLin (K.toEuclideanLin α - yVec) = (K * K).toEuclideanLin (α - αStar) :=
      by rw [← hStar, ← map_sub]; ext i; simp [Matrix.toEuclideanLin, Matrix.mulVec_mulVec]
    have hstep : dualTrainGdStep K yVec η α - αStar =
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) -
          (η / (n : ℝ)) • (K * K).toEuclideanLin.toContinuousLinearMap) (α - αStar) := by
      rw [dualTrainGdStep_def, hmul, sub_apply, ContinuousLinearMap.id_apply, smul_apply,
        LinearMap.coe_toContinuousLinearMap']; abel
    rw [Function.iterate_succ_apply', hstep, ih, pow_succ', ContinuousLinearMap.mul_def]; rfl
/-- Closed-form `t`-step recurrence `(I - η K) ^ t (α₀ - αStar)` for `dualHilbertGdStep`. -/
theorem dualHilbertGdStep_iterate_sub_eq (hStar : K.toEuclideanLin αStar = yVec) (η : ℝ)
    (α₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) : (dualHilbertGdStep K yVec η)^[t] α₀ - αStar =
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) -
        η • K.toEuclideanLin.toContinuousLinearMap) ^ t) (α₀ - αStar) := by
  induction t with
  | zero => simp
  | succ t ih =>
    let α := (dualHilbertGdStep K yVec η)^[t] α₀
    have hstep : dualHilbertGdStep K yVec η α - αStar =
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) -
          η • K.toEuclideanLin.toContinuousLinearMap) (α - αStar) := by
      rw [dualHilbertGdStep_def, ← hStar, ← map_sub, sub_apply, ContinuousLinearMap.id_apply,
        smul_apply, LinearMap.coe_toContinuousLinearMap']; abel
    rw [Function.iterate_succ_apply', hstep, ih, pow_succ', ContinuousLinearMap.mul_def]; rfl
end DualGradientDescentIter

section SpectralFilters
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
section FilterDefs
variable (T : H →L[ℝ] H) (H_n : Submodule ℝ H) [FiniteDimensional ℝ H_n]
  (hT : Optimization.IsSPD (Optimization.reducedOp T H_n.subtypeL))
  {n : ℕ} (hn : Module.finrank ℝ H_n = n)
/-- Spectral filter action `g(T) v = ∑ i, g(σ_i) • ⟪v, e_i⟫_ℝ • e_i` on `H_n ≤ H`. -/
noncomputable def spectralFilterOp (g : ℝ → ℝ) (v : H) : H :=
  ∑ i : Fin n, g (subspaceEigenvalues T H_n hT hn i) •
    ⟪v, ambientEigenvec T H_n hT hn i⟫_ℝ • ambientEigenvec T H_n hT hn i
/-- Definitional unfolding of `spectralFilterOp`. -/
theorem spectralFilterOp_def (g : ℝ → ℝ) (v : H) : spectralFilterOp T H_n hT hn g v =
    ∑ i : Fin n, g (subspaceEigenvalues T H_n hT hn i) •
      ⟪v, ambientEigenvec T H_n hT hn i⟫_ℝ • ambientEigenvec T H_n hT hn i := by rfl
/-- Every output of `spectralFilterOp T H_n hT hn g` belongs to `H_n`. -/
theorem spectralFilterOp_mem (g : ℝ → ℝ) (v : H) : spectralFilterOp T H_n hT hn g v ∈ H_n := by
  rw [spectralFilterOp_def]
  exact H_n.sum_mem fun i _ ↦ H_n.smul_mem _ (H_n.smul_mem _ (ambientEigenvec_mem T H_n hT hn i))
/-- Eigencomponent evaluation `⟪g(T) v, e_i⟫_ℝ = g(σ_i) * ⟪v, e_i⟫_ℝ`. -/
@[simp, grind =] theorem inner_spectralFilterOp_ambientEigenvec (g : ℝ → ℝ) (v : H) (i : Fin n) :
    ⟪spectralFilterOp T H_n hT hn g v, ambientEigenvec T H_n hT hn i⟫_ℝ =
      g (subspaceEigenvalues T H_n hT hn i) * ⟪v, ambientEigenvec T H_n hT hn i⟫_ℝ := by
  rw [spectralFilterOp_def, sum_inner]
  have horth (j : Fin n) :
      ⟪ambientEigenvec T H_n hT hn j, ambientEigenvec T H_n hT hn i⟫_ℝ =
        if j = i then 1 else 0 :=
    orthonormal_iff_ite.mp (orthonormal_ambientEigenvec T H_n hT hn) j i
  simp only [inner_smul_left, conj_trivial, horth, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
end FilterDefs
/-- Spectral filter residual identity `(g(σ_i) * σ_i - 1) * ⟪θStar, e_i⟫_ℝ` when `T θStar = z`. -/
theorem inner_spectralFilterOp_sub_ambientEigenvec {T : H →L[ℝ] H} {H_n : Submodule ℝ H}
    [FiniteDimensional ℝ H_n] (hT : Optimization.IsSPD (Optimization.reducedOp T H_n.subtypeL))
    {n : ℕ} (hn : Module.finrank ℝ H_n = n) (g : ℝ → ℝ) {θStar z : H} (hθStar : θStar ∈ H_n)
    (hz : T θStar = z) (i : Fin n) :
    ⟪spectralFilterOp T H_n hT hn g z - θStar, ambientEigenvec T H_n hT hn i⟫_ℝ =
      (g (subspaceEigenvalues T H_n hT hn i) * subspaceEigenvalues T H_n hT hn i - 1) *
        ⟪θStar, ambientEigenvec T H_n hT hn i⟫_ℝ := by
  let θ' : H_n := ⟨θStar, hθStar⟩; let e' : H_n := subspaceEigenbasis T H_n hT hn i
  have heig : Optimization.reducedOp T H_n.subtypeL e' =
      subspaceEigenvalues T H_n hT hn i • e' := by
    dsimp only [e']; rw [subspaceEigenbasis_def, subspaceEigenvalues_def]
    exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      hT.isSelfAdjoint).apply_eigenvectorBasis hn i
  have hTz : ⟪z, ambientEigenvec T H_n hT hn i⟫_ℝ =
      subspaceEigenvalues T H_n hT hn i * ⟪θStar, ambientEigenvec T H_n hT hn i⟫_ℝ := by
    have h1 : ⟪(e' : H), T (θ' : H)⟫_ℝ = ⟪e', Optimization.reducedOp T H_n.subtypeL θ'⟫_ℝ := by
      simpa using (Optimization.inner_reducedOp_right T H_n.subtypeL e' θ').symm
    rw [← hz, ambientEigenvec_def, show (subspaceEigenbasis T H_n hT hn i : H) = (e' : H) from rfl,
      real_inner_comm, show θStar = (θ' : H) from rfl, h1, hT.inner_symm, heig, inner_smul_left,
      conj_trivial, Submodule.coe_inner, real_inner_comm]
  rw [inner_sub_left, inner_spectralFilterOp_ambientEigenvec, hTz]; ring
end SpectralFilters
end Papers.arxiv_2202_13733

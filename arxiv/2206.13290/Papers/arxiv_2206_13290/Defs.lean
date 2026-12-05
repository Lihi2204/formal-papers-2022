module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hideaki Iiduka, "Theoretical analysis of Adam using hyperparameters close to one without Lipschitz
smoothness", arXiv:2206.13290 (v1), https://arxiv.org/abs/2206.13290. Original paper copyright
(c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.WeightedNorm
public import PaperLib.Optimization.FirstOrder.Adam
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Core Definitions for Stochastic Adam Without Lipschitz Smoothness

Core mathematical definitions, diagonal-weighted Euclidean inner products and norms (linked to
`Matrix.weightedNorm` from `PaperLib.Analysis.Matrix.WeightedNorm`), expected and empirical
risk objectives, stochastic mini-batch Adam trajectories, and hyperparameter schedules for
Hideaki Iiduka's convergence analysis of Adam (`arXiv:2206.13290v1`).

## Main declarations

- **Weighted inner products and norms**: `diagInner`, `diagNormSq`,
  `diagNorm`, bridge theorems `diagInner_eq_inner_diagonal`, `diagNormSq_eq_inner_diagonal`,
  and `diagNorm_eq_weightedNorm_diagonal` (connecting to `Matrix.weightedNorm` and
  `⟪x, (Matrix.diagonal w).toEuclideanLin y⟫_ℝ`), plus Cauchy--Schwarz, triangle, and diagonal
  operator-norm lemmas.
- **Expected and empirical risk objectives**:
  `expectedLoss`, `empiricalLoss`,
  `empiricalLoss_eq_expectedLoss`, and `miniBatchGrad`.
- **Stochastic Adam trajectory**: `StochasticAdam`,
  `StochasticAdam.state`, `StochasticAdam.params`,
  `StochasticAdam.grad`, `StochasticAdam.firstMoment`,
  `StochasticAdam.secondMoment`, `StochasticAdam.firstMomentHat`,
  `StochasticAdam.secondMomentHat`, `StochasticAdam.precDiag`,
  `StochasticAdam.precRootDiag`, `StochasticAdam.updateDir`,
  `StochasticAdam.gradSqSup`, `StochasticAdam.secondMomentInf`,
  `StochasticAdam.coordDiffSqSup`, and
  `StochasticAdam.IsMonotoneSecondMomentHat`.
- **Hyperparameter schedules**:
  `constLr`, `diminishingLr`, `diminishingLrZero`,
  `diminishingBeta1`, `diminishingBeta2`, and algebraic identities.

## Source correspondence

- `arXiv:2206.13290v1`, Section 2 (`\label{expected}`, `(S3)`,
  `Algorithm \ref{algo:1}`), Section 3 (`\eqref{constant_lr}`, `\eqref{max_1}`,
  `\eqref{diminishing_lr}`, `\eqref{constant_lr_1}`, `\eqref{diminishing_lr_1}`,
  `\eqref{diminishing_lr_2}`), and Appendix A.

## Formalization Notes

None in the definitions. See `Papers.arxiv-2206.13290.Errata` and `README.md#formalization-notes`
for two compiled
proof-step discrepancies in Appendix A.
-/

public section

open Finset MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace

namespace Papers.arxiv_2206_13290

/-! ### Euclidean coordinates and weighted inner products / norms -/

section WeightedNorms

variable {d : ℕ}

private lemma euclidean_inner_eq_sum (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪x, y⟫_ℝ = ∑ i : Fin d, x.ofLp i * y.ofLp i := by
  simp [PiLp.inner_apply, mul_comm]

private lemma euclidean_norm_sq_eq_sum (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ^ 2 = ∑ i : Fin d, (x.ofLp i) ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]

/-- Diagonal-weighted inner product `⟨x, y⟩_{diag(w)} = ∑ i, w i * x i * y i`. -/
def diagInner (w : Fin d → ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, w i * x.ofLp i * y.ofLp i

/-- Definitional unfolding of `diagInner`. -/
theorem diagInner_def (w : Fin d → ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    diagInner w x y = ∑ i : Fin d, w i * x.ofLp i * y.ofLp i := by rfl

/-- Diagonal-weighted squared norm `‖x‖_{diag(w)}^2 = ∑ i, w i * x i ^ 2`. -/
def diagNormSq (w : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  diagInner w x x

/-- Definitional unfolding of `diagNormSq`. -/
theorem diagNormSq_def (w : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    diagNormSq w x = diagInner w x x := by rfl

/-- Diagonal-weighted norm `‖x‖_{diag(w)} = √(diagNormSq w x)`. -/
noncomputable def diagNorm (w : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt (diagNormSq w x)

/-- Definitional unfolding of `diagNorm`. -/
theorem diagNorm_def (w : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    diagNorm w x = Real.sqrt (diagNormSq w x) := by rfl

/-- Bridge linking `diagInner` to Mathlib's Euclidean bilinear form
`⟪x, (Matrix.diagonal w).toEuclideanLin y⟫_ℝ`. -/
theorem diagInner_eq_inner_diagonal (w : Fin d → ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    diagInner w x y = ⟪x, (Matrix.diagonal w).toEuclideanLin y⟫_ℝ := by
  rw [diagInner_def, euclidean_inner_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  ring

/-- Bridge linking `diagNormSq` to Mathlib's diagonal quadratic form
`⟪x, (Matrix.diagonal w).toEuclideanLin x⟫_ℝ`. -/
theorem diagNormSq_eq_inner_diagonal (w : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    diagNormSq w x = ⟪x, (Matrix.diagonal w).toEuclideanLin x⟫_ℝ :=
  diagInner_eq_inner_diagonal w x x

/-- Bridge linking `diagNorm` to the canonical `Matrix.weightedNorm` from
`PaperLib.Analysis.Matrix.WeightedNorm`. -/
theorem diagNorm_eq_weightedNorm_diagonal (w : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    diagNorm w x = Matrix.weightedNorm (Matrix.diagonal w) x := by
  rw [diagNorm_def, Matrix.weightedNorm_def, diagNormSq_eq_inner_diagonal]

/-- Sum-of-squares expansion of `diagNormSq`. -/
theorem diagNormSq_eq_sum (w : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    diagNormSq w x = ∑ i : Fin d, w i * (x.ofLp i) ^ 2 := by
  rw [diagNormSq_def, diagInner_def]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Nonnegativity of `diagNormSq` for nonnegative diagonal weights. -/
theorem diagNormSq_nonneg {w : Fin d → ℝ} (hw : ∀ i, 0 ≤ w i) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ diagNormSq w x := by
  rw [diagNormSq_eq_sum]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _)

/-- Nonnegativity of `diagNorm`. -/
theorem diagNorm_nonneg (w : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ diagNorm w x :=
  Real.sqrt_nonneg _

/-- Squaring `diagNorm` recovers `diagNormSq` for nonnegative weights. -/
@[simp] theorem sq_diagNorm {w : Fin d → ℝ} (hw : ∀ i, 0 ≤ w i) (x : EuclideanSpace ℝ (Fin d)) :
    diagNorm w x ^ 2 = diagNormSq w x :=
  Real.sq_sqrt (diagNormSq_nonneg hw x)

/-- Symmetry of `diagInner`. -/
theorem diagInner_comm (w : Fin d → ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    diagInner w x y = diagInner w y x := by
  rw [diagInner_def, diagInner_def]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Left additivity of `diagInner`. -/
@[simp] theorem diagInner_add_left (w : Fin d → ℝ) (x y z : EuclideanSpace ℝ (Fin d)) :
    diagInner w (x + y) z = diagInner w x z + diagInner w y z := by
  simp only [diagInner_def, PiLp.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Right additivity of `diagInner`. -/
@[simp] theorem diagInner_add_right (w : Fin d → ℝ) (x y z : EuclideanSpace ℝ (Fin d)) :
    diagInner w x (y + z) = diagInner w x y + diagInner w x z := by
  rw [diagInner_comm, diagInner_add_left, diagInner_comm w y x, diagInner_comm w z x]

/-- Left subtraction of `diagInner`. -/
@[simp] theorem diagInner_sub_left (w : Fin d → ℝ) (x y z : EuclideanSpace ℝ (Fin d)) :
    diagInner w (x - y) z = diagInner w x z - diagInner w y z := by
  simp only [diagInner_def, PiLp.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Right subtraction of `diagInner`. -/
@[simp] theorem diagInner_sub_right (w : Fin d → ℝ) (x y z : EuclideanSpace ℝ (Fin d)) :
    diagInner w x (y - z) = diagInner w x y - diagInner w x z := by
  rw [diagInner_comm, diagInner_sub_left, diagInner_comm w y x, diagInner_comm w z x]

/-- Left scalar multiplication of `diagInner`. -/
@[simp] theorem diagInner_smul_left (w : Fin d → ℝ) (c : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    diagInner w (c • x) y = c * diagInner w x y := by
  simp only [diagInner_def, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Right scalar multiplication of `diagInner`. -/
@[simp] theorem diagInner_smul_right (w : Fin d → ℝ) (c : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    diagInner w x (c • y) = c * diagInner w x y := by
  rw [diagInner_comm, diagInner_smul_left, diagInner_comm]

/-- Polarization expansion of `diagNormSq w (x + y)`. -/
theorem diagNormSq_add (w : Fin d → ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    diagNormSq w (x + y) = diagNormSq w x + 2 * diagInner w x y + diagNormSq w y := by
  rw [diagNormSq_def, diagInner_add_left, diagInner_add_right, diagInner_add_right,
    ← diagNormSq_def, ← diagNormSq_def, diagInner_comm w y x]
  ring

/-- Polarization expansion of `diagNormSq w (x - y)`. -/
theorem diagNormSq_sub (w : Fin d → ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    diagNormSq w (x - y) = diagNormSq w x - 2 * diagInner w x y + diagNormSq w y := by
  rw [diagNormSq_def, diagInner_sub_left, diagInner_sub_right, diagInner_sub_right,
    ← diagNormSq_def, ← diagNormSq_def, diagInner_comm w y x]
  ring

/-- Cauchy--Schwarz inequality `(diagInner w x y) ^ 2 ≤ diagNormSq w x * diagNormSq w y` for
nonnegative diagonal weights. -/
theorem sq_diagInner_le {w : Fin d → ℝ} (hw : ∀ i, 0 ≤ w i)
    (x y : EuclideanSpace ℝ (Fin d)) :
    (diagInner w x y) ^ 2 ≤ diagNormSq w x * diagNormSq w y := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : Fin d ↦ Real.sqrt (w i) * x.ofLp i)
    (fun i : Fin d ↦ Real.sqrt (w i) * y.ofLp i)
  have hlhs : (∑ i : Fin d, (Real.sqrt (w i) * x.ofLp i) * (Real.sqrt (w i) * y.ofLp i)) =
      diagInner w x y := by
    rw [diagInner_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc
      (Real.sqrt (w i) * x.ofLp i) * (Real.sqrt (w i) * y.ofLp i)
          = (Real.sqrt (w i) * Real.sqrt (w i)) * x.ofLp i * y.ofLp i := by ring
      _ = w i * x.ofLp i * y.ofLp i := by rw [Real.mul_self_sqrt (hw i)]
  have hrhs1 : (∑ i : Fin d, (Real.sqrt (w i) * x.ofLp i) ^ 2) = diagNormSq w x := by
    rw [diagNormSq_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt (hw i)]
  have hrhs2 : (∑ i : Fin d, (Real.sqrt (w i) * y.ofLp i) ^ 2) = diagNormSq w y := by
    rw [diagNormSq_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt (hw i)]
  rwa [hlhs, hrhs1, hrhs2] at hcs

/-- Absolute-value Cauchy--Schwarz bound `|diagInner w x y| ≤ diagNorm w x * diagNorm w y` for
nonnegative diagonal weights. -/
theorem abs_diagInner_le {w : Fin d → ℝ} (hw : ∀ i, 0 ≤ w i)
    (x y : EuclideanSpace ℝ (Fin d)) :
    |diagInner w x y| ≤ diagNorm w x * diagNorm w y := by
  rw [← Real.sqrt_sq_eq_abs, diagNorm_def, diagNorm_def,
    ← Real.sqrt_mul (diagNormSq_nonneg hw x)]
  exact Real.sqrt_le_sqrt (sq_diagInner_le hw x y)

/-- Triangle inequality for `diagNorm` under nonnegative diagonal weights. -/
theorem diagNorm_add_le {w : Fin d → ℝ} (hw : ∀ i, 0 ≤ w i)
    (x y : EuclideanSpace ℝ (Fin d)) :
    diagNorm w (x + y) ≤ diagNorm w x + diagNorm w y := by
  rw [← abs_of_nonneg (diagNorm_nonneg w (x + y)),
    ← abs_of_nonneg (add_nonneg (diagNorm_nonneg w x) (diagNorm_nonneg w y)),
    ← sq_le_sq, sq_diagNorm hw (x + y), diagNormSq_add]
  have hab := le_trans (le_abs_self (diagInner w x y)) (abs_diagInner_le hw x y)
  have hsq : diagNorm w x ^ 2 + 2 * (diagNorm w x * diagNorm w y) + diagNorm w y ^ 2 =
      (diagNorm w x + diagNorm w y) ^ 2 := by ring
  rw [← sq_diagNorm hw x, ← sq_diagNorm hw y]
  linarith

/-- Reverse triangle inequality `|diagNorm w x - diagNorm w y| ≤ diagNorm w (x - y)` for
nonnegative diagonal weights. -/
theorem abs_diagNorm_sub_le {w : Fin d → ℝ} (hw : ∀ i, 0 ≤ w i)
    (x y : EuclideanSpace ℝ (Fin d)) :
    |diagNorm w x - diagNorm w y| ≤ diagNorm w (x - y) := by
  have h1 : diagNorm w x ≤ diagNorm w (x - y) + diagNorm w y := by
    simpa only [sub_add_cancel] using diagNorm_add_le hw (x - y) y
  have h2 : diagNorm w y ≤ diagNorm w (x - y) + diagNorm w x := by
    have hneg : diagNorm w (y - x) = diagNorm w (x - y) := by
      rw [diagNorm_def, diagNorm_def, diagNormSq_eq_sum, diagNormSq_eq_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [PiLp.sub_apply]
      ring
    simpa only [sub_add_cancel, hneg] using diagNorm_add_le hw (y - x) x
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Operator-norm upper bound `diagNormSq w x ≤ C * ‖x‖ ^ 2` when `0 ≤ w i ≤ C` for all `i`. -/
theorem diagNormSq_le_mul_normSq {w : Fin d → ℝ} (hw : ∀ i, 0 ≤ w i) {C : ℝ}
    (hwC : ∀ i, w i ≤ C) (x : EuclideanSpace ℝ (Fin d)) :
    diagNormSq w x ≤ C * ‖x‖ ^ 2 := by
  rw [diagNormSq_eq_sum, euclidean_norm_sq_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h_nonneg : 0 ≤ w i := hw i
  exact mul_le_mul_of_nonneg_right (hwC i) (sq_nonneg _)

/-- Operator-norm upper bound `diagNorm w x ≤ √C * ‖x‖` when `0 ≤ w i ≤ C` for all `i`. -/
theorem diagNorm_le_sqrt_mul_norm {w : Fin d → ℝ} (hw : ∀ i, 0 ≤ w i) {C : ℝ} (hC : 0 ≤ C)
    (hwC : ∀ i, w i ≤ C) (x : EuclideanSpace ℝ (Fin d)) :
    diagNorm w x ≤ Real.sqrt C * ‖x‖ := by
  rw [diagNorm_def, ← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_mul hC]
  exact Real.sqrt_le_sqrt (diagNormSq_le_mul_normSq hw hwC x)

/-- Coordinatewise supremum bound `diagNormSq w x ≤ D * ∑ i, w i` when `0 ≤ w i` and
`x_i ^ 2 ≤ D` for all `i`. -/
theorem diagNormSq_le_coord_sup_mul_sum {w : Fin d → ℝ} (hw : ∀ i, 0 ≤ w i) {D : ℝ}
    (x : EuclideanSpace ℝ (Fin d)) (hxD : ∀ i, (x.ofLp i) ^ 2 ≤ D) :
    diagNormSq w x ≤ D * ∑ i : Fin d, w i := by
  rw [diagNormSq_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [mul_comm D (w i)]
  exact mul_le_mul_of_nonneg_left (hxD i) (hw i)

end WeightedNorms

/-! ### Expected risk, empirical risk, and mini-batch stochastic gradient -/

section Objectives

/-- Expected risk objective `f(θ) = 𝔼_{z ~ μ}[ℓ(θ; z)]`. -/
noncomputable def expectedLoss {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] (μ : Measure Ξ)
    (loss : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ z, loss θ z ∂μ

/-- Definitional unfolding of `expectedLoss`. -/
theorem expectedLoss_def {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] (μ : Measure Ξ)
    (loss : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    expectedLoss μ loss θ = ∫ z, loss θ z ∂μ := by rfl

/-- Empirical average loss `f(θ; S) = (1 / n) ∑ i, ℓ_i(θ)`. -/
noncomputable def empiricalLoss {d n : ℕ} (loss : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, loss i θ

/-- Definitional unfolding of `empiricalLoss`. -/
theorem empiricalLoss_def {d n : ℕ} (loss : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    empiricalLoss loss θ = (n : ℝ)⁻¹ * ∑ i : Fin n, loss i θ := by rfl

/-- Empirical average loss equals `expectedLoss` under the normalized counting
measure on `Fin n`. -/
theorem empiricalLoss_eq_expectedLoss {d n : ℕ}
    (loss : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    empiricalLoss loss θ =
      expectedLoss ((n : ℝ≥0∞)⁻¹ • Measure.count) (fun x i ↦ loss i x) θ := by
  rw [empiricalLoss_def, expectedLoss_def,
    MeasureTheory.integral_smul_measure _ (n : ℝ≥0∞)⁻¹,
    MeasureTheory.integral_countable Integrable.of_finite, tsum_fintype,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [measureReal_def]

/-- Mini-batch stochastic gradient estimator `∇f_{B_k}(θ) = (1 / b) ∑ i, G(θ, ξ_i)` (`(S3)`). -/
noncomputable def miniBatchGrad {d b : ℕ} {Ξ : Type*}
    (gradOracle : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (batch : Fin b → Ξ) : EuclideanSpace ℝ (Fin d) :=
  (b : ℝ)⁻¹ • ∑ i : Fin b, gradOracle θ (batch i)

/-- Definitional unfolding of `miniBatchGrad`. -/
theorem miniBatchGrad_def {d b : ℕ} {Ξ : Type*}
    (gradOracle : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (batch : Fin b → Ξ) :
    miniBatchGrad gradOracle θ batch = (b : ℝ)⁻¹ • ∑ i : Fin b, gradOracle θ (batch i) := by rfl

/-- Coordinate evaluation of `miniBatchGrad`. -/
@[simp, grind =] theorem miniBatchGrad_apply {d b : ℕ} {Ξ : Type*}
    (gradOracle : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) (batch : Fin b → Ξ) (j : Fin d) :
    (miniBatchGrad gradOracle θ batch).ofLp j =
      (b : ℝ)⁻¹ * ∑ i : Fin b, (gradOracle θ (batch i)).ofLp j := by
  rw [miniBatchGrad_def]
  simp only [PiLp.smul_apply, smul_eq_mul]
  congr 1
  induction (Finset.univ : Finset (Fin b)) using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Stationary point predicate `∇f(θ★) = 0` on `EuclideanSpace ℝ (Fin d)` (Section 2.1,
line 373). -/
def IsStationaryPoint {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : Prop :=
  gradient f θ = 0

@[simp, grind =] theorem isStationaryPoint_iff {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    IsStationaryPoint f θ ↔ gradient f θ = 0 := by rfl

/-- Unconstrained variational characterization of stationarity (Section 1.2.1, line 233):
`∇f(θ★) = 0` if and only if `⟪gradient f θ★, θ★ - θ⟫_ℝ ≤ 0` for all `θ ∈ ℝ^d`. -/
theorem isStationaryPoint_iff_inner_sub_nonpos {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ_star : EuclideanSpace ℝ (Fin d)) :
    IsStationaryPoint f θ_star ↔ ∀ θ, ⟪gradient f θ_star, θ_star - θ⟫_ℝ ≤ 0 := by
  rw [isStationaryPoint_iff]
  constructor
  · intro h0 θ
    simp [h0]
  · intro hle
    have hspec := hle (θ_star - gradient f θ_star)
    rw [sub_sub_cancel, real_inner_self_eq_norm_sq] at hspec
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hspec (sq_nonneg _)))

end Objectives

/-! ### Stochastic Adam trajectory (`Algorithm \ref{algo:1}`) -/

/-- Stochastic mini-batch Adam optimizer trajectory over `EuclideanSpace ℝ (Fin d)` with batch
size `b` on sample space `Ω` and oracle sample space `Ξ`. -/
@[ext]
structure StochasticAdam (d b : ℕ) (Ω Ξ : Type*) where
  /-- Initial parameter vector `θ₀ ∈ ℝ^d`. -/
  initParams : EuclideanSpace ℝ (Fin d)
  /-- Step-size (learning rate) schedule `k ↦ α_k`. -/
  lr : ℕ → ℝ
  /-- First-moment decay schedule `k ↦ β_{1k}`. -/
  beta1 : ℕ → ℝ
  /-- Second-moment decay schedule `k ↦ β_{2k}`. -/
  beta2 : ℕ → ℝ
  /-- Stochastic first-order oracle `G(θ, ξ) ∈ ℝ^d`. -/
  gradOracle : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)
  /-- Mini-batch sample process `(k, i, ω) ↦ ξ_{k,i}(ω)`. -/
  sample : ℕ → Fin b → Ω → Ξ

section StochasticAdamAPI

variable {d b : ℕ} {Ω Ξ : Type*}

/-- Step-`k` deterministic `Optimization.AdamParams` configuration with `eps = 0`. -/
def StochasticAdam.adamParams (adam : StochasticAdam d b Ω Ξ) (k : ℕ) : Optimization.AdamParams :=
  { lr := adam.lr k, beta1 := adam.beta1 k, beta2 := adam.beta2 k, eps := 0 }

/-- Definitional unfolding of `StochasticAdam.adamParams`. -/
theorem StochasticAdam.adamParams_def (adam : StochasticAdam d b Ω Ξ) (k : ℕ) :
    adam.adamParams k =
      { lr := adam.lr k, beta1 := adam.beta1 k, beta2 := adam.beta2 k, eps := 0 } := by rfl

@[simp, grind =] theorem StochasticAdam.adamParams_lr (adam : StochasticAdam d b Ω Ξ) (k : ℕ) :
    (adam.adamParams k).lr = adam.lr k := by rfl

@[simp, grind =] theorem StochasticAdam.adamParams_beta1 (adam : StochasticAdam d b Ω Ξ) (k : ℕ) :
    (adam.adamParams k).beta1 = adam.beta1 k := by rfl

@[simp, grind =] theorem StochasticAdam.adamParams_beta2 (adam : StochasticAdam d b Ω Ξ) (k : ℕ) :
    (adam.adamParams k).beta2 = adam.beta2 k := by rfl

@[simp, grind =] theorem StochasticAdam.adamParams_eps (adam : StochasticAdam d b Ω Ξ) (k : ℕ) :
    (adam.adamParams k).eps = 0 := by rfl

/-- Recursive Adam state `(k, θ_k, m_{k-1}, v_{k-1})` built via `Optimization.adamStep`. -/
noncomputable def StochasticAdam.state (adam : StochasticAdam d b Ω Ξ) :
    ℕ → Ω → Optimization.AdamState (Fin d)
  | 0, _ => Optimization.AdamState.init adam.initParams.ofLp
  | k + 1, ω =>
    let st := adam.state k ω
    let g := miniBatchGrad adam.gradOracle ((WithLp.equiv 2 (Fin d → ℝ)).symm st.params)
      (fun i ↦ adam.sample k i ω)
    Optimization.adamStep (adam.adamParams k) st g.ofLp

/-- Initial state `adam.state 0 ω = AdamState.init adam.initParams.ofLp`. -/
@[simp, grind =] theorem StochasticAdam.state_zero (adam : StochasticAdam d b Ω Ξ) (ω : Ω) :
    adam.state 0 ω = Optimization.AdamState.init adam.initParams.ofLp := by rfl

/-- Parameter iterate `θ_k(ω) ∈ ℝ^d` at step `k`. -/
noncomputable def StochasticAdam.params (adam : StochasticAdam d b Ω Ξ)
    (k : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm (adam.state k ω).params

/-- Definitional unfolding of `StochasticAdam.params`. -/
theorem StochasticAdam.params_def (adam : StochasticAdam d b Ω Ξ) (k : ℕ) (ω : Ω) :
    adam.params k ω = (WithLp.equiv 2 (Fin d → ℝ)).symm (adam.state k ω).params := by rfl

/-- Pre-update first moment `m_{k-1}(ω) ∈ ℝ^d` (`m_{-1} = 0` at `k = 0`). -/
noncomputable def StochasticAdam.firstMomentPrev (adam : StochasticAdam d b Ω Ξ)
    (k : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm (adam.state k ω).firstMoment

/-- Definitional unfolding of `StochasticAdam.firstMomentPrev`. -/
theorem StochasticAdam.firstMomentPrev_def (adam : StochasticAdam d b Ω Ξ) (k : ℕ) (ω : Ω) :
    adam.firstMomentPrev k ω =
      (WithLp.equiv 2 (Fin d → ℝ)).symm (adam.state k ω).firstMoment := by rfl

/-- Pre-update second moment `v_{k-1}(ω) ∈ ℝ^d` (`v_{-1} = 0` at `k = 0`). -/
noncomputable def StochasticAdam.secondMomentPrev (adam : StochasticAdam d b Ω Ξ)
    (k : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm (adam.state k ω).secondMoment

/-- Definitional unfolding of `StochasticAdam.secondMomentPrev`. -/
theorem StochasticAdam.secondMomentPrev_def (adam : StochasticAdam d b Ω Ξ) (k : ℕ) (ω : Ω) :
    adam.secondMomentPrev k ω =
      (WithLp.equiv 2 (Fin d → ℝ)).symm (adam.state k ω).secondMoment := by rfl

/-- Mini-batch stochastic gradient `∇f_{B_k}(θ_k(ω))` at step `k`. -/
noncomputable def StochasticAdam.grad (adam : StochasticAdam d b Ω Ξ)
    (k : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  miniBatchGrad adam.gradOracle (adam.params k ω) (fun i ↦ adam.sample k i ω)

/-- Definitional unfolding of `StochasticAdam.grad`. -/
theorem StochasticAdam.grad_def (adam : StochasticAdam d b Ω Ξ) (k : ℕ) (ω : Ω) :
    adam.grad k ω =
      miniBatchGrad adam.gradOracle (adam.params k ω) (fun i ↦ adam.sample k i ω) := by rfl

/-- Recursive transition `adam.state (k + 1) ω = adamStep (adam.adamParams k) (adam.state k ω)
(adam.grad k ω).ofLp`. -/
@[simp, grind =] theorem StochasticAdam.state_succ (adam : StochasticAdam d b Ω Ξ)
    (k : ℕ) (ω : Ω) :
    adam.state (k + 1) ω =
      Optimization.adamStep (adam.adamParams k) (adam.state k ω) (adam.grad k ω).ofLp := by
  rfl

/-- Step counter invariant `(adam.state k ω).step = k`. -/
@[simp, grind =] theorem StochasticAdam.state_step (adam : StochasticAdam d b Ω Ξ)
    (k : ℕ) (ω : Ω) :
    (adam.state k ω).step = k := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih]

/-- Post-update first moment `m_k(ω) ∈ ℝ^d` at step `k`. -/
noncomputable def StochasticAdam.firstMoment (adam : StochasticAdam d b Ω Ξ)
    (k : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm (adam.state (k + 1) ω).firstMoment

/-- Definitional unfolding of `StochasticAdam.firstMoment`. -/
theorem StochasticAdam.firstMoment_def (adam : StochasticAdam d b Ω Ξ) (k : ℕ) (ω : Ω) :
    adam.firstMoment k ω =
      (WithLp.equiv 2 (Fin d → ℝ)).symm (adam.state (k + 1) ω).firstMoment := by rfl

/-- Post-update second moment `v_k(ω) ∈ ℝ^d` at step `k`. -/
noncomputable def StochasticAdam.secondMoment (adam : StochasticAdam d b Ω Ξ)
    (k : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm (adam.state (k + 1) ω).secondMoment

/-- Definitional unfolding of `StochasticAdam.secondMoment`. -/
theorem StochasticAdam.secondMoment_def (adam : StochasticAdam d b Ω Ξ) (k : ℕ) (ω : Ω) :
    adam.secondMoment k ω =
      (WithLp.equiv 2 (Fin d → ℝ)).symm (adam.state (k + 1) ω).secondMoment := by rfl

/-- Bias-corrected first moment `m̂_k(ω) = m_k(ω) / (1 - β_{1k}^{k+1})` at step `k`. -/
noncomputable def StochasticAdam.firstMomentHat (adam : StochasticAdam d b Ω Ξ)
    (k : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm
    (fun i ↦ Optimization.adamFirstMomentHat (adam.adamParams k) (adam.state (k + 1) ω) i)

/-- Definitional unfolding of `StochasticAdam.firstMomentHat`. -/
theorem StochasticAdam.firstMomentHat_def (adam : StochasticAdam d b Ω Ξ) (k : ℕ) (ω : Ω) :
    adam.firstMomentHat k ω =
      (WithLp.equiv 2 (Fin d → ℝ)).symm
        (fun i ↦
          Optimization.adamFirstMomentHat (adam.adamParams k) (adam.state (k + 1) ω) i) := by
  rfl

/-- Bias-corrected second moment `v̂_k(ω) = v_k(ω) / (1 - β_{2k}^{k+1})` at step `k`. -/
noncomputable def StochasticAdam.secondMomentHat (adam : StochasticAdam d b Ω Ξ)
    (k : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm
    (fun i ↦ Optimization.adamSecondMomentHat (adam.adamParams k) (adam.state (k + 1) ω) i)

/-- Definitional unfolding of `StochasticAdam.secondMomentHat`. -/
theorem StochasticAdam.secondMomentHat_def (adam : StochasticAdam d b Ω Ξ) (k : ℕ) (ω : Ω) :
    adam.secondMomentHat k ω =
      (WithLp.equiv 2 (Fin d → ℝ)).symm
        (fun i ↦
          Optimization.adamSecondMomentHat (adam.adamParams k) (adam.state (k + 1) ω) i) := by
  rfl

/-- Diagonal entries `√(v̂_{k,i}(ω))` of the preconditioning matrix `H_k`. -/
noncomputable def StochasticAdam.precDiag (adam : StochasticAdam d b Ω Ξ)
    (k : ℕ) (ω : Ω) (i : Fin d) : ℝ :=
  Real.sqrt ((adam.secondMomentHat k ω).ofLp i)

/-- Definitional unfolding of `StochasticAdam.precDiag`. -/
theorem StochasticAdam.precDiag_def (adam : StochasticAdam d b Ω Ξ)
    (k : ℕ) (ω : Ω) (i : Fin d) :
    adam.precDiag k ω i = Real.sqrt ((adam.secondMomentHat k ω).ofLp i) := by rfl

/-- Diagonal entries `v̂_{k,i}(ω)^{1/4}` of `H_k^{1/2}`. -/
noncomputable def StochasticAdam.precRootDiag (adam : StochasticAdam d b Ω Ξ)
    (k : ℕ) (ω : Ω) (i : Fin d) : ℝ :=
  ((adam.secondMomentHat k ω).ofLp i) ^ ((1 : ℝ) / 4)

/-- Definitional unfolding of `StochasticAdam.precRootDiag`. -/
theorem StochasticAdam.precRootDiag_def (adam : StochasticAdam d b Ω Ξ)
    (k : ℕ) (ω : Ω) (i : Fin d) :
    adam.precRootDiag k ω i = ((adam.secondMomentHat k ω).ofLp i) ^ ((1 : ℝ) / 4) := by rfl

/-- Adam search direction `d_k(ω) = -H_k^{-1} m̂_k(ω)`. -/
noncomputable def StochasticAdam.updateDir (adam : StochasticAdam d b Ω Ξ)
    (k : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm
    (fun i ↦ -((adam.firstMomentHat k ω).ofLp i / Real.sqrt ((adam.secondMomentHat k ω).ofLp i)))

/-- Definitional unfolding of `StochasticAdam.updateDir`. -/
theorem StochasticAdam.updateDir_def (adam : StochasticAdam d b Ω Ξ) (k : ℕ) (ω : Ω) :
    adam.updateDir k ω =
      (WithLp.equiv 2 (Fin d → ℝ)).symm
        (fun i ↦
          -((adam.firstMomentHat k ω).ofLp i / Real.sqrt ((adam.secondMomentHat k ω).ofLp i))) := by
  rfl

/-- Coordinatewise squared stochastic gradient supremum `M := sup {g_{k,i}^2}`. -/
noncomputable def StochasticAdam.gradSqSup (adam : StochasticAdam d b Ω Ξ) : ℝ :=
  sSup {r : ℝ | ∃ k ω i, ((adam.grad k ω).ofLp i) ^ 2 = r}

/-- Definitional unfolding of `StochasticAdam.gradSqSup`. -/
theorem StochasticAdam.gradSqSup_def (adam : StochasticAdam d b Ω Ξ) :
    adam.gradSqSup = sSup {r : ℝ | ∃ k ω i, ((adam.grad k ω).ofLp i) ^ 2 = r} := by rfl

/-- Coordinatewise second-moment infimum `v_* := inf {v_{k,i}}`. -/
noncomputable def StochasticAdam.secondMomentInf (adam : StochasticAdam d b Ω Ξ) : ℝ :=
  sInf {r : ℝ | ∃ k ω i, (adam.secondMoment k ω).ofLp i = r}

/-- Definitional unfolding of `StochasticAdam.secondMomentInf`. -/
theorem StochasticAdam.secondMomentInf_def (adam : StochasticAdam d b Ω Ξ) :
    adam.secondMomentInf = sInf {r : ℝ | ∃ k ω i, (adam.secondMoment k ω).ofLp i = r} := by rfl

/-- Coordinatewise squared parameter difference supremum
`D̃(θ) := sup {(θ_{k,i} - θ_i)^2}`. -/
noncomputable def StochasticAdam.coordDiffSqSup (adam : StochasticAdam d b Ω Ξ)
    (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup {r : ℝ | ∃ k ω i, ((adam.params k ω).ofLp i - θ.ofLp i) ^ 2 = r}

/-- Definitional unfolding of `StochasticAdam.coordDiffSqSup`. -/
theorem StochasticAdam.coordDiffSqSup_def (adam : StochasticAdam d b Ω Ξ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    adam.coordDiffSqSup θ =
      sSup {r : ℝ | ∃ k ω i, ((adam.params k ω).ofLp i - θ.ofLp i) ^ 2 = r} := by rfl

/-- Monotone bias-corrected second-moment condition `v̂_{k,i} ≤ v̂_{k+1,i}`. -/
def StochasticAdam.IsMonotoneSecondMomentHat (adam : StochasticAdam d b Ω Ξ) : Prop :=
  ∀ k ω i, (adam.secondMomentHat k ω).ofLp i ≤ (adam.secondMomentHat (k + 1) ω).ofLp i

/-- Characterization of `StochasticAdam.IsMonotoneSecondMomentHat`. -/
@[simp, grind =] theorem StochasticAdam.isMonotoneSecondMomentHat_iff
    (adam : StochasticAdam d b Ω Ξ) :
    adam.IsMonotoneSecondMomentHat ↔
      ∀ k ω i, (adam.secondMomentHat k ω).ofLp i ≤ (adam.secondMomentHat (k + 1) ω).ofLp i := by
  rfl

@[simp, grind =] theorem StochasticAdam.params_zero (adam : StochasticAdam d b Ω Ξ) (ω : Ω) :
    adam.params 0 ω = adam.initParams := by
  ext i
  simp [StochasticAdam.params_def]

@[simp, grind =] theorem StochasticAdam.firstMomentPrev_zero
    (adam : StochasticAdam d b Ω Ξ) (ω : Ω) :
    adam.firstMomentPrev 0 ω = 0 := by
  ext i
  simp [StochasticAdam.firstMomentPrev_def]

@[simp, grind =] theorem StochasticAdam.secondMomentPrev_zero
    (adam : StochasticAdam d b Ω Ξ) (ω : Ω) :
    adam.secondMomentPrev 0 ω = 0 := by
  ext i
  simp [StochasticAdam.secondMomentPrev_def]

@[simp, grind =] theorem StochasticAdam.firstMomentPrev_succ
    (adam : StochasticAdam d b Ω Ξ) (k : ℕ) (ω : Ω) :
    adam.firstMomentPrev (k + 1) ω = adam.firstMoment k ω := by
  ext i
  simp [StochasticAdam.firstMomentPrev_def, StochasticAdam.firstMoment_def]

@[simp, grind =] theorem StochasticAdam.secondMomentPrev_succ
    (adam : StochasticAdam d b Ω Ξ) (k : ℕ) (ω : Ω) :
    adam.secondMomentPrev (k + 1) ω = adam.secondMoment k ω := by
  ext i
  simp [StochasticAdam.secondMomentPrev_def, StochasticAdam.secondMoment_def]

@[simp, grind =] theorem StochasticAdam.firstMoment_apply
    (adam : StochasticAdam d b Ω Ξ) (k : ℕ) (ω : Ω) (i : Fin d) :
    (adam.firstMoment k ω).ofLp i =
      adam.beta1 k * (adam.firstMomentPrev k ω).ofLp i +
        (1 - adam.beta1 k) * (adam.grad k ω).ofLp i := by
  simp [StochasticAdam.firstMoment_def, StochasticAdam.firstMomentPrev_def]

/-- Vector recurrence `m_k(ω) = β_{1k} • m_{k-1}(ω) + (1 - β_{1k}) • ∇f_{B_k}(θ_k(ω))`. -/
theorem StochasticAdam.firstMoment_eq (adam : StochasticAdam d b Ω Ξ) (k : ℕ) (ω : Ω) :
    adam.firstMoment k ω =
      adam.beta1 k • adam.firstMomentPrev k ω + (1 - adam.beta1 k) • adam.grad k ω := by
  ext i
  simp

/-- One-step first-moment difference `m_k - m_{k-1} = (1 - β_{1k}) • (∇f_{B_k}(θ_k) - m_{k-1})`. -/
theorem StochasticAdam.firstMoment_sub_firstMomentPrev
    (adam : StochasticAdam d b Ω Ξ) (k : ℕ) (ω : Ω) :
    adam.firstMoment k ω - adam.firstMomentPrev k ω =
      (1 - adam.beta1 k) • (adam.grad k ω - adam.firstMomentPrev k ω) := by
  ext i
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, StochasticAdam.firstMoment_apply]
  ring

@[simp, grind =] theorem StochasticAdam.secondMoment_apply
    (adam : StochasticAdam d b Ω Ξ) (k : ℕ) (ω : Ω) (i : Fin d) :
    (adam.secondMoment k ω).ofLp i =
      adam.beta2 k * (adam.secondMomentPrev k ω).ofLp i +
        (1 - adam.beta2 k) * ((adam.grad k ω).ofLp i) ^ 2 := by
  simp [StochasticAdam.secondMoment_def, StochasticAdam.secondMomentPrev_def]

@[simp, grind =] theorem StochasticAdam.firstMomentHat_apply
    (adam : StochasticAdam d b Ω Ξ) (k : ℕ) (ω : Ω) (i : Fin d) :
    (adam.firstMomentHat k ω).ofLp i =
      (adam.firstMoment k ω).ofLp i / (1 - adam.beta1 k ^ (k + 1)) := by
  simp [StochasticAdam.firstMomentHat_def, StochasticAdam.firstMoment_def,
    Optimization.adamFirstMomentHat_def]

/-- Vector identity `m̂_k(ω) = (1 - β_{1k}^{k+1})⁻¹ • m_k(ω)`. -/
theorem StochasticAdam.firstMomentHat_eq (adam : StochasticAdam d b Ω Ξ) (k : ℕ) (ω : Ω) :
    adam.firstMomentHat k ω = (1 - adam.beta1 k ^ (k + 1))⁻¹ • adam.firstMoment k ω := by
  ext i
  simp [div_eq_inv_mul]

/-- Vector identity `m_k(ω) = (1 - β_{1k}^{k+1}) • m̂_k(ω)` when `1 - β_{1k}^{k+1} ≠ 0`. -/
theorem StochasticAdam.firstMoment_eq_smul_firstMomentHat
    (adam : StochasticAdam d b Ω Ξ) (k : ℕ) (ω : Ω)
    (hden : 1 - adam.beta1 k ^ (k + 1) ≠ 0) :
    adam.firstMoment k ω = (1 - adam.beta1 k ^ (k + 1)) • adam.firstMomentHat k ω := by
  ext i
  simp only [PiLp.smul_apply, smul_eq_mul, StochasticAdam.firstMomentHat_apply]
  field_simp [hden]

@[simp, grind =] theorem StochasticAdam.secondMomentHat_apply
    (adam : StochasticAdam d b Ω Ξ) (k : ℕ) (ω : Ω) (i : Fin d) :
    (adam.secondMomentHat k ω).ofLp i =
      (adam.secondMoment k ω).ofLp i / (1 - adam.beta2 k ^ (k + 1)) := by
  simp [StochasticAdam.secondMomentHat_def, StochasticAdam.secondMoment_def,
    Optimization.adamSecondMomentHat_def]

@[simp, grind =] theorem StochasticAdam.updateDir_apply
    (adam : StochasticAdam d b Ω Ξ) (k : ℕ) (ω : Ω) (i : Fin d) :
    (adam.updateDir k ω).ofLp i =
      -((adam.firstMomentHat k ω).ofLp i / Real.sqrt ((adam.secondMomentHat k ω).ofLp i)) := by
  simp [StochasticAdam.updateDir_def]

@[simp, grind =] theorem StochasticAdam.params_succ_apply
    (adam : StochasticAdam d b Ω Ξ) (k : ℕ) (ω : Ω) (i : Fin d) :
    (adam.params (k + 1) ω).ofLp i =
      (adam.params k ω).ofLp i -
        adam.lr k *
          ((adam.firstMomentHat k ω).ofLp i / Real.sqrt ((adam.secondMomentHat k ω).ofLp i)) := by
  simp [StochasticAdam.params_def, StochasticAdam.firstMomentHat_def,
    StochasticAdam.secondMomentHat_def, Optimization.adamFirstMomentHat_def,
    Optimization.adamSecondMomentHat_def]

/-- Vector update identity `θ_{k+1}(ω) = θ_k(ω) + α_k • d_k(ω)`. -/
theorem StochasticAdam.params_succ_eq_add_smul_updateDir
    (adam : StochasticAdam d b Ω Ξ) (k : ℕ) (ω : Ω) :
    adam.params (k + 1) ω = adam.params k ω + adam.lr k • adam.updateDir k ω := by
  ext i
  simp [sub_eq_add_neg]

/-- Coordinatewise nonnegativity `0 ≤ v_{k,i}(ω)` whenever `β_{2j} ∈ [0, 1]` for all `j`. -/
theorem StochasticAdam.secondMoment_nonneg (adam : StochasticAdam d b Ω Ξ)
    (hβ2_0 : ∀ j, 0 ≤ adam.beta2 j) (hβ2_1 : ∀ j, adam.beta2 j ≤ 1)
    (k : ℕ) (ω : Ω) (i : Fin d) :
    0 ≤ (adam.secondMoment k ω).ofLp i := by
  induction k with
  | zero =>
    rw [StochasticAdam.secondMoment_apply, StochasticAdam.secondMomentPrev_zero]
    simp only [PiLp.zero_apply, mul_zero, zero_add]
    exact mul_nonneg (sub_nonneg.mpr (hβ2_1 0)) (sq_nonneg _)
  | succ k ih =>
    rw [StochasticAdam.secondMoment_apply, StochasticAdam.secondMomentPrev_succ]
    exact add_nonneg (mul_nonneg (hβ2_0 (k + 1)) ih)
      (mul_nonneg (sub_nonneg.mpr (hβ2_1 (k + 1))) (sq_nonneg _))

/-- Coordinatewise nonnegativity `0 ≤ v̂_{k,i}(ω)` whenever `β_{2j} ∈ [0, 1)` for all `j`. -/
theorem StochasticAdam.secondMomentHat_nonneg (adam : StochasticAdam d b Ω Ξ)
    (hβ2_0 : ∀ j, 0 ≤ adam.beta2 j) (hβ2_1 : ∀ j, adam.beta2 j < 1)
    (k : ℕ) (ω : Ω) (i : Fin d) :
    0 ≤ (adam.secondMomentHat k ω).ofLp i := by
  rw [StochasticAdam.secondMomentHat_apply]
  exact div_nonneg (adam.secondMoment_nonneg hβ2_0 (fun j ↦ (hβ2_1 j).le) k ω i)
    (sub_nonneg.mpr (pow_le_one₀ (hβ2_0 k) (hβ2_1 k).le))

/-- Nonnegativity of `adam.precDiag k ω i`. -/
theorem StochasticAdam.precDiag_nonneg (adam : StochasticAdam d b Ω Ξ)
    (k : ℕ) (ω : Ω) (i : Fin d) :
    0 ≤ adam.precDiag k ω i :=
  Real.sqrt_nonneg _

/-- Squaring `adam.precRootDiag k ω i` yields `adam.precDiag k ω i` when `0 ≤ v̂_{k,i}(ω)`. -/
theorem StochasticAdam.precRootDiag_sq_eq_precDiag (adam : StochasticAdam d b Ω Ξ)
    (k : ℕ) (ω : Ω) (i : Fin d) (hv : 0 ≤ (adam.secondMomentHat k ω).ofLp i) :
    (adam.precRootDiag k ω i) ^ 2 = adam.precDiag k ω i := by
  rw [StochasticAdam.precRootDiag_def, StochasticAdam.precDiag_def, Real.sqrt_eq_rpow,
    ← Real.rpow_natCast, ← Real.rpow_mul hv]
  norm_num

/-- Coordinatewise upper bound `v_{k,i}(ω) ≤ M` when `β_{2j} ∈ [0, 1]` and `g_{j,i}^2 ≤ M`. -/
theorem StochasticAdam.secondMoment_le_of_sq_le (adam : StochasticAdam d b Ω Ξ)
    (hβ2_0 : ∀ j, 0 ≤ adam.beta2 j) (hβ2_1 : ∀ j, adam.beta2 j ≤ 1)
    {M : ℝ} (hM : ∀ j ω' i', ((adam.grad j ω').ofLp i') ^ 2 ≤ M)
    (k : ℕ) (ω : Ω) (i : Fin d) :
    (adam.secondMoment k ω).ofLp i ≤ M := by
  have hM0 : 0 ≤ M := le_trans (sq_nonneg _) (hM 0 ω i)
  induction k with
  | zero =>
    rw [StochasticAdam.secondMoment_apply, StochasticAdam.secondMomentPrev_zero]
    simp only [PiLp.zero_apply, mul_zero, zero_add]
    calc
      (1 - adam.beta2 0) * ((adam.grad 0 ω).ofLp i) ^ 2
          ≤ (1 - adam.beta2 0) * M :=
            mul_le_mul_of_nonneg_left (hM 0 ω i) (sub_nonneg.mpr (hβ2_1 0))
      _ ≤ 1 * M := mul_le_mul_of_nonneg_right (by linarith [hβ2_0 0]) hM0
      _ = M := one_mul M
  | succ k ih =>
    rw [StochasticAdam.secondMoment_apply, StochasticAdam.secondMomentPrev_succ]
    calc
      adam.beta2 (k + 1) * (adam.secondMoment k ω).ofLp i +
          (1 - adam.beta2 (k + 1)) * ((adam.grad (k + 1) ω).ofLp i) ^ 2
          ≤ adam.beta2 (k + 1) * M + (1 - adam.beta2 (k + 1)) * M :=
            add_le_add (mul_le_mul_of_nonneg_left ih (hβ2_0 (k + 1)))
              (mul_le_mul_of_nonneg_left (hM (k + 1) ω i) (sub_nonneg.mpr (hβ2_1 (k + 1))))
      _ = M := by ring

/-- Boundedness of `{g_{k,i}(ω)^2}` when `‖adam.grad k ω‖ ≤ B` for all `k, ω`. -/
theorem StochasticAdam.bddAbove_gradSq (adam : StochasticAdam d b Ω Ξ)
    {B : ℝ} (hB : ∀ k ω, ‖adam.grad k ω‖ ≤ B) :
    BddAbove {r : ℝ | ∃ k ω i, ((adam.grad k ω).ofLp i) ^ 2 = r} := by
  refine ⟨B ^ 2, ?_⟩
  rintro r ⟨k, ω, i, rfl⟩
  have hi : ((adam.grad k ω).ofLp i) ^ 2 ≤ ‖adam.grad k ω‖ ^ 2 := by
    rw [euclidean_norm_sq_eq_sum]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  exact le_trans hi (sq_le_sq' (by linarith [norm_nonneg (adam.grad k ω), hB k ω]) (hB k ω))

/-- Coordinatewise squared gradient is bounded above by `adam.gradSqSup` under `(A1)`. -/
theorem StochasticAdam.grad_sq_le_gradSqSup (adam : StochasticAdam d b Ω Ξ)
    {B : ℝ} (hB : ∀ k ω, ‖adam.grad k ω‖ ≤ B) (k : ℕ) (ω : Ω) (i : Fin d) :
    ((adam.grad k ω).ofLp i) ^ 2 ≤ adam.gradSqSup :=
  le_csSup (adam.bddAbove_gradSq hB) ⟨k, ω, i, rfl⟩

/-- Coordinatewise second moment is bounded above by `adam.gradSqSup` under `(A1)` and
`β_{2j} ∈ [0, 1]`. -/
theorem StochasticAdam.secondMoment_le_gradSqSup (adam : StochasticAdam d b Ω Ξ)
    (hβ2_0 : ∀ j, 0 ≤ adam.beta2 j) (hβ2_1 : ∀ j, adam.beta2 j ≤ 1)
    {B : ℝ} (hB : ∀ k ω, ‖adam.grad k ω‖ ≤ B) (k : ℕ) (ω : Ω) (i : Fin d) :
    (adam.secondMoment k ω).ofLp i ≤ adam.gradSqSup :=
  adam.secondMoment_le_of_sq_le hβ2_0 hβ2_1 (adam.grad_sq_le_gradSqSup hB) k ω i

/-- Bias-corrected second moment upper bound
`v̂_{k,i}(ω) ≤ M / (1 - β_{2k}^{k+1})`. -/
theorem StochasticAdam.secondMomentHat_le_gradSqSup_div (adam : StochasticAdam d b Ω Ξ)
    (hβ2_0 : ∀ j, 0 ≤ adam.beta2 j) (hβ2_1 : ∀ j, adam.beta2 j < 1)
    {B : ℝ} (hB : ∀ k ω, ‖adam.grad k ω‖ ≤ B) (k : ℕ) (ω : Ω) (i : Fin d) :
    (adam.secondMomentHat k ω).ofLp i ≤ adam.gradSqSup / (1 - adam.beta2 k ^ (k + 1)) := by
  rw [StochasticAdam.secondMomentHat_apply]
  have hden : 0 < 1 - adam.beta2 k ^ (k + 1) :=
    sub_pos.mpr (pow_lt_one₀ (hβ2_0 k) (hβ2_1 k) (Nat.succ_ne_zero k))
  exact div_le_div_of_nonneg_right
    (adam.secondMoment_le_gradSqSup hβ2_0 (fun j ↦ (hβ2_1 j).le) hB k ω i) hden.le

/-- Lower-boundedness of `{v_{k,i}(ω)}` by `0` when `β_{2j} ∈ [0, 1]`. -/
theorem StochasticAdam.bddBelow_secondMoment (adam : StochasticAdam d b Ω Ξ)
    (hβ2_0 : ∀ j, 0 ≤ adam.beta2 j) (hβ2_1 : ∀ j, adam.beta2 j ≤ 1) :
    BddBelow {r : ℝ | ∃ k ω i, (adam.secondMoment k ω).ofLp i = r} :=
  ⟨0, by rintro r ⟨k, ω, i, rfl⟩; exact adam.secondMoment_nonneg hβ2_0 hβ2_1 k ω i⟩

/-- Coordinatewise lower bound `v_* ≤ v_{k,i}(ω)` when `β_{2j} ∈ [0, 1]`. -/
theorem StochasticAdam.secondMomentInf_le (adam : StochasticAdam d b Ω Ξ)
    (hβ2_0 : ∀ j, 0 ≤ adam.beta2 j) (hβ2_1 : ∀ j, adam.beta2 j ≤ 1)
    (k : ℕ) (ω : Ω) (i : Fin d) :
    adam.secondMomentInf ≤ (adam.secondMoment k ω).ofLp i :=
  csInf_le (adam.bddBelow_secondMoment hβ2_0 hβ2_1) ⟨k, ω, i, rfl⟩

/-- Ordering `v_* ≤ M` between second-moment infimum and squared-gradient supremum. -/
theorem StochasticAdam.secondMomentInf_le_gradSqSup (adam : StochasticAdam d b Ω Ξ)
    [Nonempty Ω] [NeZero d]
    (hβ2_0 : ∀ j, 0 ≤ adam.beta2 j) (hβ2_1 : ∀ j, adam.beta2 j ≤ 1)
    {B : ℝ} (hB : ∀ k ω, ‖adam.grad k ω‖ ≤ B) :
    adam.secondMomentInf ≤ adam.gradSqSup := by
  obtain ⟨ω₀⟩ := ‹Nonempty Ω›
  let i₀ : Fin d := ⟨0, NeZero.pos d⟩
  exact le_trans (adam.secondMomentInf_le hβ2_0 hβ2_1 0 ω₀ i₀)
    (adam.secondMoment_le_gradSqSup hβ2_0 hβ2_1 hB 0 ω₀ i₀)

/-- Strict positivity `0 < v̂_{k,i}(ω)` when `0 < v_*` and `β_{2j} ∈ [0, 1)`. -/
theorem StochasticAdam.secondMomentHat_pos (adam : StochasticAdam d b Ω Ξ)
    (hβ2_0 : ∀ j, 0 ≤ adam.beta2 j) (hβ2_1 : ∀ j, adam.beta2 j < 1)
    (hvStar : 0 < adam.secondMomentInf) (k : ℕ) (ω : Ω) (i : Fin d) :
    0 < (adam.secondMomentHat k ω).ofLp i := by
  rw [StochasticAdam.secondMomentHat_apply]
  have hden : 0 < 1 - adam.beta2 k ^ (k + 1) :=
    sub_pos.mpr (pow_lt_one₀ (hβ2_0 k) (hβ2_1 k) (Nat.succ_ne_zero k))
  have hv : 0 < (adam.secondMoment k ω).ofLp i :=
    lt_of_lt_of_le hvStar (adam.secondMomentInf_le hβ2_0 (fun j ↦ (hβ2_1 j).le) k ω i)
  exact div_pos hv hden

/-- Boundedness of `{(θ_{k,i}(ω) - θ_i)^2}` under `(A2)`. -/
theorem StochasticAdam.bddAbove_coordDiffSq (adam : StochasticAdam d b Ω Ξ)
    (θ : EuclideanSpace ℝ (Fin d)) {D : ℝ} (hD : ∀ k ω, ‖adam.params k ω - θ‖ ≤ D) :
    BddAbove {r : ℝ | ∃ k ω i, ((adam.params k ω).ofLp i - θ.ofLp i) ^ 2 = r} := by
  refine ⟨D ^ 2, ?_⟩
  rintro r ⟨k, ω, i, rfl⟩
  have hi : ((adam.params k ω).ofLp i - θ.ofLp i) ^ 2 ≤ ‖adam.params k ω - θ‖ ^ 2 := by
    rw [euclidean_norm_sq_eq_sum]
    simpa only [PiLp.sub_apply] using
      Finset.single_le_sum (fun j _ ↦ sq_nonneg ((adam.params k ω).ofLp j - θ.ofLp j))
        (Finset.mem_univ i)
  exact le_trans hi (sq_le_sq' (by linarith [norm_nonneg (adam.params k ω - θ), hD k ω]) (hD k ω))

/-- Coordinatewise squared difference bound `(θ_{k,i}(ω) - θ_i)^2 ≤ D̃(θ)` under `(A2)`. -/
theorem StochasticAdam.coordDiff_sq_le_coordDiffSqSup (adam : StochasticAdam d b Ω Ξ)
    (θ : EuclideanSpace ℝ (Fin d)) {D : ℝ} (hD : ∀ k ω, ‖adam.params k ω - θ‖ ≤ D)
    (k : ℕ) (ω : Ω) (i : Fin d) :
    ((adam.params k ω).ofLp i - θ.ofLp i) ^ 2 ≤ adam.coordDiffSqSup θ :=
  le_csSup (adam.bddAbove_coordDiffSq θ hD) ⟨k, ω, i, rfl⟩

/-- Nonnegativity of `adam.coordDiffSqSup θ` when `Nonempty Ω` and `NeZero d`. -/
theorem StochasticAdam.coordDiffSqSup_nonneg (adam : StochasticAdam d b Ω Ξ)
    [Nonempty Ω] [NeZero d] (θ : EuclideanSpace ℝ (Fin d))
    {D : ℝ} (hD : ∀ k ω, ‖adam.params k ω - θ‖ ≤ D) :
    0 ≤ adam.coordDiffSqSup θ := by
  obtain ⟨ω₀⟩ := ‹Nonempty Ω›
  exact le_trans (sq_nonneg _) (adam.coordDiff_sq_le_coordDiffSqSup θ hD 0 ω₀ ⟨0, NeZero.pos d⟩)

/-- Weighted inner product identity
`⟨θ_k - θ, d_k⟩_{H_k} = ⟨θ - θ_k, m̂_k⟩`. -/
theorem StochasticAdam.diagInner_precDiag_updateDir (adam : StochasticAdam d b Ω Ξ)
    (hβ2_0 : ∀ j, 0 ≤ adam.beta2 j) (hβ2_1 : ∀ j, adam.beta2 j < 1)
    (hvStar : 0 < adam.secondMomentInf) (k : ℕ) (ω : Ω) (θ : EuclideanSpace ℝ (Fin d)) :
    diagInner (adam.precDiag k ω) (adam.params k ω - θ) (adam.updateDir k ω) =
      ⟪θ - adam.params k ω, adam.firstMomentHat k ω⟫_ℝ := by
  rw [diagInner_def, euclidean_inner_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpos : 0 < Real.sqrt ((adam.secondMomentHat k ω).ofLp i) :=
    Real.sqrt_pos.mpr (adam.secondMomentHat_pos hβ2_0 hβ2_1 hvStar k ω i)
  simp only [PiLp.sub_apply, StochasticAdam.precDiag_def, StochasticAdam.updateDir_apply]
  field_simp [hpos.ne']
  ring

/-- General weighted inner product identity `⟨x, d_k⟩_{H_k} = -⟪x, m̂_k⟫` for any `x ∈ ℝ^d`. -/
theorem StochasticAdam.diagInner_precDiag_updateDir_right (adam : StochasticAdam d b Ω Ξ)
    (hβ2_0 : ∀ j, 0 ≤ adam.beta2 j) (hβ2_1 : ∀ j, adam.beta2 j < 1)
    (hvStar : 0 < adam.secondMomentInf) (k : ℕ) (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) :
    diagInner (adam.precDiag k ω) x (adam.updateDir k ω) =
      -⟪x, adam.firstMomentHat k ω⟫_ℝ := by
  rw [diagInner_def, euclidean_inner_eq_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpos : 0 < Real.sqrt ((adam.secondMomentHat k ω).ofLp i) :=
    Real.sqrt_pos.mpr (adam.secondMomentHat_pos hβ2_0 hβ2_1 hvStar k ω i)
  simp only [StochasticAdam.precDiag_def, StochasticAdam.updateDir_apply]
  field_simp [hpos.ne']

/-- Pathwise bound `‖m_k(ω)‖ ≤ B` when `β_{1j} ∈ [0, 1]` and `‖∇f_{B_j}(θ_j(ω))‖ ≤ B` (`(A1)`). -/
theorem StochasticAdam.norm_firstMoment_le_of_grad_le (adam : StochasticAdam d b Ω Ξ)
    (hβ1_0 : ∀ j, 0 ≤ adam.beta1 j) (hβ1_1 : ∀ j, adam.beta1 j ≤ 1)
    {B : ℝ} (hB : ∀ j ω', ‖adam.grad j ω'‖ ≤ B) (k : ℕ) (ω : Ω) :
    ‖adam.firstMoment k ω‖ ≤ B := by
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB 0 ω)
  induction k with
  | zero =>
    rw [adam.firstMoment_eq 0 ω, adam.firstMomentPrev_zero ω, smul_zero, zero_add,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hβ1_1 0))]
    calc
      (1 - adam.beta1 0) * ‖adam.grad 0 ω‖
          ≤ (1 - adam.beta1 0) * B :=
            mul_le_mul_of_nonneg_left (hB 0 ω) (sub_nonneg.mpr (hβ1_1 0))
      _ ≤ 1 * B := mul_le_mul_of_nonneg_right (by linarith [hβ1_0 0]) hB0
      _ = B := one_mul B
  | succ k ih =>
    rw [adam.firstMoment_eq (k + 1) ω, adam.firstMomentPrev_succ k ω]
    calc
      ‖adam.beta1 (k + 1) • adam.firstMoment k ω + (1 - adam.beta1 (k + 1)) • adam.grad (k + 1) ω‖
          ≤ ‖adam.beta1 (k + 1) • adam.firstMoment k ω‖ +
              ‖(1 - adam.beta1 (k + 1)) • adam.grad (k + 1) ω‖ := norm_add_le _ _
      _ = adam.beta1 (k + 1) * ‖adam.firstMoment k ω‖ +
            (1 - adam.beta1 (k + 1)) * ‖adam.grad (k + 1) ω‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (hβ1_0 (k + 1)), abs_of_nonneg (sub_nonneg.mpr (hβ1_1 (k + 1)))]
      _ ≤ adam.beta1 (k + 1) * B + (1 - adam.beta1 (k + 1)) * B :=
          add_le_add (mul_le_mul_of_nonneg_left ih (hβ1_0 (k + 1)))
            (mul_le_mul_of_nonneg_left (hB (k + 1) ω) (sub_nonneg.mpr (hβ1_1 (k + 1))))
      _ = B := by ring

/-- Weighted squared norm identity
`α_k * (1 - β_{1k}^{k+1}) * ‖d_k‖_{H_k}^2 = ⟨θ_k - θ_{k+1}, m_k⟩` when
`1 - β_{1k}^{k+1} ≠ 0`. -/
theorem StochasticAdam.lr_mul_one_sub_pow_mul_diagNormSq_updateDir
    (adam : StochasticAdam d b Ω Ξ) (k : ℕ) (ω : Ω)
    (hden : 1 - adam.beta1 k ^ (k + 1) ≠ 0) :
    adam.lr k * (1 - adam.beta1 k ^ (k + 1)) *
        diagNormSq (adam.precDiag k ω) (adam.updateDir k ω) =
      ⟪adam.params k ω - adam.params (k + 1) ω, adam.firstMoment k ω⟫_ℝ := by
  rw [diagNormSq_eq_sum, euclidean_inner_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [PiLp.sub_apply, StochasticAdam.precDiag_def, StochasticAdam.updateDir_apply,
    StochasticAdam.params_succ_apply, StochasticAdam.firstMomentHat_apply]
  set s := Real.sqrt ((adam.secondMomentHat k ω).ofLp i)
  set m := (adam.firstMoment k ω).ofLp i
  rcases eq_or_ne s 0 with hs0 | hsne
  · simp [hs0]
  · field_simp [hsne, hden]
    ring

/-- Pathwise bound on `‖d_k(ω)‖_{H_k}^2` in terms of `v_*`, `1 - β_{2k}^{k+1}`, and
`‖m_k(ω)‖^2`. -/
theorem StochasticAdam.diagNormSq_updateDir_le (adam : StochasticAdam d b Ω Ξ)
    (hβ2_0 : ∀ j, 0 ≤ adam.beta2 j) (hβ2_1 : ∀ j, adam.beta2 j < 1)
    (hvStar : 0 < adam.secondMomentInf) (k : ℕ) (ω : Ω)
    (hden1 : 1 - adam.beta1 k ^ (k + 1) ≠ 0) :
    diagNormSq (adam.precDiag k ω) (adam.updateDir k ω) ≤
      Real.sqrt (1 - adam.beta2 k ^ (k + 1)) /
        ((1 - adam.beta1 k ^ (k + 1)) ^ 2 * Real.sqrt adam.secondMomentInf) *
        ‖adam.firstMoment k ω‖ ^ 2 := by
  rw [diagNormSq_eq_sum, euclidean_norm_sq_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hden2 : 0 < 1 - adam.beta2 k ^ (k + 1) :=
    sub_pos.mpr (pow_lt_one₀ (hβ2_0 k) (hβ2_1 k) (Nat.succ_ne_zero k))
  have hv : adam.secondMomentInf ≤ (adam.secondMoment k ω).ofLp i :=
    adam.secondMomentInf_le hβ2_0 (fun j ↦ (hβ2_1 j).le) k ω i
  have hvhat_pos : 0 < (adam.secondMomentHat k ω).ofLp i :=
    adam.secondMomentHat_pos hβ2_0 hβ2_1 hvStar k ω i
  have hsqrt_pos : 0 < Real.sqrt ((adam.secondMomentHat k ω).ofLp i) :=
    Real.sqrt_pos.mpr hvhat_pos
  have hvstar_pos : 0 < Real.sqrt adam.secondMomentInf := Real.sqrt_pos.mpr hvStar
  have hsqrt_lb : Real.sqrt adam.secondMomentInf / Real.sqrt (1 - adam.beta2 k ^ (k + 1)) ≤
      Real.sqrt ((adam.secondMomentHat k ω).ofLp i) := by
    rw [← Real.sqrt_div hvStar.le, StochasticAdam.secondMomentHat_apply]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hv hden2.le)
  have hinv_ub : (Real.sqrt ((adam.secondMomentHat k ω).ofLp i))⁻¹ ≤
      Real.sqrt (1 - adam.beta2 k ^ (k + 1)) / Real.sqrt adam.secondMomentInf := by
    rw [inv_eq_one_div, div_le_div_iff₀ hsqrt_pos hvstar_pos]
    have hmul := mul_le_mul_of_nonneg_right hsqrt_lb (Real.sqrt_nonneg (1 - adam.beta2 k ^ (k + 1)))
    rw [div_mul_cancel₀ _ (Real.sqrt_pos.mpr hden2).ne'] at hmul
    linarith
  simp only [StochasticAdam.precDiag_def, StochasticAdam.updateDir_apply,
    StochasticAdam.firstMomentHat_apply]
  have hterm : Real.sqrt ((adam.secondMomentHat k ω).ofLp i) *
      (-(((adam.firstMoment k ω).ofLp i / (1 - adam.beta1 k ^ (k + 1))) /
        Real.sqrt ((adam.secondMomentHat k ω).ofLp i))) ^ 2 =
      (Real.sqrt ((adam.secondMomentHat k ω).ofLp i))⁻¹ *
        ((adam.firstMoment k ω).ofLp i) ^ 2 / (1 - adam.beta1 k ^ (k + 1)) ^ 2 := by
    field_simp [hsqrt_pos.ne', hden1]
  rw [hterm]
  have hbound : (Real.sqrt ((adam.secondMomentHat k ω).ofLp i))⁻¹ *
      ((adam.firstMoment k ω).ofLp i) ^ 2 / (1 - adam.beta1 k ^ (k + 1)) ^ 2 ≤
      (Real.sqrt (1 - adam.beta2 k ^ (k + 1)) / Real.sqrt adam.secondMomentInf) *
        ((adam.firstMoment k ω).ofLp i) ^ 2 / (1 - adam.beta1 k ^ (k + 1)) ^ 2 := by
    gcongr
  refine hbound.trans_eq ?_
  field_simp [hvstar_pos.ne', hden1]

end StochasticAdamAPI

/-! ### Hyperparameter schedules (`\eqref{constant_lr}`, `\eqref{diminishing_lr}`, etc.) -/

section Schedules

/-- Constant hyperparameter schedule `k ↦ c`. -/
def constLr (c : ℝ) : ℕ → ℝ := fun _ ↦ c

@[simp, grind =] theorem constLr_apply (c : ℝ) (k : ℕ) : constLr c k = c := by rfl

/-- Diminishing learning rate `α_0 = 1`, `α_k = k^{-a}` for `k ≥ 1` (`\eqref{diminishing_lr}`). -/
noncomputable def diminishingLr (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => ((k + 1 : ℝ)) ^ (-a)

@[simp, grind =] theorem diminishingLr_zero (a : ℝ) : diminishingLr a 0 = 1 := by rfl

@[simp, grind =] theorem diminishingLr_succ (a : ℝ) (k : ℕ) :
    diminishingLr a (k + 1) = ((k + 1 : ℝ)) ^ (-a) := by rfl

/-- Diminishing learning rate `α_0 = 0`, `α_k = k^{-a}` for `k ≥ 1`
(`\eqref{diminishing_lr_2}`). -/
noncomputable def diminishingLrZero (a : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => ((k + 1 : ℝ)) ^ (-a)

@[simp, grind =] theorem diminishingLrZero_zero (a : ℝ) : diminishingLrZero a 0 = 0 := by rfl

@[simp, grind =] theorem diminishingLrZero_succ (a : ℝ) (k : ℕ) :
    diminishingLrZero a (k + 1) = ((k + 1 : ℝ)) ^ (-a) := by rfl

/-- Diminishing first-moment schedule `β_{10} = 0`, `β_{1k} = 1 - k^{-b₁}` (`k ≥ 1`). -/
noncomputable def diminishingBeta1 (b₁ : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => 1 - ((k + 1 : ℝ)) ^ (-b₁)

@[simp, grind =] theorem diminishingBeta1_zero (b₁ : ℝ) : diminishingBeta1 b₁ 0 = 0 := by rfl

@[simp, grind =] theorem diminishingBeta1_succ (b₁ : ℝ) (k : ℕ) :
    diminishingBeta1 b₁ (k + 1) = 1 - ((k + 1 : ℝ)) ^ (-b₁) := by rfl

/-- Diminishing second-moment schedule `β_{20} = 0`, `β_{2k} = (1 - k^{-b₂})^{1/(k+1)}`
(`k ≥ 1`). -/
noncomputable def diminishingBeta2 (b₂ : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => (1 - ((k + 1 : ℝ)) ^ (-b₂)) ^ (((k + 2 : ℝ))⁻¹)

@[simp, grind =] theorem diminishingBeta2_zero (b₂ : ℝ) : diminishingBeta2 b₂ 0 = 0 := by rfl

@[simp, grind =] theorem diminishingBeta2_succ (b₂ : ℝ) (k : ℕ) :
    diminishingBeta2 b₂ (k + 1) = (1 - ((k + 1 : ℝ)) ^ (-b₂)) ^ (((k + 2 : ℝ))⁻¹) := by rfl

/-- Antitonicity of `diminishingLr a` when `0 ≤ a`. -/
theorem diminishingLr_antitone {a : ℝ} (ha : 0 ≤ a) : Antitone (diminishingLr a) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  cases k with
  | zero =>
    simp only [diminishingLr_succ, diminishingLr_zero, Nat.cast_zero, zero_add, Real.one_rpow,
      le_refl]
  | succ k =>
    simp only [diminishingLr_succ]
    have hpos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
    have hle : (k + 1 : ℝ) ≤ ((k + 1 : ℕ) + 1 : ℝ) := by push_cast; linarith
    rw [Real.rpow_neg hpos.le, Real.rpow_neg (by positivity)]
    exact inv_anti₀ (Real.rpow_pos_of_pos hpos a) (Real.rpow_le_rpow hpos.le hle ha)

/-- Antitonicity of `diminishingLrZero a` on `{k | 1 ≤ k}` when `0 ≤ a`. -/
theorem diminishingLrZero_antitoneOn {a : ℝ} (ha : 0 ≤ a) :
    AntitoneOn (diminishingLrZero a) (Set.Ici 1) := by
  intro j hj k hk hjk
  have hj1 : 1 ≤ j := Set.mem_Ici.mp hj
  have hk1 : 1 ≤ k := Set.mem_Ici.mp hk
  obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simpa only [diminishingLrZero_succ, ← diminishingLr_succ] using diminishingLr_antitone ha hjk

/-- Nonnegativity of `diminishingBeta1 b₁ k` for all `k` when `0 < b₁`. -/
theorem diminishingBeta1_nonneg {b₁ : ℝ} (hb₁ : 0 < b₁) (k : ℕ) :
    0 ≤ diminishingBeta1 b₁ k := by
  cases k with
  | zero => simp
  | succ k =>
    simp only [diminishingBeta1_succ, sub_nonneg]
    rw [Real.rpow_neg (by positivity)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by exact_mod_cast Nat.succ_pos k) hb₁.le)

/-- Strict upper bound `diminishingBeta1 b₁ k < 1` for all `b₁ : ℝ` and `k : ℕ`. -/
theorem diminishingBeta1_lt_one (b₁ : ℝ) (k : ℕ) :
    diminishingBeta1 b₁ k < 1 := by
  cases k with
  | zero => simp
  | succ k =>
    simp only [diminishingBeta1_succ, sub_lt_self_iff]
    exact Real.rpow_pos_of_pos (by positivity) _

/-- Strict positivity `0 < diminishingBeta1 b₁ k` for `k ≥ 2` when `0 < b₁`. -/
theorem diminishingBeta1_pos_of_two_le {b₁ : ℝ} (hb₁ : 0 < b₁) {k : ℕ} (hk : 2 ≤ k) :
    0 < diminishingBeta1 b₁ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp only [diminishingBeta1_succ, sub_pos]
  rw [Real.rpow_neg (by positivity)]
  have hm : (1 : ℝ) < (m + 1 : ℝ) := by exact_mod_cast (by omega : 1 < m + 1)
  exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hm hb₁)

/-- Exact bias-correction denominator `1 - (diminishingBeta2 b₂ k) ^ (k + 1) = k ^ (-b₂)` for
`k ≥ 1` and `0 < b₂`. -/
theorem one_sub_diminishingBeta2_pow_succ {b₂ : ℝ} (hb₂ : 0 < b₂) {k : ℕ} (hk : 1 ≤ k) :
    1 - (diminishingBeta2 b₂ k) ^ (k + 1) = (k : ℝ) ^ (-b₂) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp only [diminishingBeta2_succ]
  have hnonneg : 0 ≤ 1 - ((m + 1 : ℝ)) ^ (-b₂) := by
    rw [sub_nonneg, Real.rpow_neg (by positivity)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by exact_mod_cast Nat.succ_pos m) hb₂.le)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnonneg]
  have hne : (m + 2 : ℝ) ≠ 0 := by positivity
  have hexp : (((m + 2 : ℝ))⁻¹ * ((m + 1 + 1 : ℕ) : ℝ)) = 1 := by
    push_cast
    field_simp [hne]
    ring
  rw [hexp, Real.rpow_one, sub_sub_cancel]
  push_cast
  rfl

/-- Nonnegativity of `diminishingBeta2 b₂ k` for all `k` when `0 < b₂`. -/
theorem diminishingBeta2_nonneg {b₂ : ℝ} (hb₂ : 0 < b₂) (k : ℕ) :
    0 ≤ diminishingBeta2 b₂ k := by
  cases k with
  | zero => simp
  | succ k =>
    simp only [diminishingBeta2_succ]
    have hnonneg : 0 ≤ 1 - ((k + 1 : ℝ)) ^ (-b₂) := by
      rw [sub_nonneg, Real.rpow_neg (by positivity)]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by exact_mod_cast Nat.succ_pos k) hb₂.le)
    exact Real.rpow_nonneg hnonneg _

/-- Strict upper bound `diminishingBeta2 b₂ k < 1` for all `k` when `0 < b₂`. -/
theorem diminishingBeta2_lt_one {b₂ : ℝ} (hb₂ : 0 < b₂) (k : ℕ) :
    diminishingBeta2 b₂ k < 1 := by
  cases k with
  | zero => simp
  | succ k =>
    simp only [diminishingBeta2_succ]
    have hlt : 1 - ((k + 1 : ℝ)) ^ (-b₂) < 1 := by
      rw [sub_lt_self_iff]
      exact Real.rpow_pos_of_pos (by positivity) _
    exact Real.rpow_lt_one (by
      rw [sub_nonneg, Real.rpow_neg (by positivity)]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by exact_mod_cast Nat.succ_pos k) hb₂.le))
      hlt (by positivity)

end Schedules

end Papers.arxiv_2206_13290

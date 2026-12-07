module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Woocheol Choi, Jimyeong Kim, "On the
   convergence of decentralized gradient descent with diminishing stepsize, revisited",
   arXiv:2203.09079v2, https://arxiv.org/abs/2203.09079v2. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.StrongSmooth
public import PaperLib.LinearAlgebra.Matrix.ConsensusProjection
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import TauCeti.Analysis.Calculus.Gradient

/-!
# Problem Setup, Standing Cost Assumptions, and Constants for Decentralized Gradient Descent

This module formalizes the multi-agent objective, stacked and consensus-averaged state vectors,
decentralized gradient descent (DGD) iteration, Pythagorean consensus-optimality error split,
standing local smoothness and global strong-convexity assumptions, unique global minimizer, and
stepsize/bound constants from Woocheol Choi and Jimyeong Kim, *On the convergence of decentralized
gradient descent with diminishing stepsize, revisited* (`arXiv:2203.09079v2`, Sections 1 and 2).

## Main declarations

* **Problem, algorithm, and consensus error geometry**:
  - `Papers.arxiv_2203_09079.dgdTotalCost`, `Papers.arxiv_2203_09079.dgdAvg`,
    `Papers.arxiv_2203_09079.dgdReplicate`, `Papers.arxiv_2203_09079.dgdAvgVec`,
    `Papers.arxiv_2203_09079.dgdGradStack`, `Papers.arxiv_2203_09079.dgdStep`,
    `Papers.arxiv_2203_09079.dgdIter`.
  - `Papers.arxiv_2203_09079.norm_dgdReplicate`,
    `Papers.arxiv_2203_09079.norm_dgdAvgVec_sub_dgdReplicate`,
    `Papers.arxiv_2203_09079.norm_sub_dgdReplicate_sq`,
    `Papers.arxiv_2203_09079.sub_dgdAvgVec_eq_kronIdMap_consensusProjMatrix`,
    `Papers.arxiv_2203_09079.dgdAvg_dgdStep_of_mem_doublyStochastic`.
* **Smoothness, strong convexity, unique optimizer, and problem constants**:
  - `Papers.arxiv_2203_09079.IsSmoothCostFamily`, `Papers.arxiv_2203_09079.dgdMaxLip`,
    `Papers.arxiv_2203_09079.IsSmoothCostFamily.hasLipschitzGrad_dgdTotalCost`,
    `Papers.arxiv_2203_09079.strongConvexOn_dgdTotalCost_iff`,
    `Papers.arxiv_2203_09079.le_dgdMaxLip_of_strongConvexOn`,
    `Papers.arxiv_2203_09079.dgdOpt`, `Papers.arxiv_2203_09079.isMinOn_dgdOpt`,
    `Papers.arxiv_2203_09079.unique_isMinOn_dgdOpt`,
    `Papers.arxiv_2203_09079.gradient_dgdTotalCost_dgdOpt`,
    `Papers.arxiv_2203_09079.dgdOptVec`, `Papers.arxiv_2203_09079.dgdGradBound`.
  - `Papers.arxiv_2203_09079.dgdEta`, `Papers.arxiv_2203_09079.dgdStepD`,
    `Papers.arxiv_2203_09079.dgdR0`, `Papers.arxiv_2203_09079.dgdQ1`,
    `Papers.arxiv_2203_09079.dgdQ0`, `Papers.arxiv_2203_09079.dgdPowerStepsize`,
    `Papers.arxiv_2203_09079.dgdY1`, `Papers.arxiv_2203_09079.dgdY2`,
    `Papers.arxiv_2203_09079.dgdY3`, `Papers.arxiv_2203_09079.dgdY4`.

## Source correspondence

* `Unconstrained_DGD_with_general_stepsize.tex` (`arXiv:2203.09079v2`):
  - Section 1:
    - Eq. (1.1) (`line 115`): `dgdTotalCost`.
    - Eq. (1.2) (`line 119`): `dgdStep`, `dgdIter`.
    - Stacked and Euclidean norm conventions: `dgdReplicate`, `dgdAvg`, `dgdAvgVec`,
      `dgdGradStack`.
  - Section 2:
    - Assumption 1 (`line 193`, Eqs. (2.1), (2.2)):
      `IsSmoothCostFamily`, `dgdMaxLip`, `IsSmoothCostFamily.apply_le_add_inner_add_div_norm_sq`,
      `IsSmoothCostFamily.hasLipschitzGrad_dgdTotalCost`.
    - Assumption 2 (`line 204`, Eq. (2.3)): `strongConvexOn_dgdTotalCost_iff`,
      `le_dgdMaxLip_of_strongConvexOn`.
  - Section 2.1 (Eq. (2.4) at `line 240`, constants, Pythagorean split, and remainder terms):
    - `dgdOpt`, `dgdOptVec`, `dgdGradBound`, `dgdEta`, `dgdStepD`, `dgdR0`, `dgdQ1`, `dgdQ0`,
      `dgdPowerStepsize`, `dgdY1`, `dgdY2`, `dgdY3`, `dgdY4`, `norm_sub_dgdReplicate_sq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_09079

open Set PaperLib.Optimization.FirstOrder
open scoped Gradient InnerProductSpace Matrix

/-! ### 1. Problem Formulation, DGD Iteration, and Consensus Error Split -/

section ProblemAndVectors

variable {m d : ℕ}

/-- Average total cost `(m : ℝ)⁻¹ * ∑ i, f i x` over `m` agents on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def dgdTotalCost (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := (m : ℝ)⁻¹ * ∑ i, f i x

/-- Definitional formula for `dgdTotalCost`. -/
theorem dgdTotalCost_def (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : dgdTotalCost f x = (m : ℝ)⁻¹ * ∑ i, f i x := by rfl

@[simp, grind =] theorem dgdTotalCost_zero (x : EuclideanSpace ℝ (Fin d)) :
    dgdTotalCost (0 : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := by simp [dgdTotalCost_def]

/-- Empirical average `(m : ℝ)⁻¹ • ∑ i, X i` of a stacked multi-agent state `X`. -/
noncomputable def dgdAvg (X : PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := (m : ℝ)⁻¹ • ∑ i, X i

/-- Definitional formula for `dgdAvg`. -/
theorem dgdAvg_def (X : PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) :
    dgdAvg X = (m : ℝ)⁻¹ • ∑ i, X i := by rfl

@[simp, grind =] theorem dgdAvg_zero :
    dgdAvg (0 : PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) = 0 := by simp [dgdAvg_def]

/-- Additivity of `dgdAvg`. -/
theorem dgdAvg_add (X Y : PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) :
    dgdAvg (X + Y) = dgdAvg X + dgdAvg Y := by simp [dgdAvg_def, Finset.sum_add_distrib, smul_add]

/-- Subtractivity of `dgdAvg`. -/
theorem dgdAvg_sub (X Y : PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) :
    dgdAvg (X - Y) = dgdAvg X - dgdAvg Y := by simp [dgdAvg_def, Finset.sum_sub_distrib, smul_sub]

/-- Real scalar homogeneity of `dgdAvg`. -/
theorem dgdAvg_smul (c : ℝ) (X : PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) :
    dgdAvg (c • X) = c • dgdAvg X := by
  rw [dgdAvg_def, dgdAvg_def, smul_comm]; congr 1
  simpa using (Finset.smul_sum (r := c) (s := Finset.univ) (f := fun i ↦ X i)).symm

/-- Replicated `m`-agent consensus vector `(x, ..., x)` in `PiLp 2`. -/
def dgdReplicate (m : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun _ ↦ x

/-- Definitional formula for `dgdReplicate`. -/
theorem dgdReplicate_def (m : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    dgdReplicate m x = WithLp.toLp 2 fun _ ↦ x := by rfl

@[simp, grind =] theorem dgdReplicate_apply (m : ℕ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    dgdReplicate m x i = x := by rfl

@[simp, grind =] theorem dgdReplicate_zero (m : ℕ) :
    dgdReplicate m (0 : EuclideanSpace ℝ (Fin d)) = 0 :=
  WithLp.ofLp_injective 2 <| funext fun _ ↦ rfl

/-- Additivity of `dgdReplicate`. -/
theorem dgdReplicate_add (m : ℕ) (x y : EuclideanSpace ℝ (Fin d)) :
    dgdReplicate m (x + y) = dgdReplicate m x + dgdReplicate m y :=
  WithLp.ofLp_injective 2 <| funext fun _ ↦ rfl

/-- Subtractivity of `dgdReplicate`. -/
theorem dgdReplicate_sub (m : ℕ) (x y : EuclideanSpace ℝ (Fin d)) :
    dgdReplicate m (x - y) = dgdReplicate m x - dgdReplicate m y :=
  WithLp.ofLp_injective 2 <| funext fun _ ↦ rfl

/-- Scalar homogeneity of `dgdReplicate`. -/
theorem dgdReplicate_smul (m : ℕ) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    dgdReplicate m (c • x) = c • dgdReplicate m x :=
  WithLp.ofLp_injective 2 <| funext fun _ ↦ rfl

/-- Stacked consensus average `(dgdAvg X, ..., dgdAvg X)` in `PiLp 2`. -/
noncomputable def dgdAvgVec (X : PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) :
    PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d) := dgdReplicate m (dgdAvg X)

/-- Definitional formula for `dgdAvgVec`. -/
theorem dgdAvgVec_def (X : PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) :
    dgdAvgVec X = dgdReplicate m (dgdAvg X) := by rfl

@[simp, grind =] theorem dgdAvgVec_apply (X : PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d))
    (i : Fin m) : dgdAvgVec X i = dgdAvg X := by rfl

@[simp, grind =] theorem dgdAvgVec_zero :
    dgdAvgVec (0 : PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) = 0 := by ext i; simp

/-- Additivity of `dgdAvgVec`. -/
theorem dgdAvgVec_add (X Y : PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) :
    dgdAvgVec (X + Y) = dgdAvgVec X + dgdAvgVec Y := by
  rw [dgdAvgVec_def, dgdAvg_add, dgdReplicate_add, ← dgdAvgVec_def, ← dgdAvgVec_def]

/-- Subtractivity of `dgdAvgVec`. -/
theorem dgdAvgVec_sub (X Y : PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) :
    dgdAvgVec (X - Y) = dgdAvgVec X - dgdAvgVec Y := by
  rw [dgdAvgVec_def, dgdAvg_sub, dgdReplicate_sub, ← dgdAvgVec_def, ← dgdAvgVec_def]

/-- Scalar homogeneity of `dgdAvgVec`. -/
theorem dgdAvgVec_smul (c : ℝ) (X : PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) :
    dgdAvgVec (c • X) = c • dgdAvgVec X := by
  rw [dgdAvgVec_def, dgdAvg_smul, dgdReplicate_smul, ← dgdAvgVec_def]

/-- Stacked local gradient vector `(∇ (f 0) (X 0), ..., ∇ (f (m - 1)) (X (m - 1)))` in `PiLp 2`. -/
noncomputable def dgdGradStack (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (X : PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) :
    PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ ∇ (f i) (X i)

/-- Definitional formula for `dgdGradStack`. -/
theorem dgdGradStack_def (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (X : PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) :
    dgdGradStack f X = WithLp.toLp 2 fun i ↦ ∇ (f i) (X i) := by rfl

@[simp, grind =] theorem dgdGradStack_apply (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (X : PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    dgdGradStack f X i = ∇ (f i) (X i) := by rfl

/-- Single decentralized gradient descent (DGD) step `x_i⁺ = ∑_j W_{ij} x_j - α ∇ f_i(x_i)`. -/
noncomputable def dgdStep (W : Matrix (Fin m) (Fin m) ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ)
    (X : PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) :
    PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ (∑ j, W i j • X j) - α • ∇ (f i) (X i)

/-- Definitional formula for `dgdStep`. -/
theorem dgdStep_def (W : Matrix (Fin m) (Fin m) ℝ) (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (α : ℝ) (X : PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) :
    dgdStep W f α X = WithLp.toLp 2 fun i ↦ (∑ j, W i j • X j) - α • ∇ (f i) (X i) := by rfl

@[simp, grind =] theorem dgdStep_apply (W : Matrix (Fin m) (Fin m) ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ)
    (X : PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    dgdStep W f α X i = (∑ j, W i j • X j) - α • ∇ (f i) (X i) := by rfl

/-- Stacked Kronecker-lift representation `dgdStep W f α X = kronIdMap W X - α • dgdGradStack f X`.
-/
theorem dgdStep_eq_kronIdMap_sub (W : Matrix (Fin m) (Fin m) ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ)
    (X : PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) :
    dgdStep W f α X = Matrix.kronIdMap W X - α • dgdGradStack f X :=
  WithLp.ofLp_injective 2 <| funext fun _ ↦ rfl

/-- Trajectory `X(t)` generated by decentralized gradient descent from initial state `X₀` with
stepsize sequence `α : ℕ → ℝ`. -/
noncomputable def dgdIter (W : Matrix (Fin m) (Fin m) ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (α : ℕ → ℝ)
    (X₀ : PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) :
    ℕ → PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)
  | 0 => X₀
  | t + 1 => dgdStep W f (α t) (dgdIter W f α X₀ t)

/-- Definitional characterization of `dgdIter` at `0` and `t + 1`. -/
theorem dgdIter_def (W : Matrix (Fin m) (Fin m) ℝ) (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (α : ℕ → ℝ) (X₀ : PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) :
    dgdIter W f α X₀ 0 = X₀ ∧
      ∀ t, dgdIter W f α X₀ (t + 1) = dgdStep W f (α t) (dgdIter W f α X₀ t) :=
  by exact ⟨rfl, fun _ ↦ rfl⟩

@[simp, grind =] theorem dgdIter_zero (W : Matrix (Fin m) (Fin m) ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (α : ℕ → ℝ)
    (X₀ : PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) : dgdIter W f α X₀ 0 = X₀ := by rfl

@[simp, grind =] theorem dgdIter_succ (W : Matrix (Fin m) (Fin m) ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (α : ℕ → ℝ)
    (X₀ : PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    dgdIter W f α X₀ (t + 1) = dgdStep W f (α t) (dgdIter W f α X₀ t) := by rfl

/-- The `PiLp 2` norm of a replicated vector `dgdReplicate m x` equals `√m * ‖x‖`. -/
theorem norm_dgdReplicate (m : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖dgdReplicate m x‖ = Real.sqrt m * ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
    PiLp.norm_sq_eq_of_L2]
  simp [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]

/-- Distance between two replicated vectors in `PiLp 2` scales by `√m`. -/
theorem norm_dgdReplicate_sub (m : ℕ) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖dgdReplicate m x - dgdReplicate m y‖ = Real.sqrt m * ‖x - y‖ := by
  rw [← dgdReplicate_sub, norm_dgdReplicate]

/-- Norm of the stacked average discrepancy `dgdAvgVec X - dgdReplicate m y` equals
`√m * ‖dgdAvg X - y‖`. -/
theorem norm_dgdAvgVec_sub_dgdReplicate (X : PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) :
    ‖dgdAvgVec X - dgdReplicate m y‖ = Real.sqrt m * ‖dgdAvg X - y‖ :=
  norm_dgdReplicate_sub m (dgdAvg X) y

/-- The agentwise deviations from the empirical average sum to zero. -/
theorem sum_sub_dgdAvg (X : PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) :
    ∑ i, (X i - dgdAvg X) = 0 := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · have hne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    simp only [dgdAvg_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ m, smul_smul, mul_inv_cancel₀ hne, one_smul, sub_self]

/-- The consensus error `X - dgdAvgVec X` is orthogonal in `PiLp 2` to every replicated vector. -/
theorem inner_sub_dgdAvgVec_dgdReplicate (X : PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) : ⟪X - dgdAvgVec X, dgdReplicate m y⟫_ℝ = 0 := by
  rw [PiLp.inner_apply]
  simp only [PiLp.sub_apply, dgdAvgVec_apply, dgdReplicate_apply, ← sum_inner, sum_sub_dgdAvg,
    inner_zero_left]

/-- **Pythagorean consensus-optimality error split:** for any stacked state `X` and anchor `y`,
`‖X - dgdReplicate m y‖ ^ 2 = ‖X - dgdAvgVec X‖ ^ 2 + ‖dgdAvgVec X - dgdReplicate m y‖ ^ 2`. -/
theorem norm_sub_dgdReplicate_sq (X : PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) :
    ‖X - dgdReplicate m y‖ ^ 2 =
      ‖X - dgdAvgVec X‖ ^ 2 + ‖dgdAvgVec X - dgdReplicate m y‖ ^ 2 := by
  have hsplit : X - dgdReplicate m y = (X - dgdAvgVec X) + (dgdAvgVec X - dgdReplicate m y) := by
    abel
  have horth : ⟪X - dgdAvgVec X, dgdAvgVec X - dgdReplicate m y⟫_ℝ = 0 := by
    rw [dgdAvgVec_def, ← dgdReplicate_sub]
    exact inner_sub_dgdAvgVec_dgdReplicate X (dgdAvg X - y)
  rw [hsplit, norm_add_sq_real, horth, mul_zero, add_zero]

/-- Stacked average error is bounded by total stacked error from any replicated anchor `y`. -/
theorem norm_dgdAvgVec_sub_dgdReplicate_le (X : PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) :
    ‖dgdAvgVec X - dgdReplicate m y‖ ≤ ‖X - dgdReplicate m y‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sub_dgdReplicate_sq X y]
  linarith [sq_nonneg ‖X - dgdAvgVec X‖]

/-- Consensus disagreement norm is bounded by total stacked error from any replicated anchor `y`. -/
theorem norm_sub_dgdAvgVec_le (X : PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) : ‖X - dgdAvgVec X‖ ≤ ‖X - dgdReplicate m y‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sub_dgdReplicate_sq X y]
  linarith [sq_nonneg ‖dgdAvgVec X - dgdReplicate m y‖]

/-- Consensus disagreement `X - dgdAvgVec X` coincides with the Kronecker lift of
`Matrix.consensusProjMatrix (Fin m)`. -/
theorem sub_dgdAvgVec_eq_kronIdMap_consensusProjMatrix
    (X : PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) :
    X - dgdAvgVec X = Matrix.kronIdMap (Matrix.consensusProjMatrix (Fin m)) X := by
  ext i
  simp [Matrix.kronIdMap_apply, Matrix.consensusProjMatrix_apply, sub_smul,
    Finset.sum_sub_distrib, ← Finset.smul_sum, dgdAvg_def]

/-- The Kronecker-lifted consensus projection `kronIdMap (consensusProjMatrix (Fin m))` has
operator norm at most `1` on `PiLp 2`. -/
theorem norm_kronIdMap_consensusProjMatrix_le
    (Y : PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) :
    ‖Matrix.kronIdMap (Matrix.consensusProjMatrix (Fin m)) Y‖ ≤ ‖Y‖ := by
  rw [← sub_dgdAvgVec_eq_kronIdMap_consensusProjMatrix]
  simpa using norm_sub_dgdAvgVec_le Y 0

@[simp, grind =] theorem dgdAvg_dgdReplicate [NeZero m] (x : EuclideanSpace ℝ (Fin d)) :
    dgdAvg (dgdReplicate m x) = x := by
  have hne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  simp only [dgdAvg_def, dgdReplicate_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ m, smul_smul, inv_mul_cancel₀ hne, one_smul]

@[simp, grind =] theorem dgdAvgVec_dgdReplicate [NeZero m] (x : EuclideanSpace ℝ (Fin d)) :
    dgdAvgVec (dgdReplicate m x) = dgdReplicate m x := by rw [dgdAvgVec_def, dgdAvg_dgdReplicate]

@[simp, grind =] theorem dgdAvg_dgdAvgVec [NeZero m]
    (X : PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) : dgdAvg (dgdAvgVec X) = dgdAvg X :=
  dgdAvg_dgdReplicate (dgdAvg X)

@[simp, grind =] theorem dgdAvgVec_dgdAvgVec [NeZero m]
    (X : PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) :
    dgdAvgVec (dgdAvgVec X) = dgdAvgVec X := by
  rw [dgdAvgVec_def, dgdAvg_dgdAvgVec, ← dgdAvgVec_def]

/-- Column-stochastic (in particular doubly stochastic) mixing preserves `dgdAvg`. -/
theorem dgdAvg_kronIdMap_of_mem_doublyStochastic {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : W ∈ doublyStochastic ℝ (Fin m))
    (X : PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) :
    dgdAvg (Matrix.kronIdMap W X) = dgdAvg X := by
  simp only [dgdAvg_def, Matrix.kronIdMap_apply]; rw [Finset.sum_comm]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_smul, sum_col_of_mem_doublyStochastic hW j, one_smul]

/-- Under a doubly stochastic mixing matrix, the empirical average evolves by an exact averaged
gradient step `dgdAvg (dgdStep W f α X) = dgdAvg X - α • dgdAvg (dgdGradStack f X)`. -/
theorem dgdAvg_dgdStep_of_mem_doublyStochastic {W : Matrix (Fin m) (Fin m) ℝ}
    (hW : W ∈ doublyStochastic ℝ (Fin m)) (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ)
    (X : PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) :
    dgdAvg (dgdStep W f α X) = dgdAvg X - α • dgdAvg (dgdGradStack f X) := by
  rw [dgdStep_eq_kronIdMap_sub, dgdAvg_sub, dgdAvg_kronIdMap_of_mem_doublyStochastic hW,
    dgdAvg_smul]

end ProblemAndVectors

/-! ### 2. Smoothness, Strong Convexity, Unique Optimizer, and Problem Constants -/

section CostAssumptionsAndConstants

variable {m d : ℕ}

/-- Standing smoothness assumption on local agent cost functions: each `f i` is differentiable on
`EuclideanSpace ℝ (Fin d)` and its gradient `∇ (f i)` is globally `L_loc i`-Lipschitz for
`0 < L_loc i`. -/
def IsSmoothCostFamily (L_loc : Fin m → ℝ) (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ i, 0 < L_loc i ∧ Differentiable ℝ (f i) ∧
    ∀ x y, ‖∇ (f i) y - ∇ (f i) x‖ ≤ L_loc i * ‖y - x‖

/-- Definitional formula for `IsSmoothCostFamily`. -/
theorem isSmoothCostFamily_def (L_loc : Fin m → ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsSmoothCostFamily L_loc f =
      (∀ i, 0 < L_loc i ∧ Differentiable ℝ (f i) ∧
        ∀ x y, ‖∇ (f i) y - ∇ (f i) x‖ ≤ L_loc i * ‖y - x‖) := by rfl

@[simp, grind =] theorem isSmoothCostFamily_iff {L_loc : Fin m → ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsSmoothCostFamily L_loc f ↔
      ∀ i, 0 < L_loc i ∧ Differentiable ℝ (f i) ∧
        ∀ x y, ‖∇ (f i) y - ∇ (f i) x‖ ≤ L_loc i * ‖y - x‖ := by exact Iff.rfl

namespace IsSmoothCostFamily

/-- Each local smoothness constant `L_loc i` is strictly positive. -/
theorem pos {L_loc : Fin m → ℝ} {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsSmoothCostFamily L_loc f) (i : Fin m) : 0 < L_loc i := (hf i).1

/-- Each local cost function `f i` is globally differentiable over `ℝ`. -/
theorem differentiable {L_loc : Fin m → ℝ} {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsSmoothCostFamily L_loc f) (i : Fin m) : Differentiable ℝ (f i) := (hf i).2.1

/-- Each local cost function `f i` has gradient `∇ (f i) x` at every point `x`. -/
theorem hasGradientAt {L_loc : Fin m → ℝ} {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsSmoothCostFamily L_loc f) (i : Fin m) (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (f i) (∇ (f i) x) x := (hf.differentiable i x).hasGradientAt

/-- Each local gradient `∇ (f i)` is globally `L_loc i`-Lipschitz. -/
theorem norm_gradient_sub_le {L_loc : Fin m → ℝ} {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsSmoothCostFamily L_loc f) (i : Fin m) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖∇ (f i) y - ∇ (f i) x‖ ≤ L_loc i * ‖y - x‖ := (hf i).2.2 x y

/-- Bridge from `IsSmoothCostFamily` to `TauCeti.HasLipschitzGrad` for agent `i`. -/
theorem hasLipschitzGrad {L_loc : Fin m → ℝ} {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsSmoothCostFamily L_loc f) (i : Fin m) :
    TauCeti.HasLipschitzGrad (L_loc i) (f i) (∇ (f i)) :=
  ⟨(hf.pos i).le, fun x ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp (hf.hasGradientAt i x),
    fun x y ↦ hf.norm_gradient_sub_le i y x⟩

/-- Quadratic smoothness upper bound `f i y ≤ f i x + ⟪y - x, ∇ (f i) x⟫_ℝ + L_loc i / 2 * ‖y - x‖²`
for each local cost function `f i`. -/
theorem apply_le_add_inner_add_div_norm_sq {L_loc : Fin m → ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothCostFamily L_loc f) (i : Fin m)
    (x y : EuclideanSpace ℝ (Fin d)) :
    f i y ≤ f i x + ⟪y - x, ∇ (f i) x⟫_ℝ + L_loc i / 2 * ‖y - x‖ ^ 2 := by
  rw [real_inner_comm]; exact (hf.hasLipschitzGrad i).apply_le_add_inner_add_div_norm_sq x y

end IsSmoothCostFamily

/-- Maximum local gradient Lipschitz constant `L = max_{1 ≤ i ≤ m} L_loc i`. -/
noncomputable def dgdMaxLip [NeZero m] (L_loc : Fin m → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty L_loc

/-- Definitional formula for `dgdMaxLip`. -/
theorem dgdMaxLip_def [NeZero m] (L_loc : Fin m → ℝ) :
    dgdMaxLip L_loc = Finset.univ.sup' Finset.univ_nonempty L_loc := by rfl

/-- Every local Lipschitz constant is bounded above by `dgdMaxLip L_loc`. -/
theorem le_dgdMaxLip [NeZero m] (L_loc : Fin m → ℝ) (i : Fin m) : L_loc i ≤ dgdMaxLip L_loc :=
  Finset.le_sup' L_loc (Finset.mem_univ i)

@[simp, grind =] theorem dgdMaxLip_le_iff [NeZero m] (L_loc : Fin m → ℝ) (c : ℝ) :
    dgdMaxLip L_loc ≤ c ↔ ∀ i, L_loc i ≤ c := by simp [dgdMaxLip_def]

/-- Under `IsSmoothCostFamily L_loc f` with `[NeZero m]`, `dgdMaxLip L_loc` is strictly positive. -/
theorem IsSmoothCostFamily.dgdMaxLip_pos [NeZero m] {L_loc : Fin m → ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothCostFamily L_loc f) :
    0 < dgdMaxLip L_loc := (hf.pos 0).trans_le (le_dgdMaxLip L_loc 0)

/-- If every local cost `f i` is differentiable, `dgdTotalCost f` has gradient
`(m : ℝ)⁻¹ • ∑ i, ∇ (f i) x` at every point `x`. -/
theorem hasGradientAt_dgdTotalCost {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, Differentiable ℝ (f i)) (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (dgdTotalCost f) ((m : ℝ)⁻¹ • ∑ i, ∇ (f i) x) x := by
  have hraw := HasFDerivAt.sum (u := (Finset.univ : Finset (Fin m))) fun i _ ↦
    hasGradientAt_iff_hasFDerivAt_innerSL.mp (hf i x).hasGradientAt
  have hsum : HasFDerivAt (fun z ↦ ∑ i, f i z) (∑ i, innerSL ℝ (∇ (f i) x)) x := by
    convert hraw using 1; ext z; simp
  have hmul : HasFDerivAt (dgdTotalCost f)
      ((m : ℝ)⁻¹ • ∑ i : Fin m, innerSL ℝ (∇ (f i) x)) x := hsum.const_smul (m : ℝ)⁻¹
  refine hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hmul.congr_fderiv ?_)
  ext v; simp [Finset.mul_sum]

/-- Differentiability of `dgdTotalCost f` when every local cost `f i` is differentiable. -/
theorem differentiable_dgdTotalCost {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, Differentiable ℝ (f i)) : Differentiable ℝ (dgdTotalCost f) :=
  fun x ↦ (hasGradientAt_dgdTotalCost hf x).differentiableAt

/-- Gradient formula `∇ (dgdTotalCost f) x = (m : ℝ)⁻¹ • ∑ i, ∇ (f i) x` for differentiable local
costs. -/
theorem gradient_dgdTotalCost {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i, Differentiable ℝ (f i)) (x : EuclideanSpace ℝ (Fin d)) :
    ∇ (dgdTotalCost f) x = (m : ℝ)⁻¹ • ∑ i, ∇ (f i) x :=
  (hasGradientAt_dgdTotalCost hf x).gradient

namespace IsSmoothCostFamily

/-- Under `IsSmoothCostFamily`, `dgdTotalCost f` is globally differentiable. -/
theorem differentiable_dgdTotalCost {L_loc : Fin m → ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothCostFamily L_loc f) :
    Differentiable ℝ (dgdTotalCost f) :=
  Papers.arxiv_2203_09079.differentiable_dgdTotalCost hf.differentiable

/-- Under `IsSmoothCostFamily`, `∇ (dgdTotalCost f) x = (m : ℝ)⁻¹ • ∑ i, ∇ (f i) x`. -/
theorem gradient_dgdTotalCost {L_loc : Fin m → ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothCostFamily L_loc f)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∇ (dgdTotalCost f) x = (m : ℝ)⁻¹ • ∑ i, ∇ (f i) x :=
  Papers.arxiv_2203_09079.gradient_dgdTotalCost hf.differentiable x

/-- Under `IsSmoothCostFamily` and `[NeZero m]`, the total cost `dgdTotalCost f` has
`dgdMaxLip L_loc`-Lipschitz gradient `∇ (dgdTotalCost f)`. -/
theorem hasLipschitzGrad_dgdTotalCost [NeZero m] {L_loc : Fin m → ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothCostFamily L_loc f) :
    TauCeti.HasLipschitzGrad (dgdMaxLip L_loc) (dgdTotalCost f) (∇ (dgdTotalCost f)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  refine ⟨hf.dgdMaxLip_pos.le,
    fun x ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp
      (hf.differentiable_dgdTotalCost x).hasGradientAt,
    fun x y ↦ ?_⟩
  rw [hf.gradient_dgdTotalCost x, hf.gradient_dgdTotalCost y, ← smul_sub, ← Finset.sum_sub_distrib,
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le)]
  calc
    (m : ℝ)⁻¹ * ‖∑ i, (∇ (f i) x - ∇ (f i) y)‖
        ≤ (m : ℝ)⁻¹ * ∑ i, ‖∇ (f i) x - ∇ (f i) y‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hm_pos.le)
    _ ≤ (m : ℝ)⁻¹ * ∑ _i : Fin m, dgdMaxLip L_loc * ‖x - y‖ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
            (hf.norm_gradient_sub_le i y x).trans
              (mul_le_mul_of_nonneg_right (le_dgdMaxLip L_loc i) (norm_nonneg _)))
            (inv_nonneg.mpr hm_pos.le)
    _ = dgdMaxLip L_loc * ‖x - y‖ := by simp [inv_mul_cancel_left₀ hm_pos.ne']

/-- Under `IsSmoothCostFamily` and `[NeZero m]`, the stacked gradient map `dgdGradStack f` is
`dgdMaxLip L_loc`-Lipschitz on `PiLp 2`. -/
theorem norm_dgdGradStack_sub_le [NeZero m] {L_loc : Fin m → ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothCostFamily L_loc f)
    (X Y : PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)) :
    ‖dgdGradStack f X - dgdGradStack f Y‖ ≤ dgdMaxLip L_loc * ‖X - Y‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hf.dgdMaxLip_pos.le (norm_nonneg _))).mp ?_
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hi : ‖∇ (f i) (X i) - ∇ (f i) (Y i)‖ ≤ dgdMaxLip L_loc * ‖X i - Y i‖ :=
    (hf.norm_gradient_sub_le i (Y i) (X i)).trans
      (mul_le_mul_of_nonneg_right (le_dgdMaxLip L_loc i) (norm_nonneg _))
  simpa [mul_pow] using
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hf.dgdMaxLip_pos.le (norm_nonneg _))).mpr hi

end IsSmoothCostFamily

/-- First-order quadratic characterization of `μ`-strong convexity for a differentiable total cost
`dgdTotalCost f`. -/
theorem strongConvexOn_dgdTotalCost_iff {μ : ℝ} {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hd : Differentiable ℝ (dgdTotalCost f)) :
    StrongConvexOn Set.univ μ (dgdTotalCost f) ↔
      ∀ x y, dgdTotalCost f x + ⟪y - x, ∇ (dgdTotalCost f) x⟫_ℝ + μ / 2 * ‖y - x‖ ^ 2 ≤
        dgdTotalCost f y := by
  rw [strongConvexOn_iff_tangent_le_of_hasGradientAt convex_univ (fun x _ ↦ (hd x).hasGradientAt)]
  simp

/-- On a nonempty multi-agent system over positive dimension `d`, the strong-convexity modulus `μ`
of `dgdTotalCost f` is at most the maximum local smoothness constant `dgdMaxLip L_loc`. -/
theorem le_dgdMaxLip_of_strongConvexOn [NeZero m] [NeZero d] {L_loc : Fin m → ℝ} {μ : ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothCostFamily L_loc f)
    (hsc : StrongConvexOn Set.univ μ (dgdTotalCost f)) : μ ≤ dgdMaxLip L_loc :=
  hsc.le_of_hasLipschitzGrad hf.hasLipschitzGrad_dgdTotalCost

/-- Global minimizer `x_* = arg min_{x ∈ ℝ^d} dgdTotalCost f x` (defaulting to `0` when no unique
global minimizer exists), defined without proof arguments in its signature. -/
noncomputable def dgdOpt (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  @dite _ (∃! x, IsMinOn (dgdTotalCost f) Set.univ x) (Classical.propDecidable _)
    (fun h ↦ h.exists.choose) (fun _ ↦ 0)

/-- Definitional formula for `dgdOpt`. -/
theorem dgdOpt_def (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) :
    dgdOpt f = @dite _ (∃! x, IsMinOn (dgdTotalCost f) Set.univ x) (Classical.propDecidable _)
      (fun h ↦ h.exists.choose) (fun _ ↦ 0) := by rfl

/-- Under `0 < μ` and `StrongConvexOn Set.univ μ (dgdTotalCost f)`, `dgdOpt f` is a global
minimizer of `dgdTotalCost f`. -/
theorem isMinOn_dgdOpt {μ : ℝ} {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} (hμ : 0 < μ)
    (hsc : StrongConvexOn Set.univ μ (dgdTotalCost f)) :
    IsMinOn (dgdTotalCost f) Set.univ (dgdOpt f) := by
  have hex := existsUnique_isMinOn_of_strongConvexOn hμ hsc
  rw [dgdOpt_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.exists.choose_spec

/-- Under `0 < μ` and `StrongConvexOn Set.univ μ (dgdTotalCost f)`, `dgdOpt f` is the unique global
minimizer of `dgdTotalCost f`. -/
theorem unique_isMinOn_dgdOpt {μ : ℝ} {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} (hμ : 0 < μ)
    (hsc : StrongConvexOn Set.univ μ (dgdTotalCost f)) {x : EuclideanSpace ℝ (Fin d)}
    (hx : IsMinOn (dgdTotalCost f) Set.univ x) : x = dgdOpt f :=
  (existsUnique_isMinOn_of_strongConvexOn hμ hsc).unique hx (isMinOn_dgdOpt hμ hsc)

/-- First-order optimality `∇ (dgdTotalCost f) (dgdOpt f) = 0` at `dgdOpt f` for a `μ`-strongly
convex total cost with `0 < μ`. -/
theorem gradient_dgdTotalCost_dgdOpt {μ : ℝ} {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hμ : 0 < μ) (hsc : StrongConvexOn Set.univ μ (dgdTotalCost f)) :
    ∇ (dgdTotalCost f) (dgdOpt f) = 0 := by
  have hloc : IsLocalMin (dgdTotalCost f) (dgdOpt f) :=
    Filter.Eventually.of_forall fun y ↦ isMinOn_dgdOpt hμ hsc (mem_univ y)
  exact TauCeti.gradient_eq_zero_iff.mpr hloc.fderiv_eq_zero

/-- Under `IsSmoothCostFamily`, `[NeZero m]`, `0 < μ`, and `StrongConvexOn Set.univ μ`, the sum of
local gradients vanishes at the global minimizer `dgdOpt f`. -/
theorem sum_gradient_dgdOpt_eq_zero [NeZero m] {L_loc : Fin m → ℝ} {μ : ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothCostFamily L_loc f) (hμ : 0 < μ)
    (hsc : StrongConvexOn Set.univ μ (dgdTotalCost f)) : ∑ i, ∇ (f i) (dgdOpt f) = 0 := by
  have hne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hg := gradient_dgdTotalCost_dgdOpt hμ hsc
  rw [hf.gradient_dgdTotalCost (dgdOpt f), smul_eq_zero] at hg
  exact hg.resolve_left (inv_ne_zero hne)

/-- Replicated optimal state `x_* = (dgdOpt f, ..., dgdOpt f)` in `PiLp 2`. -/
noncomputable def dgdOptVec (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) :
    PiLp 2 fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d) := dgdReplicate m (dgdOpt f)

/-- Definitional formula for `dgdOptVec`. -/
theorem dgdOptVec_def (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) :
    dgdOptVec f = dgdReplicate m (dgdOpt f) := by rfl

@[simp, grind =] theorem dgdOptVec_apply (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin m) :
    dgdOptVec f i = dgdOpt f := by rfl

/-- Maximum local gradient norm `D = max_{1 ≤ i ≤ m} ‖∇ (f i) xStar‖` at an anchor `xStar`. -/
noncomputable def dgdGradBound [NeZero m] (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ ‖∇ (f i) xStar‖

/-- Definitional formula for `dgdGradBound`. -/
theorem dgdGradBound_def [NeZero m] (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) :
    dgdGradBound f xStar = Finset.univ.sup' Finset.univ_nonempty fun i ↦ ‖∇ (f i) xStar‖ := by rfl

/-- Nonnegativity of `dgdGradBound`. -/
theorem dgdGradBound_nonneg [NeZero m] (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) : 0 ≤ dgdGradBound f xStar :=
  (norm_nonneg (∇ (f 0) xStar)).trans
    (Finset.le_sup' (fun i ↦ ‖∇ (f i) xStar‖) (Finset.mem_univ 0))

/-- Every local gradient norm at `xStar` is bounded above by `dgdGradBound f xStar`. -/
theorem norm_gradient_le_dgdGradBound [NeZero m] (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (i : Fin m) : ‖∇ (f i) xStar‖ ≤ dgdGradBound f xStar :=
  Finset.le_sup' (fun j ↦ ‖∇ (f j) xStar‖) (Finset.mem_univ i)

@[simp, grind =] theorem dgdGradBound_le_iff [NeZero m] (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    dgdGradBound f xStar ≤ c ↔ ∀ i, ‖∇ (f i) xStar‖ ≤ c := by simp [dgdGradBound_def]

/-- Stacked gradient norm bound
`‖dgdGradStack f (dgdReplicate m xStar)‖ ≤ √m * dgdGradBound f xStar` at a replicated anchor. -/
theorem norm_dgdGradStack_dgdReplicate_le [NeZero m] (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) :
    ‖dgdGradStack f (dgdReplicate m xStar)‖ ≤ Real.sqrt m * dgdGradBound f xStar := by
  have hrhs : 0 ≤ Real.sqrt m * dgdGradBound f xStar :=
    mul_nonneg (Real.sqrt_nonneg _) (dgdGradBound_nonneg f xStar)
  refine (sq_le_sq₀ (norm_nonneg _) hrhs).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
  calc
    ∑ i : Fin m, ‖dgdGradStack f (dgdReplicate m xStar) i‖ ^ 2
        ≤ ∑ _i : Fin m, dgdGradBound f xStar ^ 2 := Finset.sum_le_sum fun i _ ↦
            pow_le_pow_left₀ (norm_nonneg _) (norm_gradient_le_dgdGradBound f xStar i) 2
    _ = (m : ℝ) * dgdGradBound f xStar ^ 2 := by simp

/-- Coercivity harmonic-mean parameter `η = μ * L / (μ + L)`. -/
noncomputable def dgdEta (μ L : ℝ) : ℝ := μ * L / (μ + L)

/-- Definitional formula for `dgdEta`. -/
theorem dgdEta_def (μ L : ℝ) : dgdEta μ L = μ * L / (μ + L) := by rfl

/-- Strict positivity of `dgdEta μ L` when `0 < μ` and `0 < L`. -/
theorem dgdEta_pos {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L) : 0 < dgdEta μ L :=
  div_pos (mul_pos hμ hL) (add_pos hμ hL)

/-- Strict upper bound `dgdEta μ L < L` when `0 < μ` and `0 < L`. -/
theorem dgdEta_lt_right {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L) : dgdEta μ L < L := by
  rw [dgdEta_def, div_lt_iff₀ (add_pos hμ hL)]; nlinarith

/-- Strict upper bound `dgdEta μ L < μ` when `0 < μ` and `0 < L`. -/
theorem dgdEta_lt_left {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L) : dgdEta μ L < μ := by
  rw [dgdEta_def, div_lt_iff₀ (add_pos hμ hL)]; nlinarith

/-- Gradient-growth constant `d = 2 * L * R + √m * D` for state bound `R` and gradient bound `D`. -/
noncomputable def dgdStepD (L R : ℝ) (m : ℕ) (D : ℝ) : ℝ := 2 * L * R + Real.sqrt m * D

/-- Definitional formula for `dgdStepD`. -/
theorem dgdStepD_def (L R : ℝ) (m : ℕ) (D : ℝ) :
    dgdStepD L R m D = 2 * L * R + Real.sqrt m * D := by rfl

/-- Nonnegativity of `dgdStepD L R m D` for nonnegative `L`, `R`, and `D`. -/
theorem dgdStepD_nonneg {L R D : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R) (m : ℕ) (hD : 0 ≤ D) :
    0 ≤ dgdStepD L R m D :=
  add_nonneg (mul_nonneg (mul_nonneg zero_le_two hL) hR) (mul_nonneg (Real.sqrt_nonneg _) hD)

/-- Initial consensus-envelope constant `R_0 = cons0 + d * α0 / (1 - β)`. -/
noncomputable def dgdR0 (cons0 d α0 β : ℝ) : ℝ := cons0 + d * α0 / (1 - β)

/-- Definitional formula for `dgdR0`. -/
theorem dgdR0_def (cons0 d α0 β : ℝ) : dgdR0 cons0 d α0 β = cons0 + d * α0 / (1 - β) := by rfl

/-- Nonnegativity of `dgdR0` when `0 ≤ cons0`, `0 ≤ d`, `0 ≤ α0`, and `β < 1`. -/
theorem dgdR0_nonneg {cons0 d α0 β : ℝ} (hc : 0 ≤ cons0) (hd : 0 ≤ d) (hα : 0 ≤ α0) (hβ : β < 1) :
    0 ≤ dgdR0 cons0 d α0 β :=
  add_nonneg hc (div_nonneg (mul_nonneg hd hα) (sub_pos.mpr hβ).le)

/-- Power-stepsize ratio constant `Q_1 = ((w + 1) / w) ^ (2 * p)`. -/
noncomputable def dgdQ1 (w p : ℝ) : ℝ := ((w + 1) / w) ^ (2 * p)

/-- Definitional formula for `dgdQ1`. -/
theorem dgdQ1_def (w p : ℝ) : dgdQ1 w p = ((w + 1) / w) ^ (2 * p) := by rfl

/-- Strict positivity of `dgdQ1 w p` for `0 < w`. -/
theorem dgdQ1_pos {w : ℝ} (hw : 0 < w) (p : ℝ) : 0 < dgdQ1 w p :=
  Real.rpow_pos_of_pos (div_pos (by linarith) hw) (2 * p)

/-- Coupled consensus-optimality constant `Q_0 = dgdQ1 w p * L * d * 2 ^ p / η`. -/
noncomputable def dgdQ0 (w p L d η : ℝ) : ℝ := dgdQ1 w p * L * d * (2 : ℝ) ^ p / η

/-- Definitional formula for `dgdQ0`. -/
theorem dgdQ0_def (w p L d η : ℝ) : dgdQ0 w p L d η = dgdQ1 w p * L * d * (2 : ℝ) ^ p / η := by rfl

/-- Diminishing power stepsize `α(t) = a / (t + w) ^ p`. -/
noncomputable def dgdPowerStepsize (a w p : ℝ) (t : ℕ) : ℝ := a / ((t : ℝ) + w) ^ p

/-- Definitional formula for `dgdPowerStepsize`. -/
theorem dgdPowerStepsize_def (a w p : ℝ) (t : ℕ) :
    dgdPowerStepsize a w p t = a / ((t : ℝ) + w) ^ p := by rfl

@[simp, grind =] theorem dgdPowerStepsize_zero (a w p : ℝ) :
    dgdPowerStepsize a w p 0 = a / w ^ p := by simp [dgdPowerStepsize_def]

/-- Strict positivity of `dgdPowerStepsize a w p t` when `0 < a` and `0 < w`. -/
theorem dgdPowerStepsize_pos {a w p : ℝ} (ha : 0 < a) (hw : 0 < w) (t : ℕ) :
    0 < dgdPowerStepsize a w p t :=
  div_pos ha (Real.rpow_pos_of_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg t) hw) p)

/-- `dgdPowerStepsize a w p` is non-increasing (`Antitone`) when `0 ≤ a`, `0 < w`, and `0 ≤ p`. -/
theorem dgdPowerStepsize_antitone {a w p : ℝ} (ha : 0 ≤ a) (hw : 0 < w) (hp : 0 ≤ p) :
    Antitone (dgdPowerStepsize a w p) := by
  intro s t hst
  rw [dgdPowerStepsize_def, dgdPowerStepsize_def]
  have hs : 0 < (s : ℝ) + w := add_pos_of_nonneg_of_pos (Nat.cast_nonneg s) hw
  have hle : (s : ℝ) + w ≤ (t : ℝ) + w := add_le_add_left (Nat.cast_le.mpr hst) w
  exact div_le_div_of_nonneg_left ha (Real.rpow_pos_of_pos hs p)
    (Real.rpow_le_rpow hs.le hle hp)

/-- First super-polynomial remainder term `Y_1(t)` for `0 < p < 1`. -/
noncomputable def dgdY1 (η a w p initErr : ℝ) (t : ℕ) : ℝ :=
  Real.exp (-∑ s ∈ Finset.range t, η * a / ((s : ℝ) + w) ^ p) * initErr

/-- Definitional formula for `dgdY1`. -/
theorem dgdY1_def (η a w p initErr : ℝ) (t : ℕ) :
    dgdY1 η a w p initErr t =
      Real.exp (-∑ s ∈ Finset.range t, η * a / ((s : ℝ) + w) ^ p) * initErr := by rfl

/-- Second super-polynomial remainder term `Y_2(t)` for `0 < p < 1`. -/
noncomputable def dgdY2 (Q0 β η a w p : ℝ) (t : ℕ) : ℝ :=
  Q0 / (1 - β) * Real.exp (-(η * a) / 2 * ((t : ℝ) / ((t : ℝ) + w) ^ p)) *
    ∑ s ∈ Finset.Icc 1 (t / 2 - 1), a ^ 2 / (w + (s : ℝ)) ^ (2 * p)

/-- Definitional formula for `dgdY2`. -/
theorem dgdY2_def (Q0 β η a w p : ℝ) (t : ℕ) :
    dgdY2 Q0 β η a w p t =
      Q0 / (1 - β) * Real.exp (-(η * a) / 2 * ((t : ℝ) / ((t : ℝ) + w) ^ p)) *
        ∑ s ∈ Finset.Icc 1 (t / 2 - 1), a ^ 2 / (w + (s : ℝ)) ^ (2 * p) := by rfl

/-- Third super-polynomial remainder term `Y_3(t)` for `0 < p < 1`. -/
noncomputable def dgdY3 (a L R0 β w p η : ℝ) (t : ℕ) : ℝ :=
  a * L * R0 / ((1 - β) * w ^ p) *
    (Real.exp (-(η * a) / 2 * (((t : ℝ) - 1) / ((t : ℝ) + w) ^ p)) / (1 - Real.sqrt β) +
      (Real.sqrt β) ^ ((t - 1) / 2) / (1 - Real.sqrt β))

/-- Definitional formula for `dgdY3`. -/
theorem dgdY3_def (a L R0 β w p η : ℝ) (t : ℕ) :
    dgdY3 a L R0 β w p η t =
      a * L * R0 / ((1 - β) * w ^ p) *
        (Real.exp (-(η * a) / 2 * (((t : ℝ) - 1) / ((t : ℝ) + w) ^ p)) / (1 - Real.sqrt β) +
          (Real.sqrt β) ^ ((t - 1) / 2) / (1 - Real.sqrt β)) := by rfl

/-- Fourth remainder term `Y_4(t)` for `p = 1`. -/
noncomputable def dgdY4 (a L R0 β w l : ℝ) (t : ℕ) : ℝ :=
  a * L * R0 / (1 - β) *
    (w * (w + 1) ^ (l - 1) / (1 - Real.exp (l / (w + 1)) * Real.sqrt β) *
        (1 / ((t : ℝ) + w) ^ (l + 1)) +
      (Real.sqrt β) ^ t / ((t : ℝ) - 1 + w))

/-- Definitional formula for `dgdY4`. -/
theorem dgdY4_def (a L R0 β w l : ℝ) (t : ℕ) :
    dgdY4 a L R0 β w l t =
      a * L * R0 / (1 - β) *
        (w * (w + 1) ^ (l - 1) / (1 - Real.exp (l / (w + 1)) * Real.sqrt β) *
            (1 / ((t : ℝ) + w) ^ (l + 1)) +
          (Real.sqrt β) ^ t / ((t : ℝ) - 1 + w)) := by rfl

end CostAssumptionsAndConstants

end Papers.arxiv_2203_09079

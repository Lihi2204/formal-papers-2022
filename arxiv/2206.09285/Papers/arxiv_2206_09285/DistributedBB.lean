module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iyanuoluwa Emiola, "Q-linear Convergence of
   Distributed Optimization with Barzilai-Borwein Step Sizes", arXiv:2206.09285v1,
   https://arxiv.org/abs/2206.09285. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.BarzilaiBorwein
public import PaperLib.Optimization.FirstOrder.DistributedGradient
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2206_09285.CentralizedBB

import PaperLib.Optimization.FirstOrder.HeavyBall
import Mathlib.Tactic.Positivity

/-!
# Distributed Barzilai–Borwein Optimization (arXiv:2206.09285v1, Sections 4–6)

Formalization under standard Lean axioms of distributed Barzilai–Borwein (BB1/BB2) consensus
algorithms, repaired consensus-deviation and Q-linear neighborhood convergence theorems, and
repaired distributed isotropic two-step termination from Sections 4–6 of Emiola (2022),
`arXiv:2206.09285v1` (Section 7 quadratic formulations and two-agent witness live in
`Papers.arxiv_2206_09285.DistributedQuadratic`).

## Main declarations

- **Section 4**: `distStepDev`, `distGradDev`, `distBBStep1`, `distBBStep2`,
  `distSafeguardedBBStep1`, `distSafeguardedBBStep2`, `localGradStep`, `distConsensusStep`,
  `distTwoPointState`, `distTwoPointIter`, `distBB1Iter`, `distBB2Iter`,
  `distSafeguardedBB1Iter`, `distSafeguardedBB2Iter`, `distConsensusStep_eq_kronecker`,
  `distConsensusStep_eq_kronecker_uniform`.
- **Section 5**: `dist_triangle_inequality`, `lemma_bounds1_repaired`, `lemma_bounds2_repaired`,
  `corollary_cbb1_repaired`, `avg_step_size_gt_one_div_mul`, `nesterov_coeff_div_mul_le_one`,
  `lemma_bounds_neighborhood1_repaired`, `lemma_bounds_neighborhood2_repaired`,
  `theorem_main_result_repaired`, `corollary_main_result_safeguarded_bb`.
- **Section 6**: `corollary_superlinear_distributed_repaired`,
  `example_superlinear_distributed_quadratic`.

## Source correspondence

- Equations `(9)`–`(16)`:
  `distStepDev`, `distGradDev`, `distBBStep1`, `distBBStep2`, `distConsensusStep`,
  `distBB1Iter`, `distBB2Iter`, `distConsensusStep_eq_kronecker`.
- Theorem 1 (Equation `(17)`), Lemmas 3–6,
  and Corollary 1:
  `dist_triangle_inequality`, `lemma_bounds1_repaired`, `lemma_bounds2_repaired`,
  `corollary_cbb1_repaired`, `lemma_bounds_neighborhood1_repaired`,
  `lemma_bounds_neighborhood2_repaired`, `theorem_main_result_repaired`,
  `corollary_main_result_safeguarded_bb`.
- Corollary 2 and Example 1: `corollary_superlinear_distributed_repaired`,
  `example_superlinear_distributed_quadratic`.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_09285

open Filter Finset Matrix Optimization Set TauCeti
open scoped InnerProductSpace Kronecker MatrixOrder RealInnerProductSpace

/-! ### 1. Section 4: Distributed BB Step Sizes, Iterations, and Kronecker Form -/

section DistributedBBDefs

/-- Local iterate displacement `s_i(k) = x_i(k + 1) - x_i(k)`. -/
@[nolint defsWithUnderscore]
def distStepDev {E : Type*} [Sub E] {n : ℕ} (x : ℕ → Fin n → E) (k : ℕ) (i : Fin n) : E :=
  x (k + 1) i - x k i

/-- Definitional unfolding of `distStepDev`. -/
theorem distStepDev_def {E : Type*} [Sub E] {n : ℕ} (x : ℕ → Fin n → E) (k : ℕ) (i : Fin n) :
    distStepDev x k i = x (k + 1) i - x k i := by rfl

/-- Evaluation of `distStepDev` at step `k` and agent `i`. -/
@[simp, grind =] theorem distStepDev_apply {E : Type*} [Sub E] {n : ℕ} (x : ℕ → Fin n → E)
    (k : ℕ) (i : Fin n) : distStepDev x k i = x (k + 1) i - x k i := by rfl

/-- Local gradient difference `y_i(k) = g_i(x_i(k + 1)) - g_i(x_i(k))`. -/
@[nolint defsWithUnderscore]
def distGradDev {E : Type*} [Sub E] {n : ℕ} (g : Fin n → E → E) (x : ℕ → Fin n → E)
    (k : ℕ) (i : Fin n) : E := g i (x (k + 1) i) - g i (x k i)

/-- Definitional unfolding of `distGradDev`. -/
theorem distGradDev_def {E : Type*} [Sub E] {n : ℕ} (g : Fin n → E → E) (x : ℕ → Fin n → E)
    (k : ℕ) (i : Fin n) : distGradDev g x k i = g i (x (k + 1) i) - g i (x k i) := by rfl

/-- Evaluation of `distGradDev` at step `k` and agent `i`. -/
@[simp, grind =] theorem distGradDev_apply {E : Type*} [Sub E] {n : ℕ} (g : Fin n → E → E)
    (x : ℕ → Fin n → E) (k : ℕ) (i : Fin n) :
    distGradDev g x k i = g i (x (k + 1) i) - g i (x k i) := by rfl

/-- Unmixed local gradient step `x i - α i • g i (x i)` at agent `i`. -/
@[nolint defsWithUnderscore]
def localGradStep {E : Type*} [Sub E] [SMul ℝ E] {n : ℕ}
    (g : Fin n → E → E) (α : Fin n → ℝ) (x : ℕ → Fin n → E) (k : ℕ) (i : Fin n) : E :=
  x k i - α i • g i (x k i)

/-- Definitional unfolding of `localGradStep`. -/
theorem localGradStep_def {E : Type*} [Sub E] [SMul ℝ E] {n : ℕ}
    (g : Fin n → E → E) (α : Fin n → ℝ) (x : ℕ → Fin n → E) (k : ℕ) (i : Fin n) :
    localGradStep g α x k i = x k i - α i • g i (x k i) := by rfl

/-- Evaluation of `localGradStep` at agent `i`. -/
@[simp, grind =] theorem localGradStep_apply {E : Type*} [Sub E] [SMul ℝ E] {n : ℕ}
    (g : Fin n → E → E) (α : Fin n → ℝ) (x : ℕ → Fin n → E) (k : ℕ) (i : Fin n) :
    localGradStep g α x k i = x k i - α i • g i (x k i) := by rfl

/-- Consensus-coupled distributed gradient step `(∑ j, W i j • x j) - α i • g i (x i)`. -/
@[nolint defsWithUnderscore]
def distConsensusStep {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → E → E) (α : Fin n → ℝ)
    (x : Fin n → E) (i : Fin n) : E := Optimization.distGradStep W g α x i

/-- Definitional unfolding of `distConsensusStep`. -/
theorem distConsensusStep_def {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → E → E) (α : Fin n → ℝ)
    (x : Fin n → E) (i : Fin n) :
    distConsensusStep W g α x i = Optimization.distGradStep W g α x i := by rfl

/-- Function-level equality between `distConsensusStep` and `Optimization.distGradStep`. -/
theorem distConsensusStep_eq_distGradStep {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → E → E) (α : Fin n → ℝ) (x : Fin n → E) :
    distConsensusStep W g α x = Optimization.distGradStep W g α x := by rfl

/-- Evaluation of `distConsensusStep` at agent `i`. -/
@[simp, grind =] theorem distConsensusStep_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → E → E) (α : Fin n → ℝ)
    (x : Fin n → E) (i : Fin n) :
    distConsensusStep W g α x i = Optimization.mixAgents W x i - α i • g i (x i) := by rfl

/-- Generic two-point state-pair recurrence `(x_{k+1}, x_k)` driven by `step i s_i y_i`. -/
@[expose, nolint defsWithUnderscore]
def distTwoPointState {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (step : Fin n → E → E → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → E → E) (α₀ : Fin n → ℝ) (x₀ : Fin n → E) : ℕ → (Fin n → E) × (Fin n → E)
  | 0 => (distConsensusStep W g α₀ x₀, x₀)
  | k + 1 => let p := distTwoPointState step W g α₀ x₀ k
    (distConsensusStep W g (fun i ↦ step i (p.1 i - p.2 i) (g i (p.1 i) - g i (p.2 i))) p.1, p.1)

/-- Base case `k = 0` of `distTwoPointState`. -/
@[simp, grind =] theorem distTwoPointState_zero {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (step : Fin n → E → E → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → E → E) (α₀ : Fin n → ℝ) (x₀ : Fin n → E) :
    distTwoPointState step W g α₀ x₀ 0 = (distConsensusStep W g α₀ x₀, x₀) := by rfl

/-- Inductive step `k + 1` of `distTwoPointState`. -/
@[simp, grind =] theorem distTwoPointState_succ {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (step : Fin n → E → E → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → E → E) (α₀ : Fin n → ℝ) (x₀ : Fin n → E) (k : ℕ) :
    distTwoPointState step W g α₀ x₀ (k + 1) =
      let p := distTwoPointState step W g α₀ x₀ k
      (distConsensusStep W g
        (fun i ↦ step i (p.1 i - p.2 i) (g i (p.1 i) - g i (p.2 i))) p.1, p.1) := by rfl

/-- Generic two-point distributed iterate sequence extracted from `distTwoPointState`. -/
@[expose, nolint defsWithUnderscore]
def distTwoPointIter {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (step : Fin n → E → E → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → E → E) (α₀ : Fin n → ℝ) (x₀ : Fin n → E) (k : ℕ) : Fin n → E :=
  (distTwoPointState step W g α₀ x₀ k).2

/-- Evaluation of `distTwoPointIter` at step `k`. -/
@[simp, grind =] theorem distTwoPointIter_apply {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (step : Fin n → E → E → ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → E → E) (α₀ : Fin n → ℝ) (x₀ : Fin n → E) (k : ℕ) :
    distTwoPointIter step W g α₀ x₀ k = (distTwoPointState step W g α₀ x₀ k).2 := by rfl

private lemma distTwoPointIter_succ_eq {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (step : Fin n → E → E → ℝ) (W : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → E → E)
    (α₀ : Fin n → ℝ) (x₀ : Fin n → E) (α : ℕ → Fin n → ℝ) (hα0 : α 0 = α₀)
    (hαsucc : ∀ k i, α (k + 1) i = step i (distStepDev (distTwoPointIter step W g α₀ x₀) k i)
      (distGradDev g (distTwoPointIter step W g α₀ x₀) k i)) (k : ℕ) :
    distTwoPointIter step W g α₀ x₀ (k + 1) =
      distConsensusStep W g (α k) (distTwoPointIter step W g α₀ x₀ k) := by
  cases k with
  | zero => rw [hα0]; rfl
  | succ j =>
    rw [show α (j + 1) = fun i ↦ step i (distStepDev (distTwoPointIter step W g α₀ x₀) j i)
      (distGradDev g (distTwoPointIter step W g α₀ x₀) j i) from funext (hαsucc j)]; rfl

private lemma distTwoPointIter_eq_distGradSeq_aux {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (step : Fin n → E → E → ℝ) (W : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → E → E)
    (α₀ : Fin n → ℝ) (x₀ : Fin n → E) (α : ℕ → Fin n → ℝ)
    (hsucc : ∀ k, distTwoPointIter step W g α₀ x₀ (k + 1) =
      distConsensusStep W g (α k) (distTwoPointIter step W g α₀ x₀ k)) (k : ℕ) :
    distTwoPointIter step W g α₀ x₀ k = Optimization.distGradSeq W g α x₀ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [hsucc k, Optimization.distGradSeq_succ, distConsensusStep_eq_distGradStep, ih]

section InnerBBDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

/-- First (long) local Barzilai–Borwein step size `α_{i1}(k)`. -/
@[nolint defsWithUnderscore]
def distBBStep1 (g : Fin n → E → E) (α₀ : Fin n → ℝ) (x : ℕ → Fin n → E) : ℕ → Fin n → ℝ
  | 0, i => α₀ i
  | k + 1, i => Optimization.bbStepLong (distStepDev x k i) (distGradDev g x k i)

/-- Definitional unfolding of `distBBStep1`. -/
theorem distBBStep1_def (g : Fin n → E → E) (α₀ : Fin n → ℝ) (x : ℕ → Fin n → E)
    (k : ℕ) (i : Fin n) : distBBStep1 g α₀ x k i = match k with
      | 0 => α₀ i | j + 1 => Optimization.bbStepLong (distStepDev x j i) (distGradDev g x j i) :=
  by cases k <;> rfl

/-- Base case `k = 0` of `distBBStep1`. -/
@[simp, grind =] theorem distBBStep1_zero (g : Fin n → E → E) (α₀ : Fin n → ℝ)
    (x : ℕ → Fin n → E) (i : Fin n) : distBBStep1 g α₀ x 0 i = α₀ i := by rfl

/-- Inductive step `k + 1` of `distBBStep1`. -/
@[simp, grind =] theorem distBBStep1_succ (g : Fin n → E → E) (α₀ : Fin n → ℝ)
    (x : ℕ → Fin n → E) (k : ℕ) (i : Fin n) : distBBStep1 g α₀ x (k + 1) i =
      Optimization.bbStepLong (distStepDev x k i) (distGradDev g x k i) := by rfl

/-- Second (short) local Barzilai–Borwein step size `α_{i2}(k)`. -/
@[nolint defsWithUnderscore]
def distBBStep2 (g : Fin n → E → E) (α₀ : Fin n → ℝ) (x : ℕ → Fin n → E) : ℕ → Fin n → ℝ
  | 0, i => α₀ i
  | k + 1, i => Optimization.bbStepShort (distStepDev x k i) (distGradDev g x k i)

/-- Definitional unfolding of `distBBStep2`. -/
theorem distBBStep2_def (g : Fin n → E → E) (α₀ : Fin n → ℝ) (x : ℕ → Fin n → E)
    (k : ℕ) (i : Fin n) : distBBStep2 g α₀ x k i = match k with
      | 0 => α₀ i | j + 1 => Optimization.bbStepShort (distStepDev x j i) (distGradDev g x j i) :=
  by cases k <;> rfl

/-- Base case `k = 0` of `distBBStep2`. -/
@[simp, grind =] theorem distBBStep2_zero (g : Fin n → E → E) (α₀ : Fin n → ℝ)
    (x : ℕ → Fin n → E) (i : Fin n) : distBBStep2 g α₀ x 0 i = α₀ i := by rfl

/-- Inductive step `k + 1` of `distBBStep2`. -/
@[simp, grind =] theorem distBBStep2_succ (g : Fin n → E → E) (α₀ : Fin n → ℝ)
    (x : ℕ → Fin n → E) (k : ℕ) (i : Fin n) : distBBStep2 g α₀ x (k + 1) i =
      Optimization.bbStepShort (distStepDev x k i) (distGradDev g x k i) := by rfl

/-- Safeguarded local BB1 step size clamped to `[αMin i, αMax i]`. -/
@[nolint defsWithUnderscore]
def distSafeguardedBBStep1 (αMin αMax : Fin n → ℝ) (g : Fin n → E → E) (α₀ : Fin n → ℝ)
    (x : ℕ → Fin n → E) : ℕ → Fin n → ℝ
  | 0, i => min (αMax i) (max (αMin i) (α₀ i))
  | k + 1, i => Optimization.distBBStep (αMin i) (αMax i) (distStepDev x k i) (distGradDev g x k i)

/-- Definitional unfolding of `distSafeguardedBBStep1`. -/
theorem distSafeguardedBBStep1_def (αMin αMax : Fin n → ℝ) (g : Fin n → E → E)
    (α₀ : Fin n → ℝ) (x : ℕ → Fin n → E) (k : ℕ) (i : Fin n) :
    distSafeguardedBBStep1 αMin αMax g α₀ x k i = match k with
      | 0 => min (αMax i) (max (αMin i) (α₀ i))
      | j + 1 => Optimization.distBBStep (αMin i) (αMax i)
          (distStepDev x j i) (distGradDev g x j i) := by cases k <;> rfl

/-- Base case `k = 0` of `distSafeguardedBBStep1`. -/
@[simp, grind =] theorem distSafeguardedBBStep1_zero (αMin αMax : Fin n → ℝ)
    (g : Fin n → E → E) (α₀ : Fin n → ℝ) (x : ℕ → Fin n → E) (i : Fin n) :
    distSafeguardedBBStep1 αMin αMax g α₀ x 0 i = min (αMax i) (max (αMin i) (α₀ i)) := by rfl

/-- Inductive step `k + 1` of `distSafeguardedBBStep1`. -/
@[simp, grind =] theorem distSafeguardedBBStep1_succ (αMin αMax : Fin n → ℝ)
    (g : Fin n → E → E) (α₀ : Fin n → ℝ) (x : ℕ → Fin n → E) (k : ℕ) (i : Fin n) :
    distSafeguardedBBStep1 αMin αMax g α₀ x (k + 1) i =
      Optimization.distBBStep (αMin i) (αMax i) (distStepDev x k i) (distGradDev g x k i) := by rfl

/-- Safeguarded local BB1 step size lies in `Set.Icc (αMin i) (αMax i)`. -/
theorem distSafeguardedBBStep1_mem_Icc {αMin αMax : Fin n → ℝ}
    (hα : ∀ i : Fin n, αMin i ≤ αMax i) (g : Fin n → E → E) (α₀ : Fin n → ℝ)
    (x : ℕ → Fin n → E) (k : ℕ) (i : Fin n) :
    distSafeguardedBBStep1 αMin αMax g α₀ x k i ∈ Set.Icc (αMin i) (αMax i) := by
  cases k with
  | zero => exact ⟨le_min (hα i) (le_max_left _ _), min_le_left _ _⟩
  | succ j => exact Optimization.distBBStep_mem_Icc (hα i) _ _

/-- Safeguarded local BB2 step size clamped to `[αMin i, αMax i]`. -/
@[nolint defsWithUnderscore]
def distSafeguardedBBStep2 (αMin αMax : Fin n → ℝ) (g : Fin n → E → E) (α₀ : Fin n → ℝ)
    (x : ℕ → Fin n → E) : ℕ → Fin n → ℝ
  | 0, i => min (αMax i) (max (αMin i) (α₀ i))
  | k + 1, i => Optimization.distBBStep (αMin i) (αMax i)
      (Optimization.bbStepShort (distStepDev x k i) (distGradDev g x k i) • distGradDev g x k i)
      (distGradDev g x k i)

/-- Definitional unfolding of `distSafeguardedBBStep2`. -/
theorem distSafeguardedBBStep2_def (αMin αMax : Fin n → ℝ) (g : Fin n → E → E)
    (α₀ : Fin n → ℝ) (x : ℕ → Fin n → E) (k : ℕ) (i : Fin n) :
    distSafeguardedBBStep2 αMin αMax g α₀ x k i = match k with
      | 0 => min (αMax i) (max (αMin i) (α₀ i))
      | j + 1 => Optimization.distBBStep (αMin i) (αMax i)
          (Optimization.bbStepShort (distStepDev x j i) (distGradDev g x j i) •
            distGradDev g x j i) (distGradDev g x j i) := by cases k <;> rfl

/-- Base case `k = 0` of `distSafeguardedBBStep2`. -/
@[simp, grind =] theorem distSafeguardedBBStep2_zero (αMin αMax : Fin n → ℝ)
    (g : Fin n → E → E) (α₀ : Fin n → ℝ) (x : ℕ → Fin n → E) (i : Fin n) :
    distSafeguardedBBStep2 αMin αMax g α₀ x 0 i = min (αMax i) (max (αMin i) (α₀ i)) := by rfl

private lemma distBBStep_bbStepShort_smul (αMin αMax : ℝ) (s y : E) :
    Optimization.distBBStep αMin αMax (Optimization.bbStepShort s y • y) y =
      if 0 < ⟪s, y⟫_ℝ then min αMax (max αMin (Optimization.bbStepShort s y)) else αMax := by
  rw [Optimization.distBBStep_def, Optimization.bbStepShort_def]
  by_cases hy : y = 0
  · subst hy; simp
  · have hy2_pos : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hy)
    rw [show ⟪(⟪s, y⟫_ℝ / ‖y‖ ^ 2) • y, y⟫_ℝ = ⟪s, y⟫_ℝ by
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq]; exact div_mul_cancel₀ _ hy2_pos.ne']
    split_ifs with hpos
    · rw [show ‖(⟪s, y⟫_ℝ / ‖y‖ ^ 2) • y‖ ^ 2 / ⟪s, y⟫_ℝ = ⟪s, y⟫_ℝ / ‖y‖ ^ 2 by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; field_simp [hy2_pos.ne', hpos.ne']]
    · rfl

/-- Inductive step `k + 1` of `distSafeguardedBBStep2` via `Optimization.bbStepShort`. -/
@[simp, grind =] theorem distSafeguardedBBStep2_succ (αMin αMax : Fin n → ℝ)
    (g : Fin n → E → E) (α₀ : Fin n → ℝ) (x : ℕ → Fin n → E) (k : ℕ) (i : Fin n) :
    distSafeguardedBBStep2 αMin αMax g α₀ x (k + 1) i =
      if 0 < ⟪distStepDev x k i, distGradDev g x k i⟫_ℝ then
        min (αMax i) (max (αMin i)
          (Optimization.bbStepShort (distStepDev x k i) (distGradDev g x k i)))
      else αMax i :=
  distBBStep_bbStepShort_smul (αMin i) (αMax i) (distStepDev x k i) (distGradDev g x k i)

/-- Safeguarded local BB2 step size lies in `Set.Icc (αMin i) (αMax i)`. -/
theorem distSafeguardedBBStep2_mem_Icc {αMin αMax : Fin n → ℝ}
    (hα : ∀ i : Fin n, αMin i ≤ αMax i) (g : Fin n → E → E) (α₀ : Fin n → ℝ)
    (x : ℕ → Fin n → E) (k : ℕ) (i : Fin n) :
    distSafeguardedBBStep2 αMin αMax g α₀ x k i ∈ Set.Icc (αMin i) (αMax i) := by
  cases k with
  | zero => exact ⟨le_min (hα i) (le_max_left _ _), min_le_left _ _⟩
  | succ j => exact Optimization.distBBStep_mem_Icc (hα i) _ _

/-- Distributed BB1 iterate sequence generated by `distConsensusStep` and `distBBStep1`. -/
@[expose, nolint defsWithUnderscore]
def distBB1Iter (W : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → E → E) (α₀ : Fin n → ℝ)
    (x₀ : Fin n → E) (k : ℕ) : Fin n → E :=
  distTwoPointIter (fun _ ↦ Optimization.bbStepLong) W g α₀ x₀ k

/-- Base case `k = 0` of `distBB1Iter`. -/
@[simp, grind =] theorem distBB1Iter_zero (W : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → E → E)
    (α₀ : Fin n → ℝ) (x₀ : Fin n → E) : distBB1Iter W g α₀ x₀ 0 = x₀ := by rfl

/-- First iterate `k = 1` of `distBB1Iter`. -/
@[grind =] theorem distBB1Iter_one (W : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → E → E)
    (α₀ : Fin n → ℝ) (x₀ : Fin n → E) :
    distBB1Iter W g α₀ x₀ 1 = distConsensusStep W g α₀ x₀ := by rfl

/-- Inductive step `k + 1` of `distBB1Iter`. -/
@[simp, grind =] theorem distBB1Iter_succ (W : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → E → E)
    (α₀ : Fin n → ℝ) (x₀ : Fin n → E) (k : ℕ) : distBB1Iter W g α₀ x₀ (k + 1) =
      distConsensusStep W g (distBBStep1 g α₀ (distBB1Iter W g α₀ x₀) k)
        (distBB1Iter W g α₀ x₀ k) :=
  distTwoPointIter_succ_eq (fun _ ↦ Optimization.bbStepLong) W g α₀ x₀
    (distBBStep1 g α₀ (distBB1Iter W g α₀ x₀)) rfl (fun _ _ ↦ rfl) k

/-- Definitional recurrence unfolding of `distBB1Iter`. -/
theorem distBB1Iter_def (W : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → E → E)
    (α₀ : Fin n → ℝ) (x₀ : Fin n → E) (k : ℕ) : distBB1Iter W g α₀ x₀ k = match k with
      | 0 => x₀ | j + 1 => distConsensusStep W g (distBBStep1 g α₀ (distBB1Iter W g α₀ x₀) j)
          (distBB1Iter W g α₀ x₀ j) := by
  cases k with | zero => rfl | succ j => exact distBB1Iter_succ W g α₀ x₀ j

/-- Representation of `distBB1Iter` as `Optimization.distGradSeq`. -/
theorem distBB1Iter_eq_distGradSeq (W : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → E → E)
    (α₀ : Fin n → ℝ) (x₀ : Fin n → E) (k : ℕ) : distBB1Iter W g α₀ x₀ k =
      Optimization.distGradSeq W g (distBBStep1 g α₀ (distBB1Iter W g α₀ x₀)) x₀ k :=
  distTwoPointIter_eq_distGradSeq_aux _ W g α₀ x₀ _ (distBB1Iter_succ W g α₀ x₀) k

/-- Two-point state representation of `distBB1Iter`. -/
theorem distBB1Iter_eq_distTwoPointIter (W : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → E → E)
    (α₀ : Fin n → ℝ) (x₀ : Fin n → E) (k : ℕ) :
    distBB1Iter W g α₀ x₀ k =
      distTwoPointIter (fun _ ↦ Optimization.bbStepLong) W g α₀ x₀ k := by rfl

/-- Distributed BB2 iterate sequence generated by `distConsensusStep` and `distBBStep2`. -/
@[expose, nolint defsWithUnderscore]
def distBB2Iter (W : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → E → E) (α₀ : Fin n → ℝ)
    (x₀ : Fin n → E) (k : ℕ) : Fin n → E :=
  distTwoPointIter (fun _ ↦ Optimization.bbStepShort) W g α₀ x₀ k

/-- Base case `k = 0` of `distBB2Iter`. -/
@[simp, grind =] theorem distBB2Iter_zero (W : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → E → E)
    (α₀ : Fin n → ℝ) (x₀ : Fin n → E) : distBB2Iter W g α₀ x₀ 0 = x₀ := by rfl

/-- First iterate `k = 1` of `distBB2Iter`. -/
@[grind =] theorem distBB2Iter_one (W : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → E → E)
    (α₀ : Fin n → ℝ) (x₀ : Fin n → E) :
    distBB2Iter W g α₀ x₀ 1 = distConsensusStep W g α₀ x₀ := by rfl

/-- Inductive step `k + 1` of `distBB2Iter`. -/
@[simp, grind =] theorem distBB2Iter_succ (W : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → E → E)
    (α₀ : Fin n → ℝ) (x₀ : Fin n → E) (k : ℕ) : distBB2Iter W g α₀ x₀ (k + 1) =
      distConsensusStep W g (distBBStep2 g α₀ (distBB2Iter W g α₀ x₀) k)
        (distBB2Iter W g α₀ x₀ k) :=
  distTwoPointIter_succ_eq (fun _ ↦ Optimization.bbStepShort) W g α₀ x₀
    (distBBStep2 g α₀ (distBB2Iter W g α₀ x₀)) rfl (fun _ _ ↦ rfl) k

/-- Definitional recurrence unfolding of `distBB2Iter`. -/
theorem distBB2Iter_def (W : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → E → E)
    (α₀ : Fin n → ℝ) (x₀ : Fin n → E) (k : ℕ) : distBB2Iter W g α₀ x₀ k = match k with
      | 0 => x₀ | j + 1 => distConsensusStep W g (distBBStep2 g α₀ (distBB2Iter W g α₀ x₀) j)
          (distBB2Iter W g α₀ x₀ j) := by
  cases k with | zero => rfl | succ j => exact distBB2Iter_succ W g α₀ x₀ j

/-- Representation of `distBB2Iter` as `Optimization.distGradSeq`. -/
theorem distBB2Iter_eq_distGradSeq (W : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → E → E)
    (α₀ : Fin n → ℝ) (x₀ : Fin n → E) (k : ℕ) : distBB2Iter W g α₀ x₀ k =
      Optimization.distGradSeq W g (distBBStep2 g α₀ (distBB2Iter W g α₀ x₀)) x₀ k :=
  distTwoPointIter_eq_distGradSeq_aux _ W g α₀ x₀ _ (distBB2Iter_succ W g α₀ x₀) k

/-- Two-point state representation of `distBB2Iter`. -/
theorem distBB2Iter_eq_distTwoPointIter (W : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → E → E)
    (α₀ : Fin n → ℝ) (x₀ : Fin n → E) (k : ℕ) :
    distBB2Iter W g α₀ x₀ k =
      distTwoPointIter (fun _ ↦ Optimization.bbStepShort) W g α₀ x₀ k := by rfl

/-- First-component state representation of `distBB2Iter (k + 1)`. -/
theorem distBB2Iter_succ_eq_state_fst (W : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → E → E)
    (α₀ : Fin n → ℝ) (x₀ : Fin n → E) (k : ℕ) :
    distBB2Iter W g α₀ x₀ (k + 1) =
      (distTwoPointState (fun _ ↦ Optimization.bbStepShort) W g α₀ x₀ k).1 := by rfl

/-- Distributed safeguarded BB1 iterate sequence. -/
@[expose, nolint defsWithUnderscore]
def distSafeguardedBB1Iter (W : Matrix (Fin n) (Fin n) ℝ) (αMin αMax : Fin n → ℝ)
    (g : Fin n → E → E) (α₀ : Fin n → ℝ) (x₀ : Fin n → E) (k : ℕ) : Fin n → E :=
  distTwoPointIter (fun i ↦ Optimization.distBBStep (αMin i) (αMax i)) W g
    (fun i ↦ min (αMax i) (max (αMin i) (α₀ i))) x₀ k

/-- Base case `k = 0` of `distSafeguardedBB1Iter`. -/
@[simp, grind =] theorem distSafeguardedBB1Iter_zero (W : Matrix (Fin n) (Fin n) ℝ)
    (αMin αMax : Fin n → ℝ) (g : Fin n → E → E) (α₀ : Fin n → ℝ) (x₀ : Fin n → E) :
    distSafeguardedBB1Iter W αMin αMax g α₀ x₀ 0 = x₀ := by rfl

/-- Inductive step `k + 1` of `distSafeguardedBB1Iter`. -/
@[simp, grind =] theorem distSafeguardedBB1Iter_succ (W : Matrix (Fin n) (Fin n) ℝ)
    (αMin αMax : Fin n → ℝ) (g : Fin n → E → E) (α₀ : Fin n → ℝ) (x₀ : Fin n → E) (k : ℕ) :
    distSafeguardedBB1Iter W αMin αMax g α₀ x₀ (k + 1) = distConsensusStep W g
      (distSafeguardedBBStep1 αMin αMax g α₀ (distSafeguardedBB1Iter W αMin αMax g α₀ x₀) k)
      (distSafeguardedBB1Iter W αMin αMax g α₀ x₀ k) :=
  distTwoPointIter_succ_eq (fun i ↦ Optimization.distBBStep (αMin i) (αMax i)) W g
    (fun i ↦ min (αMax i) (max (αMin i) (α₀ i))) x₀
    (distSafeguardedBBStep1 αMin αMax g α₀ (distSafeguardedBB1Iter W αMin αMax g α₀ x₀))
    rfl (fun _ _ ↦ rfl) k

/-- Representation of `distSafeguardedBB1Iter` as `Optimization.distGradSeq`. -/
theorem distSafeguardedBB1Iter_eq_distGradSeq (W : Matrix (Fin n) (Fin n) ℝ)
    (αMin αMax : Fin n → ℝ) (g : Fin n → E → E) (α₀ : Fin n → ℝ) (x₀ : Fin n → E) (k : ℕ) :
    distSafeguardedBB1Iter W αMin αMax g α₀ x₀ k = Optimization.distGradSeq W g
      (distSafeguardedBBStep1 αMin αMax g α₀ (distSafeguardedBB1Iter W αMin αMax g α₀ x₀))
      x₀ k :=
  distTwoPointIter_eq_distGradSeq_aux _ W g _ x₀ _
    (distSafeguardedBB1Iter_succ W αMin αMax g α₀ x₀) k

/-- Distributed safeguarded BB2 iterate sequence. -/
@[expose, nolint defsWithUnderscore]
def distSafeguardedBB2Iter (W : Matrix (Fin n) (Fin n) ℝ) (αMin αMax : Fin n → ℝ)
    (g : Fin n → E → E) (α₀ : Fin n → ℝ) (x₀ : Fin n → E) (k : ℕ) : Fin n → E :=
  distTwoPointIter
    (fun i s y ↦ Optimization.distBBStep (αMin i) (αMax i) (Optimization.bbStepShort s y • y) y)
    W g (fun i ↦ min (αMax i) (max (αMin i) (α₀ i))) x₀ k

/-- Base case `k = 0` of `distSafeguardedBB2Iter`. -/
@[simp, grind =] theorem distSafeguardedBB2Iter_zero (W : Matrix (Fin n) (Fin n) ℝ)
    (αMin αMax : Fin n → ℝ) (g : Fin n → E → E) (α₀ : Fin n → ℝ) (x₀ : Fin n → E) :
    distSafeguardedBB2Iter W αMin αMax g α₀ x₀ 0 = x₀ := by rfl

/-- Inductive step `k + 1` of `distSafeguardedBB2Iter`. -/
@[simp, grind =] theorem distSafeguardedBB2Iter_succ (W : Matrix (Fin n) (Fin n) ℝ)
    (αMin αMax : Fin n → ℝ) (g : Fin n → E → E) (α₀ : Fin n → ℝ) (x₀ : Fin n → E) (k : ℕ) :
    distSafeguardedBB2Iter W αMin αMax g α₀ x₀ (k + 1) = distConsensusStep W g
      (distSafeguardedBBStep2 αMin αMax g α₀ (distSafeguardedBB2Iter W αMin αMax g α₀ x₀) k)
      (distSafeguardedBB2Iter W αMin αMax g α₀ x₀ k) :=
  distTwoPointIter_succ_eq
    (fun i s y ↦ Optimization.distBBStep (αMin i) (αMax i) (Optimization.bbStepShort s y • y) y)
    W g (fun i ↦ min (αMax i) (max (αMin i) (α₀ i))) x₀
    (distSafeguardedBBStep2 αMin αMax g α₀ (distSafeguardedBB2Iter W αMin αMax g α₀ x₀))
    rfl (fun _ _ ↦ rfl) k

/-- Representation of `distSafeguardedBB2Iter` as `Optimization.distGradSeq`. -/
theorem distSafeguardedBB2Iter_eq_distGradSeq (W : Matrix (Fin n) (Fin n) ℝ)
    (αMin αMax : Fin n → ℝ) (g : Fin n → E → E) (α₀ : Fin n → ℝ) (x₀ : Fin n → E) (k : ℕ) :
    distSafeguardedBB2Iter W αMin αMax g α₀ x₀ k = Optimization.distGradSeq W g
      (distSafeguardedBBStep2 αMin αMax g α₀ (distSafeguardedBB2Iter W αMin αMax g α₀ x₀))
      x₀ k :=
  distTwoPointIter_eq_distGradSeq_aux _ W g _ x₀ _
    (distSafeguardedBB2Iter_succ W αMin αMax g α₀ x₀) k

end InnerBBDefs

/-- Kronecker block-vector equivalence on `EuclideanSpace ℝ (Fin n × Fin p)`: stacking
`distConsensusStep W g α x` matches `(W ⊗ I_p) X - diag(α ⊗ 1_p) ∇f(X)`. -/
theorem distConsensusStep_eq_kronecker {n p : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (α : Fin n → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    let X : EuclideanSpace ℝ (Fin n × Fin p) :=
      WithLp.toLp 2 (fun ij : Fin n × Fin p ↦ (x ij.1).ofLp ij.2)
    let G : EuclideanSpace ℝ (Fin n × Fin p) :=
      WithLp.toLp 2 (fun ij : Fin n × Fin p ↦ (g ij.1 (x ij.1)).ofLp ij.2)
    let D : Matrix (Fin n × Fin p) (Fin n × Fin p) ℝ :=
      Matrix.diagonal (fun ij : Fin n × Fin p ↦ α ij.1)
    WithLp.toLp 2 (fun ij : Fin n × Fin p ↦ (distConsensusStep W g α x ij.1).ofLp ij.2) =
      (W ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)).toEuclideanLin X - D.toEuclideanLin G := by
  intro X G D; apply WithLp.ofLp_injective 2; ext ⟨i, r⟩
  have hW : ((W ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)).toEuclideanLin X).ofLp (i, r) =
      ∑ j : Fin n, W i j * (x j).ofLp r := by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.kronecker_apply, Matrix.one_apply, X, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun j _ ↦ by simp
  have hD : (D.toEuclideanLin G).ofLp (i, r) = α i * (g i (x i)).ofLp r := by
    simp [D, G, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  have hsum : (∑ j : Fin n, W i j • x j).ofLp r = ∑ j : Fin n, W i j * (x j).ofLp r := by
    change (WithLp.linearEquiv 2 ℝ (Fin p → ℝ) (∑ j : Fin n, W i j • x j)) r = _
    rw [map_sum, Finset.sum_apply]; exact Finset.sum_congr rfl fun j _ ↦ by simp
  simp only [PiLp.sub_apply, distConsensusStep_apply, Optimization.mixAgents_apply,
    PiLp.smul_apply, smul_eq_mul, hsum, hW, hD]

/-- Uniform-stepsize specialization of `distConsensusStep_eq_kronecker`. -/
theorem distConsensusStep_eq_kronecker_uniform {n p : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (α₀ : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    let X : EuclideanSpace ℝ (Fin n × Fin p) :=
      WithLp.toLp 2 (fun ij : Fin n × Fin p ↦ (x ij.1).ofLp ij.2)
    let G : EuclideanSpace ℝ (Fin n × Fin p) :=
      WithLp.toLp 2 (fun ij : Fin n × Fin p ↦ (g ij.1 (x ij.1)).ofLp ij.2)
    WithLp.toLp 2 (fun ij : Fin n × Fin p ↦
      (distConsensusStep W g (fun _ ↦ α₀) x ij.1).ofLp ij.2) =
      (W ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)).toEuclideanLin X - α₀ • G := by
  intro X G
  have h := distConsensusStep_eq_kronecker W g (fun _ ↦ α₀) x; dsimp only at h
  rwa [show (Matrix.diagonal (fun _ : Fin n × Fin p ↦ α₀)).toEuclideanLin G = α₀ • G from by
    apply WithLp.ofLp_injective 2; ext ⟨i, r⟩
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]] at h

end DistributedBBDefs

/-! ### 2. Section 5: Distributed Consensus and Q-Linear Neighborhood Convergence -/

section DistributedConvergence

private lemma nonneg_of_opNorm_sub_centering_fin {n : ℕ} (hn : n ≠ 0)
    {W : Matrix (Fin n) (Fin n) ℝ} {lam : ℝ}
    (hop : ∀ u : EuclideanSpace ℝ (Fin n),
      ‖(W - Optimization.centeringMatrix n).toEuclideanLin u‖ ≤ lam * ‖u‖) : 0 ≤ lam := by
  let u₀ : EuclideanSpace ℝ (Fin n) := PiLp.single 2 ⟨0, Nat.pos_of_ne_zero hn⟩ 1
  have h := hop u₀; rw [show ‖u₀‖ = 1 by simp [u₀, PiLp.norm_single], mul_one] at h
  exact (norm_nonneg _).trans h

private lemma inv_card_mul_sum_le {n : ℕ} (hn : n ≠ 0) (f : Fin n → ℝ) (c : ℝ)
    (hf : ∀ i, f i ≤ c) : (n : ℝ)⁻¹ * ∑ i : Fin n, f i ≤ c := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  calc (n : ℝ)⁻¹ * ∑ i : Fin n, f i
      ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, c :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hf i) (inv_nonneg.2 hnR.le)
    _ = c := by simp [hnR.ne']

private lemma agentMean_mem_Icc_fin {n : ℕ} (hn : n ≠ 0) {α : Fin n → ℝ} {a b : ℝ}
    (hα : ∀ i, a ≤ α i ∧ α i ≤ b) :
    a ≤ Optimization.agentMean α ∧ Optimization.agentMean α ≤ b := by
  simp only [Optimization.agentMean_def, smul_eq_mul]
  refine ⟨?_, inv_card_mul_sum_le hn α b fun i ↦ (hα i).2⟩
  have hneg := inv_card_mul_sum_le hn (fun i ↦ -α i) (-a) fun i ↦ neg_le_neg (hα i).1
  simpa only [Finset.sum_neg_distrib, mul_neg, neg_le_neg_iff] using hneg

private lemma sqrt_sum_range_sq_le_div_nat {a : ℕ → ℝ} {μ : ℝ} (k : ℕ)
    (ha : ∀ m, |a m| ≤ 1 / μ) : √(∑ m ∈ Finset.range k, (a m) ^ 2) ≤ √k / μ := by
  cases k with | zero => simp | succ j => simpa using Optimization.sqrt_sum_range_sq_le_div j ha

private lemma unit_consensus_bound_of_distGradSeq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} {lam G : ℝ}
    (hW : W ∈ doublyStochastic ℝ (Fin n))
    (hop : ∀ u : EuclideanSpace ℝ (Fin n),
      ‖(W - Optimization.centeringMatrix n).toEuclideanLin u‖ ≤ lam * ‖u‖)
    (g : Fin n → E → E) (α : ℕ → Fin n → ℝ) (x₀ : Fin n → E) (k : ℕ)
    (hce0 : Optimization.consensusEnergy x₀ = 0)
    (hg : ∀ m j, ‖g j (Optimization.distGradSeq W g α x₀ m j)‖ ≤ G)
    (hstep : ∑ m ∈ Finset.range k, ∑ j : Fin n, (α m j) ^ 2 ≤
      1 / (G ^ 2 * ∑ m ∈ Finset.range k, lam ^ (2 * (k - 1 - m)))) (i : Fin n) :
    ‖Optimization.agentDev (Optimization.distGradSeq W g α x₀ k) i‖ ≤ 1 := by
  let x := Optimization.distGradSeq W g α x₀
  have hlam0 : 0 ≤ lam := nonneg_of_opNorm_sub_centering_fin (Fin.pos i).ne' hop
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hg 0 i)
  have hdev := Optimization.norm_agentDev_distGradSeq_le hW hop g α x₀ k i
  rw [hce0, Real.sqrt_zero, mul_zero, zero_add] at hdev
  have hterm : ∀ m : ℕ, √(∑ j : Fin n, (α m j) ^ 2 * ‖g j (x m j)‖ ^ 2) ≤
      G * √(∑ j : Fin n, (α m j) ^ 2) := fun m ↦ by
    have hsq : ∑ j : Fin n, (α m j) ^ 2 * ‖g j (x m j)‖ ^ 2 ≤ G ^ 2 * ∑ j : Fin n, (α m j) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ by
        rw [mul_comm (G ^ 2)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hg m j) 2) (sq_nonneg _)
    calc √(∑ j : Fin n, (α m j) ^ 2 * ‖g j (x m j)‖ ^ 2)
        ≤ √(G ^ 2 * ∑ j : Fin n, (α m j) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = G * √(∑ j : Fin n, (α m j) ^ 2) := by
          rw [Real.sqrt_mul (sq_nonneg G), Real.sqrt_sq hG0]
  have hsum_le : ‖Optimization.agentDev (x k) i‖ ≤
      G * ∑ m ∈ Finset.range k, lam ^ (k - 1 - m) * √(∑ j : Fin n, (α m j) ^ 2) := by
    rw [Finset.mul_sum]; refine hdev.trans (Finset.sum_le_sum fun m _ ↦ ?_)
    linarith [mul_le_mul_of_nonneg_left (hterm m) (pow_nonneg hlam0 (k - 1 - m))]
  set S_lam : ℝ := ∑ m ∈ Finset.range k, lam ^ (2 * (k - 1 - m))
  set S_α : ℝ := ∑ m ∈ Finset.range k, ∑ j : Fin n, (α m j) ^ 2
  have hcs : (∑ m ∈ Finset.range k, lam ^ (k - 1 - m) * √(∑ j : Fin n, (α m j) ^ 2)) ^ 2 ≤
      S_lam * S_α := by
    have hraw := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range k)
      (fun m ↦ lam ^ (k - 1 - m)) (fun m ↦ √(∑ j : Fin n, (α m j) ^ 2))
    have h1 : (∑ m ∈ Finset.range k, (lam ^ (k - 1 - m)) ^ 2) = S_lam :=
      Finset.sum_congr rfl fun m _ ↦ by rw [← pow_mul, mul_comm]
    have h2 : (∑ m ∈ Finset.range k, (√(∑ j : Fin n, (α m j) ^ 2)) ^ 2) = S_α :=
      Finset.sum_congr rfl fun m _ ↦ Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rwa [h1, h2] at hraw
  have hdiv_le : (G ^ 2 * S_lam) * (1 / (G ^ 2 * S_lam)) ≤ 1 := by
    by_cases h0 : G ^ 2 * S_lam = 0
    · simp [h0]
    · rw [mul_one_div_cancel h0]
  have hsq_le : ‖Optimization.agentDev (x k) i‖ ^ 2 ≤ 1 ^ 2 := by
    calc ‖Optimization.agentDev (x k) i‖ ^ 2
        ≤ G ^ 2 * (∑ m ∈ Finset.range k,
            lam ^ (k - 1 - m) * √(∑ j : Fin n, (α m j) ^ 2)) ^ 2 := by
          simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hsum_le 2
      _ ≤ (G ^ 2 * S_lam) * S_α := by linarith [mul_le_mul_of_nonneg_left hcs (sq_nonneg G)]
      _ ≤ (G ^ 2 * S_lam) * (1 / (G ^ 2 * S_lam)) :=
          mul_le_mul_of_nonneg_left hstep
            (mul_nonneg (sq_nonneg G) (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hlam0 _))
      _ ≤ 1 ^ 2 := by simpa using hdiv_le
  exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).1 hsq_le

/-- Triangle inequality splitting each agent's optimality error into consensus disagreement and
network-mean optimality error. -/
theorem dist_triangle_inequality {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (x : ℕ → Fin n → E) (xStar : E) (k : ℕ) (i : Fin n) :
    ‖x k i - xStar‖ ≤
      ‖Optimization.agentDev (x k) i‖ + ‖Optimization.agentMean (x k) - xStar‖ := by
  rw [show x k i - xStar =
    Optimization.agentDev (x k) i + (Optimization.agentMean (x k) - xStar) by
    rw [Optimization.agentDev_apply]; abel]
  exact norm_add_le _ _

section InnerConv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

private lemma dist_bb_bounds_aux (hn : n ≠ 0) {W : Matrix (Fin n) (Fin n) ℝ} {lam μ : ℝ}
    (hW : W ∈ doublyStochastic ℝ (Fin n))
    (hop : ∀ u : EuclideanSpace ℝ (Fin n),
      ‖(W - Optimization.centeringMatrix n).toEuclideanLin u‖ ≤ lam * ‖u‖)
    (hlam : lam < 1) (hμ : 0 < μ) (g : Fin n → E → E) (step : E → E → ℝ)
    (hstep_mem : ∀ i : Fin n, ∀ a b : E, a ≠ b →
      0 ≤ step (a - b) (g i a - g i b) ∧ step (a - b) (g i a - g i b) ≤ 1 / μ)
    (x₀ : Fin n → E) (α₀ : Fin n → ℝ) (hα₀ : ∀ i : Fin n, 0 ≤ α₀ i ∧ α₀ i ≤ 1 / μ)
    (x : ℕ → Fin n → E) (α : ℕ → Fin n → ℝ)
    (hx_seq : ∀ m, x m = Optimization.distGradSeq W g α x₀ m)
    (hα_zero : ∀ i, α 0 i = α₀ i)
    (hα_succ : ∀ m i, α (m + 1) i = step (distStepDev x m i) (distGradDev g x m i))
    (hne : ∀ (m : ℕ) (i : Fin n), x (m + 1) i ≠ x m i) (k : ℕ) :
    (∀ i : Fin n, ‖Optimization.agentDev (x k) i‖ ≤ lam ^ k * √(Optimization.consensusEnergy x₀) +
      ∑ m ∈ Finset.range k, lam ^ (k - 1 - m) *
        √(∑ j : Fin n, (α m j) ^ 2 * ‖g j (x m j)‖ ^ 2)) ∧
    (∀ (αInit : ℝ) (z₀ : E) (i : Fin n), ‖Optimization.agentDev
        (Optimization.distGradSeq W g (fun _ _ ↦ αInit) (fun _ ↦ z₀) k) i‖ ≤
      |αInit| * √(∑ m ∈ Finset.range k, lam ^ (2 * (k - 1 - m))) * √(∑ m ∈ Finset.range k,
        ∑ j : Fin n,
          ‖g j (Optimization.distGradSeq W g (fun _ _ ↦ αInit) (fun _ ↦ z₀) m j)‖ ^ 2)) ∧
    (∀ i : Fin n, √(∑ m ∈ Finset.range (k + 1), (α m i) ^ 2) ≤ √(k + 1) / μ ∧
      √(∑ m ∈ Finset.range k, (α m i) ^ 2) ≤ √k / μ) ∧
    √(∑ m ∈ Finset.range k, lam ^ (2 * (k - 1 - m))) ≤ 1 / √(1 - lam ^ 2) ∧
    (∀ G : ℝ, (∀ m j, ‖g j (x m j)‖ ≤ G) → Optimization.consensusEnergy x₀ = 0 →
      (∑ m ∈ Finset.range k, ∑ j : Fin n, (α m j) ^ 2 ≤
        1 / (G ^ 2 * ∑ m ∈ Finset.range k, lam ^ (2 * (k - 1 - m)))) →
      ∀ i : Fin n, ‖Optimization.agentDev (x k) i‖ ≤ 1) := by
  have hlam0 : 0 ≤ lam := nonneg_of_opNorm_sub_centering_fin hn hop
  have hx_fun : x = Optimization.distGradSeq W g α x₀ := funext hx_seq
  have hneg_inv : -(1 / μ) ≤ 0 := neg_nonpos.2 (one_div_nonneg.2 hμ.le)
  have hα_abs : ∀ (i : Fin n) (m : ℕ), |α m i| ≤ 1 / μ := fun i m ↦ by
    cases m with
    | zero => rw [hα_zero i]; exact abs_le.2 ⟨hneg_inv.trans (hα₀ i).1, (hα₀ i).2⟩
    | succ j =>
      rw [hα_succ j i]; have hm := hstep_mem i (x (j + 1) i) (x j i) (hne j i)
      exact abs_le.2 ⟨hneg_inv.trans hm.1, hm.2⟩
  refine ⟨fun i ↦ ?_, fun αInit z₀ i ↦ ?_, fun i ↦ ?_, ?_, fun G hg hce0 hstep i ↦ ?_⟩
  · rw [hx_fun]; exact Optimization.norm_agentDev_distGradSeq_le hW hop g α x₀ k i
  · exact Optimization.norm_agentDev_distGradSeq_uniform_le hW hop g αInit z₀ k i
  · exact ⟨Optimization.sqrt_sum_range_sq_le_div k (hα_abs i),
      sqrt_sum_range_sq_le_div_nat k (hα_abs i)⟩
  · exact Optimization.sqrt_sum_geom_sq_le_one_div_sqrt_one_sub_sq hlam0 hlam k
  · rw [hx_fun]; exact unit_consensus_bound_of_distGradSeq hW hop g α x₀ k hce0
      (fun m j ↦ by simpa only [hx_fun] using hg m j) hstep i

/-- Repaired consensus-deviation, cumulative BB1 step-size, geometric-tail, and unit-consensus
bounds for distributed BB1 (`distBB1Iter` and `distBBStep1`). -/
theorem lemma_bounds1_repaired (hn : n ≠ 0) {W : Matrix (Fin n) (Fin n) ℝ} {lam μ L : ℝ}
    (hW : W ∈ doublyStochastic ℝ (Fin n))
    (hop : ∀ u : EuclideanSpace ℝ (Fin n),
      ‖(W - Optimization.centeringMatrix n).toEuclideanLin u‖ ≤ lam * ‖u‖)
    (hlam : lam < 1) (hμ : 0 < μ) {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hf : ∀ i : Fin n, StrongConvexOn Set.univ μ (f i))
    (hgrad : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i))
    (x₀ : Fin n → E) (α₀ : Fin n → ℝ) (hα₀ : ∀ i : Fin n, 0 ≤ α₀ i ∧ α₀ i ≤ 1 / μ)
    (hne : ∀ (m : ℕ) (i : Fin n),
      distBB1Iter W g α₀ x₀ (m + 1) i ≠ distBB1Iter W g α₀ x₀ m i) (k : ℕ) :
    let x := distBB1Iter W g α₀ x₀
    let α := distBBStep1 g α₀ x
    (∀ i : Fin n, ‖Optimization.agentDev (x k) i‖ ≤ lam ^ k * √(Optimization.consensusEnergy x₀) +
      ∑ m ∈ Finset.range k, lam ^ (k - 1 - m) *
        √(∑ j : Fin n, (α m j) ^ 2 * ‖g j (x m j)‖ ^ 2)) ∧
    (∀ (αInit : ℝ) (z₀ : E) (i : Fin n), ‖Optimization.agentDev
        (Optimization.distGradSeq W g (fun _ _ ↦ αInit) (fun _ ↦ z₀) k) i‖ ≤
      |αInit| * √(∑ m ∈ Finset.range k, lam ^ (2 * (k - 1 - m))) * √(∑ m ∈ Finset.range k,
        ∑ j : Fin n,
          ‖g j (Optimization.distGradSeq W g (fun _ _ ↦ αInit) (fun _ ↦ z₀) m j)‖ ^ 2)) ∧
    (∀ i : Fin n, √(∑ m ∈ Finset.range (k + 1), (α m i) ^ 2) ≤ √(k + 1) / μ ∧
      √(∑ m ∈ Finset.range k, (α m i) ^ 2) ≤ √k / μ) ∧
    √(∑ m ∈ Finset.range k, lam ^ (2 * (k - 1 - m))) ≤ 1 / √(1 - lam ^ 2) ∧
    (∀ G : ℝ, (∀ m j, ‖g j (x m j)‖ ≤ G) → Optimization.consensusEnergy x₀ = 0 →
      (∑ m ∈ Finset.range k, ∑ j : Fin n, (α m j) ^ 2 ≤
        1 / (G ^ 2 * ∑ m ∈ Finset.range k, lam ^ (2 * (k - 1 - m)))) →
      ∀ i : Fin n, ‖Optimization.agentDev (x k) i‖ ≤ 1) := by
  refine dist_bb_bounds_aux hn hW hop hlam hμ g Optimization.bbStepLong
    (fun i a b hab ↦ ?_) x₀ α₀ hα₀ (distBB1Iter W g α₀ x₀)
    (distBBStep1 g α₀ (distBB1Iter W g α₀ x₀))
    (distBB1Iter_eq_distGradSeq W g α₀ x₀) (fun _ ↦ rfl) (fun _ _ ↦ rfl) hne k
  obtain ⟨hin, _, _, _, hhi⟩ := Optimization.bbStep_mem_Icc hμ (hf i) (hgrad i) hab
  exact ⟨(Optimization.bbStepLong_pos (by rw [real_inner_comm]; exact hin)).le, hhi⟩

/-- Repaired consensus-deviation, cumulative BB2 step-size, geometric-tail, and unit-consensus
bounds for distributed BB2 (`distBB2Iter` and `distBBStep2`). -/
theorem lemma_bounds2_repaired (hn : n ≠ 0) {W : Matrix (Fin n) (Fin n) ℝ} {lam μ L : ℝ}
    (hW : W ∈ doublyStochastic ℝ (Fin n))
    (hop : ∀ u : EuclideanSpace ℝ (Fin n),
      ‖(W - Optimization.centeringMatrix n).toEuclideanLin u‖ ≤ lam * ‖u‖)
    (hlam : lam < 1) (hμ : 0 < μ) {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hf : ∀ i : Fin n, StrongConvexOn Set.univ μ (f i))
    (hgrad : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i))
    (x₀ : Fin n → E) (α₀ : Fin n → ℝ) (hα₀ : ∀ i : Fin n, 0 ≤ α₀ i ∧ α₀ i ≤ 1 / μ)
    (hne : ∀ (m : ℕ) (i : Fin n),
      distBB2Iter W g α₀ x₀ (m + 1) i ≠ distBB2Iter W g α₀ x₀ m i) (k : ℕ) :
    let x := distBB2Iter W g α₀ x₀
    let α := distBBStep2 g α₀ x
    (∀ i : Fin n, ‖Optimization.agentDev (x k) i‖ ≤ lam ^ k * √(Optimization.consensusEnergy x₀) +
      ∑ m ∈ Finset.range k, lam ^ (k - 1 - m) *
        √(∑ j : Fin n, (α m j) ^ 2 * ‖g j (x m j)‖ ^ 2)) ∧
    (∀ (αInit : ℝ) (z₀ : E) (i : Fin n), ‖Optimization.agentDev
        (Optimization.distGradSeq W g (fun _ _ ↦ αInit) (fun _ ↦ z₀) k) i‖ ≤
      |αInit| * √(∑ m ∈ Finset.range k, lam ^ (2 * (k - 1 - m))) * √(∑ m ∈ Finset.range k,
        ∑ j : Fin n,
          ‖g j (Optimization.distGradSeq W g (fun _ _ ↦ αInit) (fun _ ↦ z₀) m j)‖ ^ 2)) ∧
    (∀ i : Fin n, √(∑ m ∈ Finset.range (k + 1), (α m i) ^ 2) ≤ √(k + 1) / μ ∧
      √(∑ m ∈ Finset.range k, (α m i) ^ 2) ≤ √k / μ) ∧
    √(∑ m ∈ Finset.range k, lam ^ (2 * (k - 1 - m))) ≤ 1 / √(1 - lam ^ 2) ∧
    (∀ G : ℝ, (∀ m j, ‖g j (x m j)‖ ≤ G) → Optimization.consensusEnergy x₀ = 0 →
      (∑ m ∈ Finset.range k, ∑ j : Fin n, (α m j) ^ 2 ≤
        1 / (G ^ 2 * ∑ m ∈ Finset.range k, lam ^ (2 * (k - 1 - m)))) →
      ∀ i : Fin n, ‖Optimization.agentDev (x k) i‖ ≤ 1) := by
  refine dist_bb_bounds_aux hn hW hop hlam hμ g Optimization.bbStepShort
    (fun i a b hab ↦ ?_) x₀ α₀ hα₀ (distBB2Iter W g α₀ x₀)
    (distBBStep2 g α₀ (distBB2Iter W g α₀ x₀))
    (distBB2Iter_eq_distGradSeq W g α₀ x₀) (fun _ ↦ rfl) (fun _ _ ↦ rfl) hne k
  obtain ⟨hin, _, _, hord, hhi⟩ := Optimization.bbStep_mem_Icc hμ (hf i) (hgrad i) hab
  exact ⟨(Optimization.bbStepShort_pos (by rw [real_inner_comm]; exact hin)).le, hord.trans hhi⟩

/-- Repaired spectral step-size bracket and network-average inclusion corollary. -/
theorem corollary_cbb1_repaired (hn : n ≠ 0) {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hf : ∀ i : Fin n, StrongConvexOn Set.univ μ (f i))
    (hgrad : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i))
    (α₀ : Fin n → ℝ) (x : ℕ → Fin n → E) (k : ℕ)
    (hne : ∀ i : Fin n, x (k + 1) i ≠ x k i) :
    (1 / L ≤ bbStepUpperBound μ L ∧ bbStepUpperBound μ L ≤ 1 / μ) ∧
    (∀ i : Fin n, 1 / L ≤ distBBStep2 g α₀ x (k + 1) i ∧
      distBBStep2 g α₀ x (k + 1) i ≤ distBBStep1 g α₀ x (k + 1) i ∧
      distBBStep1 g α₀ x (k + 1) i ≤ 1 / μ) ∧
    (1 / L ≤ Optimization.agentMean (distBBStep2 g α₀ x (k + 1)) ∧
      Optimization.agentMean (distBBStep2 g α₀ x (k + 1)) ≤ 1 / μ) ∧
    (1 / L ≤ Optimization.agentMean (distBBStep1 g α₀ x (k + 1)) ∧
      Optimization.agentMean (distBBStep1 g α₀ x (k + 1)) ≤ 1 / μ) := by
  have hbr : ∀ i : Fin n, 1 / L ≤ distBBStep2 g α₀ x (k + 1) i ∧
      distBBStep2 g α₀ x (k + 1) i ≤ distBBStep1 g α₀ x (k + 1) i ∧
      distBBStep1 g α₀ x (k + 1) i ≤ 1 / μ := fun i ↦ by
    obtain ⟨_, _, h2, hord, h1⟩ := Optimization.bbStep_mem_Icc hμ (hf i) (hgrad i) (hne i)
    exact ⟨h2, hord, h1⟩
  refine ⟨⟨one_div_le_bbStepUpperBound hμ hμL, bbStepUpperBound_le_one_div hμ hμL⟩, hbr, ?_, ?_⟩
  · exact agentMean_mem_Icc_fin hn fun i ↦ ⟨(hbr i).1, (hbr i).2.1.trans (hbr i).2.2⟩
  · exact agentMean_mem_Icc_fin hn fun i ↦ ⟨(hbr i).1.trans (hbr i).2.1, (hbr i).2.2⟩

end InnerConv

/-- Network-average step-size lower bound: `1 / (n * L) < Optimization.agentMean α`. -/
theorem avg_step_size_gt_one_div_mul {n : ℕ} (hn : n ≠ 0) {L : ℝ} (hL : 0 < L)
    {α : Fin n → ℝ} (hα : ∀ i : Fin n, 1 / L < α i) :
    1 / ((n : ℝ) * L) < Optimization.agentMean α := by
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn_pos
  have hsum : 1 / L < ∑ i : Fin n, α i := by
    calc 1 / L = 1 * (1 / L) := (one_mul _).symm
      _ ≤ (n : ℝ) * (1 / L) :=
          mul_le_mul_of_nonneg_right (Nat.one_le_cast.2 hn_pos) (one_div_nonneg.2 hL.le)
      _ = ∑ _i : Fin n, (1 / L) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ < ∑ i : Fin n, α i :=
          Finset.sum_lt_sum_of_nonempty ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩ fun i _ ↦ hα i
  rw [Optimization.agentMean_def, smul_eq_mul,
    show 1 / ((n : ℝ) * L) = (n : ℝ)⁻¹ * (1 / L) by field_simp [hnR.ne', hL.ne']]
  exact mul_lt_mul_of_pos_left hsum (inv_pos.2 hnR)

/-- Normalized Nesterov curvature ratio bound across `n ≥ 1` agents. -/
theorem nesterov_coeff_div_mul_le_one {n : ℕ} (hn : 1 ≤ n) {μ L : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) : nesterovCurvatureCoeff μ L / ((n : ℝ) * L) ≤ 1 := by
  have h1n : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  have hL : 0 < L := hμ.trans_le hμL
  rw [show nesterovCurvatureCoeff μ L / ((n : ℝ) * L) =
    (nesterovCurvatureCoeff μ L / L) / n by ring]
  exact (div_le_one (by linarith)).2 ((nesterovCurvatureCoeff_div_le_one hμ hμL).trans h1n)

private lemma distTwoPointIter_const_of_consensus {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} (hn : n ≠ 0) {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ doublyStochastic ℝ (Fin n)) (step0 : E → E → ℝ) (g : Fin n → E → E)
    (αInit : Fin n → ℝ) (x₀ : Fin n → E)
    (hce0 : Optimization.consensusEnergy x₀ = 0)
    (hαInit : ∀ i j : Fin n, αInit i = αInit j)
    (hg_eq : ∀ i j : Fin n, g i = g j) :
    let x := distTwoPointIter (fun _ ↦ step0) W g αInit x₀
    let α : ℕ → Fin n → ℝ := fun k i ↦ match k with
      | 0 => αInit i
      | m + 1 => step0 (distStepDev x m i) (distGradDev g x m i)
    (∀ k : ℕ, ∃ c : E, x k = fun _ ↦ c) ∧
    (∀ k : ℕ, Optimization.consensusEnergy (x k) = 0) ∧
    (∀ (k : ℕ) (i j : Fin n), α k i = α k j) := by
  intro x α
  let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  have hx₀_const : x₀ = fun _ ↦ Optimization.agentMean x₀ := by
    ext i
    have hdev0 : Optimization.agentDev x₀ i = 0 := by
      rw [← norm_eq_zero]
      exact le_antisymm
        ((Optimization.norm_agentDev_le_sqrt_consensusEnergy x₀ i).trans
          (by rw [hce0, Real.sqrt_zero]))
        (norm_nonneg _)
    exact sub_eq_zero.1 hdev0
  have hstate : ∀ k : ℕ, ∃ c₁ c₀ : E,
      distTwoPointState (fun _ ↦ step0) W g αInit x₀ k = (fun _ ↦ c₁, fun _ ↦ c₀) := by
    intro k
    induction k with
    | zero =>
      let c₀ := Optimization.agentMean x₀
      refine ⟨c₀ - αInit i₀ • g i₀ c₀, c₀, ?_⟩
      rw [distTwoPointState_zero]
      ext1
      · ext i
        dsimp only
        rw [distConsensusStep_apply, hx₀_const, Optimization.mixAgents_const hW c₀ i,
          hαInit i i₀, hg_eq i i₀]
      · exact hx₀_const
    | succ k ih =>
      obtain ⟨c₁, c₀, hk⟩ := ih
      let a := step0 (c₁ - c₀) (g i₀ c₁ - g i₀ c₀)
      refine ⟨c₁ - a • g i₀ c₁, c₁, ?_⟩
      rw [distTwoPointState_succ, hk]
      dsimp only
      ext1
      · ext i
        dsimp only
        rw [distConsensusStep_apply, Optimization.mixAgents_const hW c₁ i,
          hg_eq i i₀]
      · rfl
  have hconst : ∀ k : ℕ, ∃ c : E, x k = fun _ ↦ c := fun k ↦ by
    obtain ⟨_, c₀, hk⟩ := hstate k
    exact ⟨c₀, by simp [x, hk]⟩
  refine ⟨hconst, fun k ↦ ?_, fun k i j ↦ ?_⟩
  · obtain ⟨c, hc⟩ := hconst k
    rw [hc, Optimization.consensusEnergy_const]
  · cases k with
    | zero => exact hαInit i j
    | succ m =>
      obtain ⟨c₁, hc₁⟩ := hconst (m + 1)
      obtain ⟨c₀, hc₀⟩ := hconst m
      simp only [α, distStepDev_apply, distGradDev_apply, hc₁, hc₀, hg_eq i i₀, hg_eq j i₀]

private lemma distTwoPointIter_neighborhood_exact {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} (hn : n ≠ 0) {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ doublyStochastic ℝ (Fin n)) {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hf : StrongConvexOn Set.univ μ (fun z ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i z))
    (hgrad : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i))
    {xStar : E} (hmin : IsMinOn (fun z ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i z) Set.univ xStar)
    {αMin αMax : ℝ} (hαMin : 0 ≤ αMin) (hαMinMax : αMin ≤ αMax)
    (hαMax : αMax ≤ bbStepUpperBound μ L) (step0 : E → E → ℝ) (αInit : Fin n → ℝ)
    (x₀ : Fin n → E) (α : ℕ → Fin n → ℝ)
    (hα_def : ∀ k i, α k i = match k with
      | 0 => αInit i
      | m + 1 => step0 (distStepDev (distTwoPointIter (fun _ ↦ step0) W g αInit x₀) m i)
          (distGradDev g (distTwoPointIter (fun _ ↦ step0) W g αInit x₀) m i))
    (hα : ∀ k i, αMin ≤ α k i ∧ α k i ≤ αMax)
    (hρ : 1 - μ * αMin + L * (αMax - αMin) < 1)
    (hce0 : Optimization.consensusEnergy x₀ = 0)
    (hαInit : ∀ i j : Fin n, αInit i = αInit j)
    (hg_eq : ∀ i j : Fin n, g i = g j) :
    let x := distTwoPointIter (fun _ ↦ step0) W g αInit x₀
    let ρ := max (1 - μ * αMin + L * (αMax - αMin)) 0
    (∀ k : ℕ, Optimization.consensusEnergy (x k) = 0) ∧
    (∀ k : ℕ, ‖Optimization.agentMean (x k) - xStar‖ ≤
      ρ ^ k * ‖Optimization.agentMean x₀ - xStar‖) ∧
    (∀ k i, ‖x k i - xStar‖ ≤ ρ ^ k * ‖Optimization.agentMean x₀ - xStar‖) := by
  intro x ρ
  obtain ⟨_, hce, hα_eq_raw⟩ :=
    distTwoPointIter_const_of_consensus hn hW step0 g αInit x₀ hce0 hαInit hg_eq
  have hα_eq : ∀ (k : ℕ) (i j : Fin n), α k i = α k j := fun k i j ↦ by
    rw [hα_def k i, hα_def k j]
    exact hα_eq_raw k i j
  have hx_seq : ∀ k, x k = Optimization.distGradSeq W g α x₀ k :=
    distTwoPointIter_eq_distGradSeq_aux _ W g αInit x₀ α fun k ↦
      distTwoPointIter_succ_eq _ W g αInit x₀ α (funext fun i ↦ hα_def 0 i)
        (fun m i ↦ hα_def (m + 1) i) k
  have hx_fun : x = Optimization.distGradSeq W g α x₀ := funext hx_seq
  have hαMax' : αMax ≤ 2 / (μ + L) := by simpa only [bbStepUpperBound_def] using hαMax
  have hmean_step : ∀ k : ℕ, ‖Optimization.agentMean (x (k + 1)) - xStar‖ ≤
      ρ * ‖Optimization.agentMean (x k) - xStar‖ + 0 := fun k ↦ by
    have hmean_α := agentMean_mem_Icc_fin hn (hα k)
    have hone := Optimization.norm_agentMean_distGradSeq_sub_le hn hW hμ hL hf hgrad hmin
      (hαMin.trans hmean_α.1) (hmean_α.2.trans hαMax') x₀
    rw [← hx_fun] at hone
    let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    have hα_const : α k = fun _ ↦ α k i₀ := funext fun i ↦ hα_eq k i i₀
    have hmean_eq : Optimization.agentMean (α k) = α k i₀ := by
      rw [hα_const, Optimization.agentMean_const hn]
    have hspread0 : ∀ i : Fin n, |α k i - Optimization.agentMean (α k)| = 0 := fun i ↦ by
      rw [hmean_eq, hα_eq k i i₀, sub_self, abs_zero]
    have hdev0 : ∀ i : Fin n, ‖Optimization.agentDev (x k) i‖ = 0 := fun i ↦
      le_antisymm
        ((Optimization.norm_agentDev_le_sqrt_consensusEnergy (x k) i).trans
          (by rw [hce k, Real.sqrt_zero]))
        (norm_nonneg _)
    simp only [hspread0, hdev0, mul_zero, zero_mul, Finset.sum_const_zero, add_zero] at hone
    have hcoeff : 1 - μ * Optimization.agentMean (α k) ≤ ρ :=
      (by nlinarith [hμ.le, hL.le, hmean_α.1, hαMinMax] :
        1 - μ * Optimization.agentMean (α k) ≤ 1 - μ * αMin + L * (αMax - αMin)).trans
        (le_max_left _ 0)
    have hmul := mul_le_mul_of_nonneg_right hcoeff
      (norm_nonneg (Optimization.agentMean (x k) - xStar))
    linarith
  have hmean_le : ∀ k : ℕ, ‖Optimization.agentMean (x k) - xStar‖ ≤
      ρ ^ k * ‖Optimization.agentMean x₀ - xStar‖ := fun k ↦ by
    have h := Optimization.geom_inhomog_recurrence_le
      (u := fun m ↦ ‖Optimization.agentMean (x m) - xStar‖)
      (le_max_right _ 0) (max_lt hρ (by norm_num)) le_rfl hmean_step k
    simpa [hx_seq 0, Optimization.distGradSeq_zero] using h
  refine ⟨hce, hmean_le, fun k i ↦ ?_⟩
  have hdev0 : ‖Optimization.agentDev (x k) i‖ = 0 := le_antisymm
    ((Optimization.norm_agentDev_le_sqrt_consensusEnergy (x k) i).trans
      (by rw [hce k, Real.sqrt_zero]))
    (norm_nonneg _)
  have htri := (dist_triangle_inequality x xStar k i).trans_eq (by rw [hdev0, zero_add])
  exact htri.trans (hmean_le k)

section NeighborhoodTheorems

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

private lemma dist_neighborhood_aux (hn : n ≠ 0) {W : Matrix (Fin n) (Fin n) ℝ} {lam μ L : ℝ}
    (hW : W ∈ doublyStochastic ℝ (Fin n))
    (hop : ∀ u : EuclideanSpace ℝ (Fin n),
      ‖(W - Optimization.centeringMatrix n).toEuclideanLin u‖ ≤ lam * ‖u‖)
    (hlam : lam < 1) (hμ : 0 < μ) (hL : 0 < L)
    {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hf : StrongConvexOn Set.univ μ (fun z ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i z))
    (hgrad : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i))
    {xStar : E} (hmin : IsMinOn (fun z ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i z) Set.univ xStar)
    {αMin αMax : ℝ} (hαMin : 0 ≤ αMin) (hαMinMax : αMin ≤ αMax)
    (hαMax : αMax ≤ bbStepUpperBound μ L)
    (x₀ : Fin n → E) (x : ℕ → Fin n → E) (α : ℕ → Fin n → ℝ)
    (hx_seq : ∀ k, x k = Optimization.distGradSeq W g α x₀ k)
    (hα : ∀ k i, αMin ≤ α k i ∧ α k i ≤ αMax)
    (hρ : 1 - μ * αMin + L * (αMax - αMin) < 1)
    {G : ℝ} (hG : 0 ≤ G) (hg : ∀ k j, ‖g j (x k j)‖ ≤ G) :
    let ρ := max (1 - μ * αMin + L * (αMax - αMin)) 0
    let δCons := √(Optimization.consensusEnergy x₀) + √n * αMax * G / (1 - lam)
    let ε := L * αMax * δCons +
      (αMax - αMin) * ((n : ℝ)⁻¹ * ∑ j : Fin n, ‖g j xStar‖)
    (0 ≤ ρ ∧ ρ < 1 ∧ 0 ≤ ε) ∧ (∀ k : ℕ, ‖Optimization.agentMean (x (k + 1)) - xStar‖ ≤
      (1 - μ * Optimization.agentMean (α k) + L * ((n : ℝ)⁻¹ * ∑ i : Fin n,
        |α k i - Optimization.agentMean (α k)|)) * ‖Optimization.agentMean (x k) - xStar‖ +
      L * ((n : ℝ)⁻¹ * ∑ i : Fin n, |α k i| * ‖Optimization.agentDev (x k) i‖) +
      (n : ℝ)⁻¹ * ∑ i : Fin n, |α k i - Optimization.agentMean (α k)| * ‖g i xStar‖) ∧
    (∀ k : ℕ, ‖Optimization.agentMean (x k) - xStar‖ ≤
      ρ ^ k * ‖Optimization.agentMean x₀ - xStar‖ + ε / (1 - ρ)) ∧
    (∀ k i, ‖x k i - xStar‖ ≤ lam ^ k * √(Optimization.consensusEnergy x₀) +
      √n * αMax * G / (1 - lam) + ρ ^ k * ‖Optimization.agentMean x₀ - xStar‖ + ε / (1 - ρ)) := by
  intro ρ δCons ε
  have hx_fun : x = Optimization.distGradSeq W g α x₀ := funext hx_seq
  have hαMax' : αMax ≤ 2 / (μ + L) := by simpa only [bbStepUpperBound_def] using hαMax
  have hg' : ∀ k j, ‖g j (Optimization.distGradSeq W g α x₀ k j)‖ ≤ G := fun k j ↦ by
    simpa only [hx_fun] using hg k j
  obtain ⟨⟨hρ0, hρ1, hε0⟩, _, hlocal, _⟩ := Optimization.distGradSeq_neighborhood_convergence
    hn hW hop hlam hμ hL hf hgrad hmin hαMin hαMinMax hαMax' hα hρ hG x₀ hg'
  have hlam0 : 0 ≤ lam := nonneg_of_opNorm_sub_centering_fin hn hop
  have h1lam : 0 < 1 - lam := sub_pos.2 hlam
  have hαMax0 : 0 ≤ αMax := hαMin.trans hαMinMax
  have hcons_le_δ : ∀ k i, ‖Optimization.agentDev (x k) i‖ ≤ δCons := fun k i ↦ by
    have hdev := Optimization.norm_agentDev_distGradSeq_le hW hop g α x₀ k i
    have hterm_le : ∀ m : ℕ,
        √(∑ j : Fin n, (α m j) ^ 2 * ‖g j (Optimization.distGradSeq W g α x₀ m j)‖ ^ 2) ≤
          √n * αMax * G := fun m ↦ by
      have hsq : ∑ j : Fin n, (α m j) ^ 2 * ‖g j (Optimization.distGradSeq W g α x₀ m j)‖ ^ 2 ≤
          (√n * αMax * G) ^ 2 := by
        calc ∑ j : Fin n, (α m j) ^ 2 * ‖g j (Optimization.distGradSeq W g α x₀ m j)‖ ^ 2
            ≤ ∑ _j : Fin n, αMax ^ 2 * G ^ 2 := Finset.sum_le_sum fun j _ ↦ mul_le_mul
                (pow_le_pow_left₀ (hαMin.trans (hα m j).1) (hα m j).2 2)
                (pow_le_pow_left₀ (norm_nonneg _) (hg' m j) 2) (sq_nonneg _) (sq_nonneg _)
          _ = (√n * αMax * G) ^ 2 := by
              simp [Finset.sum_const, nsmul_eq_mul, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
      simpa only [Real.sqrt_sq (by positivity : 0 ≤ √n * αMax * G)] using Real.sqrt_le_sqrt hsq
    have hsum_term : ∑ m ∈ Finset.range k, lam ^ (k - 1 - m) *
        √(∑ j : Fin n, (α m j) ^ 2 * ‖g j (Optimization.distGradSeq W g α x₀ m j)‖ ^ 2) ≤
        √n * αMax * G / (1 - lam) := by
      calc ∑ m ∈ Finset.range k, lam ^ (k - 1 - m) *
            √(∑ j : Fin n, (α m j) ^ 2 * ‖g j (Optimization.distGradSeq W g α x₀ m j)‖ ^ 2)
          ≤ (∑ m ∈ Finset.range k, lam ^ (k - 1 - m)) * (√n * αMax * G) := by
            rw [Finset.sum_mul]; exact Finset.sum_le_sum fun m _ ↦
              mul_le_mul_of_nonneg_left (hterm_le m) (pow_nonneg hlam0 _)
        _ ≤ (1 / (1 - lam)) * (√n * αMax * G) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [Finset.sum_range_reflect (fun r ↦ lam ^ r) k, geom_sum_eq hlam.ne k,
              show (lam ^ k - 1) / (lam - 1) = (1 - lam ^ k) / (1 - lam) by
                have := sub_ne_zero.2 hlam.ne; have := h1lam.ne'; field_simp; ring]
            exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hlam0 k)) h1lam.le
        _ = √n * αMax * G / (1 - lam) := by rw [one_div_mul_eq_div]
    have hinit : lam ^ k * √(Optimization.consensusEnergy x₀) ≤
        √(Optimization.consensusEnergy x₀) := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (pow_le_one₀ hlam0 hlam.le) (Real.sqrt_nonneg _)
    rw [hx_fun]; linarith
  have hmean_one : ∀ k : ℕ, ‖Optimization.agentMean (x (k + 1)) - xStar‖ ≤
      (1 - μ * Optimization.agentMean (α k) +
        L * ((n : ℝ)⁻¹ * ∑ i : Fin n, |α k i - Optimization.agentMean (α k)|)) *
        ‖Optimization.agentMean (x k) - xStar‖ +
      L * ((n : ℝ)⁻¹ * ∑ i : Fin n, |α k i| * ‖Optimization.agentDev (x k) i‖) +
      (n : ℝ)⁻¹ * ∑ i : Fin n, |α k i - Optimization.agentMean (α k)| * ‖g i xStar‖ := fun k ↦ by
    have hmean_α := agentMean_mem_Icc_fin hn (hα k)
    simpa only [hx_fun] using Optimization.norm_agentMean_distGradSeq_sub_le hn hW hμ hL hf
      hgrad hmin (hαMin.trans hmean_α.1) (hmean_α.2.trans hαMax') x₀
  have hmean_step : ∀ k : ℕ, ‖Optimization.agentMean (x (k + 1)) - xStar‖ ≤
      ρ * ‖Optimization.agentMean (x k) - xStar‖ + ε := fun k ↦ by
    have hmean_α := agentMean_mem_Icc_fin hn (hα k)
    have hspread : ∀ i : Fin n, |α k i - Optimization.agentMean (α k)| ≤ αMax - αMin := fun i ↦
      abs_sub_le_iff.2 ⟨by linarith [(hα k i).2, hmean_α.1], by linarith [(hα k i).1, hmean_α.2]⟩
    have hsum_sp := inv_card_mul_sum_le hn
      (fun i ↦ |α k i - Optimization.agentMean (α k)|) (αMax - αMin) hspread
    have hcoeff : 1 - μ * Optimization.agentMean (α k) +
        L * ((n : ℝ)⁻¹ * ∑ i : Fin n, |α k i - Optimization.agentMean (α k)|) ≤ ρ :=
      (by nlinarith [hμ.le, hL.le] : 1 - μ * Optimization.agentMean (α k) +
        L * ((n : ℝ)⁻¹ * ∑ i : Fin n, |α k i - Optimization.agentMean (α k)|) ≤
        1 - μ * αMin + L * (αMax - αMin)).trans (le_max_left _ 0)
    have hsum_dev := inv_card_mul_sum_le hn
      (fun i ↦ |α k i| * ‖Optimization.agentDev (x k) i‖) (αMax * δCons) fun i ↦
      mul_le_mul (abs_le.2 ⟨by linarith [hαMin, (hα k i).1], (hα k i).2⟩)
        (hcons_le_δ k i) (norm_nonneg _) hαMax0
    have hres1 : L * ((n : ℝ)⁻¹ * ∑ i : Fin n, |α k i| * ‖Optimization.agentDev (x k) i‖) ≤
        L * αMax * δCons := by linarith [mul_le_mul_of_nonneg_left hsum_dev hL.le]
    have hres2 : (n : ℝ)⁻¹ * ∑ i : Fin n, |α k i - Optimization.agentMean (α k)| * ‖g i xStar‖ ≤
        (αMax - αMin) * ((n : ℝ)⁻¹ * ∑ j : Fin n, ‖g j xStar‖) := by
      have h1 : (n : ℝ)⁻¹ * ∑ i : Fin n, |α k i - Optimization.agentMean (α k)| * ‖g i xStar‖ ≤
          (n : ℝ)⁻¹ * ∑ i : Fin n, (αMax - αMin) * ‖g i xStar‖ :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hspread i) (norm_nonneg _))
          (inv_nonneg.2 (Nat.cast_nonneg n))
      rw [← Finset.mul_sum] at h1; linarith
    have hmul_c := mul_le_mul_of_nonneg_right hcoeff
      (norm_nonneg (Optimization.agentMean (x k) - xStar))
    linarith [hmean_one k]
  have hmean_bound : ∀ k : ℕ, ‖Optimization.agentMean (x k) - xStar‖ ≤
      ρ ^ k * ‖Optimization.agentMean x₀ - xStar‖ + ε / (1 - ρ) := fun k ↦ by
    simpa only [hx_seq 0, Optimization.distGradSeq_zero] using
      Optimization.geom_inhomog_recurrence_le
        (u := fun m ↦ ‖Optimization.agentMean (x m) - xStar‖) hρ0 hρ1 hε0 hmean_step k
  exact ⟨⟨hρ0, hρ1, hε0⟩, hmean_one, hmean_bound, fun k i ↦ by simpa only [hx_fun] using hlocal k i⟩

private lemma dist_neighborhood_single_aux (hn : n ≠ 0) {W : Matrix (Fin n) (Fin n) ℝ}
    {lam : ℝ} (hW : W ∈ doublyStochastic ℝ (Fin n)) (hop : ∀ u : EuclideanSpace ℝ (Fin n),
      ‖(W - Optimization.centeringMatrix n).toEuclideanLin u‖ ≤ lam * ‖u‖)
    (hlam : lam < 1) {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hf : StrongConvexOn Set.univ μ (fun z ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i z))
    (hgrad : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i))
    {xStar : E} (hmin : IsMinOn (fun z ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i z) Set.univ xStar)
    {αMin αMax : ℝ} (hαMin : 0 ≤ αMin) (hαMinMax : αMin ≤ αMax)
    (hαMax : αMax ≤ bbStepUpperBound μ L) (step0 : E → E → ℝ) (α₀ : Fin n → ℝ)
    (x₀ : Fin n → E) (α : ℕ → Fin n → ℝ)
    (hα_def : ∀ k i, α k i = match k with
      | 0 => α₀ i
      | m + 1 => step0 (distStepDev (distTwoPointIter (fun _ ↦ step0) W g α₀ x₀) m i)
          (distGradDev g (distTwoPointIter (fun _ ↦ step0) W g α₀ x₀) m i))
    (hα : ∀ k i, αMin ≤ α k i ∧ α k i ≤ αMax)
    (hρ : 1 - μ * αMin + L * (αMax - αMin) < 1) {G : ℝ} (hG : 0 ≤ G)
    (hg : ∀ k j, ‖g j (distTwoPointIter (fun _ ↦ step0) W g α₀ x₀ k j)‖ ≤ G) :
    let x := distTwoPointIter (fun _ ↦ step0) W g α₀ x₀
    let ρ := max (1 - μ * αMin + L * (αMax - αMin)) 0
    let δCons := √(Optimization.consensusEnergy x₀) + √n * αMax * G / (1 - lam)
    let ε := L * αMax * δCons +
      (αMax - αMin) * ((n : ℝ)⁻¹ * ∑ j : Fin n, ‖g j xStar‖)
    (0 ≤ ρ ∧ ρ < 1 ∧ 0 ≤ ε) ∧ (∀ k : ℕ, ‖Optimization.agentMean (x (k + 1)) - xStar‖ ≤
      (1 - μ * Optimization.agentMean (α k) + L * ((n : ℝ)⁻¹ * ∑ i : Fin n,
        |α k i - Optimization.agentMean (α k)|)) * ‖Optimization.agentMean (x k) - xStar‖ +
      L * ((n : ℝ)⁻¹ * ∑ i : Fin n, |α k i| * ‖Optimization.agentDev (x k) i‖) +
      (n : ℝ)⁻¹ * ∑ i : Fin n, |α k i - Optimization.agentMean (α k)| * ‖g i xStar‖) ∧
    (∀ k : ℕ, ‖Optimization.agentMean (x k) - xStar‖ ≤
      ρ ^ k * ‖Optimization.agentMean x₀ - xStar‖ + ε / (1 - ρ)) ∧
    (Optimization.consensusEnergy x₀ = 0 →
      (∀ i j : Fin n, α₀ i = α₀ j) → (∀ i j : Fin n, g i = g j) →
      (∀ k : ℕ, Optimization.consensusEnergy (x k) = 0) ∧
      (∀ k : ℕ,
        ‖Optimization.agentMean (x k) - xStar‖ ≤ ρ ^ k * ‖Optimization.agentMean x₀ - xStar‖) ∧
      (∀ k i, ‖x k i - xStar‖ ≤ ρ ^ k * ‖Optimization.agentMean x₀ - xStar‖)) := by
  have hx_seq : ∀ k, distTwoPointIter (fun _ ↦ step0) W g α₀ x₀ k =
      Optimization.distGradSeq W g α x₀ k :=
    distTwoPointIter_eq_distGradSeq_aux _ W g α₀ x₀ α fun k ↦
      distTwoPointIter_succ_eq _ W g α₀ x₀ α (funext fun i ↦ hα_def 0 i)
        (fun m i ↦ hα_def (m + 1) i) k
  obtain ⟨h1, h2, h3, _⟩ := dist_neighborhood_aux hn hW hop hlam hμ hL hf hgrad hmin
    hαMin hαMinMax hαMax x₀ (distTwoPointIter (fun _ ↦ step0) W g α₀ x₀) α hx_seq hα hρ hG hg
  exact ⟨h1, h2, h3, fun hce0 hα0 hg_eq ↦ distTwoPointIter_neighborhood_exact hn hW hμ hL hf hgrad
    hmin hαMin hαMinMax hαMax step0 α₀ x₀ α hα_def hα hρ hce0 hα0 hg_eq⟩

/-- Repaired average-iterate contraction and Q-linear neighborhood convergence for distributed
BB1 (`distBB1Iter` and `distBBStep1`), collapsing to exact consensus and exact Q-linear convergence
under consensus initialization, uniform initial step size, and identical local gradients. -/
theorem lemma_bounds_neighborhood1_repaired (hn : n ≠ 0) {W : Matrix (Fin n) (Fin n) ℝ}
    {lam : ℝ} (hW : W ∈ doublyStochastic ℝ (Fin n))
    (hop : ∀ u : EuclideanSpace ℝ (Fin n),
      ‖(W - Optimization.centeringMatrix n).toEuclideanLin u‖ ≤ lam * ‖u‖)
    (hlam : lam < 1) {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hf : StrongConvexOn Set.univ μ (fun z ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i z))
    (hgrad : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i))
    {xStar : E} (hmin : IsMinOn (fun z ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i z) Set.univ xStar)
    (α₀ : Fin n → ℝ) {αMin αMax : ℝ} (hαMin : 0 ≤ αMin) (hαMinMax : αMin ≤ αMax)
    (hαMax : αMax ≤ bbStepUpperBound μ L) (x₀ : Fin n → E)
    (hα : ∀ k i, αMin ≤ distBBStep1 g α₀ (distBB1Iter W g α₀ x₀) k i ∧
      distBBStep1 g α₀ (distBB1Iter W g α₀ x₀) k i ≤ αMax)
    (hρ : 1 - μ * αMin + L * (αMax - αMin) < 1) {G : ℝ} (hG : 0 ≤ G)
    (hg : ∀ k j, ‖g j (distBB1Iter W g α₀ x₀ k j)‖ ≤ G) :
    let x := distBB1Iter W g α₀ x₀
    let α := distBBStep1 g α₀ x
    let ρ := max (1 - μ * αMin + L * (αMax - αMin)) 0
    let δCons := √(Optimization.consensusEnergy x₀) + √n * αMax * G / (1 - lam)
    let ε := L * αMax * δCons + (αMax - αMin) * ((n : ℝ)⁻¹ * ∑ j : Fin n, ‖g j xStar‖)
    (0 ≤ ρ ∧ ρ < 1 ∧ 0 ≤ ε) ∧ (∀ k : ℕ, ‖Optimization.agentMean (x (k + 1)) - xStar‖ ≤
      (1 - μ * Optimization.agentMean (α k) +
        L * ((n : ℝ)⁻¹ * ∑ i : Fin n, |α k i - Optimization.agentMean (α k)|)) *
        ‖Optimization.agentMean (x k) - xStar‖ +
      L * ((n : ℝ)⁻¹ * ∑ i : Fin n, |α k i| * ‖Optimization.agentDev (x k) i‖) +
      (n : ℝ)⁻¹ * ∑ i : Fin n, |α k i - Optimization.agentMean (α k)| * ‖g i xStar‖) ∧
    (∀ k : ℕ, ‖Optimization.agentMean (x k) - xStar‖ ≤
      ρ ^ k * ‖Optimization.agentMean x₀ - xStar‖ + ε / (1 - ρ)) ∧
    (Optimization.consensusEnergy x₀ = 0 → (∀ i j : Fin n, α₀ i = α₀ j) →
      (∀ i j : Fin n, g i = g j) →
      (∀ k : ℕ, Optimization.consensusEnergy (x k) = 0) ∧
      (∀ k : ℕ, ‖Optimization.agentMean (x k) - xStar‖ ≤
        ρ ^ k * ‖Optimization.agentMean x₀ - xStar‖) ∧
      (∀ k i, ‖x k i - xStar‖ ≤ ρ ^ k * ‖Optimization.agentMean x₀ - xStar‖)) :=
  dist_neighborhood_single_aux hn hW hop hlam hμ hL hf hgrad hmin hαMin hαMinMax hαMax
    Optimization.bbStepLong α₀ x₀ (distBBStep1 g α₀ (distBB1Iter W g α₀ x₀))
    (fun k i ↦ by cases k <;> rfl) hα hρ hG hg

/-- Repaired average-iterate contraction and Q-linear neighborhood convergence for distributed
BB2 (`distBB2Iter` and `distBBStep2`), collapsing to exact consensus and exact Q-linear convergence
under consensus initialization, uniform initial step size, and identical local gradients. -/
theorem lemma_bounds_neighborhood2_repaired (hn : n ≠ 0) {W : Matrix (Fin n) (Fin n) ℝ}
    {lam : ℝ} (hW : W ∈ doublyStochastic ℝ (Fin n))
    (hop : ∀ u : EuclideanSpace ℝ (Fin n),
      ‖(W - Optimization.centeringMatrix n).toEuclideanLin u‖ ≤ lam * ‖u‖)
    (hlam : lam < 1) {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hf : StrongConvexOn Set.univ μ (fun z ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i z))
    (hgrad : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i))
    {xStar : E} (hmin : IsMinOn (fun z ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i z) Set.univ xStar)
    (α₀ : Fin n → ℝ) {αMin αMax : ℝ} (hαMin : 0 ≤ αMin) (hαMinMax : αMin ≤ αMax)
    (hαMax : αMax ≤ bbStepUpperBound μ L) (x₀ : Fin n → E)
    (hα : ∀ k i, αMin ≤ distBBStep2 g α₀ (distBB2Iter W g α₀ x₀) k i ∧
      distBBStep2 g α₀ (distBB2Iter W g α₀ x₀) k i ≤ αMax)
    (hρ : 1 - μ * αMin + L * (αMax - αMin) < 1) {G : ℝ} (hG : 0 ≤ G)
    (hg : ∀ k j, ‖g j (distBB2Iter W g α₀ x₀ k j)‖ ≤ G) :
    let x := distBB2Iter W g α₀ x₀
    let α := distBBStep2 g α₀ x
    let ρ := max (1 - μ * αMin + L * (αMax - αMin)) 0
    let δCons := √(Optimization.consensusEnergy x₀) + √n * αMax * G / (1 - lam)
    let ε := L * αMax * δCons + (αMax - αMin) * ((n : ℝ)⁻¹ * ∑ j : Fin n, ‖g j xStar‖)
    (0 ≤ ρ ∧ ρ < 1 ∧ 0 ≤ ε) ∧ (∀ k : ℕ, ‖Optimization.agentMean (x (k + 1)) - xStar‖ ≤
      (1 - μ * Optimization.agentMean (α k) +
        L * ((n : ℝ)⁻¹ * ∑ i : Fin n, |α k i - Optimization.agentMean (α k)|)) *
        ‖Optimization.agentMean (x k) - xStar‖ + L * ((n : ℝ)⁻¹ * ∑ i : Fin n,
          |α k i| * ‖Optimization.agentDev (x k) i‖) +
      (n : ℝ)⁻¹ * ∑ i : Fin n, |α k i - Optimization.agentMean (α k)| * ‖g i xStar‖) ∧
    (∀ k : ℕ, ‖Optimization.agentMean (x k) - xStar‖ ≤
      ρ ^ k * ‖Optimization.agentMean x₀ - xStar‖ + ε / (1 - ρ)) ∧
    (Optimization.consensusEnergy x₀ = 0 → (∀ i j : Fin n, α₀ i = α₀ j) →
      (∀ i j : Fin n, g i = g j) →
      (∀ k : ℕ, Optimization.consensusEnergy (x k) = 0) ∧
      (∀ k : ℕ, ‖Optimization.agentMean (x k) - xStar‖ ≤
        ρ ^ k * ‖Optimization.agentMean x₀ - xStar‖) ∧
      (∀ k i, ‖x k i - xStar‖ ≤ ρ ^ k * ‖Optimization.agentMean x₀ - xStar‖)) :=
  dist_neighborhood_single_aux hn hW hop hlam hμ hL hf hgrad hmin hαMin hαMinMax hαMax
    Optimization.bbStepShort α₀ x₀ (distBBStep2 g α₀ (distBB2Iter W g α₀ x₀))
    (fun k i ↦ by cases k <;> rfl) hα hρ hG hg

/-- Repaired main distributed Barzilai–Borwein convergence theorem: establishes local and
average Q-linear neighborhood convergence for both `distBB1Iter` and `distBB2Iter`, collapsing to
exact consensus and exact Q-linear convergence under consensus initialization, uniform initial step
size, and identical local gradients. -/
theorem theorem_main_result_repaired (hn : n ≠ 0) {W : Matrix (Fin n) (Fin n) ℝ} {lam : ℝ}
    (hW : W ∈ doublyStochastic ℝ (Fin n))
    (hop : ∀ u : EuclideanSpace ℝ (Fin n),
      ‖(W - Optimization.centeringMatrix n).toEuclideanLin u‖ ≤ lam * ‖u‖)
    (hlam : lam < 1) {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hf : StrongConvexOn Set.univ μ (fun z ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i z))
    (hgrad : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i))
    {xStar : E} (hmin : IsMinOn (fun z ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i z) Set.univ xStar)
    (α₀ : Fin n → ℝ) {αMin αMax : ℝ} (hαMin : 0 ≤ αMin) (hαMinMax : αMin ≤ αMax)
    (hαMax : αMax ≤ bbStepUpperBound μ L) (x₀ : Fin n → E)
    (hα1 : ∀ k i, αMin ≤ distBBStep1 g α₀ (distBB1Iter W g α₀ x₀) k i ∧
      distBBStep1 g α₀ (distBB1Iter W g α₀ x₀) k i ≤ αMax)
    (hα2 : ∀ k i, αMin ≤ distBBStep2 g α₀ (distBB2Iter W g α₀ x₀) k i ∧
      distBBStep2 g α₀ (distBB2Iter W g α₀ x₀) k i ≤ αMax)
    (hρ : 1 - μ * αMin + L * (αMax - αMin) < 1) {G : ℝ} (hG : 0 ≤ G)
    (hg1 : ∀ k j, ‖g j (distBB1Iter W g α₀ x₀ k j)‖ ≤ G)
    (hg2 : ∀ k j, ‖g j (distBB2Iter W g α₀ x₀ k j)‖ ≤ G) :
    let x₁ := distBB1Iter W g α₀ x₀
    let x₂ := distBB2Iter W g α₀ x₀
    let ρ := max (1 - μ * αMin + L * (αMax - αMin)) 0
    let δCons := √(Optimization.consensusEnergy x₀) + √n * αMax * G / (1 - lam)
    let ε := L * αMax * δCons + (αMax - αMin) * ((n : ℝ)⁻¹ * ∑ j : Fin n, ‖g j xStar‖)
    (0 ≤ ρ ∧ ρ < 1 ∧ 0 ≤ ε) ∧
    (∀ k : ℕ, ‖Optimization.agentMean (x₁ k) - xStar‖ ≤
      ρ ^ k * ‖Optimization.agentMean x₀ - xStar‖ + ε / (1 - ρ)) ∧
    (∀ k i, ‖x₁ k i - xStar‖ ≤ lam ^ k * √(Optimization.consensusEnergy x₀) +
      √n * αMax * G / (1 - lam) + ρ ^ k * ‖Optimization.agentMean x₀ - xStar‖ + ε / (1 - ρ)) ∧
    (∀ k : ℕ, ‖Optimization.agentMean (x₂ k) - xStar‖ ≤
      ρ ^ k * ‖Optimization.agentMean x₀ - xStar‖ + ε / (1 - ρ)) ∧
    (∀ k i, ‖x₂ k i - xStar‖ ≤ lam ^ k * √(Optimization.consensusEnergy x₀) +
      √n * αMax * G / (1 - lam) + ρ ^ k * ‖Optimization.agentMean x₀ - xStar‖ + ε / (1 - ρ)) ∧
    (Optimization.consensusEnergy x₀ = 0 → (∀ i j : Fin n, α₀ i = α₀ j) →
      (∀ i j : Fin n, g i = g j) →
      (∀ k : ℕ, Optimization.consensusEnergy (x₁ k) = 0 ∧
        Optimization.consensusEnergy (x₂ k) = 0) ∧
      (∀ k i, ‖x₁ k i - xStar‖ ≤ ρ ^ k * ‖Optimization.agentMean x₀ - xStar‖) ∧
      (∀ k i, ‖x₂ k i - xStar‖ ≤ ρ ^ k * ‖Optimization.agentMean x₀ - xStar‖)) := by
  obtain ⟨h1c, _, h1m, h1l⟩ := dist_neighborhood_aux hn hW hop hlam hμ hL hf hgrad hmin
    hαMin hαMinMax hαMax x₀ (distBB1Iter W g α₀ x₀) (distBBStep1 g α₀ (distBB1Iter W g α₀ x₀))
    (distBB1Iter_eq_distGradSeq W g α₀ x₀) hα1 hρ hG hg1
  obtain ⟨_, _, h2m, h2l⟩ := dist_neighborhood_aux hn hW hop hlam hμ hL hf hgrad hmin
    hαMin hαMinMax hαMax x₀ (distBB2Iter W g α₀ x₀) (distBBStep2 g α₀ (distBB2Iter W g α₀ x₀))
    (distBB2Iter_eq_distGradSeq W g α₀ x₀) hα2 hρ hG hg2
  refine ⟨h1c, h1m, h1l, h2m, h2l, fun hce0 hα0 hg_eq ↦ ?_⟩
  obtain ⟨h1ce, _, h1x⟩ := distTwoPointIter_neighborhood_exact hn hW hμ hL hf hgrad hmin
    hαMin hαMinMax hαMax Optimization.bbStepLong α₀ x₀
    (distBBStep1 g α₀ (distBB1Iter W g α₀ x₀)) (fun k i ↦ by cases k <;> rfl)
    hα1 hρ hce0 hα0 hg_eq
  obtain ⟨h2ce, _, h2x⟩ := distTwoPointIter_neighborhood_exact hn hW hμ hL hf hgrad hmin
    hαMin hαMinMax hαMax Optimization.bbStepShort α₀ x₀
    (distBBStep2 g α₀ (distBB2Iter W g α₀ x₀)) (fun k i ↦ by cases k <;> rfl)
    hα2 hρ hce0 hα0 hg_eq
  exact ⟨fun k ↦ ⟨h1ce k, h2ce k⟩, h1x, h2x⟩

/-- Safeguarded distributed Barzilai–Borwein convergence corollary via
`Optimization.distBBStep`, collapsing to exact consensus and exact Q-linear convergence under
consensus initialization, uniform initial step size, and identical local gradients. -/
theorem corollary_main_result_safeguarded_bb (hn : n ≠ 0) {W : Matrix (Fin n) (Fin n) ℝ}
    {lam : ℝ} (hW : W ∈ doublyStochastic ℝ (Fin n))
    (hop : ∀ u : EuclideanSpace ℝ (Fin n),
      ‖(W - Optimization.centeringMatrix n).toEuclideanLin u‖ ≤ lam * ‖u‖)
    (hlam : lam < 1) {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hf : StrongConvexOn Set.univ μ (fun z ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i z))
    (hgrad : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i))
    {xStar : E} (hmin : IsMinOn (fun z ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i z) Set.univ xStar)
    (α₀ : Fin n → ℝ) {αMin αMax : ℝ} (hαMin : 0 ≤ αMin) (hαMinMax : αMin ≤ αMax)
    (hαMax : αMax ≤ bbStepUpperBound μ L) (x₀ : Fin n → E)
    (hρ : 1 - μ * αMin + L * (αMax - αMin) < 1) {G : ℝ} (hG : 0 ≤ G)
    (hg1 : ∀ k j, ‖g j (distSafeguardedBB1Iter W (fun _ ↦ αMin) (fun _ ↦ αMax) g α₀ x₀ k j)‖ ≤
      G)
    (hg2 : ∀ k j, ‖g j (distSafeguardedBB2Iter W (fun _ ↦ αMin) (fun _ ↦ αMax) g α₀ x₀ k j)‖ ≤
      G) :
    let x₁ := distSafeguardedBB1Iter W (fun _ ↦ αMin) (fun _ ↦ αMax) g α₀ x₀
    let x₂ := distSafeguardedBB2Iter W (fun _ ↦ αMin) (fun _ ↦ αMax) g α₀ x₀
    let ρ := max (1 - μ * αMin + L * (αMax - αMin)) 0
    let δCons := √(Optimization.consensusEnergy x₀) + √n * αMax * G / (1 - lam)
    let ε := L * αMax * δCons + (αMax - αMin) * ((n : ℝ)⁻¹ * ∑ j : Fin n, ‖g j xStar‖)
    (0 ≤ ρ ∧ ρ < 1 ∧ 0 ≤ ε) ∧
    (∀ k : ℕ, ‖Optimization.agentMean (x₁ k) - xStar‖ ≤
      ρ ^ k * ‖Optimization.agentMean x₀ - xStar‖ + ε / (1 - ρ)) ∧
    (∀ k i, ‖x₁ k i - xStar‖ ≤ lam ^ k * √(Optimization.consensusEnergy x₀) +
      √n * αMax * G / (1 - lam) + ρ ^ k * ‖Optimization.agentMean x₀ - xStar‖ + ε / (1 - ρ)) ∧
    (∀ k : ℕ, ‖Optimization.agentMean (x₂ k) - xStar‖ ≤
      ρ ^ k * ‖Optimization.agentMean x₀ - xStar‖ + ε / (1 - ρ)) ∧
    (∀ k i, ‖x₂ k i - xStar‖ ≤ lam ^ k * √(Optimization.consensusEnergy x₀) +
      √n * αMax * G / (1 - lam) + ρ ^ k * ‖Optimization.agentMean x₀ - xStar‖ + ε / (1 - ρ)) ∧
    (Optimization.consensusEnergy x₀ = 0 → (∀ i j : Fin n, α₀ i = α₀ j) →
      (∀ i j : Fin n, g i = g j) →
      (∀ k : ℕ, Optimization.consensusEnergy (x₁ k) = 0 ∧
        Optimization.consensusEnergy (x₂ k) = 0) ∧
      (∀ k i, ‖x₁ k i - xStar‖ ≤ ρ ^ k * ‖Optimization.agentMean x₀ - xStar‖) ∧
      (∀ k i, ‖x₂ k i - xStar‖ ≤ ρ ^ k * ‖Optimization.agentMean x₀ - xStar‖)) := by
  have hα1 := fun k i ↦ distSafeguardedBBStep1_mem_Icc (fun _ ↦ hαMinMax) g α₀
    (distSafeguardedBB1Iter W (fun _ ↦ αMin) (fun _ ↦ αMax) g α₀ x₀) k i
  have hα2 := fun k i ↦ distSafeguardedBBStep2_mem_Icc (fun _ ↦ hαMinMax) g α₀
    (distSafeguardedBB2Iter W (fun _ ↦ αMin) (fun _ ↦ αMax) g α₀ x₀) k i
  obtain ⟨h1c, _, h1m, h1l⟩ := dist_neighborhood_aux hn hW hop hlam hμ hL hf hgrad hmin
    hαMin hαMinMax hαMax x₀
    (distSafeguardedBB1Iter W (fun _ ↦ αMin) (fun _ ↦ αMax) g α₀ x₀)
    (distSafeguardedBBStep1 (fun _ ↦ αMin) (fun _ ↦ αMax) g α₀
      (distSafeguardedBB1Iter W (fun _ ↦ αMin) (fun _ ↦ αMax) g α₀ x₀))
    (distSafeguardedBB1Iter_eq_distGradSeq W (fun _ ↦ αMin) (fun _ ↦ αMax) g α₀ x₀)
    hα1 hρ hG hg1
  obtain ⟨_, _, h2m, h2l⟩ := dist_neighborhood_aux hn hW hop hlam hμ hL hf hgrad hmin
    hαMin hαMinMax hαMax x₀
    (distSafeguardedBB2Iter W (fun _ ↦ αMin) (fun _ ↦ αMax) g α₀ x₀)
    (distSafeguardedBBStep2 (fun _ ↦ αMin) (fun _ ↦ αMax) g α₀
      (distSafeguardedBB2Iter W (fun _ ↦ αMin) (fun _ ↦ αMax) g α₀ x₀))
    (distSafeguardedBB2Iter_eq_distGradSeq W (fun _ ↦ αMin) (fun _ ↦ αMax) g α₀ x₀)
    hα2 hρ hG hg2
  refine ⟨h1c, h1m, h1l, h2m, h2l, fun hce0 hα0 hg_eq ↦ ?_⟩
  have hαInit : ∀ i j : Fin n,
      min αMax (max αMin (α₀ i)) = min αMax (max αMin (α₀ j)) := fun i j ↦ by
    rw [hα0 i j]
  obtain ⟨h1ce, _, h1x⟩ := distTwoPointIter_neighborhood_exact hn hW hμ hL hf hgrad hmin
    hαMin hαMinMax hαMax (Optimization.distBBStep αMin αMax)
    (fun i ↦ min αMax (max αMin (α₀ i))) x₀
    (distSafeguardedBBStep1 (fun _ ↦ αMin) (fun _ ↦ αMax) g α₀
      (distSafeguardedBB1Iter W (fun _ ↦ αMin) (fun _ ↦ αMax) g α₀ x₀))
    (fun k i ↦ by cases k <;> rfl) hα1 hρ hce0 hαInit hg_eq
  obtain ⟨h2ce, _, h2x⟩ := distTwoPointIter_neighborhood_exact hn hW hμ hL hf hgrad hmin
    hαMin hαMinMax hαMax
    (fun s y ↦ Optimization.distBBStep αMin αMax (Optimization.bbStepShort s y • y) y)
    (fun i ↦ min αMax (max αMin (α₀ i))) x₀
    (distSafeguardedBBStep2 (fun _ ↦ αMin) (fun _ ↦ αMax) g α₀
      (distSafeguardedBB2Iter W (fun _ ↦ αMin) (fun _ ↦ αMax) g α₀ x₀))
    (fun k i ↦ by cases k <;> rfl) hα2 hρ hce0 hαInit hg_eq
  exact ⟨fun k ↦ ⟨h1ce k, h2ce k⟩, h1x, h2x⟩

end NeighborhoodTheorems

end DistributedConvergence

/-! ### 3. Section 6: Distributed Isotropic Superlinear Termination -/

section DistributedSuperlinear

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

private lemma dist_twoPointIter_isotropic_aux (hn : n ≠ 0) {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ doublyStochastic ℝ (Fin n)) {μ α₀ : ℝ} (hμ : 0 < μ) (hα₀ : α₀ ≠ 0)
    {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hf : ∀ i : Fin n, StrongConvexOn Set.univ μ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad μ (f i) (g i))
    {xStar : E} (hmin : ∀ i : Fin n, IsMinOn (f i) Set.univ xStar)
    (step : E → E → ℝ) (hstep_iso : ∀ s : E, s ≠ 0 → step s (μ • s) = 1 / μ) (z₀ : E) :
    let x := distTwoPointIter (fun _ ↦ step) W g (fun _ ↦ α₀) (fun _ ↦ z₀)
    (∀ k : ℕ, ∃ c : E, x k = fun _ ↦ c) ∧
    (∀ k : ℕ, Optimization.consensusEnergy (x k) = 0) ∧
    (∀ (k : ℕ) (i : Fin n), Optimization.agentDev (x k) i = 0) ∧
    (∀ k : ℕ, 2 ≤ k → ∀ i : Fin n, x k i = xStar) := by
  intro x
  have hg : ∀ (i : Fin n) (z : E), g i z = μ • (z - xStar) := fun i z ↦
    Optimization.grad_eq_smul_sub_of_strongConvex_eq_smooth (hf i) (hsmooth i) (hmin i) z
  have hstep_const : ∀ (β : ℝ) (c : E), distConsensusStep W g (fun _ ↦ β) (fun _ ↦ c) =
      fun _ ↦ c - β • (μ • (c - xStar)) := fun β c ↦ by
    ext i; rw [distConsensusStep_apply, Optimization.mixAgents_const hW c, hg i c]
  have hstep_at_star : ∀ (α : Fin n → ℝ),
      distConsensusStep W g α (fun _ ↦ xStar) = fun _ ↦ xStar := fun α ↦ by
    ext i; rw [distConsensusStep_apply, Optimization.mixAgents_const hW xStar, hg i xStar,
      sub_self, smul_zero, smul_zero, sub_zero]
  set z₁ : E := z₀ - α₀ • (μ • (z₀ - xStar))
  have hstate : ∀ k : ℕ,
      (k = 0 ∧ distTwoPointState (fun _ ↦ step) W g (fun _ ↦ α₀) (fun _ ↦ z₀) k =
        (fun _ ↦ z₁, fun _ ↦ z₀)) ∨
      (k = 1 ∧ distTwoPointState (fun _ ↦ step) W g (fun _ ↦ α₀) (fun _ ↦ z₀) k =
        (fun _ ↦ xStar, fun _ ↦ z₁)) ∨
      (2 ≤ k ∧ distTwoPointState (fun _ ↦ step) W g (fun _ ↦ α₀) (fun _ ↦ z₀) k =
        (fun _ ↦ xStar, fun _ ↦ xStar)) := by
    intro k; induction k with
    | zero => left; refine ⟨rfl, ?_⟩; simp [distTwoPointState, hstep_const, z₁]
    | succ k ih =>
      rcases ih with ⟨rfl, hk0⟩ | ⟨rfl, hk1⟩ | ⟨hk2, hkk⟩
      · right; left; refine ⟨rfl, ?_⟩
        change (let p := distTwoPointState (fun _ ↦ step) W g (fun _ ↦ α₀) (fun _ ↦ z₀) 0
          let α : Fin n → ℝ := fun i ↦ step (p.1 i - p.2 i) (g i (p.1 i) - g i (p.2 i))
          (distConsensusStep W g α p.1, p.1)) = (fun _ ↦ xStar, fun _ ↦ z₁)
        rw [hk0]; dsimp only
        by_cases hz : z₀ = xStar
        · rw [show z₁ = xStar by simp [z₁, hz], hstep_at_star]
        · have hne10 : z₁ - z₀ ≠ 0 := by
            rw [show z₁ - z₀ = -(α₀ * μ) • (z₀ - xStar) by
              simp only [z₁]; rw [smul_smul, neg_smul]; abel]
            exact smul_ne_zero (neg_ne_zero.2 (mul_ne_zero hα₀ hμ.ne')) (sub_ne_zero.2 hz)
          have hα_eq : (fun i : Fin n ↦ step (z₁ - z₀) (g i z₁ - g i z₀)) = fun _ ↦ 1 / μ := by
            ext i; rw [hg i z₁, hg i z₀, ← smul_sub,
              show (z₁ - xStar) - (z₀ - xStar) = z₁ - z₀ by abel]
            exact hstep_iso (z₁ - z₀) hne10
          rw [hα_eq, hstep_const, smul_smul, one_div_mul_cancel hμ.ne', one_smul, sub_sub_cancel]
      · right; right; refine ⟨by omega, ?_⟩
        change (let p := distTwoPointState (fun _ ↦ step) W g (fun _ ↦ α₀) (fun _ ↦ z₀) 1
          let α : Fin n → ℝ := fun i ↦ step (p.1 i - p.2 i) (g i (p.1 i) - g i (p.2 i))
          (distConsensusStep W g α p.1, p.1)) = (fun _ ↦ xStar, fun _ ↦ xStar)
        rw [hk1]; dsimp only; rw [hstep_at_star]
      · right; right; refine ⟨by omega, ?_⟩
        change (let p := distTwoPointState (fun _ ↦ step) W g (fun _ ↦ α₀) (fun _ ↦ z₀) k
          let α : Fin n → ℝ := fun i ↦ step (p.1 i - p.2 i) (g i (p.1 i) - g i (p.2 i))
          (distConsensusStep W g α p.1, p.1)) = (fun _ ↦ xStar, fun _ ↦ xStar)
        rw [hkk]; dsimp only; rw [hstep_at_star]
  have hconst : ∀ k : ℕ, ∃ c : E, x k = fun _ ↦ c := fun k ↦ by
    rcases hstate k with ⟨_, hk⟩ | ⟨_, hk⟩ | ⟨_, hk⟩
    · exact ⟨z₀, by simp [x, hk]⟩
    · exact ⟨z₁, by simp [x, hk]⟩
    · exact ⟨xStar, by simp [x, hk]⟩
  refine ⟨hconst, fun k ↦ ?_, fun k i ↦ ?_, fun k hk i ↦ ?_⟩
  · obtain ⟨c, hc⟩ := hconst k; rw [hc, Optimization.consensusEnergy_const]
  · obtain ⟨c, hc⟩ := hconst k; rw [hc, Optimization.agentDev_const hn]
  · rcases hstate k with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, hk2⟩
    · omega
    · omega
    · simp [x, hk2]

/-- Repaired distributed isotropic superlinear termination: on `μ`-strongly convex, `μ`-smooth
local objectives with a shared minimizer `xStar`, consensus initialization `x₀ = fun _ ↦ z₀` and
uniform nonzero `α₀` preserve exact consensus and hit `xStar` for all `k ≥ 2`. -/
theorem corollary_superlinear_distributed_repaired (hn : n ≠ 0) {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ doublyStochastic ℝ (Fin n)) {μ α₀ : ℝ} (hμ : 0 < μ) (hα₀ : α₀ ≠ 0)
    {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hf : ∀ i : Fin n, StrongConvexOn Set.univ μ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad μ (f i) (g i))
    {xStar : E} (hmin : ∀ i : Fin n, IsMinOn (f i) Set.univ xStar) (z₀ : E) :
    let x₁ := distBB1Iter W g (fun _ ↦ α₀) (fun _ ↦ z₀)
    let x₂ := distBB2Iter W g (fun _ ↦ α₀) (fun _ ↦ z₀)
    ((∀ k : ℕ, ∃ c : E, x₁ k = fun _ ↦ c) ∧
      (∀ k : ℕ, Optimization.consensusEnergy (x₁ k) = 0) ∧
      (∀ (k : ℕ) (i : Fin n), Optimization.agentDev (x₁ k) i = 0) ∧
      (∀ k : ℕ, 2 ≤ k → ∀ i : Fin n, x₁ k i = xStar)) ∧
    ((∀ k : ℕ, ∃ c : E, x₂ k = fun _ ↦ c) ∧
      (∀ k : ℕ, Optimization.consensusEnergy (x₂ k) = 0) ∧
      (∀ (k : ℕ) (i : Fin n), Optimization.agentDev (x₂ k) i = 0) ∧
      (∀ k : ℕ, 2 ≤ k → ∀ i : Fin n, x₂ k i = xStar)) := by
  refine ⟨dist_twoPointIter_isotropic_aux hn hW hμ hα₀ hf hsmooth hmin Optimization.bbStepLong
    (fun s hs ↦ ?_) z₀,
    dist_twoPointIter_isotropic_aux hn hW hμ hα₀ hf hsmooth hmin Optimization.bbStepShort
    (fun s hs ↦ ?_) z₀⟩
  · rw [Optimization.bbStepLong_def, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [norm_ne_zero_iff.2 hs, hμ.ne']
  · rw [Optimization.bbStepShort_def, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, real_inner_self_eq_norm_sq]
    field_simp [norm_ne_zero_iff.2 hs, hμ.ne']

/-- Distributed isotropic quadratic example `f_i(x) = (1 / 2) * ‖x‖ ^ 2` (`g_i = id`,
`μ = L = 1`, `xStar = 0`): consensus initialization `x₀ = fun _ ↦ z₀` and uniform nonzero `α₀`
preserve exact consensus and hit `0` for all `k ≥ 2`. -/
theorem example_superlinear_distributed_quadratic (hn : n ≠ 0) {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ doublyStochastic ℝ (Fin n)) {α₀ : ℝ} (hα₀ : α₀ ≠ 0) (z₀ : E) :
    let f : Fin n → E → ℝ := fun _ x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let g : Fin n → E → E := fun _ ↦ id
    let x₁ := distBB1Iter W g (fun _ ↦ α₀) (fun _ ↦ z₀)
    let x₂ := distBB2Iter W g (fun _ ↦ α₀) (fun _ ↦ z₀)
    (∀ i : Fin n, ContDiff ℝ 2 (f i) ∧ StrongConvexOn Set.univ 1 (f i) ∧
      TauCeti.HasLipschitzGrad 1 (f i) (g i) ∧ IsMinOn (f i) Set.univ 0) ∧
    ((∀ k : ℕ, ∃ c : E, x₁ k = fun _ ↦ c) ∧
      (∀ k : ℕ, Optimization.consensusEnergy (x₁ k) = 0) ∧
      (∀ (k : ℕ) (i : Fin n), Optimization.agentDev (x₁ k) i = 0) ∧
      (∀ k : ℕ, 2 ≤ k → ∀ i : Fin n, x₁ k i = 0)) ∧
    ((∀ k : ℕ, ∃ c : E, x₂ k = fun _ ↦ c) ∧
      (∀ k : ℕ, Optimization.consensusEnergy (x₂ k) = 0) ∧
      (∀ (k : ℕ) (i : Fin n), Optimization.agentDev (x₂ k) i = 0) ∧
      (∀ k : ℕ, 2 ≤ k → ∀ i : Fin n, x₂ k i = 0)) := by
  obtain ⟨hC2, hsc, hlg, hmin, _⟩ := example_superlinear_quadratic hα₀ z₀
  obtain ⟨h1, h2⟩ := corollary_superlinear_distributed_repaired hn hW zero_lt_one hα₀
    (fun _ ↦ hsc) (fun _ ↦ hlg) (fun _ ↦ hmin) z₀
  exact ⟨fun _ ↦ ⟨hC2, hsc, hlg, hmin⟩, h1, h2⟩

end DistributedSuperlinear

end Papers.arxiv_2206_09285

end

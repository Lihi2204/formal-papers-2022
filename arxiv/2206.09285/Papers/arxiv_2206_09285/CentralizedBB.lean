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
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import PaperLib.Optimization.FirstOrder.HeavyBall
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Positivity

/-!
# Centralized Barzilai–Borwein Quasi-Newton Method (arXiv:2206.09285v1, Sections 2–3 & 6)

Formalization under standard Lean axioms of the centralized Barzilai–Borwein (BB1 and BB2)
quasi-Newton optimization algorithms, standing assumptions, Q-linear convergence theory, and
repaired isotropic superlinear (two-step exact) convergence from Sections 2, 3, and 6 of
Emiola (2022), `arXiv:2206.09285v1`.

1. **Centralized Problem Formulation & BB Definitions**:
   Iterate displacements `centralizedStepDev`, gradient differences `centralizedGradDev`, long
   and short Barzilai–Borwein step sizes `centralizedBBStep1` and `centralizedBBStep2`, iterate
   sequences `centralizedBB1Iter` and `centralizedBB2Iter`, Nesterov step-size upper bound
   `bbStepUpperBound` (`c₁ = 2 / (μ + L)`), and Nesterov curvature coefficient
   `nesterovCurvatureCoeff` (`c₂ = 2 * μ * L / (μ + L)`).
2. **Standing Assumptions**:
   `BoundedDecisionSet`, `BoundedIterates`, `BoundedGradients`, and `StrictSecantCurvature`,
   together with metric boundedness equivalence and strong-convexity secant positivity
   `strictSecantCurvature_of_strongConvex`.
3. **Centralized Convergence & Isotropic Superlinear Termination**:
   Stepwise contraction (`lemma_centralized_bb1_step_contraction`,
   `lemma_centralized_bb2_step_contraction`), global Q-linear convergence, iterate/gradient
   boundedness, and limit convergence (`lemma_centralized_bb1`, `lemma_centralized_bb2`),
   repaired isotropic two-step termination (`corollary_superlinear_centralized_repaired`),
   isotropic quadratic instantiation (`example_superlinear_quadratic`), and anisotropic
   `EuclideanSpace ℝ (Fin 2)` non-vacuity witnesses (`centralized_bb_nonvacuity_witness`,
   `centralized_bb2_nonvacuity_witness`).

## Main declarations

- **Definitions & constants**: `centralizedStepDev`, `centralizedGradDev`, `centralizedBBStep1`,
  `centralizedBBStep2`, `centralizedBB1Iter`, `centralizedBB2Iter`, `bbStepUpperBound`,
  `nesterovCurvatureCoeff`.
- **Standing assumptions**: `BoundedDecisionSet`, `BoundedIterates`, `BoundedGradients`,
  `StrictSecantCurvature`, `boundedDecisionSet_iff_exists_norm_le`,
  `strictSecantCurvature_of_strongConvex`.
- **Convergence & witnesses**: `lemma_centralized_bb1_step_contraction`, `lemma_centralized_bb1`,
  `lemma_centralized_bb2_step_contraction`, `lemma_centralized_bb2`,
  `corollary_superlinear_centralized_repaired`, `example_superlinear_quadratic`,
  `centralized_bb_nonvacuity_witness`, `centralized_bb2_nonvacuity_witness`.

## Source correspondence

Anchored to `arXiv:2206.09285v1`:
- Equation `(2)`, Algorithm `1`: `centralizedStepDev`, `centralizedGradDev`,
  `centralizedBBStep1`, `centralizedBBStep2`, `centralizedBB1Iter`, `centralizedBB2Iter`.
- Assumptions `1`–`4`: `BoundedDecisionSet`, `BoundedIterates`, `BoundedGradients`,
  `StrictSecantCurvature`, `strictSecantCurvature_of_strongConvex`.
- Lemma `1`: `bbStepUpperBound`, `nesterovCurvatureCoeff`,
  `lemma_centralized_bb1_step_contraction`, `lemma_centralized_bb1`.
- Lemma `2`: `lemma_centralized_bb2_step_contraction`, `lemma_centralized_bb2`.
- Corollary `2`, Example `1` (Equation `(23)`):
  `corollary_superlinear_centralized_repaired`, `example_superlinear_quadratic`.

## Formalization Notes

- **Section 6 strict `< 0` ratio bound**: When `μ = L > 0`, Section 6
  substitutes `1 - c₂ / L = 0` into a strict `<` inequality to claim
  `lim_{k → ∞} ‖x(k + 1) - x*‖ / ‖x(k) - x*‖ < 0`. Because norms are nonnegative (and even
  under totalized division `· / 0 = 0`), a ratio of norms can never be strictly negative
  (`not_norm_div_lt_zero`). Moreover, for any nonzero initial step size `α₀ ≠ 0`, both BB1 and
  BB2 reach the exact minimizer in at most two steps (`x k = xStar` for all `k ≥ 2`), making the
  denominator `‖x(k) - x*‖ = 0` for `k ≥ 2`. The result is repaired in
  `corollary_superlinear_centralized_repaired` as two-step exact termination `x k = xStar` for
  all `k ≥ 2`, together with the vanishing-factor superlinear error bound
  `‖x(k + 1) - x*‖ ≤ ε k * ‖x(k) - x*‖`.
-/

public section

namespace Papers.arxiv_2206_09285

open Filter Metric Set
open scoped InnerProductSpace RealInnerProductSpace

/-! ### 1. Centralized Problem Formulation & BB Definitions -/

section ProblemAndBBDefs

/-- Successive iterate displacement `s(k) = x(k + 1) - x(k)` at step `k`. -/
@[nolint defsWithUnderscore]
def centralizedStepDev {E : Type*} [Sub E] (x : ℕ → E) (k : ℕ) : E :=
  x (k + 1) - x k

/-- Definitional unfolding of `centralizedStepDev`. -/
theorem centralizedStepDev_def {E : Type*} [Sub E] (x : ℕ → E) (k : ℕ) :
    centralizedStepDev x k = x (k + 1) - x k := by rfl

/-- Evaluation of `centralizedStepDev` at step `k`. -/
@[simp, grind =]
theorem centralizedStepDev_apply {E : Type*} [Sub E] (x : ℕ → E) (k : ℕ) :
    centralizedStepDev x k = x (k + 1) - x k := by rfl

/-- Successive gradient difference `y(k) = g(x(k + 1)) - g(x(k))` at step `k`. -/
@[nolint defsWithUnderscore]
def centralizedGradDev {E : Type*} [Sub E] (g : E → E) (x : ℕ → E) (k : ℕ) : E :=
  g (x (k + 1)) - g (x k)

/-- Definitional unfolding of `centralizedGradDev`. -/
theorem centralizedGradDev_def {E : Type*} [Sub E] (g : E → E) (x : ℕ → E) (k : ℕ) :
    centralizedGradDev g x k = g (x (k + 1)) - g (x k) := by rfl

/-- Evaluation of `centralizedGradDev` at step `k`. -/
@[simp, grind =]
theorem centralizedGradDev_apply {E : Type*} [Sub E] (g : E → E) (x : ℕ → E) (k : ℕ) :
    centralizedGradDev g x k = g (x (k + 1)) - g (x k) := by rfl

/-- First (long) centralized Barzilai–Borwein step-size sequence `α₁(k)` along a trajectory
`x : ℕ → E`, initialized at `α₀` for `k = 0` and equal to
`‖s(k)‖ ^ 2 / ⟪s(k), y(k)⟫_ℝ` at step `k + 1`. -/
@[nolint defsWithUnderscore]
noncomputable def centralizedBBStep1 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (g : E → E) (α₀ : ℝ) (x : ℕ → E) : ℕ → ℝ
  | 0 => α₀
  | k + 1 => Optimization.bbStepLong (centralizedStepDev x k) (centralizedGradDev g x k)

/-- Definitional unfolding of `centralizedBBStep1`. -/
theorem centralizedBBStep1_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (g : E → E) (α₀ : ℝ) (x : ℕ → E) (k : ℕ) :
    centralizedBBStep1 g α₀ x k = match k with
      | 0 => α₀
      | j + 1 =>
        Optimization.bbStepLong (centralizedStepDev x j) (centralizedGradDev g x j) := by
  cases k <;> rfl

/-- Base case `k = 0` of `centralizedBBStep1`. -/
@[simp, grind =]
theorem centralizedBBStep1_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (g : E → E) (α₀ : ℝ) (x : ℕ → E) :
    centralizedBBStep1 g α₀ x 0 = α₀ := by rfl

/-- Inductive step `k + 1` of `centralizedBBStep1`. -/
@[simp, grind =]
theorem centralizedBBStep1_succ {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (g : E → E) (α₀ : ℝ) (x : ℕ → E) (k : ℕ) :
    centralizedBBStep1 g α₀ x (k + 1) =
      Optimization.bbStepLong (centralizedStepDev x k) (centralizedGradDev g x k) := by rfl

/-- Along `Optimization.bbLongSeq g α₀ x₀`, `centralizedBBStep1` agrees with
`Optimization.bbLongStep` at every step `k`. -/
theorem centralizedBBStep1_eq_bbLongStep {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (g : E → E) (α₀ : ℝ) (x₀ : E) (k : ℕ) :
    centralizedBBStep1 g α₀ (Optimization.bbLongSeq g α₀ x₀) k =
      Optimization.bbLongStep g α₀ x₀ k := by
  cases k with
  | zero => rfl
  | succ j =>
    rw [centralizedBBStep1_succ, Optimization.bbLongStep_succ,
      centralizedStepDev_apply, centralizedGradDev_apply]

/-- Second (short) centralized Barzilai–Borwein step-size sequence `α₂(k)` along a trajectory
`x : ℕ → E`, initialized at `α₀` for `k = 0` and equal to
`⟪s(k), y(k)⟫_ℝ / ‖y(k)‖ ^ 2` at step `k + 1`. -/
@[nolint defsWithUnderscore]
noncomputable def centralizedBBStep2 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (g : E → E) (α₀ : ℝ) (x : ℕ → E) : ℕ → ℝ
  | 0 => α₀
  | k + 1 => Optimization.bbStepShort (centralizedStepDev x k) (centralizedGradDev g x k)

/-- Definitional unfolding of `centralizedBBStep2`. -/
theorem centralizedBBStep2_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (g : E → E) (α₀ : ℝ) (x : ℕ → E) (k : ℕ) :
    centralizedBBStep2 g α₀ x k = match k with
      | 0 => α₀
      | j + 1 =>
        Optimization.bbStepShort (centralizedStepDev x j) (centralizedGradDev g x j) := by
  cases k <;> rfl

/-- Base case `k = 0` of `centralizedBBStep2`. -/
@[simp, grind =]
theorem centralizedBBStep2_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (g : E → E) (α₀ : ℝ) (x : ℕ → E) :
    centralizedBBStep2 g α₀ x 0 = α₀ := by rfl

/-- Inductive step `k + 1` of `centralizedBBStep2`. -/
@[simp, grind =]
theorem centralizedBBStep2_succ {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (g : E → E) (α₀ : ℝ) (x : ℕ → E) (k : ℕ) :
    centralizedBBStep2 g α₀ x (k + 1) =
      Optimization.bbStepShort (centralizedStepDev x k) (centralizedGradDev g x k) := by rfl

/-- Along `Optimization.bbShortSeq g α₀ x₀`, `centralizedBBStep2` agrees with
`Optimization.bbShortStep` at every step `k`. -/
theorem centralizedBBStep2_eq_bbShortStep {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (g : E → E) (α₀ : ℝ) (x₀ : E) (k : ℕ) :
    centralizedBBStep2 g α₀ (Optimization.bbShortSeq g α₀ x₀) k =
      Optimization.bbShortStep g α₀ x₀ k := by
  cases k with
  | zero => rfl
  | succ j =>
    rw [centralizedBBStep2_succ, Optimization.bbShortStep_succ,
      centralizedStepDev_apply, centralizedGradDev_apply]

/-- Centralized BB1 iterate sequence `x(k)` generated by the first Barzilai–Borwein step size
from initial point `x₀` and initial step size `α₀`. -/
@[nolint defsWithUnderscore]
noncomputable def centralizedBB1Iter {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (g : E → E) (α₀ : ℝ) (x₀ : E) : ℕ → E :=
  Optimization.bbLongSeq g α₀ x₀

/-- Definitional unfolding of `centralizedBB1Iter`. -/
theorem centralizedBB1Iter_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (g : E → E) (α₀ : ℝ) (x₀ : E) :
    centralizedBB1Iter g α₀ x₀ = Optimization.bbLongSeq g α₀ x₀ := by rfl

/-- Base case `k = 0` of `centralizedBB1Iter`. -/
@[simp, grind =]
theorem centralizedBB1Iter_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (g : E → E) (α₀ : ℝ) (x₀ : E) :
    centralizedBB1Iter g α₀ x₀ 0 = x₀ := by rfl

/-- Inductive step `k + 1` of `centralizedBB1Iter`. -/
@[simp, grind =]
theorem centralizedBB1Iter_succ {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (g : E → E) (α₀ : ℝ) (x₀ : E) (k : ℕ) :
    centralizedBB1Iter g α₀ x₀ (k + 1) =
      centralizedBB1Iter g α₀ x₀ k -
        centralizedBBStep1 g α₀ (centralizedBB1Iter g α₀ x₀) k •
          g (centralizedBB1Iter g α₀ x₀ k) := by
  rw [centralizedBB1Iter_def, Optimization.bbLongSeq_succ, centralizedBBStep1_eq_bbLongStep]

/-- Centralized BB2 iterate sequence `x(k)` generated by the second Barzilai–Borwein step size
from initial point `x₀` and initial step size `α₀`. -/
@[nolint defsWithUnderscore]
noncomputable def centralizedBB2Iter {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (g : E → E) (α₀ : ℝ) (x₀ : E) : ℕ → E :=
  Optimization.bbShortSeq g α₀ x₀

/-- Definitional unfolding of `centralizedBB2Iter`. -/
theorem centralizedBB2Iter_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (g : E → E) (α₀ : ℝ) (x₀ : E) :
    centralizedBB2Iter g α₀ x₀ = Optimization.bbShortSeq g α₀ x₀ := by rfl

/-- Base case `k = 0` of `centralizedBB2Iter`. -/
@[simp, grind =]
theorem centralizedBB2Iter_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (g : E → E) (α₀ : ℝ) (x₀ : E) :
    centralizedBB2Iter g α₀ x₀ 0 = x₀ := by rfl

/-- Inductive step `k + 1` of `centralizedBB2Iter`. -/
@[simp, grind =]
theorem centralizedBB2Iter_succ {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (g : E → E) (α₀ : ℝ) (x₀ : E) (k : ℕ) :
    centralizedBB2Iter g α₀ x₀ (k + 1) =
      centralizedBB2Iter g α₀ x₀ k -
        centralizedBBStep2 g α₀ (centralizedBB2Iter g α₀ x₀) k •
          g (centralizedBB2Iter g α₀ x₀ k) := by
  rw [centralizedBB2Iter_def, Optimization.bbShortSeq_succ, centralizedBBStep2_eq_bbShortStep]

/-- Nesterov step-size upper bound `c₁ = 2 / (μ + L)` for `μ`-strongly convex, `L`-smooth
objectives. -/
@[nolint defsWithUnderscore]
noncomputable def bbStepUpperBound (μ L : ℝ) : ℝ :=
  2 / (μ + L)

/-- Definitional unfolding of `bbStepUpperBound`. -/
theorem bbStepUpperBound_def (μ L : ℝ) :
    bbStepUpperBound μ L = 2 / (μ + L) := by rfl

/-- Nesterov curvature coefficient `c₂ = 2 * μ * L / (μ + L)` for `μ`-strongly convex,
`L`-smooth objectives. -/
@[nolint defsWithUnderscore]
noncomputable def nesterovCurvatureCoeff (μ L : ℝ) : ℝ :=
  2 * μ * L / (μ + L)

/-- Definitional unfolding of `nesterovCurvatureCoeff`. -/
theorem nesterovCurvatureCoeff_def (μ L : ℝ) :
    nesterovCurvatureCoeff μ L = 2 * μ * L / (μ + L) := by rfl

/-- Lower inclusion `1 / L ≤ bbStepUpperBound μ L` for `0 < μ ≤ L`. -/
theorem one_div_le_bbStepUpperBound {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) :
    1 / L ≤ bbStepUpperBound μ L := by
  have hL : 0 < L := hμ.trans_le hμL
  rw [bbStepUpperBound_def, div_le_div_iff₀ hL (add_pos hμ hL)]
  linarith

/-- Upper inclusion `bbStepUpperBound μ L ≤ 1 / μ` for `0 < μ ≤ L`. -/
theorem bbStepUpperBound_le_one_div {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) :
    bbStepUpperBound μ L ≤ 1 / μ := by
  have hL : 0 < L := hμ.trans_le hμL
  rw [bbStepUpperBound_def, div_le_div_iff₀ (add_pos hμ hL) hμ]
  linarith

/-- Positivity of `nesterovCurvatureCoeff μ L` when `0 < μ` and `0 < L`. -/
theorem nesterovCurvatureCoeff_pos {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L) :
    0 < nesterovCurvatureCoeff μ L := by
  rw [nesterovCurvatureCoeff_def]
  positivity

/-- Strict contraction ratio bound `nesterovCurvatureCoeff μ L / L < 1` when `0 < μ < L`. -/
theorem nesterovCurvatureCoeff_div_lt_one {μ L : ℝ} (hμ : 0 < μ) (hμL : μ < L) :
    nesterovCurvatureCoeff μ L / L < 1 := by
  have hL : 0 < L := hμ.trans hμL
  have hsum : 0 < μ + L := add_pos hμ hL
  rw [nesterovCurvatureCoeff_def, div_div, mul_comm (μ + L) L, ← div_div,
    mul_div_cancel_right₀ _ hL.ne', div_lt_one hsum]
  linarith

/-- Non-strict ratio bound `nesterovCurvatureCoeff μ L / L ≤ 1` when `0 < μ ≤ L`. -/
theorem nesterovCurvatureCoeff_div_le_one {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) :
    nesterovCurvatureCoeff μ L / L ≤ 1 := by
  have hL : 0 < L := hμ.trans_le hμL
  have hsum : 0 < μ + L := add_pos hμ hL
  rw [nesterovCurvatureCoeff_def, div_div, mul_comm (μ + L) L, ← div_div,
    mul_div_cancel_right₀ _ hL.ne', div_le_one hsum]
  linarith

end ProblemAndBBDefs

/-! ### 2. Standing Assumptions -/

section StandingAssumptions

/-- Boundedness of the decision set `𝒳 ⊆ E` in the sense of `Bornology.IsBounded`. -/
@[nolint defsWithUnderscore]
def BoundedDecisionSet {E : Type*} [NormedAddCommGroup E] (𝒳 : Set E) : Prop :=
  Bornology.IsBounded 𝒳

/-- Definitional unfolding of `BoundedDecisionSet`. -/
theorem boundedDecisionSet_def {E : Type*} [NormedAddCommGroup E] (𝒳 : Set E) :
    BoundedDecisionSet 𝒳 = Bornology.IsBounded 𝒳 := by rfl

/-- Characterization of `BoundedDecisionSet 𝒳` as existence of a nonnegative norm bound `B ≥ 0`
such that `‖x‖ ≤ B` for all `x ∈ 𝒳`. -/
theorem boundedDecisionSet_iff_exists_norm_le {E : Type*} [NormedAddCommGroup E] (𝒳 : Set E) :
    BoundedDecisionSet 𝒳 ↔ ∃ B ≥ 0, ∀ x ∈ 𝒳, ‖x‖ ≤ B := by
  rw [boundedDecisionSet_def, isBounded_iff_subset_closedBall (0 : E)]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨max r 0, le_max_right r 0, fun x hx ↦ ?_⟩
    have hmem : x ∈ closedBall (0 : E) r := hr hx
    rw [mem_closedBall_zero_iff] at hmem
    exact hmem.trans (le_max_left r 0)
  · rintro ⟨B, _, hB⟩
    exact ⟨B, fun x hx ↦ mem_closedBall_zero_iff.mpr (hB x hx)⟩

/-- Uniform norm boundedness `‖x k‖ ≤ B` for all iterates `k : ℕ`. -/
@[nolint defsWithUnderscore]
def BoundedIterates {E : Type*} [NormedAddCommGroup E] (x : ℕ → E) (B : ℝ) : Prop :=
  ∀ k : ℕ, ‖x k‖ ≤ B

/-- Definitional unfolding of `BoundedIterates`. -/
theorem boundedIterates_def {E : Type*} [NormedAddCommGroup E] (x : ℕ → E) (B : ℝ) :
    BoundedIterates x B = (∀ k : ℕ, ‖x k‖ ≤ B) := by rfl

/-- Uniform gradient norm boundedness `‖g (x k)‖ ≤ G` along an iterate sequence `x : ℕ → E`. -/
@[nolint defsWithUnderscore]
def BoundedGradients {E : Type*} [NormedAddCommGroup E] (g : E → E) (x : ℕ → E)
    (G : ℝ) : Prop :=
  ∀ k : ℕ, ‖g (x k)‖ ≤ G

/-- Definitional unfolding of `BoundedGradients`. -/
theorem boundedGradients_def {E : Type*} [NormedAddCommGroup E] (g : E → E) (x : ℕ → E)
    (G : ℝ) :
    BoundedGradients g x G = (∀ k : ℕ, ‖g (x k)‖ ≤ G) := by rfl

/-- Strict secant curvature condition `0 < ⟪s(k), y(k)⟫_ℝ` for all steps `k : ℕ`. -/
@[nolint defsWithUnderscore]
def StrictSecantCurvature {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : E → E) (x : ℕ → E) : Prop :=
  ∀ k : ℕ, 0 < ⟪centralizedStepDev x k, centralizedGradDev g x k⟫_ℝ

/-- Definitional unfolding of `StrictSecantCurvature`. -/
theorem strictSecantCurvature_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : E → E) (x : ℕ → E) :
    StrictSecantCurvature g x =
      (∀ k : ℕ, 0 < ⟪centralizedStepDev x k, centralizedGradDev g x k⟫_ℝ) := by rfl

/-- Strong convexity (`0 < μ`) with differentiable gradient field `g` implies
`StrictSecantCurvature g x` whenever consecutive iterates are distinct (`x (k + 1) ≠ x k`). -/
theorem strictSecantCurvature_of_strongConvex
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : ℝ} {f : E → ℝ} {g : E → E} {x : ℕ → E}
    (hμ : 0 < μ) (hf : StrongConvexOn Set.univ μ f)
    (hd : ∀ z : E, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hne : ∀ k : ℕ, x (k + 1) ≠ x k) :
    StrictSecantCurvature g x := by
  intro k
  rw [centralizedStepDev_apply, centralizedGradDev_apply, real_inner_comm]
  have hmono := TauCeti.mul_norm_sq_le_inner_grad_sub_of_strongConvexOn
    hf hd (x (k + 1)) (x k)
  have hs2 : 0 < ‖x (k + 1) - x k‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hne k)))
  exact lt_of_lt_of_le (mul_pos hμ hs2) hmono

end StandingAssumptions

/-! ### 3. Centralized Convergence Theorems (Section 3 & Section 6) -/

section ConvergenceTheorems

private lemma centralized_step_contraction_aux
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ L : ℝ} {f : E → ℝ} {g : E → E}
    (hμ : 0 < μ) (hL : 0 < L) (hf : StrongConvexOn Set.univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) {xStar : E}
    (hmin : IsMinOn f Set.univ xStar) (x : ℕ → E) (α : ℕ → ℝ) (k : ℕ)
    (hxsucc : x (k + 1) = x k - α k • g (x k))
    (hα_lo : 1 / L ≤ α k) (hα_hi : α k ≤ bbStepUpperBound μ L) :
    ‖x (k + 1) - xStar‖ ^ 2 ≤
        (1 - α k * nesterovCurvatureCoeff μ L) * ‖x k - xStar‖ ^ 2 ∧
      (1 - α k * nesterovCurvatureCoeff μ L) * ‖x k - xStar‖ ^ 2 ≤
        ((L - μ) / (L + μ)) * ‖x k - xStar‖ ^ 2 ∧
      ‖x (k + 1) - xStar‖ ≤ Real.sqrt ((L - μ) / (L + μ)) * ‖x k - xStar‖ ∧
      0 ≤ Real.sqrt ((L - μ) / (L + μ)) ∧
      Real.sqrt ((L - μ) / (L + μ)) < 1 := by
  have hsum : 0 < μ + L := add_pos hμ hL
  have hμL : μ ≤ L := by
    have h12 : 1 / L ≤ 2 / (μ + L) := hα_lo.trans (by simpa [bbStepUpperBound_def] using hα_hi)
    rw [div_le_div_iff₀ hL hsum] at h12
    linarith
  have hgstar : g xStar = 0 := hsmooth.grad_eq_zero_of_isMin hmin
  have hα0 : 0 ≤ α k := (one_div_pos.mpr hL).le.trans hα_lo
  have hnes := Optimization.norm_gradStep_sub_sq_le_nesterov
    hμ hL hf hsmooth hα0 (x k) xStar
  have hstep : (x k - α k • g (x k)) - (xStar - α k • g xStar) = x (k + 1) - xStar := by
    rw [hxsucc, hgstar, smul_zero, sub_zero]
  rw [hstep] at hnes
  have htail : α k * (α k - 2 / (μ + L)) * ‖g (x k) - g xStar‖ ^ 2 ≤ 0 := by
    have hsub : α k - 2 / (μ + L) ≤ 0 :=
      sub_nonpos.mpr (by simpa [bbStepUpperBound_def] using hα_hi)
    have hmul : α k * (α k - 2 / (μ + L)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hα0 hsub
    exact mul_nonpos_of_nonpos_of_nonneg hmul (sq_nonneg _)
  have hcoeff_eq : 2 * α k * μ * L / (μ + L) = α k * nesterovCurvatureCoeff μ L := by
    rw [nesterovCurvatureCoeff_def]
    ring
  have hbound1 : ‖x (k + 1) - xStar‖ ^ 2 ≤
      (1 - α k * nesterovCurvatureCoeff μ L) * ‖x k - xStar‖ ^ 2 := by
    rw [hcoeff_eq] at hnes
    linarith
  have hc2_pos : 0 < nesterovCurvatureCoeff μ L := nesterovCurvatureCoeff_pos hμ hL
  have hfactor_le : 1 - α k * nesterovCurvatureCoeff μ L ≤ (L - μ) / (L + μ) := by
    have hmul : (1 / L) * nesterovCurvatureCoeff μ L ≤ α k * nesterovCurvatureCoeff μ L :=
      mul_le_mul_of_nonneg_right hα_lo hc2_pos.le
    have hid : 1 - (1 / L) * nesterovCurvatureCoeff μ L = (L - μ) / (L + μ) := by
      rw [nesterovCurvatureCoeff_def]
      field_simp [hL.ne', hsum.ne']
      ring
    linarith
  have hbound2 : (1 - α k * nesterovCurvatureCoeff μ L) * ‖x k - xStar‖ ^ 2 ≤
      ((L - μ) / (L + μ)) * ‖x k - xStar‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hfactor_le (sq_nonneg _)
  have hratio_nn : 0 ≤ (L - μ) / (L + μ) := div_nonneg (sub_nonneg.mpr hμL) (by linarith)
  have hratio_lt : (L - μ) / (L + μ) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have hsqrt_nn : 0 ≤ Real.sqrt ((L - μ) / (L + μ)) := Real.sqrt_nonneg _
  have hsqrt_lt : Real.sqrt ((L - μ) / (L + μ)) < 1 :=
    (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hratio_lt)
  have hnorm_le : ‖x (k + 1) - xStar‖ ≤
      Real.sqrt ((L - μ) / (L + μ)) * ‖x k - xStar‖ := by
    have hsq : ‖x (k + 1) - xStar‖ ^ 2 ≤
        (Real.sqrt ((L - μ) / (L + μ)) * ‖x k - xStar‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hratio_nn]
      exact hbound1.trans hbound2
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hsqrt_nn (norm_nonneg _))).1 hsq
  exact ⟨hbound1, hbound2, hnorm_le, hsqrt_nn, hsqrt_lt⟩

private lemma centralized_convergence_aux
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ L : ℝ} {f : E → ℝ} {g : E → E}
    (hμ : 0 < μ) (hL : 0 < L) (hf : StrongConvexOn Set.univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) {xStar : E}
    (hmin : IsMinOn f Set.univ xStar) (x : ℕ → E) (α : ℕ → ℝ) (x₀ : E)
    (hx0 : x 0 = x₀) (hxsucc : ∀ k : ℕ, x (k + 1) = x k - α k • g (x k))
    (hα_lo : ∀ k : ℕ, 1 / L ≤ α k) (hα_hi : ∀ k : ℕ, α k ≤ bbStepUpperBound μ L) :
    (∀ k : ℕ,
      ‖x (k + 1) - xStar‖ ^ 2 ≤
          (1 - α k * nesterovCurvatureCoeff μ L) * ‖x k - xStar‖ ^ 2 ∧
        (1 - α k * nesterovCurvatureCoeff μ L) * ‖x k - xStar‖ ^ 2 ≤
          ((L - μ) / (L + μ)) * ‖x k - xStar‖ ^ 2) ∧
      ((∀ k : ℕ,
        ‖x (k + 1) - xStar‖ ≤ Real.sqrt ((L - μ) / (L + μ)) * ‖x k - xStar‖) ∧
        0 ≤ Real.sqrt ((L - μ) / (L + μ)) ∧
        Real.sqrt ((L - μ) / (L + μ)) < 1) ∧
      ((∀ k : ℕ, ‖x k - xStar‖ ≤ (1 - μ / L) ^ k * ‖x₀ - xStar‖) ∧
        (∀ k : ℕ, ‖x k - xStar‖ ≤ (Real.sqrt ((L - μ) / (L + μ))) ^ k * ‖x₀ - xStar‖)) ∧
      (BoundedIterates x (‖xStar‖ + ‖x₀ - xStar‖) ∧
        BoundedGradients g x (L * ‖x₀ - xStar‖)) ∧
      Filter.Tendsto x Filter.atTop (nhds xStar) := by
  have hstep : ∀ k : ℕ,
      ‖x (k + 1) - xStar‖ ^ 2 ≤
          (1 - α k * nesterovCurvatureCoeff μ L) * ‖x k - xStar‖ ^ 2 ∧
        (1 - α k * nesterovCurvatureCoeff μ L) * ‖x k - xStar‖ ^ 2 ≤
          ((L - μ) / (L + μ)) * ‖x k - xStar‖ ^ 2 ∧
        ‖x (k + 1) - xStar‖ ≤ Real.sqrt ((L - μ) / (L + μ)) * ‖x k - xStar‖ ∧
        0 ≤ Real.sqrt ((L - μ) / (L + μ)) ∧
        Real.sqrt ((L - μ) / (L + μ)) < 1 :=
    fun k ↦ centralized_step_contraction_aux hμ hL hf hsmooth hmin x α k
      (hxsucc k) (hα_lo k) (hα_hi k)
  have hsqrt_nn : 0 ≤ Real.sqrt ((L - μ) / (L + μ)) := (hstep 0).2.2.2.1
  have hsqrt_lt : Real.sqrt ((L - μ) / (L + μ)) < 1 := (hstep 0).2.2.2.2
  have hx_eq_grad : x = Optimization.gradStepSeq g α x₀ := by
    ext k
    induction k with
    | zero => rw [hx0, Optimization.gradStepSeq_zero]
    | succ k ih => rw [hxsucc k, Optimization.gradStepSeq_succ, ih]
  have hα_hi' : ∀ k : ℕ, α k ≤ 2 / (μ + L) := fun k ↦
    by simpa [bbStepUpperBound_def] using hα_hi k
  have hq1 : ∀ k : ℕ, ‖x k - xStar‖ ≤ (1 - μ / L) ^ k * ‖x₀ - xStar‖ := fun k ↦ by
    rw [hx_eq_grad]
    exact Optimization.norm_gradStepSeq_sub_le hμ hL hf hsmooth hmin hα_lo hα_hi' x₀ k
  have hq2 : ∀ k : ℕ,
      ‖x k - xStar‖ ≤ (Real.sqrt ((L - μ) / (L + μ))) ^ k * ‖x₀ - xStar‖ := by
    intro k
    induction k with
    | zero => rw [hx0]; simp
    | succ k ih =>
      calc ‖x (k + 1) - xStar‖
          ≤ Real.sqrt ((L - μ) / (L + μ)) * ‖x k - xStar‖ := (hstep k).2.2.1
        _ ≤ Real.sqrt ((L - μ) / (L + μ)) *
              ((Real.sqrt ((L - μ) / (L + μ))) ^ k * ‖x₀ - xStar‖) :=
            mul_le_mul_of_nonneg_left ih hsqrt_nn
        _ = (Real.sqrt ((L - μ) / (L + μ))) ^ (k + 1) * ‖x₀ - xStar‖ := by ring
  have herr_le : ∀ k : ℕ, ‖x k - xStar‖ ≤ ‖x₀ - xStar‖ := fun k ↦ by
    have hpow_le : (Real.sqrt ((L - μ) / (L + μ))) ^ k ≤ 1 :=
      pow_le_one₀ hsqrt_nn hsqrt_lt.le
    calc ‖x k - xStar‖
        ≤ (Real.sqrt ((L - μ) / (L + μ))) ^ k * ‖x₀ - xStar‖ := hq2 k
      _ ≤ 1 * ‖x₀ - xStar‖ := mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)
      _ = ‖x₀ - xStar‖ := one_mul _
  have hiter_bd : BoundedIterates x (‖xStar‖ + ‖x₀ - xStar‖) := fun k ↦ by
    calc ‖x k‖ = ‖xStar + (x k - xStar)‖ := by abel_nf
      _ ≤ ‖xStar‖ + ‖x k - xStar‖ := norm_add_le _ _
      _ ≤ ‖xStar‖ + ‖x₀ - xStar‖ := by gcongr; exact herr_le k
  have hgrad_bd : BoundedGradients g x (L * ‖x₀ - xStar‖) := fun k ↦ by
    have hgstar : g xStar = 0 := hsmooth.grad_eq_zero_of_isMin hmin
    calc ‖g (x k)‖ = ‖g (x k) - g xStar‖ := by rw [hgstar, sub_zero]
      _ ≤ L * ‖x k - xStar‖ := hsmooth.lipschitz (x k) xStar
      _ ≤ L * ‖x₀ - xStar‖ := mul_le_mul_of_nonneg_left (herr_le k) hL.le
  have htend : Filter.Tendsto x Filter.atTop (nhds xStar) := by
    rw [hx_eq_grad]
    exact Optimization.tendsto_gradStepSeq hμ hL hf hsmooth hmin hα_lo hα_hi' x₀
  exact ⟨fun k ↦ ⟨(hstep k).1, (hstep k).2.1⟩,
    ⟨fun k ↦ (hstep k).2.2.1, hsqrt_nn, hsqrt_lt⟩,
    ⟨hq1, hq2⟩, ⟨hiter_bd, hgrad_bd⟩, htend⟩

/-- One-step Nesterov contraction and Q-linear step-norm reduction for centralized BB1 when
`1 / L ≤ α₁(k) ≤ 2 / (μ + L)`. -/
theorem lemma_centralized_bb1_step_contraction
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ L α₀ : ℝ} {f : E → ℝ} {g : E → E}
    (hμ : 0 < μ) (hL : 0 < L) (hf : StrongConvexOn Set.univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) {xStar : E}
    (hmin : IsMinOn f Set.univ xStar) (x₀ : E) (k : ℕ)
    (hα_lo : 1 / L ≤ centralizedBBStep1 g α₀ (centralizedBB1Iter g α₀ x₀) k)
    (hα_hi : centralizedBBStep1 g α₀ (centralizedBB1Iter g α₀ x₀) k ≤
      bbStepUpperBound μ L) :
    ‖centralizedBB1Iter g α₀ x₀ (k + 1) - xStar‖ ^ 2 ≤
        (1 - centralizedBBStep1 g α₀ (centralizedBB1Iter g α₀ x₀) k *
          nesterovCurvatureCoeff μ L) *
        ‖centralizedBB1Iter g α₀ x₀ k - xStar‖ ^ 2 ∧
      (1 - centralizedBBStep1 g α₀ (centralizedBB1Iter g α₀ x₀) k *
          nesterovCurvatureCoeff μ L) *
        ‖centralizedBB1Iter g α₀ x₀ k - xStar‖ ^ 2 ≤
        ((L - μ) / (L + μ)) * ‖centralizedBB1Iter g α₀ x₀ k - xStar‖ ^ 2 ∧
      ‖centralizedBB1Iter g α₀ x₀ (k + 1) - xStar‖ ≤
        Real.sqrt ((L - μ) / (L + μ)) * ‖centralizedBB1Iter g α₀ x₀ k - xStar‖ ∧
      0 ≤ Real.sqrt ((L - μ) / (L + μ)) ∧
      Real.sqrt ((L - μ) / (L + μ)) < 1 :=
  centralized_step_contraction_aux hμ hL hf hsmooth hmin
    (centralizedBB1Iter g α₀ x₀) (centralizedBBStep1 g α₀ (centralizedBB1Iter g α₀ x₀)) k
    (centralizedBB1Iter_succ g α₀ x₀ k) hα_lo hα_hi

/-- Global Q-linear convergence, uniform iterate/gradient boundedness, and limit convergence for
centralized BB1 when `1 / L ≤ α₁(k) ≤ 2 / (μ + L)` for all `k`. -/
theorem lemma_centralized_bb1
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ L α₀ : ℝ} {f : E → ℝ} {g : E → E}
    (hμ : 0 < μ) (hL : 0 < L) (hf : StrongConvexOn Set.univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) {xStar : E}
    (hmin : IsMinOn f Set.univ xStar) (x₀ : E)
    (hα_lo : ∀ k : ℕ, 1 / L ≤ centralizedBBStep1 g α₀ (centralizedBB1Iter g α₀ x₀) k)
    (hα_hi : ∀ k : ℕ, centralizedBBStep1 g α₀ (centralizedBB1Iter g α₀ x₀) k ≤
      bbStepUpperBound μ L) :
    (∀ k : ℕ,
      ‖centralizedBB1Iter g α₀ x₀ (k + 1) - xStar‖ ^ 2 ≤
          (1 - centralizedBBStep1 g α₀ (centralizedBB1Iter g α₀ x₀) k *
            nesterovCurvatureCoeff μ L) *
          ‖centralizedBB1Iter g α₀ x₀ k - xStar‖ ^ 2 ∧
        (1 - centralizedBBStep1 g α₀ (centralizedBB1Iter g α₀ x₀) k *
            nesterovCurvatureCoeff μ L) *
          ‖centralizedBB1Iter g α₀ x₀ k - xStar‖ ^ 2 ≤
          ((L - μ) / (L + μ)) * ‖centralizedBB1Iter g α₀ x₀ k - xStar‖ ^ 2) ∧
      ((∀ k : ℕ,
        ‖centralizedBB1Iter g α₀ x₀ (k + 1) - xStar‖ ≤
          Real.sqrt ((L - μ) / (L + μ)) * ‖centralizedBB1Iter g α₀ x₀ k - xStar‖) ∧
        0 ≤ Real.sqrt ((L - μ) / (L + μ)) ∧
        Real.sqrt ((L - μ) / (L + μ)) < 1) ∧
      ((∀ k : ℕ,
        ‖centralizedBB1Iter g α₀ x₀ k - xStar‖ ≤ (1 - μ / L) ^ k * ‖x₀ - xStar‖) ∧
        (∀ k : ℕ,
          ‖centralizedBB1Iter g α₀ x₀ k - xStar‖ ≤
            (Real.sqrt ((L - μ) / (L + μ))) ^ k * ‖x₀ - xStar‖)) ∧
      (BoundedIterates (centralizedBB1Iter g α₀ x₀) (‖xStar‖ + ‖x₀ - xStar‖) ∧
        BoundedGradients g (centralizedBB1Iter g α₀ x₀) (L * ‖x₀ - xStar‖)) ∧
      Filter.Tendsto (centralizedBB1Iter g α₀ x₀) Filter.atTop (nhds xStar) :=
  centralized_convergence_aux hμ hL hf hsmooth hmin
    (centralizedBB1Iter g α₀ x₀) (centralizedBBStep1 g α₀ (centralizedBB1Iter g α₀ x₀)) x₀
    rfl (centralizedBB1Iter_succ g α₀ x₀) hα_lo hα_hi

/-- One-step Nesterov contraction and Q-linear step-norm reduction for centralized BB2 when
`1 / L ≤ α₂(k) ≤ 2 / (μ + L)`. -/
theorem lemma_centralized_bb2_step_contraction
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ L α₀ : ℝ} {f : E → ℝ} {g : E → E}
    (hμ : 0 < μ) (hL : 0 < L) (hf : StrongConvexOn Set.univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) {xStar : E}
    (hmin : IsMinOn f Set.univ xStar) (x₀ : E) (k : ℕ)
    (hα_lo : 1 / L ≤ centralizedBBStep2 g α₀ (centralizedBB2Iter g α₀ x₀) k)
    (hα_hi : centralizedBBStep2 g α₀ (centralizedBB2Iter g α₀ x₀) k ≤
      bbStepUpperBound μ L) :
    ‖centralizedBB2Iter g α₀ x₀ (k + 1) - xStar‖ ^ 2 ≤
        (1 - centralizedBBStep2 g α₀ (centralizedBB2Iter g α₀ x₀) k *
          nesterovCurvatureCoeff μ L) *
        ‖centralizedBB2Iter g α₀ x₀ k - xStar‖ ^ 2 ∧
      (1 - centralizedBBStep2 g α₀ (centralizedBB2Iter g α₀ x₀) k *
          nesterovCurvatureCoeff μ L) *
        ‖centralizedBB2Iter g α₀ x₀ k - xStar‖ ^ 2 ≤
        ((L - μ) / (L + μ)) * ‖centralizedBB2Iter g α₀ x₀ k - xStar‖ ^ 2 ∧
      ‖centralizedBB2Iter g α₀ x₀ (k + 1) - xStar‖ ≤
        Real.sqrt ((L - μ) / (L + μ)) * ‖centralizedBB2Iter g α₀ x₀ k - xStar‖ ∧
      0 ≤ Real.sqrt ((L - μ) / (L + μ)) ∧
      Real.sqrt ((L - μ) / (L + μ)) < 1 :=
  centralized_step_contraction_aux hμ hL hf hsmooth hmin
    (centralizedBB2Iter g α₀ x₀) (centralizedBBStep2 g α₀ (centralizedBB2Iter g α₀ x₀)) k
    (centralizedBB2Iter_succ g α₀ x₀ k) hα_lo hα_hi

/-- Global Q-linear convergence, uniform iterate/gradient boundedness, and limit convergence for
centralized BB2 when `1 / L ≤ α₂(k) ≤ 2 / (μ + L)` for all `k`. -/
theorem lemma_centralized_bb2
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ L α₀ : ℝ} {f : E → ℝ} {g : E → E}
    (hμ : 0 < μ) (hL : 0 < L) (hf : StrongConvexOn Set.univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) {xStar : E}
    (hmin : IsMinOn f Set.univ xStar) (x₀ : E)
    (hα_lo : ∀ k : ℕ, 1 / L ≤ centralizedBBStep2 g α₀ (centralizedBB2Iter g α₀ x₀) k)
    (hα_hi : ∀ k : ℕ, centralizedBBStep2 g α₀ (centralizedBB2Iter g α₀ x₀) k ≤
      bbStepUpperBound μ L) :
    (∀ k : ℕ,
      ‖centralizedBB2Iter g α₀ x₀ (k + 1) - xStar‖ ^ 2 ≤
          (1 - centralizedBBStep2 g α₀ (centralizedBB2Iter g α₀ x₀) k *
            nesterovCurvatureCoeff μ L) *
          ‖centralizedBB2Iter g α₀ x₀ k - xStar‖ ^ 2 ∧
        (1 - centralizedBBStep2 g α₀ (centralizedBB2Iter g α₀ x₀) k *
            nesterovCurvatureCoeff μ L) *
          ‖centralizedBB2Iter g α₀ x₀ k - xStar‖ ^ 2 ≤
          ((L - μ) / (L + μ)) * ‖centralizedBB2Iter g α₀ x₀ k - xStar‖ ^ 2) ∧
      ((∀ k : ℕ,
        ‖centralizedBB2Iter g α₀ x₀ (k + 1) - xStar‖ ≤
          Real.sqrt ((L - μ) / (L + μ)) * ‖centralizedBB2Iter g α₀ x₀ k - xStar‖) ∧
        0 ≤ Real.sqrt ((L - μ) / (L + μ)) ∧
        Real.sqrt ((L - μ) / (L + μ)) < 1) ∧
      ((∀ k : ℕ,
        ‖centralizedBB2Iter g α₀ x₀ k - xStar‖ ≤ (1 - μ / L) ^ k * ‖x₀ - xStar‖) ∧
        (∀ k : ℕ,
          ‖centralizedBB2Iter g α₀ x₀ k - xStar‖ ≤
            (Real.sqrt ((L - μ) / (L + μ))) ^ k * ‖x₀ - xStar‖)) ∧
      (BoundedIterates (centralizedBB2Iter g α₀ x₀) (‖xStar‖ + ‖x₀ - xStar‖) ∧
        BoundedGradients g (centralizedBB2Iter g α₀ x₀) (L * ‖x₀ - xStar‖)) ∧
      Filter.Tendsto (centralizedBB2Iter g α₀ x₀) Filter.atTop (nhds xStar) :=
  centralized_convergence_aux hμ hL hf hsmooth hmin
    (centralizedBB2Iter g α₀ x₀) (centralizedBBStep2 g α₀ (centralizedBB2Iter g α₀ x₀)) x₀
    rfl (centralizedBB2Iter_succ g α₀ x₀) hα_lo hα_hi

/-- Nonnegativity of norm ratios `‖u‖ / ‖v‖` (including under totalized real division
`· / 0 = 0`), refuting any strict `< 0` limit bound. -/
theorem not_norm_div_lt_zero {E : Type*} [NormedAddCommGroup E] (u v : E) :
    ¬ (‖u‖ / ‖v‖ < 0) :=
  not_lt.mpr (div_nonneg (norm_nonneg u) (norm_nonneg v))

/-- Repaired isotropic superlinear convergence corollary: when `μ = L > 0` and `α₀ ≠ 0`, both
centralized BB1 and BB2 reach the exact global minimizer `xStar` in at most two steps
(`x k = xStar` for all `k ≥ 2`) and satisfy the vanishing-factor superlinear error bound. -/
theorem corollary_superlinear_centralized_repaired
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ α₀ : ℝ} {f : E → ℝ} {g : E → E}
    (hμ : 0 < μ) (hf : StrongConvexOn Set.univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad μ f g) {xStar : E}
    (hmin : IsMinOn f Set.univ xStar) (hα₀ : α₀ ≠ 0) (x₀ : E) :
    (∀ k : ℕ, 2 ≤ k → centralizedBB1Iter g α₀ x₀ k = xStar) ∧
      (∀ k : ℕ, 2 ≤ k → centralizedBB2Iter g α₀ x₀ k = xStar) ∧
      (∀ ε : ℕ → ℝ, (∀ k : ℕ, 2 ≤ k → ε k = 0) → ∀ k : ℕ, 2 ≤ k →
        ‖centralizedBB1Iter g α₀ x₀ (k + 1) - xStar‖ ≤
          ε k * ‖centralizedBB1Iter g α₀ x₀ k - xStar‖) ∧
      (∀ ε : ℕ → ℝ, (∀ k : ℕ, 2 ≤ k → ε k = 0) → ∀ k : ℕ, 2 ≤ k →
        ‖centralizedBB2Iter g α₀ x₀ (k + 1) - xStar‖ ≤
          ε k * ‖centralizedBB2Iter g α₀ x₀ k - xStar‖) := by
  have h1 : ∀ k : ℕ, 2 ≤ k → centralizedBB1Iter g α₀ x₀ k = xStar := fun k hk ↦
    Optimization.bbLongSeq_eq_of_strongConvex_eq_smooth hμ hf hsmooth hmin hα₀ x₀ hk
  have h2 : ∀ k : ℕ, 2 ≤ k → centralizedBB2Iter g α₀ x₀ k = xStar := fun k hk ↦
    Optimization.bbShortSeq_eq_of_strongConvex_eq_smooth hμ hf hsmooth hmin hα₀ x₀ hk
  refine ⟨h1, h2, fun ε _ k hk ↦ ?_, fun ε _ k hk ↦ ?_⟩
  · rw [h1 (k + 1) (by omega), h1 k hk, sub_self, norm_zero, mul_zero]
  · rw [h2 (k + 1) (by omega), h2 k hk, sub_self, norm_zero, mul_zero]

/-- Isotropic quadratic example `f(x) = (1 / 2) * ‖x‖ ^ 2` (`g = id`, `μ = L = 1`, `xStar = 0`,
`ContDiff ℝ 2 f`): both `centralizedBB1Iter` and `centralizedBB2Iter` terminate at `0` for all
`k ≥ 2` whenever `α₀ ≠ 0`. -/
theorem example_superlinear_quadratic
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {α₀ : ℝ} (hα₀ : α₀ ≠ 0) (x₀ : E) :
    ContDiff ℝ 2 (fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) ∧
      StrongConvexOn Set.univ 1 (fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) ∧
      TauCeti.HasLipschitzGrad 1 (fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) id ∧
      IsMinOn (fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) Set.univ 0 ∧
      (∀ k : ℕ, 2 ≤ k → centralizedBB1Iter id α₀ x₀ k = 0) ∧
      (∀ k : ℕ, 2 ≤ k → centralizedBB2Iter id α₀ x₀ k = 0) := by
  have hC2 : ContDiff ℝ 2 (fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) := by
    have heq : (fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) = fun x : E ↦ (1 / 2 : ℝ) * ⟪x, x⟫_ℝ := by
      ext x
      rw [real_inner_self_eq_norm_sq]
    rw [heq]
    exact (contDiff_const.mul (contDiff_id.inner ℝ contDiff_id)).of_le le_top
  have hsc : StrongConvexOn Set.univ 1 (fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) :=
    TauCeti.strongConvexOn_half_mul_norm_sq 1
  have hlg : TauCeti.HasLipschitzGrad 1 (fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) id := by
    have heq : (fun x : E ↦ ‖x‖ ^ 2 / 2) = fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 := by
      ext x
      ring
    simpa [heq] using (TauCeti.hasLipschitzGrad_half_norm_sq (E := E))
  have hmin : IsMinOn (fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) Set.univ 0 := by
    intro y _
    change (1 / 2 : ℝ) * ‖(0 : E)‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖y‖ ^ 2
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    positivity
  obtain ⟨h1, h2, _⟩ := corollary_superlinear_centralized_repaired zero_lt_one hsc hlg hmin hα₀ x₀
  exact ⟨hC2, hsc, hlg, hmin, h1, h2⟩

private lemma fin2_inner_eq (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private lemma fin2_norm_sq_eq (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, fin2_inner_eq, sq, sq]

private lemma fin2_ext_ofLp {u v : EuclideanSpace ℝ (Fin 2)}
    (h0 : u.ofLp 0 = v.ofLp 0) (h1 : u.ofLp 1 = v.ofLp 1) : u = v := by
  apply WithLp.ofLp_injective 2
  ext i
  fin_cases i <;> assumption

open scoped MatrixOrder

/-- Joint intended-domain non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` with
`A = diag(1, 2)`, `μ = 1 < L = 2`, `α₀ = 2 / 3`, and `x₀ = (1, 0)`:
verifies `ContDiff ℝ 2`, `StrongConvexOn`, `HasLipschitzGrad`, `IsMinOn`, safeguarded BB
trajectories in `[1 / L, bbStepUpperBound μ L]` with `StrictSecantCurvature`,
`BoundedDecisionSet`, `BoundedIterates`, `BoundedGradients`, exact BB step sizes
`α₁(k + 1) = α₂(k + 1) = 1 ∈ [1 / L, 1 / μ]`, and an oblique unsafeguarded BB1 trajectory
satisfying `1 / L ≤ α₁(k) ≤ bbStepUpperBound μ L` and `StrictSecantCurvature` for all `k`. -/
theorem centralized_bb_nonvacuity_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦ (1 / 2 : ℝ) * ⟪q, A.toEuclideanLin q⟫_ℝ
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := A.toEuclideanLin
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let xObl : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1 / 2]
    let xSafe : ℕ → EuclideanSpace ℝ (Fin 2) := Optimization.gradStepSeq g (fun _ ↦ 2 / 3) x₀
    let αSafe : ℕ → ℝ := fun k ↦
      min (max (centralizedBBStep1 g (2 / 3) xSafe k) (1 / 2)) (bbStepUpperBound 1 2)
    (1 : ℝ) < 2 ∧
      ContDiff ℝ 2 f ∧
      StrongConvexOn Set.univ 1 f ∧
      TauCeti.HasLipschitzGrad 2 f g ∧
      IsMinOn f Set.univ 0 ∧
      (∀ k : ℕ, xSafe (k + 1) = xSafe k - αSafe k • g (xSafe k)) ∧
      (∀ k : ℕ, 1 / 2 ≤ αSafe k ∧ αSafe k ≤ bbStepUpperBound 1 2) ∧
      (∀ k : ℕ,
        centralizedBBStep1 g (2 / 3) xSafe (k + 1) = 1 ∧
        centralizedBBStep2 g (2 / 3) xSafe (k + 1) = 1 ∧
        (1 / 2 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 / 1) ∧
      StrictSecantCurvature g xSafe ∧
      BoundedDecisionSet (Set.range xSafe) ∧
      BoundedIterates xSafe 1 ∧
      BoundedGradients g xSafe 2 ∧
      centralizedBBStep1 g (2 / 3) (centralizedBB1Iter g (2 / 3) x₀) 1 = 1 ∧
      centralizedBBStep2 g (2 / 3) (centralizedBB2Iter g (2 / 3) x₀) 1 = 1 ∧
      (∀ k : ℕ,
        1 / 2 ≤ centralizedBBStep1 g (2 / 3) (centralizedBB1Iter g (2 / 3) xObl) k ∧
        centralizedBBStep1 g (2 / 3) (centralizedBB1Iter g (2 / 3) xObl) k ≤
          bbStepUpperBound 1 2) ∧
      StrictSecantCurvature g (centralizedBB1Iter g (2 / 3) xObl) := by
  intro A f g x₀ xObl xSafe αSafe
  have hA_pd : A.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have h1A : (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ A := by
    rw [Matrix.le_iff, show A - (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.diagonal ![0, 1] by ext i j; fin_cases i <;> fin_cases j <;> simp [A]; norm_num]
    exact Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hA2 : A ≤ (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [Matrix.le_iff, show (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A =
      Matrix.diagonal ![1, 0] by ext i j; fin_cases i <;> fin_cases j <;> simp [A]; norm_num]
    exact Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hC2 : ContDiff ℝ 2 f := by
    let gCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      A.toEuclideanLin.toContinuousLinearMap
    have heq : f = fun q : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ⟪q, gCLM q⟫_ℝ := rfl
    rw [heq]
    exact (contDiff_const.mul (contDiff_id.inner ℝ gCLM.contDiff)).of_le le_top
  have hf_eq : f = Optimization.quadObj A 0 := by
    ext q
    simp [f, Optimization.quadObj_def]
  have hsc : StrongConvexOn Set.univ 1 f := by
    rw [hf_eq]
    exact Optimization.strongConvexOn_quadObj h1A 0
  have hlg : TauCeti.HasLipschitzGrad 2 f g := by
    rw [hf_eq]
    have hraw := Optimization.hasLipschitzGrad_quadObj (by norm_num) hA_pd.posSemidef hA2 0
    have hgeq : (fun q : EuclideanSpace ℝ (Fin 2) ↦ A.toEuclideanLin q - 0) = g := by
      ext q
      simp [g]
    rwa [hgeq] at hraw
  have hmin : IsMinOn f Set.univ 0 := by
    rw [hf_eq, Optimization.isMinOn_quadObj_iff_eq hA_pd 0 0]
    simp
  have hg_apply : ∀ (u v : ℝ),
      g (WithLp.toLp 2 ![u, v]) = WithLp.toLp 2 ![u, 2 * v] := fun u v ↦ by
    refine fin2_ext_ofLp ?_ ?_ <;>
      simp [g, A, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hxSafe_formula : ∀ k : ℕ, xSafe k = WithLp.toLp 2 ![(1 / 3 : ℝ) ^ k, 0] := by
    intro k
    induction k with
    | zero =>
      refine fin2_ext_ofLp (by simp [xSafe, x₀]) (by simp [xSafe, x₀])
    | succ k ih =>
      dsimp only [xSafe]
      rw [Optimization.gradStepSeq_succ]
      change xSafe k - (2 / 3 : ℝ) • g (xSafe k) = _
      rw [ih, hg_apply]
      refine fin2_ext_ofLp ?_ ?_
      · simp only [PiLp.sub_apply, PiLp.smul_apply, Matrix.cons_val_zero, smul_eq_mul]
        ring
      · simp
  have hBB_safe : ∀ k : ℕ,
      centralizedBBStep1 g (2 / 3) xSafe (k + 1) = 1 ∧
      centralizedBBStep2 g (2 / 3) xSafe (k + 1) = 1 := fun k ↦ by
    have hpow_ne : (1 / 3 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    rw [centralizedBBStep1_succ, centralizedBBStep2_succ,
      centralizedStepDev_apply, centralizedGradDev_apply,
      hxSafe_formula (k + 1), hxSafe_formula k, hg_apply, hg_apply,
      Optimization.bbStepLong_def, Optimization.bbStepShort_def,
      fin2_norm_sq_eq, fin2_norm_sq_eq, fin2_inner_eq]
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    have hs_ne : (1 / 3 : ℝ) ^ (k + 1) - (1 / 3 : ℝ) ^ k ≠ 0 := by
      rw [pow_succ']
      intro h0
      exact hpow_ne (by linarith)
    have hsq_ne : ((1 / 3 : ℝ) ^ (k + 1) - (1 / 3 : ℝ) ^ k) ^ 2 ≠ 0 := pow_ne_zero 2 hs_ne
    refine ⟨?_, ?_⟩ <;>
    · rw [← sq, div_self hsq_ne]
  have hαSafe_eq : ∀ k : ℕ, αSafe k = 2 / 3 := fun k ↦ by
    dsimp only [αSafe]
    rw [bbStepUpperBound_def]
    cases k with
    | zero =>
      rw [centralizedBBStep1_zero]
      norm_num
    | succ k =>
      rw [(hBB_safe k).1]
      norm_num
  have hxSafe_succ : ∀ k : ℕ, xSafe (k + 1) = xSafe k - αSafe k • g (xSafe k) := fun k ↦ by
    rw [hαSafe_eq k]
    exact Optimization.gradStepSeq_succ g (fun _ ↦ 2 / 3) x₀ k
  have hαSafe_mem : ∀ k : ℕ, 1 / 2 ≤ αSafe k ∧ αSafe k ≤ bbStepUpperBound 1 2 := fun k ↦ by
    rw [hαSafe_eq k, bbStepUpperBound_def]
    norm_num
  have hxSafe_ne : ∀ k : ℕ, xSafe (k + 1) ≠ xSafe k := fun k heq ↦ by
    have h0 : (xSafe (k + 1)).ofLp 0 = (xSafe k).ofLp 0 := congrArg (fun z ↦ z.ofLp 0) heq
    rw [hxSafe_formula (k + 1), hxSafe_formula k] at h0
    simp only [Matrix.cons_val_zero, pow_succ'] at h0
    have hpow_ne : (1 / 3 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    exact hpow_ne (by linarith)
  have hcurv_safe : StrictSecantCurvature g xSafe :=
    strictSecantCurvature_of_strongConvex zero_lt_one hsc hlg.hasFDerivAt hxSafe_ne
  have hxSafe_norm : ∀ k : ℕ, ‖xSafe k‖ ≤ 1 := fun k ↦ by
    have hsq : ‖xSafe k‖ ^ 2 ≤ 1 ^ 2 := by
      rw [hxSafe_formula k, fin2_norm_sq_eq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, one_pow, ← pow_mul]
      exact pow_le_one₀ (by positivity) (by norm_num)
    exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).1 hsq
  have hbd_set : BoundedDecisionSet (Set.range xSafe) :=
    (boundedDecisionSet_iff_exists_norm_le _).mpr
      ⟨1, zero_le_one, by rintro _ ⟨k, rfl⟩; exact hxSafe_norm k⟩
  have hbd_iter : BoundedIterates xSafe 1 := hxSafe_norm
  have hbd_grad : BoundedGradients g xSafe 2 := fun k ↦ by
    have hg0 : g 0 = 0 := hlg.grad_eq_zero_of_isMin hmin
    calc ‖g (xSafe k)‖ = ‖g (xSafe k) - g 0‖ := by rw [hg0, sub_zero]
      _ ≤ 2 * ‖xSafe k - 0‖ := hlg.lipschitz (xSafe k) 0
      _ = 2 * ‖xSafe k‖ := by rw [sub_zero]
      _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left (hxSafe_norm k) (by norm_num)
      _ = 2 := mul_one 2
  have hx0_bb1_1 : centralizedBBStep1 g (2 / 3) (centralizedBB1Iter g (2 / 3) x₀) 1 = 1 := by
    rw [centralizedBBStep1_succ, centralizedStepDev_apply, centralizedGradDev_apply,
      centralizedBB1Iter_zero, centralizedBB1Iter_succ, centralizedBB1Iter_zero,
      centralizedBBStep1_zero]
    simp only [x₀]
    rw [hg_apply, Optimization.bbStepLong_def, fin2_norm_sq_eq, fin2_inner_eq]
    have h13 : WithLp.toLp 2 ![(1 : ℝ), 0] - (2 / 3 : ℝ) • WithLp.toLp 2 ![(1 : ℝ), 2 * 0] =
        WithLp.toLp 2 ![1 / 3, 0] := by
      refine fin2_ext_ofLp (by simp; norm_num) (by simp)
    rw [h13, hg_apply]
    simp
    norm_num
  have hx0_bb2_1 : centralizedBBStep2 g (2 / 3) (centralizedBB2Iter g (2 / 3) x₀) 1 = 1 := by
    rw [centralizedBBStep2_succ, centralizedStepDev_apply, centralizedGradDev_apply,
      centralizedBB2Iter_zero, centralizedBB2Iter_succ, centralizedBB2Iter_zero,
      centralizedBBStep2_zero]
    simp only [x₀]
    rw [hg_apply, Optimization.bbStepShort_def, fin2_inner_eq, fin2_norm_sq_eq]
    have h13 : WithLp.toLp 2 ![(1 : ℝ), 0] - (2 / 3 : ℝ) • WithLp.toLp 2 ![(1 : ℝ), 2 * 0] =
        WithLp.toLp 2 ![1 / 3, 0] := by
      refine fin2_ext_ofLp (by simp; norm_num) (by simp)
    rw [h13, hg_apply]
    simp
    norm_num
  have hxObl_inv : ∀ k : ℕ,
      centralizedBB1Iter g (2 / 3) xObl k =
        WithLp.toLp 2 ![(1 / 3 : ℝ) ^ k, (-1 / 3 : ℝ) ^ k / 2] ∧
      centralizedBBStep1 g (2 / 3) (centralizedBB1Iter g (2 / 3) xObl) k = 2 / 3 := by
    intro k
    induction k with
    | zero =>
      refine ⟨fin2_ext_ofLp (by simp [xObl]) (by simp [xObl]),
        centralizedBBStep1_zero _ _ _⟩
    | succ k ih =>
      rcases ih with ⟨ihx, ihα⟩
      have hx_succ : centralizedBB1Iter g (2 / 3) xObl (k + 1) =
          WithLp.toLp 2 ![(1 / 3 : ℝ) ^ (k + 1), (-1 / 3 : ℝ) ^ (k + 1) / 2] := by
        rw [centralizedBB1Iter_succ, ihx, ihα, hg_apply]
        refine fin2_ext_ofLp ?_ ?_
        · simp only [PiLp.sub_apply, PiLp.smul_apply, Matrix.cons_val_zero, smul_eq_mul]
          ring
        · simp only [PiLp.sub_apply, PiLp.smul_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
            smul_eq_mul]
          ring
      refine ⟨hx_succ, ?_⟩
      rw [centralizedBBStep1_succ, centralizedStepDev_apply, centralizedGradDev_apply,
        hx_succ, ihx, hg_apply, hg_apply, Optimization.bbStepLong_def,
        fin2_norm_sq_eq, fin2_inner_eq]
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hpos : (0 : ℝ) < (1 / 9 : ℝ) ^ k := pow_pos (by norm_num) k
      have hnum :
          ((1 / 3 : ℝ) ^ (k + 1) - (1 / 3 : ℝ) ^ k) ^ 2 +
            ((-1 / 3 : ℝ) ^ (k + 1) / 2 - (-1 / 3 : ℝ) ^ k / 2) ^ 2 =
          (8 / 9 : ℝ) * (1 / 9 : ℝ) ^ k := by
        have h1 : (1 / 3 : ℝ) ^ (k + 1) - (1 / 3 : ℝ) ^ k = -(2 / 3) * (1 / 3 : ℝ) ^ k := by ring
        have h2 : (-1 / 3 : ℝ) ^ (k + 1) / 2 - (-1 / 3 : ℝ) ^ k / 2 =
            -(2 / 3) * (-1 / 3 : ℝ) ^ k := by ring
        rw [h1, h2, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm k 2, pow_mul, pow_mul]
        norm_num
        ring
      have hden :
          ((1 / 3 : ℝ) ^ (k + 1) - (1 / 3 : ℝ) ^ k) *
              ((1 / 3 : ℝ) ^ (k + 1) - (1 / 3 : ℝ) ^ k) +
            ((-1 / 3 : ℝ) ^ (k + 1) / 2 - (-1 / 3 : ℝ) ^ k / 2) *
              (2 * ((-1 / 3 : ℝ) ^ (k + 1) / 2) - 2 * ((-1 / 3 : ℝ) ^ k / 2)) =
          (12 / 9 : ℝ) * (1 / 9 : ℝ) ^ k := by
        have h1 : (1 / 3 : ℝ) ^ (k + 1) - (1 / 3 : ℝ) ^ k = -(2 / 3) * (1 / 3 : ℝ) ^ k := by ring
        have h2 : (-1 / 3 : ℝ) ^ (k + 1) / 2 - (-1 / 3 : ℝ) ^ k / 2 =
            -(2 / 3) * (-1 / 3 : ℝ) ^ k := by ring
        have h3 : 2 * ((-1 / 3 : ℝ) ^ (k + 1) / 2) - 2 * ((-1 / 3 : ℝ) ^ k / 2) =
            -(4 / 3) * (-1 / 3 : ℝ) ^ k := by ring
        rw [h1, h2, h3]
        have hp1 : (1 / 3 : ℝ) ^ k * (1 / 3 : ℝ) ^ k = (1 / 9 : ℝ) ^ k := by
          rw [← sq, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
        have hp2 : (-1 / 3 : ℝ) ^ k * (-1 / 3 : ℝ) ^ k = (1 / 9 : ℝ) ^ k := by
          rw [← sq, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
        linarith
      rw [hnum, hden]
      field_simp [hpos.ne']
      norm_num
  have hxObl_ne : ∀ k : ℕ,
      centralizedBB1Iter g (2 / 3) xObl (k + 1) ≠ centralizedBB1Iter g (2 / 3) xObl k :=
    fun k heq ↦ by
      have h0 := congrArg (fun z ↦ z.ofLp 0) heq
      rw [(hxObl_inv (k + 1)).1, (hxObl_inv k).1] at h0
      simp only [Matrix.cons_val_zero, pow_succ'] at h0
      have hpow_ne : (1 / 3 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
      exact hpow_ne (by linarith)
  refine ⟨by norm_num, hC2, hsc, hlg, hmin, hxSafe_succ, hαSafe_mem,
    fun k ↦ ⟨(hBB_safe k).1, (hBB_safe k).2, by norm_num, by norm_num⟩,
    hcurv_safe, hbd_set, hbd_iter, hbd_grad, hx0_bb1_1, hx0_bb2_1,
    fun k ↦ ?_, strictSecantCurvature_of_strongConvex zero_lt_one hsc hlg.hasFDerivAt hxObl_ne⟩
  rw [(hxObl_inv k).2, bbStepUpperBound_def]
  constructor <;> norm_num

/-- Joint intended-domain non-vacuity witness for `lemma_centralized_bb2` on
`EuclideanSpace ℝ (Fin 2)` with `A = diag(1, 4)`, `μ = 1 < L = 4`, `α₀ = 2 / 5`, and oblique
initial point `x₀ = (8, 1)`: verifies `ContDiff ℝ 2`, `StrongConvexOn`, `HasLipschitzGrad`,
`IsMinOn`, `1 / L ≤ α₂(k) ≤ bbStepUpperBound μ L` for all `k`, `StrictSecantCurvature`,
`BoundedDecisionSet`, `BoundedIterates`, and `BoundedGradients`. -/
theorem centralized_bb2_nonvacuity_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦ (1 / 2 : ℝ) * ⟪q, A.toEuclideanLin q⟫_ℝ
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := A.toEuclideanLin
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![8, 1]
    let x := centralizedBB2Iter g (2 / 5) x₀
    (1 : ℝ) < 4 ∧
      ContDiff ℝ 2 f ∧
      StrongConvexOn Set.univ 1 f ∧
      TauCeti.HasLipschitzGrad 4 f g ∧
      IsMinOn f Set.univ 0 ∧
      (∀ k : ℕ, 1 / 4 ≤ centralizedBBStep2 g (2 / 5) x k ∧
        centralizedBBStep2 g (2 / 5) x k ≤ bbStepUpperBound 1 4) ∧
      StrictSecantCurvature g x ∧
      BoundedDecisionSet (Set.range x) ∧
      BoundedIterates x 9 ∧
      BoundedGradients g x 36 := by
  intro A f g x₀ x
  have hA_pd : A.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have h1A : (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ A := by
    rw [Matrix.le_iff, show A - (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.diagonal ![0, 3] by ext i j; fin_cases i <;> fin_cases j <;> simp [A]; norm_num]
    exact Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hA4 : A ≤ (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [Matrix.le_iff, show (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A =
      Matrix.diagonal ![3, 0] by ext i j; fin_cases i <;> fin_cases j <;> simp [A]; norm_num]
    exact Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hC2 : ContDiff ℝ 2 f := by
    let gCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      A.toEuclideanLin.toContinuousLinearMap
    have heq : f = fun q : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ⟪q, gCLM q⟫_ℝ := rfl
    rw [heq]
    exact (contDiff_const.mul (contDiff_id.inner ℝ gCLM.contDiff)).of_le le_top
  have hf_eq : f = Optimization.quadObj A 0 := by ext q; simp [f, Optimization.quadObj_def]
  have hsc : StrongConvexOn Set.univ 1 f := hf_eq ▸ Optimization.strongConvexOn_quadObj h1A 0
  have hlg : TauCeti.HasLipschitzGrad 4 f g := by
    rw [hf_eq]
    have hraw := Optimization.hasLipschitzGrad_quadObj (by norm_num) hA_pd.posSemidef hA4 0
    have hgeq : (fun q : EuclideanSpace ℝ (Fin 2) ↦ A.toEuclideanLin q - 0) = g := by
      ext q; simp [g]
    rwa [hgeq] at hraw
  have hmin : IsMinOn f Set.univ 0 := by
    rw [hf_eq, Optimization.isMinOn_quadObj_iff_eq hA_pd 0 0]; simp
  have hg_apply : ∀ (u v : ℝ),
      g (WithLp.toLp 2 ![u, v]) = WithLp.toLp 2 ![u, 4 * v] := fun u v ↦ by
    refine fin2_ext_ofLp ?_ ?_ <;>
      simp [g, A, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hx_inv : ∀ k : ℕ,
      x k = WithLp.toLp 2 ![8 * (3 / 5 : ℝ) ^ k, (-3 / 5 : ℝ) ^ k] ∧
      centralizedBBStep2 g (2 / 5) x k = 2 / 5 := by
    intro k
    induction k with
    | zero =>
      refine ⟨fin2_ext_ofLp (by simp [x, x₀]) (by simp [x, x₀]), centralizedBBStep2_zero _ _ _⟩
    | succ k ih =>
      rcases ih with ⟨ihx, ihα⟩
      have hx_succ : x (k + 1) =
          WithLp.toLp 2 ![8 * (3 / 5 : ℝ) ^ (k + 1), (-3 / 5 : ℝ) ^ (k + 1)] := by
        dsimp only [x] at ihx ihα ⊢
        rw [centralizedBB2Iter_succ, ihx, ihα, hg_apply]
        refine fin2_ext_ofLp ?_ ?_
        · simp only [PiLp.sub_apply, PiLp.smul_apply, Matrix.cons_val_zero, smul_eq_mul]; ring
        · simp only [PiLp.sub_apply, PiLp.smul_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
            smul_eq_mul]; ring
      refine ⟨hx_succ, ?_⟩
      rw [centralizedBBStep2_succ, centralizedStepDev_apply, centralizedGradDev_apply,
        hx_succ, ihx, hg_apply, hg_apply, Optimization.bbStepShort_def,
        fin2_inner_eq, fin2_norm_sq_eq]
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hpos : (0 : ℝ) < (9 / 25 : ℝ) ^ k := pow_pos (by norm_num) k
      have h1 : 8 * (3 / 5 : ℝ) ^ (k + 1) - 8 * (3 / 5 : ℝ) ^ k = -(16 / 5) * (3 / 5 : ℝ) ^ k := by
        ring
      have h2 : (-3 / 5 : ℝ) ^ (k + 1) - (-3 / 5 : ℝ) ^ k = -(8 / 5) * (-3 / 5 : ℝ) ^ k := by
        ring
      have h3 : 4 * (-3 / 5 : ℝ) ^ (k + 1) - 4 * (-3 / 5 : ℝ) ^ k =
          -(32 / 5) * (-3 / 5 : ℝ) ^ k := by ring
      have hp1 : (3 / 5 : ℝ) ^ k * (3 / 5 : ℝ) ^ k = (9 / 25 : ℝ) ^ k := by
        rw [← sq, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
      have hp2 : (-3 / 5 : ℝ) ^ k * (-3 / 5 : ℝ) ^ k = (9 / 25 : ℝ) ^ k := by
        rw [← sq, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
      have hnum : (8 * (3 / 5 : ℝ) ^ (k + 1) - 8 * (3 / 5 : ℝ) ^ k) *
            (8 * (3 / 5 : ℝ) ^ (k + 1) - 8 * (3 / 5 : ℝ) ^ k) +
          ((-3 / 5 : ℝ) ^ (k + 1) - (-3 / 5 : ℝ) ^ k) *
            (4 * (-3 / 5 : ℝ) ^ (k + 1) - 4 * (-3 / 5 : ℝ) ^ k) =
          (512 / 25 : ℝ) * (9 / 25 : ℝ) ^ k := by rw [h1, h2, h3]; linarith
      have hden : (8 * (3 / 5 : ℝ) ^ (k + 1) - 8 * (3 / 5 : ℝ) ^ k) ^ 2 +
          (4 * (-3 / 5 : ℝ) ^ (k + 1) - 4 * (-3 / 5 : ℝ) ^ k) ^ 2 =
          (1280 / 25 : ℝ) * (9 / 25 : ℝ) ^ k := by
        rw [h1, h3, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm k 2, pow_mul, pow_mul]
        norm_num; ring
      rw [hnum, hden]; field_simp [hpos.ne']; norm_num
  have hx_ne : ∀ k : ℕ, x (k + 1) ≠ x k := fun k heq ↦ by
    have h0 := congrArg (fun z ↦ z.ofLp 0) heq
    rw [(hx_inv (k + 1)).1, (hx_inv k).1] at h0
    simp only [Matrix.cons_val_zero, pow_succ'] at h0
    exact (pow_ne_zero k (by norm_num : (3 / 5 : ℝ) ≠ 0)) (by linarith)
  have hx_norm : ∀ k : ℕ, ‖x k‖ ≤ 9 := fun k ↦ by
    have hsq : ‖x k‖ ^ 2 ≤ 9 ^ 2 := by
      rw [(hx_inv k).1, fin2_norm_sq_eq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow]
      have hp1 : ((3 / 5 : ℝ) ^ k) ^ 2 = (9 / 25 : ℝ) ^ k := by
        rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
      have hp2 : ((-3 / 5 : ℝ) ^ k) ^ 2 = (9 / 25 : ℝ) ^ k := by
        rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
      have hle : (9 / 25 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      rw [hp1, hp2]; norm_num at hle ⊢; nlinarith
    exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1 hsq
  have hbd_set : BoundedDecisionSet (Set.range x) :=
    (boundedDecisionSet_iff_exists_norm_le _).mpr
      ⟨9, by norm_num, by rintro _ ⟨k, rfl⟩; exact hx_norm k⟩
  have hbd_grad : BoundedGradients g x 36 := fun k ↦ by
    have hg0 : g 0 = 0 := hlg.grad_eq_zero_of_isMin hmin
    calc ‖g (x k)‖ = ‖g (x k) - g 0‖ := by rw [hg0, sub_zero]
      _ ≤ 4 * ‖x k - 0‖ := hlg.lipschitz (x k) 0
      _ = 4 * ‖x k‖ := by rw [sub_zero]
      _ ≤ 4 * 9 := mul_le_mul_of_nonneg_left (hx_norm k) (by norm_num)
      _ = 36 := by norm_num
  refine ⟨by norm_num, hC2, hsc, hlg, hmin, fun k ↦ ?_,
    strictSecantCurvature_of_strongConvex zero_lt_one hsc hlg.hasFDerivAt hx_ne,
    hbd_set, hx_norm, hbd_grad⟩
  rw [(hx_inv k).2, bbStepUpperBound_def]
  constructor <;> norm_num

end ConvergenceTheorems

end Papers.arxiv_2206_09285

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonid Berezansky, Elena Braverman,
   "Exponential stability for a system of second and first order delay differential equations",
   arXiv:2206.05792, https://arxiv.org/abs/2206.05792, DOI:
   https://doi.org/10.1016/j.aml.2022.108127. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_05792.Defs
public import Papers.arxiv_2206_05792.Theorem31
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Fin.VecNotation

/-!
# Example 3.1 (`(4.1)–(4.2)`) for Berezansky–Braverman (`arXiv:2206.05792`)

Formalization of **Example 3.1** (`\section{Example and Discussion}`, `(4.1)–(4.2)`,
`main.tex:435–486`), verifying that the coupled system
$$
\ddot{x}(t) + (1 + 0.01|\sin t|)\dot{x}(t - 0.1|\sin(3t)|) +
  (0.2 + 0.05|\cos t|)x(t - 0.1|\cos(3t)|) - 0.1\sin(10t) u(t - 8\sin^2(5t)) = 0,
$$
$$
\dot{u}(t) + (0.2 + 0.1|\cos(2t)|) u(t - 0.1\sin^2 t) + 0.1\cos(t) x(t - 5\cos^2(3t)) = 0
$$
is admissible, satisfies `Theorem31Bounds` at `t₀ = 0`, has stability matrix dominated entrywise
by `\tilde{A}` (`example41UpperMatrix`), satisfies `r(A) ≤ r(\tilde{A}) < 1` (proved rigorously via
the positive subinvariant vector `w = (1, 0.6, 1, 0.6, 0.3)`), and is therefore uniformly
exponentially stable by Theorem 2.1 (`theorem31_uniformExpStable`).
-/

public section

namespace Papers.arxiv_2206_05792

open MeasureTheory Set
open scoped Matrix

/-! ### 1. Coupled System `(4.1)–(4.2)` and Domination Matrix `\tilde{A}` -/

/-- The coupled second-order and first-order delay differential system `(4.1)–(4.2)` from
Example 3.1 (`main.tex:437–456`). -/
noncomputable def example41Eq : CoupledDelayEq where
  a₁ := fun t ↦ 1 + (1 / 100 : ℝ) * |Real.sin t|
  a₂ := fun t ↦ (1 / 5 : ℝ) + (1 / 20 : ℝ) * |Real.cos t|
  a₃ := fun t ↦ -(1 / 10 : ℝ) * Real.sin (10 * t)
  b₁ := fun t ↦ (1 / 5 : ℝ) + (1 / 10 : ℝ) * |Real.cos (2 * t)|
  b₂ := fun t ↦ (1 / 10 : ℝ) * Real.cos t
  h₁ := fun t ↦ t - (1 / 10 : ℝ) * |Real.sin (3 * t)|
  h₂ := fun t ↦ t - (1 / 10 : ℝ) * |Real.cos (3 * t)|
  h₃ := fun t ↦ t - 8 * (Real.sin (5 * t)) ^ 2
  g₁ := fun t ↦ t - (1 / 10 : ℝ) * (Real.sin t) ^ 2
  g₂ := fun t ↦ t - 5 * (Real.cos (3 * t)) ^ 2
  τ₁ := 1 / 10
  τ₂ := 1 / 10
  τ₃ := 8
  σ₁ := 1 / 10
  σ₂ := 5

/-- Definitional unfolding of `example41Eq`. -/
theorem example41Eq_def :
    example41Eq =
      { a₁ := fun t ↦ 1 + (1 / 100 : ℝ) * |Real.sin t|,
        a₂ := fun t ↦ (1 / 5 : ℝ) + (1 / 20 : ℝ) * |Real.cos t|,
        a₃ := fun t ↦ -(1 / 10 : ℝ) * Real.sin (10 * t),
        b₁ := fun t ↦ (1 / 5 : ℝ) + (1 / 10 : ℝ) * |Real.cos (2 * t)|,
        b₂ := fun t ↦ (1 / 10 : ℝ) * Real.cos t,
        h₁ := fun t ↦ t - (1 / 10 : ℝ) * |Real.sin (3 * t)|,
        h₂ := fun t ↦ t - (1 / 10 : ℝ) * |Real.cos (3 * t)|,
        h₃ := fun t ↦ t - 8 * (Real.sin (5 * t)) ^ 2,
        g₁ := fun t ↦ t - (1 / 10 : ℝ) * (Real.sin t) ^ 2,
        g₂ := fun t ↦ t - 5 * (Real.cos (3 * t)) ^ 2,
        τ₁ := 1 / 10, τ₂ := 1 / 10, τ₃ := 8, σ₁ := 1 / 10, σ₂ := 5 } := by
  rfl

/-- Explicit upper-bound matrix `\tilde{A}` (`main.tex:469–475`) dominating `stabilityMatrix 0`
for system `(4.1)–(4.2)`. -/
noncomputable def example41UpperMatrix : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of
    ![![0, 1 / 10, 101 / 200, 1 / 2, 0],
      ![1 / 4, 0, 1 / 10, 1 / 10, 0],
      ![1 / 4, 101 / 100, 0, 1 / 10, 0],
      ![1 / 2, 0, 0, 0, 1 / 10],
      ![1 / 10, 0, 0, 3 / 10, 0]]

/-- Definitional unfolding of `example41UpperMatrix`. -/
theorem example41UpperMatrix_def :
    example41UpperMatrix =
      Matrix.of
        ![![0, 1 / 10, 101 / 200, 1 / 2, 0],
          ![1 / 4, 0, 1 / 10, 1 / 10, 0],
          ![1 / 4, 101 / 100, 0, 1 / 10, 0],
          ![1 / 2, 0, 0, 0, 1 / 10],
          ![1 / 10, 0, 0, 3 / 10, 0]] := by
  rfl

private lemma sin_sq_le_one (x : ℝ) : (Real.sin x) ^ 2 ≤ 1 := by
  have h := Real.abs_sin_le_one x
  have hsq : |Real.sin x| ^ 2 ≤ 1 ^ 2 := by nlinarith [abs_nonneg (Real.sin x)]
  simpa only [sq_abs, one_pow] using hsq

private lemma cos_sq_le_one (x : ℝ) : (Real.cos x) ^ 2 ≤ 1 := by
  have h := Real.abs_cos_le_one x
  have hsq : |Real.cos x| ^ 2 ≤ 1 ^ 2 := by nlinarith [abs_nonneg (Real.cos x)]
  simpa only [sq_abs, one_pow] using hsq

/-! ### 2. Admissibility, Coefficient Bounds, Matrix Domination, and Exponential Stability -/

/-- System `(4.1)–(4.2)` satisfies standing assumption `(a1)` (`example41Eq.IsAdmissible`). -/
theorem example41Eq_isAdmissible : example41Eq.IsAdmissible := by
  refine (example41Eq.isAdmissible_iff).mpr
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [example41Eq]
    refine memLp_top_of_bound (Continuous.aestronglyMeasurable (by fun_prop)) (101 / 100)
      (Filter.Eventually.of_forall fun t ↦ ?_)
    have hs := Real.abs_sin_le_one t
    have hnn : 0 ≤ 1 + (1 / 100 : ℝ) * |Real.sin t| := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    linarith
  · dsimp only [example41Eq]
    refine memLp_top_of_bound (Continuous.aestronglyMeasurable (by fun_prop)) (1 / 4)
      (Filter.Eventually.of_forall fun t ↦ ?_)
    have hc := Real.abs_cos_le_one t
    have hnn : 0 ≤ (1 / 5 : ℝ) + (1 / 20 : ℝ) * |Real.cos t| := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    linarith
  · dsimp only [example41Eq]
    refine memLp_top_of_bound (Continuous.aestronglyMeasurable (by fun_prop)) (1 / 10)
      (Filter.Eventually.of_forall fun t ↦ ?_)
    have hs := Real.abs_sin_le_one (10 * t)
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10)]
    linarith
  · dsimp only [example41Eq]
    refine memLp_top_of_bound (Continuous.aestronglyMeasurable (by fun_prop)) (3 / 10)
      (Filter.Eventually.of_forall fun t ↦ ?_)
    have hc := Real.abs_cos_le_one (2 * t)
    have hnn : 0 ≤ (1 / 5 : ℝ) + (1 / 10 : ℝ) * |Real.cos (2 * t)| := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    linarith
  · dsimp only [example41Eq]
    refine memLp_top_of_bound (Continuous.aestronglyMeasurable (by fun_prop)) (1 / 10)
      (Filter.Eventually.of_forall fun t ↦ ?_)
    have hc := Real.abs_cos_le_one t
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10)]
    linarith
  · exact Continuous.aemeasurable (by dsimp only [example41Eq]; fun_prop)
  · exact Continuous.aemeasurable (by dsimp only [example41Eq]; fun_prop)
  · exact Continuous.aemeasurable (by dsimp only [example41Eq]; fun_prop)
  · exact Continuous.aemeasurable (by dsimp only [example41Eq]; fun_prop)
  · exact Continuous.aemeasurable (by dsimp only [example41Eq]; fun_prop)
  · intro t _
    have hs := Real.abs_sin_le_one (3 * t)
    dsimp only [example41Eq]
    constructor <;> linarith [abs_nonneg (Real.sin (3 * t))]
  · intro t _
    have hc := Real.abs_cos_le_one (3 * t)
    dsimp only [example41Eq]
    constructor <;> linarith [abs_nonneg (Real.cos (3 * t))]
  · intro t _
    have hs := sin_sq_le_one (5 * t)
    dsimp only [example41Eq]
    constructor <;> linarith [sq_nonneg (Real.sin (5 * t))]
  · intro t _
    have hs := sin_sq_le_one t
    dsimp only [example41Eq]
    constructor <;> linarith [sq_nonneg (Real.sin t)]
  · intro t _
    have hc := cos_sq_le_one (3 * t)
    dsimp only [example41Eq]
    constructor <;> linarith [sq_nonneg (Real.cos (3 * t))]

/-- Uniform coefficient bounds (`α₁ = 1, A₁ = 1.01, α₂ = 0.2, A₂ = 0.25, A₃ = 0.1, β₁ = 0.2,
B₁ = 0.3, B₂ = 0.1`, `α₁² = 1 ≥ 4 A₂`) for system `(4.1)–(4.2)` at `t₀ = 0`. -/
theorem example41Eq_bounds :
    Theorem31Bounds example41Eq 0 1 (101 / 100) (1 / 5) (1 / 4) (1 / 10)
      (1 / 5) (3 / 10) (1 / 10) := by
  refine (theorem31Bounds_iff ..).mpr ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro t _
  have hs1 := Real.abs_sin_le_one t
  have hc1 := Real.abs_cos_le_one t
  have hs10 := Real.abs_sin_le_one (10 * t)
  have hc2 := Real.abs_cos_le_one (2 * t)
  dsimp only [example41Eq]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_⟩
  · linarith [abs_nonneg (Real.sin t)]
  · linarith
  · linarith [abs_nonneg (Real.cos t)]
  · linarith
  · rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10)]; linarith
  · linarith [abs_nonneg (Real.cos (2 * t))]
  · linarith
  · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10)]; linarith

/-- Entrywise domination `0 ≤ stabilityMatrix 0 example41Eq ≤ example41UpperMatrix`
(`main.tex:467–476`). -/
theorem stabilityMatrix_example41Eq_le :
    ∀ i j : Fin 5, stabilityMatrix 0 example41Eq i j ≤ example41UpperMatrix i j := by
  have heq := example41Eq_isAdmissible
  have hb := example41Eq_bounds
  have h1 := hb.essSupOn_a₁_le
  have h2 := hb.essSupOn_a₂_le
  have h3 := hb.essSupOn_a₃_le
  have hb1 := hb.essSupOn_b₁_le
  have hb2 := hb.essSupOn_b₂_le
  have h12 : essSupOn (Ici 0) (example41Eq.a₁ / example41Eq.a₂) ≤ 101 / 20 :=
    (hb.essSupOn_a₁_div_a₂_le heq le_rfl).trans (by norm_num)
  have h21 : essSupOn (Ici 0) (example41Eq.a₂ / example41Eq.a₁) ≤ 1 / 4 :=
    (hb.essSupOn_a₂_div_a₁_le heq le_rfl).trans (by norm_num)
  have h31 : essSupOn (Ici 0) (example41Eq.a₃ / example41Eq.a₁) ≤ 1 / 10 :=
    (hb.essSupOn_a₃_div_a₁_le heq le_rfl).trans (by norm_num)
  have h32 : essSupOn (Ici 0) (example41Eq.a₃ / example41Eq.a₂) ≤ 1 / 2 :=
    (hb.essSupOn_a₃_div_a₂_le heq le_rfl).trans (by norm_num)
  have hb21 : essSupOn (Ici 0) (example41Eq.b₂ / example41Eq.b₁) ≤ 1 / 2 :=
    (hb.essSupOn_b₂_div_b₁_le heq le_rfl).trans (by norm_num)
  have h02 : example41Eq.τ₁ * essSupOn (Ici 0) (example41Eq.a₁ / example41Eq.a₂) ≤ 101 / 200 := by
    have hτ₁ : example41Eq.τ₁ = 1 / 10 := rfl
    rw [hτ₁]
    linarith
  intro i j
  fin_cases i <;> fin_cases j <;> simp [example41UpperMatrix]
  · norm_num [example41Eq]
  · simpa using h02
  · simpa using h32
  · simpa using h21
  · norm_num [example41Eq]
  · simpa using h31
  · simpa using h2
  · simpa using h1
  · simpa using h3
  · simpa using hb21
  · norm_num [example41Eq]
  · simpa using hb2
  · simpa using hb1

/-- Rigorous spectral-radius bound `perronRoot example41UpperMatrix < 1` (`main.tex:482`) proved
via the positive subinvariant weight vector `w = ![1, 3 / 5, 1, 3 / 5, 3 / 10]`, giving
`Ã *ᵥ w = ![0.865, 0.41, 0.916, 0.53, 0.28] < w`. -/
theorem perronRoot_example41UpperMatrix_lt_one :
    Matrix.perronRoot example41UpperMatrix < 1 := by
  have hnn : example41UpperMatrix.IsEntrywiseNonneg := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [example41UpperMatrix]
  let w : Fin 5 → ℝ := ![1, 3 / 5, 1, 3 / 5, 3 / 10]
  refine Matrix.perronRoot_lt_of_exists_pos_mulVec_lt hnn zero_lt_one (w := w) ?_ ?_
  · intro i; fin_cases i <;> norm_num [w]
  · intro i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five,
      example41UpperMatrix, w] <;> norm_num

/-- Monotonicity of the Perron root (`r(A) ≤ r(\tilde{A}) < 1`) for system `(4.1)–(4.2)`
(`main.tex:478–482`). -/
theorem example41Eq_perronRoot_lt_one :
    Matrix.perronRoot (stabilityMatrix 0 example41Eq) < 1 :=
  (Matrix.perronRoot_le_of_entrywise_le
    (example41Eq_isAdmissible.stabilityMatrix_isEntrywiseNonneg 0)
    stabilityMatrix_example41Eq_le).trans_lt perronRoot_example41UpperMatrix_lt_one

/-- **Example 3.1** (`(4.1)–(4.2)`, `main.tex:435–486`): the coupled delay system `(4.1)–(4.2)` is
uniformly exponentially stable. -/
theorem example41Eq_isUniformlyExpStable : IsUniformlyExpStable example41Eq :=
  theorem31_uniformExpStable example41Eq_isAdmissible le_rfl example41Eq_bounds
    example41Eq_perronRoot_lt_one

end Papers.arxiv_2206_05792

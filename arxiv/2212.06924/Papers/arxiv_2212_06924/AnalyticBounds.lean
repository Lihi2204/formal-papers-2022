module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fruzsina J. Agocs, Alex H. Barnett, "An
   Adaptive Spectral Method for Oscillatory Second-Order Linear ODEs with Frequency-Independent
   Cost", arXiv:2212.06924, https://arxiv.org/abs/2212.06924, DOI:
   https://doi.org/10.1137/23m1546609. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_06924.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytic Residual Bounds and Superasymptotic Convergence for Riccati Defect Correction

This module establishes the rigorous complex-analytic residual bounds and superasymptotic error
decay theorem for the Riccati defect-correction iteration `riccatiIter` from Agocs and Barnett
(`arXiv:2212.06924`).

## Main declarations

* `etaTilde₃`, `etaTilde₃_def`, `etaTilde₁`, `etaTilde₁_def`, `etaTilde₂`, `etaTilde₂_def`,
  `riccatiAlpha`, `riccatiAlpha_def`, `riccatiRate`, `riccatiRate_def`: modified amplitude and
  variation bounds `η̃₁`, `η̃₂`, `η̃₃`, superasymptotic rate coefficient `α`, and contraction factor
  `r(k) = α * k + η̃₃ / (4 * η̃₁ ^ 2)`.
* `etaTilde₁_ge`, `etaTilde₁_pos`, `etaTilde₂_le`, `etaTilde₁_le_etaTilde₂`,
  `etaTilde₃_div_sq_le`, `etaTilde₃_div_sq_le_fourteen_hundredths`: quantitative bounds comparing
  `[η̃₁, η̃₂]` with `[η₁, η₂]` and bounding the quadratic residual term `η̃₃ / (4 * η̃₁ ^ 2)`.
* `nestedBall`, `nestedBall_def`, `nestedBall_zero`, `nestedBall_self`, `nestedBall_subset`,
  `closedBall_sub_step_subset_nestedBall`, `norm_deriv_le_nestedBall`: concentric nested closed
  balls `B_j` around `t` and the Cauchy derivative estimate `‖f'(z)‖ ≤ (k / ρ) * M`.
* `riccatiIter_nestedBall_invariant`, `riccatiResidual_riccatiIter_bound`,
  `riccatiResidual_riccatiIter_one_bound`: analyticity, denominator bounds, and geometric residual
  bound `‖R_j(t)‖ ≤ η̃₃ * r ^ j` for all `j ≤ k` when `r ≤ 3 / 4`.
* `deriv_comp_ofReal_eq`, `riccatiResidualReal_comp_ofReal`, `riccatiResidualReal_comp_ofReal_eq`,
  `riccatiResidualReal_riccatiIter_bound`, `riccatiResidualReal_riccatiIter_bound_of_eq`:
  restriction bridge to `riccatiResidualReal` on the real axis.
* `riccatiResidual_superasymptotic`, `riccatiResidual_superasymptotic_one`,
  `riccatiResidualReal_superasymptotic`: optimal-stopping superasymptotic bound
  `‖R_k(t)‖ ≤ exp 1 * η̃₃ * exp (-1 / (5 * α))`.

## Source correspondence

Formalizes material from `main-expanded.tex` (`arXiv:2212.06924`):

- `\eqref{eta1}`–`\eqref{eta3}`, `\eqref{r}`, and `α` in : `etaTilde₁`,
  `etaTilde₂`, `etaTilde₃`, `riccatiAlpha`, `riccatiRate`.
- : `etaTilde₁_ge`, `etaTilde₂_le`, `etaTilde₃_div_sq_le`,
  `etaTilde₃_div_sq_le_fourteen_hundredths`.
- Nested balls and `\eqref{derbnd}`: `nestedBall`, `nestedBall_zero`, `nestedBall_self`,
  `nestedBall_subset`, `closedBall_sub_step_subset_nestedBall`, `norm_deriv_le_nestedBall`.
-  and `\eqref{Rjbnd}`: `riccatiIter_nestedBall_invariant`,
  `riccatiResidual_riccatiIter_bound`, `riccatiResidual_riccatiIter_one_bound`,
  `riccatiResidualReal_riccatiIter_bound`.
- : `riccatiResidual_superasymptotic`, `riccatiResidual_superasymptotic_one`,
  `riccatiResidualReal_superasymptotic`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2212_06924

open Filter Metric Set
open scoped BigOperators Topology

/-! ### 1. Modified Amplitude Constants and Contraction Rate -/

/-- Combined derivative and damping variation bound `η̃₃ = η₃ + 2 * η₂ * η₄`. -/
noncomputable def etaTilde₃ (η₂ η₃ η₄ : ℝ) : ℝ :=
  η₃ + 2 * η₂ * η₄

/-- Explicit defining formula for `etaTilde₃`. -/
theorem etaTilde₃_def (η₂ η₃ η₄ : ℝ) :
    etaTilde₃ η₂ η₃ η₄ = η₃ + 2 * η₂ * η₄ := rfl

/-- Modified lower amplitude bound `η̃₁ = η₁ - η₄ - 17 * η̃₃ / (4 * η₁)`. -/
noncomputable def etaTilde₁ (η₁ η₂ η₃ η₄ : ℝ) : ℝ :=
  η₁ - η₄ - 17 * etaTilde₃ η₂ η₃ η₄ / (4 * η₁)

/-- Explicit defining formula for `etaTilde₁`. -/
theorem etaTilde₁_def (η₁ η₂ η₃ η₄ : ℝ) :
    etaTilde₁ η₁ η₂ η₃ η₄ = η₁ - η₄ - 17 * etaTilde₃ η₂ η₃ η₄ / (4 * η₁) := rfl

/-- Modified upper amplitude bound `η̃₂ = η₂ + η₄ + 17 * η̃₃ / (4 * η₁)`. -/
noncomputable def etaTilde₂ (η₁ η₂ η₃ η₄ : ℝ) : ℝ :=
  η₂ + η₄ + 17 * etaTilde₃ η₂ η₃ η₄ / (4 * η₁)

/-- Explicit defining formula for `etaTilde₂`. -/
theorem etaTilde₂_def (η₁ η₂ η₃ η₄ : ℝ) :
    etaTilde₂ η₁ η₂ η₃ η₄ = η₂ + η₄ + 17 * etaTilde₃ η₂ η₃ η₄ / (4 * η₁) := rfl

/-- Superasymptotic rate slope `α = (1 + η̃₂ / η̃₁) / (2 * η̃₁ * ρ)`. -/
noncomputable def riccatiAlpha (η₁ η₂ η₃ η₄ ρ : ℝ) : ℝ :=
  (1 + etaTilde₂ η₁ η₂ η₃ η₄ / etaTilde₁ η₁ η₂ η₃ η₄) /
    (2 * etaTilde₁ η₁ η₂ η₃ η₄ * ρ)

/-- Explicit defining formula for `riccatiAlpha`. -/
theorem riccatiAlpha_def (η₁ η₂ η₃ η₄ ρ : ℝ) :
    riccatiAlpha η₁ η₂ η₃ η₄ ρ =
      (1 + etaTilde₂ η₁ η₂ η₃ η₄ / etaTilde₁ η₁ η₂ η₃ η₄) /
        (2 * etaTilde₁ η₁ η₂ η₃ η₄ * ρ) := rfl

/-- Iteration-dependent geometric contraction rate
`r(k) = riccatiAlpha * k + η̃₃ / (4 * η̃₁ ^ 2)`. -/
noncomputable def riccatiRate (η₁ η₂ η₃ η₄ ρ : ℝ) (k : ℕ) : ℝ :=
  riccatiAlpha η₁ η₂ η₃ η₄ ρ * k +
    etaTilde₃ η₂ η₃ η₄ / (4 * (etaTilde₁ η₁ η₂ η₃ η₄) ^ 2)

/-- Explicit defining formula for `riccatiRate`. -/
theorem riccatiRate_def (η₁ η₂ η₃ η₄ ρ : ℝ) (k : ℕ) :
    riccatiRate η₁ η₂ η₃ η₄ ρ k =
      riccatiAlpha η₁ η₂ η₃ η₄ ρ * k +
        etaTilde₃ η₂ η₃ η₄ / (4 * (etaTilde₁ η₁ η₂ η₃ η₄) ^ 2) := rfl

/-- At `k = 0`, `riccatiRate` reduces to the quadratic term `η̃₃ / (4 * η̃₁ ^ 2)`. -/
theorem riccatiRate_zero (η₁ η₂ η₃ η₄ ρ : ℝ) :
    riccatiRate η₁ η₂ η₃ η₄ ρ 0 =
      etaTilde₃ η₂ η₃ η₄ / (4 * (etaTilde₁ η₁ η₂ η₃ η₄) ^ 2) := by
  rw [riccatiRate_def]
  simp

/-- Nonnegativity of `etaTilde₃` under nonnegative amplitude, derivative, and damping bounds. -/
theorem etaTilde₃_nonneg {η₂ η₃ η₄ : ℝ} (hη₂ : 0 ≤ η₂) (hη₃ : 0 ≤ η₃) (hη₄ : 0 ≤ η₄) :
    0 ≤ etaTilde₃ η₂ η₃ η₄ := by
  rw [etaTilde₃_def]
  positivity

/-- Upper bound `η̃₃ ≤ 2 * η₁ ^ 2 / 17` from the smallness assumptions on `η₃` and `η₄`. -/
theorem etaTilde₃_le {η₁ η₂ η₃ η₄ : ℝ} (hη₁ : 0 < η₁) (hη₁₂ : η₁ ≤ η₂)
    (hη₃ : η₃ ≤ η₁ ^ 2 / 17) (hη₄ : η₄ ≤ η₁ ^ 2 / (34 * η₂)) :
    etaTilde₃ η₂ η₃ η₄ ≤ 2 * η₁ ^ 2 / 17 := by
  have hη₂ : 0 < η₂ := lt_of_lt_of_le hη₁ hη₁₂
  have h24 : 2 * η₂ * η₄ ≤ η₁ ^ 2 / 17 := by
    calc
      2 * η₂ * η₄ ≤ 2 * η₂ * (η₁ ^ 2 / (34 * η₂)) :=
        mul_le_mul_of_nonneg_left hη₄ (by positivity)
      _ = η₁ ^ 2 / 17 := by
        field_simp [hη₂.ne']
        ring
  rw [etaTilde₃_def]
  linarith

private theorem eta₄_le_div_34 {η₁ η₂ η₄ : ℝ} (hη₁ : 0 < η₁) (hη₁₂ : η₁ ≤ η₂)
    (hη₄ : η₄ ≤ η₁ ^ 2 / (34 * η₂)) : η₄ ≤ η₁ / 34 := by
  have hη₂ : 0 < η₂ := lt_of_lt_of_le hη₁ hη₁₂
  calc
    η₄ ≤ η₁ ^ 2 / (34 * η₂) := hη₄
    _ ≤ η₁ ^ 2 / (34 * η₁) :=
      div_le_div_of_nonneg_left (sq_nonneg η₁) (by positivity) (by linarith)
    _ = η₁ / 34 := by
      field_simp [hη₁.ne']

private theorem seventeen_mul_etaTilde₃_div_le {η₁ η₂ η₃ η₄ : ℝ} (hη₁ : 0 < η₁)
    (hη₁₂ : η₁ ≤ η₂) (hη₃ : η₃ ≤ η₁ ^ 2 / 17) (hη₄ : η₄ ≤ η₁ ^ 2 / (34 * η₂)) :
    17 * etaTilde₃ η₂ η₃ η₄ / (4 * η₁) ≤ η₁ / 2 := by
  have h3 := etaTilde₃_le hη₁ hη₁₂ hη₃ hη₄
  calc
    17 * etaTilde₃ η₂ η₃ η₄ / (4 * η₁) ≤ 17 * (2 * η₁ ^ 2 / 17) / (4 * η₁) := by
      gcongr
    _ = η₁ / 2 := by
      field_simp [hη₁.ne']
      ring

/-- Lower bound `η̃₁ ≥ (8 / 17) * η₁` showing `[η̃₁, η̃₂]` stays bounded away from zero. -/
theorem etaTilde₁_ge {η₁ η₂ η₃ η₄ : ℝ} (hη₁ : 0 < η₁) (hη₁₂ : η₁ ≤ η₂)
    (hη₃ : η₃ ≤ η₁ ^ 2 / 17) (hη₄ : η₄ ≤ η₁ ^ 2 / (34 * η₂)) :
    (8 / 17 : ℝ) * η₁ ≤ etaTilde₁ η₁ η₂ η₃ η₄ := by
  have h4 := eta₄_le_div_34 hη₁ hη₁₂ hη₄
  have h3 := seventeen_mul_etaTilde₃_div_le hη₁ hη₁₂ hη₃ hη₄
  rw [etaTilde₁_def]
  linarith

/-- Strict positivity of `etaTilde₁` under the smallness hypotheses. -/
theorem etaTilde₁_pos {η₁ η₂ η₃ η₄ : ℝ} (hη₁ : 0 < η₁) (hη₁₂ : η₁ ≤ η₂)
    (hη₃ : η₃ ≤ η₁ ^ 2 / 17) (hη₄ : η₄ ≤ η₁ ^ 2 / (34 * η₂)) :
    0 < etaTilde₁ η₁ η₂ η₃ η₄ :=
  lt_of_lt_of_le (by positivity) (etaTilde₁_ge hη₁ hη₁₂ hη₃ hη₄)

/-- Upper bound `η̃₂ ≤ η₂ + (9 / 17) * η₁`. -/
theorem etaTilde₂_le {η₁ η₂ η₃ η₄ : ℝ} (hη₁ : 0 < η₁) (hη₁₂ : η₁ ≤ η₂)
    (hη₃ : η₃ ≤ η₁ ^ 2 / 17) (hη₄ : η₄ ≤ η₁ ^ 2 / (34 * η₂)) :
    etaTilde₂ η₁ η₂ η₃ η₄ ≤ η₂ + (9 / 17 : ℝ) * η₁ := by
  have h4 := eta₄_le_div_34 hη₁ hη₁₂ hη₄
  have h3 := seventeen_mul_etaTilde₃_div_le hη₁ hη₁₂ hη₃ hη₄
  rw [etaTilde₂_def]
  linarith

/-- Ordering `η̃₁ ≤ η̃₂` whenever `η₁ ≤ η₂` and `η₃, η₄ ≥ 0`. -/
theorem etaTilde₁_le_etaTilde₂ {η₁ η₂ η₃ η₄ : ℝ} (hη₁ : 0 < η₁) (hη₁₂ : η₁ ≤ η₂)
    (hη₃ : 0 ≤ η₃) (hη₄ : 0 ≤ η₄) :
    etaTilde₁ η₁ η₂ η₃ η₄ ≤ etaTilde₂ η₁ η₂ η₃ η₄ := by
  have h3 : 0 ≤ etaTilde₃ η₂ η₃ η₄ := etaTilde₃_nonneg (hη₁.le.trans hη₁₂) hη₃ hη₄
  have hdiv : 0 ≤ 17 * etaTilde₃ η₂ η₃ η₄ / (4 * η₁) := by positivity
  rw [etaTilde₁_def, etaTilde₂_def]
  linarith

/-- Bound `η̃₃ / (4 * η̃₁ ^ 2) ≤ 17 / 128` on the constant term in `riccatiRate`. -/
theorem etaTilde₃_div_sq_le {η₁ η₂ η₃ η₄ : ℝ} (hη₁ : 0 < η₁) (hη₁₂ : η₁ ≤ η₂)
    (hη₃ : η₃ ≤ η₁ ^ 2 / 17) (hη₄ : η₄ ≤ η₁ ^ 2 / (34 * η₂)) :
    etaTilde₃ η₂ η₃ η₄ / (4 * (etaTilde₁ η₁ η₂ η₃ η₄) ^ 2) ≤ 17 / 128 := by
  have h1 := etaTilde₁_ge hη₁ hη₁₂ hη₃ hη₄
  have h3 := etaTilde₃_le hη₁ hη₁₂ hη₃ hη₄
  have h1_pos : 0 < (8 / 17 : ℝ) * η₁ := by positivity
  have hsq : ((8 / 17 : ℝ) * η₁) ^ 2 ≤ (etaTilde₁ η₁ η₂ η₃ η₄) ^ 2 :=
    pow_le_pow_left₀ h1_pos.le h1 2
  have hden_pos : 0 < 4 * ((8 / 17 : ℝ) * η₁) ^ 2 := by positivity
  have ht1_pos : 0 < etaTilde₁ η₁ η₂ η₃ η₄ := lt_of_lt_of_le h1_pos h1
  calc
    etaTilde₃ η₂ η₃ η₄ / (4 * (etaTilde₁ η₁ η₂ η₃ η₄) ^ 2)
        ≤ (2 * η₁ ^ 2 / 17) / (4 * (etaTilde₁ η₁ η₂ η₃ η₄) ^ 2) :=
      div_le_div_of_nonneg_right h3 (by positivity)
    _ ≤ (2 * η₁ ^ 2 / 17) / (4 * ((8 / 17 : ℝ) * η₁) ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) hden_pos (by linarith)
    _ = 17 / 128 := by
      field_simp [hη₁.ne']
      ring

/-- Coarse decimal bound `η̃₃ / (4 * η̃₁ ^ 2) ≤ 0.14`. -/
theorem etaTilde₃_div_sq_le_fourteen_hundredths {η₁ η₂ η₃ η₄ : ℝ} (hη₁ : 0 < η₁)
    (hη₁₂ : η₁ ≤ η₂) (hη₃ : η₃ ≤ η₁ ^ 2 / 17) (hη₄ : η₄ ≤ η₁ ^ 2 / (34 * η₂)) :
    etaTilde₃ η₂ η₃ η₄ / (4 * (etaTilde₁ η₁ η₂ η₃ η₄) ^ 2) ≤ 14 / 100 :=
  (etaTilde₃_div_sq_le hη₁ hη₁₂ hη₃ hη₄).trans (by norm_num)

/-- Positivity of the rate slope `riccatiAlpha`. -/
theorem riccatiAlpha_pos {η₁ η₂ η₃ η₄ ρ : ℝ} (hρ : 0 < ρ) (hη₁ : 0 < η₁) (hη₁₂ : η₁ ≤ η₂)
    (hη₃_nn : 0 ≤ η₃) (hη₃ : η₃ ≤ η₁ ^ 2 / 17) (hη₄_nn : 0 ≤ η₄)
    (hη₄ : η₄ ≤ η₁ ^ 2 / (34 * η₂)) :
    0 < riccatiAlpha η₁ η₂ η₃ η₄ ρ := by
  have ht₁ : 0 < etaTilde₁ η₁ η₂ η₃ η₄ := etaTilde₁_pos hη₁ hη₁₂ hη₃ hη₄
  have ht₁₂ : etaTilde₁ η₁ η₂ η₃ η₄ ≤ etaTilde₂ η₁ η₂ η₃ η₄ :=
    etaTilde₁_le_etaTilde₂ hη₁ hη₁₂ hη₃_nn hη₄_nn
  have ht₂ : 0 < etaTilde₂ η₁ η₂ η₃ η₄ := lt_of_lt_of_le ht₁ ht₁₂
  rw [riccatiAlpha_def]
  positivity

/-- Nonnegativity of `riccatiRate` for all iteration limits `k`. -/
theorem riccatiRate_nonneg {η₁ η₂ η₃ η₄ ρ : ℝ} {k : ℕ} (hρ : 0 < ρ) (hη₁ : 0 < η₁)
    (hη₁₂ : η₁ ≤ η₂) (hη₃_nn : 0 ≤ η₃) (hη₃ : η₃ ≤ η₁ ^ 2 / 17) (hη₄_nn : 0 ≤ η₄)
    (hη₄ : η₄ ≤ η₁ ^ 2 / (34 * η₂)) :
    0 ≤ riccatiRate η₁ η₂ η₃ η₄ ρ k := by
  have hα : 0 < riccatiAlpha η₁ η₂ η₃ η₄ ρ :=
    riccatiAlpha_pos hρ hη₁ hη₁₂ hη₃_nn hη₃ hη₄_nn hη₄
  have ht₁ : 0 < etaTilde₁ η₁ η₂ η₃ η₄ := etaTilde₁_pos hη₁ hη₁₂ hη₃ hη₄
  have ht₃ : 0 ≤ etaTilde₃ η₂ η₃ η₄ := etaTilde₃_nonneg (hη₁.le.trans hη₁₂) hη₃_nn hη₄_nn
  rw [riccatiRate_def]
  positivity

/-! ### 2. Nested Concentric Closed Balls and Cauchy Derivative Estimate -/

/-- Concentric nested closed ball `B_j = closedBall (t : ℂ) ((1 - j / k) * ρ)`. -/
noncomputable def nestedBall (t ρ : ℝ) (k j : ℕ) : Set ℂ :=
  Metric.closedBall (t : ℂ) ((1 - (j : ℝ) / (k : ℝ)) * ρ)

/-- Explicit defining formula for `nestedBall`. -/
theorem nestedBall_def (t ρ : ℝ) (k j : ℕ) :
    nestedBall t ρ k j = Metric.closedBall (t : ℂ) ((1 - (j : ℝ) / (k : ℝ)) * ρ) := rfl

/-- The zeroth nested ball `B_0` is the initial closed ball `closedBall (t : ℂ) ρ`. -/
@[simp]
theorem nestedBall_zero (t ρ : ℝ) (k : ℕ) :
    nestedBall t ρ k 0 = Metric.closedBall (t : ℂ) ρ := by
  rw [nestedBall_def]
  simp

/-- When `k ≠ 0`, the final nested ball `B_k` reduces to the singleton `{(t : ℂ)}`. -/
theorem nestedBall_eq_singleton (t ρ : ℝ) {k : ℕ} (hk : k ≠ 0) :
    nestedBall t ρ k k = {(t : ℂ)} := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  rw [nestedBall_def, div_self hk0, sub_self, zero_mul, Metric.closedBall_zero]

/-- When `k ≠ 0`, the target real point `(t : ℂ)` belongs to the final nested ball `B_k`. -/
theorem nestedBall_self (t ρ : ℝ) {k : ℕ} (hk : k ≠ 0) :
    (t : ℂ) ∈ nestedBall t ρ k k := by
  rw [nestedBall_eq_singleton t ρ hk]
  exact Set.mem_singleton (t : ℂ)

/-- When `0 ≤ ρ` and `j ≤ k`, `(t : ℂ)` belongs to every nested ball `B_j`. -/
theorem mem_nestedBall_self {t ρ : ℝ} (hρ : 0 ≤ ρ) {k j : ℕ} (hjk : j ≤ k) :
    (t : ℂ) ∈ nestedBall t ρ k j := by
  rw [nestedBall_def]
  apply Metric.mem_closedBall_self
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hj0 : j = 0 := Nat.le_zero.mp hjk
    subst hj0
    simpa using hρ
  · have hjk' : (j : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hjk
    have hk' : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hdiv : (j : ℝ) / (k : ℝ) ≤ 1 := div_le_one_of_le₀ hjk' hk'
    exact mul_nonneg (sub_nonneg.mpr hdiv) hρ

/-- Nesting of concentric balls: `j ≤ l ≤ k` implies `B_l ⊆ B_j` when `0 ≤ ρ`. -/
theorem nestedBall_subset {t ρ : ℝ} (hρ : 0 ≤ ρ) {k j l : ℕ} (hjl : j ≤ l) (hlk : l ≤ k) :
    nestedBall t ρ k l ⊆ nestedBall t ρ k j := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hl0 : l = 0 := Nat.le_zero.mp hlk
    have hj0 : j = 0 := Nat.le_zero.mp (hjl.trans hlk)
    subst hl0 hj0
    exact Subset.rfl
  · rw [nestedBall_def, nestedBall_def]
    refine Metric.closedBall_subset_closedBall ?_
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hjl' : (j : ℝ) ≤ (l : ℝ) := Nat.cast_le.mpr hjl
    have hdiv : (j : ℝ) / (k : ℝ) ≤ (l : ℝ) / (k : ℝ) :=
      div_le_div_of_nonneg_right hjl' hk_pos.le
    exact mul_le_mul_of_nonneg_right (sub_le_sub_left hdiv 1) hρ

/-- Every point `z ∈ B_{j+1}` has closed ball `closedBall z (ρ / k)` contained in `B_j`. -/
theorem closedBall_sub_step_subset_nestedBall {t ρ : ℝ} (hρ : 0 < ρ) {k j : ℕ}
    (hk : 1 ≤ k) {z : ℂ} (hz : z ∈ nestedBall t ρ k (j + 1)) :
    Metric.closedBall z (ρ / (k : ℝ)) ⊆ nestedBall t ρ k j := by
  intro w hw
  have hk_ne : (k : ℝ) ≠ 0 := by
    have : 1 ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  rw [nestedBall_def, Metric.mem_closedBall] at hz ⊢
  rw [Metric.mem_closedBall] at hw
  have hrad : ρ / (k : ℝ) + (1 - ((j + 1 : ℕ) : ℝ) / (k : ℝ)) * ρ =
      (1 - (j : ℝ) / (k : ℝ)) * ρ := by
    push_cast
    field_simp [hk_ne]
    ring
  calc
    dist w (t : ℂ) ≤ dist w z + dist z (t : ℂ) := dist_triangle w z (t : ℂ)
    _ ≤ ρ / (k : ℝ) + (1 - ((j + 1 : ℕ) : ℝ) / (k : ℝ)) * ρ := add_le_add hw hz
    _ = (1 - (j : ℝ) / (k : ℝ)) * ρ := hrad

/-- Cauchy derivative estimate between consecutive nested balls: if `f` is analytic on `B_j` and
bounded in norm by `M` there, then `‖f'(z)‖ ≤ (k / ρ) * M` for every `z ∈ B_{j+1}`. -/
theorem norm_deriv_le_nestedBall {t ρ : ℝ} (hρ : 0 < ρ) {k j : ℕ} (hk : 1 ≤ k)
    {f : ℂ → ℂ} {M : ℝ} (hf_ana : AnalyticOnNhd ℂ f (nestedBall t ρ k j))
    (hf_bnd : ∀ w ∈ nestedBall t ρ k j, ‖f w‖ ≤ M) {z : ℂ}
    (hz : z ∈ nestedBall t ρ k (j + 1)) :
    ‖deriv f z‖ ≤ ((k : ℝ) / ρ) * M := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hR : 0 < ρ / (k : ℝ) := div_pos hρ hk_pos
  have hsub : Metric.closedBall z (ρ / (k : ℝ)) ⊆ nestedBall t ρ k j :=
    closedBall_sub_step_subset_nestedBall hρ hk hz
  have hd : DifferentiableOn ℂ f (Metric.closedBall z (ρ / (k : ℝ))) :=
    (hf_ana.mono hsub).differentiableOn
  have hdiff : DiffContOnCl ℂ f (Metric.ball z (ρ / (k : ℝ))) :=
    (hd.mono Metric.closure_ball_subset_closedBall).diffContOnCl
  have hsph : ∀ w ∈ Metric.sphere z (ρ / (k : ℝ)), ‖f w‖ ≤ M :=
    fun w hw ↦ hf_bnd w (hsub (Metric.sphere_subset_closedBall hw))
  have hle := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR hdiff hsph
  have hEq : M / (ρ / (k : ℝ)) = ((k : ℝ) / ρ) * M := by
    field_simp [hρ.ne', hk_pos.ne']
  exact hle.trans_eq hEq

/-! ### 3. Main Analytic Residual Bound and Real-Axis Bridge -/

private theorem norm_eq_one_of_sq_eq_one {sign : ℂ} (hsign : sign ^ 2 = 1) : ‖sign‖ = 1 := by
  have hsq : ‖sign‖ ^ 2 = 1 := by
    rw [← norm_pow, hsign, norm_one]
  nlinarith [norm_nonneg sign]

private theorem geom_sum_three_fourths_le_four (n : ℕ) :
    ∑ l ∈ Finset.range n, (3 / 4 : ℝ) ^ l ≤ 4 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ', pow_zero]
    have hsum : ∑ i ∈ Finset.range n, (3 / 4 : ℝ) ^ (i + 1) =
        (3 / 4 : ℝ) * ∑ i ∈ Finset.range n, (3 / 4 : ℝ) ^ i := by
      simp only [pow_succ', ← Finset.mul_sum]
    rw [hsum]
    linarith

private theorem analyticOnNhd_riccatiResidual {ω γ x : ℂ → ℂ} {S : Set ℂ}
    (hω : AnalyticOnNhd ℂ ω S) (hγ : AnalyticOnNhd ℂ γ S) (hx : AnalyticOnNhd ℂ x S) :
    AnalyticOnNhd ℂ (riccatiResidual ω γ x) S := by
  have hx' : AnalyticOnNhd ℂ (deriv x) S := hx.deriv
  have h1 : AnalyticOnNhd ℂ (fun z ↦ deriv x z + (x z) ^ 2) S := hx'.add (hx.pow 2)
  have h2 : AnalyticOnNhd ℂ (fun z ↦ 2 * γ z * x z) S :=
    ((analyticOnNhd_const (v := (2 : ℂ))).mul hγ).mul hx
  have h3 : AnalyticOnNhd ℂ (fun z ↦ (ω z) ^ 2) S := hω.pow 2
  have hfun : riccatiResidual ω γ x =
      fun z ↦ deriv x z + (x z) ^ 2 + 2 * γ z * x z + (ω z) ^ 2 :=
    funext (riccatiResidual_apply ω γ x)
  rw [hfun]
  exact (h1.add h2).add h3

private theorem riccatiIter_step_norm_le {t ρ η₁ η₂ η₃ η₄ : ℝ} (hρ : 0 < ρ)
    (hη₁ : 0 < η₁) (hη₁₂ : η₁ ≤ η₂) (hη₃_nn : 0 ≤ η₃) (hη₃ : η₃ ≤ η₁ ^ 2 / 17)
    (hη₄_nn : 0 ≤ η₄) (hη₄ : η₄ ≤ η₁ ^ 2 / (34 * η₂)) {ω γ : ℂ → ℂ}
    (hω_ana : AnalyticOnNhd ℂ ω (Metric.closedBall (t : ℂ) ρ))
    (hγ_ana : AnalyticOnNhd ℂ γ (Metric.closedBall (t : ℂ) ρ)) {sign : ℂ}
    {k j : ℕ} (hk : 1 ≤ k) (hjk : j < k) (hr : riccatiRate η₁ η₂ η₃ η₄ ρ k ≤ 3 / 4)
    (hx_ana : AnalyticOnNhd ℂ (riccatiIter ω γ sign j) (nestedBall t ρ k j))
    (hx_bnd : ∀ z ∈ nestedBall t ρ k j,
      etaTilde₁ η₁ η₂ η₃ η₄ ≤ ‖riccatiIter ω γ sign j z + γ z‖ ∧
        ‖riccatiIter ω γ sign j z + γ z‖ ≤ etaTilde₂ η₁ η₂ η₃ η₄)
    (hR_bnd : ∀ z ∈ nestedBall t ρ k j,
      ‖riccatiResidual ω γ (riccatiIter ω γ sign j) z‖ ≤
        etaTilde₃ η₂ η₃ η₄ * (riccatiRate η₁ η₂ η₃ η₄ ρ k) ^ j)
    {z : ℂ} (hz : z ∈ nestedBall t ρ k (j + 1)) :
    ‖riccatiResidual ω γ (riccatiIter ω γ sign (j + 1)) z‖ ≤
      etaTilde₃ η₂ η₃ η₄ * (riccatiRate η₁ η₂ η₃ η₄ ρ k) ^ (j + 1) := by
  set r := riccatiRate η₁ η₂ η₃ η₄ ρ k
  set t₁ := etaTilde₁ η₁ η₂ η₃ η₄
  set t₂ := etaTilde₂ η₁ η₂ η₃ η₄
  set t₃ := etaTilde₃ η₂ η₃ η₄
  have ht₁_pos : 0 < t₁ := etaTilde₁_pos hη₁ hη₁₂ hη₃ hη₄
  have ht₃_nn : 0 ≤ t₃ := etaTilde₃_nonneg (hη₁.le.trans hη₁₂) hη₃_nn hη₄_nn
  have hr_nn : 0 ≤ r := riccatiRate_nonneg hρ hη₁ hη₁₂ hη₃_nn hη₃ hη₄_nn hη₄
  have hsub_j : nestedBall t ρ k j ⊆ Metric.closedBall (t : ℂ) ρ := by
    rw [← nestedBall_zero t ρ k]
    exact nestedBall_subset hρ.le (Nat.zero_le j) hjk.le
  have hsub_step : nestedBall t ρ k (j + 1) ⊆ nestedBall t ρ k j :=
    nestedBall_subset hρ.le (Nat.le_succ j) hjk
  have hzj : z ∈ nestedBall t ρ k j := hsub_step hz
  have hω_j : AnalyticOnNhd ℂ ω (nestedBall t ρ k j) := hω_ana.mono hsub_j
  have hγ_j : AnalyticOnNhd ℂ γ (nestedBall t ρ k j) := hγ_ana.mono hsub_j
  have hR_j : AnalyticOnNhd ℂ (riccatiResidual ω γ (riccatiIter ω γ sign j))
      (nestedBall t ρ k j) := analyticOnNhd_riccatiResidual hω_j hγ_j hx_ana
  have hsum_j : AnalyticOnNhd ℂ (fun w ↦ riccatiIter ω γ sign j w + γ w)
      (nestedBall t ρ k j) := hx_ana.add hγ_j
  have hsum_bnd : ∀ w ∈ nestedBall t ρ k j, ‖riccatiIter ω γ sign j w + γ w‖ ≤ t₂ :=
    fun w hw ↦ (hx_bnd w hw).2
  have hdsum : ‖deriv (fun w ↦ riccatiIter ω γ sign j w + γ w) z‖ ≤ ((k : ℝ) / ρ) * t₂ :=
    norm_deriv_le_nestedBall hρ hk hsum_j hsum_bnd hz
  have hdR : ‖deriv (riccatiResidual ω γ (riccatiIter ω γ sign j)) z‖ ≤
      ((k : ℝ) / ρ) * (t₃ * r ^ j) :=
    norm_deriv_le_nestedBall hρ hk hR_j hR_bnd hz
  have hden_ge : t₁ ≤ ‖riccatiIter ω γ sign j z + γ z‖ := (hx_bnd z hzj).1
  have hden_ne : riccatiIter ω γ sign j z + γ z ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le ht₁_pos hden_ge)
  have hRz : ‖riccatiResidual ω γ (riccatiIter ω γ sign j) z‖ ≤ t₃ * r ^ j := hR_bnd z hzj
  have hstep := riccatiResidual_riccatiIter_succ ω γ sign j
    (hx_ana z hzj).differentiableAt (hγ_j z hzj).differentiableAt
    (hR_j z hzj).differentiableAt hden_ne
  rw [hstep]
  set d := ‖riccatiIter ω γ sign j z + γ z‖
  set Rz := riccatiResidual ω γ (riccatiIter ω γ sign j) z
  set Dsum := deriv (fun w ↦ riccatiIter ω γ sign j w + γ w) z
  set DR := deriv (riccatiResidual ω γ (riccatiIter ω γ sign j)) z
  have hd_pos : 0 < d := lt_of_lt_of_le ht₁_pos hden_ge
  have h1 : ‖(1 / (2 * (riccatiIter ω γ sign j z + γ z))) *
      ((Dsum / (riccatiIter ω γ sign j z + γ z)) * Rz - DR)‖ ≤
      (riccatiAlpha η₁ η₂ η₃ η₄ ρ * k) * (t₃ * r ^ j) := by
    have hnorm1 : ‖(1 / (2 * (riccatiIter ω γ sign j z + γ z))) *
        ((Dsum / (riccatiIter ω γ sign j z + γ z)) * Rz - DR)‖ =
        (1 / (2 * d)) * ‖(Dsum / (riccatiIter ω γ sign j z + γ z)) * Rz - DR‖ := by
      rw [norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat]
    have hnorm2 : ‖(Dsum / (riccatiIter ω γ sign j z + γ z)) * Rz - DR‖ ≤
        (‖Dsum‖ / d) * ‖Rz‖ + ‖DR‖ := by
      calc
        ‖(Dsum / (riccatiIter ω γ sign j z + γ z)) * Rz - DR‖
            ≤ ‖(Dsum / (riccatiIter ω γ sign j z + γ z)) * Rz‖ + ‖DR‖ := norm_sub_le _ _
        _ = (‖Dsum‖ / d) * ‖Rz‖ + ‖DR‖ := by rw [norm_mul, norm_div]
    have hnorm3 : (‖Dsum‖ / d) * ‖Rz‖ + ‖DR‖ ≤
        ((((k : ℝ) / ρ) * t₂) / t₁) * (t₃ * r ^ j) + ((k : ℝ) / ρ) * (t₃ * r ^ j) := by
      have hdiv : ‖Dsum‖ / d ≤ ((k : ℝ) / ρ) * t₂ / t₁ := by
        calc
          ‖Dsum‖ / d ≤ (((k : ℝ) / ρ) * t₂) / d := div_le_div_of_nonneg_right hdsum hd_pos.le
          _ ≤ (((k : ℝ) / ρ) * t₂) / t₁ :=
            div_le_div_of_nonneg_left (mul_nonneg (by positivity) (ht₁_pos.le.trans
              (etaTilde₁_le_etaTilde₂ hη₁ hη₁₂ hη₃_nn hη₄_nn))) ht₁_pos hden_ge
      exact add_le_add (mul_le_mul hdiv hRz (norm_nonneg _) (by
        have ht₂_nn : 0 ≤ t₂ := ht₁_pos.le.trans (etaTilde₁_le_etaTilde₂ hη₁ hη₁₂ hη₃_nn hη₄_nn)
        positivity)) hdR
    have hnorm4 : (1 / (2 * d)) * ((‖Dsum‖ / d) * ‖Rz‖ + ‖DR‖) ≤
        (1 / (2 * t₁)) *
          (((((k : ℝ) / ρ) * t₂) / t₁) * (t₃ * r ^ j) + ((k : ℝ) / ρ) * (t₃ * r ^ j)) := by
      have hinv : 1 / (2 * d) ≤ 1 / (2 * t₁) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
      exact mul_le_mul hinv hnorm3 (by positivity) (by positivity)
    have hlin : (1 / (2 * t₁)) *
        (((((k : ℝ) / ρ) * t₂) / t₁) * (t₃ * r ^ j) + ((k : ℝ) / ρ) * (t₃ * r ^ j)) =
        (riccatiAlpha η₁ η₂ η₃ η₄ ρ * k) * (t₃ * r ^ j) := by
      dsimp only [t₁, t₂]
      rw [riccatiAlpha_def]
      have hden1 : etaTilde₁ η₁ η₂ η₃ η₄ ≠ 0 := ht₁_pos.ne'
      field_simp [hden1, hρ.ne']
      ring
    calc
      ‖(1 / (2 * (riccatiIter ω γ sign j z + γ z))) *
          ((Dsum / (riccatiIter ω γ sign j z + γ z)) * Rz - DR)‖
          = (1 / (2 * d)) * ‖(Dsum / (riccatiIter ω γ sign j z + γ z)) * Rz - DR‖ := hnorm1
      _ ≤ (1 / (2 * d)) * ((‖Dsum‖ / d) * ‖Rz‖ + ‖DR‖) :=
        mul_le_mul_of_nonneg_left hnorm2 (by positivity)
      _ ≤ (1 / (2 * t₁)) *
          (((((k : ℝ) / ρ) * t₂) / t₁) * (t₃ * r ^ j) + ((k : ℝ) / ρ) * (t₃ * r ^ j)) := hnorm4
      _ = (riccatiAlpha η₁ η₂ η₃ η₄ ρ * k) * (t₃ * r ^ j) := hlin
  have hr_le_one : r ≤ 1 := hr.trans (by norm_num)
  have hrj_le_one : r ^ j ≤ 1 := pow_le_one₀ hr_nn hr_le_one
  have h2 : ‖(Rz / (2 * (riccatiIter ω γ sign j z + γ z))) ^ 2‖ ≤
      (t₃ / (4 * t₁ ^ 2)) * (t₃ * r ^ j) := by
    have hnorm : ‖(Rz / (2 * (riccatiIter ω γ sign j z + γ z))) ^ 2‖ = (‖Rz‖ / (2 * d)) ^ 2 := by
      rw [norm_pow, norm_div, norm_mul, Complex.norm_ofNat]
    have hdiv : ‖Rz‖ / (2 * d) ≤ (t₃ * r ^ j) / (2 * t₁) := by
      calc
        ‖Rz‖ / (2 * d) ≤ (t₃ * r ^ j) / (2 * d) := div_le_div_of_nonneg_right hRz (by positivity)
        _ ≤ (t₃ * r ^ j) / (2 * t₁) :=
          div_le_div_of_nonneg_left (mul_nonneg ht₃_nn (pow_nonneg hr_nn j)) (by positivity)
            (by linarith)
    have hsq : (‖Rz‖ / (2 * d)) ^ 2 ≤ ((t₃ * r ^ j) / (2 * t₁)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hdiv 2
    have hcrude : ((t₃ * r ^ j) / (2 * t₁)) ^ 2 = (t₃ / (4 * t₁ ^ 2)) * r ^ j * (t₃ * r ^ j) := by
      field_simp [ht₁_pos.ne']
      ring
    have hcrude2 : (t₃ / (4 * t₁ ^ 2)) * r ^ j * (t₃ * r ^ j) ≤
        (t₃ / (4 * t₁ ^ 2)) * 1 * (t₃ * r ^ j) := by
      have hfac : (t₃ / (4 * t₁ ^ 2)) * r ^ j ≤ (t₃ / (4 * t₁ ^ 2)) * 1 :=
        mul_le_mul_of_nonneg_left hrj_le_one (by positivity)
      exact mul_le_mul_of_nonneg_right hfac (mul_nonneg ht₃_nn (pow_nonneg hr_nn j))
    calc
      ‖(Rz / (2 * (riccatiIter ω γ sign j z + γ z))) ^ 2‖ = (‖Rz‖ / (2 * d)) ^ 2 := hnorm
      _ ≤ ((t₃ * r ^ j) / (2 * t₁)) ^ 2 := hsq
      _ = (t₃ / (4 * t₁ ^ 2)) * r ^ j * (t₃ * r ^ j) := hcrude
      _ ≤ (t₃ / (4 * t₁ ^ 2)) * 1 * (t₃ * r ^ j) := hcrude2
      _ = (t₃ / (4 * t₁ ^ 2)) * (t₃ * r ^ j) := by ring
  calc
    ‖(1 / (2 * (riccatiIter ω γ sign j z + γ z))) *
        ((Dsum / (riccatiIter ω γ sign j z + γ z)) * Rz - DR) +
        (Rz / (2 * (riccatiIter ω γ sign j z + γ z))) ^ 2‖
        ≤ ‖(1 / (2 * (riccatiIter ω γ sign j z + γ z))) *
            ((Dsum / (riccatiIter ω γ sign j z + γ z)) * Rz - DR)‖ +
          ‖(Rz / (2 * (riccatiIter ω γ sign j z + γ z))) ^ 2‖ := norm_add_le _ _
    _ ≤ (riccatiAlpha η₁ η₂ η₃ η₄ ρ * k) * (t₃ * r ^ j) +
          (t₃ / (4 * t₁ ^ 2)) * (t₃ * r ^ j) := add_le_add h1 h2
    _ = r * (t₃ * r ^ j) := by
      dsimp only [r, t₁, t₃]
      rw [riccatiRate_def]
      ring
    _ = t₃ * r ^ (j + 1) := by
      rw [pow_succ']
      ring

private theorem riccatiIter_step_denom_bounds {t ρ η₁ η₂ η₃ η₄ : ℝ} (hρ : 0 < ρ)
    (hη₁ : 0 < η₁) (hη₁₂ : η₁ ≤ η₂) (hη₃_nn : 0 ≤ η₃) (hη₃ : η₃ ≤ η₁ ^ 2 / 17)
    (hη₄_nn : 0 ≤ η₄) (hη₄ : η₄ ≤ η₁ ^ 2 / (34 * η₂)) {ω γ : ℂ → ℂ}
    (hω_bnd : ∀ z ∈ Metric.closedBall (t : ℂ) ρ, η₁ ≤ ‖ω z‖ ∧ ‖ω z‖ ≤ η₂)
    (hγ_bnd : ∀ z ∈ Metric.closedBall (t : ℂ) ρ, ‖γ z‖ ≤ η₄)
    {sign : ℂ} (hsign : sign ^ 2 = 1) {k j : ℕ} (hjk : j < k)
    (hr : riccatiRate η₁ η₂ η₃ η₄ ρ k ≤ 3 / 4)
    (ih : ∀ l ≤ j,
      (∀ z ∈ nestedBall t ρ k j,
        etaTilde₁ η₁ η₂ η₃ η₄ ≤ ‖riccatiIter ω γ sign l z + γ z‖ ∧
          ‖riccatiIter ω γ sign l z + γ z‖ ≤ etaTilde₂ η₁ η₂ η₃ η₄) ∧
      (∀ z ∈ nestedBall t ρ k j,
        ‖riccatiResidual ω γ (riccatiIter ω γ sign l) z‖ ≤
          etaTilde₃ η₂ η₃ η₄ * (riccatiRate η₁ η₂ η₃ η₄ ρ k) ^ l))
    {z : ℂ} (hz : z ∈ nestedBall t ρ k (j + 1)) :
    etaTilde₁ η₁ η₂ η₃ η₄ ≤ ‖riccatiIter ω γ sign (j + 1) z + γ z‖ ∧
      ‖riccatiIter ω γ sign (j + 1) z + γ z‖ ≤ etaTilde₂ η₁ η₂ η₃ η₄ := by
  set r := riccatiRate η₁ η₂ η₃ η₄ ρ k
  set t₁ := etaTilde₁ η₁ η₂ η₃ η₄
  set t₃ := etaTilde₃ η₂ η₃ η₄
  have ht₁_pos : 0 < t₁ := etaTilde₁_pos hη₁ hη₁₂ hη₃ hη₄
  have ht₁_ge : (8 / 17 : ℝ) * η₁ ≤ t₁ := etaTilde₁_ge hη₁ hη₁₂ hη₃ hη₄
  have ht₃_nn : 0 ≤ t₃ := etaTilde₃_nonneg (hη₁.le.trans hη₁₂) hη₃_nn hη₄_nn
  have hr_nn : 0 ≤ r := riccatiRate_nonneg hρ hη₁ hη₁₂ hη₃_nn hη₃ hη₄_nn hη₄
  have hsub_j : nestedBall t ρ k j ⊆ Metric.closedBall (t : ℂ) ρ := by
    rw [← nestedBall_zero t ρ k]
    exact nestedBall_subset hρ.le (Nat.zero_le j) hjk.le
  have hzj : z ∈ nestedBall t ρ k j := nestedBall_subset hρ.le (Nat.le_succ j) hjk hz
  have hz0 : z ∈ Metric.closedBall (t : ℂ) ρ := hsub_j hzj
  set S : ℂ := ∑ l ∈ Finset.range (j + 1),
    riccatiResidual ω γ (riccatiIter ω γ sign l) z / (2 * (riccatiIter ω γ sign l z + γ z))
  have hS_bnd : ‖S‖ ≤ 17 * t₃ / (4 * η₁) := by
    have hterm : ∀ l ∈ Finset.range (j + 1),
        ‖riccatiResidual ω γ (riccatiIter ω γ sign l) z /
          (2 * (riccatiIter ω γ sign l z + γ z))‖ ≤ (t₃ / (2 * t₁)) * r ^ l := by
      intro l hl
      have hlj : l ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      have hR_l := (ih l hlj).2 z hzj
      have hd_l := (ih l hlj).1 z hzj
      rw [norm_div, norm_mul, Complex.norm_ofNat]
      calc
        ‖riccatiResidual ω γ (riccatiIter ω γ sign l) z‖ /
            (2 * ‖riccatiIter ω γ sign l z + γ z‖)
            ≤ (t₃ * r ^ l) / (2 * ‖riccatiIter ω γ sign l z + γ z‖) :=
          div_le_div_of_nonneg_right hR_l (by positivity)
        _ ≤ (t₃ * r ^ l) / (2 * t₁) :=
          div_le_div_of_nonneg_left (mul_nonneg ht₃_nn (pow_nonneg hr_nn l)) (by positivity)
            (by linarith [hd_l.1])
        _ = (t₃ / (2 * t₁)) * r ^ l := by ring
    have hsum_r : ∑ l ∈ Finset.range (j + 1), r ^ l ≤ 4 := by
      calc
        ∑ l ∈ Finset.range (j + 1), r ^ l ≤ ∑ l ∈ Finset.range (j + 1), (3 / 4 : ℝ) ^ l :=
          Finset.sum_le_sum fun l _ ↦ pow_le_pow_left₀ hr_nn hr l
        _ ≤ 4 := geom_sum_three_fourths_le_four (j + 1)
    have h2t : 2 * t₃ / t₁ ≤ 17 * t₃ / (4 * η₁) := by
      have hinv : 2 * t₃ / t₁ ≤ 2 * t₃ / ((8 / 17 : ℝ) * η₁) :=
        div_le_div_of_nonneg_left (mul_nonneg zero_le_two ht₃_nn) (by positivity) ht₁_ge
      have heq : 2 * t₃ / ((8 / 17 : ℝ) * η₁) = 17 * t₃ / (4 * η₁) := by
        field_simp [hη₁.ne']
        ring
      exact hinv.trans_eq heq
    calc
      ‖S‖ ≤ ∑ l ∈ Finset.range (j + 1),
          ‖riccatiResidual ω γ (riccatiIter ω γ sign l) z /
            (2 * (riccatiIter ω γ sign l z + γ z))‖ := norm_sum_le _ _
      _ ≤ ∑ l ∈ Finset.range (j + 1), (t₃ / (2 * t₁)) * r ^ l := Finset.sum_le_sum hterm
      _ = (t₃ / (2 * t₁)) * ∑ l ∈ Finset.range (j + 1), r ^ l := by rw [← Finset.mul_sum]
      _ ≤ (t₃ / (2 * t₁)) * 4 := mul_le_mul_of_nonneg_left hsum_r (by positivity)
      _ = 2 * t₃ / t₁ := by ring
      _ ≤ 17 * t₃ / (4 * η₁) := h2t
  have htel : riccatiIter ω γ sign (j + 1) z + γ z = sign * Complex.I * ω z + γ z - S :=
    riccatiIter_add_eq ω γ sign (j + 1) z
  have hnorm_a : ‖sign * Complex.I * ω z‖ = ‖ω z‖ := by
    rw [norm_mul, norm_mul, norm_eq_one_of_sq_eq_one hsign, Complex.norm_I, mul_one, one_mul]
  have hωz := hω_bnd z hz0
  have hγz := hγ_bnd z hz0
  rw [htel]
  refine ⟨?_, ?_⟩
  · have htri : ‖sign * Complex.I * ω z‖ ≤
        ‖sign * Complex.I * ω z + γ z - S‖ + (‖S‖ + ‖γ z‖) := by
      calc
        ‖sign * Complex.I * ω z‖
            = ‖(sign * Complex.I * ω z + γ z - S) + (S - γ z)‖ := by ring_nf
        _ ≤ ‖sign * Complex.I * ω z + γ z - S‖ + ‖S - γ z‖ := norm_add_le _ _
        _ ≤ ‖sign * Complex.I * ω z + γ z - S‖ + (‖S‖ + ‖γ z‖) :=
          add_le_add le_rfl (norm_sub_le _ _)
    rw [hnorm_a] at htri
    dsimp only [t₁, t₃] at htri ⊢
    rw [etaTilde₁_def]
    linarith [hωz.1]
  · calc
      ‖sign * Complex.I * ω z + γ z - S‖
          ≤ ‖sign * Complex.I * ω z + γ z‖ + ‖S‖ := norm_sub_le _ _
      _ ≤ ‖sign * Complex.I * ω z‖ + ‖γ z‖ + ‖S‖ := add_le_add (norm_add_le _ _) le_rfl
      _ = ‖ω z‖ + ‖γ z‖ + ‖S‖ := by rw [hnorm_a]
      _ ≤ η₂ + η₄ + 17 * t₃ / (4 * η₁) := add_le_add (add_le_add hωz.2 hγz) hS_bnd
      _ = etaTilde₂ η₁ η₂ η₃ η₄ := by rw [etaTilde₂_def]

/-- Full induction invariant on the concentric nested balls `B_j`: for every `j ≤ k` and every
`l ≤ j`, `x_l` is analytic on `B_j`, `η̃₁ ≤ ‖x_l(z) + γ(z)‖ ≤ η̃₂`, and
`‖R[x_l](z)‖ ≤ η̃₃ * r(k) ^ l` on `B_j`. -/
theorem riccatiIter_nestedBall_invariant (t ρ : ℝ) (hρ : 0 < ρ) (ω γ : ℂ → ℂ)
    (hω_ana : AnalyticOnNhd ℂ ω (Metric.closedBall (t : ℂ) ρ))
    (hγ_ana : AnalyticOnNhd ℂ γ (Metric.closedBall (t : ℂ) ρ))
    (η₁ η₂ η₃ η₄ : ℝ) (hη₁ : 0 < η₁)
    (hω_bnd : ∀ z ∈ Metric.closedBall (t : ℂ) ρ, η₁ ≤ ‖ω z‖ ∧ ‖ω z‖ ≤ η₂)
    (hω'_bnd : ∀ z ∈ Metric.closedBall (t : ℂ) ρ, ‖deriv ω z‖ ≤ η₃)
    (hη₃ : η₃ ≤ η₁ ^ 2 / 17)
    (hγ_bnd : ∀ z ∈ Metric.closedBall (t : ℂ) ρ, ‖γ z‖ ≤ η₄)
    (hη₄ : η₄ ≤ η₁ ^ 2 / (34 * η₂))
    {sign : ℂ} (hsign : sign ^ 2 = 1) {k : ℕ}
    (hr : riccatiRate η₁ η₂ η₃ η₄ ρ k ≤ 3 / 4) :
    ∀ j ≤ k, ∀ l ≤ j,
      AnalyticOnNhd ℂ (riccatiIter ω γ sign l) (nestedBall t ρ k j) ∧
        (∀ z ∈ nestedBall t ρ k j,
          etaTilde₁ η₁ η₂ η₃ η₄ ≤ ‖riccatiIter ω γ sign l z + γ z‖ ∧
            ‖riccatiIter ω γ sign l z + γ z‖ ≤ etaTilde₂ η₁ η₂ η₃ η₄) ∧
        (∀ z ∈ nestedBall t ρ k j,
          ‖riccatiResidual ω γ (riccatiIter ω γ sign l) z‖ ≤
            etaTilde₃ η₂ η₃ η₄ * (riccatiRate η₁ η₂ η₃ η₄ ρ k) ^ l) := by
  have ht_mem : (t : ℂ) ∈ Metric.closedBall (t : ℂ) ρ := Metric.mem_closedBall_self hρ.le
  have hη₁₂ : η₁ ≤ η₂ := (hω_bnd (t : ℂ) ht_mem).1.trans (hω_bnd (t : ℂ) ht_mem).2
  have hη₃_nn : 0 ≤ η₃ := (norm_nonneg _).trans (hω'_bnd (t : ℂ) ht_mem)
  have hη₄_nn : 0 ≤ η₄ := (norm_nonneg _).trans (hγ_bnd (t : ℂ) ht_mem)
  have ht₃_nn : 0 ≤ etaTilde₃ η₂ η₃ η₄ := etaTilde₃_nonneg (hη₁.le.trans hη₁₂) hη₃_nn hη₄_nn
  intro j
  induction j with
  | zero =>
    intro _ l hl
    have hl0 : l = 0 := Nat.le_zero.mp hl
    subst hl0
    rw [nestedBall_zero]
    refine ⟨?_, ?_, ?_⟩
    · have hfun : riccatiIter ω γ sign 0 = fun z ↦ sign * Complex.I * ω z := by
        ext z
        exact riccatiIter_zero ω γ sign z
      rw [hfun]
      exact (analyticOnNhd_const (v := sign * Complex.I)).mul hω_ana
    · intro z hz
      have hωz := hω_bnd z hz
      have hγz := hγ_bnd z hz
      have hnorm_a : ‖sign * Complex.I * ω z‖ = ‖ω z‖ := by
        rw [norm_mul, norm_mul, norm_eq_one_of_sq_eq_one hsign, Complex.norm_I, mul_one, one_mul]
      have hdiv_nn : 0 ≤ 17 * etaTilde₃ η₂ η₃ η₄ / (4 * η₁) := by positivity
      rw [riccatiIter_zero]
      refine ⟨?_, ?_⟩
      · have htri : ‖sign * Complex.I * ω z‖ ≤ ‖sign * Complex.I * ω z + γ z‖ + ‖γ z‖ := by
          calc
            ‖sign * Complex.I * ω z‖ = ‖(sign * Complex.I * ω z + γ z) - γ z‖ := by ring_nf
            _ ≤ ‖sign * Complex.I * ω z + γ z‖ + ‖γ z‖ := norm_sub_le _ _
        rw [hnorm_a] at htri
        rw [etaTilde₁_def]
        linarith [hωz.1]
      · calc
          ‖sign * Complex.I * ω z + γ z‖ ≤ ‖sign * Complex.I * ω z‖ + ‖γ z‖ := norm_add_le _ _
          _ = ‖ω z‖ + ‖γ z‖ := by rw [hnorm_a]
          _ ≤ η₂ + η₄ := add_le_add hωz.2 hγz
          _ ≤ etaTilde₂ η₁ η₂ η₃ η₄ := by
            rw [etaTilde₂_def]
            linarith
    · intro z hz
      have hωz := hω_bnd z hz
      have hω'z := hω'_bnd z hz
      have hγz := hγ_bnd z hz
      rw [riccatiResidual_riccatiIter_zero ω γ sign (hω_ana z hz).differentiableAt, hsign,
        sub_self, zero_mul, add_zero, pow_zero, mul_one]
      have h1 : ‖sign * Complex.I * deriv ω z‖ = ‖deriv ω z‖ := by
        rw [norm_mul, norm_mul, norm_eq_one_of_sq_eq_one hsign, Complex.norm_I, mul_one, one_mul]
      have h2 : ‖2 * sign * Complex.I * γ z * ω z‖ = 2 * ‖γ z‖ * ‖ω z‖ := by
        rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
          norm_eq_one_of_sq_eq_one hsign, Complex.norm_I, mul_one, mul_one]
      have hmul : 2 * ‖γ z‖ * ‖ω z‖ ≤ 2 * η₄ * η₂ := by
        have h2γ : 2 * ‖γ z‖ ≤ 2 * η₄ := by linarith
        exact mul_le_mul h2γ hωz.2 (norm_nonneg _) (by positivity)
      calc
        ‖sign * Complex.I * deriv ω z + 2 * sign * Complex.I * γ z * ω z‖
            ≤ ‖sign * Complex.I * deriv ω z‖ + ‖2 * sign * Complex.I * γ z * ω z‖ :=
          norm_add_le _ _
        _ = ‖deriv ω z‖ + 2 * ‖γ z‖ * ‖ω z‖ := by rw [h1, h2]
        _ ≤ η₃ + 2 * η₄ * η₂ := add_le_add hω'z hmul
        _ = etaTilde₃ η₂ η₃ η₄ := by
          rw [etaTilde₃_def]
          ring
  | succ j ih =>
    intro hj1
    have hjk : j < k := hj1
    have hk1 : 1 ≤ k := Nat.succ_le_of_lt (Nat.zero_le j |>.trans_lt hjk)
    have ihj := ih hjk.le
    have hsub_step : nestedBall t ρ k (j + 1) ⊆ nestedBall t ρ k j :=
      nestedBall_subset hρ.le (Nat.le_succ j) hjk
    intro l hl
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hl) with hlj | rfl
    · have hlj' : l ≤ j := Nat.lt_succ_iff.mp hlj
      obtain ⟨h_ana, h_bnd, h_res⟩ := ihj l hlj'
      exact ⟨h_ana.mono hsub_step, fun z hz ↦ h_bnd z (hsub_step hz),
        fun z hz ↦ h_res z (hsub_step hz)⟩
    · obtain ⟨hx_ana, hx_bnd, hR_bnd⟩ := ihj j le_rfl
      have hsub_j : nestedBall t ρ k j ⊆ Metric.closedBall (t : ℂ) ρ := by
        rw [← nestedBall_zero t ρ k]
        exact nestedBall_subset hρ.le (Nat.zero_le j) hjk.le
      have hω_j : AnalyticOnNhd ℂ ω (nestedBall t ρ k j) := hω_ana.mono hsub_j
      have hγ_j : AnalyticOnNhd ℂ γ (nestedBall t ρ k j) := hγ_ana.mono hsub_j
      have hR_j : AnalyticOnNhd ℂ (riccatiResidual ω γ (riccatiIter ω γ sign j))
          (nestedBall t ρ k j) := analyticOnNhd_riccatiResidual hω_j hγ_j hx_ana
      have ht₁_pos : 0 < etaTilde₁ η₁ η₂ η₃ η₄ := etaTilde₁_pos hη₁ hη₁₂ hη₃ hη₄
      refine ⟨?_, ?_, ?_⟩
      · have hfun : riccatiIter ω γ sign (j + 1) = fun z ↦
            riccatiIter ω γ sign j z -
              riccatiResidual ω γ (riccatiIter ω γ sign j) z /
                (2 * (riccatiIter ω γ sign j z + γ z)) :=
          funext (riccatiIter_succ ω γ sign j)
        rw [hfun]
        refine (hx_ana.mono hsub_step).sub ((hR_j.mono hsub_step).div ?_ ?_)
        · exact (analyticOnNhd_const (v := (2 : ℂ))).mul
            ((hx_ana.mono hsub_step).add (hγ_j.mono hsub_step))
        · intro z hz
          have hzj : z ∈ nestedBall t ρ k j := hsub_step hz
          have hne : riccatiIter ω γ sign j z + γ z ≠ 0 :=
            norm_pos_iff.mp (lt_of_lt_of_le ht₁_pos (hx_bnd z hzj).1)
          exact mul_ne_zero two_ne_zero hne
      · exact fun z hz ↦ riccatiIter_step_denom_bounds hρ hη₁ hη₁₂ hη₃_nn hη₃ hη₄_nn hη₄
          hω_bnd hγ_bnd hsign hjk hr (fun l hl' ↦ ⟨(ihj l hl').2.1, (ihj l hl').2.2⟩) hz
      · exact fun z hz ↦ riccatiIter_step_norm_le hρ hη₁ hη₁₂ hη₃_nn hη₃ hη₄_nn hη₄
          hω_ana hγ_ana hk1 hjk hr hx_ana hx_bnd hR_bnd hz

/-- Main analytic residual bound: under the hypotheses `η₁ ≤ |ω| ≤ η₂`, `|ω'| ≤ η₃ ≤ η₁ ^ 2 / 17`,
`|γ| ≤ η₄ ≤ η₁ ^ 2 / (34 * η₂)` on `closedBall (t : ℂ) ρ`, if `riccatiRate η₁ η₂ η₃ η₄ ρ k ≤ 3 / 4`
and `sign ^ 2 = 1`, then for every `j ≤ k`, `‖R[x_j](t)‖ ≤ η̃₃ * riccatiRate(k) ^ j`. -/
theorem riccatiResidual_riccatiIter_bound (t ρ : ℝ) (hρ : 0 < ρ) (ω γ : ℂ → ℂ)
    (hω_ana : AnalyticOnNhd ℂ ω (Metric.closedBall (t : ℂ) ρ))
    (hγ_ana : AnalyticOnNhd ℂ γ (Metric.closedBall (t : ℂ) ρ))
    (η₁ η₂ η₃ η₄ : ℝ) (hη₁ : 0 < η₁)
    (hω_bnd : ∀ z ∈ Metric.closedBall (t : ℂ) ρ, η₁ ≤ ‖ω z‖ ∧ ‖ω z‖ ≤ η₂)
    (hω'_bnd : ∀ z ∈ Metric.closedBall (t : ℂ) ρ, ‖deriv ω z‖ ≤ η₃)
    (hη₃ : η₃ ≤ η₁ ^ 2 / 17)
    (hγ_bnd : ∀ z ∈ Metric.closedBall (t : ℂ) ρ, ‖γ z‖ ≤ η₄)
    (hη₄ : η₄ ≤ η₁ ^ 2 / (34 * η₂))
    {sign : ℂ} (hsign : sign ^ 2 = 1) {k : ℕ}
    (hr : riccatiRate η₁ η₂ η₃ η₄ ρ k ≤ 3 / 4) {j : ℕ} (hj : j ≤ k) :
    ‖riccatiResidual ω γ (riccatiIter ω γ sign j) (t : ℂ)‖ ≤
      etaTilde₃ η₂ η₃ η₄ * (riccatiRate η₁ η₂ η₃ η₄ ρ k) ^ j := by
  have hinv := riccatiIter_nestedBall_invariant t ρ hρ ω γ hω_ana hγ_ana η₁ η₂ η₃ η₄ hη₁
    hω_bnd hω'_bnd hη₃ hγ_bnd hη₄ hsign hr k le_rfl j hj
  exact hinv.2.2 (t : ℂ) (mem_nestedBall_self hρ.le le_rfl)

/-- Specialization of `riccatiResidual_riccatiIter_bound` to the positive initialization `sign = 1`
(`x₀ = i * ω`). -/
theorem riccatiResidual_riccatiIter_one_bound (t ρ : ℝ) (hρ : 0 < ρ) (ω γ : ℂ → ℂ)
    (hω_ana : AnalyticOnNhd ℂ ω (Metric.closedBall (t : ℂ) ρ))
    (hγ_ana : AnalyticOnNhd ℂ γ (Metric.closedBall (t : ℂ) ρ))
    (η₁ η₂ η₃ η₄ : ℝ) (hη₁ : 0 < η₁)
    (hω_bnd : ∀ z ∈ Metric.closedBall (t : ℂ) ρ, η₁ ≤ ‖ω z‖ ∧ ‖ω z‖ ≤ η₂)
    (hω'_bnd : ∀ z ∈ Metric.closedBall (t : ℂ) ρ, ‖deriv ω z‖ ≤ η₃)
    (hη₃ : η₃ ≤ η₁ ^ 2 / 17)
    (hγ_bnd : ∀ z ∈ Metric.closedBall (t : ℂ) ρ, ‖γ z‖ ≤ η₄)
    (hη₄ : η₄ ≤ η₁ ^ 2 / (34 * η₂))
    {k : ℕ} (hr : riccatiRate η₁ η₂ η₃ η₄ ρ k ≤ 3 / 4) {j : ℕ} (hj : j ≤ k) :
    ‖riccatiResidual ω γ (riccatiIter ω γ 1 j) (t : ℂ)‖ ≤
      etaTilde₃ η₂ η₃ η₄ * (riccatiRate η₁ η₂ η₃ η₄ ρ k) ^ j :=
  riccatiResidual_riccatiIter_bound t ρ hρ ω γ hω_ana hγ_ana η₁ η₂ η₃ η₄ hη₁
    hω_bnd hω'_bnd hη₃ hγ_bnd hη₄ (by norm_num) hr hj

/-- Pointwise analyticity of `riccatiIter ω γ sign j` at `(t : ℂ)` for `j ≤ k`. -/
theorem riccatiIter_analyticAt_real (t ρ : ℝ) (hρ : 0 < ρ) (ω γ : ℂ → ℂ)
    (hω_ana : AnalyticOnNhd ℂ ω (Metric.closedBall (t : ℂ) ρ))
    (hγ_ana : AnalyticOnNhd ℂ γ (Metric.closedBall (t : ℂ) ρ))
    (η₁ η₂ η₃ η₄ : ℝ) (hη₁ : 0 < η₁)
    (hω_bnd : ∀ z ∈ Metric.closedBall (t : ℂ) ρ, η₁ ≤ ‖ω z‖ ∧ ‖ω z‖ ≤ η₂)
    (hω'_bnd : ∀ z ∈ Metric.closedBall (t : ℂ) ρ, ‖deriv ω z‖ ≤ η₃)
    (hη₃ : η₃ ≤ η₁ ^ 2 / 17)
    (hγ_bnd : ∀ z ∈ Metric.closedBall (t : ℂ) ρ, ‖γ z‖ ≤ η₄)
    (hη₄ : η₄ ≤ η₁ ^ 2 / (34 * η₂))
    {sign : ℂ} (hsign : sign ^ 2 = 1) {k : ℕ}
    (hr : riccatiRate η₁ η₂ η₃ η₄ ρ k ≤ 3 / 4) {j : ℕ} (hj : j ≤ k) :
    AnalyticAt ℂ (riccatiIter ω γ sign j) (t : ℂ) := by
  have hinv := riccatiIter_nestedBall_invariant t ρ hρ ω γ hω_ana hγ_ana η₁ η₂ η₃ η₄ hη₁
    hω_bnd hω'_bnd hη₃ hγ_bnd hη₄ hsign hr k le_rfl j hj
  exact hinv.1 (t : ℂ) (mem_nestedBall_self hρ.le le_rfl)

/-- Real-axis derivative agreement for complex-differentiable functions `x : ℂ → ℂ`. -/
theorem deriv_comp_ofReal_eq {x : ℂ → ℂ} {t : ℝ} (hx : DifferentiableAt ℂ x (t : ℂ)) :
    deriv (fun s : ℝ ↦ x s) t = deriv x (t : ℂ) :=
  hx.hasDerivAt.comp_ofReal.deriv

private theorem complex_ofReal_re_eq_of_im_eq_zero {z : ℂ} (hz : z.im = 0) :
    ((z.re : ℝ) : ℂ) = z := by
  apply Complex.ext
  · rfl
  · simp [hz]

/-- Bridge between `riccatiResidualReal` (using real parts of `ω, γ`) and `riccatiResidual` at
a real point `t : ℝ` where `ω` and `γ` take real values and `x` is complex differentiable. -/
theorem riccatiResidualReal_comp_ofReal {ω γ x : ℂ → ℂ} {t : ℝ}
    (hx : DifferentiableAt ℂ x (t : ℂ)) (hω : (ω (t : ℂ)).im = 0)
    (hγ : (γ (t : ℂ)).im = 0) :
    riccatiResidualReal (fun s ↦ (ω s).re) (fun s ↦ (γ s).re) (fun s : ℝ ↦ x s) t =
      riccatiResidual ω γ x (t : ℂ) := by
  rw [riccatiResidualReal_apply, riccatiResidual_apply, deriv_comp_ofReal_eq hx,
    complex_ofReal_re_eq_of_im_eq_zero hω, complex_ofReal_re_eq_of_im_eq_zero hγ]

/-- Bridge between `riccatiResidualReal ω₀ γ₀` and `riccatiResidual ω γ` when `ω` and `γ` agree
with real-valued functions `ω₀, γ₀` at `(t : ℂ)`. -/
theorem riccatiResidualReal_comp_ofReal_eq {ω₀ γ₀ : ℝ → ℝ} {ω γ x : ℂ → ℂ} {t : ℝ}
    (hx : DifferentiableAt ℂ x (t : ℂ)) (hω : ω (t : ℂ) = (ω₀ t : ℂ))
    (hγ : γ (t : ℂ) = (γ₀ t : ℂ)) :
    riccatiResidualReal ω₀ γ₀ (fun s : ℝ ↦ x s) t = riccatiResidual ω γ x (t : ℂ) := by
  rw [riccatiResidualReal_apply, riccatiResidual_apply, deriv_comp_ofReal_eq hx, hω, hγ]

/-- Real-axis residual bound for the restriction `s ↦ riccatiIter ω γ sign j s` when `ω(t), γ(t)`
are real-valued. -/
theorem riccatiResidualReal_riccatiIter_bound (t ρ : ℝ) (hρ : 0 < ρ) (ω γ : ℂ → ℂ)
    (hω_ana : AnalyticOnNhd ℂ ω (Metric.closedBall (t : ℂ) ρ))
    (hγ_ana : AnalyticOnNhd ℂ γ (Metric.closedBall (t : ℂ) ρ))
    (hω_im : (ω (t : ℂ)).im = 0) (hγ_im : (γ (t : ℂ)).im = 0)
    (η₁ η₂ η₃ η₄ : ℝ) (hη₁ : 0 < η₁)
    (hω_bnd : ∀ z ∈ Metric.closedBall (t : ℂ) ρ, η₁ ≤ ‖ω z‖ ∧ ‖ω z‖ ≤ η₂)
    (hω'_bnd : ∀ z ∈ Metric.closedBall (t : ℂ) ρ, ‖deriv ω z‖ ≤ η₃)
    (hη₃ : η₃ ≤ η₁ ^ 2 / 17)
    (hγ_bnd : ∀ z ∈ Metric.closedBall (t : ℂ) ρ, ‖γ z‖ ≤ η₄)
    (hη₄ : η₄ ≤ η₁ ^ 2 / (34 * η₂))
    {sign : ℂ} (hsign : sign ^ 2 = 1) {k : ℕ}
    (hr : riccatiRate η₁ η₂ η₃ η₄ ρ k ≤ 3 / 4) {j : ℕ} (hj : j ≤ k) :
    ‖riccatiResidualReal (fun s ↦ (ω s).re) (fun s ↦ (γ s).re)
        (fun s : ℝ ↦ riccatiIter ω γ sign j s) t‖ ≤
      etaTilde₃ η₂ η₃ η₄ * (riccatiRate η₁ η₂ η₃ η₄ ρ k) ^ j := by
  have hx_diff : DifferentiableAt ℂ (riccatiIter ω γ sign j) (t : ℂ) :=
    (riccatiIter_analyticAt_real t ρ hρ ω γ hω_ana hγ_ana η₁ η₂ η₃ η₄ hη₁ hω_bnd hω'_bnd hη₃
      hγ_bnd hη₄ hsign hr hj).differentiableAt
  rw [riccatiResidualReal_comp_ofReal hx_diff hω_im hγ_im]
  exact riccatiResidual_riccatiIter_bound t ρ hρ ω γ hω_ana hγ_ana η₁ η₂ η₃ η₄ hη₁
    hω_bnd hω'_bnd hη₃ hγ_bnd hη₄ hsign hr hj

/-- Real-axis residual bound for explicit real coefficient functions `ω₀, γ₀ : ℝ → ℝ` matching
`ω, γ` at `(t : ℂ)`. -/
theorem riccatiResidualReal_riccatiIter_bound_of_eq (t ρ : ℝ) (hρ : 0 < ρ)
    (ω₀ γ₀ : ℝ → ℝ) (ω γ : ℂ → ℂ)
    (hω_ana : AnalyticOnNhd ℂ ω (Metric.closedBall (t : ℂ) ρ))
    (hγ_ana : AnalyticOnNhd ℂ γ (Metric.closedBall (t : ℂ) ρ))
    (hω_eq : ω (t : ℂ) = (ω₀ t : ℂ)) (hγ_eq : γ (t : ℂ) = (γ₀ t : ℂ))
    (η₁ η₂ η₃ η₄ : ℝ) (hη₁ : 0 < η₁)
    (hω_bnd : ∀ z ∈ Metric.closedBall (t : ℂ) ρ, η₁ ≤ ‖ω z‖ ∧ ‖ω z‖ ≤ η₂)
    (hω'_bnd : ∀ z ∈ Metric.closedBall (t : ℂ) ρ, ‖deriv ω z‖ ≤ η₃)
    (hη₃ : η₃ ≤ η₁ ^ 2 / 17)
    (hγ_bnd : ∀ z ∈ Metric.closedBall (t : ℂ) ρ, ‖γ z‖ ≤ η₄)
    (hη₄ : η₄ ≤ η₁ ^ 2 / (34 * η₂))
    {sign : ℂ} (hsign : sign ^ 2 = 1) {k : ℕ}
    (hr : riccatiRate η₁ η₂ η₃ η₄ ρ k ≤ 3 / 4) {j : ℕ} (hj : j ≤ k) :
    ‖riccatiResidualReal ω₀ γ₀ (fun s : ℝ ↦ riccatiIter ω γ sign j s) t‖ ≤
      etaTilde₃ η₂ η₃ η₄ * (riccatiRate η₁ η₂ η₃ η₄ ρ k) ^ j := by
  have hx_diff : DifferentiableAt ℂ (riccatiIter ω γ sign j) (t : ℂ) :=
    (riccatiIter_analyticAt_real t ρ hρ ω γ hω_ana hγ_ana η₁ η₂ η₃ η₄ hη₁ hω_bnd hω'_bnd hη₃
      hγ_bnd hη₄ hsign hr hj).differentiableAt
  rw [riccatiResidualReal_comp_ofReal_eq hx_diff hω_eq hγ_eq]
  exact riccatiResidual_riccatiIter_bound t ρ hρ ω γ hω_ana hγ_ana η₁ η₂ η₃ η₄ hη₁
    hω_bnd hω'_bnd hη₃ hγ_bnd hη₄ hsign hr hj

/-! ### 4. Superasymptotic Approximation -/

private lemma two_hundred_thirteen_div_640_le_exp_neg_one :
    (213 / 640 : ℝ) ≤ Real.exp (-1) := by
  have h : (0.36787944116 : ℝ) < Real.exp (-1) := Real.exp_neg_one_gt_d9
  linarith

private theorem exists_superasymptotic_k {ρ η₁ η₂ η₃ η₄ : ℝ} (hρ : 0 < ρ) (hη₁ : 0 < η₁)
    (hη₁₂ : η₁ ≤ η₂) (hη₃_nn : 0 ≤ η₃) (hη₃ : η₃ ≤ η₁ ^ 2 / 17) (hη₄_nn : 0 ≤ η₄)
    (hη₄ : η₄ ≤ η₁ ^ 2 / (34 * η₂)) :
    ∃ k : ℕ, riccatiRate η₁ η₂ η₃ η₄ ρ k ≤ 3 / 4 ∧
      etaTilde₃ η₂ η₃ η₄ * (riccatiRate η₁ η₂ η₃ η₄ ρ k) ^ k ≤
        Real.exp 1 * etaTilde₃ η₂ η₃ η₄ *
          Real.exp (-1 / (5 * riccatiAlpha η₁ η₂ η₃ η₄ ρ)) := by
  set α := riccatiAlpha η₁ η₂ η₃ η₄ ρ
  have hα_pos : 0 < α := riccatiAlpha_pos hρ hη₁ hη₁₂ hη₃_nn hη₃ hη₄_nn hη₄
  have ht₃_nn : 0 ≤ etaTilde₃ η₂ η₃ η₄ := etaTilde₃_nonneg (hη₁.le.trans hη₁₂) hη₃_nn hη₄_nn
  let k : ℕ := Nat.floor (1 / (5 * α))
  refine ⟨k, ?_, ?_⟩
  · have hk_le : (k : ℝ) ≤ 1 / (5 * α) := Nat.floor_le (by positivity)
    have hαk_le : α * (k : ℝ) ≤ 1 / 5 := by
      calc
        α * (k : ℝ) ≤ α * (1 / (5 * α)) := mul_le_mul_of_nonneg_left hk_le hα_pos.le
        _ = 1 / 5 := by field_simp [hα_pos.ne']
    have hquad_le : etaTilde₃ η₂ η₃ η₄ / (4 * (etaTilde₁ η₁ η₂ η₃ η₄) ^ 2) ≤ 17 / 128 :=
      etaTilde₃_div_sq_le hη₁ hη₁₂ hη₃ hη₄
    rw [riccatiRate_def]
    change α * (k : ℝ) + etaTilde₃ η₂ η₃ η₄ / (4 * (etaTilde₁ η₁ η₂ η₃ η₄) ^ 2) ≤ 3 / 4
    linarith
  · have hk_le : (k : ℝ) ≤ 1 / (5 * α) := Nat.floor_le (by positivity)
    have hk_gt : 1 / (5 * α) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hαk_le : α * (k : ℝ) ≤ 1 / 5 := by
      calc
        α * (k : ℝ) ≤ α * (1 / (5 * α)) := mul_le_mul_of_nonneg_left hk_le hα_pos.le
        _ = 1 / 5 := by field_simp [hα_pos.ne']
    have hquad_le : etaTilde₃ η₂ η₃ η₄ / (4 * (etaTilde₁ η₁ η₂ η₃ η₄) ^ 2) ≤ 17 / 128 :=
      etaTilde₃_div_sq_le hη₁ hη₁₂ hη₃ hη₄
    have hr_le_exp : riccatiRate η₁ η₂ η₃ η₄ ρ k ≤ Real.exp (-1) := by
      rw [riccatiRate_def]
      have hsum_le : α * (k : ℝ) + etaTilde₃ η₂ η₃ η₄ / (4 * (etaTilde₁ η₁ η₂ η₃ η₄) ^ 2) ≤
          213 / 640 := by
        linarith
      exact hsum_le.trans two_hundred_thirteen_div_640_le_exp_neg_one
    have hr_nn : 0 ≤ riccatiRate η₁ η₂ η₃ η₄ ρ k :=
      riccatiRate_nonneg hρ hη₁ hη₁₂ hη₃_nn hη₃ hη₄_nn hη₄
    have hpow : (riccatiRate η₁ η₂ η₃ η₄ ρ k) ^ k ≤
        Real.exp 1 * Real.exp (-1 / (5 * α)) := by
      have h1 : (riccatiRate η₁ η₂ η₃ η₄ ρ k) ^ k ≤ (Real.exp (-1)) ^ k :=
        pow_le_pow_left₀ hr_nn hr_le_exp k
      have h2 : (Real.exp (-1)) ^ k = Real.exp (-(k : ℝ)) := by
        rw [← Real.exp_nat_mul]
        ring_nf
      have h3 : -(k : ℝ) ≤ 1 + (-1 / (5 * α)) := by
        have hdiv : (-1 : ℝ) / (5 * α) = -(1 / (5 * α)) := by ring
        linarith
      have h4 : Real.exp (-(k : ℝ)) ≤ Real.exp (1 + (-1 / (5 * α))) :=
        Real.exp_le_exp.mpr h3
      rw [Real.exp_add] at h4
      exact h1.trans (h2 ▸ h4)
    calc
      etaTilde₃ η₂ η₃ η₄ * (riccatiRate η₁ η₂ η₃ η₄ ρ k) ^ k
          ≤ etaTilde₃ η₂ η₃ η₄ * (Real.exp 1 * Real.exp (-1 / (5 * α))) :=
        mul_le_mul_of_nonneg_left hpow ht₃_nn
      _ = Real.exp 1 * etaTilde₃ η₂ η₃ η₄ * Real.exp (-1 / (5 * α)) := by ring

/-- Superasymptotic approximation: under the analytic coefficient bounds on `closedBall (t : ℂ) ρ`,
choosing `k = ⌊1 / (5 * α)⌋` achieves `‖R[x_k](t)‖ ≤ exp 1 * η̃₃ * exp (-1 / (5 * α))`. -/
theorem riccatiResidual_superasymptotic (t ρ : ℝ) (hρ : 0 < ρ) (ω γ : ℂ → ℂ)
    (hω_ana : AnalyticOnNhd ℂ ω (Metric.closedBall (t : ℂ) ρ))
    (hγ_ana : AnalyticOnNhd ℂ γ (Metric.closedBall (t : ℂ) ρ))
    (η₁ η₂ η₃ η₄ : ℝ) (hη₁ : 0 < η₁)
    (hω_bnd : ∀ z ∈ Metric.closedBall (t : ℂ) ρ, η₁ ≤ ‖ω z‖ ∧ ‖ω z‖ ≤ η₂)
    (hω'_bnd : ∀ z ∈ Metric.closedBall (t : ℂ) ρ, ‖deriv ω z‖ ≤ η₃)
    (hη₃ : η₃ ≤ η₁ ^ 2 / 17)
    (hγ_bnd : ∀ z ∈ Metric.closedBall (t : ℂ) ρ, ‖γ z‖ ≤ η₄)
    (hη₄ : η₄ ≤ η₁ ^ 2 / (34 * η₂))
    {sign : ℂ} (hsign : sign ^ 2 = 1) :
    ∃ k : ℕ, ‖riccatiResidual ω γ (riccatiIter ω γ sign k) (t : ℂ)‖ ≤
      Real.exp 1 * etaTilde₃ η₂ η₃ η₄ * Real.exp (-1 / (5 * riccatiAlpha η₁ η₂ η₃ η₄ ρ)) := by
  have ht_mem : (t : ℂ) ∈ Metric.closedBall (t : ℂ) ρ := Metric.mem_closedBall_self hρ.le
  have hη₁₂ : η₁ ≤ η₂ := (hω_bnd (t : ℂ) ht_mem).1.trans (hω_bnd (t : ℂ) ht_mem).2
  have hη₃_nn : 0 ≤ η₃ := (norm_nonneg _).trans (hω'_bnd (t : ℂ) ht_mem)
  have hη₄_nn : 0 ≤ η₄ := (norm_nonneg _).trans (hγ_bnd (t : ℂ) ht_mem)
  obtain ⟨k, hr_le, hbound⟩ :=
    exists_superasymptotic_k hρ hη₁ hη₁₂ hη₃_nn hη₃ hη₄_nn hη₄
  refine ⟨k, ?_⟩
  exact (riccatiResidual_riccatiIter_bound t ρ hρ ω γ hω_ana hγ_ana η₁ η₂ η₃ η₄ hη₁
    hω_bnd hω'_bnd hη₃ hγ_bnd hη₄ hsign hr_le le_rfl).trans hbound

/-- Superasymptotic approximation specialized to the positive initialization `sign = 1`. -/
theorem riccatiResidual_superasymptotic_one (t ρ : ℝ) (hρ : 0 < ρ) (ω γ : ℂ → ℂ)
    (hω_ana : AnalyticOnNhd ℂ ω (Metric.closedBall (t : ℂ) ρ))
    (hγ_ana : AnalyticOnNhd ℂ γ (Metric.closedBall (t : ℂ) ρ))
    (η₁ η₂ η₃ η₄ : ℝ) (hη₁ : 0 < η₁)
    (hω_bnd : ∀ z ∈ Metric.closedBall (t : ℂ) ρ, η₁ ≤ ‖ω z‖ ∧ ‖ω z‖ ≤ η₂)
    (hω'_bnd : ∀ z ∈ Metric.closedBall (t : ℂ) ρ, ‖deriv ω z‖ ≤ η₃)
    (hη₃ : η₃ ≤ η₁ ^ 2 / 17)
    (hγ_bnd : ∀ z ∈ Metric.closedBall (t : ℂ) ρ, ‖γ z‖ ≤ η₄)
    (hη₄ : η₄ ≤ η₁ ^ 2 / (34 * η₂)) :
    ∃ k : ℕ, ‖riccatiResidual ω γ (riccatiIter ω γ 1 k) (t : ℂ)‖ ≤
      Real.exp 1 * etaTilde₃ η₂ η₃ η₄ * Real.exp (-1 / (5 * riccatiAlpha η₁ η₂ η₃ η₄ ρ)) :=
  riccatiResidual_superasymptotic t ρ hρ ω γ hω_ana hγ_ana η₁ η₂ η₃ η₄ hη₁
    hω_bnd hω'_bnd hη₃ hγ_bnd hη₄ (by norm_num)

/-- Real-axis superasymptotic approximation when `ω(t)` and `γ(t)` are real-valued. -/
theorem riccatiResidualReal_superasymptotic (t ρ : ℝ) (hρ : 0 < ρ) (ω γ : ℂ → ℂ)
    (hω_ana : AnalyticOnNhd ℂ ω (Metric.closedBall (t : ℂ) ρ))
    (hγ_ana : AnalyticOnNhd ℂ γ (Metric.closedBall (t : ℂ) ρ))
    (hω_im : (ω (t : ℂ)).im = 0) (hγ_im : (γ (t : ℂ)).im = 0)
    (η₁ η₂ η₃ η₄ : ℝ) (hη₁ : 0 < η₁)
    (hω_bnd : ∀ z ∈ Metric.closedBall (t : ℂ) ρ, η₁ ≤ ‖ω z‖ ∧ ‖ω z‖ ≤ η₂)
    (hω'_bnd : ∀ z ∈ Metric.closedBall (t : ℂ) ρ, ‖deriv ω z‖ ≤ η₃)
    (hη₃ : η₃ ≤ η₁ ^ 2 / 17)
    (hγ_bnd : ∀ z ∈ Metric.closedBall (t : ℂ) ρ, ‖γ z‖ ≤ η₄)
    (hη₄ : η₄ ≤ η₁ ^ 2 / (34 * η₂))
    {sign : ℂ} (hsign : sign ^ 2 = 1) :
    ∃ k : ℕ,
      ‖riccatiResidualReal (fun s ↦ (ω s).re) (fun s ↦ (γ s).re)
          (fun s : ℝ ↦ riccatiIter ω γ sign k s) t‖ ≤
        Real.exp 1 * etaTilde₃ η₂ η₃ η₄ *
          Real.exp (-1 / (5 * riccatiAlpha η₁ η₂ η₃ η₄ ρ)) := by
  have ht_mem : (t : ℂ) ∈ Metric.closedBall (t : ℂ) ρ := Metric.mem_closedBall_self hρ.le
  have hη₁₂ : η₁ ≤ η₂ := (hω_bnd (t : ℂ) ht_mem).1.trans (hω_bnd (t : ℂ) ht_mem).2
  have hη₃_nn : 0 ≤ η₃ := (norm_nonneg _).trans (hω'_bnd (t : ℂ) ht_mem)
  have hη₄_nn : 0 ≤ η₄ := (norm_nonneg _).trans (hγ_bnd (t : ℂ) ht_mem)
  obtain ⟨k, hr_le, hbound⟩ :=
    exists_superasymptotic_k hρ hη₁ hη₁₂ hη₃_nn hη₃ hη₄_nn hη₄
  refine ⟨k, ?_⟩
  exact (riccatiResidualReal_riccatiIter_bound t ρ hρ ω γ hω_ana hγ_ana hω_im hγ_im
    η₁ η₂ η₃ η₄ hη₁ hω_bnd hω'_bnd hη₃ hγ_bnd hη₄ hsign hr_le le_rfl).trans hbound

end Papers.arxiv_2212_06924

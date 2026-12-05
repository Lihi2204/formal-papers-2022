module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhao Zhang, Giuseppe Mussardo, "Hidden
   Bethe states in a partially integrable model", arXiv:2205.03425 (v1),
   https://arxiv.org/abs/2205.03425v1, DOI: https://doi.org/10.1103/PhysRevB.106.134420. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Polynomial Factorizations for Mixed-Color Yang–Baxter Residuals

Algebraic polynomial factorizations and unreduced cross-multiplied residuals for the mixed-color
three-particle Yang–Baxter equations `\eqref{eq:YBE}` from Section IV of Zhang and Mussardo
(`arXiv:2205.03425v1`), separated from `YangBaxter.lean` to keep elaboration lightweight.

## Main declarations

- **Cleared polynomial factorizations**: `ybe1_poly_factor`, `ybe2_poly_factor`.
- **Unreduced mixed-color residuals**: `unreducedMixedYBE1`, `unreducedMixedYBE1_def`,
  `unreducedMixedYBE2`, `unreducedMixedYBE2_def`, `unreducedMixedYBE_factors`,
  `unreducedMixedYBE_forall_delta_iff`.
-/

public section

namespace Papers.arxiv_2205_03425

private lemma cubic_eq_of_coeffs {Δ a₃ a₂ a₁ a₀ b₃ b₂ b₁ b₀ : ℂ}
    (h₃ : a₃ = b₃) (h₂ : a₂ = b₂) (h₁ : a₁ = b₁) (h₀ : a₀ = b₀) :
    a₃ * Δ ^ 3 + a₂ * Δ ^ 2 + a₁ * Δ + a₀ =
      b₃ * Δ ^ 3 + b₂ * Δ ^ 2 + b₁ * Δ + b₀ := by
  rw [h₃, h₂, h₁, h₀]

private lemma lin3_expand (a₀ a₁ b₀ b₁ c₀ c₁ Δ : ℂ) :
    (a₀ + a₁ * Δ) * (b₀ + b₁ * Δ) * (c₀ + c₁ * Δ) =
      (a₁ * b₁ * c₁) * Δ ^ 3 +
      (a₁ * b₁ * c₀ + a₁ * b₀ * c₁ + a₀ * b₁ * c₁) * Δ ^ 2 +
      (a₁ * b₀ * c₀ + a₀ * b₁ * c₀ + a₀ * b₀ * c₁) * Δ +
      (a₀ * b₀ * c₀) := by ring

private lemma lin2_expand (a₀ a₁ b₀ b₁ Δ : ℂ) :
    (a₀ + a₁ * Δ) * (b₀ + b₁ * Δ) =
      (a₁ * b₁) * Δ ^ 2 + (a₁ * b₀ + a₀ * b₁) * Δ + (a₀ * b₀) := by ring

private lemma cubic_comb3 (s₁ s₂ s₃ Δ x₃ x₂ x₁ x₀ y₃ y₂ y₁ y₀ z₃ z₂ z₁ z₀ : ℂ) :
    s₁ * (x₃ * Δ ^ 3 + x₂ * Δ ^ 2 + x₁ * Δ + x₀) -
      s₂ * (y₃ * Δ ^ 3 + y₂ * Δ ^ 2 + y₁ * Δ + y₀) -
      s₃ * (z₃ * Δ ^ 3 + z₂ * Δ ^ 2 + z₁ * Δ + z₀) =
    (s₁ * x₃ - s₂ * y₃ - s₃ * z₃) * Δ ^ 3 +
    (s₁ * x₂ - s₂ * y₂ - s₃ * z₂) * Δ ^ 2 +
    (s₁ * x₁ - s₂ * y₁ - s₃ * z₁) * Δ +
    (s₁ * x₀ - s₂ * y₀ - s₃ * z₀) := by ring

private lemma ybe1_t1 (d Δ μᵢ μⱼ μₖ : ℂ) :
    (-(μⱼ * μₖ + 1 + 2 * Δ * μₖ) * -((μᵢ - 1) * (μₖ - 1)) * -(μᵢ * μⱼ + 1 + 2 * Δ * μⱼ)) *
        (d * (μᵢ * μₖ + 1 + 2 * Δ * μᵢ)) =
      (μᵢ - 1) * (μₖ - 1) * (-d * ((μⱼ * μₖ + 1 + 2 * μₖ * Δ) *
        (μᵢ * μⱼ + 1 + 2 * μⱼ * Δ) * (μᵢ * μₖ + 1 + 2 * μᵢ * Δ))) := by ring

private lemma ybe1_t2 (d Δ μᵢ μⱼ μₖ : ℂ) :
    (-((μᵢ - 1) * (μⱼ - 1)) * -(μᵢ * μₖ + 1 + 2 * Δ * μₖ) * -((μⱼ - 1) * (μₖ - 1))) *
        ((μⱼ * μₖ + 1 + 2 * Δ * μⱼ) * d * (μᵢ * μⱼ + 1 + 2 * Δ * μᵢ)) =
      (μᵢ - 1) * (μₖ - 1) * (-((μⱼ - 1) ^ 2 * d) * ((μᵢ * μₖ + 1 + 2 * μₖ * Δ) *
        (μⱼ * μₖ + 1 + 2 * μⱼ * Δ) * (μᵢ * μⱼ + 1 + 2 * μᵢ * Δ))) := by ring

private lemma ybe1_t3 (Δ μᵢ μⱼ μₖ : ℂ) :
    (-(μᵢ - μⱼ) * -((μᵢ - 1) * (μₖ - 1)) * -(μⱼ - μₖ)) *
        ((μⱼ * μₖ + 1 + 2 * Δ * μⱼ) * (μᵢ * μₖ + 1 + 2 * Δ * μᵢ) *
          (μᵢ * μⱼ + 1 + 2 * Δ * μᵢ)) =
      (μᵢ - 1) * (μₖ - 1) * (-((μᵢ - μⱼ) * (μⱼ - μₖ)) * ((μⱼ * μₖ + 1 + 2 * μⱼ * Δ) *
        (μᵢ * μₖ + 1 + 2 * μᵢ * Δ) * (μᵢ * μⱼ + 1 + 2 * μᵢ * Δ))) := by ring

private lemma ybe1_rhs (Δ μᵢ μⱼ μₖ : ℂ) :
    4 * Δ * (Δ + 1) * (μᵢ - 1) * (μᵢ - μⱼ) * (μᵢ - μₖ) * (μⱼ - μₖ) * (μₖ - 1) *
        (2 * Δ * μᵢ * μⱼ + μᵢ * μⱼ ^ 2 + μᵢ * μⱼ * μₖ - 2 * μᵢ * μⱼ + μᵢ + μⱼ) =
      (μᵢ - 1) * (μₖ - 1) *
        ((8 * μᵢ * μⱼ * (μᵢ - μⱼ) * (μᵢ - μₖ) * (μⱼ - μₖ)) * Δ ^ 3 +
         (4 * (μᵢ - μⱼ) * (μᵢ - μₖ) * (μⱼ - μₖ) *
           (μᵢ * μⱼ ^ 2 + μᵢ * μⱼ * μₖ + μᵢ + μⱼ)) * Δ ^ 2 +
         (4 * (μᵢ - μⱼ) * (μᵢ - μₖ) * (μⱼ - μₖ) *
           (μᵢ * μⱼ ^ 2 + μᵢ * μⱼ * μₖ - 2 * μᵢ * μⱼ + μᵢ + μⱼ)) * Δ + 0) := by ring

private lemma ybe1_c3 (μᵢ μⱼ μₖ : ℂ) :
    -((μᵢ * μⱼ - 2 * μᵢ + 1) * (μⱼ * μₖ - 2 * μⱼ + 1)) * (2 * μₖ * (2 * μⱼ) * (2 * μᵢ)) -
      -((μⱼ - 1) ^ 2 * (μᵢ * μₖ - 2 * μᵢ + 1)) * (2 * μₖ * (2 * μⱼ) * (2 * μᵢ)) -
      -((μᵢ - μⱼ) * (μⱼ - μₖ)) * (2 * μⱼ * (2 * μᵢ) * (2 * μᵢ)) =
      8 * μᵢ * μⱼ * (μᵢ - μⱼ) * (μᵢ - μₖ) * (μⱼ - μₖ) := by ring

private lemma ybe1_c2 (μᵢ μⱼ μₖ : ℂ) :
    -((μᵢ * μⱼ - 2 * μᵢ + 1) * (μⱼ * μₖ - 2 * μⱼ + 1)) *
        (2 * μₖ * (2 * μⱼ) * (μᵢ * μₖ + 1) + 2 * μₖ * (μᵢ * μⱼ + 1) * (2 * μᵢ) +
          (μⱼ * μₖ + 1) * (2 * μⱼ) * (2 * μᵢ)) -
      -((μⱼ - 1) ^ 2 * (μᵢ * μₖ - 2 * μᵢ + 1)) *
        (2 * μₖ * (2 * μⱼ) * (μᵢ * μⱼ + 1) + 2 * μₖ * (μⱼ * μₖ + 1) * (2 * μᵢ) +
          (μᵢ * μₖ + 1) * (2 * μⱼ) * (2 * μᵢ)) -
      -((μᵢ - μⱼ) * (μⱼ - μₖ)) *
        (2 * μⱼ * (2 * μᵢ) * (μᵢ * μⱼ + 1) + 2 * μⱼ * (μᵢ * μₖ + 1) * (2 * μᵢ) +
          (μⱼ * μₖ + 1) * (2 * μᵢ) * (2 * μᵢ)) =
      4 * (μᵢ - μⱼ) * (μᵢ - μₖ) * (μⱼ - μₖ) *
        (μᵢ * μⱼ ^ 2 + μᵢ * μⱼ * μₖ + μᵢ + μⱼ) := by ring

private lemma ybe1_c1 (μᵢ μⱼ μₖ : ℂ) :
    -((μᵢ * μⱼ - 2 * μᵢ + 1) * (μⱼ * μₖ - 2 * μⱼ + 1)) *
        (2 * μₖ * (μᵢ * μⱼ + 1) * (μᵢ * μₖ + 1) + (μⱼ * μₖ + 1) * (2 * μⱼ) * (μᵢ * μₖ + 1) +
          (μⱼ * μₖ + 1) * (μᵢ * μⱼ + 1) * (2 * μᵢ)) -
      -((μⱼ - 1) ^ 2 * (μᵢ * μₖ - 2 * μᵢ + 1)) *
        (2 * μₖ * (μⱼ * μₖ + 1) * (μᵢ * μⱼ + 1) + (μᵢ * μₖ + 1) * (2 * μⱼ) * (μᵢ * μⱼ + 1) +
          (μᵢ * μₖ + 1) * (μⱼ * μₖ + 1) * (2 * μᵢ)) -
      -((μᵢ - μⱼ) * (μⱼ - μₖ)) *
        (2 * μⱼ * (μᵢ * μₖ + 1) * (μᵢ * μⱼ + 1) + (μⱼ * μₖ + 1) * (2 * μᵢ) * (μᵢ * μⱼ + 1) +
          (μⱼ * μₖ + 1) * (μᵢ * μₖ + 1) * (2 * μᵢ)) =
      4 * (μᵢ - μⱼ) * (μᵢ - μₖ) * (μⱼ - μₖ) *
        (μᵢ * μⱼ ^ 2 + μᵢ * μⱼ * μₖ - 2 * μᵢ * μⱼ + μᵢ + μⱼ) := by ring

private lemma ybe1_c0 (μᵢ μⱼ μₖ : ℂ) :
    -((μᵢ * μⱼ - 2 * μᵢ + 1) * (μⱼ * μₖ - 2 * μⱼ + 1)) *
        ((μⱼ * μₖ + 1) * (μᵢ * μⱼ + 1) * (μᵢ * μₖ + 1)) -
      -((μⱼ - 1) ^ 2 * (μᵢ * μₖ - 2 * μᵢ + 1)) *
        ((μᵢ * μₖ + 1) * (μⱼ * μₖ + 1) * (μᵢ * μⱼ + 1)) -
      -((μᵢ - μⱼ) * (μⱼ - μₖ)) *
        ((μⱼ * μₖ + 1) * (μᵢ * μₖ + 1) * (μᵢ * μⱼ + 1)) = 0 := by ring

/-- Factored cleared polynomial identity for the first mixed-color Yang–Baxter equation. -/
theorem ybe1_poly_factor (Δ μᵢ μⱼ μₖ : ℂ) :
    let D_ij := μᵢ * μⱼ - 2 * μᵢ + 1
    let D_jk := μⱼ * μₖ - 2 * μⱼ + 1
    let D_ik := μᵢ * μₖ - 2 * μᵢ + 1
    let E_ij := μᵢ * μⱼ + 1 + 2 * Δ * μᵢ
    let E_jk := μⱼ * μₖ + 1 + 2 * Δ * μⱼ
    let E_ik := μᵢ * μₖ + 1 + 2 * Δ * μᵢ
    (-(μⱼ * μₖ + 1 + 2 * Δ * μₖ) * -((μᵢ - 1) * (μₖ - 1)) * -(μᵢ * μⱼ + 1 + 2 * Δ * μⱼ)) *
          (D_ij * D_jk * E_ik) -
        (-((μᵢ - 1) * (μⱼ - 1)) * -(μᵢ * μₖ + 1 + 2 * Δ * μₖ) * -((μⱼ - 1) * (μₖ - 1))) *
          (E_jk * D_ik * E_ij) -
        (-(μᵢ - μⱼ) * -((μᵢ - 1) * (μₖ - 1)) * -(μⱼ - μₖ)) * (E_jk * E_ik * E_ij) =
      4 * Δ * (Δ + 1) * (μᵢ - 1) * (μᵢ - μⱼ) * (μᵢ - μₖ) * (μⱼ - μₖ) * (μₖ - 1) *
        (2 * Δ * μᵢ * μⱼ + μᵢ * μⱼ ^ 2 + μᵢ * μⱼ * μₖ - 2 * μᵢ * μⱼ + μᵢ + μⱼ) := by
  dsimp only
  rw [ybe1_t1, ybe1_t2, ybe1_t3, ybe1_rhs, lin3_expand, lin3_expand, lin3_expand]
  rw [← mul_sub, ← mul_sub]
  congr 1
  rw [cubic_comb3]
  exact cubic_eq_of_coeffs (ybe1_c3 μᵢ μⱼ μₖ) (ybe1_c2 μᵢ μⱼ μₖ) (ybe1_c1 μᵢ μⱼ μₖ)
    (ybe1_c0 μᵢ μⱼ μₖ)

private lemma ybe2_t1 (d Δ μᵢ μⱼ μₖ : ℂ) :
    (-((μⱼ - 1) * (μₖ - 1)) * -(μᵢ - μₖ) * -(μᵢ * μⱼ + 1 + 2 * Δ * μⱼ)) *
        (d * (μᵢ * μₖ + 1 + 2 * Δ * μᵢ)) =
      (μⱼ - 1) * (μₖ - 1) * (-((μᵢ - μₖ) * d) *
        ((μᵢ * μⱼ + 1 + 2 * μⱼ * Δ) * (μᵢ * μₖ + 1 + 2 * μᵢ * Δ))) := by ring

private lemma ybe2_t2 (d Δ μᵢ μⱼ μₖ : ℂ) :
    (-(μᵢ - μⱼ) * -(μᵢ * μₖ + 1 + 2 * Δ * μₖ) * -((μⱼ - 1) * (μₖ - 1))) *
        (d * (μᵢ * μⱼ + 1 + 2 * Δ * μᵢ)) =
      (μⱼ - 1) * (μₖ - 1) * (-((μᵢ - μⱼ) * d) *
        ((μᵢ * μₖ + 1 + 2 * μₖ * Δ) * (μᵢ * μⱼ + 1 + 2 * μᵢ * Δ))) := by ring

private lemma ybe2_t3 (Δ μᵢ μⱼ μₖ : ℂ) :
    (-((μᵢ - 1) * (μⱼ - 1)) * -((μᵢ - 1) * (μₖ - 1)) * -(μⱼ - μₖ)) *
        ((μᵢ * μⱼ + 1 + 2 * Δ * μᵢ) * (μᵢ * μₖ + 1 + 2 * Δ * μᵢ)) =
      (μⱼ - 1) * (μₖ - 1) * (-((μᵢ - 1) ^ 2 * (μⱼ - μₖ)) *
        ((μᵢ * μⱼ + 1 + 2 * μᵢ * Δ) * (μᵢ * μₖ + 1 + 2 * μᵢ * Δ))) := by ring

private lemma ybe2_rhs (Δ μᵢ μⱼ μₖ : ℂ) :
    4 * Δ * (Δ + 1) * μᵢ ^ 2 * (μᵢ - μⱼ) * (μᵢ - μₖ) * (μⱼ - 1) * (μⱼ - μₖ) * (μₖ - 1) =
      (μⱼ - 1) * (μₖ - 1) *
        (0 * Δ ^ 3 + (4 * μᵢ ^ 2 * (μᵢ - μⱼ) * (μᵢ - μₖ) * (μⱼ - μₖ)) * Δ ^ 2 +
         (4 * μᵢ ^ 2 * (μᵢ - μⱼ) * (μᵢ - μₖ) * (μⱼ - μₖ)) * Δ + 0) := by ring

private lemma quad_comb3 (s₁ s₂ s₃ Δ x₂ x₁ x₀ y₂ y₁ y₀ z₂ z₁ z₀ : ℂ) :
    s₁ * (x₂ * Δ ^ 2 + x₁ * Δ + x₀) -
      s₂ * (y₂ * Δ ^ 2 + y₁ * Δ + y₀) -
      s₃ * (z₂ * Δ ^ 2 + z₁ * Δ + z₀) =
    0 * Δ ^ 3 + (s₁ * x₂ - s₂ * y₂ - s₃ * z₂) * Δ ^ 2 +
    (s₁ * x₁ - s₂ * y₁ - s₃ * z₁) * Δ + (s₁ * x₀ - s₂ * y₀ - s₃ * z₀) := by ring

private lemma ybe2_c2 (μᵢ μⱼ μₖ : ℂ) :
    -((μᵢ - μₖ) * (μᵢ * μⱼ - 2 * μᵢ + 1)) * (2 * μⱼ * (2 * μᵢ)) -
      -((μᵢ - μⱼ) * (μᵢ * μₖ - 2 * μᵢ + 1)) * (2 * μₖ * (2 * μᵢ)) -
      -((μᵢ - 1) ^ 2 * (μⱼ - μₖ)) * (2 * μᵢ * (2 * μᵢ)) =
      4 * μᵢ ^ 2 * (μᵢ - μⱼ) * (μᵢ - μₖ) * (μⱼ - μₖ) := by ring

private lemma ybe2_c1 (μᵢ μⱼ μₖ : ℂ) :
    -((μᵢ - μₖ) * (μᵢ * μⱼ - 2 * μᵢ + 1)) * (2 * μⱼ * (μᵢ * μₖ + 1) + (μᵢ * μⱼ + 1) * (2 * μᵢ)) -
      -((μᵢ - μⱼ) * (μᵢ * μₖ - 2 * μᵢ + 1)) * (2 * μₖ * (μᵢ * μⱼ + 1) + (μᵢ * μₖ + 1) * (2 * μᵢ)) -
      -((μᵢ - 1) ^ 2 * (μⱼ - μₖ)) * (2 * μᵢ * (μᵢ * μₖ + 1) + (μᵢ * μⱼ + 1) * (2 * μᵢ)) =
      4 * μᵢ ^ 2 * (μᵢ - μⱼ) * (μᵢ - μₖ) * (μⱼ - μₖ) := by ring

private lemma ybe2_c0 (μᵢ μⱼ μₖ : ℂ) :
    -((μᵢ - μₖ) * (μᵢ * μⱼ - 2 * μᵢ + 1)) * ((μᵢ * μⱼ + 1) * (μᵢ * μₖ + 1)) -
      -((μᵢ - μⱼ) * (μᵢ * μₖ - 2 * μᵢ + 1)) * ((μᵢ * μₖ + 1) * (μᵢ * μⱼ + 1)) -
      -((μᵢ - 1) ^ 2 * (μⱼ - μₖ)) * ((μᵢ * μⱼ + 1) * (μᵢ * μₖ + 1)) = 0 := by ring

/-- Factored cleared polynomial identity for the second mixed-color Yang–Baxter equation. -/
theorem ybe2_poly_factor (Δ μᵢ μⱼ μₖ : ℂ) :
    let D_ij := μᵢ * μⱼ - 2 * μᵢ + 1
    let D_ik := μᵢ * μₖ - 2 * μᵢ + 1
    let E_ij := μᵢ * μⱼ + 1 + 2 * Δ * μᵢ
    let E_ik := μᵢ * μₖ + 1 + 2 * Δ * μᵢ
    (-((μⱼ - 1) * (μₖ - 1)) * -(μᵢ - μₖ) * -(μᵢ * μⱼ + 1 + 2 * Δ * μⱼ)) * (D_ij * E_ik) -
        (-(μᵢ - μⱼ) * -(μᵢ * μₖ + 1 + 2 * Δ * μₖ) * -((μⱼ - 1) * (μₖ - 1))) * (D_ik * E_ij) -
        (-((μᵢ - 1) * (μⱼ - 1)) * -((μᵢ - 1) * (μₖ - 1)) * -(μⱼ - μₖ)) * (E_ij * E_ik) =
      4 * Δ * (Δ + 1) * μᵢ ^ 2 * (μᵢ - μⱼ) * (μᵢ - μₖ) * (μⱼ - 1) *
        (μⱼ - μₖ) * (μₖ - 1) := by
  dsimp only
  rw [ybe2_t1, ybe2_t2, ybe2_t3, ybe2_rhs, lin2_expand, lin2_expand, lin2_expand]
  rw [← mul_sub, ← mul_sub]
  congr 1
  rw [quad_comb3]
  exact cubic_eq_of_coeffs rfl (ybe2_c2 μᵢ μⱼ μₖ) (ybe2_c1 μᵢ μⱼ μₖ) (ybe2_c0 μᵢ μⱼ μₖ)

/-- Unreduced cross-multiplied polynomial residual of `mixedYBE1` obtained by multiplying through
by all LHS and RHS fraction denominators without pre-canceling shared factors. -/
def unreducedMixedYBE1 (Δ μᵢ μⱼ μₖ : ℂ) : ℂ :=
  let D_ij := μᵢ * μⱼ - 2 * μᵢ + 1; let D_jk := μⱼ * μₖ - 2 * μⱼ + 1
  let D_ik := μᵢ * μₖ - 2 * μᵢ + 1; let E_ij := μᵢ * μⱼ + 1 + 2 * Δ * μᵢ
  let E_jk := μⱼ * μₖ + 1 + 2 * Δ * μⱼ; let E_ik := μᵢ * μₖ + 1 + 2 * Δ * μᵢ
  (-(μⱼ * μₖ + 1 + 2 * Δ * μₖ) * -((μᵢ - 1) * (μₖ - 1)) * -(μᵢ * μⱼ + 1 + 2 * Δ * μⱼ)) *
      (D_ij * E_ik * D_jk) * (D_ij * D_ik * D_jk) -
    (-((μᵢ - 1) * (μⱼ - 1)) * -(μᵢ * μₖ + 1 + 2 * Δ * μₖ) * -((μⱼ - 1) * (μₖ - 1))) *
      (E_jk * D_ik * E_ij) * (D_ij * D_ik * D_jk) -
    (-(μᵢ - μⱼ) * -((μᵢ - 1) * (μₖ - 1)) * -(μⱼ - μₖ)) *
      (E_jk * D_ik * E_ij) * (D_ij * E_ik * D_jk)

/-- Unfolded polynomial formula for `unreducedMixedYBE1`. -/
theorem unreducedMixedYBE1_def (Δ μᵢ μⱼ μₖ : ℂ) :
    unreducedMixedYBE1 Δ μᵢ μⱼ μₖ =
      let D_ij := μᵢ * μⱼ - 2 * μᵢ + 1; let D_jk := μⱼ * μₖ - 2 * μⱼ + 1
      let D_ik := μᵢ * μₖ - 2 * μᵢ + 1; let E_ij := μᵢ * μⱼ + 1 + 2 * Δ * μᵢ
      let E_jk := μⱼ * μₖ + 1 + 2 * Δ * μⱼ; let E_ik := μᵢ * μₖ + 1 + 2 * Δ * μᵢ
      (-(μⱼ * μₖ + 1 + 2 * Δ * μₖ) * -((μᵢ - 1) * (μₖ - 1)) * -(μᵢ * μⱼ + 1 + 2 * Δ * μⱼ)) *
          (D_ij * E_ik * D_jk) * (D_ij * D_ik * D_jk) -
        (-((μᵢ - 1) * (μⱼ - 1)) * -(μᵢ * μₖ + 1 + 2 * Δ * μₖ) * -((μⱼ - 1) * (μₖ - 1))) *
          (E_jk * D_ik * E_ij) * (D_ij * D_ik * D_jk) -
        (-(μᵢ - μⱼ) * -((μᵢ - 1) * (μₖ - 1)) * -(μⱼ - μₖ)) *
          (E_jk * D_ik * E_ij) * (D_ij * E_ik * D_jk) := by
  rfl

/-- Unreduced cross-multiplied polynomial residual of `mixedYBE2` obtained by multiplying through
by all LHS and RHS fraction denominators without pre-canceling shared factors. -/
def unreducedMixedYBE2 (Δ μᵢ μⱼ μₖ : ℂ) : ℂ :=
  let D_ij := μᵢ * μⱼ - 2 * μᵢ + 1; let D_jk := μⱼ * μₖ - 2 * μⱼ + 1
  let D_ik := μᵢ * μₖ - 2 * μᵢ + 1; let E_ij := μᵢ * μⱼ + 1 + 2 * Δ * μᵢ
  let E_ik := μᵢ * μₖ + 1 + 2 * Δ * μᵢ
  (-((μⱼ - 1) * (μₖ - 1)) * -(μᵢ - μₖ) * -(μᵢ * μⱼ + 1 + 2 * Δ * μⱼ)) *
      (D_ij * E_ik * D_jk) * (D_ij * D_ik * D_jk) -
    (-(μᵢ - μⱼ) * -(μᵢ * μₖ + 1 + 2 * Δ * μₖ) * -((μⱼ - 1) * (μₖ - 1))) *
      (D_jk * D_ik * E_ij) * (D_ij * D_ik * D_jk) -
    (-((μᵢ - 1) * (μⱼ - 1)) * -((μᵢ - 1) * (μₖ - 1)) * -(μⱼ - μₖ)) *
      (D_jk * D_ik * E_ij) * (D_ij * E_ik * D_jk)

/-- Unfolded polynomial formula for `unreducedMixedYBE2`. -/
theorem unreducedMixedYBE2_def (Δ μᵢ μⱼ μₖ : ℂ) :
    unreducedMixedYBE2 Δ μᵢ μⱼ μₖ =
      let D_ij := μᵢ * μⱼ - 2 * μᵢ + 1; let D_jk := μⱼ * μₖ - 2 * μⱼ + 1
      let D_ik := μᵢ * μₖ - 2 * μᵢ + 1; let E_ij := μᵢ * μⱼ + 1 + 2 * Δ * μᵢ
      let E_ik := μᵢ * μₖ + 1 + 2 * Δ * μᵢ
      (-((μⱼ - 1) * (μₖ - 1)) * -(μᵢ - μₖ) * -(μᵢ * μⱼ + 1 + 2 * Δ * μⱼ)) *
          (D_ij * E_ik * D_jk) * (D_ij * D_ik * D_jk) -
        (-(μᵢ - μⱼ) * -(μᵢ * μₖ + 1 + 2 * Δ * μₖ) * -((μⱼ - 1) * (μₖ - 1))) *
          (D_jk * D_ik * E_ij) * (D_ij * D_ik * D_jk) -
        (-((μᵢ - 1) * (μⱼ - 1)) * -((μᵢ - 1) * (μₖ - 1)) * -(μⱼ - μₖ)) *
          (D_jk * D_ik * E_ij) * (D_ij * E_ik * D_jk) := by
  rfl

private lemma factor_ybe1_step (D_ij D_jk D_ik E_ij E_jk E_ik a₁ a₂ a₃ : ℂ) :
    a₁ * (D_ij * E_ik * D_jk) * (D_ij * D_ik * D_jk) -
        a₂ * (E_jk * D_ik * E_ij) * (D_ij * D_ik * D_jk) -
        a₃ * (E_jk * D_ik * E_ij) * (D_ij * E_ik * D_jk) =
      (D_ij * D_jk * D_ik) *
        (a₁ * (D_ij * D_jk * E_ik) - a₂ * (E_jk * D_ik * E_ij) -
          a₃ * (E_jk * E_ik * E_ij)) := by ring

private lemma factor_ybe2_step (D_ij D_jk D_ik E_ij E_ik a₁ a₂ a₃ : ℂ) :
    a₁ * (D_ij * E_ik * D_jk) * (D_ij * D_ik * D_jk) -
        a₂ * (D_jk * D_ik * E_ij) * (D_ij * D_ik * D_jk) -
        a₃ * (D_jk * D_ik * E_ij) * (D_ij * E_ik * D_jk) =
      (D_ij * D_jk * D_ik * D_jk) *
        (a₁ * (D_ij * E_ik) - a₂ * (D_ik * E_ij) - a₃ * (E_ij * E_ik)) := by ring

/-- Exact polynomial factorization of `unreducedMixedYBE1` and `unreducedMixedYBE2`. -/
theorem unreducedMixedYBE_factors (Δ μᵢ μⱼ μₖ : ℂ) :
    unreducedMixedYBE1 Δ μᵢ μⱼ μₖ =
        4 * Δ * (Δ + 1) * ((μₖ - 1) * (μᵢ - μⱼ) * (μⱼ - μₖ) * (μᵢ - μₖ) *
          (μᵢ * μⱼ - 2 * μᵢ + 1) * (μⱼ * μₖ - 2 * μⱼ + 1) * (μᵢ * μₖ - 2 * μᵢ + 1)) *
          (μᵢ - 1) * (2 * Δ * μᵢ * μⱼ + μᵢ * μⱼ ^ 2 + μᵢ * μⱼ * μₖ - 2 * μᵢ * μⱼ + μᵢ + μⱼ) ∧
      unreducedMixedYBE2 Δ μᵢ μⱼ μₖ =
        4 * Δ * (Δ + 1) * ((μₖ - 1) * (μᵢ - μⱼ) * (μⱼ - μₖ) * (μᵢ - μₖ) *
          (μᵢ * μⱼ - 2 * μᵢ + 1) * (μⱼ * μₖ - 2 * μⱼ + 1) * (μᵢ * μₖ - 2 * μᵢ + 1)) *
          (μᵢ ^ 2 * (μⱼ - 1) * (μⱼ * μₖ - 2 * μⱼ + 1)) := by
  let D_ij := μᵢ * μⱼ - 2 * μᵢ + 1
  let D_jk := μⱼ * μₖ - 2 * μⱼ + 1
  let D_ik := μᵢ * μₖ - 2 * μᵢ + 1
  let E_ij := μᵢ * μⱼ + 1 + 2 * Δ * μᵢ
  let E_jk := μⱼ * μₖ + 1 + 2 * Δ * μⱼ
  let E_ik := μᵢ * μₖ + 1 + 2 * Δ * μᵢ
  constructor
  · have h1 := ybe1_poly_factor Δ μᵢ μⱼ μₖ
    dsimp only at h1
    rw [unreducedMixedYBE1_def, factor_ybe1_step D_ij D_jk D_ik E_ij E_jk E_ik _ _ _,
      show D_ij * D_jk * E_ik = (μᵢ * μⱼ - 2 * μᵢ + 1) * (μⱼ * μₖ - 2 * μⱼ + 1) *
        (μᵢ * μₖ + 1 + 2 * Δ * μᵢ) from rfl,
      show E_jk * D_ik * E_ij = (μⱼ * μₖ + 1 + 2 * Δ * μⱼ) * (μᵢ * μₖ - 2 * μᵢ + 1) *
        (μᵢ * μⱼ + 1 + 2 * Δ * μᵢ) from rfl,
      show E_jk * E_ik * E_ij = (μⱼ * μₖ + 1 + 2 * Δ * μⱼ) * (μᵢ * μₖ + 1 + 2 * Δ * μᵢ) *
        (μᵢ * μⱼ + 1 + 2 * Δ * μᵢ) from rfl, h1]
    change (D_ij * D_jk * D_ik) *
        (4 * Δ * (Δ + 1) * (μᵢ - 1) * (μᵢ - μⱼ) * (μᵢ - μₖ) * (μⱼ - μₖ) * (μₖ - 1) *
          (2 * Δ * μᵢ * μⱼ + μᵢ * μⱼ ^ 2 + μᵢ * μⱼ * μₖ - 2 * μᵢ * μⱼ + μᵢ + μⱼ)) =
      4 * Δ * (Δ + 1) *
        ((μₖ - 1) * (μᵢ - μⱼ) * (μⱼ - μₖ) * (μᵢ - μₖ) * D_ij * D_jk * D_ik) * (μᵢ - 1) *
        (2 * Δ * μᵢ * μⱼ + μᵢ * μⱼ ^ 2 + μᵢ * μⱼ * μₖ - 2 * μᵢ * μⱼ + μᵢ + μⱼ)
    ring
  · have h2 := ybe2_poly_factor Δ μᵢ μⱼ μₖ
    dsimp only at h2
    rw [unreducedMixedYBE2_def, factor_ybe2_step D_ij D_jk D_ik E_ij E_ik _ _ _,
      show D_ij * E_ik = (μᵢ * μⱼ - 2 * μᵢ + 1) * (μᵢ * μₖ + 1 + 2 * Δ * μᵢ) from rfl,
      show D_ik * E_ij = (μᵢ * μₖ - 2 * μᵢ + 1) * (μᵢ * μⱼ + 1 + 2 * Δ * μᵢ) from rfl,
      show E_ij * E_ik = (μᵢ * μⱼ + 1 + 2 * Δ * μᵢ) * (μᵢ * μₖ + 1 + 2 * Δ * μᵢ) from rfl, h2]
    change (D_ij * D_jk * D_ik * D_jk) *
        (4 * Δ * (Δ + 1) * μᵢ ^ 2 * (μᵢ - μⱼ) * (μᵢ - μₖ) * (μⱼ - 1) * (μⱼ - μₖ) * (μₖ - 1)) =
      4 * Δ * (Δ + 1) *
        ((μₖ - 1) * (μᵢ - μⱼ) * (μⱼ - μₖ) * (μᵢ - μₖ) * D_ij * D_jk * D_ik) *
        (μᵢ ^ 2 * (μⱼ - 1) * D_jk)
    ring

/-- For nonzero $\mu_i$ and $\mu_j$, the unreduced polynomial residuals `unreducedMixedYBE1` and
`unreducedMixedYBE2` vanish identically across $\Delta$ if and only if one of the seven momentum
relations holds (four regular branches plus three bound-state denominator branches). -/
theorem unreducedMixedYBE_forall_delta_iff {μᵢ μⱼ μₖ : ℂ} (hμi : μᵢ ≠ 0) (hμj : μⱼ ≠ 0) :
    (∀ Δ : ℂ, unreducedMixedYBE1 Δ μᵢ μⱼ μₖ = 0 ∧ unreducedMixedYBE2 Δ μᵢ μⱼ μₖ = 0) ↔
      μₖ = 1 ∨ μⱼ = μᵢ ∨ μₖ = μⱼ ∨ μₖ = μᵢ ∨
        μⱼ = 2 - 1 / μᵢ ∨ μₖ = 2 - 1 / μⱼ ∨ μₖ = 2 - 1 / μᵢ := by
  let P := (μₖ - 1) * (μᵢ - μⱼ) * (μⱼ - μₖ) * (μᵢ - μₖ) *
    (μᵢ * μⱼ - 2 * μᵢ + 1) * (μⱼ * μₖ - 2 * μⱼ + 1) * (μᵢ * μₖ - 2 * μᵢ + 1)
  have hbound : ∀ {u v : ℂ}, u ≠ 0 → (u * v - 2 * u + 1 = 0 ↔ v = 2 - 1 / u) := fun {u v} hu ↦
    ⟨fun h ↦ by field_simp [hu]; linear_combination h,
      fun h ↦ by
        have h' : u * v = 2 * u - 1 := by rw [h]; field_simp [hu]
        linear_combination h'⟩
  have hP_iff : P = 0 ↔ μₖ = 1 ∨ μⱼ = μᵢ ∨ μₖ = μⱼ ∨ μₖ = μᵢ ∨
      μⱼ = 2 - 1 / μᵢ ∨ μₖ = 2 - 1 / μⱼ ∨ μₖ = 2 - 1 / μᵢ := by
    simp only [P, mul_eq_zero, sub_eq_zero, hbound hμi, hbound hμj]
    exact ⟨fun h ↦ by
        rcases h with (((((hk1 | hij) | hjk) | hik) | hdij) | hdjk) | hdik
        · exact Or.inl hk1
        · exact Or.inr (Or.inl hij.symm)
        · exact Or.inr (Or.inr (Or.inl hjk.symm))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hik.symm)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hdij))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hdjk)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hdik))))),
      fun h ↦ by
        rcases h with hk1 | hij | hjk | hik | hdij | hdjk | hdik
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hk1)))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hij.symm)))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hjk.symm))))
        · exact Or.inl (Or.inl (Or.inl (Or.inr hik.symm)))
        · exact Or.inl (Or.inl (Or.inr hdij))
        · exact Or.inl (Or.inr hdjk)
        · exact Or.inr hdik⟩
  rw [← hP_iff]
  constructor
  · intro hall
    by_cases hP : P = 0; · exact hP
    exfalso
    have h2 := (hall 1).2; rw [(unreducedMixedYBE_factors 1 μᵢ μⱼ μₖ).2] at h2
    have h8 : (4 : ℂ) * 1 * (1 + 1) * P ≠ 0 := mul_ne_zero (by norm_num) hP
    have h2' := (mul_eq_zero.mp h2).resolve_left h8
    simp only [mul_eq_zero, sq_eq_zero_iff] at h2'
    rcases h2' with (hi0 | hj1) | hdjk
    · exact hμi hi0
    · have hj1' : μⱼ = 1 := sub_eq_zero.mp hj1
      have h1_1 := (hall 1).1; have h1_2 := (hall 2).1
      rw [(unreducedMixedYBE_factors 1 μᵢ μⱼ μₖ).1] at h1_1
      rw [(unreducedMixedYBE_factors 2 μᵢ μⱼ μₖ).1] at h1_2
      have h24 : (4 : ℂ) * 2 * (2 + 1) * P ≠ 0 := mul_ne_zero (by norm_num) hP
      have hi_ne1 : μᵢ - 1 ≠ 0 := fun hi1 ↦ hP <| by
        have hij : μᵢ - μⱼ = 0 := by rw [sub_eq_zero.mp hi1, hj1', sub_self]
        dsimp only [P]; rw [hij]; simp only [mul_zero, zero_mul]
      have ha : 2 * (1 : ℂ) * μᵢ * μⱼ + μᵢ * μⱼ ^ 2 + μᵢ * μⱼ * μₖ - 2 * μᵢ * μⱼ + μᵢ + μⱼ = 0 :=
        (mul_eq_zero.mp h1_1).resolve_left (mul_ne_zero h8 hi_ne1)
      have hb : 2 * (2 : ℂ) * μᵢ * μⱼ + μᵢ * μⱼ ^ 2 + μᵢ * μⱼ * μₖ - 2 * μᵢ * μⱼ + μᵢ + μⱼ = 0 :=
        (mul_eq_zero.mp h1_2).resolve_left (mul_ne_zero h24 hi_ne1)
      have hdiff : 2 * μᵢ * μⱼ = 0 := by linear_combination hb - ha
      exact mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hμi) hμj hdiff
    · exact hP (by dsimp only [P]; rw [hdjk]; simp only [mul_zero, zero_mul])
  · intro hP Δ
    rw [(unreducedMixedYBE_factors Δ μᵢ μⱼ μₖ).1, (unreducedMixedYBE_factors Δ μᵢ μⱼ μₖ).2]
    change 4 * Δ * (Δ + 1) * P * _ * _ = 0 ∧ 4 * Δ * (Δ + 1) * P * _ = 0
    rw [hP]; simp only [mul_zero, zero_mul, and_self]

end Papers.arxiv_2205_03425

end

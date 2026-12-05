module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Ma, Lexing Ying, "Correcting Convexity
   Bias in Function and Functional Estimate", arXiv:2208.07996 (v2),
   https://arxiv.org/abs/2208.07996. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_07996.ShiftingDelta

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Shifting Debiasing Quadratic Cross-Term Pointwise Remainder Bound

This module formalizes the pointwise upper bound on the quadratic cross-term remainder
$\frac{1}{2} \|\bar{\mathbf{x}} - \mathbf{x}^*\|_{H(\mathbf{x}^*)}^2
(\bar{c} + \frac{1}{2n^2} \sum_{i=1}^n \|\mathbf{x}_i - \bar{\mathbf{x}}\|_{H(\mathbf{x}^*)}^2)$
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2208_07996.expectedShiftC_mul_quad_rem_pt_le`:
  pointwise upper bound on the quadratic cross-term remainder.

## Source correspondence

Source: `main.tex` (`arXiv:2208.07996v2`).

- `\label{eqn:J_est}` (§6.2.3): `expectedShiftC_mul_quad_rem_pt_le`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix InnerProductSpace

namespace Papers.arxiv_2208_07996

/-! ### Section 1: Pointwise Quadratic Cross-Term Remainder Bound -/

private lemma abs_le_abs_add_add_abs (a b : ℝ) : |a| ≤ |a + b| + |b| := by
  have h := abs_add_le (a + b) (-b)
  rwa [add_neg_cancel_right, abs_neg] at h

private lemma quad_abs_thirdForm_T0_sum_le {d n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (T₀ : Fin d → Fin d → Fin d → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    let CT₀ : ℝ := ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, |T₀ a b c|
    |(2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n,
        thirdForm T₀ (x i - sampleAvg x) (x i - sampleAvg x) (sampleAvg x - xStar μ)| ≤
      CT₀ * (((n : ℝ) ^ 2)⁻¹ * (∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 2) *
        ‖sampleAvg x - xStar μ‖) := by
  intro CT₀
  have hitem : ∀ i : Fin n,
      |thirdForm T₀ (x i - sampleAvg x) (x i - sampleAvg x) (sampleAvg x - xStar μ)| ≤
        CT₀ * ‖x i - sampleAvg x‖ ^ 2 * ‖sampleAvg x - xStar μ‖ := fun i ↦
    (abs_thirdForm_le_sum_abs_mul_norm T₀ _ _ _).trans_eq (by dsimp [CT₀]; ring)
  have hsum_le : |∑ i : Fin n,
      thirdForm T₀ (x i - sampleAvg x) (x i - sampleAvg x) (sampleAvg x - xStar μ)| ≤
      CT₀ * (∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 2) * ‖sampleAvg x - xStar μ‖ := by
    calc |∑ i : Fin n,
            thirdForm T₀ (x i - sampleAvg x) (x i - sampleAvg x) (sampleAvg x - xStar μ)|
        ≤ ∑ i : Fin n,
            |thirdForm T₀ (x i - sampleAvg x) (x i - sampleAvg x) (sampleAvg x - xStar μ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, CT₀ * ‖x i - sampleAvg x‖ ^ 2 * ‖sampleAvg x - xStar μ‖ :=
          Finset.sum_le_sum fun i _ ↦ hitem i
      _ = CT₀ * (∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 2) * ‖sampleAvg x - xStar μ‖ := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hhalf : (2 * (n : ℝ) ^ 2)⁻¹ ≤ ((n : ℝ) ^ 2)⁻¹ := by
    rw [mul_inv]; linarith [show (0 : ℝ) ≤ ((n : ℝ) ^ 2)⁻¹ by positivity]
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 * (n : ℝ) ^ 2)⁻¹)]
  calc (2 * (n : ℝ) ^ 2)⁻¹ * |∑ i : Fin n, _|
      ≤ ((n : ℝ) ^ 2)⁻¹ * |∑ i : Fin n, _| := mul_le_mul_of_nonneg_right hhalf (abs_nonneg _)
    _ ≤ ((n : ℝ) ^ 2)⁻¹ *
        (CT₀ * (∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 2) * ‖sampleAvg x - xStar μ‖) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = _ := by ring

private lemma abs_expectedShiftC_add_quad_le {d n : ℕ} (hn : 1 ≤ n)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) {F : EuclideanSpace ℝ (Fin d) → ℝ} {C_lead : ℝ}
    (hlead : ∀ m : ℕ, 1 ≤ m → ∀ y : Fin m → EuclideanSpace ℝ (Fin d),
      |expectedShiftC F y +
        (2 * (m : ℝ) ^ 2)⁻¹ *
          ∑ i : Fin m, quadForm (hessianMatrix F (xStar μ)) (y i - sampleAvg y) +
        (2 * (m : ℝ) ^ 2)⁻¹ * ∑ i : Fin m,
          thirdForm (thirdDerivTensor F (xStar μ))
            (y i - sampleAvg y) (y i - sampleAvg y) (sampleAvg y - xStar μ)| ≤
        C_lead * (((m : ℝ) ^ 2)⁻¹ * (∑ i : Fin m, ‖y i - sampleAvg y‖ ^ 2) *
            ‖sampleAvg y - xStar μ‖ ^ 2 +
          ((m : ℝ) ^ 3)⁻¹ * ∑ i : Fin m, ‖y i - sampleAvg y‖ ^ 3 +
          ((m : ℝ) ^ 3)⁻¹ * (∑ i : Fin m, ‖y i - sampleAvg y‖ ^ 3) * ‖sampleAvg y - xStar μ‖ +
          ((m : ℝ) ^ 3)⁻¹ * ∑ i : Fin m, ‖y i - sampleAvg y‖ ^ 4))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    let H₀ := hessianMatrix F (xStar μ)
    let T₀ := thirdDerivTensor F (xStar μ)
    let CT₀ : ℝ := ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, |T₀ a b c|
    let K_err : ℝ := max C_lead CT₀
    |expectedShiftC F x + (2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, quadForm H₀ (x i - sampleAvg x)| ≤
      K_err * (((n : ℝ) ^ 2)⁻¹ * (∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 2) *
          ‖sampleAvg x - xStar μ‖ +
        ((n : ℝ) ^ 2)⁻¹ * (∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 2) * ‖sampleAvg x - xStar μ‖ ^ 2 +
        ((n : ℝ) ^ 3)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 3 +
        ((n : ℝ) ^ 3)⁻¹ * (∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 3) * ‖sampleAvg x - xStar μ‖ +
        ((n : ℝ) ^ 3)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 4) := by
  intro H₀ T₀ CT₀ K_err
  have hT0_le : |(2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n,
      thirdForm T₀ (x i - sampleAvg x) (x i - sampleAvg x) (sampleAvg x - xStar μ)| ≤
      CT₀ * (((n : ℝ) ^ 2)⁻¹ * (∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 2) *
        ‖sampleAvg x - xStar μ‖) := quad_abs_thirdForm_T0_sum_le μ T₀ x
  have htri := abs_le_abs_add_add_abs
    (expectedShiftC F x + (2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, quadForm H₀ (x i - sampleAvg x))
    ((2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n,
      thirdForm T₀ (x i - sampleAvg x) (x i - sampleAvg x) (sampleAvg x - xStar μ))
  have hCK : C_lead ≤ K_err := le_max_left _ _
  have hCTK : CT₀ ≤ K_err := le_max_right _ _
  have hnn1 : 0 ≤ ((n : ℝ) ^ 2)⁻¹ * (∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 2) *
      ‖sampleAvg x - xStar μ‖ := by positivity
  have hnn2 : 0 ≤ ((n : ℝ) ^ 2)⁻¹ * (∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 2) *
        ‖sampleAvg x - xStar μ‖ ^ 2 +
      ((n : ℝ) ^ 3)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 3 +
      ((n : ℝ) ^ 3)⁻¹ * (∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 3) * ‖sampleAvg x - xStar μ‖ +
      ((n : ℝ) ^ 3)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 4 := by positivity
  calc |expectedShiftC F x + (2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, quadForm H₀ (x i - sampleAvg x)|
      ≤ C_lead * (((n : ℝ) ^ 2)⁻¹ * (∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 2) *
            ‖sampleAvg x - xStar μ‖ ^ 2 +
          ((n : ℝ) ^ 3)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 3 +
          ((n : ℝ) ^ 3)⁻¹ * (∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 3) * ‖sampleAvg x - xStar μ‖ +
          ((n : ℝ) ^ 3)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 4) +
        CT₀ * (((n : ℝ) ^ 2)⁻¹ * (∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 2) *
          ‖sampleAvg x - xStar μ‖) := htri.trans (add_le_add (hlead n hn x) hT0_le)
    _ ≤ K_err * _ + K_err * _ :=
        add_le_add (mul_le_mul_of_nonneg_right hCK hnn2) (mul_le_mul_of_nonneg_right hCTK hnn1)
    _ = K_err * (((n : ℝ) ^ 2)⁻¹ * (∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 2) *
          ‖sampleAvg x - xStar μ‖ +
        ((n : ℝ) ^ 2)⁻¹ * (∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 2) * ‖sampleAvg x - xStar μ‖ ^ 2 +
        ((n : ℝ) ^ 3)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 3 +
        ((n : ℝ) ^ 3)⁻¹ * (∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 3) * ‖sampleAvg x - xStar μ‖ +
        ((n : ℝ) ^ 3)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 4) := by ring

/-- Pointwise upper bound on the quadratic cross-term remainder
$\frac{1}{2} \|\bar{\mathbf{x}} - \mathbf{x}^*\|_{H(\mathbf{x}^*)}^2
(\bar{c} + \frac{1}{2n^2} \sum_{i=1}^n \|\mathbf{x}_i - \bar{\mathbf{x}}\|_{H(\mathbf{x}^*)}^2)$
in terms of empirical and sample-mean norms. -/
lemma expectedShiftC_mul_quad_rem_pt_le {d n : ℕ} (hn : 1 ≤ n)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) {F : EuclideanSpace ℝ (Fin d) → ℝ} {C_lead : ℝ}
    (hlead : ∀ m : ℕ, 1 ≤ m → ∀ y : Fin m → EuclideanSpace ℝ (Fin d),
      |expectedShiftC F y +
        (2 * (m : ℝ) ^ 2)⁻¹ *
          ∑ i : Fin m, quadForm (hessianMatrix F (xStar μ)) (y i - sampleAvg y) +
        (2 * (m : ℝ) ^ 2)⁻¹ * ∑ i : Fin m,
          thirdForm (thirdDerivTensor F (xStar μ))
            (y i - sampleAvg y) (y i - sampleAvg y) (sampleAvg y - xStar μ)| ≤
        C_lead * (((m : ℝ) ^ 2)⁻¹ * (∑ i : Fin m, ‖y i - sampleAvg y‖ ^ 2) *
            ‖sampleAvg y - xStar μ‖ ^ 2 +
          ((m : ℝ) ^ 3)⁻¹ * ∑ i : Fin m, ‖y i - sampleAvg y‖ ^ 3 +
          ((m : ℝ) ^ 3)⁻¹ * (∑ i : Fin m, ‖y i - sampleAvg y‖ ^ 3) * ‖sampleAvg y - xStar μ‖ +
          ((m : ℝ) ^ 3)⁻¹ * ∑ i : Fin m, ‖y i - sampleAvg y‖ ^ 4))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    let H₀ := hessianMatrix F (xStar μ)
    let T₀ := thirdDerivTensor F (xStar μ)
    let CH₀ : ℝ := ∑ a : Fin d, ∑ b : Fin d, |H₀ a b|
    let CT₀ : ℝ := ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, |T₀ a b c|
    let K_err : ℝ := max C_lead CT₀
    ((1 / 2 : ℝ) * quadForm H₀ (sampleAvg x - xStar μ)) * (expectedShiftC F x +
      (2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, quadForm H₀ (x i - sampleAvg x)) ≤
    (1 / 2 : ℝ) * CH₀ * K_err * (
      ((n : ℝ) ^ 1)⁻¹ * (((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 2) *
        ‖sampleAvg x - xStar μ‖ ^ 3) +
      ((n : ℝ) ^ 1)⁻¹ * (((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 2) *
        ‖sampleAvg x - xStar μ‖ ^ 4) +
      ((n : ℝ) ^ 2)⁻¹ * (((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 3) *
        ‖sampleAvg x - xStar μ‖ ^ 2) +
      ((n : ℝ) ^ 2)⁻¹ * (((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 3) *
        ‖sampleAvg x - xStar μ‖ ^ 3) +
      ((n : ℝ) ^ 2)⁻¹ * (((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 4) *
        ‖sampleAvg x - xStar μ‖ ^ 2)) := by
  intro H₀ T₀ CH₀ CT₀ K_err
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have htri_c : |expectedShiftC F x + (2 * (n : ℝ) ^ 2)⁻¹ *
        ∑ i : Fin n, quadForm H₀ (x i - sampleAvg x)| ≤
      K_err * (((n : ℝ) ^ 2)⁻¹ * (∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 2) *
          ‖sampleAvg x - xStar μ‖ +
        ((n : ℝ) ^ 2)⁻¹ * (∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 2) * ‖sampleAvg x - xStar μ‖ ^ 2 +
        ((n : ℝ) ^ 3)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 3 +
        ((n : ℝ) ^ 3)⁻¹ * (∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 3) * ‖sampleAvg x - xStar μ‖ +
        ((n : ℝ) ^ 3)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 4) :=
    abs_expectedShiftC_add_quad_le hn μ hlead x
  have hCH₀ : 0 ≤ CH₀ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hq_le : |(1 / 2 : ℝ) * quadForm H₀ (sampleAvg x - xStar μ)| ≤
      (1 / 2 : ℝ) * CH₀ * ‖sampleAvg x - xStar μ‖ ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact (mul_le_mul_of_nonneg_left
      (abs_quadForm_le_sum_abs_mul_norm_sq H₀ (sampleAvg x - xStar μ)) (by norm_num)).trans_eq
      (by dsimp [CH₀]; ring)
  have hmul := mul_le_mul hq_le htri_c (abs_nonneg _) (by positivity)
  have h1 := le_abs_self (((1 / 2 : ℝ) * quadForm H₀ (sampleAvg x - xStar μ)) *
    (expectedShiftC F x + (2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, quadForm H₀ (x i - sampleAvg x)))
  rw [abs_mul] at h1
  have halg : (1 / 2 : ℝ) * CH₀ * ‖sampleAvg x - xStar μ‖ ^ 2 *
      (K_err * (((n : ℝ) ^ 2)⁻¹ * (∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 2) *
          ‖sampleAvg x - xStar μ‖ +
        ((n : ℝ) ^ 2)⁻¹ * (∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 2) * ‖sampleAvg x - xStar μ‖ ^ 2 +
        ((n : ℝ) ^ 3)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 3 +
        ((n : ℝ) ^ 3)⁻¹ * (∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 3) * ‖sampleAvg x - xStar μ‖ +
        ((n : ℝ) ^ 3)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 4)) =
      (1 / 2 : ℝ) * CH₀ * K_err * (
        ((n : ℝ) ^ 1)⁻¹ * (((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 2) *
          ‖sampleAvg x - xStar μ‖ ^ 3) +
        ((n : ℝ) ^ 1)⁻¹ * (((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 2) *
          ‖sampleAvg x - xStar μ‖ ^ 4) +
        ((n : ℝ) ^ 2)⁻¹ * (((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 3) *
          ‖sampleAvg x - xStar μ‖ ^ 2) +
        ((n : ℝ) ^ 2)⁻¹ * (((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 3) *
          ‖sampleAvg x - xStar μ‖ ^ 3) +
        ((n : ℝ) ^ 2)⁻¹ * (((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 4) *
          ‖sampleAvg x - xStar μ‖ ^ 2)) := by field_simp [hn_pos.ne']
  linarith

end Papers.arxiv_2208_07996

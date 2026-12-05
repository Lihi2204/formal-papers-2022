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

public import Papers.arxiv_2208_07996.ShiftingCrossQuadPt

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Shifting Debiasing Quadratic Cross-Term Bounds

This module formalizes the asymptotic $O(n^{-2}) + O(n^{-5/2})$ upper bound for the quadratic
cross-term expectation
$\mathbb{E}[\frac{1}{2} \|\bar{\mathbf{x}} - \mathbf{x}^*\|_{H(\mathbf{x}^*)}^2 \bar{c}]$
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2208_07996.expectedShiftC_mul_quad_le`:
  asymptotic $O(n^{-2}) + O(n^{-5/2})$ upper bound for the quadratic cross term.

## Source correspondence

Source: `main.tex` (`arXiv:2208.07996v2`).

- `\label{eqn:J_est}` (§6.2.3): `expectedShiftC_mul_quad_le`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix InnerProductSpace

namespace Papers.arxiv_2208_07996

/-! ### Section 1: Quadratic Cross-Term Bound -/

private lemma expectedShiftC_mul_quad_rem_le {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsUpTo8 μ) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : HasBoundedFourthDeriv F) :
    ∃ C ≥ (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        ((1 / 2 : ℝ) * quadForm (hessianMatrix F (xStar μ)) (sampleAvg x - xStar μ)) *
          (expectedShiftC F x + (2 * (n : ℝ) ^ 2)⁻¹ *
            ∑ i : Fin n, quadForm (hessianMatrix F (xStar μ)) (x i - sampleAvg x)))
        (sampleLaw μ n) ∧
      ∫ x, ((1 / 2 : ℝ) * quadForm (hessianMatrix F (xStar μ)) (sampleAvg x - xStar μ)) *
          (expectedShiftC F x + (2 * (n : ℝ) ^ 2)⁻¹ *
            ∑ i : Fin n, quadForm (hessianMatrix F (xStar μ)) (x i - sampleAvg x))
        ∂sampleLaw μ n ≤ C / (n : ℝ) ^ ((5 : ℝ) / 2) := by
  let H₀ := hessianMatrix F (xStar μ)
  let T₀ := thirdDerivTensor F (xStar μ)
  let CH₀ : ℝ := ∑ a : Fin d, ∑ b : Fin d, |H₀ a b|
  let CT₀ : ℝ := ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, |T₀ a b c|
  have hCH₀ : 0 ≤ CH₀ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hCT₀ : 0 ≤ CT₀ := Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  obtain ⟨C_lead, hC_lead0, hlead⟩ := abs_expectedShiftC_add_leading_le μ hF
  let K_err : ℝ := max C_lead CT₀
  have hKerr0 : 0 ≤ K_err := le_max_of_le_left hC_lead0
  obtain ⟨C23, hC23_0, h23⟩ :=
    exists_empirical_sampleAvg_decay μ hμ 1 2 3 (by omega) (by omega) (by omega)
  obtain ⟨C24, hC24_0, h24⟩ :=
    exists_empirical_sampleAvg_decay μ hμ 1 2 4 (by omega) (by omega) (by omega)
  obtain ⟨C32, hC32_0, h32⟩ :=
    exists_empirical_sampleAvg_decay μ hμ 2 3 2 (by omega) (by omega) (by omega)
  obtain ⟨C33, hC33_0, h33⟩ :=
    exists_empirical_sampleAvg_decay μ hμ 2 3 3 (by omega) (by omega) (by omega)
  obtain ⟨C42, hC42_0, h42⟩ :=
    exists_empirical_sampleAvg_decay μ hμ 2 4 2 (by omega) (by omega) (by omega)
  let C : ℝ := (1 / 2 : ℝ) * CH₀ * K_err * (C23 + C24 + C32 + C33 + C42)
  refine ⟨C, by dsimp [C]; positivity, fun n hn ↦ ?_⟩
  have hint_1 : Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      ((1 / 2 : ℝ) * quadForm H₀ (sampleAvg x - xStar μ)) * expectedShiftC F x) (sampleLaw μ n) :=
    integrable_mul_of_sq
      (continuous_const.mul ((continuous_quadForm H₀).comp
        (continuous_sampleAvg.sub continuous_const))).aestronglyMeasurable
      (continuous_expectedShiftC hF).aestronglyMeasurable
      (integrable_half_quadForm_sampleAvg_sq μ hμ H₀) (integrable_expectedShiftC_sq hn μ hμ hF)
  have hint_2 : Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      ((1 / 2 : ℝ) * quadForm H₀ (sampleAvg x - xStar μ)) * ((2 * (n : ℝ) ^ 2)⁻¹ *
        ∑ i : Fin n, quadForm H₀ (x i - sampleAvg x))) (sampleLaw μ n) :=
    ((integrable_sampleAvg_quadForm_mul_empirical_quadForm μ hμ H₀ H₀).const_mul
      ((1 / 2 : ℝ) * (2 * (n : ℝ) ^ 2)⁻¹)).congr (Filter.Eventually.of_forall fun x ↦ by ring)
  have hint_all : Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      ((1 / 2 : ℝ) * quadForm H₀ (sampleAvg x - xStar μ)) * (expectedShiftC F x +
        (2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, quadForm H₀ (x i - sampleAvg x))) (sampleLaw μ n) :=
    (integrable_add_fn hint_1 hint_2).congr (Filter.Eventually.of_forall fun x ↦ by ring)
  refine ⟨hint_all, ?_⟩
  obtain ⟨hint_sum, hsum_int⟩ := integral_five_add_le
    (h23 n hn).1 (h24 n hn).1 (h32 n hn).1 (h33 n hn).1 (h42 n hn).1
    (h23 n hn).2 (h24 n hn).2 (h32 n hn).2 (h33 n hn).2 (h42 n hn).2
  have hpt : ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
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
          ‖sampleAvg x - xStar μ‖ ^ 2)) :=
    fun x ↦ expectedShiftC_mul_quad_rem_pt_le hn μ hlead x
  have hmono := integral_mono hint_all (hint_sum.const_mul ((1 / 2 : ℝ) * CH₀ * K_err)) hpt
  rw [integral_const_mul] at hmono
  calc ∫ x, ((1 / 2 : ℝ) * quadForm H₀ (sampleAvg x - xStar μ)) * (expectedShiftC F x +
          (2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, quadForm H₀ (x i - sampleAvg x)) ∂sampleLaw μ n
      ≤ (1 / 2 : ℝ) * CH₀ * K_err * _ := hmono
    _ ≤ (1 / 2 : ℝ) * CH₀ * K_err * (C23 / (n : ℝ) ^ ((5 : ℝ) / 2) +
          C24 / (n : ℝ) ^ ((5 : ℝ) / 2) + C32 / (n : ℝ) ^ ((5 : ℝ) / 2) +
          C33 / (n : ℝ) ^ ((5 : ℝ) / 2) + C42 / (n : ℝ) ^ ((5 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hsum_int (by positivity)
    _ = C / (n : ℝ) ^ ((5 : ℝ) / 2) := by dsimp [C]; ring

/-- Asymptotic $O(n^{-2}) + O(n^{-5/2})$ upper bound on the quadratic cross-term expectation
$\mathbb{E}[\frac{1}{2} \|\bar{\mathbf{x}} - \mathbf{x}^*\|_{H(\mathbf{x}^*)}^2 \bar{c}]$.
-/
lemma expectedShiftC_mul_quad_le {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsUpTo8 μ) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : HasBoundedFourthDeriv F) :
    ∃ C ≥ (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        ((1 / 2 : ℝ) * quadForm (hessianMatrix F (xStar μ)) (sampleAvg x - xStar μ)) *
          expectedShiftC F x) (sampleLaw μ n) ∧
      ∫ x, ((1 / 2 : ℝ) * quadForm (hessianMatrix F (xStar μ)) (sampleAvg x - xStar μ)) *
          expectedShiftC F x ∂sampleLaw μ n ≤
        -(sigma2 F μ) ^ 2 / (4 * (n : ℝ) ^ 2) + C / (n : ℝ) ^ ((5 : ℝ) / 2) := by
  let H₀ := hessianMatrix F (xStar μ)
  obtain ⟨C_rem, hCrem0, hrem⟩ := expectedShiftC_mul_quad_rem_le μ hμ hF
  obtain ⟨C_qq, hCqq0, hqq⟩ :=
    sampleAvg_quadForm_mul_empirical_quadForm_approx μ hμ H₀ H₀ (hessianMatrix_symm hF (xStar μ))
  let C : ℝ := C_rem + C_qq / 4
  refine ⟨C, by dsimp [C]; positivity, fun n hn ↦ ?_⟩
  have hint_1 : Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      ((1 / 2 : ℝ) * quadForm H₀ (sampleAvg x - xStar μ)) * expectedShiftC F x) (sampleLaw μ n) :=
    integrable_mul_of_sq
      (continuous_const.mul ((continuous_quadForm H₀).comp
        (continuous_sampleAvg.sub continuous_const))).aestronglyMeasurable
      (continuous_expectedShiftC hF).aestronglyMeasurable
      (integrable_half_quadForm_sampleAvg_sq μ hμ H₀) (integrable_expectedShiftC_sq hn μ hμ hF)
  refine ⟨hint_1, ?_⟩
  have hint_rem : Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      ((1 / 2 : ℝ) * quadForm H₀ (sampleAvg x - xStar μ)) * (expectedShiftC F x +
        (2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, quadForm H₀ (x i - sampleAvg x))) (sampleLaw μ n) :=
    (hrem n hn).1
  have hint_2 : Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      (4 * (n : ℝ) ^ 2)⁻¹ * (quadForm H₀ (sampleAvg x - xStar μ) *
        ∑ i : Fin n, quadForm H₀ (x i - sampleAvg x))) (sampleLaw μ n) :=
    (integrable_sampleAvg_quadForm_mul_empirical_quadForm μ hμ H₀ H₀).const_mul _
  have hsplit : (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      ((1 / 2 : ℝ) * quadForm H₀ (sampleAvg x - xStar μ)) * expectedShiftC F x) =
      fun x ↦ ((1 / 2 : ℝ) * quadForm H₀ (sampleAvg x - xStar μ)) * (expectedShiftC F x +
          (2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, quadForm H₀ (x i - sampleAvg x)) -
        (4 * (n : ℝ) ^ 2)⁻¹ * (quadForm H₀ (sampleAvg x - xStar μ) *
          ∑ i : Fin n, quadForm H₀ (x i - sampleAvg x)) := by
    funext x; ring
  rw [hsplit, integral_sub_fn hint_rem hint_2, integral_const_mul]
  have hqq_le : -((4 * (n : ℝ) ^ 2)⁻¹ * ∫ x, quadForm H₀ (sampleAvg x - xStar μ) *
      ∑ i : Fin n, quadForm H₀ (x i - sampleAvg x) ∂sampleLaw μ n) ≤
      -(sigma2 F μ) ^ 2 / (4 * (n : ℝ) ^ 2) + (C_qq / 4) / (n : ℝ) ^ ((5 : ℝ) / 2) := by
    have h1 := (abs_le.mp (hqq n hn)).1
    rw [← sigma2_eq_trace] at h1
    have h2 : -(4 * (n : ℝ) ^ 2)⁻¹ * ∫ x, quadForm H₀ (sampleAvg x - xStar μ) *
          ∑ i : Fin n, quadForm H₀ (x i - sampleAvg x) ∂sampleLaw μ n ≤
        -(4 * (n : ℝ) ^ 2)⁻¹ * ((sigma2 F μ) ^ 2 - C_qq / (n : ℝ)) :=
      mul_le_mul_of_nonpos_left (by linarith) (neg_nonpos.mpr (by positivity))
    have h3 : (C_qq / 4) / (n : ℝ) ^ 3 ≤ (C_qq / 4) / (n : ℝ) ^ ((5 : ℝ) / 2) :=
      div_pow_le_div_rpow_of_le (by positivity) hn (by norm_num)
    have hrew_l : -(4 * (n : ℝ) ^ 2)⁻¹ * ((sigma2 F μ) ^ 2 - C_qq / (n : ℝ)) =
        -(sigma2 F μ) ^ 2 / (4 * (n : ℝ) ^ 2) + (C_qq / 4) / (n : ℝ) ^ 3 := by ring
    linarith [h2, h3, hrew_l]
  linarith [(hrem n hn).2,
    show C_rem / (n : ℝ) ^ ((5 : ℝ) / 2) + (C_qq / 4) / (n : ℝ) ^ ((5 : ℝ) / 2) =
      C / (n : ℝ) ^ ((5 : ℝ) / 2) by dsimp [C]; ring]

end Papers.arxiv_2208_07996

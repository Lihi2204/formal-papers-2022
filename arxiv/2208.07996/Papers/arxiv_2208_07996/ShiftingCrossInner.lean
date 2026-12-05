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
# Shifting Debiasing Inner-Product Cross-Term Bounds

This module formalizes the fourth-order Taylor quadratic remainder bound and the asymptotic
$O(n^{-2}) + O(n^{-5/2})$ upper bound for the inner-product cross-term expectation
$\mathbb{E}[\langle \nabla F(\mathbf{x}^*), \bar{\mathbf{x}} - \mathbf{x}^* \rangle \bar{c}]$
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2208_07996.abs_le_abs_add_add_abs`:
  elementary triangle inequality $|a| \le |a + b| + |b|$.
- `Papers.arxiv_2208_07996.taylor_F_quad_rem_le`:
  cubic-plus-quartic upper bound on the second-order Taylor remainder of $F$ around $\mathbf{x}^*$.
- `Papers.arxiv_2208_07996.expectedShiftC_mul_inner_le`:
  asymptotic $O(n^{-2}) + O(n^{-5/2})$ upper bound for the inner-product cross term.

## Source correspondence

Source: `main.tex` (`arXiv:2208.07996v2`).

- `\label{eqn:J_est}` (§6.2.3): `taylor_F_quad_rem_le`, `expectedShiftC_mul_inner_le`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix InnerProductSpace

namespace Papers.arxiv_2208_07996

/-! ### Section 1: Taylor Remainder Helper and Inner-Product Cross-Term Bound -/

/-- Elementary triangle inequality bound $|a| \le |a + b| + |b|$ on $\mathbb{R}$. -/
lemma abs_le_abs_add_add_abs (a b : ℝ) : |a| ≤ |a + b| + |b| := by
  have h := abs_add_le (a + b) (-b)
  rwa [add_neg_cancel_right, abs_neg] at h

/-- Pointwise cubic-plus-quartic bound on the second-order Taylor remainder of $F$ around
$\mathbf{x}^* = \mathbb{E}_\mu[\mathbf{z}]$ under `HasBoundedFourthDeriv F`. -/
lemma taylor_F_quad_rem_le {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : HasBoundedFourthDeriv F) :
    ∃ C₃ ≥ (0 : ℝ), ∃ MF ≥ (0 : ℝ), ∀ y : EuclideanSpace ℝ (Fin d),
      |F y - F (xStar μ) - (⟪gradVec F (xStar μ), y - xStar μ⟫_ℝ +
          (1 / 2 : ℝ) * quadForm (hessianMatrix F (xStar μ)) (y - xStar μ))| ≤
        C₃ * ‖y - xStar μ‖ ^ 3 + MF * ‖y - xStar μ‖ ^ 4 := by
  obtain ⟨MF, hMF0, hMF⟩ := taylor_F_bound hF
  let T₀ := thirdDerivTensor F (xStar μ)
  let CT₀ : ℝ := ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, |T₀ a b c|
  have hCT₀ : 0 ≤ CT₀ := Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨(1 / 6 : ℝ) * CT₀, by positivity, MF, hMF0, fun y ↦ ?_⟩
  let w := y - xStar μ
  have h1 := hMF (xStar μ) y
  have h2 : |thirdForm T₀ w w w| ≤ CT₀ * ‖w‖ ^ 3 :=
    (abs_thirdForm_le_sum_abs_mul_norm T₀ w w w).trans_eq (by dsimp [CT₀]; ring)
  have heq : F y - F (xStar μ) -
      (⟪gradVec F (xStar μ), w⟫_ℝ + (1 / 2 : ℝ) * quadForm (hessianMatrix F (xStar μ)) w) =
      (F y - (F (xStar μ) + ⟪gradVec F (xStar μ), w⟫_ℝ +
        (1 / 2 : ℝ) * quadForm (hessianMatrix F (xStar μ)) w +
        (1 / 6 : ℝ) * thirdForm T₀ w w w)) + (1 / 6 : ℝ) * thirdForm T₀ w w w := by ring
  rw [heq]
  have htri := abs_add_le
    (F y - (F (xStar μ) + ⟪gradVec F (xStar μ), w⟫_ℝ +
      (1 / 2 : ℝ) * quadForm (hessianMatrix F (xStar μ)) w +
      (1 / 6 : ℝ) * thirdForm T₀ w w w))
    ((1 / 6 : ℝ) * thirdForm T₀ w w w)
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6)] at htri; linarith

private lemma expectedShiftC_mul_inner_rem_pt_le {d n : ℕ} (hn : 1 ≤ n)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {C_lead : ℝ}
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
          ((m : ℝ) ^ 3)⁻¹ * (∑ i : Fin m, ‖y i - sampleAvg y‖ ^ 3) *
            ‖sampleAvg y - xStar μ‖ +
          ((m : ℝ) ^ 3)⁻¹ * ∑ i : Fin m, ‖y i - sampleAvg y‖ ^ 4))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    let g₀ := gradVec F (xStar μ)
    let H₀ := hessianMatrix F (xStar μ)
    let T₀ := thirdDerivTensor F (xStar μ)
    ⟪g₀, sampleAvg x - xStar μ⟫_ℝ * (expectedShiftC F x +
      (2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, quadForm H₀ (x i - sampleAvg x) +
      (2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n,
        thirdForm T₀ (x i - sampleAvg x) (x i - sampleAvg x) (sampleAvg x - xStar μ)) ≤
    ‖g₀‖ * C_lead * (
      ((n : ℝ) ^ 1)⁻¹ * (((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 2) *
        ‖sampleAvg x - xStar μ‖ ^ 3) +
      ((n : ℝ) ^ 2)⁻¹ * (((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 3) *
        ‖sampleAvg x - xStar μ‖ ^ 1) +
      ((n : ℝ) ^ 2)⁻¹ * (((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 3) *
        ‖sampleAvg x - xStar μ‖ ^ 2) +
      ((n : ℝ) ^ 2)⁻¹ * (((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 4) *
        ‖sampleAvg x - xStar μ‖ ^ 1)) := by
  intro g₀ H₀ T₀
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 := le_abs_self (⟪g₀, sampleAvg x - xStar μ⟫_ℝ * (expectedShiftC F x +
    (2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, quadForm H₀ (x i - sampleAvg x) +
    (2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n,
      thirdForm T₀ (x i - sampleAvg x) (x i - sampleAvg x) (sampleAvg x - xStar μ)))
  rw [abs_mul] at h1
  have hlead_x : |expectedShiftC F x +
      (2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, quadForm H₀ (x i - sampleAvg x) +
      (2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n,
        thirdForm T₀ (x i - sampleAvg x) (x i - sampleAvg x) (sampleAvg x - xStar μ)| ≤
      C_lead * (((n : ℝ) ^ 2)⁻¹ * (∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 2) *
          ‖sampleAvg x - xStar μ‖ ^ 2 +
        ((n : ℝ) ^ 3)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 3 +
        ((n : ℝ) ^ 3)⁻¹ * (∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 3) *
          ‖sampleAvg x - xStar μ‖ +
        ((n : ℝ) ^ 3)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 4) := hlead n hn x
  have hmul := mul_le_mul (abs_real_inner_le_norm g₀ (sampleAvg x - xStar μ)) hlead_x
    (abs_nonneg _) (by positivity)
  have halg : ‖g₀‖ * ‖sampleAvg x - xStar μ‖ * (C_lead *
      (((n : ℝ) ^ 2)⁻¹ * (∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 2) *
          ‖sampleAvg x - xStar μ‖ ^ 2 +
        ((n : ℝ) ^ 3)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 3 +
        ((n : ℝ) ^ 3)⁻¹ * (∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 3) *
          ‖sampleAvg x - xStar μ‖ +
        ((n : ℝ) ^ 3)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 4)) =
      ‖g₀‖ * C_lead * (
        ((n : ℝ) ^ 1)⁻¹ * (((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 2) *
          ‖sampleAvg x - xStar μ‖ ^ 3) +
        ((n : ℝ) ^ 2)⁻¹ * (((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 3) *
          ‖sampleAvg x - xStar μ‖ ^ 1) +
        ((n : ℝ) ^ 2)⁻¹ * (((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 3) *
          ‖sampleAvg x - xStar μ‖ ^ 2) +
        ((n : ℝ) ^ 2)⁻¹ * (((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 4) *
          ‖sampleAvg x - xStar μ‖ ^ 1)) := by field_simp [hn_pos.ne']
  linarith

private lemma expectedShiftC_mul_inner_rem_le {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsUpTo8 μ) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : HasBoundedFourthDeriv F) :
    ∃ C ≥ (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        ⟪gradVec F (xStar μ), sampleAvg x - xStar μ⟫_ℝ * (expectedShiftC F x +
          (2 * (n : ℝ) ^ 2)⁻¹ *
            ∑ i : Fin n, quadForm (hessianMatrix F (xStar μ)) (x i - sampleAvg x) +
          (2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, thirdForm (thirdDerivTensor F (xStar μ))
            (x i - sampleAvg x) (x i - sampleAvg x) (sampleAvg x - xStar μ)))
        (sampleLaw μ n) ∧
      ∫ x, ⟪gradVec F (xStar μ), sampleAvg x - xStar μ⟫_ℝ * (expectedShiftC F x +
          (2 * (n : ℝ) ^ 2)⁻¹ *
            ∑ i : Fin n, quadForm (hessianMatrix F (xStar μ)) (x i - sampleAvg x) +
          (2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, thirdForm (thirdDerivTensor F (xStar μ))
            (x i - sampleAvg x) (x i - sampleAvg x) (sampleAvg x - xStar μ))
        ∂sampleLaw μ n ≤ C / (n : ℝ) ^ ((5 : ℝ) / 2) := by
  let g₀ := gradVec F (xStar μ)
  let H₀ := hessianMatrix F (xStar μ)
  let T₀ := thirdDerivTensor F (xStar μ)
  obtain ⟨C_lead, hC_lead0, hlead⟩ := abs_expectedShiftC_add_leading_le μ hF
  obtain ⟨C23, hC23_0, h23⟩ :=
    exists_empirical_sampleAvg_decay μ hμ 1 2 3 (by omega) (by omega) (by omega)
  obtain ⟨C31, hC31_0, h31⟩ :=
    exists_empirical_sampleAvg_decay μ hμ 2 3 1 (by omega) (by omega) (by omega)
  obtain ⟨C32, hC32_0, h32⟩ :=
    exists_empirical_sampleAvg_decay μ hμ 2 3 2 (by omega) (by omega) (by omega)
  obtain ⟨C41, hC41_0, h41⟩ :=
    exists_empirical_sampleAvg_decay μ hμ 2 4 1 (by omega) (by omega) (by omega)
  let C : ℝ := ‖g₀‖ * C_lead * (C23 + C31 + C32 + C41)
  refine ⟨C, by dsimp [C]; positivity, fun n hn ↦ ?_⟩
  have hint_1 : Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      ⟪g₀, sampleAvg x - xStar μ⟫_ℝ * expectedShiftC F x) (sampleLaw μ n) :=
    integrable_mul_of_sq
      (continuous_const.inner (continuous_sampleAvg.sub continuous_const)).aestronglyMeasurable
      (continuous_expectedShiftC hF).aestronglyMeasurable
      (integrable_inner_sampleAvg_sq μ hμ g₀) (integrable_expectedShiftC_sq hn μ hμ hF)
  have hint_2 : Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      ⟪g₀, sampleAvg x - xStar μ⟫_ℝ * ((2 * (n : ℝ) ^ 2)⁻¹ *
        ∑ i : Fin n, quadForm H₀ (x i - sampleAvg x))) (sampleLaw μ n) :=
    ((integrable_sampleAvg_inner_mul_empirical_quadForm μ hμ g₀ H₀).const_mul
      ((2 * (n : ℝ) ^ 2)⁻¹)).congr (Filter.Eventually.of_forall fun x ↦ by ring)
  have hint_3 : Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      ⟪g₀, sampleAvg x - xStar μ⟫_ℝ * ((2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n,
        thirdForm T₀ (x i - sampleAvg x) (x i - sampleAvg x) (sampleAvg x - xStar μ)))
      (sampleLaw μ n) :=
    ((integrable_sampleAvg_inner_mul_empirical_thirdForm μ hμ g₀ T₀).const_mul
      ((2 * (n : ℝ) ^ 2)⁻¹)).congr (Filter.Eventually.of_forall fun x ↦ by ring)
  have hint_all : Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      ⟪g₀, sampleAvg x - xStar μ⟫_ℝ * (expectedShiftC F x +
        (2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, quadForm H₀ (x i - sampleAvg x) +
        (2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n,
          thirdForm T₀ (x i - sampleAvg x) (x i - sampleAvg x) (sampleAvg x - xStar μ)))
      (sampleLaw μ n) :=
    (integrable_add_fn (integrable_add_fn hint_1 hint_2) hint_3).congr
      (Filter.Eventually.of_forall fun x ↦ by ring)
  refine ⟨hint_all, ?_⟩
  obtain ⟨hint_sum, hsum_int⟩ := integral_four_add_le
    (h23 n hn).1 (h31 n hn).1 (h32 n hn).1 (h41 n hn).1
    (h23 n hn).2 (h31 n hn).2 (h32 n hn).2 (h41 n hn).2
  have hpt : ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
      ⟪g₀, sampleAvg x - xStar μ⟫_ℝ * (expectedShiftC F x +
        (2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, quadForm H₀ (x i - sampleAvg x) +
        (2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n,
          thirdForm T₀ (x i - sampleAvg x) (x i - sampleAvg x) (sampleAvg x - xStar μ)) ≤
      ‖g₀‖ * C_lead * (
        ((n : ℝ) ^ 1)⁻¹ * (((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 2) *
          ‖sampleAvg x - xStar μ‖ ^ 3) +
        ((n : ℝ) ^ 2)⁻¹ * (((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 3) *
          ‖sampleAvg x - xStar μ‖ ^ 1) +
        ((n : ℝ) ^ 2)⁻¹ * (((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 3) *
          ‖sampleAvg x - xStar μ‖ ^ 2) +
        ((n : ℝ) ^ 2)⁻¹ * (((n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 4) *
          ‖sampleAvg x - xStar μ‖ ^ 1)) :=
    fun x ↦ expectedShiftC_mul_inner_rem_pt_le hn μ hlead x
  have hmono := integral_mono hint_all (hint_sum.const_mul (‖g₀‖ * C_lead)) hpt
  rw [integral_const_mul] at hmono
  calc ∫ x, ⟪g₀, sampleAvg x - xStar μ⟫_ℝ * (expectedShiftC F x +
          (2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, quadForm H₀ (x i - sampleAvg x) +
          (2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n,
            thirdForm T₀ (x i - sampleAvg x) (x i - sampleAvg x) (sampleAvg x - xStar μ))
        ∂sampleLaw μ n
      ≤ ‖g₀‖ * C_lead * _ := hmono
    _ ≤ ‖g₀‖ * C_lead * (C23 / (n : ℝ) ^ ((5 : ℝ) / 2) + C31 / (n : ℝ) ^ ((5 : ℝ) / 2) +
          C32 / (n : ℝ) ^ ((5 : ℝ) / 2) + C41 / (n : ℝ) ^ ((5 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hsum_int (by positivity)
    _ = C / (n : ℝ) ^ ((5 : ℝ) / 2) := by dsimp [C]; ring

/-- Asymptotic $O(n^{-2}) + O(n^{-5/2})$ upper bound on the inner-product cross-term expectation
$\mathbb{E}[\langle \nabla F(\mathbf{x}^*), \bar{\mathbf{x}} - \mathbf{x}^* \rangle \bar{c}]$.
-/
lemma expectedShiftC_mul_inner_le {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsUpTo8 μ) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : HasBoundedFourthDeriv F) :
    ∃ C ≥ (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        ⟪gradVec F (xStar μ), sampleAvg x - xStar μ⟫_ℝ * expectedShiftC F x) (sampleLaw μ n) ∧
      ∫ x, ⟪gradVec F (xStar μ), sampleAvg x - xStar μ⟫_ℝ * expectedShiftC F x ∂sampleLaw μ n ≤
        (-centeredInnerQuadFormIntegral μ (gradVec F (xStar μ)) (hessianMatrix F (xStar μ)) -
          sigma4 F μ) / (2 * (n : ℝ) ^ 2) + C / (n : ℝ) ^ ((5 : ℝ) / 2) := by
  let g₀ := gradVec F (xStar μ)
  let H₀ := hessianMatrix F (xStar μ)
  let T₀ := thirdDerivTensor F (xStar μ)
  obtain ⟨C_rem, hCrem0, hrem⟩ := expectedShiftC_mul_inner_rem_le μ hμ hF
  obtain ⟨C_iq, hCiq0, hiq⟩ :=
    sampleAvg_inner_mul_empirical_quadForm_approx μ hμ g₀ H₀ (hessianMatrix_symm hF (xStar μ))
  obtain ⟨C_it, hCit0, hit⟩ :=
    sampleAvg_inner_mul_empirical_thirdForm_approx μ hμ g₀ T₀
  let C : ℝ := C_rem + C_iq / 2 + C_it / 2
  refine ⟨C, by dsimp [C]; positivity, fun n hn ↦ ?_⟩
  have hint_1 : Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      ⟪g₀, sampleAvg x - xStar μ⟫_ℝ * expectedShiftC F x) (sampleLaw μ n) :=
    integrable_mul_of_sq
      (continuous_const.inner (continuous_sampleAvg.sub continuous_const)).aestronglyMeasurable
      (continuous_expectedShiftC hF).aestronglyMeasurable
      (integrable_inner_sampleAvg_sq μ hμ g₀) (integrable_expectedShiftC_sq hn μ hμ hF)
  refine ⟨hint_1, ?_⟩
  have hint_rem : Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      ⟪g₀, sampleAvg x - xStar μ⟫_ℝ * (expectedShiftC F x +
        (2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, quadForm H₀ (x i - sampleAvg x) +
        (2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n,
          thirdForm T₀ (x i - sampleAvg x) (x i - sampleAvg x) (sampleAvg x - xStar μ)))
      (sampleLaw μ n) := (hrem n hn).1
  have hint_q : Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      (2 * (n : ℝ) ^ 2)⁻¹ * (⟪g₀, sampleAvg x - xStar μ⟫_ℝ *
        ∑ i : Fin n, quadForm H₀ (x i - sampleAvg x))) (sampleLaw μ n) :=
    (integrable_sampleAvg_inner_mul_empirical_quadForm μ hμ g₀ H₀).const_mul _
  have hint_t : Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      (2 * (n : ℝ) ^ 2)⁻¹ * (⟪g₀, sampleAvg x - xStar μ⟫_ℝ * ∑ i : Fin n,
        thirdForm T₀ (x i - sampleAvg x) (x i - sampleAvg x) (sampleAvg x - xStar μ)))
      (sampleLaw μ n) :=
    (integrable_sampleAvg_inner_mul_empirical_thirdForm μ hμ g₀ T₀).const_mul _
  have hsplit : (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      ⟪g₀, sampleAvg x - xStar μ⟫_ℝ * expectedShiftC F x) =
      fun x ↦ (⟪g₀, sampleAvg x - xStar μ⟫_ℝ * (expectedShiftC F x +
          (2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, quadForm H₀ (x i - sampleAvg x) +
          (2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n,
            thirdForm T₀ (x i - sampleAvg x) (x i - sampleAvg x) (sampleAvg x - xStar μ)) -
        (2 * (n : ℝ) ^ 2)⁻¹ * (⟪g₀, sampleAvg x - xStar μ⟫_ℝ *
          ∑ i : Fin n, quadForm H₀ (x i - sampleAvg x))) -
        (2 * (n : ℝ) ^ 2)⁻¹ * (⟪g₀, sampleAvg x - xStar μ⟫_ℝ * ∑ i : Fin n,
          thirdForm T₀ (x i - sampleAvg x) (x i - sampleAvg x) (sampleAvg x - xStar μ)) := by
    funext x; ring
  rw [hsplit, integral_sub_fn (integrable_sub_fn hint_rem hint_q) hint_t,
    integral_sub_fn hint_rem hint_q, integral_const_mul, integral_const_mul]
  have hq_le : -((2 * (n : ℝ) ^ 2)⁻¹ * ∫ x, ⟪g₀, sampleAvg x - xStar μ⟫_ℝ *
      ∑ i : Fin n, quadForm H₀ (x i - sampleAvg x) ∂sampleLaw μ n) ≤
      (-centeredInnerQuadFormIntegral μ g₀ H₀) / (2 * (n : ℝ) ^ 2) +
        (C_iq / 2) / (n : ℝ) ^ ((5 : ℝ) / 2) := by
    have h1 := (abs_le.mp (hiq n hn)).1
    have h2 : -(1 / 2 : ℝ) * (((n : ℝ) ^ 2)⁻¹ * ∫ x, ⟪g₀, sampleAvg x - xStar μ⟫_ℝ *
          ∑ i : Fin n, quadForm H₀ (x i - sampleAvg x) ∂sampleLaw μ n) ≤
        -(1 / 2 : ℝ) * (((n : ℝ) ^ 2)⁻¹ * centeredInnerQuadFormIntegral μ g₀ H₀ -
          C_iq / (n : ℝ) ^ ((5 : ℝ) / 2)) := by linarith
    refine (le_of_eq (by ring)).trans (h2.trans_eq (by ring))
  have ht_le : -((2 * (n : ℝ) ^ 2)⁻¹ * ∫ x, ⟪g₀, sampleAvg x - xStar μ⟫_ℝ * ∑ i : Fin n,
      thirdForm T₀ (x i - sampleAvg x) (x i - sampleAvg x) (sampleAvg x - xStar μ)
      ∂sampleLaw μ n) ≤
      (-sigma4 F μ) / (2 * (n : ℝ) ^ 2) + (C_it / 2) / (n : ℝ) ^ ((5 : ℝ) / 2) := by
    have h1 := (abs_le.mp (hit n hn)).1
    rw [contractedThirdScalar_thirdDerivTensor_eq_sigma4 hF μ] at h1
    have h2 : -(1 / 2 : ℝ) * (((n : ℝ) ^ 2)⁻¹ * ∫ x, ⟪g₀, sampleAvg x - xStar μ⟫_ℝ * ∑ i : Fin n,
          thirdForm T₀ (x i - sampleAvg x) (x i - sampleAvg x) (sampleAvg x - xStar μ)
          ∂sampleLaw μ n) ≤
        -(1 / 2 : ℝ) * (((n : ℝ) ^ 2)⁻¹ * sigma4 F μ - C_it / (n : ℝ) ^ 3) := by linarith
    have h3 : (C_it / 2) / (n : ℝ) ^ 3 ≤ (C_it / 2) / (n : ℝ) ^ ((5 : ℝ) / 2) :=
      div_pow_le_div_rpow_of_le (by positivity) hn (by norm_num)
    calc -((2 * (n : ℝ) ^ 2)⁻¹ * _)
        = -(1 / 2 : ℝ) * (((n : ℝ) ^ 2)⁻¹ * _) := by ring
      _ ≤ -(1 / 2 : ℝ) * (((n : ℝ) ^ 2)⁻¹ * sigma4 F μ - C_it / (n : ℝ) ^ 3) := h2
      _ = (-sigma4 F μ) / (2 * (n : ℝ) ^ 2) + (C_it / 2) / (n : ℝ) ^ 3 := by ring
      _ ≤ (-sigma4 F μ) / (2 * (n : ℝ) ^ 2) + (C_it / 2) / (n : ℝ) ^ ((5 : ℝ) / 2) :=
          add_le_add le_rfl h3
  linarith [(hrem n hn).2,
    show (-centeredInnerQuadFormIntegral μ g₀ H₀) / (2 * (n : ℝ) ^ 2) +
      (-sigma4 F μ) / (2 * (n : ℝ) ^ 2) =
      (-centeredInnerQuadFormIntegral μ g₀ H₀ - sigma4 F μ) / (2 * (n : ℝ) ^ 2) by ring,
    show C_rem / (n : ℝ) ^ ((5 : ℝ) / 2) + (C_iq / 2) / (n : ℝ) ^ ((5 : ℝ) / 2) +
      (C_it / 2) / (n : ℝ) ^ ((5 : ℝ) / 2) = C / (n : ℝ) ^ ((5 : ℝ) / 2) by dsimp [C]; ring]

end Papers.arxiv_2208_07996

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

public import Papers.arxiv_2208_07996.ShiftingCrossInner
public import Papers.arxiv_2208_07996.ShiftingCrossQuad

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Shifting Debiasing Cross-Term Asymptotic Bounds

This module formalizes the cross-term asymptotic upper bounds for
$\mathbb{E}[\bar{c}(F(\bar{\mathbf{x}}) - F(\mathbf{x}^*))]$ under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2208_07996.est_expectedShiftC_Fdiff_exact`:
  exact $O(n^{-2}) + O(n^{-5/2})$ bound retaining the centered third-order integral.
- `Papers.arxiv_2208_07996.est_expectedShiftC_Fdiff`:
  asymptotic bound $-\frac{\sigma_2^2}{4n^2} - \frac{\sigma_3 + \sigma_4}{2n^2} + O(n^{-5/2})$.

## Source correspondence

Source: `main.tex` (`arXiv:2208.07996v2`).

- `\label{eqn:J_est}` (§6.2.3): `est_expectedShiftC_Fdiff_exact`, `est_expectedShiftC_Fdiff`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix InnerProductSpace

namespace Papers.arxiv_2208_07996

/-! ### Section 1: Cross-Term Bound (`est_expectedShiftC_Fdiff`) -/

private lemma expectedShiftC_mul_taylor_rem_le {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsUpTo8 μ) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : HasBoundedFourthDeriv F) :
    ∃ C ≥ (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        (F (sampleAvg x) - F (xStar μ) - (⟪gradVec F (xStar μ), sampleAvg x - xStar μ⟫_ℝ +
          (1 / 2 : ℝ) * quadForm (hessianMatrix F (xStar μ)) (sampleAvg x - xStar μ))) *
          expectedShiftC F x) (sampleLaw μ n) ∧
      ∫ x, (F (sampleAvg x) - F (xStar μ) - (⟪gradVec F (xStar μ), sampleAvg x - xStar μ⟫_ℝ +
          (1 / 2 : ℝ) * quadForm (hessianMatrix F (xStar μ)) (sampleAvg x - xStar μ))) *
          expectedShiftC F x ∂sampleLaw μ n ≤ C / (n : ℝ) ^ ((5 : ℝ) / 2) := by
  have hFcont : ContDiff ℝ 4 F := ((hasBoundedFourthDeriv_iff F).mp hF).1
  obtain ⟨C₃, _, MF, _, hrF⟩ := taylor_F_quad_rem_le μ hF
  obtain ⟨C_c2, hCc2_0, hc2⟩ := est_expectedShiftC_sq μ hμ hF
  obtain ⟨C6, _, h6⟩ := moments_bound_upTo8 (k := 6) (by omega) (by omega) μ hμ
  obtain ⟨C8, hC8_0, h8⟩ := moments_bound_upTo8 (k := 8) (by omega) (by omega) μ hμ
  let C_r2 : ℝ := 2 * C₃ ^ 2 * C6 + 2 * MF ^ 2 * C8
  let C_c_tot : ℝ := (sigma2 F μ) ^ 2 / 4 + C_c2
  have hCr2 : 0 ≤ C_r2 := by dsimp [C_r2]; positivity
  have hCctot : 0 ≤ C_c_tot := by dsimp [C_c_tot]; positivity
  let C : ℝ := Real.sqrt (C_r2 * C_c_tot)
  refine ⟨C, Real.sqrt_nonneg _, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let rF : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ := fun x ↦
    F (sampleAvg x) - F (xStar μ) - (⟪gradVec F (xStar μ), sampleAvg x - xStar μ⟫_ℝ +
      (1 / 2 : ℝ) * quadForm (hessianMatrix F (xStar μ)) (sampleAvg x - xStar μ))
  have hrF_cont : Continuous rF := by
    dsimp [rF]; exact ((hFcont.continuous.comp continuous_sampleAvg).sub continuous_const).sub
      ((continuous_const.inner (continuous_sampleAvg.sub continuous_const)).add
        (continuous_const.mul ((continuous_quadForm (hessianMatrix F (xStar μ))).comp
          (continuous_sampleAvg.sub continuous_const))))
  have hint6 : Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      ‖sampleAvg x - xStar μ‖ ^ 6) (sampleLaw μ n) :=
    integrable_norm_sampleAvg_sub_xStar_pow (hμ.integrable_norm_sub_xStar_pow (by omega : 6 ≤ 8))
      le_rfl
  have hint8 : Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      ‖sampleAvg x - xStar μ‖ ^ 8) (sampleLaw μ n) :=
    integrable_norm_sampleAvg_sub_xStar_pow (hμ.integrable_norm_sub_xStar_pow (by omega : 8 ≤ 8))
      le_rfl
  have hrF2_le : ∀ x : Fin n → EuclideanSpace ℝ (Fin d), (rF x) ^ 2 ≤
      2 * C₃ ^ 2 * ‖sampleAvg x - xStar μ‖ ^ 6 + 2 * MF ^ 2 * ‖sampleAvg x - xStar μ‖ ^ 8 :=
    fun x ↦ by
      rw [← sq_abs]
      have hsq1 : |rF x| ^ 2 ≤ (C₃ * ‖sampleAvg x - xStar μ‖ ^ 3 +
          MF * ‖sampleAvg x - xStar μ‖ ^ 4) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hrF _) 2
      have hsq2 : (C₃ * ‖sampleAvg x - xStar μ‖ ^ 3 + MF * ‖sampleAvg x - xStar μ‖ ^ 4) ^ 2 ≤
          2 * C₃ ^ 2 * ‖sampleAvg x - xStar μ‖ ^ 6 + 2 * MF ^ 2 * ‖sampleAvg x - xStar μ‖ ^ 8 := by
        nlinarith [sq_nonneg (C₃ * ‖sampleAvg x - xStar μ‖ ^ 3 - MF * ‖sampleAvg x - xStar μ‖ ^ 4),
          show (‖sampleAvg x - xStar μ‖ ^ 3) ^ 2 = ‖sampleAvg x - xStar μ‖ ^ 6 by ring,
          show (‖sampleAvg x - xStar μ‖ ^ 4) ^ 2 = ‖sampleAvg x - xStar μ‖ ^ 8 by ring]
      exact hsq1.trans hsq2
  have hint_rF2 : Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ (rF x) ^ 2)
      (sampleLaw μ n) := by
    refine (integrable_add_fn (hint6.const_mul (2 * C₃ ^ 2)) (hint8.const_mul (2 * MF ^ 2))).mono'
      (hrF_cont.pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hrF2_le x
  have hint_prod : Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      rF x * expectedShiftC F x) (sampleLaw μ n) :=
    integrable_mul_of_sq hrF_cont.aestronglyMeasurable
      (continuous_expectedShiftC hF).aestronglyMeasurable
      hint_rF2 (integrable_expectedShiftC_sq hn μ hμ hF)
  refine ⟨hint_prod, ?_⟩
  have hcs := sq_integral_mul_le hint_prod hint_rF2 (integrable_expectedShiftC_sq hn μ hμ hF)
  have hr2_le : ∫ x, (rF x) ^ 2 ∂sampleLaw μ n ≤ C_r2 / (n : ℝ) ^ 3 := by
    have hmono := integral_mono hint_rF2
      (integrable_add_fn (hint6.const_mul (2 * C₃ ^ 2)) (hint8.const_mul (2 * MF ^ 2))) hrF2_le
    rw [integral_add_fn (hint6.const_mul _) (hint8.const_mul _),
      integral_const_mul, integral_const_mul] at hmono
    have h6_le : ∫ x, ‖sampleAvg x - xStar μ‖ ^ 6 ∂sampleLaw μ n ≤ C6 / (n : ℝ) ^ 3 := by
      refine (h6 n hn ⟨0, hn⟩).2.2.trans_eq ?_
      rw [Nat.cast_ofNat, show (6 : ℝ) / 2 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h8_le : ∫ x, ‖sampleAvg x - xStar μ‖ ^ 8 ∂sampleLaw μ n ≤ C8 / (n : ℝ) ^ 3 := by
      have h8' : ∫ x, ‖sampleAvg x - xStar μ‖ ^ 8 ∂sampleLaw μ n ≤ C8 / (n : ℝ) ^ 4 := by
        refine (h8 n hn ⟨0, hn⟩).2.2.trans_eq ?_
        rw [Nat.cast_ofNat, show (8 : ℝ) / 2 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact h8'.trans ((div_pow_le_div_rpow_of_le (p := ((3 : ℕ) : ℝ)) hC8_0 hn
        (by norm_num)).trans_eq (by rw [Real.rpow_natCast]))
    calc ∫ x, (rF x) ^ 2 ∂sampleLaw μ n
        ≤ 2 * C₃ ^ 2 * ∫ x, ‖sampleAvg x - xStar μ‖ ^ 6 ∂sampleLaw μ n +
            2 * MF ^ 2 * ∫ x, ‖sampleAvg x - xStar μ‖ ^ 8 ∂sampleLaw μ n := hmono
      _ ≤ 2 * C₃ ^ 2 * (C6 / (n : ℝ) ^ 3) + 2 * MF ^ 2 * (C8 / (n : ℝ) ^ 3) := by gcongr
      _ = C_r2 / (n : ℝ) ^ 3 := by dsimp [C_r2]; ring
  have hc2_le : ∫ x, (expectedShiftC F x) ^ 2 ∂sampleLaw μ n ≤ C_c_tot / (n : ℝ) ^ 2 := by
    have h1 := hc2 n hn
    have h2 : C_c2 / (n : ℝ) ^ ((5 : ℝ) / 2) ≤ C_c2 / (n : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast (n : ℝ) 2]
      exact div_rpow_le_div_rpow_of_le hCc2_0 hn (by norm_num)
    calc ∫ x, (expectedShiftC F x) ^ 2 ∂sampleLaw μ n
        ≤ (sigma2 F μ) ^ 2 / (4 * (n : ℝ) ^ 2) + C_c2 / (n : ℝ) ^ 2 := by linarith
      _ = C_c_tot / (n : ℝ) ^ 2 := by dsimp [C_c_tot]; ring
  have hsq_le : (∫ x, rF x * expectedShiftC F x ∂sampleLaw μ n) ^ 2 ≤
      C_r2 * C_c_tot / (n : ℝ) ^ 5 :=
    hcs.trans ((mul_le_mul hr2_le hc2_le (integral_nonneg fun _ ↦ sq_nonneg _)
      (by positivity)).trans_eq (by ring))
  have hsqrt : Real.sqrt (C_r2 * C_c_tot / (n : ℝ) ^ 5) = C / (n : ℝ) ^ ((5 : ℝ) / 2) := by
    rw [Real.sqrt_div (mul_nonneg hCr2 hCctot), Real.sqrt_eq_rpow ((n : ℝ) ^ 5),
      ← Real.rpow_natCast (n : ℝ) 5, ← Real.rpow_mul hn_pos.le]
    norm_num [C]
  calc ∫ x, rF x * expectedShiftC F x ∂sampleLaw μ n
      ≤ Real.sqrt ((∫ x, rF x * expectedShiftC F x ∂sampleLaw μ n) ^ 2) := by
        rw [Real.sqrt_sq_eq_abs]; exact le_abs_self _
    _ ≤ Real.sqrt (C_r2 * C_c_tot / (n : ℝ) ^ 5) := Real.sqrt_le_sqrt hsq_le
    _ = C / (n : ℝ) ^ ((5 : ℝ) / 2) := hsqrt

/-- Exact asymptotic upper bound on the cross-term expectation
$\mathbb{E}[\bar{c}(F(\bar{\mathbf{x}}) - F(\mathbf{x}^*))]$ retaining the centered
third-order expectation $\mathbb{E}_\mu[\langle \nabla F(\mathbf{x}^*),
\mathbf{z} - \mathbf{x}^* \rangle \|\mathbf{z} - \mathbf{x}^*\|_{H(\mathbf{x}^*)}^2]$:
$\mathbb{E}[\bar{c}(F(\bar{\mathbf{x}}) - F(\mathbf{x}^*))] \le
-\frac{\sigma_2^2}{4n^2} +
\frac{-\mathbb{E}_\mu[\langle \nabla F(\mathbf{x}^*), \mathbf{z} - \mathbf{x}^* \rangle
\|\mathbf{z} - \mathbf{x}^*\|_{H(\mathbf{x}^*)}^2] - \sigma_4}{2n^2} + C n^{-5/2}$. -/
theorem est_expectedShiftC_Fdiff_exact {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsUpTo8 μ) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : HasBoundedFourthDeriv F) :
    ∃ C ≥ (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      ∫ x, expectedShiftC F x * (F (sampleAvg x) - F (xStar μ)) ∂sampleLaw μ n ≤
        -(sigma2 F μ) ^ 2 / (4 * (n : ℝ) ^ 2) +
          (-centeredInnerQuadFormIntegral μ (gradVec F (xStar μ)) (hessianMatrix F (xStar μ)) -
            sigma4 F μ) / (2 * (n : ℝ) ^ 2) +
          C / (n : ℝ) ^ ((5 : ℝ) / 2) := by
  obtain ⟨C1, hC1_0, h1⟩ := expectedShiftC_mul_inner_le μ hμ hF
  obtain ⟨C2, hC2_0, h2⟩ := expectedShiftC_mul_quad_le μ hμ hF
  obtain ⟨C3, hC3_0, h3⟩ := expectedShiftC_mul_taylor_rem_le μ hμ hF
  refine ⟨C1 + C2 + C3, by positivity, fun n hn ↦ ?_⟩
  have hsplit : (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      expectedShiftC F x * (F (sampleAvg x) - F (xStar μ))) =
      fun x ↦ (⟪gradVec F (xStar μ), sampleAvg x - xStar μ⟫_ℝ * expectedShiftC F x +
          ((1 / 2 : ℝ) * quadForm (hessianMatrix F (xStar μ)) (sampleAvg x - xStar μ)) *
            expectedShiftC F x) +
        (F (sampleAvg x) - F (xStar μ) -
          (⟪gradVec F (xStar μ), sampleAvg x - xStar μ⟫_ℝ +
            (1 / 2 : ℝ) * quadForm (hessianMatrix F (xStar μ)) (sampleAvg x - xStar μ))) *
          expectedShiftC F x := by funext x; ring
  rw [hsplit, integral_add_fn (integrable_add_fn (h1 n hn).1 (h2 n hn).1) (h3 n hn).1,
    integral_add_fn (h1 n hn).1 (h2 n hn).1]
  linarith [(h1 n hn).2, (h2 n hn).2, (h3 n hn).2,
    show (C1 + C2 + C3) / (n : ℝ) ^ ((5 : ℝ) / 2) =
      C1 / (n : ℝ) ^ ((5 : ℝ) / 2) + C2 / (n : ℝ) ^ ((5 : ℝ) / 2) +
        C3 / (n : ℝ) ^ ((5 : ℝ) / 2) by ring]

/-- Asymptotic $O(n^{-2}) + O(n^{-5/2})$ upper bound on the cross-term expectation
$\mathbb{E}[\bar{c}(F(\bar{\mathbf{x}}) - F(\mathbf{x}^*))]$:
$\mathbb{E}[\bar{c}(F(\bar{\mathbf{x}}) - F(\mathbf{x}^*))] \le
-\frac{\sigma_2^2}{4 n^2} - \frac{\sigma_3 + \sigma_4}{2 n^2} + C n^{-5/2}$. -/
theorem est_expectedShiftC_Fdiff {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsUpTo8 μ) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : HasBoundedFourthDeriv F) :
    ∃ C ≥ (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      ∫ x, expectedShiftC F x * (F (sampleAvg x) - F (xStar μ)) ∂sampleLaw μ n ≤
        -(sigma2 F μ) ^ 2 / (4 * (n : ℝ) ^ 2) -
          (sigma3 F μ + sigma4 F μ) / (2 * (n : ℝ) ^ 2) +
          C / (n : ℝ) ^ ((5 : ℝ) / 2) := by
  obtain ⟨C, hC0, hC⟩ := est_expectedShiftC_Fdiff_exact μ hμ hF
  refine ⟨C, hC0, fun n hn ↦ ?_⟩
  have hle := hC n hn
  rw [centeredInnerQuadFormIntegral_hessian_eq_sigma3 μ hμ F] at hle
  exact hle.trans_eq (by ring)

end Papers.arxiv_2208_07996

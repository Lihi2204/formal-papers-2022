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

public import Papers.arxiv_2208_07996.ScalingBiasLead

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Scaling Bias Plug-In Coupling Asymptotic Estimates

This module re-exports `ScalingBiasLead` (containing the second-moment asymptotic expansion for
$\bar{c}$, the $O(n^{-3})$ cross-fluctuation bound $\mathbb{E}[\bar{c}\,\delta_2]$, and the
plug-in Taylor $L^2$ bounds) and formalizes the two-sided $O(n^{-5/2})$ asymptotic expansion and
upper bound for the plug-in bias coupling
$\mathbb{E}[\bar{c}(F(\bar{\mathbf{x}}) - F(\mathbf{x}^*))]$, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2208_07996.est_expectedScaleC_Fdiff_exact`,
  `Papers.arxiv_2208_07996.est_expectedScaleC_Fdiff`:
  two-sided $O(n^{-5/2})$ expansion and upper bound using `sigma3`, `sigma4`, and `sigma3Prime`
  for $\mathbb{E}[\bar{c}(F(\bar{\mathbf{x}}) - F(\mathbf{x}^*))]$.

## Source correspondence

Source: `main.tex` (`arXiv:2208.07996v2`).

- `\label{eqn:est_cbar_Fdiff}` (§7.2.7): `est_expectedScaleC_Fdiff_exact`,
  `est_expectedScaleC_Fdiff`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix InnerProductSpace

namespace Papers.arxiv_2208_07996

/-! ### Section 1: Plug-In Bias Coupling Helper Lemmas and Asymptotic Estimates -/

private lemma expectedScaleC_sq_le_div_sq {d n : ℕ} (hn : 1 ≤ n)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    {C_sq : ℝ} (hCsq0 : 0 ≤ C_sq)
    (hCsq : ∫ x, (expectedScaleC F x) ^ 2 ∂sampleLaw μ n ≤
      (sigma2 F μ + 2 * sigma1 F μ / F (xStar μ)) ^ 2 / (4 * (n : ℝ) ^ 2) +
        C_sq / (n : ℝ) ^ ((5 : ℝ) / 2)) :
    ∫ x, (expectedScaleC F x) ^ 2 ∂sampleLaw μ n ≤
      ((sigma2 F μ + 2 * sigma1 F μ / F (xStar μ)) ^ 2 / 4 + C_sq) / (n : ℝ) ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hpow : (n : ℝ) ^ (2 : ℝ) ≤ (n : ℝ) ^ ((5 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have h25 : C_sq / (n : ℝ) ^ ((5 : ℝ) / 2) ≤ C_sq / (n : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast (n : ℝ) 2]
    exact div_le_div_of_nonneg_left hCsq0 (Real.rpow_pos_of_pos hn_pos 2) hpow
  linarith [hCsq, show (sigma2 F μ + 2 * sigma1 F μ / F (xStar μ)) ^ 2 / (4 * (n : ℝ) ^ 2) +
    C_sq / (n : ℝ) ^ 2 =
    ((sigma2 F μ + 2 * sigma1 F μ / F (xStar μ)) ^ 2 / 4 + C_sq) / (n : ℝ) ^ 2 by ring]

private lemma scaleBias_fdiff_lead_integrable {d n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (hμ : HasFiniteMomentsAllOrders μ) :
    Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      scaleLeadM μ F x * ⟪gradVec F (xStar μ), sampleAvg x - xStar μ⟫_ℝ) (sampleLaw μ n) ∧
    Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      scaleSecondCB μ F x * ⟪gradVec F (xStar μ), sampleAvg x - xStar μ⟫_ℝ) (sampleLaw μ n) ∧
    Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      scaleLeadM μ F x *
        ((1 / 2 : ℝ) * quadForm (hessianMatrix F (xStar μ)) (sampleAvg x - xStar μ)))
      (sampleLaw μ n) := by
  refine ⟨?_, ?_, ?_⟩
  · have hpt : (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
          scaleLeadM μ F x * ⟪gradVec F (xStar μ), sampleAvg x - xStar μ⟫_ℝ) =
        fun x ↦ -(2 * (n : ℝ) ^ 2)⁻¹ *
          (⟪gradVec F (xStar μ), sampleAvg x - xStar μ⟫_ℝ *
            ∑ i : Fin n, quadForm (scalingMatrixA F (xStar μ)) (x i - sampleAvg x)) :=
      funext fun x ↦ by rw [scaleLeadM_apply]; ring
    rw [hpt]
    exact (integrable_sampleAvg_inner_mul_empirical_quadForm μ hμ.hasFiniteMomentsUpTo8
      (gradVec F (xStar μ)) (scalingMatrixA F (xStar μ))).const_mul _
  · have hpt : (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
          scaleSecondCB μ F x * ⟪gradVec F (xStar μ), sampleAvg x - xStar μ⟫_ℝ) =
        fun x ↦ -(2 * (n : ℝ) ^ 2)⁻¹ * (⟪gradVec F (xStar μ), sampleAvg x - xStar μ⟫_ℝ *
          ∑ i : Fin n, thirdForm (scalingTensorB F (xStar μ)) (x i - sampleAvg x)
            (x i - sampleAvg x) (sampleAvg x - xStar μ)) :=
      funext fun x ↦ by rw [scaleSecondCB_apply]; ring
    rw [hpt]
    exact (integrable_sampleAvg_inner_mul_empirical_thirdForm μ hμ.hasFiniteMomentsUpTo8
      (gradVec F (xStar μ)) (scalingTensorB F (xStar μ))).const_mul _
  · have hpt : (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
          scaleLeadM μ F x *
            ((1 / 2 : ℝ) * quadForm (hessianMatrix F (xStar μ)) (sampleAvg x - xStar μ))) =
        fun x ↦ -(4 * (n : ℝ) ^ 2)⁻¹ *
          (quadForm (hessianMatrix F (xStar μ)) (sampleAvg x - xStar μ) *
            ∑ i : Fin n, quadForm (scalingMatrixA F (xStar μ)) (x i - sampleAvg x)) :=
      funext fun x ↦ by rw [scaleLeadM_apply]; ring
    rw [hpt]
    exact (integrable_sampleAvg_quadForm_mul_empirical_quadForm μ hμ.hasFiniteMomentsUpTo8
      (hessianMatrix F (xStar μ)) (scalingMatrixA F (xStar μ))).const_mul _

private lemma scaleBias_fdiff_I1_bound {d n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (F : EuclideanSpace ℝ (Fin d) → ℝ) {C_1 : ℝ}
    (hC1 : |((n : ℝ) ^ 2)⁻¹ * ∫ x, ⟪gradVec F (xStar μ), sampleAvg x - xStar μ⟫_ℝ *
        (∑ i : Fin n, quadForm (scalingMatrixA F (xStar μ)) (x i - sampleAvg x))
          ∂sampleLaw μ n -
        ((n : ℝ) ^ 2)⁻¹ * centeredInnerQuadFormIntegral μ (gradVec F (xStar μ))
          (scalingMatrixA F (xStar μ))| ≤ C_1 / (n : ℝ) ^ ((5 : ℝ) / 2)) :
    |∫ x, scaleLeadM μ F x * ⟪gradVec F (xStar μ), sampleAvg x - xStar μ⟫_ℝ ∂sampleLaw μ n -
        (-(2 * (n : ℝ) ^ 2)⁻¹ * centeredInnerQuadFormIntegral μ (gradVec F (xStar μ))
          (scalingMatrixA F (xStar μ)))| ≤ (C_1 / 2) / (n : ℝ) ^ ((5 : ℝ) / 2) := by
  have hpt : (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        scaleLeadM μ F x * ⟪gradVec F (xStar μ), sampleAvg x - xStar μ⟫_ℝ) =
      fun x ↦ -(2 : ℝ)⁻¹ * (((n : ℝ) ^ 2)⁻¹ *
        (⟪gradVec F (xStar μ), sampleAvg x - xStar μ⟫_ℝ *
          ∑ i : Fin n, quadForm (scalingMatrixA F (xStar μ)) (x i - sampleAvg x))) :=
    funext fun x ↦ by rw [scaleLeadM_apply]; ring
  rw [hpt, integral_const_mul, integral_const_mul]
  have hsub : -(2 : ℝ)⁻¹ * (((n : ℝ) ^ 2)⁻¹ *
        ∫ x, ⟪gradVec F (xStar μ), sampleAvg x - xStar μ⟫_ℝ *
          (∑ i : Fin n, quadForm (scalingMatrixA F (xStar μ)) (x i - sampleAvg x))
            ∂sampleLaw μ n) -
      -(2 * (n : ℝ) ^ 2)⁻¹ * centeredInnerQuadFormIntegral μ (gradVec F (xStar μ))
        (scalingMatrixA F (xStar μ)) =
      -(2 : ℝ)⁻¹ * (((n : ℝ) ^ 2)⁻¹ *
        ∫ x, ⟪gradVec F (xStar μ), sampleAvg x - xStar μ⟫_ℝ *
          (∑ i : Fin n, quadForm (scalingMatrixA F (xStar μ)) (x i - sampleAvg x))
            ∂sampleLaw μ n -
        ((n : ℝ) ^ 2)⁻¹ * centeredInnerQuadFormIntegral μ (gradVec F (xStar μ))
          (scalingMatrixA F (xStar μ))) := by ring
  rw [hsub, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)]
  exact (mul_le_mul_of_nonneg_left hC1 (by norm_num)).trans_eq (by ring)

private lemma scaleBias_fdiff_I2_bound {d n : ℕ} (hn : 1 ≤ n)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : HasBoundedFourthDeriv F) (hFstar_ne : F (xStar μ) ≠ 0) {C_2 : ℝ} (hC2_0 : 0 ≤ C_2)
    (hC2 : |((n : ℝ) ^ 2)⁻¹ * ∫ x, ⟪gradVec F (xStar μ), sampleAvg x - xStar μ⟫_ℝ *
        (∑ i : Fin n, thirdForm (scalingTensorB F (xStar μ)) (x i - sampleAvg x)
          (x i - sampleAvg x) (sampleAvg x - xStar μ)) ∂sampleLaw μ n -
        ((n : ℝ) ^ 2)⁻¹ * contractedThirdScalar μ (gradVec F (xStar μ))
          (scalingTensorB F (xStar μ))| ≤ C_2 / (n : ℝ) ^ 3) :
    |∫ x, scaleSecondCB μ F x * ⟪gradVec F (xStar μ), sampleAvg x - xStar μ⟫_ℝ ∂sampleLaw μ n -
        (-2 * sigma4 F μ - 8 * sigma12 F μ / F (xStar μ) +
          4 * (sigma1 F μ) ^ 2 / (F (xStar μ)) ^ 2) / (4 * (n : ℝ) ^ 2)| ≤
      (C_2 / 2) / (n : ℝ) ^ ((5 : ℝ) / 2) := by
  have hpt : (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        scaleSecondCB μ F x * ⟪gradVec F (xStar μ), sampleAvg x - xStar μ⟫_ℝ) =
      fun x ↦ -(2 : ℝ)⁻¹ * (((n : ℝ) ^ 2)⁻¹ *
        (⟪gradVec F (xStar μ), sampleAvg x - xStar μ⟫_ℝ *
          ∑ i : Fin n, thirdForm (scalingTensorB F (xStar μ)) (x i - sampleAvg x)
            (x i - sampleAvg x) (sampleAvg x - xStar μ))) :=
    funext fun x ↦ by rw [scaleSecondCB_apply]; ring
  rw [hpt, integral_const_mul, integral_const_mul]
  have hcon := contractedThirdScalar_scalingTensorB_eq hF μ hFstar_ne
  have hsub : -(2 : ℝ)⁻¹ * (((n : ℝ) ^ 2)⁻¹ *
        ∫ x, ⟪gradVec F (xStar μ), sampleAvg x - xStar μ⟫_ℝ *
          (∑ i : Fin n, thirdForm (scalingTensorB F (xStar μ)) (x i - sampleAvg x)
            (x i - sampleAvg x) (sampleAvg x - xStar μ)) ∂sampleLaw μ n) -
      (-2 * sigma4 F μ - 8 * sigma12 F μ / F (xStar μ) +
        4 * (sigma1 F μ) ^ 2 / (F (xStar μ)) ^ 2) / (4 * (n : ℝ) ^ 2) =
      -(2 : ℝ)⁻¹ * (((n : ℝ) ^ 2)⁻¹ *
        ∫ x, ⟪gradVec F (xStar μ), sampleAvg x - xStar μ⟫_ℝ *
          (∑ i : Fin n, thirdForm (scalingTensorB F (xStar μ)) (x i - sampleAvg x)
            (x i - sampleAvg x) (sampleAvg x - xStar μ)) ∂sampleLaw μ n -
        ((n : ℝ) ^ 2)⁻¹ * contractedThirdScalar μ (gradVec F (xStar μ))
          (scalingTensorB F (xStar μ))) := by
    rw [show contractedThirdScalar μ (gradVec F (xStar μ)) (scalingTensorB F (xStar μ)) =
        sigma4 F μ + 4 * sigma12 F μ / F (xStar μ) -
        2 * (sigma1 F μ) ^ 2 / (F (xStar μ)) ^ 2 from hcon]
    ring
  rw [hsub, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)]
  have hle := div_pow_le_div_rpow (div_nonneg hC2_0 zero_le_two) hn (by norm_num : (5 : ℝ) / 2 ≤ 3)
  exact ((mul_le_mul_of_nonneg_left hC2 (by norm_num)).trans_eq (by ring)).trans hle

private lemma scaleBias_fdiff_I3_bound {d n : ℕ} (hn : 1 ≤ n)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    {C_3 : ℝ} (hC3_0 : 0 ≤ C_3)
    (hC3 : |∫ x, quadForm (hessianMatrix F (xStar μ)) (sampleAvg x - xStar μ) *
          (∑ i : Fin n, quadForm (scalingMatrixA F (xStar μ)) (x i - sampleAvg x))
            ∂sampleLaw μ n -
        Matrix.trace (moment2Matrix μ * hessianMatrix F (xStar μ)) *
          Matrix.trace (moment2Matrix μ * scalingMatrixA F (xStar μ))| ≤ C_3 / (n : ℝ)) :
    |∫ x, scaleLeadM μ F x *
          ((1 / 2 : ℝ) * quadForm (hessianMatrix F (xStar μ)) (sampleAvg x - xStar μ))
            ∂sampleLaw μ n -
        (-(sigma2 F μ) ^ 2 - 2 * sigma1 F μ * sigma2 F μ / F (xStar μ)) / (4 * (n : ℝ) ^ 2)| ≤
      (C_3 / 4) / (n : ℝ) ^ ((5 : ℝ) / 2) := by
  have hpt : (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        scaleLeadM μ F x *
          ((1 / 2 : ℝ) * quadForm (hessianMatrix F (xStar μ)) (sampleAvg x - xStar μ))) =
      fun x ↦ -(4 * (n : ℝ) ^ 2)⁻¹ *
        (quadForm (hessianMatrix F (xStar μ)) (sampleAvg x - xStar μ) *
          ∑ i : Fin n, quadForm (scalingMatrixA F (xStar μ)) (x i - sampleAvg x)) :=
    funext fun x ↦ by rw [scaleLeadM_apply]; ring
  rw [hpt, integral_const_mul]
  have hsub : -(4 * (n : ℝ) ^ 2)⁻¹ *
        ∫ x, quadForm (hessianMatrix F (xStar μ)) (sampleAvg x - xStar μ) *
          (∑ i : Fin n, quadForm (scalingMatrixA F (xStar μ)) (x i - sampleAvg x))
            ∂sampleLaw μ n -
      (-(sigma2 F μ) ^ 2 - 2 * sigma1 F μ * sigma2 F μ / F (xStar μ)) / (4 * (n : ℝ) ^ 2) =
      -(4 * (n : ℝ) ^ 2)⁻¹ *
        (∫ x, quadForm (hessianMatrix F (xStar μ)) (sampleAvg x - xStar μ) *
          (∑ i : Fin n, quadForm (scalingMatrixA F (xStar μ)) (x i - sampleAvg x))
            ∂sampleLaw μ n -
          Matrix.trace (moment2Matrix μ * hessianMatrix F (xStar μ)) *
            Matrix.trace (moment2Matrix μ * scalingMatrixA F (xStar μ))) := by
    rw [← sigma2_eq_trace F μ, trace_moment2Matrix_scalingMatrixA F μ]; ring
  rw [hsub, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (4 * (n : ℝ) ^ 2)⁻¹)]
  exact ((mul_le_mul_of_nonneg_left hC3 (by positivity)).trans_eq (by ring)).trans
    (div_pow_le_div_rpow (div_nonneg hC3_0 (by norm_num)) hn (by norm_num : (5 : ℝ) / 2 ≤ 3))

private lemma abs_integral_mul_le_rpow_4_1 {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {n : ℕ} (hn_pos : (0 : ℝ) < (n : ℝ)) {U V : α → ℝ} {C_U C_V : ℝ}
    (hCU0 : 0 ≤ C_U) (hCV0 : 0 ≤ C_V)
    (hU : AEStronglyMeasurable U ν) (hV : AEStronglyMeasurable V ν)
    (hU2_int : Integrable (fun x ↦ (U x) ^ 2) ν) (hV2_int : Integrable (fun x ↦ (V x) ^ 2) ν)
    (hU2_le : ∫ x, (U x) ^ 2 ∂ν ≤ C_U / (n : ℝ) ^ 4)
    (hV2_le : ∫ x, (V x) ^ 2 ∂ν ≤ C_V / (n : ℝ)) :
    Integrable (fun x ↦ U x * V x) ν ∧
      |∫ x, U x * V x ∂ν| ≤ (Real.sqrt C_U * Real.sqrt C_V) / (n : ℝ) ^ ((5 : ℝ) / 2) := by
  refine ⟨integrable_mul_of_integrable_sq hU hV hU2_int hV2_int, ?_⟩
  have hcs := abs_integral_mul_le_sqrt hU hV hU2_int hV2_int
  have hs1 : Real.sqrt (∫ x, (U x) ^ 2 ∂ν) ≤ Real.sqrt C_U / (n : ℝ) ^ 2 := by
    have h := Real.sqrt_le_sqrt hU2_le
    rwa [Real.sqrt_div hCU0, show (n : ℝ) ^ 4 = ((n : ℝ) ^ 2) ^ 2 by ring,
      Real.sqrt_sq (sq_nonneg _)] at h
  have hs2 : Real.sqrt (∫ x, (V x) ^ 2 ∂ν) ≤ Real.sqrt C_V / Real.sqrt (n : ℝ) := by
    simpa only [Real.sqrt_div hCV0] using Real.sqrt_le_sqrt hV2_le
  exact (hcs.trans (mul_le_mul hs1 hs2 (Real.sqrt_nonneg _) (by positivity))).trans_eq
    (by rw [div_mul_div_comm, rpow_five_halves hn_pos])

private lemma abs_integral_mul_le_rpow_3_2 {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {n : ℕ} (hn_pos : (0 : ℝ) < (n : ℝ)) {U V : α → ℝ} {C_U C_V : ℝ}
    (hCU0 : 0 ≤ C_U) (hCV0 : 0 ≤ C_V)
    (hU : AEStronglyMeasurable U ν) (hV : AEStronglyMeasurable V ν)
    (hU2_int : Integrable (fun x ↦ (U x) ^ 2) ν) (hV2_int : Integrable (fun x ↦ (V x) ^ 2) ν)
    (hU2_le : ∫ x, (U x) ^ 2 ∂ν ≤ C_U / (n : ℝ) ^ 3)
    (hV2_le : ∫ x, (V x) ^ 2 ∂ν ≤ C_V / (n : ℝ) ^ 2) :
    Integrable (fun x ↦ U x * V x) ν ∧
      |∫ x, U x * V x ∂ν| ≤ (Real.sqrt C_U * Real.sqrt C_V) / (n : ℝ) ^ ((5 : ℝ) / 2) := by
  refine ⟨integrable_mul_of_integrable_sq hU hV hU2_int hV2_int, ?_⟩
  have hcs := abs_integral_mul_le_sqrt hU hV hU2_int hV2_int
  have hs1 : Real.sqrt (∫ x, (U x) ^ 2 ∂ν) ≤ Real.sqrt C_U / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
    have h := Real.sqrt_le_sqrt hU2_le
    rwa [Real.sqrt_div hCU0, sqrt_cube hn_pos.le] at h
  have hs2 : Real.sqrt (∫ x, (V x) ^ 2 ∂ν) ≤ Real.sqrt C_V / (n : ℝ) := by
    have h := Real.sqrt_le_sqrt hV2_le
    rwa [Real.sqrt_div hCV0, Real.sqrt_sq hn_pos.le] at h
  exact (hcs.trans (mul_le_mul hs1 hs2 (Real.sqrt_nonneg _) (by positivity))).trans_eq
    (by rw [div_mul_div_comm, mul_comm ((n : ℝ) * Real.sqrt (n : ℝ)), ← mul_assoc, ← sq,
      rpow_five_halves hn_pos])

private lemma abs_integral_mul_le_rpow_2_3 {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {n : ℕ} (hn_pos : (0 : ℝ) < (n : ℝ)) {U V : α → ℝ} {C_U C_V : ℝ}
    (hCU0 : 0 ≤ C_U) (hCV0 : 0 ≤ C_V)
    (hU : AEStronglyMeasurable U ν) (hV : AEStronglyMeasurable V ν)
    (hU2_int : Integrable (fun x ↦ (U x) ^ 2) ν) (hV2_int : Integrable (fun x ↦ (V x) ^ 2) ν)
    (hU2_le : ∫ x, (U x) ^ 2 ∂ν ≤ C_U / (n : ℝ) ^ 2)
    (hV2_le : ∫ x, (V x) ^ 2 ∂ν ≤ C_V / (n : ℝ) ^ 3) :
    Integrable (fun x ↦ U x * V x) ν ∧
      |∫ x, U x * V x ∂ν| ≤ (Real.sqrt C_U * Real.sqrt C_V) / (n : ℝ) ^ ((5 : ℝ) / 2) := by
  obtain ⟨hint, hbd⟩ :=
    abs_integral_mul_le_rpow_3_2 hn_pos hCV0 hCU0 hV hU hV2_int hU2_int hV2_le hU2_le
  have hswap : (fun x ↦ U x * V x) = fun x ↦ V x * U x := funext fun x ↦ mul_comm _ _
  rw [hswap, mul_comm (Real.sqrt C_U) (Real.sqrt C_V)]
  exact ⟨hint, hbd⟩

private lemma scaleBias_fdiff_integral_split {d n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (LF QF RF : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ)
    (hRF : ∀ x, RF x = (F (sampleAvg x) - F (xStar μ)) - (LF x + QF x))
    (ht1 : Integrable (fun x ↦ scaleLeadM μ F x * LF x) (sampleLaw μ n))
    (ht2 : Integrable (fun x ↦ scaleSecondCB μ F x * LF x) (sampleLaw μ n))
    (ht3 : Integrable (fun x ↦ scaleLeadM μ F x * QF x) (sampleLaw μ n))
    (ht4 : Integrable (fun x ↦
      (expectedScaleC F x - scaleLeadM μ F x - scaleSecondCB μ F x) * LF x) (sampleLaw μ n))
    (ht5 : Integrable (fun x ↦
      (expectedScaleC F x - scaleLeadM μ F x) * QF x) (sampleLaw μ n))
    (ht6 : Integrable (fun x ↦ expectedScaleC F x * RF x) (sampleLaw μ n)) :
    ∫ x, expectedScaleC F x * (F (sampleAvg x) - F (xStar μ)) ∂sampleLaw μ n =
      ((((∫ x, scaleLeadM μ F x * LF x ∂sampleLaw μ n +
        ∫ x, scaleSecondCB μ F x * LF x ∂sampleLaw μ n) +
        ∫ x, scaleLeadM μ F x * QF x ∂sampleLaw μ n) +
        ∫ x, (expectedScaleC F x - scaleLeadM μ F x - scaleSecondCB μ F x) * LF x
          ∂sampleLaw μ n) +
        ∫ x, (expectedScaleC F x - scaleLeadM μ F x) * QF x ∂sampleLaw μ n) +
        ∫ x, expectedScaleC F x * RF x ∂sampleLaw μ n := by
  have hsplit : (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      expectedScaleC F x * (F (sampleAvg x) - F (xStar μ))) =
      fun x ↦ (((((scaleLeadM μ F x * LF x + scaleSecondCB μ F x * LF x) +
        scaleLeadM μ F x * QF x) +
        (expectedScaleC F x - scaleLeadM μ F x - scaleSecondCB μ F x) * LF x) +
        (expectedScaleC F x - scaleLeadM μ F x) * QF x) +
        expectedScaleC F x * RF x) := funext fun x ↦ by rw [hRF x]; ring
  rw [hsplit, integral_add (scaleBias_integrable_add_fn (scaleBias_integrable_add_fn
      (scaleBias_integrable_add_fn (scaleBias_integrable_add_fn ht1 ht2) ht3)
      ht4) ht5) ht6,
    integral_add (scaleBias_integrable_add_fn (scaleBias_integrable_add_fn
      (scaleBias_integrable_add_fn ht1 ht2) ht3) ht4) ht5,
    integral_add (scaleBias_integrable_add_fn (scaleBias_integrable_add_fn ht1 ht2)
      ht3) ht4, integral_add (scaleBias_integrable_add_fn ht1 ht2) ht3,
    integral_add ht1 ht2]

private lemma abs_add6_le (a1 a2 a3 a4 a5 a6 : ℝ) :
    |a1 + a2 + a3 + a4 + a5 + a6| ≤ |a1| + |a2| + |a3| + |a4| + |a5| + |a6| := by
  have ht1 := abs_add_le (a1 + a2 + a3 + a4 + a5) a6
  have ht2 := abs_add_le (a1 + a2 + a3 + a4) a5
  have ht3 := abs_add_le (a1 + a2 + a3) a4
  have ht4 := abs_add_le (a1 + a2) a3
  have ht5 := abs_add_le a1 a2
  linarith

/-- Exact two-sided $O(n^{-5/2})$ asymptotic expansion of
$\mathbb{E}[\bar{c}(F(\bar{\mathbf{x}}) - F(\mathbf{x}^*))]$ retaining the explicit
`centeredInnerQuadFormIntegral` term under `HasBoundedFourthDeriv`,
`HasFiniteMomentsAllOrders`, and `HasPositiveLowerBound`. -/
theorem est_expectedScaleC_Fdiff_exact {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : HasBoundedFourthDeriv F)
    (hμ : HasFiniteMomentsAllOrders μ) (hpos : HasPositiveLowerBound F) :
    ∃ C ≥ (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      |∫ x, expectedScaleC F x * (F (sampleAvg x) - F (xStar μ)) ∂sampleLaw μ n -
        (-(2 * (n : ℝ) ^ 2)⁻¹ *
            centeredInnerQuadFormIntegral μ (gradVec F (xStar μ)) (scalingMatrixA F (xStar μ)) +
          (-(sigma2 F μ) ^ 2 - 2 * sigma1 F μ * sigma2 F μ / F (xStar μ) - 2 * sigma4 F μ -
              8 * sigma12 F μ / F (xStar μ) + 4 * (sigma1 F μ) ^ 2 / (F (xStar μ)) ^ 2) /
            (4 * (n : ℝ) ^ 2))| ≤
        C / (n : ℝ) ^ ((5 : ℝ) / 2) := by
  have hF_cont : Continuous F := ((hasBoundedFourthDeriv_iff F).mp hF).1.continuous
  rcases (hasPositiveLowerBound_iff F).mp hpos with ⟨B, hB, hFB⟩
  have hFstar_ne : F (xStar μ) ≠ 0 := (hB.trans_le (hFB (xStar μ))).ne'
  let gstar := gradVec F (xStar μ)
  let Hstar := hessianMatrix F (xStar μ)
  let Astar := scalingMatrixA F (xStar μ)
  let Bstar := scalingTensorB F (xStar μ)
  have hAsymm := scalingMatrixA_symm hF (xStar μ)
  obtain ⟨C_1, hC1_0, hC1⟩ :=
    sampleAvg_inner_mul_empirical_quadForm_approx μ hμ.hasFiniteMomentsUpTo8 gstar Astar hAsymm
  obtain ⟨C_2, hC2_0, hC2⟩ :=
    sampleAvg_inner_mul_empirical_thirdForm_approx μ hμ.hasFiniteMomentsUpTo8 gstar Bstar
  obtain ⟨C_3, hC3_0, hC3⟩ :=
    sampleAvg_quadForm_mul_empirical_quadForm_approx μ hμ.hasFiniteMomentsUpTo8 Hstar Astar hAsymm
  obtain ⟨C_rem, hCrem0, hCrem⟩ := scaleRem_sq_integral_le μ hF hμ hpos
  obtain ⟨C_tot, hCtot0, hCtot⟩ := scaleTotRem_sq_integral_le μ hF hμ hpos
  obtain ⟨C_sq, hCsq0, hCsq⟩ := est_expectedScaleC_sq μ hF hμ hpos
  obtain ⟨C_L, C_Q, C_RF, hCL_0, hCQ_0, hCRF_0, hTay⟩ := sampleAvg_Fdiff_taylor_bounds μ hF hμ
  let C_c : ℝ := (sigma2 F μ + 2 * sigma1 F μ / F (xStar μ)) ^ 2 / 4 + C_sq
  have hCc_0 : 0 ≤ C_c := by dsimp [C_c]; positivity
  let C : ℝ := C_1 / 2 + C_2 / 2 + C_3 / 4 +
    Real.sqrt C_rem * Real.sqrt C_L + Real.sqrt C_tot * Real.sqrt C_Q +
    Real.sqrt C_c * Real.sqrt C_RF
  refine ⟨C, by dsimp [C]; positivity, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hLF2_int, hQF2_int, hRF2_int, hLF2_le, hQF2_le, hRF2_le⟩ := hTay n hn
  let LF : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ := fun x ↦ ⟪gstar, sampleAvg x - xStar μ⟫_ℝ
  let QF : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun x ↦ (1 / 2 : ℝ) * quadForm Hstar (sampleAvg x - xStar μ)
  let RF : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun x ↦ (F (sampleAvg x) - F (xStar μ)) - (LF x + QF x)
  have hLF_cont : Continuous LF :=
    continuous_const.inner (continuous_sampleAvg.sub continuous_const)
  have hQF_cont : Continuous QF :=
    continuous_const.mul
      ((continuous_quadForm Hstar).comp (continuous_sampleAvg.sub continuous_const))
  have hRF_cont : Continuous RF :=
    ((hF_cont.comp continuous_sampleAvg).sub continuous_const).sub (hLF_cont.add hQF_cont)
  have hc2_int := integrable_expectedScaleC_sq hn hF hμ hpos
  have hc2_le : ∫ x, (expectedScaleC F x) ^ 2 ∂sampleLaw μ n ≤ C_c / (n : ℝ) ^ 2 :=
    expectedScaleC_sq_le_div_sq hn μ F hCsq0 (hCsq n hn)
  have hlead_int := scaleBias_fdiff_lead_integrable (n := n) μ F hμ
  have hint_t1 : Integrable (fun x ↦ scaleLeadM μ F x * LF x) (sampleLaw μ n) := hlead_int.1
  have hint_t2 : Integrable (fun x ↦ scaleSecondCB μ F x * LF x) (sampleLaw μ n) := hlead_int.2.1
  have hint_t3 : Integrable (fun x ↦ scaleLeadM μ F x * QF x) (sampleLaw μ n) := hlead_int.2.2
  obtain ⟨hint_t4, hI4⟩ := abs_integral_mul_le_rpow_4_1 hn_pos hCrem0 hCL_0
    (((continuous_expectedScaleC hn hF_cont hpos).sub (continuous_scaleLeadM μ F)).sub
      (continuous_scaleSecondCB μ F)).aestronglyMeasurable
    hLF_cont.aestronglyMeasurable (hCrem n hn).1 hLF2_int (hCrem n hn).2 hLF2_le
  obtain ⟨hint_t5, hI5⟩ := abs_integral_mul_le_rpow_3_2 hn_pos hCtot0 hCQ_0
    ((continuous_expectedScaleC hn hF_cont hpos).sub
      (continuous_scaleLeadM μ F)).aestronglyMeasurable
    hQF_cont.aestronglyMeasurable (hCtot n hn).1 hQF2_int (hCtot n hn).2 hQF2_le
  obtain ⟨hint_t6, hI6⟩ := abs_integral_mul_le_rpow_2_3 hn_pos hCc_0 hCRF_0
    (continuous_expectedScaleC hn hF_cont hpos).aestronglyMeasurable
    hRF_cont.aestronglyMeasurable hc2_int hRF2_int hc2_le hRF2_le
  rw [scaleBias_fdiff_integral_split μ F LF QF RF (fun _ ↦ rfl)
    hint_t1 hint_t2 hint_t3 hint_t4 hint_t5 hint_t6]
  have hI1 := scaleBias_fdiff_I1_bound μ F (hC1 n hn)
  have hI2 := scaleBias_fdiff_I2_bound hn μ hF hFstar_ne hC2_0 (hC2 n hn)
  have hI3 := scaleBias_fdiff_I3_bound hn μ F hC3_0 (hC3 n hn)
  let A1 := ∫ x, scaleLeadM μ F x * LF x ∂sampleLaw μ n -
    (-(2 * (n : ℝ) ^ 2)⁻¹ * centeredInnerQuadFormIntegral μ gstar Astar)
  let A2 := ∫ x, scaleSecondCB μ F x * LF x ∂sampleLaw μ n -
    (-2 * sigma4 F μ - 8 * sigma12 F μ / F (xStar μ) +
      4 * (sigma1 F μ) ^ 2 / (F (xStar μ)) ^ 2) / (4 * (n : ℝ) ^ 2)
  let A3 := ∫ x, scaleLeadM μ F x * QF x ∂sampleLaw μ n -
    (-(sigma2 F μ) ^ 2 - 2 * sigma1 F μ * sigma2 F μ / F (xStar μ)) / (4 * (n : ℝ) ^ 2)
  let A4 := ∫ x, (expectedScaleC F x - scaleLeadM μ F x - scaleSecondCB μ F x) *
    LF x ∂sampleLaw μ n
  let A5 := ∫ x, (expectedScaleC F x - scaleLeadM μ F x) * QF x ∂sampleLaw μ n
  let A6 := ∫ x, expectedScaleC F x * RF x ∂sampleLaw μ n
  have hrearr : (((((∫ x, scaleLeadM μ F x * LF x ∂sampleLaw μ n +
          ∫ x, scaleSecondCB μ F x * LF x ∂sampleLaw μ n) +
          ∫ x, scaleLeadM μ F x * QF x ∂sampleLaw μ n) + A4) + A5) + A6) -
        (-(2 * (n : ℝ) ^ 2)⁻¹ * centeredInnerQuadFormIntegral μ gstar Astar +
          (-(sigma2 F μ) ^ 2 - 2 * sigma1 F μ * sigma2 F μ / F (xStar μ) - 2 * sigma4 F μ -
            8 * sigma12 F μ / F (xStar μ) + 4 * (sigma1 F μ) ^ 2 / (F (xStar μ)) ^ 2) /
          (4 * (n : ℝ) ^ 2)) = A1 + A2 + A3 + A4 + A5 + A6 := by
    dsimp [A1, A2, A3, A4, A5, A6]; ring
  rw [hrearr]
  have htri := abs_add6_le A1 A2 A3 A4 A5 A6
  change |A1| ≤ _ at hI1; change |A2| ≤ _ at hI2; change |A3| ≤ _ at hI3
  change |A4| ≤ _ at hI4; change |A5| ≤ _ at hI5; change |A6| ≤ _ at hI6
  linarith [show (C_1 / 2) / (n : ℝ) ^ ((5 : ℝ) / 2) + (C_2 / 2) / (n : ℝ) ^ ((5 : ℝ) / 2) +
    (C_3 / 4) / (n : ℝ) ^ ((5 : ℝ) / 2) +
    (Real.sqrt C_rem * Real.sqrt C_L) / (n : ℝ) ^ ((5 : ℝ) / 2) +
    (Real.sqrt C_tot * Real.sqrt C_Q) / (n : ℝ) ^ ((5 : ℝ) / 2) +
    (Real.sqrt C_c * Real.sqrt C_RF) / (n : ℝ) ^ ((5 : ℝ) / 2) =
    C / (n : ℝ) ^ ((5 : ℝ) / 2) by dsimp [C]; ring]

/-- Exact asymptotic upper bound on the plug-in bias coupling
$\mathbb{E}[\bar{c}(F(\bar{\mathbf{x}}) - F(\mathbf{x}^*))]$ using
`centeredInnerQuadFormIntegral_scalingMatrixA_eq` ($\sigma_3 + 2\sigma'_3 / F(\mathbf{x}^*)$)
under `HasBoundedFourthDeriv`, `HasFiniteMomentsAllOrders`, and `HasPositiveLowerBound`. -/
theorem est_expectedScaleC_Fdiff {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : HasBoundedFourthDeriv F)
    (hμ : HasFiniteMomentsAllOrders μ) (hpos : HasPositiveLowerBound F) :
    ∃ C ≥ (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      ∫ x, expectedScaleC F x * (F (sampleAvg x) - F (xStar μ)) ∂sampleLaw μ n ≤
        (-(sigma2 F μ) ^ 2 - 2 * sigma3 F μ - 2 * sigma4 F μ -
            4 * sigma3Prime F μ / F (xStar μ) -
            (2 * sigma1 F μ * sigma2 F μ + 8 * sigma12 F μ) / F (xStar μ) +
            4 * (sigma1 F μ) ^ 2 / (F (xStar μ)) ^ 2) / (4 * (n : ℝ) ^ 2) +
          C / (n : ℝ) ^ ((5 : ℝ) / 2) := by
  obtain ⟨C, hC0, hC⟩ := est_expectedScaleC_Fdiff_exact μ hF hμ hpos
  refine ⟨C, hC0, fun n hn ↦ ?_⟩
  have hhigh := (abs_le.mp (hC n hn)).2
  rw [centeredInnerQuadFormIntegral_scalingMatrixA_eq μ hμ.hasFiniteMomentsUpTo8 F] at hhigh
  linarith [show -(2 * (n : ℝ) ^ 2)⁻¹ * (sigma3 F μ + 2 * sigma3Prime F μ / F (xStar μ)) +
      (-(sigma2 F μ) ^ 2 - 2 * sigma1 F μ * sigma2 F μ / F (xStar μ) - 2 * sigma4 F μ -
        8 * sigma12 F μ / F (xStar μ) + 4 * (sigma1 F μ) ^ 2 / (F (xStar μ)) ^ 2) /
      (4 * (n : ℝ) ^ 2) =
      (-(sigma2 F μ) ^ 2 - 2 * sigma3 F μ - 2 * sigma4 F μ - 4 * sigma3Prime F μ / F (xStar μ) -
        (2 * sigma1 F μ * sigma2 F μ + 8 * sigma12 F μ) / F (xStar μ) +
        4 * (sigma1 F μ) ^ 2 / (F (xStar μ)) ^ 2) / (4 * (n : ℝ) ^ 2) by ring]

end Papers.arxiv_2208_07996

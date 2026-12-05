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

public import Papers.arxiv_2208_07996.ScalingBiasPointwise

/-!
# Scaling Bias Integral Remainder Bounds

This module formalizes the $O(n^{-3})$ second-moment bound for the second-order bootstrap bias term
`scaleSecondCB` and the resulting $O(n^{-4})$ and $O(n^{-3})$ integrated remainder estimates
supporting the scaling bias asymptotic expansions, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2208_07996.scaleRem_sq_integral_le`:
  integrated $O(n^{-4})$ bound on $\mathbb{E}[(\bar{c} - M - B_2)^2]$.
- `Papers.arxiv_2208_07996.scaleTotRem_sq_integral_le`:
  integrated $O(n^{-3})$ bound on $\mathbb{E}[(\bar{c} - M)^2]$.

## Source correspondence

Source: `main.tex` (`arXiv:2208.07996v2`).

- `\label{eqn:cbar_decomp}`, `\label{eqn:est_cbar2}` (§7.2.5) and `\label{eqn:cbar_Fdiff_2}`,
  `\label{eqn:est_cbar_Fdiff}` (§7.2.7): `scaleRem_sq_integral_le`, `scaleTotRem_sq_integral_le`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix InnerProductSpace

namespace Papers.arxiv_2208_07996

/-! ### Section 1: Integrated Scaling Bias Remainder Bounds -/

private lemma scaleSecondCB_sq_integral_le {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (hμ : HasFiniteMomentsAllOrders μ) :
    ∃ C ≥ (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        (scaleSecondCB μ F x) ^ 2) (sampleLaw μ n) ∧
      ∫ x, (scaleSecondCB μ F x) ^ 2 ∂sampleLaw μ n ≤ C / (n : ℝ) ^ 3 := by
  let CT : ℝ := ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, |scalingTensorB F (xStar μ) a b c|
  have hCT : 0 ≤ CT :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      abs_nonneg _
  obtain ⟨C0, hC0_0, hC0⟩ :=
    integral_sampleAvg_pow_mul_empNormMom_sq_le (k := 1) (p := 0) (r := 2) μ hμ
  refine ⟨CT ^ 2 * C0, by positivity, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpt : ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
      (scaleSecondCB μ F x) ^ 2 ≤
        CT ^ 2 / (16 * (n : ℝ) ^ 2) *
          (‖sampleAvg x - xStar μ‖ ^ 1 * (1 + ‖sampleAvg x - xStar μ‖ ^ 0) *
            empNormMom 2 x) ^ 2 := fun x ↦ by
    have habs : |scaleSecondCB μ F x| ≤
        (CT / (4 * (n : ℝ))) *
          (‖sampleAvg x - xStar μ‖ ^ 1 * (1 + ‖sampleAvg x - xStar μ‖ ^ 0) *
            empNormMom 2 x) := by
      rw [scaleSecondCB_apply, abs_mul, abs_neg,
        abs_of_nonneg (by positivity : 0 ≤ (2 * (n : ℝ) ^ 2)⁻¹)]
      have hsum : |∑ i : Fin n, thirdForm (scalingTensorB F (xStar μ))
          (x i - sampleAvg x) (x i - sampleAvg x) (sampleAvg x - xStar μ)| ≤
          CT * ‖sampleAvg x - xStar μ‖ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        exact (abs_thirdForm_le_sum_abs_mul_norm (scalingTensorB F (xStar μ))
          (x i - sampleAvg x) (x i - sampleAvg x) (sampleAvg x - xStar μ)).trans_eq
          (by dsimp [CT]; ring)
      calc (2 * (n : ℝ) ^ 2)⁻¹ * _
          ≤ (2 * (n : ℝ) ^ 2)⁻¹ *
              (CT * ‖sampleAvg x - xStar μ‖ * ∑ i : Fin n, ‖x i - sampleAvg x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = (CT / (4 * (n : ℝ))) *
              (‖sampleAvg x - xStar μ‖ ^ 1 * (1 + ‖sampleAvg x - xStar μ‖ ^ 0) *
                empNormMom 2 x) := by
            rw [empNormMom_apply, pow_zero, pow_one, show (1 + (1 : ℝ)) = 2 by norm_num]
            field_simp [hn_pos.ne']; ring
    have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [sq_abs, mul_pow] at hsq
    exact hsq.trans_eq (by ring)
  have hint_dom := (hC0 n hn).1.const_mul (CT ^ 2 / (16 * (n : ℝ) ^ 2))
  have hint_lhs : Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      (scaleSecondCB μ F x) ^ 2) (sampleLaw μ n) := by
    refine hint_dom.mono' ((continuous_scaleSecondCB μ F).pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt x
  refine ⟨hint_lhs, ?_⟩
  have hmono := integral_mono hint_lhs hint_dom hpt
  rw [integral_const_mul] at hmono
  calc ∫ x, (scaleSecondCB μ F x) ^ 2 ∂sampleLaw μ n
      ≤ (CT ^ 2 / (16 * (n : ℝ) ^ 2)) * (C0 / (n : ℝ) ^ 1) :=
        hmono.trans (mul_le_mul_of_nonneg_left (hC0 n hn).2 (by positivity))
    _ = CT ^ 2 * C0 / (16 * (n : ℝ) ^ 3) := by ring
    _ ≤ CT ^ 2 * C0 / (n : ℝ) ^ 3 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith [sq_nonneg (n : ℝ)])

/-- Integrated $O(n^{-4})$ bound on $\mathbb{E}[(\bar{c} - M - B_2)^2]$ for the cubic and
higher-order Taylor remainder of the conditional expected bootstrap scaling shift. -/
lemma scaleRem_sq_integral_le {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : HasBoundedFourthDeriv F)
    (hμ : HasFiniteMomentsAllOrders μ) (hpos : HasPositiveLowerBound F) :
    ∃ C ≥ (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        (expectedScaleC F x - scaleLeadM μ F x - scaleSecondCB μ F x) ^ 2) (sampleLaw μ n) ∧
      ∫ x, (expectedScaleC F x - scaleLeadM μ F x - scaleSecondCB μ F x) ^ 2
          ∂sampleLaw μ n ≤ C / (n : ℝ) ^ 4 := by
  have hF_cont : Continuous F := ((hasBoundedFourthDeriv_iff F).mp hF).1.continuous
  obtain ⟨C_A, C_emp, C_bs, hCA0, hCemp0, hCbs0, hpt_rem⟩ :=
    expectedScaleC_pointwise_bound μ hF hpos
  obtain ⟨K_A, hKA0, hKA⟩ :=
    integral_sampleAvg_pow_mul_empNormMom_sq_le (k := 2) (p := 2) (r := 2) μ hμ
  obtain ⟨K_emp, hKemp0, hKemp⟩ := integral_empNormMom_sq_le (p := 5) (r := 3) μ hμ
  obtain ⟨K_bs4, hKbs4_0, hKbs4⟩ :=
    integral_poly_mul_bsNormMom_sq_le (p := 16) (r := 4) (by omega) μ hμ
  obtain ⟨K_bs32, hKbs32_0, hKbs32⟩ :=
    integral_poly_mul_bsNormMom_sq_le (p := 16) (r := 32) (by omega) μ hμ
  let C : ℝ := C_A ^ 2 * K_A + 4 * C_emp ^ 2 * K_emp + 8 * C_bs ^ 2 * (K_bs4 + K_bs32)
  refine ⟨C, by dsimp [C]; positivity, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let T1 : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ := fun x ↦
    C_A * (2 * (n : ℝ))⁻¹ * ‖sampleAvg x - xStar μ‖ ^ 2 *
      (1 + ‖sampleAvg x - xStar μ‖ ^ 2) * empNormMom 2 x
  let T2 : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ := fun x ↦
    C_emp * ((n : ℝ) ^ 2)⁻¹ * (1 + ‖sampleAvg x - xStar μ‖ ^ 5) * empNormMom 3 x
  let T3 : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ := fun x ↦
    C_bs * (1 + ‖sampleAvg x - xStar μ‖ ^ 16) * (bsNormMom 4 x + bsNormMom 32 x)
  have hT1_sq : ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
      (T1 x) ^ 2 = (C_A ^ 2 / (4 * (n : ℝ) ^ 2)) *
        (‖sampleAvg x - xStar μ‖ ^ 2 * (1 + ‖sampleAvg x - xStar μ‖ ^ 2) *
          empNormMom 2 x) ^ 2 := fun x ↦ by dsimp [T1]; ring
  have hT2_sq : ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
      (T2 x) ^ 2 = (C_emp ^ 2 / (n : ℝ) ^ 4) *
        ((1 + ‖sampleAvg x - xStar μ‖ ^ 5) * empNormMom 3 x) ^ 2 := fun x ↦ by dsimp [T2]; ring
  have hint_D1 : Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ 4 * (T1 x) ^ 2)
      (sampleLaw μ n) := by simp_rw [hT1_sq]; exact ((hKA n hn).1.const_mul _).const_mul 4
  have hint_D2 : Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ 4 * (T2 x) ^ 2)
      (sampleLaw μ n) := by simp_rw [hT2_sq]; exact ((hKemp n hn).1.const_mul _).const_mul 4
  have hint_D3 : Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      (8 * C_bs ^ 2) * (((1 + ‖sampleAvg x - xStar μ‖ ^ 16) * bsNormMom 4 x) ^ 2 +
        ((1 + ‖sampleAvg x - xStar μ‖ ^ 16) * bsNormMom 32 x) ^ 2)) (sampleLaw μ n) :=
    (scaleBias_integrable_add_fn (hKbs4 n hn).1 (hKbs32 n hn).1).const_mul (8 * C_bs ^ 2)
  have hint_dom :=
    scaleBias_integrable_add_fn (scaleBias_integrable_add_fn hint_D1 hint_D2) hint_D3
  have hpt_sq : ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
      (expectedScaleC F x - scaleLeadM μ F x - scaleSecondCB μ F x) ^ 2 ≤
        4 * (T1 x) ^ 2 + 4 * (T2 x) ^ 2 +
        (8 * C_bs ^ 2) * (((1 + ‖sampleAvg x - xStar μ‖ ^ 16) * bsNormMom 4 x) ^ 2 +
          ((1 + ‖sampleAvg x - xStar μ‖ ^ 16) * bsNormMom 32 x) ^ 2) := fun x ↦ by
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (hpt_rem n hn x) 2
    rw [sq_abs] at hsq
    change _ ≤ (T1 x + T2 x + T3 x) ^ 2 at hsq
    have h4 : (T1 x + T2 x + T3 x) ^ 2 ≤ 4 * (T1 x) ^ 2 + 4 * (T2 x) ^ 2 + 4 * (T3 x) ^ 2 := by
      nlinarith [sq_nonneg (T1 x - T2 x), sq_nonneg (T2 x - T3 x), sq_nonneg (T3 x - T1 x),
        sq_nonneg (T1 x), sq_nonneg (T2 x), sq_nonneg (T3 x)]
    have hT3 : (T3 x) ^ 2 ≤ (2 * C_bs ^ 2) *
        (((1 + ‖sampleAvg x - xStar μ‖ ^ 16) * bsNormMom 4 x) ^ 2 +
          ((1 + ‖sampleAvg x - xStar μ‖ ^ 16) * bsNormMom 32 x) ^ 2) := by
      dsimp [T3]
      have h1 : (C_bs * (1 + ‖sampleAvg x - xStar μ‖ ^ 16) *
          (bsNormMom 4 x + bsNormMom 32 x)) ^ 2 =
          C_bs ^ 2 * ((1 + ‖sampleAvg x - xStar μ‖ ^ 16) * bsNormMom 4 x +
            (1 + ‖sampleAvg x - xStar μ‖ ^ 16) * bsNormMom 32 x) ^ 2 := by ring
      rw [h1]
      nlinarith [sq_nonneg ((1 + ‖sampleAvg x - xStar μ‖ ^ 16) * bsNormMom 4 x -
        (1 + ‖sampleAvg x - xStar μ‖ ^ 16) * bsNormMom 32 x), sq_nonneg C_bs]
    linarith
  have hcont : Continuous (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      (expectedScaleC F x - scaleLeadM μ F x - scaleSecondCB μ F x) ^ 2) :=
    (((continuous_expectedScaleC hn hF_cont hpos).sub (continuous_scaleLeadM μ F)).sub
      (continuous_scaleSecondCB μ F)).pow 2
  have hint_lhs : Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      (expectedScaleC F x - scaleLeadM μ F x - scaleSecondCB μ F x) ^ 2) (sampleLaw μ n) := by
    refine hint_dom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt_sq x
  refine ⟨hint_lhs, (integral_mono hint_lhs hint_dom hpt_sq).trans ?_⟩
  rw [integral_add (scaleBias_integrable_add_fn hint_D1 hint_D2) hint_D3,
    integral_add hint_D1 hint_D2]
  have hI1 : ∫ x, 4 * (T1 x) ^ 2 ∂sampleLaw μ n ≤ C_A ^ 2 * K_A / (n : ℝ) ^ 4 := by
    simp_rw [hT1_sq, integral_const_mul]
    have h1 := mul_le_mul_of_nonneg_left (hKA n hn).2
      (by positivity : 0 ≤ C_A ^ 2 / (4 * (n : ℝ) ^ 2))
    calc 4 * ((C_A ^ 2 / (4 * (n : ℝ) ^ 2)) * _)
        ≤ 4 * ((C_A ^ 2 / (4 * (n : ℝ) ^ 2)) * (K_A / (n : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = C_A ^ 2 * K_A / (n : ℝ) ^ 4 := by field_simp [hn_pos.ne']
  have hI2 : ∫ x, 4 * (T2 x) ^ 2 ∂sampleLaw μ n ≤ 4 * C_emp ^ 2 * K_emp / (n : ℝ) ^ 4 := by
    simp_rw [hT2_sq, integral_const_mul]
    have h1 := mul_le_mul_of_nonneg_left (hKemp n hn).2
      (by positivity : 0 ≤ C_emp ^ 2 / (n : ℝ) ^ 4)
    exact (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans_eq (by ring)
  have hI3 : ∫ x, (8 * C_bs ^ 2) *
      (((1 + ‖sampleAvg x - xStar μ‖ ^ 16) * bsNormMom 4 x) ^ 2 +
        ((1 + ‖sampleAvg x - xStar μ‖ ^ 16) * bsNormMom 32 x) ^ 2) ∂sampleLaw μ n ≤
      8 * C_bs ^ 2 * (K_bs4 + K_bs32) / (n : ℝ) ^ 4 := by
    rw [integral_const_mul, integral_add (hKbs4 n hn).1 (hKbs32 n hn).1]
    exact (mul_le_mul_of_nonneg_left (add_le_add (hKbs4 n hn).2 (hKbs32 n hn).2)
      (by positivity)).trans_eq (by ring)
  exact (add_le_add (add_le_add hI1 hI2) hI3).trans_eq (by dsimp [C]; ring)

/-- Integrated $O(n^{-3})$ bound on $\mathbb{E}[(\bar{c} - M)^2]$ combining the second-order
bootstrap bias term and the higher-order Taylor remainder. -/
lemma scaleTotRem_sq_integral_le {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : HasBoundedFourthDeriv F)
    (hμ : HasFiniteMomentsAllOrders μ) (hpos : HasPositiveLowerBound F) :
    ∃ C ≥ (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        (expectedScaleC F x - scaleLeadM μ F x) ^ 2) (sampleLaw μ n) ∧
      ∫ x, (expectedScaleC F x - scaleLeadM μ F x) ^ 2 ∂sampleLaw μ n ≤ C / (n : ℝ) ^ 3 := by
  have hF_cont : Continuous F := ((hasBoundedFourthDeriv_iff F).mp hF).1.continuous
  obtain ⟨C1, hC1_0, hC1⟩ := scaleSecondCB_sq_integral_le μ F hμ
  obtain ⟨C2, hC2_0, hC2⟩ := scaleRem_sq_integral_le μ hF hμ hpos
  refine ⟨2 * (C1 + C2), by positivity, fun n hn ↦ ?_⟩
  have hpt : ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
      (expectedScaleC F x - scaleLeadM μ F x) ^ 2 ≤
        2 * ((scaleSecondCB μ F x) ^ 2 +
          (expectedScaleC F x - scaleLeadM μ F x - scaleSecondCB μ F x) ^ 2) := fun x ↦ by
    have heq : expectedScaleC F x - scaleLeadM μ F x =
        scaleSecondCB μ F x +
          (expectedScaleC F x - scaleLeadM μ F x - scaleSecondCB μ F x) := by ring
    rw [heq]
    nlinarith [sq_nonneg (scaleSecondCB μ F x -
      (expectedScaleC F x - scaleLeadM μ F x - scaleSecondCB μ F x))]
  have hcont : Continuous (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      (expectedScaleC F x - scaleLeadM μ F x) ^ 2) :=
    ((continuous_expectedScaleC hn hF_cont hpos).sub (continuous_scaleLeadM μ F)).pow 2
  have hint_dom := (scaleBias_integrable_add_fn (hC1 n hn).1 (hC2 n hn).1).const_mul 2
  have hint_lhs : Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      (expectedScaleC F x - scaleLeadM μ F x) ^ 2) (sampleLaw μ n) := by
    refine hint_dom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt x
  refine ⟨hint_lhs, (integral_mono hint_lhs hint_dom hpt).trans ?_⟩
  rw [integral_const_mul, integral_add (hC1 n hn).1 (hC2 n hn).1]
  have h2 := (hC2 n hn).2.trans (div_pow_le_div_pow hC2_0 hn (by omega : 3 ≤ 4))
  exact (mul_le_mul_of_nonneg_left (add_le_add (hC1 n hn).2 h2) zero_le_two).trans_eq (by ring)

end Papers.arxiv_2208_07996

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

public import Papers.arxiv_2208_07996.ScalingBiasRem

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Scaling Bias Leading Asymptotic Estimates

Second-moment asymptotic expansion for the conditional expected bootstrap scaling shift $\bar{c}$,
the $O(n^{-3})$ cross-fluctuation bound $\mathbb{E}[\bar{c}\,\delta_2]$ when $K \ge C_K n$, and
the plug-in Taylor $L^2$ bounds supporting the plug-in bias-coupling expansion, under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2208_07996.est_expectedScaleC_sq_exact`,
  `Papers.arxiv_2208_07996.est_expectedScaleC_sq`:
  two-sided $O(n^{-5/2})$ expansion and upper bound for $\mathbb{E}[\bar{c}^2]$.
- `Papers.arxiv_2208_07996.est_expectedScaleC_scaleDelta2`:
  $O(n^{-3})$ cross-moment bound $|\mathbb{E}[\bar{c}\,\delta_2]| \le C n^{-3}$ for $K \ge C_K n$.
- `Papers.arxiv_2208_07996.sampleAvg_Fdiff_taylor_bounds`:
  second-moment integrability and $O(n^{-1})$, $O(n^{-2})$, $O(n^{-3})$ Taylor bounds for
  $F(\bar{\mathbf{x}}) - F(\mathbf{x}^*)$.

## Source correspondence

Source: `main.tex` (`arXiv:2208.07996v2`).

- `\label{eqn:est_cbar2}` (§7.2.5): `est_expectedScaleC_sq_exact`, `est_expectedScaleC_sq`.
- `\label{eqn:est_cbar_delta2}` (§7.2.6): `est_expectedScaleC_scaleDelta2`.
- `\label{eqn:est_cbar_Fdiff}` (§7.2.7): `sampleAvg_Fdiff_taylor_bounds`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix InnerProductSpace

namespace Papers.arxiv_2208_07996

/-! ### Section 1: Leading Scaling Bias, Cross-Moment, and Plug-In Taylor Bounds -/

/-- Exact two-sided $O(n^{-5/2})$ asymptotic expansion of $\mathbb{E}[\bar{c}^2]$ under
`HasBoundedFourthDeriv`, `HasFiniteMomentsAllOrders`, and `HasPositiveLowerBound`:
$\mathbb{E}[\bar{c}^2] = \frac{(\sigma_2 + 2 \sigma_1 / F(\mathbf{x}^*))^2}{4 n^2} +
O(n^{-5/2})$. -/
theorem est_expectedScaleC_sq_exact {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : HasBoundedFourthDeriv F)
    (hμ : HasFiniteMomentsAllOrders μ) (hpos : HasPositiveLowerBound F) :
    ∃ C ≥ (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      |∫ x, (expectedScaleC F x) ^ 2 ∂sampleLaw μ n -
        (sigma2 F μ + 2 * sigma1 F μ / F (xStar μ)) ^ 2 / (4 * (n : ℝ) ^ 2)| ≤
        C / (n : ℝ) ^ ((5 : ℝ) / 2) := by
  have hF_cont : Continuous F := ((hasBoundedFourthDeriv_iff F).mp hF).1.continuous
  let Astar := scalingMatrixA F (xStar μ)
  let T : ℝ := sigma2 F μ + 2 * sigma1 F μ / F (xStar μ)
  obtain ⟨CM, hCM0, hCM⟩ := empirical_quadForm_sum_sq_approx μ hμ.hasFiniteMomentsUpTo8 Astar
    (scalingMatrixA_symm hF (xStar μ))
  obtain ⟨CR, hCR0, hCR⟩ := scaleTotRem_sq_integral_le μ hF hμ hpos
  let Mbound : ℝ := T ^ 2 / 4 + CM / 4
  have hMbound0 : 0 ≤ Mbound := by dsimp [Mbound]; positivity
  refine ⟨CM / 4 + 2 * Real.sqrt Mbound * Real.sqrt CR + CR, by positivity, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hint_M2 : Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      (scaleLeadM μ F x) ^ 2) (sampleLaw μ n) := by
    have hpt : (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ (scaleLeadM μ F x) ^ 2) =
        fun x ↦ (4 * (n : ℝ) ^ 4)⁻¹ * (∑ i : Fin n, quadForm Astar (x i - sampleAvg x)) ^ 2 := by
      funext x; rw [scaleLeadM_apply]; dsimp [Astar]; ring
    rw [hpt]
    exact (integrable_empirical_quadForm_sum_sq μ hμ.hasFiniteMomentsUpTo8 Astar).const_mul _
  have hint_R2 := (hCR n hn).1
  have hint_MR : Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      2 * (scaleLeadM μ F x * (expectedScaleC F x - scaleLeadM μ F x))) (sampleLaw μ n) :=
    (integrable_mul_of_integrable_sq (continuous_scaleLeadM μ F).aestronglyMeasurable
      ((continuous_expectedScaleC hn hF_cont hpos).sub
        (continuous_scaleLeadM μ F)).aestronglyMeasurable hint_M2 hint_R2).const_mul 2
  have hsplit_eq : (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ (expectedScaleC F x) ^ 2) =
      fun x ↦ ((scaleLeadM μ F x) ^ 2 +
        2 * (scaleLeadM μ F x * (expectedScaleC F x - scaleLeadM μ F x))) +
        (expectedScaleC F x - scaleLeadM μ F x) ^ 2 := by funext x; ring
  have hM2_approx : |∫ x, (scaleLeadM μ F x) ^ 2 ∂sampleLaw μ n - T ^ 2 / (4 * (n : ℝ) ^ 2)| ≤
      (CM / 4) / (n : ℝ) ^ 3 := by
    have hpt : (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ (scaleLeadM μ F x) ^ 2) =
        fun x ↦ (4 : ℝ)⁻¹ * (((n : ℝ) ^ 4)⁻¹ *
          (∑ i : Fin n, quadForm Astar (x i - sampleAvg x)) ^ 2) := by
      funext x; rw [scaleLeadM_apply]; dsimp [Astar]; ring
    rw [hpt, integral_const_mul, integral_const_mul]
    have hsub : (4 : ℝ)⁻¹ * (((n : ℝ) ^ 4)⁻¹ *
        ∫ x, (∑ i : Fin n, quadForm Astar (x i - sampleAvg x)) ^ 2 ∂sampleLaw μ n) -
        T ^ 2 / (4 * (n : ℝ) ^ 2) = (4 : ℝ)⁻¹ * (((n : ℝ) ^ 4)⁻¹ *
          ∫ x, (∑ i : Fin n, quadForm Astar (x i - sampleAvg x)) ^ 2 ∂sampleLaw μ n -
          (Matrix.trace (moment2Matrix μ * Astar)) ^ 2 / (n : ℝ) ^ 2) := by
      rw [trace_moment2Matrix_scalingMatrixA F μ]; ring
    rw [hsub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (4 : ℝ)⁻¹)]
    exact (mul_le_mul_of_nonneg_left (hCM n hn) (by norm_num)).trans_eq (by ring)
  have hM2_le : ∫ x, (scaleLeadM μ F x) ^ 2 ∂sampleLaw μ n ≤ Mbound / (n : ℝ) ^ 2 := by
    have h1 := (abs_le.mp hM2_approx).2
    have h2 := div_pow_le_div_pow (by positivity : 0 ≤ CM / 4) hn (by omega : 2 ≤ 3)
    linarith [show T ^ 2 / (4 * (n : ℝ) ^ 2) + CM / 4 / (n : ℝ) ^ 2 = Mbound / (n : ℝ) ^ 2 by
      dsimp [Mbound]; ring]
  have hcs := abs_integral_mul_le_sqrt (continuous_scaleLeadM μ F).aestronglyMeasurable
    ((continuous_expectedScaleC hn hF_cont hpos).sub
      (continuous_scaleLeadM μ F)).aestronglyMeasurable hint_M2 hint_R2
  have hsM : Real.sqrt (∫ x, (scaleLeadM μ F x) ^ 2 ∂sampleLaw μ n) ≤
      Real.sqrt Mbound / (n : ℝ) := by
    have h := Real.sqrt_le_sqrt hM2_le
    rwa [Real.sqrt_div hMbound0, Real.sqrt_sq hn_pos.le] at h
  have hsR : Real.sqrt (∫ x, (expectedScaleC F x - scaleLeadM μ F x) ^ 2 ∂sampleLaw μ n) ≤
      Real.sqrt CR / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
    have h := Real.sqrt_le_sqrt (hCR n hn).2
    rwa [Real.sqrt_div hCR0, sqrt_cube hn_pos.le] at h
  have hcross_le : |2 * ∫ x, scaleLeadM μ F x *
      (expectedScaleC F x - scaleLeadM μ F x) ∂sampleLaw μ n| ≤
      (2 * Real.sqrt Mbound * Real.sqrt CR) / (n : ℝ) ^ ((5 : ℝ) / 2) := by
    rw [abs_mul, abs_of_pos zero_lt_two]
    calc 2 * |∫ x, scaleLeadM μ F x * (expectedScaleC F x - scaleLeadM μ F x) ∂sampleLaw μ n|
        ≤ 2 * ((Real.sqrt Mbound / (n : ℝ)) * (Real.sqrt CR / ((n : ℝ) * Real.sqrt (n : ℝ)))) :=
          mul_le_mul_of_nonneg_left
            (hcs.trans (mul_le_mul hsM hsR (Real.sqrt_nonneg _) (by positivity))) zero_le_two
      _ = (2 * Real.sqrt Mbound * Real.sqrt CR) / ((n : ℝ) ^ 2 * Real.sqrt (n : ℝ)) := by ring
      _ = (2 * Real.sqrt Mbound * Real.sqrt CR) / (n : ℝ) ^ ((5 : ℝ) / 2) := by
          rw [rpow_five_halves hn_pos]
  have hM2_52 := hM2_approx.trans
    (div_pow_le_div_rpow (by positivity) hn (by norm_num : (5 : ℝ) / 2 ≤ 3))
  have hR2_52 := (hCR n hn).2.trans (div_pow_le_div_rpow hCR0 hn (by norm_num : (5 : ℝ) / 2 ≤ 3))
  have hR2_nn : 0 ≤ ∫ x, (expectedScaleC F x - scaleLeadM μ F x) ^ 2 ∂sampleLaw μ n :=
    integral_nonneg fun _ ↦ sq_nonneg _
  rw [hsplit_eq, integral_add (scaleBias_integrable_add_fn hint_M2 hint_MR) hint_R2,
    integral_add hint_M2 hint_MR, integral_const_mul]
  have hdiff : ((∫ x, (scaleLeadM μ F x) ^ 2 ∂sampleLaw μ n +
        2 * ∫ x, scaleLeadM μ F x * (expectedScaleC F x - scaleLeadM μ F x) ∂sampleLaw μ n) +
        ∫ x, (expectedScaleC F x - scaleLeadM μ F x) ^ 2 ∂sampleLaw μ n) -
        T ^ 2 / (4 * (n : ℝ) ^ 2) =
      (∫ x, (scaleLeadM μ F x) ^ 2 ∂sampleLaw μ n - T ^ 2 / (4 * (n : ℝ) ^ 2)) +
        (2 * ∫ x, scaleLeadM μ F x * (expectedScaleC F x - scaleLeadM μ F x) ∂sampleLaw μ n +
          ∫ x, (expectedScaleC F x - scaleLeadM μ F x) ^ 2 ∂sampleLaw μ n) := by ring
  rw [hdiff]
  have htri1 := abs_add_le
    (∫ x, (scaleLeadM μ F x) ^ 2 ∂sampleLaw μ n - T ^ 2 / (4 * (n : ℝ) ^ 2))
    (2 * ∫ x, scaleLeadM μ F x * (expectedScaleC F x - scaleLeadM μ F x) ∂sampleLaw μ n +
      ∫ x, (expectedScaleC F x - scaleLeadM μ F x) ^ 2 ∂sampleLaw μ n)
  have htri2 := abs_add_le
    (2 * ∫ x, scaleLeadM μ F x * (expectedScaleC F x - scaleLeadM μ F x) ∂sampleLaw μ n)
    (∫ x, (expectedScaleC F x - scaleLeadM μ F x) ^ 2 ∂sampleLaw μ n)
  rw [abs_of_nonneg hR2_nn] at htri2
  linarith [show (CM / 4) / (n : ℝ) ^ ((5 : ℝ) / 2) +
    (2 * Real.sqrt Mbound * Real.sqrt CR) / (n : ℝ) ^ ((5 : ℝ) / 2) +
    CR / (n : ℝ) ^ ((5 : ℝ) / 2) =
    (CM / 4 + 2 * Real.sqrt Mbound * Real.sqrt CR + CR) / (n : ℝ) ^ ((5 : ℝ) / 2) by ring]

/-- Upper bound $\mathbb{E}[\bar{c}^2] \le
\frac{(\sigma_2 + 2 \sigma_1 / F(\mathbf{x}^*))^2}{4 n^2} + C n^{-5/2}$ under
`HasBoundedFourthDeriv`, `HasFiniteMomentsAllOrders`, and `HasPositiveLowerBound`. -/
theorem est_expectedScaleC_sq {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : HasBoundedFourthDeriv F)
    (hμ : HasFiniteMomentsAllOrders μ) (hpos : HasPositiveLowerBound F) :
    ∃ C ≥ (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      ∫ x, (expectedScaleC F x) ^ 2 ∂sampleLaw μ n ≤
        (sigma2 F μ + 2 * sigma1 F μ / F (xStar μ)) ^ 2 / (4 * (n : ℝ) ^ 2) +
          C / (n : ℝ) ^ ((5 : ℝ) / 2) := by
  obtain ⟨C, hC0, hC⟩ := est_expectedScaleC_sq_exact μ hF hμ hpos
  exact ⟨C, hC0, fun n hn ↦ by linarith [(abs_le.mp (hC n hn)).2]⟩

/-- Cross-moment bound $|\mathbb{E}[\bar{c}\,\delta_2]| \le C / n^3$ when $K \ge C_K n$ under
`HasBoundedFourthDeriv`, `HasFiniteMomentsAllOrders`, and `HasPositiveLowerBound`. -/
theorem est_expectedScaleC_scaleDelta2 {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {C_K : ℝ} (hCK : 0 < C_K)
    (hF : HasBoundedFourthDeriv F) (hμ : HasFiniteMomentsAllOrders μ)
    (hpos : HasPositiveLowerBound F) :
    ∃ C ≥ (0 : ℝ), ∀ n K : ℕ, 1 ≤ n → C_K * (n : ℝ) ≤ (K : ℝ) →
      |jointExpect μ
          (fun x (k : Fin K → Fin n → Fin n) ↦ expectedScaleC F x * scaleDelta2 F x k)| ≤
        C / (n : ℝ) ^ 3 := by
  have hF_cont : Continuous F := ((hasBoundedFourthDeriv_iff F).mp hF).1.continuous
  obtain ⟨C1, hC1_0, hC1⟩ := est_expectedScaleC_sq μ hF hμ hpos
  obtain ⟨C2, hC2_0, hC2⟩ := est_scaleDelta2_sq μ hCK hF hμ hpos
  let Tc : ℝ := (sigma2 F μ + 2 * sigma1 F μ / F (xStar μ)) ^ 2 / 4 + C1
  have hTc0 : 0 ≤ Tc := by dsimp [Tc]; positivity
  refine ⟨Real.sqrt Tc * Real.sqrt C2, by positivity, fun n K hn hKn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hK : 1 ≤ K := Nat.succ_le_of_lt (Nat.cast_pos.mp (lt_of_lt_of_le (mul_pos hCK hn_pos) hKn))
  let U : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ := expectedScaleC F
  let V : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun x ↦ bootstrapMultiExpect (fun k : Fin K → Fin n → Fin n ↦ scaleDelta2 F x k)
  have hU_cont : Continuous U := continuous_expectedScaleC hn hF_cont hpos
  have hV_cont : Continuous V :=
    continuous_bootstrapMultiExpect fun k ↦ continuous_scaleDelta2 hn hK hF_cont hpos k
  have hU2_int := integrable_expectedScaleC_sq hn hF hμ hpos
  have hd2_sq_int := integrable_bootstrapMultiExpect_scaleDelta2_sq hn hK hF hμ hpos
  have hV2_int : Integrable (fun x ↦ (V x) ^ 2) (sampleLaw μ n) := by
    refine hd2_sq_int.mono' (hV_cont.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact sq_bootstrapMultiExpect_le _
  have hjoint_eq : jointExpect μ
      (fun x (k : Fin K → Fin n → Fin n) ↦ expectedScaleC F x * scaleDelta2 F x k) =
      ∫ x, U x * V x ∂sampleLaw μ n := by
    rw [jointExpect_def]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦
      bootstrapMultiExpect_const_mul (expectedScaleC F x) _)
  have hU2_le : ∫ x, (U x) ^ 2 ∂sampleLaw μ n ≤ Tc / (n : ℝ) ^ 2 := by
    have hpow : (n : ℝ) ^ (2 : ℝ) ≤ (n : ℝ) ^ ((5 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    have hdiv : C1 / (n : ℝ) ^ ((5 : ℝ) / 2) ≤ C1 / (n : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast (n : ℝ) 2]
      exact div_le_div_of_nonneg_left hC1_0 (Real.rpow_pos_of_pos hn_pos 2) hpow
    linarith [hC1 n hn, show (sigma2 F μ + 2 * sigma1 F μ / F (xStar μ)) ^ 2 / (4 * (n : ℝ) ^ 2) +
      C1 / (n : ℝ) ^ 2 = Tc / (n : ℝ) ^ 2 by dsimp [Tc]; ring]
  have hV2_le : ∫ x, (V x) ^ 2 ∂sampleLaw μ n ≤ C2 / (n : ℝ) ^ 4 :=
    (integral_mono hV2_int hd2_sq_int fun x ↦ sq_bootstrapMultiExpect_le _).trans
      (by simpa only [← jointExpect_def] using hC2 n K hn hKn)
  have hcs := abs_integral_mul_le_sqrt hU_cont.aestronglyMeasurable hV_cont.aestronglyMeasurable
    hU2_int hV2_int
  have hs1 : Real.sqrt (∫ x, (U x) ^ 2 ∂sampleLaw μ n) ≤ Real.sqrt Tc / (n : ℝ) := by
    have h := Real.sqrt_le_sqrt hU2_le
    rwa [Real.sqrt_div hTc0, Real.sqrt_sq hn_pos.le] at h
  have hs2 : Real.sqrt (∫ x, (V x) ^ 2 ∂sampleLaw μ n) ≤ Real.sqrt C2 / (n : ℝ) ^ 2 := by
    have h := Real.sqrt_le_sqrt hV2_le
    rwa [Real.sqrt_div hC2_0, show (n : ℝ) ^ 4 = ((n : ℝ) ^ 2) ^ 2 by ring,
      Real.sqrt_sq (sq_nonneg _)] at h
  rw [hjoint_eq]
  exact (hcs.trans (mul_le_mul hs1 hs2 (Real.sqrt_nonneg _) (by positivity))).trans_eq (by ring)

/-- Second-moment integrability and $O(n^{-1})$, $O(n^{-2})$, and $O(n^{-3})$ bounds for the
linear, quadratic, and cubic-plus-higher-order Taylor terms of
$F(\bar{\mathbf{x}}) - F(\mathbf{x}^*)$ under `HasBoundedFourthDeriv` and
`HasFiniteMomentsAllOrders`. -/
lemma sampleAvg_Fdiff_taylor_bounds {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : HasBoundedFourthDeriv F)
    (hμ : HasFiniteMomentsAllOrders μ) :
    ∃ C_L C_Q C_RF : ℝ, 0 ≤ C_L ∧ 0 ≤ C_Q ∧ 0 ≤ C_RF ∧ ∀ n : ℕ, 1 ≤ n →
      let LF : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ :=
        fun x ↦ ⟪gradVec F (xStar μ), sampleAvg x - xStar μ⟫_ℝ
      let QF : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ :=
        fun x ↦ (1 / 2 : ℝ) * quadForm (hessianMatrix F (xStar μ)) (sampleAvg x - xStar μ)
      let RF : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ :=
        fun x ↦ (F (sampleAvg x) - F (xStar μ)) - (LF x + QF x)
      Integrable (fun x ↦ (LF x) ^ 2) (sampleLaw μ n) ∧
      Integrable (fun x ↦ (QF x) ^ 2) (sampleLaw μ n) ∧
      Integrable (fun x ↦ (RF x) ^ 2) (sampleLaw μ n) ∧
      ∫ x, (LF x) ^ 2 ∂sampleLaw μ n ≤ C_L / (n : ℝ) ∧
      ∫ x, (QF x) ^ 2 ∂sampleLaw μ n ≤ C_Q / (n : ℝ) ^ 2 ∧
      ∫ x, (RF x) ^ 2 ∂sampleLaw μ n ≤ C_RF / (n : ℝ) ^ 3 := by
  have hF_cont : Continuous F := ((hasBoundedFourthDeriv_iff F).mp hF).1.continuous
  obtain ⟨C_T, hCT0, hCT⟩ := taylor_F_bound hF
  obtain ⟨M2, hM2_0, hM2⟩ := integral_sampleAvg_sub_xStar_even_le (k := 1) μ hμ
  obtain ⟨M4, hM4_0, hM4⟩ := integral_sampleAvg_sub_xStar_even_le (k := 2) μ hμ
  obtain ⟨M6, hM6_0, hM6⟩ := integral_sampleAvg_sub_xStar_even_le (k := 3) μ hμ
  obtain ⟨M8, hM8_0, hM8⟩ := integral_sampleAvg_sub_xStar_even_le (k := 4) μ hμ
  let C_T3 : ℝ := ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, |thirdDerivTensor F (xStar μ) a b c|
  let C_H : ℝ := ∑ a : Fin d, ∑ b : Fin d, |hessianMatrix F (xStar μ) a b|
  have hCT3_0 : 0 ≤ C_T3 := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hCH_0 : 0 ≤ C_H := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨‖gradVec F (xStar μ)‖ ^ 2 * M2, (1 / 4 : ℝ) * C_H ^ 2 * M4,
    2 * (C_T3 / 6) ^ 2 * M6 + 2 * C_T ^ 2 * M8, by positivity, by positivity, by positivity,
    fun n hn ↦ ?_⟩
  intro LF QF RF
  have hLF_cont : Continuous LF :=
    continuous_const.inner (continuous_sampleAvg.sub continuous_const)
  have hQF_cont : Continuous QF := continuous_const.mul
    ((continuous_quadForm (hessianMatrix F (xStar μ))).comp
      (continuous_sampleAvg.sub continuous_const))
  have hRF_cont : Continuous RF :=
    ((hF_cont.comp continuous_sampleAvg).sub continuous_const).sub (hLF_cont.add hQF_cont)
  have hLF2_pt : ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
      (LF x) ^ 2 ≤ ‖gradVec F (xStar μ)‖ ^ 2 * ‖sampleAvg x - xStar μ‖ ^ 2 := fun x ↦ by
    have h1 := pow_le_pow_left₀ (abs_nonneg _)
      (abs_real_inner_le_norm (gradVec F (xStar μ)) (sampleAvg x - xStar μ)) 2
    rwa [sq_abs, mul_pow] at h1
  have hQF2_pt : ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
      (QF x) ^ 2 ≤ (1 / 4 : ℝ) * C_H ^ 2 * ‖sampleAvg x - xStar μ‖ ^ 4 := fun x ↦ by
    have h1 := pow_le_pow_left₀ (abs_nonneg _)
      (abs_quadForm_le_sum_abs_mul_norm_sq (hessianMatrix F (xStar μ)) (sampleAvg x - xStar μ)) 2
    rw [sq_abs, mul_pow] at h1
    change ((1 / 2 : ℝ) * quadForm (hessianMatrix F (xStar μ)) (sampleAvg x - xStar μ)) ^ 2 ≤ _
    nlinarith [sq_nonneg ‖sampleAvg x - xStar μ‖]
  have hRF2_pt : ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
      (RF x) ^ 2 ≤ 2 * (C_T3 / 6) ^ 2 * ‖sampleAvg x - xStar μ‖ ^ 6 +
        2 * C_T ^ 2 * ‖sampleAvg x - xStar μ‖ ^ 8 := fun x ↦ by
    have h1 : |F (sampleAvg x) - (F (xStar μ) + LF x + QF x +
        (1 / 6 : ℝ) * thirdForm (thirdDerivTensor F (xStar μ)) (sampleAvg x - xStar μ)
          (sampleAvg x - xStar μ) (sampleAvg x - xStar μ))| ≤
        C_T * ‖sampleAvg x - xStar μ‖ ^ 4 := hCT (xStar μ) (sampleAvg x)
    have h3 := abs_thirdForm_le_sum_abs_mul_norm (thirdDerivTensor F (xStar μ))
      (sampleAvg x - xStar μ) (sampleAvg x - xStar μ) (sampleAvg x - xStar μ)
    have h3' : |(1 / 6 : ℝ) * thirdForm (thirdDerivTensor F (xStar μ)) (sampleAvg x - xStar μ)
        (sampleAvg x - xStar μ) (sampleAvg x - xStar μ)| ≤
        (C_T3 / 6) * ‖sampleAvg x - xStar μ‖ ^ 3 := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6)]
      exact (mul_le_mul_of_nonneg_left h3 (by norm_num)).trans_eq (by dsimp [C_T3]; ring)
    have hid : RF x = (F (sampleAvg x) - (F (xStar μ) + LF x + QF x +
        (1 / 6 : ℝ) * thirdForm (thirdDerivTensor F (xStar μ)) (sampleAvg x - xStar μ)
          (sampleAvg x - xStar μ) (sampleAvg x - xStar μ))) +
        (1 / 6 : ℝ) * thirdForm (thirdDerivTensor F (xStar μ)) (sampleAvg x - xStar μ)
          (sampleAvg x - xStar μ) (sampleAvg x - xStar μ) := by dsimp [RF, LF, QF]; ring
    have hRF_abs : |RF x| ≤ (C_T3 / 6) * ‖sampleAvg x - xStar μ‖ ^ 3 +
        C_T * ‖sampleAvg x - xStar μ‖ ^ 4 := by
      rw [hid]; exact ((abs_add_le _ _).trans (add_le_add h1 h3')).trans_eq (add_comm _ _)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hRF_abs 2
    rw [sq_abs] at hsq
    nlinarith [sq_nonneg ((C_T3 / 6) * ‖sampleAvg x - xStar μ‖ ^ 3 -
      C_T * ‖sampleAvg x - xStar μ‖ ^ 4)]
  have hi2 :=
    (integrable_sampleAvg_sub_xStar_pow (n := n) hμ 2).const_mul (‖gradVec F (xStar μ)‖ ^ 2)
  have hi4 := (integrable_sampleAvg_sub_xStar_pow (n := n) hμ 4).const_mul ((1 / 4 : ℝ) * C_H ^ 2)
  have hi6 := (integrable_sampleAvg_sub_xStar_pow (n := n) hμ 6).const_mul (2 * (C_T3 / 6) ^ 2)
  have hi8 := (integrable_sampleAvg_sub_xStar_pow (n := n) hμ 8).const_mul (2 * C_T ^ 2)
  have hi68 := scaleBias_integrable_add_fn hi6 hi8
  have hLF2_int : Integrable (fun x ↦ (LF x) ^ 2) (sampleLaw μ n) :=
    hi2.mono' (hLF_cont.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hLF2_pt x)
  have hQF2_int : Integrable (fun x ↦ (QF x) ^ 2) (sampleLaw μ n) :=
    hi4.mono' (hQF_cont.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hQF2_pt x)
  have hRF2_int : Integrable (fun x ↦ (RF x) ^ 2) (sampleLaw μ n) :=
    hi68.mono' (hRF_cont.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hRF2_pt x)
  refine ⟨hLF2_int, hQF2_int, hRF2_int, ?_, ?_, ?_⟩
  · have hmono := integral_mono hLF2_int hi2 hLF2_pt
    rw [integral_const_mul] at hmono
    have hm := hM2 n hn; rw [mul_one, pow_one] at hm
    exact hmono.trans ((mul_le_mul_of_nonneg_left hm (sq_nonneg _)).trans_eq (by ring))
  · have hmono := integral_mono hQF2_int hi4 hQF2_pt
    rw [integral_const_mul] at hmono
    have hm := hM4 n hn; rw [show 2 * 2 = 4 by rfl] at hm
    exact hmono.trans ((mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq (by ring))
  · have hmono := integral_mono hRF2_int hi68 hRF2_pt
    rw [integral_add hi6 hi8, integral_const_mul, integral_const_mul] at hmono
    have hm6 := hM6 n hn; rw [show 2 * 3 = 6 by rfl] at hm6
    have hm8 := (hM8 n hn).trans (div_pow_le_div_pow hM8_0 hn (by omega : 3 ≤ 4))
    rw [show 2 * 4 = 8 by rfl] at hm8
    linarith [mul_le_mul_of_nonneg_left hm6 (by positivity : 0 ≤ 2 * (C_T3 / 6) ^ 2),
      mul_le_mul_of_nonneg_left hm8 (by positivity : 0 ≤ 2 * C_T ^ 2),
      show 2 * (C_T3 / 6) ^ 2 * (M6 / (n : ℝ) ^ 3) + 2 * C_T ^ 2 * (M8 / (n : ℝ) ^ 3) =
        (2 * (C_T3 / 6) ^ 2 * M6 + 2 * C_T ^ 2 * M8) / (n : ℝ) ^ 3 by ring]

end Papers.arxiv_2208_07996

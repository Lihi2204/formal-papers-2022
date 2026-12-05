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

public import Papers.arxiv_2208_07996.ScalingFluctuationsMSE

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Scaling Fluctuation Higher-Order and Plug-In Cross Moment Bounds

This module re-exports `ScalingFluctuationsMSE` (and `ScalingFluctuationsDefs`) and formalizes the
asymptotic moment bounds for $\mathbb{E}[\delta_2^2]$,
$\mathbb{E}[\delta_2 (F(\bar{\mathbf{x}}) - F(\mathbf{x}^*))]$, and
$\mathbb{E}[\delta_1 \delta_2]$ when $K \ge C_K n$ under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2208_07996.est_scaleDelta2_sq`,
  `Papers.arxiv_2208_07996.est_scaleDelta2_Fdiff`,
  `Papers.arxiv_2208_07996.est_scaleDelta1_scaleDelta2`:
  asymptotic moment bounds $\mathbb{E}[\delta_2^2] = O(n^{-4})$,
  $\mathbb{E}[\delta_2(F(\bar{\mathbf{x}}) - F(\mathbf{x}^*))] = O(n^{-5/2})$, and
  $\mathbb{E}[\delta_1 \delta_2] = O(n^{-3})$ when $K \ge C_K n$.

## Source correspondence

Source: `main.tex` (`arXiv:2208.07996v2`).

- `\label{eqn:est_delta2_2}` (§7.2.1): `est_scaleDelta2_sq`.
- `\label{eqn:est_delta1_delta2}` (§7.2.2): `est_scaleDelta1_scaleDelta2`.
- `\label{eqn:delta2_F}` (§7.2.3): `est_scaleDelta2_Fdiff`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix InnerProductSpace

namespace Papers.arxiv_2208_07996

/-! ### Section 3: Fourth-Order Fluctuation and Plug-In Cross Moment Bounds -/

/-- Fourth-order upper bound $\mathbb{E}[\delta_2^2] \le C / n^4$ when $K \ge C_K n$ under
`HasBoundedFourthDeriv`, `HasFiniteMomentsAllOrders`, and `HasPositiveLowerBound`. -/
theorem est_scaleDelta2_sq {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] {F : EuclideanSpace ℝ (Fin d) → ℝ} {C_K : ℝ} (hCK : 0 < C_K)
    (hF : HasBoundedFourthDeriv F) (hμ : HasFiniteMomentsAllOrders μ)
    (hpos : HasPositiveLowerBound F) :
    ∃ C ≥ (0 : ℝ), ∀ (n K : ℕ), 1 ≤ n → C_K * (n : ℝ) ≤ (K : ℝ) →
      jointExpect μ (fun x (k : Fin K → Fin n → Fin n) ↦ (scaleDelta2 F x k) ^ 2) ≤
        C / (n : ℝ) ^ 4 := by
  have hF_cont : Continuous F := ((hasBoundedFourthDeriv_iff F).mp hF).1.continuous
  rcases (hasPositiveLowerBound_iff F).mp hpos with ⟨B, hB, hFB⟩
  obtain ⟨M₁₆, hM16_0, hM16⟩ := sample_and_bootstrap_F_moments_bound (l := 16) (by omega) μ hF hμ
  obtain ⟨M₈, hM8_0, hM8⟩ := sample_and_bootstrap_F_moments_bound (l := 8) (by omega) μ hF hμ
  obtain ⟨C_s, hCs_0, hCs⟩ := bootstrap_s1_s2_moments_bound (l := 8) (by omega) μ hF hμ
  let C_G : ℝ := 3 * M₁₆ + M₈
  let C : ℝ := (2 / B ^ 12) * Real.sqrt C_G * (2 * Real.sqrt C_s) / C_K ^ 2
  refine ⟨C, by dsimp [C, C_G]; positivity, fun n K hn hKn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK_pos : (0 : ℝ) < (K : ℝ) := lt_of_lt_of_le (mul_pos hCK hn_pos) hKn
  have hK : 1 ≤ K := Nat.succ_le_of_lt (Nat.cast_pos.mp hK_pos)
  have hG_sq_le : ∫ x, (scaleFactorG F x) ^ 2 ∂sampleLaw μ n ≤ C_G := by
    have hi1 := (integrable_F_sampleAvg_pow (n := n) hF hμ 16).const_mul 2
    have hi2 := integrable_bootstrapSingleExpect_F_pow (n := n) hF hμ 16
    have hi3 := integrable_bootstrapSingleExpect_F_pow (n := n) hF hμ 8
    have hmono := integral_mono (integrable_scaleFactorG_sq hn hF hμ)
      (scaleFluct_integrable_add_fn (scaleFluct_integrable_add_fn hi1 hi2) hi3)
      (scaleFactorG_sq_le hn F)
    rw [integral_add (scaleFluct_integrable_add_fn hi1 hi2) hi3, integral_add hi1 hi2,
      integral_const_mul] at hmono
    have hF16 : ∫ x, (F (sampleAvg x)) ^ 16 ∂sampleLaw μ n ≤ M₁₆ := by
      simpa only [abs_of_pos (hB.trans_le (hFB _))] using (hM16 n hn).1
    have hB16 : ∫ x, bootstrapSingleExpect
        (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 16) ∂sampleLaw μ n ≤ M₁₆ := by
      simpa only [abs_of_pos (hB.trans_le (hFB _))] using (hM16 n hn).2
    have hB8 : ∫ x, bootstrapSingleExpect
        (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 8) ∂sampleLaw μ n ≤ M₈ := by
      simpa only [abs_of_pos (hB.trans_le (hFB _))] using (hM8 n hn).2
    dsimp [C_G]; linarith
  let Ψ : (Fin n → EuclideanSpace ℝ (Fin d)) → (Fin K → Fin n → Fin n) → ℝ :=
    fun x k ↦ (scalingS1 F x k) ^ 4 + (scalingS2 F x k) ^ 4
  have hΨ_cont : ∀ k, Continuous (fun x ↦ Ψ x k) := fun k ↦
    ((continuous_scalingS1 hF_cont k).pow 4).add ((continuous_scalingS2 hF_cont k).pow 4)
  have hΨ2_int : Integrable (fun x ↦ bootstrapMultiExpect (fun k ↦ (Ψ x k) ^ 2))
      (sampleLaw μ n) := by
    refine ((scaleFluct_integrable_add_fn
      (integrable_bootstrapMultiExpect_scalingS1_pow (K := K) hF hμ 8)
      (integrable_bootstrapMultiExpect_scalingS2_pow (K := K) hF hμ 8)).const_mul 2).mono'
      (continuous_bootstrapMultiExpect fun k ↦ (hΨ_cont k).pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    have h0 : 0 ≤ bootstrapMultiExpect (fun k ↦ (Ψ x k) ^ 2) := by
      rw [bootstrapMultiExpect_def]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [Real.norm_of_nonneg h0, ← bootstrapMultiExpect_add, ← bootstrapMultiExpect_const_mul]
    exact bootstrapMultiExpect_mono fun k ↦ by
      dsimp [Ψ]; nlinarith [sq_nonneg ((scalingS1 F x k) ^ 4 - (scalingS2 F x k) ^ 4)]
  have hG2_multi : Integrable
      (fun x ↦ bootstrapMultiExpect (fun _ : Fin K → Fin n → Fin n ↦ (scaleFactorG F x) ^ 2))
      (sampleLaw μ n) := by
    simpa only [bootstrapMultiExpect_const] using integrable_scaleFactorG_sq hn hF hμ
  have hCS := jointExpect_abs_mul_le_sqrt μ (Φ := fun x _ ↦ scaleFactorG F x) (Ψ := Ψ)
    (fun _ ↦ continuous_scaleFactorG hF_cont) hΨ_cont hG2_multi hΨ2_int
  have hΨ2_le : jointExpect μ (fun x k ↦ (Ψ x k) ^ 2) ≤ 4 * C_s / ((K : ℝ) * (n : ℝ)) ^ 4 := by
    have hi_s1 :=
      (integrable_bootstrapMultiExpect_abs_scalingS1_pow (n := n) (K := K) hF hμ 8).const_mul 2
    have hi_s2 :=
      (integrable_bootstrapMultiExpect_abs_scalingS2_pow (n := n) (K := K) hF hμ 8).const_mul 2
    have h1 : jointExpect μ (fun x k ↦ (Ψ x k) ^ 2) ≤
        2 * jointExpect μ (fun x (k : Fin K → Fin n → Fin n) ↦ |scalingS1 F x k| ^ 8) +
          2 * jointExpect μ (fun x (k : Fin K → Fin n → Fin n) ↦ |scalingS2 F x k| ^ 8) := by
      rw [jointExpect_def, jointExpect_def, jointExpect_def, ← integral_const_mul,
        ← integral_const_mul, ← integral_add hi_s1 hi_s2]
      refine integral_mono hΨ2_int (scaleFluct_integrable_add_fn hi_s1 hi_s2) fun x ↦ ?_
      dsimp only
      rw [← bootstrapMultiExpect_const_mul, ← bootstrapMultiExpect_const_mul,
        ← bootstrapMultiExpect_add]
      refine bootstrapMultiExpect_mono fun k ↦ ?_
      have hs1 : |scalingS1 F x k| ^ 8 = (scalingS1 F x k) ^ 8 := by
        rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul, pow_mul, sq_abs]
      have hs2 : |scalingS2 F x k| ^ 8 = (scalingS2 F x k) ^ 8 := by
        rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul, pow_mul, sq_abs]
      rw [hs1, hs2]; dsimp [Ψ]
      nlinarith [sq_nonneg ((scalingS1 F x k) ^ 4 - (scalingS2 F x k) ^ 4)]
    have hrpow : ((K : ℝ) * (n : ℝ)) ^ (((8 : ℕ) : ℝ) / 2) = ((K : ℝ) * (n : ℝ)) ^ 4 := by norm_num
    have hs1_b := (hCs n K hn hK).1
    have hs2_b := (hCs n K hn hK).2
    rw [hrpow] at hs1_b hs2_b
    calc jointExpect μ (fun x k ↦ (Ψ x k) ^ 2)
        ≤ 2 * (C_s / ((K : ℝ) * (n : ℝ)) ^ 4) + 2 * (C_s / ((K : ℝ) * (n : ℝ)) ^ 4) :=
          h1.trans (add_le_add (mul_le_mul_of_nonneg_left hs1_b zero_le_two)
            (mul_le_mul_of_nonneg_left hs2_b zero_le_two))
      _ = 4 * C_s / ((K : ℝ) * (n : ℝ)) ^ 4 := by ring
  have hsqrt_Ψ : Real.sqrt (jointExpect μ (fun x k ↦ (Ψ x k) ^ 2)) ≤
      2 * Real.sqrt C_s / (C_K ^ 2 * (n : ℝ) ^ 4) := by
    have h1 := Real.sqrt_le_sqrt hΨ2_le
    have hsqrt_eq : Real.sqrt (4 * C_s / ((K : ℝ) * (n : ℝ)) ^ 4) =
        2 * Real.sqrt C_s / ((K : ℝ) * (n : ℝ)) ^ 2 := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two,
        show ((K : ℝ) * (n : ℝ)) ^ 4 = (((K : ℝ) * (n : ℝ)) ^ 2) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    have hCK_le : C_K ^ 2 * (n : ℝ) ^ 4 ≤ ((K : ℝ) * (n : ℝ)) ^ 2 := by
      calc C_K ^ 2 * (n : ℝ) ^ 4 = ((C_K * (n : ℝ)) * (n : ℝ)) ^ 2 := by ring
        _ ≤ ((K : ℝ) * (n : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hKn hn_pos.le) 2
    rw [hsqrt_eq] at h1
    exact h1.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hCK_le)
  have hsqrt_G :
      Real.sqrt (jointExpect μ (fun x (_ : Fin K → Fin n → Fin n) ↦ (scaleFactorG F x) ^ 2)) ≤
        Real.sqrt C_G := by
    rw [jointExpect_def]
    simpa only [bootstrapMultiExpect_const] using Real.sqrt_le_sqrt hG_sq_le
  have hRHS_int : Integrable
      (fun x ↦ bootstrapMultiExpect (fun k ↦ |scaleFactorG F x * Ψ x k|)) (sampleLaw μ n) := by
    simp_rw [abs_mul]
    exact integrable_bootstrapMultiExpect_mul_of_sq
      (fun _ ↦ (continuous_scaleFactorG hF_cont).abs) (fun k ↦ (hΨ_cont k).abs)
      (by simpa only [sq_abs] using hG2_multi) (by simpa only [sq_abs] using hΨ2_int)
  have hd2_le : jointExpect μ (fun x (k : Fin K → Fin n → Fin n) ↦ (scaleDelta2 F x k) ^ 2) ≤
      (2 / B ^ 12) * jointExpect μ (fun x k ↦ |scaleFactorG F x * Ψ x k|) := by
    rw [jointExpect_def, jointExpect_def, ← integral_const_mul]
    refine integral_mono (integrable_bootstrapMultiExpect_scaleDelta2_sq hn hK hF hμ hpos)
      (hRHS_int.const_mul _) fun x ↦ ?_
    dsimp only; rw [← bootstrapMultiExpect_const_mul]
    refine bootstrapMultiExpect_mono fun k ↦ ?_
    rw [abs_of_nonneg (mul_nonneg (scaleFactorG_nonneg F x) (by dsimp [Ψ]; positivity))]
    exact scaleDelta2_sq_le hn hK hB hFB x k
  calc jointExpect μ (fun x (k : Fin K → Fin n → Fin n) ↦ (scaleDelta2 F x k) ^ 2)
      ≤ (2 / B ^ 12) * (Real.sqrt C_G * (2 * Real.sqrt C_s / (C_K ^ 2 * (n : ℝ) ^ 4))) :=
        hd2_le.trans (mul_le_mul_of_nonneg_left
          (hCS.trans (mul_le_mul hsqrt_G hsqrt_Ψ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
          (by positivity))
    _ = C / (n : ℝ) ^ 4 := by dsimp [C]; ring

private lemma jointExpect_scaleDelta1_sq_le {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] {F : EuclideanSpace ℝ (Fin d) → ℝ} {C_K : ℝ} (hCK : 0 < C_K)
    (hF : HasBoundedFourthDeriv F) (hμ : HasFiniteMomentsAllOrders μ)
    (hpos : HasPositiveLowerBound F) :
    ∃ C ≥ (0 : ℝ), ∀ (n K : ℕ), 1 ≤ n → C_K * (n : ℝ) ≤ (K : ℝ) →
      jointExpect μ (fun x (k : Fin K → Fin n → Fin n) ↦ (scaleDelta1 F x k) ^ 2) ≤
        C / (n : ℝ) ^ 2 := by
  have hF_cont : Continuous F := ((hasBoundedFourthDeriv_iff F).mp hF).1.continuous
  rcases (hasPositiveLowerBound_iff F).mp hpos with ⟨B, hB, hFB⟩
  obtain ⟨M₁₆, hM16_0, hM16⟩ := sample_and_bootstrap_F_moments_bound (l := 16) (by omega) μ hF hμ
  obtain ⟨M₈, hM8_0, hM8⟩ := sample_and_bootstrap_F_moments_bound (l := 8) (by omega) μ hF hμ
  obtain ⟨C_s, hCs_0, hCs⟩ := bootstrap_s1_s2_moments_bound (l := 4) (by omega) μ hF hμ
  let C_G : ℝ := 3 * M₁₆ + M₈
  let C : ℝ := (2 / B ^ 8) * Real.sqrt C_G * (2 * Real.sqrt C_s) / C_K
  refine ⟨C, by dsimp [C, C_G]; positivity, fun n K hn hKn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK_pos : (0 : ℝ) < (K : ℝ) := lt_of_lt_of_le (mul_pos hCK hn_pos) hKn
  have hK : 1 ≤ K := Nat.succ_le_of_lt (Nat.cast_pos.mp hK_pos)
  have hG_sq_le : ∫ x, (scaleFactorG F x) ^ 2 ∂sampleLaw μ n ≤ C_G := by
    have hi1 := (integrable_F_sampleAvg_pow (n := n) hF hμ 16).const_mul 2
    have hi2 := integrable_bootstrapSingleExpect_F_pow (n := n) hF hμ 16
    have hi3 := integrable_bootstrapSingleExpect_F_pow (n := n) hF hμ 8
    have hmono := integral_mono (integrable_scaleFactorG_sq hn hF hμ)
      (scaleFluct_integrable_add_fn (scaleFluct_integrable_add_fn hi1 hi2) hi3)
      (scaleFactorG_sq_le hn F)
    rw [integral_add (scaleFluct_integrable_add_fn hi1 hi2) hi3, integral_add hi1 hi2,
      integral_const_mul] at hmono
    have hF16 : ∫ x, (F (sampleAvg x)) ^ 16 ∂sampleLaw μ n ≤ M₁₆ := by
      simpa only [abs_of_pos (hB.trans_le (hFB _))] using (hM16 n hn).1
    have hB16 : ∫ x, bootstrapSingleExpect
        (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 16) ∂sampleLaw μ n ≤ M₁₆ := by
      simpa only [abs_of_pos (hB.trans_le (hFB _))] using (hM16 n hn).2
    have hB8 : ∫ x, bootstrapSingleExpect
        (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 8) ∂sampleLaw μ n ≤ M₈ := by
      simpa only [abs_of_pos (hB.trans_le (hFB _))] using (hM8 n hn).2
    dsimp [C_G]; linarith
  let Ψ : (Fin n → EuclideanSpace ℝ (Fin d)) → (Fin K → Fin n → Fin n) → ℝ :=
    fun x k ↦ (scalingS1 F x k) ^ 2 + (scalingS2 F x k) ^ 2
  have hΨ_cont : ∀ k, Continuous (fun x ↦ Ψ x k) := fun k ↦
    ((continuous_scalingS1 hF_cont k).pow 2).add ((continuous_scalingS2 hF_cont k).pow 2)
  have hΨ2_int : Integrable (fun x ↦ bootstrapMultiExpect (fun k ↦ (Ψ x k) ^ 2))
      (sampleLaw μ n) := by
    refine ((scaleFluct_integrable_add_fn
      (integrable_bootstrapMultiExpect_scalingS1_pow (K := K) hF hμ 4)
      (integrable_bootstrapMultiExpect_scalingS2_pow (K := K) hF hμ 4)).const_mul 2).mono'
      (continuous_bootstrapMultiExpect fun k ↦ (hΨ_cont k).pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    have h0 : 0 ≤ bootstrapMultiExpect (fun k ↦ (Ψ x k) ^ 2) := by
      rw [bootstrapMultiExpect_def]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [Real.norm_of_nonneg h0, ← bootstrapMultiExpect_add, ← bootstrapMultiExpect_const_mul]
    exact bootstrapMultiExpect_mono fun k ↦ by
      dsimp [Ψ]; nlinarith [sq_nonneg ((scalingS1 F x k) ^ 2 - (scalingS2 F x k) ^ 2)]
  have hG2_multi : Integrable
      (fun x ↦ bootstrapMultiExpect (fun _ : Fin K → Fin n → Fin n ↦ (scaleFactorG F x) ^ 2))
      (sampleLaw μ n) := by
    simpa only [bootstrapMultiExpect_const] using integrable_scaleFactorG_sq hn hF hμ
  have hCS := jointExpect_abs_mul_le_sqrt μ (Φ := fun x _ ↦ scaleFactorG F x) (Ψ := Ψ)
    (fun _ ↦ continuous_scaleFactorG hF_cont) hΨ_cont hG2_multi hΨ2_int
  have hΨ2_le : jointExpect μ (fun x k ↦ (Ψ x k) ^ 2) ≤ 4 * C_s / ((K : ℝ) * (n : ℝ)) ^ 2 := by
    have hi_s1 :=
      (integrable_bootstrapMultiExpect_abs_scalingS1_pow (n := n) (K := K) hF hμ 4).const_mul 2
    have hi_s2 :=
      (integrable_bootstrapMultiExpect_abs_scalingS2_pow (n := n) (K := K) hF hμ 4).const_mul 2
    have h1 : jointExpect μ (fun x k ↦ (Ψ x k) ^ 2) ≤
        2 * jointExpect μ (fun x (k : Fin K → Fin n → Fin n) ↦ |scalingS1 F x k| ^ 4) +
          2 * jointExpect μ (fun x (k : Fin K → Fin n → Fin n) ↦ |scalingS2 F x k| ^ 4) := by
      rw [jointExpect_def, jointExpect_def, jointExpect_def, ← integral_const_mul,
        ← integral_const_mul, ← integral_add hi_s1 hi_s2]
      refine integral_mono hΨ2_int (scaleFluct_integrable_add_fn hi_s1 hi_s2) fun x ↦ ?_
      dsimp only
      rw [← bootstrapMultiExpect_const_mul, ← bootstrapMultiExpect_const_mul,
        ← bootstrapMultiExpect_add]
      refine bootstrapMultiExpect_mono fun k ↦ ?_
      have hs1 : |scalingS1 F x k| ^ 4 = (scalingS1 F x k) ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
      have hs2 : |scalingS2 F x k| ^ 4 = (scalingS2 F x k) ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
      rw [hs1, hs2]; dsimp [Ψ]
      nlinarith [sq_nonneg ((scalingS1 F x k) ^ 2 - (scalingS2 F x k) ^ 2)]
    have hrpow : ((K : ℝ) * (n : ℝ)) ^ (((4 : ℕ) : ℝ) / 2) = ((K : ℝ) * (n : ℝ)) ^ 2 := by norm_num
    have hs1_b := (hCs n K hn hK).1
    have hs2_b := (hCs n K hn hK).2
    rw [hrpow] at hs1_b hs2_b
    calc jointExpect μ (fun x k ↦ (Ψ x k) ^ 2)
        ≤ 2 * (C_s / ((K : ℝ) * (n : ℝ)) ^ 2) + 2 * (C_s / ((K : ℝ) * (n : ℝ)) ^ 2) :=
          h1.trans (add_le_add (mul_le_mul_of_nonneg_left hs1_b zero_le_two)
            (mul_le_mul_of_nonneg_left hs2_b zero_le_two))
      _ = 4 * C_s / ((K : ℝ) * (n : ℝ)) ^ 2 := by ring
  have hsqrt_Ψ : Real.sqrt (jointExpect μ (fun x k ↦ (Ψ x k) ^ 2)) ≤
      2 * Real.sqrt C_s / (C_K * (n : ℝ) ^ 2) := by
    have h1 := Real.sqrt_le_sqrt hΨ2_le
    have hsqrt_eq : Real.sqrt (4 * C_s / ((K : ℝ) * (n : ℝ)) ^ 2) =
        2 * Real.sqrt C_s / ((K : ℝ) * (n : ℝ)) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two,
        Real.sqrt_sq (by positivity)]
    have hCK_le : C_K * (n : ℝ) ^ 2 ≤ (K : ℝ) * (n : ℝ) := by
      calc C_K * (n : ℝ) ^ 2 = (C_K * (n : ℝ)) * (n : ℝ) := by ring
        _ ≤ (K : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right hKn hn_pos.le
    rw [hsqrt_eq] at h1
    exact h1.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hCK_le)
  have hsqrt_G :
      Real.sqrt (jointExpect μ (fun x (_ : Fin K → Fin n → Fin n) ↦ (scaleFactorG F x) ^ 2)) ≤
        Real.sqrt C_G := by
    rw [jointExpect_def]
    simpa only [bootstrapMultiExpect_const] using Real.sqrt_le_sqrt hG_sq_le
  have hRHS_int : Integrable
      (fun x ↦ bootstrapMultiExpect (fun k ↦ |scaleFactorG F x * Ψ x k|)) (sampleLaw μ n) := by
    simp_rw [abs_mul]
    exact integrable_bootstrapMultiExpect_mul_of_sq
      (fun _ ↦ (continuous_scaleFactorG hF_cont).abs) (fun k ↦ (hΨ_cont k).abs)
      (by simpa only [sq_abs] using hG2_multi) (by simpa only [sq_abs] using hΨ2_int)
  have hd1_le : jointExpect μ (fun x (k : Fin K → Fin n → Fin n) ↦ (scaleDelta1 F x k) ^ 2) ≤
      (2 / B ^ 8) * jointExpect μ (fun x k ↦ |scaleFactorG F x * Ψ x k|) := by
    rw [jointExpect_def, jointExpect_def, ← integral_const_mul]
    refine integral_mono (integrable_bootstrapMultiExpect_scaleDelta1_sq hn hF hμ hpos)
      (hRHS_int.const_mul _) fun x ↦ ?_
    dsimp only; rw [← bootstrapMultiExpect_const_mul]
    refine bootstrapMultiExpect_mono fun k ↦ ?_
    rw [abs_of_nonneg (mul_nonneg (scaleFactorG_nonneg F x) (by dsimp [Ψ]; positivity))]
    exact scaleDelta1_sq_le hn hB hFB x k
  calc jointExpect μ (fun x (k : Fin K → Fin n → Fin n) ↦ (scaleDelta1 F x k) ^ 2)
      ≤ (2 / B ^ 8) * (Real.sqrt C_G * (2 * Real.sqrt C_s / (C_K * (n : ℝ) ^ 2))) :=
        hd1_le.trans (mul_le_mul_of_nonneg_left
          (hCS.trans (mul_le_mul hsqrt_G hsqrt_Ψ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
          (by positivity))
    _ = C / (n : ℝ) ^ 2 := by dsimp [C]; ring

/-- Cross-fluctuation bound $|\mathbb{E}[\delta_1 \delta_2]| \le C / n^3$ when $K \ge C_K n$ under
`HasBoundedFourthDeriv`, `HasFiniteMomentsAllOrders`, and `HasPositiveLowerBound`. -/
theorem est_scaleDelta1_scaleDelta2 {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] {F : EuclideanSpace ℝ (Fin d) → ℝ} {C_K : ℝ} (hCK : 0 < C_K)
    (hF : HasBoundedFourthDeriv F) (hμ : HasFiniteMomentsAllOrders μ)
    (hpos : HasPositiveLowerBound F) :
    ∃ C ≥ (0 : ℝ), ∀ (n K : ℕ), 1 ≤ n → C_K * (n : ℝ) ≤ (K : ℝ) →
      |jointExpect μ
          (fun x (k : Fin K → Fin n → Fin n) ↦ scaleDelta1 F x k * scaleDelta2 F x k)| ≤
        C / (n : ℝ) ^ 3 := by
  have hF_cont : Continuous F := ((hasBoundedFourthDeriv_iff F).mp hF).1.continuous
  obtain ⟨C₁, hC1_0, hC1⟩ := jointExpect_scaleDelta1_sq_le μ hCK hF hμ hpos
  obtain ⟨C₂, hC2_0, hC2⟩ := est_scaleDelta2_sq μ hCK hF hμ hpos
  refine ⟨Real.sqrt C₁ * Real.sqrt C₂, by positivity, fun n K hn hKn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK_pos : (0 : ℝ) < (K : ℝ) := lt_of_lt_of_le (mul_pos hCK hn_pos) hKn
  have hK : 1 ≤ K := Nat.succ_le_of_lt (Nat.cast_pos.mp hK_pos)
  have hCS := abs_jointExpect_mul_le_sqrt μ
    (Φ := fun x (k : Fin K → Fin n → Fin n) ↦ scaleDelta1 F x k)
    (Ψ := fun x (k : Fin K → Fin n → Fin n) ↦ scaleDelta2 F x k)
    (continuous_scaleDelta1 (K := K) hn hF_cont hpos)
    (scaleFluct_continuous_scaleDelta2 (K := K) hn hK hF_cont hpos)
    (integrable_bootstrapMultiExpect_scaleDelta1_sq hn hF hμ hpos)
    (integrable_bootstrapMultiExpect_scaleDelta2_sq hn hK hF hμ hpos)
  have hs1 : Real.sqrt
      (jointExpect μ (fun x (k : Fin K → Fin n → Fin n) ↦ (scaleDelta1 F x k) ^ 2)) ≤
      Real.sqrt C₁ / (n : ℝ) := by
    have h := Real.sqrt_le_sqrt (hC1 n K hn hKn)
    rwa [Real.sqrt_div hC1_0, Real.sqrt_sq hn_pos.le] at h
  have hs2 : Real.sqrt
      (jointExpect μ (fun x (k : Fin K → Fin n → Fin n) ↦ (scaleDelta2 F x k) ^ 2)) ≤
      Real.sqrt C₂ / (n : ℝ) ^ 2 := by
    have h := Real.sqrt_le_sqrt (hC2 n K hn hKn)
    rwa [Real.sqrt_div hC2_0, show (n : ℝ) ^ 4 = ((n : ℝ) ^ 2) ^ 2 by ring,
      Real.sqrt_sq (sq_nonneg _)] at h
  calc |jointExpect μ
          (fun x (k : Fin K → Fin n → Fin n) ↦ scaleDelta1 F x k * scaleDelta2 F x k)|
      ≤ (Real.sqrt C₁ / (n : ℝ)) * (Real.sqrt C₂ / (n : ℝ) ^ 2) :=
        hCS.trans (mul_le_mul hs1 hs2 (Real.sqrt_nonneg _) (by positivity))
    _ = (Real.sqrt C₁ * Real.sqrt C₂) / ((n : ℝ) * (n : ℝ) ^ 2) := div_mul_div_comm _ _ _ _
    _ = (Real.sqrt C₁ * Real.sqrt C₂) / (n : ℝ) ^ 3 := by ring

private lemma integral_F_sampleAvg_sub_xStar_sq_le {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : HasBoundedFourthDeriv F)
    (hμ : HasFiniteMomentsAllOrders μ) :
    ∃ C ≥ (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      ∫ x, (F (sampleAvg x) - F (xStar μ)) ^ 2 ∂sampleLaw μ n ≤ C / (n : ℝ) := by
  obtain ⟨C₁, hC1_0, hC1⟩ := exists_abs_sub_le_of_hasBoundedFourthDeriv hF (xStar μ)
  obtain ⟨M₂, hM2_0, hM2⟩ := moments_bound_allOrders (k := 2) (by omega) μ hμ
  obtain ⟨M₈, hM8_0, hM8⟩ := moments_bound_allOrders (k := 8) (by omega) μ hμ
  let C : ℝ := 2 * C₁ ^ 2 * (M₂ + M₈)
  refine ⟨C, by dsimp [C]; positivity, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hi2 := integrable_norm_sampleAvg_sub_xStar_pow (n := n)
    (hμ.integrable_norm_sub_xStar_pow 2) le_rfl
  have hi8 := integrable_norm_sampleAvg_sub_xStar_pow (n := n)
    (hμ.integrable_norm_sub_xStar_pow 8) le_rfl
  have hmono := integral_mono (integrable_F_sampleAvg_sub_xStar_sq (n := n) hF hμ)
    ((scaleFluct_integrable_add_fn hi2 hi8).const_mul (2 * C₁ ^ 2)) fun x ↦ by
      have h := hC1 (xStar μ) (sampleAvg x)
      rw [sub_self, norm_zero, zero_pow (by omega : 3 ≠ 0), add_zero] at h
      have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
      rw [sq_abs] at hsq
      let u := ‖sampleAvg x - xStar μ‖
      change (F (sampleAvg x) - F (xStar μ)) ^ 2 ≤ 2 * C₁ ^ 2 * (u ^ 2 + u ^ 8)
      change (F (sampleAvg x) - F (xStar μ)) ^ 2 ≤ (C₁ * (1 + u ^ 3) * u) ^ 2 at hsq
      nlinarith [sq_nonneg (u - u ^ 4)]
  rw [integral_const_mul, integral_add hi2 hi8] at hmono
  have hb2 : ∫ x, ‖sampleAvg x - xStar μ‖ ^ 2 ∂sampleLaw μ n ≤ M₂ / (n : ℝ) := by
    simpa only [show (((2 : ℕ) : ℝ) / 2) = 1 by norm_num, Real.rpow_one] using
      (hM2 n hn ⟨0, hn⟩).2.2
  have hb8 : ∫ x, ‖sampleAvg x - xStar μ‖ ^ 8 ∂sampleLaw μ n ≤ M₈ / (n : ℝ) := by
    have h := (hM8 n hn ⟨0, hn⟩).2.2
    rw [show (n : ℝ) ^ (((8 : ℕ) : ℝ) / 2) = (n : ℝ) ^ 4 by norm_num] at h
    exact h.trans (div_le_div_of_nonneg_left hM8_0 hn_pos
      (by simpa only [pow_one] using pow_le_pow_right₀ hn1 (by omega : 1 ≤ 4)))
  calc ∫ x, (F (sampleAvg x) - F (xStar μ)) ^ 2 ∂sampleLaw μ n
      ≤ 2 * C₁ ^ 2 * (M₂ / (n : ℝ) + M₈ / (n : ℝ)) :=
        hmono.trans (mul_le_mul_of_nonneg_left (add_le_add hb2 hb8) (by positivity))
    _ = C / (n : ℝ) := by dsimp [C]; ring

/-- Cross-moment bound $|\mathbb{E}[\delta_2 (F(\bar{\mathbf{x}}) - F(\mathbf{x}^*))]| \le
C / n^{5/2}$ when $K \ge C_K n$ under `HasBoundedFourthDeriv`,
`HasFiniteMomentsAllOrders`, and `HasPositiveLowerBound`. -/
theorem est_scaleDelta2_Fdiff {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] {F : EuclideanSpace ℝ (Fin d) → ℝ} {C_K : ℝ} (hCK : 0 < C_K)
    (hF : HasBoundedFourthDeriv F) (hμ : HasFiniteMomentsAllOrders μ)
    (hpos : HasPositiveLowerBound F) :
    ∃ C ≥ (0 : ℝ), ∀ (n K : ℕ), 1 ≤ n → C_K * (n : ℝ) ≤ (K : ℝ) →
      |jointExpect μ
          (fun x (k : Fin K → Fin n → Fin n) ↦
            scaleDelta2 F x k * (F (sampleAvg x) - F (xStar μ)))| ≤
        C / (n : ℝ) ^ ((5 : ℝ) / 2) := by
  have hF_cont : Continuous F := ((hasBoundedFourthDeriv_iff F).mp hF).1.continuous
  obtain ⟨C₂, hC2_0, hC2⟩ := est_scaleDelta2_sq μ hCK hF hμ hpos
  obtain ⟨C₁, hC1_0, hC1⟩ := integral_F_sampleAvg_sub_xStar_sq_le μ hF hμ
  refine ⟨Real.sqrt C₂ * Real.sqrt C₁, by positivity, fun n K hn hKn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK_pos : (0 : ℝ) < (K : ℝ) := lt_of_lt_of_le (mul_pos hCK hn_pos) hKn
  have hK : 1 ≤ K := Nat.succ_le_of_lt (Nat.cast_pos.mp hK_pos)
  have hCS := abs_jointExpect_mul_le_sqrt μ
    (Φ := fun x (k : Fin K → Fin n → Fin n) ↦ scaleDelta2 F x k)
    (Ψ := fun x (_ : Fin K → Fin n → Fin n) ↦ F (sampleAvg x) - F (xStar μ))
    (scaleFluct_continuous_scaleDelta2 (K := K) hn hK hF_cont hpos)
    (fun _ ↦ (hF_cont.comp continuous_sampleAvg).sub continuous_const)
    (integrable_bootstrapMultiExpect_scaleDelta2_sq hn hK hF hμ hpos)
    (by simpa only [bootstrapMultiExpect_const] using
      integrable_F_sampleAvg_sub_xStar_sq (n := n) hF hμ)
  have hs1 : Real.sqrt
      (jointExpect μ (fun x (k : Fin K → Fin n → Fin n) ↦ (scaleDelta2 F x k) ^ 2)) ≤
      Real.sqrt C₂ / (n : ℝ) ^ 2 := by
    have h := Real.sqrt_le_sqrt (hC2 n K hn hKn)
    rwa [Real.sqrt_div hC2_0, show (n : ℝ) ^ 4 = ((n : ℝ) ^ 2) ^ 2 by ring,
      Real.sqrt_sq (sq_nonneg _)] at h
  have hs2 : Real.sqrt
      (jointExpect μ
        (fun x (_ : Fin K → Fin n → Fin n) ↦ (F (sampleAvg x) - F (xStar μ)) ^ 2)) ≤
      Real.sqrt C₁ / Real.sqrt (n : ℝ) := by
    rw [jointExpect_def]
    simpa only [bootstrapMultiExpect_const, Real.sqrt_div hC1_0] using
      Real.sqrt_le_sqrt (hC1 n hn)
  have hrpow : (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) = (n : ℝ) ^ ((5 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]; norm_num
  calc |jointExpect μ
          (fun x (k : Fin K → Fin n → Fin n) ↦
            scaleDelta2 F x k * (F (sampleAvg x) - F (xStar μ)))|
      ≤ (Real.sqrt C₂ / (n : ℝ) ^ 2) * (Real.sqrt C₁ / Real.sqrt (n : ℝ)) :=
        hCS.trans (mul_le_mul hs1 hs2 (Real.sqrt_nonneg _) (by positivity))
    _ = (Real.sqrt C₂ * Real.sqrt C₁) / ((n : ℝ) ^ 2 * Real.sqrt (n : ℝ)) :=
        div_mul_div_comm _ _ _ _
    _ = (Real.sqrt C₂ * Real.sqrt C₁) / (n : ℝ) ^ ((5 : ℝ) / 2) := by rw [hrpow]

end Papers.arxiv_2208_07996

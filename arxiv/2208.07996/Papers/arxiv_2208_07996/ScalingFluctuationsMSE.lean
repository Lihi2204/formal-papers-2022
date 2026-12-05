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

public import Papers.arxiv_2208_07996.ScalingFluctuationsDefs

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Scaling Fluctuation Integrability and Mean-Squared-Error Expansion

This module formalizes pointwise squared upper bounds for the bootstrap scaling fluctuations
$\delta_1$ and $\delta_2$, integrability under `sampleLaw μ n` of $\bar{c}^2$,
$\bar{c}(F(\bar{\mathbf{x}}) - F(\mathbf{x}^*))$, $\mathbb{E}_{\tilde{\mathbf{x}}}[\delta_1^2]$,
and $\mathbb{E}_{\tilde{\mathbf{x}}}[\delta_2^2]$, and the mean-squared-error expansion for the
scaling-debiased estimator under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2208_07996.integrable_expectedScaleC_sq`,
  `Papers.arxiv_2208_07996.integrable_expectedScaleC_mul_sub`,
  `Papers.arxiv_2208_07996.integrable_bootstrapMultiExpect_scaleDelta1_sq`,
  `Papers.arxiv_2208_07996.integrable_bootstrapMultiExpect_scaleDelta2_sq`:
  integrability under `sampleLaw μ n` of the scaling shift and conditional bootstrap fluctuation
  second moments.
- `Papers.arxiv_2208_07996.jointExpect_scaleDebiasedEstimate_sub_sq`:
  mean-squared-error decomposition of the scaling-debiased estimator eliminating the conditional
  mean-zero linear fluctuation $\delta_1$.

## Source correspondence

Source: `main.tex` (`arXiv:2208.07996v2`).

- `\label{eqn:scaling_to_est}` (§7.2): `integrable_expectedScaleC_sq`,
  `integrable_expectedScaleC_mul_sub`, `integrable_bootstrapMultiExpect_scaleDelta1_sq`,
  `integrable_bootstrapMultiExpect_scaleDelta2_sq`, `jointExpect_scaleDebiasedEstimate_sub_sq`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix InnerProductSpace

namespace Papers.arxiv_2208_07996

/-! ### Section 1: Pointwise Fluctuation Bounds, Integrability, and MSE Expansion -/

/-- Pointwise upper bound on `(scaleDelta2 F x k) ^ 2` in terms of `scaleFactorG F x` and fourth
powers of `scalingS1` and `scalingS2`. -/
lemma scaleDelta2_sq_le {d n K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {B : ℝ} (hB : 0 < B)
    (hFB : ∀ z : EuclideanSpace ℝ (Fin d), B ≤ F z)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin K → Fin n → Fin n) :
    (scaleDelta2 F x k) ^ 2 ≤
      (2 / B ^ 12) * (scaleFactorG F x * ((scalingS1 F x k) ^ 4 + (scalingS2 F x k) ^ 4)) := by
  let Fbar := F (sampleAvg x)
  let E₁ := bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ F (bootstrapMean x k₀))
  let E₂ := bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 2)
  let s₁ := scalingS1 F x k
  let s₂ := scalingS2 F x k
  have hE2_ge : B ^ 2 ≤ E₂ := bootstrapSingleExpect_F_sq_ge hn hB hFB x
  have hE2s2_ge : B ^ 2 ≤ E₂ + s₂ := bootstrapSingleExpect_F_sq_add_scalingS2_ge hK hB hFB x k
  have hden_ge : B ^ 12 ≤ ((E₂ + s₂) * E₂ ^ 2) ^ 2 := by
    have hprod : B ^ 6 ≤ (E₂ + s₂) * E₂ ^ 2 := by
      calc B ^ 6 = B ^ 2 * (B ^ 2) ^ 2 := by ring
        _ ≤ (E₂ + s₂) * E₂ ^ 2 :=
            mul_le_mul hE2s2_ge (pow_le_pow_left₀ (by positivity) hE2_ge 2) (by positivity)
              ((sq_pos_of_pos hB).le.trans hE2s2_ge)
    calc B ^ 12 = (B ^ 6) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hprod 2
  let A := Fbar ^ 4 * E₂ ^ 2
  let D := Fbar ^ 4 * E₁ ^ 2
  have hA0 : 0 ≤ A := by dsimp [A]; positivity
  have hD0 : 0 ≤ D := by dsimp [D]; positivity
  have hnum1 : (-(Fbar ^ 2 * (s₁ * E₂ - s₂ * E₁) * s₂)) ^ 2 ≤
      2 * A * (s₁ ^ 2 * s₂ ^ 2) + 2 * D * s₂ ^ 4 := by
    have hq : (s₁ * E₂ - s₂ * E₁) ^ 2 ≤ 2 * (s₁ ^ 2 * E₂ ^ 2 + s₂ ^ 2 * E₁ ^ 2) := by
      nlinarith [sq_nonneg (s₁ * E₂ + s₂ * E₁)]
    have hm := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ Fbar ^ 4 * s₂ ^ 2)
    have hlhs : (-(Fbar ^ 2 * (s₁ * E₂ - s₂ * E₁) * s₂)) ^ 2 =
        (Fbar ^ 4 * s₂ ^ 2) * (s₁ * E₂ - s₂ * E₁) ^ 2 := by ring
    have hrhs : (Fbar ^ 4 * s₂ ^ 2) * (2 * (s₁ ^ 2 * E₂ ^ 2 + s₂ ^ 2 * E₁ ^ 2)) =
        2 * A * (s₁ ^ 2 * s₂ ^ 2) + 2 * D * s₂ ^ 4 := by dsimp [A, D]; ring
    linarith
  have hnum : (-(Fbar ^ 2 * (s₁ * E₂ - s₂ * E₁) * s₂)) ^ 2 ≤
      2 * ((A + D) * (s₁ ^ 4 + s₂ ^ 4)) := by
    have hs12 : 2 * (s₁ ^ 2 * s₂ ^ 2) ≤ s₁ ^ 4 + s₂ ^ 4 := by
      nlinarith [sq_nonneg (s₁ ^ 2 - s₂ ^ 2)]
    have hs1_0 : 0 ≤ s₁ ^ 4 := by positivity
    have hs2_0 : 0 ≤ s₂ ^ 4 := by positivity
    nlinarith
  rw [scaleDelta2_def, scaleFactorG_def, div_pow]
  change (-(Fbar ^ 2 * (s₁ * E₂ - s₂ * E₁) * s₂)) ^ 2 / ((E₂ + s₂) * E₂ ^ 2) ^ 2 ≤
    (2 / B ^ 12) * ((A + D) * (s₁ ^ 4 + s₂ ^ 4))
  calc (-(Fbar ^ 2 * (s₁ * E₂ - s₂ * E₁) * s₂)) ^ 2 / ((E₂ + s₂) * E₂ ^ 2) ^ 2
      ≤ (2 * ((A + D) * (s₁ ^ 4 + s₂ ^ 4))) / B ^ 12 :=
        div_le_div₀ (by positivity) hnum (by positivity) hden_ge
    _ = (2 / B ^ 12) * ((A + D) * (s₁ ^ 4 + s₂ ^ 4)) := by ring

/-- Integrability of `(F (sampleAvg x) - F (xStar μ)) ^ 2` under `sampleLaw μ n` when `F` has
bounded fourth derivative and `μ` has finite moments of all orders. -/
lemma integrable_F_sampleAvg_sub_xStar_sq {d n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : HasBoundedFourthDeriv F)
    (hμ : HasFiniteMomentsAllOrders μ) :
    Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ (F (sampleAvg x) - F (xStar μ)) ^ 2)
      (sampleLaw μ n) := by
  have heq : (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ (F (sampleAvg x) - F (xStar μ)) ^ 2) =
      fun x ↦ ((F (sampleAvg x)) ^ 2 - 2 * F (xStar μ) * F (sampleAvg x)) + F (xStar μ) ^ 2 := by
    funext x; ring
  rw [heq]
  exact ((integrable_F_sampleAvg_pow hF hμ 2).sub
    ((integrable_F_sampleAvg hF hμ).const_mul _)).add (integrable_const _)

/-- Under `HasBoundedFourthDeriv F`, `HasFiniteMomentsAllOrders μ`,
`HasPositiveLowerBound F`, and $n \ge 1$, the squared expected scaling shift $\bar{c}^2$ is
integrable under `sampleLaw μ n`. -/
theorem integrable_expectedScaleC_sq {d n : ℕ} (hn : 1 ≤ n)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : HasBoundedFourthDeriv F)
    (hμ : HasFiniteMomentsAllOrders μ) (hpos : HasPositiveLowerBound F) :
    Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ (expectedScaleC F x) ^ 2)
      (sampleLaw μ n) := by
  have hF_cont : Continuous F := ((hasBoundedFourthDeriv_iff F).mp hF).1.continuous
  rcases (hasPositiveLowerBound_iff F).mp hpos with ⟨B, hB, hFB⟩
  refine (scaleFluct_integrable_add_fn
    (scaleFluct_integrable_add_fn
      ((integrable_F_sampleAvg_pow (n := n) hF hμ 8).const_mul ((B ^ 4)⁻¹))
      ((integrable_bootstrapSingleExpect_F_pow (n := n) hF hμ 4).const_mul ((B ^ 4)⁻¹)))
    ((integrable_F_sampleAvg_pow (n := n) hF hμ 2).const_mul 2)).mono'
    ((scaleFluct_continuous_expectedScaleC hn hF_cont hpos).pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  let Fbar := F (sampleAvg x)
  let E₁ := bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ F (bootstrapMean x k₀))
  let E₂ := bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 2)
  have hFbar0 : 0 ≤ Fbar := hB.le.trans (hFB (sampleAvg x))
  have hE1_0 : 0 ≤ E₁ := by
    dsimp [E₁]; rw [bootstrapSingleExpect_def]
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun k₀ _ ↦ hB.le.trans (hFB (bootstrapMean x k₀)))
  have hE2_ge : B ^ 2 ≤ E₂ := bootstrapSingleExpect_F_sq_ge hn hB hFB x
  have habs_c : |expectedScaleC F x| ≤ Fbar ^ 2 * E₁ / B ^ 2 + Fbar := by
    have heq : expectedScaleC F x = Fbar ^ 2 * E₁ / E₂ - Fbar := by
      rw [expectedScaleC_def, expectedScaleS_def]; dsimp [Fbar, E₁, E₂]; ring
    rw [heq]; refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (div_nonneg (mul_nonneg (pow_nonneg hFbar0 2) hE1_0)
        ((sq_pos_of_pos hB).le.trans hE2_ge)),
      abs_of_nonneg hFbar0]
    exact add_le_add
      (div_le_div_of_nonneg_left (mul_nonneg (pow_nonneg hFbar0 2) hE1_0) (sq_pos_of_pos hB)
        hE2_ge)
      le_rfl
  have hsq1 : (expectedScaleC F x) ^ 2 ≤ 2 * (Fbar ^ 4 * E₁ ^ 2 / B ^ 4) + 2 * Fbar ^ 2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) habs_c 2
    rw [sq_abs] at h1
    have h3 : (Fbar ^ 2 * E₁ / B ^ 2) ^ 2 = Fbar ^ 4 * E₁ ^ 2 / B ^ 4 := by ring
    nlinarith [sq_nonneg (Fbar ^ 2 * E₁ / B ^ 2 - Fbar)]
  have hE1_4 : E₁ ^ 4 ≤
      bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 4) := by
    simpa only [show (2 ^ 2 : ℕ) = 4 by rfl] using
      scaleFluct_bootstrapSingleExpect_pow_two_pow_le hn 2 _
  have hYoung : 2 * (Fbar ^ 4 * E₁ ^ 2) ≤ Fbar ^ 8 + E₁ ^ 4 := by
    nlinarith [sq_nonneg (Fbar ^ 4 - E₁ ^ 2)]
  have hdiv : 2 * (Fbar ^ 4 * E₁ ^ 2 / B ^ 4) ≤
      (B ^ 4)⁻¹ * Fbar ^ 8 +
        (B ^ 4)⁻¹ *
          bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 4) := by
    calc 2 * (Fbar ^ 4 * E₁ ^ 2 / B ^ 4) = (B ^ 4)⁻¹ * (2 * (Fbar ^ 4 * E₁ ^ 2)) := by ring
      _ ≤ (B ^ 4)⁻¹ * (Fbar ^ 8 +
            bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 4)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := mul_add _ _ _
  dsimp [Fbar] at hsq1 hdiv; linarith

/-- Under `HasBoundedFourthDeriv F`, `HasFiniteMomentsAllOrders μ`,
`HasPositiveLowerBound F`, and $n \ge 1$, the product $\bar{c} (F(\bar{\mathbf{x}}) -
F(\mathbf{x}^*))$ is integrable under `sampleLaw μ n`. -/
theorem integrable_expectedScaleC_mul_sub {d n : ℕ} (hn : 1 ≤ n)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : HasBoundedFourthDeriv F)
    (hμ : HasFiniteMomentsAllOrders μ) (hpos : HasPositiveLowerBound F) :
    Integrable
      (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        expectedScaleC F x * (F (sampleAvg x) - F (xStar μ)))
      (sampleLaw μ n) := by
  have hF_cont : Continuous F := ((hasBoundedFourthDeriv_iff F).mp hF).1.continuous
  exact scaleFluct_integrable_mul_of_integrable_sq
    (scaleFluct_continuous_expectedScaleC hn hF_cont hpos).aestronglyMeasurable
    ((hF_cont.comp continuous_sampleAvg).sub continuous_const).aestronglyMeasurable
    (integrable_expectedScaleC_sq hn hF hμ hpos)
    (integrable_F_sampleAvg_sub_xStar_sq hF hμ)

private lemma integrable_s1_s2_even_sum_sq {d n K : ℕ} (p : ℕ)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : HasBoundedFourthDeriv F)
    (hμ : HasFiniteMomentsAllOrders μ) :
    Integrable
      (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        (bootstrapMultiExpect
          (fun k : Fin K → Fin n → Fin n ↦
            (scalingS1 F x k) ^ (2 * p) + (scalingS2 F x k) ^ (2 * p))) ^ 2)
      (sampleLaw μ n) := by
  have hF_cont : Continuous F := ((hasBoundedFourthDeriv_iff F).mp hF).1.continuous
  have hcont := continuous_bootstrapMultiExpect fun k : Fin K → Fin n → Fin n ↦
    ((continuous_scalingS1 hF_cont k).pow (2 * p)).add
      ((continuous_scalingS2 hF_cont k).pow (2 * p))
  refine ((scaleFluct_integrable_add_fn
    (integrable_bootstrapMultiExpect_scalingS1_pow (K := K) hF hμ (4 * p))
    (integrable_bootstrapMultiExpect_scalingS2_pow (K := K) hF hμ (4 * p))).const_mul 2).mono'
    (hcont.pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h1 := scaleFluct_sq_bootstrapMultiExpect_le
    (fun k : Fin K → Fin n → Fin n ↦ (scalingS1 F x k) ^ (2 * p) + (scalingS2 F x k) ^ (2 * p))
  have h2 : bootstrapMultiExpect
      (fun k : Fin K → Fin n → Fin n ↦
        ((scalingS1 F x k) ^ (2 * p) + (scalingS2 F x k) ^ (2 * p)) ^ 2) ≤
      2 * (bootstrapMultiExpect
          (fun k : Fin K → Fin n → Fin n ↦ (scalingS1 F x k) ^ (4 * p)) +
        bootstrapMultiExpect
          (fun k : Fin K → Fin n → Fin n ↦ (scalingS2 F x k) ^ (4 * p))) := by
    rw [← bootstrapMultiExpect_add, ← bootstrapMultiExpect_const_mul]
    refine bootstrapMultiExpect_mono fun k ↦ ?_
    have hp1 : ((scalingS1 F x k) ^ (2 * p)) ^ 2 = (scalingS1 F x k) ^ (4 * p) := by
      rw [← pow_mul]; congr 1; omega
    have hp2 : ((scalingS2 F x k) ^ (2 * p)) ^ 2 = (scalingS2 F x k) ^ (4 * p) := by
      rw [← pow_mul]; congr 1; omega
    nlinarith [sq_nonneg ((scalingS1 F x k) ^ (2 * p) - (scalingS2 F x k) ^ (2 * p))]
  linarith

/-- Pointwise upper bound on `(scaleDelta1 F x k) ^ 2` in terms of `scaleFactorG F x` and
squares of `scalingS1` and `scalingS2`. -/
lemma scaleDelta1_sq_le {d n K : ℕ} (hn : 1 ≤ n)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {B : ℝ} (hB : 0 < B)
    (hFB : ∀ z : EuclideanSpace ℝ (Fin d), B ≤ F z)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin K → Fin n → Fin n) :
    (scaleDelta1 F x k) ^ 2 ≤
      (2 / B ^ 8) * (scaleFactorG F x * ((scalingS1 F x k) ^ 2 + (scalingS2 F x k) ^ 2)) := by
  let Fbar := F (sampleAvg x)
  let E₁ := bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ F (bootstrapMean x k₀))
  let E₂ := bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 2)
  let s₁ := scalingS1 F x k
  let s₂ := scalingS2 F x k
  have hB8_le : B ^ 8 ≤ E₂ ^ 4 := by
    calc B ^ 8 = (B ^ 2) ^ 4 := by ring
      _ ≤ E₂ ^ 4 := pow_le_pow_left₀ (by positivity) (bootstrapSingleExpect_F_sq_ge hn hB hFB x) 4
  have hnum : (Fbar ^ 2 * (s₁ * E₂ - s₂ * E₁)) ^ 2 ≤
      2 * ((Fbar ^ 4 * E₂ ^ 2 + Fbar ^ 4 * E₁ ^ 2) * (s₁ ^ 2 + s₂ ^ 2)) := by
    have hdiff : 2 * ((Fbar ^ 4 * E₂ ^ 2 + Fbar ^ 4 * E₁ ^ 2) * (s₁ ^ 2 + s₂ ^ 2)) -
        (Fbar ^ 2 * (s₁ * E₂ - s₂ * E₁)) ^ 2 =
        (Fbar ^ 2 * (s₁ * E₂ + s₂ * E₁)) ^ 2 + 2 * (Fbar ^ 2 * E₂ * s₂) ^ 2 +
          2 * (Fbar ^ 2 * E₁ * s₁) ^ 2 := by ring
    have hnn : 0 ≤ (Fbar ^ 2 * (s₁ * E₂ + s₂ * E₁)) ^ 2 + 2 * (Fbar ^ 2 * E₂ * s₂) ^ 2 +
        2 * (Fbar ^ 2 * E₁ * s₁) ^ 2 := by positivity
    linarith
  rw [scaleDelta1_def, scaleFactorG_def, div_pow, ← pow_mul]
  change (Fbar ^ 2 * (s₁ * E₂ - s₂ * E₁)) ^ 2 / E₂ ^ 4 ≤
    (2 / B ^ 8) * ((Fbar ^ 4 * E₂ ^ 2 + Fbar ^ 4 * E₁ ^ 2) * (s₁ ^ 2 + s₂ ^ 2))
  calc (Fbar ^ 2 * (s₁ * E₂ - s₂ * E₁)) ^ 2 / E₂ ^ 4
      ≤ (2 * ((Fbar ^ 4 * E₂ ^ 2 + Fbar ^ 4 * E₁ ^ 2) * (s₁ ^ 2 + s₂ ^ 2))) / B ^ 8 :=
        div_le_div₀ (by positivity) hnum (by positivity) hB8_le
    _ = (2 / B ^ 8) * ((Fbar ^ 4 * E₂ ^ 2 + Fbar ^ 4 * E₁ ^ 2) * (s₁ ^ 2 + s₂ ^ 2)) := by ring

/-- Under `HasBoundedFourthDeriv F`, `HasFiniteMomentsAllOrders μ`,
`HasPositiveLowerBound F`, and $n \ge 1$, the conditional second bootstrap moment
$\mathbb{E}_{\tilde{\mathbf{x}}}[\delta_1^2]$ is integrable under `sampleLaw μ n`. -/
theorem integrable_bootstrapMultiExpect_scaleDelta1_sq {d n K : ℕ} (hn : 1 ≤ n)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : HasBoundedFourthDeriv F)
    (hμ : HasFiniteMomentsAllOrders μ) (hpos : HasPositiveLowerBound F) :
    Integrable
      (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        bootstrapMultiExpect (fun k : Fin K → Fin n → Fin n ↦ (scaleDelta1 F x k) ^ 2))
      (sampleLaw μ n) := by
  have hF_cont : Continuous F := ((hasBoundedFourthDeriv_iff F).mp hF).1.continuous
  rcases (hasPositiveLowerBound_iff F).mp hpos with ⟨B, hB, hFB⟩
  have hS_cont := continuous_bootstrapMultiExpect fun k : Fin K → Fin n → Fin n ↦
    ((continuous_scalingS1 hF_cont k).pow 2).add ((continuous_scalingS2 hF_cont k).pow 2)
  have hdom := (scaleFluct_integrable_mul_of_integrable_sq
    (continuous_scaleFactorG hF_cont).aestronglyMeasurable
    hS_cont.aestronglyMeasurable (integrable_scaleFactorG_sq hn hF hμ)
    (by simpa using integrable_s1_s2_even_sum_sq (K := K) 1 hF hμ)).const_mul (2 / B ^ 8)
  refine hdom.mono'
    (continuous_bootstrapMultiExpect
      fun k ↦ (continuous_scaleDelta1 hn hF_cont hpos k).pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  have h0 : 0 ≤ bootstrapMultiExpect (fun k : Fin K → Fin n → Fin n ↦ (scaleDelta1 F x k) ^ 2) := by
    rw [bootstrapMultiExpect_def]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [Real.norm_of_nonneg h0]
  have hm := bootstrapMultiExpect_mono (scaleDelta1_sq_le (K := K) hn hB hFB x)
  rw [bootstrapMultiExpect_const_mul, bootstrapMultiExpect_const_mul] at hm
  exact hm

/-- Under `HasBoundedFourthDeriv F`, `HasFiniteMomentsAllOrders μ`,
`HasPositiveLowerBound F`, $n \ge 1$, and $K \ge 1$, the conditional second bootstrap moment
$\mathbb{E}_{\tilde{\mathbf{x}}}[\delta_2^2]$ is integrable under `sampleLaw μ n`. -/
theorem integrable_bootstrapMultiExpect_scaleDelta2_sq {d n K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : HasBoundedFourthDeriv F)
    (hμ : HasFiniteMomentsAllOrders μ) (hpos : HasPositiveLowerBound F) :
    Integrable
      (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        bootstrapMultiExpect (fun k : Fin K → Fin n → Fin n ↦ (scaleDelta2 F x k) ^ 2))
      (sampleLaw μ n) := by
  have hF_cont : Continuous F := ((hasBoundedFourthDeriv_iff F).mp hF).1.continuous
  rcases (hasPositiveLowerBound_iff F).mp hpos with ⟨B, hB, hFB⟩
  have hS_cont := continuous_bootstrapMultiExpect fun k : Fin K → Fin n → Fin n ↦
    ((continuous_scalingS1 hF_cont k).pow 4).add ((continuous_scalingS2 hF_cont k).pow 4)
  have hdom := (scaleFluct_integrable_mul_of_integrable_sq
    (continuous_scaleFactorG hF_cont).aestronglyMeasurable
    hS_cont.aestronglyMeasurable (integrable_scaleFactorG_sq hn hF hμ)
    (by simpa using integrable_s1_s2_even_sum_sq (K := K) 2 hF hμ)).const_mul (2 / B ^ 12)
  refine hdom.mono'
    (continuous_bootstrapMultiExpect
      fun k ↦ (scaleFluct_continuous_scaleDelta2 hn hK hF_cont hpos k).pow
        2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  have h0 : 0 ≤ bootstrapMultiExpect (fun k : Fin K → Fin n → Fin n ↦ (scaleDelta2 F x k) ^ 2) := by
    rw [bootstrapMultiExpect_def]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [Real.norm_of_nonneg h0]
  have hm := bootstrapMultiExpect_mono (scaleDelta2_sq_le hn hK hB hFB x)
  rwa [bootstrapMultiExpect_const_mul, bootstrapMultiExpect_const_mul] at hm

/-- Mean-squared-error decomposition of the scaling-debiased estimator relative to the naive
plug-in estimator, using $\mathbb{E}_{\tilde{\mathbf{x}}}[\delta_1] = 0$ to eliminate the
conditional mean-zero cross terms $\bar{c}\,\delta_1$ and $\delta_1 (F(\bar{\mathbf{x}}) -
F(\mathbf{x}^*))$. -/
theorem jointExpect_scaleDebiasedEstimate_sub_sq {d n K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : HasBoundedFourthDeriv F)
    (hμ : HasFiniteMomentsAllOrders μ) (hpos : HasPositiveLowerBound F) :
    jointExpect μ
        (fun x (k : Fin K → Fin n → Fin n) ↦
          (scaleDebiasedEstimate F x k - F (xStar μ)) ^ 2) -
      (∫ x, (F (sampleAvg x) - F (xStar μ)) ^ 2 ∂sampleLaw μ n) =
    (∫ x, (expectedScaleC F x) ^ 2 ∂sampleLaw μ n) +
      jointExpect μ (fun x (k : Fin K → Fin n → Fin n) ↦ (scaleDelta1 F x k) ^ 2) +
      jointExpect μ (fun x (k : Fin K → Fin n → Fin n) ↦ (scaleDelta2 F x k) ^ 2) +
      2 * jointExpect μ
        (fun x (k : Fin K → Fin n → Fin n) ↦ expectedScaleC F x * scaleDelta2 F x k) +
      2 * jointExpect μ
        (fun x (k : Fin K → Fin n → Fin n) ↦ scaleDelta1 F x k * scaleDelta2 F x k) +
      2 * (∫ x, expectedScaleC F x * (F (sampleAvg x) - F (xStar μ)) ∂sampleLaw μ n) +
      2 * jointExpect μ
        (fun x (k : Fin K → Fin n → Fin n) ↦
          scaleDelta2 F x k * (F (sampleAvg x) - F (xStar μ))) := by
  have hF_cont : Continuous F := ((hasBoundedFourthDeriv_iff F).mp hF).1.continuous
  have hD_cont : Continuous
      (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ F (sampleAvg x) - F (xStar μ)) :=
    (hF_cont.comp continuous_sampleAvg).sub continuous_const
  have hc_cont := scaleFluct_continuous_expectedScaleC hn hF_cont hpos
  have hd1_cont := continuous_scaleDelta1 (K := K) hn hF_cont hpos
  have hd2_cont := scaleFluct_continuous_scaleDelta2 (K := K) hn hK hF_cont hpos
  have hD2_int := integrable_F_sampleAvg_sub_xStar_sq (n := n) hF hμ
  have hc2_int := integrable_expectedScaleC_sq hn (μ := μ) hF hμ hpos
  have hd1_sq_int := integrable_bootstrapMultiExpect_scaleDelta1_sq (K := K) hn (μ := μ) hF hμ hpos
  have hd2_sq_int :=
    integrable_bootstrapMultiExpect_scaleDelta2_sq (K := K) hn hK (μ := μ) hF hμ hpos
  have h_cd2_int := integrable_bootstrapMultiExpect_mul_of_sq (Φ := fun x _ ↦ expectedScaleC F x)
    (fun _ ↦ hc_cont) hd2_cont (by simpa only [bootstrapMultiExpect_const] using hc2_int)
    hd2_sq_int
  have h_d1d2_int := integrable_bootstrapMultiExpect_mul_of_sq hd1_cont hd2_cont
    hd1_sq_int hd2_sq_int
  have h_cD_int := integrable_expectedScaleC_mul_sub hn (μ := μ) hF hμ hpos
  have h_d2D_int := integrable_bootstrapMultiExpect_mul_of_sq
    (Ψ := fun x _ ↦ F (sampleAvg x) - F (xStar μ)) hd2_cont (fun _ ↦ hD_cont) hd2_sq_int
    (by simpa only [bootstrapMultiExpect_const] using hD2_int)
  have hpt : (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      bootstrapMultiExpect
        (fun k : Fin K → Fin n → Fin n ↦ (scaleDebiasedEstimate F x k - F (xStar μ)) ^ 2)) =
      fun x ↦ (((((((F (sampleAvg x) - F (xStar μ)) ^ 2 + (expectedScaleC F x) ^ 2) +
        bootstrapMultiExpect (fun k : Fin K → Fin n → Fin n ↦ (scaleDelta1 F x k) ^ 2)) +
        bootstrapMultiExpect (fun k : Fin K → Fin n → Fin n ↦ (scaleDelta2 F x k) ^ 2)) +
        2 * bootstrapMultiExpect
          (fun k : Fin K → Fin n → Fin n ↦ expectedScaleC F x * scaleDelta2 F x k)) +
        2 * bootstrapMultiExpect
          (fun k : Fin K → Fin n → Fin n ↦ scaleDelta1 F x k * scaleDelta2 F x k)) +
        2 * (expectedScaleC F x * (F (sampleAvg x) - F (xStar μ)))) +
        2 * bootstrapMultiExpect
          (fun k : Fin K → Fin n → Fin n ↦
            scaleDelta2 F x k * (F (sampleAvg x) - F (xStar μ))) := by
    funext x
    have hexp : (fun k : Fin K → Fin n → Fin n ↦
        (scaleDebiasedEstimate F x k - F (xStar μ)) ^ 2) =
        fun k ↦ (((((((((F (sampleAvg x) - F (xStar μ)) ^ 2 + (expectedScaleC F x) ^ 2) +
          (scaleDelta1 F x k) ^ 2) + (scaleDelta2 F x k) ^ 2) +
          (2 * expectedScaleC F x) * scaleDelta1 F x k) +
          2 * (expectedScaleC F x * scaleDelta2 F x k)) +
          2 * (scaleDelta1 F x k * scaleDelta2 F x k)) +
          2 * (expectedScaleC F x * (F (sampleAvg x) - F (xStar μ)))) +
          (2 * (F (sampleAvg x) - F (xStar μ))) * scaleDelta1 F x k) +
          2 * (scaleDelta2 F x k * (F (sampleAvg x) - F (xStar μ))) := by
      funext k; rw [scaleDebiasedEstimate_sub_eq hn hK hpos x k (F (xStar μ))]; ring
    rw [hexp]
    repeat rw [bootstrapMultiExpect_add]
    simp only [bootstrapMultiExpect_const, bootstrapMultiExpect_const_mul,
      bootstrapMultiExpect_scaleDelta1_eq_zero hK F x, mul_zero, add_zero]
  simp only [jointExpect_def]; rw [hpt]
  have hi1 := scaleFluct_integrable_add_fn hD2_int hc2_int
  have hi2 := scaleFluct_integrable_add_fn hi1 hd1_sq_int
  have hi3 := scaleFluct_integrable_add_fn hi2 hd2_sq_int
  have hi4 := scaleFluct_integrable_add_fn hi3 (h_cd2_int.const_mul 2)
  have hi5 := scaleFluct_integrable_add_fn hi4 (h_d1d2_int.const_mul 2)
  have hi6 := scaleFluct_integrable_add_fn hi5 (h_cD_int.const_mul 2)
  rw [integral_add hi6 (h_d2D_int.const_mul 2), integral_add hi5 (h_cD_int.const_mul 2),
    integral_add hi4 (h_d1d2_int.const_mul 2), integral_add hi3 (h_cd2_int.const_mul 2),
    integral_add hi2 hd2_sq_int, integral_add hi1 hd1_sq_int, integral_add hD2_int hc2_int,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  ring

end Papers.arxiv_2208_07996

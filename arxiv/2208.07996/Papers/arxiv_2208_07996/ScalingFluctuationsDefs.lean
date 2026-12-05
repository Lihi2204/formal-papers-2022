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

public import Papers.arxiv_2208_07996.ScalingFluctuationsBase

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Scaling Fluctuation Cauchy–Schwarz, Continuity, and Scaling Factor Helpers

This module provides Jensen, Cauchy–Schwarz, continuity, and `scaleFactorG` integrability helpers
for the bootstrap scaling fluctuations in `ScalingFluctuationsBase` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2208_07996.jointExpect_abs_mul_le_sqrt`,
  `Papers.arxiv_2208_07996.abs_jointExpect_mul_le_sqrt`: joint Cauchy–Schwarz bounds.
- `Papers.arxiv_2208_07996.scaleFactorG`,
  `Papers.arxiv_2208_07996.integrable_scaleFactorG_sq`: auxiliary scaling numerator bound.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix InnerProductSpace

namespace Papers.arxiv_2208_07996

/-- Pointwise sum of two integrable real-valued functions is integrable. -/
lemma scaleFluct_integrable_add_fn {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f g : α → ℝ} (hf : Integrable f ν) (hg : Integrable g ν) :
    Integrable (fun x ↦ f x + g x) ν := hf.add hg

private lemma sq_bootstrapSingleExpect_le {n m : ℕ} (hn : 1 ≤ n) (g : (Fin m → Fin n) → ℝ) :
    (bootstrapSingleExpect g) ^ 2 ≤ bootstrapSingleExpect (fun k₀ ↦ (g k₀) ^ 2) := by
  have h0 : 0 ≤ bootstrapSingleExpect (fun k₀ ↦ (g k₀ - bootstrapSingleExpect g) ^ 2) := by
    rw [bootstrapSingleExpect_def]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have heq : bootstrapSingleExpect (fun k₀ ↦ (g k₀ - 0) ^ 2) =
      bootstrapSingleExpect (fun k₀ ↦ (g k₀ - bootstrapSingleExpect g) ^ 2) +
        (bootstrapSingleExpect g) ^ 2 := by
    have hpt : (fun k₀ : Fin m → Fin n ↦ (g k₀ - 0) ^ 2) = fun k₀ ↦
        ((g k₀ - bootstrapSingleExpect g) ^ 2 +
          2 * bootstrapSingleExpect g * (g k₀ - bootstrapSingleExpect g)) +
          (bootstrapSingleExpect g) ^ 2 := by funext k₀; ring
    rw [hpt, bootstrapSingleExpect_add, bootstrapSingleExpect_add,
      bootstrapSingleExpect_const_mul, bootstrapSingleExpect_sub, bootstrapSingleExpect_const hn,
      sub_self, mul_zero, add_zero, bootstrapSingleExpect_const hn]
  simp only [sub_zero] at heq; linarith

/-- Jensen's inequality for dyadic powers $2^p$ under `bootstrapSingleExpect`. -/
lemma scaleFluct_bootstrapSingleExpect_pow_two_pow_le {n m : ℕ} (hn : 1 ≤ n) :
    ∀ (p : ℕ) (g : (Fin m → Fin n) → ℝ),
      (bootstrapSingleExpect g) ^ (2 ^ p) ≤ bootstrapSingleExpect (fun k₀ ↦ (g k₀) ^ (2 ^ p))
  | 0, g => by simp [bootstrapSingleExpect_def]
  | p + 1, g => by
    have ih := scaleFluct_bootstrapSingleExpect_pow_two_pow_le hn p (fun k₀ ↦ (g k₀) ^ 2)
    calc (bootstrapSingleExpect g) ^ (2 ^ (p + 1))
        = ((bootstrapSingleExpect g) ^ 2) ^ (2 ^ p) := by rw [pow_succ', pow_mul]
      _ ≤ (bootstrapSingleExpect (fun k₀ ↦ (g k₀) ^ 2)) ^ (2 ^ p) :=
          pow_le_pow_left₀ (sq_nonneg _) (sq_bootstrapSingleExpect_le hn g) (2 ^ p)
      _ ≤ bootstrapSingleExpect (fun k₀ ↦ ((g k₀) ^ 2) ^ (2 ^ p)) := ih
      _ = bootstrapSingleExpect (fun k₀ ↦ (g k₀) ^ (2 ^ (p + 1))) := by
          simp_rw [← pow_mul, ← pow_succ']

private lemma scaleFluct_bootstrapMultiExpect_nonneg {n K : ℕ} {g : (Fin K → Fin n → Fin n) → ℝ}
    (hg : ∀ k, 0 ≤ g k) : 0 ≤ bootstrapMultiExpect g := by
  rw [bootstrapMultiExpect_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ hg k)

/-- Jensen's inequality `(bootstrapMultiExpect g) ^ 2 ≤ bootstrapMultiExpect (fun k ↦ (g k) ^ 2)`
for conditional $K$-resample expectations. -/
lemma scaleFluct_sq_bootstrapMultiExpect_le {n K : ℕ} (g : (Fin K → Fin n → Fin n) → ℝ) :
    (bootstrapMultiExpect g) ^ 2 ≤ bootstrapMultiExpect (fun k ↦ (g k) ^ 2) := by
  let μg := bootstrapMultiExpect g
  have hpt : (fun k : Fin K → Fin n → Fin n ↦ (g k) ^ 2) =
      fun k ↦ ((g k - μg) ^ 2 + 2 * μg * (g k - μg)) + μg ^ 2 := by funext k; ring
  have heq : bootstrapMultiExpect (fun k ↦ (g k) ^ 2) =
      bootstrapMultiExpect (fun k ↦ (g k - μg) ^ 2) + μg ^ 2 := by
    rw [hpt, bootstrapMultiExpect_add, bootstrapMultiExpect_add, bootstrapMultiExpect_const_mul,
      bootstrapMultiExpect_sub, bootstrapMultiExpect_const, sub_self, mul_zero, add_zero,
      bootstrapMultiExpect_const]
  have h0 := scaleFluct_bootstrapMultiExpect_nonneg fun k ↦ sq_nonneg (g k - μg); linarith

private lemma le_sqrt_mul_sqrt_of_quad {U V W : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W)
    (hq : ∀ t : ℝ, 0 ≤ U + 2 * t * W + t ^ 2 * V) : W ≤ Real.sqrt U * Real.sqrt V := by
  have hsq : W ^ 2 ≤ U * V := by
    by_cases hV0 : V = 0
    · have hW0 : W = 0 := by
        by_contra hne
        have h := hq (-(U + 1) / (2 * W))
        rw [hV0, mul_zero, add_zero] at h
        have h2ne : 2 * W ≠ 0 := mul_ne_zero two_ne_zero hne
        have hs : U + 2 * (-(U + 1) / (2 * W)) * W = -1 := by field_simp [h2ne]; ring
        linarith
      rw [hW0, hV0]; norm_num
    · have hVpos : 0 < V := lt_of_le_of_ne hV (Ne.symm hV0)
      have h := mul_nonneg (hq (-W / V)) hVpos.le
      have hs : (U + 2 * (-W / V) * W + (-W / V) ^ 2 * V) * V = U * V - W ^ 2 := by
        field_simp [hV0]; ring
      linarith
  rw [← Real.sqrt_sq hW, ← Real.sqrt_mul hU]; exact Real.sqrt_le_sqrt hsq

private lemma bootstrapMultiExpect_abs_mul_le_sqrt {n K : ℕ} (f g : (Fin K → Fin n → Fin n) → ℝ) :
    bootstrapMultiExpect (fun k ↦ |f k * g k|) ≤
      Real.sqrt (bootstrapMultiExpect (fun k ↦ (f k) ^ 2)) *
        Real.sqrt (bootstrapMultiExpect (fun k ↦ (g k) ^ 2)) := by
  refine le_sqrt_mul_sqrt_of_quad (scaleFluct_bootstrapMultiExpect_nonneg fun k ↦ sq_nonneg (f k))
    (scaleFluct_bootstrapMultiExpect_nonneg fun k ↦ sq_nonneg (g k))
    (scaleFluct_bootstrapMultiExpect_nonneg fun k ↦ abs_nonneg (f k * g k)) fun t ↦ ?_
  have h0 := scaleFluct_bootstrapMultiExpect_nonneg fun k ↦ sq_nonneg (|f k| + t * |g k|)
  have hexp : (fun k ↦ (|f k| + t * |g k|) ^ 2) =
      fun k ↦ ((f k) ^ 2 + 2 * t * |f k * g k|) + t ^ 2 * (g k) ^ 2 := by
    funext k; rw [abs_mul]; linear_combination (sq_abs (f k)) + t ^ 2 * (sq_abs (g k))
  rwa [hexp, bootstrapMultiExpect_add, bootstrapMultiExpect_add,
    bootstrapMultiExpect_const_mul, bootstrapMultiExpect_const_mul] at h0

/-- The pointwise product of two square-integrable measurable functions is integrable. -/
lemma scaleFluct_integrable_mul_of_integrable_sq {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {U V : α → ℝ} (hU : AEStronglyMeasurable U ν) (hV : AEStronglyMeasurable V ν)
    (hU2 : Integrable (fun x ↦ (U x) ^ 2) ν) (hV2 : Integrable (fun x ↦ (V x) ^ 2) ν) :
    Integrable (fun x ↦ U x * V x) ν := by
  refine (scaleFluct_integrable_add_fn hU2 hV2).mono' (hU.mul hV)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  nlinarith [sq_nonneg (|U x| - |V x|), sq_abs (U x), sq_abs (V x)]

private lemma integral_abs_mul_le_sqrt {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {U V : α → ℝ} (hU : AEStronglyMeasurable U ν) (hV : AEStronglyMeasurable V ν)
    (hU2 : Integrable (fun x ↦ (U x) ^ 2) ν) (hV2 : Integrable (fun x ↦ (V x) ^ 2) ν) :
    ∫ x, |U x * V x| ∂ν ≤
      Real.sqrt (∫ x, (U x) ^ 2 ∂ν) * Real.sqrt (∫ x, (V x) ^ 2 ∂ν) := by
  have hUV : Integrable (fun x ↦ |U x * V x|) ν :=
    (scaleFluct_integrable_mul_of_integrable_sq hU hV hU2 hV2).norm
  refine le_sqrt_mul_sqrt_of_quad (integral_nonneg fun _ ↦ sq_nonneg _)
    (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ abs_nonneg _) fun t ↦ ?_
  have h0 : 0 ≤ ∫ x, (|U x| + t * |V x|) ^ 2 ∂ν := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : (fun x ↦ (|U x| + t * |V x|) ^ 2) =
      fun x ↦ ((U x) ^ 2 + 2 * t * |U x * V x|) + t ^ 2 * (V x) ^ 2 := by
    funext x; rw [abs_mul]; linear_combination (sq_abs (U x)) + t ^ 2 * (sq_abs (V x))
  rwa [hexp, integral_add (scaleFluct_integrable_add_fn hU2 (hUV.const_mul _)) (hV2.const_mul _),
    integral_add hU2 (hUV.const_mul _), integral_const_mul, integral_const_mul] at h0

private lemma scaleFluct_abs_bootstrapMultiExpect_le {n K : ℕ}
    (g : (Fin K → Fin n → Fin n) → ℝ) :
    |bootstrapMultiExpect g| ≤ bootstrapMultiExpect (fun k ↦ |g k|) := by
  rw [bootstrapMultiExpect_def, bootstrapMultiExpect_def, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)

/-- Integrability of the conditional $K$-resample expectation of a product from squared
integrability of both factors. -/
lemma integrable_bootstrapMultiExpect_mul_of_sq {d n K : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {Φ Ψ : (Fin n → EuclideanSpace ℝ (Fin d)) → (Fin K → Fin n → Fin n) → ℝ}
    (hΦ_cont : ∀ k, Continuous (fun x ↦ Φ x k)) (hΨ_cont : ∀ k, Continuous (fun x ↦ Ψ x k))
    (hΦ2 : Integrable (fun x ↦ bootstrapMultiExpect (fun k ↦ (Φ x k) ^ 2)) (sampleLaw μ n))
    (hΨ2 : Integrable (fun x ↦ bootstrapMultiExpect (fun k ↦ (Ψ x k) ^ 2)) (sampleLaw μ n)) :
    Integrable (fun x ↦ bootstrapMultiExpect (fun k ↦ Φ x k * Ψ x k)) (sampleLaw μ n) := by
  refine (scaleFluct_integrable_add_fn hΦ2 hΨ2).mono'
    (continuous_bootstrapMultiExpect fun k ↦ (hΦ_cont k).mul (hΨ_cont k)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  have habs := scaleFluct_abs_bootstrapMultiExpect_le (fun k ↦ Φ x k * Ψ x k)
  have hmono : bootstrapMultiExpect (fun k ↦ |Φ x k * Ψ x k|) ≤
      bootstrapMultiExpect (fun k ↦ (Φ x k) ^ 2 + (Ψ x k) ^ 2) :=
    bootstrapMultiExpect_mono fun k ↦ by
      rw [abs_mul]; nlinarith [sq_nonneg (|Φ x k| - |Ψ x k|), sq_abs (Φ x k), sq_abs (Ψ x k)]
  rw [bootstrapMultiExpect_add] at hmono; exact habs.trans hmono

/-- Joint Cauchy–Schwarz inequality across `sampleLaw μ n` and `bootstrapMultiExpect` for
absolute products. -/
lemma jointExpect_abs_mul_le_sqrt {d n K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    {Φ Ψ : (Fin n → EuclideanSpace ℝ (Fin d)) → (Fin K → Fin n → Fin n) → ℝ}
    (hΦ_cont : ∀ k, Continuous (fun x ↦ Φ x k)) (hΨ_cont : ∀ k, Continuous (fun x ↦ Ψ x k))
    (hΦ2 : Integrable (fun x ↦ bootstrapMultiExpect (fun k ↦ (Φ x k) ^ 2)) (sampleLaw μ n))
    (hΨ2 : Integrable (fun x ↦ bootstrapMultiExpect (fun k ↦ (Ψ x k) ^ 2)) (sampleLaw μ n)) :
    jointExpect μ (fun x k ↦ |Φ x k * Ψ x k|) ≤
      Real.sqrt (jointExpect μ (fun x k ↦ (Φ x k) ^ 2)) *
        Real.sqrt (jointExpect μ (fun x k ↦ (Ψ x k) ^ 2)) := by
  let U := fun x ↦ Real.sqrt (bootstrapMultiExpect (fun k ↦ (Φ x k) ^ 2))
  let V := fun x ↦ Real.sqrt (bootstrapMultiExpect (fun k ↦ (Ψ x k) ^ 2))
  have hU_cont : Continuous U :=
    Real.continuous_sqrt.comp (continuous_bootstrapMultiExpect fun k ↦ (hΦ_cont k).pow 2)
  have hV_cont : Continuous V :=
    Real.continuous_sqrt.comp (continuous_bootstrapMultiExpect fun k ↦ (hΨ_cont k).pow 2)
  have hU_sq : (fun x ↦ (U x) ^ 2) = fun x ↦ bootstrapMultiExpect (fun k ↦ (Φ x k) ^ 2) :=
    funext fun x ↦ Real.sq_sqrt (scaleFluct_bootstrapMultiExpect_nonneg fun k ↦ sq_nonneg (Φ x k))
  have hV_sq : (fun x ↦ (V x) ^ 2) = fun x ↦ bootstrapMultiExpect (fun k ↦ (Ψ x k) ^ 2) :=
    funext fun x ↦ Real.sq_sqrt (scaleFluct_bootstrapMultiExpect_nonneg fun k ↦ sq_nonneg (Ψ x k))
  have hU2 : Integrable (fun x ↦ (U x) ^ 2) (sampleLaw μ n) := hU_sq.symm ▸ hΦ2
  have hV2 : Integrable (fun x ↦ (V x) ^ 2) (sampleLaw μ n) := hV_sq.symm ▸ hΨ2
  have hUV_int := (scaleFluct_integrable_mul_of_integrable_sq hU_cont.aestronglyMeasurable
    hV_cont.aestronglyMeasurable hU2 hV2).norm
  have hpt : ∀ x, bootstrapMultiExpect (fun k ↦ |Φ x k * Ψ x k|) ≤ |U x * V x| := fun x ↦ by
    dsimp [U, V]
    rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    exact bootstrapMultiExpect_abs_mul_le_sqrt (Φ x) (Ψ x)
  have hLHS_int : Integrable (fun x ↦ bootstrapMultiExpect (fun k ↦ |Φ x k * Ψ x k|))
      (sampleLaw μ n) := by
    simp_rw [abs_mul]
    exact integrable_bootstrapMultiExpect_mul_of_sq (fun k ↦ (hΦ_cont k).abs)
      (fun k ↦ (hΨ_cont k).abs) (by simpa only [sq_abs] using hΦ2)
      (by simpa only [sq_abs] using hΨ2)
  rw [jointExpect_def, jointExpect_def, jointExpect_def, ← hU_sq, ← hV_sq]
  exact (integral_mono hLHS_int hUV_int hpt).trans
    (integral_abs_mul_le_sqrt hU_cont.aestronglyMeasurable hV_cont.aestronglyMeasurable hU2 hV2)

/-- Joint Cauchy–Schwarz upper bound on `|jointExpect μ (fun x k ↦ Φ x k * Ψ x k)|` from
squared expectations. -/
lemma abs_jointExpect_mul_le_sqrt {d n K : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    {Φ Ψ : (Fin n → EuclideanSpace ℝ (Fin d)) → (Fin K → Fin n → Fin n) → ℝ}
    (hΦ_cont : ∀ k, Continuous (fun x ↦ Φ x k)) (hΨ_cont : ∀ k, Continuous (fun x ↦ Ψ x k))
    (hΦ2 : Integrable (fun x ↦ bootstrapMultiExpect (fun k ↦ (Φ x k) ^ 2)) (sampleLaw μ n))
    (hΨ2 : Integrable (fun x ↦ bootstrapMultiExpect (fun k ↦ (Ψ x k) ^ 2)) (sampleLaw μ n)) :
    |jointExpect μ (fun x k ↦ Φ x k * Ψ x k)| ≤
      Real.sqrt (jointExpect μ (fun x k ↦ (Φ x k) ^ 2)) *
        Real.sqrt (jointExpect μ (fun x k ↦ (Ψ x k) ^ 2)) := by
  have hint_prod := integrable_bootstrapMultiExpect_mul_of_sq hΦ_cont hΨ_cont hΦ2 hΨ2
  have hint_abs : Integrable (fun x ↦ bootstrapMultiExpect (fun k ↦ |Φ x k * Ψ x k|))
      (sampleLaw μ n) := by
    simp_rw [abs_mul]
    exact integrable_bootstrapMultiExpect_mul_of_sq (fun k ↦ (hΦ_cont k).abs)
      (fun k ↦ (hΨ_cont k).abs) (by simpa only [sq_abs] using hΦ2)
      (by simpa only [sq_abs] using hΨ2)
  have hle : |jointExpect μ (fun x k ↦ Φ x k * Ψ x k)| ≤
      jointExpect μ (fun x k ↦ |Φ x k * Ψ x k|) := by
    rw [jointExpect_def, jointExpect_def]
    refine abs_integral_le_integral_abs.trans (integral_mono hint_prod.abs hint_abs fun x ↦ ?_)
    exact scaleFluct_abs_bootstrapMultiExpect_le (fun k ↦ Φ x k * Ψ x k)
  exact hle.trans (jointExpect_abs_mul_le_sqrt μ hΦ_cont hΨ_cont hΦ2 hΨ2)

private lemma continuous_bootstrapExpect_triple {d n : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : Continuous F) :
    Continuous (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ F (sampleAvg x)) ∧
    Continuous (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ F (bootstrapMean x k₀))) ∧
    Continuous (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 2)) :=
  ⟨hF.comp continuous_sampleAvg,
    continuous_bootstrapSingleExpect fun k₀ ↦ hF.comp (continuous_bootstrapMean k₀),
    continuous_bootstrapSingleExpect fun k₀ ↦ (hF.comp (continuous_bootstrapMean k₀)).pow 2⟩

private lemma bootstrapSingleExpect_F_sq_ne_zero {d n : ℕ} (hn : 1 ≤ n)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hpos : HasPositiveLowerBound F)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 2) ≠ 0 := by
  rcases (hasPositiveLowerBound_iff F).mp hpos with ⟨B, hB, hFB⟩
  exact ((sq_pos_of_pos hB).trans_le (bootstrapSingleExpect_F_sq_ge hn hB hFB x)).ne'

/-- Continuity of `expectedScaleC F` when `1 ≤ n`, `F` is continuous, and `F` has a positive
lower bound. -/
lemma scaleFluct_continuous_expectedScaleC {d n : ℕ} (hn : 1 ≤ n)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : Continuous F) (hpos : HasPositiveLowerBound F) :
    Continuous (expectedScaleC (n := n) F) := by
  rcases continuous_bootstrapExpect_triple (n := n) hF with ⟨hFbar, hE1, hE2⟩
  have hfun : expectedScaleC (n := n) F = fun x ↦
      ((F (sampleAvg x) *
          bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ F (bootstrapMean x k₀))) /
        bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 2) - 1) *
      F (sampleAvg x) := funext fun x ↦ by rw [expectedScaleC_def, expectedScaleS_def]
  rw [hfun]; exact ((((hFbar.mul hE1).div hE2 (bootstrapSingleExpect_F_sq_ne_zero hn hpos)).sub
    continuous_const).mul hFbar)

/-- Continuity of `fun x ↦ scaleDelta1 F x k` when `1 ≤ n`, `F` is continuous, and `F` has a
positive lower bound. -/
lemma continuous_scaleDelta1 {d n K : ℕ} (hn : 1 ≤ n) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : Continuous F) (hpos : HasPositiveLowerBound F) (k : Fin K → Fin n → Fin n) :
    Continuous (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ scaleDelta1 F x k) := by
  rcases continuous_bootstrapExpect_triple (n := n) hF with ⟨hFbar, hE1, hE2⟩
  simp_rw [scaleDelta1_def]
  exact (((hFbar.pow 2).mul
    (((continuous_scalingS1 hF k).mul hE2).sub ((continuous_scalingS2 hF k).mul hE1))).div
    (hE2.pow 2) fun x ↦ pow_ne_zero 2 (bootstrapSingleExpect_F_sq_ne_zero hn hpos x))

/-- Continuity of `fun x ↦ scaleDelta2 F x k` when `1 ≤ n`, `1 ≤ K`, `F` is continuous, and `F`
has a positive lower bound. -/
lemma scaleFluct_continuous_scaleDelta2 {d n K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : Continuous F) (hpos : HasPositiveLowerBound F)
    (k : Fin K → Fin n → Fin n) :
    Continuous (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ scaleDelta2 F x k) := by
  rcases (hasPositiveLowerBound_iff F).mp hpos with ⟨B, hB, hFB⟩
  rcases continuous_bootstrapExpect_triple (n := n) hF with ⟨hFbar, hE1, hE2⟩
  simp_rw [scaleDelta2_def]
  exact (((((hFbar.pow 2).mul
    (((continuous_scalingS1 hF k).mul hE2).sub ((continuous_scalingS2 hF k).mul hE1))).mul
      (continuous_scalingS2 hF k)).neg).div
    ((hE2.add (continuous_scalingS2 hF k)).mul (hE2.pow 2)) fun x ↦ mul_ne_zero
      ((sq_pos_of_pos hB).trans_le (bootstrapSingleExpect_F_sq_add_scalingS2_ge hK hB hFB x k)).ne'
      (pow_ne_zero 2 (bootstrapSingleExpect_F_sq_ne_zero hn hpos x)))

/-- Auxiliary sample-dependent scaling factor bounding the numerators of $\delta_1^2$ and
$\delta_2^2$. -/
noncomputable def scaleFactorG {d n : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (F (sampleAvg x)) ^ 4 *
      (bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 2)) ^ 2 +
    (F (sampleAvg x)) ^ 4 *
      (bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ F (bootstrapMean x k₀))) ^ 2

/-- Defining formula for `scaleFactorG`. -/
lemma scaleFactorG_def {d n : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    scaleFactorG F x =
      (F (sampleAvg x)) ^ 4 *
          (bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 2)) ^ 2 +
        (F (sampleAvg x)) ^ 4 *
          (bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ F (bootstrapMean x k₀))) ^ 2 := by
  rfl

/-- Nonnegativity of `scaleFactorG F x`. -/
lemma scaleFactorG_nonneg {d n : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) : 0 ≤ scaleFactorG F x := by
  dsimp [scaleFactorG]; positivity

/-- Continuity of `scaleFactorG F` when `F` is continuous. -/
lemma continuous_scaleFactorG {d n : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : Continuous F) :
    Continuous (scaleFactorG (n := n) F) := by
  have h0 := (hF.comp (continuous_sampleAvg (d := d) (n := n))).pow 4
  have h1 := (continuous_bootstrapSingleExpect
    fun k₀ : Fin n → Fin n ↦ (hF.comp (continuous_bootstrapMean k₀)).pow 2).pow 2
  have h2 := (continuous_bootstrapSingleExpect
    fun k₀ : Fin n → Fin n ↦ hF.comp (continuous_bootstrapMean k₀)).pow 2
  exact (h0.mul h1).add (h0.mul h2)

/-- Pointwise upper bound on `(scaleFactorG F x) ^ 2` in terms of `16`th and `8`th powers of
plug-in and single-bootstrap functional evaluations when `1 ≤ n`. -/
lemma scaleFactorG_sq_le {d n : ℕ} (hn : 1 ≤ n) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    (scaleFactorG F x) ^ 2 ≤
      2 * (F (sampleAvg x)) ^ 16 +
        bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 16) +
        bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 8) := by
  let Fbar := F (sampleAvg x)
  let E₁ := bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ F (bootstrapMean x k₀))
  let E₂ := bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 2)
  have hE1_8 : E₁ ^ 8 ≤
      bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 8) := by
    simpa only [show (2 ^ 3 : ℕ) = 8 by rfl] using
      scaleFluct_bootstrapSingleExpect_pow_two_pow_le hn 3
        (fun k₀ : Fin n → Fin n ↦ F (bootstrapMean x k₀))
  have hE2_8 : E₂ ^ 8 ≤
      bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 16) := by
    have h := scaleFluct_bootstrapSingleExpect_pow_two_pow_le hn 3
      (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 2)
    simpa only [show (2 ^ 3 : ℕ) = 8 by rfl, ← pow_mul] using h
  have hsq : (Fbar ^ 4 * E₂ ^ 2 + Fbar ^ 4 * E₁ ^ 2) ^ 2 ≤ 2 * Fbar ^ 16 + E₂ ^ 8 + E₁ ^ 8 := by
    nlinarith [sq_nonneg (Fbar ^ 4 * E₂ ^ 2 - Fbar ^ 4 * E₁ ^ 2),
      sq_nonneg (Fbar ^ 8 - E₂ ^ 4), sq_nonneg (Fbar ^ 8 - E₁ ^ 4)]
  change (Fbar ^ 4 * E₂ ^ 2 + Fbar ^ 4 * E₁ ^ 2) ^ 2 ≤ _; linarith

/-- Integrability of `(scaleFactorG F x) ^ 2` under `sampleLaw μ n` when `1 ≤ n`, `F` has
bounded fourth derivative, and `μ` has finite moments of all orders. -/
lemma integrable_scaleFactorG_sq {d n : ℕ} (hn : 1 ≤ n)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : HasBoundedFourthDeriv F)
    (hμ : HasFiniteMomentsAllOrders μ) :
    Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ (scaleFactorG F x) ^ 2)
      (sampleLaw μ n) := by
  have hF_cont : Continuous F := ((hasBoundedFourthDeriv_iff F).mp hF).1.continuous
  refine (scaleFluct_integrable_add_fn (scaleFluct_integrable_add_fn
      ((integrable_F_sampleAvg_pow (n := n) hF hμ 16).const_mul 2)
      (integrable_bootstrapSingleExpect_F_pow (n := n) hF hμ 16))
    (integrable_bootstrapSingleExpect_F_pow (n := n) hF hμ 8)).mono'
    ((continuous_scaleFactorG hF_cont).pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact scaleFactorG_sq_le hn F x)

end Papers.arxiv_2208_07996

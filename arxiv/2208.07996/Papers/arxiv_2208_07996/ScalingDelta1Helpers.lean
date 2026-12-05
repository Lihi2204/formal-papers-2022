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

public import Papers.arxiv_2208_07996.ScalingFluctuations
public import Papers.arxiv_2208_07996.EmpiricalMoments

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Elementary Inequalities, Integrability, and Moment Helpers for Scaling Fluctuations

This module formalizes elementary polynomial inequalities, Cauchy-Schwarz and Jensen moment
bounds, integrability criteria under `HasBoundedFourthDeriv` and `HasFiniteMomentsAllOrders`,
and continuity helpers supporting the decomposition $\delta_1^2 = \alpha + \beta$ and remainder
bounds for the first-order bootstrap scaling fluctuation $\delta_1$, proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2208_07996.abs_pow_two_mul`, `Papers.arxiv_2208_07996.add_sq_le`:
  elementary even-power absolute value and quadratic sum inequalities.
- `Papers.arxiv_2208_07996.jointSingleExpect_abs_mul_le_sqrt`:
  joint Cauchy-Schwarz inequality across `sampleLaw` and `bootstrapSingleExpect`.
- `Papers.arxiv_2208_07996.bootstrapSingleExpect_pow_two_pow_le`:
  dyadic Jensen inequality for `bootstrapSingleExpect`.
- `Papers.arxiv_2208_07996.sampleAvg_sub_xStar_pow_two_mul_bound`,
  `Papers.arxiv_2208_07996.bootstrap_diff_pow_two_mul_bound`:
  even-order moment bounds for $\|\bar{\mathbf{x}} - \mathbf{x}^*\|^{2m}$ and
  $\|\tilde{\mathbf{x}} - \bar{\mathbf{x}}\|^{2m}$.
- `Papers.arxiv_2208_07996.integrable_bootstrapSingleExpect_F_pow_two_pow`:
  integrability of dyadic powers of single-bootstrap moments of $F(\tilde{\mathbf{x}})$.

## Source correspondence

Source: `main.tex` (`arXiv:2208.07996v2`).

- `\label{eqn:est_delta1_2}` (§7.2.4, lines 1359–1446): supporting inequalities and moment
  helpers.
-/

public section

namespace Papers.arxiv_2208_07996

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix InnerProductSpace

/-! ### Section 1: Elementary Inequalities, Integrability, and Moment Helpers -/

/-- Pointwise sum of two integrable real-valued functions is integrable. -/
lemma scaleDelta_integrable_add_fn {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f g : α → ℝ} (hf : Integrable f ν) (hg : Integrable g ν) :
    Integrable (fun x ↦ f x + g x) ν :=
  hf.add hg

private lemma abs_add_three_le (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| := by
  linarith [abs_add_le (a + b) c, abs_add_le a b]

/-- Power bound $(a + b)^k \le 2^k (a^k + b^k)$ for nonnegative reals. -/
lemma add_pow_le_two_pow_mul_add_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    (a + b) ^ k ≤ (2 : ℝ) ^ k * (a ^ k + b ^ k) := by
  have hab : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  have h1 : (a + b) ^ k ≤ (2 * max a b) ^ k := pow_le_pow_left₀ (by linarith) hab k
  have h2 : (max a b) ^ k ≤ a ^ k + b ^ k := by
    rcases le_total a b with hle | hle
    · rw [max_eq_right hle]; linarith [pow_nonneg ha k]
    · rw [max_eq_left hle]; linarith [pow_nonneg hb k]
  rw [mul_pow] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))

/-- Fourth-power bound $(a + b + c)^4 \le 27 (a^4 + b^4 + c^4)$. -/
lemma add_three_pow_four_le (a b c : ℝ) :
    (a + b + c) ^ 4 ≤ 27 * (a ^ 4 + b ^ 4 + c ^ 4) := by
  have h1 : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  have h2 : ((a + b + c) ^ 2) ^ 2 ≤ (3 * (a ^ 2 + b ^ 2 + c ^ 2)) ^ 2 :=
    pow_le_pow_left₀ (sq_nonneg _) h1 2
  have h3 : (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 ≤ 3 * (a ^ 4 + b ^ 4 + c ^ 4) := by
    nlinarith [sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (b ^ 2 - c ^ 2), sq_nonneg (c ^ 2 - a ^ 2)]
  nlinarith [show (a + b + c) ^ 4 = ((a + b + c) ^ 2) ^ 2 by ring]

/-- Fourth-power bound for the sum of five nonnegative real numbers. -/
lemma sum_five_pow_four_le {a b c d e : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) :
    (a + b + c + d + e) ^ 4 ≤ 4096 * (a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4 + e ^ 4) := by
  have h1 : ((a + b + c) + (d + e)) ^ 4 ≤ 16 * ((a + b + c) ^ 4 + (d + e) ^ 4) := by
    simpa only [show (2 : ℝ) ^ 4 = 16 by norm_num] using
      add_pow_le_two_pow_mul_add_pow (by linarith) (by linarith) 4
  have h2 : ((a + b) + c) ^ 4 ≤ 16 * ((a + b) ^ 4 + c ^ 4) := by
    simpa only [show (2 : ℝ) ^ 4 = 16 by norm_num] using
      add_pow_le_two_pow_mul_add_pow (by linarith) hc 4
  have h3 : (a + b) ^ 4 ≤ 16 * (a ^ 4 + b ^ 4) := by
    simpa only [show (2 : ℝ) ^ 4 = 16 by norm_num] using add_pow_le_two_pow_mul_add_pow ha hb 4
  have h4 : (d + e) ^ 4 ≤ 16 * (d ^ 4 + e ^ 4) := by
    simpa only [show (2 : ℝ) ^ 4 = 16 by norm_num] using add_pow_le_two_pow_mul_add_pow hd he 4
  have hc4 : 0 ≤ c ^ 4 := pow_nonneg hc 4
  have hd4 : 0 ≤ d ^ 4 := pow_nonneg hd 4
  have he4 : 0 ≤ e ^ 4 := pow_nonneg he 4
  rw [show a + b + c + d + e = (a + b + c) + (d + e) by ring]
  linarith

/-- Monotonicity envelope $u^j \le 1 + u^m$ for $u \ge 0$ and $j \le m$. -/
lemma scaleDelta_pow_le_one_add_pow {u : ℝ} (hu : 0 ≤ u) {j m : ℕ} (hjm : j ≤ m) :
    u ^ j ≤ 1 + u ^ m := by
  rcases le_total u 1 with h1 | h1
  · have hj := pow_le_pow_left₀ hu h1 j
    rw [one_pow] at hj
    linarith [pow_nonneg hu m]
  · linarith [pow_le_pow_right₀ h1 hjm]

/-- Mixed power bound $u^a v^b \le u^{a+b} + v^{a+b}$ for nonnegative reals. -/
lemma scaleDelta_pow_mul_pow_le_add_pow {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (a b : ℕ) :
    u ^ a * v ^ b ≤ u ^ (a + b) + v ^ (a + b) := by
  rcases le_total u v with hle | hle
  · have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu hle a) (pow_nonneg hv b)
    rw [← pow_add] at h
    linarith [pow_nonneg hu (a + b)]
  · have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv hle b) (pow_nonneg hu a)
    rw [← pow_add] at h
    linarith [pow_nonneg hv (a + b)]

/-- Even power of an absolute value equals the corresponding even power. -/
lemma abs_pow_two_mul (a : ℝ) (m : ℕ) : |a| ^ (2 * m) = a ^ (2 * m) := by
  rw [pow_mul, sq_abs, ← pow_mul]

/-- Elementary quadratic bound $(a + b)^2 \le 2 a^2 + 2 b^2$. -/
lemma add_sq_le (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

/-- Squared difference bound $(a^4 - b^4)^2 \le 8 (a - b)^2 (a^6 + b^6)$. -/
lemma pow_four_sub_pow_four_sq_le (a b : ℝ) :
    (a ^ 4 - b ^ 4) ^ 2 ≤ 8 * (a - b) ^ 2 * (a ^ 6 + b ^ 6) := by
  have hfac : a ^ 4 - b ^ 4 = (a - b) * (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) := by ring
  have hcubic : (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) ^ 2 ≤ 8 * (a ^ 6 + b ^ 6) := by
    have hdiff : |a| ^ 3 + |a| ^ 2 * |b| + |a| * |b| ^ 2 + |b| ^ 3 ≤
        2 * (|a| ^ 3 + |b| ^ 3) := by
      have h1 : 0 ≤ (|a| - |b|) ^ 2 * (|a| + |b|) :=
        mul_nonneg (sq_nonneg _) (add_nonneg (abs_nonneg a) (abs_nonneg b))
      linarith
    have hsq1 : (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) ^ 2 ≤
        (2 * (|a| ^ 3 + |b| ^ 3)) ^ 2 := by
      rw [← sq_abs (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3)]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      have htri1 := abs_add_three_le (a ^ 3) (a ^ 2 * b) (a * b ^ 2)
      have htri2 := abs_add_le (a ^ 3 + a ^ 2 * b + a * b ^ 2) (b ^ 3)
      simp only [abs_pow, abs_mul] at htri1 htri2
      linarith
    have ha6 : (|a| ^ 3) ^ 2 = a ^ 6 := by
      rw [← pow_mul, show 3 * 2 = 2 * 3 by rfl, pow_mul, sq_abs, ← pow_mul]
    have hb6 : (|b| ^ 3) ^ 2 = b ^ 6 := by
      rw [← pow_mul, show 3 * 2 = 2 * 3 by rfl, pow_mul, sq_abs, ← pow_mul]
    have hsq2 : (2 * (|a| ^ 3 + |b| ^ 3)) ^ 2 ≤ 8 * (a ^ 6 + b ^ 6) := by
      nlinarith [sq_nonneg (|a| ^ 3 - |b| ^ 3)]
    exact hsq1.trans hsq2
  rw [hfac, mul_pow]
  calc (a - b) ^ 2 * (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) ^ 2
      ≤ (a - b) ^ 2 * (8 * (a ^ 6 + b ^ 6)) := mul_le_mul_of_nonneg_left hcubic (sq_nonneg _)
    _ = 8 * (a - b) ^ 2 * (a ^ 6 + b ^ 6) := by ring

/-- Fourth-power difference bound $(a - b)^4 \le 8 (a^4 + b^4)$. -/
lemma sub_pow_four_le (a b : ℝ) : (a - b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
  have h1 : (a - b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a + b)]
  have h2 : ((a - b) ^ 2) ^ 2 ≤ (2 * (a ^ 2 + b ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
  nlinarith [sq_nonneg (a ^ 2 - b ^ 2), show (a - b) ^ 4 = ((a - b) ^ 2) ^ 2 by ring]

private lemma le_sqrt_mul_sqrt_of_quad {U V W : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W)
    (hq : ∀ t : ℝ, 0 ≤ U + 2 * t * W + t ^ 2 * V) :
    W ≤ Real.sqrt U * Real.sqrt V := by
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
  rw [← Real.sqrt_sq hW, ← Real.sqrt_mul hU]
  exact Real.sqrt_le_sqrt hsq

/-- Product of two square-integrable real-valued functions is integrable. -/
lemma scaleDelta_integrable_mul_of_integrable_sq {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {U V : α → ℝ} (hU : AEStronglyMeasurable U ν) (hV : AEStronglyMeasurable V ν)
    (hU2 : Integrable (fun x ↦ (U x) ^ 2) ν) (hV2 : Integrable (fun x ↦ (V x) ^ 2) ν) :
    Integrable (fun x ↦ U x * V x) ν := by
  refine (scaleDelta_integrable_add_fn hU2 hV2).mono' (hU.mul hV)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  nlinarith [sq_nonneg (|U x| - |V x|), sq_abs (U x), sq_abs (V x)]

/-- Cauchy-Schwarz inequality for the integral of the absolute product of two $L^2$
functions. -/
lemma integral_abs_mul_le_sqrt {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {U V : α → ℝ} (hU : AEStronglyMeasurable U ν) (hV : AEStronglyMeasurable V ν)
    (hU2 : Integrable (fun x ↦ (U x) ^ 2) ν) (hV2 : Integrable (fun x ↦ (V x) ^ 2) ν) :
    ∫ x, |U x * V x| ∂ν ≤
      Real.sqrt (∫ x, (U x) ^ 2 ∂ν) * Real.sqrt (∫ x, (V x) ^ 2 ∂ν) := by
  have hUV : Integrable (fun x ↦ |U x * V x|) ν :=
    (scaleDelta_integrable_mul_of_integrable_sq hU hV hU2 hV2).norm
  refine le_sqrt_mul_sqrt_of_quad (integral_nonneg fun _ ↦ sq_nonneg _)
    (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ abs_nonneg _) fun t ↦ ?_
  have h0 : 0 ≤ ∫ x, (|U x| + t * |V x|) ^ 2 ∂ν := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : (fun x ↦ (|U x| + t * |V x|) ^ 2) =
      fun x ↦ ((U x) ^ 2 + 2 * t * |U x * V x|) + t ^ 2 * (V x) ^ 2 := by
    funext x; rw [abs_mul]; linear_combination (sq_abs (U x)) + t ^ 2 * (sq_abs (V x))
  rwa [hexp, integral_add (scaleDelta_integrable_add_fn hU2 (hUV.const_mul _)) (hV2.const_mul _),
    integral_add hU2 (hUV.const_mul _), integral_const_mul, integral_const_mul] at h0

private lemma bootstrapSingleExpect_abs_mul_le_sqrt {n m : ℕ}
    (f g : (Fin m → Fin n) → ℝ) :
    bootstrapSingleExpect (fun k₀ ↦ |f k₀ * g k₀|) ≤
      Real.sqrt (bootstrapSingleExpect (fun k₀ ↦ (f k₀) ^ 2)) *
        Real.sqrt (bootstrapSingleExpect (fun k₀ ↦ (g k₀) ^ 2)) := by
  refine le_sqrt_mul_sqrt_of_quad
    (by rw [bootstrapSingleExpect_def]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (by rw [bootstrapSingleExpect_def]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (by rw [bootstrapSingleExpect_def]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) fun t ↦ ?_
  have h0 : 0 ≤ bootstrapSingleExpect (fun k₀ ↦ (|f k₀| + t * |g k₀|) ^ 2) := by
    rw [bootstrapSingleExpect_def]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hexp : (fun k₀ ↦ (|f k₀| + t * |g k₀|) ^ 2) =
      fun k₀ ↦ ((f k₀) ^ 2 + 2 * t * |f k₀ * g k₀|) + t ^ 2 * (g k₀) ^ 2 := by
    funext k₀; rw [abs_mul]; linear_combination (sq_abs (f k₀)) + t ^ 2 * (sq_abs (g k₀))
  rwa [hexp, bootstrapSingleExpect_add, bootstrapSingleExpect_add,
    bootstrapSingleExpect_const_mul, bootstrapSingleExpect_const_mul] at h0

/-- Product of two bootstrap-expectation factors is integrable if their squared expectations are
integrable. -/
lemma integrable_bootstrapSingleExpect_mul_of_sq {d n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {Φ Ψ : (Fin n → EuclideanSpace ℝ (Fin d)) → (Fin n → Fin n) → ℝ}
    (hΦ_cont : ∀ k₀, Continuous (fun x ↦ Φ x k₀))
    (hΨ_cont : ∀ k₀, Continuous (fun x ↦ Ψ x k₀))
    (hΦ2 : Integrable (fun x ↦ bootstrapSingleExpect (fun k₀ ↦ (Φ x k₀) ^ 2)) (sampleLaw μ n))
    (hΨ2 : Integrable (fun x ↦ bootstrapSingleExpect (fun k₀ ↦ (Ψ x k₀) ^ 2)) (sampleLaw μ n)) :
    Integrable (fun x ↦ bootstrapSingleExpect (fun k₀ ↦ Φ x k₀ * Ψ x k₀)) (sampleLaw μ n) := by
  refine (scaleDelta_integrable_add_fn hΦ2 hΨ2).mono'
    (continuous_bootstrapSingleExpect fun k₀ ↦ (hΦ_cont k₀).mul (hΨ_cont k₀)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  have habs : |bootstrapSingleExpect (fun k₀ ↦ Φ x k₀ * Ψ x k₀)| ≤
      bootstrapSingleExpect (fun k₀ ↦ |Φ x k₀ * Ψ x k₀|) := by
    rw [bootstrapSingleExpect_def, bootstrapSingleExpect_def, abs_mul,
      abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
  have hmono : bootstrapSingleExpect (fun k₀ ↦ |Φ x k₀ * Ψ x k₀|) ≤
      bootstrapSingleExpect (fun k₀ ↦ (Φ x k₀) ^ 2 + (Ψ x k₀) ^ 2) :=
    bootstrapSingleExpect_mono fun k₀ ↦ by
      rw [abs_mul]
      nlinarith [sq_nonneg (|Φ x k₀| - |Ψ x k₀|), sq_abs (Φ x k₀), sq_abs (Ψ x k₀)]
  rw [bootstrapSingleExpect_add] at hmono
  exact habs.trans hmono

/-- Joint Cauchy-Schwarz inequality across the sample law and single bootstrap resampling. -/
lemma jointSingleExpect_abs_mul_le_sqrt {d n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    {Φ Ψ : (Fin n → EuclideanSpace ℝ (Fin d)) → (Fin n → Fin n) → ℝ}
    (hΦ_cont : ∀ k₀, Continuous (fun x ↦ Φ x k₀))
    (hΨ_cont : ∀ k₀, Continuous (fun x ↦ Ψ x k₀))
    (hΦ2 : Integrable (fun x ↦ bootstrapSingleExpect (fun k₀ ↦ (Φ x k₀) ^ 2)) (sampleLaw μ n))
    (hΨ2 : Integrable (fun x ↦ bootstrapSingleExpect (fun k₀ ↦ (Ψ x k₀) ^ 2)) (sampleLaw μ n)) :
    ∫ x, bootstrapSingleExpect (fun k₀ ↦ |Φ x k₀ * Ψ x k₀|) ∂sampleLaw μ n ≤
      Real.sqrt (∫ x, bootstrapSingleExpect (fun k₀ ↦ (Φ x k₀) ^ 2) ∂sampleLaw μ n) *
        Real.sqrt (∫ x, bootstrapSingleExpect (fun k₀ ↦ (Ψ x k₀) ^ 2) ∂sampleLaw μ n) := by
  let U := fun x ↦ Real.sqrt (bootstrapSingleExpect (fun k₀ ↦ (Φ x k₀) ^ 2))
  let V := fun x ↦ Real.sqrt (bootstrapSingleExpect (fun k₀ ↦ (Ψ x k₀) ^ 2))
  have hU_cont : Continuous U :=
    Real.continuous_sqrt.comp (continuous_bootstrapSingleExpect fun k₀ ↦ (hΦ_cont k₀).pow 2)
  have hV_cont : Continuous V :=
    Real.continuous_sqrt.comp (continuous_bootstrapSingleExpect fun k₀ ↦ (hΨ_cont k₀).pow 2)
  have hU_sq : (fun x ↦ (U x) ^ 2) = fun x ↦ bootstrapSingleExpect (fun k₀ ↦ (Φ x k₀) ^ 2) := by
    funext x; refine Real.sq_sqrt ?_; rw [bootstrapSingleExpect_def]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hV_sq : (fun x ↦ (V x) ^ 2) = fun x ↦ bootstrapSingleExpect (fun k₀ ↦ (Ψ x k₀) ^ 2) := by
    funext x; refine Real.sq_sqrt ?_; rw [bootstrapSingleExpect_def]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hU2 : Integrable (fun x ↦ (U x) ^ 2) (sampleLaw μ n) := hU_sq.symm ▸ hΦ2
  have hV2 : Integrable (fun x ↦ (V x) ^ 2) (sampleLaw μ n) := hV_sq.symm ▸ hΨ2
  have hUV_int := (scaleDelta_integrable_mul_of_integrable_sq hU_cont.aestronglyMeasurable
    hV_cont.aestronglyMeasurable hU2 hV2).norm
  have hpt : ∀ x, bootstrapSingleExpect (fun k₀ ↦ |Φ x k₀ * Ψ x k₀|) ≤ |U x * V x| := fun x ↦ by
    dsimp [U, V]; rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    exact bootstrapSingleExpect_abs_mul_le_sqrt (Φ x) (Ψ x)
  have hLHS_int : Integrable (fun x ↦ bootstrapSingleExpect (fun k₀ ↦ |Φ x k₀ * Ψ x k₀|))
      (sampleLaw μ n) := by
    simp_rw [abs_mul]
    exact integrable_bootstrapSingleExpect_mul_of_sq (fun k₀ ↦ (hΦ_cont k₀).abs)
      (fun k₀ ↦ (hΨ_cont k₀).abs) (by simpa only [sq_abs] using hΦ2)
      (by simpa only [sq_abs] using hΨ2)
  rw [← hU_sq, ← hV_sq]
  exact (integral_mono hLHS_int hUV_int hpt).trans
    (integral_abs_mul_le_sqrt hU_cont.aestronglyMeasurable hV_cont.aestronglyMeasurable hU2 hV2)

private lemma sq_bootstrapSingleExpect_le {n m : ℕ} (hn : 1 ≤ n) (g : (Fin m → Fin n) → ℝ) :
    (bootstrapSingleExpect g) ^ 2 ≤ bootstrapSingleExpect (fun k₀ ↦ (g k₀) ^ 2) := by
  let μg := bootstrapSingleExpect g
  have h0 : 0 ≤ bootstrapSingleExpect (fun k₀ ↦ (g k₀ - μg) ^ 2) := by
    rw [bootstrapSingleExpect_def]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have heq : bootstrapSingleExpect (fun k₀ ↦ (g k₀) ^ 2) =
      bootstrapSingleExpect (fun k₀ ↦ (g k₀ - μg) ^ 2) + μg ^ 2 := by
    have hpt : (fun k₀ : Fin m → Fin n ↦ (g k₀) ^ 2) = fun k₀ ↦
        ((g k₀ - μg) ^ 2 + 2 * μg * (g k₀ - μg)) + μg ^ 2 := by funext k₀; ring
    rw [hpt, bootstrapSingleExpect_add, bootstrapSingleExpect_add,
      bootstrapSingleExpect_const_mul, bootstrapSingleExpect_sub, bootstrapSingleExpect_const hn,
      sub_self, mul_zero, add_zero, bootstrapSingleExpect_const hn]
  linarith

/-- Jensen's inequality for dyadic powers $2^p$ under `bootstrapSingleExpect`. -/
lemma bootstrapSingleExpect_pow_two_pow_le {n m : ℕ} (hn : 1 ≤ n) :
    ∀ (p : ℕ) (g : (Fin m → Fin n) → ℝ),
      (bootstrapSingleExpect g) ^ (2 ^ p) ≤
        bootstrapSingleExpect (fun k₀ ↦ (g k₀) ^ (2 ^ p))
  | 0, g => by simp
  | p + 1, g => by
    have ih := bootstrapSingleExpect_pow_two_pow_le hn p (fun k₀ ↦ (g k₀) ^ 2)
    calc (bootstrapSingleExpect g) ^ (2 ^ (p + 1))
        = ((bootstrapSingleExpect g) ^ 2) ^ (2 ^ p) := by rw [pow_succ', pow_mul]
      _ ≤ (bootstrapSingleExpect (fun k₀ ↦ (g k₀) ^ 2)) ^ (2 ^ p) :=
          pow_le_pow_left₀ (sq_nonneg _) (sq_bootstrapSingleExpect_le hn g) (2 ^ p)
      _ ≤ bootstrapSingleExpect (fun k₀ ↦ ((g k₀) ^ 2) ^ (2 ^ p)) := ih
      _ = bootstrapSingleExpect (fun k₀ ↦ (g k₀) ^ (2 ^ (p + 1))) := by
          simp_rw [← pow_mul, ← pow_succ']

/-- Second-moment Jensen inequality $(\mathbb{E}[g])^2 \le \mathbb{E}[g^2]$ under
`bootstrapMultiExpect`. -/
lemma scaleDelta_sq_bootstrapMultiExpect_le {n K : ℕ} (g : (Fin K → Fin n → Fin n) → ℝ) :
    (bootstrapMultiExpect g) ^ 2 ≤ bootstrapMultiExpect (fun k ↦ (g k) ^ 2) := by
  let μg := bootstrapMultiExpect g
  have hpt : (fun k : Fin K → Fin n → Fin n ↦ (g k) ^ 2) =
      fun k ↦ ((g k - μg) ^ 2 + 2 * μg * (g k - μg)) + μg ^ 2 := by funext k; ring
  have heq : bootstrapMultiExpect (fun k ↦ (g k) ^ 2) =
      bootstrapMultiExpect (fun k ↦ (g k - μg) ^ 2) + μg ^ 2 := by
    rw [hpt, bootstrapMultiExpect_add, bootstrapMultiExpect_add, bootstrapMultiExpect_const_mul,
      bootstrapMultiExpect_sub, bootstrapMultiExpect_const, sub_self, mul_zero, add_zero,
      bootstrapMultiExpect_const]
  have h0 : 0 ≤ bootstrapMultiExpect (fun k ↦ (g k - μg) ^ 2) := by
    rw [bootstrapMultiExpect_def]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

/-- Cross-coordinate centered products are integrable under `HasFiniteMomentsAllOrders`. -/
lemma integrable_sub_xStar_mul_allOrders {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsAllOrders μ) (a b : Fin d) :
    Integrable
      (fun z : EuclideanSpace ℝ (Fin d) ↦ (z a - xStar μ a) * (z b - xStar μ b)) μ := by
  refine (hμ.integrable_norm_sub_xStar_pow 2).mono'
    ((((EuclideanSpace.proj a).continuous.sub continuous_const).mul
      ((EuclideanSpace.proj b).continuous.sub continuous_const)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, sq]
  have ha : |z a - xStar μ a| ≤ ‖z - xStar μ‖ := by
    simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (z - xStar μ) a
  have hb : |z b - xStar μ b| ≤ ‖z - xStar μ‖ := by
    simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (z - xStar μ) b
  exact mul_le_mul ha hb (abs_nonneg _) (norm_nonneg _)

/-- Even-order sample-average deviation moment bound $\mathbb{E}[\|\bar{\mathbf{x}} -
\mathbf{x}^*\|^{2m}] \le C n^{-m}$. -/
lemma sampleAvg_sub_xStar_pow_two_mul_bound {d m : ℕ} (hm : 1 ≤ m)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsAllOrders μ) :
    ∃ C ≥ (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      ∫ x : Fin n → EuclideanSpace ℝ (Fin d),
        ‖sampleAvg x - xStar μ‖ ^ (2 * m) ∂sampleLaw μ n ≤ C / (n : ℝ) ^ m := by
  obtain ⟨C, hC0, hC⟩ := moments_bound_allOrders (k := 2 * m) (by omega) μ hμ
  refine ⟨C, hC0, fun n hn ↦ ?_⟩
  have h := (hC n hn ⟨0, hn⟩).2.2
  have hrpow : (n : ℝ) ^ (((2 * m : ℕ) : ℝ) / 2) = (n : ℝ) ^ m := by
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_left₀ _ two_ne_zero, Real.rpow_natCast]
  rwa [hrpow] at h

/-- Even-order bootstrap-deviation moment bound $\mathbb{E}[\|\tilde{\mathbf{x}} -
\bar{\mathbf{x}}\|^{2m}] \le C n^{-m}$. -/
lemma bootstrap_diff_pow_two_mul_bound {d m : ℕ} (hm : 1 ≤ m)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsAllOrders μ) :
    ∃ C ≥ (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      ∫ x : Fin n → EuclideanSpace ℝ (Fin d),
        bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦
          ‖bootstrapMean x k₀ - sampleAvg x‖ ^ (2 * m)) ∂sampleLaw μ n ≤
        C / (n : ℝ) ^ m := by
  obtain ⟨C, hC0, hC⟩ := bootstrap_diff_moments_bound_allOrders (k := 2 * m) (by omega) μ hμ
  refine ⟨C, hC0, fun n hn ↦ ?_⟩
  have h := hC n hn
  have hrpow : (n : ℝ) ^ (((2 * m : ℕ) : ℝ) / 2) = (n : ℝ) ^ m := by
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_left₀ _ two_ne_zero, Real.rpow_natCast]
  rwa [hrpow] at h

/-- Continuity of the conditional first and second bootstrap moments of $F(\tilde{\mathbf{x}})$. -/
lemma continuous_bootstrapExpect_pair {d n : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : Continuous F) :
    Continuous (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ F (bootstrapMean x k₀))) ∧
    Continuous (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 2)) :=
  ⟨continuous_bootstrapSingleExpect fun k₀ ↦ hF.comp (continuous_bootstrapMean k₀),
    continuous_bootstrapSingleExpect fun k₀ ↦ (hF.comp (continuous_bootstrapMean k₀)).pow 2⟩

/-- Dyadic Jensen upper bound for powers of single-bootstrap moments of
$F(\tilde{\mathbf{x}})$. -/
lemma bootstrapSingleExpect_F_pow_two_pow_abs_le {d n : ℕ} (hn : 1 ≤ n) (q p : ℕ)
    (hp : 1 ≤ p) (F : EuclideanSpace ℝ (Fin d) → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    (bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ q)) ^ (2 ^ p) ≤
      bootstrapSingleExpect
        (fun k₀ : Fin n → Fin n ↦ |F (bootstrapMean x k₀)| ^ (q * 2 ^ p)) := by
  have h := bootstrapSingleExpect_pow_two_pow_le hn p
    (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ q)
  have heq : (fun k₀ : Fin n → Fin n ↦ ((F (bootstrapMean x k₀)) ^ q) ^ (2 ^ p)) =
      fun k₀ ↦ |F (bootstrapMean x k₀)| ^ (q * 2 ^ p) := by
    funext k₀
    obtain ⟨m, hm⟩ : ∃ m, 2 ^ p = 2 * m := ⟨2 ^ (p - 1), by rw [← pow_succ', Nat.sub_add_cancel hp]⟩
    rw [← pow_mul, hm, show q * (2 * m) = 2 * (q * m) by ring, abs_pow_two_mul]
  rwa [heq] at h

/-- Integrability of dyadic powers of single-bootstrap moments of $F(\tilde{\mathbf{x}})$
under `HasBoundedFourthDeriv` and `HasFiniteMomentsAllOrders`. -/
lemma integrable_bootstrapSingleExpect_F_pow_two_pow {d n : ℕ} (hn : 1 ≤ n) (q p : ℕ)
    (hp : 1 ≤ p) {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : HasBoundedFourthDeriv F)
    (hμ : HasFiniteMomentsAllOrders μ) :
    Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      (bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ q)) ^ (2 ^ p))
      (sampleLaw μ n) := by
  have hF_cont : Continuous F := ((hasBoundedFourthDeriv_iff F).mp hF).1.continuous
  refine (integrable_bootstrapSingleExpect_abs_F_pow (n := n) hF hμ (q * 2 ^ p)).mono'
    (((continuous_bootstrapSingleExpect fun k₀ ↦
      (hF_cont.comp (continuous_bootstrapMean k₀)).pow q).pow (2 ^ p)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  obtain ⟨m, hm⟩ : ∃ m, 2 ^ p = 2 * m := ⟨2 ^ (p - 1), by rw [← pow_succ', Nat.sub_add_cancel hp]⟩
  have hnn : 0 ≤ (bootstrapSingleExpect
      (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ q)) ^ (2 ^ p) := by
    rw [hm, mul_comm, pow_mul]; exact sq_nonneg _
  rw [Real.norm_of_nonneg hnn]
  exact bootstrapSingleExpect_F_pow_two_pow_abs_le hn q p hp F x

end Papers.arxiv_2208_07996

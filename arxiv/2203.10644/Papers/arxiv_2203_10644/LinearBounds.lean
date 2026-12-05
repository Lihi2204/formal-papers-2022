module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Howard Heaton, Sam Green, "Equitable
   Continuous Organizations with Self-Assessed Valuations", arXiv:2203.10644,
   https://arxiv.org/abs/2203.10644. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_10644.AllocativeCurve

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Mint and Burn Bounds for Linear Bonding Curves

Formalizes Appendix A.2 (`\subsection{Allocative Curves for Linear Bonding Curves}`, Remark A.1,
and Lemma A.1 / ) of Howard Heaton and Sam Green,
*Equitable Continuous Organizations with Self-Assessed Valuations* (`arXiv:2203.10644v1`).

## Main declarations

- `Papers.arxiv_2203_10644.linear_allocative_tradeAmount_eq_log`: exact closed-form integral
  $m = \frac{\theta}{\tau k}[x - \frac{1}{\tau k}\ln(1 + \frac{\tau k x}{1 + \tau k s})]$
  (Equation (21)).
- `Papers.arxiv_2203_10644.linear_allocative_mint_lower_bound`: lower bound on minted shares
  $x > 0$ in terms of payment $m$ (Lemma A.1(2), Equation (18)).
- `Papers.arxiv_2203_10644.linear_allocative_burn_reward_unconditional_bound`: unconditional
  burn reward lower bound $|m| \ge \frac{\theta}{1 + \tau k s}(s |x| - x^2 / 2)$ for all
  $x \in [-s, 0)$ (Equation (25)) and its monotonicity as $x$ decreases toward $-s$.
- `Papers.arxiv_2203_10644.linear_allocative_burn_reward_sharp_bound`: the sharp burn reward
  bound of Equation (17) under $\frac{\tau k |x|}{1 + \tau k s} \le \frac{1}{2}$ (which holds
  unconditionally for all $x \in [-s, 0)$ when $\tau k s \le 1$) and its monotonicity on $[-s, 0]$.

## Source correspondence

- Appendix A.2 Step 1, Equation (21) → `linear_allocative_tradeAmount_eq_log`.
- Appendix A.2 Remark A.1 & Lemma A.1(1) (Eqs. (17), (25), (29)) →
  `linear_allocative_burn_reward_unconditional_bound`,
  `linear_allocative_burn_reward_sharp_bound`, and monotonicity lemmas.
- Appendix A.2 Lemma A.1(2) (Eq. (18)) → `linear_allocative_mint_lower_bound`.
-/

@[expose] public section

namespace Papers.arxiv_2203_10644

open Set intervalIntegral

/-- Equation (21): Exact closed-form trade integral `m = ∫_s^{s+x} q(ζ; a, τ, k·(·)) dζ` for a
linear bonding curve `p(ζ) = k * ζ`, valid for all `s ≥ 0` and `s + x ≥ 0`. -/
theorem linear_allocative_tradeAmount_eq_log {k a τ s x : ℝ}
    (hk : 0 < k) (ha : 0 ≤ a) (hτ0 : 0 < τ) (hτ1 : τ < 1) (hs : 0 ≤ s) (hsx : 0 ≤ s + x) :
    tradeAmount (allocativeCurve (linearBondingCurve k hk) a τ ha hτ0 hτ1) s x =
      ((1 - τ + τ * a) * k / (τ * k)) *
        (x - (1 / (τ * k)) * Real.log (1 + τ * k * x / (1 + τ * k * s))) := by
  let θ : ℝ := (1 - τ + τ * a) * k
  let c : ℝ := τ * k
  have hc : 0 < c := mul_pos hτ0 hk
  have hcne : c ≠ 0 := ne_of_gt hc
  let F : ℝ → ℝ := fun ζ ↦ (θ / c) * (ζ - Real.log (1 + c * ζ) / c)
  have hderiv : ∀ ζ ∈ uIcc s (s + x),
      HasDerivAt F (allocativeCurve (linearBondingCurve k hk) a τ ha hτ0 hτ1 ζ) ζ := by
    intro ζ hζ
    have hζ0 : 0 ≤ ζ := by
      rcases le_total s (s + x) with hle | hge
      · rw [uIcc_of_le hle] at hζ; exact le_trans hs hζ.1
      · rw [uIcc_of_ge hge] at hζ; exact le_trans hsx hζ.1
    have h1c : 0 < 1 + c * ζ := by positivity
    have h1cne : 1 + c * ζ ≠ 0 := ne_of_gt h1c
    have hlin : HasDerivAt (fun t ↦ 1 + c * t) c ζ := by
      simpa [c] using ((hasDerivAt_id ζ).const_mul c).const_add 1
    have hlog : HasDerivAt (fun t ↦ Real.log (1 + c * t)) (c / (1 + c * ζ)) ζ :=
      hlin.log h1cne
    have hsub : HasDerivAt (fun t ↦ t - Real.log (1 + c * t) / c)
        (1 - (c / (1 + c * ζ)) / c) ζ :=
      (hasDerivAt_id ζ).sub (hlog.div_const c)
    have hF : HasDerivAt F ((θ / c) * (1 - (c / (1 + c * ζ)) / c)) ζ :=
      hsub.const_mul (θ / c)
    convert hF using 1
    simp only [allocativeCurve_apply, allocativeCurveFn_def, linearBondingCurve_apply, θ, c]
    field_simp
    ring
  have hint : IntervalIntegrable
      (allocativeCurve (linearBondingCurve k hk) a τ ha hτ0 hτ1)
      MeasureTheory.volume s (s + x) :=
    (allocativeCurve (linearBondingCurve k hk) a τ ha hτ0 hτ1).intervalIntegrable hs hsx
  rw [tradeAmount_def, integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]
  have hd_s : 0 < 1 + c * s := by positivity
  have hd_sx : 0 < 1 + c * (s + x) := by positivity
  have hlog_sub : Real.log (1 + c * (s + x)) - Real.log (1 + c * s) =
      Real.log (1 + c * x / (1 + c * s)) := by
    rw [← Real.log_div (ne_of_gt hd_sx) (ne_of_gt hd_s)]
    congr 1
    have hdsne : 1 + c * s ≠ 0 := ne_of_gt hd_s
    field_simp
    ring
  have hdiff : (θ / c) * (s + x - Real.log (1 + c * (s + x)) / c) -
      (θ / c) * (s - Real.log (1 + c * s) / c) =
      (θ / c) * (x - (1 / c) * (Real.log (1 + c * (s + x)) - Real.log (1 + c * s))) := by
    ring
  rw [hdiff, hlog_sub]

private theorem hasDerivAt_log_sub_quad (t : ℝ) (h1t : 1 + t ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ Real.log (1 + y) - (y - y ^ 2))
      (1 / (1 + t) - (1 - 2 * t)) t := by
  have hd1 : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) (1 / (1 + t)) t := by
    simpa using ((hasDerivAt_id t).const_add 1).log h1t
  have hd2 : HasDerivAt (fun y : ℝ ↦ y - y ^ 2) (1 - 2 * t) t := by
    convert (hasDerivAt_id t).sub ((hasDerivAt_id t).pow 2) using 1
    · ext y; simp
    · simp
  exact hd1.sub hd2

/-- Elementary logarithm bound on `[0, ∞)`: `u - u ^ 2 ≤ Real.log (1 + u)` for all `u ≥ 0`. -/
theorem sub_sq_le_log_one_add_of_nonneg {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 2 ≤ Real.log (1 + u) := by
  let g : ℝ → ℝ := fun t ↦ Real.log (1 + t) - (t - t ^ 2)
  have hmono : MonotoneOn g (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · refine ContinuousOn.sub ?_ (continuous_id.sub (continuous_id.pow 2)).continuousOn
      refine Real.continuousOn_log.comp (continuous_const.add continuous_id).continuousOn ?_
      intro t ht h0
      have ht0 : 0 ≤ t := ht
      rw [mem_singleton_iff] at h0
      linarith
    · intro t ht
      rw [interior_Ici] at ht
      have ht0 : 0 < t := ht
      have h1t : 1 + t ≠ 0 := by intro h0; linarith
      exact (hasDerivAt_log_sub_quad t h1t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht0 : 0 < t := ht
      have h1t : 1 + t ≠ 0 := by intro h0; linarith
      rw [(hasDerivAt_log_sub_quad t h1t).deriv]
      have hid : 1 / (1 + t) - (1 - 2 * t) = t * (1 + 2 * t) / (1 + t) := by
        field_simp
        ring
      rw [hid]
      positivity
  have h0 : g 0 ≤ g u := hmono self_mem_Ici hu hu
  dsimp [g] at h0
  simp at h0
  linarith

/-- Elementary logarithm bound on `[-1 / 2, 0]`: `u - u ^ 2 ≤ Real.log (1 + u)` for
`-1 / 2 ≤ u ≤ 0`. -/
theorem sub_sq_le_log_one_add_of_half_le {u : ℝ} (hlo : -1 / 2 ≤ u) (hhi : u ≤ 0) :
    u - u ^ 2 ≤ Real.log (1 + u) := by
  let g : ℝ → ℝ := fun t ↦ Real.log (1 + t) - (t - t ^ 2)
  have hanti : AntitoneOn g (Icc (-1 / 2) 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc (-1 / 2) 0) ?_ ?_ ?_
    · refine ContinuousOn.sub ?_ (continuous_id.sub (continuous_id.pow 2)).continuousOn
      refine Real.continuousOn_log.comp (continuous_const.add continuous_id).continuousOn ?_
      intro t ht h0
      have ht0 : -1 / 2 ≤ t := ht.1
      rw [mem_singleton_iff] at h0
      linarith
    · intro t ht
      rw [interior_Icc] at ht
      have h1t : 1 + t ≠ 0 := by intro h0; linarith [ht.1]
      exact (hasDerivAt_log_sub_quad t h1t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have h1t : 1 + t ≠ 0 := by intro h0; linarith [ht.1]
      rw [(hasDerivAt_log_sub_quad t h1t).deriv]
      have hid : 1 / (1 + t) - (1 - 2 * t) = t * (1 + 2 * t) / (1 + t) := by
        field_simp
        ring
      rw [hid]
      refine div_nonpos_of_nonpos_of_nonneg ?_ (by linarith [ht.1])
      have htneg : t ≤ 0 := le_of_lt ht.2
      have h2t : 0 ≤ 1 + 2 * t := by linarith [ht.1]
      nlinarith
  have h0 : g 0 ≤ g u := hanti ⟨hlo, hhi⟩ ⟨by norm_num, le_rfl⟩ hhi
  dsimp [g] at h0
  simp at h0
  linarith

/-- Quadratic upper bound (Equation (24)): whenever `τ * k * x / (1 + τ * k * s) ≥ -1 / 2` and
`s ≥ 0`, `s + x ≥ 0`, we have
`m ≤ θ * (s * x / (1 + τ * k * s) + x ^ 2 / (1 + τ * k * s) ^ 2)`. -/
theorem linear_allocative_quadratic_upper_of_half_le {k a τ s x : ℝ}
    (hk : 0 < k) (ha : 0 ≤ a) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hs : 0 ≤ s) (hsx : 0 ≤ s + x) (hu : -1 / 2 ≤ τ * k * x / (1 + τ * k * s)) :
    tradeAmount (allocativeCurve (linearBondingCurve k hk) a τ ha hτ0 hτ1) s x ≤
      (1 - τ + τ * a) * k *
        (s * x / (1 + τ * k * s) + x ^ 2 / (1 + τ * k * s) ^ 2) := by
  let u : ℝ := τ * k * x / (1 + τ * k * s)
  have hlog : u - u ^ 2 ≤ Real.log (1 + u) := by
    rcases le_total 0 u with hpos | hneg
    · exact sub_sq_le_log_one_add_of_nonneg hpos
    · exact sub_sq_le_log_one_add_of_half_le hu hneg
  rw [linear_allocative_tradeAmount_eq_log hk ha hτ0 hτ1 hs hsx]
  let θ : ℝ := (1 - τ + τ * a) * k
  let c : ℝ := τ * k
  let D : ℝ := 1 + c * s
  have hc : 0 < c := mul_pos hτ0 hk
  have hcne : c ≠ 0 := ne_of_gt hc
  have hD : 0 < D := by dsimp [D]; positivity
  have hDne : D ≠ 0 := ne_of_gt hD
  have hθ : 0 < θ := mul_pos (by nlinarith) hk
  have hstep : (θ / c) * (x - (1 / c) * Real.log (1 + u)) ≤
      (θ / c) * (x - (1 / c) * (u - u ^ 2)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hmul : (1 / c) * (u - u ^ 2) ≤ (1 / c) * Real.log (1 + u) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    linarith
  have hid : (θ / c) * (x - (1 / c) * (u - u ^ 2)) =
      θ * (s * x / D + x ^ 2 / D ^ 2) := by
    dsimp [u]
    field_simp
    ring
  linarith

/-- Lemma A.1(2) (`lemma: allocative-curve-formulas`, Equation (18)): For a linear bonding curve
`p(s) = k * s` (`k > 0`), assessment `a ≥ 0`, tax rate `τ ∈ (0, 1)`, and supply `s ≥ 0`, any
mint transaction `x > 0` with payment `m = tradeAmount q s x` satisfies
`x ≥ ((1 + τ * k * s) / 2) * (Real.sqrt (s ^ 2 + 4 * m / ((1 - τ + τ * a) * k)) - s)`. -/
theorem linear_allocative_mint_lower_bound {k a τ s x : ℝ}
    (hk : 0 < k) (ha : 0 ≤ a) (hτ0 : 0 < τ) (hτ1 : τ < 1) (hs : 0 ≤ s) (hx : 0 < x) :
    let q := allocativeCurve (linearBondingCurve k hk) a τ ha hτ0 hτ1
    let m := tradeAmount q s x
    ((1 + τ * k * s) / 2) *
        (Real.sqrt (s ^ 2 + 4 * m / ((1 - τ + τ * a) * k)) - s) ≤ x := by
  intro q m
  let θ : ℝ := (1 - τ + τ * a) * k
  let D : ℝ := 1 + τ * k * s
  have hθ : 0 < θ := mul_pos (by nlinarith) hk
  have hD : 0 < D := by dsimp [D]; positivity
  have hDne : D ≠ 0 := ne_of_gt hD
  have hθne : θ ≠ 0 := ne_of_gt hθ
  have hu : -1 / 2 ≤ τ * k * x / D := by
    have hpos : 0 ≤ τ * k * x / D := by positivity
    linarith
  have hm_le : m ≤ θ * (s * x / D + x ^ 2 / D ^ 2) :=
    linear_allocative_quadratic_upper_of_half_le hk ha hτ0 hτ1 hs (by linarith) hu
  have hquad : m * D ^ 2 / θ ≤ D * s * x + x ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hm_le (show 0 ≤ D ^ 2 / θ by positivity)
    have hrhs : (D ^ 2 / θ) * (θ * (s * x / D + x ^ 2 / D ^ 2)) = D * s * x + x ^ 2 := by
      field_simp
    have hlhs : (D ^ 2 / θ) * m = m * D ^ 2 / θ := by ring
    linarith
  have hsq : (D / 2) ^ 2 * (s ^ 2 + 4 * m / θ) ≤ (x + D * s / 2) ^ 2 := by
    have hid : (D / 2) ^ 2 * (s ^ 2 + 4 * m / θ) = (D * s / 2) ^ 2 + m * D ^ 2 / θ := by
      field_simp
      ring
    rw [hid]
    nlinarith
  have hsqrt := Real.sqrt_le_sqrt hsq
  have hx_nonneg : 0 ≤ x + D * s / 2 := by positivity
  rw [Real.sqrt_mul (sq_nonneg (D / 2)), Real.sqrt_sq (by positivity),
    Real.sqrt_sq hx_nonneg] at hsqrt
  have hfactor : (D / 2) * (Real.sqrt (s ^ 2 + 4 * m / θ) - s) =
      (D / 2) * Real.sqrt (s ^ 2 + 4 * m / θ) - D * s / 2 := by ring
  dsimp [D, θ] at hfactor hsqrt ⊢
  linarith

/-- Equation (25) (unconditional burn reward lower bound): For a linear bonding curve
`p(s) = k * s` (`k > 0`), assessment `a ≥ 0`, tax rate `τ ∈ (0, 1)`, supply `s ≥ 0`, and any burn
transaction `x ∈ [-s, 0)`, the reward `|m| = -tradeAmount q s x` satisfies
`|m| ≥ (θ / (1 + τ * k * s)) * (s * |x| - x ^ 2 / 2)` where `θ = (1 - τ + τ * a) * k`. -/
theorem linear_allocative_burn_reward_unconditional_bound {k a τ s x : ℝ}
    (hk : 0 < k) (ha : 0 ≤ a) (hτ0 : 0 < τ) (hτ1 : τ < 1) (hs : 0 ≤ s)
    (hxs : -s ≤ x) (hx : x < 0) :
    let q := allocativeCurve (linearBondingCurve k hk) a τ ha hτ0 hτ1
    let θ := (1 - τ + τ * a) * k
    (θ / (1 + τ * k * s)) * (s * |x| - x ^ 2 / 2) ≤ |tradeAmount q s x| := by
  intro q θ
  have hsx0 : 0 ≤ s + x := by linarith
  rw [abs_tradeAmount_burn q hsx0 (le_of_lt hx), neg_tradeAmount_burn_eq]
  let D : ℝ := 1 + τ * k * s
  have hθ : 0 < θ := mul_pos (by nlinarith) hk
  have hD : 0 < D := by dsimp [D]; positivity
  have hlin : IntervalIntegrable (fun ζ : ℝ ↦ (θ / D) * ζ) MeasureTheory.volume (s + x) s :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have hint_lin : ∫ ζ in (s + x)..s, (θ / D) * ζ = (θ / D) * (s * |x| - x ^ 2 / 2) := by
    have hderiv : ∀ ζ ∈ uIcc (s + x) s,
        HasDerivAt (fun t ↦ (θ / D) * (t ^ 2 / 2)) ((θ / D) * ζ) ζ := by
      intro ζ _
      have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) ζ ζ := by
        simpa using ((hasDerivAt_id ζ).pow 2).div_const 2
      exact hd.const_mul (θ / D)
    rw [integral_eq_sub_of_hasDerivAt hderiv hlin, abs_of_neg hx]
    ring
  rw [← hint_lin]
  refine integral_mono_on (by linarith) hlin (q.intervalIntegrable hsx0 hs) ?_
  intro ζ hζ
  simp only [q, allocativeCurve_apply, allocativeCurveFn_def, linearBondingCurve_apply, θ, D]
  have hζ0 : 0 ≤ ζ := le_trans hsx0 hζ.1
  have hdζ : 0 < 1 + τ * (k * ζ) := by positivity
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hD hdζ]
  have hθ_nonneg : 0 ≤ (1 - τ + τ * a) * k := le_of_lt hθ
  have hgap : 0 ≤ τ * k * (s - ζ) := mul_nonneg (mul_nonneg (le_of_lt hτ0) (le_of_lt hk))
    (sub_nonneg.mpr hζ.2)
  have hprod : 0 ≤ (1 - τ + τ * a) * k * ζ * (τ * k * (s - ζ)) :=
    mul_nonneg (mul_nonneg hθ_nonneg hζ0) hgap
  have hid : (1 - τ + τ * a) * (k * ζ) * D -
      (1 - τ + τ * a) * k * ζ * (1 + τ * (k * ζ)) =
      (1 - τ + τ * a) * k * ζ * (τ * k * (s - ζ)) := by
    dsimp [D]
    ring
  linarith

/-- Monotonicity of the unconditional burn reward lower bound as `x` decreases on `[-s, 0]`. -/
theorem burn_unconditional_bound_antiOn {θ D s x₁ x₂ : ℝ}
    (hθ : 0 < θ) (hD : 0 < D) (hx₂ : -s ≤ x₂) (hx : x₂ < x₁) (hx₁ : x₁ ≤ 0) :
    (θ / D) * (s * |x₁| - x₁ ^ 2 / 2) < (θ / D) * (s * |x₂| - x₂ ^ 2 / 2) := by
  refine mul_lt_mul_of_pos_left ?_ (div_pos hθ hD)
  rw [abs_of_nonpos hx₁, abs_of_nonpos (le_trans (le_of_lt hx) hx₁)]
  have hsum : x₁ + x₂ + 2 * s > 0 := by linarith
  have hdiff : x₁ - x₂ > 0 := sub_pos.mpr hx
  nlinarith

/-- Lemma A.1(1) (`lemma: allocative-curve-formulas`, Equation (17)) in the valid regime
`τ * k * |x| ≤ (1 + τ * k * s) / 2` (which holds for all `x ∈ [-s, 0)` whenever `τ * k * s ≤ 1`):
the burn reward `|m|` satisfies
`|m| ≥ (θ / (1 + τ * k * s)) * max 0 (s * |x| - x ^ 2 / max 2 (1 + τ * k * s))`. -/
theorem linear_allocative_burn_reward_sharp_bound {k a τ s x : ℝ}
    (hk : 0 < k) (ha : 0 ≤ a) (hτ0 : 0 < τ) (hτ1 : τ < 1) (hs : 0 ≤ s)
    (hxs : -s ≤ x) (hx : x < 0)
    (hregime : τ * k * |x| ≤ (1 + τ * k * s) / 2) :
    let q := allocativeCurve (linearBondingCurve k hk) a τ ha hτ0 hτ1
    let θ := (1 - τ + τ * a) * k
    (θ / (1 + τ * k * s)) *
        max 0 (s * |x| - x ^ 2 / max 2 (1 + τ * k * s)) ≤ |tradeAmount q s x| := by
  intro q θ
  have hsx0 : 0 ≤ s + x := by linarith
  rw [abs_tradeAmount_burn q hsx0 (le_of_lt hx)]
  let D : ℝ := 1 + τ * k * s
  have hθ : 0 < θ := mul_pos (by nlinarith) hk
  have hD : 0 < D := by dsimp [D]; positivity
  have hDne : D ≠ 0 := ne_of_gt hD
  have hu : -1 / 2 ≤ τ * k * x / D := by
    rw [abs_of_neg hx] at hregime
    rw [le_div_iff₀ hD]
    have hmul : -1 / 2 * D = -(D / 2) := by ring
    linarith
  have hm_quad : tradeAmount q s x ≤ θ * (s * x / D + x ^ 2 / D ^ 2) :=
    linear_allocative_quadratic_upper_of_half_le hk ha hτ0 hτ1 hs hsx0 hu
  have hb1 : (θ / D) * (s * |x| - x ^ 2 / D) ≤ -tradeAmount q s x := by
    rw [abs_of_neg hx]
    have hid : (θ / D) * (s * -x - x ^ 2 / D) = -(θ * (s * x / D + x ^ 2 / D ^ 2)) := by
      field_simp
      ring
    linarith
  have hb2 : (θ / D) * (s * |x| - x ^ 2 / 2) ≤ -tradeAmount q s x := by
    have h := linear_allocative_burn_reward_unconditional_bound hk ha hτ0 hτ1 hs hxs hx
    dsimp only at h
    rwa [abs_tradeAmount_burn q hsx0 (le_of_lt hx)] at h
  have hnonneg : 0 ≤ -tradeAmount q s x :=
    neg_nonneg.mpr (le_of_lt (tradeAmount_neg_of_burn q hsx0 hx))
  rcases le_total 2 D with h2D | hD2
  · rw [max_eq_right h2D]
    rcases le_total 0 (s * |x| - x ^ 2 / D) with hpos | hneg
    · rw [max_eq_right hpos]; exact hb1
    · rw [max_eq_left hneg, mul_zero]; exact hnonneg
  · rw [max_eq_left hD2]
    rcases le_total 0 (s * |x| - x ^ 2 / 2) with hpos | hneg
    · rw [max_eq_right hpos]; exact hb2
    · rw [max_eq_left hneg, mul_zero]; exact hnonneg

/-- Equation (29): Monotonicity of the sharp burn reward lower bound of Equation (17) as `x`
decreases toward `-s` on `[-s, 0]`. -/
theorem burn_sharp_bound_antiOn {θ D s x₁ x₂ : ℝ}
    (hθ : 0 < θ) (hD : 0 < D) (hx₂ : -s ≤ x₂) (hx : x₂ < x₁) (hx₁ : x₁ ≤ 0) :
    (θ / D) * max 0 (s * |x₁| - x₁ ^ 2 / max 2 D) ≤
      (θ / D) * max 0 (s * |x₂| - x₂ ^ 2 / max 2 D) := by
  refine mul_le_mul_of_nonneg_left (max_le_max_left 0 ?_) (by positivity)
  rw [abs_of_nonpos hx₁, abs_of_nonpos (le_trans (le_of_lt hx) hx₁)]
  let M : ℝ := max 2 D
  have hM : 2 ≤ M := le_max_left 2 D
  have hMpos : 0 < M := by linarith
  have hMne : M ≠ 0 := ne_of_gt hMpos
  suffices h : s * -x₁ - x₁ ^ 2 / M < s * -x₂ - x₂ ^ 2 / M by linarith
  rw [sub_lt_sub_iff]
  have hdiff : x₂ ^ 2 / M - x₁ ^ 2 / M = (x₂ - x₁) * (x₂ + x₁) / M := by
    field_simp
    ring
  have h1 : (x₂ - x₁) * (x₂ + x₁) / M ≤ (x₂ - x₁) * (x₂ + x₁) / 2 := by
    have hnum_nonneg : 0 ≤ (x₂ - x₁) * (x₂ + x₁) := by nlinarith
    exact div_le_div_of_nonneg_left hnum_nonneg (by norm_num) hM
  have h2 : (x₂ - x₁) * (x₂ + x₁) / 2 < s * (x₁ - x₂) := by
    have hx₁_neg : x₁ ≤ 0 := hx₁
    have hsum : x₁ + x₂ + 2 * s > 0 := by linarith
    have hd : x₁ - x₂ > 0 := sub_pos.mpr hx
    nlinarith
  linarith

end Papers.arxiv_2203_10644

end

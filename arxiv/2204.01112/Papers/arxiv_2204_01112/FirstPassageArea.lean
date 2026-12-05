module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Meerson, G. Oshanin, "Geometrical optics
   of large deviations of fractional Brownian motion", arXiv:2204.01112 (v1),
   https://arxiv.org/abs/2204.01112, DOI: https://doi.org/10.1103/PhysRevE.105.064137. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_01112.ActionAndSchilder

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Maps.Proper.Basic

/-!
# First-Passage Area Large Deviations for Two-Sided Fractional Brownian Motion

Formalizes Section 4.3 (`\label{fparea}`, `MO_resubmission1.tex`, lines 427--499) of
`arXiv:2204.01112v1` (B. Meerson and G. Oshanin): fixed-`T` multipliers `fpAreaFixedTMu` and
repaired `fpAreaFixedTLambda`, optimal paths `fpAreaFixedTOptimalPath` / `fpAreaForwardOptimalPath`,
fixed-`T` action `fpAreaFixedTAction`, optimal time `fpOptimalTime`, universal exponent
`fpAreaSigma`, minimum action `fpAreaAction`, `H = 1 / 2` and `H = 1` profiles, strict positivity on
`(0, T(H))`, global lower bound `fpAreaAction_le_fbmAction_of_nonneg` across all `T > 0`, and
small-area `A → 0⁺` Schilder LDP `tendsto_firstPassageArea_small_A`.

## Main declarations

- `Papers.«arxiv-2204.01112».fpAreaFixedTMu`, `fpAreaFixedTLambda`, `fpAreaFixedTOptimalPath`,
  `fpAreaForwardOptimalPath`, `fpAreaFixedTAction`, `fpAreaFixedTOptimalPath_zero`,
  `fpAreaFixedTOptimalPath_T`, `fpAreaFixedTOptimalPath_area`,
  `fpAreaFixedTLambda_source_sign_discrepancy`, `fbmAction_fpAreaFixedTOptimalPath`,
  `fpAreaFixedTAction_le_fbmAction`.
- `Papers.«arxiv-2204.01112».fpOptimalTime`, `fpAreaSigma`, `fpAreaAction`,
  `fpAreaFixedTAction_fpOptimalTime_eq_fpAreaAction`, `fpAreaSigma_continuousAt_half`,
  `fpOptimalTime_half`, `fpAreaSigma_half`, `fpAreaAction_half`, `tendsto_fpAreaSigma_zero`,
  `tendsto_fpAreaSigma_one`, `fpAreaOptimalPath_pos_on_Ioo`, `fpAreaOptimalPath_half`,
  `fpAreaForwardOptimalPath_half`, `hasDerivAt_fpAreaForwardOptimalPath_half_T`,
  `fpAreaOptimalPath_one`, `tendsto_fpAreaForwardOptimalPath_one`.
- `Papers.«arxiv-2204.01112».fpAreaAction_le_fbmAction_of_nonneg`,
  `Papers.«arxiv-2204.01112».tendsto_firstPassageArea_small_A`.

## Source correspondence (`arXiv:2204.01112v1`, `MO_resubmission1.tex`)

- Sec. 4.3 (`\label{fparea}`), Eqs. (`\ref{mulambdafp}`)--(`\ref{fphalf}`), Figs. `\ref{fpareafig}`
  and `\ref{sigma}`.

## Formalization notes

In Sec. 4.3, Eq. (`\ref{mulambdafp}`) (`MO_resubmission1.tex`, line 456), `λ` has printed numerator
`2 A (1 + H) - 2 L T` instead of `2 L T - 2 A (1 + H)`; `fpAreaFixedTLambda` uses the repaired sign
and `fpAreaFixedTLambda_source_sign_discrepancy` witnesses `x_src(1) = -7 ≠ 1`
at `A = 0, L = T = 1`.
-/

public section

namespace Papers.arxiv_2204_01112

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability Topology
open scoped ENNReal NNReal RealInnerProductSpace

section Helpers

private lemma fp_rpow_one_add {T : ℝ} (hT : 0 < T) (r : ℝ) : T * T ^ r = T ^ (r + 1) := by
  calc T * T ^ r = T ^ (1 : ℝ) * T ^ r := by rw [Real.rpow_one]
    _ = T ^ (1 + r) := (Real.rpow_add hT 1 r).symm
    _ = T ^ (r + 1) := by ring_nf

private lemma hasDerivAt_mul_abs_rpow {p : ℝ} (hp : 0 < p) (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ x * |x| ^ p) ((p + 1) * |u| ^ p) u := by
  rcases lt_trichotomy u 0 with hlt | rfl | hgt
  · refine (((Real.hasDerivAt_rpow_const (p := p + 1) (Or.inl (neg_pos.mpr hlt).ne')).comp u
        (hasDerivAt_id u).neg).neg.congr_of_eventuallyEq
        (Eventually.mono (Iio_mem_nhds hlt) fun x hx ↦ by
          simp only [Function.comp_apply, Pi.neg_apply, abs_of_neg hx,
            ← fp_rpow_one_add (neg_pos.mpr hx)]; ring)).congr_deriv
      (by rw [show (p + 1 : ℝ) - 1 = p by ring, abs_of_neg hlt]; ring)
  · rw [abs_zero, Real.zero_rpow hp.ne', mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hlim : Tendsto (fun h : ℝ ↦ |h| ^ p) (𝓝[≠] 0) (𝓝 0) :=
      ((((Real.continuous_rpow_const hp.le).comp continuous_abs).continuousAt
        (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))).trans_eq
        (by simp [abs_zero, Real.zero_rpow hp.ne'])
    exact hlim.congr' (by
      filter_upwards [self_mem_nhdsWithin] with h hne
      simp [zero_add, smul_eq_mul, inv_mul_cancel_left₀ (Set.mem_compl_singleton_iff.mp hne)])
  · refine ((Real.hasDerivAt_rpow_const (p := p + 1) (Or.inl hgt.ne')).congr_of_eventuallyEq
        (Eventually.mono (Ioi_mem_nhds hgt) fun x hx ↦ by
          dsimp only; rw [abs_of_pos hx, ← fp_rpow_one_add hx])).congr_deriv
      (by rw [show (p + 1 : ℝ) - 1 = p by ring, abs_of_pos hgt])

private lemma fp_integral_twoSidedFbmCov_general {D H : ℝ} (hH : 0 < H) {T : ℝ} (hT : 0 < T)
    (x : ℝ) :
    ∫ s in (0 : ℝ)..T, scaledTwoSidedFbmCov D H x s = D * (T * |x| ^ (2 * H) +
      (T ^ (2 * H + 1) - (T - x) * |T - x| ^ (2 * H) - x * |x| ^ (2 * H)) / (2 * H + 1)) := by
  have h2H : 0 < 2 * H := by positivity
  have hi (c a b : ℝ) : IntervalIntegrable (fun s : ℝ ↦ |c - s| ^ (2 * H)) volume a b :=
    (by fun_prop (disch := exact h2H.le) :
      Continuous fun s : ℝ ↦ |c - s| ^ (2 * H)).continuousOn.intervalIntegrable
  simp_rw [scaledTwoSidedFbmCov_apply]; rw [intervalIntegral.integral_const_mul]; congr 1
  have hi_s : IntervalIntegrable (fun s : ℝ ↦ |s| ^ (2 * H)) volume 0 T := by
    simpa only [zero_sub, abs_neg] using hi 0 0 T
  have hi_sx : IntervalIntegrable (fun s : ℝ ↦ |s - x| ^ (2 * H)) volume 0 T := by
    simpa only [abs_sub_comm] using hi x 0 T
  have hint_s : ∫ s in (0 : ℝ)..T, |s| ^ (2 * H) = T ^ (2 * H + 1) / (2 * H + 1) := by
    rw [intervalIntegral.integral_congr (g := fun s : ℝ ↦ s ^ (2 * H)) fun s hs ↦ by
        dsimp only; rw [abs_of_nonneg (Set.uIcc_of_le hT.le ▸ hs).1],
      integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero]
  let F : ℝ → ℝ := fun s ↦ (s - x) * |s - x| ^ (2 * H) / (2 * H + 1)
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) T, HasDerivAt F (|s - x| ^ (2 * H)) s := fun s _ ↦
    (((hasDerivAt_mul_abs_rpow h2H (s - x)).comp s
      ((hasDerivAt_id s).sub_const x)).div_const _).congr_deriv
      (by field_simp [(by linarith : 2 * H + 1 ≠ 0)])
  rw [intervalIntegral.integral_sub (intervalIntegrable_const.add hi_s) hi_sx,
    intervalIntegral.integral_add intervalIntegrable_const hi_s, intervalIntegral.integral_const,
    smul_eq_mul, sub_zero, hint_s, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hi_sx]
  dsimp only [F]; rw [zero_sub, abs_neg]; ring

private lemma fp_integral_twoSidedFbmCov_Icc {D H T t : ℝ} (hH : 0 < H) (ht0 : 0 ≤ t)
    (htT : t ≤ T) : ∫ s in (0 : ℝ)..T, scaledTwoSidedFbmCov D H t s =
      D * ((T ^ (2 * H + 1) - t ^ (2 * H + 1) - (T - t) ^ (2 * H + 1)) / (2 * H + 1) +
        T * t ^ (2 * H)) := by
  rcases ht0.eq_or_lt with rfl | ht_pos
  · simp [scaledTwoSidedFbmCov_zero_left D hH.ne', Real.zero_rpow (by positivity : 2 * H ≠ 0),
      Real.zero_rpow (by linarith : 2 * H + 1 ≠ 0)]
  · rw [fp_integral_twoSidedFbmCov_general hH (ht_pos.trans_le htT) t, abs_of_pos ht_pos,
      abs_of_nonneg (sub_nonneg.mpr htT), fp_rpow_one_add ht_pos]
    rcases (sub_nonneg.mpr htT).eq_or_lt with hTt | hTt
    · rw [← hTt, zero_mul, Real.zero_rpow (by linarith : 2 * H + 1 ≠ 0)]; ring
    · rw [fp_rpow_one_add hTt]; ring

private lemma fp_integral_twoSidedFbmCov_half (D : ℝ) {T : ℝ} (hT : 0 < T) (t : ℝ) :
    ∫ s in (0 : ℝ)..T, scaledTwoSidedFbmCov D (1 / 2) t s =
      if t ≤ 0 then 0 else if t ≤ T then D * t * (2 * T - t) else D * T ^ 2 := by
  rw [intervalIntegral.integral_congr (g := fun s ↦ 2 * D * min (max t 0) s) fun s hs ↦ by
      have hs0 : 0 ≤ s := (Set.uIcc_of_le hT.le ▸ hs).1
      dsimp only; rw [scaledTwoSidedFbmCov_half, max_eq_left hs0, max_eq_right (neg_nonpos.mpr hs0),
        min_eq_right (le_max_right (-t) 0), mul_zero, add_zero],
    intervalIntegral.integral_const_mul]
  split_ifs with ht0 htT
  · rw [max_eq_right ht0, intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦
      min_eq_left (Set.uIcc_of_le hT.le ▸ hs).1, intervalIntegral.integral_zero, mul_zero]
  · push Not at ht0
    have hi (a b : ℝ) : IntervalIntegrable (fun s : ℝ ↦ min t s) volume a b :=
      (continuous_const.min continuous_id).continuousOn.intervalIntegrable
    rw [max_eq_left ht0.le, ← intervalIntegral.integral_add_adjacent_intervals (hi 0 t) (hi t T),
      intervalIntegral.integral_congr (g := fun s ↦ s) fun s hs ↦
        min_eq_right (Set.uIcc_of_le ht0.le ▸ hs).2,
      intervalIntegral.integral_congr (g := fun _ ↦ t) fun s hs ↦
        min_eq_left (Set.uIcc_of_le htT ▸ hs).1,
      integral_id, intervalIntegral.integral_const, smul_eq_mul]; ring
  · push Not at ht0 htT
    rw [max_eq_left ht0.le, intervalIntegral.integral_congr (g := fun s ↦ s) fun s hs ↦
      min_eq_right ((Set.uIcc_of_le hT.le ▸ hs).2.trans htT.le), integral_id]; ring

private lemma one_le_two_sub_mul_rpow_self {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    1 ≤ (2 - u) * u ^ u := by
  have hgm := Real.geom_mean_le_arith_mean2_weighted hu0.le (sub_nonneg.mpr hu1)
    (inv_nonneg.mpr hu0.le) zero_le_one (by ring : u + (1 - u) = 1)
  rw [Real.one_rpow, mul_one, mul_one, mul_inv_cancel₀ hu0.ne', Real.inv_rpow hu0.le] at hgm
  have hpos : 0 < u ^ u := Real.rpow_pos_of_pos hu0 u
  have h := mul_le_mul_of_nonneg_right hgm hpos.le
  rwa [inv_mul_cancel₀ hpos.ne', show (1 : ℝ) + (1 - u) = 2 - u by ring] at h

private lemma one_le_one_sub_mul_one_add_rpow {H : ℝ} (hH0 : 0 ≤ H) (hH1 : H ≤ 1 / 2) :
    1 ≤ (1 - H) * (1 + H) ^ (1 + 2 * H) := by
  have h1pH : 0 < 1 + H := by linarith
  have hden : 1 + 2 * H ≠ 0 := by linarith
  have hgm := Real.geom_mean_le_arith_mean2_weighted
    (w₁ := 1 / (1 + 2 * H)) (w₂ := 2 * H / (1 + 2 * H)) (p₁ := (1 + H) ^ (1 + 2 * H)) (p₂ := 1)
    (by positivity) (by positivity) (Real.rpow_nonneg h1pH.le _) zero_le_one (by field_simp [hden])
  rw [Real.one_rpow, mul_one, mul_one, ← Real.rpow_mul h1pH.le, mul_one_div_cancel hden,
    Real.rpow_one] at hgm
  have hmul := mul_le_mul_of_nonneg_left hgm (by linarith : 0 ≤ 1 + 2 * H)
  rw [show (1 + 2 * H) * (1 / (1 + 2 * H) * (1 + H) ^ (1 + 2 * H) + 2 * H / (1 + 2 * H)) =
      (1 + H) ^ (1 + 2 * H) + 2 * H by field_simp [hden]] at hmul
  exact (by nlinarith [sq_nonneg H] : 1 ≤ (1 - H) * (1 + (1 + 2 * H) * H)).trans
    (mul_le_mul_of_nonneg_left (by nlinarith) (by linarith))

private lemma two_mul_twoH_rpow_le {H : ℝ} (hH_half : 1 / 2 ≤ H) (hH1 : H ≤ 1) :
    2 * (2 * H) ^ (2 * H) ≤ (1 + H) ^ (1 + 2 * H) := by
  have h2H : 0 < 2 * H := by linarith
  have hden : 1 + 2 * H ≠ 0 := by linarith
  have hgm := Real.geom_mean_le_arith_mean2_weighted
    (w₁ := 2 * H / (1 + 2 * H)) (w₂ := 1 / (1 + 2 * H)) (p₁ := 2 * H) (p₂ := 2)
    (by positivity) (by positivity) h2H.le zero_le_two (by field_simp [hden]; ring)
  have hnum : 2 * H / (1 + 2 * H) * (2 * H) + 1 / (1 + 2 * H) * 2 ≤ 1 + H := by
    rw [show 2 * H / (1 + 2 * H) * (2 * H) + 1 / (1 + 2 * H) * 2 =
        (4 * H ^ 2 + 2) / (1 + 2 * H) by ring, div_le_iff₀ (by linarith : 0 < 1 + 2 * H)]
    nlinarith [show (1 + H) * (1 + 2 * H) - (4 * H ^ 2 + 2) = -(2 * H - 1) * (H - 1) by ring]
  have hpow := Real.rpow_le_rpow
    (mul_nonneg (Real.rpow_nonneg h2H.le _) (Real.rpow_nonneg zero_le_two _))
    (hgm.trans hnum) (by linarith : 0 ≤ 1 + 2 * H)
  rwa [Real.mul_rpow (Real.rpow_nonneg h2H.le _) (Real.rpow_nonneg zero_le_two _),
    ← Real.rpow_mul h2H.le, ← Real.rpow_mul zero_le_two,
    show 2 * H / (1 + 2 * H) * (1 + 2 * H) = 2 * H by field_simp [hden],
    show 1 / (1 + 2 * H) * (1 + 2 * H) = 1 by field_simp [hden], Real.rpow_one, mul_comm] at hpow

end Helpers

section FixedTOptimization

/-- Area Lagrange multiplier `μ` at fixed horizon `T` (`arXiv:2204.01112v1`, Sec. 4.3). -/
@[expose] noncomputable def fpAreaFixedTMu (D H A L T : ℝ) : ℝ :=
  2 * (1 + H) * (2 * A - L * T) / (D * (1 - H) * T ^ (2 + 2 * H))

@[simp, grind =] theorem fpAreaFixedTMu_apply (D H A L T : ℝ) : fpAreaFixedTMu D H A L T =
    2 * (1 + H) * (2 * A - L * T) / (D * (1 - H) * T ^ (2 + 2 * H)) := rfl

theorem fpAreaFixedTMu_def (D H A L T : ℝ) : fpAreaFixedTMu D H A L T =
    2 * (1 + H) * (2 * A - L * T) / (D * (1 - H) * T ^ (2 + 2 * H)) := rfl

/-- Repaired endpoint Lagrange multiplier `λ = (2 L T - 2 A (1 + H)) / (D (1 - H) T ^ (1 + 2 H))`.
-/
@[expose] noncomputable def fpAreaFixedTLambda (D H A L T : ℝ) : ℝ :=
  (2 * L * T - 2 * A * (1 + H)) / (D * (1 - H) * T ^ (1 + 2 * H))

@[simp, grind =] theorem fpAreaFixedTLambda_apply (D H A L T : ℝ) : fpAreaFixedTLambda D H A L T =
    (2 * L * T - 2 * A * (1 + H)) / (D * (1 - H) * T ^ (1 + 2 * H)) := rfl

theorem fpAreaFixedTLambda_def (D H A L T : ℝ) : fpAreaFixedTLambda D H A L T =
    (2 * L * T - 2 * A * (1 + H)) / (D * (1 - H) * T ^ (1 + 2 * H)) := rfl

/-- Reversed-time optimal Cameron--Martin path in `ScaledFbmRKHS D H` for fixed horizon `T`. -/
@[expose] noncomputable def fpAreaFixedTOptimalPath (D H A L T : ℝ)
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] : ScaledFbmRKHS D H :=
  (fpAreaFixedTMu D H A L T / 2) • scaledFbmAreaKer D H 0 T +
    (fpAreaFixedTLambda D H A L T / 2) • scaledFbmKer D H T

theorem fpAreaFixedTOptimalPath_def (D H A L T : ℝ)
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] :
    fpAreaFixedTOptimalPath D H A L T = (fpAreaFixedTMu D H A L T / 2) • scaledFbmAreaKer D H 0 T +
      (fpAreaFixedTLambda D H A L T / 2) • scaledFbmKer D H T := rfl

/-- Pointwise evaluation formula for `fpAreaFixedTOptimalPath` (`0 < H`). -/
theorem fpAreaFixedTOptimalPath_apply {D H : ℝ} [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (hH : 0 < H) (A L T t : ℝ) : fpAreaFixedTOptimalPath D H A L T t =
      (fpAreaFixedTMu D H A L T / 2) * (∫ s in (0 : ℝ)..T, scaledTwoSidedFbmCov D H t s) +
        (fpAreaFixedTLambda D H A L T / 2) * scaledTwoSidedFbmCov D H t T := by
  rw [fpAreaFixedTOptimalPath_def, RKHS.coe_add, Pi.add_apply, RKHS.coe_smul, RKHS.coe_smul,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, scaledFbmAreaKer_apply hH,
      scaledFbmKer_apply]

/-- Forward-time optimal trajectory `t ↦ fpAreaFixedTOptimalPath D H A L T (T - t)`. -/
@[expose] noncomputable def fpAreaForwardOptimalPath (D H A L T : ℝ)
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] (t : ℝ) : ℝ :=
  fpAreaFixedTOptimalPath D H A L T (T - t)

@[simp, grind =] theorem fpAreaForwardOptimalPath_apply (D H A L T : ℝ)
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] (t : ℝ) :
    fpAreaForwardOptimalPath D H A L T t = fpAreaFixedTOptimalPath D H A L T (T - t) := rfl

theorem fpAreaForwardOptimalPath_def (D H A L T : ℝ)
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] :
    fpAreaForwardOptimalPath D H A L T = fun t ↦ fpAreaFixedTOptimalPath D H A L T (T - t) := rfl

/-- Minimum geometrical-optics action `S_T(A, L)` at fixed first-passage time `T`. -/
@[expose] noncomputable def fpAreaFixedTAction (D H A L T : ℝ) : ℝ :=
  (2 * A ^ 2 * (1 + H) - 2 * A * (1 + H) * L * T + L ^ 2 * T ^ 2) /
    (2 * D * (1 - H) * T ^ (2 + 2 * H))

@[simp, grind =] theorem fpAreaFixedTAction_apply (D H A L T : ℝ) : fpAreaFixedTAction D H A L T =
    (2 * A ^ 2 * (1 + H) - 2 * A * (1 + H) * L * T + L ^ 2 * T ^ 2) /
      (2 * D * (1 - H) * T ^ (2 + 2 * H)) := rfl

theorem fpAreaFixedTAction_def (D H A L T : ℝ) : fpAreaFixedTAction D H A L T =
    (2 * A ^ 2 * (1 + H) - 2 * A * (1 + H) * L * T + L ^ 2 * T ^ 2) /
      (2 * D * (1 - H) * T ^ (2 + 2 * H)) := rfl

/-- The reversed-time fixed-`T` optimal path vanishes at `t = 0` (`H ≠ 0`). -/
theorem fpAreaFixedTOptimalPath_zero (D : ℝ) {H : ℝ}
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (hH : H ≠ 0) (A L T : ℝ) : fpAreaFixedTOptimalPath D H A L T 0 = 0 :=
  scaledFbmRKHS_apply_zero hH _

/-- The reversed-time fixed-`T` optimal path satisfies `x_*(T) = L` (`0 < D`, `0 < H < 1`,
`0 < T`). -/
theorem fpAreaFixedTOptimalPath_T {D H : ℝ} [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (hD : 0 < D) (hH0 : 0 < H) (hH1 : H < 1) (A L : ℝ) {T : ℝ} (hT : 0 < T) :
    fpAreaFixedTOptimalPath D H A L T T = L := by
  have hT1 : T ^ (1 + 2 * H) = T * T ^ (2 * H) := by
    rw [fp_rpow_one_add hT, show 2 * H + 1 = 1 + 2 * H by ring]
  have hT2 : T ^ (2 + 2 * H) = T * T ^ (1 + 2 * H) := by
    rw [fp_rpow_one_add hT, show 1 + 2 * H + 1 = 2 + 2 * H by ring]
  rw [← inner_scaledFbmKer D H T, fpAreaFixedTOptimalPath_def, inner_add_left, inner_smul_left,
    inner_smul_left, conj_trivial, conj_trivial, inner_scaledFbmAreaKer_scaledFbmKer hH0 hT.le,
    inner_scaledFbmKer_scaledFbmKer, scaledTwoSidedFbmCov_self D hH0.ne', abs_of_pos hT,
      fpAreaFixedTMu_apply,
    fpAreaFixedTLambda_apply, show 2 * H + 1 = 1 + 2 * H by ring, hT2, hT1]
  field_simp [hD.ne', (sub_pos.mpr hH1).ne', hT.ne', (Real.rpow_pos_of_pos hT (2 * H)).ne']; ring

/-- The reversed-time fixed-`T` optimal path satisfies `∫ t in 0..T, x_*(t) = A` (`0 < D`,
`0 < H < 1`, `0 < T`). -/
theorem fpAreaFixedTOptimalPath_area {D H : ℝ} [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (hD : 0 < D) (hH0 : 0 < H) (hH1 : H < 1) (A L : ℝ) {T : ℝ} (hT : 0 < T) :
    ∫ t in (0 : ℝ)..T, fpAreaFixedTOptimalPath D H A L T t = A := by
  have hT2 : T ^ (2 + 2 * H) = T * T ^ (1 + 2 * H) := by
    rw [fp_rpow_one_add hT, show 1 + 2 * H + 1 = 2 + 2 * H by ring]
  rw [← inner_scaledFbmAreaKer_left hH0, fpAreaFixedTOptimalPath_def, inner_add_right,
    inner_smul_right,
    inner_smul_right, inner_scaledFbmAreaKer_self hH0 hT.le,
      inner_scaledFbmAreaKer_scaledFbmKer hH0 hT.le,
    fpAreaFixedTMu_apply, fpAreaFixedTLambda_apply, show 2 * H + 2 = 2 + 2 * H by ring,
    show 2 * H + 1 = 1 + 2 * H by ring, hT2]
  field_simp [hD.ne', (sub_pos.mpr hH1).ne', (by linarith : 1 + H ≠ 0), hT.ne',
    (Real.rpow_pos_of_pos hT (1 + 2 * H)).ne']; ring

/-- Source erratum witness: with the printed sign `2 A (1 + H) - 2 L T` for `λ`, the path at
`H = 1 / 2, A = 0, L = 1, T = 1` (`D > 0`) evaluates to `-7 ≠ 1` at `t = 1`. -/
theorem fpAreaFixedTLambda_source_sign_discrepancy {D : ℝ}
    [Fact (scaledTwoSidedFbmOpKernel D (1 / 2)).PosSemidef] (hD : 0 < D) :
    let mu_src := fpAreaFixedTMu D (1 / 2) 0 1 1
    let lam_src := (2 * (0 : ℝ) * (1 + (1 / 2 : ℝ)) - 2 * 1 * 1) /
      (D * (1 - (1 / 2 : ℝ)) * (1 : ℝ) ^ (1 + 2 * (1 / 2 : ℝ)))
    let x_src : ScaledFbmRKHS D (1 / 2) := (mu_src / 2) • scaledFbmAreaKer D (1 / 2) 0 1 +
      (lam_src / 2) • scaledFbmKer D (1 / 2) 1
    x_src 1 = -7 ∧ x_src 1 ≠ 1 := by
  intro mu_src lam_src x_src
  have hval : x_src 1 = -7 := by
    dsimp only [x_src, mu_src, lam_src]
    rw [← inner_scaledFbmKer D (1 / 2) 1, inner_add_left, inner_smul_left, inner_smul_left,
      conj_trivial, conj_trivial,
        inner_scaledFbmAreaKer_scaledFbmKer (by norm_num) (by norm_num : (0 : ℝ) ≤ 1),
      inner_scaledFbmKer_scaledFbmKer, scaledTwoSidedFbmCov_self D (by norm_num), abs_one,
        fpAreaFixedTMu_apply]
    simp only [Real.one_rpow]
    field_simp [hD.ne', (by norm_num : (1 : ℝ) - 1 / 2 ≠ 0)]; ring
  exact ⟨hval, by rw [hval]; norm_num⟩

private lemma inner_fpAreaFixedTOptimalPath_left {D H : ℝ}
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef] (hH0 : 0 < H) (A L T : ℝ)
      (h : ScaledFbmRKHS D H) :
    ⟪fpAreaFixedTOptimalPath D H A L T, h⟫ =
      (fpAreaFixedTMu D H A L T / 2) * (∫ t in (0 : ℝ)..T, h t) +
        (fpAreaFixedTLambda D H A L T / 2) * h T := by
  rw [fpAreaFixedTOptimalPath_def, inner_add_left, inner_smul_left, inner_smul_left,
    conj_trivial, conj_trivial, inner_scaledFbmAreaKer_left hH0, scaledFbmKer_inner]

/-- Exact action evaluation: `fbmAction D H (fpAreaFixedTOptimalPath D H A L T)` equals
`fpAreaFixedTAction D H A L T` (`0 < D`, `0 < H < 1`, `0 < T`). -/
theorem fbmAction_fpAreaFixedTOptimalPath {D H : ℝ}
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (hD : 0 < D) (hH0 : 0 < H) (hH1 : H < 1) (A L : ℝ) {T : ℝ} (hT : 0 < T) :
    fbmAction D H (fpAreaFixedTOptimalPath D H A L T) = fpAreaFixedTAction D H A L T := by
  have hT2 : T ^ (2 + 2 * H) = T * T ^ (1 + 2 * H) := by
    rw [fp_rpow_one_add hT, show 1 + 2 * H + 1 = 2 + 2 * H by ring]
  rw [fbmAction_apply, ← real_inner_self_eq_norm_sq, inner_fpAreaFixedTOptimalPath_left hH0,
    fpAreaFixedTOptimalPath_area hD hH0 hH1 A L hT, fpAreaFixedTOptimalPath_T hD hH0 hH1 A L hT,
    fpAreaFixedTMu_apply, fpAreaFixedTLambda_apply, fpAreaFixedTAction_apply, hT2]
  field_simp [hD.ne', (sub_pos.mpr hH1).ne', hT.ne', (Real.rpow_pos_of_pos hT (1 + 2 * H)).ne']
  ring

/-- **Fixed-`T` Variational Lower Bound (equality constraints)**: for `0 < D`, `0 < H < 1`,
`0 < T`, and `f : ScaledFbmRKHS D H` with `f T = L` and `∫ t in 0..T, f t = A`,
`fpAreaFixedTAction D H A L T ≤ fbmAction D H f`. -/
theorem fpAreaFixedTAction_le_fbmAction {D H A L T : ℝ}
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (hD : 0 < D) (hH0 : 0 < H) (hH1 : H < 1) (hT : 0 < T)
    {f : ScaledFbmRKHS D H} (hfT : f T = L) (hfA : ∫ t in (0 : ℝ)..T, f t = A) :
    fpAreaFixedTAction D H A L T ≤ fbmAction D H f := by
  set g := fpAreaFixedTOptimalPath D H A L T
  have horth : ⟪g, f - g⟫ = 0 := by
    rw [inner_sub_right, inner_fpAreaFixedTOptimalPath_left hH0,
      inner_fpAreaFixedTOptimalPath_left hH0, hfA, hfT,
      fpAreaFixedTOptimalPath_area hD hH0 hH1 A L hT,
      fpAreaFixedTOptimalPath_T hD hH0 hH1 A L hT, sub_self]
  rw [fbmAction_sub_eq D H f g, horth, add_zero,
    fbmAction_fpAreaFixedTOptimalPath hD hH0 hH1 A L hT]
  linarith [fbmAction_nonneg D H (f - g)]

end FixedTOptimization

section OptimalTimeAndSigma

/-- Optimal first-passage time `T(H)` minimizing the fixed-`T` action under positivity
(`arXiv:2204.01112v1`, Eqs. (`\ref{Tless}`)--(`\ref{Tmore}`)). -/
@[expose] noncomputable def fpOptimalTime (H A L : ℝ) : ℝ :=
  if H ≤ 1 / 2 then 2 * A * (1 + H) / L else A * (1 + H) / (H * L)

@[simp, grind =] theorem fpOptimalTime_apply (H A L : ℝ) : fpOptimalTime H A L =
    if H ≤ 1 / 2 then 2 * A * (1 + H) / L else A * (1 + H) / (H * L) := rfl

theorem fpOptimalTime_def (H A L : ℝ) : fpOptimalTime H A L =
    if H ≤ 1 / 2 then 2 * A * (1 + H) / L else A * (1 + H) / (H * L) := rfl

/-- Positivity of `fpOptimalTime H A L` for `0 < H`, `0 < A`, `0 < L`. -/
theorem fpOptimalTime_pos {H A L : ℝ} (hH0 : 0 < H) (hA : 0 < A) (hL : 0 < L) :
    0 < fpOptimalTime H A L := by rw [fpOptimalTime_apply]; split_ifs <;> positivity

/-- Universal dimensionless first-passage area exponent `σ(H)` (`arXiv:2204.01112v1`,
Eqs. (`\ref{sigmaless}`)--(`\ref{sigmamore}`)). -/
@[expose] noncomputable def fpAreaSigma (H : ℝ) : ℝ :=
  if H ≤ 1 / 2 then 1 / (2 ^ (2 + 2 * H) * (1 - H ^ 2) * (1 + H) ^ (2 * H))
  else H ^ (2 * H) / (2 * (1 + H) ^ (1 + 2 * H))

@[simp, grind =] theorem fpAreaSigma_apply (H : ℝ) : fpAreaSigma H =
    if H ≤ 1 / 2 then 1 / (2 ^ (2 + 2 * H) * (1 - H ^ 2) * (1 + H) ^ (2 * H))
    else H ^ (2 * H) / (2 * (1 + H) ^ (1 + 2 * H)) := rfl

theorem fpAreaSigma_def (H : ℝ) : fpAreaSigma H =
    if H ≤ 1 / 2 then 1 / (2 ^ (2 + 2 * H) * (1 - H ^ 2) * (1 + H) ^ (2 * H))
    else H ^ (2 * H) / (2 * (1 + H) ^ (1 + 2 * H)) := rfl

/-- Positivity of `fpAreaSigma H` for `0 < H < 1`. -/
theorem fpAreaSigma_pos {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) : 0 < fpAreaSigma H := by
  rw [fpAreaSigma_apply]; split_ifs
  · have := Real.rpow_pos_of_pos two_pos (2 + 2 * H)
    have := Real.rpow_pos_of_pos (by linarith : 0 < 1 + H) (2 * H)
    have : 0 < 1 - H ^ 2 := by nlinarith
    positivity
  · have := Real.rpow_pos_of_pos hH0 (2 * H)
    have := Real.rpow_pos_of_pos (by linarith : 0 < 1 + H) (1 + 2 * H)
    positivity

/-- Minimum first-passage area action `S(A, L) = σ(H) * L ^ (2 + 2 * H) / (D * A ^ (2 * H))`
(`arXiv:2204.01112v1`, Eq. (`\ref{SA}`)). -/
@[expose] noncomputable def fpAreaAction (D H A L : ℝ) : ℝ :=
  fpAreaSigma H * (L ^ (2 + 2 * H) / (D * A ^ (2 * H)))

@[simp, grind =] theorem fpAreaAction_apply (D H A L : ℝ) :
    fpAreaAction D H A L = fpAreaSigma H * (L ^ (2 + 2 * H) / (D * A ^ (2 * H))) := rfl

theorem fpAreaAction_def (D H A L : ℝ) :
    fpAreaAction D H A L = fpAreaSigma H * (L ^ (2 + 2 * H) / (D * A ^ (2 * H))) := rfl

/-- Positivity of `fpAreaAction D H A L` for `0 < D`, `0 < H < 1`, `0 < A`, `0 < L`. -/
theorem fpAreaAction_pos {D H A L : ℝ} (hD : 0 < D) (hH0 : 0 < H) (hH1 : H < 1)
    (hA : 0 < A) (hL : 0 < L) : 0 < fpAreaAction D H A L := by
  have := fpAreaSigma_pos hH0 hH1; have := Real.rpow_pos_of_pos hL (2 + 2 * H)
  have := Real.rpow_pos_of_pos hA (2 * H); rw [fpAreaAction_apply]; positivity

/-- Evaluating `fpAreaFixedTAction` at `T = fpOptimalTime H A L` yields `fpAreaAction D H A L`. -/
theorem fpAreaFixedTAction_fpOptimalTime_eq_fpAreaAction {D H A L : ℝ}
    (hD : 0 < D) (hH0 : 0 < H) (hH1 : H < 1) (hA : 0 < A) (hL : 0 < L) :
    fpAreaFixedTAction D H A L (fpOptimalTime H A L) = fpAreaAction D H A L := by
  have h1pH : 0 < 1 + H := by linarith
  have h1mH : 0 < 1 - H := sub_pos.mpr hH1
  have hAp : A ^ (2 + 2 * H) = A ^ 2 * A ^ (2 * H) := by rw [Real.rpow_add hA, Real.rpow_two]
  have hApos : A ^ (2 * H) ≠ 0 := (Real.rpow_pos_of_pos hA _).ne'
  have hLpos : L ^ (2 + 2 * H) ≠ 0 := (Real.rpow_pos_of_pos hL _).ne'
  rw [fpAreaFixedTAction_apply, fpAreaAction_apply, fpOptimalTime_apply, fpAreaSigma_apply]
  split_ifs
  · rw [Real.div_rpow (by positivity) hL.le, Real.mul_rpow (by positivity) h1pH.le,
      Real.mul_rpow zero_le_two hA.le, hAp,
      show (1 + H) ^ (2 + 2 * H) = (1 + H) ^ 2 * (1 + H) ^ (2 * H) by
        rw [Real.rpow_add h1pH, Real.rpow_two]]
    field_simp [hD.ne', h1mH.ne', h1pH.ne', hA.ne', hL.ne',
      (Real.rpow_pos_of_pos two_pos _).ne', hApos, hLpos,
      (Real.rpow_pos_of_pos h1pH _).ne', (by nlinarith : 1 - H ^ 2 ≠ 0)]; ring
  · rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow hA.le h1pH.le,
      Real.mul_rpow hH0.le hL.le, hAp,
      show H ^ (2 + 2 * H) = H ^ 2 * H ^ (2 * H) by rw [Real.rpow_add hH0, Real.rpow_two],
      show (1 + H) ^ (2 + 2 * H) = (1 + H) * (1 + H) ^ (1 + 2 * H) by
        rw [fp_rpow_one_add h1pH, show 1 + 2 * H + 1 = 2 + 2 * H by ring]]
    field_simp [hD.ne', hH0.ne', h1mH.ne', h1pH.ne', hA.ne', hL.ne', hApos,
      (Real.rpow_pos_of_pos hH0 _).ne', hLpos, (Real.rpow_pos_of_pos h1pH _).ne']; ring

/-- Standard Brownian (`H = 1 / 2`) optimal first-passage time `T(1 / 2) = 3 * A / L`. -/
theorem fpOptimalTime_half (A L : ℝ) : fpOptimalTime (1 / 2) A L = 3 * A / L := by
  rw [fpOptimalTime_apply, ite_eq_left le_rfl]; ring

/-- Standard Brownian (`H = 1 / 2`) universal exponent `σ(1 / 2) = 1 / 9`. -/
theorem fpAreaSigma_half : fpAreaSigma (1 / 2) = 1 / 9 := by
  rw [fpAreaSigma_apply, ite_eq_left le_rfl,
    show (2 : ℝ) + 2 * (1 / 2) = (3 : ℕ) by norm_num, Real.rpow_natCast,
    show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
  norm_num

/-- Standard Brownian (`H = 1 / 2`) minimum action `S(A, L) = L ^ 3 / (9 * D * A)`
(`arXiv:2204.01112v1`, Eq. (`\ref{fphalf}`)). -/
theorem fpAreaAction_half (D A L : ℝ) : fpAreaAction D (1 / 2) A L = L ^ 3 / (9 * D * A) := by
  rw [fpAreaAction_apply, fpAreaSigma_half,
    show (2 : ℝ) + 2 * (1 / 2) = (3 : ℕ) by norm_num, Real.rpow_natCast,
    show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
  ring

private lemma continuousAt_fpAreaSigma_left {H₀ : ℝ} (h1p : 0 < 1 + H₀) (hden : 1 - H₀ ^ 2 ≠ 0) :
    ContinuousAt (fun H : ℝ ↦ 1 / (2 ^ (2 + 2 * H) * (1 - H ^ 2) * (1 + H) ^ (2 * H))) H₀ :=
  continuousAt_const.div ((((Real.continuousAt_const_rpow two_ne_zero).comp (by fun_prop)).mul
    (by fun_prop)).mul ((continuousAt_const.add continuousAt_id).rpow
      (by fun_prop) (Or.inl h1p.ne')))
    (mul_ne_zero (mul_ne_zero (Real.rpow_pos_of_pos two_pos _).ne' hden)
      (Real.rpow_pos_of_pos h1p _).ne')

private lemma continuousAt_fpAreaSigma_right {H₀ : ℝ} (hH₀ : 0 < H₀) (h1p : 0 < 1 + H₀) :
    ContinuousAt (fun H : ℝ ↦ H ^ (2 * H) / (2 * (1 + H) ^ (1 + 2 * H))) H₀ :=
  (continuousAt_id.rpow (by fun_prop) (Or.inl hH₀.ne')).div
    (continuousAt_const.mul ((continuousAt_const.add continuousAt_id).rpow
      (by fun_prop) (Or.inl h1p.ne')))
    (mul_ne_zero two_ne_zero (Real.rpow_pos_of_pos h1p _).ne')

/-- Continuity of `fpAreaSigma` at `H = 1 / 2` (both branches equal `1 / 9`). -/
theorem fpAreaSigma_continuousAt_half : ContinuousAt fpAreaSigma (1 / 2) := by
  have hv₁ : 1 / ((2 : ℝ) ^ (2 + 2 * (1 / 2 : ℝ)) * (1 - (1 / 2 : ℝ) ^ 2) *
      (1 + (1 / 2 : ℝ)) ^ (2 * (1 / 2 : ℝ))) = 1 / 9 := by
    rw [show (2 : ℝ) + 2 * (1 / 2) = (3 : ℕ) by norm_num, Real.rpow_natCast,
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]; norm_num
  have hv₂ : (1 / 2 : ℝ) ^ (2 * (1 / 2 : ℝ)) /
      (2 * (1 + (1 / 2 : ℝ)) ^ (1 + 2 * (1 / 2 : ℝ))) = 1 / 9 := by
    rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one,
      show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
  have hleft : Tendsto fpAreaSigma (𝓝[≤] (1 / 2)) (𝓝 (1 / 9)) :=
    ((hv₁ ▸ (continuousAt_fpAreaSigma_left (H₀ := 1 / 2)
        (by norm_num) (by norm_num)).tendsto).mono_left nhdsWithin_le_nhds).congr' (by
      filter_upwards [self_mem_nhdsWithin] with H (hH : H ≤ 1 / 2)
      rw [fpAreaSigma_apply, ite_eq_left hH])
  have hright : Tendsto fpAreaSigma (𝓝[>] (1 / 2)) (𝓝 (1 / 9)) :=
    ((hv₂ ▸ (continuousAt_fpAreaSigma_right (H₀ := 1 / 2)
        (by norm_num) (by norm_num)).tendsto).mono_left nhdsWithin_le_nhds).congr' (by
      filter_upwards [self_mem_nhdsWithin] with H (hH : 1 / 2 < H)
      rw [fpAreaSigma_apply, ite_eq_right (not_le.mpr hH)])
  rw [ContinuousAt, fpAreaSigma_half, ← nhdsLE_sup_nhdsGT (1 / 2 : ℝ), tendsto_sup]
  exact ⟨hleft, hright⟩

/-- Boundary limit `H → 0⁺` of `fpAreaSigma`: `σ(H) → 1 / 4`. -/
theorem tendsto_fpAreaSigma_zero : Tendsto fpAreaSigma (𝓝[>] 0) (𝓝 (1 / 4)) := by
  have hv₁ : 1 / ((2 : ℝ) ^ (2 + 2 * (0 : ℝ)) * (1 - (0 : ℝ) ^ 2) *
      (1 + (0 : ℝ)) ^ (2 * (0 : ℝ))) = 1 / 4 := by norm_num
  refine ((hv₁ ▸ (continuousAt_fpAreaSigma_left (H₀ := 0)
    (by norm_num) (by norm_num)).tendsto).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with H hH
  rw [fpAreaSigma_apply, ite_eq_left hH.le]

/-- Boundary limit `H → 1⁻` of `fpAreaSigma`: `σ(H) → 1 / 16` (matching Fig. `\ref{sigma}`). -/
theorem tendsto_fpAreaSigma_one : Tendsto fpAreaSigma (𝓝[<] 1) (𝓝 (1 / 16)) := by
  have hv₂ : (1 : ℝ) ^ (2 * (1 : ℝ)) / (2 * (1 + (1 : ℝ)) ^ (1 + 2 * (1 : ℝ))) = 1 / 16 := by
    rw [show (1 : ℝ) + 2 * 1 = (3 : ℕ) by norm_num, show (2 : ℝ) * 1 = (2 : ℕ) by norm_num,
      Real.rpow_natCast, Real.rpow_natCast]; norm_num
  refine ((hv₂ ▸ (continuousAt_fpAreaSigma_right (H₀ := 1)
    one_pos (by norm_num)).tendsto).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with H hH
  rw [fpAreaSigma_apply, ite_eq_right (not_le.mpr hH)]

private lemma hasDerivAt_one_sub_rpow (p : ℝ) {s : ℝ} (hs : s < 1) :
    HasDerivAt (fun x : ℝ ↦ (1 - x) ^ p) (-p * (1 - s) ^ (p - 1)) s :=
  ((Real.hasDerivAt_rpow_const (p := p) (Or.inl (sub_pos.mpr hs).ne')).comp s
    ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s))).congr_deriv (by ring)

private lemma fpProfile_le_half_bounds {H u : ℝ} (hH0 : 0 < H) (hH_half : H ≤ 1 / 2)
    (hu0 : 0 < u) (hu1 : u < 1) :
    0 < (1 - 2 * H) * (2 * H + 1) * u ^ (2 * H) + (2 * H + 1) * (1 - (1 - u) ^ (2 * H)) -
          2 * H * (1 - u ^ (2 * H + 1) - (1 - u) ^ (2 * H + 1)) ∧
    (1 - 2 * H) * (2 * H + 1) * u ^ (2 * H) + (2 * H + 1) * (1 - (1 - u) ^ (2 * H)) -
          2 * H * (1 - u ^ (2 * H + 1) - (1 - u) ^ (2 * H + 1)) < 2 * (1 - H) * (2 * H + 1) := by
  let N : ℝ → ℝ := fun s ↦ (1 - 2 * H) * (2 * H + 1) * s ^ (2 * H) +
    (2 * H + 1) * (1 - (1 - s) ^ (2 * H)) - 2 * H * (1 - s ^ (2 * H + 1) - (1 - s) ^ (2 * H + 1))
  have hN_smono : StrictMonoOn N (Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      (by dsimp only [N]; fun_prop (disch := linarith)) fun s hs ↦ ?_
    rw [interior_Icc] at hs
    have h1s : 0 < 1 - s := sub_pos.mpr hs.2
    have hder : HasDerivAt N (2 * H * (2 * H + 1) *
        ((1 - 2 * H) * s ^ (2 * H - 1) + s ^ (2 * H) + s * (1 - s) ^ (2 * H - 1))) s := by
      refine ((((Real.hasDerivAt_rpow_const (Or.inl hs.1.ne')).const_mul _).add
        (((hasDerivAt_const s (1 : ℝ)).sub
          (hasDerivAt_one_sub_rpow (2 * H) hs.2)).const_mul _)).sub
        ((((hasDerivAt_const s (1 : ℝ)).sub (Real.hasDerivAt_rpow_const (Or.inl hs.1.ne'))).sub
          (hasDerivAt_one_sub_rpow (2 * H + 1) hs.2)).const_mul _)).congr_deriv ?_
      rw [show (2 * H + 1 : ℝ) - 1 = 2 * H by ring,
        show (1 - s) ^ (2 * H) = (1 - s) * (1 - s) ^ (2 * H - 1) by
          rw [fp_rpow_one_add h1s, show 2 * H - 1 + 1 = 2 * H by ring]]; ring
    rw [hder.deriv]
    exact mul_pos (by positivity) (add_pos (add_pos_of_nonneg_of_pos
      (mul_nonneg (by linarith) (Real.rpow_nonneg hs.1.le _)) (Real.rpow_pos_of_pos hs.1 _))
      (mul_pos hs.1 (Real.rpow_pos_of_pos h1s _)))
  have hN0 : N 0 = 0 := by simp [N, Real.zero_rpow (by positivity : 2 * H ≠ 0),
    Real.zero_rpow (by linarith : 2 * H + 1 ≠ 0)]
  have hN1 : N 1 = 2 * (1 - H) * (2 * H + 1) := by
    simp only [N, sub_self, Real.zero_rpow (by positivity : 2 * H ≠ 0),
      Real.zero_rpow (by linarith : 2 * H + 1 ≠ 0), Real.one_rpow]; ring
  have h1 := hN_smono ⟨le_rfl, zero_le_one⟩ ⟨hu0.le, hu1.le⟩ hu0
  have h2 := hN_smono ⟨hu0.le, hu1.le⟩ ⟨zero_le_one, le_rfl⟩ hu1
  rw [hN0] at h1; rw [hN1] at h2; exact ⟨h1, h2⟩

private lemma fpProfile_gt_half_bounds {H u : ℝ} (hH_half : 1 / 2 < H) (hu0 : 0 < u) (hu1 : u < 1) :
    0 < 2 * H + u ^ (2 * H + 1) + (1 - u) ^ (2 * H + 1) - (2 * H + 1) * (1 - u) ^ (2 * H) ∧
    2 * H + u ^ (2 * H + 1) + (1 - u) ^ (2 * H + 1) - (2 * H + 1) * (1 - u) ^ (2 * H) <
      2 * H + 1 := by
  let Q : ℝ → ℝ := fun s ↦
    2 * H + s ^ (2 * H + 1) + (1 - s) ^ (2 * H + 1) - (2 * H + 1) * (1 - s) ^ (2 * H)
  have hQ_smono : StrictMonoOn Q (Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      (by dsimp only [Q]; fun_prop (disch := linarith)) fun s hs ↦ ?_
    rw [interior_Icc] at hs
    have h1s : 0 < 1 - s := sub_pos.mpr hs.2
    have hder : HasDerivAt Q ((2 * H + 1) *
        (s ^ (2 * H) + (2 * H - (1 - s)) * (1 - s) ^ (2 * H - 1))) s := by
      refine ((((hasDerivAt_const s (2 * H)).add
        (Real.hasDerivAt_rpow_const (Or.inl hs.1.ne'))).add
        (hasDerivAt_one_sub_rpow (2 * H + 1) hs.2)).sub
        ((hasDerivAt_one_sub_rpow (2 * H) hs.2).const_mul (2 * H + 1))).congr_deriv ?_
      rw [show (2 * H + 1 : ℝ) - 1 = 2 * H by ring,
        show (1 - s) ^ (2 * H) = (1 - s) * (1 - s) ^ (2 * H - 1) by
          rw [fp_rpow_one_add h1s, show 2 * H - 1 + 1 = 2 * H by ring]]; ring
    rw [hder.deriv]
    exact mul_pos (by linarith) (add_pos (Real.rpow_pos_of_pos hs.1 _)
      (mul_pos (by linarith [hs.1, hH_half]) (Real.rpow_pos_of_pos h1s _)))
  have hQ0 : Q 0 = 0 := by simp [Q, Real.zero_rpow (by linarith : 2 * H + 1 ≠ 0)]
  have hQ1 : Q 1 = 2 * H + 1 := by
    simp only [Q, sub_self, Real.zero_rpow (by linarith : 2 * H + 1 ≠ 0),
      Real.zero_rpow (by linarith : 2 * H ≠ 0), Real.one_rpow]; ring
  have h1 := hQ_smono ⟨le_rfl, zero_le_one⟩ ⟨hu0.le, hu1.le⟩ hu0
  have h2 := hQ_smono ⟨hu0.le, hu1.le⟩ ⟨zero_le_one, le_rfl⟩ hu1
  rw [hQ0] at h1; rw [hQ1] at h2; exact ⟨h1, h2⟩

/-- **Strict Positivity and Upper Bound of the Optimal Path on `(0, T(H))`**: for `0 < D`,
`0 < H < 1`, `0 < A`, `0 < L`, at `T = fpOptimalTime H A L`, `0 < x_*(t) < L` on `(0, T(H))`. -/
theorem fpAreaOptimalPath_pos_on_Ioo {D H A L : ℝ}
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (hD : 0 < D) (hH0 : 0 < H) (hH1 : H < 1) (hA : 0 < A) (hL : 0 < L)
    {t : ℝ} (ht : t ∈ Ioo 0 (fpOptimalTime H A L)) :
    0 < fpAreaFixedTOptimalPath D H A L (fpOptimalTime H A L) t ∧
      fpAreaFixedTOptimalPath D H A L (fpOptimalTime H A L) t < L := by
  set T := fpOptimalTime H A L; have hT : 0 < T := fpOptimalTime_pos hH0 hA hL
  let u : ℝ := t / T
  have hu0 : 0 < u := div_pos ht.1 hT; have hu1 : u < 1 := (div_lt_one hT).mpr ht.2
  have h1u0 : 0 < 1 - u := sub_pos.mpr hu1
  have ht_eq : t = u * T := (div_mul_cancel₀ t hT.ne').symm
  have hTt_eq : T - t = (1 - u) * T := by rw [ht_eq]; ring
  have h2H1_pos : 0 < 2 * H + 1 := by linarith
  have h1mH_pos : 0 < 1 - H := sub_pos.mpr hH1
  have hT2H_pos : 0 < T ^ (2 * H) := Real.rpow_pos_of_pos hT _
  have hT1_eq : T ^ (1 + 2 * H) = T * T ^ (2 * H) := by
    rw [fp_rpow_one_add hT, show 2 * H + 1 = 1 + 2 * H by ring]
  have hT2_eq : T ^ (2 + 2 * H) = T * T ^ (1 + 2 * H) := by
    rw [fp_rpow_one_add hT, show 1 + 2 * H + 1 = 2 + 2 * H by ring]
  have hint_t : ∫ s in (0 : ℝ)..T, scaledTwoSidedFbmCov D H t s = D * T * T ^ (2 * H) *
      ((1 - u ^ (2 * H + 1) - (1 - u) ^ (2 * H + 1)) / (2 * H + 1) + u ^ (2 * H)) := by
    rw [fp_integral_twoSidedFbmCov_Icc hH0 ht.1.le ht.2.le, hTt_eq, ht_eq,
      Real.mul_rpow hu0.le hT.le, Real.mul_rpow h1u0.le hT.le, Real.mul_rpow hu0.le hT.le,
      ← fp_rpow_one_add hT]; ring
  have hcov_tT : scaledTwoSidedFbmCov D H t T =
      D * T ^ (2 * H) * (u ^ (2 * H) + 1 - (1 - u) ^ (2 * H)) := by
    rw [scaledTwoSidedFbmCov_apply, abs_of_pos ht.1, abs_of_pos hT, abs_of_pos (sub_pos.mpr ht.2),
      hTt_eq, ht_eq, Real.mul_rpow hu0.le hT.le, Real.mul_rpow h1u0.le hT.le]; ring
  by_cases hle : H ≤ 1 / 2
  · have hLT : L * T = 2 * A * (1 + H) := by
      dsimp only [T]; rw [fpOptimalTime_apply, ite_eq_left hle]; field_simp [hL.ne']
    have hmu : fpAreaFixedTMu D H A L T = -2 * H * L / (D * (1 - H) * T ^ (1 + 2 * H)) := by
      rw [fpAreaFixedTMu_apply, hT2_eq,
        show 2 * (1 + H) * (2 * A - L * T) = -2 * H * L * T by nlinarith]
      field_simp [hD.ne', h1mH_pos.ne', hT.ne', (Real.rpow_pos_of_pos hT (1 + 2 * H)).ne']
    have hlam : fpAreaFixedTLambda D H A L T = L / (D * (1 - H) * T ^ (2 * H)) := by
      rw [fpAreaFixedTLambda_apply, hT1_eq, show 2 * L * T - 2 * A * (1 + H) = L * T by linarith]
      field_simp [hD.ne', h1mH_pos.ne', hT.ne', hT2H_pos.ne']
    rw [show fpAreaFixedTOptimalPath D H A L T t = (L / (2 * (1 - H) * (2 * H + 1))) *
        ((1 - 2 * H) * (2 * H + 1) * u ^ (2 * H) + (2 * H + 1) * (1 - (1 - u) ^ (2 * H)) -
          2 * H * (1 - u ^ (2 * H + 1) - (1 - u) ^ (2 * H + 1))) by
      rw [fpAreaFixedTOptimalPath_apply hH0, hmu, hlam, hint_t, hcov_tT, hT1_eq]
      field_simp [hD.ne', h1mH_pos.ne', h2H1_pos.ne', hT.ne', hT2H_pos.ne']; ring]
    obtain ⟨hlo, hhi⟩ := fpProfile_le_half_bounds hH0 hle hu0 hu1
    have hden_pos : 0 < 2 * (1 - H) * (2 * H + 1) := by positivity
    exact ⟨mul_pos (div_pos hL hden_pos) hlo,
      (mul_lt_mul_of_pos_left hhi (div_pos hL hden_pos)).trans_eq (div_mul_cancel₀ L hden_pos.ne')⟩
  · push Not at hle
    have hHLT : H * L * T = A * (1 + H) := by
      dsimp only [T]; rw [fpOptimalTime_apply, ite_eq_right (not_le.mpr hle)]
      field_simp [hH0.ne', hL.ne']
    have hmu : fpAreaFixedTMu D H A L T = -2 * L / (D * T ^ (1 + 2 * H)) := by
      rw [fpAreaFixedTMu_apply, hT2_eq,
        show 2 * (1 + H) * (2 * A - L * T) = -2 * L * (1 - H) * T by nlinarith]
      field_simp [hD.ne', h1mH_pos.ne', hT.ne', (Real.rpow_pos_of_pos hT (1 + 2 * H)).ne']
    have hlam : fpAreaFixedTLambda D H A L T = 2 * L / (D * T ^ (2 * H)) := by
      rw [fpAreaFixedTLambda_apply, hT1_eq,
        show 2 * L * T - 2 * A * (1 + H) = 2 * L * (1 - H) * T by nlinarith]
      field_simp [hD.ne', h1mH_pos.ne', hT.ne', hT2H_pos.ne']
    rw [show fpAreaFixedTOptimalPath D H A L T t = (L / (2 * H + 1)) *
        (2 * H + u ^ (2 * H + 1) + (1 - u) ^ (2 * H + 1) - (2 * H + 1) * (1 - u) ^ (2 * H)) by
      rw [fpAreaFixedTOptimalPath_apply hH0, hmu, hlam, hint_t, hcov_tT, hT1_eq]
      field_simp [hD.ne', h2H1_pos.ne', hT.ne', hT2H_pos.ne']; ring]
    obtain ⟨hlo, hhi⟩ := fpProfile_gt_half_bounds hle hu0 hu1
    exact ⟨mul_pos (div_pos hL h2H1_pos) hlo,
      (mul_lt_mul_of_pos_left hhi (div_pos hL h2H1_pos)).trans_eq (div_mul_cancel₀ L h2H1_pos.ne')⟩

/-- Standard Brownian (`H = 1 / 2`) reversed-time optimal path at `T = 3 * A / L`. -/
theorem fpAreaOptimalPath_half {D A L : ℝ} [Fact (scaledTwoSidedFbmOpKernel D (1 / 2)).PosSemidef]
    (hD : 0 < D) (hA : 0 < A) (hL : 0 < L) (t : ℝ) :
    fpAreaFixedTOptimalPath D (1 / 2) A L (fpOptimalTime (1 / 2) A L) t =
      if t ≤ 0 then 0 else if t ≤ 3 * A / L then L * (L * t / (3 * A)) ^ 2 else L := by
  have hT : 0 < 3 * A / L := by positivity
  rw [fpOptimalTime_half, fpAreaFixedTOptimalPath_apply (by norm_num : (0 : ℝ) < 1 / 2),
    fpAreaFixedTMu_apply, fpAreaFixedTLambda_apply, fp_integral_twoSidedFbmCov_half D hT t,
    scaledTwoSidedFbmCov_half, max_eq_left hT.le, max_eq_right (neg_nonpos.mpr hT.le),
    min_eq_right (le_max_right (-t) 0), mul_zero, add_zero,
    show (2 : ℝ) + 2 * (1 / 2) = (3 : ℕ) by norm_num, Real.rpow_natCast,
    show (1 : ℝ) + 2 * (1 / 2) = (2 : ℕ) by norm_num, Real.rpow_natCast]
  split_ifs with ht0 htT
  · rw [max_eq_right ht0, min_eq_left hT.le]; ring
  · push Not at ht0; rw [max_eq_left ht0.le, min_eq_left htT]; field_simp [hD.ne', hA.ne', hL.ne']
    ring
  · push Not at ht0 htT; rw [max_eq_left ht0.le, min_eq_right htT.le]
    field_simp [hD.ne', hA.ne', hL.ne']; ring

/-- Standard Brownian (`H = 1 / 2`) forward-time optimal path at `T = 3 * A / L`
(`arXiv:2204.01112v1`, Sec. 4.3, line 498 and Fig. `\ref{fpareafig}`). -/
theorem fpAreaForwardOptimalPath_half {D A L : ℝ}
    [Fact (scaledTwoSidedFbmOpKernel D (1 / 2)).PosSemidef]
    (hD : 0 < D) (hA : 0 < A) (hL : 0 < L) (t : ℝ) :
    fpAreaForwardOptimalPath D (1 / 2) A L (fpOptimalTime (1 / 2) A L) t =
      if 3 * A / L ≤ t then 0 else if 0 ≤ t then L * (1 - L * t / (3 * A)) ^ 2 else L := by
  rw [fpAreaForwardOptimalPath_apply, fpAreaOptimalPath_half hD hA hL, fpOptimalTime_half]
  split_ifs <;> try (exfalso; linarith)
  · rfl
  · rw [show L * (3 * A / L - t) / (3 * A) = 1 - L * t / (3 * A) by field_simp [hA.ne', hL.ne']]
  · rfl

/-- Zero slope of the Brownian (`H = 1 / 2`) forward-time optimal path at `t = 3 * A / L`. -/
theorem hasDerivAt_fpAreaForwardOptimalPath_half_T {D A L : ℝ}
    [Fact (scaledTwoSidedFbmOpKernel D (1 / 2)).PosSemidef] (hD : 0 < D) (hA : 0 < A) (hL : 0 < L) :
    HasDerivAt (fpAreaForwardOptimalPath D (1 / 2) A L (fpOptimalTime (1 / 2) A L)) 0
      (3 * A / L) := by
  set T : ℝ := 3 * A / L
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have h_eq : ∀ᶠ h : ℝ in 𝓝[≠] 0,
      h⁻¹ • (fpAreaForwardOptimalPath D (1 / 2) A L (fpOptimalTime (1 / 2) A L) (T + h) -
        fpAreaForwardOptimalPath D (1 / 2) A L (fpOptimalTime (1 / 2) A L) T) =
      (L ^ 3 / (9 * A ^ 2)) * min h 0 := by
    have hT : 0 < T := by positivity
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith : -T < 0) hT),
      self_mem_nhdsWithin] with h hh hne
    rw [fpAreaForwardOptimalPath_half hD hA hL (T + h), fpAreaForwardOptimalPath_half hD hA hL T,
      ite_eq_left le_rfl, sub_zero, smul_eq_mul]
    rcases lt_or_gt_of_ne (Set.mem_compl_singleton_iff.mp hne) with hneg | hpos
    · rw [ite_eq_right (by linarith), ite_eq_left (by linarith [hh.1]), min_eq_left hneg.le,
        show 1 - L * (T + h) / (3 * A) = -(L * h / (3 * A)) by
          dsimp only [T]; field_simp [hA.ne', hL.ne']; ring]
      field_simp [hA.ne', hneg.ne]; ring
    · rw [ite_eq_left (by linarith), min_eq_right hpos.le, mul_zero, mul_zero]
  have hcont : ContinuousAt (fun h : ℝ ↦ (L ^ 3 / (9 * A ^ 2)) * min h 0) 0 := by fun_prop
  have hlim : Tendsto (fun h : ℝ ↦ (L ^ 3 / (9 * A ^ 2)) * min h 0) (𝓝[≠] 0) (𝓝 0) := by
    simpa using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
  exact hlim.congr' (h_eq.mono fun _ h ↦ h.symm)

/-- Ballistic (`H = 1`) limit profile (`T(1) = 2 * A / L`): in forward time
`L * (1 - L * t / (2 * A))` on all of `ℝ` (matching `arXiv:2204.01112v1`, Sec. 4.3, line 498). -/
theorem fpAreaOptimalPath_one {D A L : ℝ} [Fact (scaledTwoSidedFbmOpKernel D 1).PosSemidef]
    (hD : 0 < D) (hA : 0 < A) (hL : 0 < L) (t : ℝ) :
    let T : ℝ := fpOptimalTime 1 A L
    let x_ball : ScaledFbmRKHS D 1 :=
      (-(L / (D * T ^ 3))) • scaledFbmAreaKer D 1 0 T + (L / (D * T ^ 2)) • scaledFbmKer D 1 T
    T = 2 * A / L ∧ x_ball t = L ^ 2 * t / (2 * A) ∧
      x_ball (T - t) = L * (1 - L * t / (2 * A)) := by
  intro T x_ball
  have hT_eq : T = 2 * A / L := by
    dsimp only [T]; rw [fpOptimalTime_apply, ite_eq_right (by norm_num : ¬ (1 : ℝ) ≤ 1 / 2)]; ring
  have hx_eval (s : ℝ) : x_ball s = L ^ 2 * s / (2 * A) := by
    dsimp only [x_ball]
    rw [RKHS.coe_add, Pi.add_apply, RKHS.coe_smul, RKHS.coe_smul, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, scaledFbmAreaKer_apply zero_lt_one, scaledFbmKer_apply,
        scaledTwoSidedFbmCov_one,
      show ∫ u in (0 : ℝ)..T, scaledTwoSidedFbmCov D 1 s u = D * s * T ^ 2 by
        simp_rw [scaledTwoSidedFbmCov_one]; rw [intervalIntegral.integral_const_mul,
          integral_id]; ring,
      hT_eq]
    field_simp [hD.ne', hA.ne', hL.ne']; ring
  exact ⟨hT_eq, hx_eval t, by rw [hx_eval (T - t), hT_eq]; field_simp [hA.ne', hL.ne']⟩

/-- Limit `H → 1⁻` of the forward-time optimal path `fpAreaForwardOptimalPath D H A L (T(H)) t`,
yielding `L * (1 - L * t / (2 * A))` (`arXiv:2204.01112v1`, Sec. 4.3, line 498). -/
theorem tendsto_fpAreaForwardOptimalPath_one {D A L : ℝ}
    (hD : 0 < D) (hA : 0 < A) (hL : 0 < L) (t : ℝ) :
    Tendsto (fun H : ℝ ↦
      (-(L / (D * (fpOptimalTime H A L) ^ (1 + 2 * H)))) *
          (∫ s in (0 : ℝ)..fpOptimalTime H A L, scaledTwoSidedFbmCov D H (fpOptimalTime H A L -
            t) s) +
        (L / (D * (fpOptimalTime H A L) ^ (2 * H))) *
          scaledTwoSidedFbmCov D H (fpOptimalTime H A L - t) (fpOptimalTime H A L))
      (𝓝[<] 1) (𝓝 (L * (1 - L * t / (2 * A)))) := by
  let Tfun : ℝ → ℝ := fun H ↦ A * (1 + H) / (H * L)
  have hTfun : ContinuousAt Tfun 1 := by dsimp only [Tfun]; fun_prop (disch := positivity)
  have hT1 : Tfun 1 = 2 * A / L := by dsimp only [Tfun]; ring
  have hT1_pos : 0 < Tfun 1 := by rw [hT1]; positivity
  let g : ℝ → ℝ := fun H ↦
    let T := Tfun H; let x := T - t
    (-(L / (D * T ^ (1 + 2 * H)))) * (D * (T * |x| ^ (2 * H) +
        (T ^ (2 * H + 1) - (T - x) * |T - x| ^ (2 * H) - x * |x| ^ (2 * H)) / (2 * H + 1))) +
      (L / (D * T ^ (2 * H))) * (D * (|x| ^ (2 * H) + T ^ (2 * H) - |T - x| ^ (2 * H)))
  have hg_cont : ContinuousAt g 1 := by
    have hcT1 : ContinuousAt (fun H ↦ (Tfun H) ^ (1 + 2 * H)) 1 :=
      hTfun.rpow (by fun_prop) (Or.inl hT1_pos.ne')
    have hcT2 : ContinuousAt (fun H ↦ (Tfun H) ^ (2 * H)) 1 :=
      hTfun.rpow (by fun_prop) (Or.inl hT1_pos.ne')
    have hcT3 : ContinuousAt (fun H ↦ (Tfun H) ^ (2 * H + 1)) 1 :=
      hTfun.rpow (by fun_prop) (Or.inl hT1_pos.ne')
    have hcx : ContinuousAt (fun H ↦ |Tfun H - t| ^ (2 * H)) 1 :=
      (continuous_abs.continuousAt.comp (hTfun.sub continuousAt_const)).rpow (by fun_prop)
        (Or.inr (by norm_num))
    have hcTx : ContinuousAt (fun H ↦ |Tfun H - (Tfun H - t)| ^ (2 * H)) 1 :=
      (continuous_abs.continuousAt.comp (hTfun.sub (hTfun.sub continuousAt_const))).rpow
        (by fun_prop) (Or.inr (by norm_num))
    dsimp only [g]
    refine ((continuousAt_const.div (continuousAt_const.mul hcT1)
        (mul_ne_zero hD.ne' (Real.rpow_pos_of_pos hT1_pos _).ne')).neg.mul
      (continuousAt_const.mul ((hTfun.mul hcx).add (((hcT3.sub
        ((hTfun.sub (hTfun.sub continuousAt_const)).mul hcTx)).sub
        ((hTfun.sub continuousAt_const).mul hcx)).div (by fun_prop) (by norm_num))))).add
      ((continuousAt_const.div (continuousAt_const.mul hcT2)
        (mul_ne_zero hD.ne' (Real.rpow_pos_of_pos hT1_pos _).ne')).mul
      (continuousAt_const.mul ((hcx.add hcT2).sub hcTx)))
  have hg_val : g 1 = L * (1 - L * t / (2 * A)) := by
    dsimp only [g]; rw [hT1, show (1 : ℝ) + 2 * 1 = (3 : ℕ) by norm_num,
      show (2 : ℝ) * 1 + 1 = 3 by norm_num, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      show (2 : ℝ) * 1 = 2 by norm_num]
    simp only [Real.rpow_natCast, Real.rpow_two, sq_abs]; field_simp [hD.ne', hA.ne', hL.ne']; ring
  refine ((hg_val ▸ hg_cont.tendsto).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
    self_mem_nhdsWithin] with H (hH_half : 1 / 2 < H) (_ : H < 1)
  have hT_pos : 0 < Tfun H := by dsimp only [Tfun]; positivity
  rw [show fpOptimalTime H A L = Tfun H by
    rw [fpOptimalTime_apply, ite_eq_right (not_le.mpr hH_half)]]
  dsimp only [g]
  rw [fp_integral_twoSidedFbmCov_general (by linarith) hT_pos (Tfun H - t),
    scaledTwoSidedFbmCov_apply, abs_of_pos hT_pos]

end OptimalTimeAndSigma

end Papers.arxiv_2204_01112

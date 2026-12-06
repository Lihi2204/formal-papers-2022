/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigori A. Karagulyan, "Sharp inequalities
   involving multiplicative chaos sums", arXiv:2212.05431, https://arxiv.org/abs/2212.05431,
   DOI: https://doi.org/10.1007/s10474-024-01451-w. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.HarmonicAnalysis.WalshRademacher
public import Papers.arxiv_2212_05431.OrliczLuxemburg
public import Papers.arxiv_2212_05431.MultiplicativeSystem

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Bonami–Kiener Hypercontractive Inequality for Rademacher and Walsh Chaos

Self-contained proof of two-point and Boolean-cube Bonami–Beckner hypercontractivity, the
Bonami–Kiener `L^p`–`L^2` inequality (Eq. (1.12)–Eq. (1.13)), and the `L^p`–`L^q`
Rademacher/Walsh chaos comparison (Eq. (1.14)) on `(0, 1)`.

## Main declarations

* `Papers.arxiv_2212_05431.two_point_hypercontractive`
* `Papers.arxiv_2212_05431.boolSign`, `Papers.arxiv_2212_05431.evalBool`,
  `Papers.arxiv_2212_05431.bonami_beckner_finBool`
* `Papers.arxiv_2212_05431.integral_rademacher_comp_eq_finBool`
* `Papers.arxiv_2212_05431.dyadicSupport_sum_two_pow`,
  `Papers.arxiv_2212_05431.prod_rademacherFun_eq_walshFun`
* `Papers.arxiv_2212_05431.integral_rademacher_chaos_finset_sq`,
  `Papers.arxiv_2212_05431.bonami_kiener_rademacher_chaos_finset`,
  `Papers.arxiv_2212_05431.bonami_kiener_rademacher_chaos`,
  `Papers.arxiv_2212_05431.integral_walsh_chaos_sq`,
  `Papers.arxiv_2212_05431.bonami_kiener_walsh_chaos`
* `Papers.arxiv_2212_05431.bonamiKienerLpLqConst`,
  `Papers.arxiv_2212_05431.bonamiKienerLpLqConst_pos`,
  `Papers.arxiv_2212_05431.bonami_kiener_lp_lq_rademacher_chaos_finset`,
  `Papers.arxiv_2212_05431.bonami_kiener_lp_lq_walsh_chaos`

## Source correspondence & errata

- Specification file: `main.tex` (Eq. (1.12)–Eq. (1.14)).
- Source discrepancies: None.
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2212_05431

section TwoPointHypercontractive

private lemma rpow_div_self {x p : ℝ} (hx : 0 ≤ x) (hp : p ≠ 0) : (x ^ p) ^ (1 / p) = x := by
  rw [← Real.rpow_mul hx, mul_one_div_cancel hp, Real.rpow_one]

private lemma rpow_one_div_self {x p : ℝ} (hx : 0 ≤ x) (hp : p ≠ 0) : (x ^ (1 / p)) ^ p = x := by
  rw [← Real.rpow_mul hx, one_div_mul_cancel hp, Real.rpow_one]

private lemma rpow_two_half_mul {x p : ℝ} (hx : 0 ≤ x) : (x ^ 2) ^ (p / 2) = x ^ p := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, Nat.cast_ofNat, show (2 : ℝ) * (p / 2) = p by ring]

private lemma hasDerivAt_abs_rpow {p : ℝ} (hp : 2 < p) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ |y| ^ p) (p * x * |x| ^ (p - 2)) x := by
  have hp0 : 0 < p := by linarith
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have h1 := (Real.hasDerivAt_rpow_const (p := p) (Or.inl (neg_ne_zero.mpr hx.ne))).comp x
      (hasDerivAt_neg x)
    refine (h1.congr_of_eventuallyEq (Eventually.mono (Iio_mem_nhds hx) fun y hy ↦ by
      dsimp only [Function.comp_apply]; rw [abs_of_neg hy])).congr_deriv ?_
    rw [abs_of_neg hx, show p - 1 = 1 + (p - 2) by ring, Real.rpow_add (neg_pos.mpr hx),
      Real.rpow_one]; ring
  · rw [hasDerivAt_iff_tendsto_slope_zero, show p * 0 * |0| ^ (p - 2) = 0 by simp,
      tendsto_zero_iff_norm_tendsto_zero]
    have hcont : ContinuousAt (fun t : ℝ ↦ |t| ^ (p - 1)) 0 :=
      (Real.continuous_rpow_const (by linarith)).continuousAt.comp continuous_abs.continuousAt
    have hlim : Tendsto (fun t : ℝ ↦ |t| ^ (p - 1)) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      simpa [Real.zero_rpow (by linarith : p - 1 ≠ 0)] using
        hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine hlim.congr' (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun t ht ↦ ?_))
    rw [Set.mem_compl_iff, Set.mem_singleton_iff] at ht
    simp only [smul_eq_mul, zero_add, abs_zero, Real.zero_rpow hp0.ne', sub_zero,
      Real.norm_eq_abs, abs_mul, abs_inv, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _)]
    rw [inv_mul_eq_div, eq_div_iff (abs_ne_zero.mpr ht), show p = (p - 1) + 1 by ring,
      Real.rpow_add (abs_pos.mpr ht), Real.rpow_one]; ring_nf
  · have h1 := Real.hasDerivAt_rpow_const (p := p) (Or.inl hx.ne')
    refine (h1.congr_of_eventuallyEq (Eventually.mono (Ioi_mem_nhds hx) fun y hy ↦ by
      dsimp only [Function.comp_apply]; rw [abs_of_pos hy])).congr_deriv ?_
    rw [abs_of_pos hx, show p - 1 = 1 + (p - 2) by ring, Real.rpow_add hx, Real.rpow_one]; ring

private lemma hasDerivAt_mul_abs_rpow {p : ℝ} (hp : 2 < p) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ p * y * |y| ^ (p - 2)) (p * (p - 1) * |x| ^ (p - 2)) x := by
  have hq : 0 < p - 2 := sub_pos.mpr hp
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have h1 := ((Real.hasDerivAt_rpow_const (p := p - 1)
      (Or.inl (neg_ne_zero.mpr hx.ne))).comp x (hasDerivAt_neg x)).const_mul (-p)
    refine (h1.congr_of_eventuallyEq (Eventually.mono (Iio_mem_nhds hx) fun y hy ↦ by
      dsimp only [Function.comp_apply]; rw [abs_of_neg hy, show p - 1 = 1 + (p - 2) by ring,
        Real.rpow_add (neg_pos.mpr hy), Real.rpow_one]; ring)).congr_deriv ?_
    rw [abs_of_neg hx, show p - 1 - 1 = p - 2 by ring]; ring
  · rw [hasDerivAt_iff_tendsto_slope_zero, show p * (p - 1) * |0| ^ (p - 2) = 0 by
      simp [Real.zero_rpow hq.ne'], tendsto_zero_iff_norm_tendsto_zero]
    have hcont : ContinuousAt (fun t : ℝ ↦ p * |t| ^ (p - 2)) 0 := continuousAt_const.mul
      ((Real.continuous_rpow_const hq.le).continuousAt.comp continuous_abs.continuousAt)
    have hlim : Tendsto (fun t : ℝ ↦ p * |t| ^ (p - 2)) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      simpa [Real.zero_rpow hq.ne'] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine hlim.congr' (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun t ht ↦ ?_))
    rw [Set.mem_compl_iff, Set.mem_singleton_iff] at ht
    simp only [smul_eq_mul, zero_add, mul_zero, abs_zero, Real.zero_rpow hq.ne', sub_zero,
      Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos (by linarith : 0 < p),
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _)]
    rw [inv_mul_eq_div, eq_div_iff (abs_ne_zero.mpr ht)]; ring
  · have h1 := (Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hx.ne')).const_mul p
    refine (h1.congr_of_eventuallyEq (Eventually.mono (Ioi_mem_nhds hx) fun y hy ↦ by
      dsimp only [Function.comp_apply]; rw [abs_of_pos hy, show p - 1 = 1 + (p - 2) by ring,
        Real.rpow_add hy, Real.rpow_one]; ring)).congr_deriv ?_
    rw [abs_of_pos hx, show p - 1 - 1 = p - 2 by ring]; ring

private lemma two_point_rpow_sub_two_le {u v p : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hp : 2 < p) :
    (u ^ (p - 2) + v ^ (p - 2)) / 2 ≤ ((u ^ p + v ^ p) / 2) ^ ((p - 2) / p) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < p - 2 := sub_pos.mpr hp
  set S : ℝ := (u ^ p + v ^ p) / 2
  have hS_nonneg : 0 ≤ S := by positivity
  rcases eq_or_lt_of_le hS_nonneg with hS0 | hSpos
  · have hsum0 : u ^ p + v ^ p = 0 := by dsimp only [S] at hS0; linarith
    have hu0 : u = 0 := (Real.rpow_eq_zero hu hp0.ne').mp
      (le_antisymm (by linarith [Real.rpow_nonneg hv p]) (Real.rpow_nonneg hu p))
    have hv0 : v = 0 := (Real.rpow_eq_zero hv hp0.ne').mp
      (le_antisymm (by linarith [Real.rpow_nonneg hu p]) (Real.rpow_nonneg hv p))
    rw [hu0, hv0, Real.zero_rpow hq0.ne', add_zero, zero_div]; exact Real.rpow_nonneg hS_nonneg _
  · have h_young : ∀ w : ℝ, 0 ≤ w →
        w ^ (p - 2) / S ^ ((p - 2) / p) ≤ ((p - 2) / p) * (w ^ p / S) + 2 / p := fun w hw ↦ by
      have hwS : 0 ≤ w / S ^ (1 / p) := by positivity
      have hgm := Real.geom_mean_le_arith_mean2_weighted
        (div_nonneg hq0.le hp0.le) (div_nonneg zero_le_two hp0.le)
        (Real.rpow_nonneg hwS p) zero_le_one (by field_simp; ring)
      have hrhs : (w / S ^ (1 / p)) ^ p = w ^ p / S := by
        rw [Real.div_rpow hw (Real.rpow_nonneg hS_nonneg _), rpow_one_div_self hS_nonneg hp0.ne']
      rwa [hrhs, Real.one_rpow, mul_one, mul_one,
        Real.div_rpow (Real.rpow_nonneg hw p) hS_nonneg, ← Real.rpow_mul hw,
        mul_div_cancel₀ _ hp0.ne'] at hgm
    have hS_eq : (u ^ p / S + v ^ p / S) / 2 = 1 := by
      rw [← add_div, div_div, mul_comm S 2, ← div_div]; exact div_self hSpos.ne'
    have hsum : (u ^ (p - 2) + v ^ (p - 2)) / 2 / S ^ ((p - 2) / p) ≤ 1 := by
      calc (u ^ (p - 2) + v ^ (p - 2)) / 2 / S ^ ((p - 2) / p)
          = (u ^ (p - 2) / S ^ ((p - 2) / p) + v ^ (p - 2) / S ^ ((p - 2) / p)) / 2 := by ring
        _ ≤ (((p - 2) / p) * (u ^ p / S) + 2 / p +
              (((p - 2) / p) * (v ^ p / S) + 2 / p)) / 2 :=
            div_le_div_of_nonneg_right (add_le_add (h_young u hu) (h_young v hv)) zero_le_two
        _ = ((p - 2) / p) * ((u ^ p / S + v ^ p / S) / 2) + 2 / p := by ring
        _ = 1 := by rw [hS_eq]; field_simp; ring
    exact (div_le_one (Real.rpow_pos_of_pos hSpos _)).mp hsum

private lemma le_on_Ici_of_deriv_le {f f' g g' : ℝ → ℝ} (h0 : f 0 ≤ g 0)
    (hf : ∀ s, HasDerivAt f (f' s) s) (hg : ∀ s, HasDerivAt g (g' s) s)
    (hder : ∀ s, 0 ≤ s → f' s ≤ g' s) {t : ℝ} (ht : 0 ≤ t) : f t ≤ g t := by
  have hmono : MonotoneOn (fun s ↦ g s - f s) (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0 : ℝ))
      ((continuous_iff_continuousAt.mpr fun s ↦ (hg s).continuousAt).sub
        (continuous_iff_continuousAt.mpr fun s ↦ (hf s).continuousAt)).continuousOn
      (fun s _ ↦ ((hg s).sub (hf s)).hasDerivWithinAt)
      (fun s hs ↦ sub_nonneg.mpr (hder s (interior_subset hs)))
  have hle := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht; linarith

private lemma two_point_hypercontractive_unit {p t : ℝ} (hp : 2 < p) (ht : 0 ≤ t) :
    ((|1 + (Real.sqrt (p - 1))⁻¹ * t| ^ p +
      |1 - (Real.sqrt (p - 1))⁻¹ * t| ^ p) / 2) ^ (1 / p) ≤ (1 + t ^ 2) ^ (1 / 2 : ℝ) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  set ρ : ℝ := (Real.sqrt (p - 1))⁻¹
  have hρ_sq : ρ ^ 2 * (p - 1) = 1 := by
    rw [inv_pow, Real.sq_sqrt hp1.le, inv_mul_cancel₀ hp1.ne']
  set F : ℝ → ℝ := fun s ↦ (|1 + ρ * s| ^ p + |1 - ρ * s| ^ p) / 2
  set F' : ℝ → ℝ := fun s ↦ (ρ / 2) *
    (p * (1 + ρ * s) * |1 + ρ * s| ^ (p - 2) - p * (1 - ρ * s) * |1 - ρ * s| ^ (p - 2))
  set F'' : ℝ → ℝ := fun s ↦ (p / 2) * (|1 + ρ * s| ^ (p - 2) + |1 - ρ * s| ^ (p - 2))
  have hF_pos : ∀ s : ℝ, 0 < F s := fun s ↦ by
    have htri : (2 : ℝ) ≤ |1 + ρ * s| + |1 - ρ * s| := by
      have h := abs_add_le (1 + ρ * s) (1 - ρ * s); ring_nf at h; norm_num at h; exact h
    rcases le_total |1 + ρ * s| |1 - ρ * s| with h | h
    · have := Real.one_le_rpow (by linarith : (1 : ℝ) ≤ |1 - ρ * s|) hp0.le
      dsimp only [F]; linarith [Real.rpow_nonneg (abs_nonneg (1 + ρ * s)) p]
    · have := Real.one_le_rpow (by linarith : (1 : ℝ) ≤ |1 + ρ * s|) hp0.le
      dsimp only [F]; linarith [Real.rpow_nonneg (abs_nonneg (1 - ρ * s)) p]
  have h1 : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ 1 + ρ * u) ρ s := fun s ↦ by
    simpa using ((hasDerivAt_id s).const_mul ρ).const_add (1 : ℝ)
  have h2 : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ 1 - ρ * u) (-ρ) s := fun s ↦ by
    simpa using ((hasDerivAt_id s).const_mul ρ).const_sub (1 : ℝ)
  have hF_deriv : ∀ s : ℝ, HasDerivAt F (F' s) s := fun s ↦ by
    refine (((hasDerivAt_abs_rpow hp (1 + ρ * s)).comp s (h1 s)).add
      ((hasDerivAt_abs_rpow hp (1 - ρ * s)).comp s (h2 s))).div_const 2 |>.congr_deriv ?_
    dsimp only [F']; ring
  have hF'_deriv : ∀ s : ℝ, HasDerivAt F' (F'' s) s := fun s ↦ by
    refine ((((hasDerivAt_mul_abs_rpow hp (1 + ρ * s)).comp s (h1 s)).sub
      ((hasDerivAt_mul_abs_rpow hp (1 - ρ * s)).comp s (h2 s))).const_mul (ρ / 2)).congr_deriv ?_
    calc (ρ / 2) * (p * (p - 1) * |1 + ρ * s| ^ (p - 2) * ρ -
            p * (p - 1) * |1 - ρ * s| ^ (p - 2) * -ρ)
        = (ρ ^ 2 * (p - 1)) * F'' s := by dsimp only [F'']; ring
      _ = F'' s := by rw [hρ_sq, one_mul]
  set G : ℝ → ℝ := fun s ↦ F s ^ (2 / p)
  set G' : ℝ → ℝ := fun s ↦ (2 / p) * F s ^ (2 / p - 1) * F' s
  set G'' : ℝ → ℝ := fun s ↦
    (2 / p) * ((2 / p - 1) * F s ^ (2 / p - 2) * (F' s) ^ 2 + F s ^ (2 / p - 1) * F'' s)
  have hG_deriv : ∀ s : ℝ, HasDerivAt G (G' s) s := fun s ↦
    ((Real.hasDerivAt_rpow_const (p := 2 / p) (Or.inl (hF_pos s).ne')).comp s
      (hF_deriv s)).congr_deriv (by dsimp only [G'])
  have hG'_deriv : ∀ s : ℝ, HasDerivAt G' (G'' s) s := fun s ↦ by
    have hd1 := ((Real.hasDerivAt_rpow_const (p := 2 / p - 1) (Or.inl (hF_pos s).ne')).comp s
      (hF_deriv s)).const_mul (2 / p)
    change HasDerivAt (fun u : ℝ ↦ ((2 / p) * F u ^ (2 / p - 1)) * F' u) (G'' s) s
    refine (hd1.mul (hF'_deriv s)).congr_deriv ?_
    dsimp only [G'', Function.comp_apply]; rw [show 2 / p - 1 - 1 = 2 / p - 2 by ring]; ring
  have hG''_le : ∀ s : ℝ, G'' s ≤ 2 := fun s ↦ by
    have hneg : 2 / p - 1 < 0 := by
      rw [div_sub_one hp0.ne']; exact div_neg_of_neg_of_pos (by linarith) hp0
    have ha : (2 / p - 1) * F s ^ (2 / p - 2) * (F' s) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hneg.le (Real.rpow_nonneg (hF_pos s).le _)) (sq_nonneg _)
    have hF''_le : F'' s ≤ p * F s ^ ((p - 2) / p) := by
      rw [show F'' s = p * ((|1 + ρ * s| ^ (p - 2) + |1 - ρ * s| ^ (p - 2)) / 2) by
        dsimp only [F'']; ring]
      exact mul_le_mul_of_nonneg_left
        (two_point_rpow_sub_two_le (abs_nonneg _) (abs_nonneg _) hp) hp0.le
    have hb : F s ^ (2 / p - 1) * F'' s ≤ p := by
      calc F s ^ (2 / p - 1) * F'' s
          ≤ F s ^ (2 / p - 1) * (p * F s ^ ((p - 2) / p)) :=
            mul_le_mul_of_nonneg_left hF''_le (Real.rpow_nonneg (hF_pos s).le _)
        _ = p * (F s ^ (2 / p - 1) * F s ^ ((p - 2) / p)) := by ring
        _ = p := by
            rw [← Real.rpow_add (hF_pos s), show (2 / p - 1) + (p - 2) / p = 0 by field_simp; ring,
              Real.rpow_zero, mul_one]
    dsimp only [G'']
    calc (2 / p) * ((2 / p - 1) * F s ^ (2 / p - 2) * (F' s) ^ 2 + F s ^ (2 / p - 1) * F'' s)
        ≤ (2 / p) * (0 + p) := mul_le_mul_of_nonneg_left (add_le_add ha hb) (by positivity)
      _ = 2 := by rw [zero_add]; field_simp
  have hG'_le : ∀ s : ℝ, 0 ≤ s → G' s ≤ 2 * s := fun s hs ↦
    le_on_Ici_of_deriv_le (g := fun u : ℝ ↦ 2 * u) (by dsimp only [G', F']; simp) hG'_deriv
      (fun u ↦ by simpa using (hasDerivAt_id u).const_mul (2 : ℝ)) (fun u _ ↦ hG''_le u) hs
  have hG_le : G t ≤ 1 + t ^ 2 :=
    le_on_Ici_of_deriv_le (g := fun u : ℝ ↦ 1 + u ^ 2) (by dsimp only [G, F]; norm_num) hG_deriv
      (fun u ↦ by
        simpa [sq, two_mul] using ((hasDerivAt_id u).mul (hasDerivAt_id u)).const_add (1 : ℝ))
      hG'_le ht
  calc (F t) ^ (1 / p) = ((F t) ^ (2 / p)) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_mul (hF_pos t).le]; congr 1; ring
    _ ≤ (1 + t ^ 2) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (hF_pos t).le _) hG_le (by norm_num)

/-- **Two-point Bonami–Beckner hypercontractive inequality**: for `2 ≤ p` and
`ρ = (p - 1)^{-1/2}`, `((|a + ρ b|^p + |a - ρ b|^p) / 2)^{1/p} ≤ (a^2 + b^2)^{1/2}`. -/
theorem two_point_hypercontractive {a b p : ℝ} (hp : 2 ≤ p) :
    ((|a + (Real.sqrt (p - 1))⁻¹ * b| ^ p +
      |a - (Real.sqrt (p - 1))⁻¹ * b| ^ p) / 2) ^ (1 / p) ≤ (a ^ 2 + b ^ 2) ^ (1 / 2 : ℝ) := by
  rcases eq_or_lt_of_le hp with rfl | hpgt
  · have hρ : (Real.sqrt ((2 : ℝ) - 1))⁻¹ = 1 := by norm_num
    have hsq : ∀ x : ℝ, |x| ^ (2 : ℝ) = x ^ 2 := fun x ↦ by rw [Real.rpow_two, sq_abs]
    have hid : ((a + b) ^ 2 + (a - b) ^ 2) / 2 = a ^ 2 + b ^ 2 := by ring
    simp only [hρ, one_mul, hsq, hid, le_rfl]
  · have hp0 : 0 < p := by linarith
    set ρ : ℝ := (Real.sqrt (p - 1))⁻¹
    have hρ_pos : 0 < ρ := inv_pos.mpr (Real.sqrt_pos.mpr (by linarith))
    have hρ_le_one : ρ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith))
    by_cases ha : a = 0
    · subst ha
      simp only [zero_add, zero_sub, abs_neg, abs_mul, abs_of_pos hρ_pos]
      rw [show (ρ * |b|) ^ p + (ρ * |b|) ^ p = 2 * (ρ * |b|) ^ p by ring,
        mul_div_cancel_left₀ _ two_ne_zero,
        rpow_div_self (mul_nonneg hρ_pos.le (abs_nonneg b)) hp0.ne', zero_pow two_ne_zero, zero_add,
        ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg b) hρ_le_one
    · set t : ℝ := |b / a|
      have hb_sq : a ^ 2 + b ^ 2 = |a| ^ 2 * (1 + t ^ 2) := by
        dsimp only [t]; rw [sq_abs, sq_abs, div_pow]; field_simp
      have hfactor : |a + ρ * b| ^ p + |a - ρ * b| ^ p =
          |a| ^ p * (|1 + ρ * t| ^ p + |1 - ρ * t| ^ p) := by
        rcases abs_cases (b / a) with ⟨hba, _⟩ | ⟨hba, _⟩
        · have hb : b = t * a := (div_eq_iff ha).mp (by dsimp only [t]; exact hba.symm)
          have h1 : |a + ρ * b| = |a| * |1 + ρ * t| := by rw [hb, ← abs_mul]; congr 1; ring
          have h2 : |a - ρ * b| = |a| * |1 - ρ * t| := by rw [hb, ← abs_mul]; congr 1; ring
          rw [h1, h2, Real.mul_rpow (abs_nonneg a) (abs_nonneg _),
            Real.mul_rpow (abs_nonneg a) (abs_nonneg _), mul_add]
        · have hb : b = -t * a := (div_eq_iff ha).mp (by dsimp only [t]; linarith)
          have h1 : |a + ρ * b| = |a| * |1 - ρ * t| := by rw [hb, ← abs_mul]; congr 1; ring
          have h2 : |a - ρ * b| = |a| * |1 + ρ * t| := by rw [hb, ← abs_mul]; congr 1; ring
          rw [h1, h2, Real.mul_rpow (abs_nonneg a) (abs_nonneg _),
            Real.mul_rpow (abs_nonneg a) (abs_nonneg _), add_comm, mul_add]
      rw [hfactor, mul_div_assoc,
        Real.mul_rpow (Real.rpow_nonneg (abs_nonneg a) p) (by positivity),
        rpow_div_self (abs_nonneg a) hp0.ne', hb_sq,
        Real.mul_rpow (sq_nonneg |a|) (by positivity), ← Real.rpow_natCast |a| 2,
        ← Real.rpow_mul (abs_nonneg a), Nat.cast_ofNat,
        show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
      exact mul_le_mul_of_nonneg_left (two_point_hypercontractive_unit hpgt (abs_nonneg _))
        (abs_nonneg a)

end TwoPointHypercontractive

section BooleanCubeHypercontractive

/-- Boolean sign `±1` associated to `b : Bool`. -/
@[expose] def boolSign (b : Bool) : ℝ := if b then 1 else -1

@[simp] theorem boolSign_true : boolSign true = 1 := rfl
@[simp] theorem boolSign_false : boolSign false = -1 := rfl

/-- Multilinear Fourier–Walsh expansion on the Boolean cube `Fin n → Bool`. -/
@[expose] def evalBool {n : ℕ} (c : Finset (Fin n) → ℝ) (ε : Fin n → Bool) : ℝ :=
  ∑ S ∈ Finset.univ.powerset, c S * ∏ i ∈ S, boolSign (ε i)

private def restrictLastZero {n : ℕ} (c : Finset (Fin (n + 1)) → ℝ) (T : Finset (Fin n)) : ℝ :=
  c (T.map (Fin.castSuccEmb (n := n)))

private def restrictLastOne {n : ℕ} (c : Finset (Fin (n + 1)) → ℝ) (T : Finset (Fin n)) : ℝ :=
  c (insert (Fin.last n) (T.map (Fin.castSuccEmb (n := n))))

private lemma evalBool_snoc {n : ℕ} (c : Finset (Fin (n + 1)) → ℝ)
    (ε : Fin n → Bool) (b : Bool) :
    evalBool c (Fin.snoc ε b) =
      evalBool (restrictLastZero c) ε + boolSign b * evalBool (restrictLastOne c) ε := by
  dsimp only [evalBool, restrictLastZero, restrictLastOne]
  have hpart : (Finset.univ : Finset (Finset (Fin (n + 1)))) =
      (Finset.univ.filter fun S : Finset (Fin (n + 1)) ↦ Fin.last n ∉ S) ∪
        (Finset.univ.filter fun S : Finset (Fin (n + 1)) ↦ Fin.last n ∈ S) := by
    ext S; by_cases h : Fin.last n ∈ S <;> simp [h]
  rw [Finset.powerset_univ, hpart,
    Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1 h2)]
  congr 1
  · symm
    refine Finset.sum_bij (fun (T : Finset (Fin n)) _ ↦ T.map (Fin.castSuccEmb (n := n)))
      (fun T _ ↦ by simp [Fin.castSucc_ne_last])
      (fun T₁ _ T₂ _ h ↦ Finset.map_injective (Fin.castSuccEmb (n := n)) h) ?_
      (fun T _ ↦ by simp [Fin.snoc_castSucc])
    intro S hS; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    refine ⟨Finset.univ.filter fun i : Fin n ↦ i.castSucc ∈ S, Finset.mem_univ _, ?_⟩
    ext j; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.castSuccEmb_apply]
    exact ⟨by rintro ⟨i, hi, rfl⟩; exact hi,
      fun hj ↦ Fin.lastCases (fun hl ↦ absurd hl hS) (fun i hi ↦ ⟨i, hi, rfl⟩) j hj⟩
  · rw [Finset.mul_sum]; symm
    refine Finset.sum_bij
      (fun (T : Finset (Fin n)) _ ↦ insert (Fin.last n) (T.map (Fin.castSuccEmb (n := n))))
      (fun T _ ↦ by simp) ?_ ?_ (fun T _ ↦ by
        rw [Finset.prod_insert (by simp [Fin.castSucc_ne_last]), Finset.prod_map]
        simp [Fin.snoc_last, Fin.snoc_castSucc, mul_left_comm])
    · intro T₁ _ T₂ _ h; ext i
      simpa [Fin.castSucc_ne_last] using congrArg (fun S : Finset (Fin (n + 1)) ↦ i.castSucc ∈ S) h
    · intro S hS; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      refine ⟨Finset.univ.filter fun i : Fin n ↦ i.castSucc ∈ S, Finset.mem_univ _, ?_⟩
      ext j; simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
        true_and, Fin.castSuccEmb_apply]
      refine ⟨?_, fun hj ↦ Fin.lastCases (fun _ ↦ Or.inl rfl) (fun i hi ↦ Or.inr ⟨i, hi, rfl⟩) j hj⟩
      rintro (rfl | ⟨i, hi, rfl⟩); · exact hS
      · exact hi

private lemma sum_finBool_succ (n : ℕ) (f : (Fin (n + 1) → Bool) → ℝ) :
    ∑ ε : Fin (n + 1) → Bool, f ε =
      ∑ ε : Fin n → Bool, (f (Fin.snoc ε true) + f (Fin.snoc ε false)) := by
  let e := Fin.snocEquiv (n := n) (fun _ ↦ Bool)
  rw [← Equiv.sum_comp e f, Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl fun ε _ ↦ by simp [e, add_comm]

/-- **Bonami–Beckner hypercontractive inequality on `Fin n → Bool`**:
for `2 ≤ p` and `ρ = (p - 1)^{-1/2}`, `c ↦ (ρ^{|S|} c_S)` maps `L^2` to `L^p` as a contraction. -/
theorem bonami_beckner_finBool (n : ℕ) (c : Finset (Fin n) → ℝ) {p : ℝ} (hp : 2 ≤ p) :
    ((1 / (2 : ℝ) ^ n) *
      ∑ ε : Fin n → Bool,
        |evalBool (fun S ↦ (Real.sqrt (p - 1))⁻¹ ^ S.card * c S) ε| ^ p) ^ (1 / p) ≤
      ((1 / (2 : ℝ) ^ n) * ∑ ε : Fin n → Bool, (evalBool c ε) ^ 2) ^ (1 / 2 : ℝ) := by
  have hp0 : 0 < p := by linarith
  set ρ : ℝ := (Real.sqrt (p - 1))⁻¹
  induction n with
  | zero =>
    have hsum : ∀ g : (Fin 0 → Bool) → ℝ, ∑ ε : Fin 0 → Bool, g ε = g Fin.elim0 := fun g ↦ by
      rw [Finset.sum_eq_single Fin.elim0]
      · intro ε _ hne; exact absurd (by ext i; exact i.elim0) hne
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [pow_zero, div_one, one_mul, hsum, evalBool, Finset.univ_eq_empty,
      Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, Finset.prod_empty, mul_one]
    rw [rpow_div_self (abs_nonneg _) hp0.ne', ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]
  | succ n ih =>
    set c₀ : Finset (Fin n) → ℝ := restrictLastZero c
    set c₁ : Finset (Fin n) → ℝ := restrictLastOne c
    set d : Finset (Fin (n + 1)) → ℝ := fun S ↦ ρ ^ S.card * c S
    set f₀ : (Fin n → Bool) → ℝ := evalBool (fun T ↦ ρ ^ T.card * c₀ T)
    set f₁ : (Fin n → Bool) → ℝ := evalBool (fun T ↦ ρ ^ T.card * c₁ T)
    have hd₀ : restrictLastZero d = fun T ↦ ρ ^ T.card * c₀ T := by
      ext T; simp [d, c₀, restrictLastZero]
    have hd₁ : restrictLastOne d = fun T ↦ ρ * (ρ ^ T.card * c₁ T) := by
      ext T; dsimp only [d, c₁, restrictLastOne]
      rw [Finset.card_insert_of_notMem (by simp [Fin.castSucc_ne_last]), Finset.card_map,
        pow_succ']; ring
    have heval_snoc_d : ∀ (ε : Fin n → Bool) (b : Bool),
        evalBool d (Fin.snoc ε b) = f₀ ε + boolSign b * (ρ * f₁ ε) := fun ε b ↦ by
      dsimp only [f₀, f₁]; rw [evalBool_snoc, hd₀, hd₁]; congr 1
      dsimp only [evalBool]; simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun T _ ↦ by ring
    have hpt : ∀ ε : Fin n → Bool,
        (|evalBool d (Fin.snoc ε true)| ^ p + |evalBool d (Fin.snoc ε false)| ^ p) / 2 ≤
          (f₀ ε ^ 2 + f₁ ε ^ 2) ^ (p / 2) := fun ε ↦ by
      simp only [heval_snoc_d, boolSign_true, boolSign_false, one_mul, neg_one_mul,
        ← sub_eq_add_neg]
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _)
        (two_point_hypercontractive (a := f₀ ε) (b := f₁ ε) hp) hp0.le
      rwa [rpow_one_div_self (by positivity) hp0.ne', ← Real.rpow_mul (by positivity),
        show (1 / 2 : ℝ) * p = p / 2 by ring] at hpow
    have hmink := Real.Lp_add_le (s := (Finset.univ : Finset (Fin n → Bool)))
      (f := fun ε : Fin n → Bool ↦ f₀ ε ^ 2) (g := fun ε : Fin n → Bool ↦ f₁ ε ^ 2)
      (by linarith : 1 ≤ p / 2)
    have habs_sum : ∀ ε, |f₀ ε ^ 2 + f₁ ε ^ 2| = f₀ ε ^ 2 + f₁ ε ^ 2 :=
      fun _ ↦ abs_of_nonneg (by positivity)
    have habs_sq : ∀ (g : (Fin n → Bool) → ℝ) (ε : Fin n → Bool),
        |g ε ^ 2| ^ (p / 2) = |g ε| ^ p := fun g ε ↦ by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs, rpow_two_half_mul (abs_nonneg _)]
    simp only [habs_sum, habs_sq, show 1 / (p / 2) = 2 / p by field_simp] at hmink
    have hih0 := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) (ih c₀) zero_le_two
    have hih1 := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) (ih c₁) zero_le_two
    rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
      show (1 / p) * (2 : ℝ) = 2 / p by ring, show (1 / 2 : ℝ) * (2 : ℝ) = 1 by norm_num,
      Real.rpow_one] at hih0 hih1
    have hlhs_rw : (1 / (2 : ℝ) ^ (n + 1)) * ∑ ε : Fin (n + 1) → Bool, |evalBool d ε| ^ p =
        (1 / (2 : ℝ) ^ n) * ∑ ε : Fin n → Bool,
          (|evalBool d (Fin.snoc ε true)| ^ p + |evalBool d (Fin.snoc ε false)| ^ p) / 2 := by
      rw [sum_finBool_succ, ← Finset.sum_div, pow_succ]; ring
    have hrhs_rw : (1 / (2 : ℝ) ^ (n + 1)) * ∑ ε : Fin (n + 1) → Bool, (evalBool c ε) ^ 2 =
        (1 / (2 : ℝ) ^ n) * ∑ ε : Fin n → Bool, (evalBool c₀ ε) ^ 2 +
          (1 / (2 : ℝ) ^ n) * ∑ ε : Fin n → Bool, (evalBool c₁ ε) ^ 2 := by
      rw [sum_finBool_succ]
      have hid : ∀ ε : Fin n → Bool,
          (evalBool c (Fin.snoc ε true)) ^ 2 + (evalBool c (Fin.snoc ε false)) ^ 2 =
            2 * ((evalBool c₀ ε) ^ 2 + (evalBool c₁ ε) ^ 2) := fun ε ↦ by
        rw [evalBool_snoc c ε true, evalBool_snoc c ε false, boolSign_true, boolSign_false]
        dsimp only [c₀, c₁]; ring
      simp_rw [hid, ← Finset.mul_sum, Finset.sum_add_distrib, mul_add]; rw [pow_succ]; field_simp
    have hstep2 :
        ((1 / (2 : ℝ) ^ (n + 1)) * ∑ ε : Fin (n + 1) → Bool, |evalBool d ε| ^ p) ^ (2 / p) ≤
          (1 / (2 : ℝ) ^ (n + 1)) * ∑ ε : Fin (n + 1) → Bool, (evalBool c ε) ^ 2 := by
      rw [hlhs_rw, hrhs_rw]
      calc ((1 / (2 : ℝ) ^ n) * ∑ ε : Fin n → Bool,
              (|evalBool d (Fin.snoc ε true)| ^ p +
                |evalBool d (Fin.snoc ε false)| ^ p) / 2) ^ (2 / p)
          ≤ ((1 / (2 : ℝ) ^ n) * ∑ ε : Fin n → Bool, (f₀ ε ^ 2 + f₁ ε ^ 2) ^ (p / 2)) ^ (2 / p) :=
            Real.rpow_le_rpow (by positivity)
              (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ε _ ↦ hpt ε) (by positivity))
              (by positivity)
        _ = (1 / (2 : ℝ) ^ n) ^ (2 / p) *
              (∑ ε : Fin n → Bool, (f₀ ε ^ 2 + f₁ ε ^ 2) ^ (p / 2)) ^ (2 / p) :=
            Real.mul_rpow (by positivity) (by positivity)
        _ ≤ (1 / (2 : ℝ) ^ n) ^ (2 / p) *
              ((∑ ε : Fin n → Bool, |f₀ ε| ^ p) ^ (2 / p) +
                (∑ ε : Fin n → Bool, |f₁ ε| ^ p) ^ (2 / p)) :=
            mul_le_mul_of_nonneg_left hmink (by positivity)
        _ = ((1 / (2 : ℝ) ^ n) * ∑ ε : Fin n → Bool, |f₀ ε| ^ p) ^ (2 / p) +
              ((1 / (2 : ℝ) ^ n) * ∑ ε : Fin n → Bool, |f₁ ε| ^ p) ^ (2 / p) := by
            rw [mul_add, ← Real.mul_rpow (by positivity) (by positivity),
              ← Real.mul_rpow (by positivity) (by positivity)]
        _ ≤ (1 / (2 : ℝ) ^ n) * ∑ ε : Fin n → Bool, (evalBool c₀ ε) ^ 2 +
              (1 / (2 : ℝ) ^ n) * ∑ ε : Fin n → Bool, (evalBool c₁ ε) ^ 2 :=
            add_le_add hih0 hih1
    have hfinal := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hstep2
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [← Real.rpow_mul (by positivity),
      show (2 / p) * (1 / 2 : ℝ) = 1 / p by field_simp] at hfinal

end BooleanCubeHypercontractive

section DyadicBridge

private def boolOfDyadic (n r : ℕ) : Fin n → Bool :=
  fun k : Fin n ↦ ((r / 2 ^ (n - 1 - k.1)) % 2 = 0)

private lemma eq_of_div_two_pow_mod_two_eq {n r₁ r₂ : ℕ} (hr₁ : r₁ < 2 ^ n) (hr₂ : r₂ < 2 ^ n)
    (h : ∀ i < n, (r₁ / 2 ^ i) % 2 = (r₂ / 2 ^ i) % 2) : r₁ = r₂ := by
  induction n generalizing r₁ r₂ with
  | zero => simp at hr₁ hr₂; omega
  | succ n ih =>
    have hmod : r₁ % 2 = r₂ % 2 := by simpa using h 0 (Nat.succ_pos n)
    have hdiv : r₁ / 2 = r₂ / 2 := by
      refine ih (by omega) (by omega) fun i hi ↦ ?_
      have hstep := h (i + 1) (Nat.succ_lt_succ hi)
      rwa [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hstep
    omega

/-- **Dyadic bridge**: integrating any function of the first `n` Rademacher functions over
`(0, 1)` equals the uniform average over `Fin n → Bool`. -/
theorem integral_rademacher_comp_eq_finBool (n : ℕ) (H : (Fin n → ℝ) → ℝ) :
    ∫ x in Set.Ioo (0 : ℝ) 1, H (fun k : Fin n ↦ MeasureTheory.rademacherFun (k.1 + 1) x) =
      (1 / (2 : ℝ) ^ n) *
        ∑ ε : Fin n → Bool, H (fun k : Fin n ↦ if ε k then (1 : ℝ) else -1) := by
  have hinj : Set.InjOn (boolOfDyadic n) (Finset.range (2 ^ n)) := by
    intro r₁ hr₁ r₂ hr₂ heq
    rw [Finset.coe_range, Set.mem_Iio] at hr₁ hr₂
    refine eq_of_div_two_pow_mod_two_eq hr₁ hr₂ fun i hi ↦ ?_
    let k : Fin n := ⟨n - 1 - i, by omega⟩
    have hbool : boolOfDyadic n r₁ k = boolOfDyadic n r₂ k := congrFun heq k
    have hk_eq : n - 1 - k.1 = i := by dsimp only [k]; omega
    simp only [boolOfDyadic, hk_eq, decide_eq_decide] at hbool
    have h1 : (r₁ / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by omega)
    have h2 : (r₂ / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by omega)
    interval_cases (r₁ / 2 ^ i) % 2 <;> interval_cases (r₂ / 2 ^ i) % 2 <;> simp_all
  have huniv : Finset.image (boolOfDyadic n) (Finset.range (2 ^ n)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by simp [Finset.card_image_of_injOn hinj])
  have hstep : ∀ r < 2 ^ n, ∀ x ∈ MeasureTheory.dyadicIco n r,
      H (fun k : Fin n ↦ MeasureTheory.rademacherFun (k.1 + 1) x) =
        H (fun k : Fin n ↦ boolSign (boolOfDyadic n r k)) := by
    intro r _ x hx; congr 1; ext k
    rw [MeasureTheory.rademacherFun_on_dyadicIco hx k.2]
    dsimp only [boolOfDyadic, boolSign]
    have hmod : (r / 2 ^ (n - 1 - k.1)) % 2 < 2 := Nat.mod_lt _ (by omega)
    rw [← Nat.div_add_mod (r / 2 ^ (n - 1 - k.1)) 2, pow_add, pow_mul]
    interval_cases (r / 2 ^ (n - 1 - k.1)) % 2 <;> norm_num
  have hint := MeasureTheory.integral_dyadicStep_unitIntervalVolume n
    (fun x ↦ H (fun k : Fin n ↦ MeasureTheory.rademacherFun (k.1 + 1) x))
    (fun r ↦ H (fun k : Fin n ↦ boolSign (boolOfDyadic n r k))) hstep
  rw [MeasureTheory.unitIntervalVolume_def] at hint
  rw [hint, div_eq_mul_inv, mul_comm, one_div]; congr 1
  rw [← huniv, Finset.sum_image hinj]; rfl

end DyadicBridge

section BonamiKiener

private lemma sum_range_two_pow (a : ℕ) : ∑ k ∈ Finset.range a, 2 ^ k = 2 ^ a - 1 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]; have := Nat.one_le_two_pow (n := a); omega

private lemma sum_two_pow_lt_two_pow {A : Finset ℕ} {a : ℕ} (ha : ∀ k ∈ A, k < a) :
    ∑ k ∈ A, 2 ^ k < 2 ^ a := by
  calc ∑ k ∈ A, 2 ^ k ≤ ∑ k ∈ Finset.range a, 2 ^ k :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ Finset.mem_range.mpr (ha k hk))
          fun _ _ _ ↦ Nat.zero_le _
    _ = 2 ^ a - 1 := sum_range_two_pow a
    _ < 2 ^ a := Nat.sub_lt (Nat.two_pow_pos a) Nat.one_pos

private lemma sum_two_pow_div_mod_two (A : Finset ℕ) (i : ℕ) :
    ((∑ k ∈ A, 2 ^ k) / 2 ^ i) % 2 = if i ∈ A then 1 else 0 := by
  induction A using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert fun hmem ↦ (ha a hmem).false]
    have hM : ∑ k ∈ s, 2 ^ k < 2 ^ a := sum_two_pow_lt_two_pow ha
    rcases lt_trichotomy i a with hlt | rfl | hgt
    · have hpow : 2 ^ a = 2 ^ i * (2 ^ (a - 1 - i) * 2) := by
        rw [← mul_assoc, ← pow_add, ← pow_succ]; congr 1; omega
      rw [hpow, Nat.mul_add_div (Nat.two_pow_pos i), mul_comm (2 ^ (a - 1 - i)) 2,
        Nat.mul_add_mod, ih]; simp only [Finset.mem_insert, hlt.ne, false_or]
    · rw [Nat.add_div_left _ (Nat.two_pow_pos i), Nat.div_eq_of_lt hM]; simp
    · have hsum_lt : 2 ^ a + ∑ k ∈ s, 2 ^ k < 2 ^ i := by
        have h2 : 2 ^ (a + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
        rw [pow_succ'] at h2; omega
      rw [Nat.div_eq_of_lt hsum_lt, Nat.zero_mod]
      have hnot : i ∉ s := fun hi ↦ absurd (ha i hi) (not_lt.mpr hgt.le)
      simp only [Finset.mem_insert, hgt.ne', hnot, or_self, ↓reduceIte]

/-- Binary support of `∑ k ∈ A, 2 ^ k` recovers `A : Finset ℕ`. -/
theorem dyadicSupport_sum_two_pow (A : Finset ℕ) : dyadicSupport (∑ k ∈ A, 2 ^ k) = A := by
  ext i
  rw [dyadicSupport_def, Finset.mem_filter, Finset.mem_range, sum_two_pow_div_mod_two]
  refine ⟨fun ⟨_, hmod⟩ ↦ ?_, fun hi ↦ ⟨?_, by simp [hi]⟩⟩
  · split_ifs at hmod with hi; exact hi
  · exact Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by omega)
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi))

/-- Product of Rademacher functions over `A : Finset ℕ` equals `walshFun (∑ k ∈ A, 2 ^ k)`. -/
theorem prod_rademacherFun_eq_walshFun (A : Finset ℕ) (x : ℝ) :
    ∏ k ∈ A, MeasureTheory.rademacherFun (k + 1) x =
      MeasureTheory.walshFun (∑ k ∈ A, 2 ^ k) x := by
  rw [walshFun_eq_prod_dyadicSupport, dyadicSupport_sum_two_pow]

/-- Exact `L^2(0, 1)` norm identity for finite Rademacher chaos sums. -/
theorem integral_rademacher_chaos_finset_sq (ℱ : Finset (Finset ℕ)) (b : Finset ℕ → ℝ) :
    ∫ x in Set.Ioo (0 : ℝ) 1,
      (∑ A ∈ ℱ, b A * ∏ k ∈ A, MeasureTheory.rademacherFun (k + 1) x) ^ 2 =
        ∑ A ∈ ℱ, b A ^ 2 := by
  have hint : ∀ m₁ m₂ : ℕ,
      ∫ x in Set.Ioo (0 : ℝ) 1, MeasureTheory.walshFun m₁ x * MeasureTheory.walshFun m₂ x =
        if m₁ = m₂ then 1 else 0 := fun m₁ m₂ ↦ by
    let m : ℕ := max m₁ m₂ + 1
    have hm₁ : m₁ < 2 ^ m :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (Nat.le_succ _)) Nat.lt_two_pow_self
    have hm₂ : m₂ < 2 ^ m :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (Nat.le_succ _)) Nat.lt_two_pow_self
    have hstep := MeasureTheory.integral_dyadicStep_unitIntervalVolume m
      (fun x ↦ MeasureTheory.walshFun m₁ x * MeasureTheory.walshFun m₂ x)
      (fun k ↦ MeasureTheory.walshSign m k m₁ * MeasureTheory.walshSign m k m₂)
      (fun k _ x hx ↦ by
        rw [MeasureTheory.walshFun_on_dyadicIco hx hm₁, MeasureTheory.walshFun_on_dyadicIco hx hm₂])
    rw [MeasureTheory.unitIntervalVolume_def] at hstep
    rw [hstep, MeasureTheory.sum_walshSign_mul_left m m₁ m₂ hm₁ hm₂]; split_ifs <;> simp [div_self]
  let g : Finset ℕ × Finset ℕ → ℝ → ℝ := fun q x ↦ (b q.1 * b q.2) *
    (MeasureTheory.walshFun (∑ k ∈ q.1, 2 ^ k) x * MeasureTheory.walshFun (∑ k ∈ q.2, 2 ^ k) x)
  have hg_int : ∀ q, IntegrableOn (g q) (Set.Ioo (0 : ℝ) 1) volume := fun ⟨A₁, A₂⟩ ↦ by
    refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := |b A₁ * b A₂|)).mono'
      (((MeasureTheory.measurable_walshFun _).mul
        (MeasureTheory.measurable_walshFun _)).const_mul _).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    simp [g, Real.norm_eq_abs, abs_mul, MeasureTheory.abs_walshFun]
  have hint_sum : ∀ S : Finset (Finset ℕ × Finset ℕ),
      IntegrableOn (fun x ↦ ∑ q ∈ S, g q x) (Set.Ioo (0 : ℝ) 1) volume ∧
        ∫ x in Set.Ioo (0 : ℝ) 1, ∑ q ∈ S, g q x = ∑ q ∈ S, ∫ x in Set.Ioo (0 : ℝ) 1, g q x := by
    intro S; induction S using Finset.induction_on with
    | empty => exact ⟨by simp, by simp⟩
    | insert q S hq ih =>
      simp only [Finset.sum_insert hq]
      exact ⟨(hg_int q).add ih.1, by rw [integral_add (hg_int q) ih.1, ih.2]⟩
  have hsq : ∀ x : ℝ,
      (∑ A ∈ ℱ, b A * ∏ k ∈ A, MeasureTheory.rademacherFun (k + 1) x) ^ 2 =
        ∑ q ∈ ℱ ×ˢ ℱ, g q x := fun x ↦ by
    rw [Finset.sum_product]; simp_rw [prod_rademacherFun_eq_walshFun, sq, Finset.sum_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun A₁ _ ↦ Finset.sum_congr rfl fun A₂ _ ↦ by dsimp only [g]; ring
  simp_rw [hsq]; rw [(hint_sum _).2, Finset.sum_product]
  refine Finset.sum_congr rfl fun A₁ hA₁ ↦ ?_
  have hsum2 : ∑ A₂ ∈ ℱ, ∫ x in Set.Ioo (0 : ℝ) 1, g (A₁, A₂) x =
      ∑ A₂ ∈ ℱ, if A₁ = A₂ then b A₁ ^ 2 else 0 := by
    refine Finset.sum_congr rfl fun A₂ _ ↦ ?_
    dsimp only [g]; rw [integral_const_mul, hint]
    have hinj : (∑ k ∈ A₁, 2 ^ k) = (∑ k ∈ A₂, 2 ^ k) ↔ A₁ = A₂ :=
      ⟨fun heq ↦ by rw [← dyadicSupport_sum_two_pow A₁, ← dyadicSupport_sum_two_pow A₂, heq],
        fun heq ↦ by rw [heq]⟩
    by_cases h1 : (∑ k ∈ A₁, 2 ^ k) = (∑ k ∈ A₂, 2 ^ k)
    · have hA : A₁ = A₂ := hinj.mp h1; subst hA; simp [sq]
    · have hA : A₁ ≠ A₂ := fun heq ↦ h1 (hinj.mpr heq); simp [h1, hA]
  rw [hsum2, Finset.sum_ite_eq ℱ A₁]; simp [hA₁]

/-- **Bonami–Kiener inequality for finite families `ℱ ⊆ 𝒫_d(ℕ)`**:
for `p > 2` and `ℱ : Finset (Finset ℕ)` with `∀ A ∈ ℱ, A.card = d`,
`‖∑_{A ∈ ℱ} b_A w_A‖_p ≤ (p - 1)^{d/2} ‖∑_{A ∈ ℱ} b_A w_A‖_2`. -/
theorem bonami_kiener_rademacher_chaos_finset {d : ℕ} {p : ℝ} (hp : 2 < p)
    (ℱ : Finset (Finset ℕ)) (hℱ : ∀ A ∈ ℱ, A.card = d) (b : Finset ℕ → ℝ) :
    (∫ x in Set.Ioo (0 : ℝ) 1,
      |∑ A ∈ ℱ, b A * ∏ k ∈ A, MeasureTheory.rademacherFun (k + 1) x| ^ p) ^ (1 / p) ≤
      (p - 1) ^ ((d : ℝ) / 2) *
        (∫ x in Set.Ioo (0 : ℝ) 1,
          (∑ A ∈ ℱ, b A * ∏ k ∈ A, MeasureTheory.rademacherFun (k + 1) x) ^ 2) ^ (1 / 2 : ℝ) := by
  have hp1 : 0 < p - 1 := by linarith
  set ρ : ℝ := (Real.sqrt (p - 1))⁻¹
  have hρ_ne : ρ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr hp1)
  have hconst_eq : ρ⁻¹ ^ d = (p - 1) ^ ((d : ℝ) / 2) := by
    dsimp only [ρ]
    rw [inv_inv, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hp1.le]; congr 1; ring
  let n : ℕ := (ℱ.biUnion id).sup id + 1
  have hmem_n : ∀ A ∈ ℱ, ∀ k ∈ A, k < n := fun A hA k hk ↦
    Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_biUnion.mpr ⟨A, hA, hk⟩))
  let embed : Finset (Fin n) → Finset ℕ := fun S ↦ S.map Fin.valEmbedding
  let bFin : Finset (Fin n) → ℝ := fun S ↦ if embed S ∈ ℱ then b (embed S) else 0
  have hbridge : ∀ (v : Fin n → ℝ) (w : ℕ → ℝ), (∀ k : Fin n, v k = w k.1) →
      ∑ A ∈ ℱ, b A * ∏ k ∈ A, w k =
        ∑ S ∈ Finset.univ.powerset, bFin S * ∏ k ∈ S, v k := fun v w hvw ↦ by
    rw [Finset.powerset_univ]; symm
    refine Finset.sum_bij_ne_zero (fun S _ _ ↦ embed S)
      (fun S _ hne ↦ by
        dsimp only [bFin] at hne; split_ifs at hne with h
        · exact h
        · simp at hne)
      (fun S₁ _ _ S₂ _ _ heq ↦ Finset.map_injective Fin.valEmbedding heq) ?_ ?_
    · intro A hA hne
      let S : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ k.1 ∈ A
      have hS_embed : embed S = A := by
        ext m; simp only [embed, S, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.valEmbedding_apply]
        exact ⟨by rintro ⟨k, hk, rfl⟩; exact hk, fun hm ↦ ⟨⟨m, hmem_n A hA m hm⟩, hm, rfl⟩⟩
      have hprod : ∏ k ∈ S, v k = ∏ k ∈ A, w k := by
        conv_rhs => rw [← hS_embed]
        simp only [embed, Finset.prod_map, Fin.valEmbedding_apply, hvw]
      exact ⟨S, Finset.mem_univ _, by simp [bFin, hS_embed, hA, hprod, hne], hS_embed⟩
    · intro S _ hne
      have hmem : embed S ∈ ℱ := by
        dsimp only [bFin] at hne; split_ifs at hne with h
        · exact h
        · simp at hne
      simp only [bFin, hmem, ↓reduceIte, embed, Finset.prod_map, Fin.valEmbedding_apply, hvw]
  set c : Finset (Fin n) → ℝ := fun S ↦ ρ⁻¹ ^ d * bFin S
  have heval_lhs : ∀ ε : Fin n → Bool,
      evalBool (fun S ↦ ρ ^ S.card * c S) ε =
        ∑ S ∈ Finset.univ.powerset, bFin S * ∏ k ∈ S, boolSign (ε k) := fun ε ↦ by
    dsimp only [evalBool, c, bFin]; refine Finset.sum_congr rfl fun S _ ↦ ?_
    split_ifs with hmem
    · have hcard : S.card = d := by have := hℱ (embed S) hmem; simpa [embed] using this
      rw [hcard, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hρ_ne, one_pow, one_mul]
    · simp
  have heval_rhs : ∀ ε : Fin n → Bool,
      evalBool c ε =
        (p - 1) ^ ((d : ℝ) / 2) *
          ∑ S ∈ Finset.univ.powerset, bFin S * ∏ k ∈ S, boolSign (ε k) := fun ε ↦ by
    dsimp only [evalBool, c]; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ ↦ by rw [hconst_eq]; ring
  set R : ℝ → ℝ := fun x ↦ ∑ A ∈ ℱ, b A * ∏ k ∈ A, MeasureTheory.rademacherFun (k + 1) x
  have hR : ∀ x : ℝ, R x =
      ∑ S ∈ Finset.univ.powerset, bFin S * ∏ k ∈ S, MeasureTheory.rademacherFun (k.1 + 1) x :=
    fun x ↦ hbridge _ _ fun _ ↦ rfl
  have hlhs_eq : (∫ x in Set.Ioo (0 : ℝ) 1, |R x| ^ p) =
      (1 / (2 : ℝ) ^ n) * ∑ ε : Fin n → Bool, |evalBool (fun S ↦ ρ ^ S.card * c S) ε| ^ p := by
    simp_rw [hR, integral_rademacher_comp_eq_finBool n (fun v ↦ |∑ S ∈ Finset.univ.powerset,
      bFin S * ∏ k ∈ S, v k| ^ p)]
    congr 1; refine Finset.sum_congr rfl fun ε _ ↦ ?_; rw [heval_lhs ε]; rfl
  have hrhs_eq : (1 / (2 : ℝ) ^ n) * ∑ ε : Fin n → Bool, (evalBool c ε) ^ 2 =
      ((p - 1) ^ ((d : ℝ) / 2)) ^ 2 * ∫ x in Set.Ioo (0 : ℝ) 1, (R x) ^ 2 := by
    simp_rw [hR, integral_rademacher_comp_eq_finBool n (fun v ↦ (∑ S ∈ Finset.univ.powerset,
      bFin S * ∏ k ∈ S, v k) ^ 2), heval_rhs, mul_pow, ← Finset.mul_sum]
    dsimp only [boolSign]; ring
  change (∫ x in Set.Ioo (0 : ℝ) 1, |R x| ^ p) ^ (1 / p) ≤
    (p - 1) ^ ((d : ℝ) / 2) * (∫ x in Set.Ioo (0 : ℝ) 1, (R x) ^ 2) ^ (1 / 2 : ℝ)
  rw [hlhs_eq]
  calc ((1 / (2 : ℝ) ^ n) *
          ∑ ε : Fin n → Bool, |evalBool (fun S ↦ ρ ^ S.card * c S) ε| ^ p) ^ (1 / p)
      ≤ (((p - 1) ^ ((d : ℝ) / 2)) ^ 2 * ∫ x in Set.Ioo (0 : ℝ) 1, (R x) ^ 2) ^ (1 / 2 : ℝ) := by
        rw [← hrhs_eq]; exact bonami_beckner_finBool n c hp.le
    _ = (p - 1) ^ ((d : ℝ) / 2) * (∫ x in Set.Ioo (0 : ℝ) 1, (R x) ^ 2) ^ (1 / 2 : ℝ) := by
        rw [Real.mul_rpow (sq_nonneg _)
          (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _),
          ← Real.rpow_natCast ((p - 1) ^ ((d : ℝ) / 2)) 2,
          ← Real.rpow_mul (Real.rpow_nonneg hp1.le _), Nat.cast_ofNat,
          show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]

/-- **Bonami–Kiener inequality on `Fin n`**: for `p > 2` and a homogeneous
degree-`d` Rademacher chaos sum `S(x)` on `Fin n`, `‖S‖_p ≤ (p - 1)^{d/2} ‖S‖_2`. -/
theorem bonami_kiener_rademacher_chaos {d n : ℕ} {p : ℝ} (hp : 2 < p)
    (b : Finset (Fin n) → ℝ) :
    (∫ x in Set.Ioo (0 : ℝ) 1,
      |∑ S ∈ Finset.univ.powerset.filter (fun S ↦ S.card = d),
        b S * ∏ k ∈ S, MeasureTheory.rademacherFun (k.1 + 1) x| ^ p) ^ (1 / p) ≤
      (p - 1) ^ ((d : ℝ) / 2) *
        (∫ x in Set.Ioo (0 : ℝ) 1,
          (∑ S ∈ Finset.univ.powerset.filter (fun S ↦ S.card = d),
            b S * ∏ k ∈ S, MeasureTheory.rademacherFun (k.1 + 1) x) ^ 2) ^ (1 / 2 : ℝ) := by
  let S_d := Finset.univ.powerset.filter (fun S : Finset (Fin n) ↦ S.card = d)
  let embed : Finset (Fin n) → Finset ℕ := fun S ↦ S.map Fin.valEmbedding
  let bℕ : Finset ℕ → ℝ := fun A ↦ b (Finset.univ.filter fun k : Fin n ↦ k.1 ∈ A)
  have hℱ : ∀ A ∈ S_d.image embed, A.card = d := by
    intro A hA; rcases Finset.mem_image.mp hA with ⟨S, hS, rfl⟩
    rw [Finset.mem_filter] at hS; simp [embed, hS.2]
  have hsum : ∀ x : ℝ,
      ∑ S ∈ S_d, b S * ∏ k ∈ S, MeasureTheory.rademacherFun (k.1 + 1) x =
        ∑ A ∈ S_d.image embed, bℕ A * ∏ k ∈ A, MeasureTheory.rademacherFun (k + 1) x := fun x ↦ by
    rw [Finset.sum_image fun S₁ _ S₂ _ h ↦ Finset.map_injective Fin.valEmbedding h]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have hpre : (Finset.univ.filter fun k : Fin n ↦ k.1 ∈ embed S) = S := by
      ext k; simp [embed, Fin.val_inj]
    dsimp only [bℕ, embed]; rw [hpre, Finset.prod_map]; rfl
  change (∫ x in Set.Ioo (0 : ℝ) 1,
      |∑ S ∈ S_d, b S * ∏ k ∈ S, MeasureTheory.rademacherFun (k.1 + 1) x| ^ p) ^ (1 / p) ≤
    (p - 1) ^ ((d : ℝ) / 2) * (∫ x in Set.Ioo (0 : ℝ) 1,
      (∑ S ∈ S_d, b S * ∏ k ∈ S, MeasureTheory.rademacherFun (k.1 + 1) x) ^ 2) ^ (1 / 2 : ℝ)
  simp_rw [hsum]; exact bonami_kiener_rademacher_chaos_finset hp (S_d.image embed) hℱ bℕ

private lemma walsh_chaos_eq_rademacher_chaos (d N : ℕ) (b : ℕ → ℝ) (x : ℝ) :
    ∑ k ∈ (Finset.Icc 1 N).filter (fun k ↦ dyadicWeight k = d),
      b k * MeasureTheory.walshFun k x =
    ∑ A ∈ ((Finset.Icc 1 N).filter (fun k ↦ dyadicWeight k = d)).image dyadicSupport,
      b (∑ i ∈ A, 2 ^ i) * ∏ i ∈ A, MeasureTheory.rademacherFun (i + 1) x := by
  rw [Finset.sum_image (fun k₁ _ k₂ _ h ↦ dyadicSupport_injective h)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [sum_two_pow_dyadicSupport, walshFun_eq_prod_dyadicSupport]

/-- Exact `L^2(0, 1)` norm identity for canonical Walsh chaos sums (Eq. (1.12)). -/
theorem integral_walsh_chaos_sq {d N : ℕ} (b : ℕ → ℝ) :
    ∫ x in Set.Ioo (0 : ℝ) 1,
      (∑ k ∈ (Finset.Icc 1 N).filter (fun k ↦ dyadicWeight k = d),
        b k * MeasureTheory.walshFun k x) ^ 2 =
      ∑ k ∈ (Finset.Icc 1 N).filter (fun k ↦ dyadicWeight k = d), b k ^ 2 := by
  simp_rw [walsh_chaos_eq_rademacher_chaos]
  rw [integral_rademacher_chaos_finset_sq,
    Finset.sum_image (fun k₁ _ k₂ _ h ↦ dyadicSupport_injective h)]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [sum_two_pow_dyadicSupport]

/-- **Bonami–Kiener inequality in canonical Walsh numeration (Eq. (1.12)–Eq. (1.13))**:
for `d : ℕ` (in particular `d ≥ 2`), `p > 2`, and `S(x) = ∑_{1 ≤ k ≤ N, ρ(k) = d} b_k w_k(x)`,
`‖S‖_p ≤ (p - 1)^{d/2} ‖S‖_2`. -/
theorem bonami_kiener_walsh_chaos {d N : ℕ} {p : ℝ} (hp : 2 < p) (b : ℕ → ℝ) :
    (∫ x in Set.Ioo (0 : ℝ) 1,
      |∑ k ∈ (Finset.Icc 1 N).filter (fun k ↦ dyadicWeight k = d),
        b k * MeasureTheory.walshFun k x| ^ p) ^ (1 / p) ≤
      (p - 1) ^ ((d : ℝ) / 2) *
        (∫ x in Set.Ioo (0 : ℝ) 1,
          (∑ k ∈ (Finset.Icc 1 N).filter (fun k ↦ dyadicWeight k = d),
            b k * MeasureTheory.walshFun k x) ^ 2) ^ (1 / 2 : ℝ) := by
  have hℱ : ∀ A ∈ ((Finset.Icc 1 N).filter (fun k ↦ dyadicWeight k = d)).image dyadicSupport,
      A.card = d := by
    intro A hA; rcases Finset.mem_image.mp hA with ⟨k, hk, rfl⟩
    rw [Finset.mem_filter] at hk; exact hk.2
  simp_rw [walsh_chaos_eq_rademacher_chaos]; exact bonami_kiener_rademacher_chaos_finset hp _ hℱ _

end BonamiKiener

section BonamiKienerLpLq

/-- Explicit constant `C_{p,q,d}` for the `L^p`–`L^q` Rademacher/Walsh chaos comparison
Eq. (1.14) (`1 ≤ q < p < ∞`). -/
noncomputable def bonamiKienerLpLqConst (p q : ℝ) (d : ℕ) : ℝ :=
  if 2 ≤ q then (p - 1) ^ ((d : ℝ) / 2)
  else (max p 4 - 1) ^ ((d : ℝ) / 2) * (3 : ℝ) ^ ((d : ℝ) * (2 - q) / q)

theorem bonamiKienerLpLqConst_def (p q : ℝ) (d : ℕ) :
    bonamiKienerLpLqConst p q d =
      if 2 ≤ q then (p - 1) ^ ((d : ℝ) / 2)
      else (max p 4 - 1) ^ ((d : ℝ) / 2) * (3 : ℝ) ^ ((d : ℝ) * (2 - q) / q) := by
  rfl

/-- Positivity of the `L^p`–`L^q` Rademacher/Walsh chaos constant `C_{p,q,d}` for `1 ≤ q < p`. -/
theorem bonamiKienerLpLqConst_pos {p q : ℝ} (hq : 1 ≤ q) (hqp : q < p) (d : ℕ) :
    0 < bonamiKienerLpLqConst p q d := by
  rw [bonamiKienerLpLqConst_def]
  split_ifs with hq2
  · exact Real.rpow_pos_of_pos (sub_pos.mpr (lt_of_le_of_lt hq hqp)) _
  · exact mul_pos (Real.rpow_pos_of_pos (by linarith [le_max_right p (4 : ℝ)]) _)
      (Real.rpow_pos_of_pos (by norm_num) _)

private lemma finBool_Lp_mono {n : ℕ} (F : (Fin n → Bool) → ℝ) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (h : r₁ ≤ r₂) :
    ((1 / (2 : ℝ) ^ n) * ∑ ε : Fin n → Bool, |F ε| ^ r₁) ^ (1 / r₁) ≤
      ((1 / (2 : ℝ) ^ n) * ∑ ε : Fin n → Bool, |F ε| ^ r₂) ^ (1 / r₂) := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact le_rfl
  · have hr₂ : 0 < r₂ := hr₁.trans hlt
    have hdiff : 0 < r₂ - r₁ := sub_pos.mpr hlt
    have hconj : Real.HolderConjugate (r₂ / r₁) (r₂ / (r₂ - r₁)) :=
      Real.holderConjugate_iff.mpr ⟨(one_lt_div hr₁).mpr hlt, by field_simp; ring⟩
    have hhold := Real.inner_le_Lp_mul_Lq (Finset.univ : Finset (Fin n → Bool))
      (fun ε ↦ |F ε| ^ r₁) (fun _ ↦ (1 : ℝ)) hconj
    have hpow : ∀ ε : Fin n → Bool, |(|F ε| ^ r₁)| ^ (r₂ / r₁) = |F ε| ^ r₂ := fun ε ↦ by
      rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        ← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hr₁.ne']
    have hcard : ∑ _ε : Fin n → Bool, |(1 : ℝ)| ^ (r₂ / (r₂ - r₁)) = (2 : ℝ) ^ n := by
      simp [Fintype.card_bool, Fintype.card_fin]
    simp only [mul_one, hpow, hcard, one_div_div] at hhold
    set c : ℝ := (2 : ℝ) ^ n
    have hc : 0 < c := by positivity
    have hsum2 : 0 ≤ ∑ ε : Fin n → Bool, |F ε| ^ r₂ :=
      Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hc_pow : (1 / c) * c ^ ((r₂ - r₁) / r₂) = (1 / c) ^ (r₁ / r₂) := by
      calc (1 / c) * c ^ ((r₂ - r₁) / r₂)
          = c ^ (-1 : ℝ) * c ^ ((r₂ - r₁) / r₂) := by rw [one_div, Real.rpow_neg_one]
        _ = c ^ ((-1 : ℝ) + (r₂ - r₁) / r₂) := (Real.rpow_add hc _ _).symm
        _ = c ^ (-(r₁ / r₂)) := by congr 1; field_simp; ring
        _ = (1 / c) ^ (r₁ / r₂) := by rw [Real.rpow_neg hc.le, ← Real.inv_rpow hc.le, one_div]
    have havg : (1 / c) * ∑ ε : Fin n → Bool, |F ε| ^ r₁ ≤
        ((1 / c) * ∑ ε : Fin n → Bool, |F ε| ^ r₂) ^ (r₁ / r₂) := by
      calc (1 / c) * ∑ ε : Fin n → Bool, |F ε| ^ r₁
          ≤ (1 / c) * ((∑ ε : Fin n → Bool, |F ε| ^ r₂) ^ (r₁ / r₂) * c ^ ((r₂ - r₁) / r₂)) :=
            mul_le_mul_of_nonneg_left hhold (by positivity)
        _ = ((1 / c) * c ^ ((r₂ - r₁) / r₂)) * (∑ ε : Fin n → Bool, |F ε| ^ r₂) ^ (r₁ / r₂) := by
            ring
        _ = ((1 / c) * ∑ ε : Fin n → Bool, |F ε| ^ r₂) ^ (r₁ / r₂) := by
            rw [hc_pow, ← Real.mul_rpow (by positivity) hsum2]
    have hfinal := Real.rpow_le_rpow (by positivity) havg (by positivity : (0 : ℝ) ≤ 1 / r₁)
    rwa [← Real.rpow_mul (by positivity),
      show (r₁ / r₂) * (1 / r₁) = 1 / r₂ by field_simp] at hfinal

private lemma finBool_L2_sq_le {n : ℕ} (F : (Fin n → Bool) → ℝ) {q : ℝ}
    (hq0 : 0 < q) (hq2 : q < 2) :
    (1 / (2 : ℝ) ^ n) * ∑ ε : Fin n → Bool, |F ε| ^ (2 : ℝ) ≤
      ((1 / (2 : ℝ) ^ n) * ∑ ε : Fin n → Bool, |F ε| ^ q) ^ (2 / (4 - q)) *
        ((1 / (2 : ℝ) ^ n) * ∑ ε : Fin n → Bool, |F ε| ^ (4 : ℝ)) ^ ((2 - q) / (4 - q)) := by
  have h4q : 0 < 4 - q := by linarith
  have h2q : 0 < 2 - q := by linarith
  set θ : ℝ := 2 / (4 - q); set η : ℝ := (2 - q) / (4 - q)
  have hθ_pos : 0 < θ := div_pos zero_lt_two h4q
  have hη_pos : 0 < η := div_pos h2q h4q
  have hconj : Real.HolderConjugate ((4 - q) / 2) ((4 - q) / (2 - q)) :=
    Real.holderConjugate_iff.mpr ⟨(one_lt_div zero_lt_two).mpr (by linarith), by field_simp; ring⟩
  have hhold := Real.inner_le_Lp_mul_Lq (Finset.univ : Finset (Fin n → Bool))
    (fun ε ↦ |F ε| ^ (q * θ)) (fun ε ↦ |F ε| ^ (4 * η)) hconj
  have hmul : ∀ ε : Fin n → Bool, |F ε| ^ (q * θ) * |F ε| ^ (4 * η) = |F ε| ^ (2 : ℝ) := fun ε ↦ by
    rcases eq_or_lt_of_le (abs_nonneg (F ε)) with h0 | hpos
    · rw [← h0, Real.zero_rpow (mul_pos hq0 hθ_pos).ne',
        Real.zero_rpow (mul_pos (by norm_num) hη_pos).ne', mul_zero, Real.zero_rpow two_ne_zero]
    · rw [← Real.rpow_add hpos]; congr 1; dsimp only [θ, η]; field_simp; ring
  have hpow1 : ∀ ε : Fin n → Bool, |(|F ε| ^ (q * θ))| ^ ((4 - q) / 2) = |F ε| ^ q := fun ε ↦ by
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), ← Real.rpow_mul (abs_nonneg _)]
    congr 1; dsimp only [θ]; field_simp
  have hpow2 : ∀ ε : Fin n → Bool, |(|F ε| ^ (4 * η))| ^ ((4 - q) / (2 - q)) = |F ε| ^ (4 : ℝ) :=
    fun ε ↦ by
      rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), ← Real.rpow_mul (abs_nonneg _)]
      congr 1; dsimp only [η]; field_simp
  simp only [hmul, hpow1, hpow2, one_div_div] at hhold
  set c : ℝ := 1 / (2 : ℝ) ^ n
  have hc : 0 < c := by positivity
  have hc_split : c = c ^ θ * c ^ η := by
    rw [← Real.rpow_add hc, show θ + η = 1 by dsimp only [θ, η]; field_simp; ring, Real.rpow_one]
  calc c * ∑ ε : Fin n → Bool, |F ε| ^ (2 : ℝ)
      ≤ c * ((∑ ε : Fin n → Bool, |F ε| ^ q) ^ θ * (∑ ε : Fin n → Bool, |F ε| ^ (4 : ℝ)) ^ η) :=
        mul_le_mul_of_nonneg_left hhold hc.le
    _ = (c ^ θ * (∑ ε : Fin n → Bool, |F ε| ^ q) ^ θ) *
          (c ^ η * (∑ ε : Fin n → Bool, |F ε| ^ (4 : ℝ)) ^ η) := by
        conv_lhs => rw [hc_split]
        ring
    _ = (c * ∑ ε : Fin n → Bool, |F ε| ^ q) ^ θ *
          (c * ∑ ε : Fin n → Bool, |F ε| ^ (4 : ℝ)) ^ η := by
        rw [← Real.mul_rpow hc.le (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
          ← Real.mul_rpow hc.le (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]

private lemma l2_le_of_interp_and_l4 {N2 Nq N4 C4 q : ℝ}
    (hN2 : 0 ≤ N2) (hNq : 0 ≤ Nq) (hN4 : 0 ≤ N4) (hC4 : 0 < C4)
    (hq0 : 0 < q) (hq2 : q < 2)
    (hinterp : N2 ^ (2 : ℝ) ≤
      (Nq ^ q) ^ (2 / (4 - q)) * (N4 ^ (4 : ℝ)) ^ ((2 - q) / (4 - q)))
    (h4 : N4 ≤ C4 * N2) : N2 ≤ C4 ^ (2 * (2 - q) / q) * Nq := by
  rcases eq_or_lt_of_le hN2 with rfl | hN2_pos
  · positivity
  · have h4q : 0 < 4 - q := by linarith
    have h2q : 0 < 2 - q := by linarith
    set θ : ℝ := 2 / (4 - q); set η : ℝ := (2 - q) / (4 - q)
    have hη_pos : 0 < η := div_pos h2q h4q
    have hqθ_pos : 0 < q * θ := mul_pos hq0 (div_pos zero_lt_two h4q)
    have hstep1 : N2 ^ (q * θ) * N2 ^ (4 * η) ≤
        (Nq ^ (q * θ) * C4 ^ (4 * η)) * N2 ^ (4 * η) := by
      calc N2 ^ (q * θ) * N2 ^ (4 * η)
          = N2 ^ (2 : ℝ) := by
            rw [← Real.rpow_add hN2_pos]; congr 1; dsimp only [θ, η]; field_simp; ring
        _ ≤ (Nq ^ q) ^ θ * (N4 ^ (4 : ℝ)) ^ η := hinterp
        _ ≤ (Nq ^ q) ^ θ * ((C4 * N2) ^ (4 : ℝ)) ^ η :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Real.rpow_nonneg hN4 _)
              (Real.rpow_le_rpow hN4 h4 (by norm_num)) hη_pos.le)
              (Real.rpow_nonneg (Real.rpow_nonneg hNq _) _)
        _ = (Nq ^ (q * θ) * C4 ^ (4 * η)) * N2 ^ (4 * η) := by
            rw [← Real.rpow_mul hNq, ← Real.rpow_mul (mul_nonneg hC4.le hN2),
              Real.mul_rpow hC4.le hN2]; ring
    have hstep2 := le_of_mul_le_mul_right hstep1 (Real.rpow_pos_of_pos hN2_pos _)
    have hstep3 := Real.rpow_le_rpow (Real.rpow_nonneg hN2 _) hstep2
      (div_nonneg zero_le_one hqθ_pos.le)
    rw [rpow_div_self hN2 hqθ_pos.ne',
      Real.mul_rpow (Real.rpow_nonneg hNq _) (Real.rpow_nonneg hC4.le _),
      rpow_div_self hNq hqθ_pos.ne', ← Real.rpow_mul hC4.le, mul_comm Nq] at hstep3
    rwa [show 4 * η * (1 / (q * θ)) = 2 * (2 - q) / q by dsimp only [θ, η]; field_simp; ring]
      at hstep3

private lemma exists_finBool_rademacher_chaos (ℱ : Finset (Finset ℕ)) (b : Finset ℕ → ℝ) :
    ∃ (n : ℕ) (F : (Fin n → Bool) → ℝ), ∀ r : ℝ,
      ∫ x in Set.Ioo (0 : ℝ) 1,
        |∑ A ∈ ℱ, b A * ∏ k ∈ A, MeasureTheory.rademacherFun (k + 1) x| ^ r =
        (1 / (2 : ℝ) ^ n) * ∑ ε : Fin n → Bool, |F ε| ^ r := by
  let n : ℕ := (ℱ.biUnion id).sup id + 1
  let H : (Fin n → ℝ) → ℝ := fun v ↦
    ∑ A ∈ ℱ, b A * ∏ k ∈ A, if h : k < n then v ⟨k, h⟩ else 0
  refine ⟨n, fun ε ↦ H (fun k ↦ if ε k then (1 : ℝ) else -1), fun r ↦ ?_⟩
  have hR : ∀ x : ℝ,
      ∑ A ∈ ℱ, b A * ∏ k ∈ A, MeasureTheory.rademacherFun (k + 1) x =
        H (fun k : Fin n ↦ MeasureTheory.rademacherFun (k.1 + 1) x) := fun x ↦ by
    refine Finset.sum_congr rfl fun A hA ↦ congrArg (b A * ·) (Finset.prod_congr rfl fun k hk ↦ ?_)
    have hkn : k < n :=
      Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_biUnion.mpr ⟨A, hA, hk⟩))
    simp [hkn]
  simp_rw [hR]; exact integral_rademacher_comp_eq_finBool n (fun v ↦ |H v| ^ r)

/-- **Bonami–Kiener `L^p`–`L^q` comparison (Eq. (1.14)) for finite families `ℱ ⊆ 𝒫_d(ℕ)`**:
for `1 ≤ q < p < ∞` and `ℱ : Finset (Finset ℕ)` with `∀ A ∈ ℱ, A.card = d`,
`‖∑_{A ∈ ℱ} b_A w_A‖_p ≤ C_{p,q,d} ‖∑_{A ∈ ℱ} b_A w_A‖_q`. -/
theorem bonami_kiener_lp_lq_rademacher_chaos_finset {d : ℕ} {p q : ℝ} (hq : 1 ≤ q) (hqp : q < p)
    (ℱ : Finset (Finset ℕ)) (hℱ : ∀ A ∈ ℱ, A.card = d) (b : Finset ℕ → ℝ) :
    (∫ x in Set.Ioo (0 : ℝ) 1,
      |∑ A ∈ ℱ, b A * ∏ k ∈ A, MeasureTheory.rademacherFun (k + 1) x| ^ p) ^ (1 / p) ≤
      bonamiKienerLpLqConst p q d *
        (∫ x in Set.Ioo (0 : ℝ) 1,
          |∑ A ∈ ℱ, b A * ∏ k ∈ A, MeasureTheory.rademacherFun (k + 1) x| ^ q) ^ (1 / q) := by
  rcases exists_finBool_rademacher_chaos ℱ b with ⟨n, F, hF⟩
  set N : ℝ → ℝ := fun r ↦ ((1 / (2 : ℝ) ^ n) * ∑ ε : Fin n → Bool, |F ε| ^ r) ^ (1 / r)
  have hN_eq : ∀ r : ℝ,
      (∫ x in Set.Ioo (0 : ℝ) 1,
        |∑ A ∈ ℱ, b A * ∏ k ∈ A, MeasureTheory.rademacherFun (k + 1) x| ^ r) ^ (1 / r) = N r :=
    fun r ↦ by rw [hF r]
  have hN2_eq :
      (∫ x in Set.Ioo (0 : ℝ) 1,
        (∑ A ∈ ℱ, b A * ∏ k ∈ A, MeasureTheory.rademacherFun (k + 1) x) ^ 2) ^ (1 / 2 : ℝ) =
        N 2 := by
    have hsq : ∀ y : ℝ, y ^ 2 = |y| ^ (2 : ℝ) := fun y ↦ by rw [Real.rpow_two, sq_abs]
    simp_rw [hsq, hF 2]; rfl
  have hbk : ∀ r : ℝ, 2 < r → N r ≤ (r - 1) ^ ((d : ℝ) / 2) * N 2 := fun r hr ↦ by
    have h := bonami_kiener_rademacher_chaos_finset hr ℱ hℱ b
    rwa [hN_eq r, hN2_eq] at h
  rw [hN_eq p, hN_eq q, bonamiKienerLpLqConst_def]
  split_ifs with hq2
  · calc N p ≤ (p - 1) ^ ((d : ℝ) / 2) * N 2 := hbk p (lt_of_le_of_lt hq2 hqp)
      _ ≤ (p - 1) ^ ((d : ℝ) / 2) * N q :=
          mul_le_mul_of_nonneg_left (finBool_Lp_mono F zero_lt_two hq2)
            (Real.rpow_nonneg (by linarith) _)
  · have hq2' : q < 2 := not_le.mp hq2
    have hq0 : 0 < q := by linarith
    set r : ℝ := max p 4
    have hr2 : 2 < r := lt_of_lt_of_le (by norm_num) (le_max_right p 4)
    have hN4 : N 4 ≤ (3 : ℝ) ^ ((d : ℝ) / 2) * N 2 := by
      simpa [show (4 : ℝ) - 1 = 3 by norm_num] using hbk 4 (by norm_num)
    have hsum_nn : ∀ s : ℝ, 0 ≤ (1 / (2 : ℝ) ^ n) * ∑ ε : Fin n → Bool, |F ε| ^ s := fun s ↦
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    have hinterp : N 2 ^ (2 : ℝ) ≤
        (N q ^ q) ^ (2 / (4 - q)) * (N 4 ^ (4 : ℝ)) ^ ((2 - q) / (4 - q)) := by
      dsimp only [N]
      rw [rpow_one_div_self (hsum_nn 2) two_ne_zero, rpow_one_div_self (hsum_nn q) hq0.ne',
        rpow_one_div_self (hsum_nn 4) (by norm_num)]
      exact finBool_L2_sq_le F hq0 hq2'
    have hN2_le : N 2 ≤ (3 : ℝ) ^ ((d : ℝ) * (2 - q) / q) * N q := by
      have h := l2_le_of_interp_and_l4 (Real.rpow_nonneg (hsum_nn 2) _)
        (Real.rpow_nonneg (hsum_nn q) _) (Real.rpow_nonneg (hsum_nn 4) _)
        (Real.rpow_pos_of_pos (by norm_num) _) hq0 hq2' hinterp hN4
      rwa [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
        show ((d : ℝ) / 2) * (2 * (2 - q) / q) = (d : ℝ) * (2 - q) / q by ring] at h
    calc N p ≤ N r := finBool_Lp_mono F (by linarith) (le_max_left p 4)
      _ ≤ (r - 1) ^ ((d : ℝ) / 2) * N 2 := hbk r hr2
      _ ≤ (r - 1) ^ ((d : ℝ) / 2) * ((3 : ℝ) ^ ((d : ℝ) * (2 - q) / q) * N q) :=
          mul_le_mul_of_nonneg_left hN2_le (Real.rpow_nonneg (by linarith) _)
      _ = ((r - 1) ^ ((d : ℝ) / 2) * (3 : ℝ) ^ ((d : ℝ) * (2 - q) / q)) * N q := by ring

/-- **Bonami–Kiener `L^p`–`L^q` comparison in canonical Walsh numeration (Eq. (1.14))**:
for `1 ≤ q < p < ∞` and `S(x) = ∑_{1 ≤ k ≤ N, ρ(k) = d} b_k w_k(x)`,
`‖S‖_p ≤ C_{p,q,d} ‖S‖_q`. -/
theorem bonami_kiener_lp_lq_walsh_chaos {d N : ℕ} {p q : ℝ} (hq : 1 ≤ q) (hqp : q < p)
    (b : ℕ → ℝ) :
    (∫ x in Set.Ioo (0 : ℝ) 1,
      |∑ k ∈ (Finset.Icc 1 N).filter (fun k ↦ dyadicWeight k = d),
        b k * MeasureTheory.walshFun k x| ^ p) ^ (1 / p) ≤
      bonamiKienerLpLqConst p q d *
        (∫ x in Set.Ioo (0 : ℝ) 1,
          |∑ k ∈ (Finset.Icc 1 N).filter (fun k ↦ dyadicWeight k = d),
            b k * MeasureTheory.walshFun k x| ^ q) ^ (1 / q) := by
  have hℱ : ∀ A ∈ ((Finset.Icc 1 N).filter (fun k ↦ dyadicWeight k = d)).image dyadicSupport,
      A.card = d := by
    intro A hA; rcases Finset.mem_image.mp hA with ⟨k, hk, rfl⟩
    rw [Finset.mem_filter] at hk; exact hk.2
  simp_rw [walsh_chaos_eq_rademacher_chaos]
  exact bonami_kiener_lp_lq_rademacher_chaos_finset hq hqp _ hℱ _

end BonamiKienerLpLq

end Papers.arxiv_2212_05431

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ning-An Lai, Nico Michele Schiavone,
   "Lifespan estimates for the compressible Euler equations with damping via Orlicz spaces
   techniques", arXiv:2211.11377v1, https://arxiv.org/abs/2211.11377, DOI:
   https://doi.org/10.1007/s00028-023-00918-7. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.LiZhouBlowup
public import PaperLib.MeasureTheory.Function.OrliczNorm

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Specialized Orlicz Profiles $\Upsilon_\gamma$, $\Xi_\gamma$, and Pressure Remainder Bounds

Formalization of Section 4 (`\label{def:complY}`–`\label{lem:luxest}`) and the pressure
nonlinearity comparison (`R(ρ - 1) ≈ Υ(ρ - 1)`, lines 1953–1957) from Ning-An Lai and
Nico Michele Schiavone, *Lifespan estimates for the compressible Euler equations with damping via
Orlicz spaces techniques* (`arXiv:2211.11377v1`,
`20221121_LaiSchiavone.tex`).

## Main declarations

* `Papers.arxiv_2211_11377.orliczUpsilon`, `orliczUpsilon_def`, `orliczUpsilon_zero`,
  `orliczUpsilon_neg`, `orliczUpsilon_abs`, `orliczUpsilon_of_nonneg`, `orliczUpsilon_nonneg`,
  `orliczUpsilon_pos`, `strictMonoOn_orliczUpsilon`, `isNFunction_orliczUpsilon`,
  `orliczUpsilon_nComplement`, `orliczUpsilon_approx`, `orliczUpsilon_approx_Icc`,
  `isTwoPowerGrowth_orliczUpsilon`, `orliczUpsilon_super_rpow_two`,
  `nFunctionInv_orliczUpsilon_approx_Icc`, `nFunctionInv_nComplement_orliczUpsilon_approx_Icc`.
* `Papers.arxiv_2211_11377.orliczXi`, `orliczXi_def`, `orliczXi_zero`, `orliczXi_neg`,
  `orliczXi_abs`, `orliczXi_nonneg`, `orliczXi_approx`.
* `Papers.arxiv_2211_11377.orliczUpsilon_supermultiplicative`,
  `orliczUpsilon_mixed_submultiplicative`, `orliczXi_submultiplicative`,
  `orliczUpsilon_submultiplicative`, `orliczUpsilon_mixed_supermultiplicative`,
  `orliczXi_supermultiplicative` (Lemma `\label{lem:supersubmolt}`).
* `Papers.arxiv_2211_11377.memOrlicz_and_luxemburgNorm_le_of_integral_orliczUpsilon_le`,
  `luxemburgNorm_le_of_integral_orliczUpsilon_le` (Lemma `\label{lem:luxest}`).
* `Papers.arxiv_2211_11377.eulerPressureRem`, `eulerPressureRem_def`,
  `eulerPressureRem_eq_orliczUpsilon`, `eulerPressureRem_nonneg`,
  `eulerPressureRem_approx_orliczUpsilon`.

## Source correspondence

* `\label{def:Y}` (`1638–1640`): `orliczUpsilon`.
* `\label{def:complY}` (`1641–1645`): `orliczUpsilon_nComplement`.
* `\label{eq:approxY}` (`1655–1666`): `orliczUpsilon_approx`.
* `\label{def:X}` (`1669–1687`): `orliczXi`, `orliczXi_approx`.
* `\label{lem:supersubmolt}` (`1691–1733`): `orliczUpsilon_supermultiplicative`,
  `orliczUpsilon_mixed_submultiplicative`,
  `orliczXi_submultiplicative`, `orliczUpsilon_submultiplicative`,
  `orliczUpsilon_mixed_supermultiplicative`, `orliczXi_supermultiplicative`.
* `\label{lem:luxest}` (`1742–1779`):
  `memOrlicz_and_luxemburgNorm_le_of_integral_orliczUpsilon_le`,
  `luxemburgNorm_le_of_integral_orliczUpsilon_le`.
* `\label{def:R}` & lines `1953–1957`: `eulerPressureRem`, `eulerPressureRem_approx_orliczUpsilon`.

## Formalization Notes

None.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2211_11377

/-! ### 1. The N-function `Υ_γ`, its complement `Υ_γ*`, and two-regime power asymptotics -/

section UpsilonProfile

private def realSign (p : ℝ) : ℝ := if 0 < p then 1 else if p < 0 then -1 else 0

private lemma realSign_of_pos {p : ℝ} (hp : 0 < p) : realSign p = 1 := by
  simp [realSign, hp]

private lemma realSign_of_neg {p : ℝ} (hp : p < 0) : realSign p = -1 := by
  simp [realSign, hp, hp.not_gt]

private lemma realSign_zero : realSign 0 = 0 := by simp [realSign]

/-- The specialized Orlicz profile `\Upsilon_\gamma(p) := \frac{(|p| + 1)^\gamma - 1}{\gamma} - |p|`
(`\eqref{def:Y}`). -/
def orliczUpsilon (γ p : ℝ) : ℝ := ((|p| + 1) ^ γ - 1) / γ - |p|

/-- Definitional unfolding of `orliczUpsilon`. -/
theorem orliczUpsilon_def (γ p : ℝ) : orliczUpsilon γ p = ((|p| + 1) ^ γ - 1) / γ - |p| := rfl

@[simp, grind =]
theorem orliczUpsilon_zero (γ : ℝ) : orliczUpsilon γ 0 = 0 := by simp [orliczUpsilon_def]

@[simp, grind =]
theorem orliczUpsilon_neg (γ p : ℝ) : orliczUpsilon γ (-p) = orliczUpsilon γ p := by
  simp [orliczUpsilon_def]

@[simp, grind =]
theorem orliczUpsilon_abs (γ p : ℝ) : orliczUpsilon γ |p| = orliczUpsilon γ p := by
  simp [orliczUpsilon_def]

theorem orliczUpsilon_of_nonneg {γ p : ℝ} (hp : 0 ≤ p) :
    orliczUpsilon γ p = ((p + 1) ^ γ - 1) / γ - p := by
  rw [orliczUpsilon_def, abs_of_nonneg hp]

private theorem hasDerivAt_orliczUpsilon_of_nonneg {γ p : ℝ} (hγ : 1 < γ) (hp : 0 ≤ p) :
    HasDerivAt (fun t : ℝ ↦ ((t + 1) ^ γ - 1) / γ - t) ((p + 1) ^ (γ - 1) - 1) p := by
  have h1p : 0 < p + 1 := by linarith [hp]
  have hlin : HasDerivAt (fun t : ℝ ↦ t + 1) 1 p := (hasDerivAt_id p).add_const 1
  have hrpow : HasDerivAt (fun t : ℝ ↦ ((t + 1) ^ γ - 1) / γ) ((p + 1) ^ (γ - 1)) p := by
    refine (((Real.hasDerivAt_rpow_const (p := γ) (Or.inl h1p.ne')).comp p hlin).sub_const 1
      |>.div_const γ).congr_deriv ?_
    have hγ0 : γ ≠ 0 := (zero_lt_one.trans hγ).ne'
    field_simp [hγ0]
  exact hrpow.sub (hasDerivAt_id p)

private theorem hasDerivAt_orliczUpsilon_all (γ : ℝ) (hγ : 1 < γ) (p : ℝ) :
    HasDerivAt (orliczUpsilon γ) (realSign p * ((|p| + 1) ^ (γ - 1) - 1)) p := by
  rcases lt_trichotomy p 0 with hp | rfl | hp
  · have hcomp := (hasDerivAt_orliczUpsilon_of_nonneg hγ (neg_pos.mpr hp).le).comp p
      (hasDerivAt_neg p)
    have heq : (fun t : ℝ ↦ ((-t + 1) ^ γ - 1) / γ - -t) =ᶠ[𝓝 p] orliczUpsilon γ :=
      eventually_of_mem (Iio_mem_nhds hp) fun t ht ↦ by
        rw [orliczUpsilon_def, abs_of_neg ht]
    refine (hcomp.congr_of_eventuallyEq heq.symm).congr_deriv ?_
    rw [realSign_of_neg hp, abs_of_neg hp]; ring
  · rw [abs_zero, realSign_zero, zero_mul, hasDerivAt_iff_tendsto_slope_zero]
    have hbnd : ∀ t : ℝ, ‖t⁻¹ • (orliczUpsilon γ (0 + t) - orliczUpsilon γ 0)‖ ≤
        (|t| + 1) ^ (γ - 1) - 1 := fun t ↦ by
      rw [zero_add, orliczUpsilon_zero, sub_zero, norm_smul, Real.norm_eq_abs, abs_inv,
        Real.norm_eq_abs]
      by_cases ht0 : t = 0
      · simp [ht0]
      set a := |t|; have ha : 0 < a := abs_pos.mpr ht0
      have hderiv : ∀ x ∈ Icc 0 a, HasDerivAt (fun s ↦ ((s + 1) ^ γ - 1) / γ - s)
          ((x + 1) ^ (γ - 1) - 1) x := fun x hx ↦
        hasDerivAt_orliczUpsilon_of_nonneg hγ hx.1
      have hmono : StrictMonoOn (fun s ↦ ((s + 1) ^ γ - 1) / γ - s) (Icc 0 a) :=
        strictMonoOn_of_deriv_pos (convex_Icc 0 a)
          (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
          fun x hx ↦ by
            rw [interior_Icc] at hx; rw [(hderiv x ⟨hx.1.le, hx.2.le⟩).deriv]
            exact sub_pos.mpr (Real.one_lt_rpow (by linarith [hx.1]) (by linarith))
      have hnn : 0 ≤ ((a + 1) ^ γ - 1) / γ - a := by
        simpa using (hmono (left_mem_Icc.mpr ha.le) (right_mem_Icc.mpr ha.le) ha).le
      obtain ⟨c, hc, hcmvt⟩ := exists_hasDerivAt_eq_slope (fun s ↦ ((s + 1) ^ γ - 1) / γ - s)
        (fun s ↦ (s + 1) ^ (γ - 1) - 1) ha
        (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
        fun x hx ↦ hderiv x ⟨hx.1.le, hx.2.le⟩
      simp only [zero_add, Real.one_rpow, sub_self, zero_div, sub_zero] at hcmvt
      rw [orliczUpsilon_def, abs_of_nonneg hnn, ← div_eq_inv_mul, ← hcmvt]
      exact sub_le_sub_right (Real.rpow_le_rpow (by linarith [hc.1]) (by linarith [hc.2])
        (by linarith)) 1
    refine squeeze_zero_norm' (Eventually.of_forall hbnd) ?_
    have htend : Tendsto (fun t : ℝ ↦ (|t| + 1) ^ (γ - 1) - 1) (𝓝[≠] 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ ↦ (|t| + 1) ^ (γ - 1) - 1) :=
        ((continuous_abs.add continuous_const).rpow_const fun x ↦
          Or.inl (by linarith [abs_nonneg x] : |x| + 1 ≠ 0)).sub continuous_const
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    exact htend
  · have hcomp := hasDerivAt_orliczUpsilon_of_nonneg hγ hp.le
    have heq : (fun t : ℝ ↦ ((t + 1) ^ γ - 1) / γ - t) =ᶠ[𝓝 p] orliczUpsilon γ :=
      eventually_of_mem (Ioi_mem_nhds hp) fun t ht ↦ by
        rw [orliczUpsilon_def, abs_of_nonneg ht.le]
    refine (hcomp.congr_of_eventuallyEq heq.symm).congr_deriv ?_
    rw [realSign_of_pos hp, abs_of_pos hp, one_mul]

/-- `orliczUpsilon γ` is strictly increasing on `[0, ∞)` for `γ > 1`. -/
theorem strictMonoOn_orliczUpsilon {γ : ℝ} (hγ : 1 < γ) :
    StrictMonoOn (orliczUpsilon γ) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) (fun p _ ↦
      (hasDerivAt_orliczUpsilon_all γ hγ p).continuousAt.continuousWithinAt) fun p hp ↦ ?_
  rw [interior_Ici, Set.mem_Ioi] at hp
  rw [(hasDerivAt_orliczUpsilon_all γ hγ p).deriv, realSign_of_pos hp, one_mul, abs_of_pos hp]
  exact sub_pos.mpr (Real.one_lt_rpow (by linarith) (by linarith))

/-- Nonnegativity of `orliczUpsilon γ p` for `γ > 1`. -/
theorem orliczUpsilon_nonneg {γ : ℝ} (hγ : 1 < γ) (p : ℝ) : 0 ≤ orliczUpsilon γ p := by
  rw [← orliczUpsilon_abs]
  rcases eq_or_lt_of_le (abs_nonneg p) with h0 | hpos
  · simp [← h0]
  · exact (orliczUpsilon_zero γ ▸ (strictMonoOn_orliczUpsilon hγ) Set.self_mem_Ici
      (abs_nonneg p) hpos).le

/-- Strict positivity of `orliczUpsilon γ p` for `γ > 1` and `p ≠ 0`. -/
theorem orliczUpsilon_pos {γ : ℝ} (hγ : 1 < γ) {p : ℝ} (hp : p ≠ 0) : 0 < orliczUpsilon γ p := by
  rw [← orliczUpsilon_abs, ← orliczUpsilon_zero γ]
  exact strictMonoOn_orliczUpsilon hγ Set.self_mem_Ici (abs_nonneg p) (abs_pos.mpr hp)

/-- For every `γ > 1`, `orliczUpsilon γ` is a real Krasnosel'skii–Rutickii $N$-function. -/
theorem isNFunction_orliczUpsilon {γ : ℝ} (hγ : 1 < γ) : IsNFunction (orliczUpsilon γ) := by
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hderiv_mono : Monotone (deriv (orliczUpsilon γ)) := by
    rw [show deriv (orliczUpsilon γ) = fun p ↦ realSign p * ((|p| + 1) ^ (γ - 1) - 1) from
      funext fun p ↦ (hasDerivAt_orliczUpsilon_all γ hγ p).deriv]
    intro a b hab; dsimp only
    rcases le_or_gt 0 a with ha | ha
    · have hb := ha.trans hab
      rcases ha.eq_or_lt with rfl | ha_pos <;> rcases hb.eq_or_lt with rfl | hb_pos
      · exact le_rfl
      · rw [realSign_zero, zero_mul, realSign_of_pos hb_pos, one_mul, abs_of_pos hb_pos]
        exact sub_nonneg.mpr (Real.one_le_rpow (by linarith) (by linarith))
      · linarith
      · rw [realSign_of_pos ha_pos, realSign_of_pos hb_pos, one_mul, one_mul,
          abs_of_pos ha_pos, abs_of_pos hb_pos]
        exact sub_le_sub_right (Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)) 1
    · rcases le_or_gt 0 b with hb | hb
      · have ha' : realSign a * ((|a| + 1) ^ (γ - 1) - 1) ≤ 0 := by
          rw [realSign_of_neg ha, neg_one_mul, neg_nonpos]
          exact sub_nonneg.mpr (Real.one_le_rpow (by linarith [abs_nonneg a]) (by linarith))
        have hb' : 0 ≤ realSign b * ((|b| + 1) ^ (γ - 1) - 1) := by
          rcases hb.eq_or_lt with rfl | hb_pos
          · simp [realSign_zero]
          · rw [realSign_of_pos hb_pos, one_mul]
            exact sub_nonneg.mpr (Real.one_le_rpow (by linarith [abs_nonneg b]) (by linarith))
        exact ha'.trans hb'
      · rw [realSign_of_neg ha, realSign_of_neg hb, neg_one_mul, neg_one_mul, neg_le_neg_iff,
          abs_of_neg ha, abs_of_neg hb]
        exact sub_le_sub_right (Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)) 1
  rw [isNFunction_iff]
  refine ⟨orliczUpsilon_neg γ, hderiv_mono.convexOn_univ_of_deriv fun p ↦
      (hasDerivAt_orliczUpsilon_all γ hγ p).differentiableAt, fun p ↦ ?_, ?_, ?_⟩
  · exact ⟨fun h ↦ by_contra fun hp0 ↦ (orliczUpsilon_pos hγ hp0).ne' h,
      fun h ↦ by rw [h, orliczUpsilon_zero]⟩
  · have hd0 := (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_orliczUpsilon_all γ hγ 0)).mono_left
      (nhdsWithin_mono _ (fun _ ht ↦ ne_of_gt (Set.mem_Ioi.mp ht)))
    have h0 : realSign 0 * ((|(0 : ℝ)| + 1) ^ (γ - 1) - 1) = 0 := by simp [realSign_zero]
    rw [h0] at hd0
    exact hd0.congr fun t ↦ by simp [slope_def_field]
  · refine tendsto_atTop_mono' atTop
      (eventually_atTop.2 ⟨(1 : ℝ), fun t ht ↦ ?_⟩)
      ((((tendsto_rpow_atTop (sub_pos.mpr hγ)).atTop_div_const hγ0).atTop_add
        (tendsto_const_nhds (x := -(1 / γ)))).atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
    dsimp only
    have ht0 : 0 < t := zero_lt_one.trans_le ht
    have h1 : t ^ γ ≤ (t + 1) ^ γ := Real.rpow_le_rpow ht0.le (by linarith) hγ0.le
    have h2 : t ^ (γ - 1) * t = t ^ γ := by
      rw [← Real.rpow_add_one ht0.ne', sub_add_cancel]
    have h3 : 1 / (γ * t) ≤ 1 / γ := div_le_div_of_nonneg_left zero_le_one hγ0
      (le_mul_of_one_le_right hγ0.le ht)
    rw [orliczUpsilon_of_nonneg ht0.le, sub_div, div_self ht0.ne', sub_div, sub_div,
      div_div, div_div]
    have h4 : t ^ (γ - 1) / γ ≤ t ^ γ / (γ * t) := by
      rw [div_le_div_iff₀ hγ0 (mul_pos hγ0 ht0)]
      exact le_of_eq (by linear_combination γ * h2)
    linarith [div_le_div_of_nonneg_right h1 (mul_pos hγ0 ht0).le]

/-- Exact Legendre–Fenchel complement of `orliczUpsilon γ` (`\eqref{def:complY}`):
`nComplement (orliczUpsilon γ) q = orliczUpsilon (γ / (γ - 1)) q` for every `γ > 1`. -/
theorem orliczUpsilon_nComplement {γ : ℝ} (hγ : 1 < γ) (q : ℝ) :
    MeasureTheory.nComplement (orliczUpsilon γ) q = orliczUpsilon (γ / (γ - 1)) q := by
  set γ' : ℝ := γ / (γ - 1)
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hγ' : 1 < γ' := (one_lt_div hγ1).mpr (by linarith)
  have hγ'1 : γ' - 1 = (γ - 1)⁻¹ := by dsimp [γ']; field_simp [hγ1.ne']; ring
  have hmul_exp : γ * (γ' - 1) = γ' := by rw [hγ'1]; dsimp [γ']; field_simp [hγ1.ne']
  have hconj : 1 - 1 / γ = 1 / γ' := by dsimp [γ']; field_simp [hγ0.ne', hγ1.ne']
  set u : ℝ := |q| + 1
  have hu : 1 ≤ u := by linarith [abs_nonneg q]
  have hu_pos : 0 < u := zero_lt_one.trans_le hu
  set t₀ : ℝ := u ^ (γ' - 1) - 1
  have ht₀ : 0 ≤ t₀ := sub_nonneg.mpr (Real.one_le_rpow hu (by linarith))
  have ht₀1 : t₀ + 1 = u ^ (γ' - 1) := sub_add_cancel _ 1
  have huγ' : (t₀ + 1) ^ γ = u ^ γ' := by
    conv_lhs => rw [ht₀1, ← Real.rpow_mul hu_pos.le, mul_comm (γ' - 1) γ, hmul_exp]
  have hval : t₀ * |q| - orliczUpsilon γ t₀ = orliczUpsilon γ' q := by
    rw [orliczUpsilon_of_nonneg ht₀, huγ', orliczUpsilon_def]
    have hu_eq : u ^ (γ' - 1) * u = u ^ γ' := by
      rw [← Real.rpow_add_one hu_pos.ne', sub_add_cancel]
    calc
      t₀ * |q| - ((u ^ γ' - 1) / γ - t₀)
          = (u ^ (γ' - 1) - 1) * u - (u ^ γ' - 1) / γ := by dsimp only [t₀, u]; ring
      _ = u ^ γ' * (1 - 1 / γ) - u + 1 / γ := by rw [sub_mul, one_mul, hu_eq]; ring
      _ = u ^ γ' * (1 / γ') - u + 1 / γ := by rw [hconj]
      _ = u ^ γ' / γ' - u + (1 - (1 - 1 / γ)) := by ring
      _ = ((|q| + 1) ^ γ' - 1) / γ' - |q| := by rw [hconj]; dsimp only [u]; ring
  refine le_antisymm ?_ (hval ▸ (isNFunction_orliczUpsilon hγ).sub_le_nComplement ht₀ q)
  rw [nComplement_def]
  refine csSup_le ⟨0, 0, le_rfl, by simp⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  rw [orliczUpsilon_of_nonneg ht, ← hval, orliczUpsilon_of_nonneg ht₀]
  set g : ℝ → ℝ := fun s ↦ s * u - ((s + 1) ^ γ - 1) / γ
  have hgm_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivAt g (u - (s + 1) ^ (γ - 1)) s := fun s hs ↦ by
    have hs0 : 0 ≤ s := Set.mem_Ici.mp hs
    have hlin : HasDerivAt (fun x : ℝ ↦ x + 1) 1 s := (hasDerivAt_id s).add_const 1
    have hrpow : HasDerivAt (fun x : ℝ ↦ ((x + 1) ^ γ - 1) / γ) ((s + 1) ^ (γ - 1)) s := by
      refine (((Real.hasDerivAt_rpow_const (p := γ) (Or.inl (by linarith [hs0] :
        (s + 1 : ℝ) ≠ 0))).comp s hlin).sub_const 1 |>.div_const γ).congr_deriv ?_
      field_simp [hγ0.ne']
    exact ((((hasDerivAt_id s).mul_const u).sub hrpow).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have hle_t₀ : g t ≤ g t₀ := by
    rcases le_total t t₀ with htt₀ | ht₀t
    · refine (monotoneOn_of_deriv_nonneg (convex_Icc 0 t₀)
        (fun s hs ↦ (hgm_deriv s hs.1).continuousAt.continuousWithinAt)
        (fun s hs ↦ (hgm_deriv s (interior_subset hs).1).differentiableAt.differentiableWithinAt)
        fun s hs ↦ ?_) ⟨ht, htt₀⟩ ⟨ht₀, le_rfl⟩ htt₀
      rw [interior_Icc] at hs; rw [(hgm_deriv s hs.1.le).deriv, sub_nonneg]
      have hs1 : (s + 1) ^ (γ - 1) ≤ (t₀ + 1) ^ (γ - 1) :=
        Real.rpow_le_rpow (by linarith [hs.1]) (by linarith [hs.2]) hγ1.le
      rwa [ht₀1, ← Real.rpow_mul hu_pos.le, hγ'1, inv_mul_cancel₀ hγ1.ne', Real.rpow_one] at hs1
    · refine (antitoneOn_of_deriv_nonpos (convex_Icc t₀ t)
        (fun s hs ↦ (hgm_deriv s (ht₀.trans hs.1)).continuousAt.continuousWithinAt)
        (fun s hs ↦ (hgm_deriv s (ht₀.trans (interior_subset hs).1)).differentiableAt
          |>.differentiableWithinAt) fun s hs ↦ ?_) ⟨le_rfl, ht₀t⟩ ⟨ht₀t, le_rfl⟩ ht₀t
      rw [interior_Icc] at hs; rw [(hgm_deriv s (ht₀.trans hs.1.le)).deriv, sub_nonpos]
      have hs1 : (t₀ + 1) ^ (γ - 1) ≤ (s + 1) ^ (γ - 1) :=
        Real.rpow_le_rpow (by linarith) (by linarith [hs.1]) hγ1.le
      rwa [ht₀1, ← Real.rpow_mul hu_pos.le, hγ'1, inv_mul_cancel₀ hγ1.ne', Real.rpow_one] at hs1
  dsimp only [g, u] at hle_t₀; linarith

/-- Two-sided asymptotic power equivalence `\eqref{eq:approxY}` for `orliczUpsilon γ` (`γ > 1`):
`orliczUpsilon γ p ≈ if |p| ≤ 1 then |p| ^ 2 else |p| ^ γ`. -/
theorem orliczUpsilon_approx {γ : ℝ} (hγ : 1 < γ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ p : ℝ,
      c₁ * (if |p| ≤ 1 then |p| ^ 2 else |p| ^ γ) ≤ orliczUpsilon γ p ∧
      orliczUpsilon γ p ≤ c₂ * (if |p| ≤ 1 then |p| ^ 2 else |p| ^ γ) := by
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  set a₂ : ℝ := (γ - 1) * min 1 ((2 : ℝ) ^ (γ - 2))
  set b₂ : ℝ := (γ - 1) * max 1 ((2 : ℝ) ^ (γ - 2))
  have ha₂ : 0 < a₂ := mul_pos hγ1 (lt_min zero_lt_one (Real.rpow_pos_of_pos two_pos _))
  have hb₂ : 0 < b₂ := mul_pos hγ1 (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hsmall_lo : ∀ t ∈ Icc (0 : ℝ) 1, (a₂ / 2) * t ^ 2 ≤ orliczUpsilon γ t := fun t ht ↦ by
    let g' : ℝ → ℝ := fun s ↦ (s + 1) ^ (γ - 1) - 1 - a₂ * s
    have hg'' : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt g' ((γ - 1) * (s + 1) ^ (γ - 2) - a₂) s :=
      fun s hs ↦ by
        have hlin : HasDerivAt (fun x : ℝ ↦ x + 1) 1 s := (hasDerivAt_id s).add_const 1
        refine (((Real.hasDerivAt_rpow_const (p := γ - 1) (Or.inl (by linarith [hs.1] :
          (s + 1 : ℝ) ≠ 0))).comp s hlin).sub_const 1).sub ((hasDerivAt_id s).const_mul a₂)
          |>.congr_deriv ?_
        simp only [mul_one, show γ - 1 - 1 = γ - 2 by ring]
    have hg'_nn : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ g' s := fun s hs ↦ by
      have hm := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) 1)
        (fun x hx ↦ (hg'' x hx).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hg'' x (interior_subset hx)).differentiableAt.differentiableWithinAt)
        fun x hx ↦ by
          rw [interior_Icc] at hx; rw [(hg'' x (Ioo_subset_Icc_self hx)).deriv, sub_nonneg]
          refine mul_le_mul_of_nonneg_left ?_ hγ1.le
          rcases le_or_gt 2 γ with h2γ | hγ2
          · exact (min_le_left _ _).trans (Real.one_le_rpow (by linarith [hx.1]) (by linarith))
          · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos (by linarith [hx.1])
              (by linarith [hx.2]) (by linarith))
      simpa [g'] using hm (left_mem_Icc.mpr zero_le_one) hs hs.1
    let g : ℝ → ℝ := fun s ↦ ((s + 1) ^ γ - 1) / γ - s - (a₂ / 2) * s ^ 2
    have hg' : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' s) s := fun s hs ↦ by
      refine ((hasDerivAt_orliczUpsilon_of_nonneg hγ hs.1).sub
        (((hasDerivAt_pow 2 s).const_mul (a₂ / 2)))).congr_deriv ?_
      dsimp only [g']; ring
    have hg_m := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) 1)
      (fun x hx ↦ (hg' x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hg' x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx ↦ by rw [(hg' x (interior_subset hx)).deriv]; exact hg'_nn x (interior_subset hx)
    have h0 := hg_m (left_mem_Icc.mpr zero_le_one) ht ht.1
    simp only [g, zero_add, Real.one_rpow, sub_self, zero_div, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, ← orliczUpsilon_of_nonneg ht.1] at h0
    linarith
  have hsmall_hi : ∀ t ∈ Icc (0 : ℝ) 1, orliczUpsilon γ t ≤ (b₂ / 2) * t ^ 2 := fun t ht ↦ by
    let g' : ℝ → ℝ := fun s ↦ b₂ * s - ((s + 1) ^ (γ - 1) - 1)
    have hg'' : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt g' (b₂ - (γ - 1) * (s + 1) ^ (γ - 2)) s :=
      fun s hs ↦ by
        have hlin : HasDerivAt (fun x : ℝ ↦ x + 1) 1 s := (hasDerivAt_id s).add_const 1
        refine ((hasDerivAt_id s).const_mul b₂).sub
          (((Real.hasDerivAt_rpow_const (p := γ - 1) (Or.inl (by linarith [hs.1] :
            (s + 1 : ℝ) ≠ 0))).comp s hlin).sub_const 1) |>.congr_deriv ?_
        simp only [mul_one, show γ - 1 - 1 = γ - 2 by ring]
    have hg'_nn : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ g' s := fun s hs ↦ by
      have hm := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) 1)
        (fun x hx ↦ (hg'' x hx).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hg'' x (interior_subset hx)).differentiableAt.differentiableWithinAt)
        fun x hx ↦ by
          rw [interior_Icc] at hx; rw [(hg'' x (Ioo_subset_Icc_self hx)).deriv, sub_nonneg]
          refine mul_le_mul_of_nonneg_left ?_ hγ1.le
          rcases le_or_gt 2 γ with h2γ | hγ2
          · exact (Real.rpow_le_rpow (by linarith [hx.1]) (by linarith [hx.2]) (by linarith)).trans
              (le_max_right _ _)
          · exact (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hx.1]) (by linarith)).trans
              (le_max_left _ _)
      simpa [g'] using hm (left_mem_Icc.mpr zero_le_one) hs hs.1
    let g : ℝ → ℝ := fun s ↦ (b₂ / 2) * s ^ 2 - (((s + 1) ^ γ - 1) / γ - s)
    have hg' : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' s) s := fun s hs ↦ by
      refine (((hasDerivAt_pow 2 s).const_mul (b₂ / 2)).sub
        (hasDerivAt_orliczUpsilon_of_nonneg hγ hs.1)).congr_deriv ?_
      dsimp only [g']; ring
    have hg_m := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) 1)
      (fun x hx ↦ (hg' x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hg' x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx ↦ by rw [(hg' x (interior_subset hx)).deriv]; exact hg'_nn x (interior_subset hx)
    have h0 := hg_m (left_mem_Icc.mpr zero_le_one) ht ht.1
    simp only [g, zero_add, Real.one_rpow, sub_self, zero_div, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, ← orliczUpsilon_of_nonneg ht.1] at h0
    linarith
  set d₁ : ℝ := min (orliczUpsilon γ 1) ((1 - (2 : ℝ) ^ (1 - γ)) / γ)
  have hd₁_pos : 0 < d₁ := lt_min (orliczUpsilon_pos hγ one_ne_zero)
    (div_pos (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))) hγ0)
  have hlarge_lo : ∀ t : ℝ, 1 ≤ t → d₁ * t ^ γ ≤ orliczUpsilon γ t := fun t ht ↦ by
    let h : ℝ → ℝ := fun s ↦ ((s + 1) ^ γ - 1) / γ - s - d₁ * s ^ γ
    have hh' : ∀ s ∈ Ici (1 : ℝ), HasDerivAt h
        ((s + 1) ^ (γ - 1) - 1 - d₁ * γ * s ^ (γ - 1)) s := fun s hs ↦ by
      have hs0 : 0 < s := zero_lt_one.trans_le hs
      refine ((hasDerivAt_orliczUpsilon_of_nonneg hγ hs0.le).sub
        ((Real.hasDerivAt_rpow_const (p := γ) (Or.inl hs0.ne')).const_mul d₁)).congr_deriv ?_
      ring
    have hm : MonotoneOn h (Ici 1) := monotoneOn_of_deriv_nonneg (convex_Ici 1)
      (fun s hs ↦ (hh' s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hh' s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ by
        rw [interior_Ici, Set.mem_Ioi] at hs; rw [(hh' s hs.le).deriv]
        have hs1 : s ^ (γ - 1) ≤ (s + 1) ^ (γ - 1) :=
          Real.rpow_le_rpow (by linarith) (by linarith) hγ1.le
        have hd₁γ : d₁ * γ ≤ 1 - (2 : ℝ) ^ (1 - γ) :=
          (le_div_iff₀ hγ0).mp (min_le_right _ _)
        have h1d : (2 : ℝ) ^ (1 - γ) ≤ 1 - d₁ * γ := by linarith
        have h2s : (2 : ℝ) ^ (γ - 1) ≤ (s + 1) ^ (γ - 1) :=
          Real.rpow_le_rpow zero_le_two (by linarith) hγ1.le
        have hprod : 1 ≤ (1 - d₁ * γ) * (s + 1) ^ (γ - 1) := by
          have h22 : (2 : ℝ) ^ (1 - γ) * (2 : ℝ) ^ (γ - 1) = 1 := by
            rw [← Real.rpow_add two_pos, show (1 - γ) + (γ - 1) = 0 by ring, Real.rpow_zero]
          calc
            1 = (2 : ℝ) ^ (1 - γ) * (2 : ℝ) ^ (γ - 1) := h22.symm
            _ ≤ (1 - d₁ * γ) * (s + 1) ^ (γ - 1) :=
              mul_le_mul h1d h2s (Real.rpow_nonneg zero_le_two _)
                ((Real.rpow_nonneg zero_le_two _).trans h1d)
        have hcmp : (1 - d₁ * γ) * (s + 1) ^ (γ - 1) - 1 ≤
            (s + 1) ^ (γ - 1) - 1 - d₁ * γ * s ^ (γ - 1) := by
          nlinarith [mul_nonneg (mul_nonneg hd₁_pos.le hγ0.le) (sub_nonneg.mpr hs1)]
        linarith
    have h1 := hm Set.self_mem_Ici ht ht
    have h1_val : 0 ≤ h 1 := by
      simp only [h, ← orliczUpsilon_of_nonneg zero_le_one, Real.one_rpow, mul_one, sub_nonneg]
      exact min_le_left _ _
    dsimp only [h] at h1 h1_val; rw [Real.one_rpow] at h1 h1_val
    rw [orliczUpsilon_of_nonneg (zero_le_one.trans ht)]; linarith
  have hlarge_hi : ∀ t : ℝ, 1 ≤ t → orliczUpsilon γ t ≤ ((2 : ℝ) ^ γ / γ) * t ^ γ := fun t ht ↦ by
    have ht0 : 0 ≤ t := zero_le_one.trans ht
    have h1 : (t + 1) ^ γ ≤ (2 * t) ^ γ := Real.rpow_le_rpow (by linarith) (by linarith) hγ0.le
    rw [Real.mul_rpow zero_le_two ht0] at h1
    rw [orliczUpsilon_of_nonneg ht0]
    have h2 : ((t + 1) ^ γ - 1) / γ ≤ ((2 : ℝ) ^ γ / γ) * t ^ γ := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hγ0]; linarith
    linarith
  refine ⟨min (a₂ / 2) d₁, max (b₂ / 2) ((2 : ℝ) ^ γ / γ), lt_min (half_pos ha₂) hd₁_pos,
    lt_of_lt_of_le (half_pos hb₂) (le_max_left _ _), fun p ↦ ?_⟩
  rw [← orliczUpsilon_abs]
  split_ifs with hp
  · exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans
        (hsmall_lo |p| ⟨abs_nonneg p, hp⟩),
      (hsmall_hi |p| ⟨abs_nonneg p, hp⟩).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))⟩
  · push Not at hp
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg (abs_nonneg p) _)).trans
        (hlarge_lo |p| hp.le),
      (hlarge_hi |p| hp.le).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (abs_nonneg p) _))⟩

/-- `orliczUpsilon γ` satisfies the two-power superlinear growth condition
`ODE.IsTwoPowerGrowth (orliczUpsilon γ) 1 (γ - 1)` for every `γ > 1`. -/
theorem isTwoPowerGrowth_orliczUpsilon {γ : ℝ} (hγ : 1 < γ) :
    ODE.IsTwoPowerGrowth (orliczUpsilon γ) 1 (γ - 1) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, happrox⟩ := orliczUpsilon_approx hγ
  refine ⟨zero_lt_one, sub_pos.mpr hγ, strictMonoOn_orliczUpsilon hγ, fun p hp ↦ ?_,
    c₁, c₂, hc₁, hc₂, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · refine ⟨orliczUpsilon_pos hγ hp.ne', _, hasDerivAt_orliczUpsilon_all γ hγ p, ?_⟩
    rw [realSign_of_pos hp, one_mul, abs_of_pos hp]
    exact sub_pos.mpr (Real.one_lt_rpow (by linarith) (sub_pos.mpr hγ))
  · have h := happrox p; rw [abs_of_nonneg hp.1] at h; simp only [hp.2, ↓reduceIte] at h
    simpa [show (1 + 1 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast] using h
  · have h := happrox p; rw [abs_of_nonneg (zero_le_one.trans hp.le)] at h
    simp only [hp.not_ge, ↓reduceIte] at h
    simpa [show (1 + (γ - 1) : ℝ) = γ by ring] using h

/-- For `γ ≥ 2`, `orliczUpsilon γ p` controls `|p| ^ 2` globally (`lines 1966`). -/
theorem orliczUpsilon_super_rpow_two {γ : ℝ} (hγ : 2 ≤ γ) :
    ∃ c : ℝ, 0 < c ∧ ∀ p : ℝ, c * |p| ^ 2 ≤ orliczUpsilon γ p := by
  obtain ⟨c₁, _, hc₁, _, happrox⟩ := orliczUpsilon_approx (by linarith : 1 < γ)
  refine ⟨c₁, hc₁, fun p ↦ ?_⟩
  have hp := (happrox p).1; split_ifs at hp with hle
  · exact hp
  · push Not at hle
    have hpow : |p| ^ 2 ≤ |p| ^ γ := by
      rw [← Real.rpow_natCast |p| 2]; exact Real.rpow_le_rpow_of_exponent_le hle.le (by norm_cast)
    exact (mul_le_mul_of_nonneg_left hpow hc₁.le).trans hp

/-- On any bounded interval `|p| ≤ B`, `orliczUpsilon γ p ≈ |p| ^ 2` (`γ > 1`). -/
theorem orliczUpsilon_approx_Icc {γ B : ℝ} (hγ : 1 < γ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ p : ℝ, |p| ≤ B →
      c₁ * |p| ^ 2 ≤ orliczUpsilon γ p ∧ orliczUpsilon γ p ≤ c₂ * |p| ^ 2 := by
  obtain ⟨d₁, d₂, hd₁, hd₂, happrox⟩ := orliczUpsilon_approx hγ
  set M := max 1 B; have hM : 1 ≤ M := le_max_left _ _
  set k₁ : ℝ := min 1 (M ^ (γ - 2)); set k₂ : ℝ := max 1 (M ^ (γ - 2))
  have hk₁ : 0 < k₁ := lt_min zero_lt_one (Real.rpow_pos_of_pos (zero_lt_one.trans_le hM) _)
  have hk₂ : 0 < k₂ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨d₁ * k₁, d₂ * k₂, mul_pos hd₁ hk₁, mul_pos hd₂ hk₂, fun p hp ↦ ?_⟩
  have h := happrox p; split_ifs at h with hp1
  · exact ⟨(mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hd₁.le
        (min_le_left _ _)) (sq_nonneg _)).trans h.1,
      h.2.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hd₂.le
        (le_max_left _ _)) (sq_nonneg _))⟩
  · push Not at hp1
    have hpM : |p| ≤ M := hp.trans (le_max_right _ _)
    have hpow_lo : k₁ * |p| ^ 2 ≤ |p| ^ γ := by
      have h1 : k₁ ≤ |p| ^ (γ - 2) := by
        rcases le_or_gt 2 γ with h2γ | hγ2
        · exact (min_le_left _ _).trans (Real.one_le_rpow hp1.le (by linarith))
        · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans hp1)
            hpM (by linarith))
      calc
        k₁ * |p| ^ 2 ≤ |p| ^ (γ - 2) * |p| ^ (2 : ℕ) :=
          mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        _ = |p| ^ γ := by
          rw [← Real.rpow_natCast, ← Real.rpow_add (zero_lt_one.trans hp1)]; ring_nf
    have hpow_hi : |p| ^ γ ≤ k₂ * |p| ^ 2 := by
      have h1 : |p| ^ (γ - 2) ≤ k₂ := by
        rcases le_or_gt 2 γ with h2γ | hγ2
        · exact (Real.rpow_le_rpow (zero_lt_one.trans hp1).le hpM (by linarith)).trans
            (le_max_right _ _)
        · exact (Real.rpow_le_one_of_one_le_of_nonpos hp1.le (by linarith)).trans
            (le_max_left _ _)
      calc
        |p| ^ γ = |p| ^ (γ - 2) * |p| ^ (2 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add (zero_lt_one.trans hp1)]; ring_nf
        _ ≤ k₂ * |p| ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    exact ⟨(calc d₁ * k₁ * |p| ^ 2 = d₁ * (k₁ * |p| ^ 2) := mul_assoc _ _ _
        _ ≤ d₁ * |p| ^ γ := mul_le_mul_of_nonneg_left hpow_lo hd₁.le
        _ ≤ orliczUpsilon γ p := h.1),
      h.2.trans (calc d₂ * |p| ^ γ ≤ d₂ * (k₂ * |p| ^ 2) := mul_le_mul_of_nonneg_left hpow_hi hd₂.le
        _ = d₂ * k₂ * |p| ^ 2 := (mul_assoc _ _ _).symm)⟩

/-- On any bounded interval `[0, B]` (`B > 0`), `nFunctionInv (orliczUpsilon γ) p ≈ p ^ (1 / 2)`
for `γ > 1`. -/
theorem nFunctionInv_orliczUpsilon_approx_Icc {γ B : ℝ} (hγ : 1 < γ) (hB : 0 < B) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ p ∈ Icc (0 : ℝ) B,
      c₁ * p ^ (1 / 2 : ℝ) ≤ nFunctionInv (orliczUpsilon γ) p ∧
      nFunctionInv (orliczUpsilon γ) p ≤ c₂ * p ^ (1 / 2 : ℝ) := by
  have hΦ := isNFunction_orliczUpsilon hγ
  set M := max 1 (nFunctionInv (orliczUpsilon γ) B)
  obtain ⟨d₁, d₂, hd₁, hd₂, happrox⟩ := orliczUpsilon_approx_Icc (B := M) hγ
  refine ⟨d₂ ^ (-1 / 2 : ℝ), d₁ ^ (-1 / 2 : ℝ), Real.rpow_pos_of_pos hd₂ _,
    Real.rpow_pos_of_pos hd₁ _, fun p hp ↦ ?_⟩
  set t := nFunctionInv (orliczUpsilon γ) p
  have ht0 : 0 ≤ t := hΦ.nFunctionInv_nonneg p
  have htM : |t| ≤ M := by
    rw [abs_of_nonneg ht0]
    exact (hΦ.strictMonoOn_nFunctionInv.monotoneOn hp.1 hB.le hp.2).trans (le_max_right _ _)
  obtain ⟨hlo, hhi⟩ := happrox t htM
  rw [hΦ.apply_nFunctionInv hp.1, abs_of_nonneg ht0] at hlo hhi
  have hrt : (t ^ 2) ^ (1 / 2 : ℝ) = t := by
    rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht0]; norm_num
  have hlo' :=
    Real.rpow_le_rpow (mul_nonneg hd₁.le (sq_nonneg t)) hlo (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hhi' := Real.rpow_le_rpow hp.1 hhi (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [Real.mul_rpow hd₁.le (sq_nonneg t), hrt] at hlo'
  rw [Real.mul_rpow hd₂.le (sq_nonneg t), hrt] at hhi'
  have h1 : d₁ ^ (-1 / 2 : ℝ) * d₁ ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hd₁]; norm_num
  have h2 : d₂ ^ (-1 / 2 : ℝ) * d₂ ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hd₂]; norm_num
  exact ⟨(by calc
      d₂ ^ (-1 / 2 : ℝ) * p ^ (1 / 2 : ℝ)
          ≤ d₂ ^ (-1 / 2 : ℝ) * (d₂ ^ (1 / 2 : ℝ) * t) :=
        mul_le_mul_of_nonneg_left hhi' (Real.rpow_nonneg hd₂.le _)
      _ = t := by rw [← mul_assoc, h2, one_mul]),
    (by calc
      t = d₁ ^ (-1 / 2 : ℝ) * (d₁ ^ (1 / 2 : ℝ) * t) := by rw [← mul_assoc, h1, one_mul]
      _ ≤ d₁ ^ (-1 / 2 : ℝ) * p ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hlo' (Real.rpow_nonneg hd₁.le _))⟩

/-- On `[0, B]` (`B > 0`), `(Υ_γ*)^{-1}(p) ≈ p ^ (1 / 2)` for every `γ > 1` (`lines 2021`). -/
theorem nFunctionInv_nComplement_orliczUpsilon_approx_Icc {γ B : ℝ} (hγ : 1 < γ) (hB : 0 < B) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ p ∈ Icc (0 : ℝ) B,
      c₁ * p ^ (1 / 2 : ℝ) ≤ nFunctionInv (MeasureTheory.nComplement (orliczUpsilon γ)) p ∧
      nFunctionInv (MeasureTheory.nComplement (orliczUpsilon γ)) p ≤ c₂ * p ^ (1 / 2 : ℝ) := by
  have hγ' : 1 < γ / (γ - 1) := (one_lt_div (sub_pos.mpr hγ)).mpr (by linarith)
  simpa only [show MeasureTheory.nComplement (orliczUpsilon γ) = orliczUpsilon (γ / (γ - 1)) from
    funext (orliczUpsilon_nComplement hγ)] using nFunctionInv_orliczUpsilon_approx_Icc hγ' hB

end UpsilonProfile

/-! ### 2. The inverted-exponent Orlicz profile `Ξ_γ` and Lemma `\label{lem:supersubmolt}` -/

section XiAndMultiplicativity

/-- The auxiliary profile `\Xi_\gamma(p) := 1 / \Upsilon_\gamma(1 / p)` for `p ≠ 0`, extended by
`0` at `p = 0` (`\eqref{def:X}`). -/
def orliczXi (γ p : ℝ) : ℝ := if p = 0 then 0 else (orliczUpsilon γ p⁻¹)⁻¹

/-- Definitional unfolding of `orliczXi`. -/
theorem orliczXi_def (γ p : ℝ) :
    orliczXi γ p = if p = 0 then 0 else (orliczUpsilon γ p⁻¹)⁻¹ := rfl

@[simp, grind =]
theorem orliczXi_zero (γ : ℝ) : orliczXi γ 0 = 0 := by simp [orliczXi_def]

@[simp, grind =]
theorem orliczXi_neg (γ p : ℝ) : orliczXi γ (-p) = orliczXi γ p := by
  by_cases hp : p = 0
  · simp [hp]
  · simp only [orliczXi_def, neg_eq_zero, hp, ↓reduceIte, inv_neg, orliczUpsilon_neg]

@[simp, grind =]
theorem orliczXi_abs (γ p : ℝ) : orliczXi γ |p| = orliczXi γ p := by
  by_cases hp : p = 0
  · simp [hp]
  · simp only [orliczXi_def, abs_eq_zero, hp, ↓reduceIte]
    rw [← abs_inv, orliczUpsilon_abs]

/-- Nonnegativity of `orliczXi γ p` for `γ > 1`. -/
theorem orliczXi_nonneg {γ : ℝ} (hγ : 1 < γ) (p : ℝ) : 0 ≤ orliczXi γ p := by
  by_cases hp : p = 0
  · simp [hp]
  · simp only [orliczXi_def, hp, ↓reduceIte, inv_nonneg]
    exact orliczUpsilon_nonneg hγ _

/-- Two-sided asymptotic power equivalence `\eqref{def:X}` for `orliczXi γ` (`γ > 1`):
`orliczXi γ p ≈ if |p| ≤ 1 then |p| ^ γ else |p| ^ 2`. -/
theorem orliczXi_approx {γ : ℝ} (hγ : 1 < γ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ p : ℝ,
      c₁ * (if |p| ≤ 1 then |p| ^ γ else |p| ^ 2) ≤ orliczXi γ p ∧
      orliczXi γ p ≤ c₂ * (if |p| ≤ 1 then |p| ^ γ else |p| ^ 2) := by
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  obtain ⟨d₁, d₂, hd₁, hd₂, happrox⟩ := orliczUpsilon_approx hγ
  refine ⟨d₂⁻¹, d₁⁻¹, inv_pos.mpr hd₂, inv_pos.mpr hd₁, fun p ↦ ?_⟩
  by_cases hp : p = 0
  · subst hp
    simp only [orliczXi_zero, abs_zero, zero_le_one, ↓reduceIte, Real.zero_rpow hγ0.ne', mul_zero,
      le_refl, and_self]
  have hp_pos : 0 < |p| := abs_pos.mpr hp
  have hup := happrox p⁻¹
  rw [abs_inv] at hup
  have hinv_pos := orliczUpsilon_pos hγ (inv_ne_zero hp)
  simp only [orliczXi_def, hp, ↓reduceIte]
  rcases le_or_gt |p| 1 with hp1 | hp1
  · have hinv_ge : 1 ≤ |p|⁻¹ := (one_le_inv₀ hp_pos).mpr hp1
    have hlt_eq : |p| = 1 ∨ 1 < |p|⁻¹ := (eq_or_lt_of_le hinv_ge).imp
      (fun h ↦ by simpa [eq_comm] using congrArg Inv.inv h) id
    have hlo' : d₁ * |p|⁻¹ ^ γ ≤ orliczUpsilon γ p⁻¹ := by
      rcases hlt_eq with h1 | hgt
      · have h1' := hup.1
        rw [h1] at h1' ⊢; simpa using h1'
      · have h1' := hup.1
        simp only [hgt.not_ge, ↓reduceIte] at h1'; exact h1'
    have hhi' : orliczUpsilon γ p⁻¹ ≤ d₂ * |p|⁻¹ ^ γ := by
      rcases hlt_eq with h1 | hgt
      · have h2' := hup.2
        rw [h1] at h2' ⊢; simpa using h2'
      · have h2' := hup.2
        simp only [hgt.not_ge, ↓reduceIte] at h2'; exact h2'
    rw [Real.inv_rpow hp_pos.le] at hlo' hhi'
    simp only [hp1, ↓reduceIte]
    have hl := (inv_anti₀ (mul_pos hd₁ (inv_pos.mpr (Real.rpow_pos_of_pos hp_pos γ))) hlo').trans_eq
      (by rw [mul_inv, inv_inv])
    have hu := (inv_anti₀ hinv_pos hhi').trans_eq' (by rw [mul_inv, inv_inv])
    exact ⟨hu, hl⟩
  · have hinv_lt : |p|⁻¹ < 1 := (inv_lt_one_iff₀).mpr (Or.inr hp1)
    simp only [hinv_lt.le, ↓reduceIte] at hup
    rw [inv_pow] at hup
    simp only [hp1.not_ge, ↓reduceIte]
    have hl := (inv_anti₀ (mul_pos hd₁ (inv_pos.mpr (sq_pos_of_pos hp_pos))) hup.1).trans_eq
      (by rw [mul_inv, inv_inv])
    have hu := (inv_anti₀ hinv_pos hup.2).trans_eq' (by rw [mul_inv, inv_inv])
    exact ⟨hu, hl⟩

private def twoRegimeUpsilon (γ a : ℝ) : ℝ := if a ≤ 1 then a ^ 2 else a ^ γ

private lemma twoRegimeUpsilon_super {γ a b : ℝ} (hγ2 : γ ≤ 2)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    twoRegimeUpsilon γ a * twoRegimeUpsilon γ b ≤ twoRegimeUpsilon γ (a * b) := by
  suffices h : ∀ x y : ℝ, 0 ≤ x → x ≤ y →
      twoRegimeUpsilon γ x * twoRegimeUpsilon γ y ≤ twoRegimeUpsilon γ (x * y) by
    rcases le_total a b with hab | hba
    · exact h a b ha hab
    · rw [mul_comm, mul_comm a b]; exact h b a hb hba
  intro x y hx hxy; have hy := hx.trans hxy
  rcases le_or_gt y 1 with hy1 | hy1
  · have hx1 := hxy.trans hy1
    have hxy1 : x * y ≤ 1 := (mul_le_mul_of_nonneg_right hx1 hy).trans_eq (one_mul y) |>.trans hy1
    simp only [twoRegimeUpsilon, hx1, hy1, hxy1, ↓reduceIte]; exact le_of_eq (by ring)
  · rcases le_or_gt x 1 with hx1 | hx1
    · rcases le_or_gt (x * y) 1 with hxy1 | hxy1
      · simp only [twoRegimeUpsilon, hx1, hy1.not_ge, hxy1, ↓reduceIte]
        have h1 : x ^ 2 * y ^ γ = (x * y) ^ 2 * y ^ (γ - 2) := by
          rw [mul_pow, mul_assoc, ← Real.rpow_natCast y 2, ← Real.rpow_add (zero_lt_one.trans hy1)]
          congr 2; ring
        rw [h1]
        exact mul_le_of_le_one_right (sq_nonneg _)
          (Real.rpow_le_one_of_one_le_of_nonpos hy1.le (by linarith))
      · simp only [twoRegimeUpsilon, hx1, hy1.not_ge, hxy1.not_ge, ↓reduceIte]
        have hx0 : 0 < x := by
          by_contra h0; push Not at h0; have : x = 0 := le_antisymm h0 hx; simp [this] at hxy1
          linarith
        have h1 : x ^ 2 * y ^ γ = (x * y) ^ γ * x ^ (2 - γ) := by
          rw [Real.mul_rpow hx0.le hy, mul_right_comm, ← Real.rpow_add hx0,
            ← Real.rpow_natCast x 2]; congr 2; ring
        rw [h1]
        exact mul_le_of_le_one_right (Real.rpow_nonneg (mul_nonneg hx hy) _)
          (Real.rpow_le_one hx hx1 (by linarith))
    · have hxy1 : 1 < x * y := one_lt_mul_of_le_of_lt hx1.le hy1
      simp only [twoRegimeUpsilon, hx1.not_ge, hy1.not_ge, hxy1.not_ge, ↓reduceIte]
      rw [Real.mul_rpow hx hy]

private lemma twoRegimeUpsilon_sub {γ a b : ℝ} (hγ2 : 2 ≤ γ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    twoRegimeUpsilon γ (a * b) ≤ twoRegimeUpsilon γ a * twoRegimeUpsilon γ b := by
  suffices h : ∀ x y : ℝ, 0 ≤ x → x ≤ y →
      twoRegimeUpsilon γ (x * y) ≤ twoRegimeUpsilon γ x * twoRegimeUpsilon γ y by
    rcases le_total a b with hab | hba
    · exact h a b ha hab
    · rw [mul_comm, mul_comm (twoRegimeUpsilon γ a)]; exact h b a hb hba
  intro x y hx hxy; have hy := hx.trans hxy
  rcases le_or_gt y 1 with hy1 | hy1
  · have hx1 := hxy.trans hy1
    have hxy1 : x * y ≤ 1 := (mul_le_mul_of_nonneg_right hx1 hy).trans_eq (one_mul y) |>.trans hy1
    simp only [twoRegimeUpsilon, hx1, hy1, hxy1, ↓reduceIte]; exact le_of_eq (by ring)
  · rcases le_or_gt x 1 with hx1 | hx1
    · rcases le_or_gt (x * y) 1 with hxy1 | hxy1
      · simp only [twoRegimeUpsilon, hx1, hy1.not_ge, hxy1, ↓reduceIte]
        have h1 : (x * y) ^ 2 = x ^ 2 * y ^ 2 := by ring
        rw [h1]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        rw [← Real.rpow_natCast y 2]
        exact Real.rpow_le_rpow_of_exponent_le hy1.le (by exact_mod_cast hγ2)
      · simp only [twoRegimeUpsilon, hx1, hy1.not_ge, hxy1.not_ge, ↓reduceIte]
        have hx0 : 0 < x := by
          by_contra h0; push Not at h0; have : x = 0 := le_antisymm h0 hx; simp [this] at hxy1
          linarith
        rw [Real.mul_rpow hx0.le hy]
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hy _)
        rw [← Real.rpow_natCast x 2]
        exact Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (by exact_mod_cast hγ2)
    · have hxy1 : 1 < x * y := one_lt_mul_of_le_of_lt hx1.le hy1
      simp only [twoRegimeUpsilon, hx1.not_ge, hy1.not_ge, hxy1.not_ge, ↓reduceIte]
      rw [Real.mul_rpow hx hy]

/-- **Supermultiplicativity of `orliczUpsilon`** (`1 < γ ≤ 2`):
`Υ(p) Υ(q) ≲ Υ(p q)` for all `p, q : ℝ`. -/
theorem orliczUpsilon_supermultiplicative {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ ≤ 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ p q : ℝ,
      c * (orliczUpsilon γ p * orliczUpsilon γ q) ≤ orliczUpsilon γ (p * q) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, happrox⟩ := orliczUpsilon_approx hγ1
  refine ⟨c₁ / c₂ ^ 2, div_pos hc₁ (sq_pos_of_pos hc₂), fun p q ↦ ?_⟩
  have hp := (happrox p).2; have hq := (happrox q).2; have hpq := (happrox (p * q)).1
  have hsup := twoRegimeUpsilon_super hγ2 (abs_nonneg p) (abs_nonneg q)
  rw [← abs_mul] at hsup
  change orliczUpsilon γ p ≤ c₂ * twoRegimeUpsilon γ |p| at hp
  change orliczUpsilon γ q ≤ c₂ * twoRegimeUpsilon γ |q| at hq
  change c₁ * twoRegimeUpsilon γ |p * q| ≤ orliczUpsilon γ (p * q) at hpq
  have h1 : orliczUpsilon γ p * orliczUpsilon γ q ≤
      c₂ ^ 2 * (twoRegimeUpsilon γ |p| * twoRegimeUpsilon γ |q|) := by
    have hmul := mul_le_mul hp hq (orliczUpsilon_nonneg hγ1 q) (mul_nonneg hc₂.le
      (by dsimp [twoRegimeUpsilon]; split_ifs <;> positivity))
    linarith [show (c₂ * twoRegimeUpsilon γ |p|) * (c₂ * twoRegimeUpsilon γ |q|) =
      c₂ ^ 2 * (twoRegimeUpsilon γ |p| * twoRegimeUpsilon γ |q|) by ring]
  calc
    c₁ / c₂ ^ 2 * (orliczUpsilon γ p * orliczUpsilon γ q)
        ≤ c₁ / c₂ ^ 2 * (c₂ ^ 2 * (twoRegimeUpsilon γ |p| * twoRegimeUpsilon γ |q|)) :=
      mul_le_mul_of_nonneg_left h1 (div_pos hc₁ (sq_pos_of_pos hc₂)).le
    _ = c₁ * (twoRegimeUpsilon γ |p| * twoRegimeUpsilon γ |q|) := by
      field_simp [hc₂.ne']
    _ ≤ c₁ * twoRegimeUpsilon γ |p * q| := mul_le_mul_of_nonneg_left hsup hc₁.le
    _ ≤ orliczUpsilon γ (p * q) := hpq

/-- **Mixed submultiplicativity of `orliczUpsilon` and `orliczXi`** (`1 < γ ≤ 2`):
`Υ(p q) ≲ Υ(p) Ξ(q)` for all `p, q : ℝ`. -/
theorem orliczUpsilon_mixed_submultiplicative {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ ≤ 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ p q : ℝ,
      orliczUpsilon γ (p * q) ≤ c * (orliczUpsilon γ p * orliczXi γ q) := by
  obtain ⟨c₀, hc₀, hsup⟩ := orliczUpsilon_supermultiplicative hγ1 hγ2
  refine ⟨c₀⁻¹, inv_pos.mpr hc₀, fun p q ↦ ?_⟩
  by_cases hq : q = 0
  · simp [hq]
  have h1 := hsup (p * q) q⁻¹
  rw [mul_assoc, mul_inv_cancel₀ hq, mul_one] at h1
  have hup_pos := orliczUpsilon_pos hγ1 (inv_ne_zero hq)
  have h2 := mul_le_mul_of_nonneg_right h1 (inv_pos.mpr hup_pos).le
  simp only [orliczXi_def, hq, ↓reduceIte]
  calc
    orliczUpsilon γ (p * q)
        = c₀⁻¹ * (c₀ * (orliczUpsilon γ (p * q) * orliczUpsilon γ q⁻¹) *
            (orliczUpsilon γ q⁻¹)⁻¹) := by
          field_simp [hc₀.ne', hup_pos.ne']
    _ ≤ c₀⁻¹ * (orliczUpsilon γ p * (orliczUpsilon γ q⁻¹)⁻¹) :=
        mul_le_mul_of_nonneg_left h2 (inv_pos.mpr hc₀).le

/-- **Submultiplicativity of `orliczXi`** (`1 < γ ≤ 2`):
`Ξ(p q) ≲ Ξ(p) Ξ(q)` for all `p, q : ℝ`. -/
theorem orliczXi_submultiplicative {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ ≤ 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ p q : ℝ, orliczXi γ (p * q) ≤ c * (orliczXi γ p * orliczXi γ q) := by
  obtain ⟨c₀, hc₀, hsup⟩ := orliczUpsilon_supermultiplicative hγ1 hγ2
  refine ⟨c₀⁻¹, inv_pos.mpr hc₀, fun p q ↦ ?_⟩
  by_cases hp : p = 0
  · simp [hp]
  by_cases hq : q = 0
  · simp [hq]
  have hpq : p * q ≠ 0 := mul_ne_zero hp hq
  have h1 := hsup p⁻¹ q⁻¹
  rw [← mul_inv p q] at h1
  have hprod_pos : 0 < c₀ * (orliczUpsilon γ p⁻¹ * orliczUpsilon γ q⁻¹) :=
    mul_pos hc₀ (mul_pos (orliczUpsilon_pos hγ1 (inv_ne_zero hp))
      (orliczUpsilon_pos hγ1 (inv_ne_zero hq)))
  have hinv := inv_anti₀ hprod_pos h1
  simp only [orliczXi_def, hp, hq, hpq, ↓reduceIte]
  rw [mul_inv c₀, mul_inv (orliczUpsilon γ p⁻¹)] at hinv
  exact hinv

/-- **Submultiplicativity of `orliczUpsilon`** (`γ ≥ 2`):
`Υ(p q) ≲ Υ(p) Υ(q)` for all `p, q : ℝ`. -/
theorem orliczUpsilon_submultiplicative {γ : ℝ} (hγ : 2 ≤ γ) :
    ∃ c : ℝ, 0 < c ∧ ∀ p q : ℝ,
      orliczUpsilon γ (p * q) ≤ c * (orliczUpsilon γ p * orliczUpsilon γ q) := by
  have hγ1 : 1 < γ := by linarith
  obtain ⟨c₁, c₂, hc₁, hc₂, happrox⟩ := orliczUpsilon_approx hγ1
  refine ⟨c₂ / c₁ ^ 2, div_pos hc₂ (sq_pos_of_pos hc₁), fun p q ↦ ?_⟩
  have hp := (happrox p).1; have hq := (happrox q).1; have hpq := (happrox (p * q)).2
  have hsub := twoRegimeUpsilon_sub hγ (abs_nonneg p) (abs_nonneg q)
  rw [← abs_mul] at hsub
  change c₁ * twoRegimeUpsilon γ |p| ≤ orliczUpsilon γ p at hp
  change c₁ * twoRegimeUpsilon γ |q| ≤ orliczUpsilon γ q at hq
  change orliczUpsilon γ (p * q) ≤ c₂ * twoRegimeUpsilon γ |p * q| at hpq
  have h1 : c₁ ^ 2 * (twoRegimeUpsilon γ |p| * twoRegimeUpsilon γ |q|) ≤
      orliczUpsilon γ p * orliczUpsilon γ q := by
    have hmul := mul_le_mul hp hq (mul_nonneg hc₁.le
      (by dsimp [twoRegimeUpsilon]; split_ifs <;> positivity)) (orliczUpsilon_nonneg hγ1 p)
    linarith [show (c₁ * twoRegimeUpsilon γ |p|) * (c₁ * twoRegimeUpsilon γ |q|) =
      c₁ ^ 2 * (twoRegimeUpsilon γ |p| * twoRegimeUpsilon γ |q|) by ring]
  calc
    orliczUpsilon γ (p * q)
        ≤ c₂ * twoRegimeUpsilon γ |p * q| := hpq
    _ ≤ c₂ * (twoRegimeUpsilon γ |p| * twoRegimeUpsilon γ |q|) :=
        mul_le_mul_of_nonneg_left hsub hc₂.le
    _ = c₂ / c₁ ^ 2 * (c₁ ^ 2 * (twoRegimeUpsilon γ |p| * twoRegimeUpsilon γ |q|)) := by
        field_simp [hc₁.ne']
    _ ≤ c₂ / c₁ ^ 2 * (orliczUpsilon γ p * orliczUpsilon γ q) :=
        mul_le_mul_of_nonneg_left h1 (div_pos hc₂ (sq_pos_of_pos hc₁)).le

/-- **Mixed supermultiplicativity of `orliczUpsilon` and `orliczXi`** (`γ ≥ 2`):
`Υ(p) Ξ(q) ≲ Υ(p q)` for all `p, q : ℝ`. -/
theorem orliczUpsilon_mixed_supermultiplicative {γ : ℝ} (hγ : 2 ≤ γ) :
    ∃ c : ℝ, 0 < c ∧ ∀ p q : ℝ,
      c * (orliczUpsilon γ p * orliczXi γ q) ≤ orliczUpsilon γ (p * q) := by
  have hγ1 : 1 < γ := by linarith
  obtain ⟨c₀, hc₀, hsub⟩ := orliczUpsilon_submultiplicative hγ
  refine ⟨c₀⁻¹, inv_pos.mpr hc₀, fun p q ↦ ?_⟩
  by_cases hq : q = 0
  · simp [hq]
  have h1 := hsub (p * q) q⁻¹
  rw [mul_assoc, mul_inv_cancel₀ hq, mul_one] at h1
  have hup_pos := orliczUpsilon_pos hγ1 (inv_ne_zero hq)
  simp only [orliczXi_def, hq, ↓reduceIte]
  calc
    c₀⁻¹ * (orliczUpsilon γ p * (orliczUpsilon γ q⁻¹)⁻¹)
        ≤ c₀⁻¹ * (c₀ * (orliczUpsilon γ (p * q) * orliczUpsilon γ q⁻¹) *
            (orliczUpsilon γ q⁻¹)⁻¹) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h1 (inv_pos.mpr hup_pos).le)
            (inv_pos.mpr hc₀).le
    _ = orliczUpsilon γ (p * q) := by field_simp [hc₀.ne', hup_pos.ne']

/-- **Supermultiplicativity of `orliczXi`** (`γ ≥ 2`):
`Ξ(p) Ξ(q) ≲ Ξ(p q)` for all `p, q : ℝ`. -/
theorem orliczXi_supermultiplicative {γ : ℝ} (hγ : 2 ≤ γ) :
    ∃ c : ℝ, 0 < c ∧ ∀ p q : ℝ, c * (orliczXi γ p * orliczXi γ q) ≤ orliczXi γ (p * q) := by
  have hγ1 : 1 < γ := by linarith
  obtain ⟨c₀, hc₀, hsub⟩ := orliczUpsilon_submultiplicative hγ
  refine ⟨c₀⁻¹, inv_pos.mpr hc₀, fun p q ↦ ?_⟩
  by_cases hp : p = 0
  · simp [hp]
  by_cases hq : q = 0
  · simp [hq]
  have hpq : p * q ≠ 0 := mul_ne_zero hp hq
  have h1 := hsub p⁻¹ q⁻¹
  rw [← mul_inv p q] at h1
  have hinv := inv_anti₀ (orliczUpsilon_pos hγ1 (inv_ne_zero hpq)) h1
  simp only [orliczXi_def, hp, hq, hpq, ↓reduceIte]
  rw [mul_inv c₀, mul_inv (orliczUpsilon γ p⁻¹)] at hinv
  exact hinv

end XiAndMultiplicativity

/-! ### 3. Scaled Luxemburg norm bound and pressure remainder `R` -/

section LuxemburgEstimateAndPressure

/-- Pointwise rescaling lemma behind the scaled Luxemburg norm bound: for any `γ > 1` and
`κ₀ > 0`, there exists `c_{γ, κ₀} > 0` such that `Υ(p / c) ≤ κ₀⁻¹ Υ(p)` for all `p : ℝ`. -/
private theorem exists_orliczUpsilon_div_le_inv_mul {γ κ₀ : ℝ} (hγ : 1 < γ) (hκ₀ : 0 < κ₀) :
    ∃ c > 0, ∀ p : ℝ, orliczUpsilon γ (p / c) ≤ κ₀⁻¹ * orliczUpsilon γ p := by
  by_cases hγ2 : γ ≤ 2
  · obtain ⟨dγ, hdγ, hmix⟩ := orliczUpsilon_mixed_submultiplicative hγ hγ2
    obtain ⟨_, e₂, _, he₂, hx⟩ := orliczXi_approx hγ
    set t := min 1 ((dγ * κ₀ * e₂) ^ (-1 / γ))
    have hγ0 : 0 < γ := zero_lt_one.trans hγ
    have ht_pos : 0 < t := lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _)
    have ht1 : t ≤ 1 := min_le_left _ _
    have hxt := (hx t).2
    rw [abs_of_pos ht_pos] at hxt
    simp only [ht1, ↓reduceIte] at hxt
    have hpow_le : t ^ γ ≤ (dγ * κ₀ * e₂)⁻¹ := by
      calc
        t ^ γ ≤ ((dγ * κ₀ * e₂) ^ (-1 / γ)) ^ γ :=
          Real.rpow_le_rpow ht_pos.le (min_le_right _ _) hγ0.le
        _ = (dγ * κ₀ * e₂) ^ (-1 : ℝ) := by
          rw [← Real.rpow_mul (by positivity), show (-1 / γ) * γ = -1 by field_simp [hγ0.ne']]
        _ = (dγ * κ₀ * e₂)⁻¹ := Real.rpow_neg_one _
    have hd_le : dγ * orliczXi γ t ≤ κ₀⁻¹ := by
      have h1 : dγ * (e₂ * t ^ γ) ≤ κ₀⁻¹ := by
        calc
          dγ * (e₂ * t ^ γ) ≤ dγ * (e₂ * (dγ * κ₀ * e₂)⁻¹) := by gcongr
          _ = κ₀⁻¹ := by field_simp [hdγ.ne', hκ₀.ne', he₂.ne']
      exact (mul_le_mul_of_nonneg_left hxt hdγ.le).trans h1
    refine ⟨t⁻¹, inv_pos.mpr ht_pos, fun p ↦ ?_⟩
    rw [div_inv_eq_mul]
    exact (hmix p t).trans (by
      calc dγ * (orliczUpsilon γ p * orliczXi γ t)
          = (dγ * orliczXi γ t) * orliczUpsilon γ p := by ring
        _ ≤ κ₀⁻¹ * orliczUpsilon γ p :=
          mul_le_mul_of_nonneg_right hd_le (orliczUpsilon_nonneg hγ p))
  · push Not at hγ2
    obtain ⟨dγ, hdγ, hsub⟩ := orliczUpsilon_submultiplicative hγ2.le
    obtain ⟨_, c₂, _, hc₂, hy⟩ := orliczUpsilon_approx hγ
    set t := min 1 ((dγ * κ₀ * c₂) ^ (-1 / 2 : ℝ))
    have ht_pos : 0 < t := lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _)
    have ht1 : t ≤ 1 := min_le_left _ _
    have hyt := (hy t).2
    rw [abs_of_pos ht_pos] at hyt
    simp only [ht1, ↓reduceIte] at hyt
    have hpow_le : t ^ 2 ≤ (dγ * κ₀ * c₂)⁻¹ := by
      rw [← Real.rpow_natCast t 2]
      calc
        t ^ (2 : ℝ) ≤ ((dγ * κ₀ * c₂) ^ (-1 / 2 : ℝ)) ^ (2 : ℝ) :=
          Real.rpow_le_rpow ht_pos.le (min_le_right _ _) zero_le_two
        _ = (dγ * κ₀ * c₂) ^ (-1 : ℝ) := by
          rw [← Real.rpow_mul (by positivity)]; norm_num
        _ = (dγ * κ₀ * c₂)⁻¹ := Real.rpow_neg_one _
    have hd_le : dγ * orliczUpsilon γ t ≤ κ₀⁻¹ := by
      have h1 : dγ * (c₂ * t ^ 2) ≤ κ₀⁻¹ := by
        calc
          dγ * (c₂ * t ^ 2) ≤ dγ * (c₂ * (dγ * κ₀ * c₂)⁻¹) := by gcongr
          _ = κ₀⁻¹ := by field_simp [hdγ.ne', hκ₀.ne', hc₂.ne']
      exact (mul_le_mul_of_nonneg_left hyt hdγ.le).trans h1
    refine ⟨t⁻¹, inv_pos.mpr ht_pos, fun p ↦ ?_⟩
    rw [div_inv_eq_mul]
    exact (hsub p t).trans (by
      calc dγ * (orliczUpsilon γ p * orliczUpsilon γ t)
          = (dγ * orliczUpsilon γ t) * orliczUpsilon γ p := by ring
        _ ≤ κ₀⁻¹ * orliczUpsilon γ p :=
          mul_le_mul_of_nonneg_right hd_le (orliczUpsilon_nonneg hγ p))

/-- **Scaled Luxemburg norm bound** (without needing a prior `MemOrlicz` assumption):
if `u : α → E` is `μ`-a.e. strongly measurable and `∫ x, Υ_γ(‖u x‖ / k) ∂μ ≤ κ₀`
for `γ > 1`, `k > 0`, `κ₀ > 0`, then `u ∈ L^{Υ_γ}(μ)` and `‖u‖_{L^{Υ_γ}} ≤ c_{γ, κ₀} * k`. -/
theorem memOrlicz_and_luxemburgNorm_le_of_integral_orliczUpsilon_le {α E : Type*}
    [MeasurableSpace α] [SeminormedAddCommGroup E] {μ : Measure α} {γ k κ₀ : ℝ}
    (hγ : 1 < γ) (hk : 0 < k) (hκ₀ : 0 < κ₀) {u : α → E}
    (hu : AEStronglyMeasurable u μ)
    (hint : Integrable (fun x ↦ orliczUpsilon γ (‖u x‖ / k)) μ)
    (hmod : ∫ x, orliczUpsilon γ (‖u x‖ / k) ∂μ ≤ κ₀) :
    ∃ c > 0, (∀ (v : α → E) (kv : ℝ), 0 < kv → AEStronglyMeasurable v μ →
      Integrable (fun x ↦ orliczUpsilon γ (‖v x‖ / kv)) μ →
      ∫ x, orliczUpsilon γ (‖v x‖ / kv) ∂μ ≤ κ₀ →
      MemOrlicz (toYoungFunction (orliczUpsilon γ)) v μ ∧
      luxemburgNorm (orliczUpsilon γ) v μ ≤ c * kv) ∧
    MemOrlicz (toYoungFunction (orliczUpsilon γ)) u μ ∧
    luxemburgNorm (orliczUpsilon γ) u μ ≤ c * k := by
  have hΦ := isNFunction_orliczUpsilon hγ
  obtain ⟨c, hc, hscale⟩ := exists_orliczUpsilon_div_le_inv_mul hγ hκ₀
  have hmain : ∀ (v : α → E) (kv : ℝ), 0 < kv → AEStronglyMeasurable v μ →
      Integrable (fun x ↦ orliczUpsilon γ (‖v x‖ / kv)) μ →
      ∫ x, orliczUpsilon γ (‖v x‖ / kv) ∂μ ≤ κ₀ →
      MemOrlicz (toYoungFunction (orliczUpsilon γ)) v μ ∧
      luxemburgNorm (orliczUpsilon γ) v μ ≤ c * kv := by
    intro v kv hkv hv hv_int hv_mod
    have hv_sm : AEStronglyMeasurable (fun x ↦ orliczUpsilon γ (‖v x‖ / (c * kv))) μ :=
      (hΦ.continuous.comp (continuous_id.div_const (c * kv))).comp_aestronglyMeasurable hv.norm
    have hpt : ∀ x, orliczUpsilon γ (‖v x‖ / (c * kv)) ≤
        κ₀⁻¹ * orliczUpsilon γ (‖v x‖ / kv) := fun x ↦ by
      rw [show ‖v x‖ / (c * kv) = ‖v x‖ / kv / c by ring]; exact hscale (‖v x‖ / kv)
    have hint_c : Integrable (fun x ↦ orliczUpsilon γ (‖v x‖ / (c * kv))) μ :=
      Integrable.mono' (hv_int.const_mul κ₀⁻¹) hv_sm (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (orliczUpsilon_nonneg hγ _)]; exact hpt x)
    have hint_le : ∫ x, orliczUpsilon γ (‖v x‖ / (c * kv)) ∂μ ≤ 1 := by
      calc
        ∫ x, orliczUpsilon γ (‖v x‖ / (c * kv)) ∂μ
            ≤ ∫ x, κ₀⁻¹ * orliczUpsilon γ (‖v x‖ / kv) ∂μ :=
          integral_mono hint_c (hv_int.const_mul κ₀⁻¹) hpt
        _ = κ₀⁻¹ * ∫ x, orliczUpsilon γ (‖v x‖ / kv) ∂μ := integral_const_mul _ _
        _ ≤ κ₀⁻¹ * κ₀ := mul_le_mul_of_nonneg_left hv_mod (inv_pos.mpr hκ₀).le
        _ = 1 := inv_mul_cancel₀ hκ₀.ne'
    let cnn : ℝ≥0 := ⟨c * kv, (mul_pos hc hkv).le⟩
    have hcnn_pos : (0 : ℝ≥0) < cnn := NNReal.coe_lt_coe.mp (mul_pos hc hkv)
    have he_le : eLuxemburgNorm (toYoungFunction (orliczUpsilon γ)) v μ ≤ cnn := by
      rw [eLuxemburgNorm_le_coe_iff hΦ.isYoungFunction hv hcnn_pos]
      have hcongr : (fun x ↦ toYoungFunction (orliczUpsilon γ) (‖v x‖₊ / cnn)) =
          fun x ↦ ENNReal.ofReal (orliczUpsilon γ (‖v x‖ / (c * kv))) := by
        ext x; rw [toYoungFunction_apply, NNReal.coe_div, coe_nnNorm]; rfl
      rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint_c
        (Eventually.of_forall fun _ ↦ orliczUpsilon_nonneg hγ _)]
      exact (ENNReal.ofReal_le_ofReal hint_le).trans_eq ENNReal.ofReal_one
    refine ⟨memOrlicz_iff.mpr ⟨hv, he_le.trans_lt ENNReal.coe_lt_top⟩, ?_⟩
    rw [luxemburgNorm_def]
    exact (ENNReal.toReal_mono ENNReal.coe_ne_top he_le).trans_eq (ENNReal.coe_toReal cnn)
  exact ⟨c, hc, hmain, hmain u k hk hu hint hmod⟩

/-- Uniform constant version of the scaled Luxemburg norm bound:
for fixed `γ > 1` and `κ₀ > 0`, there exists `c > 0` depending only on `γ` and `κ₀` such that
for any measure space `(α, μ)`, any `k > 0`, and any `u ∈ L^{Υ_γ}(μ)` with
`∫ x, Υ_γ(‖u x‖ / k) ∂μ ≤ κ₀`, one has `luxemburgNorm (orliczUpsilon γ) u μ ≤ c * k`. -/
theorem luxemburgNorm_le_of_integral_orliczUpsilon_le {γ κ₀ : ℝ} (hγ : 1 < γ) (hκ₀ : 0 < κ₀) :
    ∃ c > 0, ∀ {α E : Type*} [MeasurableSpace α] [SeminormedAddCommGroup E] (μ : Measure α)
      (k : ℝ), 0 < k → ∀ (u : α → E),
      MemOrlicz (toYoungFunction (orliczUpsilon γ)) u μ →
      Integrable (fun x ↦ orliczUpsilon γ (‖u x‖ / k)) μ →
      ∫ x, orliczUpsilon γ (‖u x‖ / k) ∂μ ≤ κ₀ →
      luxemburgNorm (orliczUpsilon γ) u μ ≤ c * k := by
  have hΦ := isNFunction_orliczUpsilon hγ
  obtain ⟨c, hc, hscale⟩ := exists_orliczUpsilon_div_le_inv_mul hγ hκ₀
  refine ⟨c, hc, fun μ k hk u hu hint hmod ↦ ?_⟩
  have hv_sm : AEStronglyMeasurable (fun x ↦ orliczUpsilon γ (‖u x‖ / (c * k))) μ :=
    (hΦ.continuous.comp (continuous_id.div_const (c * k))).comp_aestronglyMeasurable
      hu.aestronglyMeasurable.norm
  have hpt : ∀ x, orliczUpsilon γ (‖u x‖ / (c * k)) ≤ κ₀⁻¹ * orliczUpsilon γ (‖u x‖ / k) :=
    fun x ↦ by rw [show ‖u x‖ / (c * k) = ‖u x‖ / k / c by ring]; exact hscale (‖u x‖ / k)
  have hint_c : Integrable (fun x ↦ orliczUpsilon γ (‖u x‖ / (c * k))) μ :=
    Integrable.mono' (hint.const_mul κ₀⁻¹) hv_sm (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (orliczUpsilon_nonneg hγ _)]; exact hpt x)
  have hint_le : ∫ x, orliczUpsilon γ (‖u x‖ / (c * k)) ∂μ ≤ 1 := by
    calc
      ∫ x, orliczUpsilon γ (‖u x‖ / (c * k)) ∂μ
          ≤ ∫ x, κ₀⁻¹ * orliczUpsilon γ (‖u x‖ / k) ∂μ :=
        integral_mono hint_c (hint.const_mul κ₀⁻¹) hpt
      _ = κ₀⁻¹ * ∫ x, orliczUpsilon γ (‖u x‖ / k) ∂μ := integral_const_mul _ _
      _ ≤ κ₀⁻¹ * κ₀ := mul_le_mul_of_nonneg_left hmod (inv_pos.mpr hκ₀).le
      _ = 1 := inv_mul_cancel₀ hκ₀.ne'
  let cnn : ℝ≥0 := ⟨c * k, (mul_pos hc hk).le⟩
  have hcnn_pos : (0 : ℝ≥0) < cnn := NNReal.coe_lt_coe.mp (mul_pos hc hk)
  have he_le : eLuxemburgNorm (toYoungFunction (orliczUpsilon γ)) u μ ≤ cnn := by
    rw [eLuxemburgNorm_le_coe_iff hΦ.isYoungFunction hu.aestronglyMeasurable hcnn_pos]
    have hcongr : (fun x ↦ toYoungFunction (orliczUpsilon γ) (‖u x‖₊ / cnn)) =
        fun x ↦ ENNReal.ofReal (orliczUpsilon γ (‖u x‖ / (c * k))) := by
      ext x; rw [toYoungFunction_apply, NNReal.coe_div, coe_nnNorm]; rfl
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint_c
      (Eventually.of_forall fun _ ↦ orliczUpsilon_nonneg hγ _)]
    exact (ENNReal.ofReal_le_ofReal hint_le).trans_eq ENNReal.ofReal_one
  rw [luxemburgNorm_def]
  exact (ENNReal.toReal_mono ENNReal.coe_ne_top he_le).trans_eq (ENNReal.coe_toReal cnn)

/-- Pressure remainder nonlinearity `R(p) := \frac{(p + 1)^\gamma - 1}{\gamma} - p`,
defined on `[-1, ∞)`. -/
def eulerPressureRem (γ p : ℝ) : ℝ := ((p + 1) ^ γ - 1) / γ - p

/-- Definitional unfolding of `eulerPressureRem`. -/
theorem eulerPressureRem_def (γ p : ℝ) : eulerPressureRem γ p = ((p + 1) ^ γ - 1) / γ - p := rfl

@[simp, grind =]
theorem eulerPressureRem_zero (γ : ℝ) : eulerPressureRem γ 0 = 0 := by
  simp [eulerPressureRem_def]

/-- For `p ≥ 0`, `eulerPressureRem γ p` agrees identically with `orliczUpsilon γ p`. -/
theorem eulerPressureRem_eq_orliczUpsilon {γ p : ℝ} (hp : 0 ≤ p) :
    eulerPressureRem γ p = orliczUpsilon γ p := by
  rw [eulerPressureRem_def, orliczUpsilon_of_nonneg hp]

private theorem hasDerivAt_eulerPressureRem {γ p : ℝ} (hγ : 1 < γ) (hp : -1 < p) :
    HasDerivAt (eulerPressureRem γ) ((p + 1) ^ (γ - 1) - 1) p := by
  have h1p : 0 < p + 1 := by linarith
  have hlin : HasDerivAt (fun t : ℝ ↦ t + 1) 1 p := (hasDerivAt_id p).add_const 1
  have hγ0 : γ ≠ 0 := (zero_lt_one.trans hγ).ne'
  refine ((((Real.hasDerivAt_rpow_const (p := γ) (Or.inl h1p.ne')).comp p hlin).sub_const 1
        |>.div_const γ).sub (hasDerivAt_id p)).congr_deriv ?_
  field_simp [hγ0]

private lemma antitoneOn_eulerPressureRem_Icc {γ : ℝ} (hγ : 1 < γ) :
    AntitoneOn (eulerPressureRem γ) (Icc (-1) 0) := by
  have hcont : ContinuousOn (eulerPressureRem γ) (Icc (-1) 0) :=
    (((continuous_id.add continuous_const).rpow_const fun x ↦ by
      rcases eq_or_ne (x + 1) 0 with h0 | hne
      · right; linarith
      · left; exact hne).sub continuous_const |>.div_const γ).sub continuous_id
      |>.continuousOn
  refine antitoneOn_of_deriv_nonpos (convex_Icc (-1) 0) hcont
    (fun x hx ↦ by
      rw [interior_Icc] at hx
      exact (hasDerivAt_eulerPressureRem hγ hx.1).differentiableAt.differentiableWithinAt)
    fun x hx ↦ by
      rw [interior_Icc] at hx; rw [(hasDerivAt_eulerPressureRem hγ hx.1).deriv, sub_nonpos]
      exact Real.rpow_le_one (by linarith [hx.1]) (by linarith [hx.2]) (by linarith)

/-- Nonnegativity of `eulerPressureRem γ p` for all `γ > 1` and `p ≥ -1`. -/
theorem eulerPressureRem_nonneg {γ p : ℝ} (hγ : 1 < γ) (hp : -1 ≤ p) :
    0 ≤ eulerPressureRem γ p := by
  rcases le_or_gt 0 p with hp0 | hp0
  · rw [eulerPressureRem_eq_orliczUpsilon hp0]; exact orliczUpsilon_nonneg hγ p
  · simpa [eulerPressureRem_zero] using
      antitoneOn_eulerPressureRem_Icc hγ ⟨hp, hp0.le⟩ ⟨by norm_num, le_rfl⟩ hp0.le

/-- Two-sided comparability `eulerPressureRem γ (ρ - 1) ≈ orliczUpsilon γ (ρ - 1)` for all `ρ ≥ 0`
(`lines 1953–1957`). -/
theorem eulerPressureRem_approx_orliczUpsilon {γ : ℝ} (hγ : 1 < γ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ ρ : ℝ, 0 ≤ ρ →
      c₁ * orliczUpsilon γ (ρ - 1) ≤ eulerPressureRem γ (ρ - 1) ∧
      eulerPressureRem γ (ρ - 1) ≤ c₂ * orliczUpsilon γ (ρ - 1) := by
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  obtain ⟨u₁, u₂, hu₁, hu₂, hup_bd⟩ := orliczUpsilon_approx_Icc (B := 1) hγ
  set a₂ : ℝ := (γ - 1) * min 1 ((2 : ℝ) ^ (2 - γ))
  set b₂ : ℝ := (γ - 1) * max 1 ((2 : ℝ) ^ (2 - γ))
  have ha₂ : 0 < a₂ := mul_pos hγ1 (lt_min zero_lt_one (Real.rpow_pos_of_pos two_pos _))
  have hb₂ : 0 < b₂ := mul_pos hγ1 (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hhalf_lo : ∀ p ∈ Icc (-1 / 2 : ℝ) 0, (a₂ / 2) * p ^ 2 ≤ eulerPressureRem γ p := by
    intro p hp
    let g' : ℝ → ℝ := fun s ↦ (s + 1) ^ (γ - 1) - 1 - a₂ * s
    have hg'' : ∀ s ∈ Icc (-1 / 2 : ℝ) 0,
        HasDerivAt g' ((γ - 1) * (s + 1) ^ (γ - 2) - a₂) s := fun s hs ↦ by
      have hlin : HasDerivAt (fun x : ℝ ↦ x + 1) 1 s := (hasDerivAt_id s).add_const 1
      refine (((Real.hasDerivAt_rpow_const (p := γ - 1) (Or.inl (by linarith [hs.1] :
        (s + 1 : ℝ) ≠ 0))).comp s hlin).sub_const 1).sub ((hasDerivAt_id s).const_mul a₂)
        |>.congr_deriv ?_
      simp only [mul_one, show γ - 1 - 1 = γ - 2 by ring]
    have hg'_np : ∀ s ∈ Icc (-1 / 2 : ℝ) 0, g' s ≤ 0 := fun s hs ↦ by
      have hm := monotoneOn_of_deriv_nonneg (convex_Icc (-1 / 2 : ℝ) 0)
        (fun x hx ↦ (hg'' x hx).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hg'' x (interior_subset hx)).differentiableAt.differentiableWithinAt)
        fun x hx ↦ by
          rw [interior_Icc] at hx; rw [(hg'' x (Ioo_subset_Icc_self hx)).deriv, sub_nonneg]
          refine mul_le_mul_of_nonneg_left ?_ hγ1.le
          have hx1p : 1 / 2 ≤ x + 1 := by linarith [hx.1]
          have hx1p_le : x + 1 ≤ 1 := by linarith [hx.2]
          rcases le_or_gt 2 γ with h2γ | hγ2
          · calc
              min 1 ((2 : ℝ) ^ (2 - γ)) ≤ (2 : ℝ) ^ (2 - γ) := min_le_right _ _
              _ = (1 / 2 : ℝ) ^ (γ - 2) := by
                rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_sub]
              _ ≤ (x + 1) ^ (γ - 2) := Real.rpow_le_rpow (by norm_num) hx1p (by linarith)
          · exact (min_le_left _ _).trans (Real.one_le_rpow_of_pos_of_le_one_of_nonpos
              (by linarith : (0 : ℝ) < x + 1) hx1p_le (by linarith))
      simpa [g'] using hm hs (right_mem_Icc.mpr (by norm_num)) hs.2
    let g : ℝ → ℝ := fun s ↦ eulerPressureRem γ s - (a₂ / 2) * s ^ 2
    have hg' : ∀ s ∈ Icc (-1 / 2 : ℝ) 0, HasDerivAt g (g' s) s := fun s hs ↦ by
      refine ((hasDerivAt_eulerPressureRem hγ (by linarith [hs.1] : -1 < s)).sub
        ((hasDerivAt_pow 2 s).const_mul (a₂ / 2))).congr_deriv ?_
      dsimp only [g']; ring
    have hg_a := antitoneOn_of_deriv_nonpos (convex_Icc (-1 / 2 : ℝ) 0)
      (fun x hx ↦ (hg' x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hg' x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx ↦ by rw [(hg' x (interior_subset hx)).deriv]; exact hg'_np x (interior_subset hx)
    have h0 := hg_a hp (right_mem_Icc.mpr (by norm_num)) hp.2
    simp only [g, eulerPressureRem_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, sub_zero] at h0
    linarith
  have hhalf_hi : ∀ p ∈ Icc (-1 / 2 : ℝ) 0, eulerPressureRem γ p ≤ (b₂ / 2) * p ^ 2 := by
    intro p hp
    let g' : ℝ → ℝ := fun s ↦ b₂ * s - ((s + 1) ^ (γ - 1) - 1)
    have hg'' : ∀ s ∈ Icc (-1 / 2 : ℝ) 0,
        HasDerivAt g' (b₂ - (γ - 1) * (s + 1) ^ (γ - 2)) s := fun s hs ↦ by
      have hlin : HasDerivAt (fun x : ℝ ↦ x + 1) 1 s := (hasDerivAt_id s).add_const 1
      refine ((hasDerivAt_id s).const_mul b₂).sub
        (((Real.hasDerivAt_rpow_const (p := γ - 1) (Or.inl (by linarith [hs.1] :
          (s + 1 : ℝ) ≠ 0))).comp s hlin).sub_const 1) |>.congr_deriv ?_
      simp only [mul_one, show γ - 1 - 1 = γ - 2 by ring]
    have hg'_np : ∀ s ∈ Icc (-1 / 2 : ℝ) 0, g' s ≤ 0 := fun s hs ↦ by
      have hm := monotoneOn_of_deriv_nonneg (convex_Icc (-1 / 2 : ℝ) 0)
        (fun x hx ↦ (hg'' x hx).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hg'' x (interior_subset hx)).differentiableAt.differentiableWithinAt)
        fun x hx ↦ by
          rw [interior_Icc] at hx; rw [(hg'' x (Ioo_subset_Icc_self hx)).deriv, sub_nonneg]
          refine mul_le_mul_of_nonneg_left ?_ hγ1.le
          have hx1p : 1 / 2 ≤ x + 1 := by linarith [hx.1]
          have hx1p_le : x + 1 ≤ 1 := by linarith [hx.2]
          rcases le_or_gt 2 γ with h2γ | hγ2
          · exact (Real.rpow_le_one (by linarith : (0 : ℝ) ≤ x + 1) hx1p_le
              (by linarith)).trans (le_max_left _ _)
          · calc
              (x + 1) ^ (γ - 2) ≤ (1 / 2 : ℝ) ^ (γ - 2) :=
                Real.rpow_le_rpow_of_nonpos (by norm_num) hx1p (by linarith)
              _ = (2 : ℝ) ^ (2 - γ) := by
                rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_sub]
              _ ≤ max 1 ((2 : ℝ) ^ (2 - γ)) := le_max_right _ _
      simpa [g'] using hm hs (right_mem_Icc.mpr (by norm_num)) hs.2
    let g : ℝ → ℝ := fun s ↦ (b₂ / 2) * s ^ 2 - eulerPressureRem γ s
    have hg' : ∀ s ∈ Icc (-1 / 2 : ℝ) 0, HasDerivAt g (g' s) s := fun s hs ↦ by
      refine (((hasDerivAt_pow 2 s).const_mul (b₂ / 2)).sub
        (hasDerivAt_eulerPressureRem hγ (by linarith [hs.1] : -1 < s))).congr_deriv ?_
      dsimp only [g']; ring
    have hg_a := antitoneOn_of_deriv_nonpos (convex_Icc (-1 / 2 : ℝ) 0)
      (fun x hx ↦ (hg' x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hg' x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx ↦ by rw [(hg' x (interior_subset hx)).deriv]; exact hg'_np x (interior_subset hx)
    have h0 := hg_a hp (right_mem_Icc.mpr (by norm_num)) hp.2
    simp only [g, eulerPressureRem_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, sub_zero] at h0
    linarith
  set m_lo : ℝ := min (a₂ / 2) (a₂ / 8)
  set m_hi : ℝ := max (b₂ / 2) (4 * ((γ - 1) / γ))
  have hm_lo : 0 < m_lo := lt_min (half_pos ha₂) (by positivity)
  have hm_hi : 0 < m_hi := lt_of_lt_of_le (half_pos hb₂) (le_max_left _ _)
  refine ⟨min 1 (m_lo / u₂), max 1 (m_hi / u₁), lt_min zero_lt_one (div_pos hm_lo hu₂),
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun ρ hρ ↦ ?_⟩
  set p : ℝ := ρ - 1
  rcases le_or_gt 0 p with hp0 | hp0
  · rw [eulerPressureRem_eq_orliczUpsilon hp0]
    exact ⟨mul_le_of_le_one_left (orliczUpsilon_nonneg hγ p) (min_le_left _ _),
      le_mul_of_one_le_left (orliczUpsilon_nonneg hγ p) (le_max_left _ _)⟩
  · have hp_ge : -1 ≤ p := by dsimp [p]; linarith
    have hp_abs : |p| ≤ 1 := abs_le.mpr ⟨hp_ge, hp0.le.trans zero_le_one⟩
    have hup := hup_bd p hp_abs
    rw [sq_abs] at hup
    have hR_lo : m_lo * p ^ 2 ≤ eulerPressureRem γ p := by
      rcases le_or_gt (-1 / 2 : ℝ) p with hp_half | hp_half
      · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans
          (hhalf_lo p ⟨hp_half, hp0.le⟩)
      · have hsq : p ^ 2 ≤ 1 := by nlinarith
        have hR_m := (hhalf_lo (-1 / 2) ⟨le_rfl, by norm_num⟩).trans
          (antitoneOn_eulerPressureRem_Icc hγ ⟨hp_ge, hp0.le⟩
            ⟨by norm_num, by norm_num⟩ hp_half.le)
        calc
          m_lo * p ^ 2 ≤ (a₂ / 8) * 1 := mul_le_mul (min_le_right _ _) hsq (sq_nonneg _)
            (by positivity)
          _ = (a₂ / 2) * (-1 / 2 : ℝ) ^ 2 := by ring
          _ ≤ eulerPressureRem γ p := hR_m
    have hR_hi : eulerPressureRem γ p ≤ m_hi * p ^ 2 := by
      rcases le_or_gt (-1 / 2 : ℝ) p with hp_half | hp_half
      · exact (hhalf_hi p ⟨hp_half, hp0.le⟩).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
      · have hsq : 1 / 4 ≤ p ^ 2 := by nlinarith
        have hRm1 : eulerPressureRem γ (-1) = (γ - 1) / γ := by
          rw [eulerPressureRem_def, neg_add_cancel, Real.zero_rpow hγ0.ne']
          field_simp [hγ0.ne']; ring
        exact (antitoneOn_eulerPressureRem_Icc hγ ⟨le_rfl, by norm_num⟩
          ⟨hp_ge, hp0.le⟩ hp_ge).trans_eq hRm1 |>.trans <| by
          calc
            (γ - 1) / γ = 4 * ((γ - 1) / γ) * (1 / 4) := by ring
            _ ≤ m_hi * p ^ 2 := mul_le_mul (le_max_right _ _) hsq (by norm_num) hm_hi.le
    refine ⟨?_, ?_⟩
    · calc
        min 1 (m_lo / u₂) * orliczUpsilon γ p
            ≤ (m_lo / u₂) * (u₂ * p ^ 2) :=
          mul_le_mul (min_le_right _ _) hup.2 (orliczUpsilon_nonneg hγ p) (div_pos hm_lo hu₂).le
        _ = m_lo * p ^ 2 := by field_simp [hu₂.ne']
        _ ≤ eulerPressureRem γ p := hR_lo
    · calc
        eulerPressureRem γ p ≤ m_hi * p ^ 2 := hR_hi
        _ = (m_hi / u₁) * (u₁ * p ^ 2) := by field_simp [hu₁.ne']
        _ ≤ max 1 (m_hi / u₁) * orliczUpsilon γ p :=
          mul_le_mul (le_max_right _ _) hup.1 (mul_nonneg hu₁.le (sq_nonneg _))
            (le_trans zero_le_one (le_max_left _ _))

end LuxemburgEstimateAndPressure

end Papers.arxiv_2211_11377

end


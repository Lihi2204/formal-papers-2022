module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Huber, "Tight relative estimation in
   the mean of Bernoulli random variables", arXiv:2210.12861 (v1),
   https://arxiv.org/abs/2210.12861. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12861.Defs

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Tail-Balancing Tilt Factor and Speedup Asymptotics

Formalizes the tail-balancing tilt factor `c_tilt(ε)`, its fourth-order remainder bound and
`O(ε⁴)` asymptotic expansion `c_tilt(ε) = 1 + (2/3) ε² + O(ε⁴)`, and the asymptotic speedup
limit `ρ(p, ε, δ) → (1 - p)⁻¹` in Sections 2.1–2.2 of Mark Huber, *Tight relative estimation in
the mean of Bernoulli random variables* (`arXiv:2210.12861v1`).

## Main declarations

* `Papers.«arxiv-2210.12861».tiltFactor_gt_one`: strict lower bound `1 < c_tilt(ε)` for
  `0 < ε < 1`.
* `Papers.«arxiv-2210.12861».tiltFactor_sub_quadratic_le`: explicit fourth-order error bound
  `|c_tilt(ε) - (1 + (2 / 3) * ε ^ 2)| ≤ 22 * ε ^ 4` for `0 < ε ≤ 1 / 2`.
* `Papers.«arxiv-2210.12861».tiltFactor_sub_quadratic_isBigO`: fourth-order asymptotic expansion
  `(fun ε : ℝ ↦ tiltFactor ε - (1 + (2 / 3) * ε ^ 2)) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 4)`.
* `Papers.«arxiv-2210.12861».tendsto_speedupEstimate`: optimal speedup limit
  `ρ(p, ε, δ) → (1 - p)⁻¹` as `(ε, δ) → (0⁺, 0⁺)` for `p < 1`.

## Source correspondence

* Section 2.1 (`arXiv:2210.12861v1`, eqs. (15)–(17)): `tiltFactor_gt_one`,
  `tiltFactor_sub_quadratic_le`, `tiltFactor_sub_quadratic_isBigO`.
* Section 2.2 (`arXiv:2210.12861v1`, eqs. (18)–(20)): `tendsto_speedupEstimate`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2210_12861

open MeasureTheory ProbabilityTheory Real Set Filter Asymptotics
open scoped ENNReal BigOperators Topology

/-! ### Tilting Factor and Speedup Asymptotics -/

private lemma one_add_two_div_eq {ε : ℝ} (hε1 : ε ≠ 1) :
    1 + 2 * ε / (1 - ε) = (1 + ε) / (1 - ε) := by
  have h1 : 1 - ε ≠ 0 := sub_ne_zero.mpr hε1.symm
  field_simp [h1]
  ring

private lemma hasDerivAt_log_one_add_div {t : ℝ} (ht0 : -1 < t) (ht1 : t < 1) :
    HasDerivAt (fun x ↦ Real.log ((1 + x) / (1 - x))) (2 / (1 - t ^ 2)) t := by
  have h1p : 0 < 1 + t := by linarith
  have h1m : 0 < 1 - t := by linarith
  have hdiv : HasDerivAt (fun x ↦ (1 + x) / (1 - x))
      ((1 * (1 - t) - (1 + t) * (-1)) / (1 - t) ^ 2) t :=
    ((hasDerivAt_id t).const_add 1).div ((hasDerivAt_id t).const_sub 1) h1m.ne'
  have hlog := hdiv.log (div_pos h1p h1m).ne'
  convert hlog using 1
  have hsq : 1 - t ^ 2 = (1 - t) * (1 + t) := by ring
  rw [hsq]
  field_simp [h1p.ne', h1m.ne']
  ring

/-- For `0 < ε < 1`, the tail-balancing tilt factor satisfies `1 < c_tilt(ε)`. -/
theorem tiltFactor_gt_one {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    1 < tiltFactor ε := by
  have h1m : 0 < 1 - ε := sub_pos.mpr hε1
  have h1p : 0 < 1 + ε := by linarith
  have h1sq : 0 < 1 - ε ^ 2 := by nlinarith
  have hlog_pos : 0 < Real.log ((1 + ε) / (1 - ε)) :=
    Real.log_pos ((one_lt_div h1m).mpr (by linarith))
  rw [tiltFactor_def, one_add_two_div_eq hε1.ne]
  refine (lt_div_iff₀ (mul_pos h1sq hlog_pos)).mpr ?_
  rw [one_mul]
  let f : ℝ → ℝ := fun t ↦ 2 * t - (1 - t ^ 2) * Real.log ((1 + t) / (1 - t))
  have hf_cont : ContinuousOn f (Icc 0 ε) := by
    refine ContinuousOn.sub (by fun_prop) (ContinuousOn.mul (by fun_prop) ?_)
    refine ContinuousOn.log (ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx ↦ ?_)
      fun x hx ↦ ?_
    · have := hx.2; linarith
    · have hx0 : 0 ≤ x := hx.1
      have hx1 : x < 1 := lt_of_le_of_lt hx.2 hε1
      exact (div_pos (by linarith) (by linarith)).ne'
  have hf_deriv : ∀ t ∈ Ioo 0 ε,
      HasDerivAt f (2 * t * Real.log ((1 + t) / (1 - t))) t := by
    intro t ht
    have ht0 : -1 < t := by linarith [ht.1]
    have ht1 : t < 1 := lt_trans ht.2 hε1
    have h1 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * t) t := by
      convert ((hasDerivAt_pow 2 t).const_sub 1) using 1
      ring
    have h3 := h2.mul (hasDerivAt_log_one_add_div ht0 ht1)
    convert h1.sub h3 using 1
    have hsq : 1 - t ^ 2 ≠ 0 := by
      have : 0 < 1 - t ^ 2 := by nlinarith [ht.1]
      exact this.ne'
    field_simp [hsq]
    ring
  have hf_mono : StrictMonoOn f (Icc 0 ε) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 ε) hf_cont fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hf_deriv t ht).deriv]
    have ht1 : t < 1 := lt_trans ht.2 hε1
    exact mul_pos (mul_pos two_pos ht.1)
      (Real.log_pos ((one_lt_div (by linarith [ht.1])).mpr (by linarith [ht.1])))
  have hf0 : f 0 = 0 := by simp [f]
  have hfε := hf_mono ⟨le_rfl, hε0.le⟩ ⟨hε0.le, le_rfl⟩ hε0
  rw [hf0] at hfε
  dsimp only [f] at hfε
  linarith

/-- Fourth-order remainder bound for `c_tilt(ε) = 1 + (2 / 3) ε² + O(ε⁴)` (`arXiv:2210.12861v1`,
eq. (16)): for `0 < ε ≤ 1 / 2`, `|c_tilt(ε) - (1 + (2 / 3) * ε ^ 2)| ≤ 22 * ε ^ 4`. -/
theorem tiltFactor_sub_quadratic_le {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2) :
    |tiltFactor ε - (1 + (2 / 3) * ε ^ 2)| ≤ 22 * ε ^ 4 := by
  have hε1 : ε < 1 := by linarith
  have h1m : 0 < 1 - ε := sub_pos.mpr hε1
  have h1p : 0 < 1 + ε := by linarith
  have h1sq : 0 < 1 - ε ^ 2 := by nlinarith
  have hlog_ge : ε ≤ Real.log ((1 + ε) / (1 - ε)) := by
    have h1 : 1 - (1 - ε) / (1 + ε) ≤ Real.log ((1 + ε) / (1 - ε)) := by
      have hpos : 0 < (1 + ε) / (1 - ε) := div_pos h1p h1m
      have := Real.one_sub_inv_le_log_of_pos hpos
      rwa [inv_div] at this
    have h2 : ε ≤ 1 - (1 - ε) / (1 + ε) := by
      rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le, div_le_iff₀ h1p]
      nlinarith
    exact h2.trans h1
  let g : ℝ → ℝ := fun t ↦
    2 * t - (1 + (2 / 3) * t ^ 2) * (1 - t ^ 2) * Real.log ((1 + t) / (1 - t))
  have hg0 : g 0 = 0 := by simp [g]
  have hlog_rem : ∀ t ∈ Icc 0 ε, |Real.log ((1 + t) / (1 - t)) - 2 * t| ≤ 4 * t ^ 3 := by
    intro t ht
    let h : ℝ → ℝ := fun x ↦ Real.log ((1 + x) / (1 - x)) - 2 * x
    have hh0 : h 0 = 0 := by simp [h]
    have hh_cont : ContinuousOn h (Icc 0 t) := by
      refine ContinuousOn.sub ?_ (by fun_prop)
      refine ContinuousOn.log (ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx ↦ ?_)
        fun x hx ↦ ?_
      · have := hx.2.trans ht.2; linarith
      · have hx1 : x < 1 := lt_of_le_of_lt (hx.2.trans ht.2) hε1
        exact (div_pos (by linarith [hx.1]) (by linarith)).ne'
    have hh_deriv : ∀ x ∈ Icc 0 t,
        HasDerivAt h (2 * x ^ 2 / (1 - x ^ 2)) x := by
      intro x hx
      have hx1 : x < 1 := lt_of_le_of_lt (hx.2.trans ht.2) hε1
      have h1 := hasDerivAt_log_one_add_div (by linarith [hx.1]) hx1
      have h2 : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 x := by
        simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
      convert h1.sub h2 using 1
      have hsq : 1 - x ^ 2 ≠ 0 := by
        have : 0 < 1 - x ^ 2 := by nlinarith [hx.1]
        exact this.ne'
      field_simp [hsq]
      ring
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := h) (f' := fun x ↦ 2 * x ^ 2 / (1 - x ^ 2)) (s := Icc 0 t)
      (C := 4 * t ^ 2)
      (fun x hx ↦ (hh_deriv x hx).hasDerivWithinAt)
      (fun x hx ↦ by
        rw [Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg (by positivity) (by nlinarith [hx.1, hx.2, ht.2]))]
        have hx1 : 3 / 4 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2, ht.2]
        rw [div_le_iff₀ (by linarith)]
        nlinarith [hx.1, hx.2])
      (convex_Icc 0 t) ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩
    rw [hh0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht.1] at hmvt
    calc |h t| ≤ 4 * t ^ 2 * t := hmvt
      _ = 4 * t ^ 3 := by ring
  have hg_cont : ContinuousOn g (Icc 0 ε) := by
    refine ContinuousOn.sub (by fun_prop) (ContinuousOn.mul (by fun_prop) ?_)
    refine ContinuousOn.log (ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx ↦ ?_)
      fun x hx ↦ ?_
    · have := hx.2; linarith
    · have hx1 : x < 1 := lt_of_le_of_lt hx.2 hε1
      exact (div_pos (by linarith [hx.1]) (by linarith)).ne'
  have hg_deriv : ∀ t ∈ Icc 0 ε,
      HasDerivAt g (((2 / 3) * t + (8 / 3) * t ^ 3) * Real.log ((1 + t) / (1 - t)) -
        (4 / 3) * t ^ 2) t := by
    intro t ht
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 hε1
    have h1 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    have hpoly : HasDerivAt (fun x : ℝ ↦ (1 + (2 / 3) * x ^ 2) * (1 - x ^ 2))
        (-(2 / 3) * t - (8 / 3) * t ^ 3) t := by
      have heq : (fun x : ℝ ↦ (1 + (2 / 3) * x ^ 2) * (1 - x ^ 2)) =
          fun x ↦ 1 - (1 / 3) * x ^ 2 - (2 / 3) * x ^ 4 := by
        ext x; ring
      rw [heq]
      convert (((hasDerivAt_pow 2 t).const_mul (1 / 3 : ℝ)).const_sub 1).sub
        ((hasDerivAt_pow 4 t).const_mul (2 / 3 : ℝ)) using 1
      ring
    have hprod := hpoly.mul (hasDerivAt_log_one_add_div (by linarith [ht.1]) ht1)
    convert h1.sub hprod using 1
    have hsq : 1 - t ^ 2 ≠ 0 := by
      have : 0 < 1 - t ^ 2 := by nlinarith [ht.1]
      exact this.ne'
    field_simp [hsq]
    ring
  have hg_bound : |g ε| ≤ 11 * ε ^ 5 := by
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g)
      (f' := fun t ↦ ((2 / 3) * t + (8 / 3) * t ^ 3) * Real.log ((1 + t) / (1 - t)) -
        (4 / 3) * t ^ 2)
      (s := Icc 0 ε) (C := 11 * ε ^ 4)
      (fun t ht ↦ (hg_deriv t ht).hasDerivWithinAt)
      (fun t ht ↦ by
        rw [Real.norm_eq_abs]
        have hrem := hlog_rem t ⟨ht.1, ht.2⟩
        have ht0 : 0 ≤ t := ht.1
        have ht_le : t ≤ ε := ht.2
        have hcoeff_nonneg : 0 ≤ (2 / 3) * t + (8 / 3) * t ^ 3 := by positivity
        set L := Real.log ((1 + t) / (1 - t))
        have hdecomp_g : ((2 / 3) * t + (8 / 3) * t ^ 3) * L - (4 / 3) * t ^ 2 =
            (16 / 3) * t ^ 4 + ((2 / 3) * t + (8 / 3) * t ^ 3) * (L - 2 * t) := by ring
        rw [hdecomp_g]
        calc |(16 / 3) * t ^ 4 + ((2 / 3) * t + (8 / 3) * t ^ 3) * (L - 2 * t)|
            ≤ |(16 / 3) * t ^ 4| + |((2 / 3) * t + (8 / 3) * t ^ 3) * (L - 2 * t)| :=
              abs_add_le _ _
          _ = (16 / 3) * t ^ 4 + ((2 / 3) * t + (8 / 3) * t ^ 3) * |L - 2 * t| := by
              rw [abs_of_nonneg (by positivity), abs_mul, abs_of_nonneg hcoeff_nonneg]
          _ ≤ (16 / 3) * t ^ 4 + ((2 / 3) * t + (8 / 3) * t ^ 3) * (4 * t ^ 3) := by
              gcongr
          _ ≤ 11 * ε ^ 4 := by
              have ht_sq : t ^ 2 ≤ 1 / 4 := by nlinarith
              have ht4 : t ^ 4 ≤ ε ^ 4 := pow_le_pow_left₀ ht0 ht_le 4
              have ht6 : t ^ 6 ≤ ε ^ 4 * (1 / 4) := by
                calc t ^ 6 = t ^ 4 * t ^ 2 := by ring
                  _ ≤ ε ^ 4 * (1 / 4) :=
                    mul_le_mul ht4 ht_sq (sq_nonneg t) (pow_nonneg hε0.le 4)
              nlinarith [pow_nonneg ht0 4])
      (convex_Icc 0 ε) ⟨le_rfl, hε0.le⟩ ⟨hε0.le, le_rfl⟩
    rw [hg0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hε0.le] at hmvt
    calc |g ε| ≤ 11 * ε ^ 4 * ε := hmvt
      _ = 11 * ε ^ 5 := by ring
  have hlog_ne : Real.log ((1 + ε) / (1 - ε)) ≠ 0 := (lt_of_lt_of_le hε0 hlog_ge).ne'
  have hden_pos : 0 < (1 - ε ^ 2) * Real.log ((1 + ε) / (1 - ε)) :=
    mul_pos h1sq (lt_of_lt_of_le hε0 hlog_ge)
  have hden_ge : (1 / 2) * ε ≤ (1 - ε ^ 2) * Real.log ((1 + ε) / (1 - ε)) := by
    have h1sq_ge : 3 / 4 ≤ 1 - ε ^ 2 := by nlinarith
    nlinarith
  have hdiff : tiltFactor ε - (1 + (2 / 3) * ε ^ 2) =
      g ε / ((1 - ε ^ 2) * Real.log ((1 + ε) / (1 - ε))) := by
    rw [tiltFactor_def, one_add_two_div_eq hε1.ne]
    dsimp only [g]
    field_simp [h1sq.ne', hlog_ne]
  rw [hdiff, abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
  calc |g ε| ≤ 11 * ε ^ 5 := hg_bound
    _ = (22 * ε ^ 4) * ((1 / 2) * ε) := by ring
    _ ≤ (22 * ε ^ 4) * ((1 - ε ^ 2) * Real.log ((1 + ε) / (1 - ε))) :=
        mul_le_mul_of_nonneg_left hden_ge (by positivity)

/-- Fourth-order big-`O` expansion `c_tilt(ε) = 1 + (2 / 3) ε² + O(ε⁴)` as `ε → 0⁺`
(`arXiv:2210.12861v1`, §2.1, eq. (16)). -/
theorem tiltFactor_sub_quadratic_isBigO :
    (fun ε : ℝ ↦ tiltFactor ε - (1 + (2 / 3) * ε ^ 2)) =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 4) := by
  refine Asymptotics.IsBigO.of_bound 22 ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hε.1.le 4)]
  exact tiltFactor_sub_quadratic_le hε.1 hε.2.le

/-- Optimal speedup limit (`arXiv:2210.12861v1`, §2.2, eq. (20)): for `p < 1`, as `ε → 0⁺` and
`δ → 0⁺`, the speedup estimate `ρ(p, ε, δ)` approaches the optimal speedup `(1 - p)⁻¹`. -/
theorem tendsto_speedupEstimate {p : ℝ} (hp1 : p < 1) :
    Tendsto (fun q : ℝ × ℝ ↦ speedupEstimate p q.1 q.2)
      ((𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ))) (𝓝 ((1 - p)⁻¹)) := by
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp1
  have h_log : Tendsto (fun q : ℝ × ℝ ↦ Real.log q.2⁻¹ / (Real.log 2 + Real.log q.2⁻¹))
      ((𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ))) (𝓝 1) := by
    have hinv : Tendsto (fun δ : ℝ ↦ δ⁻¹) (𝓝[>] (0 : ℝ)) atTop := tendsto_inv_nhdsGT_zero
    have hlog_top : Tendsto (fun δ : ℝ ↦ Real.log δ⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
      Real.tendsto_log_atTop.comp hinv
    have hratio : Tendsto (fun x : ℝ ↦ x / (Real.log 2 + x)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun x : ℝ ↦ (1 + Real.log 2 / x)⁻¹) atTop (𝓝 ((1 + 0)⁻¹)) :=
        (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)).inv₀ (by norm_num)
      rw [add_zero, inv_one] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hden : Real.log 2 + x ≠ 0 := by
        have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
        linarith
      field_simp [hx.ne', hden]
      ring
    exact (hratio.comp hlog_top).comp tendsto_snd
  have h_den : Tendsto (fun ε : ℝ ↦ 1 - p * ((1 - Real.sqrt ε) / (1 + Real.sqrt ε)) + ε)
      (𝓝[>] (0 : ℝ)) (𝓝 (1 - p)) := by
    have hsqrt : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
    have hfrac : Tendsto (fun ε : ℝ ↦ (1 - Real.sqrt ε) / (1 + Real.sqrt ε))
        (𝓝[>] (0 : ℝ)) (𝓝 ((1 - 0) / (1 + 0))) :=
      (tendsto_const_nhds.sub hsqrt).div (tendsto_const_nhds.add hsqrt) (by norm_num)
    simp only [sub_zero, add_zero, div_one] at hfrac
    have h1 : Tendsto (fun ε : ℝ ↦ (1 : ℝ) - p * ((1 - Real.sqrt ε) / (1 + Real.sqrt ε)))
        (𝓝[>] (0 : ℝ)) (𝓝 (1 - p * 1)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).sub (hfrac.const_mul p)
    have htot : Tendsto (fun ε : ℝ ↦
        ((1 : ℝ) - p * ((1 - Real.sqrt ε) / (1 + Real.sqrt ε))) + ε)
        (𝓝[>] (0 : ℝ)) (𝓝 ((1 - p * 1) + 0)) :=
      h1.add (tendsto_id.mono_left nhdsWithin_le_nhds)
    simpa [mul_one, add_zero] using htot
  have h_fac2 : Tendsto (fun q : ℝ × ℝ ↦
      1 / (1 - p * ((1 - Real.sqrt q.1) / (1 + Real.sqrt q.1)) + q.1))
      ((𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ))) (𝓝 ((1 - p)⁻¹)) := by
    have hinv : Tendsto (fun q : ℝ × ℝ ↦
        (1 - p * ((1 - Real.sqrt q.1) / (1 + Real.sqrt q.1)) + q.1)⁻¹)
        ((𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ))) (𝓝 ((1 - p)⁻¹)) :=
      (h_den.inv₀ h1p_pos.ne').comp tendsto_fst
    simpa [one_div] using hinv
  have hmul := h_log.mul h_fac2
  simpa [speedupEstimate_def, one_mul] using hmul

end Papers.arxiv_2210_12861

end

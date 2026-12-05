/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihua Wang, "A potential system with
   infinitely many critical periods", arXiv:2210.10245v2, https://arxiv.org/abs/2210.10245v2.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Bornology.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Papers.arxiv_2210_10245.CoreDefs

import PaperLib.Analysis.RadonTransform.AbelBetaKernel
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Outer-Boundary Semilinear Period Bounds

Formalization of the outer-boundary semilinear period bounds (`\label{LEMOB}`,
Ding–Huang–Zanolin) from Section 2 (`main.tex`,
`arXiv:2210.10245v2`, lines 191–200) of Jihua Wang,
*"A potential system with infinitely many critical periods"*.

## Main declarations

* `Papers.arxiv_2210_10245.semilinear_period_liminf_pos_limsup_lt_top`:
  Existence and uniqueness of turning points `x_lo(h) < 0 < x_hi(h)` for all `h > 0` and
  positivity/finiteness of `liminf_{h→+∞} T(h)` and `limsup_{h→+∞} T(h)` for semilinear
  locally Lipschitz restoring forces `g` satisfying `x * g(x) > 0` (`x ≠ 0`) and
  `0 < liminf_{|x|→∞} g(x)/x ≤ limsup_{|x|→∞} g(x)/x < +∞`.
* `Papers.arxiv_2210_10245.semilinear_potentialSystemPeriod_bounds`:
  Specialization of `\label{LEMOB}` to `g_λ(x) = x + λ sin x` for every
  `λ ∈ IsGlobalPotentialParam`.

## Source correspondence

- Compiled source `main.tex` (`arXiv:2210.10245v2`):
  - `\label{LEMOB}` (lines 191–200, Ding–Huang–Zanolin outer-boundary semilinear bounds):
    `semilinear_period_liminf_pos_limsup_lt_top`, `semilinear_potentialSystemPeriod_bounds`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2210_10245

/-! ### Semilinear outer-boundary bounds -/

private lemma intervalIntegrable_inv_sqrt_energy_sub {g G : ℝ → ℝ}
    (hG : ∀ x : ℝ, HasDerivAt G (g x) x) {h b : ℝ} (hb : 0 < b)
    (hlt : ∀ x ∈ Ico (0 : ℝ) b, G x < h) (hGb : G b = h) (hgb : 0 < g b) :
    IntervalIntegrable (fun x ↦ (Real.sqrt (h - G x))⁻¹) volume 0 b := by
  have h2 := ODE.intervalIntegrable_inv_sqrt_right_turning (Q := fun x ↦ -g x)
    (U := fun x ↦ 2 * G x) (E := 2 * h) hb (fun x ↦ ((hG x).const_mul 2).congr_deriv (by ring))
    (fun x hx ↦ by linarith [hlt x hx]) (by linarith) (by linarith)
  refine (h2.const_mul (Real.sqrt 2)).congr fun x _ ↦ ?_
  rw [show 2 * h - 2 * G x = 2 * (h - G x) by ring, Real.sqrt_mul two_pos.le, mul_inv]
  field_simp [(Real.sqrt_pos.mpr two_pos).ne']

private lemma quadratic_energy_diff_bounds {g G : ℝ → ℝ} {a b m M : ℝ} (hab : a ≤ b)
    (hg_cont : ContinuousOn g (Icc a b)) (hG : ∀ x ∈ Icc a b, HasDerivAt G (g x) x)
    (hbnd : ∀ t ∈ Icc a b, m * t ≤ g t ∧ g t ≤ M * t) :
    (m / 2) * (b ^ 2 - a ^ 2) ≤ G b - G a ∧ G b - G a ≤ (M / 2) * (b ^ 2 - a ^ 2) := by
  have hG_int : ∫ t in a..b, g t = G b - G a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hG t (by rwa [uIcc_of_le hab] at ht)) (hg_cont.intervalIntegrable_of_Icc hab)
  have hlin_int (c : ℝ) : ∫ t in a..b, c * t = (c / 2) * (b ^ 2 - a ^ 2) := by
    have hd : ∀ t ∈ uIcc a b, HasDerivAt (fun s : ℝ ↦ (c / 2) * s ^ 2) (c * t) t := fun t _ ↦
      (((hasDerivAt_id t).fun_pow 2).const_mul (c / 2)).congr_deriv (by simp; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.mul continuous_id).intervalIntegrable a b)]; ring
  rw [← hG_int]; refine ⟨?_, ?_⟩
  · rw [← hlin_int m]; exact intervalIntegral.integral_mono_on hab
      ((continuous_const.mul continuous_id).intervalIntegrable a b)
      (hg_cont.intervalIntegrable_of_Icc hab) fun t ht ↦ (hbnd t ht).1
  · rw [← hlin_int M]; exact intervalIntegral.integral_mono_on hab
      (hg_cont.intervalIntegrable_of_Icc hab)
      ((continuous_const.mul continuous_id).intervalIntegrable a b) fun t ht ↦ (hbnd t ht).2

private lemma right_half_integral_bounds {g G : ℝ → ℝ} (hg_cont : Continuous g)
    (hG : ∀ x : ℝ, HasDerivAt G (g x) x) (hg_pos : ∀ x : ℝ, 0 < x → 0 < g x)
    {R m M h b : ℝ} (hR : 0 < R) (hm : 0 < m) (hmM : m ≤ M)
    (hlin : ∀ t : ℝ, R ≤ t → m * t ≤ g t ∧ g t ≤ M * t)
    (hb : 2 * R ≤ b) (hGb : G b = h) (hh_pos : 0 < h - G R) :
    (Real.sqrt (M / 2))⁻¹ * (Real.pi / 2 - 1 / Real.sqrt 3) ≤
        ∫ x in (0 : ℝ)..b, (Real.sqrt (h - G x))⁻¹ ∧
      ∫ x in (0 : ℝ)..b, (Real.sqrt (h - G x))⁻¹ ≤
        R * (Real.sqrt (h - G R))⁻¹ + (Real.sqrt (m / 2))⁻¹ * (Real.pi / 2) := by
  let q := Real.sqrt
  have hb_pos : 0 < b := by linarith
  have hRb : R ≤ b := by linarith
  have hG_mono : StrictMonoOn G (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun x ↦ (hG x).continuousAt).continuousOn fun x hx ↦ by
        rw [interior_Ici] at hx; rw [(hG x).deriv]; exact hg_pos x hx
  have hint_0b := intervalIntegrable_inv_sqrt_energy_sub hG hb_pos
    (fun x hx ↦ by have := hG_mono hx.1 hb_pos.le hx.2; linarith) hGb (hg_pos b hb_pos)
  have hsub_0R : uIcc (0 : ℝ) R ⊆ uIcc 0 b :=
    uIcc_subset_uIcc_left (by rw [uIcc_of_le hb_pos.le]; exact ⟨hR.le, hRb⟩)
  have hsub_Rb : uIcc R b ⊆ uIcc (0 : ℝ) b := by
    rw [uIcc_of_le hRb, uIcc_of_le hb_pos.le]; exact fun x hx ↦ ⟨hR.le.trans hx.1, hx.2⟩
  have hint_0R := hint_0b.mono_set hsub_0R
  have hint_Rb := hint_0b.mono_set hsub_Rb
  have h0R_nonneg : 0 ≤ ∫ x in (0 : ℝ)..R, (q (h - G x))⁻¹ :=
    intervalIntegral.integral_nonneg hR.le fun _ _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _)
  have h0R_le : ∫ x in (0 : ℝ)..R, (q (h - G x))⁻¹ ≤ R * (q (h - G R))⁻¹ := by
    have hle := intervalIntegral.integral_mono_on hR.le hint_0R intervalIntegrable_const
      fun x hx ↦ inv_anti₀ (Real.sqrt_pos.mpr hh_pos)
        (Real.sqrt_le_sqrt (by linarith [hG_mono.monotoneOn hx.1 hR.le hx.2]))
    simpa [intervalIntegral.integral_const, smul_eq_mul] using hle
  have hquad_xb : ∀ x ∈ Icc R b,
      (m / 2) * (b ^ 2 - x ^ 2) ≤ h - G x ∧ h - G x ≤ (M / 2) * (b ^ 2 - x ^ 2) := fun x hx ↦ by
    rw [← hGb]
    exact quadratic_energy_diff_bounds hx.2 hg_cont.continuousOn (fun t _ ↦ hG t)
      fun t ht ↦ hlin t (hx.1.trans ht.1)
  have hint_ker_0b : IntervalIntegrable (fun x ↦ (q (b ^ 2 - x ^ 2))⁻¹) volume 0 b :=
    ODE.intervalIntegrable_inv_sqrt_right_turning (Q := fun x ↦ -x) (U := fun x ↦ x ^ 2)
      (E := b ^ 2) hb_pos (fun x ↦ ((hasDerivAt_id x).fun_pow 2).congr_deriv (by simp))
      (fun x hx ↦ sq_lt_sq.mpr (by rw [abs_of_nonneg hx.1, abs_of_pos hb_pos]; exact hx.2))
      rfl (by linarith)
  have hker_split := intervalIntegral.integral_add_adjacent_intervals
    (hint_ker_0b.mono_set hsub_0R) (hint_ker_0b.mono_set hsub_Rb)
  rw [MeasureTheory.integral_inv_sqrt_sub_sq hb_pos] at hker_split
  have hker_0R_nonneg : 0 ≤ ∫ x in (0 : ℝ)..R, (q (b ^ 2 - x ^ 2))⁻¹ :=
    intervalIntegral.integral_nonneg hR.le fun _ _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hRb_upper : ∫ x in R..b, (q (h - G x))⁻¹ ≤ (q (m / 2))⁻¹ * (Real.pi / 2) := by
    have hmono := intervalIntegral.integral_mono_on hRb hint_Rb
      ((hint_ker_0b.mono_set hsub_Rb).const_mul (q (m / 2))⁻¹) fun x hx ↦ by
        rcases eq_or_lt_of_le hx.2 with hxb_eq | hxb
        · dsimp only [q]; rw [hxb_eq, hGb, sub_self, Real.sqrt_zero, inv_zero]; positivity
        · have hle1 : (q (h - G x))⁻¹ ≤ (q ((m / 2) * (b ^ 2 - x ^ 2)))⁻¹ :=
            inv_anti₀ (Real.sqrt_pos.mpr (mul_pos (half_pos hm) (by nlinarith [hx.1, hxb])))
              (Real.sqrt_le_sqrt (hquad_xb x hx).1)
          dsimp only [q] at hle1 ⊢; rwa [Real.sqrt_mul (half_pos hm).le, mul_inv] at hle1
    rw [intervalIntegral.integral_const_mul] at hmono
    exact hmono.trans
      (mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (Real.sqrt_nonneg _)))
  have hRb_lower : (q (M / 2))⁻¹ * (Real.pi / 2 - 1 / q 3) ≤ ∫ x in R..b, (q (h - G x))⁻¹ := by
    have hM_pos : 0 < M := lt_of_lt_of_le hm hmM
    have hmono := intervalIntegral.integral_mono_on hRb
      ((hint_ker_0b.mono_set hsub_Rb).const_mul (q (M / 2))⁻¹) hint_Rb fun x hx ↦ by
        rcases eq_or_lt_of_le hx.2 with hxb_eq | hxb
        · dsimp only [q]; rw [hxb_eq, hGb, sub_self, Real.sqrt_zero, inv_zero, mul_zero]; positivity
        · have hpos1 : 0 < h - G x := by
            have := hG_mono (hR.le.trans hx.1) hb_pos.le hxb; linarith
          have hle1 : (q ((M / 2) * (b ^ 2 - x ^ 2)))⁻¹ ≤ (q (h - G x))⁻¹ :=
            inv_anti₀ (Real.sqrt_pos.mpr hpos1) (Real.sqrt_le_sqrt (hquad_xb x hx).2)
          dsimp only [q] at hle1 ⊢; rwa [Real.sqrt_mul (half_pos hM_pos).le, mul_inv] at hle1
    rw [intervalIntegral.integral_const_mul] at hmono
    have hker_0R_le : ∫ x in (0 : ℝ)..R, (q (b ^ 2 - x ^ 2))⁻¹ ≤ 1 / q 3 := by
      have h3R : 0 < q 3 * R := mul_pos (Real.sqrt_pos.mpr (by norm_num)) hR
      have hle2 := intervalIntegral.integral_mono_on hR.le (hint_ker_0b.mono_set hsub_0R)
        intervalIntegrable_const fun x hx ↦ by
          have hsq3 : (q 3 * R) ^ 2 = 3 * R ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
          exact inv_anti₀ h3R
            ((Real.sqrt_sq h3R.le).symm ▸ Real.sqrt_le_sqrt (by nlinarith [hx.1, hx.2]))
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle2
      have heq1 : R * (q 3 * R)⁻¹ = 1 / q 3 := by field_simp [hR.ne']
      linarith
    exact (mul_le_mul_of_nonneg_left (by linarith)
      (inv_nonneg.mpr (Real.sqrt_nonneg _))).trans hmono
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_0R hint_Rb]
  exact ⟨by linarith, by linarith⟩

private lemma existsUnique_turningPoint_of_quad_growth {F f : ℝ → ℝ}
    (hF0 : F 0 = 0) (hF : ∀ x : ℝ, HasDerivAt F (f x) x)
    (hf_pos : ∀ x : ℝ, 0 < x → 0 < f x) (hF_tend : Tendsto F atTop atTop)
    {h : ℝ} (hh : 0 < h) :
    ∃! x : ℝ, 0 < x ∧ F x = h := by
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun x ↦ (hF x).continuousAt
  have hF_mono : StrictMonoOn F (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) hF_cont.continuousOn fun x hx ↦ by
      rw [interior_Ici] at hx; rw [(hF x).deriv]; exact hf_pos x hx
  obtain ⟨B, hB⟩ := eventually_atTop.mp (hF_tend.eventually_gt_atTop h)
  let b := max B 1
  have hb0 : 0 < b := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  have hFb : h < F b := hB b (le_max_left B 1)
  have hmem : h ∈ Icc (F 0) (F b) := ⟨by linarith [hF0], hFb.le⟩
  obtain ⟨x, hxIcc, hFx⟩ := intermediate_value_Icc hb0.le hF_cont.continuousOn hmem
  have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0, hF0] at hFx; linarith
  have hxpos : 0 < x := lt_of_le_of_ne hxIcc.1 (Ne.symm hx0)
  exact ⟨x, ⟨hxpos, hFx⟩, fun y ⟨hypos, hFy⟩ ↦
    hF_mono.injOn hypos.le hxpos.le (hFy.trans hFx.symm)⟩

private lemma turningPoint_spec_of_existsUnique {F : ℝ → ℝ} {h : ℝ}
    (hex : ∃! x : ℝ, 0 < x ∧ F x = h) :
    0 < turningPoint F h ∧ F (turningPoint F h) = h := by
  classical
  have h1 : ∃ x : ℝ, 0 < x ∧ F x = h := let ⟨x, hx, _⟩ := hex; ⟨x, hx⟩
  rw [turningPoint_def]; simp only [h1, ↓reduceDIte]; exact Classical.choose_spec h1

/-- Outer-boundary semilinear period bounds (`\label{LEMOB}`, Ding–Huang–Zanolin): if
`g : ℝ → ℝ` is locally Lipschitz (`G' = g`, `G(0) = 0`), satisfies the strict sign condition
`x * g(x) > 0` for all `x ≠ 0`, and satisfies
`0 < liminf_{|x|→∞} g(x)/x ≤ limsup_{|x|→∞} g(x)/x < +∞`, then every energy level `h > 0`
admits unique left/right turning points `x_lo(h) < 0 < x_hi(h)` and the period function satisfies
`0 < liminf_{h→+∞} T(h) ≤ limsup_{h→+∞} T(h) < +∞`. -/
theorem semilinear_period_liminf_pos_limsup_lt_top {g G : ℝ → ℝ}
    (hg_lip : LocallyLipschitz g) (hG0 : G 0 = 0) (hG : ∀ x : ℝ, HasDerivAt G (g x) x)
    (hsign : ∀ x : ℝ, x ≠ 0 → 0 < x * g x)
    (hliminf : (0 : EReal) < Filter.liminf (fun x : ℝ ↦ ((g x / x : ℝ) : EReal))
      (Bornology.cobounded ℝ))
    (hlimsup : Filter.limsup (fun x : ℝ ↦ ((g x / x : ℝ) : EReal))
      (Bornology.cobounded ℝ) < ⊤) :
    let x_lo : ℝ → ℝ := fun h ↦ -turningPoint (fun x ↦ G (-x)) h
    let x_hi : ℝ → ℝ := turningPoint G
    (∀ h : ℝ, 0 < h → x_lo h < 0 ∧ 0 < x_hi h ∧ G (x_lo h) = h ∧ G (x_hi h) = h) ∧
      (0 : EReal) < Filter.liminf
        (fun h : ℝ ↦ ((ODE.hamiltonianPeriod G h (x_lo h) (x_hi h) : ℝ) : EReal)) atTop ∧
      Filter.liminf
        (fun h : ℝ ↦ ((ODE.hamiltonianPeriod G h (x_lo h) (x_hi h) : ℝ) : EReal)) atTop ≤
      Filter.limsup
        (fun h : ℝ ↦ ((ODE.hamiltonianPeriod G h (x_lo h) (x_hi h) : ℝ) : EReal)) atTop ∧
      Filter.limsup
        (fun h : ℝ ↦ ((ODE.hamiltonianPeriod G h (x_lo h) (x_hi h) : ℝ) : EReal)) atTop < ⊤ := by
  let x_lo : ℝ → ℝ := fun h ↦ -turningPoint (fun x ↦ G (-x)) h
  let x_hi : ℝ → ℝ := turningPoint G
  let q := Real.sqrt
  have hg_cont : Continuous g := hg_lip.continuous
  have hG_cont : Continuous G := continuous_iff_continuousAt.mpr fun x ↦ (hG x).continuousAt
  have hg_pos : ∀ x : ℝ, 0 < x → 0 < g x := fun x hx ↦ pos_of_mul_pos_right (hsign x hx.ne') hx.le
  have hg_neg : ∀ x : ℝ, x < 0 → g x < 0 := fun x hx ↦ neg_of_mul_pos_right (hsign x hx.ne) hx.le
  have hG_mono_pos : StrictMonoOn G (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) hG_cont.continuousOn fun x hx ↦ by
      rw [interior_Ici] at hx; rw [(hG x).deriv]; exact hg_pos x hx
  have hG_anti_neg : StrictAntiOn G (Iic 0) :=
    strictAntiOn_of_deriv_neg (convex_Iic 0) hG_cont.continuousOn fun x hx ↦ by
      rw [interior_Iic] at hx; rw [(hG x).deriv]; exact hg_neg x hx
  obtain ⟨m, hm0, hm_lt⟩ := EReal.exists_between_coe_real hliminf
  obtain ⟨M, hM_lt, _⟩ := EReal.exists_between_coe_real hlimsup
  have hm : 0 < m := EReal.coe_pos.mp hm0
  obtain ⟨R₀, _, hR₀⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : ℝ)).eventually_iff.mp
    ((Filter.eventually_lt_of_lt_liminf hm_lt).and (Filter.eventually_lt_of_limsup_lt hM_lt))
  let R := max R₀ 0 + 1
  have hR : 0 < R := by positivity
  have hratio : ∀ x : ℝ, R ≤ |x| → m < g x / x ∧ g x / x < M := fun x hx ↦ by
    have hmem : x ∈ (Metric.closedBall (0 : ℝ) R₀)ᶜ := by
      rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le]
      exact lt_of_lt_of_le (lt_of_le_of_lt (le_max_left R₀ 0) (lt_add_one _)) hx
    obtain ⟨h1, h2⟩ := hR₀ hmem; exact ⟨EReal.coe_lt_coe_iff.mp h1, EReal.coe_lt_coe_iff.mp h2⟩
  have hmM : m ≤ M := by have hr := hratio R (by rw [abs_of_pos hR]); linarith [hr.1, hr.2]
  have hlin_pos : ∀ t : ℝ, R ≤ t → m * t ≤ g t ∧ g t ≤ M * t := fun t ht ↦ by
    have ht_pos : 0 < t := lt_of_lt_of_le hR ht; have hr := hratio t (by rwa [abs_of_pos ht_pos])
    exact ⟨((lt_div_iff₀ ht_pos).mp hr.1).le, ((div_lt_iff₀ ht_pos).mp hr.2).le⟩
  have hlin_neg : ∀ t : ℝ, R ≤ t → m * t ≤ -g (-t) ∧ -g (-t) ≤ M * t := fun t ht ↦ by
    have ht_pos : 0 < t := lt_of_lt_of_le hR ht
    have hr := hratio (-t) (by rw [abs_neg, abs_of_pos ht_pos]; exact ht)
    rw [show g (-t) / (-t) = -g (-t) / t by ring] at hr
    exact ⟨((lt_div_iff₀ ht_pos).mp hr.1).le, ((div_lt_iff₀ ht_pos).mp hr.2).le⟩
  have hG_tend_pos : Tendsto G atTop atTop := by
    have hlow : ∀ x : ℝ, R ≤ x → G R + (m / 2) * (x ^ 2 - R ^ 2) ≤ G x := fun x hx ↦ by
      have hq := quadratic_energy_diff_bounds hx hg_cont.continuousOn (fun t _ ↦ hG t)
        fun t ht ↦ hlin_pos t ht.1
      linarith
    have ht : Tendsto (fun x : ℝ ↦ G R + (m / 2) * (x ^ 2 - R ^ 2)) atTop atTop :=
      tendsto_const_nhds.add_atTop (Tendsto.const_mul_atTop (half_pos hm)
        ((tendsto_pow_atTop (by decide : 2 ≠ 0)).atTop_add tendsto_const_nhds))
    exact tendsto_atTop_mono' atTop (eventually_ge_atTop R |>.mono hlow) ht
  have hG_tend_neg : Tendsto (fun x ↦ G (-x)) atTop atTop := by
    have hg_neg_cont : Continuous (fun x ↦ -g (-x)) :=
      continuous_neg.comp (hg_cont.comp continuous_neg)
    have hG_neg_deriv : ∀ x : ℝ, HasDerivAt (fun u ↦ G (-u)) (-g (-x)) x := fun x ↦
      ((hG (-x)).comp x (hasDerivAt_neg x)).congr_deriv (by ring)
    have hlow : ∀ x : ℝ, R ≤ x → G (-R) + (m / 2) * (x ^ 2 - R ^ 2) ≤ G (-x) := fun x hx ↦ by
      have hq := quadratic_energy_diff_bounds hx hg_neg_cont.continuousOn
        (fun t _ ↦ hG_neg_deriv t) fun t ht ↦ hlin_neg t ht.1
      linarith
    have ht : Tendsto (fun x : ℝ ↦ G (-R) + (m / 2) * (x ^ 2 - R ^ 2)) atTop atTop :=
      tendsto_const_nhds.add_atTop (Tendsto.const_mul_atTop (half_pos hm)
        ((tendsto_pow_atTop (by decide : 2 ≠ 0)).atTop_add tendsto_const_nhds))
    exact tendsto_atTop_mono' atTop (eventually_ge_atTop R |>.mono hlow) ht
  have hturn_all : ∀ h : ℝ, 0 < h → x_lo h < 0 ∧ 0 < x_hi h ∧ G (x_lo h) = h ∧ G (x_hi h) = h := by
    intro h hh
    have hex_hi := existsUnique_turningPoint_of_quad_growth hG0 hG hg_pos hG_tend_pos hh
    have hex_lo := existsUnique_turningPoint_of_quad_growth (F := fun x ↦ G (-x))
      (f := fun x ↦ -g (-x)) (by simpa using hG0)
      (fun x ↦ ((hG (-x)).comp x (hasDerivAt_neg x)).congr_deriv (by ring))
      (fun x hx ↦ neg_pos.mpr (hg_neg (-x) (neg_lt_zero.mpr hx))) hG_tend_neg hh
    obtain ⟨hhi_pos, hhi_eq⟩ := turningPoint_spec_of_existsUnique hex_hi
    obtain ⟨hlo_pos, hlo_eq⟩ := turningPoint_spec_of_existsUnique hex_lo
    exact ⟨neg_lt_zero.mpr hlo_pos, hhi_pos, hlo_eq, hhi_eq⟩
  have hG2R_pos : 0 < G (2 * R) - G R := by
    have hq := quadratic_energy_diff_bounds (by linarith : R ≤ 2 * R) hg_cont.continuousOn
      (fun t _ ↦ hG t) fun t ht ↦ hlin_pos t ht.1
    nlinarith [sq_pos_of_pos hR]
  have hGm2R_pos : 0 < G (-(2 * R)) - G (-R) := by
    have hg_neg_cont : Continuous (fun x ↦ -g (-x)) :=
      continuous_neg.comp (hg_cont.comp continuous_neg)
    have hG_neg_deriv : ∀ x : ℝ, HasDerivAt (fun u ↦ G (-u)) (-g (-x)) x := fun x ↦
      ((hG (-x)).comp x (hasDerivAt_neg x)).congr_deriv (by ring)
    have hq := quadratic_energy_diff_bounds (G := fun x ↦ G (-x)) (by linarith : R ≤ 2 * R)
      hg_neg_cont.continuousOn (fun x _ ↦ hG_neg_deriv x) fun t ht ↦ hlin_neg t ht.1
    nlinarith [sq_pos_of_pos hR]
  let H₀ := max (G (2 * R)) (G (-(2 * R))) + 1
  let D₀ := min (G (2 * R) - G R) (G (-(2 * R)) - G (-R))
  let L := 2 * q 2 * ((q (M / 2))⁻¹ * (Real.pi / 2 - 1 / q 3))
  let U := 2 * q 2 * (R * (q D₀)⁻¹ + (q (m / 2))⁻¹ * (Real.pi / 2))
  have hL_pos : 0 < L := by
    have hM_pos : 0 < M := lt_of_lt_of_le hm hmM
    have hsq3 : (1 : ℝ) < q 3 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    have h1 : 1 / q 3 < 1 := (div_lt_one (Real.sqrt_pos.mpr (by norm_num))).mpr hsq3
    have hpi_gt : 1 / q 3 < Real.pi / 2 := by linarith [Real.two_le_pi]
    dsimp only [L, q]; positivity
  have hev_per : ∀ᶠ h in atTop,
      L ≤ ODE.hamiltonianPeriod G h (x_lo h) (x_hi h) ∧
        ODE.hamiltonianPeriod G h (x_lo h) (x_hi h) ≤ U := by
    filter_upwards [eventually_gt_atTop (max H₀ 0)] with h hh_max
    have hh : H₀ < h := lt_of_le_of_lt (le_max_left _ _) hh_max
    have hh_pos : 0 < h := lt_of_le_of_lt (le_max_right _ _) hh_max
    obtain ⟨hlo, hhi, hGlo, hGhi⟩ := hturn_all h hh_pos
    have h2R_le_hi : 2 * R ≤ x_hi h := by
      by_contra hlt; push Not at hlt
      have := hG_mono_pos hhi.le (by linarith : 0 ≤ 2 * R) hlt
      linarith [le_max_left (G (2 * R)) (G (-(2 * R)))]
    have h2R_le_neg_lo : 2 * R ≤ -x_lo h := by
      by_contra hlt; push Not at hlt
      have := hG_anti_neg (by linarith : -(2 * R) ≤ 0) hlo.le (by linarith)
      linarith [le_max_right (G (2 * R)) (G (-(2 * R)))]
    have hh_sub_GR : G (2 * R) - G R ≤ h - G R := by
      linarith [le_max_left (G (2 * R)) (G (-(2 * R)))]
    have hh_sub_GmR : G (-(2 * R)) - G (-R) ≤ h - G (-R) := by
      linarith [le_max_right (G (2 * R)) (G (-(2 * R)))]
    have hright := right_half_integral_bounds hg_cont hG hg_pos hR hm hmM hlin_pos
      h2R_le_hi hGhi (lt_of_lt_of_le hG2R_pos hh_sub_GR)
    have hleft := right_half_integral_bounds (g := fun x ↦ -g (-x)) (G := fun x ↦ G (-x))
      (continuous_neg.comp (hg_cont.comp continuous_neg))
      (fun x ↦ ((hG (-x)).comp x (hasDerivAt_neg x)).congr_deriv (by ring))
      (fun x hx ↦ neg_pos.mpr (hg_neg (-x) (neg_lt_zero.mpr hx)))
      hR hm hmM hlin_neg h2R_le_neg_lo (by simp [hGlo]) (lt_of_lt_of_le hGm2R_pos hh_sub_GmR)
    have hper_eq : ODE.hamiltonianPeriod G h (x_lo h) (x_hi h) =
        q 2 * ((∫ x in (0 : ℝ)..(-x_lo h), (q (h - G (-x)))⁻¹) +
          (∫ x in (0 : ℝ)..(x_hi h), (q (h - G x))⁻¹)) := by
      have hint_all := ODE.intervalIntegrable_inv_sqrt_two_turning
        (Q := fun x ↦ -g x) (U := fun x ↦ 2 * G x) (E := 2 * h)
        (y := x_lo h) (z := x_hi h) (by linarith)
        (fun x ↦ ((hG x).const_mul 2).congr_deriv (by ring))
        (fun x hx ↦ by
          rcases lt_trichotomy x 0 with hx0 | rfl | hx0
          · have := hG_anti_neg hlo.le hx0.le hx.1; linarith
          · rw [hG0]; have := hG_mono_pos le_rfl hhi.le hhi; linarith
          · have := hG_mono_pos hx0.le hhi.le hx.2; linarith)
        (by linarith) (by linarith) (by linarith [hg_neg (x_lo h) hlo])
        (by linarith [hg_pos (x_hi h) hhi])
      have hint1 := hint_all.mono_set
        (uIcc_subset_uIcc_left (by rw [uIcc_of_le (by linarith)]; exact ⟨hlo.le, hhi.le⟩))
      have hint2 := hint_all.mono_set
        (uIcc_subset_uIcc_right (by rw [uIcc_of_le (by linarith)]; exact ⟨hlo.le, hhi.le⟩))
      rw [ODE.hamiltonianPeriod_eq_two_mul_quadratureTime,
        ← ODE.quadratureTime_add hint1 hint2, ODE.quadratureTime_def, ODE.quadratureTime_def]
      have hneg_sub : (∫ u in (x_lo h)..0, (q (2 * h - 2 * G u))⁻¹) =
          ∫ x in (0 : ℝ)..(-x_lo h), (q (2 * h - 2 * G (-x)))⁻¹ := by
        simpa [neg_zero] using intervalIntegral.integral_comp_neg
          (fun u ↦ (q (2 * h - 2 * G (-u)))⁻¹) (a := x_lo h) (b := 0)
      have hscale (F : ℝ → ℝ) (b : ℝ) : (∫ x in (0 : ℝ)..b, (q (2 * h - 2 * F x))⁻¹) =
          (q 2)⁻¹ * ∫ x in (0 : ℝ)..b, (q (h - F x))⁻¹ := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        dsimp only [q]
        rw [show 2 * h - 2 * F x = 2 * (h - F x) by ring, Real.sqrt_mul two_pos.le, mul_inv]
      rw [hneg_sub, hscale G (x_hi h), hscale (fun x ↦ G (-x)) (-x_lo h), ← mul_add, ← mul_assoc]
      congr 1; dsimp only [q]; have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt two_pos.le
      field_simp [h2ne]; linarith
    have hD0_pos : 0 < D₀ := lt_min hG2R_pos hGm2R_pos
    have hinv_le1 : (q (h - G R))⁻¹ ≤ (q D₀)⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr hD0_pos) (Real.sqrt_le_sqrt ((min_le_left _ _).trans hh_sub_GR))
    have hinv_le2 : (q (h - G (-R)))⁻¹ ≤ (q D₀)⁻¹ := inv_anti₀ (Real.sqrt_pos.mpr hD0_pos)
      (Real.sqrt_le_sqrt ((min_le_right _ _).trans hh_sub_GmR))
    rw [hper_eq]; refine ⟨by dsimp only [L]; nlinarith [Real.sqrt_nonneg 2, hleft.1, hright.1], ?_⟩
    have hsum_le : (∫ x in (0 : ℝ)..(-x_lo h), (q (h - G (-x)))⁻¹) +
        (∫ x in (0 : ℝ)..(x_hi h), (q (h - G x))⁻¹) ≤
        2 * (R * (q D₀)⁻¹ + (q (m / 2))⁻¹ * (Real.pi / 2)) := by
      nlinarith [hleft.2, hright.2, hR, hinv_le1, hinv_le2]
    dsimp only [U]; nlinarith [Real.sqrt_nonneg 2, hsum_le]
  exact ⟨hturn_all,
    (EReal.coe_pos.mpr hL_pos).trans_le (Filter.le_liminf_of_le (by isBoundedDefault)
      (hev_per.mono fun _ h ↦ EReal.coe_le_coe_iff.mpr h.1)),
    Filter.liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault),
    (Filter.limsup_le_of_le (by isBoundedDefault)
      (hev_per.mono fun _ h ↦ EReal.coe_le_coe_iff.mpr h.2)).trans_lt (EReal.coe_lt_top U)⟩

private lemma locallyLipschitz_potentialSystemForce (lam : ℝ) :
    LocallyLipschitz (potentialSystemForce lam) := by
  let K : NNReal := ⟨1 + |lam|, by positivity⟩
  have hstep : ∀ a b : ℝ, a < b →
      |potentialSystemForce lam b - potentialSystemForce lam a| ≤ (K : ℝ) * (b - a) := by
    intro a b hab
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (potentialSystemForce lam)
      (fun u ↦ 1 + lam * Real.cos u) hab
      (continuous_id.add (continuous_const.mul Real.continuous_sin)).continuousOn
      fun u _ ↦ hasDerivAt_potentialSystemForce lam u
    have hdiff : potentialSystemForce lam b - potentialSystemForce lam a =
        (1 + lam * Real.cos c) * (b - a) := (div_eq_iff (sub_ne_zero.mpr hab.ne')).mp hc.symm
    have habs : |1 + lam * Real.cos c| ≤ (K : ℝ) := by
      calc |1 + lam * Real.cos c| ≤ |1| + |lam * Real.cos c| := abs_add_le _ _
        _ = 1 + |lam| * |Real.cos c| := by rw [abs_one, abs_mul]
        _ ≤ 1 + |lam| * 1 := by gcongr; exact Real.abs_cos_le_one c
        _ = (K : ℝ) := by change 1 + |lam| * 1 = 1 + |lam|; ring
    rw [hdiff, abs_mul, abs_of_pos (sub_pos.mpr hab)]
    exact mul_le_mul_of_nonneg_right habs (sub_pos.mpr hab).le
  refine (LipschitzWith.of_dist_le_mul (K := K) fun x y ↦ ?_).locallyLipschitz
  rw [Real.dist_eq, Real.dist_eq]; rcases lt_trichotomy x y with hlt | rfl | hgt
  · rw [abs_sub_comm (potentialSystemForce lam x) (potentialSystemForce lam y),
      abs_sub_comm x y, abs_of_pos (sub_pos.mpr hlt)]
    exact hstep x y hlt
  · simp
  · rw [abs_of_pos (sub_pos.mpr hgt)]; exact hstep y x hgt

/-- Specialization of the outer-boundary semilinear bounds to
`g_λ(x) = x + λ sin x` for every `λ ∈ IsGlobalPotentialParam`:
`0 < liminf_{h→+∞} T(h) ≤ limsup_{h→+∞} T(h) < +∞`. -/
theorem semilinear_potentialSystemPeriod_bounds {lam : ℝ} (hlam : IsGlobalPotentialParam lam) :
    (0 : EReal) < Filter.liminf
        (fun h : ℝ ↦ ((evenCenterPeriod (potentialSystemEnergy lam) h : ℝ) : EReal)) atTop ∧
      Filter.liminf
        (fun h : ℝ ↦ ((evenCenterPeriod (potentialSystemEnergy lam) h : ℝ) : EReal)) atTop ≤
      Filter.limsup
        (fun h : ℝ ↦ ((evenCenterPeriod (potentialSystemEnergy lam) h : ℝ) : EReal)) atTop ∧
      Filter.limsup
        (fun h : ℝ ↦ ((evenCenterPeriod (potentialSystemEnergy lam) h : ℝ) : EReal)) atTop < ⊤ := by
  have hc := isGlobalEvenCenter_potentialSystem hlam
  have hsign : ∀ x : ℝ, x ≠ 0 → 0 < x * potentialSystemForce lam x := fun x hx ↦ by
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · have hpos := hlam (-x) (neg_pos.mpr hlt)
      have hodd := hc.odd_force (-x); rw [neg_neg] at hodd; nlinarith
    · exact mul_pos hgt (hlam x hgt)
  have hcob_bnd : ∀ᶠ x : ℝ in Bornology.cobounded ℝ,
      ((1 / 2 : ℝ) : EReal) ≤ ((potentialSystemForce lam x / x : ℝ) : EReal) ∧
        ((potentialSystemForce lam x / x : ℝ) : EReal) ≤ ((3 / 2 : ℝ) : EReal) := by
    refine (Metric.hasBasis_cobounded_compl_closedBall (0 : ℝ)).eventually_iff.mpr
      ⟨2 * (|lam| + 1), trivial, fun x hx ↦ ?_⟩
    rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at hx
    have hx_ne : x ≠ 0 := abs_pos.mp (lt_of_le_of_lt (by positivity) hx)
    have hdiv : potentialSystemForce lam x / x = 1 + lam * Real.sin x / x := by
      rw [potentialSystemForce_apply]; field_simp [hx_ne]
    have habs : |lam * Real.sin x / x| ≤ 1 / 2 := by
      rw [abs_div, abs_mul]
      calc |lam| * |Real.sin x| / |x| ≤ |lam| * 1 / (2 * (|lam| + 1)) := by
            gcongr; exact Real.abs_sin_le_one x
        _ ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [abs_nonneg lam]
    rw [hdiv]; exact ⟨EReal.coe_le_coe_iff.mpr (by linarith [(abs_le.mp habs).1]),
      EReal.coe_le_coe_iff.mpr (by linarith [(abs_le.mp habs).2])⟩
  have hliminf : (0 : EReal) < Filter.liminf
      (fun x : ℝ ↦ ((potentialSystemForce lam x / x : ℝ) : EReal)) (Bornology.cobounded ℝ) :=
    (EReal.coe_pos.mpr (by norm_num : (0 : ℝ) < 1 / 2)).trans_le
      (Filter.le_liminf_of_le (by isBoundedDefault) (hcob_bnd.mono fun _ h ↦ h.1))
  have hlimsup : Filter.limsup
      (fun x : ℝ ↦ ((potentialSystemForce lam x / x : ℝ) : EReal)) (Bornology.cobounded ℝ) < ⊤ :=
    (Filter.limsup_le_of_le (by isBoundedDefault) (hcob_bnd.mono fun _ h ↦ h.2)).trans_lt
      (EReal.coe_lt_top (3 / 2 : ℝ))
  have hres :=
    (semilinear_period_liminf_pos_limsup_lt_top (locallyLipschitz_potentialSystemForce lam)
      hc.energy_zero hc.hasDerivAt_energy hsign hliminf hlimsup).2
  have heven : (fun x ↦ potentialSystemEnergy lam (-x)) = potentialSystemEnergy lam :=
    funext hc.even_energy
  simpa only [evenCenterPeriod_def, heven] using hres

end Papers.arxiv_2210_10245

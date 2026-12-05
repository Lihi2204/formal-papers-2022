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

public import Papers.arxiv_2210_10245.OpialMonotonicity

import PaperLib.Analysis.RadonTransform.AbelBetaKernel
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Urabe's Isochronicity Theorem

Formalization of Urabe's isochronicity theorem from Section 2
(`main.tex`, `arXiv:2210.10245v2`, lines 203–207) of Jihua Wang,
*"A potential system with infinitely many critical periods"*.

## Main declarations

* **Local Urabe isochronicity theorem**:
  `Papers.arxiv_2210_10245.urabe_linear_of_isochronous_odd`.
* **Symmetric-neighborhood Urabe isochronicity theorem**:
  `Papers.arxiv_2210_10245.urabe_linear_of_isochronous_odd_nhd`.
* **Global Urabe isochronicity theorem**:
  `Papers.arxiv_2210_10245.urabe_linear_of_isochronous_odd_global`.
* **Non-degenerate harmonic-oscillator witness**:
  `Papers.arxiv_2210_10245.urabe_harmonicOscillator_witness`.

## Source correspondence

- Compiled source `main.tex` (`arXiv:2210.10245v2`):
  - `\label{URABE}` (lines 203–207, Urabe's isochronicity theorem for odd potential systems):
    `urabe_linear_of_isochronous_odd`, `urabe_linear_of_isochronous_odd_nhd`,
    `urabe_linear_of_isochronous_odd_global`, `urabe_harmonicOscillator_witness`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2210_10245

/-! ### Urabe's isochronicity theorem -/

private lemma chiconeInv_pos_eq_of_signs {g G : ℝ → ℝ} {v_lo v_hi E z : ℝ}
    (hlo : v_lo < 0) (hhi : 0 < v_hi) (hG0 : G 0 = 0)
    (hG : ∀ x ∈ Ioo v_lo v_hi, HasDerivAt G (g x) x)
    (hpos : ∀ x ∈ Ioo 0 v_hi, 0 < g x)
    (hz : z ∈ Ioo 0 v_hi) (hzE : G z = E) :
    ODE.chiconeInv G v_lo v_hi 0 (Real.sqrt E) = z := by
  classical
  have hG_cont : ContinuousOn G (Ioo v_lo v_hi) :=
    fun x hx ↦ (hG x hx).continuousAt.continuousWithinAt
  have hG_mono : StrictMonoOn G (Ico 0 v_hi) :=
    strictMonoOn_of_deriv_pos (convex_Ico 0 v_hi)
      (hG_cont.mono fun x hx ↦ ⟨hlo.trans_le hx.1, hx.2⟩) fun x hx ↦ by
        rw [interior_Ico] at hx; rw [(hG x ⟨hlo.trans hx.1, hx.2⟩).deriv]; exact hpos x hx
  have hE_pos : 0 < E := by
    rw [← hzE, ← hG0]; exact hG_mono ⟨le_rfl, hhi⟩ ⟨hz.1.le, hz.2⟩ hz.1
  have hz_mem : z ∈ Ioo v_lo v_hi := ⟨hlo.trans hz.1, hz.2⟩
  have hz_coord : ODE.chiconeCoord G 0 z = Real.sqrt E := by
    rw [ODE.chiconeCoord_apply, ite_eq_right_iff.mpr (fun h ↦ by linarith [hz.1]), hzE]
  have hex : ∃ v ∈ Ioo v_lo v_hi, ODE.chiconeCoord G 0 v = Real.sqrt E := ⟨z, hz_mem, hz_coord⟩
  rw [ODE.chiconeInv_def]
  split_ifs
  set w := Classical.choose hex
  obtain ⟨hw_mem, hw_coord⟩ := Classical.choose_spec hex
  have hw_pos : 0 < w := by
    by_contra hw_le; push Not at hw_le
    rcases lt_or_eq_of_le hw_le with hw_lt | hw_eq
    · rw [ODE.chiconeCoord_apply, ite_eq_left_iff.mpr (fun h ↦ by linarith)] at hw_coord
      have hsr : 0 < Real.sqrt E := Real.sqrt_pos.mpr hE_pos
      linarith [Real.sqrt_nonneg (G w)]
    · have h0 : Classical.choose hex = 0 := hw_eq
      rw [h0, ODE.chiconeCoord_apply, ite_eq_right_iff.mpr (fun h ↦ by linarith), hG0,
        Real.sqrt_zero] at hw_coord
      exact (Real.sqrt_pos.mpr hE_pos).ne' hw_coord.symm
  rw [ODE.chiconeCoord_apply, ite_eq_right_iff.mpr (fun h ↦ by linarith)] at hw_coord
  have hGw_pos : 0 < G w := by
    rw [← hG0]; exact hG_mono ⟨le_rfl, hhi⟩ ⟨hw_pos.le, hw_mem.2⟩ hw_pos
  have hGw : G w = E := (Real.sqrt_inj hGw_pos.le hE_pos.le).mp hw_coord
  exact hG_mono.injOn ⟨hw_pos.le, hw_mem.2⟩ ⟨hz.1.le, hz.2⟩ (hGw.trans hzE.symm)

private lemma chiconeInv_neg_eq_of_signs {g G : ℝ → ℝ} {v_lo v_hi E y : ℝ}
    (hlo : v_lo < 0) (hhi : 0 < v_hi) (hG0 : G 0 = 0)
    (hG : ∀ x ∈ Ioo v_lo v_hi, HasDerivAt G (g x) x)
    (hneg : ∀ x ∈ Ioo v_lo 0, g x < 0)
    (hy : y ∈ Ioo v_lo 0) (hyE : G y = E) :
    ODE.chiconeInv G v_lo v_hi 0 (-Real.sqrt E) = y := by
  classical
  have hG_cont : ContinuousOn G (Ioo v_lo v_hi) :=
    fun x hx ↦ (hG x hx).continuousAt.continuousWithinAt
  have hG_anti : StrictAntiOn G (Ioc v_lo 0) :=
    strictAntiOn_of_deriv_neg (convex_Ioc v_lo 0)
      (hG_cont.mono fun x hx ↦ ⟨hx.1, hx.2.trans_lt hhi⟩) fun x hx ↦ by
        rw [interior_Ioc] at hx; rw [(hG x ⟨hx.1, hx.2.trans hhi⟩).deriv]; exact hneg x hx
  have hE_pos : 0 < E := by
    rw [← hyE, ← hG0]; exact hG_anti ⟨hy.1, hy.2.le⟩ ⟨hlo, le_rfl⟩ hy.2
  have hy_mem : y ∈ Ioo v_lo v_hi := ⟨hy.1, hy.2.trans hhi⟩
  have hy_coord : ODE.chiconeCoord G 0 y = -Real.sqrt E := by
    rw [ODE.chiconeCoord_apply, ite_eq_left_iff.mpr (fun h ↦ by linarith [hy.2]), hyE]
  have hex : ∃ v ∈ Ioo v_lo v_hi, ODE.chiconeCoord G 0 v = -Real.sqrt E := ⟨y, hy_mem, hy_coord⟩
  rw [ODE.chiconeInv_def]
  split_ifs
  set w := Classical.choose hex
  obtain ⟨hw_mem, hw_coord⟩ := Classical.choose_spec hex
  have hw_neg : w < 0 := by
    by_contra hw_ge; push Not at hw_ge
    rw [ODE.chiconeCoord_apply, ite_eq_right_iff.mpr (fun h ↦ by linarith)] at hw_coord
    have hsr : 0 < Real.sqrt E := Real.sqrt_pos.mpr hE_pos
    linarith [Real.sqrt_nonneg (G w)]
  rw [ODE.chiconeCoord_apply, ite_eq_left_iff.mpr (fun h ↦ by linarith)] at hw_coord
  have hGw_pos : 0 < G w := by
    rw [← hG0]; exact hG_anti ⟨hw_mem.1, hw_neg.le⟩ ⟨hlo, le_rfl⟩ hw_neg
  have hGw : G w = E := (Real.sqrt_inj hGw_pos.le hE_pos.le).mp (neg_inj.mp hw_coord)
  exact hG_anti.injOn ⟨hw_mem.1, hw_neg.le⟩ ⟨hy.1, hy.2.le⟩ (hGw.trans hyE.symm)

private lemma even_on_Ioo_of_hasDerivAt_odd {g G : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hg_odd : ∀ x : ℝ, g (-x) = -g x) (hG : ∀ x ∈ Ioo (-r) r, HasDerivAt G (g x) x) :
    ∀ x ∈ Ioo (-r) r, G (-x) = G x := by
  let f : ℝ → ℝ := fun u ↦ G (-u) - G u
  have hd0 : ∀ x ∈ Ioo (-r) r, HasDerivAt f 0 x := fun x hx ↦ by
    have h1 : HasDerivAt (fun u ↦ G (-u)) (-g (-x)) x :=
      ((hG (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩).comp x
        (hasDerivAt_neg x)).congr_deriv (by ring)
    exact (h1.sub (hG x hx)).congr_deriv (by rw [hg_odd x]; ring)
  have hfc : ContinuousOn f (Ioo (-r) r) :=
    fun x hx ↦ (hd0 x hx).continuousAt.continuousWithinAt
  have hdiff_int : DifferentiableOn ℝ f (interior (Ioo (-r) r)) := fun x hx ↦ by
    rw [interior_Ioo] at hx; exact (hd0 x hx).differentiableAt.differentiableWithinAt
  have hmon := monotoneOn_of_deriv_nonneg (convex_Ioo (-r) r) hfc hdiff_int fun x hx ↦ by
    rw [interior_Ioo] at hx; rw [(hd0 x hx).deriv]
  have hant := antitoneOn_of_deriv_nonpos (convex_Ioo (-r) r) hfc hdiff_int fun x hx ↦ by
    rw [interior_Ioo] at hx; rw [(hd0 x hx).deriv]
  have h0r : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.mpr hr, hr⟩
  intro x hx
  have hfx0 : f x = f 0 := by
    rcases le_total x 0 with hle | hge
    · exact le_antisymm (hmon hx h0r hle) (hant hx h0r hle)
    · exact le_antisymm (hant h0r hx hge) (hmon h0r hx hge)
  dsimp only [f] at hfx0
  simp only [neg_zero, sub_self] at hfx0
  linarith

private lemma integral_inv_sqrt_one_sub_eq_two :
    (∫ s in (0 : ℝ)..1, (Real.sqrt (1 - s))⁻¹) = 2 := by
  have hcomp := intervalIntegral.integral_comp_sub_left
    (fun u : ℝ ↦ (Real.sqrt u)⁻¹) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
  simp only [sub_zero, sub_self] at hcomp
  rw [hcomp]
  have hcongr : (∫ u in (0 : ℝ)..1, (Real.sqrt u)⁻¹) =
      ∫ u in (0 : ℝ)..1, u ^ (-(1 / 2 : ℝ)) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le zero_le_one] at hu
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hu.1]
  rw [hcongr, integral_rpow (Or.inl (by norm_num))]
  norm_num

private lemma urabe_on_ball_of_isGlobalEvenCenter {g G : ℝ → ℝ}
    (hc : IsGlobalEvenCenter g G) (hg_cont : Continuous g) {b E₀ T₀ : ℝ}
    (hb : 0 < b) (hGb : G b ≤ E₀) (hiso : ∀ E ∈ Ioo 0 E₀, evenCenterPeriod G E = T₀) :
    0 < deriv g 0 ∧ T₀ = 2 * Real.pi / Real.sqrt (deriv g 0) ∧
      ∀ x ∈ Ioo (-b) b, g x = deriv g 0 * x := by
  have hGb_pos : 0 < G b := hc.energy_pos_of_ne hb.ne'
  have hT0_nn : 0 ≤ T₀ := by
    have hmem : G b / 2 ∈ Ioo 0 E₀ := ⟨half_pos hGb_pos, (half_lt_self hGb_pos).trans_le hGb⟩
    rw [← hiso (G b / 2) hmem, evenCenterPeriod_eq_two_sqrt_two_mul_integral hc hmem.1]
    exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg
      (turningPoint_pos hc hmem.1).le fun _ _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hratio_pos : ∀ x ∈ Ioo 0 b, x ^ 2 / G x = T₀ ^ 2 / (2 * Real.pi ^ 2) := by
    intro x hx
    have hGx_pos : 0 < G x := hc.energy_pos_of_ne hx.1.ne'
    have hGx_lt : G x < E₀ :=
      (hc.strictMonoOn_energy hx.1.le hb.le hx.2).trans_le hGb
    have hab := turningPoint_sq_div_eq_abel_integral hc hg_cont hGx_pos
    rw [turningPoint_eq_of_eq hc hx.1] at hab
    have hcongr : (∫ s in (0 : ℝ)..1, evenCenterPeriod G (G x * s) / Real.sqrt (1 - s)) =
        T₀ * ∫ s in (0 : ℝ)..1, (Real.sqrt (1 - s))⁻¹ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae ?_
      have hae : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [hae] with s hne hs
      rw [uIoc_of_le zero_le_one] at hs
      have hs_pos : 0 < s := lt_of_le_of_ne hs.1.le (Ne.symm hne)
      have hEs : G x * s ∈ Ioo 0 E₀ :=
        ⟨mul_pos hGx_pos hs_pos, (mul_le_of_le_one_right hGx_pos.le hs.2).trans_lt hGx_lt⟩
      rw [hiso (G x * s) hEs, div_eq_mul_inv]
    rw [hcongr, integral_inv_sqrt_one_sub_eq_two] at hab
    rw [hab]
    field_simp [Real.pi_pos.ne']
    ring
  have hT0_pos : 0 < T₀ := by
    have hb2 : b / 2 ∈ Ioo 0 b := ⟨half_pos hb, half_lt_self hb⟩
    have hrat := hratio_pos (b / 2) hb2
    have hpos_lhs : 0 < (b / 2) ^ 2 / G (b / 2) :=
      div_pos (sq_pos_of_pos hb2.1) (hc.energy_pos_of_ne hb2.1.ne')
    rw [hrat] at hpos_lhs
    have hsq_pos : 0 < T₀ ^ 2 := pos_of_mul_pos_left hpos_lhs (by positivity)
    exact lt_of_le_of_ne hT0_nn fun h0 ↦ by
      rw [← h0, sq, mul_zero] at hsq_pos
      exact lt_irrefl 0 hsq_pos
  have hG_quad : ∀ x ∈ Ioo (-b) b, G x = (2 * Real.pi ^ 2 / T₀ ^ 2) * x ^ 2 := by
    suffices hpos_x : ∀ x ∈ Ioo 0 b, G x = (2 * Real.pi ^ 2 / T₀ ^ 2) * x ^ 2 by
      intro x hx
      rcases lt_trichotomy x 0 with hlt | rfl | hgt
      · rw [← hc.even_energy x, hpos_x (-x) ⟨neg_pos.mpr hlt, by linarith [hx.1]⟩]
        ring
      · simp [hc.energy_zero]
      · exact hpos_x x ⟨hgt, hx.2⟩
    intro x hx
    have hGx_pos : 0 < G x := hc.energy_pos_of_ne hx.1.ne'
    have hrat := hratio_pos x hx
    field_simp [hGx_pos.ne', hT0_pos.ne', Real.pi_pos.ne'] at hrat ⊢
    linarith
  have hg_lin : ∀ x ∈ Ioo (-b) b, g x = (4 * Real.pi ^ 2 / T₀ ^ 2) * x := by
    intro x hx
    have hd1 := hc.hasDerivAt_energy x
    have hd2 : HasDerivAt (fun u : ℝ ↦ (2 * Real.pi ^ 2 / T₀ ^ 2) * u ^ 2)
        ((4 * Real.pi ^ 2 / T₀ ^ 2) * x) x :=
      (((hasDerivAt_id x).fun_pow 2).const_mul (2 * Real.pi ^ 2 / T₀ ^ 2)).congr_deriv
        (by simp; ring)
    exact hd1.unique (hd2.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) hG_quad))
  have hd0_at : HasDerivAt g (4 * Real.pi ^ 2 / T₀ ^ 2) 0 := by
    have h0b : (0 : ℝ) ∈ Ioo (-b) b := ⟨neg_lt_zero.mpr hb, hb⟩
    have hd_lin : HasDerivAt (fun u : ℝ ↦ (4 * Real.pi ^ 2 / T₀ ^ 2) * u)
        (4 * Real.pi ^ 2 / T₀ ^ 2) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (4 * Real.pi ^ 2 / T₀ ^ 2)
    exact hd_lin.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds h0b) hg_lin)
  have hd0 : deriv g 0 = 4 * Real.pi ^ 2 / T₀ ^ 2 := hd0_at.deriv
  have hg'_pos : 0 < deriv g 0 := by rw [hd0]; positivity
  have hT₀_eq : T₀ = 2 * Real.pi / Real.sqrt (deriv g 0) := by
    have hsq : Real.sqrt (deriv g 0) = 2 * Real.pi / T₀ := by
      rw [hd0, show 4 * Real.pi ^ 2 / T₀ ^ 2 = (2 * Real.pi / T₀) ^ 2 by ring]
      exact Real.sqrt_sq (by positivity)
    rw [hsq]
    field_simp [Real.pi_pos.ne', hT0_pos.ne']
  refine ⟨hg'_pos, hT₀_eq, fun x hx ↦ ?_⟩
  rw [hg_lin x hx, hd0]

/-- Urabe's isochronicity theorem (local form): If `g : ℝ → ℝ` is odd and
continuous on `(v_lo, v_hi)` containing `0` and its potential `G` (`G' = g`, `G(0) = 0`) forms a
well with constant period `T₀` on `(0, E_max)`, then `g'(0) > 0`, `T₀ = 2 * π / √(g'(0))`, and
`g(x) = g'(0) * x` on an open neighborhood of `0`. -/
theorem urabe_linear_of_isochronous_odd {g G : ℝ → ℝ} {v_lo v_hi E_max T₀ : ℝ}
    (hg_odd : ∀ x : ℝ, g (-x) = -g x) (hg_cont : ContinuousOn g (Ioo v_lo v_hi))
    (hlo : v_lo < 0) (hhi : 0 < v_hi) (hE_max : 0 < E_max)
    (hG0 : G 0 = 0) (hG : ∀ x ∈ Ioo v_lo v_hi, HasDerivAt G (g x) x)
    (hneg : ∀ x ∈ Ioo v_lo 0, g x < 0) (hpos : ∀ x ∈ Ioo 0 v_hi, 0 < g x)
    (hiso : ∀ E ∈ Ioo 0 E_max,
      ODE.hamiltonianPeriod G E (ODE.chiconeInv G v_lo v_hi 0 (-Real.sqrt E))
        (ODE.chiconeInv G v_lo v_hi 0 (Real.sqrt E)) = T₀) :
    0 < deriv g 0 ∧ T₀ = 2 * Real.pi / Real.sqrt (deriv g 0) ∧
      ∃ U : Set ℝ, IsOpen U ∧ 0 ∈ U ∧ U ⊆ Ioo v_lo v_hi ∧ ∀ x ∈ U, g x = deriv g 0 * x := by
  let r := min (-v_lo) v_hi / 2
  have hr : 0 < r := half_pos (lt_min (neg_pos.mpr hlo) hhi)
  have hr_sub_v : Ioo (-r) r ⊆ Ioo v_lo v_hi := fun x hx ↦ by
    dsimp only [r] at hx
    exact ⟨by linarith [hx.1, min_le_left (-v_lo) v_hi, neg_pos.mpr hlo],
      by linarith [hx.2, min_le_right (-v_lo) v_hi, hhi]⟩
  obtain ⟨δ, hδ, hδ_lt⟩ := Metric.eventually_nhds_iff.mp
    ((hG 0 ⟨hlo, hhi⟩).continuousAt.tendsto.eventually
      (by rw [hG0]; exact gt_mem_nhds hE_max))
  let b := min (r / 2) (δ / 2)
  have hb_pos : 0 < b := lt_min (half_pos hr) (half_pos hδ)
  have hb_lt_r : b < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hb_lt_δ : b < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  have hb_sub_r : Icc (-b) b ⊆ Ioo (-r) r := fun x hx ↦
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hb_sub_v : Icc (-b) b ⊆ Ioo v_lo v_hi := hb_sub_r.trans hr_sub_v
  have hGb_lt : G b < E_max :=
    hδ_lt (by rw [Real.dist_eq, sub_zero, abs_of_pos hb_pos]; exact hb_lt_δ)
  have hG_even_b : ∀ x ∈ Icc (-b) b, G (-x) = G x := fun x hx ↦
    even_on_Ioo_of_hasDerivAt_odd hr hg_odd (fun u hu ↦ hG u (hr_sub_v hu)) x (hb_sub_r hx)
  have hGb_even : G (-b) = G b := hG_even_b b ⟨by linarith, le_rfl⟩
  have hb_vhi : b < v_hi := (hb_sub_v ⟨by linarith, le_rfl⟩).2
  have hgb_pos : 0 < g b := hpos b ⟨hb_pos, hb_vhi⟩
  have hGb_pos : 0 < G b := by
    have hG_mono : StrictMonoOn G (Icc 0 b) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 b)
        (fun x hx ↦ (hG x (hb_sub_v ⟨by linarith [hx.1], hx.2⟩)).continuousAt.continuousWithinAt)
        fun x hx ↦ by
          rw [interior_Icc] at hx
          rw [(hG x (hb_sub_v ⟨by linarith [hx.1], hx.2.le⟩)).deriv]
          exact hpos x ⟨hx.1, hx.2.trans hb_vhi⟩
    rw [← hG0]
    exact hG_mono ⟨le_rfl, hb_pos.le⟩ ⟨hb_pos.le, le_rfl⟩ hb_pos
  let g_ext : ℝ → ℝ := fun x ↦
    if x < -b then g (-b) + (x + b) else if x ≤ b then g x else g b + (x - b)
  let G_ext : ℝ → ℝ := fun x ↦
    if x < -b then G (-b) + g (-b) * (x + b) + (x + b) ^ 2 / 2
    else if x ≤ b then G x
    else G b + g b * (x - b) + (x - b) ^ 2 / 2
  have hg_ext_cont : Continuous g_ext := by
    have hc1 : ContinuousOn g_ext (Iic (-b)) := by
      refine (show Continuous (fun x : ℝ ↦ g (-b) + (x + b)) by fun_prop).continuousOn.congr ?_
      intro x hx
      dsimp only [g_ext]
      split_ifs with h1 h2
      · rfl
      · have hxb : x = -b := le_antisymm hx (not_lt.mp h1)
        subst hxb
        ring
      · linarith [show x ≤ -b from hx, not_le.mp h2, hb_pos]
    have hc2 : ContinuousOn g_ext (Icc (-b) b) := by
      refine (hg_cont.mono hb_sub_v).congr ?_
      intro x hx
      dsimp only [g_ext]
      split_ifs with h1 h2
      · linarith [hx.1]
      · rfl
      · linarith [hx.2, not_le.mp h2]
    have hc3 : ContinuousOn g_ext (Ici b) := by
      refine (show Continuous (fun x : ℝ ↦ g b + (x - b)) by fun_prop).continuousOn.congr ?_
      intro x hx
      dsimp only [g_ext]
      split_ifs with h1 h2
      · linarith [show b ≤ x from hx, h1, hb_pos]
      · have hxb : x = b := le_antisymm h2 hx
        subst hxb
        ring
      · rfl
    have huniv : (Iic (-b) ∪ (Icc (-b) b ∪ Ici b) : Set ℝ) = univ := by
      ext x; rcases le_or_gt x (-b) with h1 | h1
      · exact ⟨fun _ ↦ trivial, fun _ ↦ Or.inl h1⟩
      · rcases le_or_gt x b with h2 | h2
        · exact ⟨fun _ ↦ trivial, fun _ ↦ Or.inr (Or.inl ⟨h1.le, h2⟩)⟩
        · exact ⟨fun _ ↦ trivial, fun _ ↦ Or.inr (Or.inr h2.le)⟩
    rw [← continuousOn_univ, ← huniv]
    exact hc1.union_of_isClosed (hc2.union_of_isClosed hc3 isClosed_Icc isClosed_Ici)
      isClosed_Iic (isClosed_Icc.union isClosed_Ici)
  have hG_ext_int : ∀ x : ℝ, G_ext x = ∫ t in (0 : ℝ)..x, g_ext t := by
    have hIcc : ∀ x ∈ Icc (-b) b, ∫ t in (0 : ℝ)..x, g_ext t = G x := fun x hx ↦ by
      have hsub : uIcc 0 x ⊆ Icc (-b) b :=
        (convex_Icc (-b) b).ordConnected.uIcc_subset ⟨by linarith, hb_pos.le⟩ hx
      have heq : EqOn g_ext g (uIcc 0 x) := fun t ht ↦ by
        have htb := hsub ht
        dsimp only [g_ext]
        split_ifs with h1 h2
        · linarith [htb.1]
        · rfl
        · linarith [htb.2, not_le.mp h2]
      rw [intervalIntegral.integral_congr heq]
      have hd : ∀ t ∈ uIcc 0 x, HasDerivAt G (g t) t := fun t ht ↦ hG t (hb_sub_v (hsub ht))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (hg_cont.mono (hsub.trans hb_sub_v)).intervalIntegrable, hG0, sub_zero]
    intro x
    rcases lt_or_ge x (-b) with hx_lt | hx_ge
    · have hx_lhs : G_ext x = G (-b) + g (-b) * (x + b) + (x + b) ^ 2 / 2 := by
        dsimp only [G_ext]; split_ifs <;> (try push Not at *) <;> linarith
      rw [hx_lhs]
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hg_ext_cont.intervalIntegrable 0 (-b)) (hg_ext_cont.intervalIntegrable (-b) x)]
      rw [hIcc (-b) ⟨le_rfl, by linarith⟩]
      have heq : EqOn g_ext (fun t ↦ g (-b) + (t + b)) (uIcc (-b) x) := fun t ht ↦ by
        rw [uIcc_of_ge hx_lt.le] at ht
        dsimp only [g_ext]
        split_ifs with h1 h2
        · rfl
        · have htb : t = -b := le_antisymm ht.2 (not_lt.mp h1)
          subst htb
          ring
        · linarith [ht.2, not_le.mp h2, hb_pos]
      rw [intervalIntegral.integral_congr heq]
      have hd : ∀ t ∈ uIcc (-b) x,
          HasDerivAt (fun s : ℝ ↦ g (-b) * (s + b) + (s + b) ^ 2 / 2)
            (g (-b) + (t + b)) t := fun t _ ↦ by
        have h1 : HasDerivAt (fun s : ℝ ↦ g (-b) * (s + b)) (g (-b)) t := by
          simpa using ((hasDerivAt_id t).add_const b).const_mul (g (-b))
        have h2 : HasDerivAt (fun s : ℝ ↦ (s + b) ^ 2 / 2) (t + b) t :=
          ((((hasDerivAt_id t).add_const b).fun_pow 2).div_const 2).congr_deriv (by simp)
        exact h1.add h2
      have hcont_l : Continuous (fun t : ℝ ↦ g (-b) + (t + b)) := by fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont_l.intervalIntegrable _ _)]
      ring
    · rcases le_or_gt x b with hx_le | hx_gt
      · have hx_lhs : G_ext x = G x := by
          dsimp only [G_ext]; split_ifs <;> (try push Not at *) <;> linarith
        rw [hx_lhs]
        exact (hIcc x ⟨hx_ge, hx_le⟩).symm
      · have hx_lhs : G_ext x = G b + g b * (x - b) + (x - b) ^ 2 / 2 := by
          dsimp only [G_ext]; split_ifs <;> (try push Not at *) <;> linarith
        rw [hx_lhs]
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hg_ext_cont.intervalIntegrable 0 b) (hg_ext_cont.intervalIntegrable b x)]
        rw [hIcc b ⟨by linarith, le_rfl⟩]
        have heq : EqOn g_ext (fun t ↦ g b + (t - b)) (uIcc b x) := fun t ht ↦ by
          rw [uIcc_of_le hx_gt.le] at ht
          dsimp only [g_ext]
          split_ifs with h1 h2
          · linarith [ht.1, hb_pos]
          · have htb : t = b := le_antisymm h2 ht.1
            subst htb
            ring
          · rfl
        rw [intervalIntegral.integral_congr heq]
        have hd : ∀ t ∈ uIcc b x,
            HasDerivAt (fun s : ℝ ↦ g b * (s - b) + (s - b) ^ 2 / 2)
              (g b + (t - b)) t := fun t _ ↦ by
          have h1 : HasDerivAt (fun s : ℝ ↦ g b * (s - b)) (g b) t := by
            simpa using ((hasDerivAt_id t).sub_const b).const_mul (g b)
          have h2 : HasDerivAt (fun s : ℝ ↦ (s - b) ^ 2 / 2) (t - b) t :=
            ((((hasDerivAt_id t).sub_const b).fun_pow 2).div_const 2).congr_deriv (by simp)
          exact h1.add h2
        have hcont_r : Continuous (fun t : ℝ ↦ g b + (t - b)) := by fun_prop
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont_r.intervalIntegrable _ _)]
        ring
  have hc_ext : IsGlobalEvenCenter g_ext G_ext :=
    { even_energy := fun x ↦ by
        dsimp only [G_ext]
        rcases lt_or_ge x (-b) with hx_lt | hx_ge
        · split_ifs <;>
            first | ((try push Not at *); linarith) | (rw [hGb_even, hg_odd b]; ring)
        · rcases le_or_gt x b with hx_le | hx_gt
          · split_ifs <;>
              first | ((try push Not at *); linarith) | exact hG_even_b x ⟨hx_ge, hx_le⟩
          · split_ifs <;>
              first | ((try push Not at *); linarith) | (rw [hGb_even, hg_odd b]; ring)
      energy_zero := by
        dsimp only [G_ext]
        split_ifs <;> (try push Not at *) <;> linarith
      hasDerivAt_energy := fun x ↦ by
        rw [show G_ext = fun u ↦ ∫ t in (0 : ℝ)..u, g_ext t from funext hG_ext_int]
        exact (hg_ext_cont.integral_hasStrictDerivAt 0 x).hasDerivAt
      force_pos := fun x hx ↦ by
        dsimp only [g_ext]
        split_ifs <;>
          first | ((try push Not at *); linarith) | exact hpos x ⟨hx, by linarith [hb_vhi]⟩
      tendsto_energy_atTop := by
        have hlow : ∀ x : ℝ, b + 1 ≤ x → (x + (-b)) ^ 2 / 2 ≤ G_ext x := fun x hx ↦ by
          dsimp only [G_ext]
          split_ifs <;> first | ((try push Not at *); linarith) | (
            have hm : 0 ≤ g b * (x - b) := mul_nonneg hgb_pos.le (by linarith)
            linarith [show (x - b) ^ 2 / 2 = (x + (-b)) ^ 2 / 2 by ring])
        have ht : Tendsto (fun x : ℝ ↦ (x + (-b)) ^ 2 / 2) atTop atTop :=
          ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
            (tendsto_id.atTop_add tendsto_const_nhds)).atTop_div_const zero_lt_two
        exact tendsto_atTop_mono' atTop (eventually_ge_atTop (b + 1) |>.mono hlow) ht }
  have hG_ext_eq : ∀ u ∈ Icc (-b) b, G_ext u = G u := fun u hu ↦ by
    dsimp only [G_ext]
    split_ifs <;> (try push Not at *) <;> linarith [hu.1, hu.2]
  have hiso_ext : ∀ E ∈ Ioo 0 (G b), evenCenterPeriod G_ext E = T₀ := fun E hE ↦ by
    set x := turningPoint G_ext E
    have hx_pos : 0 < x := turningPoint_pos hc_ext hE.1
    have hGx_ext : G_ext x = E := energy_turningPoint hc_ext hE.1
    have hx_lt_b : x < b := by
      by_contra hge; push Not at hge
      have hle := hc_ext.strictMonoOn_energy.monotoneOn hb_pos.le hx_pos.le hge
      rw [hG_ext_eq b ⟨by linarith, le_rfl⟩, hGx_ext] at hle
      linarith [hE.2]
    have hx_mem_b : x ∈ Icc (-b) b := ⟨by linarith, hx_lt_b.le⟩
    have hnx_mem_b : -x ∈ Icc (-b) b := ⟨by linarith, by linarith⟩
    have hGx : G x = E := (hG_ext_eq x hx_mem_b).symm.trans hGx_ext
    have hGnx : G (-x) = E := (hG_even_b x hx_mem_b).trans hGx
    have hinv_r : ODE.chiconeInv G v_lo v_hi 0 (Real.sqrt E) = x :=
      chiconeInv_pos_eq_of_signs hlo hhi hG0 hG hpos ⟨hx_pos, hx_lt_b.trans hb_vhi⟩ hGx
    have hinv_l : ODE.chiconeInv G v_lo v_hi 0 (-Real.sqrt E) = -x :=
      chiconeInv_neg_eq_of_signs hlo hhi hG0 hG hneg
        ⟨(hb_sub_v hnx_mem_b).1, neg_lt_zero.mpr hx_pos⟩ hGnx
    rw [evenCenterPeriod_apply, ODE.hamiltonianPeriod_apply]
    have hcongr : (∫ u in (-x)..x, (Real.sqrt (2 * (E - G_ext u)))⁻¹) =
        ∫ u in (-x)..x, (Real.sqrt (2 * (E - G u)))⁻¹ := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le (by linarith)] at hu
      rw [hG_ext_eq u ⟨by linarith [hu.1], by linarith [hu.2]⟩]
    rw [hcongr, ← ODE.hamiltonianPeriod_apply, ← hinv_l, ← hinv_r]
    exact hiso E ⟨hE.1, hE.2.trans hGb_lt⟩
  obtain ⟨hg'_ext_pos, hT0_eq, hlin_ext⟩ := urabe_on_ball_of_isGlobalEvenCenter hc_ext hg_ext_cont
    hb_pos (hG_ext_eq b ⟨by linarith, le_rfl⟩).le hiso_ext
  have hg_eqOn : EqOn g_ext g (Ioo (-b) b) := fun x hx ↦ by
    dsimp only [g_ext]
    split_ifs <;> (try push Not at *) <;> linarith [hx.1, hx.2]
  have hderiv_eq : deriv g_ext 0 = deriv g 0 :=
    (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hb_pos, hb_pos⟩)
      hg_eqOn).deriv_eq
  rw [hderiv_eq] at hg'_ext_pos hT0_eq hlin_ext
  refine ⟨hg'_ext_pos, hT0_eq, Ioo (-b) b, isOpen_Ioo, ⟨neg_lt_zero.mpr hb_pos, hb_pos⟩,
    fun x hx ↦ hb_sub_v ⟨hx.1.le, hx.2.le⟩, fun x hx ↦ ?_⟩
  rw [← hg_eqOn hx, hlin_ext x hx]

/-- Urabe's isochronicity theorem (symmetric neighborhood form): if `g` is odd
and continuous on `(-r, r)` (`r > 0`) with `g(x) > 0` on `(0, r)`, `G' = g`, `G(0) = 0`, and
constant period `T₀` on `(0, E_max)`, then `g'(0) > 0`, `T₀ = 2π / √(g'(0))`, and
`g(x) = g'(0) * x` on an open neighborhood of `0`. -/
theorem urabe_linear_of_isochronous_odd_nhd {g G : ℝ → ℝ} {r E_max T₀ : ℝ}
    (hg_odd : ∀ x : ℝ, g (-x) = -g x) (hg_cont : ContinuousOn g (Ioo (-r) r))
    (hr : 0 < r) (hE_max : 0 < E_max)
    (hG0 : G 0 = 0) (hG : ∀ x ∈ Ioo (-r) r, HasDerivAt G (g x) x)
    (hpos : ∀ x ∈ Ioo 0 r, 0 < g x)
    (hiso : ∀ E ∈ Ioo 0 E_max,
      ODE.hamiltonianPeriod G E (ODE.chiconeInv G (-r) r 0 (-Real.sqrt E))
        (ODE.chiconeInv G (-r) r 0 (Real.sqrt E)) = T₀) :
    0 < deriv g 0 ∧ T₀ = 2 * Real.pi / Real.sqrt (deriv g 0) ∧
      ∃ U : Set ℝ, IsOpen U ∧ 0 ∈ U ∧ U ⊆ Ioo (-r) r ∧ ∀ x ∈ U, g x = deriv g 0 * x := by
  have hneg : ∀ x ∈ Ioo (-r) 0, g x < 0 := fun x hx ↦ by
    have hp := hpos (-x) ⟨neg_pos.mpr hx.2, by linarith [hx.1]⟩
    rw [hg_odd x] at hp
    linarith
  exact urabe_linear_of_isochronous_odd hg_odd hg_cont (neg_lt_zero.mpr hr) hr hE_max
    hG0 hG hneg hpos hiso

/-- Urabe's isochronicity theorem (global form): If `(g, G)` is a global even
center with `g` continuous on `ℝ` and constant period `T₀` on `(0, ∞)`, then `g'(0) > 0`,
`T₀ = 2 * π / √(g'(0))`, and `g(x) = g'(0) * x` for all `x ∈ ℝ`. -/
theorem urabe_linear_of_isochronous_odd_global {g G : ℝ → ℝ} {T₀ : ℝ}
    (hc : IsGlobalEvenCenter g G) (hg_cont : Continuous g)
    (hiso : ∀ E ∈ Ioi (0 : ℝ), evenCenterPeriod G E = T₀) :
    0 < deriv g 0 ∧ T₀ = 2 * Real.pi / Real.sqrt (deriv g 0) ∧
      ∀ x : ℝ, g x = deriv g 0 * x := by
  obtain ⟨hg'_pos, hT₀_eq, _⟩ := urabe_on_ball_of_isGlobalEvenCenter hc hg_cont zero_lt_one le_rfl
    fun E hE ↦ hiso E hE.1
  refine ⟨hg'_pos, hT₀_eq, fun x ↦ ?_⟩
  have hb : 0 < |x| + 1 := by positivity
  obtain ⟨_, _, hlin⟩ := urabe_on_ball_of_isGlobalEvenCenter hc hg_cont hb le_rfl
    fun E hE ↦ hiso E hE.1
  exact hlin x ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩

/-- Non-degenerate unconditional witness for Urabe's theorem: the harmonic oscillator
`g(x) = 4 x`, `G(x) = 2 x^2` is a continuous global even center with constant period `π`,
`g'(0) = 4`, and `π = 2 π / √(g'(0))`. -/
theorem urabe_harmonicOscillator_witness :
    let g : ℝ → ℝ := fun x ↦ 4 * x
    let G : ℝ → ℝ := fun x ↦ 2 * x ^ 2
    IsGlobalEvenCenter g G ∧ Continuous g ∧
      (∀ E ∈ Ioi (0 : ℝ), evenCenterPeriod G E = Real.pi) ∧
      deriv g 0 = 4 ∧ Real.pi = 2 * Real.pi / Real.sqrt (deriv g 0) := by
  let g : ℝ → ℝ := fun x ↦ 4 * x
  let G : ℝ → ℝ := fun x ↦ 2 * x ^ 2
  have hc : IsGlobalEvenCenter g G :=
    { even_energy := fun x ↦ by dsimp only [G]; ring
      energy_zero := by dsimp only [G]; norm_num
      hasDerivAt_energy := fun x ↦
        (((hasDerivAt_id x).fun_pow 2).const_mul 2).congr_deriv (by simp [g]; ring)
      force_pos := fun x hx ↦ by dsimp only [g]; linarith
      tendsto_energy_atTop :=
        (tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop zero_lt_two }
  have hg_cont : Continuous g := by dsimp only [g]; fun_prop
  have hper : ∀ E ∈ Ioi (0 : ℝ), evenCenterPeriod G E = Real.pi := by
    intro E hE
    set r := Real.sqrt (E / 2)
    have hr : 0 < r := Real.sqrt_pos.mpr (div_pos hE two_pos)
    have hGr : G r = E := by dsimp only [G]; rw [Real.sq_sqrt (div_pos hE two_pos).le]; ring
    have htp : turningPoint G E = r := by rw [← hGr]; exact turningPoint_eq_of_eq hc hr
    rw [evenCenterPeriod_eq_two_sqrt_two_mul_integral hc hE, htp]
    have hcongr : (∫ x in (0 : ℝ)..r, (Real.sqrt (E - G x))⁻¹) =
        (Real.sqrt 2)⁻¹ * ∫ x in (0 : ℝ)..r, (Real.sqrt (r ^ 2 - x ^ 2))⁻¹ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      have hr2 : r ^ 2 = E / 2 := Real.sq_sqrt (div_pos hE two_pos).le
      dsimp only [G]
      rw [show E - 2 * x ^ 2 = 2 * (r ^ 2 - x ^ 2) by linarith, Real.sqrt_mul two_pos.le, mul_inv]
    rw [hcongr, MeasureTheory.integral_inv_sqrt_sub_sq hr]
    have h2ne : (Real.sqrt 2) ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    field_simp [h2ne]
  have hd4 : deriv g 0 = 4 := by
    have hd : HasDerivAt g 4 0 := by simpa [g] using (hasDerivAt_id (0 : ℝ)).const_mul 4
    exact hd.deriv
  have hpi : Real.pi = 2 * Real.pi / Real.sqrt (deriv g 0) := by
    rw [hd4, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    ring
  exact ⟨hc, hg_cont, hper, hd4, hpi⟩

end Papers.arxiv_2210_10245

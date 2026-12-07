/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhki Hosoya, "On the Fragility of the
   Basis on the Hamilton-Jacobi-Bellman Equation in Economic Dynamics", arXiv:2203.10595 (v4),
   https://arxiv.org/abs/2203.10595, DOI: https://doi.org/10.1016/j.jmateco.2024.102940.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2203_10595.Bellman
public import Papers.arxiv_2203_10595.Defs
public import Papers.arxiv_2203_10595.RegularityHelpers

import PaperLib.Analysis.Convex.ScalarSubdifferential
import PaperLib.Analysis.ODE.CauchyPeano
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Boundary Value Function Regularity for Zero Initial Consumption

Small-time Bellman optimality asymptotics (`EVAL7` at $c^*(0) = 0$) and right-derivative
evaluation when $f(x) > 0$ and optimal initial consumption vanishes (`c*(0) = 0`), supporting
interior differentiability of $\bar{V}$ in Appendix Subsection B.2 of Hosoya (`arXiv:2203.10595v4`).

## Main declarations

* `Papers.arxiv_2203_10595.eval7_zero_limit`:
  small-time capital and value difference quotient limits at $t = 0^+$ when $c^*(0) = 0$.
* `Papers.arxiv_2203_10595.rightDeriv_eq_of_cs0`:
  when $f(x) > 0$ and $c^*(0) = 0$, $D_+ \bar{V}(x) = (\rho \bar{V}(x) - u(0)) / f(x)$.

## Source correspondence

* `main.tex` (`arXiv:2203.10595v4`):
  Section 4 (`Theorem 1`), Appendix Subsection B.2.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2203_10595

section ValueDifferentiabilityBoundary

/-- When an optimal trajectory from $x > 0$ with continuous consumption satisfies $c^*(0) = 0$,
$u(0)$ is finite and $(k^*(t) - x)/t \to f(x)$, $(\bar{V}(k^*(t)) - \bar{V}(x))/t \to
\rho \bar{V}(x) - u(0)$ as $t \downarrow 0$. -/
theorem eval7_zero_limit {ρ : ℝ} {u : ℝ → EReal} {f : ℝ → ℝ}
    (hR : AssumptionR ρ) (hU : AssumptionU u) (hF : AssumptionF f)
    (hV_conc : ConcaveOn ℝ (Ioi 0) (valueFunctionReal ρ u f))
    {x : ℝ} (hx : 0 < x) {ks cs : ℝ → ℝ}
    (hopt_x : IsOptimalSolution ρ u f x ks cs)
    (hcs_cont : ContinuousOn cs (Ici 0)) (hcs0 : cs 0 = 0) :
    ∃ u₀ : ℝ, u 0 = (u₀ : EReal) ∧
      Tendsto (fun t ↦ (ks t - x) / t) (𝓝[>] 0) (𝓝 (f x)) ∧
      Tendsto (fun t ↦ (valueFunctionReal ρ u f (ks t) - valueFunctionReal ρ u f x) / t)
        (𝓝[>] 0) (𝓝 (ρ * valueFunctionReal ρ u f x - u₀)) := by
  let V := valueFunctionReal ρ u f
  let ur : ℝ → ℝ := fun c ↦ (u c).toReal
  obtain ⟨Lv_x, hLv_x⟩ :=
    (hV_conc.locallyLipschitzOn_interior.mono
      fun z (hz : z ∈ Icc (x / 2) (3 * x / 2)) ↦ by
        rw [interior_Ioi]; have hz1 : x / 2 ≤ z := hz.1; change 0 < z
        linarith [hx]).exists_lipschitzOnWith_of_compact isCompact_Icc
  have hks_cont : ContinuousOn ks (Icc 0 1) := by
    simpa only [uIcc_of_le zero_le_one] using (hopt_x.isAdmissible.k_ac zero_lt_one).continuousOn
  obtain ⟨Bk₀, hBk₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hF.continuousOn.comp hks_cont fun s hs ↦ hopt_x.isAdmissible.k_nonneg hs.1).sub
      (hcs_cont.mono fun s hs ↦ hs.1))
  let Bk : ℝ := max Bk₀ 0 + 1
  have hBk : 0 < Bk := by dsimp [Bk]; linarith [le_max_right Bk₀ 0]
  have hks_lip : ∀ t ∈ Icc 0 1, |ks t - x| ≤ Bk * t := fun t ht ↦ by
    rw [hopt_x.isAdmissible.eq_add_intervalIntegral hF ht.1, add_sub_cancel_left]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := Bk) fun s hs ↦ by
      rw [uIoc_of_le ht.1] at hs
      rw [Real.norm_eq_abs]
      exact ((hBk₀ s ⟨hs.1.le, hs.2.trans ht.2⟩).trans (le_max_left Bk₀ 0)).trans
        (by dsimp [Bk]; linarith)
    rw [sub_zero, abs_of_nonneg ht.1] at hnorm
    exact hnorm
  have hu0_ne_bot : u 0 ≠ ⊥ := by
    intro hbot
    let M : ℝ := -(|ρ * V x| + (Lv_x : ℝ) * Bk + 1) / Real.exp (-ρ) - 1
    have hM_neg : M < 0 := by
      dsimp [M]
      rw [neg_div]
      have : 0 < (|ρ * V x| + (Lv_x : ℝ) * Bk + 1) / Real.exp (-ρ) :=
        div_pos (by positivity) (Real.exp_pos _)
      linarith
    have hcomp_c : Tendsto (fun s ↦ u (cs s)) (𝓝[Ici 0] 0) (𝓝 ⊥) := by
      have h0 : ContinuousWithinAt (fun s ↦ u (cs s)) (Ici 0) 0 :=
        (hU.continuousOn (cs 0) (hopt_x.isAdmissible.c_nonneg le_rfl)).comp
          (hcs_cont 0 le_rfl) (fun s hs ↦ hopt_x.isAdmissible.c_nonneg hs)
      rw [ContinuousWithinAt, hcs0, hbot] at h0
      exact h0
    obtain ⟨δ_M, hδ_M, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp
      (hcomp_c (Iio_mem_nhds (EReal.bot_lt_coe M)))
    let t : ℝ := min (1 / 2) (min (δ_M / 2) (x / (2 * Bk)))
    have ht : 0 < t := lt_min (by norm_num) (lt_min (half_pos hδ_M) (by positivity))
    have ht_le1 : t ≤ 1 := by linarith [min_le_left (1 / 2 : ℝ) (min (δ_M / 2) (x / (2 * Bk)))]
    obtain ⟨_, hc_int_t, hbell_t⟩ := eval7_bellman_eq hF hopt_x ht
    have hkst_mem : ks t ∈ Icc (x / 2) (3 * x / 2) := by
      have h1 := abs_le.mp (hks_lip t ⟨ht.le, ht_le1⟩)
      have ht_b : Bk * t ≤ x / 2 := by
        have := (min_le_right (1 / 2 : ℝ) (min (δ_M / 2) (x / (2 * Bk)))).trans
          (min_le_right (δ_M / 2) (x / (2 * Bk)))
        rw [le_div_iff₀ (by positivity)] at this; linarith
      exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
    have hV_diff : |V (ks t) - V x| ≤ (Lv_x : ℝ) * Bk * t := by
      have hd := hLv_x.dist_le_mul (ks t) hkst_mem x ⟨by linarith, by linarith⟩
      rw [Real.dist_eq, Real.dist_eq] at hd
      calc |V (ks t) - V x| ≤ (Lv_x : ℝ) * |ks t - x| := hd
        _ ≤ (Lv_x : ℝ) * (Bk * t) :=
            mul_le_mul_of_nonneg_left (hks_lip t ⟨ht.le, ht_le1⟩) (NNReal.coe_nonneg Lv_x)
        _ = (Lv_x : ℝ) * Bk * t := by ring
    obtain ⟨vx, hvx⟩ := hopt_x.finite
    have hfin_x := finite_parts_of_discountedUtility_eq_coe
      hopt_x.isAdmissible.integralDefined hvx
    obtain ⟨_, hae_x⟩ := integrableOn_discounted_toReal_of_finite_parts
      hopt_x.isAdmissible.integralDefined.measurable hfin_x.1 hfin_x.2
    have hint_M : (∫ s in (0 : ℝ)..t, Real.exp (-ρ * s) * (u (cs s)).toReal) ≤
        t * (Real.exp (-ρ * t) * M) := by
      have h1 : (∫ s in (0 : ℝ)..t, Real.exp (-ρ * s) * (u (cs s)).toReal) ≤
          ∫ s in (0 : ℝ)..t, Real.exp (-ρ * t) * M := by
        refine intervalIntegral.integral_mono_ae_restrict ht.le hc_int_t
          intervalIntegrable_const ?_
        have hae_icc : ∀ᵐ s ∂volume.restrict (Icc 0 t), ⊥ < u (cs s) ∧ u (cs s) < ⊤ := by
          rw [ae_restrict_iff' measurableSet_Icc]
          have hne0 : ∀ᵐ s : ℝ, s ≠ 0 := by simp [ae_iff, measure_singleton]
          filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hae_x, hne0] with s hs hs0 hst
          exact hs (lt_of_le_of_ne hst.1 hs0.symm)
        filter_upwards [hae_icc, ae_restrict_mem measurableSet_Icc] with s ⟨hb, htop⟩ hs
        have hs_ball : u (cs s) ∈ Iio (M : EReal) := hδ_sub ⟨by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
          linarith [hs.2, min_le_right (1 / 2 : ℝ) (min (δ_M / 2) (x / (2 * Bk))),
            min_le_left (δ_M / 2) (x / (2 * Bk))], hs.1⟩
        have htoReal_le : (u (cs s)).toReal ≤ M := by
          cases huc : u (cs s) with
          | bot => rw [huc] at hb; simp at hb
          | top => rw [huc] at htop; simp at htop
          | coe r =>
            rw [huc, mem_Iio, EReal.coe_lt_coe_iff] at hs_ball
            simpa using hs_ball.le
        have hexp_ge : Real.exp (-ρ * t) ≤ Real.exp (-ρ * s) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hs.2 (neg_nonpos.mpr hR.le))
        calc Real.exp (-ρ * s) * (u (cs s)).toReal
            ≤ Real.exp (-ρ * s) * M := mul_le_mul_of_nonneg_left htoReal_le (Real.exp_nonneg _)
          _ ≤ Real.exp (-ρ * t) * M := mul_le_mul_of_nonpos_right hexp_ge hM_neg.le
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
      exact h1
    have hV_up : V (ks t) ≤ V x + (Lv_x : ℝ) * Bk * t := by linarith [(abs_le.mp hV_diff).2]
    have h1exp : 1 - Real.exp (-ρ * t) ≤ ρ * t := by
      linarith [Real.add_one_le_exp (-ρ * t)]
    have hρ_pos : 0 < ρ := hR
    have hexp_ge_r : Real.exp (-ρ) ≤ Real.exp (-ρ * t) :=
      Real.exp_le_exp.mpr (by nlinarith [hρ_pos, ht_le1])
    have hexp_le1 : Real.exp (-ρ * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hρ_pos, ht])
    have hcomb : (1 - Real.exp (-ρ * t)) * V x - Real.exp (-ρ * t) * (Lv_x : ℝ) * Bk * t ≤
        t * (Real.exp (-ρ * t) * M) := by
      nlinarith [Real.exp_pos (-ρ * t)]
    have hdiv : -( |ρ * V x| + (Lv_x : ℝ) * Bk ) ≤ Real.exp (-ρ * t) * M := by
      have hstep : (-|ρ * V x| - (Lv_x : ℝ) * Bk) * t ≤ t * (Real.exp (-ρ * t) * M) := by
        have hvx_b : (1 - Real.exp (-ρ * t)) * V x ≥ -|ρ * V x| * t := by
          rcases le_total 0 (V x) with hv | hv
          · have : 0 ≤ (1 - Real.exp (-ρ * t)) * V x := by nlinarith [Real.exp_pos (-ρ * t)]
            nlinarith [abs_nonneg (ρ * V x), ht]
          · rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hR.le hv)]
            nlinarith
        have hlv_le : Real.exp (-ρ * t) * ((Lv_x : ℝ) * Bk * t) ≤ (Lv_x : ℝ) * Bk * t :=
          mul_le_of_le_one_left (mul_nonneg (mul_nonneg (NNReal.coe_nonneg Lv_x) hBk.le) ht.le)
            hexp_le1
        have hlv_le' : Real.exp (-ρ * t) * (Lv_x : ℝ) * Bk * t ≤ (Lv_x : ℝ) * Bk * t := by
          linarith
        linarith
      exact le_of_mul_le_mul_left (by linarith : t * (-(|ρ * V x| + (Lv_x : ℝ) * Bk)) ≤
        t * (Real.exp (-ρ * t) * M)) ht
    have hM_lower : -(|ρ * V x| + (Lv_x : ℝ) * Bk) / Real.exp (-ρ) ≤ M := by
      rw [div_le_iff₀ (Real.exp_pos _)]
      nlinarith [Real.exp_pos (-ρ)]
    dsimp [M] at hM_lower
    have hsplit : (-(|ρ * V x| + (Lv_x : ℝ) * Bk + 1)) / Real.exp (-ρ) =
        (-(|ρ * V x| + (Lv_x : ℝ) * Bk)) / Real.exp (-ρ) - 1 / Real.exp (-ρ) := by ring
    have hpos_inv : 0 < 1 / Real.exp (-ρ) := div_pos zero_lt_one (Real.exp_pos _)
    linarith
  have hu0_coe : u 0 = ((u 0).toReal : EReal) :=
    (EReal.coe_toReal (hU.lt_top le_rfl).ne hu0_ne_bot).symm
  set u₀ : ℝ := (u 0).toReal
  have hu_coe_all : ∀ c ≥ 0, u c = ((u c).toReal : EReal) := fun c hc ↦ by
    have hge : ((u₀ : ℝ) : EReal) ≤ u c := hu0_coe ▸ hU.monotoneOn le_rfl hc hc
    exact (EReal.coe_toReal (hU.lt_top hc).ne
      ((EReal.bot_lt_coe u₀).trans_le hge).ne').symm
  have hur_cont_all : ContinuousOn ur (Ici 0) := by
    rw [Metric.continuousOn_iff]
    intro c hc ε hε
    have hopen : IsOpen (Ioo (((ur c - ε : ℝ) : EReal)) (((ur c + ε : ℝ) : EReal))) :=
      isOpen_Ioo
    have hmem : u c ∈ Ioo (((ur c - ε : ℝ) : EReal)) (((ur c + ε : ℝ) : EReal)) := by
      rw [hu_coe_all c hc, mem_Ioo, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff]
      dsimp [ur]; exact ⟨by linarith, by linarith⟩
    obtain ⟨δ, hδ, hsub⟩ :=
      Metric.mem_nhdsWithin_iff.mp (hU.continuousOn c hc (hopen.mem_nhds hmem))
    refine ⟨δ, hδ, fun y hy hyd ↦ ?_⟩
    have hym := hsub ⟨hyd, hy⟩
    have hy0 : 0 ≤ y := hy
    rw [mem_preimage, hu_coe_all y hy0, mem_Ioo, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff] at hym
    rw [Real.dist_eq, abs_sub_lt_iff]
    dsimp [ur] at hym ⊢; exact ⟨by linarith [hym.2], by linarith [hym.1]⟩
  have hks_tend : Tendsto (fun t ↦ (ks t - x) / t) (𝓝[>] 0) (𝓝 (f x)) := by
    have hg_cont : ContinuousOn (fun s ↦ f (ks s) - cs s) (Icc 0 1) :=
      (hF.continuousOn.comp hks_cont fun s hs ↦ hopt_x.isAdmissible.k_nonneg hs.1).sub
        (hcs_cont.mono fun s hs ↦ hs.1)
    have ht0 := tendsto_integral_div_nhdsGT_zero zero_lt_one hg_cont
    have hg0 : f (ks 0) - cs 0 = f x := by
      rw [hopt_x.isAdmissible.apply_zero, hcs0, sub_zero]
    rw [hg0] at ht0
    refine ht0.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    rw [hopt_x.isAdmissible.eq_add_intervalIntegral hF ht.1.le, add_sub_cancel_left]
  have hV_tend : Tendsto (fun t ↦ (V (ks t) - V x) / t) (𝓝[>] 0) (𝓝 (ρ * V x - u₀)) := by
    have hgu_cont : ContinuousOn (fun s ↦ Real.exp (-ρ * s) * ur (cs s)) (Icc 0 1) :=
      ((Real.continuous_exp.comp
        ((continuous_const (y := -ρ)).mul continuous_id)).continuousOn).mul
        (hur_cont_all.comp (hcs_cont.mono fun s hs ↦ hs.1)
          fun s hs ↦ hopt_x.isAdmissible.c_nonneg hs.1)
    have hgu0 : Real.exp (-ρ * 0) * ur (cs 0) = u₀ := by
      simp [hcs0, ur, u₀]
    have ht_int := tendsto_integral_div_nhdsGT_zero zero_lt_one hgu_cont
    rw [hgu0] at ht_int
    have ht_exp := (tendsto_one_sub_exp_mul_div_zero ρ).mul_const (V x)
    have hexp_id : Tendsto (fun t : ℝ ↦ Real.exp (-ρ * t)) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous (fun t : ℝ ↦ Real.exp (-ρ * t)) :=
        Real.continuous_exp.comp ((continuous_const (y := -ρ)).mul continuous_id)
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hprod : Tendsto (fun t ↦ Real.exp (-ρ * t) * ((V (ks t) - V x) / t))
        (𝓝[>] 0) (𝓝 (ρ * V x - u₀)) := by
      refine (ht_exp.sub ht_int).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      obtain ⟨_, _, hbell_t⟩ := eval7_bellman_eq hF hopt_x ht.1
      dsimp [V, ur] at hbell_t ⊢
      simp only [neg_mul] at hbell_t ⊢
      field_simp [ht.1.ne']; linarith
    have hdiv_exp : Tendsto (fun t ↦ (Real.exp (-ρ * t) * ((V (ks t) - V x) / t)) /
        Real.exp (-ρ * t)) (𝓝[>] 0) (𝓝 ((ρ * V x - u₀) / 1)) :=
      hprod.div hexp_id one_ne_zero
    rw [div_one] at hdiv_exp
    refine hdiv_exp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    exact mul_div_cancel_left₀ _ (Real.exp_ne_zero _)
  exact ⟨u₀, hu0_coe, hks_tend, hV_tend⟩

/-- When $x > 0$, $f(x) > 0$, and an optimal trajectory $(ks, cs)$ from $x$ has continuous
consumption with $cs(0) = 0$, the right derivative of $\bar{V}$ at $x$ satisfies
$D_+ \bar{V}(x) = (\rho \bar{V}(x) - u(0)) / f(x)$. -/
theorem rightDeriv_eq_of_cs0 {ρ : ℝ} {u : ℝ → EReal} {f : ℝ → ℝ}
    (hR : AssumptionR ρ) (hU : AssumptionU u) (hF : AssumptionF f)
    (hfin : ∀ z > 0, ∃ v : ℝ, valueFunction ρ u f z = (v : EReal))
    (hV_conc : ConcaveOn ℝ (Ioi 0) (valueFunctionReal ρ u f))
    {u₀ : ℝ} (hu0_coe : u 0 = (u₀ : EReal))
    {x : ℝ} (hx : 0 < x) (hfx : 0 < f x) {ks cs : ℝ → ℝ}
    (hopt_x : IsOptimalSolution ρ u f x ks cs)
    (hcs_cont : ContinuousOn cs (Ici 0)) (hcs0 : cs 0 = 0) :
    derivWithin (valueFunctionReal ρ u f) (Ioi x) x =
      (ρ * valueFunctionReal ρ u f x - u₀) / f x := by
  let V := valueFunctionReal ρ u f
  obtain ⟨u₀', hu0_coe', hks_lx, hV_lx⟩ :=
    eval7_zero_limit hR hU hF hV_conc hx hopt_x hcs_cont hcs0
  have hu_eq : u₀' = u₀ := by
    have h := hu0_coe'.symm.trans hu0_coe
    exact EReal.coe_eq_coe_iff.mp h
  rw [hu_eq] at hV_lx
  have hge : (ρ * V x - u₀) / f x ≤ derivWithin V (Ioi x) x := by
    dsimp [V]
    have hsl_t : Tendsto (fun t ↦ slope (valueFunctionReal ρ u f) x (ks t))
        (𝓝[>] 0) (𝓝 ((ρ * valueFunctionReal ρ u f x - u₀) / f x)) := by
      refine (hV_lx.div hks_lx hfx.ne').congr' ?_
      filter_upwards [hks_lx.eventually (lt_mem_nhds hfx), self_mem_nhdsWithin] with t hgt ht
      have hdiff_ne : ks t - x ≠ 0 := by
        have : 0 < (ks t - x) / t := hgt
        intro heq; rw [heq, zero_div] at this; exact lt_irrefl 0 this
      rw [slope_def_field]; dsimp only [Pi.div_apply]; field_simp [ht.ne', hdiff_ne]
    refine le_of_tendsto hsl_t ?_
    filter_upwards [hks_lx.eventually (lt_mem_nhds hfx), self_mem_nhdsWithin] with t hgt ht
    have hk_gt : x < ks t := by
      have := (lt_div_iff₀ ht).mp hgt; linarith
    have hx_int : x ∈ interior (Ioi (0 : ℝ)) := by rw [interior_Ioi]; exact hx
    exact hV_conc.slope_le_rightDeriv hx (hx.trans hk_gt) hk_gt
      (hV_conc.hasDerivWithinAt_rightDeriv_of_mem_interior hx_int).differentiableWithinAt
  have hx_int : x ∈ interior (Ioi (0 : ℝ)) := by rw [interior_Ioi]; exact hx
  have hl_le : derivWithin V (Iio x) x ≤ (ρ * V x - u₀) / f x := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hρ_pos : 0 < ρ := hR
    obtain ⟨r_f, hr_f, hf_sub⟩ := Metric.mem_nhdsWithin_iff.mp
      (hF.continuousOn x hx.le (Ioi_mem_nhds (by linarith : f x / 2 < f x)))
    let r : ℝ := min (x / 2) (r_f / 2)
    have hr : 0 < r := lt_min (half_pos hx) (half_pos hr_f)
    let m : ℝ := f x / 2
    have hm : 0 < m := half_pos hfx
    have hf_pos_box : ∀ z ∈ Icc (x - r) (x + r), m ≤ f z :=
      fun z (hz : z ∈ Icc (x - r) (x + r)) ↦ by
        have hz_ball : z ∈ Metric.ball x r_f := by
          rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
          have h1 : x - r ≤ z := hz.1
          have h2 : z ≤ x + r := hz.2
          dsimp [r] at h1 h2
          have := min_le_right (x / 2) (r_f / 2)
          exact ⟨by linarith, by linarith⟩
        have hz_nonneg : z ∈ Ici (0 : ℝ) := by
          have h1 : x - r ≤ z := hz.1
          dsimp [r] at h1
          change 0 ≤ z
          linarith [min_le_left (x / 2) (r_f / 2)]
        exact (mem_Ioi.mp (hf_sub ⟨hz_ball, hz_nonneg⟩)).le
    obtain ⟨Mf₀, hMf₀⟩ := (isCompact_Icc (a := x - r) (b := x + r)).exists_bound_of_continuousOn
      (hF.continuousOn.mono fun z (hz : z ∈ Icc (x - r) (x + r)) ↦ by
        have h1 : x - r ≤ z := hz.1
        dsimp [r] at h1
        change 0 ≤ z
        linarith [min_le_left (x / 2) (r_f / 2)])
    let Mf : ℝ := max Mf₀ 0 + 1
    have hMf : 0 < Mf := by dsimp [Mf]; linarith [le_max_right Mf₀ 0]
    let r₁ : ℝ := min (r / 2) (r * m / (4 * Mf))
    have hr₁ : 0 < r₁ := lt_min (half_pos hr) (by positivity)
    let η_τ : ℝ := min 1 (ε * m / (2 * (|ρ * V x - u₀| + 1)))
    have hη_τ : 0 < η_τ := lt_min zero_lt_one (by positivity)
    let η_f : ℝ := min (m / 2) (ε * f x * m / (2 * (|ρ * V x - u₀| + 1)))
    have hη_f : 0 < η_f :=
      lt_min (half_pos hm) (div_pos (mul_pos (mul_pos hε hfx) hm) (by positivity))
    obtain ⟨δ_f, hδ_f, hδ_f_sub⟩ := Metric.mem_nhdsWithin_iff.mp
      (hF.continuousOn x hx.le (Metric.ball_mem_nhds (f x) hη_f))
    let r₂ : ℝ := min r₁ (min (δ_f / 2) (m * η_τ / (4 * ρ)))
    have hr₂ : 0 < r₂ := lt_min hr₁ (lt_min (half_pos hδ_f) (by positivity))
    let k' : ℝ := x - r₂ / 2
    have hk'_gt : x - r₂ < k' := by dsimp [k']; linarith
    have hk'_lt : k' < x := by dsimp [k']; linarith
    have hk'_diff : 0 < x - k' := sub_pos.mpr hk'_lt
    have hk'_r₁ : x - k' < r₁ := by
      linarith [min_le_left r₁ (min (δ_f / 2) (m * η_τ / (4 * ρ)))]
    have hk'_pos : 0 < k' := by
      have hr_le : r ≤ x / 2 := min_le_left _ _
      have hr1_le : r₁ ≤ r / 2 := min_le_left _ _
      linarith
    let T : ℝ := 2 * (x - k') / m
    have hT : 0 < T := div_pos (by linarith) hm
    have hMT : Mf * T ≤ r / 2 := by
      dsimp [T]
      have := (lt_div_iff₀ (show (0 : ℝ) < 4 * Mf by positivity)).mp
        (hk'_r₁.trans_le (min_le_right _ _))
      rw [mul_div_assoc', div_le_iff₀ hm]; linarith
    have hbox_sub : Icc (k' - r / 2) (k' + r / 2) ⊆ Icc (x - r) (x + r) := fun z hz ↦ by
      have := hk'_r₁.trans_le (min_le_left _ _)
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    obtain ⟨y, hy0, hy_mem, hy_deriv⟩ :=
      ODE.exists_hasDerivWithinAt_Icc_of_continuousOn
        (F := fun _ z ↦ f z) (t₀ := (0 : ℝ)) (x₀ := k')
        hT (half_pos hr) hMf.le hMT
        ((hF.continuousOn.mono fun z hz ↦ by
          have hz1 : x - r ≤ z := (hbox_sub hz).1
          dsimp [r] at hz1
          change 0 ≤ z
          linarith [min_le_left (x / 2) (r_f / 2)]).comp
          continuousOn_snd fun _ hp ↦ hp.2)
        (fun _ _ z hz ↦ ((hMf₀ z (hbox_sub hz)).trans (le_max_left Mf₀ 0)).trans
          (by dsimp [Mf]; linarith))
    rw [zero_add] at hy_mem hy_deriv
    have hy_cont : ContinuousOn y (Icc 0 T) := fun s hs ↦ (hy_deriv s hs).continuousWithinAt
    have hfy_cont : ContinuousOn (fun q ↦ f (y q)) (Icc 0 T) :=
      hF.continuousOn.comp hy_cont fun q hq ↦ by
        have hy1 : x - r ≤ y q := (hbox_sub (hy_mem q hq)).1
        dsimp [r] at hy1
        change 0 ≤ y q
        linarith [min_le_left (x / 2) (r_f / 2)]
    have hy_eq : ∀ s ∈ Icc 0 T, y s = k' + ∫ q in (0 : ℝ)..s, f (y q) := by
      intro s hs
      have hftc : (∫ q in (0 : ℝ)..s, f (y q)) = y s - y 0 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
          (hy_cont.mono (Icc_subset_Icc_right hs.2))
          (fun q hq ↦ (hy_deriv q ⟨hq.1.le, hq.2.le.trans hs.2⟩).hasDerivAt
            (Icc_mem_nhds hq.1 (hq.2.trans_le hs.2)))
          (hfy_cont.mono
            (uIcc_of_le hs.1 ▸ Icc_subset_Icc_right hs.2)).intervalIntegrable
      linarith [hy0]
    have hyT_gt : x < y T := by
      have h1 := hy_eq T ⟨hT.le, le_rfl⟩
      have hint_ge : T * m ≤ ∫ q in (0 : ℝ)..T, f (y q) := by
        have := intervalIntegral.integral_mono_on (μ := volume) hT.le intervalIntegrable_const
          (hfy_cont.mono (uIcc_of_le hT.le ▸ Subset.rfl)).intervalIntegrable
          fun q hq ↦ hf_pos_box (y q) (hbox_sub (hy_mem q hq))
        rwa [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at this
      have hmT : T * m = 2 * (x - k') := by dsimp [T]; field_simp [hm.ne']
      linarith
    obtain ⟨τ, hτ_mem, hyτ⟩ :=
      intermediate_value_Icc hT.le hy_cont ⟨by linarith [hy0], hyT_gt.le⟩
    have hτ_pos : 0 < τ := lt_of_le_of_ne hτ_mem.1 (fun h ↦ by rw [← h, hy0] at hyτ; linarith)
    have hy_in_k'_x : ∀ s ∈ Icc 0 τ, y s ∈ Icc k' x := by
      intro s hs
      have h_lo : k' ≤ y s := by
        rw [hy_eq s ⟨hs.1, hs.2.trans hτ_mem.2⟩]
        have hint_nn : 0 ≤ ∫ q in (0 : ℝ)..s, f (y q) :=
          intervalIntegral.integral_nonneg hs.1 fun q hq ↦ by
            have := hf_pos_box (y q) (hbox_sub (hy_mem q ⟨hq.1, hq.2.trans (hs.2.trans hτ_mem.2)⟩))
            linarith
        linarith
      have h_up : y s ≤ x := by
        rw [← hyτ, hy_eq τ hτ_mem, hy_eq s ⟨hs.1, hs.2.trans hτ_mem.2⟩]
        have hi_0s : IntervalIntegrable (fun q ↦ f (y q)) volume 0 s :=
          (hfy_cont.mono
            (uIcc_of_le hs.1 ▸ Icc_subset_Icc_right (hs.2.trans hτ_mem.2))).intervalIntegrable
        have hi_sτ : IntervalIntegrable (fun q ↦ f (y q)) volume s τ :=
          (hfy_cont.mono
            (uIcc_of_le hs.2 ▸ Icc_subset_Icc hs.1 hτ_mem.2)).intervalIntegrable
        rw [← intervalIntegral.integral_add_adjacent_intervals hi_0s hi_sτ]
        have hint_nn : 0 ≤ ∫ q in s..τ, f (y q) :=
          intervalIntegral.integral_nonneg hs.2 fun q hq ↦ by
            have := hf_pos_box (y q) (hbox_sub (hy_mem q ⟨hs.1.trans hq.1, hq.2.trans hτ_mem.2⟩))
            linarith
        linarith
      exact ⟨h_lo, h_up⟩
    obtain ⟨vx, hvx⟩ := hopt_x.finite
    have hfin_x := finite_parts_of_discountedUtility_eq_coe
      hopt_x.isAdmissible.integralDefined hvx
    have hadm_a := isAdmissible_concat_Icc hR hU hF hτ_pos hy0
      (fun s hs ↦ by linarith [(hy_in_k'_x s hs).1])
      (hy_cont.mono (Icc_subset_Icc_right hτ_mem.2))
      (fun _ _ ↦ le_rfl) continuousOn_const (measurable_const (a := u 0))
      (fun s hs ↦ by simpa using hy_eq s ⟨hs.1, hs.2.trans hτ_mem.2⟩)
      (hyτ ▸ hopt_x.isAdmissible) hfin_x
    have hev6 := eval6_bellman_ineq hU hF hk'_pos hadm_a hτ_pos
      (by rw [concatFun_of_le y ks le_rfl, hyτ]; exact hx)
      (fun s hs ↦ by
        rw [concatFun_of_le _ _ hs.2, hu0_coe]; exact EReal.bot_lt_coe u₀)
      (((Real.continuous_exp.comp
        ((continuous_const (y := -ρ)).mul continuous_id)).mul_const u₀).intervalIntegrable 0 τ
          |>.congr fun s hs ↦ by
            rw [uIoc_of_le hτ_pos.le] at hs
            simp [concatFun_of_le _ _ hs.2, hu0_coe]) hfin
    obtain ⟨vk', hvk'⟩ := hfin k' hk'_pos
    dsimp [V]
    rw [hvk', EReal.coe_le_coe_iff, concatFun_of_le y ks le_rfl, hyτ] at hev6
    have hcongr_u0 : (∫ s in (0 : ℝ)..τ, Real.exp (-ρ * s) * u₀) =
        ∫ s in (0 : ℝ)..τ,
          Real.exp (-ρ * s) * (u (concatFun (fun _ ↦ (0 : ℝ)) cs τ s)).toReal :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hτ_pos.le] at hs
        rw [concatFun_of_le _ _ hs.2, hu0_coe, EReal.toReal_coe]
    rw [← hcongr_u0] at hev6
    have hf_close : ∀ s ∈ Icc 0 τ, |f (y s) - f x| < η_f := fun s hs ↦ by
      have hys := hy_in_k'_x s hs
      have hb := hδ_f_sub ⟨by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hys.2), neg_sub]
        linarith [hys.1, hk'_gt, min_le_right r₁ (min (δ_f / 2) (m * η_τ / (4 * ρ))),
          min_le_left (δ_f / 2) (m * η_τ / (4 * ρ))], hk'_pos.le.trans hys.1⟩
      rwa [mem_preimage, Metric.mem_ball, Real.dist_eq] at hb
    have hint_f_bounds : (f x - η_f) * τ ≤ x - k' ∧ x - k' ≤ (f x + η_f) * τ := by
      have heq_k : x - k' = ∫ s in (0 : ℝ)..τ, f (y s) := by
        linarith [hyτ, hy_eq τ hτ_mem]
      rw [heq_k]
      have hf_int : IntervalIntegrable (fun s ↦ f (y s)) volume 0 τ :=
        (hfy_cont.mono
          (uIcc_of_le hτ_pos.le ▸ Icc_subset_Icc_right hτ_mem.2)).intervalIntegrable
      have h1 : (∫ s in (0 : ℝ)..τ, (f x - η_f)) ≤ ∫ s in (0 : ℝ)..τ, f (y s) :=
        intervalIntegral.integral_mono_on hτ_pos.le intervalIntegrable_const hf_int
          fun s hs ↦ by linarith [(abs_lt.mp (hf_close s hs)).1]
      have h2 : (∫ s in (0 : ℝ)..τ, f (y s)) ≤ ∫ s in (0 : ℝ)..τ, (f x + η_f) :=
        intervalIntegral.integral_mono_on hτ_pos.le hf_int intervalIntegrable_const
          fun s hs ↦ by linarith [(abs_lt.mp (hf_close s hs)).2]
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1 h2
      exact ⟨by linarith, by linarith⟩
    have hsl : derivWithin V (Iio x) x ≤ slope V k' x :=
      hV_conc.leftDeriv_le_slope hk'_pos hx hk'_lt
        (hV_conc.hasDerivWithinAt_leftDeriv_of_mem_interior hx_int).differentiableWithinAt
    rw [slope_def_field] at hsl
    have hnum_le : V x - V k' ≤
        (ρ * V x - u₀) * ((1 - Real.exp (-ρ * τ)) / ρ) := by
      have hint_u0 : (∫ s in (0 : ℝ)..τ, Real.exp (-ρ * s) * u₀) =
          u₀ * ((1 - Real.exp (-ρ * τ)) / ρ) := by
        have hd : ∀ s ∈ uIcc 0 τ,
            HasDerivAt (fun q : ℝ ↦ (-u₀ / ρ) * Real.exp (-ρ * q)) (Real.exp (-ρ * s) * u₀) s := by
          intro s _
          have h1 : HasDerivAt (fun q : ℝ ↦ -ρ * q) (-ρ) s := by
            simpa using (hasDerivAt_id s).const_mul (-ρ)
          refine (((Real.hasDerivAt_exp (-ρ * s)).comp s h1).const_mul (-u₀ / ρ)).congr_deriv ?_
          field_simp [hR.ne']
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul continuous_id))).intervalIntegrable 0 τ |>.congr fun s _ ↦ by
              dsimp; ring)]
        simp only [mul_zero, Real.exp_zero]; field_simp [hR.ne']; ring
      have hVk' : valueFunctionReal ρ u f k' = vk' := by
        simp [valueFunctionReal_def, hvk']
      have h1 : V x - V k' ≤
          (1 - Real.exp (-ρ * τ)) * V x - u₀ * ((1 - Real.exp (-ρ * τ)) / ρ) := by
        dsimp [V]; rw [hVk']; linarith
      have h2 : (1 - Real.exp (-ρ * τ)) * V x - u₀ * ((1 - Real.exp (-ρ * τ)) / ρ) =
          (ρ * V x - u₀) * ((1 - Real.exp (-ρ * τ)) / ρ) := by
        field_simp [hR.ne']
      rwa [h2] at h1
    have hρτ_le : ρ * τ ≤ η_τ := by
      have hk'_b : x - k' < m * η_τ / (4 * ρ) := by
        linarith [min_le_right r₁ (min (δ_f / 2) (m * η_τ / (4 * ρ))),
          min_le_right (δ_f / 2) (m * η_τ / (4 * ρ))]
      have hT_b : T < η_τ / (2 * ρ) := by
        dsimp [T]
        have := (lt_div_iff₀ (show (0 : ℝ) < 4 * ρ by positivity)).mp hk'_b
        rw [div_lt_div_iff₀ hm (by positivity)]; linarith
      have := mul_le_mul_of_nonneg_left (hτ_mem.2.trans hT_b.le) hR.le
      have hcancel : ρ * (η_τ / (2 * ρ)) = η_τ / 2 := by field_simp [hR.ne']
      linarith [min_le_left (1 : ℝ) (ε * m / (2 * (|ρ * V x - u₀| + 1)))]
    have hexp_err : 0 ≤ ρ * τ - (1 - Real.exp (-ρ * τ)) ∧
        ρ * τ - (1 - Real.exp (-ρ * τ)) ≤ ρ * τ * η_τ := by
      have h1 : 1 - Real.exp (-ρ * τ) ≤ ρ * τ := by linarith [Real.add_one_le_exp (-ρ * τ)]
      have h2 : Real.exp (-ρ * τ) * (ρ * τ) ≤ 1 - Real.exp (-ρ * τ) := by
        have ha := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (ρ * τ))
          (Real.exp_pos (-ρ * τ)).le
        rw [← Real.exp_add] at ha
        have hexp0 : -ρ * τ + ρ * τ = 0 := by ring
        rw [hexp0, Real.exp_zero] at ha
        linarith
      refine ⟨by linarith, ?_⟩
      have h3 : ρ * τ - (1 - Real.exp (-ρ * τ)) ≤ (1 - Real.exp (-ρ * τ)) * (ρ * τ) := by linarith
      exact h3.trans (mul_le_mul h1 hρτ_le
        (mul_nonneg hR.le hτ_pos.le) (mul_nonneg hR.le hτ_pos.le))
    have hτ_le_k : τ ≤ (x - k') / m := by
      have hfl : η_f ≤ m / 2 := min_le_left _ _
      have : m * τ ≤ x - k' := by dsimp [m] at hfl ⊢; nlinarith [hint_f_bounds.1]
      exact (le_div_iff₀ hm).mpr (by linarith [mul_comm m τ])
    have hk_diff_abs : |f x * τ - (x - k')| ≤ η_f * τ := by
      rw [abs_le]; constructor <;> linarith [hint_f_bounds.1, hint_f_bounds.2]
    have hstep_est : (ρ * V x - u₀) * ((1 - Real.exp (-ρ * τ)) / ρ) ≤
        ((ρ * V x - u₀) / f x) * (x - k') + ε * (x - k') := by
      have he1 : |((ρ * V x - u₀) / f x) * (x - k') - (ρ * V x - u₀) * τ| ≤
          (|ρ * V x - u₀| / f x) * η_f * τ := by
        have hid : ((ρ * V x - u₀) / f x) * (x - k') - (ρ * V x - u₀) * τ =
            ((ρ * V x - u₀) / f x) * ((x - k') - f x * τ) := by
          field_simp [hfx.ne']
        rw [hid, abs_mul, abs_div, abs_of_pos hfx, abs_sub_comm (x - k')]
        exact (mul_le_mul_of_nonneg_left hk_diff_abs
          (div_nonneg (abs_nonneg (ρ * V x - u₀)) hfx.le)).trans_eq (mul_assoc _ _ _).symm
      have he2 : |(ρ * V x - u₀) * τ - (ρ * V x - u₀) * ((1 - Real.exp (-ρ * τ)) / ρ)| ≤
          |ρ * V x - u₀| * η_τ * τ := by
        have hid : (ρ * V x - u₀) * τ - (ρ * V x - u₀) * ((1 - Real.exp (-ρ * τ)) / ρ) =
            (ρ * V x - u₀) * ((ρ * τ - (1 - Real.exp (-ρ * τ))) / ρ) := by
          field_simp [hR.ne']
        rw [hid, abs_mul, abs_div, abs_of_pos hR, abs_of_nonneg hexp_err.1]
        have hdiv_b : (ρ * τ - (1 - Real.exp (-ρ * τ))) / ρ ≤ η_τ * τ := by
          rw [div_le_iff₀ hR]; linarith [hexp_err.2]
        exact (mul_le_mul_of_nonneg_left hdiv_b (abs_nonneg _)).trans_eq (mul_assoc _ _ _).symm
      have hb1 : (|ρ * V x - u₀| / f x) * η_f ≤ ε * m / 2 := by
        have h1 : η_f ≤ ε * f x * m / (2 * (|ρ * V x - u₀| + 1)) := min_le_right _ _
        have hpos1 : 0 < 2 * (|ρ * V x - u₀| + 1) := by positivity
        calc (|ρ * V x - u₀| / f x) * η_f
            ≤ (|ρ * V x - u₀| / f x) * (ε * f x * m / (2 * (|ρ * V x - u₀| + 1))) :=
              mul_le_mul_of_nonneg_left h1 (div_nonneg (abs_nonneg _) hfx.le)
          _ = (ε * m / 2) * (|ρ * V x - u₀| / (|ρ * V x - u₀| + 1)) := by
              field_simp [hfx.ne']
          _ ≤ (ε * m / 2) * 1 := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [div_le_one (by positivity)]; linarith [abs_nonneg (ρ * V x - u₀)]
          _ = ε * m / 2 := mul_one _
      have hb2 : |ρ * V x - u₀| * η_τ ≤ ε * m / 2 := by
        have h1 : η_τ ≤ ε * m / (2 * (|ρ * V x - u₀| + 1)) := min_le_right _ _
        calc |ρ * V x - u₀| * η_τ
            ≤ |ρ * V x - u₀| * (ε * m / (2 * (|ρ * V x - u₀| + 1))) :=
              mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
          _ = (ε * m / 2) * (|ρ * V x - u₀| / (|ρ * V x - u₀| + 1)) := by field_simp
          _ ≤ (ε * m / 2) * 1 := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [div_le_one (by positivity)]; linarith [abs_nonneg (ρ * V x - u₀)]
          _ = ε * m / 2 := mul_one _
      have htot_τ : ((|ρ * V x - u₀| / f x) * η_f + |ρ * V x - u₀| * η_τ) * τ ≤
          ε * (x - k') := by
        calc ((|ρ * V x - u₀| / f x) * η_f + |ρ * V x - u₀| * η_τ) * τ
            ≤ (ε * m / 2 + ε * m / 2) * τ :=
              mul_le_mul_of_nonneg_right (add_le_add hb1 hb2) hτ_pos.le
          _ = ε * (m * τ) := by ring
          _ ≤ ε * (x - k') := mul_le_mul_of_nonneg_left
              (by linarith [mul_comm m τ, (le_div_iff₀ hm).mp hτ_le_k]) hε.le
      have he12 : ((ρ * V x - u₀) / f x) * (x - k') -
          (ρ * V x - u₀) * ((1 - Real.exp (-ρ * τ)) / ρ) ≥
          -((|ρ * V x - u₀| / f x) * η_f * τ + |ρ * V x - u₀| * η_τ * τ) := by
        have h1l := (abs_le.mp he1).1
        have h2l := (abs_le.mp he2).1
        linarith
      linarith
    have hdiv_k : (V x - V k') / (x - k') ≤ ((ρ * V x - u₀) / f x) + ε := by
      rw [div_le_iff₀ hk'_diff]
      have hmul_c : (((ρ * V x - u₀) / f x) + ε) * (x - k') =
          ((ρ * V x - u₀) / f x) * (x - k') + ε * (x - k') := by ring
      linarith
    linarith
  exact le_antisymm ((hV_conc.rightDeriv_le_leftDeriv_of_mem_interior hx_int).trans hl_le) hge

end ValueDifferentiabilityBoundary

end Papers.arxiv_2203_10595

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhki Hosoya, "On the Fragility of the
   Basis on the Hamilton-Jacobi-Bellman Equation in Economic Dynamics", arXiv:2203.10595 (v1),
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
public import Papers.arxiv_2203_10595.ValueDifferentiabilityBoundary
public import Papers.arxiv_2203_10595.ValueDifferentiabilityInterior

import PaperLib.Analysis.Convex.ScalarSubdifferential
import PaperLib.Analysis.ODE.Caratheodory
import PaperLib.Analysis.ODE.CauchyPeano
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Continuous Differentiability of the Value Function

Proof that under Assumptions R, U, and F, whenever every initial capital stock $k > 0$ admits an
optimal growth trajectory with continuous consumption, the value function $\bar{V}$ is everywhere
differentiable and continuously differentiable ($C^1$) on $\mathbb{R}_{++}$.

## Main declarations

* `Papers.arxiv_2203_10595.valueFunctionReal_differentiableAt`:
  pointwise differentiability of $\bar{V}$ at every $k_0 > 0$.
* `Papers.arxiv_2203_10595.valueFunctionReal_contDiffOn`:
  continuous differentiability (`ContDiffOn ℝ 1`) of $\bar{V}$ on $(0, \infty)$.

## Source correspondence

* `main.tex` (`arXiv:2203.10595v1`):
  Section 4 (`Theorem 1`), Appendix Subsection B.2.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2203_10595

section ValueRegularity

private lemma valueFunctionReal_differentiableAt_of_cstar_zero_body {ρ : ℝ} {u : ℝ → EReal}
    {f : ℝ → ℝ} (hR : AssumptionR ρ) (hU : AssumptionU u) (hF : AssumptionF f)
    (hex : ∀ k > 0, ∃ kstar cstar,
      IsOptimalSolution ρ u f k kstar cstar ∧ ContinuousOn cstar (Ici 0))
    {k₀ : ℝ} (hk₀ : 0 < k₀)
    (hV_conc : ConcaveOn ℝ (Ioi 0) (valueFunctionReal ρ u f))
    (c_pos : ℝ) (hc_pos_gt : 0 < c_pos)
    (hu_lt_pos : ∀ c > 0, u 0 < u c) (ur : ℝ → ℝ)
    (hur_def : ur = fun c ↦ (u c).toReal)
    {kstar cstar : ℝ → ℝ}
    (hopt : IsOptimalSolution ρ u f k₀ kstar cstar)
    (hcstar_cont : ContinuousOn cstar (Ici 0)) (hc0_eq : cstar 0 = 0) :
    DifferentiableAt ℝ (valueFunctionReal ρ u f) k₀ := by
  let V := valueFunctionReal ρ u f
  have hfin : ∀ x > 0, ∃ v : ℝ, valueFunction ρ u f x = (v : EReal) := fun x hx ↦ by
    obtain ⟨ks, cs, hopt', _⟩ := hex x hx
    exact ⟨_, hopt'.valueFunction_eq.2.choose_spec.1⟩
  have hur_diff : ∀ c > 0, DifferentiableAt ℝ ur c := fun c hc ↦ by
    rw [hur_def]
    exact (hU.contDiffOn_toReal.differentiableOn (by decide) c hc).differentiableAt
      (Ioi_mem_nhds hc)
  have hdiff_of_cstar_pos :
      ∀ {x : ℝ} (hx : 0 < x) {ks cs : ℝ → ℝ},
        IsOptimalSolution ρ u f x ks cs → ContinuousOn cs (Ici 0) → 0 < cs 0 →
        DifferentiableAt ℝ V x ∧ deriv V x = deriv ur (cs 0) := by
    intro x hx ks cs hopt_x hcs_cont hcs0
    rw [hur_def]
    exact valueFunctionReal_differentiableAt_of_cstar_pos hR hU hF hex hx hopt_x hcs_cont hcs0
  -- Helper: when `cs 0 = 0` at `x > 0`, `u 0 ≠ ⊥` and `eval7` gives exact zero-time limits
  have heval7_zero :
      ∀ {x : ℝ} (hx : 0 < x) {ks cs : ℝ → ℝ},
        IsOptimalSolution ρ u f x ks cs → ContinuousOn cs (Ici 0) → cs 0 = 0 →
        (∃ u₀ : ℝ, u 0 = (u₀ : EReal) ∧
          Tendsto (fun t ↦ (ks t - x) / t) (𝓝[>] 0) (𝓝 (f x)) ∧
          Tendsto (fun t ↦ (V (ks t) - V x) / t) (𝓝[>] 0) (𝓝 (ρ * V x - u₀))) :=
    fun {x} hx {ks cs} hopt_x hcs_cont hcs0 ↦
      eval7_zero_limit hR hU hF hV_conc hx hopt_x hcs_cont hcs0
  obtain ⟨u₀, hu0_coe, hks_lim, hV_lim⟩ := heval7_zero hk₀ hopt hcstar_cont hc0_eq
  have hV_ge_const : ∀ x > 0, u₀ / ρ ≤ V x := fun x hx ↦ by
    obtain ⟨ksx, csx, hoptx, _⟩ := hex x hx
    obtain ⟨vx, hvx⟩ := hoptx.finite
    have hfin_x := finite_parts_of_discountedUtility_eq_coe
      hoptx.isAdmissible.integralDefined hvx
    obtain ⟨hint_x, hae_x⟩ := integrableOn_discounted_toReal_of_finite_parts
      hoptx.isAdmissible.integralDefined.measurable hfin_x.1 hfin_x.2
    have hval := hoptx.valueFunction_eq.1
    rw [discountedUtility_eq_integral_of_integrableOn
      hoptx.isAdmissible.integralDefined.measurable hfin_x.1 hfin_x.2] at hval
    have hV_eq : V x = ∫ s in Ioi (0 : ℝ), Real.exp (-ρ * s) * (u (csx s)).toReal := by
      simp [V, valueFunctionReal_def, hval]
    rw [hV_eq]
    have hconst_int : IntegrableOn (fun s : ℝ ↦ Real.exp (-ρ * s) * u₀) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hR) 0).mul_const u₀
    have hle_int := integral_mono_ae hconst_int hint_x (by
      filter_upwards [hae_x, ae_restrict_mem measurableSet_Ioi] with s ⟨hb, htop⟩ hs
      have hge := hU.monotoneOn le_rfl (hoptx.isAdmissible.c_nonneg hs.le)
        (hoptx.isAdmissible.c_nonneg hs.le)
      rw [hu0_coe] at hge
      cases huc : u (csx s) with
      | bot => rw [huc] at hb; simp at hb
      | top => rw [huc] at htop; simp at htop
      | coe r =>
        rw [huc, EReal.coe_le_coe_iff] at hge
        simp only [EReal.toReal_coe]
        exact mul_le_mul_of_nonneg_left hge (Real.exp_nonneg _))
    rw [integral_mul_const, integral_exp_mul_Ioi (neg_lt_zero.mpr hR) 0] at hle_int
    simp only [mul_zero, Real.exp_zero] at hle_int
    have hcalc : u₀ / ρ ≤ ∫ s in Ioi (0 : ℝ), Real.exp (-ρ * s) * (u (csx s)).toReal := by
      calc u₀ / ρ = -1 / -ρ * u₀ := by field_simp [hR.ne']
        _ ≤ _ := hle_int
    exact hcalc
  have hk₀_int : k₀ ∈ interior (Ioi (0 : ℝ)) := by rw [interior_Ioi]; exact hk₀
  refine concaveOn_differentiableAt_of_leftDeriv_le_rightDeriv hV_conc hk₀_int ?_
  rcases lt_trichotomy (f k₀) 0 with hf_neg | hf_zero | hf_pos
  · -- Subcase 1b(i): `f k₀ < 0`
    have hl_le : derivWithin V (Iio k₀) k₀ ≤ (ρ * V k₀ - u₀) / f k₀ := by
      have hsl_tend : Tendsto (fun t ↦ slope V (kstar t) k₀)
          (𝓝[>] 0) (𝓝 ((ρ * V k₀ - u₀) / f k₀)) := by
        refine (hV_lim.div hks_lim hf_neg.ne).congr' ?_
        filter_upwards [hks_lim.eventually (gt_mem_nhds hf_neg), self_mem_nhdsWithin] with t hlt ht
        dsimp only [Pi.div_apply]
        rw [slope_def_field, div_div_div_cancel_right₀ ht.ne', ← neg_div_neg_eq, neg_sub, neg_sub]
      refine ge_of_tendsto hsl_tend ?_
      filter_upwards [hks_lim.eventually (gt_mem_nhds hf_neg),
        hks_lim.eventually (lt_mem_nhds (by linarith : f k₀ - 1 < f k₀)),
        Ioo_mem_nhdsGT (lt_min zero_lt_one
          (div_pos hk₀ (by positivity : 0 < 2 * (|f k₀| + 1))))] with t hlt1 hlt2 ht
      have hk_lt : kstar t < k₀ := by
        have : (kstar t - k₀) / t < 0 := hlt1
        nlinarith [(div_lt_iff₀ ht.1).mp this]
      have hk_pos : 0 < kstar t := by
        have h1 : (f k₀ - 1) * t < kstar t - k₀ := (lt_div_iff₀ ht.1).mp hlt2
        have h2 : -(|f k₀| + 1) ≤ f k₀ - 1 := by linarith [neg_abs_le (f k₀)]
        have h3 : (-(|f k₀| + 1)) * t ≤ (f k₀ - 1) * t :=
          mul_le_mul_of_nonneg_right h2 ht.1.le
        have h4 : (|f k₀| + 1) * t < k₀ / 2 := by
          have ht_b : t < k₀ / (2 * (|f k₀| + 1)) :=
            ht.2.trans_le (min_le_right _ _)
          have := (lt_div_iff₀ (show (0 : ℝ) < 2 * (|f k₀| + 1) by positivity)).mp ht_b
          linarith
        linarith
      exact hV_conc.leftDeriv_le_slope hk_pos hk₀ hk_lt
        (hV_conc.hasDerivWithinAt_leftDeriv_of_mem_interior hk₀_int).differentiableWithinAt
    obtain ⟨r_f, hr_f, hf_sub⟩ := Metric.mem_nhdsWithin_iff.mp
      (hF.continuousOn k₀ hk₀.le (Iio_mem_nhds (by linarith : f k₀ < f k₀ / 2)))
    let r : ℝ := min (k₀ / 2) (r_f / 2)
    have hr : 0 < r := lt_min (half_pos hk₀) (half_pos hr_f)
    let m : ℝ := -f k₀ / 2
    have hm : 0 < m := by dsimp [m]; linarith
    have hf_neg_box : ∀ x ∈ Icc (k₀ - r) (k₀ + r), f x ≤ -m :=
      fun x (hx : x ∈ Icc (k₀ - r) (k₀ + r)) ↦ by
      have hm_b : f x ∈ Iio (f k₀ / 2) := hf_sub (by
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
          have h1 : k₀ - r ≤ x := hx.1
          have h2 : x ≤ k₀ + r := hx.2
          dsimp [r] at h1 h2
          have := min_le_right (k₀ / 2) (r_f / 2)
          exact ⟨by linarith, by linarith⟩
        · have h1 : k₀ - r ≤ x := hx.1
          dsimp [r] at h1
          change 0 ≤ x
          linarith [min_le_left (k₀ / 2) (r_f / 2)])
      have hm_eq : -m = f k₀ / 2 := by dsimp [m]; ring
      linarith [mem_Iio.mp hm_b, hm_eq]
    obtain ⟨Mf₀, hMf₀⟩ := (isCompact_Icc (a := k₀ - r) (b := k₀ + r)).exists_bound_of_continuousOn
      (hF.continuousOn.mono fun x (hx : x ∈ Icc (k₀ - r) (k₀ + r)) ↦ by
        have h1 : k₀ - r ≤ x := hx.1
        dsimp [r] at h1
        change 0 ≤ x
        linarith [min_le_left (k₀ / 2) (r_f / 2)])
    let Mf : ℝ := max Mf₀ 0 + 1
    have hMf : 0 < Mf := by dsimp [Mf]; linarith [le_max_right Mf₀ 0]
    let r₁ : ℝ := min (r / 2) (r * m / (4 * Mf))
    have hr₁ : 0 < r₁ := lt_min (half_pos hr) (by positivity)
    have hr_ge : (ρ * V k₀ - u₀) / f k₀ ≤ derivWithin V (Ioi k₀) k₀ := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      -- Estimate `(1 - e^{-ρ τ}) / (k' - k₀)` via `k₀ - k' = ∫_0^τ f(y(s)) ds`
      have hρ_pos : 0 < ρ := hR
      have hneg_f : 0 < -f k₀ := neg_pos.mpr hf_neg
      let η_τ : ℝ := min 1 (ε * m / (2 * (|ρ * V k₀ - u₀| + 1)))
      have hη_τ : 0 < η_τ := lt_min zero_lt_one (by positivity)
      let η_f : ℝ := min (m / 2) (ε * (-f k₀) * m / (2 * (|ρ * V k₀ - u₀| + 1)))
      have hη_f : 0 < η_f :=
        lt_min (half_pos hm) (div_pos (mul_pos (mul_pos hε hneg_f) hm) (by positivity))
      obtain ⟨δ_f, hδ_f, hδ_f_sub⟩ := Metric.mem_nhdsWithin_iff.mp
        (hF.continuousOn k₀ hk₀.le (Metric.ball_mem_nhds (f k₀) hη_f))
      let r₂ : ℝ := min r₁ (min (δ_f / 2) (m * η_τ / (4 * ρ)))
      have hr₂ : 0 < r₂ := lt_min hr₁ (lt_min (half_pos hδ_f) (by positivity))
      let k' : ℝ := k₀ + r₂ / 2
      have hk'_gt : k₀ < k' := by dsimp [k']; linarith
      have hk'_lt : k' < k₀ + r₂ := by dsimp [k']; linarith
      have hk'_diff : 0 < k' - k₀ := sub_pos.mpr hk'_gt
      have hk'_r₁ : k' - k₀ < r₁ := by linarith [min_le_left r₁ (min (δ_f / 2) (m * η_τ / (4 * ρ)))]
      let T : ℝ := 2 * (k' - k₀) / m
      have hT : 0 < T := div_pos (by linarith) hm
      have hMT : Mf * T ≤ r / 2 := by
        dsimp [T]
        have := (lt_div_iff₀ (show (0 : ℝ) < 4 * Mf by positivity)).mp
          (hk'_r₁.trans_le (min_le_right _ _))
        rw [mul_div_assoc', div_le_iff₀ hm]; linarith
      have hbox_sub : Icc (k' - r / 2) (k' + r / 2) ⊆ Icc (k₀ - r) (k₀ + r) := fun x hx ↦ by
        have := hk'_r₁.trans_le (min_le_left _ _)
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      obtain ⟨y, hy0, hy_mem, hy_deriv⟩ :=
        ODE.exists_hasDerivWithinAt_Icc_of_continuousOn
          (F := fun _ x ↦ f x) (t₀ := (0 : ℝ)) (x₀ := k')
          hT (half_pos hr) hMf.le hMT
          ((hF.continuousOn.mono fun x hx ↦ by
            have hx1 : k₀ - r ≤ x := (hbox_sub hx).1
            dsimp [r] at hx1
            change 0 ≤ x
            linarith [min_le_left (k₀ / 2) (r_f / 2)]).comp
            continuousOn_snd fun _ hp ↦ hp.2)
          (fun _ _ x hx ↦ ((hMf₀ x (hbox_sub hx)).trans (le_max_left Mf₀ 0)).trans
            (by dsimp [Mf]; linarith))
      rw [zero_add] at hy_mem hy_deriv
      have hy_cont : ContinuousOn y (Icc 0 T) := fun s hs ↦ (hy_deriv s hs).continuousWithinAt
      have hfy_cont : ContinuousOn (fun q ↦ f (y q)) (Icc 0 T) :=
        hF.continuousOn.comp hy_cont fun q hq ↦ by
          have hy1 : k₀ - r ≤ y q := (hbox_sub (hy_mem q hq)).1
          dsimp [r] at hy1
          change 0 ≤ y q
          linarith [min_le_left (k₀ / 2) (r_f / 2)]
      have hy_eq : ∀ s ∈ Icc 0 T, y s = k' + ∫ q in (0 : ℝ)..s, f (y q) := by
        intro s hs
        have hftc : (∫ q in (0 : ℝ)..s, f (y q)) = y s - y 0 :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
            (hy_cont.mono (Icc_subset_Icc_right hs.2))
            (fun q hq ↦ (hy_deriv q ⟨hq.1.le, hq.2.le.trans hs.2⟩).hasDerivAt
              (Icc_mem_nhds hq.1 (hq.2.trans_le hs.2)))
            (hfy_cont.mono (uIcc_of_le hs.1 ▸ Icc_subset_Icc_right hs.2)).intervalIntegrable
        linarith [hy0]
      have hyT_lt : y T < k₀ := by
        have h1 := hy_eq T ⟨hT.le, le_rfl⟩
        have hint_le : (∫ q in (0 : ℝ)..T, f (y q)) ≤ T * (-m) := by
          have := intervalIntegral.integral_mono_on (μ := volume) hT.le
            ((hfy_cont.mono (uIcc_of_le hT.le ▸ Subset.rfl)).intervalIntegrable)
            intervalIntegrable_const fun q hq ↦ hf_neg_box (y q) (hbox_sub (hy_mem q hq))
          rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at this
          exact this
        have hmT : T * (-m) = -2 * (k' - k₀) := by dsimp [T]; field_simp [hm.ne']
        linarith
      obtain ⟨τ, hτ_mem, hyτ⟩ :=
        intermediate_value_Icc' hT.le hy_cont ⟨hyT_lt.le, by linarith [hy0]⟩
      have hτ_pos : 0 < τ := lt_of_le_of_ne hτ_mem.1 (fun h ↦ by rw [← h, hy0] at hyτ; linarith)
      have hy_in_k0_k' : ∀ s ∈ Icc 0 τ, y s ∈ Icc k₀ k' := by
        intro s hs
        have h_up : y s ≤ k' := by
          rw [hy_eq s ⟨hs.1, hs.2.trans hτ_mem.2⟩]
          have hint_np : (∫ q in (0 : ℝ)..s, f (y q)) ≤ 0 := by
            have := intervalIntegral.integral_mono_on (μ := volume)
              (g := fun _ : ℝ ↦ (0 : ℝ)) hs.1
              (hfy_cont.mono
                (uIcc_of_le hs.1 ▸ Icc_subset_Icc_right (hs.2.trans hτ_mem.2))).intervalIntegrable
              continuousOn_const.intervalIntegrable fun q hq ↦ by
                have := hf_neg_box (y q)
                  (hbox_sub (hy_mem q ⟨hq.1, hq.2.trans (hs.2.trans hτ_mem.2)⟩))
                linarith
            rwa [intervalIntegral.integral_const, smul_eq_mul, mul_zero] at this
          linarith
        have h_lo : k₀ ≤ y s := by
          rw [← hyτ, hy_eq τ hτ_mem, hy_eq s ⟨hs.1, hs.2.trans hτ_mem.2⟩]
          have hi_0s : IntervalIntegrable (fun q ↦ f (y q)) volume 0 s :=
            (hfy_cont.mono
              (uIcc_of_le hs.1 ▸ Icc_subset_Icc_right (hs.2.trans hτ_mem.2))).intervalIntegrable
          have hi_sτ : IntervalIntegrable (fun q ↦ f (y q)) volume s τ :=
            (hfy_cont.mono
              (uIcc_of_le hs.2 ▸ Icc_subset_Icc hs.1 hτ_mem.2)).intervalIntegrable
          rw [← intervalIntegral.integral_add_adjacent_intervals hi_0s hi_sτ]
          have hint_np : (∫ q in s..τ, f (y q)) ≤ 0 := by
            have := intervalIntegral.integral_mono_on (μ := volume)
              (g := fun _ : ℝ ↦ (0 : ℝ)) hs.2
              (hfy_cont.mono
                (uIcc_of_le hs.2 ▸ Icc_subset_Icc hs.1 hτ_mem.2)).intervalIntegrable
              continuousOn_const.intervalIntegrable fun q hq ↦ by
                have := hf_neg_box (y q)
                  (hbox_sub (hy_mem q ⟨hs.1.trans hq.1, hq.2.trans hτ_mem.2⟩))
                linarith
            rwa [intervalIntegral.integral_const, smul_eq_mul, mul_zero] at this
          linarith
        exact ⟨h_lo, h_up⟩
      obtain ⟨v₀, hv₀⟩ := hopt.finite
      have hfin₀ := finite_parts_of_discountedUtility_eq_coe
        hopt.isAdmissible.integralDefined hv₀
      have hadm_a := isAdmissible_concat_Icc hR hU hF hτ_pos hy0
        (fun s hs ↦ by linarith [(hy_in_k0_k' s hs).1])
        (hy_cont.mono (Icc_subset_Icc_right hτ_mem.2))
        (fun _ _ ↦ le_rfl) continuousOn_const (measurable_const (a := u 0))
        (fun s hs ↦ by simpa using hy_eq s ⟨hs.1, hs.2.trans hτ_mem.2⟩)
        (hyτ ▸ hopt.isAdmissible) hfin₀
      have hev6 := eval6_bellman_ineq hU hF (hk₀.trans hk'_gt) hadm_a hτ_pos
        (by rw [concatFun_of_le y kstar le_rfl, hyτ]; exact hk₀)
        (fun s hs ↦ by
          rw [concatFun_of_le _ _ hs.2, hu0_coe]; exact EReal.bot_lt_coe u₀)
        (((Real.continuous_exp.comp
          ((continuous_const (y := -ρ)).mul continuous_id)).mul_const u₀).intervalIntegrable 0 τ
            |>.congr fun s hs ↦ by
              rw [uIoc_of_le hτ_pos.le] at hs
              simp [concatFun_of_le _ _ hs.2, hu0_coe]) hfin
      obtain ⟨vk', hvk'⟩ := hfin k' (hk₀.trans hk'_gt)
      dsimp [V]
      rw [hvk', EReal.coe_le_coe_iff, concatFun_of_le y kstar le_rfl, hyτ] at hev6
      have hcongr_u0 : (∫ s in (0 : ℝ)..τ, Real.exp (-ρ * s) * u₀) =
          ∫ s in (0 : ℝ)..τ,
            Real.exp (-ρ * s) * (u (concatFun (fun _ ↦ (0 : ℝ)) cstar τ s)).toReal :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le hτ_pos.le] at hs
          rw [concatFun_of_le _ _ hs.2, hu0_coe, EReal.toReal_coe]
      rw [← hcongr_u0] at hev6
      have hf_close : ∀ s ∈ Icc 0 τ, |f (y s) - f k₀| < η_f := fun s hs ↦ by
        have hys := hy_in_k0_k' s hs
        have hb := hδ_f_sub ⟨by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hys.1)]
          linarith [hys.2, hk'_lt, min_le_right r₁ (min (δ_f / 2) (m * η_τ / (4 * ρ))),
            min_le_left (δ_f / 2) (m * η_τ / (4 * ρ))], hk₀.le.trans hys.1⟩
        rwa [mem_preimage, Metric.mem_ball, Real.dist_eq] at hb
      have hint_f_bounds : (f k₀ - η_f) * τ ≤ k₀ - k' ∧ k₀ - k' ≤ (f k₀ + η_f) * τ := by
        have heq_k : k₀ - k' = ∫ s in (0 : ℝ)..τ, f (y s) := by
          linarith [hyτ, hy_eq τ hτ_mem]
        rw [heq_k]
        have hf_int : IntervalIntegrable (fun s ↦ f (y s)) volume 0 τ :=
          (hfy_cont.mono
            (uIcc_of_le hτ_pos.le ▸ Icc_subset_Icc_right hτ_mem.2)).intervalIntegrable
        have h1 : (∫ s in (0 : ℝ)..τ, (f k₀ - η_f)) ≤ ∫ s in (0 : ℝ)..τ, f (y s) :=
          intervalIntegral.integral_mono_on hτ_pos.le intervalIntegrable_const hf_int
            fun s hs ↦ by linarith [(abs_lt.mp (hf_close s hs)).1]
        have h2 : (∫ s in (0 : ℝ)..τ, f (y s)) ≤ ∫ s in (0 : ℝ)..τ, (f k₀ + η_f) :=
          intervalIntegral.integral_mono_on hτ_pos.le hf_int intervalIntegrable_const
            fun s hs ↦ by linarith [(abs_lt.mp (hf_close s hs)).2]
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1 h2
        exact ⟨by linarith, by linarith⟩
      have hsl : slope V k₀ k' ≤ derivWithin V (Ioi k₀) k₀ :=
        hV_conc.slope_le_rightDeriv hk₀ (hk₀.trans hk'_gt) hk'_gt
          (hV_conc.hasDerivWithinAt_rightDeriv_of_mem_interior hk₀_int).differentiableWithinAt
      rw [slope_def_field] at hsl
      have hnum_ge : V k' - V k₀ ≥
          (u₀ - ρ * V k₀) * ((1 - Real.exp (-ρ * τ)) / ρ) := by
        have hint_u0 : (∫ s in (0 : ℝ)..τ, Real.exp (-ρ * s) * u₀) =
            u₀ * ((1 - Real.exp (-ρ * τ)) / ρ) := by
          have hd : ∀ s ∈ uIcc 0 τ,
              HasDerivAt (fun q : ℝ ↦ (-u₀ / ρ) * Real.exp (-ρ * q))
                (Real.exp (-ρ * s) * u₀) s := by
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
        have h1 :
            V k' - V k₀ ≥ u₀ * ((1 - Real.exp (-ρ * τ)) / ρ) - (1 - Real.exp (-ρ * τ)) * V k₀ := by
          dsimp [V]; rw [hVk']; linarith
        have h2 : u₀ * ((1 - Real.exp (-ρ * τ)) / ρ) - (1 - Real.exp (-ρ * τ)) * V k₀ =
            (u₀ - ρ * V k₀) * ((1 - Real.exp (-ρ * τ)) / ρ) := by
          field_simp [hR.ne']
        rwa [h2] at h1
      have hρτ_le : ρ * τ ≤ η_τ := by
        have hk'_b : k' - k₀ < m * η_τ / (4 * ρ) := by
          linarith [min_le_right r₁ (min (δ_f / 2) (m * η_τ / (4 * ρ))),
            min_le_right (δ_f / 2) (m * η_τ / (4 * ρ))]
        have hT_b : T < η_τ / (2 * ρ) := by
          dsimp [T]
          have := (lt_div_iff₀ (show (0 : ℝ) < 4 * ρ by positivity)).mp hk'_b
          rw [div_lt_div_iff₀ hm (by positivity)]; linarith
        have := mul_le_mul_of_nonneg_left (hτ_mem.2.trans hT_b.le) hR.le
        have hcancel : ρ * (η_τ / (2 * ρ)) = η_τ / 2 := by field_simp [hR.ne']
        linarith [min_le_left (1 : ℝ) (ε * m / (2 * (|ρ * V k₀ - u₀| + 1)))]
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
      have hτ_le_k : τ ≤ (k' - k₀) / m := by
        have hfl : η_f ≤ m / 2 := min_le_left _ _
        have : m * τ ≤ k' - k₀ := by dsimp [m] at hfl ⊢; nlinarith [hint_f_bounds.2]
        exact (le_div_iff₀ hm).mpr (by linarith [mul_comm m τ])
      have hk_diff_abs : |(-f k₀) * τ - (k' - k₀)| ≤ η_f * τ := by
        rw [abs_le]; constructor <;> linarith [hint_f_bounds.1, hint_f_bounds.2]
      have hstep_est : ((ρ * V k₀ - u₀) / f k₀) * (k' - k₀) - ε * (k' - k₀) ≤
          (u₀ - ρ * V k₀) * ((1 - Real.exp (-ρ * τ)) / ρ) := by
        have hcoeff : (ρ * V k₀ - u₀) / f k₀ = (u₀ - ρ * V k₀) / (-f k₀) := by
          rw [← neg_div_neg_eq]; ring
        rw [hcoeff]
        have he1 : |((u₀ - ρ * V k₀) / (-f k₀)) * (k' - k₀) - (u₀ - ρ * V k₀) * τ| ≤
            (|ρ * V k₀ - u₀| / (-f k₀)) * η_f * τ := by
          have hid : ((u₀ - ρ * V k₀) / (-f k₀)) * (k' - k₀) - (u₀ - ρ * V k₀) * τ =
              ((u₀ - ρ * V k₀) / (-f k₀)) * ((k' - k₀) - (-f k₀) * τ) := by
            field_simp [hf_neg.ne]; ring
          rw [hid, abs_mul, abs_div, abs_of_pos (neg_pos.mpr hf_neg),
            abs_sub_comm (k' - k₀), abs_sub_comm u₀ (ρ * V k₀)]
          exact (mul_le_mul_of_nonneg_left hk_diff_abs
            (div_nonneg (abs_nonneg (ρ * V k₀ - u₀)) (neg_nonneg.mpr hf_neg.le))).trans_eq
            (mul_assoc _ _ _).symm
        have he2 : |(u₀ - ρ * V k₀) * τ - (u₀ - ρ * V k₀) * ((1 - Real.exp (-ρ * τ)) / ρ)| ≤
            |ρ * V k₀ - u₀| * η_τ * τ := by
          have hid : (u₀ - ρ * V k₀) * τ - (u₀ - ρ * V k₀) * ((1 - Real.exp (-ρ * τ)) / ρ) =
              (u₀ - ρ * V k₀) * ((ρ * τ - (1 - Real.exp (-ρ * τ))) / ρ) := by
            field_simp [hR.ne']
          rw [hid, abs_mul, abs_div, abs_of_pos hR, abs_of_nonneg hexp_err.1,
            abs_sub_comm u₀ (ρ * V k₀)]
          have hdiv_b : (ρ * τ - (1 - Real.exp (-ρ * τ))) / ρ ≤ η_τ * τ := by
            rw [div_le_iff₀ hR]; linarith [hexp_err.2]
          exact (mul_le_mul_of_nonneg_left hdiv_b (abs_nonneg _)).trans_eq (mul_assoc _ _ _).symm
        have hb1 : (|ρ * V k₀ - u₀| / (-f k₀)) * η_f ≤ ε * m / 2 := by
          have h1 : η_f ≤ ε * (-f k₀) * m / (2 * (|ρ * V k₀ - u₀| + 1)) := min_le_right _ _
          have hpos1 : 0 < 2 * (|ρ * V k₀ - u₀| + 1) := by positivity
          calc (|ρ * V k₀ - u₀| / (-f k₀)) * η_f
              ≤ (|ρ * V k₀ - u₀| / (-f k₀)) * (ε * (-f k₀) * m / (2 * (|ρ * V k₀ - u₀| + 1))) :=
                mul_le_mul_of_nonneg_left h1 (div_nonneg (abs_nonneg _) (neg_nonneg.mpr hf_neg.le))
            _ = (ε * m / 2) * (|ρ * V k₀ - u₀| / (|ρ * V k₀ - u₀| + 1)) := by
                field_simp [hf_neg.ne]
            _ ≤ (ε * m / 2) * 1 := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                rw [div_le_one (by positivity)]; linarith [abs_nonneg (ρ * V k₀ - u₀)]
            _ = ε * m / 2 := mul_one _
        have hb2 : |ρ * V k₀ - u₀| * η_τ ≤ ε * m / 2 := by
          have h1 : η_τ ≤ ε * m / (2 * (|ρ * V k₀ - u₀| + 1)) := min_le_right _ _
          calc |ρ * V k₀ - u₀| * η_τ
              ≤ |ρ * V k₀ - u₀| * (ε * m / (2 * (|ρ * V k₀ - u₀| + 1))) :=
                mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
            _ = (ε * m / 2) * (|ρ * V k₀ - u₀| / (|ρ * V k₀ - u₀| + 1)) := by field_simp
            _ ≤ (ε * m / 2) * 1 := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                rw [div_le_one (by positivity)]; linarith [abs_nonneg (ρ * V k₀ - u₀)]
            _ = ε * m / 2 := mul_one _
        have htot_τ : ((|ρ * V k₀ - u₀| / (-f k₀)) * η_f + |ρ * V k₀ - u₀| * η_τ) * τ ≤
            ε * (k' - k₀) := by
          calc ((|ρ * V k₀ - u₀| / (-f k₀)) * η_f + |ρ * V k₀ - u₀| * η_τ) * τ
              ≤ (ε * m / 2 + ε * m / 2) * τ :=
                mul_le_mul_of_nonneg_right (add_le_add hb1 hb2) hτ_pos.le
            _ = ε * (m * τ) := by ring
            _ ≤ ε * (k' - k₀) := mul_le_mul_of_nonneg_left
                (by linarith [mul_comm m τ, (le_div_iff₀ hm).mp hτ_le_k]) hε.le
        have h1_abs := (abs_le.mp he1).1
        have h2_abs := (abs_le.mp he2).1
        have he12 : ((u₀ - ρ * V k₀) / (-f k₀)) * (k' - k₀) -
            (u₀ - ρ * V k₀) * ((1 - Real.exp (-ρ * τ)) / ρ) ≤
            (|ρ * V k₀ - u₀| / (-f k₀)) * η_f * τ + |ρ * V k₀ - u₀| * η_τ * τ := by
          have h1u := (abs_le.mp he1).2
          have h2u := (abs_le.mp he2).2
          linarith
        linarith
      have hdiv_k : ((ρ * V k₀ - u₀) / f k₀) - ε ≤ (V k' - V k₀) / (k' - k₀) := by
        rw [le_div_iff₀ hk'_diff]
        have hmul_c : ((ρ * V k₀ - u₀) / f k₀ - ε) * (k' - k₀) =
            ((ρ * V k₀ - u₀) / f k₀) * (k' - k₀) - ε * (k' - k₀) := by ring
        linarith
      linarith
    exact hl_le.trans hr_ge
  · -- Subcase 1b(ii): `f k₀ = 0` (contradiction with `u` non-constant)
    exfalso
    rw [hf_zero] at hks_lim
    obtain ⟨Lv₀, hLv₀⟩ :=
      (hV_conc.locallyLipschitzOn_interior.mono
        fun z (hz : z ∈ Icc (k₀ / 2) (3 * k₀ / 2)) ↦ by
          rw [interior_Ioi]; have hz1 : k₀ / 2 ≤ z := hz.1; change 0 < z
          linarith [hk₀]).exists_lipschitzOnWith_of_compact isCompact_Icc
    have hV_zero : Tendsto (fun t ↦ (V (kstar t) - V k₀) / t) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by simpa using hks_lim.norm.const_mul (Lv₀ : ℝ))
      filter_upwards [hks_lim.eventually (Metric.ball_mem_nhds 0 (half_pos hk₀)),
        Ioo_mem_nhdsGT zero_lt_one] with t hball ht
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos ht.1] at hball
      have hdiff_b : |kstar t - k₀| < k₀ / 2 := by
        have := (div_lt_iff₀ ht.1).mp hball
        nlinarith [ht.2]
      have hmem : kstar t ∈ Icc (k₀ / 2) (3 * k₀ / 2) := by
        have := abs_le.mp hdiff_b.le; exact ⟨by linarith [this.1], by linarith [this.2]⟩
      have hd := hLv₀.dist_le_mul (kstar t) hmem k₀ ⟨by linarith, by linarith⟩
      rw [Real.dist_eq, Real.dist_eq] at hd
      rw [Real.norm_eq_abs, abs_div, abs_of_pos ht.1, div_le_iff₀ ht.1]
      calc |V (kstar t) - V k₀| ≤ (Lv₀ : ℝ) * |kstar t - k₀| := hd
        _ = (Lv₀ : ℝ) * (|kstar t - k₀| / t) * t := by field_simp [ht.1.ne']
    have hVk₀ : V k₀ = u₀ / ρ := by
      have heq := tendsto_nhds_unique hV_lim hV_zero
      field_simp [hR.ne'] at heq ⊢
      linarith
    obtain ⟨tstar, htstar, y, _, hy_box, _, hy_bell⟩ :=
      exists_const_c_traj hR hU hF hex hk₀ hc_pos_gt.le (hU.bot_lt hc_pos_gt)
    have hyt_pos : 0 < y tstar := by linarith [(hy_box tstar ⟨htstar.le, le_rfl⟩).1]
    have h1 := hy_bell tstar ⟨htstar, le_rfl⟩
    have h2 : u₀ / ρ ≤ V (y tstar) := hV_ge_const (y tstar) hyt_pos
    have hint_c : (∫ s in (0 : ℝ)..tstar, Real.exp (-ρ * s) * (u c_pos).toReal) =
        (u c_pos).toReal * ((1 - Real.exp (-ρ * tstar)) / ρ) := by
      have hd : ∀ s ∈ uIcc 0 tstar,
          HasDerivAt (fun q : ℝ ↦ (-(u c_pos).toReal / ρ) * Real.exp (-ρ * q))
            (Real.exp (-ρ * s) * (u c_pos).toReal) s := by
        intro s _
        have h1 : HasDerivAt (fun q : ℝ ↦ -ρ * q) (-ρ) s := by
          simpa using (hasDerivAt_id s).const_mul (-ρ)
        refine (((Real.hasDerivAt_exp (-ρ * s)).comp s h1).const_mul
          (-(u c_pos).toReal / ρ)).congr_deriv ?_
        field_simp [hR.ne']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_const.mul (Real.continuous_exp.comp
          ((continuous_const (y := -ρ)).mul continuous_id))).intervalIntegrable 0 tstar |>.congr
            fun s _ ↦ by dsimp; ring)]
      simp only [mul_zero, Real.exp_zero]; field_simp [hR.ne']; ring
    dsimp [V] at hVk₀ h2
    rw [hint_c, hVk₀] at h1
    have hu_gt : u₀ < (u c_pos).toReal := by
      have hlt := hu_lt_pos c_pos hc_pos_gt
      rw [hu0_coe, ← hU.coe_toReal hc_pos_gt, EReal.coe_lt_coe_iff] at hlt
      exact hlt
    have hρ_pos : 0 < ρ := hR
    have hexp_lt1 : Real.exp (-ρ * tstar) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    have hcontra : 0 < ((u c_pos).toReal - u₀) * ((1 - Real.exp (-ρ * tstar)) / ρ) :=
      mul_pos (sub_pos.mpr hu_gt) (div_pos (sub_pos.mpr hexp_lt1) hR)
    have h_alg : (u c_pos).toReal * ((1 - Real.exp (-ρ * tstar)) / ρ) +
        Real.exp (-ρ * tstar) * (u₀ / ρ) - u₀ / ρ =
        ((u c_pos).toReal - u₀) * ((1 - Real.exp (-ρ * tstar)) / ρ) := by
      field_simp [hR.ne']; ring
    nlinarith [Real.exp_pos (-ρ * tstar)]
  · -- Subcase 1b(iii): `0 < f k₀`
    set p₀ : ℝ := derivWithin V (Ioi k₀) k₀
    have hp₀_eq : p₀ = (ρ * V k₀ - u₀) / f k₀ :=
      rightDeriv_eq_of_cs0 hR hU hF hfin hV_conc hu0_coe hk₀ hf_pos hopt hcstar_cont hc0_eq
    have hdu_le_p₀ : ∀ c' > 0, deriv ur c' ≤ p₀ := by
      have hur_small : ∀ c ∈ Ioo 0 (f k₀), ur c - u₀ ≤ c * p₀ := by
        intro c hc
        obtain ⟨tstar, htstar, y, hy0, hy_box, hy_deriv, hy_bell⟩ :=
          exists_const_c_traj hR hU hF hex hk₀ hc.1.le (hU.bot_lt hc.1)
        have hy_cont : ContinuousOn y (Icc 0 tstar) := fun s hs ↦ (hy_deriv s hs).continuousWithinAt
        have hy_lim : Tendsto (fun t ↦ (y t - k₀) / t) (𝓝[>] 0) (𝓝 (f k₀ - c)) := by
          have hg_c : ContinuousOn (fun s ↦ f (y s) - c) (Icc 0 tstar) :=
            ((hF.continuousOn.comp hy_cont fun s (hs : s ∈ Icc 0 tstar) ↦ by
              have := (hy_box s hs).1; change 0 ≤ y s; linarith).sub continuousOn_const)
          have ht0 := tendsto_integral_div_nhdsGT_zero htstar hg_c
          have hg0 : f (y 0) - c = f k₀ - c := by rw [hy0]
          rw [hg0] at ht0
          refine ht0.congr' ?_
          filter_upwards [Ioo_mem_nhdsGT htstar] with t ht
          have hftc : (∫ s in (0 : ℝ)..t, (f (y s) - c)) = y t - y 0 :=
            intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1.le
              (hy_cont.mono (Icc_subset_Icc_right ht.2.le))
              (fun s hs ↦ (hy_deriv s ⟨hs.1.le, hs.2.le.trans ht.2.le⟩).hasDerivAt
                (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2.le)))
              (hg_c.mono (uIcc_of_le ht.1.le ▸ Icc_subset_Icc_right ht.2.le)).intervalIntegrable
          rw [hftc, hy0]
        have hk₀_int : k₀ ∈ interior (Ioi (0 : ℝ)) := by rw [interior_Ioi]; exact hk₀
        have hsl_V : Tendsto (slope V k₀) (𝓝[>] k₀) (𝓝 p₀) := by
          have hs := hasDerivWithinAt_iff_tendsto_slope.mp
            (hV_conc.hasDerivWithinAt_rightDeriv_of_mem_interior hk₀_int)
          have hset : Ioi k₀ \ {k₀} = Ioi k₀ := by
            ext z; simp only [Set.mem_sdiff, mem_Ioi, mem_singleton_iff, and_iff_left_iff_imp]
            intro hz; exact ne_of_gt hz
          rwa [hset] at hs
        have hy_tend_gt : Tendsto y (𝓝[>] 0) (𝓝[>] k₀) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within y ?_ ?_
          · have h1 : Tendsto (fun t ↦ ((y t - k₀) / t) * t + k₀)
                (𝓝[>] 0) (𝓝 ((f k₀ - c) * 0 + k₀)) :=
              (hy_lim.mul continuous_id.continuousWithinAt).add tendsto_const_nhds
            rw [mul_zero, zero_add] at h1
            refine h1.congr' ?_
            filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
            rw [div_mul_cancel₀ _ ht.ne', sub_add_cancel]
          · filter_upwards [hy_lim.eventually (lt_mem_nhds (sub_pos.mpr hc.2)),
              self_mem_nhdsWithin] with t hgt (ht : 0 < t)
            have := (lt_div_iff₀ ht).mp hgt
            change k₀ < y t; linarith
        have hVy_lim : Tendsto (fun t ↦ (V (y t) - V k₀) / t)
            (𝓝[>] 0) (𝓝 (p₀ * (f k₀ - c))) := by
          refine ((hsl_V.comp hy_tend_gt).mul hy_lim).congr' ?_
          filter_upwards [hy_tend_gt.eventually self_mem_nhdsWithin,
            self_mem_nhdsWithin] with t (hgt : k₀ < y t) (ht : 0 < t)
          dsimp only [Function.comp_apply]
          rw [slope_def_field, div_mul_div_cancel₀ (sub_ne_zero.mpr hgt.ne')]
        have h_ev : ∀ᶠ t in 𝓝[>] 0,
            ur c * ((1 - Real.exp (-ρ * t)) / (ρ * t)) ≤
              ((1 - Real.exp (-ρ * t)) / t) * V k₀ -
                Real.exp (-ρ * t) * ((V (y t) - V k₀) / t) := by
          filter_upwards [Ioo_mem_nhdsGT htstar] with t ht
          have h1 := hy_bell t ⟨ht.1, ht.2.le⟩
          have hint_c : (∫ s in (0 : ℝ)..t, Real.exp (-ρ * s) * (u c).toReal) =
              ur c * ((1 - Real.exp (-ρ * t)) / ρ) := by
            have hd' : ∀ s ∈ uIcc 0 t,
                HasDerivAt (fun q : ℝ ↦ (-(u c).toReal / ρ) * Real.exp (-ρ * q))
                  (Real.exp (-ρ * s) * (u c).toReal) s := by
              intro s _
              have h1' : HasDerivAt (fun q : ℝ ↦ -ρ * q) (-ρ) s := by
                simpa using (hasDerivAt_id s).const_mul (-ρ)
              refine (((Real.hasDerivAt_exp (-ρ * s)).comp s h1').const_mul
                (-(u c).toReal / ρ)).congr_deriv ?_
              field_simp [hR.ne']
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd'
              ((continuous_const.mul (Real.continuous_exp.comp
                ((continuous_const (y := -ρ)).mul continuous_id))).intervalIntegrable 0 t |>.congr
                  fun s _ ↦ by dsimp; ring)]
            simp only [mul_zero, Real.exp_zero]; rw [hur_def]; field_simp [hR.ne']; ring
          rw [hint_c] at h1
          dsimp only [V]
          refine le_of_mul_le_mul_right ?_ ht.1
          have hmul : ur c * ((1 - Real.exp (-ρ * t)) / (ρ * t)) * t =
              ur c * ((1 - Real.exp (-ρ * t)) / ρ) := by
            field_simp [hR.ne', ht.1.ne']
          have hrhs : (((1 - Real.exp (-ρ * t)) / t) * valueFunctionReal ρ u f k₀ -
              Real.exp (-ρ * t) *
                ((valueFunctionReal ρ u f (y t) - valueFunctionReal ρ u f k₀) / t)) * t =
                valueFunctionReal ρ u f k₀ -
                  Real.exp (-ρ * t) * valueFunctionReal ρ u f (y t) := by
            field_simp [ht.1.ne']; ring
          linarith
        have hlim_l : Tendsto (fun t ↦ ur c * ((1 - Real.exp (-ρ * t)) / (ρ * t)))
            (𝓝[>] 0) (𝓝 (ur c)) := by
          have h1 : Tendsto (fun t ↦ ((1 - Real.exp (-ρ * t)) / t) / ρ) (𝓝[>] 0) (𝓝 (ρ / ρ)) :=
            (tendsto_one_sub_exp_mul_div_zero ρ).div_const ρ
          rw [div_self hR.ne'] at h1
          have h2 := h1.const_mul (ur c)
          rw [mul_one] at h2
          refine h2.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t _
          field_simp [hR.ne']
        have hexp_id : Tendsto (fun t : ℝ ↦ Real.exp (-ρ * t)) (𝓝[>] 0) (𝓝 1) := by
          have hc_e : Continuous (fun t : ℝ ↦ Real.exp (-ρ * t)) :=
            Real.continuous_exp.comp (continuous_const.mul continuous_id)
          exact (hc_e.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)).tendsto.trans (by simp)
        have hlim_r : Tendsto (fun t ↦ ((1 - Real.exp (-ρ * t)) / t) * V k₀ -
            Real.exp (-ρ * t) * ((V (y t) - V k₀) / t))
            (𝓝[>] 0) (𝓝 (ρ * V k₀ - p₀ * (f k₀ - c))) := by
          have h1 := ((tendsto_one_sub_exp_mul_div_zero ρ).mul_const (V k₀)).sub
            (hexp_id.mul hVy_lim)
          simpa using h1
        have h_ineq_lim := le_of_tendsto_of_tendsto hlim_l hlim_r h_ev
        have hρV : ρ * V k₀ = f k₀ * p₀ + u₀ := by
          rw [hp₀_eq]; field_simp [hf_pos.ne']; ring
        linarith
      intro c' hc'
      have hsmall_case : ∀ c ∈ Ioo 0 (f k₀), deriv ur c ≤ p₀ := by
        intro c hc
        have hstep_n : ∀ n : ℕ,
            deriv ur c * (c - c / ((n : ℝ) + 2)) ≤ c * p₀ := by
          intro n
          let c₁ : ℝ := c / ((n : ℝ) + 2)
          have hc₁_pos : 0 < c₁ := div_pos hc.1 (by positivity)
          have hc₁_lt : c₁ < c := (div_lt_iff₀ (by positivity)).mpr (by nlinarith [hc.1])
          have hconc := concaveOn_sub_le_deriv_mul hU.concaveOn_toReal
            (by rw [interior_Ioi]; exact hc.1) hc₁_pos (by
              have hd := hur_diff c hc.1; rwa [hur_def] at hd)
          have hu_ge : u₀ ≤ ur c₁ := by
            have hge := hU.monotoneOn le_rfl hc₁_pos.le hc₁_pos.le
            rw [hu0_coe, ← hU.coe_toReal hc₁_pos, EReal.coe_le_coe_iff] at hge
            rwa [hur_def]
          have hur_c := hur_small c hc
          rw [hur_def] at hur_c
          have hder_eq : deriv (fun x ↦ (u x).toReal) c = deriv ur c := by rw [hur_def]
          rw [hder_eq] at hconc
          rw [hur_def] at hu_ge
          linarith
        have htend_n : Tendsto (fun n : ℕ ↦ deriv ur c * (c - c / ((n : ℝ) + 2)))
            atTop (𝓝 (deriv ur c * c)) := by
          have h0 : Tendsto (fun n : ℕ ↦ c / ((n : ℝ) + 2)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa using (tendsto_const_nhds.sub h0).const_mul (deriv ur c)
        have hmul_le : deriv ur c * c ≤ c * p₀ :=
          le_of_tendsto htend_n (Eventually.of_forall hstep_n)
        exact (mul_le_mul_iff_of_pos_left hc.1).mp (by linarith)
      rcases lt_or_ge c' (f k₀) with hlt | hge
      · exact hsmall_case c' ⟨hc', hlt⟩
      · let c₂ : ℝ := f k₀ / 2
        have hc₂ : c₂ ∈ Ioo 0 (f k₀) := ⟨half_pos hf_pos, half_lt_self hf_pos⟩
        have hanti := hU.concaveOn_toReal.antitoneOn_deriv
          (fun z hz ↦ by have hd := hur_diff z hz; rwa [hur_def] at hd)
        have hanti_le := hanti hc₂.1 hc' (by dsimp [c₂]; linarith)
        rw [← hur_def] at hanti_le
        exact hanti_le.trans (hsmall_case c₂ hc₂)
    obtain ⟨r_f, hr_f, hf_sub⟩ := Metric.mem_nhdsWithin_iff.mp
      (hF.continuousOn k₀ hk₀.le (Ioi_mem_nhds (half_lt_self hf_pos)))
    let r' : ℝ := min (k₀ / 2) (r_f / 2)
    have hr' : 0 < r' := lt_min (half_pos hk₀) (half_pos hr_f)
    have hf_pos_left : ∀ k' ∈ Ioo (k₀ - r') k₀, 0 < f k' := fun k' hk' ↦ by
      have hm_b := hf_sub ⟨by
        rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hk'.2)]
        have hk1 : k₀ - r' < k' := hk'.1
        dsimp [r'] at hk1
        linarith [min_le_right (k₀ / 2) (r_f / 2)], by
        have hk1 : k₀ - r' < k' := hk'.1
        dsimp [r'] at hk1
        change 0 ≤ k'
        linarith [min_le_left (k₀ / 2) (r_f / 2)]⟩
      linarith [half_pos hf_pos, mem_Ioi.mp hm_b]
    have hk₀_int : k₀ ∈ interior (Ioi (0 : ℝ)) := by rw [interior_Ioi]; exact hk₀
    by_cases hex_pos_c : ∃ k' ∈ Ioo (k₀ - r') k₀, ∃ ks' cs',
        IsOptimalSolution ρ u f k' ks' cs' ∧ ContinuousOn cs' (Ici 0) ∧ 0 < cs' 0
    · obtain ⟨k', hk', ks', cs', hopt', hcs'_cont, hcs'0⟩ := hex_pos_c
      have hk'_pos : 0 < k' := by
        have hk1 : k₀ - r' < k' := hk'.1
        dsimp [r'] at hk1
        linarith [min_le_left (k₀ / 2) (r_f / 2)]
      have hk'_int : k' ∈ interior (Ioi (0 : ℝ)) := by rw [interior_Ioi]; exact hk'_pos
      obtain ⟨hdiff', hderiv'⟩ := hdiff_of_cstar_pos hk'_pos hopt' hcs'_cont hcs'0
      have hsl : derivWithin V (Iio k₀) k₀ ≤ slope V k' k₀ :=
        hV_conc.leftDeriv_le_slope hk'_pos hk₀ hk'.2
          (hV_conc.hasDerivWithinAt_leftDeriv_of_mem_interior hk₀_int).differentiableWithinAt
      have hconc_k' := concaveOn_sub_le_deriv_mul hV_conc hk'_int hk₀ hdiff'
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hk'.2)] at hsl
      have h_le_d' : derivWithin V (Iio k₀) k₀ ≤ deriv V k' :=
        (mul_le_mul_iff_of_pos_right (sub_pos.mpr hk'.2)).mp (hsl.trans hconc_k')
      exact h_le_d'.trans (hderiv' ▸ hdu_le_p₀ (cs' 0) hcs'0)
    · push Not at hex_pos_c
      have h_ev : ∀ᶠ k' in 𝓝[<] k₀,
          derivWithin V (Iio k₀) k₀ ≤ (ρ * V k' - u₀) / f k' := by
        filter_upwards [Ioo_mem_nhdsLT (by linarith : k₀ - r' < k₀)] with k' hk'
        have hk'_pos : 0 < k' := by
          have hk1 : k₀ - r' < k' := hk'.1
          dsimp [r'] at hk1
          linarith [min_le_left (k₀ / 2) (r_f / 2)]
        have hk'_int : k' ∈ interior (Ioi (0 : ℝ)) := by rw [interior_Ioi]; exact hk'_pos
        obtain ⟨ks', cs', hopt', hcs'_cont⟩ := hex k' hk'_pos
        have hcs'0 : cs' 0 = 0 :=
          le_antisymm (hex_pos_c k' hk' ks' cs' hopt' hcs'_cont)
            (hopt'.isAdmissible.c_nonneg le_rfl)
        have hr_eq := rightDeriv_eq_of_cs0 hR hU hF hfin hV_conc hu0_coe hk'_pos
          (hf_pos_left k' hk') hopt' hcs'_cont hcs'0
        have hsl1 : derivWithin V (Iio k₀) k₀ ≤ slope V k' k₀ :=
          hV_conc.leftDeriv_le_slope hk'_pos hk₀ hk'.2
            (hV_conc.hasDerivWithinAt_leftDeriv_of_mem_interior hk₀_int).differentiableWithinAt
        have hsl2 : slope V k' k₀ ≤ derivWithin V (Ioi k') k' :=
          hV_conc.slope_le_rightDeriv hk'_pos hk₀ hk'.2
            (hV_conc.hasDerivWithinAt_rightDeriv_of_mem_interior hk'_int).differentiableWithinAt
        exact (hsl1.trans hsl2).trans_eq hr_eq
      have hV_cont_k₀ : ContinuousWithinAt V (Iio k₀) k₀ :=
        (hV_conc.continuousOn_interior.continuousAt
          (isOpen_interior.mem_nhds hk₀_int)).continuousWithinAt
      have hf_cont_k₀ : ContinuousWithinAt f (Iio k₀) k₀ :=
        ((hF.continuousOn k₀ hk₀.le).continuousAt (Ici_mem_nhds hk₀)).continuousWithinAt
      have hlim_rhs : Tendsto (fun k' ↦ (ρ * V k' - u₀) / f k')
          (𝓝[<] k₀) (𝓝 ((ρ * V k₀ - u₀) / f k₀)) :=
        ((hV_cont_k₀.const_mul ρ).sub tendsto_const_nhds).div hf_cont_k₀ hf_pos.ne'
      exact (ge_of_tendsto hlim_rhs h_ev).trans_eq hp₀_eq.symm

private lemma valueFunctionReal_differentiableAt_of_cstar_zero {ρ : ℝ} {u : ℝ → EReal}
    {f : ℝ → ℝ} (hR : AssumptionR ρ) (hU : AssumptionU u) (hF : AssumptionF f)
    (hex : ∀ k > 0, ∃ kstar cstar,
      IsOptimalSolution ρ u f k kstar cstar ∧ ContinuousOn cstar (Ici 0))
    {k₀ : ℝ} (hk₀ : 0 < k₀) {kstar cstar : ℝ → ℝ}
    (hopt : IsOptimalSolution ρ u f k₀ kstar cstar)
    (hcstar_cont : ContinuousOn cstar (Ici 0)) (hc0_eq : cstar 0 = 0) :
    DifferentiableAt ℝ (valueFunctionReal ρ u f) k₀ := by
  let V := valueFunctionReal ρ u f
  have hfin : ∀ x > 0, ∃ v : ℝ, valueFunction ρ u f x = (v : EReal) := fun x hx ↦ by
    obtain ⟨ks, cs, hopt', _⟩ := hex x hx
    exact ⟨_, hopt'.valueFunction_eq.2.choose_spec.1⟩
  have hV_conc : ConcaveOn ℝ (Ioi 0) V := valueFunctionReal_concaveOn hU hF hfin
  by_cases hu_const : ∀ c ≥ 0, u c = u 0
  · obtain ⟨ks₀, cs₀, hopt₀, _⟩ := hex k₀ hk₀
    obtain ⟨v₀, hv₀⟩ := hopt₀.finite
    have hu0_ne_bot : u 0 ≠ ⊥ := by
      intro hbot
      have hneg_top : negDiscountedIntegral ρ u cs₀ = ⊤ := by
        rw [negDiscountedIntegral_def]
        have hae : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
            ENNReal.ofReal (Real.exp (-ρ * s)) * (-u (cs₀ s)).toENNReal = ⊤ := by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
          rw [hu_const (cs₀ s) (hopt₀.isAdmissible.c_nonneg hs.le), hbot,
            EReal.neg_bot, EReal.toENNReal_top,
            ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne']
        rw [lintegral_congr_ae hae, lintegral_const]
        simp
      have hfin₀ := finite_parts_of_discountedUtility_eq_coe
        hopt₀.isAdmissible.integralDefined hv₀
      exact hfin₀.2.ne hneg_top
    have hu0_coe : u 0 = ((u 0).toReal : EReal) :=
      (EReal.coe_toReal (hU.lt_top le_rfl).ne hu0_ne_bot).symm
    set u₀ : ℝ := (u 0).toReal
    have hV_eq : ∀ x > 0, V x = u₀ / ρ := fun x hx ↦ by
      obtain ⟨ksx, csx, hoptx, _⟩ := hex x hx
      have hmeas_x : Measurable (fun s ↦ u (csx s)) :=
        hoptx.isAdmissible.integralDefined.measurable
      have hval_x : discountedUtility ρ u csx = ((u₀ / ρ : ℝ) : EReal) := by
        obtain ⟨vx, hvx⟩ := hoptx.finite
        have hfin_x := finite_parts_of_discountedUtility_eq_coe
          hoptx.isAdmissible.integralDefined hvx
        rw [discountedUtility_eq_integral_of_integrableOn hmeas_x hfin_x.1 hfin_x.2,
          EReal.coe_eq_coe_iff]
        have hcongr : (∫ s in Ioi (0 : ℝ), Real.exp (-ρ * s) * (u (csx s)).toReal) =
            (∫ s in Ioi (0 : ℝ), Real.exp (-ρ * s)) * u₀ := by
          rw [← integral_mul_const]
          refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
          rw [hu_const (csx s) (hoptx.isAdmissible.c_nonneg hs.le), hu0_coe, EReal.toReal_coe]
        rw [hcongr, integral_exp_mul_Ioi (neg_lt_zero.mpr hR) 0]
        simp only [mul_zero, Real.exp_zero]
        field_simp [hR.ne']
      have hvf := hoptx.valueFunction_eq.1
      rw [hval_x] at hvf
      simp [V, valueFunctionReal_def, hvf]
    refine ((hasDerivAt_const k₀ (u₀ / ρ)).congr_of_eventuallyEq ?_).differentiableAt
    filter_upwards [Ioi_mem_nhds hk₀] with x hx
    exact hV_eq x hx
  push Not at hu_const
  obtain ⟨c_pos, hc_pos_nn, hc_ne⟩ := hu_const
  have hc_pos_gt : 0 < c_pos := lt_of_le_of_ne hc_pos_nn (fun h ↦ hc_ne (by simp [← h]))
  have hu_lt_pos : ∀ c > 0, u 0 < u c := fun c hc ↦ by
    have h0_le : u 0 ≤ u c_pos := hU.monotoneOn le_rfl hc_pos_nn hc_pos_nn
    have h0_lt_cpos : u 0 < u c_pos := lt_of_le_of_ne h0_le (Ne.symm hc_ne)
    rcases le_or_gt c_pos c with hle | hgt
    · exact h0_lt_cpos.trans_le (hU.monotoneOn hc_pos_nn hc.le hle)
    · let a : ℝ := c / c_pos
      have ha : 0 < a := div_pos hc hc_pos_gt
      have ha1 : a < 1 := (div_lt_one hc_pos_gt).mpr hgt
      have hconc := hU.ereal_concave le_rfl hc_pos_nn
        (sub_nonneg.mpr ha1.le) ha.le (sub_add_cancel 1 a)
      have hac : (1 - a) * 0 + a * c_pos = c := by
        dsimp [a]; rw [mul_zero, zero_add, div_mul_cancel₀ c hc_pos_gt.ne']
      rw [hac] at hconc
      cases hu0 : u 0 with
      | top => have := hU.lt_top le_rfl; rw [hu0] at this; simp at this
      | bot => exact hU.bot_lt hc
      | coe r0 =>
        refine lt_of_lt_of_le ?_ hconc
        rw [hu0]
        have hcp := hU.bot_lt hc_pos_gt
        have hcp_top := hU.lt_top hc_pos_nn
        cases hucp : u c_pos with
        | bot => rw [hucp] at hcp; simp at hcp
        | top => rw [hucp] at hcp_top; simp at hcp_top
        | coe r1 =>
          rw [hu0, hucp, EReal.coe_lt_coe_iff] at h0_lt_cpos
          rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_lt_coe_iff]
          nlinarith
  exact valueFunctionReal_differentiableAt_of_cstar_zero_body hR hU hF hex hk₀ hV_conc
    c_pos hc_pos_gt hu_lt_pos (fun c ↦ (u c).toReal) rfl hopt hcstar_cont hc0_eq

/-- **Interior differentiability of the value function on `(0, ∞)` (Appendix B).**
Under Assumptions R, U, and F, if every `k > 0` admits an optimal solution with continuous
consumption, then `valueFunctionReal` is differentiable at every `k₀ > 0`. -/
theorem valueFunctionReal_differentiableAt {ρ : ℝ} {u : ℝ → EReal} {f : ℝ → ℝ}
    (hR : AssumptionR ρ) (hU : AssumptionU u) (hF : AssumptionF f)
    (hex : ∀ k > 0, ∃ kstar cstar,
      IsOptimalSolution ρ u f k kstar cstar ∧ ContinuousOn cstar (Ici 0))
    {k₀ : ℝ} (hk₀ : 0 < k₀) :
    DifferentiableAt ℝ (valueFunctionReal ρ u f) k₀ := by
  obtain ⟨kstar, cstar, hopt, hcstar_cont⟩ := hex k₀ hk₀
  by_cases hc0_pos : 0 < cstar 0
  · exact (valueFunctionReal_differentiableAt_of_cstar_pos hR hU hF hex hk₀
      hopt hcstar_cont hc0_pos).1
  · have hc0_eq : cstar 0 = 0 :=
      le_antisymm (not_lt.mp hc0_pos) (hopt.isAdmissible.c_nonneg le_rfl)
    exact valueFunctionReal_differentiableAt_of_cstar_zero hR hU hF hex hk₀
      hopt hcstar_cont hc0_eq

/-- **Continuous differentiability of the value function on `(0, ∞)` (Theorem 1 / Appendix B).**
Under Assumptions R, U, and F, if every `k > 0` admits an optimal solution with continuous
consumption, then `valueFunctionReal` is `C¹` on `(0, ∞)`. -/
theorem valueFunctionReal_contDiffOn {ρ : ℝ} {u : ℝ → EReal} {f : ℝ → ℝ}
    (hR : AssumptionR ρ) (hU : AssumptionU u) (hF : AssumptionF f)
    (hex : ∀ k > 0, ∃ kstar cstar,
      IsOptimalSolution ρ u f k kstar cstar ∧ ContinuousOn cstar (Ici 0)) :
    ContDiffOn ℝ 1 (valueFunctionReal ρ u f) (Ioi 0) := by
  let V := valueFunctionReal ρ u f
  have hfin : ∀ x > 0, ∃ v : ℝ, valueFunction ρ u f x = (v : EReal) := fun x hx ↦ by
    obtain ⟨ks, cs, hopt, _⟩ := hex x hx
    exact ⟨_, hopt.valueFunction_eq.2.choose_spec.1⟩
  have hV_conc : ConcaveOn ℝ (Ioi 0) V := valueFunctionReal_concaveOn hU hF hfin
  have hV_diff : ∀ x > 0, DifferentiableAt ℝ V x := fun x hx ↦
    valueFunctionReal_differentiableAt hR hU hF hex hx
  have hanti : AntitoneOn (deriv V) (Ioi 0) := by
    have h := hV_conc.antitoneOn_deriv fun x hx ↦ hV_diff x hx
    simpa only [interior_Ioi] using h
  rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ioi 0)]
  refine ⟨fun x hx ↦ (hV_diff x hx).differentiableWithinAt, ?_⟩
  have hcongr : ContinuousOn (deriv V) (Ioi 0) := by
    intro x hx
    have hx0 : 0 < x := hx
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hd_x := (hV_diff x hx).hasDerivAt
    have h_left : ∃ c₁ ∈ Ioo (x / 2) x, deriv V c₁ < deriv V x + ε := by
      have ht := (hasDerivAt_iff_tendsto_slope.mp hd_x).mono_left
        (nhdsWithin_mono x fun _ (hy : _ ∈ Iio x) ↦ (mem_Iio.mp hy).ne)
      obtain ⟨y, hy_sl, hy_ioo⟩ :=
        (ht.eventually (gt_mem_nhds (by linarith : deriv V x < deriv V x + ε)) |>.and
          (Ioo_mem_nhdsLT (half_lt_self hx0))).exists
      obtain ⟨c₁, hc₁_ioo, hc₁_eq⟩ := exists_hasDerivAt_eq_slope V (deriv V) hy_ioo.2
        ((hV_conc.continuousOn_interior.mono fun z (hz : z ∈ Icc y x) ↦ by
          rw [interior_Ioi]; have hz1 : y ≤ z := hz.1; change 0 < z
          linarith [hy_ioo.1, half_pos hx0]))
        (fun z (hz : z ∈ Ioo y x) ↦
          (hV_diff z (by have hz1 : y < z := hz.1; linarith [hy_ioo.1, half_pos hx0])).hasDerivAt)
      rw [slope_def_field] at hy_sl
      have hsl_eq : (V y - V x) / (y - x) = (V x - V y) / (x - y) := by
        rw [← neg_div_neg_eq, neg_sub, neg_sub]
      refine ⟨c₁, ⟨hy_ioo.1.trans hc₁_ioo.1, hc₁_ioo.2⟩, ?_⟩
      linarith
    have h_right : ∃ c₂ ∈ Ioo x (2 * x), deriv V x - ε < deriv V c₂ := by
      have ht := (hasDerivAt_iff_tendsto_slope.mp hd_x).mono_left
        (nhdsWithin_mono x fun _ (hy : _ ∈ Ioi x) ↦ (mem_Ioi.mp hy).ne')
      obtain ⟨w, hw_sl, hw_ioo⟩ :=
        (ht.eventually (lt_mem_nhds (by linarith : deriv V x - ε < deriv V x)) |>.and
          (Ioo_mem_nhdsGT (by linarith : x < 2 * x))).exists
      obtain ⟨c₂, hc₂_ioo, hc₂_eq⟩ := exists_hasDerivAt_eq_slope V (deriv V) hw_ioo.1
        ((hV_conc.continuousOn_interior.mono fun z (hz : z ∈ Icc x w) ↦ by
          rw [interior_Ioi]; have hz1 : x ≤ z := hz.1; change 0 < z; linarith [hx0]))
        (fun z (hz : z ∈ Ioo x w) ↦
          (hV_diff z (by have hz1 : x < z := hz.1; linarith [hx0])).hasDerivAt)
      rw [slope_def_field] at hw_sl
      refine ⟨c₂, ⟨hc₂_ioo.1, hc₂_ioo.2.trans hw_ioo.2⟩, ?_⟩
      linarith
    obtain ⟨c₁, hc₁, hc₁_lt⟩ := h_left
    obtain ⟨c₂, hc₂, hc₂_gt⟩ := h_right
    refine ⟨min (x - c₁) (c₂ - x), lt_min (sub_pos.mpr hc₁.2) (sub_pos.mpr hc₂.1), ?_⟩
    intro z hz hdist
    rw [Real.dist_eq, abs_sub_lt_iff] at hdist ⊢
    have hzc₁ : c₁ < z := by linarith [hdist.2, min_le_left (x - c₁) (c₂ - x)]
    have hzc₂ : z < c₂ := by linarith [hdist.1, min_le_right (x - c₁) (c₂ - x)]
    have hc₁_pos : 0 < c₁ := by linarith [hc₁.1, half_pos hx0]
    rcases le_total z x with hzx | hxz
    · have h1 := hanti hc₁_pos hz hzc₁.le
      have h2 := hanti hz hx hzx
      exact ⟨by linarith, by linarith⟩
    · have h1 := hanti hx hz hxz
      have h2' := hanti hz (hx0.trans hc₂.1) hzc₂.le
      exact ⟨by linarith, by linarith⟩
  change ContinuousOn (derivWithin V (Ioi 0)) (Ioi 0)
  exact hcongr.congr fun x hx ↦
    (hV_diff x hx).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ioi 0 x hx)


end ValueRegularity

end Papers.arxiv_2203_10595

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

import PaperLib.Analysis.Convex.ScalarSubdifferential
import PaperLib.Analysis.ODE.Caratheodory
import PaperLib.Analysis.ODE.CauchyPeano
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Analytical Helpers for Value Function Differentiability and Theorem 1

Subdifferential slope bounds, directional derivative criteria for scalar concave functions,
small-horizon integral averages, and local trajectory concatenation used in the proof of
value function differentiability and Theorem 1.

## Main declarations

* `Papers.arxiv_2203_10595.concaveOn_sub_le_deriv_mul`:
  subgradient upper bound $G(y) - G(x) \le G'(x)(y - x)$ for scalar concave functions.
* `Papers.arxiv_2203_10595.concaveOn_differentiableAt_of_leftDeriv_le_rightDeriv`:
  interior differentiability of a scalar concave function when $D_- G(x) \le D_+ G(x)$.
* `Papers.arxiv_2203_10595.tendsto_integral_div_nhdsGT_zero`,
  `Papers.arxiv_2203_10595.tendsto_one_sub_exp_mul_div_zero`:
  right-limit integral and exponential difference quotients at $t = 0$.
* `Papers.arxiv_2203_10595.isAdmissible_concat_Icc`,
  `Papers.arxiv_2203_10595.exists_const_c_traj`:
  local interval trajectory concatenation and constant-consumption perturbation trajectories.

## Source correspondence

* `main.tex` (`arXiv:2203.10595v4`):
  Section 4 (`Theorem 1`), Appendix Section B.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2203_10595

section RegularityHelpers

private lemma toENNReal_mono_ereal {x y : EReal} (hxy : x ≤ y) :
    x.toENNReal ≤ y.toENNReal := by
  cases x with
  | bot => simp
  | top =>
    have hy : y = ⊤ := top_le_iff.mp hxy
    subst hy; simp
  | coe a =>
    cases y with
    | bot => simp at hxy
    | top => simp
    | coe b =>
      exact ENNReal.ofReal_le_ofReal (EReal.coe_le_coe_iff.mp hxy)

theorem concaveOn_sub_le_deriv_mul {U : Set ℝ} {G : ℝ → ℝ} {x y : ℝ}
    (hG : ConcaveOn ℝ U G) (hx : x ∈ interior U) (hy : y ∈ U)
    (hdiff : DifferentiableAt ℝ G x) :
    G y - G x ≤ deriv G x * (y - x) := by
  have hd_eq : derivWithin G (Ioi x) x = deriv G x :=
    hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi x)
  have hmem : deriv G x ∈ ConcaveOn.scalarSubdiff U G x := by
    rw [hG.scalarSubdiff_eq_Icc_of_mem_interior hx, ← hd_eq]
    exact ⟨le_rfl, hG.rightDeriv_le_leftDeriv_of_mem_interior hx⟩
  exact (ConcaveOn.mem_scalarSubdiff_iff.mp hmem) y hy

theorem concaveOn_differentiableAt_of_leftDeriv_le_rightDeriv {U : Set ℝ} {G : ℝ → ℝ}
    {x : ℝ} (hG : ConcaveOn ℝ U G) (hx : x ∈ interior U)
    (hle : derivWithin G (Iio x) x ≤ derivWithin G (Ioi x) x) :
    DifferentiableAt ℝ G x := by
  have heq : derivWithin G (Ioi x) x = derivWithin G (Iio x) x :=
    le_antisymm (hG.rightDeriv_le_leftDeriv_of_mem_interior hx) hle
  have hr : HasDerivWithinAt G (derivWithin G (Ioi x) x) (Ici x) x :=
    (hG.hasDerivWithinAt_rightDeriv_of_mem_interior hx).Ici_of_Ioi
  have hl : HasDerivWithinAt G (derivWithin G (Ioi x) x) (Iic x) x :=
    (heq ▸ hG.hasDerivWithinAt_leftDeriv_of_mem_interior hx).Iic_of_Iio
  have huniv : HasDerivWithinAt G (derivWithin G (Ioi x) x) univ x := by
    simpa only [Iic_union_Ici] using hl.union hr
  exact (hasDerivWithinAt_univ.mp huniv).differentiableAt

theorem tendsto_integral_div_nhdsGT_zero {g : ℝ → ℝ} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hg : ContinuousOn g (Icc 0 δ₀)) :
    Tendsto (fun t ↦ (∫ s in (0 : ℝ)..t, g s) / t) (𝓝[>] 0) (𝓝 (g 0)) := by
  let gtilde : ℝ → ℝ := fun s ↦ g (max 0 (min δ₀ s))
  have hgt_cont : Continuous gtilde :=
    hg.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      fun s ↦ ⟨le_max_left 0 _, max_le hδ₀.le (min_le_left δ₀ s)⟩
  have hgt0 : gtilde 0 = g 0 := by simp [gtilde, min_eq_right hδ₀.le]
  have hd : HasDerivAt (fun t ↦ ∫ s in (0 : ℝ)..t, gtilde s) (g 0) 0 := by
    rw [← hgt0]
    exact intervalIntegral.integral_hasDerivAt_right (hgt_cont.intervalIntegrable 0 0)
      (hgt_cont.stronglyMeasurableAtFilter _ _) hgt_cont.continuousAt
  have hsl' : Tendsto (slope (fun t ↦ ∫ s in (0 : ℝ)..t, gtilde s) 0) (𝓝[≠] 0) (𝓝 (g 0)) :=
    hasDerivAt_iff_tendsto_slope.mp hd
  have hsl : Tendsto (fun t ↦ (∫ s in (0 : ℝ)..t, gtilde s) / t) (𝓝[≠] 0) (𝓝 (g 0)) :=
    hsl'.congr fun t ↦ by simp [slope_def_field]
  refine (hsl.mono_left (nhdsWithin_mono 0 fun _ (ht : _ ∈ Ioi (0 : ℝ)) ↦
    (mem_Ioi.mp ht).ne')).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hδ₀] with t ht
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht.1.le] at hs
  dsimp [gtilde]
  rw [min_eq_right (hs.2.trans ht.2.le), max_eq_right hs.1]

theorem tendsto_one_sub_exp_mul_div_zero (ρ : ℝ) :
    Tendsto (fun t : ℝ ↦ (1 - Real.exp (-ρ * t)) / t) (𝓝[>] 0) (𝓝 ρ) := by
  have hd : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-ρ * t)) ρ 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ -ρ * t) (-ρ) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-ρ)
    simpa using ((Real.hasDerivAt_exp (-ρ * 0)).comp (0 : ℝ) h1).const_sub (1 : ℝ)
  have hsl' : Tendsto (slope (fun t : ℝ ↦ 1 - Real.exp (-ρ * t)) 0) (𝓝[≠] 0) (𝓝 ρ) :=
    hasDerivAt_iff_tendsto_slope.mp hd
  have hsl : Tendsto (fun t : ℝ ↦ (1 - Real.exp (-ρ * t)) / t) (𝓝[≠] 0) (𝓝 ρ) :=
    hsl'.congr fun t ↦ by simp [slope_def_field]
  exact hsl.mono_left (nhdsWithin_mono 0 fun _ (ht : _ ∈ Ioi (0 : ℝ)) ↦ (mem_Ioi.mp ht).ne')

theorem isAdmissible_concat_Icc {ρ : ℝ} {u : ℝ → EReal} {f : ℝ → ℝ}
    {k₀ tstar : ℝ} {y c_init k_tail c_tail : ℝ → ℝ}
    (hR : AssumptionR ρ) (hU : AssumptionU u) (hF : AssumptionF f)
    (htstar : 0 < tstar) (hy0 : y 0 = k₀)
    (hy_nn : ∀ s ∈ Icc 0 tstar, 0 ≤ y s) (hy_cont : ContinuousOn y (Icc 0 tstar))
    (hc_nn : ∀ s ∈ Icc 0 tstar, 0 ≤ c_init s) (hc_cont : ContinuousOn c_init (Icc 0 tstar))
    (hmeas_c : Measurable (fun s ↦ u (c_init s)))
    (hy_eq : ∀ s ∈ Icc 0 tstar, y s = k₀ + ∫ r in (0 : ℝ)..s, (f (y r) - c_init r))
    (hadm_tail : IsAdmissible ρ u f (y tstar) k_tail c_tail)
    (hfin_tail : posDiscountedIntegral ρ u c_tail < ⊤ ∧ negDiscountedIntegral ρ u c_tail < ⊤) :
    IsAdmissible ρ u f k₀ (concatFun y k_tail tstar) (concatFun c_init c_tail tstar) := by
  have hρ : 0 < ρ := hR
  let k_full := concatFun y k_tail tstar
  let c_full := concatFun c_init c_tail tstar
  have hk0 : k_full 0 = k₀ := by simp [k_full, concatFun_of_le, htstar.le, hy0]
  have hk_nn : ∀ s ≥ 0, 0 ≤ k_full s := fun s hs ↦ by
    dsimp [k_full]
    rcases le_or_gt s tstar with hst | hts
    · rw [concatFun_of_le y k_tail hst]; exact hy_nn s ⟨hs, hst⟩
    · rw [concatFun_of_gt y k_tail hts]; exact hadm_tail.k_nonneg (by linarith)
  have hc_nn_all : ∀ s ≥ 0, 0 ≤ c_full s := fun s hs ↦ by
    dsimp [c_full]
    rcases le_or_gt s tstar with hst | hts
    · rw [concatFun_of_le c_init c_tail hst]; exact hc_nn s ⟨hs, hst⟩
    · rw [concatFun_of_gt c_init c_tail hts]; exact hadm_tail.c_nonneg (by linarith)
  have hc_loc : LocallyIntegrableOn c_full (Ici 0) := fun s hs ↦ by
    let B : ℝ := max (tstar + 1) (s + 1)
    have htB : tstar ≤ B := by dsimp [B]; linarith [le_max_left (tstar + 1) (s + 1)]
    have hsB : s < B := by dsimp [B]; linarith [le_max_right (tstar + 1) (s + 1)]
    refine ⟨Ici 0 ∩ Ioo (-1) B,
      inter_mem_nhdsWithin (Ici 0) (isOpen_Ioo.mem_nhds ⟨by linarith [mem_Ici.mp hs], hsB⟩),
      (integrableOn_concat_Icc htstar.le htB hc_cont.integrableOn_Icc
        (hadm_tail.c_locallyIntegrableOn.integrableOn_compact_subset
          Icc_subset_Ici_self isCompact_Icc)).mono_set fun x hx ↦ ⟨hx.1, hx.2.2.le⟩⟩
  have hk_cont : ∀ T > 0, ContinuousOn k_full (Icc 0 T) := fun T hT ↦ by
    rcases le_or_gt T tstar with hTt | htT
    · exact (hy_cont.mono (Icc_subset_Icc_right hTt)).congr
        fun s hs ↦ concatFun_of_le y k_tail (hs.2.trans hTt)
    · have hleft : ContinuousOn k_full (Icc 0 tstar) :=
        hy_cont.congr fun s hs ↦ concatFun_of_le y k_tail hs.2
      have hkt_cont : ContinuousOn k_tail (Icc 0 (T - tstar)) := by
        simpa only [uIcc_of_le (sub_nonneg.mpr htT.le)] using
          (hadm_tail.k_ac (sub_pos.mpr htT)).continuousOn
      have hright : ContinuousOn k_full (Icc tstar T) := by
        refine (hkt_cont.comp (continuous_id.sub continuous_const).continuousOn
          fun s (hs : s ∈ Icc tstar T) ↦
            ⟨sub_nonneg.mpr hs.1, sub_le_sub_right hs.2 tstar⟩).congr ?_
        intro s (hs : s ∈ Icc tstar T)
        dsimp only [k_full]
        rcases eq_or_lt_of_le hs.1 with rfl | hst
        · rw [concatFun_of_le y k_tail le_rfl]; simp [hadm_tail.apply_zero]
        · exact concatFun_of_gt y k_tail hst
      rw [← Icc_union_Icc_eq_Icc htstar.le htT.le]
      exact hleft.union_of_isClosed hright isClosed_Icc isClosed_Icc
  have hk_ac_deriv : ∀ T > 0,
      AbsolutelyContinuousOnInterval k_full 0 T ∧
        ∀ᵐ r ∂volume.restrict (Icc 0 T),
          HasDerivAt k_full (f (k_full r) - c_full r) r := fun T hT ↦ by
    have hdiff_int : IntegrableOn (fun r ↦ f (k_full r) - c_full r) (Icc 0 T) :=
      ((hF.continuousOn.comp (hk_cont T hT) fun r hr ↦ hk_nn r hr.1).integrableOn_Icc).sub
        (hc_loc.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc)
    refine (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hT.le hdiff_int).mpr fun s hs ↦ ?_
    rw [hk0]
    rcases le_or_gt s tstar with hst | hts
    · have hcongr : (∫ r in (0 : ℝ)..s, (f (y r) - c_init r)) =
          ∫ r in (0 : ℝ)..s, (f (k_full r) - c_full r) :=
        intervalIntegral.integral_congr fun r hr ↦ by
          rw [uIcc_of_le hs.1] at hr
          dsimp [k_full, c_full]
          rw [concatFun_of_le y k_tail (hr.2.trans hst),
            concatFun_of_le c_init c_tail (hr.2.trans hst)]
      dsimp [k_full]
      rw [concatFun_of_le y k_tail hst, hy_eq s ⟨hs.1, hst⟩, hcongr]
    · have hi_0t : IntervalIntegrable (fun r ↦ f (k_full r) - c_full r) volume 0 tstar :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le htstar.le).mpr
          (hdiff_int.mono_set (Icc_subset_Icc_right (hts.le.trans hs.2)))
      have hi_ts : IntervalIntegrable (fun r ↦ f (k_full r) - c_full r) volume tstar s :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hts.le).mpr
          (hdiff_int.mono_set (Icc_subset_Icc htstar.le hs.2))
      have hcongr1 : (∫ r in (0 : ℝ)..tstar, (f (y r) - c_init r)) =
          ∫ r in (0 : ℝ)..tstar, (f (k_full r) - c_full r) :=
        intervalIntegral.integral_congr fun r hr ↦ by
          rw [uIcc_of_le htstar.le] at hr
          dsimp [k_full, c_full]
          rw [concatFun_of_le y k_tail hr.2, concatFun_of_le c_init c_tail hr.2]
      have hcongr2 : (∫ r in (0 : ℝ)..(s - tstar), (f (k_tail r) - c_tail r)) =
          ∫ r in tstar..s, (f (k_full r) - c_full r) := by
        have hcomp := intervalIntegral.integral_comp_sub_right
          (fun r ↦ f (k_tail r) - c_tail r) tstar (a := tstar) (b := s)
        rw [sub_self] at hcomp; rw [← hcomp]
        refine intervalIntegral.integral_congr_ae ?_
        have hne : ∀ᵐ r : ℝ, r ≠ tstar := by simp [ae_iff, measure_singleton]
        filter_upwards [hne] with r hrt hr
        rw [uIoc_of_le hts.le] at hr
        have hgt : tstar < r := lt_of_le_of_ne hr.1.le hrt.symm
        dsimp [k_full, c_full]
        rw [concatFun_of_gt y k_tail hgt, concatFun_of_gt c_init c_tail hgt]
      calc k_full s = k_tail (s - tstar) := concatFun_of_gt y k_tail hts
        _ = y tstar + ∫ r in (0 : ℝ)..(s - tstar), (f (k_tail r) - c_tail r) :=
            hadm_tail.eq_add_intervalIntegral hF (sub_nonneg.mpr hts.le)
        _ = (k₀ + ∫ r in (0 : ℝ)..tstar, (f (k_full r) - c_full r)) +
              ∫ r in tstar..s, (f (k_full r) - c_full r) := by
            rw [hy_eq tstar ⟨htstar.le, le_rfl⟩, hcongr1, hcongr2]
        _ = k₀ + ∫ r in (0 : ℝ)..s, (f (k_full r) - c_full r) := by
            rw [add_assoc, intervalIntegral.integral_add_adjacent_intervals hi_0t hi_ts]
  have hmeas_all := measurable_u_concatFun hmeas_c hadm_tail.integralDefined.measurable tstar
  obtain ⟨M_c, hM_c⟩ := isCompact_Icc.exists_bound_of_continuousOn hc_cont
  let c_max : ℝ := max M_c 0
  have hpos_lt : posDiscountedIntegral ρ u c_full < ⊤ := by
    obtain ⟨hp_sp, _⟩ := integral_discounted_concat_split (ρ := ρ)
      hmeas_c hadm_tail.integralDefined.measurable htstar.le
    rw [hp_sp]
    refine ENNReal.add_lt_top.mpr ⟨?_, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin_tail.1⟩
    have huc_top : (u c_max).toENNReal < ⊤ := by
      have hlt := hU.lt_top (le_max_right M_c 0)
      cases huc : u c_max with
      | bot => simp
      | top => rw [huc] at hlt; simp at hlt
      | coe r => simp
    calc (∫⁻ s in Ioc (0 : ℝ) tstar, ENNReal.ofReal (Real.exp (-ρ * s)) * (u (c_init s)).toENNReal)
        ≤ ∫⁻ _ in Ioc (0 : ℝ) tstar, (u c_max).toENNReal := by
          refine setLIntegral_mono' measurableSet_Ioc fun s hs ↦ ?_
          have hle_c : c_init s ≤ c_max :=
            ((le_abs_self _).trans (hM_c s ⟨hs.1.le, hs.2⟩)).trans (le_max_left M_c 0)
          have hu_le : (u (c_init s)).toENNReal ≤ (u c_max).toENNReal :=
            toENNReal_mono_ereal (hU.monotoneOn (hc_nn s ⟨hs.1.le, hs.2⟩)
              (le_max_right M_c 0) hle_c)
          have hexp1 : ENNReal.ofReal (Real.exp (-ρ * s)) ≤ 1 := by
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (by nlinarith [hρ, hs.1]))
          calc ENNReal.ofReal (Real.exp (-ρ * s)) * (u (c_init s)).toENNReal
              ≤ 1 * (u c_max).toENNReal := mul_le_mul' hexp1 hu_le
            _ = (u c_max).toENNReal := one_mul _
      _ = (u c_max).toENNReal * volume (Ioc (0 : ℝ) tstar) := setLIntegral_const _ _
      _ < ⊤ := ENNReal.mul_lt_top huc_top measure_Ioc_lt_top
  have hae_ioi : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),
      HasDerivAt k_full (f (k_full r) - c_full r) r := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [ae_all_iff.mpr fun n : ℕ ↦ (ae_restrict_iff' measurableSet_Icc).mp
      (hk_ac_deriv ((n + 1 : ℕ) : ℝ) (by positivity)).2] with r hall hr
    obtain ⟨n, hn⟩ := exists_nat_gt r
    exact hall n ⟨hr.le, by push_cast; linarith⟩
  exact isAdmissible_iff.mpr
    ⟨hk_nn, hc_nn_all, fun T hT ↦ (hk_ac_deriv T hT).1, hc_loc,
      integralDefined_iff.mpr ⟨hmeas_all, Or.inl hpos_lt⟩, hae_ioi, hk0⟩

theorem exists_const_c_traj {ρ : ℝ} {u : ℝ → EReal} {f : ℝ → ℝ}
    (hR : AssumptionR ρ) (hU : AssumptionU u) (hF : AssumptionF f)
    (hex : ∀ x > 0, ∃ kstar cstar,
      IsOptimalSolution ρ u f x kstar cstar ∧ ContinuousOn cstar (Ici 0))
    {k₀ c : ℝ} (hk₀ : 0 < k₀) (hc : 0 ≤ c) (huc : ⊥ < u c) :
    ∃ tstar > 0, ∃ y : ℝ → ℝ, y 0 = k₀ ∧
      (∀ t ∈ Icc 0 tstar, y t ∈ Icc (k₀ / 2) (3 * k₀ / 2)) ∧
      (∀ t ∈ Icc 0 tstar, HasDerivWithinAt y (f (y t) - c) (Icc 0 tstar) t) ∧
      ∀ t ∈ Ioc 0 tstar,
        (∫ s in (0 : ℝ)..t, Real.exp (-ρ * s) * (u c).toReal) +
          Real.exp (-ρ * t) * valueFunctionReal ρ u f (y t) ≤ valueFunctionReal ρ u f k₀ := by
  have hfin : ∀ x > 0, ∃ v : ℝ, valueFunction ρ u f x = (v : EReal) := fun x hx ↦ by
    obtain ⟨ks, cs, hopt, _⟩ := hex x hx
    exact ⟨_, hopt.valueFunction_eq.2.choose_spec.1⟩
  let r : ℝ := k₀ / 2
  have hr : 0 < r := half_pos hk₀
  have hsub_ici : Icc (k₀ - r) (k₀ + r) ⊆ Ici 0 := fun x (hx : x ∈ Icc (k₀ - r) (k₀ + r)) ↦ by
    have h1 : k₀ - r ≤ x := hx.1
    dsimp [r] at h1
    change 0 ≤ x
    linarith
  have hf_cont_rect :
      ContinuousOn (Function.uncurry fun _ x : ℝ ↦ f x - c)
        (Icc 0 1 ×ˢ Icc (k₀ - r) (k₀ + r)) :=
    ((hF.continuousOn.sub continuousOn_const).mono hsub_ici).comp continuousOn_snd
      fun _ hp ↦ hp.2
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hF.continuousOn.sub continuousOn_const).mono hsub_ici)
  let M : ℝ := max M₀ 0 + 1
  have hM : 0 < M := by dsimp [M]; linarith [le_max_right M₀ 0]
  let tstar : ℝ := min 1 (r / M)
  have htstar : 0 < tstar := lt_min zero_lt_one (div_pos hr hM)
  have hMt : M * tstar ≤ r := by
    calc M * tstar ≤ M * (r / M) := mul_le_mul_of_nonneg_left (min_le_right _ _) hM.le
      _ = r := mul_div_cancel₀ r hM.ne'
  obtain ⟨y, hy0, hy_mem, hy_deriv⟩ :=
    ODE.exists_hasDerivWithinAt_Icc_of_continuousOn (F := fun _ x ↦ f x - c)
      htstar hr hM.le hMt
      (hf_cont_rect.mono (Set.prod_mono
        (Icc_subset_Icc_right (by linarith [min_le_left (1 : ℝ) (r / M)])) Subset.rfl))
      (fun _ _ x hx ↦ ((hM₀ x hx).trans (le_max_left M₀ 0)).trans (by dsimp [M]; linarith))
  rw [zero_add] at hy_mem hy_deriv
  have hy_cont : ContinuousOn y (Icc 0 tstar) := fun s hs ↦ (hy_deriv s hs).continuousWithinAt
  have hy_eq : ∀ s ∈ Icc 0 tstar, y s = k₀ + ∫ q in (0 : ℝ)..s, (f (y q) - c) := by
    intro s hs
    have hftc : (∫ q in (0 : ℝ)..s, (f (y q) - c)) = y s - y 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
        (hy_cont.mono (Icc_subset_Icc_right hs.2))
        (fun q hq ↦ (hy_deriv q ⟨hq.1.le, hq.2.le.trans hs.2⟩).hasDerivAt
          (Icc_mem_nhds hq.1 (hq.2.trans_le hs.2)))
        (((hF.continuousOn.sub continuousOn_const).comp hy_cont
          fun q hq ↦ hsub_ici (hy_mem q hq)).mono
            (uIcc_of_le hs.1 ▸ Icc_subset_Icc_right hs.2)).intervalIntegrable
    linarith [hy0]
  have hyt_pos : 0 < y tstar := by
    have := (hy_mem tstar ⟨htstar.le, le_rfl⟩).1
    dsimp [r] at this; linarith
  obtain ⟨k_tail, c_tail, hopt_tail, _⟩ := hex (y tstar) hyt_pos
  obtain ⟨v_tail, hv_tail⟩ := hopt_tail.finite
  have hfin_tail := finite_parts_of_discountedUtility_eq_coe
    hopt_tail.isAdmissible.integralDefined hv_tail
  have hadm := isAdmissible_concat_Icc hR hU hF htstar hy0
    (fun s hs ↦ hsub_ici (hy_mem s hs)) hy_cont (fun _ _ ↦ hc) continuousOn_const
    (measurable_const (a := u c)) hy_eq hopt_tail.isAdmissible hfin_tail
  refine ⟨tstar, htstar, y, hy0, fun t ht ↦ ?_, hy_deriv, fun t ht ↦ ?_⟩
  · have := hy_mem t ht
    dsimp [r] at this
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  · have hkt_pos : 0 < concatFun y k_tail tstar t := by
      rw [concatFun_of_le y k_tail ht.2]
      have := (hy_mem t ⟨ht.1.le, ht.2⟩).1
      dsimp [r] at this; linarith
    have hev6 := eval6_bellman_ineq hU hF hk₀ hadm ht.1 hkt_pos
      (fun s hs ↦ by rw [concatFun_of_le _ _ (hs.2.trans ht.2)]; exact huc)
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul_const
        (u c).toReal).intervalIntegrable 0 t |>.congr fun s hs ↦ by
          rw [uIoc_of_le ht.1.le] at hs
          dsimp
          rw [concatFun_of_le (fun _ ↦ c) c_tail (hs.2.trans ht.2)]) hfin
    obtain ⟨v₀, hv₀⟩ := hfin k₀ hk₀
    rw [hv₀, EReal.coe_le_coe_iff] at hev6
    rw [show valueFunctionReal ρ u f k₀ = v₀ by simp [valueFunctionReal_def, hv₀]]
    rw [concatFun_of_le y k_tail ht.2] at hev6
    refine le_trans ?_ hev6
    have hcongr : (∫ s in (0 : ℝ)..t, Real.exp (-ρ * s) * (u c).toReal) =
        ∫ s in (0 : ℝ)..t, Real.exp (-ρ * s) * (u (concatFun (fun _ ↦ c) c_tail tstar s)).toReal :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le ht.1.le] at hs
        rw [concatFun_of_le (fun _ ↦ c) c_tail (hs.2.trans ht.2)]
    rw [hcongr]


end RegularityHelpers

end Papers.arxiv_2203_10595

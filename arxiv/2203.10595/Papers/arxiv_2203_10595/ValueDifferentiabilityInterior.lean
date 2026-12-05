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

import PaperLib.Analysis.Convex.ScalarSubdifferential
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Benveniste–Scheinkman Differentiability at Interior Initial Consumption

Proof of the interior-consumption envelope formula for the value function $\bar{V}$ in Appendix
Subsection B.2 of Hosoya (`arXiv:2203.10595v1`): if $(k^*, c^*)$ is optimal from $x > 0$ with
continuous consumption and $c^*(0) > 0$, then $\bar{V}$ is differentiable at $x$ with derivative
$(u \circ \mathrm{toReal})'(c^*(0))$.

## Main declarations

* `Papers.arxiv_2203_10595.valueFunctionReal_differentiableAt_of_cstar_pos`:
  pointwise differentiability and envelope derivative of $\bar{V}$ whenever $c^*(0) > 0$.

## Source correspondence

* `main.tex` (`arXiv:2203.10595v1`):
  Appendix Subsection B.2 (Benveniste--Scheinkman perturbation argument).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2203_10595

section ValueDifferentiabilityInterior

private theorem pert_lower_bound {ρ : ℝ} {u : ℝ → EReal} {f : ℝ → ℝ}
    (hR : AssumptionR ρ) (hU : AssumptionU u) (hF : AssumptionF f)
    (hfin : ∀ z > 0, ∃ v : ℝ, valueFunction ρ u f z = (v : EReal))
    {x : ℝ} (hx : 0 < x) {ks cs : ℝ → ℝ}
    (hopt_x : IsOptimalSolution ρ u f x ks cs)
    (hcs_cont : ContinuousOn cs (Ici 0)) (hcs0 : 0 < cs 0)
    (hks_cont : ContinuousOn ks (Ici 0))
    {δ₀ : ℝ} (hδ₀_le : δ₀ ≤ 1)
    (hk_box : ∀ t ∈ Icc 0 δ₀, ks t ∈ Icc (x / 2) (3 * x / 2))
    (hc_box : ∀ t ∈ Icc 0 δ₀, cs t ∈ Icc (cs 0 / 2) (3 * cs 0 / 2))
    {Lf : NNReal} (hLf : LipschitzOnWith Lf f (Icc (x / 4) (2 * x)))
    {Mu : ℝ} (hMu : 0 < Mu)
    (hMu_bnd : ∀ c ∈ Icc (cs 0 / 4) (2 * cs 0), |deriv (fun c ↦ (u c).toReal) c| ≤ Mu)
    (hur_diff : ∀ c > 0, DifferentiableAt ℝ (fun c ↦ (u c).toReal) c)
    (hur_deriv_cont : ContinuousOn (deriv (fun c ↦ (u c).toReal)) (Ioi 0))
    {δ : ℝ} (hδ : δ ∈ Ioo 0 δ₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ r_δ > 0, ∀ k' : ℝ, |k' - x| < r_δ →
      valueFunctionReal ρ u f k' - valueFunctionReal ρ u f x ≥
        ((k' - x) / δ) * (∫ t in (0 : ℝ)..δ,
          Real.exp (-ρ * t) * deriv (fun c ↦ (u c).toReal) (cs t)) -
        (Mu * (Lf : ℝ) * δ + ε) * |k' - x| := by
  let V := valueFunctionReal ρ u f
  let ur : ℝ → ℝ := fun c ↦ (u c).toReal
  let K_cap : Set ℝ := Icc (x / 4) (2 * x)
  let K_cons : Set ℝ := Icc (cs 0 / 4) (2 * cs 0)
  have hδ_pos : 0 < δ := mem_Ioi.mp hδ.1
  have hdu_ucont : UniformContinuousOn (deriv ur) K_cons :=
    isCompact_Icc.uniformContinuousOn_of_continuous
      (hur_deriv_cont.mono fun c (hc : c ∈ Icc (cs 0 / 4) (2 * cs 0)) ↦ by
        have hc1 : cs 0 / 4 ≤ c := hc.1; change 0 < c; linarith [hcs0])
  let η : ℝ := ε / (δ * ((Lf : ℝ) + 1 / δ) + 1)
  have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨γ, hγ, hγ_unif⟩ := Metric.uniformContinuousOn_iff.mp hdu_ucont η hη
  let r_δ : ℝ := min (x / 4) (min (δ * cs 0 / 8)
    (min (δ * cs 0 / (8 * ((Lf : ℝ) + 1))) (γ / ((Lf : ℝ) + 1 / δ + 1))))
  have hr_δ : 0 < r_δ :=
    lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  refine ⟨r_δ, hr_δ, fun k' hk' ↦ ?_⟩
  let cl (t : ℝ) : ℝ := max 0 (min δ t)
  have hcl_mem : ∀ t : ℝ, cl t ∈ Icc 0 δ := fun t ↦
    ⟨le_max_left 0 _, max_le hδ.1.le (min_le_left δ t)⟩
  have hcl_self : ∀ t ∈ Icc 0 δ, cl t = t := fun t ht ↦ by
    dsimp [cl]; rw [min_eq_right ht.2, max_eq_right ht.1]
  let kp_init (t : ℝ) : ℝ := ks (cl t) + (1 - cl t / δ) * (k' - x)
  let cp_init (t : ℝ) : ℝ :=
    cs (cl t) + (f (kp_init t) - f (ks (cl t))) + (k' - x) / δ
  have hkp_mem : ∀ t : ℝ, kp_init t ∈ K_cap := fun t ↦ by
    have h01 : 0 ≤ 1 - cl t / δ := sub_nonneg.mpr ((div_le_one hδ.1).mpr (hcl_mem t).2)
    have h1 : 1 - cl t / δ ≤ 1 := sub_le_self 1 (div_nonneg (hcl_mem t).1 hδ.1.le)
    have hkb := hk_box (cl t) ⟨(hcl_mem t).1, (hcl_mem t).2.trans hδ.2.le⟩
    have hr1 : |k' - x| < x / 4 := hk'.trans_le (min_le_left _ _)
    have habs := abs_le.mp hr1.le
    dsimp [K_cap, kp_init]
    exact ⟨by nlinarith [hkb.1, habs.1], by nlinarith [hkb.2, habs.2]⟩
  have hf_diff_bnd : ∀ t : ℝ, |f (kp_init t) - f (ks (cl t))| ≤ (Lf : ℝ) * |k' - x| := fun t ↦ by
    have h01 : 0 ≤ 1 - cl t / δ := sub_nonneg.mpr ((div_le_one hδ.1).mpr (hcl_mem t).2)
    have h1 : 1 - cl t / δ ≤ 1 := sub_le_self 1 (div_nonneg (hcl_mem t).1 hδ.1.le)
    have hdist := hLf.dist_le_mul (kp_init t) (hkp_mem t) (ks (cl t))
      (by have hb := hk_box (cl t) ⟨(hcl_mem t).1, (hcl_mem t).2.trans hδ.2.le⟩
          exact ⟨by linarith [hb.1, hx], by linarith [hb.2, hx]⟩)
    rw [Real.dist_eq, Real.dist_eq] at hdist
    have habs : |kp_init t - ks (cl t)| ≤ |k' - x| := by
      have : kp_init t - ks (cl t) = (1 - cl t / δ) * (k' - x) := by dsimp [kp_init]; ring
      rw [this, abs_mul, abs_of_nonneg h01]
      nlinarith [abs_nonneg (k' - x)]
    exact hdist.trans (mul_le_mul_of_nonneg_left habs (NNReal.coe_nonneg Lf))
  have hcp_diff_bnd : ∀ t : ℝ,
      |cp_init t - cs (cl t)| ≤ ((Lf : ℝ) + 1 / δ) * |k' - x| := fun t ↦ by
    have heq : cp_init t - cs (cl t) = (f (kp_init t) - f (ks (cl t))) + (k' - x) / δ := by
      dsimp [cp_init]; ring
    rw [heq]
    calc |(f (kp_init t) - f (ks (cl t))) + (k' - x) / δ|
        ≤ |f (kp_init t) - f (ks (cl t))| + |(k' - x) / δ| := abs_add_le _ _
      _ ≤ (Lf : ℝ) * |k' - x| + (1 / δ) * |k' - x| := by
          rw [abs_div, abs_of_pos hδ.1]
          linarith [hf_diff_bnd t, show |k' - x| / δ = (1 / δ) * |k' - x| by ring]
      _ = ((Lf : ℝ) + 1 / δ) * |k' - x| := by ring
  have hcp_mem : ∀ t : ℝ, cp_init t ∈ K_cons := fun t ↦ by
    have hcb := hc_box (cl t) ⟨(hcl_mem t).1, (hcl_mem t).2.trans hδ.2.le⟩
    have hd := abs_le.mp (hcp_diff_bnd t)
    have hr2 : |k' - x| < δ * cs 0 / 8 :=
      hk'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hr3 : |k' - x| < δ * cs 0 / (8 * ((Lf : ℝ) + 1)) :=
      hk'.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hmul1 : (Lf : ℝ) * |k' - x| ≤ cs 0 / 8 := by
      have hδ_lt1 : δ < 1 := hδ.2.trans_le hδ₀_le
      have h1 := (lt_div_iff₀ (show (0 : ℝ) < 8 * ((Lf : ℝ) + 1) by positivity)).mp hr3
      have h2 : δ * cs 0 ≤ cs 0 := mul_le_of_le_one_left hcs0.le hδ_lt1.le
      nlinarith [NNReal.coe_nonneg Lf, abs_nonneg (k' - x)]
    have hmul2 : (1 / δ) * |k' - x| ≤ cs 0 / 8 := by
      have := (lt_div_iff₀ (show (0 : ℝ) < 8 by norm_num)).mp hr2
      rw [one_div, inv_mul_le_iff₀ hδ.1]; linarith
    dsimp [K_cons]
    exact ⟨by linarith [hcb.1, hd.1], by linarith [hcb.2, hd.2]⟩
  obtain ⟨hopt_plus, hc_int_δ, hbell_δ⟩ := eval7_bellman_eq hF hopt_x hδ.1
  have hkp_cont_all : Continuous kp_init := by
    have hcl_cont : Continuous cl := continuous_const.max (continuous_const.min continuous_id)
    have hkc : Continuous (fun t ↦ ks (cl t)) :=
      (hks_cont.mono fun s hs ↦ hs).comp_continuous hcl_cont fun t ↦ (hcl_mem t).1
    exact hkc.add ((continuous_const.sub (hcl_cont.div_const δ)).mul continuous_const)
  have hcp_cont_all : Continuous cp_init := by
    have hcl_cont : Continuous cl := continuous_const.max (continuous_const.min continuous_id)
    have hcc : Continuous (fun t ↦ cs (cl t)) :=
      hcs_cont.comp_continuous hcl_cont fun t ↦ (hcl_mem t).1
    have hfk : Continuous (fun t ↦ f (kp_init t)) :=
      hF.continuousOn.comp_continuous hkp_cont_all fun t ↦ by
        have h1 : x / 4 ≤ kp_init t := (hkp_mem t).1
        change 0 ≤ kp_init t
        linarith [hx]
    have hfks : Continuous (fun t ↦ f (ks (cl t))) :=
      hF.continuousOn.comp_continuous
        ((hks_cont.mono fun s hs ↦ hs).comp_continuous hcl_cont fun t ↦ (hcl_mem t).1)
        fun t ↦ hopt_x.isAdmissible.k_nonneg (hcl_mem t).1
    exact (hcc.add (hfk.sub hfks)).add continuous_const
  have hkp0 : kp_init 0 = k' := by simp [kp_init, hcl_self 0 ⟨le_rfl, hδ.1.le⟩,
    hopt_x.isAdmissible.apply_zero]
  have hkp_δ : kp_init δ = ks δ := by
    simp [kp_init, hcl_self δ ⟨hδ.1.le, le_rfl⟩, div_self hδ.1.ne']
  have hkp_eq : ∀ s ∈ Icc 0 δ,
      kp_init s = k' + ∫ q in (0 : ℝ)..s, (f (kp_init q) - cp_init q) := by
    intro s hs
    have hcongr : (∫ q in (0 : ℝ)..s, (f (kp_init q) - cp_init q)) =
        (∫ q in (0 : ℝ)..s, (f (ks q) - cs q)) - (s / δ) * (k' - x) := by
      have hlin : (∫ q in (0 : ℝ)..s, ((k' - x) / δ : ℝ)) = (s / δ) * (k' - x) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring
      have hi1 : IntervalIntegrable (fun q ↦ f (ks q) - cs q) volume 0 s :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
          ((((hF.continuousOn.comp (hks_cont.mono fun r (hr : r ∈ Icc 0 δ) ↦ hr.1)
            fun q (hq : q ∈ Icc 0 δ) ↦ hopt_x.isAdmissible.k_nonneg hq.1).integrableOn_Icc).sub
            (hopt_x.isAdmissible.c_locallyIntegrableOn.integrableOn_compact_subset
              Icc_subset_Ici_self isCompact_Icc)).mono_set (Icc_subset_Icc_right hs.2))
      rw [← hlin, ← intervalIntegral.integral_sub hi1 intervalIntegrable_const]
      refine intervalIntegral.integral_congr fun q hq ↦ ?_
      rw [uIcc_of_le hs.1] at hq
      dsimp [cp_init]
      rw [hcl_self q ⟨hq.1, hq.2.trans hs.2⟩]; ring
    have hk_s := hopt_x.isAdmissible.eq_add_intervalIntegral hF hs.1
    dsimp [kp_init]; rw [hcl_self s hs, hcongr]; linarith
  have hmeas_cp : Measurable (fun s ↦ u (cp_init s)) := by
    have hu_cont : Continuous (fun z : ℝ ↦ u (max 0 z)) :=
      hU.continuousOn.comp_continuous (continuous_const.max continuous_id)
        fun _ ↦ le_max_left 0 _
    have heq : (fun s ↦ u (cp_init s)) = fun s ↦ u (max 0 (cp_init s)) := by
      ext s; rw [max_eq_right (by linarith [(hcp_mem s).1])]
    rw [heq]; exact hu_cont.measurable.comp hcp_cont_all.measurable
  obtain ⟨vp, hvp⟩ := hopt_plus.finite
  have hfin_pl := finite_parts_of_discountedUtility_eq_coe
    hopt_plus.isAdmissible.integralDefined hvp
  have hadm_p := isAdmissible_concat_Icc hR hU hF hδ.1 hkp0
    (fun s _ ↦ by linarith [(hkp_mem s).1]) hkp_cont_all.continuousOn
    (fun s _ ↦ by linarith [(hcp_mem s).1]) hcp_cont_all.continuousOn
    hmeas_cp hkp_eq (hkp_δ ▸ hopt_plus.isAdmissible) hfin_pl
  have hcp_ur_cont : Continuous (fun s ↦ Real.exp (-ρ * s) * ur (cp_init s)) := by
    have hur_c : Continuous (fun s ↦ ur (cp_init s)) :=
      (hU.contDiffOn_toReal.continuousOn).comp_continuous hcp_cont_all
        fun s ↦ by
          have h1 : cs 0 / 4 ≤ cp_init s := (hcp_mem s).1
          change 0 < cp_init s
          linarith [hcs0]
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hur_c
  have hval_ge : ((∫ s in (0 : ℝ)..δ, Real.exp (-ρ * s) * ur (cp_init s)) +
      Real.exp (-ρ * δ) * V (ks δ) : ℝ) ≤ V k' := by
    have hk'_pos : 0 < k' := by
      have h1 : -(x / 4) ≤ k' - x := (abs_le.mp (hk'.le.trans (min_le_left _ _))).1
      linarith [hx]
    have hksδ_pos : 0 < ks δ := by
      have h1 : x / 2 ≤ ks δ := (hk_box δ ⟨hδ.1.le, hδ.2.le⟩).1
      linarith [hx]
    have hev6 := eval6_bellman_ineq hU hF hk'_pos hadm_p hδ.1
      (by rw [concatFun_of_le kp_init _ le_rfl, hkp_δ]; exact hksδ_pos)
      (fun s hs ↦ by
        rw [concatFun_of_le _ _ hs.2]
        exact hU.bot_lt (by have h1 : cs 0 / 4 ≤ cp_init s := (hcp_mem s).1; linarith [hcs0]))
      (hcp_ur_cont.intervalIntegrable 0 δ |>.congr fun s hs ↦ by
        rw [uIoc_of_le hδ.1.le] at hs
        rw [concatFun_of_le _ _ hs.2]) hfin
    obtain ⟨vk', hvk'⟩ := hfin k' hk'_pos
    have hVk'_eq : V k' = vk' := by simp [V, valueFunctionReal_def, hvk']
    rw [hvk', EReal.coe_le_coe_iff, concatFun_of_le kp_init _ le_rfl, hkp_δ] at hev6
    have hcongr_cp : (∫ s in (0 : ℝ)..δ, Real.exp (-ρ * s) * ur (cp_init s)) =
        ∫ s in (0 : ℝ)..δ,
          Real.exp (-ρ * s) * (u (concatFun cp_init (fun q ↦ cs (q + δ)) δ s)).toReal :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hδ.1.le] at hs
        rw [concatFun_of_le _ _ hs.2]
    linarith
  dsimp only [V] at hval_ge ⊢
  rw [hbell_δ]
  have hsub_ge : valueFunctionReal ρ u f k' - valueFunctionReal ρ u f x ≥
      ∫ s in (0 : ℝ)..δ, Real.exp (-ρ * s) * (ur (cp_init s) - ur (cs s)) := by
    have hi1 : IntervalIntegrable (fun s ↦ Real.exp (-ρ * s) * ur (cp_init s)) volume 0 δ :=
      hcp_ur_cont.intervalIntegrable 0 δ
    have heq_i : (∫ s in (0 : ℝ)..δ,
        (Real.exp (-ρ * s) * ur (cp_init s) - Real.exp (-ρ * s) * (u (cs s)).toReal)) =
        ∫ s in (0 : ℝ)..δ, Real.exp (-ρ * s) * (ur (cp_init s) - ur (cs s)) :=
      intervalIntegral.integral_congr fun s _ ↦ by dsimp [ur]; ring
    rw [← heq_i, intervalIntegral.integral_sub hi1 hc_int_δ]
    linarith
  have hdu_close : ∀ s ∈ Icc 0 δ, |deriv ur (cp_init s) - deriv ur (cs s)| ≤ η := by
    intro s hs
    have hcs_s : cs s ∈ K_cons := by
      have hb := hc_box s ⟨hs.1, hs.2.trans hδ.2.le⟩
      exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
    have hd_lt : dist (cp_init s) (cs s) < γ := by
      have hd_eq : dist (cp_init s) (cs s) = |cp_init s - cs (cl s)| := by
        rw [Real.dist_eq, hcl_self s hs]
      rw [hd_eq]
      refine (hcp_diff_bnd s).trans_lt ?_
      have hr4 : |k' - x| < γ / ((Lf : ℝ) + 1 / δ + 1) :=
        hk'.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      have := (lt_div_iff₀ (show (0 : ℝ) < (Lf : ℝ) + 1 / δ + 1 by positivity)).mp hr4
      nlinarith [NNReal.coe_nonneg Lf, div_nonneg zero_le_one hδ.1.le]
    exact (hγ_unif (cp_init s) (hcp_mem s) (cs s) hcs_s hd_lt).le
  have hpt_bound : ∀ s ∈ Icc 0 δ,
      Real.exp (-ρ * s) * deriv ur (cs s) * ((k' - x) / δ) -
        (Mu * (Lf : ℝ) + η * ((Lf : ℝ) + 1 / δ)) * |k' - x| ≤
      Real.exp (-ρ * s) * (ur (cp_init s) - ur (cs s)) := by
    intro s hs
    have hcs_s : cs s ∈ K_cons := by
      have hb := hc_box s ⟨hs.1, hs.2.trans hδ.2.le⟩
      exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
    have hcp_pos : 0 < cp_init s := by
      have h1 : cs 0 / 4 ≤ cp_init s := (hcp_mem s).1; linarith [hcs0]
    have hcs_pos : 0 < cs s := by
      have h1 : cs 0 / 4 ≤ cs s := hcs_s.1; linarith [hcs0]
    have hconc_s := concaveOn_sub_le_deriv_mul hU.concaveOn_toReal
      (by rw [interior_Ioi]; exact hcp_pos) hcs_pos (hur_diff (cp_init s) hcp_pos)
    have h1 : deriv ur (cp_init s) * (cp_init s - cs s) ≤ ur (cp_init s) - ur (cs s) := by
      linarith
    have hcs_eq := hcl_self s hs
    have hf_b : |deriv ur (cs s) * (f (kp_init s) - f (ks s))| ≤ Mu * (Lf : ℝ) * |k' - x| := by
      rw [abs_mul]
      have hfb := hf_diff_bnd s; rw [hcs_eq] at hfb
      exact (mul_le_mul (hMu_bnd (cs s) hcs_s) hfb (abs_nonneg _) hMu.le).trans_eq (by ring)
    have hd_b : |(deriv ur (cp_init s) - deriv ur (cs s)) * (cp_init s - cs s)| ≤
        η * ((Lf : ℝ) + 1 / δ) * |k' - x| := by
      rw [abs_mul]
      have hcb := hcp_diff_bnd s; rw [hcs_eq] at hcb
      exact (mul_le_mul (hdu_close s hs) hcb (abs_nonneg _) hη.le).trans_eq (by ring)
    have hsplit_s : deriv ur (cp_init s) * (cp_init s - cs s) =
        deriv ur (cs s) * ((k' - x) / δ) +
          deriv ur (cs s) * (f (kp_init s) - f (ks s)) +
          (deriv ur (cp_init s) - deriv ur (cs s)) * (cp_init s - cs s) := by
      dsimp [cp_init]; rw [hcs_eq]; ring
    have hexp_pos : 0 < Real.exp (-ρ * s) := Real.exp_pos _
    have hexp_le1 : Real.exp (-ρ * s) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [show 0 < ρ from hR, hs.1])
    have herr_nn : 0 ≤ (Mu * (Lf : ℝ) + η * ((Lf : ℝ) + 1 / δ)) * |k' - x| := by positivity
    calc Real.exp (-ρ * s) * deriv ur (cs s) * ((k' - x) / δ) -
          (Mu * (Lf : ℝ) + η * ((Lf : ℝ) + 1 / δ)) * |k' - x|
        ≤ Real.exp (-ρ * s) * (deriv ur (cs s) * ((k' - x) / δ)) -
            Real.exp (-ρ * s) * ((Mu * (Lf : ℝ) + η * ((Lf : ℝ) + 1 / δ)) * |k' - x|) := by
          nlinarith
      _ ≤ Real.exp (-ρ * s) * (deriv ur (cp_init s) * (cp_init s - cs s)) := by
          rw [← mul_sub]
          refine mul_le_mul_of_nonneg_left ?_ hexp_pos.le
          linarith [(abs_le.mp hf_b).1, (abs_le.mp hd_b).1]
      _ ≤ Real.exp (-ρ * s) * (ur (cp_init s) - ur (cs s)) :=
          mul_le_mul_of_nonneg_left h1 hexp_pos.le
  have hint_main : ContinuousOn (fun s ↦ Real.exp (-ρ * s) * deriv ur (cs s)) (Icc 0 δ) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      (hur_deriv_cont.comp (hcs_cont.mono fun s hs ↦ hs.1) fun s hs ↦ by
        have hb : cs 0 / 2 ≤ cs s := (hc_box s ⟨hs.1, hs.2.trans hδ.2.le⟩).1
        change 0 < cs s
        linarith [hcs0])
  have hint_main_int :
      IntervalIntegrable (fun s ↦ Real.exp (-ρ * s) * deriv ur (cs s)) volume 0 δ :=
    (hint_main.mono (uIcc_of_le hδ.1.le ▸ Subset.rfl)).intervalIntegrable
  have hint_bnd := intervalIntegral.integral_mono_on hδ.1.le
    ((hint_main_int.mul_const ((k' - x) / δ)).sub intervalIntegrable_const)
    (((hcp_ur_cont.intervalIntegrable 0 δ).sub hc_int_δ).congr fun s _ ↦ by dsimp [ur]; ring)
    hpt_bound
  rw [intervalIntegral.integral_sub (hint_main_int.mul_const _)
    intervalIntegrable_const, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint_bnd
  have hη_bound : δ * (η * ((Lf : ℝ) + 1 / δ)) ≤ ε := by
    dsimp [η]
    have hpos_d : 0 < δ * ((Lf : ℝ) + 1 / δ) + 1 :=
      add_pos_of_nonneg_of_pos (mul_nonneg (mem_Ioi.mp hδ.1).le
        (add_nonneg (NNReal.coe_nonneg Lf) (div_nonneg zero_le_one (mem_Ioi.mp hδ.1).le)))
        zero_lt_one
    rw [show δ * (ε / (δ * ((Lf : ℝ) + 1 / δ) + 1) * ((Lf : ℝ) + 1 / δ)) =
      ε * (δ * ((Lf : ℝ) + 1 / δ)) / (δ * ((Lf : ℝ) + 1 / δ) + 1) by ring,
      div_le_iff₀ hpos_d]
    exact mul_le_mul_of_nonneg_left (by linarith only) hε.le
  have hmul_k : δ * (Mu * (Lf : ℝ) + η * ((Lf : ℝ) + 1 / δ)) * |k' - x| ≤
      (Mu * (Lf : ℝ) * δ + ε) * |k' - x| := by
    calc δ * (Mu * (Lf : ℝ) + η * ((Lf : ℝ) + 1 / δ)) * |k' - x|
        = (Mu * (Lf : ℝ) * δ + δ * (η * ((Lf : ℝ) + 1 / δ))) * |k' - x| := by ring
      _ ≤ (Mu * (Lf : ℝ) * δ + ε) * |k' - x| :=
          mul_le_mul_of_nonneg_right (by linarith only [hη_bound]) (abs_nonneg _)
  have hassoc_bnd : δ * ((Mu * (Lf : ℝ) + η * ((Lf : ℝ) + 1 / δ)) * |k' - x|) =
      δ * (Mu * (Lf : ℝ) + η * ((Lf : ℝ) + 1 / δ)) * |k' - x| := by ring
  have hcomm_int : (∫ s in (0 : ℝ)..δ, Real.exp (-ρ * s) * deriv ur (cs s)) * ((k' - x) / δ) =
      ((k' - x) / δ) * (∫ s in (0 : ℝ)..δ, Real.exp (-ρ * s) * deriv ur (cs s)) := by ring
  linarith only [hsub_ge, hint_bnd, hmul_k, hbell_δ, hassoc_bnd, hcomm_int]

/-- **Benveniste–Scheinkman differentiability at interior initial consumption.**
Under Assumptions R, U, and F, if every `k > 0` admits an optimal solution with continuous
consumption and `(ks, cs)` is optimal from `x > 0` with `cs 0 > 0`, then `valueFunctionReal` is
differentiable at `x` with derivative `(u ∘ toReal)'(cs 0)`. -/
theorem valueFunctionReal_differentiableAt_of_cstar_pos {ρ : ℝ} {u : ℝ → EReal} {f : ℝ → ℝ}
    (hR : AssumptionR ρ) (hU : AssumptionU u) (hF : AssumptionF f)
    (hex : ∀ k > 0, ∃ kstar cstar,
      IsOptimalSolution ρ u f k kstar cstar ∧ ContinuousOn cstar (Ici 0))
    {x : ℝ} (hx : 0 < x) {ks cs : ℝ → ℝ}
    (hopt_x : IsOptimalSolution ρ u f x ks cs)
    (hcs_cont : ContinuousOn cs (Ici 0)) (hcs0 : 0 < cs 0) :
    DifferentiableAt ℝ (valueFunctionReal ρ u f) x ∧
      deriv (valueFunctionReal ρ u f) x = deriv (fun c ↦ (u c).toReal) (cs 0) := by
  let V := valueFunctionReal ρ u f
  have hfin : ∀ z > 0, ∃ v : ℝ, valueFunction ρ u f z = (v : EReal) := fun z hz ↦ by
    obtain ⟨ks', cs', hopt', _⟩ := hex z hz
    exact ⟨_, hopt'.valueFunction_eq.2.choose_spec.1⟩
  have hV_conc : ConcaveOn ℝ (Ioi 0) V := valueFunctionReal_concaveOn hU hF hfin
  let ur : ℝ → ℝ := fun c ↦ (u c).toReal
  have hur_diff : ∀ c > 0, DifferentiableAt ℝ ur c := fun c hc ↦
    (hU.contDiffOn_toReal.differentiableOn (by decide) c hc).differentiableAt (Ioi_mem_nhds hc)
  have hur_deriv_cont : ContinuousOn (deriv ur) (Ioi 0) := by
    have hcd := (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ioi 0)).mp hU.contDiffOn_toReal
    exact hcd.2.congr fun c hc ↦
      ((hur_diff c hc).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ioi 0 c hc)).symm
  have hks_cont : ContinuousOn ks (Ici 0) := fun t ht ↦ by
    have hkc : ContinuousOn ks (Icc 0 (t + 1)) := by
      simpa only [uIcc_of_le (by linarith [mem_Ici.mp ht] : 0 ≤ t + 1)] using
        (hopt_x.isAdmissible.k_ac (by linarith [mem_Ici.mp ht] : 0 < t + 1)).continuousOn
    exact ((hkc.mono (Icc_subset_Icc_right (by linarith))) t
      ⟨mem_Ici.mp ht, by linarith⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
        ⟨Iio (t + 1), isOpen_Iio, lt_add_one t, fun s ⟨hs1, hs2⟩ ↦ ⟨hs2, hs1.le⟩⟩)
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.mem_nhdsWithin_iff.mp
    (hks_cont 0 le_rfl (hopt_x.isAdmissible.apply_zero ▸ Metric.ball_mem_nhds x (half_pos hx)))
  obtain ⟨δ₂, hδ₂_pos, hδ₂_sub⟩ := Metric.mem_nhdsWithin_iff.mp
    (hcs_cont 0 le_rfl (Metric.ball_mem_nhds (cs 0) (half_pos hcs0)))
  let δ₀ : ℝ := min (1 / 2) (min (δ₁ / 2) (δ₂ / 2))
  have hδ₀ : 0 < δ₀ := lt_min (by norm_num) (lt_min (half_pos hδ₁_pos) (half_pos hδ₂_pos))
  have hδ₀_le : δ₀ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hk_box : ∀ t ∈ Icc 0 δ₀, ks t ∈ Icc (x / 2) (3 * x / 2) := fun t ht ↦ by
    have hm := hδ₁_sub ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      have ht2 : t ≤ δ₀ := ht.2
      dsimp [δ₀] at ht2
      linarith [min_le_right (1 / 2 : ℝ) (min (δ₁ / 2) (δ₂ / 2)),
        min_le_left (δ₁ / 2) (δ₂ / 2)], ht.1⟩
    rw [Set.mem_preimage, hopt_x.isAdmissible.apply_zero, Metric.mem_ball, Real.dist_eq,
      abs_sub_lt_iff] at hm
    exact ⟨by linarith [hm.2], by linarith [hm.1]⟩
  have hc_box : ∀ t ∈ Icc 0 δ₀, cs t ∈ Icc (cs 0 / 2) (3 * cs 0 / 2) := fun t ht ↦ by
    have hm := hδ₂_sub ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      have ht2 : t ≤ δ₀ := ht.2
      dsimp [δ₀] at ht2
      linarith [min_le_right (1 / 2 : ℝ) (min (δ₁ / 2) (δ₂ / 2)),
        min_le_right (δ₁ / 2) (δ₂ / 2)], ht.1⟩
    rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hm
    exact ⟨by linarith [hm.2], by linarith [hm.1]⟩
  obtain ⟨Lf, hLf⟩ :=
    (hF.concaveOn.locallyLipschitzOn_interior.mono
      fun z (hz : z ∈ Icc (x / 4) (2 * x)) ↦ by
        rw [interior_Ici]; have hz1 : x / 4 ≤ z := hz.1; change 0 < z
        linarith [hx]).exists_lipschitzOnWith_of_compact isCompact_Icc
  obtain ⟨Mu₀, hMu₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hur_deriv_cont.mono fun c (hc : c ∈ Icc (cs 0 / 4) (2 * cs 0)) ↦ by
      have hc1 : cs 0 / 4 ≤ c := hc.1; change 0 < c; linarith [hcs0])
  let Mu : ℝ := max Mu₀ 0 + 1
  have hMu : 0 < Mu := by dsimp [Mu]; linarith [le_max_right Mu₀ 0]
  have hMu_bnd : ∀ c ∈ Icc (cs 0 / 4) (2 * cs 0), |deriv ur c| ≤ Mu := fun c hc ↦
    ((hMu₀ c hc).trans (le_max_left Mu₀ 0)).trans (by dsimp [Mu]; linarith)
  have hpert_bound : ∀ δ ∈ Ioo 0 δ₀, ∀ ε > 0, ∃ r_δ > 0, ∀ k' : ℝ, |k' - x| < r_δ →
      V k' - V x ≥
        ((k' - x) / δ) * (∫ t in (0 : ℝ)..δ, Real.exp (-ρ * t) * deriv ur (cs t)) -
          (Mu * (Lf : ℝ) * δ + ε) * |k' - x| := fun δ hδ ε hε ↦
    pert_lower_bound hR hU hF hfin hx hopt_x hcs_cont hcs0 hks_cont
      hδ₀_le hk_box hc_box hLf hMu hMu_bnd hur_diff hur_deriv_cont hδ hε
  have htend_int :
      Tendsto (fun δ : ℝ ↦ (∫ t in (0 : ℝ)..δ, Real.exp (-ρ * t) * deriv ur (cs t)) / δ)
        (𝓝[>] 0) (𝓝 (deriv ur (cs 0))) := by
    have hcont_prod : ContinuousOn (fun s ↦ Real.exp (-ρ * s) * deriv ur (cs s)) (Icc 0 δ₀) :=
      ((Real.continuous_exp.comp
        ((continuous_const (y := -ρ)).mul continuous_id)).continuousOn).mul
        (hur_deriv_cont.comp (hcs_cont.mono fun s hs ↦ hs.1) fun s hs ↦ by
          have hb : cs 0 / 2 ≤ cs s := (hc_box s hs).1
          change 0 < cs s
          linarith [hcs0])
    simpa using tendsto_integral_div_nhdsGT_zero hδ₀ hcont_prod
  have hlin_tend : Tendsto (fun δ : ℝ ↦ Mu * (Lf : ℝ) * δ) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds) :
      Tendsto (fun δ : ℝ ↦ Mu * (Lf : ℝ) * δ) (𝓝[>] 0) (𝓝 (Mu * (Lf : ℝ) * 0)))
  have hr_le : deriv ur (cs 0) ≤ derivWithin V (Ioi x) x := by
    have hstep : ∀ δ ∈ Ioo 0 δ₀,
        (1 / δ) * (∫ t in (0 : ℝ)..δ, Real.exp (-ρ * t) * deriv ur (cs t)) -
          Mu * (Lf : ℝ) * δ ≤ derivWithin V (Ioi x) x := by
      intro δ hδ
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨r_δ, hr_δ, hbnd⟩ := hpert_bound δ hδ ε hε
      let k' : ℝ := x + r_δ / 2
      have hk'_gt : x < k' := by dsimp [k']; linarith
      have hk'_lt : k' < x + r_δ := by dsimp [k']; linarith
      have hk'_pos : 0 < k' - x := sub_pos.mpr hk'_gt
      have hx_int : x ∈ interior (Ioi (0 : ℝ)) := by rw [interior_Ioi]; exact hx
      have h1 := hbnd k' (by rw [abs_of_pos hk'_pos]; linarith)
      rw [abs_of_pos hk'_pos] at h1
      have hsl : slope V x k' ≤ derivWithin V (Ioi x) x :=
        hV_conc.slope_le_rightDeriv hx (hx.trans hk'_gt) hk'_gt
          (hV_conc.hasDerivWithinAt_rightDeriv_of_mem_interior hx_int).differentiableWithinAt
      rw [slope_def_field, div_le_iff₀ hk'_pos] at hsl
      have h2 : (((k' - x) / δ) * (∫ t in (0 : ℝ)..δ, Real.exp (-ρ * t) * deriv ur (cs t)) -
          (Mu * (Lf : ℝ) * δ + ε) * (k' - x)) / (k' - x) ≤ derivWithin V (Ioi x) x := by
        rw [div_le_iff₀ hk'_pos]; linarith
      have hsimp : (((k' - x) / δ) * (∫ t in (0 : ℝ)..δ, Real.exp (-ρ * t) * deriv ur (cs t)) -
          (Mu * (Lf : ℝ) * δ + ε) * (k' - x)) / (k' - x) =
          (1 / δ) * (∫ t in (0 : ℝ)..δ, Real.exp (-ρ * t) * deriv ur (cs t)) -
            (Mu * (Lf : ℝ) * δ + ε) := by
        field_simp [hk'_pos.ne', hδ.1.ne']
      rw [hsimp] at h2; linarith
    exact le_of_tendsto (by simpa [one_div, inv_mul_eq_div] using htend_int.sub hlin_tend)
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT hδ₀) hstep)
  have hl_ge : derivWithin V (Iio x) x ≤ deriv ur (cs 0) := by
    have hstep : ∀ δ ∈ Ioo 0 δ₀,
        derivWithin V (Iio x) x ≤
          (1 / δ) * (∫ t in (0 : ℝ)..δ, Real.exp (-ρ * t) * deriv ur (cs t)) +
            Mu * (Lf : ℝ) * δ := by
      intro δ hδ
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨r_δ, hr_δ, hbnd⟩ := hpert_bound δ hδ ε hε
      have hmax_lt : max (x / 2) (x - r_δ) < x := max_lt (by linarith) (by linarith)
      let k' : ℝ := (max (x / 2) (x - r_δ) + x) / 2
      have hk'_gt : max (x / 2) (x - r_δ) < k' := by dsimp [k']; linarith
      have hk'_lt : k' < x := by dsimp [k']; linarith
      have hk'_pos_x : 0 < x - k' := sub_pos.mpr hk'_lt
      have hk'_mem : 0 < k' := by linarith [le_max_left (x / 2) (x - r_δ)]
      have hx_int : x ∈ interior (Ioi (0 : ℝ)) := by rw [interior_Ioi]; exact hx
      have h1 := hbnd k' (by
        rw [abs_sub_comm, abs_of_pos hk'_pos_x]
        linarith [le_max_right (x / 2) (x - r_δ)])
      rw [abs_sub_comm, abs_of_pos hk'_pos_x] at h1
      have hsl : derivWithin V (Iio x) x ≤ slope V k' x :=
        hV_conc.leftDeriv_le_slope hk'_mem hx hk'_lt
          (hV_conc.hasDerivWithinAt_leftDeriv_of_mem_interior hx_int).differentiableWithinAt
      rw [slope_def_field, le_div_iff₀ hk'_pos_x] at hsl
      have h2 : derivWithin V (Iio x) x ≤
          (-(((k' - x) / δ) * (∫ t in (0 : ℝ)..δ, Real.exp (-ρ * t) * deriv ur (cs t)) -
            (Mu * (Lf : ℝ) * δ + ε) * (x - k'))) / (x - k') := by
        rw [le_div_iff₀ hk'_pos_x]; linarith
      have hsimp : (-(((k' - x) / δ) * (∫ t in (0 : ℝ)..δ, Real.exp (-ρ * t) * deriv ur (cs t)) -
          (Mu * (Lf : ℝ) * δ + ε) * (x - k'))) / (x - k') =
          (1 / δ) * (∫ t in (0 : ℝ)..δ, Real.exp (-ρ * t) * deriv ur (cs t)) +
            (Mu * (Lf : ℝ) * δ + ε) := by
        field_simp [hk'_pos_x.ne', hδ.1.ne']; ring
      rw [hsimp] at h2; linarith
    exact ge_of_tendsto (by simpa [one_div, inv_mul_eq_div] using htend_int.add hlin_tend)
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT hδ₀) hstep)
  have hx_int : x ∈ interior (Ioi (0 : ℝ)) := by rw [interior_Ioi]; exact hx
  have hdiff_x := concaveOn_differentiableAt_of_leftDeriv_le_rightDeriv
    hV_conc hx_int (hl_ge.trans hr_le)
  have hd_eq : deriv V x = derivWithin V (Ioi x) x :=
    (hdiff_x.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi x)).symm
  exact ⟨hdiff_x, hd_eq ▸ le_antisymm
    ((hV_conc.rightDeriv_le_leftDeriv_of_mem_interior hx_int).trans hl_ge) hr_le⟩

end ValueDifferentiabilityInterior

end Papers.arxiv_2203_10595

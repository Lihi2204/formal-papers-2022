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

public import Papers.arxiv_2203_10595.Bellman
public import Papers.arxiv_2203_10595.Defs
public import Papers.arxiv_2203_10595.RegularityHelpers
public import Papers.arxiv_2203_10595.ValueRegularity

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Theorem 1: Existence of Continuous-Consumption Solutions Implies Classical HJB Solution

Main theorem of Section 4 (proved in Appendix Section B) of Hosoya (`arXiv:2203.10595v4`): under
Assumptions R, U, and F, if every initial capital stock $k > 0$ admits a solution to the optimal
growth problem with continuous consumption, then the value function $\bar{V}$ is a classical
solution to the stationary Hamilton--Jacobi--Bellman equation on $\mathbb{R}_{++}$.

## Main declarations

* `Papers.arxiv_2203_10595.theorem1`:
  existence of continuous-consumption optimal solutions implies that `valueFunctionReal ρ u f`
  is a classical solution to the HJB equation.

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

section TheoremOne
/-- **Theorem 1 (Existence of Continuous-Consumption Solutions Implies Classical HJB Solution).**
Suppose Assumptions R, U, and F hold, and for every $k > 0$ there exists an optimal solution
$(k^*, c^*) \in A_k$ to the optimal growth problem with continuous consumption $c^*$. Then the value
function $\bar{V}$ is a classical solution to the stationary Hamilton--Jacobi--Bellman equation on
$\mathbb{R}_{++}$. -/
theorem theorem1 {ρ : ℝ} {u : ℝ → EReal} {f : ℝ → ℝ}
    (hR : AssumptionR ρ) (hU : AssumptionU u) (hF : AssumptionF f)
    (hex : ∀ k > 0, ∃ kstar cstar,
      IsOptimalSolution ρ u f k kstar cstar ∧ ContinuousOn cstar (Ici 0)) :
    IsClassicalHJBSolution ρ u f (valueFunctionReal ρ u f) := by
  let V := valueFunctionReal ρ u f
  have hfin : ∀ x > 0, ∃ v : ℝ, valueFunction ρ u f x = (v : EReal) := fun x hx ↦ by
    obtain ⟨ks, cs, hopt, _⟩ := hex x hx
    exact ⟨_, hopt.valueFunction_eq.2.choose_spec.1⟩
  have hV_conc : ConcaveOn ℝ (Ioi 0) V := valueFunctionReal_concaveOn hU hF hfin
  have hV_cd : ContDiffOn ℝ 1 V (Ioi 0) := valueFunctionReal_contDiffOn hR hU hF hex
  have hV_diff : ∀ x > 0, DifferentiableAt ℝ V x := fun x hx ↦
    valueFunctionReal_differentiableAt hR hU hF hex hx
  refine isClassicalHJBSolution_iff.mpr ⟨hV_cd, fun k hk ↦ le_antisymm ?_ ?_⟩
  · -- Upper bound: `H(k, V'(k)) ≤ ρ * V(k)`
    rw [hjbHamiltonian_le_iff]
    have hpos_c :
        ∀ c > 0, (((f k - c) * deriv V k : ℝ) : EReal) + u c ≤ ((ρ * V k : ℝ) : EReal) := by
      intro c hc
      obtain ⟨tstar, htstar, y, hy0, hy_box, hy_deriv, hy_bell⟩ :=
        exists_const_c_traj hR hU hF hex hk hc.le (hU.bot_lt hc)
      have hy_cont : ContinuousOn y (Icc 0 tstar) := fun s hs ↦ (hy_deriv s hs).continuousWithinAt
      have hy_d0 : HasDerivWithinAt y (f k - c) (Icc 0 tstar) 0 := by
        simpa [hy0] using hy_deriv 0 ⟨le_rfl, htstar.le⟩
      have hprod_d : HasDerivWithinAt (fun t ↦ Real.exp (-ρ * t) * V (y t))
          (-ρ * V k + deriv V k * (f k - c)) (Icc 0 tstar) 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-ρ * t)) (-ρ) 0 := by
          have ha : HasDerivAt (fun t : ℝ ↦ -ρ * t) (-ρ) 0 := by
            simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-ρ)
          have he := (Real.hasDerivAt_exp (-ρ * 0)).comp (0 : ℝ) ha
          simpa [Function.comp_def] using he
        have h2 : HasDerivWithinAt (fun t ↦ V (y t)) (deriv V k * (f k - c)) (Icc 0 tstar) 0 := by
          have hdV : HasDerivAt V (deriv V k) (y 0) := by
            rw [hy0]; exact (hV_diff k hk).hasDerivAt
          exact hdV.comp_hasDerivWithinAt 0 hy_d0
        exact (h1.hasDerivWithinAt.mul h2).congr_deriv (by rw [hy0]; simp)
      have h_ineq_lim : (u c).toReal ≤ ρ * V k - (f k - c) * deriv V k := by
        have hsl_t : Tendsto (fun t ↦ (Real.exp (-ρ * t) * V (y t) - V k) / t)
            (𝓝[>] 0) (𝓝 (-ρ * V k + deriv V k * (f k - c))) := by
          have ht := hasDerivWithinAt_iff_tendsto_slope.mp hprod_d
          have hnhds : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 tstar \ {0}] 0 :=
            nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsGT htstar)
              fun t ht_m ↦ ⟨⟨ht_m.1.le, ht_m.2.le⟩, ht_m.1.ne'⟩)
          have ht' : Tendsto (slope (fun t ↦ Real.exp (-ρ * t) * V (y t)) 0)
              (𝓝[>] 0) (𝓝 (-ρ * V k + deriv V k * (f k - c))) :=
            ht.mono_left hnhds
          refine ht'.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t _
          simp [slope_def_field, hy0]
        have hint_t := tendsto_integral_div_nhdsGT_zero htstar
          (show ContinuousOn (fun s : ℝ ↦ Real.exp (-ρ * s) * (u c).toReal) (Icc 0 tstar) from
            (Real.continuous_exp.comp
              ((continuous_const (y := -ρ)).mul continuous_id)).continuousOn.mul
              continuousOn_const)
        have hval0 : Real.exp (-ρ * 0) * (u c).toReal = (u c).toReal := by simp
        rw [hval0] at hint_t
        have h_ev : ∀ᶠ t in 𝓝[>] 0,
            (∫ s in (0 : ℝ)..t, Real.exp (-ρ * s) * (u c).toReal) / t ≤
              -((Real.exp (-ρ * t) * V (y t) - V k) / t) := by
          filter_upwards [Ioo_mem_nhdsGT htstar] with t ht
          have h1 := hy_bell t ⟨ht.1, ht.2.le⟩
          rw [← neg_div, div_le_div_iff_of_pos_right ht.1]; linarith
        have hlim := le_of_tendsto_of_tendsto hint_t hsl_t.neg h_ev
        linarith
      rw [← hU.coe_toReal hc, ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith
    intro c hc
    rcases eq_or_lt_of_le hc with rfl | hc_pos
    · by_cases hu0 : u 0 = ⊥
      · rw [hu0]; simp
      have hu0_coe : u 0 = ((u 0).toReal : EReal) :=
        (EReal.coe_toReal (hU.lt_top le_rfl).ne hu0).symm
      have hreal_ev : ∀ c > 0, (f k - c) * deriv V k + (u 0).toReal ≤ ρ * V k := by
        intro c hc
        have hle1 : (((f k - c) * deriv V k : ℝ) : EReal) + u 0 ≤
            (((f k - c) * deriv V k : ℝ) : EReal) + u c :=
          add_le_add_right (hU.monotoneOn le_rfl hc.le hc.le) _
        have hle2 := hle1.trans (hpos_c c hc)
        rwa [hu0_coe, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle2
      have hcont_lin : Continuous (fun x : ℝ ↦ (f k - x) * deriv V k + (u 0).toReal) :=
        ((continuous_const.sub continuous_id).mul continuous_const).add continuous_const
      have hnhds : Tendsto (fun x : ℝ ↦ (f k - x) * deriv V k + (u 0).toReal)
          (𝓝[>] 0) (𝓝 ((f k - 0) * deriv V k + (u 0).toReal)) :=
        hcont_lin.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hlim_le := le_of_tendsto hnhds (Filter.eventually_of_mem self_mem_nhdsWithin hreal_ev)
      rw [hu0_coe, ← EReal.coe_add, EReal.coe_le_coe_iff]
      exact hlim_le
    · exact hpos_c c hc_pos
  · -- Lower bound: `ρ * V(k) ≤ H(k, V'(k))` evaluated at `c*(0)`
    obtain ⟨kstar, cstar, hopt, hcstar_cont⟩ := hex k hk
    have hc0_nn : 0 ≤ cstar 0 := hopt.isAdmissible.c_nonneg le_rfl
    refine le_trans ?_ (le_hjbHamiltonian_of_nonneg hc0_nn)
    have hks_cont : ContinuousOn kstar (Icc 0 1) := by
      simpa only [uIcc_of_le zero_le_one] using (hopt.isAdmissible.k_ac zero_lt_one).continuousOn
    obtain ⟨Lv_k, hLv_k⟩ :=
      (hV_conc.locallyLipschitzOn_interior.mono
        fun z (hz : z ∈ Icc (k / 2) (3 * k / 2)) ↦ by
          rw [interior_Ioi]; have hz1 : k / 2 ≤ z := hz.1; change 0 < z
          linarith [hk]).exists_lipschitzOnWith_of_compact isCompact_Icc
    obtain ⟨Bk₀, hBk₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hF.continuousOn.comp hks_cont fun s hs ↦ hopt.isAdmissible.k_nonneg hs.1).sub
        (hcstar_cont.mono fun s hs ↦ hs.1))
    let Bk : ℝ := max Bk₀ 0 + 1
    have hBk : 0 < Bk := by dsimp [Bk]; linarith [le_max_right Bk₀ 0]
    have hks_lip : ∀ t ∈ Icc 0 1, |kstar t - k| ≤ Bk * t := fun t ht ↦ by
      rw [hopt.isAdmissible.eq_add_intervalIntegral hF ht.1, add_sub_cancel_left]
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := Bk) fun s hs ↦ by
        rw [uIoc_of_le ht.1] at hs; rw [Real.norm_eq_abs]
        exact ((hBk₀ s ⟨hs.1.le, hs.2.trans ht.2⟩).trans (le_max_left Bk₀ 0)).trans
          (by dsimp [Bk]; linarith)
      change |∫ s in (0 : ℝ)..t, f (kstar s) - cstar s| ≤ Bk * |t - 0| at hnorm
      simpa only [sub_zero, abs_of_nonneg ht.1] using hnorm
    have huc0_ne_bot : u (cstar 0) ≠ ⊥ := by
      rcases eq_or_lt_of_le hc0_nn with hc0_0 | hc0_gt
      · rw [← hc0_0]
        intro hbot
        let M : ℝ := -(|ρ * V k| + (Lv_k : ℝ) * Bk + 1) / Real.exp (-ρ) - 1
        have hM_neg : M < 0 := by
          dsimp [M]
          rw [neg_div]
          have : 0 < (|ρ * V k| + (Lv_k : ℝ) * Bk + 1) / Real.exp (-ρ) :=
            div_pos (by positivity) (Real.exp_pos _)
          linarith
        have hcomp_c : Tendsto (fun s ↦ u (cstar s)) (𝓝[Ici 0] 0) (𝓝 ⊥) := by
          have h0 : ContinuousWithinAt (fun s ↦ u (cstar s)) (Ici 0) 0 :=
            (hU.continuousOn (cstar 0) (hopt.isAdmissible.c_nonneg le_rfl)).comp
              (hcstar_cont 0 le_rfl) (fun s hs ↦ hopt.isAdmissible.c_nonneg hs)
          rw [ContinuousWithinAt, ← hc0_0, hbot] at h0
          exact h0
        obtain ⟨δ_M, hδ_M, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp
          (hcomp_c (Iio_mem_nhds (EReal.bot_lt_coe M)))
        let t : ℝ := min (1 / 2) (min (δ_M / 2) (k / (2 * Bk)))
        have ht : 0 < t := lt_min (by norm_num) (lt_min (half_pos hδ_M) (by positivity))
        have ht_le1 : t ≤ 1 := by linarith [min_le_left (1 / 2 : ℝ) (min (δ_M / 2) (k / (2 * Bk)))]
        obtain ⟨_, hc_int_t, hbell_t⟩ := eval7_bellman_eq hF hopt ht
        have hkst_mem : kstar t ∈ Icc (k / 2) (3 * k / 2) := by
          have h1 := abs_le.mp (hks_lip t ⟨ht.le, ht_le1⟩)
          have ht_b : Bk * t ≤ k / 2 := by
            have := (min_le_right (1 / 2 : ℝ) (min (δ_M / 2) (k / (2 * Bk)))).trans
              (min_le_right (δ_M / 2) (k / (2 * Bk)))
            rw [le_div_iff₀ (by positivity)] at this; linarith
          exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
        have hV_diff : |V (kstar t) - V k| ≤ (Lv_k : ℝ) * Bk * t := by
          have hd := hLv_k.dist_le_mul (kstar t) hkst_mem k ⟨by linarith, by linarith⟩
          rw [Real.dist_eq, Real.dist_eq] at hd
          calc |V (kstar t) - V k| ≤ (Lv_k : ℝ) * |kstar t - k| := hd
            _ ≤ (Lv_k : ℝ) * (Bk * t) :=
                mul_le_mul_of_nonneg_left (hks_lip t ⟨ht.le, ht_le1⟩) (NNReal.coe_nonneg Lv_k)
            _ = (Lv_k : ℝ) * Bk * t := by ring
        obtain ⟨vk, hvk⟩ := hopt.finite
        have hfin_k := finite_parts_of_discountedUtility_eq_coe
          hopt.isAdmissible.integralDefined hvk
        obtain ⟨_, hae_k⟩ := integrableOn_discounted_toReal_of_finite_parts
          hopt.isAdmissible.integralDefined.measurable hfin_k.1 hfin_k.2
        have hint_M : (∫ s in (0 : ℝ)..t, Real.exp (-ρ * s) * (u (cstar s)).toReal) ≤
            t * (Real.exp (-ρ * t) * M) := by
          have h1 : (∫ s in (0 : ℝ)..t, Real.exp (-ρ * s) * (u (cstar s)).toReal) ≤
              ∫ s in (0 : ℝ)..t, Real.exp (-ρ * t) * M := by
            refine intervalIntegral.integral_mono_ae_restrict ht.le hc_int_t
              intervalIntegrable_const ?_
            have hae_icc : ∀ᵐ s ∂volume.restrict (Icc 0 t),
                ⊥ < u (cstar s) ∧ u (cstar s) < ⊤ := by
              rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
              exact ae_mono (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl) hae_k
            filter_upwards [hae_icc, ae_restrict_mem measurableSet_Icc] with s ⟨hb, htop⟩ hs
            have hs_ball : u (cstar s) ∈ Iio (M : EReal) := hδ_sub ⟨by
              rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
              linarith [hs.2, min_le_right (1 / 2 : ℝ) (min (δ_M / 2) (k / (2 * Bk))),
                min_le_left (δ_M / 2) (k / (2 * Bk))], hs.1⟩
            have htoReal_le : (u (cstar s)).toReal ≤ M := by
              cases huc : u (cstar s) with
              | bot => rw [huc] at hb; simp at hb
              | top => rw [huc] at htop; simp at htop
              | coe r =>
                rw [huc, mem_Iio, EReal.coe_lt_coe_iff] at hs_ball
                simpa using hs_ball.le
            have hρ_pos : 0 < ρ := hR
            have hexp_ge : Real.exp (-ρ * t) ≤ Real.exp (-ρ * s) :=
              Real.exp_le_exp.mpr (by nlinarith [hρ_pos, hs.2])
            calc Real.exp (-ρ * s) * (u (cstar s)).toReal
                ≤ Real.exp (-ρ * s) * M := mul_le_mul_of_nonneg_left htoReal_le (Real.exp_nonneg _)
              _ ≤ Real.exp (-ρ * t) * M := mul_le_mul_of_nonpos_right hexp_ge hM_neg.le
          rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
          exact h1
        have hV_up : V (kstar t) ≤ V k + (Lv_k : ℝ) * Bk * t := by linarith [(abs_le.mp hV_diff).2]
        have h1exp : 1 - Real.exp (-ρ * t) ≤ ρ * t := by linarith [Real.add_one_le_exp (-ρ * t)]
        have hρ_pos : 0 < ρ := hR
        have hexp_ge_r : Real.exp (-ρ) ≤ Real.exp (-ρ * t) :=
          Real.exp_le_exp.mpr (by nlinarith [hρ_pos, ht_le1])
        have hexp_le1 : Real.exp (-ρ * t) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [hρ_pos, ht])
        have hcomb : (1 - Real.exp (-ρ * t)) * V k - Real.exp (-ρ * t) * (Lv_k : ℝ) * Bk * t ≤
            t * (Real.exp (-ρ * t) * M) := by nlinarith [Real.exp_pos (-ρ * t)]
        have hdiv : -(|ρ * V k| + (Lv_k : ℝ) * Bk) ≤ Real.exp (-ρ * t) * M := by
          have hstep : (-|ρ * V k| - (Lv_k : ℝ) * Bk) * t ≤ t * (Real.exp (-ρ * t) * M) := by
            have hv_lb : -|ρ * V k| * t ≤ (1 - Real.exp (-ρ * t)) * V k := by
              rcases le_total 0 (V k) with hv | hv
              · have hnonneg : 0 ≤ (1 - Real.exp (-ρ * t)) * V k := by
                  nlinarith [Real.exp_pos (-ρ * t)]
                nlinarith [abs_nonneg (ρ * V k), ht]
              · rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hR.le hv)]
                nlinarith
            have hlv_le : Real.exp (-ρ * t) * ((Lv_k : ℝ) * Bk * t) ≤ (Lv_k : ℝ) * Bk * t :=
              mul_le_of_le_one_left (by positivity) hexp_le1
            linarith
          exact le_of_mul_le_mul_left (by linarith : t * (-(|ρ * V k| + (Lv_k : ℝ) * Bk)) ≤
            t * (Real.exp (-ρ * t) * M)) ht
        have hM_lower : -(|ρ * V k| + (Lv_k : ℝ) * Bk) / Real.exp (-ρ) ≤ M := by
          rw [div_le_iff₀ (Real.exp_pos _)]; nlinarith [Real.exp_pos (-ρ)]
        dsimp [M] at hM_lower
        have hsplit : (|ρ * V k| + (Lv_k : ℝ) * Bk + 1) / Real.exp (-ρ) =
            (|ρ * V k| + (Lv_k : ℝ) * Bk) / Real.exp (-ρ) + 1 / Real.exp (-ρ) := add_div _ _ _
        have hpos_e : 0 < 1 / Real.exp (-ρ) := div_pos zero_lt_one (Real.exp_pos _)
        rw [neg_div, neg_div, hsplit] at hM_lower
        linarith
      · exact (hU.bot_lt hc0_gt).ne'
    have huc0_coe : u (cstar 0) = ((u (cstar 0)).toReal : EReal) :=
      (EReal.coe_toReal (hU.lt_top hc0_nn).ne huc0_ne_bot).symm
    set u₀_cs : ℝ := (u (cstar 0)).toReal
    have hcomp0 : ContinuousWithinAt (fun s ↦ u (cstar s)) (Ici 0) 0 :=
      (hU.continuousOn (cstar 0) hc0_nn).comp (hcstar_cont 0 le_rfl)
        (fun s hs ↦ hopt.isAdmissible.c_nonneg hs)
    have hopen_u0 : Ioo ((u₀_cs - 1 : ℝ) : EReal) ((u₀_cs + 1 : ℝ) : EReal) ∈ 𝓝 (u (cstar 0)) := by
      rw [huc0_coe]
      exact Ioo_mem_nhds (EReal.coe_lt_coe_iff.mpr (by linarith))
        (EReal.coe_lt_coe_iff.mpr (by linarith))
    obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ := Metric.mem_nhdsWithin_iff.mp (hcomp0 hopen_u0)
    let δ₀ : ℝ := min 1 (δ₁ / 2)
    have hδ₀ : 0 < δ₀ := lt_min zero_lt_one (half_pos hδ₁)
    have hδ₀_le1 : δ₀ ≤ 1 := min_le_left _ _
    have huc_coe_Icc : ∀ s ∈ Icc 0 δ₀, u (cstar s) = ((u (cstar s)).toReal : EReal) := fun s hs ↦ by
      have hm := hδ₁_sub ⟨by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
        linarith [hs.2, min_le_right (1 : ℝ) (δ₁ / 2)], hs.1⟩
      exact (EReal.coe_toReal ((lt_trans hm.2 (EReal.coe_lt_top _)).ne)
        ((lt_trans (EReal.bot_lt_coe _) hm.1).ne')).symm
    have hur_cont_cs : ContinuousOn (fun s ↦ (u (cstar s)).toReal) (Icc 0 δ₀) := by
      rw [Metric.continuousOn_iff]
      intro s hs ε hε
      set w : ℝ := (u (cstar s)).toReal
      have hopen_w : Ioo ((w - ε : ℝ) : EReal) ((w + ε : ℝ) : EReal) ∈ 𝓝 (u (cstar s)) := by
        rw [huc_coe_Icc s hs]
        exact Ioo_mem_nhds (EReal.coe_lt_coe_iff.mpr (by linarith))
          (EReal.coe_lt_coe_iff.mpr (by linarith))
      have hcomp_s : ContinuousWithinAt (fun z ↦ u (cstar z)) (Icc 0 δ₀) s :=
        ((hU.continuousOn (cstar s) (hopt.isAdmissible.c_nonneg hs.1)).comp
          (hcstar_cont s hs.1) (fun z hz ↦ hopt.isAdmissible.c_nonneg hz)).mono
            (fun _ hz ↦ hz.1)
      obtain ⟨δ_w, hδ_w, hδ_w_sub⟩ := Metric.mem_nhdsWithin_iff.mp (hcomp_s hopen_w)
      refine ⟨δ_w, hδ_w, fun z hz hdist ↦ ?_⟩
      have hm := hδ_w_sub ⟨hdist, hz⟩
      rw [mem_preimage, huc_coe_Icc z hz, mem_Ioo, EReal.coe_lt_coe_iff,
        EReal.coe_lt_coe_iff] at hm
      rw [Real.dist_eq, abs_sub_lt_iff]
      exact ⟨by linarith, by linarith⟩
    have hV_lim : Tendsto (fun t ↦ (V (kstar t) - V k) / t) (𝓝[>] 0) (𝓝 (ρ * V k - u₀_cs)) := by
      have ht_exp : Tendsto (fun t ↦ ((1 - Real.exp (-ρ * t)) / t) * V k) (𝓝[>] 0) (𝓝 (ρ * V k)) :=
        (tendsto_one_sub_exp_mul_div_zero ρ).mul_const (V k)
      have ht_int := tendsto_integral_div_nhdsGT_zero hδ₀
        (show ContinuousOn (fun s : ℝ ↦ Real.exp (-ρ * s) * (u (cstar s)).toReal) (Icc 0 δ₀) from
          (Real.continuous_exp.comp
            ((continuous_const (y := -ρ)).mul continuous_id)).continuousOn.mul hur_cont_cs)
      have hgu0 : Real.exp (-ρ * 0) * (u (cstar 0)).toReal = u₀_cs := by simp [u₀_cs]
      rw [hgu0] at ht_int
      have hexp_id : Tendsto (fun t : ℝ ↦ Real.exp (-ρ * t)) (𝓝[>] 0) (𝓝 1) := by
        have hc_e : Continuous (fun t : ℝ ↦ Real.exp (-ρ * t)) :=
          Real.continuous_exp.comp (continuous_const.mul continuous_id)
        simpa using (hc_e.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      have hprod : Tendsto (fun t ↦ Real.exp (-ρ * t) * ((V (kstar t) - V k) / t))
          (𝓝[>] 0) (𝓝 (ρ * V k - u₀_cs)) := by
        refine (ht_exp.sub ht_int).congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hδ₀] with t ht
        obtain ⟨_, _, hbell_t⟩ := eval7_bellman_eq hF hopt ht.1
        dsimp [V, u₀_cs] at hbell_t ⊢
        simp only [neg_mul] at hbell_t ⊢
        field_simp [ht.1.ne']; linarith
      have hdiv_exp : Tendsto (fun t ↦ (Real.exp (-ρ * t) * ((V (kstar t) - V k) / t)) /
          Real.exp (-ρ * t)) (𝓝[>] 0) (𝓝 ((ρ * V k - u₀_cs) / 1)) :=
        hprod.div hexp_id one_ne_zero
      rw [div_one] at hdiv_exp
      refine hdiv_exp.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t _
      exact mul_div_cancel_left₀ _ (Real.exp_ne_zero _)
    have hks_lim : Tendsto (fun t ↦ (kstar t - k) / t) (𝓝[>] 0) (𝓝 (f k - cstar 0)) := by
      have hg_cont : ContinuousOn (fun s ↦ f (kstar s) - cstar s) (Icc 0 1) :=
        ((hF.continuousOn.comp hks_cont fun s hs ↦ hopt.isAdmissible.k_nonneg hs.1).sub
          (hcstar_cont.mono fun s hs ↦ hs.1))
      have ht0 := tendsto_integral_div_nhdsGT_zero zero_lt_one hg_cont
      have hg0 : f (kstar 0) - cstar 0 = f k - cstar 0 := by
        rw [hopt.isAdmissible.apply_zero]
      rw [hg0] at ht0
      refine ht0.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      rw [hopt.isAdmissible.eq_add_intervalIntegral hF ht.1.le, add_sub_cancel_left]
    have hV_upper : Tendsto (fun t ↦ deriv V k * ((kstar t - k) / t))
        (𝓝[>] 0) (𝓝 (deriv V k * (f k - cstar 0))) :=
      hks_lim.const_mul (deriv V k)
    have h_ev : ∀ᶠ t in 𝓝[>] 0,
        (V (kstar t) - V k) / t ≤ deriv V k * ((kstar t - k) / t) := by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min 1 (k / (2 * Bk)) from
        lt_min zero_lt_one (by positivity))] with t ht
      have ht_le1 : t ≤ 1 := (ht.2.trans_le (min_le_left _ _)).le
      have hkst_pos : 0 < kstar t := by
        have h1 := abs_le.mp (hks_lip t ⟨ht.1.le, ht_le1⟩)
        have hb : Bk * t ≤ k / 2 := by
          have hlt := ht.2.trans_le (min_le_right (1 : ℝ) (k / (2 * Bk)))
          have := (lt_div_iff₀ (by positivity)).mp hlt
          linarith
        linarith [h1.1]
      have hk_int : k ∈ interior (Ioi (0 : ℝ)) := by rw [interior_Ioi]; exact hk
      have hconc := concaveOn_sub_le_deriv_mul hV_conc hk_int hkst_pos (hV_diff k hk)
      rw [div_le_iff₀ ht.1, mul_div_assoc', div_mul_cancel₀ _ ht.1.ne']
      exact hconc
    have hlim_ineq := le_of_tendsto_of_tendsto hV_lim hV_upper h_ev
    rw [huc0_coe, ← EReal.coe_add, EReal.coe_le_coe_iff]
    dsimp [u₀_cs] at hlim_ineq
    linarith


end TheoremOne

end Papers.arxiv_2203_10595

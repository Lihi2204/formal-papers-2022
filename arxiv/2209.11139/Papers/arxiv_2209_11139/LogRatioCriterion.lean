module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yevgeniy Kovchegov, Alex Negrón, Clarice Pertel, and Christopher Wang,
"Extensions of True Skewness for Unimodal Distributions", arXiv:2209.11139 (v1),
https://arxiv.org/abs/2209.11139. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2209_11139.DominanceCriteria

import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2209_11139.Properties

/-!
# Log-Density-Ratio Single-Crossing Criteria

This module establishes the two reusable log-density-ratio criteria for $\frac{d}{dp}\nu_p(\mu) > 0$
and true positive skewness used across Section 2.2 and Section 4 of `arXiv:2209.11139v1` under
standard Lean axioms:
1. On $(0, \infty)$: if $R_p(x) = \log(f(\nu_p - x) / f(\nu_p + x))$ tends to $-\infty$ as
   $x \to \nu_p^-$ (in particular whenever $f(x) \to 0$ as $x \to 0^+$) and $R_p'$ has at most one
   zero in $(0, \nu_p)$, then $R_p$ changes sign strictly once from positive to negative and
   $\frac{d}{dp}\nu_p(\mu) > 0$, yielding true positive skewness via the open-closed threshold
   lemma whenever $\max(C, \nu_0) < \nu_1(\mu)$.
2. On $\mathbb{R}$: if $R_p$ has $R_p''(x) < 0$ for all $x > 0$ and $R_p'(x_1) < 0$ for some
   $x_1 > 0$, then $R_p'(0) > 0$, $R_p$ crosses zero strictly once on $(0, \infty)$, and
   $\frac{d}{dp}\nu_p(\mu) > 0$.

## Main declarations

* `tendsto_logRatio_nhdsLT_atBot`: boundary divergence $R_p(x) \to -\infty$ as $x \to \nu^-$ when
  $f(x) \to 0$ as $x \to 0^+$.
* `deriv_pMean_pos_of_atMostOne_critPt_logRatio`: single-critical-point criterion for $R_p$ on
  $(0, \nu_p)$.
* `isTrulyPositivelySkewed_of_atMostOne_critPt_logRatio`: threshold bootstrap wrapper for
  half-line families.
* `deriv_pMean_pos_and_deriv_zero_pos_of_deriv2_neg_logRatio`: strictly concave log-ratio
  criterion on $\mathbb{R}$.

## Source correspondence

`SkewnessJournalARXIV.tex`:
- Section 3.3 and Section 4 (Discussion of $R_p(x)$).

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2209_11139

/-- If $f$ is continuous and positive on $(0, \infty)$ and $f(x) \to 0$ as $x \to 0^+$, then for
every $\nu > 0$, $\log(f(\nu - x) / f(\nu + x)) \to -\infty$ as $x \to \nu^-$. -/
theorem tendsto_logRatio_nhdsLT_atBot {f : ℝ → ℝ} {ν : ℝ} (hν : 0 < ν)
    (hf_pos : ∀ x > 0, 0 < f x) (hf_cont : ContinuousOn f (Ioi 0))
    (hf_zero : Tendsto f (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun x ↦ Real.log (f (ν - x) / f (ν + x))) (𝓝[<] ν) atBot := by
  have hsub : Tendsto (fun x : ℝ ↦ ν - x) (𝓝[<] ν) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun x hx ↦ sub_pos.mpr (mem_Iio.mp hx)⟩
    have hc : Continuous (fun x : ℝ ↦ ν - x) := continuous_const.sub continuous_id
    have ht := hc.tendsto ν
    rw [sub_self] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  have hnum : Tendsto (fun x ↦ f (ν - x)) (𝓝[<] ν) (𝓝 0) := hf_zero.comp hsub
  have hden : Tendsto (fun x ↦ f (ν + x)) (𝓝[<] ν) (𝓝 (f (2 * ν))) := by
    have h2 : 2 * ν ∈ Ioi (0 : ℝ) := mem_Ioi.mpr (by linarith)
    have hcont_at : ContinuousAt f (2 * ν) := hf_cont.continuousAt (Ioi_mem_nhds h2)
    have hc : Continuous (fun x : ℝ ↦ ν + x) := continuous_const.add continuous_id
    have hadd : Tendsto (fun x : ℝ ↦ ν + x) (𝓝 ν) (𝓝 (2 * ν)) := by
      have ht := hc.tendsto ν
      rwa [← two_mul] at ht
    exact (hcont_at.tendsto.comp hadd).mono_left nhdsWithin_le_nhds
  have hquot : Tendsto (fun x ↦ f (ν - x) / f (ν + x)) (𝓝[<] ν) (𝓝 0) := by
    rw [← zero_div (f (2 * ν))]
    exact hnum.div hden (hf_pos (2 * ν) (by linarith)).ne'
  have hpos : ∀ᶠ x in 𝓝[<] ν, 0 < f (ν - x) / f (ν + x) := by
    filter_upwards [Ioo_mem_nhdsLT hν] with x hx
    exact div_pos (hf_pos _ (sub_pos.mpr hx.2)) (hf_pos _ (by linarith [hx.1]))
  exact Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hquot, hpos⟩)

/-- Log-density-ratio single-critical-point criterion on $(0, \infty)$: if $f$ is continuous and
strictly positive on $(0, \infty)$, vanishes on $(-\infty, 0]$, and at $p > 1$ (with
$p + \varepsilon \in \mathcal{D}_\mu$) the log-ratio $R(x) = \log(f(\nu_p - x) / f(\nu_p + x))$
tends to $-\infty$ as $x \to \nu_p^-$ and `deriv R` vanishes at most once on $(0, \nu_p)$, then
$\frac{d}{dp}\nu_p(\mu) > 0$. -/
theorem deriv_pMean_pos_of_atMostOne_critPt_logRatio {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfm : AEMeasurable f) (hf_out : ∀ x ≤ 0, f x = 0)
    (hf_pos : ∀ x > 0, 0 < f x) (hf_cont : ContinuousOn f (Ioi 0))
    {p ε : ℝ} (hp1 : 1 < p) (hε : 0 < ε) (hpε : p + ε ∈ pMeanDomain μ)
    (hR_bot : Tendsto (fun x ↦ Real.log (f (pMean μ p - x) / f (pMean μ p + x)))
      (𝓝[<] (pMean μ p)) atBot)
    (hR_crit : ∀ x₁ ∈ Ioo 0 (pMean μ p), ∀ x₂ ∈ Ioo 0 (pMean μ p),
      deriv (fun y ↦ Real.log (f (pMean μ p - y) / f (pMean μ p + y))) x₁ = 0 →
      deriv (fun y ↦ Real.log (f (pMean μ p - y) / f (pMean μ p + y))) x₂ = 0 → x₁ = x₂) :
    0 < deriv (pMean μ) p := by
  set ν := pMean μ p
  set R : ℝ → ℝ := fun x ↦ Real.log (f (ν - x) / f (ν + x))
  have hp_dom : p ∈ pMeanDomain μ := mem_pMeanDomain_of_le hp1.le (by linarith) hpε
  have hf_nn : 0 ≤ᵐ[volume] f := ae_of_all _ fun x ↦ by
    change 0 ≤ f x
    rcases le_or_gt x 0 with hx | hx
    · rw [hf_out x hx]
    · exact (hf_pos x hx).le
  have hsupp : μ (Ioi 0)ᶜ = 0 := by
    rw [hμ, withDensity_apply _ measurableSet_Ioi.compl,
      lintegral_eq_zero_iff' hfm.ennreal_ofReal.restrict]
    filter_upwards [ae_restrict_mem measurableSet_Ioi.compl] with x hx
    rw [mem_compl_iff, mem_Ioi, not_lt] at hx
    simp [hf_out x hx]
  have hν : 0 < ν := lt_pMean_of_Ioi hsupp hp_dom
  have hloc : HasLocalBoundedDensity μ ν :=
    hasLocalBoundedDensity_of_continuousAt hμ (hf_cont.continuousAt (Ioi_mem_nhds hν))
  have hR_cont : ContinuousOn R (Ico 0 ν) := by
    intro x hx
    have h1 : ContinuousWithinAt (fun y ↦ f (ν - y)) (Ico 0 ν) x :=
      (hf_cont (ν - x) (mem_Ioi.mpr (sub_pos.mpr hx.2))).comp
        (continuous_const.sub continuous_id).continuousWithinAt
        (fun y hy ↦ mem_Ioi.mpr (sub_pos.mpr hy.2))
    have h2 : ContinuousWithinAt (fun y ↦ f (ν + y)) (Ico 0 ν) x :=
      (hf_cont (ν + x) (mem_Ioi.mpr (by linarith [hx.1, hν]))).comp
        (continuous_const.add continuous_id).continuousWithinAt
        (fun y hy ↦ mem_Ioi.mpr (by linarith [hy.1, hν]))
    have hdiv : ContinuousWithinAt (fun y ↦ f (ν - y) / f (ν + y)) (Ico 0 ν) x :=
      h1.div h2 (hf_pos _ (by linarith [hx.1, hν])).ne'
    have hq_pos : f (ν - x) / f (ν + x) ≠ 0 :=
      (div_pos (hf_pos _ (sub_pos.mpr hx.2)) (hf_pos _ (by linarith [hx.1, hν]))).ne'
    exact hdiv.log hq_pos
  have hR0 : R 0 = 0 := by
    dsimp [R]
    rw [sub_zero, add_zero, div_self (hf_pos ν hν).ne', Real.log_one]
  -- Step 1: R takes a strictly positive value on (0, ν)
  have hex_pos : ∃ x₁ ∈ Ioo 0 ν, 0 < R x₁ := by
    by_contra hno
    push Not at hno
    obtain ⟨_, hHp_eq, _, _, hR_int, hL_int⟩ :=
      tailMeasures_isProbabilityMeasure hμ hfm hf_nn hp1 hp_dom
    have hle_pt : ∀ y ∈ Ioi (0 : ℝ), y ^ (p - 1) * f (ν - y) ≤ y ^ (p - 1) * f (ν + y) := by
      intro y hy
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hy.le _)
      rcases lt_or_ge y ν with hyν | hyν
      · have hlog := hno y ⟨hy, hyν⟩
        have hq_pos : 0 < f (ν - y) / f (ν + y) :=
          div_pos (hf_pos _ (sub_pos.mpr hyν)) (hf_pos _ (by linarith [mem_Ioi.mp hy]))
        have hq_le : f (ν - y) / f (ν + y) ≤ 1 :=
          ((Real.log_le_iff_le_exp hq_pos).mp hlog).trans_eq Real.exp_zero
        exact (div_le_one (hf_pos _ (by linarith [mem_Ioi.mp hy]))).mp hq_le
      · rw [hf_out (ν - y) (by linarith)]
        exact (hf_pos _ (by linarith [mem_Ioi.mp hy])).le
    have hdiff_int : IntegrableOn
        (fun y : ℝ ↦ y ^ (p - 1) * f (ν + y) - y ^ (p - 1) * f (ν - y)) (Ioi 0) volume :=
      hR_int.sub hL_int
    have hint_zero : ∫ y in Ioi (0 : ℝ),
        (y ^ (p - 1) * f (ν + y) - y ^ (p - 1) * f (ν - y)) = 0 := by
      rw [integral_sub hR_int hL_int, ← pMeanNormConst_def, hHp_eq, sub_self]
    have hsub_oi : Ioo ν (ν + 1) ⊆ Ioi 0 := fun y hy ↦ hν.trans hy.1
    have hpos_sub : 0 < ∫ y in Ioo ν (ν + 1),
        (y ^ (p - 1) * f (ν + y) - y ^ (p - 1) * f (ν - y)) := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae ?_ (hdiff_int.mono_set hsub_oi)]
      · have hsupp_eq : Function.support
            (fun y : ℝ ↦ y ^ (p - 1) * f (ν + y) - y ^ (p - 1) * f (ν - y)) ∩ Ioo ν (ν + 1) =
            Ioo ν (ν + 1) := by
          ext y
          simp only [mem_inter_iff, Function.mem_support, and_iff_right_iff_imp]
          intro hy
          rw [hf_out (ν - y) (by linarith [hy.1]), mul_zero, sub_zero]
          exact (mul_pos (Real.rpow_pos_of_pos (hν.trans hy.1) _)
            (hf_pos _ (by linarith [hy.1]))).ne'
        rw [hsupp_eq, Real.volume_Ioo]
        exact ENNReal.ofReal_pos.mpr (by linarith)
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
        exact sub_nonneg.mpr (hle_pt y (hsub_oi hy))
    have hle_tot : ∫ y in Ioo ν (ν + 1),
        (y ^ (p - 1) * f (ν + y) - y ^ (p - 1) * f (ν - y)) ≤
        ∫ y in Ioi (0 : ℝ), (y ^ (p - 1) * f (ν + y) - y ^ (p - 1) * f (ν - y)) := by
      refine setIntegral_mono_set hdiff_int ?_ hsub_oi.eventuallySubset
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      exact sub_nonneg.mpr (hle_pt y hy)
    linarith
  obtain ⟨x₁, hx₁, hRx₁⟩ := hex_pos
  -- Step 2: Find b ∈ (x₁, ν) with R < 0 on [b, ν), and maximize R on [0, b]
  have hev_neg : {x : ℝ | R x < 0} ∈ 𝓝[<] ν := hR_bot.eventually (eventually_lt_atBot 0)
  rw [nhdsWithin, Filter.mem_inf_principal] at hev_neg
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hev_neg
  set b : ℝ := (max x₁ (ν - δ / 2) + ν) / 2
  have hb_gt_x₁ : x₁ < b := by
    have : x₁ ≤ max x₁ (ν - δ / 2) := le_max_left _ _
    dsimp [b]; linarith [hx₁.2]
  have hb_lt_ν : b < ν := by
    have : max x₁ (ν - δ / 2) < ν := max_lt hx₁.2 (by linarith)
    dsimp [b]; linarith
  have hR_neg_ge_b : ∀ x ∈ Ico b ν, R x < 0 := by
    intro x hx
    refine hball ?_ hx.2
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hge : ν - δ / 2 ≤ max x₁ (ν - δ / 2) := le_max_right _ _
    constructor <;> dsimp [b] at hx <;> linarith [hx.1, hx.2]
  have hsub_Icc : Icc 0 b ⊆ Ico 0 ν := fun x hx ↦ ⟨hx.1, hx.2.trans_lt hb_lt_ν⟩
  obtain ⟨x_star, hx_star_mem, hx_star_max⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (hx₁.1.le.trans hb_gt_x₁.le))
      (hR_cont.mono hsub_Icc)
  have hx₁_Icc : x₁ ∈ Icc 0 b := ⟨hx₁.1.le, hb_gt_x₁.le⟩
  have hRx_star_pos : 0 < R x_star := hRx₁.trans_le (hx_star_max hx₁_Icc)
  have hx_star_ne0 : x_star ≠ 0 := fun h0 ↦ by
    rw [h0, hR0] at hRx_star_pos; exact lt_irrefl 0 hRx_star_pos
  have hx_star_neb : x_star ≠ b := fun hb ↦ by
    have := hR_neg_ge_b b ⟨le_rfl, hb_lt_ν⟩
    rw [hb] at hRx_star_pos; linarith
  have hx_star_Ioo : x_star ∈ Ioo 0 b :=
    ⟨lt_of_le_of_ne hx_star_mem.1 hx_star_ne0.symm, lt_of_le_of_ne hx_star_mem.2 hx_star_neb⟩
  have hx_star_in : x_star ∈ Ioo 0 ν := ⟨hx_star_Ioo.1, hx_star_Ioo.2.trans hb_lt_ν⟩
  have hmax_all : ∀ x ∈ Ico 0 ν, R x ≤ R x_star := by
    intro x hx
    rcases le_or_gt x b with hxb | hbx
    · exact hx_star_max ⟨hx.1, hxb⟩
    · exact (hR_neg_ge_b x ⟨hbx.le, hx.2⟩).le.trans hRx_star_pos.le
  have hloc_max : IsLocalMax R x_star :=
    Filter.eventually_of_mem (Ioo_mem_nhds hx_star_in.1 hx_star_in.2)
      fun x hx ↦ hmax_all x ⟨hx.1.le, hx.2⟩
  have hderiv_star : deriv R x_star = 0 := hloc_max.deriv_eq_zero
  -- Step 3a: R x > 0 on (0, x_star)
  have hpos_left : ∀ x ∈ Ioo 0 x_star, 0 < R x := by
    intro x₀ hx₀
    by_contra hle
    push Not at hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · have hsub0 : Icc 0 x_star ⊆ Ico 0 ν :=
        fun x hx ↦ ⟨hx.1, hx.2.trans_lt hx_star_in.2⟩
      obtain ⟨z, hz_mem, hz_min⟩ :=
        isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hx_star_in.1.le) (hR_cont.mono hsub0)
      have hRz : R z < 0 := (hz_min ⟨hx₀.1.le, hx₀.2.le⟩).trans_lt hlt
      have hz0 : z ≠ 0 := fun h ↦ by rw [h, hR0] at hRz; exact lt_irrefl 0 hRz
      have hzs : z ≠ x_star := fun h ↦ by rw [h] at hRz; linarith
      have hz_oo : z ∈ Ioo 0 x_star :=
        ⟨lt_of_le_of_ne hz_mem.1 hz0.symm, lt_of_le_of_ne hz_mem.2 hzs⟩
      have hloc_min : IsLocalMin R z :=
        Filter.eventually_of_mem (Ioo_mem_nhds hz_oo.1 hz_oo.2)
          fun x hx ↦ hz_min ⟨hx.1.le, hx.2.le⟩
      have hdz : deriv R z = 0 := hloc_min.deriv_eq_zero
      have hzeq := hR_crit z ⟨hz_oo.1, hz_oo.2.trans hx_star_in.2⟩ x_star hx_star_in hdz hderiv_star
      exact hz_oo.2.ne hzeq
    · have hsub0 : Icc 0 x₀ ⊆ Ico 0 ν :=
        fun x hx ↦ ⟨hx.1, hx.2.trans_lt (hx₀.2.trans hx_star_in.2)⟩
      obtain ⟨z, hz_oo, hdz⟩ := exists_deriv_eq_zero hx₀.1 (hR_cont.mono hsub0)
        (by rw [hR0, heq])
      have hzeq := hR_crit z ⟨hz_oo.1, hz_oo.2.trans (hx₀.2.trans hx_star_in.2)⟩
        x_star hx_star_in hdz hderiv_star
      linarith [hz_oo.2, hx₀.2]
  -- Step 3b: R is strictly decreasing on [x_star, ν)
  have hanti_right : StrictAntiOn R (Ico x_star ν) := by
    intro u hu v hv huv
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hu.1 with heq_u | hxu
    · rw [← heq_u] at hle huv
      have hv_eq : R v = R x_star := le_antisymm
        (hmax_all v ⟨(hx_star_in.1.trans huv).le, hv.2⟩) hle
      have hv_oo : v ∈ Ioo 0 ν := ⟨hx_star_in.1.trans huv, hv.2⟩
      have hloc_v : IsLocalMax R v :=
        Filter.eventually_of_mem (Ioo_mem_nhds hv_oo.1 hv_oo.2)
          fun x hx ↦ hv_eq ▸ hmax_all x ⟨hx.1.le, hx.2⟩
      exact huv.ne' (hR_crit v hv_oo x_star hx_star_in hloc_v.deriv_eq_zero hderiv_star)
    · have hsub_uv : Icc x_star v ⊆ Ico 0 ν :=
        fun x hx ↦ ⟨hx_star_in.1.le.trans hx.1, hx.2.trans_lt hv.2⟩
      obtain ⟨z, hz_mem, hz_min⟩ :=
        isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (hxu.trans huv).le) (hR_cont.mono hsub_uv)
      have hRz_le_u : R z ≤ R u := hz_min ⟨hxu.le, huv.le⟩
      have hzs : z ≠ x_star := by
        intro h
        rw [h] at hRz_le_u
        have hu_eq : R u = R x_star := le_antisymm (hmax_all u ⟨hx_star_in.1.le.trans hxu.le, hu.2⟩)
          hRz_le_u
        have hu_oo : u ∈ Ioo 0 ν := ⟨hx_star_in.1.trans hxu, hu.2⟩
        have hloc_u : IsLocalMax R u :=
          Filter.eventually_of_mem (Ioo_mem_nhds hu_oo.1 hu_oo.2)
            fun x hx ↦ hu_eq ▸ hmax_all x ⟨hx.1.le, hx.2⟩
        exact hxu.ne' (hR_crit u hu_oo x_star hx_star_in hloc_u.deriv_eq_zero hderiv_star)
      rcases eq_or_lt_of_le hz_mem.2 with heq_z | hzv
      · rw [heq_z] at hRz_le_u
        have huv_eq : R u = R v := le_antisymm hle hRz_le_u
        have hsub_u_v : Icc u v ⊆ Ico 0 ν :=
          fun x hx ↦ ⟨(hx_star_in.1.trans hxu).le.trans hx.1, hx.2.trans_lt hv.2⟩
        obtain ⟨w, hw_oo, hdw⟩ := exists_deriv_eq_zero huv (hR_cont.mono hsub_u_v) huv_eq
        have hweq := hR_crit w ⟨(hx_star_in.1.trans hxu).trans hw_oo.1, hw_oo.2.trans hv.2⟩
          x_star hx_star_in hdw hderiv_star
        linarith [hw_oo.1, hxu]
      · have hz_oo : z ∈ Ioo x_star v := ⟨lt_of_le_of_ne hz_mem.1 hzs.symm, hzv⟩
        have hloc_z : IsLocalMin R z :=
          Filter.eventually_of_mem (Ioo_mem_nhds hz_oo.1 hz_oo.2)
            fun x hx ↦ hz_min ⟨hx.1.le, hx.2.le⟩
        have hzeq := hR_crit z ⟨hx_star_in.1.trans hz_oo.1, hz_oo.2.trans hv.2⟩
          x_star hx_star_in hloc_z.deriv_eq_zero hderiv_star
        exact hz_oo.1.ne' hzeq
  -- Step 4: Unique crossing point c ∈ (x_star, b) via IVT
  have hRb_neg : R b < 0 := hR_neg_ge_b b ⟨le_rfl, hb_lt_ν⟩
  have hsub_sb : Icc x_star b ⊆ Ico 0 ν :=
    fun x hx ↦ ⟨hx_star_in.1.le.trans hx.1, hx.2.trans_lt hb_lt_ν⟩
  have h0_mem : (0 : ℝ) ∈ Icc (R b) (R x_star) := ⟨hRb_neg.le, hRx_star_pos.le⟩
  obtain ⟨c, hc_mem, hRc⟩ := intermediate_value_Icc' hx_star_Ioo.2.le (hR_cont.mono hsub_sb) h0_mem
  have hc_gt_star : x_star < c := lt_of_le_of_ne hc_mem.1 fun h ↦ by
    rw [h, hRc] at hRx_star_pos; exact lt_irrefl 0 hRx_star_pos
  have hc_lt_b : c < b := lt_of_le_of_ne hc_mem.2 fun h ↦ by
    rw [h] at hRc; linarith
  have hc_pos : 0 < c := hx_star_in.1.trans hc_gt_star
  have hc_lt_ν : c < ν := hc_lt_b.trans hb_lt_ν
  refine deriv_pMean_pos_of_single_crossing hμ hfm hf_nn hp1 hε hpε hloc hc_pos ?_ ?_
  · intro x hx
    have hRx_pos : 0 < R x := by
      rcases lt_trichotomy x x_star with hlt | rfl | hgt
      · exact hpos_left x ⟨hx.1, hlt⟩
      · exact hRx_star_pos
      · rw [← hRc]
        exact hanti_right ⟨hgt.le, hx.2.trans hc_lt_ν⟩ ⟨hc_gt_star.le, hc_lt_ν⟩ hx.2
    have hq_pos : 0 < f (ν - x) / f (ν + x) :=
      div_pos (hf_pos _ (sub_pos.mpr (hx.2.trans hc_lt_ν))) (hf_pos _ (by linarith [hx.1]))
    have hgt1 : 1 < f (ν - x) / f (ν + x) :=
      Real.exp_zero ▸ (Real.lt_log_iff_exp_lt hq_pos).mp hRx_pos
    exact (one_lt_div (hf_pos _ (by linarith [hx.1]))).mp hgt1
  · intro x hx
    rcases lt_or_ge x ν with hxν | hxν
    · have hRx_neg : R x < 0 := by
        rw [← hRc]
        exact hanti_right ⟨hc_gt_star.le, hc_lt_ν⟩ ⟨(hc_gt_star.trans hx).le, hxν⟩ hx
      have hq_pos : 0 < f (ν - x) / f (ν + x) :=
        div_pos (hf_pos _ (sub_pos.mpr hxν)) (hf_pos _ (by linarith [mem_Ioi.mp hx]))
      have hlt1 : f (ν - x) / f (ν + x) < 1 :=
        ((Real.log_lt_iff_lt_exp hq_pos).mp hRx_neg).trans_eq Real.exp_zero
      exact ((div_lt_one (hf_pos _ (by linarith [mem_Ioi.mp hx]))).mp hlt1).le
    · rw [hf_out (ν - x) (by linarith)]
      exact (hf_pos _ (by linarith [mem_Ioi.mp hx])).le

/-- Half-line threshold bootstrap for log-density-ratio single-critical-point families: if $f$ is
continuous and positive on $(0, \infty)$, vanishes on $(-\infty, 0]$, tends to $0$ at $0^+$, has
nonempty-interior domain $\mathcal{D}_\mu$, satisfies $\max(C, \nu_0) < \nu_1(\mu)$, and whenever
$\nu_p(\mu) > C$ the derivative `deriv R_p` vanishes at most once on $(0, \nu_p(\mu))$, then $\mu$
is truly positively skewed with mode $\nu_0$. -/
theorem isTrulyPositivelySkewed_of_atMostOne_critPt_logRatio
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ} {C ν₀ : ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfm : AEMeasurable f) (hf_out : ∀ x ≤ 0, f x = 0)
    (hf_pos : ∀ x > 0, 0 < f x) (hf_cont : ContinuousOn f (Ioi 0))
    (hf_zero : Tendsto f (𝓝[>] 0) (𝓝 0))
    (hdom_int : (interior (pMeanDomain μ)).Nonempty)
    (hC_med : C < pMean μ 1) (hν₀_med : ν₀ < pMean μ 1)
    (hcrit : ∀ p : ℝ, 1 < p → p ∈ pMeanDomain μ → C < pMean μ p →
      ∀ x₁ ∈ Ioo 0 (pMean μ p), ∀ x₂ ∈ Ioo 0 (pMean μ p),
        deriv (fun y ↦ Real.log (f (pMean μ p - y) / f (pMean μ p + y))) x₁ = 0 →
        deriv (fun y ↦ Real.log (f (pMean μ p - y) / f (pMean μ p + y))) x₂ = 0 → x₁ = x₂) :
    IsTrulyPositivelySkewed μ ν₀ := by
  obtain ⟨m, _, hm⟩ := hasUniqueMedian_of_withDensity_pos_Ioi hμ hfm hf_out hf_pos
  have hf_nn : 0 ≤ᵐ[volume] f := ae_of_all _ fun x ↦ by
    change 0 ≤ f x
    rcases le_or_gt x 0 with hx | hx
    · rw [hf_out x hx]
    · exact (hf_pos x hx).le
  have hsupp : μ (Ioi 0)ᶜ = 0 := by
    rw [hμ, withDensity_apply _ measurableSet_Ioi.compl,
      lintegral_eq_zero_iff' hfm.ennreal_ofReal.restrict]
    filter_upwards [ae_restrict_mem measurableSet_Ioi.compl] with x hx
    rw [mem_compl_iff, mem_Ioi, not_lt] at hx
    simp [hf_out x hx]
  have hmed_gt : max C ν₀ < pMean μ 1 := max_lt hC_med hν₀_med
  have hboot := strictMonoOn_pMeanDomain_of_gt_threshold hm (one_mem_pMeanDomain μ) hmed_gt
    fun p hp1 ⟨ε, hε, hpε⟩ hgt ↦ by
      have hp_dom : p ∈ pMeanDomain μ := mem_pMeanDomain_of_le hp1.le (by linarith) hpε
      have hν : 0 < pMean μ p := lt_pMean_of_Ioi hsupp hp_dom
      have hloc : HasLocalBoundedDensity μ (pMean μ p) :=
        hasLocalBoundedDensity_of_continuousAt hμ (hf_cont.continuousAt (Ioi_mem_nhds hν))
      have hsd := hasStrictDerivAt_pMean hp1 hε hpε hloc
      have hCp : C < pMean μ p := (le_max_left C ν₀).trans_lt hgt
      refine ⟨hsd.2.2.hasDerivAt.differentiableAt, ?_⟩
      exact deriv_pMean_pos_of_atMostOne_critPt_logRatio hμ hfm hf_out hf_pos hf_cont hp1 hε hpε
        (tendsto_logRatio_nhdsLT_atBot hν hf_pos hf_cont hf_zero) (hcrit p hp1 hp_dom hCp)
  exact isTrulyPositivelySkewed_iff.mpr
    ⟨isTrulyPositivelySkewedOnDomain_iff.mpr
      ⟨hdom_int, hboot.2.mono fun p hp ↦ ⟨hp, (mem_pMeanDomain_iff.mp hp).1⟩⟩,
      fun p hp ↦ (le_max_right C ν₀).trans_lt (hboot.1 p hp (mem_pMeanDomain_iff.mp hp).1)⟩

/-- Whole-line strictly concave log-density-ratio criterion: if $f$ is continuous and strictly
positive on $\mathbb{R}$, and at $p > 1$ (with $p + \varepsilon \in \mathcal{D}_\mu$) the log-ratio
$R(x) = \log(f(\nu_p - x) / f(\nu_p + x))$ is differentiable on $[0, \infty)$ with strictly
decreasing derivative (`deriv (deriv R) x < 0` on $(0, \infty)$) and `deriv R x₁ < 0` for some
$x_1 > 0$, then `0 < deriv R 0` and `0 < deriv (pMean μ) p`. -/
theorem deriv_pMean_pos_and_deriv_zero_pos_of_deriv2_neg_logRatio
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfm : AEMeasurable f) (hf_pos : ∀ x, 0 < f x) (hf_cont : Continuous f)
    {p ε : ℝ} (hp1 : 1 < p) (hε : 0 < ε) (hpε : p + ε ∈ pMeanDomain μ)
    (hR_diff : Differentiable ℝ (fun x ↦ Real.log (f (pMean μ p - x) / f (pMean μ p + x))))
    (hR_d1_diff : DifferentiableOn ℝ
      (deriv (fun x ↦ Real.log (f (pMean μ p - x) / f (pMean μ p + x)))) (Ioi 0))
    (hR_d2_neg : ∀ x > 0,
      deriv (deriv (fun y ↦ Real.log (f (pMean μ p - y) / f (pMean μ p + y)))) x < 0)
    (hR_neg_slope : ∃ x₁ > 0,
      deriv (fun y ↦ Real.log (f (pMean μ p - y) / f (pMean μ p + y))) x₁ < 0) :
    0 < deriv (fun y ↦ Real.log (f (pMean μ p - y) / f (pMean μ p + y))) 0 ∧
      0 < deriv (pMean μ) p := by
  set ν := pMean μ p
  set R : ℝ → ℝ := fun x ↦ Real.log (f (ν - x) / f (ν + x))
  have hp_dom : p ∈ pMeanDomain μ := mem_pMeanDomain_of_le hp1.le (by linarith) hpε
  have hf_nn : 0 ≤ᵐ[volume] f := ae_of_all _ fun x ↦ (hf_pos x).le
  have hloc : HasLocalBoundedDensity μ ν :=
    hasLocalBoundedDensity_of_continuousAt hμ hf_cont.continuousAt
  have hR0 : R 0 = 0 := by
    dsimp [R]; rw [sub_zero, add_zero, div_self (hf_pos ν).ne', Real.log_one]
  have hd1_anti_pos : StrictAntiOn (deriv R) (Ioi 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0) hR_d1_diff.continuousOn ?_
    intro x hx
    rw [interior_Ioi] at hx
    exact hR_d2_neg x hx
  have hd0_pos : 0 < deriv R 0 := by
    by_contra hd0_le
    push Not at hd0_le
    have hd1_neg_all : ∀ x > 0, deriv R x < 0 := by
      intro x hx
      by_contra hx_nn
      push Not at hx_nn
      have hpos_on : ∀ u ∈ Ioo 0 x, 0 < deriv R u := fun u hu ↦
        lt_of_le_of_lt hx_nn (hd1_anti_pos hu.1 hx hu.2)
      rcases lt_or_eq_of_le hd0_le with hd0_lt | hd0_eq
      · have htend := (hR_diff 0).hasDerivAt.tendsto_slope_zero_right
        have hev := (htend.eventually (Iio_mem_nhds hd0_lt)).and (Ioo_mem_nhdsGT hx)
        obtain ⟨t, ht_slope, ht_oo⟩ := hev.exists
        dsimp only [smul_eq_mul] at ht_slope
        rw [zero_add, hR0, sub_zero, inv_mul_lt_iff₀ ht_oo.1, mul_zero] at ht_slope
        obtain ⟨ξ, hξ, hξ_eq⟩ := exists_deriv_eq_slope R ht_oo.1
          hR_diff.continuous.continuousOn hR_diff.differentiableOn
        rw [hR0, sub_zero, sub_zero, eq_div_iff ht_oo.1.ne'] at hξ_eq
        have hpos_ξ := hpos_on ξ ⟨hξ.1, hξ.2.trans ht_oo.2⟩
        nlinarith [ht_oo.1]
      · have hx2 : 0 < x / 2 := half_pos hx
        have hmid_pos : 0 < deriv R (x / 2) := hpos_on (x / 2) ⟨hx2, half_lt_self hx⟩
        have htend := (hR_diff 0).hasDerivAt.tendsto_slope_zero_right
        rw [hd0_eq] at htend
        have hev := (htend.eventually (Iio_mem_nhds hmid_pos)).and (Ioo_mem_nhdsGT hx2)
        obtain ⟨t, ht_slope, ht_oo⟩ := hev.exists
        dsimp only [smul_eq_mul] at ht_slope
        rw [zero_add, hR0, sub_zero, inv_mul_eq_div] at ht_slope
        obtain ⟨ξ, hξ, hξ_eq⟩ := exists_deriv_eq_slope R ht_oo.1
          hR_diff.continuous.continuousOn hR_diff.differentiableOn
        rw [hR0, sub_zero, sub_zero] at hξ_eq
        have hgt : deriv R (x / 2) < deriv R ξ :=
          hd1_anti_pos hξ.1 hx2 (hξ.2.trans ht_oo.2)
        linarith
    have hR_neg_all : ∀ y > 0, R y < 0 := fun y hy ↦ by
      obtain ⟨ξ, hξ, hξ_eq⟩ := exists_deriv_eq_slope R hy
        hR_diff.continuous.continuousOn hR_diff.differentiableOn
      rw [hR0, sub_zero, sub_zero, eq_div_iff hy.ne'] at hξ_eq
      nlinarith [hd1_neg_all ξ hξ.1]
    obtain ⟨_, hHp_eq, _, _, hR_int, hL_int⟩ :=
      tailMeasures_isProbabilityMeasure hμ hfm hf_nn hp1 hp_dom
    have hlt_pt : ∀ y ∈ Ioi (0 : ℝ), y ^ (p - 1) * f (ν - y) < y ^ (p - 1) * f (ν + y) := by
      intro y hy
      refine mul_lt_mul_of_pos_left ?_ (Real.rpow_pos_of_pos hy _)
      have hlog := hR_neg_all y hy
      have hq_pos : 0 < f (ν - y) / f (ν + y) := div_pos (hf_pos _) (hf_pos _)
      have hq_lt : f (ν - y) / f (ν + y) < 1 :=
        ((Real.log_lt_iff_lt_exp hq_pos).mp hlog).trans_eq Real.exp_zero
      exact (div_lt_one (hf_pos _)).mp hq_lt
    have hdiff_int : IntegrableOn
        (fun y : ℝ ↦ y ^ (p - 1) * f (ν + y) - y ^ (p - 1) * f (ν - y)) (Ioi 0) volume :=
      hR_int.sub hL_int
    have hint_zero : ∫ y in Ioi (0 : ℝ),
        (y ^ (p - 1) * f (ν + y) - y ^ (p - 1) * f (ν - y)) = 0 := by
      rw [integral_sub hR_int hL_int, ← pMeanNormConst_def, hHp_eq, sub_self]
    have hsub_12 : Ioo (1 : ℝ) 2 ⊆ Ioi 0 := fun y hy ↦ zero_lt_one.trans hy.1
    have hpos_12 : 0 < ∫ y in Ioo (1 : ℝ) 2,
        (y ^ (p - 1) * f (ν + y) - y ^ (p - 1) * f (ν - y)) := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae ?_ (hdiff_int.mono_set hsub_12)]
      · have hsupp_eq : Function.support
            (fun y : ℝ ↦ y ^ (p - 1) * f (ν + y) - y ^ (p - 1) * f (ν - y)) ∩ Ioo 1 2 =
            Ioo 1 2 := by
          ext y
          simp only [mem_inter_iff, Function.mem_support, and_iff_right_iff_imp]
          intro hy
          exact (sub_pos.mpr (hlt_pt y (hsub_12 hy))).ne'
        rw [hsupp_eq, Real.volume_Ioo]
        exact ENNReal.ofReal_pos.mpr (by norm_num)
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
        exact (sub_pos.mpr (hlt_pt y (hsub_12 hy))).le
    have hle_tot : ∫ y in Ioo (1 : ℝ) 2,
        (y ^ (p - 1) * f (ν + y) - y ^ (p - 1) * f (ν - y)) ≤
        ∫ y in Ioi (0 : ℝ), (y ^ (p - 1) * f (ν + y) - y ^ (p - 1) * f (ν - y)) := by
      refine setIntegral_mono_set hdiff_int ?_ hsub_12.eventuallySubset
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      exact (sub_pos.mpr (hlt_pt y hy)).le
    linarith
  refine ⟨hd0_pos, ?_⟩
  obtain ⟨x₁, hx₁_pos, hx₁_neg⟩ := hR_neg_slope
  have htend0 := (hR_diff 0).hasDerivAt.tendsto_slope_zero_right
  have hev0 := (htend0.eventually (Ioi_mem_nhds hd0_pos)).and (Ioo_mem_nhdsGT hx₁_pos)
  obtain ⟨x₀, hx₀_slope, hx₀_oo⟩ := hev0.exists
  dsimp only [smul_eq_mul] at hx₀_slope
  rw [zero_add, hR0, sub_zero, lt_inv_mul_iff₀ hx₀_oo.1, mul_zero] at hx₀_slope
  set m_neg : ℝ := -deriv R x₁
  have hm_pos : 0 < m_neg := neg_pos.mpr hx₁_neg
  set X₂ : ℝ := x₁ + (|R x₁| + 1) / m_neg
  have hX₂_gt_x₁ : x₁ < X₂ := lt_add_of_pos_right x₁ (by positivity)
  have hX₂_gt_x₀ : x₀ < X₂ := hx₀_oo.2.trans hX₂_gt_x₁
  have hRX₂_neg : R X₂ < 0 := by
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_deriv_eq_slope R hX₂_gt_x₁
      hR_diff.continuous.continuousOn hR_diff.differentiableOn
    have hdξ : deriv R ξ < deriv R x₁ := hd1_anti_pos hx₁_pos (hx₁_pos.trans hξ.1) hξ.1
    rw [eq_div_iff (sub_pos.mpr hX₂_gt_x₁).ne'] at hξ_eq
    have hprod : deriv R ξ * (X₂ - x₁) < deriv R x₁ * (X₂ - x₁) :=
      mul_lt_mul_of_pos_right hdξ (sub_pos.mpr hX₂_gt_x₁)
    have hstep : X₂ - x₁ = (|R x₁| + 1) / m_neg := by dsimp [X₂]; ring
    have hval : deriv R x₁ * (X₂ - x₁) = -(|R x₁| + 1) := by
      rw [hstep, show deriv R x₁ = -m_neg by dsimp [m_neg]; ring]
      field_simp [hm_pos.ne']
    have habs : R x₁ ≤ |R x₁| := le_abs_self _
    linarith
  obtain ⟨x_star, hx_star_mem, hx_star_max⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (hx₀_oo.1.le.trans hX₂_gt_x₀.le))
      hR_diff.continuous.continuousOn
  have hRx_star_pos : 0 < R x_star := hx₀_slope.trans_le (hx_star_max ⟨hx₀_oo.1.le, hX₂_gt_x₀.le⟩)
  have hx_star_ne0 : x_star ≠ 0 := fun h ↦ by
    rw [h, hR0] at hRx_star_pos; exact lt_irrefl 0 hRx_star_pos
  have hx_star_neX₂ : x_star ≠ X₂ := fun h ↦ by rw [h] at hRx_star_pos; linarith
  have hx_star_oo : x_star ∈ Ioo 0 X₂ :=
    ⟨lt_of_le_of_ne hx_star_mem.1 hx_star_ne0.symm, lt_of_le_of_ne hx_star_mem.2 hx_star_neX₂⟩
  have hloc_star : IsLocalMax R x_star :=
    Filter.eventually_of_mem (Ioo_mem_nhds hx_star_oo.1 hx_star_oo.2)
      fun x hx ↦ hx_star_max ⟨hx.1.le, hx.2.le⟩
  have hd_star : deriv R x_star = 0 := hloc_star.deriv_eq_zero
  have hd_pos_left : ∀ x ∈ Ioo 0 x_star, 0 < deriv R x := fun x hx ↦ by
    rw [← hd_star]; exact hd1_anti_pos hx.1 hx_star_oo.1 hx.2
  have hd_neg_right : ∀ x > x_star, deriv R x < 0 := fun x hx ↦ by
    rw [← hd_star]; exact hd1_anti_pos hx_star_oo.1 (hx_star_oo.1.trans hx) hx
  have hmono_left : StrictMonoOn R (Icc 0 x_star) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 x_star) hR_diff.continuous.continuousOn ?_
    intro x hx; rw [interior_Icc] at hx; exact hd_pos_left x hx
  have hanti_right : StrictAntiOn R (Ici x_star) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici x_star) hR_diff.continuous.continuousOn ?_
    intro x hx; rw [interior_Ici] at hx; exact hd_neg_right x hx
  obtain ⟨c, hc_mem, hRc⟩ := intermediate_value_Icc' hx_star_oo.2.le
    hR_diff.continuous.continuousOn ⟨hRX₂_neg.le, hRx_star_pos.le⟩
  have hc_gt_star : x_star < c := lt_of_le_of_ne hc_mem.1 fun h ↦ by
    rw [h, hRc] at hRx_star_pos; exact lt_irrefl 0 hRx_star_pos
  have hc_pos : 0 < c := hx_star_oo.1.trans hc_gt_star
  refine deriv_pMean_pos_of_single_crossing hμ hfm hf_nn hp1 hε hpε hloc hc_pos ?_ ?_
  · intro x hx
    have hRx_pos : 0 < R x := by
      rcases le_or_gt x x_star with hxs | hsx
      · rw [← hR0]
        exact hmono_left ⟨le_rfl, hx_star_oo.1.le⟩ ⟨hx.1.le, hxs⟩ hx.1
      · rw [← hRc]
        exact hanti_right hsx.le hc_gt_star.le hx.2
    have hq_pos : 0 < f (ν - x) / f (ν + x) := div_pos (hf_pos _) (hf_pos _)
    have hgt1 : 1 < f (ν - x) / f (ν + x) :=
      Real.exp_zero ▸ (Real.lt_log_iff_exp_lt hq_pos).mp hRx_pos
    exact (one_lt_div (hf_pos _)).mp hgt1
  · intro x hx
    have hRx_neg : R x < 0 := by
      rw [← hRc]
      exact hanti_right hc_gt_star.le (hc_gt_star.trans hx).le hx
    have hq_pos : 0 < f (ν - x) / f (ν + x) := div_pos (hf_pos _) (hf_pos _)
    have hlt1 : f (ν - x) / f (ν + x) < 1 :=
      ((Real.log_lt_iff_lt_exp hq_pos).mp hRx_neg).trans_eq Real.exp_zero
    exact ((div_lt_one (hf_pos _)).mp hlt1).le

end Papers.arxiv_2209_11139

end

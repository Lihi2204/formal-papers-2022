module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Lifshits, Arman Tadevosian, "On the
   maximum of a special random assignment process", arXiv:2205.01199,
   https://arxiv.org/abs/2205.01199. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Papers.arxiv_2205_01199.Defs

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Asymptotic Inversion and Slow Variation Helpers

This module provides reusable asymptotic inversion lemmas connecting the behavior of the Laplace
transform $\Lambda(\rho)$ as $\rho \to \infty$ with the small-$p$ asymptotics and slow variation
at zero of the tail quantile function $g(p) = \inf\{r \ge 0 : \Lambda(e^r - 1) \le p\}$ used
across Section 3 of Lifshits and Tadevosian (`arXiv:2205.01199`).

## Main declarations

- `Papers.arxiv_2205_01199.isSlowlyVaryingAtZero_log_abs_log`: slow variation at $0^+$ of
  $p \mapsto \log |\log p|$.
- `Papers.arxiv_2205_01199.isSlowlyVaryingAtZero_abs_log_div`: slow variation at $0^+$ of
  $p \mapsto |\log p| / c$ for $c > 0$.
- `Papers.arxiv_2205_01199.isSlowlyVaryingAtZero_of_isEquivalent`: invariance of slow variation
  at $0^+$ under asymptotic equivalence as $p \to 0^+$.
- `Papers.arxiv_2205_01199.tailQuantile_isEquivalent_stretchedExp`: deduces
  $g(p) \sim \eta^{-1} \log |\log p|$ as $p \to 0^+$ when
  $\Lambda(\rho) \sim C \rho^\beta \exp(-\kappa \rho^\eta)$ as $\rho \to \infty$.
- `Papers.arxiv_2205_01199.tailQuantile_isEquivalent_rpow`: deduces
  $g(p) \sim |\log p| / c$ as $p \to 0^+$ when $\Lambda(\rho) \sim b \rho^{-c}$ as
  $\rho \to \infty$.

## Source correspondence

- `main.tex` lines 206, 236–249, 281–290, and 314–322
  (asymptotic inversion of `p = \Lambda(e^r - 1)` as `p \to 0` and slow variation of `g`).
-/

public section

namespace Papers.arxiv_2205_01199

open Asymptotics Filter MeasureTheory Set Topology

/-- Slow variation at $0^+$ of $p \mapsto \log |\log p|$. -/
theorem isSlowlyVaryingAtZero_log_abs_log :
    IsSlowlyVaryingAtZero (fun p : ℝ ↦ Real.log |Real.log p|) := by
  rw [isSlowlyVaryingAtZero_iff_isSlowlyVarying_inv]
  have heq : (fun x : ℝ ↦ Real.log |Real.log x⁻¹|) =ᶠ[atTop]
      (fun x : ℝ ↦ Real.log (Real.log x)) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    rw [Real.log_inv, abs_neg, abs_of_pos (Real.log_pos hx)]
  refine IsSlowlyVarying.congr ?_ heq.symm
  rw [isSlowlyVarying_iff]
  refine ⟨?_, fun c hc ↦ ?_⟩
  · filter_upwards [eventually_gt_atTop (Real.exp 1)] with x hx
    have hx1 : 1 < Real.log x := by
      have h1 := Real.log_lt_log (Real.exp_pos 1) hx
      simpa using h1
    exact Real.log_pos hx1
  · have hlog_top : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
    have hloglog_top : Tendsto (fun x : ℝ ↦ Real.log (Real.log x)) atTop atTop :=
      hlog_top.comp hlog_top
    have hratio : Tendsto (fun x : ℝ ↦ Real.log c / Real.log x + 1) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds.div_atTop hlog_top).add tendsto_const_nhds
    have hlog_ratio :
        Tendsto (fun x : ℝ ↦ Real.log (Real.log c / Real.log x + 1)) atTop (𝓝 0) := by
      have h1 : Tendsto (Real.log ∘ fun x : ℝ ↦ Real.log c / Real.log x + 1) atTop (𝓝 0) := by
        simpa using (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
      exact h1
    have hquot :
        Tendsto (fun x : ℝ ↦ Real.log (Real.log c / Real.log x + 1) / Real.log (Real.log x))
          atTop (𝓝 0) :=
      hlog_ratio.div_atTop hloglog_top
    have hsum :
        Tendsto (fun x : ℝ ↦ 1 + Real.log (Real.log c / Real.log x + 1) / Real.log (Real.log x))
          atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hquot
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop (Real.exp 1),
      eventually_gt_atTop (Real.exp (-Real.log c))] with x hx1 hx2
    have hx_pos : 0 < x := (Real.exp_pos 1).trans hx1
    have hlogx_gt1 : 1 < Real.log x := by
      have h1 := Real.log_lt_log (Real.exp_pos 1) hx1
      simpa using h1
    have hlogx_pos : 0 < Real.log x := zero_lt_one.trans hlogx_gt1
    have hloglogx_pos : 0 < Real.log (Real.log x) := Real.log_pos hlogx_gt1
    have hneg_lt : -Real.log c < Real.log x := by
      have h2 := Real.log_lt_log (Real.exp_pos _) hx2
      simpa using h2
    have hsum_pos : 0 < Real.log c + Real.log x := by linarith
    have h1_pos : 0 < Real.log c / Real.log x + 1 := by
      have : Real.log c / Real.log x + 1 = (Real.log c + Real.log x) / Real.log x := by
        field_simp [hlogx_pos.ne']
      rw [this]
      exact div_pos hsum_pos hlogx_pos
    have hprod_eq : Real.log (c * x) = Real.log x * (Real.log c / Real.log x + 1) := by
      rw [Real.log_mul hc.ne' hx_pos.ne']
      field_simp [hlogx_pos.ne']
    rw [hprod_eq, Real.log_mul hlogx_pos.ne' h1_pos.ne', add_div,
      div_self hloglogx_pos.ne']

/-- Slow variation at $0^+$ of $p \mapsto |\log p| / c$ for any $c > 0$. -/
theorem isSlowlyVaryingAtZero_abs_log_div {c : ℝ} (hc : 0 < c) :
    IsSlowlyVaryingAtZero (fun p : ℝ ↦ |Real.log p| / c) := by
  rw [isSlowlyVaryingAtZero_iff_isSlowlyVarying_inv]
  have heq : (fun x : ℝ ↦ |Real.log x⁻¹| / c) =ᶠ[atTop] (fun x : ℝ ↦ c⁻¹ * Real.log x) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    rw [Real.log_inv, abs_neg, abs_of_pos (Real.log_pos hx), div_eq_mul_inv, mul_comm]
  exact (isSlowlyVarying_log.const_mul (inv_pos.mpr hc)).congr heq.symm

/-- Slow variation at $0^+$ is preserved under asymptotic equivalence as $p \to 0^+$. -/
theorem isSlowlyVaryingAtZero_of_isEquivalent {g ℓ : ℝ → ℝ} (hℓ : IsSlowlyVaryingAtZero ℓ)
    (hg : g ~[𝓝[>] (0 : ℝ)] ℓ) : IsSlowlyVaryingAtZero g := by
  rw [isSlowlyVaryingAtZero_iff_isSlowlyVarying_inv] at hℓ ⊢
  exact hℓ.of_isEquivalent (hg.comp_tendsto tendsto_inv_atTop_nhdsGT_zero)

lemma laplaceInv_pos_of_nonneg (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : 0 < μ (Set.Ioi 0)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    0 < laplaceInv μ ρ := by
  rw [laplaceInv_def, integral_pos_iff_support_of_nonneg_ae]
  · have hsupp : Function.support (fun y : ℝ ↦ Real.exp (-ρ * y⁻¹)) ∩ Set.Ioi 0 = Set.Ioi 0 := by
      ext y
      simp only [mem_inter_iff, Function.mem_support, ne_eq, mem_Ioi, and_iff_right_iff_imp]
      intro _
      exact (Real.exp_pos _).ne'
    rw [Measure.restrict_apply' measurableSet_Ioi, hsupp]
    exact hμ
  · exact ae_of_all _ fun y ↦ (Real.exp_pos _).le
  · exact integrableOn_exp_neg_mul_inv μ hρ

lemma tendsto_tailQuantile_nhdsGT_zero (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : 0 < μ (Set.Ioi 0)) :
    Tendsto (tailQuantile μ) (𝓝[>] (0 : ℝ)) atTop := by
  rw [tendsto_atTop]
  intro R
  let R' : ℝ := max R 1
  have hR'_pos : 0 < R' := zero_lt_one.trans_le (le_max_right R 1)
  have hexp_nonneg : 0 ≤ Real.exp R' - 1 := sub_nonneg.mpr (Real.one_le_exp hR'_pos.le)
  have hL_pos : 0 < laplaceInv μ (Real.exp R' - 1) := laplaceInv_pos_of_nonneg μ hμ hexp_nonneg
  have hμ_real_pos : 0 < μ.real (Set.Ioi 0) :=
    ENNReal.toReal_pos hμ.ne' (measure_ne_top μ _)
  let δ : ℝ := min (μ.real (Set.Ioi 0)) (laplaceInv μ (Real.exp R' - 1))
  have hδ_pos : 0 < δ := lt_min hμ_real_pos hL_pos
  filter_upwards [Ioo_mem_nhdsGT hδ_pos] with p hp
  have hp_lt_μ : p < μ.real (Set.Ioi 0) := hp.2.trans_le (min_le_left _ _)
  have hp_lt_L : p < laplaceInv μ (Real.exp R' - 1) := hp.2.trans_le (min_le_right _ _)
  obtain ⟨hq_pos, hq_eq⟩ := laplaceInv_tailQuantile_eq μ hμ hp.1 hp_lt_μ
  have hR_le_q : R' ≤ tailQuantile μ p := by
    by_contra hlt
    push Not at hlt
    have hexp_lt : Real.exp (tailQuantile μ p) - 1 < Real.exp R' - 1 := by
      linarith [Real.exp_lt_exp.mpr hlt]
    have hgt := laplaceInv_strictAntiOn_Ici μ hμ
      (sub_nonneg.mpr (Real.one_le_exp hq_pos.le)) hexp_nonneg hexp_lt
    linarith
  exact (le_max_left R 1).trans hR_le_q

lemma abs_log_isEquivalent_neg_log_laplaceInv_tailQuantile (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : 0 < μ (Set.Ioi 0)) {h : ℝ → ℝ}
    (hh : (fun r : ℝ ↦ -Real.log (laplaceInv μ (Real.exp r - 1))) ~[atTop] h) :
    (fun p : ℝ ↦ |Real.log p|) ~[𝓝[>] (0 : ℝ)] (fun p : ℝ ↦ h (tailQuantile μ p)) := by
  have hcomp : (fun p : ℝ ↦ -Real.log (laplaceInv μ (Real.exp (tailQuantile μ p) - 1))) ~[𝓝[>] 0]
      (fun p : ℝ ↦ h (tailQuantile μ p)) :=
    hh.comp_tendsto (tendsto_tailQuantile_nhdsGT_zero μ hμ)
  have hμ_real_pos : 0 < μ.real (Set.Ioi 0) :=
    ENNReal.toReal_pos hμ.ne' (measure_ne_top μ _)
  refine hcomp.congr' ?_ EventuallyEq.rfl
  filter_upwards [Ioo_mem_nhdsGT (lt_min one_pos hμ_real_pos)] with p hp
  have hp1 : p < 1 := hp.2.trans_le (min_le_left _ _)
  have hp_lt_μ : p < μ.real (Set.Ioi 0) := hp.2.trans_le (min_le_right _ _)
  obtain ⟨_, hq_eq⟩ := laplaceInv_tailQuantile_eq μ hμ hp.1 hp_lt_μ
  dsimp only [Pi.sub_apply]
  rw [hq_eq, abs_of_neg (Real.log_neg hp.1 hp1)]

/-- Stretched-exponential asymptotic inversion (`main.tex` lines 206, 236–249, 314–322):
if $\Lambda(\rho) \sim C \rho^\beta \exp(-\kappa \rho^\eta)$ as $\rho \to \infty$ with
$C, \kappa, \eta > 0$, then $g(p) \sim \eta^{-1} \log |\log p|$ as $p \to 0^+$. -/
theorem tailQuantile_isEquivalent_stretchedExp (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : 0 < μ (Set.Ioi 0)) {C β κ η : ℝ} (hC : 0 < C) (hκ : 0 < κ) (hη : 0 < η)
    (hL : laplaceInv μ ~[atTop] fun ρ : ℝ ↦ C * ρ ^ β * Real.exp (-κ * ρ ^ η)) :
    tailQuantile μ ~[𝓝[>] (0 : ℝ)] fun p : ℝ ↦ (1 / η) * Real.log |Real.log p| := by
  have hneg_log : (fun r : ℝ ↦ -Real.log (laplaceInv μ (Real.exp r - 1))) ~[atTop]
      (fun r : ℝ ↦ κ * Real.exp (η * r)) := by
    have hsub_top : Tendsto (fun r : ℝ ↦ Real.exp r - 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-1) Real.tendsto_exp_atTop
    have hL_comp : (fun r : ℝ ↦ laplaceInv μ (Real.exp r - 1)) ~[atTop]
        (fun r : ℝ ↦ C * (Real.exp r - 1) ^ β * Real.exp (-κ * (Real.exp r - 1) ^ η)) :=
      hL.comp_tendsto hsub_top
    have hL_div : Tendsto (fun r : ℝ ↦ laplaceInv μ (Real.exp r - 1) /
        (C * (Real.exp r - 1) ^ β * Real.exp (-κ * (Real.exp r - 1) ^ η))) atTop (𝓝 1) := by
      refine (isEquivalent_iff_tendsto_one ?_).mp hL_comp
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      have hsub_pos : 0 < Real.exp r - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hr)
      exact (mul_pos (mul_pos hC (Real.rpow_pos_of_pos hsub_pos β)) (Real.exp_pos _)).ne'
    refine (isEquivalent_iff_tendsto_one ?_).mpr ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r _
      exact (mul_pos hκ (Real.exp_pos _)).ne'
    · have h1 : Tendsto (fun r : ℝ ↦ Real.log (laplaceInv μ (Real.exp r - 1) /
          (C * (Real.exp r - 1) ^ β * Real.exp (-κ * (Real.exp r - 1) ^ η)))) atTop (𝓝 0) := by
        have h1' : Tendsto (Real.log ∘ fun r : ℝ ↦ laplaceInv μ (Real.exp r - 1) /
            (C * (Real.exp r - 1) ^ β * Real.exp (-κ * (Real.exp r - 1) ^ η))) atTop (𝓝 0) := by
          simpa using (Real.continuousAt_log one_ne_zero).tendsto.comp hL_div
        exact h1'
      have h_pow_ratio : Tendsto (fun r : ℝ ↦ ((Real.exp r - 1) / Real.exp r) ^ η)
          atTop (𝓝 1) := by
        have hr1 : Tendsto (fun r : ℝ ↦ (Real.exp r - 1) / Real.exp r) atTop (𝓝 1) := by
          have : Tendsto (fun r : ℝ ↦ 1 - (Real.exp r)⁻¹) atTop (𝓝 1) := by
            simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp Real.tendsto_exp_atTop)
          refine this.congr' ?_
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with r _
          field_simp [(Real.exp_pos r).ne']
        simpa using (hr1.rpow_const (p := η) (Or.inl one_ne_zero))
      have h_log_term : Tendsto (fun r : ℝ ↦
          (-Real.log C - β * Real.log (Real.exp r - 1)) / (κ * Real.exp (η * r)))
          atTop (𝓝 0) := by
        have h_r_exp : Tendsto (fun r : ℝ ↦ r / Real.exp (η * r)) atTop (𝓝 0) := by
          have h_base : Tendsto (fun u : ℝ ↦ u / Real.exp u) atTop (𝓝 0) := by
            refine ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
              Real.tendsto_exp_atTop).congr fun u ↦ ?_
            simp
          have h_ηr : Tendsto (fun r : ℝ ↦ η * r) atTop atTop :=
            tendsto_id.const_mul_atTop hη
          have h_scale : Tendsto (fun r : ℝ ↦ (1 / η) * ((η * r) / Real.exp (η * r)))
              atTop (𝓝 0) := by
            simpa using (h_base.comp h_ηr).const_mul (1 / η)
          refine h_scale.congr fun r ↦ ?_
          field_simp [hη.ne']
        have h_const : Tendsto (fun r : ℝ ↦ -Real.log C / (κ * Real.exp (η * r))) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            ((Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hη)).const_mul_atTop hκ)
        have h_lin : Tendsto (fun r : ℝ ↦ (-β * Real.log (Real.exp r - 1)) /
            (κ * Real.exp (η * r))) atTop (𝓝 0) := by
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
            (g := fun r : ℝ ↦ -(|β| / κ * (r / Real.exp (η * r))))
            (h := fun r : ℝ ↦ |β| / κ * (r / Real.exp (η * r)))
            (by simpa using (h_r_exp.const_mul (|β| / κ)).neg)
            (by simpa using h_r_exp.const_mul (|β| / κ)) ?_ ?_
          · filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr
            have hsub_pos : 0 < Real.exp r - 1 := by
              linarith [Real.one_lt_exp_iff.mpr (zero_lt_one.trans hr)]
            have hlog_le : Real.log (Real.exp r - 1) ≤ r := by
              rw [Real.log_le_iff_le_exp hsub_pos]; linarith
            have hlog_nonneg : 0 ≤ Real.log (Real.exp r - 1) := by
              refine Real.log_nonneg ?_
              have : Real.exp 1 ≤ Real.exp r := Real.exp_le_exp.mpr hr.le
              have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
              linarith
            have hden_pos : 0 < κ * Real.exp (η * r) := mul_pos hκ (Real.exp_pos _)
            have hnum : -(|β| * r) ≤ -β * Real.log (Real.exp r - 1) := by
              have h1 : -|β| ≤ -β := neg_le_neg (le_abs_self β)
              nlinarith [abs_nonneg β]
            calc -(|β| / κ * (r / Real.exp (η * r)))
                = -(|β| * r) / (κ * Real.exp (η * r)) := by ring
              _ ≤ -β * Real.log (Real.exp r - 1) / (κ * Real.exp (η * r)) :=
                  div_le_div_of_nonneg_right hnum hden_pos.le
          · filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr
            have hsub_pos : 0 < Real.exp r - 1 := by
              linarith [Real.one_lt_exp_iff.mpr (zero_lt_one.trans hr)]
            have hlog_le : Real.log (Real.exp r - 1) ≤ r := by
              rw [Real.log_le_iff_le_exp hsub_pos]; linarith
            have hlog_nonneg : 0 ≤ Real.log (Real.exp r - 1) := by
              refine Real.log_nonneg ?_
              have : Real.exp 1 ≤ Real.exp r := Real.exp_le_exp.mpr hr.le
              have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
              linarith
            have hden_pos : 0 < κ * Real.exp (η * r) := mul_pos hκ (Real.exp_pos _)
            have hnum : -β * Real.log (Real.exp r - 1) ≤ |β| * r := by
              have h1 : -β ≤ |β| := neg_le_abs β
              nlinarith [abs_nonneg β]
            calc -β * Real.log (Real.exp r - 1) / (κ * Real.exp (η * r))
                ≤ |β| * r / (κ * Real.exp (η * r)) :=
                  div_le_div_of_nonneg_right hnum hden_pos.le
              _ = |β| / κ * (r / Real.exp (η * r)) := by ring
        have h_sum_lim : Tendsto (fun r : ℝ ↦
            -Real.log C / (κ * Real.exp (η * r)) +
              (-β * Real.log (Real.exp r - 1)) / (κ * Real.exp (η * r))) atTop (𝓝 0) := by
          simpa using h_const.add h_lin
        refine h_sum_lim.congr fun r ↦ ?_
        ring
      have h_err : Tendsto (fun r : ℝ ↦
          (-Real.log (laplaceInv μ (Real.exp r - 1) /
            (C * (Real.exp r - 1) ^ β * Real.exp (-κ * (Real.exp r - 1) ^ η)))) /
          (κ * Real.exp (η * r))) atTop (𝓝 0) :=
        h1.neg.div_atTop
          ((Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hη)).const_mul_atTop hκ)
      have h_tot := (h_err.add h_log_term).add h_pow_ratio
      rw [zero_add, zero_add] at h_tot
      refine h_tot.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      have hsub_pos : 0 < Real.exp r - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hr)
      have hL_pos : 0 < laplaceInv μ (Real.exp r - 1) :=
        laplaceInv_pos_of_nonneg μ hμ hsub_pos.le
      have hden_pos : 0 < C * (Real.exp r - 1) ^ β * Real.exp (-κ * (Real.exp r - 1) ^ η) :=
        mul_pos (mul_pos hC (Real.rpow_pos_of_pos hsub_pos β)) (Real.exp_pos _)
      have h_log_div : Real.log (laplaceInv μ (Real.exp r - 1) /
          (C * (Real.exp r - 1) ^ β * Real.exp (-κ * (Real.exp r - 1) ^ η))) =
          Real.log (laplaceInv μ (Real.exp r - 1)) -
            (Real.log C + β * Real.log (Real.exp r - 1) - κ * (Real.exp r - 1) ^ η) := by
        rw [Real.log_div hL_pos.ne' hden_pos.ne',
          Real.log_mul (mul_pos hC (Real.rpow_pos_of_pos hsub_pos β)).ne' (Real.exp_pos _).ne',
          Real.log_mul hC.ne' (Real.rpow_pos_of_pos hsub_pos β).ne',
          Real.log_rpow hsub_pos, Real.log_exp]
        ring
      have h_pow_eq : ((Real.exp r - 1) / Real.exp r) ^ η =
          (κ * (Real.exp r - 1) ^ η) / (κ * Real.exp (η * r)) := by
        rw [Real.div_rpow hsub_pos.le (Real.exp_pos r).le, ← Real.exp_mul, mul_comm r η]
        field_simp [hκ.ne', (Real.exp_pos (η * r)).ne']
      dsimp only [Pi.div_apply]
      rw [h_log_div, h_pow_eq]
      have hκexp_ne : κ * Real.exp (η * r) ≠ 0 := (mul_pos hκ (Real.exp_pos _)).ne'
      field_simp [hκexp_ne]
      ring_nf
  have h_abs := abs_log_isEquivalent_neg_log_laplaceInv_tailQuantile μ hμ hneg_log
  have h_abs_div : Tendsto (fun p : ℝ ↦ |Real.log p| / (κ * Real.exp (η * tailQuantile μ p)))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    refine (isEquivalent_iff_tendsto_one ?_).mp h_abs
    filter_upwards [self_mem_nhdsWithin] with p _
    exact (mul_pos hκ (Real.exp_pos _)).ne'
  refine (isEquivalent_iff_tendsto_one ?_).mpr ?_
  · filter_upwards [Ioo_mem_nhdsGT (Real.exp_pos (-1))] with p hp
    have hp1 : p < 1 := hp.2.trans (Real.exp_lt_one_iff.mpr (by norm_num))
    have hlog_gt1 : 1 < |Real.log p| := by
      rw [abs_of_neg (Real.log_neg hp.1 hp1)]
      have hlt := Real.log_lt_log hp.1 hp.2
      simp only [Real.log_exp] at hlt
      linarith
    exact (mul_pos (one_div_pos.mpr hη) (Real.log_pos hlog_gt1)).ne'
  · have h_exp_ratio : Tendsto (fun p : ℝ ↦ Real.exp (η * tailQuantile μ p) /
        (|Real.log p| / κ)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have h1 : Tendsto (fun p : ℝ ↦ (|Real.log p| / (κ * Real.exp (η * tailQuantile μ p)))⁻¹)
          (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        simpa using h_abs_div.inv₀ one_ne_zero
      refine h1.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT one_pos] with p hp
      have hlog_ne : |Real.log p| ≠ 0 :=
        abs_ne_zero.mpr (Real.log_ne_zero_of_pos_of_ne_one hp.1 hp.2.ne)
      field_simp [hκ.ne', hlog_ne, (Real.exp_pos _).ne']
    have h_log_exp : Tendsto (fun p : ℝ ↦
        η * tailQuantile μ p - Real.log (|Real.log p| / κ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h1 : Tendsto (Real.log ∘ fun p : ℝ ↦
          Real.exp (η * tailQuantile μ p) / (|Real.log p| / κ))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using (Real.continuousAt_log one_ne_zero).tendsto.comp h_exp_ratio
      refine h1.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT one_pos] with p hp
      have hlog_pos : 0 < |Real.log p| :=
        abs_pos.mpr (Real.log_ne_zero_of_pos_of_ne_one hp.1 hp.2.ne)
      dsimp only [Function.comp_apply]
      rw [Real.log_div (Real.exp_pos _).ne' (div_pos hlog_pos hκ).ne', Real.log_exp]
    have h_log_abs_top : Tendsto (fun p : ℝ ↦ Real.log |Real.log p|) (𝓝[>] (0 : ℝ)) atTop := by
      have h_abs_top : Tendsto (fun p : ℝ ↦ |Real.log p|) (𝓝[>] (0 : ℝ)) atTop := by
        refine (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).congr' ?_
        filter_upwards [Ioo_mem_nhdsGT one_pos] with p hp
        exact (abs_of_neg (Real.log_neg hp.1 hp.2)).symm
      exact Real.tendsto_log_atTop.comp h_abs_top
    have h_quot1 : Tendsto (fun p : ℝ ↦
        (η * tailQuantile μ p - Real.log (|Real.log p| / κ)) / Real.log |Real.log p|)
        (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      h_log_exp.div_atTop h_log_abs_top
    have h_quot2 : Tendsto (fun p : ℝ ↦
        Real.log (|Real.log p| / κ) / Real.log |Real.log p|) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have h_sub : Tendsto (fun p : ℝ ↦ 1 - Real.log κ / Real.log |Real.log p|)
          (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop h_log_abs_top)
      refine h_sub.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (Real.exp_pos (-1))] with p hp
      have hp1 : p < 1 := hp.2.trans (Real.exp_lt_one_iff.mpr (by norm_num))
      have hlog_gt1 : 1 < |Real.log p| := by
        rw [abs_of_neg (Real.log_neg hp.1 hp1)]
        have hlt := Real.log_lt_log hp.1 hp.2
        simp only [Real.log_exp] at hlt
        linarith
      have hlog_pos : 0 < |Real.log p| := zero_lt_one.trans hlog_gt1
      have hll_pos : 0 < Real.log |Real.log p| := Real.log_pos hlog_gt1
      rw [Real.log_div hlog_pos.ne' hκ.ne', sub_div, div_self hll_pos.ne']
    have h_tot := h_quot1.add h_quot2
    rw [zero_add] at h_tot
    refine h_tot.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (Real.exp_pos (-1))] with p hp
    have hp1 : p < 1 := hp.2.trans (Real.exp_lt_one_iff.mpr (by norm_num))
    have hlog_gt1 : 1 < |Real.log p| := by
      rw [abs_of_neg (Real.log_neg hp.1 hp1)]
      have hlt := Real.log_lt_log hp.1 hp.2
      simp only [Real.log_exp] at hlt
      linarith
    have hll_ne : Real.log |Real.log p| ≠ 0 := (Real.log_pos hlog_gt1).ne'
    dsimp only [Pi.div_apply]
    field_simp [hη.ne', hll_ne]
    ring_nf

/-- Power-law asymptotic inversion (`main.tex` lines 281–290):
if $\Lambda(\rho) \sim b \rho^{-c}$ as $\rho \to \infty$ with $b, c > 0$, then
$g(p) \sim |\log p| / c$ as $p \to 0^+$. -/
theorem tailQuantile_isEquivalent_rpow (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : 0 < μ (Set.Ioi 0)) {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hL : laplaceInv μ ~[atTop] fun ρ : ℝ ↦ b * ρ ^ (-c)) :
    tailQuantile μ ~[𝓝[>] (0 : ℝ)] fun p : ℝ ↦ |Real.log p| / c := by
  have hneg_log : (fun r : ℝ ↦ -Real.log (laplaceInv μ (Real.exp r - 1))) ~[atTop]
      (fun r : ℝ ↦ c * r) := by
    have hsub_top : Tendsto (fun r : ℝ ↦ Real.exp r - 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-1) Real.tendsto_exp_atTop
    have hL_comp : (fun r : ℝ ↦ laplaceInv μ (Real.exp r - 1)) ~[atTop]
        (fun r : ℝ ↦ b * (Real.exp r - 1) ^ (-c)) :=
      hL.comp_tendsto hsub_top
    have hL_div : Tendsto (fun r : ℝ ↦ laplaceInv μ (Real.exp r - 1) /
        (b * (Real.exp r - 1) ^ (-c))) atTop (𝓝 1) := by
      refine (isEquivalent_iff_tendsto_one ?_).mp hL_comp
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      have hsub_pos : 0 < Real.exp r - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hr)
      exact (mul_pos hb (Real.rpow_pos_of_pos hsub_pos (-c))).ne'
    refine (isEquivalent_iff_tendsto_one ?_).mpr ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      exact (mul_pos hc hr).ne'
    · have h1 : Tendsto (Real.log ∘ fun r : ℝ ↦ laplaceInv μ (Real.exp r - 1) /
          (b * (Real.exp r - 1) ^ (-c))) atTop (𝓝 0) := by
        simpa using (Real.continuousAt_log one_ne_zero).tendsto.comp hL_div
      have h_err : Tendsto (fun r : ℝ ↦
          (-Real.log (laplaceInv μ (Real.exp r - 1) /
            (b * (Real.exp r - 1) ^ (-c)))) / (c * r)) atTop (𝓝 0) :=
        h1.neg.div_atTop (tendsto_id.const_mul_atTop hc)
      have h_b : Tendsto (fun r : ℝ ↦ -Real.log b / (c * r)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop hc)
      have h_log_sub : Tendsto (fun r : ℝ ↦ Real.log (Real.exp r - 1) / r) atTop (𝓝 1) := by
        have hr1 : Tendsto (fun r : ℝ ↦ Real.log (1 - (Real.exp r)⁻¹) / r) atTop (𝓝 0) := by
          have h1' : Tendsto (Real.log ∘ fun r : ℝ ↦ 1 - (Real.exp r)⁻¹) atTop (𝓝 0) := by
            have hlim : Tendsto (fun r : ℝ ↦ 1 - (Real.exp r)⁻¹) atTop (𝓝 1) := by
              simpa using
                tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp Real.tendsto_exp_atTop)
            simpa using (Real.continuousAt_log one_ne_zero).tendsto.comp hlim
          exact h1'.div_atTop tendsto_id
        have hsum : Tendsto (fun r : ℝ ↦ 1 + Real.log (1 - (Real.exp r)⁻¹) / r) atTop (𝓝 1) := by
          simpa using tendsto_const_nhds.add hr1
        refine hsum.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
        have h1_pos : 0 < 1 - (Real.exp r)⁻¹ := by
          rw [sub_pos, inv_lt_one_iff₀]
          exact Or.inr (Real.one_lt_exp_iff.mpr hr)
        have hprod : Real.exp r - 1 = Real.exp r * (1 - (Real.exp r)⁻¹) := by
          field_simp [(Real.exp_pos r).ne']
        rw [hprod, Real.log_mul (Real.exp_pos r).ne' h1_pos.ne', Real.log_exp, add_div,
          div_self hr.ne']
      have h_tot := (h_err.add h_b).add h_log_sub
      rw [zero_add, zero_add] at h_tot
      refine h_tot.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      have hsub_pos : 0 < Real.exp r - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hr)
      have hL_pos : 0 < laplaceInv μ (Real.exp r - 1) :=
        laplaceInv_pos_of_nonneg μ hμ hsub_pos.le
      have hden_pos : 0 < b * (Real.exp r - 1) ^ (-c) :=
        mul_pos hb (Real.rpow_pos_of_pos hsub_pos (-c))
      have h_log_div : Real.log (laplaceInv μ (Real.exp r - 1) /
          (b * (Real.exp r - 1) ^ (-c))) =
          Real.log (laplaceInv μ (Real.exp r - 1)) -
            (Real.log b - c * Real.log (Real.exp r - 1)) := by
        rw [Real.log_div hL_pos.ne' hden_pos.ne',
          Real.log_mul hb.ne' (Real.rpow_pos_of_pos hsub_pos (-c)).ne',
          Real.log_rpow hsub_pos]
        ring
      dsimp only [Pi.div_apply]
      rw [h_log_div]
      field_simp [hc.ne', hr.ne']
      ring_nf
  have h_abs := abs_log_isEquivalent_neg_log_laplaceInv_tailQuantile μ hμ hneg_log
  have hμ_real_pos : 0 < μ.real (Set.Ioi 0) :=
    ENNReal.toReal_pos hμ.ne' (measure_ne_top μ _)
  have h_abs_div : Tendsto (fun p : ℝ ↦ |Real.log p| / (c * tailQuantile μ p))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    refine (isEquivalent_iff_tendsto_one ?_).mp h_abs
    filter_upwards [Ioo_mem_nhdsGT (lt_min one_pos hμ_real_pos)] with p hp
    have hq_pos := (laplaceInv_tailQuantile_eq μ hμ hp.1 (hp.2.trans_le (min_le_right _ _))).1
    exact (mul_pos hc hq_pos).ne'
  refine (isEquivalent_iff_tendsto_one ?_).mpr ?_
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with p hp
    have hlog_pos : 0 < |Real.log p| :=
      abs_pos.mpr (Real.log_ne_zero_of_pos_of_ne_one hp.1 hp.2.ne)
    exact (div_pos hlog_pos hc).ne'
  · have h1 : Tendsto (fun p : ℝ ↦ (|Real.log p| / (c * tailQuantile μ p))⁻¹)
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      simpa using h_abs_div.inv₀ one_ne_zero
    refine h1.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with p hp
    have hlog_ne : |Real.log p| ≠ 0 :=
      abs_ne_zero.mpr (Real.log_ne_zero_of_pos_of_ne_one hp.1 hp.2.ne)
    dsimp only [Pi.div_apply]
    field_simp [hc.ne', hlog_ne]

end Papers.arxiv_2205_01199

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
public import Mathlib.Probability.Distributions.Exponential
public import Papers.arxiv_2205_01199.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2205_01199.AsymptoticsHelpers
import Papers.arxiv_2205_01199.PolynomialTailsCase

/-!
# Exponential $\gamma$ Asymptotics (Section 3.2 of `arXiv:2205.01199`)

This module formalizes Section 3.2 of Lifshits and Tadevosian (`arXiv:2205.01199`), where
$\gamma \sim \mathrm{Exp}(1)$ is a standard exponential random variable:

1. `Papers.arxiv_2205_01199.laplaceInv_exp_eq_integral`: the integral representation
   $\Lambda(\rho) = \int_0^\infty \exp(-\rho y^{-1} - y)\, dy$ (`main.tex:217`).
2. `Papers.arxiv_2205_01199.laplaceInv_exp_isEquivalent`: Laplace's saddle-point asymptotic
   $\Lambda(\rho) \sim \sqrt{\pi} \rho^{1/4} \exp(-2\sqrt{\rho})$ as $\rho \to \infty$
   (`main.tex:232`).
3. `Papers.arxiv_2205_01199.tailQuantile_exp_isEquivalent`: the stretched-exponential tail
   quantile asymptotic $g(p) \sim 2 \log |\log p|$ as $p \to 0^+$ (`main.tex:248`).
4. `Papers.arxiv_2205_01199.tailQuantile_exp_isSlowlyVaryingAtZero`: slow variation at $0^+$ of
   $g(p)$ for standard exponential $\gamma$.

## Source correspondence

- `main.tex` lines 213–256 (Section 3.2, `\label{asymp_e}`).
-/

public section

namespace Papers.arxiv_2205_01199

open Asymptotics Filter MeasureTheory ProbabilityTheory Set Topology

private lemma expMeasure_one_eq_withDensity :
    expMeasure 1 =
      volume.withDensity (fun y : ℝ ↦ ENNReal.ofReal (if 0 < y then Real.exp (-y) else 0)) := by
  rw [expMeasure, gammaMeasure]
  refine withDensity_congr_ae ?_
  have hne : ({0} : Set ℝ)ᶜ ∈ ae volume := compl_mem_ae_iff.mpr (measure_singleton 0)
  filter_upwards [hne] with y hy
  have hy0 : y ≠ 0 := hy
  change exponentialPDF 1 y = ENNReal.ofReal (if 0 < y then Real.exp (-y) else 0)
  rw [exponentialPDF_eq]
  rcases lt_trichotomy y 0 with hlt | rfl | hgt
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (not_le.mpr hlt h)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (not_lt.mpr hlt.le h))]
  · exact False.elim (hy0 rfl)
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hgt.le)),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h hgt)), one_mul, one_mul]

/-- Integral representation `main.tex:217` for $\Lambda(\rho)$ when $\gamma \sim \mathrm{Exp}(1)$:
$\Lambda(\rho) = \int_0^\infty \exp(-\rho y^{-1} - y)\, dy$. -/
theorem laplaceInv_exp_eq_integral (ρ : ℝ) :
    laplaceInv (expMeasure 1) ρ =
      ∫ y in Set.Ioi (0 : ℝ), Real.exp (-ρ * y⁻¹ - y) := by
  rw [laplaceInv_polyTail_eq_integral (by fun_prop : Measurable fun y : ℝ ↦ Real.exp (-y))
    (fun y _ ↦ (Real.exp_pos _).le) expMeasure_one_eq_withDensity ρ]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
  rw [← Real.exp_add, sub_eq_add_neg]

private lemma exp_saddle_change_of_variables {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ y in Set.Ioi (0 : ℝ), Real.exp (-ρ * y⁻¹ - y) =
      ρ ^ ((1 : ℝ) / 4) * Real.exp (-2 * Real.sqrt ρ) *
        ∫ t : ℝ, if -ρ ^ ((1 : ℝ) / 4) < t
          then Real.exp (-t ^ 2 / (1 + (ρ ^ ((1 : ℝ) / 4))⁻¹ * t)) else 0 := by
  let s : ℝ := ρ ^ ((1 : ℝ) / 4)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hρ _
  have hs_sq : s ^ 2 = Real.sqrt ρ := by
    dsimp only [s]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ.le, Real.sqrt_eq_rpow]
    norm_num
  have hs_four : s ^ 4 = ρ := by
    calc
      s ^ 4 = (s ^ 2) ^ 2 := by ring
      _ = Real.sqrt ρ ^ 2 := by rw [hs_sq]
      _ = ρ := Real.sq_sqrt hρ.le
  let f : ℝ → ℝ := fun t ↦ s ^ 2 + s * t
  have hf_img : f '' Set.Ioi (-s) = Set.Ioi 0 := by
    ext y
    simp only [mem_image, mem_Ioi, f]
    constructor
    · rintro ⟨t, ht, rfl⟩
      have hst : 0 < s + t := by linarith
      nlinarith [sq_nonneg s, mul_pos hs_pos hst]
    · intro hy
      refine ⟨(y - s ^ 2) / s, ?_, ?_⟩
      · rw [lt_div_iff₀ hs_pos]
        nlinarith [sq_nonneg s]
      · field_simp [hs_pos.ne']
        ring
  have hf_inj : InjOn f (Set.Ioi (-s)) := by
    intro t₁ _ t₂ _ h
    dsimp only [f] at h
    exact mul_left_cancel₀ hs_pos.ne' (add_left_cancel h)
  have hf_deriv : ∀ t ∈ Set.Ioi (-s), HasDerivWithinAt f s (Set.Ioi (-s)) t := by
    intro t _
    have hd : HasDerivAt (fun x : ℝ ↦ s ^ 2 + s * x) s t := by
      simpa using ((hasDerivAt_id t).const_mul s).const_add (s ^ 2)
    exact hd.hasDerivWithinAt
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hf_deriv hf_inj
    (fun y : ℝ ↦ Real.exp (-ρ * y⁻¹ - y))
  rw [hf_img] at hcov
  rw [hcov, ← integral_indicator measurableSet_Ioi,
    ← integral_const_mul (ρ ^ ((1 : ℝ) / 4) * Real.exp (-2 * Real.sqrt ρ))]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  by_cases ht : -s < t
  · have ht_mem : t ∈ Set.Ioi (-s) := ht
    have h1_pos : 0 < 1 + s⁻¹ * t := by
      have hst : 0 < s + t := by linarith
      have : 1 + s⁻¹ * t = (s + t) / s := by field_simp [hs_pos.ne']
      rw [this]
      exact div_pos hst hs_pos
    have hf_pos : 0 < f t := by
      dsimp only [f]
      have : s ^ 2 + s * t = s ^ 2 * (1 + s⁻¹ * t) := by
        field_simp [hs_pos.ne']
      rw [this]
      exact mul_pos (sq_pos_of_pos hs_pos) h1_pos
    have hexp_eq :
        -ρ * (f t)⁻¹ - f t = -2 * Real.sqrt ρ + (-t ^ 2 / (1 + s⁻¹ * t)) := by
      rw [← hs_sq, ← hs_four]
      dsimp only [f]
      field_simp [hs_pos.ne', h1_pos.ne', hf_pos.ne', (by linarith : s + t ≠ 0)]
      ring
    rw [indicator_of_mem ht_mem]
    dsimp only
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h ht)),
      abs_of_pos hs_pos, smul_eq_mul, hexp_eq, Real.exp_add]
    dsimp only [s]
    ring
  · have ht_nmem : t ∉ Set.Ioi (-s) := ht
    rw [indicator_of_notMem ht_nmem]
    dsimp only
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (ht h)), mul_zero]

private noncomputable def expSaddleDominator (t : ℝ) : ℝ :=
  if 0 ≤ t then Real.exp (2 - t) else Real.exp (-t ^ 2)

private lemma integrable_expSaddleDominator : Integrable expSaddleDominator volume := by
  have hgauss : Integrable (fun t : ℝ ↦ Real.exp (-t ^ 2)) volume := by
    simpa using integrable_exp_neg_mul_sq one_pos
  have h_pos : IntegrableOn expSaddleDominator (Set.Ici 0) volume := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    have h1 : IntegrableOn (fun t : ℝ ↦ Real.exp 2 * Real.exp (-t)) (Set.Ioi 0) volume :=
      (integrableOn_exp_neg_Ioi 0).const_mul (Real.exp 2)
    refine h1.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    have ht_pos : 0 < t := ht
    dsimp only [expSaddleDominator]
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h ht_pos.le)), ← Real.exp_add, sub_eq_add_neg]
  have h_neg : IntegrableOn expSaddleDominator (Set.Iio 0) volume := by
    refine hgauss.integrableOn.congr_fun (fun t ht ↦ ?_) measurableSet_Iio
    have ht_lt : t < 0 := ht
    dsimp only [expSaddleDominator]
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (not_le.mpr ht_lt h))]
  rw [← integrableOn_univ, ← Set.Iio_union_Ici]
  exact h_neg.union h_pos

private lemma expSaddle_integrand_tendsto :
    Tendsto (fun ρ : ℝ ↦ ∫ t : ℝ, if -ρ ^ ((1 : ℝ) / 4) < t
      then Real.exp (-t ^ 2 / (1 + (ρ ^ ((1 : ℝ) / 4))⁻¹ * t)) else 0)
      atTop (𝓝 (Real.sqrt Real.pi)) := by
  have hgauss : ∫ t : ℝ, Real.exp (-t ^ 2) = Real.sqrt Real.pi := by
    simpa using integral_gaussian (1 : ℝ)
  rw [← hgauss]
  refine tendsto_integral_filter_of_dominated_convergence expSaddleDominator ?_ ?_
    integrable_expSaddleDominator ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ _
    have hmeas_fun : Measurable (fun t : ℝ ↦
        Real.exp (-t ^ 2 / (1 + (ρ ^ ((1 : ℝ) / 4))⁻¹ * t))) := by
      fun_prop
    exact (hmeas_fun.ite measurableSet_Ioi measurable_const).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with ρ hρ
    refine ae_of_all _ fun t ↦ ?_
    let s : ℝ := ρ ^ ((1 : ℝ) / 4)
    have hs_ge1 : 1 ≤ s := Real.one_le_rpow hρ (by norm_num)
    have hs_pos : 0 < s := zero_lt_one.trans_le hs_ge1
    have hsinv_pos : 0 < s⁻¹ := inv_pos.mpr hs_pos
    have hsinv_le1 : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs_ge1
    rw [Real.norm_eq_abs]
    by_cases ht : -s < t
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h ht)), abs_of_pos (Real.exp_pos _)]
      dsimp only [expSaddleDominator]
      by_cases ht0 : 0 ≤ t
      · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h ht0)), Real.exp_le_exp]
        have hden_pos : 0 < 1 + s⁻¹ * t := by positivity
        have hden_le : 1 + s⁻¹ * t ≤ 1 + t := by nlinarith
        have hfrac1 : t ^ 2 / (1 + t) ≤ t ^ 2 / (1 + s⁻¹ * t) :=
          div_le_div_of_nonneg_left (sq_nonneg t) hden_pos hden_le
        have hfrac2 : t - 2 ≤ t ^ 2 / (1 + t) := by
          rw [le_div_iff₀ (by positivity : 0 < 1 + t)]
          nlinarith
        change -t ^ 2 / (1 + s⁻¹ * t) ≤ 2 - t
        rw [neg_div]
        linarith
      · push Not at ht0
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (not_le.mpr ht0 h)), Real.exp_le_exp]
        have hden_pos : 0 < 1 + s⁻¹ * t := by
          have : 1 + s⁻¹ * t = (s + t) / s := by field_simp [hs_pos.ne']
          rw [this]
          exact div_pos (by linarith) hs_pos
        have hden_le1 : 1 + s⁻¹ * t ≤ 1 := by nlinarith
        have hfrac : t ^ 2 ≤ t ^ 2 / (1 + s⁻¹ * t) := by
          rw [le_div_iff₀ hden_pos]
          nlinarith [sq_nonneg t]
        change -t ^ 2 / (1 + s⁻¹ * t) ≤ -t ^ 2
        rw [neg_div]
        linarith
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (ht h)), abs_zero]
      dsimp only [expSaddleDominator]
      split_ifs <;> exact (Real.exp_pos _).le
  · refine ae_of_all _ fun t ↦ ?_
    have hs_top : Tendsto (fun ρ : ℝ ↦ ρ ^ ((1 : ℝ) / 4)) atTop atTop :=
      tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)
    have hsinv_zero : Tendsto (fun ρ : ℝ ↦ (ρ ^ ((1 : ℝ) / 4))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hs_top
    have hden_lim : Tendsto (fun ρ : ℝ ↦ 1 + (ρ ^ ((1 : ℝ) / 4))⁻¹ * t) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (hsinv_zero.mul_const t)
    have hrat_lim :
        Tendsto (fun ρ : ℝ ↦ -t ^ 2 / (1 + (ρ ^ ((1 : ℝ) / 4))⁻¹ * t)) atTop (𝓝 (-t ^ 2)) := by
      have hdiv :
          Tendsto (fun ρ : ℝ ↦ -t ^ 2 / (1 + (ρ ^ ((1 : ℝ) / 4))⁻¹ * t)) atTop (𝓝 (-t ^ 2 / 1)) :=
        tendsto_const_nhds.div hden_lim one_ne_zero
      rw [div_one] at hdiv
      exact hdiv
    have hexp_lim :
        Tendsto (fun ρ : ℝ ↦ Real.exp (-t ^ 2 / (1 + (ρ ^ ((1 : ℝ) / 4))⁻¹ * t)))
          atTop (𝓝 (Real.exp (-t ^ 2))) :=
      (Real.continuous_exp.tendsto _).comp hrat_lim
    refine hexp_lim.congr' ?_
    filter_upwards [hs_top.eventually_gt_atTop (-t)] with ρ hρ
    have ht : -ρ ^ ((1 : ℝ) / 4) < t := by linarith
    exact (ite_eq_left_iff.mpr (fun h ↦ False.elim (h ht))).symm

/-- Laplace saddle-point asymptotic `main.tex:232` for standard exponential $\gamma$:
$\Lambda(\rho) \sim \sqrt{\pi} \rho^{1/4} \exp(-2\sqrt{\rho})$ as $\rho \to \infty$. -/
theorem laplaceInv_exp_isEquivalent :
    laplaceInv (expMeasure 1) ~[atTop]
      fun ρ : ℝ ↦ Real.sqrt Real.pi * ρ ^ ((1 : ℝ) / 4) * Real.exp (-2 * Real.sqrt ρ) := by
  refine (isEquivalent_iff_tendsto_one ?_).mpr ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
    exact (mul_pos (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (Real.rpow_pos_of_pos hρ _))
      (Real.exp_pos _)).ne'
  · have hdiv := expSaddle_integrand_tendsto.div_const (Real.sqrt Real.pi)
    rw [div_self (Real.sqrt_pos.mpr Real.pi_pos).ne'] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
    dsimp only [Pi.div_apply]
    rw [laplaceInv_exp_eq_integral, exp_saddle_change_of_variables hρ]
    have h1 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have h2 : ρ ^ ((1 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hρ _).ne'
    have h3 : Real.exp (-2 * Real.sqrt ρ) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [h1, h2, h3]

/-- Tail quantile asymptotic `main.tex:248` for standard exponential $\gamma$:
$g(p) \sim 2 \log |\log p|$ as $p \to 0^+$. -/
theorem tailQuantile_exp_isEquivalent :
    tailQuantile (expMeasure 1) ~[𝓝[>] (0 : ℝ)] fun p : ℝ ↦ 2 * Real.log |Real.log p| := by
  have hprob : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hpos : 0 < (expMeasure 1) (Set.Ioi 0) := by
    have hcompl : (expMeasure 1) (Set.Iic 0) = 0 := by
      have hc : (expMeasure 1).real (Set.Iic 0) = 0 := by
        rw [← cdf_eq_real, cdf_expMeasure_eq zero_lt_one]
        simp
      rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hc
      exact hc.resolve_right (measure_ne_top _ _)
    have hsum : (expMeasure 1) (Set.Iic 0) + (expMeasure 1) (Set.Ioi 0) =
        (expMeasure 1) Set.univ := by
      rw [← measure_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi, Set.Iic_union_Ioi]
    rw [hcompl, zero_add, measure_univ] at hsum
    rw [hsum]
    exact zero_lt_one
  have h := tailQuantile_isEquivalent_stretchedExp (expMeasure 1) hpos
    (Real.sqrt_pos.mpr Real.pi_pos) two_pos (by norm_num : (0 : ℝ) < 1 / 2)
    (laplaceInv_exp_isEquivalent.congr_right (Eventually.of_forall fun ρ ↦ by
      simp_rw [Real.sqrt_eq_rpow]
      ring_nf))
  refine h.congr_right (Eventually.of_forall fun p ↦ ?_)
  norm_num

/-- Slow variation at $0^+$ of $g(p)$ for standard exponential $\gamma$. -/
theorem tailQuantile_exp_isSlowlyVaryingAtZero :
    IsSlowlyVaryingAtZero (tailQuantile (expMeasure 1)) := by
  refine isSlowlyVaryingAtZero_of_isEquivalent ?_ tailQuantile_exp_isEquivalent
  rw [isSlowlyVaryingAtZero_iff_isSlowlyVarying_inv]
  have h1 : IsSlowlyVarying (fun x : ℝ ↦ Real.log |Real.log x⁻¹|) :=
    isSlowlyVaryingAtZero_iff_isSlowlyVarying_inv.mp isSlowlyVaryingAtZero_log_abs_log
  exact h1.const_mul two_pos

end Papers.arxiv_2205_01199

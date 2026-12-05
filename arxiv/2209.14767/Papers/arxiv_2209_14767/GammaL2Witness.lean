/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Shi, Haichuan Ding, Shaodan Ma,
   Kam-Weng Tam, "Analysis of HARQ-IR over Time-Correlated Rayleigh Fading Channels",
   arXiv:2209.14767 (v1), https://arxiv.org/abs/2209.14767. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_14767.ChannelModel
public import Papers.arxiv_2209_14767.OrthogonalPolyFit
public import Papers.arxiv_2209_14767.GammaApproximation

import Papers.arxiv_2209_14767.MomentsAndQuadrature
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.CDF
import TauCeti.Probability.Cdf
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Exact $K = 1$ Density, $L^2(\varphi)$ Non-Vacuity Witness, and $\zeta \ge 2$ Boundary

This module establishes exactness of the $K = 1$ HARQ-IR accumulated mutual information density
$f_{I_1^{IR}}(x) = (\ln 2 / \mu_0) 2^x \exp(-(2^x - 1)/\mu_0)$, characterizes square-integrability
of the density ratio $\psi(x) = f_{I_1^{IR}}(x) / \varphi(x)$ with respect to the moment-matched
Gamma basis weight $\varphi(x)$ (`\ref{eqn:relation_f_phi}`, `\ref{eqn:def_cons_c}`), exhibits a
concrete valid channel witness at $\mu_0 = 1/20$ ($\zeta < 2$) jointly inhabiting
`HasPositivePolyWeight`, `IsOrthoPolyBasisOn`, Property 1 (`optimalPoly_unique_and_minMSE_eq`),
`minMSE_eq`, and `gammaMseReduction_eq_mseReduction`, and exhibits a valid $\zeta \ge 2$ witness at
$\mu_0 = 2^{100}$ where $L^2(\varphi)$ integrability fails at the origin.

## Main declarations

* `accumMutualInfoPDFReal_finOne`, `accumMutualInfoLaw_finOne_eq_withDensity`,
  `accumMutualInfoMoment_finOne_eq_Ioi_pdf`: closed-form $K = 1$ density and moment formula.
* `finOnePsi`, `finOne_sq_div_gammaBasisPDF_integrableOn_Ioi_one`,
  `finOne_psi_sq_integrableOn_of_lt_two`, `not_integrableOn_finOne_sq_div_gammaBasisPDF_of_two_le`:
  exact $\zeta < 2$ vs. $\zeta \ge 2$ integrability dichotomy for $\int_0^\infty \varphi \psi^2$.
* `gammaShape_lt_two_of_finOne_lt`, `witnessSigma`, `witnessLam`, `witnessP`, `witnessNoise`,
  `witnessPsi`, `witness_psi_sq_integrableOn`, `witness_minMSE_and_property1_inhabited`,
  `exists_finOne_two_le_gammaShape`: $\mu_0 < 1/12$ criterion, $\mu_0 = 1/20$ non-vacuity witness,
  and $\mu_0 = 2^{100}$ boundary witness.

## Source correspondence

`gamma_based_approximation.tex` (`arXiv:2209.14767v1`):
* `\label{eqn:relation_f_phi}`, `\label{eqn:def_cons_c}` ($f_{I_K^{IR}} = \varphi \psi$ and
  finite second moment $c = \int_0^\infty \varphi(x) \psi^2(x)\,dx < \infty$): Sections 1–3.

-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Polynomial
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2209_14767

/-! ### 1. Exact $K = 1$ Mutual-Information Density and Law -/

section ExactFinOnePDF

/-- Closed-form PDF `f_{I_1^{IR}}(x) = (log 2 / μ₀) * 2^x * exp(-(2^x - 1) / μ₀)` on `0 ≤ x`,
and `0` for `x < 0`, where `μ₀ = E[γ₀]`. -/
def accumMutualInfoPDFReal_finOne (μ₀ x : ℝ) : ℝ :=
  if 0 ≤ x then (Real.log 2 / μ₀) * (2 : ℝ) ^ x * Real.exp (-((2 : ℝ) ^ x - 1) / μ₀) else 0

/-- Definitional unfolding of `accumMutualInfoPDFReal_finOne`. -/
theorem accumMutualInfoPDFReal_finOne_def (μ₀ x : ℝ) :
    accumMutualInfoPDFReal_finOne μ₀ x =
      if 0 ≤ x then (Real.log 2 / μ₀) * (2 : ℝ) ^ x * Real.exp (-((2 : ℝ) ^ x - 1) / μ₀)
      else 0 := by
  rfl

/-- Evaluation of `accumMutualInfoPDFReal_finOne` on `0 ≤ x`. -/
theorem accumMutualInfoPDFReal_finOne_of_nonneg (μ₀ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    accumMutualInfoPDFReal_finOne μ₀ x =
      (Real.log 2 / μ₀) * (2 : ℝ) ^ x * Real.exp (-((2 : ℝ) ^ x - 1) / μ₀) := by
  rw [accumMutualInfoPDFReal_finOne_def, ite_eq_left hx]

/-- Evaluation of `accumMutualInfoPDFReal_finOne` on `x < 0`. -/
theorem accumMutualInfoPDFReal_finOne_of_neg (μ₀ : ℝ) {x : ℝ} (hx : x < 0) :
    accumMutualInfoPDFReal_finOne μ₀ x = 0 := by
  rw [accumMutualInfoPDFReal_finOne_def, ite_eq_right (not_le.mpr hx)]

/-- Nonnegativity of `accumMutualInfoPDFReal_finOne` when `0 < μ₀`. -/
theorem accumMutualInfoPDFReal_finOne_nonneg {μ₀ : ℝ} (hμ : 0 < μ₀) (x : ℝ) :
    0 ≤ accumMutualInfoPDFReal_finOne μ₀ x := by
  rw [accumMutualInfoPDFReal_finOne_def]
  split_ifs
  · exact mul_nonneg (mul_nonneg (div_pos (Real.log_pos one_lt_two) hμ).le
      (Real.rpow_pos_of_pos two_pos x).le) (Real.exp_pos _).le
  · exact le_rfl

/-- Borel measurability of `accumMutualInfoPDFReal_finOne μ₀`. -/
@[fun_prop]
theorem measurable_accumMutualInfoPDFReal_finOne (μ₀ : ℝ) :
    Measurable (accumMutualInfoPDFReal_finOne μ₀) := by
  rw [show accumMutualInfoPDFReal_finOne μ₀ = fun x ↦
      if 0 ≤ x then (Real.log 2 / μ₀) * (2 : ℝ) ^ x * Real.exp (-((2 : ℝ) ^ x - 1) / μ₀)
      else 0 from rfl]
  refine Measurable.ite measurableSet_Ici ?_ measurable_const
  exact ((measurable_const.mul (measurable_const.pow measurable_id)).mul
    (Real.measurable_exp.comp (((measurable_const.pow measurable_id).sub
      measurable_const).neg.div_const μ₀)))

private lemma hasDerivAt_neg_exp_finOne_cdf {μ₀ : ℝ} (hμ : 0 < μ₀) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -Real.exp (-((2 : ℝ) ^ t - 1) / μ₀))
      ((Real.log 2 / μ₀) * (2 : ℝ) ^ x * Real.exp (-((2 : ℝ) ^ x - 1) / μ₀)) x := by
  have hpow : HasDerivAt (fun t : ℝ ↦ (2 : ℝ) ^ t) ((2 : ℝ) ^ x * Real.log 2) x :=
    (Real.hasStrictDerivAt_const_rpow two_pos x).hasDerivAt
  have harg : HasDerivAt (fun t : ℝ ↦ -((2 : ℝ) ^ t - 1) / μ₀)
      (-((2 : ℝ) ^ x * Real.log 2) / μ₀) x :=
    ((hpow.sub_const (1 : ℝ)).neg).div_const μ₀
  have hexp : HasDerivAt (fun t : ℝ ↦ -Real.exp (-((2 : ℝ) ^ t - 1) / μ₀))
      (-(Real.exp (-((2 : ℝ) ^ x - 1) / μ₀) * (-((2 : ℝ) ^ x * Real.log 2) / μ₀))) x :=
    (Real.hasDerivAt_exp _ |>.comp x harg).neg
  convert hexp using 1
  field_simp [hμ.ne']

private lemma tendsto_neg_exp_finOne_cdf_atTop {μ₀ : ℝ} (hμ : 0 < μ₀) :
    Tendsto (fun t : ℝ ↦ -Real.exp (-((2 : ℝ) ^ t - 1) / μ₀)) atTop (𝓝 0) := by
  have h2t : Tendsto (fun t : ℝ ↦ (2 : ℝ) ^ t) atTop atTop := by
    have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
    have heq : (fun t : ℝ ↦ (2 : ℝ) ^ t) = fun t ↦ Real.exp (Real.log 2 * t) := by
      ext t; rw [Real.rpow_def_of_pos two_pos]
    rw [heq]
    exact Real.tendsto_exp_atTop.comp (Filter.Tendsto.const_mul_atTop hlog tendsto_id)
  have harg : Tendsto (fun t : ℝ ↦ -((2 : ℝ) ^ t - 1) / μ₀) atTop atBot := by
    have hsub : Tendsto (fun t : ℝ ↦ (2 : ℝ) ^ t - 1) atTop atTop :=
      h2t.atTop_add tendsto_const_nhds
    have hneg : Tendsto (fun t : ℝ ↦ -((2 : ℝ) ^ t - 1)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp hsub
    exact hneg.atBot_div_const hμ
  simpa using (Real.tendsto_exp_atBot.comp harg).neg

/-- Exact interval integral of `accumMutualInfoPDFReal_finOne` on `0..x` for `0 ≤ x`. -/
theorem intervalIntegral_accumMutualInfoPDFReal_finOne {μ₀ : ℝ} (hμ : 0 < μ₀) {x : ℝ}
    (hx : 0 ≤ x) :
    ∫ t in (0 : ℝ)..x, accumMutualInfoPDFReal_finOne μ₀ t =
      1 - Real.exp (-((2 : ℝ) ^ x - 1) / μ₀) := by
  have hcongr : ∫ t in (0 : ℝ)..x, accumMutualInfoPDFReal_finOne μ₀ t =
      ∫ t in (0 : ℝ)..x,
        (Real.log 2 / μ₀) * (2 : ℝ) ^ t * Real.exp (-((2 : ℝ) ^ t - 1) / μ₀) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx] at ht
    exact accumMutualInfoPDFReal_finOne_of_nonneg μ₀ ht.1
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ (Real.log 2 / μ₀) * (2 : ℝ) ^ t * Real.exp (-((2 : ℝ) ^ t - 1) / μ₀))
      volume 0 x := by
    have hcont : Continuous
        (fun t : ℝ ↦ (Real.log 2 / μ₀) * (2 : ℝ) ^ t * Real.exp (-((2 : ℝ) ^ t - 1) / μ₀)) :=
      (continuous_const.mul (continuous_const.rpow continuous_id fun _ ↦ Or.inl two_ne_zero)).mul
        (Real.continuous_exp.comp
          (((continuous_const.rpow continuous_id fun _ ↦ Or.inl two_ne_zero).sub
            continuous_const).neg.div_const μ₀))
    exact hcont.intervalIntegrable 0 x
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_neg_exp_finOne_cdf hμ t) hint
  rw [hcongr, hftc]
  simp [sub_eq_add_neg, add_comm]

/-- Integrability of `accumMutualInfoPDFReal_finOne μ₀` on `(0, ∞)`. -/
theorem integrableOn_accumMutualInfoPDFReal_finOne {μ₀ : ℝ} (hμ : 0 < μ₀) :
    IntegrableOn (accumMutualInfoPDFReal_finOne μ₀) (Set.Ioi 0) := by
  have hint : IntegrableOn
      (fun t : ℝ ↦ (Real.log 2 / μ₀) * (2 : ℝ) ^ t * Real.exp (-((2 : ℝ) ^ t - 1) / μ₀))
      (Set.Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg'
      (fun t _ ↦ hasDerivAt_neg_exp_finOne_cdf hμ t)
      (fun t _ ↦ mul_nonneg (mul_nonneg (div_pos (Real.log_pos one_lt_two) hμ).le
        (Real.rpow_pos_of_pos two_pos t).le) (Real.exp_pos _).le)
      (tendsto_neg_exp_finOne_cdf_atTop hμ)
  exact hint.congr_fun (fun t ht ↦ (accumMutualInfoPDFReal_finOne_of_nonneg μ₀ ht.le).symm)
    measurableSet_Ioi

/-- Total probability mass normalization `∫_0^∞ accumMutualInfoPDFReal_finOne μ₀ x dx = 1`. -/
theorem integral_accumMutualInfoPDFReal_finOne_eq_one {μ₀ : ℝ} (hμ : 0 < μ₀) :
    ∫ x in Set.Ioi (0 : ℝ), accumMutualInfoPDFReal_finOne μ₀ x = 1 := by
  have hIoi := integral_Ioi_of_hasDerivAt_of_nonneg' (a := 0)
    (fun t _ ↦ hasDerivAt_neg_exp_finOne_cdf hμ t)
    (fun t _ ↦ mul_nonneg (mul_nonneg (div_pos (Real.log_pos one_lt_two) hμ).le
      (Real.rpow_pos_of_pos two_pos t).le) (Real.exp_pos _).le)
    (tendsto_neg_exp_finOne_cdf_atTop hμ)
  rw [setIntegral_congr_fun measurableSet_Ioi
    fun t ht ↦ accumMutualInfoPDFReal_finOne_of_nonneg μ₀ ht.le, hIoi]
  simp

/-- Exact law identification for `K = 1`: `accumMutualInfoLaw 1 σ lam P noise` equals
`volume.withDensity (ENNReal.ofReal ∘ accumMutualInfoPDFReal_finOne (snrMean P noise σ 0))`. -/
theorem accumMutualInfoLaw_finOne_eq_withDensity {σ lam P noise : Fin 1 → ℝ}
    (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1) (hP : ∀ k, 0 < P k) (hN : ∀ k, 0 < noise k) :
    accumMutualInfoLaw 1 σ lam P noise =
      volume.withDensity
        (fun x ↦ ENNReal.ofReal (accumMutualInfoPDFReal_finOne (snrMean P noise σ 0) x)) := by
  let μ₀ := snrMean P noise σ 0
  have hμ : 0 < μ₀ := snrMean_pos hσ hP hN 0
  let ν : Measure ℝ := volume.withDensity
    (fun x ↦ ENNReal.ofReal (accumMutualInfoPDFReal_finOne μ₀ x))
  have _ := isProbabilityMeasure_accumMutualInfoLaw hσ hlam hP hN
  have _ := nullSingletonClass_accumMutualInfoLaw Nat.one_pos σ lam P noise
  have hIio : (Set.Ioi (0 : ℝ))ᶜ =ᵐ[volume] Set.Iio 0 := by
    rw [Set.compl_Ioi]
    exact Iio_ae_eq_Iic.symm
  have hν_univ : ν Set.univ = 1 := by
    have hf_int : Integrable (accumMutualInfoPDFReal_finOne μ₀) volume := by
      have hIc : IntegrableOn (accumMutualInfoPDFReal_finOne μ₀) (Set.Ioi 0)ᶜ := by
        rw [integrableOn_congr_set_ae hIio]
        exact (integrable_zero _ _ _).congr
          ((ae_restrict_mem measurableSet_Iio).mono fun x hx ↦
            (accumMutualInfoPDFReal_finOne_of_neg μ₀ hx).symm)
      rw [← integrableOn_univ, ← Set.union_compl_self (Set.Ioi (0 : ℝ))]
      exact (integrableOn_accumMutualInfoPDFReal_finOne hμ).union hIc
    rw [show ν Set.univ = ∫⁻ x, ENNReal.ofReal (accumMutualInfoPDFReal_finOne μ₀ x) from by
      simp [ν, withDensity_apply _ MeasurableSet.univ]]
    rw [← ofReal_integral_eq_lintegral_ofReal hf_int
      (Filter.Eventually.of_forall (accumMutualInfoPDFReal_finOne_nonneg hμ))]
    have hint_eq : ∫ x : ℝ, accumMutualInfoPDFReal_finOne μ₀ x =
        ∫ x in Set.Ioi (0 : ℝ), accumMutualInfoPDFReal_finOne μ₀ x := by
      rw [← integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) hf_int]
      have h0 : ∫ x in (Set.Ioi (0 : ℝ))ᶜ, accumMutualInfoPDFReal_finOne μ₀ x = 0 := by
        rw [setIntegral_congr_set hIio]
        exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦
          accumMutualInfoPDFReal_finOne_of_neg μ₀ hx
      rw [h0, add_zero]
    rw [hint_eq, integral_accumMutualInfoPDFReal_finOne_eq_one hμ, ENNReal.ofReal_one]
  have hν_prob : IsProbabilityMeasure ν := ⟨hν_univ⟩
  refine Measure.eq_of_cdf _ _ ?_
  ext x
  have h_lhs : cdf (accumMutualInfoLaw 1 σ lam P noise) x =
      if 0 ≤ x then 1 - Real.exp (-((2 : ℝ) ^ x - 1) / μ₀) else 0 := by
    rcases le_or_gt 0 x with hx | hx
    · rw [ite_eq_left hx, ← outageProb_eq_cdf Nat.one_pos hσ hlam hP hN x,
        outageProb_finOne_eq_expMeasure (hσ 0) (hlam 0) (hP 0) (hN 0) x]
      have _ := isProbabilityMeasure_expMeasure (inv_pos.mpr hμ)
      have _ := TauCeti.Probability.nullSingletonClass_expMeasure μ₀⁻¹
      have hset : {u : ℝ | roundMutualInfo u < x} =ᵐ[expMeasure μ₀⁻¹]
          Set.Iio ((2 : ℝ) ^ x - 1) := by
        filter_upwards [TauCeti.Probability.ae_pos_expMeasure μ₀⁻¹] with u hu
        change roundMutualInfo u < x ↔ u < (2 : ℝ) ^ x - 1
        rw [roundMutualInfo_def, Real.logb_lt_iff_lt_rpow one_lt_two (by linarith)]
        constructor <;> intro h <;> linarith
      rw [measureReal_congr hset, measureReal_congr Iio_ae_eq_Iic,
        ← cdf_eq_real, cdf_expMeasure_eq (inv_pos.mpr hμ),
        ite_eq_left (sub_nonneg.mpr (Real.one_le_rpow one_le_two hx))]
      ring_nf
    · rw [ite_eq_right (not_le.mpr hx), ← outageProb_eq_cdf Nat.one_pos hσ hlam hP hN x,
        outageProb_nonpos σ lam P noise hx.le]
  have h_rhs : cdf ν x = if 0 ≤ x then 1 - Real.exp (-((2 : ℝ) ^ x - 1) / μ₀) else 0 := by
    rw [cdf_eq_real]
    rcases le_or_gt 0 x with hx | hx
    · rw [ite_eq_left hx]
      have hf_int_Iic : IntegrableOn (accumMutualInfoPDFReal_finOne μ₀) (Set.Iic x) := by
        have hint_Ioi : IntegrableOn (accumMutualInfoPDFReal_finOne μ₀) (Set.Ioc 0 x) :=
          (integrableOn_accumMutualInfoPDFReal_finOne hμ).mono_set (fun _ ht ↦ ht.1)
        have hIic_sub : Set.Iic x = Set.Iic 0 ∪ Set.Ioc 0 x := (Set.Iic_union_Ioc_eq_Iic hx).symm
        have hIic0 : IntegrableOn (accumMutualInfoPDFReal_finOne μ₀) (Set.Iic 0) := by
          rw [integrableOn_congr_set_ae Iio_ae_eq_Iic.symm]
          exact (integrable_zero _ _ _).congr
            ((ae_restrict_mem measurableSet_Iio).mono fun t ht ↦
              (accumMutualInfoPDFReal_finOne_of_neg μ₀ ht).symm)
        rw [hIic_sub]
        exact hIic0.union hint_Ioi
      rw [TauCeti.Probability.measureReal_withDensity_ofReal
        (ae_of_all _ fun t ↦ accumMutualInfoPDFReal_finOne_nonneg hμ t) measurableSet_Iic
        hf_int_Iic.aemeasurable, ← Set.Iic_union_Ioc_eq_Iic hx,
        setIntegral_union (Set.Iic_disjoint_Ioc le_rfl)
        measurableSet_Ioc (hf_int_Iic.mono_set (Set.Iic_subset_Iic.mpr hx))
        (hf_int_Iic.mono_set Set.Ioc_subset_Iic_self),
        show ∫ t in Set.Iic (0 : ℝ), accumMutualInfoPDFReal_finOne μ₀ t = 0 from by
          rw [setIntegral_congr_set Iio_ae_eq_Iic.symm]
          exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦
            accumMutualInfoPDFReal_finOne_of_neg μ₀ ht,
        zero_add, ← intervalIntegral.integral_of_le hx,
        intervalIntegral_accumMutualInfoPDFReal_finOne hμ hx]
    · rw [ite_eq_right (not_le.mpr hx)]
      have h0 : IntegrableOn (accumMutualInfoPDFReal_finOne μ₀) (Set.Iic x) :=
        (integrable_zero _ _ _).congr
          ((ae_restrict_mem measurableSet_Iic).mono fun t ht ↦
            (accumMutualInfoPDFReal_finOne_of_neg μ₀ (ht.trans_lt hx)).symm)
      rw [TauCeti.Probability.measureReal_withDensity_ofReal
        (ae_of_all _ fun t ↦ accumMutualInfoPDFReal_finOne_nonneg hμ t) measurableSet_Iic
        h0.aemeasurable]
      exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦
        accumMutualInfoPDFReal_finOne_of_neg μ₀ (ht.trans_lt hx)
  exact h_lhs.trans h_rhs.symm

/-- Exact `k`-th moment integrability and integral formula in terms of
`accumMutualInfoPDFReal_finOne` for `K = 1`. -/
theorem accumMutualInfoMoment_finOne_eq_Ioi_pdf {σ lam P noise : Fin 1 → ℝ}
    (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1) (hP : ∀ k, 0 < P k) (hN : ∀ k, 0 < noise k)
    (k : ℕ) :
    IntegrableOn
        (fun x : ℝ ↦ x ^ k * accumMutualInfoPDFReal_finOne (snrMean P noise σ 0) x)
        (Set.Ioi 0) ∧
      accumMutualInfoMoment 1 σ lam P noise k =
        ∫ x in Set.Ioi (0 : ℝ),
          x ^ k * accumMutualInfoPDFReal_finOne (snrMean P noise σ 0) x := by
  let μ₀ := snrMean P noise σ 0
  have hμ : 0 < μ₀ := snrMean_pos hσ hP hN 0
  have hint_law : Integrable (fun y : ℝ ↦ y ^ k) (accumMutualInfoLaw 1 σ lam P noise) := by
    rw [accumMutualInfoLaw_def]
    exact (integrable_map_measure (measurable_id.pow_const k).aestronglyMeasurable
      measurable_accumMutualInfo.aemeasurable).mpr
      (integrable_accumMutualInfo_pow hσ hlam hP hN k)
  rw [accumMutualInfoLaw_finOne_eq_withDensity hσ hlam hP hN,
    TauCeti.Probability.integrable_withDensity_ofReal_iff
      (measurable_accumMutualInfoPDFReal_finOne μ₀).aemeasurable
      (ae_of_all _ (accumMutualInfoPDFReal_finOne_nonneg hμ))] at hint_law
  have hint_eq : Integrable (fun x : ℝ ↦ x ^ k * accumMutualInfoPDFReal_finOne μ₀ x) volume :=
    hint_law.congr (ae_of_all _ fun x ↦ by simp [smul_eq_mul, mul_comm])
  have hmom_law : accumMutualInfoMoment 1 σ lam P noise k =
      ∫ y : ℝ, y ^ k ∂(accumMutualInfoLaw 1 σ lam P noise) := by
    rw [accumMutualInfoMoment_def, accumMutualInfoLaw_def,
      integral_map measurable_accumMutualInfo.aemeasurable
        (continuous_pow k).measurable.aestronglyMeasurable]
  rw [hmom_law, accumMutualInfoLaw_finOne_eq_withDensity hσ hlam hP hN,
    TauCeti.Probability.integral_withDensity_ofReal
      (measurable_accumMutualInfoPDFReal_finOne μ₀).aemeasurable
      (ae_of_all _ (accumMutualInfoPDFReal_finOne_nonneg hμ))]
  have hfull : ∫ x : ℝ, accumMutualInfoPDFReal_finOne μ₀ x • x ^ k =
      ∫ x in Set.Ioi (0 : ℝ), x ^ k * accumMutualInfoPDFReal_finOne μ₀ x := by
    have hmul : (fun x : ℝ ↦ accumMutualInfoPDFReal_finOne μ₀ x • x ^ k) =
        fun x ↦ x ^ k * accumMutualInfoPDFReal_finOne μ₀ x := by
      ext x; rw [smul_eq_mul, mul_comm]
    rw [hmul, ← integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) hint_eq]
    have hIio : (Set.Ioi (0 : ℝ))ᶜ =ᵐ[volume] Set.Iio 0 := by
      rw [Set.compl_Ioi]
      exact Iio_ae_eq_Iic.symm
    have h0 : ∫ x in (Set.Ioi (0 : ℝ))ᶜ, x ^ k * accumMutualInfoPDFReal_finOne μ₀ x = 0 := by
      rw [setIntegral_congr_set hIio]
      exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
        rw [accumMutualInfoPDFReal_finOne_of_neg μ₀ hx, mul_zero]
    rw [h0, add_zero]
  exact ⟨hint_eq.integrableOn, hfull⟩

end ExactFinOnePDF

/-! ### 2. Exact Density Ratio `ψ` and $L^2(\varphi)$ Integrability Dichotomy (`ζ < 2`, `2 ≤ ζ`) -/

section FinOneL2Criteria

/-- Exact density ratio `ψ(x) = f_{I_1^{IR}}(x) / φ(x)` for `x > 0` (`0` otherwise) in the `K = 1`
case of Eq. `\ref{eqn:relation_f_phi}`. -/
def finOnePsi {σ lam P noise : Fin 1 → ℝ} (x : ℝ) : ℝ :=
  if 0 < x then
    accumMutualInfoPDFReal_finOne (snrMean P noise σ 0) x /
      gammaBasisPDF (gammaShape σ lam P noise) (gammaScale σ lam P noise) x
  else 0

/-- Definitional unfolding of `finOnePsi`. -/
theorem finOnePsi_def (σ lam P noise : Fin 1 → ℝ) (x : ℝ) :
    finOnePsi (σ := σ) (lam := lam) (P := P) (noise := noise) x =
      if 0 < x then
        accumMutualInfoPDFReal_finOne (snrMean P noise σ 0) x /
          gammaBasisPDF (gammaShape σ lam P noise) (gammaScale σ lam P noise) x
      else 0 := by
  rfl

/-- Borel measurability of `finOnePsi`. -/
@[fun_prop]
theorem measurable_finOnePsi (σ lam P noise : Fin 1 → ℝ) :
    Measurable (finOnePsi (σ := σ) (lam := lam) (P := P) (noise := noise)) := by
  rw [show finOnePsi (σ := σ) (lam := lam) (P := P) (noise := noise) = fun x ↦
      if 0 < x then
        accumMutualInfoPDFReal_finOne (snrMean P noise σ 0) x /
          gammaBasisPDF (gammaShape σ lam P noise) (gammaScale σ lam P noise) x
      else 0 from rfl]
  exact Measurable.ite measurableSet_Ioi
    ((measurable_accumMutualInfoPDFReal_finOne _).div (measurable_gammaBasisPDF _ _))
    measurable_const

/-- Pointwise identity `φ(x) * finOnePsi(x) = f_{I_1^{IR}}(x)` for `0 < x`. -/
theorem gammaBasisPDF_mul_finOnePsi_eq {σ lam P noise : Fin 1 → ℝ} (hσ : ∀ k, 0 < σ k)
    (hlam : ∀ k, |lam k| < 1) (hP : ∀ k, 0 < P k) (hN : ∀ k, 0 < noise k) {x : ℝ}
    (hx : 0 < x) :
    gammaBasisPDF (gammaShape σ lam P noise) (gammaScale σ lam P noise) x *
        finOnePsi (σ := σ) (lam := lam) (P := P) (noise := noise) x =
      accumMutualInfoPDFReal_finOne (snrMean P noise σ 0) x := by
  have hζ := gammaShape_pos Nat.one_pos hσ hlam hP hN
  have hθ := gammaScale_pos Nat.one_pos hσ hlam hP hN
  have hφ : 0 < gammaBasisPDF (gammaShape σ lam P noise) (gammaScale σ lam P noise) x :=
    gammaBasisPDF_pos hζ hθ hx
  rw [finOnePsi_def, ite_eq_left hx, mul_div_cancel₀ _ hφ.ne']

/-- Exact `L¹` monomial moment matching for `finOnePsi` on `Set.Ioi 0`. -/
theorem accumMutualInfoMoment_finOne_eq_matched_psi {σ lam P noise : Fin 1 → ℝ}
    (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1) (hP : ∀ k, 0 < P k) (hN : ∀ k, 0 < noise k)
    (k : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ k * (gammaBasisPDF (gammaShape σ lam P noise)
        (gammaScale σ lam P noise) x *
        finOnePsi (σ := σ) (lam := lam) (P := P) (noise := noise) x)) (Set.Ioi 0) ∧
      accumMutualInfoMoment 1 σ lam P noise k =
        ∫ x in Set.Ioi (0 : ℝ), x ^ k * (gammaBasisPDF (gammaShape σ lam P noise)
          (gammaScale σ lam P noise) x *
          finOnePsi (σ := σ) (lam := lam) (P := P) (noise := noise) x) := by
  obtain ⟨hint, heq⟩ := accumMutualInfoMoment_finOne_eq_Ioi_pdf hσ hlam hP hN k
  have hcongr : ∀ x ∈ Set.Ioi (0 : ℝ),
      x ^ k * (gammaBasisPDF (gammaShape σ lam P noise) (gammaScale σ lam P noise) x *
        finOnePsi (σ := σ) (lam := lam) (P := P) (noise := noise) x) =
      x ^ k * accumMutualInfoPDFReal_finOne (snrMean P noise σ 0) x := fun x hx ↦ by
    rw [gammaBasisPDF_mul_finOnePsi_eq hσ hlam hP hN hx]
  exact ⟨hint.congr_fun (fun x hx ↦ (hcongr x hx).symm) measurableSet_Ioi,
    heq.trans (setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ (hcongr x hx).symm)⟩

private lemma finOne_sq_div_gammaBasisPDF_formula {σ lam P noise : Fin 1 → ℝ}
    (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1) (hP : ∀ k, 0 < P k) (hN : ∀ k, 0 < noise k)
    {x : ℝ} (hx : 0 < x) :
    let ζ := gammaShape σ lam P noise
    let θ := gammaScale σ lam P noise
    let μ₀ := snrMean P noise σ 0
    gammaBasisPDF ζ θ x * (finOnePsi (σ := σ) (lam := lam) (P := P) (noise := noise) x) ^ 2 =
      ((Real.log 2 / μ₀) ^ 2 * θ ^ ζ * Real.Gamma ζ) *
        (x ^ (1 - ζ) * (2 : ℝ) ^ (2 * x) * Real.exp (-2 * ((2 : ℝ) ^ x - 1) / μ₀ + x / θ)) := by
  let ζ := gammaShape σ lam P noise
  let θ := gammaScale σ lam P noise
  let μ₀ := snrMean P noise σ 0
  have hζ : 0 < ζ := gammaShape_pos Nat.one_pos hσ hlam hP hN
  have hθ : 0 < θ := gammaScale_pos Nat.one_pos hσ hlam hP hN
  have hμ : 0 < μ₀ := snrMean_pos hσ hP hN 0
  have h2x : ((2 : ℝ) ^ x) ^ 2 = (2 : ℝ) ^ (2 * x) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ x) 2, ← Real.rpow_mul two_pos.le]; ring_nf
  have hexp_num : (Real.exp (-((2 : ℝ) ^ x - 1) / μ₀)) ^ 2 =
      Real.exp (-2 * ((2 : ℝ) ^ x - 1) / μ₀) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hx_rpow : x ^ (1 - ζ) = (x ^ (ζ - 1))⁻¹ := by
    rw [← Real.rpow_neg hx.le]; congr 1; ring
  have hexp_sub : Real.exp (-2 * ((2 : ℝ) ^ x - 1) / μ₀ + x / θ) =
      Real.exp (-2 * ((2 : ℝ) ^ x - 1) / μ₀) / Real.exp (-x / θ) := by
    rw [← Real.exp_sub]; congr 1; ring
  have hx_ne : x ^ (ζ - 1) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  have he_ne : Real.exp (-x / θ) ≠ 0 := (Real.exp_pos _).ne'
  have hΓ_ne : Real.Gamma ζ ≠ 0 := (Real.Gamma_pos_of_pos hζ).ne'
  have hθ_ne : θ ^ ζ ≠ 0 := (Real.rpow_pos_of_pos hθ _).ne'
  change gammaBasisPDF ζ θ x *
      (finOnePsi (σ := σ) (lam := lam) (P := P) (noise := noise) x) ^ 2 =
    ((Real.log 2 / μ₀) ^ 2 * θ ^ ζ * Real.Gamma ζ) *
      (x ^ (1 - ζ) * (2 : ℝ) ^ (2 * x) * Real.exp (-2 * ((2 : ℝ) ^ x - 1) / μ₀ + x / θ))
  rw [sq, ← mul_assoc, gammaBasisPDF_mul_finOnePsi_eq hσ hlam hP hN hx, finOnePsi_def,
    ite_eq_left hx, accumMutualInfoPDFReal_finOne_of_nonneg _ hx.le,
    gammaBasisPDF_eq_of_nonneg hθ hx.le]
  change (Real.log 2 / μ₀ * 2 ^ x * Real.exp (-((2 : ℝ) ^ x - 1) / μ₀)) *
      (Real.log 2 / μ₀ * 2 ^ x * Real.exp (-((2 : ℝ) ^ x - 1) / μ₀) /
        (x ^ (ζ - 1) * Real.exp (-x / θ) / (θ ^ ζ * Real.Gamma ζ))) = _
  rw [mul_div_assoc', ← sq, mul_pow, mul_pow, h2x, hexp_num, hx_rpow, hexp_sub]
  field_simp [hx_ne, he_ne, hΓ_ne, hθ_ne, hμ.ne']

/-- Super-exponential tail integrability on `Set.Ioi 1`: for every valid `K = 1` channel,
`∫_1^∞ φ(x) ψ(x)² dx < ∞`. -/
theorem finOne_sq_div_gammaBasisPDF_integrableOn_Ioi_one {σ lam P noise : Fin 1 → ℝ}
    (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1) (hP : ∀ k, 0 < P k) (hN : ∀ k, 0 < noise k) :
    IntegrableOn (fun x : ℝ ↦ gammaBasisPDF (gammaShape σ lam P noise)
        (gammaScale σ lam P noise) x *
        (finOnePsi (σ := σ) (lam := lam) (P := P) (noise := noise) x) ^ 2) (Set.Ioi 1) := by
  let ζ := gammaShape σ lam P noise
  let θ := gammaScale σ lam P noise
  let μ₀ := snrMean P noise σ 0
  have hζ : 0 < ζ := gammaShape_pos Nat.one_pos hσ hlam hP hN
  have hθ : 0 < θ := gammaScale_pos Nat.one_pos hσ hlam hP hN
  have hμ : 0 < μ₀ := snrMean_pos hσ hP hN 0
  let C₀ : ℝ := (Real.log 2 / μ₀) ^ 2 * θ ^ ζ * Real.Gamma ζ
  let A : ℝ := 1 + 2 * Real.log 2 + θ⁻¹
  let B : ℝ := (Real.log 2) ^ 2 / μ₀
  let C : ℝ := C₀ * Real.exp ((A + 1) ^ 2 / (4 * B))
  have hC₀_nn : 0 ≤ C₀ := by
    dsimp only [C₀]; exact mul_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_pos_of_pos hθ _).le)
      (Real.Gamma_pos_of_pos hζ).le
  have hB_pos : 0 < B := div_pos (sq_pos_of_pos (Real.log_pos one_lt_two)) hμ
  have hmeas : Measurable (fun x : ℝ ↦ gammaBasisPDF ζ θ x *
      (finOnePsi (σ := σ) (lam := lam) (P := P) (noise := noise) x) ^ 2) :=
    (measurable_gammaBasisPDF ζ θ).mul ((measurable_finOnePsi σ lam P noise).pow_const 2)
  refine Integrable.mono' ((integrableOn_exp_neg_Ioi 1).const_mul C)
    hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx1 : (1 : ℝ) ≤ x := hx.le
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hnn : 0 ≤ gammaBasisPDF ζ θ x *
      (finOnePsi (σ := σ) (lam := lam) (P := P) (noise := noise) x) ^ 2 :=
    mul_nonneg (gammaBasisPDF_nonneg hζ hθ x) (sq_nonneg _)
  rw [Real.norm_of_nonneg hnn, finOne_sq_div_gammaBasisPDF_formula hσ hlam hP hN hx0]
  have hrpow : x ^ (1 - ζ) ≤ Real.exp x := by
    calc x ^ (1 - ζ) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ = x := Real.rpow_one x
      _ ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have h2_quad : (Real.log 2) ^ 2 / 2 * x ^ 2 ≤ (2 : ℝ) ^ x - 1 := by
    have hxlog_nn : 0 ≤ Real.log 2 * x := mul_nonneg (Real.log_pos one_lt_two).le hx0.le
    have hsum := Real.sum_le_exp_of_nonneg hxlog_nn 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hsum
    rw [← Real.rpow_def_of_pos two_pos x] at hsum
    nlinarith [mul_pow (Real.log 2) x 2]
  have hquad_bound : A * x - B * x ^ 2 ≤ (A + 1) ^ 2 / (4 * B) - x := by
    have hsq : 0 ≤ B * (x - (A + 1) / (2 * B)) ^ 2 := mul_nonneg hB_pos.le (sq_nonneg _)
    have hid : (A + 1) ^ 2 / (4 * B) - B * (x - (A + 1) / (2 * B)) ^ 2 =
        (A + 1) * x - B * x ^ 2 := by
      field_simp [hB_pos.ne']; ring
    linarith
  have hexp_le : (2 : ℝ) ^ (2 * x) * Real.exp (-2 * ((2 : ℝ) ^ x - 1) / μ₀ + x / θ) ≤
      Real.exp ((A + 1) ^ 2 / (4 * B) - 2 * x) := by
    rw [Real.rpow_def_of_pos two_pos (2 * x), ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h2_le : -2 * ((2 : ℝ) ^ x - 1) / μ₀ ≤ -B * x ^ 2 := by
      have hmul := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2_quad zero_le_two)
        hμ.le
      have hB_eq : 2 * ((Real.log 2) ^ 2 / 2 * x ^ 2) / μ₀ = B * x ^ 2 := by
        dsimp only [B]; ring
      have hneg_eq : -2 * ((2 : ℝ) ^ x - 1) / μ₀ = -(2 * ((2 : ℝ) ^ x - 1) / μ₀) := by ring
      linarith
    have hA_eq : Real.log 2 * (2 * x) + x / θ = (A - 1) * x := by
      dsimp only [A]; rw [div_eq_mul_inv]; ring
    linarith
  calc C₀ * (x ^ (1 - ζ) * (2 : ℝ) ^ (2 * x) * Real.exp (-2 * ((2 : ℝ) ^ x - 1) / μ₀ + x / θ))
      ≤ C₀ * (Real.exp x * Real.exp ((A + 1) ^ 2 / (4 * B) - 2 * x)) := by
        refine mul_le_mul_of_nonneg_left ?_ hC₀_nn
        rw [mul_assoc]
        exact mul_le_mul hrpow hexp_le
          (mul_nonneg (Real.rpow_pos_of_pos two_pos _).le (Real.exp_pos _).le)
          (Real.exp_pos _).le
    _ = C * Real.exp (-x) := by
        dsimp only [C]
        rw [← Real.exp_add, show x + ((A + 1) ^ 2 / (4 * B) - 2 * x) =
          (A + 1) ^ 2 / (4 * B) + (-x) by ring, Real.exp_add]
        ring

/-- Integrability of `φ(x) ψ(x)²` near the origin (`Set.Ioo 0 1`) whenever `ζ < 2`. -/
theorem finOne_sq_div_gammaBasisPDF_integrableOn_Ioo_one {σ lam P noise : Fin 1 → ℝ}
    (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1) (hP : ∀ k, 0 < P k) (hN : ∀ k, 0 < noise k)
    (hζ_lt : gammaShape σ lam P noise < 2) :
    IntegrableOn (fun x : ℝ ↦ gammaBasisPDF (gammaShape σ lam P noise)
        (gammaScale σ lam P noise) x *
        (finOnePsi (σ := σ) (lam := lam) (P := P) (noise := noise) x) ^ 2) (Set.Ioo 0 1) := by
  have hζ := gammaShape_pos Nat.one_pos hσ hlam hP hN
  have hθ := gammaScale_pos Nat.one_pos hσ hlam hP hN
  have hμ := snrMean_pos hσ hP hN 0
  let ζ := gammaShape σ lam P noise
  let θ := gammaScale σ lam P noise
  let μ₀ := snrMean P noise σ 0
  let C : ℝ := ((Real.log 2 / μ₀) ^ 2 * θ ^ ζ * Real.Gamma ζ) * (4 * Real.exp θ⁻¹)
  have hC_nn : 0 ≤ C := by
    dsimp only [C]; positivity
  have hrpow_int : IntegrableOn (fun x : ℝ ↦ x ^ (1 - ζ)) (Set.Ioo 0 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)
  have hmeas : Measurable (fun x : ℝ ↦ gammaBasisPDF ζ θ x *
      (finOnePsi (σ := σ) (lam := lam) (P := P) (noise := noise) x) ^ 2) :=
    (measurable_gammaBasisPDF ζ θ).mul ((measurable_finOnePsi σ lam P noise).pow_const 2)
  refine Integrable.mono' (hrpow_int.const_mul C) hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hnn : 0 ≤ gammaBasisPDF ζ θ x *
      (finOnePsi (σ := σ) (lam := lam) (P := P) (noise := noise) x) ^ 2 :=
    mul_nonneg (gammaBasisPDF_nonneg hζ hθ x) (sq_nonneg _)
  rw [Real.norm_of_nonneg hnn, finOne_sq_div_gammaBasisPDF_formula hσ hlam hP hN hx.1]
  have h2x_le : (2 : ℝ) ^ (2 * x) ≤ 4 := by
    calc (2 : ℝ) ^ (2 * x) ≤ (2 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [hx.2])
      _ = 4 := by norm_num
  have hexp_le : Real.exp (-2 * ((2 : ℝ) ^ x - 1) / μ₀ + x / θ) ≤ Real.exp θ⁻¹ := by
    refine Real.exp_le_exp.mpr ?_
    have h2x_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ x := Real.one_le_rpow one_le_two hx.1.le
    have h1 : -2 * ((2 : ℝ) ^ x - 1) / μ₀ ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith))
        hμ.le
    have h2 : x / θ ≤ 1 / θ := div_le_div_of_nonneg_right hx.2.le hθ.le
    rw [← one_div]; linarith
  calc ((Real.log 2 / μ₀) ^ 2 * θ ^ ζ * Real.Gamma ζ) *
        (x ^ (1 - ζ) * (2 : ℝ) ^ (2 * x) * Real.exp (-2 * ((2 : ℝ) ^ x - 1) / μ₀ + x / θ))
      ≤ ((Real.log 2 / μ₀) ^ 2 * θ ^ ζ * Real.Gamma ζ) *
          (x ^ (1 - ζ) * (4 * Real.exp θ⁻¹)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul h2x_le hexp_le (Real.exp_pos _).le (by norm_num))
          (Real.rpow_pos_of_pos hx.1 _).le
    _ = C * x ^ (1 - ζ) := by dsimp only [C]; ring

/-- Full half-line square integrability `∫_0^∞ φ(x) ψ(x)² dx < ∞` for `K = 1` whenever
`gammaShape < 2`. -/
theorem finOne_psi_sq_integrableOn_of_lt_two {σ lam P noise : Fin 1 → ℝ}
    (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1) (hP : ∀ k, 0 < P k) (hN : ∀ k, 0 < noise k)
    (hζ_lt : gammaShape σ lam P noise < 2) :
    IntegrableOn (fun x : ℝ ↦ gammaBasisPDF (gammaShape σ lam P noise)
        (gammaScale σ lam P noise) x *
        (finOnePsi (σ := σ) (lam := lam) (P := P) (noise := noise) x) ^ 2) (Set.Ioi 0) := by
  have h1 := finOne_sq_div_gammaBasisPDF_integrableOn_Ioo_one hσ hlam hP hN hζ_lt
  have h2 := finOne_sq_div_gammaBasisPDF_integrableOn_Ioi_one hσ hlam hP hN
  have huni : Set.Ioi (0 : ℝ) = (Set.Ioo 0 1 ∪ {1}) ∪ Set.Ioi 1 := by
    ext x
    simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_singleton_iff]
    constructor
    · intro hx; rcases lt_trichotomy x 1 with hlt | rfl | hgt
      · exact Or.inl (Or.inl ⟨hx, hlt⟩)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr hgt
    · rintro ((⟨hx, _⟩ | rfl) | hgt)
      · exact hx
      · exact zero_lt_one
      · exact zero_lt_one.trans hgt
  rw [huni]
  exact (h1.union (integrableOn_singleton (hx := by simp))).union h2

/-- Boundary failure at the origin: for any valid `K = 1` channel with `2 ≤ gammaShape`,
`φ(x) * ψ(x)²` fails to be integrable on `Set.Ioi 0` (Eq. `\ref{eqn:def_cons_c}`). -/
theorem not_integrableOn_finOne_sq_div_gammaBasisPDF_of_two_le {σ lam P noise : Fin 1 → ℝ}
    (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1) (hP : ∀ k, 0 < P k) (hN : ∀ k, 0 < noise k)
    (hζ_ge : 2 ≤ gammaShape σ lam P noise) :
    ¬ IntegrableOn (fun x : ℝ ↦ gammaBasisPDF (gammaShape σ lam P noise)
        (gammaScale σ lam P noise) x *
        (finOnePsi (σ := σ) (lam := lam) (P := P) (noise := noise) x) ^ 2) (Set.Ioi 0) := by
  intro hint
  have hζ := gammaShape_pos Nat.one_pos hσ hlam hP hN
  have hθ := gammaScale_pos Nat.one_pos hσ hlam hP hN
  have hμ := snrMean_pos hσ hP hN 0
  let ζ := gammaShape σ lam P noise
  let θ := gammaScale σ lam P noise
  let μ₀ := snrMean P noise σ 0
  let c : ℝ := (Real.log 2 / μ₀) ^ 2 * θ ^ ζ * Real.Gamma ζ * Real.exp (-2 / μ₀)
  have hc_pos : 0 < c := by
    dsimp only [c]
    exact mul_pos (mul_pos (mul_pos (sq_pos_of_pos (div_pos (Real.log_pos one_lt_two) hμ))
      (Real.rpow_pos_of_pos hθ _)) (Real.Gamma_pos_of_pos hζ)) (Real.exp_pos _)
  have hint_Ioo : IntegrableOn (fun x : ℝ ↦ gammaBasisPDF ζ θ x *
      (finOnePsi (σ := σ) (lam := lam) (P := P) (noise := noise) x) ^ 2) (Set.Ioo 0 1) :=
    hint.mono_set (fun _ hx ↦ hx.1)
  have hrpow_int : IntegrableOn (fun x : ℝ ↦ x ^ (1 - ζ)) (Set.Ioo 0 1) := by
    refine Integrable.mono' (hint_Ioo.const_mul c⁻¹)
      (measurable_id.pow_const (1 - ζ)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx0 : 0 < x := hx.1
    rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos hx0 _).le,
      finOne_sq_div_gammaBasisPDF_formula hσ hlam hP hN hx0]
    have h2x_ge1 : 1 ≤ (2 : ℝ) ^ (2 * x) := Real.one_le_rpow one_le_two (by linarith)
    have hexp_ge : Real.exp (-2 / μ₀) ≤ Real.exp (-2 * ((2 : ℝ) ^ x - 1) / μ₀ + x / θ) := by
      refine Real.exp_le_exp.mpr ?_
      have h2x_le2 : (2 : ℝ) ^ x ≤ 2 := by
        calc (2 : ℝ) ^ x ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le one_le_two hx.2.le
          _ = 2 := Real.rpow_one 2
      have h1 : -2 / μ₀ ≤ -2 * ((2 : ℝ) ^ x - 1) / μ₀ :=
        div_le_div_of_nonneg_right (by linarith) hμ.le
      have h2 : 0 ≤ x / θ := div_nonneg hx0.le hθ.le
      linarith
    have hlo : c * x ^ (1 - ζ) ≤ ((Real.log 2 / μ₀) ^ 2 * θ ^ ζ * Real.Gamma ζ) *
        (x ^ (1 - ζ) * (2 : ℝ) ^ (2 * x) * Real.exp (-2 * ((2 : ℝ) ^ x - 1) / μ₀ + x / θ)) := by
      have hid : c * x ^ (1 - ζ) = ((Real.log 2 / μ₀) ^ 2 * θ ^ ζ * Real.Gamma ζ) *
          (x ^ (1 - ζ) * 1 * Real.exp (-2 / μ₀)) := by dsimp only [c]; ring
      rw [hid]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left h2x_ge1 (Real.rpow_pos_of_pos hx0 _).le)
        hexp_ge (Real.exp_pos _).le
        (mul_nonneg (Real.rpow_pos_of_pos hx0 _).le (by positivity))
    calc x ^ (1 - ζ) = c⁻¹ * (c * x ^ (1 - ζ)) := by field_simp [hc_pos.ne']
      _ ≤ c⁻¹ * _ := mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hc_pos.le)
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one] at hrpow_int
  linarith

end FinOneL2Criteria

/-! ### 3. Concrete Non-Vacuity Witness (`μ₀ = 1/20`) and High-SNR Boundary (`μ₀ = 2¹⁰⁰`) -/

section NonVacuityWitness

private lemma log_one_add_le_id {u : ℝ} (hu : 0 ≤ u) : Real.log (1 + u) ≤ u := by
  linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + u)]

private lemma sub_half_sq_le_log_one_add {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 2 / 2 ≤ Real.log (1 + u) := by
  let f : ℝ → ℝ := fun t ↦ Real.log (1 + t) - (t - t ^ 2 / 2)
  have hf_deriv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt f ((1 + t)⁻¹ - (1 - t)) t := fun t ht ↦ by
    have ht1 : 1 + t ≠ 0 := by linarith [Set.mem_Ici.mp ht]
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by
      simpa using (hasDerivAt_id t).const_add (1 : ℝ)
    have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 + t)⁻¹ t := by
      simpa using h1.log ht1
    have hpoly : HasDerivAt (fun s : ℝ ↦ s - s ^ 2 / 2) (1 - t) t := by
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
        convert (hasDerivAt_pow 2 t).div_const (2 : ℝ) using 1
        simp
      exact (hasDerivAt_id t).sub hsq
    exact hlog.sub hpoly
  have hf_mono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · intro t ht
      exact (hf_deriv t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hf_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht0 : 0 < t := ht
      rw [(hf_deriv t ht0.le).deriv]
      have h1t : 0 < 1 + t := by linarith
      rw [show (1 + t)⁻¹ - (1 - t) = t ^ 2 / (1 + t) by field_simp [h1t.ne']; ring]
      exact div_nonneg (sq_nonneg _) h1t.le
  have h0 : f 0 ≤ f u := hf_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
  dsimp only [f] at h0
  norm_num at h0
  linarith

private lemma sq_sub_cube_le_log_one_add_sq {u : ℝ} (hu : 0 ≤ u) :
    u ^ 2 - u ^ 3 ≤ (Real.log (1 + u)) ^ 2 := by
  rcases le_or_gt u 1 with hu1 | hu1
  · have hlin : 0 ≤ u - u ^ 2 / 2 := by nlinarith
    have hlog := sub_half_sq_le_log_one_add hu
    have hsq : (u - u ^ 2 / 2) ^ 2 ≤ (Real.log (1 + u)) ^ 2 :=
      pow_le_pow_left₀ hlin hlog 2
    have h4 : 0 ≤ u ^ 4 / 4 := by positivity
    linarith [show (u - u ^ 2 / 2) ^ 2 = u ^ 2 - u ^ 3 + u ^ 4 / 4 by ring]
  · have hneg : u ^ 2 - u ^ 3 ≤ 0 := by nlinarith [sq_nonneg u]
    exact hneg.trans (sq_nonneg _)

private lemma integrableOn_exp_neg_mul_pow (n : ℕ) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (-y) * y ^ n) (Set.Ioi 0) ∧
      ∫ y in Set.Ioi (0 : ℝ), Real.exp (-y) * y ^ n = (n.factorial : ℝ) := by
  have hi := TauCeti.Probability.integrable_pow_expMeasure one_pos n
  rw [TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi one_pos] at hi
  have hv := TauCeti.Probability.integral_pow_expMeasure one_pos n
  rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi one_pos] at hv
  have heq : (fun y : ℝ ↦ ((1 : ℝ) * Real.exp (-(1 * y))) • y ^ n) =
      fun y ↦ Real.exp (-y) * y ^ n := by
    ext y; simp [smul_eq_mul]
  rw [heq] at hi hv
  exact ⟨hi, by simpa using hv⟩

/-- Any valid `K = 1` channel with `snrMean P noise σ 0 < 1 / 12` satisfies `gammaShape < 2`. -/
theorem gammaShape_lt_two_of_finOne_lt {σ lam P noise : Fin 1 → ℝ} (hσ : ∀ k, 0 < σ k)
    (hlam : ∀ k, |lam k| < 1) (hP : ∀ k, 0 < P k) (hN : ∀ k, 0 < noise k)
    (hμ : snrMean P noise σ 0 < 1 / 12) :
    gammaShape σ lam P noise < 2 := by
  let μ₀ := snrMean P noise σ 0
  have hμ_lt : μ₀ < 1 / 12 := hμ
  have hμ_pos : 0 < μ₀ := snrMean_pos hσ hP hN 0
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hm1_eq : accumMutualInfoMoment 1 σ lam P noise 1 =
      (Real.log 2)⁻¹ * ∫ y in Set.Ioi (0 : ℝ), Real.exp (-y) * Real.log (1 + μ₀ * y) := by
    rw [accumMutualInfoMoment_finOne_eq_integral_exp hσ hlam hP hN 1]
    simp_rw [pow_one, Real.logb, div_eq_inv_mul, ← mul_assoc, mul_comm (Real.exp _) (Real.log 2)⁻¹]
    simp_rw [mul_assoc]
    rw [integral_const_mul]
  have hm2_eq : accumMutualInfoMoment 1 σ lam P noise 2 =
      ((Real.log 2)⁻¹) ^ 2 *
        ∫ y in Set.Ioi (0 : ℝ), Real.exp (-y) * (Real.log (1 + μ₀ * y)) ^ 2 := by
    rw [accumMutualInfoMoment_finOne_eq_integral_exp hσ hlam hP hN 2]
    simp_rw [Real.logb, div_eq_inv_mul, mul_pow, ← mul_assoc,
      mul_comm (Real.exp _) (((Real.log 2)⁻¹) ^ 2), mul_assoc]
    rw [integral_const_mul]
  have hmeas_log : Measurable fun y : ℝ ↦ Real.exp (-y) * Real.log (1 + μ₀ * y) :=
    (Real.measurable_exp.comp measurable_neg).mul
      (Real.measurable_log.comp (measurable_const.add (measurable_const.mul measurable_id)))
  have hm1_int : IntegrableOn (fun y : ℝ ↦ Real.exp (-y) * Real.log (1 + μ₀ * y)) (Set.Ioi 0) := by
    refine Integrable.mono' ((integrableOn_exp_neg_mul_pow 1).1.const_mul μ₀)
      hmeas_log.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
    have hnn : 0 ≤ Real.log (1 + μ₀ * y) := Real.log_nonneg (by nlinarith)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hnn), pow_one]
    calc Real.exp (-y) * Real.log (1 + μ₀ * y)
        ≤ Real.exp (-y) * (μ₀ * y) :=
          mul_le_mul_of_nonneg_left (log_one_add_le_id (mul_nonneg hμ_pos.le hy.le))
            (Real.exp_pos _).le
      _ = μ₀ * (Real.exp (-y) * y) := by ring
  have hm2_int :
      IntegrableOn (fun y : ℝ ↦ Real.exp (-y) * (Real.log (1 + μ₀ * y)) ^ 2) (Set.Ioi 0) := by
    refine Integrable.mono' ((integrableOn_exp_neg_mul_pow 2).1.const_mul (μ₀ ^ 2))
      ((Real.measurable_exp.comp measurable_neg).mul
        ((Real.measurable_log.comp (measurable_const.add
          (measurable_const.mul measurable_id))).pow_const 2)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
    have hnn : 0 ≤ Real.log (1 + μ₀ * y) := Real.log_nonneg (by nlinarith)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
    have hsq : (Real.log (1 + μ₀ * y)) ^ 2 ≤ (μ₀ * y) ^ 2 :=
      pow_le_pow_left₀ hnn (log_one_add_le_id (mul_nonneg hμ_pos.le hy.le)) 2
    calc Real.exp (-y) * (Real.log (1 + μ₀ * y)) ^ 2
        ≤ Real.exp (-y) * (μ₀ * y) ^ 2 := mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le
      _ = μ₀ ^ 2 * (Real.exp (-y) * y ^ 2) := by ring
  let L₁ := ∫ y in Set.Ioi (0 : ℝ), Real.exp (-y) * Real.log (1 + μ₀ * y)
  let L₂ := ∫ y in Set.Ioi (0 : ℝ), Real.exp (-y) * (Real.log (1 + μ₀ * y)) ^ 2
  have hL1_nn : 0 ≤ L₁ := setIntegral_nonneg measurableSet_Ioi fun y hy ↦
    mul_nonneg (Real.exp_pos _).le (Real.log_nonneg (by nlinarith [Set.mem_Ioi.mp hy]))
  have hL1_le : L₁ ≤ μ₀ := by
    have hmono : L₁ ≤ ∫ y in Set.Ioi (0 : ℝ), μ₀ * (Real.exp (-y) * y ^ 1) := by
      refine setIntegral_mono_on hm1_int ((integrableOn_exp_neg_mul_pow 1).1.const_mul μ₀)
        measurableSet_Ioi fun y hy ↦ ?_
      rw [pow_one]
      calc Real.exp (-y) * Real.log (1 + μ₀ * y)
          ≤ Real.exp (-y) * (μ₀ * y) :=
            mul_le_mul_of_nonneg_left (log_one_add_le_id (mul_nonneg hμ_pos.le hy.le))
              (Real.exp_pos _).le
        _ = μ₀ * (Real.exp (-y) * y) := by ring
    rw [integral_const_mul, (integrableOn_exp_neg_mul_pow 1).2,
      Nat.factorial_one, Nat.cast_one, mul_one] at hmono
    exact hmono
  have hL2_ge : 2 * μ₀ ^ 2 - 6 * μ₀ ^ 3 ≤ L₂ := by
    have hsub_int : IntegrableOn
        (fun y : ℝ ↦ μ₀ ^ 2 * (Real.exp (-y) * y ^ 2) - μ₀ ^ 3 * (Real.exp (-y) * y ^ 3))
        (Set.Ioi 0) :=
      ((integrableOn_exp_neg_mul_pow 2).1.const_mul (μ₀ ^ 2)).sub
        ((integrableOn_exp_neg_mul_pow 3).1.const_mul (μ₀ ^ 3))
    have hmono :
        ∫ y in Set.Ioi (0 : ℝ),
            (μ₀ ^ 2 * (Real.exp (-y) * y ^ 2) - μ₀ ^ 3 * (Real.exp (-y) * y ^ 3)) ≤ L₂ := by
      refine setIntegral_mono_on hsub_int hm2_int measurableSet_Ioi fun y hy ↦ ?_
      have hid : μ₀ ^ 2 * (Real.exp (-y) * y ^ 2) - μ₀ ^ 3 * (Real.exp (-y) * y ^ 3) =
          Real.exp (-y) * ((μ₀ * y) ^ 2 - (μ₀ * y) ^ 3) := by ring
      rw [hid]
      exact mul_le_mul_of_nonneg_left (sq_sub_cube_le_log_one_add_sq (mul_nonneg hμ_pos.le hy.le))
        (Real.exp_pos _).le
    rw [integral_sub ((integrableOn_exp_neg_mul_pow 2).1.const_mul _)
        ((integrableOn_exp_neg_mul_pow 3).1.const_mul _),
      integral_const_mul, integral_const_mul,
      (integrableOn_exp_neg_mul_pow 2).2, (integrableOn_exp_neg_mul_pow 3).2] at hmono
    norm_num [Nat.factorial] at hmono
    linarith
  have hL1_L2 : 3 * L₁ ^ 2 < 2 * L₂ := by
    have hL1_sq : L₁ ^ 2 ≤ μ₀ ^ 2 := pow_le_pow_left₀ hL1_nn hL1_le 2
    have hgap : 12 * μ₀ ^ 3 < μ₀ ^ 2 := by nlinarith [sq_pos_of_pos hμ_pos]
    linarith
  have hm_ineq : 3 * (accumMutualInfoMoment 1 σ lam P noise 1) ^ 2 <
      2 * accumMutualInfoMoment 1 σ lam P noise 2 := by
    rw [hm1_eq, hm2_eq, mul_pow]
    change 3 * (((Real.log 2)⁻¹) ^ 2 * L₁ ^ 2) < 2 * (((Real.log 2)⁻¹) ^ 2 * L₂)
    have hinv_sq : 0 < ((Real.log 2)⁻¹) ^ 2 := sq_pos_of_pos (inv_pos.mpr hlog2)
    have hmul := mul_lt_mul_of_pos_left hL1_L2 hinv_sq
    linarith
  rw [gammaShape_def]
  have hvar : 0 < accumMutualInfoMoment 1 σ lam P noise 2 -
      (accumMutualInfoMoment 1 σ lam P noise 1) ^ 2 :=
    accumMutualInfo_variance_pos Nat.one_pos hσ hlam hP hN
  rw [div_lt_iff₀ hvar]
  linarith

/-- Concrete `K = 1` channel witness scale vector `σ = ![1 / 2]`. -/
def witnessSigma : Fin 1 → ℝ := ![1 / 2]

/-- Concrete `K = 1` channel witness correlation vector `lam = ![0]`. -/
def witnessLam : Fin 1 → ℝ := ![0]

/-- Concrete `K = 1` channel witness transmit power vector `P = ![1 / 10]`. -/
def witnessP : Fin 1 → ℝ := ![1 / 10]

/-- Concrete `K = 1` channel witness noise variance vector `noise = ![1]`. -/
def witnessNoise : Fin 1 → ℝ := ![1]

/-- Validity of the concrete witness parameters `(witnessSigma, witnessLam, witnessP, witnessNoise)`
with `snrMean = 1 / 20 < 1 / 12`. -/
theorem witness_params_valid :
    (∀ k, 0 < witnessSigma k) ∧ (∀ k, |witnessLam k| < 1) ∧
      (∀ k, 0 < witnessP k) ∧ (∀ k, 0 < witnessNoise k) ∧
      snrMean witnessP witnessNoise witnessSigma 0 = 1 / 20 := by
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, ?_⟩
  · fin_cases k; simp [witnessSigma]
  · fin_cases k; simp [witnessLam]
  · fin_cases k; simp [witnessP]
  · fin_cases k; simp [witnessNoise]
  · simp [snrMean_apply, witnessSigma, witnessP, witnessNoise]; norm_num

/-- Exact density ratio `ψ = f_{I_1^{IR}} / φ` for the `μ₀ = 1 / 20` non-vacuity witness. -/
def witnessPsi : ℝ → ℝ :=
  finOnePsi (σ := witnessSigma) (lam := witnessLam) (P := witnessP) (noise := witnessNoise)

/-- Definitional unfolding of `witnessPsi`. -/
theorem witnessPsi_def (x : ℝ) :
    witnessPsi x =
      finOnePsi (σ := witnessSigma) (lam := witnessLam) (P := witnessP) (noise := witnessNoise)
        x := by
  rfl

/-- `witnessPsi` belongs to `L²(φ)`: `∫_0^∞ φ(x) witnessPsi(x)² dx < ∞` at `μ₀ = 1 / 20`. -/
theorem witness_psi_sq_integrableOn :
    IntegrableOn (fun x : ℝ ↦
      gammaBasisPDF (gammaShape witnessSigma witnessLam witnessP witnessNoise)
        (gammaScale witnessSigma witnessLam witnessP witnessNoise) x *
        witnessPsi x ^ 2) (Set.Ioi 0) := by
  obtain ⟨hσ, hlam, hP, hN, hμ⟩ := witness_params_valid
  have hζ_lt : gammaShape witnessSigma witnessLam witnessP witnessNoise < 2 :=
    gammaShape_lt_two_of_finOne_lt hσ hlam hP hN (by linarith)
  simpa only [witnessPsi_def] using finOne_psi_sq_integrableOn_of_lt_two hσ hlam hP hN hζ_lt

/-- **Joint Non-Vacuity Theorem**: on the concrete valid `K = 1` HARQ-IR channel
`(witnessSigma, witnessLam, witnessP, witnessNoise)` (`μ₀ = 1 / 20`), all hypotheses of
`HasPositivePolyWeight`, `IsOrthoPolyBasisOn`, Property 1 (`optimalPoly_unique_and_minMSE_eq`),
`minMSE_eq`, and `gammaMseReduction_eq_mseReduction` are jointly inhabited for every `N : ℕ`. -/
theorem witness_minMSE_and_property1_inhabited (N : ℕ) :
    let ζ := gammaShape witnessSigma witnessLam witnessP witnessNoise
    let θ := gammaScale witnessSigma witnessLam witnessP witnessNoise
    let φ := gammaBasisPDF ζ θ
    let P_poly := gammaOrthoPoly ζ θ
    let D := gammaOrthoNormSq ζ θ
    let M := accumMutualInfoMoment 1 witnessSigma witnessLam witnessP witnessNoise
    HasPositivePolyWeight φ ∧
    IsOrthoPolyBasisOn
      (volume.withDensity fun x ↦ ENNReal.ofReal (if 0 < x then φ x else 0)) N P_poly D ∧
    (∀ k : ℕ, IntegrableOn (fun x ↦ x ^ k * (φ x * witnessPsi x)) (Set.Ioi 0)) ∧
    (∀ k : ℕ, M k = ∫ x in Set.Ioi (0 : ℝ), x ^ k * (φ x * witnessPsi x)) ∧
    IntegrableOn (fun x ↦ φ x * witnessPsi x ^ 2) (Set.Ioi 0) ∧
    (∀ {μ₂ : Measure ℝ} {P₂ : ℕ → ℝ[X]} {D₂ : ℕ → ℝ},
      IsOrthoPolyBasisOn μ₂ N P₂ D₂ →
      let η₁ := kktOptimalEta φ P_poly M N
      let η₂ := kktOptimalEta φ P₂ M N
      ∑ i : Fin (N + 1), η₁ i • P_poly i.1 = ∑ i : Fin (N + 1), η₂ i • P₂ i.1 ∧
        minMSE φ P_poly witnessPsi M N = minMSE φ P₂ witnessPsi M N) ∧
    minMSE φ P_poly witnessPsi M N =
      (∫ x in Set.Ioi (0 : ℝ), φ x * witnessPsi x ^ 2) -
        ∑ n ∈ Finset.range (N + 1),
          (D n)⁻¹ * (∑ k ∈ Finset.range (n + 1), (P_poly n).coeff k * M k) ^ 2 ∧
    gammaMseReduction witnessSigma witnessLam witnessP witnessNoise N =
      mseReduction φ P_poly witnessPsi M N := by
  obtain ⟨hσ, hlam, hP, hN, _⟩ := witness_params_valid
  have hζ := gammaShape_pos Nat.one_pos hσ hlam hP hN
  have hθ := gammaScale_pos Nat.one_pos hσ hlam hP hN
  have hφ := hasPositivePolyWeight_gammaBasisPDF hζ hθ
  have hO := isMonicOrthogonalOn_gammaOrthoPoly hζ hθ
  have hB : IsOrthoPolyBasisOn (volume.withDensity fun x ↦ ENNReal.ofReal
      (if 0 < x then gammaBasisPDF (gammaShape witnessSigma witnessLam witnessP witnessNoise)
        (gammaScale witnessSigma witnessLam witnessP witnessNoise) x else 0)) N
      (gammaOrthoPoly (gammaShape witnessSigma witnessLam witnessP witnessNoise)
        (gammaScale witnessSigma witnessLam witnessP witnessNoise))
      (gammaOrthoNormSq (gammaShape witnessSigma witnessLam witnessP witnessNoise)
        (gammaScale witnessSigma witnessLam witnessP witnessNoise)) :=
    isOrthoPolyBasisOn_withDensity N (fun x _ ↦ gammaBasisPDF_nonneg hζ hθ x) hO
  have hM_int : ∀ k : ℕ, IntegrableOn (fun x ↦ x ^ k *
      (gammaBasisPDF (gammaShape witnessSigma witnessLam witnessP witnessNoise)
        (gammaScale witnessSigma witnessLam witnessP witnessNoise) x * witnessPsi x))
      (Set.Ioi 0) :=
    fun k ↦ (accumMutualInfoMoment_finOne_eq_matched_psi hσ hlam hP hN k).1
  have hM_eq : ∀ k : ℕ, accumMutualInfoMoment 1 witnessSigma witnessLam witnessP witnessNoise k =
      ∫ x in Set.Ioi (0 : ℝ), x ^ k *
        (gammaBasisPDF (gammaShape witnessSigma witnessLam witnessP witnessNoise)
          (gammaScale witnessSigma witnessLam witnessP witnessNoise) x * witnessPsi x) :=
    fun k ↦ (accumMutualInfoMoment_finOne_eq_matched_psi hσ hlam hP hN k).2
  have hψ2 := witness_psi_sq_integrableOn
  refine ⟨hφ, hB, hM_int, hM_eq, hψ2, ?_, ?_, ?_⟩
  · intro μ₂ P₂ D₂ hB₂
    obtain ⟨hpoly, _, hmse⟩ :=
      optimalPoly_unique_and_minMSE_eq hφ hB hB₂ hM_int hM_eq hψ2
    exact ⟨hpoly, by simpa only [minMSE_def] using hmse⟩
  · exact minMSE_eq hφ N hO (accumMutualInfoMoment_zero hσ hlam hP hN) hM_int hM_eq hψ2
  · exact gammaMseReduction_eq_mseReduction Nat.one_pos hσ hlam hP hN N hM_int hM_eq hψ2

/-- Explicit high-SNR boundary witness (`μ₀ = 2¹⁰⁰`): there exist valid `K = 1` channel
parameters satisfying `2 ≤ gammaShape σ lam P noise`, proving that the origin `L²(φ)` failure
theorem `not_integrableOn_finOne_sq_div_gammaBasisPDF_of_two_le` is non-vacuously inhabited. -/
theorem exists_finOne_two_le_gammaShape :
    ∃ σ lam P noise : Fin 1 → ℝ,
      (∀ k, 0 < σ k) ∧ (∀ k, |lam k| < 1) ∧ (∀ k, 0 < P k) ∧ (∀ k, 0 < noise k) ∧
      2 ≤ gammaShape σ lam P noise := by
  let σ : Fin 1 → ℝ := ![2 ^ 49]
  let lam : Fin 1 → ℝ := ![0]
  let P : Fin 1 → ℝ := ![2]
  let noise : Fin 1 → ℝ := ![1]
  have hσ : ∀ k, 0 < σ k := fun k ↦ by fin_cases k; dsimp [σ]; positivity
  have hlam : ∀ k, |lam k| < 1 := fun k ↦ by fin_cases k; simp [lam]
  have hP : ∀ k, 0 < P k := fun k ↦ by fin_cases k; simp [P]
  have hN : ∀ k, 0 < noise k := fun k ↦ by fin_cases k; simp [noise]
  refine ⟨σ, lam, P, noise, hσ, hlam, hP, hN, ?_⟩
  have hμ0 : snrMean P noise σ 0 = (2 : ℝ) ^ 100 := by
    simp only [snrMean_apply, σ, P, noise, Matrix.cons_val_zero]
    norm_num
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hm1_eq : accumMutualInfoMoment 1 σ lam P noise 1 =
      (Real.log 2)⁻¹ * ∫ y in Set.Ioi (0 : ℝ), Real.exp (-y) * Real.log (1 + 2 ^ 100 * y) := by
    rw [accumMutualInfoMoment_finOne_eq_integral_exp hσ hlam hP hN 1, hμ0]
    simp_rw [pow_one, Real.logb, div_eq_inv_mul, ← mul_assoc, mul_comm (Real.exp _) (Real.log 2)⁻¹,
      mul_assoc]
    rw [integral_const_mul]
  have hm2_eq : accumMutualInfoMoment 1 σ lam P noise 2 =
      ((Real.log 2)⁻¹) ^ 2 *
        ∫ y in Set.Ioi (0 : ℝ), Real.exp (-y) * (Real.log (1 + 2 ^ 100 * y)) ^ 2 := by
    rw [accumMutualInfoMoment_finOne_eq_integral_exp hσ hlam hP hN 2, hμ0]
    simp_rw [Real.logb, div_eq_inv_mul, mul_pow, ← mul_assoc,
      mul_comm (Real.exp _) (((Real.log 2)⁻¹) ^ 2), mul_assoc]
    rw [integral_const_mul]
  have hmeas_log : Measurable fun y : ℝ ↦ Real.exp (-y) * Real.log (1 + 2 ^ 100 * y) :=
    (Real.measurable_exp.comp measurable_neg).mul
      (Real.measurable_log.comp (measurable_const.add (measurable_const.mul measurable_id)))
  have hm1_int : IntegrableOn (fun y : ℝ ↦ Real.exp (-y) * Real.log (1 + 2 ^ 100 * y))
      (Set.Ioi 0) := by
    refine Integrable.mono' ((integrableOn_exp_neg_mul_pow 1).1.const_mul (2 ^ 100))
      hmeas_log.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
    have hnn : 0 ≤ Real.log (1 + 2 ^ 100 * y) :=
      Real.log_nonneg (le_add_of_nonneg_right (mul_nonneg (by positivity) hy.le))
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hnn), pow_one]
    calc Real.exp (-y) * Real.log (1 + 2 ^ 100 * y)
        ≤ Real.exp (-y) * (2 ^ 100 * y) :=
          mul_le_mul_of_nonneg_left (log_one_add_le_id (mul_nonneg (by positivity) hy.le))
            (Real.exp_pos _).le
      _ = 2 ^ 100 * (Real.exp (-y) * y) := by ring
  have hm2_int : IntegrableOn (fun y : ℝ ↦ Real.exp (-y) * (Real.log (1 + 2 ^ 100 * y)) ^ 2)
      (Set.Ioi 0) := by
    refine Integrable.mono' ((integrableOn_exp_neg_mul_pow 2).1.const_mul ((2 ^ 100) ^ 2))
      ((Real.measurable_exp.comp measurable_neg).mul
        ((Real.measurable_log.comp (measurable_const.add
          (measurable_const.mul measurable_id))).pow_const 2)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
    have hnn : 0 ≤ Real.log (1 + 2 ^ 100 * y) :=
      Real.log_nonneg (le_add_of_nonneg_right (mul_nonneg (by positivity) hy.le))
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
    have hsq : (Real.log (1 + 2 ^ 100 * y)) ^ 2 ≤ (2 ^ 100 * y) ^ 2 :=
      pow_le_pow_left₀ hnn (log_one_add_le_id (mul_nonneg (by positivity) hy.le)) 2
    calc Real.exp (-y) * (Real.log (1 + 2 ^ 100 * y)) ^ 2
        ≤ Real.exp (-y) * (2 ^ 100 * y) ^ 2 := mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le
      _ = (2 ^ 100) ^ 2 * (Real.exp (-y) * y ^ 2) := by ring
  let L₁ := ∫ y in Set.Ioi (0 : ℝ), Real.exp (-y) * Real.log (1 + 2 ^ 100 * y)
  let L₂ := ∫ y in Set.Ioi (0 : ℝ), Real.exp (-y) * (Real.log (1 + 2 ^ 100 * y)) ^ 2
  have hL1_ge : 90 * Real.log 2 ≤ L₁ := by
    let a : ℝ := 1 / 16
    have hint_tail : IntegrableOn (fun y : ℝ ↦ Real.exp (-y)) (Set.Ioi a) :=
      integrableOn_exp_neg_Ioi a
    have htail_eq : ∫ y in Set.Ioi a, Real.exp (-y) = Real.exp (-a) := by
      have hderiv : ∀ y ∈ Set.Ici a,
          HasDerivAt (fun t : ℝ ↦ -Real.exp (-t)) (Real.exp (-y)) y := fun y _ ↦ by
        convert ((hasDerivAt_neg y).exp).neg using 1; ring
      have h := integral_Ioi_of_hasDerivAt_of_nonneg' (a := a) hderiv
        (fun y _ ↦ (Real.exp_pos _).le)
        (by simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).neg)
      simpa using h
    have hexp_ge : 15 / 16 ≤ Real.exp (-a) := by
      have h := Real.add_one_le_exp (-a)
      dsimp only [a] at h
      linarith
    have hlo_sub : ∫ y in Set.Ioi a, (96 * Real.log 2) * Real.exp (-y) ≤
        ∫ y in Set.Ioi a, Real.exp (-y) * Real.log (1 + 2 ^ 100 * y) := by
      refine setIntegral_mono_on (hint_tail.const_mul _)
        (hm1_int.mono_set (Set.Ioi_subset_Ioi (by norm_num [a]))) measurableSet_Ioi
        fun y hy ↦ ?_
      have hy_ge : a ≤ y := hy.le
      have hpow : (2 : ℝ) ^ 96 ≤ 1 + 2 ^ 100 * y := by dsimp only [a] at hy_ge; linarith
      have hlog_ge : 96 * Real.log 2 ≤ Real.log (1 + 2 ^ 100 * y) := by
        calc 96 * Real.log 2 = Real.log ((2 : ℝ) ^ 96) := by rw [Real.log_pow]; norm_num
          _ ≤ Real.log (1 + 2 ^ 100 * y) := Real.log_le_log (by positivity) hpow
      rw [mul_comm (96 * Real.log 2)]
      exact mul_le_mul_of_nonneg_left hlog_ge (Real.exp_pos _).le
    have hsub_le : ∫ y in Set.Ioi a, Real.exp (-y) * Real.log (1 + 2 ^ 100 * y) ≤ L₁ :=
      setIntegral_mono_set hm1_int
        ((ae_restrict_mem measurableSet_Ioi).mono fun y (hy : 0 < y) ↦
          mul_nonneg (Real.exp_pos _).le
            (Real.log_nonneg (le_add_of_nonneg_right (mul_nonneg (by positivity) hy.le))))
        (Filter.Eventually.of_forall fun y hy ↦ Set.Ioi_subset_Ioi (by norm_num [a]) hy)
    rw [integral_const_mul, htail_eq] at hlo_sub
    have hmul : 90 * Real.log 2 ≤ (96 * Real.log 2) * Real.exp (-a) := by
      nlinarith
    exact hmul.trans (hlo_sub.trans hsub_le)
  have hL2_le : L₂ ≤ (101 * Real.log 2) ^ 2 + 202 * Real.log 2 + 2 := by
    let c : ℝ := 101 * Real.log 2
    have hc_nn : 0 ≤ c := by dsimp only [c]; positivity
    let g0 : ℝ → ℝ := fun y ↦ c ^ 2 * (Real.exp (-y) * y ^ 0)
    let g1 : ℝ → ℝ := fun y ↦ (2 * c) * (Real.exp (-y) * y ^ 1)
    let g2 : ℝ → ℝ := fun y ↦ Real.exp (-y) * y ^ 2
    have hg0 : IntegrableOn g0 (Set.Ioi 0) := (integrableOn_exp_neg_mul_pow 0).1.const_mul (c ^ 2)
    have hg1 : IntegrableOn g1 (Set.Ioi 0) :=
      (integrableOn_exp_neg_mul_pow 1).1.const_mul (2 * c)
    have hg2 : IntegrableOn g2 (Set.Ioi 0) := (integrableOn_exp_neg_mul_pow 2).1
    have hmono : L₂ ≤ ∫ y in Set.Ioi (0 : ℝ), (g0 y + g1 y) + g2 y := by
      refine setIntegral_mono_on hm2_int ((hg0.add hg1).add hg2) measurableSet_Ioi
        fun y (hy : 0 < y) ↦ ?_
      have hy_nn : 0 ≤ y := hy.le
      have hexp_bound : 1 + 2 ^ 100 * y ≤ (2 : ℝ) ^ 101 * Real.exp y := by
        have h1y : 1 + y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
        have hpow : 1 + (2 : ℝ) ^ 100 * y ≤ (2 : ℝ) ^ 101 * (1 + y) := by nlinarith
        exact hpow.trans (mul_le_mul_of_nonneg_left h1y (by positivity))
      have hlog_bound : Real.log (1 + 2 ^ 100 * y) ≤ c + y := by
        calc Real.log (1 + 2 ^ 100 * y)
            ≤ Real.log ((2 : ℝ) ^ 101 * Real.exp y) :=
              Real.log_le_log (by positivity) hexp_bound
          _ = Real.log ((2 : ℝ) ^ 101) + Real.log (Real.exp y) :=
              Real.log_mul (by positivity) (Real.exp_pos _).ne'
          _ = c + y := by rw [Real.log_pow, Real.log_exp]; dsimp only [c]; norm_num
      have hsq : (Real.log (1 + 2 ^ 100 * y)) ^ 2 ≤ (c + y) ^ 2 :=
        pow_le_pow_left₀
          (Real.log_nonneg (le_add_of_nonneg_right (mul_nonneg (by positivity) hy_nn)))
          hlog_bound 2
      have hmul := mul_le_mul_of_nonneg_left hsq (Real.exp_pos (-y)).le
      have hid : Real.exp (-y) * (c + y) ^ 2 = (g0 y + g1 y) + g2 y := by
        dsimp only [g0, g1, g2]; simp [pow_zero, pow_one]; ring
      exact hmul.trans_eq hid
    rw [integral_add (f := fun y ↦ g0 y + g1 y) (g := g2) (hg0.add hg1) hg2,
      integral_add (f := g0) (g := g1) hg0 hg1] at hmono
    have hg0_eq : ∫ y in Set.Ioi (0 : ℝ), g0 y = c ^ 2 := by
      dsimp only [g0]
      rw [integral_const_mul, (integrableOn_exp_neg_mul_pow 0).2]
      norm_num [Nat.factorial]
    have hg1_eq : ∫ y in Set.Ioi (0 : ℝ), g1 y = 2 * c := by
      dsimp only [g1]
      rw [integral_const_mul, (integrableOn_exp_neg_mul_pow 1).2]
      norm_num [Nat.factorial]
    have hg2_eq : ∫ y in Set.Ioi (0 : ℝ), g2 y = 2 := by
      dsimp only [g2]
      rw [(integrableOn_exp_neg_mul_pow 2).2]
      norm_num [Nat.factorial]
    rw [hg0_eq, hg1_eq, hg2_eq] at hmono
    dsimp only [c] at hmono
    linarith
  have hL1_L2 : 2 * L₂ ≤ 3 * L₁ ^ 2 := by
    have hL1_sq : (90 * Real.log 2) ^ 2 ≤ L₁ ^ 2 := pow_le_pow_left₀ (by positivity) hL1_ge 2
    nlinarith [Real.log_two_gt_d9, Real.log_two_lt_d9]
  have hm_ineq : 2 * accumMutualInfoMoment 1 σ lam P noise 2 ≤
      3 * (accumMutualInfoMoment 1 σ lam P noise 1) ^ 2 := by
    rw [hm1_eq, hm2_eq, mul_pow]
    change 2 * (((Real.log 2)⁻¹) ^ 2 * L₂) ≤ 3 * (((Real.log 2)⁻¹) ^ 2 * L₁ ^ 2)
    have hinv_sq : 0 ≤ ((Real.log 2)⁻¹) ^ 2 := sq_nonneg _
    have hmul := mul_le_mul_of_nonneg_left hL1_L2 hinv_sq
    linarith
  rw [gammaShape_def]
  have hvar : 0 < accumMutualInfoMoment 1 σ lam P noise 2 -
      (accumMutualInfoMoment 1 σ lam P noise 1) ^ 2 :=
    accumMutualInfo_variance_pos Nat.one_pos hσ hlam hP hN
  rw [le_div_iff₀ hvar]
  linarith

end NonVacuityWitness

end Papers.arxiv_2209_14767

end

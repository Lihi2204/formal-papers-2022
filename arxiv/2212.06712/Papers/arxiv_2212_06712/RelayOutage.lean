module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hadi Hashemi, Beatriz Soret, M. Carmen
   Aguayo-Torres, "Analysis of the Outage Probability of Ground-Based Relaying for Satellite
   Systems", arXiv:2212.06712 (v1), https://arxiv.org/abs/2212.06712. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Papers.arxiv_2212_06712.ChannelModels
public import Papers.arxiv_2212_06712.RelaySNR
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
public import TauCeti.Probability.Density

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Tricomi

/-!
# Satellite-to-Relay Outage Probability Analysis (`arXiv:2212.06712v1`, Sections IV-A and IV-B)

This module formalizes the satellite-to-relay outage probability analysis in Sections IV-A and
IV-B of Hashemi, Soret, and Aguayo-Torres, *Analysis of the Outage Probability of Ground-Based
Relaying for Satellite Systems* (`arXiv:2212.06712v1`):

## Main declarations

* `perfectCSIRelayOutage`, `perfectCSIRelayOutage_eq_integral`, `perfectCSIRelayOutage_eq_prob`:
  closed-form Shadowed-Rician relay outage probability under perfect CSI (Eqs. (20)–(21),
  `\label{outsr1}`) and exact equality with `Pr(\Lambda_r^{\mathrm{perf}} ≤ η_{th})`.
* `imperfectCSIRelayOutageInnerTerm`, `imperfectCSIRelayOutageTerm`, `imperfectCSIRelayOutage`,
  `imperfectCSIRelayOutage_eq_tsum`, `hasSum_imperfectCSIRelayOutage`,
  `imperfectCSIRelayOutage_eq_prob`: infinite incomplete-gamma series for the imperfect-CSI relay
  outage probability (Eqs. (22)–(23), `\label{outsr2}`), proved via Tricomi's incomplete gamma
  series and Tonelli's theorem.
* `perfectCSIRelayOutage_le_imperfect`, `perfectCSIRelayOutage_lt_imperfect`: first-order and
  strict outage superiority of perfect CSI over phase-only imperfect CSI for every `η_{th} > 0`.
-/

@[expose] public section

noncomputable section

open Complex Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Real Topology

namespace Papers.arxiv_2212_06712

/-! ### Integration, Measurability, and Incomplete-Gamma Series Helpers -/

/-- Evaluation of the incomplete-gamma moment integral `∫ x in 0..η, x ^ k * exp (-β * x)` for
`0 < β` and `0 ≤ η`. -/
theorem integral_pow_mul_exp_neg_zero_to (k : ℕ) {β : ℝ} (hβ : 0 < β)
    {η : ℝ} (hη : 0 ≤ η) :
    (∫ x in (0 : ℝ)..η, x ^ k * Real.exp (-β * x)) =
      TauCeti.lowerIncompleteGamma ((k + 1 : ℕ) : ℝ) (β * η) / β ^ (k + 1) := by
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun u : ℝ ↦ u ^ k * Real.exp (-u)) hβ.ne' (a := (0 : ℝ)) (b := η)
  rw [mul_zero] at hcomp
  have hcongr : (∫ x in (0 : ℝ)..η, (β * x) ^ k * Real.exp (-(β * x))) =
      β ^ k * ∫ x in (0 : ℝ)..η, x ^ k * Real.exp (-β * x) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [mul_pow, show -(β * x) = -β * x by ring]
    ring
  have hgam : (∫ u in (0 : ℝ)..β * η, u ^ k * Real.exp (-u)) =
      TauCeti.lowerIncompleteGamma ((k + 1 : ℕ) : ℝ) (β * η) := by
    rw [TauCeti.lowerIncompleteGamma_eq_integral (mul_nonneg hβ.le hη)]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have hexp : (((k + 1 : ℕ) : ℝ) - 1) = (k : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_natCast]
  rw [hcongr, hgam, smul_eq_mul] at hcomp
  have hpow : β ^ (k + 1) = β * β ^ k := by rw [pow_succ']
  calc
    (∫ x in (0 : ℝ)..η, x ^ k * Real.exp (-β * x))
      = (β ^ k)⁻¹ * (β ^ k * ∫ x in (0 : ℝ)..η, x ^ k * Real.exp (-β * x)) :=
          (inv_mul_cancel_left₀ (pow_pos hβ k).ne' _).symm
    _ = (β ^ k)⁻¹ * (β⁻¹ * TauCeti.lowerIncompleteGamma ((k + 1 : ℕ) : ℝ) (β * η)) := by
          rw [hcomp]
    _ = TauCeti.lowerIncompleteGamma ((k + 1 : ℕ) : ℝ) (β * η) / β ^ (k + 1) := by
          rw [hpow]
          ring

private lemma hasSum_lowerIncompleteGamma {s : ℝ} (hs : 0 < s) {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun d : ℕ ↦
      (Real.Gamma s / Real.Gamma (s + d + 1)) * x ^ (s + d) * Real.exp (-x))
      (TauCeti.lowerIncompleteGamma s x) := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · have hzero : (fun d : ℕ ↦
        (Real.Gamma s / Real.Gamma (s + d + 1)) * (0 : ℝ) ^ (s + d) * Real.exp (-0)) =
        fun _ : ℕ ↦ (0 : ℝ) := by
      ext d
      have hsd : s + (d : ℝ) ≠ 0 := by positivity
      rw [Real.zero_rpow hsd, mul_zero, zero_mul]
    rw [hzero, TauCeti.lowerIncompleteGamma_eq_zero_of_nonpos_right s le_rfl]
    exact hasSum_zero
  · have htric_int := Complex.tricomiIncompleteGamma_eq_integral
      (a := (s : ℂ)) (by simpa using hs) (x : ℂ)
    have hre_int : (Complex.tricomiIncompleteGamma (s : ℂ) (x : ℂ)).re =
        (Real.Gamma s)⁻¹ * ∫ t in (0 : ℝ)..1, t ^ (s - 1) * Real.exp (-x * t) := by
      have hofreal : (∫ t in (0 : ℝ)..1, (t : ℂ) ^ ((s : ℂ) - 1) *
          Complex.exp (-((x : ℂ) * t))) =
          ((∫ t in (0 : ℝ)..1, t ^ (s - 1) * Real.exp (-x * t) : ℝ) : ℂ) := by
        rw [← intervalIntegral.integral_ofReal, intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_of_le zero_le_one]
        refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
        have hcpow : ((t : ℂ) ^ ((s : ℂ) - 1)) = ((t ^ (s - 1) : ℝ) : ℂ) := by
          rw [Complex.ofReal_cpow ht.1.le]
          push_cast
          rfl
        have hexp : Complex.exp (-((x : ℂ) * t)) = ((Real.exp (-x * t) : ℝ) : ℂ) := by
          rw [show -((x : ℂ) * (t : ℂ)) = ((-x * t : ℝ) : ℂ) by push_cast; ring,
            Complex.ofReal_exp]
        rw [hcpow, hexp, Complex.ofReal_mul]
      rw [htric_int, Complex.Gamma_ofReal, ← Complex.ofReal_inv, hofreal, ← Complex.ofReal_mul,
        Complex.ofReal_re]
    have hsub_int : TauCeti.lowerIncompleteGamma s x =
        Real.Gamma s * x ^ s * (Complex.tricomiIncompleteGamma (s : ℂ) (x : ℂ)).re := by
      have hcomp := intervalIntegral.integral_comp_mul_left
        (fun u : ℝ ↦ u ^ (s - 1) * Real.exp (-u)) hx_pos.ne' (a := (0 : ℝ)) (b := (1 : ℝ))
      rw [mul_zero, mul_one, ← TauCeti.lowerIncompleteGamma_eq_integral hx_pos.le] at hcomp
      have hlhs : (∫ t in (0 : ℝ)..1, (x * t) ^ (s - 1) * Real.exp (-(x * t))) =
          x ^ (s - 1) * ∫ t in (0 : ℝ)..1, t ^ (s - 1) * Real.exp (-x * t) := by
        rw [← intervalIntegral.integral_const_mul,
          intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_of_le zero_le_one]
        refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
        rw [Real.mul_rpow hx_pos.le ht.1.le, show -(x * t) = -x * t by ring]
        ring
      rw [hlhs, smul_eq_mul] at hcomp
      have hxs : x * x ^ (s - 1) = x ^ s := by
        nth_rw 1 [← Real.rpow_one x]
        rw [← Real.rpow_add hx_pos, add_sub_cancel]
      have hint_eq : TauCeti.lowerIncompleteGamma s x =
          x ^ s * ∫ t in (0 : ℝ)..1, t ^ (s - 1) * Real.exp (-x * t) := by
        calc
          TauCeti.lowerIncompleteGamma s x
            = x * (x⁻¹ * TauCeti.lowerIncompleteGamma s x) := by
                rw [mul_inv_cancel_left₀ hx_pos.ne']
          _ = x * (x ^ (s - 1) * ∫ t in (0 : ℝ)..1, t ^ (s - 1) * Real.exp (-x * t)) := by
                rw [← hcomp]
          _ = (x * x ^ (s - 1)) * ∫ t in (0 : ℝ)..1, t ^ (s - 1) * Real.exp (-x * t) := by ring
          _ = x ^ s * ∫ t in (0 : ℝ)..1, t ^ (s - 1) * Real.exp (-x * t) := by rw [hxs]
      rw [hre_int, hint_eq]
      field_simp [(Real.Gamma_pos_of_pos hs).ne']
    have hcmplx := Complex.hasSum_tricomiIncompleteGamma (s : ℂ) (x : ℂ)
    have hreal : HasSum (fun d : ℕ ↦ Real.exp (-x) * x ^ d / Real.Gamma (s + d + 1))
        (Complex.tricomiIncompleteGamma (s : ℂ) (x : ℂ)).re := by
      have hre := Complex.reCLM.hasSum hcmplx
      refine hre.congr_fun fun d ↦ ?_
      dsimp only [Complex.reCLM_apply]
      have hnum : Complex.exp (-(x : ℂ)) * (x : ℂ) ^ d =
          ((Real.exp (-x) * x ^ d : ℝ) : ℂ) := by
        rw [show -(x : ℂ) = ((-x : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_exp,
          ← Complex.ofReal_pow, ← Complex.ofReal_mul]
      have hden : Complex.Gamma ((s : ℂ) + d + 1) = ((Real.Gamma (s + d + 1) : ℝ) : ℂ) := by
        rw [← Complex.Gamma_ofReal]
        push_cast
        rfl
      rw [hnum, hden, ← Complex.ofReal_div, Complex.ofReal_re]
    have hmul := hreal.mul_left (Real.Gamma s * x ^ s)
    rw [← hsub_int] at hmul
    refine hmul.congr_fun fun d ↦ ?_
    have hpow : x ^ s * x ^ (d : ℕ) = x ^ (s + (d : ℝ)) := by
      rw [← Real.rpow_natCast x d, ← Real.rpow_add hx_pos]
    rw [← hpow]
    ring

private lemma intervalIntegral_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (a b : ℝ) (h : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ u in a..b, ∑ i ∈ s, f i u) = ∑ i ∈ s, ∫ u in a..b, f i u := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x t hx ih =>
    have hsub : ∀ i ∈ t, IntervalIntegrable (f i) volume a b :=
      fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    have ht : IntervalIntegrable (fun u ↦ ∑ i ∈ t, f i u) volume a b := by
      have hfun : (fun u ↦ ∑ i ∈ t, f i u) = ∑ i ∈ t, f i := by ext u; simp
      rw [hfun]
      exact IntervalIntegrable.sum t hsub
    simp only [Finset.sum_insert hx]
    rw [intervalIntegral.integral_add (h x (Finset.mem_insert_self x t)) ht, ih hsub]

private lemma intervalIntegrable_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (a b : ℝ) (h : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun u ↦ ∑ i ∈ s, f i u) volume a b := by
  have hfun : (fun u ↦ ∑ i ∈ s, f i u) = ∑ i ∈ s, f i := by ext u; simp
  rw [hfun]
  exact IntervalIntegrable.sum s h

private lemma measurable_srBasebandChannel_local (p : SRChannelParams) :
    Measurable (srBasebandChannel p) := by
  rw [srBasebandChannel_def]
  have h0 : Measurable fun ω : SRSample ↦ ω 0 := (continuous_apply 0).measurable
  have h1 : Measurable fun ω : SRSample ↦ ω 1 := (continuous_apply 1).measurable
  have h2 : Measurable fun ω : SRSample ↦ ω 2 := (continuous_apply 2).measurable
  have h3 : Measurable fun ω : SRSample ↦ ω 3 := (continuous_apply 3).measurable
  refine Measurable.add ?_ ?_
  · refine ((Complex.continuous_ofReal.measurable.comp h0).mul measurable_const).mul ?_
    exact Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp h1))
  · refine (Complex.continuous_ofReal.measurable.comp (measurable_const.mul h2)).add ?_
    exact measurable_const.mul (Complex.continuous_ofReal.measurable.comp (measurable_const.mul h3))

private lemma measurable_singleLinkSNR_local (p : SRChannelParams) (ρBar : ℝ) :
    Measurable (singleLinkSNR p ρBar) :=
  measurable_const.mul ((measurable_srBasebandChannel_local p).norm.pow_const 2)

private lemma measurable_perfectCSIRelaySNR_local (p : SRChannelParams) (ρBar : ℝ) :
    Measurable (perfectCSIRelaySNR p ρBar) := by
  have hfun : perfectCSIRelaySNR p ρBar =
      fun ω : TwoLinkSRSample ↦ singleLinkSNR p ρBar ω.1 + singleLinkSNR p ρBar ω.2 :=
    funext (perfectCSIRelaySNR_eq_sum p ρBar)
  rw [hfun]
  exact ((measurable_singleLinkSNR_local p ρBar).comp measurable_fst).add
    ((measurable_singleLinkSNR_local p ρBar).comp measurable_snd)

private lemma measurable_imperfectCSIRelaySNR_local (p : SRChannelParams) (ρBar : ℝ) :
    Measurable (imperfectCSIRelaySNR p ρBar) :=
  measurable_const.mul ((((measurable_srBasebandChannel_local p).norm.comp measurable_fst).add
    ((measurable_srBasebandChannel_local p).norm.comp measurable_snd)).pow_const 2)

/-! ### Section IV-A: Outage Probability of the Satellite Link with Perfect CSI (Eqs. (20)–(21)) -/

/-- Closed-form satellite-to-relay outage probability under perfect CSI (Eq. (21), `\label{outsr1}`
of `arXiv:2212.06712v1`):
`P_{Out-SR}(η_{th}) = \sum_{k_1=0}^{m-1} \sum_{k_2=0}^{m-1} α'_{SR}(k_1) α'_{SR}(k_2)
B(k_1 + 1, k_2 + 1) γ(k_1 + k_2 + 2, β'_{SR} η_{th}) / (β'_{SR})^{k_1 + k_2 + 2}`. -/
def perfectCSIRelayOutage (p : SRChannelParams) (ρBar η : ℝ) : ℝ :=
  ∑ k₁ ∈ Finset.range p.m, ∑ k₂ ∈ Finset.range p.m,
    srSNRAlpha p ρBar k₁ * srSNRAlpha p ρBar k₂ *
      (Complex.betaIntegral ((k₁ : ℝ) + 1) ((k₂ : ℝ) + 1)).re *
      (TauCeti.lowerIncompleteGamma ((k₁ + k₂ + 2 : ℕ) : ℝ) (srSNRBeta p ρBar * η) /
        (srSNRBeta p ρBar) ^ (k₁ + k₂ + 2))

/-- Vanishing of `perfectCSIRelayOutage p ρBar η` for `η ≤ 0` when `0 < ρBar`. -/
theorem perfectCSIRelayOutage_of_nonpos (p : SRChannelParams) {ρBar : ℝ} (hρ : 0 < ρBar)
    {η : ℝ} (hη : η ≤ 0) : perfectCSIRelayOutage p ρBar η = 0 := by
  unfold perfectCSIRelayOutage
  refine Finset.sum_eq_zero fun k₁ _ ↦ Finset.sum_eq_zero fun k₂ _ ↦ ?_
  have harg : srSNRBeta p ρBar * η ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (srSNRBeta_pos p hρ).le hη
  rw [TauCeti.lowerIncompleteGamma_eq_zero_of_nonpos_right _ harg, zero_div, mul_zero]

/-- Exact integral derivation of Eqs. (20)–(21) (`\label{outsr1}`): for `0 ≤ η` and `0 < ρBar`,
`∫_0^η f_{\Lambda_r^{\mathrm{perf}}}(x) dx = perfectCSIRelayOutage p ρBar η`. -/
theorem perfectCSIRelayOutage_eq_integral (p : SRChannelParams) {ρBar : ℝ} (hρ : 0 < ρBar)
    {η : ℝ} (hη : 0 ≤ η) :
    (∫ x in (0 : ℝ)..η, perfectCSIRelaySNRPDF p ρBar x) =
      perfectCSIRelayOutage p ρBar η := by
  have hcongr : (∫ x in (0 : ℝ)..η, perfectCSIRelaySNRPDF p ρBar x) =
      ∫ x in (0 : ℝ)..η, ∑ k₁ ∈ Finset.range p.m, ∑ k₂ ∈ Finset.range p.m,
        (srSNRAlpha p ρBar k₁ * srSNRAlpha p ρBar k₂ *
          (Complex.betaIntegral ((k₁ : ℝ) + 1) ((k₂ : ℝ) + 1)).re) *
          (x ^ (k₁ + k₂ + 1) * Real.exp (-srSNRBeta p ρBar * x)) := by
    rw [intervalIntegral.integral_of_le hη, intervalIntegral.integral_of_le hη]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    rw [perfectCSIRelaySNRPDF_def, ite_eq_left hx.1.le]
    refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ ?_
    ring
  have hint_term : ∀ k₁ k₂ : ℕ, IntervalIntegrable (fun x : ℝ ↦
      (srSNRAlpha p ρBar k₁ * srSNRAlpha p ρBar k₂ *
        (Complex.betaIntegral ((k₁ : ℝ) + 1) ((k₂ : ℝ) + 1)).re) *
        (x ^ (k₁ + k₂ + 1) * Real.exp (-srSNRBeta p ρBar * x))) volume 0 η := fun _ _ ↦
    Continuous.intervalIntegrable (by fun_prop) 0 η
  rw [hcongr, intervalIntegral_sum_finset (Finset.range p.m)
    (fun k₁ x ↦ ∑ k₂ ∈ Finset.range p.m,
      (srSNRAlpha p ρBar k₁ * srSNRAlpha p ρBar k₂ *
        (Complex.betaIntegral ((k₁ : ℝ) + 1) ((k₂ : ℝ) + 1)).re) *
        (x ^ (k₁ + k₂ + 1) * Real.exp (-srSNRBeta p ρBar * x)))
    0 η (fun k₁ _ ↦ intervalIntegrable_sum_finset (Finset.range p.m) _ 0 η
      fun k₂ _ ↦ hint_term k₁ k₂)]
  unfold perfectCSIRelayOutage
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
  rw [intervalIntegral_sum_finset (Finset.range p.m)
    (fun k₂ x ↦
      (srSNRAlpha p ρBar k₁ * srSNRAlpha p ρBar k₂ *
        (Complex.betaIntegral ((k₁ : ℝ) + 1) ((k₂ : ℝ) + 1)).re) *
        (x ^ (k₁ + k₂ + 1) * Real.exp (-srSNRBeta p ρBar * x)))
    0 η (fun k₂ _ ↦ hint_term k₁ k₂)]
  refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
  rw [intervalIntegral.integral_const_mul,
    integral_pow_mul_exp_neg_zero_to (k₁ + k₂ + 1) (srSNRBeta_pos p hρ) hη]

/-- Exact equality between `(perfectCSIRelaySNRMeasure p ρBar).real (Set.Iic η)` and
`perfectCSIRelayOutage p ρBar η` for every threshold `η : ℝ`. -/
theorem perfectCSIRelayOutage_eq_measureReal (p : SRChannelParams) {ρBar : ℝ} (hρ : 0 < ρBar)
    (η : ℝ) :
    (perfectCSIRelaySNRMeasure p ρBar).real (Set.Iic η) =
      perfectCSIRelayOutage p ρBar η := by
  have _ : IsProbabilityMeasure (perfectCSIRelaySNRMeasure p ρBar) :=
    isProbabilityMeasure_perfectCSIRelaySNRMeasure p hρ
  rcases le_or_gt η 0 with hη | hη
  · have hzero : perfectCSIRelaySNRMeasure p ρBar (Set.Iic η) = 0 := by
      rw [perfectCSIRelaySNRMeasure_def, withDensity_apply _ measurableSet_Iic]
      refine lintegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards [ae_restrict_of_ae (volume.ae_ne (0 : ℝ)),
        ae_restrict_mem measurableSet_Iic] with x hne hle
      have hx : x < 0 := lt_of_le_of_ne (hle.trans hη) hne
      simp [perfectCSIRelaySNRPDF_def, not_le.mpr hx]
    rw [measureReal_def, hzero, ENNReal.toReal_zero, perfectCSIRelayOutage_of_nonpos p hρ hη]
  · have hint_all : Integrable (perfectCSIRelaySNRPDF p ρBar) volume :=
      TauCeti.Probability.integrable_of_eq_withDensity
        (ν := perfectCSIRelaySNRMeasure p ρBar) rfl
        (measurable_perfectCSIRelaySNRPDF p ρBar).aemeasurable
        (Filter.Eventually.of_forall (perfectCSIRelaySNRPDF_nonneg p hρ))
    rw [perfectCSIRelaySNRMeasure_def, measureReal_def, withDensity_apply _ measurableSet_Iic,
      ← ofReal_integral_eq_lintegral_ofReal hint_all.integrableOn
        (Filter.Eventually.of_forall (perfectCSIRelaySNRPDF_nonneg p hρ)),
      ENNReal.toReal_ofReal (integral_nonneg (perfectCSIRelaySNRPDF_nonneg p hρ)),
      ← Set.Iic_union_Ioc_eq_Iic hη.le,
      setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        hint_all.integrableOn hint_all.integrableOn]
    have hzero : ∫ x in Set.Iic (0 : ℝ), perfectCSIRelaySNRPDF p ρBar x = 0 := by
      have hae : perfectCSIRelaySNRPDF p ρBar =ᵐ[volume.restrict (Set.Iic 0)]
          fun _ ↦ (0 : ℝ) := by
        filter_upwards [ae_restrict_mem measurableSet_Iic,
          ae_restrict_of_ae (volume.ae_ne (0 : ℝ))] with x hx hne
        simp [perfectCSIRelaySNRPDF_def, not_le.mpr (lt_of_le_of_ne hx hne)]
      rw [integral_congr_ae hae, integral_zero]
    rw [hzero, zero_add, ← intervalIntegral.integral_of_le hη.le,
      perfectCSIRelayOutage_eq_integral p hρ hη.le]

/-- Exact probability law match `Pr(\Lambda_r^{\mathrm{perf}} ≤ η_{th}) = perfectCSIRelayOutage`
on the canonical two-link product probability space `twoLinkSRMeasure p`. -/
theorem perfectCSIRelayOutage_eq_prob (p : SRChannelParams) {ρBar : ℝ} (hρ : 0 < ρBar)
    (η : ℝ) :
    (twoLinkSRMeasure p).real {ω : TwoLinkSRSample | perfectCSIRelaySNR p ρBar ω ≤ η} =
      perfectCSIRelayOutage p ρBar η := by
  have hlaw := hasLaw_perfectCSIRelaySNR p hρ
  have hpre : {ω : TwoLinkSRSample | perfectCSIRelaySNR p ρBar ω ≤ η} =
      (perfectCSIRelaySNR p ρBar) ⁻¹' Set.Iic η := rfl
  rw [hpre, measureReal_def,
    ← Measure.map_apply (measurable_perfectCSIRelaySNR_local p ρBar) measurableSet_Iic,
    hlaw.map_eq, ← measureReal_def, perfectCSIRelayOutage_eq_measureReal p hρ η]

/-- Probability bounds `0 ≤ perfectCSIRelayOutage p ρBar η ≤ 1` for all `η : ℝ` and `0 < ρBar`. -/
theorem perfectCSIRelayOutage_bounds (p : SRChannelParams) {ρBar : ℝ} (hρ : 0 < ρBar) (η : ℝ) :
    0 ≤ perfectCSIRelayOutage p ρBar η ∧ perfectCSIRelayOutage p ρBar η ≤ 1 := by
  have _ : IsProbabilityMeasure (twoLinkSRMeasure p) := isProbabilityMeasure_twoLinkSRMeasure p
  rw [← perfectCSIRelayOutage_eq_prob p hρ η, measureReal_def]
  exact ⟨ENNReal.toReal_nonneg, ENNReal.toReal_mono ENNReal.one_ne_top
    ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)⟩

/-- Monotonicity of `perfectCSIRelayOutage p ρBar` in the threshold `η`. -/
theorem perfectCSIRelayOutage_mono (p : SRChannelParams) {ρBar : ℝ} (hρ : 0 < ρBar) :
    Monotone (perfectCSIRelayOutage p ρBar) := by
  have _ : IsProbabilityMeasure (perfectCSIRelaySNRMeasure p ρBar) :=
    isProbabilityMeasure_perfectCSIRelaySNRMeasure p hρ
  intro η₁ η₂ hη
  rw [← perfectCSIRelayOutage_eq_measureReal p hρ η₁,
    ← perfectCSIRelayOutage_eq_measureReal p hρ η₂]
  exact measureReal_mono (Set.Iic_subset_Iic.mpr hη)

/-! ### Section IV-B: Satellite Link Outage with Imperfect CSI (Eqs. (22)–(23)) -/

/-- Individual term `(k₁, k₂, b₁, b₂, d)` of the infinite incomplete-gamma series in Eq. (23)
(`\label{outsr2}` of `arXiv:2212.06712v1`). -/
def imperfectCSIRelayOutageInnerTerm (p : SRChannelParams) (ρBar η : ℝ)
    (k₁ k₂ b₁ b₂ d : ℕ) : ℝ :=
  srSNRAlpha p ρBar k₁ * srSNRAlpha p ρBar k₂ *
    (Nat.choose (2 * k₁ + 1) b₁ : ℝ) * (Nat.choose (2 * k₂ + 1) b₂ : ℝ) *
    (((-1 : ℝ) ^ b₁ + (-1 : ℝ) ^ b₂) / (2 : ℝ) ^ (2 * k₁ + 2 * k₂ + d + 3)) *
    (Real.Gamma (((b₁ + b₂ : ℝ) + 1) / 2) /
      Real.Gamma (((b₁ + b₂ : ℝ) + 1) / 2 + d + 1)) *
    (TauCeti.lowerIncompleteGamma ((k₁ + k₂ + d + 2 : ℕ) : ℝ) (2 * srSNRBeta p ρBar * η) /
      (srSNRBeta p ρBar) ^ (k₁ + k₂ + 2))

/-- Outer `d`-th series summand in Eq. (23) (`\label{outsr2}`), summed over `(k₁, k₂, b₁, b₂)`. -/
def imperfectCSIRelayOutageTerm (p : SRChannelParams) (ρBar η : ℝ) (d : ℕ) : ℝ :=
  ∑ k₁ ∈ Finset.range p.m, ∑ k₂ ∈ Finset.range p.m,
    ∑ b₁ ∈ Finset.range (2 * k₁ + 2), ∑ b₂ ∈ Finset.range (2 * k₂ + 2),
      imperfectCSIRelayOutageInnerTerm p ρBar η k₁ k₂ b₁ b₂ d

/-- Closed-form infinite series for the satellite-to-relay outage probability under phase-only
imperfect CSI (Eq. (23), `\label{outsr2}` of `arXiv:2212.06712v1`). -/
def imperfectCSIRelayOutage (p : SRChannelParams) (ρBar η : ℝ) : ℝ :=
  ∑ k₁ ∈ Finset.range p.m, ∑ k₂ ∈ Finset.range p.m,
    ∑ b₁ ∈ Finset.range (2 * k₁ + 2), ∑ b₂ ∈ Finset.range (2 * k₂ + 2),
      ∑' d : ℕ, imperfectCSIRelayOutageInnerTerm p ρBar η k₁ k₂ b₁ b₂ d

private lemma summable_imperfectCSIRelayOutageInnerTerm
    (p : SRChannelParams) {ρBar : ℝ} (hρ : 0 < ρBar) (η : ℝ)
    (k₁ k₂ b₁ b₂ : ℕ) :
    Summable (imperfectCSIRelayOutageInnerTerm p ρBar η k₁ k₂ b₁ b₂) := by
  rcases le_or_gt η 0 with hη | hη
  · have hzero : imperfectCSIRelayOutageInnerTerm p ρBar η k₁ k₂ b₁ b₂ = fun _ ↦ 0 := by
      ext d
      have harg : 2 * srSNRBeta p ρBar * η ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity [srSNRBeta_pos p hρ]) hη
      simp [imperfectCSIRelayOutageInnerTerm,
        TauCeti.lowerIncompleteGamma_eq_zero_of_nonpos_right _ harg]
    rw [hzero]
    exact summable_zero
  · set β : ℝ := srSNRBeta p ρBar
    have hβ : 0 < β := srSNRBeta_pos p hρ
    set a : ℝ := ((b₁ + b₂ : ℝ) + 1) / 2
    have ha : 0 < a := by positivity
    set C : ℝ := |srSNRAlpha p ρBar k₁ * srSNRAlpha p ρBar k₂ *
      (Nat.choose (2 * k₁ + 1) b₁ : ℝ) * (Nat.choose (2 * k₂ + 1) b₂ : ℝ) *
      ((-1 : ℝ) ^ b₁ + (-1 : ℝ) ^ b₂) /
      ((2 : ℝ) ^ (k₁ + k₂ + 1) * β ^ (k₁ + k₂ + 2))| * Real.Gamma a *
      (2 * β * η) ^ (k₁ + k₂ + 2)
    have hexp_sum : Summable (fun d : ℕ ↦ C * ((2 * β * η) ^ d / (Nat.factorial d : ℝ))) :=
      (Real.summable_pow_div_factorial (2 * β * η)).mul_left C
    refine Summable.of_norm_bounded hexp_sum fun d ↦ ?_
    have hgam_nn : 0 ≤ TauCeti.lowerIncompleteGamma ((k₁ + k₂ + d + 2 : ℕ) : ℝ) (2 * β * η) :=
      TauCeti.lowerIncompleteGamma_nonneg _ _
    have hinc_bound : TauCeti.lowerIncompleteGamma ((k₁ + k₂ + d + 2 : ℕ) : ℝ) (2 * β * η) ≤
        (2 * β * η) ^ (k₁ + k₂ + d + 2) := by
      rw [TauCeti.lowerIncompleteGamma_eq_integral (by positivity)]
      calc
        ∫ t in (0 : ℝ)..2 * β * η, t ^ (((k₁ + k₂ + d + 2 : ℕ) : ℝ) - 1) * Real.exp (-t)
          ≤ ∫ t in (0 : ℝ)..2 * β * η, t ^ (k₁ + k₂ + d + 1) * 1 := by
            refine intervalIntegral.integral_mono_on (by positivity) ?_ ?_ fun t ht ↦ ?_
            · have hs1 : (-1 : ℝ) < (((k₁ + k₂ + d + 2 : ℕ) : ℝ) - 1) := by
                push_cast
                linarith
              exact TauCeti.intervalIntegrable_rpow_mul_exp_neg hs1 0 _
            · exact Continuous.intervalIntegrable (by fun_prop) 0 _
            · have hexp : (((k₁ + k₂ + d + 2 : ℕ) : ℝ) - 1) =
                  ((k₁ + k₂ + d + 1 : ℕ) : ℝ) := by push_cast; ring
              rw [hexp, Real.rpow_natCast]
              exact mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by linarith [ht.1]))
                (pow_nonneg ht.1 _)
        _ = (2 * β * η) ^ (k₁ + k₂ + d + 2) / (k₁ + k₂ + d + 2 : ℝ) := by
            simp only [mul_one, integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
            push_cast
            ring
        _ ≤ (2 * β * η) ^ (k₁ + k₂ + d + 2) / 1 := by
            gcongr
            exact_mod_cast (by omega : 1 ≤ k₁ + k₂ + d + 2)
        _ = (2 * β * η) ^ (k₁ + k₂ + d + 2) := div_one _
    have hgam_ge : (Nat.factorial d : ℝ) * Real.Gamma (a + 1) ≤ Real.Gamma (a + d + 1) := by
      have hrec : ∀ n : ℕ, (Nat.factorial n : ℝ) * Real.Gamma (a + 1) ≤
          Real.Gamma (a + n + 1) := by
        intro n
        induction n with
        | zero => simp
        | succ m ih =>
          rw [Nat.factorial_succ, Nat.cast_mul,
            show a + ((m + 1 : ℕ) : ℝ) + 1 = (a + m + 1) + 1 by push_cast; ring]
          nth_rw 2 [Real.Gamma_add_one (by positivity)]
          calc
            (((m + 1 : ℕ) : ℝ) * (Nat.factorial m : ℝ)) * Real.Gamma (a + 1)
              = ((m + 1 : ℕ) : ℝ) * ((Nat.factorial m : ℝ) * Real.Gamma (a + 1)) := by ring
            _ ≤ (a + m + 1) * Real.Gamma (a + m + 1) := by
                refine mul_le_mul ?_ ih (by positivity) (by positivity)
                push_cast; linarith
      exact hrec d
    have hgam_a1 : (1 / 2 : ℝ) ≤ Real.Gamma (a + 1) := by
      rcases Nat.eq_zero_or_pos (b₁ + b₂) with hb0 | hb_pos
      · have ha12 : a + 1 = 3 / 2 := by
          have hb12 : (b₁ : ℝ) + b₂ = 0 := by exact_mod_cast hb0
          dsimp only [a]
          linarith
        rw [ha12, show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
          Real.Gamma_one_half_eq]
        have hpi : (1 : ℝ) < Real.pi := by linarith [Real.two_le_pi]
        have hsqrt : (1 : ℝ) < Real.sqrt Real.pi := by
          rw [← Real.sqrt_one]
          exact Real.sqrt_lt_sqrt zero_le_one hpi
        linarith
      · have hle2 : (2 : ℝ) ≤ a + 1 := by
          have hb12 : (1 : ℝ) ≤ (b₁ : ℝ) + b₂ := by exact_mod_cast hb_pos
          dsimp only [a]
          linarith
        have hmono : Real.Gamma 2 ≤ Real.Gamma (a + 1) :=
          Real.Gamma_strictMonoOn_Ici.monotoneOn (by norm_num) hle2 hle2
        have hg2 : Real.Gamma 2 = 1 := by simp
        linarith
    have hden_ge : (Nat.factorial d : ℝ) * (1 / 2 : ℝ) ≤ Real.Gamma (a + d + 1) := by
      calc
        (Nat.factorial d : ℝ) * (1 / 2 : ℝ)
          ≤ (Nat.factorial d : ℝ) * Real.Gamma (a + 1) := by gcongr
        _ ≤ Real.Gamma (a + d + 1) := hgam_ge
    rw [Real.norm_eq_abs]
    have hrew : imperfectCSIRelayOutageInnerTerm p ρBar η k₁ k₂ b₁ b₂ d =
        (srSNRAlpha p ρBar k₁ * srSNRAlpha p ρBar k₂ *
          (Nat.choose (2 * k₁ + 1) b₁ : ℝ) * (Nat.choose (2 * k₂ + 1) b₂ : ℝ) *
          ((-1 : ℝ) ^ b₁ + (-1 : ℝ) ^ b₂) /
          ((2 : ℝ) ^ (k₁ + k₂ + 1) * β ^ (k₁ + k₂ + 2))) *
        (Real.Gamma a / Real.Gamma (a + d + 1)) *
        (TauCeti.lowerIncompleteGamma ((k₁ + k₂ + d + 2 : ℕ) : ℝ) (2 * β * η) /
          (2 : ℝ) ^ (k₁ + k₂ + d + 2)) := by
      dsimp only [imperfectCSIRelayOutageInnerTerm, β, a]
      have hpow2 : (2 : ℝ) ^ (2 * k₁ + 2 * k₂ + d + 3) =
          (2 : ℝ) ^ (k₁ + k₂ + 1) * (2 : ℝ) ^ (k₁ + k₂ + d + 2) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hpow2]
      ring
    rw [hrew, abs_mul, abs_mul,
      abs_of_nonneg (div_nonneg (Real.Gamma_pos_of_pos ha).le
        (Real.Gamma_pos_of_pos (by positivity)).le),
      abs_of_nonneg (div_nonneg hgam_nn (by positivity))]
    have hterm_le : (Real.Gamma a / Real.Gamma (a + d + 1)) *
        (TauCeti.lowerIncompleteGamma ((k₁ + k₂ + d + 2 : ℕ) : ℝ) (2 * β * η) /
          (2 : ℝ) ^ (k₁ + k₂ + d + 2)) ≤
        Real.Gamma a * (2 * β * η) ^ (k₁ + k₂ + 2) *
          ((2 * β * η) ^ d / (Nat.factorial d : ℝ)) := by
      have h1 : Real.Gamma a / Real.Gamma (a + d + 1) ≤
          Real.Gamma a / ((Nat.factorial d : ℝ) * (1 / 2 : ℝ)) :=
        div_le_div_of_nonneg_left (Real.Gamma_pos_of_pos ha).le (by positivity) hden_ge
      have h2 : TauCeti.lowerIncompleteGamma ((k₁ + k₂ + d + 2 : ℕ) : ℝ) (2 * β * η) /
          (2 : ℝ) ^ (k₁ + k₂ + d + 2) ≤
          (2 * β * η) ^ (k₁ + k₂ + d + 2) / (2 : ℝ) ^ (k₁ + k₂ + d + 2) :=
        div_le_div_of_nonneg_right hinc_bound (by positivity)
      have hpow_d : (2 * β * η) ^ (k₁ + k₂ + d + 2) =
          (2 * β * η) ^ (k₁ + k₂ + 2) * (2 * β * η) ^ d := by
        rw [← pow_add]
        congr 1
        omega
      have h2_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (k₁ + k₂ + d + 2) * (1 / 2 : ℝ) := by
        rw [show k₁ + k₂ + d + 2 = (k₁ + k₂ + d + 1) + 1 by omega, pow_succ]
        have hp : (1 : ℝ) ≤ (2 : ℝ) ^ (k₁ + k₂ + d + 1) := by
          exact_mod_cast Nat.one_le_pow (k₁ + k₂ + d + 1) 2 two_pos
        linarith
      calc
        (Real.Gamma a / Real.Gamma (a + d + 1)) *
            (TauCeti.lowerIncompleteGamma ((k₁ + k₂ + d + 2 : ℕ) : ℝ) (2 * β * η) /
              (2 : ℝ) ^ (k₁ + k₂ + d + 2))
          ≤ (Real.Gamma a / ((Nat.factorial d : ℝ) * (1 / 2 : ℝ))) *
              ((2 * β * η) ^ (k₁ + k₂ + d + 2) / (2 : ℝ) ^ (k₁ + k₂ + d + 2)) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = (Real.Gamma a * (2 * β * η) ^ (k₁ + k₂ + 2) *
              ((2 * β * η) ^ d / (Nat.factorial d : ℝ))) /
              ((2 : ℝ) ^ (k₁ + k₂ + d + 2) * (1 / 2 : ℝ)) := by
            rw [hpow_d]
            ring
        _ ≤ (Real.Gamma a * (2 * β * η) ^ (k₁ + k₂ + 2) *
              ((2 * β * η) ^ d / (Nat.factorial d : ℝ))) / 1 :=
            div_le_div_of_nonneg_left (by positivity) zero_lt_one h2_ge
        _ = _ := div_one _
    calc
      |srSNRAlpha p ρBar k₁ * srSNRAlpha p ρBar k₂ *
          (Nat.choose (2 * k₁ + 1) b₁ : ℝ) * (Nat.choose (2 * k₂ + 1) b₂ : ℝ) *
          ((-1 : ℝ) ^ b₁ + (-1 : ℝ) ^ b₂) /
          ((2 : ℝ) ^ (k₁ + k₂ + 1) * β ^ (k₁ + k₂ + 2))| *
          (Real.Gamma a / Real.Gamma (a + d + 1)) *
          (TauCeti.lowerIncompleteGamma ((k₁ + k₂ + d + 2 : ℕ) : ℝ) (2 * β * η) /
            (2 : ℝ) ^ (k₁ + k₂ + d + 2))
        = |srSNRAlpha p ρBar k₁ * srSNRAlpha p ρBar k₂ *
            (Nat.choose (2 * k₁ + 1) b₁ : ℝ) * (Nat.choose (2 * k₂ + 1) b₂ : ℝ) *
            ((-1 : ℝ) ^ b₁ + (-1 : ℝ) ^ b₂) /
            ((2 : ℝ) ^ (k₁ + k₂ + 1) * β ^ (k₁ + k₂ + 2))| *
            ((Real.Gamma a / Real.Gamma (a + d + 1)) *
              (TauCeti.lowerIncompleteGamma ((k₁ + k₂ + d + 2 : ℕ) : ℝ) (2 * β * η) /
                (2 : ℝ) ^ (k₁ + k₂ + d + 2))) := by ring
      _ ≤ |srSNRAlpha p ρBar k₁ * srSNRAlpha p ρBar k₂ *
            (Nat.choose (2 * k₁ + 1) b₁ : ℝ) * (Nat.choose (2 * k₂ + 1) b₂ : ℝ) *
            ((-1 : ℝ) ^ b₁ + (-1 : ℝ) ^ b₂) /
            ((2 : ℝ) ^ (k₁ + k₂ + 1) * β ^ (k₁ + k₂ + 2))| *
            (Real.Gamma a * (2 * β * η) ^ (k₁ + k₂ + 2) *
              ((2 * β * η) ^ d / (Nat.factorial d : ℝ))) :=
            mul_le_mul_of_nonneg_left hterm_le (abs_nonneg _)
      _ = C * ((2 * β * η) ^ d / (Nat.factorial d : ℝ)) := by
            dsimp only [C]
            ring

private lemma tsum_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i ∈ s, Summable (f i)) :
    (∑ i ∈ s, ∑' d : ℕ, f i d) = ∑' d : ℕ, ∑ i ∈ s, f i d := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x t hx ih =>
    have hsub : ∀ i ∈ t, Summable (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_t : Summable (fun d : ℕ ↦ ∑ i ∈ t, f i d) :=
      summable_sum hsub
    simp only [Finset.sum_insert hx]
    rw [ih hsub, ← (hf x (Finset.mem_insert_self x t)).tsum_add hsum_t]

/-- Interchange of the four finite sums and infinite incomplete-gamma series in Eq. (23)
(`\label{outsr2}`):
`imperfectCSIRelayOutage p ρBar η = ∑' d, imperfectCSIRelayOutageTerm p ρBar η d`. -/
theorem imperfectCSIRelayOutage_eq_tsum (p : SRChannelParams) {ρBar : ℝ} (hρ : 0 < ρBar)
    (η : ℝ) :
    imperfectCSIRelayOutage p ρBar η = ∑' d : ℕ, imperfectCSIRelayOutageTerm p ρBar η d := by
  unfold imperfectCSIRelayOutage imperfectCSIRelayOutageTerm
  have hs : ∀ k₁ k₂ b₁ b₂ : ℕ,
      Summable (imperfectCSIRelayOutageInnerTerm p ρBar η k₁ k₂ b₁ b₂) :=
    fun k₁ k₂ b₁ b₂ ↦ summable_imperfectCSIRelayOutageInnerTerm p hρ η k₁ k₂ b₁ b₂
  have h1 : ∀ k₁ k₂ b₁ : ℕ,
      (∑ b₂ ∈ Finset.range (2 * k₂ + 2),
        ∑' d : ℕ, imperfectCSIRelayOutageInnerTerm p ρBar η k₁ k₂ b₁ b₂ d) =
      ∑' d : ℕ, ∑ b₂ ∈ Finset.range (2 * k₂ + 2),
        imperfectCSIRelayOutageInnerTerm p ρBar η k₁ k₂ b₁ b₂ d :=
    fun k₁ k₂ b₁ ↦ tsum_finset_sum _ _ fun b₂ _ ↦ hs k₁ k₂ b₁ b₂
  simp_rw [h1]
  have h2 : ∀ k₁ k₂ : ℕ,
      (∑ b₁ ∈ Finset.range (2 * k₁ + 2),
        ∑' d : ℕ, ∑ b₂ ∈ Finset.range (2 * k₂ + 2),
          imperfectCSIRelayOutageInnerTerm p ρBar η k₁ k₂ b₁ b₂ d) =
      ∑' d : ℕ, ∑ b₁ ∈ Finset.range (2 * k₁ + 2),
        ∑ b₂ ∈ Finset.range (2 * k₂ + 2),
          imperfectCSIRelayOutageInnerTerm p ρBar η k₁ k₂ b₁ b₂ d :=
    fun k₁ k₂ ↦ tsum_finset_sum _ _ fun b₁ _ ↦ summable_sum fun b₂ _ ↦ hs k₁ k₂ b₁ b₂
  simp_rw [h2]
  have h3 : ∀ k₁ : ℕ,
      (∑ k₂ ∈ Finset.range p.m,
        ∑' d : ℕ, ∑ b₁ ∈ Finset.range (2 * k₁ + 2),
          ∑ b₂ ∈ Finset.range (2 * k₂ + 2),
            imperfectCSIRelayOutageInnerTerm p ρBar η k₁ k₂ b₁ b₂ d) =
      ∑' d : ℕ, ∑ k₂ ∈ Finset.range p.m,
        ∑ b₁ ∈ Finset.range (2 * k₁ + 2),
          ∑ b₂ ∈ Finset.range (2 * k₂ + 2),
            imperfectCSIRelayOutageInnerTerm p ρBar η k₁ k₂ b₁ b₂ d :=
    fun k₁ ↦ tsum_finset_sum _ _ fun k₂ _ ↦
      summable_sum fun b₁ _ ↦ summable_sum fun b₂ _ ↦ hs k₁ k₂ b₁ b₂
  simp_rw [h3]
  exact tsum_finset_sum _ _ fun k₁ _ ↦
    summable_sum fun k₂ _ ↦ summable_sum fun b₁ _ ↦ summable_sum fun b₂ _ ↦ hs k₁ k₂ b₁ b₂

private lemma integral_imperfect_inner_hasSum (p : SRChannelParams) {ρBar : ℝ} (hρ : 0 < ρBar)
    {η : ℝ} (hη : 0 < η) (k₁ k₂ b₁ b₂ : ℕ) (hb₁ : b₁ ≤ 2 * k₁ + 1) (hb₂ : b₂ ≤ 2 * k₂ + 1) :
    HasSum
      (fun d : ℕ ↦
        (1 / (2 : ℝ) ^ (k₁ + k₂ + d + 2)) *
          (Real.Gamma (((b₁ + b₂ : ℝ) + 1) / 2) /
            Real.Gamma (((b₁ + b₂ : ℝ) + 1) / 2 + d + 1)) *
          (TauCeti.lowerIncompleteGamma ((k₁ + k₂ + d + 2 : ℕ) : ℝ)
            (2 * srSNRBeta p ρBar * η) /
            (srSNRBeta p ρBar) ^ (k₁ + k₂ + 2)))
      (∫ x in Set.Ioc (0 : ℝ) η,
        (1 / (srSNRBeta p ρBar) ^ (((b₁ + b₂ : ℝ) + 1) / 2)) *
          x ^ ((k₁ : ℝ) + k₂ - ((b₁ + b₂ : ℝ) - 1) / 2) *
          Real.exp (-srSNRBeta p ρBar * x) *
          TauCeti.lowerIncompleteGamma (((b₁ + b₂ : ℝ) + 1) / 2) (srSNRBeta p ρBar * x)) := by
  set β : ℝ := srSNRBeta p ρBar
  have hβ : 0 < β := srSNRBeta_pos p hρ
  set a : ℝ := ((b₁ + b₂ : ℝ) + 1) / 2
  have ha : 0 < a := by positivity
  set f : ℝ → ℝ := fun x ↦
    (1 / β ^ a) * x ^ ((k₁ : ℝ) + k₂ - ((b₁ + b₂ : ℝ) - 1) / 2) *
      Real.exp (-β * x) * TauCeti.lowerIncompleteGamma a (β * x)
  set g : ℕ → ℝ → ℝ := fun d x ↦
    (Real.Gamma a / Real.Gamma (a + d + 1)) * β ^ d *
      (x ^ (k₁ + k₂ + d + 1) * Real.exp (-2 * β * x))
  have hg_hasSum : ∀ x ∈ Set.Ioc (0 : ℝ) η, HasSum (fun d ↦ g d x) (f x) := by
    intro x hx
    have hx_pos : 0 < x := hx.1
    have hhs := (hasSum_lowerIncompleteGamma ha (mul_pos hβ hx_pos).le).mul_left
      ((1 / β ^ a) * x ^ ((k₁ : ℝ) + k₂ - ((b₁ + b₂ : ℝ) - 1) / 2) * Real.exp (-β * x))
    refine hhs.congr_fun fun d ↦ ?_
    dsimp only [g]
    have hbx : (β * x) ^ (a + (d : ℕ)) = β ^ a * β ^ d * x ^ (a + (d : ℕ)) := by
      rw [Real.mul_rpow hβ.le hx_pos.le, Real.rpow_add hβ, Real.rpow_natCast]
    have hxpow : x ^ ((k₁ : ℝ) + k₂ - ((b₁ + b₂ : ℝ) - 1) / 2) * x ^ (a + (d : ℕ)) =
        x ^ (k₁ + k₂ + d + 1) := by
      rw [← Real.rpow_add hx_pos, ← Real.rpow_natCast x (k₁ + k₂ + d + 1)]
      congr 1
      dsimp only [a]
      push_cast
      ring
    have hexp : Real.exp (-β * x) * Real.exp (-(β * x)) = Real.exp (-2 * β * x) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hβa : (1 / β ^ a) * β ^ a = 1 := one_div_mul_cancel (Real.rpow_pos_of_pos hβ a).ne'
    have hrew : (1 / β ^ a) * x ^ ((k₁ : ℝ) + k₂ - ((b₁ + b₂ : ℝ) - 1) / 2) * Real.exp (-β * x) *
        ((Real.Gamma a / Real.Gamma (a + (d : ℕ) + 1)) * (β * x) ^ (a + (d : ℕ)) *
          Real.exp (-(β * x))) =
        ((1 / β ^ a) * β ^ a) * (Real.Gamma a / Real.Gamma (a + (d : ℕ) + 1)) * β ^ d *
          (x ^ ((k₁ : ℝ) + k₂ - ((b₁ + b₂ : ℝ) - 1) / 2) * x ^ (a + (d : ℕ))) *
          (Real.exp (-β * x) * Real.exp (-(β * x))) := by
      rw [hbx]
      ring
    rw [hrew, hβa, one_mul, hxpow, hexp]
    ring
  have hf_int : IntegrableOn f (Set.Ioc 0 η) volume := by
    set q : ℝ := (k₁ : ℝ) + k₂ - ((b₁ + b₂ : ℝ) - 1) / 2
    have hq : (-1 : ℝ) < q := by
      have : (b₁ : ℝ) ≤ 2 * k₁ + 1 := by exact_mod_cast hb₁
      have : (b₂ : ℝ) ≤ 2 * k₂ + 1 := by exact_mod_cast hb₂
      dsimp only [q]
      linarith
    have hpow_int : IntegrableOn
        (fun x : ℝ ↦ ((1 / β ^ a) * Real.Gamma a) * x ^ q) (Set.Ioc 0 η) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hη.le).mp
        ((intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := η) hq).const_mul _)
    refine Integrable.mono' hpow_int ?_ ?_
    · exact ((measurable_const.mul (measurable_id.pow_const q)).mul
        (Real.measurable_exp.comp (measurable_const.mul measurable_id))).mul
        (TauCeti.measurable_lowerIncompleteGamma.comp
          (measurable_const.prodMk (measurable_const.mul measurable_id)))
        |>.aestronglyMeasurable.restrict
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_
      have hx_pos : 0 < x := hx.1
      have hexp_le : Real.exp (-β * x) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      have hgam_le : TauCeti.lowerIncompleteGamma a (β * x) ≤ Real.Gamma a :=
        TauCeti.lowerIncompleteGamma_le_Gamma ha _
      have hgam_nn : 0 ≤ TauCeti.lowerIncompleteGamma a (β * x) :=
        TauCeti.lowerIncompleteGamma_nonneg a _
      have hGamma_pos : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
      have hβa_pos : 0 < 1 / β ^ a := one_div_pos.mpr (Real.rpow_pos_of_pos hβ a)
      have hxpow_pos : 0 < x ^ q := Real.rpow_pos_of_pos hx_pos q
      dsimp only [f]
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hβa_pos.le hxpow_pos.le)
        (Real.exp_pos _).le) hgam_nn)]
      calc
        (1 / β ^ a) * x ^ q * Real.exp (-β * x) * TauCeti.lowerIncompleteGamma a (β * x)
          ≤ (1 / β ^ a) * x ^ q * 1 * Real.Gamma a := by gcongr
        _ = (1 / β ^ a) * Real.Gamma a * x ^ q := by ring
  have hg_nn : ∀ d : ℕ, ∀ x ∈ Set.Ioc (0 : ℝ) η, 0 ≤ g d x := fun d x hx ↦
    mul_nonneg (mul_nonneg (div_nonneg (Real.Gamma_pos_of_pos ha).le
      (Real.Gamma_pos_of_pos (by positivity)).le) (pow_nonneg hβ.le d))
      (mul_nonneg (pow_nonneg hx.1.le _) (Real.exp_pos _).le)
  have hf_nn : ∀ᵐ x ∂(volume.restrict (Set.Ioc 0 η)), 0 ≤ f x := by
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_
    exact mul_nonneg (mul_nonneg (mul_nonneg (one_div_nonneg.mpr (Real.rpow_pos_of_pos hβ a).le)
      (Real.rpow_nonneg hx.1.le _)) (Real.exp_pos _).le)
      (TauCeti.lowerIncompleteGamma_nonneg a _)
  have hlint_eq : ∫⁻ x in Set.Ioc (0 : ℝ) η, ENNReal.ofReal (f x) =
      ∑' d : ℕ, ∫⁻ x in Set.Ioc (0 : ℝ) η, ENNReal.ofReal (g d x) := by
    have hcongr : (fun x : ℝ ↦ ENNReal.ofReal (f x)) =ᵐ[volume.restrict (Set.Ioc 0 η)]
        fun x : ℝ ↦ ∑' d : ℕ, ENNReal.ofReal (g d x) := by
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_
      dsimp only
      rw [← (hg_hasSum x hx).tsum_eq,
        ENNReal.ofReal_tsum_of_nonneg (fun d ↦ hg_nn d x hx) (hg_hasSum x hx).summable]
    rw [lintegral_congr_ae hcongr,
      lintegral_tsum fun d ↦ (Continuous.measurable (by fun_prop : Continuous (g d))).ennreal_ofReal
        |>.aemeasurable]
  have hg_int_val : ∀ d : ℕ, ∫ x in Set.Ioc (0 : ℝ) η, g d x =
      (1 / (2 : ℝ) ^ (k₁ + k₂ + d + 2)) *
        (Real.Gamma a / Real.Gamma (a + d + 1)) *
        (TauCeti.lowerIncompleteGamma ((k₁ + k₂ + d + 2 : ℕ) : ℝ) (2 * β * η) /
          β ^ (k₁ + k₂ + 2)) := by
    intro d
    rw [← intervalIntegral.integral_of_le hη.le]
    have hconst : (∫ x in (0 : ℝ)..η, g d x) =
        ((Real.Gamma a / Real.Gamma (a + d + 1)) * β ^ d) *
          ∫ x in (0 : ℝ)..η, x ^ (k₁ + k₂ + d + 1) * Real.exp (-(2 * β) * x) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      dsimp only [g]
      rw [show -(2 * β) * x = -2 * β * x by ring]
    rw [hconst, integral_pow_mul_exp_neg_zero_to (k₁ + k₂ + d + 1) (by positivity) hη.le,
      mul_pow, show (2 : ℝ) ^ (k₁ + k₂ + d + 1 + 1) = (2 : ℝ) ^ (k₁ + k₂ + d + 2) by ring_nf]
    have hpow_β : β ^ (k₁ + k₂ + d + 2) = β ^ d * β ^ (k₁ + k₂ + 2) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow_β]
    have hβd : β ^ d ≠ 0 := (pow_pos hβ d).ne'
    field_simp
  have hg_int_eq : ∀ d : ℕ, ∫⁻ x in Set.Ioc (0 : ℝ) η, ENNReal.ofReal (g d x) =
      ENNReal.ofReal (∫ x in Set.Ioc (0 : ℝ) η, g d x) := by
    intro d
    have hg_cont : IntegrableOn (g d) (Set.Ioc 0 η) volume :=
      (Continuous.continuousOn (by fun_prop : Continuous (g d))).integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
    exact (ofReal_integral_eq_lintegral_ofReal hg_cont
      (ae_restrict_of_forall_mem measurableSet_Ioc (hg_nn d))).symm
  rw [← ofReal_integral_eq_lintegral_ofReal hf_int hf_nn] at hlint_eq
  simp_rw [hg_int_eq] at hlint_eq
  have hterm_nn : ∀ d : ℕ, 0 ≤ ∫ x in Set.Ioc (0 : ℝ) η, g d x := fun d ↦
    integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioc (hg_nn d))
  have hsum_nn : Summable fun d : ℕ ↦ (∫ x in Set.Ioc (0 : ℝ) η, g d x).toNNReal := by
    rw [← ENNReal.tsum_coe_ne_top_iff_summable]
    have hcoe : (∑' d : ℕ, (((∫ x in Set.Ioc (0 : ℝ) η, g d x).toNNReal : ℝ≥0) : ℝ≥0∞)) =
        ∑' d : ℕ, ENNReal.ofReal (∫ x in Set.Ioc (0 : ℝ) η, g d x) := rfl
    rw [hcoe, ← hlint_eq]
    exact ENNReal.ofReal_ne_top
  have hsum_term : Summable fun d : ℕ ↦ ∫ x in Set.Ioc (0 : ℝ) η, g d x := by
    have hcoe : (fun d : ℕ ↦ ((∫ x in Set.Ioc (0 : ℝ) η, g d x).toNNReal : ℝ)) =
        fun d : ℕ ↦ ∫ x in Set.Ioc (0 : ℝ) η, g d x :=
      funext fun d ↦ Real.coe_toNNReal _ (hterm_nn d)
    exact hcoe ▸ NNReal.summable_coe.mpr hsum_nn
  rw [← ENNReal.ofReal_tsum_of_nonneg hterm_nn hsum_term] at hlint_eq
  have hint_nn : 0 ≤ ∫ x in Set.Ioc (0 : ℝ) η, f x := integral_nonneg_of_ae hf_nn
  have htsum_eq : (∑' d : ℕ, ∫ x in Set.Ioc (0 : ℝ) η, g d x) =
      ∫ x in Set.Ioc (0 : ℝ) η, f x :=
    ((ENNReal.ofReal_eq_ofReal_iff hint_nn (tsum_nonneg hterm_nn)).mp hlint_eq).symm
  have hhas : HasSum (fun d : ℕ ↦ ∫ x in Set.Ioc (0 : ℝ) η, g d x)
      (∫ x in Set.Ioc (0 : ℝ) η, f x) :=
    htsum_eq ▸ hsum_term.hasSum
  exact hhas.congr_fun fun d ↦ (hg_int_val d).symm

/-- Convergence of the infinite incomplete-gamma series Eq. (23) (`\label{outsr2}`) to the
imperfect-CSI relay outage probability `(imperfectCSIRelaySNRMeasure p ρBar).real (Set.Iic η)`. -/
theorem hasSum_imperfectCSIRelayOutage (p : SRChannelParams) {ρBar : ℝ} (hρ : 0 < ρBar)
    (η : ℝ) :
    HasSum (imperfectCSIRelayOutageTerm p ρBar η)
      ((imperfectCSIRelaySNRMeasure p ρBar).real (Set.Iic η)) := by
  have _ : IsProbabilityMeasure (imperfectCSIRelaySNRMeasure p ρBar) :=
    isProbabilityMeasure_imperfectCSIRelaySNRMeasure p hρ
  rcases le_or_gt η 0 with hη | hη
  · have hzero_m : imperfectCSIRelaySNRMeasure p ρBar (Set.Iic η) = 0 := by
      rw [imperfectCSIRelaySNRMeasure_def, withDensity_apply _ measurableSet_Iic]
      refine lintegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards [ae_restrict_of_ae (volume.ae_ne (0 : ℝ)),
        ae_restrict_mem measurableSet_Iic] with x hne hle
      have hx : x < 0 := lt_of_le_of_ne (hle.trans hη) hne
      simp [imperfectCSIRelaySNRPDF_def, not_le.mpr hx]
    have hzero_t : imperfectCSIRelayOutageTerm p ρBar η = fun _ ↦ 0 := by
      ext d
      unfold imperfectCSIRelayOutageTerm
      refine Finset.sum_eq_zero fun k₁ _ ↦ Finset.sum_eq_zero fun k₂ _ ↦
        Finset.sum_eq_zero fun b₁ _ ↦ Finset.sum_eq_zero fun b₂ _ ↦ ?_
      have harg : 2 * srSNRBeta p ρBar * η ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity [srSNRBeta_pos p hρ]) hη
      simp [imperfectCSIRelayOutageInnerTerm,
        TauCeti.lowerIncompleteGamma_eq_zero_of_nonpos_right _ harg]
    rw [measureReal_def, hzero_m, ENNReal.toReal_zero, hzero_t]
    exact hasSum_zero
  · have hint_all : Integrable (imperfectCSIRelaySNRPDF p ρBar) volume :=
      TauCeti.Probability.integrable_of_eq_withDensity
        (ν := imperfectCSIRelaySNRMeasure p ρBar) rfl
        (measurable_imperfectCSIRelaySNRPDF p ρBar).aemeasurable
        (Filter.Eventually.of_forall (imperfectCSIRelaySNRPDF_nonneg p hρ))
    have hmeas_eq : (imperfectCSIRelaySNRMeasure p ρBar).real (Set.Iic η) =
        ∫ x in Set.Ioc (0 : ℝ) η,
          ∑ k₁ ∈ Finset.range p.m, ∑ k₂ ∈ Finset.range p.m,
            ∑ b₁ ∈ Finset.range (2 * k₁ + 2), ∑ b₂ ∈ Finset.range (2 * k₂ + 2),
              (srSNRAlpha p ρBar k₁ * srSNRAlpha p ρBar k₂ *
                (Nat.choose (2 * k₁ + 1) b₁ : ℝ) * (Nat.choose (2 * k₂ + 1) b₂ : ℝ) *
                (((-1 : ℝ) ^ b₁ + (-1 : ℝ) ^ b₂) / (2 : ℝ) ^ (k₁ + k₂ + 1))) *
              ((1 / (srSNRBeta p ρBar) ^ (((b₁ + b₂ : ℝ) + 1) / 2)) *
                x ^ ((k₁ : ℝ) + k₂ - ((b₁ + b₂ : ℝ) - 1) / 2) *
                Real.exp (-srSNRBeta p ρBar * x) *
                TauCeti.lowerIncompleteGamma (((b₁ + b₂ : ℝ) + 1) / 2)
                  (srSNRBeta p ρBar * x)) := by
      rw [imperfectCSIRelaySNRMeasure_def, measureReal_def, withDensity_apply _ measurableSet_Iic,
        ← ofReal_integral_eq_lintegral_ofReal hint_all.integrableOn
          (Filter.Eventually.of_forall (imperfectCSIRelaySNRPDF_nonneg p hρ)),
        ENNReal.toReal_ofReal (integral_nonneg (imperfectCSIRelaySNRPDF_nonneg p hρ)),
        ← Set.Iic_union_Ioc_eq_Iic hη.le,
        setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
          hint_all.integrableOn hint_all.integrableOn]
      have hzero : ∫ x in Set.Iic (0 : ℝ), imperfectCSIRelaySNRPDF p ρBar x = 0 := by
        have hae : imperfectCSIRelaySNRPDF p ρBar =ᵐ[volume.restrict (Set.Iic 0)]
            fun _ ↦ (0 : ℝ) := by
          filter_upwards [ae_restrict_mem measurableSet_Iic,
            ae_restrict_of_ae (volume.ae_ne (0 : ℝ))] with x hx hne
          simp [imperfectCSIRelaySNRPDF_def, not_le.mpr (lt_of_le_of_ne hx hne)]
        rw [integral_congr_ae hae, integral_zero]
      rw [hzero, zero_add]
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
      rw [imperfectCSIRelaySNRPDF_def, ite_eq_left hx.1.le]
      refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦
        Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ ?_
      ring
    have hint_term : ∀ k₁ k₂ b₁ b₂ : ℕ, b₁ ≤ 2 * k₁ + 1 → b₂ ≤ 2 * k₂ + 1 →
        IntervalIntegrable (fun x : ℝ ↦
          (srSNRAlpha p ρBar k₁ * srSNRAlpha p ρBar k₂ *
            (Nat.choose (2 * k₁ + 1) b₁ : ℝ) * (Nat.choose (2 * k₂ + 1) b₂ : ℝ) *
            (((-1 : ℝ) ^ b₁ + (-1 : ℝ) ^ b₂) / (2 : ℝ) ^ (k₁ + k₂ + 1))) *
          ((1 / (srSNRBeta p ρBar) ^ (((b₁ + b₂ : ℝ) + 1) / 2)) *
            x ^ ((k₁ : ℝ) + k₂ - ((b₁ + b₂ : ℝ) - 1) / 2) *
            Real.exp (-srSNRBeta p ρBar * x) *
            TauCeti.lowerIncompleteGamma (((b₁ + b₂ : ℝ) + 1) / 2)
              (srSNRBeta p ρBar * x))) volume 0 η := by
      intro k₁ k₂ b₁ b₂ hb₁ hb₂
      set q : ℝ := (k₁ : ℝ) + k₂ - ((b₁ + b₂ : ℝ) - 1) / 2
      have hq : (-1 : ℝ) < q := by
        have : (b₁ : ℝ) ≤ 2 * k₁ + 1 := by exact_mod_cast hb₁
        have : (b₂ : ℝ) ≤ 2 * k₂ + 1 := by exact_mod_cast hb₂
        dsimp only [q]
        linarith
      set a : ℝ := ((b₁ + b₂ : ℝ) + 1) / 2
      have ha : 0 < a := by positivity
      have hβ : 0 < srSNRBeta p ρBar := srSNRBeta_pos p hρ
      set K0 : ℝ := srSNRAlpha p ρBar k₁ * srSNRAlpha p ρBar k₂ *
        (Nat.choose (2 * k₁ + 1) b₁ : ℝ) * (Nat.choose (2 * k₂ + 1) b₂ : ℝ) *
        (((-1 : ℝ) ^ b₁ + (-1 : ℝ) ^ b₂) / (2 : ℝ) ^ (k₁ + k₂ + 1))
      set C0 : ℝ := |K0 * (1 / (srSNRBeta p ρBar) ^ a)| * Real.Gamma a
      have hpow_int : IntervalIntegrable (fun x : ℝ ↦ C0 * x ^ q) volume 0 η :=
        (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := η) hq).const_mul _
      refine hpow_int.mono_fun ?_ ?_
      · exact (measurable_const.mul (((measurable_const.mul (measurable_id.pow_const q)).mul
          (Real.measurable_exp.comp (measurable_const.mul measurable_id))).mul
          (TauCeti.measurable_lowerIncompleteGamma.comp
            (measurable_const.prodMk (measurable_const.mul measurable_id)))))
          |>.aestronglyMeasurable
      · refine ae_restrict_of_forall_mem measurableSet_uIoc fun x hx ↦ ?_
        rw [Set.uIoc_of_le hη.le] at hx
        dsimp only
        change ‖K0 * ((1 / srSNRBeta p ρBar ^ a) * x ^ q * Real.exp (-srSNRBeta p ρBar * x) *
          TauCeti.lowerIncompleteGamma a (srSNRBeta p ρBar * x))‖ ≤ ‖C0 * x ^ q‖
        have hx_pos : 0 < x := hx.1
        have hexp_le : Real.exp (-srSNRBeta p ρBar * x) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith)
        have hgam_le : TauCeti.lowerIncompleteGamma a (srSNRBeta p ρBar * x) ≤ Real.Gamma a :=
          TauCeti.lowerIncompleteGamma_le_Gamma ha _
        have hgam_nn : 0 ≤ TauCeti.lowerIncompleteGamma a (srSNRBeta p ρBar * x) :=
          TauCeti.lowerIncompleteGamma_nonneg a _
        have hxpow_pos : 0 < x ^ q := Real.rpow_pos_of_pos hx_pos q
        rw [Real.norm_eq_abs, abs_mul K0,
          abs_mul (1 / srSNRBeta p ρBar ^ a * x ^ q * Real.exp (-srSNRBeta p ρBar * x)),
          abs_mul (1 / srSNRBeta p ρBar ^ a * x ^ q),
          abs_mul (1 / srSNRBeta p ρBar ^ a),
          abs_of_pos hxpow_pos, abs_of_pos (Real.exp_pos _), abs_of_nonneg hgam_nn,
          Real.norm_of_nonneg (mul_nonneg (by positivity) hxpow_pos.le)]
        dsimp only [C0]
        have hmul_abs : |K0| * |1 / srSNRBeta p ρBar ^ a| =
            |K0 * (1 / srSNRBeta p ρBar ^ a)| := (abs_mul _ _).symm
        calc
          |K0| * (|1 / srSNRBeta p ρBar ^ a| * x ^ q * Real.exp (-srSNRBeta p ρBar * x) *
              TauCeti.lowerIncompleteGamma a (srSNRBeta p ρBar * x))
            ≤ |K0| * (|1 / srSNRBeta p ρBar ^ a| * x ^ q * 1 * Real.Gamma a) := by gcongr
          _ = (|K0| * |1 / srSNRBeta p ρBar ^ a|) * x ^ q * Real.Gamma a := by ring
          _ = |K0 * (1 / srSNRBeta p ρBar ^ a)| * Real.Gamma a * x ^ q := by
              rw [hmul_abs]; ring
    rw [← intervalIntegral.integral_of_le hη.le] at hmeas_eq
    rw [hmeas_eq]
    rw [intervalIntegral_sum_finset (Finset.range p.m) _ 0 η fun k₁ _ ↦
      intervalIntegrable_sum_finset (Finset.range p.m) _ 0 η fun k₂ _ ↦
      intervalIntegrable_sum_finset (Finset.range (2 * k₁ + 2)) _ 0 η fun b₁ hb₁ ↦
      intervalIntegrable_sum_finset (Finset.range (2 * k₂ + 2)) _ 0 η fun b₂ hb₂ ↦
      hint_term k₁ k₂ b₁ b₂ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb₁))
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb₂))]
    refine hasSum_sum fun k₁ _ ↦ ?_
    rw [intervalIntegral_sum_finset (Finset.range p.m) _ 0 η fun k₂ _ ↦
      intervalIntegrable_sum_finset (Finset.range (2 * k₁ + 2)) _ 0 η fun b₁ hb₁ ↦
      intervalIntegrable_sum_finset (Finset.range (2 * k₂ + 2)) _ 0 η fun b₂ hb₂ ↦
      hint_term k₁ k₂ b₁ b₂ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb₁))
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb₂))]
    refine hasSum_sum fun k₂ _ ↦ ?_
    rw [intervalIntegral_sum_finset (Finset.range (2 * k₁ + 2)) _ 0 η fun b₁ hb₁ ↦
      intervalIntegrable_sum_finset (Finset.range (2 * k₂ + 2)) _ 0 η fun b₂ hb₂ ↦
      hint_term k₁ k₂ b₁ b₂ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb₁))
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb₂))]
    refine hasSum_sum fun b₁ hb₁ ↦ ?_
    rw [intervalIntegral_sum_finset (Finset.range (2 * k₂ + 2)) _ 0 η fun b₂ hb₂ ↦
      hint_term k₁ k₂ b₁ b₂ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb₁))
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb₂))]
    refine hasSum_sum fun b₂ hb₂ ↦ ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hη.le]
    have hinner := (integral_imperfect_inner_hasSum p hρ hη k₁ k₂ b₁ b₂
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb₁))
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb₂))).mul_left
      (srSNRAlpha p ρBar k₁ * srSNRAlpha p ρBar k₂ *
        (Nat.choose (2 * k₁ + 1) b₁ : ℝ) * (Nat.choose (2 * k₂ + 1) b₂ : ℝ) *
        (((-1 : ℝ) ^ b₁ + (-1 : ℝ) ^ b₂) / (2 : ℝ) ^ (k₁ + k₂ + 1)))
    refine hinner.congr_fun fun d ↦ ?_
    dsimp only [imperfectCSIRelayOutageInnerTerm]
    have hpow2 : (2 : ℝ) ^ (2 * k₁ + 2 * k₂ + d + 3) =
        (2 : ℝ) ^ (k₁ + k₂ + 1) * (2 : ℝ) ^ (k₁ + k₂ + d + 2) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow2]
    ring

/-- Exact equality between `(imperfectCSIRelaySNRMeasure p ρBar).real (Set.Iic η)` and the
infinite incomplete-gamma series `imperfectCSIRelayOutage p ρBar η` (Eq. (23), `\label{outsr2}`). -/
theorem imperfectCSIRelayOutage_eq_measureReal (p : SRChannelParams) {ρBar : ℝ} (hρ : 0 < ρBar)
    (η : ℝ) :
    (imperfectCSIRelaySNRMeasure p ρBar).real (Set.Iic η) =
      imperfectCSIRelayOutage p ρBar η := by
  rw [imperfectCSIRelayOutage_eq_tsum p hρ η, (hasSum_imperfectCSIRelayOutage p hρ η).tsum_eq]

/-- Exact probability law match `Pr(\Lambda_r^{\mathrm{imp}} ≤ η_{th}) = imperfectCSIRelayOutage`
on the canonical two-link product probability space `twoLinkSRMeasure p`. -/
theorem imperfectCSIRelayOutage_eq_prob (p : SRChannelParams) {ρBar : ℝ} (hρ : 0 < ρBar)
    (η : ℝ) :
    (twoLinkSRMeasure p).real {ω : TwoLinkSRSample | imperfectCSIRelaySNR p ρBar ω ≤ η} =
      imperfectCSIRelayOutage p ρBar η := by
  have hlaw := hasLaw_imperfectCSIRelaySNR p hρ
  have hpre : {ω : TwoLinkSRSample | imperfectCSIRelaySNR p ρBar ω ≤ η} =
      (imperfectCSIRelaySNR p ρBar) ⁻¹' Set.Iic η := rfl
  rw [hpre, measureReal_def,
    ← Measure.map_apply (measurable_imperfectCSIRelaySNR_local p ρBar) measurableSet_Iic,
    hlaw.map_eq, ← measureReal_def, imperfectCSIRelayOutage_eq_measureReal p hρ η]

/-- Probability bounds `0 ≤ imperfectCSIRelayOutage p ρBar η ≤ 1` for all `η : ℝ` and
`0 < ρBar`. -/
theorem imperfectCSIRelayOutage_bounds (p : SRChannelParams) {ρBar : ℝ} (hρ : 0 < ρBar)
    (η : ℝ) :
    0 ≤ imperfectCSIRelayOutage p ρBar η ∧ imperfectCSIRelayOutage p ρBar η ≤ 1 := by
  have _ : IsProbabilityMeasure (twoLinkSRMeasure p) := isProbabilityMeasure_twoLinkSRMeasure p
  rw [← imperfectCSIRelayOutage_eq_prob p hρ η, measureReal_def]
  exact ⟨ENNReal.toReal_nonneg, ENNReal.toReal_mono ENNReal.one_ne_top
    ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)⟩

/-- Monotonicity of `imperfectCSIRelayOutage p ρBar` in the threshold `η`. -/
theorem imperfectCSIRelayOutage_mono (p : SRChannelParams) {ρBar : ℝ} (hρ : 0 < ρBar) :
    Monotone (imperfectCSIRelayOutage p ρBar) := by
  have _ : IsProbabilityMeasure (imperfectCSIRelaySNRMeasure p ρBar) :=
    isProbabilityMeasure_imperfectCSIRelaySNRMeasure p hρ
  intro η₁ η₂ hη
  rw [← imperfectCSIRelayOutage_eq_measureReal p hρ η₁,
    ← imperfectCSIRelayOutage_eq_measureReal p hρ η₂]
  exact measureReal_mono (Set.Iic_subset_Iic.mpr hη)

/-! ### Outage Probability Comparison: Perfect CSI vs Imperfect CSI (Figs. 2–5) -/

/-- Outage probability dominance: for every threshold `η : ℝ` and average link SNR `0 < ρBar`,
`P_{Out-SR}^{\mathrm{perf}}(η) ≤ P_{Out-SR}^{\mathrm{imp}}(η)`. -/
theorem perfectCSIRelayOutage_le_imperfect (p : SRChannelParams) {ρBar : ℝ} (hρ : 0 < ρBar)
    (η : ℝ) :
    perfectCSIRelayOutage p ρBar η ≤ imperfectCSIRelayOutage p ρBar η := by
  rw [← perfectCSIRelayOutage_eq_prob p hρ η, ← imperfectCSIRelayOutage_eq_prob p hρ η]
  refine measureReal_mono fun ω hω ↦ ?_
  exact (imperfectCSIRelaySNR_le_perfect p hρ.le ω).trans hω

private lemma continuousOn_srSingleSNRPDF_Ioi (p : SRChannelParams) (ρBar : ℝ) :
    ContinuousOn (srSingleSNRPDF p ρBar) (Set.Ioi 0) := by
  have hcont : Continuous fun x : ℝ ↦
      ∑ k ∈ Finset.range p.m, srSNRAlpha p ρBar k * x ^ k * Real.exp (-srSNRBeta p ρBar * x) := by
    fun_prop
  refine hcont.continuousOn.congr fun x hx ↦ ?_
  rw [srSingleSNRPDF_def, ite_eq_left hx.le]

private lemma srSingleSNRMeasure_Ioo_pos (p : SRChannelParams) {ρBar : ℝ} (hρ : 0 < ρBar)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    0 < srSingleSNRMeasure p ρBar (Set.Ioo a b) := by
  set c : ℝ := (a + b) / 2
  have hc_mem : c ∈ Set.Ioo a b := ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩
  have hc_pos : 0 < c := by dsimp [c]; linarith
  have hg_pos : 0 < srSingleSNRPDF p ρBar c := srSingleSNRPDF_pos_of_pos p hρ hc_pos
  have hcont_at : ContinuousAt (srSingleSNRPDF p ρBar) c :=
    (continuousOn_srSingleSNRPDF_Ioi p ρBar).continuousAt (isOpen_Ioi.mem_nhds hc_pos)
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.continuousAt_iff.mp hcont_at (srSingleSNRPDF p ρBar c / 2)
    (half_pos hg_pos)
  set r : ℝ := min δ₁ (min (c - a) (b - c))
  have hr_pos : 0 < r := lt_min hδ₁ (lt_min (sub_pos.mpr hc_mem.1) (sub_pos.mpr hc_mem.2))
  have hsub : Set.Ioo (c - r) (c + r) ⊆ Set.Ioo a b := by
    intro x hx
    have hr1 : r ≤ c - a := (min_le_right _ _).trans (min_le_left _ _)
    have hr2 : r ≤ b - c := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hlower : ∀ x ∈ Set.Ioo (c - r) (c + r),
      srSingleSNRPDF p ρBar c / 2 ≤ srSingleSNRPDF p ρBar x := by
    intro x hx
    have hdist : dist x c < δ₁ := by
      rw [Real.dist_eq, abs_lt]
      have hr0 : r ≤ δ₁ := min_le_left _ _
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hdiff := hball hdist
    rw [Real.dist_eq, abs_lt] at hdiff
    linarith [hdiff.1]
  have hmeas_sub : (0 : ℝ≥0∞) <
      srSingleSNRMeasure p ρBar (Set.Ioo (c - r) (c + r)) := by
    rw [srSingleSNRMeasure_def, withDensity_apply _ measurableSet_Ioo]
    have hle : ∫⁻ _ in Set.Ioo (c - r) (c + r),
        ENNReal.ofReal (srSingleSNRPDF p ρBar c / 2) ≤
        ∫⁻ x in Set.Ioo (c - r) (c + r), ENNReal.ofReal (srSingleSNRPDF p ρBar x) :=
      lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦
        ENNReal.ofReal_le_ofReal (hlower x hx))
    have hconst_pos : (0 : ℝ≥0∞) < ∫⁻ _ in Set.Ioo (c - r) (c + r),
        ENNReal.ofReal (srSingleSNRPDF p ρBar c / 2) := by
      rw [setLIntegral_const, Real.volume_Ioo]
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (half_pos hg_pos)).ne'
        (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    exact hconst_pos.trans_le hle
  exact hmeas_sub.trans_le (measure_mono hsub)

/-- Strict outage superiority of perfect CSI over imperfect CSI for every positive decoding
threshold `η > 0` (`arXiv:2212.06712v1`, Section IV & Figs. 2–5). -/
theorem perfectCSIRelayOutage_lt_imperfect (p : SRChannelParams) {ρBar : ℝ} (hρ : 0 < ρBar)
    {η : ℝ} (hη : 0 < η) :
    perfectCSIRelayOutage p ρBar η < imperfectCSIRelayOutage p ρBar η := by
  have _ : IsProbabilityMeasure (twoLinkSRMeasure p) := isProbabilityMeasure_twoLinkSRMeasure p
  have hmeas1 : Measurable (singleLinkSNR p ρBar) := measurable_singleLinkSNR_local p ρBar
  let A₁ : Set SRSample := (singleLinkSNR p ρBar) ⁻¹' Set.Ioo 0 (η / 25)
  let A₂ : Set SRSample := (singleLinkSNR p ρBar) ⁻¹' Set.Ioo η ((36 / 25 : ℝ) * η)
  have hA₁_meas : MeasurableSet A₁ := measurableSet_Ioo.preimage hmeas1
  have hA₂_meas : MeasurableSet A₂ := measurableSet_Ioo.preimage hmeas1
  let E_perf : Set TwoLinkSRSample := {ω | perfectCSIRelaySNR p ρBar ω ≤ η}
  let E_imp : Set TwoLinkSRSample := {ω | imperfectCSIRelaySNR p ρBar ω ≤ η}
  have hsub_imp : E_perf ∪ A₁ ×ˢ A₂ ⊆ E_imp := by
    rintro ω (hω | ⟨h1, h2⟩)
    · exact (imperfectCSIRelaySNR_le_perfect p hρ.le ω).trans hω
    · have hu1 : singleLinkSNR p ρBar ω.1 ∈ Set.Ioo 0 (η / 25) := h1
      have hu2 : singleLinkSNR p ρBar ω.2 ∈ Set.Ioo η ((36 / 25 : ℝ) * η) := h2
      have hsq1 : Real.sqrt (singleLinkSNR p ρBar ω.1) < Real.sqrt η / 5 := by
        have hlt : singleLinkSNR p ρBar ω.1 < (Real.sqrt η / 5) ^ 2 := by
          rw [div_pow, Real.sq_sqrt hη.le]
          linarith [hu1.2]
        exact (Real.sqrt_lt' (by positivity)).mpr hlt
      have hsq2 : Real.sqrt (singleLinkSNR p ρBar ω.2) < 6 * Real.sqrt η / 5 := by
        have hlt : singleLinkSNR p ρBar ω.2 < (6 * Real.sqrt η / 5) ^ 2 := by
          rw [div_pow, mul_pow, Real.sq_sqrt hη.le]
          linarith [hu2.2]
        exact (Real.sqrt_lt' (by positivity)).mpr hlt
      have himp_eq : imperfectCSIRelaySNR p ρBar ω =
          (1 / 2 : ℝ) * (Real.sqrt (singleLinkSNR p ρBar ω.1) +
            Real.sqrt (singleLinkSNR p ρBar ω.2)) ^ 2 := by
        rw [imperfectCSIRelaySNR_apply, totalChannelAmplitude_apply,
          singleLinkSNR_apply, singleLinkSNR_apply, srChannel1_apply, srChannel2_apply,
          Real.sqrt_mul hρ.le, Real.sqrt_mul hρ.le,
          Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
        have hsq : Real.sqrt ρBar ^ 2 = ρBar := Real.sq_sqrt hρ.le
        calc
          ρBar / 2 * (‖srBasebandChannel p ω.1‖ + ‖srBasebandChannel p ω.2‖) ^ 2
            = (1 / 2 : ℝ) * (Real.sqrt ρBar ^ 2 *
                (‖srBasebandChannel p ω.1‖ + ‖srBasebandChannel p ω.2‖) ^ 2) := by
              rw [hsq]; ring
          _ = (1 / 2 : ℝ) * (Real.sqrt ρBar * ‖srBasebandChannel p ω.1‖ +
                Real.sqrt ρBar * ‖srBasebandChannel p ω.2‖) ^ 2 := by ring
      have hsum_sq : Real.sqrt (singleLinkSNR p ρBar ω.1) +
          Real.sqrt (singleLinkSNR p ρBar ω.2) < 7 * Real.sqrt η / 5 := by linarith
      have hsum_nn : 0 ≤ Real.sqrt (singleLinkSNR p ρBar ω.1) +
          Real.sqrt (singleLinkSNR p ρBar ω.2) := by positivity
      have hpow : (Real.sqrt (singleLinkSNR p ρBar ω.1) +
          Real.sqrt (singleLinkSNR p ρBar ω.2)) ^ 2 < (7 * Real.sqrt η / 5) ^ 2 :=
        pow_lt_pow_left₀ hsum_sq hsum_nn two_ne_zero
      rw [div_pow, mul_pow, Real.sq_sqrt hη.le] at hpow
      dsimp only [E_imp, Set.mem_ofPred_eq]
      rw [himp_eq]
      linarith
  have hdisj : Disjoint E_perf (A₁ ×ˢ A₂) := by
    rw [Set.disjoint_left]
    rintro ω hperf ⟨h1, h2⟩
    have hu1 : 0 < singleLinkSNR p ρBar ω.1 := h1.1
    have hu2 : η < singleLinkSNR p ρBar ω.2 := h2.1
    have hperf_val : singleLinkSNR p ρBar ω.1 + singleLinkSNR p ρBar ω.2 ≤ η := by
      simpa [E_perf, perfectCSIRelaySNR_eq_sum] using hperf
    linarith
  have hbox_pos : (0 : ℝ≥0∞) < (twoLinkSRMeasure p) (A₁ ×ˢ A₂) := by
    have hlaw := hasLaw_singleLinkSNR p hρ
    have hA₁_pos : (0 : ℝ≥0∞) < (srSampleMeasure p) A₁ := by
      dsimp only [A₁]
      rw [← Measure.map_apply hmeas1 measurableSet_Ioo, hlaw.map_eq]
      exact srSingleSNRMeasure_Ioo_pos p hρ le_rfl (by positivity)
    have hA₂_pos : (0 : ℝ≥0∞) < (srSampleMeasure p) A₂ := by
      dsimp only [A₂]
      rw [← Measure.map_apply hmeas1 measurableSet_Ioo, hlaw.map_eq]
      exact srSingleSNRMeasure_Ioo_pos p hρ hη.le (by linarith)
    rw [twoLinkSRMeasure_def, Measure.prod_prod]
    exact ENNReal.mul_pos hA₁_pos.ne' hA₂_pos.ne'
  have hperf_meas : MeasurableSet E_perf :=
    measurableSet_Iic.preimage (measurable_perfectCSIRelaySNR_local p ρBar)
  have hadd : (twoLinkSRMeasure p) (E_perf ∪ A₁ ×ˢ A₂) =
      (twoLinkSRMeasure p) E_perf + (twoLinkSRMeasure p) (A₁ ×ˢ A₂) :=
    measure_union hdisj (hA₁_meas.prod hA₂_meas)
  have hle_tot : (twoLinkSRMeasure p) (E_perf ∪ A₁ ×ˢ A₂) ≤ (twoLinkSRMeasure p) E_imp :=
    measure_mono hsub_imp
  have hstrict : (twoLinkSRMeasure p) E_perf < (twoLinkSRMeasure p) E_imp := by
    have hlt_add : (twoLinkSRMeasure p) E_perf <
        (twoLinkSRMeasure p) E_perf + (twoLinkSRMeasure p) (A₁ ×ˢ A₂) :=
      ENNReal.lt_add_right (measure_ne_top (twoLinkSRMeasure p) E_perf) hbox_pos.ne'
    exact hlt_add.trans_le (hadd ▸ hle_tot)
  rw [← perfectCSIRelayOutage_eq_prob p hρ η, ← imperfectCSIRelayOutage_eq_prob p hρ η,
    measureReal_def, measureReal_def]
  exact ENNReal.toReal_strict_mono (measure_ne_top (twoLinkSRMeasure p) E_imp) hstrict

end Papers.arxiv_2212_06712

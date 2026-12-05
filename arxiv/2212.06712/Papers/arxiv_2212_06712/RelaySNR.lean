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
public import TauCeti.Analysis.Convolution.Density
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
public import TauCeti.Probability.Density
public import TauCeti.Probability.StochasticOrder

import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Relay SNR Distributions under Perfect and Imperfect CSI (`arXiv:2212.06712v1`, Section III)

This module formalizes the two-antenna satellite-to-relay SNR analysis from Section III of
Hashemi, Soret, and Aguayo-Torres, *Analysis of the Outage Probability of Ground-Based Relaying
for Satellite Systems* (`arXiv:2212.06712v1`).

## Main declarations

* `TwoLinkSRSample`, `twoLinkSRMeasure`, `srChannel1`, `srChannel2`: canonical product probability
  space for two independent identically distributed Shadowed-Rician satellite-to-relay links.
* `singleLinkSNR`, `srSNRAlpha`, `srSNRBeta`, `srSingleSNRPDF`, `srSingleSNRMeasure`,
  `hasLaw_singleLinkSNR`: single-link received SNR `Λ_{r,i} = \bar{ρ} |h_{sr,i}|²` and its
  closed-form density (Eq. (10)).
* `perfectCSIPrecoder`, `perfectCSIRelaySignal`, `perfectCSIRelaySNR`,
  `perfectCSIRelaySNRPDF`, `perfectCSIRelaySNRMeasure`, `hasLaw_perfectCSIRelaySNR`:
  unit-norm maximum-ratio transmission (MRT) precoder, exact sum SNR
  `Λ_r^{\mathrm{perf}} = Λ_{r,1} + Λ_{r,2}`, and closed-form Beta-weighted Erlang mixture density
  (Eq. (11), `\label{pdf-snr-relay-perfect}`).
* `imperfectCSIPrecoder`, `imperfectCSIRelaySignal`, `totalChannelAmplitude`,
  `imperfectCSIRelaySNR`: phase-only equal-gain combining (EGC) precoder (Eq. (12)), received
  signal (Eq. (13)), and relay SNR `Λ_r^{\mathrm{imp}} = (\bar{ρ}/2) h_t²` (Eq. (14)).
* `imperfectCSIRelaySNR_le_perfect`, `imperfectCSIRelaySNR_lt_perfect_of_ne`,
  `ae_imperfectCSIRelaySNR_lt_perfect`: pathwise and almost-sure strict SNR dominance of perfect
  CSI over imperfect CSI.
* `amplitudeSumPDF`, `amplitudeSumMeasure`, `hasLaw_totalChannelAmplitude`,
  `imperfectCSIRelaySNRPDF`, `imperfectCSIRelaySNRMeasure`, `hasLaw_imperfectCSIRelaySNR`,
  `cdf_perfectCSIRelaySNR_le_imperfect`: exact amplitude-sum density `f_{H_t}` (Eqs. (16)–(17),
  `\label{eq:Ht}`), exact imperfect-CSI relay SNR density (Eq. (18),
  `\label{pdf-snr-relay-imperfect}`), and first-order stochastic dominance.
-/

@[expose] public section

noncomputable section

open Complex Finset MeasureTheory ProbabilityTheory Real Set
open scoped Convolution ENNReal NNReal Real Topology

namespace Papers.arxiv_2212_06712

/-! ### Canonical Two-Link SR Channel and Single-Link SNR (Section III, Eq. (10)) -/

/-- Canonical joint sample space `SRSample × SRSample` for two independent Shadowed-Rician
satellite-to-relay links `(h_{sr,1}, h_{sr,2})`. -/
abbrev TwoLinkSRSample := SRSample × SRSample

/-- Joint product probability measure `(srSampleMeasure p) ×ₘ (srSampleMeasure p)` on two
independent Shadowed-Rician links. -/
def twoLinkSRMeasure (p : SRChannelParams) : Measure TwoLinkSRSample :=
  (srSampleMeasure p).prod (srSampleMeasure p)

/-- Definitional unfolding of `twoLinkSRMeasure`. -/
theorem twoLinkSRMeasure_def (p : SRChannelParams) :
    twoLinkSRMeasure p = (srSampleMeasure p).prod (srSampleMeasure p) :=
  rfl

instance isProbabilityMeasure_twoLinkSRMeasure (p : SRChannelParams) :
    IsProbabilityMeasure (twoLinkSRMeasure p) := by
  rw [twoLinkSRMeasure_def]
  infer_instance

/-- First satellite-to-relay complex baseband link `h_{sr,1}` on `TwoLinkSRSample`. -/
def srChannel1 (p : SRChannelParams) (ω : TwoLinkSRSample) : ℂ :=
  srBasebandChannel p ω.1

/-- Definitional evaluation of `srChannel1`. -/
theorem srChannel1_apply (p : SRChannelParams) (ω : TwoLinkSRSample) :
    srChannel1 p ω = srBasebandChannel p ω.1 :=
  rfl

/-- Second satellite-to-relay complex baseband link `h_{sr,2}` on `TwoLinkSRSample`. -/
def srChannel2 (p : SRChannelParams) (ω : TwoLinkSRSample) : ℂ :=
  srBasebandChannel p ω.2

/-- Definitional evaluation of `srChannel2`. -/
theorem srChannel2_apply (p : SRChannelParams) (ω : TwoLinkSRSample) :
    srChannel2 p ω = srBasebandChannel p ω.2 :=
  rfl

/-- Per-antenna average SNR `\bar{ρ} = P_s G / N_0` in Section III-A of `arXiv:2212.06712v1`. -/
def srAvgLinkSNR (P_s G N_0 : ℝ) : ℝ :=
  P_s * G / N_0

/-- Per-antenna average SNR under equal power split `P_s = P_t / 2` across two antennas:
`\bar{ρ} = P_t G / (2 N_0)`. -/
def srAvgLinkSNRFromTotal (P_t G N_0 : ℝ) : ℝ :=
  (P_t / 2) * G / N_0

/-- Equivalence between `P_s = P_t / 2` per-antenna SNR and total-power SNR. -/
theorem srAvgLinkSNRFromTotal_eq (P_t G N_0 : ℝ) :
    srAvgLinkSNRFromTotal P_t G N_0 = srAvgLinkSNR (P_t / 2) G N_0 :=
  rfl

/-- Instantaneous received SNR `\Lambda_{r,i} = \bar{ρ} |h_{sr,i}|²` of a single SR link. -/
def singleLinkSNR (p : SRChannelParams) (ρBar : ℝ) (ω : SRSample) : ℝ :=
  ρBar * ‖srBasebandChannel p ω‖ ^ 2

/-- Definitional evaluation of `singleLinkSNR`. -/
theorem singleLinkSNR_apply (p : SRChannelParams) (ρBar : ℝ) (ω : SRSample) :
    singleLinkSNR p ρBar ω = ρBar * ‖srBasebandChannel p ω‖ ^ 2 :=
  rfl

/-- Scaled mixture coefficient `\alpha'_{SR}(k) = \alpha_{SR}(k) / \bar{ρ}^{k+1}` in Eq. (10). -/
def srSNRAlpha (p : SRChannelParams) (ρBar : ℝ) (k : ℕ) : ℝ :=
  srAlpha p k / ρBar ^ (k + 1)

/-- Scaled rate parameter `\beta'_{SR} = \beta_{SR} / \bar{ρ}` in Eq. (10). -/
def srSNRBeta (p : SRChannelParams) (ρBar : ℝ) : ℝ :=
  srBeta p / ρBar

/-- Strict positivity of `\beta'_{SR}` whenever `0 < \bar{ρ}`. -/
@[simp]
theorem srSNRBeta_pos (p : SRChannelParams) {ρBar : ℝ} (hρ : 0 < ρBar) :
    0 < srSNRBeta p ρBar := by
  rw [srSNRBeta, srBeta_eq]
  exact div_pos (div_pos p.m_pos p.denom_pos) hρ

/-- Closed-form probability density function of single-link relay SNR `\Lambda_{r,i}`:
`f_{\Lambda_{r,i}}(x) = (1/\bar{ρ}) f_{|H_{SR}|²}(x/\bar{ρ})` (Eq. (10)). -/
def srSingleSNRPDF (p : SRChannelParams) (ρBar x : ℝ) : ℝ :=
  if 0 ≤ x then
    ∑ k ∈ Finset.range p.m, srSNRAlpha p ρBar k * x ^ k * Real.exp (-srSNRBeta p ρBar * x)
  else 0

/-- Definitional unfolding of `srSingleSNRPDF`. -/
theorem srSingleSNRPDF_def (p : SRChannelParams) (ρBar x : ℝ) :
    srSingleSNRPDF p ρBar x =
      if 0 ≤ x then
        ∑ k ∈ Finset.range p.m, srSNRAlpha p ρBar k * x ^ k * Real.exp (-srSNRBeta p ρBar * x)
      else 0 :=
  rfl

/-- Scaling identity `f_{\Lambda_{r,i}}(x) = (1/\bar{ρ}) f_{|H_{SR}|²}(x/\bar{ρ})` (Eq. (10)). -/
theorem srSingleSNRPDF_eq_scale (p : SRChannelParams) {ρBar : ℝ} (hρ : 0 < ρBar) (x : ℝ) :
    srSingleSNRPDF p ρBar x = (1 / ρBar) * srSqPDF p (x / ρBar) := by
  rw [srSingleSNRPDF, srSqPDF_def]
  have hcond : (0 ≤ x) ↔ (0 ≤ x / ρBar) := ⟨fun hx ↦ div_nonneg hx hρ.le,
    fun hx ↦ (div_nonneg_iff.mp hx).elim (fun h ↦ h.1) (fun h ↦ by linarith)⟩
  by_cases hx : 0 ≤ x
  · have hx' : 0 ≤ x / ρBar := hcond.mp hx
    rw [ite_eq_left hx, ite_eq_left hx', Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [srSNRAlpha, srSNRBeta, div_pow, pow_succ]
    have hpow : ρBar ^ k * ρBar ≠ 0 := (mul_pos (pow_pos hρ k) hρ).ne'
    have hexp : -(srBeta p / ρBar) * x = -srBeta p * (x / ρBar) := by ring
    rw [hexp]
    field_simp
  · have hx' : ¬ 0 ≤ x / ρBar := fun h ↦ hx (hcond.mpr h)
    rw [ite_eq_right hx, ite_eq_right hx', mul_zero]

/-- Vanishing of `srSingleSNRPDF p ρBar x` for `x < 0`. -/
@[simp]
theorem srSingleSNRPDF_of_neg (p : SRChannelParams) (ρBar : ℝ) {x : ℝ} (hx : x < 0) :
    srSingleSNRPDF p ρBar x = 0 :=
  ite_eq_right (not_le.mpr hx)

/-- Nonnegativity of `srSingleSNRPDF p ρBar x` for all `x : ℝ` when `0 < ρBar`. -/
theorem srSingleSNRPDF_nonneg (p : SRChannelParams) {ρBar : ℝ} (hρ : 0 < ρBar) (x : ℝ) :
    0 ≤ srSingleSNRPDF p ρBar x := by
  rw [srSingleSNRPDF_eq_scale p hρ]
  exact mul_nonneg (one_div_nonneg.mpr hρ.le) (srSqPDF_nonneg p _)

/-- Strict positivity of `srSingleSNRPDF p ρBar x` on `(0, ∞)` when `0 < ρBar`. -/
theorem srSingleSNRPDF_pos_of_pos (p : SRChannelParams) {ρBar : ℝ} (hρ : 0 < ρBar)
    {x : ℝ} (hx : 0 < x) : 0 < srSingleSNRPDF p ρBar x := by
  rw [srSingleSNRPDF_eq_scale p hρ]
  exact mul_pos (one_div_pos.mpr hρ) (srSqPDF_pos_of_pos p (div_pos hx hρ))

/-- Measurability of `srSingleSNRPDF p ρBar`. -/
@[fun_prop]
theorem measurable_srSingleSNRPDF (p : SRChannelParams) (ρBar : ℝ) :
    Measurable (srSingleSNRPDF p ρBar) := by
  refine Measurable.ite measurableSet_Ici ?_ measurable_const
  refine Finset.measurable_sum _ fun k _ ↦ ?_
  exact (measurable_const.mul (measurable_id.pow_const k)).mul
    (Real.measurable_exp.comp (measurable_const.mul measurable_id))

/-- Borel measure on `ℝ` with density `srSingleSNRPDF p ρBar`. -/
def srSingleSNRMeasure (p : SRChannelParams) (ρBar : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (srSingleSNRPDF p ρBar x)

/-- Definitional unfolding of `srSingleSNRMeasure`. -/
theorem srSingleSNRMeasure_def (p : SRChannelParams) (ρBar : ℝ) :
    srSingleSNRMeasure p ρBar =
      volume.withDensity fun x ↦ ENNReal.ofReal (srSingleSNRPDF p ρBar x) :=
  rfl

private lemma measurable_srBasebandChannel' (p : SRChannelParams) :
    Measurable (srBasebandChannel p) := by
  rw [srBasebandChannel_def]
  have hc (i : Fin 4) : Measurable fun ω : SRSample ↦ ω i := (continuous_apply i).measurable
  refine Measurable.add ?_ ?_
  · refine ((Complex.continuous_ofReal.measurable.comp (hc 0)).mul measurable_const).mul ?_
    exact Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (hc 1)))
  · refine (Complex.continuous_ofReal.measurable.comp (measurable_const.mul (hc 2))).add ?_
    exact measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp (measurable_const.mul (hc 3)))

private lemma intervalIntegrable_sum_apply {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (a b : ℝ) (h : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun u ↦ ∑ i ∈ s, f i u) volume a b := by
  convert IntervalIntegrable.sum s h using 1; ext u; simp

private lemma intervalIntegral_sum' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (a b : ℝ) (h : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ u in a..b, ∑ i ∈ s, f i u) = ∑ i ∈ s, ∫ u in a..b, f i u := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x t hx ih =>
    have hsub : ∀ i ∈ t, IntervalIntegrable (f i) volume a b :=
      fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert hx]
    rw [intervalIntegral.integral_add (h x (Finset.mem_insert_self x t))
      (intervalIntegrable_sum_apply t f a b hsub), ih hsub]

private lemma map_withDensity_Ioi_eq {f h φ ψ : ℝ → ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hf_neg : ∀ x < 0, f x = 0)
    (hh_nn : ∀ y, 0 ≤ h y) (hh_neg : ∀ y < 0, h y = 0)
    (hφ_meas : Measurable φ) (hφ_pos : ∀ x > 0, 0 < φ x)
    (hψ_pos : ∀ y > 0, 0 < ψ y) (hφ_pre : ∀ y > 0, ∀ x > 0, φ x ≤ y ↔ x ≤ ψ y)
    (hf_int : ∀ b > 0, IntervalIntegrable f volume 0 b)
    (hh_int : ∀ y > 0, IntervalIntegrable h volume 0 y)
    (hchange : ∀ y > 0, (∫ x in (0 : ℝ)..ψ y, f x) = ∫ t in (0 : ℝ)..y, h t)
    (hprob_src : IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f x))) :
    IsProbabilityMeasure (volume.withDensity fun y ↦ ENNReal.ofReal (h y)) ∧
      (volume.withDensity fun x ↦ ENNReal.ofReal (f x)).map φ =
        volume.withDensity fun y ↦ ENNReal.ofReal (h y) := by
  let μ := volume.withDensity fun x ↦ ENNReal.ofReal (f x)
  let ν := volume.withDensity fun y ↦ ENNReal.ofReal (h y)
  have hzero_μ : μ (Set.Iic 0) = 0 := by
    rw [withDensity_apply _ measurableSet_Iic]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [ae_restrict_of_ae (volume.ae_ne (0 : ℝ)),
      ae_restrict_mem measurableSet_Iic] with x hne hle
    simp [hf_neg x (lt_of_le_of_ne hle hne)]
  have hzero_ν : ∀ y ≤ 0, ν (Set.Iic y) = 0 := by
    intro y hy
    rw [withDensity_apply _ measurableSet_Iic]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [ae_restrict_of_ae (volume.ae_ne (0 : ℝ)),
      ae_restrict_mem measurableSet_Iic] with t hne hle
    simp [hh_neg t (lt_of_le_of_ne (hle.trans hy) hne)]
  have heq_Iic : ∀ y : ℝ, (μ.map φ) (Set.Iic y) = ν (Set.Iic y) := by
    intro y
    rw [Measure.map_apply hφ_meas measurableSet_Iic]
    rcases le_or_gt y 0 with hy | hy
    · have hpre : φ ⁻¹' Set.Iic y ⊆ Set.Iic 0 := fun x hx ↦ by
        by_contra hlt; linarith [hφ_pos x (not_le.mp hlt), show φ x ≤ y from hx]
      rw [measure_mono_null hpre hzero_μ, hzero_ν y hy]
    · have hψ_nn : 0 ≤ ψ y := (hψ_pos y hy).le
      have hdiff_eq : (φ ⁻¹' Set.Iic y) \ Set.Iic 0 = Set.Ioc 0 (ψ y) := by
        ext x; simp only [Set.mem_sdiff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioc, not_le]
        exact ⟨fun ⟨hxy, hx0⟩ ↦ ⟨hx0, (hφ_pre y hy x hx0).mp hxy⟩,
          fun ⟨hx0, hxψ⟩ ↦ ⟨(hφ_pre y hy x hx0).mpr hxψ, hx0⟩⟩
      have hmeas_pre : MeasurableSet (φ ⁻¹' Set.Iic y) := measurableSet_Iic.preimage hφ_meas
      rw [show μ (φ ⁻¹' Set.Iic y) = μ (Set.Ioc 0 (ψ y)) by
          rw [← hdiff_eq]; exact (measure_sdiff_null hzero_μ).symm,
        withDensity_apply _ measurableSet_Ioc, withDensity_apply _ measurableSet_Iic]
      have hlhs : ∫⁻ x in Set.Ioc 0 (ψ y), ENNReal.ofReal (f x) =
          ENNReal.ofReal (∫ x in (0 : ℝ)..ψ y, f x) := by
        rw [intervalIntegral.integral_of_le hψ_nn,
          ← ofReal_integral_eq_lintegral_ofReal (hf_int (ψ y) (hψ_pos y hy)).1
            (Filter.Eventually.of_forall hf_nn)]
      have hrhs : ∫⁻ t in Set.Iic y, ENNReal.ofReal (h t) =
          ENNReal.ofReal (∫ t in (0 : ℝ)..y, h t) := by
        rw [← Set.Iic_union_Ioc_eq_Iic hy.le,
          lintegral_union measurableSet_Ioc (Set.Iic_disjoint_Ioc le_rfl),
          ← withDensity_apply _ measurableSet_Iic, hzero_ν 0 le_rfl,
          zero_add, intervalIntegral.integral_of_le hy.le,
          ← ofReal_integral_eq_lintegral_ofReal (hh_int y hy).1
            (Filter.Eventually.of_forall hh_nn)]
      rw [hlhs, hrhs, hchange y hy]
  have hunion : (⋃ n : ℕ, Set.Iic (n : ℝ)) = Set.univ :=
    Set.iUnion_eq_univ_iff.mpr fun y ↦ exists_nat_ge y
  have htend (m : Measure ℝ) : Filter.Tendsto (fun n : ℕ ↦ m (Set.Iic (n : ℝ)))
      Filter.atTop (nhds (m Set.univ)) := by
    rw [← hunion]
    exact tendsto_measure_iUnion_atTop fun n k hnk ↦ Set.Iic_subset_Iic.mpr (Nat.cast_le.mpr hnk)
  have hlim2 : Filter.Tendsto (fun n : ℕ ↦ ν (Set.Iic (n : ℝ))) Filter.atTop (nhds 1) := by
    simp_rw [← heq_Iic]
    simpa [Measure.map_apply hφ_meas MeasurableSet.univ] using htend (μ.map φ)
  have huniv : ν Set.univ = 1 := tendsto_nhds_unique (htend ν) hlim2
  exact ⟨⟨huniv⟩, Measure.ext_of_Iic _ _ heq_Iic⟩

private lemma srSingleSNRMeasure_eq_map (p : SRChannelParams) {ρBar : ℝ} (hρ : 0 < ρBar) :
    IsProbabilityMeasure (srSingleSNRMeasure p ρBar) ∧
      (srSqMeasure p).map (fun x : ℝ ↦ ρBar * x) = srSingleSNRMeasure p ρBar := by
  refine map_withDensity_Ioi_eq
    (srSqPDF_nonneg p) (fun x hx ↦ srSqPDF_of_neg p hx)
    (srSingleSNRPDF_nonneg p hρ) (fun y hy ↦ srSingleSNRPDF_of_neg p ρBar hy)
    (by fun_prop) (fun x hx ↦ mul_pos hρ hx) (fun y hy ↦ div_pos hy hρ)
    (fun y _ x _ ↦ by rw [mul_comm, le_div_iff₀ hρ])
    (fun b _ ↦ (integrable_srSqPDF p).intervalIntegrable)
    (fun y _ ↦ ?_) (fun y _ ↦ ?_) (isProbabilityMeasure_srSqMeasure p)
  · rw [show srSingleSNRPDF p ρBar = fun t : ℝ ↦ (1 / ρBar) * srSqPDF p (t / ρBar) from
      funext (srSingleSNRPDF_eq_scale p hρ)]
    exact ((integrable_srSqPDF p).comp_div hρ.ne').intervalIntegrable.const_mul _
  · rw [intervalIntegral.integral_congr fun t _ ↦ srSingleSNRPDF_eq_scale p hρ t,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div (srSqPDF p) hρ.ne',
      zero_div, one_div, smul_eq_mul, inv_mul_cancel_left₀ hρ.ne']

/-- Under `0 < \bar{ρ}`, `srSingleSNRMeasure p \bar{ρ}` is a Borel probability measure. -/
theorem isProbabilityMeasure_srSingleSNRMeasure (p : SRChannelParams) {ρBar : ℝ} (hρ : 0 < ρBar) :
    IsProbabilityMeasure (srSingleSNRMeasure p ρBar) :=
  (srSingleSNRMeasure_eq_map p hρ).1

/-- Exact law of single-link relay SNR `\Lambda_{r,i} = \bar{ρ} |h_{sr,i}|²` (Eq. (10)):
under `srSampleMeasure p`, `singleLinkSNR p \bar{ρ}` has distribution `srSingleSNRMeasure p \bar{ρ}`
with PDF `srSingleSNRPDF p \bar{ρ}`. -/
theorem hasLaw_singleLinkSNR (p : SRChannelParams) {ρBar : ℝ} (hρ : 0 < ρBar) :
    ProbabilityTheory.HasLaw (singleLinkSNR p ρBar)
      (srSingleSNRMeasure p ρBar) (srSampleMeasure p) := by
  have hmeas_sq : Measurable (fun ω : SRSample ↦ ‖srBasebandChannel p ω‖ ^ 2) :=
    (measurable_srBasebandChannel' p).norm.pow_const 2
  exact ⟨(measurable_const.mul hmeas_sq).aemeasurable, by
    rw [show singleLinkSNR p ρBar = (fun x : ℝ ↦ ρBar * x) ∘
        (fun ω : SRSample ↦ ‖srBasebandChannel p ω‖ ^ 2) from rfl,
      ← Measure.map_map (by fun_prop) hmeas_sq, (hasLaw_normSq_srBasebandChannel p).map_eq,
      (srSingleSNRMeasure_eq_map p hρ).2]⟩

/-! ### Section III-A: Perfect CSI MRT Precoder and Sum-SNR Density (Eqs. (8)–(11)) -/

/-- Unit-norm maximum-ratio transmission (MRT) precoding vector for a 2-antenna channel
`h = (h_1, h_2) ∈ ℂ²`: `\boldsymbol{w}_{\mathrm{perf}} = \boldsymbol{h}^* / \|\boldsymbol{h}\|_2`
with `\|\boldsymbol{h}\|_2 = \sqrt{|h_1|² + |h_2|²}`. -/
def perfectCSIPrecoder (h : ℂ × ℂ) : ℂ × ℂ :=
  let n : ℝ := Real.sqrt (‖h.1‖ ^ 2 + ‖h.2‖ ^ 2)
  (star h.1 / (n : ℂ), star h.2 / (n : ℂ))

/-- Unit-power normalization of the MRT precoding vector `\|\boldsymbol{w}_{\mathrm{perf}}\|_2² = 1`
for every nonzero channel vector `h ≠ (0, 0)`. -/
theorem perfectCSIPrecoder_normSq {h : ℂ × ℂ} (hh : h ≠ (0, 0)) :
    ‖(perfectCSIPrecoder h).1‖ ^ 2 + ‖(perfectCSIPrecoder h).2‖ ^ 2 = 1 := by
  have hpos : 0 < ‖h.1‖ ^ 2 + ‖h.2‖ ^ 2 := by
    by_contra hle
    have h0 : ‖h.1‖ ^ 2 + ‖h.2‖ ^ 2 = 0 :=
      le_antisymm (not_lt.mp hle) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    have h1 : h.1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (by linarith [sq_nonneg ‖h.2‖]) (sq_nonneg _)))
    have h2 : h.2 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (by linarith [sq_nonneg ‖h.1‖]) (sq_nonneg _)))
    exact hh (Prod.ext h1 h2)
  simp only [perfectCSIPrecoder, norm_div, norm_star, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt hpos.le]
  rw [← add_div, div_self hpos.ne']

/-- Effective scalar channel `\boldsymbol{h}^T \boldsymbol{w}_{\mathrm{perf}}` after MRT
precoding: equals `\|\boldsymbol{h}\|_2 = \sqrt{|h_1|² + |h_2|²}` for all `h ∈ ℂ²`. -/
def perfectCSICombiningCoeff (h : ℂ × ℂ) : ℂ :=
  h.1 * (perfectCSIPrecoder h).1 + h.2 * (perfectCSIPrecoder h).2

/-- Exact MRT combining gain `h_1 w_1 + h_2 w_2 = \sqrt{|h_1|² + |h_2|²}` for all `h : ℂ × ℂ`. -/
theorem perfectCSICombiningCoeff_eq (h : ℂ × ℂ) :
    perfectCSICombiningCoeff h = (Real.sqrt (‖h.1‖ ^ 2 + ‖h.2‖ ^ 2) : ℂ) := by
  by_cases hh : ‖h.1‖ ^ 2 + ‖h.2‖ ^ 2 = 0
  · have h1 : h.1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (by linarith [sq_nonneg ‖h.2‖]) (sq_nonneg _)))
    have h2 : h.2 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (by linarith [sq_nonneg ‖h.1‖]) (sq_nonneg _)))
    simp [perfectCSICombiningCoeff, perfectCSIPrecoder, h1, h2]
  · have hpos : 0 < ‖h.1‖ ^ 2 + ‖h.2‖ ^ 2 :=
      lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm hh)
    have hn : (Real.sqrt (‖h.1‖ ^ 2 + ‖h.2‖ ^ 2) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
    dsimp only [perfectCSICombiningCoeff, perfectCSIPrecoder]
    rw [mul_div_assoc', mul_div_assoc', ← add_div]
    simp only [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [← Complex.ofReal_add, div_eq_iff hn, ← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]

/-- Received baseband signal
`y_{sr} = \sqrt{P_s G}\,\boldsymbol{h}^T \boldsymbol{w}_{\mathrm{perf}} s + n`
at the relay under perfect CSI. -/
def perfectCSIRelaySignal (P_s G : ℝ) (h : ℂ × ℂ) (s n : ℂ) : ℂ :=
  ((Real.sqrt (P_s * G) : ℂ) * perfectCSICombiningCoeff h) * s + n

/-- Closed-form received relay signal `y_{sr} = \sqrt{P_s G (|h_1|² + |h_2|²)}\,s + n` under
perfect CSI when `0 ≤ P_s` and `0 ≤ G`. -/
theorem perfectCSIRelaySignal_eq {P_s G : ℝ} (hP : 0 ≤ P_s) (hG : 0 ≤ G)
    (h : ℂ × ℂ) (s n : ℂ) :
    perfectCSIRelaySignal P_s G h s n =
      (Real.sqrt (P_s * G * (‖h.1‖ ^ 2 + ‖h.2‖ ^ 2)) : ℂ) * s + n := by
  rw [perfectCSIRelaySignal, perfectCSICombiningCoeff_eq, ← Complex.ofReal_mul,
    ← Real.sqrt_mul (mul_nonneg hP hG)]

/-- Instantaneous received relay SNR `\Lambda_r^{\mathrm{perf}}` under perfect CSI. -/
def perfectCSIRelaySNR (p : SRChannelParams) (ρBar : ℝ) (ω : TwoLinkSRSample) : ℝ :=
  ρBar * ‖perfectCSICombiningCoeff (srChannel1 p ω, srChannel2 p ω)‖ ^ 2

/-- Additive decomposition `\Lambda_r^{\mathrm{perf}} = \Lambda_{r,1} + \Lambda_{r,2}` of the
two-antenna MRT relay SNR. -/
theorem perfectCSIRelaySNR_eq_sum (p : SRChannelParams) (ρBar : ℝ) (ω : TwoLinkSRSample) :
    perfectCSIRelaySNR p ρBar ω =
      singleLinkSNR p ρBar ω.1 + singleLinkSNR p ρBar ω.2 := by
  rw [perfectCSIRelaySNR, perfectCSICombiningCoeff_eq, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity),
    singleLinkSNR, singleLinkSNR, srChannel1, srChannel2]
  ring

private lemma integral_pow_mul_sub_pow (a b : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ∫ t in (0 : ℝ)..x, t ^ a * (x - t) ^ b =
      (Complex.betaIntegral ((a : ℝ) + 1) ((b : ℝ) + 1)).re * x ^ (a + b + 1) := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp
  · have hcmplx := Complex.betaIntegral_scaled ((a : ℝ) + 1 : ℂ) ((b : ℝ) + 1 : ℂ) hx_pos
    have hre := congrArg Complex.re hcmplx
    have hofreal := intervalIntegral.integral_ofReal (μ := volume) (a := (0 : ℝ)) (b := x)
      (f := fun t : ℝ ↦ t ^ a * (x - t) ^ b)
    have hlhs : (∫ t in (0 : ℝ)..x, (t : ℂ) ^ (((a : ℝ) + 1 : ℂ) - 1) *
        ((x : ℂ) - t) ^ (((b : ℝ) + 1 : ℂ) - 1)).re =
        ∫ t in (0 : ℝ)..x, t ^ a * (x - t) ^ b := by
      have hcast : (∫ t in (0 : ℝ)..x, ((t ^ a * (x - t) ^ b : ℝ) : ℂ)) =
          ∫ t in (0 : ℝ)..x, (t : ℂ) ^ (((a : ℝ) + 1 : ℂ) - 1) *
            ((x : ℂ) - t) ^ (((b : ℝ) + 1 : ℂ) - 1) := by
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        have h1 : (((a : ℝ) + 1 : ℂ) - 1) = (a : ℕ) := by push_cast; ring
        have h2 : (((b : ℝ) + 1 : ℂ) - 1) = (b : ℕ) := by push_cast; ring
        rw [h1, h2, Complex.cpow_natCast, Complex.cpow_natCast]
        push_cast
        ring
      rw [← hcast, hofreal, Complex.ofReal_re]
    have hrhs : ((x : ℂ) ^ (((a : ℝ) + 1 : ℂ) + ((b : ℝ) + 1 : ℂ) - 1) *
        Complex.betaIntegral ((a : ℝ) + 1) ((b : ℝ) + 1)).re =
        (Complex.betaIntegral ((a : ℝ) + 1) ((b : ℝ) + 1)).re * x ^ (a + b + 1) := by
      have hexp : (((a : ℝ) + 1 : ℂ) + ((b : ℝ) + 1 : ℂ) - 1) = ((a + b + 1 : ℕ) : ℂ) := by
        push_cast; ring
      rw [hexp, Complex.cpow_natCast, ← Complex.ofReal_pow, mul_comm, Complex.re_mul_ofReal]
    exact hlhs.symm.trans (hre.trans hrhs)

/-- Closed-form Beta-weighted Erlang mixture density of `\Lambda_r^{\mathrm{perf}}` under two
independent identically distributed SR antennas:
`f_{\Lambda_r}(x) = \sum_{k_1=0}^{m-1} \sum_{k_2=0}^{m-1} \alpha'_{SR}(k_1)\alpha'_{SR}(k_2)
B(k_1+1, k_2+1) x^{k_1+k_2+1} e^{-\beta'_{SR} x}` (Eq. (11), `\label{pdf-snr-relay-perfect}`). -/
def perfectCSIRelaySNRPDF (p : SRChannelParams) (ρBar x : ℝ) : ℝ :=
  if 0 ≤ x then
    ∑ k₁ ∈ Finset.range p.m, ∑ k₂ ∈ Finset.range p.m,
      srSNRAlpha p ρBar k₁ * srSNRAlpha p ρBar k₂ *
        (Complex.betaIntegral ((k₁ : ℝ) + 1) ((k₂ : ℝ) + 1)).re *
        x ^ (k₁ + k₂ + 1) * Real.exp (-srSNRBeta p ρBar * x)
  else 0

/-- Definitional unfolding of `perfectCSIRelaySNRPDF`. -/
theorem perfectCSIRelaySNRPDF_def (p : SRChannelParams) (ρBar x : ℝ) :
    perfectCSIRelaySNRPDF p ρBar x =
      if 0 ≤ x then
        ∑ k₁ ∈ Finset.range p.m, ∑ k₂ ∈ Finset.range p.m,
          srSNRAlpha p ρBar k₁ * srSNRAlpha p ρBar k₂ *
            (Complex.betaIntegral ((k₁ : ℝ) + 1) ((k₂ : ℝ) + 1)).re *
            x ^ (k₁ + k₂ + 1) * Real.exp (-srSNRBeta p ρBar * x)
      else 0 :=
  rfl

private lemma convolution_eq_intervalIntegral {f g : ℝ → ℝ}
    (hf_neg : ∀ y < 0, f y = 0) (hg_neg : ∀ y < 0, g y = 0)
    (hint : ∀ x, 0 ≤ x → IntervalIntegrable (fun t ↦ f t * g (x - t)) volume 0 x)
    (x : ℝ) :
    ConvolutionExistsAt f g x (ContinuousLinearMap.mul ℝ ℝ) volume ∧
      (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g) x =
        if 0 ≤ x then ∫ t in (0 : ℝ)..x, f t * g (x - t) else 0 := by
  by_cases hx : 0 ≤ x
  · have hae : (fun t : ℝ ↦ f t * g (x - t)) =ᵐ[volume]
        (Set.Ioc 0 x).indicator (fun t : ℝ ↦ f t * g (x - t)) := by
      filter_upwards [volume.ae_ne (0 : ℝ)] with t ht0
      by_cases ht : t ∈ Set.Ioc 0 x
      · simp [Set.indicator_of_mem ht]
      · rw [Set.indicator_of_notMem ht]
        rw [Set.mem_Ioc, not_and, not_le] at ht
        rcases le_or_gt t 0 with htle | htpos
        · rw [hf_neg t (lt_of_le_of_ne htle ht0), zero_mul]
        · rw [hg_neg (x - t) (sub_neg.mpr (ht htpos)), mul_zero]
    have hint_ind : Integrable ((Set.Ioc 0 x).indicator (fun t : ℝ ↦ f t * g (x - t))) volume :=
      (integrable_indicator_iff measurableSet_Ioc).mpr
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mp (hint x hx))
    refine ⟨by simpa [ConvolutionExistsAt] using hint_ind.congr hae.symm, ?_⟩
    rw [ite_eq_left hx, convolution_def]
    simp only [ContinuousLinearMap.mul_apply']
    rw [integral_congr_ae hae, integral_indicator measurableSet_Ioc,
      intervalIntegral.integral_of_le hx]
  · have hzero : (fun t : ℝ ↦ f t * g (x - t)) = (0 : ℝ → ℝ) := funext fun t ↦ by
      rcases lt_or_ge t 0 with ht | ht
      · simp [hf_neg t ht]
      · simp [hg_neg (x - t) (by linarith)]
    exact ⟨by simp [ConvolutionExistsAt, hzero, integrable_zero],
      by rw [ite_eq_right hx, convolution_def]; simp [hzero]⟩

/-- Exact convolution identity `(f_{\Lambda_{r,1}} * f_{\Lambda_{r,2}})(x) = f_{\Lambda_r}(x)`
establishing Eq. (11) (`\label{pdf-snr-relay-perfect}`) of `arXiv:2212.06712v1`. -/
theorem convolution_srSingleSNRPDF_eq_perfectCSIRelaySNRPDF
    (p : SRChannelParams) (ρBar x : ℝ) :
    ConvolutionExistsAt (srSingleSNRPDF p ρBar) (srSingleSNRPDF p ρBar)
        x (ContinuousLinearMap.mul ℝ ℝ) volume ∧
      (srSingleSNRPDF p ρBar ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
        srSingleSNRPDF p ρBar) x = perfectCSIRelaySNRPDF p ρBar x := by
  have hint_pos : ∀ y : ℝ, 0 ≤ y →
      IntervalIntegrable (fun t ↦ srSingleSNRPDF p ρBar t * srSingleSNRPDF p ρBar (y - t))
        volume 0 y := by
    intro y hy
    let g : ℝ → ℝ := fun t ↦
      (∑ k₁ ∈ Finset.range p.m,
        srSNRAlpha p ρBar k₁ * t ^ k₁ * Real.exp (-srSNRBeta p ρBar * t)) *
      (∑ k₂ ∈ Finset.range p.m,
        srSNRAlpha p ρBar k₂ * (y - t) ^ k₂ * Real.exp (-srSNRBeta p ρBar * (y - t)))
    have hon : IntegrableOn g (Set.Ioc 0 y) volume :=
      (Continuous.continuousOn (by fun_prop : Continuous g)).integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hy).mpr
      (hon.congr_fun ?_ measurableSet_Ioc)
    intro t ht
    dsimp only [g, srSingleSNRPDF]
    rw [ite_eq_left ht.1.le, ite_eq_left (sub_nonneg.mpr ht.2)]
  obtain ⟨hex, hconv⟩ := convolution_eq_intervalIntegral
    (fun y hy ↦ srSingleSNRPDF_of_neg p ρBar hy)
    (fun y hy ↦ srSingleSNRPDF_of_neg p ρBar hy)
    hint_pos x
  refine ⟨hex, hconv.trans ?_⟩
  rw [perfectCSIRelaySNRPDF]
  by_cases hx : 0 ≤ x
  · rw [ite_eq_left hx, ite_eq_left hx]
    have hcongr : (∫ t in (0 : ℝ)..x, srSingleSNRPDF p ρBar t * srSingleSNRPDF p ρBar (x - t)) =
        ∫ t in (0 : ℝ)..x, ∑ k₁ ∈ Finset.range p.m, ∑ k₂ ∈ Finset.range p.m,
          (srSNRAlpha p ρBar k₁ * srSNRAlpha p ρBar k₂ * Real.exp (-srSNRBeta p ρBar * x)) *
            (t ^ k₁ * (x - t) ^ k₂) := by
      rw [intervalIntegral.integral_of_le hx, intervalIntegral.integral_of_le hx]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      dsimp only [srSingleSNRPDF]
      rw [ite_eq_left ht.1.le, ite_eq_left (sub_nonneg.mpr ht.2)]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ ?_
      have hexp : Real.exp (-srSNRBeta p ρBar * t) * Real.exp (-srSNRBeta p ρBar * (x - t)) =
          Real.exp (-srSNRBeta p ρBar * x) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc
        (srSNRAlpha p ρBar k₁ * t ^ k₁ * Real.exp (-srSNRBeta p ρBar * t)) *
            (srSNRAlpha p ρBar k₂ * (x - t) ^ k₂ * Real.exp (-srSNRBeta p ρBar * (x - t)))
          = (srSNRAlpha p ρBar k₁ * srSNRAlpha p ρBar k₂ *
              (Real.exp (-srSNRBeta p ρBar * t) * Real.exp (-srSNRBeta p ρBar * (x - t)))) *
              (t ^ k₁ * (x - t) ^ k₂) := by ring
        _ = _ := by rw [hexp]
    rw [hcongr]
    have hint_term : ∀ k₁ k₂ : ℕ,
        IntervalIntegrable (fun t : ℝ ↦
          (srSNRAlpha p ρBar k₁ * srSNRAlpha p ρBar k₂ * Real.exp (-srSNRBeta p ρBar * x)) *
            (t ^ k₁ * (x - t) ^ k₂)) volume 0 x := fun _ _ ↦
      (Continuous.intervalIntegrable (by fun_prop) 0 x)
    rw [intervalIntegral_sum' (Finset.range p.m)
      (fun k₁ t ↦ ∑ k₂ ∈ Finset.range p.m,
        (srSNRAlpha p ρBar k₁ * srSNRAlpha p ρBar k₂ * Real.exp (-srSNRBeta p ρBar * x)) *
          (t ^ k₁ * (x - t) ^ k₂))
      0 x (fun k₁ _ ↦ intervalIntegrable_sum_apply (Finset.range p.m) _ 0 x
        fun k₂ _ ↦ hint_term k₁ k₂)]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [intervalIntegral_sum' (Finset.range p.m)
      (fun k₂ t ↦
        (srSNRAlpha p ρBar k₁ * srSNRAlpha p ρBar k₂ * Real.exp (-srSNRBeta p ρBar * x)) *
          (t ^ k₁ * (x - t) ^ k₂))
      0 x (fun k₂ _ ↦ hint_term k₁ k₂)]
    refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, integral_pow_mul_sub_pow k₁ k₂ hx]
    ring
  · rw [ite_eq_right hx, ite_eq_right hx]

/-- Nonnegativity of `perfectCSIRelaySNRPDF p ρBar x` for all `x : ℝ` when `0 < ρBar`. -/
theorem perfectCSIRelaySNRPDF_nonneg (p : SRChannelParams) {ρBar : ℝ} (hρ : 0 < ρBar) (x : ℝ) :
    0 ≤ perfectCSIRelaySNRPDF p ρBar x := by
  rw [← (convolution_srSingleSNRPDF_eq_perfectCSIRelaySNRPDF p ρBar x).2, convolution_def]
  exact integral_nonneg fun t ↦
    mul_nonneg (srSingleSNRPDF_nonneg p hρ t) (srSingleSNRPDF_nonneg p hρ (x - t))

/-- Measurability of `perfectCSIRelaySNRPDF p ρBar`. -/
@[fun_prop]
theorem measurable_perfectCSIRelaySNRPDF (p : SRChannelParams) (ρBar : ℝ) :
    Measurable (perfectCSIRelaySNRPDF p ρBar) := by
  refine Measurable.ite measurableSet_Ici ?_ measurable_const
  refine Finset.measurable_sum _ fun k₁ _ ↦ Finset.measurable_sum _ fun k₂ _ ↦ ?_
  exact (measurable_const.mul (measurable_id.pow_const (k₁ + k₂ + 1))).mul
    (Real.measurable_exp.comp (measurable_const.mul measurable_id))

/-- Borel measure on `ℝ` with density `perfectCSIRelaySNRPDF p ρBar`. -/
def perfectCSIRelaySNRMeasure (p : SRChannelParams) (ρBar : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (perfectCSIRelaySNRPDF p ρBar x)

/-- Unfolding equation for `perfectCSIRelaySNRMeasure`. -/
theorem perfectCSIRelaySNRMeasure_def (p : SRChannelParams) (ρBar : ℝ) :
    perfectCSIRelaySNRMeasure p ρBar =
      volume.withDensity fun x ↦ ENNReal.ofReal (perfectCSIRelaySNRPDF p ρBar x) :=
  rfl

private lemma conv_singleLinkSNR_eq (p : SRChannelParams) {ρBar : ℝ} (hρ : 0 < ρBar) :
    (srSingleSNRMeasure p ρBar) ∗ (srSingleSNRMeasure p ρBar) =
      perfectCSIRelaySNRMeasure p ρBar := by
  rw [srSingleSNRMeasure, perfectCSIRelaySNRMeasure]
  refine (MeasureTheory.conv_withDensity_ofReal_eq_withDensity_convolution
    (measurable_srSingleSNRPDF p ρBar) (measurable_srSingleSNRPDF p ρBar)
    (srSingleSNRPDF_nonneg p hρ) (srSingleSNRPDF_nonneg p hρ)
    (Filter.Eventually.of_forall fun x ↦
      (convolution_srSingleSNRPDF_eq_perfectCSIRelaySNRPDF p ρBar x).1)).trans ?_
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [(convolution_srSingleSNRPDF_eq_perfectCSIRelaySNRPDF p ρBar x).2]

private lemma hasLaw_prod_add {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {ν₁ : Measure ℝ} (hν₁ : IsProbabilityMeasure ν₁) (ν₂ : Measure ℝ)
    {f : α → ℝ} (hf : Measurable f) (hlaw : ProbabilityTheory.HasLaw f ν₁ μ)
    (hconv : ν₁ ∗ ν₁ = ν₂) :
    ProbabilityTheory.HasLaw (fun ω : α × α ↦ f ω.1 + f ω.2) ν₂ (μ.prod μ) := by
  rw [← hconv]
  exact (ProbabilityTheory.indepFun_prod hf hf).hasLaw_fun_add
    (hlaw.fun_comp (MeasureTheory.measurePreserving_fst (μ := μ) (ν := μ)).hasLaw)
    (hlaw.fun_comp (MeasureTheory.measurePreserving_snd (μ := μ) (ν := μ)).hasLaw)

/-- Exact law of the 2-antenna MRT relay SNR `\Lambda_r^{\mathrm{perf}}` (Eq. (11),
`\label{pdf-snr-relay-perfect}`): under `twoLinkSRMeasure p`, `perfectCSIRelaySNR p \bar{ρ}` has
distribution `perfectCSIRelaySNRMeasure p \bar{ρ}`. -/
theorem hasLaw_perfectCSIRelaySNR (p : SRChannelParams) {ρBar : ℝ} (hρ : 0 < ρBar) :
    ProbabilityTheory.HasLaw (perfectCSIRelaySNR p ρBar)
      (perfectCSIRelaySNRMeasure p ρBar) (twoLinkSRMeasure p) := by
  have hmeas1 : Measurable (singleLinkSNR p ρBar) :=
    measurable_const.mul ((measurable_srBasebandChannel' p).norm.pow_const 2)
  rw [show perfectCSIRelaySNR p ρBar =
      fun ω : TwoLinkSRSample ↦ singleLinkSNR p ρBar ω.1 + singleLinkSNR p ρBar ω.2 from
    funext (perfectCSIRelaySNR_eq_sum p ρBar), twoLinkSRMeasure_def]
  exact hasLaw_prod_add (isProbabilityMeasure_srSingleSNRMeasure p hρ) _ hmeas1
    (hasLaw_singleLinkSNR p hρ) (conv_singleLinkSNR_eq p hρ)

/-- Under `0 < \bar{ρ}`, `perfectCSIRelaySNRMeasure p \bar{ρ}` is a Borel probability measure. -/
theorem isProbabilityMeasure_perfectCSIRelaySNRMeasure
    (p : SRChannelParams) {ρBar : ℝ} (hρ : 0 < ρBar) :
    IsProbabilityMeasure (perfectCSIRelaySNRMeasure p ρBar) :=
  (hasLaw_perfectCSIRelaySNR p hρ).isProbabilityMeasure_iff.1
    (isProbabilityMeasure_twoLinkSRMeasure p)

/-! ### Section III-B: Imperfect CSI EGC Precoder, Amplitude Sum, and Relay SNR (Eqs. (12)–(18)) -/

/-- Phase-only equal-gain combining (EGC) precoding vector
`\boldsymbol{w}_{\mathrm{imp}} = \frac{1}{\sqrt{2}}[e^{-j\theta_1}, e^{-j\theta_2}]^T` with
`\theta_i = \arg(h_i)` (Eq. (12) of `arXiv:2212.06712v1`). -/
def imperfectCSIPrecoder (h : ℂ × ℂ) : ℂ × ℂ :=
  (Complex.exp (-Complex.I * Complex.arg h.1) / (Real.sqrt 2 : ℂ),
    Complex.exp (-Complex.I * Complex.arg h.2) / (Real.sqrt 2 : ℂ))

/-- Exact unit-power normalization `\|\boldsymbol{w}_{\mathrm{imp}}\|_2² = 1` for all
`h : ℂ × ℂ`. -/
theorem imperfectCSIPrecoder_normSq (h : ℂ × ℂ) :
    ‖(imperfectCSIPrecoder h).1‖ ^ 2 + ‖(imperfectCSIPrecoder h).2‖ ^ 2 = 1 := by
  have hexp_norm : ∀ θ : ℝ, ‖Complex.exp (-Complex.I * θ)‖ = 1 := fun θ ↦ by
    rw [show -Complex.I * (θ : ℂ) = (((-θ : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  simp only [imperfectCSIPrecoder, norm_div, hexp_norm, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg 2), one_div, inv_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- Effective scalar channel `\boldsymbol{h}^T \boldsymbol{w}_{\mathrm{imp}}` under phase-only EGC
precoding. -/
def imperfectCSICombiningCoeff (h : ℂ × ℂ) : ℂ :=
  h.1 * (imperfectCSIPrecoder h).1 + h.2 * (imperfectCSIPrecoder h).2

/-- Exact cophased combining identity `h_1 w_1 + h_2 w_2 = (|h_1| + |h_2|) / \sqrt{2}` for all
`h : ℂ × ℂ`. -/
theorem imperfectCSICombiningCoeff_eq (h : ℂ × ℂ) :
    imperfectCSICombiningCoeff h = (((‖h.1‖ + ‖h.2‖) / Real.sqrt 2 : ℝ) : ℂ) := by
  have hcoph : ∀ z : ℂ, z * Complex.exp (-Complex.I * Complex.arg z) = (‖z‖ : ℂ) := by
    intro z
    nth_rw 1 [← Complex.norm_mul_exp_arg_mul_I z]
    rw [mul_assoc, ← Complex.exp_add]
    have hzero : (Complex.arg z : ℂ) * Complex.I + -Complex.I * (Complex.arg z : ℂ) = 0 := by ring
    rw [hzero, Complex.exp_zero, mul_one]
  dsimp only [imperfectCSICombiningCoeff, imperfectCSIPrecoder]
  rw [mul_div_assoc', mul_div_assoc', ← add_div, hcoph h.1, hcoph h.2, ← Complex.ofReal_add,
    ← Complex.ofReal_div]

/-- Received baseband signal `y_{sr}` at the relay under phase-only EGC precoding (Eq. (13)). -/
def imperfectCSIRelaySignal (P_s G : ℝ) (h : ℂ × ℂ) (s n : ℂ) : ℂ :=
  ((Real.sqrt (P_s * G) : ℂ) * imperfectCSICombiningCoeff h) * s + n

/-- Exact form `y_{sr} = \sqrt{P_s G / 2} (|h_1| + |h_2|) s + n` of the received signal under
imperfect CSI (Eq. (13) of `arXiv:2212.06712v1`). -/
theorem imperfectCSIRelaySignal_eq {P_s G : ℝ} (hP : 0 ≤ P_s) (hG : 0 ≤ G)
    (h : ℂ × ℂ) (s n : ℂ) :
    imperfectCSIRelaySignal P_s G h s n =
      (Real.sqrt (P_s * G / 2) : ℂ) * ((‖h.1‖ + ‖h.2‖ : ℝ) : ℂ) * s + n := by
  rw [imperfectCSIRelaySignal, imperfectCSICombiningCoeff_eq, ← Complex.ofReal_mul]
  congr 2
  rw [← Complex.ofReal_mul, Complex.ofReal_inj, Real.sqrt_div (mul_nonneg hP hG) 2]
  ring

/-- Total channel amplitude `h_t = |h_{sr,1}| + |h_{sr,2}|` on `TwoLinkSRSample` (Eq. (14)). -/
def totalChannelAmplitude (p : SRChannelParams) (ω : TwoLinkSRSample) : ℝ :=
  ‖srChannel1 p ω‖ + ‖srChannel2 p ω‖

/-- Definitional evaluation of `totalChannelAmplitude`. -/
theorem totalChannelAmplitude_apply (p : SRChannelParams) (ω : TwoLinkSRSample) :
    totalChannelAmplitude p ω = ‖srChannel1 p ω‖ + ‖srChannel2 p ω‖ :=
  rfl

/-- Instantaneous relay SNR `\Lambda_r^{\mathrm{imp}} = (\bar{ρ}/2) h_t²` under imperfect CSI
(Eq. (14) of `arXiv:2212.06712v1`). -/
def imperfectCSIRelaySNR (p : SRChannelParams) (ρBar : ℝ) (ω : TwoLinkSRSample) : ℝ :=
  (ρBar / 2) * totalChannelAmplitude p ω ^ 2

/-- Definitional unfolding of `imperfectCSIRelaySNR`. -/
theorem imperfectCSIRelaySNR_apply (p : SRChannelParams) (ρBar : ℝ) (ω : TwoLinkSRSample) :
    imperfectCSIRelaySNR p ρBar ω = (ρBar / 2) * totalChannelAmplitude p ω ^ 2 :=
  rfl

/-- Pathwise power dominance: `\Lambda_r^{\mathrm{imp}}(\omega) ≤ \Lambda_r^{\mathrm{perf}}(\omega)`
for every sample `\omega` (Section III-B, line 152). -/
theorem imperfectCSIRelaySNR_le_perfect (p : SRChannelParams) {ρBar : ℝ} (hρ : 0 ≤ ρBar)
    (ω : TwoLinkSRSample) :
    imperfectCSIRelaySNR p ρBar ω ≤ perfectCSIRelaySNR p ρBar ω := by
  rw [imperfectCSIRelaySNR, totalChannelAmplitude, perfectCSIRelaySNR_eq_sum,
    singleLinkSNR, singleLinkSNR, srChannel1, srChannel2]
  nlinarith [sq_nonneg (‖srBasebandChannel p ω.1‖ - ‖srBasebandChannel p ω.2‖)]

/-- Strict pathwise power dominance
`\Lambda_r^{\mathrm{imp}}(\omega) < \Lambda_r^{\mathrm{perf}}(\omega)` whenever
`|h_{sr,1}(\omega)| ≠ |h_{sr,2}(\omega)|`. -/
theorem imperfectCSIRelaySNR_lt_perfect_of_ne (p : SRChannelParams) {ρBar : ℝ} (hρ : 0 < ρBar)
    {ω : TwoLinkSRSample} (hne : ‖srChannel1 p ω‖ ≠ ‖srChannel2 p ω‖) :
    imperfectCSIRelaySNR p ρBar ω < perfectCSIRelaySNR p ρBar ω := by
  rw [srChannel1, srChannel2] at hne
  rw [imperfectCSIRelaySNR, totalChannelAmplitude, perfectCSIRelaySNR_eq_sum,
    singleLinkSNR, singleLinkSNR, srChannel1, srChannel2]
  have hsq : 0 < (‖srBasebandChannel p ω.1‖ - ‖srBasebandChannel p ω.2‖) ^ 2 :=
    sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  nlinarith

/-- Almost-sure strict dominance `\Lambda_r^{\mathrm{imp}} < \Lambda_r^{\mathrm{perf}}` under the
product probability measure `twoLinkSRMeasure p`. -/
theorem ae_imperfectCSIRelaySNR_lt_perfect (p : SRChannelParams) {ρBar : ℝ} (hρ : 0 < ρBar) :
    ∀ᵐ ω ∂(twoLinkSRMeasure p),
      imperfectCSIRelaySNR p ρBar ω < perfectCSIRelaySNR p ρBar ω := by
  have hae_ne : ∀ᵐ ω ∂(twoLinkSRMeasure p), ‖srChannel1 p ω‖ ≠ ‖srChannel2 p ω‖ := by
    have hlaw1 : ProbabilityTheory.HasLaw (fun ω : SRSample ↦ ‖srBasebandChannel p ω‖)
        (srAmpMeasure p) (srSampleMeasure p) := hasLaw_norm_srBasebandChannel p
    have hdiag : twoLinkSRMeasure p {ω : TwoLinkSRSample | ‖srChannel1 p ω‖ = ‖srChannel2 p ω‖} =
        0 := by
      let φ : TwoLinkSRSample → ℝ × ℝ :=
        Prod.map (fun ω ↦ ‖srBasebandChannel p ω‖) (fun ω ↦ ‖srBasebandChannel p ω‖)
      have hmeas_n : Measurable (fun ω : SRSample ↦ ‖srBasebandChannel p ω‖) :=
        (measurable_srBasebandChannel' p).norm
      have hpre : {ω : TwoLinkSRSample | ‖srChannel1 p ω‖ = ‖srChannel2 p ω‖} =
          φ ⁻¹' {z : ℝ × ℝ | z.1 = z.2} := rfl
      have hmeas_diag : MeasurableSet {z : ℝ × ℝ | z.1 = z.2} :=
        measurableSet_eq_fun measurable_fst measurable_snd
      rw [hpre, ← Measure.map_apply (hmeas_n.prodMap hmeas_n) hmeas_diag, twoLinkSRMeasure,
        ← Measure.map_prod_map (srSampleMeasure p) (srSampleMeasure p) hmeas_n hmeas_n,
        hlaw1.map_eq, Measure.prod_apply hmeas_diag]
      refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only
      have hpre_y : Prod.mk y ⁻¹' {z : ℝ × ℝ | z.1 = z.2} = ({y} : Set ℝ) := by
        ext z
        simp [eq_comm]
      rw [hpre_y, srAmpMeasure_def, withDensity_apply _ (measurableSet_singleton y),
        Measure.restrict_singleton, Real.volume_singleton, zero_smul, lintegral_zero_measure]
      rfl
    rw [ae_iff]
    simpa [not_not] using hdiag
  filter_upwards [hae_ne] with ω hne
  exact imperfectCSIRelaySNR_lt_perfect_of_ne p hρ hne

/-- Closed-form probability density function `f_{H_t}(x)` of the channel amplitude sum
`h_t = |h_{sr,1}| + |h_{sr,2}|` in Eq. (17) (`\label{eq:Ht}`) of `arXiv:2212.06712v1`. -/
def amplitudeSumPDF (p : SRChannelParams) (x : ℝ) : ℝ :=
  if 0 ≤ x then
    ∑ k₁ ∈ Finset.range p.m, ∑ k₂ ∈ Finset.range p.m,
      ∑ b₁ ∈ Finset.range (2 * k₁ + 2), ∑ b₂ ∈ Finset.range (2 * k₂ + 2),
        srAlpha p k₁ * srAlpha p k₂ *
          (Nat.choose (2 * k₁ + 1) b₁ : ℝ) * (Nat.choose (2 * k₂ + 1) b₂ : ℝ) *
          (((-1 : ℝ) ^ b₁ + (-1 : ℝ) ^ b₂) /
            (2 : ℝ) ^ ((2 * k₁ + 2 * k₂ + 1 : ℝ) - ((b₁ + b₂ : ℝ) - 1) / 2)) *
          (1 / (srBeta p) ^ (((b₁ + b₂ : ℝ) + 1) / 2)) *
          x ^ (2 * k₁ + 2 * k₂ + 2 - b₁ - b₂) *
          Real.exp (-srBeta p * (x ^ 2 / 2)) *
          TauCeti.lowerIncompleteGamma (((b₁ + b₂ : ℝ) + 1) / 2) (srBeta p * x ^ 2 / 2)
  else 0

private lemma integral_pow_mul_exp_neg_quad (n : ℕ) {β c : ℝ} (hβ : 0 < β) (hc : 0 ≤ c) :
    ∫ u in (-c)..c, u ^ n * Real.exp (-2 * β * u ^ 2) =
      (((1 : ℝ) + (-1 : ℝ) ^ n) /
        (2 * (2 * β) ^ (((n : ℝ) + 1) / 2))) *
        TauCeti.lowerIncompleteGamma (((n : ℝ) + 1) / 2) (2 * β * c ^ 2) := by
  have hcont : Continuous (fun u : ℝ ↦ u ^ n * Real.exp (-2 * β * u ^ 2)) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-c) 0) (hcont.intervalIntegrable 0 c)]
  have hleft : ∫ u in (-c)..0, u ^ n * Real.exp (-2 * β * u ^ 2) =
      (-1 : ℝ) ^ n * ∫ u in (0 : ℝ)..c, u ^ n * Real.exp (-2 * β * u ^ 2) := by
    have hcomp := intervalIntegral.integral_comp_neg
      (fun u : ℝ ↦ u ^ n * Real.exp (-2 * β * u ^ 2)) (a := 0) (b := c)
    simp only [neg_zero] at hcomp
    have hcongr : (fun u : ℝ ↦ (-u) ^ n * Real.exp (-2 * β * (-u) ^ 2)) =
        fun u : ℝ ↦ (-1 : ℝ) ^ n * (u ^ n * Real.exp (-2 * β * u ^ 2)) := by
      ext u
      rw [neg_sq, neg_pow]
      ring
    rw [hcongr, intervalIntegral.integral_const_mul] at hcomp
    exact hcomp.symm
  rw [hleft]
  have hs : (0 : ℝ) < ((n : ℝ) + 1) / 2 := by positivity
  have hexp_pos : (0 : ℝ) < 2 * β := by positivity
  have hsub : (2 * (2 * β) ^ (((n : ℝ) + 1) / 2)) *
      (∫ u in (0 : ℝ)..c, u ^ n * Real.exp (-2 * β * u ^ 2)) =
      TauCeti.lowerIncompleteGamma (((n : ℝ) + 1) / 2) (2 * β * c ^ 2) := by
    rw [TauCeti.lowerIncompleteGamma_eq_integral (by positivity),
      ← intervalIntegral.integral_const_mul]
    have hch := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
      (a := (0 : ℝ)) (b := c)
      (f := fun u : ℝ ↦ 2 * β * u ^ 2)
      (f' := fun u : ℝ ↦ 4 * β * u)
      (g := fun v : ℝ ↦ v ^ ((((n : ℝ) + 1) / 2) - 1) * Real.exp (-v))
      (continuousOn_const.mul (continuousOn_pow 2))
      (fun u _ ↦ by
        convert ((hasDerivAt_pow 2 u).const_mul (2 * β)) using 1
        ring)
      (fun u hu ↦ by
        rw [min_eq_left hc, max_eq_right hc] at hu
        exact mul_nonneg (by positivity) hu.1.le)
    simp only [zero_pow two_ne_zero, mul_zero] at hch
    rw [← hch, intervalIntegral.integral_of_le hc, intervalIntegral.integral_of_le hc]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    have hu_pos : 0 < u := hu.1
    simp only [Function.comp_apply, smul_eq_mul]
    have hu2 : (u ^ 2) ^ ((((n : ℝ) + 1) / 2) - 1) = u ^ ((n : ℝ) - 1) := by
      rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu_pos.le]
      congr 1; push_cast; ring
    have hun : (u ^ n : ℝ) = u ^ (n : ℝ) := (Real.rpow_natCast u n).symm
    have hbase : (2 * β) ^ (((n : ℝ) + 1) / 2) =
        (2 * β) ^ ((((n : ℝ) + 1) / 2) - 1) * (2 * β) := by
      have hp : (((n : ℝ) + 1) / 2) = ((((n : ℝ) + 1) / 2) - 1) + 1 := by ring
      nth_rw 1 [hp]
      exact (Real.rpow_add hexp_pos _ 1).trans (by rw [Real.rpow_one])
    have hu_fac : u ^ ((n : ℝ) - 1) * u = u ^ (n : ℝ) := by
      nth_rw 2 [← Real.rpow_one u]
      rw [← Real.rpow_add hu_pos]
      congr 1; ring
    rw [Real.mul_rpow hexp_pos.le (sq_nonneg u), hu2, hun, hbase]
    calc
      2 * ((2 * β) ^ ((((n : ℝ) + 1) / 2) - 1) * (2 * β)) *
          (u ^ (n : ℝ) * Real.exp (-2 * β * u ^ 2))
        = (4 * β) * (2 * β) ^ ((((n : ℝ) + 1) / 2) - 1) *
            u ^ (n : ℝ) * Real.exp (-(2 * β * u ^ 2)) := by
          rw [show -2 * β * u ^ 2 = -(2 * β * u ^ 2) by ring]
          ring
      _ = (4 * β) * (2 * β) ^ ((((n : ℝ) + 1) / 2) - 1) *
            (u ^ ((n : ℝ) - 1) * u) * Real.exp (-(2 * β * u ^ 2)) := by rw [hu_fac]
      _ = _ := by ring
  have hden : 2 * (2 * β) ^ (((n : ℝ) + 1) / 2) ≠ 0 := by positivity
  calc
    (-1 : ℝ) ^ n * (∫ u in (0 : ℝ)..c, u ^ n * Real.exp (-2 * β * u ^ 2)) +
        ∫ u in (0 : ℝ)..c, u ^ n * Real.exp (-2 * β * u ^ 2)
      = ((1 : ℝ) + (-1 : ℝ) ^ n) *
          (∫ u in (0 : ℝ)..c, u ^ n * Real.exp (-2 * β * u ^ 2)) := by ring
    _ = (((1 : ℝ) + (-1 : ℝ) ^ n) / (2 * (2 * β) ^ (((n : ℝ) + 1) / 2))) *
          ((2 * (2 * β) ^ (((n : ℝ) + 1) / 2)) *
            ∫ u in (0 : ℝ)..c, u ^ n * Real.exp (-2 * β * u ^ 2)) := by
          field_simp
    _ = _ := by rw [hsub]

/-- Exact convolution identity `(f_{|H_{sr,1}|} * f_{|H_{sr,2}|})(x) = f_{H_t}(x)`
establishing Eq. (17) (`\label{eq:Ht}`) of `arXiv:2212.06712v1`. -/
theorem convolution_srAmpPDF_eq_amplitudeSumPDF (p : SRChannelParams) (x : ℝ) :
    ConvolutionExistsAt (srAmpPDF p) (srAmpPDF p) x (ContinuousLinearMap.mul ℝ ℝ) volume ∧
      (srAmpPDF p ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] srAmpPDF p) x =
        amplitudeSumPDF p x := by
  have hint_pos : ∀ y : ℝ, 0 ≤ y →
      IntervalIntegrable (fun t ↦ srAmpPDF p t * srAmpPDF p (y - t)) volume 0 y := by
    intro y hy
    let g : ℝ → ℝ := fun t ↦
      (∑ k₁ ∈ Finset.range p.m,
        2 * srAlpha p k₁ * t ^ (2 * k₁ + 1) * Real.exp (-srBeta p * t ^ 2)) *
      (∑ k₂ ∈ Finset.range p.m,
        2 * srAlpha p k₂ * (y - t) ^ (2 * k₂ + 1) * Real.exp (-srBeta p * (y - t) ^ 2))
    have hon : IntegrableOn g (Set.Ioc 0 y) volume :=
      (Continuous.continuousOn (by fun_prop : Continuous g)).integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hy).mpr
      (hon.congr_fun ?_ measurableSet_Ioc)
    intro t ht
    rcases ht.2.eq_or_lt with rfl | hlt
    · simp [g, srAmpPDF_def, sub_self]
    · have hsub_pos : 0 < y - t := sub_pos.mpr hlt
      dsimp only [g]
      rw [srAmpPDF_def, srAmpPDF_def, srSqPDF_def, srSqPDF_def,
        ite_eq_left ht.1, ite_eq_left hsub_pos, ite_eq_left (sq_nonneg t),
        ite_eq_left (sq_nonneg (y - t))]
      congr 1 <;> rw [Finset.mul_sum] <;> refine Finset.sum_congr rfl fun k _ ↦ ?_
      · rw [← pow_mul t 2 k]; ring
      · rw [← pow_mul (y - t) 2 k]; ring
  obtain ⟨hex, hconv⟩ := convolution_eq_intervalIntegral
    (fun y hy ↦ srAmpPDF_of_nonpos p hy.le)
    (fun y hy ↦ srAmpPDF_of_nonpos p hy.le)
    hint_pos x
  refine ⟨hex, hconv.trans ?_⟩
  rw [amplitudeSumPDF]
  by_cases hx : 0 ≤ x
  · rw [ite_eq_left hx, ite_eq_left hx]
    have hcongr : (∫ t in (0 : ℝ)..x, srAmpPDF p t * srAmpPDF p (x - t)) =
        ∫ t in (0 : ℝ)..x, ∑ k₁ ∈ Finset.range p.m, ∑ k₂ ∈ Finset.range p.m,
          4 * srAlpha p k₁ * srAlpha p k₂ *
            (t ^ (2 * k₁ + 1) * (x - t) ^ (2 * k₂ + 1) *
              Real.exp (-srBeta p * (t ^ 2 + (x - t) ^ 2))) := by
      rw [intervalIntegral.integral_of_le hx, intervalIntegral.integral_of_le hx]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      rcases ht.2.eq_or_lt with rfl | hlt
      · simp [srAmpPDF_def, sub_self]
      · have hsub_pos : 0 < x - t := sub_pos.mpr hlt
        rw [srAmpPDF_def, srAmpPDF_def, srSqPDF_def, srSqPDF_def,
          ite_eq_left ht.1, ite_eq_left hsub_pos, ite_eq_left (sq_nonneg t),
          ite_eq_left (sq_nonneg (x - t)), Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
        have hexp : Real.exp (-srBeta p * t ^ 2) * Real.exp (-srBeta p * (x - t) ^ 2) =
            Real.exp (-srBeta p * (t ^ 2 + (x - t) ^ 2)) := by
          rw [← Real.exp_add]; congr 1; ring
        have hp1 : (t ^ 2) ^ k₁ = t ^ (2 * k₁) := (pow_mul t 2 k₁).symm
        have hp2 : ((x - t) ^ 2) ^ k₂ = (x - t) ^ (2 * k₂) := (pow_mul (x - t) 2 k₂).symm
        rw [hp1, hp2]
        calc
          2 * t * (srAlpha p k₁ * t ^ (2 * k₁) * Real.exp (-srBeta p * t ^ 2)) *
              (2 * (x - t) *
                (srAlpha p k₂ * (x - t) ^ (2 * k₂) * Real.exp (-srBeta p * (x - t) ^ 2)))
            = 4 * srAlpha p k₁ * srAlpha p k₂ *
                (t ^ (2 * k₁ + 1) * (x - t) ^ (2 * k₂ + 1) *
                  (Real.exp (-srBeta p * t ^ 2) * Real.exp (-srBeta p * (x - t) ^ 2))) := by ring
          _ = _ := by rw [hexp]
    rw [hcongr]
    have hshift := intervalIntegral.integral_comp_add_right
      (fun t : ℝ ↦ ∑ k₁ ∈ Finset.range p.m, ∑ k₂ ∈ Finset.range p.m,
        4 * srAlpha p k₁ * srAlpha p k₂ *
          (t ^ (2 * k₁ + 1) * (x - t) ^ (2 * k₂ + 1) *
            Real.exp (-srBeta p * (t ^ 2 + (x - t) ^ 2))))
      (x / 2) (a := -(x / 2)) (b := x / 2)
    have ha_eq : -(x / 2) + x / 2 = 0 := by ring
    have hb_eq : x / 2 + x / 2 = x := by ring
    rw [ha_eq, hb_eq] at hshift
    rw [← hshift]
    let F : ℕ → ℕ → ℕ → ℕ → ℝ → ℝ := fun k₁ k₂ b₁ b₂ u ↦
      (4 * srAlpha p k₁ * srAlpha p k₂ *
        (Nat.choose (2 * k₁ + 1) b₁ : ℝ) * (Nat.choose (2 * k₂ + 1) b₂ : ℝ) *
        (x / 2) ^ (2 * k₁ + 2 * k₂ + 2 - b₁ - b₂) * (-1 : ℝ) ^ b₂ *
        Real.exp (-srBeta p * (x ^ 2 / 2))) *
        (u ^ (b₁ + b₂) * Real.exp (-2 * srBeta p * u ^ 2))
    have hexpand : ∀ u : ℝ,
        (∑ k₁ ∈ Finset.range p.m, ∑ k₂ ∈ Finset.range p.m,
          4 * srAlpha p k₁ * srAlpha p k₂ *
            ((u + x / 2) ^ (2 * k₁ + 1) * (x - (u + x / 2)) ^ (2 * k₂ + 1) *
              Real.exp (-srBeta p * ((u + x / 2) ^ 2 + (x - (u + x / 2)) ^ 2)))) =
        ∑ k₁ ∈ Finset.range p.m, ∑ k₂ ∈ Finset.range p.m,
          ∑ b₁ ∈ Finset.range (2 * k₁ + 2), ∑ b₂ ∈ Finset.range (2 * k₂ + 2),
            F k₁ k₂ b₁ b₂ u := by
      intro u
      refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ ?_
      have hbin1 : (u + x / 2) ^ (2 * k₁ + 1) =
          ∑ b₁ ∈ Finset.range (2 * k₁ + 2),
            u ^ b₁ * (x / 2) ^ (2 * k₁ + 1 - b₁) * (Nat.choose (2 * k₁ + 1) b₁ : ℝ) := by
        simpa [Nat.succ_eq_add_one] using add_pow u (x / 2) (2 * k₁ + 1)
      have hbin2 : (x - (u + x / 2)) ^ (2 * k₂ + 1) =
          ∑ b₂ ∈ Finset.range (2 * k₂ + 2),
            (-u) ^ b₂ * (x / 2) ^ (2 * k₂ + 1 - b₂) * (Nat.choose (2 * k₂ + 1) b₂ : ℝ) := by
        rw [show x - (u + x / 2) = -u + x / 2 by ring]
        simpa [Nat.succ_eq_add_one] using add_pow (-u) (x / 2) (2 * k₂ + 1)
      have hexp_u : Real.exp (-srBeta p * ((u + x / 2) ^ 2 + (x - (u + x / 2)) ^ 2)) =
          Real.exp (-srBeta p * (x ^ 2 / 2)) * Real.exp (-2 * srBeta p * u ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hbin1, hbin2, hexp_u, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b₁ hb₁ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b₂ hb₂ ↦ ?_
      have hb₁' : b₁ ≤ 2 * k₁ + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb₁)
      have hb₂' : b₂ ≤ 2 * k₂ + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb₂)
      have hpow_x : (x / 2) ^ (2 * k₁ + 1 - b₁) * (x / 2) ^ (2 * k₂ + 1 - b₂) =
          (x / 2) ^ (2 * k₁ + 2 * k₂ + 2 - b₁ - b₂) := by
        rw [← pow_add]; congr 1; omega
      dsimp only [F]
      rw [neg_pow u b₂]
      calc
        4 * srAlpha p k₁ * srAlpha p k₂ *
            (u ^ b₁ * (x / 2) ^ (2 * k₁ + 1 - b₁) * (Nat.choose (2 * k₁ + 1) b₁ : ℝ) *
              ((-1 : ℝ) ^ b₂ * u ^ b₂ * (x / 2) ^ (2 * k₂ + 1 - b₂) *
                (Nat.choose (2 * k₂ + 1) b₂ : ℝ)) *
              (Real.exp (-srBeta p * (x ^ 2 / 2)) * Real.exp (-2 * srBeta p * u ^ 2)))
          = 4 * srAlpha p k₁ * srAlpha p k₂ *
              (Nat.choose (2 * k₁ + 1) b₁ : ℝ) * (Nat.choose (2 * k₂ + 1) b₂ : ℝ) *
              ((x / 2) ^ (2 * k₁ + 1 - b₁) * (x / 2) ^ (2 * k₂ + 1 - b₂)) * (-1 : ℝ) ^ b₂ *
              Real.exp (-srBeta p * (x ^ 2 / 2)) *
              ((u ^ b₁ * u ^ b₂) * Real.exp (-2 * srBeta p * u ^ 2)) := by ring
        _ = _ := by rw [hpow_x, ← pow_add]
    simp_rw [hexpand]
    have hcont_term : ∀ k₁ k₂ b₁ b₂ : ℕ,
        IntervalIntegrable (F k₁ k₂ b₁ b₂) volume (-(x / 2)) (x / 2) :=
      fun _ _ _ _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral_sum' (Finset.range p.m)
      (fun k₁ u ↦ ∑ k₂ ∈ Finset.range p.m,
        ∑ b₁ ∈ Finset.range (2 * k₁ + 2), ∑ b₂ ∈ Finset.range (2 * k₂ + 2), F k₁ k₂ b₁ b₂ u)
      (-(x / 2)) (x / 2)
      (fun k₁ _ ↦ intervalIntegrable_sum_apply _ _ _ _ fun k₂ _ ↦
        intervalIntegrable_sum_apply _ _ _ _ fun b₁ _ ↦
        intervalIntegrable_sum_apply _ _ _ _ fun b₂ _ ↦ hcont_term k₁ k₂ b₁ b₂)]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [intervalIntegral_sum' (Finset.range p.m)
      (fun k₂ u ↦ ∑ b₁ ∈ Finset.range (2 * k₁ + 2),
        ∑ b₂ ∈ Finset.range (2 * k₂ + 2), F k₁ k₂ b₁ b₂ u)
      (-(x / 2)) (x / 2)
      (fun k₂ _ ↦ intervalIntegrable_sum_apply _ _ _ _ fun b₁ _ ↦
        intervalIntegrable_sum_apply _ _ _ _ fun b₂ _ ↦ hcont_term k₁ k₂ b₁ b₂)]
    refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    rw [intervalIntegral_sum' (Finset.range (2 * k₁ + 2))
      (fun b₁ u ↦ ∑ b₂ ∈ Finset.range (2 * k₂ + 2), F k₁ k₂ b₁ b₂ u)
      (-(x / 2)) (x / 2)
      (fun b₁ _ ↦ intervalIntegrable_sum_apply _ _ _ _ fun b₂ _ ↦ hcont_term k₁ k₂ b₁ b₂)]
    refine Finset.sum_congr rfl fun b₁ hb₁ ↦ ?_
    rw [intervalIntegral_sum' (Finset.range (2 * k₂ + 2))
      (fun b₂ u ↦ F k₁ k₂ b₁ b₂ u) (-(x / 2)) (x / 2)
      (fun b₂ _ ↦ hcont_term k₁ k₂ b₁ b₂)]
    refine Finset.sum_congr rfl fun b₂ hb₂ ↦ ?_
    have hb₁' : b₁ ≤ 2 * k₁ + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb₁)
    have hb₂' : b₂ ≤ 2 * k₂ + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb₂)
    dsimp only [F]
    rw [intervalIntegral.integral_const_mul,
      integral_pow_mul_exp_neg_quad (b₁ + b₂) (srBeta_pos p) (by positivity)]
    have harg : 2 * srBeta p * (x / 2) ^ 2 = srBeta p * x ^ 2 / 2 := by ring
    rw [harg]
    have hsign : (-1 : ℝ) ^ b₂ * ((1 : ℝ) + (-1 : ℝ) ^ (b₁ + b₂)) =
        (-1 : ℝ) ^ b₁ + (-1 : ℝ) ^ b₂ := by
      rcases Nat.even_or_odd' b₁ with ⟨q₁, rfl | rfl⟩ <;>
        rcases Nat.even_or_odd' b₂ with ⟨q₂, rfl | rfl⟩ <;>
        simp [pow_add, pow_mul]
    have hbeta_pos : 0 < srBeta p := srBeta_pos p
    have hrpow_beta : (2 * srBeta p) ^ ((((b₁ + b₂ : ℕ) : ℝ) + 1) / 2) =
        (2 : ℝ) ^ (((b₁ + b₂ : ℝ) + 1) / 2) * (srBeta p) ^ (((b₁ + b₂ : ℝ) + 1) / 2) := by
      rw [← Nat.cast_add, Real.mul_rpow two_pos.le hbeta_pos.le, Nat.cast_add]
    have hpow2 : (2 : ℝ) ^ (2 * k₁ + 2 * k₂ + 2 - b₁ - b₂) *
        (2 * (2 : ℝ) ^ (((b₁ + b₂ : ℝ) + 1) / 2)) =
        4 * (2 : ℝ) ^ ((2 * k₁ + 2 * k₂ + 1 : ℝ) - ((b₁ + b₂ : ℝ) - 1) / 2) := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      have h1 : (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := by norm_num
      rw [← Real.rpow_natCast (2 : ℝ), h4]
      nth_rw 2 [h1]
      rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos,
        Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      congr 1; push_cast; ring
    have hxpow : (x / 2) ^ (2 * k₁ + 2 * k₂ + 2 - b₁ - b₂) =
        x ^ (2 * k₁ + 2 * k₂ + 2 - b₁ - b₂) / (2 : ℝ) ^ (2 * k₁ + 2 * k₂ + 2 - b₁ - b₂) :=
      div_pow x 2 _
    rw [hrpow_beta, hxpow, Nat.cast_add]
    calc
      4 * srAlpha p k₁ * srAlpha p k₂ *
          (Nat.choose (2 * k₁ + 1) b₁ : ℝ) * (Nat.choose (2 * k₂ + 1) b₂ : ℝ) *
          (x ^ (2 * k₁ + 2 * k₂ + 2 - b₁ - b₂) / (2 : ℝ) ^ (2 * k₁ + 2 * k₂ + 2 - b₁ - b₂)) *
          (-1 : ℝ) ^ b₂ * Real.exp (-srBeta p * (x ^ 2 / 2)) *
          ((((1 : ℝ) + (-1 : ℝ) ^ (b₁ + b₂)) /
            (2 * ((2 : ℝ) ^ (((b₁ + b₂ : ℝ) + 1) / 2) *
              (srBeta p) ^ (((b₁ + b₂ : ℝ) + 1) / 2)))) *
            TauCeti.lowerIncompleteGamma (((b₁ + b₂ : ℝ) + 1) / 2) (srBeta p * x ^ 2 / 2))
        = srAlpha p k₁ * srAlpha p k₂ *
            (Nat.choose (2 * k₁ + 1) b₁ : ℝ) * (Nat.choose (2 * k₂ + 1) b₂ : ℝ) *
            (((-1 : ℝ) ^ b₂ * ((1 : ℝ) + (-1 : ℝ) ^ (b₁ + b₂))) * 4 /
              ((2 : ℝ) ^ (2 * k₁ + 2 * k₂ + 2 - b₁ - b₂) *
                (2 * (2 : ℝ) ^ (((b₁ + b₂ : ℝ) + 1) / 2)))) *
            (1 / (srBeta p) ^ (((b₁ + b₂ : ℝ) + 1) / 2)) *
            x ^ (2 * k₁ + 2 * k₂ + 2 - b₁ - b₂) * Real.exp (-srBeta p * (x ^ 2 / 2)) *
            TauCeti.lowerIncompleteGamma (((b₁ + b₂ : ℝ) + 1) / 2) (srBeta p * x ^ 2 / 2) := by
          ring
      _ = _ := by
          rw [hsign, hpow2, show ((-1 : ℝ) ^ b₁ + (-1 : ℝ) ^ b₂) * 4 /
            (4 * (2 : ℝ) ^ ((2 * k₁ + 2 * k₂ + 1 : ℝ) - ((b₁ + b₂ : ℝ) - 1) / 2)) =
            ((-1 : ℝ) ^ b₁ + (-1 : ℝ) ^ b₂) /
              (2 : ℝ) ^ ((2 * k₁ + 2 * k₂ + 1 : ℝ) - ((b₁ + b₂ : ℝ) - 1) / 2) by
              rw [mul_comm (4 : ℝ) _, mul_div_mul_right _ _ (by norm_num)]]
  · rw [ite_eq_right hx, ite_eq_right hx]

/-- Nonnegativity of `amplitudeSumPDF p x` for all `x : ℝ`. -/
theorem amplitudeSumPDF_nonneg (p : SRChannelParams) (x : ℝ) :
    0 ≤ amplitudeSumPDF p x := by
  rw [← (convolution_srAmpPDF_eq_amplitudeSumPDF p x).2, convolution_def]
  exact integral_nonneg fun t ↦ mul_nonneg (srAmpPDF_nonneg p t) (srAmpPDF_nonneg p (x - t))

/-- Vanishing of `amplitudeSumPDF p x` for `x < 0`. -/
@[simp]
theorem amplitudeSumPDF_of_neg (p : SRChannelParams) {x : ℝ} (hx : x < 0) :
    amplitudeSumPDF p x = 0 :=
  ite_eq_right (not_le.mpr hx)

/-- Measurability of `amplitudeSumPDF p`. -/
@[fun_prop]
theorem measurable_amplitudeSumPDF (p : SRChannelParams) :
    Measurable (amplitudeSumPDF p) := by
  refine Measurable.ite measurableSet_Ici ?_ measurable_const
  refine Finset.measurable_sum _ fun k₁ _ ↦ Finset.measurable_sum _ fun k₂ _ ↦
    Finset.measurable_sum _ fun b₁ _ ↦ Finset.measurable_sum _ fun b₂ _ ↦ ?_
  have hgam : Measurable fun x : ℝ ↦
      TauCeti.lowerIncompleteGamma (((b₁ + b₂ : ℝ) + 1) / 2) (srBeta p * x ^ 2 / 2) :=
    TauCeti.measurable_lowerIncompleteGamma.comp
      (measurable_const.prodMk ((measurable_const.mul (measurable_id.pow_const 2)).div_const 2))
  exact ((measurable_const.mul (measurable_id.pow_const (2 * k₁ + 2 * k₂ + 2 - b₁ - b₂))).mul
    (Real.measurable_exp.comp (measurable_const.mul ((measurable_id.pow_const 2).div_const 2)))).mul
    hgam

/-- Borel measure on `ℝ` with density `amplitudeSumPDF p` (Eq. (17)). -/
def amplitudeSumMeasure (p : SRChannelParams) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (amplitudeSumPDF p x)

private lemma conv_srAmpMeasure_eq (p : SRChannelParams) :
    (srAmpMeasure p) ∗ (srAmpMeasure p) = amplitudeSumMeasure p := by
  rw [srAmpMeasure_def, amplitudeSumMeasure]
  refine (MeasureTheory.conv_withDensity_ofReal_eq_withDensity_convolution
    (measurable_srAmpPDF p) (measurable_srAmpPDF p)
    (srAmpPDF_nonneg p) (srAmpPDF_nonneg p)
    (Filter.Eventually.of_forall fun x ↦
      (convolution_srAmpPDF_eq_amplitudeSumPDF p x).1)).trans ?_
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [(convolution_srAmpPDF_eq_amplitudeSumPDF p x).2]

/-- Exact law of total channel amplitude `h_t = |h_{sr,1}| + |h_{sr,2}|` (Eq. (17),
`\label{eq:Ht}`): under `twoLinkSRMeasure p`, `totalChannelAmplitude p` has distribution
`amplitudeSumMeasure p` with PDF `amplitudeSumPDF p`. -/
theorem hasLaw_totalChannelAmplitude (p : SRChannelParams) :
    ProbabilityTheory.HasLaw (totalChannelAmplitude p)
      (amplitudeSumMeasure p) (twoLinkSRMeasure p) := by
  rw [twoLinkSRMeasure_def]
  exact hasLaw_prod_add (isProbabilityMeasure_srAmpMeasure p) _
    (measurable_srBasebandChannel' p).norm (hasLaw_norm_srBasebandChannel p)
    (conv_srAmpMeasure_eq p)

/-- `amplitudeSumMeasure p` is a Borel probability measure for every `p : SRChannelParams`. -/
theorem isProbabilityMeasure_amplitudeSumMeasure (p : SRChannelParams) :
    IsProbabilityMeasure (amplitudeSumMeasure p) :=
  (hasLaw_totalChannelAmplitude p).isProbabilityMeasure_iff.1
    (isProbabilityMeasure_twoLinkSRMeasure p)

/-- Closed-form probability density function `f_{\Lambda_r}(x)` of the imperfect-CSI relay SNR
`\Lambda_r^{\mathrm{imp}} = (\bar{ρ}/2) h_t²` in Eq. (18) (`\label{pdf-snr-relay-imperfect}`) of
`arXiv:2212.06712v1`. -/
def imperfectCSIRelaySNRPDF (p : SRChannelParams) (ρBar x : ℝ) : ℝ :=
  if 0 ≤ x then
    ∑ k₁ ∈ Finset.range p.m, ∑ k₂ ∈ Finset.range p.m,
      ∑ b₁ ∈ Finset.range (2 * k₁ + 2), ∑ b₂ ∈ Finset.range (2 * k₂ + 2),
        srSNRAlpha p ρBar k₁ * srSNRAlpha p ρBar k₂ *
          (Nat.choose (2 * k₁ + 1) b₁ : ℝ) * (Nat.choose (2 * k₂ + 1) b₂ : ℝ) *
          (((-1 : ℝ) ^ b₁ + (-1 : ℝ) ^ b₂) / (2 : ℝ) ^ (k₁ + k₂ + 1)) *
          (1 / (srSNRBeta p ρBar) ^ (((b₁ + b₂ : ℝ) + 1) / 2)) *
          x ^ ((k₁ : ℝ) + k₂ - ((b₁ + b₂ : ℝ) - 1) / 2) *
          Real.exp (-srSNRBeta p ρBar * x) *
          TauCeti.lowerIncompleteGamma (((b₁ + b₂ : ℝ) + 1) / 2) (srSNRBeta p ρBar * x)
  else 0

/-- Unfolding equation for `imperfectCSIRelaySNRPDF`. -/
theorem imperfectCSIRelaySNRPDF_def (p : SRChannelParams) (ρBar x : ℝ) :
    imperfectCSIRelaySNRPDF p ρBar x =
      if 0 ≤ x then
        ∑ k₁ ∈ Finset.range p.m, ∑ k₂ ∈ Finset.range p.m,
          ∑ b₁ ∈ Finset.range (2 * k₁ + 2), ∑ b₂ ∈ Finset.range (2 * k₂ + 2),
            srSNRAlpha p ρBar k₁ * srSNRAlpha p ρBar k₂ *
              (Nat.choose (2 * k₁ + 1) b₁ : ℝ) * (Nat.choose (2 * k₂ + 1) b₂ : ℝ) *
              (((-1 : ℝ) ^ b₁ + (-1 : ℝ) ^ b₂) / (2 : ℝ) ^ (k₁ + k₂ + 1)) *
              (1 / (srSNRBeta p ρBar) ^ (((b₁ + b₂ : ℝ) + 1) / 2)) *
              x ^ ((k₁ : ℝ) + k₂ - ((b₁ + b₂ : ℝ) - 1) / 2) *
              Real.exp (-srSNRBeta p ρBar * x) *
              TauCeti.lowerIncompleteGamma (((b₁ + b₂ : ℝ) + 1) / 2) (srSNRBeta p ρBar * x)
      else 0 :=
  rfl

/-- Change-of-variables identity
`f_{\Lambda_r}(x) = (1/\sqrt{2\bar{ρ} x}) f_{H_t}(\sqrt{2x/\bar{ρ}})` on `(0, ∞)` connecting
Eq. (17) (`\label{eq:Ht}`) to Eq. (18) (`\label{pdf-snr-relay-imperfect}`). -/
theorem imperfectCSIRelaySNRPDF_eq_changeOfVars
    (p : SRChannelParams) {ρBar : ℝ} (hρ : 0 < ρBar) {x : ℝ} (hx : 0 < x) :
    imperfectCSIRelaySNRPDF p ρBar x =
      (1 / Real.sqrt (2 * ρBar * x)) * amplitudeSumPDF p (Real.sqrt (2 * x / ρBar)) := by
  have hy_pos : 0 < Real.sqrt (2 * x / ρBar) := Real.sqrt_pos.mpr (by positivity)
  rw [imperfectCSIRelaySNRPDF, ite_eq_left hx.le, amplitudeSumPDF, ite_eq_left hy_pos.le,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b₁ hb₁ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b₂ hb₂ ↦ ?_
  have hbeta_pos : 0 < srBeta p := srBeta_pos p
  have hgam_arg : srBeta p * Real.sqrt (2 * x / ρBar) ^ 2 / 2 = srSNRBeta p ρBar * x := by
    rw [Real.sq_sqrt (by positivity), srSNRBeta]
    ring
  have hexp_arg : -srBeta p * (Real.sqrt (2 * x / ρBar) ^ 2 / 2) = -((srBeta p / ρBar) * x) := by
    rw [Real.sq_sqrt (by positivity)]
    ring
  rw [hgam_arg, hexp_arg, srSNRAlpha, srSNRAlpha, srSNRBeta]
  have hbeta_rpow : (srBeta p / ρBar) ^ (((b₁ + b₂ : ℝ) + 1) / 2) =
      (srBeta p) ^ (((b₁ + b₂ : ℝ) + 1) / 2) / ρBar ^ (((b₁ + b₂ : ℝ) + 1) / 2) :=
    Real.div_rpow hbeta_pos.le hρ.le _
  have hsqrt_x : (1 / Real.sqrt (2 * ρBar * x)) =
      (2 : ℝ) ^ (-1 / 2 : ℝ) * ρBar ^ (-1 / 2 : ℝ) * x ^ (-1 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg (by positivity),
      Real.mul_rpow (by positivity) hx.le, Real.mul_rpow two_pos.le hρ.le, neg_div]
  have hb₁' : b₁ ≤ 2 * k₁ + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb₁)
  have hb₂' : b₂ ≤ 2 * k₂ + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb₂)
  set d : ℕ := 2 * k₁ + 2 * k₂ + 2 - b₁ - b₂
  have hdeg_cast : (d : ℝ) = 2 * (k₁ : ℝ) + 2 * (k₂ : ℝ) + 2 - (b₁ : ℝ) - (b₂ : ℝ) := by
    dsimp only [d]
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  have hy_pow : Real.sqrt (2 * x / ρBar) ^ d =
      (2 : ℝ) ^ ((d : ℝ) / 2) * ρBar ^ (-((d : ℝ) / 2)) * x ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ d, ← Real.rpow_mul (by positivity),
      Real.div_rpow (by positivity) hρ.le, Real.mul_rpow two_pos.le hx.le,
      div_eq_mul_inv, ← Real.rpow_neg hρ.le,
      show (1 / 2 : ℝ) * (d : ℝ) = (d : ℝ) / 2 by ring]
    ring
  rw [hbeta_rpow, hsqrt_x, hy_pow, hdeg_cast]
  have hx_comb : x ^ (-1 / 2 : ℝ) * x ^ ((2 * (k₁ : ℝ) + 2 * (k₂ : ℝ) + 2 - b₁ - b₂) / 2) =
      x ^ ((k₁ : ℝ) + k₂ - ((b₁ + b₂ : ℝ) - 1) / 2) := by
    rw [← Real.rpow_add hx]; congr 1; ring
  have h2_comb : (2 : ℝ) ^ (-1 / 2 : ℝ) *
      ((2 : ℝ) ^ ((2 * (k₁ : ℝ) + 2 * (k₂ : ℝ) + 2 - b₁ - b₂) / 2) /
        (2 : ℝ) ^ ((2 * k₁ + 2 * k₂ + 1 : ℝ) - ((b₁ + b₂ : ℝ) - 1) / 2)) =
      1 / (2 : ℝ) ^ (k₁ + k₂ + 1) := by
    rw [← Real.rpow_natCast (2 : ℝ), one_div, ← Real.rpow_neg two_pos.le,
      mul_div_assoc', ← Real.rpow_add two_pos, ← Real.rpow_sub two_pos]
    congr 1; push_cast; ring
  have hρ_comb : ρBar ^ (-1 / 2 : ℝ) *
      ρBar ^ (-((2 * (k₁ : ℝ) + 2 * (k₂ : ℝ) + 2 - b₁ - b₂) / 2)) =
      ρBar ^ (-((k₁ + 1 : ℕ) : ℝ)) * ρBar ^ (-((k₂ + 1 : ℕ) : ℝ)) *
        ρBar ^ (((b₁ + b₂ : ℝ) + 1) / 2) := by
    rw [← Real.rpow_add hρ, ← Real.rpow_add hρ, ← Real.rpow_add hρ]
    congr 1; push_cast; ring
  have hρ_rpow1 : (ρBar ^ (k₁ + 1))⁻¹ = ρBar ^ (-((k₁ + 1 : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast ρBar (k₁ + 1), Real.rpow_neg hρ.le]
  have hρ_rpow2 : (ρBar ^ (k₂ + 1))⁻¹ = ρBar ^ (-((k₂ + 1 : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast ρBar (k₂ + 1), Real.rpow_neg hρ.le]
  rw [div_eq_mul_inv (srAlpha p k₁), div_eq_mul_inv (srAlpha p k₂), hρ_rpow1, hρ_rpow2,
    one_div_div, div_eq_mul_inv (ρBar ^ _)]
  symm
  calc
    (2 : ℝ) ^ (-1 / 2 : ℝ) * ρBar ^ (-1 / 2 : ℝ) * x ^ (-1 / 2 : ℝ) *
        (srAlpha p k₁ * srAlpha p k₂ *
          (Nat.choose (2 * k₁ + 1) b₁ : ℝ) * (Nat.choose (2 * k₂ + 1) b₂ : ℝ) *
          (((-1 : ℝ) ^ b₁ + (-1 : ℝ) ^ b₂) /
            (2 : ℝ) ^ ((2 * k₁ + 2 * k₂ + 1 : ℝ) - ((b₁ + b₂ : ℝ) - 1) / 2)) *
          (1 / (srBeta p) ^ (((b₁ + b₂ : ℝ) + 1) / 2)) *
          ((2 : ℝ) ^ ((2 * (k₁ : ℝ) + 2 * (k₂ : ℝ) + 2 - b₁ - b₂) / 2) *
            ρBar ^ (-((2 * (k₁ : ℝ) + 2 * (k₂ : ℝ) + 2 - b₁ - b₂) / 2)) *
            x ^ ((2 * (k₁ : ℝ) + 2 * (k₂ : ℝ) + 2 - b₁ - b₂) / 2)) *
          Real.exp (-((srBeta p / ρBar) * x)) *
          TauCeti.lowerIncompleteGamma (((b₁ + b₂ : ℝ) + 1) / 2) (srBeta p / ρBar * x))
      = srAlpha p k₁ * srAlpha p k₂ *
          (Nat.choose (2 * k₁ + 1) b₁ : ℝ) * (Nat.choose (2 * k₂ + 1) b₂ : ℝ) *
          ((-1 : ℝ) ^ b₁ + (-1 : ℝ) ^ b₂) *
          ((2 : ℝ) ^ (-1 / 2 : ℝ) *
            ((2 : ℝ) ^ ((2 * (k₁ : ℝ) + 2 * (k₂ : ℝ) + 2 - b₁ - b₂) / 2) /
              (2 : ℝ) ^ ((2 * k₁ + 2 * k₂ + 1 : ℝ) - ((b₁ + b₂ : ℝ) - 1) / 2))) *
          (ρBar ^ (-1 / 2 : ℝ) *
            ρBar ^ (-((2 * (k₁ : ℝ) + 2 * (k₂ : ℝ) + 2 - b₁ - b₂) / 2))) *
          ((srBeta p) ^ (((b₁ + b₂ : ℝ) + 1) / 2))⁻¹ *
          (x ^ (-1 / 2 : ℝ) * x ^ ((2 * (k₁ : ℝ) + 2 * (k₂ : ℝ) + 2 - b₁ - b₂) / 2)) *
          Real.exp (-((srBeta p / ρBar) * x)) *
          TauCeti.lowerIncompleteGamma (((b₁ + b₂ : ℝ) + 1) / 2) (srBeta p / ρBar * x) := by
        ring
    _ = _ := by
        rw [h2_comb, hx_comb, hρ_comb,
          show -((srBeta p / ρBar) * x) = -(srBeta p / ρBar) * x by ring]
        ring

/-- Nonnegativity of `imperfectCSIRelaySNRPDF p ρBar x` for every `x : ℝ` when `0 < ρBar`. -/
theorem imperfectCSIRelaySNRPDF_nonneg (p : SRChannelParams) {ρBar : ℝ} (hρ : 0 < ρBar) (x : ℝ) :
    0 ≤ imperfectCSIRelaySNRPDF p ρBar x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [imperfectCSIRelaySNRPDF, ite_eq_right (not_le.mpr hx)]
  · simp [imperfectCSIRelaySNRPDF]
  · rw [imperfectCSIRelaySNRPDF_eq_changeOfVars p hρ hx]
    exact mul_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _)) (amplitudeSumPDF_nonneg p _)

/-- Vanishing of `imperfectCSIRelaySNRPDF p ρBar x` for `x < 0`. -/
@[simp]
theorem imperfectCSIRelaySNRPDF_of_neg (p : SRChannelParams) (ρBar : ℝ) {x : ℝ} (hx : x < 0) :
    imperfectCSIRelaySNRPDF p ρBar x = 0 :=
  ite_eq_right (not_le.mpr hx)

/-- Measurability of `imperfectCSIRelaySNRPDF p ρBar`. -/
@[fun_prop]
theorem measurable_imperfectCSIRelaySNRPDF (p : SRChannelParams) (ρBar : ℝ) :
    Measurable (imperfectCSIRelaySNRPDF p ρBar) := by
  refine Measurable.ite measurableSet_Ici ?_ measurable_const
  refine Finset.measurable_sum _ fun k₁ _ ↦ Finset.measurable_sum _ fun k₂ _ ↦
    Finset.measurable_sum _ fun b₁ _ ↦ Finset.measurable_sum _ fun b₂ _ ↦ ?_
  have hrp : Measurable fun x : ℝ ↦ x ^ ((k₁ : ℝ) + k₂ - ((b₁ + b₂ : ℝ) - 1) / 2) :=
    measurable_id.pow_const _
  have hgam : Measurable fun x : ℝ ↦
      TauCeti.lowerIncompleteGamma (((b₁ + b₂ : ℝ) + 1) / 2) (srSNRBeta p ρBar * x) :=
    TauCeti.measurable_lowerIncompleteGamma.comp
      (measurable_const.prodMk (measurable_const.mul measurable_id))
  exact ((measurable_const.mul hrp).mul
    (Real.measurable_exp.comp (measurable_const.mul measurable_id))).mul hgam

/-- Borel measure on `ℝ` with density `imperfectCSIRelaySNRPDF p ρBar`. -/
def imperfectCSIRelaySNRMeasure (p : SRChannelParams) (ρBar : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (imperfectCSIRelaySNRPDF p ρBar x)

/-- Unfolding equation for `imperfectCSIRelaySNRMeasure`. -/
theorem imperfectCSIRelaySNRMeasure_def (p : SRChannelParams) (ρBar : ℝ) :
    imperfectCSIRelaySNRMeasure p ρBar =
      volume.withDensity fun x ↦ ENNReal.ofReal (imperfectCSIRelaySNRPDF p ρBar x) :=
  rfl

private lemma intervalIntegrable_imperfectCSIRelaySNRPDF
    (p : SRChannelParams) {ρBar : ℝ} (hρ : 0 < ρBar) (y : ℝ) (hy : 0 < y) :
    IntervalIntegrable (imperfectCSIRelaySNRPDF p ρBar) volume 0 y := by
  have hsum_int : IntervalIntegrable (fun x : ℝ ↦
      ∑ k₁ ∈ Finset.range p.m, ∑ k₂ ∈ Finset.range p.m,
        ∑ b₁ ∈ Finset.range (2 * k₁ + 2), ∑ b₂ ∈ Finset.range (2 * k₂ + 2),
          srSNRAlpha p ρBar k₁ * srSNRAlpha p ρBar k₂ *
            (Nat.choose (2 * k₁ + 1) b₁ : ℝ) * (Nat.choose (2 * k₂ + 1) b₂ : ℝ) *
            (((-1 : ℝ) ^ b₁ + (-1 : ℝ) ^ b₂) / (2 : ℝ) ^ (k₁ + k₂ + 1)) *
            (1 / (srSNRBeta p ρBar) ^ (((b₁ + b₂ : ℝ) + 1) / 2)) *
            x ^ ((k₁ : ℝ) + k₂ - ((b₁ + b₂ : ℝ) - 1) / 2) *
            Real.exp (-srSNRBeta p ρBar * x) *
            TauCeti.lowerIncompleteGamma (((b₁ + b₂ : ℝ) + 1) / 2) (srSNRBeta p ρBar * x))
      volume 0 y := by
    refine intervalIntegrable_sum_apply _ _ 0 y fun k₁ _ ↦
      intervalIntegrable_sum_apply _ _ 0 y fun k₂ _ ↦
      intervalIntegrable_sum_apply _ _ 0 y fun b₁ hb₁ ↦
      intervalIntegrable_sum_apply _ _ 0 y fun b₂ hb₂ ↦ ?_
    have hb₁' : b₁ ≤ 2 * k₁ + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb₁)
    have hb₂' : b₂ ≤ 2 * k₂ + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb₂)
    set C : ℝ := srSNRAlpha p ρBar k₁ * srSNRAlpha p ρBar k₂ *
      (Nat.choose (2 * k₁ + 1) b₁ : ℝ) * (Nat.choose (2 * k₂ + 1) b₂ : ℝ) *
      (((-1 : ℝ) ^ b₁ + (-1 : ℝ) ^ b₂) / (2 : ℝ) ^ (k₁ + k₂ + 1)) *
      (1 / (srSNRBeta p ρBar) ^ (((b₁ + b₂ : ℝ) + 1) / 2))
    set q : ℝ := (k₁ : ℝ) + k₂ - ((b₁ + b₂ : ℝ) - 1) / 2
    set s : ℝ := ((b₁ + b₂ : ℝ) + 1) / 2
    have hq : (-1 : ℝ) < q := by
      have : (b₁ : ℝ) ≤ 2 * k₁ + 1 := by exact_mod_cast hb₁'
      have : (b₂ : ℝ) ≤ 2 * k₂ + 1 := by exact_mod_cast hb₂'
      dsimp only [q]
      linarith
    have hs : (0 : ℝ) < s := by positivity
    have hpow_int : IntervalIntegrable (fun x : ℝ ↦ (|C| * Real.Gamma s) * x ^ q) volume 0 y :=
      (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := y) hq).const_mul _
    refine hpow_int.mono_fun ?_ ?_
    · exact ((measurable_const.mul (measurable_id.pow_const q)).mul
        (Real.measurable_exp.comp (measurable_const.mul measurable_id))).mul
        (TauCeti.measurable_lowerIncompleteGamma.comp
          (measurable_const.prodMk (measurable_const.mul measurable_id))) |>.aestronglyMeasurable
    · refine ae_restrict_of_forall_mem measurableSet_uIoc fun x hx ↦ ?_
      rw [Set.uIoc_of_le hy.le] at hx
      dsimp only
      have hx_pos : 0 < x := hx.1
      have hexp_le : Real.exp (-srSNRBeta p ρBar * x) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [srSNRBeta_pos p hρ])
      have hgam_le : TauCeti.lowerIncompleteGamma s (srSNRBeta p ρBar * x) ≤ Real.Gamma s :=
        TauCeti.lowerIncompleteGamma_le_Gamma hs _
      have hgam_nn : 0 ≤ TauCeti.lowerIncompleteGamma s (srSNRBeta p ρBar * x) :=
        TauCeti.lowerIncompleteGamma_nonneg s _
      have hGamma_pos : 0 < Real.Gamma s := Real.Gamma_pos_of_pos hs
      have hxpow_pos : 0 < x ^ q := Real.rpow_pos_of_pos hx_pos q
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos hxpow_pos,
        abs_of_pos (Real.exp_pos _), abs_of_nonneg hgam_nn,
        Real.norm_of_nonneg (mul_nonneg (mul_nonneg (abs_nonneg C) hGamma_pos.le) hxpow_pos.le)]
      calc
        |C| * x ^ q * Real.exp (-srSNRBeta p ρBar * x) *
            TauCeti.lowerIncompleteGamma s (srSNRBeta p ρBar * x)
          ≤ |C| * x ^ q * 1 * Real.Gamma s := by
            gcongr
        _ = (|C| * Real.Gamma s) * x ^ q := by ring
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hy.le] at hsum_int ⊢
  refine hsum_int.congr_fun (fun x hx ↦ ?_) measurableSet_Ioc
  rw [imperfectCSIRelaySNRPDF, ite_eq_left hx.1.le]

private lemma imperfectCSIRelaySNRMeasure_eq_map
    (p : SRChannelParams) {ρBar : ℝ} (hρ : 0 < ρBar) :
    IsProbabilityMeasure (imperfectCSIRelaySNRMeasure p ρBar) ∧
      (amplitudeSumMeasure p).map (fun h : ℝ ↦ (ρBar / 2) * h ^ 2) =
        imperfectCSIRelaySNRMeasure p ρBar := by
  refine map_withDensity_Ioi_eq
    (ψ := fun y : ℝ ↦ Real.sqrt (2 * y / ρBar))
    (amplitudeSumPDF_nonneg p) (fun x hx ↦ amplitudeSumPDF_of_neg p hx)
    (imperfectCSIRelaySNRPDF_nonneg p hρ) (fun y hy ↦ imperfectCSIRelaySNRPDF_of_neg p ρBar hy)
    (by fun_prop)
    (fun h hh ↦ mul_pos (half_pos hρ) (sq_pos_of_pos hh))
    (fun y hy ↦ Real.sqrt_pos.mpr (by positivity))
    (fun y _ h hh ↦ ?_)
    (fun b _ ↦ ?_)
    (fun y hy ↦ intervalIntegrable_imperfectCSIRelaySNRPDF p hρ y hy)
    (fun y hy ↦ ?_)
    (isProbabilityMeasure_amplitudeSumMeasure p)
  · have hiff : (ρBar / 2) * h ^ 2 ≤ y ↔ h ^ 2 ≤ 2 * y / ρBar := by
      rw [le_div_iff₀ hρ, div_mul_eq_mul_div, div_le_iff₀ two_pos]
      ring_nf
    rw [hiff]
    exact ⟨fun hle ↦ Real.le_sqrt_of_sq_le hle, fun hle ↦ by
      simpa [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * y / ρBar)] using
        pow_le_pow_left₀ hh.le hle 2⟩
  · have hint_all : Integrable (amplitudeSumPDF p) volume := by
      have _ : IsProbabilityMeasure (volume.withDensity fun x ↦
          ENNReal.ofReal (amplitudeSumPDF p x)) := isProbabilityMeasure_amplitudeSumMeasure p
      exact TauCeti.Probability.integrable_of_eq_withDensity rfl
        (measurable_amplitudeSumPDF p).aemeasurable
        (Filter.Eventually.of_forall (amplitudeSumPDF_nonneg p))
    exact hint_all.intervalIntegrable
  · set b : ℝ := Real.sqrt (2 * y / ρBar)
    have hb_nn : 0 ≤ b := Real.sqrt_nonneg _
    have hb_sq : (ρBar / 2) * b ^ 2 = y := by
      rw [Real.sq_sqrt (by positivity)]
      field_simp
    have hch := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
      (a := (0 : ℝ)) (b := b)
      (f := fun h : ℝ ↦ (ρBar / 2) * h ^ 2)
      (f' := fun h : ℝ ↦ ρBar * h)
      (g := imperfectCSIRelaySNRPDF p ρBar)
      (continuousOn_const.mul (continuousOn_pow 2))
      (fun h _ ↦ by
        convert ((hasDerivAt_pow 2 h).const_mul (ρBar / 2)) using 1
        ring)
      (fun h hh ↦ by
        rw [min_eq_left hb_nn, max_eq_right hb_nn] at hh
        exact mul_nonneg hρ.le hh.1.le)
    simp only [zero_pow two_ne_zero, mul_zero, hb_sq] at hch
    rw [intervalIntegral.integral_of_le (Real.sqrt_nonneg _)] at hch
    rw [intervalIntegral.integral_of_le (Real.sqrt_nonneg _), ← hch]
    refine setIntegral_congr_fun measurableSet_Ioc fun h hh ↦ ?_
    have hh_pos : 0 < h := hh.1
    have hu_pos : 0 < (ρBar / 2) * h ^ 2 := by positivity
    simp only [Function.comp_apply, smul_eq_mul]
    rw [imperfectCSIRelaySNRPDF_eq_changeOfVars p hρ hu_pos]
    have h1 : 2 * ((ρBar / 2) * h ^ 2) / ρBar = h ^ 2 := by field_simp
    have h2 : Real.sqrt (2 * ρBar * ((ρBar / 2) * h ^ 2)) = ρBar * h := by
      rw [show 2 * ρBar * ((ρBar / 2) * h ^ 2) = (ρBar * h) ^ 2 by ring]
      exact Real.sqrt_sq (mul_pos hρ hh_pos).le
    rw [h1, Real.sqrt_sq hh_pos.le, h2]
    field_simp [hρ.ne', hh_pos.ne']

/-- `imperfectCSIRelaySNRMeasure p \bar{ρ}` is a Borel probability measure whenever
`0 < \bar{ρ}`. -/
theorem isProbabilityMeasure_imperfectCSIRelaySNRMeasure
    (p : SRChannelParams) {ρBar : ℝ} (hρ : 0 < ρBar) :
    IsProbabilityMeasure (imperfectCSIRelaySNRMeasure p ρBar) :=
  (imperfectCSIRelaySNRMeasure_eq_map p hρ).1

/-- Exact law of the imperfect-CSI relay SNR `\Lambda_r^{\mathrm{imp}} = (\bar{ρ}/2) h_t²`
(Eq. (18), `\label{pdf-snr-relay-imperfect}`): under `twoLinkSRMeasure p`,
`imperfectCSIRelaySNR p \bar{ρ}` has distribution `imperfectCSIRelaySNRMeasure p \bar{ρ}`. -/
theorem hasLaw_imperfectCSIRelaySNR (p : SRChannelParams) {ρBar : ℝ} (hρ : 0 < ρBar) :
    ProbabilityTheory.HasLaw (imperfectCSIRelaySNR p ρBar)
      (imperfectCSIRelaySNRMeasure p ρBar) (twoLinkSRMeasure p) := by
  have hmeas_amp : Measurable (totalChannelAmplitude p) :=
    ((measurable_srBasebandChannel' p).norm.comp measurable_fst).add
      ((measurable_srBasebandChannel' p).norm.comp measurable_snd)
  exact ⟨(measurable_const.mul (hmeas_amp.pow_const 2)).aemeasurable, by
    rw [show imperfectCSIRelaySNR p ρBar =
          (fun h : ℝ ↦ (ρBar / 2) * h ^ 2) ∘ totalChannelAmplitude p from rfl,
      ← Measure.map_map (by fun_prop) hmeas_amp, (hasLaw_totalChannelAmplitude p).map_eq,
      (imperfectCSIRelaySNRMeasure_eq_map p hρ).2]⟩

/-- First-order stochastic dominance: for every threshold `x : ℝ`,
`Pr(\Lambda_r^{\mathrm{perf}} ≤ x) ≤ Pr(\Lambda_r^{\mathrm{imp}} ≤ x)`. -/
theorem cdf_perfectCSIRelaySNR_le_imperfect
    (p : SRChannelParams) {ρBar : ℝ} (hρ : 0 < ρBar) (x : ℝ) :
    ProbabilityTheory.cdf (perfectCSIRelaySNRMeasure p ρBar) x ≤
      ProbabilityTheory.cdf (imperfectCSIRelaySNRMeasure p ρBar) x :=
  (hasLaw_imperfectCSIRelaySNR p hρ).cdf_le_of_ae_le (hasLaw_perfectCSIRelaySNR p hρ)
    (Filter.Eventually.of_forall (imperfectCSIRelaySNR_le_perfect p hρ.le)) x

end Papers.arxiv_2212_06712

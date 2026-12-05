module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Burhan Wafai, Ankit Dubey, and Chinmoy Kundu, "Transmitter Selection for Secrecy Against
Colluding Eavesdroppers with Backhaul Uncertainty", arXiv:2212.13931 (v1),
https://arxiv.org/abs/2212.13931. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2212_13931.Defs
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.AtomMixture

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Relations
import TauCeti.Probability.HasLaw

/-!
# Wireless Backhaul Multi-Transmitter Wiretap System Model and Secrecy Metrics

This module formalizes the system and channel model, colluding maximal-ratio combining (MRC)
eavesdropper SNR distribution, backhaul activity mixture model, deterministic transmitter
selectors, and secrecy performance metrics (NZSR, SOP, and ESR) from Section II
(`\label{system model}`, Eqs. (1)–(9)) of `arXiv:2212.13931v1`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2212_13931

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Topology

/-! ### Bernoulli Backhaul Link Activity Law -/

/-- Probability of `true` under `bernoulliBool s`. -/
@[simp, grind =]
lemma bernoulliBool_apply_true (s : ℝ) :
    bernoulliBool s {true} = ENNReal.ofReal s := by
  simp [bernoulliBool_def]

/-- Probability of `false` under `bernoulliBool s`. -/
@[simp, grind =]
lemma bernoulliBool_apply_false (s : ℝ) :
    bernoulliBool s {false} = ENNReal.ofReal (1 - s) := by
  simp [bernoulliBool_def]

/-- For $0 \le s \le 1$, `bernoulliBool s` is a probability measure. -/
theorem isProbabilityMeasure_bernoulliBool {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    IsProbabilityMeasure (bernoulliBool s) := by
  constructor
  rw [bernoulliBool_def]
  simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add hs0 (sub_nonneg.mpr hs1), add_sub_cancel, ENNReal.ofReal_one]

/-! ### Colluding MRC Eavesdropper SNR Distribution -/

/-- Relation between PDF weight and CDF weight:
$\mathrm{hypoDistinctPDFWeight}\,\lambda_{\mathrm{E}}\,k =
\lambda_{\mathrm{E}}^{(k)} \cdot \mathrm{hypoDistinctWeight}\,\lambda_{\mathrm{E}}\,k$. -/
lemma hypoDistinctPDFWeight_eq_mul {K : ℕ} {lamE : Fin K → ℝ} {k : Fin K} (hk : lamE k ≠ 0) :
    hypoDistinctPDFWeight lamE k = lamE k * hypoDistinctWeight lamE k := by
  simp only [hypoDistinctPDFWeight_def, hypoDistinctWeight_def]
  field_simp [hk]

/-- The colluding MRC eavesdropper SNR $\Gamma_{\mathrm{SE}}^{(n)}$ has the hypoexponential law
`TauCeti.Probability.hypoexponentialMeasure lamE`. -/
theorem hasLaw_colludingEavesSNR {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N K : ℕ}
    {hSqSE : Fin N → Fin K → Ω → ℝ} {lamE : Fin K → ℝ} (n : Fin N)
    (hindep : iIndepFun (fun k ↦ hSqSE n k) P)
    (hlaw : ∀ k, HasLaw (hSqSE n k) (expMeasure (lamE k)) P) :
    HasLaw (colludingEavesSNR hSqSE n) (TauCeti.Probability.hypoexponentialMeasure lamE) P := by
  simpa [colludingEavesSNR_def] using
    hindep.hasLaw_sum_hypoexponentialMeasure hlaw

/-- Closed-form CDF of $\Gamma_{\mathrm{SE}}^{(n)}$ for pairwise distinct positive eavesdropper
rates and $x \ge 0$ (Eq. (4) of `arXiv:2212.13931v1`). -/
theorem cdf_colludingEavesSNR_eq {K : ℕ} [NeZero K] {lamE : Fin K → ℝ}
    (hlam : ∀ k, 0 < lamE k) (hinj : Function.Injective lamE) {x : ℝ} (hx : 0 ≤ x) :
    cdf (TauCeti.Probability.hypoexponentialMeasure lamE) x =
      1 - ∑ k : Fin K, hypoDistinctWeight lamE k * Real.exp (-(lamE k * x)) := by
  rw [TauCeti.Probability.cdf_hypoexponentialMeasure_of_injective hlam hinj hx]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hypoDistinctWeight_def, Finset.prod_div_distrib]
  have hne : lamE k ≠ 0 := (hlam k).ne'
  have hprod : (∏ j ∈ Finset.univ.erase k, lamE j) /
      ∏ j ∈ Finset.univ.erase k, (lamE j - lamE k) =
      ((∏ j ∈ Finset.univ.erase k, lamE j) * lamE k) /
      (lamE k * ∏ j ∈ Finset.univ.erase k, (lamE j - lamE k)) := by
    field_simp [hne]
  rw [hprod, Finset.prod_erase_mul Finset.univ lamE (Finset.mem_univ k), mul_comm]

/-- The partial-fraction CDF weights sum to unity:
$\sum_{k=1}^K \mathrm{hypoDistinctWeight}\,\lambda_{\mathrm{E}}\,k = 1$. -/
theorem sum_hypoDistinctWeight_eq_one {K : ℕ} [NeZero K] {lamE : Fin K → ℝ}
    (hlam : ∀ k, 0 < lamE k) (hinj : Function.Injective lamE) :
    ∑ k : Fin K, hypoDistinctWeight lamE k = 1 := by
  have hcdf0 := cdf_colludingEavesSNR_eq hlam hinj le_rfl
  rw [TauCeti.Probability.cdf_hypoexponentialMeasure_of_nonpos hlam le_rfl] at hcdf0
  simp only [mul_zero, neg_zero, Real.exp_zero, mul_one] at hcdf0
  linarith

/-- Closed-form PDF of $\Gamma_{\mathrm{SE}}^{(n)}$ for pairwise distinct positive eavesdropper
rates and $x > 0$ (Eq. (3) of `arXiv:2212.13931v1`). -/
theorem pdf_colludingEavesSNR_eq {K : ℕ} {lamE : Fin K → ℝ}
    (hlam : ∀ k, 0 < lamE k) (hinj : Function.Injective lamE) {x : ℝ} (hx : 0 < x) :
    TauCeti.Probability.hypoexponentialPDFReal lamE x =
      ∑ k : Fin K, hypoDistinctPDFWeight lamE k * Real.exp (-(lamE k * x)) := by
  rw [TauCeti.Probability.hypoexponentialPDFReal_of_injective hlam hinj hx]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hypoDistinctPDFWeight_def, Finset.prod_div_distrib,
    ← Finset.prod_erase_mul Finset.univ lamE (Finset.mem_univ k)]
  ring

/-! ### Secrecy Metric Identities (NZSR, SOP, and ESR) -/

/-- Evaluation of SOP in terms of the CDF of the SNR ratio:
$\mathcal{P}_{\mathrm{out}}(R_{th}) = F_{\Gamma_{\mathrm{R}}}(2^{R_{th}})$ for any
$R_{th} \ge 0$ when $\Gamma_{\mathrm{R}} > 0$ a.s. (Eq. (9) / `eq_new_SOP_from_GammaR`). -/
theorem sop_eq_cdf_exp2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {r : Ω → ℝ} (hr_meas : AEMeasurable r P) (hr_pos : ∀ᵐ ω ∂P, 0 < r ω)
    {rTh : ℝ} (hrTh : 0 ≤ rTh) :
    sop P r rTh = cdf (P.map r) ((2 : ℝ) ^ rTh) := by
  rw [sop_def, MeasureTheory.Measure.cdf_map P r hr_meas ((2 : ℝ) ^ rTh)]
  refine measureReal_congr ?_
  filter_upwards [hr_pos] with ω hω
  simp only [Set.mem_preimage, Set.mem_Iic, secrecyRate_apply, max_le_iff, hrTh, and_true]
  rw [Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hω]

/-- Evaluation of NZSR in terms of the CDF of the SNR ratio:
$\mathcal{P}_{\mathrm{NZ}} = 1 - F_{\Gamma_{\mathrm{R}}}(1)$ when $\Gamma_{\mathrm{R}} > 0$ a.s.
(Eq. (10) / `eq_NZSR_from_SOP`). -/
theorem nzsr_eq_one_sub_cdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {r : Ω → ℝ} (hr_meas : AEMeasurable r P)
    (hr_pos : ∀ᵐ ω ∂P, 0 < r ω) :
    nzsr P r = 1 - cdf (P.map r) 1 := by
  rw [nzsr_def, MeasureTheory.Measure.cdf_map P r hr_meas 1]
  have hcompl : {ω | 0 < secrecyRate r ω} = {ω | secrecyRate r ω ≤ 0}ᶜ := by
    ext ω
    simp [not_le]
  have hmeas_sec : AEMeasurable (secrecyRate r) P :=
    ((Real.measurable_log.div_const (Real.log 2)).comp_aemeasurable hr_meas).max
      measurable_const.aemeasurable
  have hnull : NullMeasurableSet {ω | secrecyRate r ω ≤ 0} P :=
    hmeas_sec.nullMeasurableSet_preimage measurableSet_Iic
  rw [hcompl, measureReal_compl₀ hnull, probReal_univ]
  congr 1
  refine measureReal_congr ?_
  filter_upwards [hr_pos] with ω hω
  simp only [Set.mem_preimage, Set.mem_Iic, secrecyRate_apply, max_le_iff, le_rfl, and_true]
  simpa using Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hω (y := 0)

/-- Relation between NZSR and SOP at zero threshold rate:
$\mathcal{P}_{\mathrm{NZ}} = 1 - \mathcal{P}_{\mathrm{out}}(0)$ (Eq. (10) / `eq_NZSR_from_SOP`). -/
theorem nzsr_eq_one_sub_sop_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {r : Ω → ℝ} (hr_meas : AEMeasurable r P)
    (hr_pos : ∀ᵐ ω ∂P, 0 < r ω) :
    nzsr P r = 1 - sop P r 0 := by
  rw [nzsr_eq_one_sub_cdf hr_meas hr_pos, sop_eq_cdf_exp2 hr_meas hr_pos le_rfl, Real.rpow_zero]

/-- Integral representation of the Ergodic Secrecy Rate via the CDF of the SNR ratio:
$\mathcal{C}_{\mathrm{erg}} = \frac{1}{\ln 2} \int_1^\infty \frac{1 - F_{\Gamma_{\mathrm{R}}}(x)}
{x}\,dx$ (Eq. (9) / `ergodic_secrecy_rate`). -/
theorem esr_eq_integral_cdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {r : Ω → ℝ} (hr_meas : AEMeasurable r P)
    (hr_nonneg : ∀ᵐ ω ∂P, 0 ≤ r ω)
    (hint : Integrable (fun x : ℝ ↦ (1 - cdf (P.map r) x) / x) (volume.restrict (Ioi 1))) :
    esr P r = (Real.log 2)⁻¹ * ∫ x in Ioi (1 : ℝ), (1 - cdf (P.map r) x) / x := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsec_meas : AEMeasurable (secrecyRate r) P :=
    ((Real.measurable_log.div_const (Real.log 2)).comp_aemeasurable hr_meas).max
      measurable_const.aemeasurable
  have hsec_nonneg : ∀ᵐ ω ∂P, 0 ≤ secrecyRate r ω :=
    ae_of_all P fun ω ↦ le_max_right _ 0
  have hlin := lintegral_eq_lintegral_meas_lt P hsec_nonneg hsec_meas
  have h_ae_set : ∀ t : ℝ, 0 < t →
      P {ω | t < secrecyRate r ω} =
        ENNReal.ofReal (1 - cdf (P.map r) (Real.exp (t * Real.log 2))) := by
    intro t ht
    have hset : {ω | t < secrecyRate r ω} =ᵐ[P]
        (r ⁻¹' Iic (Real.exp (t * Real.log 2)))ᶜ := by
      filter_upwards [hr_nonneg] with ω hω
      simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_Iic, not_le, secrecyRate_apply,
        lt_max_iff]
      have hnot : ¬(t < 0) := not_lt.mpr ht.le
      simp only [hnot, or_false]
      rcases eq_or_lt_of_le hω with h0 | hpos
      · rw [← h0]
        simp only [Real.logb, Real.log_zero, zero_div]
        exact iff_of_false (not_lt.mpr ht.le)
          (not_lt_of_gt (Real.exp_pos (t * Real.log 2)))
      · rw [Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) hpos,
          Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    have hnull : NullMeasurableSet (r ⁻¹' Iic (Real.exp (t * Real.log 2))) P :=
      hr_meas.nullMeasurableSet_preimage measurableSet_Iic
    rw [measure_congr hset, measure_compl₀ hnull (measure_ne_top P _), measure_univ,
      ← Measure.map_apply_of_aemeasurable hr_meas measurableSet_Iic,
      ENNReal.ofReal_sub 1 (cdf_nonneg _ _), ENNReal.ofReal_one,
      cdf_eq_real, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top (P.map r) _)]
  have hset_lint : ∫⁻ t in Ioi (0 : ℝ), P {ω | t < secrecyRate r ω} =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (1 - cdf (P.map r) (Real.exp (t * Real.log 2))) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ h_ae_set t ht
  let g : ℝ → ℝ := fun u ↦ if 0 < u then 1 - cdf (P.map r) (Real.exp u) else 0
  have hcomp_log : ∫ x in Ioi (0 : ℝ), x⁻¹ • g (Real.log x) = ∫ u, g u :=
    integral_comp_log_Ioi_zero g
  have hIoi1_eq : ∫ x in Ioi (0 : ℝ), x⁻¹ • g (Real.log x) =
      ∫ x in Ioi (1 : ℝ), (1 - cdf (P.map r) x) / x := by
    have hcongr : ∫ x in Ioi (0 : ℝ), x⁻¹ • g (Real.log x) =
        ∫ x in Ioi (0 : ℝ),
          Set.indicator (Ioi 1) (fun x : ℝ ↦ (1 - cdf (P.map r) x) / x) x := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x (hx0 : 0 < x) ↦ ?_
      by_cases hx1 : 1 < x
      · have hlog_pos : 0 < Real.log x := Real.log_pos hx1
        simp only [g, Set.indicator_of_mem, Set.mem_Ioi, hx1, hlog_pos, ↓reduceIte,
          Real.exp_log hx0, smul_eq_mul]
        ring
      · have hlog_le : Real.log x ≤ 0 := Real.log_nonpos hx0.le (not_lt.mp hx1)
        have hx1' : x ∉ Ioi (1 : ℝ) := hx1
        simp [g, Set.indicator_of_notMem hx1', hlog_le.not_gt]
    rw [hcongr, setIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi,
      max_eq_right zero_le_one]
  have hg_int : Integrable g volume := by
    rw [← integrableOn_comp_log_Ioi_zero]
    have hcongr : IntegrableOn (fun x : ℝ ↦ x⁻¹ • g (Real.log x)) (Ioi 0) ↔
        IntegrableOn (Set.indicator (Ioi 1) (fun x : ℝ ↦ (1 - cdf (P.map r) x) / x)) (Ioi 0) := by
      refine integrableOn_congr_fun (fun x (hx0 : 0 < x) ↦ ?_) measurableSet_Ioi
      by_cases hx1 : 1 < x
      · have hlog_pos : 0 < Real.log x := Real.log_pos hx1
        simp only [g, Set.indicator_of_mem, Set.mem_Ioi, hx1, hlog_pos, ↓reduceIte,
          Real.exp_log hx0, smul_eq_mul]
        ring
      · have hlog_le : Real.log x ≤ 0 := Real.log_nonpos hx0.le (not_lt.mp hx1)
        have hx1' : x ∉ Ioi (1 : ℝ) := hx1
        simp [g, Set.indicator_of_notMem hx1', hlog_le.not_gt]
    rw [hcongr, IntegrableOn, integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
      Measure.restrict_restrict measurableSet_Ioi, Set.Ioi_inter_Ioi, max_eq_left zero_le_one]
    exact hint
  have hu_eq : ∫ u, g u = ∫ u in Ioi (0 : ℝ), (1 - cdf (P.map r) (Real.exp u)) := by
    have hsubg : g = Set.indicator (Ioi 0) (fun u : ℝ ↦ 1 - cdf (P.map r) (Real.exp u)) := by
      ext u; simp [g, Set.indicator]
    rw [hsubg, integral_indicator measurableSet_Ioi]
  have hscale : ∫ u in Ioi (0 : ℝ), (1 - cdf (P.map r) (Real.exp u)) =
      Real.log 2 * ∫ t in Ioi (0 : ℝ), (1 - cdf (P.map r) (Real.exp (t * Real.log 2))) := by
    have hs := Measure.integral_comp_mul_left (fun u : ℝ ↦ if 0 < u then
      1 - cdf (P.map r) (Real.exp u) else 0) (Real.log 2)
    have h1 : ∫ u, (if 0 < u then 1 - cdf (P.map r) (Real.exp u) else 0) =
        ∫ u in Ioi (0 : ℝ), 1 - cdf (P.map r) (Real.exp u) := by
      have hsub1 : (fun u : ℝ ↦ if 0 < u then 1 - cdf (P.map r) (Real.exp u) else 0) =
          Set.indicator (Ioi 0) (fun u : ℝ ↦ 1 - cdf (P.map r) (Real.exp u)) := by
        ext u; simp [Set.indicator]
      rw [hsub1, integral_indicator measurableSet_Ioi]
    have h2 : ∫ t, (if 0 < Real.log 2 * t then
        1 - cdf (P.map r) (Real.exp (Real.log 2 * t)) else 0) =
        ∫ t in Ioi (0 : ℝ), 1 - cdf (P.map r) (Real.exp (t * Real.log 2)) := by
      have hsub2 : (fun t : ℝ ↦ if 0 < Real.log 2 * t then
          1 - cdf (P.map r) (Real.exp (Real.log 2 * t)) else 0) =
          Set.indicator (Ioi 0) (fun t : ℝ ↦ 1 - cdf (P.map r) (Real.exp (t * Real.log 2))) := by
        ext t
        by_cases ht0 : 0 < t
        · have hlt : 0 < t * Real.log 2 := mul_pos ht0 hlog2_pos
          rw [Set.indicator_of_mem (Set.mem_Ioi.mpr ht0), mul_comm (Real.log 2) t, ite_eq_left]
          exact hlt
        · have hle : t * Real.log 2 ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (not_lt.mp ht0) hlog2_pos.le
          rw [Set.indicator_of_notMem (Set.notMem_Ioi.mpr (not_lt.mp ht0)),
            mul_comm (Real.log 2) t, ite_eq_right]
          intro h
          exact absurd h hle.not_gt
      rw [hsub2, integral_indicator measurableSet_Ioi]
    rw [h1, h2, abs_of_pos (inv_pos.mpr hlog2_pos), smul_eq_mul] at hs
    rw [hs, ← mul_assoc, mul_inv_cancel₀ hlog2_pos.ne', one_mul]
  have ht_int : Integrable (fun t : ℝ ↦ 1 - cdf (P.map r) (Real.exp (t * Real.log 2)))
      (volume.restrict (Ioi 0)) := by
    have hsubg : g = Set.indicator (Ioi 0) (fun u : ℝ ↦ 1 - cdf (P.map r) (Real.exp u)) := by
      ext u; simp [g, Set.indicator]
    rw [hsubg, integrable_indicator_iff measurableSet_Ioi] at hg_int
    have hcomp := integrableOn_Ioi_comp_mul_left_iff
      (fun u : ℝ ↦ 1 - cdf (P.map r) (Real.exp u)) 0 hlog2_pos
    rw [mul_zero] at hcomp
    exact (hcomp.mpr hg_int).congr_fun (fun t _ ↦ by rw [mul_comm]) measurableSet_Ioi
  have ht_eq_lint : ENNReal.ofReal
      (∫ t in Ioi (0 : ℝ), (1 - cdf (P.map r) (Real.exp (t * Real.log 2)))) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (1 - cdf (P.map r) (Real.exp (t * Real.log 2))) :=
    ofReal_integral_eq_lintegral_ofReal ht_int
      (ae_of_all _ fun t ↦ sub_nonneg.mpr (cdf_le_one _ _))
  rw [esr_def, integral_eq_lintegral_of_nonneg_ae hsec_nonneg hsec_meas.aestronglyMeasurable,
    hlin, hset_lint, ← ht_eq_lint, ENNReal.toReal_ofReal (integral_nonneg fun t ↦
      sub_nonneg.mpr (cdf_le_one _ _))]
  have hcomb : ∫ x in Ioi (1 : ℝ), (1 - cdf (P.map r) x) / x =
      Real.log 2 * ∫ t in Ioi (0 : ℝ), (1 - cdf (P.map r) (Real.exp (t * Real.log 2))) := by
    rw [← hIoi1_eq, hcomp_log, hu_eq, hscale]
  rw [hcomb, inv_mul_cancel_left₀ hlog2_pos.ne']

/-! ### Ratio and Backhaul Mixture Distribution Identities -/

/-- For independent nonnegative random variables $X \sim \mu$ and $Y \sim \nu$, the CDF of
$\frac{1 + X}{1 + Y}$ at any $y \in \mathbb{R}$ is $\int F_\mu(y(x + 1) - 1)\,d\nu(x)$
(Eq. (6) / `gamma_r`). -/
theorem cdf_snrRatio_eq_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hXY : IndepFun X Y P) (hX : HasLaw X μ P) (hY : HasLaw Y ν P)
    (hY_nonneg : ∀ᵐ ω ∂P, 0 ≤ Y ω) (y : ℝ) :
    cdf (P.map (snrRatio X Y)) y = ∫ x, cdf μ (y * (x + 1) - 1) ∂ν := by
  have hmeas_ratio : AEMeasurable (snrRatio X Y) P :=
    (measurable_const.add measurable_id).aemeasurable.comp_aemeasurable hX.aemeasurable
      |>.div ((measurable_const.add measurable_id).aemeasurable.comp_aemeasurable hY.aemeasurable)
  rw [MeasureTheory.Measure.cdf_map P (snrRatio X Y) hmeas_ratio y]
  have hpair : HasLaw (fun ω ↦ (X ω, Y ω)) (μ.prod ν) P := hXY.hasLaw_prod hX hY
  have hset : (snrRatio X Y ⁻¹' Iic y) =ᵐ[P]
      {ω | X ω ≤ y * (Y ω + 1) - 1} := by
    filter_upwards [hY_nonneg] with ω hω
    simp only [Set.mem_preimage, Set.mem_Iic, snrRatio_apply]
    have h1y : 0 < 1 + Y ω := by linarith
    rw [div_le_iff₀ h1y]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [measureReal_congr hset]
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≤ y * (p.2 + 1) - 1}
  have hS_meas : MeasurableSet S :=
    measurableSet_le measurable_fst
      ((measurable_const.mul (measurable_snd.add measurable_const)).sub measurable_const)
  have hpre : (fun ω ↦ (X ω, Y ω)) ⁻¹' S = {ω | X ω ≤ y * (Y ω + 1) - 1} := rfl
  rw [← hpre, ← map_measureReal_apply_of_aemeasurable hpair.aemeasurable hS_meas, hpair.map_eq]
  have hmeas_cdf : Measurable (fun x : ℝ ↦ cdf μ (y * (x + 1) - 1)) :=
    (monotone_cdf μ).measurable.comp
      ((measurable_const.mul (measurable_id.add measurable_const)).sub measurable_const)
  have hint_cdf : Integrable (fun x : ℝ ↦ cdf μ (y * (x + 1) - 1)) ν := by
    refine Integrable.of_bound hmeas_cdf.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (cdf_nonneg _ _)]
    exact cdf_le_one _ _
  have hlint_eq : ∫⁻ x, ENNReal.ofReal (cdf μ (y * (x + 1) - 1)) ∂ν = (μ.prod ν) S := by
    rw [Measure.prod_apply_symm hS_meas]
    refine lintegral_congr fun x ↦ ?_
    have hslice : (fun z : ℝ ↦ (z, x)) ⁻¹' S = Iic (y * (x + 1) - 1) := by
      ext z; simp [S]
    rw [hslice, cdf_eq_real, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  have hreal := congrArg ENNReal.toReal hlint_eq
  rw [← ofReal_integral_eq_lintegral_ofReal hint_cdf (ae_of_all _ fun x ↦ cdf_nonneg _ _),
    ENNReal.toReal_ofReal (integral_nonneg fun x ↦ cdf_nonneg _ _)] at hreal
  exact hreal.symm

/-- For a backhaul indicator $B \sim \mathrm{Bernoulli}(s)$ independent of $(X, Y)$, the CDF of
`gatedSnrRatio B X Y` at any $y \ge 1$ is $(1 - s) + s \int F_\mu(y(x + 1) - 1)\,d\nu(x)$. -/
theorem cdf_gatedSnrRatio_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : Ω → Bool} {X Y : Ω → ℝ} {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hB : HasLaw B (bernoulliBool s) P)
    (hBXY : IndepFun B (fun ω ↦ (X ω, Y ω)) P)
    (hXY : IndepFun X Y P) (hX : HasLaw X μ P) (hY : HasLaw Y ν P)
    (hY_nonneg : ∀ᵐ ω ∂P, 0 ≤ Y ω) {y : ℝ} (hy : 1 ≤ y) :
    cdf (P.map (gatedSnrRatio B X Y)) y =
      (1 - s) + s * ∫ x, cdf μ (y * (x + 1) - 1) ∂ν := by
  have hmeas_gated : AEMeasurable (gatedSnrRatio B X Y) P := by
    let g : Bool × ℝ × ℝ → ℝ := fun p ↦ if p.1 then (1 + p.2.1) / (1 + p.2.2) else 1
    have hg : Measurable g := by
      refine Measurable.ite (measurable_fst (measurableSet_singleton true)) ?_ measurable_const
      exact (measurable_const.add (measurable_fst.comp measurable_snd)).div
        (measurable_const.add (measurable_snd.comp measurable_snd))
    exact hg.comp_aemeasurable (hB.aemeasurable.prodMk (hX.aemeasurable.prodMk hY.aemeasurable))
  rw [MeasureTheory.Measure.cdf_map P (gatedSnrRatio B X Y) hmeas_gated y]
  have hpart : (gatedSnrRatio B X Y ⁻¹' Iic y) =
      ({ω | B ω = false}) ∪ ({ω | B ω = true} ∩ (snrRatio X Y ⁻¹' Iic y)) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_inter_iff,
      Set.mem_ofPred_eq, gatedSnrRatio_apply, snrRatio_apply]
    cases hBω : B ω <;> simp [hy]
  have hdisj : Disjoint ({ω | B ω = false}) ({ω | B ω = true} ∩ (snrRatio X Y ⁻¹' Iic y)) := by
    rw [Set.disjoint_left]
    intro ω h1 h2
    rcases h2 with ⟨h2T, -⟩
    have h1' : B ω = false := h1
    have h2' : B ω = true := h2T
    rw [h1'] at h2'
    exact Bool.false_ne_true h2'
  have hmeas_T : NullMeasurableSet {ω | B ω = true} P :=
    hB.aemeasurable.nullMeasurableSet_preimage (measurableSet_singleton true)
  have hmeas_R : NullMeasurableSet (snrRatio X Y ⁻¹' Iic y) P := by
    have hr : AEMeasurable (snrRatio X Y) P :=
      ((measurable_const.add measurable_id).aemeasurable.comp_aemeasurable hX.aemeasurable).div
        ((measurable_const.add measurable_id).aemeasurable.comp_aemeasurable hY.aemeasurable)
    exact hr.nullMeasurableSet_preimage measurableSet_Iic
  rw [hpart, measureReal_union₀ (hmeas_T.inter hmeas_R) hdisj.aedisjoint]
  have hP_false : P.real {ω | B ω = false} = 1 - s := by
    have hpre : (B ⁻¹' {false}) = {ω | B ω = false} := rfl
    rw [← hpre, ← map_measureReal_apply_of_aemeasurable hB.aemeasurable
      (measurableSet_singleton false), hB.map_eq, measureReal_def, bernoulliBool_apply_false s,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hs1)]
  have hP_true : P.real {ω | B ω = true} = s := by
    have hpre : (B ⁻¹' {true}) = {ω | B ω = true} := rfl
    rw [← hpre, ← map_measureReal_apply_of_aemeasurable hB.aemeasurable
      (measurableSet_singleton true), hB.map_eq, measureReal_def, bernoulliBool_apply_true s,
      ENNReal.toReal_ofReal hs0]
  have hindep_sets : P ({ω | B ω = true} ∩ (snrRatio X Y ⁻¹' Iic y)) =
      P {ω | B ω = true} * P (snrRatio X Y ⁻¹' Iic y) := by
    let f : ℝ × ℝ → ℝ := fun p ↦ (1 + p.1) / (1 + p.2)
    have hf_meas : Measurable f :=
      (measurable_const.add measurable_fst).div (measurable_const.add measurable_snd)
    have hpre_r : snrRatio X Y ⁻¹' Iic y = (fun ω ↦ (X ω, Y ω)) ⁻¹' (f ⁻¹' Iic y) := rfl
    rw [hpre_r]
    exact hBXY.measure_inter_preimage_eq_mul {true} (f ⁻¹' Iic y)
      (measurableSet_singleton true) (hf_meas measurableSet_Iic)
  rw [hP_false, measureReal_def, hindep_sets, ENNReal.toReal_mul, ← measureReal_def,
    ← measureReal_def, hP_true]
  have hmeas_ratio : AEMeasurable (snrRatio X Y) P :=
    ((measurable_const.add measurable_id).aemeasurable.comp_aemeasurable hX.aemeasurable).div
      ((measurable_const.add measurable_id).aemeasurable.comp_aemeasurable hY.aemeasurable)
  have hcdf_r := cdf_snrRatio_eq_integral hXY hX hY hY_nonneg y
  rw [MeasureTheory.Measure.cdf_map P (snrRatio X Y) hmeas_ratio y] at hcdf_r
  rw [hcdf_r]

/-! ### Selector Membership, Extremum Value, and Measurability Lemmas -/

/-- Membership of `argMinFinset` in `S`. -/
lemma argMinFinset_mem {N : ℕ} (S : Finset (Fin N)) (hS : S.Nonempty) (f : Fin N → ℝ) :
    argMinFinset S hS f ∈ S :=
  (Finset.mem_filter.mp (Finset.min'_mem _ _)).1

/-- Value achieved by `argMinFinset`. -/
lemma apply_argMinFinset_eq_inf' {N : ℕ} (S : Finset (Fin N)) (hS : S.Nonempty) (f : Fin N → ℝ) :
    f (argMinFinset S hS f) = S.inf' hS f :=
  (Finset.mem_filter.mp (Finset.min'_mem (S.filter fun i ↦ f i = S.inf' hS f) _)).2

private lemma measurable_finset_inf' {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (S : Finset (Fin N)) (hS : S.Nonempty) {f : Fin N → Ω → ℝ} (hf : ∀ i, Measurable (f i)) :
    Measurable (fun ω ↦ S.inf' hS (fun i ↦ f i ω)) := by
  induction S using Finset.induction_on with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | insert a s has ih =>
    by_cases hs : s.Nonempty
    · have hfun : (fun ω ↦ (insert a s).inf' hS (fun i ↦ f i ω)) =
          fun ω ↦ min (f a ω) (s.inf' hs (fun i ↦ f i ω)) := by
        ext ω; exact Finset.inf'_insert hs (fun i ↦ f i ω)
      rw [hfun]
      exact (hf a).min (ih hs)
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      simpa using hf a

/-- Measurability of `argMinFinset` for measurable families. -/
theorem measurable_argMinFinset {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (S : Finset (Fin N)) (hS : S.Nonempty) {f : Fin N → Ω → ℝ} (hf : ∀ i, Measurable (f i)) :
    Measurable (fun ω ↦ argMinFinset S hS (fun i ↦ f i ω)) := by
  refine measurable_to_countable' fun k ↦ ?_
  by_cases hk : k ∈ S
  · let m : Ω → ℝ := fun ω ↦ S.inf' hS (fun i ↦ f i ω)
    have hm : Measurable m := measurable_finset_inf' S hS hf
    have hpre : (fun ω ↦ argMinFinset S hS (fun i ↦ f i ω)) ⁻¹' {k} =
        {ω | f k ω = m ω} ∩ ⋂ j ∈ S.filter (· < k), {ω | m ω < f j ω} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
        Finset.mem_filter, Set.mem_ofPred_eq]
      constructor
      · intro h
        refine ⟨h ▸ apply_argMinFinset_eq_inf' S hS (fun i ↦ f i ω), fun j ⟨hj, hjk⟩ ↦ ?_⟩
        by_contra hle
        rw [not_lt] at hle
        have heq : f j ω = m ω := le_antisymm hle (Finset.inf'_le (fun i ↦ f i ω) hj)
        have hle_min : argMinFinset S hS (fun i ↦ f i ω) ≤ j :=
          Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hj, heq⟩)
        rw [h] at hle_min
        exact (not_le_of_gt hjk) hle_min
      · rintro ⟨hfk, hlt⟩
        have hle : argMinFinset S hS (fun i ↦ f i ω) ≤ k :=
          Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hk, hfk⟩)
        rcases eq_or_lt_of_le hle with heq | hlt'
        · exact heq
        · exfalso
          have hmem := argMinFinset_mem S hS (fun i ↦ f i ω)
          have hltm := hlt _ ⟨hmem, hlt'⟩
          rw [apply_argMinFinset_eq_inf' S hS (fun i ↦ f i ω)] at hltm
          exact lt_irrefl _ hltm
    rw [hpre]
    exact (measurableSet_eq_fun (hf k) hm).inter
      (Finset.measurableSet_biInter _ fun j _ ↦ measurableSet_lt hm (hf j))
  · have hpre : (fun ω ↦ argMinFinset S hS (fun i ↦ f i ω)) ⁻¹' {k} = ∅ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro h
      exact hk (h ▸ argMinFinset_mem S hS (fun i ↦ f i ω))
    rw [hpre]
    exact MeasurableSet.empty

/-- Membership of `argMaxFinset` in `S`. -/
lemma argMaxFinset_mem {N : ℕ} (S : Finset (Fin N)) (hS : S.Nonempty) (f : Fin N → ℝ) :
    argMaxFinset S hS f ∈ S :=
  (Finset.mem_filter.mp (Finset.min'_mem _ _)).1

/-- Value achieved by `argMaxFinset`. -/
lemma apply_argMaxFinset_eq_sup' {N : ℕ} (S : Finset (Fin N)) (hS : S.Nonempty) (f : Fin N → ℝ) :
    f (argMaxFinset S hS f) = S.sup' hS f :=
  (Finset.mem_filter.mp (Finset.min'_mem (S.filter fun i ↦ f i = S.sup' hS f) _)).2

private lemma measurable_finset_sup' {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (S : Finset (Fin N)) (hS : S.Nonempty) {f : Fin N → Ω → ℝ} (hf : ∀ i, Measurable (f i)) :
    Measurable (fun ω ↦ S.sup' hS (fun i ↦ f i ω)) := by
  induction S using Finset.induction_on with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | insert a s has ih =>
    by_cases hs : s.Nonempty
    · have hfun : (fun ω ↦ (insert a s).sup' hS (fun i ↦ f i ω)) =
          fun ω ↦ max (f a ω) (s.sup' hs (fun i ↦ f i ω)) := by
        ext ω; exact Finset.sup'_insert hs (fun i ↦ f i ω)
      rw [hfun]
      exact (hf a).max (ih hs)
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      simpa using hf a

/-- Measurability of `argMaxFinset` for measurable families. -/
theorem measurable_argMaxFinset {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (S : Finset (Fin N)) (hS : S.Nonempty) {f : Fin N → Ω → ℝ} (hf : ∀ i, Measurable (f i)) :
    Measurable (fun ω ↦ argMaxFinset S hS (fun i ↦ f i ω)) := by
  refine measurable_to_countable' fun k ↦ ?_
  by_cases hk : k ∈ S
  · let m : Ω → ℝ := fun ω ↦ S.sup' hS (fun i ↦ f i ω)
    have hm : Measurable m := measurable_finset_sup' S hS hf
    have hpre : (fun ω ↦ argMaxFinset S hS (fun i ↦ f i ω)) ⁻¹' {k} =
        {ω | f k ω = m ω} ∩ ⋂ j ∈ S.filter (· < k), {ω | f j ω < m ω} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
        Finset.mem_filter, Set.mem_ofPred_eq]
      constructor
      · intro h
        refine ⟨h ▸ apply_argMaxFinset_eq_sup' S hS (fun i ↦ f i ω), fun j ⟨hj, hjk⟩ ↦ ?_⟩
        by_contra hle
        rw [not_lt] at hle
        have heq : f j ω = m ω := le_antisymm (Finset.le_sup' (fun i ↦ f i ω) hj) hle
        have hle_min : argMaxFinset S hS (fun i ↦ f i ω) ≤ j :=
          Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hj, heq⟩)
        rw [h] at hle_min
        exact (not_le_of_gt hjk) hle_min
      · rintro ⟨hfk, hlt⟩
        have hle : argMaxFinset S hS (fun i ↦ f i ω) ≤ k :=
          Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hk, hfk⟩)
        rcases eq_or_lt_of_le hle with heq | hlt'
        · exact heq
        · exfalso
          have hmem := argMaxFinset_mem S hS (fun i ↦ f i ω)
          have hltm := hlt _ ⟨hmem, hlt'⟩
          rw [apply_argMaxFinset_eq_sup' S hS (fun i ↦ f i ω)] at hltm
          exact lt_irrefl _ hltm
    rw [hpre]
    exact (measurableSet_eq_fun (hf k) hm).inter
      (Finset.measurableSet_biInter _ fun j _ ↦ measurableSet_lt (hf j) hm)
  · have hpre : (fun ω ↦ argMaxFinset S hS (fun i ↦ f i ω)) ⁻¹' {k} = ∅ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro h
      exact hk (h ▸ argMaxFinset_mem S hS (fun i ↦ f i ω))
    rw [hpre]
    exact MeasurableSet.empty

/-- Value achieved by `argMinFin`. -/
lemma apply_argMinFin_eq_inf' {N : ℕ} [NeZero N] (f : Fin N → ℝ) :
    f (argMinFin f) = Finset.univ.inf' Finset.univ_nonempty f :=
  apply_argMinFinset_eq_inf' Finset.univ Finset.univ_nonempty f

/-- Measurability of `argMinFin` for measurable families. -/
theorem measurable_argMinFin {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} [NeZero N]
    {f : Fin N → Ω → ℝ} (hf : ∀ i, Measurable (f i)) :
    Measurable (fun ω ↦ argMinFin (fun i ↦ f i ω)) :=
  measurable_argMinFinset Finset.univ Finset.univ_nonempty hf

/-- Value achieved by `argMaxFin`. -/
lemma apply_argMaxFin_eq_sup' {N : ℕ} [NeZero N] (f : Fin N → ℝ) :
    f (argMaxFin f) = Finset.univ.sup' Finset.univ_nonempty f :=
  apply_argMaxFinset_eq_sup' Finset.univ Finset.univ_nonempty f

/-- Measurability of `argMaxFin` for measurable families. -/
theorem measurable_argMaxFin {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} [NeZero N]
    {f : Fin N → Ω → ℝ} (hf : ∀ i, Measurable (f i)) :
    Measurable (fun ω ↦ argMaxFin (fun i ↦ f i ω)) :=
  measurable_argMaxFinset Finset.univ Finset.univ_nonempty hf

end Papers.arxiv_2212_13931

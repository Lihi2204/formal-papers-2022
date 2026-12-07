module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chongjun Ouyang, Yuanwei Liu, Hongwen Yang,
   "On the Performance of Uplink ISAC Systems", arXiv:2201.01422 (v2),
   https://arxiv.org/abs/2201.01422. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/
public import Papers.arxiv_2201_01422.ErgodicRateSeries
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.Topology.Algebra.Monoid
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# High-SNR Ergodic Rate Asymptotics, OMA Specialization, and FDSAC Rate

Formalization in Lean 4 under standard Lean axioms of the high-SNR ergodic communication rate
asymptotics, unconditional high-SNR slopes, heterogeneous sum-rate scaling, orthogonal multiple
access (OMA) closed-form and high-SNR specialization, frequency-division sensing and communications
(FDSAC) ergodic sum rate, and source discrepancy counterexamples from Ouyang, Liu, and Yang,
"On the Performance of Uplink ISAC Systems" (`arXiv:2201.01422v2`). Re-exports all definitions,
closed-form identities, and infinite-series expansions from
`Papers.arxiv-2201.01422.ErgodicRateSeries`.

## Main declarations
- **High-SNR asymptotics & slopes**: `ergodicRateAsymSeriesTerm`,
  `ergodicRateAsymSeriesTerm_eq_zpow`, `summable_ergodicRateAsymSeriesTerm`,
  `tsum_ergodicRateAsymSeriesTerm_diag`, `tendsto_ergodicRateEdge_highSNR`,
  `tendsto_ergodicRateGroup_highSNR_integral`, `tendsto_ergodicRateGroup_highSNR`,
  `tendsto_ergodicRateNear_atTop_integral`, `tendsto_ergodicRateNear_highSNR`,
  `tendsto_ergodicRateNear_atTop`, `highSNRSlope_near`, `highSNRSlope_edge`, `highSNRSlope_group`,
  `highSNRSlope_sum`, `tendsto_ergodicSumRate_highSNR`,
  `tendsto_ergodicSumRate_highSNR_homogeneous`.
- **OMA specialization (`α'_k = 0`)**: `ergodicRateEdge_eq_zero_of_zero`,
  `ergodicRateNear_eq_ergodicRateGroup_of_zero`, `omaErgodicRateFormula`,
  `ergodicRateNear_eq_omaErgodicRateFormula`,
  `tendsto_ergodicRateNear_highSNR_of_alphaEdge_eq_zero`,
  `highSNRSlope_near_of_alphaEdge_eq_zero`.
- **FDSAC ergodic communication rate**: `fdsacRateRV`, `fdsacErgodicCommRate`,
  `integrable_fdsacRateRV`, `fdsacErgodicCommRate_zero`, `fdsacErgodicCommRate_nonneg`,
  `fdsacErgodicCommRate_eq_mul_ergodicSumRate`, `fdsacErgodicCommRate_one_eq_ergodicSumRate_zero`,
  `fdsacErgodicCommRate_strictMonoOn_bwFrac`.
- **Counterexamples**: `counterexample_eq_7a_beta`, `counterexample_theorem_2_series_divergence`,
  `counterexample_corollary_1_heterogeneous`, `counterexample_remark_5_oma_highSNR`.

## Source correspondence & errata
- Section III-C (`\label{Theorem_CR_ER}`): high-SNR asymptotics (eq. (8a)–(8c)), slopes (Remarks
  3–4), sum-rate asymptotics (Corollary 1), and OMA specialization (Remark 5). Section III-D: FDSAC
  ergodic sum rate $\bar{\mathcal{R}}_{\text{c,f}}^\alpha$, reduction to interference-free uplink
  ISAC sum rate, and strict monotonicity in the communication bandwidth fraction.
- Errata: eq. (7a) $\beta_k$ typo (`counterexample_eq_7a_beta`, repaired in `ergodicRateEdge_eq`);
  Theorem 2 series convergence condition `α'_k < 2 * α_k`
  (`counterexample_theorem_2_series_divergence`); Corollary 1 heterogeneous group summation
  (`counterexample_corollary_1_heterogeneous`, `tendsto_ergodicSumRate_highSNR`); Remark 5 OMA
  high-SNR rate (`counterexample_remark_5_oma_highSNR`, `omaErgodicRateFormula`,
  `tendsto_ergodicRateNear_highSNR_of_alphaEdge_eq_zero`).
-/

public section

noncomputable section

open Complex Filter Finset Function MeasureTheory ProbabilityTheory Real Set
open scoped ComplexConjugate ComplexOrder ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2201_01422

private lemma logb_two_one_add_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ Real.logb 2 (1 + u) :=
  Real.logb_nonneg one_lt_two (by linarith)

private lemma logb_two_one_add_le_div_log {u : ℝ} (hu : 0 ≤ u) :
    Real.logb 2 (1 + u) ≤ u / Real.log 2 := by
  rw [← Real.log_div_log]
  exact div_le_div_of_nonneg_right
    (by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + u)])
    (Real.log_pos one_lt_two).le

/-! ### 1. High-SNR Asymptotics, Slopes, and OMA Specialization -/

section HighSNRAndOMA

open TauCeti.Probability

/-- `l`-th series term in the high-SNR constant offset of the ergodic group and near-user rates. -/
def ergodicRateAsymSeriesTerm (N K : ℕ) (α_k α'_k : ℝ) (l : ℕ) : ℝ :=
  ((1 - α'_k / α_k) ^ l * (α'_k / α_k) ^ (antennaExcessSucc N K) *
      Real.Gamma ((l + antennaExcessSucc N K : ℕ) : ℝ) *
      Real.digamma ((l + antennaExcessSucc N K + 1 : ℕ) : ℝ)) /
    ((l.factorial : ℝ) * ((antennaExcess N K).factorial : ℝ) * Real.log 2)

/-- Unfolding lemma for `ergodicRateAsymSeriesTerm`. -/
theorem ergodicRateAsymSeriesTerm_def (N K : ℕ) (α_k α'_k : ℝ) (l : ℕ) :
    ergodicRateAsymSeriesTerm N K α_k α'_k l =
      ((1 - α'_k / α_k) ^ l * (α'_k / α_k) ^ (antennaExcessSucc N K) *
          Real.Gamma ((l + antennaExcessSucc N K : ℕ) : ℝ) *
          Real.digamma ((l + antennaExcessSucc N K + 1 : ℕ) : ℝ)) /
        ((l.factorial : ℝ) * ((antennaExcess N K).factorial : ℝ) * Real.log 2) := by rfl

/-- Equivalence of `ergodicRateAsymSeriesTerm` with the negative-exponent form for nonzero
power-allocation coefficients (including the equal-power limit `α'_k = α_k`). -/
theorem ergodicRateAsymSeriesTerm_eq_zpow (N K : ℕ) {α_k α'_k : ℝ}
    (hα : α_k ≠ 0) (hα' : α'_k ≠ 0) (l : ℕ) :
    ergodicRateAsymSeriesTerm N K α_k α'_k l =
      (Real.Gamma ((l + antennaExcessSucc N K : ℕ) : ℝ) *
        Real.digamma ((l + antennaExcessSucc N K + 1 : ℕ) : ℝ)) /
      ((1 - α'_k / α_k) ^ (-(l : ℤ)) * (l.factorial : ℝ) *
        ((antennaExcess N K).factorial : ℝ) *
        (α'_k / α_k) ^ (-(antennaExcessSucc N K : ℤ)) * Real.log 2) := by
  have hε_ne : α'_k / α_k ≠ 0 := div_ne_zero hα' hα
  have hε_pow : (α'_k / α_k) ^ (-(antennaExcessSucc N K : ℤ)) =
      ((α'_k / α_k) ^ antennaExcessSucc N K)⁻¹ := by rw [zpow_neg, zpow_natCast]
  rw [ergodicRateAsymSeriesTerm_def, hε_pow]
  by_cases h1 : 1 - α'_k / α_k = 0
  · rw [h1]
    cases l with
    | zero =>
      simp only [pow_zero, one_mul, Nat.cast_zero, neg_zero, zpow_zero]
      field_simp [pow_ne_zero _ hε_ne]
    | succ m =>
      rw [zero_pow (Nat.succ_ne_zero m), zero_zpow _ (by omega : -(↑(m + 1) : ℤ) ≠ 0)]; simp
  · rw [zpow_neg, zpow_natCast]; field_simp [h1, pow_ne_zero _ hε_ne]

private lemma integral_Ioi_pow_mul_exp_neg_mul_log (m : ℕ) :
    ∫ z in Ioi (0 : ℝ), z ^ m * Real.exp (-z) * Real.log z =
      Real.Gamma ((m : ℝ) + 1) * Real.digamma ((m : ℝ) + 1) := by
  have hs : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hderiv_eq : deriv Real.Gamma ((m : ℝ) + 1) =
      Real.Gamma ((m : ℝ) + 1) * Real.digamma ((m : ℝ) + 1) := by
    rw [Real.digamma_def, logDeriv_apply, mul_div_cancel₀ _ (Real.Gamma_pos_of_pos hs).ne']
  rw [← hderiv_eq, (Real.hasDerivAt_Gamma_of_pos hs).deriv]
  refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
  rw [add_sub_cancel_right, Real.rpow_natCast]; ring

private lemma integral_Ioi_groupGainTerm_mul_logb_id (N K : ℕ) {α_k α'_k : ℝ}
    (hα : 0 < α_k) (hα' : 0 < α'_k) (l : ℕ) :
    ∫ z in Ioi (0 : ℝ), groupGainTerm N K (α'_k / α_k) l z * Real.logb 2 z =
      ergodicRateAsymSeriesTerm N K α_k α'_k l := by
  let ε := α'_k / α_k
  let m := l + antennaExcessSucc N K
  have hm_ne : (m : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by dsimp only [m]; rw [antennaExcessSucc_def]; positivity : 0 < m).ne'
  have hcongr : ∫ z in Ioi (0 : ℝ), groupGainTerm N K ε l z * Real.logb 2 z =
      (((1 - ε) ^ l * ε ^ antennaExcessSucc N K) /
        ((l.factorial : ℝ) * ((antennaExcess N K).factorial : ℝ) * (m : ℝ) * Real.log 2)) *
        ∫ z in Ioi (0 : ℝ), z ^ m * Real.exp (-z) * Real.log z := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) ↦ ?_
    rw [groupGainTerm_of_pos ε l hz, ← Real.log_div_log]; dsimp only [m]; ring
  rw [hcongr, integral_Ioi_pow_mul_exp_neg_mul_log m, ergodicRateAsymSeriesTerm_def,
    show ((l + antennaExcessSucc N K + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by dsimp only [m]; push_cast; ring,
    Real.Gamma_add_one hm_ne]
  dsimp only [ε]
  change ((1 - α'_k / α_k) ^ l * (α'_k / α_k) ^ antennaExcessSucc N K) /
      ((l.factorial : ℝ) * ((antennaExcess N K).factorial : ℝ) * (m : ℝ) * Real.log 2) *
      ((m : ℝ) * Real.Gamma (m : ℝ) * Real.digamma ((m : ℝ) + 1)) =
    ((1 - α'_k / α_k) ^ l * (α'_k / α_k) ^ antennaExcessSucc N K * Real.Gamma (m : ℝ) *
      Real.digamma ((m : ℝ) + 1)) /
      ((l.factorial : ℝ) * ((antennaExcess N K).factorial : ℝ) * Real.log 2)
  field_simp [hm_ne, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (antennaExcess N K)),
    (Real.log_pos one_lt_two).ne']

private lemma pow_mul_abs_log_le {m : ℕ} (hm : 1 ≤ m) {z : ℝ} (hz : 0 < z) :
    z ^ m * |Real.log z| ≤
      z ^ (m + 1) + (Ioc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) z := by
  rcases le_or_gt z 1 with hz1 | hz1
  · rw [indicator_of_mem (Set.mem_Ioc.mpr ⟨hz, hz1⟩)]
    have hlog_le : |Real.log z| ≤ z⁻¹ := by
      rw [abs_of_nonpos (Real.log_nonpos hz.le hz1), ← Real.log_inv]
      linarith [Real.log_le_sub_one_of_pos (inv_pos.mpr hz)]
    calc z ^ m * |Real.log z|
        ≤ z * z⁻¹ := mul_le_mul (by simpa using pow_le_pow_of_le_one hz.le hz1 hm)
          hlog_le (abs_nonneg _) hz.le
      _ ≤ z ^ (m + 1) + 1 := by rw [mul_inv_cancel₀ hz.ne']; linarith [pow_nonneg hz.le (m + 1)]
  · rw [indicator_of_notMem (fun h ↦ not_lt.mpr (Set.mem_Ioc.mp h).2 hz1), add_zero]
    have hlog_le : |Real.log z| ≤ z := by
      rw [abs_of_nonneg (Real.log_nonneg hz1.le)]; linarith [Real.log_le_sub_one_of_pos hz]
    simpa [pow_succ] using mul_le_mul_of_nonneg_left hlog_le (pow_nonneg hz.le m)

private lemma z_pow_mul_abs_logb_le (N K : ℕ) {z : ℝ} (hz : 0 < z) :
    z ^ antennaExcessSucc N K * |Real.logb 2 z| ≤
      (1 / Real.log 2) * z ^ (antennaExcessSucc N K + 1) +
        (1 / Real.log 2) * (Ioc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) z := by
  rw [← Real.log_div_log, abs_div, abs_of_pos (Real.log_pos one_lt_two), ← mul_div_assoc]
  exact (div_le_div_of_nonneg_right
    (pow_mul_abs_log_le (by rw [antennaExcessSucc_def]; omega) hz)
    (Real.log_pos one_lt_two).le).trans_eq (by ring)

private lemma hasSum_ergodicRateAsymSeriesTerm_integral (N K : ℕ) {α_k α'_k : ℝ}
    (hα : 0 < α_k) (hα' : 0 < α'_k) (hε : α'_k < 2 * α_k) :
    HasSum (ergodicRateAsymSeriesTerm N K α_k α'_k)
      (∫ z in Ioi (0 : ℝ), groupGainPDF N K (α'_k / α_k) z * Real.logb 2 z) := by
  have hf_meas : Measurable (fun z : ℝ ↦ Real.logb 2 z) := by
    simp_rw [← Real.log_div_log]; exact Real.measurable_log.div_const _
  exact (hasSum_integral_groupGainTerm_mul N K (div_pos hα' hα)
    ((div_lt_iff₀ hα).mpr (by linarith)) hf_meas (one_div_nonneg.mpr (Real.log_pos one_lt_two).le)
    (fun z hz ↦ z_pow_mul_abs_logb_le N K hz)).congr_fun
    (fun l ↦ (integral_Ioi_groupGainTerm_mul_logb_id N K hα hα' l).symm)

/-- Summability of the high-SNR asymptotic series `ergodicRateAsymSeriesTerm N K α_k α'_k` for
`0 < α'_k < 2 * α_k`. -/
theorem summable_ergodicRateAsymSeriesTerm (N K : ℕ) {α_k α'_k : ℝ}
    (hα : 0 < α_k) (hα' : 0 < α'_k) (hε : α'_k < 2 * α_k) :
    Summable (ergodicRateAsymSeriesTerm N K α_k α'_k) :=
  (hasSum_ergodicRateAsymSeriesTerm_integral N K hα hα' hε).summable

/-- Exact evaluation of the high-SNR asymptotic series in the equal-power case `α'_k = α_k`. -/
theorem tsum_ergodicRateAsymSeriesTerm_diag (N K : ℕ) {α_k : ℝ} (hα : 0 < α_k) :
    ∑' l, ergodicRateAsymSeriesTerm N K α_k α_k l =
      Real.digamma ((antennaExcessSucc N K + 1 : ℕ) : ℝ) / Real.log 2 := by
  rw [tsum_eq_single 0]
  · simp only [ergodicRateAsymSeriesTerm_def, div_self hα.ne', sub_self, pow_zero, one_pow,
      one_mul, zero_add, Nat.factorial_zero, Nat.cast_one]
    rw [antennaExcessSucc_eq_antennaExcess_add_one, Nat.cast_succ, Real.Gamma_nat_eq_factorial]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (antennaExcess N K)),
      (Real.log_pos one_lt_two).ne']
  · intro l hl
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl
    simp [ergodicRateAsymSeriesTerm_def, div_self hα.ne', zero_pow (Nat.succ_ne_zero m)]

private lemma tendsto_integral_logb_one_add_mul_sub {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hae : ∀ᵐ z ∂μ, 0 < z) (hint_id : Integrable (fun z : ℝ ↦ z) μ)
    (hint_log : Integrable (fun z : ℝ ↦ Real.log z) μ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun pc : ℝ ↦ (∫ z, Real.logb 2 (1 + (c * pc) * z) ∂μ) -
      (Real.logb 2 (c * pc) + ∫ z, Real.logb 2 z ∂μ)) atTop (𝓝 0) := by
  have hint_logb : Integrable (fun z : ℝ ↦ Real.logb 2 z) μ := by
    simp_rw [← Real.log_div_log]; exact hint_log.div_const _
  have hev : (fun pc : ℝ ↦ (∫ z, Real.logb 2 (1 + (c * pc) * z) ∂μ) -
      (Real.logb 2 (c * pc) + ∫ z, Real.logb 2 z ∂μ)) =ᶠ[atTop]
      fun pc : ℝ ↦ ∫ z, Real.logb 2 (1 + (c * pc * z)⁻¹) ∂μ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with pc hpc
    have ha_pos : 0 < c * pc := mul_pos hc hpc
    have hf_meas : Measurable (fun z : ℝ ↦ Real.logb 2 (1 + (c * pc) * z)) := by
      simp_rw [← Real.log_div_log]
      exact (Real.measurable_log.comp (measurable_const.add (measurable_const_mul _))).div_const _
    have hint1 : Integrable (fun z : ℝ ↦ Real.logb 2 (1 + (c * pc) * z)) μ := by
      refine (hint_id.const_mul ((c * pc) / Real.log 2)).mono' hf_meas.aestronglyMeasurable ?_
      filter_upwards [hae] with z hz
      rw [Real.norm_of_nonneg (logb_two_one_add_nonneg (mul_pos ha_pos hz).le)]
      exact (logb_two_one_add_le_div_log (mul_pos ha_pos hz).le).trans_eq (by ring)
    have hint2 : Integrable (fun z : ℝ ↦ Real.logb 2 (c * pc) + Real.logb 2 z) μ :=
      (integrable_const _).add hint_logb
    have hconst_int : Real.logb 2 (c * pc) + ∫ z, Real.logb 2 z ∂μ =
        ∫ z, (Real.logb 2 (c * pc) + Real.logb 2 z) ∂μ := by
      rw [integral_add (integrable_const _) hint_logb, integral_const]; simp
    rw [hconst_int, ← integral_sub hint1 hint2]
    refine integral_congr_ae ?_
    filter_upwards [hae] with z hz
    rw [show 1 + (c * pc) * z = (c * pc * z) * (1 + (c * pc * z)⁻¹) by
        field_simp [ha_pos.ne', hz.ne']; ring,
      Real.logb_mul (mul_pos ha_pos hz).ne' (by positivity),
      Real.logb_mul ha_pos.ne' hz.ne']; ring
  rw [tendsto_congr' hev, show (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) ∂μ by simp]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun z : ℝ ↦ (z + |Real.log z|) / Real.log 2) ?_ ?_
    ((hint_id.add hint_log.abs).div_const _) ?_
  · filter_upwards with pc
    exact ((Real.measurable_log.comp (measurable_const.add
      ((measurable_const_mul (c * pc)).inv))).div_const _).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (c⁻¹)] with pc hpc
    have hcpc : 1 ≤ c * pc := (inv_le_iff_one_le_mul₀' hc).mp hpc
    filter_upwards [hae] with z hz
    rw [Real.norm_of_nonneg (logb_two_one_add_nonneg (by positivity)), ← Real.log_div_log]
    refine div_le_div_of_nonneg_right ?_ (Real.log_pos one_lt_two).le
    have hlog := Real.log_le_log (by positivity) (calc
      1 + (c * pc * z)⁻¹ ≤ 1 + z⁻¹ := by linarith [inv_anti₀ hz (by nlinarith : z ≤ c * pc * z)]
      _ = (1 + z) / z := by field_simp [hz.ne']; ring)
    rw [Real.log_div (by linarith) hz.ne'] at hlog
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + z), neg_le_abs (Real.log z)]
  · filter_upwards [hae] with z hz
    have hcont : ContinuousAt (fun t : ℝ ↦ Real.logb 2 t) 1 := by
      simp_rw [← Real.log_div_log]; exact (Real.continuousAt_log one_ne_zero).div_const _
    have hlim := hcont.tendsto.comp (by
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp
          (tendsto_id.const_mul_atTop (mul_pos hc hz))) :
      Tendsto (fun pc : ℝ ↦ 1 + (c * pc * z)⁻¹) atTop (𝓝 1))
    rwa [Real.logb_one] at hlim

/-- High-SNR asymptotic expansion of the cell-edge user ergodic rate `R̄_{k',i}` as `p_c → ∞`. -/
theorem tendsto_ergodicRateEdge_highSNR {N M L K : ℕ} (hK : 0 < K) (hN : 2 * K ≤ N)
    (α' : Fin K → ℝ) (R_T : Matrix (Fin M) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ)
    (k : Fin K) (i : Fin L) (hα' : 0 < α' k) :
    Tendsto (fun pc : ℝ ↦ ergodicRateEdge N α' R_T S pc k i -
      (Real.logb 2 (effSNR R_T S pc i * α' k) + Real.digamma 1 * Real.logb 2 (Real.exp 1)))
      atTop (𝓝 0) := by
  let c := α' k / sigmaSq R_T S i
  have hc : 0 < c := div_pos hα' (sigmaSq_pos R_T S i)
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  have hdom := tendsto_integral_logb_one_add_mul_sub (ae_pos_expMeasure 1)
    (by simpa using integrable_pow_expMeasure zero_lt_one 1)
    (integrable_log_expMeasure zero_lt_one) hc
  have hconst_int : Real.digamma 1 * Real.logb 2 (Real.exp 1) =
      ∫ y : ℝ, Real.logb 2 y ∂expMeasure 1 := by
    simp_rw [← Real.log_div_log]
    rw [integral_div (Real.log 2), integral_log_expMeasure zero_lt_one, Real.log_one, sub_zero,
      ← Real.digamma_one, Real.log_exp]; ring
  refine hdom.congr fun pc ↦ ?_
  have hlaw := hasLaw_edgeGain (N := N) (M := M) (L := L) hK hN pc k
  have ha_eq : effSNR R_T S pc i * α' k = c * pc := by dsimp only [c]; rw [effSNR_def]; ring
  have hf_meas : Measurable (fun y : ℝ ↦ Real.logb 2 (1 + (c * pc) * y)) := by
    simp_rw [← Real.log_div_log]
    exact (Real.measurable_log.comp (measurable_const.add (measurable_const_mul _))).div_const _
  have hcomp : (fun ω : ISACSampleSpace N M L K ↦ rateEdge α' R_T S pc (channelMat ω.1) k i) =
      (fun y : ℝ ↦ Real.logb 2 (1 + (c * pc) * y)) ∘ (fun ω ↦ edgeGain (channelMat ω.1) k) := by
    ext ω; simp only [Function.comp_apply, rateEdge_def, sinrEdge_def, ← ha_eq, effSNR_def]
    congr 2; ring
  rw [ergodicRateEdge_def, hcomp, hlaw.integral_comp hf_meas.aestronglyMeasurable,
    ha_eq, hconst_int]

/-- Unconditional high-SNR integral asymptote of the ergodic group communication rate
`R̄_{g,k,i}` as `p_c → ∞` for all positive power-allocation coefficients `0 < α_k` and
`0 < α'_k`. -/
theorem tendsto_ergodicRateGroup_highSNR_integral {N M L K : ℕ} (hK : 0 < K) (hN : 2 * K ≤ N)
    (α α' : Fin K → ℝ) (R_T : Matrix (Fin M) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ)
    (k : Fin K) (i : Fin L) (hα : 0 < α k) (hα' : 0 < α' k) :
    Tendsto (fun pc : ℝ ↦ ergodicRateGroup N α α' R_T S pc k i -
      (Real.logb 2 (effSNR R_T S pc i * α' k) +
        ∫ ω, Real.logb 2 ((α k / α' k) * nearGain (channelMat ω.1) k +
          edgeGain (channelMat ω.1) k) ∂isacMeasure N M L K 1))
      atTop (𝓝 0) := by
  let Z : ISACSampleSpace N M L K → ℝ := fun ω ↦
    (α k / α' k) * nearGain (channelMat ω.1) k + edgeGain (channelMat ω.1) k
  let μ : Measure ℝ := (isacMeasure N M L K 1).map Z
  let c := α' k / sigmaSq R_T S i
  have hσ : 0 < sigmaSq R_T S i := sigmaSq_pos R_T S i
  have hc : 0 < c := div_pos hα' hσ
  have hmZ : Measurable Z :=
    (measurable_const.mul ((measurable_nearGain_channel k).comp measurable_fst)).add
      ((measurable_edgeGain_channel k).comp measurable_fst)
  have hprob : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply hmZ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hae_edge : ∀ᵐ ω : ISACSampleSpace N M L K ∂isacMeasure N M L K 1,
      0 < edgeGain (channelMat ω.1) k :=
    (hasLaw_edgeGain (N := N) (M := M) (L := L) hK hN 1 k).ae_iff
      measurableSet_Ioi.mem |>.mpr (ae_pos_expMeasure 1)
  have hae : ∀ᵐ z ∂μ, 0 < z := by
    rw [ae_map_iff hmZ.aemeasurable measurableSet_Ioi]
    filter_upwards [hae_edge] with ω hedge
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (div_nonneg hα.le hα'.le) (nearGain_nonneg _ _)) hedge
  have hint_Z : Integrable Z (isacMeasure N M L K 1) :=
    ((integrable_nearGain_isac 1 k).const_mul (α k / α' k)).add (integrable_edgeGain_isac 1 k)
  have hint_id : Integrable (fun z : ℝ ↦ z) μ :=
    (integrable_map_measure aestronglyMeasurable_id hmZ.aemeasurable).mpr hint_Z
  have hlaw_e := hasLaw_edgeGain (N := N) (M := M) (L := L) hK hN 1 k
  have hint_log_edge : Integrable (fun ω : ISACSampleSpace N M L K ↦
      Real.log (edgeGain (channelMat ω.1) k)) (isacMeasure N M L K 1) :=
    (integrable_map_measure Real.measurable_log.aestronglyMeasurable hlaw_e.aemeasurable).mp
      (hlaw_e.map_eq.symm ▸ integrable_log_expMeasure zero_lt_one)
  have hint_log_Z : Integrable (fun ω ↦ Real.log (Z ω)) (isacMeasure N M L K 1) := by
    refine (hint_Z.add hint_log_edge.abs).mono'
      (Real.measurable_log.comp hmZ).aestronglyMeasurable ?_
    filter_upwards [hae_edge] with ω hedge
    have hle_Z : edgeGain (channelMat ω.1) k ≤ Z ω :=
      le_add_of_nonneg_left (mul_nonneg (div_nonneg hα.le hα'.le) (nearGain_nonneg _ _))
    have hZ_pos : 0 < Z ω := lt_of_lt_of_le hedge hle_Z
    rw [Real.norm_eq_abs]; simp only [Pi.add_apply]
    rcases le_or_gt (Z ω) 1 with hZ1 | hZ1
    · rw [abs_of_nonpos (Real.log_nonpos hZ_pos.le hZ1),
        abs_of_nonpos (Real.log_nonpos hedge.le (hle_Z.trans hZ1))]
      linarith [Real.log_le_log hedge hle_Z, hZ_pos]
    · rw [abs_of_nonneg (Real.log_nonneg hZ1.le)]
      linarith [Real.log_le_sub_one_of_pos hZ_pos,
        abs_nonneg (Real.log (edgeGain (channelMat ω.1) k))]
  have hdom := @tendsto_integral_logb_one_add_mul_sub μ hprob hae hint_id
    ((integrable_map_measure Real.measurable_log.aestronglyMeasurable hmZ.aemeasurable).mpr
      hint_log_Z) c hc
  have hm_logb : Measurable (fun z : ℝ ↦ Real.logb 2 z) := by
    simp_rw [← Real.log_div_log]; exact Real.measurable_log.div_const _
  refine hdom.congr fun pc ↦ ?_
  have hmap_pc : (isacMeasure N M L K pc).map Z = μ := by
    dsimp only [μ, Z]
    rw [(hasLaw_groupGain (N := N) (M := M) (L := L) hK hN hα hα' pc k).map_eq,
      (hasLaw_groupGain (N := N) (M := M) (L := L) hK hN hα hα' 1 k).map_eq]
  have hf_meas : Measurable (fun z : ℝ ↦ Real.logb 2 (1 + (c * pc) * z)) := by
    simp_rw [← Real.log_div_log]
    exact (Real.measurable_log.comp (measurable_const.add (measurable_const_mul _))).div_const _
  have hcomp : ∀ ω : ISACSampleSpace N M L K,
      rateGroup α α' R_T S pc (channelMat ω.1) k i = Real.logb 2 (1 + (c * pc) * Z ω) := fun ω ↦ by
    simp only [rateGroup_def, sinrGroup_def, Z]; congr 2; dsimp only [c]
    by_cases hpc0 : pc = 0 <;> [simp [hpc0]; field_simp [hpc0, hσ.ne', hα'.ne']]
  have hint_pc : ∫ z : ℝ, Real.logb 2 (1 + (c * pc) * z) ∂μ =
      ∫ ω, Real.logb 2 (1 + (c * pc) * Z ω) ∂isacMeasure N M L K pc := by
    rw [← hmap_pc]; exact integral_map hmZ.aemeasurable hf_meas.aestronglyMeasurable
  rw [ergodicRateGroup_def, integral_congr_ae (Eventually.of_forall hcomp), ← hint_pc,
    show effSNR R_T S pc i * α' k = c * pc by dsimp only [c]; rw [effSNR_def]; ring,
    ← integral_map hmZ.aemeasurable hm_logb.aestronglyMeasurable]

/-- High-SNR asymptotic expansion of the ergodic group communication rate `R̄_{g,k,i}` as
`p_c → ∞`. -/
theorem tendsto_ergodicRateGroup_highSNR {N M L K : ℕ} (hK : 0 < K) (hN : 2 * K ≤ N)
    (α α' : Fin K → ℝ) (R_T : Matrix (Fin M) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ)
    (k : Fin K) (i : Fin L) (hα : 0 < α k) (hα' : 0 < α' k) (hε : α' k < 2 * α k) :
    Tendsto (fun pc : ℝ ↦ ergodicRateGroup N α α' R_T S pc k i -
      (Real.logb 2 (effSNR R_T S pc i * α' k) +
        ∑' l, ergodicRateAsymSeriesTerm N K (α k) (α' k) l))
      atTop (𝓝 0) := by
  have hm_logb : Measurable (fun z : ℝ ↦ Real.logb 2 z) := by
    simp_rw [← Real.log_div_log]; exact Real.measurable_log.div_const _
  have htsum_eq : (∫ ω, Real.logb 2 ((α k / α' k) * nearGain (channelMat ω.1) k +
      edgeGain (channelMat ω.1) k) ∂isacMeasure N M L K 1) =
      ∑' l, ergodicRateAsymSeriesTerm N K (α k) (α' k) l := by
    have hlaw1 := hasLaw_groupGain (N := N) (M := M) (L := L) hK hN hα hα' 1 k
    have hcomp := hlaw1.integral_comp hm_logb.aestronglyMeasurable
    dsimp only [Function.comp_def] at hcomp
    rw [hcomp, integral_groupGainLaw_eq_Ioi (div_pos hα' hα),
      (hasSum_ergodicRateAsymSeriesTerm_integral N K hα hα' hε).tsum_eq]
  simpa only [htsum_eq] using
    tendsto_ergodicRateGroup_highSNR_integral hK hN α α' R_T S k i hα hα'

/-- Unconditional convergence of the near-user ergodic rate `R̄_{k,i}` to its finite high-SNR
expectation ceiling as `p_c → ∞` for all `0 < α_k` and `0 < α'_k`. -/
theorem tendsto_ergodicRateNear_atTop_integral {N M L K : ℕ} (hK : 0 < K) (hN : 2 * K ≤ N)
    (α α' : Fin K → ℝ) (R_T : Matrix (Fin M) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ)
    (k : Fin K) (i : Fin L) (hα : 0 < α k) (hα' : 0 < α' k) :
    Tendsto (fun pc : ℝ ↦ ergodicRateNear N α α' R_T S pc k i)
      atTop (𝓝 ((∫ ω, Real.logb 2 ((α k / α' k) * nearGain (channelMat ω.1) k +
        edgeGain (channelMat ω.1) k) ∂isacMeasure N M L K 1) -
          Real.digamma 1 / Real.log 2)) := by
  refine tendsto_sub_nhds_zero_iff.mp ?_
  have hsub := (tendsto_ergodicRateGroup_highSNR_integral (N := N) hK hN α α' R_T S k i
    hα hα').sub (tendsto_ergodicRateEdge_highSNR (N := N) hK hN α' R_T S k i hα')
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with pc hpc
  rw [ergodicRateGroup_eq_add (N := N) α α' R_T S pc k i hα.le hα'.le hpc,
    show Real.logb 2 (Real.exp 1) = (Real.log 2)⁻¹ by
      rw [← Real.log_div_log, Real.log_exp, one_div]]; ring

/-- High-SNR asymptotic limit of the near-user ergodic rate `R̄_{k,i}` (difference form). -/
theorem tendsto_ergodicRateNear_highSNR {N M L K : ℕ} (hK : 0 < K) (hN : 2 * K ≤ N)
    (α α' : Fin K → ℝ) (R_T : Matrix (Fin M) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ)
    (k : Fin K) (i : Fin L) (hα : 0 < α k) (hα' : 0 < α' k) (hε : α' k < 2 * α k) :
    Tendsto (fun pc : ℝ ↦ ergodicRateNear N α α' R_T S pc k i -
      (∑' l, ergodicRateAsymSeriesTerm N K (α k) (α' k) l - Real.digamma 1 / Real.log 2))
      atTop (𝓝 0) := by
  have hsub := (tendsto_ergodicRateGroup_highSNR (N := N) hK hN α α' R_T S k i hα hα' hε).sub
    (tendsto_ergodicRateEdge_highSNR (N := N) hK hN α' R_T S k i hα')
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with pc hpc
  rw [ergodicRateGroup_eq_add (N := N) α α' R_T S pc k i hα.le hα'.le hpc,
    show Real.logb 2 (Real.exp 1) = (Real.log 2)⁻¹ by
      rw [← Real.log_div_log, Real.log_exp, one_div]]; ring

/-- Convergence of the near-user ergodic rate `R̄_{k,i}` to its finite high-SNR ceiling. -/
theorem tendsto_ergodicRateNear_atTop {N M L K : ℕ} (hK : 0 < K) (hN : 2 * K ≤ N)
    (α α' : Fin K → ℝ) (R_T : Matrix (Fin M) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ)
    (k : Fin K) (i : Fin L) (hα : 0 < α k) (hα' : 0 < α' k) (hε : α' k < 2 * α k) :
    Tendsto (fun pc : ℝ ↦ ergodicRateNear N α α' R_T S pc k i)
      atTop (𝓝 (∑' l, ergodicRateAsymSeriesTerm N K (α k) (α' k) l -
        Real.digamma 1 / Real.log 2)) :=
  tendsto_sub_nhds_zero_iff.mp
    (tendsto_ergodicRateNear_highSNR hK hN α α' R_T S k i hα hα' hε)

private lemma tendsto_inv_logb_two_zero :
    Tendsto (fun pc : ℝ ↦ (Real.logb 2 pc)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (by
    rw [show Real.logb 2 = fun pc : ℝ ↦ Real.log pc * (Real.log 2)⁻¹ from
      funext fun pc ↦ by rw [← Real.log_div_log, div_eq_mul_inv]]
    exact Real.tendsto_log_atTop.atTop_mul_const (inv_pos.mpr (Real.log_pos one_lt_two)))

private lemma highSNRSlope_of_tendsto_sub_logb {f : ℝ → ℝ} {c C : ℝ} (hc : 0 < c)
    (hf : Tendsto (fun pc : ℝ ↦ f pc - (Real.logb 2 (c * pc) + C)) atTop (𝓝 0)) :
    Tendsto (fun pc : ℝ ↦ f pc / Real.logb 2 pc) atTop (𝓝 1) := by
  have hdiff := hf.mul tendsto_inv_logb_two_zero
  rw [zero_mul] at hdiff
  have hev : (fun pc : ℝ ↦ (Real.logb 2 (c * pc) + C) * (Real.logb 2 pc)⁻¹) =ᶠ[atTop]
      fun pc : ℝ ↦ (Real.logb 2 c + C) * (Real.logb 2 pc)⁻¹ + 1 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with pc hpc
    rw [Real.logb_mul hc.ne' (zero_lt_one.trans hpc).ne']
    field_simp [(Real.logb_pos one_lt_two hpc).ne']; ring
  have hasym : Tendsto (fun pc : ℝ ↦ (Real.logb 2 (c * pc) + C) * (Real.logb 2 pc)⁻¹)
      atTop (𝓝 1) := by
    rw [tendsto_congr' hev]
    simpa using (tendsto_inv_logb_two_zero.const_mul (Real.logb 2 c + C)).add tendsto_const_nhds
  have hsum := hdiff.add hasym
  rw [zero_add] at hsum
  exact hsum.congr fun pc ↦ by rw [div_eq_mul_inv]; ring

/-- High-SNR slope `0` of the near-user ergodic rate `R̄_{k,i}` for `0 < α_k` and `0 < α'_k`. -/
theorem highSNRSlope_near {N M L K : ℕ} (hK : 0 < K) (hN : 2 * K ≤ N)
    (α α' : Fin K → ℝ) (R_T : Matrix (Fin M) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ)
    (k : Fin K) (i : Fin L) (hα : 0 < α k) (hα' : 0 < α' k) :
    Tendsto (fun pc : ℝ ↦ ergodicRateNear N α α' R_T S pc k i / Real.logb 2 pc)
      atTop (𝓝 0) := by
  simpa [div_eq_mul_inv] using
    (tendsto_ergodicRateNear_atTop_integral hK hN α α' R_T S k i hα hα').mul
      tendsto_inv_logb_two_zero

/-- High-SNR slope `1` of the cell-edge user ergodic rate `R̄_{k',i}`. -/
theorem highSNRSlope_edge {N M L K : ℕ} (hK : 0 < K) (hN : 2 * K ≤ N)
    (α' : Fin K → ℝ) (R_T : Matrix (Fin M) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ)
    (k : Fin K) (i : Fin L) (hα' : 0 < α' k) :
    Tendsto (fun pc : ℝ ↦ ergodicRateEdge N α' R_T S pc k i / Real.logb 2 pc)
      atTop (𝓝 1) := by
  refine highSNRSlope_of_tendsto_sub_logb (div_pos hα' (sigmaSq_pos R_T S i))
    (C := Real.digamma 1 * Real.logb 2 (Real.exp 1)) ?_
  refine (tendsto_ergodicRateEdge_highSNR hK hN α' R_T S k i hα').congr fun pc ↦ ?_
  rw [show effSNR R_T S pc i * α' k = (α' k / sigmaSq R_T S i) * pc by rw [effSNR_def]; ring]

/-- High-SNR slope `1` of the ergodic group communication rate `R̄_{g,k,i}` for `0 < α_k` and
`0 < α'_k`. -/
theorem highSNRSlope_group {N M L K : ℕ} (hK : 0 < K) (hN : 2 * K ≤ N)
    (α α' : Fin K → ℝ) (R_T : Matrix (Fin M) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ)
    (k : Fin K) (i : Fin L) (hα : 0 < α k) (hα' : 0 < α' k) :
    Tendsto (fun pc : ℝ ↦ ergodicRateGroup N α α' R_T S pc k i / Real.logb 2 pc)
      atTop (𝓝 1) := by
  refine highSNRSlope_of_tendsto_sub_logb (div_pos hα' (sigmaSq_pos R_T S i))
    (C := ∫ ω, Real.logb 2 ((α k / α' k) * nearGain (channelMat ω.1) k +
      edgeGain (channelMat ω.1) k) ∂isacMeasure N M L K 1) ?_
  refine (tendsto_ergodicRateGroup_highSNR_integral hK hN α α' R_T S k i hα hα').congr fun pc ↦ ?_
  rw [show effSNR R_T S pc i * α' k = (α' k / sigmaSq R_T S i) * pc by rw [effSNR_def]; ring]

/-- High-SNR slope `K` of the uplink ergodic sum communication rate `R̄_i` for `0 < α_k` and
`0 < α'_k`. -/
theorem highSNRSlope_sum {N M L K : ℕ} (hN : 2 * K ≤ N)
    (α α' : Fin K → ℝ) (R_T : Matrix (Fin M) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ)
    (i : Fin L) (hα : ∀ k, 0 < α k) (hα' : ∀ k, 0 < α' k) :
    Tendsto (fun pc : ℝ ↦ ergodicSumRate N α α' R_T S pc i / Real.logb 2 pc)
      atTop (𝓝 (K : ℝ)) := by
  rw [show (fun pc : ℝ ↦ ergodicSumRate N α α' R_T S pc i / Real.logb 2 pc) =
      fun pc : ℝ ↦ ∑ k : Fin K, ergodicRateGroup N α α' R_T S pc k i / Real.logb 2 pc from
      funext fun pc ↦ by rw [ergodicSumRate_def, Finset.sum_div],
    show (K : ℝ) = ∑ _ : Fin K, (1 : ℝ) by simp]
  exact tendsto_finsetSum Finset.univ fun k _ ↦
    highSNRSlope_group k.pos hN α α' R_T S k i (hα k) (hα' k)

/-- General heterogeneous high-SNR asymptote for the uplink ergodic sum communication rate
`R̄_i`. -/
theorem tendsto_ergodicSumRate_highSNR {N M L K : ℕ} (hN : 2 * K ≤ N)
    (α α' : Fin K → ℝ) (R_T : Matrix (Fin M) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ)
    (i : Fin L) (hα : ∀ k, 0 < α k) (hα' : ∀ k, 0 < α' k) (hε : ∀ k, α' k < 2 * α k) :
    Tendsto (fun pc : ℝ ↦ ergodicSumRate N α α' R_T S pc i -
      ∑ k : Fin K, (Real.logb 2 (effSNR R_T S pc i * α' k) +
        ∑' l, ergodicRateAsymSeriesTerm N K (α k) (α' k) l))
      atTop (𝓝 0) := by
  rw [show (fun pc : ℝ ↦ ergodicSumRate N α α' R_T S pc i -
      ∑ k : Fin K, (Real.logb 2 (effSNR R_T S pc i * α' k) +
        ∑' l, ergodicRateAsymSeriesTerm N K (α k) (α' k) l)) =
      fun pc : ℝ ↦ ∑ k : Fin K, (ergodicRateGroup N α α' R_T S pc k i -
        (Real.logb 2 (effSNR R_T S pc i * α' k) +
          ∑' l, ergodicRateAsymSeriesTerm N K (α k) (α' k) l)) from
      funext fun pc ↦ by rw [ergodicSumRate_def, ← Finset.sum_sub_distrib],
    show (0 : ℝ) = ∑ _ : Fin K, (0 : ℝ) by simp]
  exact tendsto_finsetSum Finset.univ fun k _ ↦
    tendsto_ergodicRateGroup_highSNR k.pos hN α α' R_T S k i (hα k) (hα' k) (hε k)

/-- Homogeneous specialization of the high-SNR sum-rate asymptote when all groups share
`(α₀, α'₀)`. -/
theorem tendsto_ergodicSumRate_highSNR_homogeneous {N M L K : ℕ} (hN : 2 * K ≤ N)
    (α α' : Fin K → ℝ) (α₀ α'₀ : ℝ)
    (R_T : Matrix (Fin M) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ) (i : Fin L)
    (hα₀ : 0 < α₀) (hα'₀ : 0 < α'₀) (hε₀ : α'₀ < 2 * α₀)
    (h_hom : ∀ k : Fin K, α k = α₀ ∧ α' k = α'₀) :
    Tendsto (fun pc : ℝ ↦ ergodicSumRate N α α' R_T S pc i -
      (K : ℝ) * (Real.logb 2 (effSNR R_T S pc i * α'₀) +
        ∑' l, ergodicRateAsymSeriesTerm N K α₀ α'₀ l))
      atTop (𝓝 0) := by
  refine (tendsto_ergodicSumRate_highSNR (N := N) hN α α' R_T S i
    (fun k ↦ (h_hom k).1.symm ▸ hα₀) (fun k ↦ (h_hom k).2.symm ▸ hα'₀)
    (fun k ↦ by rw [(h_hom k).1, (h_hom k).2]; exact hε₀)).congr fun pc ↦ ?_
  rw [Finset.sum_congr rfl fun k _ ↦ by rw [(h_hom k).1, (h_hom k).2],
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- OMA specialization: when `α'_k = 0`, the cell-edge ergodic rate `R̄_{k',i}` vanishes. -/
theorem ergodicRateEdge_eq_zero_of_zero {N M L K : ℕ} (α' : Fin K → ℝ)
    (R_T : Matrix (Fin M) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ)
    (pc : ℝ) (k : Fin K) (i : Fin L) (hα' : α' k = 0) :
    ergodicRateEdge N α' R_T S pc k i = 0 := by
  rw [ergodicRateEdge_def, show (fun ω : ISACSampleSpace N M L K ↦
      rateEdge α' R_T S pc (channelMat ω.1) k i) = fun _ ↦ 0 from
    funext fun ω ↦ by simp [rateEdge_def, sinrEdge_def, hα'], integral_zero]

/-- OMA specialization: when `α'_k = 0` and `0 ≤ p_c`, `R̄_{k,i} = R̄_{g,k,i}`. -/
theorem ergodicRateNear_eq_ergodicRateGroup_of_zero {N M L K : ℕ} (α α' : Fin K → ℝ)
    (R_T : Matrix (Fin M) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ)
    (pc : ℝ) (k : Fin K) (i : Fin L) (hα' : α' k = 0) (hpc : 0 ≤ pc) :
    ergodicRateNear N α α' R_T S pc k i = ergodicRateGroup N α α' R_T S pc k i := by
  rw [ergodicRateNear_def, ergodicRateGroup_def]
  congr 1; ext ω
  simp only [rateNear_def, rateGroup_def, sinrNear_def, sinrGroup_def, hα', zero_mul, add_zero]
  congr 2
  rcases eq_or_lt_of_le hpc with rfl | hpc_pos
  · simp
  · field_simp [(sigmaSq_pos R_T S i).ne', hpc_pos.ne']; ring

private lemma integrableOn_pow_mul_exp_neg_Ioi_er (k : ℕ) :
    IntegrableOn (fun t : ℝ ↦ t ^ k * Real.exp (-t)) (Ioi 0) := by
  simpa using integrableOn_pow_mul_exp_neg_mul_Ioi k zero_lt_one

private lemma integral_Ioi_pow_mul_exp_neg_er (k : ℕ) :
    ∫ t in Ioi (0 : ℝ), t ^ k * Real.exp (-t) = (k.factorial : ℝ) := by
  have h := integral_pow_expMeasure zero_lt_one k
  rw [integral_expMeasure_eq_integral_Ioi zero_lt_one, one_pow, div_one] at h
  exact (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by simp [smul_eq_mul, mul_comm]).trans h

private lemma tendsto_exp_mul_expIntegralE1_add_atTop_er {a : ℝ} (ha : 0 < a) :
    Tendsto (fun y : ℝ ↦ Real.exp (1 / a) * Real.expIntegralE1 (y + 1 / a)) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_
    (by simpa only [mul_zero] using tendsto_exp_neg_atTop_nhds_zero.const_mul a)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
  have hy_inv : 0 < y + 1 / a := by positivity
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _),
    Real.norm_of_nonneg (Real.expIntegralE1_pos hy_inv).le]
  calc Real.exp (1 / a) * Real.expIntegralE1 (y + 1 / a)
      ≤ Real.exp (1 / a) * (Real.exp (-(y + 1 / a)) / (y + 1 / a)) :=
        mul_le_mul_of_nonneg_left (Real.expIntegralE1_le_exp_neg_div hy_inv) (Real.exp_nonneg _)
    _ = Real.exp (-y) / (y + 1 / a) := by rw [mul_div_assoc', ← Real.exp_add]; congr 2; ring
    _ ≤ Real.exp (-y) / (1 / a) :=
        div_le_div_of_nonneg_left (Real.exp_nonneg _) (one_div_pos.mpr ha) (by linarith)
    _ = a * Real.exp (-y) := by field_simp [ha.ne']

private lemma integral_Ioi_exp_neg_div_one_add_er {a : ℝ} (ha : 0 < a) :
    ∫ y in Ioi (0 : ℝ), Real.exp (-y) / (1 + a * y) =
      (1 / a) * Real.exp (1 / a) * Real.expIntegralE1 (1 / a) := by
  let G : ℝ → ℝ := fun y ↦ -(1 / a) * Real.exp (1 / a) * Real.expIntegralE1 (y + 1 / a)
  have hderiv : ∀ y ∈ Ici (0 : ℝ), HasDerivAt G (Real.exp (-y) / (1 + a * y)) y := by
    intro y (hy : 0 ≤ y)
    have h1ay : 0 < 1 + a * y := by positivity
    have hy_inv : 0 < y + 1 / a := by positivity
    have hd_e1 : HasDerivAt (fun t : ℝ ↦ Real.expIntegralE1 (t + 1 / a))
        (-Real.exp (-(y + 1 / a)) / (y + 1 / a)) y := by
      have h1 := (Real.hasDerivAt_expIntegralE1 hy_inv).comp y
        ((hasDerivAt_id y).add (hasDerivAt_const y (1 / a)))
      rwa [add_zero, mul_one] at h1
    refine (hd_e1.const_mul (-(1 / a) * Real.exp (1 / a))).congr_deriv ?_
    have hexp_split : Real.exp (1 / a) * Real.exp (-(y + 1 / a)) = Real.exp (-y) := by
      rw [← Real.exp_add]; congr 1; ring
    have hdiv_eq : (1 / a) / (y + 1 / a) = 1 / (1 + a * y) := by
      rw [div_eq_div_iff hy_inv.ne' h1ay.ne']; field_simp [ha.ne']; ring
    calc -(1 / a) * Real.exp (1 / a) * (-Real.exp (-(y + 1 / a)) / (y + 1 / a))
        = (1 / a) / (y + 1 / a) * (Real.exp (1 / a) * Real.exp (-(y + 1 / a))) := by ring
      _ = Real.exp (-y) / (1 + a * y) := by rw [hexp_split, hdiv_eq]; ring
  have htendG : Tendsto G atTop (𝓝 0) := by
    have h1 := (tendsto_exp_mul_expIntegralE1_add_atTop_er ha).const_mul (-(1 / a))
    rw [mul_zero] at h1
    exact h1.congr fun y ↦ by dsimp only [G]; ring
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
    (fun y (hy : 0 < y) ↦ div_nonneg (Real.exp_nonneg _) (by positivity)) htendG, zero_sub]
  simp [G]

private def polyExpSum_er (m : ℕ) (z : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), z ^ k / (k.factorial : ℝ)

private lemma hasDerivAt_polyExpSum_mul_exp_neg_er (m : ℕ) (z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ polyExpSum_er m t * Real.exp (-t))
      (-(z ^ m / (m.factorial : ℝ)) * Real.exp (-z)) z := by
  induction m with
  | zero =>
    simpa [show (fun t : ℝ ↦ polyExpSum_er 0 t * Real.exp (-t)) = fun t ↦ Real.exp (-t) from
      funext fun t ↦ by simp [polyExpSum_er]] using (hasDerivAt_neg z).exp
  | succ m ih =>
    rw [show (fun t : ℝ ↦ polyExpSum_er (m + 1) t * Real.exp (-t)) =
        fun t ↦ polyExpSum_er m t * Real.exp (-t) +
          (t ^ (m + 1) / ((m + 1).factorial : ℝ)) * Real.exp (-t) from
      funext fun t ↦ by simp [polyExpSum_er, Finset.sum_range_succ, add_mul]]
    have hd_pow : HasDerivAt (fun t : ℝ ↦ t ^ (m + 1) / ((m + 1).factorial : ℝ))
        (z ^ m / (m.factorial : ℝ)) z := by
      refine ((hasDerivAt_pow (m + 1) z).div_const (((m + 1).factorial : ℝ))).congr_deriv ?_
      rw [show ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) by
        exact_mod_cast Nat.factorial_succ m, Nat.add_sub_cancel]
      field_simp [Nat.cast_add_one_ne_zero m, (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))]
    exact (ih.add (hd_pow.mul (hasDerivAt_neg z).exp)).congr_deriv (by ring)

private lemma tendsto_pow_mul_exp_neg_mul_log_one_add_er (k : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun z : ℝ ↦ z ^ k * Real.exp (-z) * Real.log (1 + a * z)) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_
    (by simpa only [mul_zero] using
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (k + 1)).const_mul a)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hz k) (Real.exp_nonneg _))
    (Real.log_nonneg (by linarith [mul_nonneg ha.le hz])))]
  calc z ^ k * Real.exp (-z) * Real.log (1 + a * z)
      ≤ z ^ k * Real.exp (-z) * (a * z) :=
        mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos (by positivity :
          0 < 1 + a * z)]) (by positivity)
    _ = a * (z ^ (k + 1) * Real.exp (-z)) := by rw [pow_succ]; ring

private lemma poly_div_one_add_identity_er (k : ℕ) (a z : ℝ) :
    a + (1 + a * z) * ∑ j ∈ Finset.Icc 1 k, (-a) ^ j * z ^ (j - 1) = (-a) ^ k * (a * z ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), mul_add, ← add_assoc, ih,
      Nat.add_sub_cancel]; ring

private lemma integrableOn_pow_div_fac_mul_exp_neg_mul_log_one_add (m : ℕ) {a : ℝ}
    (ha : 0 < a) :
    IntegrableOn (fun z : ℝ ↦
      (z ^ m / (m.factorial : ℝ)) * Real.exp (-z) * Real.log (1 + a * z)) (Ioi 0) := by
  refine ((integrableOn_pow_mul_exp_neg_Ioi_er (m + 1)).const_mul (a / (m.factorial : ℝ))).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by positivity) (Real.exp_nonneg _))
    (Real.log_nonneg (by linarith [mul_pos ha hz])))]
  calc (z ^ m / (m.factorial : ℝ)) * Real.exp (-z) * Real.log (1 + a * z)
      ≤ (z ^ m / (m.factorial : ℝ)) * Real.exp (-z) * (a * z) :=
        mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos (by positivity :
          0 < 1 + a * z)]) (by positivity)
    _ = a / (m.factorial : ℝ) * (z ^ (m + 1) * Real.exp (-z)) := by rw [pow_succ]; ring

private lemma integral_Ioi_pow_div_factorial_mul_exp_neg_mul_log_one_add (m : ℕ) {a : ℝ}
    (ha : 0 < a) :
    ∫ z in Ioi (0 : ℝ), (z ^ m / (m.factorial : ℝ)) * Real.exp (-z) * Real.log (1 + a * z) =
      ∑ n ∈ Finset.range (m + 1),
        (1 / (((m - n).factorial : ℝ) * (-a) ^ (m - n))) *
          (-Real.exp (1 / a) * Real.cauchyExpIntegral (-1 / a) +
            ∑ j ∈ Finset.Icc 1 (m - n), ((j - 1).factorial : ℝ) * (-1 / a) ^ (-(j : ℤ))) := by
  have hint_log := integrableOn_pow_div_fac_mul_exp_neg_mul_log_one_add m ha
  have hint_rat : IntegrableOn
      (fun z : ℝ ↦ polyExpSum_er m z * Real.exp (-z) * (a / (1 + a * z))) (Ioi 0) := by
    rw [show (fun z : ℝ ↦ polyExpSum_er m z * Real.exp (-z) * (a / (1 + a * z))) =
        fun z ↦ ∑ k ∈ Finset.range (m + 1),
          (a / (k.factorial : ℝ)) * (z ^ k * Real.exp (-z) / (1 + a * z)) from
      funext fun z ↦ by simp only [polyExpSum_er, Finset.sum_mul]
                        exact Finset.sum_congr rfl fun k _ ↦ by ring]
    refine integrable_finsetSum _ fun k _ ↦
      ((integrableOn_pow_mul_exp_neg_Ioi_er k).const_mul (a / (k.factorial : ℝ))).mono'
        (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left
      (div_le_self (by positivity) (by linarith [mul_pos ha hz])) (by positivity)
  have hIBP : ∫ z in Ioi (0 : ℝ),
      (z ^ m / (m.factorial : ℝ)) * Real.exp (-z) * Real.log (1 + a * z) =
      ∫ z in Ioi (0 : ℝ), polyExpSum_er m z * Real.exp (-z) * (a / (1 + a * z)) := by
    let F : ℝ → ℝ := fun z ↦ -(polyExpSum_er m z * Real.exp (-z)) * Real.log (1 + a * z)
    have hderiv : ∀ z ∈ Ici (0 : ℝ),
        HasDerivAt F ((z ^ m / (m.factorial : ℝ)) * Real.exp (-z) * Real.log (1 + a * z) -
          polyExpSum_er m z * Real.exp (-z) * (a / (1 + a * z))) z := by
      intro z (hz : 0 ≤ z)
      have h1az : 0 < 1 + a * z := by positivity
      have hd_log : HasDerivAt (fun t : ℝ ↦ Real.log (1 + a * t)) (a / (1 + a * z)) z := by
        simpa [div_eq_mul_inv] using (((hasDerivAt_const z (1 : ℝ)).add
          ((hasDerivAt_id z).const_mul a)).congr_deriv (by ring)).log h1az.ne'
      refine ((hasDerivAt_polyExpSum_mul_exp_neg_er m z).neg.mul hd_log).congr_deriv ?_
      dsimp only [Pi.neg_apply]; ring
    have htend_poly : ∀ n : ℕ,
        Tendsto (fun z : ℝ ↦ polyExpSum_er n z * Real.exp (-z) * Real.log (1 + a * z))
          atTop (𝓝 0) := fun n ↦ by
      induction n with
      | zero => simpa [polyExpSum_er] using tendsto_pow_mul_exp_neg_mul_log_one_add_er 0 ha
      | succ k ih =>
        rw [show (fun z : ℝ ↦ polyExpSum_er (k + 1) z * Real.exp (-z) * Real.log (1 + a * z)) =
            fun z ↦ polyExpSum_er k z * Real.exp (-z) * Real.log (1 + a * z) +
              (1 / ((k + 1).factorial : ℝ)) *
                (z ^ (k + 1) * Real.exp (-z) * Real.log (1 + a * z)) from
          funext fun z ↦ by simp only [polyExpSum_er, Finset.sum_range_succ]; ring]
        simpa using ih.add ((tendsto_pow_mul_exp_neg_mul_log_one_add_er (k + 1) ha).const_mul _)
    have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
      (hint_log.sub hint_rat) (by simpa [F] using (htend_poly m).neg)
    rw [show F 0 = 0 by simp [F], sub_zero, integral_sub hint_log hint_rat] at hftc
    linarith
  have hdecomp : ∀ z ∈ Ioi (0 : ℝ),
      polyExpSum_er m z * Real.exp (-z) * (a / (1 + a * z)) =
        ∑ k ∈ Finset.range (m + 1), (1 / ((k.factorial : ℝ) * (-a) ^ k)) *
          (a * (Real.exp (-z) / (1 + a * z)) +
            ∑ j ∈ Finset.Icc 1 k, (-a) ^ j * (z ^ (j - 1) * Real.exp (-z))) := by
    intro z (hz : 0 < z)
    have h1az : 1 + a * z ≠ 0 := by positivity
    simp only [polyExpSum_er, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk_fac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hnak : (-a) ^ k ≠ 0 := pow_ne_zero k (neg_ne_zero.mpr ha.ne')
    have hmul_sum : Real.exp (-z) * (a + (1 + a * z) *
        ∑ j ∈ Finset.Icc 1 k, (-a) ^ j * z ^ (j - 1)) =
        Real.exp (-z) * a + (1 + a * z) *
          ∑ j ∈ Finset.Icc 1 k, (-a) ^ j * (z ^ (j - 1) * Real.exp (-z)) := by
      rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
    calc z ^ k / (k.factorial : ℝ) * Real.exp (-z) * (a / (1 + a * z))
        = (Real.exp (-z) * ((-a) ^ k * (a * z ^ k))) /
            ((k.factorial : ℝ) * (-a) ^ k * (1 + a * z)) := by field_simp [hk_fac, hnak, h1az]
      _ = (Real.exp (-z) * (a + (1 + a * z) *
            ∑ j ∈ Finset.Icc 1 k, (-a) ^ j * z ^ (j - 1))) /
            ((k.factorial : ℝ) * (-a) ^ k * (1 + a * z)) := by rw [← poly_div_one_add_identity_er]
      _ = 1 / ((k.factorial : ℝ) * (-a) ^ k) * (a * (Real.exp (-z) / (1 + a * z)) +
            ∑ j ∈ Finset.Icc 1 k, (-a) ^ j * (z ^ (j - 1) * Real.exp (-z))) := by
            rw [hmul_sum]; field_simp [hk_fac, hnak, h1az]
  have hint_e1 : IntegrableOn (fun z : ℝ ↦ Real.exp (-z) / (1 + a * z)) (Ioi 0) := by
    refine (integrableOn_pow_mul_exp_neg_Ioi_er 0).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
    rw [Real.norm_of_nonneg (by positivity), pow_zero, one_mul]
    exact div_le_self (Real.exp_nonneg _) (by linarith [mul_pos ha hz])
  have hint_k : ∀ k ∈ Finset.range (m + 1), IntegrableOn (fun z : ℝ ↦
      (1 / ((k.factorial : ℝ) * (-a) ^ k)) * (a * (Real.exp (-z) / (1 + a * z)) +
        ∑ j ∈ Finset.Icc 1 k, (-a) ^ j * (z ^ (j - 1) * Real.exp (-z)))) (Ioi 0) :=
    fun k _ ↦ Integrable.const_mul ((hint_e1.const_mul a).add (integrable_finsetSum _ fun j _ ↦
      (integrableOn_pow_mul_exp_neg_Ioi_er (j - 1)).const_mul _)) _
  rw [hIBP, setIntegral_congr_fun measurableSet_Ioi hdecomp,
    integral_finsetSum _ hint_k, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [integral_const_mul, integral_add (hint_e1.const_mul a)
    (integrable_finsetSum _ fun j _ ↦ (integrableOn_pow_mul_exp_neg_Ioi_er (j - 1)).const_mul _),
    integral_const_mul, integral_Ioi_exp_neg_div_one_add_er ha,
    integral_finsetSum _ fun j _ ↦ (integrableOn_pow_mul_exp_neg_Ioi_er (j - 1)).const_mul _]
  have he1_eq : a * ((1 / a) * Real.exp (1 / a) * Real.expIntegralE1 (1 / a)) =
      -Real.exp (1 / a) * Real.cauchyExpIntegral (-1 / a) := by
    rw [show (-1 : ℝ) / a = -(1 / a) by ring,
      Real.cauchyExpIntegral_neg_eq_neg_expIntegralE1 (one_div_pos.mpr ha)]
    field_simp [ha.ne']
  rw [he1_eq, Nat.add_sub_cancel]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, integral_Ioi_pow_mul_exp_neg_er (j - 1), mul_comm]
  congr 1
  rw [show (-1 : ℝ) / a = (-a)⁻¹ by ring, zpow_neg, zpow_natCast, inv_pow, inv_inv]

/-- Closed-form expression for the orthogonal multiple access (OMA) ergodic rate
`𝔼[log₂(1 + α_k * ρ * X)]` of a `Gamma(N̄_K, 1)` channel gain (`α'_k = 0`). -/
def omaErgodicRateFormula (N K : ℕ) (α_k ρ : ℝ) : ℝ :=
  Real.logb 2 (Real.exp 1) * ∑ n ∈ Finset.range (antennaExcess N K + 1),
    (1 / (((antennaExcess N K - n).factorial : ℝ) *
        (-(ρ * α_k)) ^ (antennaExcess N K - n))) *
      (-Real.exp (1 / (ρ * α_k)) * Real.cauchyExpIntegral (-1 / (ρ * α_k)) +
        ∑ j ∈ Finset.Icc 1 (antennaExcess N K - n),
          ((j - 1).factorial : ℝ) * (-1 / (ρ * α_k)) ^ (-(j : ℤ)))

/-- Unfolding lemma for `omaErgodicRateFormula`. -/
theorem omaErgodicRateFormula_def (N K : ℕ) (α_k ρ : ℝ) :
    omaErgodicRateFormula N K α_k ρ =
      Real.logb 2 (Real.exp 1) * ∑ n ∈ Finset.range (antennaExcess N K + 1),
        (1 / (((antennaExcess N K - n).factorial : ℝ) *
            (-(ρ * α_k)) ^ (antennaExcess N K - n))) *
          (-Real.exp (1 / (ρ * α_k)) * Real.cauchyExpIntegral (-1 / (ρ * α_k)) +
            ∑ j ∈ Finset.Icc 1 (antennaExcess N K - n),
              ((j - 1).factorial : ℝ) * (-1 / (ρ * α_k)) ^ (-(j : ℤ))) := by rfl

/-- Exact closed-form evaluation of the near-user ergodic rate `R̄_{k,i}` in the OMA regime
`α'_k = 0` for `0 < α_k` and `0 < p_c`. -/
theorem ergodicRateNear_eq_omaErgodicRateFormula {N M L K : ℕ} (hK : 0 < K) (hN : 2 * K ≤ N)
    (α α' : Fin K → ℝ) (R_T : Matrix (Fin M) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ)
    (pc : ℝ) (k : Fin K) (i : Fin L) (hα : 0 < α k) (hα' : α' k = 0) (hpc : 0 < pc) :
    ergodicRateNear N α α' R_T S pc k i =
      omaErgodicRateFormula N K (α k) (effSNR R_T S pc i) := by
  let a := effSNR R_T S pc i * α k
  have ha : 0 < a :=
    mul_pos (by rw [effSNR_def]; exact div_pos hpc (sigmaSq_pos _ _ _)) hα
  have hNbar_pos : 0 < (antennaExcessSucc N K : ℝ) := by rw [antennaExcessSucc_def]; positivity
  have hlaw := hasLaw_nearGain (N := N) (M := M) (L := L) hK hN pc k
  have hf_meas : Measurable (fun x : ℝ ↦ Real.logb 2 (1 + a * x)) := by
    simp_rw [← Real.log_div_log]
    exact (Real.measurable_log.comp (measurable_const.add (measurable_const_mul _))).div_const _
  have hcomp : (fun ω : ISACSampleSpace N M L K ↦ rateNear α α' R_T S pc (channelMat ω.1) k i) =
      (fun x : ℝ ↦ Real.logb 2 (1 + a * x)) ∘ (fun ω ↦ nearGain (channelMat ω.1) k) := by
    ext ω; simp only [Function.comp_apply, rateNear_def, sinrNear_def, hα', zero_mul, zero_add,
      a, effSNR_def]; congr 2; ring
  have hfac : Real.Gamma (antennaExcessSucc N K : ℝ) = ((antennaExcess N K).factorial : ℝ) := by
    rw [antennaExcessSucc_eq_antennaExcess_add_one, Nat.cast_succ, Real.Gamma_nat_eq_factorial]
  have hpow : (antennaExcessSucc N K : ℝ) - 1 = (antennaExcess N K : ℝ) := by
    rw [antennaExcessSucc_eq_antennaExcess_add_one, Nat.cast_succ, add_sub_cancel_right]
  rw [ergodicRateNear_def, hcomp, hlaw.integral_comp hf_meas.aestronglyMeasurable,
    integral_gammaMeasure_eq_integral_Ioi hNbar_pos zero_lt_one]
  have hcongr : ∫ x in Ioi (0 : ℝ),
      (1 ^ (antennaExcessSucc N K : ℝ) / Real.Gamma (antennaExcessSucc N K : ℝ) *
        x ^ ((antennaExcessSucc N K : ℝ) - 1) * Real.exp (-(1 * x))) •
        Real.logb 2 (1 + a * x) =
      Real.logb 2 (Real.exp 1) * ∫ x in Ioi (0 : ℝ),
        (x ^ antennaExcess N K / ((antennaExcess N K).factorial : ℝ)) *
          Real.exp (-x) * Real.log (1 + a * x) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [Real.one_rpow, hfac, hpow, Real.rpow_natCast, one_mul, smul_eq_mul,
      ← Real.log_div_log, ← Real.log_div_log, Real.log_exp]; ring
  rw [hcongr, integral_Ioi_pow_div_factorial_mul_exp_neg_mul_log_one_add (antennaExcess N K) ha,
    omaErgodicRateFormula_def]

/-- High-SNR asymptotic expansion of the near-user ergodic rate `R̄_{k,i}` in the OMA regime
`α'_k = 0` as `p_c → ∞`. -/
theorem tendsto_ergodicRateNear_highSNR_of_alphaEdge_eq_zero {N M L K : ℕ} (hK : 0 < K)
    (hN : 2 * K ≤ N) (α α' : Fin K → ℝ) (R_T : Matrix (Fin M) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin L) ℂ) (k : Fin K) (i : Fin L)
    (hα : 0 < α k) (hα' : α' k = 0) :
    Tendsto (fun pc : ℝ ↦ ergodicRateNear N α α' R_T S pc k i -
      (Real.logb 2 (effSNR R_T S pc i * α k) +
        Real.digamma (antennaExcessSucc N K : ℝ) / Real.log 2))
      atTop (𝓝 0) := by
  let μ := gammaMeasure (antennaExcessSucc N K : ℝ) 1
  let c := α k / sigmaSq R_T S i
  have hc : 0 < c := div_pos hα (sigmaSq_pos R_T S i)
  have hNbar_pos : 0 < (antennaExcessSucc N K : ℝ) := by rw [antennaExcessSucc_def]; positivity
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_gammaMeasure hNbar_pos zero_lt_one
  have hint_id : Integrable (fun z : ℝ ↦ z) μ := by
    simpa using integrable_pow_gammaMeasure hNbar_pos zero_lt_one 1
  have hfac : Real.Gamma (antennaExcessSucc N K : ℝ) = ((antennaExcess N K).factorial : ℝ) := by
    rw [antennaExcessSucc_eq_antennaExcess_add_one, Nat.cast_succ, Real.Gamma_nat_eq_factorial]
  have hpow : (antennaExcessSucc N K : ℝ) - 1 = (antennaExcess N K : ℝ) := by
    rw [antennaExcessSucc_eq_antennaExcess_add_one, Nat.cast_succ, add_sub_cancel_right]
  have hint_log : Integrable (fun z : ℝ ↦ Real.log z) μ := by
    rw [integrable_gammaMeasure_iff_integrableOn_Ioi hNbar_pos zero_lt_one]
    let C := 1 / ((antennaExcess N K).factorial : ℝ)
    refine (((integrableOn_pow_mul_exp_neg_Ioi_er (antennaExcess N K + 1)).add
        (integrableOn_pow_mul_exp_neg_Ioi_er 0)).const_mul C).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
    rw [Real.one_rpow, hfac, hpow, Real.rpow_natCast, one_mul, smul_eq_mul, norm_mul,
      Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
    simp only [Pi.add_apply, pow_zero, one_mul]
    have hind_le : (Ioc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) z ≤ 1 := by
      by_cases hmem : z ∈ Ioc (0 : ℝ) 1
      · rw [indicator_of_mem hmem]
      · rw [indicator_of_notMem hmem]; norm_num
    have h_z_log : z ^ antennaExcess N K * |Real.log z| ≤ z ^ (antennaExcess N K + 1) + 1 :=
      (pow_mul_abs_log_le (by rw [antennaExcess_def]; omega) hz).trans (add_le_add_right hind_le _)
    calc 1 / ((antennaExcess N K).factorial : ℝ) * z ^ antennaExcess N K * Real.exp (-z) *
          |Real.log z|
        = C * Real.exp (-z) * (z ^ antennaExcess N K * |Real.log z|) := by dsimp only [C]; ring
      _ ≤ C * Real.exp (-z) * (z ^ (antennaExcess N K + 1) + 1) :=
          mul_le_mul_of_nonneg_left h_z_log (by dsimp only [C]; positivity)
      _ = C * (z ^ (antennaExcess N K + 1) * Real.exp (-z) + Real.exp (-z)) := by ring
  have hdom := @tendsto_integral_logb_one_add_mul_sub μ hprob
    (ae_pos_gammaMeasure _ _) hint_id hint_log c hc
  have hconst_int : Real.digamma (antennaExcessSucc N K : ℝ) / Real.log 2 =
      ∫ z : ℝ, Real.logb 2 z ∂μ := by
    rw [integral_gammaMeasure_eq_integral_Ioi hNbar_pos zero_lt_one]
    have hcongr : ∫ z in Ioi (0 : ℝ),
        (1 ^ (antennaExcessSucc N K : ℝ) / Real.Gamma (antennaExcessSucc N K : ℝ) *
          z ^ ((antennaExcessSucc N K : ℝ) - 1) * Real.exp (-(1 * z))) • Real.logb 2 z =
        (1 / (((antennaExcess N K).factorial : ℝ) * Real.log 2)) *
          ∫ z in Ioi (0 : ℝ), z ^ antennaExcess N K * Real.exp (-z) * Real.log z := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
      rw [Real.one_rpow, hfac, hpow, Real.rpow_natCast, one_mul, smul_eq_mul, ← Real.log_div_log]
      ring
    rw [hcongr, integral_Ioi_pow_mul_exp_neg_mul_log (antennaExcess N K),
      show ((antennaExcess N K : ℝ) + 1) = (antennaExcessSucc N K : ℝ) by
        rw [antennaExcessSucc_eq_antennaExcess_add_one, Nat.cast_succ], hfac]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (antennaExcess N K)),
      (Real.log_pos one_lt_two).ne']
  refine hdom.congr fun pc ↦ ?_
  have hlaw := hasLaw_nearGain (N := N) (M := M) (L := L) hK hN pc k
  have ha_eq : effSNR R_T S pc i * α k = c * pc := by dsimp only [c]; rw [effSNR_def]; ring
  have hf_meas : Measurable (fun z : ℝ ↦ Real.logb 2 (1 + (c * pc) * z)) := by
    simp_rw [← Real.log_div_log]
    exact (Real.measurable_log.comp (measurable_const.add (measurable_const_mul _))).div_const _
  have hcomp : (fun ω : ISACSampleSpace N M L K ↦ rateNear α α' R_T S pc (channelMat ω.1) k i) =
      (fun z : ℝ ↦ Real.logb 2 (1 + (c * pc) * z)) ∘ (fun ω ↦ nearGain (channelMat ω.1) k) := by
    ext ω; simp only [Function.comp_apply, rateNear_def, sinrNear_def, hα', zero_mul, zero_add,
      ← ha_eq, effSNR_def]; congr 2; ring
  rw [ergodicRateNear_def, hcomp, hlaw.integral_comp hf_meas.aestronglyMeasurable,
    ha_eq, hconst_int]

/-- High-SNR slope `1` of the near-user ergodic rate `R̄_{k,i}` in the OMA regime `α'_k = 0`. -/
theorem highSNRSlope_near_of_alphaEdge_eq_zero {N M L K : ℕ} (hK : 0 < K)
    (hN : 2 * K ≤ N) (α α' : Fin K → ℝ) (R_T : Matrix (Fin M) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin L) ℂ) (k : Fin K) (i : Fin L)
    (hα : 0 < α k) (hα' : α' k = 0) :
    Tendsto (fun pc : ℝ ↦ ergodicRateNear N α α' R_T S pc k i / Real.logb 2 pc)
      atTop (𝓝 1) := by
  refine highSNRSlope_of_tendsto_sub_logb (div_pos hα (sigmaSq_pos R_T S i))
    (C := Real.digamma (antennaExcessSucc N K : ℝ) / Real.log 2) ?_
  refine (tendsto_ergodicRateNear_highSNR_of_alphaEdge_eq_zero hK hN α α' R_T S k i
    hα hα').congr fun pc ↦ ?_
  rw [show effSNR R_T S pc i * α k = (α k / sigmaSq R_T S i) * pc by rw [effSNR_def]; ring]

end HighSNRAndOMA

/-! ### 2. FDSAC Ergodic Communication Rate -/

section FDSAC

open TauCeti.Probability

private def fdsacTerm (c x : ℝ) : ℝ := if x ≤ 0 then 0 else x * Real.logb 2 (1 + c / x)

/-- Instantaneous FDSAC sum communication rate `R_{c,f}^α` for bandwidth allocation fraction
`bwFrac ∈ [0, 1]` (extended by `0` for `bwFrac ≤ 0`). -/
def fdsacRateRV {N K : ℕ} (α α' : Fin K → ℝ) (pc bwFrac : ℝ)
    (H : Matrix (Fin N) (Fin (2 * K)) ℂ) : ℝ :=
  if bwFrac ≤ 0 then 0
  else ∑ k : Fin K,
    bwFrac * Real.logb 2 (1 + (α k * nearGain H k + α' k * edgeGain H k) * pc / bwFrac)

/-- Unfolding lemma for `fdsacRateRV`. -/
theorem fdsacRateRV_def {N K : ℕ} (α α' : Fin K → ℝ) (pc bwFrac : ℝ)
    (H : Matrix (Fin N) (Fin (2 * K)) ℂ) :
    fdsacRateRV α α' pc bwFrac H =
      if bwFrac ≤ 0 then 0
      else ∑ k : Fin K,
        bwFrac * Real.logb 2 (1 + (α k * nearGain H k + α' k * edgeGain H k) * pc / bwFrac) := by
  rfl

private lemma fdsacRateRV_eq_sum_fdsacTerm {N K : ℕ} (α α' : Fin K → ℝ) (pc bwFrac : ℝ)
    (H : Matrix (Fin N) (Fin (2 * K)) ℂ) :
    fdsacRateRV α α' pc bwFrac H =
      ∑ k : Fin K, fdsacTerm ((α k * nearGain H k + α' k * edgeGain H k) * pc) bwFrac := by
  rw [fdsacRateRV_def]; by_cases hbw : bwFrac ≤ 0 <;> simp [fdsacTerm, hbw]

/-- Ergodic FDSAC sum communication rate `R̄_{c,f}^α = 𝔼[R_{c,f}^α]`. -/
def fdsacErgodicCommRate (N M L K : ℕ) (α α' : Fin K → ℝ) (pc bwFrac : ℝ) : ℝ :=
  ∫ ω, fdsacRateRV α α' pc bwFrac (channelMat ω.1) ∂isacMeasure N M L K pc

/-- Unfolding lemma for `fdsacErgodicCommRate`. -/
theorem fdsacErgodicCommRate_def (N M L K : ℕ) (α α' : Fin K → ℝ) (pc bwFrac : ℝ) :
    fdsacErgodicCommRate N M L K α α' pc bwFrac =
      ∫ ω, fdsacRateRV α α' pc bwFrac (channelMat ω.1) ∂isacMeasure N M L K pc := by rfl

/-- Bochner integrability of `fdsacRateRV` under `isacMeasure N M L K pc`. -/
theorem integrable_fdsacRateRV {N M L K : ℕ} (α α' : Fin K → ℝ) (pc bwFrac : ℝ)
    (hα : ∀ k, 0 ≤ α k) (hα' : ∀ k, 0 ≤ α' k) (hpc : 0 ≤ pc) :
    Integrable (fun ω : ISACSampleSpace N M L K ↦
      fdsacRateRV α α' pc bwFrac (channelMat ω.1)) (isacMeasure N M L K pc) := by
  by_cases hbw : bwFrac ≤ 0
  · rw [show (fun ω : ISACSampleSpace N M L K ↦ fdsacRateRV α α' pc bwFrac (channelMat ω.1)) =
      fun _ ↦ 0 from funext fun ω ↦ by simp [fdsacRateRV_def, hbw]]
    exact integrable_zero _ _ _
  · push Not at hbw
    have hmeas : Measurable (fun ω : ISACSampleSpace N M L K ↦
        fdsacRateRV α α' pc bwFrac (channelMat ω.1)) := by
      rw [show (fun ω : ISACSampleSpace N M L K ↦ fdsacRateRV α α' pc bwFrac (channelMat ω.1)) =
          fun ω ↦ ∑ k : Fin K, bwFrac * Real.logb 2 (1 + (α k * nearGain (channelMat ω.1) k +
            α' k * edgeGain (channelMat ω.1) k) * pc / bwFrac) from
        funext fun ω ↦ by simp [fdsacRateRV_def, not_le.mpr hbw]]
      refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
      simp_rw [← Real.log_div_log]
      exact measurable_const.mul ((Real.measurable_log.comp (measurable_const.add
        ((((measurable_const.mul ((measurable_nearGain_channel k).comp measurable_fst)).add
          (measurable_const.mul ((measurable_edgeGain_channel k).comp measurable_fst))).mul_const
          pc).div_const bwFrac))).div_const _)
    have hdom : Integrable (fun ω : ISACSampleSpace N M L K ↦ ∑ k : Fin K, (pc / Real.log 2) *
        (α k * nearGain (channelMat ω.1) k + α' k * edgeGain (channelMat ω.1) k))
        (isacMeasure N M L K pc) :=
      integrable_finsetSum Finset.univ fun k _ ↦
        (((integrable_nearGain_isac pc k).const_mul (α k)).add
          ((integrable_edgeGain_isac pc k).const_mul (α' k))).const_mul (pc / Real.log 2)
    refine hdom.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    have hu : ∀ k : Fin K, 0 ≤ (α k * nearGain (channelMat ω.1) k +
        α' k * edgeGain (channelMat ω.1) k) * pc / bwFrac := fun k ↦
      div_nonneg (mul_nonneg (add_nonneg (mul_nonneg (hα k) (nearGain_nonneg _ _))
        (mul_nonneg (hα' k) (edgeGain_nonneg _ _))) hpc) hbw.le
    rw [fdsacRateRV_def, ite_eq_right (not_le.mpr hbw),
      Real.norm_of_nonneg (Finset.sum_nonneg fun k _ ↦ mul_nonneg hbw.le
        (logb_two_one_add_nonneg (hu k)))]
    exact Finset.sum_le_sum fun k _ ↦ (mul_le_mul_of_nonneg_left
      (logb_two_one_add_le_div_log (hu k)) hbw.le).trans_eq (by field_simp [hbw.ne'])

/-- Vanishing of the FDSAC ergodic communication rate at zero bandwidth allocation `bwFrac = 0`. -/
theorem fdsacErgodicCommRate_zero (N M L K : ℕ) (α α' : Fin K → ℝ) (pc : ℝ) :
    fdsacErgodicCommRate N M L K α α' pc 0 = 0 := by
  rw [fdsacErgodicCommRate_def,
    show (fun ω : ISACSampleSpace N M L K ↦ fdsacRateRV α α' pc 0 (channelMat ω.1)) =
      fun _ ↦ 0 from funext fun ω ↦ by simp [fdsacRateRV_def], integral_zero]

/-- Nonnegativity of the FDSAC ergodic communication rate for nonnegative parameters. -/
theorem fdsacErgodicCommRate_nonneg (N M L K : ℕ) (α α' : Fin K → ℝ) (pc bwFrac : ℝ)
    (hα : ∀ k, 0 ≤ α k) (hα' : ∀ k, 0 ≤ α' k) (hpc : 0 ≤ pc) :
    0 ≤ fdsacErgodicCommRate N M L K α α' pc bwFrac := by
  rw [fdsacErgodicCommRate_def]
  refine integral_nonneg fun ω ↦ ?_
  rw [fdsacRateRV_def]
  split_ifs with hbw
  · exact le_rfl
  · push Not at hbw
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg hbw.le (logb_two_one_add_nonneg (div_nonneg
      (mul_nonneg (add_nonneg (mul_nonneg (hα k) (nearGain_nonneg _ _))
        (mul_nonneg (hα' k) (edgeGain_nonneg _ _))) hpc) hbw.le))

/-- Reduction of the FDSAC ergodic sum communication rate for `0 < bwFrac` to a scaled
interference-free uplink ISAC ergodic sum rate at rescaled transmit SNR `p_c / bwFrac`. -/
theorem fdsacErgodicCommRate_eq_mul_ergodicSumRate {N M L K : ℕ} (α α' : Fin K → ℝ)
    (pc : ℝ) {bwFrac : ℝ} (hbw : 0 < bwFrac) (i : Fin L)
    (hα : ∀ k, 0 ≤ α k) (hα' : ∀ k, 0 ≤ α' k) (hpc : 0 ≤ pc) :
    fdsacErgodicCommRate N M L K α α' pc bwFrac =
      bwFrac * ergodicSumRate N α α' (0 : Matrix (Fin M) (Fin M) ℂ)
        (0 : Matrix (Fin M) (Fin L) ℂ) (pc / bwFrac) i := by
  let R₀ : Matrix (Fin M) (Fin M) ℂ := 0
  let S₀ : Matrix (Fin M) (Fin L) ℂ := 0
  let g : ChannelSpace N K → ℝ := fun H ↦ fdsacRateRV α α' pc bwFrac (channelMat H)
  have hg_meas : Measurable g := by
    rw [show g = fun H ↦ ∑ k : Fin K, bwFrac * Real.logb 2 (1 + (α k * nearGain (channelMat H) k +
        α' k * edgeGain (channelMat H) k) * pc / bwFrac) from
      funext fun H ↦ by simp [g, fdsacRateRV_def, not_le.mpr hbw]]
    refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
    simp_rw [← Real.log_div_log]
    exact measurable_const.mul ((Real.measurable_log.comp (measurable_const.add
      ((((measurable_const.mul (measurable_nearGain_channel k)).add
        (measurable_const.mul (measurable_edgeGain_channel k))).mul_const pc).div_const
        bwFrac))).div_const _)
  have hmap : ∀ q : ℝ, (isacMeasure N M L K q).map Prod.fst = channelMeasure N K := fun q ↦ by
    rw [isacMeasure_def]; exact MeasureTheory.measurePreserving_fst.map_eq
  have hae_meas : ∀ q : ℝ, AEStronglyMeasurable g ((isacMeasure N M L K q).map Prod.fst) :=
    fun q ↦ by rw [hmap]; exact hg_meas.aestronglyMeasurable
  have hσ₀ : sigmaSq R₀ S₀ i = 1 := by
    rw [sigmaSq_def]; dsimp only [S₀]; simp [dotProduct, Pi.star_apply]
  have hpt : ∀ ω : ISACSampleSpace N M L K, g ω.1 =
      ∑ k : Fin K, bwFrac * rateGroup α α' R₀ S₀ (pc / bwFrac) (channelMat ω.1) k i := fun ω ↦ by
    simp only [g, fdsacRateRV_def, ite_eq_right (not_le.mpr hbw), rateGroup_def, sinrGroup_def,
      hσ₀, mul_one, div_inv_eq_mul, mul_div_assoc]
  rw [fdsacErgodicCommRate_def]
  change ∫ ω, g ω.1 ∂isacMeasure N M L K pc = _
  rw [← integral_map measurable_fst.aemeasurable (hae_meas pc), hmap pc, ← hmap (pc / bwFrac),
    integral_map measurable_fst.aemeasurable (hae_meas (pc / bwFrac)),
    integral_congr_ae (Eventually.of_forall hpt),
    integral_finsetSum Finset.univ fun k _ ↦
      (integrable_rateGroup α α' R₀ S₀ (pc / bwFrac) k i (hα k) (hα' k)
        (div_nonneg hpc hbw.le)).const_mul bwFrac,
    ergodicSumRate_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [integral_const_mul, ← ergodicRateGroup_def]

/-- Full-bandwidth specialization: at `bwFrac = 1`, the FDSAC ergodic sum communication rate
coincides with the interference-free uplink ISAC ergodic sum rate. -/
theorem fdsacErgodicCommRate_one_eq_ergodicSumRate_zero {N M L K : ℕ} (α α' : Fin K → ℝ)
    (pc : ℝ) (i : Fin L) (hα : ∀ k, 0 ≤ α k) (hα' : ∀ k, 0 ≤ α' k) (hpc : 0 ≤ pc) :
    fdsacErgodicCommRate N M L K α α' pc 1 =
      ergodicSumRate N α α' (0 : Matrix (Fin M) (Fin M) ℂ)
        (0 : Matrix (Fin M) (Fin L) ℂ) pc i := by
  rw [fdsacErgodicCommRate_eq_mul_ergodicSumRate α α' pc zero_lt_one i hα hα' hpc, div_one,
    one_mul]

private lemma strictMonoOn_fdsacTerm {c : ℝ} (hc : 0 < c) :
    StrictMonoOn (fdsacTerm c) (Ici 0) := by
  have hpos_Ioi : StrictMonoOn (fun x : ℝ ↦ x * Real.log (1 + c / x)) (Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun x (hx : 0 < x) ↦ (by fun_prop (disch := positivity) :
        ContinuousAt (fun t : ℝ ↦ t * Real.log (1 + c / t)) x).continuousWithinAt) fun x hx ↦ ?_
    rw [interior_Ioi] at hx
    have hx_pos : 0 < x := hx
    have h1cx : 0 < 1 + c / x := by positivity
    have hd_inv : HasDerivAt (fun t : ℝ ↦ 1 + c / t) (-c / x ^ 2) x :=
      (((hasDerivAt_inv hx_pos.ne').const_mul c).const_add (1 : ℝ)).congr_deriv
        (by field_simp [hx_pos.ne'])
    have hd_prod : HasDerivAt (fun t : ℝ ↦ t * Real.log (1 + c / t))
        (1 * Real.log (1 + c / x) + x * (-c / x ^ 2 / (1 + c / x))) x :=
      (hasDerivAt_id x).mul (hd_inv.log h1cx.ne')
    rw [hd_prod.deriv, show 1 * Real.log (1 + c / x) + x * (-c / x ^ 2 / (1 + c / x)) =
        Real.log (1 + c / x) - (c / x) / (1 + c / x) by field_simp [hx_pos.ne', h1cx.ne']; ring]
    have hu : 0 < c / x := div_pos hc hx_pos
    have hlt := Real.log_lt_sub_one_of_pos (inv_pos.mpr h1cx) (fun h ↦ by
      have h1 := congrArg (fun t ↦ (1 + c / x) * t) h
      rw [mul_inv_cancel₀ h1cx.ne', mul_one] at h1; linarith)
    rw [Real.log_inv, show (1 + c / x)⁻¹ - 1 = -((c / x) / (1 + c / x)) by
      field_simp [h1cx.ne']; ring] at hlt
    linarith
  intro x hx y hy hxy
  dsimp only [fdsacTerm]
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [ite_eq_left le_rfl, ite_eq_right (not_le.mpr hxy)]
    exact mul_pos hxy (Real.logb_pos one_lt_two (by linarith [div_pos hc hxy]))
  · have hy_pos : 0 < y := hx_pos.trans hxy
    rw [ite_eq_right (not_le.mpr hx_pos), ite_eq_right (not_le.mpr hy_pos),
      ← Real.log_div_log, ← Real.log_div_log, ← mul_div_assoc, ← mul_div_assoc]
    exact div_lt_div_of_pos_right (hpos_Ioi hx_pos hy_pos hxy) (Real.log_pos one_lt_two)

private lemma monotoneOn_fdsacTerm {c : ℝ} (hc : 0 ≤ c) :
    MonotoneOn (fdsacTerm c) (Ici 0) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · intro x _ y _ _; simp [fdsacTerm]
  · exact (strictMonoOn_fdsacTerm hc_pos).monotoneOn

/-- Strict monotonicity of the FDSAC ergodic communication rate in the communication bandwidth
fraction `bwFrac ∈ [0, 1]`. -/
theorem fdsacErgodicCommRate_strictMonoOn_bwFrac {N M L K : ℕ} (hN : 2 * K ≤ N)
    (α α' : Fin K → ℝ) (pc : ℝ)
    (hα : ∀ k, 0 ≤ α k) (hα' : ∀ k, 0 ≤ α' k) (hpc : 0 < pc)
    (hpos : ∃ k : Fin K, 0 < α k ∨ 0 < α' k) :
    StrictMonoOn (fun bwFrac : ℝ ↦ fdsacErgodicCommRate N M L K α α' pc bwFrac) (Icc 0 1) := by
  obtain ⟨k₀, hk₀⟩ := hpos
  have hae_near : ∀ᵐ ω : ISACSampleSpace N M L K ∂isacMeasure N M L K pc,
      0 < nearGain (channelMat ω.1) k₀ :=
    (hasLaw_nearGain (N := N) (M := M) (L := L) k₀.pos hN pc k₀).ae_iff
      measurableSet_Ioi.mem |>.mpr (ae_pos_gammaMeasure _ _)
  have hae_edge : ∀ᵐ ω : ISACSampleSpace N M L K ∂isacMeasure N M L K pc,
      0 < edgeGain (channelMat ω.1) k₀ :=
    (hasLaw_edgeGain (N := N) (M := M) (L := L) k₀.pos hN pc k₀).ae_iff
      measurableSet_Ioi.mem |>.mpr (ae_pos_expMeasure _)
  intro x hx y hy hxy
  dsimp only
  rw [fdsacErgodicCommRate_def, fdsacErgodicCommRate_def]
  have hint_x := integrable_fdsacRateRV (N := N) (M := M) (L := L) α α' pc x hα hα' hpc.le
  have hint_y := integrable_fdsacRateRV (N := N) (M := M) (L := L) α α' pc y hα hα' hpc.le
  rw [← sub_pos, ← integral_sub hint_y hint_x]
  have hck_nn : ∀ (ω : ISACSampleSpace N M L K) (k : Fin K),
      0 ≤ (α k * nearGain (channelMat ω.1) k + α' k * edgeGain (channelMat ω.1) k) * pc :=
    fun ω k ↦ mul_nonneg (add_nonneg (mul_nonneg (hα k) (nearGain_nonneg _ _))
      (mul_nonneg (hα' k) (edgeGain_nonneg _ _))) hpc.le
  have hle_all : ∀ ω : ISACSampleSpace N M L K,
      0 ≤ fdsacRateRV α α' pc y (channelMat ω.1) - fdsacRateRV α α' pc x (channelMat ω.1) :=
    fun ω ↦ by
      rw [sub_nonneg, fdsacRateRV_eq_sum_fdsacTerm, fdsacRateRV_eq_sum_fdsacTerm]
      exact Finset.sum_le_sum fun k _ ↦ monotoneOn_fdsacTerm (hck_nn ω k) hx.1 hy.1 hxy.le
  have hae_lt : ∀ᵐ ω : ISACSampleSpace N M L K ∂isacMeasure N M L K pc,
      0 < fdsacRateRV α α' pc y (channelMat ω.1) - fdsacRateRV α α' pc x (channelMat ω.1) := by
    filter_upwards [hae_near, hae_edge] with ω hnear hedge
    have hck₀ : 0 < (α k₀ * nearGain (channelMat ω.1) k₀ +
        α' k₀ * edgeGain (channelMat ω.1) k₀) * pc := by
      refine mul_pos ?_ hpc
      rcases hk₀ with hα₀ | hα'₀
      · linarith [mul_pos hα₀ hnear, mul_nonneg (hα' k₀) hedge.le]
      · linarith [mul_nonneg (hα k₀) hnear.le, mul_pos hα'₀ hedge]
    rw [sub_pos, fdsacRateRV_eq_sum_fdsacTerm, fdsacRateRV_eq_sum_fdsacTerm]
    exact Finset.sum_lt_sum (fun k _ ↦ monotoneOn_fdsacTerm (hck_nn ω k) hx.1 hy.1 hxy.le)
      ⟨k₀, Finset.mem_univ k₀, strictMonoOn_fdsacTerm hck₀ hx.1 hy.1 hxy⟩
  rw [integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall hle_all) (hint_y.sub hint_x)]
  have hsupp_ae : Function.support (fun ω : ISACSampleSpace N M L K ↦
      fdsacRateRV α α' pc y (channelMat ω.1) - fdsacRateRV α α' pc x (channelMat ω.1)) =ᵐ[
      isacMeasure N M L K pc] univ := by
    filter_upwards [hae_lt] with ω hω; simp [Function.mem_support, hω.ne']
  rw [measure_congr hsupp_ae, measure_univ]; exact zero_lt_one

end FDSAC

/-! ### 3. Counterexamples for Source Discrepancies -/

section Counterexamples

private lemma not_summable_of_forall_le_abs {u : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hle : ∀ l : ℕ, c ≤ |u l|) : ¬ Summable u := fun hsum ↦ by
  have htend : Tendsto (fun l ↦ |u l|) atTop (𝓝 0) := by
    simpa using hsum.tendsto_atTop_zero.abs
  obtain ⟨l, hl⟩ := (htend.eventually (gt_mem_nhds hc)).exists
  linarith [hle l]

private lemma exp_neg_one_mul_log_two_le_integral (m : ℕ) :
    Real.exp (-1) * Real.log 2 ≤
      ∫ z in Ioi (0 : ℝ),
        (z ^ m / (m.factorial : ℝ)) * Real.exp (-z) * Real.log (1 + 2 * z) := by
  let G : ℝ → ℝ := fun z ↦ -(polyExpSum_er m z * Real.exp (-z))
  have hderiv : ∀ z ∈ Ici (1 : ℝ),
      HasDerivAt G ((z ^ m / (m.factorial : ℝ)) * Real.exp (-z)) z := fun z _ ↦
    ((hasDerivAt_polyExpSum_mul_exp_neg_er m z).neg).congr_deriv (by ring)
  have htend_poly : ∀ n : ℕ, Tendsto (fun z : ℝ ↦ polyExpSum_er n z * Real.exp (-z))
      atTop (𝓝 0) := fun n ↦ by
    induction n with
    | zero => simpa [polyExpSum_er] using Real.tendsto_exp_neg_atTop_nhds_zero
    | succ k ih =>
      rw [show (fun z : ℝ ↦ polyExpSum_er (k + 1) z * Real.exp (-z)) =
          fun z ↦ polyExpSum_er k z * Real.exp (-z) +
            (1 / ((k + 1).factorial : ℝ)) * (z ^ (k + 1) * Real.exp (-z)) from
        funext fun z ↦ by simp only [polyExpSum_er, Finset.sum_range_succ]; ring]
      simpa using ih.add ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (k + 1)).const_mul _)
  have hint_tail : ∫ z in Ioi (1 : ℝ), (z ^ m / (m.factorial : ℝ)) * Real.exp (-z) =
      polyExpSum_er m 1 * Real.exp (-1) := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv (fun z (hz : 1 < z) ↦ by positivity)
      (by simpa [G] using (htend_poly m).neg), zero_sub]
    simp [G]
  have hpoly_ge : 1 ≤ polyExpSum_er m 1 := by
    simpa [polyExpSum_er] using Finset.single_le_sum
      (f := fun k : ℕ ↦ (1 : ℝ) ^ k / (k.factorial : ℝ))
      (fun k _ ↦ by positivity) (Finset.mem_range.mpr (Nat.succ_pos m))
  have hf_int := integrableOn_pow_div_fac_mul_exp_neg_mul_log_one_add m (a := 2) two_pos
  have hg_int : IntegrableOn
      (fun z : ℝ ↦ (z ^ m / (m.factorial : ℝ)) * Real.exp (-z) * Real.log 2) (Ioi 1) := by
    have h2 : IntegrableOn
        (fun z : ℝ ↦ ((z ^ m * Real.exp (-z)) / (m.factorial : ℝ)) * Real.log 2) (Ioi 1) :=
      (((integrableOn_pow_mul_exp_neg_Ioi_er m).mono_set
        (Ioi_subset_Ioi zero_le_one)).div_const _).mul_const (Real.log 2)
    exact h2.congr_fun (fun z _ ↦ by ring) measurableSet_Ioi
  have hmono1 := setIntegral_mono_on hg_int (hf_int.mono_set (Ioi_subset_Ioi zero_le_one))
    measurableSet_Ioi fun z (hz : 1 < z) ↦ mul_le_mul_of_nonneg_left
      (Real.log_le_log zero_lt_two (by linarith)) (by positivity)
  have hmono2 := setIntegral_mono_set hf_int
    (ae_restrict_of_forall_mem measurableSet_Ioi fun z (hz : 0 < z) ↦
      mul_nonneg (mul_nonneg (by positivity) (Real.exp_nonneg _))
        (Real.log_nonneg (by linarith)))
    (Eventually.of_forall (Ioi_subset_Ioi zero_le_one))
  rw [integral_mul_const, hint_tail] at hmono1
  have hlow : Real.exp (-1) * Real.log 2 ≤ polyExpSum_er m 1 * Real.exp (-1) * Real.log 2 := by
    simpa [one_mul, mul_assoc] using mul_le_mul_of_nonneg_right hpoly_ge
      (mul_nonneg (Real.exp_pos (-1)).le (Real.log_pos one_lt_two).le)
  exact hlow.trans (hmono1.trans hmono2)

/-- Intended-domain counterexample (`N = 2, M = 1, L = 2, K = 1`, `α = fun _ ↦ 2`,
`α' = fun _ ↦ 1`, `β = α 0 = 2`, `R_T = I_1`, `S = 0`, `pc = 1`) showing that replacing `α_{k'}`
by a distinct coefficient `β_k ≠ α_{k'}` in the exponential prefactor of eq. (7a) disagrees with
the genuine cell-edge ergodic communication rate `ergodicRateEdge`. -/
theorem counterexample_eq_7a_beta :
    let N := 2; let M := 1; let L := 2; let K := 1
    let α : Fin K → ℝ := fun _ ↦ 2; let α' : Fin K → ℝ := fun _ ↦ 1
    let β : ℝ := α 0
    let R_T : Matrix (Fin M) (Fin M) ℂ := 1; let S : Matrix (Fin M) (Fin L) ℂ := 0
    let pc : ℝ := 1
    let k : Fin K := ⟨0, by omega⟩; let i : Fin L := ⟨0, by omega⟩
    0 < K ∧ 2 * K ≤ N ∧ M ≤ L ∧ N ≤ L ∧ R_T.PosDef ∧
      (∀ j : Fin K, 0 < α' j ∧ α' j ≤ α j) ∧
      (-Real.exp (1 / (β * effSNR R_T S pc i)) *
        Real.cauchyExpIntegral (-1 / (α' k * effSNR R_T S pc i)) *
        Real.logb 2 (Real.exp 1)) ≠
        ergodicRateEdge N α' R_T S pc k i := by
  dsimp only
  let α : Fin 1 → ℝ := fun _ ↦ 2
  let α' : Fin 1 → ℝ := fun _ ↦ 1
  let R_T : Matrix (Fin 1) (Fin 1) ℂ := 1
  let S : Matrix (Fin 1) (Fin 2) ℂ := 0
  let k₀ : Fin 1 := ⟨0, by omega⟩
  let i₀ : Fin 2 := ⟨0, by omega⟩
  have hρ : effSNR R_T S 1 i₀ = 1 := by
    rw [effSNR_def, show sigmaSq R_T S i₀ = 1 by rw [sigmaSq_def]; simp [S, dotProduct], div_one]
  refine ⟨by omega, by omega, by omega, by omega, Matrix.PosDef.one,
    fun _ ↦ ⟨zero_lt_one, by norm_num⟩, ?_⟩
  rw [ergodicRateEdge_eq (by omega) (by omega) α' R_T S 1 k₀ i₀ zero_lt_one zero_lt_one,
    ergodicRateEdgeFormula_def, hρ]
  simp only [α', mul_one]
  rw [show (-1 : ℝ) / 1 = -1 by norm_num,
    Real.cauchyExpIntegral_neg_eq_neg_expIntegralE1 zero_lt_one, ← Real.log_div_log, Real.log_exp]
  intro heq
  have harg := Real.exp_injective (mul_right_cancel₀
    (mul_pos (Real.expIntegralE1_pos zero_lt_one)
      (one_div_pos.mpr (Real.log_pos one_lt_two))).ne' (by linarith) :
    Real.exp (1 / 2) = Real.exp (1 / 1))
  norm_num at harg

/-- Divergence of both the high-SNR offset series and the exact group-rate series at the
boundary ratio `α'_k = 2 * α_k` (`N = 2, K = 1, α_k = 1, α'_k = 2, ρ = 1`), showing sharpness
of the convergence condition `α'_k < 2 * α_k`. -/
theorem counterexample_theorem_2_series_divergence :
    ¬ Summable (ergodicRateAsymSeriesTerm 2 1 1 2) ∧
      ¬ Summable (ergodicRateGroupSeriesTerm 2 1 1 2 1) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hex1 : antennaExcess 2 1 = 1 := by rw [antennaExcess_def]
  have hex2 : antennaExcessSucc 2 1 = 2 := by rw [antennaExcessSucc_def]
  have hgam : ∀ l : ℕ, Real.Gamma ((l + 2 : ℕ) : ℝ) = ((l + 1 : ℕ) : ℝ) * (l.factorial : ℝ) :=
    fun l ↦ by
      rw [show ((l + 2 : ℕ) : ℝ) = ((l + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
        Real.Gamma_nat_eq_factorial, Nat.factorial_succ]; push_cast; rfl
  constructor
  · refine not_summable_of_forall_le_abs (c := 4) (by norm_num) fun l ↦ ?_
    have hdig : Real.log 2 ≤ Real.digamma ((l + 3 : ℕ) : ℝ) := by
      have h1 := (Real.digamma_le_log_le (by positivity : (0 : ℝ) < (l : ℝ) + 2)).2
      rw [show ((l + 3 : ℕ) : ℝ) = ((l : ℝ) + 2) + 1 by push_cast; ring]
      exact (Real.log_le_log zero_lt_two (by linarith [Nat.cast_nonneg (α := ℝ) l])).trans h1
    rw [ergodicRateAsymSeriesTerm_def, hex1, hex2, show ((1 - (2 : ℝ) / 1) ^ l *
        ((2 : ℝ) / 1) ^ 2 * Real.Gamma ((l + 2 : ℕ) : ℝ) * Real.digamma ((l + 2 + 1 : ℕ) : ℝ)) /
        ((l.factorial : ℝ) * ((1 : ℕ).factorial : ℝ) * Real.log 2) =
        (-1 : ℝ) ^ l * (4 * ((l + 1 : ℕ) : ℝ) * Real.digamma ((l + 3 : ℕ) : ℝ) / Real.log 2) by
      rw [hgam, show l + 2 + 1 = l + 3 by omega, Nat.factorial_one, Nat.cast_one]
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l), hlog2.ne']; ring,
      abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (div_nonneg (mul_nonneg (by positivity) (hlog2.le.trans hdig)) hlog2.le),
      le_div_iff₀ hlog2]
    have hl1 : (1 : ℝ) ≤ ((l + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos l
    nlinarith
  · refine not_summable_of_forall_le_abs (c := 4 * Real.exp (-1)) (by positivity) fun l ↦ ?_
    have hterm_eq : ergodicRateGroupSeriesTerm 2 1 1 2 1 l =
        (-1 : ℝ) ^ l * (4 * ((l + 1 : ℕ) : ℝ) / Real.log 2) *
          ∫ z in Ioi (0 : ℝ),
            (z ^ (l + 2) / ((l + 2).factorial : ℝ)) * Real.exp (-z) * Real.log (1 + 2 * z) := by
      rw [integral_Ioi_pow_div_factorial_mul_exp_neg_mul_log_one_add (l + 2) two_pos,
        Finset.mul_sum, ergodicRateGroupSeriesTerm_def, hex1, hex2, hgam]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Nat.add_comm 2 l, Nat.factorial_one, Nat.cast_one, ← Real.log_div_log, Real.log_exp,
        one_mul]
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l), hlog2.ne',
        mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (l + 2 - n)))
          (pow_ne_zero (l + 2 - n) (by norm_num : (-(2 : ℝ)) ≠ 0))]; ring
    have hint_ge := exp_neg_one_mul_log_two_le_integral (l + 2)
    rw [hterm_eq, mul_assoc, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (mul_nonneg (by positivity) (le_trans (by positivity) hint_ge))]
    have hl1 : (1 : ℝ) ≤ ((l + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos l
    calc 4 * Real.exp (-1)
        = (4 * 1 / Real.log 2) * (Real.exp (-1) * Real.log 2) := by field_simp [hlog2.ne']
      _ ≤ (4 * ((l + 1 : ℕ) : ℝ) / Real.log 2) *
            ∫ z in Ioi (0 : ℝ),
              (z ^ (l + 2) / ((l + 2).factorial : ℝ)) * Real.exp (-z) * Real.log (1 + 2 * z) :=
          mul_le_mul (div_le_div_of_nonneg_right (by linarith) hlog2.le) hint_ge
            (by positivity) (by positivity)

/-- Counterexample showing that in a heterogeneous two-group system (`K = 2, N = 4, M = 1, L = 4`,
`α = ![1, 2]`, `α' = ![1, 2]`, `R_T = 1`, `S = 0`) satisfying all standing system assumptions,
the true high-SNR sum-rate offset exceeds the single-group `K`-fold formula evaluated at group `0`
by `log₂(2) = 1 ≠ 0`. -/
theorem counterexample_corollary_1_heterogeneous :
    let α : Fin 2 → ℝ := ![1, 2]
    let α' : Fin 2 → ℝ := ![1, 2]
    let R_T : Matrix (Fin 1) (Fin 1) ℂ := 1
    let S : Matrix (Fin 1) (Fin 4) ℂ := 0
    Tendsto (fun pc : ℝ ↦
      ergodicSumRate 4 α α' R_T S pc 0 -
        (2 : ℝ) * (Real.logb 2 (effSNR R_T S pc 0 * α' 0) +
          ∑' l, ergodicRateAsymSeriesTerm 4 2 (α 0) (α' 0) l))
      atTop (𝓝 1) ∧
    Tendsto (fun pc : ℝ ↦
      ergodicSumRate 4 α α' R_T S pc 0 - 2 * Real.logb 2 pc)
      atTop (𝓝 (2 * (∑' l, ergodicRateAsymSeriesTerm 4 2 1 1 l) + 1)) := by
  dsimp only
  let α : Fin 2 → ℝ := ![1, 2]
  let α' : Fin 2 → ℝ := ![1, 2]
  let R_T : Matrix (Fin 1) (Fin 1) ℂ := 1
  let S : Matrix (Fin 1) (Fin 4) ℂ := 0
  have hσ : sigmaSq R_T S 0 = 1 := by
    rw [sigmaSq_def]; dsimp only [S]; simp [dotProduct, Pi.star_apply]
  have heff : ∀ pc : ℝ, effSNR R_T S pc 0 = pc := fun pc ↦ by rw [effSNR_def, hσ, div_one]
  have hterm1 : ergodicRateAsymSeriesTerm 4 2 (α 1) (α' 1) = ergodicRateAsymSeriesTerm 4 2 1 1 := by
    ext l; simp only [ergodicRateAsymSeriesTerm_def, α, α', Matrix.cons_val_one,
      Matrix.cons_val_zero]; norm_num
  have hterm0 : ergodicRateAsymSeriesTerm 4 2 (α 0) (α' 0) = ergodicRateAsymSeriesTerm 4 2 1 1 := by
    ext l; simp only [ergodicRateAsymSeriesTerm_def, α, α', Matrix.cons_val_zero]
  have hgen := tendsto_ergodicSumRate_highSNR (N := 4) (by omega) α α' R_T S 0
    (fun k ↦ by fin_cases k <;> norm_num [α]) (fun k ↦ by fin_cases k <;> norm_num [α'])
    (fun k ↦ by fin_cases k <;> norm_num [α, α'])
  have hev1 : (fun pc : ℝ ↦ ergodicSumRate 4 α α' R_T S pc 0 -
      (2 : ℝ) * (Real.logb 2 (effSNR R_T S pc 0 * α' 0) +
        ∑' l, ergodicRateAsymSeriesTerm 4 2 (α 0) (α' 0) l)) =ᶠ[atTop]
      fun pc : ℝ ↦ (ergodicSumRate 4 α α' R_T S pc 0 -
        ∑ k : Fin 2, (Real.logb 2 (effSNR R_T S pc 0 * α' k) +
          ∑' l, ergodicRateAsymSeriesTerm 4 2 (α k) (α' k) l)) + 1 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with pc hpc
    rw [Fin.sum_univ_two, hterm0, hterm1]
    simp only [heff pc, α', Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
    rw [Real.logb_mul hpc.ne' (by norm_num : (2 : ℝ) ≠ 0), Real.logb_self_eq_one one_lt_two]; ring
  have hpart1 : Tendsto (fun pc : ℝ ↦ ergodicSumRate 4 α α' R_T S pc 0 -
      (2 : ℝ) * (Real.logb 2 (effSNR R_T S pc 0 * α' 0) +
        ∑' l, ergodicRateAsymSeriesTerm 4 2 (α 0) (α' 0) l)) atTop (𝓝 1) := by
    rw [tendsto_congr' hev1]; simpa using hgen.add (tendsto_const_nhds (x := (1 : ℝ)))
  refine ⟨hpart1, ?_⟩
  rw [show (fun pc : ℝ ↦ ergodicSumRate 4 α α' R_T S pc 0 - 2 * Real.logb 2 pc) =
      fun pc : ℝ ↦ (ergodicSumRate 4 α α' R_T S pc 0 -
        (2 : ℝ) * (Real.logb 2 (effSNR R_T S pc 0 * α' 0) +
          ∑' l, ergodicRateAsymSeriesTerm 4 2 (α 0) (α' 0) l)) +
        2 * (∑' l, ergodicRateAsymSeriesTerm 4 2 1 1 l) from
    funext fun pc ↦ by rw [heff pc, hterm0]; simp only [α', Matrix.cons_val_zero, mul_one]; ring]
  simpa [add_comm, add_left_comm, add_assoc] using
    hpart1.add (tendsto_const_nhds (x := 2 * ∑' l, ergodicRateAsymSeriesTerm 4 2 1 1 l))

/-- Divergence to `+∞` of the true OMA near-user ergodic rate (`N = 2, M = 1, L = 2, K = 1`,
`α = fun _ ↦ 1`, `α' = fun _ ↦ 0`, `R_T = 1`, `S = 0`) as `p_c → ∞`, whereas formal
substitution of `α'_0 = 0` into the NOMA high-SNR near-user series offset yields the finite
constant `-ψ(1) / ln 2`. -/
theorem counterexample_remark_5_oma_highSNR :
    let α : Fin 1 → ℝ := fun _ ↦ 1
    let α' : Fin 1 → ℝ := fun _ ↦ 0
    let R_T : Matrix (Fin 1) (Fin 1) ℂ := 1
    let S : Matrix (Fin 1) (Fin 2) ℂ := 0
    Tendsto (fun pc : ℝ ↦ ergodicRateNear 2 α α' R_T S pc 0 0) atTop atTop ∧
      (∑' l, ergodicRateAsymSeriesTerm 2 1 (α 0) (α' 0) l -
        Real.digamma 1 / Real.log 2) = -Real.digamma 1 / Real.log 2 := by
  dsimp only
  let α : Fin 1 → ℝ := fun _ ↦ 1
  let α' : Fin 1 → ℝ := fun _ ↦ 0
  let R_T : Matrix (Fin 1) (Fin 1) ℂ := 1
  let S : Matrix (Fin 1) (Fin 2) ℂ := 0
  constructor
  · have hσ : sigmaSq R_T S 0 = 1 := by
      rw [sigmaSq_def]; dsimp only [S]; simp [dotProduct, Pi.star_apply]
    have heff : ∀ pc : ℝ, effSNR R_T S pc 0 * α 0 = pc := fun pc ↦ by
      rw [effSNR_def, hσ, div_one]; simp [α]
    have hasym := tendsto_ergodicRateNear_highSNR_of_alphaEdge_eq_zero
      (N := 2) (M := 1) (L := 2) (K := 1) zero_lt_one le_rfl α α' R_T S 0 0 zero_lt_one rfl
    have hlogb_atTop : Tendsto (fun pc : ℝ ↦ Real.logb 2 pc +
        Real.digamma (antennaExcessSucc 2 1 : ℝ) / Real.log 2) atTop atTop :=
      ((Real.tendsto_log_atTop.atTop_mul_const (inv_pos.mpr (Real.log_pos one_lt_two))).congr
        fun pc ↦ by rw [← Real.log_div_log, div_eq_mul_inv]).atTop_add tendsto_const_nhds
    exact (hlogb_atTop.atTop_add hasym).congr fun pc ↦ by rw [heff pc]; ring
  · rw [show ergodicRateAsymSeriesTerm 2 1 1 0 = fun _ ↦ 0 from
      funext fun l ↦ by simp [ergodicRateAsymSeriesTerm_def, antennaExcessSucc_def],
      tsum_zero, zero_sub, neg_div]

end Counterexamples

end Papers.arxiv_2201_01422

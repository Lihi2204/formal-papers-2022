module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyang Song, Zheng Shi, Qingping Dou,
   Guanghua Yang, Yunfei Li, Shaodan Ma, "Outage Probability Analysis of HARQ-Aided Terahertz
   Communications", arXiv:2209.13638 (v1), https://arxiv.org/abs/2209.13638. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_13638.ChannelModel
public import Papers.arxiv_2209_13638.EnvelopeDistribution

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.IntermediateValue

/-!
# Type-I HARQ Exact Outage Probability, High-SNR Asymptotics, and Diversity Order

This module formalizes Section III-A ("Type-I HARQ-Aided THz Communications") and Appendix A
("Proof of `\eqref{eqn:asy I}`") of `arXiv:2209.13638v1`
(`thz-harq_202107042109.tex`) under standard Lean axioms:

1. **Exact Type-I HARQ outage probability (`typeIOutageProb_eq_pow_realCdf`,
   `typeIOutageProb_eq_pow_cdf`)**: reduction of `\eqref{eqn:pout_I2}` via fast-fading
   independence across HARQ rounds (`\eqref{eqn:pout_II}`) to the `M`-th power of the envelope
   CDF (`\eqref{eqn:pout_III}`).
2. **Mean-value representation and small-argument asymptotics
   (`exists_typeIOutageProb_meanValue`, `tendsto_upperIncompleteGamma_nhdsGT_zero_of_pos`,
   `tendsto_upperIncompleteGamma_div_nhdsGT_zero_of_neg`,
   `tendsto_alphaMuPointingRealCdf_div_nhdsGT_zero_of_pos`,
   `tendsto_alphaMuPointingRealCdf_div_nhdsGT_zero_of_neg`)**: the first mean-value theorem
   representation `\eqref{eqn:Mean}` in the pointing-error-dominated regime `α * μ - ϕ > 0` and
   the small-argument upper incomplete Gamma asymptotic `[Olver 2010, Eq. 8.7.3]` in the
   fading-dominated regime `α * μ - ϕ < 0` (`\eqref{eqn:23}`).
3. **High-SNR asymptotic outage probability and full time diversity
   (`tendsto_typeIOutageProb_div_asymptotic`, `hasDiversityOrder_typeIOutageProb`,
   `diversityOrder_typeIOutageProb`)**: proof of `\eqref{eqn:asy I}` as `ρ → ∞` and exact
   diversity order `d^{Type-I} = min(ϕ, α * μ) * M / 2` (`\eqref{eqn:div}`, `\eqref{eqn:d_I}`).

## Main declarations

* `Papers.«arxiv-2209.13638».typeIMutualInfo_lt_iff`
* `Papers.«arxiv-2209.13638».typeIOutageProb_eq_pow_realCdf`
* `Papers.«arxiv-2209.13638».typeIOutageProb_eq_pow_cdf`
* `Papers.«arxiv-2209.13638».exists_typeIOutageProb_meanValue`
* `Papers.«arxiv-2209.13638».tendsto_upperIncompleteGamma_nhdsGT_zero_of_pos`
* `Papers.«arxiv-2209.13638».tendsto_upperIncompleteGamma_div_nhdsGT_zero_of_neg`
* `Papers.«arxiv-2209.13638».tendsto_alphaMuPointingRealCdf_div_nhdsGT_zero_of_pos`
* `Papers.«arxiv-2209.13638».tendsto_alphaMuPointingRealCdf_div_nhdsGT_zero_of_neg`
* `Papers.«arxiv-2209.13638».tendsto_typeIOutageProb_div_asymptotic`
* `Papers.«arxiv-2209.13638».hasDiversityOrder_typeIOutageProb`
* `Papers.«arxiv-2209.13638».diversityOrder_typeIOutageProb`

## Source correspondence

* `thz-harq_202107042109.tex` (Section III-A, Appendix A):
  - `\eqref{eqn:pout_I2}`, `\eqref{eqn:pout_II}`: `typeIMutualInfo_lt_iff`,
    `setOf_typeIMutualInfo_lt_eq_iInter`, `typeIOutageProb_eq_pow_realCdf`.
  - `\eqref{eqn:pout_III}`: `typeIOutageProb_eq_pow_cdf`.
  - `\eqref{eqn:20}`, `\eqref{eqn:Mean}`: `exists_alphaMuPointingRealCdf_meanValue`,
    `exists_typeIOutageProb_meanValue`.
  - `[Olver 2010, Eq. 8.7.3]`, `\eqref{eqn:23}`:
    `tendsto_upperIncompleteGamma_div_nhdsGT_zero_of_neg`,
    `tendsto_alphaMuPointingRealCdf_div_nhdsGT_zero_of_neg`.
  - `\eqref{eqn:asy I}`: `tendsto_typeIOutageProb_div_asymptotic`.
  - `\eqref{eqn:div}`, `\eqref{eqn:d_I}`: `hasDiversityOrder_typeIOutageProb`,
    `diversityOrder_typeIOutageProb`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology Interval

namespace Papers.arxiv_2209_13638

/-! ### 1. Exact Type-I HARQ Outage Probability -/

/-- Nonnegativity of the Type-I HARQ accumulated mutual information for `0 < M` and `0 ≤ ρ`. -/
theorem typeIMutualInfo_nonneg {M : ℕ} (hM : 0 < M) {ρ : ℝ} (hρ : 0 ≤ ρ) (h_l : ℝ)
    (g : Fin M → ℝ) :
    0 ≤ typeIMutualInfo ρ h_l g := by
  rw [typeIMutualInfo_of_pos hM]
  obtain ⟨k₀⟩ := Fin.pos_iff_nonempty.1 hM
  refine le_trans ?_ (Finset.le_sup' (f := fun k : Fin M ↦
    Real.logb 2 (1 + instantaneousSnr ρ h_l (g k))) (Finset.mem_univ k₀))
  exact Real.logb_nonneg one_lt_two (by linarith [instantaneousSnr_nonneg hρ h_l (g k₀)])

/-- Pointwise equivalence between Type-I HARQ outage `I^{Type-I} < R` (`\eqref{eqn:pout_I2}`) and
every HARQ round having envelope `|g k| < √((2^R - 1) / ρ) / |h_l|` (`\eqref{eqn:pout_II}`) when
`0 < M`, `0 < ρ`, `h_l ≠ 0`, and `0 < R`. -/
theorem typeIMutualInfo_lt_iff {M : ℕ} (hM : 0 < M) {ρ h_l R : ℝ}
    (hρ : 0 < ρ) (hhl : h_l ≠ 0) (hR : 0 < R) (g : Fin M → ℝ) :
    typeIMutualInfo ρ h_l g < R ↔
      ∀ k : Fin M, |g k| < Real.sqrt ((2 ^ R - 1) / ρ) / |h_l| := by
  rw [typeIMutualInfo_of_pos hM, Finset.sup'_lt_iff]
  have h2R : 1 < (2 : ℝ) ^ R := Real.one_lt_rpow one_lt_two hR
  have hnum_pos : 0 < (2 ^ R - 1) / ρ := div_pos (sub_pos.2 h2R) hρ
  have hhl_pos : 0 < |h_l| := abs_pos.2 hhl
  refine ⟨fun h k ↦ ?_, fun h k _ ↦ ?_⟩
  · have hk := h k (Finset.mem_univ k)
    have h1 : 0 < 1 + instantaneousSnr ρ h_l (g k) := by
      linarith [instantaneousSnr_nonneg hρ.le h_l (g k)]
    rw [Real.logb_lt_iff_lt_rpow one_lt_two h1, instantaneousSnr_def] at hk
    have h2 : (|h_l| * |g k|) ^ 2 < (Real.sqrt ((2 ^ R - 1) / ρ)) ^ 2 := by
      rw [Real.sq_sqrt hnum_pos.le, mul_pow, sq_abs, sq_abs, lt_div_iff₀' hρ]
      linarith
    have h3 : |h_l| * |g k| < Real.sqrt ((2 ^ R - 1) / ρ) :=
      lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) h2
    exact (lt_div_iff₀' hhl_pos).2 h3
  · have h1 : 0 < 1 + instantaneousSnr ρ h_l (g k) := by
      linarith [instantaneousSnr_nonneg hρ.le h_l (g k)]
    rw [Real.logb_lt_iff_lt_rpow one_lt_two h1, instantaneousSnr_def]
    have h3 : |h_l| * |g k| < Real.sqrt ((2 ^ R - 1) / ρ) :=
      (lt_div_iff₀' hhl_pos).1 (h k)
    have h2 : (|h_l| * |g k|) ^ 2 < (Real.sqrt ((2 ^ R - 1) / ρ)) ^ 2 :=
      pow_lt_pow_left₀ h3 (by positivity) two_ne_zero
    rw [Real.sq_sqrt hnum_pos.le, mul_pow, sq_abs, sq_abs, lt_div_iff₀' hρ] at h2
    linarith

/-- Event identity decomposing the Type-I HARQ outage event into the intersection of per-round
envelope events (`\eqref{eqn:pout_I2}`, `\eqref{eqn:pout_II}`). -/
theorem setOf_typeIMutualInfo_lt_eq_iInter {Ω : Type*} {M : ℕ} (hM : 0 < M)
    {ρ h_l R : ℝ} (hρ : 0 < ρ) (hhl : h_l ≠ 0) (hR : 0 < R)
    (h_pf : Fin M → Ω → ℝ) :
    {ω | typeIMutualInfo ρ h_l (fun k ↦ h_pf k ω) < R} =
      ⋂ k : Fin M, {ω | |h_pf k ω| < Real.sqrt ((2 ^ R - 1) / ρ) / |h_l|} := by
  ext ω
  simp only [mem_ofPred_eq, mem_iInter]
  exact typeIMutualInfo_lt_iff hM hρ hhl hR (fun k ↦ h_pf k ω)

/-- Vanishing of Type-I HARQ outage probability for nonpositive target rates `R ≤ 0`. -/
theorem outageProb_typeIMutualInfo_eq_zero_of_nonpos {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {M : ℕ} (hM : 0 < M) {ρ R : ℝ} (hρ : 0 ≤ ρ) (hR : R ≤ 0)
    (h_l : ℝ) (h_pf : Fin M → Ω → ℝ) :
    outageProb P (fun ω ↦ typeIMutualInfo ρ h_l (fun k ↦ h_pf k ω)) R = 0 := by
  rw [outageProb_def]
  have hempty : {ω | typeIMutualInfo ρ h_l (fun k ↦ h_pf k ω) < R} = ∅ := by
    ext ω
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
    exact hR.trans (typeIMutualInfo_nonneg hM hρ h_l _)
  rw [hempty, measureReal_empty]

/-- **Exact Type-I HARQ outage probability for general real `μ > 0` (`\eqref{eqn:pout_II}`)**:
under independent fast fading across `M ≥ 1` HARQ rounds, the outage probability equals the `M`-th
power of the combined $\alpha$-$\mu$ and pointing-error envelope CDF evaluated at
`√((2^R - 1) / ρ) / |h_l|`. -/
theorem typeIOutageProb_eq_pow_realCdf {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : ℕ} (hM : 1 ≤ M) {h_pf : Fin M → Ω → ℝ} {α μ ϕ S_0 h_hat ρ h_l : ℝ}
    (hα : 0 < α) (hμ : 0 < μ) (hϕ : 0 < ϕ) (hS : 0 < S_0) (hh : 0 < h_hat)
    (hρ : 0 < ρ) (hhl : h_l ≠ 0) (R : ℝ)
    (hfam : IsFastFadingHarqFamily P h_pf α μ ϕ S_0 h_hat) :
    outageProb P (fun ω ↦ typeIMutualInfo ρ h_l (fun k ↦ h_pf k ω)) R =
      (alphaMuPointingRealCdf α μ ϕ S_0 h_hat (Real.sqrt ((2 ^ R - 1) / ρ) / |h_l|)) ^ M := by
  have hM_pos : 0 < M := Nat.succ_le_iff.1 hM
  rcases le_or_gt R 0 with hR | hR
  · rw [outageProb_typeIMutualInfo_eq_zero_of_nonpos P hM_pos hρ.le hR h_l h_pf]
    have h2R : (2 : ℝ) ^ R ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two hR
    have hnum : (2 ^ R - 1) / ρ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h2R) hρ.le
    have hu : Real.sqrt ((2 ^ R - 1) / ρ) / |h_l| ≤ 0 := by
      rw [Real.sqrt_eq_zero_of_nonpos hnum, zero_div]
    rw [alphaMuPointingRealCdf_of_nonpos _ _ _ _ _ hu, zero_pow (Nat.pos_iff_ne_zero.1 hM_pos)]
  · let u : ℝ := Real.sqrt ((2 ^ R - 1) / ρ) / |h_l|
    have : IsProbabilityMeasure P := hfam.indep.isProbabilityMeasure
    rw [outageProb_def, setOf_typeIMutualInfo_lt_eq_iInter hM_pos hρ hhl hR h_pf]
    have hev : (⋂ k : Fin M, {ω | |h_pf k ω| < u}) =
        ⋂ k : Fin M, (fun ω ↦ |h_pf k ω|) ⁻¹' Iio u := by
      ext ω; simp [u]
    rw [hev, measureReal_def,
      hfam.iIndepFun_abs.meas_iInter (fun _ ↦ ⟨Iio u, measurableSet_Iio, rfl⟩),
      ENNReal.toReal_prod]
    have hterm : ∀ k : Fin M,
        (P ((fun ω ↦ |h_pf k ω|) ⁻¹' Iio u)).toReal =
          alphaMuPointingRealCdf α μ ϕ S_0 h_hat u := by
      intro k
      have hlaw := hfam.hasLaw_abs k
      have hmap : P.map (fun ω ↦ |h_pf k ω|) (Iio u) =
          P ((fun ω ↦ |h_pf k ω|) ⁻¹' Iio u) :=
        Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Iio
      rw [← hmap, hlaw.map_eq, ← measureReal_def,
        measureReal_Iio_alphaMuPointingMeasure hα hμ hϕ hS hh u]
    simp only [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin, u]

/-- **Closed-form Type-I HARQ outage probability for integer `μ ≥ 1` (`\eqref{eqn:pout_III}`)**:
specialization of `typeIOutageProb_eq_pow_realCdf` using the finite-sum incomplete-Gamma CDF
`alphaMuPointingCdf`. -/
theorem typeIOutageProb_eq_pow_cdf {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M μ : ℕ} (hM : 1 ≤ M) (hμ : 1 ≤ μ) {h_pf : Fin M → Ω → ℝ}
    {α ϕ S_0 h_hat ρ h_l : ℝ} (hα : 0 < α) (hϕ : 0 < ϕ) (hS : 0 < S_0) (hh : 0 < h_hat)
    (hρ : 0 < ρ) (hhl : h_l ≠ 0) (R : ℝ)
    (hfam : IsFastFadingHarqFamily P h_pf α (μ : ℝ) ϕ S_0 h_hat) :
    outageProb P (fun ω ↦ typeIMutualInfo ρ h_l (fun k ↦ h_pf k ω)) R =
      (alphaMuPointingCdf α ϕ S_0 h_hat μ (Real.sqrt ((2 ^ R - 1) / ρ) / |h_l|)) ^ M := by
  have hμ_pos : (0 : ℝ) < (μ : ℝ) := Nat.cast_pos.2 (Nat.succ_le_iff.1 hμ)
  rw [typeIOutageProb_eq_pow_realCdf hM hα hμ_pos hϕ hS hh hρ hhl R hfam,
    alphaMuPointingRealCdf_nat_eq_cdf hα hμ hϕ hS hh]

/-! ### 2. Appendix A Mean-Value Representation and Small-Argument Asymptotics -/

/-- First mean-value theorem representation (`\eqref{eqn:Mean}`) for `alphaMuPointingRealCdf` on
`(0, u]` in the pointing-error-dominated regime `0 < α * μ - ϕ`. -/
theorem exists_alphaMuPointingRealCdf_meanValue {α μ ϕ S_0 h_hat u : ℝ}
    (hα : 0 < α) (hμ : 0 < μ) (hϕ : 0 < ϕ) (hS : 0 < S_0) (hh : 0 < h_hat)
    (hdom : 0 < α * μ - ϕ) (hu : 0 < u) :
    ∃ ς ∈ Set.Icc (0 : ℝ) u,
      alphaMuPointingRealCdf α μ ϕ S_0 h_hat u =
        Real.upperIncompleteGamma ((α * μ - ϕ) / α) (μ * ς ^ α / (S_0 ^ α * h_hat ^ α)) *
          μ ^ (ϕ / α) / (S_0 ^ ϕ * h_hat ^ ϕ * Real.Gamma μ) * u ^ ϕ := by
  let g : ℝ → ℝ := fun t ↦
    Real.upperIncompleteGamma ((α * μ - ϕ) / α) (μ * t ^ α / (S_0 ^ α * h_hat ^ α))
  have ha : 0 < (α * μ - ϕ) / α := div_pos hdom hα
  have hg_cont : ContinuousOn g (Icc 0 u) := by
    refine (Real.continuous_upperIncompleteGamma ha).comp_continuousOn ?_
    intro t _
    have hc_pow : ContinuousWithinAt (fun s : ℝ ↦ s ^ α) (Icc 0 u) t :=
      (Real.continuousAt_rpow_const t α (Or.inr hα.le)).continuousWithinAt
    exact ((continuousWithinAt_const.mul hc_pow).div_const _)
  have hne : (Icc (0 : ℝ) u).Nonempty := ⟨0, left_mem_Icc.2 hu.le⟩
  obtain ⟨t_min, ht_min, hmin⟩ := isCompact_Icc.exists_isMinOn hne hg_cont
  obtain ⟨t_max, ht_max, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hg_cont
  let c : ℝ := ϕ * μ ^ (ϕ / α) / (S_0 ^ ϕ * h_hat ^ ϕ * Real.Gamma μ)
  have hG : 0 < Real.Gamma μ := Real.Gamma_pos_of_pos hμ
  have hc : 0 < c := by dsimp [c]; positivity
  have hint_weight : ∫ t in Ioc 0 u, c * t ^ (ϕ - 1) =
      μ ^ (ϕ / α) / (S_0 ^ ϕ * h_hat ^ ϕ * Real.Gamma μ) * u ^ ϕ := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hu.le,
      integral_rpow (Or.inl (by linarith : (-1 : ℝ) < ϕ - 1)),
      sub_add_cancel, Real.zero_rpow hϕ.ne', sub_zero]
    dsimp [c]
    have hϕ_ne : ϕ ≠ 0 := hϕ.ne'
    have hden_ne : S_0 ^ ϕ * h_hat ^ ϕ * Real.Gamma μ ≠ 0 := by positivity
    field_simp [hϕ_ne, hden_ne]
  have hint_w_on : IntegrableOn (fun t : ℝ ↦ c * t ^ (ϕ - 1)) (Ioc 0 u) := by
    refine Integrable.of_integral_ne_zero ?_
    rw [hint_weight]
    positivity
  have hint_pdf_on : IntegrableOn (alphaMuPointingPdf α μ ϕ S_0 h_hat) (Ioc 0 u) :=
    (integrable_alphaMuPointingPdf hα hμ hϕ hS hh).integrableOn
  have h_lower : g t_min * (μ ^ (ϕ / α) / (S_0 ^ ϕ * h_hat ^ ϕ * Real.Gamma μ) * u ^ ϕ) ≤
      alphaMuPointingRealCdf α μ ϕ S_0 h_hat u := by
    rw [alphaMuPointingRealCdf_of_pos _ _ _ _ _ hu, ← hint_weight, ← integral_const_mul]
    refine setIntegral_mono_on (hint_w_on.const_mul _) hint_pdf_on measurableSet_Ioc fun t ht ↦ ?_
    have ht_icc : t ∈ Icc (0 : ℝ) u := ⟨ht.1.le, ht.2⟩
    rw [alphaMuPointingPdf_of_pos _ _ _ _ _ ht.1]
    have hprod : g t_min * (c * t ^ (ϕ - 1)) ≤ g t * (c * t ^ (ϕ - 1)) :=
      mul_le_mul_of_nonneg_right (hmin ht_icc) (by have := ht.1; positivity)
    convert hprod using 1
    dsimp [c, g]; ring
  have h_upper : alphaMuPointingRealCdf α μ ϕ S_0 h_hat u ≤
      g t_max * (μ ^ (ϕ / α) / (S_0 ^ ϕ * h_hat ^ ϕ * Real.Gamma μ) * u ^ ϕ) := by
    rw [alphaMuPointingRealCdf_of_pos _ _ _ _ _ hu, ← hint_weight, ← integral_const_mul]
    refine setIntegral_mono_on hint_pdf_on (hint_w_on.const_mul _) measurableSet_Ioc fun t ht ↦ ?_
    have ht_icc : t ∈ Icc (0 : ℝ) u := ⟨ht.1.le, ht.2⟩
    rw [alphaMuPointingPdf_of_pos _ _ _ _ _ ht.1]
    have hprod : g t * (c * t ^ (ϕ - 1)) ≤ g t_max * (c * t ^ (ϕ - 1)) :=
      mul_le_mul_of_nonneg_right (hmax ht_icc) (by have := ht.1; positivity)
    convert hprod using 1
    dsimp [c, g]; ring
  let K : ℝ := μ ^ (ϕ / α) / (S_0 ^ ϕ * h_hat ^ ϕ * Real.Gamma μ) * u ^ ϕ
  have hK : 0 < K := by dsimp [K]; positivity
  have hq_mem : alphaMuPointingRealCdf α μ ϕ S_0 h_hat u / K ∈ Icc (g t_min) (g t_max) :=
    ⟨(le_div_iff₀ hK).2 h_lower, (div_le_iff₀ hK).2 h_upper⟩
  obtain ⟨ς, hς_uicc, hς_eq⟩ := intermediate_value_uIcc
    (hg_cont.mono (uIcc_subset_Icc ht_min ht_max)) (Icc_subset_uIcc hq_mem)
  refine ⟨ς, uIcc_subset_Icc ht_min ht_max hς_uicc, ?_⟩
  have hmul : alphaMuPointingRealCdf α μ ϕ S_0 h_hat u = g ς * K :=
    (div_eq_iff hK.ne').1 hς_eq.symm
  rw [hmul]
  dsimp [g, K]
  ring

/-- **Appendix A mean-value representation (`\eqref{eqn:Mean}`)**: for `0 < α * μ - ϕ` and
`0 < R`, there exists `ς ∈ [0, u]` with `u = √((2^R - 1) / ρ) / |h_l|` such that `P_{out}^{Type-I}`
equals the closed-form product evaluated at `ς`. -/
theorem exists_typeIOutageProb_meanValue {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : ℕ} (hM : 1 ≤ M) {h_pf : Fin M → Ω → ℝ} {α μ ϕ S_0 h_hat ρ h_l R : ℝ}
    (hα : 0 < α) (hμ : 0 < μ) (hϕ : 0 < ϕ) (hS : 0 < S_0) (hh : 0 < h_hat)
    (hρ : 0 < ρ) (hhl : h_l ≠ 0) (hR : 0 < R) (hdom : 0 < α * μ - ϕ)
    (hfam : IsFastFadingHarqFamily P h_pf α μ ϕ S_0 h_hat) :
    let u := Real.sqrt ((2 ^ R - 1) / ρ) / |h_l|
    ∃ ς ∈ Set.Icc (0 : ℝ) u,
      outageProb P (fun ω ↦ typeIMutualInfo ρ h_l (fun k ↦ h_pf k ω)) R =
        (Real.upperIncompleteGamma ((α * μ - ϕ) / α) (μ * ς ^ α / (S_0 ^ α * h_hat ^ α)) *
          μ ^ (ϕ / α) / (S_0 ^ ϕ * h_hat ^ ϕ * Real.Gamma μ) * u ^ ϕ) ^ M := by
  intro u
  have h2R : 1 < (2 : ℝ) ^ R := Real.one_lt_rpow one_lt_two hR
  have hu : 0 < u := div_pos (Real.sqrt_pos.2 (div_pos (sub_pos.2 h2R) hρ)) (abs_pos.2 hhl)
  obtain ⟨ς, hς_mem, hς_eq⟩ :=
    exists_alphaMuPointingRealCdf_meanValue hα hμ hϕ hS hh hdom hu
  refine ⟨ς, hς_mem, ?_⟩
  rw [typeIOutageProb_eq_pow_realCdf hM hα hμ hϕ hS hh hρ hhl R hfam]
  change (alphaMuPointingRealCdf α μ ϕ S_0 h_hat u) ^ M = _
  rw [hς_eq]

/-- Small-argument limit of `Real.upperIncompleteGamma a y` as `y → 0⁺` for `0 < a`. -/
theorem tendsto_upperIncompleteGamma_nhdsGT_zero_of_pos {a : ℝ} (ha : 0 < a) :
    Tendsto (Real.upperIncompleteGamma a) (𝓝[>] 0) (𝓝 (Real.Gamma a)) := by
  have hc := ((Real.continuous_upperIncompleteGamma ha).continuousAt (x := 0)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  rwa [Real.upperIncompleteGamma_zero_right ha] at hc

/-- **Small-argument asymptotic of the upper incomplete Gamma function
(`[Olver 2010, Eq. 8.7.3]`)**: for `a < 0`, `Γ(a, y) / (-y^a / a) → 1` as `y → 0⁺`. -/
theorem tendsto_upperIncompleteGamma_div_nhdsGT_zero_of_neg {a : ℝ} (ha : a < 0) :
    Tendsto (fun y : ℝ ↦ Real.upperIncompleteGamma a y / (-y ^ a / a)) (𝓝[>] 0) (𝓝 1) := by
  have h_upper : ∀ᶠ y : ℝ in 𝓝[>] 0,
      Real.upperIncompleteGamma a y / (-y ^ a / a) ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    have hden : 0 < -y ^ a / a :=
      div_pos_of_neg_of_neg (neg_lt_zero.2 (Real.rpow_pos_of_pos hy _)) ha
    have hint_eq : ∫ t in Ioi y, t ^ (a - 1) = -y ^ a / a := by
      rw [integral_Ioi_rpow_of_lt (by linarith : a - 1 < -1) hy, sub_add_cancel]
    rw [div_le_one hden, Real.upperIncompleteGamma_eq_integral hy.le, ← hint_eq]
    refine setIntegral_mono_on (Real.integrableOn_rpow_mul_exp_neg_Ioi hy)
      (integrableOn_Ioi_rpow_of_lt (by linarith : a - 1 < -1) hy) measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < t := hy.trans ht
    calc
      t ^ (a - 1) * Real.exp (-t) ≤ t ^ (a - 1) * 1 :=
        mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.2 (by linarith)) (Real.rpow_nonneg ht0.le _)
      _ = t ^ (a - 1) := mul_one _
  have h_lower : ∀ᶠ y : ℝ in 𝓝[>] 0,
      Real.exp (-y ^ ((1 : ℝ) / 2)) * (1 - y ^ (-a / 2)) ≤
        Real.upperIncompleteGamma a y / (-y ^ a / a) := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with y hy
    obtain ⟨hy0, hy1⟩ := hy
    let b : ℝ := y ^ ((1 : ℝ) / 2)
    have hyb : y < b := by
      conv_lhs => rw [← Real.rpow_one y]
      exact Real.rpow_lt_rpow_of_exponent_gt hy0 hy1 (by norm_num)
    have hb0 : 0 < b := Real.rpow_pos_of_pos hy0 _
    have hden : 0 < -y ^ a / a :=
      div_pos_of_neg_of_neg (neg_lt_zero.2 (Real.rpow_pos_of_pos hy0 _)) ha
    have hint_ioc : ∫ t in Ioc y b, t ^ (a - 1) = (b ^ a - y ^ a) / a := by
      have h0not : (0 : ℝ) ∉ [[y, b]] := notMem_uIcc_of_lt hy0 (hy0.trans hyb)
      rw [← intervalIntegral.integral_of_le hyb.le,
        integral_rpow (Or.inr ⟨(by linarith : a - 1 ≠ -1), h0not⟩), sub_add_cancel]
    have h_mono_set : ∫ t in Ioc y b, t ^ (a - 1) * Real.exp (-t) ≤
        Real.upperIncompleteGamma a y := by
      rw [Real.upperIncompleteGamma_eq_integral hy0.le]
      refine setIntegral_mono_set (Real.integrableOn_rpow_mul_exp_neg_Ioi hy0)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
          mul_nonneg (Real.rpow_nonneg (hy0.trans ht).le _) (Real.exp_nonneg _))
        Ioc_subset_Ioi_self.eventuallySubset
    have h_mono_fun : Real.exp (-b) * ((b ^ a - y ^ a) / a) ≤
        ∫ t in Ioc y b, t ^ (a - 1) * Real.exp (-t) := by
      rw [← hint_ioc, ← integral_const_mul]
      have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (a - 1)) (Icc y b) := fun t ht ↦
        (Real.continuousAt_rpow_const t (a - 1) (Or.inl (hy0.trans_le ht.1).ne')).continuousWithinAt
      have hint_on : IntegrableOn (fun t : ℝ ↦ t ^ (a - 1)) (Ioc y b) :=
        hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      refine setIntegral_mono_on (hint_on.const_mul _)
        ((Real.integrableOn_rpow_mul_exp_neg_Ioi hy0).mono_set Ioc_subset_Ioi_self)
        measurableSet_Ioc fun t ht ↦ ?_
      have ht0 : 0 < t := hy0.trans ht.1
      calc
        Real.exp (-b) * t ^ (a - 1) = t ^ (a - 1) * Real.exp (-b) := mul_comm _ _
        _ ≤ t ^ (a - 1) * Real.exp (-t) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [ht.2]))
            (Real.rpow_nonneg ht0.le _)
    have h_alg : (b ^ a - y ^ a) / a / (-y ^ a / a) = 1 - y ^ (-a / 2) := by
      have ha_ne : a ≠ 0 := ha.ne
      have hya_ne : y ^ a ≠ 0 := (Real.rpow_pos_of_pos hy0 _).ne'
      have hb_pow : b ^ a = y ^ ((1 / 2) * a) := by
        dsimp [b]; rw [← Real.rpow_mul hy0.le]
      have hdiv : b ^ a / y ^ a = y ^ (-a / 2) := by
        rw [hb_pow, ← Real.rpow_sub hy0]
        congr 1; ring
      calc
        (b ^ a - y ^ a) / a / (-y ^ a / a) = 1 - b ^ a / y ^ a := by
          field_simp [ha_ne, hya_ne]; ring
        _ = 1 - y ^ (-a / 2) := by rw [hdiv]
    calc
      Real.exp (-y ^ ((1 : ℝ) / 2)) * (1 - y ^ (-a / 2))
        = (Real.exp (-b) * ((b ^ a - y ^ a) / a)) / (-y ^ a / a) := by
          rw [mul_div_assoc, h_alg]
      _ ≤ Real.upperIncompleteGamma a y / (-y ^ a / a) :=
          div_le_div_of_nonneg_right (h_mono_fun.trans h_mono_set) hden.le
  have h_lim_lower :
      Tendsto (fun y : ℝ ↦ Real.exp (-y ^ ((1 : ℝ) / 2)) * (1 - y ^ (-a / 2))) (𝓝[>] 0) (𝓝 1) := by
    have h1 : Tendsto (fun y : ℝ ↦ y ^ ((1 : ℝ) / 2)) (𝓝[>] 0) (𝓝 0) := by
      have hc := (Real.continuousAt_rpow_const 0 ((1 : ℝ) / 2)
        (Or.inr (by norm_num))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa [Real.zero_rpow (by norm_num : ((1 : ℝ) / 2) ≠ 0)] using hc
    have h2 : Tendsto (fun y : ℝ ↦ y ^ (-a / 2)) (𝓝[>] 0) (𝓝 0) := by
      have hpos : 0 < -a / 2 := by linarith
      have hc := (Real.continuousAt_rpow_const 0 (-a / 2) (Or.inr hpos.le)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa [Real.zero_rpow hpos.ne'] using hc
    have h3 : Tendsto (fun y : ℝ ↦ Real.exp (-y ^ ((1 : ℝ) / 2)) * (1 - y ^ (-a / 2)))
        (𝓝[>] 0) (𝓝 (Real.exp (-0) * (1 - 0))) :=
      (Real.continuous_exp.continuousAt.tendsto.comp h1.neg).mul (tendsto_const_nhds.sub h2)
    simpa using h3
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lim_lower tendsto_const_nhds h_lower h_upper

/-- Small-`x` asymptotic of `alphaMuPointingRealCdf` as `x → 0⁺` in the pointing-error-dominated
regime `0 < α * μ - ϕ`. -/
theorem tendsto_alphaMuPointingRealCdf_div_nhdsGT_zero_of_pos {α μ ϕ S_0 h_hat : ℝ}
    (hα : 0 < α) (hμ : 0 < μ) (hϕ : 0 < ϕ) (hS : 0 < S_0) (hh : 0 < h_hat)
    (hdom : 0 < α * μ - ϕ) :
    Tendsto (fun x : ℝ ↦
        alphaMuPointingRealCdf α μ ϕ S_0 h_hat x /
          ((Real.Gamma ((α * μ - ϕ) / α) * μ ^ (ϕ / α) /
            (S_0 ^ ϕ * h_hat ^ ϕ * Real.Gamma μ)) * x ^ ϕ))
      (𝓝[>] 0) (𝓝 1) := by
  let C : ℝ := Real.Gamma ((α * μ - ϕ) / α) * μ ^ (ϕ / α) /
    (S_0 ^ ϕ * h_hat ^ ϕ * Real.Gamma μ)
  have ha : 0 < (α * μ - ϕ) / α := div_pos hdom hα
  have hGa : 0 < Real.Gamma ((α * μ - ϕ) / α) := Real.Gamma_pos_of_pos ha
  have hGμ : 0 < Real.Gamma μ := Real.Gamma_pos_of_pos hμ
  have hC : 0 < C := by dsimp [C]; positivity
  choose ς hς_mem hς_eq using fun x (hx : x ∈ Ioi (0 : ℝ)) ↦
    exists_alphaMuPointingRealCdf_meanValue hα hμ hϕ hS hh hdom hx
  let ξ : ℝ → ℝ := fun x ↦ if hx : 0 < x then ς x hx else 0
  have hξ_lim : Tendsto ξ (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      simpa [ξ, hx] using (hς_mem x hx).1
    · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      simpa [ξ, hx] using (hς_mem x hx).2
  have h_arg_lim : Tendsto (fun x : ℝ ↦ μ * (ξ x) ^ α / (S_0 ^ α * h_hat ^ α)) (𝓝[>] 0) (𝓝 0) := by
    have hc_pow := (Real.continuousAt_rpow_const 0 α (Or.inr hα.le)).tendsto.comp hξ_lim
    simpa [Real.zero_rpow hα.ne'] using (hc_pow.const_mul μ).div_const (S_0 ^ α * h_hat ^ α)
  have h_ug_lim :
      Tendsto (fun x : ℝ ↦ Real.upperIncompleteGamma ((α * μ - ϕ) / α)
        (μ * (ξ x) ^ α / (S_0 ^ α * h_hat ^ α)) / Real.Gamma ((α * μ - ϕ) / α))
        (𝓝[>] 0) (𝓝 1) := by
    have h1 := ((Real.continuous_upperIncompleteGamma ha).continuousAt.tendsto.comp
      h_arg_lim).div_const (Real.Gamma ((α * μ - ϕ) / α))
    rwa [Real.upperIncompleteGamma_zero_right ha, div_self hGa.ne'] at h1
  refine h_ug_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  have hξx : ξ x = ς x hx := dite_eq_left hx
  rw [hξx, hς_eq x hx]
  have hGa_ne : Real.Gamma ((α * μ - ϕ) / α) ≠ 0 := hGa.ne'
  have hxϕ_ne : x ^ ϕ ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  have hden_ne : S_0 ^ ϕ * h_hat ^ ϕ * Real.Gamma μ ≠ 0 := by positivity
  field_simp [hGa_ne, hxϕ_ne, hden_ne]

/-- Small-`x` asymptotic of `alphaMuPointingRealCdf` as `x → 0⁺` in the fading-dominated regime
`α * μ - ϕ < 0` (`\eqref{eqn:23}`). -/
theorem tendsto_alphaMuPointingRealCdf_div_nhdsGT_zero_of_neg {α μ ϕ S_0 h_hat : ℝ}
    (hα : 0 < α) (hμ : 0 < μ) (hϕ : 0 < ϕ) (hS : 0 < S_0) (hh : 0 < h_hat)
    (hdom : α * μ - ϕ < 0) :
    Tendsto (fun x : ℝ ↦
        alphaMuPointingRealCdf α μ ϕ S_0 h_hat x /
          ((ϕ * μ ^ (μ - 1) /
            (Real.Gamma μ * (ϕ - α * μ) * S_0 ^ (α * μ) * h_hat ^ (α * μ))) * x ^ (α * μ)))
      (𝓝[>] 0) (𝓝 1) := by
  let a : ℝ := (α * μ - ϕ) / α
  have ha : a < 0 := div_neg_of_neg_of_pos hdom hα
  let C₁ : ℝ := ϕ * μ ^ (μ - 1) /
    (Real.Gamma μ * (ϕ - α * μ) * S_0 ^ (α * μ) * h_hat ^ (α * μ))
  have hGμ : 0 < Real.Gamma μ := Real.Gamma_pos_of_pos hμ
  have hϕαμ : 0 < ϕ - α * μ := sub_pos.2 (sub_neg.1 hdom)
  have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity
  let C₀ : ℝ := α * ϕ * μ ^ μ /
    ((ϕ - α * μ) * S_0 ^ (α * μ) * h_hat ^ (α * μ) * Real.Gamma μ)
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  have hint_mono : ∀ x : ℝ, 0 < x → ∫ t in Ioc 0 x, C₀ * t ^ (α * μ - 1) = C₁ * x ^ (α * μ) := by
    intro x hx
    have hαμ : 0 < α * μ := mul_pos hα hμ
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hx.le,
      integral_rpow (Or.inl (by linarith : (-1 : ℝ) < α * μ - 1)),
      sub_add_cancel, Real.zero_rpow hαμ.ne', sub_zero]
    dsimp [C₀, C₁]
    have hμ_pow : μ ^ μ = μ * μ ^ (μ - 1) := by
      calc
        μ ^ μ = μ ^ (1 + (μ - 1)) := by congr 1; ring
        _ = μ * μ ^ (μ - 1) := by rw [Real.rpow_add hμ, Real.rpow_one]
    rw [hμ_pow]
    have hα_ne : α ≠ 0 := hα.ne'
    have hμ_ne : μ ≠ 0 := hμ.ne'
    have hden_ne : Real.Gamma μ * (ϕ - α * μ) * S_0 ^ (α * μ) * h_hat ^ (α * μ) ≠ 0 := by positivity
    field_simp [hα_ne, hμ_ne, hden_ne]
  have h_pointwise : ∀ t : ℝ, 0 < t →
      (ϕ * μ ^ (ϕ / α) * t ^ (ϕ - 1) / (S_0 ^ ϕ * h_hat ^ ϕ * Real.Gamma μ)) *
        (-(μ * t ^ α / (S_0 ^ α * h_hat ^ α)) ^ a / a) =
      C₀ * t ^ (α * μ - 1) := by
    intro t ht
    let c : ℝ := μ / (S_0 ^ α * h_hat ^ α)
    have hc : 0 < c := by positivity
    have hy_eq : μ * t ^ α / (S_0 ^ α * h_hat ^ α) = c * t ^ α := by dsimp [c]; ring
    have hca : c ^ a = μ ^ ((α * μ - ϕ) / α) / (S_0 ^ (α * μ - ϕ) * h_hat ^ (α * μ - ϕ)) := by
      dsimp [c, a]
      rw [Real.div_rpow hμ.le (by positivity), Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hS.le, ← Real.rpow_mul hh.le, mul_div_cancel₀ _ hα.ne']
    have hta : (t ^ α) ^ a = t ^ (α * μ - ϕ) := by
      dsimp [a]; rw [← Real.rpow_mul ht.le, mul_div_cancel₀ _ hα.ne']
    have hpow_μ : μ ^ (ϕ / α) * μ ^ ((α * μ - ϕ) / α) = μ ^ μ := by
      rw [← Real.rpow_add hμ]; congr 1; field_simp [hα.ne']; ring
    have hpow_S : S_0 ^ ϕ * S_0 ^ (α * μ - ϕ) = S_0 ^ (α * μ) := by
      rw [← Real.rpow_add hS]; congr 1; ring
    have hpow_h : h_hat ^ ϕ * h_hat ^ (α * μ - ϕ) = h_hat ^ (α * μ) := by
      rw [← Real.rpow_add hh]; congr 1; ring
    have hpow_t : t ^ (ϕ - 1) * t ^ (α * μ - ϕ) = t ^ (α * μ - 1) := by
      rw [← Real.rpow_add ht]; congr 1; ring
    have h_neg_a : -a = (ϕ - α * μ) / α := by dsimp [a]; ring
    rw [hy_eq, Real.mul_rpow hc.le (Real.rpow_nonneg ht.le _), hca, hta,
      neg_div, ← div_neg, h_neg_a]
    dsimp [C₀]
    have hα_ne : α ≠ 0 := hα.ne'
    have hG_ne : Real.Gamma μ ≠ 0 := hGμ.ne'
    have hϕαμ_ne : ϕ - α * μ ≠ 0 := hϕαμ.ne'
    have hSϕ_ne : S_0 ^ ϕ ≠ 0 := (Real.rpow_pos_of_pos hS _).ne'
    have hhϕ_ne : h_hat ^ ϕ ≠ 0 := (Real.rpow_pos_of_pos hh _).ne'
    have hSαμ_ne : S_0 ^ (α * μ - ϕ) ≠ 0 := (Real.rpow_pos_of_pos hS _).ne'
    have hhαμ_ne : h_hat ^ (α * μ - ϕ) ≠ 0 := (Real.rpow_pos_of_pos hh _).ne'
    calc
      ϕ * μ ^ (ϕ / α) * t ^ (ϕ - 1) / (S_0 ^ ϕ * h_hat ^ ϕ * Real.Gamma μ) *
          (μ ^ ((α * μ - ϕ) / α) / (S_0 ^ (α * μ - ϕ) * h_hat ^ (α * μ - ϕ)) *
            t ^ (α * μ - ϕ) / ((ϕ - α * μ) / α))
        = α * ϕ * (μ ^ (ϕ / α) * μ ^ ((α * μ - ϕ) / α)) * (t ^ (ϕ - 1) * t ^ (α * μ - ϕ)) /
            ((ϕ - α * μ) * (S_0 ^ ϕ * S_0 ^ (α * μ - ϕ)) *
              (h_hat ^ ϕ * h_hat ^ (α * μ - ϕ)) * Real.Gamma μ) := by
          field_simp [hα_ne, hG_ne, hϕαμ_ne, hSϕ_ne, hhϕ_ne, hSαμ_ne, hhαμ_ne]
      _ = α * ϕ * μ ^ μ * t ^ (α * μ - 1) /
            ((ϕ - α * μ) * S_0 ^ (α * μ) * h_hat ^ (α * μ) * Real.Gamma μ) := by
          rw [hpow_μ, hpow_t, hpow_S, hpow_h]
      _ = α * ϕ * μ ^ μ /
            ((ϕ - α * μ) * S_0 ^ (α * μ) * h_hat ^ (α * μ) * Real.Gamma μ) * t ^ (α * μ - 1) := by
          ring
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδ_bound⟩ := Metric.tendsto_nhdsWithin_nhds.1
    (tendsto_upperIncompleteGamma_div_nhdsGT_zero_of_neg ha) (ε / 2) (half_pos hε)
  let x₀ : ℝ := (δ * S_0 ^ α * h_hat ^ α / μ) ^ (1 / α)
  have hx₀ : 0 < x₀ := by dsimp [x₀]; positivity
  refine ⟨x₀, hx₀, fun x hx_gt hx_dist ↦ ?_⟩
  have hx_pos : 0 < x := hx_gt
  rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos] at hx_dist
  have h_y_bound : ∀ t ∈ Ioc 0 x, μ * t ^ α / (S_0 ^ α * h_hat ^ α) ∈ Ioo 0 δ := by
    intro t ht
    have ht_nonneg : 0 ≤ t := ht.1.le
    refine ⟨by have := ht.1; positivity, ?_⟩
    have ht_lt : t < x₀ := ht.2.trans_lt hx_dist
    have hx₀_pow : x₀ ^ α = δ * S_0 ^ α * h_hat ^ α / μ := by
      dsimp [x₀]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one]
    have hμ_ne : μ ≠ 0 := hμ.ne'
    have hS_ne : S_0 ^ α * h_hat ^ α ≠ 0 := by positivity
    calc
      μ * t ^ α / (S_0 ^ α * h_hat ^ α)
        < μ * x₀ ^ α / (S_0 ^ α * h_hat ^ α) := by gcongr
      _ = μ * (δ * S_0 ^ α * h_hat ^ α / μ) / (S_0 ^ α * h_hat ^ α) := by rw [hx₀_pow]
      _ = δ := by field_simp [hμ_ne, hS_ne]
  have hint_w_on : IntegrableOn (fun t : ℝ ↦ C₀ * t ^ (α * μ - 1)) (Ioc 0 x) := by
    refine Integrable.of_integral_ne_zero ?_
    rw [hint_mono x hx_pos]
    positivity
  have hint_pdf_on : IntegrableOn (alphaMuPointingPdf α μ ϕ S_0 h_hat) (Ioc 0 x) :=
    (integrable_alphaMuPointingPdf hα hμ hϕ hS hh).integrableOn
  have h_low_int :
      (1 - ε / 2) * (C₁ * x ^ (α * μ)) ≤ alphaMuPointingRealCdf α μ ϕ S_0 h_hat x := by
    rw [alphaMuPointingRealCdf_of_pos _ _ _ _ _ hx_pos, ← hint_mono x hx_pos, ← integral_const_mul]
    refine setIntegral_mono_on (hint_w_on.const_mul _) hint_pdf_on measurableSet_Ioc fun t ht ↦ ?_
    have hy := h_y_bound t ht
    have hdist_y := hδ_bound hy.1 (by rw [Real.dist_eq, sub_zero, abs_of_pos hy.1]; exact hy.2)
    rw [Real.dist_eq, abs_lt] at hdist_y
    let y : ℝ := μ * t ^ α / (S_0 ^ α * h_hat ^ α)
    have hden_y : 0 < -y ^ a / a :=
      div_pos_of_neg_of_neg (neg_lt_zero.2 (Real.rpow_pos_of_pos hy.1 _)) ha
    have hug_low : (1 - ε / 2) * (-y ^ a / a) ≤ Real.upperIncompleteGamma a y := by
      have h1 : 1 - ε / 2 < Real.upperIncompleteGamma a y / (-y ^ a / a) := by
        linarith [hdist_y.1]
      exact ((lt_div_iff₀ hden_y).1 h1).le
    rw [alphaMuPointingPdf_of_pos _ _ _ _ _ ht.1, ← h_pointwise t ht.1]
    have hpref : 0 ≤ ϕ * μ ^ (ϕ / α) * t ^ (ϕ - 1) / (S_0 ^ ϕ * h_hat ^ ϕ * Real.Gamma μ) := by
      have := ht.1; positivity
    calc
      (1 - ε / 2) * (ϕ * μ ^ (ϕ / α) * t ^ (ϕ - 1) / (S_0 ^ ϕ * h_hat ^ ϕ * Real.Gamma μ) *
          (-y ^ a / a))
        = (ϕ * μ ^ (ϕ / α) * t ^ (ϕ - 1) / (S_0 ^ ϕ * h_hat ^ ϕ * Real.Gamma μ)) *
            ((1 - ε / 2) * (-y ^ a / a)) := by ring
      _ ≤ (ϕ * μ ^ (ϕ / α) * t ^ (ϕ - 1) / (S_0 ^ ϕ * h_hat ^ ϕ * Real.Gamma μ)) *
            Real.upperIncompleteGamma a y :=
          mul_le_mul_of_nonneg_left hug_low hpref
  have h_high_int :
      alphaMuPointingRealCdf α μ ϕ S_0 h_hat x ≤ (1 + ε / 2) * (C₁ * x ^ (α * μ)) := by
    rw [alphaMuPointingRealCdf_of_pos _ _ _ _ _ hx_pos, ← hint_mono x hx_pos, ← integral_const_mul]
    refine setIntegral_mono_on hint_pdf_on (hint_w_on.const_mul _) measurableSet_Ioc fun t ht ↦ ?_
    have hy := h_y_bound t ht
    have hdist_y := hδ_bound hy.1 (by rw [Real.dist_eq, sub_zero, abs_of_pos hy.1]; exact hy.2)
    rw [Real.dist_eq, abs_lt] at hdist_y
    let y : ℝ := μ * t ^ α / (S_0 ^ α * h_hat ^ α)
    have hden_y : 0 < -y ^ a / a :=
      div_pos_of_neg_of_neg (neg_lt_zero.2 (Real.rpow_pos_of_pos hy.1 _)) ha
    have hug_high : Real.upperIncompleteGamma a y ≤ (1 + ε / 2) * (-y ^ a / a) := by
      have h1 : Real.upperIncompleteGamma a y / (-y ^ a / a) < 1 + ε / 2 := by
        linarith [hdist_y.2]
      exact ((div_lt_iff₀ hden_y).1 h1).le
    rw [alphaMuPointingPdf_of_pos _ _ _ _ _ ht.1, ← h_pointwise t ht.1]
    have hpref : 0 ≤ ϕ * μ ^ (ϕ / α) * t ^ (ϕ - 1) / (S_0 ^ ϕ * h_hat ^ ϕ * Real.Gamma μ) := by
      have := ht.1; positivity
    calc
      (ϕ * μ ^ (ϕ / α) * t ^ (ϕ - 1) / (S_0 ^ ϕ * h_hat ^ ϕ * Real.Gamma μ)) *
          Real.upperIncompleteGamma a y
        ≤ (ϕ * μ ^ (ϕ / α) * t ^ (ϕ - 1) / (S_0 ^ ϕ * h_hat ^ ϕ * Real.Gamma μ)) *
            ((1 + ε / 2) * (-y ^ a / a)) :=
          mul_le_mul_of_nonneg_left hug_high hpref
      _ = (1 + ε / 2) * (ϕ * μ ^ (ϕ / α) * t ^ (ϕ - 1) / (S_0 ^ ϕ * h_hat ^ ϕ * Real.Gamma μ) *
            (-y ^ a / a)) := by ring
  have hden_x : 0 < C₁ * x ^ (α * μ) := by positivity
  rw [Real.dist_eq, abs_lt]
  refine ⟨?_, ?_⟩
  · have h1 : 1 - ε / 2 ≤ alphaMuPointingRealCdf α μ ϕ S_0 h_hat x / (C₁ * x ^ (α * μ)) :=
      (le_div_iff₀ hden_x).2 h_low_int
    linarith
  · have h2 : alphaMuPointingRealCdf α μ ϕ S_0 h_hat x / (C₁ * x ^ (α * μ)) ≤ 1 + ε / 2 :=
      (div_le_iff₀ hden_x).2 h_high_int
    linarith

/-! ### 3. High-SNR Asymptotic Outage Probability and Diversity Order -/

private lemma tendsto_outageThreshold_atTop {h_l R : ℝ} (hhl : h_l ≠ 0) (hR : 0 < R) :
    Tendsto (fun ρ : ℝ ↦ Real.sqrt ((2 ^ R - 1) / ρ) / |h_l|) atTop (𝓝[>] 0) := by
  have h2R : 1 < (2 : ℝ) ^ R := Real.one_lt_rpow one_lt_two hR
  have hnum : 0 < (2 : ℝ) ^ R - 1 := sub_pos.2 h2R
  have hhl_pos : 0 < |h_l| := abs_pos.2 hhl
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have hdiv : Tendsto (fun ρ : ℝ ↦ (2 ^ R - 1) / ρ) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hsqrt : Tendsto (fun ρ : ℝ ↦ Real.sqrt ((2 ^ R - 1) / ρ)) atTop (𝓝 0) :=
      (Real.continuous_sqrt.continuousAt.tendsto.comp hdiv :
        Tendsto (fun ρ : ℝ ↦ Real.sqrt ((2 ^ R - 1) / ρ)) atTop (𝓝 (Real.sqrt 0))).trans
        (by simp)
    simpa using hsqrt.div_const |h_l|
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
    exact div_pos (Real.sqrt_pos.2 (div_pos hnum hρ)) hhl_pos

private lemma rpow_outageThreshold_eq {h_l R ρ p : ℝ} (hR : 0 < R) (hρ : 0 < ρ) :
    (Real.sqrt ((2 ^ R - 1) / ρ) / |h_l|) ^ p =
      (2 ^ R - 1) ^ (p / 2) / (|h_l| ^ p * ρ ^ (p / 2)) := by
  have h2R : 0 ≤ (2 : ℝ) ^ R - 1 := sub_nonneg.2 (Real.one_le_rpow one_le_two hR.le)
  have hquot : 0 ≤ (2 ^ R - 1) / ρ := div_nonneg h2R hρ.le
  rw [Real.div_rpow (Real.sqrt_nonneg _) (abs_nonneg _), Real.sqrt_eq_rpow,
    ← Real.rpow_mul hquot, Real.div_rpow h2R hρ.le, div_div, mul_comm (ρ ^ _)]
  ring_nf

/-- **High-SNR asymptotic outage probability of Type-I HARQ-aided THz communications
(`\eqref{eqn:asy I}`)**: as `ρ → ∞`, the ratio `P_{out}^{Type-I}(ρ) / P_{out,∞}^{Type-I}(ρ)`
converges to `1` in both the pointing-error-dominated regime (`α * μ - ϕ > 0`) and the
fading-dominated regime (`α * μ - ϕ < 0`). -/
theorem tendsto_typeIOutageProb_div_asymptotic
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : ℕ} (hM : 1 ≤ M) {h_pf : Fin M → Ω → ℝ} {α μ ϕ S_0 h_hat h_l R : ℝ}
    (hα : 0 < α) (hμ : 0 < μ) (hϕ : 0 < ϕ) (hS : 0 < S_0) (hh : 0 < h_hat)
    (hhl : h_l ≠ 0) (hR : 0 < R) (hne : α * μ - ϕ ≠ 0)
    (hfam : IsFastFadingHarqFamily P h_pf α μ ϕ S_0 h_hat) :
    Tendsto (fun ρ : ℝ ↦
        outageProb P (fun ω ↦ typeIMutualInfo ρ h_l (fun k ↦ h_pf k ω)) R /
          typeIAsymptoticOutage α μ ϕ S_0 h_hat h_l R M ρ)
      atTop (𝓝 1) := by
  have h_u_lim := tendsto_outageThreshold_atTop hhl hR
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have h_cdf_lim := (tendsto_alphaMuPointingRealCdf_div_nhdsGT_zero_of_neg
      hα hμ hϕ hS hh hneg).comp h_u_lim
    have h_pow_lim : Tendsto (fun ρ : ℝ ↦
        (alphaMuPointingRealCdf α μ ϕ S_0 h_hat (Real.sqrt ((2 ^ R - 1) / ρ) / |h_l|) /
          ((ϕ * μ ^ (μ - 1) /
            (Real.Gamma μ * (ϕ - α * μ) * S_0 ^ (α * μ) * h_hat ^ (α * μ))) *
              (Real.sqrt ((2 ^ R - 1) / ρ) / |h_l|) ^ (α * μ))) ^ M)
        atTop (𝓝 1) := by
      simpa using h_cdf_lim.pow M
    refine h_pow_lim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
    rw [typeIOutageProb_eq_pow_realCdf hM hα hμ hϕ hS hh hρ hhl R hfam,
      typeIAsymptoticOutage_of_neg hneg, ← div_pow]
    congr 1
    rw [rpow_outageThreshold_eq hR hρ]
    have hG_ne : Real.Gamma μ ≠ 0 := (Real.Gamma_pos_of_pos hμ).ne'
    have hϕαμ_ne : ϕ - α * μ ≠ 0 := (sub_pos.2 (sub_neg.1 hneg)).ne'
    have hS_ne : S_0 ^ (α * μ) ≠ 0 := (Real.rpow_pos_of_pos hS _).ne'
    have hh_ne : h_hat ^ (α * μ) ≠ 0 := (Real.rpow_pos_of_pos hh _).ne'
    have hhl_ne : |h_l| ^ (α * μ) ≠ 0 := (Real.rpow_pos_of_pos (abs_pos.2 hhl) _).ne'
    have hρ_ne : ρ ^ (α * μ / 2) ≠ 0 := (Real.rpow_pos_of_pos hρ _).ne'
    congr 1
    field_simp [hG_ne, hϕαμ_ne, hS_ne, hh_ne, hhl_ne, hρ_ne]
  · have h_cdf_lim := (tendsto_alphaMuPointingRealCdf_div_nhdsGT_zero_of_pos
      hα hμ hϕ hS hh hpos).comp h_u_lim
    have h_pow_lim : Tendsto (fun ρ : ℝ ↦
        (alphaMuPointingRealCdf α μ ϕ S_0 h_hat (Real.sqrt ((2 ^ R - 1) / ρ) / |h_l|) /
          ((Real.Gamma ((α * μ - ϕ) / α) * μ ^ (ϕ / α) /
            (S_0 ^ ϕ * h_hat ^ ϕ * Real.Gamma μ)) *
              (Real.sqrt ((2 ^ R - 1) / ρ) / |h_l|) ^ ϕ)) ^ M)
        atTop (𝓝 1) := by
      simpa using h_cdf_lim.pow M
    refine h_pow_lim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
    rw [typeIOutageProb_eq_pow_realCdf hM hα hμ hϕ hS hh hρ hhl R hfam,
      typeIAsymptoticOutage_of_pos hpos, ← div_pow]
    congr 1
    rw [rpow_outageThreshold_eq hR hρ]
    have hG_ne : Real.Gamma μ ≠ 0 := (Real.Gamma_pos_of_pos hμ).ne'
    have hS_ne : S_0 ^ ϕ ≠ 0 := (Real.rpow_pos_of_pos hS _).ne'
    have hh_ne : h_hat ^ ϕ ≠ 0 := (Real.rpow_pos_of_pos hh _).ne'
    have hhl_ne : |h_l| ^ ϕ ≠ 0 := (Real.rpow_pos_of_pos (abs_pos.2 hhl) _).ne'
    have hρ_ne : ρ ^ (ϕ / 2) ≠ 0 := (Real.rpow_pos_of_pos hρ _).ne'
    congr 1
    field_simp [hG_ne, hS_ne, hh_ne, hhl_ne, hρ_ne]

private lemma hasDiversityOrder_of_tendsto_div_rpow {P_out : ℝ → ℝ} {C d : ℝ} (hC : 0 < C)
    (htend : Tendsto (fun ρ : ℝ ↦ P_out ρ / (C * ρ ^ (-d))) atTop (𝓝 1)) :
    HasDiversityOrder P_out d := by
  rw [hasDiversityOrder_iff]
  have hlog_q : Tendsto (fun ρ : ℝ ↦ Real.log (P_out ρ / (C * ρ ^ (-d)))) atTop (𝓝 0) := by
    have h1 := (Real.continuousAt_log one_ne_zero).tendsto.comp htend
    rwa [Real.log_one] at h1
  have h_sub : Tendsto (fun ρ : ℝ ↦
      d - (Real.log (P_out ρ / (C * ρ ^ (-d))) + Real.log C) / Real.log ρ)
      atTop (𝓝 d) := by
    have hnum : Tendsto (fun ρ : ℝ ↦ Real.log (P_out ρ / (C * ρ ^ (-d))) + Real.log C)
        atTop (𝓝 (0 + Real.log C)) :=
      hlog_q.add tendsto_const_nhds
    have hdiv : Tendsto (fun ρ : ℝ ↦
        (Real.log (P_out ρ / (C * ρ ^ (-d))) + Real.log C) / Real.log ρ)
        atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.2 (by
        have h := hnum.div_atTop Real.tendsto_log_atTop
        simpa using h.norm)
    simpa using tendsto_const_nhds.sub hdiv
  refine h_sub.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    htend.eventually (Ioi_mem_nhds zero_lt_one)] with ρ hρ1 hq_pos
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ1
  have hden : 0 < C * ρ ^ (-d) := mul_pos hC (Real.rpow_pos_of_pos hρ0 _)
  have hP_pos : 0 < P_out ρ := (div_pos_iff_of_pos_right hden).1 hq_pos
  have hP_eq : P_out ρ = (P_out ρ / (C * ρ ^ (-d))) * (C * ρ ^ (-d)) :=
    (div_mul_cancel₀ _ hden.ne').symm
  have hlogP : Real.log (P_out ρ) =
      Real.log (P_out ρ / (C * ρ ^ (-d))) + Real.log C + (-d) * Real.log ρ := by
    conv_lhs => rw [hP_eq]
    rw [Real.log_mul hq_pos.ne' hden.ne', Real.log_mul hC.ne' (Real.rpow_pos_of_pos hρ0 _).ne',
      Real.log_rpow hρ0]
    ring
  have hlogρ_ne : Real.log ρ ≠ 0 := (Real.log_pos hρ1).ne'
  rw [hlogP]
  field_simp [hlogρ_ne]
  ring

/-- **Diversity order of Type-I HARQ-aided THz communications
(`\eqref{eqn:div}`, `\eqref{eqn:d_I}`)**: Type-I HARQ achieves full time diversity
`d^{Type-I} = min(ϕ, α * μ) * M / 2`. -/
theorem hasDiversityOrder_typeIOutageProb
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : ℕ} (hM : 1 ≤ M) {h_pf : Fin M → Ω → ℝ} {α μ ϕ S_0 h_hat h_l R : ℝ}
    (hα : 0 < α) (hμ : 0 < μ) (hϕ : 0 < ϕ) (hS : 0 < S_0) (hh : 0 < h_hat)
    (hhl : h_l ≠ 0) (hR : 0 < R) (hne : α * μ - ϕ ≠ 0)
    (hfam : IsFastFadingHarqFamily P h_pf α μ ϕ S_0 h_hat) :
    HasDiversityOrder
      (fun ρ : ℝ ↦ outageProb P (fun ω ↦ typeIMutualInfo ρ h_l (fun k ↦ h_pf k ω)) R)
      (typeIDiversityOrder α μ ϕ M) := by
  have hasy := tendsto_typeIOutageProb_div_asymptotic hM hα hμ hϕ hS hh hhl hR hne hfam
  have h2R : 0 < (2 : ℝ) ^ R - 1 := sub_pos.2 (Real.one_lt_rpow one_lt_two hR)
  have hGμ : 0 < Real.Gamma μ := Real.Gamma_pos_of_pos hμ
  have hhl_pos : 0 < |h_l| := abs_pos.2 hhl
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · rw [typeIDiversityOrder_of_neg hneg]
    let C : ℝ := ((ϕ * μ ^ (μ - 1) * (2 ^ R - 1) ^ (α * μ / 2)) /
      (Real.Gamma μ * (ϕ - α * μ) * h_hat ^ (α * μ) * S_0 ^ (α * μ) * |h_l| ^ (α * μ))) ^ M
    have hϕαμ : 0 < ϕ - α * μ := sub_pos.2 (sub_neg.1 hneg)
    have hC : 0 < C := by dsimp [C]; positivity
    refine hasDiversityOrder_of_tendsto_div_rpow hC (hasy.congr' ?_)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
    rw [typeIAsymptoticOutage_of_neg hneg]
    congr 1
    dsimp [C]
    rw [← div_div, div_pow, div_eq_mul_inv,
      ← Real.rpow_natCast (ρ ^ (α * μ / 2)), ← Real.rpow_mul hρ.le, ← Real.rpow_neg hρ.le]
    congr 2
    ring
  · rw [typeIDiversityOrder_of_pos hpos]
    let C : ℝ := ((Real.Gamma ((α * μ - ϕ) / α) * μ ^ (ϕ / α) * (2 ^ R - 1) ^ (ϕ / 2)) /
      (Real.Gamma μ * h_hat ^ ϕ * S_0 ^ ϕ * |h_l| ^ ϕ)) ^ M
    have hGa : 0 < Real.Gamma ((α * μ - ϕ) / α) := Real.Gamma_pos_of_pos (div_pos hpos hα)
    have hC : 0 < C := by dsimp [C]; positivity
    refine hasDiversityOrder_of_tendsto_div_rpow hC (hasy.congr' ?_)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
    rw [typeIAsymptoticOutage_of_pos hpos]
    congr 1
    dsimp [C]
    rw [← div_div, div_pow, div_eq_mul_inv,
      ← Real.rpow_natCast (ρ ^ (ϕ / 2)), ← Real.rpow_mul hρ.le, ← Real.rpow_neg hρ.le]
    congr 2
    ring

/-- **Closed-form evaluation of `diversityOrder` for Type-I HARQ (`\eqref{eqn:d_I}`)**:
`diversityOrder P_{out}^{Type-I} = typeIDiversityOrder α μ ϕ M`. -/
theorem diversityOrder_typeIOutageProb
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : ℕ} (hM : 1 ≤ M) {h_pf : Fin M → Ω → ℝ} {α μ ϕ S_0 h_hat h_l R : ℝ}
    (hα : 0 < α) (hμ : 0 < μ) (hϕ : 0 < ϕ) (hS : 0 < S_0) (hh : 0 < h_hat)
    (hhl : h_l ≠ 0) (hR : 0 < R) (hne : α * μ - ϕ ≠ 0)
    (hfam : IsFastFadingHarqFamily P h_pf α μ ϕ S_0 h_hat) :
    diversityOrder
      (fun ρ : ℝ ↦ outageProb P (fun ω ↦ typeIMutualInfo ρ h_l (fun k ↦ h_pf k ω)) R) =
      typeIDiversityOrder α μ ϕ M :=
  (hasDiversityOrder_typeIOutageProb hM hα hμ hϕ hS hh hhl hR hne hfam).diversityOrder_eq

end Papers.arxiv_2209_13638

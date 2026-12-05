module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Cao, Huan Zhang, Zheng Shi, Hong Wang,
   Yaru Fu, Guanghua Yang, Shaodan Ma, "Outage Performance Analysis of HARQ-Aided Multi-RIS
   Systems", arXiv:2209.11501 (v1), https://arxiv.org/abs/2209.11501. Original paper copyright
   (c) 2022 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2209_11501.GaussianChannel
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ConfluentLimit
public import TauCeti.Probability.Distributions.NoncentralChiSquared.PDF

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Exact Outage Probability Analysis of HARQ-Aided Multi-RIS Systems

This module formalizes the exact outage probability analysis in Section III, Appendix A, and the
exact SNR-monotonicity and HARQ-CC versus Type-I HARQ comparisons in Sections V–VI of Qi Cao, Huan
Zhang, Zheng Shi, Hong Wang, Yaru Fu, Guanghua Yang, and Shaodan Ma, *Outage Performance Analysis
of HARQ-Aided Multi-RIS Systems* (`arXiv:2209.11501v1`).

## Main declarations

* `Papers.arxiv_2209_11501.MultiRISNetwork.HasEquivChannelLaw.measureReal_norm_sq_le`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.HasEquivChannelLaw.measureReal_norm_sq_lt`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.HasEquivChannelLaw.measureReal_norm_sq_mem_Ico`,
  `Papers.arxiv_2209_11501.measureReal_forall_mem_of_iIndepFun`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.measureReal_forall_norm_sq_lt`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.measureReal_mutualInfoTypeI_lt`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.measureReal_mutualInfoTypeI_lt_of_fading` and
  canonical product Type-I HARQ outage identity
  `measureReal_canonicalMultiRoundChannel_mutualInfoTypeI_lt`:
  Single-round channel-gain CDF law and exact Type-I HARQ outage probability identities.
* `Papers.arxiv_2209_11501.MultiRISNetwork.normalizedTotalGainPDF`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.hasPDF_sum_norm_sq_div_psiGNLoS`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.pdf_sum_norm_sq_div_psiGNLoS_ae_eq`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.normalizedTotalGainPDF_eq_pochhammer_tsum`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.normalizedTotalGainPDF_eq_hypergeometric0F1`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.normalizedTotalGainCDF`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.normalizedTotalGainCDF_eq_intervalIntegral_pdf`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.normalizedTotalGainCDF_eq_intervalIntegral_pochhammer`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.intervalIntegral_pochhammer_eq_tsum`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.normalizedTotalGainCDF_eq_tsum`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.totalGainCDF_eq_normalizedTotalGainCDF`:
  Density and CDF derivations via `Complex.hypergeometric0F1` and term-by-term dominated
  convergence integration.
* `Papers.arxiv_2209_11501.MultiRISNetwork.measureReal_sum_norm_sq_le`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.measureReal_sum_norm_sq_lt`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.measureReal_sum_mul_norm_sq_le`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.measureReal_sum_mul_norm_sq_lt`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.measureReal_mutualInfoCC_lt`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.measureReal_mutualInfoCC_lt_of_fading`, and
  `measureReal_canonicalMultiRoundChannel_mutualInfoCC_lt`:
  Exact accumulated channel-gain CDF laws and HARQ-CC outage probability identities.
* `Papers.arxiv_2209_11501.MultiRISNetwork.outageProbCC_le_outageProbTypeI`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.outageProbCC_lt_outageProbTypeI_of_two_le`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.strictAntiOn_outageProbTypeI_snr`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.strictAntiOn_outageProbCC_snr`:
  Non-strict and strict superiority of HARQ-CC over Type-I HARQ and strict decrease of both
  outage probabilities with SNR.

## Source correspondence

* `HARQ_RIS.tex`, Section III, lines 154–266:
  * Theorem 1 (`\label{Theorem_I}`, Eq. (8) `\label{eqn:PDF_h_l}`, line 168):
    `MultiRISNetwork.HasEquivChannelLaw.measureReal_norm_sq_le`,
    `MultiRISNetwork.HasEquivChannelLaw.measureReal_norm_sq_lt`.
  * Eq. (7) / Eq. (11) (`\label{eqn:Pout_I}`, lines 157 and 190):
    `MultiRISNetwork.measureReal_mutualInfoTypeI_lt`,
    `MultiRISNetwork.measureReal_mutualInfoTypeI_lt_of_fading`,
    `MultiRISNetwork.measureReal_canonicalMultiRoundChannel_mutualInfoTypeI_lt`.
  * Theorem 2 (`\label{Theorem_II}`, Eq. (12) `\label{eqn:CDF_CC}`, lines 249–255):
    `MultiRISNetwork.measureReal_sum_norm_sq_le`,
    `MultiRISNetwork.measureReal_sum_norm_sq_lt`,
    `MultiRISNetwork.measureReal_sum_mul_norm_sq_le`,
    `MultiRISNetwork.measureReal_sum_mul_norm_sq_lt`.
  * Eq. (13) (`\label{Pout_CC}`, line 263):
    `MultiRISNetwork.measureReal_mutualInfoCC_lt`,
    `MultiRISNetwork.measureReal_mutualInfoCC_lt_of_fading`,
    `MultiRISNetwork.measureReal_canonicalMultiRoundChannel_mutualInfoCC_lt`.
* `HARQ_RIS.tex`, Section V (lines 384–385) and Section VI
  (line 431): `MultiRISNetwork.outageProbCC_le_outageProbTypeI`,
  `MultiRISNetwork.outageProbCC_lt_outageProbTypeI_of_two_le`,
  `MultiRISNetwork.strictAntiOn_outageProbTypeI_snr`,
  `MultiRISNetwork.strictAntiOn_outageProbCC_snr`.
* `HARQ_RIS.tex`, Appendix A (`\label{app:proof_Theorem_II}`,
  lines 438–450):
  * Eq. (20) (`\label{eqn:func_RV}`, line 441):
    `MultiRISNetwork.hasPDF_sum_norm_sq_div_psiGNLoS`,
    `MultiRISNetwork.pdf_sum_norm_sq_div_psiGNLoS_ae_eq`,
    `MultiRISNetwork.normalizedTotalGainPDF_eq_pochhammer_tsum`,
    `MultiRISNetwork.normalizedTotalGainPDF_eq_hypergeometric0F1`.
  * Eq. (21) (`\label{eqn:CDF_Z}`, lines 446–449):
    `MultiRISNetwork.normalizedTotalGainCDF_eq_intervalIntegral_pdf`,
    `MultiRISNetwork.normalizedTotalGainCDF_eq_intervalIntegral_pochhammer`,
    `MultiRISNetwork.intervalIntegral_pochhammer_eq_tsum`,
    `MultiRISNetwork.normalizedTotalGainCDF_eq_tsum`,
    `MultiRISNetwork.totalGainCDF_eq_normalizedTotalGainCDF`.

## Formalization Notes

* Section III-B, lines 249–255 defines
  $G = \sum_{l=1}^L \rho |h_l|^2$ while evaluating the unscaled sum $\sum_{l=1}^L |h_l|^2$ in
  `totalGainCDF`; `MultiRISNetwork.measureReal_sum_mul_norm_sq_le` and
  `MultiRISNetwork.measureReal_sum_mul_norm_sq_lt` prove the exact SNR-rescaled identity
  $\Pr(\sum_{l=1}^L \rho |h_l|^2 \le y) = F_G(y / \rho)$, and `Papers/arxiv_2209_11501/Errata.lean`
  refutes the unrescaled equality at general $\rho \ne 1$.
-/

public section

noncomputable section

open Complex Finset MeasureTheory ProbabilityTheory Real Set
open scoped Interval NNReal ENNReal

namespace Papers.arxiv_2209_11501

/-! ### Theorem 1 and Type-I HARQ Outage Probability -/

/-- For a finite family of mutually independent random variables `Y : ι → Ω → β`, the real
probability that `Y i ω ∈ s` holds for all `i : ι` equals the product of the marginal probabilities
`∏ i : ι, P.real {ω | Y i ω ∈ s}`. -/
theorem measureReal_forall_mem_of_iIndepFun {ι : Type*} [Fintype ι] {Ω β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace β] {P : Measure Ω} {Y : ι → Ω → β}
    (hindep : iIndepFun Y P) {s : Set β} (hs : MeasurableSet s) :
    P.real {ω | ∀ i : ι, Y i ω ∈ s} = ∏ i : ι, P.real {ω | Y i ω ∈ s} := by
  have hset : {ω | ∀ i : ι, Y i ω ∈ s} = ⋂ i ∈ (Finset.univ : Finset ι), Y i ⁻¹' s := by
    ext ω
    simp
  rw [hset, measureReal_def,
    hindep.measure_inter_preimage_eq_mul Finset.univ (fun _ _ ↦ hs),
    ENNReal.toReal_prod]
  rfl

namespace MultiRISNetwork

variable {K : ℕ}

/-- Non-strict threshold law for single-round channel gain: if `h` satisfies
`net.HasEquivChannelLaw θ h P`, then $\Pr(|h_l|^2 \le x) = F_{|h_l|^2}(x)$. -/
theorem HasEquivChannelLaw.measureReal_norm_sq_le {net : MultiRISNetwork K} {θ : net.PhaseShift}
    {Ω : Type*} [MeasurableSpace Ω] {h : Ω → ℂ} {P : Measure Ω}
    (hh : net.HasEquivChannelLaw θ h P) (x : ℝ) :
    P.real {ω | ‖h ω‖ ^ 2 ≤ x} = net.channelGainCDF θ x := by
  let l₀ : ℝ≥0 := Real.toNNReal (2 * net.psiGLoS θ / net.psiGNLoS)
  let μ := TauCeti.Probability.noncentralChiSquaredMeasure 2 l₀
  let _ : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_noncentralChiSquaredMeasure zero_le_two l₀
  have hv_pos : 0 < net.psiGNLoS / 2 := half_pos net.psiGNLoS_pos
  have hZ : HasLaw (fun ω ↦ ‖h ω‖ ^ 2 / (net.psiGNLoS / 2)) μ P :=
    hh.hasLaw_norm_sq_div_psiGNLoS
  have hset :
      {ω | ‖h ω‖ ^ 2 ≤ x} =
        {ω | ‖h ω‖ ^ 2 / (net.psiGNLoS / 2) ≤ x / (net.psiGNLoS / 2)} := by
    ext ω
    simp [div_le_div_iff_of_pos_right hv_pos]
  rw [hset, hZ.measureReal_eq (p := fun t : ℝ ↦ t ≤ x / (net.psiGNLoS / 2)) measurableSet_Iic,
    Set.Iic_def, ← cdf_eq_real, ← net.channelGainCDF_eq_cdf_noncentralChiSquaredMeasure θ x]

/-- Strict threshold law for single-round channel gain: because the noncentral $\chi^2$
distribution with $2$ degrees of freedom is atomless, $\Pr(|h_l|^2 < x) = F_{|h_l|^2}(x)$. -/
theorem HasEquivChannelLaw.measureReal_norm_sq_lt {net : MultiRISNetwork K} {θ : net.PhaseShift}
    {Ω : Type*} [MeasurableSpace Ω] {h : Ω → ℂ} {P : Measure Ω}
    (hh : net.HasEquivChannelLaw θ h P) (x : ℝ) :
    P.real {ω | ‖h ω‖ ^ 2 < x} = net.channelGainCDF θ x := by
  let l₀ : ℝ≥0 := Real.toNNReal (2 * net.psiGLoS θ / net.psiGNLoS)
  let μ := TauCeti.Probability.noncentralChiSquaredMeasure 2 l₀
  let _ : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_noncentralChiSquaredMeasure zero_le_two l₀
  let _ : NullSingletonClass μ :=
    TauCeti.Probability.nullSingletonClass_noncentralChiSquaredMeasure two_pos l₀
  have hv_pos : 0 < net.psiGNLoS / 2 := half_pos net.psiGNLoS_pos
  have hZ : HasLaw (fun ω ↦ ‖h ω‖ ^ 2 / (net.psiGNLoS / 2)) μ P :=
    hh.hasLaw_norm_sq_div_psiGNLoS
  have hset :
      {ω | ‖h ω‖ ^ 2 < x} =
        {ω | ‖h ω‖ ^ 2 / (net.psiGNLoS / 2) < x / (net.psiGNLoS / 2)} := by
    ext ω
    simp [div_lt_div_iff_of_pos_right hv_pos]
  rw [hset, hZ.measureReal_eq (p := fun t : ℝ ↦ t < x / (net.psiGNLoS / 2)) measurableSet_Iio,
    Set.Iio_def, measureReal_congr Iio_ae_eq_Iic, ← cdf_eq_real,
    ← net.channelGainCDF_eq_cdf_noncentralChiSquaredMeasure θ x]

/-- Interval probability $\Pr(a \le |h_l|^2 < b) = F_{|h_l|^2}(b) - F_{|h_l|^2}(a)$ for
$a \le b$ when $h_l$ satisfies `net.HasEquivChannelLaw θ h P`. -/
theorem HasEquivChannelLaw.measureReal_norm_sq_mem_Ico {net : MultiRISNetwork K}
    {θ : net.PhaseShift} {Ω : Type*} [MeasurableSpace Ω] {h : Ω → ℂ} {P : Measure Ω}
    (hh : net.HasEquivChannelLaw θ h P) {a b : ℝ} (hab : a ≤ b) :
    P.real {ω | ‖h ω‖ ^ 2 ∈ Ico a b} =
      net.channelGainCDF θ b - net.channelGainCDF θ a := by
  let l₀ : ℝ≥0 := Real.toNNReal (2 * net.psiGLoS θ / net.psiGNLoS)
  let μ := TauCeti.Probability.noncentralChiSquaredMeasure 2 l₀
  let _ : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_noncentralChiSquaredMeasure zero_le_two l₀
  let _ : NullSingletonClass μ :=
    TauCeti.Probability.nullSingletonClass_noncentralChiSquaredMeasure two_pos l₀
  have hv_pos : 0 < net.psiGNLoS / 2 := half_pos net.psiGNLoS_pos
  have hZ : HasLaw (fun ω ↦ ‖h ω‖ ^ 2 / (net.psiGNLoS / 2)) μ P :=
    hh.hasLaw_norm_sq_div_psiGNLoS
  have hset :
      {ω | ‖h ω‖ ^ 2 ∈ Ico a b} =
        {ω | ‖h ω‖ ^ 2 / (net.psiGNLoS / 2) ∈
          Ico (a / (net.psiGNLoS / 2)) (b / (net.psiGNLoS / 2))} := by
    ext ω
    simp [div_le_div_iff_of_pos_right hv_pos, div_lt_div_iff_of_pos_right hv_pos]
  have hab_div : a / (net.psiGNLoS / 2) ≤ b / (net.psiGNLoS / 2) :=
    div_le_div_of_nonneg_right hab hv_pos.le
  rw [hset, hZ.measureReal_eq
      (p := fun t : ℝ ↦ t ∈ Ico (a / (net.psiGNLoS / 2)) (b / (net.psiGNLoS / 2)))
      measurableSet_Ico,
    show {t : ℝ | t ∈ Ico (a / (net.psiGNLoS / 2)) (b / (net.psiGNLoS / 2))} =
      Ico (a / (net.psiGNLoS / 2)) (b / (net.psiGNLoS / 2)) from rfl,
    measureReal_congr Ico_ae_eq_Ioc, Measure.measureReal_Ioc_eq_cdf_sub _ hab_div,
    ← net.channelGainCDF_eq_cdf_noncentralChiSquaredMeasure θ b,
    ← net.channelGainCDF_eq_cdf_noncentralChiSquaredMeasure θ a]

/-- For $L$ mutually independent HARQ rounds $h : \mathrm{Fin}\ L \to \Omega \to \mathbb{C}$ each
satisfying `net.HasEquivChannelLaw θ (h l) P`, the probability that all $L$ single-round channel
gains fall below $x$ equals $[F_{|h_l|^2}(x)]^L$. -/
theorem measureReal_forall_norm_sq_lt (net : MultiRISNetwork K) (θ : net.PhaseShift)
    {L : ℕ} {Ω : Type*} [MeasurableSpace Ω] {h : Fin L → Ω → ℂ} {P : Measure Ω}
    (hindep : iIndepFun h P) (hlaw : ∀ l : Fin L, net.HasEquivChannelLaw θ (h l) P) (x : ℝ) :
    P.real {ω | ∀ l : Fin L, ‖h l ω‖ ^ 2 < x} = (net.channelGainCDF θ x) ^ L := by
  have hindep_sq : iIndepFun (fun l ω ↦ ‖h l ω‖ ^ 2) P :=
    hindep.comp (fun _ z ↦ ‖z‖ ^ 2) (fun _ ↦ by fun_prop)
  have hprod :=
    measureReal_forall_mem_of_iIndepFun hindep_sq (s := Iio x) measurableSet_Iio
  simp only [Set.mem_Iio] at hprod
  rw [hprod]
  simp_rw [(hlaw _).measureReal_norm_sq_lt x, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- Exact Type-I HARQ outage probability law: for $L \ge 1$ (`[NeZero L]`) mutually independent
HARQ rounds satisfying `net.HasEquivChannelLaw θ` and $\rho > 0$,
$\Pr(\mathcal{I}^{\mathrm{Type\text{-}I}} < R) = P_{\mathrm{out}}^{\mathrm{Type\text{-}I}}$. -/
theorem measureReal_mutualInfoTypeI_lt (net : MultiRISNetwork K) (θ : net.PhaseShift)
    {L : ℕ} [NeZero L] {Ω : Type*} [MeasurableSpace Ω] {h : Fin L → Ω → ℂ} {P : Measure Ω}
    (hindep : iIndepFun h P) (hlaw : ∀ l : Fin L, net.HasEquivChannelLaw θ (h l) P)
    (R : ℝ) {rho : ℝ} (hrho : 0 < rho) :
    P.real {ω | mutualInfoTypeI rho (fun l ↦ h l ω) < R} =
      net.outageProbTypeI θ L R rho := by
  have hset :
      {ω | mutualInfoTypeI rho (fun l ↦ h l ω) < R} =
        {ω | ∀ l : Fin L, ‖h l ω‖ ^ 2 < outageThreshold R rho} := by
    ext ω
    exact mutualInfoTypeI_lt_iff hrho (fun l ↦ h l ω)
  rw [hset, net.measureReal_forall_norm_sq_lt θ hindep hlaw (outageThreshold R rho),
    net.outageProbTypeI_def]

/-- Exact Type-I HARQ outage probability derived directly from a jointly independent $L$-round
NLoS fading family `Z` of $\mathcal{CN}(0, 1)$ random variables. -/
theorem measureReal_mutualInfoTypeI_lt_of_fading (net : MultiRISNetwork K) (θ : net.PhaseShift)
    {L : ℕ} [NeZero L] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Fin L × Option (Σ k : Fin K, Fin (net.N k)) → Ω → ℂ}
    (hindep : iIndepFun Z P) (hZ : ∀ p, HasLaw (Z p) stdComplexGaussianMeasure P)
    (R : ℝ) {rho : ℝ} (hrho : 0 < rho) :
    P.real {ω | mutualInfoTypeI rho
        (fun l ↦ net.equivChannel θ (Z (l, none) ω) (fun k n ↦ Z (l, some ⟨k, n⟩) ω)) < R} =
      net.outageProbTypeI θ L R rho :=
  net.measureReal_mutualInfoTypeI_lt θ
    (net.iIndepFun_equivChannel_of_fading θ hindep fun p ↦ (hZ p).aemeasurable)
    (net.hasEquivChannelLaw_equivChannel_of_fading θ hindep hZ) R hrho

/-- Specialization of `measureReal_mutualInfoTypeI_lt` to the canonical $L$-round multi-RIS
probability space `net.multiRoundFadingMeasure L`. -/
theorem measureReal_canonicalMultiRoundChannel_mutualInfoTypeI_lt (net : MultiRISNetwork K)
    (θ : net.PhaseShift) (L : ℕ) [NeZero L] (R : ℝ) {rho : ℝ} (hrho : 0 < rho) :
    (net.multiRoundFadingMeasure L).real
      {ω | mutualInfoTypeI rho (fun l ↦ net.canonicalMultiRoundChannel θ L l ω) < R} =
      net.outageProbTypeI θ L R rho :=
  net.measureReal_mutualInfoTypeI_lt θ
    (net.iIndepFun_canonicalMultiRoundChannel θ L)
    (net.hasEquivChannelLaw_canonicalMultiRoundChannel θ L) R hrho

/-! ### Normalized Accumulated Gain PDF and CDF via Confluent Hypergeometric `₀F₁` -/

/-- Probability density function $f_Z(z)$ of the normalized accumulated channel gain
$Z = G / (\Psi_{gNLoS} / 2)$ after $L$ HARQ-CC rounds, defined as
`TauCeti.Probability.noncentralChiSquaredPDFReal` with $2L$ degrees of freedom and noncentrality
parameter $2\xi = 2 L \Psi_{gLoS}(\boldsymbol{\theta}) / \Psi_{gNLoS}$. -/
def normalizedTotalGainPDF (net : MultiRISNetwork K) (θ : net.PhaseShift) (L : ℕ) (z : ℝ) : ℝ :=
  TauCeti.Probability.noncentralChiSquaredPDFReal (2 * (L : ℝ))
    (Real.toNNReal (2 * net.xiParam θ L)) z

/-- Defining formula for `normalizedTotalGainPDF`. -/
theorem normalizedTotalGainPDF_def (net : MultiRISNetwork K) (θ : net.PhaseShift) (L : ℕ)
    (z : ℝ) :
    net.normalizedTotalGainPDF θ L z =
      TauCeti.Probability.noncentralChiSquaredPDFReal (2 * (L : ℝ))
        (Real.toNNReal (2 * net.xiParam θ L)) z :=
  (rfl)

/-- For $L \ge 1$, the normalized $L$-round accumulated channel gain
$(\sum_{l=1}^L |h_l|^2) / (\Psi_{gNLoS} / 2)$ possesses a Lebesgue density under `P`. -/
theorem hasPDF_sum_norm_sq_div_psiGNLoS (net : MultiRISNetwork K) (θ : net.PhaseShift)
    {L : ℕ} (hL : 0 < L) {Ω : Type*} [MeasurableSpace Ω] {h : Fin L → Ω → ℂ} {P : Measure Ω}
    (hindep : iIndepFun h P) (hlaw : ∀ l : Fin L, net.HasEquivChannelLaw θ (h l) P) :
    HasPDF (fun ω ↦ (∑ l : Fin L, ‖h l ω‖ ^ 2) / (net.psiGNLoS / 2)) P volume :=
  TauCeti.Probability.hasPDF_of_hasLaw_noncentralChiSquaredMeasure (by positivity : 0 < 2 * (L : ℝ))
    (net.hasLaw_sum_norm_sq_div_psiGNLoS θ hindep hlaw)

/-- For $L \ge 1$, the Lebesgue PDF of the normalized $L$-round accumulated channel gain equals
`ENNReal.ofReal (net.normalizedTotalGainPDF θ L z)` almost everywhere. -/
theorem pdf_sum_norm_sq_div_psiGNLoS_ae_eq (net : MultiRISNetwork K) (θ : net.PhaseShift)
    {L : ℕ} (hL : 0 < L) {Ω : Type*} [MeasurableSpace Ω] {h : Fin L → Ω → ℂ} {P : Measure Ω}
    (hindep : iIndepFun h P) (hlaw : ∀ l : Fin L, net.HasEquivChannelLaw θ (h l) P) :
    pdf (fun ω ↦ (∑ l : Fin L, ‖h l ω‖ ^ 2) / (net.psiGNLoS / 2)) P volume =ᵐ[volume]
      fun z ↦ ENNReal.ofReal (net.normalizedTotalGainPDF θ L z) := by
  have hpdf :=
    TauCeti.Probability.pdf_eq_noncentralChiSquaredPDF_of_hasLaw_noncentralChiSquaredMeasure
      (by positivity : 0 < 2 * (L : ℝ)) (net.hasLaw_sum_norm_sq_div_psiGNLoS θ hindep hlaw)
  refine hpdf.trans (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [TauCeti.Probability.noncentralChiSquaredPDF_eq_ofReal, normalizedTotalGainPDF_def]

/-- Helper identity $\Gamma(b + i) = \Gamma(b) (b)_i$ for $b > 0$ and $i \in \mathbb{N}$. -/
private theorem gamma_add_nat_eq_gamma_mul_ascPochhammer {b : ℝ} (hb : 0 < b) (i : ℕ) :
    Real.Gamma (b + (i : ℝ)) = Real.Gamma b * Polynomial.eval b (ascPochhammer ℝ i) := by
  have hx : ∀ k : ℕ, b ≠ -k := fun k hk ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hdiv := Real.Gamma_add_nat_div_Gamma_eq (n := i) b hx
  have hG : Real.Gamma b ≠ 0 := (Real.Gamma_pos_of_pos hb).ne'
  exact (div_eq_iff hG).mp hdiv |>.trans (mul_comm _ _)

/-- Pochhammer power-series representation of `normalizedTotalGainPDF` for $L \ge 1$ and
$z > 0$. -/
theorem normalizedTotalGainPDF_eq_pochhammer_tsum (net : MultiRISNetwork K) (θ : net.PhaseShift)
    {L : ℕ} (hL : 0 < L) {z : ℝ} (hz : 0 < z) :
    net.normalizedTotalGainPDF θ L z =
      (1 / ((2 : ℝ) ^ L * Real.Gamma (L : ℝ))) * Real.exp (-net.xiParam θ L) *
        (z ^ (L - 1) * Real.exp (-z / 2) *
          ∑' i : ℕ,
            ((1 / 2 : ℝ) * net.xiParam θ L * z) ^ i /
              (Polynomial.eval (L : ℝ) (ascPochhammer ℝ i) * (i.factorial : ℝ))) := by
  have hk : 0 ≤ (2 * (L : ℝ)) := by positivity
  have hL_pos : 0 < (L : ℝ) := Nat.cast_pos.mpr hL
  have hxi : 0 ≤ 2 * net.xiParam θ L := mul_nonneg zero_le_two (net.xiParam_nonneg θ L)
  rw [normalizedTotalGainPDF_def,
    TauCeti.Probability.noncentralChiSquaredPDFReal_of_pos hk hz,
    ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun i ↦ ?_
  rw [poissonMeasure_real_singleton, TauCeti.Probability.chiSquaredPDFReal_of_nonneg hz.le]
  have hrate : ((Real.toNNReal (2 * net.xiParam θ L) / 2 : ℝ≥0) : ℝ) = net.xiParam θ L := by
    rw [NNReal.coe_div, NNReal.coe_ofNat, Real.coe_toNNReal _ hxi]
    ring
  have hdeg : (2 * (L : ℝ) + 2 * (i : ℝ)) / 2 = (L : ℝ) + (i : ℝ) := by ring
  have hL_sub : (L : ℝ) - 1 = ((L - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hL, Nat.cast_one]
  have hdeg_sub : (2 * (L : ℝ) + 2 * (i : ℝ)) / 2 - 1 = ((L - 1 : ℕ) : ℝ) + (i : ℝ) := by
    rw [hdeg, ← hL_sub]
    ring
  have hpow_half :
      ((1 / 2 : ℝ) * net.xiParam θ L * z) ^ i = (net.xiParam θ L) ^ i * z ^ i / (2 : ℝ) ^ i := by
    rw [mul_assoc, one_div_mul_eq_div, div_pow, mul_pow]
  rw [hrate, hdeg_sub, hdeg, Real.rpow_add hz, Real.rpow_natCast, Real.rpow_natCast,
    Real.rpow_add two_pos, Real.rpow_natCast, Real.rpow_natCast,
    gamma_add_nat_eq_gamma_mul_ascPochhammer hL_pos i, hpow_half]
  have h2i : (2 : ℝ) ^ i ≠ 0 := pow_ne_zero i two_ne_zero
  have h2L : (2 : ℝ) ^ L ≠ 0 := pow_ne_zero L two_ne_zero
  have hGL : Real.Gamma (L : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hL_pos).ne'
  have hPoch : Polynomial.eval (L : ℝ) (ascPochhammer ℝ i) ≠ 0 :=
    (ascPochhammer_pos i (L : ℝ) hL_pos).ne'
  have hfac : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
  field_simp

/-- Closed-form PDF of $Z = G / (\Psi_{gNLoS} / 2)$ in terms of `Complex.hypergeometric0F1`:
$$f_Z(z) = e^{-\xi} \, \mathrm{Re}({}_0F_1(; L; \tfrac{1}{2}\xi z))
\frac{1}{2^L \Gamma(L)} e^{-z/2} z^{L - 1}$$
for $L \ge 1$ and $z > 0$. -/
theorem normalizedTotalGainPDF_eq_hypergeometric0F1 (net : MultiRISNetwork K)
    (θ : net.PhaseShift) {L : ℕ} (hL : 0 < L) {z : ℝ} (hz : 0 < z) :
    net.normalizedTotalGainPDF θ L z =
      Real.exp (-net.xiParam θ L) *
        (Complex.hypergeometric0F1 (L : ℂ) (((1 / 2 : ℝ) * net.xiParam θ L * z : ℝ) : ℂ)).re *
        (1 / ((2 : ℝ) ^ L * Real.Gamma (L : ℝ))) * Real.exp (-z / 2) * z ^ (L - 1) := by
  have hb : ∀ n : ℕ, (L : ℝ) + n ≠ 0 := fun n ↦ by positivity
  have hsum := Complex.hasSum_hypergeometric0F1_ofReal hb ((1 / 2 : ℝ) * net.xiParam θ L * z)
  rw [Complex.ofReal_natCast L] at hsum
  rw [net.normalizedTotalGainPDF_eq_pochhammer_tsum θ hL hz, hsum.tsum_eq]
  ring

/-- Cumulative distribution function $F_Z(z)$ of the normalized accumulated channel gain
$Z = G / (\Psi_{gNLoS} / 2)$ after $L$ HARQ-CC rounds. -/
def normalizedTotalGainCDF (net : MultiRISNetwork K) (θ : net.PhaseShift) (L : ℕ) (z : ℝ) : ℝ :=
  cdf (TauCeti.Probability.noncentralChiSquaredMeasure (2 * (L : ℝ))
    (Real.toNNReal (2 * net.xiParam θ L))) z

/-- Defining formula for `normalizedTotalGainCDF`. -/
theorem normalizedTotalGainCDF_def (net : MultiRISNetwork K) (θ : net.PhaseShift) (L : ℕ)
    (z : ℝ) :
    net.normalizedTotalGainCDF θ L z =
      cdf (TauCeti.Probability.noncentralChiSquaredMeasure (2 * (L : ℝ))
        (Real.toNNReal (2 * net.xiParam θ L))) z :=
  (rfl)

/-- For $L \ge 1$ and $z \ge 0$, the CDF $F_Z(z)$ equals the definite integral
$\int_0^z f_Z(x) \, dx$ of `normalizedTotalGainPDF`. -/
theorem normalizedTotalGainCDF_eq_intervalIntegral_pdf (net : MultiRISNetwork K)
    (θ : net.PhaseShift) {L : ℕ} (hL : 0 < L) {z : ℝ} (hz : 0 ≤ z) :
    net.normalizedTotalGainCDF θ L z =
      ∫ x in (0 : ℝ)..z, net.normalizedTotalGainPDF θ L x := by
  let k : ℝ := 2 * (L : ℝ)
  let l : ℝ≥0 := Real.toNNReal (2 * net.xiParam θ L)
  have hk : 0 < k := by positivity
  let _ : IsProbabilityMeasure (TauCeti.Probability.noncentralChiSquaredMeasure k l) :=
    TauCeti.Probability.isProbabilityMeasure_noncentralChiSquaredMeasure hk.le l
  have hae :
      (Iic z : Set ℝ) =ᵐ[TauCeti.Probability.noncentralChiSquaredMeasure k l] Ioc 0 z := by
    filter_upwards [TauCeti.Probability.ae_pos_noncentralChiSquaredMeasure hk l] with x hx
    simp only [Set.mem_Iic, Set.mem_Ioc]
    exact ⟨fun hxz ↦ ⟨hx, hxz⟩, fun h ↦ h.2⟩
  have hmeas :
      AEStronglyMeasurable (TauCeti.Probability.noncentralChiSquaredPDFReal k l)
        (volume.restrict (Ioc 0 z)) :=
    (TauCeti.Probability.measurable_noncentralChiSquaredPDFReal k l).aestronglyMeasurable.restrict
  rw [normalizedTotalGainCDF_def, cdf_eq_real, measureReal_congr hae, measureReal_def,
    TauCeti.Probability.noncentralChiSquaredMeasure_eq_withDensity hk l,
    withDensity_apply _ measurableSet_Ioc,
    funext (TauCeti.Probability.noncentralChiSquaredPDF_eq_ofReal k l)]
  rw [← integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun x ↦ TauCeti.Probability.noncentralChiSquaredPDFReal_nonneg k l x) hmeas,
    ← intervalIntegral.integral_of_le hz]
  rfl

/-- Integral representation of $F_Z(z)$ in expanded Pochhammer series form for $L \ge 1$ and
$z \ge 0$. -/
theorem normalizedTotalGainCDF_eq_intervalIntegral_pochhammer
    (net : MultiRISNetwork K) (θ : net.PhaseShift) {L : ℕ} (hL : 0 < L) {z : ℝ} (hz : 0 ≤ z) :
    net.normalizedTotalGainCDF θ L z =
      (1 / ((2 : ℝ) ^ L * Real.Gamma (L : ℝ))) * Real.exp (-net.xiParam θ L) *
        ∫ x in (0 : ℝ)..z,
          x ^ (L - 1) * Real.exp (-x / 2) *
            ∑' i : ℕ,
              ((1 / 2 : ℝ) * net.xiParam θ L * x) ^ i /
                (Polynomial.eval (L : ℝ) (ascPochhammer ℝ i) * (i.factorial : ℝ)) := by
  rw [net.normalizedTotalGainCDF_eq_intervalIntegral_pdf θ hL hz,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx ↦ ?_)
  rw [Set.uIoc_of_le hz] at hx
  exact net.normalizedTotalGainPDF_eq_pochhammer_tsum θ hL hx.1

/-- Term-by-term dominated convergence integration of the Pochhammer series integral for $F_Z(z)$
into the Poisson-weighted regularized incomplete gamma series for $L \ge 1$ and $z \ge 0$. -/
theorem intervalIntegral_pochhammer_eq_tsum (net : MultiRISNetwork K) (θ : net.PhaseShift)
    {L : ℕ} (hL : 0 < L) {z : ℝ} (hz : 0 ≤ z) :
    (1 / ((2 : ℝ) ^ L * Real.Gamma (L : ℝ))) * Real.exp (-net.xiParam θ L) *
        ∫ x in (0 : ℝ)..z,
          x ^ (L - 1) * Real.exp (-x / 2) *
            ∑' i : ℕ,
              ((1 / 2 : ℝ) * net.xiParam θ L * x) ^ i /
                (Polynomial.eval (L : ℝ) (ascPochhammer ℝ i) * (i.factorial : ℝ)) =
      Real.exp (-net.xiParam θ L) *
        ∑' i : ℕ,
          ((net.xiParam θ L) ^ i / (i.factorial : ℝ)) *
            (TauCeti.lowerIncompleteGamma ((L : ℝ) + (i : ℝ)) (z / 2) /
              Real.Gamma ((L : ℝ) + (i : ℝ))) := by
  rcases hz.eq_or_lt with rfl | hz_pos
  · simp [TauCeti.lowerIncompleteGamma_eq_zero_of_nonpos_right]
  · set ξ := net.xiParam θ L
    have hξ : 0 ≤ ξ := net.xiParam_nonneg θ L
    have hL_pos : 0 < (L : ℝ) := Nat.cast_pos.mpr hL
    have hb : ∀ n : ℕ, (L : ℝ) + n ≠ 0 := fun n ↦ by positivity
    have hpoch_ge_one : ∀ i : ℕ, 1 ≤ Polynomial.eval (L : ℝ) (ascPochhammer ℝ i) := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        rw [ascPochhammer_succ_eval]
        have h1 : (1 : ℝ) ≤ (L : ℝ) + (i : ℝ) := by
          have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
          linarith [Nat.cast_nonneg (α := ℝ) i]
        nlinarith
    let f : ℕ → ℝ → ℝ := fun i x ↦
      x ^ (L - 1) * Real.exp (-x / 2) *
        (((1 / 2 : ℝ) * ξ * x) ^ i /
          (Polynomial.eval (L : ℝ) (ascPochhammer ℝ i) * (i.factorial : ℝ)))
    let bound : ℕ → ℝ → ℝ := fun i _ ↦
      z ^ (L - 1) * (((1 / 2 : ℝ) * ξ * z) ^ i / (i.factorial : ℝ))
    have hmeas : ∀ i : ℕ, AEStronglyMeasurable (f i) (volume.restrict (Ι (0 : ℝ) z)) :=
      fun i ↦ ((Continuous.continuousOn (by fun_prop)).aestronglyMeasurable measurableSet_uIoc)
    have hbound : ∀ i : ℕ, ∀ᵐ x ∂volume, x ∈ Ι (0 : ℝ) z → ‖f i x‖ ≤ bound i x := by
      intro i
      refine Filter.Eventually.of_forall fun x hx ↦ ?_
      rw [uIoc_of_le hz_pos.le] at hx
      have hx0 : 0 ≤ x := hx.1.le
      have hxprod : 0 ≤ (1 / 2 : ℝ) * ξ * x :=
        mul_nonneg (mul_nonneg (by norm_num) hξ) hx0
      have hpoch_pos : 0 < Polynomial.eval (L : ℝ) (ascPochhammer ℝ i) :=
        ascPochhammer_pos i (L : ℝ) hL_pos
      have hf_nonneg : 0 ≤ f i x := by
        dsimp [f]
        exact mul_nonneg (mul_nonneg (pow_nonneg hx0 _) (Real.exp_pos _).le)
          (div_nonneg (pow_nonneg hxprod i) (mul_nonneg hpoch_pos.le (Nat.cast_nonneg _)))
      rw [Real.norm_of_nonneg hf_nonneg]
      dsimp [f, bound]
      have hxpow : x ^ (L - 1) ≤ z ^ (L - 1) := pow_le_pow_left₀ hx0 hx.2 (L - 1)
      have hexp : Real.exp (-x / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hx.1])
      have hterm1 : x ^ (L - 1) * Real.exp (-x / 2) ≤ z ^ (L - 1) :=
        (mul_le_of_le_one_right (pow_nonneg hx0 _) hexp).trans hxpow
      have hnum : ((1 / 2 : ℝ) * ξ * x) ^ i ≤ ((1 / 2 : ℝ) * ξ * z) ^ i := by
        refine pow_le_pow_left₀ hxprod ?_ i
        exact mul_le_mul_of_nonneg_left hx.2 (mul_nonneg (by norm_num) hξ)
      have hden : (i.factorial : ℝ) ≤
          Polynomial.eval (L : ℝ) (ascPochhammer ℝ i) * (i.factorial : ℝ) :=
        le_mul_of_one_le_left (Nat.cast_nonneg _) (hpoch_ge_one i)
      have hfac_pos : 0 < (i.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos i)
      have hzprod : 0 ≤ (1 / 2 : ℝ) * ξ * z :=
        mul_nonneg (mul_nonneg (by norm_num) hξ) hz_pos.le
      have hterm2 :
          ((1 / 2 : ℝ) * ξ * x) ^ i /
              (Polynomial.eval (L : ℝ) (ascPochhammer ℝ i) * (i.factorial : ℝ)) ≤
            ((1 / 2 : ℝ) * ξ * z) ^ i / (i.factorial : ℝ) :=
        div_le_div₀ (pow_nonneg hzprod i) hnum hfac_pos hden
      have hterm2_nonneg :
          0 ≤ ((1 / 2 : ℝ) * ξ * x) ^ i /
              (Polynomial.eval (L : ℝ) (ascPochhammer ℝ i) * (i.factorial : ℝ)) :=
        div_nonneg (pow_nonneg hxprod i) (mul_nonneg hpoch_pos.le (Nat.cast_nonneg _))
      exact mul_le_mul hterm1 hterm2 hterm2_nonneg (pow_nonneg hz_pos.le _)
    have hsum_bound : ∀ᵐ x ∂volume, x ∈ Ι (0 : ℝ) z → Summable (fun i : ℕ ↦ bound i x) :=
      Filter.Eventually.of_forall fun _ _ ↦
        (Real.summable_pow_div_factorial ((1 / 2 : ℝ) * ξ * z)).mul_left (z ^ (L - 1))
    have hint_bound : IntervalIntegrable (fun x : ℝ ↦ ∑' i : ℕ, bound i x) volume (0 : ℝ) z := by
      simp only [bound]
      exact intervalIntegrable_const
    have hhasSum :
        ∀ᵐ x ∂volume, x ∈ Ι (0 : ℝ) z →
          HasSum (fun i : ℕ ↦ f i x)
            (x ^ (L - 1) * Real.exp (-x / 2) *
              ∑' i : ℕ,
                ((1 / 2 : ℝ) * ξ * x) ^ i /
                  (Polynomial.eval (L : ℝ) (ascPochhammer ℝ i) * (i.factorial : ℝ))) :=
      Filter.Eventually.of_forall fun x _ ↦
        (Complex.hasSum_hypergeometric0F1_ofReal hb ((1 / 2 : ℝ) * ξ * x)).summable.hasSum.mul_left
          (x ^ (L - 1) * Real.exp (-x / 2))
    have hdom := intervalIntegral.hasSum_integral_of_dominated_convergence
      bound hmeas hbound hsum_bound hint_bound hhasSum
    have hterm : ∀ i : ℕ,
        (1 / ((2 : ℝ) ^ L * Real.Gamma (L : ℝ))) * (∫ x in (0 : ℝ)..z, f i x) =
          (ξ ^ i / (i.factorial : ℝ)) *
            (TauCeti.lowerIncompleteGamma ((L : ℝ) + (i : ℝ)) (z / 2) /
              Real.Gamma ((L : ℝ) + (i : ℝ))) := by
      intro i
      let c : ℝ :=
        ((1 / 2 : ℝ) * ξ) ^ i /
          (Polynomial.eval (L : ℝ) (ascPochhammer ℝ i) * (i.factorial : ℝ))
      have hf_eq : ∀ x : ℝ, f i x = c * (x ^ (L - 1 + i) * Real.exp (-x / 2)) := by
        intro x
        dsimp [f, c]
        rw [mul_pow, pow_add]
        ring
      have hcomp_eq :
          ∀ x : ℝ, x ^ (L - 1 + i) * Real.exp (-x / 2) =
            (2 : ℝ) ^ (L - 1 + i) * ((x / 2) ^ (L - 1 + i) * Real.exp (-(x / 2))) := by
        intro x
        have h2x : x = 2 * (x / 2) := by ring
        conv_lhs => rw [h2x, mul_pow, show -(2 * (x / 2)) / 2 = -(x / 2) by ring]
        ring
      have hsub :
          ∫ x in (0 : ℝ)..z, (x / 2) ^ (L - 1 + i) * Real.exp (-(x / 2)) =
            (2 : ℝ) * ∫ u in (0 : ℝ)..(z / 2), u ^ (L - 1 + i) * Real.exp (-u) := by
        have h := intervalIntegral.integral_comp_div
          (f := fun u : ℝ ↦ u ^ (L - 1 + i) * Real.exp (-u)) (a := (0 : ℝ)) (b := z)
          (two_ne_zero : (2 : ℝ) ≠ 0)
        simpa [zero_div, smul_eq_mul] using h
      have hgam :
          ∫ u in (0 : ℝ)..(z / 2), u ^ (L - 1 + i) * Real.exp (-u) =
            TauCeti.lowerIncompleteGamma ((L : ℝ) + (i : ℝ)) (z / 2) := by
        rw [TauCeti.lowerIncompleteGamma_eq_integral (by positivity : 0 ≤ z / 2)]
        refine intervalIntegral.integral_congr_ae (ae_of_all _ fun u hu ↦ ?_)
        rw [uIoc_of_le (by positivity : 0 ≤ z / 2)] at hu
        have hexp : (L : ℝ) + (i : ℝ) - 1 = ((L - 1 + i : ℕ) : ℝ) := by
          rw [Nat.cast_add, Nat.cast_sub hL, Nat.cast_one]
          ring
        rw [hexp, Real.rpow_natCast]
      have hint_eq :
          ∫ x in (0 : ℝ)..z, f i x =
            c * (2 : ℝ) ^ (L - 1 + i) * 2 *
              TauCeti.lowerIncompleteGamma ((L : ℝ) + (i : ℝ)) (z / 2) := by
        simp_rw [hf_eq, intervalIntegral.integral_const_mul, hcomp_eq,
          intervalIntegral.integral_const_mul, hsub, hgam]
        ring
      rw [hint_eq, gamma_add_nat_eq_gamma_mul_ascPochhammer hL_pos i]
      dsimp [c]
      have h2L : (2 : ℝ) ^ L ≠ 0 := pow_ne_zero L two_ne_zero
      have h2i : (2 : ℝ) ^ i ≠ 0 := pow_ne_zero i two_ne_zero
      have h2_pow : (2 : ℝ) ^ (L - 1 + i) * 2 = (2 : ℝ) ^ L * (2 : ℝ) ^ i := by
        calc
          (2 : ℝ) ^ (L - 1 + i) * 2 = (2 : ℝ) ^ (L - 1 + i) * (2 : ℝ) ^ 1 := by ring
          _ = (2 : ℝ) ^ (L - 1 + i + 1) := (pow_add _ _ _).symm
          _ = (2 : ℝ) ^ (L + i) := by
              congr 1
              omega
          _ = (2 : ℝ) ^ L * (2 : ℝ) ^ i := pow_add _ _ _
      have hGL : Real.Gamma (L : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hL_pos).ne'
      have hPoch : Polynomial.eval (L : ℝ) (ascPochhammer ℝ i) ≠ 0 :=
        (ascPochhammer_pos i (L : ℝ) hL_pos).ne'
      have hfac : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
      have hpow_i : ((1 / 2 : ℝ) * ξ) ^ i = ξ ^ i / (2 : ℝ) ^ i := by
        rw [mul_pow, one_div_pow, one_div_mul_eq_div]
      rw [hpow_i, mul_assoc _ ((2 : ℝ) ^ (L - 1 + i)) 2, h2_pow]
      field_simp
    have hmul := (hdom.mul_left (1 / ((2 : ℝ) ^ L * Real.Gamma (L : ℝ)))).congr_fun
      (fun i ↦ (hterm i).symm)
    rw [hmul.tsum_eq]
    ring

/-- Series identity for `normalizedTotalGainCDF`: for $L \ge 1$ and $z \in \mathbb{R}$,
$$F_Z(z) = e^{-\xi} \sum_{i=0}^\infty \frac{\xi^i}{i!}
\frac{\gamma(L + i, z / 2)}{\Gamma(L + i)}.$$ -/
theorem normalizedTotalGainCDF_eq_tsum (net : MultiRISNetwork K) (θ : net.PhaseShift)
    {L : ℕ} (hL : 0 < L) (z : ℝ) :
    net.normalizedTotalGainCDF θ L z =
      Real.exp (-net.xiParam θ L) *
        ∑' i : ℕ,
          ((net.xiParam θ L) ^ i / (i.factorial : ℝ)) *
            (TauCeti.lowerIncompleteGamma ((L : ℝ) + (i : ℝ)) (z / 2) /
              Real.Gamma ((L : ℝ) + (i : ℝ))) := by
  have hk : 0 < (2 * (L : ℝ)) := by positivity
  have hxi : 0 ≤ 2 * net.xiParam θ L := mul_nonneg zero_le_two (net.xiParam_nonneg θ L)
  rw [normalizedTotalGainCDF_def,
    TauCeti.Probability.cdf_noncentralChiSquaredMeasure_eq hk, ← tsum_mul_left]
  refine tsum_congr fun i ↦ ?_
  rw [TauCeti.regularizedGamma_eq_div, Real.coe_toNNReal _ hxi]
  have hdeg : (2 * (L : ℝ) + 2 * (i : ℝ)) / 2 = (L : ℝ) + (i : ℝ) := by ring
  have hrate : (2 * net.xiParam θ L) / 2 = net.xiParam θ L := by ring
  have hneg : -(2 * net.xiParam θ L) / 2 = -net.xiParam θ L := by ring
  rw [hdeg, hrate, hneg]
  ring

/-! ### Theorem 2 and HARQ-CC Outage Probability -/

/-- Rescaling identity relating the accumulated channel-gain CDF `totalGainCDF` to the
normalized CDF `normalizedTotalGainCDF` via $z = x / (\Psi_{gNLoS} / 2)$. -/
theorem totalGainCDF_eq_normalizedTotalGainCDF (net : MultiRISNetwork K) (θ : net.PhaseShift)
    {L : ℕ} (hL : 0 < L) (x : ℝ) :
    net.totalGainCDF θ L x = net.normalizedTotalGainCDF θ L (x / (net.psiGNLoS / 2)) :=
  net.totalGainCDF_eq_cdf_noncentralChiSquaredMeasure θ hL x

/-- Non-strict accumulated channel-gain CDF law: for $L \ge 1$ mutually independent HARQ rounds
satisfying `net.HasEquivChannelLaw θ`,
$\Pr(\sum_{l=1}^L |h_l|^2 \le x) = F_G(x)$. -/
theorem measureReal_sum_norm_sq_le (net : MultiRISNetwork K) (θ : net.PhaseShift)
    {L : ℕ} (hL : 0 < L) {Ω : Type*} [MeasurableSpace Ω] {h : Fin L → Ω → ℂ} {P : Measure Ω}
    (hindep : iIndepFun h P) (hlaw : ∀ l : Fin L, net.HasEquivChannelLaw θ (h l) P) (x : ℝ) :
    P.real {ω | ∑ l : Fin L, ‖h l ω‖ ^ 2 ≤ x} = net.totalGainCDF θ L x := by
  let ltot : ℝ≥0 := Real.toNNReal (2 * net.xiParam θ L)
  let μ := TauCeti.Probability.noncentralChiSquaredMeasure (2 * (L : ℝ)) ltot
  have hk : 0 < 2 * (L : ℝ) := by positivity
  let _ : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_noncentralChiSquaredMeasure hk.le ltot
  have hv_pos : 0 < net.psiGNLoS / 2 := half_pos net.psiGNLoS_pos
  have hZ : HasLaw (fun ω ↦ (∑ l : Fin L, ‖h l ω‖ ^ 2) / (net.psiGNLoS / 2)) μ P :=
    net.hasLaw_sum_norm_sq_div_psiGNLoS θ hindep hlaw
  have hset :
      {ω | ∑ l : Fin L, ‖h l ω‖ ^ 2 ≤ x} =
        {ω | (∑ l : Fin L, ‖h l ω‖ ^ 2) / (net.psiGNLoS / 2) ≤ x / (net.psiGNLoS / 2)} := by
    ext ω
    simp [div_le_div_iff_of_pos_right hv_pos]
  rw [hset, hZ.measureReal_eq (p := fun t : ℝ ↦ t ≤ x / (net.psiGNLoS / 2)) measurableSet_Iic,
    Set.Iic_def, ← cdf_eq_real,
    ← net.totalGainCDF_eq_cdf_noncentralChiSquaredMeasure θ hL x]

/-- Strict accumulated channel-gain CDF law: because the noncentral $\chi^2$ distribution with
$2L \ge 2$ degrees of freedom is atomless, $\Pr(\sum_{l=1}^L |h_l|^2 < x) = F_G(x)$. -/
theorem measureReal_sum_norm_sq_lt (net : MultiRISNetwork K) (θ : net.PhaseShift)
    {L : ℕ} (hL : 0 < L) {Ω : Type*} [MeasurableSpace Ω] {h : Fin L → Ω → ℂ} {P : Measure Ω}
    (hindep : iIndepFun h P) (hlaw : ∀ l : Fin L, net.HasEquivChannelLaw θ (h l) P) (x : ℝ) :
    P.real {ω | ∑ l : Fin L, ‖h l ω‖ ^ 2 < x} = net.totalGainCDF θ L x := by
  let ltot : ℝ≥0 := Real.toNNReal (2 * net.xiParam θ L)
  let μ := TauCeti.Probability.noncentralChiSquaredMeasure (2 * (L : ℝ)) ltot
  have hk : 0 < 2 * (L : ℝ) := by positivity
  let _ : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_noncentralChiSquaredMeasure hk.le ltot
  let _ : NullSingletonClass μ :=
    TauCeti.Probability.nullSingletonClass_noncentralChiSquaredMeasure hk ltot
  have hv_pos : 0 < net.psiGNLoS / 2 := half_pos net.psiGNLoS_pos
  have hZ : HasLaw (fun ω ↦ (∑ l : Fin L, ‖h l ω‖ ^ 2) / (net.psiGNLoS / 2)) μ P :=
    net.hasLaw_sum_norm_sq_div_psiGNLoS θ hindep hlaw
  have hset :
      {ω | ∑ l : Fin L, ‖h l ω‖ ^ 2 < x} =
        {ω | (∑ l : Fin L, ‖h l ω‖ ^ 2) / (net.psiGNLoS / 2) < x / (net.psiGNLoS / 2)} := by
    ext ω
    simp [div_lt_div_iff_of_pos_right hv_pos]
  rw [hset, hZ.measureReal_eq (p := fun t : ℝ ↦ t < x / (net.psiGNLoS / 2)) measurableSet_Iio,
    Set.Iio_def, measureReal_congr Iio_ae_eq_Iic, ← cdf_eq_real,
    ← net.totalGainCDF_eq_cdf_noncentralChiSquaredMeasure θ hL x]

/-- SNR-rescaled non-strict CDF law for $G = \sum_{l=1}^L \rho |h_l|^2$: for $L \ge 1$ and
$\rho > 0$, $\Pr(\sum_{l=1}^L \rho |h_l|^2 \le y) = F_G(y / \rho)$. -/
theorem measureReal_sum_mul_norm_sq_le (net : MultiRISNetwork K) (θ : net.PhaseShift)
    {L : ℕ} (hL : 0 < L) {Ω : Type*} [MeasurableSpace Ω] {h : Fin L → Ω → ℂ} {P : Measure Ω}
    (hindep : iIndepFun h P) (hlaw : ∀ l : Fin L, net.HasEquivChannelLaw θ (h l) P)
    {rho : ℝ} (hrho : 0 < rho) (y : ℝ) :
    P.real {ω | ∑ l : Fin L, rho * ‖h l ω‖ ^ 2 ≤ y} = net.totalGainCDF θ L (y / rho) := by
  have hset :
      {ω | ∑ l : Fin L, rho * ‖h l ω‖ ^ 2 ≤ y} =
        {ω | ∑ l : Fin L, ‖h l ω‖ ^ 2 ≤ y / rho} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [← Finset.mul_sum, le_div_iff₀ hrho, mul_comm]
  rw [hset, net.measureReal_sum_norm_sq_le θ hL hindep hlaw (y / rho)]

/-- SNR-rescaled strict CDF law for $G = \sum_{l=1}^L \rho |h_l|^2$: for $L \ge 1$ and
$\rho > 0$, $\Pr(\sum_{l=1}^L \rho |h_l|^2 < y) = F_G(y / \rho)$. -/
theorem measureReal_sum_mul_norm_sq_lt (net : MultiRISNetwork K) (θ : net.PhaseShift)
    {L : ℕ} (hL : 0 < L) {Ω : Type*} [MeasurableSpace Ω] {h : Fin L → Ω → ℂ} {P : Measure Ω}
    (hindep : iIndepFun h P) (hlaw : ∀ l : Fin L, net.HasEquivChannelLaw θ (h l) P)
    {rho : ℝ} (hrho : 0 < rho) (y : ℝ) :
    P.real {ω | ∑ l : Fin L, rho * ‖h l ω‖ ^ 2 < y} = net.totalGainCDF θ L (y / rho) := by
  have hset :
      {ω | ∑ l : Fin L, rho * ‖h l ω‖ ^ 2 < y} =
        {ω | ∑ l : Fin L, ‖h l ω‖ ^ 2 < y / rho} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [← Finset.mul_sum, lt_div_iff₀ hrho, mul_comm]
  rw [hset, net.measureReal_sum_norm_sq_lt θ hL hindep hlaw (y / rho)]

/-- Exact HARQ-CC outage probability law: for $L \ge 1$ mutually independent HARQ rounds
satisfying `net.HasEquivChannelLaw θ` and $\rho > 0$,
$\Pr(\mathcal{I}^{\mathrm{CC}} < R) = P_{\mathrm{out}}^{\mathrm{CC}}$. -/
theorem measureReal_mutualInfoCC_lt (net : MultiRISNetwork K) (θ : net.PhaseShift)
    {L : ℕ} (hL : 0 < L) {Ω : Type*} [MeasurableSpace Ω] {h : Fin L → Ω → ℂ} {P : Measure Ω}
    (hindep : iIndepFun h P) (hlaw : ∀ l : Fin L, net.HasEquivChannelLaw θ (h l) P)
    (R : ℝ) {rho : ℝ} (hrho : 0 < rho) :
    P.real {ω | mutualInfoCC rho (fun l ↦ h l ω) < R} =
      net.outageProbCC θ L R rho := by
  have hset :
      {ω | mutualInfoCC rho (fun l ↦ h l ω) < R} =
        {ω | ∑ l : Fin L, ‖h l ω‖ ^ 2 < outageThreshold R rho} := by
    ext ω
    exact mutualInfoCC_lt_iff hrho (fun l ↦ h l ω)
  rw [hset, net.measureReal_sum_norm_sq_lt θ hL hindep hlaw (outageThreshold R rho),
    net.outageProbCC_def]

/-- Exact HARQ-CC outage probability derived directly from a jointly independent $L$-round NLoS
fading family `Z` of $\mathcal{CN}(0, 1)$ random variables. -/
theorem measureReal_mutualInfoCC_lt_of_fading (net : MultiRISNetwork K) (θ : net.PhaseShift)
    {L : ℕ} (hL : 0 < L) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Fin L × Option (Σ k : Fin K, Fin (net.N k)) → Ω → ℂ}
    (hindep : iIndepFun Z P) (hZ : ∀ p, HasLaw (Z p) stdComplexGaussianMeasure P)
    (R : ℝ) {rho : ℝ} (hrho : 0 < rho) :
    P.real {ω | mutualInfoCC rho
        (fun l ↦ net.equivChannel θ (Z (l, none) ω) (fun k n ↦ Z (l, some ⟨k, n⟩) ω)) < R} =
      net.outageProbCC θ L R rho :=
  net.measureReal_mutualInfoCC_lt θ hL
    (net.iIndepFun_equivChannel_of_fading θ hindep fun p ↦ (hZ p).aemeasurable)
    (net.hasEquivChannelLaw_equivChannel_of_fading θ hindep hZ) R hrho

/-- Specialization of `measureReal_mutualInfoCC_lt` to the canonical $L$-round multi-RIS
probability space `net.multiRoundFadingMeasure L`. -/
theorem measureReal_canonicalMultiRoundChannel_mutualInfoCC_lt (net : MultiRISNetwork K)
    (θ : net.PhaseShift) {L : ℕ} (hL : 0 < L) (R : ℝ) {rho : ℝ} (hrho : 0 < rho) :
    (net.multiRoundFadingMeasure L).real
      {ω | mutualInfoCC rho (fun l ↦ net.canonicalMultiRoundChannel θ L l ω) < R} =
      net.outageProbCC θ L R rho :=
  net.measureReal_mutualInfoCC_lt θ hL
    (net.iIndepFun_canonicalMultiRoundChannel θ L)
    (net.hasEquivChannelLaw_canonicalMultiRoundChannel θ L) R hrho

/-! ### HARQ-CC vs Type-I Comparisons and SNR Monotonicity -/

/-- Non-strict HARQ-CC performance superiority: for $L \ge 1$ and $\rho > 0$,
$P_{\mathrm{out}}^{\mathrm{CC}} \le P_{\mathrm{out}}^{\mathrm{Type\text{-}I}}$. -/
theorem outageProbCC_le_outageProbTypeI (net : MultiRISNetwork K) (θ : net.PhaseShift)
    {L : ℕ} (hL : 0 < L) (R : ℝ) {rho : ℝ} (hrho : 0 < rho) :
    net.outageProbCC θ L R rho ≤ net.outageProbTypeI θ L R rho := by
  let _ : NeZero L := ⟨hL.ne'⟩
  rw [← net.measureReal_canonicalMultiRoundChannel_mutualInfoCC_lt θ hL R hrho,
    ← net.measureReal_canonicalMultiRoundChannel_mutualInfoTypeI_lt θ L R hrho]
  refine measureReal_mono fun ω hω ↦ ?_
  exact lt_of_le_of_lt
    (mutualInfoTypeI_le_mutualInfoCC hrho.le
      (fun l ↦ net.canonicalMultiRoundChannel θ L l ω)) hω

/-- Strict HARQ-CC performance superiority for multiple rounds: for $L \ge 2$, $R > 0$, and
$\rho > 0$, $P_{\mathrm{out}}^{\mathrm{CC}} < P_{\mathrm{out}}^{\mathrm{Type\text{-}I}}$. -/
theorem outageProbCC_lt_outageProbTypeI_of_two_le (net : MultiRISNetwork K) (θ : net.PhaseShift)
    {L : ℕ} (hL : 2 ≤ L) {R rho : ℝ} (hR : 0 < R) (hrho : 0 < rho) :
    net.outageProbCC θ L R rho < net.outageProbTypeI θ L R rho := by
  have hL_pos : 0 < L := by omega
  let P := net.multiRoundFadingMeasure L
  let h := net.canonicalMultiRoundChannel θ L
  let ψ := outageThreshold R rho
  have hψ_pos : 0 < ψ := outageThreshold_pos hR hrho
  have hL_gt_one : (1 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 1 < L)
  have hL_real_pos : (0 : ℝ) < (L : ℝ) := zero_lt_one.trans hL_gt_one
  have hdiv_lt : ψ / (L : ℝ) < ψ := div_lt_self hψ_pos hL_gt_one
  have hdiv_nonneg : 0 ≤ ψ / (L : ℝ) := (div_pos hψ_pos hL_real_pos).le
  have hindep : iIndepFun h P := net.iIndepFun_canonicalMultiRoundChannel θ L
  have hlaw (l : Fin L) : net.HasEquivChannelLaw θ (h l) P :=
    net.hasEquivChannelLaw_canonicalMultiRoundChannel θ L l
  let ECC : Set (net.MultiRoundFadingSample L) := {ω | ∑ l : Fin L, ‖h l ω‖ ^ 2 < ψ}
  let B : Set (net.MultiRoundFadingSample L) :=
    {ω | ∀ l : Fin L, ‖h l ω‖ ^ 2 ∈ Ico (ψ / (L : ℝ)) ψ}
  let ETI : Set (net.MultiRoundFadingSample L) := {ω | ∀ l : Fin L, ‖h l ω‖ ^ 2 < ψ}
  have hECC_eq : P.real ECC = net.outageProbCC θ L R rho := by
    rw [net.outageProbCC_def]
    exact net.measureReal_sum_norm_sq_lt θ hL_pos hindep hlaw ψ
  have hETI_eq : P.real ETI = net.outageProbTypeI θ L R rho := by
    rw [net.outageProbTypeI_def]
    exact net.measureReal_forall_norm_sq_lt θ hindep hlaw ψ
  have hB_eq :
      P.real B = (net.channelGainCDF θ ψ - net.channelGainCDF θ (ψ / (L : ℝ))) ^ L := by
    have hindep_sq : iIndepFun (fun l ω ↦ ‖h l ω‖ ^ 2) P :=
      hindep.comp (fun _ z ↦ ‖z‖ ^ 2) (fun _ ↦ by fun_prop)
    have hprod :=
      measureReal_forall_mem_of_iIndepFun hindep_sq
        (s := Ico (ψ / (L : ℝ)) ψ) measurableSet_Ico
    rw [hprod]
    simp_rw [(hlaw _).measureReal_norm_sq_mem_Ico hdiv_lt.le, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  have hB_pos : 0 < P.real B := by
    rw [hB_eq]
    refine pow_pos (sub_pos.mpr ?_) L
    exact net.strictMonoOn_channelGainCDF θ hdiv_nonneg hψ_pos.le hdiv_lt
  have hdisj : Disjoint ECC B := by
    rw [Set.disjoint_left]
    intro ω hECC hB
    have hsum_ge : ψ ≤ ∑ l : Fin L, ‖h l ω‖ ^ 2 := by
      calc
        ψ = ∑ _l : Fin L, (ψ / (L : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_div_cancel₀ _ hL_real_pos.ne']
        _ ≤ ∑ l : Fin L, ‖h l ω‖ ^ 2 :=
          Finset.sum_le_sum fun l _ ↦ (hB l).1
    exact not_lt_of_ge hsum_ge hECC
  have hsub : ECC ∪ B ⊆ ETI := by
    rintro ω (hECC | hB) l
    · exact lt_of_le_of_lt
        (Finset.single_le_sum (f := fun i : Fin L ↦ ‖h i ω‖ ^ 2)
          (fun i _ ↦ sq_nonneg _) (Finset.mem_univ l)) hECC
    · exact (hB l).2
  have hmeas_h (l : Fin L) : Measurable (h l) := by
    have heq : h l = fun ω : net.MultiRoundFadingSample L ↦ net.canonicalRoundChannel θ (ω l) := by
      funext ω
      exact net.canonicalMultiRoundChannel_def θ L l ω
    rw [heq]
    exact (net.measurable_canonicalRoundChannel θ).comp (measurable_pi_apply l)
  have hmeas_B : MeasurableSet B := by
    have hB_iInter : B = ⋂ l : Fin L, {ω | ‖h l ω‖ ^ 2 ∈ Ico (ψ / (L : ℝ)) ψ} := by
      ext ω
      simp [B]
    rw [hB_iInter]
    refine MeasurableSet.iInter fun l ↦ ?_
    exact measurableSet_Ico.preimage (((hmeas_h l).norm).pow_const 2)
  have hle : P.real ECC + P.real B ≤ P.real ETI := by
    rw [← measureReal_union hdisj hmeas_B]
    exact measureReal_mono hsub
  linarith

/-- For $L \ge 1$ and $R > 0$, the Type-I HARQ outage probability `outageProbTypeI` is strictly
decreasing with respect to the average SNR $\rho \in (0, \infty)$. -/
theorem strictAntiOn_outageProbTypeI_snr (net : MultiRISNetwork K) (θ : net.PhaseShift)
    {L : ℕ} (hL : 0 < L) {R : ℝ} (hR : 0 < R) :
    StrictAntiOn (fun rho : ℝ ↦ net.outageProbTypeI θ L R rho) (Ioi 0) := by
  intro rho₁ h1 rho₂ h2 hlt
  dsimp only
  rw [outageProbTypeI_def, outageProbTypeI_def]
  have hψ₁ : 0 < outageThreshold R rho₁ := outageThreshold_pos hR h1
  have hψ₂ : 0 < outageThreshold R rho₂ := outageThreshold_pos hR h2
  have hnum : 0 < (2 : ℝ) ^ R - 1 := by
    simpa using sub_pos.mpr (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hR)
  have hψ_lt : outageThreshold R rho₂ < outageThreshold R rho₁ := by
    rw [outageThreshold_def, outageThreshold_def]
    exact div_lt_div_of_pos_left hnum h1 hlt
  have hcdf_lt :
      net.channelGainCDF θ (outageThreshold R rho₂) <
        net.channelGainCDF θ (outageThreshold R rho₁) :=
    net.strictMonoOn_channelGainCDF θ hψ₂.le hψ₁.le hψ_lt
  exact pow_lt_pow_left₀ hcdf_lt (net.channelGainCDF_nonneg θ _) hL.ne'

/-- For $L \ge 1$ and $R > 0$, the HARQ-CC outage probability `outageProbCC` is strictly
decreasing with respect to the average SNR $\rho \in (0, \infty)$. -/
theorem strictAntiOn_outageProbCC_snr (net : MultiRISNetwork K) (θ : net.PhaseShift)
    {L : ℕ} (hL : 0 < L) {R : ℝ} (hR : 0 < R) :
    StrictAntiOn (fun rho : ℝ ↦ net.outageProbCC θ L R rho) (Ioi 0) := by
  intro rho₁ h1 rho₂ h2 hlt
  dsimp only
  rw [outageProbCC_def, outageProbCC_def]
  have hψ₁ : 0 < outageThreshold R rho₁ := outageThreshold_pos hR h1
  have hψ₂ : 0 < outageThreshold R rho₂ := outageThreshold_pos hR h2
  have hnum : 0 < (2 : ℝ) ^ R - 1 := by
    simpa using sub_pos.mpr (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hR)
  have hψ_lt : outageThreshold R rho₂ < outageThreshold R rho₁ := by
    rw [outageThreshold_def, outageThreshold_def]
    exact div_lt_div_of_pos_left hnum h1 hlt
  exact net.strictMonoOn_totalGainCDF θ hL hψ₂.le hψ₁.le hψ_lt

end MultiRISNetwork

end Papers.arxiv_2209_11501

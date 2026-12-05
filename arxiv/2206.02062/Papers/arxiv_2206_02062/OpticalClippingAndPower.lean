module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shenjie Huang, Yichen Li, Cheng Chen,
   Mohammad Dehghani Soltani, Robert Henderson, Majid Safari, Harald Haas, "Performance Analysis
   of SPAD-Based Optical Wireless Communication with OFDM", arXiv:2206.02062 (v1),
   https://arxiv.org/abs/2206.02062. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02062.Defs

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Erf.Basic
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Optical Clipping Identities and Average Transmit Optical Power (`arXiv:2206.02062v1`)

Formalization of Section 2.1 (Eqs. (2)–(6): double-sided signal clipping, electrical-to-optical
scaling and DC biasing uniqueness, dynamic range bounds, standard Gaussian expectation of the
clipped transmitted signal, and symmetric clipping simplifications) for *Performance Analysis of
SPAD-Based Optical Wireless Communication with OFDM* (`arXiv:2206.02062v1`) under standard Lean
axioms.

## Source correspondence

`SPAD_OFDM.tex` (Section 2.1, lines 58–84, Eqs. (2)–(6),
`\label{xclipped}`, `\label{xt}`, `\label{fx}`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Topology

namespace Papers.arxiv_2206_02062

/-! ### 1. Signal Clipping, Scaling, and DC Biasing Identities -/

section ClippingAndBiasing

/-- Values at or below the bottom clipping threshold saturate to $\kappa_{\mathrm{b}}$ (Eq. (2)).
-/
theorem ofdmClip_of_le {κb κt : ℝ} (hκ : κb ≤ κt) {x : ℝ} (hx : x ≤ κb) :
    ofdmClip κb κt hκ x = κb := by rw [ofdmClip_apply, Set.projIcc_of_le_left hκ hx]

/-- Values at or above the top clipping threshold saturate to $\kappa_{\mathrm{t}}$ (Eq. (2)). -/
theorem ofdmClip_of_ge {κb κt : ℝ} (hκ : κb ≤ κt) {x : ℝ} (hx : κt ≤ x) :
    ofdmClip κb κt hκ x = κt := by rw [ofdmClip_apply, Set.projIcc_of_right_le hκ hx]

/-- Values inside $[\kappa_{\mathrm{b}}, \kappa_{\mathrm{t}}]$ pass unchanged through `ofdmClip`. -/
theorem ofdmClip_of_mem_Icc {κb κt : ℝ} (hκ : κb ≤ κt) {x : ℝ} (hx : x ∈ Set.Icc κb κt) :
    ofdmClip κb κt hκ x = x := by rw [ofdmClip_apply, Set.projIcc_of_mem hκ hx]

/-- The clipped signal always lies in $[\kappa_{\mathrm{b}}, \kappa_{\mathrm{t}}]$. -/
theorem ofdmClip_mem_Icc (κb κt : ℝ) (hκ : κb ≤ κt) (x : ℝ) :
    ofdmClip κb κt hκ x ∈ Set.Icc κb κt := (Set.projIcc κb κt hκ x).property

/-- Piecewise conditional formula matching the three-branch clipping definition (Eq. (2)). -/
theorem ofdmClip_eq_ite (κb κt : ℝ) (hκ : κb ≤ κt) (x : ℝ) :
    ofdmClip κb κt hκ x = if κt ≤ x then κt else if x ≤ κb then κb else x := by
  split_ifs with h1 h2
  · exact ofdmClip_of_ge hκ h1
  · exact ofdmClip_of_le hκ h2
  · exact ofdmClip_of_mem_Icc hκ ⟨(lt_of_not_ge h2).le, (lt_of_not_ge h1).le⟩

/-- Continuity of the optical clipping function `ofdmClip`. -/
@[fun_prop]
theorem continuous_ofdmClip (κb κt : ℝ) (hκ : κb ≤ κt) : Continuous (ofdmClip κb κt hκ) := by
  rw [ofdmClip_def]; fun_prop

/-- At the bottom clipping level $\kappa_{\mathrm{b}}$, scaling and biasing yield $P_{\min}$. -/
theorem txScale_mul_bot_add_txBias {pMin pMax κb κt : ℝ} (hκ : κb ≠ κt) :
    txScale pMin pMax κb κt * κb + txBias pMin pMax κb κt = pMin := by
  have hdiff : κt - κb ≠ 0 := sub_ne_zero.mpr hκ.symm
  rw [txScale_def, txBias_def]; field_simp [hdiff]; ring

/-- At the top clipping level $\kappa_{\mathrm{t}}$, scaling and biasing yield $P_{\max}$. -/
theorem txScale_mul_top_add_txBias {pMin pMax κb κt : ℝ} (hκ : κb ≠ κt) :
    txScale pMin pMax κb κt * κt + txBias pMin pMax κb κt = pMax := by
  have hdiff : κt - κb ≠ 0 := sub_ne_zero.mpr hκ.symm
  rw [txScale_def, txBias_def]; field_simp [hdiff]; ring

/-- Uniqueness of the linear scaling and DC bias pair mapping $[\kappa_{\mathrm{b}},
\kappa_{\mathrm{t}}]$ onto $[P_{\min}, P_{\max}]$ (Eq. (4)). -/
theorem txScale_txBias_unique {pMin pMax κb κt δ pBias : ℝ} (hκ : κb ≠ κt)
    (hb : δ * κb + pBias = pMin) (ht : δ * κt + pBias = pMax) :
    δ = txScale pMin pMax κb κt ∧ pBias = txBias pMin pMax κb κt := by
  have hdiff : κt - κb ≠ 0 := sub_ne_zero.mpr hκ.symm
  rw [txScale_def, txBias_def]
  exact ⟨(eq_div_iff hdiff).mpr (by linarith),
    (eq_div_iff hdiff).mpr (by linear_combination κt * hb - κb * ht)⟩

/-- The transmitted optical signal always lies within $[P_{\min}, P_{\max}]$. -/
theorem txOpticalSignal_mem_Icc {pMin pMax κb κt : ℝ} (hp : pMin ≤ pMax) (hκ : κb < κt) (x : ℝ) :
    txOpticalSignal pMin pMax κb κt hκ.le x ∈ Set.Icc pMin pMax := by
  have hδ : 0 ≤ txScale pMin pMax κb κt := div_nonneg (sub_nonneg.mpr hp) (sub_pos.mpr hκ).le
  have hclip := ofdmClip_mem_Icc κb κt hκ.le x
  have hbot := txScale_mul_bot_add_txBias (pMin := pMin) (pMax := pMax) hκ.ne
  have htop := txScale_mul_top_add_txBias (pMin := pMin) (pMax := pMax) hκ.ne
  rw [txOpticalSignal_apply]
  exact ⟨by nlinarith [hclip.1], by nlinarith [hclip.2]⟩

/-- Unipolarity of the transmitted optical signal whenever $0 \le P_{\min} \le P_{\max}$ and
$\kappa_{\mathrm{b}} < \kappa_{\mathrm{t}}$. -/
theorem txOpticalSignal_nonneg {pMin pMax κb κt : ℝ} (hp0 : 0 ≤ pMin) (hp : pMin ≤ pMax)
    (hκ : κb < κt) (x : ℝ) :
    0 ≤ txOpticalSignal pMin pMax κb κt hκ.le x :=
  hp0.trans (txOpticalSignal_mem_Icc hp hκ x).1

/-- For any well-posed `DcoOfdmTransmitter`, the transmitted optical waveform is unipolar and
bounded within $[P_{\min}, P_{\max}]$. -/
theorem DcoOfdmTransmitter.wellPosed_txOpticalSignal_mem_Icc {tx : DcoOfdmTransmitter}
    (htx : tx.IsWellPosed) (x : ℝ) :
    txOpticalSignal tx.pMin tx.pMax tx.κb tx.κt htx.2.2.1.le x ∈ Set.Icc tx.pMin tx.pMax :=
  txOpticalSignal_mem_Icc htx.2.1.le htx.2.2.1 x

end ClippingAndBiasing

/-! ### 2. Average Transmit Optical Power and Symmetric Clipping -/

section AveragePower

/-- Closed-form exponential formula $f(x) = (2\pi)^{-1/2} \exp(-x^2 / 2)$ for `stdGaussPDF`
(Eq. (6)). -/
theorem stdGaussPDF_eq (x : ℝ) :
    stdGaussPDF x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
  rw [stdGaussPDF_apply, TauCeti.Probability.gaussianPDFReal_zero_one]; congr 2; ring

/-- Exact integral derivation of the average transmit optical power (Eq. (5)): when the
pre-clipping sample follows `gaussianReal 0 1`, the expectation of `txOpticalSignal` equals
`avgTxOpticalPower`. -/
theorem integral_txOpticalSignal_gaussianReal (pMin pMax : ℝ) {κb κt : ℝ} (hκ : κb < κt) :
    ∫ x, txOpticalSignal pMin pMax κb κt hκ.le x ∂(ProbabilityTheory.gaussianReal 0 1) =
      avgTxOpticalPower pMin pMax κb κt := by
  have hfn : (fun x ↦ txOpticalSignal pMin pMax κb κt hκ.le x) =
      ProbabilityTheory.clippedLift κb κt
        (fun x ↦ txScale pMin pMax κb κt * x + txBias pMin pMax κb κt) := by
    ext x
    rw [txOpticalSignal_apply, ProbabilityTheory.clippedLift_apply, ofdmClip_eq_ite]
    split_ifs with h1 h2 h3
    · rw [le_antisymm hκ.le (h1.trans h2)]
    · rfl
    · rfl
    · rfl
  have hcont : Continuous (fun x ↦ txScale pMin pMax κb κt * x + txBias pMin pMax κb κt) := by
    fun_prop
  rw [hfn, ProbabilityTheory.integral_clippedLift_gaussianReal hκ.le hcont.continuousOn]
  have hint_lin :
      ∫ x in κb..κt,
          (txScale pMin pMax κb κt * x + txBias pMin pMax κb κt) * gaussianPDFReal 0 1 x =
        txScale pMin pMax κb κt * ProbabilityTheory.gaussTiltedOne κb κt 0 +
          txBias pMin pMax κb κt * ProbabilityTheory.gaussTiltedZero κb κt 0 := by
    have h1 : IntervalIntegrable
        (fun x ↦ txScale pMin pMax κb κt * (x * gaussianPDFReal 0 1 x)) volume κb κt :=
      ((by rw [gaussianPDFReal_def]; fun_prop : Continuous _)).intervalIntegrable κb κt
    have h2 : IntervalIntegrable
        (fun x ↦ txBias pMin pMax κb κt * gaussianPDFReal 0 1 x) volume κb κt :=
      ((by rw [gaussianPDFReal_def]; fun_prop : Continuous _)).intervalIntegrable κb κt
    have hsplit :
        ∫ x in κb..κt,
            (txScale pMin pMax κb κt * x + txBias pMin pMax κb κt) * gaussianPDFReal 0 1 x =
          ∫ x in κb..κt,
            txScale pMin pMax κb κt * (x * gaussianPDFReal 0 1 x) +
              txBias pMin pMax κb κt * gaussianPDFReal 0 1 x :=
      intervalIntegral.integral_congr fun x _ ↦ by ring
    rw [hsplit, intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    simp only [ProbabilityTheory.gaussTiltedOne_def, ProbabilityTheory.gaussTiltedZero_def,
      neg_zero, zero_mul, Real.exp_zero, mul_one, one_mul]
  have hQ : gaussianQ (-κb) + gaussianQ κb = 1 := by
    rw [add_comm]; exact gaussianQ_add_gaussianQ_neg κb
  rw [hint_lin, ProbabilityTheory.gaussTiltedOne_zero, ProbabilityTheory.gaussTiltedZero_zero,
    avgTxOpticalPower_def, stdGaussPDF_apply, stdGaussPDF_apply]
  linear_combination txBias pMin pMax κb κt * hQ

/-- Under symmetric clipping ($\kappa_{\mathrm{b}} = -\kappa$, $\kappa_{\mathrm{t}} = \kappa$),
the scaling factor simplifies to $(P_{\max} - P_{\min}) / (2\kappa)$. -/
theorem txScale_symm (pMin pMax κ : ℝ) :
    txScale pMin pMax (-κ) κ = (pMax - pMin) / (2 * κ) := by rw [txScale_def]; ring_nf

/-- Under symmetric clipping ($\kappa_{\mathrm{b}} = -\kappa$, $\kappa_{\mathrm{t}} = \kappa$ with
$\kappa \neq 0$), the DC bias simplifies to $(P_{\max} + P_{\min}) / 2$. -/
theorem txBias_symm (pMin pMax : ℝ) {κ : ℝ} (hκ : κ ≠ 0) :
    txBias pMin pMax (-κ) κ = (pMax + pMin) / 2 := by rw [txBias_def]; field_simp [hκ]; ring

/-- Under symmetric clipping ($\kappa_{\mathrm{b}} = -\kappa$, $\kappa_{\mathrm{t}} = \kappa$ with
$\kappa \neq 0$), the average transmit optical power equals $(P_{\max} + P_{\min}) / 2$. -/
theorem avgTxOpticalPower_symm (pMin pMax : ℝ) {κ : ℝ} (hκ : κ ≠ 0) :
    avgTxOpticalPower pMin pMax (-κ) κ = (pMax + pMin) / 2 := by
  have heven : stdGaussPDF (-κ) = stdGaussPDF κ := by
    rw [stdGaussPDF_apply, stdGaussPDF_apply, TauCeti.Probability.gaussianPDFReal_zero_neg]
  rw [avgTxOpticalPower_def, heven, neg_neg, show stdGaussPDF κ - stdGaussPDF κ +
    κ * ProbabilityTheory.gaussianQ κ + (-κ) * ProbabilityTheory.gaussianQ κ = 0 by ring,
    mul_zero, zero_add, txBias_symm pMin pMax hκ]

/-- For any well-posed `DcoOfdmTransmitter`, the average transmit optical power lies inside
$[P_{\min}, P_{\max}]$. -/
theorem DcoOfdmTransmitter.wellPosed_avgTxOpticalPower_mem_Icc {tx : DcoOfdmTransmitter}
    (htx : tx.IsWellPosed) :
    avgTxOpticalPower tx.pMin tx.pMax tx.κb tx.κt ∈ Set.Icc tx.pMin tx.pMax := by
  rw [← integral_txOpticalSignal_gaussianReal tx.pMin tx.pMax htx.2.2.1]
  have hmeas : AEStronglyMeasurable
      (fun x ↦ txOpticalSignal tx.pMin tx.pMax tx.κb tx.κt htx.2.2.1.le x)
      (ProbabilityTheory.gaussianReal 0 1) := by
    simp_rw [txOpticalSignal_def, ofdmClip_def]
    fun_prop
  have hint : Integrable
      (fun x ↦ txOpticalSignal tx.pMin tx.pMax tx.κb tx.κt htx.2.2.1.le x)
      (ProbabilityTheory.gaussianReal 0 1) :=
    Integrable.of_bound hmeas (max |tx.pMin| |tx.pMax|) (Eventually.of_forall fun x ↦ by
      have hmem := tx.wellPosed_txOpticalSignal_mem_Icc htx x
      rw [Real.norm_eq_abs]
      exact abs_le_max_abs_abs hmem.1 hmem.2)
  refine ⟨?_, ?_⟩
  · have hconst : tx.pMin = ∫ _ : ℝ, tx.pMin ∂(ProbabilityTheory.gaussianReal 0 1) := by
      simp
    conv_lhs => rw [hconst]
    exact integral_mono (integrable_const _) hint fun x ↦
      (tx.wellPosed_txOpticalSignal_mem_Icc htx x).1
  · have hconst : tx.pMax = ∫ _ : ℝ, tx.pMax ∂(ProbabilityTheory.gaussianReal 0 1) := by
      simp
    conv_rhs => rw [hconst]
    exact integral_mono hint (integrable_const _) fun x ↦
      (tx.wellPosed_txOpticalSignal_mem_Icc htx x).2

end AveragePower

end Papers.arxiv_2206_02062

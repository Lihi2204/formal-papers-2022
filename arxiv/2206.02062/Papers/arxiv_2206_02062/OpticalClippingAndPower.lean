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

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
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

`SPAD_OFDM.tex` (Section 2.1, lines 58–84, Eqs. (2)–(6)).
-/

public section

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
    ofdmClip κb κt hκ x ∈ Set.Icc κb κt := by
  rw [ofdmClip_apply]; exact (Set.projIcc κb κt hκ x).property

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
  have hδ : 0 ≤ txScale pMin pMax κb κt := by
    rw [txScale_def]; exact div_nonneg (sub_nonneg.mpr hp) (sub_pos.mpr hκ).le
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
    txOpticalSignal tx.pMin tx.pMax tx.κb tx.κt
        ((DcoOfdmTransmitter.isWellPosed_def tx).mp htx).2.2.1.le x ∈
      Set.Icc tx.pMin tx.pMax := by
  rw [DcoOfdmTransmitter.isWellPosed_def] at htx
  exact txOpticalSignal_mem_Icc htx.2.1.le htx.2.2.1 x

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
  have htx0 := htx
  rw [DcoOfdmTransmitter.isWellPosed_def] at htx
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
      have hmem := tx.wellPosed_txOpticalSignal_mem_Icc htx0 x
      rw [Real.norm_eq_abs]
      exact abs_le_max_abs_abs hmem.1 hmem.2)
  refine ⟨?_, ?_⟩
  · have hconst : tx.pMin = ∫ _ : ℝ, tx.pMin ∂(ProbabilityTheory.gaussianReal 0 1) := by
      simp
    conv_lhs => rw [hconst]
    exact integral_mono (integrable_const _) hint fun x ↦
      (tx.wellPosed_txOpticalSignal_mem_Icc htx0 x).1
  · have hconst : tx.pMax = ∫ _ : ℝ, tx.pMax ∂(ProbabilityTheory.gaussianReal 0 1) := by
      simp
    conv_rhs => rw [hconst]
    exact integral_mono hint (integrable_const _) fun x ↦
      (tx.wellPosed_txOpticalSignal_mem_Icc htx0 x).2

/-- Upper tail probability at zero: $Q(0) = 1 / 2$. -/
public theorem gaussianQ_zero : gaussianQ 0 = 1 / 2 := by
  have h := gaussianQ_add_gaussianQ_neg 0
  simp only [neg_zero] at h
  linarith

/-- Standard Gaussian expectation of a step function jumping at $0$:
$\mathbb{E}[\mathbf{1}_{x > 0} a + \mathbf{1}_{x \le 0} b] = (a + b) / 2$. -/
public theorem integral_if_pos_gaussianReal (a b : ℝ) :
    ∫ x : ℝ, (if 0 < x then a else b) ∂(gaussianReal 0 1) = (a + b) / 2 := by
  let f : ℝ → ℝ := fun x ↦ if 0 < x then a else b
  have hf_meas : Measurable f :=
    measurable_const.ite (measurableSet_Ioi (a := (0 : ℝ))) measurable_const
  have hf_int : Integrable f (gaussianReal 0 1) := by
    refine (MemLp.of_bound hf_meas.aestronglyMeasurable (max |a| |b|)
      (.of_forall fun x ↦ ?_)).integrable one_le_two
    dsimp only [f]
    rw [Real.norm_eq_abs]
    split_ifs
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hvol : Integrable (fun x ↦ gaussianPDFReal 0 1 x • f x) volume :=
    (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      one_ne_zero).1 hf_int
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero, ← setIntegral_univ,
    ← Set.Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hvol.integrableOn hvol.integrableOn]
  have hL : ∫ x in Set.Iic (0 : ℝ), gaussianPDFReal 0 1 x • f x = b / 2 := by
    have hcongr : ∫ x in Set.Iic (0 : ℝ), gaussianPDFReal 0 1 x • f x =
        ∫ x in Set.Iic (0 : ℝ), gaussianPDFReal 0 1 x * b :=
      setIntegral_congr_fun measurableSet_Iic fun x hx ↦ by
        simp only [f, smul_eq_mul, not_lt.mpr hx, ↓reduceIte]
    rw [hcongr, integral_mul_const, ProbabilityTheory.integral_Iic_gaussianPDFReal_zero_one 0,
      neg_zero, gaussianQ_zero]
    ring
  have hR : ∫ x in Set.Ioi (0 : ℝ), gaussianPDFReal 0 1 x • f x = a / 2 := by
    have hcongr : ∫ x in Set.Ioi (0 : ℝ), gaussianPDFReal 0 1 x • f x =
        ∫ x in Set.Ioi (0 : ℝ), gaussianPDFReal 0 1 x * a :=
      setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ by
        simp only [f, smul_eq_mul, ite_eq_left_iff.mpr fun h ↦ absurd hx h]
    rw [hcongr, integral_mul_const,
      ProbabilityTheory.integral_Ioi_gaussianPDFReal_zero_one_eq_gaussianQ 0, gaussianQ_zero]
    ring
  rw [hL, hR]
  ring

/-- Right half-line first moment of the standard Gaussian density:
$\int_0^\infty x\,\phi(x)\,\mathrm{d}x = (2\pi)^{-1/2}$. -/
public theorem integral_Ioi_id_mul_gaussianPDFReal_zero :
    ∫ x in Set.Ioi (0 : ℝ), x * gaussianPDFReal 0 1 x = (Real.sqrt (2 * Real.pi))⁻¹ := by
  have hint_g : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have hvol : Integrable (fun x : ℝ ↦ x * gaussianPDFReal 0 1 x) volume := by
    have h0 := (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      one_ne_zero).1 hint_g
    exact h0.congr (.of_forall fun x ↦ by simp [mul_comm])
  have hlim := MeasureTheory.intervalIntegral_tendsto_integral_Ioi (μ := volume)
    (f := fun x : ℝ ↦ x * gaussianPDFReal 0 1 x) 0 hvol.integrableOn tendsto_id
  have hintv : ∀ t : ℝ, ∫ x in (0 : ℝ)..t, x * gaussianPDFReal 0 1 x =
      gaussianPDFReal 0 1 0 - gaussianPDFReal 0 1 t := fun t ↦ by
    have hcont : Continuous (fun x : ℝ ↦ x * gaussianPDFReal 0 1 x) :=
      continuous_id.mul (by rw [gaussianPDFReal_def]; fun_prop)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ ProbabilityTheory.hasDerivAt_neg_gaussianPDFReal x) (hcont.intervalIntegrable 0 t)]
    ring
  have hpdf_atTop : Tendsto (gaussianPDFReal 0 1) atTop (𝓝 0) := by
    have harg : Tendsto (fun x : ℝ ↦ -x ^ 2 / 2) atTop atBot := by
      rw [show (fun x : ℝ ↦ -x ^ 2 / 2) = fun x : ℝ ↦ -(x ^ 2 / 2) by ext x; ring]
      refine tendsto_neg_atTop_atBot.comp (tendsto_atTop_mono' atTop ?_ tendsto_id)
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx; dsimp; nlinarith
    have hexp := Real.tendsto_exp_atBot.comp harg
    have hmul : Tendsto (fun x : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2))
        atTop (𝓝 ((Real.sqrt (2 * Real.pi))⁻¹ * 0)) := tendsto_const_nhds.mul hexp
    rw [mul_zero] at hmul
    refine hmul.congr fun x ↦ ?_
    rw [TauCeti.Probability.gaussianPDFReal_zero_one]
    congr 2; ring
  have hsub : Tendsto (fun t : ℝ ↦ gaussianPDFReal 0 1 0 - gaussianPDFReal 0 1 t)
      atTop (𝓝 (gaussianPDFReal 0 1 0)) := by
    simpa using (tendsto_const_nhds (x := gaussianPDFReal 0 1 0)).sub hpdf_atTop
  have heq := tendsto_nhds_unique hlim (hsub.congr fun t ↦ (hintv t).symm)
  rw [heq, TauCeti.Probability.gaussianPDFReal_zero_one]
  simp

/-- Standard Gaussian first moment with a jump at $0$:
$\mathbb{E}[X(\mathbf{1}_{X > 0} a + \mathbf{1}_{X \le 0} b)] = (a - b) / \sqrt{2\pi}$. -/
public theorem integral_mul_if_pos_gaussianReal (a b : ℝ) :
    ∫ x : ℝ, x * (if 0 < x then a else b) ∂(gaussianReal 0 1) =
      (a - b) / Real.sqrt (2 * Real.pi) := by
  let g : ℝ → ℝ := fun x ↦ x * (if 0 < x then a else b)
  have hid_mem : MemLp (fun x : ℝ ↦ x) 2 (gaussianReal 0 1) :=
    memLp_id_gaussianReal' (μ := 0) (v := 1) 2 ENNReal.ofNat_ne_top
  have hg_meas : Measurable g :=
    measurable_id.mul (measurable_const.ite (measurableSet_Ioi (a := (0 : ℝ))) measurable_const)
  have hg_mem : MemLp g 2 (gaussianReal 0 1) := by
    refine hid_mem.of_le_mul (c := max |a| |b|) hg_meas.aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    dsimp only [g]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm |x|]
    split_ifs
    · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
    · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
  have hvol : Integrable (fun x ↦ gaussianPDFReal 0 1 x • g x) volume :=
    (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      one_ne_zero).1 (hg_mem.integrable one_le_two)
  have hid_vol : Integrable (fun x ↦ x * gaussianPDFReal 0 1 x) volume := by
    have h0 := (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      one_ne_zero).1 (hid_mem.integrable one_le_two)
    exact h0.congr (.of_forall fun x ↦ by simp [mul_comm])
  have hIic : ∫ x in Set.Iic (0 : ℝ), x * gaussianPDFReal 0 1 x =
      -(Real.sqrt (2 * Real.pi))⁻¹ := by
    have htot : ∫ x : ℝ, x * gaussianPDFReal 0 1 x = 0 := by
      have hcomm : (fun x : ℝ ↦ x * gaussianPDFReal 0 1 x) =
          fun x ↦ gaussianPDFReal 0 1 x • x := by ext x; simp [mul_comm]
      rw [hcomm, ← integral_gaussianReal_eq_integral_smul one_ne_zero]
      exact integral_id_gaussianReal
    have hsplit : ∫ x : ℝ, x * gaussianPDFReal 0 1 x =
        (∫ x in Set.Iic (0 : ℝ), x * gaussianPDFReal 0 1 x) +
          ∫ x in Set.Ioi (0 : ℝ), x * gaussianPDFReal 0 1 x := by
      rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
        setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
          hid_vol.integrableOn hid_vol.integrableOn]
    rw [htot, integral_Ioi_id_mul_gaussianPDFReal_zero] at hsplit
    linarith
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero, ← setIntegral_univ,
    ← Set.Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hvol.integrableOn hvol.integrableOn]
  have hL : ∫ x in Set.Iic (0 : ℝ), gaussianPDFReal 0 1 x • g x =
      -(b / Real.sqrt (2 * Real.pi)) := by
    have hcongr : ∫ x in Set.Iic (0 : ℝ), gaussianPDFReal 0 1 x • g x =
        ∫ x in Set.Iic (0 : ℝ), b * (x * gaussianPDFReal 0 1 x) :=
      setIntegral_congr_fun measurableSet_Iic fun x hx ↦ by
        simp only [g, smul_eq_mul, not_lt.mpr hx, ↓reduceIte]; ring
    rw [hcongr, integral_const_mul, hIic, div_eq_mul_inv]
    ring
  have hR : ∫ x in Set.Ioi (0 : ℝ), gaussianPDFReal 0 1 x • g x =
      a / Real.sqrt (2 * Real.pi) := by
    have hcongr : ∫ x in Set.Ioi (0 : ℝ), gaussianPDFReal 0 1 x • g x =
        ∫ x in Set.Ioi (0 : ℝ), a * (x * gaussianPDFReal 0 1 x) :=
      setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ by
        simp only [g, smul_eq_mul, ite_eq_left_iff.mpr fun h ↦ absurd hx h]; ring
    rw [hcongr, integral_const_mul, integral_Ioi_id_mul_gaussianPDFReal_zero, div_eq_mul_inv]
  rw [hL, hR]
  ring

/-- Non-dependent symmetric clipped optical waveform for parameter limits over $\kappa > 0$. -/
@[nolint defsWithUnderscore]
public def symmOptSig (pMin pMax κ x : ℝ) : ℝ :=
  if x ≤ -κ then pMin else if κ ≤ x then pMax else (pMax - pMin) / (2 * κ) * x + (pMax + pMin) / 2

/-- Equivalence between `symmOptSig` and `txOpticalSignal` when `κ > 0`. -/
public theorem symmOptSig_eq_txOpticalSignal {pMin pMax κ : ℝ} (hκ : 0 < κ) (x : ℝ) :
    symmOptSig pMin pMax κ x =
      txOpticalSignal pMin pMax (-κ) κ (by linarith) x := by
  rw [symmOptSig, txOpticalSignal_apply, ofdmClip_eq_ite, txScale_symm,
    txBias_symm pMin pMax hκ.ne']
  split_ifs <;> first | rfl | (exfalso; linarith) | (field_simp [hκ.ne']; ring)

/-- Dynamic-range containment `symmOptSig pMin pMax κ x ∈ [pMin, pMax]` for `κ > 0`. -/
public theorem symmOptSig_mem_Icc {pMin pMax κ : ℝ} (hp : pMin ≤ pMax) (hκ : 0 < κ) (x : ℝ) :
    symmOptSig pMin pMax κ x ∈ Set.Icc pMin pMax := by
  rw [symmOptSig_eq_txOpticalSignal hκ]
  exact txOpticalSignal_mem_Icc hp (by linarith : -κ < κ) x

/-- Pointwise hard-switching limit of `symmOptSig` as $\kappa \to 0^+$ for $x \neq 0$. -/
public theorem tendsto_symmOptSig_nhdsGT_zero (pMin pMax : ℝ) {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun κ ↦ symmOptSig pMin pMax κ x) (𝓝[>] 0)
      (𝓝 (if 0 < x then pMax else pMin)) := by
  rcases hx.lt_or_gt with hx_neg | hx_pos
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < -x)] with κ hκ
    simp only [symmOptSig]; split_ifs <;> first | rfl | linarith [hκ.2]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hx_pos] with κ hκ
    simp only [symmOptSig]; split_ifs <;> first | rfl | linarith [hκ.1, hκ.2]

/-- Pointwise unclipped bias limit of `symmOptSig` as $\kappa \to \infty$. -/
public theorem tendsto_symmOptSig_atTop (pMin pMax x : ℝ) :
    Tendsto (fun κ ↦ symmOptSig pMin pMax κ x) atTop (𝓝 ((pMin + pMax) / 2)) := by
  have hlin : Tendsto (fun κ : ℝ ↦ (pMax - pMin) / (2 * κ) * x + (pMax + pMin) / 2)
      atTop (𝓝 (0 * x + (pMax + pMin) / 2)) := by
    refine ((tendsto_const_nhds.div_atTop
      (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))).mul
      tendsto_const_nhds).add tendsto_const_nhds
  rw [zero_mul, zero_add, add_comm pMax pMin] at hlin
  refine hlin.congr' ?_
  filter_upwards [eventually_gt_atTop (|x| + 1)] with κ hκ
  have habs := abs_lt.mp (by linarith [abs_nonneg x] : |x| < κ)
  simp only [symmOptSig, add_comm pMax pMin]
  split_ifs <;> first | rfl | linarith [habs.1, habs.2]

/-- A standard normal random variable is almost surely nonzero. -/
public theorem ae_ne_zero_gaussianReal :
    ∀ᵐ x : ℝ ∂(gaussianReal 0 1), x ≠ 0 := by
  rw [ae_iff, show {x : ℝ | ¬ x ≠ 0} = ({0} : Set ℝ) by ext x; simp]
  exact (gaussianReal_absolutelyContinuous (μ := 0) (v := 1) one_ne_zero)
    Real.volume_singleton

/-- Lower bound on the Gaussian tail difference $Q(-\kappa) - Q(\kappa)$ via the quadratic
Taylor lower bound $\phi(x) \ge (2\pi)^{-1/2}(1 - x^2 / 2)$ on $[0, \kappa]$. -/
public theorem gaussianQ_symm_diff_ge {κ : ℝ} (hκ : 0 < κ) :
    2 / Real.sqrt (2 * Real.pi) * (κ - κ ^ 3 / 6) ≤ gaussianQ (-κ) - gaussianQ κ := by
  have hQdiff : gaussianQ (-κ) - gaussianQ κ =
      2 * ∫ x in (0 : ℝ)..κ, gaussianPDFReal 0 1 x := by
    have hsum := gaussianQ_add_gaussianQ_neg κ
    have hsplit : gaussianQ 0 =
        (∫ x in (0 : ℝ)..κ, gaussianPDFReal 0 1 x) + gaussianQ κ := by
      rw [← ProbabilityTheory.integral_Ioi_gaussianPDFReal_zero_one_eq_gaussianQ 0,
        ← ProbabilityTheory.integral_Ioi_gaussianPDFReal_zero_one_eq_gaussianQ κ,
        intervalIntegral.integral_of_le hκ.le]
      have hi : Integrable (gaussianPDFReal 0 1) volume := by
        have h0 := (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
          (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) one_ne_zero).1
          (integrable_const (μ := gaussianReal 0 1) (1 : ℝ))
        simpa using h0
      have hunion : Set.Ioc (0 : ℝ) κ ∪ Set.Ioi κ = Set.Ioi 0 := by
        ext x; simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioi]
        exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ hκ.trans h2),
          fun h0 ↦ le_or_gt x κ |>.imp (fun hle ↦ ⟨h0, hle⟩) id⟩
      rw [← hunion, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        hi.integrableOn hi.integrableOn]
    rw [gaussianQ_zero] at hsplit; linarith
  have hcont_pdf : Continuous (gaussianPDFReal 0 1) := by rw [gaussianPDFReal_def]; fun_prop
  have hint_poly : ∫ x in (0 : ℝ)..κ, (Real.sqrt (2 * Real.pi))⁻¹ * (1 - x ^ 2 / 2) =
      (Real.sqrt (2 * Real.pi))⁻¹ * (κ - κ ^ 3 / 6) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub intervalIntegrable_const
        (((continuous_pow 2).div_const 2).intervalIntegrable 0 κ),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
      intervalIntegral.integral_div, integral_pow, zero_pow (by norm_num), sub_zero]
    congr 1; ring
  have hint_le : (Real.sqrt (2 * Real.pi))⁻¹ * (κ - κ ^ 3 / 6) ≤
      ∫ x in (0 : ℝ)..κ, gaussianPDFReal 0 1 x := by
    rw [← hint_poly]
    have hcont_poly : Continuous (fun x : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * (1 - x ^ 2 / 2)) :=
      continuous_const.mul (continuous_const.sub ((continuous_pow 2).div_const 2))
    refine intervalIntegral.integral_mono_on hκ.le (hcont_poly.intervalIntegrable 0 κ)
      (hcont_pdf.intervalIntegrable 0 κ) fun x _ ↦ ?_
    rw [TauCeti.Probability.gaussianPDFReal_zero_one]
    have hexp := Real.add_one_le_exp (-x ^ 2 / 2)
    rw [show -(x ^ 2 / 2) = -x ^ 2 / 2 by ring]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [hQdiff, div_eq_mul_inv]
  linarith

/-- Linear-in-$\kappa$ variance reduction upper bound for normalized symmetric clipping
$\mathrm{clip}_{[-\kappa,\kappa]}(X)/\kappa$ under $X \sim \mathcal{N}(0, 1)$ when
$0 < \kappa \le 1/2$. -/
public theorem integral_ofdmClip_div_sq_le {κ : ℝ} (hκ : 0 < κ) (hκ_half : κ ≤ 1 / 2) :
    ∫ x, (ofdmClip (-κ) κ (by linarith : -κ ≤ κ) x / κ) ^ 2 ∂(gaussianReal 0 1) ≤
      1 - 7 / 12 * (Real.sqrt (2 * Real.pi))⁻¹ * κ := by
  have hκle : -κ ≤ κ := by linarith
  let hclip : ℝ → ℝ := fun x ↦ (ofdmClip (-κ) κ hκle x / κ) ^ 2
  have hclip_int : Integrable hclip (gaussianReal 0 1) := by
    refine (MemLp.of_bound ?_ 1 (.of_forall fun x ↦ ?_)).integrable one_le_two
    · simp_rw [hclip, ofdmClip_def]; fun_prop
    · have hc := ofdmClip_mem_Icc (-κ) κ hκle x
      rw [Real.norm_eq_abs, abs_pow, abs_div, abs_of_pos hκ]
      exact pow_le_one₀ (by positivity) ((div_le_one hκ).mpr (abs_le.mpr hc))
  let ind : ℝ → ℝ := Set.indicator (Set.Ioc 0 κ) (fun x ↦ 1 - (x / κ) ^ 2)
  have hind_int : Integrable ind (gaussianReal 0 1) := by
    refine (MemLp.of_bound ?_ 1 (.of_forall fun x ↦ ?_)).integrable one_le_two
    · exact ((continuous_const.sub ((continuous_id.div_const κ).pow 2)).measurable.indicator
        measurableSet_Ioc).aestronglyMeasurable
    · dsimp only [ind]; rw [Real.norm_eq_abs, Set.indicator_apply]; split_ifs with hx
      · have : 0 ≤ (x / κ) ^ 2 := sq_nonneg _
        have : (x / κ) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr
          (by rw [abs_div, abs_of_pos hx.1, abs_of_pos hκ, div_le_one hκ]; exact hx.2)
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · norm_num
  have hind_le : ∀ x, ind x ≤ 1 - hclip x := fun x ↦ by
    dsimp only [ind, hclip]; rw [Set.indicator_apply]; split_ifs with hx
    · rw [ofdmClip_of_mem_Icc hκle ⟨by linarith [hx.1], hx.2⟩]
    · have hc := ofdmClip_mem_Icc (-κ) κ hκle x
      have : (ofdmClip (-κ) κ hκle x / κ) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr
        (by rw [abs_div, abs_of_pos hκ, div_le_one hκ]; exact abs_le.mpr hc)
      linarith
  have hint_ge := integral_mono hind_int ((integrable_const (1 : ℝ)).sub hclip_int) hind_le
  rw [show (fun _ : ℝ ↦ (1 : ℝ)) - hclip = fun x ↦ 1 - hclip x from rfl] at hint_ge
  rw [integral_sub (integrable_const (1 : ℝ)) hclip_int, integral_const, probReal_univ,
    smul_eq_mul, one_mul] at hint_ge
  have hind_val : 7 / 12 * (Real.sqrt (2 * Real.pi))⁻¹ * κ ≤
      ∫ x, ind x ∂(gaussianReal 0 1) := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    have hcomm : (fun x ↦ gaussianPDFReal 0 1 x • ind x) =
        Set.indicator (Set.Ioc 0 κ) (fun x ↦ gaussianPDFReal 0 1 x * (1 - (x / κ) ^ 2)) := by
      ext x; dsimp only [ind]; rw [Set.indicator_apply, Set.indicator_apply]; split_ifs <;> simp
    rw [hcomm, MeasureTheory.integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le hκ.le]
    have hconst_int : ∫ x in (0 : ℝ)..κ,
        (Real.sqrt (2 * Real.pi))⁻¹ * (7 / 8) * (1 - (x / κ) ^ 2) =
        7 / 12 * (Real.sqrt (2 * Real.pi))⁻¹ * κ := by
      have hint_sq : IntervalIntegrable (fun x : ℝ ↦ (x / κ) ^ 2) volume 0 κ :=
        (by fun_prop : Continuous fun x : ℝ ↦ (x / κ) ^ 2).intervalIntegrable 0 κ
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub intervalIntegrable_const hint_sq,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
        show (fun x : ℝ ↦ (x / κ) ^ 2) = fun x : ℝ ↦ (κ ^ 2)⁻¹ * x ^ 2 by
          ext x; rw [div_pow, inv_mul_eq_div],
        intervalIntegral.integral_const_mul, integral_pow, zero_pow (by norm_num), sub_zero]
      field_simp [hκ.ne']
      ring
    rw [← hconst_int]
    have hcont_pdf : Continuous (gaussianPDFReal 0 1) := by rw [gaussianPDFReal_def]; fun_prop
    have hcont_l : Continuous
        (fun x : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * (7 / 8) * (1 - (x / κ) ^ 2)) :=
      continuous_const.mul (continuous_const.sub ((continuous_id.div_const κ).pow 2))
    have hcont_r : Continuous (fun x : ℝ ↦ gaussianPDFReal 0 1 x * (1 - (x / κ) ^ 2)) :=
      hcont_pdf.mul (continuous_const.sub ((continuous_id.div_const κ).pow 2))
    refine intervalIntegral.integral_mono_on hκ.le (hcont_l.intervalIntegrable 0 κ)
      (hcont_r.intervalIntegrable 0 κ) fun x hx ↦ ?_
    have hx1 : (x / κ) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr
      (by rw [abs_div, abs_of_nonneg hx.1, abs_of_pos hκ, div_le_one hκ]; exact hx.2)
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    rw [TauCeti.Probability.gaussianPDFReal_zero_one]
    have hexp : (7 / 8 : ℝ) ≤ Real.exp (-x ^ 2 / 2) := by
      have h1 : (7 / 8 : ℝ) ≤ Real.exp (-1 / 8 : ℝ) := by
        linarith [Real.add_one_le_exp (-1 / 8 : ℝ)]
      have h2 : (-1 / 8 : ℝ) ≤ -x ^ 2 / 2 := by nlinarith [hx.1, hx.2, hκ_half]
      exact h1.trans (Real.exp_le_exp.mpr h2)
    rw [show -(x ^ 2 / 2) = -x ^ 2 / 2 by ring]
    exact mul_le_mul_of_nonneg_left hexp (by positivity)
  linarith

end AveragePower

end Papers.arxiv_2206_02062

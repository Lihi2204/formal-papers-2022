module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vu-Duc Ngo, Thien Van Luong, Nguyen Cong Luong, Minh-Tuan Le, Thi Thanh Huyen Le, and
Xuan-Nam Tran, "Generalized BER of MCIK-OFDM with Imperfect CSI: Selection combining GD versus
ML receivers", arXiv:2207.14459 (v1, 2022), https://arxiv.org/abs/2207.14459.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.Distributions.ExponentialMax
public import PaperLib.Probability.Distributions.ExponentialThreshold
public import Papers.arxiv_2207_14459.BerFramework

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Basic

/-!
# SEP and Post-Combining ML Receiver Analysis for MCIK-OFDM-SC

This module formalizes the post-combining estimated channel gain distribution, order-statistics
derivation from complex Rayleigh fading branches, Lemma 1 (average $M$-ary PSK symbol error
probability), and the Section III-A maximum-likelihood (ML) average index error probability (IEP)
and BER analysis for MCIK-OFDM-SC under imperfect CSI from `arXiv:2207.14459v1`, using standard
Lean axioms.

## Main declarations

- Post-combining estimated channel gain law (Appendix A): `estGainMeasure`, `cdfEstGain`,
  `pdfEstGain`, `mgfEstGain`, `isProbabilityMeasure_estGainMeasure`, `cdf_estGainMeasure`,
  `exponentialMaxPDFReal_estGain_eq_pdfEstGain`, `mgf_id_estGainMeasure`,
  `HasLaw.mgf_estGainMeasure`, `integral_exp_mul_pdfEstGain_Ioi`.
- Rayleigh SC branch derivations: `hasLaw_scEstGain_of_iIndepFun_properComplexGaussian`,
  `mgf_scEstGain_of_iIndepFun_properComplexGaussian`,
  `hasLaw_scEstGain_orderStatistic_of_iIndepFun_properComplexGaussian`,
  `hasLaw_normSq_scChannelEstimate_of_iIndepFun_properComplexGaussian`,
  `hasLaw_scEstGain_of_iIndepFun_complexGaussian`,
  `mgf_scEstGain_of_iIndepFun_complexGaussian`.
- Lemma 1 and Appendix A (average SEP): `instSepMpsk`, `avgSepMpsk_eq_mgfEstGain`,
  `lemma1_integral_instSepMpsk_eq_avgSepMpsk`, `integral_instSepMpsk_mul_pdfEstGain_Ioi`.
- Section III-A ML IEP and BER: `instIepMlPair`, `instIepMl`, `mgfEstGainSum`,
  `mgfEstGainSum_eq_div_prod_sq`, `IndepFun.mgf_add_estGainMeasure`,
  `avgIepMl_eq_mgfEstGainSum`, `integral_instIepMlPair_eq`,
  `integral_instIepMl_eq_avgIepMl`, `avgIepMl_one_antenna`,
  `berMl_eq_integral_generalBerApprox`, `exists_sepMl_channel_witness`.

## Source correspondence

- Appendix A (`MCIK_SC.tex`, lines 898–922): `instSepMpsk`, `pdfEstGain`
  and `exponentialMaxPDFReal_estGain_eq_pdfEstGain`, `mgfEstGain`,
  `mgf_id_estGainMeasure`, `HasLaw.mgf_estGainMeasure`, and `integral_exp_mul_pdfEstGain_Ioi`,
  and `lemma1_integral_instSepMpsk_eq_avgSepMpsk`.
- Section III, Lemma 1 (`MCIK_SC.tex`, lines 394–406): `avgSepMpsk_eq_mgfEstGain`,
  `lemma1_integral_instSepMpsk_eq_avgSepMpsk`.
- Section III-A (`MCIK_SC.tex`, lines 408–450): `instIepMlPair`, `instIepMl`,
  `mgfEstGainSum`, `IndepFun.mgf_add_estGainMeasure`, `integral_instIepMl_eq_avgIepMl`,
  `avgIepMl_one_antenna` (line 431), and
  `berMl_eq_integral_generalBerApprox`.

## Formalization Notes

None.
-/

open MeasureTheory ProbabilityTheory
open scoped ComplexOrder

public section

namespace Papers.arxiv_2207_14459

/-! ### Appendix A: Post-Combining Estimated Channel Gain Law and MGF -/

/-- Distribution of the post-combining SC estimated channel gain
$\hat{\nu}_\alpha = \max_{1 \le l \le L} |\hat{h}_l(\alpha)|^2$ for $L$ receive antennas and CSI
error variance $\epsilon^2 < 1$, namely the maximum of $L$ independent exponential variables of
rate $1 / (1 - \epsilon^2)$ (mean $a = 1 - \epsilon^2$). -/
noncomputable def estGainMeasure (L : ℕ) (epsSq : ℝ) : Measure ℝ :=
  ProbabilityTheory.exponentialMaxMeasure L (1 / (1 - epsSq))

/-- Definitional expansion of `estGainMeasure`. -/
theorem estGainMeasure_def (L : ℕ) (epsSq : ℝ) :
    estGainMeasure L epsSq = ProbabilityTheory.exponentialMaxMeasure L (1 / (1 - epsSq)) := by rfl

/-- Cumulative distribution function $F_{\hat{\nu}}(x) = (1 - e^{-x/a})^L$ of the post-combining
estimated channel gain on $[0, \infty)$, with $a = 1 - \epsilon^2$. -/
noncomputable def cdfEstGain (L : ℕ) (a x : ℝ) : ℝ :=
  (1 - Real.exp (-x / a)) ^ L

/-- Definitional expansion of `cdfEstGain`. -/
theorem cdfEstGain_def (L : ℕ) (a x : ℝ) :
    cdfEstGain L a x = (1 - Real.exp (-x / a)) ^ L := by rfl

/-- Probability density function $f_{\hat{\nu}}(x) = \frac{L}{a} e^{-x/a} (1 - e^{-x/a})^{L-1}$
of the post-combining estimated channel gain on $(0, \infty)$, with $a = 1 - \epsilon^2$. -/
noncomputable def pdfEstGain (L : ℕ) (a x : ℝ) : ℝ :=
  ((L : ℝ) / a) * Real.exp (-x / a) * (1 - Real.exp (-x / a)) ^ (L - 1)

/-- Definitional expansion of `pdfEstGain`. -/
theorem pdfEstGain_def (L : ℕ) (a x : ℝ) :
    pdfEstGain L a x = ((L : ℝ) / a) * Real.exp (-x / a) * (1 - Real.exp (-x / a)) ^ (L - 1) := by
  rfl

/-- Closed-form moment generating function
$\mathcal{M}_{\hat{\nu}}(t) = L! / \prod_{l = 1}^{L} (l - a t)$ of the post-combining estimated
channel gain with scale $a = 1 - \epsilon^2$. -/
noncomputable def mgfEstGain (L : ℕ) (a t : ℝ) : ℝ :=
  (Nat.factorial L : ℝ) / ∏ l ∈ Finset.Icc 1 L, ((l : ℝ) - a * t)

/-- Definitional expansion of `mgfEstGain`. -/
theorem mgfEstGain_def (L : ℕ) (a t : ℝ) :
    mgfEstGain L a t = (Nat.factorial L : ℝ) / ∏ l ∈ Finset.Icc 1 L, ((l : ℝ) - a * t) := by rfl

/-- Single-antenna specialization of the estimated channel gain MGF:
$\mathcal{M}_{\hat{\nu}}(t) = 1 / (1 - a t)$ for $L = 1$. -/
@[simp, grind =]
theorem mgfEstGain_one (a t : ℝ) : mgfEstGain 1 a t = 1 / (1 - a * t) := by
  simp [mgfEstGain_def]

/-- Evaluating `mgfEstGain` at $t = 0$ yields $1$ for every $L$. -/
@[simp, grind =]
theorem mgfEstGain_zero_right (L : ℕ) (a : ℝ) : mgfEstGain L a 0 = 1 := by
  rw [mgfEstGain_def]
  have hprod : ∏ l ∈ Finset.Icc 1 L, ((l : ℝ) - a * 0) = (Nat.factorial L : ℝ) := by
    induction L with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_Icc_succ_top (Nat.succ_pos k), ih, Nat.factorial_succ, Nat.cast_mul]
      ring
  rw [hprod]
  exact div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero L))

/-- For $L \ge 1$ and $\epsilon^2 < 1$, `estGainMeasure L epsSq` is a probability measure. -/
theorem isProbabilityMeasure_estGainMeasure {L : ℕ} (hL : 1 ≤ L) {epsSq : ℝ} (heps1 : epsSq < 1) :
    IsProbabilityMeasure (estGainMeasure L epsSq) := by
  rw [estGainMeasure_def]
  exact isProbabilityMeasure_exponentialMaxMeasure hL (one_div_pos.mpr (sub_pos.mpr heps1))

/-- The cumulative distribution function of `estGainMeasure L epsSq` equals
`cdfEstGain L (1 - epsSq)` on $[0, \infty)$ and $0$ on $(-\infty, 0)$. -/
theorem cdf_estGainMeasure {L : ℕ} (hL : 1 ≤ L) {epsSq : ℝ} (heps1 : epsSq < 1) (x : ℝ) :
    cdf (estGainMeasure L epsSq) x = if 0 ≤ x then cdfEstGain L (1 - epsSq) x else 0 := by
  rw [estGainMeasure_def, cdf_exponentialMaxMeasure hL (one_div_pos.mpr (sub_pos.mpr heps1)) x]
  split_ifs
  · rw [cdfEstGain_def]
    congr 3
    ring
  · rfl

/-- On $(0, \infty)$, the real density `exponentialMaxPDFReal L (1 / (1 - epsSq))` coincides with
the paper's post-combining density `pdfEstGain L (1 - epsSq)`. -/
theorem exponentialMaxPDFReal_estGain_eq_pdfEstGain (L : ℕ) {epsSq x : ℝ} (hx : 0 < x) :
    ProbabilityTheory.exponentialMaxPDFReal L (1 / (1 - epsSq)) x =
      pdfEstGain L (1 - epsSq) x := by
  rw [exponentialMaxPDFReal_of_pos hx, pdfEstGain_def]
  have hexp : -(1 / (1 - epsSq) * x) = -x / (1 - epsSq) := by ring
  rw [hexp, mul_one_div]

private lemma lt_one_div_of_mul_lt_one {epsSq t : ℝ} (heps1 : epsSq < 1)
    (ht : (1 - epsSq) * t < 1) : t < 1 / (1 - epsSq) := by
  have ha : 0 < 1 - epsSq := sub_pos.mpr heps1
  exact (lt_div_iff₀ ha).mpr (by linarith)

/-- For $\epsilon^2 < 1$ and $(1 - \epsilon^2) t < 1$, `x ↦ exp (t * x)` is integrable with
respect to `estGainMeasure L epsSq`. -/
theorem integrable_exp_mul_estGainMeasure {L : ℕ} {epsSq t : ℝ} (heps1 : epsSq < 1)
    (ht : (1 - epsSq) * t < 1) :
    Integrable (fun x : ℝ ↦ Real.exp (t * x)) (estGainMeasure L epsSq) := by
  rw [estGainMeasure_def]
  exact integrable_exp_mul_exponentialMaxMeasure
    (one_div_pos.mpr (sub_pos.mpr heps1)) (lt_one_div_of_mul_lt_one heps1 ht)

/-- For any random variable `Y` with law `estGainMeasure L epsSq`, `ω ↦ exp (t * Y ω)` is
integrable whenever $\epsilon^2 < 1$ and $(1 - \epsilon^2) t < 1$. -/
theorem HasLaw.integrable_exp_mul_estGainMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℕ} {epsSq t : ℝ} (heps1 : epsSq < 1) (ht : (1 - epsSq) * t < 1) {Y : Ω → ℝ}
    (hY : HasLaw Y (estGainMeasure L epsSq) P) :
    Integrable (fun ω ↦ Real.exp (t * Y ω)) P := by
  have hint : Integrable (fun x : ℝ ↦ Real.exp (t * x)) (P.map Y) := by
    rw [hY.map_eq, estGainMeasure_def]
    exact integrable_exp_mul_exponentialMaxMeasure
      (one_div_pos.mpr (sub_pos.mpr heps1)) (lt_one_div_of_mul_lt_one heps1 ht)
  exact (integrable_map_measure hint.aestronglyMeasurable hY.aemeasurable).mp hint

/-- Exact moment generating function of `estGainMeasure L epsSq` for $L \ge 1$, $\epsilon^2 < 1$,
and $(1 - \epsilon^2) t < 1$. -/
theorem mgf_id_estGainMeasure {L : ℕ} (hL : 1 ≤ L) {epsSq t : ℝ} (heps1 : epsSq < 1)
    (ht : (1 - epsSq) * t < 1) :
    ProbabilityTheory.mgf id (estGainMeasure L epsSq) t = mgfEstGain L (1 - epsSq) t := by
  rw [estGainMeasure_def,
    mgf_id_exponentialMaxMeasure hL (one_div_pos.mpr (sub_pos.mpr heps1))
      (lt_one_div_of_mul_lt_one heps1 ht),
    mgfEstGain_def]
  congr 1
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  rw [one_div, div_inv_eq_mul, mul_comm]

/-- Exact moment generating function of any random variable with law `estGainMeasure L epsSq` for
$L \ge 1$, $\epsilon^2 < 1$, and $(1 - \epsilon^2) t < 1$. -/
theorem HasLaw.mgf_estGainMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℕ} (hL : 1 ≤ L) {epsSq t : ℝ} (heps1 : epsSq < 1) (ht : (1 - epsSq) * t < 1)
    {Y : Ω → ℝ} (hY : HasLaw Y (estGainMeasure L epsSq) P) :
    ProbabilityTheory.mgf Y P t = mgfEstGain L (1 - epsSq) t := by
  have hmap : ProbabilityTheory.mgf Y P = ProbabilityTheory.mgf id (estGainMeasure L epsSq) := by
    rw [← hY.map_eq, mgf_id_map hY.aemeasurable]
  rw [congrFun hmap t, mgf_id_estGainMeasure hL heps1 ht]

/-- Explicit Laplace-transform integral identity for the post-combining estimated channel gain
density `pdfEstGain` on $(0, \infty)$. -/
theorem integral_exp_mul_pdfEstGain_Ioi {L : ℕ} (hL : 1 ≤ L) {epsSq t : ℝ} (heps1 : epsSq < 1)
    (ht : (1 - epsSq) * t < 1) :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (t * x) * pdfEstGain L (1 - epsSq) x =
      mgfEstGain L (1 - epsSq) t := by
  rw [← mgf_id_estGainMeasure hL heps1 ht, mgf, estGainMeasure_def,
    integral_exponentialMaxMeasure_eq_Ioi (one_div_pos.mpr (sub_pos.mpr heps1))]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  rw [exponentialMaxPDFReal_estGain_eq_pdfEstGain L hx, id_eq, mul_comm]

/-! ### Rayleigh Selection-Combining Derivation from Complex Gaussian Branches -/

private lemma posSemidef_scalar_one_fin1 {a : ℝ} (ha : 0 < a) :
    (((a : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))).PosSemidef := by
  have hdiag : ((a : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) =
      Matrix.diagonal (fun _ : Fin 1 ↦ (a : ℂ)) := by
    ext i j
    fin_cases i
    fin_cases j
    simp
  rw [hdiag, Matrix.posSemidef_diagonal_iff]
  intro i
  exact Complex.zero_le_real.mpr ha.le

private lemma hasLaw_normSq_branch_properComplexGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {epsSq : ℝ} (heps1 : epsSq < 1) {Z : Ω → Fin 1 → ℂ}
    (hZ : HasLaw Z
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (((1 - epsSq : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))) P) :
    HasLaw (fun ω ↦ Complex.normSq (Z ω 0)) (expMeasure (1 / (1 - epsSq))) P := by
  have ha : 0 < 1 - epsSq := sub_pos.mpr heps1
  have hC : (((1 - epsSq : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)).PosSemidef :=
    posSemidef_scalar_one_fin1 ha
  have hdiag : ((((1 - epsSq : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0 0).re = 1 - epsSq := by
    simp
  have hnorm : HasLaw (fun ω ↦ ‖Z ω 0‖ ^ 2) (expMeasure (1 - epsSq)⁻¹) P := by
    simpa [hdiag] using hasLaw_normSq_properComplexGaussian hZ hC 0 (by simpa [hdiag] using ha)
  rw [← one_div] at hnorm
  refine hnorm.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  exact Complex.normSq_eq_norm_sq (Z ω 0)

/-- Given $L \ge 1$ mutually independent centered proper complex Gaussian receive branches of
variance $1 - \epsilon^2 > 0$, the SC-selected estimated channel gain power
$\max_{l} |\hat{h}_l|^2$ has distribution `estGainMeasure L epsSq`. -/
theorem hasLaw_scEstGain_of_iIndepFun_properComplexGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {L : ℕ} [NeZero L] {epsSq : ℝ} (heps1 : epsSq < 1)
    {hHat : Fin L → Ω → Fin 1 → ℂ} (hindep : iIndepFun hHat P)
    (hlaw : ∀ l, HasLaw (hHat l)
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (((1 - epsSq : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))) P) :
    HasLaw
      (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun l ↦ Complex.normSq (hHat l ω 0)))
      (estGainMeasure L epsSq) P := by
  have hmeas_g : Measurable (fun z : Fin 1 → ℂ ↦ Complex.normSq (z 0)) := by
    have h1 : Measurable (fun z : Fin 1 → ℂ ↦ z 0) := measurable_pi_apply 0
    exact Complex.continuous_normSq.measurable.comp h1
  have hindep_sq : iIndepFun (fun l ω ↦ Complex.normSq (hHat l ω 0)) P :=
    hindep.comp (fun _ z ↦ Complex.normSq (z 0)) (fun _ ↦ hmeas_g)
  have hlaw_sq : ∀ l, HasLaw (fun ω ↦ Complex.normSq (hHat l ω 0))
      (expMeasure (1 / (1 - epsSq))) P :=
    fun l ↦ hasLaw_normSq_branch_properComplexGaussian heps1 (hlaw l)
  rw [estGainMeasure_def]
  exact hindep_sq.hasLaw_sup'_expMeasure (one_div_pos.mpr (sub_pos.mpr heps1)) hlaw_sq

/-- Exact MGF of the SC-selected estimated channel gain power derived from $L \ge 1$ independent
centered proper complex Gaussian receive branches of variance $1 - \epsilon^2$. -/
theorem mgf_scEstGain_of_iIndepFun_properComplexGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {L : ℕ} [NeZero L] {epsSq t : ℝ} (heps1 : epsSq < 1)
    (ht : (1 - epsSq) * t < 1) {hHat : Fin L → Ω → Fin 1 → ℂ} (hindep : iIndepFun hHat P)
    (hlaw : ∀ l, HasLaw (hHat l)
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (((1 - epsSq : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))) P) :
    ProbabilityTheory.mgf
      (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun l ↦ Complex.normSq (hHat l ω 0))) P t =
      mgfEstGain L (1 - epsSq) t :=
  HasLaw.mgf_estGainMeasure (Nat.one_le_iff_ne_zero.mpr (NeZero.ne L)) heps1 ht
    (hasLaw_scEstGain_of_iIndepFun_properComplexGaussian heps1 hindep hlaw)

/-- Order-statistic formulation of the SC-selected estimated channel gain law using
`TauCeti.orderStatistic (Fin.last L)` for $L + 1$ independent centered proper complex Gaussian
receive branches. -/
theorem hasLaw_scEstGain_orderStatistic_of_iIndepFun_properComplexGaussian {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {L : ℕ} {epsSq : ℝ} (heps1 : epsSq < 1)
    {hHat : Fin (L + 1) → Ω → Fin 1 → ℂ} (hindep : iIndepFun hHat P)
    (hlaw : ∀ l, HasLaw (hHat l)
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (((1 - epsSq : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))) P) :
    HasLaw
      (fun ω ↦ TauCeti.orderStatistic (Fin.last L) (fun l ↦ Complex.normSq (hHat l ω 0)))
      (estGainMeasure (L + 1) epsSq) P := by
  have hmeas_g : Measurable (fun z : Fin 1 → ℂ ↦ Complex.normSq (z 0)) :=
    Complex.continuous_normSq.measurable.comp (measurable_pi_apply 0)
  have hindep_sq : iIndepFun (fun l ω ↦ Complex.normSq (hHat l ω 0)) P :=
    hindep.comp (fun _ z ↦ Complex.normSq (z 0)) (fun _ ↦ hmeas_g)
  have hlaw_sq : ∀ l, HasLaw (fun ω ↦ Complex.normSq (hHat l ω 0))
      (expMeasure (1 / (1 - epsSq))) P :=
    fun l ↦ hasLaw_normSq_branch_properComplexGaussian heps1 (hlaw l)
  rw [estGainMeasure_def]
  exact hindep_sq.hasLaw_orderStatistic_last_expMeasure
    (one_div_pos.mpr (sub_pos.mpr heps1)) hlaw_sq

/-- Direct connection to `scChannelEstimate`: the squared magnitude of the SC-selected branch
channel estimate has distribution `estGainMeasure L epsSq`. -/
theorem hasLaw_normSq_scChannelEstimate_of_iIndepFun_properComplexGaussian {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {L : ℕ} [NeZero L] {epsSq : ℝ} (heps1 : epsSq < 1)
    {hHat : Fin L → Ω → Fin 1 → ℂ} (hindep : iIndepFun hHat P)
    (hlaw : ∀ l, HasLaw (hHat l)
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (((1 - epsSq : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))) P) :
    HasLaw (fun ω ↦ Complex.normSq (scChannelEstimate (fun l ↦ hHat l ω) 0))
      (estGainMeasure L epsSq) P := by
  refine (hasLaw_scEstGain_of_iIndepFun_properComplexGaussian heps1 hindep hlaw).congr
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [scChannelEstimate_apply]
  exact normSq_scSelectedBranch_eq_sup' (fun l ↦ hHat l ω) 0

/-- Given $L \ge 1$ mutually independent complex Gaussian receive branches `hHat : Fin L → Ω → ℂ`
whose real and imaginary parts are independent $\mathcal{N}(0, (1 - \epsilon^2) / 2)$ random
variables, the SC-selected estimated channel gain power $\max_l |\hat{h}_l|^2$ has law
`estGainMeasure L epsSq`. -/
theorem hasLaw_scEstGain_of_iIndepFun_complexGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {L : ℕ} [NeZero L] {epsSq : ℝ} (heps1 : epsSq < 1)
    {hHat : Fin L → Ω → ℂ} (hindep : iIndepFun hHat P)
    (hind_ri : ∀ l, IndepFun (fun ω ↦ (hHat l ω).re) (fun ω ↦ (hHat l ω).im) P)
    (hre : ∀ l, HasLaw (fun ω ↦ (hHat l ω).re) (gaussianReal 0 ((1 - epsSq) / 2).toNNReal) P)
    (him : ∀ l, HasLaw (fun ω ↦ (hHat l ω).im) (gaussianReal 0 ((1 - epsSq) / 2).toNNReal) P) :
    HasLaw
      (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun l ↦ Complex.normSq (hHat l ω)))
      (estGainMeasure L epsSq) P := by
  have hindep_sq : iIndepFun (fun l ω ↦ Complex.normSq (hHat l ω)) P :=
    hindep.comp (fun _ z ↦ Complex.normSq z) (fun _ ↦ Complex.continuous_normSq.measurable)
  have hlaw_sq : ∀ l, HasLaw (fun ω ↦ Complex.normSq (hHat l ω))
      (expMeasure (1 / (1 - epsSq))) P := by
    intro l
    have hnorm := hasLaw_normSq_complexGaussian (sub_pos.mpr heps1) (hind_ri l) (hre l) (him l)
    rw [← one_div] at hnorm
    exact hnorm.congr (Filter.Eventually.of_forall fun ω ↦
      Complex.normSq_eq_norm_sq (hHat l ω))
  rw [estGainMeasure_def]
  exact hindep_sq.hasLaw_sup'_expMeasure (one_div_pos.mpr (sub_pos.mpr heps1)) hlaw_sq

/-- Exact MGF of the SC-selected estimated channel gain power derived from $L \ge 1$ independent
complex Gaussian branches with independent real and imaginary $\mathcal{N}(0, (1 - \epsilon^2)/2)$
components. -/
theorem mgf_scEstGain_of_iIndepFun_complexGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {L : ℕ} [NeZero L] {epsSq t : ℝ} (heps1 : epsSq < 1)
    (ht : (1 - epsSq) * t < 1) {hHat : Fin L → Ω → ℂ} (hindep : iIndepFun hHat P)
    (hind_ri : ∀ l, IndepFun (fun ω ↦ (hHat l ω).re) (fun ω ↦ (hHat l ω).im) P)
    (hre : ∀ l, HasLaw (fun ω ↦ (hHat l ω).re) (gaussianReal 0 ((1 - epsSq) / 2).toNNReal) P)
    (him : ∀ l, HasLaw (fun ω ↦ (hHat l ω).im) (gaussianReal 0 ((1 - epsSq) / 2).toNNReal) P) :
    ProbabilityTheory.mgf
      (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun l ↦ Complex.normSq (hHat l ω))) P t =
      mgfEstGain L (1 - epsSq) t :=
  HasLaw.mgf_estGainMeasure (Nat.one_le_iff_ne_zero.mpr (NeZero.ne L)) heps1 ht
    (hasLaw_scEstGain_of_iIndepFun_complexGaussian heps1 hindep hind_ri hre him)

/-! ### Lemma 1 and Appendix A: Instantaneous and Average $M$-ary PSK SEP -/

/-- Instantaneous $M$-ary PSK symbol error probability approximation per active subcarrier as a
function of the post-combining estimated channel gain $\hat{\nu}_\alpha$:
$P_M(\alpha) = \frac{\xi}{12} [e^{-\rho \bar{\gamma} \hat{\nu}_\alpha /
(1 + \epsilon^2 \bar{\gamma})} + 3 e^{-4 \rho \bar{\gamma} \hat{\nu}_\alpha /
(3 (1 + \epsilon^2 \bar{\gamma}))}]$. -/
noncomputable def instSepMpsk (M : ℕ) (epsSq gammaBar nuHat : ℝ) : ℝ :=
  (xiParam M / 12) *
    (Real.exp (-(rhoParam M * gammaBar * nuHat / (1 + epsSq * gammaBar))) +
      3 * Real.exp (-(4 * rhoParam M * gammaBar * nuHat / (3 * (1 + epsSq * gammaBar)))))

/-- Definitional expansion of `instSepMpsk`. -/
theorem instSepMpsk_def (M : ℕ) (epsSq gammaBar nuHat : ℝ) :
    instSepMpsk M epsSq gammaBar nuHat =
      (xiParam M / 12) *
        (Real.exp (-(rhoParam M * gammaBar * nuHat / (1 + epsSq * gammaBar))) +
          3 * Real.exp
            (-(4 * rhoParam M * gammaBar * nuHat / (3 * (1 + epsSq * gammaBar))))) := by rfl

/-- Expression of the closed-form average $M$-ary PSK SEP `avgSepMpsk` directly in terms of
`mgfEstGain`. -/
theorem avgSepMpsk_eq_mgfEstGain (M L : ℕ) (epsSq gammaBar : ℝ) :
    avgSepMpsk M L epsSq gammaBar =
      (xiParam M / 12) *
        (mgfEstGain L (1 - epsSq) (-(rhoParam M * gammaBar / (1 + epsSq * gammaBar))) +
          3 * mgfEstGain L (1 - epsSq)
            (-(4 * rhoParam M * gammaBar / (3 * (1 + epsSq * gammaBar))))) := by
  rw [avgSepMpsk_def, mgfEstGain_def, mgfEstGain_def, mul_div_assoc (3 : ℝ)]
  congr 1
  congr 1
  · congr 1
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    ring
  · congr 2
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    ring

/-- Averaging the instantaneous $M$-ary PSK SEP `instSepMpsk` over any probability space where
`nuHat` has post-combining SC law `estGainMeasure L epsSq` yields the closed-form average SEP
`avgSepMpsk M L epsSq gammaBar`. -/
theorem lemma1_integral_instSepMpsk_eq_avgSepMpsk {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M L : ℕ} (hL : 1 ≤ L) {epsSq gammaBar : ℝ} (heps0 : 0 ≤ epsSq) (heps1 : epsSq < 1)
    (hg : 0 ≤ gammaBar) {nuHat : Ω → ℝ} (hnu : HasLaw nuHat (estGainMeasure L epsSq) P) :
    ∫ ω, instSepMpsk M epsSq gammaBar (nuHat ω) ∂P = avgSepMpsk M L epsSq gammaBar := by
  set t1 : ℝ := -(rhoParam M * gammaBar / (1 + epsSq * gammaBar))
  set t2 : ℝ := -(4 * rhoParam M * gammaBar / (3 * (1 + epsSq * gammaBar)))
  have hrho : 0 ≤ rhoParam M := by rw [rhoParam_def]; positivity
  have hden : 0 < 1 + epsSq * gammaBar := by nlinarith
  have ha : 0 < 1 - epsSq := sub_pos.mpr heps1
  have ht1 : (1 - epsSq) * t1 < 1 := by
    have hle : t1 ≤ 0 := neg_nonpos.mpr (div_nonneg (mul_nonneg hrho hg) hden.le)
    nlinarith
  have ht2 : (1 - epsSq) * t2 < 1 := by
    have hle : t2 ≤ 0 := neg_nonpos.mpr (div_nonneg (by positivity) (by positivity))
    nlinarith
  have hint1 : Integrable (fun ω ↦ Real.exp (t1 * nuHat ω)) P :=
    HasLaw.integrable_exp_mul_estGainMeasure heps1 ht1 hnu
  have hint2 : Integrable (fun ω ↦ Real.exp (t2 * nuHat ω)) P :=
    HasLaw.integrable_exp_mul_estGainMeasure heps1 ht2 hnu
  have hfun : (fun ω ↦ instSepMpsk M epsSq gammaBar (nuHat ω)) =
      fun ω ↦ (xiParam M / 12) * (Real.exp (t1 * nuHat ω) + 3 * Real.exp (t2 * nuHat ω)) := by
    funext ω
    rw [instSepMpsk_def]
    congr 2
    · congr 1; dsimp only [t1]; ring
    · congr 2; dsimp only [t2]; ring
  rw [hfun, integral_const_mul, integral_add hint1 (hint2.const_mul 3), integral_const_mul]
  change (xiParam M / 12) *
      (ProbabilityTheory.mgf nuHat P t1 + 3 * ProbabilityTheory.mgf nuHat P t2) =
    avgSepMpsk M L epsSq gammaBar
  rw [HasLaw.mgf_estGainMeasure hL heps1 ht1 hnu, HasLaw.mgf_estGainMeasure hL heps1 ht2 hnu,
    avgSepMpsk_eq_mgfEstGain]

/-- Density-integral form of Lemma 1 on $(0, \infty)$ against `pdfEstGain L (1 - epsSq)`. -/
theorem integral_instSepMpsk_mul_pdfEstGain_Ioi {M L : ℕ} (hL : 1 ≤ L) {epsSq gammaBar : ℝ}
    (heps0 : 0 ≤ epsSq) (heps1 : epsSq < 1) (hg : 0 ≤ gammaBar) :
    ∫ x in Set.Ioi (0 : ℝ), instSepMpsk M epsSq gammaBar x * pdfEstGain L (1 - epsSq) x =
      avgSepMpsk M L epsSq gammaBar := by
  have hid : HasLaw (id : ℝ → ℝ) (estGainMeasure L epsSq) (estGainMeasure L epsSq) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have h := lemma1_integral_instSepMpsk_eq_avgSepMpsk (M := M) hL heps0 heps1 hg hid
  rw [← h, estGainMeasure_def,
    integral_exponentialMaxMeasure_eq_Ioi (one_div_pos.mpr (sub_pos.mpr heps1))]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  rw [exponentialMaxPDFReal_estGain_eq_pdfEstGain L hx, id_eq, mul_comm]

/-! ### Section III-A: Post-Combining ML Index Error Probability and BER -/

/-- Pairwise instantaneous ML index error probability term for an active subcarrier with estimated
gain `nuHat1` and an inactive subcarrier with estimated gain `nuHat2`. -/
noncomputable def instIepMlPair (epsSq gammaBar nuHat1 nuHat2 : ℝ) : ℝ :=
  (1 / 12) * Real.exp (-(gammaBar * (nuHat1 + nuHat2) / (4 + 2 * gammaBar * epsSq))) +
    (1 / 4) * Real.exp (-(2 * gammaBar * (nuHat1 + nuHat2) / (6 + 3 * gammaBar * epsSq)))

/-- Definitional expansion of `instIepMlPair`. -/
theorem instIepMlPair_def (epsSq gammaBar nuHat1 nuHat2 : ℝ) :
    instIepMlPair epsSq gammaBar nuHat1 nuHat2 =
      (1 / 12) * Real.exp (-(gammaBar * (nuHat1 + nuHat2) / (4 + 2 * gammaBar * epsSq))) +
        (1 / 4) * Real.exp
          (-(2 * gammaBar * (nuHat1 + nuHat2) / (6 + 3 * gammaBar * epsSq))) := by rfl

/-- Instantaneous ML index error probability $P_{I_1}$ summed over all subcarriers $\alpha$ and
$N - K$ candidate inactive subcarriers $\tilde{\alpha} \in \mathrm{inactive}(\alpha)$. -/
noncomputable def instIepMl {N : ℕ} (K : ℕ) (epsSq gammaBar : ℝ) (nuHat : Fin N → ℝ)
    (inactive : Fin N → Finset (Fin N)) : ℝ :=
  ((K : ℝ) / (N : ℝ)) *
    ∑ a : Fin N, ∑ b ∈ inactive a, instIepMlPair epsSq gammaBar (nuHat a) (nuHat b)

/-- Definitional expansion of `instIepMl`. -/
theorem instIepMl_def {N : ℕ} (K : ℕ) (epsSq gammaBar : ℝ) (nuHat : Fin N → ℝ)
    (inactive : Fin N → Finset (Fin N)) :
    instIepMl K epsSq gammaBar nuHat inactive =
      ((K : ℝ) / (N : ℝ)) *
        ∑ a : Fin N, ∑ b ∈ inactive a, instIepMlPair epsSq gammaBar (nuHat a) (nuHat b) := by rfl

/-- Moment generating function $\mathcal{M}_{\hat{\nu}_\Sigma}(s) = \mathcal{M}_{\hat{\nu}}^2(s)$
of the sum $\hat{\nu}_\Sigma = \hat{\nu}_\alpha + \hat{\nu}_{\tilde{\alpha}}$ of two independent
identically distributed SC estimated channel gains. -/
noncomputable def mgfEstGainSum (L : ℕ) (a s : ℝ) : ℝ := mgfEstGain L a s ^ 2

/-- Definitional expansion of `mgfEstGainSum`. -/
theorem mgfEstGainSum_def (L : ℕ) (a s : ℝ) : mgfEstGainSum L a s = mgfEstGain L a s ^ 2 := by rfl

/-- Explicit product formula for `mgfEstGainSum`. -/
theorem mgfEstGainSum_eq_div_prod_sq (L : ℕ) (a s : ℝ) :
    mgfEstGainSum L a s =
      ((Nat.factorial L : ℝ) ^ 2) / ∏ l ∈ Finset.Icc 1 L, ((l : ℝ) - a * s) ^ 2 := by
  rw [mgfEstGainSum_def, mgfEstGain_def, div_pow, Finset.prod_pow]

/-- The MGF of the sum of two independent random variables each having law `estGainMeasure L epsSq`
equals `mgfEstGainSum L (1 - epsSq) s` whenever $L \ge 1$, $\epsilon^2 < 1$, and
$(1 - \epsilon^2) s < 1$. -/
theorem IndepFun.mgf_add_estGainMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℕ} (hL : 1 ≤ L) {epsSq s : ℝ} (heps1 : epsSq < 1) (hs : (1 - epsSq) * s < 1)
    {nuHat1 nuHat2 : Ω → ℝ} (hind : IndepFun nuHat1 nuHat2 P)
    (h1 : HasLaw nuHat1 (estGainMeasure L epsSq) P)
    (h2 : HasLaw nuHat2 (estGainMeasure L epsSq) P) :
    ProbabilityTheory.mgf (nuHat1 + nuHat2) P s = mgfEstGainSum L (1 - epsSq) s := by
  rw [hind.mgf_add' h1.aemeasurable.aestronglyMeasurable h2.aemeasurable.aestronglyMeasurable,
    HasLaw.mgf_estGainMeasure hL heps1 hs h1, HasLaw.mgf_estGainMeasure hL heps1 hs h2, ← sq,
    mgfEstGainSum_def]

/-- Expression of the closed-form ML average IEP `avgIepMl` directly in terms of
`mgfEstGainSum`. -/
theorem avgIepMl_eq_mgfEstGainSum (N K L : ℕ) (epsSq gammaBar : ℝ) :
    avgIepMl N K L epsSq gammaBar =
      psi1Param N K *
        ((1 / 12) * mgfEstGainSum L (1 - epsSq) (-gammaBar / (4 + 2 * gammaBar * epsSq)) +
          (1 / 4) * mgfEstGainSum L (1 - epsSq)
            (-(2 * gammaBar) / (6 + 3 * gammaBar * epsSq))) := by
  rw [avgIepMl_def, mgfEstGainSum_eq_div_prod_sq, mgfEstGainSum_eq_div_prod_sq]
  have hprod1 :
      ∏ l ∈ Finset.Icc 1 L,
          ((l : ℝ) - (1 - epsSq) * (-gammaBar / (4 + 2 * gammaBar * epsSq))) ^ 2 =
        ∏ l ∈ Finset.Icc 1 L,
          ((l : ℝ) + (1 - epsSq) * gammaBar / (4 + 2 * gammaBar * epsSq)) ^ 2 := by
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    congr 1
    ring
  have hprod2 :
      ∏ l ∈ Finset.Icc 1 L,
          ((l : ℝ) - (1 - epsSq) * (-(2 * gammaBar) / (6 + 3 * gammaBar * epsSq))) ^ 2 =
        ∏ l ∈ Finset.Icc 1 L,
          ((l : ℝ) + 2 * (1 - epsSq) * gammaBar / (6 + 3 * gammaBar * epsSq)) ^ 2 := by
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    congr 1
    ring
  rw [hprod1, hprod2]
  ring

private lemma integrable_instIepMlPair {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L : ℕ}
    {epsSq gammaBar : ℝ} (heps0 : 0 ≤ epsSq) (heps1 : epsSq < 1) (hg : 0 ≤ gammaBar)
    {nuHat1 nuHat2 : Ω → ℝ} (hind : IndepFun nuHat1 nuHat2 P)
    (h1 : HasLaw nuHat1 (estGainMeasure L epsSq) P)
    (h2 : HasLaw nuHat2 (estGainMeasure L epsSq) P) :
    Integrable (fun ω ↦ instIepMlPair epsSq gammaBar (nuHat1 ω) (nuHat2 ω)) P := by
  set s1 : ℝ := -gammaBar / (4 + 2 * gammaBar * epsSq)
  set s2 : ℝ := -(2 * gammaBar) / (6 + 3 * gammaBar * epsSq)
  have hd1 : 0 < 4 + 2 * gammaBar * epsSq := by nlinarith
  have hd2 : 0 < 6 + 3 * gammaBar * epsSq := by nlinarith
  have ha : 0 < 1 - epsSq := sub_pos.mpr heps1
  have hs1 : (1 - epsSq) * s1 < 1 := by
    have hle : s1 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hg) hd1.le
    nlinarith
  have hs2 : (1 - epsSq) * s2 < 1 := by
    have hle : s2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hd2.le
    nlinarith
  have hi1 : Integrable (fun ω ↦ Real.exp (s1 * (nuHat1 + nuHat2) ω)) P :=
    hind.integrable_exp_mul_add
      (HasLaw.integrable_exp_mul_estGainMeasure heps1 hs1 h1)
      (HasLaw.integrable_exp_mul_estGainMeasure heps1 hs1 h2)
  have hi2 : Integrable (fun ω ↦ Real.exp (s2 * (nuHat1 + nuHat2) ω)) P :=
    hind.integrable_exp_mul_add
      (HasLaw.integrable_exp_mul_estGainMeasure heps1 hs2 h1)
      (HasLaw.integrable_exp_mul_estGainMeasure heps1 hs2 h2)
  have hfun : (fun ω ↦ instIepMlPair epsSq gammaBar (nuHat1 ω) (nuHat2 ω)) =
      fun ω ↦ (1 / 12) * Real.exp (s1 * (nuHat1 + nuHat2) ω) +
        (1 / 4) * Real.exp (s2 * (nuHat1 + nuHat2) ω) := by
    funext ω
    rw [instIepMlPair_def]
    simp only [Pi.add_apply]
    congr 2
    · congr 1; dsimp only [s1]; ring
    · congr 1; dsimp only [s2]; ring
  rw [hfun]
  exact (hi1.const_mul (1 / 12)).add (hi2.const_mul (1 / 4))

/-- Expectation of a pairwise instantaneous ML index error term for two independent SC estimated
channel gains with law `estGainMeasure L epsSq`. -/
theorem integral_instIepMlPair_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L : ℕ}
    (hL : 1 ≤ L) {epsSq gammaBar : ℝ} (heps0 : 0 ≤ epsSq) (heps1 : epsSq < 1) (hg : 0 ≤ gammaBar)
    {nuHat1 nuHat2 : Ω → ℝ} (hind : IndepFun nuHat1 nuHat2 P)
    (h1 : HasLaw nuHat1 (estGainMeasure L epsSq) P)
    (h2 : HasLaw nuHat2 (estGainMeasure L epsSq) P) :
    ∫ ω, instIepMlPair epsSq gammaBar (nuHat1 ω) (nuHat2 ω) ∂P =
      (1 / 12) * mgfEstGainSum L (1 - epsSq) (-gammaBar / (4 + 2 * gammaBar * epsSq)) +
        (1 / 4) * mgfEstGainSum L (1 - epsSq) (-(2 * gammaBar) / (6 + 3 * gammaBar * epsSq)) := by
  set s1 : ℝ := -gammaBar / (4 + 2 * gammaBar * epsSq)
  set s2 : ℝ := -(2 * gammaBar) / (6 + 3 * gammaBar * epsSq)
  have hd1 : 0 < 4 + 2 * gammaBar * epsSq := by nlinarith
  have hd2 : 0 < 6 + 3 * gammaBar * epsSq := by nlinarith
  have ha : 0 < 1 - epsSq := sub_pos.mpr heps1
  have hs1 : (1 - epsSq) * s1 < 1 := by
    have hle : s1 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hg) hd1.le
    nlinarith
  have hs2 : (1 - epsSq) * s2 < 1 := by
    have hle : s2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hd2.le
    nlinarith
  have hi1 : Integrable (fun ω ↦ Real.exp (s1 * (nuHat1 + nuHat2) ω)) P :=
    hind.integrable_exp_mul_add
      (HasLaw.integrable_exp_mul_estGainMeasure heps1 hs1 h1)
      (HasLaw.integrable_exp_mul_estGainMeasure heps1 hs1 h2)
  have hi2 : Integrable (fun ω ↦ Real.exp (s2 * (nuHat1 + nuHat2) ω)) P :=
    hind.integrable_exp_mul_add
      (HasLaw.integrable_exp_mul_estGainMeasure heps1 hs2 h1)
      (HasLaw.integrable_exp_mul_estGainMeasure heps1 hs2 h2)
  have hfun : (fun ω ↦ instIepMlPair epsSq gammaBar (nuHat1 ω) (nuHat2 ω)) =
      fun ω ↦ (1 / 12) * Real.exp (s1 * (nuHat1 + nuHat2) ω) +
        (1 / 4) * Real.exp (s2 * (nuHat1 + nuHat2) ω) := by
    funext ω
    rw [instIepMlPair_def]
    simp only [Pi.add_apply]
    congr 2
    · congr 1; dsimp only [s1]; ring
    · congr 1; dsimp only [s2]; ring
  rw [hfun, integral_add (hi1.const_mul (1 / 12)) (hi2.const_mul (1 / 4)),
    integral_const_mul, integral_const_mul]
  change (1 / 12) * ProbabilityTheory.mgf (nuHat1 + nuHat2) P s1 +
      (1 / 4) * ProbabilityTheory.mgf (nuHat1 + nuHat2) P s2 = _
  rw [IndepFun.mgf_add_estGainMeasure hL heps1 hs1 hind h1 h2,
    IndepFun.mgf_add_estGainMeasure hL heps1 hs2 hind h1 h2]

/-- Averaging the instantaneous ML index error probability `instIepMl` over mutually independent
subcarrier SC estimated channel gains with law `estGainMeasure L epsSq` yields the closed-form
average ML IEP `avgIepMl N K L epsSq gammaBar`. -/
theorem integral_instIepMl_eq_avgIepMl {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N K L : ℕ} (hN : 1 ≤ N) (hKN : K ≤ N) (hL : 1 ≤ L) {epsSq gammaBar : ℝ}
    (heps0 : 0 ≤ epsSq) (heps1 : epsSq < 1) (hg : 0 ≤ gammaBar)
    {nuHat : Fin N → Ω → ℝ} (hindep : iIndepFun nuHat P)
    (hlaw : ∀ a, HasLaw (nuHat a) (estGainMeasure L epsSq) P)
    (inactive : Fin N → Finset (Fin N)) (hnotmem : ∀ a, a ∉ inactive a)
    (hcard : ∀ a, (inactive a).card = N - K) :
    ∫ ω, instIepMl K epsSq gammaBar (fun a ↦ nuHat a ω) inactive ∂P =
      avgIepMl N K L epsSq gammaBar := by
  have hint_pair : ∀ (a : Fin N) (b : Fin N), b ∈ inactive a →
      Integrable (fun ω ↦ instIepMlPair epsSq gammaBar (nuHat a ω) (nuHat b ω)) P := by
    intro a b hb
    have hab : a ≠ b := fun h ↦ hnotmem a (h ▸ hb)
    exact integrable_instIepMlPair heps0 heps1 hg (hindep.indepFun hab) (hlaw a) (hlaw b)
  have hint_inner : ∀ a : Fin N,
      Integrable (fun ω ↦ ∑ b ∈ inactive a, instIepMlPair epsSq gammaBar (nuHat a ω) (nuHat b ω))
        P :=
    fun a ↦ integrable_finsetSum (inactive a) fun b hb ↦ hint_pair a b hb
  simp_rw [instIepMl_def]
  rw [integral_const_mul, integral_finsetSum Finset.univ (fun a _ ↦ hint_inner a)]
  set c : ℝ :=
    (1 / 12) * mgfEstGainSum L (1 - epsSq) (-gammaBar / (4 + 2 * gammaBar * epsSq)) +
      (1 / 4) * mgfEstGainSum L (1 - epsSq) (-(2 * gammaBar) / (6 + 3 * gammaBar * epsSq))
  have hterm : ∀ a : Fin N,
      ∫ ω, (∑ b ∈ inactive a, instIepMlPair epsSq gammaBar (nuHat a ω) (nuHat b ω)) ∂P =
        ((N - K : ℕ) : ℝ) * c := by
    intro a
    rw [integral_finsetSum (inactive a) (fun b hb ↦ hint_pair a b hb)]
    have hconst : ∀ b ∈ inactive a,
        ∫ ω, instIepMlPair epsSq gammaBar (nuHat a ω) (nuHat b ω) ∂P = c := by
      intro b hb
      have hab : a ≠ b := fun h ↦ hnotmem a (h ▸ hb)
      exact integral_instIepMlPair_eq hL heps0 heps1 hg (hindep.indepFun hab) (hlaw a) (hlaw b)
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hcard a]
  rw [Finset.sum_congr rfl (fun a _ ↦ hterm a), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hKN, avgIepMl_eq_mgfEstGainSum, psi1Param_def]
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hN)
  calc
    ((K : ℝ) / (N : ℝ)) * ((N : ℝ) * (((N : ℝ) - (K : ℝ)) * c))
        = (((K : ℝ) / (N : ℝ)) * (N : ℝ)) * (((N : ℝ) - (K : ℝ)) * c) := by ring
    _ = (K : ℝ) * (((N : ℝ) - (K : ℝ)) * c) := by rw [div_mul_cancel₀ _ hN0]
    _ = ((K : ℝ) * ((N : ℝ) - (K : ℝ))) * c := by ring

/-- Single-antenna ($L = 1$) specialization of the closed-form ML average IEP `avgIepMl`, matching
the single-antenna MCIK-OFDM ML IEP expression. -/
theorem avgIepMl_one_antenna (N K : ℕ) (epsSq gammaBar : ℝ) :
    avgIepMl N K 1 epsSq gammaBar =
      (psi1Param N K / 12) *
        (1 / (1 + (1 - epsSq) * gammaBar / (4 + 2 * gammaBar * epsSq)) ^ 2 +
          3 / (1 + 2 * (1 - epsSq) * gammaBar / (6 + 3 * gammaBar * epsSq)) ^ 2) := by
  simp [avgIepMl_def]

/-- Combining the probabilistic average ML IEP and average $M$-ary PSK SEP expectations in the
generalized BER formula yields the closed-form ML BER `berMl`. -/
theorem berMl_eq_integral_generalBerApprox {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N K M L : ℕ} (hN : 1 ≤ N) (hKN : K ≤ N) (hL : 1 ≤ L) {epsSq gammaBar : ℝ}
    (heps0 : 0 ≤ epsSq) (heps1 : epsSq < 1) (hg : 0 ≤ gammaBar)
    {nuHat : Fin N → Ω → ℝ} (hindep : iIndepFun nuHat P)
    (hlaw : ∀ a, HasLaw (nuHat a) (estGainMeasure L epsSq) P)
    (inactive : Fin N → Finset (Fin N)) (hnotmem : ∀ a, a ∉ inactive a)
    (hcard : ∀ a, (inactive a).card = N - K) (a0 : Fin N) :
    berMl N K M L epsSq gammaBar =
      generalBerApprox N K M
        (∫ ω, instIepMl K epsSq gammaBar (fun a ↦ nuHat a ω) inactive ∂P)
        (∫ ω, instSepMpsk M epsSq gammaBar (nuHat a0 ω) ∂P) := by
  rw [integral_instIepMl_eq_avgIepMl hN hKN hL heps0 heps1 hg hindep hlaw inactive hnotmem hcard,
    lemma1_integral_instSepMpsk_eq_avgSepMpsk hL heps0 heps1 hg (hlaw a0),
    berMl_eq_generalBerApprox]

/-! ### Joint Non-Vacuity Witness -/

/-- Joint non-vacuity witness on a canonical product probability space `Fin 4 → ℝ` for
$(N, K, M, L) = (4, 2, 4, 2)$ and $\epsilon^2 = 1 / 5$, simultaneously satisfying mutual
independence, the post-combining SC channel gain law `estGainMeasure 2 (1 / 5)`, and the inactive
subcarrier index-set hypotheses for both Lemma 1 and the ML IEP theorem. -/
theorem exists_sepMl_channel_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (nuHat : Fin 4 → Ω → ℝ) (inactive : Fin 4 → Finset (Fin 4)),
      iIndepFun nuHat P ∧
      (∀ a, HasLaw (nuHat a) (estGainMeasure 2 (1 / 5)) P) ∧
      (∀ a, a ∉ inactive a) ∧
      (∀ a, (inactive a).card = 4 - 2) ∧
      ∀ gammaBar : ℝ, 0 ≤ gammaBar →
        (∫ ω, instSepMpsk 4 (1 / 5) gammaBar (nuHat 0 ω) ∂P =
          avgSepMpsk 4 2 (1 / 5) gammaBar) ∧
        (∫ ω, instIepMl 2 (1 / 5) gammaBar (fun a ↦ nuHat a ω) inactive ∂P =
          avgIepMl 4 2 2 (1 / 5) gammaBar) := by
  have hprob : IsProbabilityMeasure (estGainMeasure 2 (1 / 5)) :=
    isProbabilityMeasure_estGainMeasure (by decide) (by norm_num)
  let μ : Fin 4 → Measure ℝ := fun _ ↦ estGainMeasure 2 (1 / 5)
  have _ : ∀ a : Fin 4, IsProbabilityMeasure (μ a) := fun _ ↦ hprob
  let P : Measure (Fin 4 → ℝ) := Measure.pi μ
  let nuHat : Fin 4 → (Fin 4 → ℝ) → ℝ := fun a ω ↦ ω a
  let inactive : Fin 4 → Finset (Fin 4) := fun a ↦ {a + 1, a + 2}
  have hindep : iIndepFun nuHat P :=
    iIndepFun_pi (μ := μ) (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ aemeasurable_id)
  have hlaw : ∀ a, HasLaw (nuHat a) (estGainMeasure 2 (1 / 5)) P :=
    fun a ↦ (measurePreserving_eval μ a).hasLaw
  have hnotmem : ∀ a : Fin 4, a ∉ inactive a := by
    intro a; fin_cases a <;> decide
  have hcard : ∀ a : Fin 4, (inactive a).card = 4 - 2 := by
    intro a; fin_cases a <;> decide
  refine ⟨Fin 4 → ℝ, inferInstance, P, inferInstance, nuHat, inactive,
    hindep, hlaw, hnotmem, hcard, fun gammaBar hg ↦ ⟨?_, ?_⟩⟩
  · exact lemma1_integral_instSepMpsk_eq_avgSepMpsk (by decide) (by norm_num) (by norm_num) hg
      (hlaw 0)
  · exact integral_instIepMl_eq_avgIepMl (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) hg hindep hlaw inactive hnotmem hcard

end Papers.arxiv_2207_14459

end
